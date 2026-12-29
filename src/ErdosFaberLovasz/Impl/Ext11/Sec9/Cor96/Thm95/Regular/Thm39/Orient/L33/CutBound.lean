import Mathlib
import ErdosFaberLovasz.Specs.Thm39OrientAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L33.Flow

/-!
# Cut condition for Lemma 3.3 of Kühn–Osthus

We verify the cut condition `n⁺(S) + n⁻(T) ≤ R + e_D(S,T)` needed to apply
`exists_bipartite_degree_subgraph` to the arc set of a robust outexpander `D`
with minimum semidegree at least `α n` and target degrees within
`(1 ± ε) ξ n`, following the four-case argument of Lemma 5.2 of
Kühn–Osthus (arXiv:1202.6219).
-/

open scoped BigOperators

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L33

open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Thm39Aux
open ErdosFaberLovasz.Specs.Thm39Orientation

section CutHelpers

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Arcs from `S` to `T` split by their initial vertex. -/
lemma cross_eq_sum_fst (D : Finset (V × V)) (S T : Finset V) :
    (D.filter (fun p => p.1 ∈ S ∧ p.2 ∈ T)).card =
      ∑ v ∈ S, (D.filter (fun p => p.1 = v ∧ p.2 ∈ T)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)
    (s := D.filter (fun p => p.1 ∈ S ∧ p.2 ∈ T))
    (fun p hp => (Finset.mem_filter.mp hp).2.1)]
  refine Finset.sum_congr rfl fun v hv => ?_
  have h : (Finset.filter (fun a => Prod.fst a = v)
      (D.filter (fun p => p.1 ∈ S ∧ p.2 ∈ T))).card =
      (D.filter (fun p => p.1 = v ∧ p.2 ∈ T)).card := by
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact ⟨h.1.1, h.2, h.1.2.2⟩
    · intro h
      exact ⟨⟨h.1, by rw [h.2.1]; exact hv, h.2.2⟩, h.2.1⟩
  exact h

lemma inNbrs_inter_card_eq (D : Finset (V × V)) (S : Finset V) (v : V) :
    (inNbrs D v ∩ S).card = (D.filter (fun p => p.1 ∈ S ∧ p.2 = v)).card := by
  classical
  refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_inter] at hu
    rw [Finset.mem_filter]
    refine ⟨?_, hu.2, rfl⟩
    have h := hu.1
    unfold inNbrs at h
    simpa using h
  · intro u1 _ u2 _ h
    simpa using congrArg Prod.fst h
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b⟩ := p
    dsimp only at hp ⊢
    refine ⟨a, ?_, ?_⟩
    · rw [Finset.mem_inter]
      refine ⟨?_, hp.2.1⟩
      unfold inNbrs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hp.2.2]
      exact hp.1
    · simp [hp.2.2]

/-- Arcs from `S` to `U` counted by the in-neighbourhoods of vertices of `U`. -/
lemma cross_eq_sum_inNbrs (D : Finset (V × V)) (S U : Finset V) :
    (D.filter (fun p => p.1 ∈ S ∧ p.2 ∈ U)).card =
      ∑ v ∈ U, (inNbrs D v ∩ S).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := U)
    (s := D.filter (fun p => p.1 ∈ S ∧ p.2 ∈ U))
    (fun p hp => (Finset.mem_filter.mp hp).2.2)]
  refine Finset.sum_congr rfl fun v hv => ?_
  have h : (Finset.filter (fun a => Prod.snd a = v)
      (D.filter (fun p => p.1 ∈ S ∧ p.2 ∈ U))).card =
      (D.filter (fun p => p.1 ∈ S ∧ p.2 = v)).card := by
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact ⟨h.1.1, h.1.2.1, h.2⟩
    · intro h
      exact ⟨⟨h.1, h.2.1, by rw [h.2.2]; exact hv⟩, h.2.2⟩
  rw [h]
  exact (inNbrs_inter_card_eq D S v).symm

lemma sum_dOut_eq (D : Finset (V × V)) (S : Finset V) :
    ∑ v ∈ S, dOut D v = (D.filter (fun p => p.1 ∈ S)).card := by
  simpa [bdegL, dOut] using sum_bdegL_eq D S

lemma sum_dIn_eq (D : Finset (V × V)) (T : Finset V) :
    ∑ v ∈ T, dIn D v = (D.filter (fun p => p.2 ∈ T)).card := by
  simpa [bdegR, dIn] using sum_bdegR_eq D T

lemma arcs_to_le_card (D : Finset (V × V)) (v : V) (T : Finset V) :
    (D.filter (fun p => p.1 = v ∧ p.2 ∈ T)).card ≤ T.card := by
  classical
  have hsub : D.filter (fun p => p.1 = v ∧ p.2 ∈ T) ⊆ ({v} : Finset V) ×ˢ T := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_product]
    exact ⟨by simp [hp.2.1], hp.2.2⟩
  calc (D.filter (fun p => p.1 = v ∧ p.2 ∈ T)).card
      ≤ (({v} : Finset V) ×ˢ T).card := Finset.card_le_card hsub
    _ = T.card := by simp

lemma arcs_from_le_card (D : Finset (V × V)) (S : Finset V) (v : V) :
    (D.filter (fun p => p.1 ∈ S ∧ p.2 = v)).card ≤ S.card := by
  classical
  have hsub : D.filter (fun p => p.1 ∈ S ∧ p.2 = v) ⊆ S ×ˢ ({v} : Finset V) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_product]
    exact ⟨hp.2.1, by simp [hp.2.2]⟩
  calc (D.filter (fun p => p.1 ∈ S ∧ p.2 = v)).card
      ≤ (S ×ˢ ({v} : Finset V)).card := Finset.card_le_card hsub
    _ = S.card := by simp

lemma sum_le_card_mul {f : V → ℕ} {X : Finset V} {C : ℝ}
    (h : ∀ v ∈ X, (f v : ℝ) ≤ C) :
    (∑ v ∈ X, (f v : ℝ)) ≤ (X.card : ℝ) * C := by
  calc ∑ v ∈ X, (f v : ℝ) ≤ ∑ _v ∈ X, C := Finset.sum_le_sum h
    _ = (X.card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]

lemma card_mul_le_sum {f : V → ℕ} {X : Finset V} {C : ℝ}
    (h : ∀ v ∈ X, C ≤ (f v : ℝ)) :
    (X.card : ℝ) * C ≤ ∑ v ∈ X, (f v : ℝ) := by
  calc (X.card : ℝ) * C = ∑ _v ∈ X, C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ X, (f v : ℝ) := Finset.sum_le_sum h

end CutHelpers

section CutMain

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]


set_option maxHeartbeats 4000000 in
/-- The cut condition for Lemma 3.3 of Kühn–Osthus. -/
lemma cut_condition
    {n : ℕ} (hcard : Fintype.card V = n) (hnpos : 0 < n)
    (D : Finset (V × V)) (_hloop : IsLooplessDigraph D)
    (α τ ν ε ξ : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hν0 : 0 < ν) (hντ : ν ≤ τ) (hτα : 2 * τ ≤ α)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hεν : 8 * ε ≤ ν)
    (hξ0 : 0 < ξ) (hξν : ξ ≤ ν ^ 2 / 3)
    (hExp : IsRobustOutExpander ν τ D)
    (hdeg : ∀ v : V, α * (n : ℝ) ≤ (dOut D v : ℝ) ∧ α * (n : ℝ) ≤ (dIn D v : ℝ))
    (nplus nminus : V → ℕ)
    (hplus : ∀ v : V, (1 - ε) * (ξ * (n : ℝ)) ≤ (nplus v : ℝ) ∧
      (nplus v : ℝ) ≤ (1 + ε) * (ξ * (n : ℝ)))
    (hminus : ∀ v : V, (1 - ε) * (ξ * (n : ℝ)) ≤ (nminus v : ℝ) ∧
      (nminus v : ℝ) ≤ (1 + ε) * (ξ * (n : ℝ)))
    (hsum : ∑ v : V, nplus v = ∑ v : V, nminus v) :
    ∀ S T : Finset V,
      (∑ x ∈ S, nplus x) + (∑ y ∈ T, nminus y) ≤
        (∑ v : V, nplus v) + (D.filter (fun p => p.1 ∈ S ∧ p.2 ∈ T)).card := by
  intro S T
  classical
  set N : ℝ := (n : ℝ) with hNdef
  have hN : (Fintype.card V : ℝ) = N := by
    rw [hNdef]; exact_mod_cast hcard
  have hNpos : 0 < N := by rw [hNdef]; exact_mod_cast hnpos
  have hNnonneg : 0 ≤ N := le_of_lt hNpos
  set Sc : Finset V := Finset.univ \ S with hSc
  set Tc : Finset V := Finset.univ \ T with hTc
  have memSc : ∀ v : V, v ∈ Sc ↔ v ∉ S := by intro v; rw [hSc]; simp
  have memTc : ∀ v : V, v ∈ Tc ↔ v ∉ T := by intro v; rw [hTc]; simp
  have hSc_card : (Sc.card : ℝ) = N - (S.card : ℝ) := by
    rw [hSc, Finset.card_sdiff (Finset.subset_univ S), Finset.card_univ]
    rw [Nat.cast_sub (Finset.card_le_univ S), hN]
  have hTc_card : (Tc.card : ℝ) = N - (T.card : ℝ) := by
    rw [hTc, Finset.card_sdiff (Finset.subset_univ T), Finset.card_univ]
    rw [Nat.cast_sub (Finset.card_le_univ T), hN]
  have key_nonneg : 0 ≤ (1 - ε) * (ξ * N) := by
    have h1 : 0 ≤ 1 - ε := by linarith
    positivity
  have ha_lower : ∀ X : Finset V,
      (X.card : ℝ) * ((1 - ε) * (ξ * N)) ≤ ∑ v ∈ X, (nplus v : ℝ) := by
    intro X
    exact card_mul_le_sum (X := X) (f := nplus) (C := (1 - ε) * (ξ * N))
      (fun v _ => by rw [hNdef]; exact (hplus v).1)
  have ha_upper : ∀ X : Finset V,
      ∑ v ∈ X, (nplus v : ℝ) ≤ (X.card : ℝ) * ((1 + ε) * (ξ * N)) := by
    intro X
    exact sum_le_card_mul (X := X) (f := nplus) (C := (1 + ε) * (ξ * N))
      (fun v _ => by rw [hNdef]; exact (hplus v).2)
  have hb_lower : ∀ X : Finset V,
      (X.card : ℝ) * ((1 - ε) * (ξ * N)) ≤ ∑ v ∈ X, (nminus v : ℝ) := by
    intro X
    exact card_mul_le_sum (X := X) (f := nminus) (C := (1 - ε) * (ξ * N))
      (fun v _ => by rw [hNdef]; exact (hminus v).1)
  have hb_upper : ∀ X : Finset V,
      ∑ v ∈ X, (nminus v : ℝ) ≤ (X.card : ℝ) * ((1 + ε) * (ξ * N)) := by
    intro X
    exact sum_le_card_mul (X := X) (f := nminus) (C := (1 + ε) * (ξ * N))
      (fun v _ => by rw [hNdef]; exact (hminus v).2)
  have hR_le : ∑ v : V, (nplus v : ℝ) ≤ (1 + ε) * (ξ * N ^ 2) := by
    have h := ha_upper Finset.univ
    have hcu : ((Finset.univ : Finset V).card : ℝ) = N := by
      rw [Finset.card_univ]; exact hN
    rw [hcu] at h
    have heq : N * ((1 + ε) * (ξ * N)) = (1 + ε) * (ξ * N ^ 2) := by ring
    rw [heq] at h
    simpa using h
  have haS : (∑ v ∈ S, (nplus v : ℝ)) + (∑ v ∈ Sc, (nplus v : ℝ)) =
      ∑ v : V, (nplus v : ℝ) := by
    have h := (show (∑ v ∈ S, (nplus v : ℝ)) + (∑ v ∈ Finset.univ \ S, (nplus v : ℝ)) =
        ∑ v : V, (nplus v : ℝ) from by
      rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm])
    rwa [← hSc] at h
  have hbT : (∑ v ∈ T, (nminus v : ℝ)) + (∑ v ∈ Tc, (nminus v : ℝ)) =
      ∑ v : V, (nminus v : ℝ) := by
    have h := (show (∑ v ∈ T, (nminus v : ℝ)) + (∑ v ∈ Finset.univ \ T, (nminus v : ℝ)) =
        ∑ v : V, (nminus v : ℝ) from by
      rw [← Finset.sum_sdiff (Finset.subset_univ T), add_comm])
    rwa [← hTc] at h
  set e : ℝ := ((D.filter (fun p => p.1 ∈ S ∧ p.2 ∈ T)).card : ℝ) with he
  have he_nonneg : 0 ≤ e := by rw [he]; exact Nat.cast_nonneg _
  have hsumR : ∑ v : V, (nplus v : ℝ) = ∑ v : V, (nminus v : ℝ) := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hsum
    push_cast at h
    exact h
  have hmain : ∑ v : V, (nplus v : ℝ) ≤
      (∑ v ∈ Sc, (nplus v : ℝ)) + (∑ v ∈ Tc, (nminus v : ℝ)) + e := by
    by_cases h1 : (S.card : ℝ) + ν * N / 2 ≤ (Tc.card : ℝ)
    · -- Case 1: `|T'| ≥ |S| + ν n / 2`
      have hfac : (1 + ε) ≤ (1 - ε) * (1 + ν / 2) := by
        nlinarith [hε0, hε1, hεν]
      have hξN2 : 0 ≤ ξ * N ^ 2 := by positivity
      have hstep : (1 + ε) * ξ * N ^ 2 ≤ (1 - ε) * (ξ * N) * (N + ν * N / 2) := by
        have hm := mul_le_mul_of_nonneg_right hfac hξN2
        have heq : (1 - ε) * (1 + ν / 2) * (ξ * N ^ 2) =
            (1 - ε) * (ξ * N) * (N + ν * N / 2) := by ring
        linarith [hm, heq]
      have hsum_card : N + ν * N / 2 ≤ (Sc.card : ℝ) + (Tc.card : ℝ) := by
        rw [hSc_card]; linarith
      have hc_lower : (1 - ε) * (ξ * N) * (N + ν * N / 2) ≤
          (∑ v ∈ Sc, (nplus v : ℝ)) + (∑ v ∈ Tc, (nminus v : ℝ)) + e := by
        have h1a := ha_lower Sc
        have h1b := hb_lower Tc
        calc (1 - ε) * (ξ * N) * (N + ν * N / 2)
            ≤ (1 - ε) * (ξ * N) * ((Sc.card : ℝ) + (Tc.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_card key_nonneg
          _ = (Sc.card : ℝ) * ((1 - ε) * (ξ * N)) + (Tc.card : ℝ) * ((1 - ε) * (ξ * N)) := by ring
          _ ≤ (∑ v ∈ Sc, (nplus v : ℝ)) + (∑ v ∈ Tc, (nminus v : ℝ)) := add_le_add h1a h1b
          _ ≤ (∑ v ∈ Sc, (nplus v : ℝ)) + (∑ v ∈ Tc, (nminus v : ℝ)) + e := by linarith [he_nonneg]
      linarith [hR_le, hstep, hc_lower]
    · -- `|T'| ≤ |S| + ν n / 2`
      have hTc_le : (Tc.card : ℝ) ≤ (S.card : ℝ) + ν * N / 2 := le_of_lt (not_le.mp h1)
      by_cases h3 : (S.card : ℝ) ≤ τ * N
      · -- Case 3: `|S| ≤ τ n`
        have hTc_le_α : (Tc.card : ℝ) ≤ (3 / 4) * α * N := by
          nlinarith [hTc_le, h3, hτα, hντ, hNpos]
        have hsplit_dOut : ∀ v : V, dOut D v =
            (D.filter (fun p => p.1 = v ∧ p.2 ∈ T)).card +
            (D.filter (fun p => p.1 = v ∧ p.2 ∈ Tc)).card := by
          intro v
          unfold dOut
          have heq : D.filter (fun p => p.1 = v) =
              (D.filter (fun p => p.1 = v ∧ p.2 ∈ T)) ∪
              (D.filter (fun p => p.1 = v ∧ p.2 ∈ Tc)) := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · intro h
              by_cases hT : p.2 ∈ T
              · exact Or.inl ⟨h.1, h.2, hT⟩
              · exact Or.inr ⟨h.1, h.2, (memTc p.2).mpr hT⟩
            · intro h
              rcases h with h | h
              · exact ⟨h.1, h.2.1⟩
              · exact ⟨h.1, h.2.1⟩
          have hdisj : Disjoint (D.filter (fun p => p.1 = v ∧ p.2 ∈ T))
              (D.filter (fun p => p.1 = v ∧ p.2 ∈ Tc)) := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [Finset.mem_filter] at hp1 hp2
            exact (memTc p.2).mp hp2.2.2 hp1.2.2
          rw [heq, Finset.card_union_of_disjoint hdisj]
        have harc_lower : ∀ v ∈ S,
            α * N / 4 ≤ ((D.filter (fun p => p.1 = v ∧ p.2 ∈ T)).card : ℝ) := by
          intro v hv
          have hdegv := (hdeg v).1
          have hle := arcs_to_le_card D v Tc
          have hleR : ((D.filter (fun p => p.1 = v ∧ p.2 ∈ Tc)).card : ℝ) ≤ (Tc.card : ℝ) := by
            exact_mod_cast hle
          have hsplitR : (dOut D v : ℝ) =
              ((D.filter (fun p => p.1 = v ∧ p.2 ∈ T)).card : ℝ) +
              ((D.filter (fun p => p.1 = v ∧ p.2 ∈ Tc)).card : ℝ) := by
            exact_mod_cast hsplit_dOut v
          linarith
        have he_eq : e = ∑ v ∈ S, ((D.filter (fun p => p.1 = v ∧ p.2 ∈ T)).card : ℝ) := by
          rw [he]
          have h := congrArg (fun x : ℕ => (x : ℝ)) (cross_eq_sum_fst D S T)
          push_cast at h
          exact h
        have hcoef : (1 + ε) * ξ ≤ α / 4 := by
          have hν1 : ν ≤ 1 := le_of_lt (lt_of_le_of_lt hντ hτ1)
          nlinarith [hξν, hξ0, hε1, hν0, hντ, hτα, hν1]
        have haS_le : ∑ v ∈ S, (nplus v : ℝ) ≤ (S.card : ℝ) * (α * N / 4) := by
          calc ∑ v ∈ S, (nplus v : ℝ)
              ≤ (S.card : ℝ) * ((1 + ε) * (ξ * N)) := ha_upper S
            _ = (S.card : ℝ) * (((1 + ε) * ξ) * N) := by ring
            _ ≤ (S.card : ℝ) * ((α / 4) * N) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef hNnonneg)
                  (by positivity)
            _ = (S.card : ℝ) * (α * N / 4) := by ring
        have he_lower : (S.card : ℝ) * (α * N / 4) ≤
            ∑ v ∈ S, ((D.filter (fun p => p.1 = v ∧ p.2 ∈ T)).card : ℝ) :=
          card_mul_le_sum harc_lower
        have hbTc_nonneg : 0 ≤ ∑ v ∈ Tc, (nminus v : ℝ) :=
          Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
        have he_ge : (S.card : ℝ) * (α * N / 4) ≤ e := by linarith [he_lower, he_eq]
        have haS_le' : ∑ v ∈ S, (nplus v : ℝ) ≤ e := le_trans haS_le he_ge
        linarith [haS, haS_le', hbTc_nonneg]
      · by_cases h4 : (1 - τ) * N ≤ (S.card : ℝ)
        · -- Case 4: `|S| ≥ (1 - τ) n`
          have hSc_le : (Sc.card : ℝ) ≤ α * N / 2 := by
            rw [hSc_card]
            have hm := mul_le_mul_of_nonneg_right hτα hNnonneg
            linarith
          have hdIn_eq : ∀ v : V, dIn D v = (inNbrs D v).card := by
            intro v
            have h := inNbrs_inter_card_eq D Finset.univ v
            simpa [dIn] using h.symm
          have hsplit_in : ∀ v : V, (inNbrs D v).card =
              (inNbrs D v ∩ S).card + (inNbrs D v ∩ Sc).card := by
            intro v
            have heq : inNbrs D v = (inNbrs D v ∩ S) ∪ (inNbrs D v ∩ Sc) := by
              ext u
              simp only [Finset.mem_union, Finset.mem_inter]
              constructor
              · intro h
                by_cases hu : u ∈ S
                · exact Or.inl ⟨h, hu⟩
                · exact Or.inr ⟨h, (memSc u).mpr hu⟩
              · rintro (h | h) <;> exact h.1
            have hdisj : Disjoint (inNbrs D v ∩ S) (inNbrs D v ∩ Sc) := by
              rw [Finset.disjoint_left]
              intro u hu1 hu2
              rw [Finset.mem_inter] at hu1 hu2
              exact (memSc u).mp hu2.2 hu1.2
            have hcard : (inNbrs D v).card =
                ((inNbrs D v ∩ S) ∪ (inNbrs D v ∩ Sc)).card := by
              conv_lhs => rw [heq]
            rw [hcard, Finset.card_union_of_disjoint hdisj]
          have harc_lower : ∀ v ∈ T,
              α * N / 2 ≤ ((inNbrs D v ∩ S).card : ℝ) := by
            intro v hv
            have hdegv := (hdeg v).2
            have hle : ((inNbrs D v ∩ Sc).card : ℝ) ≤ (Sc.card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.inter_subset_right)
            have hsplitR : ((inNbrs D v).card : ℝ) =
                ((inNbrs D v ∩ S).card : ℝ) + ((inNbrs D v ∩ Sc).card : ℝ) := by
              exact_mod_cast hsplit_in v
            have hdInR : (dIn D v : ℝ) = ((inNbrs D v).card : ℝ) := by
              exact_mod_cast hdIn_eq v
            linarith
          have he_eq : e = ∑ v ∈ T, ((inNbrs D v ∩ S).card : ℝ) := by
            rw [he]
            have h := congrArg (fun x : ℕ => (x : ℝ)) (cross_eq_sum_inNbrs D S T)
            push_cast at h
            exact h
          have hcoef : (1 + ε) * ξ ≤ α / 2 := by
            have hν1 : ν ≤ 1 := le_of_lt (lt_of_le_of_lt hντ hτ1)
            nlinarith [hξν, hξ0, hε1, hν0, hντ, hτα, hν1]
          have hbT_le : ∑ v ∈ T, (nminus v : ℝ) ≤ (T.card : ℝ) * (α * N / 2) := by
            calc ∑ v ∈ T, (nminus v : ℝ)
                ≤ (T.card : ℝ) * ((1 + ε) * (ξ * N)) := hb_upper T
              _ = (T.card : ℝ) * (((1 + ε) * ξ) * N) := by ring
              _ ≤ (T.card : ℝ) * ((α / 2) * N) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef hNnonneg)
                    (by positivity)
              _ = (T.card : ℝ) * (α * N / 2) := by ring
          have he_lower : (T.card : ℝ) * (α * N / 2) ≤
              ∑ v ∈ T, ((inNbrs D v ∩ S).card : ℝ) :=
            card_mul_le_sum harc_lower
          have he_ge : (T.card : ℝ) * (α * N / 2) ≤ e := by linarith [he_lower, he_eq]
          have hbT_le' : ∑ v ∈ T, (nminus v : ℝ) ≤ e := le_trans hbT_le he_ge
          have haSc_nonneg : 0 ≤ ∑ v ∈ Sc, (nplus v : ℝ) :=
            Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
          linarith [hsumR, hbT, hbT_le', haSc_nonneg]
        · -- Case 2: `τ n < |S| < (1 - τ) n`
          have hSlo : τ * N < (S.card : ℝ) := lt_of_not_ge h3
          have hShi : (S.card : ℝ) < (1 - τ) * N := lt_of_not_ge h4
          have hS_lo : τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) := by rw [hN]; linarith
          have hS_hi : (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) := by rw [hN]; linarith
          have hexp := hExp.2.2 S hS_lo hS_hi
          rw [hN] at hexp
          set RN : Finset V := robustOutNbrs ν D S with hRN
          have hTcard_ge : N - (S.card : ℝ) - ν * N / 2 ≤ (T.card : ℝ) := by
            linarith [hTc_card, hTc_le]
          have hinter_card : (T.card : ℝ) + (RN.card : ℝ) - (Fintype.card V : ℝ) ≤
              ((T ∩ RN).card : ℝ) := by
            have h := Finset.card_union_add_card_inter T RN
            have hle : (T ∪ RN).card ≤ Fintype.card V := Finset.card_le_univ _
            have hleR : ((T ∪ RN).card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hle
            have hR := congrArg (fun x : ℕ => (x : ℝ)) h
            push_cast at hR
            linarith
          have hinter_lb : ν * N / 2 ≤ ((T ∩ RN).card : ℝ) := by
            rw [hN] at hinter_card
            linarith [hinter_card, hTcard_ge, hexp]
          have hper : ∀ v ∈ T ∩ RN, (ν * N : ℝ) ≤ ((inNbrs D v ∩ S).card : ℝ) := by
            intro v hv
            have hvRN : v ∈ RN := (Finset.mem_inter.mp hv).2
            rw [hRN] at hvRN
            have hv' := (Finset.mem_filter.mp hvRN).2
            rw [hN] at hv'
            exact hv'
          have hsum_lb : ((T ∩ RN).card : ℝ) * (ν * N) ≤
              ∑ v ∈ T ∩ RN, ((inNbrs D v ∩ S).card : ℝ) :=
            card_mul_le_sum hper
          have he_upper : ∑ v ∈ T ∩ RN, ((inNbrs D v ∩ S).card : ℝ) ≤ e := by
            rw [he]
            have hsub : D.filter (fun p => p.1 ∈ S ∧ p.2 ∈ T ∩ RN) ⊆
                D.filter (fun p => p.1 ∈ S ∧ p.2 ∈ T) := by
              intro p hp
              simp only [Finset.mem_filter] at hp ⊢
              exact ⟨hp.1, hp.2.1, (Finset.mem_inter.mp hp.2.2).1⟩
            have hle : (D.filter (fun p => p.1 ∈ S ∧ p.2 ∈ T ∩ RN)).card ≤
                (D.filter (fun p => p.1 ∈ S ∧ p.2 ∈ T)).card := Finset.card_le_card hsub
            have hcast : ((D.filter (fun p => p.1 ∈ S ∧ p.2 ∈ T ∩ RN)).card : ℝ) ≤
                ((D.filter (fun p => p.1 ∈ S ∧ p.2 ∈ T)).card : ℝ) := by exact_mod_cast hle
            have hce := congrArg (fun x : ℕ => (x : ℝ)) (cross_eq_sum_inNbrs D S (T ∩ RN))
            push_cast at hce
            rw [hce] at hcast
            exact hcast
          have hcoef : (1 + ε) * ξ ≤ ν ^ 2 / 2 := by
            nlinarith [hξν, hε1, hν0, hξ0]
          have hstep : (1 + ε) * ξ * N ^ 2 ≤ ((T ∩ RN).card : ℝ) * (ν * N) := by
            have hN2 : 0 ≤ N ^ 2 := by positivity
            have hmul := mul_le_mul_of_nonneg_right hcoef hN2
            have hνN : 0 ≤ ν * N := by positivity
            have hmul2 := mul_le_mul_of_nonneg_right hinter_lb hνN
            have heq1 : (ν ^ 2 / 2) * N ^ 2 = (ν * N / 2) * (ν * N) := by ring
            linarith [hmul, hmul2, heq1]
          have hnonneg1 : 0 ≤ ∑ v ∈ Sc, (nplus v : ℝ) :=
            Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
          have hnonneg2 : 0 ≤ ∑ v ∈ Tc, (nminus v : ℝ) :=
            Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
          linarith [hR_le, hstep, hsum_lb, he_upper, hnonneg1, hnonneg2]
  have hreal : (∑ v ∈ S, (nplus v : ℝ)) + (∑ v ∈ T, (nminus v : ℝ)) ≤
      (∑ v : V, (nplus v : ℝ)) + ((D.filter (fun p => p.1 ∈ S ∧ p.2 ∈ T)).card : ℝ) := by
    rw [← he]
    linarith [hmain, haS, hbT, hsumR]
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  simpa [he] using hreal

end CutMain

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L33
