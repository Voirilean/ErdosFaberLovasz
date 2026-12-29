import Mathlib
import ErdosFaberLovasz.Specs.Thm39RegPartAux

/-!
# Kühn–Osthus Lemma 5.1 (second half): the reduced digraph is a robust outexpander

We prove `ErdosFaberLovasz.Specs.Thm39RegPartAux.ReducedExpanderStatement`: if `D` is a
robust `(ν, τ)`-outexpander on `V` and `(D, G', P)` is a clean regularity partition of `D`
with parameters `d, ε` (clusters `P.cl i` of equal size `m ≥ 1`, exceptional set of size at
most `ε n`, `G' ⊆ D` preserving degrees up to `(d + ε) n`, no arcs of `G'` inside a cluster,
and every arc of `G'` running between clusters `i ≠ j` witnessing that `(P.cl i, P.cl j)` is
`ε`-regular in `D` of density at least `d`), then the reduced digraph
`R = reducedDigraph ε d P D` is a robust `(ν / 2, 2 τ)`-outexpander.

This is the expander half of Lemma 5.1 of Kühn–Osthus (`arXiv:1202.6219`), originally
Lemma 14 of Kühn–Osthus–Treglown (2010).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.ReducedExpander.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39RegPartAux

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma dIn_eq_card_inNbrs (D : Finset (V × V)) (v : V) :
    dIn D v = (inNbrs D v).card := by
  unfold dIn inNbrs
  refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rcases a with ⟨u, w⟩
    rcases ha with ⟨ha1, rfl⟩
    exact ha1
  · intro a1 ha1 a2 ha2 hEq
    simp only [Finset.mem_filter] at ha1 ha2
    exact Prod.ext hEq (ha1.2.trans ha2.2.symm)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨(u, v), by simp [hu], rfl⟩

private lemma inNbrs_mono {G' G : Finset (V × V)} (hsub : G' ⊆ G) (v : V) :
    inNbrs G' v ⊆ inNbrs G v := by
  intro u hu
  simp only [inNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact hsub hu

private lemma inNbrs_inter_lower {G' G : Finset (V × V)} (hsub : G' ⊆ G)
    (U : Finset V) (v : V) :
    ((inNbrs G v ∩ U).card : ℝ) ≤
      ((inNbrs G' v ∩ U).card : ℝ) + ((dIn G v : ℝ) - (dIn G' v : ℝ)) := by
  have hmono : inNbrs G' v ⊆ inNbrs G v := inNbrs_mono hsub v
  have hsub_u : inNbrs G v ∩ U ⊆ (inNbrs G' v ∩ U) ∪ (inNbrs G v \ inNbrs G' v) := by
    intro u hu
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hu ⊢
    by_cases h : u ∈ inNbrs G' v
    · exact Or.inl ⟨h, hu.2⟩
    · exact Or.inr ⟨hu.1, h⟩
  have hcard : (inNbrs G v ∩ U).card ≤
      (inNbrs G' v ∩ U).card + (inNbrs G v \ inNbrs G' v).card :=
    le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
  have hsdiff : (inNbrs G v \ inNbrs G' v).card = dIn G v - dIn G' v := by
    rw [Finset.card_sdiff hmono, dIn_eq_card_inNbrs, dIn_eq_card_inNbrs]
  have hdle : dIn G' v ≤ dIn G v := by
    rw [dIn_eq_card_inNbrs, dIn_eq_card_inNbrs]
    exact Finset.card_le_card hmono
  have hcast : ((inNbrs G v ∩ U).card : ℝ) ≤
      ((inNbrs G' v ∩ U).card : ℝ) + ((dIn G v - dIn G' v : ℕ) : ℝ) := by
    exact_mod_cast (hsdiff ▸ hcard)
  rw [Nat.cast_sub hdle] at hcast
  exact hcast

private lemma cl_pairwise_disjoint {L m : ℕ} (P : EqualPartition V L m) :
    ∀ i j : Fin L, i ≠ j → Disjoint (P.cl i) (P.cl j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro v hvi hvj
  simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
  exact hij (Option.some.inj (hvi.symm.trans hvj))

private lemma exc_disjoint_cl {L m : ℕ} (P : EqualPartition V L m) (i : Fin L) :
    Disjoint P.exc (P.cl i) := by
  rw [Finset.disjoint_left]
  intro v hve hvi
  simp only [EqualPartition.exc, EqualPartition.cl, Finset.mem_filter, Finset.mem_univ,
    true_and] at hve hvi
  rw [hve] at hvi
  exact Option.noConfusion hvi

private lemma card_biUnion_cl {L m : ℕ} (P : EqualPartition V L m) (S : Finset (Fin L)) :
    (S.biUnion P.cl).card = S.card * m := by
  rw [Finset.card_biUnion (fun i _ j _ hij => cl_pairwise_disjoint P i j hij)]
  have hsum : ∑ i ∈ S, (P.cl i).card = ∑ _i ∈ S, m :=
    Finset.sum_congr rfl (fun i _ => P.hcard i)
  rw [hsum, Finset.sum_const, smul_eq_mul]

private lemma partition_card_eq {L m : ℕ} (P : EqualPartition V L m) :
    Fintype.card V = P.exc.card + L * m := by
  have huniv : (Finset.univ : Finset V) = P.exc ∪ Finset.univ.biUnion P.cl := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_iff,
      EqualPartition.exc, EqualPartition.cl, Finset.mem_filter, true_and]
    cases h : P.color v with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨i, rfl⟩
  have hdisj : Disjoint P.exc (Finset.univ.biUnion P.cl) := by
    rw [Finset.disjoint_biUnion_right]
    intro i _
    exact exc_disjoint_cl P i
  have hcard := congrArg Finset.card huniv
  rw [Finset.card_univ, Finset.card_union_of_disjoint hdisj, card_biUnion_cl,
    Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

private lemma exists_mem_cl_of_not_mem_exc {L m : ℕ} (P : EqualPartition V L m) {x : V}
    (hx : x ∉ P.exc) : ∃ j : Fin L, x ∈ P.cl j := by
  cases hc : P.color x with
  | none =>
      exfalso
      exact hx (by
        simp only [EqualPartition.exc, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hc)
  | some j =>
      exact ⟨j, by
        simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hc⟩

end Helpers

theorem reduced_expander : ReducedExpanderStatement := by
  intro V _ _ D G' ν τ d ε L m P hν hντ h2τ hε0 hε12 hεν hdεν hL hm hExp hClean
  unfold IsCleanRegPartition at hClean
  obtain ⟨hexc_card, hG'subD, hdeg, hnoIntra, hpairClause⟩ := hClean
  set R : Finset (Fin L × Fin L) := reducedDigraph ε d P D
  have hτ_pos : 0 < τ := lt_of_lt_of_le hν hντ
  have hpart : Fintype.card V = P.exc.card + L * m := partition_card_eq P
  have hLm_pos_nat : 0 < L * m := Nat.mul_pos (by omega) hm
  have hn_pos_nat : 0 < Fintype.card V := by omega
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn_pos_nat
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hLm_le : (L : ℝ) * (m : ℝ) ≤ (Fintype.card V : ℝ) := by
    have h1 : L * m ≤ Fintype.card V := by omega
    exact_mod_cast h1
  have hLm_ge : (1 - ε) * (Fintype.card V : ℝ) ≤ (L : ℝ) * (m : ℝ) := by
    have h1 : (Fintype.card V : ℝ) = (P.exc.card : ℝ) + (L : ℝ) * (m : ℝ) := by
      exact_mod_cast hpart
    linarith
  refine ⟨by linarith, h2τ, ?_⟩
  intro S hS_lo hS_hi
  rw [Fintype.card_fin] at hS_lo hS_hi ⊢
  set U : Finset V := S.biUnion P.cl
  have hU_card : (U.card : ℝ) = (S.card : ℝ) * (m : ℝ) := by
    exact_mod_cast card_biUnion_cl P S
  have hU_lo : τ * (Fintype.card V : ℝ) ≤ (U.card : ℝ) := by
    rw [hU_card]
    have h1 : 2 * τ * (1 - ε) * (Fintype.card V : ℝ) ≤ (S.card : ℝ) * (m : ℝ) := by
      calc 2 * τ * (1 - ε) * (Fintype.card V : ℝ)
          = 2 * τ * ((1 - ε) * (Fintype.card V : ℝ)) := by ring
        _ ≤ 2 * τ * ((L : ℝ) * (m : ℝ)) := by
            apply mul_le_mul_of_nonneg_left hLm_ge
            linarith
        _ = (2 * τ * (L : ℝ)) * (m : ℝ) := by ring
        _ ≤ (S.card : ℝ) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hS_lo (le_of_lt hm_pos)
    have h2 : τ ≤ 2 * τ * (1 - ε) := by
      have hτ0 : 0 ≤ τ := le_of_lt hτ_pos
      have hmul : τ * (1 / 2) ≤ τ * (1 - ε) := mul_le_mul_of_nonneg_left (by linarith) hτ0
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right h2 (le_of_lt hn_pos)) h1
  have hU_hi : (U.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) := by
    rw [hU_card]
    have h1 : (S.card : ℝ) * (m : ℝ) ≤ (1 - 2 * τ) * (Fintype.card V : ℝ) := by
      calc (S.card : ℝ) * (m : ℝ)
          ≤ ((1 - 2 * τ) * (L : ℝ)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hS_hi (le_of_lt hm_pos)
        _ = (1 - 2 * τ) * ((L : ℝ) * (m : ℝ)) := by ring
        _ ≤ (1 - 2 * τ) * (Fintype.card V : ℝ) := by
            apply mul_le_mul_of_nonneg_left hLm_le
            linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hn_pos))
  have hRN_G := hExp.2.2 U hU_lo hU_hi
  set T : Finset (Fin L) := robustOutNbrs (ν / 2) R S
  have hsub : robustOutNbrs ν D U ⊆ P.exc ∪ T.biUnion P.cl := by
    intro x hx
    by_cases hxe : x ∈ P.exc
    · exact Finset.mem_union_left _ hxe
    · refine Finset.mem_union_right _ ?_
      obtain ⟨j, hxj⟩ := exists_mem_cl_of_not_mem_exc P hxe
      have hxRN : ν * (Fintype.card V : ℝ) ≤ ((inNbrs D x ∩ U).card : ℝ) := by
        simpa only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and] using hx
      have hlower : (ν / 2) * (Fintype.card V : ℝ) ≤ ((inNbrs G' x ∩ U).card : ℝ) := by
        have hstep := inNbrs_inter_lower hG'subD U x
        have hdIn := (hdeg x).2
        have hsub' : ((inNbrs D x ∩ U).card : ℝ) - ((dIn D x : ℝ) - (dIn G' x : ℝ)) ≤
            ((inNbrs G' x ∩ U).card : ℝ) := by linarith
        have h3 : ν * (Fintype.card V : ℝ) - (d + ε) * (Fintype.card V : ℝ) ≤
            ((inNbrs G' x ∩ U).card : ℝ) := by linarith
        have h4 : (ν - d - ε) * (Fintype.card V : ℝ) =
            ν * (Fintype.card V : ℝ) - (d + ε) * (Fintype.card V : ℝ) := by ring
        have h5 : (ν / 2) * (Fintype.card V : ℝ) ≤
            (ν - d - ε) * (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hn_pos)
        linarith
      set A : Finset (Fin L) := inNbrs R j ∩ S
      have hsubA : inNbrs G' x ∩ U ⊆ A.biUnion P.cl := by
        intro u hu
        obtain ⟨huG', huU⟩ := Finset.mem_inter.mp hu
        simp only [inNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at huG'
        obtain ⟨i, hiS, hui⟩ := Finset.mem_biUnion.mp huU
        have hij : i ≠ j := by
          rintro rfl
          exact hnoIntra i (u, x) huG' hui hxj
        have hcl := hpairClause i j hij (u, x) huG' hui hxj
        have hRij : (i, j) ∈ R := by
          simp only [R, reducedDigraph, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hij, hcl⟩
        have hiA : i ∈ A := by
          refine Finset.mem_inter.mpr ⟨?_, hiS⟩
          simp only [inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hRij
        exact Finset.mem_biUnion.mpr ⟨i, hiA, hui⟩
      have hcard_le : ((inNbrs G' x ∩ U).card : ℝ) ≤ (A.card : ℝ) * (m : ℝ) := by
        have h1 : (inNbrs G' x ∩ U).card ≤ (A.biUnion P.cl).card := Finset.card_le_card hsubA
        have h2 : (A.biUnion P.cl).card = A.card * m := card_biUnion_cl P A
        rw [h2] at h1
        exact_mod_cast h1
      have hAm : (ν / 2) * (L : ℝ) * (m : ℝ) ≤ (A.card : ℝ) * (m : ℝ) := by
        have h1 : (ν / 2) * (L : ℝ) * (m : ℝ) = (ν / 2) * ((L : ℝ) * (m : ℝ)) := by ring
        have h2 : (ν / 2) * ((L : ℝ) * (m : ℝ)) ≤ (ν / 2) * (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_left hLm_le (by linarith)
        linarith
      have hAcard : (ν / 2) * (L : ℝ) ≤ (A.card : ℝ) :=
        le_of_mul_le_mul_right hAm hm_pos
      have hjT : j ∈ T := by
        have h1 : (ν / 2) * (L : ℝ) ≤ ((inNbrs R j ∩ S).card : ℝ) := by
          simpa only [A] using hAcard
        simpa only [T, robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
          Fintype.card_fin] using h1
      exact Finset.mem_biUnion.mpr ⟨j, hjT, hxj⟩
  have hRN_le : (robustOutNbrs ν D U).card ≤ P.exc.card + T.card * m := by
    calc (robustOutNbrs ν D U).card
        ≤ (P.exc ∪ T.biUnion P.cl).card := Finset.card_le_card hsub
      _ ≤ P.exc.card + (T.biUnion P.cl).card := Finset.card_union_le _ _
      _ = P.exc.card + T.card * m := by rw [card_biUnion_cl]
  have hRN_le_real : ((robustOutNbrs ν D U).card : ℝ) ≤
      (P.exc.card : ℝ) + (T.card : ℝ) * (m : ℝ) := by
    exact_mod_cast hRN_le
  have hTm : ((S.card : ℝ) + (ν / 2) * (L : ℝ)) * (m : ℝ) ≤ (T.card : ℝ) * (m : ℝ) := by
    have h1 : (ν / 2) * (L : ℝ) * (m : ℝ) ≤ (ν / 2) * (Fintype.card V : ℝ) := by
      have := mul_le_mul_of_nonneg_left hLm_le (show (0 : ℝ) ≤ ν / 2 by linarith)
      linarith
    have h2 : (ν / 2) * (Fintype.card V : ℝ) ≤ (ν - ε) * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hn_pos)
    have h3 : (S.card : ℝ) * (m : ℝ) + ν * (Fintype.card V : ℝ) ≤
        (P.exc.card : ℝ) + (T.card : ℝ) * (m : ℝ) := by
      rw [← hU_card]
      linarith
    have h5 : (S.card : ℝ) * (m : ℝ) + (ν - ε) * (Fintype.card V : ℝ) ≤
        (T.card : ℝ) * (m : ℝ) := by linarith
    have h6 : (S.card : ℝ) * (m : ℝ) + (ν / 2) * (Fintype.card V : ℝ) ≤
        (T.card : ℝ) * (m : ℝ) := by linarith
    have h8 : ((S.card : ℝ) + (ν / 2) * (L : ℝ)) * (m : ℝ) =
        (S.card : ℝ) * (m : ℝ) + (ν / 2) * (L : ℝ) * (m : ℝ) := by ring
    rw [h8]
    linarith
  exact le_of_mul_le_mul_right hTm hm_pos

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.ReducedExpander.Main
