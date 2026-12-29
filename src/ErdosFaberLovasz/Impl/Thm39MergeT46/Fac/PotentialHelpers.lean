import Mathlib
import ErdosFaberLovasz.Specs.Thm39MergeT46Aux

/-!
# Exponential-potential, Markov, and regularity-inheritance helpers

Supports `PathAbsorb.lean` with:
1. One-step increment identities for the exponential potentials `potA` / `potB`.
2. Generic Finset averaging (`exists_min_inc`) and Markov half-set (`card_good_inc`).
3. Edge extraction in `ε`-regular pairs (`exists_arc_of_epsRegular`).
4. Extracting minimum degree bounds from exponential potential bounds (`deg_lb_of_potA_bound`).
5. Inheriting `IsSuperregular ε_out p` and `IsEpsRegular (2 * ε)` under small vertex deletions.
-/

namespace ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.PotentialHelpers

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

section PairArcCardHelpers

variable {V : Type} [DecidableEq V]

lemma pairArcCard_singleton_left (G' : Finset (V × V)) (a : V) (S : Finset V) :
    pairArcCard G' {a} S = (S.filter (fun v => (a, v) ∈ G')).card := by
  unfold pairArcCard
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_singleton] at hp ⊢
    exact ⟨hp.2.2, by rw [← hp.2.1]; exact hp.1⟩
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_singleton] at hp₁ hp₂
    exact Prod.ext (hp₁.2.1.trans hp₂.2.1.symm) h
  · intro v hv
    simp only [Finset.mem_filter] at hv
    exact ⟨(a, v), Finset.mem_filter.mpr ⟨hv.2, Finset.mem_singleton_self a, hv.1⟩, rfl⟩

lemma pairArcCard_singleton_right (G' : Finset (V × V)) (S : Finset V) (b : V) :
    pairArcCard G' S {b} = (S.filter (fun u => (u, b) ∈ G')).card := by
  unfold pairArcCard
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_singleton] at hp ⊢
    exact ⟨hp.2.1, by rw [← hp.2.2]; exact hp.1⟩
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_singleton] at hp₁ hp₂
    exact Prod.ext h (hp₁.2.2.trans hp₂.2.2.symm)
  · intro u hu
    simp only [Finset.mem_filter] at hu
    exact ⟨(u, b), Finset.mem_filter.mpr ⟨hu.2, hu.1, Finset.mem_singleton_self b⟩, rfl⟩

lemma pairArcCard_insert_right (G' : Finset (V × V)) (a v : V) (S : Finset V) (hv : v ∉ S) :
    pairArcCard G' {a} (insert v S) =
      pairArcCard G' {a} S + if (a, v) ∈ G' then 1 else 0 := by
  rw [pairArcCard_singleton_left, pairArcCard_singleton_left, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_not_mem (fun hm => hv (Finset.mem_filter.mp hm).1)]
  · simp

lemma pairArcCard_insert_left (G' : Finset (V × V)) (u b : V) (S : Finset V) (hu : u ∉ S) :
    pairArcCard G' (insert u S) {b} =
      pairArcCard G' S {b} + if (u, b) ∈ G' then 1 else 0 := by
  rw [pairArcCard_singleton_right, pairArcCard_singleton_right, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_not_mem (fun hm => hu (Finset.mem_filter.mp hm).1)]
  · simp

lemma pairArcCard_sdiff_right (G' : Finset (V × V)) (a : V) (B D' : Finset V) (hD' : D' ⊆ B) :
    pairArcCard G' {a} (B \ D') + pairArcCard G' {a} D' = pairArcCard G' {a} B := by
  rw [pairArcCard_singleton_left, pairArcCard_singleton_left, pairArcCard_singleton_left]
  have hdisj : Disjoint ((B \ D').filter (fun v => (a, v) ∈ G')) (D'.filter (fun v => (a, v) ∈ G')) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.sdiff_disjoint
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, Finset.sdiff_union_of_subset hD']

lemma pairArcCard_sdiff_left (G' : Finset (V × V)) (A D : Finset V) (b : V) (hD : D ⊆ A) :
    pairArcCard G' (A \ D) {b} + pairArcCard G' D {b} = pairArcCard G' A {b} := by
  rw [pairArcCard_singleton_right, pairArcCard_singleton_right, pairArcCard_singleton_right]
  have hdisj : Disjoint ((A \ D).filter (fun u => (u, b) ∈ G')) (D.filter (fun u => (u, b) ∈ G')) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.sdiff_disjoint
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, Finset.sdiff_union_of_subset hD]

lemma pairArcCard_mono_right (G' : Finset (V × V)) (a : V) {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    pairArcCard G' {a} S₁ ≤ pairArcCard G' {a} S₂ := by
  rw [pairArcCard_singleton_left, pairArcCard_singleton_left]
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma pairArcCard_mono_left (G' : Finset (V × V)) {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (b : V) :
    pairArcCard G' S₁ {b} ≤ pairArcCard G' S₂ {b} := by
  rw [pairArcCard_singleton_right, pairArcCard_singleton_right]
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

end PairArcCardHelpers

section ExponentialPotential

variable {V : Type} [DecidableEq V]

/-- Exponential potential tracking how many out-neighbors of each `a ∈ A` have been deleted in `D'`. -/
def potA (G' : Finset (V × V)) (A D' : Finset V) : ℝ :=
  ∑ a ∈ A, (2 : ℝ) ^ (pairArcCard G' {a} D')

/-- Exponential potential tracking how many in-neighbors of each `b ∈ B` have been deleted in `D`. -/
def potB (G' : Finset (V × V)) (B D : Finset V) : ℝ :=
  ∑ b ∈ B, (2 : ℝ) ^ (pairArcCard G' D {b})

/-- One-step increment of `potA` upon inserting `v` into `D'`. -/
def incA (G' : Finset (V × V)) (A D' : Finset V) (v : V) : ℝ :=
  ∑ a ∈ A.filter (fun a => (a, v) ∈ G'), (2 : ℝ) ^ (pairArcCard G' {a} D')

/-- One-step increment of `potB` upon inserting `u` into `D`. -/
def incB (G' : Finset (V × V)) (B D : Finset V) (u : V) : ℝ :=
  ∑ b ∈ B.filter (fun b => (u, b) ∈ G'), (2 : ℝ) ^ (pairArcCard G' D {b})

lemma potA_empty (G' : Finset (V × V)) (A : Finset V) :
    potA G' A ∅ = (A.card : ℝ) := by
  simp [potA, pairArcCard]

lemma potB_empty (G' : Finset (V × V)) (B : Finset V) :
    potB G' B ∅ = (B.card : ℝ) := by
  simp [potB, pairArcCard]

lemma potA_pos (G' : Finset (V × V)) (A D' : Finset V) (hA : A.Nonempty) :
    0 < potA G' A D' := by
  apply Finset.sum_pos
  · intro a _; positivity
  · exact hA

lemma potB_pos (G' : Finset (V × V)) (B D : Finset V) (hB : B.Nonempty) :
    0 < potB G' B D := by
  apply Finset.sum_pos
  · intro b _; positivity
  · exact hB

lemma incA_nonneg (G' : Finset (V × V)) (A D' : Finset V) (v : V) :
    0 ≤ incA G' A D' v :=
  Finset.sum_nonneg (fun _ _ => by positivity)

lemma incB_nonneg (G' : Finset (V × V)) (B D : Finset V) (u : V) :
    0 ≤ incB G' B D u :=
  Finset.sum_nonneg (fun _ _ => by positivity)

lemma potA_insert (G' : Finset (V × V)) (A D' : Finset V) {v : V} (hv : v ∉ D') :
    potA G' A (insert v D') = potA G' A D' + incA G' A D' v := by
  unfold potA incA
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pairArcCard_insert_right G' a v D' hv]
  split_ifs with h
  · rw [pow_succ]; ring
  · simp

lemma potB_insert (G' : Finset (V × V)) (B D : Finset V) {u : V} (hu : u ∉ D) :
    potB G' B (insert u D) = potB G' B D + incB G' B D u := by
  unfold potB incB
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pairArcCard_insert_left G' u b D hu]
  split_ifs with h
  · rw [pow_succ]; ring
  · simp

lemma sum_incA_le (G' : Finset (V × V)) (A D' C : Finset V) {M_deg : ℝ}
    (hdeg : ∀ a ∈ A, (pairArcCard G' {a} C : ℝ) ≤ M_deg) :
    ∑ v ∈ C, incA G' A D' v ≤ M_deg * potA G' A D' := by
  have hswap : ∑ v ∈ C, incA G' A D' v =
      ∑ a ∈ A, (2 : ℝ) ^ (pairArcCard G' {a} D') * (pairArcCard G' {a} C : ℝ) := by
    unfold incA
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      ← pairArcCard_singleton_left]
  rw [hswap, potA, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [mul_comm M_deg]
  exact mul_le_mul_of_nonneg_left (hdeg a ha) (by positivity)

lemma sum_incB_le (G' : Finset (V × V)) (B D C : Finset V) {M_deg : ℝ}
    (hdeg : ∀ b ∈ B, (pairArcCard G' C {b} : ℝ) ≤ M_deg) :
    ∑ u ∈ C, incB G' B D u ≤ M_deg * potB G' B D := by
  have hswap : ∑ u ∈ C, incB G' B D u =
      ∑ b ∈ B, (2 : ℝ) ^ (pairArcCard G' D {b}) * (pairArcCard G' C {b} : ℝ) := by
    unfold incB
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      ← pairArcCard_singleton_right]
  rw [hswap, potB, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [mul_comm M_deg]
  exact mul_le_mul_of_nonneg_left (hdeg b hb) (by positivity)

/-- Generic Finset averaging: some element achieves at most the average value. -/
lemma exists_min_inc {α : Type*} [DecidableEq α] (C : Finset α) (f : α → ℝ) {B : ℝ}
    (hC : C.Nonempty) (hsum : ∑ x ∈ C, f x ≤ B) :
    ∃ x ∈ C, f x ≤ B / (C.card : ℝ) := by
  by_contra h
  push_neg at h
  have hpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
  have hgt : B < ∑ x ∈ C, f x := by
    calc B = (C.card : ℝ) * (B / (C.card : ℝ)) := by field_simp
      _ = ∑ _x ∈ C, (B / (C.card : ℝ)) := by simp
      _ < ∑ x ∈ C, f x := Finset.sum_lt_sum_of_nonempty hC h
  linarith

/-- Generic Markov half-set: at least half of `C` has `f x ≤ 2 * B / |C|`. -/
lemma card_good_inc {α : Type*} [DecidableEq α] (C : Finset α) (f : α → ℝ) {B : ℝ}
    (hC : C.Nonempty) (hf : ∀ x ∈ C, 0 ≤ f x) (hsum : ∑ x ∈ C, f x ≤ B) :
    (C.card : ℝ) / 2 ≤ ((C.filter (fun x => f x ≤ 2 * B / (C.card : ℝ))).card : ℝ) := by
  set Good := C.filter (fun x => f x ≤ 2 * B / (C.card : ℝ))
  set Bad := C.filter (fun x => ¬ (f x ≤ 2 * B / (C.card : ℝ)))
  have hpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
  have hpart : Good.card + Bad.card = C.card := Finset.filter_card_add_filter_neg_card_eq_card _
  by_contra hlt
  push_neg at hlt
  have hBad_gt : (C.card : ℝ) / 2 < (Bad.card : ℝ) := by
    have hpartR : (Good.card : ℝ) + (Bad.card : ℝ) = (C.card : ℝ) := by exact_mod_cast hpart
    linarith
  have hBad_ne : Bad.Nonempty := by
    apply Finset.card_pos.mp
    have : (0 : ℝ) < (Bad.card : ℝ) := lt_trans (by positivity) hBad_gt
    exact_mod_cast this
  have hsum_bad : B < ∑ x ∈ Bad, f x := by
    have h1 : (Bad.card : ℝ) * (2 * B / (C.card : ℝ)) < ∑ x ∈ Bad, f x := by
      calc (Bad.card : ℝ) * (2 * B / (C.card : ℝ))
          = ∑ _x ∈ Bad, (2 * B / (C.card : ℝ)) := by simp
        _ < ∑ x ∈ Bad, f x := Finset.sum_lt_sum_of_nonempty hBad_ne fun x hx => by
            have := (Finset.mem_filter.mp hx).2
            linarith
    have hB_nonneg : 0 ≤ B := le_trans (Finset.sum_nonneg hf) hsum
    have h2 : B ≤ (Bad.card : ℝ) * (2 * B / (C.card : ℝ)) := by
      have hmul : (C.card : ℝ) / 2 * (2 * B / (C.card : ℝ)) = B := by field_simp; ring
      calc B = (C.card : ℝ) / 2 * (2 * B / (C.card : ℝ)) := hmul.symm
        _ ≤ (Bad.card : ℝ) * (2 * B / (C.card : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_of_lt hBad_gt) (by positivity)
    linarith
  have hle_all : ∑ x ∈ Bad, f x ≤ ∑ x ∈ C, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ C) (fun x hx _ => hf x hx)
  linarith

/-- Extract a pointwise bound `pairArcCard G' {a} D' < p * |A| / 2` from an exponential
potential bound `potA G' A D' ≤ |A| * exp (0.04 * p * |A|)`. -/
lemma deg_lb_of_potA_bound (G' : Finset (V × V)) (A D' : Finset V) {p : ℝ}
    (hp0 : 0 < p) (hA_lb : 100 / p ^ 2 ≤ (A.card : ℝ))
    (hpot : potA G' A D' ≤ (A.card : ℝ) * Real.exp (0.04 * p * (A.card : ℝ))) :
    ∀ a ∈ A, (pairArcCard G' {a} D' : ℝ) < p * (A.card : ℝ) / 2 := by
  intro a ha
  by_contra hge
  push_neg at hge
  have hterm : (2 : ℝ) ^ (pairArcCard G' {a} D') ≤ potA G' A D' :=
    Finset.single_le_sum (f := fun x => (2 : ℝ) ^ (pairArcCard G' {x} D'))
      (fun _ _ => by positivity) ha
  have hpow_exp : Real.exp ((pairArcCard G' {a} D' : ℝ) * Real.log 2) =
      (2 : ℝ) ^ (pairArcCard G' {a} D') := by
    rw [← Real.rpow_natCast (2 : ℝ), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hApos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hA_lb
  have hexp_ge : Real.exp (0.34 * p * (A.card : ℝ)) ≤ (2 : ℝ) ^ (pairArcCard G' {a} D') := by
    rw [← hpow_exp]
    apply Real.exp_le_exp.mpr
    have h1 : (p * (A.card : ℝ) / 2) * 0.69 ≤ (pairArcCard G' {a} D' : ℝ) * Real.log 2 := by
      have hmul1 : (p * (A.card : ℝ) / 2) * 0.69 ≤ (pairArcCard G' {a} D' : ℝ) * 0.69 := by
        nlinarith
      have hmul2 : (pairArcCard G' {a} D' : ℝ) * 0.69 ≤ (pairArcCard G' {a} D' : ℝ) * Real.log 2 := by
        exact mul_le_mul_of_nonneg_left (le_of_lt hlog2) (Nat.cast_nonneg _)
      linarith
    nlinarith
  have hcomb : Real.exp (0.34 * p * (A.card : ℝ)) ≤
      (A.card : ℝ) * Real.exp (0.04 * p * (A.card : ℝ)) :=
    le_trans hexp_ge (le_trans hterm hpot)
  have hdiff : Real.exp (0.3 * p * (A.card : ℝ)) ≤ (A.card : ℝ) := by
    have hsplit : Real.exp (0.34 * p * (A.card : ℝ)) =
        Real.exp (0.3 * p * (A.card : ℝ)) * Real.exp (0.04 * p * (A.card : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit] at hcomb
    exact le_of_mul_le_mul_right hcomb (Real.exp_pos _)
  have hquad : (0.3 * p * (A.card : ℝ)) ^ 2 / 2 < Real.exp (0.3 * p * (A.card : ℝ)) := by
    have hx : 0 ≤ 0.3 * p * (A.card : ℝ) := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hx 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hcontra : (A.card : ℝ) < (0.3 * p * (A.card : ℝ)) ^ 2 / 2 := by
    have hp2 : 100 ≤ p ^ 2 * (A.card : ℝ) := by
      have := (div_le_iff₀ (pow_pos hp0 2)).mp hA_lb
      linarith
    nlinarith
  linarith

/-- Symmetric version for `potB`. -/
lemma deg_lb_of_potB_bound (G' : Finset (V × V)) (B D : Finset V) {p : ℝ}
    (hp0 : 0 < p) (hB_lb : 100 / p ^ 2 ≤ (B.card : ℝ))
    (hpot : potB G' B D ≤ (B.card : ℝ) * Real.exp (0.04 * p * (B.card : ℝ))) :
    ∀ b ∈ B, (pairArcCard G' D {b} : ℝ) < p * (B.card : ℝ) / 2 := by
  intro b hb
  by_contra hge
  push_neg at hge
  have hterm : (2 : ℝ) ^ (pairArcCard G' D {b}) ≤ potB G' B D :=
    Finset.single_le_sum (f := fun x => (2 : ℝ) ^ (pairArcCard G' D {x}))
      (fun _ _ => by positivity) hb
  have hpow_exp : Real.exp ((pairArcCard G' D {b} : ℝ) * Real.log 2) =
      (2 : ℝ) ^ (pairArcCard G' D {b}) := by
    rw [← Real.rpow_natCast (2 : ℝ), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hBpos : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hB_lb
  have hexp_ge : Real.exp (0.34 * p * (B.card : ℝ)) ≤ (2 : ℝ) ^ (pairArcCard G' D {b}) := by
    rw [← hpow_exp]
    apply Real.exp_le_exp.mpr
    have h1 : (p * (B.card : ℝ) / 2) * 0.69 ≤ (pairArcCard G' D {b} : ℝ) * Real.log 2 := by
      have hmul1 : (p * (B.card : ℝ) / 2) * 0.69 ≤ (pairArcCard G' D {b} : ℝ) * 0.69 := by
        nlinarith
      have hmul2 : (pairArcCard G' D {b} : ℝ) * 0.69 ≤ (pairArcCard G' D {b} : ℝ) * Real.log 2 := by
        exact mul_le_mul_of_nonneg_left (le_of_lt hlog2) (Nat.cast_nonneg _)
      linarith
    nlinarith
  have hcomb : Real.exp (0.34 * p * (B.card : ℝ)) ≤
      (B.card : ℝ) * Real.exp (0.04 * p * (B.card : ℝ)) :=
    le_trans hexp_ge (le_trans hterm hpot)
  have hdiff : Real.exp (0.3 * p * (B.card : ℝ)) ≤ (B.card : ℝ) := by
    have hsplit : Real.exp (0.34 * p * (B.card : ℝ)) =
        Real.exp (0.3 * p * (B.card : ℝ)) * Real.exp (0.04 * p * (B.card : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit] at hcomb
    exact le_of_mul_le_mul_right hcomb (Real.exp_pos _)
  have hquad : (0.3 * p * (B.card : ℝ)) ^ 2 / 2 < Real.exp (0.3 * p * (B.card : ℝ)) := by
    have hx : 0 ≤ 0.3 * p * (B.card : ℝ) := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hx 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hcontra : (B.card : ℝ) < (0.3 * p * (B.card : ℝ)) ^ 2 / 2 := by
    have hp2 : 100 ≤ p ^ 2 * (B.card : ℝ) := by
      have := (div_le_iff₀ (pow_pos hp0 2)).mp hB_lb
      linarith
    nlinarith
  linarith

end ExponentialPotential

section RegularityInheritance

variable {V : Type} [DecidableEq V]

/-- An `ε`-regular pair `(X0, Y0)` of density `≥ d > ε` has an arc between any subsets `X, Y`
of size `≥ ε |X0|, ε |Y0|`. -/
lemma exists_arc_of_epsRegular {ε d : ℝ} (hεd : ε < d)
    (G' : Finset (V × V)) (X0 Y0 X Y : Finset V)
    (hreg : IsEpsRegular ε G' X0 Y0) (hdens : d ≤ pairDensity G' X0 Y0)
    (hX : X ⊆ X0) (hY : Y ⊆ Y0)
    (hXsz : ε * (X0.card : ℝ) ≤ (X.card : ℝ))
    (hYsz : ε * (Y0.card : ℝ) ≤ (Y.card : ℝ))
    (hXne : X.Nonempty) (hYne : Y.Nonempty) :
    ∃ u ∈ X, ∃ v ∈ Y, (u, v) ∈ G' := by
  have h := hreg X Y hX hY hXsz hYsz
  rw [abs_le] at h
  have hpos_dens : 0 < pairDensity G' X Y := by linarith
  unfold pairDensity at hpos_dens
  have hden : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hXne.card_pos) (Nat.cast_pos.mpr hYne.card_pos)
  have hnum : (0 : ℝ) < (pairArcCard G' X Y : ℝ) := (div_pos_iff_of_pos_right hden).mp hpos_dens
  have hcard : 0 < pairArcCard G' X Y := by exact_mod_cast hnum
  obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.mp hcard
  simp only [Finset.mem_filter] at huv
  exact ⟨u, huv.2.1, v, huv.2.2, huv.1⟩

/-- Deleting at most `δ m'` vertices from each side of a `(10ε, p)`-superregular pair `(Va, Vb)`
of size `m'` preserves `(ε_out, p)`-superregularity when `100 ε ≤ ε_out` and `10 δ ≤ ε_out`. -/
lemma isSuperregular_of_subset {ε ε_out p δ : ℝ}
    (hε0 : 0 < ε) (hεout0 : 0 < ε_out) (hεout1 : ε_out < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h100ε : 100 * ε ≤ ε_out) (hδ0 : 0 ≤ δ) (h10δ : 10 * δ ≤ ε_out)
    (G' : Finset (V × V)) (Va Vb A B : Finset V) {m' : ℕ}
    (hm' : 0 < m') (hVa : Va.card = m') (hVb : Vb.card = m')
    (hSR : IsSuperregular (10 * ε) p G' Va Vb)
    (hA : A ⊆ Va) (hB : B ⊆ Vb)
    (hAdel : ((Va \ A).card : ℝ) ≤ δ * (m' : ℝ))
    (hBdel : ((Vb \ B).card : ℝ) ≤ δ * (m' : ℝ)) :
    IsSuperregular ε_out p G' A B := by
  have hm'R : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'
  have hAcard_ge : (1 - δ) * (m' : ℝ) ≤ (A.card : ℝ) := by
    have hs := Finset.card_sdiff_add_card_eq_card hA
    have hsR : ((Va \ A).card : ℝ) + (A.card : ℝ) = (m' : ℝ) := by rw [← hVa]; exact_mod_cast hs
    linarith
  have hBcard_ge : (1 - δ) * (m' : ℝ) ≤ (B.card : ℝ) := by
    have hs := Finset.card_sdiff_add_card_eq_card hB
    have hsR : ((Vb \ B).card : ℝ) + (B.card : ℝ) = (m' : ℝ) := by rw [← hVb]; exact_mod_cast hs
    linarith
  have hAcard_le : (A.card : ℝ) ≤ (m' : ℝ) := by rw [← hVa]; exact_mod_cast Finset.card_le_card hA
  have hBcard_le : (B.card : ℝ) ≤ (m' : ℝ) := by rw [← hVb]; exact_mod_cast Finset.card_le_card hB
  have hhalf_A : (m' : ℝ) / 2 ≤ (A.card : ℝ) := by
    have : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
    calc (m' : ℝ) / 2 = (1 / 2) * (m' : ℝ) := by ring
      _ ≤ (1 - δ) * (m' : ℝ) := mul_le_mul_of_nonneg_right this (le_of_lt hm'R)
      _ ≤ (A.card : ℝ) := hAcard_ge
  have hhalf_B : (m' : ℝ) / 2 ≤ (B.card : ℝ) := by
    have : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
    calc (m' : ℝ) / 2 = (1 / 2) * (m' : ℝ) := by ring
      _ ≤ (1 - δ) * (m' : ℝ) := mul_le_mul_of_nonneg_right this (le_of_lt hm'R)
      _ ≤ (B.card : ℝ) := hBcard_ge
  have h10ε_half : 10 * ε ≤ 1 / 2 := by linarith
  have hAB_reg := hSR.1.1 A B hA hB
    (by rw [hVa]; exact le_trans (mul_le_mul_of_nonneg_right h10ε_half (le_of_lt hm'R)) (by linarith))
    (by rw [hVb]; exact le_trans (mul_le_mul_of_nonneg_right h10ε_half (le_of_lt hm'R)) (by linarith))
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · -- IsEpsRegular ε_out G' A B
    intro X Y hXA hYB hX hY
    have hX' : 10 * ε * (Va.card : ℝ) ≤ (X.card : ℝ) := by
      rw [hVa]
      have h1 : 10 * ε ≤ ε_out / 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hm'R)
      have h3 := mul_le_mul_of_nonneg_left hhalf_A (le_of_lt hεout0)
      linarith
    have hY' : 10 * ε * (Vb.card : ℝ) ≤ (Y.card : ℝ) := by
      rw [hVb]
      have h1 : 10 * ε ≤ ε_out / 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hm'R)
      have h3 := mul_le_mul_of_nonneg_left hhalf_B (le_of_lt hεout0)
      linarith
    have hXY_reg := hSR.1.1 X Y (hXA.trans hA) (hYB.trans hB) hX' hY'
    rw [abs_le] at hAB_reg hXY_reg ⊢
    constructor <;> linarith
  · -- |pairDensity G' A B - p| ≤ ε_out
    have hdens := hSR.1.2
    rw [abs_le] at hAB_reg hdens ⊢
    constructor <;> linarith
  · -- Out-degree from A to B
    intro a ha
    have hdeg := hSR.2.1 a (hA ha)
    rw [hVb, abs_le] at hdeg
    have hdiff : pairArcCard G' {a} B + pairArcCard G' {a} (Vb \ B) = pairArcCard G' {a} Vb := by
      have h1 := pairArcCard_sdiff_right G' a Vb (Vb \ B) Finset.sdiff_subset
      rwa [Finset.sdiff_sdiff_eq_self hB] at h1
    have hdel_le : (pairArcCard G' {a} (Vb \ B) : ℝ) ≤ ((Vb \ B).card : ℝ) := by
      rw [pairArcCard_singleton_left]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hdiffR : (pairArcCard G' {a} B : ℝ) + (pairArcCard G' {a} (Vb \ B) : ℝ) =
        (pairArcCard G' {a} Vb : ℝ) := by exact_mod_cast hdiff
    have hp_diff_nonneg : 0 ≤ p * ((m' : ℝ) - (B.card : ℝ)) :=
      mul_nonneg hp0 (by linarith)
    have hp_diff_le : p * ((m' : ℝ) - (B.card : ℝ)) ≤ δ * (m' : ℝ) := by
      calc p * ((m' : ℝ) - (B.card : ℝ))
          ≤ 1 * ((m' : ℝ) - (B.card : ℝ)) := mul_le_mul_of_nonneg_right hp1 (by linarith)
        _ ≤ δ * (m' : ℝ) := by linarith
    have hε_bound : (10 * ε + 2 * δ) * (m' : ℝ) ≤ ε_out * (B.card : ℝ) := by
      have h1 : 10 * ε + 2 * δ ≤ ε_out / 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hm'R)
      have h3 := mul_le_mul_of_nonneg_left hhalf_B (le_of_lt hεout0)
      linarith
    have hdel_nonneg : (0 : ℝ) ≤ (pairArcCard G' {a} (Vb \ B) : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  · -- In-degree from A to B
    intro b hb
    have hdeg := hSR.2.2 b (hB hb)
    rw [hVa, abs_le] at hdeg
    have hdiff : pairArcCard G' A {b} + pairArcCard G' (Va \ A) {b} = pairArcCard G' Va {b} := by
      have h1 := pairArcCard_sdiff_left G' Va (Va \ A) b Finset.sdiff_subset
      rwa [Finset.sdiff_sdiff_eq_self hA] at h1
    have hdel_le : (pairArcCard G' (Va \ A) {b} : ℝ) ≤ ((Va \ A).card : ℝ) := by
      rw [pairArcCard_singleton_right]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hdiffR : (pairArcCard G' A {b} : ℝ) + (pairArcCard G' (Va \ A) {b} : ℝ) =
        (pairArcCard G' Va {b} : ℝ) := by exact_mod_cast hdiff
    have hp_diff_nonneg : 0 ≤ p * ((m' : ℝ) - (A.card : ℝ)) :=
      mul_nonneg hp0 (by linarith)
    have hp_diff_le : p * ((m' : ℝ) - (A.card : ℝ)) ≤ δ * (m' : ℝ) := by
      calc p * ((m' : ℝ) - (A.card : ℝ))
          ≤ 1 * ((m' : ℝ) - (A.card : ℝ)) := mul_le_mul_of_nonneg_right hp1 (by linarith)
        _ ≤ δ * (m' : ℝ) := by linarith
    have hε_bound : (10 * ε + 2 * δ) * (m' : ℝ) ≤ ε_out * (A.card : ℝ) := by
      have h1 : 10 * ε + 2 * δ ≤ ε_out / 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hm'R)
      have h3 := mul_le_mul_of_nonneg_left hhalf_A (le_of_lt hεout0)
      linarith
    have hdel_nonneg : (0 : ℝ) ≤ (pairArcCard G' (Va \ A) {b} : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith

/-- Any half-sized subsets `A ⊆ Ca, B ⊆ Cb` of an `ε`-regular pair `(Ca, Cb)` form a
`(2ε)`-regular pair. -/
lemma isEpsRegular_two_eps_of_subset {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (G' : Finset (V × V)) (Ca Cb A B : Finset V)
    (hreg : IsEpsRegular ε G' Ca Cb)
    (hA : A ⊆ Ca) (hB : B ⊆ Cb)
    (hAsz : (Ca.card : ℝ) / 2 ≤ (A.card : ℝ))
    (hBsz : (Cb.card : ℝ) / 2 ≤ (B.card : ℝ)) :
    IsEpsRegular (2 * ε) G' A B := by
  have hAB := hreg A B hA hB
    (by have := mul_le_mul_of_nonneg_right hε_half (Nat.cast_nonneg Ca.card); linarith)
    (by have := mul_le_mul_of_nonneg_right hε_half (Nat.cast_nonneg Cb.card); linarith)
  intro X Y hXA hYB hX hY
  have hX' : ε * (Ca.card : ℝ) ≤ (X.card : ℝ) := by
    have := mul_le_mul_of_nonneg_left hAsz (le_of_lt hε0)
    linarith
  have hY' : ε * (Cb.card : ℝ) ≤ (Y.card : ℝ) := by
    have := mul_le_mul_of_nonneg_left hBsz (le_of_lt hε0)
    linarith
  have hXY := hreg X Y (hXA.trans hA) (hYB.trans hB) hX' hY'
  rw [abs_le] at hAB hXY ⊢
  constructor <;> linarith

end RegularityInheritance

end ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.PotentialHelpers
