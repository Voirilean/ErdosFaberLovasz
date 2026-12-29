import Mathlib
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuRound

/-!
# Finite probability tools for Lemma 3.1 of Kühn–Osthus

Independent fair coins indexed by a finite type, a Chernoff bound for the number of
coordinates where the coin agrees with a prescribed pattern, and independence of events
supported on disjoint sets of coordinates.  The Chernoff bound is derived from
`ErdosFaberLovasz.Specs.Kahn46VuAux.Vu.Revised.sum_lower_tail`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L31.Prob

open scoped BigOperators
open ErdosFaberLovasz.Specs.Kahn46VuAux.Vu (FiniteLaw)

/-- The indicator function of an event (with the classical decidability instance, so
that it matches the one used inside `FiniteLaw.chance`). -/
noncomputable def ind {Ω : Type*} (E : Ω → Prop) (a : Ω) : ℝ :=
  @ite ℝ (E a) (Classical.propDecidable (E a)) 1 0

/-- The fair-coin law on `Bool`. -/
noncomputable def fairBool : FiniteLaw Bool where
  mass _ := 1 / 2
  nonneg _ := by norm_num
  total := by simp

/-- Independent fair coins indexed by the finite type `ι`. -/
noncomputable def coinLaw (ι : Type) [Fintype ι] [DecidableEq ι] : FiniteLaw (ι → Bool) :=
  FiniteLaw.independent fun _ => fairBool

lemma chance_eq_mean_ind {Ω : Type} [Fintype Ω] (p : FiniteLaw Ω) (E : Ω → Prop) :
    p.chance E = p.mean (ind E) := by
  rfl

/-- The mean of a `0`/`1`-valued function of a single fair coin. -/
lemma fairBool_mean_bit (b : Bool) :
    fairBool.mean (fun x => if x = b then (1 : ℝ) else 0) = 1 / 2 := by
  cases b <;> simp [FiniteLaw.mean, fairBool]

lemma fairBool_mean_bit_sq (b : Bool) :
    fairBool.mean (fun x => ((if x = b then (1 : ℝ) else 0) ^ 2)) = 1 / 2 := by
  have h : ∀ x : Bool, ((if x = b then (1 : ℝ) else 0) ^ 2) = (if x = b then (1 : ℝ) else 0) := by
    intro x; split <;> norm_num
  simp only [h]
  exact fairBool_mean_bit b

lemma chance_congr {Ω : Type} [Fintype Ω] (p : FiniteLaw Ω) {E F : Ω → Prop}
    (h : ∀ a, E a ↔ F a) : p.chance E = p.chance F :=
  le_antisymm (FiniteLaw.chance_mono p (fun a ha => (h a).mp ha))
    (FiniteLaw.chance_mono p (fun a ha => (h a).mpr ha))

lemma chance_true {Ω : Type} [Fintype Ω] (p : FiniteLaw Ω) : p.chance (fun _ => True) = 1 := by
  rw [chance_eq_mean_ind]
  have h : ind (fun _ : Ω => True) = fun _ => 1 := by
    funext a
    unfold ind
    rw [if_pos trivial]
  rw [h, FiniteLaw.mean_const]

lemma chance_add_compl {Ω : Type} [Fintype Ω] (p : FiniteLaw Ω) (E : Ω → Prop) :
    p.chance (fun a => ¬ E a) + p.chance E = 1 := by
  rw [chance_eq_mean_ind, chance_eq_mean_ind, ← FiniteLaw.mean_add]
  have h : (fun a => ind (fun a => ¬ E a) a + ind E a) = fun _ => 1 := by
    funext a
    unfold ind
    by_cases hx : E a
    · rw [if_neg (not_not.mpr hx), if_pos hx]; norm_num
    · rw [if_pos hx, if_neg hx]; norm_num
  rw [h, FiniteLaw.mean_const]

/-- Chernoff bound, lower tail: the number of coordinates of `T` at which the coin
agrees with the prescribed value `σ i` is at most `|T| / 2 - t` with probability at most
`exp (- t ^ 2 / |T|)`. -/
lemma coinLaw_lower_tail {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (σ : ι → Bool) {t : ℝ}
    (ht : 0 < t) (hT : 0 < T.card) :
    (coinLaw ι).chance
        (fun a => (∑ i ∈ T, (if a i = σ i then (1 : ℝ) else 0)) ≤ (T.card : ℝ) / 2 - t)
      ≤ Real.exp (-(t ^ 2) / (T.card : ℝ)) := by
  have hb : (∑ i ∈ T, fairBool.mean (fun x => ((if x = σ i then (1 : ℝ) else 0) ^ 2)))
      = (T.card : ℝ) / 2 := by
    rw [Finset.sum_congr rfl (fun i _ => fairBool_mean_bit_sq (σ i)), Finset.sum_const, nsmul_eq_mul]
    ring
  have hmu : (∑ i ∈ T, fairBool.mean (fun x => (if x = σ i then (1 : ℝ) else 0)))
      = (T.card : ℝ) / 2 := by
    rw [Finset.sum_congr rfl (fun i _ => fairBool_mean_bit (σ i)), Finset.sum_const, nsmul_eq_mul]
    ring
  have hf : ∀ i ∈ T, ∀ x : Bool, (0 : ℝ) ≤ (if x = σ i then (1 : ℝ) else 0) := by
    intro i _ x; split <;> norm_num
  have h := ErdosFaberLovasz.Specs.Kahn46VuAux.Vu.Revised.sum_lower_tail
      (fun _ : ι => fairBool) T (fun i (x : Bool) => if x = σ i then (1 : ℝ) else 0) t
      ((T.card : ℝ) / 2) ht (by positivity) hf (by rw [hb])
  rw [hmu] at h
  have hden : (2 : ℝ) * ((T.card : ℝ) / 2) = (T.card : ℝ) := by ring
  rw [hden] at h
  exact h

lemma bool_ind_comp (x b : Bool) :
    (if x = Bool.not b then (1 : ℝ) else 0) = 1 - (if x = b then (1 : ℝ) else 0) := by
  cases x <;> cases b <;> simp

/-- Chernoff bound, upper tail. -/
lemma coinLaw_upper_tail {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (σ : ι → Bool) {t : ℝ}
    (ht : 0 < t) (hT : 0 < T.card) :
    (coinLaw ι).chance
        (fun a => (T.card : ℝ) / 2 + t ≤ (∑ i ∈ T, (if a i = σ i then (1 : ℝ) else 0)))
      ≤ Real.exp (-(t ^ 2) / (T.card : ℝ)) := by
  have hsum : ∀ a : ι → Bool,
      (∑ i ∈ T, (if a i = Bool.not (σ i) then (1 : ℝ) else 0))
        = (T.card : ℝ) - ∑ i ∈ T, (if a i = σ i then (1 : ℝ) else 0) := by
    intro a
    have hcongr : ∀ i ∈ T, (if a i = Bool.not (σ i) then (1 : ℝ) else 0)
        = (1 : ℝ) - (if a i = σ i then (1 : ℝ) else 0) :=
      fun i _ => bool_ind_comp (a i) (σ i)
    rw [Finset.sum_congr rfl hcongr]
    have h2 : ∑ i ∈ T, ((1 : ℝ) - (if a i = σ i then (1 : ℝ) else 0))
        = (∑ i ∈ T, (1 : ℝ)) - ∑ i ∈ T, (if a i = σ i then (1 : ℝ) else 0) := by
      rw [Finset.sum_sub_distrib]
    rw [h2]
    simp
  have hiff : ∀ a : ι → Bool,
      ((T.card : ℝ) / 2 + t ≤ ∑ i ∈ T, (if a i = σ i then (1 : ℝ) else 0))
        ↔ ((∑ i ∈ T, (if a i = Bool.not (σ i) then (1 : ℝ) else 0)) ≤ (T.card : ℝ) / 2 - t) := by
    intro a
    rw [hsum a]
    constructor <;> intro h <;> linarith
  apply le_trans (FiniteLaw.chance_mono _ (fun a ha => (hiff a).mp ha))
  exact coinLaw_lower_tail T (fun i => Bool.not (σ i)) ht hT

/-- Independence of two events supported on disjoint sets of coordinates. -/
lemma coinLaw_chance_inter {ι : Type} [Fintype ι] [DecidableEq ι] {S T : Finset ι}
    (P Q : (ι → Bool) → Prop)
    (hP : ∀ a b, (∀ i ∈ S, a i = b i) → (P a ↔ P b))
    (hQ : ∀ a b, (∀ i ∈ T, a i = b i) → (Q a ↔ Q b))
    (hd : Disjoint S T) :
    (coinLaw ι).chance (fun a => P a ∧ Q a)
      = (coinLaw ι).chance P * (coinLaw ι).chance Q := by
  rw [chance_eq_mean_ind, chance_eq_mean_ind, chance_eq_mean_ind]
  have hprod : ind (fun a => P a ∧ Q a) = fun a => ind P a * ind Q a := by
    funext a
    unfold ind
    by_cases h1 : P a <;> by_cases h2 : Q a <;> simp [h1, h2]
  rw [hprod]
  exact FiniteLaw.independent_disjoint (fun _ : ι => fairBool) S T (ind P) (ind Q)
    (fun a b hab => by
      unfold ind
      have hEq : P a ↔ P b := hP a b hab
      by_cases h : P a
      · rw [if_pos h, if_pos (hEq.mp h)]
      · rw [if_neg h, if_neg (fun hb => h (hEq.mpr hb))])
    (fun a b hab => by
      unfold ind
      have hEq : Q a ↔ Q b := hQ a b hab
      by_cases h : Q a
      · rw [if_pos h, if_pos (hEq.mp h)]
      · rw [if_neg h, if_neg (fun hb => h (hEq.mpr hb))])
    hd

/-- Independence of a family of events supported on pairwise disjoint sets of
coordinates. -/
lemma coinLaw_chance_forall {ι : Type} [Fintype ι] [DecidableEq ι] {γ : Type} [DecidableEq γ]
    (A : γ → Finset ι) (P : γ → (ι → Bool) → Prop) :
    ∀ (U : Finset γ), (∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → Disjoint (A u) (A u')) →
      (∀ u ∈ U, ∀ a b, (∀ i ∈ A u, a i = b i) → (P u a ↔ P u b)) →
      (coinLaw ι).chance (fun a => ∀ u ∈ U, P u a)
        = ∏ u ∈ U, (coinLaw ι).chance (P u) := by
  classical
  intro U
  induction U using Finset.induction_on with
  | empty =>
      intro _ _
      have h1 : (coinLaw ι).chance (fun a => ∀ u ∈ (∅ : Finset γ), P u a)
          = (coinLaw ι).chance (fun _ => True) := by
        apply chance_congr
        intro a
        constructor
        · intro _; trivial
        · intro _ u hu
          exact absurd hu (Finset.not_mem_empty u)
      have h2 : (coinLaw ι).chance (fun _ => True) = 1 := chance_true _
      rw [h1, h2]
      exact (Finset.prod_empty).symm
  | @insert u U' hU ih =>
      intro hA hP
      have huU : u ∈ insert u U' := Finset.mem_insert_self u U'
      have hdisj : Disjoint (A u) (U'.biUnion A) := by
        rw [Finset.disjoint_left]
        intro x hx hxU
        obtain ⟨u', hu', hxu'⟩ := Finset.mem_biUnion.mp hxU
        have hne : u ≠ u' := by
          intro h
          exact hU (h ▸ hu')
        exact Finset.disjoint_left.mp (hA u huU u' (Finset.mem_insert_of_mem hu') hne) hx hxu'
      have hstep : (coinLaw ι).chance (fun a => P u a ∧ ∀ u' ∈ U', P u' a)
          = (coinLaw ι).chance (P u) * (coinLaw ι).chance (fun a => ∀ u' ∈ U', P u' a) := by
        apply coinLaw_chance_inter (S := A u) (T := U'.biUnion A)
        · exact hP u huU
        · intro a b hab
          constructor
          · intro h u' hu'
            exact (hP u' (Finset.mem_insert_of_mem hu') a b
              (fun i hi => hab i (Finset.mem_biUnion.mpr ⟨u', hu', hi⟩))).mp (h u' hu')
          · intro h u' hu'
            exact (hP u' (Finset.mem_insert_of_mem hu') a b
              (fun i hi => hab i (Finset.mem_biUnion.mpr ⟨u', hu', hi⟩))).mpr (h u' hu')
        · exact hdisj
      have hcongr : (coinLaw ι).chance (fun a => ∀ u'' ∈ insert u U', P u'' a)
          = (coinLaw ι).chance (fun a => P u a ∧ ∀ u' ∈ U', P u' a) := by
        apply chance_congr
        intro a
        constructor
        · intro h
          exact ⟨h u (Finset.mem_insert_self u U'),
            fun u' hu' => h u' (Finset.mem_insert_of_mem hu')⟩
        · intro h u'' hu''
          rcases Finset.mem_insert.mp hu'' with rfl | hmem
          · exact h.1
          · exact h.2 u'' hmem
      rw [hcongr, hstep,
        ih (fun a ha b hb hab => hA a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)
          (fun u' hu' => hP u' (Finset.mem_insert_of_mem hu')),
        Finset.prod_insert hU]

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L31.Prob
