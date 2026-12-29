import Mathlib
import ErdosFaberLovasz.Specs.Thm39Aux
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39OrientAux

/-!
# Lemma 3.2 (Kühn–Osthus): Random Edge Split of a Robust Outexpander

Formalizes `ErdosFaberLovasz.Specs.Thm39OrientAux.Lemma32Statement` using an explicit
finite Bernoulli product space over the arc set `D : Finset (V × V)`, elementary
Chernoff bounds, pairwise-disjoint independence, and union bounds.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L32.Main

open scoped BigOperators
open Finset
open ErdosFaberLovasz.Specs.Thm39Aux
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39OrientAux

section ExpBounds

private lemma exp_neg_le_one_sub_add_sq_half {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt f (-1 + t + Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hsq.div_const 2
    have h3 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    convert (h1.add h2).sub h3 using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hderiv t).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have h0 : f 0 ≤ f x := hmono (Set.left_mem_Ici) hx hx
  simp only [f, neg_zero, Real.exp_zero, zero_pow (two_ne_zero), zero_div, sub_zero, add_zero,
    sub_self] at h0
  linarith

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
    linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma exp_le_one_add_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  let g : ℝ → ℝ := fun t => 1 + t + t ^ 2 - Real.exp t
  let g' : ℝ → ℝ := fun t => 1 + 2 * t - Real.exp t
  have hdg : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) 1 t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    convert (h1.add h2).sub (Real.hasDerivAt_exp t) using 1
  have hdg' : ∀ t : ℝ, HasDerivAt g' (2 - Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + 2 * s) 2 t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul 2)
    exact h1.sub (Real.hasDerivAt_exp t)
  have hmono' : MonotoneOn g' (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact fun t _ => (hdg' t).continuousAt.continuousWithinAt
    · exact fun t _ => (hdg' t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hdg' t).deriv]
      have ht_le : t ≤ 1 / 2 := (interior_subset ht).2
      have hexp : Real.exp t ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr ht_le
      linarith [exp_half_lt_two]
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact fun t _ => (hdg t).continuousAt.continuousWithinAt
    · exact fun t _ => (hdg t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hdg t).deriv]
      have h0 : g' 0 ≤ g' t :=
        hmono' ⟨le_rfl, by norm_num⟩ (interior_subset ht) (interior_subset ht).1
      simp only [g', mul_zero, add_zero, Real.exp_zero, sub_self] at h0
      exact h0
  have h0 : g 0 ≤ g x := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simp only [g, add_zero, zero_pow (two_ne_zero), Real.exp_zero, sub_self] at h0
  linarith

private lemma sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx 2
  simpa [Nat.factorial] using h

end ExpBounds

section FiniteBernoulli

variable {α : Type*} [Fintype α] [DecidableEq α]

private noncomputable def bernWeight (p : ℝ) (ω : α → Bool) : ℝ :=
  ∏ a : α, if ω a then p else 1 - p

private lemma bernWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : α → Bool) :
    0 ≤ bernWeight p ω := by
  apply Finset.prod_nonneg
  intro a _
  split_ifs
  · exact hp0
  · linarith

private lemma sum_bernWeight (p : ℝ) : ∑ ω : α → Bool, bernWeight p ω = 1 := by
  unfold bernWeight
  rw [← Fintype.prod_sum (fun (_ : α) (b : Bool) => if b = true then p else 1 - p)]
  apply Finset.prod_eq_one
  intro a _
  simp [Fintype.sum_bool]

private noncomputable def bernExpect (p : ℝ) (f : (α → Bool) → ℝ) : ℝ :=
  ∑ ω : α → Bool, bernWeight p ω * f ω

private noncomputable def bernProb (p : ℝ) (E : (α → Bool) → Prop) : ℝ := by
  classical exact ∑ ω : α → Bool, if E ω then bernWeight p ω else 0

private lemma bernProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : (α → Bool) → Prop) :
    0 ≤ bernProb p E := by
  classical
  unfold bernProb
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact bernWeight_nonneg hp0 hp1 ω
  · exact le_rfl

private lemma bernProb_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E F : (α → Bool) → Prop} (h : ∀ ω, E ω → F ω) :
    bernProb p E ≤ bernProb p F := by
  classical
  unfold bernProb
  apply Finset.sum_le_sum
  intro ω _
  by_cases hE : E ω
  · simp [hE, h ω hE]
  · simp [hE]
    split_ifs
    · exact bernWeight_nonneg hp0 hp1 ω
    · exact le_rfl

private lemma bernProb_or_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E F : (α → Bool) → Prop) :
    bernProb p (fun ω => E ω ∨ F ω) ≤ bernProb p E + bernProb p F := by
  classical
  unfold bernProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hE : E ω <;> by_cases hF : F ω <;> simp [hE, hF]
  exact bernWeight_nonneg hp0 hp1 ω

private lemma bernProb_exists_le {ι : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ι) (E : ι → (α → Bool) → Prop) :
    bernProb p (fun ω => ∃ i ∈ S, E i ω) ≤ ∑ i ∈ S, bernProb p (E i) := by
  classical
  unfold bernProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases h : ∃ i ∈ S, E i ω
  · obtain ⟨i, hi, hEi⟩ := h
    rw [if_pos ⟨i, hi, hEi⟩]
    have hle : (if E i ω then bernWeight p ω else 0) ≤
        ∑ j ∈ S, if E j ω then bernWeight p ω else 0 :=
      Finset.single_le_sum (f := fun j => if E j ω then bernWeight p ω else 0)
        (fun j _ => by dsimp only; split_ifs; exact bernWeight_nonneg hp0 hp1 ω; exact le_rfl) hi
    simpa [hEi] using hle
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun j _ => by split_ifs; exact bernWeight_nonneg hp0 hp1 ω; exact le_rfl)

private lemma exists_not_of_bernProb_lt_one {p : ℝ}
    {E : (α → Bool) → Prop} (h : bernProb p E < 1) : ∃ ω : α → Bool, ¬ E ω := by
  classical
  by_contra h_all
  push_neg at h_all
  have h1 : bernProb p E = 1 := by
    unfold bernProb
    simp [h_all, sum_bernWeight]
  linarith

private lemma bernExpect_prod (p : ℝ) (g : α → Bool → ℝ) :
    bernExpect p (fun ω => ∏ a : α, g a (ω a)) =
      ∏ a : α, (p * g a true + (1 - p) * g a false) := by
  unfold bernExpect bernWeight
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (a : α) (b : Bool) => (if b = true then p else 1 - p) * g a b)]
  apply Finset.prod_congr rfl
  intro a _
  simp [Fintype.sum_bool]

private lemma bernExpect_disjoint (p : ℝ) (S₁ S₂ : Finset α) (hdisj : Disjoint S₁ S₂)
    (f g : (α → Bool) → ℝ)
    (hf : ∀ ω₁ ω₂, (∀ a ∈ S₁, ω₁ a = ω₂ a) → f ω₁ = f ω₂)
    (hg : ∀ ω₁ ω₂, (∀ a ∈ S₂, ω₁ a = ω₂ a) → g ω₁ = g ω₂) :
    bernExpect p (fun ω => f ω * g ω) = bernExpect p f * bernExpect p g := by
  classical
  let swap (ω₁ ω₂ : α → Bool) (a : α) : Bool := if a ∈ S₂ then ω₂ a else ω₁ a
  let e : ((α → Bool) × (α → Bool)) ≃ ((α → Bool) × (α → Bool)) := {
    toFun := fun x => (swap x.1 x.2, swap x.2 x.1)
    invFun := fun x => (swap x.1 x.2, swap x.2 x.1)
    left_inv := by intro x; ext a <;> by_cases ha : a ∈ S₂ <;> simp [swap, ha]
    right_inv := by intro x; ext a <;> by_cases ha : a ∈ S₂ <;> simp [swap, ha]
  }
  have hmass (ω₁ ω₂ : α → Bool) :
      bernWeight p (swap ω₁ ω₂) * bernWeight p (swap ω₂ ω₁) =
        bernWeight p ω₁ * bernWeight p ω₂ := by
    unfold bernWeight
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _
    by_cases ha : a ∈ S₂ <;> simp [swap, ha, mul_comm]
  have hf_swap (ω₁ ω₂ : α → Bool) : f (swap ω₁ ω₂) = f ω₁ :=
    hf _ _ (fun a ha => by
      have ha2 : a ∉ S₂ := Finset.disjoint_left.mp hdisj ha
      simp [swap, ha2])
  have hg_swap (ω₁ ω₂ : α → Bool) : g (swap ω₁ ω₂) = g ω₂ :=
    hg _ _ (fun a ha => by simp [swap, ha])
  let A (x : (α → Bool) × (α → Bool)) :=
    (bernWeight p x.1 * bernWeight p x.2) * (f x.1 * g x.2)
  let B (x : (α → Bool) × (α → Bool)) :=
    (bernWeight p x.1 * bernWeight p x.2) * (f x.1 * g x.1)
  have hAB : ∑ x, A x = ∑ x, B x := by
    apply Fintype.sum_equiv e
    intro x
    change A x = (bernWeight p (swap x.1 x.2) * bernWeight p (swap x.2 x.1)) *
      (f (swap x.1 x.2) * g (swap x.1 x.2))
    rw [hmass, hf_swap, hg_swap]
  have hA : ∑ x, A x = bernExpect p f * bernExpect p g := by
    rw [Fintype.sum_prod_type]
    unfold A bernExpect
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω₁ _
    apply Finset.sum_congr rfl
    intro ω₂ _
    ring
  have hB : ∑ x, B x = bernExpect p (fun ω => f ω * g ω) := by
    rw [Fintype.sum_prod_type]
    unfold B bernExpect
    apply Finset.sum_congr rfl
    intro ω₁ _
    have hinner : (∑ ω₂ : α → Bool, bernWeight p ω₁ * bernWeight p ω₂ * (f ω₁ * g ω₁)) =
        (bernWeight p ω₁ * (f ω₁ * g ω₁)) * ∑ ω₂ : α → Bool, bernWeight p ω₂ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω₂ _
      ring
    rw [hinner, sum_bernWeight, mul_one]
  exact hB.symm.trans (hAB.symm.trans hA)

private lemma bernProb_forall_indep {ι : Type*} [DecidableEq ι] (p : ℝ)
    (T : Finset ι) (A : ι → Finset α)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (A i) (A j))
    (E : ι → (α → Bool) → Prop)
    (hdet : ∀ i ∈ T, ∀ ω₁ ω₂, (∀ a ∈ A i, ω₁ a = ω₂ a) → (E i ω₁ ↔ E i ω₂)) :
    bernProb p (fun ω => ∀ i ∈ T, E i ω) = ∏ i ∈ T, bernProb p (E i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp [bernProb, sum_bernWeight]
  | @insert i S hi ih =>
    have hdisjS : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → Disjoint (A j) (A k) :=
      fun j hj k hk hjk => hdisj j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hjk
    have hdetS : ∀ j ∈ S, ∀ ω₁ ω₂, (∀ a ∈ A j, ω₁ a = ω₂ a) → (E j ω₁ ↔ E j ω₂) :=
      fun j hj => hdet j (mem_insert_of_mem hj)
    have hdisj_iS : Disjoint (A i) (S.biUnion A) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj i (mem_insert_self i S) j (mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    let f (ω : α → Bool) : ℝ := if E i ω then 1 else 0
    let g (ω : α → Bool) : ℝ := if ∀ j ∈ S, E j ω then 1 else 0
    have hf : ∀ ω₁ ω₂, (∀ a ∈ A i, ω₁ a = ω₂ a) → f ω₁ = f ω₂ := by
      intro ω₁ ω₂ h
      simp only [f, hdet i (mem_insert_self i S) ω₁ ω₂ h]
    have hg : ∀ ω₁ ω₂, (∀ a ∈ S.biUnion A, ω₁ a = ω₂ a) → g ω₁ = g ω₂ := by
      intro ω₁ ω₂ h
      have hiff : (∀ j ∈ S, E j ω₁) ↔ (∀ j ∈ S, E j ω₂) := by
        apply forall₂_congr
        intro j hj
        exact hdetS j hj ω₁ ω₂ (fun a ha => h a (mem_biUnion.mpr ⟨j, hj, ha⟩))
      simp only [g, hiff]
    have hfg : bernProb p (fun ω => ∀ j ∈ insert i S, E j ω) =
        bernExpect p (fun ω => f ω * g ω) := by
      unfold bernProb bernExpect
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h1 : E i ω <;> by_cases h2 : ∀ j ∈ S, E j ω <;>
        simp [f, g, h1, h2]
    have hf_eq : bernExpect p f = bernProb p (E i) := by
      unfold bernExpect bernProb
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h1 : E i ω <;> simp [f, h1]
    have hg_eq : bernExpect p g = bernProb p (fun ω => ∀ j ∈ S, E j ω) := by
      unfold bernExpect bernProb
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h2 : ∀ j ∈ S, E j ω <;> simp [g, h2]
    rw [hfg, bernExpect_disjoint p (A i) (S.biUnion A) hdisj_iS f g hf hg,
      hf_eq, hg_eq, ih hdisjS hdetS, Finset.prod_insert hi]

private lemma bernExpect_exp_count {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) (S : Finset α) :
    bernExpect p (fun ω => Real.exp (t * ((S.filter (fun a => ω a = true)).card : ℝ))) ≤
      Real.exp (p * (S.card : ℝ) * (Real.exp t - 1)) := by
  have hprod : ∀ ω : α → Bool,
      Real.exp (t * ((S.filter (fun a => ω a = true)).card : ℝ)) =
        ∏ a : α, if a ∈ S ∧ ω a = true then Real.exp t else 1 := by
    intro ω
    rw [← Finset.prod_filter]
    have hflt : (Finset.univ.filter (fun a : α => a ∈ S ∧ ω a = true)) =
        S.filter (fun a => ω a = true) := by
      ext a; simp
    rw [hflt, Finset.prod_const, ← Real.exp_nat_mul]
    congr 1; ring
  simp_rw [hprod]
  rw [bernExpect_prod p (fun a b => if a ∈ S ∧ b = true then Real.exp t else 1)]
  have hprod_eq :
      (∏ a : α, (p * (if a ∈ S ∧ true = true then Real.exp t else 1) +
        (1 - p) * (if a ∈ S ∧ false = true then Real.exp t else 1))) =
      ∏ a : α, if a ∈ S then 1 + p * (Real.exp t - 1) else 1 := by
    apply Finset.prod_congr rfl
    intro a _
    by_cases ha : a ∈ S <;> simp [ha] <;> ring
  rw [hprod_eq]
  rw [← Finset.prod_filter]
  have hS : Finset.univ.filter (fun a : α => a ∈ S) = S := by ext a; simp
  rw [hS, Finset.prod_const]
  have hbase_nn : 0 ≤ 1 + p * (Real.exp t - 1) := by
    have : 1 + p * (Real.exp t - 1) = p * Real.exp t + (1 - p) := by ring
    rw [this]
    have h1 : 0 ≤ p * Real.exp t := mul_nonneg hp0 (Real.exp_pos t).le
    linarith
  have hbase_le : 1 + p * (Real.exp t - 1) ≤ Real.exp (p * (Real.exp t - 1)) := by
    linarith [Real.add_one_le_exp (p * (Real.exp t - 1))]
  calc (1 + p * (Real.exp t - 1)) ^ S.card
      ≤ (Real.exp (p * (Real.exp t - 1))) ^ S.card := pow_le_pow_left₀ hbase_nn hbase_le S.card
    _ = Real.exp ((S.card : ℝ) * (p * (Real.exp t - 1))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp (p * (S.card : ℝ) * (Real.exp t - 1)) := by congr 1; ring

private lemma chernoff_lower {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (S : Finset α) :
    bernProb p (fun ω =>
      ((S.filter (fun a => ω a = true)).card : ℝ) ≤ (1 - δ) * (p * (S.card : ℝ))) ≤
      Real.exp (-(δ ^ 2 / 2) * (p * (S.card : ℝ))) := by
  classical
  let μ : ℝ := p * (S.card : ℝ)
  let X (ω : α → Bool) : ℝ := ((S.filter (fun a => ω a = true)).card : ℝ)
  have hμ : 0 ≤ μ := mul_nonneg hp0 (Nat.cast_nonneg _)
  have hmarkov : bernProb p (fun ω => X ω ≤ (1 - δ) * μ) ≤
      Real.exp (δ * (1 - δ) * μ) * bernExpect p (fun ω => Real.exp ((-δ) * X ω)) := by
    unfold bernProb bernExpect
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ω _
    have hw : 0 ≤ bernWeight p ω := bernWeight_nonneg hp0 hp1 ω
    by_cases hE : X ω ≤ (1 - δ) * μ
    · rw [if_pos hE]
      have harg : 0 ≤ δ * (1 - δ) * μ + (-δ) * X ω := by
        have : δ * (1 - δ) * μ + (-δ) * X ω = δ * ((1 - δ) * μ - X ω) := by ring
        rw [this]
        exact mul_nonneg hδ0 (sub_nonneg.mpr hE)
      have h1 : (1 : ℝ) ≤ Real.exp (δ * (1 - δ) * μ) * Real.exp ((-δ) * X ω) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp harg
      nlinarith
    · rw [if_neg hE]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hw (Real.exp_pos _).le)
  calc bernProb p (fun ω => X ω ≤ (1 - δ) * μ)
      ≤ Real.exp (δ * (1 - δ) * μ) * bernExpect p (fun ω => Real.exp ((-δ) * X ω)) := hmarkov
    _ ≤ Real.exp (δ * (1 - δ) * μ) * Real.exp (μ * (Real.exp (-δ) - 1)) :=
        mul_le_mul_of_nonneg_left (bernExpect_exp_count hp0 hp1 (-δ) S) (Real.exp_pos _).le
    _ = Real.exp (μ * (δ * (1 - δ) + (Real.exp (-δ) - 1))) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(δ ^ 2 / 2) * μ) := by
        apply Real.exp_le_exp.mpr
        have hexp := exp_neg_le_one_sub_add_sq_half hδ0
        have hcoef : δ * (1 - δ) + (Real.exp (-δ) - 1) ≤ -(δ ^ 2 / 2) := by linarith
        nlinarith

private lemma chernoff_upper {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (S : Finset α) :
    bernProb p (fun ω =>
      (1 + δ) * (p * (S.card : ℝ)) ≤ ((S.filter (fun a => ω a = true)).card : ℝ)) ≤
      Real.exp (-(δ ^ 2 / 4) * (p * (S.card : ℝ))) := by
  classical
  let μ : ℝ := p * (S.card : ℝ)
  let t : ℝ := δ / 2
  let X (ω : α → Bool) : ℝ := ((S.filter (fun a => ω a = true)).card : ℝ)
  have hμ : 0 ≤ μ := mul_nonneg hp0 (Nat.cast_nonneg _)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 / 2 := by dsimp [t]; linarith
  have hmarkov : bernProb p (fun ω => (1 + δ) * μ ≤ X ω) ≤
      Real.exp (-t * (1 + δ) * μ) * bernExpect p (fun ω => Real.exp (t * X ω)) := by
    unfold bernProb bernExpect
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ω _
    have hw : 0 ≤ bernWeight p ω := bernWeight_nonneg hp0 hp1 ω
    by_cases hE : (1 + δ) * μ ≤ X ω
    · rw [if_pos hE]
      have harg : 0 ≤ -t * (1 + δ) * μ + t * X ω := by
        have : -t * (1 + δ) * μ + t * X ω = t * (X ω - (1 + δ) * μ) := by ring
        rw [this]
        exact mul_nonneg ht0 (sub_nonneg.mpr hE)
      have h1 : (1 : ℝ) ≤ Real.exp (-t * (1 + δ) * μ) * Real.exp (t * X ω) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp harg
      nlinarith
    · rw [if_neg hE]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hw (Real.exp_pos _).le)
  calc bernProb p (fun ω => (1 + δ) * μ ≤ X ω)
      ≤ Real.exp (-t * (1 + δ) * μ) * bernExpect p (fun ω => Real.exp (t * X ω)) := hmarkov
    _ ≤ Real.exp (-t * (1 + δ) * μ) * Real.exp (μ * (Real.exp t - 1)) :=
        mul_le_mul_of_nonneg_left (bernExpect_exp_count hp0 hp1 t S) (Real.exp_pos _).le
    _ = Real.exp (μ * (-t * (1 + δ) + (Real.exp t - 1))) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(δ ^ 2 / 4) * μ) := by
        apply Real.exp_le_exp.mpr
        have hexp := exp_le_one_add_add_sq ht0 ht1
        have hcoef : -t * (1 + δ) + (Real.exp t - 1) ≤ -(δ ^ 2 / 4) := by
          dsimp [t] at hexp ⊢; linarith
        nlinarith

private lemma chernoff_two_sided {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (S : Finset α) :
    bernProb p (fun ω =>
      δ * (p * (S.card : ℝ)) <
        |((S.filter (fun a => ω a = true)).card : ℝ) - p * (S.card : ℝ)|) ≤
      2 * Real.exp (-(δ ^ 2 / 4) * (p * (S.card : ℝ))) := by
  let μ : ℝ := p * (S.card : ℝ)
  have hμ : 0 ≤ μ := mul_nonneg hp0 (Nat.cast_nonneg _)
  have hsub : ∀ ω : α → Bool,
      δ * μ < |((S.filter (fun a => ω a = true)).card : ℝ) - μ| →
      ((S.filter (fun a => ω a = true)).card : ℝ) ≤ (1 - δ) * μ ∨
      (1 + δ) * μ ≤ ((S.filter (fun a => ω a = true)).card : ℝ) := by
    intro ω h
    rcases lt_abs.mp h with hpos | hneg
    · right; linarith
    · left; linarith
  have h1 := bernProb_mono hp0 hp1 hsub
  have h2 := bernProb_or_le hp0 hp1
    (fun ω => ((S.filter (fun a => ω a = true)).card : ℝ) ≤ (1 - δ) * μ)
    (fun ω => (1 + δ) * μ ≤ ((S.filter (fun a => ω a = true)).card : ℝ))
  have hlo : bernProb p (fun ω => ((S.filter (fun a => ω a = true)).card : ℝ) ≤ (1 - δ) * μ) ≤
      Real.exp (-(δ ^ 2 / 4) * μ) := by
    refine (chernoff_lower hp0 hp1 hδ0 S).trans (Real.exp_le_exp.mpr ?_)
    have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
    dsimp only [μ] at hμ ⊢
    nlinarith
  have hhi := chernoff_upper hp0 hp1 hδ0 hδ1 S
  linarith

private lemma bernProb_flip (p : ℝ) (E : (α → Bool) → Prop) :
    bernProb p (fun ω => E (fun a => !(ω a))) = bernProb (1 - p) E := by
  classical
  let e : (α → Bool) ≃ (α → Bool) := {
    toFun := fun ω a => !(ω a)
    invFun := fun ω a => !(ω a)
    left_inv := by intro ω; ext a; simp
    right_inv := by intro ω; ext a; simp
  }
  unfold bernProb
  apply Fintype.sum_equiv e
  intro ω
  have hw : bernWeight p ω = bernWeight (1 - p) (e ω) := by
    unfold bernWeight
    apply Finset.prod_congr rfl
    intro a _
    cases h : ω a <;> simp [e, h]
  simp [e, hw]

end FiniteBernoulli

section DigraphSplit

variable {V : Type} [Fintype V] [DecidableEq V]

private def subD1 (D : Finset (V × V)) (ω : {a // a ∈ D} → Bool) : Finset (V × V) :=
  D.filter (fun a => if h : a ∈ D then ω ⟨a, h⟩ = true else false)

private def subD2 (D : Finset (V × V)) (ω : {a // a ∈ D} → Bool) : Finset (V × V) :=
  D \ subD1 D ω

private lemma subD1_disjoint_subD2 (D : Finset (V × V)) (ω : {a // a ∈ D} → Bool) :
    Disjoint (subD1 D ω) (subD2 D ω) :=
  Finset.disjoint_sdiff

private lemma subD1_union_subD2 (D : Finset (V × V)) (ω : {a // a ∈ D} → Bool) :
    subD1 D ω ∪ subD2 D ω = D :=
  Finset.union_sdiff_of_subset (Finset.filter_subset _ _)

private lemma subD2_eq_subD1_flip (D : Finset (V × V)) (ω : {a // a ∈ D} → Bool) :
    subD2 D ω = subD1 D (fun a => !(ω a)) := by
  ext a
  simp only [subD2, subD1, mem_sdiff, mem_filter]
  by_cases ha : a ∈ D
  · cases hω : ω ⟨a, ha⟩ <;> simp [ha, hω]
  · simp [ha]

private def outArcs (D : Finset (V × V)) (v : V) : Finset {a // a ∈ D} :=
  D.attach.filter (fun a => a.1.1 = v)

private def inArcs (D : Finset (V × V)) (v : V) : Finset {a // a ∈ D} :=
  D.attach.filter (fun a => a.1.2 = v)

private def inArcsFrom (D : Finset (V × V)) (S : Finset V) (u : V) : Finset {a // a ∈ D} :=
  D.attach.filter (fun a => a.1.2 = u ∧ a.1.1 ∈ S)

private lemma outArcs_card (D : Finset (V × V)) (v : V) :
    (outArcs D v).card = dOut D v := by
  unfold outArcs dOut
  refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha
    rw [mem_filter] at ha ⊢
    exact ⟨a.2, ha.2⟩
  · intro a₁ _ a₂ _ h
    exact Subtype.ext h
  · intro a ha
    rw [mem_filter] at ha
    exact ⟨⟨a, ha.1⟩, mem_filter.mpr ⟨mem_attach _ _, ha.2⟩, rfl⟩

private lemma outArcs_filter_card (D : Finset (V × V)) (v : V) (ω : {a // a ∈ D} → Bool) :
    ((outArcs D v).filter (fun a => ω a = true)).card = dOut (subD1 D ω) v := by
  unfold outArcs dOut subD1
  refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter] at ha ⊢
    exact ⟨⟨a.2, by simp [a.2, ha.2]⟩, ha.1.2⟩
  · intro a₁ _ a₂ _ h
    exact Subtype.ext h
  · intro a ha
    simp only [mem_filter] at ha
    refine ⟨⟨a, ha.1.1⟩, ?_, rfl⟩
    simp only [mem_filter, mem_attach, true_and]
    exact ⟨ha.2, by simpa [ha.1.1] using ha.1.2⟩

private lemma inArcs_card (D : Finset (V × V)) (v : V) :
    (inArcs D v).card = dIn D v := by
  unfold inArcs dIn
  refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha
    rw [mem_filter] at ha ⊢
    exact ⟨a.2, ha.2⟩
  · intro a₁ _ a₂ _ h
    exact Subtype.ext h
  · intro a ha
    rw [mem_filter] at ha
    exact ⟨⟨a, ha.1⟩, mem_filter.mpr ⟨mem_attach _ _, ha.2⟩, rfl⟩

private lemma inArcs_filter_card (D : Finset (V × V)) (v : V) (ω : {a // a ∈ D} → Bool) :
    ((inArcs D v).filter (fun a => ω a = true)).card = dIn (subD1 D ω) v := by
  unfold inArcs dIn subD1
  refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter] at ha ⊢
    exact ⟨⟨a.2, by simp [a.2, ha.2]⟩, ha.1.2⟩
  · intro a₁ _ a₂ _ h
    exact Subtype.ext h
  · intro a ha
    simp only [mem_filter] at ha
    refine ⟨⟨a, ha.1.1⟩, ?_, rfl⟩
    simp only [mem_filter, mem_attach, true_and]
    exact ⟨ha.2, by simpa [ha.1.1] using ha.1.2⟩

private lemma inArcsFrom_card (D : Finset (V × V)) (S : Finset V) (u : V) :
    (inArcsFrom D S u).card = (inNbrs D u ∩ S).card := by
  unfold inArcsFrom inNbrs
  refine Finset.card_bij (fun a _ => a.1.1) ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_inter, mem_univ, true_and] at ha ⊢
    refine ⟨?_, ha.2.2⟩
    have heq : (a.1.1, u) = a.1 := by ext <;> [rfl; exact ha.2.1.symm]
    rw [heq]; exact a.2
  · intro a₁ ha₁ a₂ ha₂ h
    simp only [mem_filter] at ha₁ ha₂
    apply Subtype.ext
    ext
    · exact h
    · exact ha₁.2.1.trans ha₂.2.1.symm
  · intro x hx
    simp only [mem_inter, mem_filter, mem_univ, true_and] at hx
    exact ⟨⟨(x, u), hx.1⟩, mem_filter.mpr ⟨mem_attach _ _, rfl, hx.2⟩, rfl⟩

private lemma inArcsFrom_filter_card (D : Finset (V × V)) (S : Finset V) (u : V)
    (ω : {a // a ∈ D} → Bool) :
    ((inArcsFrom D S u).filter (fun a => ω a = true)).card =
      (inNbrs (subD1 D ω) u ∩ S).card := by
  unfold inArcsFrom inNbrs subD1
  refine Finset.card_bij (fun a _ => a.1.1) ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_inter, mem_univ, true_and] at ha ⊢
    refine ⟨⟨?_, ?_⟩, ha.1.2.2⟩
    · have heq : (a.1.1, u) = a.1 := by ext <;> [rfl; exact ha.1.2.1.symm]
      rw [heq]; exact a.2
    · have heq : (a.1.1, u) = a.1 := by ext <;> [rfl; exact ha.1.2.1.symm]
      have hmem : (a.1.1, u) ∈ D := by rw [heq]; exact a.2
      simp only [dif_pos hmem]
      have hsub : (⟨(a.1.1, u), hmem⟩ : {a // a ∈ D}) = a := Subtype.ext heq
      rw [hsub]; exact ha.2
  · intro a₁ ha₁ a₂ ha₂ h
    simp only [mem_filter] at ha₁ ha₂
    apply Subtype.ext
    ext
    · exact h
    · exact ha₁.1.2.1.trans ha₂.1.2.1.symm
  · intro x hx
    simp only [mem_inter, mem_filter, mem_univ, true_and] at hx
    refine ⟨⟨(x, u), hx.1.1⟩, ?_, rfl⟩
    simp only [inArcsFrom, mem_filter, mem_attach, true_and]
    exact ⟨hx.2, by simpa [hx.1.1] using hx.1.2⟩

private lemma inArcsFrom_disjoint (D : Finset (V × V)) (S : Finset V)
    {u₁ u₂ : V} (hne : u₁ ≠ u₂) :
    Disjoint (inArcsFrom D S u₁) (inArcsFrom D S u₂) := by
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  simp only [inArcsFrom, mem_filter] at ha₁ ha₂
  exact hne (ha₁.2.1.symm.trans ha₂.2.1)

private lemma prob_bad_degrees {n : ℕ} (hn : Fintype.card V = n)
    {α η lam : ℝ} (hα : 0 < α) (hη0 : 0 < η) (hη1 : η < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (D : Finset (V × V))
    (hdeg : ∀ v : V, α * (n : ℝ) ≤ (dOut D v : ℝ) ∧ α * (n : ℝ) ≤ (dIn D v : ℝ)) :
    bernProb lam (fun ω : {a // a ∈ D} → Bool =>
      ∃ v : V,
        η * (lam * (dOut D v : ℝ)) < |(dOut (subD1 D ω) v : ℝ) - lam * (dOut D v : ℝ)| ∨
        η * (lam * (dIn D v : ℝ)) < |(dIn (subD1 D ω) v : ℝ) - lam * (dIn D v : ℝ)|) ≤
      4 * (n : ℝ) * Real.exp (-(η ^ 2 * lam * α / 4) * (n : ℝ)) := by
  have h1 : bernProb lam (fun ω : {a // a ∈ D} → Bool =>
      ∃ v ∈ (Finset.univ : Finset V),
        η * (lam * (dOut D v : ℝ)) < |(dOut (subD1 D ω) v : ℝ) - lam * (dOut D v : ℝ)| ∨
        η * (lam * (dIn D v : ℝ)) < |(dIn (subD1 D ω) v : ℝ) - lam * (dIn D v : ℝ)|) ≤
      ∑ v ∈ (Finset.univ : Finset V),
        bernProb lam (fun ω =>
          η * (lam * (dOut D v : ℝ)) < |(dOut (subD1 D ω) v : ℝ) - lam * (dOut D v : ℝ)| ∨
          η * (lam * (dIn D v : ℝ)) < |(dIn (subD1 D ω) v : ℝ) - lam * (dIn D v : ℝ)|) :=
    bernProb_exists_le hlam0.le hlam1.le Finset.univ _
  have heq : bernProb lam (fun ω : {a // a ∈ D} → Bool =>
      ∃ v : V,
        η * (lam * (dOut D v : ℝ)) < |(dOut (subD1 D ω) v : ℝ) - lam * (dOut D v : ℝ)| ∨
        η * (lam * (dIn D v : ℝ)) < |(dIn (subD1 D ω) v : ℝ) - lam * (dIn D v : ℝ)|) =
      bernProb lam (fun ω : {a // a ∈ D} → Bool =>
        ∃ v ∈ (Finset.univ : Finset V),
          η * (lam * (dOut D v : ℝ)) < |(dOut (subD1 D ω) v : ℝ) - lam * (dOut D v : ℝ)| ∨
          η * (lam * (dIn D v : ℝ)) < |(dIn (subD1 D ω) v : ℝ) - lam * (dIn D v : ℝ)|) := by
    simp
  rw [heq]
  refine h1.trans ?_
  have hterm : ∀ v : V,
      bernProb lam (fun ω =>
        η * (lam * (dOut D v : ℝ)) < |(dOut (subD1 D ω) v : ℝ) - lam * (dOut D v : ℝ)| ∨
        η * (lam * (dIn D v : ℝ)) < |(dIn (subD1 D ω) v : ℝ) - lam * (dIn D v : ℝ)|) ≤
      4 * Real.exp (-(η ^ 2 * lam * α / 4) * (n : ℝ)) := by
    intro v
    refine (bernProb_or_le hlam0.le hlam1.le _ _).trans ?_
    have hout : bernProb lam (fun ω =>
        η * (lam * (dOut D v : ℝ)) < |(dOut (subD1 D ω) v : ℝ) - lam * (dOut D v : ℝ)|) ≤
        2 * Real.exp (-(η ^ 2 * lam * α / 4) * (n : ℝ)) := by
      have hc := chernoff_two_sided hlam0.le hlam1.le hη0.le hη1.le (outArcs D v)
      simp_rw [outArcs_card, outArcs_filter_card] at hc
      refine hc.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hdv := (hdeg v).1
      have hcoef : 0 ≤ η ^ 2 / 4 * lam := by positivity
      nlinarith
    have hin : bernProb lam (fun ω =>
        η * (lam * (dIn D v : ℝ)) < |(dIn (subD1 D ω) v : ℝ) - lam * (dIn D v : ℝ)|) ≤
        2 * Real.exp (-(η ^ 2 * lam * α / 4) * (n : ℝ)) := by
      have hc := chernoff_two_sided hlam0.le hlam1.le hη0.le hη1.le (inArcs D v)
      simp_rw [inArcs_card, inArcs_filter_card] at hc
      refine hc.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hdv := (hdeg v).2
      have hcoef : 0 ≤ η ^ 2 / 4 * lam := by positivity
      nlinarith
    linarith
  calc ∑ v ∈ (Finset.univ : Finset V),
          bernProb lam (fun ω =>
            η * (lam * (dOut D v : ℝ)) < |(dOut (subD1 D ω) v : ℝ) - lam * (dOut D v : ℝ)| ∨
            η * (lam * (dIn D v : ℝ)) < |(dIn (subD1 D ω) v : ℝ) - lam * (dIn D v : ℝ)|)
      ≤ ∑ _v ∈ (Finset.univ : Finset V), (4 * Real.exp (-(η ^ 2 * lam * α / 4) * (n : ℝ))) :=
        Finset.sum_le_sum (fun v _ => hterm v)
    _ = (Fintype.card V : ℝ) * (4 * Real.exp (-(η ^ 2 * lam * α / 4) * (n : ℝ))) := by
        simp [Finset.sum_const]
    _ = 4 * (n : ℝ) * Real.exp (-(η ^ 2 * lam * α / 4) * (n : ℝ)) := by
        rw [hn]; ring

private lemma prob_not_robustOutExpander {n : ℕ} (hn : Fintype.card V = n)
    {ν τ p : ℝ} (hν : 0 < ν) (hντ : ν ≤ τ) (hτ1 : τ < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (D : Finset (V × V)) (hD : IsRobustOutExpander ν τ D) :
    bernProb p (fun ω : {a // a ∈ D} → Bool =>
      ¬ IsRobustOutExpander (p * ν / 2) τ (subD1 D ω)) ≤
      (4 : ℝ) ^ n * Real.exp (-(p * ν ^ 2 / 16) * (n : ℝ) ^ 2) := by
  classical
  have hpντ : p * ν / 2 ≤ τ := by nlinarith
  have hbad_impl : ∀ ω : {a // a ∈ D} → Bool,
      ¬ IsRobustOutExpander (p * ν / 2) τ (subD1 D ω) →
      ∃ S ∈ (Finset.univ : Finset (Finset V)),
        τ * (n : ℝ) ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ (1 - τ) * (n : ℝ) ∧
        ((robustOutNbrs (p * ν / 2) (subD1 D ω) S).card : ℝ) <
          (S.card : ℝ) + (p * ν / 2) * (n : ℝ) := by
    intro ω hnot
    unfold IsRobustOutExpander at hnot
    push_neg at hnot
    obtain ⟨S, hS1, hS2, hS3⟩ := hnot hpντ hτ1
    rw [hn] at hS1 hS2 hS3
    exact ⟨S, Finset.mem_univ S, hS1, hS2, hS3⟩
  refine (bernProb_mono hp0.le hp1.le hbad_impl).trans ?_
  refine (bernProb_exists_le hp0.le hp1.le Finset.univ _).trans ?_
  have hperS : ∀ S : Finset V,
      bernProb p (fun ω : {a // a ∈ D} → Bool =>
        τ * (n : ℝ) ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ (1 - τ) * (n : ℝ) ∧
        ((robustOutNbrs (p * ν / 2) (subD1 D ω) S).card : ℝ) <
          (S.card : ℝ) + (p * ν / 2) * (n : ℝ)) ≤
        (2 : ℝ) ^ n * Real.exp (-(p * ν ^ 2 / 16) * (n : ℝ) ^ 2) := by
    intro S
    by_cases hS : τ * (n : ℝ) ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ (1 - τ) * (n : ℝ)
    · let U : Finset V := robustOutNbrs ν D S
      have hU_card : (S.card : ℝ) + ν * (n : ℝ) ≤ (U.card : ℝ) := by
        have := hD.2.2 S (by rw [hn]; exact hS.1) (by rw [hn]; exact hS.2)
        rwa [hn] at this
      let m : ℕ := Nat.ceil (ν * (n : ℝ) / 2)
      let failVert (u : V) (ω : {a // a ∈ D} → Bool) : Prop :=
        u ∉ robustOutNbrs (p * ν / 2) (subD1 D ω) S
      have hsub_T : ∀ ω : {a // a ∈ D} → Bool,
          (τ * (n : ℝ) ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ (1 - τ) * (n : ℝ) ∧
            ((robustOutNbrs (p * ν / 2) (subD1 D ω) S).card : ℝ) <
              (S.card : ℝ) + (p * ν / 2) * (n : ℝ)) →
          ∃ T ∈ U.powersetCard m, ∀ u ∈ T, failVert u ω := by
        intro ω ⟨_, _, hlt⟩
        let B : Finset V := U.filter (fun u => failVert u ω)
        have hU_sub : U ⊆ robustOutNbrs (p * ν / 2) (subD1 D ω) S ∪ B := by
          intro u hu
          by_cases hmem : u ∈ robustOutNbrs (p * ν / 2) (subD1 D ω) S
          · exact mem_union_left _ hmem
          · exact mem_union_right _ (mem_filter.mpr ⟨hu, hmem⟩)
        have hcard_le : U.card ≤ (robustOutNbrs (p * ν / 2) (subD1 D ω) S).card + B.card :=
          (Finset.card_le_card hU_sub).trans (Finset.card_union_le _ _)
        have hcard_le_r : (U.card : ℝ) ≤
            ((robustOutNbrs (p * ν / 2) (subD1 D ω) S).card : ℝ) + (B.card : ℝ) := by
          exact_mod_cast hcard_le
        have hB_ge : ν * (n : ℝ) / 2 ≤ (B.card : ℝ) := by nlinarith
        have hm_le : m ≤ B.card := Nat.ceil_le.mpr hB_ge
        obtain ⟨T, hTB, hTm⟩ := Finset.exists_subset_card_eq hm_le
        refine ⟨T, Finset.mem_powersetCard.mpr ⟨hTB.trans (Finset.filter_subset _ _), hTm⟩, ?_⟩
        intro u hu
        exact (mem_filter.mp (hTB hu)).2
      refine (bernProb_mono hp0.le hp1.le hsub_T).trans ?_
      refine (bernProb_exists_le hp0.le hp1.le (U.powersetCard m) _).trans ?_
      have hperT : ∀ T ∈ U.powersetCard m,
          bernProb p (fun ω => ∀ u ∈ T, failVert u ω) ≤
            Real.exp (-(p * ν ^ 2 / 16) * (n : ℝ) ^ 2) := by
        intro T hT
        have hTU : T ⊆ U := (Finset.mem_powersetCard.mp hT).1
        have hTcard : T.card = m := (Finset.mem_powersetCard.mp hT).2
        have hdet : ∀ u ∈ T, ∀ ω₁ ω₂ : {a // a ∈ D} → Bool,
            (∀ a ∈ inArcsFrom D S u, ω₁ a = ω₂ a) → (failVert u ω₁ ↔ failVert u ω₂) := by
          intro u _ ω₁ ω₂ hagree
          have hflt : (inArcsFrom D S u).filter (fun a => ω₁ a = true) =
              (inArcsFrom D S u).filter (fun a => ω₂ a = true) := by
            ext a
            simp only [mem_filter]
            constructor <;> rintro ⟨ha, h⟩ <;> exact ⟨ha, by rw [← hagree a ha] at *; exact h⟩
          have hcard_eq : (inNbrs (subD1 D ω₁) u ∩ S).card =
              (inNbrs (subD1 D ω₂) u ∩ S).card := by
            rw [← inArcsFrom_filter_card, ← inArcsFrom_filter_card, hflt]
          simp [failVert, robustOutNbrs, hcard_eq]
        have hind := bernProb_forall_indep p T (inArcsFrom D S)
          (fun u _ v _ huv => inArcsFrom_disjoint D S huv) failVert hdet
        rw [hind]
        have hperU : ∀ u ∈ T, bernProb p (failVert u) ≤ Real.exp (-(p * ν / 8) * (n : ℝ)) := by
          intro u hu
          have huU : u ∈ U := hTU hu
          have hu_deg : ν * (n : ℝ) ≤ ((inArcsFrom D S u).card : ℝ) := by
            rw [inArcsFrom_card]
            have hmem := (mem_filter.mp huU).2
            rwa [hn] at hmem
          have himpl : ∀ ω : {a // a ∈ D} → Bool, failVert u ω →
              (((inArcsFrom D S u).filter (fun a => ω a = true)).card : ℝ) ≤
                (1 - (1 / 2 : ℝ)) * (p * ((inArcsFrom D S u).card : ℝ)) := by
            intro ω hfail
            simp only [failVert, robustOutNbrs, mem_filter, mem_univ, true_and, not_le, hn] at hfail
            rw [inArcsFrom_filter_card]
            nlinarith
          refine (bernProb_mono hp0.le hp1.le himpl).trans ?_
          refine (chernoff_lower hp0.le hp1.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (inArcsFrom D S u)).trans ?_
          apply Real.exp_le_exp.mpr
          nlinarith
        calc ∏ u ∈ T, bernProb p (failVert u)
            ≤ ∏ _u ∈ T, Real.exp (-(p * ν / 8) * (n : ℝ)) :=
              Finset.prod_le_prod (fun u _ => bernProb_nonneg hp0.le hp1.le _) hperU
          _ = (Real.exp (-(p * ν / 8) * (n : ℝ))) ^ m := by rw [Finset.prod_const, hTcard]
          _ = Real.exp ((m : ℝ) * (-(p * ν / 8) * (n : ℝ))) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp (-(p * ν ^ 2 / 16) * (n : ℝ) ^ 2) := by
              apply Real.exp_le_exp.mpr
              have hm_ge : ν * (n : ℝ) / 2 ≤ (m : ℝ) := Nat.le_ceil _
              have hcoef : 0 ≤ p * ν / 8 * (n : ℝ) := by positivity
              nlinarith
      calc ∑ T ∈ U.powersetCard m, bernProb p (fun ω => ∀ u ∈ T, failVert u ω)
          ≤ ∑ _T ∈ U.powersetCard m, Real.exp (-(p * ν ^ 2 / 16) * (n : ℝ) ^ 2) :=
            Finset.sum_le_sum hperT
        _ = ((U.powersetCard m).card : ℝ) * Real.exp (-(p * ν ^ 2 / 16) * (n : ℝ) ^ 2) := by
            simp [Finset.sum_const]
        _ ≤ (2 : ℝ) ^ n * Real.exp (-(p * ν ^ 2 / 16) * (n : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            have hcard_pow : (U.powersetCard m).card ≤ 2 ^ n := by
              calc (U.powersetCard m).card
                  ≤ U.powerset.card :=
                    Finset.card_le_card (fun T hT => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1)
                _ = 2 ^ U.card := Finset.card_powerset U
                _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by rw [← hn]; exact Finset.card_le_univ U)
            exact_mod_cast hcard_pow
    · have hzero : bernProb p (fun ω : {a // a ∈ D} → Bool =>
          τ * (n : ℝ) ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ (1 - τ) * (n : ℝ) ∧
          ((robustOutNbrs (p * ν / 2) (subD1 D ω) S).card : ℝ) <
            (S.card : ℝ) + (p * ν / 2) * (n : ℝ)) = 0 := by
        unfold bernProb
        apply Finset.sum_eq_zero
        intro ω _
        rw [if_neg]
        intro h
        exact hS ⟨h.1, h.2.1⟩
      rw [hzero]
      positivity
  calc ∑ S ∈ (Finset.univ : Finset (Finset V)),
          bernProb p (fun ω : {a // a ∈ D} → Bool =>
            τ * (n : ℝ) ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ (1 - τ) * (n : ℝ) ∧
            ((robustOutNbrs (p * ν / 2) (subD1 D ω) S).card : ℝ) <
              (S.card : ℝ) + (p * ν / 2) * (n : ℝ))
      ≤ ∑ _S ∈ (Finset.univ : Finset (Finset V)),
          ((2 : ℝ) ^ n * Real.exp (-(p * ν ^ 2 / 16) * (n : ℝ) ^ 2)) :=
        Finset.sum_le_sum (fun S _ => hperS S)
    _ = ((Fintype.card (Finset V) : ℝ)) *
          ((2 : ℝ) ^ n * Real.exp (-(p * ν ^ 2 / 16) * (n : ℝ) ^ 2)) := by
        simp [Finset.sum_const]
    _ = (4 : ℝ) ^ n * Real.exp (-(p * ν ^ 2 / 16) * (n : ℝ) ^ 2) := by
        rw [Fintype.card_finset, hn]
        push_cast
        rw [← mul_assoc, ← mul_pow]
        norm_num

end DigraphSplit

/-- **Lemma 3.2 of Kühn–Osthus** (`arXiv:1203.0659`): random arc split of a robust outexpander. -/
theorem lemma32 : Lemma32Statement := by
  intro α τ ν η lam hα0 hα1 hτ0 hτ1 hν0 hντ hη0 hη1 hlam0 hlam1
  let c1 : ℝ := η ^ 2 * lam * α / 4
  let c2 : ℝ := lam * ν ^ 2 / 16
  let c3 : ℝ := (1 - lam) * ν ^ 2 / 16
  have hc1 : 0 < c1 := by dsimp [c1]; positivity
  have hc2 : 0 < c2 := by dsimp [c2]; positivity
  have hc3 : 0 < c3 := by dsimp [c3]; have : 0 < 1 - lam := sub_pos.mpr hlam1; positivity
  let n0 : ℕ := max 3 (max (Nat.ceil (25 / c1 ^ 2)) (max (Nat.ceil (4 / c2)) (Nat.ceil (4 / c3))))
  refine ⟨n0, le_max_left _ _, ?_⟩
  intro n hn V _ _ hcard D _hloopless hD hdeg
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_left 3 _).trans hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let BadDeg (ω : {a // a ∈ D} → Bool) : Prop :=
    ∃ v : V,
      η * (lam * (dOut D v : ℝ)) < |(dOut (subD1 D ω) v : ℝ) - lam * (dOut D v : ℝ)| ∨
      η * (lam * (dIn D v : ℝ)) < |(dIn (subD1 D ω) v : ℝ) - lam * (dIn D v : ℝ)|
  let BadExp1 (ω : {a // a ∈ D} → Bool) : Prop :=
    ¬ IsRobustOutExpander (lam * ν / 2) τ (subD1 D ω)
  let BadExp2 (ω : {a // a ∈ D} → Bool) : Prop :=
    ¬ IsRobustOutExpander ((1 - lam) * ν / 2) τ (subD2 D ω)
  have hP1 : bernProb lam BadDeg < 1 / 3 := by
    have h := prob_bad_degrees hcard hα0 hη0 hη1 hlam0 hlam1 D hdeg
    refine h.trans_lt ?_
    have hn_c1 : 25 / c1 ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
    have h25 : 25 ≤ c1 ^ 2 * (n : ℝ) := by
      have := (div_le_iff₀ (sq_pos_of_pos hc1)).mp hn_c1
      linarith
    have hexp_ge : (c1 * (n : ℝ)) ^ 2 / 2 ≤ Real.exp (c1 * (n : ℝ)) :=
      sq_div_two_le_exp (mul_nonneg hc1.le hn_pos.le)
    have hprod : 12 * (n : ℝ) < Real.exp (c1 * (n : ℝ)) := by
      have hsq : (c1 * (n : ℝ)) ^ 2 / 2 = (c1 ^ 2 * (n : ℝ)) * (n : ℝ) / 2 := by ring
      nlinarith
    have hdiv : 4 * (n : ℝ) * Real.exp (-(c1 * (n : ℝ))) < 1 / 3 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      linarith
    simpa [c1, neg_mul] using hdiv
  have hfour_lt : ∀ c : ℝ, 0 < c → 4 / c ≤ (n : ℝ) →
      (4 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ 2) < 1 / 3 := by
    intro c hc hn_c
    have h4 : 4 ≤ c * (n : ℝ) := by
      have := (div_le_iff₀ hc).mp hn_c
      linarith
    have he2 : (4 : ℝ) < Real.exp 2 := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      rw [sq (Real.exp 1), ← Real.exp_add] at hsq
      norm_num at hsq ⊢
      exact hsq
    have h4n : (4 : ℝ) ^ n ≤ Real.exp (2 * (n : ℝ)) := by
      calc (4 : ℝ) ^ n
          ≤ (Real.exp 2) ^ n := pow_le_pow_left₀ (by norm_num) he2.le n
        _ = Real.exp ((n : ℝ) * 2) := (Real.exp_nat_mul 2 n).symm
        _ = Real.exp (2 * (n : ℝ)) := by congr 1; ring
    have hprod_le : (4 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ 2) ≤ Real.exp (-2) := by
      calc (4 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ 2)
          ≤ Real.exp (2 * (n : ℝ)) * Real.exp (-c * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right h4n (Real.exp_pos _).le
        _ = Real.exp (2 * (n : ℝ) + -c * (n : ℝ) ^ 2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-2) := by
            apply Real.exp_le_exp.mpr
            have : 2 * (n : ℝ) + -c * (n : ℝ) ^ 2 = (n : ℝ) * (2 - c * (n : ℝ)) := by ring
            rw [this]
            nlinarith
    have hexp_neg2 : Real.exp (-2 : ℝ) < 1 / 3 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 1 / 3)]
      norm_num
      linarith
    exact hprod_le.trans_lt hexp_neg2
  have hP2 : bernProb lam BadExp1 < 1 / 3 := by
    refine (prob_not_robustOutExpander hcard hν0 hντ hτ1 hlam0 hlam1 D hD).trans_lt ?_
    apply hfour_lt c2 hc2
    exact (Nat.le_ceil _).trans (by
      exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))
  have hP3 : bernProb lam BadExp2 < 1 / 3 := by
    have hflip : bernProb lam BadExp2 =
        bernProb (1 - lam) (fun ω => ¬ IsRobustOutExpander ((1 - lam) * ν / 2) τ (subD1 D ω)) := by
      have heq : BadExp2 =
          (fun ω => ¬ IsRobustOutExpander ((1 - lam) * ν / 2) τ (subD1 D (fun a => !(ω a)))) := by
        ext ω
        simp only [BadExp2, subD2_eq_subD1_flip]
      rw [heq]
      exact bernProb_flip lam (fun ω => ¬ IsRobustOutExpander ((1 - lam) * ν / 2) τ (subD1 D ω))
    rw [hflip]
    refine (prob_not_robustOutExpander hcard hν0 hντ hτ1 (sub_pos.mpr hlam1)
      (by linarith) D hD).trans_lt ?_
    apply hfour_lt c3 hc3
    exact (Nat.le_ceil _).trans (by
      exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))
  have hP_all : bernProb lam (fun ω => BadDeg ω ∨ (BadExp1 ω ∨ BadExp2 ω)) < 1 := by
    have h1 := bernProb_or_le hlam0.le hlam1.le BadDeg (fun ω => BadExp1 ω ∨ BadExp2 ω)
    have h2 := bernProb_or_le hlam0.le hlam1.le BadExp1 BadExp2
    linarith
  obtain ⟨ω, hgood⟩ := exists_not_of_bernProb_lt_one hP_all
  dsimp only [BadDeg, BadExp1, BadExp2] at hgood
  push_neg at hgood
  obtain ⟨hdeg_ok, hexp1_ok, hexp2_ok⟩ := hgood
  refine ⟨subD1 D ω, subD2 D ω, subD1_disjoint_subD2 D ω, subD1_union_subD2 D ω, ?_, ?_,
    hexp1_ok, hexp2_ok⟩
  · intro v
    exact (hdeg_ok v).1
  · intro v
    exact (hdeg_ok v).2

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L32.Main
