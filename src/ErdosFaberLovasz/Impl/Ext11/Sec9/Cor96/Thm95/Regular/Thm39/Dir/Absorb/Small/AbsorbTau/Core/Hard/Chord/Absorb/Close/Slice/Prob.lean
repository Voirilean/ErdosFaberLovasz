import Mathlib

/-!
# Finite Bernoulli product probability and Chernoff bounds

Self-contained finite Bernoulli product space on a `Finset α`, marginalization onto
subsets, and explicit upper/lower Chernoff tail bounds (`δ = 1/2` and `δ = 1/3`)
for constructing the complementing pure cyclic slice `Bc`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice

open scoped BigOperators

section BernProb

variable {α : Type*} [DecidableEq α]

/-- Product Bernoulli(`p`) probability weight of an indicator `ω : E → Bool`. -/
noncomputable def bernProb (p : ℝ) (E : Finset α) (ω : E → Bool) : ℝ :=
  ∏ e : E, (if ω e then p else 1 - p)

/-- Number of selected elements in `ω : E → Bool`. -/
def bernCard (E : Finset α) (ω : E → Bool) : ℕ :=
  (Finset.univ.filter (fun e : E => ω e = true)).card

/-- Number of selected elements of `ω : E → Bool` that fall inside a subset `S ⊆ E`. -/
def bernSubCard (E S : Finset α) (ω : E → Bool) : ℕ :=
  (S.filter (fun x => ∃ h : x ∈ E, ω ⟨x, h⟩ = true)).card

omit [DecidableEq α] in
lemma bernProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : Finset α) (ω : E → Bool) :
    0 ≤ bernProb p E ω := by
  unfold bernProb
  refine Finset.prod_nonneg fun e _ => ?_
  split_ifs <;> linarith

lemma sum_bernProb_mul_exp (p : ℝ) (E : Finset α) (t : ℝ) :
    (∑ ω : E → Bool, bernProb p E ω * Real.exp (t * (bernCard E ω : ℝ))) =
      (1 - p + p * Real.exp t) ^ E.card := by
  have hterm : ∀ ω : E → Bool,
      bernProb p E ω * Real.exp (t * (bernCard E ω : ℝ)) =
        ∏ e : E, (if ω e then p * Real.exp t else 1 - p) := by
    intro ω
    unfold bernProb bernCard
    have hexp : Real.exp (t * ((Finset.univ.filter (fun e : E => ω e = true)).card : ℝ)) =
        ∏ e : E, (if ω e then Real.exp t else 1) := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← Real.exp_nat_mul]
      congr 1; ring
    rw [hexp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    cases ω e <;> simp
  simp_rw [hterm]
  have hsum := (Fintype.prod_sum (fun (_ : E) (b : Bool) =>
    if b then p * Real.exp t else 1 - p)).symm
  rw [hsum]
  have hinner : ∀ _ : E, (∑ b : Bool, if b = true then p * Real.exp t else 1 - p) =
      1 - p + p * Real.exp t := by
    intro _; rw [Fintype.sum_bool]; simp; ring
  calc ∏ i : E, (∑ b : Bool, if b = true then p * Real.exp t else 1 - p)
      = ∏ _ : E, (1 - p + p * Real.exp t) := Finset.prod_congr rfl fun i _ => hinner i
    _ = (1 - p + p * Real.exp t) ^ E.card := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

lemma sum_bernProb (p : ℝ) (E : Finset α) :
    (∑ ω : E → Bool, bernProb p E ω) = 1 := by
  have h := sum_bernProb_mul_exp p E 0
  simpa using h

lemma sum_bernProb_filter_subset_eq {p : ℝ} {E S : Finset α} (hSE : S ⊆ E)
    (P : (S → Bool) → Prop) [DecidablePred P] :
    (∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => P (fun s => ω ⟨s.1, hSE s.2⟩)),
        bernProb p E ω) =
      ∑ ω₁ ∈ Finset.univ.filter P, bernProb p S ω₁ := by
  let eEquiv : E ≃ S ⊕ (E \ S : Finset α) :=
    { toFun := fun x =>
        if h : x.1 ∈ S then Sum.inl ⟨x.1, h⟩
        else Sum.inr ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, h⟩⟩
      invFun := fun y => match y with
        | Sum.inl s => ⟨s.1, hSE s.2⟩
        | Sum.inr r => ⟨r.1, (Finset.mem_sdiff.mp r.2).1⟩
      left_inv := fun x => by
        by_cases h : x.1 ∈ S <;> simp [h]
      right_inv := fun y => by
        cases y with
        | inl s => simp [s.2]
        | inr r => simp [(Finset.mem_sdiff.mp r.2).2] }
  let wEquiv : (E → Bool) ≃ (S → Bool) × ((E \ S : Finset α) → Bool) :=
    (Equiv.arrowCongr eEquiv (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hsplit : ∀ ω : E → Bool,
      bernProb p E ω =
        bernProb p S (wEquiv ω).1 * bernProb p (E \ S) (wEquiv ω).2 := by
    intro ω
    unfold bernProb
    have h1 := Fintype.prod_equiv eEquiv (fun x => if ω x then p else 1 - p)
      (fun y => if ω (eEquiv.symm y) then p else 1 - p) (fun x => by simp)
    rw [h1]
    exact Fintype.prod_sum_type (fun y : S ⊕ (E \ S : Finset α) =>
      if ω (eEquiv.symm y) then p else 1 - p)
  have hpred : ∀ ω : E → Bool,
      (fun s : S => ω ⟨s.1, hSE s.2⟩) = (wEquiv ω).1 := by
    intro ω; ext s; rfl
  have hsum : (∑ ω : E → Bool,
        if P (fun s => ω ⟨s.1, hSE s.2⟩) then bernProb p E ω else 0) =
      ∑ pair : (S → Bool) × ((E \ S : Finset α) → Bool),
        if P pair.1 then bernProb p S pair.1 * bernProb p (E \ S) pair.2 else 0 := by
    refine Fintype.sum_equiv wEquiv _ _ fun ω => ?_
    rw [hpred ω, hsplit ω]
  rw [Finset.sum_filter, hsum, Fintype.sum_prod_type]
  calc ∑ ω₁ : S → Bool, ∑ ω₂ : (E \ S : Finset α) → Bool,
        (if P ω₁ then bernProb p S ω₁ * bernProb p (E \ S) ω₂ else 0)
      = ∑ ω₁ : S → Bool, if P ω₁ then
          bernProb p S ω₁ * (∑ ω₂ : (E \ S : Finset α) → Bool, bernProb p (E \ S) ω₂)
        else 0 := by
          refine Finset.sum_congr rfl fun ω₁ _ => ?_
          by_cases h : P ω₁
          · simp [h, Finset.mul_sum]
          · simp [h]
    _ = ∑ ω₁ ∈ Finset.univ.filter P, bernProb p S ω₁ := by
          simp_rw [sum_bernProb, mul_one]
          rw [← Finset.sum_filter]

lemma bernSubCard_eq_bernCard_restrict {E S : Finset α} (hSE : S ⊆ E) (ω : E → Bool) :
    bernSubCard E S ω = bernCard S (fun s => ω ⟨s.1, hSE s.2⟩) := by
  unfold bernSubCard bernCard
  refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
  · intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨_, htrue⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
  · intro _ _ _ _ h
    exact congrArg Subtype.val h
  · intro s hs
    refine ⟨s.1, Finset.mem_filter.mpr ⟨s.2, hSE s.2, (Finset.mem_filter.mp hs).2⟩, rfl⟩

lemma log_three_halves_gt : (3 / 8 : ℝ) < Real.log (3 / 2) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : (Real.exp (3 / 8 : ℝ)) ^ (8 : ℕ) < ((3 / 2 : ℝ)) ^ (8 : ℕ) := by
    rw [← Real.exp_nat_mul]
    have hmul : (8 : ℕ) * (3 / 8 : ℝ) = (3 : ℕ) * (1 : ℝ) := by norm_num
    rw [hmul, Real.exp_nat_mul]
    have h3 : (Real.exp 1) ^ (3 : ℕ) < (2.7182818286 : ℝ) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.7182818286 : ℝ) ^ (3 : ℕ) < (3 / 2 : ℝ) ^ (8 : ℕ) by norm_num]
  by_contra h
  push_neg at h
  exact not_lt_of_ge (pow_le_pow_left₀ (by norm_num) h 8) hpow

lemma log_three_halves_lt : Real.log (3 / 2) < (5 / 12 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : ((3 / 2 : ℝ)) ^ (12 : ℕ) < (Real.exp (5 / 12 : ℝ)) ^ (12 : ℕ) := by
    rw [← Real.exp_nat_mul]
    have hmul : (12 : ℕ) * (5 / 12 : ℝ) = (5 : ℕ) * (1 : ℝ) := by norm_num
    rw [hmul, Real.exp_nat_mul]
    have h5 : (2.7182818283 : ℝ) ^ (5 : ℕ) < (Real.exp 1) ^ (5 : ℕ) :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    linarith [show ((3 / 2 : ℝ)) ^ (12 : ℕ) < (2.7182818283 : ℝ) ^ (5 : ℕ) by norm_num]
  by_contra h
  push_neg at h
  exact not_lt_of_ge (pow_le_pow_left₀ (Real.exp_pos _).le h 12) hpow

lemma chernoff_upper_half {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (E : Finset α) :
    (∑ ω ∈ Finset.univ.filter (fun ω : E → Bool =>
        (3 / 2 : ℝ) * (p * (E.card : ℝ)) < (bernCard E ω : ℝ)),
      bernProb p E ω) ≤ Real.exp (-(p * (E.card : ℝ)) / 16) := by
  set t : ℝ := Real.log (3 / 2)
  have ht : 0 < t := lt_trans (by norm_num) log_three_halves_gt
  set μ : ℝ := p * (E.card : ℝ)
  have hmarkov : (∑ ω ∈ Finset.univ.filter (fun ω : E → Bool =>
        (3 / 2 : ℝ) * μ < (bernCard E ω : ℝ)), bernProb p E ω) * Real.exp (t * ((3 / 2 : ℝ) * μ)) ≤
      ∑ ω : E → Bool, bernProb p E ω * Real.exp (t * (bernCard E ω : ℝ)) := by
    rw [Finset.sum_mul]
    calc ∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => (3 / 2 : ℝ) * μ < (bernCard E ω : ℝ)),
          bernProb p E ω * Real.exp (t * ((3 / 2 : ℝ) * μ))
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => (3 / 2 : ℝ) * μ < (bernCard E ω : ℝ)),
          bernProb p E ω * Real.exp (t * (bernCard E ω : ℝ)) := by
            refine Finset.sum_le_sum fun ω hω => ?_
            refine mul_le_mul_of_nonneg_left ?_ (bernProb_nonneg hp0.le hp1.le E ω)
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2.le ht.le)
      _ ≤ ∑ ω : E → Bool, bernProb p E ω * Real.exp (t * (bernCard E ω : ℝ)) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun ω => ?_
            exact mul_nonneg (bernProb_nonneg hp0.le hp1.le E ω) (Real.exp_pos _).le
  rw [sum_bernProb_mul_exp] at hmarkov
  have hbase : 1 - p + p * Real.exp t ≤ Real.exp (p / 2) := by
    rw [show Real.exp t = 3 / 2 from Real.exp_log (by norm_num)]
    have := Real.add_one_le_exp (p / 2)
    linarith
  have hbase0 : 0 ≤ 1 - p + p * Real.exp t := by
    rw [show Real.exp t = 3 / 2 from Real.exp_log (by norm_num)]; linarith
  have hmgf : (1 - p + p * Real.exp t) ^ E.card ≤ Real.exp (μ / 2) := by
    calc (1 - p + p * Real.exp t) ^ E.card
        ≤ (Real.exp (p / 2)) ^ E.card := pow_le_pow_left₀ hbase0 hbase E.card
      _ = Real.exp (μ / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hdiv : (∑ ω ∈ Finset.univ.filter (fun ω : E → Bool =>
        (3 / 2 : ℝ) * μ < (bernCard E ω : ℝ)), bernProb p E ω) ≤
      Real.exp (μ / 2 - t * ((3 / 2 : ℝ) * μ)) := by
    have hpos : 0 < Real.exp (t * ((3 / 2 : ℝ) * μ)) := Real.exp_pos _
    rw [Real.exp_sub]
    exact (le_div_iff₀ hpos).mpr (hmarkov.trans hmgf)
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have hμ0 : 0 ≤ μ := by positivity
  nlinarith [log_three_halves_gt]

lemma chernoff_lower_third {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (E : Finset α) :
    (∑ ω ∈ Finset.univ.filter (fun ω : E → Bool =>
        (bernCard E ω : ℝ) < (2 / 3 : ℝ) * (p * (E.card : ℝ))),
      bernProb p E ω) ≤ Real.exp (-(p * (E.card : ℝ)) / 18) := by
  set t : ℝ := -Real.log (3 / 2)
  have ht : t < 0 := neg_neg_of_pos (lt_trans (by norm_num) log_three_halves_gt)
  set μ : ℝ := p * (E.card : ℝ)
  have hmarkov : (∑ ω ∈ Finset.univ.filter (fun ω : E → Bool =>
        (bernCard E ω : ℝ) < (2 / 3 : ℝ) * μ), bernProb p E ω) * Real.exp (t * ((2 / 3 : ℝ) * μ)) ≤
      ∑ ω : E → Bool, bernProb p E ω * Real.exp (t * (bernCard E ω : ℝ)) := by
    rw [Finset.sum_mul]
    calc ∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => (bernCard E ω : ℝ) < (2 / 3 : ℝ) * μ),
          bernProb p E ω * Real.exp (t * ((2 / 3 : ℝ) * μ))
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω : E → Bool => (bernCard E ω : ℝ) < (2 / 3 : ℝ) * μ),
          bernProb p E ω * Real.exp (t * (bernCard E ω : ℝ)) := by
            refine Finset.sum_le_sum fun ω hω => ?_
            refine mul_le_mul_of_nonneg_left ?_ (bernProb_nonneg hp0.le hp1.le E ω)
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Finset.mem_filter.mp hω).2.le ht.le)
      _ ≤ ∑ ω : E → Bool, bernProb p E ω * Real.exp (t * (bernCard E ω : ℝ)) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun ω => ?_
            exact mul_nonneg (bernProb_nonneg hp0.le hp1.le E ω) (Real.exp_pos _).le
  rw [sum_bernProb_mul_exp] at hmarkov
  have hexpt : Real.exp t = 2 / 3 := by
    change Real.exp (-Real.log (3 / 2)) = 2 / 3
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hbase : 1 - p + p * Real.exp t ≤ Real.exp (-p / 3) := by
    rw [hexpt]
    have := Real.add_one_le_exp (-p / 3)
    linarith
  have hbase0 : 0 ≤ 1 - p + p * Real.exp t := by rw [hexpt]; linarith
  have hmgf : (1 - p + p * Real.exp t) ^ E.card ≤ Real.exp (-μ / 3) := by
    calc (1 - p + p * Real.exp t) ^ E.card
        ≤ (Real.exp (-p / 3)) ^ E.card := pow_le_pow_left₀ hbase0 hbase E.card
      _ = Real.exp (-μ / 3) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hdiv : (∑ ω ∈ Finset.univ.filter (fun ω : E → Bool =>
        (bernCard E ω : ℝ) < (2 / 3 : ℝ) * μ), bernProb p E ω) ≤
      Real.exp (-μ / 3 - t * ((2 / 3 : ℝ) * μ)) := by
    have hpos : 0 < Real.exp (t * ((2 / 3 : ℝ) * μ)) := Real.exp_pos _
    rw [Real.exp_sub]
    exact (le_div_iff₀ hpos).mpr (hmarkov.trans hmgf)
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have hμ0 : 0 ≤ μ := by positivity
  nlinarith [log_three_halves_lt]

lemma chernoff_upper_subset {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {E S : Finset α} (hSE : S ⊆ E) :
    (∑ ω ∈ Finset.univ.filter (fun ω : E → Bool =>
        (3 / 2 : ℝ) * (p * (S.card : ℝ)) < (bernSubCard E S ω : ℝ)),
      bernProb p E ω) ≤ Real.exp (-(p * (S.card : ℝ)) / 16) := by
  have heq : (Finset.univ.filter (fun ω : E → Bool =>
      (3 / 2 : ℝ) * (p * (S.card : ℝ)) < (bernSubCard E S ω : ℝ))) =
    Finset.univ.filter (fun ω : E → Bool =>
      (3 / 2 : ℝ) * (p * (S.card : ℝ)) < (bernCard S (fun s => ω ⟨s.1, hSE s.2⟩) : ℝ)) := by
    ext ω; simp [bernSubCard_eq_bernCard_restrict hSE ω]
  rw [heq]
  exact (sum_bernProb_filter_subset_eq hSE
    (fun ω₁ => (3 / 2 : ℝ) * (p * (S.card : ℝ)) < (bernCard S ω₁ : ℝ))).trans_le
    (chernoff_upper_half hp0 hp1 S)

lemma chernoff_lower_subset {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {E S : Finset α} (hSE : S ⊆ E) :
    (∑ ω ∈ Finset.univ.filter (fun ω : E → Bool =>
        (bernSubCard E S ω : ℝ) < (2 / 3 : ℝ) * (p * (S.card : ℝ))),
      bernProb p E ω) ≤ Real.exp (-(p * (S.card : ℝ)) / 18) := by
  have heq : (Finset.univ.filter (fun ω : E → Bool =>
      (bernSubCard E S ω : ℝ) < (2 / 3 : ℝ) * (p * (S.card : ℝ)))) =
    Finset.univ.filter (fun ω : E → Bool =>
      (bernCard S (fun s => ω ⟨s.1, hSE s.2⟩) : ℝ) < (2 / 3 : ℝ) * (p * (S.card : ℝ))) := by
    ext ω; simp [bernSubCard_eq_bernCard_restrict hSE ω]
  rw [heq]
  exact (sum_bernProb_filter_subset_eq hSE
    (fun ω₁ => (bernCard S ω₁ : ℝ) < (2 / 3 : ℝ) * (p * (S.card : ℝ)))).trans_le
    (chernoff_lower_third hp0 hp1 S)

end BernProb

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice
