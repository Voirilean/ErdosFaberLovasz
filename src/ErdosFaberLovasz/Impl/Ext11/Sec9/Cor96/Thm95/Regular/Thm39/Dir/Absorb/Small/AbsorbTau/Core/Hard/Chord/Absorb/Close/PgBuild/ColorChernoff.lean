import Mathlib

/-!
# Uniform 50-coloring Chernoff bounds for `Close/PgBuild`

Self-contained uniform product probability on `V1 → Fin 50` with direct MGF factorization
(`Fintype.prod_sum`), two-sided Chernoff bounds for any `δ ∈ (0, 1]`, and a simultaneous
union-bound existence lemma `exists_good_50coloring`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild

open scoped BigOperators

section ColorChernoff

variable {V : Type*} [DecidableEq V]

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
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hderiv t).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have h0 : f 0 ≤ f x := hmono Set.left_mem_Ici hx hx
  simp only [f, neg_zero, Real.exp_zero, zero_pow two_ne_zero, zero_div, sub_zero, add_zero,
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
      have hexp : Real.exp t ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (interior_subset ht).2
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
  simp only [g, add_zero, zero_pow two_ne_zero, Real.exp_zero, sub_self] at h0
  linarith

/-- Uniform weight `(1/50)^|V1|` on `V1 → Fin 50`. -/
noncomputable def unifW (V1 : Finset V) : ℝ := (1 / 50 : ℝ) ^ V1.card

omit [DecidableEq V] in
lemma unifW_nonneg (V1 : Finset V) : 0 ≤ unifW V1 := by
  unfold unifW; positivity

/-- Number of vertices of `S` receiving color `b` under `ω : V1 → Fin 50`. -/
def colorCount (V1 S : Finset V) (b : Fin 50) (ω : V1 → Fin 50) : ℕ :=
  (S.filter (fun v => ∃ hv : v ∈ V1, ω ⟨v, hv⟩ = b)).card

lemma sum_unifW_mul_exp {V1 S : Finset V} (hSV1 : S ⊆ V1) (b : Fin 50) (t : ℝ) :
    (∑ ω : V1 → Fin 50, unifW V1 * Real.exp (t * (colorCount V1 S b ω : ℝ))) =
      ((49 / 50 : ℝ) + (1 / 50 : ℝ) * Real.exp t) ^ S.card := by
  have hterm : ∀ ω : V1 → Fin 50,
      unifW V1 * Real.exp (t * (colorCount V1 S b ω : ℝ)) =
        ∏ v : V1, ((1 / 50 : ℝ) * (if v.1 ∈ S ∧ ω v = b then Real.exp t else 1)) := by
    intro ω
    have hcard : colorCount V1 S b ω =
        (Finset.univ.filter (fun v : V1 => v.1 ∈ S ∧ ω v = b)).card := by
      unfold colorCount
      refine Finset.card_bij (fun v hv => ⟨v, hSV1 (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvS, _, hω⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, hω⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨_, hvS, hω⟩
        exact ⟨v.1, Finset.mem_filter.mpr ⟨hvS, v.2, hω⟩, Subtype.ext rfl⟩
    have hexp : Real.exp (t * (colorCount V1 S b ω : ℝ)) =
        ∏ v : V1, (if v.1 ∈ S ∧ ω v = b then Real.exp t else 1) := by
      rw [hcard, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        ← Real.exp_nat_mul]
      congr 1; ring
    have hw : unifW V1 = ∏ _v : V1, (1 / 50 : ℝ) := by
      unfold unifW; rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [hw, hexp, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  have hprod := (Fintype.prod_sum (fun (v : V1) (c : Fin 50) =>
    (1 / 50 : ℝ) * (if v.1 ∈ S ∧ c = b then Real.exp t else 1))).symm
  rw [hprod]
  have hinner : ∀ v : V1,
      (∑ c : Fin 50, (1 / 50 : ℝ) * (if v.1 ∈ S ∧ c = b then Real.exp t else 1)) =
        if v.1 ∈ S then (49 / 50 : ℝ) + (1 / 50 : ℝ) * Real.exp t else 1 := by
    intro v
    by_cases hv : v.1 ∈ S
    · simp only [hv, true_and, if_true, ← Finset.mul_sum]
      have hsum : (∑ c : Fin 50, if c = b then Real.exp t else 1) =
          Real.exp t + 49 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
        have h1 : (Finset.univ.filter (fun c : Fin 50 => c = b)).card = 1 := by
          rw [Finset.filter_eq', if_pos (Finset.mem_univ b), Finset.card_singleton]
        have h2 : (Finset.univ.filter (fun c : Fin 50 => ¬c = b)).card = 49 := by
          have := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin 50)))
            (p := fun c => c = b)
          rw [h1, Finset.card_univ, Fintype.card_fin] at this
          omega
        rw [h1, h2]; norm_num
      rw [hsum]; ring
    · simp [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hinner]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
  · intro v hv; exact (Finset.mem_filter.mp hv).2
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro x hx; exact ⟨⟨x, hSV1 hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

lemma sum_unifW (V1 : Finset V) : (∑ _ω : V1 → Fin 50, unifW V1) = 1 := by
  have h := sum_unifW_mul_exp (Finset.empty_subset V1) (0 : Fin 50) 0
  simpa using h

lemma chernoff_color_upper {V1 S : Finset V} (hSV1 : S ⊆ V1) (b : Fin 50)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∑ _ω ∈ Finset.univ.filter (fun ω : V1 → Fin 50 =>
        (1 + δ) * ((S.card : ℝ) / 50) < (colorCount V1 S b ω : ℝ)), unifW V1) ≤
      Real.exp (-(δ ^ 2) * (S.card : ℝ) / 200) := by
  set t : ℝ := δ / 2
  set μ : ℝ := (S.card : ℝ) / 50
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by dsimp [t]; linarith
  have hmarkov : (∑ _ω ∈ Finset.univ.filter (fun ω : V1 → Fin 50 =>
        (1 + δ) * μ < (colorCount V1 S b ω : ℝ)), unifW V1) * Real.exp (t * ((1 + δ) * μ)) ≤
      ∑ ω : V1 → Fin 50, unifW V1 * Real.exp (t * (colorCount V1 S b ω : ℝ)) := by
    rw [Finset.sum_mul]
    calc ∑ _ω ∈ Finset.univ.filter (fun ω : V1 → Fin 50 =>
            (1 + δ) * μ < (colorCount V1 S b ω : ℝ)),
          unifW V1 * Real.exp (t * ((1 + δ) * μ))
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω : V1 → Fin 50 =>
            (1 + δ) * μ < (colorCount V1 S b ω : ℝ)),
          unifW V1 * Real.exp (t * (colorCount V1 S b ω : ℝ)) := by
            refine Finset.sum_le_sum fun ω hω => ?_
            refine mul_le_mul_of_nonneg_left ?_ (unifW_nonneg V1)
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2.le ht0)
      _ ≤ ∑ ω : V1 → Fin 50, unifW V1 * Real.exp (t * (colorCount V1 S b ω : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (unifW_nonneg V1) (Real.exp_pos _).le
  rw [sum_unifW_mul_exp hSV1 b t] at hmarkov
  have hbase : (49 / 50 : ℝ) + (1 / 50 : ℝ) * Real.exp t ≤ Real.exp ((t + t ^ 2) / 50) := by
    have h1 := exp_le_one_add_add_sq ht0 ht1
    have h2 := Real.add_one_le_exp ((t + t ^ 2) / 50)
    linarith
  have hbase0 : 0 ≤ (49 / 50 : ℝ) + (1 / 50 : ℝ) * Real.exp t := by positivity
  have hmgf : ((49 / 50 : ℝ) + (1 / 50 : ℝ) * Real.exp t) ^ S.card ≤
      Real.exp ((t + t ^ 2) * μ) := by
    calc ((49 / 50 : ℝ) + (1 / 50 : ℝ) * Real.exp t) ^ S.card
        ≤ (Real.exp ((t + t ^ 2) / 50)) ^ S.card := pow_le_pow_left₀ hbase0 hbase S.card
      _ = Real.exp ((t + t ^ 2) * μ) := by
          rw [← Real.exp_nat_mul]; congr 1; dsimp [μ]; ring
  have hdiv : (∑ _ω ∈ Finset.univ.filter (fun ω : V1 → Fin 50 =>
        (1 + δ) * μ < (colorCount V1 S b ω : ℝ)), unifW V1) ≤
      Real.exp ((t + t ^ 2) * μ - t * ((1 + δ) * μ)) := by
    rw [Real.exp_sub]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (hmarkov.trans hmgf)
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  dsimp [t, μ]
  have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
  nlinarith

lemma chernoff_color_lower {V1 S : Finset V} (hSV1 : S ⊆ V1) (b : Fin 50)
    {δ : ℝ} (hδ0 : 0 < δ) :
    (∑ _ω ∈ Finset.univ.filter (fun ω : V1 → Fin 50 =>
        (colorCount V1 S b ω : ℝ) < (1 - δ) * ((S.card : ℝ) / 50)), unifW V1) ≤
      Real.exp (-(δ ^ 2) * (S.card : ℝ) / 200) := by
  set t : ℝ := δ / 2
  set μ : ℝ := (S.card : ℝ) / 50
  have ht0 : 0 ≤ t := by positivity
  have hmarkov : (∑ _ω ∈ Finset.univ.filter (fun ω : V1 → Fin 50 =>
        (colorCount V1 S b ω : ℝ) < (1 - δ) * μ), unifW V1) * Real.exp (-t * ((1 - δ) * μ)) ≤
      ∑ ω : V1 → Fin 50, unifW V1 * Real.exp (-t * (colorCount V1 S b ω : ℝ)) := by
    rw [Finset.sum_mul]
    calc ∑ _ω ∈ Finset.univ.filter (fun ω : V1 → Fin 50 =>
            (colorCount V1 S b ω : ℝ) < (1 - δ) * μ),
          unifW V1 * Real.exp (-t * ((1 - δ) * μ))
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω : V1 → Fin 50 =>
            (colorCount V1 S b ω : ℝ) < (1 - δ) * μ),
          unifW V1 * Real.exp (-t * (colorCount V1 S b ω : ℝ)) := by
            refine Finset.sum_le_sum fun ω hω => ?_
            refine mul_le_mul_of_nonneg_left ?_ (unifW_nonneg V1)
            exact Real.exp_le_exp.mpr
              (mul_le_mul_of_nonpos_left (Finset.mem_filter.mp hω).2.le (by linarith))
      _ ≤ ∑ ω : V1 → Fin 50, unifW V1 * Real.exp (-t * (colorCount V1 S b ω : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (unifW_nonneg V1) (Real.exp_pos _).le
  rw [sum_unifW_mul_exp hSV1 b (-t)] at hmarkov
  have hbase : (49 / 50 : ℝ) + (1 / 50 : ℝ) * Real.exp (-t) ≤
      Real.exp ((-t + t ^ 2 / 2) / 50) := by
    have h1 := exp_neg_le_one_sub_add_sq_half ht0
    have h2 := Real.add_one_le_exp ((-t + t ^ 2 / 2) / 50)
    linarith
  have hbase0 : 0 ≤ (49 / 50 : ℝ) + (1 / 50 : ℝ) * Real.exp (-t) := by positivity
  have hmgf : ((49 / 50 : ℝ) + (1 / 50 : ℝ) * Real.exp (-t)) ^ S.card ≤
      Real.exp ((-t + t ^ 2 / 2) * μ) := by
    calc ((49 / 50 : ℝ) + (1 / 50 : ℝ) * Real.exp (-t)) ^ S.card
        ≤ (Real.exp ((-t + t ^ 2 / 2) / 50)) ^ S.card := pow_le_pow_left₀ hbase0 hbase S.card
      _ = Real.exp ((-t + t ^ 2 / 2) * μ) := by
          rw [← Real.exp_nat_mul]; congr 1; dsimp [μ]; ring
  have hdiv : (∑ _ω ∈ Finset.univ.filter (fun ω : V1 → Fin 50 =>
        (colorCount V1 S b ω : ℝ) < (1 - δ) * μ), unifW V1) ≤
      Real.exp ((-t + t ^ 2 / 2) * μ - (-t) * ((1 - δ) * μ)) := by
    rw [Real.exp_sub]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (hmarkov.trans hmgf)
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  dsimp [t, μ]
  have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
  have hδsq : 0 ≤ δ ^ 2 := by positivity
  nlinarith

omit [DecidableEq V] in
private lemma sum_unifW_biUnion_le {ι : Type*} [DecidableEq ι] (V1 : Finset V) (I : Finset ι)
    (B : ι → Finset (V1 → Fin 50)) :
    (∑ _ω ∈ I.biUnion B, unifW V1) ≤ ∑ i ∈ I, ∑ _ω ∈ B i, unifW V1 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := B a) (s₂ := s.biUnion B) (f := fun _ => unifW V1)
    have hi : 0 ≤ ∑ _ω ∈ B a ∩ s.biUnion B, unifW V1 :=
      Finset.sum_nonneg fun _ _ => unifW_nonneg V1
    linarith

/-- Simultaneous upper/lower Chernoff union-bound lemma for uniform 50-colorings of `V1`. -/
lemma exists_good_50coloring (V1 : Finset V)
    (U L : Finset (Finset V × Fin 50)) {δU δL : ℝ}
    (hδU0 : 0 < δU) (hδU1 : δU ≤ 1) (hδL0 : 0 < δL)
    (hU_sub : ∀ p ∈ U, p.1 ⊆ V1) (hL_sub : ∀ p ∈ L, p.1 ⊆ V1)
    (hprob : (∑ p ∈ U, Real.exp (-(δU ^ 2) * (p.1.card : ℝ) / 200)) +
        (∑ p ∈ L, Real.exp (-(δL ^ 2) * (p.1.card : ℝ) / 200)) < 1) :
    ∃ ω : V1 → Fin 50,
      (∀ p ∈ U, (colorCount V1 p.1 p.2 ω : ℝ) ≤ (1 + δU) * ((p.1.card : ℝ) / 50)) ∧
      (∀ p ∈ L, (1 - δL) * ((p.1.card : ℝ) / 50) ≤ (colorCount V1 p.1 p.2 ω : ℝ)) := by
  let badU : Finset V × Fin 50 → Finset (V1 → Fin 50) := fun p =>
    Finset.univ.filter (fun ω =>
      (1 + δU) * ((p.1.card : ℝ) / 50) < (colorCount V1 p.1 p.2 ω : ℝ))
  let badL : Finset V × Fin 50 → Finset (V1 → Fin 50) := fun p =>
    Finset.univ.filter (fun ω =>
      (colorCount V1 p.1 p.2 ω : ℝ) < (1 - δL) * ((p.1.card : ℝ) / 50))
  let bad : Finset (V1 → Fin 50) := U.biUnion badU ∪ L.biUnion badL
  have hbad_lt : (∑ _ω ∈ bad, unifW V1) < 1 := by
    have hu := Finset.sum_union_inter (s₁ := U.biUnion badU) (s₂ := L.biUnion badL)
      (f := fun _ => unifW V1)
    have hi : 0 ≤ ∑ _ω ∈ U.biUnion badU ∩ L.biUnion badL, unifW V1 :=
      Finset.sum_nonneg fun _ _ => unifW_nonneg V1
    have h1 : (∑ _ω ∈ U.biUnion badU, unifW V1) ≤
        ∑ p ∈ U, Real.exp (-(δU ^ 2) * (p.1.card : ℝ) / 200) :=
      (sum_unifW_biUnion_le V1 U badU).trans
        (Finset.sum_le_sum fun p hp => chernoff_color_upper (hU_sub p hp) p.2 hδU0 hδU1)
    have h2 : (∑ _ω ∈ L.biUnion badL, unifW V1) ≤
        ∑ p ∈ L, Real.exp (-(δL ^ 2) * (p.1.card : ℝ) / 200) :=
      (sum_unifW_biUnion_le V1 L badL).trans
        (Finset.sum_le_sum fun p hp => chernoff_color_lower (hL_sub p hp) p.2 hδL0)
    linarith
  have hne : (Finset.univ \ bad).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have heq : bad = Finset.univ :=
      Finset.Subset.antisymm (Finset.subset_univ _) (Finset.sdiff_eq_empty_iff_subset.mp hempty)
    rw [heq, sum_unifW] at hbad_lt
    linarith
  obtain ⟨ω, hω⟩ := hne
  have hnot : ω ∉ bad := (Finset.mem_sdiff.mp hω).2
  refine ⟨ω, ?_, ?_⟩
  · intro p hp
    by_contra hgt; push_neg at hgt
    exact hnot (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩))
  · intro p hp
    by_contra hlt; push_neg at hlt
    exact hnot (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩))

end ColorChernoff

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild
