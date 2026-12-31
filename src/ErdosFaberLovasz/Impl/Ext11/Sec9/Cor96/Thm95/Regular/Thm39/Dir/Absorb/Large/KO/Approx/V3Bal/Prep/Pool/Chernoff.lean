import Mathlib

/-!
# Uniform `Fin K` Coloring Chernoff Bounds for `V3_BAL_PREP_POOL`

Provides exact finite-probability uniform coloring bounds (`unifProb`, union bounds,
MGF factorization, lower-tail Chernoff bound `exp(-δ² μ / 2)`, and upper-tail
Chernoff bound `exp(-D/4)` when `μ ≤ D/8`) over `α → Fin K`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.Pool.Chernoff

open scoped BigOperators

section UnifProb

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Uniform probability of an event `P` over `α → Fin K`. -/
noncomputable def unifProb {K : ℕ} (P : (α → Fin K) → Prop) : ℝ :=
  open Classical in
  ((Finset.univ.filter P).card : ℝ) / ((Fintype.card (α → Fin K) : ℕ) : ℝ)

lemma unifProb_nonneg {K : ℕ} (P : (α → Fin K) → Prop) :
    0 ≤ unifProb P := by
  classical
  unfold unifProb; positivity

lemma unifProb_eq_zero {K : ℕ} {P : (α → Fin K) → Prop} (h : ∀ ω, ¬ P ω) :
    unifProb P = 0 := by
  classical
  unfold unifProb
  have hemp : @Finset.filter _ P (fun _ => Classical.propDecidable _) Finset.univ = ∅ := by
    ext ω; simp [h ω]
  rw [hemp]; simp

lemma unifProb_mono {K : ℕ} {P Q : (α → Fin K) → Prop}
    (himp : ∀ ω, P ω → Q ω) : unifProb P ≤ unifProb Q := by
  classical
  unfold unifProb
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Nat.cast_le.mpr (Finset.card_le_card (fun ω hω =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp ω (Finset.mem_filter.mp hω).2⟩))

lemma unifProb_union_le {K : ℕ} (P Q : (α → Fin K) → Prop) :
    unifProb (fun ω => P ω ∨ Q ω) ≤ unifProb P + unifProb Q := by
  classical
  unfold unifProb
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Nat.cast_add]
  refine Nat.cast_le.mpr ((Finset.card_le_card ?_).trans (Finset.card_union_le _ _))
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
  rcases hω with hP | hQ
  · exact Finset.mem_union_left _ (by simp [hP])
  · exact Finset.mem_union_right _ (by simp [hQ])

lemma unifProb_biUnion_le {K : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → (α → Fin K) → Prop) :
    unifProb (fun ω => ∃ i ∈ s, P i ω) ≤ ∑ i ∈ s, unifProb (P i) := by
  classical
  unfold unifProb
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Nat.cast_sum]
  refine Nat.cast_le.mpr ((Finset.card_le_card ?_).trans Finset.card_biUnion_le)
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
  rcases hω with ⟨i, hi, hPi⟩
  exact Finset.mem_biUnion.mpr ⟨i, hi, by simp [hPi]⟩

lemma exists_not_of_unifProb_lt_one {K : ℕ} (hK : 0 < K)
    (P : (α → Fin K) → Prop) (hlt : unifProb P < 1) :
    ∃ ω : α → Fin K, ¬ P ω := by
  classical
  have hcard_pos : 0 < Fintype.card (α → Fin K) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pos_pow_of_pos _ hK
  have hden_pos : (0 : ℝ) < (Fintype.card (α → Fin K) : ℝ) := by exact_mod_cast hcard_pos
  unfold unifProb at hlt
  have hlt' : ((Finset.univ.filter P).card : ℝ) < (Fintype.card (α → Fin K) : ℝ) :=
    (div_lt_one hden_pos).mp hlt
  have hlt_nat : (Finset.univ.filter P).card < (Finset.univ : Finset (α → Fin K)).card := by
    rw [Finset.card_univ]; exact_mod_cast hlt'
  by_contra hall
  push_neg at hall
  have hfeq : Finset.univ.filter P = Finset.univ :=
    Finset.filter_true_of_mem (fun ω _ => hall ω)
  rw [hfeq] at hlt_nat
  exact lt_irrefl _ hlt_nat

lemma sum_prod_fin_fun {K : ℕ} (f : α → Fin K → ℝ) :
    ∑ ω : α → Fin K, ∏ x : α, f x (ω x) = ∏ x : α, ∑ c : Fin K, f x c := by
  simpa using (Fintype.prod_sum f).symm

lemma mgf_unif_coloring {K : ℕ} (hK : 0 < K) (A : Finset α) (c : Fin K) (t : ℝ) :
    (∑ ω : α → Fin K, Real.exp (t * ((A.filter (fun x => ω x = c)).card : ℝ))) /
      ((Fintype.card (α → Fin K) : ℕ) : ℝ) =
      (1 + (Real.exp t - 1) / (K : ℝ)) ^ A.card := by
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hK
  let f : α → Fin K → ℝ := fun x k =>
    if x ∈ A then (if k = c then Real.exp t else 1) else 1
  have hterm : ∀ ω : α → Fin K,
      Real.exp (t * ((A.filter (fun x => ω x = c)).card : ℝ)) = ∏ x : α, f x (ω x) := by
    intro ω
    have hcard : ((A.filter (fun x => ω x = c)).card : ℝ) =
        ∑ x : α, (if x ∈ A then (if ω x = c then (1 : ℝ) else 0) else 0) := by
      rw [Finset.card_filter]
      push_cast
      rw [← Finset.sum_filter]
      rw [Finset.sum_ite]
      simp [Finset.filter_comm]
    rw [hcard, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl (fun x _ => ?_)
    dsimp only [f]
    split_ifs <;> simp
  simp_rw [hterm, sum_prod_fin_fun]
  have hprod : ∏ x : α, ∑ k : Fin K, f x k =
      ((K : ℝ) ^ (Fintype.card α - A.card)) * ((K : ℝ) + (Real.exp t - 1)) ^ A.card := by
    have hsplit : (Finset.univ : Finset α) = A ∪ Aᶜ := by simp
    have hdisj : Disjoint A Aᶜ := disjoint_compl_right
    rw [show (∏ x : α, ∑ k : Fin K, f x k) =
        (∏ x ∈ A, ∑ k : Fin K, f x k) * (∏ x ∈ Aᶜ, ∑ k : Fin K, f x k) by
      rw [← Finset.prod_union hdisj, ← hsplit]]
    have hA : ∀ x ∈ A, ∑ k : Fin K, f x k = (K : ℝ) + (Real.exp t - 1) := by
      intro x hx
      have : ∀ k : Fin K, f x k = 1 + if k = c then Real.exp t - 1 else 0 := fun k => by
        dsimp only [f]; rw [if_pos hx]; split_ifs <;> ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hAc : ∀ x ∈ Aᶜ, ∑ k : Fin K, f x k = (K : ℝ) := by
      intro x hx
      have hx' : x ∉ A := Finset.mem_compl.mp hx
      have : ∀ k : Fin K, f x k = 1 := fun k => by dsimp only [f]; rw [if_neg hx']
      simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Finset.prod_congr rfl hA, Finset.prod_congr rfl hAc, Finset.prod_const, Finset.prod_const,
      Finset.card_compl]
    ring
  rw [hprod, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hle : A.card ≤ Fintype.card α := Finset.card_le_univ A
  have hpow : (K : ℝ) ^ Fintype.card α = (K : ℝ) ^ (Fintype.card α - A.card) * (K : ℝ) ^ A.card := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, mul_div_mul_left _ _ (pow_ne_zero _ hKr), ← div_pow, add_div, div_self hKr]

private lemma exp_neg_le_quad {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have hderiv : ∀ x : ℝ, 0 ≤ x →
      0 ≤ (1 - x + x ^ 2 / 2) - Real.exp (-x) := by
    intro x hx
    have h1 : ∀ y : ℝ, 0 ≤ y → 1 - y ≤ Real.exp (-y) := fun y _ => by
      linarith [Real.add_one_le_exp (-y)]
    let g : ℝ → ℝ := fun y => (1 - y + y ^ 2 / 2) - Real.exp (-y)
    have hg0 : g 0 = 0 := by simp [g]
    have hg_mono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (by fun_prop : Continuous g).continuousOn
      · exact (by fun_prop : Differentiable ℝ g).differentiableOn
      · intro y hy
        have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
        have hdg : deriv g y = -(1 - y) + Real.exp (-y) := by
          have hd1 : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2) (-1 + y) y := by
            have := ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
              ((hasDerivAt_pow 2 y).div_const 2)
            convert this using 1; ring
          have hd2 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y := by
            simpa using (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
          rw [(hd1.sub hd2).deriv]; ring
        rw [hdg]; linarith [h1 y hy0]
    have := hg_mono (Set.left_mem_Ici) hx hx
    rw [hg0] at this
    exact this
  linarith [hderiv t ht]

/-- Lower-tail Chernoff bound for uniform `Fin K` coloring:
if `0 < δ` and `a ≤ (1 - δ) * (A.card / K)`, then
`Pr[X ≤ a] ≤ exp(-δ² * (A.card / K) / 2)`. -/
lemma unifProb_chernoff_lower {K : ℕ} (hK : 0 < K) (A : Finset α) (c : Fin K)
    {a δ : ℝ} (hδ0 : 0 < δ) (ha : a ≤ (1 - δ) * ((A.card : ℝ) / (K : ℝ))) :
    unifProb (fun ω : α → Fin K => ((A.filter (fun x => ω x = c)).card : ℝ) ≤ a) ≤
      Real.exp (-(δ ^ 2 * ((A.card : ℝ) / (K : ℝ)) / 2)) := by
  classical
  set μ : ℝ := (A.card : ℝ) / (K : ℝ)
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hden_pos : (0 : ℝ) < ((Fintype.card (α → Fin K) : ℕ) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast Nat.pos_pow_of_pos _ hK
  have hmarkov : unifProb (fun ω : α → Fin K => ((A.filter (fun x => ω x = c)).card : ℝ) ≤ a) ≤
      Real.exp (δ * a) *
        ((∑ ω : α → Fin K, Real.exp ((-δ) * ((A.filter (fun x => ω x = c)).card : ℝ))) /
          ((Fintype.card (α → Fin K) : ℕ) : ℝ)) := by
    unfold unifProb
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hden_pos]
    calc ((Finset.univ.filter (fun ω : α → Fin K =>
            ((A.filter (fun x => ω x = c)).card : ℝ) ≤ a)).card : ℝ)
        = ∑ _ω ∈ Finset.univ.filter (fun ω : α → Fin K =>
            ((A.filter (fun x => ω x = c)).card : ℝ) ≤ a), (1 : ℝ) := by simp
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : α → Fin K =>
            ((A.filter (fun x => ω x = c)).card : ℝ) ≤ a),
            Real.exp (δ * a) * Real.exp ((-δ) * ((A.filter (fun x => ω x = c)).card : ℝ)) := by
          refine Finset.sum_le_sum (fun ω hω => ?_)
          have hle := (Finset.mem_filter.mp hω).2
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
      _ ≤ ∑ ω : α → Fin K,
            Real.exp (δ * a) * Real.exp ((-δ) * ((A.filter (fun x => ω x = c)).card : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg (fun ω => by positivity)
      _ = Real.exp (δ * a) *
            ∑ ω : α → Fin K, Real.exp ((-δ) * ((A.filter (fun x => ω x = c)).card : ℝ)) := by
          rw [Finset.mul_sum]
  rw [mgf_unif_coloring hK A c (-δ)] at hmarkov
  have hbase : 1 + (Real.exp (-δ) - 1) / (K : ℝ) ≤
      Real.exp ((-δ + δ ^ 2 / 2) / (K : ℝ)) := by
    have hq := exp_neg_le_quad (le_of_lt hδ0)
    have h1 : 1 + (Real.exp (-δ) - 1) / (K : ℝ) ≤ 1 + (-δ + δ ^ 2 / 2) / (K : ℝ) := by
      gcongr; linarith
    exact h1.trans (by linarith [Real.add_one_le_exp ((-δ + δ ^ 2 / 2) / (K : ℝ))])
  have hbase_nn : 0 ≤ 1 + (Real.exp (-δ) - 1) / (K : ℝ) := by
    have h1 : 1 ≤ (K : ℝ) := by exact_mod_cast hK
    have h2 : (Real.exp (-δ) - 1) / (K : ℝ) ≥ -1 := by
      rw [ge_iff_le, le_div_iff₀ hKr]
      linarith [Real.exp_pos (-δ)]
    linarith
  have hpow : (1 + (Real.exp (-δ) - 1) / (K : ℝ)) ^ A.card ≤
      Real.exp (μ * (-δ + δ ^ 2 / 2)) := by
    calc (1 + (Real.exp (-δ) - 1) / (K : ℝ)) ^ A.card
        ≤ (Real.exp ((-δ + δ ^ 2 / 2) / (K : ℝ))) ^ A.card := pow_le_pow_left₀ hbase_nn hbase _
      _ = Real.exp ((A.card : ℝ) * ((-δ + δ ^ 2 / 2) / (K : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (μ * (-δ + δ ^ 2 / 2)) := by congr 1; simp only [μ]; ring
  calc unifProb (fun ω : α → Fin K => ((A.filter (fun x => ω x = c)).card : ℝ) ≤ a)
      ≤ Real.exp (δ * a) * Real.exp (μ * (-δ + δ ^ 2 / 2)) :=
        hmarkov.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _))
    _ = Real.exp (δ * a + μ * (-δ + δ ^ 2 / 2)) := by rw [← Real.exp_add]
    _ ≤ Real.exp (-(δ ^ 2 * μ / 2)) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith

/-- Upper-tail Chernoff bound for uniform `Fin K` coloring:
if `8 * A.card ≤ K * D` (so `μ = A.card / K ≤ D / 8`), then
`Pr[D / 2 ≤ X] ≤ exp(-D / 4)`. -/
lemma unifProb_chernoff_upper {K : ℕ} (hK : 0 < K) (A : Finset α) (c : Fin K)
    {D : ℝ} (hμ : 8 * (A.card : ℝ) ≤ (K : ℝ) * D) :
    unifProb (fun ω : α → Fin K => D / 2 ≤ ((A.filter (fun x => ω x = c)).card : ℝ)) ≤
      Real.exp (-D / 4) := by
  classical
  set μ : ℝ := (A.card : ℝ) / (K : ℝ)
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hden_pos : (0 : ℝ) < ((Fintype.card (α → Fin K) : ℕ) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast Nat.pos_pow_of_pos _ hK
  have hmarkov : unifProb (fun ω : α → Fin K => D / 2 ≤ ((A.filter (fun x => ω x = c)).card : ℝ)) ≤
      Real.exp (-(D / 2)) *
        ((∑ ω : α → Fin K, Real.exp ((1 : ℝ) * ((A.filter (fun x => ω x = c)).card : ℝ))) /
          ((Fintype.card (α → Fin K) : ℕ) : ℝ)) := by
    unfold unifProb
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hden_pos]
    calc ((Finset.univ.filter (fun ω : α → Fin K =>
            D / 2 ≤ ((A.filter (fun x => ω x = c)).card : ℝ))).card : ℝ)
        = ∑ _ω ∈ Finset.univ.filter (fun ω : α → Fin K =>
            D / 2 ≤ ((A.filter (fun x => ω x = c)).card : ℝ)), (1 : ℝ) := by simp
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : α → Fin K =>
            D / 2 ≤ ((A.filter (fun x => ω x = c)).card : ℝ)),
            Real.exp (-(D / 2)) * Real.exp ((1 : ℝ) * ((A.filter (fun x => ω x = c)).card : ℝ)) := by
          refine Finset.sum_le_sum (fun ω hω => ?_)
          have hge := (Finset.mem_filter.mp hω).2
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith)
      _ ≤ ∑ ω : α → Fin K,
            Real.exp (-(D / 2)) * Real.exp ((1 : ℝ) * ((A.filter (fun x => ω x = c)).card : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg (fun ω => by positivity)
      _ = Real.exp (-(D / 2)) *
            ∑ ω : α → Fin K, Real.exp ((1 : ℝ) * ((A.filter (fun x => ω x = c)).card : ℝ)) := by
          rw [Finset.mul_sum]
  rw [mgf_unif_coloring hK A c 1] at hmarkov
  have hexp1 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
  have hbase : 1 + (Real.exp 1 - 1) / (K : ℝ) ≤ Real.exp (2 / (K : ℝ)) := by
    have h1 : 1 + (Real.exp 1 - 1) / (K : ℝ) ≤ 1 + 2 / (K : ℝ) := by gcongr
    exact h1.trans (by linarith [Real.add_one_le_exp (2 / (K : ℝ))])
  have hbase_nn : 0 ≤ 1 + (Real.exp 1 - 1) / (K : ℝ) := by
    have : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    positivity
  have hpow : (1 + (Real.exp 1 - 1) / (K : ℝ)) ^ A.card ≤ Real.exp (2 * μ) := by
    calc (1 + (Real.exp 1 - 1) / (K : ℝ)) ^ A.card
        ≤ (Real.exp (2 / (K : ℝ))) ^ A.card := pow_le_pow_left₀ hbase_nn hbase _
      _ = Real.exp ((A.card : ℝ) * (2 / (K : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (2 * μ) := by congr 1; simp only [μ]; ring
  have hμ_le : μ ≤ D / 8 := by
    simp only [μ]
    rw [div_le_div_iff₀ hKr (by norm_num : (0 : ℝ) < 8)]
    linarith
  calc unifProb (fun ω : α → Fin K => D / 2 ≤ ((A.filter (fun x => ω x = c)).card : ℝ))
      ≤ Real.exp (-(D / 2)) * Real.exp (2 * μ) :=
        hmarkov.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _))
    _ = Real.exp (-(D / 2) + 2 * μ) := by rw [← Real.exp_add]
    _ ≤ Real.exp (-D / 4) := Real.exp_le_exp.mpr (by linarith)

end UnifProb

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.Pool.Chernoff
