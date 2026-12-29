import Mathlib
import ErdosFaberLovasz.Specs.Molloy64Tools

/-!
# Molloy--Reed Theorem 6.4: Talagrand's Inequality for Certifiable Lipschitz Functions

Formalization of `ErdosFaberLovasz.Specs.Molloy64Tools.TalagrandStatement`:
for a 1-Lipschitz, `r`-certifiable function `f : (V → Fin k) → ℕ` on the uniform finite
product space `V → Fin k` (`1 ≤ k`, `1 ≤ r`), and any `t ≥ 30 (√(r · E[f]) + r)`,
`Pr[|f - E[f]| ≥ t] ≤ 4 exp(-t² / (32 r (E[f] + t)))`.

The proof follows Talagrand (1995) / Alon--Spencer Ch. 7.7 / Molloy--Reed Ch. 10:
1. Elementary calculus and weighted Hölder lemmas.
2. Talagrand's convex distance inequality `E[exp(d_T(σ, A)² / 4)] ≤ 1 / Pr[A]` by induction
   on the number of coordinates `n = |V|`.
3. Reduction of `r`-certifiable 1-Lipschitz functions to `Pr[f ≤ b] · Pr[f ≥ m] ≤ exp(-(m-b)²/(4 r m))`.
4. Tail-sum bound `|E[f] - M| ≤ 8 (√(r M) + r)` for a median `M` of `f`, yielding the final
   two-sided concentration bound around `E[f]`.
-/

namespace ErdosFaberLovasz.Impl.Thm61.Molloy64.Talagrand

open ErdosFaberLovasz.Specs.Molloy64Tools
open scoped BigOperators

section CalculusHelpers

private lemma exp_two_u_sub_sq_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (2 * u - u ^ 2) ≤ 2 * Real.exp u - 1 := by
  let g : ℝ → ℝ := fun x => 2 * Real.exp x - 1 - Real.exp (2 * x - x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt g
      (2 * Real.exp x - Real.exp (2 * x - x ^ 2) * (2 - 2 * x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.exp t - 1) (2 * Real.exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).const_mul 2).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ => 2 * t - t ^ 2) (2 - 2 * x) x := by
      have ha : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      have hb : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      exact ha.sub hb
    exact h1.sub (h2.exp)
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt).continuousOn
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      have h1 : 1 - x ≤ Real.exp (-x) := by
        have := Real.add_one_le_exp (-x)
        linarith
      have h2 : (1 - x) * Real.exp (x - x ^ 2) ≤ Real.exp (-x ^ 2) := by
        have hpos : 0 ≤ Real.exp (x - x ^ 2) := le_of_lt (Real.exp_pos _)
        calc
          (1 - x) * Real.exp (x - x ^ 2) ≤ Real.exp (-x) * Real.exp (x - x ^ 2) :=
            mul_le_mul_of_nonneg_right h1 hpos
          _ = Real.exp (-x ^ 2) := by rw [← Real.exp_add]; ring_nf
      have h3 : Real.exp (-x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h4 : (1 - x) * Real.exp (x - x ^ 2) ≤ 1 := le_trans h2 h3
      have h5 : Real.exp (2 * x - x ^ 2) = Real.exp x * Real.exp (x - x ^ 2) := by
        rw [← Real.exp_add]; ring_nf
      rw [h5]
      have hexp_pos : 0 < Real.exp x := Real.exp_pos x
      nlinarith
  have hge : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  have hg0 : g 0 = 0 := by simp [g]; norm_num
  rw [hg0] at hge
  dsimp only [g] at hge
  linarith

private lemma exp_quarter_le_two : Real.exp (1 / 4 : ℝ) ≤ 2 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4 : ℝ) := by
    have := Real.add_one_le_exp (-1 / 4 : ℝ)
    linarith
  have h2 : Real.exp (1 / 4 : ℝ) * Real.exp (-1 / 4 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
  nlinarith

private lemma exists_lambda_talagrand {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ r ^ (-lam) * Real.exp ((1 - lam) ^ 2 / 4) ≤ 2 - r := by
  by_cases hsmall : r ≤ Real.exp (-1 / 2 : ℝ)
  · refine ⟨0, le_rfl, by norm_num, ?_⟩
    simp only [neg_zero, Real.rpow_zero, one_mul, sub_zero, one_pow]
    have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4 : ℝ) := by
      have := Real.add_one_le_exp (-1 / 4 : ℝ); linarith
    have h1' : Real.exp (1 / 4 : ℝ) * Real.exp (-1 / 4 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    have h2 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
      nlinarith
    have h3 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
    have h3' : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    have h4 : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
      have hpos : 0 < Real.exp (-1 / 2 : ℝ) := Real.exp_pos _
      nlinarith
    linarith
  · push_neg at hsmall
    obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = -Real.log r := ⟨-Real.log r, rfl⟩
    have hu0 : 0 ≤ u := by
      rw [hu_def]
      linarith [Real.log_nonpos (le_of_lt hr0) hr1]
    have hu_lt : u < 1 / 2 := by
      rw [hu_def]
      have hlog : -1 / 2 < Real.log r := by
        rw [← Real.log_exp (-1 / 2 : ℝ)]
        exact Real.log_lt_log (Real.exp_pos _) hsmall
      linarith
    refine ⟨1 - 2 * u, by linarith, by linarith, ?_⟩
    have hr_eq : r = Real.exp (-u) := by
      rw [hu_def, neg_neg, Real.exp_log hr0]
    have hrpow : r ^ (-(1 - 2 * u)) = Real.exp (u * (1 - 2 * u)) := by
      rw [Real.rpow_def_of_pos hr0]
      congr 1
      have hlog_eq : Real.log r = -u := by linarith [hu_def]
      rw [hlog_eq]
      ring
    rw [hrpow, ← Real.exp_add]
    have hexp_eq : u * (1 - 2 * u) + (1 - (1 - 2 * u)) ^ 2 / 4 = u - u ^ 2 := by ring
    rw [hexp_eq]
    have hmain := exp_two_u_sub_sq_le hu0 (by linarith)
    have hdiv : Real.exp (u - u ^ 2) * Real.exp u = Real.exp (2 * u - u ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    have hru : r * Real.exp u = 1 := by
      rw [hr_eq, ← Real.exp_add]; norm_num
    have heu_pos : 0 < Real.exp u := Real.exp_pos u
    nlinarith

private lemma weighted_holder_finset {α : Type*} (s : Finset α) (u v : α → ℝ)
    (hu : ∀ x ∈ s, 0 ≤ u x) (hv : ∀ x ∈ s, 0 ≤ v x)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ∑ x ∈ s, (u x) ^ lam * (v x) ^ (1 - lam) ≤
      (∑ x ∈ s, u x) ^ lam * (∑ x ∈ s, v x) ^ (1 - lam) := by
  set U := ∑ x ∈ s, u x
  set V := ∑ x ∈ s, v x
  have hU0 : 0 ≤ U := Finset.sum_nonneg hu
  have hV0 : 0 ≤ V := Finset.sum_nonneg hv
  by_cases hUzero : U = 0
  · have hu_zero : ∀ x ∈ s, u x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hu).mp hUzero
    by_cases hlam_zero : lam = 0
    · subst hlam_zero
      simp only [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one]
      exact le_rfl
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam_zero)
      rw [hUzero, Real.zero_rpow (ne_of_gt hlam_pos), zero_mul]
      have : ∑ x ∈ s, (u x) ^ lam * (v x) ^ (1 - lam) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [hu_zero x hx, Real.zero_rpow (ne_of_gt hlam_pos), zero_mul]
      rw [this]
  by_cases hVzero : V = 0
  · have hv_zero : ∀ x ∈ s, v x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hv).mp hVzero
    by_cases hlam_one : lam = 1
    · subst hlam_one
      simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
      exact le_rfl
    · have h1m_pos : 0 < 1 - lam := by linarith [lt_of_le_of_ne hlam1 hlam_one]
      rw [hVzero, Real.zero_rpow (ne_of_gt h1m_pos), mul_zero]
      have : ∑ x ∈ s, (u x) ^ lam * (v x) ^ (1 - lam) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [hv_zero x hx, Real.zero_rpow (ne_of_gt h1m_pos), mul_zero]
      rw [this]
  have hUpos : 0 < U := lt_of_le_of_ne hU0 (Ne.symm hUzero)
  have hVpos : 0 < V := lt_of_le_of_ne hV0 (Ne.symm hVzero)
  have hdenom_pos : 0 < U ^ lam * V ^ (1 - lam) :=
    mul_pos (Real.rpow_pos_of_pos hUpos lam) (Real.rpow_pos_of_pos hVpos (1 - lam))
  suffices h : ∑ x ∈ s, (u x / U) ^ lam * (v x / V) ^ (1 - lam) ≤ 1 by
    have hmul : (∑ x ∈ s, (u x / U) ^ lam * (v x / V) ^ (1 - lam)) * (U ^ lam * V ^ (1 - lam)) ≤
        1 * (U ^ lam * V ^ (1 - lam)) :=
      mul_le_mul_of_nonneg_right h (le_of_lt hdenom_pos)
    rw [one_mul, Finset.sum_mul] at hmul
    have heq : ∀ x ∈ s,
        (u x / U) ^ lam * (v x / V) ^ (1 - lam) * (U ^ lam * V ^ (1 - lam)) =
          (u x) ^ lam * (v x) ^ (1 - lam) := by
      intro x hx
      rw [Real.div_rpow (hu x hx) (le_of_lt hUpos), Real.div_rpow (hv x hx) (le_of_lt hVpos)]
      have h1 : U ^ lam ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hUpos lam)
      have h2 : V ^ (1 - lam) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hVpos (1 - lam))
      field_simp [h1, h2]
    rwa [Finset.sum_congr rfl heq] at hmul
  calc
    ∑ x ∈ s, (u x / U) ^ lam * (v x / V) ^ (1 - lam)
        ≤ ∑ x ∈ s, (lam * (u x / U) + (1 - lam) * (v x / V)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          exact Real.geom_mean_le_arith_mean2_weighted hlam0 (by linarith)
            (div_nonneg (hu x hx) (le_of_lt hUpos))
            (div_nonneg (hv x hx) (le_of_lt hVpos)) (by ring)
    _ = lam * (∑ x ∈ s, u x / U) + (1 - lam) * (∑ x ∈ s, v x / V) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = lam * (U / U) + (1 - lam) * (V / V) := by
          rw [← Finset.sum_div, ← Finset.sum_div]
    _ = 1 := by rw [div_self hUzero, div_self hVzero]; ring

private lemma pointwise_talagrand_sq {t x y a s lam : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ s * x) (ht2 : t ≤ a + s * y)
    (has : a ^ 2 + s ^ 2 = 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    t ^ 2 ≤ lam * x ^ 2 + (1 - lam) * y ^ 2 + (1 - lam) ^ 2 := by
  have hcomb : t ≤ (1 - lam) * a + s * (lam * x + (1 - lam) * y) := by
    have h1 : lam * t ≤ lam * (s * x) := mul_le_mul_of_nonneg_left ht1 hlam0
    have h2 : (1 - lam) * t ≤ (1 - lam) * (a + s * y) :=
      mul_le_mul_of_nonneg_left ht2 (by linarith)
    linarith
  have hsq : t ^ 2 ≤ ((1 - lam) * a + s * (lam * x + (1 - lam) * y)) ^ 2 :=
    pow_le_pow_left₀ ht0 hcomb 2
  set v := lam * x + (1 - lam) * y
  have hcs : ((1 - lam) * a + s * v) ^ 2 ≤ (1 - lam) ^ 2 + v ^ 2 := by
    have hid : ((1 - lam) * a + s * v) ^ 2 + ((1 - lam) * s - a * v) ^ 2 =
        (a ^ 2 + s ^ 2) * ((1 - lam) ^ 2 + v ^ 2) := by ring
    rw [has, one_mul] at hid
    nlinarith [sq_nonneg ((1 - lam) * s - a * v)]
  have hconv : v ^ 2 ≤ lam * x ^ 2 + (1 - lam) * y ^ 2 := by
    have hid : v ^ 2 + lam * (1 - lam) * (x - y) ^ 2 = lam * x ^ 2 + (1 - lam) * y ^ 2 := by
      dsimp only [v]; ring
    have h1mlam : 0 ≤ 1 - lam := by linarith
    have hnn : 0 ≤ lam * (1 - lam) * (x - y) ^ 2 := by positivity
    linarith
  linarith

end CalculusHelpers

section ConvexDistance

/-- Hamming-weighted distance from `σ` to `A` under nonneg weight vector `α`. -/
private noncomputable def weightedDist {n k : ℕ} (A : Finset (Fin n → Fin k))
    (hA : A.Nonempty) (σ : Fin n → Fin k) (α : Fin n → ℝ) : ℝ :=
  A.inf' hA (fun τ => ∑ i : Fin n, if τ i = σ i then 0 else α i)

/-- Talagrand's convex distance `d_T(σ, A)` on `Fin n → Fin k`. -/
private noncomputable def talagrandDist {n k : ℕ} (A : Finset (Fin n → Fin k))
    (hA : A.Nonempty) (σ : Fin n → Fin k) : ℝ :=
  sSup { d : ℝ | ∃ α : Fin n → ℝ,
    (∀ i, 0 ≤ α i) ∧ (∑ i : Fin n, (α i) ^ 2 ≤ 1) ∧ d = weightedDist A hA σ α }

private lemma talagrandDist_set_nonempty {n k : ℕ} (A : Finset (Fin n → Fin k))
    (hA : A.Nonempty) (σ : Fin n → Fin k) :
    { d : ℝ | ∃ α : Fin n → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∑ i : Fin n, (α i) ^ 2 ≤ 1) ∧ d = weightedDist A hA σ α }.Nonempty :=
  ⟨weightedDist A hA σ 0, 0, fun _ => le_rfl, by simp, rfl⟩

private lemma talagrandDist_set_bddAbove {n k : ℕ} (A : Finset (Fin n → Fin k))
    (hA : A.Nonempty) (σ : Fin n → Fin k) :
    BddAbove { d : ℝ | ∃ α : Fin n → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∑ i : Fin n, (α i) ^ 2 ≤ 1) ∧ d = weightedDist A hA σ α } := by
  refine ⟨(n : ℝ), ?_⟩
  rintro d ⟨α, hα0, hα2, rfl⟩
  obtain ⟨τ, hτ⟩ := id hA
  have hle : weightedDist A hA σ α ≤ ∑ i : Fin n, if τ i = σ i then 0 else α i :=
    Finset.inf'_le _ hτ
  have hsum : ∑ i : Fin n, (if τ i = σ i then (0 : ℝ) else α i) ≤ (n : ℝ) := by
    calc
      ∑ i : Fin n, (if τ i = σ i then (0 : ℝ) else α i)
          ≤ ∑ _i : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs
            · norm_num
            · have hi2 : (α i) ^ 2 ≤ 1 := by
                have hle1 := Finset.single_le_sum (f := fun j : Fin n => (α j) ^ 2)
                  (fun j _ => sq_nonneg (α j)) (Finset.mem_univ i)
                dsimp only at hle1
                linarith
              nlinarith [hα0 i]
      _ = (n : ℝ) := by simp
  exact le_trans hle hsum

private lemma weightedDist_nonneg {n k : ℕ} (A : Finset (Fin n → Fin k))
    (hA : A.Nonempty) (σ : Fin n → Fin k) (α : Fin n → ℝ) (hα0 : ∀ i, 0 ≤ α i) :
    0 ≤ weightedDist A hA σ α := by
  unfold weightedDist
  rw [Finset.le_inf'_iff]
  intro τ _
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact le_rfl
  · exact hα0 i

private lemma talagrandDist_nonneg {n k : ℕ} (A : Finset (Fin n → Fin k))
    (hA : A.Nonempty) (σ : Fin n → Fin k) :
    0 ≤ talagrandDist A hA σ := by
  have h0 : 0 ≤ weightedDist A hA σ 0 := weightedDist_nonneg A hA σ 0 (fun _ => le_rfl)
  exact le_trans h0 (le_csSup (talagrandDist_set_bddAbove A hA σ) ⟨0, fun _ => le_rfl, by simp, rfl⟩)

private lemma talagrandDist_ge_of_alpha {n k : ℕ} (A : Finset (Fin n → Fin k))
    (hA : A.Nonempty) (σ : Fin n → Fin k) (α : Fin n → ℝ)
    (hα0 : ∀ i, 0 ≤ α i) (hα2 : ∑ i : Fin n, (α i) ^ 2 ≤ 1) :
    weightedDist A hA σ α ≤ talagrandDist A hA σ :=
  le_csSup (talagrandDist_set_bddAbove A hA σ) ⟨α, hα0, hα2, rfl⟩

private lemma weightedDist_le_mul_talagrandDist {n k : ℕ} (A : Finset (Fin n → Fin k))
    (hA : A.Nonempty) (σ : Fin n → Fin k) (β : Fin n → ℝ) (hβ0 : ∀ i, 0 ≤ β i)
    {s : ℝ} (hs0 : 0 ≤ s) (hβ2 : ∑ i : Fin n, (β i) ^ 2 ≤ s ^ 2) :
    weightedDist A hA σ β ≤ s * talagrandDist A hA σ := by
  by_cases hs : s = 0
  · subst hs
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul] at hβ2 ⊢
    have hβz : ∀ i : Fin n, β i = 0 := by
      intro i
      have hsq : (β i) ^ 2 = 0 := by
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (β j))).mp
          (le_antisymm hβ2 (Finset.sum_nonneg (fun j _ => sq_nonneg (β j)))) i (Finset.mem_univ i)
        exact h1
      exact sq_eq_zero_iff.mp hsq
    obtain ⟨τ, hτ⟩ := id hA
    calc
      weightedDist A hA σ β ≤ ∑ i : Fin n, if τ i = σ i then 0 else β i := Finset.inf'_le _ hτ
      _ = 0 := by simp [hβz]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    let α : Fin n → ℝ := fun i => β i / s
    have hα0 : ∀ i, 0 ≤ α i := fun i => div_nonneg (hβ0 i) (le_of_lt hs_pos)
    have hα2 : ∑ i : Fin n, (α i) ^ 2 ≤ 1 := by
      have h1 : ∑ i : Fin n, (α i) ^ 2 = (∑ i : Fin n, (β i) ^ 2) / s ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [α]; rw [div_pow]
      rw [h1, div_le_one (pow_pos hs_pos 2)]
      exact hβ2
    have hle := talagrandDist_ge_of_alpha A hA σ α hα0 hα2
    have hscale : weightedDist A hA σ β = s * weightedDist A hA σ α := by
      unfold weightedDist
      obtain ⟨τ1, hτ1, hmin1⟩ := Finset.exists_mem_eq_inf' hA
        (fun τ => ∑ i : Fin n, if τ i = σ i then (0 : ℝ) else β i)
      obtain ⟨τ2, hτ2, hmin2⟩ := Finset.exists_mem_eq_inf' hA
        (fun τ => ∑ i : Fin n, if τ i = σ i then (0 : ℝ) else α i)
      have hpt : ∀ τ : Fin n → Fin k, (∑ i : Fin n, if τ i = σ i then (0 : ℝ) else β i) =
          s * (∑ i : Fin n, if τ i = σ i then (0 : ℝ) else α i) := by
        intro τ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · ring
        · dsimp only [α]; field_simp [hs]
      apply le_antisymm
      · rw [hmin2]
        calc
          A.inf' hA (fun τ => ∑ i : Fin n, if τ i = σ i then 0 else β i)
              ≤ ∑ i : Fin n, if τ2 i = σ i then 0 else β i := Finset.inf'_le _ hτ2
          _ = s * ∑ i : Fin n, if τ2 i = σ i then 0 else α i := hpt τ2
      · rw [hmin1, hpt τ1]
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hτ1) (le_of_lt hs_pos)
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hle (le_of_lt hs_pos)

/-- Inductive step of Talagrand's convex distance inequality on `Fin n → Fin k`. -/
private lemma talagrand_convex_dist_ineq (n k : ℕ) (hk : 1 ≤ k)
    (A : Finset (Fin n → Fin k)) (hA : A.Nonempty) :
    (∑ σ : Fin n → Fin k, Real.exp (talagrandDist A hA σ ^ 2 / 4)) /
        (Fintype.card (Fin n → Fin k) : ℝ) ≤
      (Fintype.card (Fin n → Fin k) : ℝ) / (A.card : ℝ) := by
  induction n with
  | zero =>
    have hcard_univ : Fintype.card (Fin 0 → Fin k) = 1 := by simp
    have hcard_A : A.card = 1 := by
      have h1 : 1 ≤ A.card := Finset.card_pos.mpr hA
      have h2 : A.card ≤ Fintype.card (Fin 0 → Fin k) := Finset.card_le_univ A
      omega
    have hdist0 : ∀ σ : Fin 0 → Fin k, talagrandDist A hA σ = 0 := by
      intro σ
      apply le_antisymm
      · refine csSup_le (talagrandDist_set_nonempty A hA σ) ?_
        rintro d ⟨α, _, _, rfl⟩
        obtain ⟨τ, hτ⟩ := id hA
        calc
          weightedDist A hA σ α ≤ ∑ i : Fin 0, if τ i = σ i then 0 else α i := Finset.inf'_le _ hτ
          _ = 0 := by simp
      · exact talagrandDist_nonneg A hA σ
    simp only [hdist0, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_univ, hcard_A,
      Nat.cast_one, div_one, le_refl]
  | succ n ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hcard_fn : (0 : ℝ) < (Fintype.card (Fin n → Fin k) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      positivity
    have hcard_succ : (Fintype.card (Fin (n + 1) → Fin k) : ℝ) =
        (k : ℝ) * (Fintype.card (Fin n → Fin k) : ℝ) := by
      simp only [Fintype.card_fun, Fintype.card_fin, pow_succ', Nat.cast_mul]
    -- Slice A by the 0-th coordinate c : Fin k, and form the projection A_all
    let Ac : Fin k → Finset (Fin n → Fin k) :=
      fun c => Finset.univ.filter (fun σ' => Fin.cons c σ' ∈ A)
    let Aall : Finset (Fin n → Fin k) :=
      Finset.univ.filter (fun σ' => ∃ c : Fin k, Fin.cons c σ' ∈ A)
    have hAall_ne : Aall.Nonempty := by
      obtain ⟨τ, hτ⟩ := hA
      refine ⟨Fin.tail τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ 0, ?_⟩⟩
      simpa [Fin.cons_self_tail] using hτ
    have hAall_pos : (0 : ℝ) < (Aall.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hAall_ne
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hA
    have hAc_sub_Aall : ∀ c : Fin k, Ac c ⊆ Aall := by
      intro c σ' hσ'
      simp only [Ac, Aall, Finset.mem_filter, Finset.mem_univ, true_and] at hσ' ⊢
      exact ⟨c, hσ'⟩
    have hA_sum_Ac : (A.card : ℝ) = ∑ c : Fin k, ((Ac c).card : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      have hbij : A.card = (Finset.univ.sigma Ac).card := by
        refine Finset.card_bij (fun τ _ => ⟨τ 0, Fin.tail τ⟩) ?_ ?_ ?_
        · intro τ hτ
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Ac, Finset.mem_filter]
          simpa [Fin.cons_self_tail] using hτ
        · intro τ₁ _ τ₂ _ heq
          have h0 : τ₁ 0 = τ₂ 0 := congrArg Sigma.fst heq
          have ht : Fin.tail τ₁ = Fin.tail τ₂ := by
            have := congrArg Sigma.snd heq
            simpa using this
          rw [← Fin.cons_self_tail τ₁, ← Fin.cons_self_tail τ₂, h0, ht]
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Ac, Finset.mem_filter] at hp
          exact ⟨Fin.cons p.1 p.2, hp, by ext <;> simp⟩
      rw [hbij, Finset.card_sigma]
    -- Reindex the sum over Fin (n + 1) → Fin k as ∑ c : Fin k, ∑ σ' : Fin n → Fin k
    have hsum_split : ∑ σ : Fin (n + 1) → Fin k, Real.exp (talagrandDist A hA σ ^ 2 / 4) =
        ∑ c : Fin k, ∑ σ' : Fin n → Fin k,
          Real.exp (talagrandDist A hA (Fin.cons c σ') ^ 2 / 4) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun σ _ => (σ 0, Fin.tail σ)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro σ₁ _ σ₂ _ heq
        have h0 : σ₁ 0 = σ₂ 0 := congrArg Prod.fst heq
        have ht : Fin.tail σ₁ = Fin.tail σ₂ := congrArg Prod.snd heq
        rw [← Fin.cons_self_tail σ₁, ← Fin.cons_self_tail σ₂, h0, ht]
      · intro p _
        exact ⟨Fin.cons p.1 p.2, Finset.mem_univ _, by ext <;> simp⟩
      · intro σ _
        simp [Fin.cons_self_tail]
    -- For each c : Fin k, bound the inner average by (2 - r_c) * (N_n / |Aall|)
    have hslice : ∀ c : Fin k,
        (∑ σ' : Fin n → Fin k, Real.exp (talagrandDist A hA (Fin.cons c σ') ^ 2 / 4)) /
            (Fintype.card (Fin n → Fin k) : ℝ) ≤
          (2 - ((Ac c).card : ℝ) / (Aall.card : ℝ)) *
            ((Fintype.card (Fin n → Fin k) : ℝ) / (Aall.card : ℝ)) := by
      intro c
      -- Helper: for any σ' and any unit weight α, weightedDist ≤ α 0 + s * d_T(σ', Aall)
      have hbound_all : ∀ (σ' : Fin n → Fin k) (α : Fin (n + 1) → ℝ),
          (∀ i, 0 ≤ α i) → (∑ i : Fin (n + 1), (α i) ^ 2 ≤ 1) →
          weightedDist A hA (Fin.cons c σ') α ≤
            α 0 + Real.sqrt (1 - (α 0) ^ 2) * talagrandDist Aall hAall_ne σ' := by
        intro σ' α hα0 hα2
        have hsplit : (α 0) ^ 2 + ∑ j : Fin n, (Fin.tail α j) ^ 2 ≤ 1 := by
          rwa [Fin.sum_univ_succ] at hα2
        have h1m : 0 ≤ 1 - (α 0) ^ 2 := by
          have : 0 ≤ ∑ j : Fin n, (Fin.tail α j) ^ 2 :=
            Finset.sum_nonneg fun j _ => sq_nonneg _
          linarith
        have htail2 : ∑ j : Fin n, (Fin.tail α j) ^ 2 ≤ (Real.sqrt (1 - (α 0) ^ 2)) ^ 2 := by
          rw [Real.sq_sqrt h1m]; linarith
        have hstep1 : weightedDist A hA (Fin.cons c σ') α ≤
            α 0 + weightedDist Aall hAall_ne σ' (Fin.tail α) := by
          obtain ⟨τ', hτ'mem, hτ'eq⟩ := Finset.exists_mem_eq_inf' hAall_ne
            (fun τ' => ∑ j : Fin n, if τ' j = σ' j then (0 : ℝ) else Fin.tail α j)
          rw [show weightedDist Aall hAall_ne σ' (Fin.tail α) =
              ∑ j : Fin n, if τ' j = σ' j then (0 : ℝ) else Fin.tail α j from hτ'eq]
          have hτ'ex := (Finset.mem_filter.mp hτ'mem).2
          obtain ⟨c', hc'⟩ := hτ'ex
          let τ₀ : Fin (n + 1) → Fin k := Fin.cons c' τ'
          let σ₀ : Fin (n + 1) → Fin k := Fin.cons c σ'
          calc
            weightedDist A hA σ₀ α
                ≤ ∑ i : Fin (n + 1), if τ₀ i = σ₀ i then 0 else α i :=
                  Finset.inf'_le (f := fun τ : Fin (n + 1) → Fin k =>
                    ∑ i : Fin (n + 1), if τ i = σ₀ i then 0 else α i) hc'
            _ = (if c' = c then 0 else α 0) +
                  ∑ j : Fin n, if τ' j = σ' j then 0 else Fin.tail α j := by
                  rw [Fin.sum_univ_succ]; simp [τ₀, σ₀, Fin.tail]
            _ ≤ α 0 + ∑ j : Fin n, if τ' j = σ' j then 0 else Fin.tail α j := by
                  have : (if c' = c then (0 : ℝ) else α 0) ≤ α 0 := by
                    split_ifs
                    · exact hα0 0
                    · exact le_rfl
                  linarith
        have hstep2 := weightedDist_le_mul_talagrandDist Aall hAall_ne σ' (Fin.tail α)
          (fun j => hα0 j.succ) (Real.sqrt_nonneg _) htail2
        linarith
      by_cases hAc_empty : Ac c = ∅
      · -- Empty slice: r_c = 0, use d_T(cons c σ', A)^2 ≤ 1 + d_T(σ', Aall)^2
        rw [hAc_empty, Finset.card_empty, Nat.cast_zero, zero_div, sub_zero]
        have hpt : ∀ σ' : Fin n → Fin k,
            talagrandDist A hA (Fin.cons c σ') ^ 2 ≤ 1 + talagrandDist Aall hAall_ne σ' ^ 2 := by
          intro σ'
          have hle_sqrt : talagrandDist A hA (Fin.cons c σ') ≤
              Real.sqrt (1 + talagrandDist Aall hAall_ne σ' ^ 2) := by
            refine csSup_le (talagrandDist_set_nonempty A hA (Fin.cons c σ')) ?_
            rintro d ⟨α, hα0, hα2, rfl⟩
            have h1 := hbound_all σ' α hα0 hα2
            have ha2_le : (α 0) ^ 2 ≤ 1 := by
              have hsp : (α 0) ^ 2 + ∑ j : Fin n, (Fin.tail α j) ^ 2 ≤ 1 := by
                rwa [Fin.sum_univ_succ] at hα2
              have : 0 ≤ ∑ j : Fin n, (Fin.tail α j) ^ 2 :=
                Finset.sum_nonneg fun j _ => sq_nonneg _
              linarith
            have hsq_le : (α 0 + Real.sqrt (1 - (α 0) ^ 2) * talagrandDist Aall hAall_ne σ') ^ 2 ≤
                1 + talagrandDist Aall hAall_ne σ' ^ 2 := by
              set y := talagrandDist Aall hAall_ne σ'
              set s := Real.sqrt (1 - (α 0) ^ 2)
              have hs2 : (α 0) ^ 2 + s ^ 2 = 1 := by
                dsimp only [s]; rw [Real.sq_sqrt (by linarith)]; ring
              have hid : (α 0 + s * y) ^ 2 + (s - α 0 * y) ^ 2 =
                  ((α 0) ^ 2 + s ^ 2) * (1 + y ^ 2) := by ring
              rw [hs2, one_mul] at hid
              nlinarith [sq_nonneg (s - α 0 * y)]
            exact le_trans h1 (Real.le_sqrt_of_sq_le hsq_le)
          have hnn : 0 ≤ talagrandDist A hA (Fin.cons c σ') := talagrandDist_nonneg A hA _
          calc
            talagrandDist A hA (Fin.cons c σ') ^ 2
                ≤ Real.sqrt (1 + talagrandDist Aall hAall_ne σ' ^ 2) ^ 2 :=
                  pow_le_pow_left₀ hnn hle_sqrt 2
            _ = 1 + talagrandDist Aall hAall_ne σ' ^ 2 :=
                  Real.sq_sqrt (by positivity)
        calc
          (∑ σ' : Fin n → Fin k, Real.exp (talagrandDist A hA (Fin.cons c σ') ^ 2 / 4)) /
              (Fintype.card (Fin n → Fin k) : ℝ)
              ≤ (∑ σ' : Fin n → Fin k,
                  Real.exp (1 / 4 : ℝ) * Real.exp (talagrandDist Aall hAall_ne σ' ^ 2 / 4)) /
                (Fintype.card (Fin n → Fin k) : ℝ) := by
                  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ' _ => ?_)
                    (le_of_lt hcard_fn)
                  rw [← Real.exp_add]
                  exact Real.exp_le_exp.mpr (by linarith [hpt σ'])
          _ = Real.exp (1 / 4 : ℝ) *
                ((∑ σ' : Fin n → Fin k, Real.exp (talagrandDist Aall hAall_ne σ' ^ 2 / 4)) /
                  (Fintype.card (Fin n → Fin k) : ℝ)) := by
                  rw [← Finset.mul_sum, mul_div_assoc]
          _ ≤ 2 * ((Fintype.card (Fin n → Fin k) : ℝ) / (Aall.card : ℝ)) := by
                  exact mul_le_mul exp_quarter_le_two (ih Aall hAall_ne)
                    (div_nonneg (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
                      (le_of_lt hcard_fn)) (by norm_num)
      · -- Nonempty slice: apply exists_lambda_talagrand + weighted_holder_finset
        have hAc_ne : (Ac c).Nonempty := Finset.nonempty_iff_ne_empty.mpr hAc_empty
        have hAc_pos : (0 : ℝ) < ((Ac c).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hAc_ne
        set r_c : ℝ := ((Ac c).card : ℝ) / (Aall.card : ℝ)
        have hr0 : 0 < r_c := div_pos hAc_pos hAall_pos
        have hr1 : r_c ≤ 1 := by
          rw [div_le_one hAall_pos]
          exact_mod_cast Finset.card_le_card (hAc_sub_Aall c)
        obtain ⟨lam, hlam0, hlam1, hlam_ineq⟩ := exists_lambda_talagrand hr0 hr1
        have hpt : ∀ σ' : Fin n → Fin k,
            talagrandDist A hA (Fin.cons c σ') ^ 2 ≤
              lam * talagrandDist (Ac c) hAc_ne σ' ^ 2 +
              (1 - lam) * talagrandDist Aall hAall_ne σ' ^ 2 + (1 - lam) ^ 2 := by
          intro σ'
          set rhs := lam * talagrandDist (Ac c) hAc_ne σ' ^ 2 +
            (1 - lam) * talagrandDist Aall hAall_ne σ' ^ 2 + (1 - lam) ^ 2
          have h1mlam : 0 ≤ 1 - lam := by linarith
          have hrhs_nn : 0 ≤ rhs := by positivity
          have hle_sqrt : talagrandDist A hA (Fin.cons c σ') ≤ Real.sqrt rhs := by
            refine csSup_le (talagrandDist_set_nonempty A hA (Fin.cons c σ')) ?_
            rintro d ⟨α, hα0, hα2, rfl⟩
            have h1 := hbound_all σ' α hα0 hα2
            have hsp : (α 0) ^ 2 + ∑ j : Fin n, (Fin.tail α j) ^ 2 ≤ 1 := by
              rwa [Fin.sum_univ_succ] at hα2
            have h1m : 0 ≤ 1 - (α 0) ^ 2 := by
              have : 0 ≤ ∑ j : Fin n, (Fin.tail α j) ^ 2 :=
                Finset.sum_nonneg fun j _ => sq_nonneg _
              linarith
            have htail2 : ∑ j : Fin n, (Fin.tail α j) ^ 2 ≤ (Real.sqrt (1 - (α 0) ^ 2)) ^ 2 := by
              rw [Real.sq_sqrt h1m]; linarith
            have h2 : weightedDist A hA (Fin.cons c σ') α ≤
                Real.sqrt (1 - (α 0) ^ 2) * talagrandDist (Ac c) hAc_ne σ' := by
              have hstep1 : weightedDist A hA (Fin.cons c σ') α ≤
                  weightedDist (Ac c) hAc_ne σ' (Fin.tail α) := by
                obtain ⟨τ', hτ'mem, hτ'eq⟩ := Finset.exists_mem_eq_inf' hAc_ne
                  (fun τ' => ∑ j : Fin n, if τ' j = σ' j then (0 : ℝ) else Fin.tail α j)
                rw [show weightedDist (Ac c) hAc_ne σ' (Fin.tail α) =
                    ∑ j : Fin n, if τ' j = σ' j then (0 : ℝ) else Fin.tail α j from hτ'eq]
                have hτ'A : Fin.cons c τ' ∈ A := (Finset.mem_filter.mp hτ'mem).2
                let τ₀ : Fin (n + 1) → Fin k := Fin.cons c τ'
                let σ₀ : Fin (n + 1) → Fin k := Fin.cons c σ'
                calc
                  weightedDist A hA σ₀ α
                      ≤ ∑ i : Fin (n + 1), if τ₀ i = σ₀ i then 0 else α i :=
                        Finset.inf'_le (f := fun τ : Fin (n + 1) → Fin k =>
                          ∑ i : Fin (n + 1), if τ i = σ₀ i then 0 else α i) hτ'A
                  _ = ∑ j : Fin n, if τ' j = σ' j then 0 else Fin.tail α j := by
                        rw [Fin.sum_univ_succ]; simp [τ₀, σ₀, Fin.tail]
              exact le_trans hstep1 (weightedDist_le_mul_talagrandDist (Ac c) hAc_ne σ'
                (Fin.tail α) (fun j => hα0 j.succ) (Real.sqrt_nonneg _) htail2)
            have hsq := pointwise_talagrand_sq
              (weightedDist_nonneg A hA (Fin.cons c σ') α hα0) h2 h1
              (by rw [Real.sq_sqrt h1m]; ring) hlam0 hlam1
            exact Real.le_sqrt_of_sq_le hsq
          calc
            talagrandDist A hA (Fin.cons c σ') ^ 2 ≤ (Real.sqrt rhs) ^ 2 :=
              pow_le_pow_left₀ (talagrandDist_nonneg A hA _) hle_sqrt 2
            _ = rhs := Real.sq_sqrt hrhs_nn
        -- Apply weighted Hölder to average over σ'
        set u : (Fin n → Fin k) → ℝ :=
          fun σ' => Real.exp (talagrandDist (Ac c) hAc_ne σ' ^ 2 / 4)
        set v : (Fin n → Fin k) → ℝ :=
          fun σ' => Real.exp (talagrandDist Aall hAall_ne σ' ^ 2 / 4)
        have hpt_exp : ∀ σ' : Fin n → Fin k,
            Real.exp (talagrandDist A hA (Fin.cons c σ') ^ 2 / 4) ≤
              Real.exp ((1 - lam) ^ 2 / 4) * ((u σ') ^ lam * (v σ') ^ (1 - lam)) := by
          intro σ'
          dsimp only [u, v]
          rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [hpt σ'])
        have hholder := weighted_holder_finset Finset.univ u v
          (fun σ' _ => le_of_lt (Real.exp_pos _))
          (fun σ' _ => le_of_lt (Real.exp_pos _)) hlam0 hlam1
        have hN_split : (Fintype.card (Fin n → Fin k) : ℝ) =
            (Fintype.card (Fin n → Fin k) : ℝ) ^ lam *
            (Fintype.card (Fin n → Fin k) : ℝ) ^ (1 - lam) := by
          rw [← Real.rpow_add hcard_fn]; norm_num
        have havg_holder :
            (∑ σ' : Fin n → Fin k, (u σ') ^ lam * (v σ') ^ (1 - lam)) /
                (Fintype.card (Fin n → Fin k) : ℝ) ≤
              ((∑ σ' : Fin n → Fin k, u σ') / (Fintype.card (Fin n → Fin k) : ℝ)) ^ lam *
              ((∑ σ' : Fin n → Fin k, v σ') / (Fintype.card (Fin n → Fin k) : ℝ)) ^ (1 - lam) := by
          rw [Real.div_rpow (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
                (le_of_lt hcard_fn),
              Real.div_rpow (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
                (le_of_lt hcard_fn),
              div_mul_div_comm, ← hN_split]
          exact div_le_div_of_nonneg_right hholder (le_of_lt hcard_fn)
        have hih_c := ih (Ac c) hAc_ne
        have hih_all := ih Aall hAall_ne
        have hrhs_pow :
            ((Fintype.card (Fin n → Fin k) : ℝ) / ((Ac c).card : ℝ)) ^ lam *
            ((Fintype.card (Fin n → Fin k) : ℝ) / (Aall.card : ℝ)) ^ (1 - lam) =
              r_c ^ (-lam) * ((Fintype.card (Fin n → Fin k) : ℝ) / (Aall.card : ℝ)) := by
          have h1 : (Fintype.card (Fin n → Fin k) : ℝ) / ((Ac c).card : ℝ) =
              r_c⁻¹ * ((Fintype.card (Fin n → Fin k) : ℝ) / (Aall.card : ℝ)) := by
            dsimp only [r_c]; field_simp [ne_of_gt hAc_pos, ne_of_gt hAall_pos]; ring
          rw [h1, Real.mul_rpow (inv_nonneg.mpr (le_of_lt hr0))
            (div_nonneg (le_of_lt hcard_fn) (le_of_lt hAall_pos)),
            mul_assoc, ← Real.rpow_add (div_pos hcard_fn hAall_pos),
            add_sub_cancel, Real.rpow_one, Real.inv_rpow (le_of_lt hr0), Real.rpow_neg (le_of_lt hr0)]
        calc
          (∑ σ' : Fin n → Fin k, Real.exp (talagrandDist A hA (Fin.cons c σ') ^ 2 / 4)) /
              (Fintype.card (Fin n → Fin k) : ℝ)
              ≤ Real.exp ((1 - lam) ^ 2 / 4) *
                  ((∑ σ' : Fin n → Fin k, (u σ') ^ lam * (v σ') ^ (1 - lam)) /
                    (Fintype.card (Fin n → Fin k) : ℝ)) := by
                  rw [← mul_div_assoc, Finset.mul_sum]
                  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ' _ => hpt_exp σ')
                    (le_of_lt hcard_fn)
          _ ≤ Real.exp ((1 - lam) ^ 2 / 4) *
                (((∑ σ' : Fin n → Fin k, u σ') / (Fintype.card (Fin n → Fin k) : ℝ)) ^ lam *
                 ((∑ σ' : Fin n → Fin k, v σ') / (Fintype.card (Fin n → Fin k) : ℝ)) ^ (1 - lam)) :=
                  mul_le_mul_of_nonneg_left havg_holder (le_of_lt (Real.exp_pos _))
          _ ≤ Real.exp ((1 - lam) ^ 2 / 4) *
                (((Fintype.card (Fin n → Fin k) : ℝ) / ((Ac c).card : ℝ)) ^ lam *
                 ((Fintype.card (Fin n → Fin k) : ℝ) / (Aall.card : ℝ)) ^ (1 - lam)) := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul
                    (Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
                      (le_of_lt hcard_fn)) hih_c hlam0)
                    (Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
                      (le_of_lt hcard_fn)) hih_all (by linarith))
                    (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
                      (le_of_lt hcard_fn)) _)
                    (Real.rpow_nonneg (div_nonneg (le_of_lt hcard_fn) (le_of_lt hAc_pos)) _))
                    (le_of_lt (Real.exp_pos _))
          _ = (r_c ^ (-lam) * Real.exp ((1 - lam) ^ 2 / 4)) *
                ((Fintype.card (Fin n → Fin k) : ℝ) / (Aall.card : ℝ)) := by
                  rw [hrhs_pow]; ring
          _ ≤ (2 - r_c) * ((Fintype.card (Fin n → Fin k) : ℝ) / (Aall.card : ℝ)) :=
                  mul_le_mul_of_nonneg_right hlam_ineq
                    (div_nonneg (le_of_lt hcard_fn) (le_of_lt hAall_pos))
    -- Average hslice over c : Fin k and use x (2 - x) ≤ 1 for x = |A| / (k |Aall|)
    have havg :
        (∑ σ : Fin (n + 1) → Fin k, Real.exp (talagrandDist A hA σ ^ 2 / 4)) /
            (Fintype.card (Fin (n + 1) → Fin k) : ℝ) ≤
          (2 - (A.card : ℝ) / ((k : ℝ) * (Aall.card : ℝ))) *
            ((Fintype.card (Fin n → Fin k) : ℝ) / (Aall.card : ℝ)) := by
      rw [hsum_split, hcard_succ, ← div_div, Finset.sum_div]
      calc
        (∑ c : Fin k, (∑ σ' : Fin n → Fin k,
            Real.exp (talagrandDist A hA (Fin.cons c σ') ^ 2 / 4)) / (k : ℝ)) /
            (Fintype.card (Fin n → Fin k) : ℝ)
            = (∑ c : Fin k, (∑ σ' : Fin n → Fin k,
                Real.exp (talagrandDist A hA (Fin.cons c σ') ^ 2 / 4)) /
                  (Fintype.card (Fin n → Fin k) : ℝ)) / (k : ℝ) := by
              rw [Finset.sum_div, Finset.sum_div]
              refine Finset.sum_congr rfl fun c _ => by ring
        _ ≤ (∑ c : Fin k, (2 - ((Ac c).card : ℝ) / (Aall.card : ℝ)) *
                ((Fintype.card (Fin n → Fin k) : ℝ) / (Aall.card : ℝ))) / (k : ℝ) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => hslice c) (le_of_lt hk_pos)
        _ = (2 - (A.card : ℝ) / ((k : ℝ) * (Aall.card : ℝ))) *
              ((Fintype.card (Fin n → Fin k) : ℝ) / (Aall.card : ℝ)) := by
              rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← hA_sum_Ac]
              field_simp [ne_of_gt hk_pos, ne_of_gt hAall_pos]; ring
    set x : ℝ := (A.card : ℝ) / ((k : ℝ) * (Aall.card : ℝ))
    have hx_pos : 0 < x := div_pos hA_pos (mul_pos hk_pos hAall_pos)
    have hfinal : (2 - x) * ((Fintype.card (Fin n → Fin k) : ℝ) / (Aall.card : ℝ)) ≤
        (Fintype.card (Fin (n + 1) → Fin k) : ℝ) / (A.card : ℝ) := by
      calc
        (2 - x) * ((Fintype.card (Fin n → Fin k) : ℝ) / (Aall.card : ℝ))
            ≤ x⁻¹ * ((Fintype.card (Fin n → Fin k) : ℝ) / (Aall.card : ℝ)) :=
              mul_le_mul_of_nonneg_right (by
                have h1 : (2 - x) * x ≤ 1 := by nlinarith [sq_nonneg (1 - x)]
                rw [inv_eq_one_div]
                exact (le_div_iff₀ hx_pos).mpr h1)
                (div_nonneg (le_of_lt hcard_fn) (le_of_lt hAall_pos))
        _ = (Fintype.card (Fin (n + 1) → Fin k) : ℝ) / (A.card : ℝ) := by
              rw [hcard_succ]
              dsimp only [x]
              field_simp [ne_of_gt hk_pos, ne_of_gt hAall_pos, ne_of_gt hA_pos]; ring
    exact le_trans havg hfinal

end ConvexDistance

section CertifiableLipschitz

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma prob_eq_card_div {k : ℕ} (P : (V → Fin k) → Prop) [DecidablePred P] :
    prob P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card (V → Fin k) : ℝ) := by
  unfold prob
  exact congrArg (fun S : Finset (V → Fin k) => (S.card : ℝ) / (Fintype.card (V → Fin k) : ℝ))
    (Finset.filter_congr_decidable Finset.univ P _)

private lemma prob_congr {k : ℕ} {P Q : (V → Fin k) → Prop} (h : ∀ σ, P σ ↔ Q σ) :
    prob P = prob Q := by
  have : P = Q := funext fun σ => propext (h σ)
  rw [this]

private lemma prob_nonneg {k : ℕ} (P : (V → Fin k) → Prop) : 0 ≤ prob P := by
  unfold prob
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma mean_nonneg {k : ℕ} (g : (V → Fin k) → ℕ) : 0 ≤ mean g := by
  unfold mean
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

omit [Fintype V] in
private lemma lip_multi_update {k : ℕ} {f : (V → Fin k) → ℕ}
    (hlip : IsOneLipschitz f) (D : Finset V) :
    ∀ (τ τ' : V → Fin k), (∀ x, x ∉ D → τ' x = τ x) → f τ' ≤ f τ + D.card := by
  induction D using Finset.induction_on with
  | empty =>
    intro τ τ' hagree
    have heq : τ' = τ := funext fun x => hagree x (Finset.not_mem_empty x)
    rw [heq]; simp
  | @insert a s ha ih =>
    intro τ τ' hagree
    let τ₁ : V → Fin k := Function.update τ' a (τ a)
    have hstep1 : f τ' ≤ f τ₁ + 1 := hlip τ' a (τ a)
    have hagree1 : ∀ x, x ∉ s → τ₁ x = τ x := by
      intro x hxs
      dsimp only [τ₁]
      by_cases hxa : x = a
      · subst hxa; simp
      · rw [Function.update_of_ne hxa]
        exact hagree x (by simp [hxa, hxs])
    have hstep2 : f τ₁ ≤ f τ + s.card := ih τ τ₁ hagree1
    rw [Finset.card_insert_of_not_mem ha]
    omega

/-- Two-set Talagrand inequality for 1-Lipschitz, `r`-certifiable functions on `V → Fin k`. -/
private lemma talagrand_two_sets {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (f : (V → Fin k) → ℕ) (hlip : IsOneLipschitz f) (hcert : IsRCertifiable r f)
    {b m : ℕ} (hbm : b < m) :
    prob (fun σ => f σ ≤ b) * prob (fun σ => m ≤ f σ) ≤
      Real.exp (- ((m - b : ℕ) : ℝ) ^ 2 / (4 * (r : ℝ) * (m : ℝ))) := by
  classical
  let A_V : Finset (V → Fin k) := Finset.univ.filter (fun σ => f σ ≤ b)
  let B_V : Finset (V → Fin k) := Finset.univ.filter (fun σ => m ≤ f σ)
  by_cases hA_empty : A_V = ∅
  · have hp0 : prob (fun σ => f σ ≤ b) = 0 := by
      rw [prob_eq_card_div]
      change (A_V.card : ℝ) / (Fintype.card (V → Fin k) : ℝ) = 0
      rw [hA_empty]; simp
    rw [hp0, zero_mul]
    exact le_of_lt (Real.exp_pos _)
  have hA_ne : A_V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA_empty
  -- Transport to Fin n → Fin k via Fintype.equivFin V
  let n := Fintype.card V
  let eV : V ≃ Fin n := Fintype.equivFin V
  let φ : (Fin n → Fin k) ≃ (V → Fin k) := Equiv.arrowCongr eV.symm (Equiv.refl (Fin k))
  let A : Finset (Fin n → Fin k) := Finset.univ.filter (fun σ => f (φ σ) ≤ b)
  let B : Finset (Fin n → Fin k) := Finset.univ.filter (fun σ => m ≤ f (φ σ))
  have hA_card : A.card = A_V.card := by
    refine Finset.card_bij (fun σ _ => φ σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [A, A_V, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact hσ
    · intro σ₁ _ σ₂ _ heq; exact φ.injective heq
    · intro τ hτ
      simp only [A, A_V, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      exact ⟨φ.symm τ, by simpa using hτ, by simp⟩
  have hB_card : B.card = B_V.card := by
    refine Finset.card_bij (fun σ _ => φ σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [B, B_V, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact hσ
    · intro σ₁ _ σ₂ _ heq; exact φ.injective heq
    · intro τ hτ
      simp only [B, B_V, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      exact ⟨φ.symm τ, by simpa using hτ, by simp⟩
  have hA_fin_ne : A.Nonempty := Finset.card_pos.mp (by rw [hA_card]; exact Finset.card_pos.mpr hA_ne)
  have hcard_eq : Fintype.card (Fin n → Fin k) = Fintype.card (V → Fin k) := Fintype.card_congr φ
  have hN_pos : (0 : ℝ) < (Fintype.card (Fin n → Fin k) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    positivity
  -- Show d_T(σ, A) ≥ (m - b) / √(r * m) for every σ ∈ B
  have hdist_B : ∀ σ ∈ B,
      ((m - b : ℕ) : ℝ) / Real.sqrt ((r : ℝ) * (m : ℝ)) ≤ talagrandDist A hA_fin_ne σ := by
    intro σ hσB
    have hfσ : m ≤ f (φ σ) := (Finset.mem_filter.mp hσB).2
    obtain ⟨S, hScard, hScert⟩ := hcert (φ σ) m hfσ
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨τ, hτA⟩ := hA_fin_ne
      have hfτ : f (φ τ) ≤ b := (Finset.mem_filter.mp hτA).2
      have hge : m ≤ f (φ τ) := hScert (φ τ) (fun x hx => False.elim (Finset.not_mem_empty x (hempty ▸ hx)))
      omega
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS_ne
    let α : Fin n → ℝ := fun i => if eV.symm i ∈ S then 1 / Real.sqrt (S.card : ℝ) else 0
    have hα0 : ∀ i, 0 ≤ α i := by
      intro i; dsimp only [α]; split_ifs
      · positivity
      · exact le_rfl
    have hα2 : ∑ i : Fin n, (α i) ^ 2 ≤ 1 := by
      have h2 : ∑ i : Fin n, (α i) ^ 2 =
          ∑ x : V, (if x ∈ S then (1 / (S.card : ℝ)) else 0) := by
        refine Fintype.sum_equiv eV.symm _ _ fun i => ?_
        dsimp only [α]
        split_ifs
        · rw [one_div, inv_pow, Real.sq_sqrt (le_of_lt hS_pos), one_div]
        · norm_num
      rw [h2, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_one_div_cancel (ne_of_gt hS_pos)]
    have hwd_ge : ((m - b : ℕ) : ℝ) / Real.sqrt (S.card : ℝ) ≤ weightedDist A hA_fin_ne σ α := by
      unfold weightedDist
      rw [Finset.le_inf'_iff]
      intro τ hτA
      have hfτ : f (φ τ) ≤ b := (Finset.mem_filter.mp hτA).2
      let D : Finset V := S.filter (fun x => φ τ x ≠ φ σ x)
      let τ' : V → Fin k := fun x => if x ∈ D then φ σ x else φ τ x
      have hτ'_cert : m ≤ f τ' := by
        refine hScert τ' fun x hxS => ?_
        dsimp only [τ']
        by_cases hne : φ τ x ≠ φ σ x
        · simp [D, hxS, hne]
        · push_neg at hne
          simp [D, hxS, hne]
      have hτ'_lip : f τ' ≤ f (φ τ) + D.card := by
        refine lip_multi_update hlip D (φ τ) τ' fun x hxD => ?_
        simp [τ', hxD]
      have hD_ge : m - b ≤ D.card := by omega
      have hsum_eq : ∑ i : Fin n, (if τ i = σ i then 0 else α i) =
          (D.card : ℝ) / Real.sqrt (S.card : ℝ) := by
        have h1 : ∑ i : Fin n, (if τ i = σ i then (0 : ℝ) else α i) =
            ∑ x : V, (if x ∈ D then 1 / Real.sqrt (S.card : ℝ) else 0) := by
          refine Fintype.sum_equiv eV.symm _ _ fun i => ?_
          dsimp only [α, D, φ, Equiv.arrowCongr]
          simp only [Equiv.refl_apply, Function.comp_apply, Equiv.symm_symm,
            Finset.mem_filter]
          by_cases hSmem : eV.symm i ∈ S <;> by_cases heq : τ i = σ i <;>
            simp [hSmem, heq]
        rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          mul_one_div]
      rw [hsum_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hD_ge) (Real.sqrt_nonneg _)
    have hrm_pos : (0 : ℝ) < (r : ℝ) * (m : ℝ) := by
      have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le b) hbm
      exact mul_pos hrp hmp
    have hS_le_rm : Real.sqrt (S.card : ℝ) ≤ Real.sqrt ((r : ℝ) * (m : ℝ)) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hScard)
    have hdiv_le : ((m - b : ℕ) : ℝ) / Real.sqrt ((r : ℝ) * (m : ℝ)) ≤
        ((m - b : ℕ) : ℝ) / Real.sqrt (S.card : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.sqrt_pos.mpr hS_pos) hS_le_rm
    exact le_trans hdiv_le (le_trans hwd_ge (talagrandDist_ge_of_alpha A hA_fin_ne σ α hα0 hα2))
  -- Combine with talagrand_convex_dist_ineq
  have hineq := talagrand_convex_dist_ineq n k hk A hA_fin_ne
  have hrm_pos : (0 : ℝ) < (r : ℝ) * (m : ℝ) := by
    have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le b) hbm
    exact mul_pos hrp hmp
  set expo : ℝ := ((m - b : ℕ) : ℝ) ^ 2 / (4 * (r : ℝ) * (m : ℝ))
  have hB_sum : (B.card : ℝ) * Real.exp expo ≤
      ∑ σ : Fin n → Fin k, Real.exp (talagrandDist A hA_fin_ne σ ^ 2 / 4) := by
    calc
      (B.card : ℝ) * Real.exp expo
          = ∑ _σ ∈ B, Real.exp expo := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ B, Real.exp (talagrandDist A hA_fin_ne σ ^ 2 / 4) := by
            refine Finset.sum_le_sum fun σ hσ => Real.exp_le_exp.mpr ?_
            have hd := hdist_B σ hσ
            have hsq : (((m - b : ℕ) : ℝ) / Real.sqrt ((r : ℝ) * (m : ℝ))) ^ 2 ≤
                talagrandDist A hA_fin_ne σ ^ 2 :=
              pow_le_pow_left₀ (by positivity) hd 2
            rw [div_pow, Real.sq_sqrt (le_of_lt hrm_pos)] at hsq
            dsimp only [expo]
            have : ((m - b : ℕ) : ℝ) ^ 2 / (4 * (r : ℝ) * (m : ℝ)) =
                ((m - b : ℕ) : ℝ) ^ 2 / ((r : ℝ) * (m : ℝ)) / 4 := by ring
            rw [this]
            exact div_le_div_of_nonneg_right hsq (by norm_num)
      _ ≤ ∑ σ : Fin n → Fin k, Real.exp (talagrandDist A hA_fin_ne σ ^ 2 / 4) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => le_of_lt (Real.exp_pos _)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA_fin_ne
  have hmul : ((A.card : ℝ) / (Fintype.card (Fin n → Fin k) : ℝ)) *
      ((B.card : ℝ) / (Fintype.card (Fin n → Fin k) : ℝ)) * Real.exp expo ≤ 1 := by
    have h1 : (B.card : ℝ) * Real.exp expo / (Fintype.card (Fin n → Fin k) : ℝ) ≤
        (Fintype.card (Fin n → Fin k) : ℝ) / (A.card : ℝ) :=
      le_trans (div_le_div_of_nonneg_right hB_sum (le_of_lt hN_pos)) hineq
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (le_of_lt hA_pos) (le_of_lt hN_pos))
    have h3 : (A.card : ℝ) / (Fintype.card (Fin n → Fin k) : ℝ) *
        ((Fintype.card (Fin n → Fin k) : ℝ) / (A.card : ℝ)) = 1 := by
      field_simp [ne_of_gt hA_pos, ne_of_gt hN_pos]
    rw [h3] at h2
    have h4 : (A.card : ℝ) / (Fintype.card (Fin n → Fin k) : ℝ) *
        ((B.card : ℝ) * Real.exp expo / (Fintype.card (Fin n → Fin k) : ℝ)) =
        ((A.card : ℝ) / (Fintype.card (Fin n → Fin k) : ℝ)) *
        ((B.card : ℝ) / (Fintype.card (Fin n → Fin k) : ℝ)) * Real.exp expo := by ring
    rwa [h4] at h2
  have hprobA : prob (fun σ => f σ ≤ b) = (A.card : ℝ) / (Fintype.card (Fin n → Fin k) : ℝ) := by
    rw [prob_eq_card_div]
    change (A_V.card : ℝ) / (Fintype.card (V → Fin k) : ℝ) = _
    rw [← hA_card, hcard_eq]
  have hprobB : prob (fun σ => m ≤ f σ) = (B.card : ℝ) / (Fintype.card (Fin n → Fin k) : ℝ) := by
    rw [prob_eq_card_div]
    change (B_V.card : ℝ) / (Fintype.card (V → Fin k) : ℝ) = _
    rw [← hB_card, hcard_eq]
  rw [hprobA, hprobB]
  have hneg : -((m - b : ℕ) : ℝ) ^ 2 / (4 * (r : ℝ) * (m : ℝ)) = -expo := by
    dsimp only [expo]; ring
  rw [hneg, Real.exp_neg, ← one_div]
  exact (le_div_iff₀ (Real.exp_pos expo)).mpr hmul

end CertifiableLipschitz

section MedianToMean

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma prob_add_compl {k : ℕ} (hk : 1 ≤ k) (P : (V → Fin k) → Prop) :
    prob P + prob (fun σ => ¬ P σ) = 1 := by
  classical
  unfold prob
  have hN_pos : (0 : ℝ) < (Fintype.card (V → Fin k) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    positivity
  rw [← add_div, ← Nat.cast_add, Finset.filter_card_add_filter_neg_card_eq_card,
    Finset.card_univ, div_self (ne_of_gt hN_pos)]

private lemma prob_mono {k : ℕ} {P Q : (V → Fin k) → Prop} (h : ∀ σ, P σ → Q σ) :
    prob P ≤ prob Q := by
  classical
  rw [prob_eq_card_div, prob_eq_card_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter P ⊆ Finset.univ.filter Q := fun σ hσ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact h σ hσ
  exact_mod_cast Finset.card_le_card hsub

private lemma prob_union_le {k : ℕ} (P Q : (V → Fin k) → Prop) :
    prob (fun σ => P σ ∨ Q σ) ≤ prob P + prob Q := by
  classical
  rw [prob_eq_card_div, prob_eq_card_div, prob_eq_card_div, ← add_div, ← Nat.cast_add]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter (fun σ => P σ ∨ Q σ) ⊆
      Finset.univ.filter P ∪ Finset.univ.filter Q := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hσ ⊢
    exact hσ
  exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private lemma exists_median {k : ℕ} (hk : 1 ≤ k) (f : (V → Fin k) → ℕ) :
    ∃ M : ℕ, (1 / 2 : ℝ) ≤ prob (fun σ => f σ ≤ M) ∧ (1 / 2 : ℝ) ≤ prob (fun σ => M ≤ f σ) := by
  classical
  have hN_pos : (0 : ℝ) < (Fintype.card (V → Fin k) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    positivity
  have hex : ∃ m : ℕ, (1 / 2 : ℝ) ≤ prob (fun σ => f σ ≤ m) := by
    let Mmax := Finset.univ.sup f
    refine ⟨Mmax, ?_⟩
    have hall : Finset.univ.filter (fun σ => f σ ≤ Mmax) = Finset.univ := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.le_sup (f := f) (Finset.mem_univ σ)
    rw [prob_eq_card_div, hall, Finset.card_univ, div_self (ne_of_gt hN_pos)]
    norm_num
  let M := Nat.find hex
  have hM_le : (1 / 2 : ℝ) ≤ prob (fun σ => f σ ≤ M) := Nat.find_spec hex
  refine ⟨M, hM_le, ?_⟩
  cases hM : M with
  | zero =>
    have hall : Finset.univ.filter (fun σ => 0 ≤ f σ) = Finset.univ := by
      ext σ; simp
    rw [prob_eq_card_div, hall, Finset.card_univ, div_self (ne_of_gt hN_pos)]
    norm_num
  | succ m =>
    have hlt : prob (fun σ => f σ ≤ m) < 1 / 2 := by
      by_contra hge
      push_neg at hge
      have := Nat.find_min hex (m := m) (by omega)
      exact this hge
    have hcompl := prob_add_compl hk (fun σ => f σ ≤ m)
    have heq : prob (fun σ => m + 1 ≤ f σ) = prob (fun σ => ¬ f σ ≤ m) :=
      prob_congr fun σ => by omega
    rw [heq]
    linarith

private lemma median_le_two_mean {k : ℕ} (hk : 1 ≤ k) (f : (V → Fin k) → ℕ)
    {M : ℕ} (hM : (1 / 2 : ℝ) ≤ prob (fun σ => M ≤ f σ)) :
    (M : ℝ) ≤ 2 * mean f := by
  classical
  have hN_pos : (0 : ℝ) < (Fintype.card (V → Fin k) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    positivity
  have hmarkov : (M : ℝ) * prob (fun σ => M ≤ f σ) ≤ mean f := by
    rw [prob_eq_card_div]
    unfold mean
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hN_pos)
    calc
      (M : ℝ) * ((Finset.univ.filter (fun σ => M ≤ f σ)).card : ℝ)
          = ∑ _σ ∈ Finset.univ.filter (fun σ => M ≤ f σ), (M : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ σ ∈ Finset.univ.filter (fun σ => M ≤ f σ), (f σ : ℝ) := by
            refine Finset.sum_le_sum fun σ hσ => ?_
            exact_mod_cast (Finset.mem_filter.mp hσ).2
      _ ≤ ∑ σ : V → Fin k, (f σ : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
  nlinarith

/-- Layer-cake identity on a finite space: `mean g = ∑_{s = 1}^{N} prob (s ≤ g)`. -/
private lemma mean_eq_sum_tail {k : ℕ} (g : (V → Fin k) → ℕ) (N : ℕ)
    (hN : ∀ σ, g σ ≤ N) :
    mean g = ∑ s ∈ Finset.Icc 1 N, prob (fun σ => s ≤ g σ) := by
  classical
  have hprob : ∀ s : ℕ, prob (fun σ => s ≤ g σ) =
      ((Finset.univ.filter (fun σ => s ≤ g σ)).card : ℝ) / (Fintype.card (V → Fin k) : ℝ) :=
    fun s => prob_eq_card_div _
  simp_rw [hprob]
  unfold mean
  rw [← Finset.sum_div]
  congr 1
  have hpt : ∀ σ : V → Fin k, (g σ : ℝ) =
      ∑ s ∈ Finset.Icc 1 N, if s ≤ g σ then (1 : ℝ) else 0 := by
    intro σ
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have hfilt : (Finset.Icc 1 N).filter (fun s => s ≤ g σ) = Finset.Icc 1 (g σ) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have := hN σ
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  calc
    ∑ σ : V → Fin k, (g σ : ℝ)
        = ∑ σ : V → Fin k, ∑ s ∈ Finset.Icc 1 N, if s ≤ g σ then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun σ _ => hpt σ
    _ = ∑ s ∈ Finset.Icc 1 N, ∑ σ : V → Fin k, if s ≤ g σ then (1 : ℝ) else 0 :=
          Finset.sum_comm
    _ = ∑ s ∈ Finset.Icc 1 N, ((Finset.univ.filter (fun σ => s ≤ g σ)).card : ℝ) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Tail-sum bound: if `prob (s ≤ g) ≤ 2 * exp(-s / (4 L))` for all `s > ⌊4 L⌋` with `L ≥ 1`,
then `mean g ≤ 8 * L`. -/
private lemma tail_sum_bound {k : ℕ} (hk : 1 ≤ k) (g : (V → Fin k) → ℕ)
    {L : ℝ} (hL : 1 ≤ L)
    (htail : ∀ s : ℕ, Nat.floor (4 * L) < s →
      prob (fun σ => s ≤ g σ) ≤ 2 * Real.exp (- (s : ℝ) / (4 * L))) :
    mean g ≤ 8 * L := by
  classical
  have hN_pos : (0 : ℝ) < (Fintype.card (V → Fin k) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    positivity
  let S₀ : ℕ := Nat.floor (4 * L)
  let N : ℕ := max S₀ (Finset.univ.sup g)
  have hN_ge : ∀ σ, g σ ≤ N := fun σ =>
    le_trans (Finset.le_sup (f := g) (Finset.mem_univ σ)) (le_max_right _ _)
  rw [mean_eq_sum_tail g N hN_ge]
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 S₀ ∪ Finset.Icc (S₀ + 1) N := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_union]
    have hS₀le : S₀ ≤ N := le_max_left _ _
    omega
  have hdisj : Disjoint (Finset.Icc 1 S₀) (Finset.Icc (S₀ + 1) N) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_Icc] at hs1 hs2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  -- Part 1: 1 ≤ s ≤ S₀
  have hpart1 : ∑ s ∈ Finset.Icc 1 S₀, prob (fun σ => s ≤ g σ) ≤ 4 * L := by
    calc
      ∑ s ∈ Finset.Icc 1 S₀, prob (fun σ => s ≤ g σ)
          ≤ ∑ _s ∈ Finset.Icc 1 S₀, (1 : ℝ) := by
            refine Finset.sum_le_sum fun s _ => ?_
            unfold prob
            rw [div_le_one hN_pos]
            exact_mod_cast Finset.card_le_univ _
      _ = (S₀ : ℝ) := by simp
      _ ≤ 4 * L := Nat.floor_le (by linarith)
  -- Part 2: S₀ + 1 ≤ s ≤ N via geometric series
  set q : ℝ := Real.exp (- 1 / (4 * L))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < 4 * L := by linarith
    exact div_neg_of_neg_of_pos (by norm_num) this)
  have h1mq : 1 / (5 * L) ≤ 1 - q := by
    have hx : 0 < 1 / (4 * L) := by positivity
    have h1 : 1 + 1 / (4 * L) ≤ Real.exp (1 / (4 * L)) := by
      have := Real.add_one_le_exp (1 / (4 * L)); linarith
    have h2 : q * Real.exp (1 / (4 * L)) = 1 := by
      dsimp only [q]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hq_le : q ≤ 1 / (1 + 1 / (4 * L)) := by
      have hpos : 0 < 1 + 1 / (4 * L) := by linarith
      rw [le_div_iff₀ hpos]
      have h3 : q * (1 + 1 / (4 * L)) ≤ q * Real.exp (1 / (4 * L)) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hq0)
      linarith
    have hsub : 1 - 1 / (1 + 1 / (4 * L)) = 1 / (4 * L + 1) := by
      have h4L : 4 * L ≠ 0 := by linarith
      have h4L1 : 4 * L + 1 ≠ 0 := by linarith
      field_simp [h4L, h4L1]
    have h45 : 1 / (5 * L) ≤ 1 / (4 * L + 1) := by
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  have hqS : q ^ (S₀ + 1) ≤ Real.exp (-1) := by
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hfloor : 4 * L < (S₀ + 1 : ℝ) := by
      have := Nat.lt_floor_add_one (4 * L)
      simpa [S₀] using this
    have h4L : 0 < 4 * L := by linarith
    have : ((S₀ + 1 : ℕ) : ℝ) * (-1 / (4 * L)) = -((S₀ + 1 : ℝ) / (4 * L)) := by
      push_cast; ring
    rw [this]
    have hgt1 : 1 < (S₀ + 1 : ℝ) / (4 * L) := (one_lt_div h4L).mpr hfloor
    linarith
  have hexp_m1 : Real.exp (-1 : ℝ) ≤ 2 / 5 := by
    have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have h2 : Real.exp (-1 : ℝ) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
    nlinarith
  have hpart2 : ∑ s ∈ Finset.Icc (S₀ + 1) N, prob (fun σ => s ≤ g σ) ≤ 4 * L := by
    calc
      ∑ s ∈ Finset.Icc (S₀ + 1) N, prob (fun σ => s ≤ g σ)
          ≤ ∑ s ∈ Finset.Icc (S₀ + 1) N, 2 * q ^ s := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hs_gt : S₀ < s := by
              simp only [Finset.mem_Icc] at hs; omega
            have hqs : q ^ s = Real.exp (- (s : ℝ) / (4 * L)) := by
              dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
            rw [hqs]
            exact htail s hs_gt
      _ = 2 * ∑ s ∈ Finset.Icc (S₀ + 1) N, q ^ s := by rw [← Finset.mul_sum]
      _ ≤ 2 * (q ^ (S₀ + 1) / (1 - q)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hgeom : (∑ s ∈ Finset.Icc (S₀ + 1) N, q ^ s) * (1 - q) ≤ q ^ (S₀ + 1) := by
              by_cases hlt : N < S₀ + 1
              · have : Finset.Icc (S₀ + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
                rw [this]; simp; positivity
              · push_neg at hlt
                let m := N - S₀
                have hbij : ∑ s ∈ Finset.Icc (S₀ + 1) N, q ^ s =
                    q ^ (S₀ + 1) * ∑ j ∈ Finset.range m, q ^ j := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_bij (fun s _ => s - (S₀ + 1)) ?_ ?_ ?_ ?_
                  · intro s hs; simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢; dsimp only [m]; omega
                  · intro s₁ hs₁ s₂ hs₂ heq
                    simp only [Finset.mem_Icc] at hs₁ hs₂; dsimp only at heq; omega
                  · intro j hj
                    simp only [Finset.mem_range] at hj
                    dsimp only [m] at hj
                    exact ⟨S₀ + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
                  · intro s hs
                    simp only [Finset.mem_Icc] at hs
                    rw [← pow_add]
                    congr 1; dsimp only; omega
                rw [hbij, mul_assoc, geom_sum_mul_neg]
                have h1q : 1 - q ^ m ≤ 1 := by
                  have : 0 ≤ q ^ m := pow_nonneg (le_of_lt hq0) m
                  linarith
                have : q ^ (S₀ + 1) * (1 - q ^ m) ≤ q ^ (S₀ + 1) * 1 :=
                  mul_le_mul_of_nonneg_left h1q (pow_nonneg (le_of_lt hq0) _)
                linarith
            exact (le_div_iff₀ (by linarith)).mpr hgeom
      _ ≤ 2 * ((2 / 5 : ℝ) / (1 / (5 * L))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hnum : q ^ (S₀ + 1) ≤ 2 / 5 := le_trans hqS hexp_m1
            have hden_pos : 0 < 1 / (5 * L) := by positivity
            calc
              q ^ (S₀ + 1) / (1 - q) ≤ (2 / 5) / (1 - q) :=
                div_le_div_of_nonneg_right hnum (by linarith)
              _ ≤ (2 / 5) / (1 / (5 * L)) :=
                div_le_div_of_nonneg_left (by norm_num) hden_pos h1mq
      _ = 4 * L := by
            have hL0 : L ≠ 0 := by linarith
            field_simp [hL0]; ring
  linarith

private lemma abs_mean_sub_median_le {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (f : (V → Fin k) → ℕ) (hlip : IsOneLipschitz f) (hcert : IsRCertifiable r f)
    {M : ℕ} (hM_le : (1 / 2 : ℝ) ≤ prob (fun σ => f σ ≤ M))
    (hM_ge : (1 / 2 : ℝ) ≤ prob (fun σ => M ≤ f σ)) :
    |mean f - (M : ℝ)| ≤ 8 * (Real.sqrt ((r : ℝ) * (M : ℝ)) + (r : ℝ)) := by
  classical
  have hN_pos : (0 : ℝ) < (Fintype.card (V → Fin k) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    positivity
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = Real.sqrt ((r : ℝ) * (M : ℝ)) + (r : ℝ) :=
    ⟨Real.sqrt ((r : ℝ) * (M : ℝ)) + (r : ℝ), rfl⟩
  rw [← hL_def]
  have hL_ge : 1 ≤ L := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hs : 0 ≤ Real.sqrt ((r : ℝ) * (M : ℝ)) := Real.sqrt_nonneg _
    linarith [hL_def]
  let gp : (V → Fin k) → ℕ := fun σ => f σ - M
  let gm : (V → Fin k) → ℕ := fun σ => M - f σ
  have hdiff : mean f - (M : ℝ) = mean gp - mean gm := by
    unfold mean
    have hM_eq : (M : ℝ) = (∑ _σ : V → Fin k, (M : ℝ)) / (Fintype.card (V → Fin k) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hN_pos)]
    rw [hM_eq, ← sub_div, ← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only [gp, gm]
    by_cases h : M ≤ f σ
    · have h0 : M - f σ = 0 := Nat.sub_eq_zero_of_le h
      rw [h0, Nat.cast_zero, sub_zero, Nat.cast_sub h]
    · push_neg at h
      have h0 : f σ - M = 0 := Nat.sub_eq_zero_of_le (le_of_lt h)
      rw [h0, Nat.cast_zero, zero_sub, Nat.cast_sub (le_of_lt h)]
      ring
  have hgp_le : mean gp ≤ 8 * L := by
    refine tail_sum_bound hk gp hL_ge fun s hs => ?_
    have hs_pos : 1 ≤ s := by omega
    have hfloor : 4 * L < (s : ℝ) := by
      have h1 : 4 * L < (Nat.floor (4 * L) + 1 : ℝ) := Nat.lt_floor_add_one (4 * L)
      have h2 : (Nat.floor (4 * L) + 1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    have hprob_eq : prob (fun σ => s ≤ gp σ) = prob (fun σ => M + s ≤ f σ) :=
      prob_congr fun σ => by dsimp only [gp]; omega
    rw [hprob_eq]
    have h2s := talagrand_two_sets hk hr f hlip hcert (b := M) (m := M + s) (by omega)
    have h1 : prob (fun σ => M + s ≤ f σ) ≤
        2 * Real.exp (- (((M + s) - M : ℕ) : ℝ) ^ 2 / (4 * (r : ℝ) * ((M + s : ℕ) : ℝ))) := by
      have hnn : 0 ≤ prob (fun σ => M + s ≤ f σ) := prob_nonneg _
      nlinarith [hM_le, h2s]
    have hsub : ((M + s) - M : ℕ) = s := by omega
    rw [hsub] at h1
    refine le_trans h1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    -- Show -s^2 / (4 r (M + s)) ≤ -s / (4 L), i.e., s / (4 L) ≤ s^2 / (4 r (M + s))
    have hsr : Real.sqrt ((r : ℝ) * (M : ℝ)) ≤ (s : ℝ) := by
      have : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith [hL_def, Real.sqrt_nonneg ((r : ℝ) * (M : ℝ))]
    have hden_le : 4 * (r : ℝ) * ((M + s : ℕ) : ℝ) ≤ 4 * L * (s : ℝ) := by
      have h1' : (r : ℝ) * (M : ℝ) ≤ Real.sqrt ((r : ℝ) * (M : ℝ)) * (s : ℝ) := by
        calc
          (r : ℝ) * (M : ℝ)
              = Real.sqrt ((r : ℝ) * (M : ℝ)) * Real.sqrt ((r : ℝ) * (M : ℝ)) :=
                (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ Real.sqrt ((r : ℝ) * (M : ℝ)) * (s : ℝ) :=
                mul_le_mul_of_nonneg_left hsr (Real.sqrt_nonneg _)
      push_cast
      nlinarith [hL_def]
    have hden_pos : 0 < 4 * (r : ℝ) * ((M + s : ℕ) : ℝ) := by
      have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have : (0 : ℝ) < ((M + s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + s)
      positivity
    have hs_rpos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have h4L_pos : 0 < 4 * L := by linarith
    have hfrac : (s : ℝ) / (4 * L) ≤ (s : ℝ) ^ 2 / (4 * (r : ℝ) * ((M + s : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ h4L_pos hden_pos]
      have : (s : ℝ) * (4 * (r : ℝ) * ((M + s : ℕ) : ℝ)) ≤ (s : ℝ) * (4 * L * (s : ℝ)) :=
        mul_le_mul_of_nonneg_left hden_le (le_of_lt hs_rpos)
      linarith
    have hneg1 : -(s : ℝ) ^ 2 / (4 * (r : ℝ) * ((M + s : ℕ) : ℝ)) =
        -((s : ℝ) ^ 2 / (4 * (r : ℝ) * ((M + s : ℕ) : ℝ))) := by ring
    have hneg2 : -(s : ℝ) / (4 * L) = -((s : ℝ) / (4 * L)) := by ring
    linarith
  have hgm_le : mean gm ≤ 8 * L := by
    refine tail_sum_bound hk gm hL_ge fun s hs => ?_
    have hs_pos : 1 ≤ s := by omega
    by_cases hsM : M < s
    · have hempty : Finset.univ.filter (fun σ => s ≤ gm σ) = ∅ := by
        ext σ; simp only [gm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty,
          iff_false]; omega
      rw [prob_eq_card_div, hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      exact le_of_lt (mul_pos (by norm_num) (Real.exp_pos _))
    push_neg at hsM
    have hprob_eq : prob (fun σ => s ≤ gm σ) = prob (fun σ => f σ ≤ M - s) :=
      prob_congr fun σ => by dsimp only [gm]; omega
    rw [hprob_eq]
    have h2s := talagrand_two_sets hk hr f hlip hcert (b := M - s) (m := M) (by omega)
    have h1 : prob (fun σ => f σ ≤ M - s) ≤
        2 * Real.exp (- ((M - (M - s) : ℕ) : ℝ) ^ 2 / (4 * (r : ℝ) * (M : ℝ))) := by
      have hnn : 0 ≤ prob (fun σ => f σ ≤ M - s) := prob_nonneg _
      nlinarith [hM_ge, h2s]
    have hsub : M - (M - s) = s := by omega
    rw [hsub] at h1
    refine le_trans h1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hfloor : 4 * L < (s : ℝ) := by
      have h1' : 4 * L < (Nat.floor (4 * L) + 1 : ℝ) := Nat.lt_floor_add_one (4 * L)
      have h2' : (Nat.floor (4 * L) + 1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    have hsr : Real.sqrt ((r : ℝ) * (M : ℝ)) ≤ (s : ℝ) := by
      have : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith [hL_def, Real.sqrt_nonneg ((r : ℝ) * (M : ℝ))]
    have hden_le : 4 * (r : ℝ) * (M : ℝ) ≤ 4 * L * (s : ℝ) := by
      have h1' : (r : ℝ) * (M : ℝ) ≤ Real.sqrt ((r : ℝ) * (M : ℝ)) * (s : ℝ) := by
        calc
          (r : ℝ) * (M : ℝ)
              = Real.sqrt ((r : ℝ) * (M : ℝ)) * Real.sqrt ((r : ℝ) * (M : ℝ)) :=
                (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ Real.sqrt ((r : ℝ) * (M : ℝ)) * (s : ℝ) :=
                mul_le_mul_of_nonneg_left hsr (Real.sqrt_nonneg _)
      have h0 : 0 ≤ (r : ℝ) * (s : ℝ) := by positivity
      nlinarith [hL_def]
    have hM_pos : 0 < M := by omega
    have hden_pos : 0 < 4 * (r : ℝ) * (M : ℝ) := by
      have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      positivity
    have hs_rpos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have h4L_pos : 0 < 4 * L := by linarith
    have hfrac : (s : ℝ) / (4 * L) ≤ (s : ℝ) ^ 2 / (4 * (r : ℝ) * (M : ℝ)) := by
      rw [div_le_div_iff₀ h4L_pos hden_pos]
      have : (s : ℝ) * (4 * (r : ℝ) * (M : ℝ)) ≤ (s : ℝ) * (4 * L * (s : ℝ)) :=
        mul_le_mul_of_nonneg_left hden_le (le_of_lt hs_rpos)
      linarith
    have hneg1 : -(s : ℝ) ^ 2 / (4 * (r : ℝ) * (M : ℝ)) = -((s : ℝ) ^ 2 / (4 * (r : ℝ) * (M : ℝ))) := by
      ring
    have hneg2 : -(s : ℝ) / (4 * L) = -((s : ℝ) / (4 * L)) := by ring
    linarith
  have hgp_nn : 0 ≤ mean gp := mean_nonneg gp
  have hgm_nn : 0 ≤ mean gm := mean_nonneg gm
  rw [hdiff, abs_le]
  constructor <;> linarith

end MedianToMean

section MainTheorem

private lemma talagrand_upper_tail {V : Type} [Fintype V] [DecidableEq V] {k r M s : ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) (f : (V → Fin k) → ℕ)
    (hlip : IsOneLipschitz f) (hcert : IsRCertifiable r f)
    {μ t : ℝ} (hμ_nn : 0 ≤ μ) (ht_ge30 : 30 ≤ t)
    (hM_le : (1 / 2 : ℝ) ≤ prob (fun σ => f σ ≤ M))
    (hM_le_2μ : (M : ℝ) ≤ 2 * μ)
    (hdiff_t : |μ - (M : ℝ)| ≤ (2 / 5 : ℝ) * t)
    (hs_def : s = Nat.ceil (t - |μ - (M : ℝ)|))
    (hs_ge : (3 / 5 : ℝ) * t ≤ (s : ℝ)) (hs_pos : 1 ≤ s) (hs_lt : (s : ℝ) < t + 1) :
    prob (fun σ => t ≤ (f σ : ℝ) - μ) ≤
      2 * Real.exp (- t ^ 2 / (32 * (r : ℝ) * (μ + t))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have ht_pos : 0 < t := by linarith
  have hden_pos : 0 < 32 * (r : ℝ) * (μ + t) := by positivity
  have hsub : prob (fun σ => t ≤ (f σ : ℝ) - μ) ≤ prob (fun σ => M + s ≤ f σ) := by
    refine prob_mono fun σ hσ => ?_
    have hgeR : (M : ℝ) + (t - |μ - (M : ℝ)|) ≤ (f σ : ℝ) := by
      have := (abs_le.mp (le_refl |μ - (M : ℝ)|)).1
      linarith
    have hMf : M ≤ f σ := by
      have : (M : ℝ) ≤ (f σ : ℝ) := by linarith
      exact_mod_cast this
    have hsubR : t - |μ - (M : ℝ)| ≤ ((f σ - M : ℕ) : ℝ) := by
      rw [Nat.cast_sub hMf]; linarith
    have hs_le : s ≤ f σ - M := hs_def ▸ Nat.ceil_le.mpr hsubR
    omega
  have h2s := talagrand_two_sets hk hr f hlip hcert (b := M) (m := M + s) (by omega)
  have h1 : prob (fun σ => M + s ≤ f σ) ≤
      2 * Real.exp (- (s : ℝ) ^ 2 / (4 * (r : ℝ) * ((M + s : ℕ) : ℝ))) := by
    have hnn : 0 ≤ prob (fun σ => M + s ≤ f σ) := prob_nonneg _
    have hsub_eq : ((M + s) - M : ℕ) = s := by omega
    rw [hsub_eq] at h2s
    have hmul := mul_le_mul_of_nonneg_right hM_le hnn
    linarith
  refine le_trans (le_trans hsub h1) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hMs_le : ((M + s : ℕ) : ℝ) ≤ 2 * (μ + t) := by
    push_cast; linarith
  have hden1_pos : 0 < 4 * (r : ℝ) * ((M + s : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((M + s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + s)
    positivity
  have hs_sq : (1 / 4 : ℝ) * t ^ 2 ≤ (s : ℝ) ^ 2 := by
    have hhalf : (1 / 2 : ℝ) * t ≤ (s : ℝ) := by linarith
    have hsq := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ (1 / 2 : ℝ) * t) hhalf 2
    linarith [show ((1 / 2 : ℝ) * t) ^ 2 = (1 / 4 : ℝ) * t ^ 2 by ring]
  have hfrac : t ^ 2 / (32 * (r : ℝ) * (μ + t)) ≤
      (s : ℝ) ^ 2 / (4 * (r : ℝ) * ((M + s : ℕ) : ℝ)) := by
    rw [div_le_div_iff₀ hden_pos hden1_pos]
    have h1' : 4 * (r : ℝ) * ((M + s : ℕ) : ℝ) ≤ 8 * (r : ℝ) * (μ + t) := by
      have hm := mul_le_mul_of_nonneg_left hMs_le (by linarith : (0 : ℝ) ≤ 4 * (r : ℝ))
      linarith
    have h2' : t ^ 2 * (4 * (r : ℝ) * ((M + s : ℕ) : ℝ)) ≤
        t ^ 2 * (8 * (r : ℝ) * (μ + t)) :=
      mul_le_mul_of_nonneg_left h1' (sq_nonneg t)
    have h3' : t ^ 2 * (8 * (r : ℝ) * (μ + t)) ≤ (s : ℝ) ^ 2 * (32 * (r : ℝ) * (μ + t)) := by
      have hm := mul_le_mul_of_nonneg_right hs_sq (le_of_lt hden_pos)
      linarith
    exact le_trans h2' h3'
  have hneg1 : -(s : ℝ) ^ 2 / (4 * (r : ℝ) * ((M + s : ℕ) : ℝ)) =
      -((s : ℝ) ^ 2 / (4 * (r : ℝ) * ((M + s : ℕ) : ℝ))) := by ring
  have hneg2 : -t ^ 2 / (32 * (r : ℝ) * (μ + t)) = -(t ^ 2 / (32 * (r : ℝ) * (μ + t))) := by ring
  linarith

private lemma talagrand_lower_tail {V : Type} [Fintype V] [DecidableEq V] {k r M s : ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) (f : (V → Fin k) → ℕ)
    (hlip : IsOneLipschitz f) (hcert : IsRCertifiable r f)
    {μ t : ℝ} (hμ_nn : 0 ≤ μ) (ht_pos : 0 < t)
    (hM_ge : (1 / 2 : ℝ) ≤ prob (fun σ => M ≤ f σ))
    (hM_le_2μ : (M : ℝ) ≤ 2 * μ)
    (hdiff_t : |μ - (M : ℝ)| ≤ (2 / 5 : ℝ) * t)
    (hs_def : s = Nat.ceil (t - |μ - (M : ℝ)|))
    (hs_ge : (3 / 5 : ℝ) * t ≤ (s : ℝ)) (hs_pos : 1 ≤ s) :
    prob (fun σ => t ≤ μ - (f σ : ℝ)) ≤
      2 * Real.exp (- t ^ 2 / (32 * (r : ℝ) * (μ + t))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hden_pos : 0 < 32 * (r : ℝ) * (μ + t) := by positivity
  by_cases hsM : M < s
  · have hempty : Finset.univ.filter (fun σ => t ≤ μ - (f σ : ℝ)) = ∅ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
      intro hσ
      have hleR : (f σ : ℝ) ≤ (M : ℝ) - (t - |μ - (M : ℝ)|) := by
        have := (abs_le.mp (le_refl |μ - (M : ℝ)|)).2
        linarith
      have hMf : f σ ≤ M := by
        have : (f σ : ℝ) ≤ (M : ℝ) := by linarith
        exact_mod_cast this
      have hsubR : t - |μ - (M : ℝ)| ≤ ((M - f σ : ℕ) : ℝ) := by
        rw [Nat.cast_sub hMf]; linarith
      have hs_le : s ≤ M - f σ := hs_def ▸ Nat.ceil_le.mpr hsubR
      omega
    rw [prob_eq_card_div, hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact le_of_lt (mul_pos (by norm_num) (Real.exp_pos _))
  push_neg at hsM
  have hsub : prob (fun σ => t ≤ μ - (f σ : ℝ)) ≤ prob (fun σ => f σ ≤ M - s) := by
    refine prob_mono fun σ hσ => ?_
    have hleR : (f σ : ℝ) ≤ (M : ℝ) - (t - |μ - (M : ℝ)|) := by
      have := (abs_le.mp (le_refl |μ - (M : ℝ)|)).2
      linarith
    have hMf : f σ ≤ M := by
      have : (f σ : ℝ) ≤ (M : ℝ) := by linarith
      exact_mod_cast this
    have hsubR : t - |μ - (M : ℝ)| ≤ ((M - f σ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hMf]; linarith
    have hs_le : s ≤ M - f σ := hs_def ▸ Nat.ceil_le.mpr hsubR
    omega
  have h2s := talagrand_two_sets hk hr f hlip hcert (b := M - s) (m := M) (by omega)
  have h1 : prob (fun σ => f σ ≤ M - s) ≤
      2 * Real.exp (- (s : ℝ) ^ 2 / (4 * (r : ℝ) * (M : ℝ))) := by
    have hnn : 0 ≤ prob (fun σ => f σ ≤ M - s) := prob_nonneg _
    have hsub_eq : M - (M - s) = s := by omega
    rw [hsub_eq] at h2s
    have hmul := mul_le_mul_of_nonneg_left hM_ge hnn
    linarith
  refine le_trans (le_trans hsub h1) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hM_pos : 0 < M := by omega
  have hden1_pos : 0 < 4 * (r : ℝ) * (M : ℝ) := by
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    positivity
  have hs_sq : (1 / 4 : ℝ) * t ^ 2 ≤ (s : ℝ) ^ 2 := by
    have hhalf : (1 / 2 : ℝ) * t ≤ (s : ℝ) := by linarith
    have hsq := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ (1 / 2 : ℝ) * t) hhalf 2
    linarith [show ((1 / 2 : ℝ) * t) ^ 2 = (1 / 4 : ℝ) * t ^ 2 by ring]
  have hfrac : t ^ 2 / (32 * (r : ℝ) * (μ + t)) ≤ (s : ℝ) ^ 2 / (4 * (r : ℝ) * (M : ℝ)) := by
    rw [div_le_div_iff₀ hden_pos hden1_pos]
    have h1' : 4 * (r : ℝ) * (M : ℝ) ≤ 8 * (r : ℝ) * (μ + t) := by
      have hM_le_2 : (M : ℝ) ≤ 2 * (μ + t) := by linarith
      have hm := mul_le_mul_of_nonneg_left hM_le_2 (by linarith : (0 : ℝ) ≤ 4 * (r : ℝ))
      linarith
    have h2' : t ^ 2 * (4 * (r : ℝ) * (M : ℝ)) ≤ t ^ 2 * (8 * (r : ℝ) * (μ + t)) :=
      mul_le_mul_of_nonneg_left h1' (sq_nonneg t)
    have h3' : t ^ 2 * (8 * (r : ℝ) * (μ + t)) ≤ (s : ℝ) ^ 2 * (32 * (r : ℝ) * (μ + t)) := by
      have hm := mul_le_mul_of_nonneg_right hs_sq (le_of_lt hden_pos)
      linarith
    exact le_trans h2' h3'
  have hneg1 : -(s : ℝ) ^ 2 / (4 * (r : ℝ) * (M : ℝ)) = -((s : ℝ) ^ 2 / (4 * (r : ℝ) * (M : ℝ))) := by
    ring
  have hneg2 : -t ^ 2 / (32 * (r : ℝ) * (μ + t)) = -(t ^ 2 / (32 * (r : ℝ) * (μ + t))) := by ring
  linarith

theorem talagrand : TalagrandStatement := by
  intro V _ _ k r hk hr f hlip hcert t ht
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = mean f := ⟨mean f, rfl⟩
  rw [← hμ_def] at ht ⊢
  have hμ_nn : 0 ≤ μ := by rw [hμ_def]; exact mean_nonneg f
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have ht_ge30 : 30 ≤ t := by
    have : 0 ≤ Real.sqrt ((r : ℝ) * μ) := Real.sqrt_nonneg _
    linarith
  have ht_pos : 0 < t := by linarith
  obtain ⟨M, hM_le, hM_ge⟩ := exists_median hk f
  have hM_le_2μ : (M : ℝ) ≤ 2 * μ := by rw [hμ_def]; exact median_le_two_mean hk f hM_ge
  have hdiff_M : |μ - (M : ℝ)| ≤ 8 * (Real.sqrt ((r : ℝ) * (M : ℝ)) + (r : ℝ)) := by
    rw [hμ_def]; exact abs_mean_sub_median_le hk hr f hlip hcert hM_le hM_ge
  have hsqrt_M : Real.sqrt ((r : ℝ) * (M : ℝ)) ≤ (3 / 2 : ℝ) * Real.sqrt ((r : ℝ) * μ) := by
    have h1 : (r : ℝ) * (M : ℝ) ≤ (9 / 4 : ℝ) * ((r : ℝ) * μ) := by
      have : 0 ≤ (r : ℝ) * μ := by positivity
      have hm := mul_le_mul_of_nonneg_left hM_le_2μ (le_of_lt hr_pos)
      linarith
    calc
      Real.sqrt ((r : ℝ) * (M : ℝ)) ≤ Real.sqrt ((9 / 4 : ℝ) * ((r : ℝ) * μ)) :=
        Real.sqrt_le_sqrt h1
      _ = Real.sqrt (9 / 4 : ℝ) * Real.sqrt ((r : ℝ) * μ) := Real.sqrt_mul (by norm_num) _
      _ = (3 / 2 : ℝ) * Real.sqrt ((r : ℝ) * μ) := by
            have : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
              rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [this]
  have hdiff_t : |μ - (M : ℝ)| ≤ (2 / 5 : ℝ) * t := by
    have : 8 * (Real.sqrt ((r : ℝ) * (M : ℝ)) + (r : ℝ)) ≤
        12 * (Real.sqrt ((r : ℝ) * μ) + (r : ℝ)) := by linarith
    linarith
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ, s = Nat.ceil (t - |μ - (M : ℝ)|) := ⟨_, rfl⟩
  have hs_ge : (3 / 5 : ℝ) * t ≤ (s : ℝ) := by
    have h1 : t - |μ - (M : ℝ)| ≤ (s : ℝ) := hs_def ▸ Nat.le_ceil _
    linarith
  have hs_pos : 1 ≤ s := by
    have : (1 : ℝ) ≤ (s : ℝ) := by linarith
    exact_mod_cast this
  have hs_lt : (s : ℝ) < t + 1 := by
    have h1 : (s : ℝ) < (t - |μ - (M : ℝ)|) + 1 := hs_def ▸ Nat.ceil_lt_add_one (by linarith)
    have h2 : 0 ≤ |μ - (M : ℝ)| := abs_nonneg _
    linarith
  have hunion : prob (fun σ => t ≤ |(f σ : ℝ) - μ|) ≤
      prob (fun σ => t ≤ (f σ : ℝ) - μ) + prob (fun σ => t ≤ μ - (f σ : ℝ)) := by
    refine le_trans (prob_mono fun σ hσ => ?_) (prob_union_le _ _)
    rw [le_abs] at hσ
    rcases hσ with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hupper := talagrand_upper_tail hk hr f hlip hcert hμ_nn ht_ge30 hM_le hM_le_2μ
    hdiff_t hs_def hs_ge hs_pos hs_lt
  have hlower := talagrand_lower_tail hk hr f hlip hcert hμ_nn ht_pos hM_ge hM_le_2μ
    hdiff_t hs_def hs_ge hs_pos
  linarith

end MainTheorem

end ErdosFaberLovasz.Impl.Thm61.Molloy64.Talagrand
