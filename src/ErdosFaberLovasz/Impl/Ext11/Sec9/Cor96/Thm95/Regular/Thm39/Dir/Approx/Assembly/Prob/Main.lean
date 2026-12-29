import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux

/-!
# Finite Chernoff bounds and derandomisation (Proposition 3.1, Theorem 3.2)

We prove `ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.ProbToolsStatement`:
1. `ChernoffStatement` (Proposition 3.1 of Osthus–Staden): upper and lower
   Chernoff bounds for the binomial distribution on a finite product
   Bernoulli(`p`) space;
2. `DerandStatement` (Theorem 3.2 of Osthus–Staden): existence of a `0/1`-vector
   simultaneously avoiding all one-sided bad events when the sum of their
   Chernoff bounds is at most `1/2`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Prob.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux

section RealInequalities

/-- For `0 ≤ δ ≤ 1`, `δ^2 / 3 ≤ (1 + δ) * log (1 + δ) - δ`. -/
private lemma upper_chernoff_exponent {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ ^ 2 / 3 ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  -- First show `2 * x / (2 + x) ≤ log (1 + x)` for all `x ≥ 0` via monotonicity.
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - 2 * x / (2 + x)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx
      have hx1 : (1 : ℝ) + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
      have hx2 : (2 : ℝ) + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
      exact (((continuousAt_const.add continuousAt_id).log hx1).sub
        ((continuousAt_const.mul continuousAt_id).div
          (continuousAt_const.add continuousAt_id) hx2)).continuousWithinAt
    · intro x hx
      have hx' : 0 < x := by simpa [interior_Ici] using hx
      have hx1 : (1 : ℝ) + x ≠ 0 := by linarith
      have hx2 : (2 : ℝ) + x ≠ 0 := by linarith
      exact (((hasDerivAt_id x).const_add 1).log hx1 |>.sub
        (((hasDerivAt_id x).const_mul 2).div ((hasDerivAt_id x).const_add 2) hx2)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 < x := by simpa [interior_Ici] using hx
      have hx1 : (1 : ℝ) + x ≠ 0 := by linarith
      have hx2 : (2 : ℝ) + x ≠ 0 := by linarith
      have hd : HasDerivAt f (1 / (1 + x) - (2 * (2 + x) - 2 * x * 1) / (2 + x) ^ 2) x := by
        have h1 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
          simpa using ((hasDerivAt_id x).const_add 1).log hx1
        have h2 : HasDerivAt (fun t => 2 * t / (2 + t))
            ((2 * (2 + x) - 2 * x * 1) / (2 + x) ^ 2) x := by
          simpa using ((hasDerivAt_id x).const_mul 2).div ((hasDerivAt_id x).const_add 2) hx2
        exact h1.sub h2
      rw [hd.deriv]
      have hpos : 0 < (1 + x) * (2 + x) ^ 2 := by positivity
      have heq : 1 / (1 + x) - (2 * (2 + x) - 2 * x * 1) / (2 + x) ^ 2 =
          x ^ 2 / ((1 + x) * (2 + x) ^ 2) := by
        field_simp
        ring
      rw [heq]
      positivity
  have h0 : f 0 ≤ f δ := hf_mono (Set.left_mem_Ici) hδ0 hδ0
  have hf0 : f 0 = 0 := by simp [f]
  have hlog : 2 * δ / (2 + δ) ≤ Real.log (1 + δ) := by
    dsimp only [f] at h0 hf0
    linarith
  have h1 : (1 + δ) * (2 * δ / (2 + δ)) ≤ (1 + δ) * Real.log (1 + δ) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have h2 : δ ^ 2 / 3 ≤ (1 + δ) * (2 * δ / (2 + δ)) - δ := by
    have h2pos : (0 : ℝ) < 2 + δ := by linarith
    have heq : (1 + δ) * (2 * δ / (2 + δ)) - δ = δ ^ 2 / (2 + δ) := by
      field_simp
      ring
    rw [heq]
    have hle : 2 + δ ≤ 3 := by linarith
    exact div_le_div_of_nonneg_left (sq_nonneg δ) h2pos hle
  linarith

/-- For `0 ≤ δ < 1`, `δ^2 / 3 ≤ (1 - δ) * log (1 - δ) + δ`. -/
private lemma lower_chernoff_exponent {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    δ ^ 2 / 3 ≤ (1 - δ) * Real.log (1 - δ) + δ := by
  let g : ℝ → ℝ := fun x => (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2
  have hg_mono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro x hx
      have hx1 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
      exact ((((continuousAt_const.sub continuousAt_id).mul
        ((continuousAt_const.sub continuousAt_id).log hx1)).add continuousAt_id).sub
        ((continuousAt_id.pow 2).div_const 2)).continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ico] using hx
      have hx1 : (1 : ℝ) - x ≠ 0 := by linarith [hx'.2]
      have hd1 : HasDerivAt (fun t => 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have hd2 : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - x)) x :=
        hd1.log hx1
      have hd3 := ((hd1.mul hd2).add (hasDerivAt_id x)).sub
        (((hasDerivAt_pow 2 x).div_const 2))
      exact hd3.differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ico] using hx
      have hx1_pos : (0 : ℝ) < 1 - x := by linarith [hx'.2]
      have hx1 : (1 : ℝ) - x ≠ 0 := ne_of_gt hx1_pos
      have hd1 : HasDerivAt (fun t => 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have hd2 : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - x)) x :=
        hd1.log hx1
      have hd3 : HasDerivAt g
          ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x)) + 1 - 2 * x ^ (2 - 1) / 2) x :=
        ((hd1.mul hd2).add (hasDerivAt_id x)).sub ((hasDerivAt_pow 2 x).div_const 2)
      rw [hd3.deriv]
      have hsimp : (-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x)) + 1 -
          2 * x ^ (2 - 1) / 2 = -Real.log (1 - x) - x := by
        field_simp
        ring
      rw [hsimp]
      have hlog := Real.log_le_sub_one_of_pos hx1_pos
      linarith
  have h0 : g 0 ≤ g δ := hg_mono ⟨le_rfl, by norm_num⟩ ⟨hδ0, hδ1⟩ hδ0
  have hg0 : g 0 = 0 := by simp [g]
  dsimp only [g] at h0 hg0
  have hsq : δ ^ 2 / 3 ≤ δ ^ 2 / 2 := by nlinarith [sq_nonneg δ]
  linarith

end RealInequalities

section ProductBernoulli

private lemma bernWeight_nonneg {α : Type*} [Fintype α] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : α → Bool) :
    0 ≤ bernWeight p ω := by
  unfold bernWeight
  refine Finset.prod_nonneg (fun a _ => ?_)
  cases ω a <;> simp <;> linarith

private lemma sum_bernWeight_eq_one {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ ω : α → Bool, bernWeight p ω = 1 := by
  unfold bernWeight
  rw [← Fintype.prod_sum (fun (_ : α) (b : Bool) => if b = true then p else 1 - p)]
  have h1 : ∀ _a : α, (∑ b : Bool, if b = true then p else 1 - p) = 1 := by
    intro _
    simp [Fintype.sum_bool]
  simp [h1]

private lemma exp_mul_onesCard {α : Type*} [Fintype α] (t : ℝ) (ω : α → Bool) :
    Real.exp (t * (onesCard ω : ℝ)) =
      ∏ a : α, if ω a = true then Real.exp t else 1 := by
  have hones : (onesCard ω : ℝ) = ∑ a : α, if ω a = true then (1 : ℝ) else 0 := by
    unfold onesCard
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs <;> simp
  rw [hones, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  split_ifs <;> simp

private lemma sum_bernWeight_mul_exp {α : Type*} [Fintype α] [DecidableEq α] (p t : ℝ) :
    ∑ ω : α → Bool, bernWeight p ω * Real.exp (t * (onesCard ω : ℝ)) =
      (1 - p + p * Real.exp t) ^ Fintype.card α := by
  have hterm : ∀ ω : α → Bool,
      bernWeight p ω * Real.exp (t * (onesCard ω : ℝ)) =
        ∏ a : α, if ω a = true then p * Real.exp t else 1 - p := by
    intro ω
    rw [exp_mul_onesCard, bernWeight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun a _ => ?_)
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : α) (b : Bool) => if b = true then p * Real.exp t else 1 - p)]
  have h1 : (∑ b : Bool, if b = true then p * Real.exp t else 1 - p) = 1 - p + p * Real.exp t := by
    simp [Fintype.sum_bool, add_comm]
  simp only [h1, Finset.prod_const, Finset.card_univ]

private lemma bernEvent_le_sum_bernEvent {α : Type*} [Fintype α] {m : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : Fin m → (α → Bool) → Prop) :
    bernEvent p (fun ω => ∃ i : Fin m, E i ω) ≤
      ∑ i : Fin m, bernEvent p (E i) := by
  classical
  unfold bernEvent
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  split_ifs with h
  · rcases h with ⟨i0, hi0⟩
    have hmem : i0 ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i0
    have hle : (if E i0 ω then bernWeight p ω else 0) ≤
        ∑ i : Fin m, if E i ω then bernWeight p ω else 0 := by
      refine Finset.single_le_sum (f := fun i => if E i ω then bernWeight p ω else 0)
        (fun i _ => ?_) hmem
      dsimp only
      split_ifs
      · exact bernWeight_nonneg hp0 hp1 ω
      · exact le_rfl
    simpa [hi0] using hle
  · refine Finset.sum_nonneg (fun i _ => ?_)
    split_ifs
    · exact bernWeight_nonneg hp0 hp1 ω
    · exact le_rfl

private lemma bernEvent_restrict {N : ℕ} (p : ℝ) (Q : Fin N → Prop) [DecidablePred Q]
    (E : ({j : Fin N // Q j} → Bool) → Prop) :
    bernEvent p (fun x : Fin N → Bool => E (fun j => x j.1)) = bernEvent p E := by
  classical
  unfold bernEvent
  let e1 : ({j : Fin N // Q j} ⊕ {j : Fin N // ¬ Q j}) ≃ Fin N := Equiv.sumCompl Q
  let e2 : (Fin N → Bool) ≃ (({j : Fin N // Q j} → Bool) × ({j : Fin N // ¬ Q j} → Bool)) :=
    (Equiv.arrowCongr e1.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  dsimp only
  trans (∑ yz : ({j : Fin N // Q j} → Bool) × ({j : Fin N // ¬ Q j} → Bool),
      if E (fun j => (e2.symm yz) j.1) then bernWeight p (e2.symm yz) else 0)
  · convert Fintype.sum_equiv e2
      (fun ω : Fin N → Bool => if E (fun j => ω j.1) then bernWeight p ω else 0)
      (fun yz : ({j : Fin N // Q j} → Bool) × ({j : Fin N // ¬ Q j} → Bool) =>
        if E (fun j => (e2.symm yz) j.1) then bernWeight p (e2.symm yz) else 0)
      (fun ω => by simp)
  rw [Fintype.sum_prod_type]
  have hinner : ∀ y : {j : Fin N // Q j} → Bool,
      (∑ z : {j : Fin N // ¬ Q j} → Bool,
        if E (fun j => (e2.symm (y, z)) j.1) then bernWeight p (e2.symm (y, z)) else 0) =
      if E y then bernWeight p y else 0 := by
    intro y
    have heval : ∀ (z : {j : Fin N // ¬ Q j} → Bool) (j : {j : Fin N // Q j}),
        e2.symm (y, z) j.1 = y j := by
      intro z j
      simp [e2, e1, Equiv.sumCompl, Equiv.sumArrowEquivProdArrow, j.2]
    have hweight : ∀ z : {j : Fin N // ¬ Q j} → Bool,
        bernWeight p (e2.symm (y, z)) = bernWeight p y * bernWeight p z := by
      intro z
      unfold bernWeight
      rw [← Equiv.prod_comp e1]
      rw [Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl (fun j _ => ?_)
        simp [e2, e1, Equiv.sumCompl, Equiv.sumArrowEquivProdArrow, j.2]
      · refine Finset.prod_congr rfl (fun j _ => ?_)
        simp [e2, e1, Equiv.sumCompl, Equiv.sumArrowEquivProdArrow, j.2]
    simp_rw [heval, hweight]
    split_ifs with hE
    · have hsum_z : ∑ z : {j : Fin N // ¬ Q j} → Bool, bernWeight p z = 1 := by
        convert sum_bernWeight_eq_one p
      rw [← Finset.mul_sum, hsum_z, mul_one]
    · simp
  simp_rw [hinner]
  convert rfl

end ProductBernoulli

private theorem chernoff : ChernoffStatement := by
  intro α _ p δ hp0 hp1 hδ0 hδ1
  classical
  set μ : ℝ := p * (Fintype.card α : ℝ)
  have hμ0 : 0 ≤ μ := mul_nonneg hp0 (Nat.cast_nonneg _)
  constructor
  · -- Upper tail: P(X ≥ (1 + δ) μ) ≤ exp(-(δ^2/3) μ)
    set t : ℝ := Real.log (1 + δ)
    have ht_pos : 0 < t := Real.log_pos (by linarith)
    have hexpt : Real.exp t = 1 + δ := Real.exp_log (by linarith)
    have hmarkov :
        Real.exp (t * ((1 + δ) * μ)) *
          bernEvent p (fun ω : α → Bool => (1 + δ) * μ ≤ (onesCard ω : ℝ)) ≤
        ∑ ω : α → Bool, bernWeight p ω * Real.exp (t * (onesCard ω : ℝ)) := by
      unfold bernEvent
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun ω _ => ?_)
      have hw : 0 ≤ bernWeight p ω := bernWeight_nonneg hp0 hp1 ω
      split_ifs with h
      · rw [mul_comm (Real.exp _)]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (le_of_lt ht_pos))) hw
      · rw [mul_zero]
        exact mul_nonneg hw (le_of_lt (Real.exp_pos _))
    rw [sum_bernWeight_mul_exp (α := α), hexpt] at hmarkov
    have hbase : 1 - p + p * (1 + δ) = 1 + p * δ := by ring
    rw [hbase] at hmarkov
    have hpow : (1 + p * δ) ^ Fintype.card α ≤ Real.exp (δ * μ) := by
      have h1 : 1 + p * δ ≤ Real.exp (p * δ) := by linarith [Real.add_one_le_exp (p * δ)]
      have h2 : (1 + p * δ) ^ Fintype.card α ≤ (Real.exp (p * δ)) ^ Fintype.card α :=
        pow_le_pow_left₀ (by nlinarith) h1 _
      rw [← Real.exp_nat_mul] at h2
      have h3 : (Fintype.card α : ℝ) * (p * δ) = δ * μ := by dsimp only [μ]; ring
      rwa [h3] at h2
    have hle1 : Real.exp (t * ((1 + δ) * μ)) *
        bernEvent p (fun ω : α → Bool => (1 + δ) * μ ≤ (onesCard ω : ℝ)) ≤
        Real.exp (δ * μ) := le_trans hmarkov hpow
    have hle2 : bernEvent p (fun ω : α → Bool => (1 + δ) * μ ≤ (onesCard ω : ℝ)) ≤
        Real.exp (δ * μ - t * ((1 + δ) * μ)) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
      linarith
    refine le_trans hle2 (Real.exp_le_exp.mpr ?_)
    have hexp_bound := upper_chernoff_exponent (le_of_lt hδ0) (le_of_lt hδ1)
    have hmul : (δ ^ 2 / 3) * μ ≤ ((1 + δ) * t - δ) * μ :=
      mul_le_mul_of_nonneg_right hexp_bound hμ0
    linarith
  · -- Lower tail: P(X ≤ (1 - δ) μ) ≤ exp(-(δ^2/3) μ)
    set t : ℝ := -Real.log (1 - δ)
    have h1mδ_pos : 0 < 1 - δ := by linarith
    have ht_pos : 0 < t := by
      dsimp only [t]
      have hlog_neg : Real.log (1 - δ) < 0 := Real.log_neg h1mδ_pos (by linarith)
      linarith
    have hexpmt : Real.exp (-t) = 1 - δ := by
      dsimp only [t]
      rw [neg_neg, Real.exp_log h1mδ_pos]
    have hmarkov :
        Real.exp ((-t) * ((1 - δ) * μ)) *
          bernEvent p (fun ω : α → Bool => (onesCard ω : ℝ) ≤ (1 - δ) * μ) ≤
        ∑ ω : α → Bool, bernWeight p ω * Real.exp ((-t) * (onesCard ω : ℝ)) := by
      unfold bernEvent
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun ω _ => ?_)
      have hw : 0 ≤ bernWeight p ω := bernWeight_nonneg hp0 hp1 ω
      split_ifs with h
      · rw [mul_comm (Real.exp _)]
        have hle : (-t) * ((1 - δ) * μ) ≤ (-t) * (onesCard ω : ℝ) := by
          have := mul_le_mul_of_nonneg_left h (le_of_lt ht_pos)
          linarith
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hw
      · rw [mul_zero]
        exact mul_nonneg hw (le_of_lt (Real.exp_pos _))
    rw [sum_bernWeight_mul_exp (α := α), hexpmt] at hmarkov
    have hbase : 1 - p + p * (1 - δ) = 1 - p * δ := by ring
    rw [hbase] at hmarkov
    have hpow : (1 - p * δ) ^ Fintype.card α ≤ Real.exp (-δ * μ) := by
      have h1 : 1 - p * δ ≤ Real.exp (-(p * δ)) := by linarith [Real.add_one_le_exp (-(p * δ))]
      have hnonneg : 0 ≤ 1 - p * δ := by nlinarith
      have h2 : (1 - p * δ) ^ Fintype.card α ≤ (Real.exp (-(p * δ))) ^ Fintype.card α :=
        pow_le_pow_left₀ hnonneg h1 _
      rw [← Real.exp_nat_mul] at h2
      have h3 : (Fintype.card α : ℝ) * (-(p * δ)) = -δ * μ := by dsimp only [μ]; ring
      rwa [h3] at h2
    have hle1 : Real.exp ((-t) * ((1 - δ) * μ)) *
        bernEvent p (fun ω : α → Bool => (onesCard ω : ℝ) ≤ (1 - δ) * μ) ≤
        Real.exp (-δ * μ) := le_trans hmarkov hpow
    have hle2 : bernEvent p (fun ω : α → Bool => (onesCard ω : ℝ) ≤ (1 - δ) * μ) ≤
        Real.exp (-δ * μ - (-t) * ((1 - δ) * μ)) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
      linarith
    refine le_trans hle2 (Real.exp_le_exp.mpr ?_)
    have hexp_bound := lower_chernoff_exponent (le_of_lt hδ0) hδ1
    have hmul : (δ ^ 2 / 3) * μ ≤ ((1 - δ) * Real.log (1 - δ) + δ) * μ :=
      mul_le_mul_of_nonneg_right hexp_bound hμ0
    have hteq : (-t) * ((1 - δ) * μ) = (1 - δ) * Real.log (1 - δ) * μ := by
      dsimp only [t]
      ring
    linarith

private theorem derand : DerandStatement := by
  intro N m p β dir w hp0 hp1 hβ hsum
  classical
  -- Define the bad event for each constraint i : Fin m
  let bad : Fin m → (Fin N → Bool) → Prop := fun i x =>
    let W : ℝ := p * ((Finset.univ.filter (fun j : Fin N => w i j = true)).card : ℝ)
    let φ : ℝ := ((Finset.univ.filter (fun j : Fin N => w i j = true ∧ x j = true)).card : ℝ)
    if dir i = true then (1 + β i) * W ≤ φ else φ ≤ (1 - β i) * W
  -- Bound each bad event using `bernEvent_restrict` and `chernoff`
  have hbad_le : ∀ i : Fin m,
      bernEvent p (bad i) ≤
        Real.exp (-((β i) ^ 2 / 3) *
          (p * ((Finset.univ.filter (fun j : Fin N => w i j = true)).card : ℝ))) := by
    intro i
    let Q : Fin N → Prop := fun j => w i j = true
    let αi := {j : Fin N // Q j}
    have hcard_αi : Fintype.card αi = (Finset.univ.filter (fun j : Fin N => w i j = true)).card := by
      simpa [αi, Q] using Fintype.card_subtype (fun j : Fin N => w i j = true)
    have hones_eq : ∀ x : Fin N → Bool,
        onesCard (fun j : αi => x j.1) =
          (Finset.univ.filter (fun j : Fin N => w i j = true ∧ x j = true)).card := by
      intro x
      unfold onesCard
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨j.2, hj⟩
      · intro j1 _ j2 _ hEq
        exact Subtype.ext hEq
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j, hj.1⟩, by simp [hj.2], rfl⟩
    let Ei : (αi → Bool) → Prop := fun y =>
      if dir i = true then
        (1 + β i) * (p * (Fintype.card αi : ℝ)) ≤ (onesCard y : ℝ)
      else
        (onesCard y : ℝ) ≤ (1 - β i) * (p * (Fintype.card αi : ℝ))
    have hbad_eq : bad i = fun x : Fin N → Bool => Ei (fun j => x j.1) := by
      funext x
      simp only [bad, Ei, hcard_αi, hones_eq]
    rw [hbad_eq, bernEvent_restrict p Q Ei]
    have hch := chernoff (α := αi) p (β i) hp0 hp1 (hβ i).1 (hβ i).2
    rw [← hcard_αi]
    cases hdir : dir i
    · simpa [Ei, hdir] using hch.2
    · simpa [Ei, hdir] using hch.1
  have hunion : bernEvent p (fun x : Fin N → Bool => ∃ i : Fin m, bad i x) ≤ 1 / 2 := by
    calc bernEvent p (fun x : Fin N → Bool => ∃ i : Fin m, bad i x)
        ≤ ∑ i : Fin m, bernEvent p (bad i) := bernEvent_le_sum_bernEvent hp0 hp1 bad
      _ ≤ ∑ i : Fin m,
            Real.exp (-((β i) ^ 2 / 3) *
              (p * ((Finset.univ.filter (fun j : Fin N => w i j = true)).card : ℝ))) :=
          Finset.sum_le_sum (fun i _ => hbad_le i)
      _ ≤ 1 / 2 := hsum
  -- If every x satisfied ∃ i, bad i x, then bernEvent would equal 1, contradicting ≤ 1/2
  have hexists : ∃ x : Fin N → Bool, ∀ i : Fin m, ¬ bad i x := by
    by_contra hall
    push_neg at hall
    have hfull : bernEvent p (fun x : Fin N → Bool => ∃ i : Fin m, bad i x) = 1 := by
      unfold bernEvent
      simp only [hall, ↓reduceIte]
      convert sum_bernWeight_eq_one p
    linarith
  rcases hexists with ⟨x, hx⟩
  refine ⟨x, fun i => ?_⟩
  have hni := hx i
  dsimp only [bad] at hni
  cases hdir : dir i
  · rw [hdir] at hni
    simp only [Bool.false_eq_true, ↓reduceIte, not_le] at hni
    exact Or.inr ⟨rfl, hni⟩
  · rw [hdir] at hni
    simp only [↓reduceIte, not_le] at hni
    exact Or.inl ⟨rfl, hni⟩

theorem prob_tools : ProbToolsStatement :=
  ⟨chernoff, derand⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Prob.Main
