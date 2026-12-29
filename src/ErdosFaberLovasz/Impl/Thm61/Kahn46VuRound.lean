import Mathlib
import ErdosFaberLovasz.Specs.Kahn46VuAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuFinish

/-!
# Vu colouring: uniform iterative rounds (Lemma 5.1)

Proves `ErdosFaberLovasz.Specs.Kahn46VuAux.Vu.Revised.ColoringRoundTheorem`
following Bradshaw--Methuku (Apache-2.0 reference `methuku-git-hub/vu-list-coloring`,
commit `8a54f935dfd47a17174ca3002a8373bd3ff49cc5`), combined with
`Kahn46VuFinish.finish_state` to bridge the per-round clock `exp (-b*p*j)`.
-/

set_option maxHeartbeats 1200000

namespace ErdosFaberLovasz.Specs.Kahn46VuAux.Vu
open Finset


-- === Bernstein ===

/-- The one-sided exponential estimate used in the proof of Lemma 2.2.
The rational function majorizing exp has logarithmic comparison with
derivative of the sign of x³, on the whole interval x < 3. -/
theorem bernstein_exp_bound (x M : ℝ) (hx : x ≤ M) (hM : M < 3) :
    Real.exp x ≤ 1+x+x^2/(2*(1-M/3)) := by
  let f (u : ℝ) := ((u^2+4*u+6)/(6-2*u))*Real.exp (-u)
  have derivF (u : ℝ) (hu : u < 3) :
      HasDerivAt f (2*u^3*Real.exp (-u)/(6-2*u)^2) u := by
    have hden : (6:ℝ)-2*u ≠ 0 := by linarith
    have hX := hasDerivAt_id u
    have hnum := (((hX.pow 2).add (hX.const_mul 4)).add_const 6)
    have hden' := (hasDerivAt_const u (6:ℝ)).sub (hX.const_mul 2)
    have hraw := (hnum.div hden' hden).mul hX.neg.exp
    convert hraw using 1
    dsimp; field_simp; ring
  have hmin : f 0 ≤ f x := by
    by_cases hl : 0 ≤ x
    · let S := Set.Icc (0:ℝ) x
      have du (u : ℝ) (hu : u ∈ S) := derivF u (hu.2.trans_lt (hx.trans_lt hM))
      have hm : MonotoneOn f S := monotoneOn_of_deriv_nonneg (convex_Icc ..)
        (fun u hu => (du u hu).continuousAt.continuousWithinAt)
        (fun u hu => (du u (interior_subset hu)).differentiableAt.differentiableWithinAt) (by
          intro u hu
          have h := interior_subset hu
          rw [(du u h).deriv]
          have hnon : 0 ≤ u := h.1
          positivity)
      exact hm ⟨le_rfl,hl⟩ ⟨hl,le_rfl⟩ hl
    · have hl' := le_of_not_ge hl
      let S := Set.Icc x (0:ℝ)
      have du (u : ℝ) (hu : u ∈ S) := derivF u (hu.2.trans_lt (by norm_num))
      have hm : AntitoneOn f S := antitoneOn_of_deriv_nonpos (convex_Icc ..)
        (fun u hu => (du u hu).continuousAt.continuousWithinAt)
        (fun u hu => (du u (interior_subset hu)).differentiableAt.differentiableWithinAt) (by
          intro u hu
          have h := interior_subset hu
          rw [(du u h).deriv]
          have hn : u^3 ≤ 0 := by nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) h.2]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hn) (Real.exp_pos _).le) (sq_nonneg _))
      exact hm ⟨le_rfl,hl'⟩ ⟨hl',le_rfl⟩ hl'
  have hden : 0 < 6-2*x := by linarith
  have hcmp : Real.exp x ≤ (x^2+4*x+6)/(6-2*x) := by
    have h0 : f 0 = 1 := by norm_num [f]
    rw [h0] at hmin
    have haux : 1 ≤ ((x^2+4*x+6)/(6-2*x))/Real.exp x := by
      simpa only [f,Real.exp_neg,div_eq_mul_inv] using hmin
    simpa using (le_div_iff₀ (Real.exp_pos x)).mp haux
  calc
    _ ≤ _ := hcmp
    _ = 1+x+x^2/(2*(1-x/3)) := by
      rw [show 2*(1-x/3) = (6-2*x)/3 by ring,div_div_eq_mul_div]
      rw [add_div' _ _ _ hden.ne']; congr 1; ring
    _ ≤ _ := add_le_add_left (div_le_div_of_nonneg_left (sq_nonneg x) (by linarith : 0 < 2*(1-M/3)) (by linarith : 2*(1-M/3) ≤ 2*(1-x/3))) _

-- === FiniteLaw ===
namespace FiniteLaw
variable {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω)


@[simp] theorem mean_const (c : ℝ) : p.mean (fun _ => c) = c := by simp [mean,←sum_mul,p.total]
theorem mean_add (f g : Ω → ℝ) : p.mean (fun u => f u + g u) = p.mean f+p.mean g := by simp [mean,mul_add,sum_add_distrib]
theorem mean_sub (f g : Ω → ℝ) : p.mean (fun u => f u - g u) = p.mean f-p.mean g := by simp [mean,mul_sub,sum_sub_distrib]
theorem mean_smul (a : ℝ) (f : Ω → ℝ) : p.mean (fun u => a*f u) = a*p.mean f := by simp [mean,mul_left_comm,mul_sum]
theorem mean_mono {f g : Ω → ℝ} (h : ∀ u, f u ≤ g u) : p.mean f ≤ p.mean g :=
  sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (p.nonneg u)
theorem mean_nonneg (f : Ω → ℝ) (h : ∀ u, 0 ≤ f u) : 0 ≤ p.mean f :=
  sum_nonneg fun u _ => mul_nonneg (p.nonneg u) (h u)

/-- A one-step centered exponential bound for a gain depending on one
coordinate. A fixed baseline h₀ may be subtracted before taking the second
moment, retaining a bound in terms of the added set alone. -/
theorem mean_exp_gain (h w : Ω → ℝ) (h₀ M θ : ℝ) (hθ : 0 ≤ θ) (hθM : θ*M < 3)
    (hb : ∀ u, h₀ ≤ h u ∧ h u-h₀ ≤ w u) (hm : p.mean w ≤ M) :
    p.mean (fun u => Real.exp (θ*(p.mean h-h u))) ≤
      Real.exp ((θ^2/(2*(1-θ*M/3)))*p.mean (fun u => w u^2)) := by
  let v u := h u-h₀
  let z u := p.mean h-h u
  let c := θ^2/(2*(1-θ*M/3))
  have hden : 0 < 2*(1-θ*M/3) := by linarith
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) hden.le
  have hv : p.mean v = p.mean h-h₀ := by simp only [v,mean_sub,mean_const]
  have hz0 : p.mean z = 0 := by simp only [z,mean_sub,mean_const,sub_self]
  have hu (u : Ω) : z u ≤ M := by
    have hh := (p.mean_mono (fun j => (hb j).2)).trans hm
    change p.mean v ≤ M at hh
    dsimp only [z]; linarith [hb u]
  have hzvar : p.mean (fun u => z u^2) ≤ p.mean (fun u => w u^2) := by
    have hrewrite : (fun u => z u^2) = fun u => v u^2-(2*p.mean v)*v u+(p.mean v)^2 := by
      funext u; rw [hv]; dsimp [v,z]; ring
    rw [hrewrite,mean_add,mean_sub,mean_smul,mean_const]
    have hvm := p.mean_mono (fun u => pow_le_pow_left₀ (sub_nonneg.mpr (hb u).1) (hb u).2 2)
    change p.mean (fun u => v u^2) ≤ _ at hvm
    nlinarith [sq_nonneg (p.mean v)]
  have hpoint (u : Ω) : Real.exp (θ*z u) ≤ 1+θ*z u+c*z u^2 := by
    apply (bernstein_exp_bound (θ*z u) (θ*M) (mul_le_mul_of_nonneg_left (hu u) hθ) hθM).trans_eq
    dsimp only [c]; ring
  apply (p.mean_mono hpoint).trans
  rw [mean_add,mean_add,mean_smul,mean_const,mean_smul,hz0,mul_zero,add_zero]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hzvar hc) 1).trans (by simpa [add_comm] using Real.add_one_le_exp (c*p.mean (fun u => w u^2)))
end FiniteLaw

-- === Coverage ===
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expectation over independent random subsets of V. The list keeps their
individual laws in exposure order. U is the set already covered. -/
noncomputable def coverageAverage :
    List (FiniteLaw (Finset V)) → (Finset V → ℝ) → Finset V → ℝ
  | [], f, U => f U
  | p :: tail, f, U => p.mean fun S => coverageAverage tail f (U ∪ S)

noncomputable def setWeight (w : V → ℝ) (s : Finset V) : ℝ := ∑ x ∈ s, w x

theorem gain_bounds (ps : List (FiniteLaw (Finset V))) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (U S : Finset V) :
    coverageAverage ps (setWeight w) U ≤ coverageAverage ps (setWeight w) (U ∪ S) ∧
    coverageAverage ps (setWeight w) (U ∪ S) - coverageAverage ps (setWeight w) U ≤ setWeight w S := by
  induction ps generalizing U with
  | nil =>
    dsimp only [coverageAverage,setWeight]
    exact ⟨sum_le_sum_of_subset_of_nonneg subset_union_left (fun x _ _ => hw x),
      by linarith only [sum_union_inter (s₁ := U) (s₂ := S) (f := w),sum_nonneg (s := U ∩ S) (fun x _ => hw x)]⟩
  | cons p tail ih =>
    have h (X : Finset V) := ih (U ∪ X)
    simp only [coverageAverage]
    have he (X : Finset V) : (U ∪ S) ∪ X = (U ∪ X) ∪ S := by ac_rfl
    simp_rw [he]
    refine ⟨p.mean_mono (fun X => (h X).1),?_⟩
    rw [← p.mean_sub,← p.mean_const (setWeight w S)]
    exact p.mean_mono (fun X => (h X).2)

theorem coverage_mono (ps : List (FiniteLaw (Finset V))) {f g : Finset V → ℝ}
    (h : ∀ S, f S ≤ g S) (U : Finset V) : coverageAverage ps f U ≤ coverageAverage ps g U := by
  induction ps generalizing U with
  | nil => exact h U
  | cons p _ ih => exact p.mean_mono (fun S => ih (U ∪ S))

theorem coverage_smul (ps : List (FiniteLaw (Finset V))) (c : ℝ) (f : Finset V → ℝ)
    (U : Finset V) : coverageAverage ps (fun S => c*f S) U = c*coverageAverage ps f U := by
  induction ps generalizing U with
  | nil => rfl
  | cons p tail ih => simp only [coverageAverage,ih,FiniteLaw.mean_smul]

/-- Bernstein exponential-moment bound for the weight of an independent union,
including arbitrary already covered vertices and arbitrary overlap between
different random sets. -/
theorem independent_union_mgf (ps : List (FiniteLaw (Finset V))) (w : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (θ M : ℝ) (hθ : 0 ≤ θ) (hθM : θ*M < 3)
    (hmean : ∀ p ∈ ps, p.mean (setWeight w) ≤ M) (U : Finset V) :
    let W := setWeight w
    let variance := (ps.map fun p => p.mean (fun S => W S^2)).sum
    coverageAverage ps (fun S => Real.exp (-θ*W S)) U ≤
      Real.exp (-θ*coverageAverage ps W U + θ^2/(2*(1-θ*M/3))*variance) := by
  let W := setWeight w
  let c := θ^2/(2*(1-θ*M/3))
  induction ps generalizing U with
  | nil => simp [coverageAverage]
  | cons p tail ih =>
    let v := (tail.map fun p => p.mean fun S => W S^2).sum
    let h (S : Finset V) := coverageAverage tail W (U ∪ S)
    have ha (S : Finset V) := ih (fun q hq => hmean q (List.mem_cons_of_mem _ hq)) (U ∪ S)
    have hb := p.mean_exp_gain h W (coverageAverage tail W U) M θ hθ hθM
      (fun S => gain_bounds tail w hw U S) (hmean p (List.mem_cons_self ..))
    change p.mean (fun S => coverageAverage tail (fun X => Real.exp (-θ*W X)) (U ∪ S)) ≤
      Real.exp (-θ*p.mean h + c*(p.mean (fun S => W S^2)+v))
    apply (p.mean_mono ha).trans
    have he (S : Finset V) : Real.exp (-θ*h S+c*v) =
        Real.exp (-θ*p.mean h+c*v)*Real.exp (θ*(p.mean h-h S)) := by rw [← Real.exp_add]; congr 1; ring
    change p.mean (fun S => Real.exp (-θ*h S+c*v)) ≤ _
    simp_rw [he]
    rw [FiniteLaw.mean_smul]
    exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; dsimp only [c]; congr 1; ring)

/-- Lemma 2.2, the stated lower tail with its denominator 2(V+Mu/3).
The finite laws specify the joint law by independent sampling. -/
theorem independent_union_lower_tail_of_bound (ps : List (FiniteLaw (Finset V))) (w : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (M u v : ℝ) (hM : 0 ≤ M) (hu : 0 < u)
    (hmean : ∀ p ∈ ps, p.mean (setWeight w) ≤ M) :
    let W := setWeight w
    (ps.map fun p => p.mean (fun S => W S^2)).sum ≤ v → 0 < v → coverageAverage ps (fun S => if W S ≤ coverageAverage ps W ∅ - u then 1 else 0) ∅ ≤
      Real.exp (-u^2/(2*(v+M*u/3))) := by
  intro W hvar hv
  let m := coverageAverage ps W ∅
  let a := v+M*u/3
  have ha : 0 < a := by dsimp [a]; positivity
  let θ := u/a
  have hθ : 0 < θ := div_pos hu ha
  have hθM : θ*M < 3 := by
    dsimp [θ]; rw [div_mul_eq_mul_div,div_lt_iff₀ ha]; dsimp [a]; linarith
  let c := θ^2/(2*(1-θ*M/3))
  have hh := independent_union_mgf ps w hw θ M hθ.le hθM hmean ∅
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) (by linarith)
  have hmgf : coverageAverage ps (fun S => Real.exp (-θ*W S)) ∅ ≤ Real.exp (-θ*m+c*v) :=
    hh.trans (Real.exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_left hvar hc) _))
  have hmark (S : Finset V) : (if W S ≤ m-u then (1:ℝ) else 0) ≤
      Real.exp (θ*(m-u))*Real.exp (-θ*W S) := by
    rw [← Real.exp_add]
    split
    next h => apply Real.one_le_exp_iff.mpr; nlinarith [mul_nonneg hθ.le (sub_nonneg.mpr h)]
    next => exact (Real.exp_pos _).le
  apply (coverage_mono ps hmark ∅).trans
  rw [coverage_smul]
  apply (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add]
  congr 1
  have hden : 1-θ*M/3 = v/a := by dsimp [θ]; field_simp [ha.ne']; dsimp [a]; ring
  dsimp only [c]; rw [hden]
  change θ*(m-u)+(-θ*m+θ^2/(2*(v/a))*v) = -u^2/(2*a)
  dsimp only [θ]; field_simp [ha.ne',hv.ne']; ring
/-- Lemma 2.2, the stated lower tail with its denominator 2(V+Mu/3).
The finite laws specify the joint law by independent sampling. -/
theorem independent_union_lower_tail (ps : List (FiniteLaw (Finset V))) (w : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (M u : ℝ) (hM : 0 ≤ M) (hu : 0 < u)
    (hmean : ∀ p ∈ ps, p.mean (setWeight w) ≤ M) :
    let W := setWeight w
    let v := (ps.map fun p => p.mean (fun S => W S^2)).sum
    0 < v → coverageAverage ps (fun S => if W S ≤ coverageAverage ps W ∅ - u then 1 else 0) ∅ ≤
      Real.exp (-u^2/(2*(v+M*u/3))) := by
  intro W v hv
  exact independent_union_lower_tail_of_bound ps w hw M u v hM hu hmean le_rfl hv

/-- Zero-second-moment case of Lemma 2.2. The probability of zero covered
weight is exactly one; arbitrary zero-mass subsets may have positive weight. -/
theorem independent_union_zero (ps : List (FiniteLaw (Finset V))) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hv : (ps.map fun p => p.mean (fun S => setWeight w S^2)).sum = 0) :
    coverageAverage ps (fun S => if setWeight w S = 0 then 1 else 0) ∅ = 1 := by
  let W := setWeight w
  have hzero (p : FiniteLaw (Finset V)) (h : p.mean (fun S => W S^2) = 0)
      (S : Finset V) (hS : p.mass S ≠ 0) : W S = 0 := by
    have hn : ∀ X ∈ (univ : Finset (Finset V)), 0 ≤ p.mass X*(W X)^2 :=
      fun X _ => mul_nonneg (p.nonneg X) (sq_nonneg _)
    have hh := (sum_eq_zero_iff_of_nonneg hn).mp h S (mem_univ _)
    exact (sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left hS))
  have go (l : List (FiniteLaw (Finset V))) (hl : (l.map fun p => p.mean (fun S => W S^2)).sum = 0)
      (U : Finset V) : coverageAverage l (fun S => if W S = W U then 1 else 0) U = 1 := by
    induction l generalizing U with
    | nil => simp [coverageAverage]
    | cons p tail ih =>
      have hn (q : FiniteLaw (Finset V)) : 0 ≤ q.mean (fun S => W S^2) := q.mean_nonneg _ (fun S => sq_nonneg _)
      have ht : 0 ≤ (tail.map fun q => q.mean (fun S => W S^2)).sum := List.sum_nonneg (by simpa using fun q (_ : q ∈ tail) => hn q)
      simp only [List.map_cons,List.sum_cons] at hl
      have hp : p.mean (fun S => W S^2) = 0 := by linarith [hn p]
      have htail : (tail.map fun q => q.mean (fun S => W S^2)).sum = 0 := by linarith [hn p]
      conv_rhs => rw [← p.mean_const 1]
      apply sum_congr rfl
      intro S _
      by_cases hz : p.mass S = 0
      · simp [hz]
      · have hwS := hzero p hp S hz
        obtain ⟨h1,h2⟩ := gain_bounds ([] : List (FiniteLaw (Finset V))) w hw U S
        change W U ≤ W (U ∪ S) at h1
        change W (U ∪ S)-W U ≤ W S at h2
        have heq : W (U ∪ S) = W U := by linarith
        have hh := ih htail (U ∪ S)
        rw [heq] at hh
        exact congrArg (p.mass S * ·) hh
  have hh := go ps hv ∅
  have he : W ∅ = 0 := by simp [W,setWeight]
  rw [he] at hh
  convert hh using 2

-- === OfferCoverage ===
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def hitProbability (p : FiniteLaw (Finset V)) (x : V) : ℝ :=
  p.mean (fun S => if x ∈ S then 1 else 0)

private theorem hit_range (p : FiniteLaw (Finset V)) (x : V) :
    0 ≤ hitProbability p x ∧ hitProbability p x ≤ 1 := by
  refine ⟨p.mean_nonneg _ (fun S => by split <;> norm_num),?_⟩
  rw [← p.mean_const 1]
  exact p.mean_mono (fun S => by split <;> norm_num)

private theorem mean_sum {I Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (s : Finset I) (f : I → Ω → ℝ) :
    p.mean (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, p.mean (f i) := by
  simp only [FiniteLaw.mean,mul_sum]; rw [sum_comm]

/-- Exact first moment of the weight of the union, allowing dependencies
among vertices offered the same color. -/
theorem union_expected_weight (ps : List (FiniteLaw (Finset V))) (w : V → ℝ) (U : Finset V) :
    coverageAverage ps (setWeight w) U =
      ∑ x, w x*(if x ∈ U then 1 else 1-(ps.map fun p => 1-hitProbability p x).prod) := by
  classical
  induction ps generalizing U with
  | nil =>
    simp [coverageAverage,setWeight,mul_ite,←sum_filter]
  | cons p tail ih =>
    simp only [coverageAverage,ih,mean_sum,FiniteLaw.mean_smul,List.map_cons,List.prod_cons]
    apply sum_congr rfl
    intro x _
    congr 1
    by_cases hx : x ∈ U
    · simp [hx,FiniteLaw.mean_const]
    · let m := (tail.map fun p => 1-hitProbability p x).prod
      have he (S : Finset V) : (if x ∈ U ∪ S then (1:ℝ) else 1-m) =
          (1-m)+m*(if x ∈ S then 1 else 0) := by by_cases h : x ∈ S <;> simp [hx,h]
      change p.mean (fun S => if x ∈ U ∪ S then 1 else 1-m) =
        if x ∈ U then 1 else 1-(1-hitProbability p x)*m
      simp only [he,hx,ite_false,FiniteLaw.mean_add,FiniteLaw.mean_const,FiniteLaw.mean_smul,hitProbability]
      ring

private theorem no_hit_bound (ps : List (FiniteLaw (Finset V))) (x : V) :
    (ps.map fun p => 1-hitProbability p x).prod ≤ Real.exp (-(ps.map (hitProbability · x)).sum) := by
  induction ps with
  | nil => simp
  | cons p tail ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons,neg_add,Real.exp_add]
    exact mul_le_mul (by linarith only [Real.add_one_le_exp (-hitProbability p x)]) ih
      (List.prod_nonneg (by simpa using fun q (_ : q ∈ tail) => sub_nonneg.mpr (hit_range q x).2))
      (Real.exp_pos _).le

/-- Once colors other than the exposed color supply a total offer probability
of at least (1-ν)²p at each positive-weight vertex, their union covers at
least (1-4ν)p of the weight in expectation. -/
theorem offer_expected_weight_lower (ps : List (FiniteLaw (Finset V))) (w : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (p ν : ℝ) (hp : 0 ≤ p) (hpν : p ≤ ν) (hν : ν ≤ 1)
    (hoffer : ∀ x, 0 < w x → (1-ν)^2*p ≤ (ps.map (hitProbability · x)).sum) :
    (1-4*ν)*p*setWeight w univ ≤ coverageAverage ps (setWeight w) ∅ := by
  classical
  let a := (1-ν)^2*p
  have hn : 0 ≤ ν := hp.trans hpν
  have ha : 0 ≤ a := mul_nonneg (sq_nonneg _) hp
  have ha' : a ≤ p := by
    have hsq : (1-ν)^2 ≤ 1 := by nlinarith [mul_nonneg hn (sub_nonneg.mpr hν)]
    exact (mul_le_mul_of_nonneg_right hsq hp).trans_eq (one_mul _)
  have hex := bernstein_exp_bound (-a) 0 (neg_nonpos.mpr ha) (by norm_num)
  have hlow : (1-4*ν)*p ≤ 1-Real.exp (-a) := by
    have h1 : (1-2*ν)*p ≤ a := by dsimp [a]; nlinarith only [mul_nonneg (sq_nonneg ν) hp]
    have h2 : a^2 ≤ p*ν := by simpa [pow_two] using mul_le_mul ha' (ha'.trans hpν) ha hp
    norm_num at hex
    linarith only [hex,h1,h2,mul_nonneg hn hp]
  rw [union_expected_weight]
  simp only [setWeight,not_mem_empty,ite_false,mul_sum]
  apply sum_le_sum
  intro x _
  by_cases hh : 0 < w x
  · have hnone := (no_hit_bound ps x).trans (Real.exp_le_exp.mpr (neg_le_neg (hoffer x hh)))
    exact (mul_le_mul_of_nonneg_right (hlow.trans (by linarith only [hnone])) (hw x)).trans_eq (mul_comm ..)
  · simp [le_antisymm (le_of_not_gt hh) (hw x)]

/-- Finite nonasymptotic conditional tail inequality used in Lemma 6.4.
L bounds the weight after the deletion test; the remaining weight is no
larger than the weight outside the union of offers of other colors. -/
theorem remaining_weight_tail_of_bound (ps : List (FiniteLaw (Finset V))) (w : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (p ν L M v : ℝ) (hp : 0 < p) (hpν : p ≤ ν) (hν : ν ≤ 1/200)
    (hL : 0 < L) (hmass : setWeight w univ ≤ L) (hM : 0 ≤ M)
    (hmean : ∀ q ∈ ps, q.mean (setWeight w) ≤ M)
    (hoffer : ∀ x, 0 < w x → (1-ν)^2*p ≤ (ps.map (hitProbability · x)).sum) :
    let u := ν*p*L
    (ps.map fun q => q.mean (fun S => setWeight w S^2)).sum ≤ v → 0 < v →
    coverageAverage ps (fun S => if (1-(1-5*ν)*p)*L < setWeight w univ-setWeight w S then 1 else 0) ∅ ≤
      Real.exp (-u^2/(2*(v+M*u/3))) := by
  intro u hvv hv
  have hn : 0 < ν := hp.trans_le hpν
  have h1 : ν ≤ 1 := by linarith
  have hcov := offer_expected_weight_lower ps w hw p ν hp.le hpν h1 hoffer
  have hcoef : 0 ≤ 1-(1-4*ν)*p := by nlinarith [mul_nonneg hn.le hp.le]
  have hupper : setWeight w univ-coverageAverage ps (setWeight w) ∅ ≤ (1-(1-4*ν)*p)*L := by
    linarith only [hcov,mul_le_mul_of_nonneg_left hmass hcoef]
  apply le_trans _ (independent_union_lower_tail_of_bound ps w hw M u v hM (by dsimp [u]; positivity) hmean hvv hv)
  apply coverage_mono
  intro S
  split
  next h =>
    have hh : setWeight w S ≤ coverageAverage ps (setWeight w) ∅-u := by dsimp [u]; linarith
    simp [hh]
  next => split <;> norm_num
theorem remaining_weight_tail (ps : List (FiniteLaw (Finset V))) (w : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (p ν L M : ℝ) (hp : 0 < p) (hpν : p ≤ ν) (hν : ν ≤ 1/200)
    (hL : 0 < L) (hmass : setWeight w univ ≤ L) (hM : 0 ≤ M)
    (hmean : ∀ q ∈ ps, q.mean (setWeight w) ≤ M)
    (hoffer : ∀ x, 0 < w x → (1-ν)^2*p ≤ (ps.map (hitProbability · x)).sum) :
    let v := (ps.map fun q => q.mean (fun S => setWeight w S^2)).sum
    let u := ν*p*L
    0 < v →
    coverageAverage ps (fun S => if (1-(1-5*ν)*p)*L < setWeight w univ-setWeight w S then 1 else 0) ∅ ≤
      Real.exp (-u^2/(2*(v+M*u/3))) := by
  intro v u hv
  exact remaining_weight_tail_of_bound ps w hw p ν L M v hp hpν hν hL hmass hM hmean hoffer le_rfl hv

-- === ProductVariance ===


/-! Finite Bernoulli product spaces and the variance estimate of Lemma 2.1.
The probability distribution is given explicitly by its masses on bit vectors. -/
namespace Bernoulli

open Finset

variable {I Z : Type*} [Fintype I] [Fintype Z] [DecidableEq Z]

/-- Mass of one coin outcome. -/
def mass (p : ℝ) (bit : Bool) : ℝ := if bit then p else 1 - p

/-- Expectation on the finite space of independent Bernoulli marks. -/
noncomputable def expect (p : Z → ℝ) (f : (Z → Bool) → ℝ) : ℝ :=
  ∑ ω, (∏ z, mass (p z) (ω z)) * f ω

/-- The marked and unmarked values of the multiplicative update in (W2). -/
noncomputable def factor (p b : ℝ) (bit : Bool) : ℝ :=
  if bit then 1 + b else 1 - b * (p / (1 - p))

/-- Row multiplier for a fixed color. -/
noncomputable def multiplier (p : Z → ℝ) (b : Z → ℝ) (ω : Z → Bool) : ℝ :=
  ∏ z, factor (p z) (b z) (ω z)

theorem factor_eq (p b : ℝ) (hp : p < 1) (bit : Bool) :
    factor p b bit = 1 + b * ((if bit then 1 else 0) - p) / (1 - p) := by
  have h : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  cases bit
  · simp [factor]
    field_simp
    ring
  · simp [factor]
    field_simp

private theorem expect_prod (p : Z → ℝ) (f : Z → Bool → ℝ) :
    expect p (fun ω => ∏ z, f z (ω z)) =
      ∏ z, ∑ b : Bool, mass (p z) b * f z b := by
  classical
  simp only [expect, Fintype.prod_sum, prod_mul_distrib]

private theorem expect_sum (p : Z → ℝ) (f : I → (Z → Bool) → ℝ) :
    expect p (fun ω => ∑ i, f i ω) = ∑ i, expect p (f i) := by
  simp only [expect, mul_sum]
  exact sum_comm

private theorem expect_const_mul (p : Z → ℝ) (c : ℝ) (f : (Z → Bool) → ℝ) :
    expect p (fun ω => c * f ω) = c * expect p f := by
  simp only [expect, mul_sum, mul_left_comm]

theorem expect_multiplier (p b : Z → ℝ) (hp : ∀ z, p z < 1) :
    expect p (multiplier p b) = 1 := by
  unfold multiplier
  rw [expect_prod]
  apply prod_eq_one
  intro z _
  have h : 1 - p z ≠ 0 := ne_of_gt (sub_pos.mpr (hp z))
  simp [mass, factor]
  field_simp
  ring

theorem joint_moment (p a b : Z → ℝ) (hp : ∀ z, p z < 1) :
    expect p (fun ω => multiplier p a ω * multiplier p b ω) =
      ∏ z, (1 + a z * b z * (p z / (1 - p z))) := by
  unfold multiplier
  simp only [← prod_mul_distrib]
  rw [expect_prod p (fun z t => factor (p z) (a z) t * factor (p z) (b z) t)]
  apply prod_congr rfl
  intro z _
  have h : 1 - p z ≠ 0 := ne_of_gt (sub_pos.mpr (hp z))
  simp [mass, factor]
  field_simp
  ring

private lemma prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∏ i ∈ s, (1 + f i) ≤ Real.exp (∑ i ∈ s, f i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod (fun i hi => by linarith [hf i hi])
    (fun i _ => by simpa [add_comm] using Real.add_one_le_exp (f i))

theorem expect_multiplier_sq_le (p b : Z → ℝ) (hp₀ : ∀ z, 0 ≤ p z)
    (hp : ∀ z, p z < 1) :
    expect p (fun ω => multiplier p b ω ^ 2) ≤
      Real.exp (∑ z, b z ^ 2 * (p z / (1 - p z))) := by
  simp only [pow_two, joint_moment p b b hp]
  exact prod_one_add_le_exp_sum univ _ (fun z _ =>
    mul_nonneg (mul_self_nonneg _) (div_nonneg (hp₀ z) (sub_pos.mpr (hp z)).le))

omit [DecidableEq Z] in
theorem multiplier_nonneg (p b : Z → ℝ) (C : ℝ)
    (hp₀ : ∀ z, 0 ≤ p z) (hp : ∀ z, p z < 1)
    (hb : ∀ z, -1 ≤ b z ∧ b z ≤ C) (hC : ∀ z, C * (p z / (1 - p z)) ≤ 1)
    (ω : Z → Bool) : 0 ≤ multiplier p b ω := by
  apply prod_nonneg
  intro z _
  cases hbit : ω z
  · simp only [factor, Bool.false_eq_true, ↓reduceIte, sub_nonneg]
    exact (mul_le_mul_of_nonneg_right (hb z).2 (div_nonneg (hp₀ z) (sub_pos.mpr (hp z)).le)).trans (hC z)
  · simpa [factor, add_comm] using (neg_le_iff_add_nonneg.mp (hb z).1)

private theorem sum_weight_square (f : I → ℝ) :
    (∑ i, f i)^2 = ∑ i, ∑ j, f i * f j := by
  rw [pow_two, sum_mul]
  simp only [mul_sum]

omit [Fintype Z] [DecidableEq Z] in
private theorem square_prod_sum (a : I → ℝ) (g : I → Z → ℝ) (S : Finset Z) :
    (∑ i, a i * ∏ z ∈ S, g i z)^2 =
      ∑ i, ∑ j, (a i * a j) * ∏ z ∈ S, (g i z * g j z) := by
  rw [sum_weight_square]
  simp only [prod_mul_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- Parseval identity for the products, proved by expanding pair moments.
No division by the standard deviation is needed for zero-probability columns. -/
theorem variance_eq_sum (p : Z → ℝ) (B : I → Z → ℝ)
    (a : I → ℝ) (hp₀ : ∀ z, 0 ≤ p z) (hp : ∀ z, p z < 1) :
    let F := fun ω => ∑ i, a i * multiplier p (B i) ω
    let g := fun i z => B i z * Real.sqrt (p z / (1 - p z))
    expect p (fun ω => F ω ^ 2) - (expect p F)^2 =
      ∑ S ∈ (univ : Finset (Finset Z)).erase ∅, (∑ i, a i * ∏ z ∈ S, g i z)^2 := by
  classical
  dsimp only
  let g := fun i z => B i z * Real.sqrt (p z / (1 - p z))
  have hpair (i j : I) (z : Z) : B i z * B j z * (p z / (1 - p z)) = g i z * g j z := by
    dsimp [g]
    rw [show B i z * √(p z / (1 - p z)) * (B j z * √(p z / (1 - p z))) =
        B i z * B j z * (√(p z / (1 - p z)))^2 by ring]
    rw [Real.sq_sqrt (div_nonneg (hp₀ z) (sub_pos.mpr (hp z)).le)]
  have hfirst : expect p (fun ω => ∑ i, a i * multiplier p (B i) ω) = ∑ i, a i := by
    simp only [expect_sum, expect_const_mul, expect_multiplier p _ hp, mul_one]
  have hsecond : expect p (fun ω => (∑ i, a i * multiplier p (B i) ω)^2) =
      ∑ S : Finset Z, (∑ i, a i * ∏ z ∈ S, g i z)^2 := by
    simp only [sum_weight_square (fun i => a i * multiplier p (B i) _), expect_sum,
      show ∀ (r s t u : ℝ), r * s * (t * u) = (r * t) * (s * u) by intros; ring,
      expect_const_mul, joint_moment p _ _ hp, hpair, prod_one_add, powerset_univ, mul_sum,
      square_prod_sum]
    conv_lhs => enter [2, i]; rw [sum_comm]
    rw [sum_comm]
  rw [hfirst, hsecond, ← sum_erase_add _ (fun S : Finset Z => (∑ i, a i * ∏ z ∈ S, g i z)^2)
    (mem_univ (∅ : Finset Z))]
  simp [g]

/-- Remove one column from every nonempty subset. Summing over all possible
removed columns can only increase the sum of squares. The remaining subsets
sum exactly to the product of the individual second moments. -/
private theorem subset_squares_le [Nonempty Z] (g : I → Z → ℝ) (a : I → ℝ) (K : ℝ)
    (hg : ∀ v : I → ℝ, ∑ z, (∑ i, v i * g i z)^2 ≤ K * ∑ i, v i ^ 2) :
    ∑ S ∈ (univ : Finset (Finset Z)).erase ∅, (∑ i, a i * ∏ z ∈ S, g i z)^2 ≤
      K * ∑ i, a i ^ 2 * ∏ z, (1 + g i z ^ 2) := by
  classical
  let pick (S : Finset Z) := if h : S.Nonempty then h.choose else Classical.ofNonempty
  have hpick {S : Finset Z} (h : S ≠ ∅) : pick S ∈ S := by
    have hs := Finset.nonempty_iff_ne_empty.mpr h
    simpa [pick, hs] using hs.choose_spec
  let index (S : Finset Z) := (S.erase (pick S), pick S)
  let terms (S : Finset Z) (z : Z) := (∑ i, (a i * ∏ t ∈ S, g i t) * g i z)^2
  let sets := (univ : Finset (Finset Z)).erase ∅
  have recover {S : Finset Z} (h : S ∈ sets) : insert (index S).2 (index S).1 = S :=
    Finset.insert_erase (hpick (Finset.mem_erase.mp h).1)
  have embed : Set.InjOn index sets := by
    intro S hS T hT heq
    exact (recover hS).symm.trans ((congrArg (fun p : Finset Z × Z => insert p.2 p.1) heq).trans (recover hT))
  calc
    _ ≤ ∑ p : Finset Z × Z, terms p.1 p.2 := by
      have h_eq : ∑ S ∈ sets, (∑ i, a i * ∏ z ∈ S, g i z)^2 =
          ∑ S ∈ sets, terms (index S).1 (index S).2 := by
        apply sum_congr rfl
        intro S hS
        unfold terms index
        congr 1
        apply sum_congr rfl
        intro i _
        rw [mul_assoc, prod_erase_mul _ _ (hpick (Finset.mem_erase.mp hS).1)]
      rw [h_eq, ← Finset.sum_image (f := fun p : Finset Z × Z => terms p.1 p.2) (fun S hS T hT heq => embed hS hT heq)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = ∑ S : Finset Z, ∑ z, terms S z := Fintype.sum_prod_type _
    _ ≤ ∑ S : Finset Z, K * ∑ i, (a i * ∏ t ∈ S, g i t)^2 := by
      apply sum_le_sum
      intro S _
      exact hg (fun i => a i * ∏ t ∈ S, g i t)
    _ = _ := by
      rw [← mul_sum, sum_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      simp only [mul_pow, ← prod_pow, ← mul_sum, prod_one_add, powerset_univ]

omit [DecidableEq Z] in
/-- Convert a squared Euclidean norm bound on a matrix to the same bound on
its transpose by testing the original inequality against the transpose image. -/
theorem transpose_bound (B : I → Z → ℝ) (N : ℝ)
    (hB : ∀ f : Z → ℝ, ∑ i, (∑ z, B i z * f z)^2 ≤ N^2 * ∑ z, f z ^ 2)
    (v : I → ℝ) : ∑ z, (∑ i, v i * B i z)^2 ≤ N^2 * ∑ i, v i ^ 2 := by
  let f (z : Z) := ∑ i, v i * B i z
  let s := ∑ z, f z ^ 2
  have hbil : ∑ i, v i * ∑ z, B i z * f z = s := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [← sum_mul]
    exact (pow_two (f z)).symm
  have hCS := sum_mul_sq_le_sq_mul_sq univ v (fun i => ∑ z, B i z * f z)
  rw [hbil] at hCS
  have hsv : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hss : 0 ≤ s := sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq : s ^ 2 ≤ (∑ i, v i ^ 2) * (N ^ 2 * s) :=
    hCS.trans (mul_le_mul_of_nonneg_left (hB f) hsv)
  by_cases hs : s = 0
  · change s ≤ _
    rw [hs]
    exact mul_nonneg (sq_nonneg _) hsv
  · change s ≤ _
    apply (mul_le_mul_iff_of_pos_right (lt_of_le_of_ne hss (Ne.symm hs))).mp
    simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using hsq

/-- Variance bound of Lemma 2.1. `vmax` and `L` bound the column odds and
the row sums of squared entries weighted by those odds. The hypothesis on
`N` is the defining inequality for the Euclidean operator norm. -/
theorem variance_le [Nonempty Z] (p : Z → ℝ) (B : I → Z → ℝ) (a : I → ℝ)
    (N L vmax : ℝ) (hvmax : 0 ≤ vmax) (hp₀ : ∀ z, 0 ≤ p z) (hp : ∀ z, p z < 1)
    (hv : ∀ z, p z / (1 - p z) ≤ vmax)
    (hL : ∀ i, ∑ z, B i z ^ 2 * (p z / (1 - p z)) ≤ L)
    (hB : ∀ f : Z → ℝ, ∑ i, (∑ z, B i z * f z)^2 ≤ N^2 * ∑ z, f z ^ 2) :
    let F := fun ω => ∑ i, a i * multiplier p (B i) ω
    expect p (fun ω => F ω ^ 2) - (expect p F)^2 ≤ Real.exp L * vmax * N^2 * ∑ i, a i ^ 2 := by
  classical
  dsimp only
  rw [variance_eq_sum p B a hp₀ hp]
  let v := fun z => p z / (1 - p z)
  let g := fun i z => B i z * √(v z)
  have hv₀ (z : Z) : 0 ≤ v z := div_nonneg (hp₀ z) (sub_pos.mpr (hp z)).le
  have hgSq (i : I) (z : Z) : g i z ^ 2 = B i z ^ 2 * v z := by
    simp [g, mul_pow, Real.sq_sqrt (hv₀ z)]
  have hg (w : I → ℝ) : ∑ z, (∑ i, w i * g i z)^2 ≤ (vmax * N^2) * ∑ i, w i ^ 2 := by
    calc
      _ = ∑ z, (∑ i, w i * B i z)^2 * v z := by
        apply sum_congr rfl
        intro z _
        simp only [g, ← mul_assoc, ← sum_mul, mul_pow, Real.sq_sqrt (hv₀ z)]
      _ ≤ ∑ z, (∑ i, w i * B i z)^2 * vmax :=
        sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hv z) (sq_nonneg _))
      _ ≤ _ := by
        rw [← sum_mul]
        calc
          _ ≤ (N^2 * ∑ i, w i ^ 2) * vmax :=
            mul_le_mul_of_nonneg_right (transpose_bound B N hB w) hvmax
          _ = _ := by ring
  calc
    _ ≤ (vmax * N^2) * ∑ i, a i ^ 2 * ∏ z, (1 + g i z ^ 2) :=
      subset_squares_le g a _ hg
    _ ≤ (vmax * N^2) * ∑ i, a i ^ 2 * Real.exp L := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hvmax (sq_nonneg _))
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply (prod_one_add_le_exp_sum univ _ (fun z _ => sq_nonneg (g i z))).trans
      apply Real.exp_le_exp.mpr
      simpa only [hgSq] using hL i
    _ = _ := by rw [← sum_mul]; ring

end Bernoulli

-- === MarkLaw ===
open Finset

namespace FiniteLaw
variable {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]

noncomputable def map (p : FiniteLaw Ω) (f : Ω → X) : FiniteLaw X where
  mass x := ∑ u, if f u = x then p.mass u else 0
  nonneg x := sum_nonneg (fun u _ => by split <;> first | exact p.nonneg u | exact le_rfl)
  total := by rw [sum_comm]; simpa using p.total

theorem mean_map (p : FiniteLaw Ω) (f : Ω → X) (g : X → ℝ) :
    (p.map f).mean g = p.mean (fun u => g (f u)) := by
  simp only [mean,map,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem mean_sum_finset {I : Type*} (p : FiniteLaw Ω) (s : Finset I) (f : I → Ω → ℝ) :
    p.mean (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, p.mean (f i) := by
  simp only [mean,mul_sum]; rw [sum_comm]
end FiniteLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Independent marks for one color on the original vertex type.
Taking p(x)=0 outside a list allows all colors to use one sample space. -/
noncomputable def markLaw (p : V → ℝ) (h₀ : ∀ x, 0 ≤ p x) (h₁ : ∀ x, p x ≤ 1) :
    FiniteLaw (V → Bool) where
  mass ω := ∏ x, Bernoulli.mass (p x) (ω x)
  nonneg ω := prod_nonneg (fun x _ => by cases he : ω x <;> simp [Bernoulli.mass,he,h₀,h₁])
  total := by
    rw [← Fintype.prod_sum]
    simp [Bernoulli.mass]

/-- Exact probability that all marks in S are present and that all marks
in the disjoint set N are absent. The formula allows zero probabilities. -/
theorem mark_cylinder (p : V → ℝ) (h₀ : ∀ x, 0 ≤ p x) (h₁ : ∀ x, p x ≤ 1)
    (S N : Finset V) (hd : Disjoint S N) :
    (markLaw p h₀ h₁).mean (fun ω => if (∀ x ∈ S, ω x = true) ∧ (∀ x ∈ N, ω x = false) then 1 else 0) =
      (∏ x ∈ S, p x)*∏ x ∈ N, (1-p x) := by
  classical
  let ind (x : V) (b : Bool) : ℝ := if (x ∈ S → b = true) ∧ (x ∈ N → b = false) then 1 else 0
  have hind (ω : V → Bool) :
      (if (∀ x ∈ S, ω x = true) ∧ (∀ x ∈ N, ω x = false) then (1:ℝ) else 0) = ∏ x, ind x (ω x) := by
    split
    next h => symm; exact prod_eq_one (fun x _ => if_pos ⟨h.1 x,h.2 x⟩)
    next h =>
      push_neg at h
      symm
      by_cases hm : ∀ x ∈ S, ω x = true
      · obtain ⟨x,hx,hn⟩ := h hm
        exact prod_eq_zero (mem_univ x) (show ind x (ω x) = 0 from if_neg (fun h => (by simpa [hn] using h.2 hx : False)))
      · push_neg at hm
        obtain ⟨x,hx,hn⟩ := hm
        exact prod_eq_zero (mem_univ x) (show ind x (ω x) = 0 from if_neg (fun h => (by simpa [hn] using h.1 hx : False)))

  have hprod (x : V) : (∑ b : Bool, Bernoulli.mass (p x) b * ind x b) =
      (if x ∈ S then p x else 1)*(if x ∈ N then 1-p x else 1) := by
    by_cases hs : x ∈ S
    · have hn : x ∉ N := fun hn => disjoint_left.mp hd hs hn
      simp [ind,hs,hn,Bernoulli.mass]
    · by_cases hn : x ∈ N <;> simp [ind,hs,hn,Bernoulli.mass]
  have he : (markLaw p h₀ h₁).mean (fun ω => ∏ x, ind x (ω x)) =
      ∏ x, ∑ b : Bool, Bernoulli.mass (p x) b*ind x b := by
    simp only [FiniteLaw.mean,markLaw,Fintype.prod_sum,prod_mul_distrib]
  simp_rw [hind]
  rw [he]
  simp_rw [hprod]
  rw [prod_mul_distrib]
  simp

noncomputable def offerSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (ω : V → Bool) : Finset V :=
  T.filter fun x => ω x = true ∧ ∀ y ∈ G.neighborFinset x, ω y = false

noncomputable def offerLaw (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (p : V → ℝ) (h₀ : ∀ x, 0 ≤ p x) (h₁ : ∀ x, p x ≤ 1) : FiniteLaw (Finset V) :=
  (markLaw p h₀ h₁).map (offerSet G T)

/-- Actual offer probability, before the vertex accepts any of its offers. -/
theorem offer_probability (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (p : V → ℝ) (h₀ : ∀ x, 0 ≤ p x) (h₁ : ∀ x, p x ≤ 1) (x : V) (hx : x ∈ T) :
    hitProbability (offerLaw G T p h₀ h₁) x = p x * ∏ y ∈ G.neighborFinset x, (1-p y) := by
  unfold hitProbability offerLaw
  rw [FiniteLaw.mean_map]
  simpa [offerSet,hx] using mark_cylinder p h₀ h₁ {x} (G.neighborFinset x) (by simp)

private theorem no_marks_product_lower (p : V → ℝ) (h₀ : ∀ x, 0 ≤ p x) (h₁ : ∀ x, p x ≤ 1)
    (N : Finset V) : 1-∑ y ∈ N, p y ≤ ∏ y ∈ N, (1-p y) := by
  induction N using Finset.induction_on with
  | empty => simp
  | @insert y N hy ih =>
    rw [sum_insert hy,prod_insert hy]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h₁ y)))
    nlinarith [mul_nonneg (h₀ y) (sum_nonneg (s := N) (fun z _ => h₀ z))]

theorem offer_probability_lower (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (p : V → ℝ) (h₀ : ∀ x, 0 ≤ p x) (h₁ : ∀ x, p x ≤ 1) (x : V) (hx : x ∈ T)
    (ν : ℝ) (hN : 0 < p x → ∑ y ∈ G.neighborFinset x, p y ≤ ν) :
    (1-ν)*p x ≤ hitProbability (offerLaw G T p h₀ h₁) x := by
  rw [offer_probability G T p h₀ h₁ x hx,mul_comm (p x)]
  rcases (h₀ x).eq_or_lt with hz | hp
  · simp [←hz]
  · apply mul_le_mul_of_nonneg_right _ hp.le
    exact (sub_le_sub_left (hN hp) 1).trans (no_marks_product_lower p h₀ h₁ _)

-- === ProductLaw ===
open Finset
namespace FiniteLaw
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

/-- Product law on a finite family of independent coordinates. -/
noncomputable def independent (q : I → FiniteLaw X) : FiniteLaw (I → X) := by
  classical
  exact ⟨fun a => ∏ i, (q i).mass (a i),fun _ => prod_nonneg (fun i _ => (q i).nonneg _),
    by rw [← Fintype.prod_sum]; simp [FiniteLaw.total]⟩

def determinedBy {Y : Type*} (S : Finset I) (f : (I → X) → Y) : Prop :=
  ∀ a b, (∀ i ∈ S, a i = b i) → f a = f b

theorem independent_product (q : I → FiniteLaw X) (g : I → X → ℝ) :
    (independent q).mean (fun a => ∏ i, g i (a i)) = ∏ i, (q i).mean (g i) := by
  classical
  simp only [independent,mean,Fintype.prod_sum,prod_mul_distrib]

theorem coordinate_mean (q : I → FiniteLaw X) (i : I) (g : X → ℝ) :
    (independent q).mean (fun a => g (a i)) = (q i).mean g := by
  classical
  let h (j : I) (v : X) := if j=i then g v else 1
  have h1 (a : I → X) : ∏ j, h j (a j) = g (a i) := by simp [h]
  have hh := independent_product q h
  simp_rw [h1] at hh
  rw [hh,prod_eq_single i]
  · simp [h]
  · intro j _ hji; simp [h,hji,mean_const]
  · simp

/-- Functions of disjoint sets of coordinates factor in expectation.
Swapping the T-coordinates of two independent samples preserves their joint
mass and lets the two functions be evaluated on separate samples. -/
theorem independent_disjoint (q : I → FiniteLaw X) (S T : Finset I)
    (f g : (I → X) → ℝ) (hf : determinedBy S f) (hg : determinedBy T g) (hd : Disjoint S T) :
    (independent q).mean (fun a => f a*g a) = (independent q).mean f * (independent q).mean g := by
  classical
  let μ := independent q
  let swap (a b : I → X) (i : I) := if i ∈ T then b i else a i
  let e : ((I → X) × (I → X)) ≃ ((I → X) × (I → X)) := {
    toFun := fun ab => (swap ab.1 ab.2,swap ab.2 ab.1)
    invFun := fun ab => (swap ab.1 ab.2,swap ab.2 ab.1)
    left_inv := by intro ab; ext i <;> by_cases hi : i ∈ T <;> simp [swap,hi]
    right_inv := by intro ab; ext i <;> by_cases hi : i ∈ T <;> simp [swap,hi] }
  have hmass (a b : I → X) : μ.mass (swap a b) * μ.mass (swap b a) = μ.mass a * μ.mass b := by
    simp only [μ,independent,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases h : i ∈ T <;> simp [swap,h,mul_comm]
  have hswap (a b : I → X) : f (swap a b) = f a ∧ g (swap a b) = g b := by
    exact ⟨hf _ _ (fun i hi => if_neg (fun ht => disjoint_left.mp hd hi ht)),hg _ _ (fun i hi => if_pos hi)⟩
  let A (ab : (I → X) × (I → X)) := (μ.mass ab.1 * μ.mass ab.2)*(f ab.1*g ab.2)
  let B (ab : (I → X) × (I → X)) := (μ.mass ab.1 * μ.mass ab.2)*(f ab.1*g ab.1)
  have eq : ∑ ab, A ab = ∑ ab, B ab := by
    apply Fintype.sum_equiv e
    intro ab
    change _ = (μ.mass (swap ab.1 ab.2) * μ.mass (swap ab.2 ab.1))*(f (swap ab.1 ab.2)*g (swap ab.1 ab.2))
    rw [hmass,(hswap ..).1,(hswap ..).2]
  have ha : ∑ ab, A ab = μ.mean f * μ.mean g := by
    rw [Fintype.sum_prod_type]
    unfold A mean
    rw [sum_mul]
    simp only [mul_sum]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; ring
  have hb : ∑ ab, B ab = μ.mean (fun a => f a*g a) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    change (∑ b, μ.mass a*μ.mass b*(f a*g a)) = _
    simp_rw [show ∀ b, μ.mass a*μ.mass b*(f a*g a) = (μ.mass a*(f a*g a))*μ.mass b from fun _ => by ring]
    rw [← mul_sum,μ.total,mul_one]
  exact hb.symm.trans (eq.symm.trans ha)
end FiniteLaw

-- === LocalLemma ===


open Finset MeasureTheory

/-- None of the bad events indexed by `S` occurs. -/
def avoids {I Ω : Type*} (A : I → Set Ω) (S : Finset I) : Set Ω :=
  {ω | ∀ i ∈ S, ω ∉ A i}

private theorem avoidance_chain {I : Type*} [DecidableEq I] (P : Finset I → ℝ)
    (x : I → ℝ) (hx : ∀ i, x i ≤ 1) (S T : Finset I) (hTS : T ⊆ S)
    (step : ∀ U ⊂ S, ∀ i ∉ U, (1-x i)*P U ≤ P (insert i U)) :
    P T * ∏ j ∈ S \ T, (1-x j) ≤ P S := by
  have aux (R : Finset I) (hR : R ⊆ S \ T) :
      P T * ∏ j ∈ R, (1-x j) ≤ P (T ∪ R) := by
    induction R using Finset.induction_on with
    | empty => simp
    | @insert j R hj ih =>
      have hjst := mem_sdiff.mp (hR (mem_insert_self _ _))
      have hr : R ⊆ S \ T := fun z hz => hR (mem_insert_of_mem hz)
      have hu : T ∪ R ⊆ S := union_subset hTS (hr.trans sdiff_subset)
      have hjout : j ∉ T ∪ R := by simp [hj, hjst.2]
      have hstrict : T ∪ R ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨hu, fun heq => hjout (heq ▸ hjst.1)⟩
      have hinsert : T ∪ insert j R = insert j (T ∪ R) := by ext; simp
      rw [prod_insert hj, hinsert, mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (ih hr) (sub_nonneg.mpr (hx j))).trans
        (step _ hstrict j hjout)
  simpa only [union_sdiff_of_subset hTS] using aux (S \ T) (subset_refl _)

/-- Multiplicative induction underlying the finite asymmetric Local Lemma.
`P S` is the probability of avoiding `S`. The recurrence follows by
dropping dependent events from the conditioning set. -/
theorem local_lemma_product {I : Type*} [DecidableEq I] (P : Finset I → ℝ)
    (p x : I → ℝ) (Γ : I → Finset I)
    (hP : ∀ S, 0 ≤ P S) (h₀ : P ∅ = 1) (hx₀ : ∀ i, 0 ≤ x i) (hx : ∀ i, x i ≤ 1)
    (hsmall : ∀ i, p i ≤ x i * ∏ j ∈ Γ i, (1-x j))
    (hrec : ∀ S, ∀ i ∉ S, P S - P (insert i S) ≤ p i * P (S \ Γ i)) (S : Finset I) :
    ∏ j ∈ S, (1-x j) ≤ P S := by
  have step (T : Finset I) : ∀ i ∉ T, (1-x i) * P T ≤ P (insert i T) := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro i hi
      let U := T \ Γ i
      have hchain := avoidance_chain P x hx T U sdiff_subset ih
      have hsub : T \ U ⊆ Γ i := by
        dsimp [U]
        rw [sdiff_sdiff_self_left]
        exact inter_subset_right
      have hprod : (∏ j ∈ Γ i, (1-x j)) ≤ ∏ j ∈ T \ U, (1-x j) := by
        rw [← Finset.prod_sdiff hsub]
        exact mul_le_of_le_one_left
          (Finset.prod_nonneg (fun j _ => sub_nonneg.mpr (hx j)))
          (Finset.prod_le_one (fun j _ => sub_nonneg.mpr (hx j)) (fun j _ => sub_le_self _ (hx₀ j)))
      have hbound : p i * P U ≤ x i * P T := by
        calc
          _ ≤ (x i * ∏ j ∈ Γ i, (1-x j)) * P U := mul_le_mul_of_nonneg_right (hsmall i) (hP U)
          _ = x i * (P U * ∏ j ∈ Γ i, (1-x j)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hprod (hP U)).trans hchain) (hx₀ i)
      have h := (hrec T i hi).trans hbound
      linarith
  have h := avoidance_chain P x hx S ∅ (empty_subset _) (fun T _ => step T)
  simpa [h₀] using h

theorem one_sub_sum_le_prod {I : Type*} (s : Finset I) (w : I → ℝ)
    (h₀ : ∀ i, 0 ≤ w i) (h₁ : ∀ i, w i ≤ 1) :
    1 - ∑ i ∈ s, w i ≤ ∏ i ∈ s, (1-w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    calc
      _ ≤ (1-w i)*(1-∑ j ∈ s, w j) := by
        nlinarith [mul_nonneg (h₀ i) (sum_nonneg (s := s) (fun j _ => h₀ j))]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h₁ i))

-- === CoordinateLLL ===
open Finset

namespace FiniteLaw
variable {Ω : Type*} [Fintype Ω]


theorem chance_nonneg (p : FiniteLaw Ω) (E : Ω → Prop) : 0 ≤ p.chance E :=
  p.mean_nonneg _ (fun a => by split <;> norm_num)

theorem exists_of_chance_pos (p : FiniteLaw Ω) (E : Ω → Prop) (h : 0 < p.chance E) :
    ∃ a, 0 < p.mass a ∧ E a := by
  classical
  by_contra! hn
  have hz (a : Ω) : p.mass a*(if E a then (1:ℝ) else 0) = 0 := by
    by_cases he : E a
    · have hm : p.mass a = 0 := (p.nonneg a).antisymm' (le_of_not_gt (fun h => hn a h he))
      simp [hm]
    · simp [he]
  have h0 : p.chance E = 0 := sum_eq_zero (fun a _ => hz a)
  linarith

/-- Finite product-space Local Lemma with the dependency graph constructed
from the coordinates determining each bad event. -/
theorem coordinate_local_lemma {I X J : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    [Fintype J] [DecidableEq J] (q : I → FiniteLaw X) (A : J → (I → X) → Prop)
    (S : J → Finset I) (hdet : ∀ j, determinedBy (S j) (A j)) (t : J → ℝ) (ht : ∀ j, 0 ≤ t j ∧ t j < 1)
    (hsmall : ∀ j, (independent q).chance (A j) ≤ t j *
      (by classical exact ∏ k ∈ univ.filter (fun k => ¬Disjoint (S j) (S k)), (1-t k))) :
    ∃ a : I → X, 0 < (independent q).mass a ∧ ∀ j, ¬A j a := by
  classical
  let μ := independent q
  let Γ j := univ.filter (fun k => ¬Disjoint (S j) (S k))
  let ok (T : Finset J) (a : I → X) := ∀ j ∈ T, ¬A j a
  let P (T : Finset J) := μ.chance (ok T)
  have hstep (T : Finset J) (i : J) (_ : i ∉ T) : P T-P (insert i T) ≤ μ.chance (A i)*P (T \ Γ i) := by
    let U := T \ Γ i
    let left (a : I → X) : ℝ := if A i a then 1 else 0
    let right (a : I → X) : ℝ := if ok U a then 1 else 0
    have hleft : determinedBy (S i) left := by
      intro a b h; dsimp [left]; rw [hdet i a b h]
    have hright : determinedBy (U.biUnion S) right := by
      intro a b hab
      have hh : ok U a ↔ ok U b := by
        unfold ok
        apply forall_congr'; intro j
        by_cases hj : j ∈ U
        · rw [hdet j a b (fun x hx => hab x (mem_biUnion.mpr ⟨j,hj,hx⟩))]
        · simp [hj]
      simp only [right,hh]
    have hd : Disjoint (S i) (U.biUnion S) := disjoint_left.mpr (by
      intro v hi hu
      obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hu
      exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,fun h => disjoint_left.mp h hi hv⟩))
    have hind := independent_disjoint q _ _ left right hleft hright hd
    have hind' : μ.mean (fun a => left a*right a) = μ.chance (A i)*P U := by
      apply hind.trans
      congr 2
      funext a
      by_cases h : ok U a <;> simp [right,h]
    rw [← hind']
    change μ.mean _ - μ.mean _ ≤ _
    rw [← mean_sub]
    apply μ.mean_mono
    intro a
    have hi : ok (insert i T) a ↔ ¬A i a ∧ ok T a := by simp [ok]
    by_cases hv : ok T a
    · have hu : ok U a := fun j hj => hv j (mem_sdiff.mp hj).1
      by_cases he : A i a <;> simp [left,right,hi,hv,hu,he]
    · by_cases he : A i a <;> by_cases hu : ok U a <;> simp [left,right,hi,hv,he,hu]
  have hzero : P ∅ = 1 := by simp [P,chance,ok,mean_const]
  have hh := local_lemma_product P (fun i => μ.chance (A i)) t Γ
    (fun T => chance_nonneg μ _) hzero (fun i => (ht i).1) (fun i => (ht i).2.le) hsmall hstep univ
  obtain ⟨a,hm,ha⟩ := exists_of_chance_pos μ (ok univ)
    ((prod_pos (fun j _ => sub_pos.mpr (ht j).2)).trans_le hh)
  exact ⟨a,hm,fun j => ha j (mem_univ _)⟩
theorem coordinate_lll_small_mass {I X J : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    [Fintype J] [DecidableEq J] (q : I → FiniteLaw X) (A : J → (I → X) → Prop)
    (S : J → Finset I) (hdet : ∀ j, determinedBy (S j) (A j))
    (hp : ∀ j, (independent q).chance (A j) < 1/2)
    (hdep : ∀ j, (by classical exact ∑ k ∈ univ.filter (fun k => ¬Disjoint (S j) (S k)), (independent q).chance (A k)) ≤ (1/4:ℝ)) :
    ∃ a : I → X, 0 < (independent q).mass a ∧ ∀ j, ¬A j a := by
  classical
  let p j := (independent q).chance (A j)
  let Γ j := univ.filter fun k => ¬Disjoint (S j) (S k)
  have ht i : 0 ≤ 2*p i ∧ 2*p i < 1 := ⟨mul_nonneg (by norm_num) (chance_nonneg _ _),by dsimp [p]; linarith [hp i]⟩
  apply coordinate_local_lemma q A S hdet (fun j => 2*p j) ht
  intro i
  have hh := one_sub_sum_le_prod (Γ i) (fun j => 2*p j) (fun j => (ht j).1) (fun j => (ht j).2.le)
  rw [←mul_sum] at hh
  have hd : ∑ j ∈ Γ i, p j ≤ 1/4 := hdep i
  have hlo : 1/2 ≤ ∏ j ∈ Γ i, (1-2*p j) := by linarith
  exact (by ring : p i = (2*p i)*(1/2)).le.trans (mul_le_mul_of_nonneg_left hlo (ht i).1)
end FiniteLaw

-- === ExposeColor ===
open Finset
namespace FiniteLaw
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

/-- Expose any one coordinate of an independent family. Inside the
remaining expectation that coordinate has its prescribed value. -/
theorem expose_coordinate (q : I → FiniteLaw X) (i : I) (F : (I → X) → ℝ) :
    (independent q).mean F = (q i).mean (fun x => (independent q).mean (fun a => F (Function.update a i x))) := by
  classical
  let μ := independent q
  let ind (x : X) (a : I → X) : ℝ := if a i=x then 1 else 0
  let g (x : X) (a : I → X) := F (Function.update a i x)
  have expand (a : I → X) : F a = ∑ x, ind x a*g x a := by simp [ind,g,ite_mul,Function.update_eq_self]
  have fac (x : X) : μ.mean (fun a => ind x a*g x a) = (q i).mass x * μ.mean (g x) := by
    have h := independent_disjoint q {i} (univ.erase i) (ind x) (g x) (by
      intro a b he; simp [ind,he i (by simp)]) (by
      intro a b he; unfold g; congr 1; funext j
      by_cases hj : j=i
      · subst j; simp
      · simp [Function.update_of_ne hj,he j (by simp [hj])]) (by simp)
    apply h.trans
    congr 1
    apply (coordinate_mean q i (fun a => if a=x then (1:ℝ) else 0)).trans
    simp [mean,mul_ite]
  conv_lhs => rw [show F = fun a => ∑ x, ind x a*g x a from funext expand]
  rw [mean_sum_finset]
  exact sum_congr rfl (fun x _ => fac x)

/-- Sampling an independent family of mark vectors by vertex or by
color gives the same full probability law after transposing coordinates. -/
theorem mean_transpose_marks {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (π : C → V → ℝ) (h₀ : ∀ c x, 0 ≤ π c x) (h₁ : ∀ c x, π c x ≤ 1)
    (F : (C → V → Bool) → ℝ) :
    (independent (fun x => markLaw (fun c => π c x) (fun c => h₀ c x) (fun c => h₁ c x))).mean
      (fun a => F (fun c x => a x c)) =
    (independent (fun c => markLaw (π c) (h₀ c) (h₁ c))).mean F := by
  classical
  let e : (V → C → Bool) ≃ (C → V → Bool) := ⟨fun a c x => a x c,fun a x c => a c x,fun _ => rfl,fun _ => rfl⟩
  unfold mean
  apply Fintype.sum_equiv e
  intro a
  simp only [independent,markLaw,e]
  congr 1
  rw [prod_comm]; rfl
end FiniteLaw

/-- Integration of the union of offers from a list of distinct colors is
exactly the finite independent-union law of Lemma 2.2. -/
theorem mean_union_offers {I X V : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] (q : I → FiniteLaw X) (O : I → X → Finset V) (l : List I)
    (hd : l.Nodup) (F : Finset V → ℝ) (U : Finset V) :
    (FiniteLaw.independent q).mean (fun a => F (U ∪ l.toFinset.biUnion (fun i => O i (a i)))) =
    coverageAverage (l.map fun i => (q i).map (O i)) F U := by
  classical
  induction l generalizing U with
  | nil => simp [coverageAverage]
  | cons i l ih =>
    obtain ⟨hin,hnd⟩ := List.nodup_cons.mp hd
    rw [FiniteLaw.expose_coordinate q i]
    simp only [List.map_cons,coverageAverage,FiniteLaw.mean_map]
    congr 1
    funext x
    rw [←ih hnd]
    congr 1
    funext a
    congr 1
    rw [List.toFinset_cons,biUnion_insert,Function.update_self,union_assoc]
    congr 2
    apply biUnion_congr rfl
    intro j hj
    have hji : j ≠ i := fun he => hin (he ▸ List.mem_toFinset.mp hj)
    rw [Function.update_of_ne hji]

-- === OfferMoments ===
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def markIndicator (ω : V → Bool) (x : V) : ℝ := if ω x then 1 else 0
noncomputable def markCount (T : Finset V) (ω : V → Bool) : ℝ := ∑ x ∈ T, markIndicator ω x

theorem mark_indicator_mean (p : V → ℝ) (h₀ : ∀ x, 0 ≤ p x) (h₁ : ∀ x, p x ≤ 1) (x : V) :
    (markLaw p h₀ h₁).mean (fun ω => markIndicator ω x) = p x := by
  simpa [markIndicator] using mark_cylinder p h₀ h₁ {x} ∅ (by simp)

theorem mark_count_moments (T : Finset V) (p : V → ℝ) (h₀ : ∀ x, 0 ≤ p x) (h₁ : ∀ x, p x ≤ 1) :
    let μ := markLaw p h₀ h₁
    let lam := ∑ x ∈ T, p x
    μ.mean (markCount T) = lam ∧ μ.mean (fun ω => markCount T ω^2) ≤ lam+lam^2 := by
  classical
  intro μ lam
  have hxy (x y : V) : μ.mean (fun ω => markIndicator ω x*markIndicator ω y) ≤
      p x*p y + (if x=y then p x else 0) := by
    by_cases he : x=y
    · subst y
      have eq (ω : V → Bool) : markIndicator ω x*markIndicator ω x = markIndicator ω x := by
        cases h : ω x <;> simp [markIndicator,h]
      simp only [eq,μ,mark_indicator_mean,ite_true]
      nlinarith [sq_nonneg (p x)]
    · have hh := mark_cylinder p h₀ h₁ {x,y} ∅ (by simp)
      simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,not_mem_empty,
        false_implies,implies_true,and_true,prod_empty,mul_one] at hh
      have hprod (ω : V → Bool) : markIndicator ω x*markIndicator ω y =
          (if (∀ z ∈ ({x,y}:Finset V), ω z = true) then 1 else 0) := by
        cases hx : ω x <;> cases hy : ω y <;> simp [markIndicator,hx,hy]
      simp only [hprod,if_neg he,add_zero]
      apply le_of_eq
      simpa [μ,he] using hh
  refine ⟨?_,?_⟩
  · unfold markCount
    rw [FiniteLaw.mean_sum_finset]; exact sum_congr rfl (fun x _ => mark_indicator_mean p h₀ h₁ x)
  · have heq (ω : V → Bool) : markCount T ω^2 =
        ∑ x ∈ T, ∑ y ∈ T, markIndicator ω x*markIndicator ω y := by
      unfold markCount
      rw [pow_two,sum_mul]; simp only [mul_sum]
    simp only [heq,FiniteLaw.mean_sum_finset]
    apply (sum_le_sum (fun x (_ : x ∈ T) => sum_le_sum (fun y (_ : y ∈ T) => hxy x y))).trans_eq
    simp only [sum_add_distrib,←mul_sum,←sum_mul]
    change _ = lam+lam^2
    simp [lam,pow_two,Finset.sum_ite_eq_of_mem,add_comm]

/-- The M and V inputs of Lemma 2.2 for one actual offer distribution.
The proof uses independence of marks at different vertices within the color;
it does not assume independence of offers at those vertices. -/
theorem offer_law_moments (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (p : V → ℝ) (h₀ : ∀ x, 0 ≤ p x) (h₁ : ∀ x, p x ≤ 1) (w : V → ℝ) (K : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hK : 0 ≤ K) (hcap : ∀ x ∈ T, w x ≤ K) :
    let q := offerLaw G T p h₀ h₁
    let lam := ∑ x ∈ T, p x
    q.mean (setWeight w) ≤ K*lam ∧ q.mean (fun S => setWeight w S^2) ≤ K^2*(lam+lam^2) := by
  classical
  intro q lam
  have hmark (ω : V → Bool) : setWeight w (offerSet G T ω) ≤ K*markCount T ω := by
    simp only [setWeight,offerSet,markCount,sum_filter,mul_sum]
    apply sum_le_sum
    intro x hx
    split
    next h => simpa [markIndicator,h.1] using hcap x hx
    next => cases he : ω x <;> simp [markIndicator,he,hK]
  have hsq (ω : V → Bool) : setWeight w (offerSet G T ω)^2 ≤ K^2*markCount T ω^2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (sum_nonneg (fun x _ => hw x)) (hmark ω)
  obtain ⟨hm,hv⟩ := mark_count_moments T p h₀ h₁
  change (offerLaw ..).mean _ ≤ _ ∧ (offerLaw ..).mean _ ≤ _
  dsimp only [q,offerLaw]
  simp only [FiniteLaw.mean_map]
  refine ⟨((markLaw p h₀ h₁).mean_mono hmark).trans_eq ?_,((markLaw p h₀ h₁).mean_mono hsq).trans ?_⟩
  · rw [FiniteLaw.mean_smul,hm]
  · rw [FiniteLaw.mean_smul]
    exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

-- === FixedColorTail ===
open Finset

private theorem list_sum_map_mono {C : Type*} (l : List C) {f g : C → ℝ}
    (h : ∀ d ∈ l, f d ≤ g d) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h _ (List.mem_cons_self ..)) (ih (fun j hj => h j (List.mem_cons_of_mem d hj)))

/-- Fixed-color estimate in Lemma 6.4 with the actual offer distributions
of all other colors, after fixing the exposed color. A bounds Δ times
each individual mark probability; K bounds the retained weights. -/
theorem fixed_color_offer_tail {V C : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (others : List C) (D : ℕ)
    (π : C → V → ℝ) (h₀ : ∀ d x, 0 ≤ π d x) (h₁ : ∀ d x, π d x ≤ 1) (w : V → ℝ)
    (p ν L A K : ℝ) (hD : 0 < D) (hT : T.card ≤ D) (hp : 0 < p) (hpν : p ≤ ν) (hν : ν ≤ 1/200)
    (hL : 0 < L) (hA : 0 ≤ A) (hK : 0 ≤ K) (hw : ∀ x, 0 ≤ w x) (hcap : ∀ x ∈ T, w x ≤ K)
    (hout : ∀ x ∉ T, w x = 0) (hmass : setWeight w univ ≤ L)
    (hmax : ∀ d ∈ others, ∀ x ∈ T, π d x ≤ A/D)
    (hsum : ∀ x ∈ T, (others.map (fun d => π d x)).sum ≤ p)
    (hrem : ∀ x, 0 < w x → (1-ν)*p ≤ (others.map (fun d => π d x)).sum)
    (hneigh : ∀ d ∈ others, ∀ x ∈ T, 0 < π d x → ∑ y ∈ G.neighborFinset x, π d y ≤ ν) :
    let laws := others.map fun d => offerLaw G T (π d) (h₀ d) (h₁ d)
    let u := ν*p*L
    let V₁ := (1+K^2*(1+A)*p)*D
    coverageAverage laws (fun S => if (1-(1-5*ν)*p)*L < setWeight w univ-setWeight w S then 1 else 0) ∅ ≤
      Real.exp (-u^2/(2*(V₁+K*A*u/3))) := by
  classical
  intro laws u V₁
  let q d := offerLaw G T (π d) (h₀ d) (h₁ d)
  let lam d := ∑ x ∈ T, π d x
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hν' : 0 ≤ 1-ν := by linarith
  have nonneg d : 0 ≤ lam d := sum_nonneg (fun x _ => h₀ d x)
  have hsingle d (hm : d ∈ others) : lam d ≤ A := by
    apply (sum_le_sum (fun x hx => hmax d hm x hx)).trans
    simp only [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hT) (div_nonneg hA hd.le)).trans_eq
      (by field_simp)
  have hcomm (l : List C) : (l.map lam).sum = ∑ x ∈ T, (l.map (fun d => π d x)).sum := by
    induction l with
    | nil => simp
    | cons d l ih => simp [lam,sum_add_distrib,ih]
  have htotal : (others.map lam).sum ≤ p*D := by
    rw [hcomm]
    apply (sum_le_sum hsum).trans
    simpa [mul_comm] using mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hT) hp.le
  have hmo d := offer_law_moments G T (π d) (h₀ d) (h₁ d) w K hw hK hcap
  have hscale (l : List C) (a : ℝ) (f : C → ℝ) : (l.map (fun d => a*f d)).sum = a*(l.map f).sum := by
    induction l with
    | nil => simp
    | cons d l ih => simp [ih,mul_add]
  apply remaining_weight_tail_of_bound laws w hw p ν L (K*A) V₁ hp hpν hν hL hmass (mul_nonneg hK hA)
  · intro Q hQ
    obtain ⟨d,hm,rfl⟩ := List.mem_map.mp hQ
    exact (hmo d).1.trans (mul_le_mul_of_nonneg_left (hsingle d hm) hK)
  · intro x hx
    have hxT : x ∈ T := by by_contra hn; exact hx.ne' (hout x hn)
    change _ ≤ ((others.map q).map (hitProbability · x)).sum
    rw [List.map_map]
    apply le_trans _ (list_sum_map_mono others (f := fun d => (1-ν)*π d x) (fun d hm =>
      offer_probability_lower G T (π d) (h₀ d) (h₁ d) x hxT ν (hneigh d hm x hxT)))
    rw [hscale]
    exact (by simpa [pow_two,mul_assoc] using mul_le_mul_of_nonneg_left (hrem x hx) hν')
  · change ((others.map q).map (fun Q => Q.mean (fun S => setWeight w S^2))).sum ≤ V₁
    rw [List.map_map]
    apply (list_sum_map_mono others (g := fun d => (K^2*(1+A))*lam d) (fun d hm => ?_)).trans
    · rw [hscale]
      have hh := mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ K^2*(1+A))
      dsimp only [V₁]; linarith
    · apply (hmo d).2.trans
      have hsq := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hsingle d hm) (nonneg d)) (sq_nonneg K)
      change K^2 * (lam d + lam d^2) ≤ K^2 * (1 + A) * lam d
      nlinarith only [hsq]
  · dsimp [V₁]; positivity

-- === WeightTests ===


/-! Probabilistic estimates for a single color in Section 6.1. -/
namespace Bernoulli
open Finset

variable {Z I : Type*} [Fintype Z] [DecidableEq Z] [Fintype I]

theorem expect_mono (p : Z → ℝ) (hp₀ : ∀ z, 0 ≤ p z) (hp₁ : ∀ z, p z ≤ 1)
    {f g : (Z → Bool) → ℝ} (h : ∀ ω, f ω ≤ g ω) : expect p f ≤ expect p g := by
  apply sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left (h ω)
  apply prod_nonneg
  intro z _
  cases he : ω z <;> simp only [mass, Bool.false_eq_true, ↓reduceIte]
  · exact sub_nonneg.mpr (hp₁ z)
  · exact hp₀ z

private lemma mass_total (p : Z → ℝ) : ∑ ω : Z → Bool, (∏ z, mass (p z) (ω z)) = 1 := by
  rw [← Fintype.prod_sum]
  apply prod_eq_one
  intro z _
  simp [mass]

theorem expect_linear (p : Z → ℝ) (A B : ℝ) (f g : (Z → Bool) → ℝ) :
    expect p (fun ω => A * f ω + B * g ω) = A * expect p f + B * expect p g := by
  simp only [expect, mul_add, sum_add_distrib, mul_sum, mul_left_comm]

theorem expect_cmul (p : Z → ℝ) (A : ℝ) (f : (Z → Bool) → ℝ) :
    expect p (fun ω => A * f ω) = A * expect p f := by
  simp only [expect, mul_sum, mul_left_comm]

theorem expect_weighted_multipliers (p : Z → ℝ) (w : I → ℝ) (B : I → Z → ℝ)
    (hp : ∀ z, p z < 1) :
    expect p (fun ω => ∑ i, w i * multiplier p (B i) ω) = ∑ i, w i := by
  calc
    _ = ∑ i, expect p (fun ω => w i * multiplier p (B i) ω) := by
      simp only [expect, mul_sum]
      exact sum_comm
    _ = _ := by simp only [expect_cmul, expect_multiplier p _ hp, mul_one]

/-- Probability of an event under the same finite Bernoulli product law. -/
noncomputable def prob (p : Z → ℝ) (E : (Z → Bool) → Prop) : ℝ := by
  classical exact expect p (fun ω => if E ω then 1 else 0)

theorem prob_mono (p : Z → ℝ) (hp₀ : ∀ z, 0 ≤ p z) (hp₁ : ∀ z, p z ≤ 1)
    {E F : (Z → Bool) → Prop} (h : ∀ ω, E ω → F ω) : prob p E ≤ prob p F := by
  classical
  apply expect_mono p hp₀ hp₁
  intro ω
  by_cases he : E ω
  · simp [he, h ω he]
  · simp [he]; split <;> norm_num

/-- One-sided Chebyshev inequality in the explicit finite product space. -/
theorem chebyshev (p : Z → ℝ) (hp₀ : ∀ z, 0 ≤ p z) (hp₁ : ∀ z, p z ≤ 1)
    (f : (Z → Bool) → ℝ) {d : ℝ} (hd : 0 < d) :
    prob p (fun ω => expect p f + d < f ω) ≤
      (expect p (fun ω => f ω ^ 2) - (expect p f)^2) / d^2 := by
  classical
  let m := expect p f
  have hcenter : expect p (fun ω => (f ω - m)^2) =
      expect p (fun ω => f ω ^ 2) - m^2 := by
    have hmass := mass_total p
    unfold expect
    simp only [sub_sq, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    simp_rw [show ∀ (q x : ℝ), q * (2 * x * m) = (q * x) * (2 * m) by intros; ring]
    rw [← sum_mul, ← sum_mul, hmass, one_mul]
    change _ - m * (2 * m) + m^2 = _ - m^2
    ring
  apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
  unfold prob
  change expect p (fun ω => if m + d < f ω then 1 else 0) * d^2 ≤ _
  rw [mul_comm _ (d^2), ← expect_cmul, ← hcenter]
  apply expect_mono p hp₀ hp₁
  intro ω
  by_cases h : m + d < f ω
  · simp only [h, ↓reduceIte, mul_one]
    exact pow_le_pow_left₀ hd.le (by linarith : d ≤ f ω - m) 2
  · simpa [h] using sq_nonneg (f ω - m)

/-- Lemma 6.1 with its constants exposed. If the weighted row second moment
is bounded by `exp L`, clipping at `cap` loses at most `w² exp(L)/cap` in expectation. -/
theorem clipped_weight_lower (p b : Z → ℝ) (hp₀ : ∀ z, 0 ≤ p z)
    (hp : ∀ z, p z < 1) (w L cap : ℝ) (hc : 0 < cap)
    (hL : ∑ z, b z ^ 2 * (p z / (1 - p z)) ≤ L) :
    w - w^2 * Real.exp L / cap ≤ expect p (fun ω => min cap (w * multiplier p b ω)) := by
  let X := multiplier p b
  have hp₁ z := (hp z).le
  have hX : expect p X = 1 := expect_multiplier p b hp
  have hXX : expect p (fun ω => X ω^2) ≤ Real.exp L :=
    (expect_multiplier_sq_le p b hp₀ hp).trans (Real.exp_le_exp.mpr hL)
  have hcap (u : ℝ) : u - u^2 / cap ≤ min cap u := by
    apply le_min
    · have h : (u - cap) * cap ≤ u^2 := by nlinarith [sq_nonneg (u-cap), sq_nonneg u, sq_nonneg cap]
      have := (le_div_iff₀ hc).mpr h
      linarith
    · exact sub_le_self _ (div_nonneg (sq_nonneg _) hc.le)
  have hpoint (ω) : w * X ω + (-(w^2 / cap)) * (X ω)^2 ≤ min cap (w * X ω) := by
    convert hcap (w * X ω) using 1
    ring
  have hmean := expect_mono p hp₀ hp₁ hpoint
  rw [expect_linear, hX, mul_one] at hmean
  apply le_trans _ hmean
  have hc' := mul_le_mul_of_nonneg_left hXX (div_nonneg (sq_nonneg w) hc.le)
  linarith only [hc', show w^2 * Real.exp L / cap = (w^2 / cap) * Real.exp L by ring,
    neg_mul (w^2 / cap) (expect p fun ω => X ω^2)]

/-- Quantitative Chebyshev step in Lemma 6.2. The gap is a real number in
the same units as the weighted sum; coefficients may already include 1/Δ. -/
theorem multiplier_test_tail [Nonempty Z] (p : Z → ℝ) (B : I → Z → ℝ)
    (a : I → ℝ) (N L vmax d : ℝ) (hvmax : 0 ≤ vmax) (hd : 0 < d)
    (hp₀ : ∀ z, 0 ≤ p z) (hp : ∀ z, p z < 1) (hv : ∀ z, p z / (1-p z) ≤ vmax)
    (hL : ∀ i, ∑ z, B i z ^ 2 * (p z / (1-p z)) ≤ L)
    (hB : ∀ f : Z → ℝ, ∑ i, (∑ z, B i z * f z)^2 ≤ N^2 * ∑ z, f z^2) :
    prob p (fun ω => (∑ i, a i) + d < ∑ i, a i * multiplier p (B i) ω) ≤
      (Real.exp L * vmax * N^2 * ∑ i, a i^2) / d^2 := by
  let F := fun ω => ∑ i, a i * multiplier p (B i) ω
  have h := chebyshev p hp₀ (fun z => (hp z).le) F hd
  have hmean : expect p F = ∑ i, a i := expect_weighted_multipliers p a B hp
  rw [← hmean]
  exact h.trans (div_le_div_of_nonneg_right
    (variance_le p B a N L vmax hvmax hp₀ hp hv hL hB) (sq_nonneg d))

/-- Restoring the omitted hard neighbors in one row costs at most the
exponential of their total mark probability times `1 + ν`. This comparison
is pointwise, including outcomes where a restored neighbor is marked. -/
theorem restore_hard_factors (p b : Z → ℝ) (S : Finset Z) (ν C : ℝ)
    (hp₀ : ∀ z, 0 ≤ p z) (hp : ∀ z, p z < 1) (hb : ∀ z, -1 ≤ b z ∧ b z ≤ C)
    (hC : ∀ z, C * (p z / (1-p z)) ≤ 1)
    (hEmpty : ∀ z ∈ S, b z = 0)
    (hsmall : ∀ z ∈ S, p z / (1-p z) ≤ (1+ν) * p z)
    (ω : Z → Bool) :
    multiplier p (fun z => if z ∈ S then -1 else b z) ω ≤
      Real.exp ((1+ν) * ∑ z ∈ S, p z) * multiplier p b ω := by
  classical
  let M (z : Z) := if z ∈ S then Real.exp ((1+ν)*p z) else 1
  have h₁ (z : Z) : 0 ≤ factor (p z) (if z ∈ S then -1 else b z) (ω z) := by
    have hv := div_nonneg (hp₀ z) (sub_pos.mpr (hp z)).le
    by_cases hz : z ∈ S <;> cases hbit : ω z <;> simp [factor, hz]
    · linarith
    · exact (mul_le_mul_of_nonneg_right (hb z).2 hv).trans (hC z)
    · linarith [(hb z).1]
  have h₂ (z : Z) :
      factor (p z) (if z ∈ S then -1 else b z) (ω z) ≤ M z * factor (p z) (b z) (ω z) := by
    by_cases hz : z ∈ S
    · cases hbit : ω z
      · simp [factor, hz, M, hEmpty z hz]
        calc
          _ ≤ Real.exp (p z / (1 - p z)) := by simpa [add_comm] using Real.add_one_le_exp (p z / (1-p z))
          _ ≤ _ := Real.exp_le_exp.mpr (hsmall z hz)
      · simp [factor, hz, M, hEmpty z hz, (Real.exp_pos _).le]
    · simp [M, hz]
  have hprod : (∏ z, M z) = Real.exp ((1+ν) * ∑ z ∈ S, p z) := by
    simp [M, ← Real.exp_sum, mul_sum]
  calc
    _ ≤ ∏ z, (M z * factor (p z) (b z) (ω z)) :=
      Finset.prod_le_prod (fun z _ => h₁ z) (fun z _ => h₂ z)
    _ = _ := by rw [prod_mul_distrib, hprod]; rfl

/-- The failure probability for a prescribed test in Lemma 6.2.
`B` is the comparison matrix after omission. On `S i` the true row has
coefficient -1. `W` bounds the old total weight, and `s` bounds the sum
of the mark probabilities omitted in each positive-weight row. -/
theorem prescribed_test_tail [Nonempty Z]
    (p : Z → ℝ) (B : I → Z → ℝ) (S : I → Finset Z) (w : I → ℝ)
    (ν C N L vmax s W gap cap : ℝ) (hν : 0 ≤ ν) (hvmax : 0 ≤ vmax) (hgap : 0 < gap)
    (hp₀ : ∀ z, 0 ≤ p z) (hp : ∀ z, p z < 1) (hw₀ : ∀ i, 0 ≤ w i)
    (hW : ∑ i, w i ≤ W) (hs : ∀ i, 0 < w i → ∑ z ∈ S i, p z ≤ s)
    (hEmpty : ∀ i, ∀ z ∈ S i, B i z = 0)
    (hb : ∀ i z, -1 ≤ B i z ∧ B i z ≤ C)
    (hC : ∀ z, C * (p z / (1-p z)) ≤ 1)
    (hsmall : ∀ z, p z / (1-p z) ≤ (1+ν) * p z)
    (hv : ∀ z, p z / (1-p z) ≤ vmax)
    (hL : ∀ i, ∑ z, B i z ^ 2 * (p z / (1-p z)) ≤ L)
    (hB : ∀ f : Z → ℝ, ∑ i, (∑ z, B i z * f z)^2 ≤ N^2 * ∑ z, f z^2) :
    let actual := fun i z => if z ∈ S i then -1 else B i z
    prob p (fun ω => Real.exp ((1+ν)*s) * (W+gap) <
      ∑ i, min cap (w i * multiplier p (actual i) ω)) ≤
      (Real.exp L * vmax * N^2 * ∑ i, w i^2) / gap^2 := by
  classical
  dsimp only
  apply le_trans _ (multiplier_test_tail p B w N L vmax gap hvmax hgap hp₀ hp hv hL hB)
  apply prob_mono p hp₀ (fun z => (hp z).le)
  intro ω hexcess
  have hrow (i : I) : min cap (w i * multiplier p (fun z => if z ∈ S i then -1 else B i z) ω) ≤
      Real.exp ((1+ν)*s) * (w i * multiplier p (B i) ω) := by
    apply (min_le_right _ _).trans
    obtain hzero | hpos := (hw₀ i).eq_or_lt
    · simp [← hzero]
    have hrestore := restore_hard_factors p (B i) (S i) ν C hp₀ hp (hb i) hC
      (hEmpty i) (fun z _ => hsmall z) ω
    have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs i hpos) (by linarith : 0 ≤ 1+ν))
    have hX := multiplier_nonneg p (B i) C hp₀ hp (hb i) hC ω
    calc
      _ ≤ w i * (Real.exp ((1+ν)*s) * multiplier p (B i) ω) :=
        mul_le_mul_of_nonneg_left (hrestore.trans (mul_le_mul_of_nonneg_right hExp hX)) (hw₀ i)
      _ = _ := by ring
  have hsum := hexcess.trans_le (sum_le_sum (fun i _ => hrow i))
  rw [← mul_sum] at hsum
  exact (add_le_add_right hW gap).trans_lt ((mul_lt_mul_iff_of_pos_left (Real.exp_pos _)).mp hsum)

end Bernoulli

-- === RoundOutcome ===
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {L : V → Finset C} (s : ColoringState G L k)

/-- The nonempty offer sets receive a color using one fixed order. -/
noncomputable def accepted (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : C → V → Bool) (x : V) : Option C := by
  classical
  letI : LinearOrder C := LinearOrder.lift' (Fintype.equivFin C) (Fintype.equivFin C).injective
  let O := univ.filter fun c => x ∈ offerSet G univ (ω c)
  exact if h : O.Nonempty then some (O.min' h) else none

theorem accepted_mem (ω : C → V → Bool) (x : V) (c : C) (hc : accepted G ω x = some c) :
    x ∈ offerSet G univ (ω c) := by
  classical
  letI : LinearOrder C := LinearOrder.lift' (Fintype.equivFin C) (Fintype.equivFin C).injective
  dsimp only [accepted] at hc
  split at hc
  next h =>
    have hh := Finset.min'_mem _ h
    obtain rfl := Option.some.inj hc
    exact (mem_filter.mp hh).2
  next => contradiction

theorem no_accept_iff (ω : C → V → Bool) (x : V) :
    accepted G ω x = none ↔ ∀ c, x ∉ offerSet G univ (ω c) := by
  classical
  dsimp only [accepted]
  split
  next h =>
    obtain ⟨c,hc⟩ := h
    simp only [Option.some_ne_none,false_iff]
    exact fun hh => hh c (mem_filter.mp hc).2
  next h => simpa [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] using h

/-- For an arbitrary outcome of the marks, an already fixed color takes
precedence; an uncolored vertex receiving an offer accepts one. -/
noncomputable def extendedColor (ω : C → V → Bool) (x : V) : Option C :=
  (s.color x).orElse (fun _ => accepted G ω x)

theorem extended_none_iff (ω : C → V → Bool) (x : V) :
    extendedColor s ω x = none ↔ s.color x = none ∧ accepted G ω x = none := by
  cases h : s.color x <;> simp [extendedColor,h]

/-- Deterministic update of properness, eligibility and weight normalization.
The hypotheses on retained weights are exactly those proved for (W2)-(W3)
and the lower bound on the normalization denominator. -/
theorem extend_coloring_state (ω : C → V → Bool) (w : V → C → ℝ)
    (hmark : ∀ x c, ω c x = true → 0 < s.weight x c)
    (hw : ∀ x c, 0 ≤ w x c) (hold : ∀ x c, s.weight x c = 0 → w x c = 0)
    (hkill : ∀ x y c, G.Adj x y → ω c y = true → w x c = 0)
    (hden : ∀ x, extendedColor s ω x = none → 0 < ∑ c, w x c) :
    ∃ s' : ColoringState G L k, s'.color = extendedColor s ω ∧
      (∀ x c, s'.weight x c = if extendedColor s ω x = none then k*w x c/(∑ e, w x e) else 0) ∧
      ∀ x c, s.color x = some c → s'.color x = some c := by
  classical
  let col := extendedColor s ω
  let val (x : V) (c : C) : ℝ := if col x = none then k*w x c/(∑ e, w x e) else 0
  have prior (x : V) (c : C) (h : s.color x = some c) : col x = some c := by simp [col,extendedColor,h]
  have cases' (x : V) (c : C) (h : col x = some c) : s.color x = some c ∨ x ∈ offerSet G univ (ω c) := by
    cases hx : s.color x with
    | none => exact Or.inr (accepted_mem ω x c (by simpa [col,extendedColor,hx] using h))
    | some a =>
      simp only [col,extendedColor,hx] at h
      change some a = some c at h
      exact Or.inl (by rw [Option.some.inj h])
  have hnew x c (h : x ∈ offerSet G univ (ω c)) := (mem_filter.mp h).2
  refine ⟨{
    color := col
    weight := val
    listed := ?_
    proper := ?_
    nonneg := ?_
    outside := ?_
    painted := ?_
    blocked := ?_
    total := ?_},rfl,fun _ _ => rfl,prior⟩
  · intro x c hc
    rcases cases' x c hc with old | new
    · exact s.listed x c old
    · by_contra hn
      exact (hmark x c (hnew x c new).1).ne' (s.outside x c hn)
  · intro x y c hxy hx hy
    rcases cases' x c hx with a | a <;> rcases cases' y c hy with b | b
    · exact s.proper x y c hxy a b
    · exact (hmark y c (hnew y c b).1).ne' (s.blocked y x c hxy.symm a)
    · exact (hmark x c (hnew x c a).1).ne' (s.blocked x y c hxy b)
    · have h := (hnew x c a).2 y ((G.mem_neighborFinset _ _).mpr hxy)
      simp [(hnew y c b).1] at h
  · intro x c
    dsimp [val]; split
    next h => exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _ _)) (hden x h).le
    next => exact le_rfl
  · intro x c hn
    simp [val,hold x c (s.outside x c hn)]
  · intro x c hn
    simp [val,hn]
  · intro x y c ha hy
    rcases cases' y c hy with old | new
    · simp [val,hold x c (s.blocked x y c ha old)]
    · simp [val,hkill x y c ha (hnew y c new).1]
  · intro x hx
    simp [val,hx,←sum_div,←mul_sum,(hden x hx).ne']

noncomputable def remainingWeight {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {G : SimpleGraph V} [DecidableRel G.Adj] (w : V → C → ℝ) (ω : C → V → Bool) (c : C) (x : V) :=
  if accepted G ω x = none then w x c else 0


-- === LocalBalls ===
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Finite ball of walks of length at most n in the original graph. -/
def roundBall (x : V) : ℕ → Finset V
  | 0 => {x}
  | n+1 => roundBall x n ∪ (roundBall x n).biUnion (fun y => G.neighborFinset y)

theorem roundBall_mono (x : V) {m n : ℕ} (hm : m ≤ n) : roundBall G x m ⊆ roundBall G x n := by
  induction hm with
  | refl => exact subset_refl _
  | step h ih => exact ih.trans subset_union_left

theorem roundBall_walk (x y : V) (n : ℕ) : y ∈ roundBall G x n ↔ ∃ p : G.Walk x y, p.length ≤ n := by
  induction n generalizing y with
  | zero =>
    simp only [roundBall,mem_singleton,Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨.nil,rfl⟩
    · rintro ⟨p,hp⟩; cases p with
      | nil => rfl
      | cons e p => simp at hp
  | succ n ih =>
    constructor
    · intro h
      rcases mem_union.mp h with hy | hy
      · obtain ⟨p,hp⟩ := (ih y).mp hy; exact ⟨p,by omega⟩
      · obtain ⟨u,hu,hy⟩ := mem_biUnion.mp hy
        obtain ⟨p,hp⟩ := (ih u).mp hu
        exact ⟨p.concat ((G.mem_neighborFinset _ _).mp hy),by simp; omega⟩
    · rintro ⟨p,hp⟩
      cases h : p.reverse with
      | nil =>
        have he := SimpleGraph.Walk.reverse_reverse p
        rw [h] at he
        exact mem_union_left _ ((ih _).mpr ⟨.nil,by simp⟩)
      | @cons y u x hy q =>
        have hlen := p.length_reverse
        rw [h] at hlen
        simp only [SimpleGraph.Walk.length_cons] at hlen
        exact mem_union_right _ (mem_biUnion.mpr ⟨u,(ih u).mpr ⟨q.reverse,by rw [q.length_reverse]; omega⟩,
          (G.mem_neighborFinset _ _).mpr hy.symm⟩)

theorem roundBall_comp {x y z : V} {m n : ℕ} (hy : y ∈ roundBall G x m)
    (hz : z ∈ roundBall G y n) : z ∈ roundBall G x (m+n) := by
  obtain ⟨p,hp⟩ := (roundBall_walk G _ _ _).mp hy
  obtain ⟨q,hq⟩ := (roundBall_walk G _ _ _).mp hz
  exact (roundBall_walk G _ _ _).mpr ⟨p.append q,by rw [p.length_append]; omega⟩

theorem roundBall_neighbor {x y : V} (ha : G.Adj x y) : y ∈ roundBall G x 1 :=
  (roundBall_walk G x y 1).mpr ⟨.cons ha .nil,le_rfl⟩

theorem roundBall_card (D : ℕ) (hdeg : ∀ x, G.degree x ≤ D) (x : V) (n : ℕ) :
    (roundBall G x n).card ≤ (D+1)^n := by
  induction n with
  | zero => simp [roundBall]
  | succ n ih =>
    apply (card_union_le _ _).trans
    have h : ((roundBall G x n).biUnion (fun y => G.neighborFinset y)).card ≤ (roundBall G x n).card*D := by
      apply card_biUnion_le.trans
      simpa using sum_le_sum (s := roundBall G x n) (fun y _ => hdeg y)
    rw [pow_succ,Nat.mul_add,Nat.mul_one]
    exact (Nat.add_le_add ih (h.trans (Nat.mul_le_mul_right D ih))).trans_eq (Nat.add_comm ..)

theorem roundBall_dependency_count (D : ℕ) (hdeg : ∀ x, G.degree x ≤ D) (x : V) :
    (by classical exact (univ.filter fun y => ¬Disjoint (roundBall G x 6) (roundBall G y 6)).card) ≤ (D+1)^12 := by
  classical
  apply (card_le_card (t := roundBall G x 12) ?_).trans (roundBall_card G D hdeg x 12)
  intro y hy
  obtain ⟨z,hboth⟩ := not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hy).2
  obtain ⟨hx,hz⟩ := mem_inter.mp hboth
  obtain ⟨p,hp⟩ := (roundBall_walk G y z 6).mp hz
  exact roundBall_comp G hx ((roundBall_walk G z y 6).mpr ⟨p.reverse,by simpa using hp⟩)

-- === ConditionedOffers ===
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Integrating after fixing color c gives a finite independent union over
the remaining colors. Every vertex in that union has accepted an offer.
The law of c is arbitrary, including atoms of zero mass. -/
theorem unexpose_remaining_tail (q : C → FiniteLaw (V → Bool)) (c : C) (T : Finset V)
    (w : (V → Bool) → V → ℝ) (hw : ∀ v x, 0 ≤ w v x) (hout : ∀ v x, x ∉ T → w v x = 0)
    (pass : (V → Bool) → Prop) (B rate : ℝ) (hr : 0 ≤ rate)
    (h : ∀ v, pass v →
      coverageAverage ((univ.erase c).toList.map fun j => (q j).map (offerSet G T))
        (fun S => if B < setWeight (w v) univ-setWeight (w v) S then 1 else 0) ∅ ≤ rate) :
    (FiniteLaw.independent q).chance (fun ω => pass (ω c) ∧
      B < ∑ x ∈ T, (if accepted G ω x = none then w (ω c) x else 0)) ≤ rate := by
  classical
  let μ := FiniteLaw.independent q
  let E (ω : C → V → Bool) := pass (ω c) ∧ B < ∑ x ∈ T, if accepted G ω x = none then w (ω c) x else 0
  let ind (ω : C → V → Bool) : ℝ := if E ω then 1 else 0
  have hc : μ.chance E = μ.mean ind := by
    unfold FiniteLaw.chance
    congr 1
    funext ω
    by_cases he : E ω <;> simp [ind,he]
  change μ.chance E ≤ rate
  rw [hc]
  rw [FiniteLaw.expose_coordinate q c ind]
  have hconst := (q c).mean_const rate
  apply le_trans _ hconst.le
  apply (q c).mean_mono
  intro v
  by_cases hpass : pass v
  swap
  · have hem (ω : C → V → Bool) : ind (Function.update ω c v) = 0 := by simp [ind,E,hpass]
    simpa only [hem,FiniteLaw.mean_const] using hr
  let U (ω : C → V → Bool) := (univ.erase c).biUnion (fun j => offerSet G T (ω j))
  let bad (S : Finset V) : ℝ := if B < setWeight (w v) univ-setWeight (w v) S then 1 else 0
  have hu := mean_union_offers q (fun _ => offerSet G T) (univ.erase c).toList (Finset.nodup_toList _) bad ∅
  have hu' : μ.mean (fun ω => bad (U ω)) ≤ rate := by
    apply le_trans _ (h v hpass)
    apply le_of_eq
    simpa [U,μ,bad] using hu
  apply le_trans _ hu'
  apply μ.mean_mono
  intro ω
  let ω' := Function.update ω c v
  have hmem (x : V) (hx : x ∈ U ω) : accepted G ω' x ≠ none := by
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    have hne := (mem_erase.mp hj).1
    have ho : x ∈ offerSet G univ (ω' j) := by
      obtain ⟨_,hm⟩ := mem_filter.mp hx
      simpa [offerSet,ω',hne] using hm
    exact fun hn => (no_accept_iff ω' x).mp hn j ho
  have hcmp : (∑ x ∈ T, if accepted G ω' x = none then w v x else 0) ≤
      setWeight (w v) univ-setWeight (w v) (U ω) := by
    have eq : setWeight (w v) univ-setWeight (w v) (U ω) = ∑ x, if x ∈ U ω then 0 else w v x := by
      rw [setWeight,setWeight,←sum_sdiff_eq_sub (subset_univ (U ω))]
      conv_rhs => enter [2,x]; rw [←ite_not]
      rw [←sum_filter]
      congr 1
      ext x
      simp
    rw [eq]
    calc
      _ ≤ ∑ x ∈ T, if x ∈ U ω then 0 else w v x := by
        apply sum_le_sum; intro x _
        by_cases hx : x ∈ U ω
        · simp [hx,hmem x hx]
        · by_cases hn : accepted G ω' x = none <;> simp [hx,hn,hw]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => by split <;> first | exact hw v x | exact le_rfl)
  change ind ω' ≤ bad (U ω)
  by_cases hb : E ω'
  · have hb' : B < ∑ x ∈ T, if accepted G ω' x = none then w v x else 0 := by simpa only [ω',Function.update_self] using hb.2
    simp [ind,bad,hb,hb'.trans_le hcmp]
  · simp only [ind,if_neg hb,bad]; split <;> norm_num

-- === RoundRates ===
theorem round_failure_threshold (R : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ((D:ℝ)+1)^12*(1+2*D*(R+1))*Real.exp (-κ*D) ≤ 1/4 := by
  let c : ℝ := 2^12*(1+2*((R:ℝ)+1))
  let cut := 4*c*(Nat.factorial 14:ℝ)/κ^14
  refine ⟨max 1 ⌈cut⌉₊,?_⟩
  intro D hD
  have h1 : (1:ℝ) ≤ D := by exact_mod_cast (le_max_left ..).trans hD
  have hd : (0:ℝ) < D := by linarith
  have hcut := (Nat.le_ceil cut).trans (Nat.cast_le (α := ℝ) |>.mpr ((le_max_right ..).trans hD))
  have hexp := Real.pow_div_factorial_le_exp _ (mul_pos hκ hd).le 14
  have hfact : (0:ℝ) < Nat.factorial 14 := by positivity
  have hbound : 4*c*(D:ℝ)^13 ≤ Real.exp (κ*D) := by
    apply le_trans _ hexp
    apply (le_div_iff₀ hfact).mpr
    have hz := mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos hκ 14)).mp hcut) (pow_pos hd 13).le
    linarith only [hz]
  have hpoly : ((D:ℝ)+1)^12*(1+2*D*(R+1)) ≤ c*D^13 := by
    have hs : (D:ℝ)+1 ≤ 2*D := by linarith
    have hr : 1+2*(D:ℝ)*(R+1) ≤ (1+2*((R:ℝ)+1))*D := by linarith
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hs 12) hr (by positivity) (by positivity)).trans_eq (by dsimp [c]; ring)
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [hpoly,hbound]


-- === SimultaneousRound ===
open Finset
namespace FiniteLaw
variable {Ω I : Type*} [Fintype Ω]
theorem chance_mono (μ : FiniteLaw Ω) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.chance E ≤ μ.chance F := by
  apply μ.mean_mono
  intro ω
  by_cases he : E ω
  · simp [he,h ω he]
  · simp [he]; split <;> norm_num

theorem chance_or_le (μ : FiniteLaw Ω) (E F : Ω → Prop) :
    μ.chance (fun ω => E ω ∨ F ω) ≤ μ.chance E + μ.chance F := by
  unfold chance
  rw [←mean_add]
  apply μ.mean_mono
  intro ω
  by_cases he : E ω <;> by_cases hf : F ω <;> simp [he,hf]

theorem chance_exists_le (μ : FiniteLaw Ω) (T : Finset I) (E : I → Ω → Prop) :
    μ.chance (fun ω => ∃ i ∈ T, E i ω) ≤ ∑ i ∈ T, μ.chance (E i) := by
  classical
  unfold chance
  rw [←mean_sum_finset]
  apply μ.mean_mono
  intro ω
  split
  next h =>
    obtain ⟨i,hi,he⟩ := h
    simpa only [if_pos he] using single_le_sum (f := fun j => if E j ω then (1:ℝ) else 0)
      (fun j _ => by dsimp only; split <;> norm_num) hi
  next => exact sum_nonneg (fun j _ => by split <;> norm_num)
end FiniteLaw

namespace Revised


-- === RevisedMoments ===
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def revActivation (lam : ℝ) := lam/(1+lam)

theorem activation_odds (lam : ℝ) (h : 0 ≤ lam) :
    0 ≤ revActivation lam ∧ revActivation lam < 1 ∧ revActivation lam/(1-revActivation lam) = lam := by
  have hh : 0 < 1+lam := by linarith
  have hp : lam/(1+lam) < 1 := (div_lt_iff₀ hh).mpr (by linarith)
  refine ⟨div_nonneg h hh.le,hp,?_⟩
  unfold revActivation
  field_simp

/-- The two-moment identity of the revised proof (Lemma 2.1), including
the exponential upper bound when signed entries of two rows differ. -/
theorem two_moments (M : ℝ) (hM : 1 ≤ M) (lam f g : V → ℝ)
    (h : ∀ z, 0 ≤ lam z ∧ lam z ≤ 1/M) (hf : ∀ z, -1 ≤ f z ∧ f z ≤ M)
    (hg : ∀ z, -1 ≤ g z ∧ g z ≤ M) :
    let p := fun z => revActivation (lam z)
    let X := Bernoulli.multiplier p
    (∀ ω, 0 ≤ X f ω) ∧ Bernoulli.expect p (X f) = 1 ∧
    Bernoulli.expect p (fun ω => X f ω*X g ω) = ∏ z, (1+lam z*f z*g z) ∧
    (∏ z, (1+lam z*f z*g z)) ≤ Real.exp (∑ z, lam z*f z*g z) := by
  intro p X
  have hm : 0 < M := by linarith
  have hp z := activation_odds (lam z) (h z).1
  have hl z : M*lam z ≤ 1 := by linarith only [(le_div_iff₀ hm).mp (h z).2]
  refine ⟨Bernoulli.multiplier_nonneg p f M (fun z => (hp z).1) (fun z => (hp z).2.1) hf (fun z => ?_),
    Bernoulli.expect_multiplier p f (fun z => (hp z).2.1),?_,?_⟩
  · dsimp only [p]; rw [(hp z).2.2]; exact hl z
  · apply (Bernoulli.joint_moment p f g (fun z => (hp z).2.1)).trans
    apply prod_congr rfl; intro z _
    dsimp only [p]; rw [(hp z).2.2]; ring
  · rw [Real.exp_sum]
    apply Finset.prod_le_prod _ (fun z _ => by simpa [add_comm] using Real.add_one_le_exp (lam z*f z*g z))
    intro z _
    have hfg : -M ≤ f z*g z := by
      by_cases h1 : 0 ≤ f z
      · nlinarith only [mul_nonneg h1 (by linarith [(hg z).1] : 0 ≤ g z+1),(hf z).2]
      · nlinarith only [mul_nonneg (by linarith : 0 ≤ -f z) (sub_nonneg.mpr (hg z).2),
          mul_nonneg hm.le (by linarith [(hf z).1] : 0 ≤ 1+f z)]
    linarith only [mul_le_mul_of_nonneg_left hfg (h z).1,hl z]

-- === RevisedCounting ===
open Finset
variable {I J : Type*} [Fintype J] [DecidableEq J]

private theorem sum_abs_le_twice_cut {V : Type*} (A : Finset V) (e : V → ℝ) (q : ℝ)
    (hcut : ∀ X ⊆ A, |∑ x ∈ X, e x| ≤ q) : ∑ x ∈ A, |e x| ≤ 2*q := by
  classical
  let P := A.filter fun x => 0 ≤ e x
  let N := A.filter fun x => ¬ 0 ≤ e x
  have hP := (abs_le.mp (hcut P (filter_subset _ _))).2
  have hN := (abs_le.mp (hcut N (filter_subset _ _))).1
  have htotal : ∑ x ∈ A, |e x| = (∑ x ∈ P, e x) - ∑ x ∈ N, e x := by
    rw [← sum_filter_add_sum_filter_not A (fun x => 0 ≤ e x) (fun x => |e x|)]
    have h₁ : ∑ x ∈ P, |e x| = ∑ x ∈ P, e x :=
      sum_congr rfl (fun x hx => abs_of_nonneg (mem_filter.mp hx).2)
    have h₂ : ∑ x ∈ N, |e x| = ∑ x ∈ N, -e x :=
      sum_congr rfl (fun x hx => abs_of_neg (lt_of_not_ge (mem_filter.mp hx).2))
    change (∑ x ∈ P, |e x|) + (∑ x ∈ N, |e x|) = _
    rw [h₁, h₂, sum_neg_distrib, sub_eq_add_neg]
  rw [htotal]
  linarith

private theorem greatest_entries (q : J → ℝ) (n : ℕ) (hn : n ≤ Fintype.card J) :
    ∃ S : Finset J, S.card=n ∧ ∀ j ∉ S, ∀ i ∈ S, q j ≤ q i := by
  classical
  induction n with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨S,hS,hs⟩ := ih (by omega)
    have hex : (univ \ S).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff (subset_univ S),card_univ,hS]; omega
    obtain ⟨z,hz,hbest⟩ := exists_max_image (univ \ S) q hex
    refine ⟨insert z S,by simp [(mem_sdiff.mp hz).2,hS],?_⟩
    intro j hj i hi
    have hj' : j ≠ z ∧ j ∉ S := by simpa only [mem_insert,not_or] using hj
    rcases mem_insert.mp hi with rfl|hi
    · exact hbest j (mem_sdiff.mpr ⟨mem_univ _,hj'.2⟩)
    · exact hs j hj'.2 i hi

/-- Extremizing a bounded fractional sum with a fixed total budget
requires at most D columns. -/
private theorem bounded_columns (q w : J → ℝ) (D : ℕ) (A B : ℝ) (hD : 0 < D) (hA : 0 ≤ A)
    (hq : ∀ j, 0 ≤ q j) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ A)
    (hmass : ∑ j, w j ≤ A*D) (hcut : ∀ S : Finset J, S.card ≤ D → ∑ j ∈ S, q j ≤ B) :
    (∑ j, q j*w j) ≤ A*B := by
  classical
  by_cases hcard : Fintype.card J ≤ D
  · apply (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hw j).2 (hq j))).trans
    rw [←sum_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hcut _ (by simpa using hcard)) hA
  obtain ⟨S,hs,horder⟩ := greatest_entries q D (le_of_not_ge hcard)
  obtain ⟨z,hz,hmin⟩ := exists_min_image S q (card_pos.mp (hs ▸ hD))
  let m := q z
  have hpoint (j : J) : q j*w j ≤ m*w j+(if j ∈ S then A*(q j-m) else 0) := by
    by_cases hj : j ∈ S
    · simp only [if_pos hj]
      linarith only [mul_nonneg (sub_nonneg.mpr (hmin j hj)) (sub_nonneg.mpr (hw j).2)]
    · simp only [if_neg hj,add_zero]
      exact mul_le_mul_of_nonneg_right (horder j hj z hz) (hw j).1
  apply (sum_le_sum fun j _ => hpoint j).trans
  rw [sum_add_distrib,←mul_sum,←sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,hs]
  linarith only [mul_le_mul_of_nonneg_left hmass (hq z),mul_le_mul_of_nonneg_left (hcut S hs.le) hA]

/-- Lemma 3.1 of the revised manuscript. Both signs of the column
weights and both signs of the resulting row sums are allowed. -/
theorem weighted_count (T : Finset I) (f : I → J → ℝ) (h : J → ℝ) (D : ℕ)
    (M η : ℝ) (hD : 0 < D) (hM : 0 ≤ M)
    (rect : ∀ U ⊆ T, ∀ Y : Finset J, Y.card ≤ D → |∑ i ∈ U, ∑ j ∈ Y, f i j| ≤ η*D^2)
    (hcap : ∀ j, |h j| ≤ M/D) (hmass : ∑ j, |h j| ≤ M) :
    (∑ i ∈ T, |∑ j, f i j*h j|) ≤ 4*M*η*D := by
  classical
  have hd : (0:ℝ) < D := Nat.cast_pos.mpr hD
  apply (sum_abs_le_twice_cut T _ (M/D*(2*(η*D^2))) ?_).trans_eq
  · field_simp <;> ring
  intro U hu
  let q j := ∑ i ∈ U, f i j
  have he : (∑ i ∈ U, ∑ j, f i j*h j) = ∑ j, q j*h j := by rw [sum_comm]; simp [q,sum_mul]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  simp_rw [abs_mul]
  apply bounded_columns (fun j => |q j|) (fun j => |h j|) D (M/D) _ hD
    (div_nonneg hM hd.le) (fun _ => abs_nonneg _) (fun j => ⟨abs_nonneg _,hcap j⟩)
    (by simpa only [div_mul_cancel₀ M hd.ne'] using hmass)
  intro S hs
  apply sum_abs_le_twice_cut
  intro Y hy
  dsimp only [q]
  rw [sum_comm]
  exact rect U hu Y ((card_le_card hy).trans hs)

-- === RevisedVariance ===
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The omitted-set variance estimate in the revised Section 6. The
signed rectangle condition is the only cancellation hypothesis. -/
theorem omitted_variance (T : Finset V) (D : ℕ) (η A C K : ℝ)
    (lam w : V → ℝ) (f : V → V → ℝ) (hD : 0 < D) (hT : T.card ≤ D)
    (hA : 0 ≤ A) (hC : 1 ≤ C) (hK : 0 ≤ K)
    (hl : ∀ z, 0 ≤ lam z ∧ lam z ≤ 1/C) (hlA : ∀ z, lam z ≤ A/D)
    (hw : ∀ u, 0 ≤ w u ∧ w u ≤ K) (hf : ∀ u z, -1 ≤ f u z ∧ f u z ≤ C)
    (hrow : ∀ u, ∑ z, |f u z| ≤ C*D)
    (rect : ∀ U ⊆ T, ∀ Y : Finset V, Y.card ≤ D → |∑ u ∈ U, ∑ z ∈ Y, f u z| ≤ η*D^2) :
    let p := fun z => revActivation (lam z)
    let Z := fun ω => ∑ u ∈ T, w u*Bernoulli.multiplier p (f u) ω
    Bernoulli.expect p Z = ∑ u ∈ T, w u ∧
      Bernoulli.expect p (fun ω => Z ω^2)-(Bernoulli.expect p Z)^2 ≤
      4*K^2*Real.exp (A*C^2)*A*C*η*D^2 := by
  classical
  intro p Z
  have hp z := activation_odds (lam z) (hl z).1
  let μ := markLaw p (fun z => (hp z).1) (fun z => (hp z).2.1.le)
  let X u := Bernoulli.multiplier p (f u)
  have hx u : μ.mean (X u) = 1 := Bernoulli.expect_multiplier _ _ (fun z => (hp z).2.1)
  have hm : μ.mean Z = ∑ u ∈ T, w u := by
    change μ.mean (fun ω => ∑ u ∈ T, w u*X u ω) = _
    simp only [FiniteLaw.mean_sum_finset,FiniteLaw.mean_smul,hx,mul_one]
  refine ⟨hm,?_⟩
  let s u v := ∑ z, f v z*(lam z*f u z)
  let B := A*C^2
  have hd : (0:ℝ) < D := Nat.cast_pos.mpr hD
  have habs u z : |f u z| ≤ C := abs_le.mpr ⟨by linarith [(hf u z).1],(hf u z).2⟩
  have hcol u z : |lam z*f u z| ≤ (A*C)/D := by
    rw [abs_mul,abs_of_nonneg (hl z).1]
    exact (mul_le_mul (hlA z) (habs u z) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hmass u : ∑ z, |lam z*f u z| ≤ A*C := by
    apply (sum_le_sum (fun z _ => (abs_mul ..).le.trans (mul_le_mul_of_nonneg_right ((abs_of_nonneg (hl z).1).le.trans (hlA z)) (abs_nonneg _)))).trans
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left (hrow u) (div_nonneg hA hd.le)).trans_eq (by field_simp; ring)
  have hB u v : |s u v| ≤ B := by
    apply (abs_sum_le_sum_abs _ _).trans
    simp_rw [abs_mul (f v _)]; apply (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (habs v z) (abs_nonneg _)).trans
    rw [←mul_sum]; exact (mul_le_mul_of_nonneg_left (hmass u) (by linarith)).trans_eq (by dsimp [B]; ring)
  have hsum u : ∑ v ∈ T, |s u v| ≤ 4*(A*C)*η*D := weighted_count T f _ D (A*C) η hD
    (mul_nonneg hA (by linarith)) rect (hcol u) (hmass u)
  have cov u v : μ.mean (fun ω => X u ω*X v ω)-1 ≤ Real.exp B*|s u v| := by
    have hj := (two_moments C hC lam (f u) (f v) hl (hf u) (hf v)).2.2
    have he : μ.mean (fun ω => X u ω*X v ω) ≤ Real.exp (s u v) := by
      apply hj.1.le.trans (hj.2.trans_eq ?_)
      congr 1; apply sum_congr rfl; intro z _; ring
    have t := s u v
    have hneg := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-s u v)) (Real.exp_pos (s u v)).le
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at hneg
    apply (sub_le_sub_right he 1).trans
    apply le_trans (b := s u v*Real.exp (s u v)) (by linarith only [hneg])
    rw [mul_comm (Real.exp B)]
    exact ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB u v))) (abs_nonneg _))
  have hsq (ω) : Z ω^2 = ∑ u ∈ T, ∑ v ∈ T, (w u*w v)*(X u ω*X v ω) := by
    simp only [Z,pow_two,sum_mul,mul_sum,X]; apply sum_congr rfl; intro u _
    apply sum_congr rfl; intro v _; ring
  change μ.mean (fun ω => Z ω^2)-(μ.mean Z)^2 ≤ _
  rw [hm]; simp_rw [hsq]
  simp only [FiniteLaw.mean_sum_finset,FiniteLaw.mean_smul,pow_two,sum_mul,mul_sum,←sum_sub_distrib]
  have hc := sum_le_sum (s := T) (fun u _ => sum_le_sum (s := T) (fun v _ =>
      calc (w u*w v)*μ.mean (fun ω => X u ω*X v ω)-w v*w u =
              (w u*w v)*(μ.mean (fun ω => X u ω*X v ω)-1) := by ring
           _ ≤ (w u*w v)*(Real.exp B*|s u v|) := mul_le_mul_of_nonneg_left (cov u v) (mul_nonneg (hw u).1 (hw v).1)
           _ ≤ (K^2*Real.exp B)*|s u v| := by
             rw [mul_assoc (K^2),sq]
             exact mul_le_mul_of_nonneg_right (mul_le_mul (hw u).2 (hw v).2 (hw v).1 hK) (by positivity)))
  apply hc.trans
  simp_rw [←mul_sum]
  have hc' : 0 ≤ K^2*Real.exp B := by positivity
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun u (_ : u ∈ T) => hsum u)) hc').trans
  simp only [sum_const,nsmul_eq_mul]
  have he : 0 ≤ 4*(A*C)*η*D := by
    have hh := (abs_nonneg _).trans (rect ∅ (empty_subset _) ∅ (by simp))
    have hη : 0 ≤ η := nonneg_of_mul_nonneg_left hh (sq_pos_of_pos hd)
    positivity
  have hend := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hT) he) hc'
  dsimp only [B] at hend ⊢
  convert hend using 1 <;> ring

-- === RevisedWeights ===
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D k R : ℕ} {b M η : ℝ}
  (d : SignedDecomposition G D k R b M η) {L : V → Finset C} (s : ColoringState G L k)

def indices (x : V) : Finset (Option (Finset V)) := insert none ((d.tests x).image some)
noncomputable def threshold (m k τ p b ν : ℝ) := m*k*τ*Real.exp (p*(1-b+ν))
noncomputable def raw (p : ℝ) (c : C) (ω : V → Bool) (x : V) :=
  s.weight x c * Bernoulli.multiplier (fun z => revActivation (markProb s p c z)) (d.beta x) ω
noncomputable def passes (a ν p τ : ℝ) (c : C) (ω : V → Bool) (x : V) : Prop :=
  ∀ i ∈ indices d x, ∑ y ∈ testSet G x i, raw d s p c ω y ≤ threshold (testCoeff V a b i) k τ p b ν
noncomputable def kept (a ν p τ cap : ℝ) (c : C) (ω : V → Bool) (x : V) : ℝ := by
  classical exact if raw d s p c ω x ≤ cap ∧ passes d s a ν p τ c ω x then raw d s p c ω x else 0

theorem index_subset (x : V) (i : Option (Finset V)) (hi : i ∈ indices d x) : testSet G x i ⊆ G.neighborFinset x := by
  cases i with
  | none => rfl
  | some U => exact d.test_subset x U (by simpa [indices] using hi)
theorem index_card (x : V) : (indices d x).card ≤ R+1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans (d.test_count x)) _)

theorem bounds_iff (a τ K : ℝ) : RoundBounds s d.tests a b τ K ↔ (∀ x c, s.weight x c ≤ K) ∧
    ∀ x c, 0 < s.weight x c → ∀ i ∈ indices d x, ∑ y ∈ testSet G x i, s.weight y c ≤ testCoeff V a b i*k*τ := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩; rintro x c hw (_|U) hi
    · exact (h.2 x c hw).2
    · exact (h.2 x c hw).1 U (by simpa [indices] using hi)
  · rintro ⟨hK,ht⟩
    exact ⟨hK,fun x c hc => ⟨fun U hu => ht x c hc (some U) (by simp [indices,hu]),ht x c hc none (by simp [indices])⟩⟩

theorem kept_bounds (a ν p τ cap : ℝ) (hcap : 0 ≤ cap) (hM : 1 ≤ M) (c : C)
    (hl : ∀ z, 0 ≤ markProb s p c z ∧ markProb s p c z ≤ 1/M) (v : V → Bool) (x : V) :
    0 ≤ raw d s p c v x ∧ 0 ≤ kept d s a ν p τ cap c v x ∧
    kept d s a ν p τ cap c v x ≤ raw d s p c v x ∧ kept d s a ν p τ cap c v x ≤ cap := by
  have hr : 0 ≤ raw d s p c v x := mul_nonneg (s.nonneg _ _) ((two_moments M hM _ _ _ hl (d.bounds x) (d.bounds x)).1 v)
  refine ⟨hr,?_⟩
  unfold kept; split
  next h => exact ⟨hr,le_rfl,h.1⟩
  next => exact ⟨le_rfl,hr,hcap⟩

theorem kept_zero (a ν p τ cap : ℝ) (c : C) (v : V → Bool) (x : V) (h : s.weight x c=0) :
    kept d s a ν p τ cap c v x = 0 := by unfold kept; split <;> simp [raw,h]
theorem kept_zero_neighbor (a ν p τ cap : ℝ) (c : C) (v : V → Bool) (x y : V) (h : G.Adj x y) (hv : v y=true) :
    kept d s a ν p τ cap c v x = 0 := by
  have hz : raw d s p c v x = 0 := by
    unfold raw Bernoulli.multiplier
    rw [prod_eq_zero (mem_univ y) (by simp [Bernoulli.factor,hv,d.edges x y h]),mul_zero]
  unfold kept; split <;> simp [hz]

/-- Upper bound for the multiplier after restoring the omitted edge factors. -/
theorem restore_omissions (lam f : V → ℝ) (S : Finset V) (hM : 1 ≤ M)
    (hl : ∀ z, 0 ≤ lam z ∧ lam z ≤ 1/M) (hf : ∀ z, -1 ≤ f z ∧ f z ≤ M) (he : ∀ z ∈ S, f z = -1) (ω : V → Bool) :
    let p z := revActivation (lam z)
    let g z := if z ∈ S then 0 else f z
    Bernoulli.multiplier p f ω ≤ Real.exp (∑ z ∈ S, lam z)*Bernoulli.multiplier p g ω := by
  intro p g
  let t z := if z ∈ S then Real.exp (lam z) else 1
  have hfac z : 0 ≤ Bernoulli.factor (p z) (f z) (ω z) := by
    cases hz : ω z
    · simp only [Bernoulli.factor,Bool.false_eq_true,ite_false,p,(activation_odds _ (hl z).1).2.2]
      have hm : 0 < M := by linarith
      linarith only [mul_le_mul_of_nonneg_right (hf z).2 (hl z).1,(le_div_iff₀ hm).mp (hl z).2]
    · simp [Bernoulli.factor]; linarith [(hf z).1]
  have hh : Bernoulli.multiplier p f ω ≤ ∏ z, (t z*Bernoulli.factor (p z) (g z) (ω z)) := by
    apply Finset.prod_le_prod (fun z _ => hfac z)
    intro z _
    by_cases hz : z ∈ S
    · cases hv : ω z
      · simpa [p,t,g,hz,he z hz,Bernoulli.factor,(activation_odds _ (hl z).1).2.2,add_comm] using Real.add_one_le_exp (lam z)
      · simp [t,g,hz,he z hz,Bernoulli.factor,(Real.exp_pos _).le]
    · simp [t,g,hz]
  apply hh.trans_eq
  rw [prod_mul_distrib]
  congr 1
  simp [t,←Real.exp_sum]

-- === RevisedPretest ===
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D k R : ℕ} {a b M η : ℝ}
  (d : SignedDecomposition G D k R b M η) {L : V → Finset C} (s : ColoringState G L k)

/-- Single-test failure for the raw updated weights of the revision.
The constant is uniform over the state, test and graph order. -/
theorem raw_test_tail (ν p τ K A : ℝ) (ha : 0 < a) (ha₁ : a < 1) (hb : 0 < b) (hb₁ : b < 1)
    (hν : 0 < ν) (hp : 0 < p) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hM : 1 ≤ M) (hη : 0 ≤ η) (hD : 0 < D) (hak : a*D ≤ k) (hdeg : ∀ y, G.degree y ≤ D)
    (hbounds : RoundBounds s d.tests a b τ K) (x : V) (c : C) (hw : 0 < s.weight x c)
    (i : Option (Finset V)) (hi : i ∈ indices d x)
    (hl : ∀ z, 0 ≤ markProb s p c z ∧ markProb s p c z ≤ 1/M) (hmax : ∀ z, markProb s p c z ≤ A/D) :
    Bernoulli.prob (fun z => revActivation (markProb s p c z)) (fun ω =>
      threshold (testCoeff V a b i) k τ p b ν < ∑ y ∈ testSet G x i, raw d s p c ω y) ≤
        4*K^2*Real.exp (A*M^2)*A*M*η/(ν*p*(1-b)*a*τ)^2 := by
  classical
  let T := testSet G x i
  let m := testCoeff V a b i
  let W := m*k*τ
  let lam := markProb s p c
  let π z := revActivation (lam z)
  have hT : T.card ≤ D := (card_le_card (index_subset d x i hi)).trans ((G.card_neighborFinset_eq_degree x).le.trans (hdeg x))
  obtain ⟨S,hS,hrect⟩ := d.omitted T hT
  let f u z := if z ∈ S u then 0 else d.beta u z
  let Z (ω : V → Bool) := ∑ u ∈ T, s.weight u c*Bernoulli.multiplier π (f u) ω
  have hf u z : -1 ≤ f u z ∧ f u z ≤ M := by dsimp only [f]; split <;> first | exact d.bounds u z | constructor <;> linarith
  have hrow u : ∑ z, |f u z| ≤ M*D := by
    apply le_trans _ (d.row_sum u); apply sum_le_sum; intro z _
    dsimp only [f]; split <;> simp [abs_nonneg]
  have hh := omitted_variance T D η A M K lam (fun y => s.weight y c) f hD hT hA hM hK hl hmax
    (fun y => ⟨s.nonneg _ _,hbounds.1 y c⟩) hf hrow hrect
  have hd : (0:ℝ) < D := Nat.cast_pos.mpr hD
  have hk : (0:ℝ) < k := (mul_pos ha hd).trans_le hak
  have hm : 1-b ≤ m := by cases i <;> dsimp only [m,testCoeff] <;> first | rfl | exact (by linarith : 1-b ≤ 1).trans ((le_div_iff₀ ha).mpr (by linarith))
  have hW₀ : (1-b)*a*(D:ℝ)*τ ≤ W := by
    dsimp only [W]; linarith only [mul_le_mul_of_nonneg_right (mul_le_mul hm hak (mul_pos ha hd).le ((sub_pos.mpr hb₁).le.trans hm)) hτ.le]
  have h1b : 0 < 1 - b := sub_pos.mpr hb₁
  have hW : 0 ≤ W := (by positivity : 0 ≤ (1-b)*a*(D:ℝ)*τ).trans hW₀
  have hE : Bernoulli.expect π Z ≤ W := hh.1.le.trans ((bounds_iff d s a τ K).mp hbounds |>.2 x c hw i hi)
  let scale := Real.exp (p*(1-b))
  have hr (v : V → Bool) (y : V) (hy : y ∈ T) : raw d s p c v y ≤ scale*(s.weight y c*Bernoulli.multiplier π (f y) v) := by
    by_cases hzero : s.weight y c=0
    · simp [raw,hzero]
    have hey z (hz : z ∈ S y) : d.beta y z = -1 := by
      rcases hS y hy with he|he
      · simp [he] at hz
      · exact d.edges y z ((G.mem_neighborFinset y z).mp (d.test_subset y _ he hz))
    have hlS : ∑ z ∈ S y, lam z ≤ p*(1-b) := by
      rcases hS y hy with he|he
      · rw [he,sum_empty]; positivity
      · have hsum := (hbounds.2 y c (lt_of_le_of_ne (s.nonneg _ _) (Ne.symm hzero))).1 _ he
        simp only [lam,markProb,←sum_div,←mul_sum]
        apply (div_le_iff₀ hk).mpr
        linarith only [mul_le_mul_of_nonneg_left hsum hp.le,mul_le_mul_of_nonneg_left hτ₁ (mul_nonneg (mul_pos hp (sub_pos.mpr hb₁)).le hk.le)]
    have hx := restore_omissions lam (d.beta y) (S y) hM hl (d.bounds y) hey v
    have hn := (two_moments M hM lam (f y) (f y) hl (hf y) (hf y)).1 v
    exact (mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlS) hn)) (s.nonneg _ _)).trans_eq (by ring)
  let g := ν*p*(1-b)*a*τ
  have hg : 0 < g := by dsimp [g]; positivity
  have hbnd := Bernoulli.chebyshev π (fun z => (activation_odds _ (hl z).1).1) (fun z => (activation_odds _ (hl z).1).2.1.le) Z (mul_pos hg hd)
  apply le_trans _ (hbnd.trans ?_)
  · apply Bernoulli.prob_mono π (fun z => (activation_odds _ (hl z).1).1) (fun z => (activation_odds _ (hl z).1).2.1.le)
    intro v hv
    have hsum := sum_le_sum (fun y hy => hr v y hy)
    rw [←mul_sum] at hsum
    have hx : scale*(Real.exp (ν*p)*W) < scale*Z v := by
      apply lt_of_eq_of_lt _ (hv.trans_le hsum)
      dsimp [threshold,scale,W,m]; rw [←mul_assoc,←Real.exp_add,mul_comm (Real.exp _)]; congr 2 <;> ring
    have hz := (mul_lt_mul_left (Real.exp_pos _)).mp hx
    have hgd : g * (D : ℝ) = (ν * p) * ((1 - b) * a * (D : ℝ) * τ) := by dsimp only [g]; ring
    linarith only [hz,hE,hgd,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (ν*p)) hW,
      mul_le_mul_of_nonneg_left hW₀ (mul_pos hν hp).le]
  · apply (div_le_div_of_nonneg_right hh.2 (sq_nonneg _)).trans_eq
    change _/(g*D)^2 = _/g^2
    field_simp <;> ring

-- === RevisedEvents ===
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D k R : ℕ} {b M η : ℝ}
  (d : SignedDecomposition G D k R b M η) {L : V → Finset C} (s : ColoringState G L k)

noncomputable def badTotal (a ν p τ cap : ℝ) (x : V) (ω : C → V → Bool) : Prop :=
  (∑ c ∈ L x, kept d s a ν p τ cap c (ω c) x) < k*(1-ν*p)

noncomputable def badTest (a ν p τ cap : ℝ) (x : V) (c : C) (i : Option (Finset V))
    (ω : C → V → Bool) : Prop :=
  let T := testSet G x i
  let Lₜ := threshold (testCoeff V a b i) k τ p b ν
  let w := fun y e => kept d s a ν p τ cap e (ω e) y
  (∑ y ∈ T, raw d s p c (ω c) y) ≤ Lₜ ∧
    (1-(1-4*ν)*p)*Lₜ < ∑ y ∈ T, remainingWeight (G := G) w ω c y

noncomputable def badAt (a ν p τ cap : ℝ) (x : V) (ω : C → V → Bool) : Prop :=
  (s.color x = none ∧ badTotal d s a ν p τ cap x ω) ∨
    ∃ c ∈ L x, 0 < s.weight x c ∧ ∃ i ∈ indices d x, badTest d s a ν p τ cap x c i ω

/-- The dependency graph joins distinct vertices with a nonzero coefficient.
Every original edge is already present because its coefficient is -1. -/
def influence : SimpleGraph V where
  Adj x y := x ≠ y ∧ d.beta x y ≠ 0
  symm := fun x y h => ⟨Ne.symm h.1, by rw [d.symm y x]; exact h.2⟩
  loopless := fun x h => h.1 rfl

noncomputable instance : DecidableRel (influence d).Adj := Classical.decRel _

theorem influence_edge {x y : V} (h : G.Adj x y) : (influence d).Adj x y :=
  ⟨h.ne,by rw [d.edges x y h]; norm_num⟩

theorem influence_degree (x : V) : (by classical exact (influence d).degree x) ≤ D^2 := by
  classical
  apply le_trans _ (d.support x)
  apply card_le_card (s := (influence d).neighborFinset x)
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _,((SimpleGraph.mem_neighborFinset _ _ _).mp hy).2⟩

private theorem raw_local (p : ℝ) (x : V) (c : C) (u v : V → Bool)
    (he : ∀ y ∈ roundBall (influence d) x 1, u y = v y) :
    raw d s p c u x = raw d s p c v x := by
  classical
  unfold raw; congr 1
  apply prod_congr rfl
  intro y _
  by_cases hy : y ∈ roundBall (influence d) x 1
  · rw [he y hy]
  · have hxy : x ≠ y := by rintro rfl; exact hy ((roundBall_walk _ _ _ _).mpr ⟨.nil,by simp⟩)
    have hz : d.beta x y = 0 := by by_contra hn; exact hy (roundBall_neighbor _ (show (influence d).Adj x y from ⟨hxy,hn⟩))
    cases hu : u y <;> cases hv : v y <;> simp [Bernoulli.factor,hz]
private theorem kept_local (a ν p τ cap : ℝ) (x : V) (c : C) (u v : V → Bool)
    (he : ∀ y ∈ roundBall (influence d) x 2, u y = v y) :
    kept d s a ν p τ cap c u x = kept d s a ν p τ cap c v x := by
  classical
  have hpass : passes d s a ν p τ c u x ↔ passes d s a ν p τ c v x := by
    unfold passes
    apply forall_congr'; intro i
    by_cases hi : i ∈ indices d x
    · have hh : (∑ y ∈ testSet G x i, raw d s p c u y) = ∑ y ∈ testSet G x i, raw d s p c v y := by
        apply sum_congr rfl
        intro y hy
        have hxy := roundBall_neighbor (influence d) (influence_edge d ((G.mem_neighborFinset _ _).mp (index_subset d x i hi hy)))
        exact raw_local d s p y c u v (fun z hz => he z (roundBall_comp (influence d) hxy hz))
      simp [hh]
    · simp [hi]
  simp only [kept,hpass,raw_local d s p x c u v (fun y hy => he y (roundBall_mono (influence d) x (by decide : 1 ≤ 2) hy))]

private theorem no_offer_local (x : V) (u v : C → V → Bool)
    (he : ∀ y ∈ roundBall (influence d) x 1, ∀ c, u c y = v c y) :
    accepted G u x = none ↔ accepted G v x = none := by
  rw [no_accept_iff,no_accept_iff]
  apply forall_congr'; intro c
  have hx := he x ((roundBall_walk (influence d) x x 1).mpr ⟨.nil,by simp⟩) c
  have hn : (∀ y ∈ G.neighborFinset x, u c y = false) ↔ ∀ y ∈ G.neighborFinset x, v c y = false := by
    apply forall_congr'; intro y
    by_cases hy : y ∈ G.neighborFinset x
    · rw [he y (roundBall_neighbor (influence d) (influence_edge d ((G.mem_neighborFinset _ _).mp hy))) c]
    · simp [hy]
  simp only [offerSet,mem_filter,hx,hn]

/-- Both kinds of bad event at a vertex are determined by marks within
distance three in the coefficient graph. This is a statement about the joint law before any color
has been exposed. -/
theorem bad_at_local (a ν p τ cap : ℝ) (x : V) :
    FiniteLaw.determinedBy (roundBall (influence d) x 3) (fun f : V → C → Bool => badAt d s a ν p τ cap x (fun c y => f y c)) := by
  classical
  intro f g hfg
  let u (c : C) (y : V) := f y c
  let v (c : C) (y : V) := g y c
  have he y (hy : y ∈ roundBall (influence d) x 3) (c : C) : u c y = v c y := congrFun (hfg y hy) c
  have htot : badTotal d s a ν p τ cap x u ↔ badTotal d s a ν p τ cap x v := by
    unfold badTotal
    rw [sum_congr rfl (fun c (_ : c ∈ L x) => kept_local d s a ν p τ cap x c (u c) (v c)
      (fun y hy => he y (roundBall_mono (influence d) x (by decide : 2 ≤ 3) hy) c))]
  have htest (c : C) (i : Option (Finset V)) (hi : i ∈ indices d x) :
      badTest d s a ν p τ cap x c i u ↔ badTest d s a ν p τ cap x c i v := by
    let T := testSet G x i
    have hb y (hy : y ∈ T) := roundBall_neighbor (influence d) (influence_edge d ((G.mem_neighborFinset _ _).mp (index_subset d x i hi hy)))
    have near y (hy : y ∈ T) z (hz : z ∈ roundBall (influence d) y 2) (e : C) := he z (roundBall_comp (influence d) (hb y hy) hz) e
    have hpre y (hy : y ∈ T) := raw_local d s p y c (u c) (v c) (fun z hz => near y hy z
      (roundBall_mono (influence d) y (by decide : 1 ≤ 2) hz) c)
    have hrem y (hy : y ∈ T) : remainingWeight (G := G) (fun z e => kept d s a ν p τ cap e (u e) z) u c y =
        remainingWeight (G := G) (fun z e => kept d s a ν p τ cap e (v e) z) v c y := by
      have hnil := no_offer_local d (G := G) y u v (fun z hz => near y hy z (roundBall_mono (influence d) y (by decide : 1 ≤ 2) hz))
      simp only [remainingWeight,hnil,kept_local d s a ν p τ cap y c (u c) (v c) (fun z hz => near y hy z hz c)]
    dsimp only [badTest]
    rw [sum_congr rfl hpre,sum_congr rfl hrem]
  apply propext
  change badAt d s a ν p τ cap x u ↔ badAt d s a ν p τ cap x v
  unfold badAt
  rw [htot]
  constructor <;> rintro (h|⟨c,hc,hw,i,hi,hh⟩)
  · exact Or.inl h
  · exact Or.inr ⟨c,hc,hw,i,hi,(htest c i hi).mp hh⟩
  · exact Or.inl h
  · exact Or.inr ⟨c,hc,hw,i,hi,(htest c i hi).mpr hh⟩

-- === RevisedSimultaneous ===
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D k R : ℕ} {a b M η : ℝ}
  (d : SignedDecomposition G D k R b M η) {L : V → Finset C} (s : ColoringState G L k)

theorem dependency_count (x : V) : (by classical exact
    (univ.filter fun y => ¬Disjoint (roundBall (influence d) x 3) (roundBall (influence d) y 3)).card) ≤ (D+1)^12 := by
  classical
  let H := influence d
  apply (card_le_card (t := roundBall H x 6) ?_).trans ((roundBall_card H (D^2) (influence_degree d) x 6).trans ?_)
  · intro y hy
    obtain ⟨z,hboth⟩ := not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hy).2
    obtain ⟨hx,hz⟩ := mem_inter.mp hboth
    obtain ⟨p,hp⟩ := (roundBall_walk H y z 3).mp hz
    exact roundBall_comp H hx ((roundBall_walk H z y 3).mpr ⟨p.reverse,by simpa using hp⟩)
  · have hh : D^2+1 ≤ (D+1)^2 := by rw [add_sq]; omega
    exact (Nat.pow_le_pow_left hh 6).trans_eq (by rw [←pow_mul])

/-- The union bound counts only colors in the vertex's original list. -/
theorem round_vertex_failure (ν p τ cap r : ℝ) (hr : 0 ≤ r) (q : C → FiniteLaw (V → Bool))
    (hc : ∀ x, (L x).card = k)
    (htot : ∀ x, s.color x = none → (FiniteLaw.independent q).chance (badTotal d s a ν p τ cap x) ≤ r)
    (htest : ∀ x c, 0 < s.weight x c → ∀ i ∈ indices d x,
      (FiniteLaw.independent q).chance (badTest d s a ν p τ cap x c i) ≤ r) (x : V) :
    (FiniteLaw.independent q).chance (badAt d s a ν p τ cap x) ≤ (1+k*((R:ℝ)+1))*r := by
  classical
  let μ := FiniteLaw.independent q
  let t := badTotal d s a ν p τ cap x
  let e := badTest d s a ν p τ cap x
  have empty_le : μ.chance (fun _ => False) ≤ r := by simpa [FiniteLaw.chance,FiniteLaw.mean_const] using hr
  have ht : μ.chance (fun ω => s.color x = none ∧ t ω) ≤ r := by
    by_cases h : s.color x = none
    · simpa only [h,true_and] using htot x h
    · simpa only [h,false_and] using empty_le
  have he (c : C) : μ.chance (fun ω => 0 < s.weight x c ∧ ∃ i ∈ indices d x, e c i ω) ≤ ((R:ℝ)+1)*r := by
    by_cases h : 0 < s.weight x c
    · simp only [h,true_and]
      apply (μ.chance_exists_le _ _).trans
      apply (sum_le_sum (htest x c h)).trans
      simp only [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hr
      exact_mod_cast index_card d x
    · simp only [h,false_and]
      exact empty_le.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) R) hr])
  apply (μ.chance_or_le _ _).trans
  apply (add_le_add ht ((μ.chance_exists_le _ _).trans (sum_le_sum (fun c _ => he c)))).trans
  simp [hc]; ring_nf; rfl

/-- The positive-mass mark outcome meets every tested inequality and
uses only entries having positive current weight. -/
theorem exists_round_marks (ν p τ cap κ : ℝ)
    (h₀ : ∀ c y, 0 ≤ revActivation (markProb s p c y)) (h₁ : ∀ c y, revActivation (markProb s p c y) ≤ 1)
    (hdeg : ∀ y, G.degree y ≤ D) (hk : k ≤ 2*D)
    (hcut : ((D:ℝ)+1)^12*(1+2*D*(R+1))*Real.exp (-κ*D) ≤ 1/4)
    (hbad : ∀ x, (FiniteLaw.independent (fun c => markLaw _ (h₀ c) (h₁ c))).chance (badAt d s a ν p τ cap x) ≤
      (1+k*((R:ℝ)+1))*Real.exp (-κ*D)) :
    ∃ ω : C → V → Bool, (∀ x c, ω c x = true → 0 < s.weight x c) ∧
      ∀ x, ¬badAt d s a ν p τ cap x ω := by
  classical
  let π c y := revActivation (markProb s p c y)
  let q x := markLaw (fun c => π c x) (fun c => h₀ c x) (fun c => h₁ c x)
  let μ := FiniteLaw.independent q
  let A x (f : V → C → Bool) := badAt d s a ν p τ cap x (fun c y => f y c)
  let r := (1+2*(D:ℝ)*(R+1))*Real.exp (-κ*D)
  let N := ((D:ℝ)+1)^12
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hN : 1 ≤ N := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) D])
  have hsmall : N*r ≤ 1/4 := by dsimp only [N,r]; linarith only [hcut]
  have hprob x : μ.chance (A x) ≤ r := by
    have ht := FiniteLaw.mean_transpose_marks π h₀ h₁
      (fun ω => if badAt d s a ν p τ cap x ω then (1:ℝ) else 0)
    apply le_trans _ ((hbad x).trans ?_)
    · apply le_of_eq
      unfold FiniteLaw.chance
      convert ht using 2
    · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      gcongr
      exact_mod_cast hk
  obtain ⟨f,hf,hs⟩ := FiniteLaw.coordinate_lll_small_mass q A (fun x => roundBall (influence d) x 3)
    (bad_at_local d s a ν p τ cap) (fun x => by linarith only [hprob x,hsmall,mul_le_mul_of_nonneg_right hN hr]) (by
      intro x
      apply (sum_le_sum (fun y _ => hprob y)).trans
      simp only [sum_const,nsmul_eq_mul]
      apply le_trans _ hsmall
      apply mul_le_mul_of_nonneg_right _ hr
      dsimp only [N]
      exact_mod_cast dependency_count d x)
  refine ⟨fun c x => f x c,?_,hs⟩
  intro x c hm
  apply lt_of_le_of_ne (s.nonneg x c)
  intro hz
  apply hf.ne'
  apply prod_eq_zero (mem_univ x)
  apply prod_eq_zero (mem_univ c)
  simp [hm,π,revActivation,markProb,←hz,Bernoulli.mass]

-- === RevisedCoverage ===
open Finset
variable {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]

/-- One exposure in the revised Lemma 2.2. Only a nonnegative gain and
its second moment enter the exponential estimate. -/
theorem centered_gain (q : FiniteLaw Ω) (H W : Ω → ℝ) (B θ : ℝ) (hθ : 0 ≤ θ)
    (h : ∀ x, 0 ≤ H x-B ∧ H x-B ≤ W x) :
    q.mean (fun x => Real.exp (θ*(q.mean H-H x))) ≤ Real.exp (θ^2/2*q.mean (fun x => W x^2)) := by
  let Y (x : Ω) := H x-B
  have hm : q.mean Y = q.mean H-B := by simp [Y,FiniteLaw.mean_sub]
  let c := θ^2/2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpoint x : Real.exp (-θ*Y x) ≤ 1-θ*Y x+c*W x^2 := by
    apply (bernstein_exp_bound (-θ*Y x) 0 (by have ht := mul_nonneg hθ (h x).1; dsimp [Y]; linarith) (by norm_num)).trans
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h x).1 (h x).2 2) hc
    dsimp only [c,Y] at *; linarith
  have ht := q.mean_mono hpoint
  rw [FiniteLaw.mean_add,FiniteLaw.mean_sub,FiniteLaw.mean_const,FiniteLaw.mean_smul,FiniteLaw.mean_smul] at ht
  have he x : Real.exp (θ*(q.mean H-H x)) = Real.exp (θ*q.mean Y)*Real.exp (-θ*Y x) := by
    rw [←Real.exp_add,hm]; dsimp [Y]; congr 1; ring
  simp_rw [he]
  rw [FiniteLaw.mean_smul]
  apply (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans
  have hb := Real.add_one_le_exp (-θ*q.mean Y+c*q.mean (fun x => W x^2))
  apply (mul_le_mul_of_nonneg_left (by linarith only [hb] : 1-θ*q.mean Y+c*q.mean (fun x => W x^2) ≤ Real.exp (-θ*q.mean Y+c*q.mean (fun x => W x^2))) (Real.exp_pos (θ*q.mean Y)).le).trans_eq
  rw [←Real.exp_add]; congr 1; change θ*q.mean Y+(-θ*q.mean Y+c*q.mean (fun x => W x^2)) = c*q.mean (fun x => W x^2); ring

/-- The revised independent-union lower tail with denominator 2V. -/
theorem union_lower_tail_of_bound (ps : List (FiniteLaw (Finset V))) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (t v : ℝ) (ht : 0 < t) :
    let W := setWeight w
    (ps.map fun q => q.mean (fun S => W S^2)).sum ≤ v → 0 < v → coverageAverage ps (fun S => if W S ≤ coverageAverage ps W ∅-t then 1 else 0) ∅ ≤ Real.exp (-t^2/(2*v)) := by
  intro W hvv hv
  let θ := t/v
  have hθ : 0 ≤ θ := (div_pos ht hv).le
  let c := θ^2/2
  have mgf (qs : List (FiniteLaw (Finset V))) (U : Finset V) :
      coverageAverage qs (fun S => Real.exp (-θ*W S)) U ≤
      Real.exp (-θ*coverageAverage qs W U + c*(qs.map fun q => q.mean (fun S => W S^2)).sum) := by
    induction qs generalizing U with
    | nil => simp [coverageAverage]
    | cons q qs ih =>
      let H S := coverageAverage qs W (U ∪ S)
      let z := (qs.map fun q => q.mean (fun S => W S^2)).sum
      have hg := centered_gain q H W (coverageAverage qs W U) θ hθ (fun S =>
        ⟨sub_nonneg.mpr (gain_bounds qs w hw U S).1,(gain_bounds qs w hw U S).2⟩)
      change q.mean (fun S => coverageAverage qs (fun X => Real.exp (-θ*W X)) (U ∪ S)) ≤
        Real.exp (-θ*q.mean H+c*(q.mean (fun S => W S^2)+z))
      apply (q.mean_mono (fun S => ih (U ∪ S))).trans
      have he S : Real.exp (-θ*H S+c*z) = Real.exp (-θ*q.mean H+c*z)*Real.exp (θ*(q.mean H-H S)) := by
        rw [←Real.exp_add]; congr 1; ring
      change q.mean (fun S => Real.exp (-θ*H S+c*z)) ≤ _
      simp_rw [he]
      rw [FiniteLaw.mean_smul]
      apply (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le).trans_eq
      rw [←Real.exp_add]; congr 1; dsimp only [c]; ring
  let m := coverageAverage ps W ∅
  have hmark (S : Finset V) : (if W S ≤ m-t then (1:ℝ) else 0) ≤ Real.exp (θ*(m-t))*Real.exp (-θ*W S) := by
    rw [←Real.exp_add]; split
    next h => apply Real.one_le_exp_iff.mpr; linarith only [mul_le_mul_of_nonneg_left h hθ]
    next => exact (Real.exp_pos _).le
  apply (coverage_mono ps hmark ∅).trans
  rw [coverage_smul]
  have hmg : coverageAverage ps (fun S => Real.exp (-θ*W S)) ∅ ≤ Real.exp (-θ*m+c*v) :=
    (mgf ps ∅).trans (Real.exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_left hvv (by positivity)) _))
  apply (mul_le_mul_of_nonneg_left hmg (Real.exp_pos _).le).trans_eq
  rw [←Real.exp_add]; congr 1
  change θ*(m-t)+(-θ*m+c*v) = -t^2/(2*v)
  dsimp [θ,c]; field_simp; ring
theorem union_lower_tail (ps : List (FiniteLaw (Finset V))) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (t : ℝ) (ht : 0 < t) :
    let W := setWeight w
    let v := (ps.map fun q => q.mean (fun S => W S^2)).sum
    0 < v → coverageAverage ps (fun S => if W S ≤ coverageAverage ps W ∅-t then 1 else 0) ∅ ≤ Real.exp (-t^2/(2*v)) := by
  intro W v hv
  exact union_lower_tail_of_bound ps w hw t v ht le_rfl hv

-- === RevisedOffers ===
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V]

private theorem no_activation (lam : ℝ) (h : 0 ≤ lam) :
    1-revActivation lam = (1+lam)⁻¹ ∧ Real.exp (-lam) ≤ 1-revActivation lam := by
  have hp : 0 < 1+lam := by linarith
  have he : 1-revActivation lam=(1+lam)⁻¹ := by unfold revActivation; field_simp
  refine ⟨he,?_⟩
  rw [he,Real.exp_neg]
  exact inv_anti₀ hp (by simpa [add_comm] using Real.add_one_le_exp lam)

private theorem only_one_hit (l : List C) (lam h : C → ℝ) (ν : ℝ) (hl : ∀ d, 0 ≤ lam d)
    (h_upper : ∀ d ∈ l, h d ≤ revActivation (lam d))
    (h_lower : ∀ d ∈ l, revActivation (lam d)*Real.exp (-ν) ≤ h d) :
    (l.map lam).sum * Real.exp (-ν) * (l.map (fun d => 1-revActivation (lam d))).prod ≤
      1-(l.map (fun d => 1-h d)).prod := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have hrest := ih (fun e he => h_upper e (List.mem_cons_of_mem d he)) (fun e he => h_lower e (List.mem_cons_of_mem d he))
    have hd := h_lower d (List.mem_cons_self ..)
    have hd' := h_upper d (List.mem_cons_self ..)
    let t := (l.map (fun e => 1-revActivation (lam e))).prod
    have ht0 : 0 ≤ t := List.prod_nonneg (by simpa using fun e (_ : e ∈ l) => sub_nonneg.mpr (activation_odds _ (hl e)).2.1.le)
    have prod_one (s : List C) : (s.map (fun e => 1-revActivation (lam e))).prod ≤ 1 := by
      induction s with
      | nil => simp
      | cons e s ih =>
        simp only [List.map_cons,List.prod_cons]
        exact (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (activation_odds _ (hl e)).2.1.le)).trans
          (by simpa using sub_le_self (1:ℝ) (activation_odds _ (hl e)).1)
    have ht1 : t ≤ 1 := prod_one l
    have hnd := (activation_odds (lam d) (hl d)).2.1
    have hid : lam d*(1-revActivation (lam d)) = revActivation (lam d) := by rw [(no_activation _ (hl d)).1]; rfl
    have hhit : 0 ≤ h d := (mul_nonneg (activation_odds _ (hl d)).1 (Real.exp_pos _).le).trans hd
    have hsum : 0 ≤ (l.map lam).sum := List.sum_nonneg (by simpa using fun e (_ : e ∈ l) => hl e)
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    change (lam d+_)*Real.exp (-ν)*((1-revActivation (lam d))*t) ≤ _
    have hx := mul_le_mul_of_nonneg_right hrest (sub_nonneg.mpr (hd'.trans hnd.le))
    have hy := mul_le_mul_of_nonneg_right (sub_le_sub_left hd' 1)
      (mul_nonneg (mul_nonneg hsum (Real.exp_pos (-ν)).le) ht0)
    have hz := (mul_le_mul_of_nonneg_right hd ht0).trans ((mul_le_mul_of_nonneg_left ht1 hhit).trans_eq (mul_one _))
    change _*_*t ≤ _ at hrest
    change _*_*t*(1-h d) ≤ _ at hx
    linarith only [hx,hy,hz,congrArg (fun z => z*Real.exp (-ν)*t) hid]

/-- The conditional offer estimate of Lemma 6.4. The list comprises the
colors other than the exposed one. The product is the probability of
no offer at x under their independent laws. -/
theorem another_offer (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (l : List C)
    (lam : C → V → ℝ) (hl : ∀ d z, 0 ≤ lam d z) (x : V) (hx : x ∈ T)
    (ν p : ℝ) (hν : ν ≤ 1/32) (hp : 0 < p) (hpν : p ≤ ν)
    (hlo : (1-ν)*p ≤ (l.map (fun d => lam d x)).sum)
    (hhi : (l.map (fun d => lam d x)).sum ≤ p)
    (hN : ∀ d ∈ l, 0 < lam d x → ∑ y ∈ G.neighborFinset x, lam d y ≤ ν) :
    let q d := offerLaw G T (fun y => revActivation (lam d y)) (fun y => (activation_odds _ (hl d y)).1)
      (fun y => (activation_odds _ (hl d y)).2.1.le)
    (1-3*ν)*p ≤ 1-(l.map (fun d => 1-hitProbability (q d) x)).prod := by
  intro q
  let π d y := revActivation (lam d y)
  have h₀ d y : 0 ≤ π d y := (activation_odds _ (hl d y)).1
  have h₁ d y : π d y ≤ 1 := (activation_odds _ (hl d y)).2.1.le
  have hq d := offer_probability G T (π d) (h₀ d) (h₁ d) x hx
  have upper d : hitProbability (q d) x ≤ π d x := by
    rw [show hitProbability (q d) x = _ from hq d]
    apply mul_le_of_le_one_right (h₀ d x)
    exact Finset.prod_le_one (fun y _ => sub_nonneg.mpr (h₁ d y)) (fun y _ => sub_le_self _ (h₀ d y))
  have lower d (hd : d ∈ l) : π d x*Real.exp (-ν) ≤ hitProbability (q d) x := by
    rw [show hitProbability (q d) x = _ from hq d]
    by_cases hh : 0 < lam d x
    · apply mul_le_mul_of_nonneg_left _ (h₀ d x)
      apply (Real.exp_le_exp.mpr (neg_le_neg (hN d hd hh))).trans
      rw [←sum_neg_distrib,Real.exp_sum]
      exact Finset.prod_le_prod (fun y _ => (Real.exp_pos _).le) (fun y _ => (no_activation _ (hl d y)).2)
    · have hz := le_antisymm (le_of_not_gt hh) (hl d x)
      simp [π,revActivation,hz]
  have prodBound (s : List C) : Real.exp (-(s.map (fun d => lam d x)).sum) ≤ (s.map (fun d => 1-π d x)).prod := by
    induction s with
    | nil => simp
    | cons d s ih =>
      simp only [List.map_cons,List.sum_cons,List.prod_cons,neg_add,Real.exp_add]
      exact mul_le_mul (no_activation _ (hl d x)).2 ih (Real.exp_pos _).le (sub_nonneg.mpr (h₁ d x))
  have ht := only_one_hit l (fun d => lam d x) (fun d => hitProbability (q d) x) ν (fun d => hl d x) (fun d _ => upper d) lower
  apply le_trans _ ht
  let m := (l.map (fun d => lam d x)).sum
  have hm : 0 ≤ m := List.sum_nonneg (by simpa using fun d (_ : d ∈ l) => hl d x)
  have hh := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (neg_le_neg hhi)).trans (prodBound l)) (mul_nonneg hm (Real.exp_pos (-ν)).le)
  apply le_trans _ hh
  rw [mul_assoc,←Real.exp_add]
  have hn := hp.le.trans hpν
  have hcoef : 0 ≤ 1-ν-p := by linarith
  have hcoef' : 1-ν-p ≤ Real.exp (-ν + -p) := by linarith only [Real.add_one_le_exp (-ν + -p)]
  apply le_trans _ (mul_le_mul hlo hcoef' hcoef hm)
  nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hpν),mul_nonneg (mul_nonneg hp.le hn) (add_nonneg hn hp.le)]

-- === RevisedRemaining ===
open Finset

private theorem list_sum_map_mono {C : Type*} (l : List C) {f g : C → ℝ}
    (h : ∀ d ∈ l, f d ≤ g d) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h _ (List.mem_cons_self ..)) (ih (fun j hj => h j (List.mem_cons_of_mem d hj)))

/-- Fixed-color estimate in Lemma 6.4 with the actual offer distributions
of all other colors, after fixing the exposed color. A bounds Δ times
each individual mark probability; K bounds the retained weights. -/
theorem fixed_offer_tail {V C : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (others : List C) (D : ℕ)
    (lam₀ : C → V → ℝ) (h₀ : ∀ d x, 0 ≤ lam₀ d x) (w : V → ℝ)
    (p ν L A K : ℝ) (hD : 0 < D) (hT : T.card ≤ D) (hp : 0 < p) (hpν : p ≤ ν) (hν : ν ≤ 1/32)
    (hL : 0 < L) (hA : 0 ≤ A) (hK : 0 ≤ K) (hw : ∀ x, 0 ≤ w x) (hcap : ∀ x ∈ T, w x ≤ K)
    (hout : ∀ x ∉ T, w x = 0) (hmass : setWeight w univ ≤ L)
    (hmax : ∀ d ∈ others, ∀ x ∈ T, lam₀ d x ≤ A/D)
    (hsum : ∀ x ∈ T, (others.map (fun d => lam₀ d x)).sum ≤ p)
    (hrem : ∀ x, 0 < w x → (1-ν)*p ≤ (others.map (fun d => lam₀ d x)).sum)
    (hneigh : ∀ d ∈ others, ∀ x ∈ T, 0 < lam₀ d x → ∑ y ∈ G.neighborFinset x, lam₀ d y ≤ ν) :
    let π d y := revActivation (lam₀ d y)
    let laws := others.map fun d => offerLaw G T (π d) (fun y => (activation_odds _ (h₀ d y)).1) (fun y => (activation_odds _ (h₀ d y)).2.1.le)
    let u := ν*p*L
    let V₁ := (1+K^2*(1+A)*p)*D
    coverageAverage laws (fun S => if (1-(1-4*ν)*p)*L < setWeight w univ-setWeight w S then 1 else 0) ∅ ≤
      Real.exp (-u^2/(2*V₁)) := by
  classical
  intro π laws u V₁
  have hzero d y : 0 ≤ π d y := (activation_odds _ (h₀ d y)).1
  have hone d y : π d y ≤ 1 := (activation_odds _ (h₀ d y)).2.1.le
  have hpi d y : π d y ≤ lam₀ d y := div_le_self (h₀ d y) (by linarith [h₀ d y])
  let q d := offerLaw G T (π d) (hzero d) (hone d)
  let lam d := ∑ x ∈ T, lam₀ d x
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hν' : 0 ≤ 1-ν := by linarith
  have nonneg d : 0 ≤ lam d := sum_nonneg (fun x _ => h₀ d x)
  have hsingle d (hm : d ∈ others) : lam d ≤ A := by
    apply (sum_le_sum (fun x hx => hmax d hm x hx)).trans
    simp only [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hT) (div_nonneg hA hd.le)).trans_eq
      (by field_simp)
  have hcomm (l : List C) : (l.map lam).sum = ∑ x ∈ T, (l.map (fun d => lam₀ d x)).sum := by
    induction l with
    | nil => simp
    | cons d l ih => simp [lam,sum_add_distrib,ih]
  have htotal : (others.map lam).sum ≤ p*D := by
    rw [hcomm]
    apply (sum_le_sum hsum).trans
    simpa [mul_comm] using mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hT) hp.le
  have hscale (l : List C) (a : ℝ) (f : C → ℝ) : (l.map (fun d => a*f d)).sum = a*(l.map f).sum := by
    induction l with
    | nil => simp
    | cons d l ih => simp [ih,mul_add]
  have hmo d := offer_law_moments G T (π d) (hzero d) (hone d) w K hw hK hcap
  have hv : (laws.map (fun Q => Q.mean (fun S => setWeight w S^2))).sum ≤ V₁ := by
    change ((others.map q).map _).sum ≤ V₁
    rw [List.map_map]
    apply (list_sum_map_mono others (g := fun d => (K^2*(1+A))*lam d) (fun d hm => ?_)).trans
    · rw [hscale]
      have hh := mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ K^2*(1+A))
      dsimp only [V₁]; linarith
    · apply (hmo d).2.trans
      have hsumπ : (∑ x ∈ T, π d x) ≤ lam d := sum_le_sum (fun x _ => hpi d x)
      have hnπ : 0 ≤ ∑ x ∈ T, π d x := sum_nonneg (fun x _ => hzero d x)
      have hsq := mul_le_mul hsumπ (hsumπ.trans (hsingle d hm)) hnπ (nonneg d)
      apply mul_le_mul_of_nonneg_left (by nlinarith only [hsq,hsumπ] : (∑ x ∈ T, π d x)+(∑ x ∈ T, π d x)^2 ≤ (1+A)*lam d) (sq_nonneg K) |>.trans_eq
      ring
  have hcov : (1-3*ν)*p*setWeight w univ ≤ coverageAverage laws (setWeight w) ∅ := by
    rw [union_expected_weight]; simp only [setWeight,not_mem_empty,ite_false,mul_sum]
    apply sum_le_sum; intro x _
    by_cases hh : 0 < w x
    · have hxT : x ∈ T := by by_contra hn; exact hh.ne' (hout x hn)
      have hprob := another_offer G T others lam₀ h₀ x hxT ν p hν hp hpν (hrem x hh) (hsum x hxT)
        (fun d hd => hneigh d hd x hxT)
      rw [mul_comm _ (w x)]
      dsimp only [laws]; rw [List.map_map]
      exact mul_le_mul_of_nonneg_left hprob (hw x)
    · simp [le_antisymm (le_of_not_gt hh) (hw x)]
  have hνp : 0 < ν := hp.trans_le hpν
  have hcoef : 0 ≤ 1-(1-3*ν)*p := by nlinarith only [hν,hpν,mul_nonneg (hp.le.trans hpν) hp.le]
  have hupper : setWeight w univ-coverageAverage laws (setWeight w) ∅ ≤ (1-(1-3*ν)*p)*L := by
    linarith only [hcov,mul_le_mul_of_nonneg_left hmass hcoef]
  apply le_trans _ (union_lower_tail_of_bound laws w hw u V₁ (by dsimp [u]; positivity) hv (by dsimp [V₁]; positivity))
  apply coverage_mono; intro S
  split
  next h =>
    have hh : setWeight w S ≤ coverageAverage laws (setWeight w) ∅-u := by dsimp [u]; linarith only [h,hupper]
    simp [hh]
  next => split <;> norm_num

-- === RevisedStateOffers ===
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D k R : ℕ} {a b M η : ℝ}
  (d : SignedDecomposition G D k R b M η) {L : V → Finset C} (s : ColoringState G L k)

/-- Lemma 6.4 with the actual mark probabilities and retained weights.
Integrating over the exposed marks gives the joint bad-test probability. -/
theorem state_offer_tail (ν p τ K cap A : ℝ) (ha : 0 < a) (hp : 0 < p) (hpν : p ≤ ν)
    (hν : ν ≤ 1/32) (hpa : p = a*ν) (hτ : τ ≤ 1) (hc : 0 ≤ cap) (hA : 0 ≤ A)
    (hM : 1 ≤ M) (hk : 0 < k) (hD : 0 < D) (hdeg : ∀ y, G.degree y ≤ D)
    (hbounds : RoundBounds s d.tests a b τ K)
    (h₀ : ∀ c y, 0 ≤ markProb s p c y) (h₁ : ∀ c y, markProb s p c y ≤ 1/M)
    (hmax : ∀ c y, markProb s p c y ≤ A/D) (hmark : ∀ c y, markProb s p c y ≤ ν*p)
    (x : V) (c : C) (i : Option (Finset V)) (hi : i ∈ indices d x)
    (hL : 0 < threshold (testCoeff V a b i) k τ p b ν) :
    let q := fun e => markLaw (fun y => revActivation (markProb s p e y)) (fun y => (activation_odds _ (h₀ e y)).1) (fun y => (activation_odds _ (h₀ e y)).2.1.le)
    let l := threshold (testCoeff V a b i) k τ p b ν
    let u := ν*p*l
    (FiniteLaw.independent q).chance (badTest d s a ν p τ cap x c i) ≤
      Real.exp (-u^2/(2*((1+cap^2*(1+A)*p)*D))) := by
  classical
  intro q l u
  let π := markProb s p
  let T := testSet G x i
  let others := (univ.erase c).toList
  let w (v : V → Bool) (y : V) := if y ∈ T then kept d s a ν p τ cap c v y else 0
  let pass (v : V → Bool) := (∑ y ∈ T, raw d s p c v y) ≤ l
  have hb := kept_bounds d s a ν p τ cap hc hM c (fun z => ⟨h₀ c z,h₁ c z⟩)
  have hw v y : 0 ≤ w v y := by dsimp [w]; split <;> first | exact (hb v y).2.1 | rfl
  have hout v y (hy : y ∉ T) : w v y = 0 := by simp [w,hy]
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hsum (y : V) : (∑ e, π e y) = if s.color y = none then p else 0 := by
    simp only [π,markProb,←sum_div,←mul_sum]
    split
    next h => rw [s.total y h]; field_simp
    next h => simp [s.painted y _ h]
  have hlist (y : V) : (others.map (fun e => π e y)).sum + π c y = ∑ e, π e y := by
    have haux : ∀ (l : List C), l.Nodup → (l.map (fun e => π e y)).sum = ∑ e ∈ l.toFinset, π e y := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hnd
        obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simpa using ha), ih hnd']
    rw [haux others (Finset.nodup_toList _), show others.toFinset = univ.erase c by ext e; simp [others]]
    exact sum_erase_add _ _ (mem_univ _)
  have hT := (card_le_card (index_subset d x i hi)).trans ((G.card_neighborFinset_eq_degree x).le.trans (hdeg x))
  have hn (e : C) (y : V) (hy : 0 < π e y) : ∑ z ∈ G.neighborFinset y, π e z ≤ ν := by
    have hy' : 0 < s.weight y e := lt_of_le_of_ne (s.nonneg _ _) (by intro h; simp [π,markProb,←h] at hy)
    rw [show (∑ z ∈ G.neighborFinset y, π e z) = p*(∑ z ∈ G.neighborFinset y, s.weight z e)/k by
      simp [π,markProb,←sum_div,←mul_sum]]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hbounds.2 y e hy').2 hp.le) hk'.le).trans
    have he : p*(1/a*(k:ℝ)*τ)/k = ν*τ := by rw [hpa]; field_simp; ring
    rw [he]; simpa using mul_le_mul_of_nonneg_left hτ (hp.le.trans hpν)
  have htail := unexpose_remaining_tail G q c T w hw hout pass ((1-(1-4*ν)*p)*l) _ (Real.exp_pos _).le (by
    intro v hv
    apply fixed_offer_tail G T others D π h₀ (w v) p ν l A cap
      hD hT hp hpν hν hL hA hc (hw v) (fun y hy => by simpa [w,hy] using (hb v y).2.2.2)
      (hout v)
    · change (∑ y, w v y) ≤ l
      simp only [w,←sum_filter,filter_mem_eq_inter,univ_inter]
      exact (sum_le_sum (fun y _ => (hb v y).2.2.1)).trans hv
    · exact fun e _ y _ => hmax e y
    · intro y _
      have hh := hlist y
      rw [hsum] at hh
      split at hh <;> linarith only [hh,h₀ c y,hp]
    · intro y hy
      have hyT : y ∈ T := by by_contra h; simp [w,h] at hy
      have hcol : s.color y = none := by
        by_contra h
        simp [w,hyT,kept_zero d s a ν p τ cap c v y (s.painted y c h)] at hy
      have hh := hlist y
      rw [hsum,if_pos hcol] at hh
      linarith only [hh,hmark c y]
    · exact fun e _ y _ hy => hn e y hy)
  apply le_trans _ htail
  apply (FiniteLaw.independent q).mean_mono
  intro ω
  have he : (∑ y ∈ T, if accepted G ω y = none then w (ω c) y else 0) =
      ∑ y ∈ T, remainingWeight (G := G) (fun z e => kept d s a ν p τ cap e (ω e) z) ω c y :=
    sum_congr rfl (fun y hy => by simp only [w,if_pos hy,remainingWeight])
  by_cases h : badTest d s a ν p τ cap x c i ω
  · have hh : (1-(1-4*ν)*p)*l < ∑ y ∈ T, if accepted G ω y = none then w (ω c) y else 0 := by rw [he]; exact h.2
    simp [h,show pass (ω c) from h.1,hh]
  · simp [h]; split <;> norm_num

-- === RevisedRetention ===
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D k R : ℕ} {a b M η : ℝ}
  (d : SignedDecomposition G D k R b M η) {L : V → Finset C} (s : ColoringState G L k)

/-- Expectation after discarding an oversize entry or an entry failing
any of the raw-weight tests. This proves the loss used in Lemma 6.3. -/
theorem retained_mean (ν p τ K cap A σ : ℝ) (hc : 0 < cap) (hM : 1 ≤ M) (hD : 0 < D)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (c : C) (x : V)
    (hweight : s.weight x c ≤ K) (hνp : 0 ≤ ν*p)
    (hl : ∀ z, 0 ≤ markProb s p c z ∧ markProb s p c z ≤ 1/M)
    (hmax : ∀ z, markProb s p c z ≤ A/D) (hcut : K^2*Real.exp (A*M^2)/cap ≤ ν*p/8)
    (hcost : cap*((R:ℝ)+1)*σ ≤ ν*p/8)
    (htests : 0 < s.weight x c → ∀ i ∈ indices d x,
      Bernoulli.prob (fun z => revActivation (markProb s p c z)) (fun ω => threshold (testCoeff V a b i) k τ p b ν <
        ∑ y ∈ testSet G x i, raw d s p c ω y) ≤ σ) :
    let π z := revActivation (markProb s p c z)
    let μ := markLaw π (fun z => (activation_odds _ (hl z).1).1) (fun z => (activation_odds _ (hl z).1).2.1.le)
    s.weight x c-ν*p/4 ≤ μ.mean (fun ω => kept d s a ν p τ cap c ω x) := by
  classical
  intro π μ
  by_cases hw : 0 < s.weight x c
  swap
  · have hz := le_antisymm (le_of_not_gt hw) (s.nonneg _ _)
    simp_rw [kept_zero d s a ν p τ cap c _ x hz]
    rw [hz,FiniteLaw.mean_const]; linarith
  let X := Bernoulli.multiplier π (d.beta x)
  let Y := fun ω => raw d s p c ω x
  have hx : μ.mean X = 1 := Bernoulli.expect_multiplier _ _ (fun z => (activation_odds _ (hl z).1).2.1)
  have hy : μ.mean Y = s.weight x c := by dsimp [Y,raw]; rw [FiniteLaw.mean_smul]; change _*μ.mean X = _; rw [hx,mul_one]
  have hd : (0:ℝ) < D := Nat.cast_pos.mpr hD
  have hvar : (∑ z, (d.beta x z)^2*(π z/(1-π z))) ≤ A*M^2 := by
    have hpoint z : (d.beta x z)^2*(π z/(1-π z)) ≤ (A/D*M)*|d.beta x z| := by
      dsimp only [π]; rw [(activation_odds _ (hl z).1).2.2]
      have hab : |d.beta x z| ≤ M := abs_le.mpr ⟨by linarith [(d.bounds x z).1],(d.bounds x z).2⟩
      calc _ = (markProb s p c z*|d.beta x z|)*|d.beta x z| := by rw [mul_assoc,←sq,sq_abs]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (hmax z) hab (abs_nonneg _) (div_nonneg hA hd.le)) (abs_nonneg _)
    apply (sum_le_sum (fun z _ => hpoint z)).trans
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left (d.row_sum x) (by positivity)).trans_eq (by field_simp <;> ring)
  have hxx := (Bernoulli.expect_multiplier_sq_le π (d.beta x) (fun z => (activation_odds _ (hl z).1).1)
    (fun z => (activation_odds _ (hl z).1).2.1)).trans (Real.exp_le_exp.mpr hvar)
  have hy2 : μ.mean (fun ω => Y ω^2) ≤ K^2*Real.exp (A*M^2) := by
    simp only [Y,raw,mul_pow,FiniteLaw.mean_smul]
    exact mul_le_mul (pow_le_pow_left₀ hw.le hweight 2) hxx (μ.mean_nonneg _ (fun _ => sq_nonneg _)) (sq_nonneg _)
  let fail (ω : V → Bool) := ∃ i ∈ indices d x, threshold (testCoeff V a b i) k τ p b ν < ∑ y ∈ testSet G x i, raw d s p c ω y
  have hfail : μ.chance fail ≤ ((R:ℝ)+1)*σ := by
    apply (μ.chance_exists_le _ _).trans
    apply (sum_le_sum (htests hw)).trans
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast index_card d x) hσ
  let ind (ω : V → Bool) : ℝ := if fail ω then 1 else 0
  have hind : μ.mean ind = μ.chance fail := by
    unfold FiniteLaw.chance; congr 1; funext ω; by_cases h : fail ω <;> simp [ind,h]
  have hpoint (ω : V → Bool) : Y ω-kept d s a ν p τ cap c ω x ≤ (1/cap)*Y ω^2+cap*ind ω := by
    have hn : 0 ≤ cap*ind ω := by apply mul_nonneg hc.le; dsimp only [ind]; split <;> norm_num
    have hy0 : 0 ≤ (1/cap)*Y ω^2 := by positivity
    have he : fail ω ↔ ¬passes d s a ν p τ c ω x := by simp [fail,passes]
    by_cases hcap : Y ω ≤ cap
    · by_cases hf : fail ω
      · simp only [kept,(he.mp hf),and_false,ite_false,sub_zero,ind,if_pos hf,mul_one]; linarith
      · have hpass := not_not.mp (fun ht => hf (he.mpr ht))
        change raw d s p c ω x ≤ cap at hcap
        simp only [kept,hcap,hpass,and_self,ite_true,Y,sub_self]; exact add_nonneg hy0 hn
    · have hcap' : ¬raw d s p c ω x ≤ cap := hcap
      simp only [kept,hcap',false_and,ite_false,sub_zero]
      have hh : cap*Y ω ≤ Y ω^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hcap)) (hc.trans (lt_of_not_ge hcap)).le]
      have hy' : Y ω ≤ Y ω^2/cap := (le_div_iff₀ hc).mpr (by linarith only [hh])
      linarith only [hy',hn,show Y ω^2/cap = 1/cap*Y ω^2 by ring]
  have hloss := μ.mean_mono hpoint
  rw [FiniteLaw.mean_sub,FiniteLaw.mean_add,FiniteLaw.mean_smul,FiniteLaw.mean_smul,hy,hind] at hloss
  have hh := mul_le_mul_of_nonneg_left hy2 (one_div_nonneg.mpr hc.le)
  linarith only [hloss,hcost,hcut,hh,mul_le_mul_of_nonneg_left hfail hc.le,
    show 1/cap*(K^2*Real.exp (A*M^2)) = K^2*Real.exp (A*M^2)/cap by ring]

-- === RevisedSumTail ===
open Finset
variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

/-- The independent-sum part of the exposure lemma, with the uncentered
second-moment sum in the denominator. -/
theorem sum_lower_tail (q : I → FiniteLaw X) (T : Finset I) (f : I → X → ℝ)
    (t v : ℝ) (ht : 0 < t) (hv : 0 < v) (hf : ∀ i ∈ T, ∀ x, 0 ≤ f i x)
    (hb : (∑ i ∈ T, (q i).mean (fun x => (f i x)^2)) ≤ v) :
    (FiniteLaw.independent q).chance (fun a => ∑ i ∈ T, f i (a i) ≤ (∑ i ∈ T, (q i).mean (f i))-t) ≤
      Real.exp (-t^2/(2*v)) := by
  classical
  let θ := t/v
  have hθ := (div_pos ht hv).le
  let c := θ^2/2
  let g i (x : X) := if i ∈ T then Real.exp (θ*((q i).mean (f i)-f i x)) else 1
  let m i := (q i).mean (fun x => (f i x)^2)
  have hfactor i : (q i).mean (g i) ≤ if i ∈ T then Real.exp (c*m i) else 1 := by
    by_cases hi : i ∈ T
    · have hh := centered_gain (q i) (f i) (f i) 0 θ hθ (fun x => by simp [hf i hi x])
      simpa [g,hi,c,m] using hh
    · simp [g,hi]
  have hmgf : (FiniteLaw.independent q).mean (fun a => ∏ i, g i (a i)) ≤ Real.exp (c*v) := by
    rw [FiniteLaw.independent_product]
    apply (Finset.prod_le_prod (fun i _ => (q i).mean_nonneg _ (fun x => by dsimp [g]; split <;> positivity)) (fun i _ => hfactor i)).trans
    simp only [←prod_filter,filter_mem_eq_inter,univ_inter,←Real.exp_sum,←mul_sum]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb (by dsimp [c]; positivity))
  let μ := ∑ i ∈ T, (q i).mean (f i)
  have point (a : I → X) : (if ∑ i ∈ T, f i (a i) ≤ μ-t then (1:ℝ) else 0) ≤ Real.exp (-θ*t)*∏ i, g i (a i) := by
    have heq : (∏ i, g i (a i)) = Real.exp (θ*(μ-∑ i ∈ T, f i (a i))) := by
      simp [g,←Real.exp_sum,μ,mul_sub,sum_sub_distrib,mul_sum]
    rw [heq,←Real.exp_add]
    split
    next h => apply Real.one_le_exp_iff.mpr; nlinarith only [mul_nonneg hθ (sub_nonneg.mpr h)]
    next => positivity
  apply ((FiniteLaw.independent q).mean_mono point).trans
  rw [FiniteLaw.mean_smul]
  apply (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans_eq
  rw [←Real.exp_add]; congr 1
  dsimp [θ,c]; field_simp; ring

/-- Lemma on total retained weight at a vertex. Each color has second
moment at most the squared cutoff, and different colors are independent. -/
theorem retained_total_tail (q : I → FiniteLaw X) (T : Finset I) (f : I → X → ℝ) (w : I → ℝ) (D k : ℕ)
    (a e K : ℝ) (ha : 0 < a) (he : 0 < e) (hK : 0 < K) (hk : 0 < k)
    (hak : a*D ≤ k) (hcard : T.card = k) (htotal : ∑ i ∈ T, w i = k)
    (hf : ∀ i ∈ T, ∀ x, 0 ≤ f i x ∧ f i x ≤ K) (hm : ∀ i ∈ T, w i-e/4 ≤ (q i).mean (f i)) :
    let κ := a*(3*e/4)^2/(2*K^2)
    0 < κ ∧ (FiniteLaw.independent q).chance (fun b => ∑ i ∈ T, f i (b i) < k*(1-e)) ≤ Real.exp (-κ*D) := by
  classical
  intro κ
  have hkp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  let t := 3*e/4
  have ht : 0 < t := by dsimp [t]; positivity
  let c := t^2/(2*K^2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hkappa : κ = c*a := by dsimp [κ,c,t]; ring
  refine ⟨hkappa ▸ mul_pos hc ha,?_⟩
  have hh := sum_lower_tail q T f (t*k) (k*K^2) (mul_pos ht hkp) (by positivity) (fun i hi x => (hf i hi x).1) (by
    have bnd i (hi : i ∈ T) : (q i).mean (fun x => (f i x)^2) ≤ K^2 := by
      rw [←(q i).mean_const (K^2)]
      exact (q i).mean_mono (fun x => pow_le_pow_left₀ (hf i hi x).1 (hf i hi x).2 2)
    simpa [hcard] using sum_le_sum (s := T) bnd)
  have hsum := sum_le_sum hm
  rw [sum_sub_distrib,htotal,sum_const,nsmul_eq_mul,hcard] at hsum
  apply le_trans _ (hh.trans ?_)
  · apply (FiniteLaw.independent q).mean_mono
    intro b
    split
    next h =>
      have he : ∑ i ∈ T, f i (b i) ≤ (∑ i ∈ T, (q i).mean (f i))-t*k := by dsimp [t]; linarith
      simp [he]
    next => split <;> norm_num
  · apply Real.exp_le_exp.mpr
    have eq : -(t*(k:ℝ))^2/(2*(k*K^2)) = -c*k := by dsimp [c]; field_simp <;> ring
    rw [eq,hkappa]
    linarith only [mul_le_mul_of_nonneg_left hak hc.le]

-- === RevisedScalars ===
theorem cap_pos (a M ν p : ℝ) (j : ℕ) : 0 < cap a M ν p j := by
  induction j with
  | zero => exact zero_lt_one
  | succ j ih => exact mul_pos (by norm_num) (ih.trans_le (le_max_left ..))

theorem cutoff_cost (a M ν p K : ℝ) (hν : 0 < ν) (hp : 0 < p) (hK : 0 < K) :
    K^2*Real.exp ((p*K/a)*M^2)/cutoff a M ν p K ≤ ν*p/8 := by
  have hh := (div_le_iff₀ (mul_pos hν hp)).mp (le_max_right K (8*K^2*Real.exp ((p*K/a)*M^2)/(ν*p)))
  apply (div_le_iff₀ (hK.trans_le (le_max_left ..))).mpr
  linarith only [hh]

theorem contraction (b p ν : ℝ) (hb : 0 < b) (hb₁ : b < 1) (hp : 0 < p)
    (hpν : p ≤ ν) (hν : ν=b/32) :
    0 < 1-ν*p ∧ 1/(1-ν*p) ≤ 2 ∧
    1/(1-ν*p)*((1-(1-4*ν)*p)*Real.exp (p*(1-b+ν))) ≤ Real.exp (-b*p/2) := by
  have hn := hp.trans_le hpν
  have hν₁ : ν ≤ 1/32 := by linarith
  have hsmall : ν*p ≤ 1/2 := by nlinarith only [mul_le_mul hν₁ (hpν.trans hν₁) hp.le (by norm_num : (0:ℝ) ≤ 1/32)]
  have hx := mul_pos hn hp
  have hpos : 0 < 1-ν*p := by linarith
  refine ⟨hpos,(div_le_iff₀ hpos).mpr (by linarith),?_⟩
  have he := bernstein_exp_bound (-(2*(ν*p))) 0 (by linarith) (by norm_num)
  norm_num at he
  have hlow : Real.exp (-(2*(ν*p))) ≤ 1-ν*p := by nlinarith only [he,mul_nonneg hx.le (sub_nonneg.mpr hsmall)]
  have hInv : 1/(1-ν*p) ≤ Real.exp (2*(ν*p)) := by
    apply (div_le_iff₀ hpos).mpr
    have ht := mul_le_mul_of_nonneg_left hlow (Real.exp_pos (2*(ν*p))).le
    rwa [←Real.exp_add,add_neg_cancel,Real.exp_zero] at ht
  have h1 : 1-(1-4*ν)*p ≤ Real.exp (-(1-4*ν)*p) := by linarith only [Real.add_one_le_exp (-(1-4*ν)*p)]
  have hnon : 0 ≤ 1-(1-4*ν)*p := by nlinarith only [hν₁,hpν,hx]
  apply (mul_le_mul hInv (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
    (mul_nonneg hnon (Real.exp_pos _).le) (Real.exp_pos _).le).trans
  rw [←Real.exp_add,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg (by linarith only [hν,hb] : 0 ≤ b/2-7*ν) hp.le]

theorem offer_rate (a b ν p τ cap A : ℝ) (ha : 0 < a) (ha₁ : a < 1)
    (hb : 0 < b) (hb₁ : b < 1) (hν : 0 < ν) (hp : 0 < p) (hτ : 0 < τ) (hA : 0 ≤ A) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (D k : ℕ), 0 < D → a*D ≤ k → ∀ m : ℝ, (m = 1-b ∨ m = 1/a) →
      let l := threshold m k τ p b ν
      let u := ν*p*l
      0 < l ∧ Real.exp (-u^2/(2*((1+cap^2*(1+A)*p)*D))) ≤ Real.exp (-κ*D) := by
  let scale := τ*Real.exp (p*(1-b+ν))
  let lo := ν*p*(1-b)*a*scale
  let den := 2*(1+cap^2*(1+A)*p)
  have hs : 0 < scale := by dsimp [scale]; positivity
  have h1b : 0 < 1 - b := sub_pos.mpr hb₁
  have hl : 0 < lo := by dsimp [lo]; positivity
  have hd : 0 < den := by dsimp [den]; positivity
  refine ⟨lo^2/den,div_pos (sq_pos_of_pos hl) hd,?_⟩
  intro D k hD hak m hm l u
  have hD' : (0:ℝ) < D := Nat.cast_pos.mpr hD
  have hk := (mul_pos ha hD').trans_le hak
  have hm' : 1-b ≤ m := by rcases hm with rfl|rfl; rfl; exact (by linarith : 1-b ≤ 1).trans ((le_div_iff₀ ha).mpr (by linarith))
  have hpos := (sub_pos.mpr hb₁).trans_le hm'
  have hh : l = m*k*scale := by dsimp [l,threshold,scale]; ring
  refine ⟨hh ▸ mul_pos (mul_pos hpos hk) hs,?_⟩
  have hu : lo*D ≤ u := by
    dsimp only [lo,u]; rw [hh]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul hm' hak (mul_pos ha hD').le hpos.le) (mul_pos (mul_pos hν hp) hs).le]
  have hsq := div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_pos hl hD').le hu 2) (mul_pos hd hD').le
  have hid : (lo*(D:ℝ))^2/(den*D)=lo^2/den*D := by field_simp <;> ring
  rw [hid] at hsq
  apply Real.exp_le_exp.mpr
  rw [neg_div,neg_mul]; apply neg_le_neg
  convert hsq using 2 <;> dsimp [den] <;> ring

-- === RevisedOutcome ===
section RevisedOutcomeSec
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D k R : ℕ} {a b M η : ℝ}
  (d : SignedDecomposition G D k R b M η) {L : V → Finset C} (s : ColoringState G L k)

theorem state_of_successful_marks_gen (ha : 0 < a) (ha₁ : a < 1) (hb : 0 < b) (hb₁ : b < 1)
    (hM : 1 ≤ M) (hk : 0 < k) (τ K : ℝ) (hτ : 0 < τ) (hK : 0 < K) (ω : C → V → Bool) :
    let ν := b / 32
    let p := a * ν
    let cap' := cutoff a M ν p K
    let w := fun x c => kept d s a ν p τ cap' c (ω c) x
    (∀ x c, ω c x = true → 0 < s.weight x c) →
    (∀ c x, 0 ≤ markProb s p c x) → (∀ c x, markProb s p c x ≤ 1 / M) →
    (∀ x, s.color x = none → k * (1 - ν * p) ≤ ∑ c, w x c) →
    (∀ x c, 0 < s.weight x c → ∀ i ∈ indices d x,
      (∑ y ∈ testSet G x i, raw d s p c (ω c) y) ≤ threshold (testCoeff V a b i) k τ p b ν →
      ∑ y ∈ testSet G x i, remainingWeight (G := G) w ω c y ≤ (1 - (1 - 4 * ν) * p) * threshold (testCoeff V a b i) k τ p b ν) →
    ∃ s' : ColoringState G L k, (∀ x c, s.color x = some c → s'.color x = some c) ∧
      RoundBounds s' d.tests a b (τ * Real.exp (-b * p / 2)) (2 * cutoff a M ν p K) := by
  classical
  intro ν p cap' w hmark h₀ h₁ htot hrem
  have hn : 0 < ν := by dsimp [ν]; positivity
  have hp : 0 < p := mul_pos ha hn
  have hpν : p ≤ ν := by
    dsimp only [p]; exact (mul_le_mul_of_nonneg_right ha₁.le hn.le).trans_eq (one_mul _)
  have hcap : 0 < cap' := hK.trans_le (le_max_left ..)
  have hc := contraction b p ν hb hb₁ hp hpν rfl
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hw (x : V) (c : C) := kept_bounds d s a ν p τ cap' hcap.le hM c (fun z => ⟨h₀ c z, h₁ c z⟩) (ω c) x
  let tot (x : V) := ∑ c, w x c
  have hden x (hx : extendedColor s ω x = none) : 0 < tot x :=
    (mul_pos hk' hc.1).trans_le (htot x ((extended_none_iff s ω x).mp hx).1)
  obtain ⟨s', hcolor, hweight, hext⟩ := extend_coloring_state s ω w hmark (fun x c => (hw x c).2.1)
    (fun x c => kept_zero d s a ν p τ cap' c (ω c) x)
    (fun x y c h => kept_zero_neighbor d s a ν p τ cap' c (ω c) x y h) hden
  let factor := 1 / (1 - ν * p)
  have hfac : 0 ≤ factor := div_nonneg zero_le_one hc.1.le
  have hrow (x : V) (c : C) : s'.weight x c ≤ factor * remainingWeight (G := G) w ω c x := by
    rw [hweight]
    split
    next h =>
      obtain ⟨ho, hn⟩ := (extended_none_iff s ω x).mp h
      simp only [remainingWeight, hn, ite_true]
      have hfrac : (k : ℝ) / tot x ≤ factor := (div_le_div_iff₀ (hden x h) hc.1).mpr (by simpa using htot x ho)
      exact (by ring : (k : ℝ) * w x c / tot x = ((k : ℝ) / tot x) * w x c).le.trans
        (mul_le_mul_of_nonneg_right hfrac (hw x c).2.1)
    next =>
      apply mul_nonneg hfac
      dsimp only [remainingWeight]; split <;> first | exact (hw x c).2.1 | exact le_rfl
  refine ⟨s', hext, (bounds_iff d s' a _ _).mpr ⟨?_, ?_⟩⟩
  · intro x c
    apply (hrow x c).trans
    have hwn : remainingWeight (G := G) w ω c x ≤ cap' := by
      dsimp only [remainingWeight]; split <;> first | exact (hw x c).2.2.2 | exact hcap.le
    exact mul_le_mul hc.2.1 hwn (by dsimp only [remainingWeight]; split <;> first | exact (hw x c).2.1 | exact le_rfl) (by norm_num)
  · intro x c hpos i hi
    have hn : w x c ≠ 0 := by intro he; rw [hweight] at hpos; simp [he] at hpos
    have hold : 0 < s.weight x c := lt_of_le_of_ne (s.nonneg x c) (fun he =>
      hn (kept_zero d s a ν p τ cap' c (ω c) x he.symm))
    have hpass : passes d s a ν p τ c (ω c) x := by
      by_contra hp'; exact hn (by simp [w, kept, hp'])
    have hr := hrem x c hold i hi (hpass i hi)
    let m := testCoeff V a b i
    have hm : 0 ≤ m := by cases i <;> dsimp [m, testCoeff] <;> first | positivity | linarith
    have hscale : 0 ≤ m * k * τ := mul_nonneg (mul_nonneg hm hk'.le) hτ.le
    apply (sum_le_sum (fun y _ => hrow y c)).trans
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left hr hfac).trans
    change factor * ((1 - (1 - 4 * ν) * p) * threshold m k τ p b ν) ≤ m * k * (τ * Real.exp (-b * p / 2))
    dsimp only [threshold, factor]
    linarith only [mul_le_mul_of_nonneg_left hc.2.2 hscale]
end RevisedOutcomeSec


-- === RevisedRound + Finish Bridge ===
private lemma small_mark_threshold' (a p ν K M : ℝ) (ha : 0 < a) (hp : 0 < p) (hν : 0 < ν)
    (hK : 0 < K) (hM : 1 ≤ M) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, 0 < D ∧ ∀ k : ℕ, a * D ≤ k → ∀ w : ℝ, 0 ≤ w → w ≤ K →
      let t := p * w / k
      0 ≤ t ∧ t < 1 ∧ t ≤ p * K / (a * D) ∧ t ≤ ν * p ∧ M * (t / (1 - t)) ≤ 1 := by
  let cut := min (min (1 / 2 : ℝ) (ν / 2)) (min (1 / (2 * M)) (ν * p))
  have hM' : 0 < M := by linarith
  have hcut : 0 < cut :=
    lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity))
  refine ⟨max 1 ⌈p * K / (a * cut)⌉₊, ?_⟩
  intro D hD
  have hDpos : 0 < D := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left ..) hD)
  refine ⟨hDpos, ?_⟩
  intro k hak w hw0 hwK t
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hDpos
  have hk' : (0 : ℝ) < k := (mul_pos ha hD').trans_le hak
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hp.le hw0) hk'.le
  have hbound : p * K / (a * D) ≤ cut := by
    have hceil : p * K / (a * cut) ≤ (D : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right ..) hD))
    rw [div_le_iff₀ (mul_pos ha hD')]
    have h1 := (div_le_iff₀ (mul_pos ha hcut)).mp hceil
    linarith
  have ht_le : t ≤ p * K / (a * D) := by
    dsimp [t]
    calc p * w / k ≤ p * K / k := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwK hp.le) hk'.le
      _ ≤ p * K / (a * D) := div_le_div_of_nonneg_left (mul_pos hp hK).le (mul_pos ha hD') hak
  have ht_cut : t ≤ cut := ht_le.trans hbound
  have ht_half : t ≤ 1 / 2 := ht_cut.trans ((min_le_left ..).trans (min_le_left ..))
  have ht_lt1 : t < 1 := by linarith
  have ht_νp : t ≤ ν * p := ht_cut.trans ((min_le_right ..).trans (min_le_right ..))
  have ht_M : t ≤ 1 / (2 * M) := ht_cut.trans ((min_le_right ..).trans (min_le_left ..))
  have hM_mul : M * (t / (1 - t)) ≤ 1 := by
    have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith
    have hdiv : t / (1 - t) ≤ 2 * t := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
      nlinarith
    have h2Mt : 2 * M * t ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp ht_M
      linarith
    nlinarith
  exact ⟨ht0, ht_lt1, ht_le, ht_νp, hM_mul⟩

private def StepHalf (a b M : ℝ) (R : ℕ) (τ K η : ℝ) (D : ℕ) : Prop :=
  let ν := b / 32
  let p := a * ν
  ∀ (V P : Type) [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset P) (k : ℕ)
    (d : SignedDecomposition G D k R b M η), (∀ x, G.degree x ≤ D) → a * D ≤ k → k ≤ 2 * D →
    (∀ x, (L x).card = k) → ∀ s : ColoringState G L k,
    RoundBounds s d.tests a b τ K →
    ∃ s' : ColoringState G L k, (∀ x c, s.color x = some c → s'.color x = some c) ∧
      RoundBounds s' d.tests a b (τ * Real.exp (-b * p / 2)) (2 * cutoff a M ν p K)

private lemma single_round_half (a b M : ℝ) (R : ℕ) (τ K : ℝ)
    (ha : 0 < a) (ha₁ : a < 1) (hb : 0 < b) (hb₁ : b < 1) (hM : 1 ≤ M)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hK : 0 < K) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ D₀ : ℕ, ∀ η, 0 < η → η ≤ η₀ → ∀ D ≥ D₀, StepHalf a b M R τ K η D := by
  classical
  let ν := b / 32
  let p := a * ν
  let cap' := cutoff a M ν p K
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hν₁ : ν ≤ 1 / 32 := by dsimp [ν]; linarith
  have hp : 0 < p := mul_pos ha hν
  have hpν : p ≤ ν := (mul_le_mul_of_nonneg_right ha₁.le hν.le).trans_eq (one_mul _)
  have hc : 0 < cap' := hK.trans_le (le_max_left ..)
  let A := p * K / a
  have hA : 0 ≤ A := (div_pos (mul_pos hp hK) ha).le
  let σ := ν * p / (8 * cap' * ((R : ℝ) + 1))
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hcost : cap' * ((R : ℝ) + 1) * σ ≤ ν * p / 8 := by dsimp only [σ]; apply le_of_eq; field_simp <;> ring
  let g := ν * p * (1 - b) * a * τ
  let B := 4 * K ^ 2 * Real.exp (A * M ^ 2) * A * M
  have h1b : 0 < 1 - b := sub_pos.mpr hb₁
  have hg : 0 < g := by dsimp only [g]; positivity
  have hA' : 0 < A := div_pos (mul_pos hp hK) ha
  have hB : 0 < B := by dsimp only [B]; positivity
  let η₀ := σ * g ^ 2 / B
  have hη₀ : 0 < η₀ := div_pos (mul_pos hσ (sq_pos_of_pos hg)) hB
  have hηcut η (h : η ≤ η₀) : B * η / g ^ 2 ≤ σ := (div_le_iff₀ (sq_pos_of_pos hg)).mpr
    (by linarith only [(le_div_iff₀ hB).mp h])
  obtain ⟨D₁, hD₁⟩ := small_mark_threshold' a p ν K M ha hp hν hK hM
  obtain ⟨κ₂, hκ₂, hu⟩ := offer_rate a b ν p τ cap' A ha ha₁ hb hb₁ hν hp hτ hA
  let e := ν * p
  let κ₁ := a * (3 * e / 4) ^ 2 / (2 * cap' ^ 2)
  have he : 0 < e := mul_pos hν hp
  have hκ₁ : 0 < κ₁ := by dsimp only [κ₁]; positivity
  let κ := min κ₁ κ₂
  obtain ⟨D₂, hD₂⟩ := round_failure_threshold R κ (lt_min hκ₁ hκ₂)
  refine ⟨η₀, hη₀, max D₁ D₂, ?_⟩
  intro η hη hη' D hD V P _ _ _ _ G _ L k d hdeg hak hk₂ hcard s hbounds
  obtain ⟨hd, hmarks⟩ := hD₁ D ((le_max_left ..).trans hD)
  have hk' : (0 : ℝ) < k := (mul_pos ha (Nat.cast_pos.mpr hd)).trans_le hak
  have hk : 0 < k := Nat.cast_pos.mp hk'
  have hm (c : P) (y : V) := hmarks k hak (s.weight y c) (s.nonneg y c) (hbounds.1 y c)
  have h₀ c y : 0 ≤ markProb s p c y := (hm c y).1
  have h₁ c y : markProb s p c y ≤ 1 / M := by
    let t := markProb s p c y
    have ht : t ≤ t / (1 - t) := le_div_self (h₀ c y) (sub_pos.mpr (hm c y).2.1) (sub_le_self _ (h₀ c y))
    apply (le_div_iff₀ (by linarith : 0 < M)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hM)).trans (hm c y).2.2.2.2
  have hmax c y : markProb s p c y ≤ A / D := (hm c y).2.2.1.trans_eq (by dsimp [A]; ring)
  have hmark c y : markProb s p c y ≤ ν * p := (hm c y).2.2.2.1
  let π c y := revActivation (markProb s p c y)
  have hzero c y : 0 ≤ π c y := (activation_odds _ (h₀ c y)).1
  have hone c y : π c y ≤ 1 := (activation_odds _ (h₀ c y)).2.1.le
  let q c := markLaw (π c) (hzero c) (hone c)
  let r := Real.exp (-κ * D)
  have rate {t : ℝ} (ht : κ ≤ t) : Real.exp (-t * D) ≤ r :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) (Nat.cast_nonneg _))
  have htotal (x : V) (hx : s.color x = none) : (FiniteLaw.independent q).chance (badTotal d s a ν p τ cap' x) ≤ r := by
    let f (c : P) (v : V → Bool) := kept d s a ν p τ cap' c v x
    have hw c v := kept_bounds d s a ν p τ cap' hc.le hM c (fun z => ⟨h₀ c z, h₁ c z⟩) v x
    have hsum : ∑ c ∈ L x, s.weight x c = k := (sum_subset (subset_univ _) (fun c _ hn => s.outside x c hn)).trans (s.total x hx)
    have hl := retained_total_tail q (L x) f (s.weight x) D k a e cap' ha he hc hk hak (hcard x) hsum
      (fun c _ v => ⟨(hw c v).2.1, (hw c v).2.2.2⟩) (by
        intro c _
        apply retained_mean d s ν p τ K cap' A σ hc hM hd hK.le hA hσ.le c x (hbounds.1 x c) he.le
          (fun z => ⟨h₀ c z, h₁ c z⟩) (hmax c) (cutoff_cost a M ν p K hν hp hK) hcost
        intro hpos i hi
        exact (raw_test_tail d s ν p τ K A ha ha₁ hb hb₁ hν hp hτ hτ₁ hK.le hA hM hη.le hd hak hdeg hbounds x c hpos i hi
          (fun z => ⟨h₀ c z, h₁ c z⟩) (hmax c)).trans (hηcut η hη'))
    exact hl.2.trans (rate (min_le_left ..))
  have htests (x : V) (c : P) (_ : 0 < s.weight x c) (i) (hi : i ∈ indices d x) :
      (FiniteLaw.independent q).chance (badTest d s a ν p τ cap' x c i) ≤ r := by
    have h := hu D k hd hak (testCoeff V a b i) (by cases i <;> simp [testCoeff])
    exact (state_offer_tail d s ν p τ K cap' A ha hp hpν hν₁ rfl hτ₁ hc.le hA hM hk hd
      hdeg hbounds h₀ h₁ hmax hmark x c i hi h.1).trans (h.2.trans (rate (min_le_right ..)))
  obtain ⟨ω, hω, hgood⟩ := exists_round_marks d s ν p τ cap' κ hzero hone hdeg hk₂
    (hD₂ D ((le_max_right ..).trans hD))
    (round_vertex_failure d s ν p τ cap' r (Real.exp_pos _).le q hcard htotal htests)
  apply state_of_successful_marks_gen d s ha ha₁ hb hb₁ hM hk τ K hτ hK ω hω h₀ h₁
  · intro x hx
    have hh : ¬badTotal d s a ν p τ cap' x ω := fun h => hgood x (Or.inl ⟨hx, h⟩)
    have hlist := le_of_not_gt hh
    exact hlist.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun c _ _ =>
      (kept_bounds d s a ν p τ cap' hc.le hM c (fun z => ⟨h₀ c z, h₁ c z⟩) (ω c) x).2.1))
  · intro x c hw i hi hpre
    have hc' : c ∈ L x := by by_contra hn; exact hw.ne' (s.outside x c hn)
    exact le_of_not_gt (fun h => hgood x (Or.inr ⟨c, hc', hw, i, hi, hpre, h⟩))

private noncomputable def capIter (a M ν p K₀ : ℝ) : ℕ → ℝ
  | 0 => K₀
  | m + 1 => 2 * cutoff a M ν p (capIter a M ν p K₀ m)

private lemma capIter_pos (a M ν p K₀ : ℝ) (hK₀ : 0 < K₀) (m : ℕ) :
    0 < capIter a M ν p K₀ m := by
  induction m with
  | zero => exact hK₀
  | succ m ih => exact mul_pos (by norm_num) (ih.trans_le (le_max_left ..))

private lemma iterate_half (a b M : ℝ) (R : ℕ) (τ₀ K₀ : ℝ) (m : ℕ)
    (ha : 0 < a) (ha₁ : a < 1) (hb : 0 < b) (hb₁ : b < 1) (hM : 1 ≤ M)
    (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ 1) (hK₀ : 0 < K₀) :
    let ν := b / 32
    let p := a * ν
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ D₀ : ℕ, ∀ η, 0 < η → η ≤ η₀ → ∀ D ≥ D₀,
      ∀ (V P : Type) [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
        (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset P) (k : ℕ)
        (d : SignedDecomposition G D k R b M η), (∀ x, G.degree x ≤ D) → a * D ≤ k → k ≤ 2 * D →
        (∀ x, (L x).card = k) → ∀ s : ColoringState G L k,
        RoundBounds s d.tests a b τ₀ K₀ →
        ∃ s' : ColoringState G L k, (∀ x c, s.color x = some c → s'.color x = some c) ∧
          RoundBounds s' d.tests a b (τ₀ * Real.exp (-b * p * m / 2)) (capIter a M ν p K₀ m) := by
  intro ν p
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hp : 0 < p := mul_pos ha hν
  induction m with
  | zero =>
    refine ⟨1, zero_lt_one, 0, ?_⟩
    intro η _ _ D _ V P _ _ _ _ G _ L k d _ _ _ _ s hbounds
    refine ⟨s, fun _ _ h => h, ?_⟩
    simpa [capIter] using hbounds
  | succ m ih =>
    obtain ⟨η₁, hη₁, D₁, hprev⟩ := ih
    let τ_m := τ₀ * Real.exp (-b * p * (m : ℝ) / 2)
    let K_m := capIter a M ν p K₀ m
    have hτ_m_pos : 0 < τ_m := mul_pos hτ₀ (Real.exp_pos _)
    have hτ_m_le1 : τ_m ≤ 1 := by
      have hexp : Real.exp (-b * p * (m : ℝ) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          rw [show -b * p * (m : ℝ) / 2 = -(b * p * (m : ℝ) / 2) by ring]
          have : 0 ≤ b * p * (m : ℝ) / 2 := by positivity
          linarith)
      calc τ_m = τ₀ * Real.exp (-b * p * (m : ℝ) / 2) := rfl
        _ ≤ 1 * 1 := mul_le_mul hτ₀₁ hexp (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    have hK_m_pos : 0 < K_m := capIter_pos a M ν p K₀ hK₀ m
    obtain ⟨η₂, hη₂, D₂, hnext⟩ :=
      single_round_half a b M R τ_m K_m ha ha₁ hb hb₁ hM hτ_m_pos hτ_m_le1 hK_m_pos
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, max D₁ D₂, ?_⟩
    intro η hη hη' D hD V P _ _ _ _ G _ L k d hdeg hak hk₂ hcard s hbounds
    obtain ⟨s₁, hs₁_ext, hs₁_bnd⟩ :=
      hprev η hη (hη'.trans (min_le_left ..)) D ((le_max_left ..).trans hD)
        V P G L k d hdeg hak hk₂ hcard s hbounds
    obtain ⟨s₂, hs₂_ext, hs₂_bnd⟩ :=
      hnext η hη (hη'.trans (min_le_right ..)) D ((le_max_right ..).trans hD)
        V P G L k d hdeg hak hk₂ hcard s₁ hs₁_bnd
    refine ⟨s₂, fun x c h => hs₂_ext x c (hs₁_ext x c h), ?_⟩
    have htau_eq : τ_m * Real.exp (-b * p / 2) = τ₀ * Real.exp (-b * p * ((m + 1 : ℕ) : ℝ) / 2) := by
      dsimp only [τ_m]
      rw [mul_assoc, ← Real.exp_add, Nat.cast_add_one]
      congr 2
      ring
    rw [htau_eq] at hs₂_bnd
    exact hs₂_bnd

private def RoundStep (a b M : ℝ) (R j : ℕ) (η : ℝ) (D : ℕ) : Prop :=
  let ν := b / 32
  let p := a * ν
  ∀ (V P : Type) [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset P) (k : ℕ)
    (d : SignedDecomposition G D k R b M η), (∀ x, G.degree x ≤ D) → a * D ≤ k → k ≤ 2 * D →
    (∀ x, (L x).card = k) → ∀ s : ColoringState G L k,
    RoundBounds s d.tests a b (roundTau b p j) (cap a M ν p j) →
    ∃ s' : ColoringState G L k, (∀ x c, s.color x = some c → s'.color x = some c) ∧
      RoundBounds s' d.tests a b (roundTau b p (j + 1)) (cap a M ν p (j + 1))

private lemma single_round_full (a b M : ℝ) (R j : ℕ) (ha : 0 < a) (ha₁ : a < 1)
    (hb : 0 < b) (hb₁ : b < 1) (hM : 1 ≤ M) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ D₀ : ℕ, ∀ η, 0 < η → η ≤ η₀ → ∀ D ≥ D₀, RoundStep a b M R j η D := by
  let ν := b / 32
  let p := a * ν
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hp : 0 < p := mul_pos ha hν
  let τ₀ := roundTau b p j
  let K₀ := cap a M ν p j
  have hτ₀_pos : 0 < τ₀ := Real.exp_pos _
  have hτ₀_le1 : τ₀ ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ b * p * (j : ℝ) := by positivity
    linarith)
  have hK₀_pos : 0 < K₀ := cap_pos a M ν p j
  let m : ℕ := Nat.ceil (2 * Real.log (8 / a) / (b * p))
  obtain ⟨η₀, hη₀, D₀, hiter⟩ :=
    iterate_half a b M R τ₀ K₀ m ha ha₁ hb hb₁ hM hτ₀_pos hτ₀_le1 hK₀_pos
  refine ⟨η₀, hη₀, max D₀ 1, ?_⟩
  intro η hη hη' D hD V P _ _ _ _ G _ L k d hdeg hak hk₂ hcard s hbounds
  have hD₁ : 1 ≤ D := (le_max_right ..).trans hD
  have hk_pos : 0 < k := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hD₁)
    have hk_r : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (mul_pos ha hD_pos) hak
    exact_mod_cast hk_r
  obtain ⟨s_m, hs_m_ext, hs_m_bnd⟩ :=
    hiter η hη hη' D ((le_max_left ..).trans hD) V P G L k d hdeg hak hk₂ hcard s hbounds
  have htau_m : τ₀ * Real.exp (-b * p * (m : ℝ) / 2) / a ≤ 1 / 8 := by
    have hbp : 0 < b * p := mul_pos hb hp
    have hm_le : 2 * Real.log (8 / a) / (b * p) ≤ (m : ℝ) := Nat.le_ceil _
    have hmul : 2 * Real.log (8 / a) ≤ b * p * (m : ℝ) := by
      have := (div_le_iff₀ hbp).mp hm_le
      linarith
    have hlog : -Real.log (8 / a) = Real.log (a / 8) := by
      rw [Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity)]
      ring
    have hexp : Real.exp (-b * p * (m : ℝ) / 2) ≤ a / 8 := by
      calc Real.exp (-b * p * (m : ℝ) / 2)
          ≤ Real.exp (-Real.log (8 / a)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (Real.log (a / 8)) := by rw [hlog]
        _ = a / 8 := Real.exp_log (by positivity)
    have hprod : τ₀ * Real.exp (-b * p * (m : ℝ) / 2) ≤ a / 8 := by
      calc τ₀ * Real.exp (-b * p * (m : ℝ) / 2)
          ≤ 1 * (a / 8) := mul_le_mul hτ₀_le1 hexp (Real.exp_pos _).le zero_le_one
        _ = a / 8 := one_mul _
    rw [div_le_iff₀ ha]
    linarith
  obtain ⟨f, hf_list, hf_ext, hf_prop⟩ :=
    ErdosFaberLovasz.Impl.Thm61.Kahn46VuFinish.finish_state
      G L k hk_pos s_m d.tests a b _ _ hs_m_bnd htau_m
  let s' : ColoringState G L k := {
    color := fun x => some (f x)
    weight := fun _ _ => 0
    listed := by intro x c h; injection h with hc; rw [← hc]; exact hf_list x
    proper := by intro x y c hxy hx hy; injection hx with hcx; injection hy with hcy; exact hf_prop hxy (hcx.trans hcy.symm)
    nonneg := fun _ _ => le_rfl
    outside := fun _ _ _ => rfl
    painted := fun _ _ _ => rfl
    blocked := fun _ _ _ _ _ => rfl
    total := fun _ h => by cases h
  }
  refine ⟨s', fun x c hx => by simp [s', hf_ext x c (hs_m_ext x c hx)], ?_⟩
  refine ⟨fun _ _ => (cap_pos a M ν p (j + 1)).le, fun _ _ h => (lt_irrefl (0 : ℝ) h).elim⟩

theorem coloring_round_impl : ColoringRoundTheorem := by
  intro a b R M ha hb hM ν p J
  have allJ (n : ℕ) : ∃ t : ℝ, 0 < t ∧ ∃ N : ℕ, ∀ η, 0 < η → η ≤ t → ∀ D ≥ N,
      ∀ j < n, RoundStep a b M R j η D := by
    induction n with
    | zero => exact ⟨1, zero_lt_one, 0, fun _ _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨t, ht, N, hprev⟩ := ih
      obtain ⟨u, hu, Q, hnext⟩ := single_round_full a b M R n ha.1 ha.2 hb.1 hb.2 (by linarith)
      refine ⟨min t u, lt_min ht hu, max N Q, ?_⟩
      intro η hη hη' D hD j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hprev η hη (hη'.trans (min_le_left ..)) D ((le_max_left ..).trans hD) j hj
      · exact hnext η hη (hη'.trans (min_le_right ..)) D ((le_max_right ..).trans hD)
  obtain ⟨t, ht, N, hsteps⟩ := allJ J
  refine ⟨t, ht, N, ?_⟩
  intro D hD V C _ _ _ _ G _ L k d hdeg hak hk₂ hcard j hj
  exact hsteps t ht le_rfl D hD j hj V C G L k d hdeg hak hk₂ hcard

end Revised
end ErdosFaberLovasz.Specs.Kahn46VuAux.Vu

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46VuRound

theorem coloring_round :
    ErdosFaberLovasz.Specs.Kahn46VuAux.Vu.Revised.ColoringRoundTheorem :=
  ErdosFaberLovasz.Specs.Kahn46VuAux.Vu.Revised.coloring_round_impl

end ErdosFaberLovasz.Impl.Thm61.Kahn46VuRound