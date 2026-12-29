import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-!
# Lemma 3.7 (Osthus–Staden): Splitting a (Super)Regular Pair

Formalizes `ErdosFaberLovasz.Specs.Thm39DirApproxAux.Lemma37Statement`:
an `(ε, d)`-(super)regular bipartite pair `(X, Y)` in `G` can be split into
`K` edge-disjoint spanning `(ε^{1/12}, γ_k)`-(super)regular subgraphs `J_k ⊆ G`
whenever `∑ k, γ_k ≤ d` and `100 * ε^{1/12} ≤ γ_k`.

The proof assigns each arc independently to color `some k` with probability
`γ_k / d` (and `none` with probability `1 - ∑ γ_k / d`) on the finite product
categorical space `(V × V) → Option (Fin K)`. Elementary two-sided Chernoff
bounds for each color `k` yield failure probability at most
`2 * K * exp(2m - (η^5/2) m^2)` for all large pairs `(A, B) ⊆ X × Y` and
`2 * K * m * exp(-(η^3/2) m)` for each side's vertex degrees, whose sum is
strictly less than `1` for `m ≥ m₀`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.L37

open scoped BigOperators
open Finset
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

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
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hderiv t).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have h0 : f 0 ≤ f x := hmono Set.left_mem_Ici hx hx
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

private lemma four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hmul : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
  rwa [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at hmul

end ExpBounds

section FiniteCategorical

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {K : ℕ}

private noncomputable def catWeight (w : Option (Fin K) → ℝ)
    (ω : α → Option (Fin K)) : ℝ :=
  ∏ a : α, w (ω a)

omit [DecidableEq α] in
private lemma catWeight_nonneg {w : Option (Fin K) → ℝ}
    (hw0 : ∀ c, 0 ≤ w c) (ω : α → Option (Fin K)) :
    0 ≤ catWeight w ω :=
  Finset.prod_nonneg fun a _ => hw0 (ω a)

private lemma sum_catWeight {w : Option (Fin K) → ℝ}
    (hw1 : ∑ c : Option (Fin K), w c = 1) :
    ∑ ω : α → Option (Fin K), catWeight w ω = 1 := by
  unfold catWeight
  rw [← Fintype.prod_sum (fun (_ : α) (c : Option (Fin K)) => w c)]
  simp [hw1]

private noncomputable def catProb (w : Option (Fin K) → ℝ)
    (E : (α → Option (Fin K)) → Prop) : ℝ := by
  classical exact ∑ ω : α → Option (Fin K), if E ω then catWeight w ω else 0

private lemma catProb_nonneg {w : Option (Fin K) → ℝ}
    (hw0 : ∀ c, 0 ≤ w c) (E : (α → Option (Fin K)) → Prop) :
    0 ≤ catProb w E := by
  classical
  unfold catProb
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact catWeight_nonneg hw0 ω
  · exact le_rfl

private lemma catProb_mono {w : Option (Fin K) → ℝ}
    (hw0 : ∀ c, 0 ≤ w c) {E F : (α → Option (Fin K)) → Prop}
    (h : ∀ ω, E ω → F ω) :
    catProb w E ≤ catProb w F := by
  classical
  unfold catProb
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hE : E ω
  · simp [hE, h ω hE]
  · simp only [hE, ↓reduceIte]
    split_ifs
    · exact catWeight_nonneg hw0 ω
    · exact le_rfl

private lemma catProb_or_le {w : Option (Fin K) → ℝ}
    (hw0 : ∀ c, 0 ≤ w c) (E F : (α → Option (Fin K)) → Prop) :
    catProb w (fun ω => E ω ∨ F ω) ≤ catProb w E + catProb w F := by
  classical
  unfold catProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hw := catWeight_nonneg hw0 ω
  by_cases hE : E ω <;> by_cases hF : F ω
  · simp [hE, hF]; linarith
  · simp [hE, hF]
  · simp [hE, hF]
  · simp [hE, hF]

private lemma catProb_exists_finset_le {ι : Type*} {w : Option (Fin K) → ℝ}
    (hw0 : ∀ c, 0 ≤ w c) (I : Finset ι)
    (E : ι → (α → Option (Fin K)) → Prop) :
    catProb w (fun ω => ∃ i ∈ I, E i ω) ≤ ∑ i ∈ I, catProb w (E i) := by
  classical
  unfold catProb
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h
  · rcases h with ⟨i0, hi0, hEi0⟩
    have hle : (if E i0 ω then catWeight w ω else 0) ≤
        ∑ i ∈ I, if E i ω then catWeight w ω else 0 := by
      refine Finset.single_le_sum
        (f := fun i => if E i ω then catWeight w ω else 0) (fun i _ => ?_) hi0
      dsimp only
      split_ifs
      · exact catWeight_nonneg hw0 ω
      · exact le_rfl
    simpa [hEi0] using hle
  · refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact catWeight_nonneg hw0 ω
    · exact le_rfl

private lemma exists_not_of_catProb_lt_one {w : Option (Fin K) → ℝ}
    (hw1 : ∑ c : Option (Fin K), w c = 1)
    {E : (α → Option (Fin K)) → Prop}
    (hlt : catProb w E < 1) :
    ∃ ω : α → Option (Fin K), ¬ E ω := by
  classical
  by_contra hall
  push_neg at hall
  have h1 : catProb w E = 1 := by
    unfold catProb
    simp [hall, sum_catWeight hw1]
  linarith

private lemma catProb_markov {w : Option (Fin K) → ℝ}
    (hw0 : ∀ c, 0 ≤ w c) {f : (α → Option (Fin K)) → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) {c : ℝ} (hc : 0 < c) :
    catProb w (fun ω => c ≤ f ω) ≤
      (∑ ω : α → Option (Fin K), catWeight w ω * f ω) / c := by
  classical
  rw [le_div_iff₀ hc]
  unfold catProb
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h (catWeight_nonneg hw0 ω)
  · rw [zero_mul]
    exact mul_nonneg (catWeight_nonneg hw0 ω) (hf ω)

/-- Moment generating function of the indicator count of color `some k` on `S`. -/
private lemma sum_catWeight_mul_exp_count {w : Option (Fin K) → ℝ}
    (hw1 : ∑ c : Option (Fin K), w c = 1) (k : Fin K) (S : Finset α) (t : ℝ) :
    ∑ ω : α → Option (Fin K),
      catWeight w ω * Real.exp (t * ((S.filter (fun a => ω a = some k)).card : ℝ)) =
      (1 - w (some k) + w (some k) * Real.exp t) ^ S.card := by
  have hexp : ∀ ω : α → Option (Fin K),
      Real.exp (t * ((S.filter (fun a => ω a = some k)).card : ℝ)) =
        ∏ a : α, if a ∈ S ∧ ω a = some k then Real.exp t else 1 := by
    intro ω
    have hcard : ((S.filter (fun a => ω a = some k)).card : ℝ) =
        ∑ a : α, if a ∈ S ∧ ω a = some k then (1 : ℝ) else 0 := by
      have hfilt : S.filter (fun a => ω a = some k) =
          Finset.univ.filter (fun a => a ∈ S ∧ ω a = some k) := by
        ext a
        simp
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    rw [hcard, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun a _ => ?_
    split_ifs <;> simp
  have hterm : ∀ ω : α → Option (Fin K),
      catWeight w ω * Real.exp (t * ((S.filter (fun a => ω a = some k)).card : ℝ)) =
        ∏ a : α, (if a ∈ S ∧ ω a = some k then w (ω a) * Real.exp t else w (ω a)) := by
    intro ω
    rw [hexp ω, catWeight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun (a : α) (c : Option (Fin K)) => if a ∈ S ∧ c = some k then w c * Real.exp t else w c)]
  have hfactor : ∀ a : α,
      (∑ c : Option (Fin K), if a ∈ S ∧ c = some k then w c * Real.exp t else w c) =
        if a ∈ S then 1 - w (some k) + w (some k) * Real.exp t else 1 := by
    intro a
    by_cases ha : a ∈ S
    · simp only [ha, true_and, ↓reduceIte]
      have hsplit : (∑ c : Option (Fin K), if c = some k then w c * Real.exp t else w c) =
          w (some k) * Real.exp t + ∑ c ∈ Finset.univ.erase (some k), w c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (some k))]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun c hc => ?_
          have hne : c ≠ some k := (Finset.mem_erase.mp hc).1
          simp [hne]
      have herase : ∑ c ∈ Finset.univ.erase (some k), w c = 1 - w (some k) := by
        have hsum := Finset.add_sum_erase Finset.univ w (Finset.mem_univ (some k))
        linarith
      rw [hsplit, herase]
      ring
    · simp only [ha, false_and, ↓reduceIte, hw1]
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hcardS : (Finset.univ.filter (fun a : α => a ∈ S)).card = S.card := by
    congr 1
    ext a
    simp
  rw [hcardS]

private lemma chernoff_lower {w : Option (Fin K) → ℝ}
    (hw0 : ∀ c, 0 ≤ w c) (hw1 : ∑ c : Option (Fin K), w c = 1)
    (k : Fin K) {δ : ℝ} (hδ0 : 0 ≤ δ) (S : Finset α) :
    catProb w (fun ω =>
      ((S.filter (fun a => ω a = some k)).card : ℝ) ≤
        (1 - δ) * (w (some k) * (S.card : ℝ))) ≤
      Real.exp (-(δ ^ 2 / 2) * (w (some k) * (S.card : ℝ))) := by
  set p := w (some k)
  have hp0 : 0 ≤ p := hw0 (some k)
  set μ := p * (S.card : ℝ)
  have hmono : catProb w (fun ω =>
      ((S.filter (fun a => ω a = some k)).card : ℝ) ≤ (1 - δ) * μ) ≤
      catProb w (fun ω =>
        Real.exp (-δ * ((1 - δ) * μ)) ≤
          Real.exp (-δ * ((S.filter (fun a => ω a = some k)).card : ℝ))) := by
    apply catProb_mono hw0
    intro ω hω
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmarkov := catProb_markov hw0
    (f := fun ω => Real.exp (-δ * ((S.filter (fun a => ω a = some k)).card : ℝ)))
    (fun ω => (Real.exp_pos _).le) (Real.exp_pos (-δ * ((1 - δ) * μ)))
  have hmgf := sum_catWeight_mul_exp_count hw1 k S (-δ)
  have hbase : 1 - p + p * Real.exp (-δ) ≤ Real.exp (p * (-δ + δ ^ 2 / 2)) := by
    have h1 : 1 - p + p * Real.exp (-δ) ≤ 1 + p * (-δ + δ ^ 2 / 2) := by
      have hexp := exp_neg_le_one_sub_add_sq_half hδ0
      nlinarith
    exact h1.trans (by linarith [Real.add_one_le_exp (p * (-δ + δ ^ 2 / 2))])
  have hbase0 : 0 ≤ 1 - p + p * Real.exp (-δ) := by
    have hp1 : p ≤ 1 := by
      have hle : w (some k) ≤ ∑ c : Option (Fin K), w c :=
        Finset.single_le_sum (fun c _ => hw0 c) (Finset.mem_univ (some k))
      linarith
    have := Real.exp_pos (-δ)
    nlinarith
  have hpow : (1 - p + p * Real.exp (-δ)) ^ S.card ≤
      Real.exp (μ * (-δ + δ ^ 2 / 2)) := by
    calc
      (1 - p + p * Real.exp (-δ)) ^ S.card
          ≤ (Real.exp (p * (-δ + δ ^ 2 / 2))) ^ S.card := pow_le_pow_left₀ hbase0 hbase _
      _ = Real.exp ((S.card : ℝ) * (p * (-δ + δ ^ 2 / 2))) := by
            rw [← Real.exp_nat_mul]
      _ = Real.exp (μ * (-δ + δ ^ 2 / 2)) := by
            congr 1; simp only [μ]; ring
  calc
    catProb w (fun ω =>
        ((S.filter (fun a => ω a = some k)).card : ℝ) ≤ (1 - δ) * μ)
        ≤ catProb w (fun ω =>
            Real.exp (-δ * ((1 - δ) * μ)) ≤
              Real.exp (-δ * ((S.filter (fun a => ω a = some k)).card : ℝ))) := hmono
    _ ≤ (∑ ω, catWeight w ω *
          Real.exp (-δ * ((S.filter (fun a => ω a = some k)).card : ℝ))) /
          Real.exp (-δ * ((1 - δ) * μ)) := hmarkov
    _ = (1 - p + p * Real.exp (-δ)) ^ S.card / Real.exp (-δ * ((1 - δ) * μ)) := by
          rw [hmgf]
    _ ≤ Real.exp (μ * (-δ + δ ^ 2 / 2)) / Real.exp (-δ * ((1 - δ) * μ)) :=
          div_le_div_of_nonneg_right hpow (Real.exp_pos _).le
    _ = Real.exp (-(δ ^ 2 / 2) * μ) := by
          rw [← Real.exp_sub]
          congr 1
          ring

private lemma chernoff_upper {w : Option (Fin K) → ℝ}
    (hw0 : ∀ c, 0 ≤ w c) (hw1 : ∑ c : Option (Fin K), w c = 1)
    (k : Fin K) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (S : Finset α) :
    catProb w (fun ω =>
      (1 + δ) * (w (some k) * (S.card : ℝ)) ≤
        ((S.filter (fun a => ω a = some k)).card : ℝ)) ≤
      Real.exp (-(δ ^ 2 / 4) * (w (some k) * (S.card : ℝ))) := by
  set p := w (some k)
  have hp0 : 0 ≤ p := hw0 (some k)
  set μ := p * (S.card : ℝ)
  set t := δ / 2
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by dsimp only [t]; linarith
  have hmono : catProb w (fun ω =>
      (1 + δ) * μ ≤ ((S.filter (fun a => ω a = some k)).card : ℝ)) ≤
      catProb w (fun ω =>
        Real.exp (t * ((1 + δ) * μ)) ≤
          Real.exp (t * ((S.filter (fun a => ω a = some k)).card : ℝ))) := by
    apply catProb_mono hw0
    intro ω hω
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmarkov := catProb_markov hw0
    (f := fun ω => Real.exp (t * ((S.filter (fun a => ω a = some k)).card : ℝ)))
    (fun ω => (Real.exp_pos _).le) (Real.exp_pos (t * ((1 + δ) * μ)))
  have hmgf := sum_catWeight_mul_exp_count hw1 k S t
  have hbase : 1 - p + p * Real.exp t ≤ Real.exp (p * (t + t ^ 2)) := by
    have h1 : 1 - p + p * Real.exp t ≤ 1 + p * (t + t ^ 2) := by
      have hexp := exp_le_one_add_add_sq ht0 ht1
      nlinarith
    exact h1.trans (by linarith [Real.add_one_le_exp (p * (t + t ^ 2))])
  have hbase0 : 0 ≤ 1 - p + p * Real.exp t := by
    have hp1 : p ≤ 1 := by
      have hle : w (some k) ≤ ∑ c : Option (Fin K), w c :=
        Finset.single_le_sum (fun c _ => hw0 c) (Finset.mem_univ (some k))
      linarith
    have := Real.exp_pos t
    nlinarith
  have hpow : (1 - p + p * Real.exp t) ^ S.card ≤ Real.exp (μ * (t + t ^ 2)) := by
    calc
      (1 - p + p * Real.exp t) ^ S.card
          ≤ (Real.exp (p * (t + t ^ 2))) ^ S.card := pow_le_pow_left₀ hbase0 hbase _
      _ = Real.exp ((S.card : ℝ) * (p * (t + t ^ 2))) := by
            rw [← Real.exp_nat_mul]
      _ = Real.exp (μ * (t + t ^ 2)) := by
            congr 1; simp only [μ]; ring
  calc
    catProb w (fun ω =>
        (1 + δ) * μ ≤ ((S.filter (fun a => ω a = some k)).card : ℝ))
        ≤ catProb w (fun ω =>
            Real.exp (t * ((1 + δ) * μ)) ≤
              Real.exp (t * ((S.filter (fun a => ω a = some k)).card : ℝ))) := hmono
    _ ≤ (∑ ω, catWeight w ω *
          Real.exp (t * ((S.filter (fun a => ω a = some k)).card : ℝ))) /
          Real.exp (t * ((1 + δ) * μ)) := hmarkov
    _ = (1 - p + p * Real.exp t) ^ S.card / Real.exp (t * ((1 + δ) * μ)) := by
          rw [hmgf]
    _ ≤ Real.exp (μ * (t + t ^ 2)) / Real.exp (t * ((1 + δ) * μ)) :=
          div_le_div_of_nonneg_right hpow (Real.exp_pos _).le
    _ = Real.exp (-(δ ^ 2 / 4) * μ) := by
          rw [← Real.exp_sub]
          congr 1
          simp only [t]
          ring

private lemma chernoff_two_sided {w : Option (Fin K) → ℝ}
    (hw0 : ∀ c, 0 ≤ w c) (hw1 : ∑ c : Option (Fin K), w c = 1)
    (k : Fin K) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (S : Finset α) :
    catProb w (fun ω =>
      δ * (w (some k) * (S.card : ℝ)) <
        |((S.filter (fun a => ω a = some k)).card : ℝ) - w (some k) * (S.card : ℝ)|) ≤
      2 * Real.exp (-(δ ^ 2 / 4) * (w (some k) * (S.card : ℝ))) := by
  set p := w (some k)
  set μ := p * (S.card : ℝ)
  have hμ0 : 0 ≤ μ := mul_nonneg (hw0 (some k)) (Nat.cast_nonneg _)
  have hsub : catProb w (fun ω =>
      δ * μ < |((S.filter (fun a => ω a = some k)).card : ℝ) - μ|) ≤
      catProb w (fun ω =>
        ((S.filter (fun a => ω a = some k)).card : ℝ) ≤ (1 - δ) * μ ∨
          (1 + δ) * μ ≤ ((S.filter (fun a => ω a = some k)).card : ℝ)) := by
    apply catProb_mono hw0
    intro ω hω
    rw [lt_abs] at hω
    rcases hω with h1 | h2
    · right; linarith
    · left; linarith
  have hor := catProb_or_le hw0
    (fun ω => ((S.filter (fun a => ω a = some k)).card : ℝ) ≤ (1 - δ) * μ)
    (fun ω => (1 + δ) * μ ≤ ((S.filter (fun a => ω a = some k)).card : ℝ))
  have hlo := chernoff_lower hw0 hw1 k hδ0 S
  have hhi := chernoff_upper hw0 hw1 k hδ0 hδ1 S
  have hexp_le : Real.exp (-(δ ^ 2 / 2) * μ) ≤ Real.exp (-(δ ^ 2 / 4) * μ) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg δ]
  linarith

end FiniteCategorical

section Helpers

private lemma eps12_pow_twelve {ε : ℝ} (hε0 : 0 < ε) : (eps12 ε) ^ 12 = ε := by
  change (ε ^ ((1 : ℝ) / 12)) ^ (12 : ℕ) = ε
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
  norm_num

private lemma pairArcCard_filter_eq {V : Type} [Fintype V] [DecidableEq V]
    {K : ℕ} (G : Finset (V × V)) (ω : (V × V) → Option (Fin K)) (k : Fin K)
    (A B : Finset V) :
    pairArcCard (G.filter (fun a => ω a = some k)) A B =
      ((G.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B)).filter (fun a => ω a = some k)).card := by
  unfold pairArcCard
  congr 1
  ext a
  simp only [Finset.mem_filter]
  tauto

end Helpers

set_option maxHeartbeats 1600000 in
/-- Unified splitting lemma: given an `(ε, d)`-regular pair `(X, Y)` in `G`,
produces `K` edge-disjoint `(ε^{1/12}, γ_k)`-regular subgraphs `J_k ⊆ G` that
simultaneously preserve good outdegrees on `X` and good indegrees on `Y`. -/
private lemma lemma37_unified
    (ε d : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (K : ℕ) (hK : 1 ≤ K) (γ : Fin K → ℝ)
    (hγ_pos : ∀ k, 0 < γ k) (hγ_sum : (∑ k : Fin K, γ k) ≤ d)
    (_hγ_le1 : ∀ k, γ k ≤ 1) (hγ_lb : ∀ k, 100 * eps12 ε ≤ γ k) :
    ∃ m0 : ℕ, 3 ≤ m0 ∧ ∀ m : ℕ, m0 ≤ m →
    ∀ {V : Type} [Fintype V] [DecidableEq V],
    ∀ (X Y : Finset V), X.card = m → Y.card = m → Disjoint X Y →
    ∀ G : Finset (V × V), (∀ a ∈ G, a.1 ∈ X ∧ a.2 ∈ Y) →
    IsEpsDRegular ε d G X Y →
      ∃ J : Fin K → Finset (V × V),
        (∀ k, J k ⊆ G) ∧
        (∀ k l, k ≠ l → Disjoint (J k) (J l)) ∧
        (∀ k, IsEpsDRegular (eps12 ε) (γ k) (J k) X Y) ∧
        (∀ x ∈ X, |(pairArcCard G {x} Y : ℝ) - d * (m : ℝ)| ≤ ε * (m : ℝ) →
          ∀ k, |(pairArcCard (J k) {x} Y : ℝ) - γ k * (m : ℝ)| ≤ eps12 ε * (m : ℝ)) ∧
        (∀ y ∈ Y, |(pairArcCard G X {y} : ℝ) - d * (m : ℝ)| ≤ ε * (m : ℝ) →
          ∀ k, |(pairArcCard (J k) X {y} : ℝ) - γ k * (m : ℝ)| ≤ eps12 ε * (m : ℝ)) := by
  set η : ℝ := eps12 ε
  have hη0 : 0 < η := Real.rpow_pos_of_pos hε0 _
  have hη12 : η ^ 12 = ε := eps12_pow_twelve hε0
  -- Deduce `100 * η ≤ d ≤ 1`, hence `η ≤ 1 / 100` and `ε ≤ η / 100`.
  have hη_le_d : 100 * η ≤ d := by
    let k0 : Fin K := ⟨0, by omega⟩
    have h1 : 100 * η ≤ γ k0 := hγ_lb k0
    have h2 : γ k0 ≤ ∑ k : Fin K, γ k :=
      Finset.single_le_sum (fun k _ => (hγ_pos k).le) (Finset.mem_univ k0)
    linarith
  have hη_le_hun : η ≤ 1 / 100 := by linarith
  have hη_lt1 : η < 1 := by linarith
  have hε_le_η_div : ε ≤ η / 100 := by
    have hpow11 : η ^ 11 ≤ 1 / 100 := by
      have h1 : η ^ 11 ≤ η ^ 1 := pow_le_pow_of_le_one hη0.le (by linarith) (by omega)
      linarith
    have h12 : η ^ 12 = η * η ^ 11 := by ring
    nlinarith
  have hε_le_η : ε ≤ η := by linarith
  have h2ε_le_d_half : 2 * ε ≤ d / 2 := by linarith
  -- Constants for the Chernoff exponents.
  set cPair : ℝ := η ^ 5 / 2
  set cDeg : ℝ := η ^ 3 / 2
  have hcPair : 0 < cPair := by positivity
  have hcDeg : 0 < cDeg := by positivity
  -- Choose `m0` large enough for all three union-bound terms to be `< 1/3`,
  -- keeping `m0` opaque to prevent `whnf` from unfolding `Nat.ceil` expressions.
  have hm0_spec : ∃ m0 : ℕ, 3 ≤ m0 ∧
      3 / cPair ≤ (m0 : ℝ) ∧ (7 : ℝ) * (K : ℝ) ≤ (m0 : ℝ) ∧
      13 * (K : ℝ) / cDeg ^ 2 ≤ (m0 : ℝ) := by
    refine ⟨max 3 (max (max (Nat.ceil (3 / cPair)) (7 * K))
      (Nat.ceil (13 * (K : ℝ) / cDeg ^ 2))), le_max_left _ _, ?_, ?_, ?_⟩
    · exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))
    · have hnat : 7 * K ≤ max 3 (max (max (Nat.ceil (3 / cPair)) (7 * K))
          (Nat.ceil (13 * (K : ℝ) / cDeg ^ 2))) :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact_mod_cast hnat
    · exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr
        (le_trans (le_max_right _ _) (le_max_right _ _)))
  rcases hm0_spec with ⟨m0, hm0_3, hm0_pair, hm0_7K, hm0_deg⟩
  refine ⟨m0, hm0_3, ?_⟩
  intro m hm V _ _ X Y hX hY _hdisj G _hG hReg
  have hm3 : 3 ≤ m := le_trans hm0_3 hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_cast : (m0 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hm_pair : 3 / cPair ≤ (m : ℝ) := le_trans hm0_pair hm_cast
  have hm_7K : (7 : ℝ) * (K : ℝ) ≤ (m : ℝ) := le_trans hm0_7K hm_cast
  have hm_deg : 13 * (K : ℝ) / cDeg ^ 2 ≤ (m : ℝ) := le_trans hm0_deg hm_cast
  -- Define the categorical probability weights on `Option (Fin K)`.
  let w : Option (Fin K) → ℝ := fun c =>
    match c with
    | some k => γ k / d
    | none => 1 - ∑ k : Fin K, γ k / d
  have hw_sum_some : ∑ k : Fin K, γ k / d ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hd0]
    exact hγ_sum
  have hw0 : ∀ c : Option (Fin K), 0 ≤ w c := by
    intro c
    cases c with
    | none =>
      dsimp only [w]
      linarith
    | some k =>
      dsimp only [w]
      exact div_nonneg (hγ_pos k).le hd0.le
  have hw1 : ∑ c : Option (Fin K), w c = 1 := by
    rw [Fintype.sum_option]
    dsimp only [w]
    ring
  -- Helper: `δ = η / 4` satisfies `0 ≤ δ ≤ 1`.
  set δ : ℝ := η / 4
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith
  -- Define the three families of bad events on `ω : (V × V) → Option (Fin K)`.
  let qualPairs : Finset (Finset V × Finset V) :=
    (X.powerset ×ˢ Y.powerset).filter
      (fun p => η * (m : ℝ) ≤ (p.1.card : ℝ) ∧ η * (m : ℝ) ≤ (p.2.card : ℝ))
  let badPair (k : Fin K) (p : Finset V × Finset V)
      (ω : (V × V) → Option (Fin K)) : Prop :=
    let S := G.filter (fun a => a.1 ∈ p.1 ∧ a.2 ∈ p.2)
    δ * (w (some k) * (S.card : ℝ)) <
      |((S.filter (fun a => ω a = some k)).card : ℝ) - w (some k) * (S.card : ℝ)|
  let qualX : Finset V :=
    X.filter (fun x => |(pairArcCard G {x} Y : ℝ) - d * (m : ℝ)| ≤ ε * (m : ℝ))
  let badOut (k : Fin K) (x : V) (ω : (V × V) → Option (Fin K)) : Prop :=
    let S := G.filter (fun a => a.1 ∈ ({x} : Finset V) ∧ a.2 ∈ Y)
    δ * (w (some k) * (S.card : ℝ)) <
      |((S.filter (fun a => ω a = some k)).card : ℝ) - w (some k) * (S.card : ℝ)|
  let qualY : Finset V :=
    Y.filter (fun y => |(pairArcCard G X {y} : ℝ) - d * (m : ℝ)| ≤ ε * (m : ℝ))
  let badIn (k : Fin K) (y : V) (ω : (V × V) → Option (Fin K)) : Prop :=
    let S := G.filter (fun a => a.1 ∈ X ∧ a.2 ∈ ({y} : Finset V))
    δ * (w (some k) * (S.card : ℝ)) <
      |((S.filter (fun a => ω a = some k)).card : ℝ) - w (some k) * (S.card : ℝ)|
  let E1 (ω : (V × V) → Option (Fin K)) : Prop :=
    ∃ k ∈ (Finset.univ : Finset (Fin K)), ∃ p ∈ qualPairs, badPair k p ω
  let E2 (ω : (V × V) → Option (Fin K)) : Prop :=
    ∃ k ∈ (Finset.univ : Finset (Fin K)), ∃ x ∈ qualX, badOut k x ω
  let E3 (ω : (V × V) → Option (Fin K)) : Prop :=
    ∃ k ∈ (Finset.univ : Finset (Fin K)), ∃ y ∈ qualY, badIn k y ω
  -- Bound `catProb w E1 ≤ 2 / 7`.
  have hE1 : catProb w E1 ≤ 2 / 7 := by
    have hstep1 : catProb w E1 ≤
        ∑ k : Fin K, ∑ p ∈ qualPairs, catProb w (badPair k p) := by
      refine (catProb_exists_finset_le hw0 Finset.univ _).trans ?_
      refine Finset.sum_le_sum fun k _ => ?_
      exact catProb_exists_finset_le hw0 qualPairs (badPair k)
    have hterm : ∀ k : Fin K, ∀ p ∈ qualPairs,
        catProb w (badPair k p) ≤ 2 * Real.exp (-cPair * (m : ℝ) ^ 2) := by
      intro k p hp
      simp only [qualPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
      rcases hp with ⟨⟨hAsub, hBsub⟩, hAcard, hBcard⟩
      set S := G.filter (fun a => a.1 ∈ p.1 ∧ a.2 ∈ p.2)
      have hcher := chernoff_two_sided (α := V × V) hw0 hw1 k hδ0 hδ1 S
      -- Lower bound `w (some k) * S.card ≥ 50 * η^3 * m^2`.
      have hA_eps : ε * (X.card : ℝ) ≤ (p.1.card : ℝ) := by
        rw [hX]; exact le_trans (mul_le_mul_of_nonneg_right hε_le_η hm_pos.le) hAcard
      have hB_eps : ε * (Y.card : ℝ) ≤ (p.2.card : ℝ) := by
        rw [hY]; exact le_trans (mul_le_mul_of_nonneg_right hε_le_η hm_pos.le) hBcard
      have hdens_diff : |pairDensity G X Y - pairDensity G p.1 p.2| ≤ ε :=
        hReg.1 p.1 p.2 hAsub hBsub hA_eps hB_eps
      have hdens_d : |pairDensity G X Y - d| ≤ ε := hReg.2
      have hdens_lb : d / 2 ≤ pairDensity G p.1 p.2 := by
        have habs : |pairDensity G p.1 p.2 - d| ≤ 2 * ε := by
          have htri := abs_add_le (pairDensity G p.1 p.2 - pairDensity G X Y)
            (pairDensity G X Y - d)
          rw [abs_sub_comm (pairDensity G p.1 p.2)] at htri
          have heq : (pairDensity G p.1 p.2 - pairDensity G X Y) +
              (pairDensity G X Y - d) = pairDensity G p.1 p.2 - d := by ring
          rw [heq] at htri
          linarith
        linarith [(abs_le.mp habs).1]
      have hApos : (0 : ℝ) < (p.1.card : ℝ) := lt_of_lt_of_le (by positivity) hAcard
      have hBpos : (0 : ℝ) < (p.2.card : ℝ) := lt_of_lt_of_le (by positivity) hBcard
      have hScard_eq : (S.card : ℝ) =
          pairDensity G p.1 p.2 * ((p.1.card : ℝ) * (p.2.card : ℝ)) := by
        have hSc : S.card = pairArcCard G p.1 p.2 := rfl
        rw [hSc, pairDensity]
        have hne : (p.1.card : ℝ) * (p.2.card : ℝ) ≠ 0 := ne_of_gt (mul_pos hApos hBpos)
        field_simp [hne]
      have hAB_lb : η ^ 2 * (m : ℝ) ^ 2 ≤ (p.1.card : ℝ) * (p.2.card : ℝ) := by
        have h1 : (η * (m : ℝ)) * (η * (m : ℝ)) ≤ (p.1.card : ℝ) * (p.2.card : ℝ) :=
          mul_le_mul hAcard hBcard (by positivity) hApos.le
        linarith
      have hμ_lb : 50 * η ^ 3 * (m : ℝ) ^ 2 ≤ w (some k) * (S.card : ℝ) := by
        have hw_eq : w (some k) = γ k / d := rfl
        rw [hw_eq, hScard_eq]
        have h1 : (γ k / d) * (d / 2) = γ k / 2 := by
          field_simp [hd0.ne']
        have h2 : (γ k / d) * (d / 2 * (η ^ 2 * (m : ℝ) ^ 2)) ≤
            (γ k / d) * (pairDensity G p.1 p.2 * ((p.1.card : ℝ) * (p.2.card : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg (hγ_pos k).le hd0.le)
          exact mul_le_mul hdens_lb hAB_lb (by positivity) (by linarith)
        have h3 : (γ k / d) * (d / 2 * (η ^ 2 * (m : ℝ) ^ 2)) =
            (γ k / 2) * (η ^ 2 * (m : ℝ) ^ 2) := by
          field_simp [hd0.ne']
          ring
        have hγk : 50 * η ≤ γ k / 2 := by linarith [hγ_lb k]
        have h4 : (50 * η) * (η ^ 2 * (m : ℝ) ^ 2) ≤ (γ k / 2) * (η ^ 2 * (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hγk (by positivity)
        have h5 : (50 * η) * (η ^ 2 * (m : ℝ) ^ 2) = 50 * η ^ 3 * (m : ℝ) ^ 2 := by ring
        linarith
      have hexp_bound : -(δ ^ 2 / 4) * (w (some k) * (S.card : ℝ)) ≤
          -cPair * (m : ℝ) ^ 2 := by
        have hδsq : δ ^ 2 / 4 = η ^ 2 / 64 := by simp only [δ]; ring
        rw [hδsq]
        have hmul : (η ^ 2 / 64) * (50 * η ^ 3 * (m : ℝ) ^ 2) ≤
            (η ^ 2 / 64) * (w (some k) * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hμ_lb (by positivity)
        have hcmp : cPair * (m : ℝ) ^ 2 ≤ (η ^ 2 / 64) * (50 * η ^ 3 * (m : ℝ) ^ 2) := by
          simp only [cPair]
          have hpos : 0 ≤ η ^ 5 * (m : ℝ) ^ 2 := by positivity
          nlinarith
        linarith
      calc
        catProb w (badPair k p)
            ≤ 2 * Real.exp (-(δ ^ 2 / 4) * (w (some k) * (S.card : ℝ))) := hcher
        _ ≤ 2 * Real.exp (-cPair * (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (by norm_num)
    have hsum_le : ∑ k : Fin K, ∑ p ∈ qualPairs, catProb w (badPair k p) ≤
        (K : ℝ) * (qualPairs.card : ℝ) * (2 * Real.exp (-cPair * (m : ℝ) ^ 2)) := by
      calc
        ∑ k : Fin K, ∑ p ∈ qualPairs, catProb w (badPair k p)
            ≤ ∑ _k : Fin K, ∑ _p ∈ qualPairs, (2 * Real.exp (-cPair * (m : ℝ) ^ 2)) :=
              Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun p hp => hterm k p hp
        _ = (K : ℝ) * (qualPairs.card : ℝ) * (2 * Real.exp (-cPair * (m : ℝ) ^ 2)) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hqual_card : (qualPairs.card : ℝ) ≤ Real.exp (2 * (m : ℝ)) := by
      have hsub : qualPairs.card ≤ (X.powerset ×ˢ Y.powerset).card :=
        Finset.card_filter_le _ _
      have hprod : (X.powerset ×ˢ Y.powerset).card = 4 ^ m := by
        rw [Finset.card_product, Finset.card_powerset, Finset.card_powerset, hX, hY]
        rw [← mul_pow]
        norm_num
      have h4m : ((4 ^ m : ℕ) : ℝ) ≤ Real.exp (2 * (m : ℝ)) := by
        push_cast
        calc
          (4 : ℝ) ^ m ≤ (Real.exp 2) ^ m := pow_le_pow_left₀ (by norm_num) four_le_exp_two m
          _ = Real.exp ((m : ℝ) * 2) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (2 * (m : ℝ)) := by ring_nf
      exact le_trans (Nat.cast_le.mpr (hsub.trans_eq hprod)) h4m
    have hexp_comb : Real.exp (2 * (m : ℝ)) * Real.exp (-cPair * (m : ℝ) ^ 2) ≤
        Real.exp (-(m : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcm : 3 ≤ (m : ℝ) * cPair := (div_le_iff₀ hcPair).mp hm_pair
      have hmul : 3 * (m : ℝ) ≤ (m : ℝ) * cPair * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hcm hm_pos.le
      linarith only [hmul]
    have hexp_inv : Real.exp (-(m : ℝ)) ≤ 1 / (m : ℝ) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ hm_pos (by linarith [Real.add_one_le_exp (m : ℝ)])
    calc
      catProb w E1
          ≤ (K : ℝ) * (qualPairs.card : ℝ) * (2 * Real.exp (-cPair * (m : ℝ) ^ 2)) :=
            hstep1.trans hsum_le
      _ ≤ (K : ℝ) * Real.exp (2 * (m : ℝ)) * (2 * Real.exp (-cPair * (m : ℝ) ^ 2)) := by
            gcongr
      _ = 2 * (K : ℝ) * (Real.exp (2 * (m : ℝ)) * Real.exp (-cPair * (m : ℝ) ^ 2)) := by ring
      _ ≤ 2 * (K : ℝ) * Real.exp (-(m : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hexp_comb (by positivity)
      _ ≤ 2 * (K : ℝ) * (1 / (m : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ ≤ 2 / 7 := by
            rw [mul_one_div, div_le_iff₀ hm_pos]
            linarith
  -- Bound `catProb w E2 ≤ 4 / 13`.
  have hE2 : catProb w E2 ≤ 4 / 13 := by
    have hstep1 : catProb w E2 ≤
        ∑ k : Fin K, ∑ x ∈ qualX, catProb w (badOut k x) := by
      refine (catProb_exists_finset_le hw0 Finset.univ _).trans ?_
      refine Finset.sum_le_sum fun k _ => ?_
      exact catProb_exists_finset_le hw0 qualX (badOut k)
    have hterm : ∀ k : Fin K, ∀ x ∈ qualX,
        catProb w (badOut k x) ≤ 2 * Real.exp (-cDeg * (m : ℝ)) := by
      intro k x hx
      simp only [qualX, Finset.mem_filter] at hx
      set S := G.filter (fun a => a.1 ∈ ({x} : Finset V) ∧ a.2 ∈ Y)
      have hcher := chernoff_two_sided (α := V × V) hw0 hw1 k hδ0 hδ1 S
      have hS_lb : (d / 2) * (m : ℝ) ≤ (S.card : ℝ) := by
        have hSc : S.card = pairArcCard G {x} Y := rfl
        rw [hSc]
        have h1 := (abs_le.mp hx.2).1
        have h2 : ε * (m : ℝ) ≤ (d / 2) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [h2ε_le_d_half, hε0]) hm_pos.le
        linarith only [h1, h2]
      have hμ_lb : 50 * η * (m : ℝ) ≤ w (some k) * (S.card : ℝ) := by
        have hw_eq : w (some k) = γ k / d := rfl
        rw [hw_eq]
        have h2 : (γ k / d) * ((d / 2) * (m : ℝ)) ≤ (γ k / d) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_left hS_lb (div_nonneg (hγ_pos k).le hd0.le)
        have h3 : (γ k / d) * ((d / 2) * (m : ℝ)) = (γ k / 2) * (m : ℝ) := by
          field_simp [hd0.ne']
          ring
        have hγk : 50 * η ≤ γ k / 2 := by linarith only [hγ_lb k]
        have h4 : (50 * η) * (m : ℝ) ≤ (γ k / 2) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hγk hm_pos.le
        linarith only [h2, h3, h4]
      have hexp_bound : -(δ ^ 2 / 4) * (w (some k) * (S.card : ℝ)) ≤ -cDeg * (m : ℝ) := by
        have hδsq : δ ^ 2 / 4 = η ^ 2 / 64 := by simp only [δ]; ring
        rw [hδsq]
        have hmul : (η ^ 2 / 64) * (50 * η * (m : ℝ)) ≤
            (η ^ 2 / 64) * (w (some k) * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hμ_lb (by positivity)
        have hcmp : cDeg * (m : ℝ) ≤ (η ^ 2 / 64) * (50 * η * (m : ℝ)) := by
          have hpos : 0 ≤ η ^ 3 * (m : ℝ) := by positivity
          have hdiff : (η ^ 2 / 64) * (50 * η * (m : ℝ)) - cDeg * (m : ℝ) =
              (9 / 32) * (η ^ 3 * (m : ℝ)) := by simp only [cDeg]; ring
          linarith only [hpos, hdiff]
        linarith only [hmul, hcmp]
      calc
        catProb w (badOut k x)
            ≤ 2 * Real.exp (-(δ ^ 2 / 4) * (w (some k) * (S.card : ℝ))) := hcher
        _ ≤ 2 * Real.exp (-cDeg * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (by norm_num)
    have hsum_le : ∑ k : Fin K, ∑ x ∈ qualX, catProb w (badOut k x) ≤
        (K : ℝ) * (qualX.card : ℝ) * (2 * Real.exp (-cDeg * (m : ℝ))) := by
      calc
        ∑ k : Fin K, ∑ x ∈ qualX, catProb w (badOut k x)
            ≤ ∑ _k : Fin K, ∑ _x ∈ qualX, (2 * Real.exp (-cDeg * (m : ℝ))) :=
              Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun x hx => hterm k x hx
        _ = (K : ℝ) * (qualX.card : ℝ) * (2 * Real.exp (-cDeg * (m : ℝ))) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hqX : (qualX.card : ℝ) ≤ (m : ℝ) := by
      have : qualX.card ≤ X.card := Finset.card_filter_le _ _
      exact_mod_cast this.trans_eq hX
    have hexp_inv : Real.exp (-cDeg * (m : ℝ)) ≤ 2 / (cDeg * (m : ℝ)) ^ 2 := by
      have hpos : 0 < cDeg * (m : ℝ) := mul_pos hcDeg hm_pos
      have hsq := sq_div_two_le_exp hpos.le
      rw [neg_mul, Real.exp_neg]
      have h2 : (Real.exp (cDeg * (m : ℝ)))⁻¹ ≤ ((cDeg * (m : ℝ)) ^ 2 / 2)⁻¹ :=
        inv_anti₀ (by positivity) hsq
      rw [inv_div] at h2
      exact h2
    have hbound : 2 * (K : ℝ) * (m : ℝ) * (2 / (cDeg * (m : ℝ)) ^ 2) ≤ 4 / 13 := by
      have hsimpl : 2 * (K : ℝ) * (m : ℝ) * (2 / (cDeg * (m : ℝ)) ^ 2) =
          4 * (K : ℝ) / (cDeg ^ 2 * (m : ℝ)) := by
        field_simp [hcDeg.ne', hm_pos.ne']
        ring
      rw [hsimpl, div_le_iff₀ (by positivity)]
      have hcm : 13 * (K : ℝ) ≤ (m : ℝ) * cDeg ^ 2 := (div_le_iff₀ (by positivity)).mp hm_deg
      linarith only [hcm]
    calc
      catProb w E2
          ≤ (K : ℝ) * (qualX.card : ℝ) * (2 * Real.exp (-cDeg * (m : ℝ))) :=
            hstep1.trans hsum_le
      _ ≤ (K : ℝ) * (m : ℝ) * (2 * Real.exp (-cDeg * (m : ℝ))) := by
            gcongr
      _ = 2 * (K : ℝ) * (m : ℝ) * Real.exp (-cDeg * (m : ℝ)) := by ring
      _ ≤ 2 * (K : ℝ) * (m : ℝ) * (2 / (cDeg * (m : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ ≤ 4 / 13 := hbound
  -- Bound `catProb w E3 ≤ 4 / 13` symmetrically.
  have hE3 : catProb w E3 ≤ 4 / 13 := by
    have hstep1 : catProb w E3 ≤
        ∑ k : Fin K, ∑ y ∈ qualY, catProb w (badIn k y) := by
      refine (catProb_exists_finset_le hw0 Finset.univ _).trans ?_
      refine Finset.sum_le_sum fun k _ => ?_
      exact catProb_exists_finset_le hw0 qualY (badIn k)
    have hterm : ∀ k : Fin K, ∀ y ∈ qualY,
        catProb w (badIn k y) ≤ 2 * Real.exp (-cDeg * (m : ℝ)) := by
      intro k y hy
      simp only [qualY, Finset.mem_filter] at hy
      set S := G.filter (fun a => a.1 ∈ X ∧ a.2 ∈ ({y} : Finset V))
      have hcher := chernoff_two_sided (α := V × V) hw0 hw1 k hδ0 hδ1 S
      have hS_lb : (d / 2) * (m : ℝ) ≤ (S.card : ℝ) := by
        have hSc : S.card = pairArcCard G X {y} := rfl
        rw [hSc]
        have h1 := (abs_le.mp hy.2).1
        have h2 : ε * (m : ℝ) ≤ (d / 2) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [h2ε_le_d_half, hε0]) hm_pos.le
        linarith only [h1, h2]
      have hμ_lb : 50 * η * (m : ℝ) ≤ w (some k) * (S.card : ℝ) := by
        have hw_eq : w (some k) = γ k / d := rfl
        rw [hw_eq]
        have h2 : (γ k / d) * ((d / 2) * (m : ℝ)) ≤ (γ k / d) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_left hS_lb (div_nonneg (hγ_pos k).le hd0.le)
        have h3 : (γ k / d) * ((d / 2) * (m : ℝ)) = (γ k / 2) * (m : ℝ) := by
          field_simp [hd0.ne']
          ring
        have hγk : 50 * η ≤ γ k / 2 := by linarith only [hγ_lb k]
        have h4 : (50 * η) * (m : ℝ) ≤ (γ k / 2) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hγk hm_pos.le
        linarith only [h2, h3, h4]
      have hexp_bound : -(δ ^ 2 / 4) * (w (some k) * (S.card : ℝ)) ≤ -cDeg * (m : ℝ) := by
        have hδsq : δ ^ 2 / 4 = η ^ 2 / 64 := by simp only [δ]; ring
        rw [hδsq]
        have hmul : (η ^ 2 / 64) * (50 * η * (m : ℝ)) ≤
            (η ^ 2 / 64) * (w (some k) * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hμ_lb (by positivity)
        have hcmp : cDeg * (m : ℝ) ≤ (η ^ 2 / 64) * (50 * η * (m : ℝ)) := by
          have hpos : 0 ≤ η ^ 3 * (m : ℝ) := by positivity
          have hdiff : (η ^ 2 / 64) * (50 * η * (m : ℝ)) - cDeg * (m : ℝ) =
              (9 / 32) * (η ^ 3 * (m : ℝ)) := by simp only [cDeg]; ring
          linarith only [hpos, hdiff]
        linarith only [hmul, hcmp]
      calc
        catProb w (badIn k y)
            ≤ 2 * Real.exp (-(δ ^ 2 / 4) * (w (some k) * (S.card : ℝ))) := hcher
        _ ≤ 2 * Real.exp (-cDeg * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (by norm_num)
    have hsum_le : ∑ k : Fin K, ∑ y ∈ qualY, catProb w (badIn k y) ≤
        (K : ℝ) * (qualY.card : ℝ) * (2 * Real.exp (-cDeg * (m : ℝ))) := by
      calc
        ∑ k : Fin K, ∑ y ∈ qualY, catProb w (badIn k y)
            ≤ ∑ _k : Fin K, ∑ _y ∈ qualY, (2 * Real.exp (-cDeg * (m : ℝ))) :=
              Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun y hy => hterm k y hy
        _ = (K : ℝ) * (qualY.card : ℝ) * (2 * Real.exp (-cDeg * (m : ℝ))) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hqY : (qualY.card : ℝ) ≤ (m : ℝ) := by
      have : qualY.card ≤ Y.card := Finset.card_filter_le _ _
      exact_mod_cast this.trans_eq hY
    have hexp_inv : Real.exp (-cDeg * (m : ℝ)) ≤ 2 / (cDeg * (m : ℝ)) ^ 2 := by
      have hpos : 0 < cDeg * (m : ℝ) := mul_pos hcDeg hm_pos
      have hsq := sq_div_two_le_exp hpos.le
      rw [neg_mul, Real.exp_neg]
      have h2 : (Real.exp (cDeg * (m : ℝ)))⁻¹ ≤ ((cDeg * (m : ℝ)) ^ 2 / 2)⁻¹ :=
        inv_anti₀ (by positivity) hsq
      rw [inv_div] at h2
      exact h2
    have hbound : 2 * (K : ℝ) * (m : ℝ) * (2 / (cDeg * (m : ℝ)) ^ 2) ≤ 4 / 13 := by
      have hsimpl : 2 * (K : ℝ) * (m : ℝ) * (2 / (cDeg * (m : ℝ)) ^ 2) =
          4 * (K : ℝ) / (cDeg ^ 2 * (m : ℝ)) := by
        field_simp [hcDeg.ne', hm_pos.ne']
        ring
      rw [hsimpl, div_le_iff₀ (by positivity)]
      have hcm : 13 * (K : ℝ) ≤ (m : ℝ) * cDeg ^ 2 := (div_le_iff₀ (by positivity)).mp hm_deg
      linarith only [hcm]
    calc
      catProb w E3
          ≤ (K : ℝ) * (qualY.card : ℝ) * (2 * Real.exp (-cDeg * (m : ℝ))) :=
            hstep1.trans hsum_le
      _ ≤ (K : ℝ) * (m : ℝ) * (2 * Real.exp (-cDeg * (m : ℝ))) := by
            gcongr
      _ = 2 * (K : ℝ) * (m : ℝ) * Real.exp (-cDeg * (m : ℝ)) := by ring
      _ ≤ 2 * (K : ℝ) * (m : ℝ) * (2 / (cDeg * (m : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ ≤ 4 / 13 := hbound
  -- Total bad probability is `< 1`, so a good coloring `ω` exists.
  have hbad_lt : catProb w (fun ω => E1 ω ∨ (E2 ω ∨ E3 ω)) < 1 := by
    have h1 := catProb_or_le hw0 E1 (fun ω => E2 ω ∨ E3 ω)
    have h2 := catProb_or_le hw0 E2 E3
    linarith
  obtain ⟨ω, hω⟩ := exists_not_of_catProb_lt_one hw1 hbad_lt
  have hnotE1 : ¬ E1 ω := fun h => hω (Or.inl h)
  have hnotE2 : ¬ E2 ω := fun h => hω (Or.inr (Or.inl h))
  have hnotE3 : ¬ E3 ω := fun h => hω (Or.inr (Or.inr h))
  -- Define `J k` as the color-`k` subgraph of `G`.
  let J : Fin K → Finset (V × V) := fun k => G.filter (fun a => ω a = some k)
  -- Helper: for any qualifying `(A, B)`, `|pairDensity (J k) A B - γ k| ≤ η / 2`.
  have hpair_dens : ∀ k : Fin K, ∀ A B : Finset V,
      A ⊆ X → B ⊆ Y → η * (m : ℝ) ≤ (A.card : ℝ) → η * (m : ℝ) ≤ (B.card : ℝ) →
      |pairDensity (J k) A B - γ k| ≤ η / 2 := by
    intro k A B hAsub hBsub hAcard hBcard
    have hmem : (A, B) ∈ qualPairs := by
      simp only [qualPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
      exact ⟨⟨hAsub, hBsub⟩, hAcard, hBcard⟩
    have hgood : ¬ badPair k (A, B) ω := fun h =>
      hnotE1 ⟨k, Finset.mem_univ k, (A, B), hmem, h⟩
    simp only [badPair, not_lt] at hgood
    set S := G.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B)
    have hApos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hAcard
    have hBpos : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hBcard
    have hABpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := mul_pos hApos hBpos
    have hA_eps : ε * (X.card : ℝ) ≤ (A.card : ℝ) := by
      rw [hX]; exact le_trans (mul_le_mul_of_nonneg_right hε_le_η hm_pos.le) hAcard
    have hB_eps : ε * (Y.card : ℝ) ≤ (B.card : ℝ) := by
      rw [hY]; exact le_trans (mul_le_mul_of_nonneg_right hε_le_η hm_pos.le) hBcard
    have hdens_diff : |pairDensity G X Y - pairDensity G A B| ≤ ε :=
      hReg.1 A B hAsub hBsub hA_eps hB_eps
    have hdens_abs : |pairDensity G A B - d| ≤ 2 * ε := by
      have htri := abs_add_le (pairDensity G A B - pairDensity G X Y)
        (pairDensity G X Y - d)
      rw [abs_sub_comm (pairDensity G A B)] at htri
      have heq : (pairDensity G A B - pairDensity G X Y) +
          (pairDensity G X Y - d) = pairDensity G A B - d := by ring
      rw [heq] at htri
      linarith [hReg.2]
    have hdens_ub : pairDensity G A B ≤ 3 / 2 * d := by
      linarith [(abs_le.mp hdens_abs).2]
    have hScard_eq : (S.card : ℝ) =
        pairDensity G A B * ((A.card : ℝ) * (B.card : ℝ)) := by
      have hSc : S.card = pairArcCard G A B := rfl
      rw [hSc, pairDensity]
      field_simp [hABpos.ne']
    have hJcard_eq : (pairArcCard (J k) A B : ℝ) =
        ((S.filter (fun a => ω a = some k)).card : ℝ) := by
      exact_mod_cast pairArcCard_filter_eq G ω k A B
    have hw_eq : w (some k) = γ k / d := rfl
    have hγ_le_d : γ k ≤ d := by
      have h1 : γ k ≤ ∑ l : Fin K, γ l :=
        Finset.single_le_sum (fun l _ => (hγ_pos l).le) (Finset.mem_univ k)
      linarith
    have hμ_ub : w (some k) * (S.card : ℝ) ≤ 3 / 2 * ((A.card : ℝ) * (B.card : ℝ)) := by
      rw [hw_eq, hScard_eq]
      have h1 : (γ k / d) * pairDensity G A B ≤ 3 / 2 := by
        have h2 : (γ k / d) * pairDensity G A B ≤ (γ k / d) * (3 / 2 * d) :=
          mul_le_mul_of_nonneg_left hdens_ub (div_nonneg (hγ_pos k).le hd0.le)
        have h3 : (γ k / d) * (3 / 2 * d) = 3 / 2 * γ k := by
          field_simp [hd0.ne']
          ring
        linarith only [h2, h3, _hγ_le1 k]
      have h4 := mul_le_mul_of_nonneg_right h1 hABpos.le
      linarith only [h4]
    have hμ_diff : |w (some k) * (S.card : ℝ) - γ k * ((A.card : ℝ) * (B.card : ℝ))| ≤
        2 * ε * ((A.card : ℝ) * (B.card : ℝ)) := by
      rw [hw_eq, hScard_eq]
      have heq : γ k / d * (pairDensity G A B * ((A.card : ℝ) * (B.card : ℝ))) -
          γ k * ((A.card : ℝ) * (B.card : ℝ)) =
          (γ k / d) * (pairDensity G A B - d) * ((A.card : ℝ) * (B.card : ℝ)) := by
        field_simp [hd0.ne']
        ring
      rw [heq, abs_mul, abs_mul, abs_of_pos (div_pos (hγ_pos k) hd0), abs_of_pos hABpos]
      have hratio : γ k / d ≤ 1 := (div_le_one hd0).mpr hγ_le_d
      have h1 : γ k / d * |pairDensity G A B - d| ≤ 1 * (2 * ε) :=
        mul_le_mul hratio hdens_abs (abs_nonneg _) zero_le_one
      have h2 := mul_le_mul_of_nonneg_right h1 hABpos.le
      linarith only [h2]
    have hcount_diff : |(pairArcCard (J k) A B : ℝ) - γ k * ((A.card : ℝ) * (B.card : ℝ))| ≤
        (η / 2) * ((A.card : ℝ) * (B.card : ℝ)) := by
      rw [hJcard_eq]
      have htri := abs_add_le
        (((S.filter (fun a => ω a = some k)).card : ℝ) - w (some k) * (S.card : ℝ))
        (w (some k) * (S.card : ℝ) - γ k * ((A.card : ℝ) * (B.card : ℝ)))
      have heq : (((S.filter (fun a => ω a = some k)).card : ℝ) - w (some k) * (S.card : ℝ)) +
          (w (some k) * (S.card : ℝ) - γ k * ((A.card : ℝ) * (B.card : ℝ))) =
          ((S.filter (fun a => ω a = some k)).card : ℝ) -
            γ k * ((A.card : ℝ) * (B.card : ℝ)) := by ring
      rw [heq] at htri
      have hδμ : δ * (w (some k) * (S.card : ℝ)) ≤
          (3 / 8) * η * ((A.card : ℝ) * (B.card : ℝ)) := by
        have h1 : δ * (w (some k) * (S.card : ℝ)) ≤
            δ * (3 / 2 * ((A.card : ℝ) * (B.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hμ_ub hδ0
        simp only [δ] at h1 ⊢
        linarith only [h1]
      have hεη : 2 * ε * ((A.card : ℝ) * (B.card : ℝ)) ≤
          (η / 50) * ((A.card : ℝ) * (B.card : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hε_le_η_div]) hABpos.le
      have hη_pos_ab : 0 ≤ η * ((A.card : ℝ) * (B.card : ℝ)) := by positivity
      linarith only [htri, hgood, hδμ, hμ_diff, hεη, hη_pos_ab]
    rw [pairDensity]
    have hsub_eq : (pairArcCard (J k) A B : ℝ) / ((A.card : ℝ) * (B.card : ℝ)) - γ k =
        ((pairArcCard (J k) A B : ℝ) - γ k * ((A.card : ℝ) * (B.card : ℝ))) /
          ((A.card : ℝ) * (B.card : ℝ)) := by
      rw [sub_div, mul_div_cancel_right₀ _ hABpos.ne']
    rw [hsub_eq, abs_div, abs_of_pos hABpos, div_le_iff₀ hABpos]
    exact hcount_diff
  refine ⟨J, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact Finset.filter_subset _ _
  · intro k l hkl
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [J, Finset.mem_filter] at ha hb
    have : some k = some l := ha.2.symm.trans hb.2
    exact hkl (Option.some.inj this)
  · intro k
    have hXY : |pairDensity (J k) X Y - γ k| ≤ η / 2 :=
      hpair_dens k X Y Finset.Subset.rfl Finset.Subset.rfl
        (by rw [hX]; exact mul_le_of_le_one_left hm_pos.le hη_lt1.le)
        (by rw [hY]; exact mul_le_of_le_one_left hm_pos.le hη_lt1.le)
    refine ⟨?_, by linarith⟩
    intro A B hAsub hBsub hAcard hBcard
    have hAB := hpair_dens k A B hAsub hBsub (by rw [hX] at hAcard; exact hAcard)
      (by rw [hY] at hBcard; exact hBcard)
    have htri := abs_add_le (pairDensity (J k) X Y - γ k) (γ k - pairDensity (J k) A B)
    have heq : (pairDensity (J k) X Y - γ k) + (γ k - pairDensity (J k) A B) =
        pairDensity (J k) X Y - pairDensity (J k) A B := by ring
    rw [heq, abs_sub_comm (γ k)] at htri
    linarith
  · intro x hx hdeg k
    have hmem : x ∈ qualX := by
      simp only [qualX, Finset.mem_filter]
      exact ⟨hx, hdeg⟩
    have hgood : ¬ badOut k x ω := fun h =>
      hnotE2 ⟨k, Finset.mem_univ k, x, hmem, h⟩
    simp only [badOut, not_lt] at hgood
    set S := G.filter (fun a => a.1 ∈ ({x} : Finset V) ∧ a.2 ∈ Y)
    have hSc : S.card = pairArcCard G {x} Y := rfl
    have hJcard_eq : (pairArcCard (J k) {x} Y : ℝ) =
        ((S.filter (fun a => ω a = some k)).card : ℝ) := by
      exact_mod_cast pairArcCard_filter_eq G ω k {x} Y
    have hw_eq : w (some k) = γ k / d := rfl
    have hγ_le_d : γ k ≤ d := by
      have h1 : γ k ≤ ∑ l : Fin K, γ l :=
        Finset.single_le_sum (fun l _ => (hγ_pos l).le) (Finset.mem_univ k)
      linarith
    have hS_ub : (S.card : ℝ) ≤ 3 / 2 * d * (m : ℝ) := by
      rw [hSc]
      have hεd : ε * (m : ℝ) ≤ (d / 2) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [h2ε_le_d_half, hε0]) hm_pos.le
      linarith only [(abs_le.mp hdeg).2, hεd]
    have hμ_ub : w (some k) * (S.card : ℝ) ≤ 3 / 2 * (m : ℝ) := by
      rw [hw_eq]
      have h2 : (γ k / d) * (S.card : ℝ) ≤ (γ k / d) * (3 / 2 * d * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hS_ub (div_nonneg (hγ_pos k).le hd0.le)
      have h3 : (γ k / d) * (3 / 2 * d * (m : ℝ)) = 3 / 2 * γ k * (m : ℝ) := by
        field_simp [hd0.ne']
        ring
      have h4 : γ k * (m : ℝ) ≤ 1 * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (_hγ_le1 k) hm_pos.le
      linarith only [h2, h3, h4]
    have hμ_diff : |w (some k) * (S.card : ℝ) - γ k * (m : ℝ)| ≤ ε * (m : ℝ) := by
      rw [hw_eq, hSc]
      have heq : γ k / d * (pairArcCard G {x} Y : ℝ) - γ k * (m : ℝ) =
          (γ k / d) * ((pairArcCard G {x} Y : ℝ) - d * (m : ℝ)) := by
        field_simp [hd0.ne']
        ring
      rw [heq, abs_mul, abs_of_pos (div_pos (hγ_pos k) hd0)]
      have hratio : γ k / d ≤ 1 := (div_le_one hd0).mpr hγ_le_d
      have h1 : γ k / d * |(pairArcCard G {x} Y : ℝ) - d * (m : ℝ)| ≤ 1 * (ε * (m : ℝ)) :=
        mul_le_mul hratio hdeg (abs_nonneg _) zero_le_one
      linarith only [h1]
    rw [hJcard_eq]
    have htri := abs_add_le
      (((S.filter (fun a => ω a = some k)).card : ℝ) - w (some k) * (S.card : ℝ))
      (w (some k) * (S.card : ℝ) - γ k * (m : ℝ))
    have heq : (((S.filter (fun a => ω a = some k)).card : ℝ) - w (some k) * (S.card : ℝ)) +
        (w (some k) * (S.card : ℝ) - γ k * (m : ℝ)) =
        ((S.filter (fun a => ω a = some k)).card : ℝ) - γ k * (m : ℝ) := by ring
    rw [heq] at htri
    have hδμ : δ * (w (some k) * (S.card : ℝ)) ≤ (3 / 8) * η * (m : ℝ) := by
      have h1 : δ * (w (some k) * (S.card : ℝ)) ≤ δ * (3 / 2 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hμ_ub hδ0
      simp only [δ] at h1 ⊢
      linarith only [h1]
    have hεη : ε * (m : ℝ) ≤ (η / 100) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hε_le_η_div hm_pos.le
    have hηm : 0 ≤ η * (m : ℝ) := by positivity
    linarith only [htri, hgood, hδμ, hμ_diff, hεη, hηm]
  · intro y hy hdeg k
    have hmem : y ∈ qualY := by
      simp only [qualY, Finset.mem_filter]
      exact ⟨hy, hdeg⟩
    have hgood : ¬ badIn k y ω := fun h =>
      hnotE3 ⟨k, Finset.mem_univ k, y, hmem, h⟩
    simp only [badIn, not_lt] at hgood
    set S := G.filter (fun a => a.1 ∈ X ∧ a.2 ∈ ({y} : Finset V))
    have hSc : S.card = pairArcCard G X {y} := rfl
    have hJcard_eq : (pairArcCard (J k) X {y} : ℝ) =
        ((S.filter (fun a => ω a = some k)).card : ℝ) := by
      exact_mod_cast pairArcCard_filter_eq G ω k X {y}
    have hw_eq : w (some k) = γ k / d := rfl
    have hγ_le_d : γ k ≤ d := by
      have h1 : γ k ≤ ∑ l : Fin K, γ l :=
        Finset.single_le_sum (fun l _ => (hγ_pos l).le) (Finset.mem_univ k)
      linarith
    have hS_ub : (S.card : ℝ) ≤ 3 / 2 * d * (m : ℝ) := by
      rw [hSc]
      have hεd : ε * (m : ℝ) ≤ (d / 2) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [h2ε_le_d_half, hε0]) hm_pos.le
      linarith only [(abs_le.mp hdeg).2, hεd]
    have hμ_ub : w (some k) * (S.card : ℝ) ≤ 3 / 2 * (m : ℝ) := by
      rw [hw_eq]
      have h2 : (γ k / d) * (S.card : ℝ) ≤ (γ k / d) * (3 / 2 * d * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hS_ub (div_nonneg (hγ_pos k).le hd0.le)
      have h3 : (γ k / d) * (3 / 2 * d * (m : ℝ)) = 3 / 2 * γ k * (m : ℝ) := by
        field_simp [hd0.ne']
        ring
      have h4 : γ k * (m : ℝ) ≤ 1 * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (_hγ_le1 k) hm_pos.le
      linarith only [h2, h3, h4]
    have hμ_diff : |w (some k) * (S.card : ℝ) - γ k * (m : ℝ)| ≤ ε * (m : ℝ) := by
      rw [hw_eq, hSc]
      have heq : γ k / d * (pairArcCard G X {y} : ℝ) - γ k * (m : ℝ) =
          (γ k / d) * ((pairArcCard G X {y} : ℝ) - d * (m : ℝ)) := by
        field_simp [hd0.ne']
        ring
      rw [heq, abs_mul, abs_of_pos (div_pos (hγ_pos k) hd0)]
      have hratio : γ k / d ≤ 1 := (div_le_one hd0).mpr hγ_le_d
      have h1 : γ k / d * |(pairArcCard G X {y} : ℝ) - d * (m : ℝ)| ≤ 1 * (ε * (m : ℝ)) :=
        mul_le_mul hratio hdeg (abs_nonneg _) zero_le_one
      linarith only [h1]
    rw [hJcard_eq]
    have htri := abs_add_le
      (((S.filter (fun a => ω a = some k)).card : ℝ) - w (some k) * (S.card : ℝ))
      (w (some k) * (S.card : ℝ) - γ k * (m : ℝ))
    have heq : (((S.filter (fun a => ω a = some k)).card : ℝ) - w (some k) * (S.card : ℝ)) +
        (w (some k) * (S.card : ℝ) - γ k * (m : ℝ)) =
        ((S.filter (fun a => ω a = some k)).card : ℝ) - γ k * (m : ℝ) := by ring
    rw [heq] at htri
    have hδμ : δ * (w (some k) * (S.card : ℝ)) ≤ (3 / 8) * η * (m : ℝ) := by
      have h1 : δ * (w (some k) * (S.card : ℝ)) ≤ δ * (3 / 2 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hμ_ub hδ0
      simp only [δ] at h1 ⊢
      linarith only [h1]
    have hεη : ε * (m : ℝ) ≤ (η / 100) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hε_le_η_div hm_pos.le
    have hηm : 0 ≤ η * (m : ℝ) := by positivity
    linarith only [htri, hgood, hδμ, hμ_diff, hεη, hηm]

/-- **Lemma 3.7 of Osthus–Staden**: splitting an `(ε, d)`-(super)regular pair
into `K` edge-disjoint spanning `(ε^{1/12}, γ_k)`-(super)regular subgraphs. -/
theorem lemma37 : Lemma37Statement := by
  intro ε d hε0 hε1 hd0 hd1 K hK γ hγ_pos hγ_sum hγ_le1 hγ_lb
  obtain ⟨m0, hm0, hmain⟩ :=
    lemma37_unified ε d hε0 hε1 hd0 hd1 K hK γ hγ_pos hγ_sum hγ_le1 hγ_lb
  refine ⟨m0, hm0, ?_⟩
  intro m hm V _ _ X Y hX hY hdisj G hG
  constructor
  · intro hReg
    obtain ⟨J, hJsub, hJdisj, hJreg, hJout, _hJin⟩ :=
      hmain m hm X Y hX hY hdisj G hG hReg
    exact ⟨J, hJsub, hJdisj, hJreg, hJout⟩
  · intro hSuper
    obtain ⟨J, hJsub, hJdisj, hJreg, hJout, hJin⟩ :=
      hmain m hm X Y hX hY hdisj G hG hSuper.1
    refine ⟨J, hJsub, hJdisj, ?_⟩
    intro k
    refine ⟨hJreg k, ?_, ?_⟩
    · intro x hx
      rw [hY]
      exact hJout x hx (by simpa [hY] using hSuper.2.1 x hx) k
    · intro y hy
      rw [hX]
      exact hJin y hy (by simpa [hX] using hSuper.2.2 y hy) k

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.L37
