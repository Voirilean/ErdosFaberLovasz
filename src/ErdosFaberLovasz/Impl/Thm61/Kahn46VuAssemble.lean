import ErdosFaberLovasz.Specs.Kahn46VuAux
import ErdosFaberLovasz.Specs.Kahn46VuColoringAux

/-!
# Vu colouring: stopping time and finite-palette reduction

Assuming `ColoringRoundTheorem` (Lemma 5.1) and `FinishStateTheorem` (the LLL finishing blow),
we prove `ColoringFromDecompositionTheorem` (Proposition 3.2) by choosing the stopping round
`J` from the exponential clock, reducing the arbitrary colour type to the finite union of the
lists, initializing unit list weights, iterating `J` rounds, and applying the finishing blow.
-/

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46VuAssemble

open Finset
open ErdosFaberLovasz.Specs.Kahn46VuAux.Vu
open ErdosFaberLovasz.Specs.Kahn46VuAux.Vu.Revised
open ErdosFaberLovasz.Specs.Kahn46VuColoringAux

/-- The exponential clock drops below `a / 8` after `J = ⌈log (8 / a) / (b * p)⌉₊` rounds. -/
private lemma roundTau_div_le_one_eighth {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    let J : ℕ := Nat.ceil (Real.log (8 / a) / (b * p))
    roundTau b p J / a ≤ 1 / 8 := by
  intro J
  have hbp : 0 < b * p := mul_pos hb hp
  have hJ : Real.log (8 / a) / (b * p) ≤ (J : ℝ) := Nat.le_ceil _
  have hmul : Real.log (8 / a) ≤ b * p * (J : ℝ) := by
    have := (div_le_iff₀ hbp).mp hJ
    linarith
  have hlog : -Real.log (8 / a) = Real.log (a / 8) := by
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity)]
    ring
  have hexp : roundTau b p J ≤ a / 8 := by
    unfold roundTau
    calc Real.exp (-b * p * (J : ℝ))
        ≤ Real.exp (-Real.log (8 / a)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log (a / 8)) := by rw [hlog]
      _ = a / 8 := Real.exp_log (by positivity)
  rw [div_le_iff₀ ha]
  linarith

/-- The unit-weight initial state satisfies `RoundBounds` at round `0`. -/
private lemma initial_state_roundBounds
    {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset Q) (D k R : ℕ) (a b C η ν p : ℝ)
    (ha : 0 < a)
    (d : SignedDecomposition G D k R b C η)
    (hdeg : ∀ x, G.degree x ≤ D)
    (hk_lo : a * (D : ℝ) ≤ (k : ℝ))
    (hL : ∀ x, (L x).card = k) :
    RoundBounds (initial_state G L k hL) d.tests a b (roundTau b p 0) (cap a C ν p 0) := by
  have htau0 : roundTau b p 0 = 1 := by simp [roundTau]
  have hcap0 : cap a C ν p 0 = 1 := rfl
  rw [htau0, hcap0]
  have hw_le : ∀ x c, (initial_state G L k hL).weight x c ≤ 1 := by
    intro x c
    change (if c ∈ L x then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  refine ⟨hw_le, ?_⟩
  intro x c _
  constructor
  · intro U hU
    calc ∑ y ∈ U, (initial_state G L k hL).weight y c
        ≤ ∑ _y ∈ U, (1 : ℝ) := Finset.sum_le_sum (fun y _ => hw_le y c)
      _ = (U.card : ℝ) := by simp
      _ ≤ (1 - b) * (k : ℝ) := d.test_size x U hU
      _ = (1 - b) * (k : ℝ) * 1 := by ring
  · have hdegR : ((G.neighborFinset x).card : ℝ) ≤ (D : ℝ) := by
      have h1 : (G.neighborFinset x).card = G.degree x := G.card_neighborFinset_eq_degree x
      rw [h1]
      exact_mod_cast hdeg x
    have hD_le : (D : ℝ) ≤ (1 / a) * (k : ℝ) := by
      rw [one_div_mul_eq_div, le_div_iff₀ ha]
      linarith
    calc ∑ y ∈ G.neighborFinset x, (initial_state G L k hL).weight y c
        ≤ ∑ _y ∈ G.neighborFinset x, (1 : ℝ) := Finset.sum_le_sum (fun y _ => hw_le y c)
      _ = ((G.neighborFinset x).card : ℝ) := by simp
      _ ≤ (D : ℝ) := hdegR
      _ ≤ (1 / a) * (k : ℝ) := hD_le
      _ = (1 / a) * (k : ℝ) * 1 := by ring

/-- Main assembly theorem: `ColoringRoundTheorem` and `FinishStateTheorem` imply
`ColoringFromDecompositionTheorem`. -/
theorem coloring_of_round
    (step : ColoringRoundTheorem)
    (finish : FinishStateTheorem) :
    ColoringFromDecompositionTheorem := by
  intro a b R C ha hb hC
  let ν : ℝ := b / 32
  let p : ℝ := a * ν
  have hν_pos : 0 < ν := by dsimp [ν]; linarith [hb.1]
  have hp_pos : 0 < p := mul_pos ha.1 hν_pos
  let J : ℕ := Nat.ceil (Real.log (8 / a) / (b * p))
  have htauJ : roundTau b p J / a ≤ 1 / 8 :=
    roundTau_div_le_one_eighth ha.1 hb.1 hp_pos
  rcases step a b R C ha hb hC J with ⟨η, hη_pos, D₁, hstep⟩
  refine ⟨η, hη_pos, max D₁ 1, ?_⟩
  intro D hD V P _ _ G _ hdeg k hk_lo hk_hi ⟨d⟩ L hL
  classical
  have hD₁ : D₁ ≤ D := le_trans (le_max_left _ _) hD
  have hD_ge1 : 1 ≤ D := le_trans (le_max_right _ _) hD
  have hk_pos : 0 < k := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := by
      have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge1
      linarith
    have hk_r : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (mul_pos ha.1 hD_pos) hk_lo
    exact_mod_cast hk_r
  -- Restrict to the finite palette formed by the union of all lists.
  let palette : Finset P := Finset.univ.biUnion L
  let Q : Type := {c : P // c ∈ palette}
  let L' : V → Finset Q := fun x => Finset.univ.filter (fun q : Q => q.1 ∈ L x)
  have hL'_card : ∀ x : V, (L' x).card = k := by
    intro x
    have himg : (L' x).image Subtype.val = L x := by
      ext c
      simp only [Finset.mem_image, L', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · intro hc
        have hc_pal : c ∈ palette := Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hc⟩
        exact ⟨⟨c, hc_pal⟩, hc, rfl⟩
    rw [← hL x, ← himg]
    exact (Finset.card_image_of_injective (L' x) Subtype.val_injective).symm
  -- Iterate `J` rounds from the unit-weight initial state.
  have hiter : ∀ j ≤ J,
      ∃ s : ColoringState G L' k,
        RoundBounds s d.tests a b (roundTau b p j) (cap a C ν p j) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨initial_state G L' k hL'_card,
        initial_state_roundBounds G L' D k R a b C η ν p ha.1 d hdeg hk_lo hL'_card⟩
    | succ j ih =>
      intro hj
      rcases ih (Nat.le_of_succ_le hj) with ⟨s, hs⟩
      rcases hstep D hD₁ V Q G L' k d hdeg hk_lo hk_hi hL'_card j hj s hs with ⟨s', _, hs'⟩
      exact ⟨s', hs'⟩
  rcases hiter J (le_refl J) with ⟨sJ, hsJ⟩
  -- Apply the LLL finishing blow on the finite palette and project back to `P`.
  rcases finish G L' k hk_pos sJ d.tests a b (roundTau b p J) (cap a C ν p J) hsJ htauJ with
    ⟨f', hf'_mem, _, hf'_adj⟩
  refine ⟨fun v => (f' v).1, ?_, ?_⟩
  · intro v
    have hv := hf'_mem v
    simp only [L', Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hv
  · intro x y hxy
    exact Subtype.val_injective.ne (hf'_adj hxy)

end ErdosFaberLovasz.Impl.Thm61.Kahn46VuAssemble
