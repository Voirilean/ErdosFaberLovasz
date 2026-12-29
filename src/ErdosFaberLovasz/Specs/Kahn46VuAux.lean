import Mathlib

/-!
# Interfaces for the proof of Vu's list-colouring conjecture

This file records the elementary data and the two propositions from Section 3
of Bradshaw--Methuku, *A proof of Vu's conjecture*.  It follows the public Lean
formalization `methuku-git-hub/vu-list-coloring`, commit
`8a54f935dfd47a17174ca3002a8373bd3ff49cc5`.
-/

namespace ErdosFaberLovasz.Specs.Kahn46VuAux

open Finset

namespace Vu

/-- Maximum pair codegree, with the value zero when there are no distinct
vertices. -/
noncomputable def maxCodegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ := by
  classical
  exact Finset.univ.sup (fun x : V =>
    (Finset.univ.erase x).sup fun y => Fintype.card (G.commonNeighbors x y))

/-- The additive bound with an integer upper bound `t` on all pair codegrees. -/
def UniformBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∀ (V C : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ D) →
    ∀ t : ℕ, (∀ x y : V, x ≠ y → Fintype.card (G.commonNeighbors x y) ≤ t) →
    ∀ L : V → Finset C, (∀ v, ⌊(t : ℝ) + ε * D⌋₊ ≤ (L v).card) →
    ∃ f : V → C, (∀ v, f v ∈ L v) ∧ ∀ ⦃x y⦄, G.Adj x y → f x ≠ f y

/-- The fixed-ratio formulation of Vu's conjecture. -/
def FixedRatioBound : Prop :=
    ∀ ζ : ℝ, 0 < ζ → ∀ ε : ℝ, 0 < ε →
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∀ (V C : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ D) →
    (∀ x y : V, x ≠ y → (Fintype.card (G.commonNeighbors x y) : ℝ) ≤ ζ * D) →
    ∀ L : V → Finset C, (∀ v, ⌊(ζ + ε) * D⌋₊ ≤ (L v).card) →
    ∃ f : V → C, (∀ v, f v ∈ L v) ∧ ∀ ⦃x y⦄, G.Adj x y → f x ≠ f y

/-- A proper partial list-colouring with nonnegative list weights. -/
structure ColoringState {V C : Type*} [Fintype V] [Fintype C]
    (G : SimpleGraph V) (L : V → Finset C) (k : ℕ) where
  color : V → Option C
  weight : V → C → ℝ
  listed : ∀ x c, color x = some c → c ∈ L x
  proper : ∀ x y c, G.Adj x y → color x = some c → color y ≠ some c
  nonneg : ∀ x c, 0 ≤ weight x c
  outside : ∀ x c, c ∉ L x → weight x c = 0
  painted : ∀ x c, color x ≠ none → weight x c = 0
  blocked : ∀ x y c, G.Adj x y → color y = some c → weight x c = 0
  total : ∀ x, color x = none → ∑ c, weight x c = k

/-- Weight cap and hard/full neighbourhood tests. -/
def RoundBounds {V C : Type*} [Fintype V] [Fintype C]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C} {k : ℕ}
    (s : ColoringState G L k) (tests : V → Finset (Finset V)) (a b τ cap : ℝ) : Prop :=
  (∀ x c, s.weight x c ≤ cap) ∧ ∀ x c, 0 < s.weight x c →
    (∀ U ∈ tests x, ∑ y ∈ U, s.weight y c ≤ (1-b)*k*τ) ∧
    ∑ y ∈ G.neighborFinset x, s.weight y c ≤ (1/a)*k*τ

/-- `Option.none` denotes the full-neighbourhood test. -/
def testSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) : Option (Finset V) → Finset V
  | none => G.neighborFinset x
  | some U => U

/-- Coefficients of the full-neighbourhood and hard tests. -/
noncomputable def testCoeff (V : Type*) (a b : ℝ) : Option (Finset V) → ℝ
  | none => 1/a
  | some _ => 1-b

/-- Unit list weights give the empty initial colouring. -/
noncomputable def initial_state {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (G : SimpleGraph V) (L : V → Finset C) (k : ℕ)
    (hL : ∀ x, (L x).card = k) : ColoringState G L k where
  color _ := none
  weight x c := if c ∈ L x then 1 else 0
  listed := by simp
  proper := by simp
  nonneg := by intro x c; by_cases h : c ∈ L x <;> simp [h]
  outside := by intro x c h; simp [h]
  painted := by simp
  blocked := by simp
  total := by intro x _; simp [←sum_filter,hL]

/-- The signed decomposition used in the revised proof. -/
structure SignedDecomposition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (D k R : ℕ) (b M η : ℝ) where
  tests : V → Finset (Finset V)
  test_count : ∀ x, (tests x).card ≤ R
  test_subset : ∀ x, ∀ U ∈ tests x, U ⊆ G.neighborFinset x
  test_size : ∀ x, ∀ U ∈ tests x, (U.card : ℝ) ≤ (1-b)*k
  beta : V → V → ℝ
  symm : ∀ x y, beta x y = beta y x
  edges : ∀ x y, G.Adj x y → beta x y = -1
  bounds : ∀ x y, -1 ≤ beta x y ∧ beta x y ≤ M
  row_sum : ∀ x, ∑ y, |beta x y| ≤ M*D
  support : ∀ x, (by classical exact
    (univ.filter (fun y => beta x y ≠ 0)).card) ≤ D^2
  omitted : ∀ T : Finset V, T.card ≤ D → ∃ S : V → Finset V,
    (∀ u ∈ T, S u = ∅ ∨ S u ∈ tests u) ∧ ∀ U ⊆ T, ∀ Y : Finset V, Y.card ≤ D →
      |∑ u ∈ U, ∑ z ∈ Y, (if z ∈ S u then 0 else beta u z)| ≤ η*D^2

/-- The discrete probability law on a finite sample space. -/
structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace FiniteLaw

/-- Expectation under a finite law. -/
noncomputable def mean {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, p.mass x * f x

/-- Probability of an event under a finite law. -/
noncomputable def chance {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (event : Ω → Prop) : ℝ := by
  classical
  exact p.mean (fun x => if event x then 1 else 0)

end FiniteLaw

namespace BernoulliData

noncomputable def mass (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
noncomputable def factor (p f : ℝ) (b : Bool) : ℝ := if b then 1+f else 1+p*f
noncomputable def multiplier {V : Type*} [Fintype V] (p : V → ℝ) (f : V → ℝ) (ω : V → Bool) : ℝ :=
  ∏ x, factor (p x) (f x) (ω x)

end BernoulliData

/-- Exponential clocks and caps for the iterative colouring rounds. -/
noncomputable def roundTau (b p : ℝ) (j : ℕ) : ℝ := Real.exp (-b*p*j)
noncomputable def cutoff (a M ν p K : ℝ) :=
  max K (8*K^2*Real.exp ((p*K/a)*M^2)/(ν*p))
noncomputable def cap (a M ν p : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => 2*cutoff a M ν p (cap a M ν p j)

/-- The monotone transformation from marking probabilities to activation odds. -/
noncomputable def activation (p : ℝ) : ℝ := p/(1-p)

/-- Probability used to mark a weighted colour at a vertex. -/
noncomputable def markProb {V C : Type*} [Fintype V] [Fintype C]
    {G : SimpleGraph V} {L : V → Finset C} {k : ℕ}
    (s : ColoringState G L k) (p : ℝ) (c : C) (x : V) := p*s.weight x c/k

namespace Revised

/-- Proposition 3.1: the graph decomposition. -/
def GraphDecompositionTheorem : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
  ∃ (a b : ℝ) (R : ℕ) (C : ℝ), (0 < a ∧ a < 1) ∧ (0 < b ∧ b < 1) ∧ 2 ≤ C ∧
  ∀ η : ℝ, 0 < η → ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ D) →
    let k := ⌊(maxCodegree G : ℝ) + ε * D⌋₊
    a * D ≤ k ∧ k ≤ 2 * D ∧ Nonempty (SignedDecomposition G D k R b C η)

/-- Proposition 3.2: colouring from a graph decomposition. -/
def ColoringFromDecompositionTheorem : Prop :=
  ∀ (a b : ℝ) (R : ℕ) (C : ℝ), (0 < a ∧ a < 1) → (0 < b ∧ b < 1) → 2 ≤ C →
  ∃ η : ℝ, 0 < η ∧ ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ (V P : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ D) →
    ∀ k : ℕ, a * D ≤ k → k ≤ 2 * D → Nonempty (SignedDecomposition G D k R b C η) →
    ∀ L : V → Finset P, (∀ v, (L v).card = k) →
    ∃ f : V → P, (∀ v, f v ∈ L v) ∧ ∀ ⦃x y⦄, G.Adj x y → f x ≠ f y

/-- Lemma 5.1: all rounds preceding a specified finite stopping time. -/
def ColoringRoundTheorem : Prop :=
  ∀ (a b : ℝ) (R : ℕ) (C : ℝ), (0 < a ∧ a < 1) → (0 < b ∧ b < 1) → 2 ≤ C →
    let ν := b/32
    let p := a*ν
    ∀ J : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ (V P : Type)
      [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
      (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset P) (k : ℕ)
      (d : SignedDecomposition G D k R b C η), (∀ x, G.degree x ≤ D) → a*D ≤ k → k ≤ 2*D →
      (∀ x, (L x).card = k) → ∀ j < J, ∀ s : ColoringState G L k,
      RoundBounds s d.tests a b (roundTau b p j) (cap a C ν p j) →
      ∃ s' : ColoringState G L k, (∀ x c, s.color x = some c → s'.color x = some c) ∧
        RoundBounds s' d.tests a b (roundTau b p (j+1)) (cap a C ν p (j+1))

end Revised
end Vu
end ErdosFaberLovasz.Specs.Kahn46VuAux
