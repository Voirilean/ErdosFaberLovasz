import ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux

/-!
# Auxiliary specification for Vu decomposition test families and omissions

Splits `TestsAndOmissionsTheorem` into:
1. `CooccurrenceSizeTheorem`: the row-estimate and overlap bound showing that
   the union of high-partner classes shared by two distinct vertices has size
   at most `s`.
2. `TestsAndOmissionsFromOverlapTheorem`: the combinatorial label-packing and
   omission construction assuming `CooccurrenceSizeProp`.
-/

namespace ErdosFaberLovasz.Specs.Kahn46VuTestsAux

open Finset
open ErdosFaberLovasz.Specs.Kahn46VuAux.Vu
open ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux

/-- Union of all partition parts `B` of piece `i` that form a high-density
regular eligible pair with `A`. -/
noncomputable def highUnion {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D r K : ℕ} {ω ρ δ : ℝ}
    (d : Classes G D r K ω ρ δ I) (i : I) (A : Finset V) : Finset V := by
  classical exact ((d.partition i).parts.filter fun B => d.high i A B).biUnion id

/-- Co-occurrence size property: if two distinct vertices `x ≠ x'` are both good
and lie in the same partition part on every piece `i ∈ F`, then the union of
their high-partner sets over `i ∈ F` has cardinality at most `s`. -/
def CooccurrenceSizeProp {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D r K : ℕ} {ω ρ δ : ℝ}
    (d : Classes G D r K ω ρ δ I) (s : ℝ) : Prop :=
  ∀ (x x' : V), x ≠ x' → ∀ F : Finset I,
    (∀ i ∈ F, x ∈ d.good i ∧ x' ∈ d.good i ∧ d.part i x = d.part i x') →
    ((F.biUnion fun i => highUnion d i (d.part i x)).card : ℝ) ≤ s

/-- Part 1: Row estimates and pairwise overlap imply `CooccurrenceSizeProp`. -/
def CooccurrenceSizeTheorem : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D r K : ℕ) (ω ρ δ : ℝ)
    (d : Classes G D r K ω ρ δ I) (s : ℝ),
    0 < D → 0 ≤ ω → (r:ℝ)^2*ω ≤ 1 → 0 ≤ ρ → 8*r*√ρ ≤ δ → 0 ≤ δ → δ ≤ 1/4 →
    (∀ v, G.degree v ≤ D) →
    (maxCodegree G : ℝ) + 8*δ*D ≤ s →
    CooccurrenceSizeProp d s

/-- Part 2: Given `CooccurrenceSizeProp d s`, construct the test family `U`
and omission selectors `S` for `d.hardGraph`. -/
def TestsAndOmissionsFromOverlapTheorem : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D r K : ℕ) (ω ρ δ : ℝ)
    (d : Classes G D r K ω ρ δ I) (s η : ℝ) (h : ℕ),
    0 < h → 0 < D → 1 ≤ s →
    (∀ v, G.degree v ≤ D) →
    CooccurrenceSizeProp d s →
    ((r*K)*((2^(∑ n ∈ range r, (2*r*h^2)^n))+(r+1)*(D/h)) : ℕ) ≤ η*(D:ℝ)/2 →
    ∃ U : V → Finset (Finset V),
      (∀ x, (U x).biUnion id = (by classical exact d.hardGraph.neighborFinset x)) ∧
      (∀ x, ∀ B ∈ U x, (B.card : ℝ) ≤ s) ∧
      (∀ x, ((U x).card : ℝ) ≤ 2*D/s + 1) ∧
      ∀ T : Finset V, T.card ≤ D → ∃ S : V → Finset V,
        (∀ x ∈ T, S x = ∅ ∨ S x ∈ U x) ∧
        (by classical exact ∀ z, ((T.filter (fun x => d.hardGraph.Adj x z ∧ z ∉ S x)).card : ℝ) ≤ η*D/2)

end ErdosFaberLovasz.Specs.Kahn46VuTestsAux
