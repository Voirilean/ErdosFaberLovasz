import Mathlib
import ErdosFaberLovasz.Specs.Thm61Tools
import ErdosFaberLovasz.Specs.PaperFramework

/-!
# Auxiliary statements for Corollary 6.5

The line graph `L(H)` of a linear hypergraph `H`, together with the two explicit
bounds on `L(H)` used in the proof of Corollary 6.5:
* the maximum degree bound `Δ(L(H)) ≤ (1+α)r(n-r)/(r-1)`;
* the common-neighbour bound `|N_L(e) ∩ N_L(f)| ≤ n/(r-1) + (1+α)^2 r^2`.
-/

namespace ErdosFaberLovasz.Specs.Cor65Aux

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Thm61Tools

section LineGraph

variable {V : Type} [DecidableEq V]

/-- The line graph of a hypergraph `H`: its vertices are the edges of `H`, and two
distinct edges are adjacent when they intersect. -/
def hyperLineGraph (H : Finset (Finset V)) : SimpleGraph {e // e ∈ H} where
  Adj e f := e ≠ f ∧ (e.1 ∩ f.1) ≠ ∅
  symm := by
    intro e f h
    exact ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩
  loopless := by
    intro e h
    exact h.1 rfl

/-- The degree of an edge `e` in the line graph of `H`. -/
noncomputable def lineGraphDegree [Fintype V] (H : Finset (Finset V))
    (e : {e // e ∈ H}) : ℕ := by
  classical
  exact (hyperLineGraph H).degree e

end LineGraph

/-- The paper's degree bound for the line graph of a nearly uniform linear
hypergraph: if every edge has size in `[r, (1+α)r]`, then every vertex of
`L(H)` has degree at most `(1+α)r(n-r)/(r-1)`. -/
def LineGraphDegreeBound : Prop :=
  ∀ (α : ℝ) (n r : ℕ), 0 < α → 2 ≤ r → r ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = n →
    ∀ H : Finset (Finset V), IsLinearHypergraph H →
    (∀ e ∈ H, (r : ℝ) ≤ (e.card : ℝ) ∧ (e.card : ℝ) ≤ (1 + α) * (r : ℝ)) →
    ∀ e : {e // e ∈ H},
      (lineGraphDegree H e : ℝ) ≤
        (1 + α) * (r : ℝ) * ((n : ℝ) - (r : ℝ)) / ((r : ℝ) - 1)

/-- The paper's common-neighbour bound: if `e` and `f` are distinct intersecting
edges of a nearly uniform linear hypergraph, then `e` and `f` have at most
`n/(r-1) + (1+α)^2 r^2` common neighbours in `L(H)`. -/
def LineGraphCommonNbrBound : Prop :=
  ∀ (α : ℝ) (n r : ℕ), 0 < α → 2 ≤ r → r ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = n →
    ∀ H : Finset (Finset V), IsLinearHypergraph H →
    (∀ e ∈ H, (r : ℝ) ≤ (e.card : ℝ) ∧ (e.card : ℝ) ≤ (1 + α) * (r : ℝ)) →
    ∀ e f : {e // e ∈ H}, e ≠ f → (e.1 ∩ f.1) ≠ ∅ →
      (((edgeNB H e.1) ∩ (edgeNB H f.1)).card : ℝ) ≤
        (n : ℝ) / ((r : ℝ) - 1) + (1 + α) ^ 2 * (r : ℝ) ^ 2

end ErdosFaberLovasz.Specs.Cor65Aux
