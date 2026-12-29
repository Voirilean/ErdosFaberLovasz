import Mathlib
import ErdosFaberLovasz.Specs.Kahn46Aux

namespace ErdosFaberLovasz.Specs.Kahn46LargeAux

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Thm61Tools

/-- The line graph of a finite family of hyperedges: vertices are the edges
`e ∈ H`, and two distinct edges are adjacent when they intersect. -/
def hyperLineGraph {V : Type} [DecidableEq V] (H : Finset (Finset V)) :
    SimpleGraph {e // e ∈ H} where
  Adj e f := e ≠ f ∧ (e.1 ∩ f.1) ≠ ∅
  symm e f h := ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩
  loopless e h := h.1 rfl

instance instDecidableRelHyperLineGraph {V : Type} [DecidableEq V] (H : Finset (Finset V)) :
    DecidableRel (hyperLineGraph H).Adj := fun e f =>
  inferInstanceAs (Decidable (e ≠ f ∧ (e.1 ∩ f.1) ≠ ∅))

theorem hyperLineGraph_adj {V : Type} [DecidableEq V] {H : Finset (Finset V)}
    {e f : {e // e ∈ H}} :
    (hyperLineGraph H).Adj e f ↔ e ≠ f ∧ (e.1 ∩ f.1).Nonempty := by
  unfold hyperLineGraph
  simp only [SimpleGraph.Adj]
  exact ⟨fun h => ⟨h.1, Finset.nonempty_iff_ne_empty.mpr h.2⟩,
    fun h => ⟨h.1, Finset.nonempty_iff_ne_empty.mp h.2⟩⟩

/-- Vu's conjecture (Vu 2002), proven by Bradshaw--Methuku: a finite simple graph
of maximum degree at most `D` with all pairwise codegrees at most `ζ * D` has a
proper list colouring from lists of size at least `⌊(ζ + ε) * D⌋`. -/
def Kahn46VuGraph : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∀ ε : ℝ, 0 < ε →
    ∃ D0 : ℕ, 1 ≤ D0 ∧
      ∀ D : ℕ, D0 ≤ D →
        ∀ {W C : Type} [Fintype W] [DecidableEq W] [DecidableEq C],
        ∀ (G : SimpleGraph W) [DecidableRel G.Adj],
          (∀ v, G.degree v ≤ D) →
          (∀ x y : W, x ≠ y →
            (Fintype.card (G.commonNeighbors x y) : ℝ) ≤ ζ * (D : ℝ)) →
          ∀ L : W → Finset C,
            (∀ v, ⌊(ζ + ε) * (D : ℝ)⌋₊ ≤ (L v).card) →
            ∃ f : W → C,
              (∀ v, f v ∈ L v) ∧ ∀ x y : W, G.Adj x y → f x ≠ f y

/-- Degree and codegree bounds for the line graph of a linear hypergraph of rank
at most `r` and maximum vertex degree `d`. -/
def Kahn46LineGraphBounds : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ (H : Finset (Finset V)), IsLinearHypergraph H →
    ∀ r : ℕ, (∀ e ∈ H, e.card ≤ r) →
    ∀ d : ℕ, maxDegree H = d →
      (∀ e : {e // e ∈ H}, (hyperLineGraph H).degree e ≤ r * d) ∧
      (∀ x y : {e // e ∈ H}, x ≠ y →
        (Fintype.card ((hyperLineGraph H).commonNeighbors x y) : ℝ) ≤
          (d : ℝ) + (r : ℝ) ^ 2)

end ErdosFaberLovasz.Specs.Kahn46LargeAux
