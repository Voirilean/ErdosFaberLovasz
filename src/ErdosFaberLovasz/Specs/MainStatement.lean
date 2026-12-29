import Mathlib

namespace ErdosFaberLovasz.Specs

/-- A hypergraph on a finite vertex type is linear when distinct edges meet in at most one vertex. -/
def IsLinearHypergraph {V : Type} [DecidableEq V]
    (edges : Finset (Finset V)) : Prop :=
  ∀ ⦃e f : Finset V⦄, e ∈ edges → f ∈ edges → e ≠ f → (e ∩ f).card ≤ 1

/-- An edge-colouring by `k` colours assigns different colours to intersecting distinct edges. -/
def HasProperEdgeColoring {V : Type} [DecidableEq V]
    (edges : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ color : {e : Finset V // e ∈ edges} → Fin k,
    ∀ (e f : {e : Finset V // e ∈ edges}),
      e ≠ f → e.1 ∩ f.1 ≠ ∅ → color e ≠ color f

/-- Theorem 1.1 of Kang, Kelly, Kühn, Methuku, and Osthus: for all sufficiently
large finite vertex sets, every linear hypergraph has an edge-colouring with
at most as many colours as vertices. -/
def eflMainStatement : Prop :=
  ∃ N : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V],
      N ≤ Fintype.card V →
      ∀ edges : Finset (Finset V),
        IsLinearHypergraph edges →
        HasProperEdgeColoring edges (Fintype.card V)

end ErdosFaberLovasz.Specs
