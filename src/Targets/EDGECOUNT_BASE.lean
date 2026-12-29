import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Impl.EdgeCountTrivial

theorem verify_edgecount_base :
    ∀ {V : Type} [Fintype V] [DecidableEq V],
      ∀ edges : Finset (Finset V),
        edges.card ≤ Fintype.card V →
        ErdosFaberLovasz.Specs.HasProperEdgeColoring edges (Fintype.card V) :=
  fun {V} [Fintype V] [DecidableEq V] edges hcard =>
    ErdosFaberLovasz.Impl.EdgeCountTrivial.small_edge_count edges hcard
