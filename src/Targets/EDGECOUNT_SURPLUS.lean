import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Impl.EdgeCountSurplus

theorem verify_edgecount_surplus :
    ∃ N : ℕ,
      ∀ {V : Type} [Fintype V] [DecidableEq V],
        N ≤ Fintype.card V →
        ∀ edges : Finset (Finset V),
          ErdosFaberLovasz.Specs.IsLinearHypergraph edges →
          Fintype.card V < edges.card →
          ErdosFaberLovasz.Specs.HasProperEdgeColoring edges (Fintype.card V) :=
  ErdosFaberLovasz.Impl.EdgeCountSurplus.surplus_edge_count
