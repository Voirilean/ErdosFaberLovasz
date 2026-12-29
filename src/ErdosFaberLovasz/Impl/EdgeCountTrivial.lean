import ErdosFaberLovasz.Specs.MainStatement

namespace ErdosFaberLovasz.Impl.EdgeCountTrivial

/-- If a finite family of subsets of a finite vertex type `V` has at most `|V|` edges,
assigning a distinct colour to every edge yields a proper edge-colouring with `|V|` colours. -/
theorem small_edge_count {V : Type} [Fintype V] [DecidableEq V]
    (edges : Finset (Finset V)) (hcard : edges.card ≤ Fintype.card V) :
    ErdosFaberLovasz.Specs.HasProperEdgeColoring edges (Fintype.card V) := by
  let e : {x : Finset V // x ∈ edges} ≃ Fin edges.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe edges)
  refine ⟨fun x => Fin.castLE hcard (e x), ?_⟩
  intro x y hxy _ hcol
  exact hxy (e.injective (Fin.castLE_injective hcard hcol))

end ErdosFaberLovasz.Impl.EdgeCountTrivial
