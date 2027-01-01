import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Impl.EdgeCountTrivial
import ErdosFaberLovasz.Impl.EdgeCountSurplus

namespace ErdosFaberLovasz.Impl.MainTheorem

theorem erdos_faber_lovasz : ErdosFaberLovasz.Specs.eflMainStatement := by
  obtain ⟨N, hSurplus⟩ := ErdosFaberLovasz.Impl.EdgeCountSurplus.surplus_edge_count
  refine ⟨N, ?_⟩
  intro V instV instDec hN edges hLinear
  by_cases hSmall : edges.card ≤ Fintype.card V
  · exact ErdosFaberLovasz.Impl.EdgeCountTrivial.small_edge_count edges hSmall
  · exact hSurplus hN edges hLinear (Nat.lt_of_not_ge hSmall)

end ErdosFaberLovasz.Impl.MainTheorem
