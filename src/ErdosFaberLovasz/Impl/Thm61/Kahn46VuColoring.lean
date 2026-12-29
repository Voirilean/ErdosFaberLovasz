import ErdosFaberLovasz.Specs.Kahn46VuAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuRound
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuFinish
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuAssemble

/-!
# Proposition 3.2: colouring from a signed graph decomposition
-/

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46VuColoring

open ErdosFaberLovasz.Specs.Kahn46VuAux.Vu.Revised

/-- Bradshaw--Methuku, Proposition 3.2, obtained by assembling the uniform
iterative-round lemma, the final-state completion, and the finite-palette
reduction. -/
theorem coloring_from_decomposition : ColoringFromDecompositionTheorem :=
  Kahn46VuAssemble.coloring_of_round
    Kahn46VuRound.coloring_round
    Kahn46VuFinish.finish_state

end ErdosFaberLovasz.Impl.Thm61.Kahn46VuColoring
