import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39AbsorbAux

/-!
# Auxiliary reduction contracts for `EXT11_S9_C96_T95_REG_T39_DIR_ABSORB_LARGE_KO_ABSORB`

Breaks the apparent cycle between `RobustAbsorberStatement` (all `1 ≤ k ≤ δ0 n`) and
`DirectedKOStatement` by factoring through `SmallDegreeRobustAbsorberStatement` (`k ≤ γ n`):

1. `SmallToKOStatement`: Section 11 of Kühn–Osthus needs only `SmallDegreeRobustAbsorberStatement`,
   `ApproxKOStatement`, and `CoverEdgesStatement` to deduce `DirectedKOStatement`.
2. `LargeFromKOStatement`: `DirectedKOStatement` together with the already-completed
   `RegExpanderSubdigraphStatement` yields `LargeDegreeRobustAbsorberStatement`.
3. `KOIngredientsBundle`: conjunction of the three existing non-ancestor theorems
   (`SmallDegreeRobustAbsorberStatement`, `ApproxKOStatement`, `CoverEdgesStatement`).
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbKOAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux

/-- Section 11 assembly of Kühn–Osthus using only the small-degree robust absorber. -/
def SmallToKOStatement : Prop :=
  SmallDegreeRobustAbsorberStatement →
  ApproxKOStatement →
  CoverEdgesStatement →
  DirectedKOStatement

/-- Linear-degree regime of Lemma 11.2 deduced from `DirectedKOStatement`. -/
def LargeFromKOStatement : Prop :=
  DirectedKOStatement →
  LargeDegreeRobustAbsorberStatement

/-- Bundle of the three existing non-ancestor theorems needed for the acyclic reduction. -/
def KOIngredientsBundle : Prop :=
  SmallDegreeRobustAbsorberStatement ∧ ApproxKOStatement ∧ CoverEdgesStatement

end ErdosFaberLovasz.Specs.Thm39AbsorbKOAux
