import ErdosFaberLovasz.Specs.Kahn46VuAux
import ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuReg
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuAmbient
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuPieces
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuTests
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuSigned
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuDecompAssemble

/-!
# Assembly of Proposition 3.1 from the flat decomposition subcards

The locked target `GraphDecompositionTheorem` is obtained by applying the
`ASSEMBLE` child to the five remaining children.  The ambient regular
partition theorem is the `AMBIENT` child applied to the `REG` child.
-/

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46VuDecomposition

open ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux

theorem graph_decomposition :
    ErdosFaberLovasz.Specs.Kahn46VuAux.Vu.Revised.GraphDecompositionTheorem :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46VuDecompAssemble.graph_decomposition
    (ErdosFaberLovasz.Impl.Thm61.Kahn46VuAmbient.ambient_regular_partitions
      ErdosFaberLovasz.Impl.Thm61.Kahn46VuReg.regular_refinement)
    ErdosFaberLovasz.Impl.Thm61.Kahn46VuPieces.extracting_dense_pieces
    ErdosFaberLovasz.Impl.Thm61.Kahn46VuTests.tests_and_omissions
    ErdosFaberLovasz.Impl.Thm61.Kahn46VuSigned.signed_of_tests

end ErdosFaberLovasz.Impl.Thm61.Kahn46VuDecomposition
