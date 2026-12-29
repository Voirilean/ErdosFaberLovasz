import ErdosFaberLovasz.Specs.Kahn46VuAux
import ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuDecompAssemble

theorem verify_kahn46_large_vu_decomposition_assemble
    (hamb : ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux.AmbientRegularPartitionsTheorem)
    (hpieces : ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux.DensePiecesTheorem)
    (htests : ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux.TestsAndOmissionsTheorem)
    (hsigned : ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux.SignedCutTheorem) :
    ErdosFaberLovasz.Specs.Kahn46VuAux.Vu.Revised.GraphDecompositionTheorem :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46VuDecompAssemble.graph_decomposition hamb hpieces htests hsigned
