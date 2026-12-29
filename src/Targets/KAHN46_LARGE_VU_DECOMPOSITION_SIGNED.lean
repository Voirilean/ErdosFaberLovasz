import ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuSigned

theorem verify_kahn46_large_vu_decomposition_signed :
    ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux.SignedCutTheorem :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46VuSigned.signed_of_tests
