import ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuTests

theorem verify_kahn46_large_vu_decomposition_tests :
    ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux.TestsAndOmissionsTheorem :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46VuTests.tests_and_omissions
