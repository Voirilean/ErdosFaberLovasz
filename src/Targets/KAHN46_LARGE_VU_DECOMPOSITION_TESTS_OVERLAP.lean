import ErdosFaberLovasz.Specs.Kahn46VuTestsAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuTestsOverlap

theorem verify_kahn46_large_vu_decomposition_tests_overlap :
    ErdosFaberLovasz.Specs.Kahn46VuTestsAux.CooccurrenceSizeTheorem :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46VuTestsOverlap.cooccurrence_size
