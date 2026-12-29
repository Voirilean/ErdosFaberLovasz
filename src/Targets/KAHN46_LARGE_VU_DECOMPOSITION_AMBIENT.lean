import ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuAmbient

theorem verify_kahn46_large_vu_decomposition_ambient
    (hreg : ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux.RegularRefinementTheorem) :
    ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux.AmbientRegularPartitionsTheorem :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46VuAmbient.ambient_regular_partitions hreg
