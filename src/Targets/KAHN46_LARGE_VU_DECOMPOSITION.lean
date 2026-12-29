import ErdosFaberLovasz.Specs.Kahn46VuAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuDecomposition

theorem verify_kahn46_large_vu_decomposition :
    ErdosFaberLovasz.Specs.Kahn46VuAux.Vu.Revised.GraphDecompositionTheorem :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46VuDecomposition.graph_decomposition
