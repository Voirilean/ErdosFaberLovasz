import ErdosFaberLovasz.Specs.Kahn46VuAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuColoring

theorem verify_kahn46_large_vu_coloring :
    ErdosFaberLovasz.Specs.Kahn46VuAux.Vu.Revised.ColoringFromDecompositionTheorem :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46VuColoring.coloring_from_decomposition
