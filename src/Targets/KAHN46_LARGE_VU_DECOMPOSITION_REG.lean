import ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuReg

theorem verify_kahn46_large_vu_decomposition_reg :
    ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux.RegularRefinementTheorem :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46VuReg.regular_refinement
