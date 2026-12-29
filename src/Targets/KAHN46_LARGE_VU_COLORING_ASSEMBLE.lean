import ErdosFaberLovasz.Specs.Kahn46VuAux
import ErdosFaberLovasz.Specs.Kahn46VuColoringAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuAssemble

theorem verify_kahn46_large_vu_coloring_assemble
    (step : ErdosFaberLovasz.Specs.Kahn46VuAux.Vu.Revised.ColoringRoundTheorem)
    (finish : ErdosFaberLovasz.Specs.Kahn46VuColoringAux.FinishStateTheorem) :
    ErdosFaberLovasz.Specs.Kahn46VuAux.Vu.Revised.ColoringFromDecompositionTheorem :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46VuAssemble.coloring_of_round step finish
