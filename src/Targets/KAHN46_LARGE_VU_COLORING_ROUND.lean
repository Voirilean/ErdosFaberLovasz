import ErdosFaberLovasz.Specs.Kahn46VuAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuRound

theorem verify_kahn46_large_vu_coloring_round :
    ErdosFaberLovasz.Specs.Kahn46VuAux.Vu.Revised.ColoringRoundTheorem :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46VuRound.coloring_round
