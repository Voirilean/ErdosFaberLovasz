import ErdosFaberLovasz.Specs.Kahn46VuColoringAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuFinish

theorem verify_kahn46_large_vu_coloring_finish :
    ErdosFaberLovasz.Specs.Kahn46VuColoringAux.FinishStateTheorem :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46VuFinish.finish_state
