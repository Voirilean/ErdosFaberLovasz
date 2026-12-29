import ErdosFaberLovasz.Specs.Cor65Aux
import ErdosFaberLovasz.Impl.Thm61.Cor65Common

theorem verify_cor65_nbr :
    ErdosFaberLovasz.Specs.Cor65Aux.LineGraphCommonNbrBound :=
  ErdosFaberLovasz.Impl.Thm61.Cor65Common.lineGraph_common_nbr_bound
