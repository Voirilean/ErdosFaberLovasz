import ErdosFaberLovasz.Specs.Cor96Aux
import ErdosFaberLovasz.Specs.Thm95Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Reduction.Main

theorem verify_ext11_s9_c96_t95_red
    (hReg : ErdosFaberLovasz.Specs.Thm95Aux.RegularOptimalColoringStatement)
    (hLink : ErdosFaberLovasz.Specs.Thm95Aux.SpanningLinearForestStatement)
    (hHakimi : ErdosFaberLovasz.Specs.Thm95Aux.HakimiStatement) :
    ErdosFaberLovasz.Specs.Cor96Aux.Theorem95Statement :=
  ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Reduction.Main.thm95_of_components hReg hLink hHakimi
