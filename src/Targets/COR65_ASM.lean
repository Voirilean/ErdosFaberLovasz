import ErdosFaberLovasz.Specs.Thm61Tools
import ErdosFaberLovasz.Specs.Cor65Aux
import ErdosFaberLovasz.Impl.Thm61.Cor65Assembly

theorem verify_cor65_asm
    (hdeg : ErdosFaberLovasz.Specs.Cor65Aux.LineGraphDegreeBound)
    (hcom : ErdosFaberLovasz.Specs.Cor65Aux.LineGraphCommonNbrBound) :
    ErdosFaberLovasz.Specs.Thm61Tools.MolloyReedThm64 →
      ErdosFaberLovasz.Specs.Thm61Tools.Cor65Statement :=
  ErdosFaberLovasz.Impl.Thm61.Cor65Assembly.cor65_assembly hdeg hcom
