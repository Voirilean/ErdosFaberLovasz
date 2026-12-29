import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11Cases
import ErdosFaberLovasz.Specs.Sec11A1
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Step10

theorem verify_ext11_s11_a1_step10
    (h9 : ErdosFaberLovasz.Specs.Ext11Framework.Sec9Bundle) :
    ErdosFaberLovasz.Specs.PaperFramework.Chain
      (fun p n => ErdosFaberLovasz.Specs.Sec11A1.A1Final p n ->
        ErdosFaberLovasz.Specs.Sec11Cases.P11TypeA1 p n) :=
  ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Step10.chain_step10 h9
