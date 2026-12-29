import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11A1
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Steps49

theorem verify_ext11_s11_a1_steps49
    (h7 : ErdosFaberLovasz.Specs.Ext11Framework.Sec7Bundle)
    (h8 : ErdosFaberLovasz.Specs.Ext11Framework.Sec8Bundle)
    (h10 : ErdosFaberLovasz.Specs.Ext11Framework.Sec10Bundle) :
    ErdosFaberLovasz.Specs.PaperFramework.Chain
      (fun p n => ErdosFaberLovasz.Specs.Sec11A1.A1Data p n ->
        ErdosFaberLovasz.Specs.Sec11A1.A1Final p n) :=
  ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Steps49.chain_steps49 h7 h8 h10
