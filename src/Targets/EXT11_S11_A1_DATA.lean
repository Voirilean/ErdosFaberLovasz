import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11A1
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Steps13

theorem verify_ext11_s11_a1_data
    (h10 : ErdosFaberLovasz.Specs.Ext11Framework.Sec10Bundle) :
    ErdosFaberLovasz.Specs.PaperFramework.Chain
      ErdosFaberLovasz.Specs.Sec11A1.A1Data :=
  ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Steps13.chain_a1Data h10
