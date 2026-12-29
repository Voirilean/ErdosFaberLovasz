import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11Cases
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Main

theorem verify_ext11_s11_a2
    (h7 : ErdosFaberLovasz.Specs.Ext11Framework.Sec7Bundle)
    (h8 : ErdosFaberLovasz.Specs.Ext11Framework.Sec8Bundle)
    (h9 : ErdosFaberLovasz.Specs.Ext11Framework.Sec9Bundle)
    (h10 : ErdosFaberLovasz.Specs.Ext11Framework.Sec10Bundle) :
    ErdosFaberLovasz.Specs.PaperFramework.Chain
      ErdosFaberLovasz.Specs.Sec11Cases.P11TypeA2 :=
  ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Main.sec11_a2 h7 h8 h9 h10
