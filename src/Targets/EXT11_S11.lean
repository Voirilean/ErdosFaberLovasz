import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Impl.Ext11.Sec11.Main

theorem verify_ext11_s11
    (h7 : ErdosFaberLovasz.Specs.Ext11Framework.Sec7Bundle)
    (h8 : ErdosFaberLovasz.Specs.Ext11Framework.Sec8Bundle)
    (h9 : ErdosFaberLovasz.Specs.Ext11Framework.Sec9Bundle)
    (h10 : ErdosFaberLovasz.Specs.Ext11Framework.Sec10Bundle) :
    ErdosFaberLovasz.Specs.PaperFramework.Chain
      ErdosFaberLovasz.Specs.PaperFramework.P11 :=
  ErdosFaberLovasz.Impl.Ext11.Sec11.Main.sec11 h7 h8 h9 h10
