import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11Cases
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeB.Main

theorem verify_ext11_s11_b
    (h7 : ErdosFaberLovasz.Specs.Ext11Framework.Sec7Bundle)
    (h8 : ErdosFaberLovasz.Specs.Ext11Framework.Sec8Bundle)
    (h9 : ErdosFaberLovasz.Specs.Ext11Framework.Sec9Bundle)
    (h10 : ErdosFaberLovasz.Specs.Ext11Framework.Sec10Bundle) :
    ErdosFaberLovasz.Specs.PaperFramework.Chain
      ErdosFaberLovasz.Specs.Sec11Cases.P11TypeB :=
  ErdosFaberLovasz.Impl.Ext11.Sec11.TypeB.Main.sec11_b h7 h8 h9 h10
