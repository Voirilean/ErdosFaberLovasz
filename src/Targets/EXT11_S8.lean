import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Impl.Ext11.Sec8.Main

theorem verify_ext11_s8
    (h7 : ErdosFaberLovasz.Specs.Ext11Framework.Sec7Bundle) :
    ErdosFaberLovasz.Specs.Ext11Framework.Sec8Bundle :=
  ErdosFaberLovasz.Impl.Ext11.Sec8.Main.sec8 h7
