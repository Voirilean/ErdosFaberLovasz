import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Red.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Main

theorem cor96 : ErdosFaberLovasz.Specs.Ext11Framework.Corollary96Statement :=
  ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Red.Main.cor96_of_thm95
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Main.thm95

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Main
