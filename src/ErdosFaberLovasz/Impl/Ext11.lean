import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Impl.Ext11.Sec7.Main
import ErdosFaberLovasz.Impl.Ext11.Sec8.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Main
import ErdosFaberLovasz.Impl.Ext11.Sec10.Main
import ErdosFaberLovasz.Impl.Ext11.Sec11.Main

namespace ErdosFaberLovasz.Impl.Ext11

theorem thm11 :
    ErdosFaberLovasz.Specs.PaperFramework.Chain
      ErdosFaberLovasz.Specs.PaperFramework.P11 :=
  Sec11.Main.sec11 Sec7.Main.sec7 (Sec8.Main.sec8 Sec7.Main.sec7)
    Sec9.Main.sec9 Sec10.Main.sec10

end ErdosFaberLovasz.Impl.Ext11
