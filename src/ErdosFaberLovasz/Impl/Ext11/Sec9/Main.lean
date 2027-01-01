import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Impl.Ext11.Sec9.Vizing.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Lemma92.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Main

theorem sec9 : ErdosFaberLovasz.Specs.Ext11Framework.Sec9Bundle where
  vizing := Vizing.Main.vizing
  lemma92 := Lemma92.Main.lemma92
  cor96 := Cor96.Main.cor96

end ErdosFaberLovasz.Impl.Ext11.Sec9.Main
