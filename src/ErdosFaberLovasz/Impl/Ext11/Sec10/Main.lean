import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Impl.Ext11.Sec10.Prop103.Main
import ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma104.Main
import ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma106.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec10.Main

theorem sec10 : ErdosFaberLovasz.Specs.Ext11Framework.Sec10Bundle where
  prop103 := ErdosFaberLovasz.Impl.Ext11.Sec10.Prop103.Main.prop103
  lemma104 := ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma104.Main.lemma104
  lemma106 := ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma106.Main.lemma106

end ErdosFaberLovasz.Impl.Ext11.Sec10.Main
