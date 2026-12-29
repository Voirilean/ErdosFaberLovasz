import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Main
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma83.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec8.Main
theorem sec8 (h7 : ErdosFaberLovasz.Specs.Ext11Framework.Sec7Bundle) :
    ErdosFaberLovasz.Specs.Ext11Framework.Sec8Bundle := by
  exact {
    lemma82 := ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.lemma82 h7
    lemma83 := ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma83.lemma83 h7
  }
end ErdosFaberLovasz.Impl.Ext11.Sec8.Main
