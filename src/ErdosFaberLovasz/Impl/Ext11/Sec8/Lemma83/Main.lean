import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma83Kahn
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma83Core

namespace ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma83

open ErdosFaberLovasz.Specs.Ext11Framework

theorem lemma83 (h7 : Sec7Bundle) : Lemma83Statement :=
  ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma83Core.lemma83_core
    ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma83Kahn.kahn46 h7

end ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma83
