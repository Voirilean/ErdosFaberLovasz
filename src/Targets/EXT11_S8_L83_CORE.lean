import ErdosFaberLovasz.Specs.Thm61Tools
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma83Core

theorem verify_ext11_s8_l83_core
    (hkahn : ErdosFaberLovasz.Specs.Thm61Tools.KahnThm46)
    (h7 : ErdosFaberLovasz.Specs.Ext11Framework.Sec7Bundle) :
    ErdosFaberLovasz.Specs.Ext11Framework.Lemma83Statement :=
  ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma83Core.lemma83_core hkahn h7
