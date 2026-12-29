import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.LovaszGFFactor
import ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma104.LovaszGF.Main
import ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma104.Reduction

namespace ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma104.Main

theorem lemma104 : ErdosFaberLovasz.Specs.Ext11Framework.Lemma104Statement :=
  ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma104.Reduction.lemma104_of_lovasz
    ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma104.LovaszGF.Main.lovasz_gf_factor

end ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma104.Main
