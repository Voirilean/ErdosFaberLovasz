import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.LovaszGFFactor
import ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma104.Reduction

theorem verify_ext11_s10_l104_red
    (hLov : ErdosFaberLovasz.Specs.LovaszGFFactor.LovaszGFFactorStatement) :
    ErdosFaberLovasz.Specs.Ext11Framework.Lemma104Statement :=
  ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma104.Reduction.lemma104_of_lovasz hLov
