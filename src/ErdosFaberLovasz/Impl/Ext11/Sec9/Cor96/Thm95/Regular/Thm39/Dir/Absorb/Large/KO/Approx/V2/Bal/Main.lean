import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoV2
import ErdosFaberLovasz.Specs.Thm39DirKoV3Bal
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Param.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Attach.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Balance.Main

/-!
# Sections 5.1--5.8 reduction for `BalCertExistenceV2Statement`

Assembles `BalCertExistenceV2Statement` from the three flat V3 children
(`bal_param_v3`, `prep_v3`, `balance_v3`) together with the already-verified
mainline Sections 5.6--5.7 red-edge attachment theorem `attach_red_v2`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Main

open ErdosFaberLovasz.Specs.Thm39DirKoV2
open ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV3Bal
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Param.Main
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.Main
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Attach.Main
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Balance.Main

theorem bal_cert_existence_v2 : BalCertExistenceV2Statement := by
  intro α hα0 hα1
  obtain ⟨τ, hτ0, hτ1, hparam⟩ := bal_param_v3 α hα0 hα1
  refine ⟨τ, hτ0, hτ1, ?_⟩
  intro ν hν0 hντ η hη0 hη1
  obtain ⟨P, hP3⟩ := hparam ν hν0 hντ η hη0 hη1
  have hP2bal : GoodS5ParamsV2Bal α τ ν η P := hP3.1
  refine ⟨P, hP2bal.1, ?_⟩
  intro m_min
  obtain ⟨n0, hn0, hprep⟩ := prep_v3 α τ ν η P hP3 m_min
  refine ⟨n0, hn0, ?_⟩
  intro n hn V _ _ hcard D hloop hexp r hr hreg
  obtain ⟨prepCert⟩ := hprep n hn hcard D hloop hexp r hr hreg
  obtain ⟨redCert⟩ := attach_red_v2 α τ ν η P hP2bal m_min D r hloop prepCert
  exact balance_v3 α τ ν η P hP3 m_min D r hloop redCert

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Main
