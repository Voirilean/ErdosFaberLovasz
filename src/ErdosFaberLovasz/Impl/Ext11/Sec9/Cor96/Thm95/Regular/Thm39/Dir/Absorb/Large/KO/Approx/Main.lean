import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirKoV2
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.SliceMerge.Main

/-!
# Theorem 1.3 of Kühn--Osthus (Osthus--Staden approximate Hamilton decomposition)

Direct assembly of `ApproxKOStatement` from the two paper-faithful Section 5
subcards under `GoodS5ParamsV2`:
1. `bal_cert_existence_v2` (Sections 5.1--5.8): constructs `BalCert V D r η P m_min`.
2. `slice_merge_v2` (Sections 5.9--5.11): turns `BalCert` into `(1 - η) r`
   edge-disjoint directed Hamilton cycles.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx

open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirKoV2
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Main
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.SliceMerge.Main

theorem approx_ko : ApproxKOStatement := by
  intro α hα0 hα1
  obtain ⟨τ, hτ0, hτ1, hbal⟩ := bal_cert_existence_v2 α hα0 hα1
  refine ⟨τ, hτ0, hτ1, ?_⟩
  intro ν hν0 hντ η hη0 hη1
  obtain ⟨P, hP, hbalP⟩ := hbal ν hν0 hντ η hη0 hη1
  obtain ⟨m0, hsm⟩ := slice_merge_v2 α τ ν η P hP
  obtain ⟨n0, hn0, hD⟩ := hbalP m0
  refine ⟨n0, hn0, ?_⟩
  intro n hn V _ _ hcard D hloop hexp r hr hreg
  obtain ⟨bal⟩ := hD n hn hcard D hloop hexp r hr hreg
  exact hsm m0 (le_refl m0) D r hloop bal

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx
