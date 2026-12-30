import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
import ErdosFaberLovasz.Specs.Thm39DirKoFinalConstructStages
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Balanced.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Slice.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Main

open ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoFinalConstructStages

theorem construct_fix :
    ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux.ConstructFix := by
  intro hreg hflow hmer haux α hα0 hα1
  obtain ⟨τ, hτ0, hτ1, hB⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Balanced.Main.balanced_chain_fix
      hreg hflow hmer haux α hα0 hα1
  refine ⟨τ, hτ0, hτ1, ?_⟩
  intro ν hν0 hντ η hη0 hη1
  obtain ⟨P, hPgood, hB'⟩ := hB τ hτ0 (le_refl τ) ν hν0 hντ η hη0 hη1
  obtain ⟨m0, hS⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Slice.Main.slice_stage_fix
      hreg hflow hmer haux α τ ν η P hα0 hα1 hτ0 hτ1 hν0 hντ hη0 hη1 hPgood
  obtain ⟨n0, hn03, hN⟩ := hB' m0 m0
  refine ⟨n0, hn03, ?_⟩
  intro n hn
  intro V _hV _hVdec hcard D hloop hrob r hr hregD
  obtain ⟨b⟩ := @hN n hn V _hV _hVdec hcard D hloop hrob r hr hregD
  exact hS m0 (le_refl m0) D r hloop b

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Main
