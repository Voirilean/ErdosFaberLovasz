import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreAux
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreSplitAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Trivial.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreSplitAux

theorem blowup_absorber_core :
    ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreAux.BlowupAbsorberCoreStatement := by
  intro α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ0 hδ1 d hd0 hd1
  obtain ⟨L0h, hL0h7, ε0h, hε0h0, hε0h1, hε0hδ, hrestH⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.blowup_absorber_core_hard
      α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ0 hδ1 d hd0 hd1
  obtain ⟨L0t, hL0t7, ε0t, hε0t0, hε0t1, hε0tδ, hrestT⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Trivial.blowup_absorber_core_trivial
      α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ0 hδ1 d hd0 hd1
  refine ⟨max L0h L0t, ?_, min ε0h ε0t, ?_, ?_, ?_, ?_⟩
  · exact le_trans hL0h7 (le_max_left _ _)
  · exact lt_min hε0h0 hε0t0
  · exact lt_of_le_of_lt (min_le_left _ _) hε0h1
  · exact le_trans (min_le_left _ _) hε0hδ
  intro L1 hL1
  have hL1h : L0h ≤ L1 := le_trans (le_max_left _ _) hL1
  have hL1t : L0t ≤ L1 := le_trans (le_max_right _ _) hL1
  obtain ⟨γh, hγh0, hγhδ, n0h, hn0h3, hrestH2⟩ := hrestH L1 hL1h
  obtain ⟨γt, hγt0, hγtδ, n0t, hn0t3, hrestT2⟩ := hrestT L1 hL1t
  refine ⟨min γh γt, lt_min hγh0 hγt0, ?_, max n0h n0t, ?_, ?_⟩
  · exact le_trans (min_le_left _ _) hγhδ
  · exact le_trans hn0h3 (le_max_left _ _)
  intro n hn
  intro V _ _ hV D hDloop hDexp r hr hDreg ε hε0 hεle V0 L m Vc R hL0 hLle hsetup h4Lm
  have hnh : n0h ≤ n := le_trans (le_max_left _ _) hn
  have hnt : n0t ≤ n := le_trans (le_max_right _ _) hn
  have hLh : L0h ≤ L := le_trans (le_max_left _ _) hL0
  have hLt : L0t ≤ L := le_trans (le_max_right _ _) hL0
  have hεh : ε ≤ ε0h := le_trans hεle (min_le_left _ _)
  have hεt : ε ≤ ε0t := le_trans hεle (min_le_right _ _)
  by_cases hreg : (r : ℝ) ≤ (δ0 / 2) * (n : ℝ)
  · obtain ⟨A, ra, hAD, hAreg, hAle, hAbs⟩ :=
      hrestT2 n hnt (V := V) hV D hDloop hDexp r hr hDreg ε hε0 hεt V0 L m Vc R
        hLt hLle hsetup h4Lm hreg
    refine ⟨A, ra, hAD, hAreg, hAle, ?_⟩
    intro k hk1 hkγ H hHD hdisj hHreg hHnoV0
    have hkγ' : (k : ℝ) ≤ γt * (n : ℝ) := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact le_trans hkγ (mul_le_mul_of_nonneg_right (min_le_right γh γt) hn0)
    exact hAbs k hk1 hkγ' H hHD hdisj hHreg hHnoV0
  · have hhard : (δ0 / 2) * (n : ℝ) < (r : ℝ) := lt_of_not_ge hreg
    obtain ⟨A, ra, hAD, hAreg, hAle, hAbs⟩ :=
      hrestH2 n hnh (V := V) hV D hDloop hDexp r hr hDreg ε hε0 hεh V0 L m Vc R
        hLh hLle hsetup h4Lm hhard
    refine ⟨A, ra, hAD, hAreg, hAle, ?_⟩
    intro k hk1 hkγ H hHD hdisj hHreg hHnoV0
    have hkγ' : (k : ℝ) ≤ γh * (n : ℝ) := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact le_trans hkγ (mul_le_mul_of_nonneg_right (min_le_left γh γt) hn0)
    exact hAbs k hk1 hkγ' H hHD hdisj hHreg hHnoV0

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core
