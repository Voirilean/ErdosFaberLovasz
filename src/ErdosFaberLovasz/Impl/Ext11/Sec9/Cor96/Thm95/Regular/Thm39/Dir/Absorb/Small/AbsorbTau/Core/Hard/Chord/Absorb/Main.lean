import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Main

/-!
# Reduction of `EFL_HC_S9_ABSORB` to `EFL_HC_S9_ABSORB_NONCYC` and `EFL_HC_S9_ABSORB_CLOSE`

Composes `HardChordNonCyclicBuildStatement` and `HardChordCloseFromNonCyclicStatement`
to establish `HardChordFromBalExcStatement`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux

theorem hard_chord_of_bal_exc : HardChordFromBalExcStatement := by
  intro hBal hExc
  intro α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  obtain ⟨L0_1, hL0_1_7, ε0_1, hε0_1_pos, hε0_1_lt, hε0_1_le, hBuild_L1⟩ :=
    NonCyc.hard_chord_noncyc_build hExc α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  obtain ⟨L0_2, hL0_2_7, ε0_2, hε0_2_pos, hε0_2_lt, hε0_2_le, hClose_L1⟩ :=
    Close.hard_chord_close_from_noncyc hBal α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  refine ⟨max L0_1 L0_2, le_trans hL0_1_7 (le_max_left _ _),
    min ε0_1 ε0_2, lt_min hε0_1_pos hε0_2_pos,
    lt_of_le_of_lt (min_le_left _ _) hε0_1_lt,
    le_trans (min_le_left _ _) hε0_1_le, ?_⟩
  intro L1 hL1 η hη0 hη_le
  obtain ⟨ρE, hρE0, hρE_le, γ_max, hγ_max0, hγ_max_le, n0_2, hn0_2_3, hClose_inst⟩ :=
    hClose_L1 L1 (le_trans (le_max_right _ _) hL1) η hη0 hη_le
  obtain ⟨γ, hγ0, hγ_le_max, n0_1, hn0_1_3, hBuild_inst⟩ :=
    hBuild_L1 L1 (le_trans (le_max_left _ _) hL1) η hη0 hη_le ρE hρE0 hρE_le γ_max hγ_max0 hγ_max_le
  refine ⟨γ, hγ0, le_trans hγ_le_max hγ_max_le,
    max n0_1 n0_2, le_trans hn0_1_3 (le_max_left _ _), ?_⟩
  intro n hn V _ _ hV D hDloop hDrob r hrα hrreg ε hε0 hε_le V0 L m Vc R hL0 hLL1 hsetup hm4L hrδ0
  have hε_le_1 : ε ≤ ε0_1 := le_trans hε_le (min_le_left _ _)
  have hε_le_2 : ε ≤ ε0_2 := le_trans hε_le (min_le_right _ _)
  have hL0_1_le : L0_1 ≤ L := le_trans (le_max_left _ _) hL0
  have hL0_2_le : L0_2 ≤ L := le_trans (le_max_right _ _) hL0
  obtain ⟨rE, ℓ0, U, hrE_lo, hrE_hi, ⟨cert⟩⟩ :=
    hBuild_inst n (le_trans (le_max_left _ _) hn) hV D hDloop hDrob r hrα hrreg
      ε hε0 hε_le_1 V0 L m Vc R hL0_1_le hLL1 hsetup hm4L hrδ0
  exact hClose_inst n (le_trans (le_max_right _ _) hn) hV D hDloop hDrob r hrα hrreg
    ε hε0 hε_le_2 V0 L m Vc R hL0_2_le hLL1 hsetup hm4L hrδ0
    γ hγ0 hγ_le_max rE ℓ0 U hrE_lo hrE_hi cert

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb
