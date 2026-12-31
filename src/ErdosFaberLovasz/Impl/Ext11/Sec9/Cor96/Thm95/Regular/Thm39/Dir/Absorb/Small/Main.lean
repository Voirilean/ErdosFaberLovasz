import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39AbsorbAux
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallAbsorbAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.SetupTau.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Main

/-!
# Assembly of the small-degree robust absorber (Kühn–Osthus Lemma 11.2)

`SmallDegreeRobustAbsorberStatement` is obtained from the two flat sibling cards:
* `BlowupSetupSmallTauStatement` (Kühn–Osthus §§7–8 with `τ ≤ α / 8`, `τ ≤ 1 / 6`);
* `BlowupAbsorberSmallTauStatement` (Kühn–Osthus §§9–10, Lemma 11.2 / 12.1 with
  `τ ≤ α / 8`, `τ ≤ 1 / 6`, and the exceptional set enlarged to `V0' ⊇ V0`).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAbsorbAux

theorem small_robust_absorber_of
    (hsetup : BlowupSetupSmallTauStatement)
    (habsorb : BlowupAbsorberSmallTauStatement) :
    SmallDegreeRobustAbsorberStatement := by
  intro α hα0 hα1
  obtain ⟨τ, hτ0, hτα8, hτ16, hsetup_τ⟩ := hsetup α hα0 hα1
  have hτ_lt1 : τ < 1 := by linarith
  refine ⟨τ, hτ0, hτ_lt1, ?_⟩
  intro ν hν0 hντ δ0 hδ00 hδ01
  obtain ⟨d, hd0, hd1, hsetup_d⟩ := hsetup_τ ν hν0 hντ
  obtain ⟨L0, hL0, ε0, hε00, hε01, habsorb_L⟩ :=
    habsorb α hα0 hα1 τ hτ0 hτα8 hτ16 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  let ε : ℝ := min ε0 δ0
  have hε0 : 0 < ε := lt_min hε00 hδ00
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) hδ01
  have hε_le_ε0 : ε ≤ ε0 := min_le_left _ _
  have hε_le_δ0 : ε ≤ δ0 := min_le_right _ _
  obtain ⟨L1, hL01, n2, hn2_3, hsetup_n⟩ := hsetup_d ε hε0 hε1 L0 hL0
  obtain ⟨γ, hγ0, hγδ0, n1, hn1_3, habsorb_n⟩ := habsorb_L L1 hL01
  refine ⟨γ, hγ0, hγδ0, max n1 n2, le_trans hn1_3 (le_max_left _ _), ?_⟩
  intro n hn V _ _ hcard D hloop hexp r hr hreg
  have hn1 : n1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : n2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨V0, L, m, Vc, R, hL_lo, hL_hi, hsetup⟩ :=
    hsetup_n n hn2 hcard D hloop hexp r hr hreg
  obtain ⟨A, ra, V0', hAD, hAreg, hra_le, _hV0sub, hV0'_le, habs⟩ :=
    habsorb_n n hn1 hcard D hloop hexp r hr hreg ε hε0 hε_le_ε0
      V0 L m Vc R hL_lo hL_hi hsetup
  exact ⟨A, ra, V0', hAD, hAreg, hra_le, hV0'_le, habs⟩

theorem small_robust_absorber : SmallDegreeRobustAbsorberStatement :=
  small_robust_absorber_of
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.SetupTau.blowup_setup_small_tau
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.blowup_absorber_small_tau

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small
