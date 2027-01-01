import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39AbsorbAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux

private lemma robustOutExpander_mono_tau {V : Type} [Fintype V] [DecidableEq V]
    {ν τ τ' : ℝ} {D : Finset (V × V)}
    (hD : IsRobustOutExpander ν τ D) (hτ : τ ≤ τ') (hτ'1 : τ' < 1) :
    IsRobustOutExpander ν τ' D := by
  refine ⟨le_trans hD.1 hτ, hτ'1, fun S hlo hhi => ?_⟩
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hlo' : τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hτ hn) hlo
  have hhi' : (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) :=
    le_trans hhi (mul_le_mul_of_nonneg_right (by linarith) hn)
  exact hD.2.2 S hlo' hhi'

theorem robust_absorber : RobustAbsorberStatement := by
  intro α hα0 hα1
  obtain ⟨τ1, hτ1_0, hτ1_1, hsmall⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.small_robust_absorber
      α hα0 hα1
  obtain ⟨τ2, hτ2_0, hτ2_1, hlarge⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.large_robust_absorber
      α hα0 hα1
  refine ⟨min τ1 τ2, lt_min hτ1_0 hτ2_0, lt_of_le_of_lt (min_le_left _ _) hτ1_1, ?_⟩
  intro ν hν0 hντ δ0 hδ0 hδ1
  have hν1 : ν ≤ τ1 := le_trans hντ (min_le_left _ _)
  have hν2 : ν ≤ τ2 := le_trans hντ (min_le_right _ _)
  obtain ⟨γ, hγ0, hγδ, n01, hn01_3, hsmall_n⟩ := hsmall ν hν0 hν1 δ0 hδ0 hδ1
  obtain ⟨n02, hn02_3, hlarge_n⟩ := hlarge ν hν0 hν2 δ0 hδ0 hδ1 γ hγ0 hγδ
  refine ⟨max n01 n02, le_trans hn01_3 (le_max_left _ _), ?_⟩
  intro n hn V _ _ hcard D hloop hD r hr hreg k hk1 hkδ
  rcases le_total (k : ℝ) (γ * (n : ℝ)) with hkle | hkge
  · have hD1 : IsRobustOutExpander ν τ1 D :=
      robustOutExpander_mono_tau hD (min_le_left _ _) hτ1_1
    obtain ⟨A, ra, V0, hAD, hAreg, hra, hV0, habs⟩ :=
      hsmall_n n (le_trans (le_max_left _ _) hn) hcard D hloop hD1 r hr hreg
    exact ⟨A, ra, V0, hAD, hAreg, hra, hV0, habs k hk1 hkle⟩
  · have hD2 : IsRobustOutExpander ν τ2 D :=
      robustOutExpander_mono_tau hD (min_le_right _ _) hτ2_1
    exact hlarge_n n (le_trans (le_max_right _ _) hn) hcard D hloop hD2 r hr hreg k hk1 hkge hkδ

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb
