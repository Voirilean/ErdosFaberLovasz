import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39AbsorbAux
import ErdosFaberLovasz.Specs.Thm39AbsorbKOAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.SmallToKO.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.LargeFromKO.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.Bridge.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbKOAux

private lemma isRobustOutExpander_mono_tau {V : Type} [Fintype V] [DecidableEq V]
    {ν τ τ' : ℝ} {D : Finset (V × V)}
    (h : IsRobustOutExpander ν τ D) (hτ : τ ≤ τ') (hτ' : τ' < 1) :
    IsRobustOutExpander ν τ' D := by
  refine ⟨le_trans h.1 hτ, hτ', fun S hlo hhi => ?_⟩
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  exact h.2.2 S
    (le_trans (mul_le_mul_of_nonneg_right hτ hn) hlo)
    (le_trans hhi (mul_le_mul_of_nonneg_right (by linarith) hn))

theorem robust_absorber : RobustAbsorberStatement := by
  have hB : KOIngredientsBundle :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.Bridge.ko_ingredients_bundle
  have hSmall : SmallDegreeRobustAbsorberStatement := hB.1
  have hKO : DirectedKOStatement :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.SmallToKO.small_to_ko
      hB.1 hB.2.1 hB.2.2
  have hLarge : LargeDegreeRobustAbsorberStatement :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.LargeFromKO.large_from_ko
      hKO
  intro α hα0 hα1
  obtain ⟨τs, hτs0, hτs1, hSmall_τ⟩ := hSmall α hα0 hα1
  obtain ⟨τl, hτl0, hτl1, hLarge_τ⟩ := hLarge α hα0 hα1
  let τ : ℝ := min τs τl
  refine ⟨τ, lt_min hτs0 hτl0, lt_of_le_of_lt (min_le_left _ _) hτs1, ?_⟩
  intro ν hν0 hντ δ0 hδ00 hδ01
  have hνs : ν ≤ τs := le_trans hντ (min_le_left _ _)
  have hνl : ν ≤ τl := le_trans hντ (min_le_right _ _)
  obtain ⟨γ, hγ0, hγδ0, n0s, hn0s3, hSmall_n⟩ := hSmall_τ ν hν0 hνs δ0 hδ00 hδ01
  obtain ⟨n0l, hn0l3, hLarge_n⟩ := hLarge_τ ν hν0 hνl δ0 hδ00 hδ01 γ hγ0 hγδ0
  refine ⟨max n0s n0l, le_trans hn0s3 (le_max_left _ _), ?_⟩
  intro n hn V _ _ hcard D hloop hexp r hr hreg k hk1 hkδ0
  by_cases hkγ : (k : ℝ) ≤ γ * (n : ℝ)
  · have hexps : IsRobustOutExpander ν τs D :=
      isRobustOutExpander_mono_tau hexp (min_le_left _ _) hτs1
    obtain ⟨A, ra, V0, hAD, hAreg, hra, hV0, habs⟩ :=
      hSmall_n n (le_trans (le_max_left _ _) hn) hcard D hloop hexps r hr hreg
    exact ⟨A, ra, V0, hAD, hAreg, hra, hV0, habs k hk1 hkγ⟩
  · have hexpl : IsRobustOutExpander ν τl D :=
      isRobustOutExpander_mono_tau hexp (min_le_right _ _) hτl1
    exact hLarge_n n (le_trans (le_max_right _ _) hn) hcard D hloop hexpl r hr hreg
      k hk1 (le_of_not_le hkγ) hkδ0

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb
