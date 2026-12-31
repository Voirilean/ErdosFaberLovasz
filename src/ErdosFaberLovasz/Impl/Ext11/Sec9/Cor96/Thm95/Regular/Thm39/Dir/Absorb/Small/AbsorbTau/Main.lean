import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallAbsorbAux
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Size.Main

/-!
# Assembly of `BlowupAbsorberSmallTauStatement` from its core absorber and
cluster-size counting sub-cards

The core absorber (`...AbsorbTau.Core.blowup_absorber_core`) is the strengthened
quantitative Sections 9–10 robust decomposition lemma (Kühn–Osthus Lemma 11.2 / 12.1)
with `ε ≤ δ0 / 4`, `4 L ≤ m`, `ra ≤ (δ0 / 2) n`, `γ ≤ δ0 / 2`, and absorption with
respect to `V0` itself. The counting lemma
(`...AbsorbTau.Size.blowup_cluster_size`) converts `|V0| ≤ n / 2`, `L ≤ L1` and
`8 L1^2 ≤ n` into the cluster-size hypothesis `4 L ≤ m`.

For the parent statement we choose the core's `L0`, `ε0` (≤ δ0 / 4) and, for each
`L1 ≥ L0`, its `γ` (≤ δ0 / 2) and `n0`, enlarged to `max n0 (8 L1^2)`. Since
`ε ≤ ε0 ≤ δ0 / 4 < 1 / 2`, the exceptional set satisfies `|V0| ≤ n / 2`, so the
counting lemma gives `4 L ≤ m`, and the core absorber applies. Finally we take
`V0' := V0`: then `V0 ⊆ V0'`, `|V0'| ≤ ε0 n ≤ (δ0 / 4) n ≤ δ0 n`, and the
absorption requirement with no arcs inside `V0' = V0` matches the core conclusion.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreAux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Size

theorem blowup_absorber_small_tau : BlowupAbsorberSmallTauStatement := by
  intro α hα0 hα1 τ hτ0 hτ8 hτ6 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  obtain ⟨L0c, hL0c7, ε0c, hε0c0, hε0c1, hε0cδ, hcoreL1⟩ :=
    blowup_absorber_core α hα0 hα1 τ hτ0 hτ8 hτ6 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  refine ⟨L0c, hL0c7, ε0c, hε0c0, hε0c1, ?_⟩
  intro L1 hL1
  obtain ⟨γc, hγc0, hγcδ, n0c, hn0c3, hcoreL1n⟩ := hcoreL1 L1 hL1
  have hγle : γc ≤ δ0 := by linarith
  refine ⟨γc, hγc0, hγle, max n0c (8 * L1 * L1), le_trans hn0c3 (le_max_left _ _), ?_⟩
  intro n hn V instV instDec hcardV D hloop hexp r hr hreg ε hε0 hεε V0 L m Vc R hL0 hL1D hsetup
  have hn0c : n0c ≤ n := le_trans (le_max_left _ _) hn
  have hn8 : 8 * L1 * L1 ≤ n := le_trans (le_max_right _ _) hn
  rcases hsetup with ⟨hm, hcardc, hdisj, hV0disj, hV0card, hcov, hRloop, hRexp, hRdeg,
    hRreg, hcyc, hout, hin⟩
  have hV0cardn : (V0.card : ℝ) ≤ ε * (n : ℝ) := by simpa [hcardV] using hV0card
  have hV0half : (V0.card : ℝ) ≤ (1 / 2) * (n : ℝ) := by
    have hεhalf : ε ≤ 1 / 2 := by linarith
    have hn0r : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact le_trans hV0cardn (mul_le_mul_of_nonneg_right hεhalf hn0r)
  have hsetup' : IsSuperregularBlowupSetup α ν τ ε d L m (by omega) D V0 Vc R :=
    ⟨hm, hcardc, hdisj, hV0disj, hV0card, hcov, hRloop, hRexp, hRdeg, hRreg, hcyc, hout, hin⟩
  have hm4 : 4 * L ≤ m := blowup_cluster_size hsetup' L1 hL1D n hcardV hV0half hn8
  have hcore_app := hcoreL1n n hn0c hcardV D hloop hexp r hr hreg ε hε0 hεε V0 L m Vc R hL0 hL1D
    hsetup' (by exact_mod_cast hm4)
  rcases hcore_app with ⟨A, ra, hAD, hAreg, hra, habs⟩
  have hn0r : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  refine ⟨A, ra, V0, hAD, hAreg, ?_, ?_, ?_, ?_⟩
  · have h1 : (ra : ℝ) ≤ (δ0 / 2) * (n : ℝ) := hra
    nlinarith [h1, hδ00, hn0r]
  · intro x hx
    exact hx
  · calc (V0.card : ℝ) ≤ ε * (n : ℝ) := hV0cardn
      _ ≤ ε0c * (n : ℝ) := mul_le_mul_of_nonneg_right hεε hn0r
      _ ≤ (δ0 / 4) * (n : ℝ) := mul_le_mul_of_nonneg_right hε0cδ hn0r
      _ ≤ δ0 * (n : ℝ) := by nlinarith [hδ00, hn0r]
  · intro k hk1 hkγ H hHD hdisjH hHreg hHno
    exact habs k hk1 hkγ H hHD hdisjH hHreg hHno

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau
