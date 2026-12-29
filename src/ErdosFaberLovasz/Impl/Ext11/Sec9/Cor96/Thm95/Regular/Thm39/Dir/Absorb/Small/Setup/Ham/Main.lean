import ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupAux
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupHamAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Ham.Lower.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Ham.Small.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Ham

open ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupHamAux

/-- Reduction of `ReducedHamCycleStatement` to the τ-lowering lemma
(`LowerTauStatement`) and the small-τ Hamiltonicity theorem
(`SmallTauHamStatement`). Given `α, τ, ν` with `2 * τ ≤ α`, let `τ₀` be the
threshold supplied by `SmallTauHamStatement`, choose `τ₁ := min (τ / 2) τ₀`,
and obtain `ν₁ ≤ τ₁` from `LowerTauStatement`. Then `R` is a robust
`(ν₁, τ₁)`-outexpander and `SmallTauHamStatement` applies. -/
theorem reduced_ham_cycle : ReducedHamCycleStatement := by
  intro α τ ν hα0 hα1 hτ0 hτ1 hν0 hντ hτα
  obtain ⟨τ₀, hτ₀0, _hτ₀1, hsmall⟩ := Small.small_tau_ham α hα0 hα1
  let τ₁ : ℝ := min (τ / 2) τ₀
  have hτ₁0 : 0 < τ₁ := lt_min (by linarith) hτ₀0
  have hτ₁τ : τ₁ ≤ τ := le_trans (min_le_left _ _) (by linarith)
  have hτ₁τ₀ : τ₁ ≤ τ₀ := min_le_right _ _
  obtain ⟨ν₁, hν₁0, _hν₁ν, hν₁τ₁, hLower⟩ :=
    Lower.lower_tau α τ ν hα0 hα1 hτ0 hτ1 hν0 hντ hτα τ₁ hτ₁0 hτ₁τ
  obtain ⟨L_ham, hL7, hL⟩ := hsmall τ₁ hτ₁0 hτ₁τ₀ ν₁ hν₁0 hν₁τ₁
  refine ⟨L_ham, hL7, ?_⟩
  intro L hLle R hloop hrob hdeg
  exact hL L hLle R hloop (hLower L R hloop hrob hdeg) hdeg

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Ham
