import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreSplitAux

/-!
# Trivial regime `r ≤ (δ0 / 2) n` of the core robust absorber

Kühn–Osthus (`arXiv:1202.6219`), Lemma 11.2 / 12.1, trivial regime of the
strengthened core statement `BlowupAbsorberCoreTrivialStatement`.

In the regime `r ≤ (δ0 / 2) n`, take the absorber to be the whole digraph
`A := D` with degree `ra := r`.  Then `A ⊆ D` and `IsDigraphRegular A ra` are
immediate, and `(ra : ℝ) ≤ (δ0 / 2) n` is exactly the regime hypothesis.
Moreover any `k`-regular `H ⊆ D` disjoint from `A = D` satisfies `H = ∅`;
since `1 ≤ k` and `|V| = n ≥ 3 > 0`, `H = ∅` cannot be `k`-regular.  Hence the
absorption condition is vacuous.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Trivial

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreSplitAux

/-- **Trivial regime `r ≤ (δ0 / 2) n`** of the core robust absorber
`BlowupAbsorberCoreStatement`: choose `A := D`, `ra := r`. -/
theorem blowup_absorber_core_trivial :
    ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreSplitAux.BlowupAbsorberCoreTrivialStatement := by
  intro α hα hα1 τ hτ hτα hτ1_6 ν hν hντ δ0 hδ0 hδ01 d hd hd1
  refine ⟨7, le_rfl, δ0 / 4, by positivity, by linarith, le_rfl, ?_⟩
  intro L1 hL1
  refine ⟨δ0 / 2, by positivity, le_rfl, 3, le_rfl, ?_⟩
  intro n hn V _ _ hcard D hloop hexp r hr hrreg ε hε hεε0 V0 L m Vc R hL0 hLL1 hsetup h4L hrle
  refine ⟨D, r, ?_, hrreg, hrle, ?_⟩
  · intro a ha
    exact ha
  intro k hk hkγ H hHD hdisj hHreg hV0
  exfalso
  have hHempty : H = ∅ := by
    refine Finset.subset_empty.mp ?_
    intro a ha
    exact absurd (hHD ha) ((Finset.disjoint_left.mp hdisj) ha)
  have hcardpos : 0 < Fintype.card V := by omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hcardpos
  have hout : dOut H v = k := (hHreg v).1
  rw [hHempty] at hout
  simp [dOut] at hout
  omega

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Trivial
