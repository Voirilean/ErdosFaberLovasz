import ErdosFaberLovasz.Specs.Thm39DirCoverAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux

namespace ErdosFaberLovasz.Specs.Thm39DirCoverThm62Aux

open ErdosFaberLovasz.Specs.Thm39Orientation

/-- Lowering the expansion parameter τ ≤ 3α/4 to 100τ' ≤ α under δ⁰(D) ≥ αn. -/
def LowerTauStatement : Prop :=
  ∀ α ν τ : ℝ, 0 < α → α < 1 → 0 < ν → ν ≤ τ → τ < 1 → τ ≤ 3 * α / 4 →
    ∃ ν' τ' : ℝ, 0 < ν' ∧ ν' ≤ τ' ∧ 100 * τ' ≤ α ∧
    ∀ (n : ℕ), 3 ≤ n →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ D : Finset (V × V), IsLooplessDigraph D →
      IsRobustOutExpander ν τ D →
      (∀ v : V, α * (n : ℝ) ≤ (dOut D v : ℝ) ∧ α * (n : ℝ) ≤ (dIn D v : ℝ)) →
      IsRobustOutExpander ν' τ' D

end ErdosFaberLovasz.Specs.Thm39DirCoverThm62Aux
