import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirCoverAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirCoverAux

namespace ErdosFaberLovasz.Specs.Thm39DirKoCoverAux

/-- Single-step path contraction and Hamilton cycle covering lemma for KO Lemma 11.1. -/
def PathCoverStepStatement : Prop :=
  RobustOutExpanderHamiltonCycleStatement →
  ∀ α ε ν τ : ℝ, 0 < α → α < 1 →
    0 < ε → ε < 1 → 0 < ν → ν ≤ τ → τ < 1 →
    ε ≤ α / 16 → ε ≤ ν / 16 → τ ≤ α / 2 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander (ν - ε) τ D →
    (∀ v : V, (α - ε) * (n : ℝ) ≤ (dOut D v : ℝ) ∧ (α - ε) * (n : ℝ) ≤ (dIn D v : ℝ)) →
  ∀ (m : ℕ), 1 ≤ m → (m : ℝ) ≤ ε * (n : ℝ) →
  ∀ (f0 : Fin m ↪ V),
    ∃ C : Finset (V × V),
      IsDirHamiltonCycle D C ∧
      ∀ k : ℕ, ∀ hk : k + 1 < m,
        (f0 ⟨k, by omega⟩, f0 ⟨k + 1, hk⟩) ∈ D →
        (f0 ⟨k, by omega⟩, f0 ⟨k + 1, hk⟩) ∈ C

end ErdosFaberLovasz.Specs.Thm39DirKoCoverAux
