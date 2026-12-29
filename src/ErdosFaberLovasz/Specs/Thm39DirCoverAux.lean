import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation

namespace ErdosFaberLovasz.Specs.Thm39DirCoverAux

open ErdosFaberLovasz.Specs.Thm39Orientation

/-- Tillson's theorem (1980) in the covering form used by Lemma 11.1 of
Kühn–Osthus: for every `m ≥ 8`, the complete symmetric digraph `K_m` on
`Fin m` is covered by `m` directed Hamilton paths (so every ordered pair
`(x, y)` of distinct vertices appears consecutively in some path). -/
def TillsonDecompStatement : Prop :=
  ∀ m : ℕ, 8 ≤ m →
    ∃ p : Fin m → Equiv.Perm (Fin m),
      ∀ x y : Fin m, x ≠ y →
        ∃ i : Fin m, ∃ k : ℕ, ∃ hk : k + 1 < m,
          p i ⟨k, by omega⟩ = x ∧ p i ⟨k + 1, hk⟩ = y

/-- Theorem 6.2 of Kühn–Osthus (arXiv:1202.6219): every sufficiently large
loopless robust `(ν, τ)`-outexpander digraph of linear minimum semidegree
`≥ α n` (with `τ ≤ 3 α / 4`) contains a directed Hamilton cycle. -/
def RobustOutExpanderHamiltonCycleStatement : Prop :=
  ∀ α ν τ : ℝ, 0 < α → α < 1 → 0 < ν → ν ≤ τ → τ < 1 → τ ≤ 3 * α / 4 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
    (∀ v : V, α * (n : ℝ) ≤ (dOut D v : ℝ) ∧ α * (n : ℝ) ≤ (dIn D v : ℝ)) →
    ∃ C : Finset (V × V), IsDirHamiltonCycle D C

end ErdosFaberLovasz.Specs.Thm39DirCoverAux
