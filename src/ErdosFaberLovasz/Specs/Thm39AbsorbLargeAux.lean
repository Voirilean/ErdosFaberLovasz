import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation

/-!
# Auxiliary specification for the linear-degree regime of Lemma 11.2

Isolates the regular robust outexpander subdigraph extraction needed to reduce
`LargeDegreeRobustAbsorberStatement` to `DirectedKOStatement`.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbLargeAux

open ErdosFaberLovasz.Specs.Thm39Orientation

/-- Extracting a spanning `ra`-regular robust `(ν', τ')`-outexpander subdigraph `A ⊆ D`
with `(δ0 / 2) n ≤ ra ≤ δ0 n` from a denser `r`-regular robust `(ν, τ)`-outexpander `D`
(`r ≥ α n`, `τ ≤ α / 2`, `δ0 n < r`). -/
def RegExpanderSubdigraphStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ ν τ : ℝ, 0 < ν → ν ≤ τ → τ ≤ α / 2 →
  ∀ δ0 : ℝ, 0 < δ0 → δ0 < 1 →
  ∀ τ' : ℝ, 0 < τ' → τ' ≤ τ →
  ∃ ν' : ℝ, 0 < ν' ∧ ν' ≤ τ' ∧
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) → δ0 * (n : ℝ) < (r : ℝ) →
    IsDigraphRegular D r →
  ∃ A : Finset (V × V), ∃ ra : ℕ,
    A ⊆ D ∧ IsDigraphRegular A ra ∧
    (δ0 / 2) * (n : ℝ) ≤ (ra : ℝ) ∧ (ra : ℝ) ≤ δ0 * (n : ℝ) ∧
    IsRobustOutExpander ν' τ' A

end ErdosFaberLovasz.Specs.Thm39AbsorbLargeAux
