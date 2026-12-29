import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux

/-!
# Auxiliary statements for the robust decomposition / absorption lemma (Lemma 11.2)

Splits `ErdosFaberLovasz.Specs.Thm39DirAux.RobustAbsorberStatement` into:
1. `SmallDegreeRobustAbsorberStatement`: the genuine small-degree robust absorber
   (Kühn–Osthus Lemma 11.2, Sections 8–10 of arXiv:1202.6219), handling `1 ≤ k ≤ γ n`
   for a sufficiently small `γ > 0`.
2. `LargeDegreeRobustAbsorberStatement`: the complementary linear-degree regime
   `γ n ≤ k ≤ δ0 n`.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux

/-- Small-degree robust decomposition / absorption lemma (Kühn–Osthus Lemma 11.2):
for every `α, ν, δ0`, there exists `γ > 0` (`γ ≤ δ0`) such that every sufficiently
large `r`-regular robust `(ν, τ)`-outexpander `D` (`r ≥ α n`) contains a regular
absorber `A ⊆ D` (`ra ≤ δ0 n`) and an exceptional set `V0` (`|V0| ≤ δ0 n`)
absorbing every `k`-regular `H ⊆ D` disjoint from `A` with no arcs inside `V0`
whenever `1 ≤ k ≤ γ n`. -/
def SmallDegreeRobustAbsorberStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ δ0 : ℝ, 0 < δ0 → δ0 < 1 →
  ∃ γ : ℝ, 0 < γ ∧ γ ≤ δ0 ∧
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
    IsDigraphRegular D r →
  ∃ A : Finset (V × V), ∃ ra : ℕ, ∃ V0 : Finset V,
    A ⊆ D ∧ IsDigraphRegular A ra ∧
    (ra : ℝ) ≤ δ0 * (n : ℝ) ∧ (V0.card : ℝ) ≤ δ0 * (n : ℝ) ∧
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ γ * (n : ℝ) →
    ∀ H : Finset (V × V),
      H ⊆ D → Disjoint H A → IsDigraphRegular H k →
      (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) →
      HasDirHamiltonDecomposition (A ∪ H) (ra + k)

/-- Linear-degree regime (`γ n ≤ k ≤ δ0 n`) of `RobustAbsorberStatement`. -/
def LargeDegreeRobustAbsorberStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ δ0 : ℝ, 0 < δ0 → δ0 < 1 →
  ∀ γ : ℝ, 0 < γ → γ ≤ δ0 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
    IsDigraphRegular D r →
  ∀ k : ℕ, 1 ≤ k → γ * (n : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ δ0 * (n : ℝ) →
    ∃ A : Finset (V × V), ∃ ra : ℕ, ∃ V0 : Finset V,
      A ⊆ D ∧ IsDigraphRegular A ra ∧
      (ra : ℝ) ≤ δ0 * (n : ℝ) ∧ (V0.card : ℝ) ≤ δ0 * (n : ℝ) ∧
      ∀ H : Finset (V × V),
        H ⊆ D → Disjoint H A → IsDigraphRegular H k →
        (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) →
        HasDirHamiltonDecomposition (A ∪ H) (ra + k)

end ErdosFaberLovasz.Specs.Thm39AbsorbAux
