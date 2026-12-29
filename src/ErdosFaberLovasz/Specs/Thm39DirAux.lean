import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation

namespace ErdosFaberLovasz.Specs.Thm39DirAux

open ErdosFaberLovasz.Specs.Thm39Orientation

/-- Theorem 1.3 of Kühn–Osthus (arXiv:1202.6219), the approximate Hamilton
decomposition result of Osthus–Staden, stated for digraphs. -/
def ApproxKOStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
    IsDigraphRegular D r →
    ∃ k : ℕ, (1 - η) * (r : ℝ) ≤ (k : ℝ) ∧ k ≤ r ∧
      ∃ C : Fin k → Finset (V × V),
        (∀ i, IsDirHamiltonCycle D (C i)) ∧
        (∀ i j, i ≠ j → Disjoint (C i) (C j))

/-- Lemma 11.1 of Kühn–Osthus: if `V0` is a small vertex set in a robust
outexpander of linear minimum semidegree, then at most `ε n` edge-disjoint
directed Hamilton cycles cover all arcs induced by `V0`. -/
def CoverEdgesStatement : Prop :=
  ∀ α ε ν τ : ℝ, 0 < α → α < 1 →
    0 < ε → ε < 1 → 0 < ν → ν ≤ τ → τ < 1 →
    ε ≤ α / 16 → ε ≤ ν / 16 → τ ≤ α / 2 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
    (∀ v : V, α * (n : ℝ) ≤ (dOut D v : ℝ) ∧ α * (n : ℝ) ≤ (dIn D v : ℝ)) →
  ∀ V0 : Finset V, (V0.card : ℝ) ≤ ε * (n : ℝ) →
    ∃ t : ℕ, (t : ℝ) ≤ ε * (n : ℝ) ∧
      ∃ C : Fin t → Finset (V × V),
        (∀ i, IsDirHamiltonCycle D (C i)) ∧
        (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
        (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∈ D → ∃ i, (u, v) ∈ C i)

/-- The robust decomposition / absorption lemma (Lemma 11.2 of Kühn–Osthus in
the digraph-level form used in Section 11): for every admissible small target
leftover degree `k`, there is a regular absorbing subdigraph `A` and an
exceptional vertex set `V0` such that every `k`-regular digraph `H` disjoint
from `A` with no arcs inside `V0` has `A ∪ H` Hamilton-decomposable. -/
def RobustAbsorberStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ δ0 : ℝ, 0 < δ0 → δ0 < 1 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
    IsDigraphRegular D r →
  ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ δ0 * (n : ℝ) →
    ∃ A : Finset (V × V), ∃ ra : ℕ, ∃ V0 : Finset V,
      A ⊆ D ∧ IsDigraphRegular A ra ∧
      (ra : ℝ) ≤ δ0 * (n : ℝ) ∧ (V0.card : ℝ) ≤ δ0 * (n : ℝ) ∧
      ∀ H : Finset (V × V),
        H ⊆ D → Disjoint H A → IsDigraphRegular H k →
        (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) →
        HasDirHamiltonDecomposition (A ∪ H) (ra + k)

end ErdosFaberLovasz.Specs.Thm39DirAux
