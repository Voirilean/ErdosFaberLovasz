import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupAux

/-!
# Auxiliary contracts for `ReducedHamCycleStatement` (Kühn–Osthus–Treglown)

Splits `ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupAux.ReducedHamCycleStatement`
into two independent statements:

1. `LowerTauStatement`: lowering the robustness scale. If a loopless digraph `R` on
   `Fin L` is a robust `(ν, τ)`-outexpander with minimum semidegree at least `α L`,
   where `2 * τ ≤ α` and `τ < 1 / 2`, then for every `0 < τ₁ ≤ τ` there is `ν₁ > 0`
   with `ν₁ ≤ ν` and `ν₁ ≤ τ₁` such that `R` is a robust `(ν₁, τ₁)`-outexpander.
   The proof double counts the arcs leaving a set `S` with `|S| < τ L` (using the
   minimum outdegree bound `α L`), uses the minimum indegree bound `α L` for sets
   with `|S| > (1 - τ) L`, and inherits the original robust expansion on sets with
   `τ L ≤ |S| ≤ (1 - τ) L`.

2. `SmallTauHamStatement`: Theorem 16 of D. Kühn, D. Osthus and A. Treglown,
   *Hamiltonian degree sequences in digraphs*, J. Combin. Theory B 100 (2010),
   367–380 (equivalently Theorem 6.2 of D. Kühn and D. Osthus, arXiv:1202.6219,
   and Theorem 4.6 of D. Osthus and K. Staden, arXiv:1206.2810).

See `docs/shared/notes/kot-hamilton-cycle-route.md` for the proof route and
references.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupHamAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupAux

/-- Lowering the robustness scale of a robust outexpander of linear minimum
semidegree in the range `2 * τ ≤ α`. -/
def LowerTauStatement : Prop :=
  ∀ α τ ν : ℝ, 0 < α → α < 1 → 0 < τ → τ < 1 / 2 → 0 < ν → ν ≤ τ → 2 * τ ≤ α →
  ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ ≤ τ →
  ∃ ν₁ : ℝ, 0 < ν₁ ∧ ν₁ ≤ ν ∧ ν₁ ≤ τ₁ ∧
    ∀ L : ℕ, ∀ R : Finset (Fin L × Fin L),
      IsLooplessDigraph R →
      IsRobustOutExpander ν τ R →
      (∀ i : Fin L, α * (L : ℝ) ≤ (dOut R i : ℝ) ∧ α * (L : ℝ) ≤ (dIn R i : ℝ)) →
      IsRobustOutExpander ν₁ τ₁ R

/-- **Kühn–Osthus–Treglown (2010), Theorem 16 / Kühn–Osthus (2013), Theorem 6.2**:
for every `α ∈ (0, 1)` there is `τ₀ > 0` such that every sufficiently large loopless
robust `(ν, τ)`-outexpander digraph on `Fin L` with `0 < ν ≤ τ ≤ τ₀` and minimum
semidegree at least `α L` contains a spanning directed Hamilton cycle. -/
def SmallTauHamStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 / 2 ∧
  ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∃ L_ham : ℕ, ∃ _hLham7 : 7 ≤ L_ham, ∀ L : ℕ, ∀ hL : L_ham ≤ L,
  ∀ R : Finset (Fin L × Fin L), IsLooplessDigraph R →
    IsRobustOutExpander ν τ R →
    (∀ i : Fin L, α * (L : ℝ) ≤ (dOut R i : ℝ) ∧ α * (L : ℝ) ≤ (dIn R i : ℝ)) →
    ∃ f : Fin L ≃ Fin L,
      ∀ i : Fin L, (f i, f (cycSucc (by omega : 0 < L) i)) ∈ R

end ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupHamAux
