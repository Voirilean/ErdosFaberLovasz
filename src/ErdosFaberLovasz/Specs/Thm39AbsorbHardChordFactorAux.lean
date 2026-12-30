import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux

/-!
# Auxiliary contracts for the split of `BlowupHardChordStatement`

This file splits the hard-regime chord absorber statement
`ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux.BlowupHardChordStatement`
into two paper-faithful sub-statements:

1. `HardChordFactorStatement`: construct a globally `ra`-regular robust
   outexpander subdigraph `A ⊆ D` of degree at most `η m - 1` together with a
   1-regular pure `V \ V0` cyclic blow-up `H1base ⊆ D \ A`.  Then
   `A ∪ H1base` is `V0`-biregular with degrees `(ra + 1, ra)` and removing
   `H1base` leaves `A`.
2. `RobustUnionDecompStatement`: for every regular robust outexpander
   `A` of the required linear degree and every disjoint loopless `k`-regular
   `H` with `k ≤ a / 2`, the union `A ∪ H` has a directed Hamilton
   decomposition into `a + k` cycles.

These follow from Kühn--Osthus (arXiv:1202.6219), Lemma 11.2 / Theorem 1.2
and the robust expander subdigraph extraction of Section 11, respectively.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbHardChordFactorAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreSplitAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux

/-- **Robust subgraph plus pure cyclic matching**: in every admissible hard-regime
instance there are a globally `ra`-regular robust `(νA, τ')`-outexpander
`A ⊆ D` with `αA n ≤ ra` and `ra + 1 ≤ η m`, together with a `1`-regular pure
cyclic blow-up `H1base ⊆ D` disjoint from `A`. -/
def HardChordFactorStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ τ : ℝ, 0 < τ → τ ≤ α / 8 → τ ≤ 1 / 6 →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ δ0 : ℝ, 0 < δ0 → δ0 < 1 →
  ∀ d : ℝ, 0 < d → d < 1 →
  ∃ L0 : ℕ, ∃ hL0_7 : 7 ≤ L0,
  ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 < 1 ∧ ε0 ≤ δ0 / 4 ∧
  ∀ L1 : ℕ, L0 ≤ L1 →
  ∀ η : ℝ, 0 < η → η ≤ δ0 / 4 →
  ∃ αA : ℝ, 0 < αA ∧
  ∀ τ' : ℝ, 0 < τ' → τ' ≤ τ →
  ∃ νA : ℝ, 0 < νA ∧ νA ≤ τ' ∧
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
    IsDigraphRegular D r →
  ∀ ε : ℝ, 0 < ε → ε ≤ ε0 →
  ∀ V0 : Finset V, ∀ L m : ℕ, ∀ Vc : Fin L → Finset V, ∀ R : Finset (Fin L × Fin L),
  ∀ hL0 : L0 ≤ L, L ≤ L1 →
    IsSuperregularBlowupSetup α ν τ ε d L m (by omega : 0 < L) D V0 Vc R →
    (4 : ℝ) * (L : ℝ) ≤ (m : ℝ) →
    (δ0 / 2) * (n : ℝ) < (r : ℝ) →
  ∃ A : Finset (V × V), ∃ ra : ℕ, ∃ H1base : Finset (V × V),
    A ⊆ D ∧ IsDigraphRegular A ra ∧
    1 ≤ ra ∧
    αA * (n : ℝ) ≤ (ra : ℝ) ∧
    (ra : ℝ) + 1 ≤ η * (m : ℝ) ∧
    IsRobustOutExpander νA τ' A ∧
    H1base ⊆ D ∧ Disjoint A H1base ∧
    IsPureCyclicBlowup (hL := (by omega : 0 < L)) V0 Vc H1base 1

/-- **Global robust union decomposition**: adding any disjoint loopless
`k`-regular subdigraph `H` with `k ≤ a / 2` to a regular robust outexpander `A`
of linear degree `a ≥ α n` yields a directed Hamilton decomposition of `A ∪ H`
into `a + k` cycles. -/
def RobustUnionDecompStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ A : Finset (V × V), ∀ H : Finset (V × V),
    IsLooplessDigraph A →
    IsRobustOutExpander ν τ A →
  ∀ a : ℕ, α * (n : ℝ) ≤ (a : ℝ) →
    IsDigraphRegular A a →
  ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (a : ℝ) / 2 →
    IsLooplessDigraph H →
    Disjoint A H →
    IsDigraphRegular H k →
    HasDirHamiltonDecomposition (A ∪ H) (a + k)

end ErdosFaberLovasz.Specs.Thm39AbsorbHardChordFactorAux
