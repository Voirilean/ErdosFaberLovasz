import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux

/-!
# Auxiliary contracts for `BlowupSetupStatement` (Kühn–Osthus §§7–8)

Splits `ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux.BlowupSetupStatement` into three
independent sub-cards:
1. `ReducedRegPartStatement`: diregularity partition into `L` equal clusters and reduced
   robust `(ν/2, 2τ)`-outexpander `R` of minimum semidegree `≥ (α/2) L`.
2. `ReducedHamCycleStatement`: existence of a spanning directed Hamilton cycle in any
   sufficiently large robust outexpander of linear minimum semidegree (Kühn–Osthus–Treglown).
3. `CyclicSuperregStatement`: superregularizing the cyclic pairs `i → i + 1` by moving
   at most `⌊(ε/2) m'⌋` vertices per cluster into `V0`.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux

/-- Regularity partition of a regular robust `(ν, τ)`-outexpander `D` (`r ≥ α n`)
into `L` equal clusters `V_1, ..., V_L` (`L0 ≤ L ≤ L1`, `|V_i| = m > 0`, `|V0| ≤ ε n`)
together with a loopless reduced digraph `R` on `Fin L` which is a robust
`(ν / 2, 2 * τ)`-outexpander of minimum semidegree `≥ (α / 2) L`, where every arc
`(i, j) ∈ R` corresponds to an `(ε, ≥ d)`-regular pair in `D`. -/
def ReducedRegPartStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ ≤ α / 8 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∃ d : ℝ, 0 < d ∧ d < 1 / 2 ∧
  ∀ ε : ℝ, 0 < ε → ε < d / 4 →
  ∀ L0 : ℕ, 7 ≤ L0 →
  ∃ L1 : ℕ, L0 ≤ L1 ∧
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
    IsDigraphRegular D r →
  ∃ V0 : Finset V, ∃ L m : ℕ, ∃ Vc : Fin L → Finset V, ∃ R : Finset (Fin L × Fin L),
    L0 ≤ L ∧ L ≤ L1 ∧ 0 < m ∧
    (∀ i : Fin L, (Vc i).card = m) ∧
    (∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j)) ∧
    (∀ i : Fin L, Disjoint V0 (Vc i)) ∧
    (V0.card : ℝ) ≤ ε * (n : ℝ) ∧
    (∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i) ∧
    IsLooplessDigraph R ∧
    IsRobustOutExpander (ν / 2) (2 * τ) R ∧
    (∀ i : Fin L, (α / 2) * (L : ℝ) ≤ (dOut R i : ℝ) ∧ (α / 2) * (L : ℝ) ≤ (dIn R i : ℝ)) ∧
    (∀ p ∈ R, IsEpsRegular ε D (Vc p.1) (Vc p.2) ∧ d ≤ pairDensity D (Vc p.1) (Vc p.2))

/-- **Kühn–Osthus–Treglown (2010)**: every sufficiently large loopless robust `(ν, τ)`-outexpander
digraph `R` on `Fin L` with minimum semidegree at least `α L` (`2 * τ ≤ α`) contains a spanning
directed Hamilton cycle. -/
def ReducedHamCycleStatement : Prop :=
  ∀ α τ ν : ℝ, 0 < α → α < 1 → 0 < τ → τ < 1 / 2 → 0 < ν → ν ≤ τ → 2 * τ ≤ α →
  ∃ L_ham : ℕ, ∃ _hLham7 : 7 ≤ L_ham, ∀ L : ℕ, ∀ hL : L_ham ≤ L,
  ∀ R : Finset (Fin L × Fin L), IsLooplessDigraph R →
    IsRobustOutExpander ν τ R →
    (∀ i : Fin L, α * (L : ℝ) ≤ (dOut R i : ℝ) ∧ α * (L : ℝ) ≤ (dIn R i : ℝ)) →
    ∃ f : Fin L ≃ Fin L,
      ∀ i : Fin L, (f i, f (cycSucc (by omega : 0 < L) i)) ∈ R

/-- Superregularizing a cyclic sequence of `(ε / 4, ≥ 2 d)`-regular pairs:
given a partition `V = V0' ∪ Vc' 0 ∪ ... ∪ Vc' (L - 1)` of equal cluster size `m'`
with `|V0'| ≤ (ε / 4) |V|` and a reduced digraph `R` whose pairs are `(ε / 4, ≥ 2 d)`-regular
and which contains the directed Hamilton cycle `i → i + 1`, moving at most `⌊(ε / 2) m'⌋`
vertices from each cluster into `V0'` produces equal-size subclusters `Vc i ⊆ Vc' i`
and `V0 ⊇ V0'` satisfying `IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R`. -/
def CyclicSuperregStatement : Prop :=
  ∀ α ν τ ε d : ℝ,
    0 < α → α < 1 → 0 < τ → τ < 1 / 2 → 0 < ν → ν ≤ τ →
    0 < d → d < 1 / 2 → 0 < ε → ε ≤ d / 4 →
  ∃ m0 : ℕ, 1 ≤ m0 ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ (L m' : ℕ) (hL : 0 < L), m0 ≤ m' →
  ∀ (D : Finset (V × V)) (V0' : Finset V) (Vc' : Fin L → Finset V)
    (R : Finset (Fin L × Fin L)),
    (∀ i : Fin L, (Vc' i).card = m') →
    (∀ i j : Fin L, i ≠ j → Disjoint (Vc' i) (Vc' j)) →
    (∀ i : Fin L, Disjoint V0' (Vc' i)) →
    (V0'.card : ℝ) ≤ (ε / 4) * (Fintype.card V : ℝ) →
    (∀ v : V, v ∈ V0' ∨ ∃ i : Fin L, v ∈ Vc' i) →
    IsLooplessDigraph R →
    IsRobustOutExpander (ν / 2) (2 * τ) R →
    (∀ i : Fin L, (α / 2) * (L : ℝ) ≤ (dOut R i : ℝ) ∧ (α / 2) * (L : ℝ) ≤ (dIn R i : ℝ)) →
    (∀ p ∈ R, IsEpsRegular (ε / 4) D (Vc' p.1) (Vc' p.2) ∧
      2 * d ≤ pairDensity D (Vc' p.1) (Vc' p.2)) →
    (∀ i : Fin L, (i, cycSucc hL i) ∈ R) →
    ∃ V0 : Finset V, ∃ m : ℕ, ∃ Vc : Fin L → Finset V,
      IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R

end ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupAux
