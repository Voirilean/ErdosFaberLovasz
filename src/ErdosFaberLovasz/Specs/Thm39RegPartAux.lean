import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupAux

/-!
# Auxiliary contracts for the diregularity partition / reduced robust outexpander
(Kühn--Osthus, `arXiv:1202.6219`, Lemma 4.1 + Lemma 5.1)

These statements split
`ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupAux.ReducedRegPartStatement` into three
independent flat sub-goals:

1. `RegPartDStatement` (Kühn--Osthus Lemma 4.1, degree form of the directed regularity
   lemma, with the additional "nonempty pairs equal `D`-pairs" clause of Lemma 4.1(vii)):
   a regularity partition into `L` equal clusters with a cleaned sparse subdigraph `G' ⊆ D`
   preserving degrees up to `(d + ε) n`, with no intra-cluster arcs, and such that every arc
   of `G'` runs between clusters whose pair in `D` itself is `ε`-regular of density `≥ d`.
2. `ReducedSemiDegStatement` (first half of Lemma 5.1): the reduced digraph of such a
   partition in an `r`-regular digraph with `r ≥ α n` has minimum semidegree `≥ (α / 2) L`.
3. `ReducedExpanderStatement` (second half of Lemma 5.1): the reduced digraph of such a
   partition in a robust `(ν, τ)`-outexpander is a robust `(ν / 2, 2 τ)`-outexpander.
-/

namespace ErdosFaberLovasz.Specs.Thm39RegPartAux

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

noncomputable def reducedDigraph {V : Type} [Fintype V] [DecidableEq V]
    (ε d : ℝ) {L m : ℕ} (P : EqualPartition V L m) (D : Finset (V × V)) :
    Finset (Fin L × Fin L) := by
  classical
  exact Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ IsEpsRegular ε D (P.cl p.1) (P.cl p.2) ∧
    d ≤ pairDensity D (P.cl p.1) (P.cl p.2))

def IsCleanRegPartition {V : Type} [Fintype V] [DecidableEq V]
    {L m : ℕ} (D G' : Finset (V × V)) (P : EqualPartition V L m) (d ε : ℝ) : Prop :=
  (P.exc.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧
  G' ⊆ D ∧
  (∀ v : V, (dOut D v : ℝ) - (d + ε) * (Fintype.card V : ℝ) < (dOut G' v : ℝ) ∧
            (dIn D v : ℝ) - (d + ε) * (Fintype.card V : ℝ) < (dIn G' v : ℝ)) ∧
  (∀ i : Fin L, ∀ a ∈ G', a.1 ∈ P.cl i → a.2 ∈ P.cl i → False) ∧
  (∀ i j : Fin L, i ≠ j → ∀ a ∈ G', a.1 ∈ P.cl i → a.2 ∈ P.cl j →
      IsEpsRegular ε D (P.cl i) (P.cl j) ∧ d ≤ pairDensity D (P.cl i) (P.cl j))

def RegPartDStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ M' : ℕ, 1 ≤ M' →
  ∃ M n0 : ℕ, 3 ≤ n0 ∧ M' ≤ M ∧
  ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
  ∃ L m : ℕ, ∃ P : EqualPartition V L m, ∃ G' : Finset (V × V),
    M' ≤ L ∧ L ≤ M ∧ IsCleanRegPartition D G' P d ε

def ReducedSemiDegStatement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (D G' : Finset (V × V)) (α d ε : ℝ) (r L m : ℕ) (P : EqualPartition V L m),
    0 < α → 0 ≤ ε → 1 ≤ L → 0 < m →
    IsDigraphRegular D r → α * (Fintype.card V : ℝ) ≤ (r : ℝ) →
    d + 2 * ε ≤ α / 2 →
    IsCleanRegPartition D G' P d ε →
    (∀ i : Fin L, (α / 2) * (L : ℝ) ≤ (dOut (reducedDigraph ε d P D) i : ℝ) ∧
                  (α / 2) * (L : ℝ) ≤ (dIn (reducedDigraph ε d P D) i : ℝ))

def ReducedExpanderStatement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (D G' : Finset (V × V)) (ν τ d ε : ℝ) (L m : ℕ) (P : EqualPartition V L m),
    0 < ν → ν ≤ τ → 2 * τ < 1 → 0 ≤ ε → ε ≤ 1 / 2 → ε ≤ ν / 2 → d + ε ≤ ν / 2 →
    1 ≤ L → 0 < m →
    IsRobustOutExpander ν τ D →
    IsCleanRegPartition D G' P d ε →
    IsRobustOutExpander (ν / 2) (2 * τ) (reducedDigraph ε d P D)

end ErdosFaberLovasz.Specs.Thm39RegPartAux
