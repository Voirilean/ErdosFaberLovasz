import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-!
# Auxiliary contracts for Theorem 4.6 of Osthus–Staden (Kühn–Osthus–Treglown)

Shared specifications for splitting `EXT11_S9_C96_T95_REG_T39_DIR_APPROX_MERGE_T46`
(`Theorem46Statement`: directed Hamilton cycles in robust outexpanders of linear
minimum semidegree) into four independent proof-carrying subcards:

* `Lemma33Statement` (from `Thm39DirApproxAux`): degree-form diregularity lemma;
* `Lemma35Statement` (from `Thm39DirApproxAux`): robust outexpansion of the
  reduced digraph;
* `ConnectedFactorStatement`: extracting a spanning 1-factor connected across
  pairwise-disjoint superregular cluster pairs via a 1-factor of the reduced
  digraph and balanced shifted walks;
* `SuperregMergeStatement`: iteratively merging a connected spanning 1-factor
  across superregular pairs into a single directed Hamilton cycle.
-/

namespace ErdosFaberLovasz.Specs.Thm39MergeT46Aux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-- **Connected 1-factor extraction**: from a diregularity partition `(P, G')`
whose reduced digraph `reducedHighGraph ε d P G'` is a robust `(ν/4, 3τ)`-outexpander,
construct a spanning 1-factor `F ⊆ G` and pairwise-disjoint `(ε_out, d_pair i)`-superregular
cluster pairs `(A i, B i)` in `G'` on which `F` restricts to perfect matchings and
across which `F` is connected. -/
def ConnectedFactorStatement : Prop :=
  ∀ α ν τ d ε ε_out : ℝ,
    0 < α → α < 1 → 0 < ν → ν ≤ τ → 100 * τ ≤ α →
    0 < d → d ≤ α / 100 → 20 * d ≤ ν →
    0 < ε → ε < 1 → 200 * ε ≤ ν ^ 2 → 100 * ε ≤ d →
    0 < ε_out → ε_out < 1 → 10 ^ 6 * ε ≤ ν ^ 2 * ε_out ^ 2 →
  ∀ M' M m0 : ℕ, 1 ≤ M' → M' ≤ M → 3 ≤ m0 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (G G' : Finset (V × V)) (L m : ℕ) (P : EqualPartition V L m),
    IsLooplessDigraph G →
    (∀ v : V, α * (n : ℝ) ≤ (dOut G v : ℝ) ∧ α * (n : ℝ) ≤ (dIn G v : ℝ)) →
    M' ≤ L → L ≤ M →
    (P.exc.card : ℝ) ≤ ε * (n : ℝ) →
    G' ⊆ G →
    (∀ v : V,
      (dOut G v : ℝ) - (d + ε) * (n : ℝ) < (dOut G' v : ℝ) ∧
      (dIn G v : ℝ) - (d + ε) * (n : ℝ) < (dIn G' v : ℝ)) →
    (∀ i : Fin L, ∀ a ∈ G', a.1 ∈ P.cl i → a.2 ∈ P.cl i → False) →
    (∀ i j : Fin L, i ≠ j →
      IsEpsRegular ε G' (P.cl i) (P.cl j) ∧
      (pairDensity G' (P.cl i) (P.cl j) = 0 ∨
        d ≤ pairDensity G' (P.cl i) (P.cl j))) →
    IsRobustOutExpander (ν / 4) (3 * τ) (reducedHighGraph ε d P G') →
    ∃ (F : Finset (V × V)) (A B : Fin L → Finset V) (d_pair : Fin L → ℝ),
      F ⊆ G ∧
      IsOneFactor F ∧
      (∀ i j : Fin L, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j : Fin L, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i : Fin L, Disjoint (A i) (B i)) ∧
      (∀ i : Fin L, m0 ≤ (A i).card ∧ (A i).card = (B i).card) ∧
      (∀ i : Fin L, d ≤ d_pair i ∧ d_pair i ≤ 1) ∧
      (∀ i : Fin L, IsSuperregular ε_out (d_pair i) G' (A i) (B i)) ∧
      (∀ i : Fin L, IsPerfectMatchingBetween F (A i) (B i)) ∧
      (∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
        (∀ u v : V, (u, v) ∈ F → (u ∈ U ↔ v ∈ U)) →
        ∃ i : Fin L, (A i ∩ U).Nonempty ∧ (A i \ U).Nonempty)

/-- **Superregular 1-factor merging lemma**: if a loopless digraph `G` on `V`
contains a spanning 1-factor `F`, a subdigraph `G_sub ⊆ G`, and a family of `L`
pairwise-disjoint `(ε, d_pair i)`-superregular pairs `(A i, B i)` in `G_sub`
(`d ≤ d_pair i ≤ 1`, `A i ∩ B i = ∅`, `|A i| = |B i| ≥ m0`) on each of which
`F` restricts to a perfect matching, and every non-empty proper `F`-invariant
subset of `V` splits at least one `A i`, then `G` contains a directed Hamilton
cycle. -/
def SuperregMergeStatement : Prop :=
  ∀ ε d : ℝ, 0 < ε → ε < 1 → 0 < d → d < 1 → 10 ^ 6 * ε ≤ d ^ 10 →
  ∃ m0 : ℕ, 3 ≤ m0 ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
  ∀ (G G_sub F : Finset (V × V)),
    IsLooplessDigraph G →
    G_sub ⊆ G →
    F ⊆ G →
    IsOneFactor F →
  ∀ (L : ℕ) (A B : Fin L → Finset V) (d_pair : Fin L → ℝ),
    (∀ i j : Fin L, i ≠ j → Disjoint (A i) (A j)) →
    (∀ i j : Fin L, i ≠ j → Disjoint (B i) (B j)) →
    (∀ i : Fin L, Disjoint (A i) (B i)) →
    (∀ i : Fin L, m0 ≤ (A i).card ∧ (A i).card = (B i).card) →
    (∀ i : Fin L, d ≤ d_pair i ∧ d_pair i ≤ 1) →
    (∀ i : Fin L, IsSuperregular ε (d_pair i) G_sub (A i) (B i)) →
    (∀ i : Fin L, IsPerfectMatchingBetween F (A i) (B i)) →
    (∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
      (∀ u v : V, (u, v) ∈ F → (u ∈ U ↔ v ∈ U)) →
      ∃ i : Fin L, (A i ∩ U).Nonempty ∧ (A i \ U).Nonempty) →
    ∃ C : Finset (V × V), IsDirHamiltonCycle G C

end ErdosFaberLovasz.Specs.Thm39MergeT46Aux
