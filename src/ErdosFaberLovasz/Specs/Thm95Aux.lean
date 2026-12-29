import Mathlib
import ErdosFaberLovasz.Specs.Cor96Aux
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Components for Theorem 9.5

These are the ingredients used by Glock--Kühn--Osthus,
`Optimal path and cycle decompositions of dense quasirandom graphs`
(arXiv:1503.00494), in the proof of Theorem 1.6: the regular case,
spanning linear forests with prescribed leaves (Lemma 7.2), and
Hakimi's multigraphic degree-sequence theorem (Theorem 7.1).
-/

namespace ErdosFaberLovasz.Specs.Thm95Aux

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework

/-- The regular case of the optimal edge-colouring theorem.  Kühn--Osthus'
Hamilton decomposition theorem for robust expanders (Theorem 3.9), together
with Proposition 3.10 and, for odd degree, a perfect matching, gives this
statement on every sufficiently large even vertex set. -/
def RegularOptimalColoringStatement : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
  ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ c0 →
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n → Even n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) →
    IsLowerRegular p ε G →
  ∀ r : ℕ, (∀ v : V, finsetDeg G v = r) →
    HasProperEdgeColoring G r

/-- Lemma 7.2 of Glock--Kühn--Osthus, packaged as the spanning linear forest
actually used in their proof of Theorem 1.6.  The matching `M` is a matching
in the complete graph (not necessarily in `G`).  Every vertex of `M` is a leaf
of `F`, every other vertex has degree two in `F`, and `F` is two-edge-colourable. -/
def SpanningLinearForestStatement : Prop :=
  ∀ p α : ℝ, 0 < p → p < 1 → 0 < α → α < 1 →
  ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ c0 →
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) →
    IsLowerRegular p ε G →
    (∀ v : V, α * (n : ℝ) ≤ (finsetDeg G v : ℝ)) →
  ∀ M : Finset (Finset V), (∀ e ∈ M, e.card = 2) → IsMatching M →
    (M.card : ℝ) ≤ α * (n : ℝ) / 5 →
    ∃ F : Finset (Finset V), F ⊆ G ∧ HasProperEdgeColoring F 2 ∧
      ∀ v : V, finsetDeg F v = if v ∈ vertsOf M then 1 else 2

/-- Theorem 7.1 (Hakimi) in finite vertex-type form.  A degree sequence with
even sum whose largest entry is at most the sum of all the other entries is
realised by a finite loopless multigraph, represented as a multiset of
two-element edges. -/
def HakimiStatement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ d : V → ℕ, Even (∑ v : V, d v) →
    (∃ w : V, (∀ v : V, d v ≤ d w) ∧
      d w ≤ ∑ v ∈ Finset.univ.erase w, d v) →
    ∃ A : Multiset (Finset V), (∀ e ∈ A, e.card = 2) ∧
      ∀ v : V, multiDeg A v = d v

end ErdosFaberLovasz.Specs.Thm95Aux
