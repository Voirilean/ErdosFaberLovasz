import Mathlib
import ErdosFaberLovasz.Specs.Thm39Aux
import ErdosFaberLovasz.Specs.Thm39Orientation

/-!
# Auxiliary statements for Lemma 3.6 of Kühn–Osthus

This file isolates the components of the proof of Lemma 3.6 of D. Kühn and
D. Osthus, *Hamilton decompositions of regular expanders: applications*
(arXiv:1203.0659), i.e. of
`ErdosFaberLovasz.Specs.Thm39Orientation.OrientationLemmaStatement`.

The proof of Lemma 3.6 in Section 3.1 of the paper goes through:

* `Lemma31Statement` (Lemma 3.1): a random orientation of a robust expander of
  linear degree is an almost regular robust outexpander.
* `Lemma32Statement` (Lemma 3.2): a random edge cut of a robust outexpander
  yields two edge-disjoint robust outexpanders with proportional degrees.
* `Lemma33Statement` (Lemma 3.3, proved as Lemma 5.2 of arXiv:1202.6219): a
  robust outexpander contains a spanning subdigraph with any prescribed degree
  sequence whose degrees are close to `ξ n` and balanced.
* `Lemma34Statement` (Lemma 3.4): every robust outexpander of linear degree
  contains a sparse regular robust outexpanding factor.
* `EvenGraphOrientStatement`: every finite graph all of whose degrees are even
  has an orientation with `d⁺ = d⁻ = deg / 2` (the elementary cycle-decomposition
  counterpart of the paper's use of Petersen's 2-factor theorem, Theorem 3.5).
* `OrientationAssemblyStatement`: the combination of the above statements into
  `OrientationLemmaStatement`.
-/

namespace ErdosFaberLovasz.Specs.Thm39OrientAux

open scoped BigOperators
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Thm39Aux
open ErdosFaberLovasz.Specs.Thm39Orientation

section AuxiliaryDefinitions

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The underlying undirected edge of an arc. -/
def arcEdge (a : V × V) : Finset V := {a.1, a.2}

/-- The undirected edges covered by a set of arcs. -/
def arcEdges (D : Finset (V × V)) : Finset (Finset V) := D.image arcEdge

/-- `D` is an approximate `ξ n`-factor on `n` vertices: it is regular of a
degree `s` with `s ≤ ξ n < s + 1`. -/
def IsApproxFactor (D : Finset (V × V)) (ξ : ℝ) (n : ℕ) : Prop :=
  ∃ s : ℕ, IsDigraphRegular D s ∧ (s : ℝ) ≤ ξ * (n : ℝ) ∧ ξ * (n : ℝ) < (s : ℝ) + 1

end AuxiliaryDefinitions

/-- **Lemma 3.1 of Kühn–Osthus** (`arXiv:1203.0659`): a random orientation of a
robust `(ν, τ)`-expander of minimum degree at least `α n` is an almost regular
robust `(ν / 4, τ)`-outexpander. -/
def Lemma31Statement : Prop :=
  ∀ α τ ν η : ℝ, 0 < α → α < 1 → 0 < τ → τ < 1 → 0 < ν → ν ≤ τ →
    0 < η → η < 1 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) →
    IsRobustExpander ν τ G →
    (∀ v : V, α * (n : ℝ) ≤ (finsetDeg G v : ℝ)) →
  ∃ D : Finset (V × V),
    IsOrientation G D ∧
    IsRobustOutExpander (ν / 4) τ D ∧
    (∀ v : V, |(dOut D v : ℝ) - (finsetDeg G v : ℝ) / 2| ≤
      η * ((finsetDeg G v : ℝ) / 2)) ∧
    (∀ v : V, |(dIn D v : ℝ) - (finsetDeg G v : ℝ) / 2| ≤
      η * ((finsetDeg G v : ℝ) / 2))

/-- **Lemma 3.2 of Kühn–Osthus** (`arXiv:1203.0659`): a random partition of the
arcs of a robust `(ν, τ)`-outexpander of minimum semidegree at least `α n`
yields two edge-disjoint spanning subdigraphs with proportional degrees, one of
which is a robust `(lam ν / 2, τ)`-outexpander and the other a robust
`((1 - lam) ν / 2, τ)`-outexpander. -/
def Lemma32Statement : Prop :=
  ∀ α τ ν η lam : ℝ, 0 < α → α < 1 → 0 < τ → τ < 1 → 0 < ν → ν ≤ τ →
    0 < η → η < 1 → 0 < lam → lam < 1 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
    (∀ v : V, α * (n : ℝ) ≤ (dOut D v : ℝ) ∧ α * (n : ℝ) ≤ (dIn D v : ℝ)) →
  ∃ D1 D2 : Finset (V × V),
    Disjoint D1 D2 ∧ D1 ∪ D2 = D ∧
    (∀ v : V, |(dOut D1 v : ℝ) - lam * (dOut D v : ℝ)| ≤
      η * (lam * (dOut D v : ℝ))) ∧
    (∀ v : V, |(dIn D1 v : ℝ) - lam * (dIn D v : ℝ)| ≤
      η * (lam * (dIn D v : ℝ))) ∧
    IsRobustOutExpander (lam * ν / 2) τ D1 ∧
    IsRobustOutExpander ((1 - lam) * ν / 2) τ D2

/-- **Lemma 3.3 of Kühn–Osthus** (`arXiv:1203.0659`; proved as Lemma 5.2 of
`arXiv:1202.6219` via max-flow min-cut): a robust `(ν, τ)`-outexpander of
minimum semidegree at least `α n` contains a spanning subdigraph with any
prescribed balanced degree sequence whose degrees are within `(1 ± ε) ξ n`. -/
def Lemma33Statement : Prop :=
  ∀ α τ ν ε ξ : ℝ, 0 < α → α < 1 → 0 < τ → τ < 1 → 0 < ν → ν ≤ τ →
    2 * τ ≤ α → 0 < ε → ε ≤ 1 / 2 → 8 * ε ≤ ν →
    0 < ξ → ξ ≤ ν ^ 2 / 3 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
    (∀ v : V, α * (n : ℝ) ≤ (dOut D v : ℝ) ∧ α * (n : ℝ) ≤ (dIn D v : ℝ)) →
  ∀ nplus nminus : V → ℕ,
    (∀ v : V, (1 - ε) * (ξ * (n : ℝ)) ≤ (nplus v : ℝ) ∧
      (nplus v : ℝ) ≤ (1 + ε) * (ξ * (n : ℝ))) →
    (∀ v : V, (1 - ε) * (ξ * (n : ℝ)) ≤ (nminus v : ℝ) ∧
      (nminus v : ℝ) ≤ (1 + ε) * (ξ * (n : ℝ))) →
    (∑ v : V, nplus v = ∑ v : V, nminus v) →
  ∃ D' : Finset (V × V), D' ⊆ D ∧
    (∀ v : V, dOut D' v = nplus v) ∧ (∀ v : V, dIn D' v = nminus v)

/-- **Lemma 3.4 of Kühn–Osthus** (`arXiv:1203.0659`): every robust
`(ν, τ)`-outexpander of minimum semidegree at least `α n` contains a sparse
approximate `ξ n`-factor which is still a robust `(ν', τ)`-outexpander. -/
def Lemma34Statement : Prop :=
  ∀ α τ ν ξ ν' : ℝ, 0 < α → α < 1 → 0 < τ → τ < 1 → 0 < ν → ν ≤ τ →
    4 * τ ≤ α →
    0 < ξ → ξ ≤ 3 * ν ^ 2 / 64 →
    0 < ν' → ν' ≤ ξ ^ 2 * ν / 1000 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
    (∀ v : V, α * (n : ℝ) ≤ (dOut D v : ℝ) ∧ α * (n : ℝ) ≤ (dIn D v : ℝ)) →
  ∃ D' : Finset (V × V), D' ⊆ D ∧
    IsApproxFactor D' ξ n ∧
    IsRobustOutExpander ν' τ D'

/-- Every finite graph whose vertex degrees are all even has an orientation
with `d⁺(v) = d⁻(v) = deg(v) / 2` for every vertex `v`.  This is the elementary
cycle-decomposition form of the step for which the paper invokes Petersen's
2-factor theorem (Theorem 3.5); it is all that is needed to orient the leftover
graph `H = G \ E(G*)` in the proof of Lemma 3.6. -/
def EvenGraphOrientStatement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V], ∀ H : Finset (Finset V),
    (∀ e ∈ H, e.card = 2) → (∀ v : V, 2 ∣ finsetDeg H v) →
    ∃ D : Finset (V × V), IsOrientation H D ∧
      ∀ v : V, dOut D v = finsetDeg H v / 2 ∧ dIn D v = finsetDeg H v / 2

/-- Assembly of `OrientationLemmaStatement` from Lemmas 3.1, 3.2, 3.3, 3.4 and
the even-graph orientation step, following the proof of Lemma 3.6 in Section 3.1
of Kühn–Osthus (`arXiv:1203.0659`). -/
def OrientationAssemblyStatement : Prop :=
  Lemma31Statement →
  Lemma32Statement →
  Lemma33Statement →
  (Lemma32Statement → Lemma33Statement → Lemma34Statement) →
  EvenGraphOrientStatement →
  OrientationLemmaStatement

end ErdosFaberLovasz.Specs.Thm39OrientAux
