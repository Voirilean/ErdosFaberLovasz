import Mathlib
import ErdosFaberLovasz.Specs.Thm39Aux

/-!
# Digraph ingredients for Theorem 3.9 (Kühn–Osthus)

Shared contracts for the split of `EXT11_S9_C96_T95_REG_T39` — Theorem 3.9 of
Kang–Kelly–Kühn–Methuku–Osthus, i.e. Theorem 1.2 of Kühn–Osthus,
*Hamilton decompositions of regular expanders: applications*
(`arXiv:1203.0659`) — into

* `DirectedKOStatement`: Theorem 1.1 of Kühn–Osthus, the directed version
  (every sufficiently large `r`-regular robust `(ν, τ)`-outexpander digraph of
  linear degree has a Hamilton decomposition into directed Hamilton cycles);
* `OrientationLemmaStatement`: Lemma 3.6 of Kühn–Osthus (the edges of every
  sufficiently large even-regular robust expander of linear degree can be
  oriented so that the resulting digraph is `r / 2`-regular and still a robust
  outexpander).

These two statements together give `ErdosFaberLovasz.Specs.Thm39Aux.Thm39Statement`
exactly as in the proof of Theorem 1.2 in Section 3.1 of Kühn–Osthus.
-/

namespace ErdosFaberLovasz.Specs.Thm39Orientation

open scoped BigOperators
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Thm39Aux

section DigraphDefinitions

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Out-degree of `v` in the arc set `D`. -/
def dOut (D : Finset (V × V)) (v : V) : ℕ := (D.filter (fun a => a.1 = v)).card

/-- In-degree of `v` in the arc set `D`. -/
def dIn (D : Finset (V × V)) (v : V) : ℕ := (D.filter (fun a => a.2 = v)).card

/-- Set of in-neighbours of `v`. -/
def inNbrs (D : Finset (V × V)) (v : V) : Finset V := Finset.univ.filter (fun u => (u, v) ∈ D)

/-- `ν`-robust outneighbourhood of `S`: all vertices with at least `ν n` in-neighbours in `S`. -/
noncomputable def robustOutNbrs (ν : ℝ) (D : Finset (V × V)) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ν * (Fintype.card V : ℝ) ≤ ((inNbrs D x ∩ S).card : ℝ))

/-- `D` is a robust `(ν, τ)`-outexpander. -/
def IsRobustOutExpander (ν τ : ℝ) (D : Finset (V × V)) : Prop :=
  ν ≤ τ ∧ τ < 1 ∧
  ∀ S : Finset V,
    τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) →
    (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
    (S.card : ℝ) + ν * (Fintype.card V : ℝ) ≤ ((robustOutNbrs ν D S).card : ℝ)

/-- `D` has no loops. -/
def IsLooplessDigraph (D : Finset (V × V)) : Prop := ∀ a ∈ D, a.1 ≠ a.2

/-- `D` is `r`-regular: every vertex has out-degree and in-degree `r`. -/
def IsDigraphRegular (D : Finset (V × V)) (r : ℕ) : Prop :=
  ∀ v : V, dOut D v = r ∧ dIn D v = r

/-- `D` is an orientation of the graph `G`: every arc of `D` comes from an edge of `G`,
and every edge of `G` is oriented in exactly one direction. -/
def IsOrientation (G : Finset (Finset V)) (D : Finset (V × V)) : Prop :=
  (∀ a ∈ D, a.1 ≠ a.2 ∧ {a.1, a.2} ∈ G) ∧
  (∀ u v : V, {u, v} ∈ G → u ≠ v →
    (((u, v) ∈ D ∨ (v, u) ∈ D) ∧ ¬ ((u, v) ∈ D ∧ (v, u) ∈ D)))

/-- The `i`-th arc of the directed Hamilton cycle encoded by `f`. -/
def dirCycleEdge {n : ℕ} (hn : 0 < n) (f : Fin n ≃ V) (i : Fin n) : V × V :=
  (f i, f ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩)

/-- `C` is a directed Hamilton cycle of `D`. -/
def IsDirHamiltonCycle (D : Finset (V × V)) (C : Finset (V × V)) : Prop :=
  ∃ hn : 3 ≤ Fintype.card V,
    C ⊆ D ∧
    ∃ f : Fin (Fintype.card V) ≃ V,
      C = Finset.univ.image (dirCycleEdge (by omega : 0 < Fintype.card V) f)

/-- `D` has a Hamilton decomposition into `r` directed Hamilton cycles. -/
def HasDirHamiltonDecomposition (D : Finset (V × V)) (r : ℕ) : Prop :=
  ∃ C : Fin r → Finset (V × V),
    (∀ i, IsDirHamiltonCycle D (C i)) ∧
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
    Finset.univ.biUnion C = D

end DigraphDefinitions

/-- **Theorem 1.1 of Kühn–Osthus** (`arXiv:1203.0659`): the directed version of
Theorem 3.9.  Every sufficiently large `r`-regular robust `(ν, τ)`-outexpander
digraph with `r ≥ α n` has a Hamilton decomposition into directed Hamilton cycles. -/
def DirectedKOStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
    IsDigraphRegular D r →
    HasDirHamiltonDecomposition D r

/-- **Lemma 3.6 of Kühn–Osthus** (`arXiv:1203.0659`): the edges of every sufficiently
large even-regular robust `(ν, τ)`-expander of linear degree can be oriented so that
the resulting digraph is `r / 2`-regular and still a robust outexpander.
The parameter `τ0` bounds the robustness parameter `τ` from above (in the proof of
Theorem 1.2 one takes `τ0` to be the constant supplied by Theorem 1.1). -/
def OrientationLemmaStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ τ0 : ℝ, 0 < τ0 → τ0 < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ ≤ τ0 ∧ τ < 1 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ ν' : ℝ, 0 < ν' → ν' ≤ ν →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) →
  ∀ r : ℕ, Even r → α * (n : ℝ) ≤ (r : ℝ) →
    (∀ v : V, finsetDeg G v = r) →
    IsRobustExpander ν τ G →
  ∃ D : Finset (V × V), IsOrientation G D ∧ IsDigraphRegular D (r / 2) ∧
    IsRobustOutExpander ν' τ D

end ErdosFaberLovasz.Specs.Thm39Orientation
