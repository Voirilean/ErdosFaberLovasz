import Mathlib
import ErdosFaberLovasz.Specs.Thm61Tools

/-!
# Auxiliary definitions and sub-lemma specifications for Molloy--Reed Theorem 6.4

This file defines the finite product probability space `V → Fin k`, certifiable
Lipschitz functions, the naive colouring retained-neighbour counters `Acount`/`Dcount`,
and the four independent sub-lemma statements used in the proof of
`ErdosFaberLovasz.Specs.Thm61Tools.MolloyReedThm64`.
-/

namespace ErdosFaberLovasz.Specs.Molloy64Tools

open ErdosFaberLovasz.Specs.Thm61Tools
open scoped BigOperators

section Defs

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Degree of a vertex in `G` (using classical decidability of adjacency). -/
noncomputable def graphDeg (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact G.degree v

/-- Uniform probability of an event on the product colouring space `V → Fin k`. -/
noncomputable def prob {k : ℕ} (P : (V → Fin k) → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (Fintype.card (V → Fin k) : ℝ)

/-- Expectation (mean) of a natural-valued random variable on `V → Fin k`. -/
noncomputable def mean {k : ℕ} (f : (V → Fin k) → ℕ) : ℝ :=
  (∑ σ : V → Fin k, (f σ : ℝ)) / (Fintype.card (V → Fin k) : ℝ)

/-- `f` is 1-Lipschitz with respect to single-coordinate updates. -/
def IsOneLipschitz {k : ℕ} (f : (V → Fin k) → ℕ) : Prop :=
  ∀ (σ : V → Fin k) (x : V) (c : Fin k), f σ ≤ f (Function.update σ x c) + 1

/-- `f` is `r`-certifiable. -/
def IsRCertifiable {k : ℕ} (r : ℕ) (f : (V → Fin k) → ℕ) : Prop :=
  ∀ (σ : V → Fin k) (s : ℕ), s ≤ f σ →
    ∃ S : Finset V, S.card ≤ r * s ∧
      ∀ σ' : V → Fin k, (∀ x ∈ S, σ' x = σ x) → s ≤ f σ'

/-- Retained neighbours of `v` under naive colouring `σ`: neighbours `u` of `v`
having no neighbour `z` with `σ z = σ u`. -/
noncomputable def retainedNeighbours (G : SimpleGraph V) (k : ℕ)
    (σ : V → Fin k) (v : V) : Finset V := by
  classical
  exact (G.neighborFinset v).filter (fun u => ∀ z ∈ G.neighborFinset u, σ z ≠ σ u)

/-- Number of colours appearing on at least two retained neighbours of `v`. -/
noncomputable def repeatedRetainedColours (G : SimpleGraph V) (k : ℕ)
    (σ : V → Fin k) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun c : Fin k =>
    2 ≤ ((retainedNeighbours G k σ v).filter (fun u => σ u = c)).card)).card

/-- Number of non-edges inside the neighbourhood of `v`. -/
noncomputable def nonEdgeCountInNB (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (G.neighborFinset v).card.choose 2 - graphNeighbourEdges V G v

/-- Colours assigned to at least one non-edge in `N_G(v)`. -/
noncomputable def Aset (G : SimpleGraph V) (k : ℕ)
    (σ : V → Fin k) (v : V) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun c : Fin k =>
    ∃ u ∈ G.neighborFinset v, ∃ w ∈ G.neighborFinset v,
      u ≠ w ∧ ¬ G.Adj u w ∧ σ u = c ∧ σ w = c)

/-- Colours in `Aset` that suffer a conflict at some neighbour of `v`. -/
noncomputable def Dset (G : SimpleGraph V) (k : ℕ)
    (σ : V → Fin k) (v : V) : Finset (Fin k) := by
  classical
  exact (Aset G k σ v).filter (fun c : Fin k =>
    ∃ u ∈ G.neighborFinset v, σ u = c ∧ ∃ z ∈ G.neighborFinset u, σ z = c)

noncomputable def Acount (G : SimpleGraph V) (k : ℕ) (σ : V → Fin k) (v : V) : ℕ :=
  (Aset G k σ v).card

noncomputable def Dcount (G : SimpleGraph V) (k : ℕ) (σ : V → Fin k) (v : V) : ℕ :=
  (Dset G k σ v).card

end Defs

/-- Sub-card 1: peeling, induced-subgraph degree/neighbourhood bounds, and greedy extension. -/
def PeelAndExtStatement : Prop :=
  (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : ℕ),
    (∀ S : Finset V,
      (∀ w : {v : V // v ∈ S}, m ≤ graphDeg (G.induce (S : Set V)) w) →
      (G.induce (S : Set V)).Colorable m) →
    G.Colorable m) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
    graphMaxDegree {v : V // v ∈ S} (G.induce (S : Set V)) ≤ graphMaxDegree V G ∧
    ∀ w : {v : V // v ∈ S},
      graphNeighbourEdges {v : V // v ∈ S} (G.induce (S : Set V)) w ≤
        graphNeighbourEdges V G w.1) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m k Δ : ℕ),
    k ≤ m →
    graphMaxDegree V G ≤ Δ →
    (∃ σ : V → Fin k, ∀ v : V, Δ - m + 1 ≤ repeatedRetainedColours G k σ v) →
    G.Colorable m)

/-- Sub-card 2: expectation lower bound for `Acount - Dcount`. -/
def ExpectLowerBoundStatement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k Δ : ℕ),
    1 ≤ k →
    graphMaxDegree V G ≤ Δ →
    ∀ v : V,
      ((nonEdgeCountInNB G v : ℝ) / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ (3 * Δ) ≤
        mean (fun σ => Acount G k σ v) - mean (fun σ => Dcount G k σ v)

/-- Sub-card 3: Talagrand's inequality for 1-Lipschitz, r-certifiable functions on `V → Fin k`. -/
def TalagrandStatement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ},
    1 ≤ k → 1 ≤ r →
    ∀ f : (V → Fin k) → ℕ,
      IsOneLipschitz f →
      IsRCertifiable r f →
      ∀ t : ℝ,
        30 * (Real.sqrt ((r : ℝ) * mean f) + (r : ℝ)) ≤ t →
        prob (fun σ => t ≤ |(f σ : ℝ) - mean f|) ≤
          4 * Real.exp (- t ^ 2 / (32 * (r : ℝ) * (mean f + t)))

/-- Sub-card 4: Symmetric Lovász Local Lemma on `V → Fin k`. -/
def SymmetricLLLStatement : Prop :=
  ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] {k : ℕ},
    1 ≤ k →
    ∀ (S : I → Finset V) (E : I → (V → Fin k) → Prop) (p : ℝ) (d : ℕ),
      0 ≤ p →
      (∀ i : I, ∀ σ τ : V → Fin k, (∀ x ∈ S i, σ x = τ x) → (E i σ ↔ E i τ)) →
      (∀ i : I, prob (E i) ≤ p) →
      (∀ i : I, (Finset.univ.filter (fun j : I => j ≠ i ∧ ¬ Disjoint (S i) (S j))).card ≤ d) →
      Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1 →
      ∃ σ : V → Fin k, ∀ i : I, ¬ E i σ

end ErdosFaberLovasz.Specs.Molloy64Tools
