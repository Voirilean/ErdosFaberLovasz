import Mathlib
import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Specs.PaperFramework

/-!
# Tools for Theorem 6.1 of Kang--Kelly--Kühn--Methuku--Osthus

This file records the formal statements of the auxiliary results from Sections 4--6
of the paper that are used in the proof of Theorem 6.1, together with the elementary
definitions (line-graph neighbourhoods, vertex degrees, linear orderings of the edge set,
bounded colourings and list colourings) in which those statements are phrased.
-/

namespace ErdosFaberLovasz.Specs.Thm61Tools

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open scoped BigOperators

section Basic

variable {V : Type} [DecidableEq V]

/-- The neighbourhood `N_H(e)` of an edge `e` in the line graph of `H`:
the edges of `H` distinct from `e` that intersect `e`. -/
def edgeNB (H : Finset (Finset V)) (e : Finset V) : Finset (Finset V) :=
  H.filter (fun f => f ≠ e ∧ (e ∩ f) ≠ ∅)

/-- The degree of a vertex `v` in the hypergraph `H`. -/
def vertexDegree (H : Finset (Finset V)) (v : V) : ℕ :=
  (H.filter (fun e => v ∈ e)).card

/-- The maximum vertex degree `Δ(H)` of the hypergraph `H`. -/
def maxDegree [Fintype V] (H : Finset (Finset V)) : ℕ :=
  Finset.univ.sup (fun v : V => vertexDegree H v)

/-- A family of pairwise disjoint edges. -/
def IsMatching (M : Finset (Finset V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e ∩ f = ∅

/-- A strict linear (total) ordering of the edge set `H`. -/
def IsLinearOrderOn (H : Finset (Finset V)) (r : Finset V → Finset V → Prop) : Prop :=
  (∀ e ∈ H, ¬ r e e) ∧
  (∀ e ∈ H, ∀ f ∈ H, ∀ g ∈ H, r e f → r f g → r e g) ∧
  (∀ e ∈ H, ∀ f ∈ H, e ≠ f → r e f ∨ r f e)

/-- The number `d^≼(e)` of neighbours of `e` in `H` that precede `e` in the
linear ordering `r`. -/
noncomputable def dPre (H : Finset (Finset V)) (r : Finset V → Finset V → Prop)
    (e : Finset V) : ℕ := by
  classical
  exact ((edgeNB H e).filter (fun f => r f e)).card

/-- Proper edge-colourings with an arbitrary colour type. -/
def IsProperColouringGen {C : Type} (S : Finset (Finset V))
    (φ : {e // e ∈ S} → C) : Prop :=
  ∀ e f : {e // e ∈ S}, e ≠ f → (e.1 ∩ f.1) ≠ ∅ → φ e ≠ φ f

/-- The number of edges of `S` receiving colour `c` under `φ`. -/
def classCardGen {C : Type} [DecidableEq C] (S : Finset (Finset V))
    (φ : {e // e ∈ S} → C) (c : C) : ℕ :=
  (Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c)).card

/-- The vertices covered by the colour class of `c` under `φ`. -/
def coverGen {C : Type} [DecidableEq C] (S : Finset (Finset V))
    (φ : {e // e ∈ S} → C) (c : C) : Finset V :=
  (Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c)).biUnion (fun e => e.1)

/-- An `α`-bounded proper edge-colouring (for an arbitrary colour type): every colour
is either used at most once, or its colour class covers at most `α n` vertices. -/
def IsAlphaBoundedGen {C : Type} [DecidableEq C] (α : ℝ) (n : ℕ)
    (S : Finset (Finset V)) (φ : {e // e ∈ S} → C) : Prop :=
  ∀ c : C, classCardGen S φ c ≤ 1 ∨ ((coverGen S φ c).card : ℝ) ≤ α * (n : ℝ)

/-- An `α`-bounded proper edge-colouring with colours in `Fin m`. -/
def IsAlphaBounded (α : ℝ) (n : ℕ) (S : Finset (Finset V)) {m : ℕ}
    (φ : {e // e ∈ S} → Fin m) : Prop :=
  ∀ c : Fin m, classCard S φ c ≤ 1 ∨ ((cover S φ c).card : ℝ) ≤ α * (n : ℝ)

/-- The chromatic index of `H` is at most the real number `x`: there is a proper
edge-colouring of `H` using `m ≤ x` colours. -/
def ColourIndexAtMost (S : Finset (Finset V)) (x : ℝ) : Prop :=
  ∃ m : ℕ, (m : ℝ) ≤ x ∧ ∃ φ : {e // e ∈ S} → Fin m, IsProperColouring S φ

/-- The chromatic index `χ'(H)` of the hypergraph `H`. -/
noncomputable def chromaticIndex (S : Finset (Finset V)) : ℕ :=
  sInf {m : ℕ | ∃ φ : {e // e ∈ S} → Fin m, IsProperColouring S φ}

/-- The real quantity `τ^(1/4)`. -/
noncomputable def fourthRoot (τ : ℝ) : ℝ := τ ^ (1 / 4 : ℝ)

end Basic

section Graph

/-- The number of edges of a graph `G` induced by the vertex set `s`. -/
noncomputable def graphInducedEdgeCount (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s : Finset V) : ℕ := by
  classical
  exact (G.induce (s : Set V)).edgeFinset.card

/-- The number `e(G[N(v)])` of edges inside the neighbourhood of `v`. -/
noncomputable def graphNeighbourEdges (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact graphInducedEdgeCount V G (G.neighborFinset v)

/-- The maximum degree `Δ(G)` of the graph `G`. -/
noncomputable def graphMaxDegree (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact Finset.univ.sup (fun v : V => G.degree v)

end Graph

/-- Theorem 4.6 of Kahn: list edge-colouring of linear hypergraphs of bounded maximum
degree and bounded edge size. -/
def KahnThm46 : Prop :=
  ∀ α : ℝ, 0 < α →
  ∀ r : ℕ, 2 ≤ r →
  ∃ D0 : ℕ, 1 ≤ D0 ∧
  ∀ D : ℕ, D0 ≤ D →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ H : Finset (Finset V), IsLinearHypergraph H →
  (∀ e ∈ H, e.card ≤ r) →
  maxDegree H ≤ D →
  ∀ C : Finset ℕ, (1 + α) * (D : ℝ) ≤ (C.card : ℝ) →
  ∀ forbid : {e // e ∈ H} → Finset ℕ,
    (∀ e, forbid e ⊆ C) →
    (∀ e, ((forbid e).card : ℝ) ≤ α * (D : ℝ) / 2) →
    ∃ φ : {e // e ∈ H} → ℕ,
      (∀ e, φ e ∈ C) ∧ (∀ e, φ e ∉ forbid e) ∧ IsProperColouringGen H φ

/-- Theorem 6.4 of Molloy and Reed: colouring graphs whose neighbourhoods are sparse. -/
def MolloyReedThm64 : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 →
  ∃ Δ0 : ℕ, 1 ≤ Δ0 ∧
  ∀ Δ : ℕ, Δ0 ≤ Δ →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ G : SimpleGraph V,
    graphMaxDegree V G ≤ Δ →
    (∀ v : V, ((graphNeighbourEdges V G v : ℕ) : ℝ) ≤
      (1 - ζ) * ((Nat.choose Δ 2 : ℕ) : ℝ)) →
    ∃ m : ℕ, (m : ℝ) ≤ (1 - ζ / Real.exp 6) * (Δ : ℝ) ∧ G.Colorable m

/-- Lemma 5.1: colouring FPP-extremal and larger edges, with every colour used at
most twice. -/
def Lemma51Statement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
  ∃ n0 : ℕ, 1 ≤ n0 ∧
  ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = n →
    ∀ H : Finset (Finset V), IsLinearHypergraph H →
    (∀ e ∈ H, (1 - δ) * Real.sqrt (n : ℝ) ≤ (e.card : ℝ)) →
    ∃ φ : {e // e ∈ H} → Fin n,
      IsProperColouring H φ ∧ ∀ c : Fin n, classCard H φ c ≤ 2

/-- Proposition 6.3: the double-counting inequalities controlling the number of
neighbours of an edge in two size classes. -/
def Prop63Statement : Prop :=
  ∀ α1 α2 τ : ℝ, 0 ≤ α1 → 0 ≤ α2 → 0 ≤ τ →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ H : Finset (Finset V), IsLinearHypergraph H →
  (∀ f ∈ H, (1 + α2) ≤ (f.card : ℝ)) →
  ∀ e ∈ H,
    ∀ F1 F2 : Finset (Finset V),
      F1 ⊆ edgeNB H e →
      (∀ f ∈ F1, (1 + α1) * (e.card : ℝ) ≤ (f.card : ℝ)) →
      F2 ⊆ edgeNB H e →
      (∀ f ∈ F2, (f.card : ℝ) < (1 + α1) * (e.card : ℝ) ∧
        (e.card : ℝ) / (1 + α2) ≤ (f.card : ℝ)) →
      (1 + α2) < (e.card : ℝ) →
      (((1 + α1) * (F1.card : ℝ) + (F2.card : ℝ) / (1 + α2)) ≤
          (Fintype.card V : ℝ) +
          (1 + α2) * (Fintype.card V : ℝ) / ((e.card : ℝ) - 1 - α2)) ∧
      ((1 - τ) * (Fintype.card V : ℝ) ≤ ((F1.card : ℝ) + (F2.card : ℝ)) →
        0 < α1 →
        (F1.card : ℝ) ≤
          (τ + (1 + α2) * (1 + α2 * (e.card : ℝ)) / ((e.card : ℝ) - 1 - α2)) *
            (Fintype.card V : ℝ) / α1)

/-- Lemma 6.2 (Reordering lemma). -/
def Lemma62Statement : Prop :=
  ∀ τ K : ℝ, 0 < τ → τ < 1 → 1 ≤ K →
    0 < 1 - τ - 7 * fourthRoot τ / K →
  ∃ r10 : ℕ, 1 ≤ r10 ∧
  ∀ r1 : ℕ, r10 ≤ r1 →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ H : Finset (Finset V), IsLinearHypergraph H →
  (∀ e ∈ H, r1 ≤ e.card) →
  ∃ r : Finset V → Finset V → Prop, IsLinearOrderOn H r ∧
    ((∀ e ∈ H, (dPre H r e : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ)) ∨
     ∃ W : Finset (Finset V), W ⊆ H ∧ W.Nonempty ∧
       (∀ e ∈ W, ∀ f ∈ W,
         (e.card : ℝ) ≤ (1 + 3 * fourthRoot τ * K ^ 4) * (f.card : ℝ)) ∧
       ((1 - τ - 7 * fourthRoot τ / K) ^ 2 / (1 + 3 * fourthRoot τ * K ^ 4) ≤
         volume (Fintype.card V) W) ∧
       ∃ eStar ∈ W,
         (∀ f ∈ W, f = eStar ∨ r f eStar) ∧
         (∀ f ∈ H, r eStar f → f ≠ eStar →
           (dPre H r f : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ)) ∧
         (∀ e ∈ H, ∀ f ∈ H, (f = e ∨ r f e) → (e = eStar ∨ r e eStar) →
           e.card ≤ f.card))

/-- Corollary 6.5: colouring nearly uniform linear hypergraphs with few colours. -/
def Cor65Statement : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ζ < 1 →
  ∃ α0 : ℝ, 0 < α0 ∧
  ∀ α : ℝ, 0 < α → α ≤ α0 →
  ∃ n0 r0 : ℕ, 1 ≤ n0 ∧ 1 ≤ r0 ∧
  ∀ n : ℕ, n0 ≤ n →
  ∀ r : ℕ, r0 ≤ r →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = n →
    ∀ H : Finset (Finset V), IsLinearHypergraph H →
    (∀ e ∈ H, (r : ℝ) ≤ (e.card : ℝ) ∧ (e.card : ℝ) ≤ (1 + α) * (r : ℝ)) →
    (r : ℝ) ≤ (1 - ζ) * Real.sqrt (n : ℝ) →
    ColourIndexAtMost H ((1 - ζ / 500) * (n : ℝ))

/-- Proposition 6.8: bounds on large colour classes and the existence of bounded
colourings. -/
def Prop68Statement : Prop :=
  ∀ α : ℝ, 0 < α →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ H : Finset (Finset V), IsLinearHypergraph H →
  ∀ r : ℕ, 1 ≤ r →
  (∀ e ∈ H, r + 1 ≤ e.card) →
  (∀ (t : ℕ) (M : Fin t → Finset (Finset V)),
      (∀ i, M i ⊆ H) →
      (∀ i, IsMatching (M i)) →
      (∀ i j : Fin t, i ≠ j → Disjoint (M i) (M j)) →
      (∀ i, α * (Fintype.card V : ℝ) ≤ (((M i).biUnion id).card : ℝ)) →
      (t : ℝ) ≤ (Fintype.card V : ℝ) / (α * (r : ℝ))) ∧
  (∃ m' : ℕ,
      (m' : ℝ) ≤ (chromaticIndex H : ℝ) +
        2 * (Fintype.card V : ℝ) / (α ^ 2 * (r : ℝ)) ∧
      ∃ φ' : {e // e ∈ H} → Fin m', IsProperColouring H φ' ∧
        IsAlphaBounded α (Fintype.card V) H φ')

/-- Proposition 6.9: greedy list colouring along a linear ordering of the edges. -/
def Prop69Statement : Prop :=
  ∀ α1 α2 : ℝ, 0 < α1 → α1 < 1 → 0 < α2 → α2 < 1 →
  ∃ r0 n0 : ℕ, 1 ≤ r0 ∧ 1 ≤ n0 ∧
  ∀ n : ℕ, n0 ≤ n →
  ∀ r : ℕ, r0 ≤ r →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = n →
    ∀ H : Finset (Finset V), IsLinearHypergraph H →
    (∀ e ∈ H, r ≤ e.card) →
    ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn H rho →
    ∀ lists : {e // e ∈ H} → Finset ℕ,
      (∀ e : {e // e ∈ H}, (dPre H rho e.1 : ℝ) + α1 * (n : ℝ) ≤ ((lists e).card : ℝ)) →
      ∃ φ : {e // e ∈ H} → ℕ,
        IsProperColouringGen H φ ∧ IsAlphaBoundedGen α2 n H φ ∧
        ∀ e : {e // e ∈ H}, φ e ∈ lists e

/-- Proposition 6.10: colouring the medium edges. -/
def Prop610Statement : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 →
  ∃ r10 : ℕ, 1 ≤ r10 ∧
  ∀ r1 : ℕ, r10 ≤ r1 →
  ∃ r00 : ℕ, 1 ≤ r00 ∧
  ∀ r0 : ℕ, r00 ≤ r0 →
  ∃ n0 : ℕ, 1 ≤ n0 ∧
  ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V = n →
    ∀ H : Finset (Finset V), IsLinearHypergraph H →
    (∀ e ∈ H, r1 ≤ e.card ∧ e.card ≤ r0) →
    ∃ m : ℕ, (m : ℝ) ≤ γ * (n : ℝ) ∧
      ∃ φ : {e // e ∈ H} → Fin m,
        IsProperColouring H φ ∧ IsAlphaBounded γ n H φ

/-- The proof of Theorem 6.1 from Lemma 5.1, the Reordering Lemma 6.2, Corollary 6.5
and Propositions 6.8, 6.9 and 6.10. -/
def Asm61Statement : Prop :=
  Lemma51Statement → Lemma62Statement → Cor65Statement → Prop68Statement →
    Prop69Statement → Prop610Statement → Chain P61

end ErdosFaberLovasz.Specs.Thm61Tools
