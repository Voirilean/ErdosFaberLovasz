import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux

/-!
# Section 5 interface for the Osthus--Staden assembly

This file isolates the interface between the two halves of Section 5 of
D. Osthus and K. Staden, *Approximate Hamilton decompositions of robustly
expanding regular digraphs* (arXiv:1206.2810):

* `ConstructStatement` (Sections 5.1--5.10): from the three kits and the
  additional tools of `Thm39DirApproxAsmAux`, for every admissible input
  digraph `D` (loopless, `r`-regular, robust `(ν, τ)`-outexpander, `r ≥ α n`)
  one obtains a `ReadyCert D r η`: a family of `r_p` edge-disjoint slices
  `G_i ⊆ D`, each admitting a decomposition into `κ` 1-factors, together with
  reserved sparse digraphs `H_{3,i}` which are superregular on the black
  cluster pairs and stable under deleting few arcs, and all the red-cluster
  conditions (Red0')--(Red7'), (B2'') of Section 5.10, with
  `r_p · κ ≥ (1 - η) r`.

* `MergeStatement` (Section 5.11): from a `ReadyCert`, repeatedly applying the
  general merging lemma `Lemma45GeneralStatement` to the black cluster pairs
  turns each 1-factor of each slice into a directed Hamilton cycle, giving
  `r_p · κ` edge-disjoint Hamilton cycles in `D`.

The auxiliary predicate `StableSuperregular` records the conclusion of
Claim 5.7 (removing at most `δ` arcs at every vertex from a superregular pair
preserves superregularity with the same error parameters; in the paper this
is Proposition 3.6(ii) applied to `H_{3,i}(E)`, which is
`(2 ε'^{1/12}, γ^2 β_1)`-superregular before the deletions).
-/

namespace ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux

section Basic

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The orbit of `i` under a permutation `σ` of `Fin k`. -/
noncomputable def permOrbit {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun j => ∃ t : ℕ, (σ ^ t) i = j)

/-- The subdigraph of `H` formed by the arcs from `A` to `B`. -/
def pairPart (H : Finset (V × V)) (A B : Finset V) : Finset (V × V) :=
  H.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B)

/-- Out-arcs of `x` into `B`. -/
def outTo (H : Finset (V × V)) (x : V) (B : Finset V) : ℕ :=
  (H.filter (fun a => a.1 = x ∧ a.2 ∈ B)).card

/-- In-arcs of `x` from `A`. -/
def inFrom (H : Finset (V × V)) (x : V) (A : Finset V) : ℕ :=
  (H.filter (fun a => a.2 = x ∧ a.1 ∈ A)).card

/-- Clusters of a cyclic cluster system containing the initial vertex of a red arc. -/
def redOutClusters {k : ℕ} (cl : Fin k → Finset V) (R : Finset (V × V)) :
    Finset (Fin k) :=
  Finset.univ.filter (fun i => ∃ a ∈ R, a.1 ∈ cl i)

/-- Clusters of a cyclic cluster system containing the final vertex of a red arc. -/
def redInClusters {k : ℕ} (cl : Fin k → Finset V) (R : Finset (V × V)) :
    Finset (Fin k) :=
  Finset.univ.filter (fun i => ∃ a ∈ R, a.2 ∈ cl i)

/-- `H` stays `(ε, d)`-superregular on the pair `(A, B)` after deleting at most
`δ` arcs at every vertex.  This is the conclusion of Claim 5.7 of Osthus--Staden
(via Proposition 3.6(ii)); it is the form in which the reserved sparse
digraphs `H_{3,i}(E)` are fed into Lemma 4.5 in Section 5.11. -/
def StableSuperregular (ε d : ℝ) (H : Finset (V × V)) (A B : Finset V) (δ : ℝ) : Prop :=
  ∀ H' : Finset (V × V), H' ⊆ H →
    (∀ v : V, ((H.filter (fun a => a ∉ H' ∧ (a.1 = v ∨ a.2 = v))).card : ℝ) ≤ δ) →
    IsSuperregular ε d H' A B

end Basic

/-- One slice `G_i^*` of Section 5.10 together with its `p`-clusters, its red
arcs, and the conditions (Red0')--(Red7'), (B2'') of Osthus--Staden. -/
structure ReadySlice {V : Type} [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (κ m p : ℕ) (redB dS epsS : ℝ) where
  /-- Number of `p`-clusters of the slice. -/
  k : ℕ
  hk3 : 3 ≤ k
  /-- The `p`-clusters. -/
  cl : Fin k → Finset V
  /-- The cluster 1-factor `F_i`, encoded as a fixed-point-free permutation. -/
  σ : Equiv.Perm (Fin k)
  hσ : ∀ i, σ i ≠ i
  hcard : ∀ i, (cl i).card = m
  hdisj : ∀ i j, i ≠ j → Disjoint (cl i) (cl j)
  /-- Every cycle of `F_i` has length at least `3` (needed for Lemma 4.5). -/
  hcyc : ∀ i, 3 ≤ (permOrbit σ i).card
  /-- The exceptional set `V_{0,i}`. -/
  exc : Finset V
  hcover : ∀ v : V, v ∈ exc ↔ ∀ i : Fin k, v ∉ cl i
  /-- The slice `G_i^*`. -/
  G : Finset (V × V)
  hGsub : G ⊆ D
  hGreg : IsDigraphRegular G κ
  /-- Decomposition of `G_i^*` into `κ` edge-disjoint 1-factors (Proposition 4.3). -/
  hGfac : ∃ f : Fin κ → Finset (V × V),
    (∀ j, IsOneFactor (f j)) ∧
    (∀ j j', j ≠ j' → Disjoint (f j) (f j')) ∧
    (∀ a, a ∈ G ↔ ∃ j, a ∈ f j)
  /-- The `i`-red arcs of `G_i^*`. -/
  R : Finset (V × V)
  hRsub : R ⊆ G
  /-- (Red2'): `V_{0,i}` is independent in `G_i^*`. -/
  hExcIndep : ∀ a ∈ G, a.1 ∈ exc → a.2 ∉ exc
  /-- Every non-red arc of `G_i^*` goes from a cluster to its successor cluster
  (used to see that `f[V, V^+]` is a perfect matching on black edges). -/
  hNonred : ∀ a ∈ G, a ∉ R → ∃ i : Fin k, a.1 ∈ cl i ∧ a.2 ∈ cl (σ i)
  /-- (Red1'): every exceptional vertex has red out-degree `κ`. -/
  hExcOut : ∀ x ∈ exc, (R.filter (fun a => a.1 = x)).card = κ
  /-- (Red1'): every exceptional vertex has red in-degree `κ`. -/
  hExcIn : ∀ x ∈ exc, (R.filter (fun a => a.2 = x)).card = κ
  /-- (Red3'): non-exceptional vertices have small red out-degree. -/
  hDegOut : ∀ y, y ∉ exc → ((R.filter (fun a => a.1 = y)).card : ℝ) ≤ redB
  /-- (Red3'): non-exceptional vertices have small red in-degree. -/
  hDegIn : ∀ y, y ∉ exc → ((R.filter (fun a => a.2 = y)).card : ℝ) ≤ redB
  /-- (Red6'): no cluster is both out-red and in-red. -/
  hRed6 : Disjoint (redOutClusters cl R) (redInClusters cl R)
  /-- (Red5'): out-red clusters are preceded by `p - 3` neutral clusters and
  followed by an in-red cluster. -/
  hRed5out : ∀ i : Fin k, i ∈ redOutClusters cl R →
    σ i ∈ redInClusters cl R ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ p - 3 →
        ((σ.symm ^ t) i) ∉ redOutClusters cl R ∪ redInClusters cl R
  /-- (Red5'): in-red clusters are followed by `p - 3` neutral clusters and
  preceded by an out-red cluster. -/
  hRed5in : ∀ i : Fin k, i ∈ redInClusters cl R →
    σ.symm i ∈ redOutClusters cl R ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ p - 3 →
        ((σ ^ t) i) ∉ redOutClusters cl R ∪ redInClusters cl R
  /-- (Red4'): for every red cluster, all incident red arcs touch a subset of
  at most half of the cluster (the single red `2p`-cluster). -/
  hRed4 : ∀ i : Fin k,
    (i ∈ redOutClusters cl R ∨ i ∈ redInClusters cl R) →
      ∃ W : Finset V, W ⊆ cl i ∧ (W.card : ℝ) ≤ (m : ℝ) / 2 ∧
        (∀ a ∈ R, a.1 ∈ cl i → a.1 ∈ W) ∧
        (∀ a ∈ R, a.2 ∈ cl i → a.2 ∈ W)
  /-- (Red0'): the sequence of cluster cycles joined by the bridge vertices. -/
  hRed0 : ∃ (ℓ : ℕ) (hℓ : 0 < ℓ) (c : Fin ℓ → Fin k) (x : Fin ℓ → V),
    Function.Injective x ∧ (∀ j, x j ∈ exc) ∧
    (∀ i : Fin k, ∃ j : Fin ℓ, i ∈ permOrbit σ (c j)) ∧
    (∀ j : Fin ℓ,
      outTo G (x j) ((permOrbit σ (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion cl) = κ ∧
      inFrom G (x j) ((permOrbit σ (c j)).biUnion cl) = κ)
  /-- (B2''): the `i`-red out-degree of a cluster equals the `i`-red in-degree
  of its successor. -/
  hBal : ∀ i : Fin k,
    (R.filter (fun a => a.1 ∈ cl i)).card = (R.filter (fun a => a.2 ∈ cl (σ i))).card

/-- A full "ready" certificate: the output of Sections 5.1--5.10 of
Osthus--Staden for a given input digraph `D` (an `r`-regular robust
`(ν, τ)`-outexpander of order `n` with `r ≥ α n`). -/
structure ReadyCert {V : Type} [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (r : ℕ) (η : ℝ) where
  /-- Number of slices. -/
  rp : ℕ
  /-- Number of 1-factors extracted from each slice. -/
  kap : ℕ
  hkap : 0 < kap
  /-- Common `p`-cluster size. -/
  m : ℕ
  hm0 : 3 ≤ m
  /-- The prime `p` of the `p`-cluster refinement (a prime `> 4` in the paper). -/
  p : ℕ
  hp5 : 5 ≤ p
  /-- Density of the `p`-cluster pairs. -/
  β₁ : ℝ
  hβ₁0 : 0 < β₁
  hβ₁1 : β₁ < 1
  /-- Upper bound on the red degree of non-exceptional vertices. -/
  redB : ℝ
  hredB : 0 < redB
  /-- Error parameter of the reserved sparse digraphs. -/
  epsS : ℝ
  heps0 : 0 < epsS
  heps1 : epsS < 1
  /-- Density of the reserved sparse digraphs. -/
  dS : ℝ
  hdS0 : 0 < dS
  hdS1 : dS < 1
  htele : 100 * epsS ≤ dS
  /-- The slices `G_1^*, …, G_{r_p}^*`. -/
  slices : Fin rp → ReadySlice D kap m p redB dS epsS
  /-- (Red7'): the slices are pairwise edge-disjoint. -/
  hdisjSlices : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).G (slices j).G
  /-- The reserved sparse digraphs `H_{3,i}` of Section 5.10. -/
  H3 : Fin rp → Finset (V × V)
  hH3sub : ∀ i, H3 i ⊆ D
  hH3disj : ∀ i j, Disjoint (H3 i) (slices j).G
  /-- Claim 5.7: on every black cluster pair the reserved digraph is
  `(ε*, γ² β₁)`-superregular and remains so after deleting at most
  `β₁ m / p` arcs at every vertex (the merging procedure of Section 5.11
  deletes at most `κ/(p-4) ≤ β₁ m / p` perfect matchings per pair). -/
  hH3sup : ∀ i : Fin rp, ∀ j : Fin (slices i).k,
    j ∉ redOutClusters (slices i).cl (slices i).R →
    (slices i).σ j ∉ redOutClusters (slices i).cl (slices i).R →
    j ∉ redInClusters (slices i).cl (slices i).R →
    (slices i).σ j ∉ redInClusters (slices i).cl (slices i).R →
    StableSuperregular epsS dS
      (pairPart (H3 i) ((slices i).cl j) ((slices i).cl ((slices i).σ j)))
      ((slices i).cl j) ((slices i).cl ((slices i).σ j))
      (β₁ * (m : ℝ) / (p : ℝ))
  /-- The count `r_p · κ ≥ (1 - η) r`. -/
  hcount : (1 - η) * (r : ℝ) ≤ ((rp * kap : ℕ) : ℝ)
  /-- `r_p · κ ≤ r` (counting arcs of the edge-disjoint slices). -/
  hcountle : rp * kap ≤ r

/-- The bundle of hypotheses available to the Section 5 assembly. -/
def S5Hyps : Prop :=
  RegularityKit → FlowKit → MergeKit →
  Lemma34Statement → (Lemma311Statement ∧ Lemma312Statement) →
  Lemma44Statement → ProbToolsStatement → Lemma45GeneralStatement

def ConstructStatement : Prop :=
  RegularityKit → FlowKit → MergeKit →
  Lemma34Statement → (Lemma311Statement ∧ Lemma312Statement) →
  Lemma44Statement → ProbToolsStatement → Lemma45GeneralStatement →
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D → IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
  Nonempty (ReadyCert D r η)

/-- **Section 5.11 of Osthus--Staden** (merging half of the Section 5
assembly): every `ReadyCert` yields `r_p · κ` edge-disjoint directed Hamilton
cycles in `D`. -/
def MergeStatement : Prop :=
  RegularityKit → FlowKit → MergeKit →
  Lemma34Statement → (Lemma311Statement ∧ Lemma312Statement) →
  Lemma44Statement → ProbToolsStatement → Lemma45GeneralStatement →
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ τ : ℝ, 0 < τ → τ < 1 →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D → IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
  ∀ c : ReadyCert D r η,
  ∃ k : ℕ, (1 - η) * (r : ℝ) ≤ (k : ℝ) ∧ k ≤ r ∧
    ∃ C : Fin k → Finset (V × V),
      (∀ i, IsDirHamiltonCycle D (C i)) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j))

end ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
