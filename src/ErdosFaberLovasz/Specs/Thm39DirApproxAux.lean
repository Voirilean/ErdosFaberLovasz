import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux

/-!
# Auxiliary statements for the Osthus–Staden approximate decomposition theorem

This file isolates the components of the proof of the approximate Hamilton
decomposition theorem of D. Osthus and K. Staden, *Approximate Hamilton
decompositions of robustly expanding regular digraphs* (arXiv:1206.2810),
Theorem 1.1, which is quoted as Theorem 1.3 in D. Kühn and D. Osthus,
*Hamilton decompositions of regular expanders: a proof of Kelly's conjecture
for large tournaments* (arXiv:1202.6219).

Notation and digraph notions are those of `ErdosFaberLovasz.Specs.Thm39Orientation`
and `ErdosFaberLovasz.Specs.Thm39DirAux`. The paper's auxiliary statements are
grouped into three kits:

* `RegularityKit`: the regularity tools of Section 3 (Lemmas 3.3, 3.5,
  Proposition 3.6, Lemmas 3.7, 3.8, 3.9, 3.10);
* `FlowKit`: the almost regular spanning subgraph / 1-factor tools of Section 4.1–4.2
  (Lemmas 4.1, 4.2 and Proposition 4.3);
* `MergeKit`: the merging tools of Sections 4.4–4.3 (Lemma 4.5 and Theorem 4.6).

`ApproxAssemblyStatement` asserts that the three kits suffice to prove
`ApproxKOStatement` following Section 5 of the paper.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirApproxAux

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux

section BasicDefinitions

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Number of arcs of `D` from `A` to `B`. -/
def pairArcCard (D : Finset (V × V)) (A B : Finset V) : ℕ :=
  (D.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B)).card

/-- Density of the pair `(A, B)` in `D`, i.e. the number of arcs from `A` to `B`
divided by `|A| |B|`. -/
noncomputable def pairDensity (D : Finset (V × V)) (A B : Finset V) : ℝ :=
  (pairArcCard D A B : ℝ) / ((A.card : ℝ) * (B.card : ℝ))

/-- The pair `(A, B)_D` is `ε`-regular. -/
def IsEpsRegular (ε : ℝ) (D : Finset (V × V)) (A B : Finset V) : Prop :=
  ∀ X Y : Finset V, X ⊆ A → Y ⊆ B →
    ε * (A.card : ℝ) ≤ (X.card : ℝ) →
    ε * (B.card : ℝ) ≤ (Y.card : ℝ) →
    |pairDensity D A B - pairDensity D X Y| ≤ ε

/-- The pair `(A, B)_D` is `(ε, d)`-regular. -/
def IsEpsDRegular (ε d : ℝ) (D : Finset (V × V)) (A B : Finset V) : Prop :=
  IsEpsRegular ε D A B ∧ |pairDensity D A B - d| ≤ ε

/-- The pair `(A, B)_D` is `(ε, d)`-superregular. -/
def IsSuperregular (ε d : ℝ) (D : Finset (V × V)) (A B : Finset V) : Prop :=
  IsEpsDRegular ε d D A B ∧
  (∀ a ∈ A, |(pairArcCard D {a} B : ℝ) - d * (B.card : ℝ)| ≤ ε * (B.card : ℝ)) ∧
  (∀ b ∈ B, |(pairArcCard D A {b} : ℝ) - d * (A.card : ℝ)| ≤ ε * (A.card : ℝ))

/-- A 1-factor of a digraph: a 1-regular loopless spanning subdigraph. -/
def IsOneFactor (F : Finset (V × V)) : Prop :=
  IsDigraphRegular F 1 ∧ IsLooplessDigraph F

/-- A perfect matching between two vertex classes `A` and `B`. -/
def IsPerfectMatchingBetween (F : Finset (V × V)) (A B : Finset V) : Prop :=
  (∀ a ∈ A, ∃! b ∈ B, (a, b) ∈ F) ∧
  (∀ b ∈ B, ∃! a ∈ A, (a, b) ∈ F)

/-- A multiplicity function encoding a multidigraph on `V`. -/
abbrev MultiDigraph (V : Type) := V → V → ℕ

/-- Outdegree in a multidigraph. -/
def mdOut (Q : MultiDigraph V) (x : V) : ℕ := ∑ y : V, Q x y

/-- Indegree in a multidigraph. -/
def mdIn (Q : MultiDigraph V) (x : V) : ℕ := ∑ y : V, Q y x

/-- Sub-multidigraph relation. -/
def IsSubMulti (Q' Q : MultiDigraph V) : Prop := ∀ x y : V, Q' x y ≤ Q x y

/-- A 1-factor of a multidigraph. -/
def IsMultiOneFactor (Q' Q : MultiDigraph V) : Prop :=
  IsSubMulti Q' Q ∧ (∀ x : V, mdOut Q' x = 1 ∧ mdIn Q' x = 1)

/-- A partition of `V` into an exceptional set and `L` clusters of equal size `m`,
encoded by a colour map into `Option (Fin L)` (`none` = exceptional). -/
structure EqualPartition (V : Type) [Fintype V] [DecidableEq V] (L m : ℕ) where
  color : V → Option (Fin L)
  hcard : ∀ i : Fin L, (Finset.univ.filter (fun v => color v = some i)).card = m

namespace EqualPartition

variable {V : Type} [Fintype V] [DecidableEq V] {L m : ℕ} (P : EqualPartition V L m)

/-- The exceptional set of the partition. -/
def exc : Finset V := Finset.univ.filter (fun v => P.color v = none)

/-- The `i`-th cluster of the partition. -/
def cl (i : Fin L) : Finset V := Finset.univ.filter (fun v => P.color v = some i)

end EqualPartition

/-- The upper reduced digraph `R'` on the cluster set: `i → j` if `i ≠ j`, the pair
`(V_i, V_j)` is `ε`-regular in `G'` and has density at least `d'`. -/
noncomputable def reducedHighGraph (ε d' : ℝ) {L m : ℕ} (P : EqualPartition V L m)
    (G' : Finset (V × V)) : Finset (Fin L × Fin L) := by
  classical
  exact Finset.univ.filter (fun p =>
    p.1 ≠ p.2 ∧ IsEpsRegular ε G' (P.cl p.1) (P.cl p.2) ∧
      d' ≤ pairDensity G' (P.cl p.1) (P.cl p.2))

/-- The cyclic successor on `Fin k`. -/
def cycSucc {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩

/-- Cyclic distance from `a` to `b` in `Fin k`. -/
def cycDist (k : ℕ) (a b : Fin k) : ℕ := (b.1 + k - a.1) % k

/-- The `r`-fold blow-up of a digraph `G` on `V`, with vertex set `V × Fin r`. -/
def blowUp (G : Finset (V × V)) (r : ℕ) :
    Finset ((V × Fin r) × (V × Fin r)) :=
  Finset.univ.filter (fun p => (p.1.1, p.2.1) ∈ G)

/-- The clusters `Vc` form a cyclic partition of `V` into `k` clusters of size `m`. -/
def IsCyclicClusterCover (k m : ℕ) (Vc : Fin k → Finset V) : Prop :=
  (∀ i, (Vc i).card = m) ∧
  (∀ i j, i ≠ j → Disjoint (Vc i) (Vc j)) ∧
  (∀ v : V, ∃ i, v ∈ Vc i)

/-- There is a path in `F` from a vertex of `A` to a vertex of `B` all of whose
arcs wind around the cluster cycle `Vc`. -/
def HasWindingPath {k : ℕ} (hk : 0 < k) (Vc : Fin k → Finset V)
    (F : Finset (V × V)) (A B : Finset V) : Prop :=
  ∃ u ∈ A, ∃ v ∈ B,
    Relation.ReflTransGen
      (fun x y => (x, y) ∈ F ∧ ∃ l : Fin k, x ∈ Vc l ∧ y ∈ Vc (cycSucc hk l)) u v

/-- `ε ^ (1/12)`, the regularity error in Lemma 3.7. -/
noncomputable def eps12 (ε : ℝ) : ℝ := Real.rpow ε ((1 : ℝ) / 12)

end BasicDefinitions

/-! ## Section 3 of Osthus–Staden: regularity tools -/

/-- **Lemma 3.3 of Osthus–Staden** (degree form of the diregularity lemma). -/
def Lemma33Statement : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ M' : ℕ, 1 ≤ M' →
  ∃ M n0 : ℕ, 3 ≤ n0 ∧ M' ≤ M ∧
  ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
  ∃ (L : ℕ) (m : ℕ) (P : EqualPartition V L m) (G' : Finset (V × V)),
    M' ≤ L ∧ L ≤ M ∧
    (P.exc.card : ℝ) ≤ ε * (n : ℝ) ∧
    G' ⊆ D ∧
    (∀ v : V,
      (dOut D v : ℝ) - (d + ε) * (n : ℝ) < (dOut G' v : ℝ) ∧
      (dIn D v : ℝ) - (d + ε) * (n : ℝ) < (dIn G' v : ℝ)) ∧
    (∀ i : Fin L, ∀ a ∈ G', a.1 ∈ P.cl i → a.2 ∈ P.cl i → False) ∧
    (∀ i j : Fin L, i ≠ j →
      IsEpsRegular ε G' (P.cl i) (P.cl j) ∧
      (pairDensity G' (P.cl i) (P.cl j) = 0 ∨
        d ≤ pairDensity G' (P.cl i) (P.cl j)))

/-- **Lemma 3.5 of Osthus–Staden**: the upper reduced digraph of `G` is a robust
`(ν / 4, 3 τ)`-outexpander. -/
def Lemma35Statement : Prop :=
  ∀ ε d d' ν τ : ℝ,
    0 < ε → ε < 1 → 0 < d → d ≤ d' → d' ≤ ν → ν ≤ τ → 12 * τ ≤ 1 →
    20 * d' ≤ ν → 200 * ε ≤ ν ^ 2 → 100 * ε ≤ d →
  ∃ M0 : ℕ, 1 ≤ M0 ∧ ∀ M' : ℕ, M0 ≤ M' →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (L m : ℕ) (P : EqualPartition V L m) (G' G : Finset (V × V)),
    M' ≤ L →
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
    IsRobustOutExpander ν τ G →
      IsRobustOutExpander (ν / 4) (3 * τ) (reducedHighGraph ε d' P G')

/-- **Proposition 3.6 of Osthus–Staden**: deleting few vertices and edges from a
regular or superregular pair preserves regularity/superregularity with error
`2 √d'`. -/
def Proposition36Statement : Prop :=
  ∀ ε d d' : ℝ, 0 < ε → 0 < d' → ε ≤ d' → d' ≤ d → d < 1 →
  ∃ m0 : ℕ, 3 ≤ m0 ∧ ∀ m : ℕ, m0 ≤ m →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ (A B A' B' : Finset V) (D D' : Finset (V × V)),
    A.card = m → B.card = m → Disjoint A B →
    A' ⊆ A → B' ⊆ B →
    ((A \ A').card : ℝ) ≤ d' * (m : ℝ) →
    ((B \ B').card : ℝ) ≤ d' * (m : ℝ) →
    D' ⊆ D →
    (∀ a ∈ D, a.1 ∈ A ∧ a.2 ∈ B) →
    (∀ x : V,
      ((D.filter (fun p => (p.1 = x ∨ p.2 = x) ∧ p ∉ D')).card : ℝ) ≤
        d' * (m : ℝ)) →
    (IsEpsDRegular ε d D A B →
      IsEpsDRegular (2 * Real.sqrt d') d D' A' B') ∧
    (IsSuperregular ε d D A B →
      IsSuperregular (2 * Real.sqrt d') d D' A' B')

/-- **Lemma 3.7 of Osthus–Staden**: a regular (superregular) pair can be split
into `K` edge-disjoint spanning `(ε^{1/12}, γ_k)`-(super)regular subgraphs. -/
def Lemma37Statement : Prop :=
  ∀ ε d : ℝ, 0 < ε → ε < 1 → 0 < d → d ≤ 1 →
  ∀ K : ℕ, 1 ≤ K → ∀ γ : Fin K → ℝ,
    (∀ k, 0 < γ k) → (∑ k : Fin K, γ k) ≤ d →
    (∀ k, γ k ≤ 1) →
    (∀ k, 100 * eps12 ε ≤ γ k) →
  ∃ m0 : ℕ, 3 ≤ m0 ∧ ∀ m : ℕ, m0 ≤ m →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ (X Y : Finset V), X.card = m → Y.card = m → Disjoint X Y →
  ∀ G : Finset (V × V), (∀ a ∈ G, a.1 ∈ X ∧ a.2 ∈ Y) →
    (IsEpsDRegular ε d G X Y →
      ∃ J : Fin K → Finset (V × V),
        (∀ k, J k ⊆ G) ∧
        (∀ k l, k ≠ l → Disjoint (J k) (J l)) ∧
        (∀ k, IsEpsDRegular (eps12 ε) (γ k) (J k) X Y) ∧
        (∀ x ∈ X, |(pairArcCard G {x} Y : ℝ) - d * (m : ℝ)| ≤ ε * (m : ℝ) →
          ∀ k, |(pairArcCard (J k) {x} Y : ℝ) - γ k * (m : ℝ)| ≤
            eps12 ε * (m : ℝ))) ∧
    (IsSuperregular ε d G X Y →
      ∃ J : Fin K → Finset (V × V),
        (∀ k, J k ⊆ G) ∧
        (∀ k l, k ≠ l → Disjoint (J k) (J l)) ∧
        (∀ k, IsSuperregular (eps12 ε) (γ k) (J k) X Y))

/-- **Lemma 3.8 of Osthus–Staden**: a cyclic chain of `(ε, γ)`-regular pairs
contains a slightly smaller cyclic chain of `(4ε, γ)`-superregular pairs. -/
def Lemma38Statement : Prop :=
  ∀ ε γ : ℝ, 0 < ε → ε ≤ γ → γ ≤ 1 →
  ∀ (k m : ℕ) (hk : 0 < k), 1 ≤ m →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ (D : Finset (V × V)) (Vc : Fin k → Finset V),
    (∀ i : Fin k, (Vc i).card = m) →
    (∀ i j : Fin k, i ≠ j → Disjoint (Vc i) (Vc j)) →
    (∀ i : Fin k, IsEpsDRegular ε γ D (Vc i) (Vc (cycSucc hk i))) →
    ∃ (mp : ℕ) (V' : Fin k → Finset V) (D' : Finset (V × V)),
      (1 - 2 * ε) * (m : ℝ) ≤ (mp : ℝ) ∧ (mp : ℝ) ≤ m ∧
      (∀ i, V' i ⊆ Vc i) ∧
      (∀ i, (V' i).card = mp) ∧
      D' ⊆ D ∧
      (∀ i : Fin k, IsSuperregular (4 * ε) γ D' (V' i) (V' (cycSucc hk i)))

/-- **Lemma 3.9 of Osthus–Staden**: an `(ε, d₁)`-regular pair contains a subgraph
of maximum degree at most `d₀ m` and average degree at least `d₀ m / 8`. -/
def Lemma39Statement : Prop :=
  ∀ ε d0 d1 : ℝ, 0 < ε → 0 < d0 → d0 ≤ d1 → d1 ≤ 1 →
    100 * ε ≤ d0 →
  ∃ m0 : ℕ, 3 ≤ m0 ∧ ∀ m : ℕ, m0 ≤ m →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ (A B : Finset V) (D : Finset (V × V)),
    A.card = m → B.card = m → Disjoint A B →
    (∀ a ∈ D, a.1 ∈ A ∧ a.2 ∈ B) →
    IsEpsDRegular ε d1 D A B →
    ∃ H : Finset (V × V), H ⊆ D ∧
      (∀ v : V, (dOut H v : ℝ) ≤ d0 * (m : ℝ) ∧
                (dIn H v : ℝ) ≤ d0 * (m : ℝ)) ∧
      (pairArcCard H A B : ℝ) ≥ d0 * (m : ℝ) * (m : ℝ) / 8

/-- **Lemma 3.10 of Osthus–Staden**: the blow-up of a robust outexpander is again
a robust outexpander, with expansion parameter `ν³` and robustness `2τ`. -/
def Lemma310Statement : Prop :=
  ∀ r : ℕ, 3 ≤ r →
  ∀ ν τ : ℝ, 0 < ν → 3 * ν ≤ τ → 6 * τ ≤ 1 →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ G : Finset (V × V), IsLooplessDigraph G →
    IsRobustOutExpander ν τ G →
    (∀ x : V, ∀ i : Fin r,
      dOut (blowUp G r) (x, i) = r * dOut G x ∧
      dIn (blowUp G r) (x, i) = r * dIn G x) ∧
    IsRobustOutExpander (ν ^ 3) (2 * τ) (blowUp G r)

/-! ## Section 4.1–4.2 of Osthus–Staden: almost regular subgraphs and 1-factors -/

/-- **Lemma 4.1 of Osthus–Staden**: a robust outexpander contains a spanning
sub-multidigraph of a given almost regular multidegree sequence. -/
def Lemma41Statement : Prop :=
  ∀ α τ ν ε ρ : ℝ, ∀ q : ℕ,
    1 ≤ q →
    0 < α → α < 1 → 0 < ν → ν ≤ τ → 100 * τ ≤ α →
    0 < ε → ε < 1 → 100 * ε ≤ ν ^ 2 →
    0 < ρ → ρ ≤ (q : ℝ) * ν ^ 2 / 3 →
    ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ (G : Finset (V × V)), IsLooplessDigraph G →
      IsRobustOutExpander ν τ G →
      (∀ v : V, α * (n : ℝ) ≤ (dOut G v : ℝ) ∧
                α * (n : ℝ) ≤ (dIn G v : ℝ)) →
    ∀ (Q : MultiDigraph V),
      (∀ x y : V, (x, y) ∈ G → q ≤ Q x y) →
    ∀ (nplus nminus : V → ℕ),
      (∀ x : V, (1 - ε) * (ρ * (n : ℝ)) ≤ (nplus x : ℝ) ∧
                (nplus x : ℝ) ≤ (1 + ε) * (ρ * (n : ℝ))) →
      (∀ x : V, (1 - ε) * (ρ * (n : ℝ)) ≤ (nminus x : ℝ) ∧
                (nminus x : ℝ) ≤ (1 + ε) * (ρ * (n : ℝ))) →
      (∑ x : V, nplus x = ∑ x : V, nminus x) →
    ∃ Q' : MultiDigraph V,
      IsSubMulti Q' Q ∧
      (∀ x : V, mdOut Q' x = nplus x) ∧
      (∀ x : V, mdIn Q' x = nminus x)

/-- **Lemma 4.2 of Osthus–Staden**: a superregular pair contains a spanning
bipartite subgraph with prescribed degrees close to `(1 - α) β n`. -/
def Lemma42Statement : Prop :=
  ∀ ε β α' α : ℝ,
    0 < ε → ε < 1 → 0 < β → β < 1 → 0 < α' → α' < 1 → 0 < α → α < 1 →
    100 * ε ≤ β → 100 * β ≤ α' → 100 * α' ≤ α →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ (A B : Finset V) (D : Finset (V × V)),
    A.card = n → B.card = n → Disjoint A B →
    (∀ a ∈ D, a.1 ∈ A ∧ a.2 ∈ B) →
    IsSuperregular ε (β + ε) D A B →
  ∀ (κ : ℕ), |(κ : ℝ) - (1 - α) * β * (n : ℝ)| ≤ 1 →
  ∀ (mplus : A → ℕ) (mminus : B → ℕ),
    (∀ a : A, (mplus a : ℝ) ≤ α' * β * (n : ℝ)) →
    (∀ b : B, (mminus b : ℝ) ≤ α' * β * (n : ℝ)) →
    (∑ a : A, mplus a = ∑ b : B, mminus b) →
    ∃ H : Finset (V × V), H ⊆ D ∧
      (∀ a : A, dOut H (a : V) = κ - mplus a) ∧
      (∀ b : B, dIn H (b : V) = κ - mminus b)

/-- **Proposition 4.3 of Osthus–Staden**: every `r`-regular multidigraph
decomposes into `r` edge-disjoint 1-factors (via Hall's theorem). -/
def Proposition43Statement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ (Q : MultiDigraph V) (r : ℕ),
    (∀ x : V, mdOut Q x = r ∧ mdIn Q x = r) →
    ∃ F : Fin r → MultiDigraph V,
      (∀ i, IsMultiOneFactor (F i) Q) ∧
      (∀ i j : Fin r, i ≠ j → ∀ x y : V, F i x y = 0 ∨ F j x y = 0) ∧
      (∀ x y : V, Q x y = ∑ i : Fin r, F i x y)

/-! ## Section 4.3–4.4 of Osthus–Staden: merging 1-factors and Hamilton cycles -/

/-- **Lemma 4.5 of Osthus–Staden**: a 1-factor whose edges wind around a blown-up
cycle can be merged into a single Hamilton cycle by replacing the matchings on a
set `J` of cluster edges by matchings from a superregular auxiliary digraph. -/
def Lemma45Statement : Prop :=
  ∀ ε d : ℝ, 0 < ε → ε < 1 → 0 < d → d < 1 → 100 * ε ≤ d →
  ∃ m0 : ℕ, 3 ≤ m0 ∧ ∀ m : ℕ, m0 ≤ m →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ (k : ℕ) (hk : 0 < k) (_hk3 : 3 ≤ k) (Vc : Fin k → Finset V),
    IsCyclicClusterCover k m Vc →
  ∀ (J : Finset (Fin k)) (G F : Finset (V × V)),
    (∀ i ∈ J, IsSuperregular ε d G (Vc i) (Vc (cycSucc hk i))) →
    IsOneFactor F →
    (∀ i ∈ J, IsPerfectMatchingBetween F (Vc i) (Vc (cycSucc hk i))) →
    (∀ v : V, ∃ u : V,
      Relation.ReflTransGen (fun x y => (x, y) ∈ F) v u ∧
        ∃ i ∈ J, u ∈ Vc i) →
    (∀ i j : Fin k, i ∈ J → j ∈ J →
      (∀ l : Fin k,
        cycDist k (cycSucc hk i) l < cycDist k (cycSucc hk i) j → l ∉ J) →
      HasWindingPath hk Vc F (Vc (cycSucc hk i)) (Vc j)) →
    ∃ C : Finset (V × V),
      IsDirHamiltonCycle (F ∪ G) C ∧
      C ⊆ F ∪ G ∧
      (∀ a ∈ C,
        (∃ i ∈ J, a.1 ∈ Vc i ∧ a.2 ∈ Vc (cycSucc hk i)) ∨ a ∈ F) ∧
      (∀ i ∈ J,
        IsPerfectMatchingBetween
          (C.filter (fun a => a.1 ∈ Vc i ∧ a.2 ∈ Vc (cycSucc hk i)))
          (Vc i) (Vc (cycSucc hk i))) ∧
      (∀ i ∈ J, ∀ a ∈ C, a.1 ∈ Vc i → a.2 ∈ Vc (cycSucc hk i) → a ∈ G)

/-- **Theorem 4.6 of Osthus–Staden** (from Kühn–Osthus–Treglown): a robust
outexpander of linear minimum semidegree contains a directed Hamilton cycle. -/
def Theorem46Statement : Prop :=
  ∀ α ν τ : ℝ, 0 < α → α < 1 → 0 < ν → ν ≤ τ → 100 * τ ≤ α →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ G : Finset (V × V), IsLooplessDigraph G →
    IsRobustOutExpander ν τ G →
    (∀ v : V, α * (n : ℝ) ≤ (dOut G v : ℝ) ∧
              α * (n : ℝ) ≤ (dIn G v : ℝ)) →
    ∃ C : Finset (V × V), IsDirHamiltonCycle G C

/-! ## Bundles and the assembly statement -/

/-- The regularity tools of Section 3 of Osthus–Staden. -/
def RegularityKit : Prop :=
  Lemma33Statement ∧ Lemma35Statement ∧ Proposition36Statement ∧
    Lemma37Statement ∧ Lemma38Statement ∧ Lemma39Statement ∧ Lemma310Statement

/-- The almost regular subgraph and 1-factor tools of Section 4.1–4.2. -/
def FlowKit : Prop :=
  Lemma41Statement ∧ Lemma42Statement ∧ Proposition43Statement

/-- The Hamilton cycle and merging tools of Section 4.3–4.4. -/
def MergeKit : Prop :=
  Lemma45Statement ∧ Theorem46Statement

/-- **Assembly of Theorem 1.1 of Osthus–Staden**: the auxiliary statements of
Sections 3 and 4 imply the approximate Hamilton decomposition theorem
`ApproxKOStatement` of Kühn–Osthus, following Section 5 of arXiv:1206.2810. -/
def ApproxAssemblyStatement : Prop :=
  RegularityKit → FlowKit → MergeKit → ApproxKOStatement

end ErdosFaberLovasz.Specs.Thm39DirApproxAux
