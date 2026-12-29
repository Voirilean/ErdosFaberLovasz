import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-!
# Auxiliary interfaces for the Section 5 assembly of Osthus--Staden

This file collects the technical statements used in the Section 5 assembly of
D. Osthus and K. Staden, *Approximate Hamilton decompositions of robustly
expanding regular digraphs* (arXiv:1206.2810, Theorem 1.1), beyond the three
kits `RegularityKit`, `FlowKit`, `MergeKit` of
`ErdosFaberLovasz.Specs.Thm39DirApproxAux`:

* `Lemma34Statement`: the degree bounds on the reduced digraph and reduced
  multidigraph obtained from the diregularity lemma (Lemma 3.4);
* `Lemma311Statement`, `Lemma312Statement`: existence of uniform refinements
  and transfer of close partitions (Lemmas 3.11 and 3.12);
* `Lemma44Statement`: unwinding of blown-up cycles (Lemma 4.4);
* `ProbToolsStatement`: the finite Chernoff bounds and their derandomisation
  (Proposition 3.1 and Theorem 3.2);
* `Lemma45GeneralStatement`: the general merging lemma for 1-factors in
  blown-up cycles (Lemma 4.5 of Osthus--Staden), where the cluster cycle need
  only contain `Vc` inside its vertex set; this is the form actually applied in
  Section 5.11 (the kit `MergeKit` records the special case of clusters
  covering all vertices).

`ApproxAssemblyStatement` is then assembled from these tools in the card
`EXT11_S9_C96_T95_REG_T39_DIR_APPROX_ASM`.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

section BasicAux

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The subdigraph of `D` consisting of the arcs from `A` to `B`. -/
def pairSub (D : Finset (V × V)) (A B : Finset V) : Finset (V × V) :=
  D.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B)

/-- Out-arcs of `x` into `A`. -/
def outCardInto (D : Finset (V × V)) (x : V) (A : Finset V) : ℕ :=
  (D.filter (fun a => a.1 = x ∧ a.2 ∈ A)).card

/-- In-arcs of `x` from `A`. -/
def inCardInto (D : Finset (V × V)) (x : V) (A : Finset V) : ℕ :=
  (D.filter (fun a => a.2 = x ∧ a.1 ∈ A)).card

/-- The reduced multidigraph on the clusters of `P`, with multiplicity
`⌊ density / β ⌋` on pairs which are `ε`-regular and have density at least
`δ`. -/
noncomputable def reducedMultiOf (ε β δ : ℝ) {L m : ℕ}
    (P : EqualPartition V L m) (G' : Finset (V × V)) : MultiDigraph (Fin L) := by
  classical
  exact fun i j =>
    if i ≠ j ∧ IsEpsRegular ε G' (P.cl i) (P.cl j) ∧
        δ ≤ pairDensity G' (P.cl i) (P.cl j) then
      Nat.floor (pairDensity G' (P.cl i) (P.cl j) / β)
    else 0

end BasicAux

/-- **Lemma 3.4 of Osthus--Staden** (degree bounds on the reduced digraph `R'`
and reduced multidigraphs `R'(β)` and `R(β)`): if `G` has minimum semidegree
at least `c1 n` and maximum semidegree at most `c2 n`, and `G'`, `P` are the
output of the diregularity lemma, then the reduced digraph of pairs of density
at least `d'` has minimum semidegree at least `(c1 - 3 d') L`; the associated
multidigraphs have minimum outdegree and indegree at least `(c1 - 4 d') L / β` (and
`(c1 - 4 d) L / β` for `R(β)`), and maximum outdegree and indegree at most
`(c2 + 2 ε) L / β`. -/
def Lemma34Statement : Prop :=
  ∀ ε β d d' c1 c2 : ℝ,
    0 < ε → ε < 1 → 0 < β → β < 1 → 0 < d → d ≤ d' → d' < 1 →
    0 < c1 → c1 ≤ c2 → c2 < 1 →
    ε ≤ β → β ≤ d → d' ≤ c1 / 4 → c2 + 2 * ε ≤ 1 →
  ∃ M0 n0 : ℕ, 1 ≤ M0 ∧ 3 ≤ n0 ∧
  ∀ M' : ℕ, M0 ≤ M' →
  ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (L m : ℕ) (P : EqualPartition V L m) (G G' : Finset (V × V)),
    M' ≤ L →
    (P.exc.card : ℝ) ≤ ε * (n : ℝ) →
    G' ⊆ G →
    (∀ v : V,
      c1 * (n : ℝ) ≤ (dOut G v : ℝ) ∧ c1 * (n : ℝ) ≤ (dIn G v : ℝ)) →
    (∀ v : V,
      (dOut G v : ℝ) ≤ c2 * (n : ℝ) ∧ (dIn G v : ℝ) ≤ c2 * (n : ℝ)) →
    (∀ v : V,
      (dOut G v : ℝ) - (d + ε) * (n : ℝ) < (dOut G' v : ℝ) ∧
      (dIn G v : ℝ) - (d + ε) * (n : ℝ) < (dIn G' v : ℝ)) →
    (∀ i : Fin L, ∀ a ∈ G', a.1 ∈ P.cl i → a.2 ∈ P.cl i → False) →
    (∀ i j : Fin L, i ≠ j →
      IsEpsRegular ε G' (P.cl i) (P.cl j) ∧
        (pairDensity G' (P.cl i) (P.cl j) = 0 ∨
          d ≤ pairDensity G' (P.cl i) (P.cl j))) →
    (∀ i : Fin L,
      (c1 - 3 * d') * (L : ℝ) ≤
        (dOut (reducedHighGraph ε d' P G') i : ℝ) ∧
      (c1 - 3 * d') * (L : ℝ) ≤
        (dIn (reducedHighGraph ε d' P G') i : ℝ)) ∧
    (∀ i : Fin L,
      (c1 - 4 * d') * ((L : ℝ) / β) ≤
        (mdOut (reducedMultiOf ε β d' P G') i : ℝ) ∧
      (c1 - 4 * d') * ((L : ℝ) / β) ≤
        (mdIn (reducedMultiOf ε β d' P G') i : ℝ)) ∧
    (∀ i : Fin L,
      (mdOut (reducedMultiOf ε β d' P G') i : ℝ) ≤
        (c2 + 2 * ε) * ((L : ℝ) / β) ∧
      (mdIn (reducedMultiOf ε β d' P G') i : ℝ) ≤
        (c2 + 2 * ε) * ((L : ℝ) / β)) ∧
    (∀ i : Fin L,
      (c1 - 4 * d) * ((L : ℝ) / β) ≤
        (mdOut (reducedMultiOf ε β d P G') i : ℝ) ∧
      (c1 - 4 * d) * ((L : ℝ) / β) ≤
        (mdIn (reducedMultiOf ε β d P G') i : ℝ)) ∧
    (∀ i : Fin L,
      (mdOut (reducedMultiOf ε β d P G') i : ℝ) ≤
        (c2 + 2 * ε) * ((L : ℝ) / β) ∧
      (mdIn (reducedMultiOf ε β d P G') i : ℝ) ≤
        (c2 + 2 * ε) * ((L : ℝ) / β))

section Refinements

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `P'` is an `ℓ`-refinement of `P`: same exceptional set, and each cluster of
`P` is split into exactly `ℓ` clusters of `P'` of equal size `m'`, with
`m = ℓ * m'`. -/
def IsRefinement (ℓ : ℕ) {L L' m m' : ℕ}
    (P : EqualPartition V L m) (P' : EqualPartition V L' m') : Prop :=
  P'.exc = P.exc ∧ L' = L * ℓ ∧ m = ℓ * m' ∧
  (∀ i' : Fin L', ∃ i : Fin L, P'.cl i' ⊆ P.cl i) ∧
  (∀ i : Fin L,
    (Finset.univ.filter (fun i' : Fin L' => P'.cl i' ⊆ P.cl i)).card = ℓ)

/-- The uniform refinement condition `(URef)` of Osthus--Staden for a single
digraph `H`. -/
def IsUniformRef (H : Finset (V × V)) (ε : ℝ) (ℓ : ℕ) {L L' m m' : ℕ}
    (P : EqualPartition V L m) (P' : EqualPartition V L' m') : Prop :=
  ∀ x : V, ∀ (i : Fin L) (i' : Fin L'), P'.cl i' ⊆ P.cl i →
    (ε * ((P.cl i).card : ℝ) ≤ (outCardInto H x (P.cl i) : ℝ) →
      |(outCardInto H x (P'.cl i') : ℝ) -
          (outCardInto H x (P.cl i) : ℝ) / (ℓ : ℝ)| ≤
        ε * ((outCardInto H x (P.cl i) : ℝ) / (ℓ : ℝ))) ∧
    (ε * ((P.cl i).card : ℝ) ≤ (inCardInto H x (P.cl i) : ℝ) →
      |(inCardInto H x (P'.cl i') : ℝ) -
          (inCardInto H x (P.cl i) : ℝ) / (ℓ : ℝ)| ≤
        ε * ((inCardInto H x (P.cl i) : ℝ) / (ℓ : ℝ)))

/-- `P'` is an `ε`-uniform `ℓ`-refinement of `P` with respect to a family
`Gs : Fin t → Finset (V × V)` of digraphs. -/
def IsUniformRefinementFamily (ε : ℝ) (ℓ t : ℕ)
    {L L' m m' : ℕ}
    (P : EqualPartition V L m) (P' : EqualPartition V L' m')
    (Gs : Fin t → Finset (V × V)) : Prop :=
  IsRefinement ℓ P P' ∧
  ∀ j : Fin t, IsUniformRef (Gs j) ε ℓ P P'

/-- **Lemma 3.11 of Osthus--Staden**: existence of an `ε`-uniform
`ℓ`-refinement with respect to a finite family of digraphs, and preservation
of (super)regularity of pairs under uniform refinements. -/
def Lemma311Statement : Prop :=
  ∀ (ε ε' d : ℝ) (ℓ t : ℕ),
    0 < ε → ε < 1 → 0 < ε' → ε' < 1 → 0 ≤ d → d ≤ 1 →
    1 ≤ ℓ → ε ≤ ε' →
  ∃ m0 k0 : ℕ, 3 ≤ m0 ∧ 1 ≤ k0 ∧
  ∀ k m : ℕ, k0 ≤ k → m0 ≤ m →
  ℓ ∣ m →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V ≤ 2 * k * m →
  ∀ (P : EqualPartition V k m) (Gs : Fin t → Finset (V × V)),
    ∃ P' : EqualPartition V (k * ℓ) (m / ℓ),
      IsUniformRefinementFamily ε ℓ t P P' Gs ∧
      (∀ (j : Fin t) (i w : Fin k) (i' w' : Fin (k * ℓ)),
        P'.cl i' ⊆ P.cl i → P'.cl w' ⊆ P.cl w →
        (IsSuperregular ε d (Gs j) (P.cl i) (P.cl w) →
          IsSuperregular ε' d (Gs j) (P'.cl i') (P'.cl w')) ∧
        (IsEpsDRegular ε d (Gs j) (P.cl i) (P.cl w) →
          IsEpsDRegular ε' d (Gs j) (P'.cl i') (P'.cl w')))

/-- `P` and `R` are `ε`-close: the exceptional set of `R` is almost contained
in that of `P`, every cluster of `R` is almost contained in a cluster of `P`,
and the cluster sizes differ by at most `2 ε m'`. -/
def IsEpsClose (ε : ℝ) {L L' m m' : ℕ}
    (P : EqualPartition V L m) (R : EqualPartition V L' m') : Prop :=
  m' ≤ m ∧
  ((m : ℝ) - (m' : ℝ)) ≤ 2 * ε * (m' : ℝ) ∧
  (1 - ε) * (R.exc.card : ℝ) ≤ ((P.exc ∩ R.exc).card : ℝ) ∧
  ∀ i' : Fin L', ∃ i : Fin L,
    (1 - ε) * (m' : ℝ) ≤ ((R.cl i' ∩ P.cl i).card : ℝ)

/-- **Lemma 3.12 of Osthus--Staden**: an `ε'`-uniform `ℓ`-refinement of `R`
which is `ε'`-close to `P'` exists whenever `R` is `ε2`-close to `P` and `P'`
is an `ε1`-uniform `ℓ`-refinement of `P`. -/
def Lemma312Statement : Prop :=
  ∀ (ε1 ε2 ε' d : ℝ) (ℓ : ℕ),
    0 < ε1 → ε1 < 1 → 0 < ε2 → ε2 < 1 → 0 < ε' → ε' < 1 →
    ε1 ≤ ε' → ε2 ≤ ε' → 0 ≤ d → d ≤ 1 → 1 ≤ ℓ →
  ∃ m0 k0 : ℕ, 3 ≤ m0 ∧ 1 ≤ k0 ∧
  ∀ k m m' k' : ℕ, k0 ≤ k → m0 ≤ m →
  ℓ ∣ m → ℓ ∣ m' →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V ≤ 2 * k * m →
  ∀ (G : Finset (V × V))
    (P : EqualPartition V k m) (P' : EqualPartition V (k * ℓ) (m / ℓ))
    (R : EqualPartition V k' m'),
    IsUniformRefinementFamily ε1 ℓ 1 P P' (fun _ => G) →
    IsEpsClose ε2 P R →
    ∃ R' : EqualPartition V (k' * ℓ) (m' / ℓ),
      IsUniformRefinementFamily ε' ℓ 1 R R' (fun _ => G) ∧
      IsEpsClose ε' P' R'

end Refinements


/-! ## Unwinding cycles (Lemma 4.4) -/

section Unwinding

/-- The `p`-fold blow-up of the directed cycle on `Fin n` (successor
`cycSucc`): arcs from `(j, i)` to `(j + 1 mod n, i')` for all `i i'`. -/
noncomputable def cycleBlowUp (n p : ℕ) (hn : 0 < n) :
    Finset ((Fin n × Fin p) × (Fin n × Fin p)) := by
  classical
  exact Finset.univ.filter (fun a => a.2.1 = cycSucc hn a.1.1)

/-- Cyclic distance on `Fin N`. -/
def cycDistFin (N : ℕ) (a b : Fin N) : ℕ := (b.1 + N - a.1) % N

end Unwinding

/-- **Lemma 4.4 of Osthus--Staden** (unwinding a blown-up cycle): for a prime
`p > 2` and `n ≥ 3`, the `p`-fold blow-up of the `n`-cycle admits a
`(p - 1)`-unwinding into edge-disjoint directed Hamilton cycles such that on
each cycle the vertices `x_i^1, ..., x_i^n` have pairwise cyclic distance at
least `p` when `p` is coprime to `n`, and `x_i^1, ..., x_i^{n-2}` do when `p`
is not coprime to `n`. -/
def Lemma44Statement : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → 2 < p → ∀ (hn3 : 3 ≤ n),
  ∃ C : Fin (p - 1) → Finset ((Fin n × Fin p) × (Fin n × Fin p)),
    (∀ d : Fin (p - 1),
      IsDirHamiltonCycle (cycleBlowUp n p (lt_of_lt_of_le (by decide) hn3)) (C d)) ∧
    (∀ d e : Fin (p - 1), d ≠ e → Disjoint (C d) (C e)) ∧
    (∀ d : Fin (p - 1),
      ∃ (f : Fin (Fintype.card (Fin n × Fin p)) ≃ (Fin n × Fin p))
          (hcard : 0 < Fintype.card (Fin n × Fin p)),
        C d = Finset.univ.image (dirCycleEdge hcard f) ∧
        (Nat.Coprime p n →
          ∀ (i : Fin p) (j j' : ℕ) (hj : j < n) (hj' : j' < n), j ≠ j' →
            p ≤ cycDistFin (Fintype.card (Fin n × Fin p))
                  (f.symm ((⟨j, hj⟩, i))) (f.symm ((⟨j', hj'⟩, i))) ∧
            p ≤ cycDistFin (Fintype.card (Fin n × Fin p))
                  (f.symm ((⟨j', hj'⟩, i))) (f.symm ((⟨j, hj⟩, i)))) ∧
        (¬ Nat.Coprime p n →
          ∀ (i : Fin p) (j j' : ℕ) (hj : j < n - 2) (hj' : j' < n - 2), j ≠ j' →
            p ≤ cycDistFin (Fintype.card (Fin n × Fin p))
                  (f.symm ((⟨j, lt_of_lt_of_le hj (by omega)⟩, i))) (f.symm ((⟨j', lt_of_lt_of_le hj' (by omega)⟩, i))) ∧
            p ≤ cycDistFin (Fintype.card (Fin n × Fin p))
                  (f.symm ((⟨j', lt_of_lt_of_le hj' (by omega)⟩, i))) (f.symm ((⟨j, lt_of_lt_of_le hj (by omega)⟩, i)))))

/-! ## Finite Chernoff bounds and derandomisation (Proposition 3.1, Theorem 3.2) -/

section ProbTools

/-- Weight of a `Bool`-vector under the product Bernoulli(`p`) measure. -/
noncomputable def bernWeight {α : Type*} [Fintype α] (p : ℝ) (ω : α → Bool) : ℝ :=
  ∏ a : α, if ω a = true then p else 1 - p

/-- Total Bernoulli(`p`) mass of the configurations satisfying `P`. -/
noncomputable def bernEvent {α : Type*} [Fintype α] (p : ℝ)
    (P : (α → Bool) → Prop) : ℝ := by
  classical
  exact ∑ ω : α → Bool, if P ω then bernWeight p ω else 0

/-- Number of coordinates equal to `true`. -/
def onesCard {α : Type*} [Fintype α] (ω : α → Bool) : ℕ :=
  (Finset.univ.filter (fun a => ω a = true)).card

/-- **Proposition 3.1 of Osthus--Staden**: the Chernoff bound for the binomial
distribution on a finite product space. -/
def ChernoffStatement : Prop :=
  ∀ {α : Type} [Fintype α] (p δ : ℝ),
    0 ≤ p → p ≤ 1 → 0 < δ → δ < 1 →
    bernEvent p (fun ω : α → Bool =>
        (1 + δ) * (p * (Fintype.card α : ℝ)) ≤ (onesCard ω : ℝ)) ≤
      Real.exp (-(δ ^ 2 / 3) * (p * (Fintype.card α : ℝ))) ∧
    bernEvent p (fun ω : α → Bool =>
        (onesCard ω : ℝ) ≤ (1 - δ) * (p * (Fintype.card α : ℝ))) ≤
      Real.exp (-(δ ^ 2 / 3) * (p * (Fintype.card α : ℝ)))

/-- **Theorem 3.2 of Osthus--Staden** (method of conditional probabilities):
for independent Bernoulli variables `X_j` with parameter `p` and linear forms
`φ_i = ∑_j w_{ij} X_j`, if the sum of the one-sided Chernoff bounds is at most
`1/2`, then there is a `0/1`-assignment avoiding all the chosen bad events. -/
def DerandStatement : Prop :=
  ∀ (N m : ℕ) (p : ℝ) (β : Fin m → ℝ) (dir : Fin m → Bool)
    (w : Fin m → Fin N → Bool),
    0 ≤ p → p ≤ 1 →
    (∀ i : Fin m, 0 < β i ∧ β i < 1) →
    (∑ i : Fin m,
      Real.exp (-((β i) ^ 2 / 3) *
        (p * ((Finset.univ.filter (fun j : Fin N => w i j = true)).card : ℝ)))) ≤
      1 / 2 →
    ∃ x : Fin N → Bool,
      ∀ i : Fin m,
        let W : ℝ :=
          p * ((Finset.univ.filter (fun j : Fin N => w i j = true)).card : ℝ)
        let φ : ℝ :=
          ((Finset.univ.filter (fun j : Fin N => w i j = true ∧ x j = true)).card : ℝ)
        (dir i = true ∧ φ < (1 + β i) * W) ∨
        (dir i = false ∧ (1 - β i) * W < φ)

/-- The finite Chernoff bounds together with their derandomisation. -/
def ProbToolsStatement : Prop :=
  ChernoffStatement ∧ DerandStatement

end ProbTools

/-! ## General merging of 1-factors in blown-up cycles (Lemma 4.5) -/

section MergeGeneral

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The vertex support of a digraph, i.e. the vertices incident to at least one
arc. -/
noncomputable def incidentVerts (F : Finset (V × V)) : Finset V := by
  classical
  exact Finset.univ.filter (fun v =>
    (∃ w : V, (v, w) ∈ F) ∨ (∃ w : V, (w, v) ∈ F))

/-- `F` is 1-regular on its vertex support (a 1-factor on the vertex set of the
digraph `F`, in the sense of the paper). -/
def IsOneFactorOnSupport (F : Finset (V × V)) : Prop :=
  IsLooplessDigraph F ∧
  ∀ v ∈ incidentVerts F, dOut F v = 1 ∧ dIn F v = 1

/-- `C` is a directed Hamilton cycle on the vertex subset `U ⊆ V` inside the
digraph `D`. -/
def IsDirHamiltonCycleOn (D C : Finset (V × V)) (U : Finset V) : Prop :=
  ∃ hU : 3 ≤ U.card,
    C ⊆ D ∧
    ∃ f : Fin U.card → V,
      Function.Injective f ∧
      Finset.univ.image f = U ∧
      C = Finset.univ.image
        (fun i : Fin U.card =>
          (f i, f ⟨(i.1 + 1) % U.card, Nat.mod_lt _ (by omega)⟩))

end MergeGeneral

/-- **Lemma 4.5 of Osthus--Staden**, general form: the clusters `Vc` are only
required to be pairwise disjoint of equal size (they need not cover the vertex
support of `F`), and `F` is 1-regular on its vertex support. This is the form
applied in Section 5.11 with the exceptional vertices of a slice outside the
clusters; the kit `MergeKit` records the special case where the clusters cover
all vertices (`IsCyclicClusterCover`). -/
def Lemma45GeneralStatement : Prop :=
  ∀ (ε d : ℝ),
    0 < ε → ε < 1 → 0 < d → d < 1 → 100 * ε ≤ d →
  ∃ m0 : ℕ, 3 ≤ m0 ∧ ∀ m : ℕ, m0 ≤ m →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ (k : ℕ) (hk : 0 < k) (_hk3 : 3 ≤ k) (Vc : Fin k → Finset V),
    (∀ i : Fin k, (Vc i).card = m) →
    (∀ i j : Fin k, i ≠ j → Disjoint (Vc i) (Vc j)) →
  ∀ (J : Finset (Fin k)) (G F : Finset (V × V)),
    (∀ i ∈ J, IsSuperregular ε d G (Vc i) (Vc (cycSucc hk i))) →
    IsOneFactorOnSupport F →
    (∀ i ∈ J, IsPerfectMatchingBetween F (Vc i) (Vc (cycSucc hk i))) →
    (∀ v ∈ incidentVerts F, ∃ u : V,
      Relation.ReflTransGen (fun x y => (x, y) ∈ F) v u ∧
        ∃ i ∈ J, u ∈ Vc i) →
    (∀ i j : Fin k, i ∈ J → j ∈ J →
      (∀ l : Fin k,
        cycDist k (cycSucc hk i) l < cycDist k (cycSucc hk i) j → l ∉ J) →
      HasWindingPath hk Vc F (Vc (cycSucc hk i)) (Vc j)) →
    ∃ C : Finset (V × V),
      IsDirHamiltonCycleOn (F ∪ G) C (incidentVerts F) ∧
      C ⊆ F ∪ G ∧
      (∀ a ∈ C,
        (∃ i ∈ J, a.1 ∈ Vc i ∧ a.2 ∈ Vc (cycSucc hk i)) ∨ a ∈ F) ∧
      (∀ i ∈ J,
        IsPerfectMatchingBetween
          (C.filter (fun a => a.1 ∈ Vc i ∧ a.2 ∈ Vc (cycSucc hk i)))
          (Vc i) (Vc (cycSucc hk i))) ∧
      (∀ i ∈ J, ∀ a ∈ C, a.1 ∈ Vc i → a.2 ∈ Vc (cycSucc hk i) → a ∈ G)

/-- The main Section 5 assembly claim, given the three kits of
`Thm39DirApproxAux` together with the additional technical tools of Osthus--
Staden (Lemmas 3.4, 3.11, 3.12, 4.4, 4.5 general form, and the finite
Chernoff/derandomisation tools). -/
def Section5CoreStatement : Prop :=
  RegularityKit → FlowKit → MergeKit →
  Lemma34Statement → (Lemma311Statement ∧ Lemma312Statement) →
  Lemma44Statement → ProbToolsStatement → Lemma45GeneralStatement →
  ApproxKOStatement

end ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
