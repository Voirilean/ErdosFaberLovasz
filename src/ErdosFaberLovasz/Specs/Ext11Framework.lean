import Mathlib
import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Specs.PaperFramework

/-!
# Shared framework for Sections 7–11 of Kang–Kelly–Kühn–Methuku–Osthus (2023)

Definitions and theorem bundles splitting `EXT11` into five independent flat proof cards:
* `EXT11_S7`: Section 7 (vertex absorption: Lemmas 7.7, 7.8, 7.12, 7.13)
* `EXT11_S8`: Section 8 (colouring non-reserved small edges: Lemmas 8.2, 8.3)
* `EXT11_S9`: Section 9 + Theorem 4.5 (Vizing's theorem, Lemma 9.2, Corollary 9.6)
* `EXT11_S10`: Section 10 (reservoirs & regularisation: Prop 10.3, Lemmas 10.4, 10.6)
* `EXT11_S11`: Section 11 (Steps 1–10 assembling `Chain P11`)
-/

namespace ErdosFaberLovasz.Specs.Ext11Framework

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework

section Primitives

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A multi-hypergraph `M : Multiset (Finset V)` is linear if every edge of size ≥ 2 has
multiplicity at most 1 and distinct edges intersect in at most 1 vertex. -/
def IsLinearMultiHypergraph (M : Multiset (Finset V)) : Prop :=
  (∀ e ∈ M, 2 ≤ e.card → M.count e ≤ 1) ∧
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f → (e ∩ f).card ≤ 1)

/-- Degree of vertex `w` in a multi-hypergraph `M`. -/
def multiDeg (M : Multiset (Finset V)) (w : V) : ℕ :=
  (M.filter (fun e => w ∈ e)).card

/-- Degree of vertex `w` in a simple hypergraph `H`. -/
def finsetDeg (H : Finset (Finset V)) (w : V) : ℕ :=
  (H.filter (fun e => w ∈ e)).card

/-- The 2-graph `G = H^{(2)}` of size-2 edges of `H`. -/
def graphPart (H : Finset (Finset V)) : Finset (Finset V) :=
  H.filter (fun e => e.card = 2)

/-- The 2-graph `G = M^{(2)}` of size-2 edges of a multi-hypergraph `M`. -/
def multiGraphPart (M : Multiset (Finset V)) : Finset (Finset V) :=
  (M.filter (fun e => e.card = 2)).toFinset

/-- High-degree vertex set `V_{(1-ε)+}(G) = {v : d_G(v) ≥ (1 - ε) n}`. -/
noncomputable def highDegVerts (G : Finset (Finset V)) (ε : ℝ) (n : ℕ) : Finset V :=
  by
    classical
    exact Finset.univ.filter (fun v => (1 - ε) * (n : ℝ) ≤ (finsetDeg G v : ℝ))

/-- Vertices of exact degree `d` in `H`, e.g. `V^{(n-1)}(H)` and `V^{(n-2)}(H)`. -/
def degEqVerts (H : Finset (Finset V)) (d : ℕ) : Finset V :=
  Finset.univ.filter (fun v => finsetDeg H v = d)

/-- Spanning subgraph `G'` of `G` consisting of edges incident to `U`. -/
def incidentSubgraph (G : Finset (Finset V)) (U : Finset V) : Finset (Finset V) :=
  G.filter (fun e => (e ∩ U).Nonempty)

/-- Neighbourhood `N_G(v)` of `v` in a graph `G` (edges of size 2). -/
def nbrs (G : Finset (Finset V)) (v : V) : Finset V :=
  Finset.univ.filter (fun u => u ≠ v ∧ ({v, u} : Finset V) ∈ G)

/-- Edges of `G` with one endpoint in `S` and one in `T` (for disjoint `S, T`). -/
def crossEdges (G : Finset (Finset V)) (S T : Finset V) : Finset (Finset V) :=
  G.filter (fun e => (e ∩ S).Nonempty ∧ (e ∩ T).Nonempty)

/-- Vertices covered by a set of edges `M`, i.e. `V(M)`. -/
def vertsOf (M : Finset (Finset V)) : Finset V :=
  M.biUnion id

/-- A set of edges `M` is a matching if distinct edges are vertex-disjoint. -/
def IsMatching (M : Finset (Finset V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

/-- A family `N : ι → Finset (Finset V)` of pairwise edge-disjoint matchings in a
multi-hypergraph `H`. -/
def IsEdgeDisjointMatchings {ι : Type} [Fintype ι]
    (H : Multiset (Finset V)) (N : ι → Finset (Finset V)) : Prop :=
  (∀ i, IsMatching (N i)) ∧ (∑ i : ι, (N i).val) ≤ H

/-- Definition 2.1: perfect coverage of `U`. -/
def PerfectCoverage {ι : Type} (U : Finset V) (N : ι → Finset (Finset V)) : Prop :=
  ∀ i, U ⊆ vertsOf (N i)

/-- Definition 2.1: nearly-perfect coverage of `U` with defects in `S`. -/
def NearlyPerfectCoverage {ι : Type} [Fintype ι]
    (U S : Finset V) (N : ι → Finset (Finset V)) : Prop :=
  (∀ u ∈ U, (Finset.univ.filter (fun i => u ∉ vertsOf (N i))).card ≤ 1) ∧
  (∀ i, (U \ vertsOf (N i)).card ≤ 1 ∧ U \ vertsOf (N i) ⊆ S)

/-- Definition 2.2: `H` is `(ρ, ε)`-full. -/
def IsFull (ρ ε : ℝ) (H : Finset (Finset V)) : Prop :=
  let n := Fintype.card V
  let G := graphPart H
  (1 - 10 * ε) * (n : ℝ) ≤ ((highDegVerts G ε n).card : ℝ) ∧
  (ρ - 15 * ε) * (n : ℝ) ≤ ((degEqVerts G (n - 1)).card : ℝ)

/-- Definition 10.5: the regularised linear multi-hypergraph `H_reg` obtained from `H`
by adding `n - 3 - d_H(w)` singleton edges `{w}` at each vertex `w`. -/
def regularisedHypergraph (H : Finset (Finset V)) : Multiset (Finset V) :=
  let n := Fintype.card V
  H.val + ∑ w : V, Multiset.replicate (n - 3 - finsetDeg H w) ({w} : Finset V)

end Primitives

section QuasirandomAndAbsorbers

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Definition 7.1: `R` is `(ρ, γ, G)`-typical with respect to `Fam`. -/
def IsTypical (ρ γ : ℝ) (G R : Finset (Finset V)) (Fam : Finset (Finset V)) : Prop :=
  ∀ X ∈ Fam, ∀ v : V,
    |((nbrs R v ∩ X).card : ℝ) - ρ * ((nbrs G v ∩ X).card : ℝ)| ≤ γ * (Fintype.card V : ℝ) ∧
    |((nbrs R v \ X).card : ℝ) - ρ * ((nbrs G v \ X).card : ℝ)| ≤ γ * (Fintype.card V : ℝ)

/-- Definition 7.1: `R` is upper `(ρ, ξ, G)`-regular. -/
def IsUpperRegularIn (ρ ξ : ℝ) (G R : Finset (Finset V)) : Prop :=
  ∀ S T : Finset V, Disjoint S T →
    ξ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) →
    ξ * (Fintype.card V : ℝ) ≤ (T.card : ℝ) →
    ((crossEdges G S T ∩ R).card : ℝ) ≤
      ρ * ((crossEdges G S T).card : ℝ) + ξ * (S.card : ℝ) * (T.card : ℝ)

/-- Definition 9.3: `R` is lower `(ρ, ξ, G)`-regular. -/
def IsLowerRegularIn (ρ ξ : ℝ) (G R : Finset (Finset V)) : Prop :=
  ∀ S T : Finset V, Disjoint S T →
    ξ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) →
    ξ * (Fintype.card V : ℝ) ≤ (T.card : ℝ) →
    ρ * ((crossEdges G S T).card : ℝ) - ξ * (S.card : ℝ) * (T.card : ℝ) ≤
      ((crossEdges G S T ∩ R).card : ℝ)

/-- Definition 9.3: graph `G` is lower `(ρ, ξ)`-regular. -/
def IsLowerRegular (ρ ξ : ℝ) (G : Finset (Finset V)) : Prop :=
  ∀ S T : Finset V, Disjoint S T →
    ξ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) →
    ξ * (Fintype.card V : ℝ) ≤ (T.card : ℝ) →
    (ρ - ξ) * (S.card : ℝ) * (T.card : ℝ) ≤ ((crossEdges G S T).card : ℝ)

/-- Definition 7.3: `Rabs` is a `(ρ, γ, ξ, ε)`-absorber for `Fam` in `H`. -/
def IsAbsorber (ρ γ ξ ε : ℝ) (H : Multiset (Finset V))
    (Fam : Finset (Finset V)) (Rabs : Finset (Finset V)) : Prop :=
  let G := multiGraphPart H
  let U := highDegVerts G ε (Fintype.card V)
  let G' := incidentSubgraph G U
  Rabs ⊆ G' ∧ IsTypical ρ γ G' Rabs Fam ∧ IsUpperRegularIn ρ ξ G' Rabs

/-- Definition 7.5: `M` is `(γ, κ)`-pseudorandom with respect to `Fam`. -/
def IsPseudorandomMatching (γ κ : ℝ) (Fam : Finset (Finset V))
    (M : Finset (Finset V)) : Prop :=
  ∀ S ∈ Fam, |((S \ vertsOf M).card : ℝ) - γ * (S.card : ℝ)| ≤ κ * (Fintype.card V : ℝ)

/-- Family `F(R)` from Definition 7.6(AB3)(i). -/
def absorberFam (R : Finset (Finset V)) (U : Finset V) : Finset (Finset V) :=
  (U.image (fun u => nbrs R u ∩ U)) ∪ (U.image (fun u => nbrs R u \ U))

/-- Definition 7.6: `(H, M, R, S)` is `(ρ, ε, γ, κ, ξ)`-absorbable by pseudorandomness of `M`. -/
def IsAbsorbableByPseudo (ρ ε γ κ ξ : ℝ) (H : Multiset (Finset V))
    (M R : Finset (Finset V)) (S : Finset V) : Prop :=
  let G := multiGraphPart H
  let U := highDegVerts G ε (Fintype.card V)
  (∃ Fam : Finset (Finset V), U ∈ Fam ∧ Finset.univ ∈ Fam ∧ IsAbsorber ρ (10 * γ) ξ ε H Fam R) ∧
  (M.val ≤ H ∧ Disjoint M R) ∧
  IsPseudorandomMatching γ κ (absorberFam R U ∪ {U, S}) M

/-- Definition 7.6: `(H, M, R, S)` is `(ρ, ε, γ, κ, ξ)`-absorbable by smallness of `M`. -/
def IsAbsorbableBySmall (ρ ε γ _κ ξ : ℝ) (H : Multiset (Finset V))
    (M R : Finset (Finset V)) (_S : Finset V) : Prop :=
  let G := multiGraphPart H
  let U := highDegVerts G ε (Fintype.card V)
  (∃ Fam : Finset (Finset V), U ∈ Fam ∧ Finset.univ ∈ Fam ∧ IsAbsorber ρ (10 * γ) ξ ε H Fam R) ∧
  (M.val ≤ H ∧ Disjoint M R) ∧
  ((vertsOf M).card : ℝ) ≤ γ * (Fintype.card V : ℝ)

/-- Definition 7.6: `(H, M, R, S)` is `(ρ, ε, γ, κ, ξ)`-absorbable by typicality of `R`. -/
def IsAbsorbableByTyp (ρ ε γ _κ ξ : ℝ) (H : Multiset (Finset V))
    (M R : Finset (Finset V)) (_S : Finset V) : Prop :=
  let G := multiGraphPart H
  let U := highDegVerts G ε (Fintype.card V)
  (∃ Fam : Finset (Finset V),
    U ∈ Fam ∧ Finset.univ ∈ Fam ∧ (U ∪ vertsOf M) ∈ Fam ∧ (U \ vertsOf M) ∈ Fam ∧
    IsAbsorber ρ (10 * γ) ξ ε H Fam R) ∧
  (M.val ≤ H ∧ Disjoint M R) ∧
  ((vertsOf M ∩ U).card : ℝ) ≤ ε * (Fintype.card V : ℝ)

/-- Definition 7.11: difficult matching in `H`. -/
def IsDifficult (ε : ℝ) (H : Finset (Finset V)) (M : Finset (Finset V)) : Prop :=
  let U := highDegVerts (graphPart H) ε (Fintype.card V)
  2 ≤ (Finset.univ \ U).card ∧
  (3 : ℝ) / 4 * ((Finset.univ \ U).card : ℝ) ≤ ((vertsOf M ∩ (Finset.univ \ U)).card : ℝ)

/-- Definition 10.1: `(ρ, ξ, ε, Fam)`-pseudorandom reservoir. -/
def IsPseudorandomReservoir (ρ ξ ε : ℝ) (H : Finset (Finset V))
    (Fam : Finset (Finset V)) (Rres : Finset (Finset V)) : Prop :=
  let n := Fintype.card V
  let G := graphPart H
  let U := highDegVerts G ε n
  let G' := incidentSubgraph G U
  Rres ⊆ G ∧
  (∀ v : V, |(finsetDeg Rres v : ℝ) - ρ * (finsetDeg G v : ℝ)| ≤ ξ * (n : ℝ)) ∧
  IsAbsorber ρ ξ ξ ε H.val Fam (Rres ∩ G')

/-- Definition 10.1: `(ρ, ξ, ε, Rabs, Fam)`-regularising reservoir. -/
def IsRegularisingReservoir (ρ ξ ε : ℝ) (H : Finset (Finset V))
    (Rabs Rreg : Finset (Finset V)) : Prop :=
  let n := Fintype.card V
  let G := graphPart H
  let U := highDegVerts G ε n
  let Rres := Rabs ∪ Rreg
  Rreg ⊆ G \ Rabs ∧
  (∀ v ∈ U, |(finsetDeg Rres v : ℝ) - ρ * (finsetDeg G v : ℝ)| ≤ ξ * (n : ℝ)) ∧
  (∀ w : V, w ∉ U →
    max (ρ * (finsetDeg G w : ℝ)) ((ρ - 20 * ε) * (n : ℝ)) ≤ (finsetDeg Rres w : ℝ) ∧
    (finsetDeg Rres w : ℝ) ≤ ρ * (1 - ε) * (n : ℝ) + ξ * (n : ℝ))

/-- Definition 10.2: reservoir of Type A1. -/
def IsReservoirA1 (ρ ξ ε : ℝ) (H : Finset (Finset V))
    (Fam : Finset (Finset V)) (Rres : Finset (Finset V)) : Prop :=
  IsPseudorandomReservoir ρ ξ ε H Fam Rres

/-- Definition 10.2: reservoir of Type A2. -/
def IsReservoirA2 (ρ ξ ε : ℝ) (H : Finset (Finset V))
    (Fam : Finset (Finset V)) (Rres : Finset (Finset V)) : Prop :=
  let G := graphPart H
  let U := highDegVerts G ε (Fintype.card V)
  let G' := incidentSubgraph G U
  ∃ Rabs Rreg : Finset (Finset V),
    Rres = Rabs ∪ Rreg ∧
    IsAbsorber (ρ / 2) ξ ξ ε H.val Fam Rabs ∧
    IsLowerRegularIn (ρ / 2) ξ G' Rabs ∧
    IsRegularisingReservoir ρ ξ ε H Rabs Rreg

/-- Definition 10.2: reservoir of Type B. -/
def IsReservoirB (ρ ξ ε : ℝ) (H : Finset (Finset V))
    (Fam : Finset (Finset V)) (Rres : Finset (Finset V)) : Prop :=
  IsAbsorber ρ ξ ξ ε H.val Fam Rres

end QuasirandomAndAbsorbers

/-! ### Section 7 Bundle (Lemmas 7.7, 7.8, 7.12, 7.13) -/

def Lemma77Statement : Prop :=
  ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ c0 →
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ c0 →
  ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
  ∃ κ0 : ℝ, 0 < κ0 ∧ κ0 ≤ 1 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ0 →
  ∃ ξ0 : ℝ, 0 < ξ0 ∧ ξ0 ≤ 1 ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ0 →
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Multiset (Finset V), IsLinearMultiHypergraph H →
  ∀ R : Finset (Finset V), R ⊆ multiGraphPart H →
  let U := highDegVerts (multiGraphPart H) ε n
  (U.card : ℝ) ≤ (n : ℝ) / 100 →
  ∀ k : ℕ, (k : ℝ) ≤ κ * (n : ℝ) →
  ∀ N : Fin k → Finset (Finset V),
    IsEdgeDisjointMatchings H N →
    (∀ i, IsAbsorbableByPseudo ρ ε γ κ ξ H (N i) R ∅) →
    ∃ N' : Fin k → Finset (Finset V),
      IsEdgeDisjointMatchings H N' ∧
      (∀ i, N i ⊆ N' i ∧ N' i \ N i ⊆ R) ∧
      PerfectCoverage U N'

def Lemma78Statement : Prop :=
  ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ c0 →
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ c0 →
  ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
  ∃ κ0 : ℝ, 0 < κ0 ∧ κ0 ≤ 1 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ0 →
  ∃ ξ0 : ℝ, 0 < ξ0 ∧ ξ0 ≤ 1 ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ0 →
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Multiset (Finset V), IsLinearMultiHypergraph H →
  ∀ R : Finset (Finset V), R ⊆ multiGraphPart H →
  let U := highDegVerts (multiGraphPart H) ε n
  (n : ℝ) / 100 ≤ (U.card : ℝ) →
  ∀ S : Finset V, S ⊆ U →
    ((1 - 2 * ε) * (n : ℝ) < (U.card : ℝ) → γ * (n : ℝ) ≤ (S.card : ℝ)) →
  ∀ k : ℕ, (k : ℝ) ≤ κ * (n : ℝ) →
  ∀ N : Fin k → Finset (Finset V),
    IsEdgeDisjointMatchings H N →
    (∀ i, IsAbsorbableByPseudo ρ ε γ κ ξ H (N i) R S) →
    ∃ N' : Fin k → Finset (Finset V),
      IsEdgeDisjointMatchings H N' ∧
      (∀ i, N i ⊆ N' i ∧ N' i \ N i ⊆ R) ∧
      (if (U.card : ℝ) ≤ (1 - 2 * ε) * (n : ℝ) then PerfectCoverage U N'
       else NearlyPerfectCoverage U S N')

def Lemma712Statement : Prop :=
  ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ c0 →
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ c0 →
  ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
  ∃ κ0 : ℝ, 0 < κ0 ∧ κ0 ≤ 1 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ0 →
  ∃ ξ0 : ℝ, 0 < ξ0 ∧ ξ0 ≤ 1 ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ0 →
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinearHypergraph H →
  ∀ R : Finset (Finset V), R ⊆ graphPart H →
  let U := highDegVerts (graphPart H) ε n
  ∀ S : Finset V, S ⊆ U →
    ((1 - 10 * ε) * (n : ℝ) < (U.card : ℝ) → (γ + ε) * (n : ℝ) < (S.card : ℝ)) →
  ∀ k : ℕ, (k : ℝ) ≤ γ * (n : ℝ) →
  ∀ N : Fin k → Finset (Finset V),
    IsEdgeDisjointMatchings H.val N →
    (∀ i, IsAbsorbableBySmall ρ ε γ κ ξ H.val (N i) R S ∨
      (IsAbsorbableByTyp ρ ε γ κ ξ H.val (N i) R S ∧ ¬ IsDifficult ε H (N i))) →
    ∃ N' : Fin k → Finset (Finset V),
      IsEdgeDisjointMatchings H.val N' ∧
      (∀ i, N i ⊆ N' i ∧ N' i \ N i ⊆ R) ∧
      (if (U.card : ℝ) ≤ (1 - 10 * ε) * (n : ℝ) then PerfectCoverage U N'
       else NearlyPerfectCoverage U S N')

def Lemma713Statement : Prop :=
  ∃ β0 : ℝ, 0 < β0 ∧ β0 ≤ 1 ∧ ∀ β : ℝ, 0 < β → β ≤ β0 →
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinearHypergraph H → (∀ e ∈ H, 2 ≤ e.card) →
  ∀ e ∈ H, β * (n : ℝ) / 4 ≤ (e.card : ℝ) →
    (∃ M' : Finset (Finset V),
      IsMatching M' ∧ e ∈ M' ∧ M' \ {e} ⊆ graphPart H ∧
      degEqVerts H (n - 1) ⊆ vertsOf M' ∧
      (degEqVerts H (n - 2) \ vertsOf M').card ≤ 5) ∨
    HasProperEdgeColoring H n

structure Sec7Bundle : Prop where
  lemma77 : Lemma77Statement
  lemma78 : Lemma78Statement
  lemma712 : Lemma712Statement
  lemma713 : Lemma713Statement

/-! ### Section 8 Bundle (Lemmas 8.2, 8.3) -/

def Lemma82Statement : Prop :=
  ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ c0 →
  ∀ ε : ℝ, 0 < ε → ε ≤ c0 →
  ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
  ∃ β0 : ℝ, 0 < β0 ∧ β0 ≤ 1 ∧
  ∃ ξ0 : ℝ, 0 < ξ0 ∧ ξ0 ≤ 1 ∧
  ∃ r0 : ℕ, 1 ≤ r0 ∧
  ∀ β : ℝ, 0 < β → β ≤ β0 →
  ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ0 →
  ∀ r : ℕ, r0 ≤ r →
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : ℕ, (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (D : ℝ) → (D : ℝ) ≤ (n : ℝ) →
  ∀ H : Multiset (Finset V), IsLinearMultiHypergraph H →
  let G := multiGraphPart H
  let U := highDegVerts G ε n
  ∀ S : Finset V, S ⊆ U →
    ((1 - 2 * ε) * (n : ℝ) < (U.card : ℝ) → (D : ℝ) + γ * (n : ℝ) ≤ (S.card : ℝ)) →
  ∀ R : Finset (Finset V), R ⊆ G →
    (∃ Fam : Finset (Finset V), U ∈ Fam ∧ Finset.univ ∈ Fam ∧ IsAbsorber ρ γ ξ ε H Fam R) →
  ∀ H' : Multiset (Finset V),
    (∀ e ∈ H', e.card ≤ r) →
    (∀ w : V, |(multiDeg H' w : ℝ) - (D : ℝ)| ≤ β * (D : ℝ)) →
  ∀ M : Fin D → Finset (Finset V),
    (∀ i, IsMatching (M i)) →
    (∑ i : Fin D, (M i).val) + H' + R.val ≤ H →
    (∀ i, ((vertsOf (M i)).card : ℝ) ≤ β * (D : ℝ)) →
    (∀ e ∈ H', ((Finset.univ.filter (fun i => (e ∩ vertsOf (M i)).Nonempty)).card : ℝ) ≤ β * (D : ℝ)) →
    ∃ N : Fin D → Finset (Finset V),
      IsEdgeDisjointMatchings H N ∧
      (∀ i, M i ⊆ N i) ∧
      (∑ i : Fin D, (N i \ M i).val) ≤ H' + R.val ∧
      (∀ w : V,
        (((R.filter (fun e => w ∈ e)).filter (fun e => ∃ i, e ∈ N i)).card : ℝ) ≤ γ * (D : ℝ) ∧
        ((multiDeg (H' - ∑ i : Fin D, (N i \ M i).val) w : ℕ) : ℝ) ≤ γ * (D : ℝ)) ∧
      (if (U.card : ℝ) ≤ (1 - 2 * ε) * (n : ℝ) then PerfectCoverage U N
       else NearlyPerfectCoverage U S N)

def Lemma83Statement : Prop :=
  ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ c0 →
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ c0 →
  ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
  ∃ ξ0 : ℝ, 0 < ξ0 ∧ ξ0 ≤ 1 ∧
  ∃ r0 : ℕ, 1 ≤ r0 ∧
  ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ0 →
  ∀ r : ℕ, r0 ≤ r →
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : ℕ, (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (D : ℝ) → (D : ℝ) ≤ (n : ℝ) →
  ∀ H : Finset (Finset V), IsLinearHypergraph H →
  let G := graphPart H
  let U := highDegVerts G ε n
  ∀ k : ℕ, γ * (D : ℝ) / 2 ≤ (k : ℝ) → (k : ℝ) ≤ γ * (D : ℝ) →
  ∀ M : Fin k → Finset (Finset V),
    IsEdgeDisjointMatchings H.val M →
    (∀ i, ((vertsOf (M i)).card : ℝ) ≤ γ * (n : ℝ) / 2) →
  ∀ R : Finset (Finset V), R ⊆ G → Disjoint R (Finset.univ.biUnion M) →
    IsAbsorber ρ (10 * γ) ξ ε H.val ({Finset.univ, U} : Finset (Finset V)) R →
  ∀ Hrem : Finset (Finset V), Hrem ⊆ H →
    Disjoint Hrem R → Disjoint Hrem (Finset.univ.biUnion M) →
    (∀ w : V, (finsetDeg Hrem w : ℝ) ≤ γ ^ 2 * (D : ℝ) / 20) →
    (∀ e ∈ Hrem, e.card ≤ r) →
    (∀ e ∈ Hrem, ((Finset.univ.filter (fun i => (e ∩ vertsOf (M i)).Nonempty)).card : ℝ) ≤
      γ ^ 2 * (D : ℝ) / 100) →
  ∀ S : Finset V, S ⊆ U →
    ((1 - 10 * ε) * (n : ℝ) < (U.card : ℝ) → (γ + ε) * (n : ℝ) < (S.card : ℝ)) →
    ∃ N : Fin k → Finset (Finset V),
      IsEdgeDisjointMatchings H.val N ∧
      (∀ i, M i ⊆ N i ∧ N i \ M i ⊆ Hrem ∪ R) ∧
      Hrem ⊆ Finset.univ.biUnion (fun i => N i \ M i) ∧
      (if (U.card : ℝ) ≤ (1 - 10 * ε) * (n : ℝ) then PerfectCoverage U N
       else NearlyPerfectCoverage U S N)

structure Sec8Bundle : Prop where
  lemma82 : Lemma82Statement
  lemma83 : Lemma83Statement

/-! ### Section 9 Bundle (Theorem 4.5 Vizing, Lemma 9.2, Corollary 9.6) -/

def VizingStatement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) →
  ∀ D : ℕ, (∀ v : V, finsetDeg G v ≤ D) →
    HasProperEdgeColoring G (D + 1)

def Lemma92Statement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  let n := Fintype.card V
  ∀ H : Finset (Finset V), (∀ e ∈ H, e.card = 2) →
  ∀ (m : ℕ) (C : Finset (Fin m)), 7 * δ * (n : ℝ) ≤ (C.card : ℝ) →
  ∀ Cw : V → Finset (Fin m), (∀ w, Cw w ⊆ C) →
    (∀ w : V, finsetDeg H w ≤ C.card - (Cw w).card) →
    (∃ U : Finset V, (U.card : ℝ) ≤ δ * (n : ℝ) ∧ ∀ e ∈ H, (e ∩ U).Nonempty) →
    (∀ w : V, ((Cw w).card : ℝ) ≤ δ * (n : ℝ)) →
    (∀ c ∈ C, ((Finset.univ.filter (fun w => c ∈ Cw w)).card : ℝ) ≤ δ * (n : ℝ)) →
    ∃ φ : {e // e ∈ H} → Fin m,
      (∀ e, φ e ∈ C) ∧ IsProperColouring H φ ∧ (∀ e : {e // e ∈ H}, ∀ w ∈ e.1, φ e ∉ Cw w)

def Corollary96Statement : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
  ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ c0 →
  ∀ η : ℝ, 0 < η → η ≤ c0 →
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) →
    IsLowerRegular p ε G →
  ∀ Δ : ℕ, (∀ v : V, finsetDeg G v ≤ Δ) →
    (∀ v : V, (Δ : ℝ) - (finsetDeg G v : ℝ) ≤ η * (n : ℝ)) →
    Δ ≤ (Finset.univ.filter (fun v => finsetDeg G v < Δ)).card →
    HasProperEdgeColoring G Δ

structure Sec9Bundle : Prop where
  vizing : VizingStatement
  lemma92 : Lemma92Statement
  cor96 : Corollary96Statement

/-! ### Section 10 Bundle (Proposition 10.3, Lemma 10.4, Lemma 10.6) -/

def Prop103Statement : Prop :=
  ∀ ρ ε ξ : ℝ, 0 < ρ → ρ < 1 → 0 < ε → ε < 1 → 0 < ξ → ξ < 1 →
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinearHypergraph H →
  let G := graphPart H
  let U := highDegVerts G ε n
  let G' := incidentSubgraph G U
  ∀ Fam : Finset (Finset V), (Fam.card : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) →
    ∃ Rrnd : Finset (Finset V),
      Rrnd ⊆ G ∧
      IsAbsorber ρ ξ ξ ε H.val Fam (Rrnd ∩ G') ∧
      IsLowerRegularIn ρ ξ G' (Rrnd ∩ G') ∧
      IsPseudorandomReservoir ρ ξ ε H Fam Rrnd

def Lemma104Statement : Prop :=
  ∃ ρ0 : ℝ, 0 < ρ0 ∧ ρ0 ≤ 1 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 →
  ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε0 →
  ∃ ξ0 : ℝ, 0 < ξ0 ∧ ξ0 ≤ 1 ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ0 →
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinearHypergraph H →
  ∀ Fam : Finset (Finset V), (Fam.card : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) →
    Finset.univ ∈ Fam → IsFull ρ ε H →
  ∀ Rabs : Finset (Finset V), IsAbsorber (ρ / 2) ξ ξ ε H.val Fam Rabs →
    ∃ Rreg : Finset (Finset V), IsRegularisingReservoir ρ ξ ε H Rabs Rreg

def Lemma106Statement : Prop :=
  ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ c0 →
  ∀ ε : ℝ, 0 < ε → ε ≤ c0 →
  ∀ β : ℝ, 0 < β → β ≤ c0 →
  ∃ r10 : ℕ, 1 ≤ r10 ∧
  ∃ ξ0 : ℝ, 0 < ξ0 ∧ ξ0 ≤ 1 ∧
  ∀ r1 : ℕ, r10 ≤ r1 →
  ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ0 →
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinearHypergraph H →
  ∀ Fam : Finset (Finset V), Finset.univ ∈ Fam →
  ∀ Rres : Finset (Finset V),
    (IsReservoirA1 ρ ξ ε H Fam Rres ∨
     IsReservoirA2 ρ ξ ε H Fam Rres ∨
     (IsReservoirB ρ ξ ε H Fam Rres ∧ 3 * ρ ≤ ε)) →
    ∃ s : V → ℕ,
      let H' := ((H.filter (fun e => e.card ≤ r1)) \ Rres).val +
        ∑ w : V, Multiset.replicate (s w) ({w} : Finset V)
      H' ≤ regularisedHypergraph H ∧
      ∀ w : V, |(multiDeg H' w : ℝ) - (1 - ρ) * ((n : ℝ) - 1)| ≤ (1 - ρ) * β * (n : ℝ)

structure Sec10Bundle : Prop where
  prop103 : Prop103Statement
  lemma104 : Lemma104Statement
  lemma106 : Lemma106Statement

end ErdosFaberLovasz.Specs.Ext11Framework
