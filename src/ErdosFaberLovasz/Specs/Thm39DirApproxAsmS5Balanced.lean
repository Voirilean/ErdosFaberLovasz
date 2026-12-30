import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux

/-!
# Intermediate interface between Sections 5.8--5.9 and Section 5.10 of Osthus--Staden

This file records the two interfaces into which the card
`..._ABSORB_LARGE_KO_APPROX_ASM_READY_S3` (Sections 5.8--5.10 of D. Osthus and
K. Staden, *Approximate Hamilton decompositions of robustly expanding regular
digraphs*, arXiv:1206.2810, with the fixed kits) is split:

* `BalancedChain`: the construction of Sections 5.1--5.9, producing for every
  valid constant hierarchy `P : ReadyParams` and every prescribed lower bound
  `m_min` on the cluster size a `BalancedCert P D r η`: `rp` pairwise
  edge-disjoint `p`-cluster slices `G_i`, with red arc sets `R_i` satisfying
  (Red0')--(Red6'), the distance condition (Red5') with `P.p - 3` neutral
  clusters between red clusters, the balance condition (B2''), the
  superregularity (Red7') of the non-red pairs `G_i \ R_i`, and
  `(1 - η) r ≤ rp * kap ≤ r`.

* `SliceChain`: the Section 5.10 step, converting a `BalancedCert P D r η` (for
  `m ≥ m0(P)`) into a `ReadyCert D r η` of
  `ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5`: for every slice pair
  `(cl j, cl (σ j))` it splits off the reserved sparse digraph `H_{3,i}` by
  Lemma 3.7(ii) and applies Proposition 3.6(ii) to obtain the stability
  property of Claim 5.7 (`StableSuperregular` with `δ = β₁ m / p`), and it
  applies Lemma 4.2 with the prescribed red-degree complements (using the
  balance condition (B2'')) together with Proposition 4.3 to obtain the
  `κ`-regular spanning subdigraphs `G_i^* = R_i ∪ H_i` and their `κ`
  1-factor decompositions.

The constant hierarchy of `ReadyParams.Valid` collects the relations of (4),
(20) and (40) of Osthus--Staden, in particular
`0 < epsS < 1`, `100 * epsS ≤ dS`, `100 * eps12 epsB ≤ dS`,
`100 * eps12 epsB ≤ β₁ - dS`, `eps12 epsB ≤ β₁ / p ≤ dS`,
`2 * sqrt (β₁ / p) ≤ epsS`, and `100 * (β₁ - dS - eps12 epsB) ≤ α42'`,
`100 * α42' ≤ α42`.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Balanced

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux

section Params

/-- The constant hierarchy of Section 5.1 of Osthus--Staden used by the
Section 5.10 argument.  Here `epsB` is the error `ε'` of the slice pairs
`G_i(cl j, cl (σ j))` in (Red7'), `epsS = ε*` is the error of the reserved
sparse digraphs in Claim 5.7, `dS = γ² β₁` is their density, `p` is the
cluster cycle parameter of (Red5'), and `α42`, `α42'` are the constants of
Lemma 4.2. -/
structure ReadyParams where
  /-- The prime/cluster refinement parameter `p ≥ 5`. -/
  p : ℕ
  /-- Density of the non-red slice pairs. -/
  β₁ : ℝ
  /-- Upper bound `redB` on the red degree of non-exceptional vertices. -/
  redB : ℝ
  /-- Error `ε'` of the superregularity (Red7') of the non-red slice pairs. -/
  epsB : ℝ
  /-- Density of the reserved sparse digraphs `H_{3,i}`. -/
  dS : ℝ
  /-- Error parameter of the reserved sparse digraphs in `ReadyCert`. -/
  epsS : ℝ
  /-- The constant `α̂` of Lemma 4.2. -/
  α42 : ℝ
  /-- The constant `α̂'` of Lemma 4.2. -/
  α42' : ℝ

namespace ReadyParams

/-- The density `β̂ = β₁ - dS - ε'^{1/12}` of the remainder pairs after
removing `H_{3,i}`, as in the application of Lemma 4.2 in Section 5.10. -/
noncomputable def βhat (P : ReadyParams) : ℝ :=
  P.β₁ - P.dS - eps12 P.epsB

/-- The constant hierarchy `(4)`, `(20)`, `(40)` of Osthus--Staden. -/
def Valid (P : ReadyParams) : Prop :=
  5 ≤ P.p ∧
  0 < P.β₁ ∧ P.β₁ < 1 ∧
  0 < P.redB ∧
  0 < P.epsB ∧ P.epsB < 1 ∧
  0 < P.dS ∧ P.dS < 1 ∧
  0 < P.epsS ∧ P.epsS < 1 ∧
  100 * P.epsS ≤ P.dS ∧
  P.dS < P.β₁ ∧
  100 * eps12 P.epsB ≤ P.dS ∧
  100 * eps12 P.epsB ≤ P.β₁ - P.dS ∧
  0 < P.βhat ∧
  100 * eps12 P.epsB ≤ P.βhat ∧
  eps12 P.epsB ≤ P.β₁ / (P.p : ℝ) ∧
  P.β₁ / (P.p : ℝ) ≤ P.dS ∧
  2 * Real.sqrt (P.β₁ / (P.p : ℝ)) ≤ P.epsS ∧
  0 < P.α42' ∧ P.α42' < 1 ∧
  0 < P.α42 ∧ P.α42 < 1 ∧
  100 * P.βhat ≤ P.α42' ∧
  100 * P.α42' ≤ P.α42

end ReadyParams

end Params

section Balanced

variable {V : Type} [Fintype V] [DecidableEq V]

/-- One slice at the end of Sections 5.8--5.9 of Osthus--Staden: all the fields
of `ReadySlice` except the `κ`-regularity of the slice digraph `G` and its
1-factor decomposition (which are supplied by Section 5.10), together with the
superregularity (Red7') of the non-red pairs `(G \ R)[cl j, cl (σ j)]`. -/
structure BalancedSlice (P : ReadyParams) (D : Finset (V × V)) (κ m : ℕ) where
  k : ℕ
  hk3 : 3 ≤ k
  cl : Fin k → Finset V
  σ : Equiv.Perm (Fin k)
  hσ : ∀ i, σ i ≠ i
  hcard : ∀ i, (cl i).card = m
  hdisj : ∀ i j, i ≠ j → Disjoint (cl i) (cl j)
  hcyc : ∀ i, 3 ≤ (permOrbit σ i).card
  exc : Finset V
  hcover : ∀ v : V, v ∈ exc ↔ ∀ i : Fin k, v ∉ cl i
  G : Finset (V × V)
  hGsub : G ⊆ D
  R : Finset (V × V)
  hRsub : R ⊆ G
  hExcIndep : ∀ a ∈ G, a.1 ∈ exc → a.2 ∉ exc
  hNonred : ∀ a ∈ G, a ∉ R → ∃ i : Fin k, a.1 ∈ cl i ∧ a.2 ∈ cl (σ i)
  hExcOut : ∀ x ∈ exc, (R.filter (fun a => a.1 = x)).card = κ
  hExcIn : ∀ x ∈ exc, (R.filter (fun a => a.2 = x)).card = κ
  hDegOut : ∀ y, y ∉ exc → ((R.filter (fun a => a.1 = y)).card : ℝ) ≤ P.redB
  hDegIn : ∀ y, y ∉ exc → ((R.filter (fun a => a.2 = y)).card : ℝ) ≤ P.redB
  hRed6 : Disjoint (redOutClusters cl R) (redInClusters cl R)
  hRed5out : ∀ i : Fin k, i ∈ redOutClusters cl R →
    σ i ∈ redInClusters cl R ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ P.p - 3 →
        ((σ.symm ^ t) i) ∉ redOutClusters cl R ∪ redInClusters cl R
  hRed5in : ∀ i : Fin k, i ∈ redInClusters cl R →
    σ.symm i ∈ redOutClusters cl R ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ P.p - 3 →
        ((σ ^ t) i) ∉ redOutClusters cl R ∪ redInClusters cl R
  hRed4 : ∀ i : Fin k,
    (i ∈ redOutClusters cl R ∨ i ∈ redInClusters cl R) →
      ∃ W : Finset V, W ⊆ cl i ∧ (W.card : ℝ) ≤ (m : ℝ) / 2 ∧
        (∀ a ∈ R, a.1 ∈ cl i → a.1 ∈ W) ∧
        (∀ a ∈ R, a.2 ∈ cl i → a.2 ∈ W)
  hRed0 : ∃ (ℓ : ℕ) (hℓ : 0 < ℓ) (c : Fin ℓ → Fin k) (x : Fin ℓ → V),
    Function.Injective x ∧ (∀ j, x j ∈ exc) ∧
    (∀ i : Fin k, ∃ j : Fin ℓ, i ∈ permOrbit σ (c j)) ∧
    (∀ j : Fin ℓ,
      outTo G (x j) ((permOrbit σ (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion cl) = κ ∧
      inFrom G (x j) ((permOrbit σ (c j)).biUnion cl) = κ)
  hBal : ∀ i : Fin k,
    (R.filter (fun a => a.1 ∈ cl i)).card = (R.filter (fun a => a.2 ∈ cl (σ i))).card
  /-- (Red7'): the non-red slice pairs are `(epsB, β₁)`-superregular. -/
  hSup : ∀ j : Fin k,
    IsSuperregular P.epsB P.β₁ (pairPart (G \ R) (cl j) (cl (σ j))) (cl j) (cl (σ j))

/-- The certificate produced at the end of Sections 5.8--5.9: `rp` pairwise
edge-disjoint balanced slices of common cluster size `m`, with common degree
scale `kap` approximating `(1 - α̂) β̂ m` and `(1 - η) r ≤ rp * kap ≤ r`. -/
structure BalancedCert (P : ReadyParams) (D : Finset (V × V)) (r : ℕ) (η : ℝ) where
  rp : ℕ
  kap : ℕ
  hkap : 0 < kap
  m : ℕ
  hm0 : 3 ≤ m
  hkap_approx : |(kap : ℝ) - (1 - P.α42) * P.βhat * (m : ℝ)| ≤ 1
  slices : Fin rp → BalancedSlice P D kap m
  hdisjSlices : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).G (slices j).G
  hcount : (1 - η) * (r : ℝ) ≤ ((rp * kap : ℕ) : ℝ)
  hcountle : rp * kap ≤ r

end Balanced

/-- Sections 5.1--5.9 of Osthus--Staden (fixed kits): for every valid constant
hierarchy `P` and every prescribed lower bound `m_min` on the cluster size,
every admissible digraph carries a balanced certificate with clusters of size at
least `m_min`. -/
def BalancedChain : Prop :=
  RegularityKitFixed → FlowKitFixed → MergeKit →
  Lemma34Statement → (Lemma311Statement ∧ Lemma312Statement) →
  Lemma44Statement → ProbToolsStatement →
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ τ' : ℝ, 0 < τ' → τ' ≤ τ →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ' →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∀ P : ReadyParams, P.Valid → ∀ m_min : ℕ,
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D → IsRobustOutExpander ν τ' D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
  ∃ c : BalancedCert P D r η, m_min ≤ c.m

/-- Section 5.10 of Osthus--Staden (fixed kits): for every valid constant
hierarchy `P` there is a threshold `m0` such that every balanced certificate
with cluster size at least `m0` yields a `ReadyCert`, i.e. the `κ`-regular
spanning subdigraphs `G_i^* = R_i ∪ H_i` with their 1-factor decompositions
(Lemma 4.2 and Proposition 4.3) and the reserved digraphs `H_{3,i}` with the
stability property of Claim 5.7 (Lemma 3.7 and Proposition 3.6(ii)). -/
def SliceChain : Prop :=
  RegularityKitFixed → FlowKitFixed → MergeKit →
  Lemma34Statement → (Lemma311Statement ∧ Lemma312Statement) →
  Lemma44Statement → ProbToolsStatement →
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ τ' : ℝ, 0 < τ' → τ' ≤ τ →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ' →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∃ P : ReadyParams, P.Valid ∧
  ∃ m0 : ℕ, 3 ≤ m0 ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
    IsLooplessDigraph D →
    ∀ c : BalancedCert P D r η, m0 ≤ c.m → Nonempty (ReadyCert D r η)
