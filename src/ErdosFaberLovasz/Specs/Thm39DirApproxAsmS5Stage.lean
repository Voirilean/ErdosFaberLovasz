import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5

/-!
# Staged interfaces for Sections 5.1--5.10 of Osthus--Staden

This file records the three milestone certificates of the Section 5 assembly of
D. Osthus and K. Staden, *Approximate Hamilton decompositions of robustly
expanding regular digraphs* (arXiv:1206.2810), used to split the card
`..._APPROX_ASM_CORE_CONSTRUCT` into flat proof cards:

* `PrepSlice` / `PrepCert` (Sections 5.1--5.3): the diregularity partition and
  the reduced multidigraph `R(β)`, the r̃ 1-factors `F̃_t` (Lemma 4.1 and
  Proposition 4.3), the thin auxiliary digraphs `H_0^±, H_1^±, H_2`
  (Lemma 3.7), the unwinding/refinement of the clusters (Lemmas 3.8, 3.11,
  3.12, 4.4) and the resulting slices `G_i`, each with its `p`-clusters,
  `2p`-subclusters, cluster 1-factor `σ_i` and special exceptional set.
* `RedSlice` / `RedCert` (Sections 5.4--5.7): the red/out-red/in-red
  designation of the `p`-clusters, the bridge vertices (Claims 5.1--5.2), the
  incorporation of the core and special exceptional sets `V_0`, `V_{0,i}`
  (Claims 5.3--5.4, using `ProbTools`), and the resulting red arc sets
  satisfying (Red0'), (Red1'), (Red2'), (Red3'), (Red4'), (Red6'), the
  distance condition (Red5), and the superregularity (Red7') of `G_i(E)`.
* `ReadyStage` (Sections 5.8--5.10): the balancing sequences (Claims 5.5--5.6
  via Lemmas 4.1 and 3.9), the `κ`-regular spanning subdigraphs `G_i^*`
  (Lemma 4.2 and Proposition 4.3), and the reserved digraphs `H_{3,i}` with
  the stability property of Claim 5.7 (Proposition 3.6(ii)), packaged into
  `ReadyCert`.

The quantifier chain `α → τ → ν → η → n₀ → n` is bundled in `S5Chain`; the
chain composition lemma `s5Chain_imp` glues the three flat cards.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5

section Chain

/-- The parameter chain `α → τ → ν → η → n₀ → n` of Section 5.1 of
Osthus--Staden in the downward-closed form (in `τ`) used for flat split
composition.  When `P` is the final slice property of `ConstructStatement`,
`S5Chain P` is equivalent to `ConstructStatement` (given the kits). -/
def S5Chain (P : ℕ → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ τ' : ℝ, 0 < τ' → τ' ≤ τ →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ' →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n → P n α τ' ν η

/-- Composition of two flat stage chains: if `P` holds below some `τ₁` and
`P → Q` holds below some `τ₂`, then `Q` holds below `min τ₁ τ₂`. -/
theorem s5Chain_imp {P Q : ℕ → ℝ → ℝ → ℝ → ℝ → Prop}
    (hP : S5Chain P)
    (hQ : S5Chain (fun n α τ ν η => P n α τ ν η → Q n α τ ν η)) :
    S5Chain Q := by
  intro α hα0 hα1
  obtain ⟨τ₁, hτ10, hτ11, h₁⟩ := hP α hα0 hα1
  obtain ⟨τ₂, hτ20, hτ21, h₂⟩ := hQ α hα0 hα1
  refine ⟨min τ₁ τ₂, lt_min hτ10 hτ20, lt_of_le_of_lt (min_le_left _ _) hτ11, ?_⟩
  intro τ' hτ'0 hτ'le
  have hτ'1 : τ' ≤ τ₁ := le_trans hτ'le (min_le_left _ _)
  have hτ'2 : τ' ≤ τ₂ := le_trans hτ'le (min_le_right _ _)
  intro ν hν0 hντ η hη0 hη1
  obtain ⟨n01, hn01, c1⟩ := h₁ τ' hτ'0 hτ'1 ν hν0 hντ η hη0 hη1
  obtain ⟨n02, hn02, c2⟩ := h₂ τ' hτ'0 hτ'2 ν hν0 hντ η hη0 hη1
  refine ⟨max n01 n02, le_trans hn01 (le_max_left _ _), ?_⟩
  intro n hn
  exact c2 n (le_trans (le_max_right _ _) hn) (c1 n (le_trans (le_max_left _ _) hn))

end Chain

section Prep

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The data of one slice `G_i` at the end of Section 5.3 (before the red
edges of Sections 5.5--5.9 are added): the `p`-clusters and their `2p`-subclusters,
the cluster 1-factor `σ` of `F_i`, the special exceptional set, and the slice
`G_i` with `(ε', β₁)`-superregular pairs `G_i(cl j, cl (σ j))`. -/
structure PrepSlice (V : Type) [Fintype V] [DecidableEq V] (D : Finset (V × V))
    (m : ℕ) (epsS β₁ : ℝ) where
  /-- Number of `p`-clusters in this slice. -/
  k : ℕ
  hk3 : 3 ≤ k
  /-- The `p`-clusters. -/
  cl : Fin k → Finset V
  /-- The cluster 1-factor `F_i`, encoded as a fixed-point-free permutation. -/
  σ : Equiv.Perm (Fin k)
  hσ : ∀ i : Fin k, σ i ≠ i
  hcyc : ∀ i : Fin k, 3 ≤ (permOrbit σ i).card
  hcard : ∀ i : Fin k, (cl i).card = m
  hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (cl i) (cl j)
  /-- The special exceptional set `V_{0,i}^{spec} ∪ V_0`. -/
  exc : Finset V
  hcover : ∀ v : V, v ∈ exc ↔ ∀ i : Fin k, v ∉ cl i
  /-- The slice `G_i` before the red edges are added. -/
  G : Finset (V × V)
  hGsub : G ⊆ D
  hNonred : ∀ a ∈ G, ∃ i : Fin k, a.1 ∈ cl i ∧ a.2 ∈ cl (σ i)
  hSup : ∀ j : Fin k, IsSuperregular epsS β₁ G (cl j) (cl (σ j))
  /-- The two `2p`-subclusters of each `p`-cluster. -/
  cl2 : Fin k → Fin 2 → Finset V
  hcl2card : ∀ (j : Fin k) (t : Fin 2), (cl2 j t).card = m / 2
  hcl2disj : ∀ j : Fin k, Disjoint (cl2 j 0) (cl2 j 1)
  hcl2cover : ∀ j : Fin k, cl2 j 0 ∪ cl2 j 1 = cl j

/-- The certificate produced by Sections 5.1--5.3: the parameters of
`ReadyCert`, the family of slices `G_1, ..., G_{r_p}` and the thin auxiliary
digraphs `H_0^+, H_0^-, H_1^+, H_1^-, H_2` of Section 5.2 with the properties
(H0) and (H1). -/
structure PrepCert (V : Type) [Fintype V] [DecidableEq V] (D : Finset (V × V))
    (r : ℕ) where
  /-- Number of slices, from (17): `r_p = (p - 1)(s - 1) r̃`. -/
  rp : ℕ
  /-- Number of 1-factors extracted from each slice, from (20). -/
  kap : ℕ
  hkap : 0 < kap
  /-- Common `p`-cluster size `m` of Section 5.3. -/
  m : ℕ
  /-- The prime `p` of the `p`-cluster refinement. -/
  p : ℕ
  hm0 : 3 ≤ m
  hp5 : 5 ≤ p
  /-- Density `β₁ = (1 - 5γ)β` of (8). -/
  β₁ : ℝ
  /-- Upper bound on the red degree of non-exceptional vertices. -/
  redB : ℝ
  /-- Error parameter of the reserved sparse digraphs. -/
  epsS : ℝ
  /-- Density of the reserved sparse digraphs. -/
  dS : ℝ
  hβ₁0 : 0 < β₁
  hβ₁1 : β₁ < 1
  hredB : 0 < redB
  hepsS0 : 0 < epsS
  hepsS1 : epsS < 1
  hdS0 : 0 < dS
  hdS1 : dS < 1
  htele : 100 * epsS ≤ dS
  /-- The slices `G_1, ..., G_{r_p}` of Section 5.3. -/
  slices : Fin rp → PrepSlice V D m epsS β₁
  /-- The slices are pairwise edge-disjoint. -/
  hdisjSlices : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).G (slices j).G
  /-- The thin auxiliary digraphs `H_0^+, H_0^-, H_1^+, H_1^-, H_2` of Section 5.2. -/
  H0p : Finset (V × V)
  H0m : Finset (V × V)
  H1p : Finset (V × V)
  H1m : Finset (V × V)
  H2 : Finset (V × V)
  hHsub : H0p ⊆ D ∧ H0m ⊆ D ∧ H1p ⊆ D ∧ H1m ⊆ D ∧ H2 ⊆ D
  hHslices : ∀ i : Fin rp, Disjoint (slices i).G (H0p ∪ H0m ∪ H1p ∪ H1m ∪ H2)
  hHsep : (Disjoint H0p H0m) ∧ (Disjoint H0p H1p) ∧ (Disjoint H0p H1m) ∧
    (Disjoint H0p H2) ∧ (Disjoint H0m H1p) ∧ (Disjoint H0m H1m) ∧
    (Disjoint H0m H2) ∧ (Disjoint H1p H1m) ∧ (Disjoint H1p H2) ∧ (Disjoint H1m H2)
  /-- (H1) of Section 5.2: uniform degree bounds for `H_1^+` and `H_1^-`. -/
  hH1deg : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧
    ∀ i : Fin rp, ∀ x : V, x ∉ (slices i).exc →
      c₁ ≤ (dOut H1p x : ℝ) ∧ (dOut H1p x : ℝ) ≤ c₂ ∧
      c₁ ≤ (dIn H1m x : ℝ) ∧ (dIn H1m x : ℝ) ≤ c₂
  /-- Claim 5.2: every `2p`-subcluster has half its vertices `(i,j)`-useful for
  the bridge vertices (via `H_0^+` and `H_0^-`). -/
  hH0use : ∀ i : Fin rp, ∀ j : Fin (slices i).k, ∀ t t' t'' : Fin 2,
    ∃ U : Finset V, U ⊆ (slices i).cl2 j t ∧
      ((slices i).cl2 j t).card ≤ 2 * U.card ∧
      ∀ x ∈ U,
        kap ≤ outTo H0p x ((slices i).cl2 ((slices i).σ j) t') ∧
        kap ≤ inFrom H0m x ((slices i).cl2 ((slices i).σ.symm j) t'')
  /-- `H_2` is regular (with some density) on every `2p`-subcluster pair of a
  successor cluster edge, as delivered by Lemma 3.7 and Lemma 3.11. -/
  hH2reg : ∃ εH dH : ℝ, 0 < εH ∧ 0 < dH ∧ 100 * εH ≤ dH ∧
    ∀ i : Fin rp, ∀ j : Fin (slices i).k, ∀ t t' : Fin 2,
      IsEpsDRegular εH dH H2 ((slices i).cl2 j t) ((slices i).cl2 ((slices i).σ j) t')

/-- The conclusion of Sections 5.1--5.3 for every admissible input digraph. -/
def PrepStage (n : ℕ) (α τ ν η : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D → IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
  Nonempty (PrepCert V D r)

end Prep

section Red

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The data of one slice `G_i` at the end of Section 5.7: all the fields of
`ReadySlice` except the `κ`-regularity of `G_i^*` and the 1-factor
decomposition (which are supplied by Section 5.10), together with the `2p`-red
subcluster `red2` and the distance form (Red5) of the red clusters. -/
structure RedSlice (V : Type) [Fintype V] [DecidableEq V] (D : Finset (V × V))
    (kap m p : ℕ) (β₁ redB dS epsS : ℝ) where
  k : ℕ
  hk3 : 3 ≤ k
  cl : Fin k → Finset V
  σ : Equiv.Perm (Fin k)
  hσ : ∀ i : Fin k, σ i ≠ i
  hcyc : ∀ i : Fin k, 3 ≤ (permOrbit σ i).card
  hcard : ∀ i : Fin k, (cl i).card = m
  hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (cl i) (cl j)
  exc : Finset V
  hcover : ∀ v : V, v ∈ exc ↔ ∀ i : Fin k, v ∉ cl i
  G : Finset (V × V)
  hGsub : G ⊆ D
  R : Finset (V × V)
  hRsub : R ⊆ G
  hExcIndep : ∀ a ∈ G, a.1 ∈ exc → a.2 ∉ exc
  hNonred : ∀ a ∈ G, a ∉ R → ∃ i : Fin k, a.1 ∈ cl i ∧ a.2 ∈ cl (σ i)
  hExcOut : ∀ x ∈ exc, (R.filter (fun a => a.1 = x)).card = kap
  hExcIn : ∀ x ∈ exc, (R.filter (fun a => a.2 = x)).card = kap
  hDegOut : ∀ y : V, y ∉ exc → ((R.filter (fun a => a.1 = y)).card : ℝ) ≤ redB
  hDegIn : ∀ y : V, y ∉ exc → ((R.filter (fun a => a.2 = y)).card : ℝ) ≤ redB
  hRed6 : Disjoint (redOutClusters cl R) (redInClusters cl R)
  /-- (Red5), Section 5.4: an out-red cluster is followed by an in-red cluster. -/
  hRed5 : ∀ i : Fin k, i ∈ redOutClusters cl R → σ i ∈ redInClusters cl R
  hRed4 : ∀ i : Fin k,
    (i ∈ redOutClusters cl R ∨ i ∈ redInClusters cl R) →
      ∃ W : Finset V, W ⊆ cl i ∧ (W.card : ℝ) ≤ (m : ℝ) / 2 ∧
        (∀ a ∈ R, a.1 ∈ cl i → a.1 ∈ W) ∧
        (∀ a ∈ R, a.2 ∈ cl i → a.2 ∈ W)
  hRed0 : ∃ (ℓ : ℕ) (hℓ : 0 < ℓ) (c : Fin ℓ → Fin k) (x : Fin ℓ → V),
    Function.Injective x ∧ (∀ j, x j ∈ exc) ∧
    (∀ i : Fin k, ∃ j : Fin ℓ, i ∈ permOrbit σ (c j)) ∧
    (∀ j : Fin ℓ,
      outTo G (x j) ((permOrbit σ (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion cl) = kap ∧
      inFrom G (x j) ((permOrbit σ (c j)).biUnion cl) = kap)
  /-- (Red7'): the slice pairs are `(ε_s, β₁)`-superregular. -/
  hSup : ∀ j : Fin k, IsSuperregular epsS β₁ G (cl j) (cl (σ j))
  /-- The `2p`-red subcluster of each red cluster (the unique `2p`-cluster
  containing the red arcs, from (Red4)). -/
  red2 : Fin k → Finset V
  hred2card : ∀ j : Fin k, (red2 j).card = m / 2
  hred2sub : ∀ j : Fin k, red2 j ⊆ cl j
  hRed4w : ∀ i : Fin k,
    (∀ a ∈ R, a.1 ∈ cl i → a.1 ∈ red2 i) ∧
      (∀ a ∈ R, a.2 ∈ cl i → a.2 ∈ red2 i)

/-- The certificate produced by Sections 5.4--5.7: the family of red slices
plus the reservoir `H_2` of balancing edges, regular on the `2p`-red subcluster
pairs (used in Sections 5.8--5.9). -/
structure RedCert (V : Type) [Fintype V] [DecidableEq V] (D : Finset (V × V))
    (r : ℕ) where
  rp : ℕ
  kap : ℕ
  m : ℕ
  p : ℕ
  β₁ : ℝ
  redB : ℝ
  epsS : ℝ
  dS : ℝ
  hkap : 0 < kap
  hm0 : 3 ≤ m
  hp5 : 5 ≤ p
  hβ₁0 : 0 < β₁
  hβ₁1 : β₁ < 1
  hredB : 0 < redB
  hepsS0 : 0 < epsS
  hepsS1 : epsS < 1
  hdS0 : 0 < dS
  hdS1 : dS < 1
  htele : 100 * epsS ≤ dS
  slices : Fin rp → RedSlice V D kap m p β₁ redB dS epsS
  hdisjSlices : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).G (slices j).G
  /-- The reservoir `H_2` of balancing edges. -/
  H2 : Finset (V × V)
  hH2sub : H2 ⊆ D
  hH2disj : ∀ i : Fin rp, Disjoint (slices i).G H2
  hH2reg : ∃ εH dH : ℝ, 0 < εH ∧ 0 < dH ∧ 100 * εH ≤ dH ∧
    ∀ i : Fin rp, ∀ j : Fin (slices i).k,
      IsEpsDRegular εH dH H2 ((slices i).red2 j) ((slices i).red2 ((slices i).σ j))

/-- The conclusion of Sections 5.4--5.7 for every admissible input digraph. -/
def RedStage (n : ℕ) (α τ ν η : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D → IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
  Nonempty (RedCert V D r)

end Red

section Ready

/-- The conclusion of Sections 5.8--5.10 (and of the whole Section 5 assembly
up to the merging of Section 5.11): every admissible input digraph admits a
`ReadyCert D r η`. -/
def ReadyStage (n : ℕ) (α τ ν η : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D → IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
  Nonempty (ReadyCert D r η)

/-- `S5Chain ReadyStage` is exactly `ConstructStatement` once the kits and
tools of `Thm39DirApproxAsmAux` are supplied. -/
theorem s5Chain_readyStage : S5Chain ReadyStage → ConstructStatement := by
  intro h reg flow mer l34 l31 l44 prob l45g
  intro α hα0 hα1
  obtain ⟨τ, hτ0, hτ1, hrest⟩ := h α hα0 hα1
  refine ⟨τ, hτ0, hτ1, ?_⟩
  intro ν hν0 hντ η hη0 hη1
  obtain ⟨n0, hn0, hf⟩ := hrest τ hτ0 (le_refl τ) ν hν0 hντ η hη0 hη1
  exact ⟨n0, hn0, fun n hn => hf n hn⟩

end Ready

end ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
