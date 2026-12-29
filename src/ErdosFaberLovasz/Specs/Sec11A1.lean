import Mathlib
import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Section 11 (Case A1) interfaces

This file records the interfaces used to decompose the proof of Section 11, Case 1
(`P11TypeA1`) of Kang--Kelly--Kühn--Methuku--Osthus (arXiv:2101.04698v3, pp. 38--45)
into flat proof cards:

* `A1Data p n` is the conclusion of Steps 1--3: Claim 1, the Type A1 pseudorandom
  reservoir and absorber, the defect set `S`, and the colour partition
  `Cmed, Cdiff, Chuge, Cmain, Cbuff, Cfinal`.
* `A1Final p n` is the output of Steps 4--9: a partial decomposition of `H` into
  `k ≤ n` edge-disjoint matchings plus a graph `R ⊆ graphPart H` of maximum degree
  at most `n - k - 1`, covering all of `H`.

The final step (Step 10, Case 1) applies Vizing's theorem to `R` and glues the
resulting colouring with the `k` matchings to obtain an `n`-colouring of `H`.
-/

namespace ErdosFaberLovasz.Specs.Sec11A1

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework

section Aux

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The colour class `φ⁻¹(c)` of a colouring `φ` of a set `S` of edges, viewed as
a set of edges. -/
def colourClass {m : ℕ} (S : Finset (Finset V)) (φ : {e // e ∈ S} → Fin m) (c : Fin m) :
    Finset (Finset V) :=
  (Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c)).image (fun e => e.1)

omit [Fintype V] in
lemma colourClass_subset {m : ℕ} (S : Finset (Finset V))
    (φ : {e // e ∈ S} → Fin m) (c : Fin m) :
    colourClass S φ c ⊆ S := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
  exact e'.2

omit [Fintype V] in
lemma mem_colourClass_iff {m : ℕ} (S : Finset (Finset V))
    (φ : {e // e ∈ S} → Fin m) (c : Fin m) (e : Finset V) :
    e ∈ colourClass S φ c ↔ ∃ (he : e ∈ S), φ ⟨e, he⟩ = c := by
  classical
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    rw [Finset.mem_filter] at he'
    exact ⟨e'.2, he'.2⟩
  · rintro ⟨he, hφ⟩
    exact Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩, rfl⟩

/-- The family of vertex subsets `𝒱` of (11.2). -/
noncomputable def a1Fam (p : EFLParams) (n : ℕ) (H : Finset (Finset V))
    (φ : {e // e ∈ H.filter (fun e => p.r1 < e.card)} → Fin n) : Finset (Finset V) :=
  let S := H.filter (fun e => p.r1 < e.card)
  let U := highDegVerts (graphPart H) p.ε1 n
  ({U, (Finset.univ : Finset V)} : Finset (Finset V)) ∪
    (Finset.univ : Finset (Fin n)).biUnion
      (fun i => ({U ∪ cover S φ i, U \ cover S φ i} : Finset (Finset V)))

end Aux

section Interfaces

/-- The target size `D = ⌊(1 - ρ1)(n - 1)⌋` of `Cmain` from Step 3 (S1). -/
noncomputable def A1D (p : EFLParams) (n : ℕ) : ℕ :=
  (⌊(1 - p.ρ1) * ((n : ℝ) - 1)⌋).toNat

/-- The buffer size `D' = ⌊10 γ1^{1/2} D⌋` of `Cbuff` from Step 3 (S1). -/
noncomputable def A1D' (p : EFLParams) (n : ℕ) : ℕ :=
  (⌊10 * Real.sqrt p.γ1 * (A1D p n : ℝ)⌋).toNat

/-- `H_med ∪ H_large = {e ∈ H : r1 < |e|}`. -/
def a1S0 (p : EFLParams) {V : Type} (H : Finset (Finset V)) : Finset (Finset V) :=
  H.filter (fun e => p.r1 < e.card)

/-- `U = V^{(1-ε1)+}(G)` where `G = H^{(2)}`. -/
noncomputable def a1U (p : EFLParams) (n : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) : Finset V :=
  highDegVerts (graphPart H) p.ε1 n

/-- `G'`: the spanning subgraph of `G` of edges incident to `U`. -/
noncomputable def a1G' (p : EFLParams) (n : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) : Finset (Finset V) :=
  incidentSubgraph (graphPart H) (a1U p n H)

/-- The defect set `S = U \ V^{(n-1)}(H)` of (11.3). -/
noncomputable def a1S (p : EFLParams) (n : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) : Finset V :=
  a1U p n H \ degEqVerts H (n - 1)

/-- A finite family of subsets of a finite type is pairwise disjoint. -/
def PairwiseDisjointFinsets {ι : Type} [DecidableEq ι] (s : Finset (Finset ι)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint a b

/-- The conclusion of Steps 1--3 of Section 11 for a Type A colouring when `H` is
not `(ρ1, ε1)`-full (Case A1). -/
def A1Data (p : EFLParams) (n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (H : Finset (Finset V)) (φ : {e // e ∈ a1S0 p H} → Fin n),
    IsLinearHypergraph H → (∀ e ∈ H, 2 ≤ e.card) →
    TypeA p n (a1S0 p H) φ → ¬ IsFull p.ρ1 p.ε1 H →
    ∃ (Cmed Cdiff Chuge Cmain Cbuff Cfinal : Finset (Fin n))
      (Rres Rabs : Finset (Finset V)),
      -- data of the Type A colouring and of Cmed (S2, (6.1:a))
      IsProperColouring (a1S0 p H) φ ∧
      ((Cmed.card : ℝ) ≤ p.γ1 * (n : ℝ)) ∧
      (∀ e : {e // e ∈ a1S0 p H}, IsMed p e.1 → φ e ∈ Cmed) ∧
      (∀ c ∈ Cmed, ((cover (a1S0 p H) φ c).card : ℝ) ≤ p.γ1 * (n : ℝ)) ∧
      (∀ c : Fin n, c ∉ Cmed → ¬ HasHugeInClass p n (a1S0 p H) φ c →
        ((cover (a1S0 p H) φ c).card : ℝ) ≤ p.β * (n : ℝ)) ∧
      (∀ c : Fin n, HasHugeInClass p n (a1S0 p H) φ c →
        classCard (a1S0 p H) φ c = 1) ∧
      -- the colour partition (S2, S3, S4, S6, S7, S8)
      (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff ∪ Cfinal = Finset.univ) ∧
      (Cmed.card + Cdiff.card + Chuge.card + Cmain.card + Cbuff.card +
        Cfinal.card = n) ∧
      PairwiseDisjointFinsets
        ({Cmed, Cdiff, Chuge, Cmain, Cbuff, Cfinal} : Finset (Finset (Fin n))) ∧
      -- every colour of a large edge lies in Cmed ∪ Cdiff ∪ Chuge ∪ Cmain (S6)
      (∀ c : Fin n, (∃ e : {e // e ∈ a1S0 p H}, IsLarge p e.1 ∧ φ e = c) →
        c ∈ Cmed ∨ c ∈ Cdiff ∨ c ∈ Chuge ∨ c ∈ Cmain) ∧
      -- T1: the colours in Cbuff ∪ Cfinal are unused
      (∀ c ∈ Cbuff ∪ Cfinal, ∀ e : {e // e ∈ a1S0 p H}, φ e ≠ c) ∧
      -- the difficult colour set Cdiff (S3, (1.4))
      (Cdiff.card ≤ 1) ∧
      (∀ c ∈ Cdiff, HasHugeInClass p n (a1S0 p H) φ c ∧
        IsDifficult p.ε1 H (colourClass (a1S0 p H) φ c)) ∧
      (∀ c : Fin n, c ∉ Cmed → HasHugeInClass p n (a1S0 p H) φ c →
        IsDifficult p.ε1 H (colourClass (a1S0 p H) φ c) → c ∈ Cdiff) ∧
      (∀ c ∈ Cdiff, ∃ e : Finset V, e ∈ H ∧ IsHuge p n e ∧
        colourClass (a1S0 p H) φ c = {e}) ∧
      -- the huge colour set Chuge (S4, (11.5))
      (∀ c ∈ Chuge, HasHugeInClass p n (a1S0 p H) φ c) ∧
      (∀ c : Fin n, HasHugeInClass p n (a1S0 p H) φ c →
        c ∈ Cmed ∨ c ∈ Cdiff ∨ c ∈ Chuge) ∧
      ((((Chuge ∪ Cdiff).card : ℕ) : ℝ) ≤ 8 / p.β) ∧
      -- sizes of Cmain and Cbuff, and (11.6)
      (Cmain.card = A1D p n) ∧
      (Cbuff.card = A1D' p n) ∧
      ((1 - p.ρ1) * (n : ℝ) ≤
        ((Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff).card : ℝ)) ∧
      (((Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff).card : ℝ) ≤
        (1 - p.ρ1 + 15 * Real.sqrt p.γ1) * (n : ℝ)) ∧
      -- Claim 1 (1.1) and (1.2)
      (∀ e ∈ H, (e ∩ a1U p n H).Nonempty → (e.card : ℝ) ≤ p.ε1 * (n : ℝ)) ∧
      (∀ e ∈ H, e.card ≤ p.r1 →
        ((Finset.univ.filter (fun f : Finset V =>
            f ∈ H ∧ p.r0 < f.card ∧ (e ∩ f).Nonempty)).card : ℝ) ≤
          2 * (p.r1 : ℝ) * (n : ℝ) / (p.r0 : ℝ)) ∧
      -- RES1 and RES2: the Type A1 pseudorandom reservoir and the absorber
      (IsPseudorandomReservoir p.ρ1 p.ξ p.ε1 H (a1Fam p n H φ) Rres) ∧
      (Rabs ⊆ Rres) ∧
      (IsAbsorber p.ρ1 p.ξ p.ξ p.ε1 H.val (a1Fam p n H φ) Rabs) ∧
      -- (11.4): size of the defect set S
      ((1 - 10 * p.ε1) * (n : ℝ) < ((a1U p n H).card : ℝ) →
        (1 - p.ρ1) * (n : ℝ) + 5 * p.ε1 * (n : ℝ) ≤ ((a1S p n H).card : ℝ))

/-- The conclusion of Steps 4--9 of Section 11 for a Type A colouring when `H` is
not `(ρ1, ε1)`-full (Case A1): `H` is covered by `k ≤ n` pairwise edge-disjoint
matchings and a residual graph `R ⊆ graphPart H` with `Δ(R) ≤ n - k - 1`. -/
def A1Final (p : EFLParams) (n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (H : Finset (Finset V)) (φ : {e // e ∈ a1S0 p H} → Fin n),
    IsLinearHypergraph H → (∀ e ∈ H, 2 ≤ e.card) →
    TypeA p n (a1S0 p H) φ → ¬ IsFull p.ρ1 p.ε1 H →
    ∃ (k : ℕ) (R : Finset (Finset V)) (M : Fin k → Finset (Finset V)),
      k ≤ n ∧
      R ⊆ graphPart H ∧
      (∀ i, IsMatching (M i)) ∧
      (∀ i, M i ⊆ H) ∧
      (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ i, Disjoint (M i) R) ∧
      (∀ e ∈ H, e ∈ R ∨ ∃ i, e ∈ M i) ∧
      (∀ w : V, finsetDeg R w ≤ n - k - 1)

theorem chain_imp {P Q : EFLParams → ℕ → Prop} (hP : Chain P)
    (hQ : Chain (fun p n => P p n → Q p n)) : Chain Q := by
  intro ε2 hε2 hε21
  obtain ⟨aρ20, haρ20, haρ20le, hP⟩ := hP ε2 hε2 hε21
  obtain ⟨bρ20, hbρ20, hbρ20le, hQ⟩ := hQ ε2 hε2 hε21
  refine ⟨min aρ20 bρ20, lt_min haρ20 hbρ20, le_trans (min_le_left _ _) haρ20le, ?_⟩
  intro ρ2 hρ2 hρ2le
  have hP := hP ρ2 hρ2 (le_trans hρ2le (min_le_left _ _))
  have hQ := hQ ρ2 hρ2 (le_trans hρ2le (min_le_right _ _))
  obtain ⟨aγ20, haγ20, haγ20le, hP⟩ := hP
  obtain ⟨bγ20, hbγ20, hbγ20le, hQ⟩ := hQ
  refine ⟨min aγ20 bγ20, lt_min haγ20 hbγ20, le_trans (min_le_left _ _) haγ20le, ?_⟩
  intro γ2 hγ2 hγ2le
  have hP := hP γ2 hγ2 (le_trans hγ2le (min_le_left _ _))
  have hQ := hQ γ2 hγ2 (le_trans hγ2le (min_le_right _ _))
  obtain ⟨aδ0, haδ0, haδ0le, hP⟩ := hP
  obtain ⟨bδ0, hbδ0, hbδ0le, hQ⟩ := hQ
  refine ⟨min aδ0 bδ0, lt_min haδ0 hbδ0, le_trans (min_le_left _ _) haδ0le, ?_⟩
  intro δ hδ hδle
  have hP := hP δ hδ (le_trans hδle (min_le_left _ _))
  have hQ := hQ δ hδ (le_trans hδle (min_le_right _ _))
  obtain ⟨aσ0, haσ0, haσ0le, hP⟩ := hP
  obtain ⟨bσ0, hbσ0, hbσ0le, hQ⟩ := hQ
  refine ⟨min aσ0 bσ0, lt_min haσ0 hbσ0, le_trans (min_le_left _ _) haσ0le, ?_⟩
  intro σ hσ hσle
  have hP := hP σ hσ (le_trans hσle (min_le_left _ _))
  have hQ := hQ σ hσ (le_trans hσle (min_le_right _ _))
  obtain ⟨aρ10, haρ10, haρ10le, hP⟩ := hP
  obtain ⟨bρ10, hbρ10, hbρ10le, hQ⟩ := hQ
  refine ⟨min aρ10 bρ10, lt_min haρ10 hbρ10, le_trans (min_le_left _ _) haρ10le, ?_⟩
  intro ρ1 hρ1 hρ1le
  have hP := hP ρ1 hρ1 (le_trans hρ1le (min_le_left _ _))
  have hQ := hQ ρ1 hρ1 (le_trans hρ1le (min_le_right _ _))
  obtain ⟨aε10, haε10, haε10le, hP⟩ := hP
  obtain ⟨bε10, hbε10, hbε10le, hQ⟩ := hQ
  refine ⟨min aε10 bε10, lt_min haε10 hbε10, le_trans (min_le_left _ _) haε10le, ?_⟩
  intro ε1 hε1 hε1le
  have hP := hP ε1 hε1 (le_trans hε1le (min_le_left _ _))
  have hQ := hQ ε1 hε1 (le_trans hε1le (min_le_right _ _))
  obtain ⟨aγ10, haγ10, haγ10le, hP⟩ := hP
  obtain ⟨bγ10, hbγ10, hbγ10le, hQ⟩ := hQ
  refine ⟨min aγ10 bγ10, lt_min haγ10 hbγ10, le_trans (min_le_left _ _) haγ10le, ?_⟩
  intro γ1 hγ1 hγ1le
  have hP := hP γ1 hγ1 (le_trans hγ1le (min_le_left _ _))
  have hQ := hQ γ1 hγ1 (le_trans hγ1le (min_le_right _ _))
  obtain ⟨aκ0, haκ0, haκ0le, hP⟩ := hP
  obtain ⟨bκ0, hbκ0, hbκ0le, hQ⟩ := hQ
  refine ⟨min aκ0 bκ0, lt_min haκ0 hbκ0, le_trans (min_le_left _ _) haκ0le, ?_⟩
  intro κ hκ hκle
  have hP := hP κ hκ (le_trans hκle (min_le_left _ _))
  have hQ := hQ κ hκ (le_trans hκle (min_le_right _ _))
  obtain ⟨aβ0, haβ0, haβ0le, hP⟩ := hP
  obtain ⟨bβ0, hbβ0, hbβ0le, hQ⟩ := hQ
  refine ⟨min aβ0 bβ0, lt_min haβ0 hbβ0, le_trans (min_le_left _ _) haβ0le, ?_⟩
  intro β hβ hβle
  have hP := hP β hβ (le_trans hβle (min_le_left _ _))
  have hQ := hQ β hβ (le_trans hβle (min_le_right _ _))
  obtain ⟨ar10, har10, hP⟩ := hP
  obtain ⟨br10, hbr10, hQ⟩ := hQ
  refine ⟨max ar10 br10, le_max_of_le_left har10, ?_⟩
  intro r1 hr1
  have hP := hP r1 (le_trans (le_max_left _ _) hr1)
  have hQ := hQ r1 (le_trans (le_max_right _ _) hr1)
  obtain ⟨aξ0, haξ0, haξ0le, hP⟩ := hP
  obtain ⟨bξ0, hbξ0, hbξ0le, hQ⟩ := hQ
  refine ⟨min aξ0 bξ0, lt_min haξ0 hbξ0, le_trans (min_le_left _ _) haξ0le, ?_⟩
  intro ξ hξ hξle
  have hP := hP ξ hξ (le_trans hξle (min_le_left _ _))
  have hQ := hQ ξ hξ (le_trans hξle (min_le_right _ _))
  obtain ⟨ar00, har00, hP⟩ := hP
  obtain ⟨br00, hbr00, hQ⟩ := hQ
  refine ⟨max ar00 br00, le_max_of_le_left har00, ?_⟩
  intro r0 hr0
  have hP := hP r0 (le_trans (le_max_left _ _) hr0)
  have hQ := hQ r0 (le_trans (le_max_right _ _) hr0)
  obtain ⟨an0, han0, hP⟩ := hP
  obtain ⟨bn0, hbn0, hQ⟩ := hQ
  refine ⟨max an0 bn0, le_max_of_le_left han0, ?_⟩
  intro n hn
  have hP := hP n (le_trans (le_max_left _ _) hn)
  have hQ := hQ n (le_trans (le_max_right _ _) hn)
  exact hQ hP

end Interfaces

end ErdosFaberLovasz.Specs.Sec11A1
