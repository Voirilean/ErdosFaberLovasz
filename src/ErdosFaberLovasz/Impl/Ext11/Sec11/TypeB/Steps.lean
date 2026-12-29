import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11Cases
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeB.Prelims

namespace ErdosFaberLovasz.Impl.Ext11.Sec11.TypeB.Steps

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Sec11Cases
open ErdosFaberLovasz.Impl.Ext11.Sec11.TypeB.Prelims

/-- Helper: extract a subset of exact cardinality `k` from a finset `s` with `k ≤ s.card`. -/
private theorem exists_subset_card {α : Type} (s : Finset α) (k : ℕ) (hk : k ≤ s.card) :
    ∃ t ⊆ s, t.card = k :=
  Finset.exists_subset_card_eq hk

/-- Helper: degree of `w` in a union of `k` matchings is at most `k`. -/
private theorem finsetDeg_biUnion_matchings_le {V ι : Type} [DecidableEq V]
    (s : Finset ι) (M : ι → Finset (Finset V)) (hM : ∀ i ∈ s, IsMatching (M i)) (w : V) :
    finsetDeg (s.biUnion M) w ≤ s.card := by
  classical
  have hsub : (s.biUnion M).filter (fun e => w ∈ e) ⊆ s.biUnion (fun i => (M i).filter (fun e => w ∈ e)) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heU, hwe⟩
    rcases Finset.mem_biUnion.mp heU with ⟨i, hi, hei⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hei, hwe⟩⟩
  calc finsetDeg (s.biUnion M) w
      ≤ (s.biUnion (fun i => (M i).filter (fun e => w ∈ e))).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ s, ((M i).filter (fun e => w ∈ e)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, 1 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.card_le_one]
        intro e1 he1 e2 he2
        by_contra hne
        have hdisj := hM i hi e1 (Finset.mem_filter.mp he1).1 e2 (Finset.mem_filter.mp he2).1 hne
        exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2
    _ = s.card := by simp

/-- Helper: a proper colouring `φ` of `S` gives matchings on each colour class `φ⁻¹(c)`. -/
private theorem isMatching_colorClass {V : Type} [DecidableEq V] {m : ℕ}
    (S : Finset (Finset V)) (φ : {e // e ∈ S} → Fin m)
    (hprop : IsProperColouring S φ) (c : Fin m) :
    IsMatching ((Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c)).image Subtype.val) := by
  intro e he f hf hef
  rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
  rcases Finset.mem_image.mp hf with ⟨f', hf', rfl⟩
  have hce : φ e' = c := (Finset.mem_filter.mp he').2
  have hcf : φ f' = c := (Finset.mem_filter.mp hf').2
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  exact hprop e' f' (fun h => hef (congrArg Subtype.val h)) hne (hce.trans hcf.symm)

/-- Helper: `vertsOf` of a colour class equals `cover S φ c`. -/
private theorem vertsOf_colorClass {V : Type} [DecidableEq V] {m : ℕ}
    (S : Finset (Finset V)) (φ : {e // e ∈ S} → Fin m) (c : Fin m) :
    vertsOf ((Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c)).image Subtype.val) =
      cover S φ c := by
  classical
  ext v
  simp only [vertsOf, cover, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, id]
  constructor
  · rintro ⟨e, ⟨e', he', rfl⟩, hve⟩
    exact ⟨e', he', hve⟩
  · rintro ⟨e', he', hve⟩
    exact ⟨e'.1, ⟨e', he', rfl⟩, hve⟩

/-- Helper: sum of vals of pairwise disjoint subsets of a finset `A` is `≤ A.val`. -/
private theorem sum_val_le_of_pairwiseDisjoint {α ι : Type} [DecidableEq α] [Fintype ι]
    (A : Finset α) (f : ι → Finset α)
    (hsub : ∀ i, f i ⊆ A)
    (hdisj : ∀ i j, i ≠ j → Disjoint (f i) (f j)) :
    (∑ i : ι, (f i).val) ≤ A.val := by
  classical
  rw [Multiset.le_iff_count]
  intro a
  rw [Multiset.count_sum']
  by_cases ha : a ∈ A
  · rw [Multiset.count_eq_one_of_mem A.nodup ha]
    by_cases hex : ∃ i, a ∈ f i
    · rcases hex with ⟨i0, hi0⟩
      rw [Finset.sum_eq_single i0]
      · rw [Multiset.count_eq_one_of_mem (f i0).nodup hi0]
      · intro j _ hji
        have hnot : a ∉ f j := fun hj => Finset.disjoint_left.mp (hdisj i0 j hji.symm) hi0 hj
        rw [Multiset.count_eq_zero_of_not_mem hnot]
      · intro h; exact absurd (Finset.mem_univ i0) h
    · push_neg at hex
      have : ∀ i : ι, Multiset.count a (f i).val = 0 := fun i =>
        Multiset.count_eq_zero_of_not_mem (hex i)
      simp [this]
  · have : ∀ i : ι, Multiset.count a (f i).val = 0 := fun i =>
      Multiset.count_eq_zero_of_not_mem (fun h => ha (hsub i h))
    simp [this]

set_option maxHeartbeats 1600000 in
/-- Fixed-parameter core of Section 11 (Case B): given concrete parameters satisfying
all hierarchy inequalities and the instantiated Section 7/8/9/10 consequences, extend
a Type B colouring of `H_med ∪ H_large` to a proper `n`-edge-colouring of `H`. -/
theorem sec11_b_core
    {V : Type} [Fintype V] [DecidableEq V]
    (p : EFLParams) (n : ℕ) (hcard : Fintype.card V = n)
    (H : Finset (Finset V)) (hlin : IsLinearHypergraph H) (hge : ∀ e ∈ H, 2 ≤ e.card)
    (φ : {e // e ∈ H.filter (fun e => p.r1 < e.card)} → Fin n)
    (hTB : TypeB p n (H.filter (fun e => p.r1 < e.card)) φ)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_le_half : ε ≤ 1 / 20)
    (hρ_pos : 0 < p.ρ2) (hρ_lt1 : p.ρ2 < 1) (h3ρ_le_ε : 3 * p.ρ2 ≤ ε)
    (hγ2_pos : 0 < p.γ2) (hδ_pos : 0 < p.δ) (hβ_pos : 0 < p.β) (hξ_pos : 0 < p.ξ)
    (hr1_ge2 : 2 ≤ p.r1) (hr0_ge_r1 : p.r1 ≤ p.r0) (hn_ge2 : 2 ≤ n)
    -- Hierarchy inequalities
    (hδ_lt_half : 2 * p.δ < 1)
    (hδ_le_ε : p.δ ≤ ε)
    (hδ_le_eighth : p.δ ≤ 1 / 8)
    (hγ1_le_δ : p.γ1 ≤ p.δ)
    (hγ1_le_γ2 : p.γ1 ≤ p.γ2)
    (hβ_le_δ : p.β ≤ p.δ)
    (hβ_le_5sqrt : p.β ≤ 5 * Real.sqrt p.γ2)
    (hβn_ge8 : 8 ≤ p.β * (n : ℝ))
    (hhuge_le : 64 / p.β ^ 2 ≤ p.γ2 * (n : ℝ) / 2)
    (hξ_le_γ2 : p.ξ ≤ p.γ2 / 2)
    (h15sqrt_le_ρ : 15 * Real.sqrt p.γ2 ≤ p.ρ2 / 2)
    (h14δ_le_ρ : 14 * p.δ ≤ p.ρ2 / 2)
    (hUC1_ineq : 15 * Real.sqrt p.γ2 + p.ξ + 1 / (p.r0 : ℝ) + 1 / (n : ℝ) ≤ p.ρ2 * ε)
    (hCw_ineq : (1 : ℝ) / (p.r0 : ℝ) ≤ 2 * p.δ)
    (hD_ge_pow : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ ((Nat.floor ((1 - p.ρ2) * ((n : ℝ) - 1)) : ℕ) : ℝ))
    (hD_le_n : ((Nat.floor ((1 - p.ρ2) * ((n : ℝ) - 1)) : ℕ) : ℝ) ≤ (n : ℝ))
    (hD_ge_half : (1 - p.ρ2) * ((n : ℝ) - 1) / 2 ≤ ((Nat.floor ((1 - p.ρ2) * ((n : ℝ) - 1)) : ℕ) : ℝ))
    (hHstar_deg : (1 - p.ρ2) * (p.β / 2) * (n : ℝ) + 1 ≤ 2 * p.β * ((Nat.floor ((1 - p.ρ2) * ((n : ℝ) - 1)) : ℕ) : ℝ))
    (hβn_le_2βD : p.β * (n : ℝ) ≤ 2 * p.β * ((Nat.floor ((1 - p.ρ2) * ((n : ℝ) - 1)) : ℕ) : ℝ))
    (hclaim82 : (p.r1 : ℝ) * (n : ℝ) / (p.r0 : ℝ) ≤ 2 * p.β * ((Nat.floor ((1 - p.ρ2) * ((n : ℝ) - 1)) : ℕ) : ℝ))
    (hclaim83 : (p.r1 : ℝ) * (n : ℝ) / (p.r0 : ℝ) ≤ (10 * Real.sqrt p.γ2) ^ 2 * ((Nat.floor ((1 - p.ρ2) * ((n : ℝ) - 1)) : ℕ) : ℝ) / 100)
    (hD'_lb : (10 * Real.sqrt p.γ2) * ((Nat.floor ((1 - p.ρ2) * ((n : ℝ) - 1)) : ℕ) : ℝ) / 2 ≤
      ((Nat.floor (10 * Real.sqrt p.γ2 * ((Nat.floor ((1 - p.ρ2) * ((n : ℝ) - 1)) : ℕ) : ℝ)) : ℕ) : ℝ))
    (hD'_ub : ((Nat.floor (10 * Real.sqrt p.γ2 * ((Nat.floor ((1 - p.ρ2) * ((n : ℝ) - 1)) : ℕ) : ℝ)) : ℕ) : ℝ) ≤
      (10 * Real.sqrt p.γ2) * ((Nat.floor ((1 - p.ρ2) * ((n : ℝ) - 1)) : ℕ) : ℝ))
    (hFam_bound : (2 * (n : ℝ) + 2) ≤ (n : ℝ) ^ (Real.log (n : ℝ)))
    (hD_room : (3 * p.γ2 / 2) * (n : ℝ) + ((Nat.floor ((1 - p.ρ2) * ((n : ℝ) - 1)) : ℕ) : ℝ) +
      ((Nat.floor (10 * Real.sqrt p.γ2 * ((Nat.floor ((1 - p.ρ2) * ((n : ℝ) - 1)) : ℕ) : ℝ)) : ℕ) : ℝ) ≤
      (1 - p.ρ2 + 15 * Real.sqrt p.γ2) * (n : ℝ))
    -- Instantiated theorems from Sec 7, 8, 9, 10
    (hProp103 : ∀ Fam : Finset (Finset V), (Fam.card : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) →
      ∃ Rrnd : Finset (Finset V),
        Rrnd ⊆ graphPart H ∧
        IsAbsorber p.ρ2 p.ξ p.ξ ε H.val Fam (Rrnd ∩ incidentSubgraph (graphPart H) (highDegVerts (graphPart H) ε n)) ∧
        IsLowerRegularIn p.ρ2 p.ξ (incidentSubgraph (graphPart H) (highDegVerts (graphPart H) ε n))
          (Rrnd ∩ incidentSubgraph (graphPart H) (highDegVerts (graphPart H) ε n)) ∧
        IsPseudorandomReservoir p.ρ2 p.ξ ε H Fam Rrnd)
    (hLem106 : ∀ Fam : Finset (Finset V), Finset.univ ∈ Fam →
      ∀ Rres : Finset (Finset V),
        (IsReservoirB p.ρ2 p.ξ ε H Fam Rres ∧ 3 * p.ρ2 ≤ ε) →
        ∃ s : V → ℕ,
          let H' := ((H.filter (fun e => e.card ≤ p.r1)) \ Rres).val +
            ∑ w : V, Multiset.replicate (s w) ({w} : Finset V)
          H' ≤ regularisedHypergraph H ∧
          ∀ w : V, |(multiDeg H' w : ℝ) - (1 - p.ρ2) * ((n : ℝ) - 1)| ≤ (1 - p.ρ2) * (p.β / 2) * (n : ℝ))
    (hLem712 : ∀ R : Finset (Finset V), R ⊆ graphPart H →
      let U := highDegVerts (graphPart H) ε n
      ∀ S : Finset V, S ⊆ U →
        ((1 - 10 * ε) * (n : ℝ) < (U.card : ℝ) → (3 * p.γ2 / 2 + ε) * (n : ℝ) < (S.card : ℝ)) →
      ∀ k : ℕ, (k : ℝ) ≤ (3 * p.γ2 / 2) * (n : ℝ) →
      ∀ N : Fin k → Finset (Finset V),
        IsEdgeDisjointMatchings H.val N →
        (∀ i, IsAbsorbableBySmall p.ρ2 ε (3 * p.γ2 / 2) p.κ p.ξ H.val (N i) R S ∨
          (IsAbsorbableByTyp p.ρ2 ε (3 * p.γ2 / 2) p.κ p.ξ H.val (N i) R S ∧ ¬ IsDifficult ε H (N i))) →
        ∃ N' : Fin k → Finset (Finset V),
          IsEdgeDisjointMatchings H.val N' ∧
          (∀ i, N i ⊆ N' i ∧ N' i \ N i ⊆ R) ∧
          (if (U.card : ℝ) ≤ (1 - 10 * ε) * (n : ℝ) then PerfectCoverage U N'
           else NearlyPerfectCoverage U S N'))
    (hLem82 :
      let D := Nat.floor ((1 - p.ρ2) * ((n : ℝ) - 1))
      let Hreg := regularisedHypergraph H
      let G := multiGraphPart Hreg
      let U := highDegVerts G ε n
      ∀ S : Finset V, S ⊆ U →
        ((1 - 2 * ε) * (n : ℝ) < (U.card : ℝ) → (D : ℝ) + (2 * p.γ2) * (n : ℝ) ≤ (S.card : ℝ)) →
      ∀ R : Finset (Finset V), R ⊆ G →
        (∃ Fam : Finset (Finset V), U ∈ Fam ∧ Finset.univ ∈ Fam ∧ IsAbsorber p.ρ2 (2 * p.γ2) p.ξ ε Hreg Fam R) →
      ∀ H' : Multiset (Finset V),
        (∀ e ∈ H', e.card ≤ p.r1) →
        (∀ w : V, |(multiDeg H' w : ℝ) - (D : ℝ)| ≤ (2 * p.β) * (D : ℝ)) →
      ∀ M : Fin D → Finset (Finset V),
        (∀ i, IsMatching (M i)) →
        (∑ i : Fin D, (M i).val) + H' + R.val ≤ Hreg →
        (∀ i, ((vertsOf (M i)).card : ℝ) ≤ (2 * p.β) * (D : ℝ)) →
        (∀ e ∈ H', ((Finset.univ.filter (fun i => (e ∩ vertsOf (M i)).Nonempty)).card : ℝ) ≤ (2 * p.β) * (D : ℝ)) →
        ∃ N : Fin D → Finset (Finset V),
          IsEdgeDisjointMatchings Hreg N ∧
          (∀ i, M i ⊆ N i) ∧
          (∑ i : Fin D, (N i \ M i).val) ≤ H' + R.val ∧
          (∀ w : V,
            (((R.filter (fun e => w ∈ e)).filter (fun e => ∃ i, e ∈ N i)).card : ℝ) ≤ (2 * p.γ2) * (D : ℝ) ∧
            ((multiDeg (H' - ∑ i : Fin D, (N i \ M i).val) w : ℕ) : ℝ) ≤ (2 * p.γ2) * (D : ℝ)) ∧
          (if (U.card : ℝ) ≤ (1 - 2 * ε) * (n : ℝ) then PerfectCoverage U N
           else NearlyPerfectCoverage U S N))
    (hLem83 :
      let D := Nat.floor ((1 - p.ρ2) * ((n : ℝ) - 1))
      let D' := Nat.floor (10 * Real.sqrt p.γ2 * (D : ℝ))
      let G := graphPart H
      let U := highDegVerts G ε n
      ∀ M : Fin D' → Finset (Finset V),
        IsEdgeDisjointMatchings H.val M →
        (∀ i, ((vertsOf (M i)).card : ℝ) ≤ (10 * Real.sqrt p.γ2) * (n : ℝ) / 2) →
      ∀ R : Finset (Finset V), R ⊆ G → Disjoint R (Finset.univ.biUnion M) →
        IsAbsorber p.ρ2 (10 * (10 * Real.sqrt p.γ2)) p.ξ ε H.val ({Finset.univ, U} : Finset (Finset V)) R →
      ∀ Hrem : Finset (Finset V), Hrem ⊆ H →
        Disjoint Hrem R → Disjoint Hrem (Finset.univ.biUnion M) →
        (∀ w : V, (finsetDeg Hrem w : ℝ) ≤ (10 * Real.sqrt p.γ2) ^ 2 * (D : ℝ) / 20) →
        (∀ e ∈ Hrem, e.card ≤ p.r1) →
        (∀ e ∈ Hrem, ((Finset.univ.filter (fun i => (e ∩ vertsOf (M i)).Nonempty)).card : ℝ) ≤
          (10 * Real.sqrt p.γ2) ^ 2 * (D : ℝ) / 100) →
      ∀ S : Finset V, S ⊆ U →
        ((1 - 10 * ε) * (n : ℝ) < (U.card : ℝ) → ((10 * Real.sqrt p.γ2) + ε) * (n : ℝ) < (S.card : ℝ)) →
        ∃ N : Fin D' → Finset (Finset V),
          IsEdgeDisjointMatchings H.val N ∧
          (∀ i, M i ⊆ N i ∧ N i \ M i ⊆ Hrem ∪ R) ∧
          Hrem ⊆ Finset.univ.biUnion (fun i => N i \ M i) ∧
          (if (U.card : ℝ) ≤ (1 - 10 * ε) * (n : ℝ) then PerfectCoverage U N
           else NearlyPerfectCoverage U S N))
    (hLem92 : Lemma92Statement) :
    HasProperEdgeColoring H n := by
  classical
  -- Unpack Type B
  have hTB_copy := hTB
  rcases hTB with ⟨hφ_prop, ⟨W_fpp, hWsub, hWfpp, hWvol⟩, Cmed, hCmed_card, hCmed_med, hCmed_cov, hnonCmed_cov, hhuge_cov⟩
  let Sbig := H.filter (fun e => p.r1 < e.card)
  let Hsmall := H.filter (fun e => e.card ≤ p.r1)
  let G := graphPart H
  let U := highDegVerts G ε n
  let G' := incidentSubgraph G U
  have hmgp_H : multiGraphPart H.val = G := by
    ext e; simp [multiGraphPart, G, graphPart]
  have hU_eq : highDegVerts (multiGraphPart H.val) ε (Fintype.card V) = U := by
    rw [hmgp_H, hcard]
  let colClass : Fin n → Finset (Finset V) := fun c =>
    (Finset.univ.filter (fun e : {e // e ∈ Sbig} => φ e = c)).image Subtype.val
  have hcolClass_sub : ∀ c, colClass c ⊆ Sbig := by
    intro c e he
    rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
    exact e'.2
  have hcolClass_subH : ∀ c, colClass c ⊆ H := fun c e he => (Finset.mem_filter.mp (hcolClass_sub c he)).1
  have hcolClass_disj : ∀ c1 c2, c1 ≠ c2 → Disjoint (colClass c1) (colClass c2) := by
    intro c1 c2 hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨e1, he1', rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨e2, he2', hval⟩
    have heq : e1 = e2 := Subtype.ext hval.symm
    have h1 := (Finset.mem_filter.mp he1').2
    have h2 := (Finset.mem_filter.mp he2').2
    rw [heq] at h1
    exact hne (h1.symm.trans h2)
  have hcolClass_match : ∀ c, IsMatching (colClass c) := isMatching_colorClass Sbig φ hφ_prop
  have hcolClass_verts : ∀ c, vertsOf (colClass c) = cover Sbig φ c := vertsOf_colorClass Sbig φ
  have hcolClass_disj_Hsmall : ∀ c, Disjoint (colClass c) Hsmall := by
    intro c
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 : p.r1 < e.card := (Finset.mem_filter.mp (hcolClass_sub c he1)).2
    have h2 : e.card ≤ p.r1 := (Finset.mem_filter.mp he2).2
    omega
  -- Claim 1 (1.3): |U| ≤ 2 δ n
  have hU_card : (U.card : ℝ) ≤ 2 * p.δ * (n : ℝ) := by
    -- Notice U uses ε ≤ 1/20 ≤ 1/2; repeat claim1_3_U with ε
    let p' : EFLParams := { p with ε2 := ε }
    have hTB' : TypeB p' n (H.filter (fun e => p'.r1 < e.card)) φ := hTB_copy
    exact claim1_3_U p' n hcard H hlin φ hTB' (by linarith) hr1_ge2 hn_ge2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hU_le_10ε : (U.card : ℝ) ≤ (1 - 10 * ε) * (n : ℝ) :=
    le_trans hU_card (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hn_pos))
  have hU_le_2ε : (U.card : ℝ) ≤ (1 - 2 * ε) * (n : ℝ) :=
    le_trans hU_le_10ε (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hn_pos))
  -- Claim 1 (1.3b): no colour class in φ is difficult
  have hnot_diff : ∀ c : Fin n, ¬ IsDifficult ε H (colClass c) := by
    intro c ⟨_, h34⟩
    have hcov_le : ((vertsOf (colClass c)).card : ℝ) ≤ p.δ * (n : ℝ) := by
      rw [hcolClass_verts c]
      by_cases hhh : HasHugeInClass p n Sbig φ c
      · exact hhuge_cov c hhh
      · by_cases hcm : c ∈ Cmed
        · exact le_trans (hCmed_cov c hcm) (mul_le_mul_of_nonneg_right hγ1_le_δ (le_of_lt hn_pos))
        · exact le_trans (hnonCmed_cov c hcm hhh) (mul_le_mul_of_nonneg_right hβ_le_δ (le_of_lt hn_pos))
    have hVU : ((Finset.univ \ U).card : ℝ) = (n : ℝ) - (U.card : ℝ) := by
      rw [Finset.card_sdiff (Finset.subset_univ U), Finset.card_univ, hcard]
      have hle : U.card ≤ n := by rw [← hcard]; exact Finset.card_le_univ U
      rw [Nat.cast_sub hle]
    have hsub_le : ((vertsOf (colClass c) ∩ (Finset.univ \ U)).card : ℝ) ≤ ((vertsOf (colClass c)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
    rw [hcard] at h34
    change (3 : ℝ) / 4 * ((Finset.univ \ U).card : ℝ) ≤ ((vertsOf (colClass c) ∩ (Finset.univ \ U)).card : ℝ) at h34
    rw [hVU] at h34
    have h1 : (3 : ℝ) / 4 * ((n : ℝ) - 2 * p.δ * (n : ℝ)) ≤ p.δ * (n : ℝ) := by linarith
    have h2 : (3 / 4 - 5 / 2 * p.δ) * (n : ℝ) ≤ 0 := by linarith
    have h3 : (0 : ℝ) < (3 / 4 - 5 / 2 * p.δ) * (n : ℝ) := mul_pos (by linarith) hn_pos
    linarith
  -- Step 2: Reservoir Rres = Rabs
  let Fam : Finset (Finset V) :=
    ({U, Finset.univ} : Finset (Finset V)) ∪
      (Finset.univ.image (fun c : Fin n => U ∪ cover Sbig φ c)) ∪
      (Finset.univ.image (fun c : Fin n => U \ cover Sbig φ c))
  have hFam_card : (Fam.card : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) := by
    have h1 : Fam.card ≤ 2 + n + n := by
      calc Fam.card
          ≤ (({U, Finset.univ} : Finset (Finset V)) ∪ Finset.univ.image (fun c : Fin n => U ∪ cover Sbig φ c)).card +
            (Finset.univ.image (fun c : Fin n => U \ cover Sbig φ c)).card := Finset.card_union_le _ _
        _ ≤ ({U, Finset.univ} : Finset (Finset V)).card +
            (Finset.univ.image (fun c : Fin n => U ∪ cover Sbig φ c)).card +
            (Finset.univ.image (fun c : Fin n => U \ cover Sbig φ c)).card := by
              have := Finset.card_union_le ({U, Finset.univ} : Finset (Finset V))
                (Finset.univ.image (fun c : Fin n => U ∪ cover Sbig φ c))
              omega
        _ ≤ 2 + n + n := by
              have ha : ({U, Finset.univ} : Finset (Finset V)).card ≤ 2 := Finset.card_le_two
              have hb : (Finset.univ.image (fun c : Fin n => U ∪ cover Sbig φ c)).card ≤ n := by
                simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
                  (f := fun c : Fin n => U ∪ cover Sbig φ c)
              have hc : (Finset.univ.image (fun c : Fin n => U \ cover Sbig φ c)).card ≤ n := by
                simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
                  (f := fun c : Fin n => U \ cover Sbig φ c)
              omega
    have h1r : (Fam.card : ℝ) ≤ 2 * (n : ℝ) + 2 := by
      have : (Fam.card : ℝ) ≤ ((2 + n + n : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this; linarith
    exact le_trans h1r hFam_bound
  rcases hProp103 Fam hFam_card with ⟨Rrnd, hRrnd_sub, hRabs_abs, _, _⟩
  let Rres : Finset (Finset V) := Rrnd ∩ G'
  have hRres_subG : Rres ⊆ G := Finset.Subset.trans Finset.inter_subset_left hRrnd_sub
  have hRres_subHsmall : Rres ⊆ Hsmall := by
    intro e he
    have heG := hRres_subG he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heG).1, by have := (Finset.mem_filter.mp heG).2; omega⟩
  have hRres_isB : IsReservoirB p.ρ2 p.ξ ε H Fam Rres := hRabs_abs
  have hU_in_Fam : U ∈ Fam := by simp [Fam]
  have huniv_in_Fam : Finset.univ ∈ Fam := by simp [Fam]
  -- Step 3: Partition Fin n into Cmed, Chuge, Cmain, Cbuff, Cfinal
  let D : ℕ := Nat.floor ((1 - p.ρ2) * ((n : ℝ) - 1))
  let D' : ℕ := Nat.floor (10 * Real.sqrt p.γ2 * (D : ℝ))
  let Chuge : Finset (Fin n) :=
    (Finset.univ.filter (fun c : Fin n => HasHugeInClass p n Sbig φ c)) \ Cmed
  have hChuge_card : (Chuge.card : ℝ) ≤ p.γ2 * (n : ℝ) / 2 := by
    have hle_huge : Chuge.card ≤ (H.filter (fun e => p.β * (n : ℝ) / 4 ≤ (e.card : ℝ))).card := by
      let f : {c // c ∈ Chuge} → {e // e ∈ H.filter (fun e => p.β * (n : ℝ) / 4 ≤ (e.card : ℝ))} :=
        fun c =>
          let hc : HasHugeInClass p n Sbig φ c.1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp c.2).1).2
          let e := Classical.choose hc
          have he := Classical.choose_spec hc
          ⟨e.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp e.2).1, he.2⟩⟩
      have hinj : Function.Injective f := by
        intro c1 c2 heq
        have hval : (Classical.choose (Finset.mem_filter.mp (Finset.mem_sdiff.mp c1.2).1).2).1 =
            (Classical.choose (Finset.mem_filter.mp (Finset.mem_sdiff.mp c2.2).1).2).1 := by
          simpa [f] using congrArg Subtype.val heq
        have hsub : Classical.choose (Finset.mem_filter.mp (Finset.mem_sdiff.mp c1.2).1).2 =
            Classical.choose (Finset.mem_filter.mp (Finset.mem_sdiff.mp c2.2).1).2 :=
          Subtype.ext hval
        have h1 := (Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_sdiff.mp c1.2).1).2).1
        have h2 := (Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_sdiff.mp c2.2).1).2).1
        rw [hsub] at h1
        exact Subtype.ext (h1.symm.trans h2)
      have := Fintype.card_le_of_injective f hinj
      simpa only [Fintype.card_coe] using this
    have hle_r : (Chuge.card : ℝ) ≤ ((H.filter (fun e => p.β * (n : ℝ) / 4 ≤ (e.card : ℝ))).card : ℝ) := by
      exact_mod_cast hle_huge
    exact le_trans hle_r (le_trans (huge_edges_card_le H hlin n hcard p.β hβ_pos hβn_ge8) hhuge_le)
  let Chm : Finset (Fin n) := Chuge ∪ Cmed
  have hChm_card : (Chm.card : ℝ) ≤ (3 * p.γ2 / 2) * (n : ℝ) := by
    have hle : (Chm.card : ℝ) ≤ (Chuge.card : ℝ) + (Cmed.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Chuge Cmed
    linarith
  have hCprev_bound_n : (1 - p.ρ2 + 15 * Real.sqrt p.γ2) * (n : ℝ) ≤ (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right (show 1 - p.ρ2 + 15 * Real.sqrt p.γ2 ≤ 1 by linarith) (le_of_lt hn_pos)
    linarith
  have hroom_main : D ≤ (Finset.univ \ Chm).card := by
    rw [Finset.card_sdiff (Finset.subset_univ Chm), Finset.card_univ, Fintype.card_fin]
    have hle_r : (Chm.card : ℝ) + (D : ℝ) ≤ (n : ℝ) := by
      have hD'0 : (0 : ℝ) ≤ (D' : ℝ) := Nat.cast_nonneg _
      linarith
    have hle_n : Chm.card + D ≤ n := by exact_mod_cast hle_r
    omega
  rcases exists_subset_card (Finset.univ \ Chm) D hroom_main with ⟨Cmain, hCmain_sub, hCmain_card⟩
  have hdisj_Chm_Cmain : Disjoint Chm Cmain :=
    Finset.disjoint_of_subset_right hCmain_sub disjoint_sdiff_self_right
  have hroom_buff : D' ≤ (Finset.univ \ (Chm ∪ Cmain)).card := by
    rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj_Chm_Cmain, hCmain_card]
    have hle_r : (Chm.card : ℝ) + (D : ℝ) + (D' : ℝ) ≤ (n : ℝ) := by linarith
    have hle_n : Chm.card + D + D' ≤ n := by exact_mod_cast hle_r
    omega
  rcases exists_subset_card (Finset.univ \ (Chm ∪ Cmain)) D' hroom_buff with ⟨Cbuff, hCbuff_sub, hCbuff_card⟩
  have hdisj_ChmMain_Cbuff : Disjoint (Chm ∪ Cmain) Cbuff :=
    Finset.disjoint_of_subset_right hCbuff_sub disjoint_sdiff_self_right
  let Cprev : Finset (Fin n) := Chm ∪ Cmain ∪ Cbuff
  let Cfinal : Finset (Fin n) := Finset.univ \ Cprev
  have hCprev_card_eq : Cprev.card = Chm.card + D + D' := by
    rw [Finset.card_union_of_disjoint hdisj_ChmMain_Cbuff,
      Finset.card_union_of_disjoint hdisj_Chm_Cmain, hCmain_card, hCbuff_card]
  have hCprev_le : (Cprev.card : ℝ) ≤ (1 - p.ρ2 + 15 * Real.sqrt p.γ2) * (n : ℝ) := by
    rw [hCprev_card_eq]; push_cast; linarith
  have hCfinal_ge : (p.ρ2 - 15 * Real.sqrt p.γ2) * (n : ℝ) ≤ (Cfinal.card : ℝ) := by
    have h1 : Cfinal.card = n - Cprev.card := by
      rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hle : Cprev.card ≤ n := by
      simpa using Finset.card_le_univ Cprev
    rw [h1, Nat.cast_sub hle]
    linarith
  -- T2: for c ∉ Chm, colClass c ⊆ Hlarge \ Hhuge and |cover(c)| ≤ β n
  have hT2_large : ∀ c, c ∉ Chm → ∀ e ∈ colClass c, p.r0 < e.card := by
    intro c hc e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    have hφe : φ e' = c := (Finset.mem_filter.mp he').2
    have hgt_r1 : p.r1 < e'.1.card := (Finset.mem_filter.mp e'.2).2
    by_contra hle
    push_neg at hle
    have hmed : IsMed p e'.1 := ⟨hgt_r1, hle⟩
    have hin : c ∈ Cmed := hφe ▸ hCmed_med e' hmed
    exact hc (Finset.mem_union_right _ hin)
  have hT2_cov : ∀ c, c ∉ Chm → ((vertsOf (colClass c)).card : ℝ) ≤ p.β * (n : ℝ) := by
    intro c hc
    rw [hcolClass_verts c]
    have hnotCmed : c ∉ Cmed := fun h => hc (Finset.mem_union_right _ h)
    have hnotHuge : ¬ HasHugeInClass p n Sbig φ c := fun h =>
      hc (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩, hnotCmed⟩))
    exact hnonCmed_cov c hnotCmed hnotHuge
  -- Step 5: Extend Chm using Lemma 7.12
  let eChm : Fin Chm.card ≃ {c : Fin n // c ∈ Chm} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Chm)).symm
  let N_hm0 : Fin Chm.card → Finset (Finset V) := fun i => colClass (eChm i).1
  have hN_hm0_ed : IsEdgeDisjointMatchings H.val N_hm0 := by
    refine ⟨fun i => hcolClass_match _, ?_⟩
    exact sum_val_le_of_pairwiseDisjoint H N_hm0 (fun i => hcolClass_subH _)
      (fun i j hij => hcolClass_disj _ _ (fun h => hij (eChm.injective (Subtype.ext h))))
  have hRabs_712 : IsAbsorber p.ρ2 (10 * (3 * p.γ2 / 2)) p.ξ ε H.val Fam Rres :=
    absorber_mono p.ρ2 p.ξ (10 * (3 * p.γ2 / 2)) p.ξ ε H.val Fam Fam Rres hRabs_abs
      (by linarith) Finset.Subset.rfl
  have hN_hm0_abs : ∀ i : Fin Chm.card,
      IsAbsorbableBySmall p.ρ2 ε (3 * p.γ2 / 2) p.κ p.ξ H.val (N_hm0 i) Rres U ∨
      (IsAbsorbableByTyp p.ρ2 ε (3 * p.γ2 / 2) p.κ p.ξ H.val (N_hm0 i) Rres U ∧
        ¬ IsDifficult ε H (N_hm0 i)) := by
    intro i
    have hdisj_R : Disjoint (N_hm0 i) Rres :=
      Finset.disjoint_of_subset_right hRres_subHsmall (hcolClass_disj_Hsmall _)
    have hle_H : (N_hm0 i).val ≤ H.val := Multiset.le_iff_subset (N_hm0 i).nodup |>.mpr (hcolClass_subH _)
    by_cases hcm : (eChm i).1 ∈ Cmed
    · left
      rw [IsAbsorbableBySmall, hU_eq]
      refine ⟨⟨Fam, hU_in_Fam, huniv_in_Fam, hRabs_712⟩, ⟨hle_H, hdisj_R⟩, ?_⟩
      rw [hcolClass_verts, hcard]
      exact le_trans (hCmed_cov _ hcm) (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hn_pos))
    · right
      have hch : (eChm i).1 ∈ Chuge := (Finset.mem_union.mp (eChm i).2).resolve_right hcm
      have hhh : HasHugeInClass p n Sbig φ (eChm i).1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hch).1).2
      refine ⟨?_, hnot_diff _⟩
      rw [IsAbsorbableByTyp, hU_eq]
      refine ⟨⟨Fam, hU_in_Fam, huniv_in_Fam, ?_, ?_, hRabs_712⟩, ⟨hle_H, hdisj_R⟩, ?_⟩
      · rw [hcolClass_verts]; simp [Fam]
      · rw [hcolClass_verts]; simp [Fam]
      · rw [hcard]
        have hsub : ((vertsOf (N_hm0 i) ∩ U).card : ℝ) ≤ ((vertsOf (N_hm0 i)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
        refine le_trans hsub ?_
        rw [hcolClass_verts]
        exact le_trans (hhuge_cov _ hhh) (mul_le_mul_of_nonneg_right hδ_le_ε (le_of_lt hn_pos))
  rcases hLem712 Rres hRres_subG U Finset.Subset.rfl (fun h => absurd hU_le_10ε (not_le.mpr h))
      Chm.card hChm_card N_hm0 hN_hm0_ed hN_hm0_abs with
    ⟨Mhm, hMhm_ed, hMhm_ext, hMhm_cov_if⟩
  rw [if_pos hU_le_10ε] at hMhm_cov_if
  let R2 : Finset (Finset V) := Rres \ Finset.univ.biUnion Mhm
  have hR2_sub : R2 ⊆ Rres := Finset.sdiff_subset
  have hR2_abs : IsAbsorber p.ρ2 (2 * p.γ2) p.ξ ε H.val Fam R2 := by
    have hdeg_diff : ∀ v : V, ((finsetDeg (Rres \ R2) v : ℕ) : ℝ) ≤ (3 * p.γ2 / 2) * (Fintype.card V : ℝ) := by
      intro v
      have hsub_u : Rres \ R2 ⊆ Finset.univ.biUnion Mhm := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
        by_contra hnot
        exact he2 (Finset.mem_sdiff.mpr ⟨he1, hnot⟩)
      have hle : finsetDeg (Rres \ R2) v ≤ Chm.card :=
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub_u))
          (by simpa using finsetDeg_biUnion_matchings_le Finset.univ Mhm (fun i _ => hMhm_ed.1 i) v)
      rw [hcard]
      exact le_trans (Nat.cast_le.mpr hle) hChm_card
    exact absorber_mono p.ρ2 (p.ξ + 3 * p.γ2 / 2) (2 * p.γ2) p.ξ ε H.val Fam Fam R2
      (absorber_sub_deg p.ρ2 p.ξ p.ξ ε H.val Fam Rres R2 (3 * p.γ2 / 2) hRabs_abs hR2_sub hdeg_diff)
      (by linarith) Finset.Subset.rfl
  -- Step 6: Regularise Hsmall \ Rres using Lemma 10.6, then apply Lemma 8.2
  rcases hLem106 Fam huniv_in_Fam Rres ⟨hRres_isB, h3ρ_le_ε⟩ with ⟨s_reg, hHstar_le, hHstar_deg_bd⟩
  let Hstar : Multiset (Finset V) :=
    (Hsmall \ Rres).val + ∑ w : V, Multiset.replicate (s_reg w) ({w} : Finset V)
  let Hreg : Multiset (Finset V) := regularisedHypergraph H
  have hHreg_G : multiGraphPart Hreg = G := multiGraphPart_regularised H
  have hR2_abs_Hreg : IsAbsorber p.ρ2 (2 * p.γ2) p.ξ ε Hreg Fam R2 := by
    simpa [IsAbsorber, hHreg_G, hmgp_H] using hR2_abs
  let eCmain : Fin D ≃ {c : Fin n // c ∈ Cmain} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCmain_card])).symm
  let M_main0 : Fin D → Finset (Finset V) := fun i => colClass (eCmain i).1
  have hMmain0_notChm : ∀ i : Fin D, (eCmain i).1 ∉ Chm := fun i h =>
    Finset.disjoint_left.mp hdisj_Chm_Cmain h (eCmain i).2
  have hHstar_card : ∀ e ∈ Hstar, e.card ≤ p.r1 := by
    intro e he
    simp only [Hstar, Multiset.mem_add, Multiset.mem_sum, Multiset.mem_replicate] at he
    rcases he with he1 | ⟨w, _, _, rfl⟩
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp he1).1).2
    · simp; omega
  have hHstar_deg_D : ∀ w : V, |(multiDeg Hstar w : ℝ) - (D : ℝ)| ≤ 2 * p.β * (D : ℝ) := by
    intro w
    have h1 := hHstar_deg_bd w
    have hfl1 : (D : ℝ) ≤ (1 - p.ρ2) * ((n : ℝ) - 1) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      exact Nat.floor_le (mul_nonneg (by linarith) (by linarith))
    have hfl2 : (1 - p.ρ2) * ((n : ℝ) - 1) - 1 < (D : ℝ) := by
      have := Nat.lt_floor_add_one ((1 - p.ρ2) * ((n : ℝ) - 1))
      linarith
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  have hsum_le_Hreg : (∑ i : Fin D, (M_main0 i).val) + Hstar + R2.val ≤ Hreg := by
    rw [Multiset.le_iff_count]
    intro e
    simp only [Multiset.count_add, Multiset.count_sum']
    by_cases h1 : e.card = 1
    · -- Only singletons can be in Hstar; M_main0 and R2 have card ≥ 2
      have hM0 : ∀ i : Fin D, Multiset.count e (M_main0 i).val = 0 := by
        intro i
        apply Multiset.count_eq_zero_of_not_mem
        intro hm
        have := hge e (hcolClass_subH _ hm)
        omega
      have hR20 : Multiset.count e R2.val = 0 := by
        apply Multiset.count_eq_zero_of_not_mem
        intro hm
        have := (Finset.mem_filter.mp (hRres_subG (hR2_sub hm))).2
        omega
      simp only [hM0, Finset.sum_const_zero, hR20, zero_add, add_zero]
      exact (Multiset.le_iff_count.mp hHstar_le) e
    · -- Card ≠ 1: cannot be a singleton replicate
      have hsing0 : Multiset.count e (∑ w : V, Multiset.replicate (s_reg w) ({w} : Finset V)) = 0 := by
        rw [Multiset.count_sum']
        apply Finset.sum_eq_zero
        intro w _
        rw [Multiset.count_replicate]
        split_ifs with hew
        · subst hew; simp at h1
        · rfl
      have hHstar_cnt : Multiset.count e Hstar = Multiset.count e (Hsmall \ Rres).val := by
        simp [Hstar, hsing0]
      rw [hHstar_cnt]
      have hsum_M : ∑ i : Fin D, Multiset.count e (M_main0 i).val ≤ if e ∈ Sbig then 1 else 0 := by
        split_ifs with heS
        · have := Multiset.le_iff_count.mp
            (sum_val_le_of_pairwiseDisjoint Sbig M_main0 (fun i => hcolClass_sub _)
              (fun i j hij => hcolClass_disj _ _ (fun h => hij (eCmain.injective (Subtype.ext h))))) e
          simpa [Multiset.count_sum', Multiset.count_eq_one_of_mem Sbig.nodup heS] using this
        · exact le_of_eq (Finset.sum_eq_zero (fun i _ =>
            Multiset.count_eq_zero_of_not_mem (fun hm => heS (hcolClass_sub _ hm))))
      have hHreg_ge : Multiset.count e H.val ≤ Multiset.count e Hreg := by
        simp [Hreg, regularisedHypergraph]
      by_cases heH : e ∈ H
      · rw [Multiset.count_eq_one_of_mem H.nodup heH] at hHreg_ge
        by_cases heS : e ∈ Sbig
        · have hnotSm : e ∉ Hsmall \ Rres := by
            intro hm
            have hle := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2
            have hgt := (Finset.mem_filter.mp heS).2
            omega
          have hnotR2 : e ∉ R2 := fun hm =>
            have h2 := (Finset.mem_filter.mp (hRres_subG (hR2_sub hm))).2
            have hgt := (Finset.mem_filter.mp heS).2
            by omega
          rw [Multiset.count_eq_zero_of_not_mem hnotSm, Multiset.count_eq_zero_of_not_mem hnotR2]
          simp only [if_pos heS] at hsum_M
          omega
        · simp only [if_neg heS] at hsum_M
          by_cases heR : e ∈ Rres
          · have hnotSm : e ∉ Hsmall \ Rres := fun hm => (Finset.mem_sdiff.mp hm).2 heR
            rw [Multiset.count_eq_zero_of_not_mem hnotSm]
            have hR2_le1 : Multiset.count e R2.val ≤ 1 := by
              by_cases h : e ∈ R2
              · rw [Multiset.count_eq_one_of_mem R2.nodup h]
              · rw [Multiset.count_eq_zero_of_not_mem h]; omega
            omega
          · have hnotR2 : e ∉ R2 := fun hm => heR (hR2_sub hm)
            rw [Multiset.count_eq_zero_of_not_mem hnotR2]
            have hSm_le1 : Multiset.count e (Hsmall \ Rres).val ≤ 1 := by
              by_cases h : e ∈ Hsmall \ Rres
              · rw [Multiset.count_eq_one_of_mem (Hsmall \ Rres).nodup h]
              · rw [Multiset.count_eq_zero_of_not_mem h]; omega
            omega
      · have hnotS : e ∉ Sbig := fun hm => heH (Finset.mem_filter.mp hm).1
        have hnotSm : e ∉ Hsmall \ Rres := fun hm => heH (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).1
        have hnotR2 : e ∉ R2 := fun hm => heH (Finset.mem_filter.mp (hRres_subG (hR2_sub hm))).1
        simp only [if_neg hnotS] at hsum_M
        rw [Multiset.count_eq_zero_of_not_mem hnotSm, Multiset.count_eq_zero_of_not_mem hnotR2]
        omega
  have hMmain0_cov : ∀ i : Fin D, ((vertsOf (M_main0 i)).card : ℝ) ≤ 2 * p.β * (D : ℝ) := fun i =>
    le_trans (hT2_cov _ (hMmain0_notChm i)) hβn_le_2βD
  have hMmain0_inter : ∀ e ∈ Hstar,
      ((Finset.univ.filter (fun i : Fin D => (e ∩ vertsOf (M_main0 i)).Nonempty)).card : ℝ) ≤
        2 * p.β * (D : ℝ) := by
    intro e he
    let hit := Finset.univ.filter (fun i : Fin D => (e ∩ vertsOf (M_main0 i)).Nonempty)
    have hle_L : hit.card ≤ (H.filter (fun f => p.r0 < f.card ∧ (e ∩ f).Nonempty)).card := by
      have hex : ∀ i ∈ hit, ∃ f ∈ M_main0 i, (e ∩ f).Nonempty := by
        intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨w, hw⟩
        rcases Finset.mem_inter.mp hw with ⟨hwe, hwv⟩
        rcases Finset.mem_biUnion.mp hwv with ⟨f, hf, hwf⟩
        exact ⟨f, hf, ⟨w, Finset.mem_inter.mpr ⟨hwe, hwf⟩⟩⟩
      let pick : {i // i ∈ hit} → {f // f ∈ H.filter (fun f => p.r0 < f.card ∧ (e ∩ f).Nonempty)} :=
        fun i =>
          let f := Classical.choose (hex i.1 i.2)
          have hf := Classical.choose_spec (hex i.1 i.2)
          ⟨f, Finset.mem_filter.mpr ⟨hcolClass_subH _ hf.1, hT2_large _ (hMmain0_notChm i.1) f hf.1, hf.2⟩⟩
      have hinj : Function.Injective pick := by
        intro i1 i2 heq
        have hf1 := (Classical.choose_spec (hex i1.1 i1.2)).1
        have hf2 := (Classical.choose_spec (hex i2.1 i2.2)).1
        have hval : Classical.choose (hex i1.1 i1.2) = Classical.choose (hex i2.1 i2.2) :=
          congrArg Subtype.val heq
        by_contra hne
        have hdisj := hcolClass_disj (eCmain i1.1).1 (eCmain i2.1).1
          (fun h => hne (Subtype.ext (eCmain.injective (Subtype.ext h))))
        exact Finset.disjoint_left.mp hdisj hf1 (hval ▸ hf2)
      have := Fintype.card_le_of_injective pick hinj
      simpa only [Fintype.card_coe] using this
    have hle_r : (hit.card : ℝ) ≤ ((H.filter (fun f => p.r0 < f.card ∧ (e ∩ f).Nonempty)).card : ℝ) := by
      exact_mod_cast hle_L
    have hcl := claim1_2 H hlin p.r0 p.r1 (by omega) e (hHstar_card e he)
    rw [hcard] at hcl
    exact le_trans hle_r (le_trans hcl hclaim82)
  rcases hLem82 U (by rw [hHreg_G]) (fun h => by rw [hHreg_G] at h; exact absurd hU_le_2ε (not_le.mpr h))
      R2 (by rw [hHreg_G]; exact Finset.Subset.trans hR2_sub hRres_subG)
      ⟨Fam, by rw [hHreg_G]; exact hU_in_Fam, huniv_in_Fam, hR2_abs_Hreg⟩
      Hstar hHstar_card hHstar_deg_D M_main0 (fun i => hcolClass_match _) hsum_le_Hreg
      hMmain0_cov hMmain0_inter with
    ⟨MmainStar, hMmainStar_ed, hMmainStar_sup, hMmainStar_diff, hMmainStar_deg, hMmainStar_cov_if⟩
  rw [hHreg_G, if_pos hU_le_2ε] at hMmainStar_cov_if
  -- Strip singletons to get Mmain in H
  let Mmain : Fin D → Finset (Finset V) := fun i => (MmainStar i).filter (fun e => 2 ≤ e.card)
  have hMmain_sub : ∀ i, Mmain i ⊆ MmainStar i := fun i => Finset.filter_subset _ _
  have hMmain_match : ∀ i, IsMatching (Mmain i) := fun i e he f hf hef =>
    hMmainStar_ed.1 i e (hMmain_sub i he) f (hMmain_sub i hf) hef
  have hMmain_sup : ∀ i, M_main0 i ⊆ Mmain i := fun i e he =>
    Finset.mem_filter.mpr ⟨hMmainStar_sup i he, hge e (hcolClass_subH _ he)⟩
  have hMmainStar_new_mem : ∀ (j : Fin D) (e : Finset V), e ∈ MmainStar j → e ∉ M_main0 j →
      e ∈ Hstar + R2.val := by
    intro j e hej hj0
    have hmem_diff : e ∈ MmainStar j \ M_main0 j := Finset.mem_sdiff.mpr ⟨hej, hj0⟩
    have hle : Multiset.count e (∑ k : Fin D, (MmainStar k \ M_main0 k).val) ≤
        Multiset.count e (Hstar + R2.val) := Multiset.le_iff_count.mp hMmainStar_diff e
    have h1 : 1 ≤ Multiset.count e (∑ k : Fin D, (MmainStar k \ M_main0 k).val) := by
      rw [Multiset.count_sum']
      have hi : 1 ≤ Multiset.count e (MmainStar j \ M_main0 j).val := by
        rw [Multiset.count_eq_one_of_mem (MmainStar j \ M_main0 j).nodup hmem_diff]
      exact le_trans hi (Finset.single_le_sum
        (f := fun k : Fin D => Multiset.count e (MmainStar k \ M_main0 k).val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    exact Multiset.count_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (le_trans h1 hle))
  let Hrem : Finset (Finset V) := Hsmall \ (Rres ∪ Finset.univ.biUnion Mmain)
  let R3 : Finset (Finset V) := R2 \ Finset.univ.biUnion Mmain
  have hR3_subR2 : R3 ⊆ R2 := Finset.sdiff_subset
  have hR3_subRres : R3 ⊆ Rres := Finset.Subset.trans hR3_subR2 hR2_sub
  have hR3_abs : IsAbsorber p.ρ2 (10 * (10 * Real.sqrt p.γ2)) p.ξ ε H.val ({Finset.univ, U} : Finset (Finset V)) R3 := by
    have hdeg_diff : ∀ v : V, ((finsetDeg (R2 \ R3) v : ℕ) : ℝ) ≤ (2 * p.γ2) * (Fintype.card V : ℝ) := by
      intro v
      have hsub_u : (R2 \ R3).filter (fun e => v ∈ e) ⊆
          (R2.filter (fun e => v ∈ e)).filter (fun e => ∃ i : Fin D, e ∈ MmainStar i) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heDiff, hve⟩
        rcases Finset.mem_sdiff.mp heDiff with ⟨heR2, hnotR3⟩
        have hinU : e ∈ Finset.univ.biUnion Mmain := by
          by_contra hnot; exact hnotR3 (Finset.mem_sdiff.mpr ⟨heR2, hnot⟩)
        rcases Finset.mem_biUnion.mp hinU with ⟨i, _, hei⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heR2, hve⟩, ⟨i, hMmain_sub i hei⟩⟩
      have h1 : ((finsetDeg (R2 \ R3) v : ℕ) : ℝ) ≤ (2 * p.γ2) * (D : ℝ) :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub_u)) (hMmainStar_deg v).1
      rw [hcard]
      exact le_trans h1 (mul_le_mul_of_nonneg_left hD_le_n (by linarith))
    have hR3_4γ := absorber_sub_deg p.ρ2 (2 * p.γ2) p.ξ ε H.val Fam R2 R3 (2 * p.γ2) hR2_abs hR3_subR2 hdeg_diff
    have h4γ_le : 2 * p.γ2 + 2 * p.γ2 ≤ 10 * (10 * Real.sqrt p.γ2) := by
      have hsqrt : p.γ2 ≤ Real.sqrt p.γ2 := by
        have hle1 : p.γ2 ≤ 1 := by
          have : 15 * Real.sqrt p.γ2 ≤ 1 := by linarith
          have hsq : Real.sqrt p.γ2 ≤ 1 := by linarith
          have := mul_self_le_mul_self (Real.sqrt_nonneg p.γ2) hsq
          rwa [Real.mul_self_sqrt (le_of_lt hγ2_pos), one_mul] at this
        have := Real.le_sqrt_of_sq_le (by nlinarith only [hγ2_pos, hle1] : p.γ2 ^ 2 ≤ p.γ2)
        exact this
      linarith
    have hFam_sub : ({Finset.univ, U} : Finset (Finset V)) ⊆ Fam := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact huniv_in_Fam
      · exact hU_in_Fam
    exact absorber_mono p.ρ2 (2 * p.γ2 + 2 * p.γ2) (10 * (10 * Real.sqrt p.γ2)) p.ξ ε H.val Fam
      {Finset.univ, U} R3 hR3_4γ h4γ_le hFam_sub
  -- Step 7: Apply Lemma 8.3 to Cbuff and Hrem
  let eCbuff : Fin D' ≃ {c : Fin n // c ∈ Cbuff} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCbuff_card])).symm
  let M_buff0 : Fin D' → Finset (Finset V) := fun i => colClass (eCbuff i).1
  have hMbuff0_notChm : ∀ i : Fin D', (eCbuff i).1 ∉ Chm := fun i h =>
    Finset.disjoint_left.mp hdisj_ChmMain_Cbuff (Finset.mem_union_left _ h) (eCbuff i).2
  have hMbuff0_ed : IsEdgeDisjointMatchings H.val M_buff0 := by
    refine ⟨fun i => hcolClass_match _, ?_⟩
    exact sum_val_le_of_pairwiseDisjoint H M_buff0 (fun i => hcolClass_subH _)
      (fun i j hij => hcolClass_disj _ _ (fun h => hij (eCbuff.injective (Subtype.ext h))))
  have hMbuff0_cov : ∀ i : Fin D', ((vertsOf (M_buff0 i)).card : ℝ) ≤ (10 * Real.sqrt p.γ2) * (n : ℝ) / 2 := fun i =>
    le_trans (hT2_cov _ (hMbuff0_notChm i))
      (by have := mul_le_mul_of_nonneg_right hβ_le_5sqrt (le_of_lt hn_pos); linarith)
  have hR3_disj_Mbuff0 : Disjoint R3 (Finset.univ.biUnion M_buff0) := by
    rw [Finset.disjoint_left]
    intro e heR heU
    rcases Finset.mem_biUnion.mp heU with ⟨i, _, hei⟩
    exact Finset.disjoint_left.mp (hcolClass_disj_Hsmall _) hei (hRres_subHsmall (hR3_subRres heR))
  have hHrem_subH : Hrem ⊆ H := fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
  have hHrem_disj_R3 : Disjoint Hrem R3 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_sdiff.mp he1).2 (Finset.mem_union_left _ (hR3_subRres he2))
  have hHrem_disj_Mbuff0 : Disjoint Hrem (Finset.univ.biUnion M_buff0) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_biUnion.mp he2 with ⟨i, _, hei⟩
    exact Finset.disjoint_left.mp (hcolClass_disj_Hsmall _) hei (Finset.mem_sdiff.mp he1).1
  have hHrem_deg : ∀ w : V, (finsetDeg Hrem w : ℝ) ≤ (10 * Real.sqrt p.γ2) ^ 2 * (D : ℝ) / 20 := by
    intro w
    have hsub_cnt : Hrem.val ≤ Hstar - ∑ i : Fin D, (MmainStar i \ M_main0 i).val := by
      rw [Multiset.le_iff_count]
      intro e
      by_cases he : e ∈ Hrem
      · rw [Multiset.count_eq_one_of_mem Hrem.nodup he]
        have heSm : e ∈ Hsmall \ Rres := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp he).1, fun h => (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ h)⟩
        have hcnt_Hstar : 1 ≤ Multiset.count e Hstar := by
          simp only [Hstar, Multiset.count_add]
          rw [Multiset.count_eq_one_of_mem (Hsmall \ Rres).nodup heSm]
          omega
        have hcnt_sum : Multiset.count e (∑ i : Fin D, (MmainStar i \ M_main0 i).val) = 0 := by
          rw [Multiset.count_sum']
          apply Finset.sum_eq_zero
          intro i _
          apply Multiset.count_eq_zero_of_not_mem
          intro hm
          have he2 : 2 ≤ e.card := hge e (hHrem_subH he)
          have heMmain : e ∈ Mmain i := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hm).1, he2⟩
          exact (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, heMmain⟩))
        rw [Multiset.count_sub, hcnt_sum]
        omega
      · rw [Multiset.count_eq_zero_of_not_mem he]; omega
    have hdeg_le : finsetDeg Hrem w ≤ multiDeg (Hstar - ∑ i : Fin D, (MmainStar i \ M_main0 i).val) w :=
      Multiset.card_le_card (Multiset.filter_le_filter _ hsub_cnt)
    have h2 : (finsetDeg Hrem w : ℝ) ≤ (2 * p.γ2) * (D : ℝ) :=
      le_trans (Nat.cast_le.mpr hdeg_le) (hMmainStar_deg w).2
    have hsq : (10 * Real.sqrt p.γ2) ^ 2 / 20 = 5 * p.γ2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hγ2_pos)]
      ring
    have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
    have hle : (2 * p.γ2) * (D : ℝ) ≤ (5 * p.γ2) * (D : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hD0
    rw [show (10 * Real.sqrt p.γ2) ^ 2 * (D : ℝ) / 20 = ((10 * Real.sqrt p.γ2) ^ 2 / 20) * (D : ℝ) by ring, hsq]
    exact le_trans h2 hle
  have hHrem_card : ∀ e ∈ Hrem, e.card ≤ p.r1 := fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  have hHrem_inter : ∀ e ∈ Hrem,
      ((Finset.univ.filter (fun i : Fin D' => (e ∩ vertsOf (M_buff0 i)).Nonempty)).card : ℝ) ≤
        (10 * Real.sqrt p.γ2) ^ 2 * (D : ℝ) / 100 := by
    intro e he
    let hit := Finset.univ.filter (fun i : Fin D' => (e ∩ vertsOf (M_buff0 i)).Nonempty)
    have hle_L : hit.card ≤ (H.filter (fun f => p.r0 < f.card ∧ (e ∩ f).Nonempty)).card := by
      have hex : ∀ i ∈ hit, ∃ f ∈ M_buff0 i, (e ∩ f).Nonempty := by
        intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨w, hw⟩
        rcases Finset.mem_inter.mp hw with ⟨hwe, hwv⟩
        rcases Finset.mem_biUnion.mp hwv with ⟨f, hf, hwf⟩
        exact ⟨f, hf, ⟨w, Finset.mem_inter.mpr ⟨hwe, hwf⟩⟩⟩
      let pick : {i // i ∈ hit} → {f // f ∈ H.filter (fun f => p.r0 < f.card ∧ (e ∩ f).Nonempty)} :=
        fun i =>
          let f := Classical.choose (hex i.1 i.2)
          have hf := Classical.choose_spec (hex i.1 i.2)
          ⟨f, Finset.mem_filter.mpr ⟨hcolClass_subH _ hf.1, hT2_large _ (hMbuff0_notChm i.1) f hf.1, hf.2⟩⟩
      have hinj : Function.Injective pick := by
        intro i1 i2 heq
        have hf1 := (Classical.choose_spec (hex i1.1 i1.2)).1
        have hf2 := (Classical.choose_spec (hex i2.1 i2.2)).1
        have hval : Classical.choose (hex i1.1 i1.2) = Classical.choose (hex i2.1 i2.2) :=
          congrArg Subtype.val heq
        by_contra hne
        have hdisj := hcolClass_disj (eCbuff i1.1).1 (eCbuff i2.1).1
          (fun h => hne (Subtype.ext (eCbuff.injective (Subtype.ext h))))
        exact Finset.disjoint_left.mp hdisj hf1 (hval ▸ hf2)
      have := Fintype.card_le_of_injective pick hinj
      simpa only [Fintype.card_coe] using this
    have hle_r : (hit.card : ℝ) ≤ ((H.filter (fun f => p.r0 < f.card ∧ (e ∩ f).Nonempty)).card : ℝ) := by
      exact_mod_cast hle_L
    have hcl := claim1_2 H hlin p.r0 p.r1 (by omega) e (hHrem_card e he)
    rw [hcard] at hcl
    exact le_trans hle_r (le_trans hcl hclaim83)
  rcases hLem83 M_buff0 hMbuff0_ed hMbuff0_cov R3 (Finset.Subset.trans hR3_subRres hRres_subG)
      hR3_disj_Mbuff0 hR3_abs Hrem hHrem_subH hHrem_disj_R3 hHrem_disj_Mbuff0
      hHrem_deg hHrem_card hHrem_inter U Finset.Subset.rfl
      (fun h => absurd hU_le_10ε (not_le.mpr h)) with
    ⟨Mbuff, hMbuff_ed, hMbuff_ext, hHrem_cov, hMbuff_cov_if⟩
  rw [if_pos hU_le_10ε] at hMbuff_cov_if
  -- Step 8 & 9: Assemble Mprev, Rfinal, Hfinal, and prove Δ(Hfinal) ≤ |Cfinal| - 1
  let MprevEdges : Finset (Finset V) :=
    Finset.univ.biUnion Mhm ∪ Finset.univ.biUnion Mmain ∪ Finset.univ.biUnion Mbuff
  let Rfinal : Finset (Finset V) := Rres \ MprevEdges
  let CfinalEdges : Finset (Finset V) := Cfinal.biUnion colClass
  let Hfinal : Finset (Finset V) := Rfinal ∪ CfinalEdges
  -- Every edge of H is either in MprevEdges or in Hfinal
  have hH_cov_split : ∀ e ∈ H, e ∈ MprevEdges ∨ e ∈ Hfinal := by
    intro e heH
    by_cases hsm : e.card ≤ p.r1
    · have heSm : e ∈ Hsmall := Finset.mem_filter.mpr ⟨heH, hsm⟩
      by_cases heR : e ∈ Rres
      · by_cases heM : e ∈ MprevEdges
        · exact Or.inl heM
        · exact Or.inr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heR, heM⟩))
      · by_cases heMain : e ∈ Finset.univ.biUnion Mmain
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ heMain))
        · have heRem : e ∈ Hrem := Finset.mem_sdiff.mpr ⟨heSm, fun h => by
            rcases Finset.mem_union.mp h with h1 | h2
            · exact heR h1
            · exact heMain h2⟩
          rcases Finset.mem_biUnion.mp (hHrem_cov heRem) with ⟨i, _, hi⟩
          exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (Finset.mem_sdiff.mp hi).1⟩))
    · push_neg at hsm
      have heS : e ∈ Sbig := Finset.mem_filter.mpr ⟨heH, hsm⟩
      let c := φ ⟨e, heS⟩
      have hec : e ∈ colClass c :=
        Finset.mem_image.mpr ⟨⟨e, heS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      by_cases hc : c ∈ Cprev
      · left
        rcases Finset.mem_union.mp hc with h1 | hcB
        · rcases Finset.mem_union.mp h1 with hcH | hcM
          · let i := eChm.symm ⟨c, hcH⟩
            have hi : e ∈ Mhm i := (hMhm_ext i).1 (by simpa [N_hm0, i] using hec)
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩))
          · let i := eCmain.symm ⟨c, hcM⟩
            have hi : e ∈ Mmain i := hMmain_sup i (by simpa [M_main0, i] using hec)
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩))
        · let i := eCbuff.symm ⟨c, hcB⟩
          have hi : e ∈ Mbuff i := (hMbuff_ext i).1 (by simpa [M_buff0, i] using hec)
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
      · right
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩, hec⟩)
  -- Rfinal and CfinalEdges are disjoint (Rfinal ⊆ Hsmall, CfinalEdges ⊆ Sbig)
  have hdisj_Rfin_Cfin : Disjoint Rfinal CfinalEdges := by
    rw [Finset.disjoint_left]
    intro e heR heC
    rcases Finset.mem_biUnion.mp heC with ⟨c, _, hec⟩
    exact Finset.disjoint_left.mp (hcolClass_disj_Hsmall c) hec (hRres_subHsmall (Finset.mem_sdiff.mp heR).1)
  -- CfinalEdges is disjoint from MprevEdges (because Mhm/Mmain/Mbuff only add edges in Hsmall)
  have hdisj_Cfin_Mprev : Disjoint CfinalEdges MprevEdges := by
    rw [Finset.disjoint_left]
    intro e heC heM
    rcases Finset.mem_biUnion.mp heC with ⟨c, hc, hec⟩
    have hc_not : c ∉ Cprev := (Finset.mem_sdiff.mp hc).2
    have hnotSm : e ∉ Hsmall := fun h => Finset.disjoint_left.mp (hcolClass_disj_Hsmall c) hec h
    rcases Finset.mem_union.mp heM with h1 | hB
    · rcases Finset.mem_union.mp h1 with hH | hM
      · rcases Finset.mem_biUnion.mp hH with ⟨i, _, hei⟩
        by_cases h0 : e ∈ N_hm0 i
        · have heq : c = (eChm i).1 := by
            by_contra hne
            exact Finset.disjoint_left.mp (hcolClass_disj c (eChm i).1 hne) hec h0
          exact hc_not (Finset.mem_union_left _ (Finset.mem_union_left _ (heq ▸ (eChm i).2)))
        · exact hnotSm (hRres_subHsmall ((hMhm_ext i).2 (Finset.mem_sdiff.mpr ⟨hei, h0⟩)))
      · rcases Finset.mem_biUnion.mp hM with ⟨i, _, hei⟩
        by_cases h0 : e ∈ M_main0 i
        · have heq : c = (eCmain i).1 := by
            by_contra hne
            exact Finset.disjoint_left.mp (hcolClass_disj c (eCmain i).1 hne) hec h0
          exact hc_not (Finset.mem_union_left _ (Finset.mem_union_right _ (heq ▸ (eCmain i).2)))
        · have hmem : e ∈ Hstar + R2.val := hMmainStar_new_mem i e (hMmain_sub i hei) h0
          rcases Multiset.mem_add.mp hmem with hHs | hR2
          · exact hnotSm (Finset.mem_filter.mpr ⟨hcolClass_subH c hec, hHstar_card e hHs⟩)
          · exact hnotSm (hRres_subHsmall (hR2_sub hR2))
    · rcases Finset.mem_biUnion.mp hB with ⟨i, _, hei⟩
      by_cases h0 : e ∈ M_buff0 i
      · have heq : c = (eCbuff i).1 := by
          by_contra hne
          exact Finset.disjoint_left.mp (hcolClass_disj c (eCbuff i).1 hne) hec h0
        exact hc_not (Finset.mem_union_right _ (heq ▸ (eCbuff i).2))
      · have hmem := (hMbuff_ext i).2 (Finset.mem_sdiff.mpr ⟨hei, h0⟩)
        rcases Finset.mem_union.mp hmem with hHr | hR3
        · exact hnotSm (Finset.mem_sdiff.mp hHr).1
        · exact hnotSm (hRres_subHsmall (hR3_subRres hR3))
  -- Define Cw w := {c ∈ Cfinal | w ∈ cover(c)}
  let Cw : V → Finset (Fin n) := fun w => Cfinal.filter (fun c => w ∈ cover Sbig φ c)
  have hCw_sub : ∀ w, Cw w ⊆ Cfinal := fun w => Finset.filter_subset _ _
  have hCw_eq_deg : ∀ w, (Cw w).card = finsetDeg CfinalEdges w := by
    intro w
    have hwc_of : ∀ c ∈ Cw w, w ∈ vertsOf (colClass c) := fun c hc => by
      rw [hcolClass_verts]; exact (Finset.mem_filter.mp hc).2
    let f : {c // c ∈ Cw w} → {e // e ∈ CfinalEdges.filter (fun e => w ∈ e)} := fun c =>
      let e := Classical.choose (Finset.mem_biUnion.mp (hwc_of c.1 c.2))
      have he := Classical.choose_spec (Finset.mem_biUnion.mp (hwc_of c.1 c.2))
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c.1, (Finset.mem_filter.mp c.2).1, he.1⟩, he.2⟩⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro c1 c2 heq
        have he1 := (Classical.choose_spec (Finset.mem_biUnion.mp (hwc_of c1.1 c1.2))).1
        have he2 := (Classical.choose_spec (Finset.mem_biUnion.mp (hwc_of c2.1 c2.2))).1
        have hval : Classical.choose (Finset.mem_biUnion.mp (hwc_of c1.1 c1.2)) =
            Classical.choose (Finset.mem_biUnion.mp (hwc_of c2.1 c2.2)) :=
          congrArg Subtype.val heq
        by_contra hne
        exact Finset.disjoint_left.mp (hcolClass_disj c1.1 c2.1 (fun h => hne (Subtype.ext h))) he1 (hval ▸ he2)
      · intro e
        rcases Finset.mem_filter.mp e.2 with ⟨heC, hwe⟩
        rcases Finset.mem_biUnion.mp heC with ⟨c, hc, hec⟩
        have hwc : c ∈ Cw w := Finset.mem_filter.mpr ⟨hc, by rw [← hcolClass_verts]; exact Finset.mem_biUnion.mpr ⟨e.1, hec, hwe⟩⟩
        refine ⟨⟨c, hwc⟩, Subtype.ext ?_⟩
        have he_spec := Classical.choose_spec (Finset.mem_biUnion.mp (hwc_of c hwc))
        by_contra hne
        have hdisj := hcolClass_match c _ he_spec.1 e.1 hec hne
        exact Finset.disjoint_left.mp hdisj he_spec.2 hwe
    have := Fintype.card_of_bijective hbij
    simpa only [finsetDeg, Fintype.card_coe] using this
  -- Bound |Cw w| ≤ n / r0 ≤ 2 δ n
  have hCw_bound_r0 : ∀ w : V, ((Cw w).card : ℝ) ≤ (n : ℝ) / (p.r0 : ℝ) := by
    intro w
    rw [hCw_eq_deg w]
    have hsub_L : CfinalEdges.filter (fun e => w ∈ e) ⊆ H.filter (fun e => p.r0 < e.card ∧ w ∈ e) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heC, hwe⟩
      rcases Finset.mem_biUnion.mp heC with ⟨c, hc, hec⟩
      have hc_not : c ∉ Chm := fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      exact Finset.mem_filter.mpr ⟨hcolClass_subH c hec, hT2_large c hc_not e hec, hwe⟩
    have hnat : p.r0 * finsetDeg CfinalEdges w ≤ n := by
      calc p.r0 * finsetDeg CfinalEdges w
          ≤ p.r0 * (H.filter (fun e => p.r0 < e.card ∧ w ∈ e)).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hsub_L)
        _ ≤ Fintype.card V - 1 := deg_large_le H hlin p.r0 (by omega) w
        _ ≤ n := by omega
    have hr0_pos : (0 : ℝ) < (p.r0 : ℝ) := by exact_mod_cast (show 0 < p.r0 by omega)
    rw [le_div_iff₀ hr0_pos, mul_comm]
    exact_mod_cast hnat
  -- Step 9: Prove finsetDeg Rfinal w ≤ Cfinal.card - (Cw w).card for every w : V
  have hdeg_Rfinal_le : ∀ w : V, finsetDeg Rfinal w ≤ Cfinal.card - (Cw w).card := by
    intro w
    have hsum_deg : finsetDeg Rfinal w + (Cw w).card = finsetDeg Hfinal w := by
      rw [hCw_eq_deg w]
      simp only [finsetDeg, Hfinal, Finset.filter_union]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_Rfin_Cfin)]
    suffices hHf : finsetDeg Hfinal w ≤ Cfinal.card - 1 by omega
    by_cases hwU : w ∈ U
    · -- w ∈ U: use PerfectCoverage U on Mhm, MmainStar, Mbuff and (11.24)
      -- Count how many real edges in H incident to w are in MprevEdges:
      -- At least Chm.card + D + D' - (n - 3 - finsetDeg H w)
      -- Because Mhm, Mmain, Mbuff are pairwise edge-disjoint (let's verify!)
      have hdisj_hm_main : Disjoint (Finset.univ.biUnion Mhm) (Finset.univ.biUnion Mmain) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_biUnion.mp he1 with ⟨i, _, hei⟩
        rcases Finset.mem_biUnion.mp he2 with ⟨j, _, hej⟩
        by_cases hi0 : e ∈ N_hm0 i
        · by_cases hj0 : e ∈ M_main0 j
          · exact Finset.disjoint_left.mp (hcolClass_disj (eChm i).1 (eCmain j).1 (fun h =>
              Finset.disjoint_left.mp hdisj_Chm_Cmain (eChm i).2 (h ▸ (eCmain j).2))) hi0 hj0
          · have hmem : e ∈ Hstar + R2.val := hMmainStar_new_mem j e (hMmain_sub j hej) hj0
            rcases Multiset.mem_add.mp hmem with hHs | hR2
            · exact Finset.disjoint_left.mp (hcolClass_disj_Hsmall _) hi0
                (Finset.mem_filter.mpr ⟨hcolClass_subH _ hi0, hHstar_card e hHs⟩)
            · exact Finset.disjoint_left.mp (hcolClass_disj_Hsmall _) hi0 (hRres_subHsmall (hR2_sub hR2))
        · have heRres : e ∈ Rres := (hMhm_ext i).2 (Finset.mem_sdiff.mpr ⟨hei, hi0⟩)
          by_cases hj0 : e ∈ M_main0 j
          · exact Finset.disjoint_left.mp (hcolClass_disj_Hsmall _) hj0 (hRres_subHsmall heRres)
          · have hmem : e ∈ Hstar + R2.val := hMmainStar_new_mem j e (hMmain_sub j hej) hj0
            rcases Multiset.mem_add.mp hmem with hHs | hR2
            · simp only [Hstar, Multiset.mem_add, Multiset.mem_sum, Multiset.mem_replicate] at hHs
              rcases hHs with hSm | ⟨u, _, _, rfl⟩
              · exact (Finset.mem_sdiff.mp hSm).2 heRres
              · have := (Finset.mem_filter.mp (hRres_subG heRres)).2; simp at this
            · exact (Finset.mem_sdiff.mp hR2).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hei⟩)
      have hdisj_hmMain_buff : Disjoint (Finset.univ.biUnion Mhm ∪ Finset.univ.biUnion Mmain) (Finset.univ.biUnion Mbuff) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_biUnion.mp he2 with ⟨k, _, hek⟩
        by_cases hk0 : e ∈ M_buff0 k
        · rcases Finset.mem_union.mp he1 with hH | hM
          · rcases Finset.mem_biUnion.mp hH with ⟨i, _, hei⟩
            by_cases hi0 : e ∈ N_hm0 i
            · exact Finset.disjoint_left.mp (hcolClass_disj (eChm i).1 (eCbuff k).1 (fun h =>
                Finset.disjoint_left.mp hdisj_ChmMain_Cbuff (Finset.mem_union_left _ (eChm i).2) (h ▸ (eCbuff k).2))) hi0 hk0
            · exact Finset.disjoint_left.mp (hcolClass_disj_Hsmall _) hk0
                (hRres_subHsmall ((hMhm_ext i).2 (Finset.mem_sdiff.mpr ⟨hei, hi0⟩)))
          · rcases Finset.mem_biUnion.mp hM with ⟨j, _, hej⟩
            by_cases hj0 : e ∈ M_main0 j
            · exact Finset.disjoint_left.mp (hcolClass_disj (eCmain j).1 (eCbuff k).1 (fun h =>
                Finset.disjoint_left.mp hdisj_ChmMain_Cbuff (Finset.mem_union_right _ (eCmain j).2) (h ▸ (eCbuff k).2))) hj0 hk0
            · have hmem : e ∈ Hstar + R2.val := hMmainStar_new_mem j e (hMmain_sub j hej) hj0
              rcases Multiset.mem_add.mp hmem with hHs | hR2
              · exact Finset.disjoint_left.mp (hcolClass_disj_Hsmall _) hk0
                  (Finset.mem_filter.mpr ⟨hcolClass_subH _ hk0, hHstar_card e hHs⟩)
              · exact Finset.disjoint_left.mp (hcolClass_disj_Hsmall _) hk0 (hRres_subHsmall (hR2_sub hR2))
        · have hmem := (hMbuff_ext k).2 (Finset.mem_sdiff.mpr ⟨hek, hk0⟩)
          rcases Finset.mem_union.mp hmem with hHr | hR3
          · rcases Finset.mem_union.mp he1 with hH | hM
            · rcases Finset.mem_biUnion.mp hH with ⟨i, _, hei⟩
              by_cases hi0 : e ∈ N_hm0 i
              · exact Finset.disjoint_left.mp (hcolClass_disj_Hsmall _) hi0 (Finset.mem_sdiff.mp hHr).1
              · exact (Finset.mem_sdiff.mp hHr).2 (Finset.mem_union_left _ ((hMhm_ext i).2 (Finset.mem_sdiff.mpr ⟨hei, hi0⟩)))
            · exact (Finset.mem_sdiff.mp hHr).2 (Finset.mem_union_right _ hM)
          · rcases Finset.mem_union.mp he1 with hH | hM
            · exact (Finset.mem_sdiff.mp (hR3_subR2 hR3)).2 hH
            · exact (Finset.mem_sdiff.mp hR3).2 hM
      -- Each Mhm i, Mbuff i covers w with a distinct edge; MmainStar i covers w with either a distinct edge in Mmain i or {w}
      have hdeg_hm : Chm.card ≤ finsetDeg (Finset.univ.biUnion Mhm) w := by
        have hex : ∀ i : Fin Chm.card, ∃ e ∈ Mhm i, w ∈ e := fun i =>
          Finset.mem_biUnion.mp (hMhm_cov_if i hwU)
        let f : Fin Chm.card → {e // e ∈ (Finset.univ.biUnion Mhm).filter (fun e => w ∈ e)} := fun i =>
          ⟨Classical.choose (hex i), Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (Classical.choose_spec (hex i)).1⟩,
             (Classical.choose_spec (hex i)).2⟩⟩
        have hinj : Function.Injective f := by
          intro i j heq
          by_contra hne
          have hi := (Classical.choose_spec (hex i)).1
          have hj := (Classical.choose_spec (hex j)).1
          have hval : Classical.choose (hex i) = Classical.choose (hex j) := congrArg Subtype.val heq
          have hcnt : 2 ≤ Multiset.count (Classical.choose (hex i)) H.val := by
            have hle := Multiset.le_iff_count.mp hMhm_ed.2 (Classical.choose (hex i))
            rw [Multiset.count_sum'] at hle
            have h2 : Multiset.count (Classical.choose (hex i)) (Mhm i).val +
                Multiset.count (Classical.choose (hex i)) (Mhm j).val ≤
                ∑ k : Fin Chm.card, Multiset.count (Classical.choose (hex i)) (Mhm k).val := by
              have hsub : ({i, j} : Finset (Fin Chm.card)) ⊆ Finset.univ := Finset.subset_univ _
              have hsum := Finset.sum_le_sum_of_subset_of_nonneg
                (f := fun k => Multiset.count (Classical.choose (hex i)) (Mhm k).val)
                hsub (fun _ _ _ => Nat.zero_le _)
              rw [Finset.sum_pair hne] at hsum
              exact hsum
            rw [Multiset.count_eq_one_of_mem (Mhm i).nodup hi,
              Multiset.count_eq_one_of_mem (Mhm j).nodup (hval ▸ hj)] at h2
            omega
          have hle1 : Multiset.count (Classical.choose (hex i)) H.val ≤ 1 := by
            by_cases h : Classical.choose (hex i) ∈ H
            · rw [Multiset.count_eq_one_of_mem H.nodup h]
            · rw [Multiset.count_eq_zero_of_not_mem h]; omega
          omega
        simpa only [finsetDeg, Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hinj
      have hdeg_buff : D' ≤ finsetDeg (Finset.univ.biUnion Mbuff) w := by
        have hex : ∀ i : Fin D', ∃ e ∈ Mbuff i, w ∈ e := fun i =>
          Finset.mem_biUnion.mp (hMbuff_cov_if i hwU)
        let f : Fin D' → {e // e ∈ (Finset.univ.biUnion Mbuff).filter (fun e => w ∈ e)} := fun i =>
          ⟨Classical.choose (hex i), Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (Classical.choose_spec (hex i)).1⟩,
             (Classical.choose_spec (hex i)).2⟩⟩
        have hinj : Function.Injective f := by
          intro i j heq
          by_contra hne
          have hi := (Classical.choose_spec (hex i)).1
          have hj := (Classical.choose_spec (hex j)).1
          have hval : Classical.choose (hex i) = Classical.choose (hex j) := congrArg Subtype.val heq
          have hcnt : 2 ≤ Multiset.count (Classical.choose (hex i)) H.val := by
            have hle : Multiset.count (Classical.choose (hex i)) (∑ k : Fin D', (Mbuff k).val) ≤
                Multiset.count (Classical.choose (hex i)) H.val :=
              Multiset.le_iff_count.mp hMbuff_ed.2 (Classical.choose (hex i))
            rw [Multiset.count_sum'] at hle
            have h2 : Multiset.count (Classical.choose (hex i)) (Mbuff i).val +
                Multiset.count (Classical.choose (hex i)) (Mbuff j).val ≤
                ∑ k : Fin D', Multiset.count (Classical.choose (hex i)) (Mbuff k).val := by
              have hsum := Finset.sum_le_sum_of_subset_of_nonneg
                (f := fun k => Multiset.count (Classical.choose (hex i)) (Mbuff k).val)
                (Finset.subset_univ ({i, j} : Finset (Fin D')))
                (fun _ _ _ => Nat.zero_le _)
              rw [Finset.sum_pair hne] at hsum; exact hsum
            rw [Multiset.count_eq_one_of_mem (Mbuff i).nodup hi,
              Multiset.count_eq_one_of_mem (Mbuff j).nodup (hval ▸ hj)] at h2
            omega
          have hle1 : Multiset.count (Classical.choose (hex i)) H.val ≤ 1 := by
            by_cases h : Classical.choose (hex i) ∈ H
            · rw [Multiset.count_eq_one_of_mem H.nodup h]
            · rw [Multiset.count_eq_zero_of_not_mem h]; omega
          omega
        simpa only [finsetDeg, Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hinj
      have hdeg_main : D ≤ finsetDeg (Finset.univ.biUnion Mmain) w + (n - 3 - finsetDeg H w) := by
        let singIdx := Finset.univ.filter (fun i : Fin D => ({w} : Finset V) ∈ MmainStar i)
        have hsing_le : singIdx.card ≤ n - 3 - finsetDeg H w := by
          have hle : Multiset.count ({w} : Finset V) (∑ i : Fin D, (MmainStar i).val) ≤
              Multiset.count ({w} : Finset V) Hreg :=
            Multiset.le_iff_count.mp hMmainStar_ed.2 ({w} : Finset V)
          rw [Multiset.count_sum'] at hle
          have hcnt_Hreg : Multiset.count ({w} : Finset V) Hreg = n - 3 - finsetDeg H w := by
            simp only [Hreg, regularisedHypergraph, Multiset.count_add, Multiset.count_sum']
            have hH0 : Multiset.count ({w} : Finset V) H.val = 0 := by
              apply Multiset.count_eq_zero_of_not_mem
              intro hm; have := hge {w} hm; simp at this
            rw [hH0, zero_add, Finset.sum_eq_single w]
            · simp [Multiset.count_replicate, hcard]
            · intro u _ huw
              rw [Multiset.count_replicate, if_neg]
              intro h; exact huw (Finset.singleton_injective h)
            · intro hw; exact absurd (Finset.mem_univ w) hw
          have hsum_ge : singIdx.card ≤ ∑ i : Fin D, Multiset.count ({w} : Finset V) (MmainStar i).val := by
            calc singIdx.card = ∑ _i ∈ singIdx, 1 := by simp
              _ ≤ ∑ i ∈ singIdx, Multiset.count ({w} : Finset V) (MmainStar i).val := by
                  apply Finset.sum_le_sum; intro i hi
                  rw [Multiset.count_eq_one_of_mem (MmainStar i).nodup (Finset.mem_filter.mp hi).2]
              _ ≤ ∑ i : Fin D, Multiset.count ({w} : Finset V) (MmainStar i).val :=
                  Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          omega
        let realIdx := Finset.univ \ singIdx
        have hreal_le : realIdx.card ≤ finsetDeg (Finset.univ.biUnion Mmain) w := by
          have hex : ∀ i ∈ realIdx, ∃ e ∈ Mmain i, w ∈ e := by
            intro i hi
            rcases Finset.mem_biUnion.mp (hMmainStar_cov_if i hwU) with ⟨e, hei, hwe⟩
            have hne_sing : e ≠ {w} := by
              intro h; subst h
              exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei⟩)
            have he2 : 2 ≤ e.card := by
              have hmem_Hreg : e ∈ Hreg := Multiset.mem_of_le hMmainStar_ed.2
                (Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hei⟩)
              simp only [Hreg, regularisedHypergraph, Multiset.mem_add, Multiset.mem_sum,
                Multiset.mem_replicate] at hmem_Hreg
              rcases hmem_Hreg with heH | ⟨u, _, _, rfl⟩
              · exact hge e heH
              · exfalso
                have : w = u := Finset.mem_singleton.mp hwe
                subst this; exact hne_sing rfl
            exact ⟨e, Finset.mem_filter.mpr ⟨hei, he2⟩, hwe⟩
          let f : {i // i ∈ realIdx} → {e // e ∈ (Finset.univ.biUnion Mmain).filter (fun e => w ∈ e)} :=
            fun i =>
              ⟨Classical.choose (hex i.1 i.2), Finset.mem_filter.mpr
                ⟨Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ i.1, (Classical.choose_spec (hex i.1 i.2)).1⟩,
                 (Classical.choose_spec (hex i.1 i.2)).2⟩⟩
          have hinj : Function.Injective f := by
            intro i j heq
            by_contra hne
            have hi := (Classical.choose_spec (hex i.1 i.2)).1
            have hj := (Classical.choose_spec (hex j.1 j.2)).1
            have hval : Classical.choose (hex i.1 i.2) = Classical.choose (hex j.1 j.2) :=
              congrArg Subtype.val heq
            have h2card : 2 ≤ (Classical.choose (hex i.1 i.2)).card := (Finset.mem_filter.mp hi).2
            have hle : Multiset.count (Classical.choose (hex i.1 i.2)) (∑ k : Fin D, (MmainStar k).val) ≤
                Multiset.count (Classical.choose (hex i.1 i.2)) Hreg :=
              Multiset.le_iff_count.mp hMmainStar_ed.2 (Classical.choose (hex i.1 i.2))
            rw [Multiset.count_sum'] at hle
            have h2 : 2 ≤ ∑ k : Fin D, Multiset.count (Classical.choose (hex i.1 i.2)) (MmainStar k).val := by
              have hsum := Finset.sum_le_sum_of_subset_of_nonneg
                (f := fun k => Multiset.count (Classical.choose (hex i.1 i.2)) (MmainStar k).val)
                (Finset.subset_univ ({i.1, j.1} : Finset (Fin D)))
                (fun _ _ _ => Nat.zero_le _)
              rw [Finset.sum_pair (fun h => hne (Subtype.ext h)),
                Multiset.count_eq_one_of_mem (MmainStar i.1).nodup (hMmain_sub i.1 hi),
                Multiset.count_eq_one_of_mem (MmainStar j.1).nodup (hMmain_sub j.1 (hval ▸ hj))] at hsum
              exact hsum
            have hcnt_le1 : Multiset.count (Classical.choose (hex i.1 i.2)) Hreg ≤ 1 := by
              have hmem_Hreg : Classical.choose (hex i.1 i.2) ∈ Hreg :=
                Multiset.mem_of_le hMmainStar_ed.2
                  (Multiset.mem_sum.mpr ⟨i.1, Finset.mem_univ i.1, hMmain_sub i.1 hi⟩)
              exact (isLinearMultiHypergraph_regularised H hlin).1 _ hmem_Hreg h2card
            omega
          simpa only [finsetDeg, Fintype.card_coe] using Fintype.card_le_of_injective f hinj
        have hpart : realIdx.card + singIdx.card = D := by
          rw [Finset.card_sdiff (Finset.subset_univ singIdx), Finset.card_univ, Fintype.card_fin]
          have : singIdx.card ≤ D := by simpa using Finset.card_le_univ singIdx
          omega
        omega
      have hdeg_Mprev : Cprev.card ≤ finsetDeg MprevEdges w + (n - 3 - finsetDeg H w) := by
        have hadd : finsetDeg MprevEdges w =
            finsetDeg (Finset.univ.biUnion Mhm) w + finsetDeg (Finset.univ.biUnion Mmain) w +
            finsetDeg (Finset.univ.biUnion Mbuff) w := by
          simp only [finsetDeg, MprevEdges]
          rw [Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_hmMain_buff),
            Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_hm_main)]
        rw [hCprev_card_eq, hadd]
        omega
      have hdisj_Hf_Mp : Disjoint Hfinal MprevEdges :=
        Finset.disjoint_union_left.mpr ⟨disjoint_sdiff_self_left, hdisj_Cfin_Mprev⟩
      have hMprev_subH : MprevEdges ⊆ H := by
        intro e he
        rcases Finset.mem_union.mp he with h1 | hB
        · rcases Finset.mem_union.mp h1 with hH | hM
          · rcases Finset.mem_biUnion.mp hH with ⟨i, _, hei⟩
            exact Multiset.mem_of_le hMhm_ed.2 (Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hei⟩)
          · rcases Finset.mem_biUnion.mp hM with ⟨i, _, hei⟩
            have hmem_Hreg : e ∈ Hreg := Multiset.mem_of_le hMmainStar_ed.2
              (Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hMmain_sub i hei⟩)
            have he2 : 2 ≤ e.card := (Finset.mem_filter.mp hei).2
            simp only [Hreg, regularisedHypergraph, Multiset.mem_add, Multiset.mem_sum,
              Multiset.mem_replicate] at hmem_Hreg
            rcases hmem_Hreg with heH | ⟨u, _, _, rfl⟩
            · exact heH
            · simp at he2
        · rcases Finset.mem_biUnion.mp hB with ⟨i, _, hei⟩
          exact Multiset.mem_of_le hMbuff_ed.2 (Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hei⟩)
      have hHfinal_subH : Hfinal ⊆ H := by
        refine Finset.union_subset (fun e he => (Finset.mem_filter.mp (hRres_subG (Finset.mem_sdiff.mp he).1)).1) ?_
        intro e he
        rcases Finset.mem_biUnion.mp he with ⟨c, _, hec⟩
        exact hcolClass_subH c hec
      have hdeg_sum_le : finsetDeg Hfinal w + finsetDeg MprevEdges w ≤ finsetDeg H w := by
        simp only [finsetDeg]
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_Hf_Mp),
          ← Finset.filter_union]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.union_subset hHfinal_subH hMprev_subH))
      have hCfinal_eq : Cfinal.card + Cprev.card = n := by
        rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have : Cprev.card ≤ n := by simpa using Finset.card_le_univ Cprev
        omega
      have hdH_le : finsetDeg H w ≤ n - 1 := by
        rw [← hcard]; exact finsetDeg_le_card_sub_one H hlin hge w
      omega
    · -- w ∉ U: UC1 via typicality of Rres on Finset.univ
      have hdeg_Rfin_le_Rres : (finsetDeg Rfinal w : ℝ) ≤ (finsetDeg Rres w : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
      -- finsetDeg Rres w = (nbrs Rres w ∩ univ).card
      have hdeg_eq_nbrs : ∀ A : Finset (Finset V), A ⊆ G → finsetDeg A w = (nbrs A w ∩ Finset.univ).card := by
        intro A hAG
        rw [Finset.inter_univ]
        let f : {u // u ∈ nbrs A w} → {e // e ∈ A.filter (fun e => w ∈ e)} := fun u =>
          ⟨{w, u.1}, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp u.2).2.2, Finset.mem_insert_self w _⟩⟩
        have hbij : Function.Bijective f := by
          constructor
          · intro u1 u2 heq
            have hne1 : u1.1 ≠ w := (Finset.mem_filter.mp u1.2).2.1
            have hmem : u1.1 ∈ ({w, u2.1} : Finset V) := by
              have hval : ({w, u1.1} : Finset V) = {w, u2.1} := congrArg Subtype.val heq
              rw [← hval]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            exact Subtype.ext (hmem.resolve_left hne1)
          · intro e
            rcases Finset.mem_filter.mp e.2 with ⟨heA, hwe⟩
            have he2 : e.1.card = 2 := (Finset.mem_filter.mp (hAG heA)).2
            have hne : (e.1.erase w).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hwe]; omega
            rcases hne with ⟨u, hu⟩
            have huw : u ≠ w := Finset.ne_of_mem_erase hu
            have hue : u ∈ e.1 := Finset.mem_of_mem_erase hu
            have he_eq : ({w, u} : Finset V) = e.1 := by
              apply Finset.eq_of_subset_of_card_le
              · intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              · rw [he2, Finset.card_pair huw.symm]
            have hu_nbr : u ∈ nbrs A w :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ u, huw, he_eq.symm ▸ heA⟩
            exact ⟨⟨u, hu_nbr⟩, Subtype.ext he_eq⟩
        simpa only [finsetDeg, Fintype.card_coe] using (Fintype.card_of_bijective hbij).symm
      have htyp_w := (hRabs_abs.2.1 Finset.univ huniv_in_Fam w).1
      rw [hcard] at htyp_w
      have hdeg_G'_le : (finsetDeg G' w : ℝ) ≤ (1 - ε) * (n : ℝ) := by
        have h1 : finsetDeg G' w ≤ finsetDeg G w :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        have h2 : (finsetDeg G w : ℝ) < (1 - ε) * (n : ℝ) := by
          by_contra hge_w
          push_neg at hge_w
          exact hwU (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hge_w⟩)
        exact le_trans (Nat.cast_le.mpr h1) (le_of_lt h2)
      have hRres_ub : (finsetDeg Rres w : ℝ) ≤ p.ρ2 * (1 - ε) * (n : ℝ) + p.ξ * (n : ℝ) := by
        have hR_eq : finsetDeg Rres w = (nbrs Rres w ∩ Finset.univ).card := hdeg_eq_nbrs Rres hRres_subG
        have hG'_eq : finsetDeg G' w = (nbrs G' w ∩ Finset.univ).card := hdeg_eq_nbrs G' (Finset.filter_subset _ _)
        have hsub_abs := (abs_le.mp htyp_w).2
        rw [hmgp_H] at hsub_abs
        change ((nbrs Rres w ∩ Finset.univ).card : ℝ) - p.ρ2 * ((nbrs G' w ∩ Finset.univ).card : ℝ) ≤ p.ξ * (n : ℝ) at hsub_abs
        rw [← hR_eq, ← hG'_eq] at hsub_abs
        have hmul := mul_le_mul_of_nonneg_left hdeg_G'_le (le_of_lt hρ_pos)
        linarith
      have hHf_r : (finsetDeg Hfinal w : ℝ) ≤ (Cfinal.card : ℝ) - 1 := by
        have hsum_r : (finsetDeg Hfinal w : ℝ) = (finsetDeg Rfinal w : ℝ) + ((Cw w).card : ℝ) := by
          exact_mod_cast hsum_deg.symm
        have hCw_r := hCw_bound_r0 w
        have hUC1_n : (15 * Real.sqrt p.γ2 + p.ξ + 1 / (p.r0 : ℝ) + 1 / (n : ℝ)) * (n : ℝ) ≤ p.ρ2 * ε * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hUC1_ineq (le_of_lt hn_pos)
        have h1n : (1 : ℝ) / (n : ℝ) * (n : ℝ) = 1 := by field_simp
        have hr0n : (1 : ℝ) / (p.r0 : ℝ) * (n : ℝ) = (n : ℝ) / (p.r0 : ℝ) := by ring
        linarith
      have hCfinal_pos : 1 ≤ Cfinal.card := by
        have : (1 : ℝ) ≤ (Cfinal.card : ℝ) := by
          have : (0 : ℝ) ≤ (finsetDeg Hfinal w : ℝ) := Nat.cast_nonneg _
          linarith
        exact_mod_cast this
      have hHf_cast : (finsetDeg Hfinal w : ℝ) ≤ ((Cfinal.card - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hCfinal_pos]; simpa using hHf_r
      exact_mod_cast hHf_cast
  -- Step 10 (Case 3: Type B): Apply Lemma 9.2 to Rfinal with δ := 2 * p.δ
  have hRfinal_card2 : ∀ e ∈ Rfinal, e.card = 2 := fun e he =>
    (Finset.mem_filter.mp (hRres_subG (Finset.mem_sdiff.mp he).1)).2
  have hCfinal_7δ : 7 * (2 * p.δ) * (Fintype.card V : ℝ) ≤ (Cfinal.card : ℝ) := by
    rw [hcard]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hn_pos)) hCfinal_ge
  have hU_inc : ∃ U' : Finset V, (U'.card : ℝ) ≤ (2 * p.δ) * (Fintype.card V : ℝ) ∧
      ∀ e ∈ Rfinal, (e ∩ U').Nonempty := by
    refine ⟨U, by rw [hcard]; exact hU_card, fun e he => ?_⟩
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp he).1).2).2
  have hCw_2δ : ∀ w : V, ((Cw w).card : ℝ) ≤ (2 * p.δ) * (Fintype.card V : ℝ) := by
    intro w
    rw [hcard]
    have h1 := hCw_bound_r0 w
    have h2 : (n : ℝ) / (p.r0 : ℝ) = (1 / (p.r0 : ℝ)) * (n : ℝ) := by ring
    exact le_trans h1 (by rw [h2]; exact mul_le_mul_of_nonneg_right hCw_ineq (le_of_lt hn_pos))
  have hcol_2δ : ∀ c ∈ Cfinal, ((Finset.univ.filter (fun w : V => c ∈ Cw w)).card : ℝ) ≤
      (2 * p.δ) * (Fintype.card V : ℝ) := by
    intro c hc
    have heq : Finset.univ.filter (fun w : V => c ∈ Cw w) = cover Sbig φ c := by
      ext w
      simp [Cw, hc]
    rw [heq, ← hcolClass_verts c, hcard]
    have hc_notChm : c ∉ Chm := fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    exact le_trans (hT2_cov c hc_notChm) (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hn_pos))
  rcases hLem92 (2 * p.δ) (by linarith) hδ_lt_half Rfinal hRfinal_card2 n Cfinal hCfinal_7δ
      Cw hCw_sub hdeg_Rfinal_le hU_inc hCw_2δ hcol_2δ with
    ⟨ψ, hψ_mem, hψ_prop, hψ_avoid⟩
  -- Assemble all n matchings M_all : Fin n → Finset (Finset V)
  let M_all : Fin n → Finset (Finset V) := fun c =>
    if hcH : c ∈ Chm then Mhm (eChm.symm ⟨c, hcH⟩)
    else if hcM : c ∈ Cmain then Mmain (eCmain.symm ⟨c, hcM⟩)
    else if hcB : c ∈ Cbuff then Mbuff (eCbuff.symm ⟨c, hcB⟩)
    else colClass c ∪ (Finset.univ.filter (fun e : {e // e ∈ Rfinal} => ψ e = c)).image Subtype.val
  have hM_all_match : ∀ c : Fin n, IsMatching (M_all c) := by
    intro c
    simp only [M_all]
    split_ifs with hcH hcM hcB
    · exact hMhm_ed.1 _
    · exact hMmain_match _
    · exact hMbuff_ed.1 _
    · have hcF : c ∈ Cfinal := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, fun h => by
        rcases Finset.mem_union.mp h with h1 | hB
        · rcases Finset.mem_union.mp h1 with hH | hM
          · exact hcH hH
          · exact hcM hM
        · exact hcB hB⟩
      have hm1 := hcolClass_match c
      have hm2 := isMatching_colorClass Rfinal ψ hψ_prop c
      intro e he f hf hef
      rcases Finset.mem_union.mp he with he1 | he2
      · rcases Finset.mem_union.mp hf with hf1 | hf2
        · exact hm1 e he1 f hf1 hef
        · rcases Finset.mem_image.mp hf2 with ⟨f', hf', rfl⟩
          rw [Finset.disjoint_left]
          intro w hwe hwf
          have hwc : c ∈ Cw w := Finset.mem_filter.mpr ⟨hcF, by
            rw [← hcolClass_verts]; exact Finset.mem_biUnion.mpr ⟨e, he1, hwe⟩⟩
          exact hψ_avoid f' w hwf ((Finset.mem_filter.mp hf').2.symm ▸ hwc)
      · rcases Finset.mem_union.mp hf with hf1 | hf2
        · rcases Finset.mem_image.mp he2 with ⟨e', he', rfl⟩
          rw [Finset.disjoint_left]
          intro w hwe hwf
          have hwc : c ∈ Cw w := Finset.mem_filter.mpr ⟨hcF, by
            rw [← hcolClass_verts]; exact Finset.mem_biUnion.mpr ⟨f, hf1, hwf⟩⟩
          exact hψ_avoid e' w hwe ((Finset.mem_filter.mp he').2.symm ▸ hwc)
        · exact hm2 e he2 f hf2 hef
  have hM_all_cov : ∀ e ∈ H, ∃ c : Fin n, e ∈ M_all c := by
    intro e heH
    rcases hH_cov_split e heH with heM | heF
    · rcases Finset.mem_union.mp heM with h1 | hB
      · rcases Finset.mem_union.mp h1 with hH | hM
        · rcases Finset.mem_biUnion.mp hH with ⟨i, _, hei⟩
          refine ⟨(eChm i).1, ?_⟩
          simp only [M_all, dif_pos (eChm i).2]
          simpa using hei
        · rcases Finset.mem_biUnion.mp hM with ⟨i, _, hei⟩
          refine ⟨(eCmain i).1, ?_⟩
          have hnotH : (eCmain i).1 ∉ Chm := hMmain0_notChm i
          simp only [M_all, dif_neg hnotH, dif_pos (eCmain i).2]
          simpa using hei
      · rcases Finset.mem_biUnion.mp hB with ⟨i, _, hei⟩
        refine ⟨(eCbuff i).1, ?_⟩
        have hnotH : (eCbuff i).1 ∉ Chm := hMbuff0_notChm i
        have hnotM : (eCbuff i).1 ∉ Cmain := fun h =>
          Finset.disjoint_left.mp hdisj_ChmMain_Cbuff (Finset.mem_union_right _ h) (eCbuff i).2
        simp only [M_all, dif_neg hnotH, dif_neg hnotM, dif_pos (eCbuff i).2]
        simpa using hei
    · rcases Finset.mem_union.mp heF with heR | heC
      · let c := ψ ⟨e, heR⟩
        have hcF : c ∈ Cfinal := hψ_mem ⟨e, heR⟩
        have hc_not : c ∉ Cprev := (Finset.mem_sdiff.mp hcF).2
        have hnotH : c ∉ Chm := fun h => hc_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hnotM : c ∉ Cmain := fun h => hc_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hnotB : c ∉ Cbuff := fun h => hc_not (Finset.mem_union_right _ h)
        refine ⟨c, ?_⟩
        simp only [M_all, dif_neg hnotH, dif_neg hnotM, dif_neg hnotB]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨e, heR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      · rcases Finset.mem_biUnion.mp heC with ⟨c, hcF, hec⟩
        have hc_not : c ∉ Cprev := (Finset.mem_sdiff.mp hcF).2
        have hnotH : c ∉ Chm := fun h => hc_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hnotM : c ∉ Cmain := fun h => hc_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hnotB : c ∉ Cbuff := fun h => hc_not (Finset.mem_union_right _ h)
        refine ⟨c, ?_⟩
        simp only [M_all, dif_neg hnotH, dif_neg hnotM, dif_neg hnotB]
        exact Finset.mem_union_left _ hec
  exact coloring_of_matching_cover H n M_all hM_all_match hM_all_cov

end ErdosFaberLovasz.Impl.Ext11.Sec11.TypeB.Steps
