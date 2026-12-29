import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Proof of Lemma 10.6 (Regularising lemma adding singleton edges)

Implements `ErdosFaberLovasz.Specs.Ext11Framework.Lemma106Statement`,
following Kang--Kelly--Kühn--Methuku--Osthus (arXiv:2101.04698v3, Section 10.2, pp. 36--37).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma106.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma multiGraphPart_val (H : Finset (Finset V)) :
    multiGraphPart H.val = graphPart H := by
  ext e
  simp [multiGraphPart, graphPart]

private lemma card_nbrs_eq_finsetDeg {R : Finset (Finset V)}
    (hR : ∀ e ∈ R, e.card = 2) (v : V) :
    (nbrs R v).card = finsetDeg R v := by
  unfold nbrs finsetDeg
  refine Finset.card_bij (fun u _ => ({v, u} : Finset V)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu.2, by simp⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    have hmem : u₁ ∈ ({v, u₂} : Finset V) := by
      rw [← heq]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact (hu₁.1 rfl).elim
    · rfl
  · intro e he
    simp only [Finset.mem_filter] at he
    have hcard : (e.erase v).card = 1 := by
      rw [Finset.card_erase_of_mem he.2, hR e he.1]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
    have huv : u ≠ v := by
      intro h
      subst h
      have : u ∈ e.erase u := by rw [hu]; simp
      exact (Finset.not_mem_erase u e) this
    have heq : ({v, u} : Finset V) = e := by
      rw [← Finset.insert_erase he.2, hu]
    refine ⟨u, ?_, heq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨huv, heq.symm ▸ he.1⟩

omit [Fintype V] in
private lemma finsetDeg_mono {A B : Finset (Finset V)} (h : A ⊆ B) (v : V) :
    finsetDeg A v ≤ finsetDeg B v := by
  unfold finsetDeg
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

omit [Fintype V] in
private lemma finsetDeg_sdiff {A B : Finset (Finset V)} (h : B ⊆ A) (v : V) :
    finsetDeg (A \ B) v + finsetDeg B v = finsetDeg A v := by
  unfold finsetDeg
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨heA, _⟩, hv⟩ | ⟨heB, hv⟩)
      · exact ⟨heA, hv⟩
      · exact ⟨h heB, hv⟩
    · rintro ⟨heA, hv⟩
      by_cases heB : e ∈ B
      · exact Or.inr ⟨heB, hv⟩
      · exact Or.inl ⟨⟨heA, heB⟩, hv⟩
  · rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_filter, Finset.mem_sdiff] at he1 he2
    exact he1.1.2 he2.1

omit [Fintype V] in
private lemma finsetDeg_incident_eq {G : Finset (Finset V)} {U : Finset V} {v : V} (hv : v ∈ U) :
    finsetDeg (incidentSubgraph G U) v = finsetDeg G v := by
  unfold finsetDeg incidentSubgraph
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨heG, _⟩, hve⟩
    exact ⟨heG, hve⟩
  · rintro ⟨heG, hve⟩
    exact ⟨⟨heG, ⟨v, Finset.mem_inter.mpr ⟨hve, hv⟩⟩⟩, hve⟩

omit [Fintype V] in
private lemma multiDeg_add (A B : Multiset (Finset V)) (w : V) :
    multiDeg (A + B) w = multiDeg A w + multiDeg B w := by
  simp [multiDeg]

omit [Fintype V] in
private lemma multiDeg_val (S : Finset (Finset V)) (w : V) :
    multiDeg S.val w = finsetDeg S w := rfl

private lemma multiset_filter_replicate {α : Type*} (p : α → Prop) [DecidablePred p]
    (k : ℕ) (a : α) :
    Multiset.filter p (Multiset.replicate k a) = if p a then Multiset.replicate k a else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.filter_cons, ih]
    split_ifs <;> simp [Multiset.replicate_succ]

private lemma multiDeg_sum_replicate (s : V → ℕ) (w : V) :
    multiDeg (∑ u : V, Multiset.replicate (s u) ({u} : Finset V)) w = s w := by
  unfold multiDeg
  have hfilter :
      (∑ u ∈ (Finset.univ : Finset V), Multiset.replicate (s u) ({u} : Finset V)).filter
        (fun e => w ∈ e) =
      ∑ u ∈ (Finset.univ : Finset V),
        (Multiset.replicate (s u) ({u} : Finset V)).filter (fun e => w ∈ e) := by
    induction (Finset.univ : Finset V) using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]
  rw [hfilter, Multiset.card_sum]
  rw [Finset.sum_eq_single w]
  · rw [multiset_filter_replicate]
    simp
  · intro u _ huw
    rw [multiset_filter_replicate]
    have hne : ¬ (w ∈ ({u} : Finset V)) := by simp [huw.symm]
    simp [hne]
  · intro hw
    exact (hw (Finset.mem_univ w)).elim

/-- In a linear hypergraph, the sets `e.erase w` for distinct edges containing `w` are pairwise
disjoint subsets of `Finset.univ.erase w`. -/
private lemma linear_sum_card_erase_le {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    (w : V) (S : Finset (Finset V)) (hS : S ⊆ H.filter (fun e => w ∈ e)) :
    ∑ e ∈ S, (e.card - 1) ≤ Fintype.card V - 1 := by
  have hdisj : (S : Set (Finset V)).PairwiseDisjoint (fun e => e.erase w) := by
    intro e he f hf hef
    have heH := Finset.mem_filter.mp (hS he)
    have hfH := Finset.mem_filter.mp (hS hf)
    show Disjoint (e.erase w) (f.erase w)
    rw [Finset.disjoint_left]
    intro x hxe hxf
    have hxw : x ≠ w := (Finset.mem_erase.mp hxe).1
    have hsub : ({w, x} : Finset V) ⊆ e ∩ f := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨heH.2, hfH.2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hxe).2, (Finset.mem_erase.mp hxf).2⟩
    have hcard2 : 2 ≤ (e ∩ f).card := by
      calc 2 = ({w, x} : Finset V).card := (Finset.card_pair hxw.symm).symm
        _ ≤ (e ∩ f).card := Finset.card_le_card hsub
    have hcard1 : (e ∩ f).card ≤ 1 := hlin heH.1 hfH.1 hef
    omega
  have hbiUnion : (S.biUnion (fun e => e.erase w)).card = ∑ e ∈ S, (e.erase w).card :=
    Finset.card_biUnion hdisj
  have hsub : S.biUnion (fun e => e.erase w) ⊆ Finset.univ.erase w := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, _, hxe⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxe).1, Finset.mem_univ x⟩
  have hle : (S.biUnion (fun e => e.erase w)).card ≤ (Finset.univ.erase w).card :=
    Finset.card_le_card hsub
  have hcard_univ : (Finset.univ.erase w).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
  rw [hbiUnion, hcard_univ] at hle
  calc ∑ e ∈ S, (e.card - 1)
      = ∑ e ∈ S, (e.erase w).card := by
        refine Finset.sum_congr rfl ?_
        intro e he
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp (hS he)).2]
    _ ≤ Fintype.card V - 1 := hle

/-- Degree bound for edges of size `= 2` and `≥ 3` in a linear hypergraph. -/
private lemma linear_deg2_deg3_bound {H : Finset (Finset V)} (hlin : IsLinearHypergraph H) (w : V) :
    finsetDeg (graphPart H) w + 2 * (H.filter (fun e => w ∈ e ∧ 3 ≤ e.card)).card ≤
      Fintype.card V - 1 := by
  let S2 := (graphPart H).filter (fun e => w ∈ e)
  let S3 := H.filter (fun e => w ∈ e ∧ 3 ≤ e.card)
  have hdisj : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro e he2 he3
    simp only [S2, S3, graphPart, Finset.mem_filter] at he2 he3
    omega
  have hsub : S2 ∪ S3 ⊆ H.filter (fun e => w ∈ e) := by
    intro e he
    simp only [Finset.mem_union, S2, S3, graphPart, Finset.mem_filter] at he ⊢
    rcases he with ⟨⟨heH, _⟩, hw⟩ | ⟨heH, hw, _⟩
    · exact ⟨heH, hw⟩
    · exact ⟨heH, hw⟩
  have hsum := linear_sum_card_erase_le hlin w (S2 ∪ S3) hsub
  rw [Finset.sum_union hdisj] at hsum
  have h2 : ∑ e ∈ S2, (e.card - 1) = S2.card := by
    have : ∀ e ∈ S2, e.card - 1 = 1 := by
      intro e he
      simp only [S2, graphPart, Finset.mem_filter] at he
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
  have h3 : 2 * S3.card ≤ ∑ e ∈ S3, (e.card - 1) := by
    have : ∀ e ∈ S3, 2 ≤ e.card - 1 := by
      intro e he
      simp only [S3, Finset.mem_filter] at he
      omega
    calc 2 * S3.card = ∑ _e ∈ S3, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ S3, (e.card - 1) := Finset.sum_le_sum this
  change S2.card + 2 * S3.card ≤ Fintype.card V - 1
  omega

omit [Fintype V] in
/-- Every edge containing `w` has size `1`, `2`, or `≥ 3`, and at most one has size `1`. -/
private lemma finsetDeg_le_deg2_deg3_add_one (H : Finset (Finset V)) (w : V) :
    finsetDeg H w ≤ finsetDeg (graphPart H) w + (H.filter (fun e => w ∈ e ∧ 3 ≤ e.card)).card + 1 := by
  let S1 := ({({w} : Finset V)} : Finset (Finset V))
  let S2 := (graphPart H).filter (fun e => w ∈ e)
  let S3 := H.filter (fun e => w ∈ e ∧ 3 ≤ e.card)
  have hsub : H.filter (fun e => w ∈ e) ⊆ S2 ∪ S3 ∪ S1 := by
    intro e he
    simp only [Finset.mem_filter] at he
    have hpos : 1 ≤ e.card := Finset.card_pos.mpr ⟨w, he.2⟩
    by_cases h1 : e.card = 1
    · have hew : e = {w} := by
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        have : w = u := by
          have := he.2
          rw [hu, Finset.mem_singleton] at this
          exact this
        rw [hu, this]
      simp [S1, hew]
    · by_cases h2 : e.card = 2
      · simp only [Finset.mem_union, S2, graphPart, Finset.mem_filter]
        exact Or.inl (Or.inl ⟨⟨he.1, h2⟩, he.2⟩)
      · simp only [Finset.mem_union, S3, Finset.mem_filter]
        exact Or.inl (Or.inr ⟨he.1, he.2, by omega⟩)
  calc finsetDeg H w
      = (H.filter (fun e => w ∈ e)).card := rfl
    _ ≤ (S2 ∪ S3 ∪ S1).card := Finset.card_le_card hsub
    _ ≤ (S2 ∪ S3).card + S1.card := Finset.card_union_le _ _
    _ ≤ S2.card + S3.card + 1 := by
        have h1 : S1.card = 1 := Finset.card_singleton _
        have h23 : (S2 ∪ S3).card ≤ S2.card + S3.card := Finset.card_union_le _ _
        omega

/-- Degree bound for large edges (`e.card > r1`) in a linear hypergraph. -/
private lemma linear_large_deg_bound {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    (r1 : ℕ) (w : V) :
    r1 * finsetDeg (H.filter (fun e => r1 < e.card)) w ≤ Fintype.card V - 1 := by
  let S := (H.filter (fun e => r1 < e.card)).filter (fun e => w ∈ e)
  have hsub : S ⊆ H.filter (fun e => w ∈ e) := by
    intro e he
    simp only [S, Finset.mem_filter] at he ⊢
    exact ⟨he.1.1, he.2⟩
  have hsum := linear_sum_card_erase_le hlin w S hsub
  have hle : r1 * S.card ≤ ∑ e ∈ S, (e.card - 1) := by
    have : ∀ e ∈ S, r1 ≤ e.card - 1 := by
      intro e he
      simp only [S, Finset.mem_filter] at he
      omega
    calc r1 * S.card = ∑ _e ∈ S, r1 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ S, (e.card - 1) := Finset.sum_le_sum this
  exact le_trans hle hsum

omit [Fintype V] in
private lemma finsetDeg_split_small_large (H : Finset (Finset V)) (r1 : ℕ) (w : V) :
    finsetDeg (H.filter (fun e => e.card ≤ r1)) w +
    finsetDeg (H.filter (fun e => r1 < e.card)) w = finsetDeg H w := by
  unfold finsetDeg
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨⟨he, _⟩, hw⟩ | ⟨⟨he, _⟩, hw⟩) <;> exact ⟨he, hw⟩
    · rintro ⟨he, hw⟩
      by_cases h : e.card ≤ r1
      · exact Or.inl ⟨⟨he, h⟩, hw⟩
      · exact Or.inr ⟨⟨he, by omega⟩, hw⟩
  · rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega

private lemma typical_univ_deg_bound {ρ ξ : ℝ} {G' R : Finset (Finset V)}
    (hG' : ∀ e ∈ G', e.card = 2) (hR : R ⊆ G')
    {Fam : Finset (Finset V)} (huniv : Finset.univ ∈ Fam)
    (htyp : IsTypical ρ ξ G' R Fam) (w : V) :
    |(finsetDeg R w : ℝ) - ρ * (finsetDeg G' w : ℝ)| ≤ ξ * (Fintype.card V : ℝ) := by
  have h := (htyp Finset.univ huniv w).1
  simp only [Finset.inter_univ] at h
  rw [card_nbrs_eq_finsetDeg (fun e he => hG' e (hR he)) w,
      card_nbrs_eq_finsetDeg hG' w] at h
  exact h

end Helpers

set_option maxHeartbeats 400000 in
theorem lemma106 : Lemma106Statement := by
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro ρ hρ0 hρ1 ε hε0 hε1 β hβ0 hβ1
  have h1mρ : (1 / 2 : ℝ) ≤ 1 - ρ := by linarith
  have htol_pos : 0 < (1 - ρ) * β := by positivity
  let r10 : ℕ := max 2 (Nat.ceil (4 / ((1 - ρ) * β)))
  let ξ0 : ℝ := min 1 ((1 - ρ) * β / 4)
  refine ⟨r10, by omega, ξ0, by positivity, min_le_left _ _, ?_⟩
  intro r1 hr1 ξ hξ0 hξ1
  let n0 : ℕ := max 10 (Nat.ceil (20 / ((1 - ρ) * β)))
  refine ⟨n0, by omega, ?_⟩
  intro n hn V _ _ hcard H hlin Fam huniv Rres hres
  have hr1_ge2 : 2 ≤ r1 := le_trans (le_max_left _ _) hr1
  have hr1_pos : (0 : ℝ) < (r1 : ℝ) := by exact_mod_cast (by omega : 0 < r1)
  have hn_ge10 : 10 ≤ n := le_trans (le_max_left _ _) hn
  have hn_ge10_r : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge10
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h4_le : 4 / ((1 - ρ) * β) ≤ (r1 : ℝ) := by
    calc 4 / ((1 - ρ) * β)
        ≤ (Nat.ceil (4 / ((1 - ρ) * β)) : ℝ) := Nat.le_ceil _
      _ ≤ (r10 : ℝ) := by exact_mod_cast le_max_right 2 _
      _ ≤ (r1 : ℝ) := by exact_mod_cast hr1
  have hn_div_r1 : (n : ℝ) / (r1 : ℝ) ≤ (1 - ρ) * β * (n : ℝ) / 4 := by
    rw [div_le_iff₀ hr1_pos]
    have hmul : 4 ≤ (1 - ρ) * β * (r1 : ℝ) := by
      have := (div_le_iff₀ htol_pos).mp h4_le
      linarith
    have hmul_n : 4 * (n : ℝ) ≤ (1 - ρ) * β * (r1 : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hmul (le_of_lt hn_pos)
    linarith
  have hξ_le : ξ ≤ (1 - ρ) * β / 4 := le_trans hξ1 (min_le_right _ _)
  have hξn : ξ * (n : ℝ) ≤ (1 - ρ) * β * (n : ℝ) / 4 := by
    have := mul_le_mul_of_nonneg_right hξ_le (le_of_lt hn_pos)
    linarith
  have h20_le : 20 / ((1 - ρ) * β) ≤ (n : ℝ) := by
    calc 20 / ((1 - ρ) * β)
        ≤ (Nat.ceil (20 / ((1 - ρ) * β)) : ℝ) := Nat.le_ceil _
      _ ≤ (n0 : ℝ) := by exact_mod_cast le_max_right 10 _
      _ ≤ (n : ℝ) := by exact_mod_cast hn
  have htol_ge20 : (20 : ℝ) ≤ (1 - ρ) * β * (n : ℝ) := by
    have := (div_le_iff₀ htol_pos).mp h20_le
    linarith
  -- Abbreviations
  set G := graphPart H
  set Hsmall := H.filter (fun e => e.card ≤ r1)
  set Hlarge := H.filter (fun e => r1 < e.card)
  -- Rres ⊆ G ⊆ Hsmall ⊆ H
  have hRres_sub_G : Rres ⊆ G := by
    rcases hres with hA1 | hA2 | ⟨hB, _⟩
    · exact hA1.1
    · rcases hA2 with ⟨Rabs, Rreg, rfl, hAbs, _, hReg⟩
      intro e he
      rcases Finset.mem_union.mp he with he1 | he2
      · have h1 : e ∈ incidentSubgraph (multiGraphPart H.val)
            (highDegVerts (multiGraphPart H.val) ε (Fintype.card V)) := hAbs.1 he1
        rw [multiGraphPart_val] at h1
        exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_sdiff.mp (hReg.1 he2)).1
    · intro e he
      have h1 : e ∈ incidentSubgraph (multiGraphPart H.val)
          (highDegVerts (multiGraphPart H.val) ε (Fintype.card V)) := hB.1 he
      rw [multiGraphPart_val] at h1
      exact (Finset.mem_filter.mp h1).1
  have hG_sub_Hsmall : G ⊆ Hsmall := by
    intro e he
    simp only [G, graphPart, Hsmall, Finset.mem_filter] at he ⊢
    exact ⟨he.1, by omega⟩
  have hRres_sub_Hsmall : Rres ⊆ Hsmall := Finset.Subset.trans hRres_sub_G hG_sub_Hsmall
  -- Define target, tol, and s
  set target : ℝ := (1 - ρ) * ((n : ℝ) - 1)
  set tol : ℝ := (1 - ρ) * β * (n : ℝ)
  have htarget_nonneg : 0 ≤ target :=
    mul_nonneg (by linarith) (by linarith)
  let s : V → ℕ := fun w => min (n - 3 - finsetDeg H w) (Nat.floor target - finsetDeg (Hsmall \ Rres) w)
  refine ⟨s, ?_, ?_⟩
  · -- H' ≤ regularisedHypergraph H
    unfold regularisedHypergraph
    simp only [hcard]
    refine add_le_add ?_ ?_
    · rw [Finset.val_le_iff]
      intro e he
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
    · refine Finset.sum_le_sum ?_
      intro w _
      exact (Multiset.replicate_le_replicate _).mpr (Nat.min_le_left _ _)
  · -- Degree bound for each w : V
    intro w
    have hdegH' : multiDeg ((Hsmall \ Rres).val + ∑ u : V, Multiset.replicate (s u) ({u} : Finset V)) w =
        finsetDeg (Hsmall \ Rres) w + s w := by
      rw [multiDeg_add, multiDeg_val, multiDeg_sum_replicate]
    rw [hdegH']
    -- Linear hypergraph basic bounds at w
    have hdeg_split : finsetDeg Hsmall w + finsetDeg Hlarge w = finsetDeg H w :=
      finsetDeg_split_small_large H r1 w
    have hdeg_sdiff : finsetDeg (Hsmall \ Rres) w + finsetDeg Rres w = finsetDeg Hsmall w :=
      finsetDeg_sdiff hRres_sub_Hsmall w
    have hdeg23_nat : finsetDeg G w + 2 * (H.filter (fun e => w ∈ e ∧ 3 ≤ e.card)).card ≤ n - 1 := by
      have := linear_deg2_deg3_bound hlin w
      rw [hcard] at this
      exact this
    have hdegH_le_nat : finsetDeg H w ≤ finsetDeg G w + (H.filter (fun e => w ∈ e ∧ 3 ≤ e.card)).card + 1 :=
      finsetDeg_le_deg2_deg3_add_one H w
    have hdeg_Hsmall_le : finsetDeg Hsmall w ≤ finsetDeg H w :=
      finsetDeg_mono (Finset.filter_subset _ _) w
    have hdeg_large_nat : r1 * finsetDeg Hlarge w ≤ n - 1 := by
      have := linear_large_deg_bound hlin r1 w
      rw [hcard] at this
      exact this
    have hdeg_large_real : (finsetDeg Hlarge w : ℝ) ≤ (n : ℝ) / (r1 : ℝ) := by
      rw [le_div_iff₀ hr1_pos]
      have h1 : (r1 : ℝ) * (finsetDeg Hlarge w : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hdeg_large_nat
      have h2 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      linarith
    have hdegG_le_n1 : (finsetDeg G w : ℝ) ≤ (n : ℝ) - 1 := by
      have h1 : finsetDeg G w ≤ n - 1 := by omega
      have h2 : (finsetDeg G w : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h2
      exact h2
    have h23_real : (finsetDeg G w : ℝ) +
        2 * ((H.filter (fun e => w ∈ e ∧ 3 ≤ e.card)).card : ℝ) ≤ (n : ℝ) - 1 := by
      have h1 : (finsetDeg G w : ℝ) +
          2 * ((H.filter (fun e => w ∈ e ∧ 3 ≤ e.card)).card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hdeg23_nat
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h1
      exact h1
    have hsm_real : (finsetDeg Hsmall w : ℝ) ≤
        (finsetDeg G w : ℝ) + ((H.filter (fun e => w ∈ e ∧ 3 ≤ e.card)).card : ℝ) + 1 := by
      have : finsetDeg Hsmall w ≤
          finsetDeg G w + (H.filter (fun e => w ∈ e ∧ 3 ≤ e.card)).card + 1 :=
        le_trans hdeg_Hsmall_le hdegH_le_nat
      exact_mod_cast this
    -- Key upper bound on finsetDeg (Hsmall \ Rres) w
    have h_upper : (finsetDeg (Hsmall \ Rres) w : ℝ) ≤ target + tol := by
      have from_res_lb :
          ρ * (finsetDeg G w : ℝ) - ξ * (n : ℝ) ≤ (finsetDeg Rres w : ℝ) →
          (finsetDeg (Hsmall \ Rres) w : ℝ) ≤ target + tol := by
        intro hlb
        have hsdiff_r : (finsetDeg (Hsmall \ Rres) w : ℝ) + (finsetDeg Rres w : ℝ) =
            (finsetDeg Hsmall w : ℝ) := by exact_mod_cast hdeg_sdiff
        have h3_nonneg : (0 : ℝ) ≤ ((H.filter (fun e => w ∈ e ∧ 3 ≤ e.card)).card : ℝ) := by
          positivity
        have h_key : (1 - ρ) * (finsetDeg G w : ℝ) +
            ((H.filter (fun e => w ∈ e ∧ 3 ≤ e.card)).card : ℝ) ≤ target := by
          have hstep1 : ((H.filter (fun e => w ∈ e ∧ 3 ≤ e.card)).card : ℝ) ≤
              (1 - ρ) * (2 * ((H.filter (fun e => w ∈ e ∧ 3 ≤ e.card)).card : ℝ)) := by
            have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 * (1 - ρ)) h3_nonneg
            linarith
          have hstep2 : (1 - ρ) * ((finsetDeg G w : ℝ) +
              2 * ((H.filter (fun e => w ∈ e ∧ 3 ≤ e.card)).card : ℝ)) ≤
              (1 - ρ) * ((n : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left h23_real (by linarith)
          show (1 - ρ) * (finsetDeg G w : ℝ) +
              ((H.filter (fun e => w ∈ e ∧ 3 ≤ e.card)).card : ℝ) ≤ (1 - ρ) * ((n : ℝ) - 1)
          linarith
        linarith
      rcases hres with hA1 | hA2 | ⟨hB, h3ρε⟩
      · have htyp := hA1.2.1 w
        rw [hcard] at htyp
        exact from_res_lb (by linarith [(abs_le.mp htyp).1])
      · rcases hA2 with ⟨Rabs, Rreg, rfl, _, _, hReg⟩
        by_cases hwU : w ∈ highDegVerts G ε n
        · have hwU' : w ∈ highDegVerts (graphPart H) ε (Fintype.card V) := by rwa [hcard]
          have htyp := hReg.2.1 w hwU'
          rw [hcard] at htyp
          exact from_res_lb (by linarith [(abs_le.mp htyp).1])
        · have hwU' : w ∉ highDegVerts (graphPart H) ε (Fintype.card V) := by rwa [hcard]
          have hlb := (hReg.2.2 w hwU').1
          have hlb' : ρ * (finsetDeg G w : ℝ) ≤ (finsetDeg (Rabs ∪ Rreg) w : ℝ) :=
            le_trans (le_max_left _ _) hlb
          have hξn_nn : 0 ≤ ξ * (n : ℝ) := mul_nonneg (le_of_lt hξ0) (le_of_lt hn_pos)
          exact from_res_lb (by linarith)
      · by_cases hwU : w ∈ highDegVerts G ε n
        · have htyp := typical_univ_deg_bound
            (G' := incidentSubgraph (multiGraphPart H.val)
              (highDegVerts (multiGraphPart H.val) ε (Fintype.card V)))
            (fun e he => by
              have := (Finset.mem_filter.mp he).1
              rw [multiGraphPart_val] at this
              exact (Finset.mem_filter.mp this).2)
            hB.1 huniv hB.2.1 w
          rw [multiGraphPart_val, hcard] at htyp
          rw [finsetDeg_incident_eq hwU] at htyp
          exact from_res_lb (by linarith [(abs_le.mp htyp).1])
        · have hG_lt : (finsetDeg G w : ℝ) < (1 - ε) * (n : ℝ) := by
            simp only [highDegVerts, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hwU
            exact hwU
          have hsdiff_le : (finsetDeg (Hsmall \ Rres) w : ℝ) ≤ (finsetDeg Hsmall w : ℝ) := by
            exact_mod_cast (by omega : finsetDeg (Hsmall \ Rres) w ≤ finsetDeg Hsmall w)
          have hεn : 3 * ρ * (n : ℝ) ≤ ε * (n : ℝ) :=
            mul_le_mul_of_nonneg_right h3ρε (le_of_lt hn_pos)
          have htarget_eq : target = (1 - ρ) * (n : ℝ) - (1 - ρ) := by
            change (1 - ρ) * ((n : ℝ) - 1) = (1 - ρ) * (n : ℝ) - (1 - ρ)
            ring
          linarith
    -- Key upper bound on finsetDeg Rres w
    have hRres_ub : (finsetDeg Rres w : ℝ) ≤ ρ * ((n : ℝ) - 1) + ρ + ξ * (n : ℝ) := by
      have hρG : ρ * (finsetDeg G w : ℝ) ≤ ρ * ((n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hdegG_le_n1 (le_of_lt hρ0)
      rcases hres with hA1 | hA2 | ⟨hB, _⟩
      · have htyp := hA1.2.1 w
        rw [hcard] at htyp
        have := (abs_le.mp htyp).2
        linarith
      · rcases hA2 with ⟨Rabs, Rreg, rfl, _, _, hReg⟩
        by_cases hwU : w ∈ highDegVerts G ε n
        · have hwU' : w ∈ highDegVerts (graphPart H) ε (Fintype.card V) := by rwa [hcard]
          have htyp := hReg.2.1 w hwU'
          rw [hcard] at htyp
          have := (abs_le.mp htyp).2
          linarith
        · have hwU' : w ∉ highDegVerts (graphPart H) ε (Fintype.card V) := by rwa [hcard]
          have hub := (hReg.2.2 w hwU').2
          rw [hcard] at hub
          have hρεn : 0 ≤ ρ * ε * (n : ℝ) := by positivity
          have hexp : ρ * (1 - ε) * (n : ℝ) = ρ * ((n : ℝ) - 1) + ρ - ρ * ε * (n : ℝ) := by ring
          linarith
      · have htyp := typical_univ_deg_bound
          (G' := incidentSubgraph (multiGraphPart H.val)
            (highDegVerts (multiGraphPart H.val) ε (Fintype.card V)))
          (fun e he => by
            have := (Finset.mem_filter.mp he).1
            rw [multiGraphPart_val] at this
            exact (Finset.mem_filter.mp this).2)
          hB.1 huniv hB.2.1 w
        have hG'_le : (finsetDeg (incidentSubgraph (multiGraphPart H.val)
            (highDegVerts (multiGraphPart H.val) ε (Fintype.card V))) w : ℝ) ≤
            (finsetDeg G w : ℝ) := by
          apply Nat.cast_le.mpr
          calc finsetDeg (incidentSubgraph (multiGraphPart H.val)
                (highDegVerts (multiGraphPart H.val) ε (Fintype.card V))) w
              ≤ finsetDeg (multiGraphPart H.val) w := finsetDeg_mono (Finset.filter_subset _ _) w
            _ = finsetDeg G w := by rw [multiGraphPart_val]
        have hρG' := mul_le_mul_of_nonneg_left hG'_le (le_of_lt hρ0)
        have htyp2 := (abs_le.mp htyp).2
        calc (finsetDeg Rres w : ℝ)
            ≤ ρ * (finsetDeg (incidentSubgraph (multiGraphPart H.val)
                (highDegVerts (multiGraphPart H.val) ε (Fintype.card V))) w : ℝ) +
              ξ * (Fintype.card V : ℝ) := by linarith only [htyp2]
          _ ≤ ρ * (finsetDeg G w : ℝ) + ξ * (n : ℝ) :=
              add_le_add hρG' (le_of_eq (by rw [hcard]))
          _ ≤ ρ * ((n : ℝ) - 1) + ρ + ξ * (n : ℝ) := by linarith only [hρG, hρ0]
    -- Key lower bound on finsetDeg (Hsmall \ Rres) w + (n - 3 - finsetDeg H w)
    have h_lower : target - tol ≤
        (finsetDeg (Hsmall \ Rres) w : ℝ) + ((n - 3 - finsetDeg H w : ℕ) : ℝ) := by
      have hnat : n - 3 ≤ finsetDeg (Hsmall \ Rres) w + (n - 3 - finsetDeg H w) +
          finsetDeg Hlarge w + finsetDeg Rres w := by omega
      have hreal : ((n - 3 : ℕ) : ℝ) ≤ (finsetDeg (Hsmall \ Rres) w : ℝ) +
          ((n - 3 - finsetDeg H w : ℕ) : ℝ) + (finsetDeg Hlarge w : ℝ) + (finsetDeg Rres w : ℝ) := by
        have hcast : ((n - 3 : ℕ) : ℝ) ≤
            ((finsetDeg (Hsmall \ Rres) w + (n - 3 - finsetDeg H w) +
              finsetDeg Hlarge w + finsetDeg Rres w : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at hcast
        exact hcast
      rw [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat] at hreal
      have htarget_eq : target = ((n : ℝ) - 1) - ρ * ((n : ℝ) - 1) := by
        change (1 - ρ) * ((n : ℝ) - 1) = ((n : ℝ) - 1) - ρ * ((n : ℝ) - 1)
        ring
      have h_err : (finsetDeg Hlarge w : ℝ) + (finsetDeg Rres w : ℝ) ≤
          ρ * ((n : ℝ) - 1) + tol - 2 := by
        linarith only [hdeg_large_real, hn_div_r1, hRres_ub, hξn, htol_ge20, hρ1]
      linarith only [hreal, htarget_eq, h_err]
    -- Combine via the definition of s w = min cap (⌊target⌋ - a)
    have hfloor_le : (Nat.floor target : ℝ) ≤ target := Nat.floor_le htarget_nonneg
    have hlt_floor : target - 1 < (Nat.floor target : ℝ) := by
      have := Nat.lt_floor_add_one target
      linarith only [this]
    rw [abs_le]
    dsimp only [s]
    by_cases h1 : Nat.floor target ≤ finsetDeg (Hsmall \ Rres) w
    · have hmin : min (n - 3 - finsetDeg H w) (Nat.floor target - finsetDeg (Hsmall \ Rres) w) = 0 := by
        have : Nat.floor target - finsetDeg (Hsmall \ Rres) w = 0 := Nat.sub_eq_zero_of_le h1
        rw [this, Nat.min_zero]
      rw [hmin, add_zero]
      have h1r : (Nat.floor target : ℝ) ≤ (finsetDeg (Hsmall \ Rres) w : ℝ) := Nat.cast_le.mpr h1
      constructor <;> linarith only [h1r, hlt_floor, h_upper, htol_ge20]
    · push_neg at h1
      by_cases h2 : Nat.floor target - finsetDeg (Hsmall \ Rres) w ≤ n - 3 - finsetDeg H w
      · have hmin : min (n - 3 - finsetDeg H w) (Nat.floor target - finsetDeg (Hsmall \ Rres) w) =
            Nat.floor target - finsetDeg (Hsmall \ Rres) w := min_eq_right h2
        rw [hmin]
        have hsum : finsetDeg (Hsmall \ Rres) w + (Nat.floor target - finsetDeg (Hsmall \ Rres) w) =
            Nat.floor target := by omega
        rw [hsum]
        constructor <;> linarith only [hfloor_le, hlt_floor, htol_ge20]
      · push_neg at h2
        have hmin : min (n - 3 - finsetDeg H w) (Nat.floor target - finsetDeg (Hsmall \ Rres) w) =
            n - 3 - finsetDeg H w := min_eq_left (le_of_lt h2)
        rw [hmin]
        have hle_fl : finsetDeg (Hsmall \ Rres) w + (n - 3 - finsetDeg H w) ≤ Nat.floor target := by omega
        have hle_fl_r : (finsetDeg (Hsmall \ Rres) w : ℝ) + ((n - 3 - finsetDeg H w : ℕ) : ℝ) ≤
            (Nat.floor target : ℝ) := by
          have := Nat.cast_le (α := ℝ).mpr hle_fl
          rwa [Nat.cast_add] at this
        rw [Nat.cast_add]
        constructor <;> linarith only [h_lower, hle_fl_r, hfloor_le, htol_ge20]

end ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma106.Main
