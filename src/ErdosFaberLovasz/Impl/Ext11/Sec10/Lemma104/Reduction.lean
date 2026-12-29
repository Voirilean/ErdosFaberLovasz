import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.LovaszGFFactor

/-!
# Section 10.1: Lemma 10.4 Reduction from Lovász's `(g, f)`-Factor Theorem

Proves `ErdosFaberLovasz.Specs.Ext11Framework.Lemma104Statement` assuming
`ErdosFaberLovasz.Specs.LovaszGFFactor.LovaszGFFactorStatement` (Theorem 4.7),
following Section 10.1 (pp. 35–36) of Kang–Kelly–Kühn–Methuku–Osthus (arXiv:2101.04698v3).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma104.Reduction

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.LovaszGFFactor

section Helpers

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma multiGraphPart_val (H : Finset (Finset V)) :
    multiGraphPart H.val = graphPart H := by
  ext e
  simp [multiGraphPart, graphPart]

private lemma card_nbrs_eq_finsetDeg {K : Finset (Finset V)}
    (hK : ∀ e ∈ K, e.card = 2) (v : V) :
    (nbrs K v).card = finsetDeg K v := by
  unfold nbrs finsetDeg
  refine Finset.card_bij (fun u _ => ({v, u} : Finset V)) ?_ ?_ ?_
  · intro u hu
    have hu' := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hu'.2.2, by simp⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    have h1 := (Finset.mem_filter.mp hu₁).2.1
    have hmem : u₁ ∈ ({v, u₂} : Finset V) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left h1
  · intro e he
    have he' := Finset.mem_filter.mp he
    obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp (hK e he'.1)
    have hve := he'.2
    rw [hpair] at hve
    simp only [Finset.mem_insert, Finset.mem_singleton] at hve
    rcases hve with rfl | rfl
    · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm, hpair ▸ he'.1⟩, hpair.symm⟩
    · refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, ?_⟩, ?_⟩
      · rw [Finset.pair_comm]; exact hpair ▸ he'.1
      · dsimp only; rw [Finset.pair_comm]; exact hpair.symm

private lemma finsetDeg_le_card (K : Finset (Finset V)) (hK : ∀ e ∈ K, e.card = 2) (v : V) :
    finsetDeg K v ≤ Fintype.card V := by
  rw [← card_nbrs_eq_finsetDeg hK v]
  exact Finset.card_le_univ _

private lemma finsetDeg_union_disjoint (A B : Finset (Finset V)) (hdisj : Disjoint A B) (v : V) :
    finsetDeg (A ∪ B) v = finsetDeg A v + finsetDeg B v := by
  unfold finsetDeg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj

private lemma finsetDeg_incidentSubgraph_of_mem {G : Finset (Finset V)} {U : Finset V}
    {v : V} (hv : v ∈ U) :
    finsetDeg (incidentSubgraph G U) v = finsetDeg G v := by
  unfold finsetDeg incidentSubgraph
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · intro h; exact ⟨h.1.1, h.2⟩
  · intro h; exact ⟨⟨h.1, ⟨v, Finset.mem_inter.mpr ⟨h.2, hv⟩⟩⟩, h.2⟩

private lemma pair_mem_of_deg_eq_pred {G : Finset (Finset V)}
    (hG : ∀ e ∈ G, e.card = 2) {s w : V}
    (hs : finsetDeg G s = Fintype.card V - 1) (hsw : s ≠ w) :
    ({s, w} : Finset V) ∈ G := by
  have hsub : nbrs G s ⊆ Finset.univ.erase s := by
    intro u hu
    have hu' := (Finset.mem_filter.mp hu).2.1
    exact Finset.mem_erase.mpr ⟨hu', Finset.mem_univ _⟩
  have hcard : (nbrs G s).card = (Finset.univ.erase s).card := by
    rw [card_nbrs_eq_finsetDeg hG s, hs, Finset.card_erase_of_mem (Finset.mem_univ s),
      Finset.card_univ]
  have heq : nbrs G s = Finset.univ.erase s := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hw : w ∈ nbrs G s := by
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hsw.symm, Finset.mem_univ _⟩
  exact (Finset.mem_filter.mp hw).2.2

private lemma crossEdges_card_le_sum_deg {W : Type} [Fintype W] [DecidableEq W]
    (K : Finset (Finset W)) (S T : Finset W) :
    (crossEdges K S T).card ≤ ∑ t ∈ T, finsetDeg K t := by
  have hsub : crossEdges K S T ⊆ T.biUnion (fun t => K.filter (fun e => t ∈ e)) := by
    intro e he
    have he' := Finset.mem_filter.mp he
    obtain ⟨t, ht⟩ := he'.2.2
    obtain ⟨hte, htT⟩ := Finset.mem_inter.mp ht
    exact Finset.mem_biUnion.mpr ⟨t, htT, Finset.mem_filter.mpr ⟨he'.1, hte⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

private lemma crossEdges_card_le_mul {W : Type} [Fintype W] [DecidableEq W]
    (K : Finset (Finset W)) (hK : ∀ e ∈ K, e.card = 2) (S T : Finset W) (hdisj : Disjoint S T) :
    (crossEdges K S T).card ≤ T.card * S.card := by
  have hsub : crossEdges K S T ⊆ T.biUnion (fun t => S.image (fun s => ({t, s} : Finset W))) := by
    intro e he
    have he' := Finset.mem_filter.mp he
    obtain ⟨s, hs⟩ := he'.2.1
    obtain ⟨hse, hsS⟩ := Finset.mem_inter.mp hs
    obtain ⟨t, ht⟩ := he'.2.2
    obtain ⟨hte, htT⟩ := Finset.mem_inter.mp ht
    have hst : t ≠ s := fun heq => Finset.disjoint_left.mp hdisj hsS (heq ▸ htT)
    have hpair : e = ({t, s} : Finset W) := by
      have hsub2 : ({t, s} : Finset W) ⊆ e := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub2
        (by rw [hK e he'.1, Finset.card_pair hst])).symm
    exact Finset.mem_biUnion.mpr ⟨t, htT, Finset.mem_image.mpr ⟨s, hsS, hpair.symm⟩⟩
  calc
    (crossEdges K S T).card
        ≤ (T.biUnion (fun t => S.image (fun s => ({t, s} : Finset W)))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ t ∈ T, (S.image (fun s => ({t, s} : Finset W))).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ T, S.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = T.card * S.card := by rw [Finset.sum_const, smul_eq_mul]

end Helpers

set_option maxHeartbeats 1000000 in
/-- Lemma 10.4 assuming Lovász's `(g, f)`-factor theorem (Theorem 4.7). -/
theorem lemma104_of_lovasz (hLov : LovaszGFFactorStatement) : Lemma104Statement := by
  refine ⟨1 / 100, by norm_num, by norm_num, ?_⟩
  intro ρ hρ_pos hρ_le
  refine ⟨ρ ^ 2 / 200, by positivity, by nlinarith, ?_⟩
  intro ε hε_pos hε_le
  refine ⟨min (ε / 10) (ρ / 100), lt_min (by linarith) (by linarith),
    (min_le_right _ _).trans (by linarith), ?_⟩
  intro ξ hξ_pos hξ_le
  have hξ_le_ε : ξ ≤ ε / 10 := hξ_le.trans (min_le_left _ _)
  have hξ_le_ρ : ξ ≤ ρ / 100 := hξ_le.trans (min_le_right _ _)
  have h20ε_le : 20 * ε ≤ ρ ^ 2 / 10 := by nlinarith
  have h10ε_le : 10 * ε ≤ ρ / 10 := by nlinarith
  refine ⟨max 100 (Nat.ceil (100 / ξ)), by omega, ?_⟩
  intro n hn V _ _ hcard H _hlin Fam _hFam_card huniv_mem hfull Rabs habs
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 100 ≤ n := le_trans (le_max_left _ _) hn
    exact_mod_cast (by omega : 0 < n)
  have hξn_ge : (100 : ℝ) ≤ ξ * (n : ℝ) := by
    have h1 : (Nat.ceil (100 / ξ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (le_max_right _ _) hn)
    have h2 : 100 / ξ ≤ (n : ℝ) := (Nat.le_ceil _).trans h1
    linarith [(div_le_iff₀ hξ_pos).mp h2]
  have hεn_ge : (1000 : ℝ) ≤ ε * (n : ℝ) := by nlinarith
  have hρn_ge : (10000 : ℝ) ≤ ρ * (n : ℝ) := by nlinarith
  -- Basic graph sets
  set G : Finset (Finset V) := graphPart H
  set U : Finset V := highDegVerts G ε n
  set G' : Finset (Finset V) := incidentSubgraph G U
  have hG_card2 : ∀ e ∈ G, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  have hG'_sub_G : G' ⊆ G := Finset.filter_subset _ _
  have hG'_card2 : ∀ e ∈ G', e.card = 2 := fun e he => hG_card2 e (hG'_sub_G he)
  -- Unpack absorber properties
  have habs' : Rabs ⊆ G' ∧ IsTypical (ρ / 2) ξ G' Rabs Fam ∧ IsUpperRegularIn (ρ / 2) ξ G' Rabs := by
    simpa only [IsAbsorber, multiGraphPart_val, hcard, G, U, G'] using habs
  have hRabs_sub_G' : Rabs ⊆ G' := habs'.1
  have hRabs_sub_G : Rabs ⊆ G := hRabs_sub_G'.trans hG'_sub_G
  have hRabs_card2 : ∀ e ∈ Rabs, e.card = 2 := fun e he => hG_card2 e (hRabs_sub_G he)
  -- Typicality at `Finset.univ` gives degree bounds on `Rabs`
  have hRabs_deg_abs : ∀ v : V,
      |(finsetDeg Rabs v : ℝ) - (ρ / 2) * (finsetDeg G' v : ℝ)| ≤ ξ * (n : ℝ) := by
    intro v
    have htyp := (habs'.2.1 Finset.univ huniv_mem v).1
    rw [Finset.inter_univ, Finset.inter_univ, card_nbrs_eq_finsetDeg hRabs_card2 v,
      card_nbrs_eq_finsetDeg hG'_card2 v, hcard] at htyp
    exact htyp
  have hRabs_deg_le : ∀ v : V, (finsetDeg Rabs v : ℝ) ≤ (ρ / 2) * (n : ℝ) + ξ * (n : ℝ) := by
    intro v
    have h1 := (abs_le.mp (hRabs_deg_abs v)).2
    have h2 : (finsetDeg G' v : ℝ) ≤ (n : ℝ) := by
      rw [← hcard]; exact_mod_cast finsetDeg_le_card G' hG'_card2 v
    nlinarith
  -- Unpack fullness properties
  have hfull' : (1 - 10 * ε) * (n : ℝ) ≤ (U.card : ℝ) ∧
      (ρ - 15 * ε) * (n : ℝ) ≤ ((degEqVerts G (n - 1)).card : ℝ) := by
    simpa only [IsFull, hcard, G, U] using hfull
  set S_full : Finset V := degEqVerts G (n - 1)
  have hS_full_sub_U : S_full ⊆ U := by
    intro s hs
    have hds : finsetDeg G s = n - 1 := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩
    rw [hds, show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 from by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp]
    linarith [hεn_ge]
  have hU_compl_card : ((Finset.univ \ U).card : ℝ) ≤ 10 * ε * (n : ℝ) := by
    rw [Finset.card_sdiff (Finset.subset_univ U), Finset.card_univ, hcard]
    have hle : U.card ≤ n := by rw [← hcard]; exact Finset.card_le_univ U
    rw [Nat.cast_sub hle]
    linarith [hfull'.1]
  -- Define U', W = U ∪ U', L = V \ W
  set U' : Finset V :=
    (Finset.univ \ U).filter (fun w => (1 - 20 * ε / ρ) * (n : ℝ) ≤ (finsetDeg G w : ℝ))
  set W : Finset V := U ∪ U'
  set L : Finset V := Finset.univ \ W
  have hL_sub_Ucompl : L ⊆ Finset.univ \ U := by
    intro w hw
    have hw' := Finset.mem_sdiff.mp hw
    exact Finset.mem_sdiff.mpr ⟨hw'.1, fun hwu => hw'.2 (Finset.mem_union_left _ hwu)⟩
  have hL_card : (L.card : ℝ) ≤ 10 * ε * (n : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card hL_sub_Ucompl)).trans hU_compl_card
  have hW_deg_ge : ∀ w ∈ W, (1 - ρ) * (n : ℝ) ≤ (finsetDeg G w : ℝ) := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwu | hwu'
    · have h1 : (1 - ε) * (n : ℝ) ≤ (finsetDeg G w : ℝ) := (Finset.mem_filter.mp hwu).2
      have hερ : ε ≤ ρ := by linarith [h10ε_le, hε_pos]
      have hmul : (1 - ρ) * (n : ℝ) ≤ (1 - ε) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
      exact hmul.trans h1
    · have h1 : (1 - 20 * ε / ρ) * (n : ℝ) ≤ (finsetDeg G w : ℝ) := (Finset.mem_filter.mp hwu').2
      have h2 : 20 * ε / ρ ≤ ρ := (div_le_iff₀ hρ_pos).mpr (by nlinarith [h20ε_le, hρ_pos])
      have hmul : (1 - ρ) * (n : ℝ) ≤ (1 - 20 * ε / ρ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
      exact hmul.trans h1
  have hL_deg_lt : ∀ w ∈ L, ρ * (finsetDeg G w : ℝ) ≤ (ρ - 20 * ε) * (n : ℝ) := by
    intro w hw
    have hwU : w ∉ U := (Finset.mem_sdiff.mp (hL_sub_Ucompl hw)).2
    have hwU' : w ∉ U' := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ h)
    have hnot : ¬ ((1 - 20 * ε / ρ) * (n : ℝ) ≤ (finsetDeg G w : ℝ)) := fun h =>
      hwU' (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwU⟩, h⟩)
    push_neg at hnot
    have hmul := mul_le_mul_of_nonneg_left hnot.le hρ_pos.le
    have hsimp : ρ * ((1 - 20 * ε / ρ) * (n : ℝ)) = (ρ - 20 * ε) * (n : ℝ) := by
      field_simp [hρ_pos.ne']
    linarith
  -- Step 1: Construct R' covering vertices in L from S_full
  let targetL : ℕ := Nat.ceil ((ρ - 20 * ε) * (n : ℝ))
  have htargetL_ge : (ρ - 20 * ε) * (n : ℝ) ≤ (targetL : ℝ) := Nat.le_ceil _
  have htargetL_lt : (targetL : ℝ) ≤ (ρ - 20 * ε) * (n : ℝ) + 1 := by
    have hnn : (0 : ℝ) ≤ (ρ - 20 * ε) * (n : ℝ) :=
      mul_nonneg (by nlinarith only [hρ_pos, hρ_le, h20ε_le]) hn_pos.le
    exact (Nat.ceil_lt_add_one hnn).le
  let avail : V → Finset V := fun w => S_full.filter (fun s => ({s, w} : Finset V) ∉ Rabs)
  have havail_ge : ∀ w ∈ L, targetL - finsetDeg Rabs w ≤ (avail w).card := by
    intro w hw
    have hS_sub : S_full ⊆ avail w ∪ nbrs Rabs w := by
      intro s hs
      by_cases hmem : ({s, w} : Finset V) ∈ Rabs
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_, ?_⟩)
        · intro heq; subst heq
          exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ (hS_full_sub_U hs))
        · rw [Finset.pair_comm]; exact hmem
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hmem⟩)
    have hcard_S : S_full.card ≤ (avail w).card + finsetDeg Rabs w := by
      calc S_full.card ≤ (avail w ∪ nbrs Rabs w).card := Finset.card_le_card hS_sub
      _ ≤ (avail w).card + (nbrs Rabs w).card := Finset.card_union_le _ _
      _ = (avail w).card + finsetDeg Rabs w := by rw [card_nbrs_eq_finsetDeg hRabs_card2 w]
    have htarget_le_S : targetL ≤ S_full.card := by
      have : (targetL : ℝ) ≤ (S_full.card : ℝ) := by linarith [htargetL_lt, hfull'.2, hεn_ge]
      exact_mod_cast this
    omega
  have hex_A : ∀ w ∈ L, ∃ A : Finset V, A ⊆ avail w ∧ A.card = targetL - finsetDeg Rabs w :=
    fun w hw => Finset.exists_subset_card_eq (havail_ge w hw)
  let A : V → Finset V := fun w => if hw : w ∈ L then (hex_A w hw).choose else ∅
  have hA_sub : ∀ w ∈ L, A w ⊆ avail w := fun w hw => by
    simp only [A, dif_pos hw]; exact (hex_A w hw).choose_spec.1
  have hA_card : ∀ w ∈ L, (A w).card = targetL - finsetDeg Rabs w := fun w hw => by
    simp only [A, dif_pos hw]; exact (hex_A w hw).choose_spec.2
  let R' : Finset (Finset V) := L.biUnion (fun w => (A w).image (fun s => ({s, w} : Finset V)))
  have hR'_mem_iff : ∀ e : Finset V,
      e ∈ R' ↔ ∃ w ∈ L, ∃ s ∈ A w, e = ({s, w} : Finset V) := by
    intro e
    simp only [R', Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, s, hs, rfl⟩; exact ⟨w, hw, s, hs, rfl⟩
    · rintro ⟨w, hw, s, hs, rfl⟩; exact ⟨w, hw, s, hs, rfl⟩
  have hR'_sub : R' ⊆ G \ Rabs := by
    intro e he
    obtain ⟨w, hwL, s, hsA, rfl⟩ := (hR'_mem_iff e).mp he
    have hs_avail := Finset.mem_filter.mp (hA_sub w hwL hsA)
    have hs_S : s ∈ S_full := hs_avail.1
    have hsw : s ≠ w := fun heq =>
      (Finset.mem_sdiff.mp hwL).2 (Finset.mem_union_left _ (hS_full_sub_U (heq ▸ hs_S)))
    have hds : finsetDeg G s = Fintype.card V - 1 := by
      rw [hcard]; exact (Finset.mem_filter.mp hs_S).2
    exact Finset.mem_sdiff.mpr ⟨pair_mem_of_deg_eq_pred hG_card2 hds hsw, hs_avail.2⟩
  have hR'_deg_L : ∀ w ∈ L, finsetDeg R' w = targetL - finsetDeg Rabs w := by
    intro w hwL
    rw [← hA_card w hwL]
    unfold finsetDeg
    symm
    refine Finset.card_bij (fun s _ => ({s, w} : Finset V)) ?_ ?_ ?_
    · intro s hs
      exact Finset.mem_filter.mpr ⟨(hR'_mem_iff _).mpr ⟨w, hwL, s, hs, rfl⟩, by simp⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      have hs₁U : s₁ ∈ U := hS_full_sub_U (Finset.mem_filter.mp (hA_sub w hwL hs₁)).1
      have hs₁w : s₁ ≠ w := fun h => (Finset.mem_sdiff.mp hwL).2 (Finset.mem_union_left _ (h ▸ hs₁U))
      have hmem : s₁ ∈ ({s₂, w} : Finset V) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_right hs₁w
    · intro e he
      have he' := Finset.mem_filter.mp he
      obtain ⟨w', hw'L, s, hsA, rfl⟩ := (hR'_mem_iff e).mp he'.1
      have hmem : w ∈ ({s, w'} : Finset V) := he'.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hsU : s ∈ U := hS_full_sub_U (Finset.mem_filter.mp (hA_sub w' hw'L hsA)).1
      have hws : w ≠ s := fun h => (Finset.mem_sdiff.mp hwL).2 (Finset.mem_union_left _ (h ▸ hsU))
      have hww' : w = w' := hmem.resolve_left hws
      subst hww'
      exact ⟨s, hsA, rfl⟩
  have hR'_deg_W : ∀ v ∈ W, finsetDeg R' v ≤ L.card := by
    intro v hvW
    unfold finsetDeg
    have hsub : R'.filter (fun e => v ∈ e) ⊆ L.image (fun w => ({v, w} : Finset V)) := by
      intro e he
      have he' := Finset.mem_filter.mp he
      obtain ⟨w, hwL, s, hsA, rfl⟩ := (hR'_mem_iff e).mp he'.1
      have hmem : v ∈ ({s, w} : Finset V) := he'.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hvw : v ≠ w := fun h => (Finset.mem_sdiff.mp hwL).2 (h ▸ hvW)
      have hvs : v = s := hmem.resolve_right hvw
      subst hvs
      exact Finset.mem_image.mpr ⟨w, hwL, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  -- Step 2: Induced subgraph H_sub = (G \ Rabs)[W] and its pullback to VW = {w // w ∈ W}
  let H_sub : Finset (Finset V) := (G \ Rabs).filter (fun e => e ⊆ W)
  let VW := {w : V // w ∈ W}
  let liftEdge : Finset VW → Finset V := fun e => e.map ⟨Subtype.val, Subtype.val_injective⟩
  let dropEdge : Finset V → Finset VW := fun e => e.subtype (· ∈ W)
  have hlift_drop : ∀ e : Finset V, e ⊆ W → liftEdge (dropEdge e) = e := by
    intro e heW
    ext x
    simp only [liftEdge, dropEdge, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, heW hx⟩, hx, rfl⟩
  have hdrop_lift : ∀ e : Finset VW, dropEdge (liftEdge e) = e := by
    intro e
    ext y
    change y ∈ (e.map ⟨Subtype.val, Subtype.val_injective⟩).subtype (· ∈ W) ↔ y ∈ e
    rw [Finset.mem_subtype, Finset.mem_map]
    constructor
    · rintro ⟨z, hz, hzy⟩; exact Subtype.ext hzy ▸ hz
    · intro hy; exact ⟨y, hy, rfl⟩
  let H_W : Finset (Finset VW) := H_sub.image dropEdge
  have hH_W_card2 : ∀ e ∈ H_W, e.card = 2 := by
    intro e he
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
    have he0' := Finset.mem_filter.mp he0
    have h2 : e0.card = 2 := hG_card2 e0 (Finset.mem_sdiff.mp he0'.1).1
    have hcard_eq : (dropEdge e0).card = (liftEdge (dropEdge e0)).card :=
      (Finset.card_map _).symm
    rw [hlift_drop e0 he0'.2] at hcard_eq
    exact hcard_eq.trans h2
  have hH_W_deg : ∀ w : VW, finsetDeg H_W w = finsetDeg H_sub w.1 := by
    intro w
    unfold finsetDeg
    refine Finset.card_bij (fun e _ => liftEdge e) ?_ ?_ ?_
    · intro e he
      dsimp only
      have he' := Finset.mem_filter.mp he
      obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he'.1
      have he0' := Finset.mem_filter.mp he0
      rw [hlift_drop e0 he0'.2]
      exact Finset.mem_filter.mpr ⟨he0, (Finset.mem_subtype.mp he'.2)⟩
    · intro e₁ _ e₂ _ heq
      have := congrArg dropEdge heq
      rwa [hdrop_lift, hdrop_lift] at this
    · intro e0 he0
      have he0' := Finset.mem_filter.mp he0
      have he0_sub := (Finset.mem_filter.mp he0'.1).2
      refine ⟨dropEdge e0, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨e0, he0'.1, rfl⟩, Finset.mem_subtype.mpr he0'.2⟩,
        hlift_drop e0 he0_sub⟩
  have hH_sub_deg_ge : ∀ w ∈ W,
      (1 - 2 * ρ) * (n : ℝ) ≤ (finsetDeg H_sub w : ℝ) := by
    intro w hwW
    have hsub : G.filter (fun e => w ∈ e) ⊆
        H_sub.filter (fun e => w ∈ e) ∪ Rabs.filter (fun e => w ∈ e) ∪
          L.image (fun x => ({w, x} : Finset V)) := by
      intro e he
      have he' := Finset.mem_filter.mp he
      by_cases hR : e ∈ Rabs
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hR, he'.2⟩))
      · by_cases heW : e ⊆ W
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he'.1, hR⟩, heW⟩, he'.2⟩))
        · obtain ⟨x, hxe, hxW⟩ := Finset.not_subset.mp heW
          have hxL : x ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxW⟩
          have hwx : w ≠ x := fun h => hxW (h ▸ hwW)
          have hpair : e = ({w, x} : Finset V) := by
            have hsub2 : ({w, x} : Finset V) ⊆ e := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact he'.2
              · exact hxe
            exact (Finset.eq_of_subset_of_card_le hsub2
              (by rw [hG_card2 e he'.1, Finset.card_pair hwx])).symm
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxL, hpair.symm⟩)
    have hcard_le : finsetDeg G w ≤ finsetDeg H_sub w + finsetDeg Rabs w + L.card := by
      calc finsetDeg G w
          ≤ (H_sub.filter (fun e => w ∈ e) ∪ Rabs.filter (fun e => w ∈ e) ∪
              L.image (fun x => ({w, x} : Finset V))).card := Finset.card_le_card hsub
        _ ≤ (H_sub.filter (fun e => w ∈ e) ∪ Rabs.filter (fun e => w ∈ e)).card +
              (L.image (fun x => ({w, x} : Finset V))).card := Finset.card_union_le _ _
        _ ≤ finsetDeg H_sub w + finsetDeg Rabs w + L.card :=
              Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le
    have hcard_le_R : (finsetDeg G w : ℝ) ≤
        (finsetDeg H_sub w : ℝ) + (finsetDeg Rabs w : ℝ) + (L.card : ℝ) := by
      exact_mod_cast hcard_le
    have hW_deg_w := hW_deg_ge w hwW
    have hRabs_w := hRabs_deg_le w
    have h20ε_div : 20 * ε / ρ ≤ ρ / 10 := (div_le_iff₀ hρ_pos).mpr (by nlinarith)
    nlinarith only [hcard_le_R, hW_deg_w, hRabs_w, hL_card, h20ε_div, hξ_le_ρ, h10ε_le, hρ_pos, hρ_le, hn_pos]
  -- Step 3: Define f, g on VW and verify Lovász's conditions
  let f : VW → ℕ := fun w =>
    Nat.floor (ρ * (finsetDeg G w.1 : ℝ) + ξ * (n : ℝ)) - finsetDeg Rabs w.1 - finsetDeg R' w.1
  let g : VW → ℕ := fun w => f w - 1
  have hfloor_ge : ∀ w : VW,
      ρ * (finsetDeg G w.1 : ℝ) + ξ * (n : ℝ) - 1 ≤
        (Nat.floor (ρ * (finsetDeg G w.1 : ℝ) + ξ * (n : ℝ)) : ℝ) := fun w =>
    (Nat.sub_one_lt_floor _).le
  have hfloor_le : ∀ w : VW,
      (Nat.floor (ρ * (finsetDeg G w.1 : ℝ) + ξ * (n : ℝ)) : ℝ) ≤
        ρ * (finsetDeg G w.1 : ℝ) + ξ * (n : ℝ) := fun w =>
    Nat.floor_le (by positivity)
  have hsum_le_floor : ∀ w : VW,
      finsetDeg Rabs w.1 + finsetDeg R' w.1 + 10 ≤
        Nat.floor (ρ * (finsetDeg G w.1 : ℝ) + ξ * (n : ℝ)) := by
    intro w
    have hR'w : (finsetDeg R' w.1 : ℝ) ≤ 10 * ε * (n : ℝ) :=
      (Nat.cast_le.mpr (hR'_deg_W w.1 w.2)).trans hL_card
    have h1 : (finsetDeg Rabs w.1 : ℝ) + (finsetDeg R' w.1 : ℝ) + 10 ≤
        (Nat.floor (ρ * (finsetDeg G w.1 : ℝ) + ξ * (n : ℝ)) : ℝ) := by
      have hdGw := hW_deg_ge w.1 w.2
      have hfl := hfloor_ge w
      have hRb := hRabs_deg_le w.1
      nlinarith only [hdGw, hfl, hRb, hR'w, hρ_pos, hρ_le, h10ε_le, hρn_ge, hn_pos]
    exact_mod_cast h1
  have hf_bounds : ∀ w : VW,
      (ρ / 4) * (n : ℝ) ≤ (f w : ℝ) ∧ (f w : ℝ) ≤ 2 * ρ * (n : ℝ) := by
    intro w
    have hR'w : (finsetDeg R' w.1 : ℝ) ≤ 10 * ε * (n : ℝ) :=
      (Nat.cast_le.mpr (hR'_deg_W w.1 w.2)).trans hL_card
    have hsum := hsum_le_floor w
    have hf_cast : (f w : ℝ) =
        (Nat.floor (ρ * (finsetDeg G w.1 : ℝ) + ξ * (n : ℝ)) : ℝ) -
          (finsetDeg Rabs w.1 : ℝ) - (finsetDeg R' w.1 : ℝ) := by
      simp only [f]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have hdGw_ge := hW_deg_ge w.1 w.2
    have hdGw_le : (finsetDeg G w.1 : ℝ) ≤ (n : ℝ) := by
      rw [← hcard]; exact_mod_cast finsetDeg_le_card G hG_card2 w.1
    have hRb := hRabs_deg_le w.1
    have hfl_ge := hfloor_ge w
    have hfl_le := hfloor_le w
    constructor
    · nlinarith only [hf_cast, hdGw_ge, hRb, hR'w, hfl_ge, hρ_pos, hρ_le, h10ε_le, hρn_ge, hn_pos]
    · nlinarith only [hf_cast, hdGw_le, hfl_le, hξ_le_ρ, hρ_pos, hn_pos]
  have hg_bounds : ∀ w : VW,
      (ρ / 4) * (n : ℝ) - 1 ≤ (g w : ℝ) ∧ (g w : ℝ) ≤ 2 * ρ * (n : ℝ) := by
    intro w
    have hf := hf_bounds w
    have hf_pos : 1 ≤ f w := by
      have : (1 : ℝ) ≤ (f w : ℝ) := by linarith only [hf.1, hρn_ge]
      exact_mod_cast this
    have hg_cast : (g w : ℝ) = (f w : ℝ) - 1 := by
      simp only [g]; rw [Nat.cast_sub hf_pos]; simp
    constructor <;> linarith only [hg_cast, hf.1, hf.2]
  have hLov_cond1 : ∀ x : VW, g x < f x ∧ f x ≤ finsetDeg H_W x := by
    intro x
    have hf := hf_bounds x
    have hdegx := hH_sub_deg_ge x.1 x.2
    rw [← hH_W_deg x] at hdegx
    constructor
    · have hf_pos : 1 ≤ f x := by
        have : (1 : ℝ) ≤ (f x : ℝ) := by linarith only [hf.1, hρn_ge]
        exact_mod_cast this
      simp only [g]; omega
    · have : (f x : ℝ) ≤ (finsetDeg H_W x : ℝ) := by
        nlinarith only [hf.2, hdegx, hρ_le, hn_pos]
      exact_mod_cast this
  have hLov_cond2 : ∀ S T : Finset VW, Disjoint S T →
      (crossEdges H_W S T).card ≤ (∑ s ∈ S, f s) + (∑ t ∈ T, (finsetDeg H_W t - g t)) := by
    intro S T hdisj
    by_cases hS : (S.card : ℝ) ≤ (1 - 5 * ρ) * (n : ℝ)
    · have h1 : (crossEdges H_W S T).card ≤ T.card * S.card :=
        crossEdges_card_le_mul H_W hH_W_card2 S T hdisj
      have h2 : T.card * S.card ≤ ∑ t ∈ T, (finsetDeg H_W t - g t) := by
        calc T.card * S.card = ∑ _t ∈ T, S.card := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ t ∈ T, (finsetDeg H_W t - g t) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hdegt := hH_sub_deg_ge t.1 t.2
            rw [← hH_W_deg t] at hdegt
            have hgt := (hg_bounds t).2
            have hR : (S.card : ℝ) + (g t : ℝ) ≤ (finsetDeg H_W t : ℝ) := by
              nlinarith only [hS, hgt, hdegt, hρ_le, hn_pos]
            have hN : S.card + g t ≤ finsetDeg H_W t := by exact_mod_cast hR
            omega
      exact h1.trans (h2.trans (Nat.le_add_left _ _))
    · push_neg at hS
      have hVW_card : Fintype.card VW ≤ n := by
        rw [Fintype.card_coe, ← hcard]; exact Finset.card_le_univ W
      have hST_le : S.card + T.card ≤ n := by
        have := Finset.card_union_of_disjoint hdisj
        have hle : (S ∪ T).card ≤ Fintype.card VW := Finset.card_le_univ _
        omega
      have hT_lt : (T.card : ℝ) ≤ 5 * ρ * (n : ℝ) := by
        have hST_R : (S.card : ℝ) + (T.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hST_le
        linarith
      have hsum_g_le_f : ∑ t ∈ T, g t ≤ ∑ s ∈ S, f s := by
        have h1 : ((∑ t ∈ T, g t : ℕ) : ℝ) ≤ (T.card : ℝ) * (2 * ρ * (n : ℝ)) := by
          push_cast
          calc ∑ t ∈ T, (g t : ℝ) ≤ ∑ _t ∈ T, (2 * ρ * (n : ℝ)) :=
                Finset.sum_le_sum fun t _ => (hg_bounds t).2
            _ = (T.card : ℝ) * (2 * ρ * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        have h2 : (S.card : ℝ) * ((ρ / 4) * (n : ℝ)) ≤ ((∑ s ∈ S, f s : ℕ) : ℝ) := by
          push_cast
          calc (S.card : ℝ) * ((ρ / 4) * (n : ℝ))
              = ∑ _s ∈ S, ((ρ / 4) * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ s ∈ S, (f s : ℝ) := Finset.sum_le_sum fun s _ => (hf_bounds s).1
        have h3 : (T.card : ℝ) * (2 * ρ * (n : ℝ)) ≤ (S.card : ℝ) * ((ρ / 4) * (n : ℝ)) := by
          calc (T.card : ℝ) * (2 * ρ * (n : ℝ))
              ≤ (5 * ρ * (n : ℝ)) * (2 * ρ * (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hT_lt (by positivity)
            _ ≤ ((1 - 5 * ρ) * (n : ℝ)) * ((ρ / 4) * (n : ℝ)) := by
                have hcoeff : 10 * ρ ^ 2 ≤ (1 - 5 * ρ) * (ρ / 4) := by
                  nlinarith only [hρ_pos, hρ_le]
                have hnn : 0 ≤ (n : ℝ) * (n : ℝ) := by positivity
                nlinarith only [hcoeff, hnn]
            _ ≤ (S.card : ℝ) * ((ρ / 4) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hS.le (by positivity)
        exact_mod_cast (h1.trans (h3.trans h2))
      have hsum_split : ∑ t ∈ T, finsetDeg H_W t =
          (∑ t ∈ T, g t) + (∑ t ∈ T, (finsetDeg H_W t - g t)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hlt := hLov_cond1 t
        omega
      have hcross := crossEdges_card_le_sum_deg H_W S T
      omega
  -- Step 4: Obtain (g, f)-factor F_W in H_W and lift back to R'' ⊆ H_sub
  obtain ⟨F_W, hFW_sub, hFW_deg⟩ := hLov H_W hH_W_card2 g f hLov_cond1 hLov_cond2
  let R'' : Finset (Finset V) := F_W.image liftEdge
  have hR''_sub_Hsub : R'' ⊆ H_sub := by
    intro e he
    obtain ⟨eW, heW, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨e0, he0, heW_eq⟩ := Finset.mem_image.mp (hFW_sub heW)
    rw [← heW_eq, hlift_drop e0 (Finset.mem_filter.mp he0).2]
    exact he0
  have hR''_sub_G : R'' ⊆ G \ Rabs := hR''_sub_Hsub.trans (Finset.filter_subset _ _)
  have hR''_disj_R' : Disjoint R' R'' := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨w, hwL, s, _, rfl⟩ := (hR'_mem_iff e).mp he1
    have hsubW : ({s, w} : Finset V) ⊆ W := (Finset.mem_filter.mp (hR''_sub_Hsub he2)).2
    exact (Finset.mem_sdiff.mp hwL).2 (hsubW (by simp))
  have hR''_deg_W : ∀ w : VW, finsetDeg R'' w.1 = finsetDeg F_W w := by
    intro w
    unfold finsetDeg
    symm
    refine Finset.card_bij (fun e _ => liftEdge e) ?_ ?_ ?_
    · intro e he
      have he' := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, he'.1, rfl⟩, ?_⟩
      exact Finset.mem_map.mpr ⟨w, he'.2, rfl⟩
    · intro e₁ _ e₂ _ heq
      have := congrArg dropEdge heq
      rwa [hdrop_lift, hdrop_lift] at this
    · intro e he
      have he' := Finset.mem_filter.mp he
      obtain ⟨eW, heW, rfl⟩ := Finset.mem_image.mp he'.1
      have hmw : w ∈ eW := by
        obtain ⟨u, hu, huw⟩ := Finset.mem_map.mp he'.2
        have : u = w := Subtype.ext huw
        exact this ▸ hu
      exact ⟨eW, Finset.mem_filter.mpr ⟨heW, hmw⟩, rfl⟩
  have hR''_deg_L : ∀ w ∈ L, finsetDeg R'' w = 0 := by
    intro w hwL
    unfold finsetDeg
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hwe
    have hsubW : e ⊆ W := (Finset.mem_filter.mp (hR''_sub_Hsub he)).2
    exact (Finset.mem_sdiff.mp hwL).2 (hsubW hwe)
  -- Step 5: Assemble Rreg = R' ∪ R'' and verify IsRegularisingReservoir
  let Rreg : Finset (Finset V) := R' ∪ R''
  have hRreg_sub : Rreg ⊆ G \ Rabs := Finset.union_subset hR'_sub hR''_sub_G
  have hRabs_disj_Rreg : Disjoint Rabs Rreg := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_sdiff.mp (hRreg_sub he2)).2 he1
  have hRres_deg : ∀ v : V,
      finsetDeg (Rabs ∪ Rreg) v = finsetDeg Rabs v + finsetDeg R' v + finsetDeg R'' v := by
    intro v
    rw [finsetDeg_union_disjoint Rabs Rreg hRabs_disj_Rreg v,
      finsetDeg_union_disjoint R' R'' hR''_disj_R' v, add_assoc]
  refine ⟨Rreg, ?_⟩
  simp only [IsRegularisingReservoir, hcard]
  refine ⟨hRreg_sub, ?_, ?_⟩
  · -- (R1): v ∈ U
    intro v hvU
    have hvW : v ∈ W := Finset.mem_union_left _ hvU
    let w : VW := ⟨v, hvW⟩
    have hdeg := hRres_deg v
    rw [hR''_deg_W w] at hdeg
    have hlo := (hFW_deg w).1
    have hhi := (hFW_deg w).2
    have hsum := hsum_le_floor w
    dsimp only [g, f, w] at hlo hhi hsum hdeg
    have hdeg_ge : (Nat.floor (ρ * (finsetDeg G v : ℝ) + ξ * (n : ℝ)) : ℝ) - 1 ≤
        (finsetDeg (Rabs ∪ Rreg) v : ℝ) := by
      have hN : Nat.floor (ρ * (finsetDeg G v : ℝ) + ξ * (n : ℝ)) - 1 ≤
          finsetDeg (Rabs ∪ Rreg) v := by omega
      have hR : ((Nat.floor (ρ * (finsetDeg G v : ℝ) + ξ * (n : ℝ)) - 1 : ℕ) : ℝ) ≤
          (finsetDeg (Rabs ∪ Rreg) v : ℝ) := by exact_mod_cast hN
      rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor _)] at hR
      simpa using hR
    have hdeg_le : (finsetDeg (Rabs ∪ Rreg) v : ℝ) ≤
        (Nat.floor (ρ * (finsetDeg G v : ℝ) + ξ * (n : ℝ)) : ℝ) := by
      have hN : finsetDeg (Rabs ∪ Rreg) v ≤
          Nat.floor (ρ * (finsetDeg G v : ℝ) + ξ * (n : ℝ)) := by omega
      exact_mod_cast hN
    rw [abs_le]
    constructor <;> linarith [hfloor_ge w, hfloor_le w]
  · -- (R2): w ∉ U
    intro v hvU
    have hvG_lt : (finsetDeg G v : ℝ) < (1 - ε) * (n : ℝ) := by
      by_contra hge
      push_neg at hge
      exact hvU (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hge⟩)
    by_cases hvW : v ∈ W
    · -- v ∈ U'
      have hvU' : v ∈ U' := (Finset.mem_union.mp hvW).resolve_left hvU
      have hv_deg_ge : (1 - 20 * ε / ρ) * (n : ℝ) ≤ (finsetDeg G v : ℝ) :=
        (Finset.mem_filter.mp hvU').2
      have hρ_deg_ge : (ρ - 20 * ε) * (n : ℝ) ≤ ρ * (finsetDeg G v : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hv_deg_ge hρ_pos.le
        have hsimp : ρ * ((1 - 20 * ε / ρ) * (n : ℝ)) = (ρ - 20 * ε) * (n : ℝ) := by
          field_simp [hρ_pos.ne']
        linarith
      let w : VW := ⟨v, hvW⟩
      have hdeg := hRres_deg v
      rw [hR''_deg_W w] at hdeg
      have hlo := (hFW_deg w).1
      have hhi := (hFW_deg w).2
      have hsum := hsum_le_floor w
      dsimp only [g, f, w] at hlo hhi hsum hdeg
      have hdeg_ge : (Nat.floor (ρ * (finsetDeg G v : ℝ) + ξ * (n : ℝ)) : ℝ) - 1 ≤
          (finsetDeg (Rabs ∪ Rreg) v : ℝ) := by
        have hN : Nat.floor (ρ * (finsetDeg G v : ℝ) + ξ * (n : ℝ)) - 1 ≤
            finsetDeg (Rabs ∪ Rreg) v := by omega
        have hR : ((Nat.floor (ρ * (finsetDeg G v : ℝ) + ξ * (n : ℝ)) - 1 : ℕ) : ℝ) ≤
            (finsetDeg (Rabs ∪ Rreg) v : ℝ) := by exact_mod_cast hN
        rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor _)] at hR
        simpa using hR
      have hdeg_le : (finsetDeg (Rabs ∪ Rreg) v : ℝ) ≤
          (Nat.floor (ρ * (finsetDeg G v : ℝ) + ξ * (n : ℝ)) : ℝ) := by
        have hN : finsetDeg (Rabs ∪ Rreg) v ≤
            Nat.floor (ρ * (finsetDeg G v : ℝ) + ξ * (n : ℝ)) := by omega
        exact_mod_cast hN
      refine ⟨max_le ?_ ?_, ?_⟩
      · linarith [hfloor_ge w]
      · linarith [hfloor_ge w]
      · nlinarith [hfloor_le w]
    · -- v ∈ L
      have hvL : v ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvW⟩
      have hdeg := hRres_deg v
      rw [hR'_deg_L v hvL, hR''_deg_L v hvL, add_zero] at hdeg
      have hRb_le_target : finsetDeg Rabs v ≤ targetL := by
        have : (finsetDeg Rabs v : ℝ) ≤ (targetL : ℝ) := by
          have := hRabs_deg_le v
          nlinarith [htargetL_ge]
        exact_mod_cast this
      have hdeg_eq : finsetDeg (Rabs ∪ Rreg) v = targetL := by omega
      rw [hdeg_eq]
      refine ⟨max_le ?_ ?_, ?_⟩
      · linarith [hL_deg_lt v hvL, htargetL_ge]
      · exact htargetL_ge
      · nlinarith [htargetL_lt]

end ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma104.Reduction
