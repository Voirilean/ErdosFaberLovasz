import Mathlib
import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Cor96Aux
import ErdosFaberLovasz.Specs.Thm95Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.EvenRed.Helpers
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.EvenRed.Decomp

/-!
# Theorem 9.5 reduction using the even-order spanning linear forest lemma
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.EvenRed.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Cor96Aux
open ErdosFaberLovasz.Specs.Thm95Aux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven.Main
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.EvenRed

private lemma subgraph_props {V : Type} [Fintype V] [DecidableEq V]
    {n δ t : ℕ} {p ε ε' ν : ℝ}
    (hp0 : 0 < p) (hε'_pos : 0 < ε') (hε_le_ε' : ε ≤ ε')
    (hε_le_p10 : ε ≤ p / 10) (hε_le_p8 : ε ≤ p / 8) (hν_le_p10 : ν ≤ p / 10)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hnV : Fintype.card V = n)
    (h2t_le_pε' : (2 * (t : ℝ)) ≤ (3 * p / 8) * ε' * (n : ℝ))
    (h2t_le_p4 : (2 * (t : ℝ)) ≤ (p / 4) * (n : ℝ) + (p / 10) * (n : ℝ))
    (hδ_lb : (p - 3 * ε - ν) * (n : ℝ) ≤ (δ : ℝ))
    {G G' : Finset (Finset V)} (hG'G : G' ⊆ G)
    (hGreg : IsLowerRegular p ε G) (hdeg_lb : ∀ v : V, δ ≤ finsetDeg G v)
    (hdrop : ∀ v : V, finsetDeg G v ≤ finsetDeg G' v + 2 * t) :
    IsLowerRegular (p / 2) ε' G' ∧
      (∀ v : V, (p / 4) * (n : ℝ) ≤ (finsetDeg G' v : ℝ)) := by
  constructor
  · intro S T hdisj hS hT
    have hS_ε : ε * (Fintype.card V : ℝ) ≤ (S.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hε_le_ε' (Nat.cast_nonneg _)) hS
    have hT_ε : ε * (Fintype.card V : ℝ) ≤ (T.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hε_le_ε' (Nat.cast_nonneg _)) hT
    have hG_lb := hGreg S T hdisj hS_ε hT_ε
    have hsub_cross : crossEdges G S T ⊆ crossEdges G' S T ∪ crossEdges (G \ G') S T := by
      intro e he; rcases Finset.mem_filter.mp he with ⟨heG, hST⟩
      by_cases he' : e ∈ G'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he', hST⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heG, he'⟩, hST⟩)
    have hcard_split : (crossEdges G S T).card ≤
        (crossEdges G' S T).card + (crossEdges (G \ G') S T).card :=
      le_trans (Finset.card_le_card hsub_cross) (Finset.card_union_le _ _)
    have hdiff_ub : (crossEdges (G \ G') S T).card ≤ S.card * (2 * t) := by
      calc (crossEdges (G \ G') S T).card
          ≤ ∑ v ∈ S, finsetDeg (G \ G') v := card_crossEdges_le_sum_deg (G \ G') S T
        _ ≤ ∑ _v ∈ S, (2 * t) := Finset.sum_le_sum fun v _ => by
            have := finsetDeg_sdiff_add hG'G v; have := hdrop v; omega
        _ = S.card * (2 * t) := by simp
    have hdiff_real : ((crossEdges (G \ G') S T).card : ℝ) ≤
        (3 * p / 8) * (S.card : ℝ) * (T.card : ℝ) := by
      have hcast : ((crossEdges (G \ G') S T).card : ℝ) ≤ (S.card : ℝ) * (2 * (t : ℝ)) := by
        exact_mod_cast hdiff_ub
      have hT_ge : ε' * (n : ℝ) ≤ (T.card : ℝ) := by rw [← hnV]; exact hT
      have h2t_T : (2 * (t : ℝ)) ≤ (3 * p / 8) * (T.card : ℝ) := by
        have := mul_le_mul_of_nonneg_left hT_ge (by linarith only [hp0] : (0 : ℝ) ≤ 3 * p / 8)
        linarith only [h2t_le_pε', this]
      have := mul_le_mul_of_nonneg_left h2t_T (Nat.cast_nonneg S.card)
      linarith only [hcast, this]
    have hsplit_real : ((crossEdges G S T).card : ℝ) ≤
        ((crossEdges G' S T).card : ℝ) + ((crossEdges (G \ G') S T).card : ℝ) := by
      exact_mod_cast hcard_split
    have hST_nn : (0 : ℝ) ≤ (S.card : ℝ) * (T.card : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hcoef : (p / 2 - ε') * ((S.card : ℝ) * (T.card : ℝ)) ≤
        (p - ε - 3 * p / 8) * ((S.card : ℝ) * (T.card : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hε'_pos, hε_le_p8]) hST_nn
    linarith only [hG_lb, hsplit_real, hdiff_real, hcoef]
  · intro v
    have hdv : (δ : ℝ) ≤ (finsetDeg G v : ℝ) := by exact_mod_cast hdeg_lb v
    have hdrop_r : (finsetDeg G v : ℝ) ≤ (finsetDeg G' v : ℝ) + 2 * (t : ℝ) := by exact_mod_cast hdrop v
    have hcoef_deg : (p / 4 + p / 4 + p / 10) * (n : ℝ) ≤ (p - 3 * ε - ν) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hε_le_p10, hν_le_p10]) hn_pos.le
    linarith only [hδ_lb, hdv, hdrop_r, h2t_le_p4, hcoef_deg]

theorem thm95_of_even_components
    (hReg : RegularOptimalColoringStatement)
    (hLink : SpanningLinearForestEvenStatement)
    (hHakimi : HakimiStatement) :
    Theorem95Statement := by
  intro p hp0 hp1
  obtain ⟨c_reg, hc_reg_pos, hc_reg_le1, hReg_body⟩ := hReg (p / 2) (by linarith) (by linarith)
  obtain ⟨c_link, hc_link_pos, _, hLink_body⟩ :=
    hLink (p / 2) (p / 4) (by linarith) (by linarith) (by linarith) (by linarith)
  let ε' : ℝ := min (min c_reg c_link) (p / 8)
  have hε'_pos : 0 < ε' := lt_min (lt_min hc_reg_pos hc_link_pos) (by linarith)
  have hε'_le_reg : ε' ≤ c_reg := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε'_le_link : ε' ≤ c_link := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε'_le1 : ε' ≤ 1 := le_trans hε'_le_reg hc_reg_le1
  obtain ⟨n_reg, hn_reg_ge1, hReg_n⟩ := hReg_body ε' hε'_pos hε'_le_reg
  obtain ⟨n_link, _, hLink_n⟩ := hLink_body ε' hε'_pos hε'_le_link
  let c0 : ℝ := min (min ε' (p / 10)) (p * p * ε' / 176)
  have hc0_pos : 0 < c0 := lt_min (lt_min hε'_pos (by linarith)) (by positivity)
  have hc0_le1 : c0 ≤ 1 := le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) hε'_le1
  refine ⟨c0, hc0_pos, hc0_le1, ?_⟩
  intro ε hε0 hεc0 ν hν0 hνc0
  have hε_le_ε' : ε ≤ ε' := le_trans hεc0 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_le_p10 : ε ≤ p / 10 := le_trans hεc0 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_le_p8 : ε ≤ p / 8 := by linarith
  have hν_le_p10 : ν ≤ p / 10 := le_trans hνc0 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hν_le_quad : ν ≤ p * p * ε' / 176 := le_trans hνc0 (min_le_right _ _)
  let n0 : ℕ :=
    max (max n_reg n_link)
      (max (Nat.ceil (1 / ε)) (max (Nat.ceil (40 / p)) (Nat.ceil (16 / (p * ε')))))
  have hn0_ge1 : 1 ≤ n0 := le_trans hn_reg_ge1 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨n0, hn0_ge1, ?_⟩
  intro n hn hnEven V _ _ hnV G hG2 hGreg Δ δ hdeg_bounds ⟨vΔ, _⟩ ⟨wδ, hwδ⟩ hgap hdef_cond
  have hn_reg_le : n_reg ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_link_le : n_link ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnε : 1 ≤ ε * (n : ℝ) := by
    have h1 : (1 / ε : ℝ) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    exact (div_le_iff₀ hε0).mp h1 |>.trans_eq (mul_comm _ _)
  have hn_p40 : 40 ≤ p * (n : ℝ) := by
    have h1 : (40 / p : ℝ) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _)
        (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn)
    linarith [(div_le_iff₀ hp0).mp h1]
  have hn_pε'16 : 16 ≤ p * ε' * (n : ℝ) := by
    have h1 : (16 / (p * ε') : ℝ) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _)
        (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn)
    linarith [(div_le_iff₀ (mul_pos hp0 hε'_pos)).mp h1]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_trans hn0_ge1 hn : 1 ≤ n)
  let d : V → ℕ := fun v => Δ - finsetDeg G v
  have hd_sum_add : (∑ v : V, d v) + ∑ v : V, finsetDeg G v = n * Δ := by
    rw [← Finset.sum_add_distrib]
    simp_rw [show ∀ v : V, d v + finsetDeg G v = Δ from fun v => Nat.sub_add_cancel (hdeg_bounds v).2]
    simp [hnV]
  have hd_even : Even (∑ v : V, d v) := by
    rcases hnEven with ⟨q, hq⟩
    have hGsum := sum_finsetDeg_eq_two_mul_card G hG2
    have hmul : n * Δ = 2 * (q * Δ) := by rw [hq]; ring
    exact ⟨q * Δ - G.card, by omega⟩
  have hd_max : ∃ w : V, (∀ v : V, d v ≤ d w) ∧ d w ≤ ∑ v ∈ Finset.univ.erase w, d v := by
    refine ⟨wδ, fun v => by have := (hdeg_bounds v).1; dsimp [d]; omega, ?_⟩
    have hsplit : d wδ + ∑ v ∈ Finset.univ.erase wδ, d v = ∑ v : V, (Δ - finsetDeg G v) :=
      Finset.add_sum_erase Finset.univ d (Finset.mem_univ wδ)
    have hdw : d wδ = Δ - δ := by simp [d, hwδ]
    omega
  obtain ⟨A, hA2, hAdeg⟩ := hHakimi d hd_even hd_max
  let m : ℕ := Nat.floor ((p / 4) * (n : ℝ) / 5)
  have hm_ge_real : (p / 4) * (n : ℝ) / 10 ≤ (m : ℝ) := by linarith [Nat.sub_one_lt_floor ((p / 4) * (n : ℝ) / 5)]
  have hm_le_real : (m : ℝ) ≤ (p / 4) * (n : ℝ) / 5 := Nat.floor_le (by positivity)
  have hm_ge1 : 1 ≤ m := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (m : ℝ))
  let D : ℕ := Δ - δ
  have hD_deg : ∀ v : V, multiDeg A v ≤ D := fun v => by
    rw [hAdeg v]; have := (hdeg_bounds v).1; dsimp [d, D]; omega
  let t : ℕ := 2 * D + A.card / m + 1
  obtain ⟨M, hM2, hMmatch, hMcard, hMsum⟩ :=
    decompose_multigraph_into_matchings A hA2 D m t hm_ge1 hD_deg (le_refl t)
  have hAcard_le : 2 * A.card ≤ n * D := by
    rw [← sum_multiDeg_eq_two_mul_card A hA2]
    calc ∑ v : V, multiDeg A v ≤ ∑ _v : V, D := Finset.sum_le_sum (fun v _ => hD_deg v)
      _ = n * D := by simp [hnV]
  have hD_real : (D : ℝ) ≤ ν * (n : ℝ) := by
    have hδΔ : δ ≤ Δ := by have := hdeg_bounds wδ; omega
    have hcast : (D : ℝ) = (Δ : ℝ) - (δ : ℝ) := Nat.cast_sub hδΔ
    linarith
  have hAdiv_real : ((A.card / m : ℕ) : ℝ) ≤ (20 / p) * ν * (n : ℝ) := by
    have h1 : ((A.card / m : ℕ) : ℝ) * (m : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Nat.div_mul_le_self A.card m
    have h2 : (A.card : ℝ) ≤ (n : ℝ) * (D : ℝ) / 2 := by
      have : (2 : ℝ) * (A.card : ℝ) ≤ (n : ℝ) * (D : ℝ) := by exact_mod_cast hAcard_le
      linarith
    have h3 : (A.card : ℝ) ≤ ν * (n : ℝ) * (n : ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_left hD_real hn_pos.le; linarith
    have h4 : ((A.card / m : ℕ) : ℝ) * (p * (n : ℝ) / 40) ≤ ν * (n : ℝ) * (n : ℝ) / 2 :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) (le_trans h1 h3)
    have h5 := (le_div_iff₀ (by positivity : 0 < p * (n : ℝ) / 40)).mpr h4
    have h6 : (ν * (n : ℝ) * (n : ℝ) / 2) / (p * (n : ℝ) / 40) = (20 / p) * ν * (n : ℝ) := by
      field_simp [hp0.ne', hn_pos.ne']; ring
    linarith
  have ht_real : (t : ℝ) ≤ (2 + 20 / p) * ν * (n : ℝ) + 1 := by
    have : (t : ℝ) = 2 * (D : ℝ) + ((A.card / m : ℕ) : ℝ) + 1 := by dsimp [t]; push_cast; ring
    linarith
  have h2t_coef : 2 * (2 + 20 / p) * ν ≤ (p / 4) * ε' := by
    have h1 : 2 + 20 / p ≤ 22 / p := by
      have : (2 : ℝ) ≤ 2 / p := (le_div_iff₀ hp0).mpr (by linarith only [hp1])
      linarith only [this, show 2 / p + 20 / p = 22 / p by ring]
    have hstep1 : 2 * (2 + 20 / p) * ν ≤ (44 / p) * ν := by
      have := mul_le_mul_of_nonneg_right h1 hν0.le
      linarith only [this, show 2 * (22 / p * ν) = (44 / p) * ν by ring]
    have hstep2 : (44 / p) * ν ≤ (44 / p) * (p * p * ε' / 176) :=
      mul_le_mul_of_nonneg_left hν_le_quad (by positivity)
    have h3 : (44 / p) * (p * p * ε' / 176) = (p / 4) * ε' := by field_simp [hp0.ne']; ring
    linarith only [hstep1, hstep2, h3]
  have h2t_le_pε' : (2 * (t : ℝ)) ≤ (3 * p / 8) * ε' * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right h2t_coef hn_pos.le
    linarith only [ht_real, h1, hn_pε'16]
  have h2t_le_p4 : (2 * (t : ℝ)) ≤ (p / 4) * (n : ℝ) + (p / 10) * (n : ℝ) := by
    have hcoef : (p / 4) * ε' ≤ p / 4 := by
      have := mul_le_mul_of_nonneg_left hε'_le1 (by linarith only [hp0] : (0 : ℝ) ≤ p / 4); linarith only [this]
    have h1 := mul_le_mul_of_nonneg_right (le_trans h2t_coef hcoef) hn_pos.le
    linarith only [ht_real, h1, hn_p40]
  have hδ_lb : (p - 3 * ε - ν) * (n : ℝ) ≤ (δ : ℝ) := by
    linarith only [max_deg_lower_bound hp1 hε0 hε_le_p10 hnε hnV G hGreg (fun v => (hdeg_bounds v).2), hgap]
  have hiter : ∀ k : ℕ, k ≤ t →
      ∃ Gk : Finset (Finset V), Gk ⊆ G ∧ HasProperEdgeColoring (G \ Gk) (2 * k) ∧
        (∀ v : V, finsetDeg Gk v + 2 * k =
          finsetDeg G v + (Finset.univ.filter (fun i : Fin t => i.val < k ∧ v ∈ vertsOf (M i))).card) := by
    intro k; induction k with
    | zero =>
        intro _; refine ⟨G, Finset.Subset.refl G, by rw [Finset.sdiff_self]; exact hasProperEdgeColoring_empty 0,
          fun v => by simp⟩
    | succ k ih =>
        intro hk1
        obtain ⟨Gk, hGkG, hcolk, hdegk⟩ := ih (Nat.le_of_succ_le hk1)
        obtain ⟨hGk_reg, hGk_deg⟩ :=
          subgraph_props hp0 hε'_pos hε_le_ε' hε_le_p10 hε_le_p8 hν_le_p10 hn_pos hnV
            h2t_le_pε' h2t_le_p4 hδ_lb hGkG hGreg (fun v => (hdeg_bounds v).1)
            (fun v => by have := hdegk v; omega)
        let idx : Fin t := ⟨k, hk1⟩
        obtain ⟨F, hFGk, hFcol, hFdeg⟩ :=
          hLink_n n hn_link_le hnEven hnV Gk (fun e he => hG2 e (hGkG he)) hGk_reg hGk_deg
            (M idx) (hM2 idx) (hMmatch idx) (le_trans (by exact_mod_cast hMcard idx) hm_le_real)
        refine ⟨Gk \ F, Finset.Subset.trans Finset.sdiff_subset hGkG, ?_, ?_⟩
        · have hunion : G \ (Gk \ F) = (G \ Gk) ∪ F := by
            ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨heG, hnot⟩
              by_cases heGk : e ∈ Gk
              · right; by_contra heF; exact hnot ⟨heGk, heF⟩
              · left; exact ⟨heG, heGk⟩
            · rintro (⟨heG, heGk⟩ | heF)
              · exact ⟨heG, fun h => heGk h.1⟩
              · exact ⟨hGkG (hFGk heF), fun h => h.2 heF⟩
          rw [hunion, show 2 * (k + 1) = 2 * k + 2 by ring]
          exact hasProperEdgeColoring_union hcolk hFcol
        · intro v
          have hadd := finsetDeg_sdiff_add hFGk v
          have hFv := hFdeg v; have hprev := hdegk v
          have hfilt_eq :
              (Finset.univ.filter (fun i : Fin t => i.val < k + 1 ∧ v ∈ vertsOf (M i))).card =
                (Finset.univ.filter (fun i : Fin t => i.val < k ∧ v ∈ vertsOf (M i))).card +
                  if v ∈ vertsOf (M idx) then 1 else 0 := by
            by_cases hv : v ∈ vertsOf (M idx)
            · simp only [hv, ↓reduceIte]
              have hset : Finset.univ.filter (fun i : Fin t => i.val < k + 1 ∧ v ∈ vertsOf (M i)) =
                  insert idx (Finset.univ.filter (fun i : Fin t => i.val < k ∧ v ∈ vertsOf (M i))) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨hilt, hvi⟩; by_cases heq : i.val = k
                  · left; exact Fin.ext heq
                  · right; exact ⟨by omega, hvi⟩
                · rintro (rfl | ⟨hilt, hvi⟩)
                  · exact ⟨Nat.lt_succ_self k, hv⟩
                  · exact ⟨Nat.lt_succ_of_lt hilt, hvi⟩
              rw [hset, Finset.card_insert_of_not_mem (by simp [idx])]
            · simp only [hv, ↓reduceIte, add_zero]; congr 1; ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨hilt, hvi⟩ => ⟨by
                have hne : i.val ≠ k := fun heq => hv ((show i = idx from Fin.ext heq) ▸ hvi)
                omega, hvi⟩, fun ⟨hilt, hvi⟩ => ⟨Nat.lt_succ_of_lt hilt, hvi⟩⟩
          rw [hfilt_eq]
          by_cases hv : v ∈ vertsOf (M idx) <;> simp only [hv, ↓reduceIte] at hFv ⊢ <;> omega
  obtain ⟨Gt, hGtG, hcol_rem, hdeg_t⟩ := hiter t (le_refl t)
  obtain ⟨hGt_reg, _⟩ :=
    subgraph_props hp0 hε'_pos hε_le_ε' hε_le_p10 hε_le_p8 hν_le_p10 hn_pos hnV
      h2t_le_pε' h2t_le_p4 hδ_lb hGtG hGreg (fun v => (hdeg_bounds v).1)
      (fun v => by have := hdeg_t v; omega)
  have hsum_verts : ∀ v : V,
      (Finset.univ.filter (fun i : Fin t => i.val < t ∧ v ∈ vertsOf (M i))).card = Δ - finsetDeg G v := by
    intro v
    have h1 : (Finset.univ.filter (fun i : Fin t => i.val < t ∧ v ∈ vertsOf (M i))).card =
        ∑ i : Fin t, multiDeg (M i).val v := by
      have hfilt : Finset.univ.filter (fun i : Fin t => i.val < t ∧ v ∈ vertsOf (M i)) =
          Finset.univ.filter (fun i : Fin t => v ∈ vertsOf (M i)) := by ext i; simp [i.isLt]
      rw [hfilt]
      simp_rw [show ∀ i : Fin t, multiDeg (M i).val v = if v ∈ vertsOf (M i) then 1 else 0 from
        fun i => by rw [multiDeg_val_eq_finsetDeg, finsetDeg_matching_eq_ite (hMmatch i) v]]
      simp
    rw [h1, ← multiDeg_sum, hMsum, hAdeg v]
  have hGt_deg_add : ∀ v : V, finsetDeg Gt v + 2 * t = Δ := fun v => by
    have h1 := hdeg_t v; rw [hsum_verts v] at h1; have := (hdeg_bounds v).2; omega
  have h2t_le_Δ : 2 * t ≤ Δ := by have := hGt_deg_add vΔ; omega
  have hcol_Gt : HasProperEdgeColoring Gt (Δ - 2 * t) :=
    hReg_n n hn_reg_le hnEven hnV Gt (fun e he => hG2 e (hGtG he)) hGt_reg (Δ - 2 * t)
      (fun v => by have := hGt_deg_add v; omega)
  have hcol_sum : HasProperEdgeColoring (Gt ∪ (G \ Gt)) ((Δ - 2 * t) + 2 * t) :=
    hasProperEdgeColoring_union hcol_Gt hcol_rem
  rw [Nat.sub_add_cancel h2t_le_Δ, Finset.union_sdiff_of_subset hGtG] at hcol_sum
  exact hcol_sum

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.EvenRed.Main
