import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L33.Flow

/-!
# Gale–Ore bipartite completion for `Close/Slice`

Wraps `Orient.L33.exists_bipartite_degree_subgraph` on a pair of equal-size clusters
`A, B : Finset V` (`0 < m`) and discharges the Gale–Ore cut condition
`(∑_{u ∈ S} a u) + (∑_{w ∈ T} b w) ≤ (∑_{u ∈ A} a u) + crossCount G S T`
from minimum degree and a lower bound on cross-edges between large subsets.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice

open scoped BigOperators
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L33

section Complete

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma gale_ore_cut_ineq
    (A B : Finset V) (m : ℕ) (hA : A.card = m) (hB : B.card = m)
    (G : Finset (V × V)) (hG_sub : G ⊆ A ×ˢ B)
    (a b : V → ℕ) (ρ d : ℝ) (hρ : 0 < ρ) (hd : 0 < d) (hρd : ρ ≤ d / 8)
    (hsum : ∑ u ∈ A, a u = ∑ w ∈ B, b w)
    (ha_lo : ∀ u ∈ A, (3 / 16 : ℝ) * ρ * (m : ℝ) ≤ (a u : ℝ))
    (ha_hi : ∀ u ∈ A, (a u : ℝ) ≤ ρ * (m : ℝ))
    (hb_lo : ∀ w ∈ B, (3 / 16 : ℝ) * ρ * (m : ℝ) ≤ (b w : ℝ))
    (hb_hi : ∀ w ∈ B, (b w : ℝ) ≤ ρ * (m : ℝ))
    (hdeg_out : ∀ u ∈ A, (7 / 8 : ℝ) * d * (m : ℝ) ≤ ((G.filter (fun e => e.1 = u)).card : ℝ))
    (hdeg_in : ∀ w ∈ B, (7 / 8 : ℝ) * d * (m : ℝ) ≤ ((G.filter (fun e => e.2 = w)).card : ℝ))
    (hcross_large : ∀ S T : Finset V, S ⊆ A → T ⊆ B →
      (3 / 32 : ℝ) * d * (m : ℝ) ≤ (S.card : ℝ) →
      (3 / 32 : ℝ) * d * (m : ℝ) ≤ (T.card : ℝ) →
      (27 / 32 : ℝ) * d * (S.card : ℝ) * (T.card : ℝ) ≤
        ((G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ))
    (S T : Finset V) (hSA : S ⊆ A) (hTB : T ⊆ B) :
    (∑ u ∈ S, a u) + (∑ w ∈ T, b w) ≤ (∑ u ∈ A, a u) +
      (G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card := by
  classical
  suffices hR : (∑ u ∈ S, (a u : ℝ)) + (∑ w ∈ T, (b w : ℝ)) ≤
      (∑ u ∈ A, (a u : ℝ)) + ((G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) by
    exact_mod_cast hR
  set Sc : Finset V := A \ S
  set Tc : Finset V := B \ T
  have hS_add : (Sc.card : ℝ) + (S.card : ℝ) = (m : ℝ) := by
    have : Sc.card + S.card = m := (Finset.card_sdiff_add_card_eq_card hSA).trans hA
    exact_mod_cast this
  have hT_add : (Tc.card : ℝ) + (T.card : ℝ) = (m : ℝ) := by
    have : Tc.card + T.card = m := (Finset.card_sdiff_add_card_eq_card hTB).trans hB
    exact_mod_cast this
  have hsumA : (∑ u ∈ Sc, (a u : ℝ)) + (∑ u ∈ S, (a u : ℝ)) = ∑ u ∈ A, (a u : ℝ) :=
    Finset.sum_sdiff hSA
  have hsumB : (∑ w ∈ Tc, (b w : ℝ)) + (∑ w ∈ T, (b w : ℝ)) = ∑ w ∈ B, (b w : ℝ) :=
    Finset.sum_sdiff hTB
  have hsumAB : (∑ u ∈ A, (a u : ℝ)) = ∑ w ∈ B, (b w : ℝ) := by exact_mod_cast hsum
  have haS_le : ∑ u ∈ S, (a u : ℝ) ≤ ρ * (m : ℝ) * (S.card : ℝ) := by
    calc ∑ u ∈ S, (a u : ℝ) ≤ ∑ _u ∈ S, (ρ * (m : ℝ)) :=
          Finset.sum_le_sum fun u hu => ha_hi u (hSA hu)
      _ = ρ * (m : ℝ) * (S.card : ℝ) := by simp [mul_comm]
  have hbT_le : ∑ w ∈ T, (b w : ℝ) ≤ ρ * (m : ℝ) * (T.card : ℝ) := by
    calc ∑ w ∈ T, (b w : ℝ) ≤ ∑ _w ∈ T, (ρ * (m : ℝ)) :=
          Finset.sum_le_sum fun w hw => hb_hi w (hTB hw)
      _ = ρ * (m : ℝ) * (T.card : ℝ) := by simp [mul_comm]
  have haSc_ge : (3 / 16 : ℝ) * ρ * (m : ℝ) * (Sc.card : ℝ) ≤ ∑ u ∈ Sc, (a u : ℝ) := by
    calc (3 / 16 : ℝ) * ρ * (m : ℝ) * (Sc.card : ℝ) = ∑ _u ∈ Sc, ((3 / 16 : ℝ) * ρ * (m : ℝ)) := by
          simp [mul_comm]
      _ ≤ ∑ u ∈ Sc, (a u : ℝ) :=
          Finset.sum_le_sum fun u hu => ha_lo u (Finset.mem_sdiff.mp hu).1
  have hbTc_ge : (3 / 16 : ℝ) * ρ * (m : ℝ) * (Tc.card : ℝ) ≤ ∑ w ∈ Tc, (b w : ℝ) := by
    calc (3 / 16 : ℝ) * ρ * (m : ℝ) * (Tc.card : ℝ) = ∑ _w ∈ Tc, ((3 / 16 : ℝ) * ρ * (m : ℝ)) := by
          simp [mul_comm]
      _ ≤ ∑ w ∈ Tc, (b w : ℝ) :=
          Finset.sum_le_sum fun w hw => hb_lo w (Finset.mem_sdiff.mp hw).1
  have hcr_out : ((7 / 8 : ℝ) * d * (m : ℝ) - (Tc.card : ℝ)) * (S.card : ℝ) ≤
      ((G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by
    have hcard_eq : (G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card =
        ∑ u ∈ S, (G.filter (fun e => e.1 = u ∧ e.2 ∈ T)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hG, h1, h2⟩; exact ⟨e.1, h1, hG, rfl, h2⟩
        · rintro ⟨u, hu, hG, rfl, h2⟩; exact ⟨hG, hu, h2⟩
      · intro _ _ _ _ hne; rw [Finset.disjoint_left]; intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [hcard_eq, Nat.cast_sum]
    calc ((7 / 8 : ℝ) * d * (m : ℝ) - (Tc.card : ℝ)) * (S.card : ℝ)
        = ∑ _u ∈ S, ((7 / 8 : ℝ) * d * (m : ℝ) - (Tc.card : ℝ)) := by simp; ring
      _ ≤ ∑ u ∈ S, ((G.filter (fun e => e.1 = u ∧ e.2 ∈ T)).card : ℝ) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hpart : (G.filter (fun e => e.1 = u)).card =
              (G.filter (fun e => e.1 = u ∧ e.2 ∈ T)).card +
              (G.filter (fun e => e.1 = u ∧ e.2 ∈ Tc)).card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨hG, rfl⟩
                by_cases h : e.2 ∈ T
                · exact Or.inl ⟨hG, rfl, h⟩
                · exact Or.inr ⟨hG, rfl, Finset.mem_sdiff.mpr ⟨(Finset.mem_product.mp (hG_sub hG)).2, h⟩⟩
              · rintro (⟨hG, h1, _⟩ | ⟨hG, h1, _⟩) <;> exact ⟨hG, h1⟩
            · rw [Finset.disjoint_left]; intro e h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2.2).2 (Finset.mem_filter.mp h1).2.2
          have hleTc : (G.filter (fun e => e.1 = u ∧ e.2 ∈ Tc)).card ≤ Tc.card :=
            Finset.card_le_card_of_injOn Prod.snd (fun _ h => (Finset.mem_filter.mp h).2.2)
              (fun _ h1 _ h2 hsnd => Prod.ext ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm) hsnd)
          have hpartR : ((G.filter (fun e => e.1 = u)).card : ℝ) =
              ((G.filter (fun e => e.1 = u ∧ e.2 ∈ T)).card : ℝ) +
              ((G.filter (fun e => e.1 = u ∧ e.2 ∈ Tc)).card : ℝ) := by exact_mod_cast hpart
          have hleTcR : ((G.filter (fun e => e.1 = u ∧ e.2 ∈ Tc)).card : ℝ) ≤ (Tc.card : ℝ) := by
            exact_mod_cast hleTc
          linarith [hdeg_out u (hSA hu)]
  have hcr_in : ((7 / 8 : ℝ) * d * (m : ℝ) - (Sc.card : ℝ)) * (T.card : ℝ) ≤
      ((G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by
    have hcard_eq : (G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card =
        ∑ w ∈ T, (G.filter (fun e => e.2 = w ∧ e.1 ∈ S)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hG, h1, h2⟩; exact ⟨e.2, h2, hG, rfl, h1⟩
        · rintro ⟨w, hw, hG, rfl, h1⟩; exact ⟨hG, h1, hw⟩
      · intro _ _ _ _ hne; rw [Finset.disjoint_left]; intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [hcard_eq, Nat.cast_sum]
    calc ((7 / 8 : ℝ) * d * (m : ℝ) - (Sc.card : ℝ)) * (T.card : ℝ)
        = ∑ _w ∈ T, ((7 / 8 : ℝ) * d * (m : ℝ) - (Sc.card : ℝ)) := by simp; ring
      _ ≤ ∑ w ∈ T, ((G.filter (fun e => e.2 = w ∧ e.1 ∈ S)).card : ℝ) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hpart : (G.filter (fun e => e.2 = w)).card =
              (G.filter (fun e => e.2 = w ∧ e.1 ∈ S)).card +
              (G.filter (fun e => e.2 = w ∧ e.1 ∈ Sc)).card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨hG, rfl⟩
                by_cases h : e.1 ∈ S
                · exact Or.inl ⟨hG, rfl, h⟩
                · exact Or.inr ⟨hG, rfl, Finset.mem_sdiff.mpr ⟨(Finset.mem_product.mp (hG_sub hG)).1, h⟩⟩
              · rintro (⟨hG, h1, _⟩ | ⟨hG, h1, _⟩) <;> exact ⟨hG, h1⟩
            · rw [Finset.disjoint_left]; intro e h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2.2).2 (Finset.mem_filter.mp h1).2.2
          have hleSc : (G.filter (fun e => e.2 = w ∧ e.1 ∈ Sc)).card ≤ Sc.card :=
            Finset.card_le_card_of_injOn Prod.fst (fun _ h => (Finset.mem_filter.mp h).2.2)
              (fun _ h1 _ h2 hfst => Prod.ext hfst ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm))
          have hpartR : ((G.filter (fun e => e.2 = w)).card : ℝ) =
              ((G.filter (fun e => e.2 = w ∧ e.1 ∈ S)).card : ℝ) +
              ((G.filter (fun e => e.2 = w ∧ e.1 ∈ Sc)).card : ℝ) := by exact_mod_cast hpart
          have hleScR : ((G.filter (fun e => e.2 = w ∧ e.1 ∈ Sc)).card : ℝ) ≤ (Sc.card : ℝ) := by
            exact_mod_cast hleSc
          linarith [hdeg_in w (hTB hw)]
  have hs0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hcr0 : (0 : ℝ) ≤ (G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card := Nat.cast_nonneg _
  have hρm0 : 0 ≤ ρ * (m : ℝ) := mul_nonneg hρ.le hm0
  -- Case 1: |Tc| ≤ (1/2) * d * m  ==>  ∑_S a ≤ cr
  by_cases h1 : (Tc.card : ℝ) ≤ (1 / 2 : ℝ) * d * (m : ℝ)
  · have hcr_ge : ρ * (m : ℝ) * (S.card : ℝ) ≤
        ((G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by
      have : ρ * (m : ℝ) ≤ (7 / 8 : ℝ) * d * (m : ℝ) - (Tc.card : ℝ) := by linarith [mul_le_mul_of_nonneg_right hρd hm0]
      exact (mul_le_mul_of_nonneg_right this hs0).trans hcr_out
    have htc_nn : 0 ≤ (3 / 16 : ℝ) * ρ * (m : ℝ) * (Tc.card : ℝ) := by positivity
    linarith
  -- Case 2: |Sc| ≤ (1/2) * d * m  ==>  ∑_T b ≤ cr
  by_cases h2 : (Sc.card : ℝ) ≤ (1 / 2 : ℝ) * d * (m : ℝ)
  · have hcr_ge : ρ * (m : ℝ) * (T.card : ℝ) ≤
        ((G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by
      have : ρ * (m : ℝ) ≤ (7 / 8 : ℝ) * d * (m : ℝ) - (Sc.card : ℝ) := by linarith [mul_le_mul_of_nonneg_right hρd hm0]
      exact (mul_le_mul_of_nonneg_right this ht0).trans hcr_in
    have hsc_nn : 0 ≤ (3 / 16 : ℝ) * ρ * (m : ℝ) * (Sc.card : ℝ) := by positivity
    linarith
  -- Case 3: |S| ≤ (3/16) * |Tc|  ==>  ∑_S a ≤ ∑_{Tc} b
  by_cases h3 : (S.card : ℝ) ≤ (3 / 16 : ℝ) * (Tc.card : ℝ)
  · have hle : ρ * (m : ℝ) * (S.card : ℝ) ≤ (3 / 16 : ℝ) * ρ * (m : ℝ) * (Tc.card : ℝ) :=
      (mul_le_mul_of_nonneg_left h3 hρm0).trans_eq (by ring)
    linarith
  -- Case 4: |T| ≤ (3/16) * |Sc|  ==>  ∑_T b ≤ ∑_{Sc} a
  by_cases h4 : (T.card : ℝ) ≤ (3 / 16 : ℝ) * (Sc.card : ℝ)
  · have hle : ρ * (m : ℝ) * (T.card : ℝ) ≤ (3 / 16 : ℝ) * ρ * (m : ℝ) * (Sc.card : ℝ) :=
      (mul_le_mul_of_nonneg_left h4 hρm0).trans_eq (by ring)
    linarith
  -- Case 5: large S and large T, with max |S| |T| ≥ (5/32) * m
  push_neg at h1 h2 h3 h4
  have hs_ge : (3 / 32 : ℝ) * d * (m : ℝ) ≤ (S.card : ℝ) := by linarith
  have ht_ge : (3 / 32 : ℝ) * d * (m : ℝ) ≤ (T.card : ℝ) := by linarith
  have hlarge := hcross_large S T hSA hTB hs_ge ht_ge
  have hmax : (5 / 32 : ℝ) * (m : ℝ) ≤ (S.card : ℝ) ∨ (5 / 32 : ℝ) * (m : ℝ) ≤ (T.card : ℝ) := by
    by_cases htm : (T.card : ℝ) ≤ (1 / 6 : ℝ) * (m : ℝ)
    · left; linarith
    · right; linarith
  rcases hmax with hsm | htm
  · have hcoeff : ρ * (m : ℝ) ≤ (27 / 32 : ℝ) * d * (S.card : ℝ) := by
      have h1' : ρ * (m : ℝ) ≤ (1 / 8 : ℝ) * d * (m : ℝ) := by
        have := mul_le_mul_of_nonneg_right hρd hm0
        linarith only [this]
      have h2' : (1 / 8 : ℝ) * d * (m : ℝ) ≤ (27 / 32 : ℝ) * d * ((5 / 32 : ℝ) * (m : ℝ)) := by
        have := mul_nonneg hd.le hm0
        linarith only [this]
      have h3' : (27 / 32 : ℝ) * d * ((5 / 32 : ℝ) * (m : ℝ)) ≤ (27 / 32 : ℝ) * d * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsm (mul_nonneg (by norm_num) hd.le)
      exact (h1'.trans h2').trans h3'
    have hcr_ge : ρ * (m : ℝ) * (T.card : ℝ) ≤
        ((G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) :=
      (mul_le_mul_of_nonneg_right hcoeff ht0).trans (by
        calc (27 / 32 : ℝ) * d * (S.card : ℝ) * (T.card : ℝ)
            = (27 / 32 : ℝ) * d * (S.card : ℝ) * (T.card : ℝ) := rfl
          _ ≤ _ := hlarge)
    have hsc_nn : 0 ≤ (3 / 16 : ℝ) * ρ * (m : ℝ) * (Sc.card : ℝ) := by positivity
    linarith only [haS_le, hbT_le, hsumA, hsumB, hsumAB, haSc_ge, hcr_ge, hsc_nn]
  · have hcoeff : ρ * (m : ℝ) ≤ (27 / 32 : ℝ) * d * (T.card : ℝ) := by
      have h1' : ρ * (m : ℝ) ≤ (1 / 8 : ℝ) * d * (m : ℝ) := by
        have := mul_le_mul_of_nonneg_right hρd hm0
        linarith only [this]
      have h2' : (1 / 8 : ℝ) * d * (m : ℝ) ≤ (27 / 32 : ℝ) * d * ((5 / 32 : ℝ) * (m : ℝ)) := by
        have := mul_nonneg hd.le hm0
        linarith only [this]
      have h3' : (27 / 32 : ℝ) * d * ((5 / 32 : ℝ) * (m : ℝ)) ≤ (27 / 32 : ℝ) * d * (T.card : ℝ) :=
        mul_le_mul_of_nonneg_left htm (mul_nonneg (by norm_num) hd.le)
      exact (h1'.trans h2').trans h3'
    have hcr_ge : ρ * (m : ℝ) * (S.card : ℝ) ≤
        ((G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) :=
      (mul_le_mul_of_nonneg_right hcoeff hs0).trans (by
        calc (27 / 32 : ℝ) * d * (T.card : ℝ) * (S.card : ℝ)
            = (27 / 32 : ℝ) * d * (S.card : ℝ) * (T.card : ℝ) := by ring
          _ ≤ _ := hlarge)
    have htc_nn : 0 ≤ (3 / 16 : ℝ) * ρ * (m : ℝ) * (Tc.card : ℝ) := by positivity
    linarith only [haS_le, hbT_le, hsumA, hsumB, hsumAB, hbTc_ge, hcr_ge, htc_nn]

/-- Gale–Ore bipartite completion inside a residual arc set `G ⊆ A ×ˢ B`. -/
lemma exists_bipartite_completion
    (A B : Finset V) (m : ℕ) (hm : 0 < m) (hA : A.card = m) (hB : B.card = m)
    (G : Finset (V × V)) (hG_sub : G ⊆ A ×ˢ B)
    (a b : V → ℕ) (ρ d : ℝ) (hρ : 0 < ρ) (hd : 0 < d) (hρd : ρ ≤ d / 8)
    (hsum : ∑ u ∈ A, a u = ∑ w ∈ B, b w)
    (ha_lo : ∀ u ∈ A, (3 / 16 : ℝ) * ρ * (m : ℝ) ≤ (a u : ℝ))
    (ha_hi : ∀ u ∈ A, (a u : ℝ) ≤ ρ * (m : ℝ))
    (hb_lo : ∀ w ∈ B, (3 / 16 : ℝ) * ρ * (m : ℝ) ≤ (b w : ℝ))
    (hb_hi : ∀ w ∈ B, (b w : ℝ) ≤ ρ * (m : ℝ))
    (hdeg_out : ∀ u ∈ A, (7 / 8 : ℝ) * d * (m : ℝ) ≤ ((G.filter (fun e => e.1 = u)).card : ℝ))
    (hdeg_in : ∀ w ∈ B, (7 / 8 : ℝ) * d * (m : ℝ) ≤ ((G.filter (fun e => e.2 = w)).card : ℝ))
    (hcross_large : ∀ S T : Finset V, S ⊆ A → T ⊆ B →
      (3 / 32 : ℝ) * d * (m : ℝ) ≤ (S.card : ℝ) →
      (3 / 32 : ℝ) * d * (m : ℝ) ≤ (T.card : ℝ) →
      (27 / 32 : ℝ) * d * (S.card : ℝ) * (T.card : ℝ) ≤
        ((G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ)) :
    ∃ F : Finset (V × V), F ⊆ G ∧
      (∀ u ∈ A, (F.filter (fun e => e.1 = u)).card = a u) ∧
      (∀ w ∈ B, (F.filter (fun e => e.2 = w)).card = b w) := by
  classical
  haveI : Nonempty A := (Finset.card_pos.mp (hA ▸ hm)).to_subtype
  haveI : Nonempty B := (Finset.card_pos.mp (hB ▸ hm)).to_subtype
  let E' : Finset (A × B) :=
    Finset.univ.filter (fun p : A × B => (p.1.1, p.2.1) ∈ G)
  let a' : A → ℕ := fun x => a x.1
  let b' : B → ℕ := fun y => b y.1
  have hsum' : ∑ x : A, a' x = ∑ y : B, b' y := by
    change ∑ x : A, a x.1 = ∑ y : B, b y.1
    rw [Finset.sum_coe_sort A a, Finset.sum_coe_sort B b]
    exact hsum
  have hcut : ∀ S' : Finset A, ∀ T' : Finset B,
      (∑ x ∈ S', a' x) + (∑ y ∈ T', b' y) ≤ (∑ x : A, a' x) + crossCount E' S' T' := by
    intro S' T'
    let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    let T : Finset V := T'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSA : S ⊆ A := fun v hv => by rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact x.2
    have hTB : T ⊆ B := fun v hv => by rcases Finset.mem_map.mp hv with ⟨y, _, rfl⟩; exact y.2
    have hcross_eq : crossCount E' S' T' =
        (G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card := by
      unfold crossCount
      refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpE, hpS, hpT⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpE).2,
          Finset.mem_map.mpr ⟨p.1, hpS, rfl⟩,
          Finset.mem_map.mpr ⟨p.2, hpT, rfl⟩⟩
      · intro _ _ _ _ heq
        exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heG, heS, heT⟩
        rcases Finset.mem_map.mp heS with ⟨x, hxS, hxeq⟩
        rcases Finset.mem_map.mp heT with ⟨y, hyT, hyeq⟩
        refine ⟨(x, y), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change x.1 = e.1 at hxeq; change y.1 = e.2 at hyeq
            change (x.1, y.1) ∈ G; rw [hxeq, hyeq]; exact heG⟩, hxS, hyT⟩,
          Prod.ext hxeq hyeq⟩
    have hS_eq : ∑ x ∈ S', a' x = ∑ u ∈ S, a u := by
      change ∑ x ∈ S', a x.1 = ∑ u ∈ S, a u; simp [S, Finset.sum_map]
    have hT_eq : ∑ y ∈ T', b' y = ∑ w ∈ T, b w := by
      change ∑ y ∈ T', b y.1 = ∑ w ∈ T, b w; simp [T, Finset.sum_map]
    have hA_eq : ∑ x : A, a' x = ∑ u ∈ A, a u := by
      change ∑ x : A, a x.1 = ∑ u ∈ A, a u; exact Finset.sum_coe_sort A a
    rw [hcross_eq, hS_eq, hT_eq, hA_eq]
    exact gale_ore_cut_ineq A B m hA hB G hG_sub a b ρ d hρ hd hρd hsum
      ha_lo ha_hi hb_lo hb_hi hdeg_out hdeg_in hcross_large S T hSA hTB
  obtain ⟨F', hF'_sub, hF'L, hF'R⟩ := exists_bipartite_degree_subgraph E' a' b' hsum' hcut
  let F : Finset (V × V) := F'.map ⟨fun p => (p.1.1, p.2.1), fun _ _ h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro e he; rcases Finset.mem_map.mp he with ⟨p, hp, rfl⟩; exact (Finset.mem_filter.mp (hF'_sub hp)).2
  · intro u hu
    have heq : (F.filter (fun e => e.1 = u)).card = bdegL F' ⟨u, hu⟩ := by
      unfold bdegL
      refine Finset.card_bij (fun e he => (⟨u, hu⟩, ⟨e.2, by
        rcases Finset.mem_map.mp (Finset.mem_filter.mp he).1 with ⟨p, _, hp⟩
        simp [← hp]⟩)) ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heF, h1⟩
        rcases Finset.mem_map.mp heF with ⟨p, hpF', rfl⟩
        exact Finset.mem_filter.mpr ⟨by convert hpF' using 1; exact Prod.ext (Subtype.ext h1).symm rfl, rfl⟩
      · intro _ h1 _ h2 heq
        exact Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
          (congrArg (fun p => p.2.1) heq)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpF', h1⟩
        exact ⟨(p.1.1, p.2.1), Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨p, hpF', rfl⟩,
          congrArg Subtype.val h1⟩, Prod.ext h1.symm rfl⟩
    rw [heq, hF'L ⟨u, hu⟩]
  · intro w hw
    have heq : (F.filter (fun e => e.2 = w)).card = bdegR F' ⟨w, hw⟩ := by
      unfold bdegR
      refine Finset.card_bij (fun e he => (⟨e.1, by
        rcases Finset.mem_map.mp (Finset.mem_filter.mp he).1 with ⟨p, _, hp⟩
        simp [← hp]⟩, ⟨w, hw⟩)) ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heF, h2⟩
        rcases Finset.mem_map.mp heF with ⟨p, hpF', rfl⟩
        exact Finset.mem_filter.mpr ⟨by convert hpF' using 1; exact Prod.ext rfl (Subtype.ext h2).symm, rfl⟩
      · intro _ h1 _ h2 heq
        exact Prod.ext (congrArg (fun p => p.1.1) heq)
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpF', h2⟩
        exact ⟨(p.1.1, p.2.1), Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨p, hpF', rfl⟩,
          congrArg Subtype.val h2⟩, Prod.ext rfl h2.symm⟩
    rw [heq, hF'R ⟨w, hw⟩]

end Complete

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice
