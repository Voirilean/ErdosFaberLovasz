import Mathlib
import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Thm61Tools
import ErdosFaberLovasz.Specs.Thm61Fixed
import ErdosFaberLovasz.Impl.Thm61.Asm61

/-!
# Assembly of Theorem 6.1 (Corrected Hypotheses)

This module proves `ErdosFaberLovasz.Specs.Thm61Fixed.Asm61Fixed`, assembling Theorem 6.1
(`Chain P61`) from the corrected Lemma 5.1 (`Lemma51Fixed`), the Reordering Lemma 6.2,
Corollary 6.5, and Propositions 6.8 (`Prop68Fixed`), 6.9, and 6.10, following Section 6.3
(pp. 18--21) of Kang--Kelly--Kühn--Methuku--Osthus.

All helper sections (`BasicRealHelpers`, `VolumeHelpers`, `ColouringHelpers`, `Cor65Grid`,
`case1_typeA`, `case22_typeB`) are reused from `ErdosFaberLovasz.Impl.Thm61.Asm61`.
Only `case21_typeA` (supplying `0 < Fintype.card V` to `Prop68Fixed`) and the main assembly
theorem `asm61` (capping `δ0` by the threshold `δ_star` from `Lemma51Fixed`) are adapted.
-/

namespace ErdosFaberLovasz.Impl.Thm61Fixed.Asm61

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Thm61Fixed
open ErdosFaberLovasz.Impl.Thm61.Asm61 hiding asm61 case21_typeA
open scoped BigOperators

section Case21Fixed

open Classical

set_option maxHeartbeats 1200000 in
/-- Case 2.1: `r3 < (1 - δ) √n`, constructing a Type A colouring of `H` using `Prop68Fixed`. -/
lemma case21_typeA {V : Type} [Fintype V] [DecidableEq V]
    {p : EFLParams} {n r3 : ℕ} (hnV : Fintype.card V = n) (hn2 : 2 ≤ n)
    {H W2 H3 Hgood2 Hgood1 : Finset (Finset V)} (hH : IsLinearHypergraph H)
    (hσ0 : 0 < p.σ) (hσ4 : p.σ ≤ 1 / 4)
    (hδ0 : 0 < p.δ) (hδ_small : p.δ ≤ 1 / 10000000) (hσ_δ : 2 * p.σ ≤ p.δ / 2000)
    (hγ1_0 : 0 < p.γ1) (hγ1_σ : p.γ1 ≤ p.σ / 4)
    (hβ0 : 0 < p.β)
    (hr0_n : (p.r0 : ℝ) ≤ p.γ1 * (n : ℝ))
    (hr0_huge : (p.r0 : ℝ) < p.β * (n : ℝ) / 4)
    (hr0_prop68 : 2 / ((p.β / 5) ^ 2 * (p.r0 : ℝ)) ≤ p.δ / 2000)
    (hr0_ge1 : 1 ≤ p.r0)
    (hn_margin : 42000 ≤ p.σ * (n : ℝ))
    (hHhuge_card : ((H.filter (fun e => IsHuge p n e)).card : ℝ) ≤ p.σ * (n : ℝ) / 8)
    (hHhuge_sub_H3 : H.filter (fun e => IsHuge p n e) ⊆ H3)
    (hW2_sub : W2 ⊆ H) (hH3_sub : H3 ⊆ H) (hHg2_sub : Hgood2 ⊆ H) (hHg1_sub : Hgood1 ⊆ H)
    (hdisj_W2_H3 : Disjoint W2 H3)
    (hdisj_L2_G : Disjoint (W2 ∪ H3) (Hgood2 ∪ Hgood1))
    (hdisj_G2_G1 : Disjoint Hgood2 Hgood1)
    (hpart_all : H = (W2 ∪ H3) ∪ (Hgood2 ∪ Hgood1))
    (hvol_W2 : 1 - p.δ ^ 3 ≤ volume n W2)
    (hr3_ge2 : 2 ≤ r3) (hr3_lt : (r3 : ℝ) < (1 - p.δ) * Real.sqrt (n : ℝ))
    (hW2_min : ∀ e ∈ W2, r3 ≤ e.card)
    (hH3_min : ∀ e ∈ H3, r3 ≤ e.card)
    (hW2_col : ColourIndexAtMost (W2.filter (fun e => p.r0 < e.card))
      ((1 - 3 * (1 - (r3 : ℝ) / Real.sqrt (n : ℝ)) / 2000) * (n : ℝ)))
    (h68 : Prop68Fixed)
    (r3ord : Finset V → Finset V → Prop) (hr3ord : IsLinearOrderOn H3 r3ord)
    (hdpre_H3 : ∀ e ∈ H3, (dPre H3 r3ord e : ℝ) ≤ (n : ℝ) / 2000)
    (rG : Finset V → Finset V → Prop) (hrG : IsLinearOrderOn (Hgood2 ∪ Hgood1) rG)
    (hdpre_G : ∀ e ∈ Hgood2 ∪ Hgood1,
      ((edgeNB (W2 ∪ H3) e).card : ℝ) + (dPre (Hgood2 ∪ Hgood1) rG e : ℝ) ≤
        (1 - 2 * p.σ) * (n : ℝ))
    {mmed : ℕ} (hmmed : (mmed : ℝ) ≤ p.γ1 * (n : ℝ))
    {φmed : {e // e ∈ H.filter (fun e => e.card ≤ p.r0)} → Fin mmed}
    (hφmed_prop : IsProperColouring (H.filter (fun e => e.card ≤ p.r0)) φmed)
    (hφmed_ab : IsAlphaBounded p.γ1 n (H.filter (fun e => e.card ≤ p.r0)) φmed)
    (h69_c2 : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
      (∀ e ∈ S, p.r0 ≤ e.card) →
      ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn S rho →
      ∀ lists : {e // e ∈ S} → Finset ℕ,
        (∀ e : {e // e ∈ S}, (dPre S rho e.1 : ℝ) + (1 / 7000 : ℝ) * (n : ℝ) ≤ ((lists e).card : ℝ)) →
        ∃ φ : {e // e ∈ S} → ℕ,
          IsProperColouringGen S φ ∧ IsAlphaBoundedGen (p.β / 5) n S φ ∧
          ∀ e : {e // e ∈ S}, φ e ∈ lists e)
    (h69_c3 : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
      (∀ e ∈ S, p.r0 ≤ e.card) →
      ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn S rho →
      ∀ lists : {e // e ∈ S} → Finset ℕ,
        (∀ e : {e // e ∈ S}, (dPre S rho e.1 : ℝ) + (p.σ / 4) * (n : ℝ) ≤ ((lists e).card : ℝ)) →
        ∃ φ : {e // e ∈ S} → ℕ,
          IsProperColouringGen S φ ∧ IsAlphaBoundedGen (p.β / 5) n S φ ∧
          ∀ e : {e // e ∈ S}, φ e ∈ lists e) :
    ∃ φ : {e // e ∈ H} → Fin n, TypeA p n H φ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn2
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  obtain ⟨ζ, hζ_def⟩ : ∃ ζ : ℝ, ζ = 1 - (r3 : ℝ) / Real.sqrt (n : ℝ) := ⟨_, rfl⟩
  rw [← hζ_def] at hW2_col
  have hζ_gt : p.δ < ζ := by
    have hdiv : (r3 : ℝ) / Real.sqrt (n : ℝ) < 1 - p.δ := (div_lt_iff₀ hsq_pos).mpr hr3_lt
    linarith
  let Hmed := H.filter (fun e => e.card ≤ p.r0)
  let Hlarge := H.filter (fun e => p.r0 < e.card)
  let W2L := W2.filter (fun e => p.r0 < e.card)
  let H3L := H3.filter (fun e => p.r0 < e.card)
  let HGL := (Hgood2 ∪ Hgood1).filter (fun e => p.r0 < e.card)
  have hW2L_sub_H : W2L ⊆ H := Finset.Subset.trans (Finset.filter_subset _ _) hW2_sub
  have hH3L_sub_H : H3L ⊆ H := Finset.Subset.trans (Finset.filter_subset _ _) hH3_sub
  have hHGL_sub_H : HGL ⊆ H := Finset.Subset.trans (Finset.filter_subset _ _)
    (Finset.union_subset hHg2_sub hHg1_sub)
  have hdisj_W2L_H3L : Disjoint W2L H3L := Finset.disjoint_filter_filter hdisj_W2_H3
  have hdisj_L2L_GL : Disjoint (W2L ∪ H3L) HGL := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 : e ∈ W2 ∪ H3 := by
      rcases Finset.mem_union.mp he1 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mp h).1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mp h).1
    exact Finset.disjoint_left.mp hdisj_L2_G h1 (Finset.mem_filter.mp he2).1
  have hHlarge_eq : Hlarge = (W2L ∪ H3L) ∪ HGL := by
    ext e
    constructor
    · intro he
      rcases Finset.mem_filter.mp he with ⟨heH, hgt⟩
      rw [hpart_all] at heH
      rcases Finset.mem_union.mp heH with hL | hG
      · rcases Finset.mem_union.mp hL with hW | h3
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hW, hgt⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h3, hgt⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG, hgt⟩)
    · intro he
      rcases Finset.mem_union.mp he with hL | hG
      · rcases Finset.mem_union.mp hL with hW | h3
        · rcases Finset.mem_filter.mp hW with ⟨hW1, hgt⟩
          exact Finset.mem_filter.mpr ⟨hW2_sub hW1, hgt⟩
        · rcases Finset.mem_filter.mp h3 with ⟨h31, hgt⟩
          exact Finset.mem_filter.mpr ⟨hH3_sub h31, hgt⟩
      · rcases Finset.mem_filter.mp hG with ⟨hG1, hgt⟩
        exact Finset.mem_filter.mpr ⟨(Finset.union_subset hHg2_sub hHg1_sub) hG1, hgt⟩
  have hpart_H : H = Hmed ∪ ((W2L ∪ H3L) ∪ HGL) := by
    rw [← hHlarge_eq]
    ext e
    simp only [Hmed, Hlarge, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      by_cases hle : e.card ≤ p.r0
      · exact Or.inl ⟨he, hle⟩
      · exact Or.inr ⟨he, by omega⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hdisj_M_L : Disjoint Hmed ((W2L ∪ H3L) ∪ HGL) := by
    rw [← hHlarge_eq, Finset.disjoint_left]
    intro e h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  -- Claim 1: Colour W2L with m1' ≤ (1 - ζ/1000) n colours, (β/5)-bounded
  have hW2L_lin : IsLinearHypergraph W2L := isLinearHypergraph_subset hH hW2L_sub_H
  have hW2L_r0 : ∀ e ∈ W2L, p.r0 + 1 ≤ e.card := fun e he => (Finset.mem_filter.mp he).2
  rcases (h68 (p.β / 5) (by positivity) (by omega) W2L hW2L_lin p.r0 hr0_ge1 hW2L_r0).2 with
    ⟨m1', hm1'_le, φ1', hφ1'_prop, hφ1'_ab⟩
  rw [hnV] at hm1'_le hφ1'_ab
  have hχ_W2L : (chromaticIndex W2L : ℝ) ≤ (1 - 3 * ζ / 2000) * (n : ℝ) :=
    chromaticIndex_le_of_colourIndexAtMost hW2_col
  have hm1'_bound : (m1' : ℝ) ≤ (1 - ζ / 1000) * (n : ℝ) := by
    have hterm : 2 * (n : ℝ) / ((p.β / 5) ^ 2 * (p.r0 : ℝ)) ≤ (p.δ / 2000) * (n : ℝ) := by
      have : 2 * (n : ℝ) / ((p.β / 5) ^ 2 * (p.r0 : ℝ)) =
          (2 / ((p.β / 5) ^ 2 * (p.r0 : ℝ))) * (n : ℝ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hr0_prop68 hn_pos.le
    nlinarith
  -- Claim 2: Colour H3L with m2' ≤ (ζ/1000 - 2σ) n colours, (β/5)-bounded
  have hclaim2 : ∃ m2' : ℕ, (m2' : ℝ) ≤ (ζ / 1000 - 2 * p.σ) * (n : ℝ) ∧
      ∃ φ2' : {e // e ∈ H3L} → Fin m2', IsProperColouring H3L φ2' ∧
        IsAlphaBounded (p.β / 5) n H3L φ2' := by
    by_cases hk : (H3L.card : ℝ) ≤ (ζ / 1000 - 2 * p.σ) * (n : ℝ)
    · refine ⟨H3L.card, hk, H3L.equivFin, ?_, ?_⟩
      · intro e f hne _ hEq
        exact hne (H3L.equivFin.injective hEq)
      · intro c
        left
        unfold classCard
        have hsub : Finset.univ.filter (fun e : {e // e ∈ H3L} => H3L.equivFin e = c) ⊆
            {H3L.equivFin.symm c} := by
          intro e he
          rw [Finset.mem_singleton]
          have h1 : H3L.equivFin e = c := (Finset.mem_filter.mp he).2
          have := congrArg H3L.equivFin.symm h1
          simpa using this
        exact le_trans (Finset.card_le_card hsub) (by simp)
    · push_neg at hk
      have hvol_H3 : volume n H3 ≤ p.δ ^ 3 := by
        have hsum := volume_add_le_one_of_disjoint hnV hn2 hH hW2_sub hH3_sub hdisj_W2_H3
        linarith
      have hvol_H3L : volume n H3L ≤ p.δ ^ 3 :=
        le_trans (volume_mono n (Finset.filter_subset _ _)) hvol_H3
      have hH3L_min : ∀ e ∈ H3L, r3 ≤ e.card := fun e he => hH3_min e (Finset.mem_filter.mp he).1
      have hvol_ge := volume_ge_of_min_size (n := n) hH3L_min
      have hch_n_pos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos hn2
      have hprod_le : (H3L.card : ℝ) * ((r3.choose 2 : ℕ) : ℝ) ≤
          p.δ ^ 3 * ((n.choose 2 : ℕ) : ℝ) :=
        (div_le_iff₀ hch_n_pos).mp (le_trans hvol_ge hvol_H3L)
      have hr3_1 : 1 ≤ r3 := le_trans (by norm_num) hr3_ge2
      have hn_1 : 1 ≤ n := le_trans (by norm_num) hn2
      have h2prod : (H3L.card : ℝ) * ((r3 : ℝ) * ((r3 : ℝ) - 1)) ≤
          p.δ ^ 3 * ((n : ℝ) * ((n : ℝ) - 1)) := by
        have h1 : 2 * ((H3L.card : ℝ) * ((r3.choose 2 : ℕ) : ℝ)) ≤
            2 * (p.δ ^ 3 * ((n.choose 2 : ℕ) : ℝ)) := by linarith only [hprod_le]
        calc
          (H3L.card : ℝ) * ((r3 : ℝ) * ((r3 : ℝ) - 1))
            = (H3L.card : ℝ) * (2 * ((r3.choose 2 : ℕ) : ℝ)) := by rw [two_mul_choose_two_real hr3_1]
          _ = 2 * ((H3L.card : ℝ) * ((r3.choose 2 : ℕ) : ℝ)) := by ring
          _ ≤ 2 * (p.δ ^ 3 * ((n.choose 2 : ℕ) : ℝ)) := h1
          _ = p.δ ^ 3 * (2 * ((n.choose 2 : ℕ) : ℝ)) := by ring
          _ = p.δ ^ 3 * ((n : ℝ) * ((n : ℝ) - 1)) := by rw [two_mul_choose_two_real hn_1]
      have hr3_half : (r3 : ℝ) / 2 ≤ (r3 : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (r3 : ℝ) := by exact_mod_cast hr3_ge2
        linarith
      have hk_gt : 2 * p.δ ^ 2 * (n : ℝ) < (H3L.card : ℝ) := by
        have h1 : p.δ / 2000 < ζ / 1000 - 2 * p.σ := by linarith only [hζ_gt, hσ_δ]
        have h2 : 2 * p.δ ^ 2 ≤ p.δ / 2000 := by nlinarith only [hδ0, hδ_small]
        nlinarith only [hk, h1, h2, hn_pos]
      have hr3_sq : (r3 : ℝ) ^ 2 ≤ p.δ * (n : ℝ) := by
        have h1 : (2 * p.δ ^ 2 * (n : ℝ)) * ((r3 : ℝ) * ((r3 : ℝ) / 2)) ≤
            (H3L.card : ℝ) * ((r3 : ℝ) * ((r3 : ℝ) - 1)) := by
          have hr3_nn : (0 : ℝ) ≤ (r3 : ℝ) := Nat.cast_nonneg r3
          have hsub_le : (r3 : ℝ) * ((r3 : ℝ) / 2) ≤ (r3 : ℝ) * ((r3 : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hr3_half hr3_nn
          have hmul1 : (2 * p.δ ^ 2 * (n : ℝ)) * ((r3 : ℝ) * ((r3 : ℝ) / 2)) ≤
              (H3L.card : ℝ) * ((r3 : ℝ) * ((r3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hk_gt.le (by positivity)
          have hmul2 : (H3L.card : ℝ) * ((r3 : ℝ) * ((r3 : ℝ) / 2)) ≤
              (H3L.card : ℝ) * ((r3 : ℝ) * ((r3 : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg _)
          exact le_trans hmul1 hmul2
        have h2 : p.δ ^ 3 * ((n : ℝ) * ((n : ℝ) - 1)) ≤ p.δ ^ 3 * (n : ℝ) ^ 2 := by
          have hδ3_nn : 0 ≤ p.δ ^ 3 := pow_nonneg hδ0.le 3
          nlinarith only [hδ3_nn, hn_pos]
        have h3 : p.δ ^ 2 * (n : ℝ) * (r3 : ℝ) ^ 2 ≤ p.δ ^ 3 * (n : ℝ) ^ 2 := by
          linarith only [h1, h2prod, h2]
        have hpos : 0 < p.δ ^ 2 * (n : ℝ) := mul_pos (sq_pos_of_pos hδ0) hn_pos
        nlinarith only [h3, hpos]
      have hsq_δ : Real.sqrt p.δ ≤ 1 / 3000 := by
        rw [Real.sqrt_le_iff]
        constructor
        · norm_num
        · linarith
      have hr3_le_sq : (r3 : ℝ) ≤ Real.sqrt p.δ * Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_mul hδ0.le]
        have := Real.sqrt_le_sqrt hr3_sq
        rwa [Real.sqrt_sq (Nat.cast_nonneg r3)] at this
      have hζ_large : 1000 / 1001 < ζ := by
        have hdiv : (r3 : ℝ) / Real.sqrt (n : ℝ) ≤ Real.sqrt p.δ :=
          (div_le_iff₀ hsq_pos).mpr hr3_le_sq
        linarith [hζ_def]
      let m2' : ℕ := Nat.floor ((n : ℝ) / 1500)
      have hm2'_le : (m2' : ℝ) ≤ (n : ℝ) / 1500 := Nat.floor_le (by positivity)
      have hm2'_gt : (n : ℝ) / 1500 - 1 < (m2' : ℝ) := Nat.sub_one_lt_floor _
      have hm2'_target : (m2' : ℝ) ≤ (ζ / 1000 - 2 * p.σ) * (n : ℝ) := by
        have : (1 : ℝ) / 1500 ≤ ζ / 1000 - 2 * p.σ := by linarith only [hζ_large, hσ_δ, hδ_small]
        nlinarith only [hm2'_le, this, hn_pos]
      have hH3L_lin : IsLinearHypergraph H3L := isLinearHypergraph_subset hH hH3L_sub_H
      have hH3L_r0 : ∀ e ∈ H3L, p.r0 ≤ e.card := fun e he => le_of_lt (Finset.mem_filter.mp he).2
      have hH3L_ord : IsLinearOrderOn H3L r3ord :=
        isLinearOrderOn_subset hr3ord (Finset.filter_subset _ _)
      have hlists2 : ∀ e : {e // e ∈ H3L},
          (dPre H3L r3ord e.1 : ℝ) + (1 / 7000 : ℝ) * (n : ℝ) ≤ ((Finset.range m2').card : ℝ) := by
        intro e
        rw [Finset.card_range]
        have hd1 : (dPre H3L r3ord e.1 : ℝ) ≤ (dPre H3 r3ord e.1 : ℝ) :=
          Nat.cast_le.mpr (dPre_subset (Finset.filter_subset _ _) e.1)
        have hd2 := hdpre_H3 e.1 (Finset.mem_filter.mp e.2).1
        have hn_42k : (42000 : ℝ) ≤ (n : ℝ) := by nlinarith
        linarith
      rcases h69_c2 H3L hH3L_lin hH3L_r0 r3ord hH3L_ord (fun _ => Finset.range m2') hlists2 with
        ⟨φ2_nat, hφ2_prop, hφ2_ab, hφ2_mem⟩
      have hφ2_lt : ∀ e : {e // e ∈ H3L}, φ2_nat e < m2' := fun e =>
        Finset.mem_range.mp (hφ2_mem e)
      exact ⟨m2', hm2'_target, castColouring φ2_nat hφ2_lt,
        isProperColouring_cast hφ2_lt hφ2_prop, isAlphaBounded_cast hφ2_lt hφ2_ab⟩
  rcases hclaim2 with ⟨m2', hm2'_bound, φ2', hφ2'_prop, hφ2'_ab⟩
  -- Combine φ1' (on W2L) and φ2' (on H3L) into [mmed, mmed + m1' + m2')
  let mavail : ℕ := Nat.floor ((1 - 3 * p.σ / 2) * (n : ℝ))
  have hmavail_le : (mavail : ℝ) ≤ (1 - 3 * p.σ / 2) * (n : ℝ) :=
    Nat.floor_le (by nlinarith)
  have hmavail_gt : (1 - 3 * p.σ / 2) * (n : ℝ) - 1 < (mavail : ℝ) :=
    Nat.sub_one_lt_floor _
  have hm12_le_avail : m1' + m2' ≤ mavail := by
    have h1 : ((m1' + m2' : ℕ) : ℝ) ≤ (1 - 2 * p.σ) * (n : ℝ) := by
      push_cast; linarith
    have h2 : ((m1' + m2' : ℕ) : ℝ) < (mavail : ℝ) := by nlinarith
    exact_mod_cast h2.le
  have htot_le : ((mmed + mavail : ℕ) : ℝ) ≤ (1 - p.σ) * (n : ℝ) := by
    push_cast; nlinarith
  have htot_le_n : mmed + mavail ≤ n := by
    have : ((mmed + mavail : ℕ) : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  let φW2 : {e // e ∈ W2L} → Fin n := fun e =>
    ⟨mmed + (φ1' e).val, by have := (φ1' e).isLt; omega⟩
  let φH3 : {e // e ∈ H3L} → Fin n := fun e =>
    ⟨mmed + m1' + (φ2' e).val, by have := (φ2' e).isLt; omega⟩
  have hφW2_prop : IsProperColouring W2L φW2 := fun e f hne hint hEq =>
    hφ1'_prop e f hne hint (Fin.ext (by have := congrArg Fin.val hEq; dsimp [φW2] at this; omega))
  have hφH3_prop : IsProperColouring H3L φH3 := fun e f hne hint hEq =>
    hφ2'_prop e f hne hint (Fin.ext (by have := congrArg Fin.val hEq; dsimp [φH3] at this; omega))
  have hcross_12 : ∀ (e : {e // e ∈ H3L}) (f : {f // f ∈ W2L}), e.1 ∩ f.1 ≠ ∅ → φH3 e ≠ φW2 f := by
    intro e f _ hEq
    have hval := congrArg Fin.val hEq
    dsimp [φH3, φW2] at hval
    have := (φ1' f).isLt
    omega
  let φL2 : {e // e ∈ W2L ∪ H3L} → Fin n := combineColourings φW2 φH3
  have hφL2_prop : IsProperColouring (W2L ∪ H3L) φL2 :=
    isProperColouring_combine hφW2_prop hφH3_prop hcross_12
  -- Claim 3: Colour HGL using C_good = Ico mmed (mmed + mavail) \ Chuge_nat
  let Hhuge := H.filter (fun e => IsHuge p n e)
  have hHhuge_sub_H3L : Hhuge ⊆ H3L := by
    intro e he
    refine Finset.mem_filter.mpr ⟨hHhuge_sub_H3 he, ?_⟩
    have hh : p.β * (n : ℝ) / 4 ≤ (e.card : ℝ) := (Finset.mem_filter.mp he).2
    have hlt : (p.r0 : ℝ) < (e.card : ℝ) := lt_of_lt_of_le hr0_huge hh
    exact_mod_cast hlt
  let Chuge_nat : Finset ℕ := Hhuge.attach.image (fun e =>
    (φH3 ⟨e.1, hHhuge_sub_H3L e.2⟩).val)
  have hChuge_card : (Chuge_nat.card : ℝ) ≤ p.σ * (n : ℝ) / 8 := by
    have h1 : Chuge_nat.card ≤ Hhuge.card := by
      calc
        Chuge_nat.card ≤ Hhuge.attach.card := Finset.card_image_le
        _ = Hhuge.card := Finset.card_attach
    exact le_trans (Nat.cast_le.mpr h1) hHhuge_card
  let C_good : Finset ℕ := Finset.Ico mmed (mmed + mavail) \ Chuge_nat
  have hCgood_card : (1 - 7 * p.σ / 4) * (n : ℝ) ≤ (C_good.card : ℝ) := by
    have h1 : (Finset.Ico mmed (mmed + mavail)).card - Chuge_nat.card ≤ C_good.card :=
      Finset.le_card_sdiff _ _
    have h2 : ((Finset.Ico mmed (mmed + mavail)).card : ℝ) - (Chuge_nat.card : ℝ) ≤
        (C_good.card : ℝ) := by
      have h1R : (((Finset.Ico mmed (mmed + mavail)).card - Chuge_nat.card : ℕ) : ℝ) ≤
          (C_good.card : ℝ) := Nat.cast_le.mpr h1
      exact le_trans (nat_cast_sub_ge _ _) h1R
    have hico : (Finset.Ico mmed (mmed + mavail)).card = mavail := by simp
    rw [hico] at h2
    nlinarith
  let lists3 : {e // e ∈ HGL} → Finset ℕ := fun e =>
    C_good \ ((edgeNB (W2L ∪ H3L) e.1).attach.image (fun f =>
      (φL2 ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).val))
  have hHGL_lin : IsLinearHypergraph HGL := isLinearHypergraph_subset hH hHGL_sub_H
  have hHGL_r0 : ∀ e ∈ HGL, p.r0 ≤ e.card := fun e he => le_of_lt (Finset.mem_filter.mp he).2
  have hHGL_ord : IsLinearOrderOn HGL rG :=
    isLinearOrderOn_subset hrG (Finset.filter_subset _ _)
  have hlists3 : ∀ e : {e // e ∈ HGL},
      (dPre HGL rG e.1 : ℝ) + (p.σ / 4) * (n : ℝ) ≤ ((lists3 e).card : ℝ) := by
    intro e
    have hnb_sub : edgeNB (W2L ∪ H3L) e.1 ⊆ edgeNB (W2 ∪ H3) e.1 :=
      edgeNB_subset (Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _)) e.1
    have himg_le : (((edgeNB (W2L ∪ H3L) e.1).attach.image (fun f =>
        (φL2 ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).val)).card : ℝ) ≤
        ((edgeNB (W2 ∪ H3) e.1).card : ℝ) := by
      have h1 : ((edgeNB (W2L ∪ H3L) e.1).attach.image (fun f =>
          (φL2 ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).val)).card ≤ (edgeNB (W2 ∪ H3) e.1).card :=
        le_trans Finset.card_image_le (by rw [Finset.card_attach]; exact Finset.card_le_card hnb_sub)
      exact_mod_cast h1
    have hsdiff : (C_good.card : ℝ) -
        (((edgeNB (W2L ∪ H3L) e.1).attach.image (fun f =>
          (φL2 ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).val)).card : ℝ) ≤ ((lists3 e).card : ℝ) := by
      have h1 := Finset.le_card_sdiff
        ((edgeNB (W2L ∪ H3L) e.1).attach.image (fun f =>
          (φL2 ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).val)) C_good
      exact le_trans (nat_cast_sub_ge _ _) (Nat.cast_le.mpr h1)
    have hd1 : (dPre HGL rG e.1 : ℝ) ≤ (dPre (Hgood2 ∪ Hgood1) rG e.1 : ℝ) :=
      Nat.cast_le.mpr (dPre_subset (Finset.filter_subset _ _) e.1)
    have hd2 := hdpre_G e.1 (Finset.mem_filter.mp e.2).1
    linarith
  rcases h69_c3 HGL hHGL_lin hHGL_r0 rG hHGL_ord lists3 hlists3 with
    ⟨φG_nat, hφG_prop, hφG_ab, hφG_mem⟩
  have hφG_lt : ∀ e : {e // e ∈ HGL}, φG_nat e < n := fun e => by
    have h1 := Finset.mem_sdiff.mp (hφG_mem e)
    have h2 := Finset.mem_sdiff.mp h1.1
    exact lt_of_lt_of_le (Finset.mem_Ico.mp h2.1).2 htot_le_n
  have hφG_ge : ∀ e : {e // e ∈ HGL}, mmed ≤ φG_nat e := fun e => by
    have h1 := Finset.mem_sdiff.mp (hφG_mem e)
    have h2 := Finset.mem_sdiff.mp h1.1
    exact (Finset.mem_Ico.mp h2.1).1
  have hφG_lt_tot : ∀ e : {e // e ∈ HGL}, φG_nat e < mmed + mavail := fun e => by
    have h1 := Finset.mem_sdiff.mp (hφG_mem e)
    have h2 := Finset.mem_sdiff.mp h1.1
    exact (Finset.mem_Ico.mp h2.1).2
  have hφG_not_huge : ∀ e : {e // e ∈ HGL}, φG_nat e ∉ Chuge_nat := fun e => by
    have h1 := Finset.mem_sdiff.mp (hφG_mem e)
    exact (Finset.mem_sdiff.mp h1.1).2
  let φG : {e // e ∈ HGL} → Fin n := castColouring φG_nat hφG_lt
  have hφG_prop' : IsProperColouring HGL φG := isProperColouring_cast hφG_lt hφG_prop
  have hφG_ab' : IsAlphaBounded (p.β / 5) n HGL φG := isAlphaBounded_cast hφG_lt hφG_ab
  have hcross_L2_G : ∀ (e : {e // e ∈ HGL}) (f : {f // f ∈ W2L ∪ H3L}),
      e.1 ∩ f.1 ≠ ∅ → φG e ≠ φL2 f := by
    intro e f hint hEq
    have hne : f.1 ≠ e.1 := fun h =>
      Finset.disjoint_left.mp hdisj_L2L_GL f.2 (h ▸ e.2)
    have hmem_nb : f.1 ∈ edgeNB (W2L ∪ H3L) e.1 :=
      Finset.mem_filter.mpr ⟨f.2, hne, hint⟩
    have hmem_img : (φL2 f).val ∈ (edgeNB (W2L ∪ H3L) e.1).attach.image (fun x =>
        (φL2 ⟨x.1, (Finset.mem_filter.mp x.2).1⟩).val) :=
      Finset.mem_image.mpr ⟨⟨f.1, hmem_nb⟩, Finset.mem_attach _ _, rfl⟩
    have hnot : φG_nat e ∉ (edgeNB (W2L ∪ H3L) e.1).attach.image (fun x =>
        (φL2 ⟨x.1, (Finset.mem_filter.mp x.2).1⟩).val) :=
      (Finset.mem_sdiff.mp (hφG_mem e)).2
    have hval : φG_nat e = (φL2 f).val := congrArg Fin.val hEq
    exact hnot (hval ▸ hmem_img)
  let φL : {e // e ∈ (W2L ∪ H3L) ∪ HGL} → Fin n := combineColourings φL2 φG
  have hφL_prop : IsProperColouring ((W2L ∪ H3L) ∪ HGL) φL :=
    isProperColouring_combine hφL2_prop hφG_prop' hcross_L2_G
  let φM : {e // e ∈ Hmed} → Fin n := fun e =>
    ⟨(φmed e).val, lt_of_lt_of_le (φmed e).isLt (le_trans (Nat.le_add_right _ _) htot_le_n)⟩
  have hφM_prop : IsProperColouring Hmed φM := fun e f hne hint hEq =>
    hφmed_prop e f hne hint (Fin.ext (congrArg (Fin.val : Fin n → ℕ) hEq))
  have hφL_ge : ∀ e : {e // e ∈ (W2L ∪ H3L) ∪ HGL}, mmed ≤ (φL e).val := by
    intro e
    by_cases h1 : e.1 ∈ W2L ∪ H3L
    · simp only [φL, combineColourings, h1, ↓reduceDIte]
      by_cases h2 : e.1 ∈ W2L
      · simp only [φL2, combineColourings, h2, ↓reduceDIte, φW2]; omega
      · simp only [φL2, combineColourings, h2, ↓reduceDIte, φH3]; omega
    · simp only [φL, combineColourings, h1, ↓reduceDIte, φG, castColouring]
      exact hφG_ge _
  have hφL_lt_tot : ∀ e : {e // e ∈ (W2L ∪ H3L) ∪ HGL}, (φL e).val < mmed + mavail := by
    intro e
    by_cases h1 : e.1 ∈ W2L ∪ H3L
    · simp only [φL, combineColourings, h1, ↓reduceDIte]
      by_cases h2 : e.1 ∈ W2L
      · simp only [φL2, combineColourings, h2, ↓reduceDIte, φW2]
        have := (φ1' ⟨e.1, h2⟩).isLt; omega
      · simp only [φL2, combineColourings, h2, ↓reduceDIte, φH3]
        have := (φ2' ⟨e.1, (Finset.mem_union.mp h1).resolve_left h2⟩).isLt; omega
    · simp only [φL, combineColourings, h1, ↓reduceDIte, φG, castColouring]
      exact hφG_lt_tot _
  have hcross_M_L : ∀ (e : {e // e ∈ (W2L ∪ H3L) ∪ HGL}) (f : {f // f ∈ Hmed}),
      e.1 ∩ f.1 ≠ ∅ → φL e ≠ φM f := by
    intro e f _ hEq
    have hval := congrArg Fin.val hEq
    have h1 := hφL_ge e
    have h2 := (φmed f).isLt
    dsimp [φM] at hval
    omega
  let φ_all : {e // e ∈ Hmed ∪ ((W2L ∪ H3L) ∪ HGL)} → Fin n := combineColourings φM φL
  -- Transfer via hpart_H
  have hTypeA_union : TypeA p n (Hmed ∪ ((W2L ∪ H3L) ∪ HGL)) φ_all := by
    refine ⟨isProperColouring_combine hφM_prop hφL_prop hcross_M_L, ?_, ?_⟩
    · -- coloursUsed ≤ (1 - σ) n
      have hsub : coloursUsed (Hmed ∪ ((W2L ∪ H3L) ∪ HGL)) φ_all ⊆
          Finset.univ.filter (fun c : Fin n => c.val < mmed + mavail) := by
        intro c hc
        rw [coloursUsed_combine hdisj_M_L] at hc
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp hc with hM | hL
        · rcases Finset.mem_image.mp hM with ⟨e, _, rfl⟩
          exact lt_of_lt_of_le (φmed e).isLt (Nat.le_add_right _ _)
        · rcases Finset.mem_image.mp hL with ⟨e, _, rfl⟩
          exact hφL_lt_tot e
      have hcard : (coloursUsed (Hmed ∪ ((W2L ∪ H3L) ∪ HGL)) φ_all).card ≤ mmed + mavail :=
        le_trans (Finset.card_le_card hsub) (fin_filter_lt_card htot_le_n).le
      exact le_trans (Nat.cast_le.mpr hcard) htot_le
    · let Cmed : Finset (Fin n) := Finset.univ.filter (fun c : Fin n => c.val < mmed)
      have hCmed_card : Cmed.card = mmed :=
        fin_filter_lt_card (le_trans (Nat.le_add_right _ _) htot_le_n)
      refine ⟨Cmed, show (Cmed.card : ℝ) ≤ p.γ1 * (n : ℝ) from by rw [hCmed_card]; exact hmmed,
        ?_, ?_, ?_, ?_⟩
      · intro e hmed
        have heM : e.1 ∈ Hmed := Finset.mem_filter.mpr ⟨hpart_H.symm ▸ e.2, hmed.2⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [φ_all, combineColourings, heM, ↓reduceDIte, φM]
        exact (φmed ⟨e.1, heM⟩).isLt
      · intro c hc
        have hclt : c.val < mmed := (Finset.mem_filter.mp hc).2
        rw [cover_combine hdisj_M_L]
        have hLempty : cover ((W2L ∪ H3L) ∪ HGL) φL c = ∅ :=
          cover_eq_empty_of_not_used (fun e hEq => by
            have := congrArg Fin.val hEq
            have := hφL_ge e
            omega)
        rw [hLempty, Finset.union_empty]
        let c' : Fin mmed := ⟨c.val, hclt⟩
        have hcov_eq : cover Hmed φM c = cover Hmed φmed c' := by
          unfold cover; congr 1; ext e; simp [φM, c', Fin.ext_iff]
        rw [hcov_eq]
        exact le_trans (cover_card_le_of_alphaBounded hφmed_ab
          (fun e he => by exact_mod_cast (Finset.mem_filter.mp he).2) (Nat.cast_nonneg _) c')
          (max_le hr0_n le_rfl)
      · intro c hc hnhuge
        have hcge : mmed ≤ c.val := by
          have : ¬ c.val < mmed := fun h => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          omega
        rw [cover_combine hdisj_M_L, cover_combine hdisj_L2L_GL, cover_combine hdisj_W2L_H3L]
        have hMempty : cover Hmed φM c = ∅ :=
          cover_eq_empty_of_not_used (fun e hEq => by
            have := congrArg Fin.val hEq; dsimp [φM] at this; have := (φmed e).isLt; omega)
        rw [hMempty, Finset.empty_union]
        have hnhuge_W2 : ¬ HasHugeInClass p n W2L φW2 c := fun h =>
          hnhuge ((hasHugeInClass_combine_iff hdisj_M_L _ _ c).mpr
            (Or.inr ((hasHugeInClass_combine_iff hdisj_L2L_GL _ _ c).mpr
              (Or.inl ((hasHugeInClass_combine_iff hdisj_W2L_H3L _ _ c).mpr (Or.inl h))))))
        have hnhuge_H3 : ¬ HasHugeInClass p n H3L φH3 c := fun h =>
          hnhuge ((hasHugeInClass_combine_iff hdisj_M_L _ _ c).mpr
            (Or.inr ((hasHugeInClass_combine_iff hdisj_L2L_GL _ _ c).mpr
              (Or.inl ((hasHugeInClass_combine_iff hdisj_W2L_H3L _ _ c).mpr (Or.inr h))))))
        have hnhuge_G : ¬ HasHugeInClass p n HGL φG c := fun h =>
          hnhuge ((hasHugeInClass_combine_iff hdisj_M_L _ _ c).mpr
            (Or.inr ((hasHugeInClass_combine_iff hdisj_L2L_GL _ _ c).mpr (Or.inr h))))
        have hcov_G : ((cover HGL φG c).card : ℝ) ≤ p.β * (n : ℝ) / 4 := by
          have h := cover_card_le_of_no_huge hφG_ab' (by positivity) (c := c) (M := p.β * (n : ℝ) / 4)
            (fun e hφe => by by_contra hgt; push_neg at hgt; exact hnhuge_G ⟨e, hφe, hgt.le⟩)
          exact le_trans h (max_le le_rfl (by nlinarith only [hβ0, hn_pos]))
        have hcov_L2 : ((cover W2L φW2 c ∪ cover H3L φH3 c).card : ℝ) ≤ p.β * (n : ℝ) / 4 := by
          by_cases hlt : c.val < mmed + m1'
          · have hH3e : cover H3L φH3 c = ∅ :=
              cover_eq_empty_of_not_used (fun e hEq => by
                have := congrArg Fin.val hEq; dsimp [φH3] at this; omega)
            rw [hH3e, Finset.union_empty]
            let c1 : Fin m1' := ⟨c.val - mmed, by omega⟩
            have hcov_eq : cover W2L φW2 c = cover W2L φ1' c1 := by
              unfold cover; congr 1; ext e
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, φW2, c1, Fin.ext_iff]
              omega
            rw [hcov_eq]
            have h := cover_card_le_of_no_huge hφ1'_ab (by positivity) (c := c1) (M := p.β * (n : ℝ) / 4)
              (fun e hφe => by
                by_contra hgt; push_neg at hgt
                refine hnhuge_W2 ⟨e, ?_, hgt.le⟩
                apply Fin.ext; dsimp [φW2]; have := congrArg Fin.val hφe; dsimp [c1] at this; omega)
            exact le_trans h (max_le le_rfl (by nlinarith only [hβ0, hn_pos]))
          · have hW2e : cover W2L φW2 c = ∅ :=
              cover_eq_empty_of_not_used (fun e hEq => by
                have := congrArg Fin.val hEq; dsimp [φW2] at this; have := (φ1' e).isLt; omega)
            rw [hW2e, Finset.empty_union]
            by_cases hlt2 : c.val < mmed + m1' + m2'
            · let c2 : Fin m2' := ⟨c.val - (mmed + m1'), by omega⟩
              have hcov_eq : cover H3L φH3 c = cover H3L φ2' c2 := by
                unfold cover; congr 1; ext e
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, φH3, c2, Fin.ext_iff]
                omega
              rw [hcov_eq]
              have h := cover_card_le_of_no_huge hφ2'_ab (by positivity) (c := c2) (M := p.β * (n : ℝ) / 4)
                (fun e hφe => by
                  by_contra hgt; push_neg at hgt
                  refine hnhuge_H3 ⟨e, ?_, hgt.le⟩
                  apply Fin.ext; dsimp [φH3]; have := congrArg Fin.val hφe; dsimp [c2] at this; omega)
              exact le_trans h (max_le le_rfl (by nlinarith only [hβ0, hn_pos]))
            · have hH3e : cover H3L φH3 c = ∅ :=
                cover_eq_empty_of_not_used (fun e hEq => by
                  have := congrArg Fin.val hEq; dsimp [φH3] at this; have := (φ2' e).isLt; omega)
              rw [hH3e, Finset.card_empty, Nat.cast_zero]
              positivity
        have hunion_le : (((cover W2L φW2 c ∪ cover H3L φH3 c) ∪ cover HGL φG c).card : ℝ) ≤
            ((cover W2L φW2 c ∪ cover H3L φH3 c).card : ℝ) + ((cover HGL φG c).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
        linarith
      · intro c hhuge
        -- Every huge edge is in H3L, so c.val ∈ Chuge_nat
        rcases hhuge with ⟨e, hφe, he_huge⟩
        have he_Hhuge : e.1 ∈ Hhuge := Finset.mem_filter.mpr ⟨hpart_H.symm ▸ e.2, he_huge⟩
        have he_H3L : e.1 ∈ H3L := hHhuge_sub_H3L he_Hhuge
        have he_notM : e.1 ∉ Hmed := Finset.disjoint_right.mp hdisj_M_L
          (Finset.mem_union_left _ (Finset.mem_union_right _ he_H3L))
        have he_notW2 : e.1 ∉ W2L := Finset.disjoint_right.mp hdisj_W2L_H3L he_H3L
        have hφe_H3 : φH3 ⟨e.1, he_H3L⟩ = c := by
          have he_L2 : e.1 ∈ W2L ∪ H3L := Finset.mem_union_right _ he_H3L
          simpa [φ_all, φL, φL2, combineColourings, he_notM, he_L2, he_notW2] using hφe
        have hc_huge : c.val ∈ Chuge_nat := by
          refine Finset.mem_image.mpr ⟨⟨e.1, he_Hhuge⟩, Finset.mem_attach _ _, ?_⟩
          exact congrArg Fin.val hφe_H3
        have hc_ge_m1 : mmed + m1' ≤ c.val := by
          have := congrArg Fin.val hφe_H3; dsimp [φH3] at this; omega
        have hc_lt_m2 : c.val < mmed + m1' + m2' := by
          have := congrArg Fin.val hφe_H3; dsimp [φH3] at this
          have := (φ2' ⟨e.1, he_H3L⟩).isLt; omega
        rw [classCard_combine hdisj_M_L, classCard_combine hdisj_L2L_GL,
            classCard_combine hdisj_W2L_H3L]
        have hM0 : classCard Hmed φM c = 0 :=
          classCard_eq_zero_of_not_mem_used (fun f hEq => by
            have := congrArg Fin.val hEq; dsimp [φM] at this; have := (φmed f).isLt; omega)
        have hW20 : classCard W2L φW2 c = 0 :=
          classCard_eq_zero_of_not_mem_used (fun f hEq => by
            have := congrArg Fin.val hEq; dsimp [φW2] at this; have := (φ1' f).isLt; omega)
        have hG0 : classCard HGL φG c = 0 :=
          classCard_eq_zero_of_not_mem_used (fun f hEq => by
            have := congrArg Fin.val hEq; dsimp [φG, castColouring] at this
            exact hφG_not_huge f (this ▸ hc_huge))
        let c2 : Fin m2' := ⟨c.val - (mmed + m1'), by omega⟩
        have hH3_eq : classCard H3L φH3 c = classCard H3L φ2' c2 := by
          unfold classCard; congr 1; ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, φH3, c2, Fin.ext_iff]
          omega
        have hφ2'_e : φ2' ⟨e.1, he_H3L⟩ = c2 := by
          apply Fin.ext; have := congrArg Fin.val hφe_H3; dsimp [φH3, c2] at this ⊢; omega
        have hH3_1 : classCard H3L φ2' c2 = 1 :=
          classCard_eq_one_of_alphaBounded_large hφ2'_ab (by nlinarith) hφ2'_e he_huge
        omega
  exact typeA_of_eq hpart_H ⟨φ_all, hTypeA_union⟩

end Case21Fixed

section MainTheorem

open Classical

set_option maxHeartbeats 4000000 in
/-- Theorem 6.1 assembled from the corrected Lemma 5.1, Lemma 6.2, Corollary 6.5, and
Propositions 6.8--6.10. -/
theorem asm61 : Asm61Fixed := by
  intro h51 h62 h65 h68 h69 h610
  rcases h51 with ⟨δ_star, hδ_star_pos, h51'⟩
  intro ε2 hε2_0 hε2_1
  refine ⟨1, zero_lt_one, le_rfl, fun ρ2 hρ2_0 hρ2_1 => ?_⟩
  refine ⟨1 / 100, by norm_num, by norm_num, fun γ2 hγ2_0 hγ2_100 => ?_⟩
  have hγ2_1 : γ2 ≤ 1 := by linarith
  -- Application 1 parameters for Lemma 6.2
  let τ1 : ℝ := 1 - γ2 / 3
  let K1 : ℝ := 1 / γ2 ^ 2
  have hτ1_0 : 0 < τ1 := by dsimp [τ1]; linarith
  have hτ1_1 : τ1 < 1 := by dsimp [τ1]; linarith
  have hK1_1 : 1 ≤ K1 := by
    dsimp [K1]
    rw [le_div_iff₀ (sq_pos_of_pos hγ2_0)]
    nlinarith
  have hfr_τ1 : fourthRoot τ1 ≤ 1 := fourthRoot_le_one hτ1_0.le hτ1_1.le
  have hτ1_cond : γ2 / 4 ≤ 1 - τ1 - 7 * fourthRoot τ1 / K1 := by
    have hdiv : 7 * fourthRoot τ1 / K1 = 7 * fourthRoot τ1 * γ2 ^ 2 := by
      dsimp [K1]; field_simp [hγ2_0.ne']
    have h7 : 7 * fourthRoot τ1 * γ2 ^ 2 ≤ 7 * γ2 ^ 2 := by nlinarith
    have h7' : 7 * γ2 ^ 2 ≤ γ2 / 12 := by nlinarith
    dsimp [τ1] at *
    linarith
  have hτ1_pos : 0 < 1 - τ1 - 7 * fourthRoot τ1 / K1 := lt_of_lt_of_le (by linarith) hτ1_cond
  -- (W11) and (W12) algebraic bounds
  have hW11_factor : 1 + 3 * fourthRoot τ1 * K1 ^ 4 ≤ 1 / γ2 ^ 10 := by
    have hK4 : K1 ^ 4 = 1 / γ2 ^ 8 := by dsimp [K1]; ring
    rw [hK4, le_div_iff₀ (pow_pos hγ2_0 10)]
    have h1 : (1 + 3 * fourthRoot τ1 * (1 / γ2 ^ 8)) * γ2 ^ 10 =
        γ2 ^ 10 + 3 * fourthRoot τ1 * γ2 ^ 2 := by field_simp [hγ2_0.ne']; ring
    rw [h1]
    have hγ10 : γ2 ^ 10 ≤ γ2 ^ 2 := by
      have : γ2 ^ 8 ≤ 1 := pow_le_one₀ hγ2_0.le hγ2_1
      nlinarith [sq_pos_of_pos hγ2_0]
    nlinarith
  have hW12_bound : γ2 ^ 20 ≤
      (1 - τ1 - 7 * fourthRoot τ1 / K1) ^ 2 / (1 + 3 * fourthRoot τ1 * K1 ^ 4) := by
    have hden_pos : 0 < 1 + 3 * fourthRoot τ1 * K1 ^ 4 := by
      have := fourthRoot_nonneg hτ1_0.le
      positivity
    rw [le_div_iff₀ hden_pos]
    have hnum : (γ2 / 4) ^ 2 ≤ (1 - τ1 - 7 * fourthRoot τ1 / K1) ^ 2 := by nlinarith
    have hprod : γ2 ^ 20 * (1 + 3 * fourthRoot τ1 * K1 ^ 4) ≤ γ2 ^ 20 * (1 / γ2 ^ 10) :=
      mul_le_mul_of_nonneg_left hW11_factor (by positivity)
    have hsimp : γ2 ^ 20 * (1 / γ2 ^ 10) = γ2 ^ 10 := by field_simp [hγ2_0.ne']; ring
    have hγ8 : γ2 ^ 8 ≤ 1 / 16 := by
      have h1 : γ2 ^ 2 ≤ 1 / 10000 := by nlinarith
      have h2 : γ2 ^ 4 ≤ (1 / 10000 : ℝ) ^ 2 := by nlinarith
      calc
        γ2 ^ 8 = (γ2 ^ 4) ^ 2 := by ring
        _ ≤ ((1 / 10000 : ℝ) ^ 2) ^ 2 := by nlinarith [pow_nonneg hγ2_0.le 4]
        _ ≤ 1 / 16 := by norm_num
    have h10 : γ2 ^ 10 ≤ (γ2 / 4) ^ 2 := by
      have : γ2 ^ 10 = γ2 ^ 8 * γ2 ^ 2 := by ring
      rw [this]
      nlinarith [sq_pos_of_pos hγ2_0]
    linarith
  -- Choose δ0 capped by δ_star from Lemma51Fixed
  let δ0 : ℝ := min δ_star (min (γ2 ^ 20 / 2) (1 / 10000000000000))
  have hδ0_pos : 0 < δ0 :=
    lt_min hδ_star_pos (lt_min (div_pos (pow_pos hγ2_0 20) zero_lt_two) (by norm_num))
  have hδ0_le1 : δ0 ≤ 1 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by norm_num))
  refine ⟨δ0, hδ0_pos, hδ0_le1, fun δ hδ_0 hδ_le => ?_⟩
  have hδ_star : δ ≤ δ_star := le_trans hδ_le (min_le_left _ _)
  have hδ_γ2 : δ < γ2 ^ 20 := by
    have h1 : δ ≤ γ2 ^ 20 / 2 := le_trans hδ_le (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : 0 < γ2 ^ 20 := pow_pos hγ2_0 20
    linarith only [h1, h2]
  have hδ_13 : δ ≤ 1 / 10000000000000 :=
    le_trans hδ_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδ_small : δ ≤ 1 / 10000000 := by linarith only [hδ_13]
  have hδ_4 : δ ≤ 1 / 4 := by linarith only [hδ_small]
  have hδ_1 : δ < 1 := by linarith only [hδ_small]
  -- Uniform Corollary 6.5 grid and Lemma 5.1 threshold
  rcases cor65_uniform_grid h65 δ hδ_0 hδ_4 with ⟨α0_grid, hα0_grid, n0_grid, r0_grid, hn0_grid, hr0_grid, hgrid⟩
  rcases h51' δ hδ_0 hδ_star with ⟨n0_51, hn0_51, h51_δ⟩
  -- Choose σ0
  let σ0 : ℝ := min (min (δ ^ 12 / 1000000) ((min α0_grid 1 / 4) ^ 4)) (1 / 1000000)
  have hσ0_pos : 0 < σ0 := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hσ0_le1 : σ0 ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  refine ⟨σ0, hσ0_pos, hσ0_le1, fun σ hσ_0 hσ_le => ?_⟩
  have hσ_1m : σ ≤ 1 / 1000000 := le_trans hσ_le (min_le_right _ _)
  have hσ_4 : σ ≤ 1 / 4 := by linarith
  have hσ_δ12 : σ ≤ δ ^ 12 / 1000000 :=
    le_trans hσ_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hσ_grid : σ ≤ (min α0_grid 1 / 4) ^ 4 :=
    le_trans hσ_le (le_trans (min_le_left _ _) (min_le_right _ _))
  -- Bounds on x = fourthRoot σ and Application 2 parameters (τ2 = 3σ, K2 = 1)
  let x : ℝ := fourthRoot σ
  have hx_nn : 0 ≤ x := fourthRoot_nonneg hσ_0.le
  have hx_pos : 0 < x := by
    by_contra h
    push_neg at h
    have hx0 : x = 0 := le_antisymm h hx_nn
    have : σ = 0 := by rw [← fourthRoot_pow_four hσ_0.le, show fourthRoot σ = x from rfl, hx0]; norm_num
    linarith
  have hx_δ3 : x ≤ δ ^ 3 / 30 := by
    apply fourthRoot_le_of_le_pow_four hσ_0.le (by positivity)
    have : (δ ^ 3 / 30) ^ 4 = δ ^ 12 / 810000 := by ring
    rw [this]
    have : 0 ≤ δ ^ 12 := by positivity
    linarith
  have hx_grid : 4 * x ≤ α0_grid := by
    have h1 : x ≤ min α0_grid 1 / 4 :=
      fourthRoot_le_of_le_pow_four hσ_0.le (by positivity) hσ_grid
    have h2 : min α0_grid 1 ≤ α0_grid := min_le_left _ _
    linarith
  have hx_3σ : 3 * σ ≤ x := by
    have h1 : x ^ 4 = σ := fourthRoot_pow_four hσ_0.le
    have h2 : x ≤ 1 / 30 := by
      apply fourthRoot_le_of_le_pow_four hσ_0.le (by norm_num)
      linarith only [hσ_1m]
    have hx2 : x ^ 2 ≤ x := by nlinarith only [hx_nn, h2]
    have h3 : 3 * x ^ 3 ≤ 1 := by nlinarith only [hx_nn, h2, hx2]
    nlinarith only [h1, h3, hx_nn]
  have h3fr : 3 * fourthRoot (3 * σ) ≤ 4 * x := by
    apply le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity)
    calc
      (3 * fourthRoot (3 * σ)) ^ 4 = 81 * (fourthRoot (3 * σ)) ^ 4 := by ring
      _ = 81 * (3 * σ) := by rw [fourthRoot_pow_four (by linarith only [hσ_0])]
      _ ≤ 256 * σ := by linarith only [hσ_0]
      _ = 256 * x ^ 4 := by rw [fourthRoot_pow_four hσ_0.le]
      _ = (4 * x) ^ 4 := by ring
  have h7fr : 7 * fourthRoot (3 * σ) ≤ 10 * x := by
    apply le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity)
    calc
      (7 * fourthRoot (3 * σ)) ^ 4 = 2401 * (fourthRoot (3 * σ)) ^ 4 := by ring
      _ = 2401 * (3 * σ) := by rw [fourthRoot_pow_four (by linarith only [hσ_0])]
      _ ≤ 10000 * σ := by linarith only [hσ_0]
      _ = 10000 * x ^ 4 := by rw [fourthRoot_pow_four hσ_0.le]
      _ = (10 * x) ^ 4 := by ring
  have hδ2_le : δ ^ 2 ≤ δ := by nlinarith only [hδ_0, hδ_small]
  have hδ3_le : δ ^ 3 ≤ δ := by nlinarith only [hδ_0, hδ_small, hδ2_le]
  have hτ2_cond : 1 - 11 * x ≤ 1 - 3 * σ - 7 * fourthRoot (3 * σ) / 1 := by
    rw [div_one]; linarith only [hx_3σ, h7fr]
  have hτ2_pos : 0 < 1 - 3 * σ - 7 * fourthRoot (3 * σ) / 1 := by
    linarith only [hτ2_cond, hx_δ3, hδ3_le, hδ_small]
  have hW22_bound : 1 - δ ^ 3 ≤
      (1 - 3 * σ - 7 * fourthRoot (3 * σ) / 1) ^ 2 / (1 + 3 * fourthRoot (3 * σ) * 1 ^ 4) := by
    have hden_pos : 0 < 1 + 3 * fourthRoot (3 * σ) * 1 ^ 4 := by
      have := fourthRoot_nonneg (show 0 ≤ 3 * σ by linarith only [hσ_0])
      positivity
    rw [le_div_iff₀ hden_pos]
    have h1 : 1 + 3 * fourthRoot (3 * σ) * 1 ^ 4 ≤ 1 + 4 * x := by linarith only [h3fr]
    have h2 : (1 - 26 * x) * (1 + 4 * x) ≤ (1 - 11 * x) ^ 2 := by nlinarith only [hx_nn]
    have h3 : (1 - 11 * x) ^ 2 ≤ (1 - 3 * σ - 7 * fourthRoot (3 * σ) / 1) ^ 2 := by
      have hnn : 0 ≤ 1 - 11 * x := by linarith only [hx_δ3, hδ3_le, hδ_small]
      nlinarith only [hτ2_cond, hnn]
    have h4 : 1 - δ ^ 3 ≤ 1 - 26 * x := by linarith only [hx_δ3, hx_nn]
    have h5 : (1 - δ ^ 3) * (1 + 3 * fourthRoot (3 * σ) * 1 ^ 4) ≤ (1 - 26 * x) * (1 + 4 * x) := by
      have hnn : 0 ≤ 1 - δ ^ 3 := by linarith only [hδ3_le, hδ_small]
      nlinarith only [h1, h4, hnn, hden_pos]
    linarith only [h5, h2, h3]
  have hσ_δ : 2 * σ ≤ δ / 2000 := by
    have h12 : δ ^ 12 ≤ δ := by
      calc δ ^ 12 = δ * δ ^ 11 := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hδ_0.le hδ_1.le) hδ_0.le
      _ = δ := mul_one δ
    linarith only [hσ_δ12, h12, hδ_0]
  -- Choose ρ10, ε10, γ10, κ0, β0
  refine ⟨1, zero_lt_one, le_rfl, fun ρ1 _ _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun ε1 _ _ => ?_⟩
  let γ10 : ℝ := min (σ / 4) (γ2 / 4)
  refine ⟨γ10, lt_min (by linarith only [hσ_0]) (by linarith only [hγ2_0]),
    le_trans (min_le_left _ _) (by linarith only [hσ_4]),
    fun γ1 hγ1_0 hγ1_le => ?_⟩
  have hγ1_σ : γ1 ≤ σ / 4 := le_trans hγ1_le (min_le_left _ _)
  have hγ1_γ2 : γ1 ≤ γ2 / 4 := le_trans hγ1_le (min_le_right _ _)
  have hγ1_1 : γ1 < 1 := by linarith only [hγ1_σ, hσ_4]
  refine ⟨1, zero_lt_one, le_rfl, fun κ _ _ => ?_⟩
  let β0 : ℝ := min (γ1 / 4) (1 / 4)
  refine ⟨β0, lt_min (by linarith only [hγ1_0]) (by norm_num), le_trans (min_le_right _ _) (by norm_num),
    fun β hβ_0 hβ_le => ?_⟩
  have hβ_γ1 : β ≤ γ1 / 4 := le_trans hβ_le (min_le_left _ _)
  have hβ_4 : β ≤ 1 / 4 := le_trans hβ_le (min_le_right _ _)
  -- Application 3 parameters for Lemma 6.2: τ3 = 1 - 1/2000, K3 = 2000^2
  let τ3 : ℝ := 1 - 1 / 2000
  let K3 : ℝ := 2000 ^ 2
  have hfr_τ3 : fourthRoot τ3 ≤ 1 := fourthRoot_le_one (by dsimp [τ3]; norm_num) (by dsimp [τ3]; norm_num)
  have hfr_τ3' : fourthRoot (1 - 1 / 2000) ≤ 1 := hfr_τ3
  have hτ3_pos : 0 < 1 - τ3 - 7 * fourthRoot τ3 / K3 := by
    dsimp [τ3, K3]; linarith only [hfr_τ3']
  have hW3_vol : δ ^ 3 <
      (1 - τ3 - 7 * fourthRoot τ3 / K3) ^ 2 / (1 + 3 * fourthRoot τ3 * K3 ^ 4) := by
    have hden_pos : 0 < 1 + 3 * fourthRoot τ3 * K3 ^ 4 := by
      have := fourthRoot_nonneg (show 0 ≤ τ3 by dsimp [τ3]; norm_num)
      positivity
    rw [lt_div_iff₀ hden_pos]
    have hnum : (1 / 4000 : ℝ) ≤ 1 - τ3 - 7 * fourthRoot τ3 / K3 := by
      dsimp [τ3, K3]; linarith only [hfr_τ3']
    have hden_le : 1 + 3 * fourthRoot τ3 * K3 ^ 4 ≤ 4 * (2000 : ℝ) ^ 8 := by
      dsimp [K3]; linarith only [hfr_τ3]
    have hδ3_ub : δ ^ 3 ≤ (1 / 10000000000000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hδ_0.le hδ_13 3
    have hprod : δ ^ 3 * (1 + 3 * fourthRoot τ3 * K3 ^ 4) ≤
        (1 / 10000000000000 : ℝ) ^ 3 * (4 * (2000 : ℝ) ^ 8) :=
      mul_le_mul hδ3_ub hden_le hden_pos.le (by positivity)
    have hnum2 : (1 / 4000 : ℝ) ^ 2 ≤ (1 - τ3 - 7 * fourthRoot τ3 / K3) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hnum 2
    have hconst : (1 / 10000000000000 : ℝ) ^ 3 * (4 * (2000 : ℝ) ^ 8) < (1 / 4000 : ℝ) ^ 2 := by norm_num
    linarith only [hprod, hconst, hnum2]
  -- Collect r10 thresholds
  rcases h62 τ1 K1 hτ1_0 hτ1_1 hK1_1 hτ1_pos with ⟨r10_1, hr10_1, h62_1⟩
  rcases h62 (3 * σ) 1 (by linarith) (by linarith) le_rfl hτ2_pos with ⟨r10_2, hr10_2, h62_2⟩
  rcases h62 τ3 K3 (by dsimp [τ3]; norm_num) (by dsimp [τ3]; norm_num)
    (by dsimp [K3]; norm_num) hτ3_pos with ⟨r10_3, hr10_3, h62_3⟩
  rcases h610 γ1 hγ1_0 hγ1_1 with ⟨r10_610, hr10_610, h610_γ1⟩
  rcases h69 (γ2 / 3) (γ1 / 2) (by linarith) (by linarith) (by linarith) (by linarith) with
    ⟨r0_c5, n0_c5, hr0_c5, hn0_c5, h69_5⟩
  let r10 : ℕ := max (max (max r10_1 r10_2) (max r10_3 r10_610)) (max r0_c5 2)
  refine ⟨r10, le_trans (by norm_num : 1 ≤ 2) (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun r1 hr1_le => ?_⟩
  have hr1_1 : r10_1 ≤ r1 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hr1_le
  have hr1_2 : r10_2 ≤ r1 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hr1_le
  have hr1_3 : r10_3 ≤ r1 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hr1_le
  have hr1_610 : r10_610 ≤ r1 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hr1_le
  have hr1_c5 : r0_c5 ≤ r1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr1_le
  have hr1_ge2 : 2 ≤ r1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr1_le
  refine ⟨1, zero_lt_one, le_rfl, fun ξ _ _ => ?_⟩
  -- Collect r00 thresholds
  rcases h610_γ1 r1 hr1_610 with ⟨r00_610, hr00_610, h610_r1⟩
  rcases h69 (σ / 2) (β / 5) (by linarith only [hσ_0]) (by linarith only [hσ_4])
    (by linarith only [hβ_0]) (by linarith only [hβ_4]) with
    ⟨r0_c1, n0_c1, hr0_c1, hn0_c1, h69_1⟩
  rcases h69 (1 / 7000) (β / 5) (by norm_num) (by norm_num)
    (by linarith only [hβ_0]) (by linarith only [hβ_4]) with
    ⟨r0_c2, n0_c2, hr0_c2, hn0_c2, h69_2⟩
  rcases h69 (σ / 4) (β / 5) (by linarith only [hσ_0]) (by linarith only [hσ_4])
    (by linarith only [hβ_0]) (by linarith only [hβ_4]) with
    ⟨r0_c3, n0_c3, hr0_c3, hn0_c3, h69_3⟩
  rcases h69 σ (β / 5) hσ_0 (by linarith only [hσ_4])
    (by linarith only [hβ_0]) (by linarith only [hβ_4]) with
    ⟨r0_c4, n0_c4, hr0_c4, hn0_c4, h69_4⟩
  let r0_prop68 : ℕ := Nat.ceil (100000 / (β ^ 2 * δ)) + 1
  let r00 : ℕ := max (max (max r00_610 (2 * r0_grid)) (max r0_c1 r0_c2))
    (max (max r0_c3 r0_c4) (max (r1 + 1) r0_prop68))
  refine ⟨r00, le_trans (by omega : 1 ≤ r1 + 1)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
    fun r0 hr0_le => ?_⟩
  have hr0_610 : r00_610 ≤ r0 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hr0_le
  have hr0_gr : 2 * r0_grid ≤ r0 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hr0_le
  have hr0_1 : r0_c1 ≤ r0 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hr0_le
  have hr0_2 : r0_c2 ≤ r0 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hr0_le
  have hr0_3 : r0_c3 ≤ r0 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hr0_le
  have hr0_4 : r0_c4 ≤ r0 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hr0_le
  have hr0_gt_r1 : r1 + 1 ≤ r0 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hr0_le
  have hr0_p68 : r0_prop68 ≤ r0 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hr0_le
  have hr0_ge1 : 1 ≤ r0 := by omega
  have hr0_prop68_ineq : 2 / ((β / 5) ^ 2 * (r0 : ℝ)) ≤ δ / 2000 := by
    have h1 : 100000 / (β ^ 2 * δ) ≤ (r0 : ℝ) := by
      have hc : 100000 / (β ^ 2 * δ) ≤ (Nat.ceil (100000 / (β ^ 2 * δ)) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (100000 / (β ^ 2 * δ)) : ℝ) ≤ (r0 : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (100000 / (β ^ 2 * δ)) ≤ r0)
      exact le_trans hc hle
    have hpos : 0 < β ^ 2 * δ := by positivity
    have h2 : 100000 ≤ (r0 : ℝ) * (β ^ 2 * δ) := (div_le_iff₀ hpos).mp h1
    have hden_pos : 0 < (β / 5) ^ 2 * (r0 : ℝ) := by
      have hr0_pos : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast (by omega : 0 < r0)
      positivity
    rw [div_le_iff₀ hden_pos]
    have hring : δ / 2000 * ((β / 5) ^ 2 * (r0 : ℝ)) = (r0 : ℝ) * (β ^ 2 * δ) / 50000 := by ring
    linarith only [hring, h2]
  -- Collect n0 thresholds
  rcases h610_r1 r0 hr0_610 with ⟨n0_610, hn0_610, h610_r0⟩
  let n0_alg1 : ℕ := max (Nat.ceil (256 / (β ^ 2 * σ)) + 1)
    (Nat.ceil ((4 * (r0 : ℝ) + 4) / (β * γ1)) + 1)
  let n0_alg2 : ℕ := max (Nat.ceil (42000 / (σ * δ * γ2)) + 1)
    (Nat.ceil ((4 / δ) ^ 2) + 1)
  let n0_alg3 : ℕ := max (Nat.ceil ((2 * (r0 : ℝ) / ((1 - δ) * γ2 ^ 10)) ^ 2) + 1)
    (Nat.ceil ((4 / σ) ^ 2) + 1)
  let n0_tools1 : ℕ := max (max n0_610 n0_51) (max n0_grid n0_c1)
  let n0_tools2 : ℕ := max (max n0_c2 n0_c3) (max n0_c4 n0_c5)
  let n0 : ℕ := max (max n0_tools1 n0_tools2) (max (max n0_alg1 n0_alg2) (max n0_alg3 2))
  refine ⟨n0, le_trans (by norm_num : 1 ≤ 2)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
    fun n hn_le => ?_⟩
  let p : EFLParams := ⟨r0, r1, ξ, β, κ, γ1, ε1, ρ1, σ, δ, γ2, ρ2, ε2⟩
  intro V _ _ hnV H hH hH_size
  have hn_610 : n0_610 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hn_le
  have hn_51 : n0_51 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hn_le
  have hn_grid : n0_grid ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hn_le
  have hn_c1 : n0_c1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hn_le
  have hn_c2 : n0_c2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hn_le
  have hn_c3 : n0_c3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hn_le
  have hn_c4 : n0_c4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hn_le
  have hn_c5 : n0_c5 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hn_le
  have hn_a1 : n0_alg1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn_le
  have hn_a2 : n0_alg2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn_le
  have hn_a3 : n0_alg3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_le
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Derive algebraic consequences of n ≥ n0
  have hn_βσ : 256 / (β ^ 2 * σ) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (256 / (β ^ 2 * σ)) ≤ n := le_trans (by omega) (le_trans (le_max_left _ _) hn_a1)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hn_8β : 8 / β ≤ (n : ℝ) := by
    have : 8 / β ≤ 256 / (β ^ 2 * σ) := by
      rw [div_le_div_iff₀ hβ_0 (by positivity)]
      have hβσ : β * σ ≤ 1 := by nlinarith only [hβ_0, hβ_4, hσ_0, hσ_4]
      nlinarith only [hβ_0, hβσ]
    exact le_trans this hn_βσ
  have hn_r0_βγ : (4 * (r0 : ℝ) + 4) / (β * γ1) ≤ (n : ℝ) := by
    have h1 : Nat.ceil ((4 * (r0 : ℝ) + 4) / (β * γ1)) ≤ n :=
      le_trans (by omega) (le_trans (le_max_right _ _) hn_a1)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hr0_n : (r0 : ℝ) ≤ γ1 * (n : ℝ) := by
    have h1 : 4 * (r0 : ℝ) + 4 ≤ (n : ℝ) * (β * γ1) := (div_le_iff₀ (by positivity)).mp hn_r0_βγ
    have h2 : (n : ℝ) * (β * γ1) ≤ (n : ℝ) * γ1 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hβ_4, hγ1_0]) hn_pos.le
    linarith only [h1, h2]
  have hr0_huge : (r0 : ℝ) < β * (n : ℝ) / 4 := by
    have h1 : 4 * (r0 : ℝ) + 4 ≤ (n : ℝ) * (β * γ1) := (div_le_iff₀ (by positivity)).mp hn_r0_βγ
    have h2 : (n : ℝ) * (β * γ1) ≤ (n : ℝ) * β :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hβ_0, hγ1_1]) hn_pos.le
    linarith only [h1, h2]
  have hn_42k_all : 42000 / (σ * δ * γ2) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (42000 / (σ * δ * γ2)) ≤ n :=
      le_trans (by omega) (le_trans (le_max_left _ _) hn_a2)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hn_margin : 42000 ≤ σ * (n : ℝ) := by
    have h1 : 42000 ≤ (n : ℝ) * (σ * δ * γ2) := (div_le_iff₀ (by positivity)).mp hn_42k_all
    have h2 : δ * γ2 ≤ 1 := by nlinarith only [hδ_0, hδ_1, hγ2_0, hγ2_1]
    have h3 : (n : ℝ) * (σ * δ * γ2) = (σ * (n : ℝ)) * (δ * γ2) := by ring
    have h4 : (σ * (n : ℝ)) * (δ * γ2) ≤ σ * (n : ℝ) :=
      mul_le_of_le_one_right (mul_nonneg hσ_0.le hn_pos.le) h2
    linarith only [h1, h3, h4]
  have hn_γ2 : 6 / γ2 ≤ (n : ℝ) := by
    have h1 : 42000 ≤ (n : ℝ) * (σ * δ * γ2) := (div_le_iff₀ (by positivity)).mp hn_42k_all
    rw [div_le_iff₀ hγ2_0]
    have h2 : σ * δ ≤ 1 := by nlinarith only [hσ_0, hσ_4, hδ_0, hδ_1]
    have h3 : (n : ℝ) * (σ * δ * γ2) = ((n : ℝ) * γ2) * (σ * δ) := by ring
    have h4 : ((n : ℝ) * γ2) * (σ * δ) ≤ (n : ℝ) * γ2 :=
      mul_le_of_le_one_right (mul_nonneg hn_pos.le hγ2_0.le) h2
    linarith only [h1, h3, h4]
  have hn_δ : (4 / δ) ^ 2 ≤ (n : ℝ) := by
    have h1 : Nat.ceil ((4 / δ) ^ 2) ≤ n :=
      le_trans (by omega) (le_trans (le_max_right _ _) hn_a2)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hn_r0_r2 : 2 * (r0 : ℝ) / γ2 ^ 10 ≤ (1 - δ) * Real.sqrt (n : ℝ) := by
    have h1 : Nat.ceil ((2 * (r0 : ℝ) / ((1 - δ) * γ2 ^ 10)) ^ 2) ≤ n :=
      le_trans (by omega) (le_trans (le_max_left _ _) hn_a3)
    have h2 : (2 * (r0 : ℝ) / ((1 - δ) * γ2 ^ 10)) ^ 2 ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h1δ_pos : 0 < 1 - δ := by linarith only [hδ_1]
    have h3 : 2 * (r0 : ℝ) / ((1 - δ) * γ2 ^ 10) ≤ Real.sqrt (n : ℝ) :=
      (Real.le_sqrt (by positivity) hn_pos.le).mpr h2
    have h4 : 2 * (r0 : ℝ) / γ2 ^ 10 = (2 * (r0 : ℝ) / ((1 - δ) * γ2 ^ 10)) * (1 - δ) := by
      have h1δ : (1 - δ) ≠ 0 := by linarith only [hδ_1]
      field_simp [h1δ, (pow_pos hγ2_0 10).ne']
      ring
    rw [h4]
    nlinarith only [h3, h1δ_pos]
  have hn_sq_σ : 4 / σ ≤ Real.sqrt (n : ℝ) := by
    have h1 : Nat.ceil ((4 / σ) ^ 2) ≤ n :=
      le_trans (by omega) (le_trans (le_max_right _ _) hn_a3)
    have h2 : (4 / σ) ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    exact (Real.le_sqrt (by positivity) hn_pos.le).mpr h2
  -- Huge edge set and its cardinality bound
  set Hhuge := H.filter (fun e => IsHuge p n e)
  have hHhuge_card : (Hhuge.card : ℝ) ≤ σ * (n : ℝ) / 8 := by
    have hb := huge_card_bound hnV hβ_0 hn_8β hH
    have h1 : 256 ≤ (n : ℝ) * (β ^ 2 * σ) := (div_le_iff₀ (by positivity)).mp hn_βσ
    have h2 : 32 / β ^ 2 ≤ σ * (n : ℝ) / 8 := by
      rw [div_le_iff₀ (sq_pos_of_pos hβ_0)]
      have hring : σ * (n : ℝ) / 8 * β ^ 2 = (n : ℝ) * (β ^ 2 * σ) / 8 := by ring
      linarith only [hring, h1]
    exact le_trans hb h2
  have hHhuge_card_γ2 : (Hhuge.card : ℝ) ≤ (γ2 / 6) * (n : ℝ) := by
    have hγ2_20 : γ2 ^ 20 ≤ γ2 := by
      calc γ2 ^ 20 = γ2 * γ2 ^ 19 := by ring
      _ ≤ γ2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hγ2_0.le hγ2_1) hγ2_0.le
      _ = γ2 := mul_one γ2
    have hσ_le_γ2 : σ ≤ γ2 := by linarith only [hσ_δ, hδ_γ2, hγ2_20, hδ_0]
    nlinarith only [hHhuge_card, hσ_le_γ2, hn_pos]
  -- Medium edges and Proposition 6.10 colouring
  set Hmed := H.filter (fun e => e.card ≤ r0)
  have hHmed_lin : IsLinearHypergraph Hmed := isLinearHypergraph_subset hH (Finset.filter_subset _ _)
  have hHmed_size : ∀ e ∈ Hmed, r1 ≤ e.card ∧ e.card ≤ r0 := fun e he =>
    ⟨le_of_lt (hH_size e (Finset.mem_filter.mp he).1), (Finset.mem_filter.mp he).2⟩
  rcases h610_r0 n hn_610 hnV Hmed hHmed_lin hHmed_size with
    ⟨mmed, hmmed, φmed, hφmed_prop, hφmed_ab⟩
  -- Specialise Proposition 6.9 instances to the current V, n, r0, r1
  have h69_c1_inst : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
      (∀ e ∈ S, r0 ≤ e.card) →
      ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn S rho →
      ∀ lists : {e // e ∈ S} → Finset ℕ,
        (∀ e : {e // e ∈ S}, (dPre S rho e.1 : ℝ) + (σ / 2) * (n : ℝ) ≤ ((lists e).card : ℝ)) →
        ∃ φ : {e // e ∈ S} → ℕ,
          IsProperColouringGen S φ ∧ IsAlphaBoundedGen (β / 5) n S φ ∧
          ∀ e : {e // e ∈ S}, φ e ∈ lists e :=
    fun S hS hSz rho hrho lists hl => h69_1 n hn_c1 r0 hr0_1 hnV S hS hSz rho hrho lists hl
  -- First application of Lemma 6.2 to H' = H \ Hhuge
  set H' := H \ Hhuge
  have hH'_sub : H' ⊆ H := Finset.sdiff_subset
  have hH'_lin : IsLinearHypergraph H' := isLinearHypergraph_subset hH hH'_sub
  have hH'_size : ∀ e ∈ H', r1 ≤ e.card := fun e he => le_of_lt (hH_size e (hH'_sub he))
  have hdisj_Hh_H' : Disjoint Hhuge H' := disjoint_sdiff_self_right
  have hpart_H_Hh_H' : H = Hhuge ∪ H' := by
    ext e; simp only [H', Hhuge, Finset.mem_union, Finset.mem_sdiff]
    by_cases h : e ∈ H.filter (fun e => IsHuge p n e)
    · exact ⟨fun _ => Or.inl h, fun _ => (Finset.mem_filter.mp h).1⟩
    · simp [h]
  rcases h62_1 r1 hr1_1 H' hH'_lin hH'_size with ⟨ord1, hord1, hcase1_62⟩
  rcases hcase1_62 with h62_1a | ⟨W1, hW1_sub', hW1_ne, hW1_ratio, hW1_vol', eStar1, heStar1_W1,
      heStar1_last, hO1_1, hO2_1⟩
  · -- Subcase A: ord1 satisfies (6.2:a) -> Case 1 directly!
    rcases exists_linearOrderOn Hhuge with ⟨ordH, hordH⟩
    let ordAll := orderConcat Hhuge ordH ord1
    have hordAll : IsLinearOrderOn H ordAll := by
      rw [hpart_H_Hh_H']; exact isLinearOrderOn_concat hordH hord1
    have hdpre_all : ∀ e ∈ H, (dPre H ordAll e : ℝ) ≤ (1 - 2 * σ) * (n : ℝ) := by
      intro e he
      rw [hpart_H_Hh_H']
      by_cases heH : e ∈ Hhuge
      · rw [dPre_concat_left heH]
        have h1 : (dPre Hhuge ordH e : ℝ) ≤ (Hhuge.card : ℝ) :=
          Nat.cast_le.mpr (dPre_le_card Hhuge ordH e)
        nlinarith only [h1, hHhuge_card, hσ_4, hn_pos]
      · have he' : e ∈ H' := (Finset.mem_union.mp (hpart_H_Hh_H' ▸ he)).resolve_left heH
        rw [dPre_concat_right hdisj_Hh_H' he']
        push_cast
        have h1 : ((edgeNB Hhuge e).card : ℝ) ≤ (Hhuge.card : ℝ) :=
          Nat.cast_le.mpr (edgeNB_le_card Hhuge e)
        have h2 := h62_1a e he'
        rw [hnV] at h2
        dsimp [τ1] at h2
        nlinarith only [h1, h2, hHhuge_card_γ2, hγ2_100, hσ_4, hn_pos]
    rcases case1_typeA (p := p) hH hσ_0 hσ_4 hγ1_0 hγ1_σ hβ_0 hr0_n hr0_huge (by linarith only [hn_margin])
      hmmed hφmed_prop hφmed_ab h69_c1_inst ordAll hordAll hdpre_all with ⟨φ, hφA⟩
    exact ⟨φ, Or.inl hφA⟩
  · -- Subcase B: ord1 satisfies (6.2:b)
    rw [hnV] at hW1_vol' hO1_1
    classical
    let Hgood1 := H'.filter (fun e => ord1 eStar1 e ∧ e ≠ eStar1)
    let Hleft1 := H' \ Hgood1
    let r2 : ℕ := eStar1.card
    have hHg1_sub' : Hgood1 ⊆ H' := Finset.filter_subset _ _
    have hHl1_sub' : Hleft1 ⊆ H' := Finset.sdiff_subset
    have hdisj_L1_G1 : Disjoint Hleft1 Hgood1 := disjoint_sdiff_self_left
    have hpart_H'_L1_G1 : H' = Hleft1 ∪ Hgood1 := by
      ext e; simp only [Hleft1, Finset.mem_union, Finset.mem_sdiff]
      by_cases h : e ∈ Hgood1
      · exact ⟨fun _ => Or.inr h, fun _ => hHg1_sub' h⟩
      · simp [h]
    have hL1_prec_G1 : ∀ a ∈ Hleft1, ∀ b ∈ Hgood1, ord1 a b := by
      intro a ha b hb
      have ha' : a ∈ H' := hHl1_sub' ha
      have ha_not : a ∉ Hgood1 := (Finset.mem_sdiff.mp ha).2
      have hb' : b ∈ H' := hHg1_sub' hb
      have hb_gt : ord1 eStar1 b ∧ b ≠ eStar1 := (Finset.mem_filter.mp hb).2
      by_cases hae : a = eStar1
      · exact hae ▸ hb_gt.1
      · rcases hord1.2.2 a ha' eStar1 (hW1_sub' heStar1_W1) hae with ha_lt | he_lt
        · exact hord1.2.1 a ha' eStar1 (hW1_sub' heStar1_W1) b hb' ha_lt hb_gt.1
        · exact absurd (Finset.mem_filter.mpr ⟨ha', he_lt, hae⟩) ha_not
    have hL1_min : ∀ e ∈ Hleft1, r2 ≤ e.card := by
      intro e he
      have he' : e ∈ H' := hHl1_sub' he
      have he_not : e ∉ Hgood1 := (Finset.mem_sdiff.mp he).2
      by_cases hee : e = eStar1
      · simp [r2, hee]
      · rcases hord1.2.2 e he' eStar1 (hW1_sub' heStar1_W1) hee with hlt | hgt
        · exact hO2_1 eStar1 (hW1_sub' heStar1_W1) e he' (Or.inr hlt) (Or.inl rfl)
        · exact absurd (Finset.mem_filter.mpr ⟨he', hgt, hee⟩) he_not
    -- Second application of Lemma 6.2 to Hleft1 with τ = 3σ, K = 1
    have hL1_sub_H : Hleft1 ⊆ H := Finset.Subset.trans hHl1_sub' hH'_sub
    have hL1_lin : IsLinearHypergraph Hleft1 := isLinearHypergraph_subset hH hL1_sub_H
    have hL1_r1 : ∀ e ∈ Hleft1, r1 ≤ e.card := fun e he => le_of_lt (hH_size e (hL1_sub_H he))
    rcases h62_2 r1 hr1_2 Hleft1 hL1_lin hL1_r1 with ⟨ord2, hord2, hcase2_62⟩
    rcases hcase2_62 with h62_2a | ⟨W2_raw, hW2r_sub, hW2r_ne, hW2r_ratio, hW2r_vol, eStar2,
        heStar2_W2r, heStar2_last, hO1_2, hO2_2⟩
    · -- Case 1: ord2 satisfies (6.2:a)
      rcases exists_linearOrderOn Hhuge with ⟨ordH, hordH⟩
      have hdisj_Hh_L1 : Disjoint Hhuge Hleft1 :=
        Finset.disjoint_of_subset_right hHl1_sub' hdisj_Hh_H'
      have hdisj_HhL1_G1 : Disjoint (Hhuge ∪ Hleft1) Hgood1 :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_of_subset_right hHg1_sub' hdisj_Hh_H', hdisj_L1_G1⟩
      have hpart_all : H = (Hhuge ∪ Hleft1) ∪ Hgood1 := by
        rw [hpart_H_Hh_H', hpart_H'_L1_G1, Finset.union_assoc]
      let ordHL1 := orderConcat Hhuge ordH ord2
      have hordHL1 : IsLinearOrderOn (Hhuge ∪ Hleft1) ordHL1 :=
        isLinearOrderOn_concat hordH hord2
      let ordG1 : IsLinearOrderOn Hgood1 ord1 := isLinearOrderOn_subset hord1 hHg1_sub'
      let ordAll := orderConcat (Hhuge ∪ Hleft1) ordHL1 ord1
      have hordAll : IsLinearOrderOn H ordAll := by
        rw [hpart_all]; exact isLinearOrderOn_concat hordHL1 ordG1
      have hdpre_all : ∀ e ∈ H, (dPre H ordAll e : ℝ) ≤ (1 - 2 * σ) * (n : ℝ) := by
        intro e he
        rw [hpart_all]
        by_cases heHL : e ∈ Hhuge ∪ Hleft1
        · rw [dPre_concat_left heHL]
          by_cases heH : e ∈ Hhuge
          · rw [dPre_concat_left heH]
            have h1 : (dPre Hhuge ordH e : ℝ) ≤ (Hhuge.card : ℝ) :=
              Nat.cast_le.mpr (dPre_le_card Hhuge ordH e)
            nlinarith only [h1, hHhuge_card, hσ_4, hn_pos]
          · have heL1 : e ∈ Hleft1 := (Finset.mem_union.mp heHL).resolve_left heH
            rw [dPre_concat_right hdisj_Hh_L1 heL1]
            push_cast
            have h1 : ((edgeNB Hhuge e).card : ℝ) ≤ (Hhuge.card : ℝ) :=
              Nat.cast_le.mpr (edgeNB_le_card Hhuge e)
            have h2 := h62_2a e heL1
            rw [hnV] at h2
            nlinarith only [h1, h2, hHhuge_card, hσ_0, hn_pos]
        · have heG1 : e ∈ Hgood1 := (Finset.mem_union.mp (hpart_all ▸ he)).resolve_left heHL
          rw [dPre_concat_right hdisj_HhL1_G1 heG1]
          rw [edgeNB_union]
          have hu : ((edgeNB Hhuge e ∪ edgeNB Hleft1 e).card : ℝ) ≤
              ((edgeNB Hhuge e).card : ℝ) + ((edgeNB Hleft1 e).card : ℝ) := by
            exact_mod_cast Finset.card_union_le _ _
          have h1 : ((edgeNB Hhuge e).card : ℝ) ≤ (Hhuge.card : ℝ) :=
            Nat.cast_le.mpr (edgeNB_le_card Hhuge e)
          have hsplit := dPre_split_preceding hpart_H'_L1_G1 hdisj_L1_G1 hL1_prec_G1 heG1
          have hsplitR : ((edgeNB Hleft1 e).card : ℝ) + (dPre Hgood1 ord1 e : ℝ) =
              (dPre H' ord1 e : ℝ) := by exact_mod_cast hsplit
          have hG1_bnd := hO1_1 e (hHg1_sub' heG1) (Finset.mem_filter.mp heG1).2.1
            (Finset.mem_filter.mp heG1).2.2
          dsimp [τ1] at hG1_bnd
          push_cast
          nlinarith only [hu, h1, hsplitR, hG1_bnd, hHhuge_card_γ2, hγ2_100, hσ_4, hn_pos]
      rcases case1_typeA (p := p) hH hσ_0 hσ_4 hγ1_0 hγ1_σ hβ_0 hr0_n hr0_huge (by linarith only [hn_margin])
        hmmed hφmed_prop hφmed_ab h69_c1_inst ordAll hordAll hdpre_all with ⟨φ, hφA⟩
      exact ⟨φ, Or.inl hφA⟩
    · -- Case 2: Both ord1 and ord2 satisfy (6.2:b)
      rw [hnV] at hW2r_vol hO1_2
      let Hgood2 := Hleft1.filter (fun e => ord2 eStar2 e ∧ e ≠ eStar2)
      let Hleft2_nonhuge := Hleft1 \ Hgood2
      let Hleft2 := Hleft2_nonhuge ∪ Hhuge
      let r3 : ℕ := eStar2.card
      have hHg2_sub_L1 : Hgood2 ⊆ Hleft1 := Finset.filter_subset _ _
      have hHl2nh_sub_L1 : Hleft2_nonhuge ⊆ Hleft1 := Finset.sdiff_subset
      have hdisj_L2nh_G2 : Disjoint Hleft2_nonhuge Hgood2 := disjoint_sdiff_self_left
      have hpart_L1 : Hleft1 = Hleft2_nonhuge ∪ Hgood2 := by
        ext e; simp only [Hleft2_nonhuge, Finset.mem_union, Finset.mem_sdiff]
        by_cases h : e ∈ Hgood2
        · exact ⟨fun _ => Or.inr h, fun _ => hHg2_sub_L1 h⟩
        · simp [h]
      have hdisj_L2nh_Hh : Disjoint Hleft2_nonhuge Hhuge :=
        Finset.disjoint_of_subset_left (Finset.Subset.trans hHl2nh_sub_L1 hHl1_sub') hdisj_Hh_H'.symm
      have hdisj_L2_G2 : Disjoint Hleft2 Hgood2 :=
        Finset.disjoint_union_left.mpr
          ⟨hdisj_L2nh_G2, Finset.disjoint_of_subset_right
            (Finset.Subset.trans hHg2_sub_L1 hHl1_sub') hdisj_Hh_H'⟩
      have hdisj_L2G2_G1 : Disjoint (Hleft2 ∪ Hgood2) Hgood1 := by
        refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.disjoint_of_subset_left hHl2nh_sub_L1 hdisj_L1_G1
        · exact Finset.disjoint_of_subset_right hHg1_sub' hdisj_Hh_H'
        · exact Finset.disjoint_of_subset_left hHg2_sub_L1 hdisj_L1_G1
      have hpart_H_3 : H = (Hleft2 ∪ Hgood2) ∪ Hgood1 := by
        rw [hpart_H_Hh_H', hpart_H'_L1_G1, hpart_L1]
        ext e; simp only [Hleft2, Finset.mem_union]; tauto
      have hL2nh_prec_G2 : ∀ a ∈ Hleft2_nonhuge, ∀ b ∈ Hgood2, ord2 a b := by
        intro a ha b hb
        have ha1 : a ∈ Hleft1 := hHl2nh_sub_L1 ha
        have ha_not : a ∉ Hgood2 := (Finset.mem_sdiff.mp ha).2
        have hb1 : b ∈ Hleft1 := hHg2_sub_L1 hb
        have hb_gt : ord2 eStar2 b ∧ b ≠ eStar2 := (Finset.mem_filter.mp hb).2
        by_cases hae : a = eStar2
        · exact hae ▸ hb_gt.1
        · rcases hord2.2.2 a ha1 eStar2 (hW2r_sub heStar2_W2r) hae with ha_lt | he_lt
          · exact hord2.2.1 a ha1 eStar2 (hW2r_sub heStar2_W2r) b hb1 ha_lt hb_gt.1
          · exact absurd (Finset.mem_filter.mpr ⟨ha1, he_lt, hae⟩) ha_not
      have hL2nh_min : ∀ e ∈ Hleft2_nonhuge, r3 ≤ e.card := by
        intro e he
        have he1 : e ∈ Hleft1 := hHl2nh_sub_L1 he
        have he_not : e ∉ Hgood2 := (Finset.mem_sdiff.mp he).2
        by_cases hee : e = eStar2
        · simp [r3, hee]
        · rcases hord2.2.2 e he1 eStar2 (hW2r_sub heStar2_W2r) hee with hlt | hgt
          · exact hO2_2 eStar2 (hW2r_sub heStar2_W2r) e he1 (Or.inr hlt) (Or.inl rfl)
          · exact absurd (Finset.mem_filter.mpr ⟨he1, hgt, hee⟩) he_not
      have hr3_ge2 : 2 ≤ r3 := le_trans hr1_ge2 (hL1_r1 eStar2 (hW2r_sub heStar2_W2r))
      -- Enlarge W2_raw to the interval W2 = [fStar, eStar2] in ord2
      rcases exists_min_in_linearOrder hord2 hW2r_sub hW2r_ne with ⟨fStar, hfStar_W2r, hfStar_min⟩
      let W2 := Hleft1.filter (fun e => (e = fStar ∨ ord2 fStar e) ∧ (e = eStar2 ∨ ord2 e eStar2))
      let H3_nonhuge := Hleft2_nonhuge \ W2
      let H3 := H3_nonhuge ∪ Hhuge
      have hW2r_sub_W2 : W2_raw ⊆ W2 := fun e he =>
        Finset.mem_filter.mpr ⟨hW2r_sub he, hfStar_min e he, heStar2_last e he⟩
      have hW2_sub_L2nh : W2 ⊆ Hleft2_nonhuge := by
        intro e he
        have he1 : e ∈ Hleft1 := (Finset.mem_filter.mp he).1
        have he_le : e = eStar2 ∨ ord2 e eStar2 := (Finset.mem_filter.mp he).2.2
        refine Finset.mem_sdiff.mpr ⟨he1, fun heG2 => ?_⟩
        have he_gt := (Finset.mem_filter.mp heG2).2
        rcases he_le with rfl | hlt
        · exact he_gt.2 rfl
        · exact hord2.1 e he1 (hord2.2.1 e he1 eStar2 (hW2r_sub heStar2_W2r) e he1 hlt he_gt.1)
      have hW2_sub_L2 : W2 ⊆ Hleft2 := Finset.Subset.trans hW2_sub_L2nh Finset.subset_union_left
      have hH3_sub_L2 : H3 ⊆ Hleft2 := Finset.union_subset_union_left Finset.sdiff_subset
      have hL2_sub_H : Hleft2 ⊆ H := Finset.union_subset
        (Finset.Subset.trans hHl2nh_sub_L1 hL1_sub_H) (Finset.filter_subset _ _)
      have hW2_sub_H : W2 ⊆ H := Finset.Subset.trans hW2_sub_L2 hL2_sub_H
      have hH3_sub_H : H3 ⊆ H := Finset.Subset.trans hH3_sub_L2 hL2_sub_H
      have hdisj_W2_H3 : Disjoint W2 H3 := by
        refine Finset.disjoint_union_right.mpr ⟨disjoint_sdiff_self_right, ?_⟩
        exact Finset.disjoint_of_subset_left hW2_sub_L2nh hdisj_L2nh_Hh
      have hpart_L2 : Hleft2 = W2 ∪ H3 := by
        ext e; simp only [Hleft2, H3, H3_nonhuge, Finset.mem_union, Finset.mem_sdiff]
        by_cases h : e ∈ W2
        · exact ⟨fun _ => Or.inl h, fun _ => Or.inl (hW2_sub_L2nh h)⟩
        · simp [h]
      have hW2_vol : 1 - δ ^ 3 ≤ volume n W2 :=
        le_trans hW22_bound (le_trans hW2r_vol (volume_mono n hW2r_sub_W2))
      have hW2_range : ∀ e ∈ W2, (r3 : ℝ) ≤ (e.card : ℝ) ∧ (e.card : ℝ) ≤ (1 + 4 * x) * (r3 : ℝ) := by
        intro e he
        have he1 : e ∈ Hleft1 := (Finset.mem_filter.mp he).1
        have ⟨hge_f, hle_e⟩ := (Finset.mem_filter.mp he).2
        have hmin_e : r3 ≤ e.card := hL2nh_min e (hW2_sub_L2nh he)
        have hmax_e : e.card ≤ fStar.card := hO2_2 e he1 fStar (hW2r_sub hfStar_W2r) (hge_f.imp Eq.symm id) hle_e
        have hf_ratio := hW2r_ratio fStar hfStar_W2r eStar2 heStar2_W2r
        refine ⟨by exact_mod_cast hmin_e, ?_⟩
        have h1 : (e.card : ℝ) ≤ (fStar.card : ℝ) := by exact_mod_cast hmax_e
        have h2 : (1 + 3 * fourthRoot (3 * σ) * 1 ^ 4) * (r3 : ℝ) ≤ (1 + 4 * x) * (r3 : ℝ) := by
          have hr3_nn : (0 : ℝ) ≤ (r3 : ℝ) := Nat.cast_nonneg r3
          nlinarith only [h3fr, hr3_nn]
        exact le_trans h1 (le_trans hf_ratio h2)
      -- Check if r3 > √n / (1 - 4σ) (violation of (6.12)) -> reduce to Case 1!
      by_cases h612 : (r3 : ℝ) ≤ Real.sqrt (n : ℝ) / (1 - 4 * σ)
      · -- (6.12) holds! Note Hhuge edges have size ≥ β n / 4 ≥ √n / (1 - 4σ) ≥ r3!
        have hHhuge_ge_r3 : ∀ e ∈ Hhuge, r3 ≤ e.card := by
          intro e he
          have hh : β * (n : ℝ) / 4 ≤ (e.card : ℝ) := (Finset.mem_filter.mp he).2
          have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
          have hβsq : 8 / β ≤ Real.sqrt (n : ℝ) := by
            have h1 : (8 / β) ^ 2 ≤ (n : ℝ) := by
              have : (8 / β) ^ 2 ≤ 256 / (β ^ 2 * σ) := by
                have h64 : (8 / β) ^ 2 = 64 / β ^ 2 := by ring
                rw [h64, div_le_div_iff₀ (sq_pos_of_pos hβ_0) (by positivity)]
                have hβ2_pos : 0 < β ^ 2 := sq_pos_of_pos hβ_0
                nlinarith only [hσ_4, hβ2_pos]
              exact le_trans this hn_βσ
            exact (Real.le_sqrt (by positivity) hn_pos.le).mpr h1
          have hr3_le_βn : (r3 : ℝ) ≤ β * (n : ℝ) / 4 := by
            have h1 : 8 ≤ β * Real.sqrt (n : ℝ) := by
              have hdiv := (div_le_iff₀ hβ_0).mp hβsq; linarith only [hdiv]
            have h2 : Real.sqrt (n : ℝ) / (1 - 4 * σ) ≤ 2 * Real.sqrt (n : ℝ) := by
              rw [div_le_iff₀ (by linarith only [hσ_1m])]; nlinarith only [hσ_1m, hsq_pos]
            have h3 : 2 * Real.sqrt (n : ℝ) ≤ β * (n : ℝ) / 4 := by
              have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
                Real.mul_self_sqrt hn_pos.le
              have hmul := mul_le_mul_of_nonneg_right h1 hsq_pos.le
              have hassoc : β * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = β * (n : ℝ) := by
                rw [mul_assoc, hsq_n]
              linarith only [hmul, hassoc]
            linarith only [h612, h2, h3]
          have : (r3 : ℝ) ≤ (e.card : ℝ) := le_trans hr3_le_βn hh
          exact_mod_cast this
        have hL2_min : ∀ e ∈ Hleft2, r3 ≤ e.card := by
          intro e he
          rcases Finset.mem_union.mp he with h1 | h2
          · exact hL2nh_min e h1
          · exact hHhuge_ge_r3 e h2
        -- Third application of Lemma 6.2 to H3 -> must satisfy (6.2:a)!
        have hH3_lin : IsLinearHypergraph H3 := isLinearHypergraph_subset hH hH3_sub_H
        have hH3_r1 : ∀ e ∈ H3, r1 ≤ e.card := fun e he => le_of_lt (hH_size e (hH3_sub_H he))
        rcases h62_3 r1 hr1_3 H3 hH3_lin hH3_r1 with ⟨ord3, hord3, hcase3_62⟩
        have hdpre_H3 : ∀ e ∈ H3, (dPre H3 ord3 e : ℝ) ≤ (n : ℝ) / 2000 := by
          rcases hcase3_62 with h3a | ⟨W3, hW3_sub, _, _, hW3_v, _⟩
          · intro e he
            have h3e := h3a e he
            rw [hnV] at h3e
            dsimp [τ3] at h3e
            linarith only [h3e]
          · exfalso
            rw [hnV] at hW3_v
            have hdisj_W2_W3 : Disjoint W2 W3 := Finset.disjoint_of_subset_right hW3_sub hdisj_W2_H3
            have hsum := volume_add_le_one_of_disjoint hnV hn2 hH hW2_sub_H
              (Finset.Subset.trans hW3_sub hH3_sub_H) hdisj_W2_W3
            linarith only [hsum, hW2_vol, hW3_v, hW3_vol]
        -- Common dPre bounds for Hgood2 and Hgood1
        have hdpre_G2 : ∀ e ∈ Hgood2,
            ((edgeNB Hleft2 e).card : ℝ) + (dPre Hgood2 ord2 e : ℝ) ≤ (1 - 2 * σ) * (n : ℝ) := by
          intro e he
          have hu : ((edgeNB Hleft2 e).card : ℝ) ≤
              ((edgeNB Hleft2_nonhuge e).card : ℝ) + ((edgeNB Hhuge e).card : ℝ) := by
            rw [show Hleft2 = Hleft2_nonhuge ∪ Hhuge from rfl, edgeNB_union]
            exact_mod_cast Finset.card_union_le _ _
          have h1 : ((edgeNB Hhuge e).card : ℝ) ≤ (Hhuge.card : ℝ) :=
            Nat.cast_le.mpr (edgeNB_le_card Hhuge e)
          have hsplit := dPre_split_preceding hpart_L1 hdisj_L2nh_G2 hL2nh_prec_G2 he
          have hsplitR : ((edgeNB Hleft2_nonhuge e).card : ℝ) + (dPre Hgood2 ord2 e : ℝ) =
              (dPre Hleft1 ord2 e : ℝ) := by exact_mod_cast hsplit
          have hG2_bnd := hO1_2 e (hHg2_sub_L1 he) (Finset.mem_filter.mp he).2.1
            (Finset.mem_filter.mp he).2.2
          nlinarith only [hu, h1, hsplitR, hG2_bnd, hHhuge_card, hσ_0, hn_pos]
        have hdpre_G1 : ∀ e ∈ Hgood1,
            ((edgeNB (Hleft2 ∪ Hgood2) e).card : ℝ) + (dPre Hgood1 ord1 e : ℝ) ≤ (γ2 / 2) * (n : ℝ) := by
          intro e he
          have heq : Hleft2 ∪ Hgood2 = Hleft1 ∪ Hhuge := by
            rw [hpart_L1]; exact Finset.union_right_comm Hleft2_nonhuge Hhuge Hgood2
          rw [heq, edgeNB_union]
          have hu : ((edgeNB Hleft1 e ∪ edgeNB Hhuge e).card : ℝ) ≤
              ((edgeNB Hleft1 e).card : ℝ) + ((edgeNB Hhuge e).card : ℝ) := by
            exact_mod_cast Finset.card_union_le _ _
          have h1 : ((edgeNB Hhuge e).card : ℝ) ≤ (Hhuge.card : ℝ) :=
            Nat.cast_le.mpr (edgeNB_le_card Hhuge e)
          have hsplit := dPre_split_preceding hpart_H'_L1_G1 hdisj_L1_G1 hL1_prec_G1 he
          have hsplitR : ((edgeNB Hleft1 e).card : ℝ) + (dPre Hgood1 ord1 e : ℝ) =
              (dPre H' ord1 e : ℝ) := by exact_mod_cast hsplit
          have hG1_bnd := hO1_1 e (hHg1_sub' he) (Finset.mem_filter.mp he).2.1
            (Finset.mem_filter.mp he).2.2
          dsimp [τ1] at hG1_bnd
          linarith only [hu, h1, hsplitR, hG1_bnd, hHhuge_card_γ2]
        -- Split into Case 2.1 (r3 < (1 - δ) √n) and Case 2.2 (r3 ≥ (1 - δ) √n)
        by_cases hr3_lt : (r3 : ℝ) < (1 - δ) * Real.sqrt (n : ℝ)
        · -- Case 2.1
          have hdisj_G2_G1 : Disjoint Hgood2 Hgood1 :=
            Finset.disjoint_of_subset_left hHg2_sub_L1 hdisj_L1_G1
          have hdisj_L2_G : Disjoint (W2 ∪ H3) (Hgood2 ∪ Hgood1) := by
            rw [← hpart_L2]
            exact Finset.disjoint_union_right.mpr
              ⟨hdisj_L2_G2, Finset.disjoint_of_subset_left Finset.subset_union_left hdisj_L2G2_G1⟩
          have hpart_21 : H = (W2 ∪ H3) ∪ (Hgood2 ∪ Hgood1) := by
            rw [hpart_H_3, hpart_L2, Finset.union_assoc]
          have hHhuge_sub_H3 : Hhuge ⊆ H3 := Finset.subset_union_right
          -- Apply uniform Cor 6.5 grid to W2L = W2.filter (r0 < e.card)
          have hW2_col : ColourIndexAtMost (W2.filter (fun e => r0 < e.card))
              ((1 - 3 * (1 - (r3 : ℝ) / Real.sqrt (n : ℝ)) / 2000) * (n : ℝ)) := by
            by_cases hr3_gr : r0_grid ≤ r3
            · exact hgrid n hn_grid r3 hr3_gr (4 * x) (by positivity) hx_grid hnV
                (W2.filter (fun e => r0 < e.card))
                (isLinearHypergraph_subset hH (Finset.Subset.trans (Finset.filter_subset _ _) hW2_sub_H))
                (fun e he => hW2_range e (Finset.mem_filter.mp he).1) hr3_lt
            · have hW2L_empty : W2.filter (fun e => r0 < e.card) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro e he
                push_neg
                have hle := (hW2_range e he).2
                have hx1 : 4 * x ≤ 1 := by
                  have hfr := fourthRoot_le_of_le_pow_four hσ_0.le (by positivity) hσ_grid
                  have hm : min α0_grid 1 ≤ 1 := min_le_right _ _
                  linarith only [hfr, hm]
                have hr3_lt_g : (r3 : ℝ) < (r0_grid : ℝ) := by exact_mod_cast (by omega : r3 < r0_grid)
                have h2g : 2 * (r0_grid : ℝ) ≤ (r0 : ℝ) := by
                  exact_mod_cast (by omega : 2 * r0_grid ≤ r0)
                have hr3_nn : (0 : ℝ) ≤ (r3 : ℝ) := Nat.cast_nonneg r3
                have : (e.card : ℝ) < (r0 : ℝ) := by nlinarith only [hle, hx1, hr3_lt_g, h2g, hr3_nn]
                exact_mod_cast this.le
              rw [hW2L_empty]
              refine ⟨0, ?_, ⟨(fun e => (Finset.not_mem_empty _ e.2).elim),
                (fun e => (Finset.not_mem_empty _ e.2).elim)⟩⟩
              have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
              have hle1 : 1 - (r3 : ℝ) / Real.sqrt (n : ℝ) ≤ 1 := by
                have hdiv : 0 ≤ (r3 : ℝ) / Real.sqrt (n : ℝ) := div_nonneg (Nat.cast_nonneg _) hsq_pos.le
                linarith only [hdiv]
              nlinarith only [hle1, hn_pos]
          let rG := orderConcat Hgood2 ord2 ord1
          have hrG : IsLinearOrderOn (Hgood2 ∪ Hgood1) rG :=
            isLinearOrderOn_concat (isLinearOrderOn_subset hord2 hHg2_sub_L1)
              (isLinearOrderOn_subset hord1 hHg1_sub')
          have hdpre_G : ∀ e ∈ Hgood2 ∪ Hgood1,
              ((edgeNB (W2 ∪ H3) e).card : ℝ) + (dPre (Hgood2 ∪ Hgood1) rG e : ℝ) ≤
                (1 - 2 * σ) * (n : ℝ) := by
            intro e he
            rw [← hpart_L2]
            by_cases he2 : e ∈ Hgood2
            · rw [dPre_concat_left he2]
              exact hdpre_G2 e he2
            · have he1 : e ∈ Hgood1 := (Finset.mem_union.mp he).resolve_left he2
              rw [dPre_concat_right hdisj_G2_G1 he1]
              have hdisj_nb : Disjoint (edgeNB Hleft2 e) (edgeNB Hgood2 e) :=
                Finset.disjoint_filter_filter hdisj_L2_G2
              have hsum_nb : (edgeNB Hleft2 e).card + (edgeNB Hgood2 e).card =
                  (edgeNB (Hleft2 ∪ Hgood2) e).card := by
                rw [edgeNB_union Hleft2 Hgood2 e, Finset.card_union_of_disjoint hdisj_nb]
              have hsum_nbR : ((edgeNB Hleft2 e).card : ℝ) + ((edgeNB Hgood2 e).card : ℝ) =
                  ((edgeNB (Hleft2 ∪ Hgood2) e).card : ℝ) := by exact_mod_cast hsum_nb
              have h1 := hdpre_G1 e he1
              push_cast
              nlinarith only [hsum_nbR, h1, hγ2_100, hσ_4, hn_pos]
          have h69_c2_inst : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
              (∀ e ∈ S, r0 ≤ e.card) →
              ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn S rho →
              ∀ lists : {e // e ∈ S} → Finset ℕ,
                (∀ e : {e // e ∈ S}, (dPre S rho e.1 : ℝ) + (1 / 7000 : ℝ) * (n : ℝ) ≤ ((lists e).card : ℝ)) →
                ∃ φ : {e // e ∈ S} → ℕ,
                  IsProperColouringGen S φ ∧ IsAlphaBoundedGen (β / 5) n S φ ∧
                  ∀ e : {e // e ∈ S}, φ e ∈ lists e :=
            fun S hS hSz rho hrho lists hl => h69_2 n hn_c2 r0 hr0_2 hnV S hS hSz rho hrho lists hl
          have h69_c3_inst : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
              (∀ e ∈ S, r0 ≤ e.card) →
              ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn S rho →
              ∀ lists : {e // e ∈ S} → Finset ℕ,
                (∀ e : {e // e ∈ S}, (dPre S rho e.1 : ℝ) + (σ / 4) * (n : ℝ) ≤ ((lists e).card : ℝ)) →
                ∃ φ : {e // e ∈ S} → ℕ,
                  IsProperColouringGen S φ ∧ IsAlphaBoundedGen (β / 5) n S φ ∧
                  ∀ e : {e // e ∈ S}, φ e ∈ lists e :=
            fun S hS hSz rho hrho lists hl => h69_3 n hn_c3 r0 hr0_3 hnV S hS hSz rho hrho lists hl
          rcases case21_typeA (p := p) hnV hn2 hH hσ_0 hσ_4 hδ_0 hδ_small hσ_δ hγ1_0 hγ1_σ hβ_0
            hr0_n hr0_huge hr0_prop68_ineq hr0_ge1 hn_margin hHhuge_card hHhuge_sub_H3
            hW2_sub_H hH3_sub_H (Finset.Subset.trans hHg2_sub_L1 hL1_sub_H)
            (Finset.Subset.trans hHg1_sub' hH'_sub)
            hdisj_W2_H3 hdisj_L2_G hdisj_G2_G1 hpart_21 hW2_vol hr3_ge2 hr3_lt
            (fun e he => hL2_min e (hW2_sub_L2 he))
            (fun e he => hL2_min e (hH3_sub_L2 he))
            hW2_col h68 ord3 hord3 hdpre_H3 rG hrG hdpre_G
            hmmed hφmed_prop hφmed_ab h69_c2_inst h69_c3_inst with ⟨φ, hφA⟩
          exact ⟨φ, Or.inl hφA⟩
        · -- Case 2.2: (1 - δ) √n ≤ r3 ≤ √n / (1 - 4σ)
          push_neg at hr3_lt
          have hW1_vol_final : γ2 ^ 20 ≤ volume n W1 := le_trans hW12_bound hW1_vol'
          have hW1_max : ∀ e ∈ W1, (e.card : ℝ) ≤ (r2 : ℝ) / γ2 ^ 10 := by
            intro e he
            have h1 := hW1_ratio e he eStar1 heStar1_W1
            have h2 : (1 + 3 * fourthRoot τ1 * K1 ^ 4) * (r2 : ℝ) ≤ (1 / γ2 ^ 10) * (r2 : ℝ) :=
              mul_le_mul_of_nonneg_right hW11_factor (Nat.cast_nonneg r2)
            have h3 : (1 / γ2 ^ 10) * (r2 : ℝ) = (r2 : ℝ) / γ2 ^ 10 := by ring
            linarith only [h1, h2, h3]
          have hW2_ext : ∀ e ∈ W2, IsFPPExtremal p n e ∧ (e.card : ℝ) < (1 + δ) * Real.sqrt (n : ℝ) := by
            intro e he
            have ⟨hlo, hhi⟩ := hW2_range e he
            have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
            have hstrict : (1 + 4 * x) / (1 - 4 * σ) < 1 + δ := by
              rw [div_lt_iff₀ (by linarith only [hσ_1m])]
              have hx_δ : x ≤ δ / 30 := by linarith only [hx_δ3, hδ3_le]
              have h4σ : 4 * σ ≤ 4 * x / 3 := by linarith only [hx_3σ]
              nlinarith only [hx_δ, h4σ, hδ_0, hδ_1, hσ_0, hσ_1m, hx_pos]
            have hupper : (e.card : ℝ) < (1 + δ) * Real.sqrt (n : ℝ) := by
              have h1 : (1 + 4 * x) * (r3 : ℝ) ≤ (1 + 4 * x) * (Real.sqrt (n : ℝ) / (1 - 4 * σ)) :=
                mul_le_mul_of_nonneg_left h612 (by positivity)
              have h2 : (1 + 4 * x) * (Real.sqrt (n : ℝ) / (1 - 4 * σ)) =
                  ((1 + 4 * x) / (1 - 4 * σ)) * Real.sqrt (n : ℝ) := by ring
              have h3 : ((1 + 4 * x) / (1 - 4 * σ)) * Real.sqrt (n : ℝ) < (1 + δ) * Real.sqrt (n : ℝ) :=
                mul_lt_mul_of_pos_right hstrict hsq_pos
              linarith only [hhi, h1, h2, h3]
            exact ⟨⟨le_trans hr3_lt hlo, hupper.le⟩, hupper⟩
          have h51_inst : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
              (∀ e ∈ S, (1 - δ) * Real.sqrt (n : ℝ) ≤ (e.card : ℝ)) →
              ∃ φ : {e // e ∈ S} → Fin n, IsProperColouring S φ ∧ ∀ c : Fin n, classCard S φ c ≤ 2 :=
            fun S hS hSz => h51_δ n hn_51 hnV S hS hSz
          have h69_c4_inst : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
              (∀ e ∈ S, r0 ≤ e.card) →
              ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn S rho →
              ∀ lists : {e // e ∈ S} → Finset ℕ,
                (∀ e : {e // e ∈ S}, (dPre S rho e.1 : ℝ) + σ * (n : ℝ) ≤ ((lists e).card : ℝ)) →
                ∃ φ : {e // e ∈ S} → ℕ,
                  IsProperColouringGen S φ ∧ IsAlphaBoundedGen (β / 5) n S φ ∧
                  ∀ e : {e // e ∈ S}, φ e ∈ lists e :=
            fun S hS hSz rho hrho lists hl => h69_4 n hn_c4 r0 hr0_4 hnV S hS hSz rho hrho lists hl
          have h69_c5_inst : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
              (∀ e ∈ S, r1 ≤ e.card) →
              ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn S rho →
              ∀ lists : {e // e ∈ S} → Finset ℕ,
                (∀ e : {e // e ∈ S}, (dPre S rho e.1 : ℝ) + (γ2 / 3) * (n : ℝ) ≤ ((lists e).card : ℝ)) →
                ∃ φ : {e // e ∈ S} → ℕ,
                  IsProperColouringGen S φ ∧ IsAlphaBoundedGen (γ1 / 2) n S φ ∧
                  ∀ e : {e // e ∈ S}, φ e ∈ lists e :=
            fun S hS hSz rho hrho lists hl => h69_5 n hn_c5 r1 hr1_c5 hnV S hS hSz rho hrho lists hl
          rcases case22_typeB (p := p) hnV hn2 hH hγ2_0 hγ2_100 hδ_0 hδ_small hδ_γ2 hσ_0 hσ_4
            hγ1_0 hγ1_γ2 hβ_0 hβ_γ1 hr0_huge hn_δ hn_γ2 hn_r0_r2 hHhuge_card
            Finset.subset_union_right (Finset.Subset.trans hW1_sub' hH'_sub) hW2_sub_L2
            hL1_sub_H hL2_sub_H hHg2_sub_L1 (Finset.Subset.trans hHg1_sub' hH'_sub)
            hdisj_L2_G2 hdisj_L2G2_G1 hpart_H_3 hW1_vol_final hW1_max hW2_vol hW2_ext
            hL1_min hL2_min hr3_lt h51_inst ord2 (isLinearOrderOn_subset hord2 hHg2_sub_L1) hdpre_G2
            ord1 (isLinearOrderOn_subset hord1 hHg1_sub') hdpre_G1
            (fun e he => le_of_lt (hH_size e (hH'_sub (hHg1_sub' he))))
            h69_c4_inst h69_c5_inst with ⟨φ, hφB⟩
          exact ⟨φ, Or.inr hφB⟩
      · -- (6.12) fails: r3 > √n / (1 - 4σ) -> e(Hleft2_nonhuge) ≤ (1 - 3σ) n -> Case 1!
        push_neg at h612
        have hL2nh_card : (Hleft2_nonhuge.card : ℝ) ≤ (1 - 3 * σ) * (n : ℝ) := by
          have hvol_le : volume n Hleft2_nonhuge ≤ 1 :=
            volume_le_one hnV hn2 (isLinearHypergraph_subset hH
              (Finset.Subset.trans hHl2nh_sub_L1 hL1_sub_H))
          have hvol_ge := volume_ge_of_min_size (n := n) hL2nh_min
          have hch_pos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hn2
          have hprod : (Hleft2_nonhuge.card : ℝ) * ((r3.choose 2 : ℕ) : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by
            simpa [one_mul] using (div_le_iff₀ hch_pos).mp (le_trans hvol_ge hvol_le)
          have hr3_1 : 1 ≤ r3 := le_trans (by norm_num) hr3_ge2
          have hn_1 : 1 ≤ n := le_trans (by norm_num) hn2
          have h2prod : (Hleft2_nonhuge.card : ℝ) * ((r3 : ℝ) * ((r3 : ℝ) - 1)) ≤
              (n : ℝ) * ((n : ℝ) - 1) := by
            have h1 : 2 * ((Hleft2_nonhuge.card : ℝ) * ((r3.choose 2 : ℕ) : ℝ)) ≤
                2 * ((n.choose 2 : ℕ) : ℝ) := by linarith only [hprod]
            rw [mul_left_comm, two_mul_choose_two_real hr3_1, two_mul_choose_two_real hn_1] at h1
            exact h1
          have hr3_ge_σ : 4 / σ ≤ (r3 : ℝ) := by
            have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) / (1 - 4 * σ) := by
              rw [le_div_iff₀ (by linarith only [hσ_1m])]
              have hsq_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
              nlinarith only [hσ_0, hsq_nn]
            linarith only [hn_sq_σ, h1, h612]
          have hr3_sub : (1 - σ / 2) * (r3 : ℝ) ≤ (r3 : ℝ) - 1 := by
            have hmul : 4 ≤ (r3 : ℝ) * σ := (div_le_iff₀ hσ_0).mp hr3_ge_σ
            linarith only [hmul]
          have hdenom : (1 - σ / 2) * ((n : ℝ) / (1 - 4 * σ) ^ 2) ≤ (r3 : ℝ) * ((r3 : ℝ) - 1) := by
            have h1 : (Real.sqrt (n : ℝ) / (1 - 4 * σ)) ^ 2 ≤ (r3 : ℝ) ^ 2 := by
              have hnn : 0 ≤ Real.sqrt (n : ℝ) / (1 - 4 * σ) := by
                exact div_nonneg (Real.sqrt_nonneg _) (by linarith only [hσ_1m])
              nlinarith only [h612, hnn]
            have h2 : (Real.sqrt (n : ℝ) / (1 - 4 * σ)) ^ 2 = (n : ℝ) / (1 - 4 * σ) ^ 2 := by
              rw [div_pow, Real.sq_sqrt hn_pos.le]
            rw [h2] at h1
            have h3 : (1 - σ / 2) * (r3 : ℝ) ^ 2 ≤ (r3 : ℝ) * ((r3 : ℝ) - 1) := by
              have hr3_nn : 0 ≤ (r3 : ℝ) := Nat.cast_nonneg r3
              nlinarith only [hr3_sub, hr3_nn]
            have h1σ : 0 ≤ 1 - σ / 2 := by linarith only [hσ_4]
            nlinarith only [h1, h3, h1σ]
          have hratio : (1 - 4 * σ) ^ 2 ≤ (1 - 3 * σ) * (1 - σ / 2) := by
            nlinarith only [hσ_0, hσ_1m]
          have hlow : (Hleft2_nonhuge.card : ℝ) * ((1 - σ / 2) * ((n : ℝ) / (1 - 4 * σ) ^ 2)) ≤
              (n : ℝ) ^ 2 := by
            have h1 : (Hleft2_nonhuge.card : ℝ) * ((1 - σ / 2) * ((n : ℝ) / (1 - 4 * σ) ^ 2)) ≤
                (Hleft2_nonhuge.card : ℝ) * ((r3 : ℝ) * ((r3 : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hdenom (Nat.cast_nonneg _)
            nlinarith only [h1, h2prod, hn_pos]
          have hpos_den : 0 < (1 - 4 * σ) ^ 2 := sq_pos_of_pos (by linarith only [hσ_1m])
          have hmul := mul_le_mul_of_nonneg_right hlow hpos_den.le
          have hsimp : (Hleft2_nonhuge.card : ℝ) * ((1 - σ / 2) * ((n : ℝ) / (1 - 4 * σ) ^ 2)) *
              (1 - 4 * σ) ^ 2 = (Hleft2_nonhuge.card : ℝ) * (1 - σ / 2) * (n : ℝ) := by
            field_simp [hpos_den.ne']; ring
          rw [hsimp] at hmul
          have hmul2 : (Hleft2_nonhuge.card : ℝ) * ((1 - σ / 2) * (n : ℝ)) ≤
              ((1 - 3 * σ) * (n : ℝ)) * ((1 - σ / 2) * (n : ℝ)) := by
            have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
            have hstep : (n : ℝ) ^ 2 * (1 - 4 * σ) ^ 2 ≤ (n : ℝ) ^ 2 * ((1 - 3 * σ) * (1 - σ / 2)) :=
              mul_le_mul_of_nonneg_left hratio hn2_nn
            have hring1 : (Hleft2_nonhuge.card : ℝ) * ((1 - σ / 2) * (n : ℝ)) =
                (Hleft2_nonhuge.card : ℝ) * (1 - σ / 2) * (n : ℝ) := by ring
            have hring2 : ((1 - 3 * σ) * (n : ℝ)) * ((1 - σ / 2) * (n : ℝ)) =
                (n : ℝ) ^ 2 * ((1 - 3 * σ) * (1 - σ / 2)) := by ring
            linarith only [hmul, hstep, hring1, hring2]
          have hpos_f : 0 < (1 - σ / 2) * (n : ℝ) := mul_pos (by linarith only [hσ_4]) hn_pos
          exact le_of_mul_le_mul_right hmul2 hpos_f
        -- Build linear ordering on H with every dPre ≤ (1 - 2σ) n
        rcases exists_linearOrderOn Hhuge with ⟨ordH, hordH⟩
        have hdisj_Hh_L1 : Disjoint Hhuge Hleft1 :=
          Finset.disjoint_of_subset_right hHl1_sub' hdisj_Hh_H'
        have hdisj_HhL1_G1 : Disjoint (Hhuge ∪ Hleft1) Hgood1 :=
          Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_of_subset_right hHg1_sub' hdisj_Hh_H', hdisj_L1_G1⟩
        have hpart_all : H = (Hhuge ∪ Hleft1) ∪ Hgood1 := by
          rw [hpart_H_Hh_H', hpart_H'_L1_G1, Finset.union_assoc]
        let ordHL1 := orderConcat Hhuge ordH ord2
        have hordHL1 : IsLinearOrderOn (Hhuge ∪ Hleft1) ordHL1 :=
          isLinearOrderOn_concat hordH hord2
        let ordAll := orderConcat (Hhuge ∪ Hleft1) ordHL1 ord1
        have hordAll : IsLinearOrderOn H ordAll := by
          rw [hpart_all]; exact isLinearOrderOn_concat hordHL1 (isLinearOrderOn_subset hord1 hHg1_sub')
        have hdpre_all : ∀ e ∈ H, (dPre H ordAll e : ℝ) ≤ (1 - 2 * σ) * (n : ℝ) := by
          intro e he
          rw [hpart_all]
          by_cases heHL : e ∈ Hhuge ∪ Hleft1
          · rw [dPre_concat_left heHL]
            by_cases heH : e ∈ Hhuge
            · rw [dPre_concat_left heH]
              have h1 : (dPre Hhuge ordH e : ℝ) ≤ (Hhuge.card : ℝ) :=
                Nat.cast_le.mpr (dPre_le_card Hhuge ordH e)
              nlinarith only [h1, hHhuge_card, hσ_4, hn_pos]
            · have heL1 : e ∈ Hleft1 := (Finset.mem_union.mp heHL).resolve_left heH
              rw [dPre_concat_right hdisj_Hh_L1 heL1]
              push_cast
              have h1 : ((edgeNB Hhuge e).card : ℝ) ≤ (Hhuge.card : ℝ) :=
                Nat.cast_le.mpr (edgeNB_le_card Hhuge e)
              have h2 : (dPre Hleft1 ord2 e : ℝ) ≤ (1 - 3 * σ) * (n : ℝ) := by
                by_cases heG2 : e ∈ Hgood2
                · exact hO1_2 e heL1 (Finset.mem_filter.mp heG2).2.1 (Finset.mem_filter.mp heG2).2.2
                · have heL2nh : e ∈ Hleft2_nonhuge := Finset.mem_sdiff.mpr ⟨heL1, heG2⟩
                  -- Every predecessor of e in ord2 is in Hleft2_nonhuge!
                  have hsub : (edgeNB Hleft1 e).filter (fun f => ord2 f e) ⊆ Hleft2_nonhuge := by
                    intro f hf
                    have hf1 : f ∈ Hleft1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
                    have hlt : ord2 f e := (Finset.mem_filter.mp hf).2
                    refine Finset.mem_sdiff.mpr ⟨hf1, fun hfG2 => ?_⟩
                    have hgt := hL2nh_prec_G2 e heL2nh f hfG2
                    exact hord2.1 f hf1 (hord2.2.1 f hf1 e heL1 f hf1 hlt hgt)
                  have hc : dPre Hleft1 ord2 e ≤ Hleft2_nonhuge.card := by
                    unfold dPre; exact Finset.card_le_card hsub
                  exact le_trans (Nat.cast_le.mpr hc) hL2nh_card
              nlinarith only [h1, h2, hHhuge_card, hσ_0, hn_pos]
          · have heG1 : e ∈ Hgood1 := (Finset.mem_union.mp (hpart_all ▸ he)).resolve_left heHL
            rw [dPre_concat_right hdisj_HhL1_G1 heG1, edgeNB_union]
            have hu : ((edgeNB Hhuge e ∪ edgeNB Hleft1 e).card : ℝ) ≤
                ((edgeNB Hhuge e).card : ℝ) + ((edgeNB Hleft1 e).card : ℝ) := by
              exact_mod_cast Finset.card_union_le _ _
            have h1 : ((edgeNB Hhuge e).card : ℝ) ≤ (Hhuge.card : ℝ) :=
              Nat.cast_le.mpr (edgeNB_le_card Hhuge e)
            have hsplit := dPre_split_preceding hpart_H'_L1_G1 hdisj_L1_G1 hL1_prec_G1 heG1
            have hsplitR : ((edgeNB Hleft1 e).card : ℝ) + (dPre Hgood1 ord1 e : ℝ) =
                (dPre H' ord1 e : ℝ) := by exact_mod_cast hsplit
            have hG1_bnd := hO1_1 e (hHg1_sub' heG1) (Finset.mem_filter.mp heG1).2.1
              (Finset.mem_filter.mp heG1).2.2
            dsimp [τ1] at hG1_bnd
            push_cast
            nlinarith only [hu, h1, hsplitR, hG1_bnd, hHhuge_card_γ2, hγ2_100, hσ_4, hn_pos]
        rcases case1_typeA (p := p) hH hσ_0 hσ_4 hγ1_0 hγ1_σ hβ_0 hr0_n hr0_huge (by linarith only [hn_margin])
          hmmed hφmed_prop hφmed_ab h69_c1_inst ordAll hordAll hdpre_all with ⟨φ, hφA⟩
        exact ⟨φ, Or.inl hφA⟩

end MainTheorem

end ErdosFaberLovasz.Impl.Thm61Fixed.Asm61
