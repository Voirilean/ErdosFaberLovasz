import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-!
# Lemma 3.9 of Osthus–Staden: bounded-degree subgraph of a regular pair

Given an `(ε, d₁)`-regular pair `(A, B)_D` with `|A| = |B| = m` and `100 ε ≤ d₀ ≤ d₁ ≤ 1`,
we choose a maximum-cardinality subgraph `H ⊆ D` of maximum out- and in-degree at most
`k = ⌊d₀ m⌋₊`. If `|H| < d₀ m² / 8`, then fewer than `m / 6` vertices in `A` (resp. `B`)
saturate degree `k`, so the unsaturated subsets `X ⊆ A` and `Y ⊆ B` each have size `> 5m/6 ≥ ε m`.
Maximality of `H` forces every arc of `D` between `X` and `Y` to lie in `H`, contradicting
the `(ε, d₁)`-regularity lower bound `e_D(X, Y) ≥ (d₁ - 2ε)|X||Y| ≥ (25/72) d₀ m²`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.L39

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

section Helpers

variable {V : Type} [DecidableEq V]

private lemma sum_dOut_eq_card {A : Finset V} {H : Finset (V × V)}
    (hH : ∀ e ∈ H, e.1 ∈ A) :
    ∑ a ∈ A, dOut H a = H.card := by
  have hpart : H = A.biUnion (fun a => H.filter (fun e => e.1 = a)) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro he; exact ⟨e.1, hH e he, he, rfl⟩
    · rintro ⟨_, _, he, _⟩; exact he
  have hdisj : Set.PairwiseDisjoint (A : Set V) (fun a => H.filter (fun e => e.1 = a)) := by
    intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    exact hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
  conv_rhs => rw [hpart, Finset.card_biUnion hdisj]
  rfl

private lemma sum_dIn_eq_card {B : Finset V} {H : Finset (V × V)}
    (hH : ∀ e ∈ H, e.2 ∈ B) :
    ∑ b ∈ B, dIn H b = H.card := by
  have hpart : H = B.biUnion (fun b => H.filter (fun e => e.2 = b)) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro he; exact ⟨e.2, hH e he, he, rfl⟩
    · rintro ⟨_, _, he, _⟩; exact he
  have hdisj : Set.PairwiseDisjoint (B : Set V) (fun b => H.filter (fun e => e.2 = b)) := by
    intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    exact hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
  conv_rhs => rw [hpart, Finset.card_biUnion hdisj]
  rfl

private lemma dOut_insert_le {H : Finset (V × V)} {u w v : V} {k : ℕ}
    (hH : ∀ x : V, dOut H x ≤ k) (hu : dOut H u < k) :
    dOut (insert (u, w) H) v ≤ k := by
  by_cases hmem : (u, w) ∈ H
  · rw [Finset.insert_eq_of_mem hmem]; exact hH v
  · unfold dOut
    rw [Finset.filter_insert]
    split_ifs with hv
    · subst hv
      rw [Finset.card_insert_of_not_mem (by simp [hmem])]
      exact hu
    · exact hH v

private lemma dIn_insert_le {H : Finset (V × V)} {u w v : V} {k : ℕ}
    (hH : ∀ x : V, dIn H x ≤ k) (hw : dIn H w < k) :
    dIn (insert (u, w) H) v ≤ k := by
  by_cases hmem : (u, w) ∈ H
  · rw [Finset.insert_eq_of_mem hmem]; exact hH v
  · unfold dIn
    rw [Finset.filter_insert]
    split_ifs with hv
    · subst hv
      rw [Finset.card_insert_of_not_mem (by simp [hmem])]
      exact hw
    · exact hH v

end Helpers

theorem lemma39 : Lemma39Statement := by
  intro ε d0 d1 hε_pos hd0_pos hd0_le_d1 hd1_le1 h100ε
  refine ⟨max 3 (Nat.ceil (4 / d0)), le_max_left _ _, ?_⟩
  intro m hm V _ _ A B D hA hB _hdisj hD_mem hreg
  have hm3 : 3 ≤ m := le_trans (le_max_left _ _) hm
  have hm_ceil : Nat.ceil (4 / d0) ≤ m := le_trans (le_max_right _ _) hm
  have hm_posR : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge4 : 4 / d0 ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hm_ceil)
  have hd0m_ge4 : (4 : ℝ) ≤ d0 * (m : ℝ) := by
    have := (div_le_iff₀ hd0_pos).mp hm_ge4
    linarith only [this]
  let k : ℕ := Nat.floor (d0 * (m : ℝ))
  have hk_le : (k : ℝ) ≤ d0 * (m : ℝ) := Nat.floor_le (by positivity)
  have hk_ge : (3 / 4 : ℝ) * (d0 * (m : ℝ)) ≤ (k : ℝ) := by
    have hfl : d0 * (m : ℝ) - 1 < (k : ℝ) := by
      have := Nat.lt_floor_add_one (d0 * (m : ℝ))
      linarith only [this]
    linarith only [hfl, hd0m_ge4]
  have hk_posR : (0 : ℝ) < (k : ℝ) := by
    have : (0 : ℝ) < (3 / 4 : ℝ) * (d0 * (m : ℝ)) := by positivity
    linarith only [hk_ge, this]
  -- Choose H ⊆ D of maximum cardinality with dOut H v ≤ k and dIn H v ≤ k for all v.
  let F : Finset (Finset (V × V)) :=
    D.powerset.filter (fun H => ∀ v : V, dOut H v ≤ k ∧ dIn H v ≤ k)
  have hFne : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro v
    simp [dOut, dIn]
  obtain ⟨H, hH_mem, hH_max⟩ := Finset.exists_max_image F Finset.card hFne
  have hH_sub : H ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hH_mem).1
  have hH_deg : ∀ v : V, dOut H v ≤ k ∧ dIn H v ≤ k := (Finset.mem_filter.mp hH_mem).2
  have hH_card_eq : pairArcCard H A B = H.card := by
    unfold pairArcCard
    congr 1
    exact Finset.filter_true_of_mem (fun a ha => hD_mem a (hH_sub ha))
  refine ⟨H, hH_sub, ?_, ?_⟩
  · intro v
    have h1 : (dOut H v : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hH_deg v).1
    have h2 : (dIn H v : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hH_deg v).2
    exact ⟨le_trans h1 hk_le, le_trans h2 hk_le⟩
  · rw [hH_card_eq]
    by_contra hlt
    push_neg at hlt
    -- Bound the sets of saturated vertices SA ⊆ A and SB ⊆ B.
    let SA : Finset V := A.filter (fun a => dOut H a = k)
    let SB : Finset V := B.filter (fun b => dIn H b = k)
    have hSA_card : (SA.card : ℝ) < (m : ℝ) / 6 := by
      have h1 : SA.card * k ≤ H.card := by
        calc SA.card * k = ∑ _a ∈ SA, k := by rw [Finset.sum_const, smul_eq_mul]
          _ = ∑ a ∈ SA, dOut H a := by
              apply Finset.sum_congr rfl
              intro a ha; exact (Finset.mem_filter.mp ha).2.symm
          _ ≤ ∑ a ∈ A, dOut H a :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = H.card := sum_dOut_eq_card (fun e he => (hD_mem e (hH_sub he)).1)
      have h2 : (SA.card : ℝ) * (k : ℝ) < d0 * (m : ℝ) * (m : ℝ) / 8 := by
        have h1R : (SA.card : ℝ) * (k : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast h1
        linarith only [h1R, hlt]
      have h3 : (SA.card : ℝ) * ((3 / 4 : ℝ) * (d0 * (m : ℝ))) ≤ (SA.card : ℝ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hk_ge (Nat.cast_nonneg _)
      have h4 : (SA.card : ℝ) * ((3 / 4 : ℝ) * (d0 * (m : ℝ))) <
          ((m : ℝ) / 6) * ((3 / 4 : ℝ) * (d0 * (m : ℝ))) := by
        have hring : ((m : ℝ) / 6) * ((3 / 4 : ℝ) * (d0 * (m : ℝ))) =
            d0 * (m : ℝ) * (m : ℝ) / 8 := by ring
        linarith only [h2, h3, hring]
      exact lt_of_mul_lt_mul_right h4 (by positivity)
    have hSB_card : (SB.card : ℝ) < (m : ℝ) / 6 := by
      have h1 : SB.card * k ≤ H.card := by
        calc SB.card * k = ∑ _b ∈ SB, k := by rw [Finset.sum_const, smul_eq_mul]
          _ = ∑ b ∈ SB, dIn H b := by
              apply Finset.sum_congr rfl
              intro b hb; exact (Finset.mem_filter.mp hb).2.symm
          _ ≤ ∑ b ∈ B, dIn H b :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = H.card := sum_dIn_eq_card (fun e he => (hD_mem e (hH_sub he)).2)
      have h2 : (SB.card : ℝ) * (k : ℝ) < d0 * (m : ℝ) * (m : ℝ) / 8 := by
        have h1R : (SB.card : ℝ) * (k : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast h1
        linarith only [h1R, hlt]
      have h3 : (SB.card : ℝ) * ((3 / 4 : ℝ) * (d0 * (m : ℝ))) ≤ (SB.card : ℝ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hk_ge (Nat.cast_nonneg _)
      have h4 : (SB.card : ℝ) * ((3 / 4 : ℝ) * (d0 * (m : ℝ))) <
          ((m : ℝ) / 6) * ((3 / 4 : ℝ) * (d0 * (m : ℝ))) := by
        have hring : ((m : ℝ) / 6) * ((3 / 4 : ℝ) * (d0 * (m : ℝ))) =
            d0 * (m : ℝ) * (m : ℝ) / 8 := by ring
        linarith only [h2, h3, hring]
      exact lt_of_mul_lt_mul_right h4 (by positivity)
    let X : Finset V := A \ SA
    let Y : Finset V := B \ SB
    have hX_sub : X ⊆ A := Finset.sdiff_subset
    have hY_sub : Y ⊆ B := Finset.sdiff_subset
    have hX_card : (5 / 6 : ℝ) * (m : ℝ) < (X.card : ℝ) := by
      have hsub : SA ⊆ A := Finset.filter_subset _ _
      have hcard : X.card + SA.card = m := by
        rw [← hA]; exact Finset.card_sdiff_add_card_eq_card hsub
      have hcast : (X.card : ℝ) + (SA.card : ℝ) = (m : ℝ) := by exact_mod_cast hcard
      linarith only [hcast, hSA_card]
    have hY_card : (5 / 6 : ℝ) * (m : ℝ) < (Y.card : ℝ) := by
      have hsub : SB ⊆ B := Finset.filter_subset _ _
      have hcard : Y.card + SB.card = m := by
        rw [← hB]; exact Finset.card_sdiff_add_card_eq_card hsub
      have hcast : (Y.card : ℝ) + (SB.card : ℝ) = (m : ℝ) := by exact_mod_cast hcard
      linarith only [hcast, hSB_card]
    have hε_le : ε ≤ 5 / 6 := by linarith only [h100ε, hd0_le_d1, hd1_le1]
    have hX_ge : ε * (A.card : ℝ) ≤ (X.card : ℝ) := by
      rw [hA]
      have h1 : ε * (m : ℝ) ≤ (5 / 6 : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hε_le hm_posR.le
      linarith only [h1, hX_card]
    have hY_ge : ε * (B.card : ℝ) ≤ (Y.card : ℝ) := by
      rw [hB]
      have h1 : ε * (m : ℝ) ≤ (5 / 6 : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hε_le hm_posR.le
      linarith only [h1, hY_card]
    -- Every arc of D from X to Y must already lie in H by maximality of H.
    have hXY_sub_H : D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y) ⊆ H := by
      intro e he
      have ⟨heD, he1, he2⟩ := Finset.mem_filter.mp he
      by_contra heH
      have hu_lt : dOut H e.1 < k := by
        have hle := (hH_deg e.1).1
        have hne : dOut H e.1 ≠ k := fun heq =>
          (Finset.mem_sdiff.mp he1).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he1).1, heq⟩)
        omega
      have hw_lt : dIn H e.2 < k := by
        have hle := (hH_deg e.2).2
        have hne : dIn H e.2 ≠ k := fun heq =>
          (Finset.mem_sdiff.mp he2).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he2).1, heq⟩)
        omega
      let H' : Finset (V × V) := insert e H
      have hH'_mem : H' ∈ F := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset_iff.mpr ⟨heD, hH_sub⟩), ?_⟩
        intro v
        have he_eq : e = (e.1, e.2) := rfl
        rw [show H' = insert (e.1, e.2) H from rfl]
        exact ⟨dOut_insert_le (fun x => (hH_deg x).1) hu_lt,
               dIn_insert_le (fun x => (hH_deg x).2) hw_lt⟩
      have hle_max := hH_max H' hH'_mem
      have hcard_gt : H.card < H'.card := by
        dsimp only [H']
        rw [Finset.card_insert_of_not_mem heH]
        omega
      omega
    have hXY_le_H : (pairArcCard D X Y : ℝ) ≤ (H.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hXY_sub_H
    -- Lower bound pairArcCard D X Y via (ε, d1)-regularity.
    have hdens_XY : d1 - 2 * ε ≤ pairDensity D X Y := by
      have h1 := (abs_le.mp hreg.2).1
      have h2 := (abs_le.mp (hreg.1 X Y hX_sub hY_sub hX_ge hY_ge)).2
      linarith only [h1, h2]
    have hdens_ge : (1 / 2 : ℝ) * d0 ≤ pairDensity D X Y := by
      linarith only [hdens_XY, hd0_le_d1, h100ε, hd0_pos]
    have hX_posR : (0 : ℝ) < (X.card : ℝ) := by
      have : (0 : ℝ) < (5 / 6 : ℝ) * (m : ℝ) := by positivity
      linarith only [this, hX_card]
    have hY_posR : (0 : ℝ) < (Y.card : ℝ) := by
      have : (0 : ℝ) < (5 / 6 : ℝ) * (m : ℝ) := by positivity
      linarith only [this, hY_card]
    have hXY_eq : (pairArcCard D X Y : ℝ) =
        pairDensity D X Y * ((X.card : ℝ) * (Y.card : ℝ)) := by
      unfold pairDensity
      field_simp [hX_posR.ne', hY_posR.ne']
    have hXY_prod : (25 / 36 : ℝ) * ((m : ℝ) * (m : ℝ)) ≤ (X.card : ℝ) * (Y.card : ℝ) := by
      have hmul := mul_le_mul hX_card.le hY_card.le (by positivity) hX_posR.le
      have hring : (5 / 6 : ℝ) * (m : ℝ) * ((5 / 6 : ℝ) * (m : ℝ)) =
          (25 / 36 : ℝ) * ((m : ℝ) * (m : ℝ)) := by ring
      linarith only [hmul, hring]
    have hXY_lb : (25 / 72 : ℝ) * (d0 * (m : ℝ) * (m : ℝ)) ≤ (pairArcCard D X Y : ℝ) := by
      rw [hXY_eq]
      have h1 := mul_le_mul hdens_ge hXY_prod (by positivity) (by linarith only [hdens_ge, hd0_pos])
      have hring : (1 / 2 : ℝ) * d0 * ((25 / 36 : ℝ) * ((m : ℝ) * (m : ℝ))) =
          (25 / 72 : ℝ) * (d0 * (m : ℝ) * (m : ℝ)) := by ring
      linarith only [h1, hring]
    have hdm2_pos : (0 : ℝ) < d0 * (m : ℝ) * (m : ℝ) := by positivity
    linarith only [hXY_lb, hXY_le_H, hlt, hdm2_pos]

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.L39
