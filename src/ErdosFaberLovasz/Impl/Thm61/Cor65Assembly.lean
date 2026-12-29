import ErdosFaberLovasz.Specs.Thm61Tools
import ErdosFaberLovasz.Specs.Cor65Aux

/-!
# Assembly of Corollary 6.5 from the line-graph bounds and Molloy--Reed
-/

namespace ErdosFaberLovasz.Impl.Thm61.Cor65Assembly

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Cor65Aux
open scoped BigOperators

private lemma exp_six_lt : Real.exp 6 < 410 := by
  have h1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
  have hpow : (Real.exp 1) ^ 6 < (2.72 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ h1 h0 (by norm_num)
  have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h6]
  have hnum : (2.72 : ℝ) ^ 6 < 410 := by norm_num
  exact lt_trans hpow hnum

private lemma two_mul_choose_two_real (Δ : ℕ) :
    2 * ((Nat.choose Δ 2 : ℕ) : ℝ) = (Δ : ℝ) * ((Δ : ℝ) - 1) := by
  cases Δ with
  | zero => simp
  | succ k =>
    have hnat : 2 * Nat.choose (k + 1) 2 = (k + 1) * k := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ (k + 1) * k := by
        simpa [Nat.add_sub_cancel] using (Nat.even_mul_pred_self (k + 1)).two_dvd
      exact Nat.mul_div_cancel' hdvd
    have hreal : (2 * Nat.choose (k + 1) 2 : ℝ) = (((k + 1) * k : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal ⊢
    linarith

private lemma graphNeighbourEdges_le_sum_common {V : Type} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (e : {e // e ∈ H}) (B : ℝ) (_hB : 0 ≤ B)
    (hbound : ∀ f : {e // e ∈ H}, f ≠ e → (e.1 ∩ f.1) ≠ ∅ →
      (((edgeNB H e.1) ∩ (edgeNB H f.1)).card : ℝ) ≤ B) :
    2 * ((graphNeighbourEdges {e // e ∈ H} (hyperLineGraph H) e : ℕ) : ℝ) ≤
      (lineGraphDegree H e : ℝ) * B := by
  classical
  let G := hyperLineGraph H
  let N := G.neighborFinset e
  let G' := G.induce (N : Set {e // e ∈ H})
  have hshake : ∑ u : ↥(N : Set {e // e ∈ H}), G'.degree u = 2 * G'.edgeFinset.card :=
    G'.sum_degrees_eq_twice_card_edges
  have hdeg_le : ∀ u : ↥(N : Set {e // e ∈ H}),
      (G'.degree u : ℝ) ≤ B := by
    intro u
    have huN : u.1 ∈ N := u.2
    have hadj_eu : G.Adj e u.1 := (G.mem_neighborFinset e u.1).mp huN
    have hcard_le : G'.degree u ≤ ((edgeNB H e.1) ∩ (edgeNB H u.1.1)).card := by
      rw [← G'.card_neighborFinset_eq_degree]
      let f : ↥(N : Set {e // e ∈ H}) → Finset V := fun w => w.1.1
      have hinj : Set.InjOn f (G'.neighborFinset u : Set ↥(N : Set {e // e ∈ H})) := by
        intro w1 _ w2 _ hw
        exact Subtype.ext (Subtype.ext hw)
      have hmaps : Set.MapsTo f (G'.neighborFinset u : Set ↥(N : Set {e // e ∈ H}))
          (((edgeNB H e.1) ∩ (edgeNB H u.1.1) : Finset (Finset V)) : Set (Finset V)) := by
        intro w hw
        have hw_adj : G'.Adj u w := (G'.mem_neighborFinset u w).mp hw
        have hw_adj_e : G.Adj e w.1 := (G.mem_neighborFinset e w.1).mp w.2
        have hw_adj_u : G.Adj u.1 w.1 := hw_adj
        simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, edgeNB,
          Finset.mem_filter]
        refine ⟨⟨w.1.2, fun heq => hw_adj_e.1 (Subtype.ext heq.symm), hw_adj_e.2⟩,
                ⟨w.1.2, fun heq => hw_adj_u.1 (Subtype.ext heq.symm), hw_adj_u.2⟩⟩
      exact Finset.card_le_card_of_injOn f hmaps hinj
    have h1 : (G'.degree u : ℝ) ≤ (((edgeNB H e.1) ∩ (edgeNB H u.1.1)).card : ℝ) := by
      exact_mod_cast hcard_le
    exact le_trans h1 (hbound u.1 hadj_eu.1.symm hadj_eu.2)
  have hsum_le : (∑ u : ↥(N : Set {e // e ∈ H}), (G'.degree u : ℝ)) ≤
      (Fintype.card ↥(N : Set {e // e ∈ H}) : ℝ) * B := by
    calc (∑ u : ↥(N : Set {e // e ∈ H}), (G'.degree u : ℝ))
        ≤ ∑ _u : ↥(N : Set {e // e ∈ H}), B := Finset.sum_le_sum (fun u _ => hdeg_le u)
      _ = (Fintype.card ↥(N : Set {e // e ∈ H}) : ℝ) * B := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_N : Fintype.card ↥(N : Set {e // e ∈ H}) = lineGraphDegree H e := by
    have h1 : Fintype.card ↥(N : Set {e // e ∈ H}) = N.card := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Finset.mem_coe)), Fintype.card_coe]
    rw [h1]
    change (G.neighborFinset e).card = lineGraphDegree H e
    unfold lineGraphDegree
    convert G.card_neighborFinset_eq_degree e
  have hshake_real : (2 * G'.edgeFinset.card : ℝ) =
      ∑ u : ↥(N : Set {e // e ∈ H}), (G'.degree u : ℝ) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) hshake.symm
    simpa [Nat.cast_sum] using h
  have hedge_eq : graphNeighbourEdges {e // e ∈ H} (hyperLineGraph H) e = G'.edgeFinset.card := by
    unfold graphNeighbourEdges graphInducedEdgeCount
    convert rfl
  rw [hcard_N] at hsum_le
  rw [hedge_eq]
  linarith

theorem cor65_assembly
    (hdeg : LineGraphDegreeBound)
    (hcom : LineGraphCommonNbrBound) :
    MolloyReedThm64 → Cor65Statement := by
  intro hmr ζ hζ0 hζ1
  set ζ' : ℝ := (19 / 20 : ℝ) * ζ
  have hζ'0 : 0 < ζ' := by positivity
  have hζ'1 : ζ' ≤ 1 := by
    dsimp [ζ']
    linarith
  obtain ⟨Δ0, hΔ0, hmr'⟩ := hmr ζ' hζ'0 hζ'1
  refine ⟨ζ / 10000, by positivity, ?_⟩
  intro α hα0 hαle
  have hα_small : α ≤ 1 / 10000 := by linarith
  let r0 : ℕ := max 2 (max (Nat.ceil (100 / ζ) + 2) (Nat.ceil (2 / α) + 2))
  let n0 : ℕ := max Δ0 (max (Nat.ceil (100 / ζ) + 10) (Nat.ceil (4 / α) + 10))
  refine ⟨n0, r0, le_trans hΔ0 (le_max_left _ _), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro n hn r hr V _ _ hcardV H hlin hcard hr_sqrt
  have hr2 : 2 ≤ r := le_trans (le_max_left _ _) hr
  have hr_zeta_nat : Nat.ceil (100 / ζ) + 2 ≤ r :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr
  have hr_alpha_nat : Nat.ceil (2 / α) + 2 ≤ r :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr
  have hn_Delta0 : Δ0 ≤ n := le_trans (le_max_left _ _) hn
  have hn_zeta_nat : Nat.ceil (100 / ζ) + 10 ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_alpha_nat : Nat.ceil (4 / α) + 10 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := le_trans hΔ0 hn_Delta0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hr_sub_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith
  have hr_sq : (r : ℝ) ^ 2 ≤ (1 - ζ) ^ 2 * (n : ℝ) := by
    have h1 : (r : ℝ) ^ 2 ≤ ((1 - ζ) * Real.sqrt (n : ℝ)) ^ 2 := by
      have hr0' : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith only [hr0', hr_sqrt]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h1
    exact h1
  have hr_sq_le : (r : ℝ) ^ 2 ≤ (1 - ζ) * (n : ℝ) := by
    have hsq : (1 - ζ) ^ 2 ≤ 1 - ζ := by nlinarith only [hζ0, hζ1]
    nlinarith only [hr_sq, hsq, hn_pos]
  have hrn : r ≤ n := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hle : (r : ℝ) ≤ (n : ℝ) := by
      have hr0' : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith only [hr0', hn_ge1, hr_sq_le, hζ0]
    exact_mod_cast hle
  -- Choose Δ = ⌊(1 + 2α) n⌋
  let Δ : ℕ := Nat.floor ((1 + 2 * α) * (n : ℝ))
  have hΔ_le : (Δ : ℝ) ≤ (1 + 2 * α) * (n : ℝ) :=
    Nat.floor_le (by positivity)
  have hΔ_gt : (1 + 2 * α) * (n : ℝ) - 1 < (Δ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 + 2 * α) * (n : ℝ))
    linarith
  have hn_alpha : 4 / α ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (4 / α) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_add_right _ 10) hn_alpha_nat)
    exact le_trans (Nat.le_ceil _) h1
  have hαn_ge4 : 4 ≤ α * (n : ℝ) := by
    have := (div_le_iff₀ hα0).mp hn_alpha
    linarith
  have hΔ_ge_lb : (1 + 7 / 4 * α) * (n : ℝ) ≤ (Δ : ℝ) := by linarith
  have hn_le_Δ : (n : ℝ) ≤ (Δ : ℝ) := by nlinarith only [hΔ_ge_lb, hα0, hn_pos]
  have hΔ_ge_Δ0 : Δ0 ≤ Δ := by
    have : (Δ0 : ℝ) ≤ (Δ : ℝ) := le_trans (by exact_mod_cast hn_Delta0) hn_le_Δ
    exact_mod_cast this
  -- 1. Maximum degree bound: graphMaxDegree ≤ Δ
  have hr_alpha : 2 / α ≤ (r : ℝ) - 1 := by
    have h1 : (Nat.ceil (2 / α) : ℝ) + 1 ≤ (r : ℝ) := by
      have : Nat.ceil (2 / α) + 1 ≤ r := le_trans (by omega) hr_alpha_nat
      exact_mod_cast this
    have h2 : 2 / α ≤ (Nat.ceil (2 / α) : ℝ) := Nat.le_ceil _
    linarith
  have hr_ratio : (r : ℝ) ≤ (1 + α / 2) * ((r : ℝ) - 1) := by
    have h1 : 2 ≤ α * ((r : ℝ) - 1) := by
      have := (div_le_iff₀ hα0).mp hr_alpha
      linarith
    linarith
  have hdeg_all : ∀ e : {e // e ∈ H}, lineGraphDegree H e ≤ Δ := by
    intro e
    have hd := hdeg α n r hα0 hr2 hrn hcardV H hlin hcard e
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hnr : (n : ℝ) - (r : ℝ) ≤ (n : ℝ) := by linarith
    have h1a : 0 ≤ (1 + α) * (r : ℝ) := by positivity
    have h1 : (1 + α) * (r : ℝ) * ((n : ℝ) - (r : ℝ)) ≤ (1 + α) * (r : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hnr h1a
    have h2 : (1 + α) * (r : ℝ) * (n : ℝ) ≤
        (1 + α) * ((1 + α / 2) * ((r : ℝ) - 1)) * (n : ℝ) := by
      have h2a : (1 + α) * (r : ℝ) ≤ (1 + α) * ((1 + α / 2) * ((r : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hr_ratio (by linarith)
      exact mul_le_mul_of_nonneg_right h2a (le_of_lt hn_pos)
    have hdiv : (1 + α) * (r : ℝ) * ((n : ℝ) - (r : ℝ)) / ((r : ℝ) - 1) ≤
        (1 + α) * (1 + α / 2) * (n : ℝ) := by
      rw [div_le_iff₀ hr_sub_pos]
      linarith
    have hquad : (1 + α) * (1 + α / 2) ≤ 1 + 7 / 4 * α := by
      nlinarith only [hα0, hα_small]
    have hprod : (1 + α) * (1 + α / 2) * (n : ℝ) ≤ (1 + 7 / 4 * α) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hquad (le_of_lt hn_pos)
    have hd_le_Δ : (lineGraphDegree H e : ℝ) ≤ (Δ : ℝ) := by linarith
    exact_mod_cast hd_le_Δ
  have hmaxdeg : graphMaxDegree {e // e ∈ H} (hyperLineGraph H) ≤ Δ := by
    unfold graphMaxDegree
    refine Finset.sup_le ?_
    intro e _
    have h1 := hdeg_all e
    unfold lineGraphDegree at h1
    convert h1
  -- 2. Neighbourhood sparsity bound
  have hr_zeta : 100 / ζ ≤ (r : ℝ) - 1 := by
    have h1 : (Nat.ceil (100 / ζ) : ℝ) + 1 ≤ (r : ℝ) := by
      have : Nat.ceil (100 / ζ) + 1 ≤ r := le_trans (by omega) hr_zeta_nat
      exact_mod_cast this
    have h2 : 100 / ζ ≤ (Nat.ceil (100 / ζ) : ℝ) := Nat.le_ceil _
    linarith
  have hn_over_r : (n : ℝ) / ((r : ℝ) - 1) ≤ (ζ / 100) * (n : ℝ) := by
    rw [div_le_iff₀ hr_sub_pos]
    have h1 : 100 ≤ ζ * ((r : ℝ) - 1) := by
      have := (div_le_iff₀ hζ0).mp hr_zeta
      linarith
    nlinarith only [h1, hn_pos]
  have hn_zeta : 100 / ζ ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (100 / ζ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_add_right _ 10) hn_zeta_nat)
    exact le_trans (Nat.le_ceil _) h1
  have hζn_ge100 : 100 ≤ ζ * (n : ℝ) := by
    have := (div_le_iff₀ hζ0).mp hn_zeta
    linarith
  let B : ℝ := (n : ℝ) / ((r : ℝ) - 1) + (1 + α) ^ 2 * (r : ℝ) ^ 2
  have hB_nonneg : 0 ≤ B := by positivity
  have hB_le : B ≤ (1 - ζ') * ((Δ : ℝ) - 1) := by
    have h1 : (1 + α) ^ 2 ≤ 1 + 3 * α := by nlinarith only [hα0, hα_small]
    have h2 : (1 + α) ^ 2 * (r : ℝ) ^ 2 ≤ (1 + 3 * α) * ((1 - ζ) * (n : ℝ)) := by
      have h1a : (1 + α) ^ 2 * (r : ℝ) ^ 2 ≤ (1 + α) ^ 2 * ((1 - ζ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hr_sq_le (by positivity)
      have h1b : (1 + α) ^ 2 * ((1 - ζ) * (n : ℝ)) ≤ (1 + 3 * α) * ((1 - ζ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by nlinarith only [hζ1, hn_pos])
      linarith
    have h3 : (1 + 3 * α) * (1 - ζ) ≤ 1 - 9997 / 10000 * ζ := by
      nlinarith only [hα0, hαle, hζ0, hζ1]
    have h3n : (1 + 3 * α) * ((1 - ζ) * (n : ℝ)) ≤ (1 - 9997 / 10000 * ζ) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right h3 (le_of_lt hn_pos)
      linarith
    have hB_n : B ≤ (1 - 98 / 100 * ζ) * (n : ℝ) := by
      dsimp [B]
      nlinarith only [hn_over_r, h2, h3n, hζ0, hn_pos]
    have hrhs : (1 - 98 / 100 * ζ) * (n : ℝ) ≤ (1 - ζ') * ((Δ : ℝ) - 1) := by
      dsimp [ζ']
      nlinarith only [hn_le_Δ, hζ0, hζ1, hζn_ge100]
    exact le_trans hB_n hrhs
  have hsparse : ∀ e : {e // e ∈ H},
      ((graphNeighbourEdges {e // e ∈ H} (hyperLineGraph H) e : ℕ) : ℝ) ≤
        (1 - ζ') * ((Nat.choose Δ 2 : ℕ) : ℝ) := by
    intro e
    have h2e := graphNeighbourEdges_le_sum_common H e B hB_nonneg (fun f hne hinter =>
      hcom α n r hα0 hr2 hrn hcardV H hlin hcard e f hne.symm hinter)
    have hde : (lineGraphDegree H e : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg_all e
    have h2c := two_mul_choose_two_real Δ
    have hΔ0' : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg Δ
    have hstep1 : (lineGraphDegree H e : ℝ) * B ≤ (Δ : ℝ) * B :=
      mul_le_mul_of_nonneg_right hde hB_nonneg
    have hstep2 : (Δ : ℝ) * B ≤ (Δ : ℝ) * ((1 - ζ') * ((Δ : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hB_le hΔ0'
    have hstep3 : (Δ : ℝ) * ((1 - ζ') * ((Δ : ℝ) - 1)) =
        2 * ((1 - ζ') * ((Nat.choose Δ 2 : ℕ) : ℝ)) := by
      calc (Δ : ℝ) * ((1 - ζ') * ((Δ : ℝ) - 1))
          = (1 - ζ') * ((Δ : ℝ) * ((Δ : ℝ) - 1)) := by ring
        _ = (1 - ζ') * (2 * ((Nat.choose Δ 2 : ℕ) : ℝ)) := by rw [← h2c]
        _ = 2 * ((1 - ζ') * ((Nat.choose Δ 2 : ℕ) : ℝ)) := by ring
    linarith
  -- 3. Apply Molloy--Reed Theorem 6.4 and convert to ColourIndexAtMost
  obtain ⟨m, hm_le, hcol⟩ := hmr' Δ hΔ_ge_Δ0 (hyperLineGraph H) hmaxdeg hsparse
  obtain ⟨c⟩ := hcol
  refine ⟨m, ?_, fun e => c e, ?_⟩
  · have hexp_pos : 0 < Real.exp 6 := Real.exp_pos 6
    have hexp_lt : Real.exp 6 < 410 := exp_six_lt
    have hratio : ζ' / 410 ≤ ζ' / Real.exp 6 :=
      div_le_div_of_nonneg_left (le_of_lt hζ'0) hexp_pos (le_of_lt hexp_lt)
    have hcoeff : (1 - ζ' / Real.exp 6) * (1 + 2 * α) ≤ 1 - ζ / 500 := by
      have h1 : 1 - ζ' / Real.exp 6 ≤ 1 - ζ' / 410 := by linarith
      have h2 : (1 - ζ' / 410) * (1 + 2 * α) ≤ 1 - ζ / 500 := by
        dsimp [ζ']
        nlinarith only [hα0, hαle, hζ0, hζ1]
      nlinarith only [h1, h2, hα0]
    have hnonneg : 0 ≤ 1 - ζ' / Real.exp 6 := by
      have hge1 : (1 : ℝ) ≤ Real.exp 6 := by
        have : (0 : ℝ) ≤ 6 := by norm_num
        simp [Real.one_le_exp this]
      have hdiv_le : ζ' / Real.exp 6 ≤ ζ' := div_le_self (le_of_lt hζ'0) hge1
      linarith
    have hstep : (1 - ζ' / Real.exp 6) * (Δ : ℝ) ≤
        (1 - ζ' / Real.exp 6) * ((1 + 2 * α) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hΔ_le hnonneg
    have hstep2 : (1 - ζ' / Real.exp 6) * ((1 + 2 * α) * (n : ℝ)) ≤
        (1 - ζ / 500) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hn_pos)
      linarith
    linarith
  · intro e f hne hinter
    exact c.valid ⟨hne, hinter⟩

end ErdosFaberLovasz.Impl.Thm61.Cor65Assembly
