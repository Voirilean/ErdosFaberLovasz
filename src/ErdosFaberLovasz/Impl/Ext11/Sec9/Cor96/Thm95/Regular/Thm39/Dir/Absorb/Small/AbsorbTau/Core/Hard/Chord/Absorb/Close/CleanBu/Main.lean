import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV2Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.CleanBu.BuildPool

/-!
# Main theorem `clean_bu_build` (`EFL_HC_S9_CLOSE_CLEAN_BU`)

Constructs a clean-layered chord-bundle replacement `C'` (`CleanBuCert`) for any
`BalancedNonCyclicCert` `C`, preserving `(E, Q, Be, Bq)` verbatim and rebuilding `Bu'`
via `build_layered_chord_pool`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.CleanBu

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV2Aux

private lemma card_V_eq_V0_add_L_mul_m {V : Type} [Fintype V] [DecidableEq V]
    {L m : ℕ} {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hV_cover : ∀ v : V, v ∈ V0 ∨ ∃ c : Fin L, v ∈ Vc c) :
    Fintype.card V = V0.card + L * m := by
  classical
  have hunion : (Finset.univ : Finset V) = V0 ∪ (Finset.univ : Finset (Fin L)).biUnion Vc := by
    ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff]
    exact hV_cover v
  have hdisj : Disjoint V0 ((Finset.univ : Finset (Fin L)).biUnion Vc) := by
    rw [Finset.disjoint_biUnion_right]; intro c _; exact hV0_disj c
  have hbi : ((Finset.univ : Finset (Fin L)).biUnion Vc).card = L * m := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hVc_disj i j hij)]; simp [hVc_card]
  calc Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ = (V0 ∪ (Finset.univ : Finset (Fin L)).biUnion Vc).card := by rw [hunion]
    _ = V0.card + ((Finset.univ : Finset (Fin L)).biUnion Vc).card := Finset.card_union_of_disjoint hdisj
    _ = V0.card + L * m := by rw [hbi]

private lemma cycSucc_cycPred {L : ℕ} (hL : 0 < L) (c : Fin L) :
    cycSucc hL (cycPred hL c) = c := by
  apply Fin.ext
  change ((c.1 + L - 1) % L + 1) % L = c.1
  have hc : c.1 < L := c.2
  rw [Nat.mod_add_mod]
  have h1 : c.1 + L - 1 + 1 = c.1 + L := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

private lemma pairArcCard_le_sum_dOut {V : Type} [DecidableEq V]
    (B : Finset (V × V)) (A C : Finset V) :
    pairArcCard B A C ≤ ∑ u ∈ A, dOut B u := by
  classical
  have hsub : B.filter (fun a => a.1 ∈ A ∧ a.2 ∈ C) ⊆
      A.biUnion (fun u => B.filter (fun a => a.1 = u)) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_biUnion]
    exact ⟨a.1, ha.2.1, Finset.mem_filter.2 ⟨ha.1, rfl⟩⟩
  calc pairArcCard B A C ≤ (A.biUnion (fun u => B.filter (fun a => a.1 = u))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ A, (B.filter (fun a => a.1 = u)).card := Finset.card_biUnion_le
    _ = ∑ u ∈ A, dOut B u := rfl

private lemma closeRho_bounds {δ0 d η : ℝ} (hδ00 : 0 < δ0) (hd0 : 0 < d) (hη0 : 0 < η) :
    0 < closeRhoCA d η ∧ closeRhoCA d η ≤ d / 8 ∧
    0 < closeRhoE δ0 d η ∧ closeRhoE δ0 d η ≤ d ^ 3 / 65536 := by
  have hρCA_pos : 0 < closeRhoCA d η := lt_min (by positivity) (by positivity)
  have hρCA_le : closeRhoCA d η ≤ d / 8 := min_le_right _ _
  have hα0_pos : 0 < closeAlpha0 d η := by unfold closeAlpha0; positivity
  have hα0_le : closeAlpha0 d η ≤ d ^ 2 / 256 := by
    unfold closeAlpha0
    have h1 := mul_le_mul_of_nonneg_right hρCA_le (le_of_lt hd0)
    linarith
  have hτ0_pos : 0 < closeTau0 d η := by unfold closeTau0; positivity
  have hν0_pos : 0 < closeNu0 d η := by unfold closeNu0; exact lt_min (by positivity) (by positivity)
  have hρE_pos : 0 < closeRhoE δ0 d η := by
    unfold closeRhoE
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hρE_le : closeRhoE δ0 d η ≤ d ^ 3 / 65536 := by
    have h1 : closeRhoE δ0 d η ≤ d * closeAlpha0 d η / 256 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 : d * closeAlpha0 d η ≤ d * (d ^ 2 / 256) := mul_le_mul_of_nonneg_left hα0_le (le_of_lt hd0)
    have h3 : d * (d ^ 2 / 256) / 256 = d ^ 3 / 65536 := by ring
    linarith
  exact ⟨hρCA_pos, hρCA_le, hρE_pos, hρE_le⟩

set_option maxHeartbeats 800000 in
theorem clean_bu_build : CleanBuBuildStatement := by
  intro α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  let L0 : ℕ := 7
  have hL0_7 : 7 ≤ L0 := le_rfl
  let ε0 : ℝ := min (δ0 / 4) (min (d / 4) (1 / 2))
  have hε0_pos : 0 < ε0 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε0_δ : ε0 ≤ δ0 / 4 := min_le_left _ _
  have hε0_lt1 : ε0 < 1 := by linarith
  refine ⟨L0, hL0_7, ε0, hε0_pos, hε0_lt1, hε0_δ, ?_⟩
  intro L1 hL0L1 η hη0 hηδ
  have hL1_pos : (0 : ℝ) < (L1 : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨hρCA_pos, hρCA_le, hρE_pos, hρE_le⟩ := closeRho_bounds hδ00 hd0 hη0
  let ρCA := closeRhoCA d η
  let ρE := closeRhoE δ0 d η
  let M_req : ℕ :=
    Nat.ceil (2000 * (L1 : ℝ) / (ρCA * d * ν)) +
    Nat.ceil (51200000 * (L1 : ℝ) ^ 2 / (ρE * ρCA * d * ν)) +
    Nat.ceil (96 / (d * ν)) +
    Nat.ceil (2000 / d ^ 3)
  let n0 : ℕ := max 3 (2 * L1 * M_req)
  refine ⟨n0, le_max_left _ _, ?_⟩
  intro n hn0 V _ _ hVcard D _ _ r _ _ ε hε0 hεle V0 L m Vc R hL0L hLL1 hsetup _ _ γ hγ0 hγle rE ℓ0 U hrE_ge hrE_le C
  rcases hsetup with
    ⟨hm_pos_nat, hVc_card, hVc_disj, hV0_disj, hV0_card, hV_cover,
     hR_loopless, _, _, hR_reg, _, _, _⟩
  have hL_pos : 0 < L := by omega
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hL_le_r : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hε_d4 : ε ≤ d / 4 := le_trans hεle (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_half : ε ≤ 1 / 2 := le_trans hεle (le_trans (min_le_right _ _) (min_le_right _ _))
  have hcard_eq : n = V0.card + L * m := by
    rw [← hVcard]; exact card_V_eq_V0_add_L_mul_m hVc_card hVc_disj hV0_disj hV_cover
  have hV0_n : (V0.card : ℝ) ≤ ε * (n : ℝ) := by simpa [hVcard] using hV0_card
  have hn_le_2Lm : (n : ℝ) ≤ 2 * (L : ℝ) * (m : ℝ) := by
    have hsum : (n : ℝ) = (V0.card : ℝ) + (L : ℝ) * (m : ℝ) := by exact_mod_cast hcard_eq
    have hεn : ε * (n : ℝ) ≤ (1 / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hε_half (by positivity)
    linarith
  have hn_le_2L1m : (n : ℝ) ≤ 2 * (L1 : ℝ) * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_right hL_le_r (le_of_lt hm_pos_r); linarith
  have hMreq_le_m : (M_req : ℝ) ≤ (m : ℝ) := by
    have hn_ge : 2 * L1 * M_req ≤ n := le_trans (le_max_right _ _) hn0
    have h1 : (2 * (L1 : ℝ)) * (M_req : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have h2 : (2 * (L1 : ℝ)) * (M_req : ℝ) ≤ (2 * (L1 : ℝ)) * (m : ℝ) := le_trans h1 (by linarith)
    exact le_of_mul_le_mul_left h2 (by positivity)
  -- Per-layer bundle count `b0`
  let b0 : ℕ := Nat.floor ((ρCA * d * ν / (1000 * (L : ℝ))) * (m : ℝ))
  have hb0_le : (b0 : ℝ) ≤ (ρCA * d * ν / (1000 * (L : ℝ))) * (m : ℝ) := Nat.floor_le (by positivity)
  have hm_b0 : 2000 * (L1 : ℝ) / (ρCA * d * ν) ≤ (m : ℝ) := by
    have h1 := Nat.le_ceil (2000 * (L1 : ℝ) / (ρCA * d * ν))
    have h2 : (Nat.ceil (2000 * (L1 : ℝ) / (ρCA * d * ν)) : ℝ) ≤ (M_req : ℝ) := by
      exact_mod_cast (show Nat.ceil (2000 * (L1 : ℝ) / (ρCA * d * ν)) ≤ M_req by dsimp only [M_req]; omega)
    linarith
  have hb0_ge_one : (1 : ℝ) ≤ (ρCA * d * ν / (2000 * (L : ℝ))) * (m : ℝ) := by
    have hL_div : 2000 * (L : ℝ) / (ρCA * d * ν) ≤ 2000 * (L1 : ℝ) / (ρCA * d * ν) := by gcongr
    have hm_L : 2000 * (L : ℝ) / (ρCA * d * ν) ≤ (m : ℝ) := le_trans hL_div hm_b0
    have hmul := mul_le_mul_of_nonneg_left hm_L (show (0 : ℝ) ≤ ρCA * d * ν / (2000 * (L : ℝ)) by positivity)
    have hcancel : (ρCA * d * ν / (2000 * (L : ℝ))) * (2000 * (L : ℝ) / (ρCA * d * ν)) = 1 := by
      field_simp [ne_of_gt hρCA_pos, ne_of_gt hd0, ne_of_gt hν0, ne_of_gt hL_pos_r]
    linarith
  have hb0_ge : (ρCA * d * ν / (2000 * (L : ℝ))) * (m : ℝ) ≤ (b0 : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((ρCA * d * ν / (1000 * (L : ℝ))) * (m : ℝ))
    have hhalf : (ρCA * d * ν / (1000 * (L : ℝ))) * (m : ℝ) =
        2 * ((ρCA * d * ν / (2000 * (L : ℝ))) * (m : ℝ)) := by ring
    linarith
  have hb0_pos : 0 < b0 := by
    have : (1 : ℝ) ≤ (b0 : ℝ) := le_trans hb0_ge_one hb0_ge
    exact_mod_cast (show (0 : ℝ) < (b0 : ℝ) by linarith)
  -- `Nu' = (rE - rE / 2) * b0` satisfies `hNu_ge`
  have hNu_ge : 4 * (100 * Nat.ceil (γ * (n : ℝ)) + 100) * n ≤ (rE - rE / 2) * b0 := by
    have hrE_half_nat : rE ≤ 2 * (rE - rE / 2) := by omega
    have hrE_half : (ρE / 8) * (m : ℝ) ≤ ((rE - rE / 2 : ℕ) : ℝ) := by
      have : (rE : ℝ) ≤ 2 * ((rE - rE / 2 : ℕ) : ℝ) := by exact_mod_cast hrE_half_nat
      linarith
    have hb0_L1 : (ρCA * d * ν / (2000 * (L1 : ℝ))) * (m : ℝ) ≤ (b0 : ℝ) := by
      have : ρCA * d * ν / (2000 * (L1 : ℝ)) ≤ ρCA * d * ν / (2000 * (L : ℝ)) := by gcongr
      have := mul_le_mul_of_nonneg_right this (le_of_lt hm_pos_r)
      linarith
    have hprod_ge : (ρE * ρCA * d * ν / (16000 * (L1 : ℝ))) * (m : ℝ) ^ 2 ≤
        (((rE - rE / 2) * b0 : ℕ) : ℝ) := by
      have h1 := mul_le_mul hrE_half hb0_L1 (by positivity) (by positivity)
      have h2 : (ρE / 8) * (m : ℝ) * ((ρCA * d * ν / (2000 * (L1 : ℝ))) * (m : ℝ)) =
          (ρE * ρCA * d * ν / (16000 * (L1 : ℝ))) * (m : ℝ) ^ 2 := by ring
      push_cast; linarith
    have hγ_v2 : γ ≤ ρE * ρCA * d * ν / (100000000 * (L1 : ℝ) ^ 3) :=
      le_trans hγle (min_le_right _ _)
    have hterm1 : 400 * γ * (n : ℝ) ^ 2 ≤ (ρE * ρCA * d * ν / (32000 * (L1 : ℝ))) * (m : ℝ) ^ 2 := by
      have hnsq : (n : ℝ) ^ 2 ≤ 4 * (L1 : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
        have := mul_le_mul hn_le_2L1m hn_le_2L1m (by positivity) (by positivity); linarith
      have h1 : 400 * γ * (n : ℝ) ^ 2 ≤
          400 * (ρE * ρCA * d * ν / (100000000 * (L1 : ℝ) ^ 3)) * (4 * (L1 : ℝ) ^ 2 * (m : ℝ) ^ 2) := by
        gcongr
      have h2 : 400 * (ρE * ρCA * d * ν / (100000000 * (L1 : ℝ) ^ 3)) * (4 * (L1 : ℝ) ^ 2 * (m : ℝ) ^ 2) =
          (1600 / 100000000) * (ρE * ρCA * d * ν / (L1 : ℝ)) * (m : ℝ) ^ 2 := by
        field_simp [ne_of_gt hL1_pos]; ring
      have h3 : (ρE * ρCA * d * ν / (32000 * (L1 : ℝ))) * (m : ℝ) ^ 2 =
          (1 / 32000) * (ρE * ρCA * d * ν / (L1 : ℝ)) * (m : ℝ) ^ 2 := by ring
      have hpos : (0 : ℝ) ≤ (ρE * ρCA * d * ν / (L1 : ℝ)) * (m : ℝ) ^ 2 := by positivity
      linarith
    have hterm2 : 800 * (n : ℝ) ≤ (ρE * ρCA * d * ν / (32000 * (L1 : ℝ))) * (m : ℝ) ^ 2 := by
      have hm_nu : 51200000 * (L1 : ℝ) ^ 2 / (ρE * ρCA * d * ν) ≤ (m : ℝ) := by
        have h1 := Nat.le_ceil (51200000 * (L1 : ℝ) ^ 2 / (ρE * ρCA * d * ν))
        have h2 : (Nat.ceil (51200000 * (L1 : ℝ) ^ 2 / (ρE * ρCA * d * ν)) : ℝ) ≤ (M_req : ℝ) := by
          exact_mod_cast (show Nat.ceil (51200000 * (L1 : ℝ) ^ 2 / (ρE * ρCA * d * ν)) ≤ M_req by dsimp only [M_req]; omega)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hm_nu (show (0 : ℝ) ≤ ρE * ρCA * d * ν / (32000 * (L1 : ℝ)) * (m : ℝ) by positivity)
      have hcancel : (ρE * ρCA * d * ν / (32000 * (L1 : ℝ)) * (m : ℝ)) *
          (51200000 * (L1 : ℝ) ^ 2 / (ρE * ρCA * d * ν)) = 1600 * (L1 : ℝ) * (m : ℝ) := by
        field_simp [ne_of_gt hρE_pos, ne_of_gt hρCA_pos, ne_of_gt hd0, ne_of_gt hν0, ne_of_gt hL1_pos]; ring
      have hsq : (ρE * ρCA * d * ν / (32000 * (L1 : ℝ)) * (m : ℝ)) * (m : ℝ) =
          (ρE * ρCA * d * ν / (32000 * (L1 : ℝ))) * (m : ℝ) ^ 2 := by ring
      linarith
    have hceil_lt : (Nat.ceil (γ * (n : ℝ)) : ℝ) < γ * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hlhs : ((4 * (100 * Nat.ceil (γ * (n : ℝ)) + 100) * n : ℕ) : ℝ) ≤
        400 * γ * (n : ℝ) ^ 2 + 800 * (n : ℝ) := by
      push_cast
      have : 4 * (100 * (Nat.ceil (γ * (n : ℝ)) : ℝ) + 100) ≤ 400 * (γ * (n : ℝ)) + 800 := by linarith
      have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ (n : ℝ) by positivity)
      linarith
    have hr : ((4 * (100 * Nat.ceil (γ * (n : ℝ)) + 100) * n : ℕ) : ℝ) ≤ (((rE - rE / 2) * b0 : ℕ) : ℝ) := by
      have hsum : ρE * ρCA * d * ν / (32000 * (L1 : ℝ)) * (m : ℝ) ^ 2 +
          ρE * ρCA * d * ν / (32000 * (L1 : ℝ)) * (m : ℝ) ^ 2 =
          ρE * ρCA * d * ν / (16000 * (L1 : ℝ)) * (m : ℝ) ^ 2 := by ring
      linarith
    exact_mod_cast hr
  -- Layer-size and degree inequalities for `build_layered_chord_pool`
  have hLb0 : (L : ℝ) * (b0 : ℝ) * (6 / ν) ≤ (6 / 1000) * ρCA * d * (m : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hb0_le (show (0 : ℝ) ≤ (L : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 6 / ν by positivity)
    have h3 : (L : ℝ) * ((ρCA * d * ν / (1000 * (L : ℝ))) * (m : ℝ)) * (6 / ν) =
        (6 / 1000) * ρCA * d * (m : ℝ) := by
      field_simp [ne_of_gt hL_pos_r, ne_of_gt hν0]; ring
    linarith
  have hEQ_free : ∀ (j : Fin rE) (c : Fin L),
      (((Vc c).filter (fun v => 0 < dOut (C.E j ∪ C.Q j) v ∨ 0 < dIn (C.E j ∪ C.Q j) v)).card : ℝ) ≤
        (1 - d / 2) * (m : ℝ) := by
    intro j c
    have hne : (Vc (cycPred hL_pos c)).Nonempty := Finset.card_pos.1 (by rw [hVc_card]; exact hm_pos_nat)
    obtain ⟨u, hu⟩ := hne
    have havoid := C.hEQ_avoid_D_out j (cycPred hL_pos c) u hu
    rw [cycSucc_cycPred hL_pos c] at havoid
    have hsub : (Vc c).filter (fun w => (u, w) ∈ D ∧ dOut (C.E j ∪ C.Q j) w = 0 ∧ dIn (C.E j ∪ C.Q j) w = 0) ⊆
        (Vc c).filter (fun w => ¬ (0 < dOut (C.E j ∪ C.Q j) w ∨ 0 < dIn (C.E j ∪ C.Q j) w)) := by
      intro w hw; rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, by omega⟩
    have hcompl := Finset.filter_card_add_filter_neg_card_eq_card (s := Vc c)
      (p := fun w => 0 < dOut (C.E j ∪ C.Q j) w ∨ 0 < dIn (C.E j ∪ C.Q j) w)
    rw [hVc_card c] at hcompl
    have hle1 : ((Vc c).filter (fun w => (u, w) ∈ D ∧ dOut (C.E j ∪ C.Q j) w = 0 ∧ dIn (C.E j ∪ C.Q j) w = 0)).card ≤
        ((Vc c).filter (fun w => ¬ (0 < dOut (C.E j ∪ C.Q j) w ∨ 0 < dIn (C.E j ∪ C.Q j) w))).card :=
      Finset.card_le_card hsub
    have hcompl_r : (((Vc c).filter (fun w => 0 < dOut (C.E j ∪ C.Q j) w ∨ 0 < dIn (C.E j ∪ C.Q j) w)).card : ℝ) +
        (((Vc c).filter (fun w => ¬ (0 < dOut (C.E j ∪ C.Q j) w ∨ 0 < dIn (C.E j ∪ C.Q j) w))).card : ℝ) = (m : ℝ) := by
      exact_mod_cast hcompl
    have hle1_r : (d / 2) * (m : ℝ) ≤
        (((Vc c).filter (fun w => ¬ (0 < dOut (C.E j ∪ C.Q j) w ∨ 0 < dIn (C.E j ∪ C.Q j) w))).card : ℝ) :=
      le_trans havoid (by exact_mod_cast hle1)
    linarith
  have hBq_pair : ∀ p ∈ R, (pairArcCard C.Bq (Vc p.1) (Vc p.2) : ℝ) ≤ (d ^ 3 / 64) * (m : ℝ) ^ 2 := by
    intro p _
    have hBq_deg : ∀ v : V, v ∉ V0 → dOut C.Bq v ≤ rE / 5 + 2 := by
      intro v hv
      have h := C.hQ_prefix rE le_rfl v hv
      have hfilt : (Finset.univ.filter (fun j : Fin rE => j.1 < rE)).biUnion C.Q = C.Bq := by
        rw [C.hBq_eq]; congr 1; ext j; simp [Fin.is_lt]
      rw [hfilt] at h; omega
    have hsum : pairArcCard C.Bq (Vc p.1) (Vc p.2) ≤ m * (rE / 5 + 2) := by
      calc pairArcCard C.Bq (Vc p.1) (Vc p.2)
          ≤ ∑ u ∈ Vc p.1, dOut C.Bq u := pairArcCard_le_sum_dOut C.Bq (Vc p.1) (Vc p.2)
        _ ≤ ∑ _u ∈ Vc p.1, (rE / 5 + 2) := Finset.sum_le_sum fun u hu =>
            hBq_deg u (fun h0 => Finset.disjoint_left.1 (hV0_disj p.1) h0 hu)
        _ = m * (rE / 5 + 2) := by rw [Finset.sum_const, hVc_card p.1, smul_eq_mul]
    have hrE_d3 : (rE : ℝ) ≤ (d ^ 3 / 65536) * (m : ℝ) :=
      le_trans hrE_le (mul_le_mul_of_nonneg_right hρE_le (le_of_lt hm_pos_r))
    have hm_d3 : 2000 / d ^ 3 ≤ (m : ℝ) := by
      have h1 := Nat.le_ceil (2000 / d ^ 3)
      have h2 : (Nat.ceil (2000 / d ^ 3) : ℝ) ≤ (M_req : ℝ) := by
        exact_mod_cast (show Nat.ceil (2000 / d ^ 3) ≤ M_req by dsimp only [M_req]; omega)
      linarith
    have h2m : 2 * (m : ℝ) ≤ (d ^ 3 / 1000) * (m : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hm_d3 (show (0 : ℝ) ≤ (d ^ 3 / 1000) * (m : ℝ) by positivity)
      have hc : (d ^ 3 / 1000) * (m : ℝ) * (2000 / d ^ 3) = 2 * (m : ℝ) := by
        field_simp [ne_of_gt (pow_pos hd0 3)]; ring
      linarith
    have hr5 : ((rE / 5 : ℕ) : ℝ) ≤ (rE : ℝ) / 5 := by
      have : 5 * (rE / 5) ≤ rE := Nat.mul_div_le rE 5
      have : (5 : ℝ) * ((rE / 5 : ℕ) : ℝ) ≤ (rE : ℝ) := by exact_mod_cast this
      linarith
    have hsum_r : (pairArcCard C.Bq (Vc p.1) (Vc p.2) : ℝ) ≤ (m : ℝ) * ((rE / 5 : ℕ) : ℝ) + 2 * (m : ℝ) := by
      have : (pairArcCard C.Bq (Vc p.1) (Vc p.2) : ℝ) ≤ (m : ℝ) * (((rE / 5 : ℕ) : ℝ) + 2) := by exact_mod_cast hsum
      linarith
    have hmr5 : (m : ℝ) * ((rE / 5 : ℕ) : ℝ) ≤ (d ^ 3 / 327680) * (m : ℝ) ^ 2 := by
      have h1 : (m : ℝ) * ((rE / 5 : ℕ) : ℝ) ≤ (m : ℝ) * ((rE : ℝ) / 5) :=
        mul_le_mul_of_nonneg_left hr5 (le_of_lt hm_pos_r)
      have h2 : (m : ℝ) * ((rE : ℝ) / 5) ≤ (m : ℝ) * ((d ^ 3 / 65536) * (m : ℝ) / 5) := by gcongr
      linarith
    have hd3m2 : (0 : ℝ) < d ^ 3 * (m : ℝ) ^ 2 := by positivity
    linarith
  have hNu_pair : (L : ℝ) * (((rE - rE / 2) * b0 : ℕ) : ℝ) * (6 / ν) < (d ^ 3 / 64) * (m : ℝ) ^ 2 := by
    have hre_sub : ((rE - rE / 2 : ℕ) : ℝ) ≤ (rE : ℝ) := by exact_mod_cast Nat.sub_le rE (rE / 2)
    have hrE_d3 : (rE : ℝ) ≤ (d ^ 3 / 65536) * (m : ℝ) :=
      le_trans hrE_le (mul_le_mul_of_nonneg_right hρE_le (le_of_lt hm_pos_r))
    have h1 : (L : ℝ) * (((rE - rE / 2) * b0 : ℕ) : ℝ) * (6 / ν) =
        ((rE - rE / 2 : ℕ) : ℝ) * ((L : ℝ) * (b0 : ℝ) * (6 / ν)) := by push_cast; ring
    have h2 : ((rE - rE / 2 : ℕ) : ℝ) * ((L : ℝ) * (b0 : ℝ) * (6 / ν)) ≤
        ((d ^ 3 / 65536) * (m : ℝ)) * ((6 / 1000) * ρCA * d * (m : ℝ)) :=
      mul_le_mul (le_trans hre_sub hrE_d3) hLb0 (by positivity) (by positivity)
    have hρCAd : ρCA * d ≤ 1 := by nlinarith only [hρCA_le, hd0, hd1]
    have h3 : ((d ^ 3 / 65536) * (m : ℝ)) * ((6 / 1000) * ρCA * d * (m : ℝ)) ≤
        (6 / 65536000) * d ^ 3 * (m : ℝ) ^ 2 := by
      have : (6 / 1000) * ρCA * d * (m : ℝ) ≤ (6 / 1000) * (m : ℝ) := by
        nlinarith only [hρCAd, hm_pos_r]
      have hmul := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ (d ^ 3 / 65536) * (m : ℝ) by positivity)
      linarith
    have hd3m2 : (0 : ℝ) < d ^ 3 * (m : ℝ) ^ 2 := by positivity
    linarith
  have hNu_deg : 2 * ((L : ℝ) * (((rE - rE / 2) * b0 : ℕ) : ℝ) * (6 / ν)) ≤
      (d / 16) * (m : ℝ) * ((rE / 16 : ℕ) : ℝ) := by
    have hrE_32 : ((rE - rE / 2 : ℕ) : ℝ) ≤ 32 * ((rE / 16 : ℕ) : ℝ) := by
      have hnat : rE - rE / 2 ≤ 32 * (rE / 16) := by have := C.hrE_ge; omega
      exact_mod_cast hnat
    have h1 : 2 * ((L : ℝ) * (((rE - rE / 2) * b0 : ℕ) : ℝ) * (6 / ν)) =
        2 * ((rE - rE / 2 : ℕ) : ℝ) * ((L : ℝ) * (b0 : ℝ) * (6 / ν)) := by push_cast; ring
    have h2 : 2 * ((rE - rE / 2 : ℕ) : ℝ) * ((L : ℝ) * (b0 : ℝ) * (6 / ν)) ≤
        2 * (32 * ((rE / 16 : ℕ) : ℝ)) * ((6 / 1000) * ρCA * d * (m : ℝ)) := by gcongr
    have hρCA1 : ρCA ≤ 1 / 8 := by linarith only [hρCA_le, hd1]
    have hdm : (0 : ℝ) ≤ d * (m : ℝ) := by positivity
    have h3 : (6 / 1000) * ρCA * d * (m : ℝ) ≤ (6 / 8000) * d * (m : ℝ) := by
      nlinarith only [hρCA1, hdm]
    have h4 : 2 * (32 * ((rE / 16 : ℕ) : ℝ)) * ((6 / 1000) * ρCA * d * (m : ℝ)) ≤
        2 * (32 * ((rE / 16 : ℕ) : ℝ)) * ((6 / 8000) * d * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have hdmr : (0 : ℝ) ≤ d * (m : ℝ) * ((rE / 16 : ℕ) : ℝ) := by positivity
    linarith
  have hLayer_small : 2 * ((L : ℝ) * (b0 : ℝ) * (6 / ν)) ≤ (d / 16) * (m : ℝ) := by
    have hρCA1 : ρCA ≤ 1 / 8 := by linarith only [hρCA_le, hd1]
    have hdm : (0 : ℝ) ≤ d * (m : ℝ) := by positivity
    have h3 : (6 / 1000) * ρCA * d * (m : ℝ) ≤ (6 / 8000) * d * (m : ℝ) := by
      nlinarith only [hρCA1, hdm]
    linarith only [hLb0, h3, hdm]
  have hstep_small : (12 / ν : ℝ) ≤ (d / 8) * (m : ℝ) := by
    have hm_s : 96 / (d * ν) ≤ (m : ℝ) := by
      have h1 := Nat.le_ceil (96 / (d * ν))
      have h2 : (Nat.ceil (96 / (d * ν)) : ℝ) ≤ (M_req : ℝ) := by
        exact_mod_cast (show Nat.ceil (96 / (d * ν)) ≤ M_req by dsimp only [M_req]; omega)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hm_s (show (0 : ℝ) ≤ d / 8 by positivity)
    have hc : (d / 8) * (96 / (d * ν)) = 12 / ν := by field_simp [ne_of_gt hd0, ne_of_gt hν0]; ring
    linarith
  have hBe_V0 : ∀ a ∈ C.Be, a.1 ∈ V0 ∨ a.2 ∈ V0 := by
    intro a ha; rw [C.hBe_eq, Finset.mem_biUnion] at ha
    obtain ⟨j, _, haj⟩ := ha; exact (C.hE_full j).incident a haj
  -- Build clean layered chord pool `Bu'`, `P'`
  obtain ⟨Bu', P', hBu_sub, hdisj_e_u, hdisj_q_u, hBu_noV0, hP_disj, hBu_eq, hP_copy, hBu_deg,
      hlay_deg, hlay_disj_EQ, hlay_card⟩ :=
    build_layered_chord_pool hL_pos hd0 hε_d4 hm_pos_nat hν0 D C.Be C.Bq V0 Vc R U
      hVc_card hVc_disj hV0_disj hR_loopless hR_reg hBe_V0 rE b0
      (by have := C.hrE_ge; omega) hb0_pos C.E C.Q hEQ_free hBq_pair hNu_pair hNu_deg
      hLayer_small hstep_small
  have hnoncyc_deg : ∀ v : V, v ∉ V0 →
      dOut (C.Be ∪ C.Bq ∪ Bu') v ≤ rE / 2 ∧ dIn (C.Be ∪ C.Bq ∪ Bu') v ≤ rE / 2 := by
    intro v hv
    have hBe_deg : dOut C.Be v + dIn C.Be v ≤ rE / 8 + 2 := by
      have h := C.hE_dyadic C.t 0 (by rw [← C.hrE_pow]; omega) v hv
      have hfilt : (Finset.univ.filter (fun j : Fin rE => 0 * 2 ^ C.t ≤ j.1 ∧ j.1 < (0 + 1) * 2 ^ C.t)).biUnion C.E = C.Be := by
        rw [C.hBe_eq]; congr 1; ext j; simp [← C.hrE_pow, Fin.is_lt]
      rw [hfilt, ← C.hrE_pow] at h; exact h
    have hBq_deg : dOut C.Bq v + dIn C.Bq v ≤ rE / 5 + 2 := by
      have h := C.hQ_prefix rE le_rfl v hv
      have hfilt : (Finset.univ.filter (fun j : Fin rE => j.1 < rE)).biUnion C.Q = C.Bq := by
        rw [C.hBq_eq]; congr 1; ext j; simp [Fin.is_lt]
      rw [hfilt] at h; exact h
    have hBu_d := hBu_deg v hv
    have hout : dOut (C.Be ∪ C.Bq ∪ Bu') v ≤ dOut C.Be v + dOut C.Bq v + dOut Bu' v := by
      unfold dOut; rw [Finset.filter_union, Finset.filter_union]
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hin : dIn (C.Be ∪ C.Bq ∪ Bu') v ≤ dIn C.Be v + dIn C.Bq v + dIn Bu' v := by
      unfold dIn; rw [Finset.filter_union, Finset.filter_union]
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have := C.hrE_ge; exact ⟨by omega, by omega⟩
  let C' : BalancedNonCyclicCert hL_pos m d γ n D V0 Vc R ν ℓ0 U rE := {
    t := C.t
    hrE_pow := C.hrE_pow
    hrE_ge := C.hrE_ge
    Be := C.Be
    Bq := C.Bq
    Bu := Bu'
    hBe_sub := C.hBe_sub
    hBq_sub := C.hBq_sub
    hBu_sub := hBu_sub
    hdisj_e_q := C.hdisj_e_q
    hdisj_e_u := hdisj_e_u
    hdisj_q_u := hdisj_q_u
    hBq_noV0 := C.hBq_noV0
    hBu_noV0 := hBu_noV0
    E := C.E
    hE_disj := C.hE_disj
    hBe_eq := C.hBe_eq
    hE_full := C.hE_full
    hE_acyc := C.hE_acyc
    hE_dyadic := C.hE_dyadic
    Q := C.Q
    hQ_disj := C.hQ_disj
    hBq_eq := C.hBq_eq
    hQ_acyc := C.hQ_acyc
    hEQ_vdisj := C.hEQ_vdisj
    hEQ_bal := C.hEQ_bal
    hQ_prefix := C.hQ_prefix
    hEQ_avoid_D_out := C.hEQ_avoid_D_out
    hEQ_avoid_D_in := C.hEQ_avoid_D_in
    Nu := (rE - rE / 2) * b0
    hNu_ge := hNu_ge
    P := P'
    hP_disj := hP_disj
    hBu_eq := hBu_eq
    hP_copy := hP_copy
    hBu_deg := hBu_deg
    hnoncyc_deg := hnoncyc_deg
  }
  refine ⟨C', b0, {
    hE_eq := rfl
    hQ_eq := rfl
    hBe_eq := rfl
    hBq_eq := rfl
    hNu_eq := rfl
    hb0_ge := hb0_ge
    hb0_le := hb0_le
    hlayer_vdisj := by
      intro j v hv
      dsimp only [C']
      have hout : dOut (C.E j ∪ C.Q j ∪ layerBu b0 P' j) v ≤
          dOut (C.E j ∪ C.Q j) v + dOut (layerBu b0 P' j) v := by
        unfold dOut; rw [Finset.filter_union]; exact Finset.card_union_le _ _
      have hin : dIn (C.E j ∪ C.Q j ∪ layerBu b0 P' j) v ≤
          dIn (C.E j ∪ C.Q j) v + dIn (layerBu b0 P' j) v := by
        unfold dIn; rw [Finset.filter_union]; exact Finset.card_union_le _ _
      by_cases hpos : 0 < dOut (layerBu b0 P' j) v ∨ 0 < dIn (layerBu b0 P' j) v
      · have h0 := hlay_disj_EQ j v hpos
        have h1 := hlay_deg j v
        omega
      · have h2 := C.hEQ_vdisj j v hv
        omega
    hlayer_vc_card := by
      intro j c
      have hsub : (Vc c).filter (fun w => 0 < dOut (layerBu b0 P' j) w ∨ 0 < dIn (layerBu b0 P' j) w) ⊆
          Finset.univ.filter (fun w => 0 < dOut (layerBu b0 P' j) w ∨ 0 < dIn (layerBu b0 P' j) w) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      have h1 : ((Vc c).filter (fun w => 0 < dOut (layerBu b0 P' j) w ∨ 0 < dIn (layerBu b0 P' j) w)).card ≤
          2 * (layerBu b0 P' j).card :=
        le_trans (Finset.card_le_card hsub) (touched_card_le_two_mul_card _)
      have h1r : (((Vc c).filter (fun w => 0 < dOut (layerBu b0 P' j) w ∨ 0 < dIn (layerBu b0 P' j) w)).card : ℝ) ≤
          2 * ((layerBu b0 P' j).card : ℝ) := by exact_mod_cast h1
      have h2 := hlay_card j
      have hpos : (0 : ℝ) ≤ ρCA * d * (m : ℝ) := by positivity
      linarith
  }⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.CleanBu
