import Mathlib
import ErdosFaberLovasz.Impl.Thm39MergeT46.Main
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb.UnitPathShift
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb.GreedyHLeft
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb.ClusterBalance
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb.BfsExpansion
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb.AugmentCounting
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb.LayerClose

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbTauCoreStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham

section Main

private lemma card_V_eq_V0_add_Lm {V : Type} [Fintype V] [DecidableEq V]
    {L m : ℕ} {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_card : ∀ i, (Vc i).card = m)
    (hVc_disj : ∀ i j, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i, Disjoint V0 (Vc i))
    (hV_cov : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i) :
    Fintype.card V = V0.card + L * m := by
  have hunion : V0 ∪ Finset.univ.biUnion Vc = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hV_cov v
  have hdisj0 : Disjoint V0 (Finset.univ.biUnion Vc) := by
    rw [Finset.disjoint_left]; intro v hv0 hvbi
    rcases Finset.mem_biUnion.mp hvbi with ⟨i, _, hvi⟩
    exact Finset.disjoint_left.mp (hV0_disj i) hv0 hvi
  have hcard_bi : (Finset.univ.biUnion Vc).card = L * m := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hVc_disj i j hij)]
    simp [hVc_card]
  rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj0, hcard_bi]

/-- Pure-real helper deriving threshold bounds on `m`, `rE`, `s = rE / 2`, and `b0` from `n0 ≤ n`. -/
private lemma param_ceil_bounds {d η ν δ0 : ℝ} {L1 n0_T46 L m n rE b0 : ℕ}
    (hd0 : 0 < d) (hν0 : 0 < ν) (hL : 0 < L) (hLL1 : L ≤ L1) (hm_pos : 0 < m)
    (hρCA0 : 0 < closeRhoCA d (closeV3EtaChord d η ν))
    (hα0_pos : 0 < closeAlpha0 d (closeV3EtaChord d η ν))
    (hρE_pos : 0 < closeV3RhoE δ0 d η ν)
    (hn_le_2L1m : (n : ℝ) ≤ 2 * (L1 : ℝ) * (m : ℝ))
    (hN1 : Nat.ceil ((8 * (L1 : ℝ) * (n0_T46 : ℝ)) / d) ≤ n)
    (hN2 : Nat.ceil ((2048 * (L1 : ℝ)) /
      (closeRhoCA d (closeV3EtaChord d η ν) * d * closeAlpha0 d (closeV3EtaChord d η ν))) ≤ n)
    (hN3 : Nat.ceil ((160000 * (L1 : ℝ)) / closeV3RhoE δ0 d η ν) ≤ n)
    (hN4 : Nat.ceil ((4 * (10 : ℝ) ^ 10 * (L1 : ℝ)) /
      (d ^ 5 * (closeRhoCA d (closeV3EtaChord d η ν) * d ^ 4 * ν / (200000 * (L1 : ℝ))))) ≤ n)
    (hN5 : Nat.ceil ((6 * (10 : ℝ) ^ 43 * (L1 : ℝ) ^ 2) /
      (d ^ 26 * ν * (closeRhoCA d (closeV3EtaChord d η ν) * d ^ 4 * ν / (200000 * (L1 : ℝ))))) ≤ n)
    (hrE_lo : (closeV3RhoE δ0 d η ν / 4) * (m : ℝ) ≤ (rE : ℝ))
    (hrE_hi : (rE : ℝ) ≤ closeV3RhoE δ0 d η ν * (m : ℝ))
    (hrE2 : rE = 2 * (rE / 2))
    (hb0_ge : (closeRhoCA d (closeV3EtaChord d η ν) * d ^ 4 * ν / (200000 * (L : ℝ))) * (m : ℝ) ≤
      (b0 : ℝ)) :
    (n0_T46 : ℝ) ≤ (d / 4) * (m : ℝ) ∧
    (1 : ℝ) ≤ (closeRhoCA d (closeV3EtaChord d η ν) * d *
      closeAlpha0 d (closeV3EtaChord d η ν) / 1024) * (m : ℝ) ∧
    (rE : ℝ) ≤ (closeRhoCA d (closeV3EtaChord d η ν) * d *
      closeAlpha0 d (closeV3EtaChord d η ν) / 32768) * (m : ℝ) ∧
    (closeV3RhoE δ0 d η ν / 8) * (m : ℝ) ≤ ((rE / 2 : ℕ) : ℝ) ∧
    10000 ≤ rE / 2 ∧
    (2 : ℝ) ≤ (1 / (10 : ℝ) ^ 10) * d ^ 5 * (b0 : ℝ) ∧
    0 < b0 ∧
    (3 : ℝ) ≤ (1 / (10 : ℝ) ^ 43) * (d ^ 26 * ν / (L : ℝ)) * (b0 : ℝ) := by
  let ηc := closeV3EtaChord d η ν
  let ρE := closeV3RhoE δ0 d η ν
  let c_b0 := closeRhoCA d ηc * d ^ 4 * ν / (200000 * (L1 : ℝ))
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL_le_L1 : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
  have hL1_pos : (0 : ℝ) < (L1 : ℝ) := lt_of_lt_of_le hL_pos hL_le_L1
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hc_b0_pos : 0 < c_b0 := by positivity
  have hceil_bound : ∀ {A B : ℝ}, 0 < B → Nat.ceil (A / B) ≤ n →
      A ≤ B * (2 * (L1 : ℝ) * (m : ℝ)) := by
    intro A B hB hle
    have h1 : A / B ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
    have h2 : A ≤ B * (n : ℝ) := by linarith only [(div_le_iff₀ hB).mp h1]
    exact le_trans h2 (mul_le_mul_of_nonneg_left hn_le_2L1m (le_of_lt hB))
  have hn0_le : (n0_T46 : ℝ) ≤ (d / 4) * (m : ℝ) := by
    have h1 := hceil_bound hd0 hN1
    have h2 : (2 * (L1 : ℝ)) * (4 * (n0_T46 : ℝ)) ≤ (2 * (L1 : ℝ)) * (d * (m : ℝ)) := by
      linarith only [h1]
    have h3 := le_of_mul_le_mul_left h2 (by positivity)
    linarith only [h3]
  have hm_large : (1 : ℝ) ≤ (closeRhoCA d ηc * d * closeAlpha0 d ηc / 1024) * (m : ℝ) := by
    have hden : 0 < closeRhoCA d ηc * d * closeAlpha0 d ηc := by positivity
    have h1 := hceil_bound hden hN2
    have h2 : (2 * (L1 : ℝ)) * 1024 ≤
        (2 * (L1 : ℝ)) * (closeRhoCA d ηc * d * closeAlpha0 d ηc * (m : ℝ)) := by
      linarith only [h1]
    have h3 := le_of_mul_le_mul_left h2 (by positivity)
    linarith only [h3]
  have hrE_ub : (rE : ℝ) ≤ (closeRhoCA d ηc * d * closeAlpha0 d ηc / 32768) * (m : ℝ) := by
    have h1 : ρE ≤ closeNu0 d ηc / 16 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : closeNu0 d ηc ≤ closeRhoCA d ηc * d * closeAlpha0 d ηc / 4096 := min_le_right _ _
    have h3 : ρE ≤ closeRhoCA d ηc * d * closeAlpha0 d ηc / 32768 := by
      have hpos : 0 ≤ closeRhoCA d ηc * d * closeAlpha0 d ηc := by positivity
      linarith only [h1, h2, hpos]
    exact le_trans hrE_hi (mul_le_mul_of_nonneg_right h3 (le_of_lt hm_pos_r))
  have hs_real_ge : (ρE / 8) * (m : ℝ) ≤ ((rE / 2 : ℕ) : ℝ) := by
    have h2s : (rE : ℝ) = 2 * ((rE / 2 : ℕ) : ℝ) := by exact_mod_cast hrE2
    linarith only [hrE_lo, h2s]
  have hs_ge : 10000 ≤ rE / 2 := by
    have h1 := hceil_bound hρE_pos hN3
    have h2 : (2 * (L1 : ℝ)) * 80000 ≤ (2 * (L1 : ℝ)) * (ρE * (m : ℝ)) := by linarith only [h1]
    have h3 := le_of_mul_le_mul_left h2 (by positivity)
    have hsR : (10000 : ℝ) ≤ ((rE / 2 : ℕ) : ℝ) := by linarith only [h3, hs_real_ge]
    exact_mod_cast hsR
  have hb0_ge_cb0 : c_b0 * (m : ℝ) ≤ (b0 : ℝ) := by
    have hdiv : c_b0 ≤ closeRhoCA d ηc * d ^ 4 * ν / (200000 * (L : ℝ)) := by
      dsimp only [c_b0]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hL_le_L1])
    exact le_trans (mul_le_mul_of_nonneg_right hdiv (le_of_lt hm_pos_r)) hb0_ge
  have h2_le : (2 : ℝ) ≤ (1 / (10 : ℝ) ^ 10) * d ^ 5 * (b0 : ℝ) := by
    have hden : 0 < d ^ 5 * c_b0 := by positivity
    have h1 := hceil_bound hden hN4
    have h2 : (2 * (L1 : ℝ)) * (2 * (10 : ℝ) ^ 10) ≤
        (2 * (L1 : ℝ)) * (d ^ 5 * c_b0 * (m : ℝ)) := by linarith only [h1]
    have h3 := le_of_mul_le_mul_left h2 (by positivity)
    have h4 : d ^ 5 * c_b0 * (m : ℝ) ≤ d ^ 5 * (b0 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hb0_ge_cb0 (pow_nonneg (le_of_lt hd0) 5)
      have hrew : d ^ 5 * (c_b0 * (m : ℝ)) = d ^ 5 * c_b0 * (m : ℝ) := by ring
      linarith only [hmul, hrew]
    linarith only [h3, h4]
  have hb0_pos : 0 < b0 := by
    have hb0R : (0 : ℝ) < (b0 : ℝ) := by
      by_contra hle
      push_neg at hle
      have hmul : (1 / (10 : ℝ) ^ 10) * d ^ 5 * (b0 : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      linarith only [h2_le, hmul]
    exact_mod_cast hb0R
  have h3_L : (3 : ℝ) ≤ (1 / (10 : ℝ) ^ 43) * (d ^ 26 * ν / (L : ℝ)) * (b0 : ℝ) := by
    have hden : 0 < d ^ 26 * ν * c_b0 := by positivity
    have h1 := hceil_bound hden hN5
    have h2 : (2 * (L1 : ℝ)) * (3 * (10 : ℝ) ^ 43 * (L1 : ℝ)) ≤
        (2 * (L1 : ℝ)) * (d ^ 26 * ν * c_b0 * (m : ℝ)) := by linarith only [h1]
    have h3 := le_of_mul_le_mul_left h2 (by positivity)
    have h4 : d ^ 26 * ν * c_b0 * (m : ℝ) ≤ d ^ 26 * ν * (b0 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hb0_ge_cb0 (by positivity : (0 : ℝ) ≤ d ^ 26 * ν)
      have hrew : d ^ 26 * ν * (c_b0 * (m : ℝ)) = d ^ 26 * ν * c_b0 * (m : ℝ) := by ring
      linarith only [hmul, hrew]
    have h5 : 3 * (10 : ℝ) ^ 43 * (L1 : ℝ) ≤ d ^ 26 * ν * (b0 : ℝ) := by linarith only [h3, h4]
    have h3_L1 : (3 : ℝ) ≤ (1 / (10 : ℝ) ^ 43) * (d ^ 26 * ν / (L1 : ℝ)) * (b0 : ℝ) := by
      rw [show (1 / (10 : ℝ) ^ 43) * (d ^ 26 * ν / (L1 : ℝ)) * (b0 : ℝ) =
        (d ^ 26 * ν * (b0 : ℝ)) / ((10 : ℝ) ^ 43 * (L1 : ℝ)) by ring, le_div_iff₀ (by positivity)]
      linarith only [h5]
    have hdiv : d ^ 26 * ν / (L1 : ℝ) ≤ d ^ 26 * ν / (L : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hL_pos hL_le_L1
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 1 / (10 : ℝ) ^ 43))
      (Nat.cast_nonneg b0)
    linarith only [h3_L1, hmul]
  exact ⟨hn0_le, hm_large, hrE_ub, hs_real_ge, hs_ge, h2_le, hb0_pos, h3_L⟩

/-- Pure-real helper deriving the `k_left` and `K_H` bounds from `hk_left_le`. -/
private lemma param_kleft_KH_bounds {d η ν δ0 : ℝ} {L1 L m s b0 k_left Hcard : ℕ}
    (hd0 : 0 < d) (hd1 : d < 1) (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hη0 : 0 < η)
    (hL : 0 < L) (hLL1 : L ≤ L1) (hm_pos : 0 < m)
    (hρCA0 : 0 < closeRhoCA d (closeV3EtaChord d η ν))
    (hρE_pos : 0 < closeV3RhoE δ0 d η ν)
    (hs_real_ge : (closeV3RhoE δ0 d η ν / 8) * (m : ℝ) ≤ (s : ℝ))
    (hs_ge : 10000 ≤ s)
    (hb0_ge : (closeRhoCA d (closeV3EtaChord d η ν) * d ^ 4 * ν / (200000 * (L : ℝ))) * (m : ℝ) ≤
      (b0 : ℝ))
    (h3_L : (3 : ℝ) ≤ (1 / (10 : ℝ) ^ 43) * (d ^ 26 * ν / (L : ℝ)) * (b0 : ℝ))
    (hk_left_le : (k_left : ℝ) ≤ closeV3RhoPG δ0 d η ν L1 * (m : ℝ))
    (hHcard : Hcard = L * m * k_left) :
    let K_H := (20 * Hcard) / s + 1
    (k_left : ℝ) ≤ (1 / (10 : ℝ) ^ 10) * (s : ℝ) ∧
    4 * k_left ≤ s / 10 ∧
    ((K_H + 1 : ℕ) : ℝ) ≤ (1 / (10 : ℝ) ^ 42) * (d ^ 26 * ν / (L : ℝ)) * (b0 : ℝ) ∧
    (K_H : ℝ) ≤ (1 / (10 : ℝ) ^ 20) * d ^ 5 * (b0 : ℝ) ∧
    K_H ≤ b0 := by
  let ηc := closeV3EtaChord d η ν
  let ρE := closeV3RhoE δ0 d η ν
  let K_H := (20 * Hcard) / s + 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL_le_L1 : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
  have hL1_pos : (0 : ℝ) < (L1 : ℝ) := lt_of_lt_of_le hL_pos hL_le_L1
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hb0_nn : (0 : ℝ) ≤ (b0 : ℝ) := Nat.cast_nonneg b0
  have hρPG_le : closeV3RhoPG δ0 d η ν L1 ≤
      ρE * closeRhoCA d ηc * d ^ 30 * ν ^ 2 / ((10 : ℝ) ^ 50 * (L1 : ℝ) ^ 3) := by
    unfold closeV3RhoPG
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hρPG_nn : 0 ≤ closeV3RhoPG δ0 d η ν L1 := by
    unfold closeV3RhoPG
    exact le_min (by positivity) (le_min (by positivity) (le_min (by positivity)
      (le_min (by positivity) (by positivity))))
  have hk_bd : (k_left : ℝ) ≤ (1 / (10 : ℝ) ^ 10) * (s : ℝ) := by
    have hρCA_le1 : closeRhoCA d ηc ≤ 1 := le_trans (min_le_right _ _) (by linarith only [hd1])
    have hd30_le1 : d ^ 30 ≤ 1 := pow_le_one₀ (le_of_lt hd0) (le_of_lt hd1)
    have hν2_le1 : ν ^ 2 ≤ 1 := pow_le_one₀ (le_of_lt hν0) hν1
    have hL13_ge1 : (1 : ℝ) ≤ (L1 : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L1))
    have hprod_le1 : closeRhoCA d ηc * d ^ 30 * ν ^ 2 ≤ 1 := by
      have h1 : closeRhoCA d ηc * d ^ 30 ≤ 1 := by
        have := mul_le_mul hρCA_le1 hd30_le1 (pow_nonneg (le_of_lt hd0) 30) zero_le_one
        linarith only [this]
      have h2 := mul_le_mul h1 hν2_le1 (pow_nonneg (le_of_lt hν0) 2) zero_le_one
      linarith only [h2]
    have hnum : ρE * closeRhoCA d ηc * d ^ 30 * ν ^ 2 ≤ ρE := by
      have hmul := mul_le_mul_of_nonneg_left hprod_le1 (le_of_lt hρE_pos)
      have hrew : ρE * (closeRhoCA d ηc * d ^ 30 * ν ^ 2) = ρE * closeRhoCA d ηc * d ^ 30 * ν ^ 2 := by ring
      linarith only [hmul, hrew]
    have hρPG_tiny : closeV3RhoPG δ0 d η ν L1 ≤ ρE / (10 : ℝ) ^ 50 := by
      refine le_trans hρPG_le ?_
      have h1 : ρE * closeRhoCA d ηc * d ^ 30 * ν ^ 2 / ((10 : ℝ) ^ 50 * (L1 : ℝ) ^ 3) ≤
          ρE * closeRhoCA d ηc * d ^ 30 * ν ^ 2 / (10 : ℝ) ^ 50 := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have := mul_le_mul_of_nonneg_left hL13_ge1 (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 50)
        linarith only [this]
      have h2 : ρE * closeRhoCA d ηc * d ^ 30 * ν ^ 2 / (10 : ℝ) ^ 50 ≤ ρE / (10 : ℝ) ^ 50 :=
        div_le_div_of_nonneg_right hnum (by positivity)
      linarith only [h1, h2]
    have hk1 : (k_left : ℝ) ≤ (ρE / (10 : ℝ) ^ 50) * (m : ℝ) :=
      le_trans hk_left_le (mul_le_mul_of_nonneg_right hρPG_tiny (le_of_lt hm_pos_r))
    have hρEm_nn : (0 : ℝ) ≤ ρE * (m : ℝ) := by positivity
    linarith only [hk1, hs_real_ge, hρEm_nn]
  have hk_small : 4 * k_left ≤ s / 10 := by
    have hsR : (10000 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
    have h1 : (4 * k_left : ℝ) ≤ (s : ℝ) / 10 - 1 := by linarith only [hk_bd, hsR]
    have h2 : ((s / 10 : ℕ) : ℝ) ≥ (s : ℝ) / 10 - 1 := by
      have hdm := Nat.div_add_mod s 10
      have hlt := Nat.mod_lt s (by omega : 0 < 10)
      have hR : (10 : ℝ) * ((s / 10 : ℕ) : ℝ) + ((s % 10 : ℕ) : ℝ) = (s : ℝ) := by
        exact_mod_cast hdm
      have hmR : ((s % 10 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (by omega : s % 10 ≤ 9)
      linarith only [hR, hmR]
    have h3 : ((4 * k_left : ℕ) : ℝ) ≤ ((s / 10 : ℕ) : ℝ) := by
      push_cast; linarith only [h1, h2]
    exact_mod_cast h3
  have hKH_b0 : ((K_H + 1 : ℕ) : ℝ) ≤ (1 / (10 : ℝ) ^ 42) * (d ^ 26 * ν / (L : ℝ)) * (b0 : ℝ) := by
    have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hdiv_le : (((20 * Hcard) / s : ℕ) : ℝ) ≤ (20 * (Hcard : ℝ)) / (s : ℝ) := by
      rw [le_div_iff₀ hs_posR]
      have h1 : ((20 * Hcard) / s) * s ≤ 20 * Hcard := Nat.div_mul_le_self _ _
      exact_mod_cast h1
    have hfrac1 : (20 * (Hcard : ℝ)) / (s : ℝ) ≤
        (160 * (L : ℝ) * closeV3RhoPG δ0 d η ν L1 / ρE) * (m : ℝ) := by
      rw [hHcard, Nat.cast_mul, Nat.cast_mul, div_le_iff₀ hs_posR]
      have h1 : 20 * ((L : ℝ) * (m : ℝ) * (k_left : ℝ)) ≤
          20 * ((L : ℝ) * (m : ℝ) * (closeV3RhoPG δ0 d η ν L1 * (m : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_left hk_left_le (by positivity : (0 : ℝ) ≤ 20 * ((L : ℝ) * (m : ℝ)))
        have hrew1 : 20 * ((L : ℝ) * (m : ℝ)) * (k_left : ℝ) = 20 * ((L : ℝ) * (m : ℝ) * (k_left : ℝ)) := by ring
        have hrew2 : 20 * ((L : ℝ) * (m : ℝ)) * (closeV3RhoPG δ0 d η ν L1 * (m : ℝ)) =
            20 * ((L : ℝ) * (m : ℝ) * (closeV3RhoPG δ0 d η ν L1 * (m : ℝ))) := by ring
        linarith only [hmul, hrew1, hrew2]
      have h2 : (160 * (L : ℝ) * closeV3RhoPG δ0 d η ν L1 / ρE) * (m : ℝ) * ((ρE / 8) * (m : ℝ)) =
          20 * ((L : ℝ) * (m : ℝ) * (closeV3RhoPG δ0 d η ν L1 * (m : ℝ))) := by
        field_simp; ring
      have h3 : (160 * (L : ℝ) * closeV3RhoPG δ0 d η ν L1 / ρE) * (m : ℝ) * ((ρE / 8) * (m : ℝ)) ≤
          (160 * (L : ℝ) * closeV3RhoPG δ0 d η ν L1 / ρE) * (m : ℝ) * (s : ℝ) :=
        mul_le_mul_of_nonneg_left hs_real_ge (by positivity)
      linarith only [h1, h2, h3]
    have hfrac2 : (160 * (L : ℝ) * closeV3RhoPG δ0 d η ν L1 / ρE) * (m : ℝ) ≤
        (32 / (10 : ℝ) ^ 44) * (d ^ 26 * ν / (L : ℝ)) * (b0 : ℝ) := by
      have h1 : (160 * (L : ℝ) * closeV3RhoPG δ0 d η ν L1 / ρE) * (m : ℝ) ≤
          (160 * (L : ℝ) * (ρE * closeRhoCA d ηc * d ^ 30 * ν ^ 2 / ((10 : ℝ) ^ 50 * (L1 : ℝ) ^ 3)) / ρE) * (m : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hm_pos_r)
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hρE_pos)
        exact mul_le_mul_of_nonneg_left hρPG_le (by positivity)
      have hsimp : (160 * (L : ℝ) * (ρE * closeRhoCA d ηc * d ^ 30 * ν ^ 2 / ((10 : ℝ) ^ 50 * (L1 : ℝ) ^ 3)) / ρE) * (m : ℝ) =
          (32 / (10 : ℝ) ^ 44) * ((L : ℝ) ^ 2 / (L1 : ℝ) ^ 3) * (d ^ 26 * ν) *
            ((closeRhoCA d ηc * d ^ 4 * ν / (200000 * (L : ℝ))) * (m : ℝ)) := by
        field_simp; ring
      have hLratio : (L : ℝ) ^ 2 / (L1 : ℝ) ^ 3 ≤ 1 / (L : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hL_pos]
        have h3 : (L : ℝ) ^ 3 ≤ (L1 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hL_pos) hL_le_L1 3
        have hrew : (L : ℝ) ^ 2 * (L : ℝ) = (L : ℝ) ^ 3 := by ring
        linarith only [h3, hrew]
      have hpart1 : (32 / (10 : ℝ) ^ 44) * ((L : ℝ) ^ 2 / (L1 : ℝ) ^ 3) * (d ^ 26 * ν) ≤
          (32 / (10 : ℝ) ^ 44) * (1 / (L : ℝ)) * (d ^ 26 * ν) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLratio (by positivity : (0 : ℝ) ≤ 32 / (10 : ℝ) ^ 44))
          (by positivity)
      have h2 := mul_le_mul hpart1 hb0_ge (by positivity) (by positivity)
      have hsimp2 : (32 / (10 : ℝ) ^ 44) * (1 / (L : ℝ)) * (d ^ 26 * ν) * (b0 : ℝ) =
          (32 / (10 : ℝ) ^ 44) * (d ^ 26 * ν / (L : ℝ)) * (b0 : ℝ) := by ring
      linarith only [h1, hsimp, h2, hsimp2]
    have hcast : ((K_H + 1 : ℕ) : ℝ) = (((20 * Hcard) / s : ℕ) : ℝ) + 2 := by
      dsimp only [K_H]; push_cast; ring
    have hpos_rhs : (0 : ℝ) ≤ (d ^ 26 * ν / (L : ℝ)) * (b0 : ℝ) := by positivity
    linarith only [hcast, hdiv_le, hfrac1, hfrac2, h3_L, hpos_rhs]
  have hKH_small : (K_H : ℝ) ≤ (1 / (10 : ℝ) ^ 20) * d ^ 5 * (b0 : ℝ) := by
    have h1 : (K_H : ℝ) ≤ ((K_H + 1 : ℕ) : ℝ) := by push_cast; linarith only []
    have hd26_le : d ^ 26 ≤ d ^ 5 := by
      have h21 : d ^ 21 ≤ 1 := pow_le_one₀ (le_of_lt hd0) (le_of_lt hd1)
      have hmul := mul_le_mul_of_nonneg_left h21 (pow_nonneg (le_of_lt hd0) 5)
      have hpow : d ^ 5 * d ^ 21 = d ^ 26 := by ring
      linarith only [hmul, hpow]
    have hdiv_le : ν / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (le_trans hν1 (by exact_mod_cast hL))
    have hstep1 : d ^ 26 * ν / (L : ℝ) ≤ d ^ 5 := by
      have hmul := mul_le_mul_of_nonneg_left hdiv_le (pow_nonneg (le_of_lt hd0) 26)
      have hrew : d ^ 26 * ν / (L : ℝ) = d ^ 26 * (ν / (L : ℝ)) := by ring
      linarith only [hmul, hrew, hd26_le]
    have hstep2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hstep1 (by positivity : (0 : ℝ) ≤ 1 / (10 : ℝ) ^ 42)) hb0_nn
    have hd5b_nn : (0 : ℝ) ≤ d ^ 5 * (b0 : ℝ) := by positivity
    linarith only [h1, hKH_b0, hstep2, hd5b_nn]
  have hKH_le_b0 : K_H ≤ b0 := by
    have hd5_le : d ^ 5 ≤ 1 := pow_le_one₀ (le_of_lt hd0) (le_of_lt hd1)
    have hd5_b0 : d ^ 5 * (b0 : ℝ) ≤ (b0 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hd5_le hb0_nn
      linarith only [this]
    have hR : (K_H : ℝ) ≤ (b0 : ℝ) := by linarith only [hKH_small, hd5_b0, hb0_nn]
    exact_mod_cast hR
  exact ⟨hk_bd, hk_small, hKH_b0, hKH_small, hKH_le_b0⟩

/-- **Main Theorem (`EFL_HC_S9_CLOSE_NO_V0_ABSORB`)**: absorbs any `V0`-isolated `k_left`-regular
subdigraph `H_left ⊆ D \ (Bc ∪ C'.Be ∪ C'.Bq ∪ C'.Bu)` (`k_left ≤ closeV3RhoPG * m`) into `rE`
directed Hamilton cycles of `(CA_chord \ H1) ∪ H_left`, leaving a `(rCA_chord - rE + k_left)`-regular
pure cyclic blow-up `H1 ⊆ Bc`. -/
theorem no_v0_absorb : NoV0ChordAbsorbStatement := by
  intro α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ0 hδ1 d hd0 hd1
  refine ⟨7, le_rfl, min (δ0 / 4) (d / 32), lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_left _ _, ?_⟩
  intro L1 hL1 η hη0 hηδ
  have hν1 : ν ≤ 1 := by linarith only [hντ, hτ6]
  let ηc : ℝ := closeV3EtaChord d η ν
  have hηc0 : 0 < ηc := by
    dsimp only [ηc]; unfold closeV3EtaChord
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨hρCA0, _, _⟩ := closeRhoCA_pos_lt hd0 hd1 hηc0
  obtain ⟨hα0', hα1', hν0', hντ', h100τ'⟩ := hamParams_valid hd0 hd1 hηc0
  have hτ0_pos : 0 < closeTau0 d ηc := by unfold closeTau0; positivity
  have hnu0_pos : 0 < closeNu0 d ηc := lt_min (by positivity) (by positivity)
  let ρE : ℝ := closeV3RhoE δ0 d η ν
  have hρE_pos : 0 < ρE := by
    dsimp only [ρE]; unfold closeV3RhoE closeRhoE
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  let c_b0 : ℝ := closeRhoCA d ηc * d ^ 4 * ν / (200000 * (L1 : ℝ))
  obtain ⟨n0_T46, hn0_T46_3, hT46_raw⟩ :=
    ErdosFaberLovasz.Impl.Thm39MergeT46.Main.theorem46
      (closeAlpha0 d ηc) (hamNuT46 d ηc) (closeTau0 d ηc) hα0' hα1' hν0' hντ' h100τ'
  let N1 : ℕ := Nat.ceil ((8 * (L1 : ℝ) * (n0_T46 : ℝ)) / d)
  let N2 : ℕ := Nat.ceil ((2048 * (L1 : ℝ)) / (closeRhoCA d ηc * d * closeAlpha0 d ηc))
  let N3 : ℕ := Nat.ceil ((160000 * (L1 : ℝ)) / ρE)
  let N4 : ℕ := Nat.ceil ((4 * (10 : ℝ) ^ 10 * (L1 : ℝ)) / (d ^ 5 * c_b0))
  let N5 : ℕ := Nat.ceil ((6 * (10 : ℝ) ^ 43 * (L1 : ℝ) ^ 2) / (d ^ 26 * ν * c_b0))
  let n0 : ℕ := max 3 (max N1 (max N2 (max N3 (max N4 N5))))
  refine ⟨n0, le_max_left _ _, ?_⟩
  intro n hn V _ _ hcardV D hDloop _ r _ _ ε _ hεle
    V0 L m Vc R hL0 hLL1 hSetup _ _ γ _ _ rE ℓ0 U hrE_lo hrE_hi
    C' b0 PB Bc rCA_chord hCert k_left hk_left_le H_left hHsub hHdisj hH_V0 hH_reg
  have hL : 0 < L := by omega
  have hL2 : 2 ≤ L := by omega
  have hn3 : 3 ≤ Fintype.card V := by rw [hcardV]; exact le_trans (le_max_left _ _) hn
  have hε_d32 : ε ≤ d / 32 := le_trans hεle (min_le_right _ _)
  have hε_quarter : ε ≤ 1 / 4 := by linarith only [hε_d32, hd1]
  obtain ⟨hm_pos, hVc_card, hVc_disj, hV0_disj, hV0_card, hV_cov,
    _, _, _, hR_reg, hR_cyc, _, _⟩ := hSetup
  have hVcard_eq : n = V0.card + L * m := by
    rw [← hcardV]; exact card_V_eq_V0_add_Lm hVc_card hVc_disj hV0_disj hV_cov
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hL_le_L1 : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
  have hn_le_2L1m : (n : ℝ) ≤ 2 * (L1 : ℝ) * (m : ℝ) := by
    have h1 : (n : ℝ) = (V0.card : ℝ) + (L : ℝ) * (m : ℝ) := by exact_mod_cast hVcard_eq
    have h2 : (V0.card : ℝ) ≤ (1 / 4) * (n : ℝ) := by
      rw [hcardV] at hV0_card
      exact le_trans hV0_card (mul_le_mul_of_nonneg_right hε_quarter (by positivity))
    have h3 : (L : ℝ) * (m : ℝ) ≤ (L1 : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hL_le_L1 (le_of_lt hm_pos_r)
    linarith only [h1, h2, h3]
  have hN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hN2 : N2 ≤ n := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hN3 : N3 ≤ n := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hN4 : N4 ≤ n := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))) hn
  have hN5 : N5 ≤ n := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))) hn
  obtain ⟨hn0_le, hm_large, hrE_ub, hs_real_ge, hs_ge, h2_le, hb0_pos, h3_L⟩ :=
    param_ceil_bounds hd0 hν0 hL hLL1 hm_pos hρCA0 hα0' hρE_pos hn_le_2L1m
      hN1 hN2 hN3 hN4 hN5 hrE_lo hrE_hi (rE_eq_two_mul_half C').1 PB.hb0_ge
  have hHcard : H_left.card = L * m * k_left :=
    H_left_card_eq hVc_card hVc_disj hV0_disj hV_cov hH_V0 hH_reg
  obtain ⟨hk_bd, hk_small, hKH_b0, hKH_small, hKH_le_b0⟩ :=
    param_kleft_KH_bounds hd0 hd1 hν0 hν1 hη0 hL hLL1 hm_pos hρCA0 hρE_pos
      hs_real_ge hs_ge PB.hb0_ge h3_L hk_left_le hHcard
  -- Step (2): Greedy placement of `H_left` into prefix `[0, rE / 2)`.
  obtain ⟨H, hH_disj, hH_union, hH_card, hH_noV0, hH_vdisj⟩ :=
    greedy_place_H_left hDloop C' PB hHsub hH_V0 hH_reg (by omega) hk_small
  -- Step (3): Cluster-balancing demands (Kühn–Osthus Claims 1–4).
  obtain ⟨targetDemand, htarget_sum, htarget_dev, htarget_bal⟩ :=
    exists_balanced_chord_demands hL (by omega : 0 < rE / 2) U hVc_card hVc_disj hV0_disj hV_cov
      hH_reg hH_disj hH_union hH_noV0 hH_card hKH_le_b0
  -- Step (4): Unit-by-unit shortest-path augmenting transfers (Modules 4A + 4B + 4C).
  obtain ⟨st_fin, hV_fin, hcard_exact, hmove_fin⟩ :=
    augment_to_exact_targets hd0 hd1 hν0 hν1 hm_pos hb0_pos hs_ge hk_bd hKH_b0 h2_le
      hVc_card hV0_disj C' PB hH_reg hH_disj hH_union hH_card hH_vdisj
      targetDemand htarget_sum htarget_dev
  -- Step (5–6): Layer-by-layer closure via `Close.Ham.close_single_layer`.
  have hT46 : ∀ {W : Type} [Fintype W] [DecidableEq W], n0_T46 ≤ Fintype.card W →
      ∀ G : Finset (W × W), IsLooplessDigraph G →
        IsRobustOutExpander (hamNuT46 d ηc) (closeTau0 d ηc) G →
        (∀ v : W, closeAlpha0 d ηc * (Fintype.card W : ℝ) ≤ (dOut G v : ℝ) ∧
          closeAlpha0 d ηc * (Fintype.card W : ℝ) ≤ (dIn G v : ℝ)) →
        ∃ C : Finset (W × W), IsDirHamiltonCycle G C :=
    fun {W} _ _ hW G => hT46_raw (Fintype.card W) hW rfl G
  exact close_all_layers hL2 hm_pos hd0 hd1 hηc0 hν0 hν1 hε_d32 hn3 hn0_le hn0_T46_3
    hm_large hrE_ub hKH_small hVc_card hVc_disj hV0_disj hV_cov
    (fun i => hR_reg (i, cycSucc hL i) (hR_cyc i)) C' PB hCert hHdisj hH_reg
    hH_disj hH_union hH_noV0 hH_card htarget_bal hV_fin hcard_exact hmove_fin hT46

end Main

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb
