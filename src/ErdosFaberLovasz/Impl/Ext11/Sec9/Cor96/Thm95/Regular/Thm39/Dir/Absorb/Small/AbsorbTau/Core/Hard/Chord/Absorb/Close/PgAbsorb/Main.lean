import Mathlib
import ErdosFaberLovasz.Impl.Thm39MergeT46.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Seq.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb.AllBlocks
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb.BalanceAll
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb.LayerClose

/-!
# Proof of `PgAbsorbStatement` (`EFL_HC_S9_CLOSE_PG_ABSORB`)

Executes Kühn–Osthus §8 Lemmas 8.1, 8.3, 8.4 & Corollary 8.5 on `PG ∪ H`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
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
    rw [Finset.card_biUnion (fun i _ j _ hij => hVc_disj i j hij)]; simp [hVc_card]
  rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj0, hcard_bi]

private lemma closeV3_params_pos {δ0 d η ν : ℝ} {L1 : ℕ}
    (hδ0 : 0 < δ0) (hd0 : 0 < d) (hd1 : d < 1) (hη0 : 0 < η) (hν0 : 0 < ν) (hL1 : 1 ≤ L1) :
    0 < closeV3EtaChord d η ν ∧
    0 < closeV3RhoPG δ0 d η ν L1 ∧
    0 < closeV3EtaPE δ0 d η ν L1 ∧
    0 < closeV3DR δ0 d η ν L1 := by
  have hηc : 0 < closeV3EtaChord d η ν :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨hρCA, _, _⟩ := closeRhoCA_pos_lt hd0 hd1 hηc
  have hα0 : 0 < closeAlpha0 d (closeV3EtaChord d η ν) := by unfold closeAlpha0; positivity
  have hτ0 : 0 < closeTau0 d (closeV3EtaChord d η ν) := by unfold closeTau0; positivity
  have hnu0 : 0 < closeNu0 d (closeV3EtaChord d η ν) := lt_min (by positivity) (by positivity)
  have hρE : 0 < closeRhoE δ0 d (closeV3EtaChord d η ν) := by
    unfold closeRhoE
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hL1_pos : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast (show 0 < L1 by omega)
  have hρPG : 0 < closeV3RhoPG δ0 d η ν L1 := by
    unfold closeV3RhoPG
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have hηPE : 0 < closeV3EtaPE δ0 d η ν L1 := by unfold closeV3EtaPE; positivity
  have hdR : 0 < closeV3DR δ0 d η ν L1 := by unfold closeV3DR; positivity
  exact ⟨hηc, hρPG, hηPE, hdR⟩

private lemma sPE_bounds {ν : ℝ} (hν0 : 0 < ν) (hν6 : ν ≤ 1 / 6) :
    239 ≤ closeV3SPEBlocks ν ∧ (16800 : ℝ) / (ν * (closeV3SPE ν : ℝ)) ≤ ν / 8 := by
  constructor
  · have hνsq : ν ^ 2 ≤ 1 / 36 := by nlinarith
    have hdiv : (239 : ℝ) ≤ 2000000 / ν ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ν ^ 2)]; nlinarith
    have hceil : 239 ≤ Nat.ceil (2000000 / ν ^ 2) := by
      exact_mod_cast le_trans hdiv (Nat.le_ceil _)
    exact le_trans hceil (le_max_right _ _)
  · have hceil_nat : Nat.ceil (2000000 / ν ^ 2) ≤ closeV3SPEBlocks ν :=
      le_max_right 100 (Nat.ceil (2000000 / ν ^ 2))
    have hceil : 2000000 / ν ^ 2 ≤ (closeV3SPEBlocks ν : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hceil_nat)
    have hsPE_ge : (100000000 : ℝ) / ν ^ 2 ≤ (closeV3SPE ν : ℝ) := by
      have h1 : (closeV3SPE ν : ℝ) = 50 * (closeV3SPEBlocks ν : ℝ) + 1 := by
        unfold closeV3SPE; push_cast; ring
      have h2 : 50 * (2000000 / ν ^ 2) = 100000000 / ν ^ 2 := by ring
      linarith
    have hmul : (100000000 : ℝ) / ν ≤ ν * (closeV3SPE ν : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hsPE_ge (le_of_lt hν0)
      have h2 : ν * ((100000000 : ℝ) / ν ^ 2) = 100000000 / ν := by field_simp; ring
      linarith
    have hs_pos : 0 < closeV3SPE ν := by unfold closeV3SPE; omega
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ν * (closeV3SPE ν : ℝ))]
    have h3 : (ν / 8) * (100000000 / ν) = 12500000 := by field_simp; ring
    have h4 := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ ν / 8 by positivity)
    linarith

private lemma n_tot_bounds {δ0 d η ν : ℝ} {L1 m n r_max k : ℕ}
    (hd0 : 0 < d) (hd1 : d < 1) (hL1_pos : (0 : ℝ) < (L1 : ℝ)) (hm_pos : (0 : ℝ) < (m : ℝ))
    (hηPE_pos : 0 < closeV3EtaPE δ0 d η ν L1) (hdR_pos : 0 < closeV3DR δ0 d η ν L1)
    (hn_le : (n : ℝ) ≤ 2 * (L1 : ℝ) * (m : ℝ))
    (hr_max_le : (r_max : ℝ) ≤ closeV3GammaMax δ0 d η ν L1 * (n : ℝ)) (hkr : k ≤ r_max) :
    let sPE := closeV3SPE ν
    let d' := d / 2
    let ηPE := closeV3EtaPE δ0 d η ν L1
    let dR := closeV3DR δ0 d η ν L1
    let N_tot := r_max * (sPE - 1) + k
    (N_tot : ℝ) < (dR * d / 20) * (m : ℝ) ∧
    (N_tot : ℝ) ≤ (closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE / 32768) * (m : ℝ) := by
  intro sPE d' ηPE dR N_tot
  have hsPE_pos : 0 < sPE := by unfold sPE closeV3SPE; omega
  have hN_le_prod : (N_tot : ℝ) ≤ (r_max : ℝ) * (sPE : ℝ) := by
    have h1 : N_tot ≤ r_max * sPE := by
      have hs1 : sPE - 1 + 1 = sPE := by omega
      calc N_tot = r_max * (sPE - 1) + k := rfl
        _ ≤ r_max * (sPE - 1) + r_max := by omega
        _ = r_max * (sPE - 1 + 1) := by ring
        _ = r_max * sPE := by rw [hs1]
    exact_mod_cast h1
  have hs_ne : (sPE : ℝ) ≠ 0 := by positivity
  have hL_ne : (L1 : ℝ) ≠ 0 := ne_of_gt hL1_pos
  constructor
  · have hγ1 : closeV3GammaMax δ0 d η ν L1 ≤ dR * d / (20000 * (sPE : ℝ) * (L1 : ℝ)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h1 : (r_max : ℝ) ≤ (dR * d / (20000 * (sPE : ℝ) * (L1 : ℝ))) * (2 * (L1 : ℝ) * (m : ℝ)) :=
      le_trans hr_max_le (le_trans (mul_le_mul_of_nonneg_right hγ1 (Nat.cast_nonneg n))
        (mul_le_mul_of_nonneg_left hn_le (by positivity)))
    have h2 : ((dR * d / (20000 * (sPE : ℝ) * (L1 : ℝ))) * (2 * (L1 : ℝ) * (m : ℝ))) * (sPE : ℝ) =
        (dR * d / 10000) * (m : ℝ) := by field_simp; ring
    have h3 : (r_max : ℝ) * (sPE : ℝ) ≤ (dR * d / 10000) * (m : ℝ) := by
      calc (r_max : ℝ) * (sPE : ℝ)
          ≤ ((dR * d / (20000 * (sPE : ℝ) * (L1 : ℝ))) * (2 * (L1 : ℝ) * (m : ℝ))) * (sPE : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (dR * d / 10000) * (m : ℝ) := h2
    have hpos : 0 < dR * d * (m : ℝ) := by positivity
    linarith
  · have hd'0 : 0 < d' := by dsimp [d']; linarith
    have hd'1 : d' < 1 := by dsimp [d']; linarith
    obtain ⟨hρPE_pos, _, _⟩ := closeRhoCA_pos_lt hd'0 hd'1 hηPE_pos
    have hα0_pos : 0 < closeAlpha0 d' ηPE := by unfold closeAlpha0; positivity
    have hγ2 : closeV3GammaMax δ0 d η ν L1 ≤
        closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE / (131072 * (sPE : ℝ) * (L1 : ℝ)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have h1 : (r_max : ℝ) ≤
        (closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE / (131072 * (sPE : ℝ) * (L1 : ℝ))) * (2 * (L1 : ℝ) * (m : ℝ)) :=
      le_trans hr_max_le (le_trans (mul_le_mul_of_nonneg_right hγ2 (Nat.cast_nonneg n))
        (mul_le_mul_of_nonneg_left hn_le (by positivity)))
    have h2 : ((closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE / (131072 * (sPE : ℝ) * (L1 : ℝ))) *
        (2 * (L1 : ℝ) * (m : ℝ))) * (sPE : ℝ) =
        (closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE / 65536) * (m : ℝ) := by field_simp; ring
    have h3 : (r_max : ℝ) * (sPE : ℝ) ≤ (closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE / 65536) * (m : ℝ) := by
      calc (r_max : ℝ) * (sPE : ℝ)
          ≤ ((closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE / (131072 * (sPE : ℝ) * (L1 : ℝ))) *
              (2 * (L1 : ℝ) * (m : ℝ))) * (sPE : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE / 65536) * (m : ℝ) := h2
    have hpos : 0 < closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE * (m : ℝ) := by positivity
    linarith

private lemma max6_bounds {a b c d e f n : ℕ}
    (h : max a (max b (max c (max d (max e f)))) ≤ n) :
    a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n ∧ e ≤ n ∧ f ≤ n := by
  omega

theorem pg_absorb : PgAbsorbStatement := by
  intro hCB_stmt α hα0 hα1 τ _hτ0 hτα hτ6 ν hν0 hντ δ0 hδ0 hδ1 d hd0 hd1
  obtain ⟨Lc, hLc7, hcs_raw⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Seq.chord_sequence
      α ν τ hα0 hα1 hν0 hντ hτα hτ6
  set sPE : ℕ := closeV3SPE ν
  have hsPE_pos : 0 < sPE := by unfold sPE closeV3SPE; omega
  obtain ⟨hB_ge, hsPE_bound⟩ := sPE_bounds hν0 (le_trans hντ hτ6)
  set ε0 : ℝ := min (δ0 / 4) (min (1 / (2 * (sPE : ℝ))) (d / 256))
  have hε0_pos : 0 < ε0 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε0_δ : ε0 ≤ δ0 / 4 := min_le_left _ _
  refine ⟨Lc, hLc7, ε0, hε0_pos, lt_of_le_of_lt hε0_δ (by linarith only [hδ1]), hε0_δ, ?_⟩
  intro L1 hL1 η hη0 _hηδ
  set d' : ℝ := d / 2
  have hd'0 : 0 < d' := by dsimp [d']; linarith only [hd0]
  have hd'1 : d' < 1 := by dsimp [d']; linarith only [hd0, hd1]
  set ηPE : ℝ := closeV3EtaPE δ0 d η ν L1
  set dR : ℝ := closeV3DR δ0 d η ν L1
  have hL1_ge1 : 1 ≤ L1 := le_trans (by omega : 1 ≤ Lc) hL1
  obtain ⟨_, _, hηPE_pos, hdR_pos⟩ := closeV3_params_pos hδ0 hd0 hd1 hη0 hν0 hL1_ge1
  obtain ⟨hρPE_pos, _, _⟩ := closeRhoCA_pos_lt hd'0 hd'1 hηPE_pos
  obtain ⟨hα0', hα1', hν0', hντ', h100τ'⟩ := hamParams_valid hd'0 hd'1 hηPE_pos
  obtain ⟨n0_T46, hn0_T46_3, hT46_raw⟩ :=
    ErdosFaberLovasz.Impl.Thm39MergeT46.Main.theorem46
      (closeAlpha0 d' ηPE) (hamNuT46 d' ηPE) (closeTau0 d' ηPE) hα0' hα1' hν0' hντ' h100τ'
  let b1 : ℕ := Nat.ceil ((8 * (L1 : ℝ) * (n0_T46 : ℝ)) / d')
  let b2 : ℕ := Nat.ceil ((2048 * (L1 : ℝ)) / (closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE))
  let b3 : ℕ := 400 * L1
  let b4 : ℕ := 2 * L1 * sPE
  let b5 : ℕ := Nat.ceil (20 * (L1 : ℝ) * (12 / ν + 33))
  refine ⟨max 3 (max b1 (max b2 (max b3 (max b4 b5)))), le_max_left _ _, ?_⟩
  intro n hn V _ _ hcardV D hDloop _hDexp r _hrα _hDreg ε _hε0 hεle
    V0 L m Vc R hL0 hLL1 hSetup _h4Lm _hrδ CA_chord hCA_sub hCA_deg
    r_max _hr1 hr_max_le PGc k hk1 hkr H hH_sub hH_disj hH_reg hH_noV0
  obtain ⟨hn3_nat, hb1_le, hb2_le, hb3_le, hb4_le, hb5_le⟩ := max6_bounds hn
  have hL : 0 < L := by omega
  have hL2 : 2 ≤ L := by omega
  have hn3 : 3 ≤ Fintype.card V := by rw [hcardV]; exact hn3_nat
  have hε_sPE : ε ≤ 1 / (2 * (sPE : ℝ)) := le_trans hεle (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_d256 : ε ≤ d / 256 := le_trans hεle (le_trans (min_le_right _ _) (min_le_right _ _))
  have hε_quarter : ε ≤ 1 / 4 := by linarith only [le_trans hεle hε0_δ, hδ1]
  obtain ⟨hm_pos, hVc_card, hVc_disj, hV0_disj, hV0_card, hV_cov,
    hR_loop, hR_exp, hR_deg, hR_reg, hR_cyc, _, _⟩ := hSetup
  have hVcard_eq : n = V0.card + L * m := by
    rw [← hcardV]; exact card_V_eq_V0_add_Lm hVc_card hVc_disj hV0_disj hV_cov
  have hL1_pos : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast (show 0 < L1 by omega)
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hn_le_2Lm : (n : ℝ) ≤ 2 * (L : ℝ) * (m : ℝ) := by
    have h1 : (n : ℝ) = (V0.card : ℝ) + (L : ℝ) * (m : ℝ) := by exact_mod_cast hVcard_eq
    have h2 : (V0.card : ℝ) ≤ (1 / 4) * (n : ℝ) := by
      rw [hcardV] at hV0_card
      exact le_trans hV0_card (mul_le_mul_of_nonneg_right hε_quarter (by positivity))
    linarith only [h1, h2]
  have hn_le_2L1m : (n : ℝ) ≤ 2 * (L1 : ℝ) * (m : ℝ) := by
    have h3 : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
    nlinarith only [hn_le_2Lm, h3, hm_pos_r]
  have hn0_le : (n0_T46 : ℝ) ≤ (d' / 4) * (m : ℝ) := by
    have hc1 : (8 * (L1 : ℝ) * (n0_T46 : ℝ)) / d' ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hb1_le)
    have hc2 : 8 * (L1 : ℝ) * (n0_T46 : ℝ) ≤ d' * (n : ℝ) := by linarith only [(div_le_iff₀ hd'0).mp hc1]
    have hc3 : (2 * (L1 : ℝ)) * (4 * (n0_T46 : ℝ)) ≤ (2 * (L1 : ℝ)) * (d' * (m : ℝ)) := by
      nlinarith only [hc2, hn_le_2L1m, hd'0]
    linarith only [le_of_mul_le_mul_left hc3 (by positivity : (0 : ℝ) < 2 * (L1 : ℝ))]
  have hm_large : (1 : ℝ) ≤ (closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE / 1024) * (m : ℝ) := by
    have hα0_pos : 0 < closeAlpha0 d' ηPE := by unfold closeAlpha0; positivity
    have hden_pos : 0 < closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE := by positivity
    have hc1 : (2048 * (L1 : ℝ)) / (closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hb2_le)
    have hc2 : 2048 * (L1 : ℝ) ≤ (closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE) * (n : ℝ) := by
      linarith only [(div_le_iff₀ hden_pos).mp hc1]
    have hc3 : (2 * (L1 : ℝ)) * 1024 ≤
        (2 * (L1 : ℝ)) * (closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE * (m : ℝ)) := by
      nlinarith only [hc2, hn_le_2L1m, hden_pos]
    linarith only [le_of_mul_le_mul_left hc3 (by positivity : (0 : ℝ) < 2 * (L1 : ℝ))]
  have hm200 : 200 ≤ m := by
    have h1 : (400 : ℝ) * (L1 : ℝ) ≤ (n : ℝ) := by
      have : ((400 * L1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hb3_le
      push_cast at this; linarith only [this]
    have h2 : (2 * (L1 : ℝ)) * 200 ≤ (2 * (L1 : ℝ)) * (m : ℝ) := by linarith only [h1, hn_le_2L1m]
    exact_mod_cast le_of_mul_le_mul_left h2 (by positivity : (0 : ℝ) < 2 * (L1 : ℝ))
  have hsPE_le_m : sPE ≤ m := by
    have h1 : (2 * (L1 : ℝ)) * (sPE : ℝ) ≤ (n : ℝ) := by
      have : ((2 * L1 * sPE : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hb4_le
      push_cast at this; linarith only [this]
    exact_mod_cast le_of_mul_le_mul_left (le_trans h1 hn_le_2L1m) (by positivity : (0 : ℝ) < 2 * (L1 : ℝ))
  have hm_mid : 12 / ν + 33 ≤ (15 / 100 : ℝ) * (m : ℝ) := by
    have h1 : 20 * (L1 : ℝ) * (12 / ν + 33) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hb5_le)
    have h2 : (2 * (L1 : ℝ)) * (10 * (12 / ν + 33)) ≤ (2 * (L1 : ℝ)) * (m : ℝ) := by
      linarith only [h1, hn_le_2L1m]
    have h3 : 10 * (12 / ν + 33) ≤ (m : ℝ) := le_of_mul_le_mul_left h2 (by positivity : (0 : ℝ) < 2 * (L1 : ℝ))
    linarith only [h3]
  obtain ⟨hN_lt_Br, hN_ub_Bc⟩ :=
    n_tot_bounds hd0 hd1 hL1_pos hm_pos_r hηPE_pos hdR_pos hn_le_2L1m hr_max_le hkr
  -- Step 1 (Lemma 8.1): 50-style cycle breaking across all blocks.
  obtain ⟨Q, hQ_disj, hQ_union, hQ_acyc, hQ_V0, hQ_deg, hQ_card_nat, hQ_sty⟩ :=
    decompose_all_blocks hL hCB_stmt hcardV hDloop hVc_disj hV_cov hB_ge PGc hk1 hkr H
      hH_sub hH_disj hH_reg hH_noV0
  set CB_all : Finset (V × V) := Finset.univ.biUnion fun t : Fin r_max => Finset.univ.biUnion (PGc.CB t)
  have hQ_sub_CBH : ∀ j, Q j ⊆ CB_all ∪ H := fun j => by
    rw [← hQ_union]; exact Finset.subset_biUnion_of_mem Q (Finset.mem_univ j)
  have hH_disj_PG : Disjoint H PGc.PG := hH_disj.mono_right Finset.subset_union_left
  have hQ_disj_Br : ∀ j, Disjoint (Q j) PGc.BrPE := fun j =>
    (Finset.disjoint_union_left.mpr
      ⟨(Finset.disjoint_biUnion_left _ _ _).mpr (fun t _ =>
          (Finset.disjoint_biUnion_left _ _ _).mpr (fun idx _ => (PGc.hdisj_Br_CB t idx).symm)),
       hH_disj_PG.mono_right PGc.hBrPE_sub⟩).mono_left (hQ_sub_CBH j)
  have hQ_disj_Bc : ∀ j, Disjoint (Q j) PGc.BcPE := fun j =>
    (Finset.disjoint_union_left.mpr
      ⟨(Finset.disjoint_biUnion_left _ _ _).mpr (fun t _ =>
          (Finset.disjoint_biUnion_left _ _ _).mpr (fun idx _ => (PGc.hdisj_Bc_CB t idx).symm)),
       hH_disj_PG.mono_right PGc.hBcPE_sub⟩).mono_left (hQ_sub_CBH j)
  have hQ_card_real : ∀ j, ((Q j).card : ℝ) ≤ 7 * (L : ℝ) * (m : ℝ) / (sPE : ℝ) := fun j => by
    have h1 : ((Q j).card : ℝ) ≤ ((2 * n / sPE : ℕ) : ℝ) + 1 + 2 * (V0.card : ℝ) := by
      have := hQ_card_nat j; exact_mod_cast this
    have hdiv : ((2 * n / sPE : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (sPE : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (sPE : ℝ))]
      exact_mod_cast Nat.div_mul_le_self (2 * n) sPE
    have hV0_ub : 2 * (V0.card : ℝ) ≤ (n : ℝ) / (sPE : ℝ) := by
      rw [hcardV] at hV0_card
      have h2 := le_trans hV0_card (mul_le_mul_of_nonneg_right hε_sPE (Nat.cast_nonneg n))
      have h3 : 2 * (1 / (2 * (sPE : ℝ)) * (n : ℝ)) = (n : ℝ) / (sPE : ℝ) := by field_simp; ring
      linarith only [h2, h3]
    have hone : (1 : ℝ) ≤ (L : ℝ) * (m : ℝ) / (sPE : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (sPE : ℝ))]
      have hL1' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hsm : (sPE : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsPE_le_m
      have hs_nn : (0 : ℝ) ≤ (sPE : ℝ) := Nat.cast_nonneg sPE
      nlinarith only [hL1', hsm, hs_nn]
    have h3n : 3 * (n : ℝ) / (sPE : ℝ) ≤ 6 * (L : ℝ) * (m : ℝ) / (sPE : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith only [hn_le_2Lm]
    have hsum1 : 2 * (n : ℝ) / (sPE : ℝ) + (n : ℝ) / (sPE : ℝ) = 3 * (n : ℝ) / (sPE : ℝ) := by ring
    have hsum2 : 6 * (L : ℝ) * (m : ℝ) / (sPE : ℝ) + (L : ℝ) * (m : ℝ) / (sPE : ℝ) =
        7 * (L : ℝ) * (m : ℝ) / (sPE : ℝ) := by ring
    linarith only [h1, hdiv, hV0_ub, hone, h3n, hsum1, hsum2]
  -- Step 2 (Lemma 8.3): balance all layers in 24 mid-styles of BrPE.
  have hcs := hcs_raw L hL hL0 R hR_loop hR_exp hR_deg hR_cyc
  obtain ⟨M_br, Jf, hMbr_sub, hMbr_disj, hP_acyc, hP_V0, hP_deg, hP_bal, hJf_c, hJf_i⟩ :=
    balance_all_layers hL hm200 hsPE_pos hν0 hdR_pos hd0 hVc_disj hV0_disj hV_cov PGc.sty
      hR_loop hcs PGc.hBrPE_dense hN_lt_Br hsPE_bound hm_mid Q hQ_disj_Br
      hQ_acyc hQ_V0 hQ_deg hQ_card_real hQ_sty
  -- Step 3 (Lemma 8.4): close all balanced layers via Close.Ham.close_single_layer.
  have hD'_reg : ∀ i : Fin L, IsEpsRegular (d' / 32) (D \ CA_chord) (Vc i) (Vc (cycSucc hL i)) ∧
      d' ≤ pairDensity (D \ CA_chord) (Vc i) (Vc (cycSucc hL i)) := fun i => by
    have hreg := hR_reg (i, cycSucc hL i) (hR_cyc i)
    have hCA_out : ∀ v : V, (dOut CA_chord v : ℝ) ≤ (d ^ 2 / 100000) * (m : ℝ) := fun v =>
      le_trans (hCA_deg v).1 (mul_le_mul_of_nonneg_right
        (le_trans (min_le_right _ _) (min_le_left _ _)) (Nat.cast_nonneg m))
    have hres := isEpsRegular_sdiff_ca hm_pos hd0 hε_d256 (hVc_card i) (hVc_card (cycSucc hL i))
      hreg.1 hreg.2 hCA_sub hCA_out
    have hd_eq : d' / 32 = d / 64 := by dsimp [d']; ring
    rw [hd_eq]; exact hres
  have havoid := fun j => isolated_styles_avoidance hL hd'0 hρPE_pos PGc.sty
    PGc.hD'_style_out PGc.hD'_style_in PGc.hBcPE_style_out PGc.hBcPE_style_in (Jf j) (hJf_c j) (hJf_i j)
  have hT46 : ∀ {W : Type} [Fintype W] [DecidableEq W], n0_T46 ≤ Fintype.card W →
      ∀ G : Finset (W × W), IsLooplessDigraph G →
        IsRobustOutExpander (hamNuT46 d' ηPE) (closeTau0 d' ηPE) G →
        (∀ v : W, closeAlpha0 d' ηPE * (Fintype.card W : ℝ) ≤ (dOut G v : ℝ) ∧
          closeAlpha0 d' ηPE * (Fintype.card W : ℝ) ≤ (dIn G v : ℝ)) →
        ∃ C : Finset (W × W), IsDirHamiltonCycle G C :=
    fun hW G => hT46_raw (Fintype.card _) hW rfl G
  obtain ⟨M_bc, hMbc_sub, hMbc_disj, hPM_disj, hMbc_ham, _, hMbc_deg⟩ :=
    close_all_layers hL hL2 hm_pos hd'0 hd'1 hηPE_pos hn3 hn0_le hn0_T46_3 hm_large hN_ub_Bc
      hVc_card hVc_disj hV0_disj hV_cov hD'_reg PGc.hBcPE_good (fun j => Q j ∪ M_br j)
      hP_acyc hP_V0 hP_deg hP_bal
      (fun j => (havoid j).1) (fun j => (havoid j).2.1)
      (fun j => (havoid j).2.2.1) (fun j => (havoid j).2.2.2) hT46
  -- Step 4 (Corollary 8.5): extract V0-isolated H_left and Hamilton decomposition.
  exact assemble_hleft hL PGc hH_disj_PG hH_reg Q M_br M_bc hQ_disj hQ_union
    hQ_disj_Br hQ_disj_Bc hMbr_sub hMbr_disj hMbc_sub hMbc_disj hPM_disj hP_deg hMbc_deg hMbc_ham

end Main

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb
