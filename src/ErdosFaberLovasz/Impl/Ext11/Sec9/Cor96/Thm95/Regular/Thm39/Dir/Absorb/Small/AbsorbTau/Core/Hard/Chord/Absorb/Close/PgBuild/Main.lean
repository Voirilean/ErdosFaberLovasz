import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild.Params
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild.StylePartitionBuild
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild.ExceptionalBlocks
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild.Extenders
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild.ComplementGaleOre
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild.AssemblyHelpers

/-!
# Section 8 Preprocessing Graph `PG ⊆ D \ CA_chord` (`EFL_HC_S9_CLOSE_PG_BUILD`)

Proves `ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux.PgBuildStatement`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

private lemma cycSucc_pred_eq {L : ℕ} (hL : 0 < L) (i0 : Fin L) :
    cycSucc hL ⟨(i0.1 + L - 1) % L, Nat.mod_lt _ hL⟩ = i0 := by
  apply Fin.ext
  change ((i0.1 + L - 1) % L + 1) % L = i0.1
  by_cases h0 : i0.1 = 0
  · rw [h0]; simp only [zero_add]
    rw [Nat.mod_eq_of_lt (by omega : L - 1 < L)]
    have : L - 1 + 1 = L := by omega
    rw [this, Nat.mod_self]
  · have h1 : (i0.1 + L - 1) % L = i0.1 - 1 := by
      have : i0.1 + L - 1 = (i0.1 - 1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : i0.1 - 1 + 1 = i0.1 := by omega
    rw [this, Nat.mod_eq_of_lt i0.2]

private lemma cycSucc_inj {L : ℕ} (hL : 0 < L) {i j : Fin L} (h : cycSucc hL i = cycSucc hL j) :
    i = j := by
  have hv : (i.1 + 1) % L = (j.1 + 1) % L := congrArg Fin.val h
  apply Fin.ext
  by_cases hi : i.1 + 1 < L <;> by_cases hj : j.1 + 1 < L
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; omega
  · have hj' : j.1 + 1 = L := by omega
    rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hv; omega
  · have hi' : i.1 + 1 = L := by omega
    rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hv; omega
  · omega

set_option maxHeartbeats 800000 in
/-- Main theorem for `EFL_HC_S9_CLOSE_PG_BUILD`: constructs `PG ⊆ D \ CA_chord` with `PgCert`. -/
theorem pg_build : PgBuildStatement := by
  intro α hα0 _hα1 τ _hτ0 hτα hτ16 ν hν0 hντ δ0 hδ0 hδ01 d hd0 hd1
  refine ⟨7, le_rfl, ?_⟩
  let sPE : ℝ := (closeV3SPE ν : ℝ)
  have hsPE_ge : (5001 : ℝ) ≤ sPE := by
    have h1 : 5001 ≤ closeV3SPE ν := by
      unfold closeV3SPE; have := closeV3SPEBlocks_ge ν; omega
    dsimp only [sPE]; exact_mod_cast h1
  let ε0 : ℝ := min (δ0 / (100000 * sPE)) (min (d / 1000) (min (ν / 1000) (min (α / 1000) (1 / 4))))
  have hε0_pos : 0 < ε0 := by positivity
  have hε0_lt1 : ε0 < 1 := lt_of_le_of_lt (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))) (by norm_num)
  have hε0_δ0s : ε0 ≤ δ0 / (100000 * sPE) := min_le_left _ _
  have hε0_d : ε0 ≤ d / 1000 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε0_ν : ε0 ≤ ν / 1000 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε0_α : ε0 ≤ α / 1000 := le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε0_q : ε0 ≤ 1 / 4 := le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hε0_δ0100 : ε0 ≤ δ0 / 100 := by
    have h1 : δ0 / (100000 * sPE) ≤ δ0 / 100 :=
      div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith)
    linarith
  have hε0_δ04 : ε0 ≤ δ0 / 4 := by linarith
  refine ⟨ε0, hε0_pos, hε0_lt1, hε0_δ04, ?_⟩
  intro L1 hL1_7 η hη0 hη_δ0
  have hL1_pos : 0 < L1 := by omega
  let ρPG : ℝ := closeV3RhoPG δ0 d η ν L1
  let ηPE : ℝ := closeV3EtaPE δ0 d η ν L1
  let dR : ℝ := closeV3DR δ0 d η ν L1
  have hρPG_pos : 0 < ρPG := closeV3RhoPG_pos hδ0 hd0 hη0 hν0 hL1_pos
  have hηPE_pos : 0 < ηPE := closeV3EtaPE_pos hδ0 hd0 hη0 hν0 hL1_pos
  have hdR_pos : 0 < dR := closeV3DR_pos hδ0 hd0 hη0 hν0 hL1_pos
  have hdR_lt1 : dR < 1 := closeV3DR_lt_one hd0 hd1 hν0 (by linarith) (by omega)
  obtain ⟨n_sty, hn_sty⟩ := build_style_partition hδ0 hδ01 hd0 hd1 L1 hL1_7
  obtain ⟨m_Bc, hm_Bc⟩ := sample_BcPE_pair hd0 hd1 hηPE_pos
  obtain ⟨m_Br, hm_Br⟩ := sample_BrPE_pair hd0 hdR_pos hdR_lt1
  obtain ⟨m_rPG, hm_rPG⟩ := exists_nat_gt (2 / ρPG)
  let m_need : ℕ := max m_Bc (max m_Br (max m_rPG 10))
  refine ⟨max 3 (max n_sty (2 * L1 * m_need)), le_max_left _ _, ?_⟩
  intro n hn_ge V _ _ hn D _hD_loop hD_exp r hr_α hD_reg ε _hε0' hε_le
    V0 L m Vc R hL7 hLL1 hSetup _h4Lm hr_δ0 CA_chord _hCA_sub hCA_deg r_max _hrmax_1 hrmax_le
  rcases hSetup with ⟨hm_pos, hVc_card, hVc_disj, hV0_disj, hV0_card, hcover,
    _hR_loop, _hR_exp, _hR_deg, hR_reg, _hR_cyc, hsup_out, hsup_in⟩
  have hL_pos : 0 < L := by omega
  have hε_δ0s : ε ≤ δ0 / (100000 * sPE) := le_trans hε_le hε0_δ0s
  have hε_d : ε ≤ d / 1000 := le_trans hε_le hε0_d
  have hε_ν : ε ≤ ν / 1000 := le_trans hε_le hε0_ν
  have hε_α : ε ≤ α / 1000 := le_trans hε_le hε0_α
  have hε_q : ε ≤ 1 / 4 := le_trans hε_le hε0_q
  have hε_δ0100 : ε ≤ δ0 / 100 := le_trans hε_le hε0_δ0100
  have hcard_eq : V0.card + L * m = n :=
    blowup_card_eq hn V0 Vc hVc_card hVc_disj hV0_disj hcover
  have hLm_le_n : (L : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have : L * m ≤ n := by omega
    exact_mod_cast this
  have hn_le_2Lm : (n : ℝ) ≤ 2 * (L : ℝ) * (m : ℝ) :=
    blowup_n_le_two_Lm V0 (by linarith) hn hV0_card hcard_eq
  have hm_ge_need : m_need ≤ m := by
    have hn_ge2 : 2 * L1 * m_need ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge
    have hnR : (2 * L1 * m_need : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    have hLL1R : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
    have hL1R_pos : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast hL1_pos
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have : (m_need : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast this
  set D' : Finset (V × V) := D \ CA_chord
  set V1 : Finset V := Finset.univ \ V0
  -- Step 1: 50-style partition sty
  have hD'_cyc_out := fun i u hu =>
    dPrime_cyc_out_ge hL_pos hd0 hd1 hε_d D CA_chord Vc hsup_out (fun v => (hCA_deg v).1) i u hu
  have hD'_cyc_in := fun i w hw =>
    dPrime_cyc_in_ge hL_pos hd0 hd1 hε_d D CA_chord Vc hsup_in (fun v => (hCA_deg v).2) i w hw
  have hD'_V0_out := fun x (_ : x ∈ V0) =>
    dPrime_V0_out_ge hL7 hδ0 hη_δ0 hε_δ0100 hn hLm_le_n hr_δ0 D CA_chord V0 hD_reg hV0_card
      (fun v => (hCA_deg v).1) x
  have hD'_V0_in := fun x (_ : x ∈ V0) =>
    dPrime_V0_in_ge hL7 hδ0 hη_δ0 hε_δ0100 hn hLm_le_n hr_δ0 D CA_chord V0 hD_reg hV0_card
      (fun v => (hCA_deg v).2) x
  obtain ⟨sty, hD'_style_out, hD'_style_in, hV0_sty_out, hV0_sty_in⟩ :=
    hn_sty hL_pos (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge) hn hLL1
      D' V0 Vc hVc_card hVc_disj hV0_disj hcover hn_le_2Lm hLm_le_n
      hD'_cyc_out hD'_cyc_in hD'_V0_out hD'_V0_in
  -- Step 2: Exceptional blocks CB
  have hrmax_sPE_bound : (r_max : ℝ) * ((closeV3SPE ν - 1 : ℕ) : ℝ) ≤ (ρPG * ν / (10000 * (L1 : ℝ))) * (n : ℝ) := by
    have hg := closeV3GammaMax_le_rhoPG δ0 d η ν L1
    have h1 : (r_max : ℝ) ≤ (ρPG * ν / (10000 * sPE * (L1 : ℝ))) * (n : ℝ) :=
      hrmax_le.trans (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg n))
    have hsub : ((closeV3SPE ν - 1 : ℕ) : ℝ) ≤ sPE := by
      dsimp only [sPE]; exact_mod_cast Nat.sub_le (closeV3SPE ν) 1
    have hsPE_pos : 0 < sPE := by linarith only [hsPE_ge]
    have hL1R_pos : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast hL1_pos
    have h2 : (r_max : ℝ) * ((closeV3SPE ν - 1 : ℕ) : ℝ) ≤ (r_max : ℝ) * sPE :=
      mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg r_max)
    have h3 : (r_max : ℝ) * sPE ≤ (ρPG * ν / (10000 * sPE * (L1 : ℝ))) * (n : ℝ) * sPE :=
      mul_le_mul_of_nonneg_right h1 hsPE_pos.le
    have h4 : (ρPG * ν / (10000 * sPE * (L1 : ℝ))) * (n : ℝ) * sPE =
        (ρPG * ν / (10000 * (L1 : ℝ))) * (n : ℝ) := by field_simp; ring
    linarith only [h2, h3, h4]
  have hCB_deg_ok : r_max * (closeV3SPE ν - 1) + 2 * (closeV3SPE ν - 1) * V0.card ≤
      Nat.floor ((δ0 / 200) * (n : ℝ)) := by
    have hLHS_le : ((r_max * (closeV3SPE ν - 1) + 2 * (closeV3SPE ν - 1) * V0.card : ℕ) : ℝ) ≤
        (δ0 / 200) * (n : ℝ) := by
      push_cast
      have hρ_η : ρPG ≤ η / 4 := closeV3RhoPG_le_eta_div4 δ0 d η ν L1
      have hL1R_ge : (7 : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hL1_7
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hν1 : ν ≤ 1 := by linarith only [hντ, hτ16]
      have hterm1 : (r_max : ℝ) * ((closeV3SPE ν - 1 : ℕ) : ℝ) ≤ (δ0 / 100000) * (n : ℝ) := by
        have hnum : ρPG * ν ≤ δ0 / 16 := by nlinarith only [hρ_η, hη_δ0, hν0, hν1, hρPG_pos]
        have hdiv : ρPG * ν / (10000 * (L1 : ℝ)) ≤ (δ0 / 16) / (10000 * 7) :=
          div_le_div₀ (by linarith only [hδ0]) hnum (by norm_num) (by linarith only [hL1R_ge])
        have hmul := mul_le_mul_of_nonneg_right hdiv hn0
        have hfrac : (δ0 / 16) / (10000 * 7) * (n : ℝ) ≤ (δ0 / 100000) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hδ0]) hn0
        linarith only [hrmax_sPE_bound, hmul, hfrac]
      have hV0n : (V0.card : ℝ) ≤ (δ0 / (100000 * sPE)) * (n : ℝ) := by
        have hV0n' : (V0.card : ℝ) ≤ ε * (n : ℝ) := by rwa [hn] at hV0_card
        exact hV0n'.trans (mul_le_mul_of_nonneg_right hε_δ0s hn0)
      have hsub : ((closeV3SPE ν - 1 : ℕ) : ℝ) ≤ sPE := by
        dsimp only [sPE]; exact_mod_cast Nat.sub_le (closeV3SPE ν) 1
      have hsPE_pos : 0 < sPE := by linarith only [hsPE_ge]
      have hterm2 : 2 * ((closeV3SPE ν - 1 : ℕ) : ℝ) * (V0.card : ℝ) ≤ (δ0 / 50000) * (n : ℝ) := by
        have h1a : 2 * ((closeV3SPE ν - 1 : ℕ) : ℝ) * (V0.card : ℝ) ≤ 2 * sPE * (V0.card : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hsub]) (Nat.cast_nonneg V0.card)
        have h1b : 2 * sPE * (V0.card : ℝ) ≤ 2 * sPE * ((δ0 / (100000 * sPE)) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hV0n (by linarith only [hsPE_pos])
        have h2 : 2 * sPE * ((δ0 / (100000 * sPE)) * (n : ℝ)) = (δ0 / 50000) * (n : ℝ) := by field_simp; ring
        linarith only [h1a, h1b, h2]
      have hδn0 : 0 ≤ δ0 * (n : ℝ) := mul_nonneg hδ0.le hn0
      linarith only [hterm1, hterm2, hδn0]
    exact Nat.le_floor hLHS_le
  have hCB_out_ok : ∀ x ∈ V0, ∀ b : Fin 50,
      r_max * (closeV3SPE ν - 1) + 2 * (closeV3SPE ν - 1) * V0.card ≤
        ((Finset.univ.biUnion fun i => sty.style i b).filter (fun w => (x, w) ∈ D')).card := by
    intro x hx b
    exact hCB_deg_ok.trans (Nat.floor_le_of_le (hV0_sty_out x hx b))
  have hCB_in_ok : ∀ x ∈ V0, ∀ b : Fin 50,
      r_max * (closeV3SPE ν - 1) + 2 * (closeV3SPE ν - 1) * V0.card ≤
        ((Finset.univ.biUnion fun i => sty.style i b).filter (fun u => (u, x) ∈ D')).card := by
    intro x hx b
    exact hCB_deg_ok.trans (Nat.floor_le_of_le (hV0_sty_in x hx b))
  obtain ⟨CB, hCB_subD', hCB_disj, hCB_full, hCB_style, hCB_block_vdisj, hCB_V0_deg⟩ :=
    build_CB D' V0 Vc hV0_disj sty r_max hCB_out_ok hCB_in_ok r_max le_rfl
  set CB_all : Finset (V × V) := Finset.univ.biUnion fun t => Finset.univ.biUnion (CB t)
  -- Step 3: Cyclic extender BcPE
  have hBc_each : ∀ i : Fin L, ∃ F : Finset (V × V),
      F ⊆ D'.filter (fun e => e.1 ∈ Vc i ∧ e.2 ∈ Vc (cycSucc hL_pos i)) ∧
      (∀ u ∈ Vc i, ((F.filter (fun e => e.1 = u)).card : ℝ) ≤ 3 * closeRhoCA (d / 2) ηPE * (m : ℝ)) ∧
      (∀ w ∈ Vc (cycSucc hL_pos i), ((F.filter (fun e => e.2 = w)).card : ℝ) ≤ 3 * closeRhoCA (d / 2) ηPE * (m : ℝ)) ∧
      (∀ b u, u ∈ Vc i → (closeRhoCA (d / 2) ηPE * (d / 2) / 50) * (m : ℝ) ≤
        (((sty.style (cycSucc hL_pos i) b).filter (fun w => (u, w) ∈ F)).card : ℝ)) ∧
      (∀ b w, w ∈ Vc (cycSucc hL_pos i) → (closeRhoCA (d / 2) ηPE * (d / 2) / 50) * (m : ℝ) ≤
        (((sty.style i b).filter (fun u => (u, w) ∈ F)).card : ℝ)) ∧
      (∀ X Y : Finset V, X ⊆ Vc i → Y ⊆ Vc (cycSucc hL_pos i) →
        (closeTau0 (d / 2) ηPE / 2) * (m : ℝ) ≤ (X.card : ℝ) →
        (closeTau0 (d / 2) ηPE / 2) * (m : ℝ) ≤ (Y.card : ℝ) →
        ((closeRhoCA (d / 2) ηPE / 4) * pairDensity D' X Y -
          closeRhoCA (d / 2) ηPE * (d / 2) / 32) * (X.card : ℝ) * (Y.card : ℝ) ≤
          (pairArcCard F X Y : ℝ)) := fun i =>
    hm_Bc m (le_trans (le_max_left _ _) hm_ge_need) D' (Vc i) (Vc (cycSucc hL_pos i))
      (sty.style i) (sty.style (cycSucc hL_pos i)) (hVc_card i) (hVc_card (cycSucc hL_pos i))
      (sty.subset i) (sty.subset (cycSucc hL_pos i)) (hD'_style_out i) (hD'_style_in i)
  choose Bc_i hBc_sub hBc_out hBc_in hBc_sout hBc_sin hBc_good using hBc_each
  set BcPE : Finset (V × V) := Finset.univ.biUnion Bc_i
  have hBcPE_subD' : BcPE ⊆ D' := by
    intro a ha; rcases Finset.mem_biUnion.mp ha with ⟨i, _, hi⟩
    exact (Finset.mem_filter.mp (hBc_sub i hi)).1
  have hBcPE_cyclic : ∀ u v : V, (u, v) ∈ BcPE → ∃ i : Fin L, u ∈ Vc i ∧ v ∈ Vc (cycSucc hL_pos i) := by
    intro u v huv; rcases Finset.mem_biUnion.mp huv with ⟨i, _, hi⟩
    exact ⟨i, (Finset.mem_filter.mp (hBc_sub i hi)).2⟩
  have hBcPE_noV0 : ∀ a ∈ BcPE, a.1 ∉ V0 ∧ a.2 ∉ V0 := by
    intro a ha; rcases hBcPE_cyclic a.1 a.2 ha with ⟨i, h1, h2⟩
    exact ⟨Finset.disjoint_right.mp (hV0_disj i) h1, Finset.disjoint_right.mp (hV0_disj _) h2⟩
  have hBcPE_deg : ∀ v : V, v ∉ V0 →
      (dOut BcPE v : ℝ) ≤ 3 * closeRhoCA (d / 2) ηPE * (m : ℝ) ∧
      (dIn BcPE v : ℝ) ≤ 3 * closeRhoCA (d / 2) ηPE * (m : ℝ) := by
    intro v hv
    have hvVc : ∃ i : Fin L, v ∈ Vc i := by
      rcases hcover v with h0 | hi; exact (hv h0).elim; exact hi
    rcases hvVc with ⟨i0, hi0⟩
    constructor
    · have hfilt : BcPE.filter (fun e => e.1 = v) = (Bc_i i0).filter (fun e => e.1 = v) := by
        ext e; simp only [BcPE, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨i, hi⟩, h1⟩
          have hvi : v ∈ Vc i := h1 ▸ (Finset.mem_filter.mp (hBc_sub i hi)).2.1
          have heq : i = i0 := by by_contra hne; exact Finset.disjoint_left.mp (hVc_disj i i0 hne) hvi hi0
          exact ⟨heq ▸ hi, h1⟩
        · rintro ⟨hi, h1⟩; exact ⟨⟨i0, hi⟩, h1⟩
      unfold dOut; rw [hfilt]; exact hBc_out i0 v hi0
    · let ip : Fin L := ⟨(i0.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩
      have hip : cycSucc hL_pos ip = i0 := cycSucc_pred_eq hL_pos i0
      have hfilt : BcPE.filter (fun e => e.2 = v) = (Bc_i ip).filter (fun e => e.2 = v) := by
        ext e; simp only [BcPE, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨i, hi⟩, h2⟩
          have hvi : v ∈ Vc (cycSucc hL_pos i) := h2 ▸ (Finset.mem_filter.mp (hBc_sub i hi)).2.2
          have hcs : cycSucc hL_pos i = i0 := by
            by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) hvi hi0
          have heq : i = ip := cycSucc_inj hL_pos (hcs.trans hip.symm)
          exact ⟨heq ▸ hi, h2⟩
        · rintro ⟨hi, h2⟩; exact ⟨⟨ip, hi⟩, h2⟩
      unfold dIn; rw [hfilt]; exact hBc_in ip v (hip.symm ▸ hi0)
  -- Step 4: Reduced-digraph extender BrPE inside D'' = D' \ BcPE
  set D'' : Finset (V × V) := D' \ BcPE
  have hBc_out_d2 : ∀ v : V, v ∉ V0 → (dOut BcPE v : ℝ) ≤ (d ^ 2 / 100000) * (m : ℝ) := by
    intro v hv
    have h1 := (hBcPE_deg v hv).1
    have h2 : closeRhoCA (d / 2) ηPE ≤ ηPE / 2 := min_le_left _ _
    have h3 : ρPG ≤ d / 64 := closeV3RhoPG_le_d_div64 δ0 d η ν L1
    have hν1 : ν ≤ 1 := by linarith only [hντ, hτ16]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h4 : ηPE ≤ d ^ 2 / 1000000 := by
      dsimp only [ηPE, closeV3EtaPE]
      have ha : ρPG * d ≤ (d / 64) * d := mul_le_mul_of_nonneg_right h3 hd0.le
      have hb : ρPG * d * ν ≤ (d / 64) * d * 1 :=
        mul_le_mul ha hν1 hν0.le (by positivity)
      have hc : (d / 64) * d * 1 = d ^ 2 / 64 := by ring
      have hd20 : 0 ≤ d ^ 2 := sq_nonneg d
      linarith only [hb, hc, hd20]
    have h5 : 3 * closeRhoCA (d / 2) ηPE ≤ d ^ 2 / 100000 := by
      have hd20 : 0 ≤ d ^ 2 := sq_nonneg d
      linarith only [h2, h4, hd20]
    exact h1.trans (mul_le_mul_of_nonneg_right h5 hm0)
  have hBr_each : ∀ p : {q : Fin L × Fin L // q ∈ R}, ∃ F : Finset (V × V),
      F ⊆ D''.filter (fun e => e.1 ∈ Vc p.1.1 ∧ e.2 ∈ Vc p.1.2) ∧
      (∀ u ∈ Vc p.1.1, ((F.filter (fun e => e.1 = u)).card : ℝ) ≤ (3 / 2 : ℝ) * dR * (m : ℝ)) ∧
      (∀ w ∈ Vc p.1.2, ((F.filter (fun e => e.2 = w)).card : ℝ) ≤ (3 / 2 : ℝ) * dR * (m : ℝ)) ∧
      (∀ X Y : Finset V, X ⊆ Vc p.1.1 → Y ⊆ Vc p.1.2 →
        (m : ℝ) / 5 ≤ (X.card : ℝ) → (m : ℝ) / 5 ≤ (Y.card : ℝ) →
        (dR * d / 4) * (X.card : ℝ) * (Y.card : ℝ) ≤ (pairArcCard F X Y : ℝ)) := by
    intro p
    refine hm_Br m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge_need)
      D'' (Vc p.1.1) (Vc p.1.2) (hVc_card p.1.1) (hVc_card p.1.2) ?_
    intro X Y hX hY hXc hYc
    exact dPrime_sdiff_Bc_R_dense hd0 hd1 hε_d hm_pos D CA_chord BcPE (Vc p.1.1) (Vc p.1.2)
      (hVc_card p.1.1) (hVc_card p.1.2) (hR_reg p.1 p.2).1 (hR_reg p.1 p.2).2
      (fun u _ => (hCA_deg u).1.trans (mul_le_mul_of_nonneg_right (closeV3EtaChord_le_d_sq d η ν) (by positivity)))
      (fun u hu => hBc_out_d2 u (Finset.disjoint_right.mp (hV0_disj p.1.1) hu))
      X Y hX hY hXc hYc
  choose Br_p hBr_sub hBr_out hBr_in hBr_dense using hBr_each
  set BrPE : Finset (V × V) := R.attach.biUnion Br_p
  have hBrPE_subD'' : BrPE ⊆ D'' := by
    intro a ha; rcases Finset.mem_biUnion.mp ha with ⟨p, _, hp⟩
    exact (Finset.mem_filter.mp (hBr_sub p hp)).1
  have hBrPE_subD' : BrPE ⊆ D' := hBrPE_subD''.trans Finset.sdiff_subset
  have hdisj_Bc_Br : Disjoint BcPE BrPE :=
    Finset.disjoint_right.mpr fun a ha => (Finset.mem_sdiff.mp (hBrPE_subD'' ha)).2
  have hBrPE_noV0 : ∀ a ∈ BrPE, a.1 ∉ V0 ∧ a.2 ∉ V0 := by
    intro a ha; rcases Finset.mem_biUnion.mp ha with ⟨p, _, hp⟩
    rcases (Finset.mem_filter.mp (hBr_sub p hp)).2 with ⟨h1, h2⟩
    exact ⟨Finset.disjoint_right.mp (hV0_disj p.1.1) h1, Finset.disjoint_right.mp (hV0_disj p.1.2) h2⟩
  have hBrPE_deg : ∀ v : V, v ∉ V0 →
      (dOut BrPE v : ℝ) ≤ (3 / 2 : ℝ) * (L1 : ℝ) * dR * (m : ℝ) ∧
      (dIn BrPE v : ℝ) ≤ (3 / 2 : ℝ) * (L1 : ℝ) * dR * (m : ℝ) := by
    intro v hv
    have hvVc : ∃ i : Fin L, v ∈ Vc i := by rcases hcover v with h0 | hi; exact (hv h0).elim; exact hi
    rcases hvVc with ⟨i0, hi0⟩
    have hLL1R : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    constructor
    · let S_out : Finset {q : Fin L × Fin L // q ∈ R} := R.attach.filter (fun p => p.1.1 = i0)
      have hcardS : S_out.card ≤ L := by
        calc S_out.card ≤ (Finset.univ : Finset (Fin L)).card :=
              Finset.card_le_card_of_injOn (fun (p : {q : Fin L × Fin L // q ∈ R}) => p.1.2)
                (fun _ _ => Finset.mem_univ _)
                (fun p1 h1 p2 h2 hs => Subtype.ext (Prod.ext
                  ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) hs))
          _ = L := by simp
      have hfilt : BrPE.filter (fun e => e.1 = v) ⊆ S_out.biUnion (fun p => (Br_p p).filter (fun e => e.1 = v)) := by
        intro e he; rcases Finset.mem_filter.mp he with ⟨heB, h1⟩
        rcases Finset.mem_biUnion.mp heB with ⟨p, _, hp⟩
        have hvp : v ∈ Vc p.1.1 := h1 ▸ (Finset.mem_filter.mp (hBr_sub p hp)).2.1
        have heq : p.1.1 = i0 := by by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) hvp hi0
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, heq⟩,
          Finset.mem_filter.mpr ⟨hp, h1⟩⟩
      have hle : (dOut BrPE v : ℝ) ≤ ∑ p ∈ S_out, (((Br_p p).filter (fun e => e.1 = v)).card : ℝ) := by
        have h1 : dOut BrPE v ≤ ∑ p ∈ S_out, ((Br_p p).filter (fun e => e.1 = v)).card :=
          (Finset.card_le_card hfilt).trans Finset.card_biUnion_le
        have h2 : (dOut BrPE v : ℝ) ≤ ((∑ p ∈ S_out, ((Br_p p).filter (fun e => e.1 = v)).card : ℕ) : ℝ) := by
          exact_mod_cast h1
        simpa [Nat.cast_sum] using h2
      have hsum : ∑ p ∈ S_out, (((Br_p p).filter (fun e => e.1 = v)).card : ℝ) ≤
          (S_out.card : ℝ) * ((3 / 2 : ℝ) * dR * (m : ℝ)) := by
        calc ∑ p ∈ S_out, (((Br_p p).filter (fun e => e.1 = v)).card : ℝ)
            ≤ ∑ _p ∈ S_out, ((3 / 2 : ℝ) * dR * (m : ℝ)) :=
              Finset.sum_le_sum fun p hp => hBr_out p v ((Finset.mem_filter.mp hp).2.symm ▸ hi0)
          _ = (S_out.card : ℝ) * ((3 / 2 : ℝ) * dR * (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hSR : (S_out.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcardS
      have h1 : (S_out.card : ℝ) * ((3 / 2 : ℝ) * dR * (m : ℝ)) ≤ (L1 : ℝ) * ((3 / 2 : ℝ) * dR * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (hSR.trans hLL1R) (by positivity)
      linarith only [hle, hsum, h1]
    · let S_in : Finset {q : Fin L × Fin L // q ∈ R} := R.attach.filter (fun p => p.1.2 = i0)
      have hcardS : S_in.card ≤ L := by
        calc S_in.card ≤ (Finset.univ : Finset (Fin L)).card :=
              Finset.card_le_card_of_injOn (fun (p : {q : Fin L × Fin L // q ∈ R}) => p.1.1)
                (fun _ _ => Finset.mem_univ _)
                (fun p1 h1 p2 h2 hf => Subtype.ext (Prod.ext hf
                  ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)))
          _ = L := by simp
      have hfilt : BrPE.filter (fun e => e.2 = v) ⊆ S_in.biUnion (fun p => (Br_p p).filter (fun e => e.2 = v)) := by
        intro e he; rcases Finset.mem_filter.mp he with ⟨heB, h2⟩
        rcases Finset.mem_biUnion.mp heB with ⟨p, _, hp⟩
        have hvp : v ∈ Vc p.1.2 := h2 ▸ (Finset.mem_filter.mp (hBr_sub p hp)).2.2
        have heq : p.1.2 = i0 := by by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) hvp hi0
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, heq⟩,
          Finset.mem_filter.mpr ⟨hp, h2⟩⟩
      have hle : (dIn BrPE v : ℝ) ≤ ∑ p ∈ S_in, (((Br_p p).filter (fun e => e.2 = v)).card : ℝ) := by
        have h1 : dIn BrPE v ≤ ∑ p ∈ S_in, ((Br_p p).filter (fun e => e.2 = v)).card :=
          (Finset.card_le_card hfilt).trans Finset.card_biUnion_le
        have h2 : (dIn BrPE v : ℝ) ≤ ((∑ p ∈ S_in, ((Br_p p).filter (fun e => e.2 = v)).card : ℕ) : ℝ) := by
          exact_mod_cast h1
        simpa [Nat.cast_sum] using h2
      have hsum : ∑ p ∈ S_in, (((Br_p p).filter (fun e => e.2 = v)).card : ℝ) ≤
          (S_in.card : ℝ) * ((3 / 2 : ℝ) * dR * (m : ℝ)) := by
        calc ∑ p ∈ S_in, (((Br_p p).filter (fun e => e.2 = v)).card : ℝ)
            ≤ ∑ _p ∈ S_in, ((3 / 2 : ℝ) * dR * (m : ℝ)) :=
              Finset.sum_le_sum fun p hp => hBr_in p v ((Finset.mem_filter.mp hp).2.symm ▸ hi0)
          _ = (S_in.card : ℝ) * ((3 / 2 : ℝ) * dR * (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hSR : (S_in.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcardS
      have h1 : (S_in.card : ℝ) * ((3 / 2 : ℝ) * dR * (m : ℝ)) ≤ (L1 : ℝ) * ((3 / 2 : ℝ) * dR * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (hSR.trans hLL1R) (by positivity)
      linarith only [hle, hsum, h1]
  -- Step 5: Gale-Ore complementing digraph PG_comp
  let rPG : ℕ := Nat.floor (ρPG * (m : ℝ))
  have hrPG_le : (rPG : ℝ) ≤ ρPG * (m : ℝ) := Nat.floor_le (by positivity)
  have hrPG_ge_half : (1 / 2 : ℝ) * ρPG * (m : ℝ) ≤ (rPG : ℝ) := by
    have hm_gt : 2 / ρPG < (m : ℝ) := lt_of_lt_of_le hm_rPG
      (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm_ge_need)
    have h2 : 2 < ρPG * (m : ℝ) := by have := (div_lt_iff₀ hρPG_pos).mp hm_gt; linarith only [this]
    have hfl : ρPG * (m : ℝ) - 1 < (rPG : ℝ) := Nat.sub_one_lt_floor (ρPG * (m : ℝ))
    linarith only [h2, hfl]
  have hrmax_sPE_le_rPG : r_max * (closeV3SPE ν - 1) ≤ rPG := by
    have h1 : ((r_max * (closeV3SPE ν - 1) : ℕ) : ℝ) ≤ (rPG : ℝ) := by
      push_cast
      have hLL1R : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
      have hL1R_pos : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast hL1_pos
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hν1 : ν ≤ 1 := by linarith only [hντ, hτ16]
      have hn_le_2L1m : (n : ℝ) ≤ 2 * (L1 : ℝ) * (m : ℝ) := by nlinarith only [hn_le_2Lm, hLL1R, hm0]
      have h2 : (ρPG * ν / (10000 * (L1 : ℝ))) * (n : ℝ) ≤ (ρPG * ν / (10000 * (L1 : ℝ))) * (2 * (L1 : ℝ) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hn_le_2L1m (by positivity)
      have h3 : (ρPG * ν / (10000 * (L1 : ℝ))) * (2 * (L1 : ℝ) * (m : ℝ)) = (ν / 5000) * (ρPG * (m : ℝ)) := by
        field_simp; ring
      have h4 : (ν / 5000) * (ρPG * (m : ℝ)) ≤ (1 / 2 : ℝ) * (ρPG * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hν1]) (mul_nonneg hρPG_pos.le hm0)
      linarith only [hrmax_sPE_bound, h2, h3, h4, hrPG_ge_half]
    exact_mod_cast h1
  have hdisj_Bc_CB : ∀ t idx, Disjoint BcPE (CB t idx) := fun t idx =>
    Finset.disjoint_left.mpr fun a ha1 ha2 => by
      rcases (hCB_full t idx).incident a ha2 with h | h
      · exact (hBcPE_noV0 a ha1).1 h
      · exact (hBcPE_noV0 a ha1).2 h
  have hdisj_Br_CB : ∀ t idx, Disjoint BrPE (CB t idx) := fun t idx =>
    Finset.disjoint_left.mpr fun a ha1 ha2 => by
      rcases (hCB_full t idx).incident a ha2 with h | h
      · exact (hBrPE_noV0 a ha1).1 h
      · exact (hBrPE_noV0 a ha1).2 h
  have hdisj_CB_Bc : Disjoint CB_all BcPE := by
    rw [Finset.disjoint_biUnion_left]; intro t _; rw [Finset.disjoint_biUnion_left]
    intro idx _; exact (hdisj_Bc_CB t idx).symm
  have hdisj_CB_Br : Disjoint CB_all BrPE := by
    rw [Finset.disjoint_biUnion_left]; intro t _; rw [Finset.disjoint_biUnion_left]
    intro idx _; exact (hdisj_Br_CB t idx).symm
  set PGstar : Finset (V × V) := CB_all ∪ BcPE ∪ BrPE
  have hPGstar_deg : ∀ v : V, v ∉ V0 →
      (dOut PGstar v : ℝ) ≤ (ν / 1000) * (rPG : ℝ) ∧ (dIn PGstar v : ℝ) ≤ (ν / 1000) * (rPG : ℝ) := by
    intro v hv
    have hCBv := cb_all_deg_le V0 CB hCB_block_vdisj v hv
    have hBcv := hBcPE_deg v hv
    have hBrv := hBrPE_deg v hv
    have hrmax_R : (r_max : ℝ) ≤ (ν / 50000) * (rPG : ℝ) := by
      have hs : 5000 ≤ closeV3SPE ν - 1 := by unfold closeV3SPE; have := closeV3SPEBlocks_ge ν; omega
      have hLL1R : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
      have hL1R_pos : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast hL1_pos
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hn_le : (n : ℝ) ≤ 2 * (L1 : ℝ) * (m : ℝ) := by nlinarith only [hn_le_2Lm, hLL1R, hm0]
      have h1 : (r_max : ℝ) * (5000 : ℝ) ≤ (r_max : ℝ) * ((closeV3SPE ν - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (Nat.cast_nonneg r_max)
      have h2 : (ρPG * ν / (10000 * (L1 : ℝ))) * (n : ℝ) ≤ (ν / 5000) * (ρPG * (m : ℝ)) := by
        have h2a := mul_le_mul_of_nonneg_left hn_le (show 0 ≤ ρPG * ν / (10000 * (L1 : ℝ)) by positivity)
        have h2b : (ρPG * ν / (10000 * (L1 : ℝ))) * (2 * (L1 : ℝ) * (m : ℝ)) = (ν / 5000) * (ρPG * (m : ℝ)) := by
          field_simp; ring
        linarith only [h2a, h2b]
      have h3 : (ν / 5000) * (ρPG * (m : ℝ)) ≤ (ν / 2500) * (rPG : ℝ) := by
        have := mul_le_mul_of_nonneg_left hrPG_ge_half hν0.le
        linarith only [this]
      linarith only [h1, hrmax_sPE_bound, h2, h3]
    have hBc_bound : 3 * closeRhoCA (d / 2) ηPE * (m : ℝ) ≤ (3 / 20000 : ℝ) * ν * (rPG : ℝ) := by
      have h1 : closeRhoCA (d / 2) ηPE ≤ ηPE / 2 := min_le_left _ _
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h2 : ηPE * (m : ℝ) ≤ (ν / 20000) * (ρPG * (m : ℝ)) := by
        dsimp only [ηPE, closeV3EtaPE]
        have ha : ρPG * d * ν ≤ ρPG * 1 * ν :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1.le hρPG_pos.le) hν0.le
        have hb := mul_le_mul_of_nonneg_right ha hm0
        have hc : ρPG * 1 * ν * (m : ℝ) = ν * (ρPG * (m : ℝ)) := by ring
        linarith only [hb, hc]
      have h3 : 3 * closeRhoCA (d / 2) ηPE * (m : ℝ) ≤ (3 / 2 : ℝ) * (ηPE * (m : ℝ)) := by
        have := mul_le_mul_of_nonneg_right h1 hm0
        linarith only [this]
      have h4 : (ν / 20000) * (ρPG * (m : ℝ)) ≤ (ν / 10000) * (rPG : ℝ) := by
        have := mul_le_mul_of_nonneg_left hrPG_ge_half hν0.le
        linarith only [this]
      linarith only [h2, h3, h4]
    have hBr_bound : (3 / 2 : ℝ) * (L1 : ℝ) * dR * (m : ℝ) ≤ (3 / 10000 : ℝ) * ν * (rPG : ℝ) := by
      have hL1R_pos : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast hL1_pos
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have heq : (3 / 2 : ℝ) * (L1 : ℝ) * dR * (m : ℝ) = (3 / 20000 : ℝ) * d * ν * (ρPG * (m : ℝ)) := by
        dsimp only [dR, closeV3DR]; field_simp; ring
      have h1 : d * ν * (ρPG * (m : ℝ)) ≤ 1 * ν * (2 * (rPG : ℝ)) := by
        have ha : d * ν ≤ 1 * ν := mul_le_mul_of_nonneg_right hd1.le hν0.le
        exact mul_le_mul ha (by linarith only [hrPG_ge_half]) (mul_nonneg hρPG_pos.le hm0) (by linarith only [hν0])
      rw [heq]; linarith only [h1]
    have hdo_le : dOut PGstar v ≤ dOut CB_all v + dOut BcPE v + dOut BrPE v := by
      dsimp [PGstar, dOut]
      rw [Finset.filter_union, Finset.filter_union]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hdi_le : dIn PGstar v ≤ dIn CB_all v + dIn BcPE v + dIn BrPE v := by
      dsimp [PGstar, dIn]
      rw [Finset.filter_union, Finset.filter_union]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hdoR : (dOut PGstar v : ℝ) ≤ (dOut CB_all v : ℝ) + (dOut BcPE v : ℝ) + (dOut BrPE v : ℝ) := by
      exact_mod_cast hdo_le
    have hdiR : (dIn PGstar v : ℝ) ≤ (dIn CB_all v : ℝ) + (dIn BcPE v : ℝ) + (dIn BrPE v : ℝ) := by
      exact_mod_cast hdi_le
    have hCBoR : (dOut CB_all v : ℝ) ≤ (r_max : ℝ) := by exact_mod_cast hCBv.1
    have hCBiR : (dIn CB_all v : ℝ) ≤ (r_max : ℝ) := by exact_mod_cast hCBv.2
    exact ⟨by linarith only [hdoR, hCBoR, hrmax_R, hBcv.1, hBc_bound, hBrv.1, hBr_bound, hν0, hrPG_le, hρPG_pos],
           by linarith only [hdiR, hCBiR, hrmax_R, hBcv.2, hBc_bound, hBrv.2, hBr_bound, hν0, hrPG_le, hρPG_pos]⟩
  have hPGstar_bal : ∑ v ∈ V1, dOut PGstar v = ∑ v ∈ V1, dIn PGstar v := by
    have hdo : ∀ v, dOut PGstar v = dOut CB_all v + dOut BcPE v + dOut BrPE v := fun v => by
      dsimp only [PGstar, dOut]
      rw [Finset.filter_union,
        Finset.card_union_of_disjoint ((Finset.disjoint_union_left.mpr ⟨hdisj_CB_Br, hdisj_Bc_Br⟩).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj_CB_Bc.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hdi : ∀ v, dIn PGstar v = dIn CB_all v + dIn BcPE v + dIn BrPE v := fun v => by
      dsimp only [PGstar, dIn]
      rw [Finset.filter_union,
        Finset.card_union_of_disjoint ((Finset.disjoint_union_left.mpr ⟨hdisj_CB_Br, hdisj_Bc_Br⟩).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj_CB_Bc.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    simp_rw [hdo, hdi, Finset.sum_add_distrib]
    rw [cb_all_balance V0 CB hCB_disj hCB_full,
        noV0_arc_balance BcPE V0 hBcPE_noV0,
        noV0_arc_balance BrPE V0 hBrPE_noV0]
  have hV1_ne : V1.Nonempty := by
    rw [← Finset.card_pos, blowup_card_V1 V0 Vc hVc_card hVc_disj hV0_disj hcover]
    exact Nat.mul_pos hL_pos hm_pos
  have hCA_out_n : ∀ v, v ∉ V0 → (dOut CA_chord v : ℝ) ≤ (ν / 400) * (n : ℝ) := fun v _ => by
    have h1 := (hCA_deg v).1
    have h2 := closeV3EtaChord_le_nu d η ν
    have hL7R : (7 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL7
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h7m : 7 * (m : ℝ) ≤ (n : ℝ) := by nlinarith only [hL7R, hm0, hLm_le_n]
    have h3 : closeV3EtaChord d η ν * (m : ℝ) ≤ (ν / 64) * (m : ℝ) := mul_le_mul_of_nonneg_right h2 hm0
    have h4 : (ν / 64) * (m : ℝ) ≤ (ν / 400) * (n : ℝ) := by nlinarith only [h7m, hν0]
    linarith only [h1, h3, h4]
  have hCA_in_n : ∀ v, v ∉ V0 → (dIn CA_chord v : ℝ) ≤ (ν / 400) * (n : ℝ) := fun v _ => by
    have h1 := (hCA_deg v).2
    have h2 := closeV3EtaChord_le_nu d η ν
    have hL7R : (7 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL7
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h7m : 7 * (m : ℝ) ≤ (n : ℝ) := by nlinarith only [hL7R, hm0, hLm_le_n]
    have h3 : closeV3EtaChord d η ν * (m : ℝ) ≤ (ν / 64) * (m : ℝ) := mul_le_mul_of_nonneg_right h2 hm0
    have h4 : (ν / 64) * (m : ℝ) ≤ (ν / 400) * (n : ℝ) := by nlinarith only [h7m, hν0]
    linarith only [h1, h3, h4]
  have hrPG_nu_sq : (rPG : ℝ) ≤ (ν ^ 2 / 100) * (n : ℝ) := by
    have h1 := closeV3RhoPG_le_nu_sq δ0 d η ν L1
    have hL1' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmn : (m : ℝ) ≤ (n : ℝ) := by nlinarith only [hL1', hm0, hLm_le_n]
    exact hrPG_le.trans ((mul_le_mul_of_nonneg_right h1 hm0).trans
      (mul_le_mul_of_nonneg_left hmn (by positivity)))
  obtain ⟨PG_comp, hcomp_sub, hcomp_noV0, hcomp_deg⟩ :=
    build_PG_comp hτα hν0 hντ hε_α hε_ν hn D CA_chord PGstar V0 hV1_ne hD_exp hD_reg hr_α
      (by rwa [hn] at hV0_card) hCA_out_n hCA_in_n (fun v hv => (hPGstar_deg v hv).1)
      (fun v hv => (hPGstar_deg v hv).2) hrPG_nu_sq hPGstar_bal
  -- Step 6: Pack PG := PGstar ∪ PG_comp into PgCert
  set PG : Finset (V × V) := PGstar ∪ PG_comp
  have hPGstar_subD' : PGstar ⊆ D' := by
    refine Finset.union_subset (Finset.union_subset ?_ hBcPE_subD') hBrPE_subD'
    intro a ha; rcases Finset.mem_biUnion.mp ha with ⟨t, _, ht⟩
    rcases Finset.mem_biUnion.mp ht with ⟨idx, _, hidx⟩
    exact hCB_subD' t idx hidx
  have hPG_subD' : PG ⊆ D' := Finset.union_subset hPGstar_subD' (hcomp_sub.trans Finset.sdiff_subset)
  have hdisj_star_comp : Disjoint PGstar PG_comp :=
    Finset.disjoint_right.mpr fun a ha => (Finset.mem_sdiff.mp (hcomp_sub ha)).2
  have hPG_bireg : IsV0Biregular V0 PG rPG (r_max * (closeV3SPE ν - 1)) := by
    constructor
    · intro v hv
      have hle_out : dOut PGstar v ≤ rPG := by
        have h1 := (hPGstar_deg v hv).1
        have hν1 : ν ≤ 1 := by linarith only [hντ, hτ16]
        have hr0 : (0 : ℝ) ≤ (rPG : ℝ) := Nat.cast_nonneg rPG
        have : (dOut PGstar v : ℝ) ≤ (rPG : ℝ) := by nlinarith only [h1, hν0, hν1, hr0]
        exact_mod_cast this
      have hle_in : dIn PGstar v ≤ rPG := by
        have h1 := (hPGstar_deg v hv).2
        have hν1 : ν ≤ 1 := by linarith only [hντ, hτ16]
        have hr0 : (0 : ℝ) ≤ (rPG : ℝ) := Nat.cast_nonneg rPG
        have : (dIn PGstar v : ℝ) ≤ (rPG : ℝ) := by nlinarith only [h1, hν0, hν1, hr0]
        exact_mod_cast this
      constructor
      · dsimp [PG, dOut]
        rw [Finset.filter_union,
          Finset.card_union_of_disjoint (hdisj_star_comp.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        change dOut PGstar v + dOut PG_comp v = rPG
        rw [(hcomp_deg v hv).1]; omega
      · dsimp [PG, dIn]
        rw [Finset.filter_union,
          Finset.card_union_of_disjoint (hdisj_star_comp.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        change dIn PGstar v + dIn PG_comp v = rPG
        rw [(hcomp_deg v hv).2]; omega
    · intro x hx
      have hBc0 : dOut BcPE x = 0 ∧ dIn BcPE x = 0 := by
        constructor <;> simp only [dOut, dIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        · intro a ha h1; exact (hBcPE_noV0 a ha).1 (h1 ▸ hx)
        · intro a ha h2; exact (hBcPE_noV0 a ha).2 (h2 ▸ hx)
      have hBr0 : dOut BrPE x = 0 ∧ dIn BrPE x = 0 := by
        constructor <;> simp only [dOut, dIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        · intro a ha h1; exact (hBrPE_noV0 a ha).1 (h1 ▸ hx)
        · intro a ha h2; exact (hBrPE_noV0 a ha).2 (h2 ▸ hx)
      have hcomp0 : dOut PG_comp x = 0 ∧ dIn PG_comp x = 0 := by
        constructor <;> simp only [dOut, dIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        · intro a ha h1; exact (hcomp_noV0 a ha).1 (h1 ▸ hx)
        · intro a ha h2; exact (hcomp_noV0 a ha).2 (h2 ▸ hx)
      constructor
      · dsimp only [PG, dOut]
        rw [Finset.filter_union,
          Finset.card_union_of_disjoint (hdisj_star_comp.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        dsimp only [PGstar]
        rw [Finset.filter_union,
          Finset.card_union_of_disjoint ((Finset.disjoint_union_left.mpr ⟨hdisj_CB_Br, hdisj_Bc_Br⟩).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          Finset.filter_union,
          Finset.card_union_of_disjoint (hdisj_CB_Bc.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        change dOut CB_all x + dOut BcPE x + dOut BrPE x + dOut PG_comp x = _
        rw [(hCB_V0_deg x hx).1, hBc0.1, hBr0.1, hcomp0.1]; omega
      · dsimp only [PG, dIn]
        rw [Finset.filter_union,
          Finset.card_union_of_disjoint (hdisj_star_comp.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        dsimp only [PGstar]
        rw [Finset.filter_union,
          Finset.card_union_of_disjoint ((Finset.disjoint_union_left.mpr ⟨hdisj_CB_Br, hdisj_Bc_Br⟩).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          Finset.filter_union,
          Finset.card_union_of_disjoint (hdisj_CB_Bc.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        change dIn CB_all x + dIn BcPE x + dIn BrPE x + dIn PG_comp x = _
        rw [(hCB_V0_deg x hx).2, hBc0.2, hBr0.2, hcomp0.2]; omega
  refine ⟨{
    PG := PG
    rPG := rPG
    hPG_sub := hPG_subD'.trans Finset.sdiff_subset
    hPG_disj := Finset.disjoint_left.mpr fun a ha => (Finset.mem_sdiff.mp (hPG_subD' ha)).2
    hrPG_le := hrPG_le
    hrmax_le_rPG := hrmax_sPE_le_rPG
    hPG_bireg := hPG_bireg
    sty := sty
    cbStyle := cbStyleDef ν
    hcbStyle_card := cbStyleDef_card ν
    CB := CB
    hCB_sub := fun t idx a ha => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, ha⟩⟩)))
    hCB_disj := hCB_disj
    hCB_full := hCB_full
    hCB_style := hCB_style
    hCB_block_vdisj := hCB_block_vdisj
    BcPE := BcPE
    BrPE := BrPE
    hBcPE_sub := fun a ha => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
    hBrPE_sub := fun a ha => Finset.mem_union_left _ (Finset.mem_union_right _ ha)
    hdisj_Bc_Br := hdisj_Bc_Br
    hdisj_Bc_CB := hdisj_Bc_CB
    hdisj_Br_CB := hdisj_Br_CB
    hBcPE_cyclic := hBcPE_cyclic
    hBrPE_noV0 := hBrPE_noV0
    hD'_style_out := hD'_style_out
    hD'_style_in := hD'_style_in
    hBcPE_style_out := fun i b u hu => (hBc_sout i b u hu).trans (by
      exact_mod_cast Finset.card_le_card (fun w hw =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩⟩))
    hBcPE_style_in := fun i b w hw => (hBc_sin i b w hw).trans (by
      exact_mod_cast Finset.card_le_card (fun u hu =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩⟩))
    hBcPE_good := fun i X Y hX hY hXc hYc => (hBc_good i X Y hX hY hXc hYc).trans (by
      exact_mod_cast Finset.card_le_card (fun e he =>
        Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp he).1⟩,
          (Finset.mem_filter.mp he).2⟩))
    hBrPE_dense := fun p hpR X Y hX hY hXc hYc => (hBr_dense ⟨p, hpR⟩ X Y hX hY hXc hYc).trans (by
      exact_mod_cast Finset.card_le_card (fun e he =>
        Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
          ⟨(⟨p, hpR⟩ : {q : Fin L × Fin L // q ∈ R}), Finset.mem_attach _ _, (Finset.mem_filter.mp he).1⟩,
          (Finset.mem_filter.mp he).2⟩))
  }⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild
