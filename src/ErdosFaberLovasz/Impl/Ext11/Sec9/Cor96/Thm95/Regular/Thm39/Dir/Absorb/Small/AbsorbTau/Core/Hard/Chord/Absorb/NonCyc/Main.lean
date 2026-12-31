import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Seq.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Walk.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc.ExcCore
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc.BalLayers
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc.ChordPool

/-!
# Balanced non-cyclic core `(Be, Bq, Bu)` for the Section 9 hard-regime chord absorber

Assembles `build_exc_core_and_layers`, `build_bal_layers`, `build_chord_pool`, and the
mainline short chord-sequence and universal-walk theorems to prove
`HardChordNonCyclicBuildStatement` (`EFL_HC_S9_ABSORB_NONCYC`).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux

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
    rw [Finset.card_biUnion (fun i _ j _ hij => hVc_disj i j hij)]
    simp [hVc_card]
  calc Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ = (V0 ∪ (Finset.univ : Finset (Fin L)).biUnion Vc).card := by rw [hunion]
    _ = V0.card + ((Finset.univ : Finset (Fin L)).biUnion Vc).card := Finset.card_union_of_disjoint hdisj
    _ = V0.card + L * m := by rw [hbi]

set_option maxHeartbeats 600000 in
theorem hard_chord_noncyc_build : HardChordNonCyclicBuildStatement := by
  intro _hExc α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  obtain ⟨Lc, hLc7, hcs_all⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Seq.chord_sequence
      α ν τ hα0 hα1 hν0 hντ hτα hτ6
  obtain ⟨Lw, hLw7, huw_all⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Walk.universal_walk_from_chord
      ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Seq.chord_sequence
      α ν τ hα0 hα1 hν0 hντ hτα hτ6
  let L0 : ℕ := max Lc Lw
  have hL0_7 : 7 ≤ L0 := le_trans hLc7 (le_max_left _ _)
  let ε0 : ℝ := min (δ0 / 4) (min (d / 16) (min (d * δ0 / 10000) (d * ν ^ 2 / 100000)))
  have hε0_pos : 0 < ε0 := by
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hε0_δ : ε0 ≤ δ0 / 4 := min_le_left _ _
  have hε0_lt1 : ε0 < 1 := by linarith
  refine ⟨L0, hL0_7, ε0, hε0_pos, hε0_lt1, hε0_δ, ?_⟩
  intro L1 hL0L1 η hη0 hηδ ρE hρE0 hρEδ γ_max hγm0 hγmδ
  have hL1_pos : (0 : ℝ) < (L1 : ℝ) := by
    have : 0 < L1 := by omega
    exact_mod_cast this
  let γ : ℝ := min γ_max (min (d * ν / (1000000 * (L1 : ℝ) ^ 3)) (ρE * ν / (100000000 * (L1 : ℝ) ^ 3)))
  have hγ_pos : 0 < γ :=
    lt_min hγm0 (lt_min (by positivity) (by positivity))
  have hγ_le_max : γ ≤ γ_max := min_le_left _ _
  let M_req : ℕ :=
    Nat.ceil (512 / ρE) + Nat.ceil (1000 / d) +
    Nat.ceil ((200 / d) * (12 / ν + 2)) + Nat.ceil (48 / ν)
  let n0 : ℕ := max 3 (2 * L1 * M_req + Nat.ceil (200 / γ))
  have hn0_3 : 3 ≤ n0 := le_max_left _ _
  refine ⟨γ, hγ_pos, hγ_le_max, n0, hn0_3, ?_⟩
  intro n hn0 V _ _ hVcard D _ _ r _ hD_reg ε hε0 hεle V0 L m Vc R hL0L hLL1 hsetup _ hr_gt
  rcases hsetup with
    ⟨hm_pos_nat, hVc_card, hVc_disj, hV0_disj, hV0_card, hV_cover,
     hR_loopless, hR_exp, hR_deg, hR_reg, hR_cyc, hD_cyc_out, hD_cyc_in⟩
  have hL_pos : 0 < L := by omega
  have hε_d16 : ε ≤ d / 16 := le_trans hεle (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_dδ : ε ≤ d * δ0 / 10000 :=
    le_trans hεle (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_dν : ε ≤ d * ν ^ 2 / 100000 :=
    le_trans hεle (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hε_half : ε ≤ 1 / 2 := by linarith
  have hε_d2 : ε ≤ d / 2 := by linarith
  have hε_route : 76800 * ε ≤ d * ν ^ 2 := by linarith
  have hcard_eq : n = V0.card + L * m := by
    rw [← hVcard]; exact card_V_eq_V0_add_L_mul_m hVc_card hVc_disj hV0_disj hV_cover
  have hV0_n : (V0.card : ℝ) ≤ ε * (n : ℝ) := by simpa [hVcard] using hV0_card
  have hn_le_2Lm : (n : ℝ) ≤ 2 * (L : ℝ) * (m : ℝ) := by
    have hsum : (n : ℝ) = (V0.card : ℝ) + (L : ℝ) * (m : ℝ) := by exact_mod_cast hcard_eq
    have hεn : ε * (n : ℝ) ≤ (1 / 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hε_half (by positivity)
    linarith
  have hV0_le_2εLm : (V0.card : ℝ) ≤ 2 * ε * (L : ℝ) * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hn_le_2Lm (le_of_lt hε0)
    linarith
  have hMreq_le_m : (M_req : ℝ) ≤ (m : ℝ) := by
    have hn_ge : 2 * L1 * M_req ≤ n := le_trans (Nat.le_add_right _ _) (le_trans (le_max_right _ _) hn0)
    have h1 : (2 * (L1 : ℝ)) * (M_req : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have hL_le : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have h2 : 2 * (L : ℝ) * (m : ℝ) ≤ (2 * (L1 : ℝ)) * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_right hL_le hm_nn; linarith
    have h3 : (2 * (L1 : ℝ)) * (M_req : ℝ) ≤ (2 * (L1 : ℝ)) * (m : ℝ) := le_trans h1 (le_trans hn_le_2Lm h2)
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hm_ρE : 512 / ρE ≤ (m : ℝ) := by
    have h1 : 512 / ρE ≤ (Nat.ceil (512 / ρE) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (512 / ρE) : ℝ) ≤ (M_req : ℝ) := by
      exact_mod_cast (show Nat.ceil (512 / ρE) ≤ M_req by dsimp only [M_req]; omega)
    linarith
  have hρEm_ge : (512 : ℝ) ≤ ρE * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm_ρE (le_of_lt hρE0)
    rwa [mul_div_cancel₀ _ (ne_of_gt hρE0)] at this
  have hm_big : (1000 / d : ℝ) ≤ (m : ℝ) := by
    have h1 : 1000 / d ≤ (Nat.ceil (1000 / d) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1000 / d) : ℝ) ≤ (M_req : ℝ) := by
      exact_mod_cast (show Nat.ceil (1000 / d) ≤ M_req by dsimp only [M_req]; omega)
    linarith
  have hstep_m2 : (12 / ν : ℝ) + 2 ≤ (d / 200) * (m : ℝ) := by
    have h1 : (200 / d) * (12 / ν + 2) ≤ (Nat.ceil ((200 / d) * (12 / ν + 2)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((200 / d) * (12 / ν + 2)) : ℝ) ≤ (M_req : ℝ) := by
      exact_mod_cast (show Nat.ceil ((200 / d) * (12 / ν + 2)) ≤ M_req by dsimp only [M_req]; omega)
    have h3 : (200 / d) * (12 / ν + 2) ≤ (m : ℝ) := le_trans h1 (le_trans h2 hMreq_le_m)
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ d / 200 by positivity)
    have hmul : (d / 200) * ((200 / d) * (12 / ν + 2)) = 12 / ν + 2 := by
      field_simp [ne_of_gt hd0]; ring
    rwa [hmul] at h4
  have hstep_m : (12 / ν : ℝ) + 1 ≤ (d / 200) * (m : ℝ) := by linarith
  have hMw_ge : (d / 400) * (m : ℝ) ≤ (Nat.floor ((d / 200) * (m : ℝ)) : ℝ) := by
    have hfl : (d / 200) * (m : ℝ) - 1 < (Nat.floor ((d / 200) * (m : ℝ)) : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (2 : ℝ) ≤ (d / 200) * (m : ℝ) := by
      have : (0 : ℝ) ≤ 12 / ν := by positivity
      linarith
    linarith
  have hstep_small : (12 / ν : ℝ) ≤ (m : ℝ) / 4 := by
    have h1 : 48 / ν ≤ (Nat.ceil (48 / ν) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (48 / ν) : ℝ) ≤ (M_req : ℝ) := by
      exact_mod_cast (show Nat.ceil (48 / ν) ≤ M_req by dsimp only [M_req]; omega)
    have h48 : 48 / ν = 4 * (12 / ν) := by ring
    linarith
  have hγn_ge : (200 : ℝ) ≤ γ * (n : ℝ) := by
    have hn_ge : Nat.ceil (200 / γ) ≤ n := le_trans (Nat.le_add_left _ _) (le_trans (le_max_right _ _) hn0)
    have h1 : 200 / γ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn_ge)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hγ_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hγ_pos)] at h2
  -- Choose `rE = 2^t` in `[(ρE / 4) * m, ρE * m]` with `256 ≤ rE`.
  let Mρ : ℕ := Nat.floor (ρE * (m : ℝ))
  have hMρ_ge : 512 ≤ Mρ := by
    have h1 : (512 : ℝ) ≤ ρE * (m : ℝ) := hρEm_ge
    exact Nat.le_floor h1
  let t : ℕ := Nat.log 2 Mρ
  let rE : ℕ := 2 ^ t
  have hrE_le_Mρ : rE ≤ Mρ := Nat.pow_log_le_self 2 (by omega)
  have hMρ_lt_2rE : Mρ < 2 * rE := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Mρ
    simpa [rE, t, pow_succ, mul_comm] using this
  have hrE_ge : 256 ≤ rE := by omega
  have hrE_le_ρEm : (rE : ℝ) ≤ ρE * (m : ℝ) :=
    le_trans (by exact_mod_cast hrE_le_Mρ) (Nat.floor_le (by positivity))
  have hrE_ge_ρEm : (ρE / 4) * (m : ℝ) ≤ (rE : ℝ) := by
    have h1 : ρE * (m : ℝ) - 1 < (Mρ : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (Mρ : ℝ) < 2 * (rE : ℝ) := by exact_mod_cast hMρ_lt_2rE
    linarith
  have hrE_le_m : rE ≤ m := by
    have h1 : (rE : ℝ) ≤ (m : ℝ) := by
      have hρ1 : ρE ≤ 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hρ1 (show (0 : ℝ) ≤ (m : ℝ) by positivity)
      linarith
    exact_mod_cast h1
  have hrE_le_δn : ((2 ^ t : ℕ) : ℝ) ≤ (δ0 / 4) * (Fintype.card V : ℝ) := by
    have hm_le_n : (m : ℝ) ≤ (Fintype.card V : ℝ) := by
      rw [hVcard]
      have h1 : m ≤ L * m := Nat.le_mul_of_pos_left m hL_pos
      exact_mod_cast (show m ≤ n by omega)
    have h1 : ((2 ^ t : ℕ) : ℝ) ≤ (δ0 / 4) * (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hρEδ (show (0 : ℝ) ≤ (m : ℝ) by positivity)
      exact le_trans hrE_le_ρEm hmul
    have h2 : (δ0 / 4) * (m : ℝ) ≤ (δ0 / 4) * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_left hm_le_n (by positivity)
    exact le_trans h1 h2
  have hV0_small : (33 + 800 / d) * (V0.card : ℝ) ≤ (δ0 / 4) * (Fintype.card V : ℝ) := by
    have hcoef : (33 + 800 / d) * ε ≤ δ0 / 4 := by
      have h1 : 33 + 800 / d ≤ 833 / d := by
        have h33 : (33 : ℝ) ≤ 33 / d := by rw [le_div_iff₀ hd0]; linarith
        have hadd : 33 / d + 800 / d = 833 / d := by ring
        linarith
      have h2 : (33 + 800 / d) * ε ≤ (833 / d) * (d * δ0 / 10000) :=
        mul_le_mul h1 hε_dδ (le_of_lt hε0) (by positivity)
      have h3 : (833 / d) * (d * δ0 / 10000) = 833 * δ0 / 10000 := by
        field_simp [ne_of_gt hd0]; ring
      linarith
    have h1 := mul_le_mul_of_nonneg_left hV0_card (show (0 : ℝ) ≤ 33 + 800 / d by positivity)
    have h2 := mul_le_mul_of_nonneg_right hcoef (show (0 : ℝ) ≤ (Fintype.card V : ℝ) by positivity)
    linarith
  -- Step 1: Build exceptional core `Be` and dyadic layers `E`.
  obtain ⟨Be, E, hBe_sub, hE_disj, hBe_eq, hE_full, hE_acyc, hE_dyadic, hE_c⟩ :=
    build_exc_core_and_layers D r hD_reg V0 Vc hVc_card hVc_disj hV0_disj hV_cover
      d δ0 hd0 t hrE_ge hm_big hV0_small (by simpa [hVcard] using hr_gt) hrE_le_δn
  -- Step 2: Build cluster-balancing layers `Q` and `Bq`.
  have hcs := hcs_all L hL_pos (le_trans (le_max_left _ _) hL0L) R hR_loopless hR_exp hR_deg hR_cyc
  obtain ⟨Bq, Q, hBq_sub, hdisj_e_q, hBq_noV0, hQ_disj, hBq_eq, hQ_acyc, hEQ_vdisj,
      hEQ_bal, hQ_prefix, hBq_pair, hEQ_avoid_D_out, hEQ_avoid_D_in⟩ :=
    build_bal_layers hL_pos hd0 hd1 hν0 hε_d16 hm_pos_nat D Be V0 Vc R
      hVc_card hVc_disj hV0_disj hV_cover hR_loopless hR_reg hD_cyc_out hD_cyc_in
      hcs E hBe_eq hE_full hE_acyc hE_c hrE_le_m hV0_le_2εLm hMw_ge hε_route hstep_m hm_big
  -- Step 3: Build universal walk `U` and chord-sequence pool `Bu`.
  let ℓ0 : ℕ := Nat.ceil (144 / ν ^ 2)
  have hℓ0 : (144 / ν ^ 2 : ℝ) ≤ (ℓ0 : ℝ) := Nat.le_ceil _
  obtain ⟨U⟩ := huw_all L hL_pos (le_trans (le_max_right _ _) hL0L) R hR_loopless hR_exp hR_deg hR_cyc ℓ0 hℓ0
  let Nu : ℕ := 4 * (100 * Nat.ceil (γ * (n : ℝ)) + 100) * n
  have hNu_r : (L : ℝ) * (Nu : ℝ) * (6 / ν) ≤ 19296 * γ * (L1 : ℝ) ^ 3 * (m : ℝ) ^ 2 / ν := by
    have hceil_lt : (Nat.ceil (γ * (n : ℝ)) : ℝ) < γ * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hNu_le1 : (Nu : ℝ) ≤ 804 * γ * (n : ℝ) ^ 2 := by
      have hcast : (Nu : ℝ) = 4 * (100 * (Nat.ceil (γ * (n : ℝ)) : ℝ) + 100) * (n : ℝ) := by
        dsimp only [Nu]; push_cast; ring
      rw [hcast]
      have hinner : 4 * (100 * (Nat.ceil (γ * (n : ℝ)) : ℝ) + 100) ≤ 804 * (γ * (n : ℝ)) := by linarith
      have := mul_le_mul_of_nonneg_right hinner (show (0 : ℝ) ≤ (n : ℝ) by positivity)
      linarith
    have hnsq : (n : ℝ) ^ 2 ≤ 4 * (L : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
      have := mul_le_mul hn_le_2Lm hn_le_2Lm (by positivity) (by positivity)
      linarith
    have hL_le : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
    have hL3 : (L : ℝ) ^ 3 ≤ (L1 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hL_le 3
    have hNu_le2 : (L : ℝ) * (Nu : ℝ) ≤ 3216 * γ * (L1 : ℝ) ^ 3 * (m : ℝ) ^ 2 := by
      have h1 : (L : ℝ) * (Nu : ℝ) ≤ (L : ℝ) * (804 * γ * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hNu_le1 (by positivity)
      have h2 : (L : ℝ) * (804 * γ * (n : ℝ) ^ 2) ≤ (L : ℝ) * (804 * γ * (4 * (L : ℝ) ^ 2 * (m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnsq (by positivity)) (by positivity)
      have h3 : (L : ℝ) * (804 * γ * (4 * (L : ℝ) ^ 2 * (m : ℝ) ^ 2)) = 3216 * γ * (L : ℝ) ^ 3 * (m : ℝ) ^ 2 := by ring
      have h4 : 3216 * γ * (L : ℝ) ^ 3 * (m : ℝ) ^ 2 ≤ 3216 * γ * (L1 : ℝ) ^ 3 * (m : ℝ) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hL3 (show (0 : ℝ) ≤ 3216 * γ * (m : ℝ) ^ 2 by positivity)
        linarith
      linarith
    have h5 := mul_le_mul_of_nonneg_right hNu_le2 (show (0 : ℝ) ≤ 6 / ν by positivity)
    have h6 : 3216 * γ * (L1 : ℝ) ^ 3 * (m : ℝ) ^ 2 * (6 / ν) =
        19296 * γ * (L1 : ℝ) ^ 3 * (m : ℝ) ^ 2 / ν := by ring
    linarith
  have hNu_pair : (L : ℝ) * (Nu : ℝ) * (6 / ν) < (d / 16) * (m : ℝ) ^ 2 := by
    have hγd : γ ≤ d * ν / (1000000 * (L1 : ℝ) ^ 3) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have h1 : 19296 * γ * (L1 : ℝ) ^ 3 * (m : ℝ) ^ 2 / ν ≤
        19296 * (d * ν / (1000000 * (L1 : ℝ) ^ 3)) * (L1 : ℝ) ^ 3 * (m : ℝ) ^ 2 / ν := by
      gcongr
    have h2 : 19296 * (d * ν / (1000000 * (L1 : ℝ) ^ 3)) * (L1 : ℝ) ^ 3 * (m : ℝ) ^ 2 / ν =
        (19296 / 1000000) * d * (m : ℝ) ^ 2 := by
      field_simp [ne_of_gt hν0, ne_of_gt hL1_pos]; ring
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
    have hdm2_pos : (0 : ℝ) < d * (m : ℝ) ^ 2 := by positivity
    linarith
  have hNu_deg : 2 * ((L : ℝ) * (Nu : ℝ) * (6 / ν)) ≤ ((m : ℝ) / 4) * ((rE / 16 : ℕ) : ℝ) := by
    have hγρ : γ ≤ ρE * ν / (100000000 * (L1 : ℝ) ^ 3) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have h1 : 2 * (19296 * γ * (L1 : ℝ) ^ 3 * (m : ℝ) ^ 2 / ν) ≤
        2 * (19296 * (ρE * ν / (100000000 * (L1 : ℝ) ^ 3)) * (L1 : ℝ) ^ 3 * (m : ℝ) ^ 2 / ν) := by
      gcongr
    have h2 : 2 * (19296 * (ρE * ν / (100000000 * (L1 : ℝ) ^ 3)) * (L1 : ℝ) ^ 3 * (m : ℝ) ^ 2 / ν) =
        (38592 / 100000000) * ρE * (m : ℝ) ^ 2 := by
      field_simp [ne_of_gt hν0, ne_of_gt hL1_pos]; ring
    have hrE16_r : (ρE / 128) * (m : ℝ) ≤ ((rE / 16 : ℕ) : ℝ) := by
      have hnat : rE ≤ 32 * (rE / 16) := by omega
      have hcast : (rE : ℝ) ≤ 32 * ((rE / 16 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have h3 : ((m : ℝ) / 4) * ((ρE / 128) * (m : ℝ)) ≤ ((m : ℝ) / 4) * ((rE / 16 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hrE16_r (by positivity)
    have h4 : ((m : ℝ) / 4) * ((ρE / 128) * (m : ℝ)) = (1 / 512) * ρE * (m : ℝ) ^ 2 := by ring
    have hρm2_nn : (0 : ℝ) ≤ ρE * (m : ℝ) ^ 2 := by positivity
    linarith
  have hBe_V0 : ∀ a ∈ Be, a.1 ∈ V0 ∨ a.2 ∈ V0 := by
    intro a ha; rw [hBe_eq, Finset.mem_biUnion] at ha
    obtain ⟨j, _, haj⟩ := ha; exact (hE_full j).incident a haj
  obtain ⟨Bu, P, hBu_sub, hdisj_e_u, hdisj_q_u, hBu_noV0, hP_disj, hBu_eq, hP_copy, hBu_deg⟩ :=
    build_chord_pool hL_pos hd0 hε_d2 hε_half hm_pos_nat hν0 D Be Bq V0 Vc R U
      hVc_card hVc_disj hV0_disj hR_loopless hR_reg hBe_V0 hBq_pair rE Nu (by omega)
      hNu_pair hNu_deg hstep_small
  -- Step 4: Combined non-cyclic degree bound `≤ rE / 2`.
  have hnoncyc_deg : ∀ v : V, v ∉ V0 →
      dOut (Be ∪ Bq ∪ Bu) v ≤ rE / 2 ∧ dIn (Be ∪ Bq ∪ Bu) v ≤ rE / 2 := by
    intro v hv
    have hBe_deg : dOut Be v + dIn Be v ≤ rE / 8 + 2 := by
      have h := hE_dyadic t 0 (by simp [rE]) v hv
      have hfilt : (Finset.univ.filter (fun j : Fin (2 ^ t) => 0 * 2 ^ t ≤ j.1 ∧ j.1 < (0 + 1) * 2 ^ t)).biUnion E = Be := by
        rw [hBe_eq]; congr 1; ext j; simp [Fin.is_lt]
      rw [hfilt] at h; exact h
    have hBq_deg : dOut Bq v + dIn Bq v ≤ rE / 5 + 2 := by
      have h := hQ_prefix rE le_rfl v hv
      have hfilt : (Finset.univ.filter (fun j : Fin rE => j.1 < rE)).biUnion Q = Bq := by
        rw [hBq_eq]; congr 1; ext j; simp [Fin.is_lt]
      rw [hfilt] at h; exact h
    have hBu_d := hBu_deg v hv
    have hout : dOut (Be ∪ Bq ∪ Bu) v ≤ dOut Be v + dOut Bq v + dOut Bu v := by
      unfold dOut
      rw [Finset.filter_union, Finset.filter_union]
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hin : dIn (Be ∪ Bq ∪ Bu) v ≤ dIn Be v + dIn Bq v + dIn Bu v := by
      unfold dIn
      rw [Finset.filter_union, Finset.filter_union]
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    exact ⟨by omega, by omega⟩
  refine ⟨rE, ℓ0, U, hrE_ge_ρEm, hrE_le_ρEm, ⟨{
    t := t
    hrE_pow := rfl
    hrE_ge := hrE_ge
    Be := Be
    Bq := Bq
    Bu := Bu
    hBe_sub := hBe_sub
    hBq_sub := hBq_sub
    hBu_sub := hBu_sub
    hdisj_e_q := hdisj_e_q
    hdisj_e_u := hdisj_e_u
    hdisj_q_u := hdisj_q_u
    hBq_noV0 := hBq_noV0
    hBu_noV0 := hBu_noV0
    E := E
    hE_disj := hE_disj
    hBe_eq := hBe_eq
    hE_full := hE_full
    hE_acyc := hE_acyc
    hE_dyadic := hE_dyadic
    Q := Q
    hQ_disj := hQ_disj
    hBq_eq := hBq_eq
    hQ_acyc := hQ_acyc
    hEQ_vdisj := hEQ_vdisj
    hEQ_bal := hEQ_bal
    hQ_prefix := hQ_prefix
    hEQ_avoid_D_out := hEQ_avoid_D_out
    hEQ_avoid_D_in := hEQ_avoid_D_in
    Nu := Nu
    hNu_ge := le_rfl
    P := P
    hP_disj := hP_disj
    hBu_eq := hBu_eq
    hP_copy := hP_copy
    hBu_deg := hBu_deg
    hnoncyc_deg := hnoncyc_deg
  }⟩⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc
