import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu.BuildPrefixPool

/-!
# Main theorem `prefix_bu_build` (`EFL_HC_S9_CLOSE_PREFIX_BU`)

Constructs a well-spread prefix-layered chord-bundle replacement `C'` (`PrefixCleanBuCert`)
for any `BalancedNonCyclicCert` `C`, preserving `(E, Q, Be, Bq)` verbatim and rebuilding
`Bu'` on prefix layers `[0, rE / 2)` via `build_prefix_bu_pool`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu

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
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

private lemma exp_neg_le_div_pow4 {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 24 / x ^ 4 := by
  have h1 : x ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx.le 4
  have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfact] at h1
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx 4)]
  nlinarith only [h1]

private lemma exp_neg_le_div_pow2 {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 2 / x ^ 2 := by
  have h1 : x ^ 2 / (Nat.factorial 2 : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx.le 2
  have hfact : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfact] at h1
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx 2)]
  nlinarith only [h1]

private lemma closeV3_param_bounds {δ0 d η ν : ℝ} {L1 : ℕ}
    (hδ00 : 0 < δ0) (hd0 : 0 < d) (hd1 : d < 1) (hη0 : 0 < η) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hL1 : 0 < L1) :
    let ηc := closeV3EtaChord d η ν
    let ρCA := closeRhoCA d ηc
    let ρE := closeV3RhoE δ0 d η ν
    0 < ηc ∧ ηc ≤ d ^ 2 / 100000 ∧
    0 < ρCA ∧ ρCA ≤ d / 8 ∧ ρCA ≤ d ^ 2 / 200000 ∧
    0 < ρE ∧ ρE ≤ d ^ 3 / 100000000 ∧
    closeV3GammaMax δ0 d η ν L1 ≤ ρE * ρCA * d ^ 4 * ν / ((10 : ℝ) ^ 54 * (L1 : ℝ) ^ 4) := by
  have hL1r : (0 : ℝ) < (L1 : ℝ) := Nat.cast_pos.2 hL1
  have hηc_pos : 0 < closeV3EtaChord d η ν := by
    unfold closeV3EtaChord; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hηc_d2 : closeV3EtaChord d η ν ≤ d ^ 2 / 100000 := by
    unfold closeV3EtaChord; exact min_le_of_right_le (min_le_left _ _)
  have hρCA_pos : 0 < closeRhoCA d (closeV3EtaChord d η ν) := by
    unfold closeRhoCA; exact lt_min (by positivity) (by positivity)
  have hρCA_d8 : closeRhoCA d (closeV3EtaChord d η ν) ≤ d / 8 := by unfold closeRhoCA; exact min_le_right _ _
  have hρCA_d2 : closeRhoCA d (closeV3EtaChord d η ν) ≤ d ^ 2 / 200000 := by
    have h1 : closeRhoCA d (closeV3EtaChord d η ν) ≤ closeV3EtaChord d η ν / 2 := by
      unfold closeRhoCA; exact min_le_left _ _
    linarith only [h1, hηc_d2]
  have hα0_pos : 0 < closeAlpha0 d (closeV3EtaChord d η ν) := by unfold closeAlpha0; positivity
  have hα0_le : closeAlpha0 d (closeV3EtaChord d η ν) ≤ d ^ 3 / 6400000 := by
    unfold closeAlpha0
    have h1 := mul_le_mul_of_nonneg_left hρCA_d2 hd0.le
    nlinarith only [h1]
  have hτ0_pos : 0 < closeTau0 d (closeV3EtaChord d η ν) := by unfold closeTau0; positivity
  have hν0_pos : 0 < closeNu0 d (closeV3EtaChord d η ν) := by
    unfold closeNu0; exact lt_min (by positivity) (by positivity)
  have hρE_pos : 0 < closeV3RhoE δ0 d η ν := by
    unfold closeV3RhoE closeRhoE
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hρE_le : closeV3RhoE δ0 d η ν ≤ d ^ 3 / 100000000 := by
    have h1 : closeV3RhoE δ0 d η ν ≤ d * closeAlpha0 d (closeV3EtaChord d η ν) / 256 := by
      unfold closeV3RhoE closeRhoE
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 : d * closeAlpha0 d (closeV3EtaChord d η ν) ≤ d * (d ^ 3 / 6400000) :=
      mul_le_mul_of_nonneg_left hα0_le hd0.le
    have hd4 : d ^ 4 ≤ d ^ 3 := by
      have : d ^ 4 = d ^ 3 * d := by ring
      nlinarith only [this, hd1, pow_pos hd0 3]
    have h2' : d * (d ^ 3 / 6400000) = d ^ 4 / 6400000 := by ring
    linarith only [h1, h2, h2', hd4, pow_pos hd0 3]
  have hγ_le : closeV3GammaMax δ0 d η ν L1 ≤
      closeV3RhoE δ0 d η ν * closeRhoCA d (closeV3EtaChord d η ν) * d ^ 4 * ν /
        ((10 : ℝ) ^ 54 * (L1 : ℝ) ^ 4) := by
    have h1 : closeV3GammaMax δ0 d η ν L1 ≤
        closeV3RhoPG δ0 d η ν L1 * ν / (10000 * (closeV3SPE ν : ℝ) * (L1 : ℝ)) := by
      unfold closeV3GammaMax
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : closeV3RhoPG δ0 d η ν L1 ≤
        closeV3RhoE δ0 d η ν * closeRhoCA d (closeV3EtaChord d η ν) * d ^ 30 * ν ^ 2 /
          ((10 : ℝ) ^ 50 * (L1 : ℝ) ^ 3) := by
      unfold closeV3RhoPG closeV3RhoE
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hsPE : (1 : ℝ) ≤ (closeV3SPE ν : ℝ) := by
      have : 1 ≤ closeV3SPE ν := by unfold closeV3SPE; omega
      exact_mod_cast this
    have h3 : closeV3RhoPG δ0 d η ν L1 * ν / (10000 * (closeV3SPE ν : ℝ) * (L1 : ℝ)) ≤
        (closeV3RhoE δ0 d η ν * closeRhoCA d (closeV3EtaChord d η ν) * d ^ 30 * ν ^ 2 /
          ((10 : ℝ) ^ 50 * (L1 : ℝ) ^ 3)) * ν / (10000 * (1 : ℝ) * (L1 : ℝ)) := by
      gcongr
    have h4 : (closeV3RhoE δ0 d η ν * closeRhoCA d (closeV3EtaChord d η ν) * d ^ 30 * ν ^ 2 /
          ((10 : ℝ) ^ 50 * (L1 : ℝ) ^ 3)) * ν / (10000 * (1 : ℝ) * (L1 : ℝ)) =
        closeV3RhoE δ0 d η ν * closeRhoCA d (closeV3EtaChord d η ν) * (d ^ 30 * ν ^ 3) /
          ((10 : ℝ) ^ 54 * (L1 : ℝ) ^ 4) := by
      field_simp [ne_of_gt hL1r]; ring
    have hd30 : d ^ 30 * ν ^ 3 ≤ d ^ 4 * ν := by
      have hda : d ^ 26 ≤ 1 := pow_le_one₀ hd0.le hd1.le
      have hnb : ν ^ 2 ≤ 1 := pow_le_one₀ hν0.le hν1.le
      have hmul : d ^ 26 * ν ^ 2 ≤ 1 := by nlinarith only [hda, hnb, pow_pos hν0 2]
      have heq : d ^ 30 * ν ^ 3 = (d ^ 4 * ν) * (d ^ 26 * ν ^ 2) := by ring
      nlinarith only [heq, hmul, mul_pos (pow_pos hd0 4) hν0]
    have h5 : closeV3RhoE δ0 d η ν * closeRhoCA d (closeV3EtaChord d η ν) * (d ^ 30 * ν ^ 3) /
          ((10 : ℝ) ^ 54 * (L1 : ℝ) ^ 4) ≤
        closeV3RhoE δ0 d η ν * closeRhoCA d (closeV3EtaChord d η ν) * (d ^ 4 * ν) /
          ((10 : ℝ) ^ 54 * (L1 : ℝ) ^ 4) := by
      gcongr
    calc closeV3GammaMax δ0 d η ν L1 ≤ _ := h1
      _ ≤ _ := h3
      _ = _ := h4
      _ ≤ _ := h5
      _ = _ := by ring
  exact ⟨hηc_pos, hηc_d2, hρCA_pos, hρCA_d8, hρCA_d2, hρE_pos, hρE_le, hγ_le⟩

private lemma card_stepIdx_pos_and_le {L ℓ0 : ℕ} {ν : ℝ} {R : Finset (Fin L × Fin L)}
    (hL : 2 ≤ L) (hν0 : 0 < ν) (U : IsUniversalWalk (by omega : 0 < L) R (ν / 2) ℓ0) :
    0 < Fintype.card (StepIdx U.len) ∧
    (Fintype.card (StepIdx U.len) : ℝ) ≤ (L : ℝ) * (6 / ν) := by
  have hL_pos : 0 < L := by omega
  have hpos : 0 < Fintype.card (StepIdx U.len) := by
    have hlen0 : 0 < U.len ⟨0, hL_pos⟩ := by
      by_contra h0
      have hz : U.len ⟨0, hL_pos⟩ = 0 := by omega
      have hst := (U.chord ⟨0, hL_pos⟩).start
      have hfn := (U.chord ⟨0, hL_pos⟩).finish
      have heq_idx : (⟨0, Nat.succ_pos (U.len ⟨0, hL_pos⟩)⟩ : Fin (U.len ⟨0, hL_pos⟩ + 1)) =
          ⟨U.len ⟨0, hL_pos⟩, Nat.lt_succ_self _⟩ := Fin.ext hz.symm
      rw [heq_idx, hfn] at hst
      have hv : (cycSucc hL_pos ⟨0, hL_pos⟩).1 = 0 := congrArg Fin.val hst
      simp only [cycSucc, Nat.zero_add, Nat.mod_eq_of_lt (show 1 < L by omega)] at hv
      omega
    exact Fintype.card_pos_iff.2 ⟨⟨⟨0, hL_pos⟩, ⟨0, hlen0⟩⟩⟩
  have hle : (Fintype.card (StepIdx U.len) : ℝ) ≤ (L : ℝ) * (6 / ν) := by
    have hcard : Fintype.card (StepIdx U.len) = ∑ i : Fin L, U.len i := by
      simp [StepIdx, Fintype.card_sigma, Fintype.card_fin]
    rw [hcard, Nat.cast_sum]
    calc ∑ i : Fin L, (U.len i : ℝ)
        ≤ ∑ _i : Fin L, (6 / ν) := Finset.sum_le_sum fun i _ => by
          have h := U.len_bound i
          have : (3 : ℝ) / (ν / 2) = 6 / ν := by ring
          linarith
      _ = (L : ℝ) * (6 / ν) := by simp
  exact ⟨hpos, hle⟩

private lemma badPrefixCount_univ_le {V : Type} [DecidableEq V] {rE : ℕ}
    (E Q : Fin rE → Finset (V × V)) (v : V)
    (hE_disj : ∀ i j : Fin rE, i ≠ j → Disjoint (E i) (E j))
    (hQ_disj : ∀ i j : Fin rE, i ≠ j → Disjoint (Q i) (Q j)) :
    badPrefixCount E Q Finset.univ v ≤
      (dOut ((Finset.univ.filter (fun j : Fin rE => j.1 < rE / 2)).biUnion E) v +
       dIn ((Finset.univ.filter (fun j : Fin rE => j.1 < rE / 2)).biUnion E) v) +
      (dOut ((Finset.univ.filter (fun j : Fin rE => j.1 < rE / 2)).biUnion Q) v +
       dIn ((Finset.univ.filter (fun j : Fin rE => j.1 < rE / 2)).biUnion Q) v) := by
  classical
  let K := rE / 2
  let P_E := (Finset.univ.filter (fun j : Fin rE => j.1 < K)).biUnion E
  let P_Q := (Finset.univ.filter (fun j : Fin rE => j.1 < K)).biUnion Q
  have hdOut_bi : ∀ (F : Fin rE → Finset (V × V)),
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) →
      dOut ((Finset.univ.filter (fun j : Fin rE => j.1 < K)).biUnion F) v =
        ∑ j : Fin K, dOut (F (toFull j)) v := by
    intro F hF
    unfold dOut
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    · symm
      refine Finset.sum_nbij (fun j : Fin K => toFull j) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩
      · intro j1 _ j2 _ h
        have hval : (toFull j1).1 = (toFull j2).1 := congrArg Fin.val h
        exact Fin.ext hval
      · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; rfl
    · intro i _ j _ hij; exact Finset.disjoint_filter_filter (hF i j hij)
  have hdIn_bi : ∀ (F : Fin rE → Finset (V × V)),
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) →
      dIn ((Finset.univ.filter (fun j : Fin rE => j.1 < K)).biUnion F) v =
        ∑ j : Fin K, dIn (F (toFull j)) v := by
    intro F hF
    unfold dIn
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    · symm
      refine Finset.sum_nbij (fun j : Fin K => toFull j) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩
      · intro j1 _ j2 _ h
        have hval : (toFull j1).1 = (toFull j2).1 := congrArg Fin.val h
        exact Fin.ext hval
      · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; rfl
    · intro i _ j _ hij; exact Finset.disjoint_filter_filter (hF i j hij)
  rw [hdOut_bi E hE_disj, hdIn_bi E hE_disj, hdOut_bi Q hQ_disj, hdIn_bi Q hQ_disj]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  unfold badPrefixCount
  calc ((Finset.univ : Finset (Fin K)).filter (fun j =>
          0 < dOut (E (toFull j) ∪ Q (toFull j)) v ∨ 0 < dIn (E (toFull j) ∪ Q (toFull j)) v)).card
      = ∑ _j ∈ (Finset.univ : Finset (Fin K)).filter (fun j =>
          0 < dOut (E (toFull j) ∪ Q (toFull j)) v ∨ 0 < dIn (E (toFull j) ∪ Q (toFull j)) v), 1 := by simp
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin K)).filter (fun j =>
          0 < dOut (E (toFull j) ∪ Q (toFull j)) v ∨ 0 < dIn (E (toFull j) ∪ Q (toFull j)) v),
          (dOut (E (toFull j)) v + dIn (E (toFull j)) v + (dOut (Q (toFull j)) v + dIn (Q (toFull j)) v)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h := (Finset.mem_filter.1 hj).2
        have ho : dOut (E (toFull j) ∪ Q (toFull j)) v ≤ dOut (E (toFull j)) v + dOut (Q (toFull j)) v := by
          unfold dOut; rw [Finset.filter_union]; exact Finset.card_union_le _ _
        have hi : dIn (E (toFull j) ∪ Q (toFull j)) v ≤ dIn (E (toFull j)) v + dIn (Q (toFull j)) v := by
          unfold dIn; rw [Finset.filter_union]; exact Finset.card_union_le _ _
        omega
    _ ≤ ∑ j : Fin K, (dOut (E (toFull j)) v + dIn (E (toFull j)) v + (dOut (Q (toFull j)) v + dIn (Q (toFull j)) v)) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

set_option maxHeartbeats 1200000 in
theorem prefix_bu_build : PrefixCleanBuBuildStatement := by
  intro α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  have hν1 : ν < 1 := by linarith
  let L0 : ℕ := 7
  have hL0_7 : 7 ≤ L0 := le_rfl
  let ε0 : ℝ := min (δ0 / 4) (min (d ^ 2 / 1000000) (1 / 2))
  have hε0_pos : 0 < ε0 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε0_δ : ε0 ≤ δ0 / 4 := min_le_left _ _
  have hε0_lt1 : ε0 < 1 :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
  refine ⟨L0, hL0_7, ε0, hε0_pos, hε0_lt1, hε0_δ, ?_⟩
  intro L1 hL0L1 η hη0 hηδ
  have hL1_pos_nat : 0 < L1 := by omega
  have hL1_pos : (0 : ℝ) < (L1 : ℝ) := Nat.cast_pos.2 hL1_pos_nat
  obtain ⟨hηc_pos, hηc_d2, hρCA_pos, hρCA_d8, hρCA_d2, hρE_pos, hρE_le, hγ_max_le⟩ :=
    closeV3_param_bounds hδ00 hd0 hd1 hη0 hν0 hν1 hL1_pos_nat
  let ηc := closeV3EtaChord d η ν
  let ρCA := closeRhoCA d ηc
  let ρE := closeV3RhoE δ0 d η ν
  let c_b0 : ℝ := ρCA * d ^ 4 * ν / (200000 * (L1 : ℝ))
  have hc_b0_pos : 0 < c_b0 := by positivity
  let c_pair : ℝ := (2 / (10 : ℝ) ^ 9) * d ^ 5 * c_b0
  have hc_pair_pos : 0 < c_pair := by positivity
  let c_T : ℝ := (1 / (2 * (10 : ℝ) ^ 10)) * d ^ 3 * c_b0
  have hc_T_pos : 0 < c_T := by positivity
  let M_req : ℕ :=
    1 +
    Nat.ceil (1 / c_b0) +
    Nat.ceil ((10 : ℝ) ^ 8 / (d ^ 5 * c_b0)) +
    Nat.ceil (8000 / ρE) +
    Nat.ceil (40000000 / d ^ 3) +
    Nat.ceil ((10 : ℝ) ^ 10 * (L1 : ℝ) ^ 2 / (ρE * ρCA * d ^ 4 * ν)) +
    Nat.ceil (1000 * (L1 : ℝ) / (ν * c_pair ^ 4)) +
    Nat.ceil (2 * (10 : ℝ) ^ 10 / (d ^ 3 * c_b0)) +
    Nat.ceil (100 * (L1 : ℝ) / (ν * c_T ^ 2))
  let n0 : ℕ := max 3 (2 * L1 * M_req)
  refine ⟨n0, le_max_left _ _, ?_⟩
  intro n hn0 V _ _ hVcard D hD_loop _ r _ _ ε hε0 hεle V0 L m Vc R hL0L hLL1 hsetup _ _ γ hγ0 hγle rE ℓ0 U hrE_ge hrE_le C
  rcases hsetup with
    ⟨hm_pos_nat, hVc_card, hVc_disj, hV0_disj, hV0_card, hV_cover,
     _, _, _, hR_reg, _, _, _⟩
  have hL_pos : 0 < L := by omega
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hL_le_r : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hε_d2 : ε ≤ d ^ 2 / 1000000 := le_trans hεle (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_half : ε ≤ 1 / 2 := le_trans hεle (le_trans (min_le_right _ _) (min_le_right _ _))
  have hcard_eq : n = V0.card + L * m := by
    rw [← hVcard]; exact card_V_eq_V0_add_L_mul_m hVc_card hVc_disj hV0_disj hV_cover
  have hV0_n : (V0.card : ℝ) ≤ ε * (n : ℝ) := by simpa [hVcard] using hV0_card
  have hn_le_2Lm : (n : ℝ) ≤ 2 * (L : ℝ) * (m : ℝ) := by
    have hsum : (n : ℝ) = (V0.card : ℝ) + (L : ℝ) * (m : ℝ) := by exact_mod_cast hcard_eq
    have hεn : ε * (n : ℝ) ≤ (1 / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hε_half (by positivity)
    linarith
  have hn_le_2L1m : (n : ℝ) ≤ 2 * (L1 : ℝ) * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_right hL_le_r hm_pos_r.le; linarith
  have hMreq_le_m : (M_req : ℝ) ≤ (m : ℝ) := by
    have hn_ge : 2 * L1 * M_req ≤ n := le_trans (le_max_right _ _) hn0
    have h1 : (2 * (L1 : ℝ)) * (M_req : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have h2 : (2 * (L1 : ℝ)) * (M_req : ℝ) ≤ (2 * (L1 : ℝ)) * (m : ℝ) := le_trans h1 (by linarith)
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hm_ge_1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : (1 : ℝ) ≤ (M_req : ℝ) := by exact_mod_cast (show 1 ≤ M_req by dsimp only [M_req]; omega)
    linarith
  -- Per-layer bundle count `b0`
  let b0 : ℕ := Nat.floor ((ρCA * d ^ 4 * ν / (100000 * (L : ℝ))) * (m : ℝ))
  have hb0_le : (b0 : ℝ) ≤ (ρCA * d ^ 4 * ν / (100000 * (L : ℝ))) * (m : ℝ) := Nat.floor_le (by positivity)
  have hm_b0 : 1 / c_b0 ≤ (m : ℝ) := by
    have h1 := Nat.le_ceil (1 / c_b0)
    have h2 : (Nat.ceil (1 / c_b0) : ℝ) ≤ (M_req : ℝ) := by
      exact_mod_cast (show Nat.ceil (1 / c_b0) ≤ M_req by dsimp only [M_req]; omega)
    linarith
  have hb0_ge_L1 : c_b0 * (m : ℝ) ≤ (ρCA * d ^ 4 * ν / (200000 * (L : ℝ))) * (m : ℝ) := by
    have : ρCA * d ^ 4 * ν / (200000 * (L1 : ℝ)) ≤ ρCA * d ^ 4 * ν / (200000 * (L : ℝ)) := by gcongr
    exact mul_le_mul_of_nonneg_right this hm_pos_r.le
  have hb0_ge_one : (1 : ℝ) ≤ c_b0 * (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hm_b0 hc_b0_pos.le
    have hc : c_b0 * (1 / c_b0) = 1 := by field_simp [ne_of_gt hc_b0_pos]
    linarith
  have hb0_ge : (ρCA * d ^ 4 * ν / (200000 * (L : ℝ))) * (m : ℝ) ≤ (b0 : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((ρCA * d ^ 4 * ν / (100000 * (L : ℝ))) * (m : ℝ))
    have hhalf : (ρCA * d ^ 4 * ν / (100000 * (L : ℝ))) * (m : ℝ) =
        2 * ((ρCA * d ^ 4 * ν / (200000 * (L : ℝ))) * (m : ℝ)) := by ring
    linarith
  have hb0_ge_c : c_b0 * (m : ℝ) ≤ (b0 : ℝ) := le_trans hb0_ge_L1 hb0_ge
  have hb0_pos : 0 < b0 := by
    have : (1 : ℝ) ≤ (b0 : ℝ) := le_trans hb0_ge_one hb0_ge_c
    exact_mod_cast (show (0 : ℝ) < (b0 : ℝ) by linarith)
  -- `rE ≥ 2000` and `K = rE / 2 ≥ 1000`
  have hrE_ge_2000 : 2000 ≤ rE := by
    have hm_rE : 8000 / ρE ≤ (m : ℝ) := by
      have h1 := Nat.le_ceil (8000 / ρE)
      have h2 : (Nat.ceil (8000 / ρE) : ℝ) ≤ (M_req : ℝ) := by
        exact_mod_cast (show Nat.ceil (8000 / ρE) ≤ M_req by dsimp only [M_req]; omega)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hm_rE (show (0 : ℝ) ≤ ρE / 4 by positivity)
    have hc : (ρE / 4) * (8000 / ρE) = 2000 := by field_simp [ne_of_gt hρE_pos]; ring
    have hr : (2000 : ℝ) ≤ (rE : ℝ) := by linarith
    exact_mod_cast hr
  -- Step count `N_st`
  obtain ⟨hN_st_pos, hN_st_le⟩ := card_stepIdx_pos_and_le (by omega : 2 ≤ L) hν0 U
  have hNst_b0_le : ((Fintype.card (StepIdx U.len) * b0 : ℕ) : ℝ) ≤
      (6 / 100000 : ℝ) * ρCA * d ^ 4 * (m : ℝ) := by
    push_cast
    have h1 := mul_le_mul hN_st_le hb0_le (by positivity) (by positivity)
    have h2 : (L : ℝ) * (6 / ν) * ((ρCA * d ^ 4 * ν / (100000 * (L : ℝ))) * (m : ℝ)) =
        (6 / 100000 : ℝ) * ρCA * d ^ 4 * (m : ℝ) := by
      field_simp [ne_of_gt hL_pos_r, ne_of_gt hν0]; ring
    linarith
  -- Verify all hypotheses of `build_prefix_bu_pool`
  have hBe_V0 : ∀ a ∈ C.Be, a.1 ∈ V0 ∨ a.2 ∈ V0 := by
    intro a ha; rw [C.hBe_eq, Finset.mem_biUnion] at ha
    obtain ⟨j, _, haj⟩ := ha; exact (C.hE_full j).incident a haj
  have hEQ_iso : ∀ (j : Fin rE) (c : Fin L), (d / 2) * (m : ℝ) ≤ ((eqIsoSet Vc C.E C.Q j c).card : ℝ) := by
    intro j c
    have hne : (Vc (cycPred hL_pos c)).Nonempty := Finset.card_pos.1 (by rw [hVc_card]; exact hm_pos_nat)
    obtain ⟨u, hu⟩ := hne
    have havoid := C.hEQ_avoid_D_out j (cycPred hL_pos c) u hu
    rw [cycSucc_cycPred hL_pos c] at havoid
    have hsub : (Vc c).filter (fun w => (u, w) ∈ D ∧ dOut (C.E j ∪ C.Q j) w = 0 ∧ dIn (C.E j ∪ C.Q j) w = 0) ⊆
        eqIsoSet Vc C.E C.Q j c := by
      intro w hw; simp only [eqIsoSet, Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.2⟩
    exact le_trans havoid (by exact_mod_cast Finset.card_le_card hsub)
  have hbad_all : ∀ v : V, v ∉ V0 →
      (badPrefixCount C.E C.Q Finset.univ v : ℝ) ≤ (325 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ) + 4 := by
    intro v hv
    have h1 := badPrefixCount_univ_le C.E C.Q v C.hE_disj C.hQ_disj
    have ht_pos : 1 ≤ C.t := by
      by_contra h0
      have ht0 : C.t = 0 := by omega
      have := C.hrE_pow; rw [ht0] at this; omega
    have hK_pow : 2 ^ (C.t - 1) = rE / 2 := by
      have h2 : 2 ^ C.t = 2 * 2 ^ (C.t - 1) := by
        conv_lhs => rw [show C.t = (C.t - 1) + 1 by omega, pow_succ']
      have := C.hrE_pow; omega
    have hE_dy := C.hE_dyadic (C.t - 1) 0 (by rw [hK_pow, zero_add, one_mul]; exact Nat.div_le_self rE 2) v hv
    have hE_eq : (Finset.univ.filter (fun j : Fin rE => 0 * 2 ^ (C.t - 1) ≤ j.1 ∧ j.1 < (0 + 1) * 2 ^ (C.t - 1))).biUnion C.E =
        (Finset.univ.filter (fun j : Fin rE => j.1 < rE / 2)).biUnion C.E := by
      congr 1; ext j; simp [hK_pow]
    rw [hE_eq, hK_pow] at hE_dy
    have hQ_pr := C.hQ_prefix (rE / 2) (Nat.div_le_self rE 2) v hv
    have hnat : badPrefixCount C.E C.Q Finset.univ v ≤ (rE / 2) / 8 + 2 + ((rE / 2) / 5 + 2) := by omega
    have hcast : (badPrefixCount C.E C.Q Finset.univ v : ℝ) ≤
        (((rE / 2) / 8 : ℕ) : ℝ) + (((rE / 2) / 5 : ℕ) : ℝ) + 4 := by
      have : (badPrefixCount C.E C.Q Finset.univ v : ℝ) ≤ (((rE / 2) / 8 + 2 + ((rE / 2) / 5 + 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at this; linarith
    have h8 : (((rE / 2) / 8 : ℕ) : ℝ) ≤ ((rE / 2 : ℕ) : ℝ) / 8 := by
      have : 8 * ((rE / 2) / 8) ≤ rE / 2 := Nat.mul_div_le _ 8
      have : (8 : ℝ) * (((rE / 2) / 8 : ℕ) : ℝ) ≤ ((rE / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h5 : (((rE / 2) / 5 : ℕ) : ℝ) ≤ ((rE / 2 : ℕ) : ℝ) / 5 := by
      have : 5 * ((rE / 2) / 5) ≤ rE / 2 := Nat.mul_div_le _ 5
      have : (5 : ℝ) * (((rE / 2) / 5 : ℕ) : ℝ) ≤ ((rE / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hBq_deg : ∀ v : V, v ∉ V0 →
      (dOut C.Bq v : ℝ) + ((rE / 1000 : ℕ) : ℝ) ≤ (d ^ 3 / 10000000 : ℝ) * (m : ℝ) := by
    intro v hv
    have hq := C.hQ_prefix rE le_rfl v hv
    have hfilt : (Finset.univ.filter (fun j : Fin rE => j.1 < rE)).biUnion C.Q = C.Bq := by
      rw [C.hBq_eq]; congr 1; ext j; simp [Fin.is_lt]
    rw [hfilt] at hq
    have hsum : dOut C.Bq v + rE / 1000 ≤ rE / 5 + 2 + rE / 1000 := by omega
    have hsum_r : (dOut C.Bq v : ℝ) + ((rE / 1000 : ℕ) : ℝ) ≤
        ((rE / 5 : ℕ) : ℝ) + ((rE / 1000 : ℕ) : ℝ) + 2 := by
      have : ((dOut C.Bq v + rE / 1000 : ℕ) : ℝ) ≤ ((rE / 5 + 2 + rE / 1000 : ℕ) : ℝ) := by exact_mod_cast hsum
      push_cast at this; linarith
    have hr5 : ((rE / 5 : ℕ) : ℝ) ≤ (rE : ℝ) / 5 := by
      have : (5 : ℝ) * ((rE / 5 : ℕ) : ℝ) ≤ (rE : ℝ) := by exact_mod_cast Nat.mul_div_le rE 5
      linarith
    have hr1000 : ((rE / 1000 : ℕ) : ℝ) ≤ (rE : ℝ) / 1000 := by
      have : (1000 : ℝ) * ((rE / 1000 : ℕ) : ℝ) ≤ (rE : ℝ) := by exact_mod_cast Nat.mul_div_le rE 1000
      linarith
    have hrE_d3 : (rE : ℝ) ≤ (d ^ 3 / 100000000 : ℝ) * (m : ℝ) :=
      le_trans hrE_le (mul_le_mul_of_nonneg_right hρE_le hm_pos_r.le)
    have hm_d3 : 40000000 / d ^ 3 ≤ (m : ℝ) := by
      have h1 := Nat.le_ceil (40000000 / d ^ 3)
      have h2 : (Nat.ceil (40000000 / d ^ 3) : ℝ) ≤ (M_req : ℝ) := by
        exact_mod_cast (show Nat.ceil (40000000 / d ^ 3) ≤ M_req by dsimp only [M_req]; omega)
      linarith
    have h2m : (2 : ℝ) ≤ (d ^ 3 / 20000000 : ℝ) * (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hm_d3 (show (0 : ℝ) ≤ d ^ 3 / 20000000 by positivity)
      have hc : (d ^ 3 / 20000000 : ℝ) * (40000000 / d ^ 3) = 2 := by
        field_simp [ne_of_gt (pow_pos hd0 3)]; ring
      linarith
    linarith
  have hForb_small : (1502 : ℝ) * ((Fintype.card (StepIdx U.len) * b0 : ℕ) : ℝ) ≤
      (5 / 10000000 : ℝ) * d ^ 2 * (m : ℝ) := by
    have hd4 : d ^ 4 ≤ 1 := pow_le_one₀ hd0.le hd1.le
    have h1 : (6 / 100000 : ℝ) * ρCA * d ^ 4 * (m : ℝ) ≤ (6 / 100000 : ℝ) * (d ^ 2 / 200000) * (m : ℝ) := by
      have ha : ρCA * d ^ 4 ≤ d ^ 2 / 200000 := by nlinarith only [hρCA_d2, hd4, hρCA_pos]
      nlinarith only [ha, hm_pos_r]
    nlinarith only [hNst_b0_le, h1]
  have hMpair_bound : (1 : ℝ) ≤ (1 / (10 : ℝ) ^ 8) * d ^ 5 * (b0 : ℝ) := by
    have hm_mp : (10 : ℝ) ^ 8 / (d ^ 5 * c_b0) ≤ (m : ℝ) := by
      have h1 := Nat.le_ceil ((10 : ℝ) ^ 8 / (d ^ 5 * c_b0))
      have h2 : (Nat.ceil ((10 : ℝ) ^ 8 / (d ^ 5 * c_b0)) : ℝ) ≤ (M_req : ℝ) := by
        exact_mod_cast (show Nat.ceil ((10 : ℝ) ^ 8 / (d ^ 5 * c_b0)) ≤ M_req by dsimp only [M_req]; omega)
      linarith
    have h1 : (1 : ℝ) ≤ (1 / (10 : ℝ) ^ 8) * d ^ 5 * (c_b0 * (m : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hm_mp (show (0 : ℝ) ≤ (1 / (10 : ℝ) ^ 8) * d ^ 5 * c_b0 by positivity)
      have hc : (1 / (10 : ℝ) ^ 8) * d ^ 5 * c_b0 * ((10 : ℝ) ^ 8 / (d ^ 5 * c_b0)) = 1 := by
        field_simp [ne_of_gt (pow_pos hd0 5), ne_of_gt hc_b0_pos]
      linarith
    have h2 : (1 / (10 : ℝ) ^ 8) * d ^ 5 * (c_b0 * (m : ℝ)) ≤ (1 / (10 : ℝ) ^ 8) * d ^ 5 * (b0 : ℝ) :=
      mul_le_mul_of_nonneg_left hb0_ge_c (by positivity)
    linarith
  have hUp_rate : ((Fintype.card (StepIdx U.len) * b0 : ℕ) : ℝ) * (128 : ℝ) / (d ^ 3 * (m : ℝ)) ≤
      1 / 1000 := by
    rw [div_le_iff₀ (mul_pos (pow_pos hd0 3) hm_pos_r)]
    have h1 : ρCA * d ≤ 1 / 8 := by nlinarith only [hρCA_d8, hd0, hd1]
    have h2 : (6 / 100000 : ℝ) * ρCA * d ^ 4 * (m : ℝ) * 128 =
        (768 / 100000 : ℝ) * (ρCA * d) * (d ^ 3 * (m : ℝ)) := by ring
    nlinarith only [hNst_b0_le, h1, h2, mul_pos (pow_pos hd0 3) hm_pos_r]
  -- Potential sum bounds `hpot_pair_up`, `hpot_pair_lo`, `hpot_T`
  have hpot_pair_up : ((Fintype.card (StepIdx U.len) * (rE / 2) * (rE / 2) : ℕ) : ℝ) *
      Real.exp (-(2 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ)) < 1 / 4 := by
    let x := (2 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ)
    have hx_ge : c_pair * (m : ℝ) ≤ x := by
      have : (2 / (10 : ℝ) ^ 9) * d ^ 5 * (c_b0 * (m : ℝ)) ≤ (2 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ) :=
        mul_le_mul_of_nonneg_left hb0_ge_c (by positivity)
      dsimp only [x, c_pair]; linarith
    have hx_pos : 0 < x := lt_of_lt_of_le (mul_pos hc_pair_pos hm_pos_r) hx_ge
    have hexp : Real.exp (-x) ≤ 24 / (c_pair ^ 4 * (m : ℝ) ^ 4) := by
      have h1 := exp_neg_le_div_pow4 hx_pos
      have h2 : c_pair ^ 4 * (m : ℝ) ^ 4 ≤ x ^ 4 := by
        have := pow_le_pow_left₀ (mul_pos hc_pair_pos hm_pos_r).le hx_ge 4
        rwa [mul_pow] at this
      exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) (by positivity) h2)
    have hK_le_m : ((rE / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
      have h1 : ((rE / 2 : ℕ) : ℝ) ≤ (rE : ℝ) := by exact_mod_cast Nat.div_le_self rE 2
      have h2 : (rE : ℝ) ≤ (d ^ 3 / 100000000) * (m : ℝ) :=
        le_trans hrE_le (mul_le_mul_of_nonneg_right hρE_le hm_pos_r.le)
      have hd3 : d ^ 3 ≤ 1 := pow_le_one₀ hd0.le hd1.le
      nlinarith only [h1, h2, hd3, hm_pos_r]
    have hN_le : ((Fintype.card (StepIdx U.len) * (rE / 2) * (rE / 2) : ℕ) : ℝ) ≤
        (6 * (L1 : ℝ) / ν) * (m : ℝ) ^ 2 := by
      push_cast
      have hN1 : (Fintype.card (StepIdx U.len) : ℝ) ≤ 6 * (L1 : ℝ) / ν := by
        have h1 : (L : ℝ) * (6 / ν) ≤ (L1 : ℝ) * (6 / ν) := by gcongr
        have h2 : (L1 : ℝ) * (6 / ν) = 6 * (L1 : ℝ) / ν := by ring
        linarith only [hN_st_le, h1, h2]
      have hK2 : ((rE / 2 : ℕ) : ℝ) * ((rE / 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
        have := mul_le_mul hK_le_m hK_le_m (by positivity) (by positivity); linarith
      have := mul_le_mul hN1 hK2 (by positivity) (by positivity)
      linarith
    have hm_p : 1000 * (L1 : ℝ) / (ν * c_pair ^ 4) ≤ (m : ℝ) := by
      have h1 := Nat.le_ceil (1000 * (L1 : ℝ) / (ν * c_pair ^ 4))
      have h2 : (Nat.ceil (1000 * (L1 : ℝ) / (ν * c_pair ^ 4)) : ℝ) ≤ (M_req : ℝ) := by
        exact_mod_cast (show Nat.ceil (1000 * (L1 : ℝ) / (ν * c_pair ^ 4)) ≤ M_req by dsimp only [M_req]; omega)
      linarith
    have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_ge_1]
    have hprod : ((Fintype.card (StepIdx U.len) * (rE / 2) * (rE / 2) : ℕ) : ℝ) * Real.exp (-x) ≤
        144 / 1000 := by
      have h1 : ((Fintype.card (StepIdx U.len) * (rE / 2) * (rE / 2) : ℕ) : ℝ) * Real.exp (-x) ≤
          ((6 * (L1 : ℝ) / ν) * (m : ℝ) ^ 2) * (24 / (c_pair ^ 4 * (m : ℝ) ^ 4)) :=
        mul_le_mul hN_le hexp (Real.exp_pos _).le (by positivity)
      have h2 : ((6 * (L1 : ℝ) / ν) * (m : ℝ) ^ 2) * (24 / (c_pair ^ 4 * (m : ℝ) ^ 4)) =
          (144 * (L1 : ℝ) / (ν * c_pair ^ 4)) / (m : ℝ) ^ 2 := by
        field_simp [ne_of_gt hν0, ne_of_gt hc_pair_pos, ne_of_gt hm_pos_r]; ring
      have h3 : (144 * (L1 : ℝ) / (ν * c_pair ^ 4)) / (m : ℝ) ^ 2 ≤ 144 / 1000 := by
        rw [div_le_iff₀ (pow_pos hm_pos_r 2)]
        have hmul := mul_le_mul_of_nonneg_left (le_trans hm_p hm_sq) (show (0 : ℝ) ≤ 144 / 1000 by positivity)
        have hc : (144 / 1000 : ℝ) * (1000 * (L1 : ℝ) / (ν * c_pair ^ 4)) =
            144 * (L1 : ℝ) / (ν * c_pair ^ 4) := by ring
        linarith
      linarith
    have heq_neg : -(2 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ) = -x := by dsimp only [x]; ring
    rw [heq_neg]; linarith
  have hpot_pair_lo : ((Fintype.card (StepIdx U.len) * (rE / 2) * (rE / 2) : ℕ) : ℝ) *
      Real.exp (-(5 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ)) < 1 / 4 := by
    have hexp : Real.exp (-(5 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ)) ≤
        Real.exp (-(2 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ)) :=
      Real.exp_le_exp.2 (by nlinarith only [pow_pos hd0 5, Nat.cast_nonneg (α := ℝ) b0])
    have hmul := mul_le_mul_of_nonneg_left hexp
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (StepIdx U.len) * (rE / 2) * (rE / 2)))
    linarith
  have hpot_T : ((Fintype.card (StepIdx U.len) * 2 ^ (rE / 2) * (rE / 2) : ℕ) : ℝ) *
      Real.exp (-(1 / (10 : ℝ) ^ 10) * d ^ 3 * ((rE / 2 : ℕ) : ℝ) * (b0 : ℝ)) < 1 / 4 := by
    let K := rE / 2
    have hK_ge : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by dsimp only [K]; omega)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
    have hm_t1 : 2 * (10 : ℝ) ^ 10 / (d ^ 3 * c_b0) ≤ (m : ℝ) := by
      have h1 := Nat.le_ceil (2 * (10 : ℝ) ^ 10 / (d ^ 3 * c_b0))
      have h2 : (Nat.ceil (2 * (10 : ℝ) ^ 10 / (d ^ 3 * c_b0)) : ℝ) ≤ (M_req : ℝ) := by
        exact_mod_cast (show Nat.ceil (2 * (10 : ℝ) ^ 10 / (d ^ 3 * c_b0)) ≤ M_req by dsimp only [M_req]; omega)
      linarith
    have hdb0_ge2 : (2 : ℝ) ≤ (1 / (10 : ℝ) ^ 10) * d ^ 3 * (b0 : ℝ) := by
      have h1 : (2 : ℝ) ≤ (1 / (10 : ℝ) ^ 10) * d ^ 3 * (c_b0 * (m : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hm_t1 (show (0 : ℝ) ≤ (1 / (10 : ℝ) ^ 10) * d ^ 3 * c_b0 by positivity)
        have hc : (1 / (10 : ℝ) ^ 10) * d ^ 3 * c_b0 * (2 * (10 : ℝ) ^ 10 / (d ^ 3 * c_b0)) = 2 := by
          field_simp [ne_of_gt (pow_pos hd0 3), ne_of_gt hc_b0_pos]; ring
        linarith
      have h2 : (1 / (10 : ℝ) ^ 10) * d ^ 3 * (c_b0 * (m : ℝ)) ≤ (1 / (10 : ℝ) ^ 10) * d ^ 3 * (b0 : ℝ) :=
        mul_le_mul_of_nonneg_left hb0_ge_c (by positivity)
      linarith
    let y := (1 / (2 * (10 : ℝ) ^ 10)) * d ^ 3 * (K : ℝ) * (b0 : ℝ)
    have hy_ge : c_T * (K : ℝ) * (m : ℝ) ≤ y := by
      have h1 : (1 / (2 * (10 : ℝ) ^ 10)) * d ^ 3 * (K : ℝ) * (c_b0 * (m : ℝ)) ≤ y :=
        mul_le_mul_of_nonneg_left hb0_ge_c (by positivity)
      have h2 : c_T * (K : ℝ) * (m : ℝ) = (1 / (2 * (10 : ℝ) ^ 10)) * d ^ 3 * (K : ℝ) * (c_b0 * (m : ℝ)) := by
        dsimp only [c_T]; ring
      linarith
    have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_ge
    have h2K_le : ((2 ^ K : ℕ) : ℝ) ≤ Real.exp (K : ℝ) := by
      have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.2 hlog
      have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1 K
      rw [← Real.exp_nat_mul, mul_one] at h2
      exact_mod_cast h2
    have hexp_comb : ((2 ^ K : ℕ) : ℝ) *
        Real.exp (-(1 / (10 : ℝ) ^ 10) * d ^ 3 * (K : ℝ) * (b0 : ℝ)) ≤ Real.exp (-y) := by
      calc ((2 ^ K : ℕ) : ℝ) * Real.exp (-(1 / (10 : ℝ) ^ 10) * d ^ 3 * (K : ℝ) * (b0 : ℝ))
          ≤ Real.exp (K : ℝ) * Real.exp (-(1 / (10 : ℝ) ^ 10) * d ^ 3 * (K : ℝ) * (b0 : ℝ)) :=
            mul_le_mul_of_nonneg_right h2K_le (Real.exp_pos _).le
        _ = Real.exp ((K : ℝ) - (1 / (10 : ℝ) ^ 10) * d ^ 3 * (K : ℝ) * (b0 : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-y) := Real.exp_le_exp.2 (by dsimp only [y]; nlinarith only [hdb0_ge2, hK_pos])
    have hexp_y : Real.exp (-y) ≤ 2 / (c_T ^ 2 * (K : ℝ) ^ 2 * (m : ℝ) ^ 2) := by
      have h1 := exp_neg_le_div_pow2 hy_pos
      have h2 : c_T ^ 2 * (K : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ y ^ 2 := by
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ c_T * (K : ℝ) * (m : ℝ)) hy_ge 2
        have heq : (c_T * (K : ℝ) * (m : ℝ)) ^ 2 = c_T ^ 2 * (K : ℝ) ^ 2 * (m : ℝ) ^ 2 := by ring
        linarith
      exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) (by positivity) h2)
    have hN1 : (Fintype.card (StepIdx U.len) : ℝ) ≤ 6 * (L1 : ℝ) / ν := by
      have h1 : (L : ℝ) * (6 / ν) ≤ (L1 : ℝ) * (6 / ν) := by gcongr
      have h2 : (L1 : ℝ) * (6 / ν) = 6 * (L1 : ℝ) / ν := by ring
      linarith only [hN_st_le, h1, h2]
    have hm_t2 : 100 * (L1 : ℝ) / (ν * c_T ^ 2) ≤ (m : ℝ) := by
      have h1 := Nat.le_ceil (100 * (L1 : ℝ) / (ν * c_T ^ 2))
      have h2 : (Nat.ceil (100 * (L1 : ℝ) / (ν * c_T ^ 2)) : ℝ) ≤ (M_req : ℝ) := by
        exact_mod_cast (show Nat.ceil (100 * (L1 : ℝ) / (ν * c_T ^ 2)) ≤ M_req by dsimp only [M_req]; omega)
      linarith
    have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_ge_1]
    have hcast : ((Fintype.card (StepIdx U.len) * 2 ^ K * K : ℕ) : ℝ) *
        Real.exp (-(1 / (10 : ℝ) ^ 10) * d ^ 3 * (K : ℝ) * (b0 : ℝ)) =
        ((Fintype.card (StepIdx U.len) : ℝ) * (K : ℝ)) *
        (((2 ^ K : ℕ) : ℝ) * Real.exp (-(1 / (10 : ℝ) ^ 10) * d ^ 3 * (K : ℝ) * (b0 : ℝ))) := by
      push_cast; ring
    rw [hcast]
    have hstep1 : ((Fintype.card (StepIdx U.len) : ℝ) * (K : ℝ)) *
        (((2 ^ K : ℕ) : ℝ) * Real.exp (-(1 / (10 : ℝ) ^ 10) * d ^ 3 * (K : ℝ) * (b0 : ℝ))) ≤
        ((6 * (L1 : ℝ) / ν) * (K : ℝ)) * (2 / (c_T ^ 2 * (K : ℝ) ^ 2 * (m : ℝ) ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hN1 hK_pos.le) (le_trans hexp_comb hexp_y) (by positivity) (by positivity)
    have hstep2 : ((6 * (L1 : ℝ) / ν) * (K : ℝ)) * (2 / (c_T ^ 2 * (K : ℝ) ^ 2 * (m : ℝ) ^ 2)) ≤
        (12 * (L1 : ℝ) / (ν * c_T ^ 2)) / (m : ℝ) ^ 2 := by
      have heq : ((6 * (L1 : ℝ) / ν) * (K : ℝ)) * (2 / (c_T ^ 2 * (K : ℝ) ^ 2 * (m : ℝ) ^ 2)) =
          ((12 * (L1 : ℝ) / (ν * c_T ^ 2)) / (m : ℝ) ^ 2) / (K : ℝ) := by
        field_simp [ne_of_gt hν0, ne_of_gt hc_T_pos, ne_of_gt hK_pos, ne_of_gt hm_pos_r]; ring
      rw [heq]; exact div_le_self (by positivity) hK_ge
    have hstep3 : (12 * (L1 : ℝ) / (ν * c_T ^ 2)) / (m : ℝ) ^ 2 ≤ 12 / 100 := by
      rw [div_le_iff₀ (pow_pos hm_pos_r 2)]
      have hmul := mul_le_mul_of_nonneg_left (le_trans hm_t2 hm_sq) (show (0 : ℝ) ≤ 12 / 100 by positivity)
      have hc : (12 / 100 : ℝ) * (100 * (L1 : ℝ) / (ν * c_T ^ 2)) = 12 * (L1 : ℝ) / (ν * c_T ^ 2) := by ring
      linarith
    linarith
  -- Invoke `build_prefix_bu_pool`
  obtain ⟨Bu', P', stepArcs, hBu_sub, hdisj_e_u, hdisj_q_u, hBu_noV0, hP_disj, hBu_eq, hP_copy,
      hBu_deg_tight, hlay_deg, hlay_disj_EQ, hlay_card, hstep_card, hstep_clusters, hstep_disj,
      hstep_layer_eq, hstep_Bu_eq, hstep_pair, hstep_T_out, hstep_T_in⟩ :=
    build_prefix_bu_pool hL_pos hd0 hd1 hε_d2 hm_pos_nat D C.Be C.Bq hD_loop V0 Vc R U
      hVc_card hVc_disj hV0_disj hR_reg hBe_V0 hrE_ge_2000 hb0_pos hN_st_pos
      C.E C.Q hEQ_iso hbad_all hBq_deg hForb_small hMpair_bound hUp_rate
      hpot_pair_lo hpot_pair_up hpot_T
  -- Check `hNu_ge` for `BalancedNonCyclicCert`
  have hNu_ge : 4 * (100 * Nat.ceil (γ * (n : ℝ)) + 100) * n ≤ (rE / 2) * b0 := by
    have hrE_half : (ρE / 10) * (m : ℝ) ≤ ((rE / 2 : ℕ) : ℝ) := by
      have hnat : rE ≤ 2 * (rE / 2) + 1 := by omega
      have h1 : (rE : ℝ) ≤ 2 * ((rE / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      have h2 : (2000 : ℝ) ≤ (rE : ℝ) := by exact_mod_cast hrE_ge_2000
      linarith only [h1, h2, hrE_ge]
    have hprod_ge : (ρE * ρCA * d ^ 4 * ν / (2000000 * (L1 : ℝ))) * (m : ℝ) ^ 2 ≤
        (((rE / 2) * b0 : ℕ) : ℝ) := by
      have h1 := mul_le_mul hrE_half hb0_ge_c (by positivity) (by positivity)
      have h2 : (ρE / 10) * (m : ℝ) * (c_b0 * (m : ℝ)) =
          (ρE * ρCA * d ^ 4 * ν / (2000000 * (L1 : ℝ))) * (m : ℝ) ^ 2 := by
        dsimp only [c_b0]; ring
      push_cast; linarith only [h1, h2]
    have hγ_le : γ ≤ ρE * ρCA * d ^ 4 * ν / ((10 : ℝ) ^ 54 * (L1 : ℝ) ^ 4) :=
      le_trans hγle hγ_max_le
    have hterm1 : 400 * γ * (n : ℝ) ^ 2 ≤
        (ρE * ρCA * d ^ 4 * ν / (4000000 * (L1 : ℝ))) * (m : ℝ) ^ 2 := by
      have hnsq : (n : ℝ) ^ 2 ≤ 4 * (L1 : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
        have := mul_le_mul hn_le_2L1m hn_le_2L1m (by positivity) (by positivity); linarith
      have h1 : 400 * γ * (n : ℝ) ^ 2 ≤
          400 * (ρE * ρCA * d ^ 4 * ν / ((10 : ℝ) ^ 54 * (L1 : ℝ) ^ 4)) * (4 * (L1 : ℝ) ^ 2 * (m : ℝ) ^ 2) := by
        gcongr
      have hL1_ge1 : (1 : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast (show 1 ≤ L1 by omega)
      have hL1_pow : (1 : ℝ) ≤ (L1 : ℝ) := hL1_ge1
      have h2 : 400 * (ρE * ρCA * d ^ 4 * ν / ((10 : ℝ) ^ 54 * (L1 : ℝ) ^ 4)) * (4 * (L1 : ℝ) ^ 2 * (m : ℝ) ^ 2) =
          (1600 / (10 : ℝ) ^ 54) * (ρE * ρCA * d ^ 4 * ν / (L1 : ℝ) ^ 2) * (m : ℝ) ^ 2 := by
        field_simp [ne_of_gt hL1_pos]; ring
      have h3 : (ρE * ρCA * d ^ 4 * ν / (L1 : ℝ) ^ 2) ≤ (ρE * ρCA * d ^ 4 * ν / (L1 : ℝ)) := by
        rw [div_le_div_iff₀ (pow_pos hL1_pos 2) hL1_pos]
        have hL1_sq : (L1 : ℝ) ≤ (L1 : ℝ) ^ 2 := by nlinarith only [hL1_ge1]
        exact mul_le_mul_of_nonneg_left hL1_sq (by positivity)
      have h4 : (1600 / (10 : ℝ) ^ 54) * (ρE * ρCA * d ^ 4 * ν / (L1 : ℝ) ^ 2) * (m : ℝ) ^ 2 ≤
          (1600 / (10 : ℝ) ^ 54) * (ρE * ρCA * d ^ 4 * ν / (L1 : ℝ)) * (m : ℝ) ^ 2 := by
        gcongr
      have hpos : (0 : ℝ) ≤ (ρE * ρCA * d ^ 4 * ν / (L1 : ℝ)) * (m : ℝ) ^ 2 := by positivity
      have h5 : (ρE * ρCA * d ^ 4 * ν / (4000000 * (L1 : ℝ))) * (m : ℝ) ^ 2 =
          (1 / 4000000 : ℝ) * (ρE * ρCA * d ^ 4 * ν / (L1 : ℝ)) * (m : ℝ) ^ 2 := by ring
      linarith only [h1, h2, h4, h5, hpos]
    have hterm2 : 800 * (n : ℝ) ≤
        (ρE * ρCA * d ^ 4 * ν / (4000000 * (L1 : ℝ))) * (m : ℝ) ^ 2 := by
      have hm_nu : (10 : ℝ) ^ 10 * (L1 : ℝ) ^ 2 / (ρE * ρCA * d ^ 4 * ν) ≤ (m : ℝ) := by
        have h1 := Nat.le_ceil ((10 : ℝ) ^ 10 * (L1 : ℝ) ^ 2 / (ρE * ρCA * d ^ 4 * ν))
        have h2 : (Nat.ceil ((10 : ℝ) ^ 10 * (L1 : ℝ) ^ 2 / (ρE * ρCA * d ^ 4 * ν)) : ℝ) ≤ (M_req : ℝ) := by
          exact_mod_cast (show Nat.ceil ((10 : ℝ) ^ 10 * (L1 : ℝ) ^ 2 / (ρE * ρCA * d ^ 4 * ν)) ≤ M_req by dsimp only [M_req]; omega)
        linarith only [h1, h2, hMreq_le_m]
      have hmul := mul_le_mul_of_nonneg_left hm_nu
        (show (0 : ℝ) ≤ ρE * ρCA * d ^ 4 * ν / (4000000 * (L1 : ℝ)) * (m : ℝ) by positivity)
      have hc : (ρE * ρCA * d ^ 4 * ν / (4000000 * (L1 : ℝ)) * (m : ℝ)) *
          ((10 : ℝ) ^ 10 * (L1 : ℝ) ^ 2 / (ρE * ρCA * d ^ 4 * ν)) = 2500 * (L1 : ℝ) * (m : ℝ) := by
        field_simp [ne_of_gt hρE_pos, ne_of_gt hρCA_pos, ne_of_gt (pow_pos hd0 4), ne_of_gt hν0, ne_of_gt hL1_pos]; ring
      have hsq : (ρE * ρCA * d ^ 4 * ν / (4000000 * (L1 : ℝ)) * (m : ℝ)) * (m : ℝ) =
          (ρE * ρCA * d ^ 4 * ν / (4000000 * (L1 : ℝ))) * (m : ℝ) ^ 2 := by ring
      have hpos : (0 : ℝ) < (L1 : ℝ) * (m : ℝ) := mul_pos hL1_pos hm_pos_r
      linarith only [hmul, hc, hsq, hn_le_2L1m, hpos]
    have hceil_lt : (Nat.ceil (γ * (n : ℝ)) : ℝ) < γ * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hlhs : ((4 * (100 * Nat.ceil (γ * (n : ℝ)) + 100) * n : ℕ) : ℝ) ≤
        400 * γ * (n : ℝ) ^ 2 + 800 * (n : ℝ) := by
      push_cast
      have ha : 4 * (100 * (Nat.ceil (γ * (n : ℝ)) : ℝ) + 100) ≤ 400 * (γ * (n : ℝ)) + 800 := by
        linarith only [hceil_lt]
      have hb := mul_le_mul_of_nonneg_right ha (show (0 : ℝ) ≤ (n : ℝ) by positivity)
      have hc : (400 * (γ * (n : ℝ)) + 800) * (n : ℝ) = 400 * γ * (n : ℝ) ^ 2 + 800 * (n : ℝ) := by ring
      linarith only [hb, hc]
    have hr : ((4 * (100 * Nat.ceil (γ * (n : ℝ)) + 100) * n : ℕ) : ℝ) ≤ (((rE / 2) * b0 : ℕ) : ℝ) := by
      have hsum : (ρE * ρCA * d ^ 4 * ν / (4000000 * (L1 : ℝ))) * (m : ℝ) ^ 2 +
          (ρE * ρCA * d ^ 4 * ν / (4000000 * (L1 : ℝ))) * (m : ℝ) ^ 2 =
          (ρE * ρCA * d ^ 4 * ν / (2000000 * (L1 : ℝ))) * (m : ℝ) ^ 2 := by ring
      linarith only [hlhs, hterm1, hterm2, hprod_ge, hsum]
    exact_mod_cast hr
  have hBu_deg : ∀ v : V, v ∉ V0 → dOut Bu' v + dIn Bu' v ≤ rE / 16 := by
    intro v _; have := hBu_deg_tight v; omega
  have hnoncyc_deg : ∀ v : V, v ∉ V0 →
      dOut (C.Be ∪ C.Bq ∪ Bu') v ≤ rE / 2 ∧ dIn (C.Be ∪ C.Bq ∪ Bu') v ≤ rE / 2 := by
    intro v hv
    have hBe_deg : dOut C.Be v + dIn C.Be v ≤ rE / 8 + 2 := by
      have h := C.hE_dyadic C.t 0 (by rw [← C.hrE_pow]; omega) v hv
      have hfilt : (Finset.univ.filter (fun j : Fin rE => 0 * 2 ^ C.t ≤ j.1 ∧ j.1 < (0 + 1) * 2 ^ C.t)).biUnion C.E = C.Be := by
        rw [C.hBe_eq]; congr 1; ext j; simp [← C.hrE_pow, Fin.is_lt]
      rw [hfilt, ← C.hrE_pow] at h; exact h
    have hBq_deg_tot : dOut C.Bq v + dIn C.Bq v ≤ rE / 5 + 2 := by
      have h := C.hQ_prefix rE le_rfl v hv
      have hfilt : (Finset.univ.filter (fun j : Fin rE => j.1 < rE)).biUnion C.Q = C.Bq := by
        rw [C.hBq_eq]; congr 1; ext j; simp [Fin.is_lt]
      rw [hfilt] at h; exact h
    have hBu_d := hBu_deg_tight v
    have hout : dOut (C.Be ∪ C.Bq ∪ Bu') v ≤ dOut C.Be v + dOut C.Bq v + dOut Bu' v := by
      unfold dOut; rw [Finset.filter_union, Finset.filter_union]
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hin : dIn (C.Be ∪ C.Bq ∪ Bu') v ≤ dIn C.Be v + dIn C.Bq v + dIn Bu' v := by
      unfold dIn; rw [Finset.filter_union, Finset.filter_union]
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    exact ⟨by omega, by omega⟩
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
    Nu := (rE / 2) * b0
    hNu_ge := hNu_ge
    P := P'
    hP_disj := hP_disj
    hBu_eq := hBu_eq
    hP_copy := hP_copy
    hBu_deg := hBu_deg
    hnoncyc_deg := hnoncyc_deg
  }
  refine ⟨C', b0, ⟨{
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
      have hout : dOut (C.E j ∪ C.Q j ∪ layerBuPrefix b0 P' j) v ≤
          dOut (C.E j ∪ C.Q j) v + dOut (layerBuPrefix b0 P' j) v := by
        unfold dOut; rw [Finset.filter_union]; exact Finset.card_union_le _ _
      have hin : dIn (C.E j ∪ C.Q j ∪ layerBuPrefix b0 P' j) v ≤
          dIn (C.E j ∪ C.Q j) v + dIn (layerBuPrefix b0 P' j) v := by
        unfold dIn; rw [Finset.filter_union]; exact Finset.card_union_le _ _
      by_cases hpos : 0 < dOut (layerBuPrefix b0 P' j) v ∨ 0 < dIn (layerBuPrefix b0 P' j) v
      · have h0 := hlay_disj_EQ j v hpos
        have h1 := hlay_deg j v
        omega
      · have h2 := C.hEQ_vdisj j v hv
        omega
    hBu_deg_tight := fun v _ => hBu_deg_tight v
    hlayer_vc_card := by
      intro j c
      have hsub : (Vc c).filter (fun w => 0 < dOut (layerBuPrefix b0 P' j) w ∨ 0 < dIn (layerBuPrefix b0 P' j) w) ⊆
          Finset.univ.filter (fun w => 0 < dOut (layerBuPrefix b0 P' j) w ∨ 0 < dIn (layerBuPrefix b0 P' j) w) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      have h1 : ((Vc c).filter (fun w => 0 < dOut (layerBuPrefix b0 P' j) w ∨ 0 < dIn (layerBuPrefix b0 P' j) w)).card ≤
          2 * (layerBuPrefix b0 P' j).card :=
        le_trans (Finset.card_le_card hsub) (touched_card_le_two_mul_card _)
      have h1r : (((Vc c).filter (fun w => 0 < dOut (layerBuPrefix b0 P' j) w ∨ 0 < dIn (layerBuPrefix b0 P' j) w)).card : ℝ) ≤
          2 * ((layerBuPrefix b0 P' j).card : ℝ) := by exact_mod_cast h1
      have h2r : ((layerBuPrefix b0 P' j).card : ℝ) ≤ ((Fintype.card (StepIdx U.len) * b0 : ℕ) : ℝ) := by
        exact_mod_cast hlay_card j
      have hd4 : d ^ 4 ≤ d := by
        have : d ^ 3 ≤ 1 := pow_le_one₀ hd0.le hd1.le
        have : d ^ 4 = d * d ^ 3 := by ring
        nlinarith only [‹d ^ 3 ≤ 1›, ‹d ^ 4 = d * d ^ 3›, hd0]
      have h3 : (6 / 100000 : ℝ) * ρCA * d ^ 4 * (m : ℝ) ≤ (6 / 100000 : ℝ) * ρCA * d * (m : ℝ) := by
        have : ρCA * d ^ 4 ≤ ρCA * d := mul_le_mul_of_nonneg_left hd4 hρCA_pos.le
        nlinarith only [this, hm_pos_r]
      have hpos : (0 : ℝ) ≤ ρCA * d * (m : ℝ) := by positivity
      linarith only [h1r, h2r, hNst_b0_le, h3, hpos]
    stepArcs := stepArcs
    hstep_card := hstep_card
    hstep_clusters := hstep_clusters
    hstep_disj := hstep_disj
    hstep_layer_eq := hstep_layer_eq
    hstep_Bu_eq := hstep_Bu_eq
    hstep_pair := hstep_pair
    hstep_T_out := hstep_T_out
    hstep_T_in := hstep_T_in
  }⟩⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu
