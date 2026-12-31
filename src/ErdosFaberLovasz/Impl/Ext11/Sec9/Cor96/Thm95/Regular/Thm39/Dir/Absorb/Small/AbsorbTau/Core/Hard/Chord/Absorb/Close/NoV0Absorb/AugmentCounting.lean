import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb.UnitPathShift
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb.GreedyHLeft
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb.BfsExpansion

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

section AugmentCounting

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Total unit deficit across all chord steps and all prefix layers. -/
def totalDeficit {StepIdx : Type} [Fintype StepIdx] {s : ℕ}
    (target : StepIdx → Fin s → ℕ) (st : TransferState V StepIdx s) : ℕ :=
  ∑ idx : StepIdx, ∑ j : Fin s, (target idx j - (st.cur idx j).card)

omit [Fintype V] [DecidableEq V] in
/-- Remaining endpoint moves needed at layer `j` across all chord steps. -/
def remEndMoves {StepIdx : Type} [Fintype StepIdx] {s : ℕ}
    (target : StepIdx → Fin s → ℕ) (st : TransferState V StepIdx s) (j : Fin s) : ℕ :=
  ∑ idx : StepIdx, ((target idx j : ℤ) - ((st.cur idx j).card : ℤ)).natAbs

lemma card_chordStepIdx_le {L ℓ0 : ℕ} {hL : 0 < L} {R : Finset (Fin L × Fin L)} {ν : ℝ}
    (hν0 : 0 < ν) (U : IsUniversalWalk hL R (ν / 2) ℓ0) :
    (Fintype.card (ChordStepIdx U.len) : ℝ) ≤ (6 * (L : ℝ)) / ν := by
  have hcard : Fintype.card (ChordStepIdx U.len) = ∑ i : Fin L, U.len i := by
    simp [ChordStepIdx]
  rw [hcard, Nat.cast_sum]
  calc ∑ i : Fin L, (U.len i : ℝ)
      ≤ ∑ _i : Fin L, (6 / ν) := Finset.sum_le_sum (fun i _ => by
          have h := U.len_bound i
          have : 3 / (ν / 2) = 6 / ν := by field_simp; ring
          linarith)
    _ = (L : ℝ) * (6 / ν) := by simp
    _ = (6 * (L : ℝ)) / ν := by ring

omit [Fintype V] [DecidableEq V] in
/-- Derive the three BFS-invariant bounds `(H1)`, `(H2)`, `(H3)` from the inductive invariant. -/
private lemma aug_inv_bounds {StepIdx : Type} [Fintype StepIdx] {s b0 K_H D0 : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hb0_pos : 0 < b0)
    (h2_le : (2 : ℝ) ≤ (1 / (10 : ℝ) ^ 10) * d ^ 5 * (b0 : ℝ))
    (hstep_KH_bd : ((Fintype.card StepIdx * (K_H + 1) : ℕ) : ℝ) ≤
      (6 / (10 : ℝ) ^ 42) * d ^ 26 * (b0 : ℝ))
    (hD0_le_real : (D0 : ℝ) ≤ (6 / (10 : ℝ) ^ 42) * d ^ 26 * (s : ℝ) * (b0 : ℝ))
    {target : StepIdx → Fin s → ℕ} {st : TransferState V StepIdx s}
    (hmid_le : ∀ j : Fin s, st.midMoves j ≤ st.movedIn j + st.movedOut j)
    (hIn_sum : (∑ j : Fin s, (st.movedIn j : ℝ)) ≤
      ((D0 - totalDeficit target st : ℕ) : ℝ) * ((10 : ℝ) ^ 10 / d ^ 7))
    (hOut_sum : (∑ j : Fin s, (st.movedOut j : ℝ)) ≤
      ((D0 - totalDeficit target st : ℕ) : ℝ) * ((10 : ℝ) ^ 10 / d ^ 7))
    (hMid_bd : ∀ j : Fin s, (st.midMoves j : ℝ) ≤ satThresh d b0 + 2)
    (hEnd_bd : ∀ j : Fin s, ((st.movedIn j + st.movedOut j) - st.midMoves j) +
      remEndMoves target st j ≤ Fintype.card StepIdx * (K_H + 1)) :
    (∀ j : Fin s, ((st.movedIn j + st.movedOut j : ℕ) : ℝ) ≤ (1 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ)) ∧
    (∑ j : Fin s, (st.movedOut j : ℝ) ≤ (1 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ) * (b0 : ℝ)) ∧
    (((satLayers d b0 st).card : ℝ) ≤ (1 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ)) := by
  have hd7_pos : (0 : ℝ) < d ^ 7 := pow_pos hd0 7
  have hLbfs_nn : (0 : ℝ) ≤ (10 : ℝ) ^ 10 / d ^ 7 := by positivity
  have hd19_le : d ^ 19 ≤ d ^ 7 := by
    have h12 : d ^ 12 ≤ 1 := pow_le_one₀ (le_of_lt hd0) (le_of_lt hd1)
    have := mul_le_mul_of_nonneg_left h12 (pow_nonneg (le_of_lt hd0) 7)
    have hpow : d ^ 7 * d ^ 12 = d ^ 19 := by ring
    linarith only [this, hpow]
  have hd26_le5 : d ^ 26 ≤ d ^ 5 := by
    have h21 : d ^ 21 ≤ 1 := pow_le_one₀ (le_of_lt hd0) (le_of_lt hd1)
    have := mul_le_mul_of_nonneg_left h21 (pow_nonneg (le_of_lt hd0) 5)
    have hpow : d ^ 5 * d ^ 21 = d ^ 26 := by ring
    linarith only [this, hpow]
  have hD0_Lbfs : (D0 : ℝ) * ((10 : ℝ) ^ 10 / d ^ 7) ≤
      (6 / (10 : ℝ) ^ 32) * d ^ 19 * (s : ℝ) * (b0 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hD0_le_real hLbfs_nn
    have hsimp : ((6 / (10 : ℝ) ^ 42) * d ^ 26 * (s : ℝ) * (b0 : ℝ)) * ((10 : ℝ) ^ 10 / d ^ 7) =
        (6 / (10 : ℝ) ^ 32) * d ^ 19 * (s : ℝ) * (b0 : ℝ) := by
      field_simp; ring
    linarith only [hmul, hsimp]
  have hdiff_le : ((D0 - totalDeficit target st : ℕ) : ℝ) ≤ (D0 : ℝ) := by
    exact_mod_cast Nat.sub_le D0 (totalDeficit target st)
  have hM_out : ∑ j : Fin s, (st.movedOut j : ℝ) ≤ (6 / (10 : ℝ) ^ 32) * d ^ 19 * (s : ℝ) * (b0 : ℝ) :=
    le_trans hOut_sum (le_trans (mul_le_mul_of_nonneg_right hdiff_le hLbfs_nn) hD0_Lbfs)
  have hM_in : ∑ j : Fin s, (st.movedIn j : ℝ) ≤ (6 / (10 : ℝ) ^ 32) * d ^ 19 * (s : ℝ) * (b0 : ℝ) :=
    le_trans hIn_sum (le_trans (mul_le_mul_of_nonneg_right hdiff_le hLbfs_nn) hD0_Lbfs)
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hb0_nn : (0 : ℝ) ≤ (b0 : ℝ) := Nat.cast_nonneg b0
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have hmj := hmid_le j
    have hsplit : ((st.movedIn j + st.movedOut j : ℕ) : ℝ) =
        (st.midMoves j : ℝ) + (((st.movedIn j + st.movedOut j) - st.midMoves j : ℕ) : ℝ) := by
      have : st.movedIn j + st.movedOut j =
          st.midMoves j + ((st.movedIn j + st.movedOut j) - st.midMoves j) := by omega
      exact_mod_cast this
    have hend_j : (((st.movedIn j + st.movedOut j) - st.midMoves j : ℕ) : ℝ) ≤
        ((Fintype.card StepIdx * (K_H + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by have := hEnd_bd j; omega :
        (st.movedIn j + st.movedOut j) - st.midMoves j ≤ Fintype.card StepIdx * (K_H + 1))
    have hmid_j := hMid_bd j
    unfold satThresh at hmid_j
    have h26_5 : (6 / (10 : ℝ) ^ 42) * d ^ 26 * (b0 : ℝ) ≤ (6 / (10 : ℝ) ^ 42) * d ^ 5 * (b0 : ℝ) := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd26_le5 (by positivity : (0 : ℝ) ≤ 6 / (10 : ℝ) ^ 42)) hb0_nn
      linarith only [this]
    have hd5b_nn : (0 : ℝ) ≤ d ^ 5 * (b0 : ℝ) := by positivity
    linarith only [hsplit, hmid_j, hend_j, hstep_KH_bd, h26_5, h2_le, hd5b_nn]
  · have h19_7 : (6 / (10 : ℝ) ^ 32) * d ^ 19 * (s : ℝ) * (b0 : ℝ) ≤
        (1 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ) * (b0 : ℝ) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd19_le (by positivity : (0 : ℝ) ≤ 6 / (10 : ℝ) ^ 32)) hs_nn) hb0_nn
      have hpos : (0 : ℝ) ≤ d ^ 7 * (s : ℝ) * (b0 : ℝ) := by positivity
      linarith only [this, hpos]
    exact le_trans hM_out h19_7
  · let Sat := satLayers d b0 st
    have hmarkov : (Sat.card : ℝ) * satThresh d b0 ≤
        ∑ j : Fin s, ((st.movedIn j : ℝ) + (st.movedOut j : ℝ)) := by
      calc (Sat.card : ℝ) * satThresh d b0
          = ∑ _j ∈ Sat, satThresh d b0 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Sat, ((st.movedIn j + st.movedOut j : ℕ) : ℝ) :=
            Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
        _ = ∑ j ∈ Sat, ((st.movedIn j : ℝ) + (st.movedOut j : ℝ)) := by
            refine Finset.sum_congr rfl (fun j _ => by push_cast; rfl)
        _ ≤ ∑ j : Fin s, ((st.movedIn j : ℝ) + (st.movedOut j : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
    rw [Finset.sum_add_distrib] at hmarkov
    have hb0_posR : (0 : ℝ) < (b0 : ℝ) := by exact_mod_cast hb0_pos
    have hd5_pos : (0 : ℝ) < d ^ 5 := pow_pos hd0 5
    have hsat_pos : (0 : ℝ) < satThresh d b0 := by unfold satThresh; positivity
    have hmul_le : (Sat.card : ℝ) * satThresh d b0 ≤
        ((1 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ)) * satThresh d b0 := by
      unfold satThresh
      have h1 : (Sat.card : ℝ) * ((5 / (10 : ℝ) ^ 10) * d ^ 5 * (b0 : ℝ)) ≤
          (12 / (10 : ℝ) ^ 32) * d ^ 19 * (s : ℝ) * (b0 : ℝ) := by
        unfold satThresh at hmarkov
        linarith only [hmarkov, hM_in, hM_out]
      have h2 : (12 / (10 : ℝ) ^ 32) * d ^ 19 * (s : ℝ) * (b0 : ℝ) ≤
          (5 / (10 : ℝ) ^ 21) * d ^ 12 * (s : ℝ) * (b0 : ℝ) := by
        have hd19_12 : d ^ 19 ≤ d ^ 12 := by
          have h7 : d ^ 7 ≤ 1 := pow_le_one₀ (le_of_lt hd0) (le_of_lt hd1)
          have := mul_le_mul_of_nonneg_left h7 (pow_nonneg (le_of_lt hd0) 12)
          have hpow : d ^ 12 * d ^ 7 = d ^ 19 := by ring
          linarith only [this, hpow]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd19_12 (by positivity : (0 : ℝ) ≤ 12 / (10 : ℝ) ^ 32)) hs_nn) hb0_nn
        have hpos : (0 : ℝ) ≤ d ^ 12 * (s : ℝ) * (b0 : ℝ) := by positivity
        linarith only [this, hpos]
      have h3 : ((1 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ)) *
          ((5 / (10 : ℝ) ^ 10) * d ^ 5 * (b0 : ℝ)) =
          (5 / (10 : ℝ) ^ 21) * d ^ 12 * (s : ℝ) * (b0 : ℝ) := by ring
      linarith only [h1, h2, h3]
    exact le_of_mul_le_mul_right hmul_le hsat_pos

omit [Fintype V] [DecidableEq V] in
/-- Single-step invariant update after shifting along an augmenting path `p` from `b` to `a`. -/
private lemma aug_step_accounting {StepIdx : Type} [Fintype StepIdx] [DecidableEq StepIdx]
    {s b0 K_H D0 : ℕ} {d L_bfs : ℝ}
    {target : StepIdx → Fin s → ℕ} {st st' : TransferState V StepIdx s}
    {idx : StepIdx} {b a : Fin s} {p : List (Fin s)}
    (hb_def : (st.cur idx b).card < target idx b)
    (hpa_surp : target idx a < (st.cur idx a).card)
    (hb_mem : b ∈ p) (ha_mem : a ∈ p)
    (hp_nsat : ∀ z ∈ p, z ≠ b → z ≠ a → z ∉ satLayers d b0 st)
    (hplen_le : ((p.length - 1 : ℕ) : ℝ) ≤ L_bfs)
    (hother : ∀ idx' ≠ idx, st'.cur idx' = st.cur idx')
    (hcard_b : (st'.cur idx b).card = (st.cur idx b).card + 1)
    (hcard_a : (st'.cur idx a).card = (st.cur idx a).card - 1)
    (hcard_mid : ∀ j : Fin s, j ≠ b → j ≠ a → (st'.cur idx j).card = (st.cur idx j).card)
    (hmIn : ∀ j : Fin s, st'.movedIn j = st.movedIn j + (if j ∈ p ∧ j ≠ a then 1 else 0))
    (hmOut : ∀ j : Fin s, st'.movedOut j = st.movedOut j + (if j ∈ p ∧ j ≠ b then 1 else 0))
    (hmMid : ∀ j : Fin s, st'.midMoves j = st.midMoves j + (if j ∈ p ∧ j ≠ b ∧ j ≠ a then 2 else 0))
    (hsumIn : ∑ j : Fin s, st'.movedIn j = (∑ j : Fin s, st.movedIn j) + (p.length - 1))
    (hsumOut : ∑ j : Fin s, st'.movedOut j = (∑ j : Fin s, st.movedOut j) + (p.length - 1))
    (hmid_le : ∀ j : Fin s, st.midMoves j ≤ st.movedIn j + st.movedOut j)
    (hDle : totalDeficit target st ≤ D0)
    (hIn_sum : (∑ j : Fin s, (st.movedIn j : ℝ)) ≤
      ((D0 - totalDeficit target st : ℕ) : ℝ) * L_bfs)
    (hOut_sum : (∑ j : Fin s, (st.movedOut j : ℝ)) ≤
      ((D0 - totalDeficit target st : ℕ) : ℝ) * L_bfs)
    (hMid_bd : ∀ j : Fin s, (st.midMoves j : ℝ) ≤ satThresh d b0 + 2)
    (hEnd_bd : ∀ j : Fin s, ((st.movedIn j + st.movedOut j) - st.midMoves j) +
      remEndMoves target st j ≤ Fintype.card StepIdx * (K_H + 1)) :
    totalDeficit target st' + 1 = totalDeficit target st ∧
    (∑ j : Fin s, (st'.movedIn j : ℝ)) ≤ ((D0 - totalDeficit target st' : ℕ) : ℝ) * L_bfs ∧
    (∑ j : Fin s, (st'.movedOut j : ℝ)) ≤ ((D0 - totalDeficit target st' : ℕ) : ℝ) * L_bfs ∧
    (∀ j : Fin s, (st'.midMoves j : ℝ) ≤ satThresh d b0 + 2) ∧
    (∀ j : Fin s, ((st'.movedIn j + st'.movedOut j) - st'.midMoves j) +
      remEndMoves target st' j ≤ Fintype.card StepIdx * (K_H + 1)) := by
  have hb_ne_a : b ≠ a := by
    intro heq; rw [heq] at hb_def; omega
  have hdef_full : totalDeficit target st' + 1 = totalDeficit target st := by
    have hidx_drop : ∑ j : Fin s, (target idx j - (st'.cur idx j).card) + 1 =
        ∑ j : Fin s, (target idx j - (st.cur idx j).card) := by
      have hterm : ∀ j : Fin s,
          (target idx j - (st'.cur idx j).card) + (if j = b then 1 else 0) =
          target idx j - (st.cur idx j).card := by
        intro j
        by_cases hjb : j = b
        · rcases hjb with rfl; rw [hcard_b]; simp only [ite_true]; omega
        · by_cases hja : j = a
          · rcases hja with rfl; rw [hcard_a]; simp only [hjb, ite_false, add_zero]; omega
          · rw [hcard_mid j hjb hja]; simp only [hjb, ite_false, add_zero]
      have hsum : ∑ j : Fin s, ((target idx j - (st'.cur idx j).card) + (if j = b then 1 else 0)) =
          ∑ j : Fin s, (target idx j - (st.cur idx j).card) :=
        Finset.sum_congr rfl (fun j _ => hterm j)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
      simpa only [Finset.mem_univ, ite_true] using hsum
    unfold totalDeficit
    have hsplit : ∀ idx' : StepIdx,
        (∑ j : Fin s, (target idx' j - (st'.cur idx' j).card)) + (if idx' = idx then 1 else 0) =
        ∑ j : Fin s, (target idx' j - (st.cur idx' j).card) := by
      intro idx'
      by_cases h : idx' = idx
      · rcases h with rfl; simp only [ite_true]; exact hidx_drop
      · simp only [h, ite_false, add_zero, hother idx' h]
    have hsum : ∑ idx' : StepIdx,
          ((∑ j : Fin s, (target idx' j - (st'.cur idx' j).card)) + (if idx' = idx then 1 else 0)) =
        ∑ idx' : StepIdx, ∑ j : Fin s, (target idx' j - (st.cur idx' j).card) :=
      Finset.sum_congr rfl (fun idx' _ => hsplit idx')
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
    simpa only [Finset.mem_univ, ite_true] using hsum
  have hstep_sub : ((D0 - totalDeficit target st' : ℕ) : ℝ) =
      ((D0 - totalDeficit target st : ℕ) : ℝ) + 1 := by
    have : D0 - totalDeficit target st' = (D0 - totalDeficit target st) + 1 := by omega
    exact_mod_cast this
  have hring : (((D0 - totalDeficit target st : ℕ) : ℝ) + 1) * L_bfs =
      ((D0 - totalDeficit target st : ℕ) : ℝ) * L_bfs + L_bfs := by ring
  refine ⟨hdef_full, ?_, ?_, ?_, ?_⟩
  · have hsumInR : ∑ j : Fin s, (st'.movedIn j : ℝ) =
        (∑ j : Fin s, (st.movedIn j : ℝ)) + ((p.length - 1 : ℕ) : ℝ) := by
      exact_mod_cast hsumIn
    rw [hsumInR, hstep_sub]
    linarith only [hIn_sum, hplen_le, hring]
  · have hsumOutR : ∑ j : Fin s, (st'.movedOut j : ℝ) =
        (∑ j : Fin s, (st.movedOut j : ℝ)) + ((p.length - 1 : ℕ) : ℝ) := by
      exact_mod_cast hsumOut
    rw [hsumOutR, hstep_sub]
    linarith only [hOut_sum, hplen_le, hring]
  · intro j
    rw [hmMid j]
    by_cases hmid : j ∈ p ∧ j ≠ b ∧ j ≠ a
    · rw [if_pos hmid, Nat.cast_add, Nat.cast_ofNat]
      have hnsat : j ∉ satLayers d b0 st := hp_nsat j hmid.1 hmid.2.1 hmid.2.2
      simp only [satLayers, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnsat
      have hle : (st.midMoves j : ℝ) ≤ ((st.movedIn j + st.movedOut j : ℕ) : ℝ) := by
        exact_mod_cast hmid_le j
      linarith only [hle, hnsat]
    · rw [if_neg hmid, add_zero]
      exact hMid_bd j
  · intro j
    have hrem_drop : remEndMoves target st' j + (if j = b ∨ j = a then 1 else 0) =
        remEndMoves target st j := by
      unfold remEndMoves
      have hterm : ∀ idx' : StepIdx,
          ((target idx' j : ℤ) - ((st'.cur idx' j).card : ℤ)).natAbs +
            (if idx' = idx ∧ (j = b ∨ j = a) then 1 else 0) =
          ((target idx' j : ℤ) - ((st.cur idx' j).card : ℤ)).natAbs := by
        intro idx'
        by_cases hidx' : idx' = idx
        · rcases hidx' with rfl
          by_cases hjb : j = b
          · rcases hjb with rfl; rw [hcard_b]; simp only [true_and, true_or, ite_true]; omega
          · by_cases hja : j = a
            · rcases hja with rfl; rw [hcard_a]; simp only [true_and, or_true, ite_true]; omega
            · rw [hcard_mid j hjb hja]; simp only [hjb, hja, or_self, and_false, ite_false, add_zero]
        · simp only [hidx', false_and, ite_false, add_zero, hother idx' hidx']
      have hsum : ∑ idx' : StepIdx,
            (((target idx' j : ℤ) - ((st'.cur idx' j).card : ℤ)).natAbs +
              (if idx' = idx ∧ (j = b ∨ j = a) then 1 else 0)) =
          ∑ idx' : StepIdx, ((target idx' j : ℤ) - ((st.cur idx' j).card : ℤ)).natAbs :=
        Finset.sum_congr rfl (fun idx' _ => hterm idx')
      rw [Finset.sum_add_distrib] at hsum
      have hif : ∑ idx' : StepIdx, (if idx' = idx ∧ (j = b ∨ j = a) then 1 else 0) =
          if j = b ∨ j = a then 1 else 0 := by
        by_cases h : j = b ∨ j = a
        · simp only [h, and_true, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        · simp only [h, and_false, ite_false, Finset.sum_const_zero]
      rw [hif] at hsum; exact hsum
    have hdiff_inc : (st'.movedIn j + st'.movedOut j) - st'.midMoves j =
        ((st.movedIn j + st.movedOut j) - st.midMoves j) + (if j = b ∨ j = a then 1 else 0) := by
      rw [hmIn j, hmOut j, hmMid j]
      have hle := hmid_le j
      by_cases hjb : j = b
      · rcases hjb with rfl
        rw [if_pos ⟨hb_mem, hb_ne_a⟩, if_neg (fun h => h.2 rfl),
          if_neg (fun h => h.2.1 rfl), if_pos (Or.inl rfl)]
        omega
      · by_cases hja : j = a
        · rcases hja with rfl
          rw [if_neg (fun h => h.2 rfl), if_pos ⟨ha_mem, hb_ne_a.symm⟩,
            if_neg (fun h => h.2.2 rfl), if_pos (Or.inr rfl)]
          omega
        · by_cases hjp : j ∈ p
          · rw [if_pos ⟨hjp, hja⟩, if_pos ⟨hjp, hjb⟩,
              if_pos ⟨hjp, hjb, hja⟩, if_neg (fun h => h.elim hjb hja)]
            omega
          · rw [if_neg (fun h => hjp h.1), if_neg (fun h => hjp h.1),
              if_neg (fun h => hjp h.1), if_neg (fun h => h.elim hjb hja)]
            omega
    have hprev := hEnd_bd j
    omega

/-- **Module 4C Main Theorem**: Iterates unit-by-unit shortest-path augmenting transfers
(Modules 4A + 4B) until `totalDeficit = 0`, reaching exact target cardinalities `targetDemand j idx.1`
for every chord step `idx` and prefix layer `j` while maintaining `ValidState` and cumulative
per-layer move bound `movedIn j + movedOut j ≤ 10⁻⁹ · d⁵ · b0`. -/
theorem augment_to_exact_targets {L m n rE ℓ0 b0 k_left K_H : ℕ} {hL : 0 < L} {d η ν γ : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hm_pos : 0 < m) (hb0_pos : 0 < b0)
    (hs_ge : 10000 ≤ rE / 2)
    (hk_bd : (k_left : ℝ) ≤ (1 / (10 : ℝ) ^ 10) * ((rE / 2 : ℕ) : ℝ))
    (hKH_b0 : ((K_H + 1 : ℕ) : ℝ) ≤
      (1 / (10 : ℝ) ^ 42) * (d ^ 26 * ν / (L : ℝ)) * (b0 : ℝ))
    (h2_le : (2 : ℝ) ≤ (1 / (10 : ℝ) ^ 10) * d ^ 5 * (b0 : ℝ))
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (hV0_disj : ∀ c : Fin L, Disjoint V0 (Vc c))
    (C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (PB : PrefixCleanBuCert hL m d η ν γ n D V0 Vc R ℓ0 U rE C' C' b0)
    {H_left : Finset (V × V)}
    (hH_reg : ∀ v ∉ V0, dOut H_left v = k_left ∧ dIn H_left v = k_left)
    {H : Fin (rE / 2) → Finset (V × V)}
    (hH_disj : ∀ j1 j2 : Fin (rE / 2), j1 ≠ j2 → Disjoint (H j1) (H j2))
    (hH_union : Finset.univ.biUnion H = H_left)
    (hH_card : ∀ j : Fin (rE / 2), (H j).card ≤ K_H)
    (hH_vdisj : ∀ (j : Fin (rE / 2)) (v : V), v ∉ V0 →
      dOut (C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪
        layerBuPrefix b0 C'.P (prefixFin j) ∪ H j) v +
      dIn (C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪
        layerBuPrefix b0 C'.P (prefixFin j) ∪ H j) v ≤ 1)
    (targetDemand : Fin (rE / 2) → Fin L → ℕ)
    (htarget_sum : ∀ i : Fin L, ∑ j : Fin (rE / 2), targetDemand j i = (rE / 2) * b0)
    (htarget_dev : ∀ (j : Fin (rE / 2)) (i : Fin L),
      ((targetDemand j i : ℤ) - (b0 : ℤ)).natAbs ≤ K_H + 1) :
    ∃ st : TransferState V (ChordStepIdx U.len) (rE / 2),
      ValidState V0 (fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j)
        (fun idx j => PB.stepArcs idx.1 idx.2 j) st ∧
      (∀ (idx : ChordStepIdx U.len) (j : Fin (rE / 2)),
        (st.cur idx j).card = targetDemand j idx.1) ∧
      (∀ j : Fin (rE / 2),
        ((st.movedIn j + st.movedOut j : ℕ) : ℝ) ≤ (1 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ)) := by
  let s := rE / 2
  let base : Fin (rE / 2) → Finset (V × V) := fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j
  let init : ChordStepIdx U.len → Fin (rE / 2) → Finset (V × V) := fun idx j => PB.stepArcs idx.1 idx.2 j
  let target : ChordStepIdx U.len → Fin (rE / 2) → ℕ := fun idx j => targetDemand j idx.1
  let L_bfs : ℝ := (10 : ℝ) ^ 10 / d ^ 7
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hstep_le : (Fintype.card (ChordStepIdx U.len) : ℝ) ≤ (6 * (L : ℝ)) / ν :=
    card_chordStepIdx_le hν0 U
  have hinit_disj : ∀ (p1 p2 : ChordStepIdx U.len) (j1 j2 : Fin (rE / 2)),
      (p1, j1) ≠ (p2, j2) → Disjoint (init p1 j1) (init p2 j2) := init_step_disj PB
  let st0 : TransferState V (ChordStepIdx U.len) (rE / 2) :=
    { cur := init, movedIn := fun _ => 0, movedOut := fun _ => 0, midMoves := fun _ => 0 }
  have hinitBu_eq : ∀ j : Fin (rE / 2), initBu init j = layerBuPrefix b0 C'.P (prefixFin j) := by
    intro j
    unfold initBu prefixFin
    rw [← PB.hstep_layer_eq j]
    ext a
    simp only [init, Finset.mem_biUnion, Finset.mem_univ, true_and, Sigma.exists]
  have hV0_st0 : ValidState V0 base init st0 := by
    refine ⟨fun idx j1 j2 hne => hinit_disj idx idx j1 j2 (fun h => hne (Prod.mk.inj h).2),
      fun _ => rfl, ?_, ?_, fun j => by simp [st0, curBu, initBu],
      fun j => by simp [st0, curBu, initBu], fun _ => by simp [st0]⟩
    · intro j v hv
      have hlayer : curLayer base st0 j = C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪
          layerBuPrefix b0 C'.P (prefixFin j) ∪ H j := by
        unfold curLayer base
        change (C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j) ∪ initBu init j = _
        rw [hinitBu_eq j]
        ext a; simp only [Finset.mem_union]; tauto
      rw [hlayer]; exact hH_vdisj j v hv
    · intro idx j a ha
      have hbu : a ∈ C'.Bu := by
        rw [← PB.hstep_Bu_eq]
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
        rw [← PB.hstep_layer_eq j]
        exact Finset.mem_biUnion.mpr ⟨idx.1, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨idx.2, Finset.mem_univ _, ha⟩⟩
      exact C'.hBu_noV0 a hbu
  have hstep_KH_bd : ((Fintype.card (ChordStepIdx U.len) * (K_H + 1) : ℕ) : ℝ) ≤
      (6 / (10 : ℝ) ^ 42) * d ^ 26 * (b0 : ℝ) := by
    rw [Nat.cast_mul]
    have hmul : (Fintype.card (ChordStepIdx U.len) : ℝ) * ((K_H + 1 : ℕ) : ℝ) ≤
        ((6 * (L : ℝ)) / ν) * ((1 / (10 : ℝ) ^ 42) * (d ^ 26 * ν / (L : ℝ)) * (b0 : ℝ)) :=
      mul_le_mul hstep_le hKH_b0 (Nat.cast_nonneg _) (by positivity)
    have hsimp : ((6 * (L : ℝ)) / ν) * ((1 / (10 : ℝ) ^ 42) * (d ^ 26 * ν / (L : ℝ)) * (b0 : ℝ)) =
        (6 / (10 : ℝ) ^ 42) * d ^ 26 * (b0 : ℝ) := by
      field_simp; ring
    linarith only [hmul, hsimp]
  let D0 : ℕ := totalDeficit target st0
  have hD0_le_nat : D0 ≤ Fintype.card (ChordStepIdx U.len) * s * (K_H + 1) := by
    dsimp only [D0, totalDeficit, st0]
    calc ∑ idx : ChordStepIdx U.len, ∑ j : Fin (rE / 2), (target idx j - (init idx j).card)
        ≤ ∑ _idx : ChordStepIdx U.len, ∑ _j : Fin (rE / 2), (K_H + 1) := by
          refine Finset.sum_le_sum (fun idx _ => Finset.sum_le_sum (fun j _ => ?_))
          rw [PB.hstep_card idx.1 idx.2 j]
          have hdev := htarget_dev j idx.1
          dsimp only [target]; omega
      _ = Fintype.card (ChordStepIdx U.len) * s * (K_H + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          dsimp only [s]; ring
  have hD0_le_real : (D0 : ℝ) ≤ (6 / (10 : ℝ) ^ 42) * d ^ 26 * (s : ℝ) * (b0 : ℝ) := by
    have h1 : (D0 : ℝ) ≤ ((Fintype.card (ChordStepIdx U.len) * (K_H + 1) : ℕ) : ℝ) * (s : ℝ) := by
      have hnat : D0 ≤ Fintype.card (ChordStepIdx U.len) * (K_H + 1) * s := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hD0_le_nat
      exact_mod_cast hnat
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have h2 := mul_le_mul_of_nonneg_right hstep_KH_bd hs_nn
    linarith only [h1, h2]
  have hH_bd : ∀ j : Fin (rE / 2), ((H j).card : ℝ) ≤ (1 / (10 : ℝ) ^ 20) * d ^ 5 * (b0 : ℝ) := by
    intro j
    have h1 : ((H j).card : ℝ) ≤ ((K_H + 1 : ℕ) : ℝ) := by exact_mod_cast (by have := hH_card j; omega)
    have hd26_le : d ^ 26 ≤ d ^ 5 := by
      have h21 : d ^ 21 ≤ 1 := pow_le_one₀ (le_of_lt hd0) (le_of_lt hd1)
      have := mul_le_mul_of_nonneg_left h21 (pow_nonneg (le_of_lt hd0) 5)
      have hpow : d ^ 5 * d ^ 21 = d ^ 26 := by ring
      linarith only [this, hpow]
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hdiv_le : ν / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (le_trans hν1 hL1)
    have hb0_nn : (0 : ℝ) ≤ (b0 : ℝ) := Nat.cast_nonneg b0
    have hd26_nn : (0 : ℝ) ≤ d ^ 26 := by positivity
    have hstep1 : d ^ 26 * ν / (L : ℝ) ≤ d ^ 5 := by
      have hmul := mul_le_mul_of_nonneg_left hdiv_le hd26_nn
      have hrew : d ^ 26 * ν / (L : ℝ) = d ^ 26 * (ν / (L : ℝ)) := by ring
      linarith only [hmul, hrew, hd26_le]
    have hstep2 : (1 / (10 : ℝ) ^ 42) * (d ^ 26 * ν / (L : ℝ)) * (b0 : ℝ) ≤
        (1 / (10 : ℝ) ^ 20) * d ^ 5 * (b0 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hstep1 (by positivity : (0 : ℝ) ≤ 1 / (10 : ℝ) ^ 42)) hb0_nn
      have hpos : (0 : ℝ) ≤ d ^ 5 * (b0 : ℝ) := by positivity
      linarith only [hmul, hpos]
    linarith only [h1, hKH_b0, hstep2]
  let Inv (st : TransferState V (ChordStepIdx U.len) (rE / 2)) : Prop :=
    ValidState V0 base init st ∧
    totalDeficit target st ≤ D0 ∧
    (∑ j : Fin (rE / 2), (st.movedIn j : ℝ)) ≤ ((D0 - totalDeficit target st : ℕ) : ℝ) * L_bfs ∧
    (∑ j : Fin (rE / 2), (st.movedOut j : ℝ)) ≤ ((D0 - totalDeficit target st : ℕ) : ℝ) * L_bfs ∧
    (∀ j : Fin (rE / 2), (st.midMoves j : ℝ) ≤ satThresh d b0 + 2) ∧
    (∀ j : Fin (rE / 2), ((st.movedIn j + st.movedOut j) - st.midMoves j) + remEndMoves target st j ≤
      Fintype.card (ChordStepIdx U.len) * (K_H + 1))
  have hind : ∀ k : ℕ, k ≤ D0 → ∃ st : TransferState V (ChordStepIdx U.len) (rE / 2),
      Inv st ∧ totalDeficit target st = D0 - k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨st0, ⟨hV0_st0, le_rfl, ?_, ?_, ?_, ?_⟩, Nat.sub_zero D0⟩
      · simp only [st0, Nat.cast_zero, Finset.sum_const_zero, D0, Nat.sub_self, zero_mul, le_refl]
      · simp only [st0, Nat.cast_zero, Finset.sum_const_zero, D0, Nat.sub_self, zero_mul, le_refl]
      · intro j; simp only [st0, Nat.cast_zero]; unfold satThresh; positivity
      · intro j
        dsimp only [st0, remEndMoves]
        simp only [add_zero, Nat.sub_self, zero_add]
        calc ∑ idx : ChordStepIdx U.len, ((target idx j : ℤ) - ((init idx j).card : ℤ)).natAbs
            ≤ ∑ _idx : ChordStepIdx U.len, (K_H + 1) := by
              refine Finset.sum_le_sum (fun idx _ => ?_)
              rw [PB.hstep_card idx.1 idx.2 j]; exact htarget_dev j idx.1
          _ = Fintype.card (ChordStepIdx U.len) * (K_H + 1) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    | succ k ih =>
      intro hk
      obtain ⟨st, hInv, hdef_eq⟩ := ih (by omega)
      obtain ⟨hmove_bd, hM_bd, hsat_bd⟩ := aug_inv_bounds hd0 hd1 hb0_pos h2_le hstep_KH_bd hD0_le_real
        hInv.1.hmid_le hInv.2.2.1 hInv.2.2.2.1 hInv.2.2.2.2.1 hInv.2.2.2.2.2
      rcases hInv with ⟨hV, hDle, hIn_sum, hOut_sum, hMid_bd, hEnd_bd⟩
      have hdef_pos : 0 < totalDeficit target st := by omega
      have hex_def : ∃ idx : ChordStepIdx U.len, ∃ b : Fin (rE / 2),
          (st.cur idx b).card < target idx b := by
        by_contra hno
        push_neg at hno
        have hzero : totalDeficit target st = 0 :=
          Finset.sum_eq_zero (fun idx _ => Finset.sum_eq_zero (fun j _ => by
            have := hno idx j; omega))
        omega
      obtain ⟨idx, b, hb_def⟩ := hex_def
      have hsum_eq : ∑ j : Fin (rE / 2), (st.cur idx j).card = ∑ j : Fin (rE / 2), target idx j := by
        calc ∑ j : Fin (rE / 2), (st.cur idx j).card
            = (Finset.univ.biUnion (st.cur idx)).card :=
              (Finset.card_biUnion (fun j1 _ j2 _ hne => hV.hdisj idx j1 j2 hne)).symm
          _ = (Finset.univ.biUnion (init idx)).card := by rw [hV.hunion idx]
          _ = ∑ j : Fin (rE / 2), (init idx j).card :=
              Finset.card_biUnion (fun j1 _ j2 _ hne =>
                hinit_disj idx idx j1 j2 (fun h => hne (Prod.mk.inj h).2))
          _ = ∑ _j : Fin (rE / 2), b0 := Finset.sum_congr rfl (fun j _ => PB.hstep_card idx.1 idx.2 j)
          _ = (rE / 2) * b0 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ = ∑ j : Fin (rE / 2), target idx j := (htarget_sum idx.1).symm
      obtain ⟨p, hP, hp0, hpa_surp, hp_nsat, hplen_le⟩ :=
        exists_short_aug_path hd0 hd1 hm_pos hb0_pos hs_ge hk_bd hVc_card hV0_disj C' PB
          hH_reg hH_disj hH_union hV hmove_bd hM_bd hsat_bd hH_bd idx (target idx) hsum_eq b hb_def
      obtain ⟨st', hV', hother, hcard_b, _, hcard_a, hcard_mid,
        hmIn, hmOut, hmMid, hsumIn, hsumOut⟩ := shift_along_aug_path hinit_disj hV hP
      let a := p[p.length - 1]'(by have := hP.2.1; omega)
      have hb_mem : b ∈ p := hp0 ▸ List.getElem_mem (by have := hP.2.1; omega)
      have ha_mem : a ∈ p := List.getElem_mem (by have := hP.2.1; omega)
      rw [hp0] at hcard_b hcard_mid hmOut hmMid
      obtain ⟨hdef_full, hIn', hOut', hMid', hEnd'⟩ :=
        aug_step_accounting hb_def hpa_surp hb_mem ha_mem hp_nsat hplen_le
          hother hcard_b hcard_a hcard_mid hmIn hmOut hmMid hsumIn hsumOut
          hV.hmid_le hDle hIn_sum hOut_sum hMid_bd hEnd_bd
      exact ⟨st', ⟨hV', by omega, hIn', hOut', hMid', hEnd'⟩, by omega⟩
  obtain ⟨st_fin, hInv_fin, hdef_zero⟩ := hind D0 le_rfl
  obtain ⟨hmove_fin, _, _⟩ := aug_inv_bounds hd0 hd1 hb0_pos h2_le hstep_KH_bd hD0_le_real
    hInv_fin.1.hmid_le hInv_fin.2.2.1 hInv_fin.2.2.2.1 hInv_fin.2.2.2.2.1 hInv_fin.2.2.2.2.2
  have hdef0 : totalDeficit target st_fin = 0 := by omega
  refine ⟨st_fin, hInv_fin.1, ?_, hmove_fin⟩
  intro idx j
  have hall_ge : ∀ j' : Fin (rE / 2), target idx j' ≤ (st_fin.cur idx j').card := by
    intro j'
    have hidx0 : ∑ j'' : Fin (rE / 2), (target idx j'' - (st_fin.cur idx j'').card) = 0 :=
      (Finset.sum_eq_zero_iff.mp hdef0) idx (Finset.mem_univ idx)
    have hj0 : target idx j' - (st_fin.cur idx j').card = 0 :=
      (Finset.sum_eq_zero_iff.mp hidx0) j' (Finset.mem_univ j')
    omega
  have hsum_eq : ∑ j' : Fin (rE / 2), (st_fin.cur idx j').card =
      ∑ j' : Fin (rE / 2), target idx j' := by
    calc ∑ j' : Fin (rE / 2), (st_fin.cur idx j').card
        = (Finset.univ.biUnion (st_fin.cur idx)).card :=
          (Finset.card_biUnion (fun j1 _ j2 _ hne => hInv_fin.1.hdisj idx j1 j2 hne)).symm
      _ = (Finset.univ.biUnion (init idx)).card := by rw [hInv_fin.1.hunion idx]
      _ = ∑ j' : Fin (rE / 2), (init idx j').card :=
          Finset.card_biUnion (fun j1 _ j2 _ hne =>
            hinit_disj idx idx j1 j2 (fun h => hne (Prod.mk.inj h).2))
      _ = ∑ _j' : Fin (rE / 2), b0 := Finset.sum_congr rfl (fun j' _ => PB.hstep_card idx.1 idx.2 j')
      _ = (rE / 2) * b0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = ∑ j' : Fin (rE / 2), target idx j' := (htarget_sum idx.1).symm
  by_contra hne
  have hgt : target idx j < (st_fin.cur idx j).card := Nat.lt_of_le_of_ne (hall_ge j) (Ne.symm hne)
  have hlt : ∑ j' : Fin (rE / 2), target idx j' < ∑ j' : Fin (rE / 2), (st_fin.cur idx j').card :=
    Finset.sum_lt_sum (fun j' _ => hall_ge j') ⟨j, Finset.mem_univ j, hgt⟩
  omega

end AugmentCounting

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb
