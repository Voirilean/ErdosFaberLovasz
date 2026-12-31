import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu.Pessimistic
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu.PrefixEvents

/-!
# Pessimistic-estimator construction of the prefix-layered chord-bundle pool

Instantiates `exists_good_seq_choices` on the four event families (`I_pair_lo`, `I_pair_up`,
`I_T_out`, `I_T_in`) to build `(Bu', P', stepArcs)` on the prefix `[0, rE / 2)` satisfying all
structural, degree, pairwise-expansion, and subset-`T` expansion properties of `PrefixCleanBuCert`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

section BuildPrefixPool

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma log_two_bounds : (6 / 10 : ℝ) < Real.log 2 ∧ Real.log 2 < (7 / 10 : ℝ) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> linarith

private lemma card_le_sdiff_add_card {α : Type*} [DecidableEq α] (A B : Finset α) :
    A.card ≤ (A \ B).card + B.card := by
  have hsub : A ⊆ (A \ B) ∪ B := by
    intro x hx; by_cases h : x ∈ B <;> simp [Finset.mem_union, Finset.mem_sdiff, hx, h]
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private lemma sum_disjSum {α β : Type*} (s : Finset α) (t : Finset β) (f : α ⊕ β → ℝ) :
    ∑ x ∈ s.disjSum t, f x = (∑ a ∈ s, f (Sum.inl a)) + ∑ b ∈ t, f (Sum.inr b) := by
  classical
  have heq : s.disjSum t = s.map Function.Embedding.inl ∪ t.map Function.Embedding.inr := by
    ext x; rcases x with a | b <;> simp
  have hdisj : Disjoint (s.map Function.Embedding.inl) (t.map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, h⟩ := hy; cases h
  rw [heq, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  rfl

private lemma active_count_step {K N_st b0 : ℕ} (j : Fin K) (idx : Fin N_st) :
    ((Finset.range (K * (N_st * b0))).filter
      (fun t => ∃ h : t < K * (N_st * b0), slotJ h = j ∧ slotStFin h = idx)).card = b0 := by
  classical
  let S := (Finset.range (K * (N_st * b0))).filter
    (fun t => ∃ h : t < K * (N_st * b0), slotJ h = j ∧ slotStFin h = idx)
  have heq : S = (Finset.univ : Finset (Fin b0)).image (fun r => slotEnc j idx r) := by
    ext t
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h, hj, hi⟩
      exact ⟨slotR h, by rw [← hj, ← hi, slotEnc_decode h]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨slotEnc_lt j idx r, slotEnc_lt j idx r, slotJ_slotEnc j idx r, slotStFin_slotEnc j idx r⟩
  change S.card = b0
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro r1 r2 h
    have h1 := slotR_slotEnc j idx r1
    have h2 := slotR_slotEnc j idx r2
    have heq' : slotR (slotEnc_lt j idx r1) = slotR (slotEnc_lt j idx r2) := by
      congr 1
    rw [h1, h2] at heq'; exact heq'

private lemma active_count_layer {K N_st b0 : ℕ} (j : Fin K) :
    ((Finset.range (K * (N_st * b0))).filter
      (fun t => ∃ h : t < K * (N_st * b0), slotJ h = j)).card = N_st * b0 := by
  classical
  let S := (Finset.range (K * (N_st * b0))).filter
    (fun t => ∃ h : t < K * (N_st * b0), slotJ h = j)
  have heq : S = ((Finset.univ : Finset (Fin N_st)) ×ˢ (Finset.univ : Finset (Fin b0))).image
      (fun p => slotEnc j p.1 p.2) := by
    ext t
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, and_self, true_and]
    constructor
    · rintro ⟨_, h, hj⟩
      exact ⟨(slotStFin h, slotR h), by rw [← hj, slotEnc_decode h]⟩
    · rintro ⟨⟨idx, r⟩, rfl⟩
      exact ⟨slotEnc_lt j idx r, slotEnc_lt j idx r, slotJ_slotEnc j idx r⟩
  change S.card = N_st * b0
  rw [heq, Finset.card_image_of_injective]
  · simp
  · rintro ⟨i1, r1⟩ ⟨i2, r2⟩ h
    have hi : i1 = i2 := by
      have := slotStFin_slotEnc j i1 r1; have := slotStFin_slotEnc j i2 r2
      have heq' : slotStFin (slotEnc_lt j i1 r1) = slotStFin (slotEnc_lt j i2 r2) := by congr 1
      omega
    have hr : r1 = r2 := by
      have := slotR_slotEnc j i1 r1; have := slotR_slotEnc j i2 r2
      have heq' : slotR (slotEnc_lt j i1 r1) = slotR (slotEnc_lt j i2 r2) := by congr 1
      omega
    exact Prod.ext hi hr

private lemma active_count_goodL {K N_st b0 : ℕ} (goodL : Finset (Fin K)) (idx : Fin N_st) :
    ((Finset.range (K * (N_st * b0))).filter
      (fun t => ∃ h : t < K * (N_st * b0), slotJ h ∈ goodL ∧ slotStFin h = idx)).card =
      goodL.card * b0 := by
  classical
  let S := (Finset.range (K * (N_st * b0))).filter
    (fun t => ∃ h : t < K * (N_st * b0), slotJ h ∈ goodL ∧ slotStFin h = idx)
  have heq : S = goodL.biUnion (fun j => (Finset.range (K * (N_st * b0))).filter
      (fun t => ∃ h : t < K * (N_st * b0), slotJ h = j ∧ slotStFin h = idx)) := by
    ext t; simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨ht, h, hj, hi⟩; exact ⟨slotJ h, hj, ht, h, rfl, hi⟩
    · rintro ⟨j, hj, ht, h, rfl, hi⟩; exact ⟨ht, h, hj, hi⟩
  change S.card = goodL.card * b0
  rw [heq, Finset.card_biUnion]
  · simp [active_count_step]
  · intro j1 _ j2 _ hne
    rw [Finset.disjoint_left]; intro t ht1 ht2
    obtain ⟨_, _, hj1, _⟩ := Finset.mem_filter.1 ht1
    obtain ⟨_, _, hj2, _⟩ := Finset.mem_filter.1 ht2
    exact hne (hj1.symm.trans hj2)

set_option maxHeartbeats 2400000 in
/-- Core theorem: builds `(Bu', P', stepArcs)` on `[0, rE / 2)` via sequential pessimistic
estimators with all degree, layer-disjointness, pairwise, and subset-`T` properties. -/
theorem build_prefix_bu_pool {ε d ν : ℝ} {L m ℓ0 rE b0 : ℕ}
    (hL : 0 < L) (hd0 : 0 < d) (hd1 : d < 1)
    (hε_d2 : ε ≤ d ^ 2 / 1000000) (hm_pos : 0 < m)
    (D Be Bq : Finset (V × V)) (hD_loop : IsLooplessDigraph D)
    (V0 : Finset V) (Vc : Fin L → Finset V) (R : Finset (Fin L × Fin L))
    (U : IsUniversalWalk hL R (ν / 2) ℓ0)
    (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ c : Fin L, Disjoint V0 (Vc c))
    (hR_reg : ∀ p ∈ R, IsEpsRegular ε D (Vc p.1) (Vc p.2) ∧ d ≤ pairDensity D (Vc p.1) (Vc p.2))
    (hBe_V0 : ∀ a ∈ Be, a.1 ∈ V0 ∨ a.2 ∈ V0)
    (hrE_ge : 2000 ≤ rE) (hb0_pos : 0 < b0) (hN_st_pos : 0 < Fintype.card (StepIdx U.len))
    (E Q : Fin rE → Finset (V × V))
    (hEQ_iso : ∀ (j : Fin rE) (c : Fin L), (d / 2) * (m : ℝ) ≤ ((eqIsoSet Vc E Q j c).card : ℝ))
    (hbad_all : ∀ v : V, v ∉ V0 →
      (badPrefixCount E Q Finset.univ v : ℝ) ≤ (325 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ) + 4)
    (hBq_deg : ∀ v : V, v ∉ V0 →
      (dOut Bq v : ℝ) + ((rE / 1000 : ℕ) : ℝ) ≤ (d ^ 3 / 10000000 : ℝ) * (m : ℝ))
    (hForb_small : (1502 : ℝ) * ((Fintype.card (StepIdx U.len) * b0 : ℕ) : ℝ) ≤
      (5 / 10000000 : ℝ) * d ^ 2 * (m : ℝ))
    (hMpair_bound : (1 : ℝ) ≤ (1 / (10 : ℝ) ^ 8) * d ^ 5 * (b0 : ℝ))
    (hUp_rate : ((Fintype.card (StepIdx U.len) * b0 : ℕ) : ℝ) * (128 : ℝ) / (d ^ 3 * (m : ℝ)) ≤
      1 / 1000)
    (hpot_pair_lo : ((Fintype.card (StepIdx U.len) * (rE / 2) * (rE / 2) : ℕ) : ℝ) *
      Real.exp (-(5 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ)) < 1 / 4)
    (hpot_pair_up : ((Fintype.card (StepIdx U.len) * (rE / 2) * (rE / 2) : ℕ) : ℝ) *
      Real.exp (-(2 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ)) < 1 / 4)
    (hpot_T : ((Fintype.card (StepIdx U.len) * 2 ^ (rE / 2) * (rE / 2) : ℕ) : ℝ) *
      Real.exp (-(1 / (10 : ℝ) ^ 10) * d ^ 3 * ((rE / 2 : ℕ) : ℝ) * (b0 : ℝ)) < 1 / 4) :
    ∃ (Bu' : Finset (V × V)) (P' : Fin L → Fin ((rE / 2) * b0) → Finset (V × V))
      (stepArcs : (i : Fin L) → Fin (U.len i) → Fin (rE / 2) → Finset (V × V)),
      Bu' ⊆ D ∧ Disjoint Be Bu' ∧ Disjoint Bq Bu' ∧
      (∀ a ∈ Bu', a.1 ∉ V0 ∧ a.2 ∉ V0) ∧
      (∀ (i1 i2 : Fin L) (s1 s2 : Fin ((rE / 2) * b0)), (i1, s1) ≠ (i2, s2) →
        Disjoint (P' i1 s1) (P' i2 s2)) ∧
      Bu' = Finset.univ.biUnion (fun i : Fin L => Finset.univ.biUnion (P' i)) ∧
      (∀ (i : Fin L) (s : Fin ((rE / 2) * b0)), IsChordSeqCopyV2 hL V0 Vc U i (P' i s)) ∧
      (∀ v : V, dOut Bu' v + dIn Bu' v ≤ rE / 1000) ∧
      (∀ (j : Fin rE) (v : V), dOut (layerBuPrefix b0 P' j) v + dIn (layerBuPrefix b0 P' j) v ≤ 1) ∧
      (∀ (j : Fin rE) (v : V),
        0 < dOut (layerBuPrefix b0 P' j) v ∨ 0 < dIn (layerBuPrefix b0 P' j) v →
          dOut (E j ∪ Q j) v = 0 ∧ dIn (E j ∪ Q j) v = 0) ∧
      (∀ j : Fin rE, (layerBuPrefix b0 P' j).card ≤ Fintype.card (StepIdx U.len) * b0) ∧
      (∀ i st j, (stepArcs i st j).card = b0) ∧
      (∀ i st j a, a ∈ stepArcs i st j →
        a.1 ∈ Vc (cycPred hL (U.seq i ⟨st.1, Nat.lt_succ_of_lt st.2⟩)) ∧
        a.2 ∈ Vc (U.seq i ⟨st.1 + 1, Nat.succ_lt_succ st.2⟩)) ∧
      (∀ (i1 i2 : Fin L) (st1 : Fin (U.len i1)) (st2 : Fin (U.len i2)) (j1 j2 : Fin (rE / 2)),
        (⟨i1, st1, j1⟩ : (i : Fin L) × Fin (U.len i) × Fin (rE / 2)) ≠ ⟨i2, st2, j2⟩ →
          Disjoint (stepArcs i1 st1 j1) (stepArcs i2 st2 j2)) ∧
      (∀ j : Fin (rE / 2),
        Finset.univ.biUnion (fun i : Fin L => Finset.univ.biUnion (fun st : Fin (U.len i) =>
          stepArcs i st j)) = layerBuPrefix b0 P' (toFull j)) ∧
      (Finset.univ.biUnion (fun j : Fin (rE / 2) => layerBuPrefix b0 P' (toFull j)) = Bu') ∧
      (∀ (i : Fin L) (st : Fin (U.len i)) (j0 j' : Fin (rE / 2)), j0 ≠ j' →
        let ca := cycPred hL (U.seq i ⟨st.1, Nat.lt_succ_of_lt st.2⟩)
        let cb := U.seq i ⟨st.1 + 1, Nat.succ_lt_succ st.2⟩
        let U0 := eqBuIsoSet Vc E Q b0 P' (toFull j0) ca
        let W0 := eqBuIsoSet Vc E Q b0 P' (toFull j0) cb
        let U' := eqIsoSet Vc E Q (toFull j') ca
        let W' := eqIsoSet Vc E Q (toFull j') cb
        (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((U0 ∩ U').card : ℝ) →
        (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((W0 ∩ W').card : ℝ) →
        (1 / (10 : ℝ) ^ 8) * d ^ 5 * (b0 : ℝ) ≤
          (((stepArcs i st j').filter (fun e => e.1 ∈ U0 ∧ e.2 ∈ W0)).card : ℝ)) ∧
      (∀ (i : Fin L) (st : Fin (U.len i)) (T : Finset (Fin (rE / 2))) (j0 : Fin (rE / 2)),
        j0 ∈ T →
        (335 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ) < (T.card : ℝ) →
        (T.card : ℝ) ≤ (66 / 100 : ℝ) * ((rE / 2 : ℕ) : ℝ) →
        let ca := cycPred hL (U.seq i ⟨st.1, Nat.lt_succ_of_lt st.2⟩)
        let Ustar := (eqIsoSet Vc E Q (toFull j0) ca).filter (fun u =>
          2 * (badPrefixCount E Q T u : ℝ) ≤
            (T.card : ℝ) - (332 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ))
        (5 / 10000 : ℝ) * d * (m : ℝ) ≤ (Ustar.card : ℝ) →
        (1 / (10 : ℝ) ^ 10) * d ^ 7 * ((rE / 2 : ℕ) : ℝ) * (b0 : ℝ) ≤
          ∑ j' ∈ (Finset.univ \ T), (((stepArcs i st j').filter (fun e => e.1 ∈ Ustar)).card : ℝ)) ∧
      (∀ (i : Fin L) (st : Fin (U.len i)) (T : Finset (Fin (rE / 2))) (j0 : Fin (rE / 2)),
        j0 ∈ T →
        (335 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ) < (T.card : ℝ) →
        (T.card : ℝ) ≤ (66 / 100 : ℝ) * ((rE / 2 : ℕ) : ℝ) →
        let cb := U.seq i ⟨st.1 + 1, Nat.succ_lt_succ st.2⟩
        let Wstar := (eqIsoSet Vc E Q (toFull j0) cb).filter (fun w =>
          2 * (badPrefixCount E Q T w : ℝ) ≤
            (T.card : ℝ) - (332 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ))
        (5 / 10000 : ℝ) * d * (m : ℝ) ≤ (Wstar.card : ℝ) →
        (1 / (10 : ℝ) ^ 10) * d ^ 7 * ((rE / 2 : ℕ) : ℝ) * (b0 : ℝ) ≤
          ∑ j' ∈ (Finset.univ \ T), (((stepArcs i st j').filter (fun e => e.2 ∈ Wstar)).card : ℝ)) := by
  classical
  let K := rE / 2
  have hK_ge : 1000 ≤ K := by omega
  let N_st := Fintype.card (StepIdx U.len)
  let eSt : Fin N_st ≃ StepIdx U.len := (Fintype.equivFin (StepIdx U.len)).symm
  have hstepCa_symm : ∀ (i : Fin L) (st : Fin (U.len i)),
      stepCa hL U.len U.seq (eSt (eSt.symm ⟨i, st⟩)) = cycPred hL (U.seq i ⟨st.1, Nat.lt_succ_of_lt st.2⟩) := by
    intro i st; rw [eSt.apply_symm_apply]; rfl
  have hstepCb_symm : ∀ (i : Fin L) (st : Fin (U.len i)),
      stepCb U.len U.seq (eSt (eSt.symm ⟨i, st⟩)) = U.seq i ⟨st.1 + 1, Nat.succ_lt_succ st.2⟩ := by
    intro i st; rw [eSt.apply_symm_apply]; rfl
  let Ttot := K * (N_st * b0)
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  have hε_d4 : ε ≤ d / 4 := by nlinarith only [hε_d2, hd0, hd1]
  let hMpair_nat : ℕ := Nat.floor ((2 / (10 : ℝ) ^ 8) * d ^ 5 * (b0 : ℝ)) + 1
  -- Helper: `avail` lower bound and subset-pair lower bound
  have hstep_R : ∀ idx : Fin N_st,
      (stepCa hL U.len U.seq (eSt idx), stepCb U.len U.seq (eSt idx)) ∈ R :=
    fun idx => (U.chord (eSt idx).1).edges (eSt idx).2
  have hforb_le : ∀ t ≤ Ttot, ∀ s,
      PrefixInv (b0 := b0) hL U.len U.seq eSt D Be Bq V0 Vc E Q t s → ∀ j : Fin K,
      ((forbDeg rE s ∪ forbLay s j).card : ℝ) ≤ (5 / 10000000 : ℝ) * d ^ 2 * (m : ℝ) :=
    fun t ht s hinv j => le_trans (forb_card_le hL U.len U.seq eSt D Be Bq V0 Vc E Q hrE_ge t ht s hinv j) hForb_small
  have hBad_deg_all : ∀ t ≤ Ttot, ∀ s,
      PrefixInv (b0 := b0) hL U.len U.seq eSt D Be Bq V0 Vc E Q t s →
      ∀ v : V, v ∉ V0 → (dOut (Bq ∪ s.bu) v : ℝ) ≤ (d ^ 3 / 10000000 : ℝ) * (m : ℝ) := by
    intro t _ s hinv v hv
    have hout : dOut (Bq ∪ s.bu) v ≤ dOut Bq v + dOut s.bu v := by
      unfold dOut; rw [Finset.filter_union]; exact Finset.card_union_le _ _
    have hbu : dOut s.bu v ≤ rE / 1000 := le_trans (Nat.le_add_right _ _) (hinv.hbu_deg v)
    have hle : (dOut (Bq ∪ s.bu) v : ℝ) ≤ (dOut Bq v : ℝ) + ((rE / 1000 : ℕ) : ℝ) := by
      exact_mod_cast le_trans hout (Nat.add_le_add_left hbu _)
    exact le_trans hle (hBq_deg v hv)
  have havail_ge : ∀ t (ht : t < Ttot) s,
      PrefixInv (b0 := b0) hL U.len U.seq eSt D Be Bq V0 Vc E Q t s →
      (d ^ 3 / 32) * (m : ℝ) ^ 2 ≤
        ((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).card : ℝ) := by
    intro t ht s hinv
    let j := slotJ ht
    let idx := slotStFin ht
    let ca := stepCa hL U.len U.seq (eSt idx)
    let cb := stepCb U.len U.seq (eSt idx)
    let forb := forbDeg rE s ∪ forbLay s j
    let X := eqIsoSet Vc E Q (toFull j) ca \ forb
    let Y := eqIsoSet Vc E Q (toFull j) cb \ forb
    have hf := hforb_le t (le_of_lt ht) s hinv j
    have hX_ge : (d / 4) * (m : ℝ) ≤ (X.card : ℝ) := by
      have h1 : (eqIsoSet Vc E Q (toFull j) ca).card ≤ X.card + forb.card :=
        card_le_sdiff_add_card _ _
      have h1r : ((eqIsoSet Vc E Q (toFull j) ca).card : ℝ) ≤ (X.card : ℝ) + (forb.card : ℝ) := by
        exact_mod_cast h1
      have h2 := hEQ_iso (toFull j) ca
      nlinarith only [h1r, h2, hf, hd0, hd1, hm_r]
    have hY_ge : (d / 4) * (m : ℝ) ≤ (Y.card : ℝ) := by
      have h1 : (eqIsoSet Vc E Q (toFull j) cb).card ≤ Y.card + forb.card :=
        card_le_sdiff_add_card _ _
      have h1r : ((eqIsoSet Vc E Q (toFull j) cb).card : ℝ) ≤ (Y.card : ℝ) + (forb.card : ℝ) := by
        exact_mod_cast h1
      have h2 := hEQ_iso (toFull j) cb
      nlinarith only [h1r, h2, hf, hd0, hd1, hm_r]
    have hX_pos : 0 < X.card := (Nat.cast_pos (α := ℝ)).1 (by nlinarith only [hX_ge, hd0, hm_r])
    have hY_pos : 0 < Y.card := (Nat.cast_pos (α := ℝ)).1 (by nlinarith only [hY_ge, hd0, hm_r])
    have hX_eps : ε * (m : ℝ) ≤ (X.card : ℝ) := by nlinarith only [hX_ge, hε_d4, hm_r]
    have hY_eps : ε * (m : ℝ) ≤ (Y.card : ℝ) := by nlinarith only [hY_ge, hε_d4, hm_r]
    have hBad : ∀ u ∈ X, (dOut (Bq ∪ s.bu) u : ℝ) ≤ (d / 4) * (Y.card : ℝ) := by
      intro u hu
      have huV0 : u ∉ V0 := fun h0 =>
        Finset.disjoint_left.1 (hV0_disj ca) h0 (Finset.mem_filter.1 (Finset.mem_sdiff.1 hu).1).1
      have h1 := hBad_deg_all t (le_of_lt ht) s hinv u huV0
      have hd2 : d ^ 3 ≤ d ^ 2 := by nlinarith only [hd0, hd1]
      nlinarith only [h1, hY_ge, hd0, hd1, hd2, hm_r]
    have hreg := hR_reg _ (hstep_R idx)
    have hfilt := prefixAvail_filter_pair_ge hL hd0 hε_d4 hm_pos U.len U.seq eSt D Be Bq V0 Vc
      hVc_card hV0_disj hBe_V0 E Q t ht s hreg.1 hreg.2 X Y (Finset.Subset.refl _) (Finset.Subset.refl _)
      hX_pos hY_pos hX_eps hY_eps hBad
    have hsub : ((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter
        (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card ≤
        (prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).card :=
      Finset.card_filter_le _ _
    have hsub_r : (((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter
        (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card : ℝ) ≤
        ((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).card : ℝ) := by
      exact_mod_cast hsub
    have hprod : (d ^ 3 / 32) * (m : ℝ) ^ 2 ≤ (d / 2) * (X.card : ℝ) * (Y.card : ℝ) := by
      have h1 := mul_le_mul hX_ge hY_ge (by positivity) (by positivity)
      nlinarith only [h1, hd0]
    linarith only [hprod, hfilt, hsub_r]
  -- Event index sets
  let I_pair_lo : Finset (Fin N_st × Fin K × Fin K) :=
    Finset.univ.filter (fun q => q.2.1 ≠ q.2.2)
  let I_T_base : Finset (Fin N_st × Finset (Fin K) × Fin K) :=
    Finset.univ.filter (fun q =>
      q.2.2 ∈ q.2.1 ∧
      (335 / 1000 : ℝ) * (K : ℝ) < (q.2.1.card : ℝ) ∧
      (q.2.1.card : ℝ) ≤ (66 / 100 : ℝ) * (K : ℝ))
  let I_low := I_pair_lo.disjSum (I_T_base.disjSum I_T_base)
  let I_up : Finset (Fin N_st × Fin K × Fin K) :=
    Finset.univ.filter (fun q => q.2.2.1 < q.2.1.1)
  -- Helper sets for T_out / T_in
  let UstarOf (idx : Fin N_st) (T_sub : Finset (Fin K)) (j0 : Fin K) : Finset V :=
    (eqIsoSet Vc E Q (toFull j0) (stepCa hL U.len U.seq (eSt idx))).filter (fun u =>
      2 * (badPrefixCount E Q T_sub u : ℝ) ≤ (T_sub.card : ℝ) - (332 / 1000 : ℝ) * (K : ℝ))
  let WstarOf (idx : Fin N_st) (T_sub : Finset (Fin K)) (j0 : Fin K) : Finset V :=
    (eqIsoSet Vc E Q (toFull j0) (stepCb U.len U.seq (eSt idx))).filter (fun w =>
      2 * (badPrefixCount E Q T_sub w : ℝ) ≤ (T_sub.card : ℝ) - (332 / 1000 : ℝ) * (K : ℝ))
  let goodL_out (idx : Fin N_st) (T_sub : Finset (Fin K)) (j0 : Fin K) : Finset (Fin K) :=
    (Finset.univ \ T_sub).filter (fun j' : Fin K =>
      (5 / 1000 : ℝ) * ((UstarOf idx T_sub j0).card : ℝ) ≤
        (((UstarOf idx T_sub j0) ∩ eqIsoSet Vc E Q (toFull j') (stepCa hL U.len U.seq (eSt idx))).card : ℝ))
  let goodL_in (idx : Fin N_st) (T_sub : Finset (Fin K)) (j0 : Fin K) : Finset (Fin K) :=
    (Finset.univ \ T_sub).filter (fun j' : Fin K =>
      (5 / 1000 : ℝ) * ((WstarOf idx T_sub j0).card : ℝ) ≤
        (((WstarOf idx T_sub j0) ∩ eqIsoSet Vc E Q (toFull j') (stepCb U.len U.seq (eSt idx))).card : ℝ))
  -- Lower-tail event specs
  let actL : (Fin N_st × Fin K × Fin K) ⊕ ((Fin N_st × Finset (Fin K) × Fin K) ⊕ (Fin N_st × Finset (Fin K) × Fin K)) → ℕ → Prop
    | Sum.inl (idx, _, j'), t => ∃ h : t < Ttot, slotJ h = j' ∧ slotStFin h = idx
    | Sum.inr (Sum.inl (idx, T_sub, j0)), t =>
        ∃ h : t < Ttot, slotJ h ∈ goodL_out idx T_sub j0 ∧ slotStFin h = idx
    | Sum.inr (Sum.inr (idx, T_sub, j0)), t =>
        ∃ h : t < Ttot, slotJ h ∈ goodL_in idx T_sub j0 ∧ slotStFin h = idx
  let hitL : (Fin N_st × Fin K × Fin K) ⊕ ((Fin N_st × Finset (Fin K) × Fin K) ⊕ (Fin N_st × Finset (Fin K) × Fin K)) →
      ℕ → PrefixState V K N_st → V × V → Prop
    | Sum.inl (idx, j0, j'), _, s, a =>
        let ca := stepCa hL U.len U.seq (eSt idx)
        let cb := stepCb U.len U.seq (eSt idx)
        let U' := eqIsoSet Vc E Q (toFull j') ca
        let W' := eqIsoSet Vc E Q (toFull j') cb
        if j0.1 < j'.1 then
          let U0 := (Vc ca).filter (fun w =>
            dOut (E (toFull j0) ∪ Q (toFull j0) ∪ s.layer j0) w = 0 ∧
            dIn (E (toFull j0) ∪ Q (toFull j0) ∪ s.layer j0) w = 0)
          let W0 := (Vc cb).filter (fun w =>
            dOut (E (toFull j0) ∪ Q (toFull j0) ∪ s.layer j0) w = 0 ∧
            dIn (E (toFull j0) ∪ Q (toFull j0) ∪ s.layer j0) w = 0)
          ((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((U0 ∩ U').card : ℝ) ∧
           (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((W0 ∩ W').card : ℝ)) →
            a.1 ∈ U0 ∧ a.2 ∈ W0
        else
          let A0 := eqIsoSet Vc E Q (toFull j0) ca
          let B0 := eqIsoSet Vc E Q (toFull j0) cb
          ((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((A0 ∩ U').card : ℝ) ∧
           (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((B0 ∩ W').card : ℝ)) →
            a.1 ∈ A0 ∧ a.2 ∈ B0
    | Sum.inr (Sum.inl (idx, T_sub, j0)), _, _, a =>
        (5 / 10000 : ℝ) * d * (m : ℝ) ≤ ((UstarOf idx T_sub j0).card : ℝ) →
          a.1 ∈ UstarOf idx T_sub j0
    | Sum.inr (Sum.inr (idx, T_sub, j0)), _, _, a =>
        (5 / 10000 : ℝ) * d * (m : ℝ) ≤ ((WstarOf idx T_sub j0).card : ℝ) →
          a.2 ∈ WstarOf idx T_sub j0
  let reqL : (Fin N_st × Fin K × Fin K) ⊕ ((Fin N_st × Finset (Fin K) × Fin K) ⊕ (Fin N_st × Finset (Fin K) × Fin K)) → ℝ
    | Sum.inl (_, j0, j') =>
        if j0.1 < j'.1 then (1 / (10 : ℝ) ^ 8) * d ^ 5 * (b0 : ℝ)
        else (21 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ)
    | Sum.inr (Sum.inl _) => (1 / (10 : ℝ) ^ 10) * d ^ 7 * (K : ℝ) * (b0 : ℝ)
    | Sum.inr (Sum.inr _) => (1 / (10 : ℝ) ^ 10) * d ^ 7 * (K : ℝ) * (b0 : ℝ)
  let pL : (Fin N_st × Fin K × Fin K) ⊕ ((Fin N_st × Finset (Fin K) × Fin K) ⊕ (Fin N_st × Finset (Fin K) × Fin K)) → ℝ
    | Sum.inl _ => (4 / (10 : ℝ) ^ 8) * d ^ 5
    | Sum.inr (Sum.inl _) => (1 / (10 : ℝ) ^ 7) * d ^ 3
    | Sum.inr (Sum.inr _) => (1 / (10 : ℝ) ^ 7) * d ^ 3
  -- Upper-tail event specs
  let actU : (Fin N_st × Fin K × Fin K) → ℕ → Prop :=
    fun (_, j0, _) t => ∃ h : t < Ttot, slotJ h = j0
  let hitU : (Fin N_st × Fin K × Fin K) → ℕ → PrefixState V K N_st → V × V → Prop :=
    fun (idx, j0, j') _ s a =>
      let A0 := eqIsoSet Vc E Q (toFull j0) (stepCa hL U.len U.seq (eSt idx))
      let B0 := eqIsoSet Vc E Q (toFull j0) (stepCb U.len U.seq (eSt idx))
      let S_all := (s.step idx j').filter (fun e => e.1 ∈ A0 ∧ e.2 ∈ B0)
      let S_sub := canonSubset S_all hMpair_nat
      let V_sub := S_sub.image Prod.fst ∪ S_sub.image Prod.snd
      a.1 ∈ V_sub ∨ a.2 ∈ V_sub
  let reqU : (Fin N_st × Fin K × Fin K) → ℝ := fun _ => (hMpair_nat : ℝ) / 4
  let pU : (Fin N_st × Fin K × Fin K) → ℝ :=
    fun _ => (128 : ℝ) * (hMpair_nat : ℝ) / (d ^ 3 * (m : ℝ))
  -- Verify hypotheses of `exists_good_seq_choices`
  have hlog2 := log_two_bounds
  have hpL_bounds : ∀ q ∈ I_low, 0 ≤ pL q ∧ pL q ≤ 1 := by
    intro q _
    rcases q with ⟨_, _, _⟩ | (⟨_, _, _⟩ | ⟨_, _, _⟩)
    · dsimp only [pL]; constructor <;> [positivity; nlinarith only [pow_le_one₀ hd0.le hd1.le (n := 5)]]
    · dsimp only [pL]; constructor <;> [positivity; nlinarith only [pow_le_one₀ hd0.le hd1.le (n := 3)]]
    · dsimp only [pL]; constructor <;> [positivity; nlinarith only [pow_le_one₀ hd0.le hd1.le (n := 3)]]
  have hpU_nonneg : ∀ q ∈ I_up, 0 ≤ pU q := fun _ _ => by dsimp only [pU]; positivity
  have hhitL_ge : ∀ q ∈ I_low, ∀ t (ht : t < Ttot) s,
      PrefixInv (b0 := b0) hL U.len U.seq eSt D Be Bq V0 Vc E Q t s → actL q t →
      pL q * ((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).card : ℝ) ≤
        (((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter (hitL q t s)).card : ℝ) := by
    intro q _ t ht s hinv hact
    have hA_le := prefixAvail_card_le_msq (b0 := b0) hL U.len U.seq eSt D Be Bq Vc hVc_card E Q t ht s
    have hf := hforb_le t (le_of_lt ht) s hinv (slotJ ht)
    rcases q with ⟨idx, j0, j'⟩ | (⟨idx, T_sub, j0⟩ | ⟨idx, T_sub, j0⟩)
    · -- I_pair_lo
      rcases hact with ⟨_, hj', hidx⟩
      subst hj'; subst hidx
      let ca := stepCa hL U.len U.seq (eSt (slotStFin ht))
      let cb := stepCb U.len U.seq (eSt (slotStFin ht))
      let U' := eqIsoSet Vc E Q (toFull (slotJ ht)) ca
      let W' := eqIsoSet Vc E Q (toFull (slotJ ht)) cb
      let forb := forbDeg rE s ∪ forbLay s (slotJ ht)
      have hpair_core : ∀ (S1 S2 : Finset V),
          S1 ⊆ Vc ca → S2 ⊆ Vc cb →
          (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((S1 ∩ U').card : ℝ) →
          (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((S2 ∩ W').card : ℝ) →
          (4 / (10 : ℝ) ^ 8) * d ^ 5 *
              ((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).card : ℝ) ≤
            (((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter
              (fun a => a.1 ∈ S1 ∧ a.2 ∈ S2)).card : ℝ) := by
        intro S1 S2 _ _ hU_big hW_big
        let X := (S1 ∩ U') \ forb
        let Y := (S2 ∩ W') \ forb
        have hX_ge : (4 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ (X.card : ℝ) := by
          have h1 : (S1 ∩ U').card ≤ X.card + forb.card := card_le_sdiff_add_card _ _
          have h1r : ((S1 ∩ U').card : ℝ) ≤ (X.card : ℝ) + (forb.card : ℝ) := by exact_mod_cast h1
          nlinarith only [h1r, hU_big, hf, hd0, hm_r]
        have hY_ge : (4 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ (Y.card : ℝ) := by
          have h1 : (S2 ∩ W').card ≤ Y.card + forb.card := card_le_sdiff_add_card _ _
          have h1r : ((S2 ∩ W').card : ℝ) ≤ (Y.card : ℝ) + (forb.card : ℝ) := by exact_mod_cast h1
          nlinarith only [h1r, hW_big, hf, hd0, hm_r]
        have hX_pos : 0 < X.card := (Nat.cast_pos (α := ℝ)).1 (by nlinarith only [hX_ge, pow_pos hd0 2, hm_r])
        have hY_pos : 0 < Y.card := (Nat.cast_pos (α := ℝ)).1 (by nlinarith only [hY_ge, pow_pos hd0 2, hm_r])
        have hX_eps : ε * (m : ℝ) ≤ (X.card : ℝ) := by nlinarith only [hX_ge, hε_d2, pow_pos hd0 2, hm_r]
        have hY_eps : ε * (m : ℝ) ≤ (Y.card : ℝ) := by nlinarith only [hY_ge, hε_d2, pow_pos hd0 2, hm_r]
        have hBad : ∀ u ∈ X, (dOut (Bq ∪ s.bu) u : ℝ) ≤ (d / 4) * (Y.card : ℝ) := by
          intro u hu
          have huV0 : u ∉ V0 := fun h0 =>
            Finset.disjoint_left.1 (hV0_disj ca) h0
              (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_sdiff.1 hu).1).2).1
          have h1 := hBad_deg_all t (le_of_lt ht) s hinv u huV0
          nlinarith only [h1, hY_ge, hd0, hm_r]
        have hX_sub : X ⊆ U' \ forb := Finset.sdiff_subset_sdiff Finset.inter_subset_right (Finset.Subset.refl _)
        have hY_sub : Y ⊆ W' \ forb := Finset.sdiff_subset_sdiff Finset.inter_subset_right (Finset.Subset.refl _)
        have hreg := hR_reg _ (hstep_R (slotStFin ht))
        have hfilt := prefixAvail_filter_pair_ge hL hd0 hε_d4 hm_pos U.len U.seq eSt D Be Bq V0 Vc
          hVc_card hV0_disj hBe_V0 E Q t ht s hreg.1 hreg.2 X Y hX_sub hY_sub
          hX_pos hY_pos hX_eps hY_eps hBad
        have hsub : (prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter
            (fun a => a.1 ∈ X ∧ a.2 ∈ Y) ⊆
            (prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter
            (fun a => a.1 ∈ S1 ∧ a.2 ∈ S2) :=
          fun a ha => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).1,
            ⟨(Finset.mem_inter.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 ha).2.1).1).1,
             (Finset.mem_inter.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 ha).2.2).1).1⟩⟩
        have hsub_r : (((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter
            (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card : ℝ) ≤
            (((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter
            (fun a => a.1 ∈ S1 ∧ a.2 ∈ S2)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        have hprod : (8 / (10 : ℝ) ^ 8) * d ^ 5 * (m : ℝ) ^ 2 ≤ (d / 2) * (X.card : ℝ) * (Y.card : ℝ) := by
          have h1 := mul_le_mul hX_ge hY_ge (by positivity) (by positivity)
          nlinarith only [h1, hd0]
        have hd5 : (0 : ℝ) ≤ (4 / (10 : ℝ) ^ 8) * d ^ 5 := by positivity
        nlinarith only [hA_le, hprod, hfilt, hsub_r, hd5, hm_r]
      dsimp only [pL, hitL]
      split_ifs with hlt
      · let U0 := (Vc ca).filter (fun w =>
          dOut (E (toFull j0) ∪ Q (toFull j0) ∪ s.layer j0) w = 0 ∧
          dIn (E (toFull j0) ∪ Q (toFull j0) ∪ s.layer j0) w = 0)
        let W0 := (Vc cb).filter (fun w =>
          dOut (E (toFull j0) ∪ Q (toFull j0) ∪ s.layer j0) w = 0 ∧
          dIn (E (toFull j0) ∪ Q (toFull j0) ∪ s.layer j0) w = 0)
        by_cases hcond : (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((U0 ∩ U').card : ℝ) ∧
            (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((W0 ∩ W').card : ℝ)
        · have h1 := hpair_core U0 W0 (Finset.filter_subset _ _) (Finset.filter_subset _ _) hcond.1 hcond.2
          have hsub : (prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter
              (fun a => a.1 ∈ U0 ∧ a.2 ∈ W0) ⊆
              (prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter
              (fun a => ((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((U0 ∩ U').card : ℝ) ∧
                (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((W0 ∩ W').card : ℝ)) → a.1 ∈ U0 ∧ a.2 ∈ W0) :=
            fun a ha => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).1, fun _ => (Finset.mem_filter.1 ha).2⟩
          exact le_trans h1 (Nat.cast_le.2 (Finset.card_le_card hsub))
        · have htrue : (prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter
              (fun a => ((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((U0 ∩ U').card : ℝ) ∧
                (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((W0 ∩ W').card : ℝ)) → a.1 ∈ U0 ∧ a.2 ∈ W0) =
              prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s :=
            Finset.filter_true_of_mem fun _ _ hc => absurd hc hcond
          rw [htrue]
          have hle1 : (4 / (10 : ℝ) ^ 8) * d ^ 5 ≤ 1 := by nlinarith only [pow_le_one₀ hd0.le hd1.le (n := 5)]
          nlinarith only [hle1, Nat.cast_nonneg (α := ℝ) (prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).card]
      · let A0 := eqIsoSet Vc E Q (toFull j0) ca
        let B0 := eqIsoSet Vc E Q (toFull j0) cb
        by_cases hcond : (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((A0 ∩ U').card : ℝ) ∧
            (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((B0 ∩ W').card : ℝ)
        · have h1 := hpair_core A0 B0 (Finset.filter_subset _ _) (Finset.filter_subset _ _) hcond.1 hcond.2
          have hsub : (prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter
              (fun a => a.1 ∈ A0 ∧ a.2 ∈ B0) ⊆
              (prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter
              (fun a => ((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((A0 ∩ U').card : ℝ) ∧
                (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((B0 ∩ W').card : ℝ)) → a.1 ∈ A0 ∧ a.2 ∈ B0) :=
            fun a ha => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).1, fun _ => (Finset.mem_filter.1 ha).2⟩
          exact le_trans h1 (Nat.cast_le.2 (Finset.card_le_card hsub))
        · have htrue : (prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter
              (fun a => ((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((A0 ∩ U').card : ℝ) ∧
                (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((B0 ∩ W').card : ℝ)) → a.1 ∈ A0 ∧ a.2 ∈ B0) =
              prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s :=
            Finset.filter_true_of_mem fun _ _ hc => absurd hc hcond
          rw [htrue]
          have hle1 : (4 / (10 : ℝ) ^ 8) * d ^ 5 ≤ 1 := by nlinarith only [pow_le_one₀ hd0.le hd1.le (n := 5)]
          nlinarith only [hle1, Nat.cast_nonneg (α := ℝ) (prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).card]
    · -- I_T_out
      rcases hact with ⟨ht', hj_good, hidx⟩
      subst hidx
      dsimp only [pL, hitL]
      rw [Finset.filter_congr_decidable]
      let Ustar := UstarOf (slotStFin ht') T_sub j0
      by_cases hcond : (5 / 10000 : ℝ) * d * (m : ℝ) ≤ (Ustar.card : ℝ)
      · let ca := stepCa hL U.len U.seq (eSt (slotStFin ht))
        let cb := stepCb U.len U.seq (eSt (slotStFin ht))
        let U' := eqIsoSet Vc E Q (toFull (slotJ ht)) ca
        let W' := eqIsoSet Vc E Q (toFull (slotJ ht)) cb
        let forb := forbDeg rE s ∪ forbLay s (slotJ ht)
        let X := (Ustar ∩ U') \ forb
        let Y := W' \ forb
        have hgood_mem := (Finset.mem_filter.1 hj_good).2
        have hX_ge : (2 / 1000000 : ℝ) * d * (m : ℝ) ≤ (X.card : ℝ) := by
          have h1 : (Ustar ∩ U').card ≤ X.card + forb.card := card_le_sdiff_add_card _ _
          have h1r : ((Ustar ∩ U').card : ℝ) ≤ (X.card : ℝ) + (forb.card : ℝ) := by exact_mod_cast h1
          have hd2 : d ^ 2 ≤ d := by nlinarith only [hd0, hd1]
          nlinarith only [h1r, hgood_mem, hcond, hf, hd0, hd2, hm_r]
        have hY_ge : (d / 4) * (m : ℝ) ≤ (Y.card : ℝ) := by
          have h1 : W'.card ≤ Y.card + forb.card := card_le_sdiff_add_card _ _
          have h1r : (W'.card : ℝ) ≤ (Y.card : ℝ) + (forb.card : ℝ) := by exact_mod_cast h1
          have h2 := hEQ_iso (toFull (slotJ ht)) cb
          nlinarith only [h1r, h2, hf, hd0, hd1, hm_r]
        have hX_pos : 0 < X.card := (Nat.cast_pos (α := ℝ)).1 (by nlinarith only [hX_ge, hd0, hm_r])
        have hY_pos : 0 < Y.card := (Nat.cast_pos (α := ℝ)).1 (by nlinarith only [hY_ge, hd0, hm_r])
        have hX_eps : ε * (m : ℝ) ≤ (X.card : ℝ) := by
          have hd2 : d ^ 2 ≤ d := by nlinarith only [hd0, hd1]
          nlinarith only [hX_ge, hε_d2, hd2, hm_r]
        have hY_eps : ε * (m : ℝ) ≤ (Y.card : ℝ) := by nlinarith only [hY_ge, hε_d4, hm_r]
        have hBad : ∀ u ∈ X, (dOut (Bq ∪ s.bu) u : ℝ) ≤ (d / 4) * (Y.card : ℝ) := by
          intro u hu
          have huV0 : u ∉ V0 := fun h0 =>
            Finset.disjoint_left.1 (hV0_disj ca) h0
              (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_sdiff.1 hu).1).2).1
          have h1 := hBad_deg_all t (le_of_lt ht) s hinv u huV0
          have hd2 : d ^ 3 ≤ d ^ 2 := by nlinarith only [hd0, hd1]
          nlinarith only [h1, hY_ge, hd0, hd2, hm_r]
        have hX_sub : X ⊆ U' \ forb := Finset.sdiff_subset_sdiff Finset.inter_subset_right (Finset.Subset.refl _)
        have hreg := hR_reg _ (hstep_R (slotStFin ht))
        have hfilt := prefixAvail_filter_pair_ge hL hd0 hε_d4 hm_pos U.len U.seq eSt D Be Bq V0 Vc
          hVc_card hV0_disj hBe_V0 E Q t ht s hreg.1 hreg.2 X Y hX_sub (Finset.Subset.refl _)
          hX_pos hY_pos hX_eps hY_eps hBad
        have hprod : (25 / (10 : ℝ) ^ 8) * d ^ 3 * (m : ℝ) ^ 2 ≤ (d / 2) * (X.card : ℝ) * (Y.card : ℝ) := by
          have h1 := mul_le_mul hX_ge hY_ge (by positivity) (by positivity)
          nlinarith only [h1, hd0]
        have hd3 : (0 : ℝ) ≤ (1 / (10 : ℝ) ^ 7) * d ^ 3 := by positivity
        calc (1 / (10 : ℝ) ^ 7) * d ^ 3 * ((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).card : ℝ)
            ≤ (((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter
                (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card : ℝ) := by
              nlinarith only [hA_le, hprod, hfilt, hd3, hm_r]
          _ ≤ _ := by
              refine (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card fun a ha => ?_)
              exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).1,
                fun _ => (Finset.mem_inter.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 ha).2.1).1).1⟩
      · rw [Finset.filter_true_of_mem fun _ _ hc => absurd hc hcond]
        have hle1 : (1 / (10 : ℝ) ^ 7) * d ^ 3 ≤ 1 := by nlinarith only [pow_le_one₀ hd0.le hd1.le (n := 3)]
        nlinarith only [hle1, Nat.cast_nonneg (α := ℝ) (prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).card]
    · -- I_T_in (symmetric)
      rcases hact with ⟨ht', hj_good, hidx⟩
      subst hidx
      dsimp only [pL, hitL]
      rw [Finset.filter_congr_decidable]
      let Wstar := WstarOf (slotStFin ht') T_sub j0
      by_cases hcond : (5 / 10000 : ℝ) * d * (m : ℝ) ≤ (Wstar.card : ℝ)
      · let ca := stepCa hL U.len U.seq (eSt (slotStFin ht))
        let cb := stepCb U.len U.seq (eSt (slotStFin ht))
        let U' := eqIsoSet Vc E Q (toFull (slotJ ht)) ca
        let W' := eqIsoSet Vc E Q (toFull (slotJ ht)) cb
        let forb := forbDeg rE s ∪ forbLay s (slotJ ht)
        let X := U' \ forb
        let Y := (Wstar ∩ W') \ forb
        have hgood_mem := (Finset.mem_filter.1 hj_good).2
        have hX_ge : (d / 4) * (m : ℝ) ≤ (X.card : ℝ) := by
          have h1 : U'.card ≤ X.card + forb.card := card_le_sdiff_add_card _ _
          have h1r : (U'.card : ℝ) ≤ (X.card : ℝ) + (forb.card : ℝ) := by exact_mod_cast h1
          have h2 := hEQ_iso (toFull (slotJ ht)) ca
          nlinarith only [h1r, h2, hf, hd0, hd1, hm_r]
        have hY_ge : (2 / 1000000 : ℝ) * d * (m : ℝ) ≤ (Y.card : ℝ) := by
          have h1 : (Wstar ∩ W').card ≤ Y.card + forb.card := card_le_sdiff_add_card _ _
          have h1r : ((Wstar ∩ W').card : ℝ) ≤ (Y.card : ℝ) + (forb.card : ℝ) := by exact_mod_cast h1
          have hd2 : d ^ 2 ≤ d := by nlinarith only [hd0, hd1]
          nlinarith only [h1r, hgood_mem, hcond, hf, hd0, hd2, hm_r]
        have hX_pos : 0 < X.card := (Nat.cast_pos (α := ℝ)).1 (by nlinarith only [hX_ge, hd0, hm_r])
        have hY_pos : 0 < Y.card := (Nat.cast_pos (α := ℝ)).1 (by nlinarith only [hY_ge, hd0, hm_r])
        have hX_eps : ε * (m : ℝ) ≤ (X.card : ℝ) := by nlinarith only [hX_ge, hε_d4, hm_r]
        have hY_eps : ε * (m : ℝ) ≤ (Y.card : ℝ) := by
          have hd2 : d ^ 2 ≤ d := by nlinarith only [hd0, hd1]
          nlinarith only [hY_ge, hε_d2, hd2, hm_r]
        have hBad : ∀ u ∈ X, (dOut (Bq ∪ s.bu) u : ℝ) ≤ (d / 4) * (Y.card : ℝ) := by
          intro u hu
          have huV0 : u ∉ V0 := fun h0 =>
            Finset.disjoint_left.1 (hV0_disj ca) h0 (Finset.mem_filter.1 (Finset.mem_sdiff.1 hu).1).1
          have h1 := hBad_deg_all t (le_of_lt ht) s hinv u huV0
          have hd2 : d ^ 3 ≤ d ^ 2 := by nlinarith only [hd0, hd1]
          nlinarith only [h1, hY_ge, hd0, hd2, hm_r]
        have hY_sub : Y ⊆ W' \ forb := Finset.sdiff_subset_sdiff Finset.inter_subset_right (Finset.Subset.refl _)
        have hreg := hR_reg _ (hstep_R (slotStFin ht))
        have hfilt := prefixAvail_filter_pair_ge hL hd0 hε_d4 hm_pos U.len U.seq eSt D Be Bq V0 Vc
          hVc_card hV0_disj hBe_V0 E Q t ht s hreg.1 hreg.2 X Y (Finset.Subset.refl _) hY_sub
          hX_pos hY_pos hX_eps hY_eps hBad
        have hprod : (25 / (10 : ℝ) ^ 8) * d ^ 3 * (m : ℝ) ^ 2 ≤ (d / 2) * (X.card : ℝ) * (Y.card : ℝ) := by
          have h1 := mul_le_mul hX_ge hY_ge (by positivity) (by positivity)
          nlinarith only [h1, hd0]
        have hd3 : (0 : ℝ) ≤ (1 / (10 : ℝ) ^ 7) * d ^ 3 := by positivity
        calc (1 / (10 : ℝ) ^ 7) * d ^ 3 * ((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).card : ℝ)
            ≤ (((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter
                (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card : ℝ) := by
              nlinarith only [hA_le, hprod, hfilt, hd3, hm_r]
          _ ≤ _ := by
              refine (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card fun a ha => ?_)
              exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).1,
                fun _ => (Finset.mem_inter.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 ha).2.2).1).1⟩
      · rw [Finset.filter_true_of_mem fun _ _ hc => absurd hc hcond]
        have hle1 : (1 / (10 : ℝ) ^ 7) * d ^ 3 ≤ 1 := by nlinarith only [pow_le_one₀ hd0.le hd1.le (n := 3)]
        nlinarith only [hle1, Nat.cast_nonneg (α := ℝ) (prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).card]
  have hhitU_le : ∀ q ∈ I_up, ∀ t (ht : t < Ttot) s,
      PrefixInv (b0 := b0) hL U.len U.seq eSt D Be Bq V0 Vc E Q t s → actU q t →
      (((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter (hitU q t s)).card : ℝ) ≤
        pU q * ((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).card : ℝ) := by
    rintro ⟨idx, j0, j'⟩ _ t ht s hinv _
    dsimp only [hitU, pU]
    let A0 := eqIsoSet Vc E Q (toFull j0) (stepCa hL U.len U.seq (eSt idx))
    let B0 := eqIsoSet Vc E Q (toFull j0) (stepCb U.len U.seq (eSt idx))
    let S_sub := canonSubset ((s.step idx j').filter (fun e => e.1 ∈ A0 ∧ e.2 ∈ B0)) hMpair_nat
    let V_sub := S_sub.image Prod.fst ∪ S_sub.image Prod.snd
    have hV_le : V_sub.card ≤ 2 * hMpair_nat := by
      have h1 : S_sub.card ≤ hMpair_nat := by rw [canonSubset_card]; exact Nat.min_le_right _ _
      calc V_sub.card ≤ (S_sub.image Prod.fst).card + (S_sub.image Prod.snd).card := Finset.card_union_le _ _
        _ ≤ S_sub.card + S_sub.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ 2 * hMpair_nat := by omega
    have htouch := prefixAvail_touch_le (b0 := b0) hL U.len U.seq eSt D Be Bq Vc hVc_card E Q t ht s V_sub
    have htouch_r : (((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter
        (fun a => a.1 ∈ V_sub ∨ a.2 ∈ V_sub)).card : ℝ) ≤ 4 * (hMpair_nat : ℝ) * (m : ℝ) := by
      have h1 : ((prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q t s).filter
          (fun a => a.1 ∈ V_sub ∨ a.2 ∈ V_sub)).card ≤ 4 * hMpair_nat * m := by
        calc _ ≤ 2 * V_sub.card * m := htouch
          _ ≤ 2 * (2 * hMpair_nat) * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hV_le)
          _ = 4 * hMpair_nat * m := by ring
      exact_mod_cast h1
    have hA_ge := havail_ge t ht s hinv
    have hmul := mul_le_mul_of_nonneg_left hA_ge
      (show (0 : ℝ) ≤ 128 * (hMpair_nat : ℝ) / (d ^ 3 * (m : ℝ)) by positivity)
    have hcancel : (128 * (hMpair_nat : ℝ) / (d ^ 3 * (m : ℝ))) * ((d ^ 3 / 32) * (m : ℝ) ^ 2) =
        4 * (hMpair_nat : ℝ) * (m : ℝ) := by
      field_simp [ne_of_gt (pow_pos hd0 3), ne_of_gt hm_r]; ring
    linarith only [htouch_r, hmul, hcancel]
  -- Initial potential sum `< 1`
  have hinit : (∑ q ∈ I_low, potLow (reqL q) (pL q) 0 ((Finset.range Ttot).filter (actL q)).card) +
      (∑ q ∈ I_up, potUp (reqU q) (pU q) 0 ((Finset.range Ttot).filter (actU q)).card) < 1 := by
    have hsum_low : ∑ q ∈ I_low, potLow (reqL q) (pL q) 0 ((Finset.range Ttot).filter (actL q)).card =
        (∑ q ∈ I_pair_lo, potLow (reqL (Sum.inl q)) (pL (Sum.inl q)) 0
          ((Finset.range Ttot).filter (actL (Sum.inl q))).card) +
        ((∑ q ∈ I_T_base, potLow (reqL (Sum.inr (Sum.inl q))) (pL (Sum.inr (Sum.inl q))) 0
          ((Finset.range Ttot).filter (actL (Sum.inr (Sum.inl q)))).card) +
         (∑ q ∈ I_T_base, potLow (reqL (Sum.inr (Sum.inr q))) (pL (Sum.inr (Sum.inr q))) 0
          ((Finset.range Ttot).filter (actL (Sum.inr (Sum.inr q)))).card)) := by
      dsimp only [I_low]
      rw [sum_disjSum, sum_disjSum]
      congr 1
      · refine Finset.sum_congr rfl fun _ _ => by congr 2; ext; simp
      · congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by congr 2; ext; simp
    have h1 : (∑ q ∈ I_pair_lo, potLow (reqL (Sum.inl q)) (pL (Sum.inl q)) 0
        ((Finset.range Ttot).filter (actL (Sum.inl q))).card) < 1 / 4 := by
      have hterm : ∀ q ∈ I_pair_lo,
          potLow (reqL (Sum.inl q)) (pL (Sum.inl q)) 0
            ((Finset.range Ttot).filter (actL (Sum.inl q))).card ≤
            Real.exp (-(5 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ)) := by
        rintro ⟨idx, j0, j'⟩ hq
        have hact_c : ((Finset.range Ttot).filter (actL (Sum.inl (idx, j0, j')))).card = b0 :=
          active_count_step j' idx
        rw [hact_c]
        have hp_le := hpL_bounds (Sum.inl (idx, j0, j')) (Finset.inl_mem_disjSum.2 hq)
        have hexp := potLow_zero_le_exp (req := reqL (Sum.inl (idx, j0, j'))) hp_le.2 b0
        refine le_trans hexp (Real.exp_le_exp.2 ?_)
        have hreq_le : reqL (Sum.inl (idx, j0, j')) ≤ (21 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ) := by
          dsimp only [reqL]; split_ifs <;> nlinarith only [pow_pos hd0 5, Nat.cast_nonneg (α := ℝ) b0]
        have hreq0 : 0 ≤ reqL (Sum.inl (idx, j0, j')) := by
          dsimp only [reqL]; split_ifs <;> positivity
        dsimp only [pL]
        nlinarith only [hreq_le, hreq0, hlog2.1, hlog2.2, pow_pos hd0 5, Nat.cast_nonneg (α := ℝ) b0]
      have hcard : (I_pair_lo.card : ℝ) ≤ ((N_st * K * K : ℕ) : ℝ) := by
        have hle : I_pair_lo.card ≤ N_st * K * K := by
          calc I_pair_lo.card ≤ Fintype.card (Fin N_st × Fin K × Fin K) := Finset.card_le_univ _
            _ = N_st * (K * K) := by rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
            _ = N_st * K * K := by ring
        exact_mod_cast hle
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_right hcard (Real.exp_pos (-(5 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ))).le
      linarith only [hsum, hmul, hpot_pair_lo]
    have h2 : (∑ q ∈ I_T_base, potLow (reqL (Sum.inr (Sum.inl q))) (pL (Sum.inr (Sum.inl q))) 0
        ((Finset.range Ttot).filter (actL (Sum.inr (Sum.inl q)))).card) < 1 / 4 := by
      have hterm : ∀ q ∈ I_T_base,
          potLow (reqL (Sum.inr (Sum.inl q))) (pL (Sum.inr (Sum.inl q))) 0
            ((Finset.range Ttot).filter (actL (Sum.inr (Sum.inl q)))).card ≤
            Real.exp (-(1 / (10 : ℝ) ^ 10) * d ^ 3 * (K : ℝ) * (b0 : ℝ)) := by
        rintro ⟨idx, T_sub, j0⟩ hq
        have hact_c : ((Finset.range Ttot).filter (actL (Sum.inr (Sum.inl (idx, T_sub, j0))))).card =
            (goodL_out idx T_sub j0).card * b0 := active_count_goodL _ _
        rw [hact_c]
        have hT_le : (T_sub.card : ℝ) ≤ (66 / 100 : ℝ) * (K : ℝ) := (Finset.mem_filter.1 hq).2.2.2
        have hgood_ge : (5 / 1000 : ℝ) * (K : ℝ) ≤ ((goodL_out idx T_sub j0).card : ℝ) :=
          good_T_layers_card_ge Vc E Q (stepCa hL U.len U.seq (eSt idx)) (UstarOf idx T_sub j0)
            (fun u hu => (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).1) T_sub hK_ge hT_le
            (fun v hv => hbad_all v (fun h0 => Finset.disjoint_left.1 (hV0_disj _) h0
              (Finset.mem_filter.1 (Finset.mem_filter.1 hv).1).1))
        have hp_le : 0 ≤ (1 / (10 : ℝ) ^ 7) * d ^ 3 ∧ (1 / (10 : ℝ) ^ 7) * d ^ 3 ≤ 1 :=
          ⟨by positivity, by nlinarith only [pow_le_one₀ hd0.le hd1.le (n := 3)]⟩
        have hexp := potLow_zero_le_exp (req := reqL (Sum.inr (Sum.inl (idx, T_sub, j0)))) hp_le.2
          ((goodL_out idx T_sub j0).card * b0)
        refine le_trans hexp (Real.exp_le_exp.2 ?_)
        dsimp only [reqL, pL]
        push_cast
        have hd7 : d ^ 7 ≤ d ^ 3 := by
          have : d ^ 4 ≤ 1 := pow_le_one₀ hd0.le hd1.le
          have : d ^ 7 = d ^ 3 * d ^ 4 := by ring
          nlinarith only [‹d ^ 4 ≤ 1›, ‹d ^ 7 = d ^ 3 * d ^ 4›, pow_pos hd0 3]
        have hKb0 : (0 : ℝ) ≤ (K : ℝ) * (b0 : ℝ) := by positivity
        have hact_ge : (5 / 1000 : ℝ) * (K : ℝ) * (b0 : ℝ) ≤ ((goodL_out idx T_sub j0).card : ℝ) * (b0 : ℝ) :=
          mul_le_mul_of_nonneg_right hgood_ge (Nat.cast_nonneg _)
        have hd3 : (0 : ℝ) < d ^ 3 := pow_pos hd0 3
        have hterm1 : Real.log 2 * (1 / (10 : ℝ) ^ 10 * d ^ 7 * (K : ℝ) * (b0 : ℝ)) ≤
            (7 / 10 : ℝ) * (1 / (10 : ℝ) ^ 10 * d ^ 3 * (K : ℝ) * (b0 : ℝ)) := by
          have h1 : 1 / (10 : ℝ) ^ 10 * d ^ 7 * (K : ℝ) * (b0 : ℝ) ≤
              1 / (10 : ℝ) ^ 10 * d ^ 3 * (K : ℝ) * (b0 : ℝ) := by nlinarith only [hd7, hKb0]
          calc Real.log 2 * (1 / (10 : ℝ) ^ 10 * d ^ 7 * (K : ℝ) * (b0 : ℝ))
              ≤ (7 / 10 : ℝ) * (1 / (10 : ℝ) ^ 10 * d ^ 7 * (K : ℝ) * (b0 : ℝ)) :=
                mul_le_mul_of_nonneg_right hlog2.2.le (by positivity)
            _ ≤ (7 / 10 : ℝ) * (1 / (10 : ℝ) ^ 10 * d ^ 3 * (K : ℝ) * (b0 : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith only [hact_ge, hterm1, hKb0, hd3]
      have hcard : (I_T_base.card : ℝ) ≤ ((N_st * 2 ^ K * K : ℕ) : ℝ) := by
        have hle : I_T_base.card ≤ N_st * 2 ^ K * K := by
          calc I_T_base.card ≤ Fintype.card (Fin N_st × Finset (Fin K) × Fin K) := Finset.card_le_univ _
            _ = N_st * (2 ^ K * K) := by rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_fin]
            _ = N_st * 2 ^ K * K := by ring
        exact_mod_cast hle
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_right hcard (Real.exp_pos (-(1 / (10 : ℝ) ^ 10) * d ^ 3 * (K : ℝ) * (b0 : ℝ))).le
      linarith only [hsum, hmul, hpot_T]
    have h3 : (∑ q ∈ I_T_base, potLow (reqL (Sum.inr (Sum.inr q))) (pL (Sum.inr (Sum.inr q))) 0
        ((Finset.range Ttot).filter (actL (Sum.inr (Sum.inr q)))).card) < 1 / 4 := by
      have hterm : ∀ q ∈ I_T_base,
          potLow (reqL (Sum.inr (Sum.inr q))) (pL (Sum.inr (Sum.inr q))) 0
            ((Finset.range Ttot).filter (actL (Sum.inr (Sum.inr q)))).card ≤
            Real.exp (-(1 / (10 : ℝ) ^ 10) * d ^ 3 * (K : ℝ) * (b0 : ℝ)) := by
        rintro ⟨idx, T_sub, j0⟩ hq
        have hact_c : ((Finset.range Ttot).filter (actL (Sum.inr (Sum.inr (idx, T_sub, j0))))).card =
            (goodL_in idx T_sub j0).card * b0 := active_count_goodL _ _
        rw [hact_c]
        have hT_le : (T_sub.card : ℝ) ≤ (66 / 100 : ℝ) * (K : ℝ) := (Finset.mem_filter.1 hq).2.2.2
        have hgood_ge : (5 / 1000 : ℝ) * (K : ℝ) ≤ ((goodL_in idx T_sub j0).card : ℝ) :=
          good_T_layers_card_ge Vc E Q (stepCb U.len U.seq (eSt idx)) (WstarOf idx T_sub j0)
            (fun w hw => (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).1) T_sub hK_ge hT_le
            (fun v hv => hbad_all v (fun h0 => Finset.disjoint_left.1 (hV0_disj _) h0
              (Finset.mem_filter.1 (Finset.mem_filter.1 hv).1).1))
        have hp_le : 0 ≤ (1 / (10 : ℝ) ^ 7) * d ^ 3 ∧ (1 / (10 : ℝ) ^ 7) * d ^ 3 ≤ 1 :=
          ⟨by positivity, by nlinarith only [pow_le_one₀ hd0.le hd1.le (n := 3)]⟩
        have hexp := potLow_zero_le_exp (req := reqL (Sum.inr (Sum.inr (idx, T_sub, j0)))) hp_le.2
          ((goodL_in idx T_sub j0).card * b0)
        refine le_trans hexp (Real.exp_le_exp.2 ?_)
        dsimp only [reqL, pL]
        push_cast
        have hd7 : d ^ 7 ≤ d ^ 3 := by
          have : d ^ 4 ≤ 1 := pow_le_one₀ hd0.le hd1.le
          have : d ^ 7 = d ^ 3 * d ^ 4 := by ring
          nlinarith only [‹d ^ 4 ≤ 1›, ‹d ^ 7 = d ^ 3 * d ^ 4›, pow_pos hd0 3]
        have hKb0 : (0 : ℝ) ≤ (K : ℝ) * (b0 : ℝ) := by positivity
        have hact_ge : (5 / 1000 : ℝ) * (K : ℝ) * (b0 : ℝ) ≤ ((goodL_in idx T_sub j0).card : ℝ) * (b0 : ℝ) :=
          mul_le_mul_of_nonneg_right hgood_ge (Nat.cast_nonneg _)
        have hd3 : (0 : ℝ) < d ^ 3 := pow_pos hd0 3
        have hterm1 : Real.log 2 * (1 / (10 : ℝ) ^ 10 * d ^ 7 * (K : ℝ) * (b0 : ℝ)) ≤
            (7 / 10 : ℝ) * (1 / (10 : ℝ) ^ 10 * d ^ 3 * (K : ℝ) * (b0 : ℝ)) := by
          have h1 : 1 / (10 : ℝ) ^ 10 * d ^ 7 * (K : ℝ) * (b0 : ℝ) ≤
              1 / (10 : ℝ) ^ 10 * d ^ 3 * (K : ℝ) * (b0 : ℝ) := by nlinarith only [hd7, hKb0]
          calc Real.log 2 * (1 / (10 : ℝ) ^ 10 * d ^ 7 * (K : ℝ) * (b0 : ℝ))
              ≤ (7 / 10 : ℝ) * (1 / (10 : ℝ) ^ 10 * d ^ 7 * (K : ℝ) * (b0 : ℝ)) :=
                mul_le_mul_of_nonneg_right hlog2.2.le (by positivity)
            _ ≤ (7 / 10 : ℝ) * (1 / (10 : ℝ) ^ 10 * d ^ 3 * (K : ℝ) * (b0 : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith only [hact_ge, hterm1, hKb0, hd3]
      have hcard : (I_T_base.card : ℝ) ≤ ((N_st * 2 ^ K * K : ℕ) : ℝ) := by
        have hle : I_T_base.card ≤ N_st * 2 ^ K * K := by
          calc I_T_base.card ≤ Fintype.card (Fin N_st × Finset (Fin K) × Fin K) := Finset.card_le_univ _
            _ = N_st * (2 ^ K * K) := by rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_fin]
            _ = N_st * 2 ^ K * K := by ring
        exact_mod_cast hle
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_right hcard (Real.exp_pos (-(1 / (10 : ℝ) ^ 10) * d ^ 3 * (K : ℝ) * (b0 : ℝ))).le
      linarith only [hsum, hmul, hpot_T]
    have h4 : (∑ q ∈ I_up, potUp (reqU q) (pU q) 0 ((Finset.range Ttot).filter (actU q)).card) < 1 / 4 := by
      have hterm : ∀ q ∈ I_up,
          potUp (reqU q) (pU q) 0 ((Finset.range Ttot).filter (actU q)).card ≤
            Real.exp (-(2 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ)) := by
        rintro ⟨idx, j0, j'⟩ _
        have hact_c : ((Finset.range Ttot).filter (actU (idx, j0, j'))).card = N_st * b0 :=
          active_count_layer j0
        rw [hact_c]
        have hpU0 : 0 ≤ pU (idx, j0, j') := by dsimp only [pU]; positivity
        have hexp := potUp_zero_le_exp (req := reqU (idx, j0, j')) hpU0 (N_st * b0)
        refine le_trans hexp (Real.exp_le_exp.2 ?_)
        dsimp only [reqU, pU]
        have hM_ge : (2 / (10 : ℝ) ^ 8) * d ^ 5 * (b0 : ℝ) < (hMpair_nat : ℝ) := by
          dsimp only [hMpair_nat]; push_cast
          exact Nat.lt_floor_add_one _
        have hrate : (128 * (hMpair_nat : ℝ) / (d ^ 3 * (m : ℝ))) * ((N_st * b0 : ℕ) : ℝ) ≤
            (1 / 1000 : ℝ) * (hMpair_nat : ℝ) := by
          have heq : (128 * (hMpair_nat : ℝ) / (d ^ 3 * (m : ℝ))) * ((N_st * b0 : ℕ) : ℝ) =
              (((N_st * b0 : ℕ) : ℝ) * 128 / (d ^ 3 * (m : ℝ))) * (hMpair_nat : ℝ) := by ring
          rw [heq]; exact mul_le_mul_of_nonneg_right hUp_rate (Nat.cast_nonneg _)
        nlinarith only [hrate, hlog2.1, hM_ge]
      have hcard : (I_up.card : ℝ) ≤ ((N_st * K * K : ℕ) : ℝ) := by
        have hle : I_up.card ≤ N_st * K * K := by
          calc I_up.card ≤ Fintype.card (Fin N_st × Fin K × Fin K) := Finset.card_le_univ _
            _ = N_st * (K * K) := by rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
            _ = N_st * K * K := by ring
        exact_mod_cast hle
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_right hcard (Real.exp_pos (-(2 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ))).le
      linarith only [hsum, hmul, hpot_pair_up]
    linarith only [hsum_low, h1, h2, h3, h4]
  -- Invoke the pessimistic estimator!
  have hTtot_pos : 0 < Ttot := Nat.mul_pos (by omega) (Nat.mul_pos hN_st_pos hb0_pos)
  obtain ⟨tr, ch, htr0, htr_inv, htr_ch, hlow_ok, hup_ok⟩ :=
    exists_good_seq_choices Ttot hTtot_pos (prefixInitState V K N_st)
      (PrefixInv (b0 := b0) hL U.len U.seq eSt D Be Bq V0 Vc E Q)
      (prefixInitState_inv hL U.len U.seq eSt D Be Bq V0 Vc E Q)
      (prefixAvail (b0 := b0) hL U.len U.seq eSt D Be Bq Vc E Q)
      (prefixStepFn (b0 := b0))
      (fun t ht s hinv => Finset.card_pos.1 ((Nat.cast_pos (α := ℝ)).1
        (lt_of_lt_of_le (by positivity) (havail_ge t ht s hinv))))
      (fun t ht s hinv a ha =>
        prefixStepFn_preserves_inv hL U.len U.seq eSt D Be Bq hD_loop V0 Vc hV0_disj E Q t ht s hinv a ha)
      I_low actL hitL pL reqL hpL_bounds (fun t ht s hinv q hq hact => hhitL_ge q hq t ht s hinv hact)
      I_up actU hitU pU reqU hpU_nonneg (fun t ht s hinv q hq hact => hhitU_le q hq t ht s hinv hact)
      hinit
  -- Extract final state `sF := tr Ttot` and construct `(Bu', P', stepArcs)`
  let sF := tr Ttot
  have hsF_inv := htr_inv Ttot le_rfl
  have hch_inj := trace_ch_injOn hL U.len U.seq eSt D Be Bq V0 Vc E Q tr ch htr0 htr_inv htr_ch
  let P' : Fin L → Fin (K * b0) → Finset (V × V) := fun i s =>
    let j : Fin K := ⟨s.1 / b0, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq s.2 (mul_comm K b0))⟩
    let r : Fin b0 := ⟨s.1 % b0, Nat.mod_lt s.1 hb0_pos⟩
    Finset.univ.image (fun st : Fin (U.len i) => ch (slotEnc j (eSt.symm ⟨i, st⟩) r))
  let stepArcs : (i : Fin L) → Fin (U.len i) → Fin K → Finset (V × V) :=
    fun i st j => sF.step (eSt.symm ⟨i, st⟩) j
  -- Key bridge: `layerBuPrefix b0 P' (toFull j) = sF.layer j`
  have hstep_img : ∀ (idx : Fin N_st) (j : Fin K),
      sF.step idx j = Finset.univ.image (fun r : Fin b0 => ch (slotEnc j idx r)) := by
    intro idx j; ext a
    rw [trace_mem_step_iff tr ch htr0 (fun t ht => (htr_ch t ht).2) Ttot le_rfl idx j a,
      Finset.mem_image]
    constructor
    · rintro ⟨t, _, ht, hj, hi, rfl⟩
      exact ⟨slotR ht, Finset.mem_univ _, by rw [← hj, ← hi, slotEnc_decode ht]⟩
    · rintro ⟨r, _, rfl⟩
      exact ⟨slotEnc j idx r, slotEnc_lt j idx r, slotEnc_lt j idx r,
        slotJ_slotEnc j idx r, slotStFin_slotEnc j idx r, rfl⟩
  have hlayer_pref_eq : ∀ j : Fin K, layerBuPrefix b0 P' (toFull j) = sF.layer j := by
    intro j; ext a
    simp only [layerBuPrefix, toFull, show j.1 < rE / 2 from j.2, ↓reduceIte, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, P', Finset.mem_image]
    rw [hsF_inv.hlayer_eq j, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, s, ⟨hlo, hhi⟩, st, rfl⟩
      have hq : s.1 / b0 = j.1 := by
        have h1 : j.1 ≤ s.1 / b0 := (Nat.le_div_iff_mul_le hb0_pos).2 hlo
        have h2 : s.1 / b0 < j.1 + 1 := (Nat.div_lt_iff_lt_mul hb0_pos).2 hhi
        omega
      refine ⟨eSt.symm ⟨i, st⟩, Finset.mem_univ _, ?_⟩
      rw [hstep_img, Finset.mem_image]
      refine ⟨⟨s.1 % b0, Nat.mod_lt s.1 hb0_pos⟩, Finset.mem_univ _, ?_⟩
      congr 1; unfold slotEnc; simp [hq]
    · rintro ⟨idx, _, ha⟩
      rw [hstep_img, Finset.mem_image] at ha
      obtain ⟨r, _, rfl⟩ := ha
      let st := eSt idx
      let s_val := j.1 * b0 + r.1
      have hs_lt : s_val < K * b0 := by
        have h1 : (j.1 + 1) * b0 ≤ K * b0 := Nat.mul_le_mul_right b0 j.2
        have hr : r.1 < b0 := r.2
        dsimp only [s_val]; nlinarith
      refine ⟨st.1, ⟨s_val, hs_lt⟩, ⟨Nat.le_add_right _ _, by dsimp only [s_val]; have := r.2; nlinarith⟩,
        st.2, ?_⟩
      have hdiv : s_val / b0 = j.1 := by
        have heq : s_val = r.1 + b0 * j.1 := by dsimp only [s_val]; ring
        rw [heq, Nat.add_mul_div_left _ _ hb0_pos, Nat.div_eq_of_lt r.2, zero_add]
      have hmod : s_val % b0 = r.1 := by
        have heq : s_val = r.1 + b0 * j.1 := by dsimp only [s_val]; ring
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
      have heq_idx : eSt.symm ⟨st.1, st.2⟩ = idx := eSt.symm_apply_apply idx
      congr 1; unfold slotEnc; simp [hdiv, hmod, heq_idx]
  have hlayer_pref_empty : ∀ j : Fin rE, ¬ j.1 < K → layerBuPrefix b0 P' j = ∅ := by
    intro j hj; dsimp only [K] at hj; simp [layerBuPrefix, hj]
  -- Assemble all conclusions
  refine ⟨sF.bu, P', stepArcs, hsF_inv.hbu_sub, hsF_inv.hdisj_Be, hsF_inv.hdisj_Bq,
    hsF_inv.hbu_noV0, ?_, ?_, ?_, hsF_inv.hbu_deg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- P' pairwise disjoint
    intro i1 i2 s1 s2 hne
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [P', Finset.mem_image, Finset.mem_univ, true_and] at ha1 ha2
    obtain ⟨st1, rfl⟩ := ha1; obtain ⟨st2, h2⟩ := ha2
    let j1 : Fin K := ⟨s1.1 / b0, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq s1.2 (mul_comm K b0))⟩
    let r1 : Fin b0 := ⟨s1.1 % b0, Nat.mod_lt s1.1 hb0_pos⟩
    let j2 : Fin K := ⟨s2.1 / b0, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq s2.2 (mul_comm K b0))⟩
    let r2 : Fin b0 := ⟨s2.1 % b0, Nat.mod_lt s2.1 hb0_pos⟩
    have hslot : slotEnc j2 (eSt.symm ⟨i2, st2⟩) r2 = slotEnc j1 (eSt.symm ⟨i1, st1⟩) r1 :=
      hch_inj (slotEnc_lt j2 (eSt.symm ⟨i2, st2⟩) r2) (slotEnc_lt j1 (eSt.symm ⟨i1, st1⟩) r1) h2
    have hJ : j2.1 = j1.1 := congrArg Fin.val (by
      have h1 := slotJ_slotEnc j1 (eSt.symm ⟨i1, st1⟩) r1
      have h2' := slotJ_slotEnc j2 (eSt.symm ⟨i2, st2⟩) r2
      have heq : slotJ (slotEnc_lt j2 (eSt.symm ⟨i2, st2⟩) r2) =
          slotJ (slotEnc_lt j1 (eSt.symm ⟨i1, st1⟩) r1) := by congr 1
      rw [h1, h2'] at heq; exact heq)
    have hR : r2.1 = r1.1 := congrArg Fin.val (by
      have h1 := slotR_slotEnc j1 (eSt.symm ⟨i1, st1⟩) r1
      have h2' := slotR_slotEnc j2 (eSt.symm ⟨i2, st2⟩) r2
      have heq : slotR (slotEnc_lt j2 (eSt.symm ⟨i2, st2⟩) r2) =
          slotR (slotEnc_lt j1 (eSt.symm ⟨i1, st1⟩) r1) := by congr 1
      rw [h1, h2'] at heq; exact heq)
    have hSt : eSt.symm ⟨i2, st2⟩ = eSt.symm ⟨i1, st1⟩ := by
      have h1 := slotStFin_slotEnc j1 (eSt.symm ⟨i1, st1⟩) r1
      have h2' := slotStFin_slotEnc j2 (eSt.symm ⟨i2, st2⟩) r2
      have heq : slotStFin (slotEnc_lt j2 (eSt.symm ⟨i2, st2⟩) r2) =
          slotStFin (slotEnc_lt j1 (eSt.symm ⟨i1, st1⟩) r1) := by congr 1
      rw [h1, h2'] at heq; exact heq
    have hi : i1 = i2 := congrArg Sigma.fst (eSt.symm.injective hSt).symm
    have hs : s1 = s2 := Fin.ext (by
      have d1 := Nat.div_add_mod s1.1 b0; have d2 := Nat.div_add_mod s2.1 b0
      dsimp only [j1, j2, r1, r2] at hJ hR; nlinarith)
    exact hne (Prod.ext hi hs)
  · -- Bu' = biUnion P'
    rw [hsF_inv.hbu_eq]
    ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      rw [← hlayer_pref_eq j] at hj
      simp only [layerBuPrefix, toFull, show j.1 < rE / 2 from j.2, ↓reduceIte, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and] at hj
      obtain ⟨i, s, _, ha⟩ := hj; exact ⟨i, s, ha⟩
    · rintro ⟨i, s, ha⟩
      let j : Fin K := ⟨s.1 / b0, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq s.2 (mul_comm K b0))⟩
      refine ⟨j, ?_⟩
      rw [← hlayer_pref_eq j]
      simp only [layerBuPrefix, toFull, show j.1 < rE / 2 from j.2, ↓reduceIte, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hlo : j.1 * b0 ≤ s.1 := by dsimp only [j]; rw [mul_comm]; exact Nat.mul_div_le s.1 b0
      have hhi : s.1 < (j.1 + 1) * b0 := by
        dsimp only [j]; have h1 := Nat.div_add_mod s.1 b0; have h2 := Nat.mod_lt s.1 hb0_pos; nlinarith
      exact ⟨i, s, ⟨hlo, hhi⟩, ha⟩
  · -- IsChordSeqCopyV2
    intro i s
    let j : Fin K := ⟨s.1 / b0, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq s.2 (mul_comm K b0))⟩
    let r : Fin b0 := ⟨s.1 % b0, Nat.mod_lt s.1 hb0_pos⟩
    have hP_sub_lay : P' i s ⊆ sF.layer j := by
      intro a ha
      rw [← hlayer_pref_eq j]
      simp only [layerBuPrefix, toFull, show j.1 < rE / 2 from j.2, ↓reduceIte, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hlo : j.1 * b0 ≤ s.1 := by dsimp only [j]; rw [mul_comm]; exact Nat.mul_div_le s.1 b0
      have hhi : s.1 < (j.1 + 1) * b0 := by
        dsimp only [j]; have h1 := Nat.div_add_mod s.1 b0; have h2 := Nat.mod_lt s.1 hb0_pos; nlinarith
      exact ⟨i, s, ⟨hlo, hhi⟩, ha⟩
    have hmem_cl : ∀ st : Fin (U.len i),
        (ch (slotEnc j (eSt.symm ⟨i, st⟩) r)).1 ∈ Vc (cycPred hL (U.seq i ⟨st.1, Nat.lt_succ_of_lt st.2⟩)) ∧
        (ch (slotEnc j (eSt.symm ⟨i, st⟩) r)).2 ∈ Vc (U.seq i ⟨st.1 + 1, Nat.succ_lt_succ st.2⟩) := by
      intro st
      have hmem : ch (slotEnc j (eSt.symm ⟨i, st⟩) r) ∈ sF.step (eSt.symm ⟨i, st⟩) j := by
        rw [hstep_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
      simpa [hstepCa_symm, hstepCb_symm] using hsF_inv.hstep_clusters (eSt.symm ⟨i, st⟩) j _ hmem
    have hf_inj : Function.Injective (fun st : Fin (U.len i) => ch (slotEnc j (eSt.symm ⟨i, st⟩) r)) := by
      intro st1 st2 heq
      have hslot := hch_inj (slotEnc_lt _ _ _) (slotEnc_lt _ _ _) heq
      have hSt : eSt.symm ⟨i, st1⟩ = eSt.symm ⟨i, st2⟩ := by
        have h1 := slotStFin_slotEnc j (eSt.symm ⟨i, st1⟩) r
        have h2 := slotStFin_slotEnc j (eSt.symm ⟨i, st2⟩) r
        have heq' : slotStFin (slotEnc_lt j (eSt.symm ⟨i, st1⟩) r) =
            slotStFin (slotEnc_lt j (eSt.symm ⟨i, st2⟩) r) := by congr 1
        rw [h1, h2] at heq'; exact heq'
      have hsig := eSt.symm.injective hSt
      exact eq_of_heq (Sigma.mk.inj_iff.1 hsig).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v huv
      exact hsF_inv.hbu_noV0 (u, v) (by rw [hsF_inv.hbu_eq]; exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hP_sub_lay huv⟩)
    · intro v
      have h1 : dOut (P' i s) v ≤ dOut (sF.layer j) v := Finset.card_le_card (Finset.filter_subset_filter _ hP_sub_lay)
      have h2 : dIn (P' i s) v ≤ dIn (sF.layer j) v := Finset.card_le_card (Finset.filter_subset_filter _ hP_sub_lay)
      have := hsF_inv.hlayer_deg j v; dsimp only [sF] at h1 h2; omega
    · intro c; unfold clusterOut chordSeqOut
      have heq : (P' i s).filter (fun a => a.1 ∈ Vc c) =
          (Finset.univ.filter (fun st : Fin (U.len i) =>
            cycPred hL (U.seq i ⟨st.1, Nat.lt_succ_of_lt st.2⟩) = c)).image
            (fun st => ch (slotEnc j (eSt.symm ⟨i, st⟩) r)) := by
        ext a; simp only [P', Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨st, rfl⟩, ha⟩
          refine ⟨st, ?_, rfl⟩
          by_contra hne
          exact Finset.disjoint_left.1 (hVc_disj _ c hne) (hmem_cl st).1 ha
        · rintro ⟨st, hst, rfl⟩
          exact ⟨⟨st, rfl⟩, hst ▸ (hmem_cl st).1⟩
      rw [heq, Finset.card_image_of_injective _ hf_inj]
    · intro c; unfold clusterIn chordSeqIn
      have heq : (P' i s).filter (fun a => a.2 ∈ Vc c) =
          (Finset.univ.filter (fun st : Fin (U.len i) =>
            U.seq i ⟨st.1 + 1, Nat.succ_lt_succ st.2⟩ = c)).image
            (fun st => ch (slotEnc j (eSt.symm ⟨i, st⟩) r)) := by
        ext a; simp only [P', Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨st, rfl⟩, ha⟩
          refine ⟨st, ?_, rfl⟩
          by_contra hne
          exact Finset.disjoint_left.1 (hVc_disj _ c hne) (hmem_cl st).2 ha
        · rintro ⟨st, hst, rfl⟩
          exact ⟨⟨st, rfl⟩, hst ▸ (hmem_cl st).2⟩
      rw [heq, Finset.card_image_of_injective _ hf_inj]
  · -- layer deg ≤ 1
    intro j v
    by_cases hj : j.1 < K
    · have heq : j = toFull ⟨j.1, hj⟩ := Fin.ext rfl
      rw [heq, hlayer_pref_eq]; exact hsF_inv.hlayer_deg _ v
    · rw [hlayer_pref_empty j hj]; simp [dOut, dIn]
  · -- layer disjoint from E ∪ Q
    intro j v hpos
    by_cases hj : j.1 < K
    · have heq : j = toFull ⟨j.1, hj⟩ := Fin.ext rfl
      rw [heq] at hpos ⊢; rw [hlayer_pref_eq] at hpos; exact hsF_inv.hlayer_EQ _ v hpos
    · rw [hlayer_pref_empty j hj] at hpos; simp [dOut, dIn] at hpos
  · -- layer card ≤ N_st * b0
    intro j
    by_cases hj : j.1 < K
    · have heq : j = toFull ⟨j.1, hj⟩ := Fin.ext rfl
      rw [heq, hlayer_pref_eq]; exact hsF_inv.hlayer_card _
    · rw [hlayer_pref_empty j hj]; simp
  · -- hstep_card
    intro i st j
    dsimp only [stepArcs]
    rw [hsF_inv.hstep_card]; exact active_count_step j (eSt.symm ⟨i, st⟩)
  · -- hstep_clusters
    intro i st j a ha
    simpa [stepArcs, hstepCa_symm, hstepCb_symm] using hsF_inv.hstep_clusters (eSt.symm ⟨i, st⟩) j a ha
  · -- hstep_disj
    intro i1 i2 st1 st2 j1 j2 hne
    apply hsF_inv.hstep_disj
    intro heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    have hsig := eSt.symm.injective h1
    rcases Sigma.mk.inj_iff.1 hsig with ⟨rfl, hst⟩
    have := eq_of_heq hst; subst this; subst h2
    exact hne rfl
  · -- hstep_layer_eq
    intro j; rw [hlayer_pref_eq j, hsF_inv.hlayer_eq j]
    ext a; simp only [stepArcs, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, st, ha⟩; exact ⟨eSt.symm ⟨i, st⟩, ha⟩
    · rintro ⟨idx, ha⟩; exact ⟨(eSt idx).1, (eSt idx).2, by simpa using ha⟩
  · -- hstep_Bu_eq
    rw [hsF_inv.hbu_eq]; refine Finset.biUnion_congr rfl fun j _ => hlayer_pref_eq j
  · -- hstep_pair
    intro i st j0 j' hne
    dsimp only
    let idx := eSt.symm ⟨i, st⟩
    let ca := cycPred hL (U.seq i ⟨st.1, Nat.lt_succ_of_lt st.2⟩)
    let cb := U.seq i ⟨st.1 + 1, Nat.succ_lt_succ st.2⟩
    let U0 := eqBuIsoSet Vc E Q b0 P' (toFull j0) ca
    let W0 := eqBuIsoSet Vc E Q b0 P' (toFull j0) cb
    let U' := eqIsoSet Vc E Q (toFull j') ca
    let W' := eqIsoSet Vc E Q (toFull j') cb
    intro hU0 hW0
    have hq_lo : Sum.inl (idx, j0, j') ∈ I_low :=
      Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
    have hlo := hlow_ok _ hq_lo
    by_cases hlt : j0.1 < j'.1
    · -- Case `j0 < j'`: layer `j0` was already frozen at every active slot of `j'`
      have hcard_le : ((Finset.range Ttot).filter (fun t =>
          actL (Sum.inl (idx, j0, j')) t ∧ hitL (Sum.inl (idx, j0, j')) t (tr t) (ch t))).card ≤
          ((stepArcs i st j').filter (fun e => e.1 ∈ U0 ∧ e.2 ∈ W0)).card := by
        refine Finset.card_le_card_of_injOn ch ?_ (fun t1 ht1 t2 ht2 h =>
          hch_inj (Finset.mem_range.1 (Finset.mem_filter.1 ht1).1)
            (Finset.mem_range.1 (Finset.mem_filter.1 ht2).1) h)
        intro t ht
        rcases Finset.mem_filter.1 ht with ⟨htr, ⟨h_lt, hj', hidx⟩, hhit⟩
        have ht_ge : (j0.1 + 1) * (N_st * b0) ≤ t := by
          have h1 : (j0.1 + 1) ≤ j'.1 := hlt
          have h2 : j'.1 * (N_st * b0) ≤ t := by
            have := Nat.mul_div_le t (N_st * b0)
            have hjv : t / (N_st * b0) = j'.1 := congrArg Fin.val hj'
            rw [hjv, mul_comm] at this; exact this
          nlinarith
        have hfr := (trace_layer_frozen tr ch (fun t' ht' => (htr_ch t' ht').2) j0 ht_ge (le_of_lt h_lt) le_rfl).1
        have hlay_eq : (tr t).layer j0 = layerBuPrefix b0 P' (toFull j0) := by
          rw [hfr.symm, hlayer_pref_eq j0]
        dsimp only [hitL] at hhit
        rw [if_pos hlt] at hhit
        have hca_eq : stepCa hL U.len U.seq (eSt idx) = ca := hstepCa_symm i st
        have hcb_eq : stepCb U.len U.seq (eSt idx) = cb := hstepCb_symm i st
        simp only [hca_eq, hcb_eq, hlay_eq] at hhit
        have hmem_step : ch t ∈ stepArcs i st j' := by
          dsimp only [stepArcs]
          rw [trace_mem_step_iff tr ch htr0 (fun t' ht' => (htr_ch t' ht').2) Ttot le_rfl idx j' (ch t)]
          exact ⟨t, Finset.mem_range.1 htr, h_lt, hj', hidx, rfl⟩
        exact Finset.mem_filter.2 ⟨hmem_step, hhit ⟨hU0, hW0⟩⟩
      have hcard_r : (((Finset.range Ttot).filter (fun t =>
          actL (Sum.inl (idx, j0, j')) t ∧ hitL (Sum.inl (idx, j0, j')) t (tr t) (ch t))).card : ℝ) ≤
          (((stepArcs i st j').filter (fun e => e.1 ∈ U0 ∧ e.2 ∈ W0)).card : ℝ) := by
        exact_mod_cast hcard_le
      dsimp only [reqL] at hlo; rw [if_pos hlt] at hlo
      refine le_trans hlo (le_trans (le_of_eq ?_) hcard_r)
      exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))
    · -- Case `j' < j0`: combine `I_pair_lo` (gives `M_pair` arcs in `A0 × B0`) with `I_pair_up`
      have hgt : j'.1 < j0.1 := by have : j0.1 ≠ j'.1 := fun h => hne (Fin.ext h); omega
      let A0 := eqIsoSet Vc E Q (toFull j0) ca
      let B0 := eqIsoSet Vc E Q (toFull j0) cb
      have hU0_sub : U0 ⊆ A0 := fun w hw => by
        simp only [U0, eqBuIsoSet, A0, eqIsoSet, Finset.mem_filter] at hw ⊢
        have ho : dOut (E (toFull j0) ∪ Q (toFull j0)) w ≤
            dOut (E (toFull j0) ∪ Q (toFull j0) ∪ layerBuPrefix b0 P' (toFull j0)) w :=
          Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
        have hi : dIn (E (toFull j0) ∪ Q (toFull j0)) w ≤
            dIn (E (toFull j0) ∪ Q (toFull j0) ∪ layerBuPrefix b0 P' (toFull j0)) w :=
          Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
        exact ⟨hw.1, by omega, by omega⟩
      have hW0_sub : W0 ⊆ B0 := fun w hw => by
        simp only [W0, eqBuIsoSet, B0, eqIsoSet, Finset.mem_filter] at hw ⊢
        have ho : dOut (E (toFull j0) ∪ Q (toFull j0)) w ≤
            dOut (E (toFull j0) ∪ Q (toFull j0) ∪ layerBuPrefix b0 P' (toFull j0)) w :=
          Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
        have hi : dIn (E (toFull j0) ∪ Q (toFull j0)) w ≤
            dIn (E (toFull j0) ∪ Q (toFull j0) ∪ layerBuPrefix b0 P' (toFull j0)) w :=
          Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
        exact ⟨hw.1, by omega, by omega⟩
      have hA0_big : (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((A0 ∩ U').card : ℝ) :=
        le_trans hU0 (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right hU0_sub))
      have hB0_big : (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((B0 ∩ W').card : ℝ) :=
        le_trans hW0 (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right hW0_sub))
      let S_all := (stepArcs i st j').filter (fun e => e.1 ∈ A0 ∧ e.2 ∈ B0)
      have hSall_ge : ((Finset.range Ttot).filter (fun t =>
          actL (Sum.inl (idx, j0, j')) t ∧ hitL (Sum.inl (idx, j0, j')) t (tr t) (ch t))).card ≤ S_all.card := by
        refine Finset.card_le_card_of_injOn ch ?_ (fun t1 ht1 t2 ht2 h =>
          hch_inj (Finset.mem_range.1 (Finset.mem_filter.1 ht1).1)
            (Finset.mem_range.1 (Finset.mem_filter.1 ht2).1) h)
        intro t ht
        rcases Finset.mem_filter.1 ht with ⟨htr, ⟨h_lt, hj', hidx⟩, hhit⟩
        dsimp only [hitL] at hhit; rw [if_neg hlt] at hhit
        have hca_eq : stepCa hL U.len U.seq (eSt idx) = ca := hstepCa_symm i st
        have hcb_eq : stepCb U.len U.seq (eSt idx) = cb := hstepCb_symm i st
        simp only [hca_eq, hcb_eq] at hhit
        have hmem_step : ch t ∈ stepArcs i st j' := by
          dsimp only [stepArcs]
          rw [trace_mem_step_iff tr ch htr0 (fun t' ht' => (htr_ch t' ht').2) Ttot le_rfl idx j' (ch t)]
          exact ⟨t, Finset.mem_range.1 htr, h_lt, hj', hidx, rfl⟩
        exact Finset.mem_filter.2 ⟨hmem_step, hhit ⟨hA0_big, hB0_big⟩⟩
      have hSall_r : (2 / (10 : ℝ) ^ 8) * d ^ 5 * (b0 : ℝ) < (S_all.card : ℝ) := by
        dsimp only [reqL] at hlo; rw [if_neg hlt] at hlo
        have h1 : (21 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ) ≤ (S_all.card : ℝ) := by
          refine le_trans hlo (le_trans (le_of_eq ?_) ((Nat.cast_le (α := ℝ)).2 hSall_ge))
          exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))
        have hpos : (0 : ℝ) < d ^ 5 * (b0 : ℝ) := mul_pos (pow_pos hd0 5) (Nat.cast_pos.2 hb0_pos)
        linarith only [h1, hpos]
      have hM_le_Sall : hMpair_nat ≤ S_all.card := by
        have hfl : Nat.floor ((2 / (10 : ℝ) ^ 8) * d ^ 5 * (b0 : ℝ)) < S_all.card :=
          (Nat.floor_lt (by positivity)).2 hSall_r
        dsimp only [hMpair_nat]; omega
      let S_sub := canonSubset S_all hMpair_nat
      have hSsub_card : S_sub.card = hMpair_nat := by rw [canonSubset_card, Nat.min_eq_right hM_le_Sall]
      let V_sub := S_sub.image Prod.fst ∪ S_sub.image Prod.snd
      have hq_up : (idx, j0, j') ∈ I_up := Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩
      have hup := hup_ok _ hq_up
      have hBhit_le : ((sF.layer j0).filter (fun a => a.1 ∈ V_sub ∨ a.2 ∈ V_sub)).card ≤
          ((Finset.range Ttot).filter (fun t =>
            actU (idx, j0, j') t ∧ hitU (idx, j0, j') t (tr t) (ch t))).card := by
        -- Every arc in `sF.layer j0` is `ch t` for some `t` in layer `j0`
        have hsub : (sF.layer j0).filter (fun a => a.1 ∈ V_sub ∨ a.2 ∈ V_sub) ⊆
            ((Finset.range Ttot).filter (fun t =>
              actU (idx, j0, j') t ∧ hitU (idx, j0, j') t (tr t) (ch t))).image ch := by
          intro a ha
          rcases Finset.mem_filter.1 ha with ⟨haL, haV⟩
          rw [hsF_inv.hlayer_eq j0, Finset.mem_biUnion] at haL
          obtain ⟨idxa, _, haS⟩ := haL
          rw [trace_mem_step_iff tr ch htr0 (fun t' ht' => (htr_ch t' ht').2) Ttot le_rfl idxa j0 a] at haS
          obtain ⟨t, ht_r, ht_lt, hj0, _, rfl⟩ := haS
          refine Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_range.2 ht_r, ⟨ht_lt, hj0⟩, ?_⟩, rfl⟩
          have ht_ge : (j'.1 + 1) * (N_st * b0) ≤ t := by
            have h2 : j0.1 * (N_st * b0) ≤ t := by
              have := Nat.mul_div_le t (N_st * b0)
              have hjv : t / (N_st * b0) = j0.1 := congrArg Fin.val hj0
              rw [hjv, mul_comm] at this; exact this
            nlinarith
          have hfr := (trace_layer_frozen tr ch (fun t' ht' => (htr_ch t' ht').2) j' ht_ge (le_of_lt ht_lt) le_rfl).2 idx
          dsimp only [hitU]
          have hca_eq : stepCa hL U.len U.seq (eSt idx) = ca := hstepCa_symm i st
          have hcb_eq : stepCb U.len U.seq (eSt idx) = cb := hstepCb_symm i st
          simp only [hca_eq, hcb_eq, hfr.symm]
          exact haV
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have hSsub_deg : ∀ v : V, dOut S_sub v + dIn S_sub v ≤ 1 := by
        intro v
        have hsub : S_sub ⊆ sF.layer j' := fun e he => by
          rw [hsF_inv.hlayer_eq j']
          exact Finset.mem_biUnion.2 ⟨idx, Finset.mem_univ _, (Finset.mem_filter.1 (canonSubset_subset _ _ he)).1⟩
        have h1 : dOut S_sub v ≤ dOut (sF.layer j') v := Finset.card_le_card (Finset.filter_subset_filter _ hsub)
        have h2 : dIn S_sub v ≤ dIn (sF.layer j') v := Finset.card_le_card (Finset.filter_subset_filter _ hsub)
        have := hsF_inv.hlayer_deg j' v; dsimp only [sF] at h1 h2; omega
      have hunt := untouched_arcs_ge S_sub (sF.layer j0) hSsub_deg
      have hgood_sub : S_sub.filter (fun e =>
          dOut (sF.layer j0) e.1 = 0 ∧ dIn (sF.layer j0) e.1 = 0 ∧
          dOut (sF.layer j0) e.2 = 0 ∧ dIn (sF.layer j0) e.2 = 0) ⊆
          (stepArcs i st j').filter (fun e => e.1 ∈ U0 ∧ e.2 ∈ W0) := by
        intro e he
        rcases Finset.mem_filter.1 he with ⟨heS, ho1, hi1, ho2, hi2⟩
        rcases Finset.mem_filter.1 (canonSubset_subset _ _ heS) with ⟨heSt, heA, heB⟩
        refine Finset.mem_filter.2 ⟨heSt, ?_, ?_⟩
        · simp only [U0, eqBuIsoSet, hlayer_pref_eq j0, Finset.mem_filter]
          have ha := Finset.mem_filter.1 heA
          have ho : dOut (E (toFull j0) ∪ Q (toFull j0) ∪ sF.layer j0) e.1 ≤
              dOut (E (toFull j0) ∪ Q (toFull j0)) e.1 + dOut (sF.layer j0) e.1 := by
            unfold dOut; rw [Finset.filter_union]; exact Finset.card_union_le _ _
          have hi : dIn (E (toFull j0) ∪ Q (toFull j0) ∪ sF.layer j0) e.1 ≤
              dIn (E (toFull j0) ∪ Q (toFull j0)) e.1 + dIn (sF.layer j0) e.1 := by
            unfold dIn; rw [Finset.filter_union]; exact Finset.card_union_le _ _
          exact ⟨ha.1, by omega, by omega⟩
        · simp only [W0, eqBuIsoSet, hlayer_pref_eq j0, Finset.mem_filter]
          have hb := Finset.mem_filter.1 heB
          have ho : dOut (E (toFull j0) ∪ Q (toFull j0) ∪ sF.layer j0) e.2 ≤
              dOut (E (toFull j0) ∪ Q (toFull j0)) e.2 + dOut (sF.layer j0) e.2 := by
            unfold dOut; rw [Finset.filter_union]; exact Finset.card_union_le _ _
          have hi : dIn (E (toFull j0) ∪ Q (toFull j0) ∪ sF.layer j0) e.2 ≤
              dIn (E (toFull j0) ∪ Q (toFull j0)) e.2 + dIn (sF.layer j0) e.2 := by
            unfold dIn; rw [Finset.filter_union]; exact Finset.card_union_le _ _
          exact ⟨hb.1, by omega, by omega⟩
      have hunt_r : (hMpair_nat : ℝ) ≤
          (((stepArcs i st j').filter (fun e => e.1 ∈ U0 ∧ e.2 ∈ W0)).card : ℝ) +
          2 * (((sF.layer j0).filter (fun a => a.1 ∈ V_sub ∨ a.2 ∈ V_sub)).card : ℝ) := by
        have hle := le_trans (hSsub_card ▸ hunt) (Nat.add_le_add_right (Finset.card_le_card hgood_sub) _)
        exact_mod_cast hle
      have hBhit_r : (((sF.layer j0).filter (fun a => a.1 ∈ V_sub ∨ a.2 ∈ V_sub)).card : ℝ) ≤ (hMpair_nat : ℝ) / 4 := by
        dsimp only [reqU] at hup
        refine le_trans ?_ hup
        convert (Nat.cast_le (α := ℝ)).2 hBhit_le using 1
      have hM_ge : (2 / (10 : ℝ) ^ 8) * d ^ 5 * (b0 : ℝ) < (hMpair_nat : ℝ) := by
        dsimp only [hMpair_nat]; push_cast; exact Nat.lt_floor_add_one _
      linarith only [hunt_r, hBhit_r, hM_ge]
  · -- hstep_T_out
    intro i st T_sub j0 hj0 hT_gt hT_le ca_g Ustar_g hUstar_big
    let idx := eSt.symm ⟨i, st⟩
    have hq : Sum.inr (Sum.inl (idx, T_sub, j0)) ∈ I_low :=
      Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj0, hT_gt, hT_le⟩))
    have hlo := hlow_ok _ hq
    let Ustar := UstarOf idx T_sub j0
    have hcard_le : ((Finset.range Ttot).filter (fun t =>
        actL (Sum.inr (Sum.inl (idx, T_sub, j0))) t ∧
        hitL (Sum.inr (Sum.inl (idx, T_sub, j0))) t (tr t) (ch t))).card ≤
        ∑ j' ∈ (Finset.univ \ T_sub), ((stepArcs i st j').filter (fun e => e.1 ∈ Ustar)).card := by
      have hbi : ∑ j' ∈ (Finset.univ \ T_sub), ((stepArcs i st j').filter (fun e => e.1 ∈ Ustar)).card =
          ((Finset.univ \ T_sub).biUnion (fun j' => (stepArcs i st j').filter (fun e => e.1 ∈ Ustar))).card := by
        rw [Finset.card_biUnion]
        intro j1 _ j2 _ hne
        exact Finset.disjoint_filter_filter (hsF_inv.hstep_disj idx idx j1 j2 (by simp [hne]))
      rw [hbi]
      refine Finset.card_le_card_of_injOn ch ?_ (fun t1 ht1 t2 ht2 h =>
        hch_inj (Finset.mem_range.1 (Finset.mem_filter.1 ht1).1)
          (Finset.mem_range.1 (Finset.mem_filter.1 ht2).1) h)
      intro t ht
      rcases Finset.mem_filter.1 ht with ⟨htr, ⟨h_lt, hj_good, hidx⟩, hhit⟩
      have hj_sdiff : slotJ h_lt ∈ Finset.univ \ T_sub := (Finset.mem_filter.1 hj_good).1
      refine Finset.mem_biUnion.2 ⟨slotJ h_lt, hj_sdiff, Finset.mem_filter.2 ⟨?_, ?_⟩⟩
      · dsimp only [stepArcs]
        rw [trace_mem_step_iff tr ch htr0 (fun t' ht' => (htr_ch t' ht').2) Ttot le_rfl idx (slotJ h_lt) (ch t)]
        exact ⟨t, Finset.mem_range.1 htr, h_lt, rfl, hidx, rfl⟩
      · dsimp only [hitL] at hhit
        have hU_eq : UstarOf idx T_sub j0 = Ustar := rfl
        have hcond : (5 / 10000 : ℝ) * d * (m : ℝ) ≤ (Ustar.card : ℝ) := by
          simpa [Ustar, UstarOf, idx, hstepCa_symm] using hUstar_big
        exact hhit hcond
    have hcard_r : (((Finset.range Ttot).filter (fun t =>
        actL (Sum.inr (Sum.inl (idx, T_sub, j0))) t ∧
        hitL (Sum.inr (Sum.inl (idx, T_sub, j0))) t (tr t) (ch t))).card : ℝ) ≤
        ∑ j' ∈ (Finset.univ \ T_sub), (((stepArcs i st j').filter (fun e => e.1 ∈ Ustar)).card : ℝ) := by
      exact_mod_cast hcard_le
    have hUstar_eq : Ustar = Ustar_g := by
      ext u; simp only [Ustar, Ustar_g, UstarOf, ca_g, idx, K, Finset.mem_filter]; rw [hstepCa_symm]
    rw [hUstar_eq] at hcard_r
    dsimp only [reqL] at hlo
    refine le_trans hlo (le_trans (le_of_eq ?_) hcard_r)
    exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))
  · -- hstep_T_in (symmetric)
    intro i st T_sub j0 hj0 hT_gt hT_le cb_g Wstar_g hWstar_big
    let idx := eSt.symm ⟨i, st⟩
    have hq : Sum.inr (Sum.inr (idx, T_sub, j0)) ∈ I_low :=
      Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj0, hT_gt, hT_le⟩))
    have hlo := hlow_ok _ hq
    let Wstar := WstarOf idx T_sub j0
    have hcard_le : ((Finset.range Ttot).filter (fun t =>
        actL (Sum.inr (Sum.inr (idx, T_sub, j0))) t ∧
        hitL (Sum.inr (Sum.inr (idx, T_sub, j0))) t (tr t) (ch t))).card ≤
        ∑ j' ∈ (Finset.univ \ T_sub), ((stepArcs i st j').filter (fun e => e.2 ∈ Wstar)).card := by
      have hbi : ∑ j' ∈ (Finset.univ \ T_sub), ((stepArcs i st j').filter (fun e => e.2 ∈ Wstar)).card =
          ((Finset.univ \ T_sub).biUnion (fun j' => (stepArcs i st j').filter (fun e => e.2 ∈ Wstar))).card := by
        rw [Finset.card_biUnion]
        intro j1 _ j2 _ hne
        exact Finset.disjoint_filter_filter (hsF_inv.hstep_disj idx idx j1 j2 (by simp [hne]))
      rw [hbi]
      refine Finset.card_le_card_of_injOn ch ?_ (fun t1 ht1 t2 ht2 h =>
        hch_inj (Finset.mem_range.1 (Finset.mem_filter.1 ht1).1)
          (Finset.mem_range.1 (Finset.mem_filter.1 ht2).1) h)
      intro t ht
      rcases Finset.mem_filter.1 ht with ⟨htr, ⟨h_lt, hj_good, hidx⟩, hhit⟩
      have hj_sdiff : slotJ h_lt ∈ Finset.univ \ T_sub := (Finset.mem_filter.1 hj_good).1
      refine Finset.mem_biUnion.2 ⟨slotJ h_lt, hj_sdiff, Finset.mem_filter.2 ⟨?_, ?_⟩⟩
      · dsimp only [stepArcs]
        rw [trace_mem_step_iff tr ch htr0 (fun t' ht' => (htr_ch t' ht').2) Ttot le_rfl idx (slotJ h_lt) (ch t)]
        exact ⟨t, Finset.mem_range.1 htr, h_lt, rfl, hidx, rfl⟩
      · dsimp only [hitL] at hhit
        have hcond : (5 / 10000 : ℝ) * d * (m : ℝ) ≤ (Wstar.card : ℝ) := by
          simpa [Wstar, WstarOf, idx, hstepCb_symm] using hWstar_big
        exact hhit hcond
    have hcard_r : (((Finset.range Ttot).filter (fun t =>
        actL (Sum.inr (Sum.inr (idx, T_sub, j0))) t ∧
        hitL (Sum.inr (Sum.inr (idx, T_sub, j0))) t (tr t) (ch t))).card : ℝ) ≤
        ∑ j' ∈ (Finset.univ \ T_sub), (((stepArcs i st j').filter (fun e => e.2 ∈ Wstar)).card : ℝ) := by
      exact_mod_cast hcard_le
    have hWstar_eq : Wstar = Wstar_g := by
      ext w; simp only [Wstar, Wstar_g, WstarOf, cb_g, idx, K, Finset.mem_filter]; rw [hstepCb_symm]
    rw [hWstar_eq] at hcard_r
    dsimp only [reqL] at hlo
    refine le_trans hlo (le_trans (le_of_eq ?_) hcard_r)
    exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))

end BuildPrefixPool

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu
