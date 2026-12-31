import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Balance.OneFactor

/-!
# Regular 1-factorization and universal-walk chord-sequence balancing (KO §9)

Proves `ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux.ChordBalanceStatement`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Balance

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux

private lemma cycPred_cycSucc {L : ℕ} (hL : 0 < L) (c : Fin L) :
    cycPred hL (cycSucc hL c) = c := by
  ext
  simp only [cycPred, cycSucc]
  by_cases h : c.1 + 1 < L
  · rw [Nat.mod_eq_of_lt h]
    have h1 : c.1 + 1 + L - 1 = c.1 + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt c.2]
  · have hc : c.1 + 1 = L := by omega
    rw [hc, Nat.mod_self]
    have h1 : 0 + L - 1 = c.1 := by omega
    rw [h1, Nat.mod_eq_of_lt c.2]

private lemma cycSucc_cycPred {L : ℕ} (hL : 0 < L) (c : Fin L) :
    cycSucc hL (cycPred hL c) = c := by
  ext
  simp only [cycPred, cycSucc]
  by_cases h : c.1 = 0
  · rw [h]
    have h1 : 0 + L - 1 = L - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
    have h2 : L - 1 + 1 = L := by omega
    rw [h2, Nat.mod_self]
  · have h1 : c.1 + L - 1 = (c.1 - 1) + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : c.1 - 1 < L)]
    have h2 : c.1 - 1 + 1 = c.1 := by omega
    rw [h2, Nat.mod_eq_of_lt c.2]

private lemma cycPred_eq_iff {L : ℕ} (hL : 0 < L) (x c : Fin L) :
    cycPred hL x = c ↔ x = cycSucc hL c := by
  constructor
  · rintro rfl; exact (cycSucc_cycPred hL x).symm
  · rintro rfl; exact cycPred_cycSucc hL c

private def cycSuccEquiv {L : ℕ} (hL : 0 < L) : Fin L ≃ Fin L where
  toFun := cycSucc hL
  invFun := cycPred hL
  left_inv := cycPred_cycSucc hL
  right_inv := cycSucc_cycPred hL

private lemma telescope_fin {α : Type*} [DecidableEq α] (x : α) :
    ∀ (t : ℕ) (v : Fin (t + 1) → α),
      (∑ j : Fin t, (if v ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = x then (1 : ℤ) else 0)) -
      (∑ j : Fin t, (if v ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = x then (1 : ℤ) else 0)) =
      (if v ⟨0, Nat.succ_pos t⟩ = x then (1 : ℤ) else 0) -
      (if v ⟨t, Nat.lt_succ_self t⟩ = x then (1 : ℤ) else 0) := by
  intro t
  induction t with
  | zero => intro v; simp
  | succ t ih =>
    intro v
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hih := ih (fun k : Fin (t + 1) => v ⟨k.1, Nat.lt_succ_of_lt k.2⟩)
    simp only [Fin.coe_castSucc, Fin.val_last] at hih ⊢
    linarith

private lemma chordSeq_diff {L : ℕ} (hL : 0 < L) {R : Finset (Fin L × Fin L)}
    {ν' : ℝ} {ℓ0 : ℕ} (U : IsUniversalWalk hL R ν' ℓ0) (i c : Fin L) :
    (chordSeqOut hL U.len U.seq i c : ℤ) -
      (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ) =
    (if i = cycSucc hL c then (1 : ℤ) else 0) - (if i = c then (1 : ℤ) else 0) := by
  classical
  have hout : (chordSeqOut hL U.len U.seq i c : ℤ) =
      ∑ j : Fin (U.len i),
        (if U.seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = cycSucc hL c then (1 : ℤ) else 0) := by
    unfold chordSeqOut
    have hfilt :
        Finset.univ.filter (fun j : Fin (U.len i) =>
          cycPred hL (U.seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c) =
        Finset.univ.filter (fun j : Fin (U.len i) =>
          U.seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = cycSucc hL c) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cycPred_eq_iff]
    rw [hfilt, Finset.card_filter]
    push_cast
    rfl
  have hin : (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ) =
      ∑ j : Fin (U.len i),
        (if U.seq i ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = cycSucc hL c then (1 : ℤ) else 0) := by
    unfold chordSeqIn
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hout, hin, telescope_fin (cycSucc hL c) (U.len i) (U.seq i)]
  rw [(U.chord i).start, (U.chord i).finish]
  have hiff : cycSucc hL i = cycSucc hL c ↔ i = c :=
    (cycSuccEquiv hL).injective.eq_iff
  simp only [hiff]

private lemma sum_clusterIn_eq_clusterOut {V : Type} [Fintype V] [DecidableEq V]
    {L : ℕ} (hL : 0 < L) (V0 : Finset V) (Vc : Fin L → Finset V)
    (M : Finset (V × V))
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hcov : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i)
    (hM_reg : IsDigraphRegular M 1) :
    ∑ c : Fin L, clusterIn Vc M (cycSucc hL c) = ∑ c : Fin L, clusterOut Vc M c := by
  have hreidx : ∑ c : Fin L, clusterIn Vc M (cycSucc hL c) = ∑ c : Fin L, clusterIn Vc M c :=
    Equiv.sum_comp (cycSuccEquiv hL) (fun c => clusterIn Vc M c)
  rw [hreidx]
  have hout_sum : ∑ c : Fin L, clusterOut Vc M c = (M.filter (fun a => a.1 ∉ V0)).card := by
    unfold clusterOut
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨c, haM, hac⟩
        exact ⟨haM, fun h0 => Finset.disjoint_left.1 (hV0_disj c) h0 hac⟩
      · rintro ⟨haM, ha0⟩
        rcases hcov a.1 with h0 | ⟨c, hc⟩
        · exact (ha0 h0).elim
        · exact ⟨c, haM, hc⟩
    · intro i _ j _ hne
      rw [Finset.disjoint_left]
      intro a hai haj
      simp only [Finset.mem_filter] at hai haj
      exact Finset.disjoint_left.1 (hVc_disj i j hne) hai.2 haj.2
  have hin_sum : ∑ c : Fin L, clusterIn Vc M c = (M.filter (fun a => a.2 ∉ V0)).card := by
    unfold clusterIn
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨c, haM, hac⟩
        exact ⟨haM, fun h0 => Finset.disjoint_left.1 (hV0_disj c) h0 hac⟩
      · rintro ⟨haM, ha0⟩
        rcases hcov a.2 with h0 | ⟨c, hc⟩
        · exact (ha0 h0).elim
        · exact ⟨c, haM, hc⟩
    · intro i _ j _ hne
      rw [Finset.disjoint_left]
      intro a hai haj
      simp only [Finset.mem_filter] at hai haj
      exact Finset.disjoint_left.1 (hVc_disj i j hne) hai.2 haj.2
  have hout_V0 : (M.filter (fun a => a.1 ∈ V0)).card = V0.card := by
    rw [card_filter_fst_mem, Finset.sum_congr rfl (fun v _ => (hM_reg v).1),
      Finset.sum_const, smul_eq_mul, mul_one]
  have hin_V0 : (M.filter (fun a => a.2 ∈ V0)).card = V0.card := by
    rw [card_filter_snd_mem, Finset.sum_congr rfl (fun v _ => (hM_reg v).2),
      Finset.sum_const, smul_eq_mul, mul_one]
  have hpart_out :
      (M.filter (fun a => a.1 ∈ V0)).card + (M.filter (fun a => a.1 ∉ V0)).card = M.card :=
    Finset.filter_card_add_filter_neg_card_eq_card _
  have hpart_in :
      (M.filter (fun a => a.2 ∈ V0)).card + (M.filter (fun a => a.2 ∉ V0)).card = M.card :=
    Finset.filter_card_add_filter_neg_card_eq_card _
  omega

private lemma chord_balance_part {V : Type} [Fintype V] [DecidableEq V]
    (L : ℕ) (hL : 0 < L) (V0 : Finset V) (Vc : Fin L → Finset V)
    (R : Finset (Fin L × Fin L)) (ν' : ℝ) (ℓ0 : ℕ)
    (U : IsUniversalWalk hL R ν' ℓ0) (M : Finset (V × V))
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hcov : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i)
    (hM_reg : IsDigraphRegular M 1)
    (_hM_noV0 : ∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ M) :
    ∃ w : Fin L → ℕ,
      (∀ i : Fin L, (w i : ℤ) ≤ 2 * ∑ c : Fin L,
        |(clusterOut Vc M c : ℤ) - (clusterIn Vc M (cycSucc hL c) : ℤ)|) ∧
      (∀ c : Fin L,
        (clusterOut Vc M c : ℤ) +
          ∑ i : Fin L, (w i : ℤ) * (chordSeqOut hL U.len U.seq i c : ℤ) =
        (clusterIn Vc M (cycSucc hL c) : ℤ) +
          ∑ i : Fin L, (w i : ℤ) * (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ)) := by
  let d : Fin L → ℤ := fun c =>
    (clusterIn Vc M (cycSucc hL c) : ℤ) - (clusterOut Vc M c : ℤ)
  have hsum_d : ∑ c : Fin L, d c = 0 := by
    simp only [d, Finset.sum_sub_distrib]
    have hEq := sum_clusterIn_eq_clusterOut hL V0 Vc M hVc_disj hV0_disj hcov hM_reg
    have hEqZ : (∑ c : Fin L, (clusterIn Vc M (cycSucc hL c) : ℤ)) =
        ∑ c : Fin L, (clusterOut Vc M c : ℤ) := by
      exact_mod_cast hEq
    omega
  let S : ℤ := ∑ c : Fin L, |d c|
  let pref : Fin L → ℤ := fun k => ∑ j : Fin L, if j.1 < k.1 then d j else 0
  have hpref_abs : ∀ k : Fin L, |pref k| ≤ S := by
    intro k
    calc |pref k|
        ≤ ∑ j : Fin L, |if j.1 < k.1 then d j else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin L, |d j| := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          split_ifs
          · exact le_rfl
          · simp
  let w : Fin L → ℕ := fun k => (S + pref k).toNat
  have hw_val : ∀ k : Fin L, (w k : ℤ) = S + pref k := by
    intro k
    have hle := hpref_abs k
    have hnn : 0 ≤ S + pref k := by linarith [(abs_le.1 hle).1]
    exact Int.toNat_of_nonneg hnn
  have hpref_step : ∀ c : Fin L, pref (cycSucc hL c) - pref c = d c := by
    intro c
    by_cases hlt : c.1 + 1 < L
    · have hval : (cycSucc hL c).1 = c.1 + 1 := Nat.mod_eq_of_lt hlt
      have hdiff : pref (cycSucc hL c) - pref c =
          ∑ j : Fin L, ((if j.1 < c.1 + 1 then d j else 0) - (if j.1 < c.1 then d j else 0)) := by
        simp only [pref, hval, Finset.sum_sub_distrib]
      rw [hdiff]
      have hterm : ∀ j : Fin L,
          (if j.1 < c.1 + 1 then d j else 0) - (if j.1 < c.1 then d j else 0) =
          if j = c then d c else 0 := by
        intro j
        by_cases hj : j = c
        · subst hj; simp
        · have hne : j.1 ≠ c.1 := fun h => hj (Fin.ext h)
          have hiff : j.1 < c.1 + 1 ↔ j.1 < c.1 := by omega
          simp [hj, hiff]
      simp_rw [hterm]
      simp
    · have hc : c.1 + 1 = L := by omega
      have hval : (cycSucc hL c).1 = 0 := by simp [cycSucc, hc]
      have hp0 : pref (cycSucc hL c) = 0 := by
        dsimp only [pref]
        rw [hval]
        simp
      have hpc : pref c + d c = ∑ j : Fin L, d j := by
        have hsum_split : ∑ j : Fin L, d j =
            (∑ j : Fin L, if j.1 < c.1 then d j else 0) +
            (∑ j : Fin L, if j = c then d j else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hj : j = c
          · subst hj; simp
          · have hltj : j.1 < c.1 := by
              have hne : j.1 ≠ c.1 := fun h => hj (Fin.ext h)
              omega
            simp [hj, hltj]
        rw [hsum_split]
        simp [pref]
      linarith
  refine ⟨w, ?_, ?_⟩
  · intro i
    rw [hw_val i]
    have hle := (abs_le.1 (hpref_abs i)).2
    have hS : S = ∑ c : Fin L,
        |(clusterOut Vc M c : ℤ) - (clusterIn Vc M (cycSucc hL c) : ℤ)| := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      simpa [d] using abs_sub_comm (clusterIn Vc M (cycSucc hL c) : ℤ) (clusterOut Vc M c : ℤ)
    linarith
  · intro c
    have hsum_chord :
        (∑ i : Fin L, (w i : ℤ) * (chordSeqOut hL U.len U.seq i c : ℤ)) -
        (∑ i : Fin L, (w i : ℤ) * (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ)) =
        (w (cycSucc hL c) : ℤ) - (w c : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ i : Fin L,
          (w i : ℤ) * (chordSeqOut hL U.len U.seq i c : ℤ) -
          (w i : ℤ) * (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ) =
          (if i = cycSucc hL c then (w i : ℤ) else 0) - (if i = c then (w i : ℤ) else 0) := by
        intro i
        rw [← mul_sub, chordSeq_diff hL U i c]
        split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib]
      simp
    have hw_diff : (w (cycSucc hL c) : ℤ) - (w c : ℤ) = d c := by
      rw [hw_val, hw_val]
      linarith [hpref_step c]
    dsimp only [d] at hw_diff
    linarith

/-- Proof of `ChordBalanceStatement` (`EFL_HC_S9_BAL`). -/
theorem chord_balance : ChordBalanceStatement :=
  ⟨fun V0 H k hk _ hreg hnoV0 => one_factorize_aux V0 k H hk hreg hnoV0,
   fun L hL V0 Vc R ν' ℓ0 U M hVc_disj hV0_disj hcov hM_reg hM_noV0 =>
     chord_balance_part L hL V0 Vc R ν' ℓ0 U M hVc_disj hV0_disj hcov hM_reg hM_noV0⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Balance
