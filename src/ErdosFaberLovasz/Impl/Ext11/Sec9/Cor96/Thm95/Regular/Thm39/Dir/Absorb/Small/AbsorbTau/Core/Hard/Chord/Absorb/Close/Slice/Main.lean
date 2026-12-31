import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice.Pair

/-!
# Proof of `EFL_HC_S9_CLOSE_SLICE` (`CloseSliceStatement`)

Assembles the per-pair cyclic slices constructed in `Pair.lean` across all `i : Fin L`
to produce `Bc = ⋃_i Bc_i` and `rCA = ⌊closeRhoCA d η * m⌋` satisfying
`GoodCyclicSliceCert`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice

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

section BalanceHelpers

private lemma cycPred_eq_iff' {L : ℕ} (hL : 0 < L) (a b : Fin L) :
    cycPred hL a = b ↔ a = cycSucc hL b := by
  simp only [cycPred, cycSucc, Fin.ext_iff]
  have ha := a.2; have hb := b.2
  by_cases ha0 : a.1 = 0 <;> by_cases hb1 : b.1 + 1 = L
  · have h1 : (a.1 + L - 1) % L = L - 1 := by
      rw [ha0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (b.1 + 1) % L = 0 := by rw [hb1, Nat.mod_self]
    rw [h1, h2]; omega
  · have h1 : (a.1 + L - 1) % L = L - 1 := by
      rw [ha0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (b.1 + 1) % L = b.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  · have h1 : (a.1 + L - 1) % L = a.1 - 1 := by
      have : a.1 + L - 1 = (a.1 - 1) + L := by omega
      rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (b.1 + 1) % L = 0 := by rw [hb1, Nat.mod_self]
    rw [h1, h2]; omega
  · have h1 : (a.1 + L - 1) % L = a.1 - 1 := by
      have : a.1 + L - 1 = (a.1 - 1) + L := by omega
      rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (b.1 + 1) % L = b.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega

private lemma telescope_fin' {α : Type*} [DecidableEq α] (x : α) :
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

private lemma chordSeq_diff' {L : ℕ} (hL : 0 < L) {R : Finset (Fin L × Fin L)}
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
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cycPred_eq_iff']
    rw [hfilt, Finset.card_filter]; push_cast; rfl
  have hin : (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ) =
      ∑ j : Fin (U.len i),
        (if U.seq i ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = cycSucc hL c then (1 : ℤ) else 0) := by
    unfold chordSeqIn; rw [Finset.card_filter]; push_cast; rfl
  rw [hout, hin, telescope_fin' (cycSucc hL c) (U.len i) (U.seq i),
    (U.chord i).start, (U.chord i).finish]
  have hinj : ∀ x y : Fin L, cycSucc hL x = cycSucc hL y ↔ x = y := fun x y => by
    simp only [cycSucc, Fin.ext_iff]
    have hx := x.2; have hy := y.2
    by_cases hx1 : x.1 + 1 = L <;> by_cases hy1 : y.1 + 1 = L
    · rw [hx1, hy1, Nat.mod_self]; omega
    · rw [hx1, Nat.mod_self, Nat.mod_eq_of_lt (show y.1 + 1 < L by omega)]; omega
    · rw [hy1, Nat.mod_self, Nat.mod_eq_of_lt (show x.1 + 1 < L by omega)]; omega
    · rw [Nat.mod_eq_of_lt (show x.1 + 1 < L by omega),
        Nat.mod_eq_of_lt (show y.1 + 1 < L by omega)]; omega
  simp only [hinj]

private lemma sum_chordSeq_bal {L : ℕ} (hL : 0 < L) {R : Finset (Fin L × Fin L)}
    {ν' : ℝ} {ℓ0 : ℕ} (U : IsUniversalWalk hL R ν' ℓ0) (c : Fin L) :
    ∑ i : Fin L, chordSeqOut hL U.len U.seq i c =
      ∑ i : Fin L, chordSeqIn hL U.len U.seq i (cycSucc hL c) := by
  suffices h : (∑ i : Fin L, (chordSeqOut hL U.len U.seq i c : ℤ)) -
      (∑ i : Fin L, (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ)) = 0 by
    exact_mod_cast sub_eq_zero.mp h
  rw [← Finset.sum_sub_distrib]
  simp_rw [chordSeq_diff' hL U _ c, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, sub_self]

private lemma clusterOut_eq_sum_dOut {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}
    (Vc : Fin L → Finset V) (M : Finset (V × V)) (c : Fin L) :
    clusterOut Vc M c = ∑ u ∈ Vc c, dOut M u := by
  unfold clusterOut dOut
  rw [← Finset.card_biUnion]
  · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨he, h1⟩ => ⟨e.1, h1, he, rfl⟩, fun ⟨u, hu, he, h1⟩ => ⟨he, h1 ▸ hu⟩⟩
  · intro _ _ _ _ hne; rw [Finset.disjoint_left]; intro e h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma clusterIn_eq_sum_dIn {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}
    (Vc : Fin L → Finset V) (M : Finset (V × V)) (c : Fin L) :
    clusterIn Vc M c = ∑ w ∈ Vc c, dIn M w := by
  unfold clusterIn dIn
  rw [← Finset.card_biUnion]
  · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨he, h2⟩ => ⟨e.2, h2, he, rfl⟩, fun ⟨w, hw, he, h2⟩ => ⟨he, h2 ▸ hw⟩⟩
  · intro _ _ _ _ hne; rw [Finset.disjoint_left]; intro e h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma clusterOut_biUnion_disj {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (Vc : Fin L → Finset V)
    (F : ι → Finset (V × V)) (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (F a) (F b)) (c : Fin L) :
    clusterOut Vc (s.biUnion F) c = ∑ i ∈ s, clusterOut Vc (F i) c := by
  unfold clusterOut
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  intro a ha b hb hab
  exact (hdisj a ha b hb hab).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma clusterIn_biUnion_disj {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (Vc : Fin L → Finset V)
    (F : ι → Finset (V × V)) (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (F a) (F b)) (c : Fin L) :
    clusterIn Vc (s.biUnion F) c = ∑ i ∈ s, clusterIn Vc (F i) c := by
  unfold clusterIn
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  intro a ha b hb hab
  exact (hdisj a ha b hb hab).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma card_sdiff_filter_ge {α : Type*} [DecidableEq α] (A B : Finset α)
    (P : α → Prop) [DecidablePred P] :
    (A.filter P).card - (B.filter P).card ≤ ((A \ B).filter P).card := by
  have h1 : A.filter P ⊆ (A \ B).filter P ∪ B.filter P := fun x hx => by
    rcases Finset.mem_filter.mp hx with ⟨hxA, hP⟩
    by_cases h : x ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, hP⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxA, h⟩, hP⟩)
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  omega

end BalanceHelpers

set_option maxHeartbeats 800000 in
theorem close_slice : CloseSliceStatement := by
  intro α hα0 hα1 τ hτ0 hτa hτ6 ν hν0 hνt δ0 hδ0 hδ1 d hd0 hd1
  refine ⟨7, le_rfl, min (δ0 / 4) (min (1 / 2) (d / 64)), ?_, ?_, ?_, ?_⟩
  · positivity
  · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  · exact min_le_left _ _
  intro L1 hL1 η hη0 hηd
  set ρ : ℝ := closeRhoCA d η
  have hρ0 : 0 < ρ := by unfold ρ closeRhoCA; positivity
  have hρd : ρ ≤ d / 8 := min_le_right _ _
  have hρη : ρ ≤ η / 2 := min_le_left _ _
  set α0 : ℝ := closeAlpha0 d η
  set τ0 : ℝ := closeTau0 d η
  have hα0 : 0 < α0 := by unfold α0 closeAlpha0; positivity
  have hτ0 : 0 < τ0 := by unfold τ0 closeTau0; positivity
  obtain ⟨m1, hm1⟩ := nat_exp_bound ((3 / 128 : ℝ) * ρ ^ 2) (by positivity)
  obtain ⟨m2, hm2⟩ := nat_sq_exp_bound ((1 / 96 : ℝ) * ρ * d) (by positivity)
  obtain ⟨m3, hm3⟩ := four_pow_exp_sq_bound ((1 / 192 : ℝ) * ρ * (d / 16) * (τ0 / 2) ^ 2) (by positivity)
  obtain ⟨m4, hm4⟩ := four_pow_exp_sq_bound ((3 / 128 : ℝ) * ρ ^ 2 * ((3 / 32 : ℝ) * d) ^ 2) (by positivity)
  obtain ⟨m5, hm5⟩ := exists_nat_gt (32 / ρ)
  set m0 : ℕ := max (max m1 m2) (max (max m3 m4) (max m5 1))
  refine ⟨max 3 (2 * L1 * m0), le_max_left _ _, ?_⟩
  intro n hn V _ _ hcard D hD_loop hD_exp r hr hD_reg ε hε0 hεle V0 L m Vc R hL7 hLL1 hsetup hm4L hrδ γ hγ0 hγle rE ℓ0 U hrE_lo hrE_hi C
  have hL : 0 < L := by omega
  rcases hsetup with ⟨hm_pos, hVc_card, hVc_disj, hV0_disj, hV0_le, hcov, _, _, _, hR_reg, hR_cyc, hdeg_out_D, hdeg_in_D⟩
  -- Deduce m ≥ m0 from |V0| ≤ (1/2) n and L * m = n - |V0|
  have hε_half : ε ≤ 1 / 2 := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_d64 : ε ≤ d / 64 := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hpart_card : V0.card + L * m = n := by
    have hunion : V0 ∪ Finset.univ.biUnion Vc = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact hcov v
    have hdisj_all : Disjoint V0 (Finset.univ.biUnion Vc) :=
      (Finset.disjoint_biUnion_right V0 Finset.univ Vc).mpr fun i _ => hV0_disj i
    have hbiU : (Finset.univ.biUnion Vc).card = L * m := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hVc_disj i j hij)]
      simp [hVc_card]
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj_all, hbiU, Finset.card_univ, hcard] at this
    exact this
  have hm_ge : m0 ≤ m := by
    have hV0R : (V0.card : ℝ) ≤ (n : ℝ) / 2 := by
      rw [hcard] at hV0_le
      have hmul := mul_le_mul_of_nonneg_right hε_half (Nat.cast_nonneg n)
      linarith only [hV0_le, hmul]
    have hLm : (L1 * m0 : ℝ) ≤ (L * m : ℝ) := by
      have h1 : (2 * L1 * m0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
      have h2 : (V0.card : ℝ) + (L * m : ℝ) = (n : ℝ) := by exact_mod_cast hpart_card
      linarith
    have hLmN : L1 * m0 ≤ L * m := by exact_mod_cast hLm
    have : L * m0 ≤ L * m := (Nat.mul_le_mul_right m0 hLL1).trans hLmN
    exact Nat.le_of_mul_le_mul_left this hL
  have hm_m1 : m1 ≤ m := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hm_ge
  have hm_m2 : m2 ≤ m := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hm_ge
  have hm_m3 : m3 ≤ m := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hm_ge
  have hm_m4 : m4 ≤ m := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hm_ge
  have hm_m5 : (32 : ℝ) < ρ * (m : ℝ) := by
    have hm5_le : (m5 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hm_ge
    rw [div_lt_iff₀ hρ0] at hm5
    have hmul := mul_le_mul_of_nonneg_left hm5_le hρ0.le
    linarith only [hm5, hmul]
  -- Define Bnc, rCA, and key rE bounds
  set Bnc : Finset (V × V) := C.Be ∪ C.Bq ∪ C.Bu
  set rCA : ℕ := Nat.floor (ρ * (m : ℝ))
  have hrCA_le_rho : (rCA : ℝ) ≤ ρ * (m : ℝ) := Nat.floor_le (by positivity)
  have hrCA_gt : ρ * (m : ℝ) - 1 < (rCA : ℝ) := Nat.sub_one_lt_floor _
  have hρ_le1 : ρ ≤ 1 := by linarith only [hρd, hd1]
  have hα0_le1 : α0 ≤ 1 := by
    have hα0_eq : α0 = ρ * d / 32 := rfl
    have hρd1 : ρ * d ≤ 1 * 1 := mul_le_mul hρ_le1 hd1.le hd0.le (by norm_num)
    linarith only [hα0_eq, hρd1]
  have hre_bound : (rE : ℝ) ≤ (ρ * d * α0 / 65536 : ℝ) * (m : ℝ) := by
    have h1 : closeRhoE δ0 d η ≤ closeNu0 d η / 16 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : closeNu0 d η ≤ ρ * d * α0 / 4096 := min_le_right _ _
    have h12 : closeRhoE δ0 d η ≤ ρ * d * α0 / 65536 := by linarith only [h1, h2]
    exact hrE_hi.trans (mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg m))
  have hrE_le_rho : (rE : ℝ) ≤ (ρ / 65536 : ℝ) * (m : ℝ) := by
    have hdα : d * α0 ≤ 1 := (mul_le_mul hd1.le hα0_le1 hα0.le (by norm_num)).trans (by norm_num)
    have hcoef : ρ * d * α0 / 65536 ≤ ρ / 65536 := by
      have : ρ * (d * α0) ≤ ρ * 1 := mul_le_mul_of_nonneg_left hdα hρ0.le
      linarith only [this]
    exact hre_bound.trans (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg m))
  have hrE_le_d : (rE : ℝ) ≤ (d / 65536 : ℝ) * (m : ℝ) := by
    have hρα : ρ * α0 ≤ 1 := (mul_le_mul hρ_le1 hα0_le1 hα0.le (by norm_num)).trans (by norm_num)
    have hcoef : ρ * d * α0 / 65536 ≤ d / 65536 := by
      have : d * (ρ * α0) ≤ d * 1 := mul_le_mul_of_nonneg_left hρα hd0.le
      linarith only [this]
    exact hre_bound.trans (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg m))
  have hrE_le_tau : ((rE : ℝ) / 2) ≤ (d / 256 : ℝ) * ((τ0 / 2) * (m : ℝ)) := by
    have hτ_eq : τ0 = α0 / 200 := rfl
    have hda_nn : 0 ≤ d * α0 := by positivity
    have hcoef : ρ * d * α0 / 131072 ≤ (d / 256) * (τ0 / 2) := by
      rw [hτ_eq]
      have h1 : ρ * (d * α0) ≤ 1 * (d * α0) := mul_le_mul_of_nonneg_right hρ_le1 hda_nn
      have h2 : ρ * d * α0 / 131072 ≤ d * α0 / 131072 := by linarith only [h1]
      have h3 : d * α0 / 131072 ≤ d * α0 / 102400 := by
        have : (1 / 131072 : ℝ) ≤ 1 / 102400 := by norm_num
        have := mul_le_mul_of_nonneg_right this hda_nn
        linarith only [this]
      linarith only [h2, h3]
    have hhalf : (rE : ℝ) / 2 ≤ (ρ * d * α0 / 131072 : ℝ) * (m : ℝ) := by linarith only [hre_bound]
    have := hhalf.trans (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg m))
    linarith only [this]
  have hrE_le_m : rE ≤ m := by
    have h1 : (d / 65536 : ℝ) ≤ 1 := by linarith only [hd1]
    have h2 : (rE : ℝ) ≤ (m : ℝ) := by
      calc (rE : ℝ) ≤ (d / 65536 : ℝ) * (m : ℝ) := hrE_le_d
        _ ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg m)
        _ = (m : ℝ) := one_mul _
    exact_mod_cast h2
  -- Cluster balance of Bnc
  have hBnc_bal : ∀ c : Fin L, clusterOut Vc Bnc c = clusterIn Vc Bnc (cycSucc hL c) := by
    intro c
    have hBeq : C.Be ∪ C.Bq = Finset.univ.biUnion (fun j : Fin rE => C.E j ∪ C.Q j) := by
      ext e
      simp only [C.hBe_eq, C.hBq_eq, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
        · exact ⟨j, Or.inl hj⟩
        · exact ⟨j, Or.inr hj⟩
      · rintro ⟨j, hj | hj⟩
        · exact Or.inl ⟨j, hj⟩
        · exact Or.inr ⟨j, hj⟩
    have hEQ_disj : ∀ j1 ∈ (Finset.univ : Finset (Fin rE)), ∀ j2 ∈ Finset.univ, j1 ≠ j2 →
        Disjoint (C.E j1 ∪ C.Q j1) (C.E j2 ∪ C.Q j2) := fun j1 _ j2 _ hne => by
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨C.hE_disj j1 j2 hne, ?_⟩,
        Finset.disjoint_union_right.mpr ⟨?_, C.hQ_disj j1 j2 hne⟩⟩
      · exact C.hdisj_e_q.mono (by rw [C.hBe_eq]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ _))
          (by rw [C.hBq_eq]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ _))
      · exact C.hdisj_e_q.symm.mono (by rw [C.hBq_eq]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ _))
          (by rw [C.hBe_eq]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ _))
    have hBeq_bal : clusterOut Vc (C.Be ∪ C.Bq) c = clusterIn Vc (C.Be ∪ C.Bq) (cycSucc hL c) := by
      rw [hBeq, clusterOut_biUnion_disj _ _ _ hEQ_disj, clusterIn_biUnion_disj _ _ _ hEQ_disj]
      exact Finset.sum_congr rfl fun j _ => C.hEQ_bal j c
    have hBu_out : clusterOut Vc C.Bu c = C.Nu * ∑ i : Fin L, chordSeqOut hL U.len U.seq i c := by
      rw [C.hBu_eq, clusterOut_biUnion_disj _ _ _ (fun i1 _ i2 _ hne => by
        rw [Finset.disjoint_biUnion_left]; intro s1 _
        rw [Finset.disjoint_biUnion_right]; intro s2 _
        exact C.hP_disj i1 i2 s1 s2 (fun h => hne (congrArg Prod.fst h)))]
      calc ∑ i : Fin L, clusterOut Vc (Finset.univ.biUnion (C.P i)) c
          = ∑ i : Fin L, ∑ s : Fin C.Nu, clusterOut Vc (C.P i s) c :=
            Finset.sum_congr rfl fun i _ => clusterOut_biUnion_disj _ _ _
              (fun s1 _ s2 _ hne => C.hP_disj i i s1 s2 (fun h => hne (congrArg Prod.snd h))) c
        _ = ∑ i : Fin L, ∑ _s : Fin C.Nu, chordSeqOut hL U.len U.seq i c :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => (C.hP_copy i s).2.2.1 c
        _ = _ := by simp [Finset.mul_sum]
    have hBu_in : clusterIn Vc C.Bu (cycSucc hL c) =
        C.Nu * ∑ i : Fin L, chordSeqIn hL U.len U.seq i (cycSucc hL c) := by
      rw [C.hBu_eq, clusterIn_biUnion_disj _ _ _ (fun i1 _ i2 _ hne => by
        rw [Finset.disjoint_biUnion_left]; intro s1 _
        rw [Finset.disjoint_biUnion_right]; intro s2 _
        exact C.hP_disj i1 i2 s1 s2 (fun h => hne (congrArg Prod.fst h)))]
      calc ∑ i : Fin L, clusterIn Vc (Finset.univ.biUnion (C.P i)) (cycSucc hL c)
          = ∑ i : Fin L, ∑ s : Fin C.Nu, clusterIn Vc (C.P i s) (cycSucc hL c) :=
            Finset.sum_congr rfl fun i _ => clusterIn_biUnion_disj _ _ _
              (fun s1 _ s2 _ hne => C.hP_disj i i s1 s2 (fun h => hne (congrArg Prod.snd h))) (cycSucc hL c)
        _ = ∑ i : Fin L, ∑ _s : Fin C.Nu, chordSeqIn hL U.len U.seq i (cycSucc hL c) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => (C.hP_copy i s).2.2.2 (cycSucc hL c)
        _ = _ := by simp [Finset.mul_sum]
    have hBu_bal : clusterOut Vc C.Bu c = clusterIn Vc C.Bu (cycSucc hL c) := by
      rw [hBu_out, hBu_in, sum_chordSeq_bal hL U c]
    have hdisj_eq_u : Disjoint (C.Be ∪ C.Bq) C.Bu :=
      Finset.disjoint_union_left.mpr ⟨C.hdisj_e_u, C.hdisj_q_u⟩
    have hBnc_out : clusterOut Vc Bnc c = clusterOut Vc (C.Be ∪ C.Bq) c + clusterOut Vc C.Bu c := by
      unfold clusterOut
      rw [show Bnc = (C.Be ∪ C.Bq) ∪ C.Bu from rfl, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj_eq_u.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hBnc_in : clusterIn Vc Bnc (cycSucc hL c) =
        clusterIn Vc (C.Be ∪ C.Bq) (cycSucc hL c) + clusterIn Vc C.Bu (cycSucc hL c) := by
      unfold clusterIn
      rw [show Bnc = (C.Be ∪ C.Bq) ∪ C.Bu from rfl, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj_eq_u.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [hBnc_out, hBnc_in, hBeq_bal, hBu_bal]
  -- Apply exists_good_cyclic_slice_pair to every cluster index i : Fin L
  have hpair : ∀ i : Fin L, ∃ Bc_i : Finset (V × V),
      Bc_i ⊆ (D \ Bnc).filter (fun e => e.1 ∈ Vc i ∧ e.2 ∈ Vc (cycSucc hL i)) ∧
      (∀ u ∈ Vc i, (Bc_i.filter (fun e => e.1 = u)).card = rCA - dOut Bnc u) ∧
      (∀ w ∈ Vc (cycSucc hL i), (Bc_i.filter (fun e => e.2 = w)).card = rCA - dIn Bnc w) ∧
      (∀ j : Fin rE, ∀ u ∈ Vc i, (ρ * d / 8) * (m : ℝ) ≤
        (((Vc (cycSucc hL i)).filter (fun w =>
          (u, w) ∈ Bc_i ∧ dOut (C.E j ∪ C.Q j) w = 0 ∧ dIn (C.E j ∪ C.Q j) w = 0)).card : ℝ)) ∧
      (∀ j : Fin rE, ∀ w ∈ Vc (cycSucc hL i), (ρ * d / 8) * (m : ℝ) ≤
        (((Vc i).filter (fun u =>
          (u, w) ∈ Bc_i ∧ dOut (C.E j ∪ C.Q j) u = 0 ∧ dIn (C.E j ∪ C.Q j) u = 0)).card : ℝ)) ∧
      (∀ X Y : Finset V, X ⊆ Vc i → Y ⊆ Vc (cycSucc hL i) →
        (τ0 / 2) * (m : ℝ) ≤ (X.card : ℝ) → (τ0 / 2) * (m : ℝ) ≤ (Y.card : ℝ) →
        d / 16 < pairDensity D X Y →
        (ρ / 4) * (pairArcCard D X Y : ℝ) ≤
          ((Bc_i.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ)) := by
    intro i
    have hA : (Vc i).card = m := hVc_card i
    have hB : (Vc (cycSucc hL i)).card = m := hVc_card (cycSucc hL i)
    have hdeg_out_Bnc : ∀ u ∈ Vc i, (dOut Bnc u : ℝ) ≤ (rE : ℝ) / 2 := fun u hu => by
      have h : dOut Bnc u ≤ rE / 2 := (C.hnoncyc_deg u (Finset.disjoint_right.mp (hV0_disj i) hu)).1
      have h2 : 2 * dOut Bnc u ≤ rE := by omega
      have h2R : 2 * (dOut Bnc u : ℝ) ≤ (rE : ℝ) := by exact_mod_cast h2
      linarith only [h2R]
    have hdeg_in_Bnc : ∀ w ∈ Vc (cycSucc hL i), (dIn Bnc w : ℝ) ≤ (rE : ℝ) / 2 := fun w hw => by
      have h : dIn Bnc w ≤ rE / 2 := (C.hnoncyc_deg w (Finset.disjoint_right.mp (hV0_disj (cycSucc hL i)) hw)).2
      have h2 : 2 * dIn Bnc w ≤ rE := by omega
      have h2R : 2 * (dIn Bnc w : ℝ) ≤ (rE : ℝ) := by exact_mod_cast h2
      linarith only [h2R]
    have hsum_i : ∑ u ∈ Vc i, (rCA - dOut Bnc u) = ∑ w ∈ Vc (cycSucc hL i), (rCA - dIn Bnc w) := by
      have hle_out : ∀ u ∈ Vc i, dOut Bnc u ≤ rCA := fun u hu => by
        have h := hdeg_out_Bnc u hu
        exact_mod_cast (by linarith only [h, hrE_le_rho, hrCA_gt, hm_m5] : (dOut Bnc u : ℝ) ≤ (rCA : ℝ))
      have hle_in : ∀ w ∈ Vc (cycSucc hL i), dIn Bnc w ≤ rCA := fun w hw => by
        have h := hdeg_in_Bnc w hw
        exact_mod_cast (by linarith only [h, hrE_le_rho, hrCA_gt, hm_m5] : (dIn Bnc w : ℝ) ≤ (rCA : ℝ))
      have h1 : (∑ u ∈ Vc i, (rCA - dOut Bnc u)) + clusterOut Vc Bnc i = m * rCA := by
        rw [clusterOut_eq_sum_dOut, ← Finset.sum_add_distrib]
        calc ∑ u ∈ Vc i, (rCA - dOut Bnc u + dOut Bnc u) = ∑ _u ∈ Vc i, rCA :=
              Finset.sum_congr rfl fun u hu => Nat.sub_add_cancel (hle_out u hu)
          _ = m * rCA := by simp [hA]
      have h2 : (∑ w ∈ Vc (cycSucc hL i), (rCA - dIn Bnc w)) + clusterIn Vc Bnc (cycSucc hL i) = m * rCA := by
        rw [clusterIn_eq_sum_dIn, ← Finset.sum_add_distrib]
        calc ∑ w ∈ Vc (cycSucc hL i), (rCA - dIn Bnc w + dIn Bnc w) = ∑ _w ∈ Vc (cycSucc hL i), rCA :=
              Finset.sum_congr rfl fun w hw => Nat.sub_add_cancel (hle_in w hw)
          _ = m * rCA := by simp [hB]
      have hbal := hBnc_bal i
      omega
    have hPav_out : ∀ j u, u ∈ Vc i →
        (3 / 8 : ℝ) * d * (m : ℝ) ≤
          ((((Vc (cycSucc hL i)).filter (fun w =>
              dOut (C.E j ∪ C.Q j) w = 0 ∧ dIn (C.E j ∪ C.Q j) w = 0)).filter
            (fun w => (u, w) ∈ D \ Bnc)).card : ℝ) := by
      intro j u hu
      set P := (Vc (cycSucc hL i)).filter (fun w => dOut (C.E j ∪ C.Q j) w = 0 ∧ dIn (C.E j ∪ C.Q j) w = 0)
      have h1 : (d / 2) * (m : ℝ) ≤ ((P.filter (fun w => (u, w) ∈ D)).card : ℝ) := by
        have hEq : P.filter (fun w => (u, w) ∈ D) =
            (Vc (cycSucc hL i)).filter (fun w =>
              (u, w) ∈ D ∧ dOut (C.E j ∪ C.Q j) w = 0 ∧ dIn (C.E j ∪ C.Q j) w = 0) := by
          ext w; simp only [P, Finset.mem_filter]; tauto
        rw [hEq]; exact C.hEQ_avoid_D_out j i u hu
      have hle_Bnc : (dOut Bnc u : ℝ) ≤ (rE : ℝ) / 2 := hdeg_out_Bnc u hu
      have hsub2 : (P.filter (fun w => (u, w) ∈ D)).card - dOut Bnc u ≤
          (P.filter (fun w => (u, w) ∈ D \ Bnc)).card := by
        have : P.filter (fun w => (u, w) ∈ D) ⊆
            P.filter (fun w => (u, w) ∈ D \ Bnc) ∪ (Bnc.filter (fun e => e.1 = u)).image Prod.snd := by
          intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwP, hwD⟩
          by_cases h : (u, w) ∈ Bnc
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, w), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwP, Finset.mem_sdiff.mpr ⟨hwD, h⟩⟩)
        have hcard := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
        have himg : ((Bnc.filter (fun e => e.1 = u)).image Prod.snd).card ≤ dOut Bnc u := Finset.card_image_le
        omega
      have hleR : ((P.filter (fun w => (u, w) ∈ D)).card : ℝ) - (dOut Bnc u : ℝ) ≤
          ((P.filter (fun w => (u, w) ∈ D \ Bnc)).card : ℝ) := by
        by_cases h : dOut Bnc u ≤ (P.filter (fun w => (u, w) ∈ D)).card
        · have hsub_eq : (((P.filter (fun w => (u, w) ∈ D)).card - dOut Bnc u : ℕ) : ℝ) =
              ((P.filter (fun w => (u, w) ∈ D)).card : ℝ) - (dOut Bnc u : ℝ) := Nat.cast_sub h
          have hsub2R : (((P.filter (fun w => (u, w) ∈ D)).card - dOut Bnc u : ℕ) : ℝ) ≤
              ((P.filter (fun w => (u, w) ∈ D \ Bnc)).card : ℝ) := by exact_mod_cast hsub2
          linarith only [hsub_eq, hsub2R]
        · push_neg at h
          have hltR : ((P.filter (fun w => (u, w) ∈ D)).card : ℝ) < (dOut Bnc u : ℝ) := by exact_mod_cast h
          linarith only [hltR, Nat.cast_nonneg (α := ℝ) (P.filter (fun w => (u, w) ∈ D \ Bnc)).card]
      linarith only [h1, hleR, hle_Bnc, hrE_le_d]
    have hPav_in : ∀ j w, w ∈ Vc (cycSucc hL i) →
        (3 / 8 : ℝ) * d * (m : ℝ) ≤
          ((((Vc i).filter (fun u =>
              dOut (C.E j ∪ C.Q j) u = 0 ∧ dIn (C.E j ∪ C.Q j) u = 0)).filter
            (fun u => (u, w) ∈ D \ Bnc)).card : ℝ) := by
      intro j w hw
      set P := (Vc i).filter (fun u => dOut (C.E j ∪ C.Q j) u = 0 ∧ dIn (C.E j ∪ C.Q j) u = 0)
      have h1 : (d / 2) * (m : ℝ) ≤ ((P.filter (fun u => (u, w) ∈ D)).card : ℝ) := by
        have hEq : P.filter (fun u => (u, w) ∈ D) =
            (Vc i).filter (fun u =>
              (u, w) ∈ D ∧ dOut (C.E j ∪ C.Q j) u = 0 ∧ dIn (C.E j ∪ C.Q j) u = 0) := by
          ext u; simp only [P, Finset.mem_filter]; tauto
        rw [hEq]; exact C.hEQ_avoid_D_in j i w hw
      have hsub2 : (P.filter (fun u => (u, w) ∈ D)).card - dIn Bnc w ≤
          (P.filter (fun u => (u, w) ∈ D \ Bnc)).card := by
        have : P.filter (fun u => (u, w) ∈ D) ⊆
            P.filter (fun u => (u, w) ∈ D \ Bnc) ∪ (Bnc.filter (fun e => e.2 = w)).image Prod.fst := by
          intro u hu; rcases Finset.mem_filter.mp hu with ⟨huP, huD⟩
          by_cases h : (u, w) ∈ Bnc
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, w), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huP, Finset.mem_sdiff.mpr ⟨huD, h⟩⟩)
        have hcard := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
        have himg : ((Bnc.filter (fun e => e.2 = w)).image Prod.fst).card ≤ dIn Bnc w := Finset.card_image_le
        omega
      have hleR : ((P.filter (fun u => (u, w) ∈ D)).card : ℝ) - (dIn Bnc w : ℝ) ≤
          ((P.filter (fun u => (u, w) ∈ D \ Bnc)).card : ℝ) := by
        by_cases h : dIn Bnc w ≤ (P.filter (fun u => (u, w) ∈ D)).card
        · have hsub_eq : (((P.filter (fun u => (u, w) ∈ D)).card - dIn Bnc w : ℕ) : ℝ) =
              ((P.filter (fun u => (u, w) ∈ D)).card : ℝ) - (dIn Bnc w : ℝ) := Nat.cast_sub h
          have hsub2R : (((P.filter (fun u => (u, w) ∈ D)).card - dIn Bnc w : ℕ) : ℝ) ≤
              ((P.filter (fun u => (u, w) ∈ D \ Bnc)).card : ℝ) := by exact_mod_cast hsub2
          linarith only [hsub_eq, hsub2R]
        · push_neg at h
          have hltR : ((P.filter (fun u => (u, w) ∈ D)).card : ℝ) < (dIn Bnc w : ℝ) := by exact_mod_cast h
          linarith only [hltR, Nat.cast_nonneg (α := ℝ) (P.filter (fun u => (u, w) ∈ D \ Bnc)).card]
      linarith only [h1, hleR, hdeg_in_Bnc w hw, hrE_le_d]
    obtain ⟨Bc_i, hsub, hout, hin, hav_o, hav_i, hgood⟩ :=
      exists_good_cyclic_slice_pair (Vc i) (Vc (cycSucc hL i)) m hm_pos hA hB D Bnc rE rCA
        ρ d τ0 hρ0 hd0 hd1 hρd hτ0 hsum_i
        (fun u hu => by
          have hb := hdeg_out_Bnc u hu
          have : ((rCA - dOut Bnc u : ℕ) : ℝ) = (rCA : ℝ) - (dOut Bnc u : ℝ) :=
            Nat.cast_sub (by exact_mod_cast (by linarith : (dOut Bnc u : ℝ) ≤ (rCA : ℝ)))
          linarith)
        (fun u hu => by
          have : ((rCA - dOut Bnc u : ℕ) : ℝ) ≤ (rCA : ℝ) := by exact_mod_cast Nat.sub_le _ _
          linarith)
        (fun w hw => by
          have hb := hdeg_in_Bnc w hw
          have : ((rCA - dIn Bnc w : ℕ) : ℝ) = (rCA : ℝ) - (dIn Bnc w : ℝ) :=
            Nat.cast_sub (by exact_mod_cast (by linarith : (dIn Bnc w : ℝ) ≤ (rCA : ℝ)))
          linarith)
        (fun w hw => by
          have : ((rCA - dIn Bnc w : ℕ) : ℝ) ≤ (rCA : ℝ) := by exact_mod_cast Nat.sub_le _ _
          linarith)
        (fun u hu => by
          have hD := hdeg_out_D i u hu
          have hBnc := hdeg_out_Bnc u hu
          have hsub_le : (pairArcCard D {u} (Vc (cycSucc hL i)) : ℝ) - (dOut Bnc u : ℝ) ≤
              (((D \ Bnc).filter (fun e => e.1 = u ∧ e.2 ∈ Vc (cycSucc hL i))).card : ℝ) := by
            have h1 : D.filter (fun e => e.1 = u ∧ e.2 ∈ Vc (cycSucc hL i)) ⊆
                (D \ Bnc).filter (fun e => e.1 = u ∧ e.2 ∈ Vc (cycSucc hL i)) ∪ Bnc.filter (fun e => e.1 = u) := by
              intro e he; rcases Finset.mem_filter.mp he with ⟨heD, h1, h2⟩
              by_cases h : e ∈ Bnc
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, h1⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heD, h⟩, h1, h2⟩)
            have hc : (pairArcCard D {u} (Vc (cycSucc hL i)) : ℝ) ≤
                (((D \ Bnc).filter (fun e => e.1 = u ∧ e.2 ∈ Vc (cycSucc hL i))).card : ℝ) + (dOut Bnc u : ℝ) := by
              have hcard := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
              have heq : pairArcCard D {u} (Vc (cycSucc hL i)) = (D.filter (fun e => e.1 = u ∧ e.2 ∈ Vc (cycSucc hL i))).card := by
                unfold pairArcCard; congr 1; ext e; simp
              rw [heq]; exact_mod_cast hcard
            linarith only [hc]
          have hεm : ε * (m : ℝ) ≤ (d / 64) * (m : ℝ) := mul_le_mul_of_nonneg_right hε_d64 (Nat.cast_nonneg m)
          linarith only [hsub_le, hD, hBnc, hrE_le_d, hεm])
        (fun w hw => by
          have hD := hdeg_in_D i w hw
          have hBnc := hdeg_in_Bnc w hw
          have hsub_le : (pairArcCard D (Vc i) {w} : ℝ) - (dIn Bnc w : ℝ) ≤
              (((D \ Bnc).filter (fun e => e.1 ∈ Vc i ∧ e.2 = w)).card : ℝ) := by
            have h1 : D.filter (fun e => e.1 ∈ Vc i ∧ e.2 = w) ⊆
                (D \ Bnc).filter (fun e => e.1 ∈ Vc i ∧ e.2 = w) ∪ Bnc.filter (fun e => e.2 = w) := by
              intro e he; rcases Finset.mem_filter.mp he with ⟨heD, h1, h2⟩
              by_cases h : e ∈ Bnc
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, h2⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heD, h⟩, h1, h2⟩)
            have hc : (pairArcCard D (Vc i) {w} : ℝ) ≤
                (((D \ Bnc).filter (fun e => e.1 ∈ Vc i ∧ e.2 = w)).card : ℝ) + (dIn Bnc w : ℝ) := by
              have hcard := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
              have heq : pairArcCard D (Vc i) {w} = (D.filter (fun e => e.1 ∈ Vc i ∧ e.2 = w)).card := by
                unfold pairArcCard; congr 1; ext e; simp
              rw [heq]; exact_mod_cast hcard
            linarith only [hc]
          have hεm : ε * (m : ℝ) ≤ (d / 64) * (m : ℝ) := mul_le_mul_of_nonneg_right hε_d64 (Nat.cast_nonneg m)
          linarith only [hsub_le, hD, hBnc, hrE_le_d, hεm])
        (fun S T hSA hTB hSc hTc => by
          have hreg := hR_reg (i, cycSucc hL i) (hR_cyc i)
          have hε_le_332 : ε ≤ (3 / 32 : ℝ) * d := by linarith only [hε_d64, hd0]
          have hεS : ε * ((Vc i).card : ℝ) ≤ (S.card : ℝ) := by
            rw [hA]
            exact (mul_le_mul_of_nonneg_right hε_le_332 (Nat.cast_nonneg m)).trans hSc
          have hεT : ε * ((Vc (cycSucc hL i)).card : ℝ) ≤ (T.card : ℝ) := by
            rw [hB]
            exact (mul_le_mul_of_nonneg_right hε_le_332 (Nat.cast_nonneg m)).trans hTc
          have hpd := (abs_le.mp (hreg.1 S T hSA hTB hεS hεT)).2
          have hSTpos : 0 < (S.card : ℝ) * (T.card : ℝ) :=
            mul_pos (lt_of_lt_of_le (by positivity) hSc) (lt_of_lt_of_le (by positivity) hTc)
          have hpairD : (d - ε) * ((S.card : ℝ) * (T.card : ℝ)) ≤ (pairArcCard D S T : ℝ) := by
            have : d - ε ≤ pairDensity D S T := by linarith [hreg.2]
            unfold pairDensity at this; rwa [le_div_iff₀ hSTpos] at this
          have hBnc_ST : ((Bnc.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) ≤ ((rE : ℝ) / 2) * (S.card : ℝ) := by
            have hc : (Bnc.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card =
                ∑ u ∈ S, (Bnc.filter (fun e => e.1 = u ∧ e.2 ∈ T)).card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_biUnion]
                exact ⟨fun ⟨h, h1, h2⟩ => ⟨e.1, h1, h, rfl, h2⟩, fun ⟨u, hu, h, h1, h2⟩ => ⟨h, h1 ▸ hu, h2⟩⟩
              · intro _ _ _ _ hne; rw [Finset.disjoint_left]; intro e h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
            calc ((Bnc.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ)
                = ∑ u ∈ S, ((Bnc.filter (fun e => e.1 = u ∧ e.2 ∈ T)).card : ℝ) := by rw [hc, Nat.cast_sum]
              _ ≤ ∑ _u ∈ S, ((rE : ℝ) / 2) := Finset.sum_le_sum fun u hu => by
                  have hsub_u : Bnc.filter (fun e => e.1 = u ∧ e.2 ∈ T) ⊆ Bnc.filter (fun e => e.1 = u) :=
                    fun e he => by rcases Finset.mem_filter.mp he with ⟨h1, h2, _⟩; exact Finset.mem_filter.mpr ⟨h1, h2⟩
                  have hle_u : ((Bnc.filter (fun e => e.1 = u ∧ e.2 ∈ T)).card : ℝ) ≤ (dOut Bnc u : ℝ) := by
                    exact_mod_cast Finset.card_le_card hsub_u
                  exact hle_u.trans (hdeg_out_Bnc u (hSA hu))
              _ = ((rE : ℝ) / 2) * (S.card : ℝ) := by simp [mul_comm]
          have hdiff : (pairArcCard D S T : ℝ) - ((Bnc.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) ≤
              (((D \ Bnc).filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by
            have h1 := card_sdiff_filter_ge D Bnc (fun e => e.1 ∈ S ∧ e.2 ∈ T)
            unfold pairArcCard
            by_cases hle : (Bnc.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card ≤ (D.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card
            · have hsubR : (((D.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card - (Bnc.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℕ) : ℝ) =
                  ((D.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) - ((Bnc.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) :=
                Nat.cast_sub hle
              have h1R : (((D.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card - (Bnc.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℕ) : ℝ) ≤
                  (((D \ Bnc).filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by exact_mod_cast h1
              linarith only [hsubR, h1R]
            · push_neg at hle
              have hltR : ((D.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) < ((Bnc.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by
                exact_mod_cast hle
              linarith only [hltR, Nat.cast_nonneg (α := ℝ) ((D \ Bnc).filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card]
          have hτ_le_332d : τ0 / 2 ≤ (3 / 32 : ℝ) * d := by
            have hτ_eq : τ0 = α0 / 200 := rfl
            have hα_eq : α0 = ρ * d / 32 := rfl
            have hρd_le : ρ * d ≤ 1 * d := mul_le_mul_of_nonneg_right hρ_le1 hd0.le
            linarith only [hτ_eq, hα_eq, hρd_le, hd0]
          have hT_ge_tau : (τ0 / 2) * (m : ℝ) ≤ (T.card : ℝ) :=
            (mul_le_mul_of_nonneg_right hτ_le_332d (Nat.cast_nonneg m)).trans hTc
          have hrE_T : (rE : ℝ) / 2 ≤ (d / 256) * (T.card : ℝ) :=
            hrE_le_tau.trans (mul_le_mul_of_nonneg_left hT_ge_tau (by positivity))
          have hBnc_ST2 : ((Bnc.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) ≤ (d / 256) * ((S.card : ℝ) * (T.card : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_right hrE_T (Nat.cast_nonneg S.card)
            linarith only [hBnc_ST, hmul]
          have hεST : ε * ((S.card : ℝ) * (T.card : ℝ)) ≤ (d / 64) * ((S.card : ℝ) * (T.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hε_d64 hSTpos.le
          have hdST : 0 ≤ d * ((S.card : ℝ) * (T.card : ℝ)) := by positivity
          linarith only [hpairD, hBnc_ST2, hdiff, hεST, hdST])
        (fun j u => (Vc (cycSucc hL i)).filter (fun w => dOut (C.E j ∪ C.Q j) w = 0 ∧ dIn (C.E j ∪ C.Q j) w = 0))
        (fun j w => (Vc i).filter (fun u => dOut (C.E j ∪ C.Q j) u = 0 ∧ dIn (C.E j ∪ C.Q j) u = 0))
        (fun _ _ => Finset.filter_subset _ _)
        (fun _ _ => Finset.filter_subset _ _)
        hPav_out hPav_in
        (fun X Y hXA hYB hXc hYc hdens => by
          have hBnc_XY : ((Bnc.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) ≤ ((rE : ℝ) / 2) * (X.card : ℝ) := by
            have hc : (Bnc.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card =
                ∑ u ∈ X, (Bnc.filter (fun e => e.1 = u ∧ e.2 ∈ Y)).card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_biUnion]
                exact ⟨fun ⟨h, h1, h2⟩ => ⟨e.1, h1, h, rfl, h2⟩, fun ⟨u, hu, h, h1, h2⟩ => ⟨h, h1 ▸ hu, h2⟩⟩
              · intro _ _ _ _ hne; rw [Finset.disjoint_left]; intro e h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
            calc ((Bnc.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ)
                = ∑ u ∈ X, ((Bnc.filter (fun e => e.1 = u ∧ e.2 ∈ Y)).card : ℝ) := by rw [hc, Nat.cast_sum]
              _ ≤ ∑ _u ∈ X, ((rE : ℝ) / 2) := Finset.sum_le_sum fun u hu => by
                  have hsub_u : Bnc.filter (fun e => e.1 = u ∧ e.2 ∈ Y) ⊆ Bnc.filter (fun e => e.1 = u) :=
                    fun e he => by rcases Finset.mem_filter.mp he with ⟨h1, h2, _⟩; exact Finset.mem_filter.mpr ⟨h1, h2⟩
                  have hle_u : ((Bnc.filter (fun e => e.1 = u ∧ e.2 ∈ Y)).card : ℝ) ≤ (dOut Bnc u : ℝ) := by
                    exact_mod_cast Finset.card_le_card hsub_u
                  exact hle_u.trans (hdeg_out_Bnc u (hXA hu))
              _ = ((rE : ℝ) / 2) * (X.card : ℝ) := by simp [mul_comm]
          have hXYpos : 0 < (X.card : ℝ) * (Y.card : ℝ) :=
            mul_pos (lt_of_lt_of_le (by positivity) hXc) (lt_of_lt_of_le (by positivity) hYc)
          have hpairD : (d / 16) * ((X.card : ℝ) * (Y.card : ℝ)) < (pairArcCard D X Y : ℝ) := by
            unfold pairDensity at hdens; rwa [lt_div_iff₀ hXYpos] at hdens
          have hdiff : (pairArcCard D X Y : ℝ) - ((Bnc.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) ≤
              (((D \ Bnc).filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) := by
            have h1 := card_sdiff_filter_ge D Bnc (fun e => e.1 ∈ X ∧ e.2 ∈ Y)
            unfold pairArcCard
            by_cases hle : (Bnc.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card ≤ (D.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card
            · have hsubR : (((D.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card - (Bnc.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℕ) : ℝ) =
                  ((D.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) - ((Bnc.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) :=
                Nat.cast_sub hle
              have h1R : (((D.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card - (Bnc.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℕ) : ℝ) ≤
                  (((D \ Bnc).filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) := by exact_mod_cast h1
              linarith only [hsubR, h1R]
            · push_neg at hle
              have hltR : ((D.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) < ((Bnc.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) := by
                exact_mod_cast hle
              linarith only [hltR, Nat.cast_nonneg (α := ℝ) ((D \ Bnc).filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card]
          have hrE_Y : (rE : ℝ) / 2 ≤ (d / 256) * (Y.card : ℝ) :=
            hrE_le_tau.trans (mul_le_mul_of_nonneg_left hYc (by positivity))
          have hBnc_XY2 : ((Bnc.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) ≤ (d / 256) * ((X.card : ℝ) * (Y.card : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_right hrE_Y (Nat.cast_nonneg X.card)
            linarith only [hBnc_XY, hmul]
          linarith only [hpairD, hBnc_XY2, hdiff])
        (by
          rw [show -(3 / 128 : ℝ) * ρ ^ 2 * (m : ℝ) = -(3 / 128 * ρ ^ 2) * (m : ℝ) by ring]
          exact hm1 m hm_m1)
        (by
          have hre_m : (rE : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrE_le_m
          have h1 : 2 * (rE : ℝ) * (m : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_right hre_m (Nat.cast_nonneg m)
            have hsq : (m : ℝ) ^ 2 = (m : ℝ) * (m : ℝ) := by ring
            linarith only [hmul, hsq]
          calc 2 * (rE : ℝ) * (m : ℝ) * Real.exp (-(1 / 96) * ρ * d * (m : ℝ))
              ≤ 2 * (m : ℝ) ^ 2 * Real.exp (-(1 / 96) * ρ * d * (m : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = 2 * (m : ℝ) ^ 2 * Real.exp (-(1 / 96 * ρ * d) * (m : ℝ)) := by
                rw [show -(1 / 96 : ℝ) * ρ * d * (m : ℝ) = -(1 / 96 * ρ * d) * (m : ℝ) by ring]
            _ < 1 / 4 := hm2 m hm_m2)
        (by
          rw [show -(1 / 192 : ℝ) * ρ * (d / 16) * (τ0 / 2) ^ 2 * (m : ℝ) ^ 2 =
              -(1 / 192 * ρ * (d / 16) * (τ0 / 2) ^ 2) * (m : ℝ) ^ 2 by ring]
          exact hm3 m hm_m3)
        (by
          rw [show -(3 / 128 : ℝ) * ρ ^ 2 * ((3 / 32 : ℝ) * d) ^ 2 * (m : ℝ) ^ 2 =
              -(3 / 128 * ρ ^ 2 * (3 / 32 * d) ^ 2) * (m : ℝ) ^ 2 by ring]
          exact hm4 m hm_m4)
    refine ⟨Bc_i, hsub, hout, hin, ?_, ?_, hgood⟩
    · intro j u hu
      have hEq :
          ((Vc (cycSucc hL i)).filter (fun w => dOut (C.E j ∪ C.Q j) w = 0 ∧ dIn (C.E j ∪ C.Q j) w = 0)).filter
            (fun w => (u, w) ∈ Bc_i) =
          (Vc (cycSucc hL i)).filter (fun w =>
            (u, w) ∈ Bc_i ∧ dOut (C.E j ∪ C.Q j) w = 0 ∧ dIn (C.E j ∪ C.Q j) w = 0) := by
        ext w; simp only [Finset.mem_filter]; tauto
      rw [← hEq]; exact hav_o j u hu
    · intro j w hw
      have hEq :
          ((Vc i).filter (fun u => dOut (C.E j ∪ C.Q j) u = 0 ∧ dIn (C.E j ∪ C.Q j) u = 0)).filter
            (fun u => (u, w) ∈ Bc_i) =
          (Vc i).filter (fun u =>
            (u, w) ∈ Bc_i ∧ dOut (C.E j ∪ C.Q j) u = 0 ∧ dIn (C.E j ∪ C.Q j) u = 0) := by
        ext u; simp only [Finset.mem_filter]; tauto
      rw [← hEq]; exact hav_i j w hw
  choose Bc_i hBc_i_sub hBc_i_out hBc_i_in hBc_i_av_o hBc_i_av_i hBc_i_good using hpair
  set Bc : Finset (V × V) := Finset.univ.biUnion Bc_i
  have hBc_i_disj : ∀ i1 i2 : Fin L, i1 ≠ i2 → Disjoint (Bc_i i1) (Bc_i i2) := fun i1 i2 hne =>
    Finset.disjoint_left.mpr fun e h1 h2 =>
      Finset.disjoint_left.mp (hVc_disj i1 i2 hne) (Finset.mem_filter.mp (hBc_i_sub i1 h1)).2.1
        (Finset.mem_filter.mp (hBc_i_sub i2 h2)).2.1
  refine ⟨Bc, rCA, {
    hBc_sub := fun e he => by
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hBc_i_sub i hi)).1).1
    hBc_disj := Finset.disjoint_left.mpr fun e he hBnc => by
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hBc_i_sub i hi)).1).2 hBnc
    hBc_cyclic := fun u v huv => by
      rcases Finset.mem_biUnion.mp huv with ⟨i, _, hi⟩
      exact ⟨i, (Finset.mem_filter.mp (hBc_i_sub i hi)).2⟩
    hrCA_ge := by
      exact_mod_cast (by linarith only [hrE_le_rho, hrCA_gt, hm_m5] : (rE : ℝ) + 1 ≤ (rCA : ℝ))
    hrCA_le := by
      have h1 : ρ * (m : ℝ) ≤ (η / 2) * (m : ℝ) := mul_le_mul_of_nonneg_right hρη (Nat.cast_nonneg m)
      have h2 : 0 ≤ η * (m : ℝ) := mul_nonneg hη0.le (Nat.cast_nonneg m)
      linarith only [hrCA_le_rho, h1, h2]
    hBc_deg := fun v hv => by
      rcases hcov v with hV0 | ⟨i, hvi⟩
      · exact absurd hV0 hv
      · constructor
        · have heq : dOut Bc v = ((Bc_i i).filter (fun e => e.1 = v)).card := by
            unfold dOut; congr 1; ext e; simp only [Bc, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨j, hj⟩, h1⟩
              have hej : j = i := by
                by_contra hne
                exact Finset.disjoint_left.mp (hVc_disj j i hne)
                  (h1 ▸ (Finset.mem_filter.mp (hBc_i_sub j hj)).2.1) hvi
              exact ⟨hej ▸ hj, h1⟩
            · rintro ⟨hi, h1⟩; exact ⟨⟨i, hi⟩, h1⟩
          rw [heq]; exact hBc_i_out i v hvi
        · have heq : dIn Bc v = ((Bc_i (cycPred hL i)).filter (fun e => e.2 = v)).card := by
            unfold dIn; congr 1; ext e; simp only [Bc, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨j, hj⟩, h2⟩
              have hej : cycSucc hL j = i := by
                by_contra hne
                exact Finset.disjoint_left.mp (hVc_disj (cycSucc hL j) i hne)
                  (h2 ▸ (Finset.mem_filter.mp (hBc_i_sub j hj)).2.2) hvi
              have hjp : j = cycPred hL i := ((cycPred_eq_iff' hL i j).mpr hej.symm).symm
              exact ⟨hjp ▸ hj, h2⟩
            · rintro ⟨hi, h2⟩; exact ⟨⟨cycPred hL i, hi⟩, h2⟩
          have hsp : cycSucc hL (cycPred hL i) = i := ((cycPred_eq_iff' hL i (cycPred hL i)).mp rfl).symm
          rw [heq]; exact hBc_i_in (cycPred hL i) v (by rw [hsp]; exact hvi)
    hBc_avoid_out := fun j i u hu =>
      (hBc_i_av_o i j u hu).trans (by
        exact_mod_cast (Finset.card_le_card fun w hw => by
          rcases Finset.mem_filter.mp hw with ⟨h1, h2, h3⟩
          exact Finset.mem_filter.mpr ⟨h1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h2⟩, h3⟩))
    hBc_avoid_in := fun j i w hw =>
      (hBc_i_av_i i j w hw).trans (by
        exact_mod_cast (Finset.card_le_card fun u hu => by
          rcases Finset.mem_filter.mp hu with ⟨h1, h2, h3⟩
          exact Finset.mem_filter.mpr ⟨h1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h2⟩, h3⟩))
    hBc_good_slice := fun i X Y hX hY hXc hYc => by
      by_cases hdens : d / 16 < pairDensity D X Y
      · have hge := hBc_i_good i X Y hX hY hXc hYc hdens
        have hle : ((Bc_i i).filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card ≤ pairArcCard Bc X Y := by
          unfold pairArcCard; refine Finset.card_le_card fun e he => ?_
          rcases Finset.mem_filter.mp he with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h1⟩, h2⟩
        have hXYpos : 0 < (X.card : ℝ) * (Y.card : ℝ) :=
          mul_pos (lt_of_lt_of_le (mul_pos (by linarith only [hτ0]) (Nat.cast_pos.mpr hm_pos)) hXc)
            (lt_of_lt_of_le (mul_pos (by linarith only [hτ0]) (Nat.cast_pos.mpr hm_pos)) hYc)
        have hpd_mul : pairDensity D X Y * ((X.card : ℝ) * (Y.card : ℝ)) = (pairArcCard D X Y : ℝ) := by
          unfold pairDensity; exact div_mul_cancel₀ _ hXYpos.ne'
        have hleR : (((Bc_i i).filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) ≤ (pairArcCard Bc X Y : ℝ) := by
          exact_mod_cast hle
        have hsub_nn : 0 ≤ (ρ * d / 32) * ((X.card : ℝ) * (Y.card : ℝ)) :=
          mul_nonneg (div_nonneg (mul_nonneg hρ0.le hd0.le) (by norm_num)) hXYpos.le
        have hlhs : ((closeRhoCA d η / 4) * pairDensity D X Y - closeRhoCA d η * d / 32) * (X.card : ℝ) * (Y.card : ℝ) =
            (ρ / 4) * (pairArcCard D X Y : ℝ) - (ρ * d / 32) * ((X.card : ℝ) * (Y.card : ℝ)) := by
          change ((ρ / 4) * pairDensity D X Y - ρ * d / 32) * (X.card : ℝ) * (Y.card : ℝ) = _
          rw [← hpd_mul]; ring
        linarith only [hlhs, hge, hleR, hsub_nn]
      · push_neg at hdens
        have hXY0 : 0 ≤ (X.card : ℝ) * (Y.card : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have h1 : (ρ / 4) * pairDensity D X Y ≤ (ρ / 4) * (d / 16) :=
          mul_le_mul_of_nonneg_left hdens (by linarith only [hρ0])
        have h2 : (ρ / 4) * pairDensity D X Y - ρ * d / 32 ≤ 0 := by
          have hρd0 : 0 ≤ ρ * d := mul_nonneg hρ0.le hd0.le
          linarith only [h1, hρd0]
        have hneg : ((closeRhoCA d η / 4) * pairDensity D X Y - closeRhoCA d η * d / 32) * (X.card : ℝ) * (Y.card : ℝ) ≤ 0 := by
          rw [mul_assoc]
          exact mul_nonpos_of_nonpos_of_nonneg h2 hXY0
        exact hneg.trans (Nat.cast_nonneg _)
  }⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice
