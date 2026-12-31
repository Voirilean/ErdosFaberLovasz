import Mathlib
import ErdosFaberLovasz.Impl.Thm39MergeT46.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham.SingleLayer

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux

section Main

private lemma dOut_biUnion_of_pairwiseDisjoint {V ι : Type} [DecidableEq V]
    (s : Finset ι) (f : ι → Finset (V × V))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) (v : V) :
    dOut (s.biUnion f) v = ∑ i ∈ s, dOut (f i) v := by
  unfold dOut
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  intro i hi j hj hij
  exact (hdisj i hi j hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma dIn_biUnion_of_pairwiseDisjoint {V ι : Type} [DecidableEq V]
    (s : Finset ι) (f : ι → Finset (V × V))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) (v : V) :
    dIn (s.biUnion f) v = ∑ i ∈ s, dIn (f i) v := by
  unfold dIn
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  intro i hi j hj hij
  exact (hdisj i hi j hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma dOut_sdiff_of_subset {V : Type} [DecidableEq V]
    {A B : Finset (V × V)} (h : B ⊆ A) (v : V) :
    dOut (A \ B) v = dOut A v - dOut B v := by
  unfold dOut
  have heq : (A \ B).filter (fun a => a.1 = v) = A.filter (fun a => a.1 = v) \ B.filter (fun a => a.1 = v) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [heq, Finset.card_sdiff (Finset.filter_subset_filter _ h)]

private lemma dIn_sdiff_of_subset {V : Type} [DecidableEq V]
    {A B : Finset (V × V)} (h : B ⊆ A) (v : V) :
    dIn (A \ B) v = dIn A v - dIn B v := by
  unfold dIn
  have heq : (A \ B).filter (fun a => a.2 = v) = A.filter (fun a => a.2 = v) \ B.filter (fun a => a.2 = v) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [heq, Finset.card_sdiff (Finset.filter_subset_filter _ h)]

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

private lemma close_rEk_bound {δ0 d η γ : ℝ} {L1 m n rE k : ℕ}
    (hδ0 : 0 < δ0) (hd0 : 0 < d) (hd1 : d < 1) (hη0 : 0 < η)
    (hL1_pos : (0 : ℝ) < (L1 : ℝ)) (hm_pos : (0 : ℝ) < (m : ℝ))
    (hn_le : (n : ℝ) ≤ 2 * (L1 : ℝ) * (m : ℝ))
    (hγmax : γ ≤ closeGammaMax δ0 d η L1)
    (hrE_hi : (rE : ℝ) ≤ closeRhoE δ0 d η * (m : ℝ))
    (hkγ : (k : ℝ) ≤ γ * (n : ℝ)) :
    ((rE + k : ℕ) : ℝ) ≤ (closeRhoCA d η * d * closeAlpha0 d η / 32768) * (m : ℝ) := by
  obtain ⟨hρ0, _, _⟩ := closeRhoCA_pos_lt hd0 hd1 hη0
  have hα0 : 0 < closeAlpha0 d η := by unfold closeAlpha0; positivity
  have hτ0 : 0 < closeTau0 d η := by unfold closeTau0; positivity
  have hnu0 : 0 < closeNu0 d η := lt_min (by positivity) (by positivity)
  have hρE_pos : 0 < closeRhoE δ0 d η := by
    unfold closeRhoE; exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hρE_le_nu : closeRhoE δ0 d η ≤ closeNu0 d η / 16 := by
    unfold closeRhoE; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hnu_le : closeNu0 d η ≤ closeRhoCA d η * d * closeAlpha0 d η / 4096 := min_le_right _ _
  have hρE_ub : 2 * closeRhoE δ0 d η ≤ closeRhoCA d η * d * closeAlpha0 d η / 32768 := by linarith
  have hγ1 : γ ≤ closeRhoE δ0 d η / (1000 * (L1 : ℝ)) := le_trans hγmax (min_le_right _ _)
  have hk1 : (k : ℝ) ≤ (closeRhoE δ0 d η / (1000 * (L1 : ℝ))) * (2 * (L1 : ℝ) * (m : ℝ)) :=
    le_trans hkγ (le_trans (mul_le_mul_of_nonneg_right hγ1 (Nat.cast_nonneg n))
      (mul_le_mul_of_nonneg_left hn_le (by positivity)))
  have hk2 : (closeRhoE δ0 d η / (1000 * (L1 : ℝ))) * (2 * (L1 : ℝ) * (m : ℝ)) =
      (closeRhoE δ0 d η / 500) * (m : ℝ) := by field_simp; ring
  have hk3 : (closeRhoE δ0 d η / 500) * (m : ℝ) ≤ closeRhoE δ0 d η * (m : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hm_pos)
  have hmul := mul_le_mul_of_nonneg_right hρE_ub (le_of_lt hm_pos)
  rw [Nat.cast_add]; linarith

theorem close_ham : CloseHamStatement := by
  intro α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ0 hδ1 d hd0 hd1
  refine ⟨7, le_refl 7, min (δ0 / 4) (d / 32), lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_left _ _, ?_⟩
  intro L1 hL1 η hη0 hηδ
  obtain ⟨hρ0, _, hρ1⟩ := closeRhoCA_pos_lt hd0 hd1 hη0
  obtain ⟨hα0', hα1', hν0', hντ', h100τ'⟩ := hamParams_valid hd0 hd1 hη0
  obtain ⟨n0_T46, hn0_T46_3, hT46_raw⟩ :=
    ErdosFaberLovasz.Impl.Thm39MergeT46.Main.theorem46
      (closeAlpha0 d η) (hamNuT46 d η) (closeTau0 d η) hα0' hα1' hν0' hντ' h100τ'
  set n0 : ℕ := max 3 (max (Nat.ceil ((8 * (L1 : ℝ) * (n0_T46 : ℝ)) / d))
    (Nat.ceil ((2048 * (L1 : ℝ)) / (closeRhoCA d η * d * closeAlpha0 d η))))
  refine ⟨n0, le_max_left _ _, ?_⟩
  intro n hn V _ _ hcardV D hDloop hDexp r hrα hDreg ε hε0 hεle
    V0 L m Vc R hL0 hLL1 hSetup h4Lm hrδ γ hγ0 hγmax rE ℓ0 hU hrE_lo hrE_hi
    C Bc rCA hCert k hk1 hkγ H hHsub hHdisj hHreg hHV0 P
    hP_disj hP_union hP_acyc hP_V0 hP_deg hP_bal hBc_out hBc_in hD_out hD_in
  have hL : 0 < L := by omega
  have hL2 : 2 ≤ L := by omega
  have hn3 : 3 ≤ Fintype.card V := by rw [hcardV]; exact le_trans (le_max_left _ _) hn
  have hε_d32 : ε ≤ d / 32 := le_trans hεle (min_le_right _ _)
  have hε_quarter : ε ≤ 1 / 4 := by linarith
  obtain ⟨hm_pos, hVc_card, hVc_disj, hV0_disj, hV0_card, hV_cov,
    _, _, _, hR_reg, hR_cyc, _, _⟩ := hSetup
  have hVcard_eq : n = V0.card + L * m := by
    rw [← hcardV]; exact card_V_eq_V0_add_Lm hVc_card hVc_disj hV0_disj hV_cov
  have hL1_pos : (0 : ℝ) < (L1 : ℝ) := by positivity
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hn_le_2L1m : (n : ℝ) ≤ 2 * (L1 : ℝ) * (m : ℝ) := by
    have h1 : (n : ℝ) = (V0.card : ℝ) + (L : ℝ) * (m : ℝ) := by exact_mod_cast hVcard_eq
    have h2 : (V0.card : ℝ) ≤ (1 / 4) * (n : ℝ) := by
      rw [hcardV] at hV0_card
      exact le_trans hV0_card (mul_le_mul_of_nonneg_right hε_quarter (by positivity))
    have h3 : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
    have h4 : (L : ℝ) * (m : ℝ) ≤ (L1 : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right h3 (le_of_lt hm_pos_r)
    linarith
  have hn0_le : (n0_T46 : ℝ) ≤ (d / 4) * (m : ℝ) := by
    have hc1 : (8 * (L1 : ℝ) * (n0_T46 : ℝ)) / d ≤ (n : ℝ) := by
      have hle : Nat.ceil ((8 * (L1 : ℝ) * (n0_T46 : ℝ)) / d) ≤ n :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
    have hc2 : 8 * (L1 : ℝ) * (n0_T46 : ℝ) ≤ d * (n : ℝ) := by linarith [(div_le_iff₀ hd0).mp hc1]
    have hc3 : d * (n : ℝ) ≤ d * (2 * (L1 : ℝ) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hn_le_2L1m (le_of_lt hd0)
    have hc4 : (2 * (L1 : ℝ)) * (4 * (n0_T46 : ℝ)) ≤ (2 * (L1 : ℝ)) * (d * (m : ℝ)) := by linarith
    have hc5 : 4 * (n0_T46 : ℝ) ≤ d * (m : ℝ) := le_of_mul_le_mul_left hc4 (by positivity)
    linarith
  have hm_large : (1 : ℝ) ≤ (closeRhoCA d η * d * closeAlpha0 d η / 1024) * (m : ℝ) := by
    have hden_pos : 0 < closeRhoCA d η * d * closeAlpha0 d η := by positivity
    have hc1 : (2048 * (L1 : ℝ)) / (closeRhoCA d η * d * closeAlpha0 d η) ≤ (n : ℝ) := by
      have hle : Nat.ceil ((2048 * (L1 : ℝ)) / (closeRhoCA d η * d * closeAlpha0 d η)) ≤ n :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
    have hc2 : 2048 * (L1 : ℝ) ≤ (closeRhoCA d η * d * closeAlpha0 d η) * (n : ℝ) := by
      linarith [(div_le_iff₀ hden_pos).mp hc1]
    have hc3 : (closeRhoCA d η * d * closeAlpha0 d η) * (n : ℝ) ≤
        (closeRhoCA d η * d * closeAlpha0 d η) * (2 * (L1 : ℝ) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hn_le_2L1m (le_of_lt hden_pos)
    have hc4 : (2 * (L1 : ℝ)) * 1024 ≤ (2 * (L1 : ℝ)) * (closeRhoCA d η * d * closeAlpha0 d η * (m : ℝ)) := by
      linarith
    have hc5 : (1024 : ℝ) ≤ closeRhoCA d η * d * closeAlpha0 d η * (m : ℝ) :=
      le_of_mul_le_mul_left hc4 (by positivity)
    linarith
  have hrEk_ub : ((rE + k : ℕ) : ℝ) ≤ (closeRhoCA d η * d * closeAlpha0 d η / 32768) * (m : ℝ) :=
    close_rEk_bound hδ0 hd0 hd1 hη0 hL1_pos hm_pos_r hn_le_2L1m hγmax hrE_hi hkγ
  have hT46 : ∀ {W : Type} [Fintype W] [DecidableEq W], n0_T46 ≤ Fintype.card W →
      ∀ G : Finset (W × W), IsLooplessDigraph G →
        IsRobustOutExpander (hamNuT46 d η) (closeTau0 d η) G →
        (∀ v : W, closeAlpha0 d η * (Fintype.card W : ℝ) ≤ (dOut G v : ℝ) ∧
          closeAlpha0 d η * (Fintype.card W : ℝ) ≤ (dIn G v : ℝ)) →
        ∃ C : Finset (W × W), IsDirHamiltonCycle G C :=
    fun hW G => hT46_raw (Fintype.card _) hW rfl G
  -- Sequential induction over s ≤ rE + k closing P 0, ..., P (s - 1).
  have hind : ∀ s : ℕ, (hs : s ≤ rE + k) → ∃ M : Fin s → Finset (V × V),
      (∀ j : Fin s, M j ⊆ Bc) ∧
      (∀ j1 j2 : Fin s, j1 ≠ j2 → Disjoint (M j1) (M j2)) ∧
      (∀ j : Fin s, Disjoint (P ⟨j.1, by omega⟩) (M j)) ∧
      (∀ j : Fin s, IsDirHamiltonCycle (P ⟨j.1, by omega⟩ ∪ M j) (P ⟨j.1, by omega⟩ ∪ M j)) ∧
      (∀ j : Fin s, ∀ v ∈ V0, dOut (M j) v = 0 ∧ dIn (M j) v = 0) ∧
      (∀ j : Fin s, ∀ v ∉ V0, dOut (M j) v = 1 - dOut (P ⟨j.1, by omega⟩) v ∧
        dIn (M j) v = 1 - dIn (P ⟨j.1, by omega⟩) v) := by
    intro s
    induction s with
    | zero =>
      intro _
      exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ s ih =>
      intro hs
      obtain ⟨M, hM_sub, hM_disj, hPM_disj, hM_ham, hM_V0, hM_deg⟩ := ih (by omega)
      set U_cur : Finset (V × V) := Finset.univ.biUnion M
      have hU_deg : ∀ v : V,
          (dOut U_cur v : ℝ) ≤ (closeRhoCA d η * d * closeAlpha0 d η / 32768) * (m : ℝ) ∧
          (dIn U_cur v : ℝ) ≤ (closeRhoCA d η * d * closeAlpha0 d η / 32768) * (m : ℝ) := by
        intro v
        have hOut_le : dOut U_cur v ≤ s := by
          rw [dOut_biUnion_of_pairwiseDisjoint _ _ (fun i _ j _ hij => hM_disj i j hij)]
          calc ∑ j : Fin s, dOut (M j) v ≤ ∑ _j : Fin s, 1 := Finset.sum_le_sum (fun j _ => by
                  by_cases hv : v ∈ V0
                  · rw [(hM_V0 j v hv).1]; omega
                  · rw [(hM_deg j v hv).1]; omega)
            _ = s := by simp
        have hIn_le : dIn U_cur v ≤ s := by
          rw [dIn_biUnion_of_pairwiseDisjoint _ _ (fun i _ j _ hij => hM_disj i j hij)]
          calc ∑ j : Fin s, dIn (M j) v ≤ ∑ _j : Fin s, 1 := Finset.sum_le_sum (fun j _ => by
                  by_cases hv : v ∈ V0
                  · rw [(hM_V0 j v hv).2]; omega
                  · rw [(hM_deg j v hv).2]; omega)
            _ = s := by simp
        exact ⟨le_trans (by exact_mod_cast (le_trans hOut_le (by omega : s ≤ rE + k))) hrEk_ub,
          le_trans (by exact_mod_cast (le_trans hIn_le (by omega : s ≤ rE + k))) hrEk_ub⟩
      let js : Fin (rE + k) := ⟨s, by omega⟩
      obtain ⟨Ms, hMs_sub, hPs_disj, hMs_ham, hMs_V0, hMs_deg⟩ :=
        close_single_layer hL hL2 hm_pos hd0 hd1 hη0 hε_d32 hn3 hn0_le hn0_T46_3 hm_large
          hVc_card hVc_disj hV0_disj hV_cov (fun i => hR_reg (i, cycSucc hL i) (hR_cyc i))
          hCert.hBc_good_slice hU_deg (hP_acyc js) (hP_V0 js) (hP_deg js) (hP_bal js)
          (hBc_out js) (hBc_in js) (hD_out js) (hD_in js) hT46
      let M' : Fin (s + 1) → Finset (V × V) := fun j => if h : j.1 < s then M ⟨j.1, h⟩ else Ms
      have hMs_disj_U : Disjoint U_cur Ms := Finset.disjoint_left.mpr (fun p hpU hpMs =>
        (Finset.mem_sdiff.mp (hMs_sub hpMs)).2 hpU)
      refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; dsimp only [M']; by_cases h : j.1 < s <;> simp only [h, dite_true, dite_false]
        · exact hM_sub ⟨j.1, h⟩
        · exact hMs_sub.trans Finset.sdiff_subset
      · intro j1 j2 hne; dsimp only [M']
        by_cases h1 : j1.1 < s <;> by_cases h2 : j2.1 < s <;> simp only [h1, h2, dite_true, dite_false]
        · exact hM_disj ⟨j1.1, h1⟩ ⟨j2.1, h2⟩ (fun h => hne (Fin.ext (Fin.mk.inj h)))
        · exact hMs_disj_U.mono_left (Finset.subset_biUnion_of_mem M (Finset.mem_univ (⟨j1.1, h1⟩ : Fin s)))
        · exact (hMs_disj_U.mono_left (Finset.subset_biUnion_of_mem M (Finset.mem_univ (⟨j2.1, h2⟩ : Fin s)))).symm
        · have hj1 := j1.2; have hj2 := j2.2
          exact absurd (Fin.ext (by omega : j1.1 = j2.1)) hne
      · intro j; dsimp only [M']; by_cases h : j.1 < s <;> simp only [h, dite_true, dite_false]
        · exact hPM_disj ⟨j.1, h⟩
        · have hjlt := j.2
          have hj : (⟨j.1, by omega⟩ : Fin (rE + k)) = js := Fin.ext (by dsimp [js]; omega)
          rw [hj]; exact hPs_disj
      · intro j; dsimp only [M']; by_cases h : j.1 < s <;> simp only [h, dite_true, dite_false]
        · exact hM_ham ⟨j.1, h⟩
        · have hjlt := j.2
          have hj : (⟨j.1, by omega⟩ : Fin (rE + k)) = js := Fin.ext (by dsimp [js]; omega)
          rw [hj]; exact hMs_ham
      · intro j v hv; dsimp only [M']; by_cases h : j.1 < s <;> simp only [h, dite_true, dite_false]
        · exact hM_V0 ⟨j.1, h⟩ v hv
        · exact hMs_V0 v hv
      · intro j v hv; dsimp only [M']; by_cases h : j.1 < s <;> simp only [h, dite_true, dite_false]
        · exact hM_deg ⟨j.1, h⟩ v hv
        · have hjlt := j.2
          have hj : (⟨j.1, by omega⟩ : Fin (rE + k)) = js := Fin.ext (by dsimp [js]; omega)
          rw [hj]; exact hMs_deg v hv
  obtain ⟨M, hM_sub, hM_disj, hPM_disj, hM_ham, hM_V0, hM_deg⟩ := hind (rE + k) (le_refl _)
  set Bnc : Finset (V × V) := C.Be ∪ C.Bq ∪ C.Bu
  set U_all : Finset (V × V) := Finset.univ.biUnion M
  set H1 : Finset (V × V) := Bc \ U_all
  have hU_sub_Bc : U_all ⊆ Bc := Finset.biUnion_subset.mpr (fun j _ => hM_sub j)
  refine ⟨H1, Finset.sdiff_subset, ?_, ?_⟩
  · -- IsPureCyclicBlowup hL V0 Vc H1 (rCA - rE)
    refine ⟨fun u v huv => hCert.hBc_cyclic u v (Finset.sdiff_subset huv), fun v hv => ?_⟩
    have hdisj_Bnc_H : Disjoint Bnc H := (hHdisj.mono_right Finset.subset_union_right).symm
    have hP_sum_out : ∑ j : Fin (rE + k), dOut (P j) v = dOut Bnc v + k := by
      rw [← dOut_biUnion_of_pairwiseDisjoint _ _ (fun i _ j _ hij => hP_disj i j hij), hP_union]
      have hsp : dOut (Bnc ∪ H) v = dOut Bnc v + dOut H v := by
        unfold dOut; rw [Finset.filter_union, Finset.card_union_of_disjoint]
        exact hdisj_Bnc_H.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [hsp, (hHreg v).1]
    have hP_sum_in : ∑ j : Fin (rE + k), dIn (P j) v = dIn Bnc v + k := by
      rw [← dIn_biUnion_of_pairwiseDisjoint _ _ (fun i _ j _ hij => hP_disj i j hij), hP_union]
      have hsp : dIn (Bnc ∪ H) v = dIn Bnc v + dIn H v := by
        unfold dIn; rw [Finset.filter_union, Finset.card_union_of_disjoint]
        exact hdisj_Bnc_H.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [hsp, (hHreg v).2]
    have hU_out : dOut U_all v + dOut Bnc v = rE := by
      have hsum : dOut U_all v + ∑ j : Fin (rE + k), dOut (P j) v = rE + k := by
        rw [dOut_biUnion_of_pairwiseDisjoint _ _ (fun i _ j _ hij => hM_disj i j hij),
          ← Finset.sum_add_distrib]
        calc ∑ j : Fin (rE + k), (dOut (M j) v + dOut (P j) v)
            = ∑ _j : Fin (rE + k), 1 := Finset.sum_congr rfl (fun j _ => by
                have h1 := (hM_deg j v hv).1; simp only [Fin.eta] at h1
                have h2 := (hP_deg j v hv).1; omega)
          _ = rE + k := by simp
      omega
    have hU_in : dIn U_all v + dIn Bnc v = rE := by
      have hsum : dIn U_all v + ∑ j : Fin (rE + k), dIn (P j) v = rE + k := by
        rw [dIn_biUnion_of_pairwiseDisjoint _ _ (fun i _ j _ hij => hM_disj i j hij),
          ← Finset.sum_add_distrib]
        calc ∑ j : Fin (rE + k), (dIn (M j) v + dIn (P j) v)
            = ∑ _j : Fin (rE + k), 1 := Finset.sum_congr rfl (fun j _ => by
                have h1 := (hM_deg j v hv).2; simp only [Fin.eta] at h1
                have h2 := (hP_deg j v hv).2; omega)
          _ = rE + k := by simp
      omega
    have hBc_d := hCert.hBc_deg v hv
    have hrCA_ge := hCert.hrCA_ge
    change dOut U_all v + dOut (C.Be ∪ C.Bq ∪ C.Bu) v = rE at hU_out
    change dIn U_all v + dIn (C.Be ∪ C.Bq ∪ C.Bu) v = rE at hU_in
    rw [dOut_sdiff_of_subset hU_sub_Bc v, dIn_sdiff_of_subset hU_sub_Bc v, hBc_d.1, hBc_d.2]
    exact ⟨by omega, by omega⟩
  · -- HasDirHamiltonDecomposition (((Bc ∪ Bnc) \ H1) ∪ H) (rE + k)
    let Cfam : Fin (rE + k) → Finset (V × V) := fun j => P j ∪ M j
    have hU_eq : Finset.univ.biUnion Cfam = ((Bc ∪ Bnc) \ H1) ∪ H := by
      have hbi : Finset.univ.biUnion Cfam = (Bnc ∪ H) ∪ U_all := by
        rw [← hP_union]
        ext p; simp only [Cfam, U_all, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
        exact ⟨fun ⟨j, hj⟩ => hj.elim (fun h => Or.inl ⟨j, h⟩) (fun h => Or.inr ⟨j, h⟩),
          fun h => h.elim (fun ⟨j, hj⟩ => ⟨j, Or.inl hj⟩) (fun ⟨j, hj⟩ => ⟨j, Or.inr hj⟩)⟩
      rw [hbi]
      ext p
      simp only [Finset.mem_union, Finset.mem_sdiff, H1]
      constructor
      · rintro ((hBnc | hH) | hU)
        · left; refine ⟨Or.inr hBnc, fun hp => Finset.disjoint_left.mp hCert.hBc_disj hp.1 hBnc⟩
        · exact Or.inr hH
        · left; exact ⟨Or.inl (hU_sub_Bc hU), fun hp => hp.2 hU⟩
      · rintro (⟨hBc | hBnc, hnot⟩ | hH)
        · right; by_contra hU; exact hnot ⟨hBc, hU⟩
        · exact Or.inl (Or.inl hBnc)
        · exact Or.inl (Or.inr hH)
    refine ⟨Cfam, ?_, ?_, hU_eq⟩
    · intro j
      obtain ⟨h3, _, f, hf⟩ := hM_ham j
      refine ⟨h3, ?_, f, hf⟩
      rw [← hU_eq]; exact Finset.subset_biUnion_of_mem Cfam (Finset.mem_univ j)
    · intro j1 j2 hne
      have hdisj_Bc_P : ∀ j, Disjoint Bc (P j) := fun j => by
        have hP_sub : P j ⊆ Bnc ∪ H := by rw [← hP_union]; exact Finset.subset_biUnion_of_mem P (Finset.mem_univ j)
        exact (Finset.disjoint_union_right.mpr
          ⟨hCert.hBc_disj, (hHdisj.mono_right Finset.subset_union_left).symm⟩).mono_right hP_sub
      exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hP_disj j1 j2 hne, ((hdisj_Bc_P j1).mono_left (hM_sub j2)).symm⟩,
         Finset.disjoint_union_right.mpr ⟨(hdisj_Bc_P j2).mono_left (hM_sub j1), hM_disj j1 j2 hne⟩⟩

end Main

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham
