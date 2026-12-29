import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallAbsorbAux
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Reg.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Ham.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Sreg.Main

/-!
# Strengthening of `BlowupSetupStatement` recording `τ ≤ α / 8` and `τ ≤ 1 / 6`

This is the same reduction to `ReducedRegPartStatement`, `ReducedHamCycleStatement` and
`CyclicSuperregStatement` as in `Small.Setup`, but the robustness parameter `τ` produced by
`Small.Setup.Reg.reduced_reg_part` is exported together with the bounds `τ ≤ α / 8` and `τ ≤ 1 / 6`
(the latter following from `τ ≤ α / 8` and `α < 1`).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.SetupTau

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupAux

section ReindexHelpers

private def reindexDigraph {L : ℕ} (f : Fin L ≃ Fin L) (R : Finset (Fin L × Fin L)) :
    Finset (Fin L × Fin L) :=
  Finset.univ.filter (fun p => (f p.1, f p.2) ∈ R)

private lemma mem_reindexDigraph {L : ℕ} (f : Fin L ≃ Fin L) (R : Finset (Fin L × Fin L))
    (p : Fin L × Fin L) : p ∈ reindexDigraph f R ↔ (f p.1, f p.2) ∈ R := by
  simp [reindexDigraph]

private lemma isLoopless_reindexDigraph {L : ℕ} (f : Fin L ≃ Fin L) (R : Finset (Fin L × Fin L))
    (h : IsLooplessDigraph R) : IsLooplessDigraph (reindexDigraph f R) := by
  intro a ha heq
  rw [mem_reindexDigraph] at ha
  exact h (f a.1, f a.2) ha (congrArg f heq)

private lemma dOut_reindexDigraph {L : ℕ} (f : Fin L ≃ Fin L) (R : Finset (Fin L × Fin L))
    (i : Fin L) : dOut (reindexDigraph f R) i = dOut R (f i) := by
  unfold dOut
  refine Finset.card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, mem_reindexDigraph] at hp ⊢
    exact ⟨hp.1, congrArg f hp.2⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (f.injective (Prod.mk.inj h).1) (f.injective (Prod.mk.inj h).2)
  · intro q hq
    simp only [Finset.mem_filter] at hq
    refine ⟨(f.symm q.1, f.symm q.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_reindexDigraph, Equiv.apply_symm_apply]
      exact ⟨hq.1, by rw [hq.2, Equiv.symm_apply_apply]⟩
    · exact Prod.ext (f.apply_symm_apply q.1) (f.apply_symm_apply q.2)

private lemma dIn_reindexDigraph {L : ℕ} (f : Fin L ≃ Fin L) (R : Finset (Fin L × Fin L))
    (i : Fin L) : dIn (reindexDigraph f R) i = dIn R (f i) := by
  unfold dIn
  refine Finset.card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, mem_reindexDigraph] at hp ⊢
    exact ⟨hp.1, congrArg f hp.2⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (f.injective (Prod.mk.inj h).1) (f.injective (Prod.mk.inj h).2)
  · intro q hq
    simp only [Finset.mem_filter] at hq
    refine ⟨(f.symm q.1, f.symm q.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_reindexDigraph, Equiv.apply_symm_apply]
      exact ⟨hq.1, by rw [hq.2, Equiv.symm_apply_apply]⟩
    · exact Prod.ext (f.apply_symm_apply q.1) (f.apply_symm_apply q.2)

private lemma isRobustOutExpander_reindexDigraph {L : ℕ} {ν τ : ℝ}
    (f : Fin L ≃ Fin L) (R : Finset (Fin L × Fin L))
    (hexp : IsRobustOutExpander ν τ R) :
    IsRobustOutExpander ν τ (reindexDigraph f R) := by
  rcases hexp with ⟨hντ, hτ1, hS⟩
  refine ⟨hντ, hτ1, fun S hSlo hShi => ?_⟩
  let S' : Finset (Fin L) := S.image f
  have hS'_card : S'.card = S.card := Finset.card_image_of_injective S f.injective
  have hbound := hS S' (by rwa [hS'_card]) (by rwa [hS'_card])
  have hRN_card : (robustOutNbrs ν R S').card = (robustOutNbrs ν (reindexDigraph f R) S).card := by
    refine Finset.card_bij (fun y _ => f.symm y) ?_ ?_ ?_
    · intro y hy
      simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hin_eq : (inNbrs R y ∩ S').card = (inNbrs (reindexDigraph f R) (f.symm y) ∩ S).card := by
        refine Finset.card_bij (fun u _ => f.symm u) ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_inter, inNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
            S', Finset.mem_image, mem_reindexDigraph, Equiv.apply_symm_apply] at hu ⊢
          rcases hu.2 with ⟨w, hw, rfl⟩
          exact ⟨hu.1, by rwa [Equiv.symm_apply_apply]⟩
        · intro u₁ _ u₂ _ h; exact f.symm.injective h
        · intro w hw
          simp only [Finset.mem_inter, inNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
            mem_reindexDigraph, Equiv.apply_symm_apply] at hw
          refine ⟨f w, ?_, f.symm_apply_apply w⟩
          simp only [Finset.mem_inter, inNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
            S', Finset.mem_image]
          exact ⟨hw.1, ⟨w, hw.2, rfl⟩⟩
      rwa [← hin_eq]
    · intro y₁ _ y₂ _ h; exact f.symm.injective h
    · intro x hx
      refine ⟨f x, ?_, f.symm_apply_apply x⟩
      simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hin_eq : (inNbrs (reindexDigraph f R) x ∩ S).card = (inNbrs R (f x) ∩ S').card := by
        refine Finset.card_bij (fun w _ => f w) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_inter, inNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
            mem_reindexDigraph, S', Finset.mem_image] at hw ⊢
          exact ⟨hw.1, ⟨w, hw.2, rfl⟩⟩
        · intro w₁ _ w₂ _ h; exact f.injective h
        · intro u hu
          simp only [Finset.mem_inter, inNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
            S', Finset.mem_image] at hu
          rcases hu.2 with ⟨w, hw, rfl⟩
          refine ⟨w, ?_, rfl⟩
          simp only [Finset.mem_inter, inNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
            mem_reindexDigraph]
          exact ⟨hu.1, hw⟩
      rwa [← hin_eq]
  rw [hS'_card, hRN_card] at hbound
  exact hbound

private lemma isEpsRegular_mono {V : Type} [Fintype V] [DecidableEq V]
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {D : Finset (V × V)} {A B : Finset V}
    (hreg : IsEpsRegular ε₁ D A B) : IsEpsRegular ε₂ D A B := by
  intro X Y hXA hYB hX hY
  have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
  have hX1 : ε₁ * (A.card : ℝ) ≤ (X.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hε hA0) hX
  have hY1 : ε₁ * (B.card : ℝ) ≤ (Y.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hε hB0) hY
  exact le_trans (hreg X Y hXA hYB hX1 hY1) hε

private lemma blowupSetup_eps_mono {V : Type} [Fintype V] [DecidableEq V]
    {α ν τ ε₁ ε₂ d : ℝ} (hε : ε₁ ≤ ε₂) {L m : ℕ} {hL : 0 < L}
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)}
    (h : IsSuperregularBlowupSetup α ν τ ε₁ d L m hL D V0 Vc R) :
    IsSuperregularBlowupSetup α ν τ ε₂ d L m hL D V0 Vc R := by
  rcases h with ⟨hm, hcard, hdisj, hV0disj, hV0card, hcov, hloop, hexp, hdeg, hRreg, hcyc, hout, hin⟩
  refine ⟨hm, hcard, hdisj, hV0disj, ?_, hcov, hloop, hexp, hdeg, ?_, hcyc, ?_, ?_⟩
  · exact le_trans hV0card (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))
  · intro p hp
    exact ⟨isEpsRegular_mono hε (hRreg p hp).1, (hRreg p hp).2⟩
  · intro i a ha
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hm0) (hout i a ha)
  · intro i b hb
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hm0) (hin i b hb)

end ReindexHelpers

theorem blowup_setup_small_tau : BlowupSetupSmallTauStatement := by
  intro α hα_pos hα_lt
  obtain ⟨τ, hτ_pos, hτ_le_α8, hreg_τ⟩ := ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Reg.reduced_reg_part α hα_pos hα_lt
  have hτ_lt_half : τ < 1 / 2 := by linarith
  have hτ_le_one_sixth : τ ≤ 1 / 6 := by linarith
  refine ⟨τ, hτ_pos, hτ_le_α8, hτ_le_one_sixth, ?_⟩
  intro ν hν_pos hν_le
  obtain ⟨d_reg, hd_reg_pos, hd_reg_lt, hreg_ν⟩ := hreg_τ ν hν_pos hν_le
  let d : ℝ := d_reg / 2
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hd_lt_half : d < 1 / 2 := by dsimp [d]; linarith
  have hd_lt1 : d < 1 := by linarith
  refine ⟨d, hd_pos, hd_lt1, ?_⟩
  intro ε hε_pos hε_lt L0 hL0_7
  let ε_eff : ℝ := min ε (d / 4)
  have hεeff_pos : 0 < ε_eff := lt_min hε_pos (by linarith)
  have hεeff_le_ε : ε_eff ≤ ε := min_le_left _ _
  have hεeff_le_d4 : ε_eff ≤ d / 4 := min_le_right _ _
  have hε4_pos : 0 < ε_eff / 4 := by linarith
  have hε4_lt : ε_eff / 4 < d_reg / 4 := by dsimp [d] at hεeff_le_d4; linarith
  obtain ⟨L_ham, hLham_7, hham⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Ham.reduced_ham_cycle (α / 2) (2 * τ) (ν / 2)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  obtain ⟨m0, hm0_ge, hsreg⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Sreg.cyclic_superreg α ν τ ε_eff d hα_pos hα_lt hτ_pos hτ_lt_half hν_pos hν_le
      hd_pos hd_lt_half hεeff_pos hεeff_le_d4
  let L0' : ℕ := max L0 L_ham
  have hL0'_7 : 7 ≤ L0' := le_trans hL0_7 (le_max_left _ _)
  obtain ⟨L1, hL0'_le_L1, n1, hn1_ge, hreg_part⟩ := hreg_ν (ε_eff / 4) hε4_pos hε4_lt L0' hL0'_7
  have hL0_le_L1 : L0 ≤ L1 := le_trans (le_max_left _ _) hL0'_le_L1
  let n0 : ℕ := max n1 (2 * L1 * m0)
  refine ⟨L1, hL0_le_L1, n0, by omega, ?_⟩
  intro n hn V _ _ hcardV D hloopless hexp r hr_α hreg
  have hn1 : n1 ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨V0', L, m', Vc', R, hL0'_le_L, hL_le_L1, hm'_pos, hVc'_card, hVc'_disj,
    hV0'_disj, hV0'_card, hcov', hR_loop, hR_exp, hR_deg, hR_reg⟩ :=
    hreg_part n hn1 hcardV D hloopless hexp r hr_α hreg
  have hL0_le_L : L0 ≤ L := le_trans (le_max_left _ _) hL0'_le_L
  have hLham_le_L : L_ham ≤ L := le_trans (le_max_right _ _) hL0'_le_L
  have hL_pos : 0 < L := by omega
  have hpart_card : V0'.card + L * m' = n := by
    have hunion : V0' ∪ Finset.univ.biUnion Vc' = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact hcov' v
    have hdisj_union : Disjoint V0' (Finset.univ.biUnion Vc') := by
      rw [Finset.disjoint_biUnion_right]
      exact fun i _ => hV0'_disj i
    have hbiUnion_card : (Finset.univ.biUnion Vc').card = L * m' := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hVc'_disj i j hij)]
      simp [hVc'_card]
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj_union, hbiUnion_card, Finset.card_univ, hcardV] at htot
    exact htot
  have hm0_le_m' : m0 ≤ m' := by
    have hV0'_half : (V0'.card : ℝ) ≤ (1 / 2) * (n : ℝ) := by
      have hε_small : ε_eff / 4 ≤ 1 / 2 := by linarith
      exact le_trans hV0'_card (mul_le_mul_of_nonneg_right hε_small (Nat.cast_nonneg _))
    have hcast_part : (V0'.card : ℝ) + (L : ℝ) * (m' : ℝ) = (n : ℝ) := by exact_mod_cast hpart_card
    have hLm'_ge : (1 / 2) * (n : ℝ) ≤ (L : ℝ) * (m' : ℝ) := by linarith
    have hn_ge_prod : (2 * L1 * m0 : ℝ) ≤ (n : ℝ) := by
      have h2 : 2 * L1 * m0 ≤ n := le_trans (le_max_right _ _) hn
      exact_mod_cast h2
    have hL_le_L1_r : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hL_le_L1
    have hLm'_ge2 : (L : ℝ) * (m0 : ℝ) ≤ (L : ℝ) * (m' : ℝ) := by
      have hm0_nonneg : (0 : ℝ) ≤ (m0 : ℝ) := Nat.cast_nonneg _
      have h1 : (L : ℝ) * (m0 : ℝ) ≤ (L1 : ℝ) * (m0 : ℝ) :=
        mul_le_mul_of_nonneg_right hL_le_L1_r hm0_nonneg
      linarith
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hm_r : (m0 : ℝ) ≤ (m' : ℝ) := le_of_mul_le_mul_left hLm'_ge2 hL_pos_r
    exact_mod_cast hm_r
  obtain ⟨f, hf_cyc⟩ := hham L hLham_le_L R hR_loop hR_exp hR_deg
  let Vc_rot : Fin L → Finset V := fun i => Vc' (f i)
  let R_rot : Finset (Fin L × Fin L) := reindexDigraph f R
  have hVc_rot_card : ∀ i : Fin L, (Vc_rot i).card = m' := fun i => hVc'_card (f i)
  have hVc_rot_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc_rot i) (Vc_rot j) :=
    fun i j hij => hVc'_disj (f i) (f j) (fun h => hij (f.injective h))
  have hV0'_rot_disj : ∀ i : Fin L, Disjoint V0' (Vc_rot i) := fun i => hV0'_disj (f i)
  have hcov_rot : ∀ v : V, v ∈ V0' ∨ ∃ i : Fin L, v ∈ Vc_rot i := by
    intro v
    rcases hcov' v with hv | ⟨j, hj⟩
    · exact Or.inl hv
    · exact Or.inr ⟨f.symm j, by simp [Vc_rot, hj]⟩
  have hR_rot_loop : IsLooplessDigraph R_rot := isLoopless_reindexDigraph f R hR_loop
  have hR_rot_exp : IsRobustOutExpander (ν / 2) (2 * τ) R_rot :=
    isRobustOutExpander_reindexDigraph f R hR_exp
  have hR_rot_deg : ∀ i : Fin L,
      (α / 2) * (L : ℝ) ≤ (dOut R_rot i : ℝ) ∧ (α / 2) * (L : ℝ) ≤ (dIn R_rot i : ℝ) := by
    intro i
    rw [dOut_reindexDigraph, dIn_reindexDigraph]
    exact hR_deg (f i)
  have hR_rot_reg : ∀ p ∈ R_rot,
      IsEpsRegular (ε_eff / 4) D (Vc_rot p.1) (Vc_rot p.2) ∧
      2 * d ≤ pairDensity D (Vc_rot p.1) (Vc_rot p.2) := by
    intro p hp
    rw [mem_reindexDigraph] at hp
    have h := hR_reg (f p.1, f p.2) hp
    have hd2 : 2 * d = d_reg := by dsimp [d]; ring
    rw [hd2]
    exact h
  have hR_rot_cyc : ∀ i : Fin L, (i, cycSucc hL_pos i) ∈ R_rot := by
    intro i
    rw [mem_reindexDigraph]
    exact hf_cyc i
  obtain ⟨V0, m, Vc, hsetup_eff⟩ :=
    hsreg L m' hL_pos hm0_le_m' D V0' Vc_rot R_rot
      hVc_rot_card hVc_rot_disj hV0'_rot_disj (by rwa [hcardV]) hcov_rot
      hR_rot_loop hR_rot_exp hR_rot_deg hR_rot_reg hR_rot_cyc
  exact ⟨V0, L, m, Vc, R_rot, hL0_le_L, hL_le_L1, blowupSetup_eps_mono hεeff_le_ε hsetup_eff⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.SetupTau
