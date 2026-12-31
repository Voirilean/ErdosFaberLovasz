import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice.Sample

/-!
# Single-pair Bernoulli sampler (`Close/Slice/PairSample`)

Applies `exists_good_bern_subset` to one cyclic pair `(A, B)` to obtain a sub-slice
`Si ⊆ (D \ Bnc) ∩ (A ×ˢ B)` with degree upper bounds, large-pair upper bounds,
avoidance lower bounds, and good-slice lower bounds.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

section PairSample

variable {V : Type} [Fintype V] [DecidableEq V]

lemma nat_exp_bound (c : ℝ) (hc : 0 < c) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → 2 * (m : ℝ) * Real.exp (-c * (m : ℝ)) < 1 / 4 := by
  obtain ⟨m0, hm0⟩ := exists_nat_gt (16 / c ^ 2)
  refine ⟨max m0 1, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_right m0 1) hm
  have hmm0 : (m0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left m0 1) hm
  have hexp_ge : (c * (m : ℝ)) ^ 2 / 2 ≤ Real.exp (c * (m : ℝ)) := by
    have hcm_nn : 0 ≤ c * (m : ℝ) := by positivity
    have := Real.sum_le_exp_of_nonneg hcm_nn 3
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith only [this, hcm_nn]
  rw [show -c * (m : ℝ) = -(c * (m : ℝ)) by ring, Real.exp_neg,
    show 2 * (m : ℝ) * (Real.exp (c * (m : ℝ)))⁻¹ = (2 * (m : ℝ)) / Real.exp (c * (m : ℝ))
      by rw [div_eq_mul_inv], div_lt_iff₀ (Real.exp_pos _)]
  have hm_gt : 16 / c ^ 2 < (m : ℝ) := lt_of_lt_of_le hm0 hmm0
  have h16 : 16 < c ^ 2 * (m : ℝ) := by
    have := (div_lt_iff₀ (show 0 < c ^ 2 by positivity)).mp hm_gt
    linarith only [this]
  have hm_pos : 0 < (m : ℝ) := by linarith only [hm1]
  have hsq : 8 * (m : ℝ) < (c * (m : ℝ)) ^ 2 / 2 := by
    calc 8 * (m : ℝ) = (16 / 2) * (m : ℝ) := by ring
      _ < (c ^ 2 * (m : ℝ) / 2) * (m : ℝ) := by
          exact mul_lt_mul_of_pos_right (by linarith only [h16]) hm_pos
      _ = (c * (m : ℝ)) ^ 2 / 2 := by ring
  linarith only [hsq, hexp_ge]

lemma nat_sq_exp_bound (c : ℝ) (hc : 0 < c) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → 2 * (m : ℝ) ^ 2 * Real.exp (-c * (m : ℝ)) < 1 / 4 := by
  obtain ⟨m0, hm0⟩ := exists_nat_gt (48 / c ^ 3)
  refine ⟨max m0 1, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_right m0 1) hm
  have hmm0 : (m0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left m0 1) hm
  have hexp_ge : (c * (m : ℝ)) ^ 3 / 6 ≤ Real.exp (c * (m : ℝ)) := by
    have hcm_nn : 0 ≤ c * (m : ℝ) := by positivity
    have hsq_nn : 0 ≤ (c * (m : ℝ)) ^ 2 / 2 := by positivity
    have := Real.sum_le_exp_of_nonneg hcm_nn 4
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith only [this, hcm_nn, hsq_nn]
  rw [show -c * (m : ℝ) = -(c * (m : ℝ)) by ring, Real.exp_neg,
    show 2 * (m : ℝ) ^ 2 * (Real.exp (c * (m : ℝ)))⁻¹ = (2 * (m : ℝ) ^ 2) / Real.exp (c * (m : ℝ))
      by rw [div_eq_mul_inv], div_lt_iff₀ (Real.exp_pos _)]
  have hm_gt : 48 / c ^ 3 < (m : ℝ) := lt_of_lt_of_le hm0 hmm0
  have h48 : 48 < c ^ 3 * (m : ℝ) := by
    have := (div_lt_iff₀ (show 0 < c ^ 3 by positivity)).mp hm_gt
    linarith only [this]
  have hm2_pos : 0 < (m : ℝ) ^ 2 := by positivity
  have hcube : 8 * (m : ℝ) ^ 2 < (c * (m : ℝ)) ^ 3 / 6 := by
    calc 8 * (m : ℝ) ^ 2 = (48 / 6) * (m : ℝ) ^ 2 := by ring
      _ < (c ^ 3 * (m : ℝ) / 6) * (m : ℝ) ^ 2 := by
          exact mul_lt_mul_of_pos_right (by linarith only [h48]) hm2_pos
      _ = (c * (m : ℝ)) ^ 3 / 6 := by ring
  linarith only [hcube, hexp_ge]

lemma four_pow_exp_sq_bound (c : ℝ) (hc : 0 < c) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → (4 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ 2) < 1 / 4 := by
  obtain ⟨m0, hm0⟩ := exists_nat_gt (4 / c)
  refine ⟨max m0 2, fun m hm => ?_⟩
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_right m0 2) hm
  have hmm0 : (m0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left m0 2) hm
  have he2 : (4 : ℝ) < Real.exp 2 := by
    have h2 : (2.7182818283 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h2
    linarith [show (4 : ℝ) < (2.7182818283 : ℝ) ^ 2 by norm_num]
  have hlog4 : Real.log 4 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr he2
  have h4 : (4 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 4) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  rw [h4, ← Real.exp_add]
  have hcm : 4 < c * (m : ℝ) := by
    have hm_gt : 4 / c < (m : ℝ) := lt_of_lt_of_le hm0 hmm0
    have := (div_lt_iff₀ hc).mp hm_gt
    linarith only [this]
  have hexp : Real.exp ((m : ℝ) * Real.log 4 + -c * (m : ℝ) ^ 2) < Real.exp (-2) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  exact hexp.trans (by rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]; linarith)

lemma finset_sum_union_le' {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hi : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma card_pair_star_out (E : Finset (V × V)) (u : V) (P : Finset V) :
    (E.filter (fun e => e.1 = u ∧ e.2 ∈ P)).card =
      (P.filter (fun w => (u, w) ∈ E)).card := by
  refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
  · intro e he; rcases Finset.mem_filter.mp he with ⟨heE, h1, h2⟩
    refine Finset.mem_filter.mpr ⟨h2, ?_⟩
    cases e; dsimp at h1 ⊢; subst h1; exact heE
  · intro _ h1 _ h2 hsnd
    exact Prod.ext ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm) hsnd
  · intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwP, hwE⟩
    exact ⟨(u, w), Finset.mem_filter.mpr ⟨hwE, rfl, hwP⟩, rfl⟩

private lemma card_pair_star_in (E : Finset (V × V)) (w : V) (P : Finset V) :
    (E.filter (fun e => e.2 = w ∧ e.1 ∈ P)).card =
      (P.filter (fun u => (u, w) ∈ E)).card := by
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he; rcases Finset.mem_filter.mp he with ⟨heE, h2, h1⟩
    refine Finset.mem_filter.mpr ⟨h1, ?_⟩
    cases e; dsimp at h2 ⊢; subst h2; exact heE
  · intro _ h1 _ h2 hfst
    exact Prod.ext hfst ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm)
  · intro u hu; rcases Finset.mem_filter.mp hu with ⟨huP, huE⟩
    exact ⟨(u, w), Finset.mem_filter.mpr ⟨huE, rfl, huP⟩, rfl⟩

set_option maxHeartbeats 800000 in
/-- Existence of a well-concentrated random sub-slice `Si ⊆ (D \ Bnc) ∩ (A ×ˢ B)`. -/
lemma exists_good_slice_sample
    (A B : Finset V) (m : ℕ) (hA : A.card = m) (hB : B.card = m)
    (D Bnc : Finset (V × V)) (rE : ℕ)
    (ρ d τ0 : ℝ) (hρ0 : 0 < ρ) (hd0 : 0 < d) (hρd : ρ ≤ d / 8) (hd1 : d < 1) (hτ0 : 0 < τ0)
    (P_avoid_out : Fin rE → V → Finset V) (P_avoid_in : Fin rE → V → Finset V)
    (hPav_out_sub : ∀ j u, P_avoid_out j u ⊆ B) (hPav_in_sub : ∀ j w, P_avoid_in j w ⊆ A)
    (hPav_out_card : ∀ j u, u ∈ A →
      (3 / 8 : ℝ) * d * (m : ℝ) ≤ (((P_avoid_out j u).filter (fun w => (u, w) ∈ D \ Bnc)).card : ℝ))
    (hPav_in_card : ∀ j w, w ∈ B →
      (3 / 8 : ℝ) * d * (m : ℝ) ≤ (((P_avoid_in j w).filter (fun u => (u, w) ∈ D \ Bnc)).card : ℝ))
    (hgood_avail : ∀ X Y : Finset V, X ⊆ A → Y ⊆ B →
      (τ0 / 2) * (m : ℝ) ≤ (X.card : ℝ) → (τ0 / 2) * (m : ℝ) ≤ (Y.card : ℝ) →
      d / 16 < pairDensity D X Y →
      (15 / 16 : ℝ) * (pairArcCard D X Y : ℝ) ≤
        (((D \ Bnc).filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ))
    (hprob_out : 2 * (m : ℝ) * Real.exp (-(3 / 128 : ℝ) * ρ ^ 2 * (m : ℝ)) < 1 / 4)
    (hprob_av : 2 * (rE : ℝ) * (m : ℝ) * Real.exp (-(1 / 96 : ℝ) * ρ * d * (m : ℝ)) < 1 / 4)
    (hprob_good : (4 : ℝ) ^ m *
      Real.exp (-(1 / 192 : ℝ) * ρ * (d / 16) * (τ0 / 2) ^ 2 * (m : ℝ) ^ 2) < 1 / 4)
    (hprob_large : (4 : ℝ) ^ m *
      Real.exp (-(3 / 128 : ℝ) * ρ ^ 2 * ((3 / 32 : ℝ) * d) ^ 2 * (m : ℝ) ^ 2) < 1 / 4) :
    let E := (D \ Bnc).filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)
    ∃ Si : Finset (V × V), Si ⊆ E ∧
      (∀ u ∈ A, ((Si.filter (fun e => e.1 = u)).card : ℝ) ≤ (3 / 4 : ℝ) * ρ * (m : ℝ)) ∧
      (∀ w ∈ B, ((Si.filter (fun e => e.2 = w)).card : ℝ) ≤ (3 / 4 : ℝ) * ρ * (m : ℝ)) ∧
      (∀ S T : Finset V, S ⊆ A → T ⊆ B →
        (3 / 32 : ℝ) * d * (m : ℝ) ≤ (S.card : ℝ) →
        (3 / 32 : ℝ) * d * (m : ℝ) ≤ (T.card : ℝ) →
        ((Si.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) ≤
          (3 / 4 : ℝ) * ρ * (S.card : ℝ) * (T.card : ℝ)) ∧
      (∀ j : Fin rE, ∀ u ∈ A,
        (ρ * d / 8) * (m : ℝ) ≤ (((P_avoid_out j u).filter (fun w => (u, w) ∈ Si)).card : ℝ)) ∧
      (∀ j : Fin rE, ∀ w ∈ B,
        (ρ * d / 8) * (m : ℝ) ≤ (((P_avoid_in j w).filter (fun u => (u, w) ∈ Si)).card : ℝ)) ∧
      (∀ X Y : Finset V, X ⊆ A → Y ⊆ B →
        (τ0 / 2) * (m : ℝ) ≤ (X.card : ℝ) → (τ0 / 2) * (m : ℝ) ≤ (Y.card : ℝ) →
        d / 16 < pairDensity D X Y →
        (ρ / 4) * (pairArcCard D X Y : ℝ) ≤
          ((Si.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ)) := by
  classical
  set E : Finset (V × V) := (D \ Bnc).filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)
  set p : ℝ := ρ / 2
  have hp0 : 0 < p := by change 0 < ρ / 2; linarith only [hρ0]
  have hp1 : p < 1 := by change ρ / 2 < 1; linarith only [hρd, hd1]
  let Uout := (A.image (fun u => E.filter (fun e => e.1 = u))).filter
    (fun S => (3 / 4 : ℝ) * ρ * (m : ℝ) ≤ (S.card : ℝ))
  let Uin := (B.image (fun w => E.filter (fun e => e.2 = w))).filter
    (fun S => (3 / 4 : ℝ) * ρ * (m : ℝ) ≤ (S.card : ℝ))
  let Ularge := ((A.powerset ×ˢ B.powerset).filter (fun ST =>
    (3 / 32 : ℝ) * d * (m : ℝ) ≤ (ST.1.card : ℝ) ∧
    (3 / 32 : ℝ) * d * (m : ℝ) ≤ (ST.2.card : ℝ) ∧
    (3 / 4 : ℝ) * ρ * (ST.1.card : ℝ) * (ST.2.card : ℝ) ≤
      ((E.filter (fun e => e.1 ∈ ST.1 ∧ e.2 ∈ ST.2)).card : ℝ))).image
    (fun ST => E.filter (fun e => e.1 ∈ ST.1 ∧ e.2 ∈ ST.2))
  let U := Uout ∪ Uin ∪ Ularge
  let LavOut := (Finset.univ.product A).image (fun ju : Fin rE × V =>
    E.filter (fun e => e.1 = ju.2 ∧ e.2 ∈ P_avoid_out ju.1 ju.2))
  let LavIn := (Finset.univ.product B).image (fun jw : Fin rE × V =>
    E.filter (fun e => e.2 = jw.2 ∧ e.1 ∈ P_avoid_in jw.1 jw.2))
  let Lgood := ((A.powerset ×ˢ B.powerset).filter (fun XY =>
    (τ0 / 2) * (m : ℝ) ≤ (XY.1.card : ℝ) ∧
    (τ0 / 2) * (m : ℝ) ≤ (XY.2.card : ℝ) ∧
    d / 16 < pairDensity D XY.1 XY.2)).image
    (fun XY => E.filter (fun e => e.1 ∈ XY.1 ∧ e.2 ∈ XY.2))
  let L := LavOut ∪ LavIn ∪ Lgood
  have hU_sub : ∀ S ∈ U, S ⊆ E := fun S hS => by
    simp only [U, Finset.mem_union] at hS
    rcases hS with (h | h) | h
    · rcases Finset.mem_image.mp (Finset.mem_filter.mp h).1 with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
    · rcases Finset.mem_image.mp (Finset.mem_filter.mp h).1 with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
    · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
  have hL_sub : ∀ S ∈ L, S ⊆ E := fun S hS => by
    simp only [L, Finset.mem_union] at hS
    rcases hS with (h | h) | h
    · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
    · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
    · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
  have hpow4 : ((A.powerset ×ˢ B.powerset).card : ℝ) = (4 : ℝ) ^ m := by
    rw [Finset.card_product, Finset.card_powerset, Finset.card_powerset, hA, hB]
    have : (2 : ℕ) ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
    exact_mod_cast this
  have hstar_prob : ∀ (s : Finset (Finset (V × V))), s.card ≤ m →
      (∀ S ∈ s, (3 / 4 : ℝ) * ρ * (m : ℝ) ≤ (S.card : ℝ)) →
      ∑ S ∈ s, Real.exp (-(p * (S.card : ℝ)) / 16) ≤
        (m : ℝ) * Real.exp (-(3 / 128 : ℝ) * ρ ^ 2 * (m : ℝ)) := fun s hsc hge =>
    calc ∑ S ∈ s, Real.exp (-(p * (S.card : ℝ)) / 16)
        ≤ ∑ _S ∈ s, Real.exp (-(3 / 128 : ℝ) * ρ ^ 2 * (m : ℝ)) :=
          Finset.sum_le_sum fun S hS => Real.exp_le_exp.mpr (by
            have hmul := mul_le_mul_of_nonneg_left (hge S hS) hp0.le
            have hring : p * ((3 / 4 : ℝ) * ρ * (m : ℝ)) / 16 = (3 / 128 : ℝ) * ρ ^ 2 * (m : ℝ) := by
              change (ρ / 2) * ((3 / 4 : ℝ) * ρ * (m : ℝ)) / 16 = _
              ring
            linarith only [hmul, hring])
      _ = (s.card : ℝ) * Real.exp (-(3 / 128 : ℝ) * ρ ^ 2 * (m : ℝ)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsc) (Real.exp_pos _).le
  have hUout_p := hstar_prob Uout ((Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq hA))
    (fun _ h => (Finset.mem_filter.mp h).2)
  have hUin_p := hstar_prob Uin ((Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq hB))
    (fun _ h => (Finset.mem_filter.mp h).2)
  have hUl_p : ∑ S ∈ Ularge, Real.exp (-(p * (S.card : ℝ)) / 16) ≤
      (4 : ℝ) ^ m * Real.exp (-(3 / 128 : ℝ) * ρ ^ 2 * ((3 / 32 : ℝ) * d) ^ 2 * (m : ℝ) ^ 2) := by
    have hc : (Ularge.card : ℝ) ≤ (4 : ℝ) ^ m := by
      rw [← hpow4]; exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)
    calc ∑ S ∈ Ularge, Real.exp (-(p * (S.card : ℝ)) / 16)
        ≤ ∑ _S ∈ Ularge, Real.exp (-(3 / 128 : ℝ) * ρ ^ 2 * ((3 / 32 : ℝ) * d) ^ 2 * (m : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun S hS => Real.exp_le_exp.mpr ?_
          rcases Finset.mem_image.mp hS with ⟨ST, hST, rfl⟩
          rcases (Finset.mem_filter.mp hST).2 with ⟨h1, h2, h3⟩
          have hprod : ((3 / 32 : ℝ) * d * (m : ℝ)) * ((3 / 32 : ℝ) * d * (m : ℝ)) ≤
              (ST.1.card : ℝ) * (ST.2.card : ℝ) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
          have hcard : (3 / 4 : ℝ) * ρ * (((3 / 32 : ℝ) * d * (m : ℝ)) * ((3 / 32 : ℝ) * d * (m : ℝ))) ≤
              ((E.filter (fun e => e.1 ∈ ST.1 ∧ e.2 ∈ ST.2)).card : ℝ) := by
            have := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (3 / 4 : ℝ) * ρ by positivity)
            linarith only [this, h3]
          have hmul := mul_le_mul_of_nonneg_left hcard hp0.le
          have hring : p * ((3 / 4 : ℝ) * ρ * (((3 / 32 : ℝ) * d * (m : ℝ)) * ((3 / 32 : ℝ) * d * (m : ℝ)))) / 16 =
              (3 / 128 : ℝ) * ρ ^ 2 * ((3 / 32 : ℝ) * d) ^ 2 * (m : ℝ) ^ 2 := by
            change (ρ / 2) * _ / 16 = _; ring
          linarith only [hmul, hring]
      _ = _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
  have hLavOut_p : ∑ S ∈ LavOut, Real.exp (-(p * (S.card : ℝ)) / 18) ≤
      (rE : ℝ) * (m : ℝ) * Real.exp (-(1 / 96 : ℝ) * ρ * d * (m : ℝ)) := by
    have hc : LavOut.card ≤ rE * m := Finset.card_image_le.trans_eq (by simp [hA])
    calc ∑ S ∈ LavOut, Real.exp (-(p * (S.card : ℝ)) / 18)
        ≤ ∑ _S ∈ LavOut, Real.exp (-(1 / 96 : ℝ) * ρ * d * (m : ℝ)) := by
          refine Finset.sum_le_sum fun S hS => Real.exp_le_exp.mpr ?_
          rcases Finset.mem_image.mp hS with ⟨⟨j, u⟩, hju, rfl⟩
          have huA : u ∈ A := (Finset.mem_product.mp hju).2
          have heq := card_pair_star_out E u (P_avoid_out j u)
          have hfilt : (P_avoid_out j u).filter (fun w => (u, w) ∈ E) =
              (P_avoid_out j u).filter (fun w => (u, w) ∈ D \ Bnc) := by
            ext w; simp only [E, Finset.mem_filter]
            exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, huA, hPav_out_sub j u h1⟩⟩
          rw [heq, hfilt]
          have hmul := mul_le_mul_of_nonneg_left (hPav_out_card j u huA) hp0.le
          have hring : p * ((3 / 8 : ℝ) * d * (m : ℝ)) / 18 = (1 / 96 : ℝ) * ρ * d * (m : ℝ) := by
            change (ρ / 2) * _ / 18 = _; ring
          linarith only [hmul, hring]
      _ = (LavOut.card : ℝ) * Real.exp (-(1 / 96 : ℝ) * ρ * d * (m : ℝ)) := by simp
      _ ≤ (rE : ℝ) * (m : ℝ) * Real.exp (-(1 / 96 : ℝ) * ρ * d * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.exp_pos _).le
  have hLavIn_p : ∑ S ∈ LavIn, Real.exp (-(p * (S.card : ℝ)) / 18) ≤
      (rE : ℝ) * (m : ℝ) * Real.exp (-(1 / 96 : ℝ) * ρ * d * (m : ℝ)) := by
    have hc : LavIn.card ≤ rE * m := Finset.card_image_le.trans_eq (by simp [hB])
    calc ∑ S ∈ LavIn, Real.exp (-(p * (S.card : ℝ)) / 18)
        ≤ ∑ _S ∈ LavIn, Real.exp (-(1 / 96 : ℝ) * ρ * d * (m : ℝ)) := by
          refine Finset.sum_le_sum fun S hS => Real.exp_le_exp.mpr ?_
          rcases Finset.mem_image.mp hS with ⟨⟨j, w⟩, hjw, rfl⟩
          have hwB : w ∈ B := (Finset.mem_product.mp hjw).2
          have heq := card_pair_star_in E w (P_avoid_in j w)
          have hfilt : (P_avoid_in j w).filter (fun u => (u, w) ∈ E) =
              (P_avoid_in j w).filter (fun u => (u, w) ∈ D \ Bnc) := by
            ext u; simp only [E, Finset.mem_filter]
            exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hPav_in_sub j w h1, hwB⟩⟩
          rw [heq, hfilt]
          have hmul := mul_le_mul_of_nonneg_left (hPav_in_card j w hwB) hp0.le
          have hring : p * ((3 / 8 : ℝ) * d * (m : ℝ)) / 18 = (1 / 96 : ℝ) * ρ * d * (m : ℝ) := by
            change (ρ / 2) * _ / 18 = _; ring
          linarith only [hmul, hring]
      _ = (LavIn.card : ℝ) * Real.exp (-(1 / 96 : ℝ) * ρ * d * (m : ℝ)) := by simp
      _ ≤ (rE : ℝ) * (m : ℝ) * Real.exp (-(1 / 96 : ℝ) * ρ * d * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.exp_pos _).le
  have hLg_p : ∑ S ∈ Lgood, Real.exp (-(p * (S.card : ℝ)) / 18) ≤
      (4 : ℝ) ^ m * Real.exp (-(1 / 192 : ℝ) * ρ * (d / 16) * (τ0 / 2) ^ 2 * (m : ℝ) ^ 2) := by
    have hc : (Lgood.card : ℝ) ≤ (4 : ℝ) ^ m := by
      rw [← hpow4]; exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)
    calc ∑ S ∈ Lgood, Real.exp (-(p * (S.card : ℝ)) / 18)
        ≤ ∑ _S ∈ Lgood, Real.exp (-(1 / 192 : ℝ) * ρ * (d / 16) * (τ0 / 2) ^ 2 * (m : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun S hS => Real.exp_le_exp.mpr ?_
          rcases Finset.mem_image.mp hS with ⟨⟨X, Y⟩, hXY, rfl⟩
          have hXsub := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hXY).1).1
          have hYsub := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hXY).1).2
          rcases (Finset.mem_filter.mp hXY).2 with ⟨hXc, hYc, hdens⟩
          have hXpos : 0 < (X.card : ℝ) := by
            by_contra h; push_neg at h
            have h0 : X.card = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
            simp [pairDensity, h0] at hdens; linarith
          have hYpos : 0 < (Y.card : ℝ) := by
            by_contra h; push_neg at h
            have h0 : Y.card = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
            simp [pairDensity, h0] at hdens; linarith
          have hXYpos : 0 < (X.card : ℝ) * (Y.card : ℝ) := mul_pos hXpos hYpos
          have hpair_ge : (d / 16) * ((X.card : ℝ) * (Y.card : ℝ)) < (pairArcCard D X Y : ℝ) := by
            unfold pairDensity at hdens; rwa [lt_div_iff₀ hXYpos] at hdens
          have hEE : E.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) =
              (D \ Bnc).filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) := by
            ext e; simp only [E, Finset.mem_filter]
            exact ⟨fun ⟨⟨hD, _⟩, h1, h2⟩ => ⟨hD, h1, h2⟩,
              fun ⟨hD, h1, h2⟩ => ⟨⟨hD, hXsub h1, hYsub h2⟩, h1, h2⟩⟩
          rw [hEE]
          have hga := hgood_avail X Y hXsub hYsub hXc hYc hdens
          have hprod : ((τ0 / 2) * (m : ℝ)) ^ 2 ≤ (X.card : ℝ) * (Y.card : ℝ) := by
            calc ((τ0 / 2) * (m : ℝ)) ^ 2 = ((τ0 / 2) * (m : ℝ)) * ((τ0 / 2) * (m : ℝ)) := sq _
              _ ≤ (X.card : ℝ) * (Y.card : ℝ) := mul_le_mul hXc hYc (by positivity) (by positivity)
          have hpair_lb : (d / 16) * ((τ0 / 2) * (m : ℝ)) ^ 2 ≤ (pairArcCard D X Y : ℝ) :=
            (mul_le_mul_of_nonneg_left hprod (by positivity)).trans hpair_ge.le
          have hcard_lb : (15 / 16 : ℝ) * ((d / 16) * ((τ0 / 2) * (m : ℝ)) ^ 2) ≤
              (((D \ Bnc).filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) :=
            (mul_le_mul_of_nonneg_left hpair_lb (by norm_num)).trans hga
          have hmul := mul_le_mul_of_nonneg_left hcard_lb hp0.le
          have hring : p * ((15 / 16 : ℝ) * ((d / 16) * ((τ0 / 2) * (m : ℝ)) ^ 2)) / 18 =
              (5 / 192 : ℝ) * ρ * (d / 16) * (τ0 / 2) ^ 2 * (m : ℝ) ^ 2 := by
            change (ρ / 2) * _ / 18 = _; ring
          have hcoef : (1 / 192 : ℝ) * ρ * (d / 16) * (τ0 / 2) ^ 2 * (m : ℝ) ^ 2 ≤
              (5 / 192 : ℝ) * ρ * (d / 16) * (τ0 / 2) ^ 2 * (m : ℝ) ^ 2 := by
            have : 0 ≤ ρ * (d / 16) * (τ0 / 2) ^ 2 * (m : ℝ) ^ 2 := by positivity
            linarith only [this]
          linarith only [hmul, hring, hcoef]
      _ = (Lgood.card : ℝ) * Real.exp (-(1 / 192 : ℝ) * ρ * (d / 16) * (τ0 / 2) ^ 2 * (m : ℝ) ^ 2) := by simp
      _ ≤ (4 : ℝ) ^ m * Real.exp (-(1 / 192 : ℝ) * ρ * (d / 16) * (τ0 / 2) ^ 2 * (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
  have hsumU : ∑ S ∈ U, Real.exp (-(p * (S.card : ℝ)) / 16) ≤
      (∑ S ∈ Uout, Real.exp (-(p * (S.card : ℝ)) / 16)) +
      (∑ S ∈ Uin, Real.exp (-(p * (S.card : ℝ)) / 16)) +
      (∑ S ∈ Ularge, Real.exp (-(p * (S.card : ℝ)) / 16)) :=
    (finset_sum_union_le' (Uout ∪ Uin) Ularge (fun S => Real.exp (-(p * (S.card : ℝ)) / 16))
        (fun _ => (Real.exp_pos _).le)).trans
      (add_le_add_right
        (finset_sum_union_le' Uout Uin (fun S => Real.exp (-(p * (S.card : ℝ)) / 16))
          (fun _ => (Real.exp_pos _).le)) _)
  have hsumL : ∑ S ∈ L, Real.exp (-(p * (S.card : ℝ)) / 18) ≤
      (∑ S ∈ LavOut, Real.exp (-(p * (S.card : ℝ)) / 18)) +
      (∑ S ∈ LavIn, Real.exp (-(p * (S.card : ℝ)) / 18)) +
      (∑ S ∈ Lgood, Real.exp (-(p * (S.card : ℝ)) / 18)) :=
    (finset_sum_union_le' (LavOut ∪ LavIn) Lgood (fun S => Real.exp (-(p * (S.card : ℝ)) / 18))
        (fun _ => (Real.exp_pos _).le)).trans
      (add_le_add_right
        (finset_sum_union_le' LavOut LavIn (fun S => Real.exp (-(p * (S.card : ℝ)) / 18))
          (fun _ => (Real.exp_pos _).le)) _)
  obtain ⟨Si, hSi_sub, hSi_U, hSi_L⟩ :=
    exists_good_bern_subset hp0 hp1 E U L hU_sub hL_sub
      (by linarith only [hsumU, hsumL, hUout_p, hUin_p, hUl_p, hLavOut_p, hLavIn_p, hLg_p, hprob_out, hprob_av, hprob_good, hprob_large])
  refine ⟨Si, hSi_sub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    set Su := E.filter (fun e => e.1 = u)
    have hint : Si ∩ Su = Si.filter (fun e => e.1 = u) := by
      ext e; simp only [Su, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hSi_sub h1, h2⟩⟩
    rw [← hint]
    by_cases hb : (3 / 4 : ℝ) * ρ * (m : ℝ) ≤ (Su.card : ℝ)
    · have hle : Su.card ≤ m := (Finset.card_le_card_of_injOn Prod.snd
        (fun _ he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2)
        (fun _ h1 _ h2 hs => Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) hs)).trans_eq hB
      have hmem : Su ∈ U := Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hu, hb⟩))
      have hbound := hSi_U Su hmem
      have hmul := mul_le_mul_of_nonneg_left (by exact_mod_cast hle : (Su.card : ℝ) ≤ m)
        (show 0 ≤ (3 / 2 : ℝ) * p by positivity)
      have hring : (3 / 2 : ℝ) * p * (m : ℝ) = (3 / 4 : ℝ) * ρ * (m : ℝ) := by
        change _ * (ρ / 2) * _ = _; ring
      linarith only [hbound, hmul, hring]
    · have hle : ((Si ∩ Su).card : ℝ) ≤ (Su.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_right (s₁ := Si) (s₂ := Su))
      linarith only [hle, hb]
  · intro w hw
    set Sw := E.filter (fun e => e.2 = w)
    have hint : Si ∩ Sw = Si.filter (fun e => e.2 = w) := by
      ext e; simp only [Sw, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hSi_sub h1, h2⟩⟩
    rw [← hint]
    by_cases hb : (3 / 4 : ℝ) * ρ * (m : ℝ) ≤ (Sw.card : ℝ)
    · have hle : Sw.card ≤ m := (Finset.card_le_card_of_injOn Prod.fst
        (fun _ he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1)
        (fun _ h1 _ h2 hf => Prod.ext hf ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))).trans_eq hA
      have hmem : Sw ∈ U := Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hw, hb⟩))
      have hbound := hSi_U Sw hmem
      have hmul := mul_le_mul_of_nonneg_left (by exact_mod_cast hle : (Sw.card : ℝ) ≤ m)
        (show 0 ≤ (3 / 2 : ℝ) * p by positivity)
      have hring : (3 / 2 : ℝ) * p * (m : ℝ) = (3 / 4 : ℝ) * ρ * (m : ℝ) := by
        change _ * (ρ / 2) * _ = _; ring
      linarith only [hbound, hmul, hring]
    · have hle : ((Si ∩ Sw).card : ℝ) ≤ (Sw.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_right (s₁ := Si) (s₂ := Sw))
      linarith only [hle, hb]
  · intro S T hSA hTB hSc hTc
    set EST := E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)
    have hint : Si ∩ EST = Si.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T) := by
      ext e; simp only [EST, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hSi_sub h1, h2⟩⟩
    rw [← hint]
    by_cases hb : (3 / 4 : ℝ) * ρ * (S.card : ℝ) * (T.card : ℝ) ≤ (EST.card : ℝ)
    · have hle : EST.card ≤ S.card * T.card := (Finset.card_le_card (fun e he =>
        Finset.mem_product.mpr (Finset.mem_filter.mp he).2)).trans_eq (Finset.card_product S T)
      have hmem : EST ∈ U := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(S, T),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hSA,
          Finset.mem_powerset.mpr hTB⟩, hSc, hTc, hb⟩, rfl⟩)
      have hbound := hSi_U EST hmem
      have hmul := mul_le_mul_of_nonneg_left (by exact_mod_cast hle : (EST.card : ℝ) ≤ (S.card : ℝ) * (T.card : ℝ))
        (show 0 ≤ (3 / 2 : ℝ) * p by positivity)
      have hring : (3 / 2 : ℝ) * p * ((S.card : ℝ) * (T.card : ℝ)) = (3 / 4 : ℝ) * ρ * (S.card : ℝ) * (T.card : ℝ) := by
        change _ * (ρ / 2) * _ = _; ring
      linarith only [hbound, hmul, hring]
    · have hle : ((Si ∩ EST).card : ℝ) ≤ (EST.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_right (s₁ := Si) (s₂ := EST))
      linarith only [hle, hb]
  · intro j u hu
    set Sav := E.filter (fun e => e.1 = u ∧ e.2 ∈ P_avoid_out j u)
    have heq := card_pair_star_out E u (P_avoid_out j u)
    have hfilt : (P_avoid_out j u).filter (fun w => (u, w) ∈ E) =
        (P_avoid_out j u).filter (fun w => (u, w) ∈ D \ Bnc) := by
      ext w; simp only [E, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hu, hPav_out_sub j u h1⟩⟩
    have hge := hSi_L Sav (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)))
    have hle : (Si ∩ Sav).card ≤ ((P_avoid_out j u).filter (fun w => (u, w) ∈ Si)).card :=
      Finset.card_le_card_of_injOn Prod.snd
        (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2.2,
          by
            have h1 : e.1 = u := (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2.1
            have hSi : e ∈ Si := (Finset.mem_inter.mp he).1
            cases e; dsimp at h1 ⊢; subst h1; exact hSi⟩)
        (fun _ h1 _ h2 hs => Prod.ext ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.1.trans
          (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2.1.symm) hs)
    rw [heq, hfilt] at hge
    have hmul := mul_le_mul_of_nonneg_left (hPav_out_card j u hu) (show 0 ≤ (2 / 3 : ℝ) * p by positivity)
    have hring : (2 / 3 : ℝ) * p * ((3 / 8 : ℝ) * d * (m : ℝ)) = (ρ * d / 8) * (m : ℝ) := by
      change _ * (ρ / 2) * _ = _; ring
    have hleR : ((Si ∩ Sav).card : ℝ) ≤ (((P_avoid_out j u).filter (fun w => (u, w) ∈ Si)).card : ℝ) := by
      exact_mod_cast hle
    linarith only [hge, hmul, hring, hleR]
  · intro j w hw
    set Sav := E.filter (fun e => e.2 = w ∧ e.1 ∈ P_avoid_in j w)
    have heq := card_pair_star_in E w (P_avoid_in j w)
    have hfilt : (P_avoid_in j w).filter (fun u => (u, w) ∈ E) =
        (P_avoid_in j w).filter (fun u => (u, w) ∈ D \ Bnc) := by
      ext u; simp only [E, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hPav_in_sub j w h1, hw⟩⟩
    have hge := hSi_L Sav (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, w), Finset.mem_product.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)))
    have hle : (Si ∩ Sav).card ≤ ((P_avoid_in j w).filter (fun u => (u, w) ∈ Si)).card :=
      Finset.card_le_card_of_injOn Prod.fst
        (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2.2,
          by
            have h2 : e.2 = w := (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2.1
            have hSi : e ∈ Si := (Finset.mem_inter.mp he).1
            cases e; dsimp at h2 ⊢; subst h2; exact hSi⟩)
        (fun _ h1 _ h2 hf => Prod.ext hf ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.1.trans
          (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2.1.symm))
    rw [heq, hfilt] at hge
    have hmul := mul_le_mul_of_nonneg_left (hPav_in_card j w hw) (show 0 ≤ (2 / 3 : ℝ) * p by positivity)
    have hring : (2 / 3 : ℝ) * p * ((3 / 8 : ℝ) * d * (m : ℝ)) = (ρ * d / 8) * (m : ℝ) := by
      change _ * (ρ / 2) * _ = _; ring
    have hleR : ((Si ∩ Sav).card : ℝ) ≤ (((P_avoid_in j w).filter (fun u => (u, w) ∈ Si)).card : ℝ) := by
      exact_mod_cast hle
    linarith only [hge, hmul, hring, hleR]
  · intro X Y hXsub hYsub hXc hYc hdens
    set SXY := E.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)
    have hEE : SXY = (D \ Bnc).filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) := by
      ext e; simp only [SXY, E, Finset.mem_filter]
      exact ⟨fun ⟨⟨hD, _⟩, h1, h2⟩ => ⟨hD, h1, h2⟩,
        fun ⟨hD, h1, h2⟩ => ⟨⟨hD, hXsub h1, hYsub h2⟩, h1, h2⟩⟩
    have hge := hSi_L SXY (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(X, Y),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hXsub,
        Finset.mem_powerset.mpr hYsub⟩, hXc, hYc, hdens⟩, rfl⟩))
    have hle : (Si ∩ SXY).card ≤ (Si.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card :=
      Finset.card_le_card (fun e he => Finset.mem_filter.mpr
        ⟨(Finset.mem_inter.mp he).1, (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2⟩)
    rw [hEE] at hge hle
    have hmul := mul_le_mul_of_nonneg_left (hgood_avail X Y hXsub hYsub hXc hYc hdens)
      (show 0 ≤ (2 / 3 : ℝ) * p by positivity)
    have hring : (2 / 3 : ℝ) * p * ((15 / 16 : ℝ) * (pairArcCard D X Y : ℝ)) =
        (5 / 16 : ℝ) * ρ * (pairArcCard D X Y : ℝ) := by
      change _ * (ρ / 2) * _ = _; ring
    have hcoef : (ρ / 4) * (pairArcCard D X Y : ℝ) ≤ (5 / 16 : ℝ) * ρ * (pairArcCard D X Y : ℝ) := by
      have : 0 ≤ ρ * (pairArcCard D X Y : ℝ) := by positivity
      linarith only [this]
    have hleR : ((Si ∩ (D \ Bnc).filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) ≤
        ((Si.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) := by
      exact_mod_cast hle
    rw [← mul_assoc] at hge
    linarith only [hge, hmul, hring, hcoef, hleR]

end PairSample

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice
