import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux

/-!
# Lemma 3.10 of Osthus–Staden (fixed with vertex lower bound)

Proves `ErdosFaberLovasz.Specs.Thm39DirKoApproxAux.Lemma310FixedStatement`:
the `r`-fold blow-up (`r ≥ 3`) of a sufficiently large loopless robust `(ν, τ)`-outexpander
`G` (with `0 < ν`, `3 * ν ≤ τ`, `6 * τ ≤ 1`) has degrees scaled by `r` and is a robust
`(ν ^ 3, 2 * τ)`-outexpander.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.L310

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux

section Helpers

private lemma dOut_blowUp {V : Type} [Fintype V] [DecidableEq V]
    (G : Finset (V × V)) (r : ℕ) (x : V) (i : Fin r) :
    dOut (blowUp G r) (x, i) = r * dOut G x := by
  unfold dOut blowUp
  have hEq :
      (Finset.univ.filter (fun p : (V × Fin r) × (V × Fin r) => (p.1.1, p.2.1) ∈ G)).filter
          (fun p => p.1 = (x, i)) =
        ((G.filter (fun a => a.1 = x)) ×ˢ (Finset.univ : Finset (Fin r))).image
          (fun q => ((x, i), (q.1.2, q.2))) := by
    ext ⟨⟨u, a⟩, ⟨v, b⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Prod.mk.injEq, and_true]
    constructor
    · rintro ⟨hG, rfl, rfl⟩
      exact ⟨((u, v), b), ⟨hG, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨⟨⟨u', v'⟩, b'⟩, ⟨hG, hu'⟩, ⟨rfl, rfl⟩, hv', hb'⟩
      dsimp at hu' hv' hb'
      subst hu'; subst hv'; subst hb'
      exact ⟨hG, rfl, rfl⟩
  rw [hEq, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  · intro ⟨⟨u1, v1⟩, b1⟩ h1 ⟨⟨u2, v2⟩, b2⟩ h2 hEq'
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      and_true] at h1 h2
    simp only [Prod.mk.injEq] at hEq'
    rcases hEq' with ⟨_, hv, hb⟩
    have hu : u1 = u2 := h1.2.trans h2.2.symm
    subst hu; subst hv; subst hb; rfl

private lemma dIn_blowUp {V : Type} [Fintype V] [DecidableEq V]
    (G : Finset (V × V)) (r : ℕ) (x : V) (i : Fin r) :
    dIn (blowUp G r) (x, i) = r * dIn G x := by
  unfold dIn blowUp
  have hEq :
      (Finset.univ.filter (fun p : (V × Fin r) × (V × Fin r) => (p.1.1, p.2.1) ∈ G)).filter
          (fun p => p.2 = (x, i)) =
        ((G.filter (fun a => a.2 = x)) ×ˢ (Finset.univ : Finset (Fin r))).image
          (fun q => ((q.1.1, q.2), (x, i))) := by
    ext ⟨⟨u, a⟩, ⟨v, b⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Prod.mk.injEq, and_true]
    constructor
    · rintro ⟨hG, rfl, rfl⟩
      exact ⟨((u, v), a), ⟨hG, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨⟨⟨u', v'⟩, a'⟩, ⟨hG, hv'⟩, ⟨hu', ha'⟩, rfl, rfl⟩
      dsimp at hv' hu' ha'
      subst hv'; subst hu'; subst ha'
      exact ⟨hG, rfl, rfl⟩
  rw [hEq, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  · intro ⟨⟨u1, v1⟩, a1⟩ h1 ⟨⟨u2, v2⟩, a2⟩ h2 hEq'
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      and_true] at h1 h2
    simp only [Prod.mk.injEq] at hEq'
    rcases hEq' with ⟨⟨hu, ha⟩, _⟩
    have hv : v1 = v2 := h1.2.trans h2.2.symm
    subst hu; subst hv; subst ha; rfl

private lemma card_fiber_sum {V : Type} [Fintype V] [DecidableEq V]
    {r : ℕ} (S : Finset (V × Fin r)) :
    ∑ v : V, (Finset.univ.filter (fun i : Fin r => (v, i) ∈ S)).card = S.card := by
  have hEq :
      S = Finset.univ.biUnion
        (fun v : V => (Finset.univ.filter (fun i : Fin r => (v, i) ∈ S)).image (fun i => (v, i))) := by
    ext ⟨v, i⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_filter, Prod.mk.injEq]
    constructor
    · intro hS
      exact ⟨v, i, hS, rfl, rfl⟩
    · rintro ⟨v', i', hS, rfl, rfl⟩
      exact hS
  conv_rhs => rw [hEq]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_image_of_injective]
    intro i j hij
    exact (Prod.mk.inj hij).2
  · intro v1 _ v2 _ hv
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp1 with ⟨i1, _, rfl⟩
    rcases hp2 with ⟨i2, _, hEq'⟩
    exact hv (Prod.mk.inj hEq').1.symm

private lemma inNbrs_inter_blowUp_card {V : Type} [Fintype V] [DecidableEq V]
    (G : Finset (V × V)) (r : ℕ) (S : Finset (V × Fin r)) (y : V) (j : Fin r) :
    (inNbrs (blowUp G r) (y, j) ∩ S).card =
      ∑ u ∈ inNbrs G y, (Finset.univ.filter (fun i : Fin r => (u, i) ∈ S)).card := by
  have hEq :
      inNbrs (blowUp G r) (y, j) ∩ S =
        (inNbrs G y).biUnion
          (fun u => (Finset.univ.filter (fun i : Fin r => (u, i) ∈ S)).image (fun i => (u, i))) := by
    ext ⟨u, i⟩
    simp only [Finset.mem_inter, inNbrs, blowUp, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hG, hS⟩
      exact ⟨u, hG, i, hS, rfl, rfl⟩
    · rintro ⟨u', hG, i', hS, rfl, rfl⟩
      exact ⟨hG, hS⟩
  rw [hEq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_image_of_injective]
    intro a b hab
    exact (Prod.mk.inj hab).2
  · intro u1 _ u2 _ hu
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp1 with ⟨i1, _, rfl⟩
    rcases hp2 with ⟨i2, _, hEq'⟩
    exact hu (Prod.mk.inj hEq').1.symm

private lemma robustOutNbrs_mono {V : Type} [Fintype V] [DecidableEq V]
    (ν : ℝ) (G : Finset (V × V)) {A₁ A₂ : Finset V} (hsub : A₁ ⊆ A₂) :
    robustOutNbrs ν G A₁ ⊆ robustOutNbrs ν G A₂ := by
  intro y hy
  classical
  simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  have hle : (inNbrs G y ∩ A₁).card ≤ (inNbrs G y ∩ A₂).card :=
    Finset.card_le_card (Finset.inter_subset_inter_left hsub)
  have hleR : ((inNbrs G y ∩ A₁).card : ℝ) ≤ ((inNbrs G y ∩ A₂).card : ℝ) := by
    exact_mod_cast hle
  linarith

end Helpers

/-- Proof of `Lemma310FixedStatement`. -/
theorem lemma310_fixed : Lemma310FixedStatement := by
  intro ν τ hν h3ντ h6τ1
  have hτ_pos : 0 < τ := by linarith
  have hτ_le : τ ≤ 1 / 6 := by linarith
  have hν_le : ν ≤ 1 / 18 := by linarith
  refine ⟨max 3 (Nat.ceil (2 / τ)), le_max_left _ _, ?_⟩
  intro r hr3 n hn V _ _ hcard G _hG_loop hG_exp
  refine ⟨fun x i => ⟨dOut_blowUp G r x i, dIn_blowUp G r x i⟩, ?_⟩
  classical
  have hν3_le_ν2 : ν ^ 3 ≤ ν ^ 2 := by nlinarith
  have hν2_le_ν : ν ^ 2 ≤ ν := by nlinarith
  have hν3_le_2τ : ν ^ 3 ≤ 2 * τ := by linarith
  have h2τ_lt_1 : 2 * τ < 1 := by linarith
  refine ⟨hν3_le_2τ, h2τ_lt_1, ?_⟩
  intro S hS_lo hS_hi
  have hcard_prod : Fintype.card (V × Fin r) = n * r := by
    rw [Fintype.card_prod, hcard, Fintype.card_fin]
  have hcard_prodR : (Fintype.card (V × Fin r) : ℝ) = (r : ℝ) * (n : ℝ) := by
    rw [hcard_prod, Nat.cast_mul, mul_comm]
  rw [hcard_prodR] at hS_lo hS_hi ⊢
  have hn_ge_ceil : 2 / τ ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
  have hτn_ge_2 : 2 ≤ τ * (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hn_ge_ceil hτ_pos.le
    rw [mul_div_cancel₀ _ hτ_pos.ne'] at h
    exact h
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_left 3 _) hn
    linarith
  set w : V → ℕ := fun v => (Finset.univ.filter (fun i : Fin r => (v, i) ∈ S)).card
  have hw_le_r : ∀ v : V, w v ≤ r := fun v => by
    calc
      w v ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
      _ = r := by simp
  set A : Finset V := Finset.univ.filter (fun v : V => ν ^ 2 * (r : ℝ) ≤ (w v : ℝ))
  -- Every robust out-neighbour of A in G lifts to r robust out-neighbours of S in blowUp G r
  have hlift :
      (robustOutNbrs ν G A ×ˢ (Finset.univ : Finset (Fin r))) ⊆
        robustOutNbrs (ν ^ 3) (blowUp G r) S := by
    intro ⟨y, j⟩ hyj
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hyj
    simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hyj ⊢
    rw [hcard] at hyj
    rw [hcard_prodR, inNbrs_inter_blowUp_card, Nat.cast_sum]
    calc
      ν ^ 3 * ((r : ℝ) * (n : ℝ))
          = (ν * (n : ℝ)) * (ν ^ 2 * (r : ℝ)) := by ring
      _ ≤ ((inNbrs G y ∩ A).card : ℝ) * (ν ^ 2 * (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hyj (by positivity)
      _ = ∑ _u ∈ inNbrs G y ∩ A, ν ^ 2 * (r : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ inNbrs G y ∩ A, (w u : ℝ) := by
          apply Finset.sum_le_sum
          intro u hu
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
      _ ≤ ∑ u ∈ inNbrs G y, (w u : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
          intro u _ _
          exact Nat.cast_nonneg _
  have hRN_ge_rA :
      (r : ℝ) * ((robustOutNbrs ν G A).card : ℝ) ≤
        ((robustOutNbrs (ν ^ 3) (blowUp G r) S).card : ℝ) := by
    have hle := Finset.card_le_card hlift
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at hle
    exact_mod_cast hle
  -- Bound |S| in terms of |A|
  have hS_le_A : (S.card : ℝ) ≤ (A.card : ℝ) * (r : ℝ) + ν ^ 2 * (r : ℝ) * (n : ℝ) := by
    have hsum_eq : (S.card : ℝ) = ∑ v : V, (w v : ℝ) := by
      rw [← card_fiber_sum S, Nat.cast_sum]
    rw [hsum_eq, ← Finset.sum_add_sum_compl A (fun v : V => (w v : ℝ))]
    have hsumA : ∑ v ∈ A, (w v : ℝ) ≤ (A.card : ℝ) * (r : ℝ) := by
      calc
        ∑ v ∈ A, (w v : ℝ) ≤ ∑ _v ∈ A, (r : ℝ) := by
          apply Finset.sum_le_sum
          intro v _
          exact_mod_cast hw_le_r v
        _ = (A.card : ℝ) * (r : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsumAc : ∑ v ∈ Aᶜ, (w v : ℝ) ≤ ν ^ 2 * (r : ℝ) * (n : ℝ) := by
      calc
        ∑ v ∈ Aᶜ, (w v : ℝ) ≤ ∑ _v ∈ Aᶜ, ν ^ 2 * (r : ℝ) := by
          apply Finset.sum_le_sum
          intro v hv
          have hnotA : v ∉ A := Finset.mem_compl.mp hv
          have hlt : (w v : ℝ) < ν ^ 2 * (r : ℝ) := by
            by_contra hge
            push_neg at hge
            exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hge⟩)
          exact hlt.le
        _ = (Aᶜ.card : ℝ) * (ν ^ 2 * (r : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (ν ^ 2 * (r : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hle : Aᶜ.card ≤ Fintype.card V := Finset.card_le_univ _
          rw [hcard] at hle
          exact_mod_cast hle
        _ = ν ^ 2 * (r : ℝ) * (n : ℝ) := by ring
    linarith
  have hA_lo : τ * (n : ℝ) ≤ (A.card : ℝ) := by
    have h1 : (r : ℝ) * (τ * (n : ℝ)) ≤ (r : ℝ) * (A.card : ℝ) := by
      have hν2_le_τ : ν ^ 2 ≤ τ := by linarith
      have h2 : ν ^ 2 * (r : ℝ) * (n : ℝ) ≤ τ * ((r : ℝ) * (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hν2_le_τ (mul_nonneg hr_pos.le hn_pos.le)
        linarith
      linarith
    exact le_of_mul_le_mul_left h1 hr_pos
  -- Case split on whether |A| ≤ (1 - τ) n
  by_cases hA_hi : (A.card : ℝ) ≤ (1 - τ) * (n : ℝ)
  · have hexpA := hG_exp.2.2 A (by rw [hcard]; exact hA_lo) (by rw [hcard]; exact hA_hi)
    rw [hcard] at hexpA
    have hmul := mul_le_mul_of_nonneg_left hexpA hr_pos.le
    have hν2_small : ν ^ 2 ≤ ν / 18 := by nlinarith [hν, hν_le]
    have hν_gap : ν ^ 3 * ((r : ℝ) * (n : ℝ)) ≤ (ν - ν ^ 2) * ((r : ℝ) * (n : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hr_pos.le hn_pos.le)
      linarith
    linarith
  · push_neg at hA_hi
    set k : ℕ := Nat.floor ((1 - τ) * (n : ℝ))
    have hk_le_real : (k : ℝ) ≤ (1 - τ) * (n : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith) hn_pos.le)
    have hk_gt : (1 - τ) * (n : ℝ) - 1 < (k : ℝ) := by
      have := Nat.lt_floor_add_one ((1 - τ) * (n : ℝ))
      linarith
    have hk_le_A : k ≤ A.card := by
      have : (k : ℝ) ≤ (A.card : ℝ) := le_trans hk_le_real hA_hi.le
      exact_mod_cast this
    obtain ⟨A', hA'_sub, hA'_card⟩ := Finset.exists_subset_card_eq hk_le_A
    have hA'_lo : τ * (n : ℝ) ≤ (A'.card : ℝ) := by
      rw [hA'_card]
      have h12τ : 1 ≤ (1 - 2 * τ) * (n : ℝ) := by
        have h1 : (2 / 3 : ℝ) * (n : ℝ) ≤ (1 - 2 * τ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
        have h2 : (3 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans (le_max_left 3 _) hn
        linarith
      linarith
    have hA'_hi : (A'.card : ℝ) ≤ (1 - τ) * (n : ℝ) := by
      rw [hA'_card]; exact hk_le_real
    have hexpA' := hG_exp.2.2 A' (by rw [hcard]; exact hA'_lo) (by rw [hcard]; exact hA'_hi)
    rw [hcard, hA'_card] at hexpA'
    have hmono : ((robustOutNbrs ν G A').card : ℝ) ≤ ((robustOutNbrs ν G A).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (robustOutNbrs_mono ν G hA'_sub)
    have hmul : (r : ℝ) * ((1 - τ) * (n : ℝ) - 1 + ν * (n : ℝ)) ≤
        (r : ℝ) * ((robustOutNbrs ν G A).card : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hr_pos.le
      linarith
    have hgap : (r : ℝ) ≤ (τ + ν - ν ^ 3) * ((r : ℝ) * (n : ℝ)) := by
      have h1 : (r : ℝ) * 1 ≤ (r : ℝ) * (τ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
      have h2 : 0 ≤ (ν - ν ^ 3) * ((r : ℝ) * (n : ℝ)) :=
        mul_nonneg (by linarith) (mul_nonneg hr_pos.le hn_pos.le)
      linarith
    linarith

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.L310
