import Mathlib
import ErdosFaberLovasz.Specs.Molloy64Tools

/-!
# Symmetric Lovász Local Lemma on finite product spaces (`MOLLOY64_LLL`)

Proves `ErdosFaberLovasz.Specs.Molloy64Tools.SymmetricLLLStatement` on the uniform
finite product space `V → Fin k` using exact combinatorial independence for events
with disjoint coordinate supports and strong induction on the size of the conditioning
index set `R : Finset I`.
-/

namespace ErdosFaberLovasz.Impl.Thm61.Molloy64.LLL

open ErdosFaberLovasz.Specs.Molloy64Tools
open scoped BigOperators

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma card_space_pos {k : ℕ} (hk : 1 ≤ k) :
    (0 : ℝ) < (Fintype.card (V → Fin k) : ℝ) := by
  have hk_pos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  rw [Fintype.card_fun, Fintype.card_fin]
  exact_mod_cast pow_pos hk_pos (Fintype.card V)

private lemma prob_nonneg {k : ℕ} (P : (V → Fin k) → Prop) : 0 ≤ prob P := by
  classical
  unfold prob
  positivity

private lemma prob_eq_card_div {k : ℕ} (P : (V → Fin k) → Prop) [DecidablePred P] :
    prob P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card (V → Fin k) : ℝ) := by
  unfold prob
  congr 3
  ext σ
  simp

private lemma exists_of_prob_pos {k : ℕ} (hk : 1 ≤ k) {P : (V → Fin k) → Prop}
    (h : 0 < prob P) : ∃ σ : V → Fin k, P σ := by
  classical
  rw [prob_eq_card_div] at h
  have hnum : (0 : ℝ) < ((Finset.univ.filter P).card : ℝ) :=
    (div_pos_iff_of_pos_right (card_space_pos (V := V) hk)).mp h
  have hcard : 0 < (Finset.univ.filter P).card := by exact_mod_cast hnum
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hcard
  exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩

private lemma prob_true {k : ℕ} (hk : 1 ≤ k) :
    prob (V := V) (k := k) (fun _ => True) = 1 := by
  classical
  have h : Finset.univ.filter (fun _ : V → Fin k => True) = Finset.univ := by ext; simp
  rw [prob_eq_card_div, h, Finset.card_univ, div_self (card_space_pos (V := V) hk).ne']

private lemma prob_mono {k : ℕ} {P Q : (V → Fin k) → Prop} (h : ∀ σ, P σ → Q σ) :
    prob P ≤ prob Q := by
  classical
  unfold prob
  have hsub : Finset.univ.filter P ⊆ Finset.univ.filter Q := by
    intro σ hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h σ (Finset.mem_filter.mp hσ).2⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg _)

private lemma prob_split {k : ℕ} (A B : (V → Fin k) → Prop) :
    prob (fun σ => A σ ∧ B σ) + prob (fun σ => ¬ A σ ∧ B σ) = prob B := by
  classical
  rw [prob_eq_card_div, prob_eq_card_div, prob_eq_card_div, ← add_div]
  congr 1
  have hdisj : Disjoint (Finset.univ.filter (fun σ => A σ ∧ B σ))
      (Finset.univ.filter (fun σ => ¬ A σ ∧ B σ)) := by
    rw [Finset.disjoint_left]
    intro σ h₁ h₂
    exact (Finset.mem_filter.mp h₂).2.1 (Finset.mem_filter.mp h₁).2.1
  have hunion :
      Finset.univ.filter (fun σ => A σ ∧ B σ) ∪
        Finset.univ.filter (fun σ => ¬ A σ ∧ B σ) =
      Finset.univ.filter B := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hA : A σ <;> simp [hA]
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  exact_mod_cast hcard.symm

/-- Splitting `V → Fin k` into `(S → Fin k) × (Sᶜ → Fin k)` via `Equiv`. -/
private def splitEquiv {k : ℕ} (S : Finset V) :
    (V → Fin k) ≃ (({x : V // x ∈ S} → Fin k) × ({x : V // x ∉ S} → Fin k)) where
  toFun σ := (fun x => σ x.1, fun x => σ x.1)
  invFun p x := if h : x ∈ S then p.1 ⟨x, h⟩ else p.2 ⟨x, h⟩
  left_inv σ := by
    funext x
    by_cases h : x ∈ S <;> simp [h]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    ext x
    · simp [x.2]
    · simp [x.2]

/-- Independence of two events depending on disjoint coordinate sets `S_A` and `S_B`. -/
private lemma prob_and_of_disjoint_support {k : ℕ} (hk : 1 ≤ k)
    (S_A S_B : Finset V) (hdisj : Disjoint S_A S_B)
    (A B : (V → Fin k) → Prop)
    (hA : ∀ σ τ, (∀ x ∈ S_A, σ x = τ x) → (A σ ↔ A τ))
    (hB : ∀ σ τ, (∀ x ∈ S_B, σ x = τ x) → (B σ ↔ B τ)) :
    prob (fun σ => A σ ∧ B σ) = prob A * prob B := by
  classical
  have hk_pos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  let e := splitEquiv (V := V) (k := k) S_A
  let c0 : Fin k := ⟨0, hk_pos⟩
  let A' : ({x : V // x ∈ S_A} → Fin k) → Prop :=
    fun p₁ => A (e.symm (p₁, fun _ => c0))
  let B' : ({x : V // x ∉ S_A} → Fin k) → Prop :=
    fun p₂ => B (e.symm (fun _ => c0, p₂))
  have hA_iff : ∀ σ : V → Fin k, A σ ↔ A' (e σ).1 := by
    intro σ
    apply hA
    intro x hx
    simp [e, splitEquiv, hx]
  have hB_iff : ∀ σ : V → Fin k, B σ ↔ B' (e σ).2 := by
    intro σ
    apply hB
    intro x hx
    have hx_not : x ∉ S_A := Finset.disjoint_right.mp hdisj hx
    simp [e, splitEquiv, hx_not]
  let FA : Finset ({x : V // x ∈ S_A} → Fin k) := Finset.univ.filter A'
  let FB : Finset ({x : V // x ∉ S_A} → Fin k) := Finset.univ.filter B'
  have hcard_AB :
      (Finset.univ.filter (fun σ => A σ ∧ B σ)).card = FA.card * FB.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun σ _ => e σ) ?_ ?_ ?_
    · intro σ hσ
      have hσ' := (Finset.mem_filter.mp hσ).2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hA_iff σ).mp hσ'.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hB_iff σ).mp hσ'.2⟩⟩
    · intro σ₁ _ σ₂ _ hEq
      exact e.injective hEq
    · intro p hp
      have hp' := Finset.mem_product.mp hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply p⟩
      · exact (hA_iff (e.symm p)).mpr (by simpa [e.apply_symm_apply] using (Finset.mem_filter.mp hp'.1).2)
      · exact (hB_iff (e.symm p)).mpr (by simpa [e.apply_symm_apply] using (Finset.mem_filter.mp hp'.2).2)
  have hcard_A :
      (Finset.univ.filter A).card =
        FA.card * Fintype.card ({x : V // x ∉ S_A} → Fin k) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun σ _ => e σ) ?_ ?_ ?_
    · intro σ hσ
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hA_iff σ).mp (Finset.mem_filter.mp hσ).2⟩,
         Finset.mem_univ _⟩
    · intro σ₁ _ σ₂ _ hEq
      exact e.injective hEq
    · intro p hp
      have hp' := Finset.mem_product.mp hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
      exact (hA_iff (e.symm p)).mpr (by simpa [e.apply_symm_apply] using (Finset.mem_filter.mp hp'.1).2)
  have hcard_B :
      (Finset.univ.filter B).card =
        Fintype.card ({x : V // x ∈ S_A} → Fin k) * FB.card := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun σ _ => e σ) ?_ ?_ ?_
    · intro σ hσ
      exact Finset.mem_product.mpr
        ⟨Finset.mem_univ _,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hB_iff σ).mp (Finset.mem_filter.mp hσ).2⟩⟩
    · intro σ₁ _ σ₂ _ hEq
      exact e.injective hEq
    · intro p hp
      have hp' := Finset.mem_product.mp hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
      exact (hB_iff (e.symm p)).mpr (by simpa [e.apply_symm_apply] using (Finset.mem_filter.mp hp'.2).2)
  have hcard_tot :
      Fintype.card (V → Fin k) =
        Fintype.card ({x : V // x ∈ S_A} → Fin k) *
          Fintype.card ({x : V // x ∉ S_A} → Fin k) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr e
  rw [prob_eq_card_div, prob_eq_card_div, prob_eq_card_div, hcard_AB, hcard_A, hcard_B, hcard_tot]
  have h1 : (Fintype.card ({x : V // x ∈ S_A} → Fin k) : ℝ) ≠ 0 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast (pow_pos hk_pos _).ne'
  have h2 : (Fintype.card ({x : V // x ∉ S_A} → Fin k) : ℝ) ≠ 0 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast (pow_pos hk_pos _).ne'
  push_cast
  field_simp [h1, h2]
  ring

/-- Elementary inequality: for `d ≥ 1`, `1 / e ≤ (1 - 1 / (d + 1)) ^ d`. -/
private lemma inv_exp_one_le_one_sub_pow {d : ℕ} (hd : 1 ≤ d) :
    (Real.exp 1)⁻¹ ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hstep : 1 + 1 / (d : ℝ) ≤ Real.exp (1 / (d : ℝ)) := by
    have := Real.add_one_le_exp (1 / (d : ℝ))
    linarith
  have hpow : (1 + 1 / (d : ℝ)) ^ d ≤ (Real.exp (1 / (d : ℝ))) ^ d :=
    pow_le_pow_left₀ (by positivity) hstep d
  have hexp : (Real.exp (1 / (d : ℝ))) ^ d = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [hd_pos.ne']
  rw [hexp] at hpow
  have hfrac : (1 - 1 / ((d : ℝ) + 1)) = (1 + 1 / (d : ℝ))⁻¹ := by
    field_simp [hd_pos.ne', hd1_pos.ne']
  rw [hfrac, inv_pow]
  exact inv_anti₀ (by positivity) hpow

end Helpers

/-- Symmetric Lovász Local Lemma on finite product spaces `V → Fin k`. -/
theorem symmetricLLL : SymmetricLLLStatement := by
  classical
  intro V I _ _ _ _ k hk S E p d hp hdep hprob hdeg hLLL
  let Avoid : Finset I → (V → Fin k) → Prop := fun R σ => ∀ j ∈ R, ¬ E j σ
  have hAvoid_dep : ∀ R : Finset I, ∀ σ τ : V → Fin k,
      (∀ x ∈ R.biUnion S, σ x = τ x) → (Avoid R σ ↔ Avoid R τ) := by
    intro R σ τ hEq
    constructor
    · intro h j hj
      exact (hdep j σ τ fun x hx => hEq x (Finset.mem_biUnion.mpr ⟨j, hj, hx⟩)).not.mp (h j hj)
    · intro h j hj
      exact (hdep j σ τ fun x hx => hEq x (Finset.mem_biUnion.mpr ⟨j, hj, hx⟩)).not.mpr (h j hj)
  have hAvoid_insert : ∀ (j : I) (R : Finset I) (σ : V → Fin k),
      Avoid (insert j R) σ ↔ ¬ E j σ ∧ Avoid R σ := by
    intro j R σ
    simp only [Avoid, Finset.mem_insert, forall_eq_or_imp]
  -- Case split on `d = 0` vs `1 ≤ d`
  by_cases hd0 : d = 0
  · subst hd0
    have hp_lt_one : p < 1 := by
      simp only [Nat.cast_zero, zero_add, mul_one] at hLLL
      have he1 : (1 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      nlinarith
    have hAvoid_pos : ∀ R : Finset I, 0 < prob (Avoid R) := by
      intro R
      induction R using Finset.induction_on with
      | empty =>
        have hEq : Avoid ∅ = fun _ => True := by
          funext σ; simp [Avoid]
        rw [hEq, prob_true hk]
        norm_num
      | @insert j R' hj ih =>
        have hdisj_all : Disjoint (S j) (R'.biUnion S) := by
          rw [Finset.disjoint_biUnion_right]
          intro i hi
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          by_contra hnd
          have hmem : i ∈ Finset.univ.filter (fun i' : I => i' ≠ j ∧ ¬ Disjoint (S j) (S i')) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hnd⟩
          have hpos : 0 < (Finset.univ.filter (fun i' : I => i' ≠ j ∧ ¬ Disjoint (S j) (S i'))).card :=
            Finset.card_pos.mpr ⟨i, hmem⟩
          have := hdeg j
          omega
        have hind := prob_and_of_disjoint_support hk (S j) (R'.biUnion S) hdisj_all
          (E j) (Avoid R') (hdep j) (hAvoid_dep R')
        have hsp := prob_split (E j) (Avoid R')
        have hEq : Avoid (insert j R') = fun σ => ¬ E j σ ∧ Avoid R' σ := by
          funext σ; exact propext (hAvoid_insert j R' σ)
        rw [hEq]
        have hE_le : prob (E j) ≤ p := hprob j
        nlinarith
    obtain ⟨σ, hσ⟩ := exists_of_prob_pos hk (hAvoid_pos Finset.univ)
    exact ⟨σ, fun i => hσ i (Finset.mem_univ i)⟩
  · have hd1 : 1 ≤ d := by omega
    let x : ℝ := 1 / ((d : ℝ) + 1)
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hx_pos : 0 < x := by positivity
    have hx_lt_one : x < 1 := by
      simp only [x]
      rw [div_lt_one hd1_pos]
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      linarith
    have h1x_pos : 0 < 1 - x := by linarith
    have hp_le_x : p ≤ x * (1 - x) ^ d := by
      have h1 : p ≤ (Real.exp 1)⁻¹ * x := by
        have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
        have h2 : p * (Real.exp 1 * ((d : ℝ) + 1)) ≤ 1 := by linarith
        have h3 : p ≤ 1 / (Real.exp 1 * ((d : ℝ) + 1)) :=
          (le_div_iff₀ (by positivity)).mpr h2
        have h4 : 1 / (Real.exp 1 * ((d : ℝ) + 1)) = (Real.exp 1)⁻¹ * x := by
          simp only [x]
          field_simp [he_pos.ne', hd1_pos.ne']
        linarith
      have h2 := inv_exp_one_le_one_sub_pow hd1
      have h3 : (Real.exp 1)⁻¹ * x ≤ (1 - x) ^ d * x :=
        mul_le_mul_of_nonneg_right h2 hx_pos.le
      linarith
    -- Strong induction on `m = R.card`
    have hMain : ∀ m : ℕ, ∀ R : Finset I, R.card = m →
        0 < prob (Avoid R) ∧
        ∀ i : I, i ∉ R → prob (fun σ => E i σ ∧ Avoid R σ) ≤ x * prob (Avoid R) := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro R hRcard
        -- Part (A): `0 < prob (Avoid R)`
        have hA : 0 < prob (Avoid R) := by
          by_cases hRempty : R = ∅
          · subst hRempty
            have hEq : Avoid ∅ = fun _ => True := by funext σ; simp [Avoid]
            rw [hEq, prob_true hk]
            norm_num
          · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hRempty
            let R' := R.erase j
            have hR'_lt : R'.card < m := by
              rw [← hRcard]
              exact Finset.card_erase_lt_of_mem hj
            have hIH := ih R'.card hR'_lt R' rfl
            have hj_not : j ∉ R' := Finset.not_mem_erase j R
            have hbound := hIH.2 j hj_not
            have hsp := prob_split (E j) (Avoid R')
            have hEq : Avoid R = fun σ => ¬ E j σ ∧ Avoid R' σ := by
              rw [← Finset.insert_erase hj]
              funext σ
              exact propext (hAvoid_insert j R' σ)
            rw [hEq]
            nlinarith [hIH.1]
        refine ⟨hA, ?_⟩
        -- Part (B): `∀ i ∉ R, prob (E i ∧ Avoid R) ≤ x * prob (Avoid R)`
        intro i hiR
        let R₁ := R.filter (fun j => ¬ Disjoint (S i) (S j))
        let R₂ := R.filter (fun j => Disjoint (S i) (S j))
        have hR_union : R₁ ∪ R₂ = R := by
          ext j
          simp only [Finset.mem_union, Finset.mem_filter, R₁, R₂]
          by_cases h : Disjoint (S i) (S j) <;> simp [h]
        have hR₁_card : R₁.card ≤ d := by
          have hsub : R₁ ⊆ Finset.univ.filter (fun j : I => j ≠ i ∧ ¬ Disjoint (S i) (S j)) := by
            intro j hj
            have hj' := Finset.mem_filter.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hiR (h ▸ hj'.1), hj'.2⟩
          exact (Finset.card_le_card hsub).trans (hdeg i)
        have hdisj_iR₂ : Disjoint (S i) (R₂.biUnion S) := by
          rw [Finset.disjoint_biUnion_right]
          intro j hj
          exact (Finset.mem_filter.mp hj).2
        have hnum_le : prob (fun σ => E i σ ∧ Avoid R σ) ≤ p * prob (Avoid R₂) := by
          have h1 : prob (fun σ => E i σ ∧ Avoid R σ) ≤ prob (fun σ => E i σ ∧ Avoid R₂ σ) := by
            apply prob_mono
            intro σ ⟨hEi, hAv⟩
            exact ⟨hEi, fun j hj => hAv j (Finset.mem_filter.mp hj).1⟩
          have h2 := prob_and_of_disjoint_support hk (S i) (R₂.biUnion S) hdisj_iR₂
            (E i) (Avoid R₂) (hdep i) (hAvoid_dep R₂)
          have h3 : prob (E i) * prob (Avoid R₂) ≤ p * prob (Avoid R₂) :=
            mul_le_mul_of_nonneg_right (hprob i) (prob_nonneg _)
          linarith
        -- Lower bound on `prob (Avoid R)` in terms of `prob (Avoid R₂)`
        have hden_ge : ∀ T : Finset I, T ⊆ R₁ →
            (1 - x) ^ T.card * prob (Avoid R₂) ≤ prob (Avoid (T ∪ R₂)) := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
            intro _
            simp
          | @insert j T' hjT' ihT =>
            intro hsub
            have hT'_sub : T' ⊆ R₁ := (Finset.subset_insert j T').trans hsub
            have hjR₁ : j ∈ R₁ := hsub (Finset.mem_insert_self j T')
            have hj_not_R₂ : j ∉ R₂ := by
              intro h
              exact (Finset.mem_filter.mp hjR₁).2 (Finset.mem_filter.mp h).2
            have hj_not_union : j ∉ T' ∪ R₂ := by
              simp [hjT', hj_not_R₂]
            have hcard_lt : (T' ∪ R₂).card < m := by
              have hss : T' ∪ R₂ ⊂ R := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.union_subset (hT'_sub.trans (Finset.filter_subset _ _))
                  (Finset.filter_subset _ _), ?_⟩
                intro hEq
                exact hj_not_union (hEq ▸ (Finset.mem_filter.mp hjR₁).1)
              rw [← hRcard]
              exact Finset.card_lt_card hss
            have hIH_j := (ih (T' ∪ R₂).card hcard_lt (T' ∪ R₂) rfl).2 j hj_not_union
            have hsp := prob_split (E j) (Avoid (T' ∪ R₂))
            have hEq : Avoid (insert j T' ∪ R₂) = fun σ => ¬ E j σ ∧ Avoid (T' ∪ R₂) σ := by
              rw [Finset.insert_union]
              funext σ
              exact propext (hAvoid_insert j (T' ∪ R₂) σ)
            rw [hEq, Finset.card_insert_of_not_mem hjT', pow_succ']
            have hstep : (1 - x) * prob (Avoid (T' ∪ R₂)) ≤
                prob (fun σ => ¬ E j σ ∧ Avoid (T' ∪ R₂) σ) := by
              linarith
            have hih' := ihT hT'_sub
            calc (1 - x) * (1 - x) ^ T'.card * prob (Avoid R₂)
                = (1 - x) * ((1 - x) ^ T'.card * prob (Avoid R₂)) := by ring
              _ ≤ (1 - x) * prob (Avoid (T' ∪ R₂)) :=
                  mul_le_mul_of_nonneg_left hih' h1x_pos.le
              _ ≤ prob (fun σ => ¬ E j σ ∧ Avoid (T' ∪ R₂) σ) := hstep
        have hden : (1 - x) ^ d * prob (Avoid R₂) ≤ prob (Avoid R) := by
          have hpow_le : (1 - x) ^ d ≤ (1 - x) ^ R₁.card :=
            pow_le_pow_of_le_one h1x_pos.le (by linarith) hR₁_card
          have h1 := hden_ge R₁ (Finset.Subset.refl R₁)
          rw [hR_union] at h1
          have h2 : (1 - x) ^ d * prob (Avoid R₂) ≤ (1 - x) ^ R₁.card * prob (Avoid R₂) :=
            mul_le_mul_of_nonneg_right hpow_le (prob_nonneg _)
          linarith
        calc prob (fun σ => E i σ ∧ Avoid R σ)
            ≤ p * prob (Avoid R₂) := hnum_le
          _ ≤ (x * (1 - x) ^ d) * prob (Avoid R₂) :=
              mul_le_mul_of_nonneg_right hp_le_x (prob_nonneg _)
          _ = x * ((1 - x) ^ d * prob (Avoid R₂)) := by ring
          _ ≤ x * prob (Avoid R) := mul_le_mul_of_nonneg_left hden hx_pos.le
    obtain ⟨σ, hσ⟩ := exists_of_prob_pos hk (hMain (Finset.univ : Finset I).card Finset.univ rfl).1
    exact ⟨σ, fun i => hσ i (Finset.mem_univ i)⟩

end ErdosFaberLovasz.Impl.Thm61.Molloy64.LLL
