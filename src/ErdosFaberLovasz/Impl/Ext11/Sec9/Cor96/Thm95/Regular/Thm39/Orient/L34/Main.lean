import Mathlib
import ErdosFaberLovasz.Specs.Thm39Aux
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39OrientAux

/-!
# Lemma 3.4 (Kühn–Osthus): sparse robustly expanding approximate factor

We derive `ErdosFaberLovasz.Specs.Thm39OrientAux.Lemma34Statement` from
`Lemma32Statement` and `Lemma33Statement`, following Section 3.1 of D. Kühn and
D. Osthus, *Hamilton decompositions of regular expanders: applications*
(`arXiv:1203.0659`).

Given `α, τ, ν, ξ, ν'` with `4τ ≤ α`, `ξ ≤ 3ν²/64`, `ν' ≤ ξ²ν/1000`, we set
`η = 1/2`, `λ = ξ²/500`, `ε = ξ/250`, split `D` via Lemma 3.2 into disjoint
`D1, D2`, and apply Lemma 3.3 to `D2` with `(α/2, τ, (1-λ)ν/2, ε, ξ)` and target
degrees `n±(v) = ⌊ξ n⌋ - d±_{D1}(v)`. The union `D' = D1 ∪ G2'` is an approximate
`ξ n`-factor (regular of degree `⌊ξ n⌋`) containing the robust `(λν/2, τ)`-outexpander
`D1`, hence is a robust `(ν', τ)`-outexpander since `ν' ≤ λν/2`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L34.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Aux
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39OrientAux

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma dOut_union_of_disjoint {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    dOut (A ∪ B) v = dOut A v + dOut B v := by
  unfold dOut
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

omit [Fintype V] in
private lemma dIn_union_of_disjoint {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    dIn (A ∪ B) v = dIn A v + dIn B v := by
  unfold dIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

private lemma dOut_le_card (D : Finset (V × V)) (v : V) : dOut D v ≤ Fintype.card V := by
  unfold dOut
  have hinj : Set.InjOn Prod.snd (D.filter (fun a => a.1 = v) : Set (V × V)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    exact Prod.ext (ha.2.trans hb.2.symm) hab
  calc (D.filter (fun a => a.1 = v)).card
      = ((D.filter (fun a => a.1 = v)).image Prod.snd).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card V := Finset.card_univ

private lemma dIn_le_card (D : Finset (V × V)) (v : V) : dIn D v ≤ Fintype.card V := by
  unfold dIn
  have hinj : Set.InjOn Prod.fst (D.filter (fun a => a.2 = v) : Set (V × V)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    exact Prod.ext hab (ha.2.trans hb.2.symm)
  calc (D.filter (fun a => a.2 = v)).card
      = ((D.filter (fun a => a.2 = v)).image Prod.fst).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card V := Finset.card_univ

private lemma sum_dOut_eq_card (D : Finset (V × V)) : ∑ v : V, dOut D v = D.card := by
  unfold dOut
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private lemma sum_dIn_eq_card (D : Finset (V × V)) : ∑ v : V, dIn D v = D.card := by
  unfold dIn
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private lemma isRobustOutExpander_mono {ν₁ ν₂ τ : ℝ} {D₁ D₂ : Finset (V × V)}
    (hsub : D₁ ⊆ D₂) (hν : ν₁ ≤ ν₂) (hexp : IsRobustOutExpander ν₂ τ D₁) :
    IsRobustOutExpander ν₁ τ D₂ := by
  rcases hexp with ⟨hν₂τ, hτ1, hS⟩
  refine ⟨le_trans hν hν₂τ, hτ1, fun S hSlo hShi => ?_⟩
  have hsub_nbr : robustOutNbrs ν₂ D₁ S ⊆ robustOutNbrs ν₁ D₂ S := by
    intro x hx
    simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hin : inNbrs D₁ x ∩ S ⊆ inNbrs D₂ x ∩ S := by
      intro u hu
      simp only [inNbrs, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨hsub hu.1, hu.2⟩
    have hcard_le : ((inNbrs D₁ x ∩ S).card : ℝ) ≤ ((inNbrs D₂ x ∩ S).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hin
    have hmul_le : ν₁ * (Fintype.card V : ℝ) ≤ ν₂ * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right hν (Nat.cast_nonneg _)
    exact le_trans hmul_le (le_trans hx hcard_le)
  have hcard : ((robustOutNbrs ν₂ D₁ S).card : ℝ) ≤ ((robustOutNbrs ν₁ D₂ S).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_nbr
  have hmul : ν₁ * (Fintype.card V : ℝ) ≤ ν₂ * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right hν (Nat.cast_nonneg _)
  linarith [hS S hSlo hShi]

end Helpers

/-- Proof of Lemma 3.4 from Lemmas 3.2 and 3.3. -/
theorem lemma34 (h32 : Lemma32Statement) (h33 : Lemma33Statement) : Lemma34Statement := by
  intro α τ ν ξ ν' hα_pos hα_lt hτ_pos hτ_lt hν_pos hν_le h4τ hξ_pos hξ_le hν'_pos hν'_le
  have hν_lt1 : ν < 1 := lt_of_le_of_lt hν_le hτ_lt
  have hν2_lt1 : ν ^ 2 < 1 := by nlinarith
  have hξ_lt1 : ξ < 1 := by nlinarith
  let η : ℝ := 1 / 2
  let lam : ℝ := ξ ^ 2 / 500
  let α2 : ℝ := α / 2
  let ν2 : ℝ := (1 - lam) * ν / 2
  let ε : ℝ := ξ / 250
  have hη_pos : 0 < η := by norm_num [η]
  have hη_lt1 : η < 1 := by norm_num [η]
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hlam_le_quarter : lam ≤ 1 / 4 := by
    have hξ2 : ξ ^ 2 ≤ 1 := by nlinarith only [hξ_pos, hξ_lt1]
    change ξ ^ 2 / 500 ≤ 1 / 4
    linarith
  have hlam_lt1 : lam < 1 := by linarith
  have hα2_pos : 0 < α2 := by dsimp [α2]; linarith
  have hα2_lt1 : α2 < 1 := by dsimp [α2]; linarith
  have hν2_ge : 3 * ν / 8 ≤ ν2 := by
    have h1 : 3 / 4 ≤ 1 - lam := by linarith
    have h2 : (3 / 4) * ν ≤ (1 - lam) * ν := mul_le_mul_of_nonneg_right h1 hν_pos.le
    change 3 * ν / 8 ≤ (1 - lam) * ν / 2
    linarith
  have hν2_pos : 0 < ν2 := by linarith
  have hν2_le_τ : ν2 ≤ τ := by
    have h1 : 1 - lam ≤ 1 := by linarith
    have h2 : (1 - lam) * ν ≤ 1 * ν := mul_le_mul_of_nonneg_right h1 hν_pos.le
    change (1 - lam) * ν / 2 ≤ τ
    linarith
  have h2τ_le_α2 : 2 * τ ≤ α2 := by dsimp [α2]; linarith
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_le_half : ε ≤ 1 / 2 := by dsimp [ε]; linarith
  have h8ε_le_ν2 : 8 * ε ≤ ν2 := by
    have hν2_le_ν : ν ^ 2 ≤ ν := by nlinarith only [hν_pos, hν_lt1]
    have h8ε_le : 8 * ε ≤ 3 * ν / 8 := by
      change 8 * (ξ / 250) ≤ 3 * ν / 8
      linarith
    linarith
  have hξ_le_ν2sq : ξ ≤ ν2 ^ 2 / 3 := by
    have hsq : (3 * ν / 8) ^ 2 ≤ ν2 ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hν2_ge hν2_ge (by linarith) (by linarith)
    have h3 : (3 * ν / 8) ^ 2 / 3 = 3 * ν ^ 2 / 64 := by ring
    linarith
  obtain ⟨n1, hn1_ge, hsplit⟩ := h32 α τ ν η lam hα_pos hα_lt hτ_pos hτ_lt hν_pos hν_le
    hη_pos hη_lt1 hlam_pos hlam_lt1
  obtain ⟨n2, hn2_ge, hfactor⟩ := h33 α2 τ ν2 ε ξ hα2_pos hα2_lt1 hτ_pos hτ_lt hν2_pos hν2_le_τ
    h2τ_le_α2 hε_pos hε_le_half h8ε_le_ν2 hξ_pos hξ_le_ν2sq
  let n0 : ℕ := max (max n1 n2) (Nat.ceil (2 / lam) + 1)
  refine ⟨n0, by omega, ?_⟩
  intro n hn V _ _ hcardV D hloopless hexp hdeg
  have hn1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_ceil : 2 / lam ≤ (n : ℝ) := by
    have h1 : Nat.ceil (2 / lam) ≤ n := by
      have h2 := le_trans (le_max_right (max n1 n2) _) hn
      omega
    exact le_trans (Nat.le_ceil (2 / lam)) (by exact_mod_cast h1)
  have hlam_n : 1 ≤ (1 / 2) * lam * (n : ℝ) := by
    have hmul := (div_le_iff₀ hlam_pos).mp hn_ceil
    linarith
  obtain ⟨D1, D2, hdisj, hunion, hdOut1, hdIn1, hexp1, hexp2⟩ :=
    hsplit n hn1 hcardV D hloopless hexp hdeg
  have hD1_sub : D1 ⊆ D := by rw [← hunion]; exact Finset.subset_union_left
  have hD2_sub : D2 ⊆ D := by rw [← hunion]; exact Finset.subset_union_right
  have hloopless2 : IsLooplessDigraph D2 := fun a ha => hloopless a (hD2_sub ha)
  have hdeg2 : ∀ v : V, α2 * (n : ℝ) ≤ (dOut D2 v : ℝ) ∧ α2 * (n : ℝ) ≤ (dIn D2 v : ℝ) := by
    intro v
    have hout_eq : dOut D v = dOut D1 v + dOut D2 v := by
      rw [← hunion]; exact dOut_union_of_disjoint hdisj v
    have hin_eq : dIn D v = dIn D1 v + dIn D2 v := by
      rw [← hunion]; exact dIn_union_of_disjoint hdisj v
    have hout1_le : (dOut D1 v : ℝ) ≤ (3 / 2) * lam * (dOut D v : ℝ) := by
      have h := (abs_le.mp (hdOut1 v)).2
      dsimp [η] at h
      linarith
    have hin1_le : (dIn D1 v : ℝ) ≤ (3 / 2) * lam * (dIn D v : ℝ) := by
      have h := (abs_le.mp (hdIn1 v)).2
      dsimp [η] at h
      linarith
    have hout_r : (dOut D v : ℝ) = (dOut D1 v : ℝ) + (dOut D2 v : ℝ) := by exact_mod_cast hout_eq
    have hin_r : (dIn D v : ℝ) = (dIn D1 v : ℝ) + (dIn D2 v : ℝ) := by exact_mod_cast hin_eq
    have hdv := hdeg v
    constructor
    · have h32 : (3 / 2) * lam ≤ 1 / 2 := by linarith
      have hd0 : (0 : ℝ) ≤ (dOut D v : ℝ) := Nat.cast_nonneg _
      have hmul : (3 / 2) * lam * (dOut D v : ℝ) ≤ (1 / 2) * (dOut D v : ℝ) :=
        mul_le_mul_of_nonneg_right h32 hd0
      change (α / 2) * (n : ℝ) ≤ (dOut D2 v : ℝ)
      linarith [hdv.1]
    · have h32 : (3 / 2) * lam ≤ 1 / 2 := by linarith
      have hd0 : (0 : ℝ) ≤ (dIn D v : ℝ) := Nat.cast_nonneg _
      have hmul : (3 / 2) * lam * (dIn D v : ℝ) ≤ (1 / 2) * (dIn D v : ℝ) :=
        mul_le_mul_of_nonneg_right h32 hd0
      change (α / 2) * (n : ℝ) ≤ (dIn D2 v : ℝ)
      linarith [hdv.2]
  let s : ℕ := Nat.floor (ξ * (n : ℝ))
  have hs_le : (s : ℝ) ≤ ξ * (n : ℝ) := Nat.floor_le (by positivity)
  have hs_gt : ξ * (n : ℝ) < (s : ℝ) + 1 := Nat.lt_floor_add_one (ξ * (n : ℝ))
  have hεξ : ε * ξ = 2 * lam := by
    dsimp [ε, lam]
    ring
  have hdOut1_bound : ∀ v : V, (dOut D1 v : ℝ) + 1 ≤ ε * (ξ * (n : ℝ)) := by
    intro v
    have h := (abs_le.mp (hdOut1 v)).2
    dsimp [η] at h
    have hdv_le : (dOut D v : ℝ) ≤ (n : ℝ) := by
      rw [← hcardV]; exact_mod_cast dOut_le_card D v
    have h1 : (dOut D1 v : ℝ) ≤ (3 / 2) * lam * (n : ℝ) := by
      have hmul : (3 / 2) * lam * (dOut D v : ℝ) ≤ (3 / 2) * lam * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hdv_le (by linarith)
      linarith
    have h2 : ε * (ξ * (n : ℝ)) = 2 * lam * (n : ℝ) := by
      calc ε * (ξ * (n : ℝ)) = (ε * ξ) * (n : ℝ) := by ring
        _ = (2 * lam) * (n : ℝ) := by rw [hεξ]
        _ = 2 * lam * (n : ℝ) := by ring
    linarith
  have hdIn1_bound : ∀ v : V, (dIn D1 v : ℝ) + 1 ≤ ε * (ξ * (n : ℝ)) := by
    intro v
    have h := (abs_le.mp (hdIn1 v)).2
    dsimp [η] at h
    have hdv_le : (dIn D v : ℝ) ≤ (n : ℝ) := by
      rw [← hcardV]; exact_mod_cast dIn_le_card D v
    have h1 : (dIn D1 v : ℝ) ≤ (3 / 2) * lam * (n : ℝ) := by
      have hmul : (3 / 2) * lam * (dIn D v : ℝ) ≤ (3 / 2) * lam * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hdv_le (by linarith)
      linarith
    have h2 : ε * (ξ * (n : ℝ)) = 2 * lam * (n : ℝ) := by
      calc ε * (ξ * (n : ℝ)) = (ε * ξ) * (n : ℝ) := by ring
        _ = (2 * lam) * (n : ℝ) := by rw [hεξ]
        _ = 2 * lam * (n : ℝ) := by ring
    linarith
  have hdOut1_le_s : ∀ v : V, dOut D1 v ≤ s := by
    intro v
    have h1 := hdOut1_bound v
    have h2 : (dOut D1 v : ℝ) < (s : ℝ) := by
      have hξn_nonneg : 0 ≤ ξ * (n : ℝ) := by positivity
      have hε_mul : ε * (ξ * (n : ℝ)) ≤ (1 / 2) * (ξ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hε_le_half hξn_nonneg
      linarith
    exact_mod_cast le_of_lt h2
  have hdIn1_le_s : ∀ v : V, dIn D1 v ≤ s := by
    intro v
    have h1 := hdIn1_bound v
    have h2 : (dIn D1 v : ℝ) < (s : ℝ) := by
      have hξn_nonneg : 0 ≤ ξ * (n : ℝ) := by positivity
      have hε_mul : ε * (ξ * (n : ℝ)) ≤ (1 / 2) * (ξ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hε_le_half hξn_nonneg
      linarith
    exact_mod_cast le_of_lt h2
  let nplus : V → ℕ := fun v => s - dOut D1 v
  let nminus : V → ℕ := fun v => s - dIn D1 v
  have hnplus_bounds : ∀ v : V,
      (1 - ε) * (ξ * (n : ℝ)) ≤ (nplus v : ℝ) ∧ (nplus v : ℝ) ≤ (1 + ε) * (ξ * (n : ℝ)) := by
    intro v
    have hsub : (nplus v : ℝ) = (s : ℝ) - (dOut D1 v : ℝ) := by
      dsimp [nplus]
      rw [Nat.cast_sub (hdOut1_le_s v)]
    have h1 := hdOut1_bound v
    have hε_nonneg : 0 ≤ ε * (ξ * (n : ℝ)) := by positivity
    have hring1 : (1 - ε) * (ξ * (n : ℝ)) = ξ * (n : ℝ) - ε * (ξ * (n : ℝ)) := by ring
    have hring2 : (1 + ε) * (ξ * (n : ℝ)) = ξ * (n : ℝ) + ε * (ξ * (n : ℝ)) := by ring
    constructor
    · linarith only [hsub, hs_gt, h1, hring1]
    · have h0 : (0 : ℝ) ≤ (dOut D1 v : ℝ) := Nat.cast_nonneg _
      linarith only [hsub, hs_le, hε_nonneg, hring2, h0]
  have hnminus_bounds : ∀ v : V,
      (1 - ε) * (ξ * (n : ℝ)) ≤ (nminus v : ℝ) ∧ (nminus v : ℝ) ≤ (1 + ε) * (ξ * (n : ℝ)) := by
    intro v
    have hsub : (nminus v : ℝ) = (s : ℝ) - (dIn D1 v : ℝ) := by
      dsimp [nminus]
      rw [Nat.cast_sub (hdIn1_le_s v)]
    have h1 := hdIn1_bound v
    have hε_nonneg : 0 ≤ ε * (ξ * (n : ℝ)) := by positivity
    have hring1 : (1 - ε) * (ξ * (n : ℝ)) = ξ * (n : ℝ) - ε * (ξ * (n : ℝ)) := by ring
    have hring2 : (1 + ε) * (ξ * (n : ℝ)) = ξ * (n : ℝ) + ε * (ξ * (n : ℝ)) := by ring
    constructor
    · linarith only [hsub, hs_gt, h1, hring1]
    · have h0 : (0 : ℝ) ≤ (dIn D1 v : ℝ) := Nat.cast_nonneg _
      linarith only [hsub, hs_le, hε_nonneg, hring2, h0]
  have hsum_eq : ∑ v : V, nplus v = ∑ v : V, nminus v := by
    have h1 : (∑ v : V, nplus v) + (∑ v : V, dOut D1 v) = ∑ _v : V, s := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      dsimp [nplus]
      exact Nat.sub_add_cancel (hdOut1_le_s v)
    have h2 : (∑ v : V, nminus v) + (∑ v : V, dIn D1 v) = ∑ _v : V, s := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      dsimp [nminus]
      exact Nat.sub_add_cancel (hdIn1_le_s v)
    rw [sum_dOut_eq_card] at h1
    rw [sum_dIn_eq_card] at h2
    exact Nat.add_right_cancel (h1.trans h2.symm)
  obtain ⟨G2', hG2'_sub, hG2'_out, hG2'_in⟩ :=
    hfactor n hn2 hcardV D2 hloopless2 hexp2 hdeg2 nplus nminus
      hnplus_bounds hnminus_bounds hsum_eq
  let D' : Finset (V × V) := D1 ∪ G2'
  have hdisj' : Disjoint D1 G2' := Finset.disjoint_of_subset_right hG2'_sub hdisj
  refine ⟨D', Finset.union_subset hD1_sub (Finset.Subset.trans hG2'_sub hD2_sub), ?_, ?_⟩
  · refine ⟨s, ?_, hs_le, hs_gt⟩
    intro v
    constructor
    · rw [dOut_union_of_disjoint hdisj' v, hG2'_out v]
      dsimp [nplus]
      exact Nat.add_sub_of_le (hdOut1_le_s v)
    · rw [dIn_union_of_disjoint hdisj' v, hG2'_in v]
      dsimp [nminus]
      exact Nat.add_sub_of_le (hdIn1_le_s v)
  · have hν'_le_lam : ν' ≤ lam * ν / 2 := by
      have hring : lam * ν / 2 = ξ ^ 2 * ν / 1000 := by dsimp [lam]; ring
      linarith only [hν'_le, hring]
    exact isRobustOutExpander_mono Finset.subset_union_left hν'_le_lam hexp1

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L34.Main
