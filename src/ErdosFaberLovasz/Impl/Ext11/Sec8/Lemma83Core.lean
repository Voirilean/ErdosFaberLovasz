import Mathlib
import ErdosFaberLovasz.Specs.Thm61Tools
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Section 8: Lemma 8.3 (Leftover colouring lemma)

This file proves `ErdosFaberLovasz.Specs.Ext11Framework.Lemma83Statement` from
Kahn's list edge-colouring theorem (`Thm61Tools.KahnThm46`) and Section 7's
absorption lemma (`Ext11Framework.Sec7Bundle.lemma712`), following the proof of
Lemma 8.3 in Kang–Kelly–Kühn–Methuku–Osthus (2023), p. 31.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma83Core

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Ext11Framework

private lemma exp_sub_one_le_three_halves {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
    Real.exp u - 1 ≤ (3 / 2 : ℝ) * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by
    linarith [Real.add_one_le_exp (-u)]
  have h2 : (1 - u) * Real.exp u ≤ 1 := by
    calc
      (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : 0 ≤ u * (1 - 3 * u) := mul_nonneg hu0 (by linarith)
  nlinarith [Real.exp_pos u]

private lemma sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_mgf_sum_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℕ) (ht : 0 < t) (j : Fin t) (A : Finset ι) (w : ι → ℝ) (lam : ℝ)
    (hlam : 0 < lam) (hw0 : ∀ a ∈ A, 0 ≤ w a) (hw1 : ∀ a ∈ A, lam * w a ≤ 1 / 3) :
    (∑ ω : ι → Fin t, Real.exp (lam * ∑ a ∈ A, if ω a = j then w a else 0)) ≤
      ((t : ℝ) ^ Fintype.card ι) *
        Real.exp ((3 / 2 : ℝ) * lam * (∑ a ∈ A, w a) / (t : ℝ)) := by
  let f : ι → Fin t → ℝ := fun a i => if a ∈ A ∧ i = j then Real.exp (lam * w a) else 1
  have hrew : ∀ ω : ι → Fin t,
      Real.exp (lam * ∑ a ∈ A, if ω a = j then w a else 0) = ∏ a : ι, f a (ω a) := by
    intro ω
    rw [Finset.mul_sum, Real.exp_sum]
    have hprod : ∏ a : ι, f a (ω a) = ∏ a ∈ A, f a (ω a) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ A)
      intro a _ ha
      simp [f, ha]
    rw [hprod]
    apply Finset.prod_congr rfl
    intro a ha
    by_cases hω : ω a = j
    · simp [f, ha, hω]
    · simp [f, ha, hω]
  simp_rw [hrew]
  rw [← Fintype.prod_sum]
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  let g : ι → ℝ := fun a =>
    (t : ℝ) * Real.exp (if a ∈ A then (3 / 2 : ℝ) * lam * w a / (t : ℝ) else 0)
  have hstep : ∏ a : ι, ∑ i : Fin t, f a i ≤ ∏ a : ι, g a := by
    apply Finset.prod_le_prod
    · intro a _
      apply Finset.sum_nonneg
      intro i _
      dsimp [f]
      split_ifs
      · exact (Real.exp_pos _).le
      · norm_num
    · intro a _
      by_cases ha : a ∈ A
      · have hsum : (∑ i : Fin t, f a i) = (t : ℝ) - 1 + Real.exp (lam * w a) := by
          have hsplit : (∑ i : Fin t, f a i) =
              f a j + ∑ i ∈ Finset.univ.erase j, f a i := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          rw [hsplit]
          have hrest : (∑ i ∈ Finset.univ.erase j, f a i) = ((t : ℝ) - 1) := by
            have hconst : ∀ i ∈ Finset.univ.erase j, f a i = 1 := by
              intro i hi
              have hij : i ≠ j := (Finset.mem_erase.mp hi).1
              simp [f, hij]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub ht, Nat.cast_one]
          rw [hrest]
          simp [f, ha]
          ring
        rw [hsum]
        dsimp [g]
        rw [if_pos ha]
        have hle1 : Real.exp (lam * w a) - 1 ≤ (3 / 2 : ℝ) * (lam * w a) :=
          exp_sub_one_le_three_halves (mul_nonneg hlam.le (hw0 a ha)) (hw1 a ha)
        have hle2 : 1 + (Real.exp (lam * w a) - 1) / (t : ℝ) ≤
            1 + (3 / 2 : ℝ) * lam * w a / (t : ℝ) := by
          have hdiv := div_le_div_of_nonneg_right hle1 ht_pos.le
          have hring' : (3 / 2 : ℝ) * (lam * w a) / (t : ℝ) = (3 / 2 : ℝ) * lam * w a / (t : ℝ) := by
            ring
          linarith
        have hle3 : 1 + (3 / 2 : ℝ) * lam * w a / (t : ℝ) ≤
            Real.exp ((3 / 2 : ℝ) * lam * w a / (t : ℝ)) := by
          linarith [Real.add_one_le_exp ((3 / 2 : ℝ) * lam * w a / (t : ℝ))]
        have hmul : (t : ℝ) * (1 + (Real.exp (lam * w a) - 1) / (t : ℝ)) ≤
            (t : ℝ) * Real.exp ((3 / 2 : ℝ) * lam * w a / (t : ℝ)) :=
          mul_le_mul_of_nonneg_left (hle2.trans hle3) ht_pos.le
        have hring : (t : ℝ) * (1 + (Real.exp (lam * w a) - 1) / (t : ℝ)) =
            (t : ℝ) - 1 + Real.exp (lam * w a) := by
          field_simp [ht_pos.ne']
          ring
        linarith
      · have hsum : (∑ i : Fin t, f a i) = (t : ℝ) := by
          simp [f, ha]
        rw [hsum]
        dsimp [g]
        simp [ha]
  refine hstep.trans ?_
  dsimp [g]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  have hsum_eq : (∑ a : ι, if a ∈ A then (3 / 2 : ℝ) * lam * w a / (t : ℝ) else 0) =
      (3 / 2 : ℝ) * lam * (∑ a ∈ A, w a) / (t : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [← Finset.sum_div, mul_assoc, ← Finset.mul_sum]
  rw [hsum_eq]

private lemma card_mod_block_ge (k t : ℕ) (ht : 0 < t) (j : Fin t) :
    k / t ≤ ((Finset.range k).filter (fun c => c % t = j.val)).card := by
  let f : Fin (k / t) → ℕ := fun m => m.val * t + j.val
  have hinj : Function.Injective f := by
    intro a b hab
    have hdiv : (t * a.val + j.val) / t = (t * b.val + j.val) / t := by
      have : a.val * t + j.val = b.val * t + j.val := hab
      rw [mul_comm t a.val, mul_comm t b.val, this]
    rw [Nat.mul_add_div ht, Nat.mul_add_div ht, Nat.div_eq_of_lt j.isLt, add_zero, add_zero] at hdiv
    exact Fin.ext hdiv
  have hsub : Finset.univ.image f ⊆ (Finset.range k).filter (fun c => c % t = j.val) := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨m, _, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    dsimp [f]
    refine ⟨?_, ?_⟩
    · have hm : m.val + 1 ≤ k / t := m.isLt
      have h1 : m.val * t + j.val < (m.val + 1) * t := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_lt_add_left j.isLt _
      have h2 : (m.val + 1) * t ≤ (k / t) * t := Nat.mul_le_mul_right t hm
      have h3 : (k / t) * t ≤ k := Nat.div_mul_le_self k t
      exact lt_of_lt_of_le h1 (h2.trans h3)
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

private lemma multiGraphPart_val {V : Type} [DecidableEq V] (H : Finset (Finset V)) :
    multiGraphPart H.val = graphPart H := by
  ext e
  simp [multiGraphPart, graphPart]

private lemma multiset_add_le_of_disjoint {α : Type*} [DecidableEq α]
    {s u t : Multiset α} (hs : s ≤ t) (hu : u ≤ t) (hdisj : ∀ x, x ∈ s → x ∉ u) :
    s + u ≤ t := by
  rw [Multiset.le_iff_count] at hs hu ⊢
  intro x
  rw [Multiset.count_add]
  by_cases hx : x ∈ s
  · have hxu : Multiset.count x u = 0 := Multiset.count_eq_zero.mpr (hdisj x hx)
    rw [hxu, add_zero]
    exact hs x
  · have hxs : Multiset.count x s = 0 := Multiset.count_eq_zero.mpr hx
    rw [hxs, zero_add]
    exact hu x

private lemma exists_balanced_block_choice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k t n r : ℕ) (γ : ℝ)
    (ht_pos : 0 < t) (hγ_pos : 0 < γ) (hn_pos : (0 : ℝ) < (n : ℝ)) (hr_pos : (0 : ℝ) < (r : ℝ))
    (ht_ge4 : (4 : ℝ) / γ ≤ (t : ℝ))
    (hk_le_n : (k : ℝ) ≤ (n : ℝ))
    (hn_large : 1152 * (r : ℝ) ^ 2 / γ ^ 2 < (n : ℝ))
    (Aclass : Fin k → Finset ι)
    (w : ι → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hwr : ∀ a, w a ≤ (r : ℝ))
    (hAweight : ∀ c : Fin k, (∑ a ∈ Aclass c, w a) ≤ (n : ℝ)) :
    ∃ ω : ι → Fin t,
      ∀ c : Fin k,
        (∑ a ∈ Aclass c, if ω a = ⟨c.val % t, Nat.mod_lt _ ht_pos⟩ then w a else 0) ≤
          γ * (n : ℝ) / 2 := by
  let lam : ℝ := 1 / (3 * (r : ℝ))
  have hlam_pos : 0 < lam := by positivity
  let g : (ι → Fin t) → Fin k → ℝ := fun ω c =>
    Real.exp (lam * ∑ a ∈ Aclass c,
      if ω a = ⟨c.val % t, Nat.mod_lt _ ht_pos⟩ then w a else 0)
  by_contra hno
  push_neg at hno
  have hpt : ∀ ω : ι → Fin t,
      Real.exp (lam * (γ * (n : ℝ) / 2)) ≤ ∑ c : Fin k, g ω c := by
    intro ω
    rcases hno ω with ⟨c, hc⟩
    have h1 : Real.exp (lam * (γ * (n : ℝ) / 2)) ≤ g ω c :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc.le hlam_pos.le)
    exact h1.trans (Finset.single_le_sum (f := g ω) (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ c))
  have hsum_ω : ((t : ℝ) ^ Fintype.card ι) * Real.exp (lam * (γ * (n : ℝ) / 2)) ≤
      ∑ c : Fin k, ∑ ω : ι → Fin t, g ω c := by
    have h1 : (∑ _ω : ι → Fin t, Real.exp (lam * (γ * (n : ℝ) / 2))) ≤
        ∑ ω : ι → Fin t, ∑ c : Fin k, g ω c :=
      Finset.sum_le_sum (fun ω _ => hpt ω)
    have hcard : (Finset.univ : Finset (ι → Fin t)).card = t ^ Fintype.card ι := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hlhs : (∑ _ω : ι → Fin t, Real.exp (lam * (γ * (n : ℝ) / 2))) =
        ((t : ℝ) ^ Fintype.card ι) * Real.exp (lam * (γ * (n : ℝ) / 2)) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow]
    rw [hlhs, Finset.sum_comm] at h1
    exact h1
  have hper_c : ∀ c : Fin k,
      (∑ ω : ι → Fin t, g ω c) ≤
      ((t : ℝ) ^ Fintype.card ι) * Real.exp ((3 / 8 : ℝ) * lam * γ * (n : ℝ)) := by
    intro c
    let j : Fin t := ⟨c.val % t, Nat.mod_lt _ ht_pos⟩
    have hmgf := exp_mgf_sum_bound t ht_pos j (Aclass c) w lam hlam_pos
      (fun a _ => hw0 a)
      (fun a _ => by
        have hwa := hwr a
        dsimp [lam]
        rw [one_div, inv_mul_le_iff₀ (by positivity)]
        linarith)
    refine hmgf.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have ht_posR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
    rw [div_le_iff₀ ht_posR]
    calc
      (3 / 2 : ℝ) * lam * (∑ a ∈ Aclass c, w a)
          ≤ (3 / 2 : ℝ) * lam * (n : ℝ) :=
            mul_le_mul_of_nonneg_left (hAweight c) (by positivity)
      _ = (3 / 8 : ℝ) * lam * γ * (n : ℝ) * (4 / γ) := by
            field_simp [hγ_pos.ne']
            ring
      _ ≤ (3 / 8 : ℝ) * lam * γ * (n : ℝ) * (t : ℝ) :=
            mul_le_mul_of_nonneg_left ht_ge4 (by positivity)
  have hupper : (∑ c : Fin k, ∑ ω : ι → Fin t, g ω c) ≤
      ((t : ℝ) ^ Fintype.card ι) *
        ((k : ℝ) * Real.exp ((3 / 8 : ℝ) * lam * γ * (n : ℝ))) := by
    calc
      _ ≤ ∑ _c : Fin k, (((t : ℝ) ^ Fintype.card ι) *
            Real.exp ((3 / 8 : ℝ) * lam * γ * (n : ℝ))) :=
          Finset.sum_le_sum (fun c _ => hper_c c)
      _ = (k : ℝ) * (((t : ℝ) ^ Fintype.card ι) *
            Real.exp ((3 / 8 : ℝ) * lam * γ * (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ((t : ℝ) ^ Fintype.card ι) *
            ((k : ℝ) * Real.exp ((3 / 8 : ℝ) * lam * γ * (n : ℝ))) := by ring
  have hpow_pos : (0 : ℝ) < (t : ℝ) ^ Fintype.card ι := by positivity
  have hexp_le : Real.exp (lam * (γ * (n : ℝ) / 2)) ≤
      (k : ℝ) * Real.exp ((3 / 8 : ℝ) * lam * γ * (n : ℝ)) :=
    le_of_mul_le_mul_left (hsum_ω.trans hupper) hpow_pos
  have hgap : Real.exp ((1 / 8 : ℝ) * lam * γ * (n : ℝ)) ≤ (n : ℝ) := by
    have h1 : Real.exp ((1 / 8 : ℝ) * lam * γ * (n : ℝ)) *
        Real.exp ((3 / 8 : ℝ) * lam * γ * (n : ℝ)) =
        Real.exp (lam * (γ * (n : ℝ) / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp ((1 / 8 : ℝ) * lam * γ * (n : ℝ)) *
        Real.exp ((3 / 8 : ℝ) * lam * γ * (n : ℝ)) ≤
        (n : ℝ) * Real.exp ((3 / 8 : ℝ) * lam * γ * (n : ℝ)) := by
      rw [h1]
      exact hexp_le.trans (mul_le_mul_of_nonneg_right hk_le_n (Real.exp_pos _).le)
    exact le_of_mul_le_mul_right h2 (Real.exp_pos _)
  have hx_nonneg : 0 ≤ (1 / 8 : ℝ) * lam * γ * (n : ℝ) := by positivity
  have hsq := (sq_div_two_le_exp hx_nonneg).trans hgap
  have hcontra : (n : ℝ) < ((1 / 8 : ℝ) * lam * γ * (n : ℝ)) ^ 2 / 2 := by
    have hM2_pos : 0 < 1152 * (r : ℝ) ^ 2 / γ ^ 2 := by positivity
    have hfac : ((1 / 8 : ℝ) * lam * γ * (n : ℝ)) ^ 2 / 2 =
        (n : ℝ) * ((n : ℝ) / (1152 * (r : ℝ) ^ 2 / γ ^ 2)) := by
      dsimp [lam]
      field_simp [hr_pos.ne', hγ_pos.ne']
      ring
    rw [hfac]
    have hgt1 : 1 < (n : ℝ) / (1152 * (r : ℝ) ^ 2 / γ ^ 2) := (one_lt_div hM2_pos).mpr hn_large
    nlinarith
  linarith

/-- Proof of Section 8's Lemma 8.3 (`Lemma83Statement`) from `KahnThm46` and
`Sec7Bundle.lemma712`. -/
theorem lemma83_core
    (hkahn : KahnThm46)
    (h7 : Sec7Bundle) :
    Lemma83Statement := by
  rcases h7.lemma712 with ⟨c0, hc0_pos, hc0_le, h712⟩
  refine ⟨c0, hc0_pos, hc0_le, ?_⟩
  intro ε hε_pos hε_le ρ hρ_pos hρ_le
  rcases h712 ε hε_pos hε_le ρ hρ_pos hρ_le with ⟨γ0, hγ0_pos, hγ0_le, h712_γ⟩
  refine ⟨γ0, hγ0_pos, hγ0_le, ?_⟩
  intro γ hγ_pos hγ_le
  rcases h712_γ γ hγ_pos hγ_le with ⟨κ0, hκ0_pos, hκ0_le, h712_κ⟩
  rcases h712_κ κ0 hκ0_pos le_rfl with ⟨ξ0, hξ0_pos, hξ0_le, h712_ξ⟩
  refine ⟨ξ0, hξ0_pos, hξ0_le, 2, by norm_num, ?_⟩
  intro ξ hξ_pos hξ_le r hr2
  rcases h712_ξ ξ hξ_pos hξ_le with ⟨n0_712, hn0_712_pos, h712_n⟩
  rcases hkahn (1 / 2 : ℝ) (by norm_num) r hr2 with ⟨D0, hD0_pos, hkahn_D⟩
  -- Choose n0 large enough for Lemma 7.12, Kahn's theorem, and the MGF union bound.
  let M1 : ℝ := (20 * (max D0 100 : ℕ) : ℝ) / γ ^ 2
  let M2 : ℝ := 1152 * (r : ℝ) ^ 2 / γ ^ 2
  let n0 : ℕ := max n0_712 (max (Nat.ceil (M1 ^ 2) + 1) (Nat.ceil M2 + 1))
  refine ⟨n0, le_trans hn0_712_pos (le_max_left _ _), ?_⟩
  intro n hn V _ _ hVcard D hD_lo hD_hi H hH_lin G U k hk_lo hk_hi M hM_edm hM_small
    R hR_sub hR_disj hR_abs Hrem hHrem_sub hHrem_disjR hHrem_disjM hHrem_deg hHrem_card
    hHrem_forb S hS_sub hS_cond
  have hn_712 : n0_712 ≤ n := le_trans (le_max_left _ _) hn
  have hn_M1 : Nat.ceil (M1 ^ 2) + 1 ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_M2 : Nat.ceil M2 + 1 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (le_trans hn0_712_pos (le_max_left _ _)) hn
    exact_mod_cast (show 0 < n by omega)
  have hγ_le1 : γ ≤ 1 := hγ_le.trans hγ0_le
  -- Lower bound on D via n^(1/2) ≤ n^(2/3) ≤ D.
  have hD_ge_M1 : M1 ≤ (D : ℝ) := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := le_trans (le_trans hn0_712_pos (le_max_left _ _)) hn
      exact_mod_cast this
    have hM1_nonneg : 0 ≤ M1 := by positivity
    have hM1_sq : M1 ^ 2 ≤ (n : ℝ) := by
      have hceil : M1 ^ 2 ≤ (Nat.ceil (M1 ^ 2) : ℝ) := Nat.le_ceil _
      have hnat : (Nat.ceil (M1 ^ 2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show Nat.ceil (M1 ^ 2) ≤ n by omega)
      linarith
    have hsqrt : M1 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt hM1_nonneg hn_pos.le).mpr hM1_sq
    have hrpow : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    exact hsqrt.trans (hrpow.trans hD_lo)
  have hγ2D_ge : (20 * (max D0 100 : ℕ) : ℝ) ≤ γ ^ 2 * (D : ℝ) := by
    have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ_pos
    have := (div_le_iff₀ hγ2_pos).mp hD_ge_M1
    linarith
  -- Step 1: Partition the k colours into t = ⌈4 / γ⌉ blocks and apply KahnThm46 on each block.
  let t : ℕ := Nat.ceil (4 / γ)
  have ht_ge4 : (4 : ℝ) / γ ≤ (t : ℝ) := Nat.le_ceil (4 / γ)
  have ht_pos : 0 < t := by
    have h4 : (4 : ℝ) ≤ (t : ℝ) := by
      have : (4 : ℝ) ≤ 4 / γ := by
        rw [le_div_iff₀ hγ_pos]
        linarith
      exact this.trans ht_ge4
    exact_mod_cast (show (0 : ℝ) < (t : ℝ) by linarith)
  have ht_le : (t : ℝ) ≤ 5 / γ := by
    have hlt : (t : ℝ) < 4 / γ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ 1 / γ := by
      rw [le_div_iff₀ hγ_pos]
      linarith
    have hadd : (4 : ℝ) / γ + 1 / γ = 5 / γ := by ring
    linarith
  let D' : ℕ := Nat.ceil (γ ^ 2 * (D : ℝ) / 20)
  have hD'_lo : γ ^ 2 * (D : ℝ) / 20 ≤ (D' : ℝ) := Nat.le_ceil _
  have hD'_hi : (D' : ℝ) < γ ^ 2 * (D : ℝ) / 20 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hD'_ge_D0 : D0 ≤ D' := by
    have h1 : (D0 : ℝ) ≤ (max D0 100 : ℕ) := by exact_mod_cast le_max_left D0 100
    have h2 : (max D0 100 : ℕ) ≤ (D' : ℝ) := by linarith
    exact_mod_cast h1.trans h2
  have hHrem_lin : IsLinearHypergraph Hrem := by
    intro e f he hf hne
    exact hH_lin (hHrem_sub he) (hHrem_sub hf) hne
  have hHrem_maxdeg : maxDegree Hrem ≤ D' := by
    unfold maxDegree
    refine Finset.sup_le ?_
    intro w _
    have hw : (vertexDegree Hrem w : ℝ) ≤ (D' : ℝ) := by
      have hdeg := hHrem_deg w
      change (finsetDeg Hrem w : ℝ) ≤ (D' : ℝ)
      exact hdeg.trans hD'_lo
    exact_mod_cast hw
  let Cblock : Fin t → Finset ℕ := fun j =>
    (Finset.range k).filter (fun c => c % t = j.val)
  let badColours : {e // e ∈ Hrem} → Finset ℕ := fun e =>
    (Finset.univ.filter (fun i : Fin k => (e.1 ∩ vertsOf (M i)).Nonempty)).image Fin.val
  have hblock_col : ∀ j : Fin t,
      ∃ ψj : {e // e ∈ Hrem} → ℕ,
        (∀ e, ψj e ∈ Cblock j) ∧
        (∀ e, ψj e ∉ badColours e) ∧
        IsProperColouringGen Hrem ψj := by
    intro j
    have hCj_card : (1 + (1 / 2 : ℝ)) * (D' : ℝ) ≤ ((Cblock j).card : ℝ) := by
      have hq : ((k / t : ℕ) : ℝ) ≤ ((Cblock j).card : ℝ) := by
        exact_mod_cast card_mod_block_ge k t ht_pos j
      have hdiv : (k : ℝ) / (t : ℝ) - 1 < ((k / t : ℕ) : ℝ) := by
        have hlt : k < (k / t + 1) * t := by
          have := Nat.lt_div_mul_add ht_pos (a := k)
          rw [Nat.add_mul, one_mul]
          omega
        have hltR : (k : ℝ) < (((k / t : ℕ) : ℝ) + 1) * (t : ℝ) := by exact_mod_cast hlt
        have ht_posR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
        have := (div_lt_iff₀ ht_posR).mpr hltR
        linarith
      have hkt : γ ^ 2 * (D : ℝ) / 10 ≤ (k : ℝ) / (t : ℝ) := by
        have ht_posR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
        rw [le_div_iff₀ ht_posR]
        calc
          γ ^ 2 * (D : ℝ) / 10 * (t : ℝ)
              ≤ γ ^ 2 * (D : ℝ) / 10 * (5 / γ) :=
                mul_le_mul_of_nonneg_left ht_le (by positivity)
          _ = γ * (D : ℝ) / 2 := by field_simp [hγ_pos.ne']; ring
          _ ≤ (k : ℝ) := hk_lo
      have h100 : (100 : ℝ) ≤ γ ^ 2 * (D : ℝ) / 20 := by
        have h1 : (100 : ℝ) ≤ (max D0 100 : ℕ) := by exact_mod_cast le_max_right D0 100
        linarith
      linarith
    let forbidj : {e // e ∈ Hrem} → Finset ℕ := fun e => Cblock j ∩ badColours e
    have hforbj_sub : ∀ e, forbidj e ⊆ Cblock j := fun e => Finset.inter_subset_left
    have hforbj_card : ∀ e, ((forbidj e).card : ℝ) ≤ (1 / 2 : ℝ) * (D' : ℝ) / 2 := by
      intro e
      have h1 : (forbidj e).card ≤ (badColours e).card :=
        Finset.card_le_card Finset.inter_subset_right
      have h2 : (badColours e).card ≤
          (Finset.univ.filter (fun i : Fin k => (e.1 ∩ vertsOf (M i)).Nonempty)).card :=
        Finset.card_image_le
      have h3 : ((Finset.univ.filter (fun i : Fin k => (e.1 ∩ vertsOf (M i)).Nonempty)).card : ℝ) ≤
          γ ^ 2 * (D : ℝ) / 100 := hHrem_forb e.1 e.2
      have h12 : ((forbidj e).card : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin k => (e.1 ∩ vertsOf (M i)).Nonempty)).card : ℝ) := by
        exact_mod_cast h1.trans h2
      linarith
    rcases hkahn_D D' hD'_ge_D0 Hrem hHrem_lin hHrem_card hHrem_maxdeg
        (Cblock j) hCj_card forbidj hforbj_sub hforbj_card with ⟨ψj, hψj_in, hψj_forb, hψj_prop⟩
    refine ⟨ψj, hψj_in, ?_, hψj_prop⟩
    intro e hbad
    exact hψj_forb e (Finset.mem_inter.mpr ⟨hψj_in e, hbad⟩)
  choose ψblock hψblock_in hψblock_forb hψblock_prop using hblock_col
  -- Step 2: Randomly pick a block index ω e : Fin t for each e ∈ Hrem and use MGF union bound.
  let lam : ℝ := 1 / (3 * (r : ℝ))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hlam_pos : 0 < lam := by positivity
  let Aclass : Fin k → Finset {e // e ∈ Hrem} := fun c =>
    let j : Fin t := ⟨c.val % t, Nat.mod_lt _ ht_pos⟩
    Finset.univ.filter (fun e => ψblock j e = c.val)
  have hAclass_weight : ∀ c : Fin k, (∑ e ∈ Aclass c, (e.1.card : ℝ)) ≤ (n : ℝ) := by
    intro c
    let j : Fin t := ⟨c.val % t, Nat.mod_lt _ ht_pos⟩
    have hdisj : Set.PairwiseDisjoint (Aclass c : Set {e // e ∈ Hrem}) (fun e => e.1) := by
      intro e he f hf hne
      simp only [Finset.mem_coe, Aclass, Finset.mem_filter, Finset.mem_univ, true_and] at he hf
      dsimp [Function.onFun]
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      exact hψblock_prop j e f hne hne_int (he.trans hf.symm)
    have hnat : (∑ e ∈ Aclass c, e.1.card) ≤ n := by
      rw [← Finset.card_biUnion hdisj, ← hVcard]
      exact Finset.card_le_univ _
    exact_mod_cast hnat
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by
    calc (k : ℝ) ≤ γ * (D : ℝ) := hk_hi
      _ ≤ 1 * (n : ℝ) := mul_le_mul hγ_le1 hD_hi (Nat.cast_nonneg _) (by norm_num)
      _ = (n : ℝ) := one_mul _
  have hM2_lt : 1152 * (r : ℝ) ^ 2 / γ ^ 2 < (n : ℝ) := by
    have hceil : M2 ≤ (Nat.ceil M2 : ℝ) := Nat.le_ceil _
    have hnat : (Nat.ceil M2 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_M2
    dsimp [M2] at hceil
    linarith
  have hexists_ω : ∃ ω : {e // e ∈ Hrem} → Fin t,
      ∀ c : Fin k,
        (∑ e ∈ Aclass c, if ω e = ⟨c.val % t, Nat.mod_lt _ ht_pos⟩ then (e.1.card : ℝ) else 0) ≤
          γ * (n : ℝ) / 2 :=
    exists_balanced_block_choice k t n r γ ht_pos hγ_pos hn_pos hr_pos ht_ge4 hk_le_n hM2_lt
      Aclass (fun e => (e.1.card : ℝ)) (fun _ => Nat.cast_nonneg _)
      (fun e => by dsimp only; exact_mod_cast hHrem_card e.1 e.2) hAclass_weight
  rcases hexists_ω with ⟨ω, hω_small⟩
  -- Step 3: Form the combined colouring ψ and extended matchings M'.
  let ψ : {e // e ∈ Hrem} → ℕ := fun e => ψblock (ω e) e
  have hψ_lt : ∀ e, ψ e < k := by
    intro e
    have hmem := hψblock_in (ω e) e
    exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  have hψ_mod : ∀ e, ψ e % t = (ω e).val := by
    intro e
    exact (Finset.mem_filter.mp (hψblock_in (ω e) e)).2
  have hψ_forb : ∀ e, ψ e ∉ badColours e := fun e => hψblock_forb (ω e) e
  have hψ_prop : IsProperColouringGen Hrem ψ := by
    intro e f hne hint heq
    by_cases hωeq : ω e = ω f
    · exact hψblock_prop (ω e) e f hne hint (by simpa [ψ, hωeq] using heq)
    · apply hωeq
      apply Fin.ext
      rw [← hψ_mod e, ← hψ_mod f, heq]
  let HremPart : Fin k → Finset (Finset V) := fun i =>
    Hrem.filter (fun e => ∃ h : e ∈ Hrem, ψ ⟨e, h⟩ = i.val)
  let M' : Fin k → Finset (Finset V) := fun i => M i ∪ HremPart i
  have hHremPart_sub : ∀ i, HremPart i ⊆ Hrem := fun _ => Finset.filter_subset _ _
  have hHremPart_disjM : ∀ i, Disjoint (M i) (HremPart i) := by
    intro i
    refine Finset.disjoint_left.mpr ?_
    intro e heM heH
    have heBi : e ∈ Finset.univ.biUnion M := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, heM⟩
    exact Finset.disjoint_left.mp hHrem_disjM (hHremPart_sub i heH) heBi
  have hM'_edm : IsEdgeDisjointMatchings H.val M' := by
    refine ⟨?_, ?_⟩
    · intro i e he f hf hne
      rcases Finset.mem_union.mp he with heM | heH <;>
      rcases Finset.mem_union.mp hf with hfM | hfH
      · exact hM_edm.1 i e heM f hfM hne
      · rcases (Finset.mem_filter.mp hfH).2 with ⟨hf_mem, hψf⟩
        have hnotbad := hψ_forb ⟨f, hf_mem⟩
        have hnotinter : ¬ (f ∩ vertsOf (M i)).Nonempty := by
          intro hne'
          apply hnotbad
          rw [hψf]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩, rfl⟩
        have hf_disj : Disjoint f (vertsOf (M i)) :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnotinter)
        have he_sub : e ⊆ vertsOf (M i) := Finset.subset_biUnion_of_mem id heM
        exact (hf_disj.mono_right he_sub).symm
      · rcases (Finset.mem_filter.mp heH).2 with ⟨he_mem, hψe⟩
        have hnotbad := hψ_forb ⟨e, he_mem⟩
        have hnotinter : ¬ (e ∩ vertsOf (M i)).Nonempty := by
          intro hne'
          apply hnotbad
          rw [hψe]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩, rfl⟩
        have he_disj : Disjoint e (vertsOf (M i)) :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnotinter)
        have hf_sub : f ⊆ vertsOf (M i) := Finset.subset_biUnion_of_mem id hfM
        exact he_disj.mono_right hf_sub
      · rcases (Finset.mem_filter.mp heH).2 with ⟨he_mem, hψe⟩
        rcases (Finset.mem_filter.mp hfH).2 with ⟨hf_mem, hψf⟩
        rw [Finset.disjoint_iff_inter_eq_empty]
        by_contra hne_int
        have hne_sub : (⟨e, he_mem⟩ : {x // x ∈ Hrem}) ≠ ⟨f, hf_mem⟩ := fun h =>
          hne (congrArg Subtype.val h)
        exact hψ_prop ⟨e, he_mem⟩ ⟨f, hf_mem⟩ hne_sub hne_int (hψe.trans hψf.symm)
    · have hval : ∀ i : Fin k, (M' i).val = (M i).val + (HremPart i).val := by
        intro i
        dsimp [M']
        rw [← Finset.disjUnion_eq_union (M i) (HremPart i) (hHremPart_disjM i)]
        rfl
      simp_rw [hval, Finset.sum_add_distrib]
      have hsum_Hrem : (∑ i : Fin k, (HremPart i).val) = Hrem.val := by
        ext e
        rw [Multiset.count_sum']
        by_cases he : e ∈ Hrem
        · let i0 : Fin k := ⟨ψ ⟨e, he⟩, hψ_lt ⟨e, he⟩⟩
          have hcount_i : ∀ i : Fin k, Multiset.count e (HremPart i).val = if i = i0 then 1 else 0 := by
            intro i
            by_cases hi : i = i0
            · subst hi
              rw [if_pos rfl]
              exact (Multiset.nodup_iff_count_eq_one.mp (HremPart i0).nodup) e
                (Finset.mem_filter.mpr ⟨he, he, rfl⟩)
            · rw [if_neg hi]
              refine Multiset.count_eq_zero.mpr ?_
              intro hmem
              rcases (Finset.mem_filter.mp hmem).2 with ⟨_, hψi⟩
              exact hi (Fin.ext hψi.symm)
          simp_rw [hcount_i]
          rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i0)]
          exact ((Multiset.nodup_iff_count_eq_one.mp Hrem.nodup) e he).symm
        · have hcount0 : ∀ i : Fin k, Multiset.count e (HremPart i).val = 0 := by
            intro i
            refine Multiset.count_eq_zero.mpr ?_
            intro hmem
            exact he (hHremPart_sub i hmem)
          simp_rw [hcount0]
          rw [Finset.sum_const_zero]
          exact (Multiset.count_eq_zero.mpr he).symm
      rw [hsum_Hrem]
      apply multiset_add_le_of_disjoint hM_edm.2 (Finset.val_le_iff.mpr hHrem_sub)
      intro e heM heHrem
      rw [Multiset.mem_sum] at heM
      rcases heM with ⟨i, _, hei⟩
      have heBi : e ∈ Finset.univ.biUnion M := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hei⟩
      exact Finset.disjoint_left.mp hHrem_disjM heHrem heBi
  have hM'_small : ∀ i : Fin k, ((vertsOf (M' i)).card : ℝ) ≤ γ * (n : ℝ) := by
    intro i
    have hverts_union : vertsOf (M' i) = vertsOf (M i) ∪ vertsOf (HremPart i) := by
      ext v
      simp only [vertsOf, M', Finset.mem_biUnion, Finset.mem_union, id_eq]
      constructor
      · rintro ⟨e, he | he, hv⟩
        · exact Or.inl ⟨e, he, hv⟩
        · exact Or.inr ⟨e, he, hv⟩
      · rintro (⟨e, he, hv⟩ | ⟨e, he, hv⟩)
        · exact ⟨e, Or.inl he, hv⟩
        · exact ⟨e, Or.inr he, hv⟩
    have hcard_le : (vertsOf (M' i)).card ≤ (vertsOf (M i)).card + (vertsOf (HremPart i)).card := by
      rw [hverts_union]
      exact Finset.card_union_le _ _
    have hHrem_verts : ((vertsOf (HremPart i)).card : ℝ) ≤ γ * (n : ℝ) / 2 := by
      have h1 : (vertsOf (HremPart i)).card ≤ ∑ e ∈ HremPart i, e.card :=
        Finset.card_biUnion_le
      have h2 : (∑ e ∈ HremPart i, (e.card : ℝ)) =
          ∑ e ∈ Aclass i, if ω e = ⟨i.val % t, Nat.mod_lt _ ht_pos⟩ then (e.1.card : ℝ) else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun e he => ⟨e, hHremPart_sub i he⟩) ?_ ?_ ?_ ?_
        · intro e he
          rcases (Finset.mem_filter.mp he).2 with ⟨he_mem, hψe⟩
          have hωe : ω ⟨e, he_mem⟩ = ⟨i.val % t, Nat.mod_lt _ ht_pos⟩ := by
            apply Fin.ext
            rw [← hψ_mod ⟨e, he_mem⟩, hψe]
          simp only [Finset.mem_filter, Aclass, Finset.mem_univ, true_and]
          refine ⟨?_, hωe⟩
          simpa [ψ, hωe] using hψe
        · intro e₁ _ e₂ _ h
          exact congrArg Subtype.val h
        · intro e he
          simp only [Finset.mem_filter, Aclass, Finset.mem_univ, true_and] at he
          refine ⟨e.1, ?_, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨e.2, e.2, ?_⟩
          simpa [ψ, he.2] using he.1
        · intro e _
          rfl
      have h1R : ((vertsOf (HremPart i)).card : ℝ) ≤ ∑ e ∈ HremPart i, (e.card : ℝ) := by
        exact_mod_cast h1
      rw [h2] at h1R
      exact h1R.trans (hω_small i)
    have hcard_leR : ((vertsOf (M' i)).card : ℝ) ≤
        ((vertsOf (M i)).card : ℝ) + ((vertsOf (HremPart i)).card : ℝ) := by
      exact_mod_cast hcard_le
    linarith [hM_small i]
  -- Step 4: Apply Lemma 7.12 to M'.
  have hk_le_γn : (k : ℝ) ≤ γ * (n : ℝ) :=
    hk_hi.trans (mul_le_mul_of_nonneg_left hD_hi hγ_pos.le)
  have hM'_abs : ∀ i : Fin k,
      IsAbsorbableBySmall ρ ε γ κ0 ξ H.val (M' i) R S ∨
        (IsAbsorbableByTyp ρ ε γ κ0 ξ H.val (M' i) R S ∧ ¬ IsDifficult ε H (M' i)) := by
    intro i
    left
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · refine ⟨{Finset.univ, U}, ?_, ?_, hR_abs⟩
      · simp [multiGraphPart_val, hVcard, U, G]
      · simp
    · exact Finset.val_le_iff.mpr (Finset.union_subset
        (Finset.val_le_iff.mp ((Finset.single_le_sum (fun j _ => Multiset.zero_le _)
          (Finset.mem_univ i)).trans hM_edm.2))
        ((hHremPart_sub i).trans hHrem_sub))
    · refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact (hR_disj.symm).mono_left (Finset.subset_biUnion_of_mem M (Finset.mem_univ i))
      · exact hHrem_disjR.mono_left (hHremPart_sub i)
    · rw [hVcard]
      exact hM'_small i
  rcases h712_n n hn_712 hVcard H hH_lin R hR_sub S hS_sub hS_cond k hk_le_γn M' hM'_edm hM'_abs with
    ⟨N, hN_edm, hN_ext, hN_cov⟩
  refine ⟨N, hN_edm, ?_, ?_, hN_cov⟩
  · intro i
    refine ⟨Finset.subset_union_left.trans (hN_ext i).1, ?_⟩
    intro e he
    rw [Finset.mem_sdiff] at he
    by_cases heM' : e ∈ M' i
    · rcases Finset.mem_union.mp heM' with heM | heH
      · exact (he.2 heM).elim
      · exact Finset.mem_union_left _ (hHremPart_sub i heH)
    · exact Finset.mem_union_right _ ((hN_ext i).2 (Finset.mem_sdiff.mpr ⟨he.1, heM'⟩))
  · intro e he
    let i : Fin k := ⟨ψ ⟨e, he⟩, hψ_lt ⟨e, he⟩⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · apply (hN_ext i).1
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨he, he, rfl⟩
    · intro heM
      have heBi : e ∈ Finset.univ.biUnion M := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, heM⟩
      exact Finset.disjoint_left.mp hHrem_disjM he heBi

end ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma83Core
