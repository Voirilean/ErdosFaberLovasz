import Mathlib
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep

/-!
# Section 5.1 parameter selection (`ParamStage`)

Constructs the threshold `τ = α / 600` and, for every admissible `(τ', ν, η)`,
an explicit `S5Params` tuple satisfying `GoodS5Params α τ' ν η P` via a single
small scale parameter `s` and Bertrand's postulate for the prime `p`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Param.Main

open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep

private lemma eps12_pow24 {s : ℝ} (hs : 0 < s) : eps12 (s ^ 24) = s ^ 2 := by
  unfold eps12
  rw [← Real.rpow_natCast s 24]
  change (s ^ (24 : ℝ)) ^ ((1 : ℝ) / 12) = s ^ (2 : ℕ)
  rw [← Real.rpow_mul hs.le]
  norm_num

private lemma exists_good_prime {s β₁ : ℝ} (hs_pos : 0 < s)
    (hratio : (10 : ℝ) ≤ β₁ / (2 * s ^ 2)) :
    ∃ p : ℕ, 5 ≤ p ∧ Nat.Prime p ∧ s ^ 2 ≤ β₁ / (p : ℝ) ∧ β₁ / (p : ℝ) ≤ 4 * s ^ 2 := by
  have hs2_pos : 0 < s ^ 2 := by positivity
  let N : ℕ := Nat.floor (β₁ / (2 * s ^ 2))
  have hN_ge : 10 ≤ N := Nat.le_floor (by exact_mod_cast hratio)
  have hN_ne : N ≠ 0 := by omega
  obtain ⟨p, hp_prime, hN_lt_p, hp_le_2N⟩ := Nat.exists_prime_lt_and_le_two_mul N hN_ne
  have hp_ge5 : 5 ≤ p := by omega
  have hp_posR : (0 : ℝ) < (p : ℝ) := by positivity
  have hN_leR : (N : ℝ) ≤ β₁ / (2 * s ^ 2) := Nat.floor_le (by linarith)
  have hp_leR : (p : ℝ) ≤ β₁ / s ^ 2 := by
    have h1 : (p : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hp_le_2N
    have h2 : 2 * (β₁ / (2 * s ^ 2)) = β₁ / s ^ 2 := by field_simp; ring
    linarith only [h1, hN_leR, h2]
  have hp_geR : β₁ / (4 * s ^ 2) ≤ (p : ℝ) := by
    have hfloor : β₁ / (2 * s ^ 2) - 1 < (N : ℝ) := by
      have := Nat.lt_floor_add_one (β₁ / (2 * s ^ 2))
      linarith only [this]
    have hlt : (N : ℝ) < (p : ℝ) := by exact_mod_cast hN_lt_p
    have h1 : (1 : ℝ) ≤ β₁ / (4 * s ^ 2) := by
      have : β₁ / (4 * s ^ 2) = (β₁ / (2 * s ^ 2)) / 2 := by ring
      linarith only [hratio, this]
    have h2 : β₁ / (2 * s ^ 2) - β₁ / (4 * s ^ 2) = β₁ / (4 * s ^ 2) := by ring
    linarith only [hfloor, hlt, h1, h2]
  have hβ₁_div_p_ge : s ^ 2 ≤ β₁ / (p : ℝ) := by
    rw [le_div_iff₀ hp_posR]
    have := (le_div_iff₀ hs2_pos).mp hp_leR
    linarith only [this]
  have hβ₁_div_p_le : β₁ / (p : ℝ) ≤ 4 * s ^ 2 := by
    rw [div_le_iff₀ hp_posR]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * s ^ 2)).mp hp_geR
    linarith only [this]
  exact ⟨p, hp_ge5, hp_prime, hβ₁_div_p_ge, hβ₁_div_p_le⟩

private lemma build_good_params
    {α τ' ν η s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hτ'0 : 0 < τ') (hτ'le : τ' ≤ α / 600)
    (hν0 : 0 < ν) (hνle : ν ≤ τ')
    (hη0 : 0 < η) (hη1 : η < 1)
    (hs_pos : 0 < s)
    (hs_le_small : s ≤ 1 / 1000000000)
    (hs_le_αν : s ≤ α * ν / 1000000000) :
    ∃ P : S5Params, GoodS5Params α τ' ν η P := by
  have hs_lt1 : s < 1 := by linarith only [hs_le_small]
  have hs2_le : s ^ 2 ≤ s / 1000000000 := by
    have : s ^ 2 = s * s := by ring
    rw [this]
    have hmul := mul_le_mul_of_nonneg_left hs_le_small hs_pos.le
    linarith only [hmul]
  have hs3_le : s ^ 3 ≤ s / 1000000000 := by
    have h1 : s ^ 3 = s ^ 2 * s := by ring
    rw [h1]
    have h2 : s ^ 2 * s ≤ (s / 1000000000) * 1 :=
      mul_le_mul hs2_le hs_lt1.le hs_pos.le (by positivity)
    linarith only [h2]
  have hs24_le : s ^ 24 ≤ s := by
    have : s ^ 24 ≤ s ^ 1 := pow_le_pow_of_le_one hs_pos.le hs_lt1.le (by omega)
    simpa using this
  have hs24_pos : 0 < s ^ 24 := pow_pos hs_pos 24
  have hs2_pos : 0 < s ^ 2 := by positivity
  have hs3_pos : 0 < s ^ 3 := by positivity
  have heps12 : eps12 (s ^ 24) = s ^ 2 := eps12_pow24 hs_pos
  set β₁ : ℝ := 400 * s + 102 * s ^ 2 with hβ₁_def
  have hβ₁_pos : 0 < β₁ := by rw [hβ₁_def]; positivity
  have hratio_ge : (10 : ℝ) ≤ β₁ / (2 * s ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * s ^ 2)]
    have h1 : 10 * (2 * s ^ 2) = 20 * s ^ 2 := by ring
    linarith only [hβ₁_def, h1, hs_pos, hs2_pos]
  obtain ⟨p, hp_ge5, hp_prime, hβ₁_div_p_ge, hβ₁_div_p_le⟩ := exists_good_prime hs_pos hratio_ge
  have hp_posR : (0 : ℝ) < (p : ℝ) := by positivity
  set epsS : ℝ := 2 * Real.sqrt (β₁ / (p : ℝ)) with hepsS_def
  have hepsS_pos : 0 < epsS := by
    rw [hepsS_def]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hβ₁_pos hp_posR))
  have hepsS_le : epsS ≤ 4 * s := by
    rw [hepsS_def]
    have hsq : Real.sqrt (β₁ / (p : ℝ)) ≤ Real.sqrt ((2 * s) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
      linarith only [hβ₁_div_p_le, this]
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * s)] at hsq
    linarith only [hsq]
  set α_42 : ℝ := 1010000 * s ^ 2 with hα_42_def
  have hα_42_pos : 0 < α_42 := by rw [hα_42_def]; positivity
  have hα_42_le_s : α_42 ≤ s := by
    have := mul_le_mul_of_nonneg_left hs2_le (by norm_num : (0 : ℝ) ≤ 1010000)
    linarith only [hα_42_def, this, hs_pos]
  have hα_42_le_half : α_42 ≤ 1 / 2 := by linarith only [hα_42_le_s, hs_le_small]
  set δ : ℝ := (1 - α_42) * (101 * s ^ 2) / (4 * β₁) with hδ_def
  have hδ_pos : 0 < δ := by
    rw [hδ_def]
    have h1 : (0 : ℝ) < 1 - α_42 := by linarith only [hα_42_le_half]
    positivity
  have hδ_le : δ ≤ 1 / 10 := by
    rw [hδ_def, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * β₁)]
    have h1 : (1 - α_42) * (101 * s ^ 2) ≤ 1 * (101 * s ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hα_42_pos]) (by positivity)
    have h2 : 101 * s ^ 2 ≤ 101 * (s / 1000000000) :=
      mul_le_mul_of_nonneg_left hs2_le (by norm_num)
    have h3 : 160 * s ≤ (1 / 10 : ℝ) * (4 * β₁) := by
      linarith only [hβ₁_def, hs2_pos]
    linarith only [h1, h2, h3, hs_pos]
  have hβ₂_sub : 102 * s ^ 2 - eps12 (s ^ 24) = 101 * s ^ 2 := by
    rw [heps12]; ring
  have hα'_le : (10100 : ℝ) * s ^ 2 ≤ s := by
    have := mul_le_mul_of_nonneg_left hs2_le (by norm_num : (0 : ℝ) ≤ 10100)
    linarith only [this, hs_pos]
  have hβ₂_le : (102 : ℝ) * s ^ 2 ≤ s := by
    have := mul_le_mul_of_nonneg_left hs2_le (by norm_num : (0 : ℝ) ≤ 102)
    linarith only [this, hs_pos]
  have hdH2_le : (100 : ℝ) * s ^ 3 ≤ s := by
    have := mul_le_mul_of_nonneg_left hs3_le (by norm_num : (0 : ℝ) ≤ 100)
    linarith only [this, hs_pos]
  refine ⟨⟨p, 1 - δ, β₁, 400 * s, 102 * s ^ 2, s ^ 24, epsS, 10100 * s ^ 2, α_42,
    s ^ 3, 100 * s ^ 3, 300 * τ', ν / 4, 3 * τ'⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ValidS5Params
    refine ⟨hα0, hα1, hτ'0, by linarith only [hτ'le, hα1], hν0, hνle, hη0, hη1,
      hp_ge5, hp_prime,
      by linarith only [hδ_le], by linarith only [hδ_pos],
      hβ₁_pos, by linarith only [hβ₁_def, hβ₂_le, hs_le_small],
      by linarith only [hs_pos], by linarith only [hs_le_small],
      by positivity, by linarith only [hβ₂_le, hs_le_small],
      by linarith only [hβ₁_def],
      hs24_pos, by linarith only [hs24_le, hs_le_small],
      by rw [heps12]; linarith only [hβ₂_le, hs_pos, hs2_pos],
      by rw [heps12]; linarith only [hs2_pos],
      by rw [heps12]; exact hβ₁_div_p_ge,
      by linarith only [hβ₁_div_p_le, hs2_le, hs_pos],
      hepsS_def,
      hepsS_pos, by linarith only [hepsS_le, hs_le_small],
      by linarith only [hepsS_le],
      by rw [hβ₂_sub]; positivity,
      by rw [hβ₂_sub]; linarith only [hβ₂_le, hs_le_small, hs2_pos],
      by positivity,
      by linarith only [hα'_le, hs_le_small],
      hα_42_pos,
      hα_42_le_half,
      by rw [heps12]; linarith only [hs2_pos],
      by rw [hβ₂_sub]; linarith only [hs2_pos],
      by linarith only [hα_42_def],
      hs3_pos, by linarith only [hs3_le, hs_le_small],
      by positivity, by linarith only [hdH2_le, hs_le_small],
      by linarith only [hs3_pos],
      by linarith only [hτ'0], by linarith only [hτ'le, hα1],
      by linarith only [hν0], by linarith only [hνle, hν0], by linarith only [hτ'0]⟩
  · -- Counting compatibility
    change (1 - η) * (β₁ - s ^ 24) * (1 - (1 - δ)) ≤
      (1 / 2) * ((1 - α_42) * (102 * s ^ 2 - eps12 (s ^ 24)))
    rw [hβ₂_sub]
    have h1γ : 1 - (1 - δ) = δ := by ring
    rw [h1γ]
    have hnum_pos : 0 < (1 - α_42) * (101 * s ^ 2) := by
      have : 0 < 1 - α_42 := by linarith only [hα_42_le_half]
      positivity
    have hβ_le : β₁ - s ^ 24 ≤ β₁ := by linarith only [hs24_pos]
    have hβ_nonneg : 0 ≤ β₁ - s ^ 24 := by linarith only [hβ₁_def, hs24_le, hs2_pos, hs_pos]
    have h1 : (1 - η) * (β₁ - s ^ 24) ≤ 1 * β₁ := by
      have h1a : (1 - η) * (β₁ - s ^ 24) ≤ 1 * (β₁ - s ^ 24) :=
        mul_le_mul_of_nonneg_right (by linarith only [hη0]) hβ_nonneg
      linarith only [h1a, hβ_le]
    have h2 : (1 - η) * (β₁ - s ^ 24) * δ ≤ β₁ * δ := by
      have := mul_le_mul_of_nonneg_right h1 hδ_pos.le
      linarith only [this]
    have h3 : β₁ * δ = (1 / 4) * ((1 - α_42) * (101 * s ^ 2)) := by
      rw [hδ_def]
      field_simp [hβ₁_pos.ne']
      ring
    have h4 : (1 / 4 : ℝ) * ((1 - α_42) * (101 * s ^ 2)) ≤
        (1 / 2 : ℝ) * ((1 - α_42) * (101 * s ^ 2)) :=
      mul_le_mul_of_nonneg_right (by norm_num) hnum_pos.le
    exact le_trans h2 (h3.le.trans h4)
  · -- νR * 4 ≤ ν
    change ν / 4 * 4 ≤ ν; linarith only []
  · -- 3 * τ' ≤ τR
    change 3 * τ' ≤ 3 * τ'; exact le_rfl
  · -- αR ≤ α / 2
    change 300 * τ' ≤ α / 2; linarith only [hτ'le]
  · -- Sum bound ≤ α * ν / 1000
    change β₁ + 102 * s ^ 2 + 400 * s + s ^ 24 + epsS + 100 * s ^ 3 + s ^ 3 +
      10100 * s ^ 2 + α_42 ≤ α * ν / 1000
    linarith only [hβ₁_def, hβ₂_le, hs24_le, hepsS_le, hdH2_le, hs3_le, hα'_le, hα_42_le_s,
      hs_le_αν, hs_pos]
  · -- 1 - γ ≤ 1 / 10
    change 1 - (1 - δ) ≤ 1 / 10; linarith only [hδ_le]
  · -- β₁ ≤ 1 / 100
    change β₁ ≤ 1 / 100; linarith only [hβ₁_def, hβ₂_le, hs_le_small]

theorem param_stage : ParamStage := by
  intro α hα0 hα1
  refine ⟨α / 600, by linarith, by linarith, le_rfl, ?_⟩
  intro τ' hτ'0 hτ'le ν hν0 hνle η hη0 hη1
  exact build_good_params hα0 hα1 hτ'0 hτ'le hν0 hνle hη0 hη1
    (lt_min (by norm_num) (by positivity))
    (min_le_left _ _) (min_le_right _ _)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Param.Main
