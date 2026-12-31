import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoV3Bal

/-!
# Section 5.1 parameter selection under `GoodS5ParamsV3Bal`

Constructs `τ = α / 600` and, for every `0 < ν ≤ τ` and `0 < η < 1`, an
explicit `S5Params` tuple satisfying `GoodS5ParamsV3Bal α τ ν η P` using
elementary real arithmetic and Bertrand's postulate.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Param.Main

open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoV2
open ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalBuild
open ErdosFaberLovasz.Specs.Thm39DirKoV3Bal

private lemma eps12_pow12 {t : ℝ} (ht : 0 < t) : eps12 (t ^ 12) = t := by
  unfold eps12
  rw [← Real.rpow_natCast t 12]
  change (t ^ (12 : ℝ)) ^ ((1 : ℝ) / 12) = t
  rw [← Real.rpow_mul ht.le]
  norm_num

private lemma exists_prime_ge_real (B : ℝ) :
    ∃ p : ℕ, 5 ≤ p ∧ Nat.Prime p ∧ B ≤ (p : ℝ) := by
  let N : ℕ := max 5 (Nat.ceil B)
  have hN_ne : N ≠ 0 := by omega
  obtain ⟨p, hp_prime, hN_lt_p, _⟩ := Nat.exists_prime_lt_and_le_two_mul N hN_ne
  refine ⟨p, by omega, hp_prime, ?_⟩
  have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
  have h2 : (Nat.ceil B : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 5 (Nat.ceil B)
  have h3 : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt hN_lt_p
  linarith only [h1, h2, h3]

theorem bal_param_v3 : BalParamV3Statement := by
  intro α hα0 hα1
  set τ : ℝ := α / 600 with hτ_def
  have hτ0 : 0 < τ := by linarith only [hτ_def, hα0]
  have hτ1 : τ < 1 := by linarith only [hτ_def, hα1]
  refine ⟨τ, hτ0, hτ1, ?_⟩
  intro ν hν0 hντ η hη0 hη1
  have hν1 : ν < 1 := lt_of_le_of_lt hντ hτ1
  have hαν_pos : 0 < α * ν := mul_pos hα0 hν0
  have hαν_lt1 : α * ν < 1 := by nlinarith only [hα0, hα1, hν0, hν1]
  have hηαν_lt1 : η * α * ν < 1 := by nlinarith only [hη0, hη1, hαν_lt1, hα0, hν0]
  have hα_sq_le : α ^ 2 ≤ α := by nlinarith only [hα0, hα1]
  have hν_pow3_lt1 : ν ^ 3 < 1 := by
    have hν_sq : ν ^ 2 < 1 := by nlinarith only [hν0, hν1]
    nlinarith only [hν0, hν1, hν_sq]
  have hν_pow4_le : ν ^ 4 ≤ ν := by
    have hν_pow3_le : ν ^ 3 ≤ 1 := hν_pow3_lt1.le
    nlinarith only [hν0, hν_pow3_le]
  set dH2 : ℝ := η * α * ν / 100000 with hdH2_def
  set εH2 : ℝ := dH2 / 100 with hεH2_def
  have hdH2_0 : 0 < dH2 := by rw [hdH2_def]; positivity
  have hdH2_lt1 : dH2 < 1 / 100000 := by linarith only [hdH2_def, hηαν_lt1]
  have hbalDH2_le : η * α ^ 2 * ν ^ 2 / 1000000 ≤ dH2 := by
    rw [hdH2_def]
    have h1 : η * α ^ 2 * ν ^ 2 = (η * α * ν) * (α * ν) := by ring
    rw [h1]
    have hηαν_pos : 0 < η * α * ν := by positivity
    nlinarith only [hηαν_pos, hαν_lt1]
  set s : ℝ := η * α ^ 2 * ν ^ 4 / 1000000 with hs_def
  have hs0 : 0 < s := by rw [hs_def]; positivity
  have hs_le_dH2_ν3 : s ≤ dH2 * ν ^ 3 := by
    rw [hs_def, hdH2_def]
    have h1 : η * α * ν / 100000 * ν ^ 3 = η * α * ν ^ 4 / 100000 := by ring
    rw [h1]
    have hην4 : 0 ≤ η * ν ^ 4 := by positivity
    nlinarith only [hα_sq_le, hην4]
  have hs_le_dH2 : s ≤ dH2 := by
    have h1 : dH2 * ν ^ 3 ≤ dH2 := by nlinarith only [hdH2_0, hν_pow3_lt1]
    exact le_trans hs_le_dH2_ν3 h1
  have hs_le_η : s ≤ η / 100000 := by
    have h1 : dH2 ≤ η / 100000 := by nlinarith only [hdH2_def, hη0, hαν_lt1]
    exact le_trans hs_le_dH2 h1
  have hs_lt1 : s < 1 / 100000 := lt_of_le_of_lt hs_le_dH2 hdH2_lt1
  set α_42 : ℝ := s with hα42_def
  set α'_42 : ℝ := s / 100 with hα'42_def
  set β₁ : ℝ := s / 10000 with hβ₁_def
  set dH3 : ℝ := (η / 8) * β₁ with hdH3_def
  set β₂ : ℝ := (1 - η / 8) * β₁ with hβ₂_def
  have hβ₁0 : 0 < β₁ := by positivity
  have hβ₁_lt1 : β₁ < 1 := by linarith only [hβ₁_def, hs_lt1]
  have hdH3_0 : 0 < dH3 := by rw [hdH3_def]; positivity
  have hdH3_lt_β₁ : dH3 < β₁ := by nlinarith only [hdH3_def, hη1, hβ₁0]
  have hdH3_lt1 : dH3 < 1 := lt_trans hdH3_lt_β₁ hβ₁_lt1
  have hβ₂0 : 0 < β₂ := by nlinarith only [hβ₂_def, hη1, hβ₁0]
  have hβ₂_lt_β₁ : β₂ < β₁ := by nlinarith only [hβ₂_def, hη0, hβ₁0]
  have hβ₂_lt1 : β₂ < 1 := lt_trans hβ₂_lt_β₁ hβ₁_lt1
  have hsum_dH3_β₂ : dH3 + β₂ = β₁ := by rw [hdH3_def, hβ₂_def]; ring
  obtain ⟨p, hp5, hp_prime, hp_ge⟩ :=
    exists_prime_ge_real (max (8 / α_42) (40000 * β₁ / dH3 ^ 2))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ge_8 : 8 / α_42 ≤ (p : ℝ) := le_trans (le_max_left _ _) hp_ge
  have hp_ge_40000 : 40000 * β₁ / dH3 ^ 2 ≤ (p : ℝ) := le_trans (le_max_right _ _) hp_ge
  have h8_le : 8 ≤ α_42 * (p : ℝ) := by
    have h := (div_le_iff₀ hs0).mp hp_ge_8
    linarith only [h]
  have h40000_le : 40000 * (β₁ / (p : ℝ)) ≤ dH3 ^ 2 := by
    have h1 : 40000 * β₁ ≤ (p : ℝ) * dH3 ^ 2 := (div_le_iff₀ (sq_pos_of_pos hdH3_0)).mp hp_ge_40000
    have h2 : 40000 * (β₁ / (p : ℝ)) = (40000 * β₁) / (p : ℝ) := by ring
    rw [h2, div_le_iff₀ hp_pos]
    linarith only [h1]
  have hβ₁p_pos : 0 < β₁ / (p : ℝ) := div_pos hβ₁0 hp_pos
  have hβ₁p_le_dH3 : β₁ / (p : ℝ) ≤ dH3 := by
    have hsq : dH3 ^ 2 ≤ dH3 := by nlinarith only [hdH3_0, hdH3_lt1]
    linarith only [h40000_le, hsq, hβ₁p_pos]
  set epsS : ℝ := 2 * Real.sqrt (β₁ / (p : ℝ)) with hepsS_def
  have hepsS0 : 0 < epsS := mul_pos (by norm_num) (Real.sqrt_pos.mpr hβ₁p_pos)
  have h100_epsS : 100 * epsS ≤ dH3 := by
    have hsq : Real.sqrt (40000 * (β₁ / (p : ℝ))) ≤ Real.sqrt (dH3 ^ 2) :=
      Real.sqrt_le_sqrt h40000_le
    rw [Real.sqrt_sq hdH3_0.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 40000)] at hsq
    have h200 : Real.sqrt 40000 = 200 := by
      rw [show (40000 : ℝ) = 200 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h200] at hsq
    linarith only [hsq, hepsS_def]
  have hepsS_lt1 : epsS < 1 := by linarith only [h100_epsS, hdH3_lt1, hepsS0]
  set t : ℝ :=
    min (β₁ / (p : ℝ)) (min (dH3 / 100) (min (α_42 * β₂ / 200) (η * β₁ / 16))) with ht_def
  have ht0 : 0 < t := by
    rw [ht_def]
    exact lt_min hβ₁p_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have ht_le_β₁p : t ≤ β₁ / (p : ℝ) := min_le_left _ _
  have ht_le_dH3 : t ≤ dH3 / 100 := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht_le_αβ₂ : t ≤ α_42 * β₂ / 200 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_le_ηβ₁ : t ≤ η * β₁ / 16 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have ht_lt1 : t < 1 := by linarith only [ht_le_dH3, hdH3_lt1, hdH3_0]
  have ht_le_β₂_200 : 200 * t ≤ β₂ := by
    have h1 : 200 * t ≤ α_42 * β₂ := by linarith only [ht_le_αβ₂]
    nlinarith only [h1, hα42_def, hs_lt1, hβ₂0]
  have hβ₂_sub_ge : β₂ / 2 ≤ β₂ - t := by linarith only [ht_le_β₂_200, ht0]
  have hβ₂_sub_pos : 0 < β₂ - t := by linarith only [hβ₂_sub_ge, hβ₂0]
  have hβ₂_sub_lt1 : β₂ - t < 1 := by linarith only [hβ₂_lt1, ht0]
  have h100_t_nl : 100 * t ≤ α_42 * (β₂ - t) := by
    have h1 : 200 * t ≤ α_42 * β₂ := by linarith only [ht_le_αβ₂]
    nlinarith only [h1, hβ₂_sub_ge, hα42_def, hs0]
  have hslice_compat : (1 - η / 2) * β₁ ≤ (1 - α_42) * (β₂ - t) := by
    have h1 : (1 - 3 * η / 16) * β₁ ≤ β₂ - t := by linarith only [hβ₂_def, ht_le_ηβ₁]
    have h2 : 1 - η / 16 ≤ 1 - α_42 := by linarith only [hs_le_η, hη0]
    have hpos1 : 0 ≤ (1 - 3 * η / 16) * β₁ := by nlinarith only [hη1, hβ₁0]
    have hpos2 : 0 ≤ 1 - α_42 := by linarith only [hα42_def, hs_lt1]
    have hmul : (1 - η / 16) * ((1 - 3 * η / 16) * β₁) ≤ (1 - α_42) * (β₂ - t) :=
      mul_le_mul h2 h1 hpos1 hpos2
    have hquad : (1 - η / 2) * β₁ ≤ (1 - η / 16) * ((1 - 3 * η / 16) * β₁) := by
      nlinarith only [hη0, hβ₁0, sq_nonneg η]
    exact le_trans hquad hmul
  set epsBal : ℝ := t ^ 12 with hepsBal_def
  have hepsBal0 : 0 < epsBal := pow_pos ht0 12
  have hepsBal_le_t : epsBal ≤ t := by
    have : t ^ 12 ≤ t ^ 1 := pow_le_pow_of_le_one ht0.le ht_lt1.le (by omega)
    simpa [hepsBal_def] using this
  have heps12_eq : eps12 epsBal = t := eps12_pow12 ht0
  have h1_sub_α42_pos : 0 < 1 - α_42 := by linarith only [hα42_def, hs_lt1]
  set Δ : ℝ :=
    α'_42 * (β₂ - t) * (1 - α_42) * (η * α ^ 2 * ν ^ 2 / 1000000) *
      balNuStar ν * balTauStar τ / (10000 * (p : ℝ)) with hΔ_def
  have hΔ0 : 0 < Δ := by
    rw [hΔ_def, balNuStar, balTauStar]
    positivity
  set γ : ℝ := min dH2 (min (α'_42 * (β₂ - t) / 1000) (Δ / 1000)) with hγ_def
  have hγ0 : 0 < γ := lt_min hdH2_0 (lt_min (by positivity) (by positivity))
  have hγ_le_dH2 : γ ≤ dH2 := min_le_left _ _
  have hγ_le_red : 1000 * γ ≤ α'_42 * (β₂ - t) := by
    have h : γ ≤ α'_42 * (β₂ - t) / 1000 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    linarith only [h]
  have hγ_le_Δ : 1000 * γ ≤ Δ := by
    have h : γ ≤ Δ / 1000 :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    linarith only [h]
  have hγ_lt1 : γ < 1 := by linarith only [hγ_le_dH2, hdH2_lt1]
  have hepsBal_le_β₁ : epsBal ≤ β₁ :=
    le_trans hepsBal_le_t (le_trans ht_le_dH3 (by linarith only [hdH3_lt_β₁, hdH3_0]))
  refine ⟨⟨p, γ, β₁, dH3, β₂, epsBal, epsS, α'_42, α_42, εH2, dH2,
    300 * τ, ν / 4, 3 * τ⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- GoodS5ParamsV2Bal
    refine ⟨?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- GoodS5ParamsV2
      refine ⟨?_, ?_, h8_le⟩
      · -- ValidS5Params
        refine ⟨hα0, hα1, hτ0, hτ1, hν0, hντ, hη0, hη1,
          hp5, hp_prime,
          hγ0, hγ_lt1,
          hβ₁0, hβ₁_lt1,
          hdH3_0, hdH3_lt1,
          hβ₂0, hβ₂_lt1,
          hsum_dH3_β₂.le,
          hepsBal0, lt_of_le_of_lt hepsBal_le_t ht_lt1,
          by rw [heps12_eq]; linarith only [ht_le_dH3],
          by rw [heps12_eq]; linarith only [ht_le_β₂_200, ht0],
          by rw [heps12_eq]; exact ht_le_β₁p,
          hβ₁p_le_dH3,
          hepsS_def,
          hepsS0, hepsS_lt1, h100_epsS,
          by rw [heps12_eq]; exact hβ₂_sub_pos,
          by rw [heps12_eq]; exact hβ₂_sub_lt1,
          by positivity, by linarith only [hα'42_def, hα42_def, hs_lt1],
          hs0, by linarith only [hα42_def, hs_lt1],
          by rw [heps12_eq]; linarith only [ht_le_β₂_200, ht0],
          by rw [heps12_eq]; linarith only [hβ₂_lt_β₁, ht0, hβ₁_def, hα'42_def, hs_le_dH2],
          by linarith only [hα'42_def, hα42_def, hs_le_dH2, hs0],
          by positivity, by linarith only [hεH2_def, hdH2_lt1],
          hdH2_0, by linarith only [hdH2_lt1],
          by linarith only [hεH2_def],
          by linarith only [hτ0], by linarith only [hτ_def, hα1],
          by linarith only [hν0], by linarith only [hντ, hν0], by linarith only []⟩
      · -- 100 * eps12 epsBal ≤ α_42 * (β₂ - eps12 epsBal)
        rw [heps12_eq]; exact h100_t_nl
    · -- 4 * νR ≤ ν
      change 4 * (ν / 4) ≤ ν; linarith only []
    · -- 3 * τ ≤ τR
      change 3 * τ ≤ 3 * τ; exact le_rfl
    · -- αR ≤ α / 2
      change 300 * τ ≤ α / 2; linarith only [hτ_def]
    · -- (1 - η / 2) * β₁ ≤ (1 - α_42) * (β₂ - eps12 epsBal)
      change (1 - η / 2) * β₁ ≤ (1 - α_42) * (β₂ - eps12 epsBal)
      rw [heps12_eq]; exact hslice_compat
    · -- γ ≤ η * α * ν / 100000
      change γ ≤ η * α * ν / 100000
      linarith only [hγ_le_dH2, hdH2_def]
    · -- 1000 * γ ≤ α'_42 * (β₂ - eps12 epsBal)
      change 1000 * γ ≤ α'_42 * (β₂ - eps12 epsBal)
      rw [heps12_eq]; exact hγ_le_red
    · -- Global sum bound ≤ η * α * ν / 1000
      change β₁ + β₂ + dH3 + epsBal + epsS + dH2 + εH2 + α'_42 + α_42 ≤ η * α * ν / 1000
      linarith only [hdH2_def, hεH2_def, hs_le_dH2, hα42_def, hα'42_def, hβ₁_def,
        hdH3_lt_β₁, hβ₂_lt_β₁, hepsBal_le_β₁, h100_epsS, hs0, hdH2_0]
  · -- Tighter sum bound ≤ η * α^2 * ν^4 / 100000
    change β₁ + β₂ + dH3 + epsBal + epsS + α'_42 + α_42 ≤ η * α ^ 2 * ν ^ 4 / 100000
    linarith only [hs_def, hα42_def, hα'42_def, hβ₁_def,
      hdH3_lt_β₁, hβ₂_lt_β₁, hepsBal_le_β₁, h100_epsS, hs0]
  · -- 10000 * β₁ ≤ dH2 * ν^3
    change 10000 * β₁ ≤ dH2 * ν ^ 3
    linarith only [hβ₁_def, hs_le_dH2_ν3]
  · -- η * α^2 * ν^2 / 1000000 ≤ dH2
    exact hbalDH2_le
  · -- 1000 * γ ≤ balDeltaRed α τ ν η P
    change 1000 * γ ≤ balDeltaRed α τ ν η ⟨p, γ, β₁, dH3, β₂, epsBal, epsS, α'_42, α_42, εH2, dH2,
      300 * τ, ν / 4, 3 * τ⟩
    unfold balDeltaRed balDH2
    dsimp only
    rw [heps12_eq, min_eq_right hbalDH2_le]
    exact hγ_le_Δ

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Param.Main
