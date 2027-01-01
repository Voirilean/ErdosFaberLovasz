import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepPartV2Split
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.BalSplit.L311.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.ChernoffSplit
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.RegularFactor
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.RefineShift

/-!
# Main Assembly for `V3_BAL_PREP_PART_V2_BASE` (`RegBaseV3V2Statement`)

Assembles the pre-trimming regularity certificate `RegBaseCertV3V2` from:
1. `ChernoffSplit.exists_trim_split` (`D = D_main ⊔ H_trim`)
2. `regularity_kit_fixed` Lemma 3.3 & Lemma 3.5 (`P_reg`, `G'`, `R0`)
3. `RegularFactor.trimEqualPartition`, `exists_regular_factors_on_R0`, `split_R0_global`
   (`P_div`, `σ0_base`, `H2`, `H_bridge`, `F_base`)
4. `BalSplit.L311.Main.lemma311_true` with `t = 2` (`(D, H_trim)`) & `RefineShift`
   (`base`, `baseW`, `pPerm`, `rShift`, `wHalf`, `σ0`, `G_fac`)
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoV2
open ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalBuild
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedSplit
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedPrepSplit
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedShiftSplit
open ErdosFaberLovasz.Specs.Thm39DirKoV3Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepSplitV2
open ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepPartV2Split
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.BalSplit.L311.Main
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.ChernoffSplit
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.RegularFactor
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.RefineShift

private lemma eps12_le_of_le_pow12 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ≤ t ^ 12) :
    eps12 x ≤ t := by
  unfold eps12
  have hpow : Real.rpow t ((12 : ℕ) : ℝ) = t ^ (12 : ℕ) := Real.rpow_natCast t 12
  calc Real.rpow x ((1 : ℝ) / 12)
      ≤ Real.rpow (t ^ (12 : ℕ)) ((1 : ℝ) / 12) := Real.rpow_le_rpow hx h (by norm_num)
    _ = Real.rpow (Real.rpow t ((12 : ℕ) : ℝ)) ((1 : ℝ) / 12) := by rw [hpow]
    _ = Real.rpow t (((12 : ℕ) : ℝ) * ((1 : ℝ) / 12)) := (Real.rpow_mul ht _ _).symm
    _ = t := by norm_num

private lemma exp_gt_linear_const {c A x : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hbig : 2 * A / c ^ 2 < x) :
    A * x < Real.exp (c * x) := by
  have hcx : 0 < c * x := mul_pos hc hx
  have hexp : (c * x) ^ 2 / 2 < Real.exp (c * x) := by
    have h2 := Real.sum_le_exp_of_nonneg (le_of_lt hcx) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h2
    linarith
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have h1 : 2 * A < c ^ 2 * x := by
    have := (div_lt_iff₀ hc2).mp hbig
    linarith
  have h2 : 2 * A * x < (c ^ 2 * x) * x := mul_lt_mul_of_pos_right h1 hx
  have h3 : (c ^ 2 * x) * x = (c * x) ^ 2 := by ring
  linarith

set_option maxHeartbeats 6000000 in
/-- Main theorem for `V3_BAL_PREP_PART_V2_BASE`. -/
theorem reg_base_v3_v2 : RegBaseV3V2Statement := by
  intro α τ ν η P hP m_min
  -- Unpack GoodS5ParamsV3Bal
  rcases hP with ⟨hV2Bal, hV3_sum, hV3_β1, hV3_dH2, hV3_γ⟩
  rcases hV2Bal with ⟨hV2, hτ_α, h4νR, h3τR, hαR, hβ1_kap, hγ_small, hγ_α', hV2_sum⟩
  rcases hV2 with ⟨hValid, h100_epsBal, h8_α42p⟩
  rcases hValid with ⟨hα0, hα1, hτ0, hτ1, hν0, hντ, hη0, hη1,
    hp5, hp_prime, hγ0, hγ1, hβ₁0, hβ₁1, hdH3_0, hdH3_1, hβ₂0, hβ₂1, hβ_sum,
    hepsBal0, hepsBal1, h100_dH3, h100_β₂, hepsBal_p, hβ1p_dH3, hepsS_eq,
    hepsS0, hepsS1, h100_epsS, hβ2m0, hβ2m1, hα'0, hα'1, hα42_0, hα42_half,
    h100_β2m, h100_α', h100_α42, hεH2_0, hεH2_1, hdH2_0, hdH2_1, h100_εH2,
    hαR0, hαR1, hνR0, hνRτR, h100_τR⟩
  have hp_pos : 0 < P.p := by omega
  have hp_r : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast hp_pos
  have hp5_r : (5 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast hp5
  have h12τ : 12 * τ ≤ 1 := by linarith
  have h3τ_α : 3 * τ ≤ α / 200 := by linarith
  -- Step 1: Derived density and capacity constants
  set dH2_bal : ℝ := balDH2 α ν η P
  have hdH2_bal_eq : dH2_bal = η * α ^ 2 * ν ^ 2 / 1000000 := by
    dsimp only [dH2_bal, balDH2]
    exact min_eq_right hV3_dH2
  have hdH2_bal_pos : 0 < dH2_bal := by rw [hdH2_bal_eq]; positivity
  have hdH2_bal_le1 : dH2_bal ≤ 1 / 1000000 := by
    rw [hdH2_bal_eq]
    have hα2 : α ^ 2 ≤ 1 := by nlinarith only [hα0, hα1]
    have hν2 : ν ^ 2 ≤ 1 := by nlinarith only [hν0, hντ, hτ1]
    have hprod : η * α ^ 2 * ν ^ 2 ≤ 1 := by
      have hηα2 : η * α ^ 2 ≤ 1 := by nlinarith only [hη0, hη1, hα2, sq_nonneg α]
      have hηα2_nn : 0 ≤ η * α ^ 2 := by positivity
      nlinarith only [hηα2, hηα2_nn, hν2, sq_nonneg ν]
    linarith only [hprod]
  set d_H2_use : ℝ := 2 * dH2_bal
  have hdH2_use_pos : 0 < d_H2_use := by positivity
  have hdH2_use_le1 : d_H2_use ≤ 1 := by dsimp only [d_H2_use]; linarith only [hdH2_bal_le1]
  set d_bridge : ℝ := 4 * P.β₁
  have hdbr_pos : 0 < d_bridge := by positivity
  have hβ₁_le_tiny : P.β₁ ≤ η * α ^ 2 * ν ^ 4 / 100000 := by
    have : 0 ≤ P.β₂ + P.dH3 + P.epsBal + P.epsS + P.α'_42 + P.α_42 := by positivity
    linarith only [hV3_sum, this]
  have hdbr_le1 : d_bridge ≤ 1 := by
    have hβ1_4 : P.β₁ ≤ 1 / 4 := by
      have hα2 : α ^ 2 ≤ 1 := by nlinarith only [hα0, hα1]
      have hν4 : ν ^ 4 ≤ 1 := by
        have hν1 : ν ≤ 1 := by linarith only [hντ, hτ1]
        have hν2 : ν ^ 2 ≤ 1 := by nlinarith only [hν0, hν1]
        have hν2_nn : 0 ≤ ν ^ 2 := sq_nonneg ν
        nlinarith only [hν2, hν2_nn]
      have hprod : η * α ^ 2 * ν ^ 4 ≤ 1 := by
        have hηα2 : η * α ^ 2 ≤ 1 := by nlinarith only [hη0, hη1, hα2, sq_nonneg α]
        have hηα2_nn : 0 ≤ η * α ^ 2 := by positivity
        have hν4_nn : 0 ≤ ν ^ 4 := by positivity
        nlinarith only [hηα2, hηα2_nn, hν4, hν4_nn]
      linarith only [hβ₁_le_tiny, hprod]
    dsimp only [d_bridge]; linarith only [hβ1_4]
  set d'_35 : ℝ := 4 * dH2_bal + 2 * d_bridge
  set d_reg : ℝ := d'_35
  have hd'_pos : 0 < d'_35 := by positivity
  have hd'_le_ν : 20 * d'_35 ≤ ν := by
    dsimp only [d'_35, d_bridge]; rw [hdH2_bal_eq]
    have hα2 : α ^ 2 ≤ 1 := by nlinarith only [hα0, hα1]
    have hν1 : ν ≤ 1 := by linarith only [hντ, hτ1]
    have hν2 : ν ^ 2 ≤ 1 := by nlinarith only [hν0, hν1]
    have hν3 : ν ^ 3 ≤ 1 := by
      have hν2_nn : 0 ≤ ν ^ 2 := sq_nonneg ν
      nlinarith only [hν0, hν1, hν2, hν2_nn]
    have hprod1 : η * α ^ 2 * ν ≤ 1 := by
      have hηα2 : η * α ^ 2 ≤ 1 := by nlinarith only [hη0, hη1, hα2, sq_nonneg α]
      have hηα2_nn : 0 ≤ η * α ^ 2 := by positivity
      nlinarith only [hηα2, hηα2_nn, hν0, hν1]
    have hprod2 : η * α ^ 2 * ν ^ 3 ≤ 1 := by
      have hηα2 : η * α ^ 2 ≤ 1 := by nlinarith only [hη0, hη1, hα2, sq_nonneg α]
      have hηα2_nn : 0 ≤ η * α ^ 2 := by positivity
      have hν3_nn : 0 ≤ ν ^ 3 := by positivity
      nlinarith only [hηα2, hηα2_nn, hν3, hν3_nn]
    have hβ1_ν : P.β₁ ≤ ν / 100000 := by nlinarith only [hβ₁_le_tiny, hprod2, hν0]
    nlinarith only [hprod1, hβ1_ν, hν0]
  have hd'_le1 : d'_35 ≤ 1 := by linarith
  set c_kap : ℝ := (1 - P.α_42) * (P.β₂ - eps12 P.epsBal)
  have hc_kap_pos : 0 < c_kap := mul_pos (by linarith) hβ2m0
  have hc_kap_le_β₁ : c_kap ≤ P.β₁ := by
    have h1 : P.β₂ - eps12 P.epsBal ≤ P.β₂ := by
      have : 0 ≤ eps12 P.epsBal := Real.rpow_nonneg (le_of_lt hepsBal0) _
      linarith
    have h2 : (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) ≤ 1 * P.β₂ :=
      mul_le_mul (by linarith only [hα42_0]) h1 (le_of_lt hβ2m0) (by norm_num)
    dsimp only [c_kap]; linarith only [h2, hβ_sum, hdH3_0]
  have hbalDeltaRed_pos : 0 < balDeltaRed α τ ν η P := by
    unfold balDeltaRed balNuStar balTauStar
    have : 0 < 1 - P.α_42 := by linarith
    positivity
  set c_Dcap : ℝ := min ((P.α'_42 / 2) * (P.β₂ - eps12 P.epsBal)) (2 * balDeltaRed α τ ν η P)
  have hc_Dcap_pos : 0 < c_Dcap := lt_min (by positivity) (by positivity)
  -- Step 2: Chernoff split parameter K_trim and ε_35
  set ε_trim : ℝ := min (d_reg / 400) (min (ν ^ 2 / 800) (η * α ^ 2 * ν ^ 2 / 10000000))
  have hε_trim_pos : 0 < ε_trim := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set K_trim : ℕ := max 2 (Nat.ceil (4 / ε_trim))
  have hK_trim2 : 2 ≤ K_trim := le_max_left _ _
  have hK_trim_r : (0 : ℝ) < (K_trim : ℝ) := by exact_mod_cast (by omega : 0 < K_trim)
  have h4_div_K : 4 / (K_trim : ℝ) ≤ ε_trim := by
    have hceil : 4 / ε_trim ≤ (K_trim : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 (Nat.ceil (4 / ε_trim)))
    rw [div_le_iff₀ hK_trim_r]
    have := (div_le_iff₀ hε_trim_pos).mp hceil
    linarith
  set ε_35 : ℝ := 2 * ε_trim
  have hε35_pos : 0 < ε_35 := by positivity
  have hε35_lt1 : ε_35 < 1 := by
    have : ε_trim ≤ d_reg / 400 := min_le_left _ _
    dsimp only [ε_35, d_reg, d'_35]; linarith
  have h200_ε35 : 200 * ε_35 ≤ ν ^ 2 := by
    have : ε_trim ≤ ν ^ 2 / 800 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [ε_35]; linarith
  have h100_ε35 : 100 * ε_35 ≤ d_reg := by
    have : ε_trim ≤ d_reg / 400 := min_le_left _ _
    dsimp only [ε_35, d_reg] at this ⊢
    have h2 : 100 * (2 * ε_trim) ≤ d'_35 / 2 := by linarith only [this]
    have hhalf : d'_35 / 2 ≤ d'_35 := half_le_self (le_of_lt hd'_pos)
    exact h2.trans hhalf
  -- Step 3: c_trim, δ_markov, c_exc0, ε_slice, ε_reg, ε_ref
  set c_trim : ℝ := α / (16 * (P.p : ℝ) * (K_trim : ℝ))
  have hc_trim_pos : 0 < c_trim := by positivity
  set δ_markov : ℝ := min (1 / 2) (c_trim / 8)
  have hδm_pos : 0 < δ_markov := lt_min (by norm_num) (by positivity)
  have hδm_le_half : δ_markov ≤ 1 / 2 := min_le_left _ _
  have hδm_le1 : δ_markov ≤ 1 := by linarith
  set c_exc0 : ℝ := α * c_Dcap / (128 * (P.p : ℝ) * P.β₁)
  have hc_exc0_pos : 0 < c_exc0 := by positivity
  -- Choose ε_slice tiny enough for all slice-level inequalities
  set ε_slice : ℝ :=
    min (1 / 16)
      (min (dH2_bal / 4)
        (min (P.β₁ / 4)
          (min (P.epsBal * δ_markov / 120)
            (min (c_trim * δ_markov / 500)
              (min (c_trim * c_Dcap * δ_markov / (32000 * P.β₁))
                (min (c_exc0 * δ_markov / 1000)
                  (η * α * δ_markov / 4000)))))))
  have hε_slice_pos : 0 < ε_slice := by
    refine lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
        (lt_min (by positivity) (by positivity)))))))
  have hε_slice_le1 : ε_slice ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hε_slice_16 : ε_slice ≤ 1 / 16 := min_le_left _ _
  have hε_slice_H2 : ε_slice ≤ dH2_bal / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_slice_β1 : ε_slice ≤ P.β₁ / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_slice_epsBal : ε_slice ≤ P.epsBal * δ_markov / 120 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_slice_trim1 : ε_slice ≤ c_trim * δ_markov / 500 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hε_slice_trim3 : ε_slice ≤ c_trim * c_Dcap * δ_markov / (32000 * P.β₁) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hε_slice_exc0 : ε_slice ≤ c_exc0 * δ_markov / 1000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hε_slice_η : ε_slice ≤ η * α * δ_markov / 4000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  -- Target for eps12 (3 * ε_reg)
  set t12 : ℝ :=
    min (ε_slice / (2 * (P.p : ℝ)))
      (min (d_H2_use / 100) (min (d_bridge / 100) (P.β₁ / 100)))
  have ht12_pos : 0 < t12 :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  -- Choose ε_reg tiny enough for eps12 (3 * ε_reg) ≤ t12 and all linear ε_reg bounds
  set ε_reg : ℝ :=
    min (t12 ^ 12 / 3)
      (min (ε_trim / 2)
        (min (τ / 4)
          (min (1 / 16)
            (min (α / (32 * (K_trim : ℝ)))
              (min (c_exc0 / 64) (η * α / 512))))))
  have hεreg_pos : 0 < ε_reg :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  have hεreg_t12 : 3 * ε_reg ≤ t12 ^ 12 := by
    have : ε_reg ≤ t12 ^ 12 / 3 := min_le_left _ _
    linarith
  have hεreg_trim : ε_reg ≤ ε_trim / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεreg_τ : ε_reg ≤ τ / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεreg_16 : ε_reg ≤ 1 / 16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεreg_K : ε_reg ≤ α / (32 * (K_trim : ℝ)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hεreg_exc0 : ε_reg ≤ c_exc0 / 64 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hεreg_η : ε_reg ≤ η * α / 512 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hεreg_lt1 : ε_reg < 1 := by linarith
  have h3εreg_lt1 : 3 * ε_reg < 1 := by linarith
  have heps12_le_t12 : eps12 (3 * ε_reg) ≤ t12 :=
    eps12_le_of_le_pow12 (by positivity) (le_of_lt ht12_pos) hεreg_t12
  have heps12_slice : 2 * (P.p : ℝ) * eps12 (3 * ε_reg) ≤ ε_slice := by
    have h1 : eps12 (3 * ε_reg) ≤ ε_slice / (2 * (P.p : ℝ)) :=
      heps12_le_t12.trans (min_le_left _ _)
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (P.p : ℝ))).mp h1
    linarith
  have h100_H2 : 100 * eps12 (3 * ε_reg) ≤ d_H2_use := by
    have h1 : eps12 (3 * ε_reg) ≤ d_H2_use / 100 :=
      heps12_le_t12.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have h100_br : 100 * eps12 (3 * ε_reg) ≤ d_bridge := by
    have h1 : eps12 (3 * ε_reg) ≤ d_bridge / 100 :=
      heps12_le_t12.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have h100_β₁ : 100 * eps12 (3 * ε_reg) ≤ P.β₁ := by
    have h1 : eps12 (3 * ε_reg) ≤ P.β₁ / 100 :=
      heps12_le_t12.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  -- Choose ε_ref for Lemma 3.11 (with ε' = 1/2, d = 1, ℓ = 2 * P.p, t = 2)
  set ε_ref : ℝ :=
    min (1 / (400 * (P.p : ℝ))) (min (α / (32 * (K_trim : ℝ))) (η * α / 512))
  have hεref_pos : 0 < ε_ref := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεref_400p : ε_ref ≤ 1 / (400 * (P.p : ℝ)) := min_le_left _ _
  have hεref_K : ε_ref ≤ α / (32 * (K_trim : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hεref_η : ε_ref ≤ η * α / 512 := (min_le_right _ _).trans (min_le_right _ _)
  have hεref_lt1 : ε_ref < 1 := by
    have : 1 / (400 * (P.p : ℝ)) ≤ 1 / 400 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h2p_εref : ((2 * P.p : ℕ) : ℝ) * ε_ref ≤ 1 / 2 := by
    have h1 : (400 * (P.p : ℝ)) * ε_ref ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 400 * (P.p : ℝ))).mp hεref_400p
      linarith
    push_cast; linarith
  have h100_εref : 100 * ε_ref ≤ 1 / 2 := by
    have h1 : (400 * (P.p : ℝ)) * ε_ref ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 400 * (P.p : ℝ))).mp hεref_400p
      linarith only [this]
    nlinarith only [h1, hp5_r, hεref_pos]
  -- Step 4: Invoke prerequisite existence theorems BEFORE choosing n0
  obtain ⟨n0_trim, hn0_trim3, htrim_spec⟩ := exists_trim_split α hα0 K_trim hK_trim2
  obtain ⟨m0_311, k0_311, hm0_311_3, hk0_311_1, h311_spec⟩ :=
    lemma311_true ε_ref (1 / 2) 1 (2 * P.p) 2
      hεref_pos hεref_lt1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by omega) (by linarith) h100_εref (by linarith) h2p_εref
  obtain ⟨M0_35, hM0_35_1, h35_M⟩ :=
    regularity_kit_fixed.2.1 ε_35 d_reg d'_35 ν τ
      hε35_pos hε35_lt1 hd'_pos le_rfl (by linarith) hντ h12τ hd'_le_ν h200_ε35 h100_ε35
  obtain ⟨m0_37, hm0_37_3, h37_spec⟩ :=
    split_R0_global (d'_35 := d'_35)
      hεreg_pos h3εreg_lt1 hdH2_use_pos hdH2_use_le1 hdbr_pos hdbr_le1 hβ₁0 (le_of_lt hβ₁1)
      h100_H2 h100_br h100_β₁
  -- Choose M' large enough for all L lower bounds
  set M' : ℕ :=
    max (max (max 3 k0_311) (max M0_35 (Nat.ceil (64 / ν))))
      (max (max (Nat.ceil (64 * (P.p : ℝ) / (η * α))) (Nat.ceil (16 / c_trim)))
        (max (Nat.ceil (16 * (P.p : ℝ) / α)) (Nat.ceil (32 / (η * α)))))
  have hM'_ge1 : 1 ≤ M' := le_trans (by norm_num : 1 ≤ 3)
    (le_trans (le_max_left 3 k0_311) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hM'_M0_35 : M0_35 ≤ M' :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨M, n0_33, hn0_33_3, hM'_M, h33_spec⟩ :=
    regularity_kit_fixed.1 ε_reg hεreg_pos hεreg_lt1 M' hM'_ge1
  obtain ⟨n0_35, hn0_35_3, h35_spec⟩ := h35_M M' hM'_M0_35
  have hM_pos : 0 < M := lt_of_lt_of_le (by omega) hM'_M
  have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  -- Step 5: Choose n0 large enough for all O(1) vs Θ(n) inequalities
  -- For any L ∈ [M', M], M_base = m_div / P.p ≥ n / (2 * M * P.p) once n is large!
  set c_Mbase : ℝ := 1 / (2 * (M : ℝ) * (P.p : ℝ))
  have hc_Mbase_pos : 0 < c_Mbase := by positivity
  set R_rp_ub : ℝ := (M : ℝ) * (P.p : ℝ) / P.β₁
  have hR_rp_pos : 0 < R_rp_ub := by positivity
  set B_shalf_add : ℝ := R_rp_ub * ((M : ℝ) * (M : ℝ)) + 5
  have hB_shalf_pos : 0 < B_shalf_add := by positivity
  -- Constant lower bounds for Chernoff exponents
  set c_exp_kap : ℝ := (η / 16) ^ 2 * (c_kap * c_Mbase / 4) / 2
  have hc_exp_kap_pos : 0 < c_exp_kap := by positivity
  set c_exp_cap : ℝ := (c_Dcap * c_Mbase / 4) / 64
  have hc_exp_cap_pos : 0 < c_exp_cap := by positivity
  set C_rp_lin : ℝ := 8 * R_rp_ub
  have hC_rp_pos : 0 < C_rp_lin := by positivity
  -- Collect all natural-number lower bounds on n into n0
  set n_b1 : ℕ := max (max n0_trim n0_33) (max n0_35 3)
  set n_b2 : ℕ :=
    max (Nat.ceil (4 * (M : ℝ) * (2 * (P.p : ℝ)) / ε_reg))
      (max (Nat.ceil (2 * (M : ℝ) * ((max (max m0_311 m0_37) (max (2 * P.p * (m_min + 32)) (2 * M)) : ℕ) : ℝ)))
        (Nat.ceil (4 / (c_kap * c_Mbase))))
  set n_b3 : ℕ :=
    max (Nat.ceil (64 * (R_rp_ub + 1) / (dH2_bal * c_Mbase)))
      (max (Nat.ceil (128 * (M : ℝ) * (P.p : ℝ) / (P.α'_42 * (P.β₂ - eps12 P.epsBal) * dH2_bal * c_Mbase)))
        (Nat.ceil (16 * B_shalf_add / (P.epsBal * c_Mbase))))
  set n_b4 : ℕ :=
    max (Nat.ceil (2048 * (M : ℝ) * (P.p : ℝ) * B_shalf_add * P.β₁ / (c_trim * c_Dcap)))
      (max (Nat.ceil (64 * (M : ℝ) * (P.p : ℝ) * B_shalf_add / (min c_exc0 (min c_trim (η * α / (64 * (P.p : ℝ)))))))
        (max (Nat.ceil (32 / (c_Dcap * c_Mbase))) (Nat.ceil (16 * (M : ℝ) * (M : ℝ) / (c_Dcap * c_Mbase)))))
  set n_b5 : ℕ :=
    max (Nat.ceil (2 * C_rp_lin / c_exp_kap ^ 2) + 1)
      (max (Nat.ceil (2 * C_rp_lin / c_exp_cap ^ 2) + 1)
        (max (Nat.ceil (64 * (P.p : ℝ) / (η * α)))
          (max (Nat.ceil (64 / (c_trim))) (Nat.ceil (256 * (M : ℝ) * (P.p : ℝ) / (η * α * P.β₁))))))
  set n0 : ℕ := max (max n_b1 n_b2) (max n_b3 (max n_b4 n_b5))
  have hn0_3 : 3 ≤ n0 :=
    le_trans (le_max_right n0_35 3) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨n0, hn0_3, fun n hn V _ _ hVcard D hDloop hDexp r hr_lb hDreg => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 3 ≤ n := le_trans hn0_3 hn
    exact_mod_cast (by omega : 0 < n)
  have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [hVcard]; omega)
    obtain ⟨v0⟩ := hne
    have h1 : dOut D v0 ≤ n := by
      rw [← hVcard]
      calc (D.filter (fun e => e.1 = v0)).card
          = ((D.filter (fun e => e.1 = v0)).image Prod.snd).card := by
            rw [Finset.card_image_of_injOn]
            intro e1 h1 e2 h2 h
            exact Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) h
        _ ≤ Fintype.card V := Finset.card_le_univ _
    rw [(hDreg v0).1] at h1
    exact_mod_cast h1
  -- Extract individual n ≥ ... bounds
  have hn_trim : n0_trim ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hn
  have hn_33 : n0_33 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hn
  have hn_35 : n0_35 ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hn
  have hn_b2 : n_b2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_b3 : n_b3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_b4 : n_b4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn_b5 : n_b5 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  -- Step 6: 2-way Chernoff split D = D_main ⊔ H_trim
  obtain ⟨D_main, H_trim, hDmain_sub, hHtrim_sub, hDmain_Htrim, hDmain_union, hHtrim_degOut, hHtrim_degIn⟩ :=
    htrim_spec n hn_trim hVcard D r hr_lb hDreg
  -- Step 7: Apply Lemma 3.3 to D_main with (ε_reg, M', d_reg)
  obtain ⟨L, m_reg, P_reg, G', hM'_L, hL_M, hPreg_exc, hG'_sub_main, hG'_deg_main, hG'_noint, hG'_reg⟩ :=
    h33_spec n hn_33 hVcard D_main d_reg (le_of_lt hd'_pos) hd'_le1
  have hG'_sub_D : G' ⊆ D := hG'_sub_main.trans hDmain_sub
  have hL3 : 3 ≤ L := le_trans (le_trans (le_max_left 3 k0_311) (le_trans (le_max_left _ _) (le_max_left _ _))) hM'_L
  have hL_pos : 0 < L := by omega
  have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hL_le_M_r : (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast hL_M
  have hL_k0_311 : k0_311 ≤ L :=
    le_trans (le_trans (le_max_right 3 k0_311) (le_trans (le_max_left _ _) (le_max_left _ _))) hM'_L
  have hL_lb : (16 : ℝ) ≤ (ν / 4) * (L : ℝ) := by
    have h1 : 64 / ν ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hM'_L)
    have h2 := (div_le_iff₀ hν0).mp h1
    linarith
  -- Transfer degree & regularity properties from D_main (ε_reg) to D (ε_35)
  have hG'_deg_D : ∀ v : V,
      (dOut D v : ℝ) - (d_reg + ε_35) * (n : ℝ) < (dOut G' v : ℝ) ∧
      (dIn D v : ℝ) - (d_reg + ε_35) * (n : ℝ) < (dIn G' v : ℝ) := by
    intro v
    have hd_out : dOut D_main v + dOut H_trim v = dOut D v := by
      unfold dOut
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]
        rw [← hDmain_union, Finset.mem_union]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        exact Finset.disjoint_left.mp hDmain_Htrim (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
    have hd_in : dIn D_main v + dIn H_trim v = dIn D v := by
      unfold dIn
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]
        rw [← hDmain_union, Finset.mem_union]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        exact Finset.disjoint_left.mp hDmain_Htrim (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
    have hHout : (dOut H_trim v : ℝ) ≤ ε_trim * (n : ℝ) := by
      have h1 := (hHtrim_degOut v).2
      have h2 : 4 * (r : ℝ) / (K_trim : ℝ) ≤ 4 / (K_trim : ℝ) * (n : ℝ) := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hK_trim_r)
      have h3 : 4 / (K_trim : ℝ) * (n : ℝ) ≤ ε_trim * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h4_div_K (le_of_lt hn_pos)
      linarith
    have hHin : (dIn H_trim v : ℝ) ≤ ε_trim * (n : ℝ) := by
      have h1 := (hHtrim_degIn v).2
      have h2 : 4 * (r : ℝ) / (K_trim : ℝ) ≤ 4 / (K_trim : ℝ) * (n : ℝ) := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hK_trim_r)
      have h3 : 4 / (K_trim : ℝ) * (n : ℝ) ≤ ε_trim * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h4_div_K (le_of_lt hn_pos)
      linarith
    have hd_outr : (dOut D_main v : ℝ) + (dOut H_trim v : ℝ) = (dOut D v : ℝ) := by exact_mod_cast hd_out
    have hd_inr : (dIn D_main v : ℝ) + (dIn H_trim v : ℝ) = (dIn D v : ℝ) := by exact_mod_cast hd_in
    constructor
    · have hgm := (hG'_deg_main v).1
      have hε : (ε_reg + ε_trim) * (n : ℝ) ≤ ε_35 * (n : ℝ) := by
        dsimp only [ε_35]; nlinarith only [hεreg_trim, hεreg_pos, hn_pos]
      linarith only [hgm, hHout, hd_outr, hε]
    · have hgm := (hG'_deg_main v).2
      have hε : (ε_reg + ε_trim) * (n : ℝ) ≤ ε_35 * (n : ℝ) := by
        dsimp only [ε_35]; nlinarith only [hεreg_trim, hεreg_pos, hn_pos]
      linarith only [hgm, hHin, hd_inr, hε]
  have hPreg_exc_35 : (P_reg.exc.card : ℝ) ≤ ε_35 * (n : ℝ) := by
    have : ε_reg ≤ ε_35 := by dsimp only [ε_35]; linarith
    exact hPreg_exc.trans (mul_le_mul_of_nonneg_right this (le_of_lt hn_pos))
  have hG'_reg_35 : ∀ i j : Fin L, i ≠ j →
      IsEpsRegular ε_35 G' (P_reg.cl i) (P_reg.cl j) ∧
      (pairDensity G' (P_reg.cl i) (P_reg.cl j) = 0 ∨ d_reg ≤ pairDensity G' (P_reg.cl i) (P_reg.cl j)) := by
    intro i j hij
    exact ⟨isEpsRegular_mono (by dsimp only [ε_35]; linarith) (hG'_reg i j hij).1, (hG'_reg i j hij).2⟩
  -- Step 8: R0 properties (loopless, min deg ≥ (3α/4)L, robust (ν/4, 3τ)-outexpander)
  set R0 : Finset (Fin L × Fin L) := reducedHighGraph ε_35 d'_35 P_reg G'
  have hR0_loop : IsLooplessDigraph R0 := reducedHighGraph_loopless ε_35 d'_35 P_reg G'
  have hR0_exp : IsRobustOutExpander (ν / 4) (3 * τ) R0 :=
    h35_spec n hn_35 hVcard L m_reg P_reg G' D hM'_L hPreg_exc_35 hG'_sub_D hG'_deg_D hG'_noint hG'_reg_35 hDexp
  -- Trim P_reg to P_div with (2 * P.p) ∣ m_div
  set m_div : ℕ := (m_reg / (2 * P.p)) * (2 * P.p)
  obtain ⟨P_div, hPdiv_sub, hPdiv_exc_eq⟩ := trimEqualPartition P_reg (2 * P.p)
  have hm_div_dvd : (2 * P.p) ∣ m_div := dvd_mul_left (2 * P.p) _
  -- Lower bound on m_div and m_reg
  have hPdiv_exc_le : (P_div.exc.card : ℝ) ≤ 2 * ε_reg * (n : ℝ) := by
    have hmod : m_reg % (2 * P.p) < 2 * P.p := Nat.mod_lt _ (by omega)
    have h1 : (P_div.exc.card : ℝ) = (P_reg.exc.card : ℝ) + (L : ℝ) * ((m_reg % (2 * P.p) : ℕ) : ℝ) := by
      exact_mod_cast hPdiv_exc_eq
    have h2 : (L : ℝ) * ((m_reg % (2 * P.p) : ℕ) : ℝ) ≤ (M : ℝ) * (2 * (P.p : ℝ)) := by
      have hmr : ((m_reg % (2 * P.p) : ℕ) : ℝ) ≤ 2 * (P.p : ℝ) := by exact_mod_cast le_of_lt hmod
      exact mul_le_mul hL_le_M_r hmr (by positivity) (le_of_lt hM_r)
    have h3 : (M : ℝ) * (2 * (P.p : ℝ)) ≤ ε_reg * (n : ℝ) := by
      have hceil : 4 * (M : ℝ) * (2 * (P.p : ℝ)) / ε_reg ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) hn_b2)
      have := (div_le_iff₀ hεreg_pos).mp hceil
      linarith
    linarith
  have hLm_div_ge : (n : ℝ) / 2 ≤ (L : ℝ) * (m_div : ℝ) := by
    have hsum := equalPartition_card_sum P_div
    have hsumr : (P_div.exc.card : ℝ) + (L : ℝ) * (m_div : ℝ) = (n : ℝ) := by
      rw [← hVcard]; exact_mod_cast hsum
    have h2ε : 2 * ε_reg * (n : ℝ) ≤ (n : ℝ) / 2 := by nlinarith only [hεreg_16, hn_pos]
    linarith only [hsumr, hPdiv_exc_le, h2ε]
  have hm_div_ge_big :
      max (max m0_311 m0_37) (max (2 * P.p * (m_min + 32)) (2 * M)) ≤ m_div := by
    set B := max (max m0_311 m0_37) (max (2 * P.p * (m_min + 32)) (2 * M))
    have hceil : 2 * (M : ℝ) * (B : ℝ) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_b2)
    have h1 : (M : ℝ) * (B : ℝ) ≤ (L : ℝ) * (m_div : ℝ) := by linarith
    have h2 : (L : ℝ) * (B : ℝ) ≤ (L : ℝ) * (m_div : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hL_le_M_r (by positivity)) h1
    have h3 : (B : ℝ) ≤ (m_div : ℝ) := le_of_mul_le_mul_left h2 hL_r
    exact_mod_cast h3
  have hm_div_m0_311 : m0_311 ≤ m_div :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm_div_ge_big
  have hm_div_m0_37 : m0_37 ≤ m_div :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm_div_ge_big
  have hm_div_2p_mmin : 2 * P.p * (m_min + 32) ≤ m_div :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_div_ge_big
  have hm_div_2M : 2 * M ≤ m_div :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_div_ge_big
  have hm_div_pos : 0 < m_div := by omega
  have hm_reg_le_2div : m_reg ≤ 2 * m_div := by
    have hmod : m_reg % (2 * P.p) < 2 * P.p := Nat.mod_lt _ (by omega)
    have hdiv_add : m_div + m_reg % (2 * P.p) = m_reg := by
      dsimp only [m_div]; rw [mul_comm]; exact Nat.div_add_mod m_reg (2 * P.p)
    have h2p_le : 2 * P.p ≤ m_div :=
      le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < m_min + 32)) hm_div_2p_mmin
    omega
  have hm_reg_pos : 0 < m_reg := by
    have hle : m_div ≤ m_reg := Nat.div_mul_le_self m_reg (2 * P.p)
    omega
  have hR0_deg : ∀ u : Fin L,
      (3 * α / 4) * (L : ℝ) ≤ (dOut R0 u : ℝ) ∧
      (3 * α / 4) * (L : ℝ) ≤ (dIn R0 u : ℝ) := by
    refine reducedHighGraph_min_deg hVcard hL_pos hm_reg_pos (le_of_lt hα0) (le_of_lt hd'_pos)
      hG'_sub_D hPreg_exc_35 (fun v => ?_) hG'_deg_D hG'_noint (fun i j hij => (hG'_reg_35 i j hij).1) ?_
    · rw [(hDreg v).1, (hDreg v).2]; exact ⟨hr_lb, hr_lb⟩
    · have h1 : d_reg + d'_35 + 2 * ε_35 ≤ 9 * d'_35 := by linarith
      have h2 : 9 * d'_35 ≤ α / 4 := by
        dsimp only [d'_35, d_bridge]; rw [hdH2_bal_eq]
        have hα1' : α ≤ 1 := le_of_lt hα1
        have hν1' : ν ≤ 1 := by linarith only [hντ, hτ1]
        have hν2 : ν ^ 2 ≤ 1 := by nlinarith only [hν0, hν1']
        have hν4 : ν ^ 4 ≤ 1 := by
          have hν2_nn : 0 ≤ ν ^ 2 := sq_nonneg ν
          nlinarith only [hν2, hν2_nn]
        have hprod1 : η * α * ν ^ 2 ≤ 1 := by
          have hηα : η * α ≤ 1 := by nlinarith only [hη0, hη1, hα0, hα1']
          have hηα_nn : 0 ≤ η * α := by positivity
          nlinarith only [hηα, hηα_nn, hν2, sq_nonneg ν]
        have hprod2 : η * α * ν ^ 4 ≤ 1 := by
          have hηα : η * α ≤ 1 := by nlinarith only [hη0, hη1, hα0, hα1']
          have hηα_nn : 0 ≤ η * α := by positivity
          have hν4_nn : 0 ≤ ν ^ 4 := by positivity
          nlinarith only [hηα, hηα_nn, hν4, hν4_nn]
        have hβ1_α : P.β₁ ≤ α / 100000 := by nlinarith only [hβ₁_le_tiny, hprod2, hα0]
        nlinarith only [hprod1, hβ1_α, hα0]
      exact le_trans h1 h2
  -- Step 9: Regular r_base-factor extraction on R0 with η_cut = (η / 4) * (r / n)
  set η_cut : ℝ := (η / 4) * ((r : ℝ) / (n : ℝ))
  have hη_cut_pos : 0 < η_cut := by
    have : (0 : ℝ) < (r : ℝ) := by nlinarith only [hr_lb, hα0, hn_pos]
    positivity
  have hη_cut_ge : η * α / 4 ≤ η_cut := by
    have h1 : α ≤ (r : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hr_lb
    dsimp only [η_cut]; nlinarith only [h1, hη0]
  set r_base : ℕ := Nat.floor (((r : ℝ) / (n : ℝ) - η_cut) * (L : ℝ) / P.β₁)
  have hr_base_le : (r_base : ℝ) ≤ ((r : ℝ) / (n : ℝ) - η_cut) * (L : ℝ) / P.β₁ := by
    refine Nat.floor_le ?_
    have : (r : ℝ) / (n : ℝ) - η_cut = (1 - η / 4) * ((r : ℝ) / (n : ℝ)) := by
      dsimp only [η_cut]; ring
    rw [this]
    have : (0 : ℝ) ≤ (r : ℝ) / (n : ℝ) := by positivity
    have : 0 ≤ 1 - η / 4 := by linarith only [hη1]
    positivity
  have hr_base_ge : ((r : ℝ) / (n : ℝ) - η_cut) * (L : ℝ) / P.β₁ - 1 ≤ (r_base : ℝ) := by
    linarith [Nat.lt_floor_add_one (((r : ℝ) / (n : ℝ) - η_cut) * (L : ℝ) / P.β₁)]
  -- Verify δ_tot bounds for exists_regular_factors_on_R0
  have hδ_tot_le :
      d_reg + ε_35 + 4 * d'_35 + d_H2_use + d_bridge + P.β₁ + 5 * ε_reg ≤
      η * α ^ 2 * ν ^ 2 / 2000 := by
    have h1 : d_reg + 4 * d'_35 + d_H2_use + d_bridge + P.β₁ = 22 * dH2_bal + 45 * P.β₁ := by
      dsimp only [d_reg, d'_35, d_H2_use, d_bridge]; ring
    have h2 : ε_35 + 5 * ε_reg ≤ 5 * ε_trim := by dsimp only [ε_35]; linarith only [hεreg_trim, hεreg_pos]
    have h3 : ε_trim ≤ η * α ^ 2 * ν ^ 2 / 10000000 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h5 : P.β₁ ≤ η * α ^ 2 * ν ^ 2 / 100000 := by
      have hν2 : ν ^ 2 ≤ 1 := by nlinarith only [hν0, hντ, hτ1]
      have hle : η * α ^ 2 * ν ^ 4 ≤ η * α ^ 2 * ν ^ 2 := by
        have hnn : 0 ≤ η * α ^ 2 * ν ^ 2 := by positivity
        nlinarith only [hν2, hnn]
      linarith only [hβ₁_le_tiny, hle]
    rw [hdH2_bal_eq] at h1
    have hnn : 0 ≤ η * α ^ 2 * ν ^ 2 := by positivity
    linarith only [h1, h2, h3, h5, hnn]
  have hδ_η : (d_reg + ε_35 + 4 * d'_35 + d_H2_use + d_bridge + P.β₁ + 5 * ε_reg) * 8 ≤ η_cut * ν := by
    have hα1' : α ≤ 1 := le_of_lt hα1
    have hν1' : ν ≤ 1 := by linarith only [hντ, hτ1]
    have hle : η * α ^ 2 * ν ^ 2 ≤ η * α * ν := by
      have hαν : α * ν ≤ 1 := by nlinarith only [hα0, hα1', hν0, hν1']
      have hnn : 0 ≤ η * α * ν := by positivity
      nlinarith only [hαν, hnn]
    have hnn : 0 ≤ η * α * ν := by positivity
    have hη_cut_ν : η * α * ν / 4 ≤ η_cut * ν := by
      have h1 : (η * α / 4) * ν ≤ η_cut * ν := mul_le_mul_of_nonneg_right hη_cut_ge (le_of_lt hν0)
      have h2 : (η * α / 4) * ν = η * α * ν / 4 := by ring
      linarith only [h1, h2]
    calc (d_reg + ε_35 + 4 * d'_35 + d_H2_use + d_bridge + P.β₁ + 5 * ε_reg) * 8
        ≤ (η * α ^ 2 * ν ^ 2 / 2000) * 8 := mul_le_mul_of_nonneg_right hδ_tot_le (by norm_num)
      _ ≤ (η * α * ν / 2000) * 8 := by linarith only [hle]
      _ ≤ η * α * ν / 4 := by linarith only [hnn]
      _ ≤ η_cut * ν := hη_cut_ν
  have hδ_ν2 : d_reg + ε_35 + 4 * d'_35 + d_H2_use + d_bridge + P.β₁ + 5 * ε_reg ≤ ν ^ 2 / 4 := by
    have h1 : η * α ^ 2 ≤ 1 := by
      have hα2 : α ^ 2 ≤ 1 := by nlinarith only [hα0, hα1]
      nlinarith only [hη0, hη1, hα2, sq_nonneg α]
    have hnn : 0 ≤ ν ^ 2 := by positivity
    nlinarith only [hδ_tot_le, h1, hnn]
  have hδ_α : d_reg + ε_35 + 4 * d'_35 + d_H2_use + d_bridge + P.β₁ + 5 * ε_reg ≤ η_cut := by
    have hle : η * α ^ 2 * ν ^ 2 ≤ η * α := by
      have hαν2 : α * ν ^ 2 ≤ 1 := by
        have hν2 : ν ^ 2 ≤ 1 := by nlinarith only [hν0, hντ, hτ1]
        nlinarith only [hα0, hα1, hν2, sq_nonneg ν]
      have hnn : 0 ≤ η * α := by positivity
      nlinarith only [hαν2, hnn]
    have hnn : 0 ≤ η * α := by positivity
    calc d_reg + ε_35 + 4 * d'_35 + d_H2_use + d_bridge + P.β₁ + 5 * ε_reg
        ≤ η * α ^ 2 * ν ^ 2 / 2000 := hδ_tot_le
      _ ≤ η * α / 2000 := by linarith only [hle]
      _ ≤ η * α / 4 := by linarith only [hnn]
      _ ≤ η_cut := hη_cut_ge
  have hδ_α2 : d_reg + ε_35 + 4 * d'_35 + d_H2_use + d_bridge + P.β₁ + 5 * ε_reg ≤ α / 4 := by
    have hle : η * α ^ 2 * ν ^ 2 ≤ α := by
      have hprod : η * α * ν ^ 2 ≤ 1 := by
        have hν2 : ν ^ 2 ≤ 1 := by nlinarith only [hν0, hντ, hτ1]
        have hηα : η * α ≤ 1 := by nlinarith only [hη0, hη1, hα0, hα1]
        have hηα_nn : 0 ≤ η * α := by positivity
        nlinarith only [hηα, hηα_nn, hν2, sq_nonneg ν]
      nlinarith only [hprod, hα0]
    linarith only [hδ_tot_le, hle, hα0]
  obtain ⟨σ0_base, hσ0_base, hR0_dens⟩ :=
    exists_regular_factors_on_R0 hVcard hL_pos hm_div_pos hm_reg_le_2div
      hα0 hτ0 hν0 hντ h3τ_α hη_cut_pos hβ₁0 (le_of_lt hβ₁1)
      (le_of_lt hd'_pos) (by positivity : 0 ≤ d_reg) (le_of_lt hε35_pos) (le_of_lt hεreg_pos)
      (le_of_lt hdH2_use_pos) (le_of_lt hdbr_pos)
      hPdiv_sub hPdiv_exc_le (by linarith) (by linarith)
      hDloop hDexp hr_lb hDreg hG'_sub_D hG'_deg_D hG'_noint
      (fun i j hij => (hG'_reg_35 i j hij).1)
      hδ_η hδ_ν2 hδ_α hδ_α2 hr_base_le
  -- Step 10: Split each (u, v) ∈ R0 via Lemma 3.7 (h37_spec)
  have hR0_reg_div : ∀ e ∈ R0, IsEpsRegular (2 * ε_reg) G' (P_div.cl e.1) (P_div.cl e.2) := by
    intro e he
    have hne : e.1 ≠ e.2 := hR0_loop e he
    have hreg := (hG'_reg e.1 e.2 hne).1
    have hcard_half : ∀ i : Fin L, ((P_reg.cl i).card : ℝ) / 2 ≤ ((P_div.cl i).card : ℝ) := by
      intro i
      rw [cl_card P_reg i, cl_card P_div i]
      have : (m_reg : ℝ) ≤ 2 * (m_div : ℝ) := by exact_mod_cast hm_reg_le_2div
      linarith
    exact (isEpsRegular_trim (le_of_lt hεreg_pos) (by linarith) hreg
      (hPdiv_sub e.1) (hPdiv_sub e.2) (hcard_half e.1) (hcard_half e.2)).2
  have hR0_dens_37 : ∀ e ∈ R0,
      d_H2_use + d_bridge +
        ((Finset.univ.filter (fun t : Fin r_base => σ0_base t e.1 = e.2)).card : ℝ) * P.β₁ ≤
      pairDensity G' (P_div.cl e.1) (P_div.cl e.2) - ε_reg := by
    intro e he
    have hne : e.1 ≠ e.2 := hR0_loop e he
    have hreg := (hG'_reg e.1 e.2 hne).1
    have hcard_half : ∀ i : Fin L, ((P_reg.cl i).card : ℝ) / 2 ≤ ((P_div.cl i).card : ℝ) := by
      intro i
      rw [cl_card P_reg i, cl_card P_div i]
      have : (m_reg : ℝ) ≤ 2 * (m_div : ℝ) := by exact_mod_cast hm_reg_le_2div
      linarith
    have hdens_diff := (isEpsRegular_trim (le_of_lt hεreg_pos) (by linarith) hreg
      (hPdiv_sub e.1) (hPdiv_sub e.2) (hcard_half e.1) (hcard_half e.2)).1
    have hd'_le : d'_35 ≤ pairDensity G' (P_reg.cl e.1) (P_reg.cl e.2) := by
      have hmem : e ∈ reducedHighGraph ε_35 d'_35 P_reg G' := he
      simp only [reducedHighGraph, Finset.mem_filter] at hmem
      exact hmem.2.2.2
    have h2ε_le : 2 * ε_reg ≤ d'_35 / 2 := by
      have h1 : ε_trim ≤ d'_35 / 400 := min_le_left _ _
      calc 2 * ε_reg ≤ ε_trim := by linarith only [hεreg_trim]
        _ ≤ d'_35 / 400 := h1
        _ ≤ d'_35 / 2 := div_le_div_of_nonneg_left (le_of_lt hd'_pos) (by norm_num) (by norm_num)
    have hnonneg : 0 ≤ (pairDensity G' (P_div.cl e.1) (P_div.cl e.2) - ε_reg - d_H2_use - d_bridge) / P.β₁ := by
      refine div_nonneg ?_ (le_of_lt hβ₁0)
      have hdiff : pairDensity G' (P_reg.cl e.1) (P_reg.cl e.2) - ε_reg ≤
          pairDensity G' (P_div.cl e.1) (P_div.cl e.2) := by
        linarith [(abs_le.mp hdens_diff).1]
      have hhalf : d_H2_use + d_bridge = d'_35 / 2 := by
        dsimp only [d'_35, d_H2_use]; ring
      have hrew : pairDensity G' (P_div.cl e.1) (P_div.cl e.2) - ε_reg - d_H2_use - d_bridge =
          pairDensity G' (P_div.cl e.1) (P_div.cl e.2) - ε_reg - (d_H2_use + d_bridge) := by ring
      have hhalf2 : d'_35 - d'_35 / 2 = d'_35 / 2 := by ring
      rw [hrew, hhalf]
      have hstep1 : d'_35 - 2 * ε_reg ≤ pairDensity G' (P_div.cl e.1) (P_div.cl e.2) - ε_reg := by
        calc d'_35 - 2 * ε_reg
            = (d'_35 - ε_reg) - ε_reg := by ring
          _ ≤ (pairDensity G' (P_reg.cl e.1) (P_reg.cl e.2) - ε_reg) - ε_reg :=
              sub_le_sub_right (sub_le_sub_right hd'_le ε_reg) ε_reg
          _ ≤ pairDensity G' (P_div.cl e.1) (P_div.cl e.2) - ε_reg :=
              sub_le_sub_right hdiff ε_reg
      have hstep2 : 0 ≤ d'_35 - 2 * ε_reg - d'_35 / 2 := by
        rw [sub_right_comm, hhalf2]; exact sub_nonneg.mpr h2ε_le
      exact hstep2.trans (sub_le_sub_right hstep1 (d'_35 / 2))
    have hcard_le_nat := hR0_dens e.1 e.2
    have he' : (e.1, e.2) ∈ reducedHighGraph ε_35 d'_35 P_reg G' := he
    simp only [he', ↓reduceIte] at hcard_le_nat
    have hcard_le_r : ((Finset.univ.filter (fun t : Fin r_base => σ0_base t e.1 = e.2)).card : ℝ) ≤
        (pairDensity G' (P_div.cl e.1) (P_div.cl e.2) - ε_reg - d_H2_use - d_bridge) / P.β₁ :=
      le_trans (by exact_mod_cast hcard_le_nat) (Nat.floor_le hnonneg)
    have hmul := (le_div_iff₀ hβ₁0).mp hcard_le_r
    linarith only [hmul]
  obtain ⟨H2, H_bridge, F_base, hH2_sub_G', hHbr_sub_G', hF_sub_G',
    hH2_Hbr, hF_H2, hF_Hbr, hF_disj, hH2_reg_div, hHbr_reg_div, hF_reg_div, _⟩ :=
    h37_spec hm_div_m0_37 P_div G' R0 σ0_base hR0_loop hR0_reg_div hσ0_base hR0_dens_37
  -- Step 11: Apply Lemma 3.11 (t = 2, Gs = ![D, H_trim], ℓ = 2 * P.p)
  let Gs : Fin 2 → Finset (V × V) := ![D, H_trim]
  have hV_le_2Lm : Fintype.card V ≤ 2 * L * m_div := by
    rw [hVcard]
    have h1 : (n : ℝ) ≤ 2 * ((L : ℝ) * (m_div : ℝ)) := by linarith only [hLm_div_ge]
    have h2 : (n : ℝ) ≤ ((2 * L * m_div : ℕ) : ℝ) := by push_cast; linarith only [h1]
    exact_mod_cast h2
  obtain ⟨P', hunif, _⟩ :=
    h311_spec L m_div hL_k0_311 hm_div_m0_311 (by omega) hm_div_dvd hV_le_2Lm P_div Gs
  obtain ⟨base, baseW, hbase_disj, hbase_card, hbaseW_sub, hbaseW_disj, hbaseW_card,
    hbase_sub_div, hbase_uncov, hbaseW_out, hbaseW_in⟩ :=
    extract_baseW_from_refinement hVcard (by omega) hm_div_dvd hεref_pos hεref_lt1 P_div Gs P' hunif
  set m_half : ℕ := m_div / (2 * P.p)
  set M_base : ℕ := 2 * m_half
  have hM_even : 2 ∣ M_base := dvd_mul_right 2 m_half
  have hM_half : M_base / 2 = m_half := Nat.mul_div_right m_half (by norm_num)
  have hM_base_eq : M_base * P.p = m_div := by
    dsimp only [M_base, m_half]
    have := Nat.mul_div_cancel' hm_div_dvd
    linarith only [this]
  have hM_base_r : (M_base : ℝ) = (m_div : ℝ) / (P.p : ℝ) := by
    have : (M_base : ℝ) * (P.p : ℝ) = (m_div : ℝ) := by exact_mod_cast hM_base_eq
    rw [eq_div_iff (ne_of_gt hp_r)]; exact this
  have hLm_div_le_n_nat : L * m_div ≤ n := by
    have hsum := equalPartition_card_sum P_div
    rw [hVcard] at hsum; dsimp only [m_div]; omega
  have hLm_div_le_n : (L : ℝ) * (m_div : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLm_div_le_n_nat
  have hLP_Mbase_le_n : (L : ℝ) * (P.p : ℝ) * (M_base : ℝ) ≤ (n : ℝ) := by
    have hEq : (L : ℝ) * (P.p : ℝ) * (M_base : ℝ) = (L : ℝ) * (m_div : ℝ) := by
      rw [hM_base_r]; field_simp [ne_of_gt hp_r]; ring
    rw [hEq]; exact hLm_div_le_n
  have hM_base_lb : c_Mbase * (n : ℝ) ≤ (M_base : ℝ) := by
    rw [hM_base_r]
    have h1 : (n : ℝ) / (2 * (M : ℝ)) ≤ (m_div : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have : (L : ℝ) * (m_div : ℝ) ≤ (M : ℝ) * (m_div : ℝ) :=
        mul_le_mul_of_nonneg_right hL_le_M_r (by positivity)
      linarith only [this, hLm_div_ge]
    have h2 : (n : ℝ) / (2 * (M : ℝ)) / (P.p : ℝ) ≤ (m_div : ℝ) / (P.p : ℝ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hp_r)
    have hEq : c_Mbase * (n : ℝ) = (n : ℝ) / (2 * (M : ℝ)) / (P.p : ℝ) := by
      dsimp only [c_Mbase]; ring
    linarith only [h2, hEq]
  have hM_base_pos : (0 : ℝ) < (M_base : ℝ) := lt_of_lt_of_le (mul_pos hc_Mbase_pos hn_pos) hM_base_lb
  -- Transfer (eps12 (3 * ε_reg), d)-regularity on P_div to (ε_slice, d)-regularity on base
  have hsub_reg : ∀ {d : ℝ} {H : Finset (V × V)} {c1 c2 : Fin L} (a1 a2 : Fin P.p),
      IsEpsDRegular (eps12 (3 * ε_reg)) d H (P_div.cl c1) (P_div.cl c2) →
      IsEpsDRegular ε_slice d H
        (base (finProdFinEquiv (c1, a1))) (base (finProdFinEquiv (c2, a2))) := by
    intro d H c1 c2 a1 a2 hreg
    have h2ε : 2 * eps12 (3 * ε_reg) ≤ ε_slice := by
      have hle : 2 * eps12 (3 * ε_reg) ≤ 2 * (P.p : ℝ) * eps12 (3 * ε_reg) := by
        have hnn : 0 ≤ eps12 (3 * ε_reg) := Real.rpow_nonneg (by positivity) _
        nlinarith only [hp5_r, hnn]
      linarith only [hle, heps12_slice]
    have hsz : ∀ (c : Fin L) (a : Fin P.p),
        eps12 (3 * ε_reg) * ((P_div.cl c).card : ℝ) ≤ ε_slice * ((base (finProdFinEquiv (c, a))).card : ℝ) := by
      intro c a
      rw [cl_card P_div c, hbase_card, hM_base_r]
      have h1 : eps12 (3 * ε_reg) * (m_div : ℝ) ≤ (ε_slice / (2 * (P.p : ℝ))) * (m_div : ℝ) := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (P.p : ℝ))).mpr (by linarith only [heps12_slice] : eps12 (3 * ε_reg) * (2 * (P.p : ℝ)) ≤ ε_slice)
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have h2 : (ε_slice / (2 * (P.p : ℝ))) * (m_div : ℝ) ≤ ε_slice * ((m_div : ℝ) / (P.p : ℝ)) := by
        have : ε_slice * ((m_div : ℝ) / (P.p : ℝ)) = 2 * ((ε_slice / (2 * (P.p : ℝ))) * (m_div : ℝ)) := by
          field_simp [ne_of_gt hp_r]; ring
        have hnn : 0 ≤ (ε_slice / (2 * (P.p : ℝ))) * (m_div : ℝ) := by positivity
        linarith only [this, hnn]
      linarith only [h1, h2]
    have hsz1 : ∀ (c : Fin L) (a : Fin P.p),
        eps12 (3 * ε_reg) * ((P_div.cl c).card : ℝ) ≤ ((base (finProdFinEquiv (c, a))).card : ℝ) := by
      intro c a
      have h1 := hsz c a
      have h2 : ε_slice * ((base (finProdFinEquiv (c, a))).card : ℝ) ≤ ((base (finProdFinEquiv (c, a))).card : ℝ) := by
        have hnn : (0 : ℝ) ≤ ((base (finProdFinEquiv (c, a))).card : ℝ) := by positivity
        nlinarith only [hε_slice_le1, hnn]
      linarith only [h1, h2]
    exact isEpsDRegular_subcluster h2ε (hbase_sub_div c1 a1) (hbase_sub_div c2 a2)
      (hsz1 c1 a1) (hsz1 c2 a2) (hsz c1 a1) (hsz c2 a2) hreg
  -- Step 12: Prime-shift extraction of rp = r_base * (P.p - 1) slices G_fac
  set rp : ℕ := r_base * (P.p - 1)
  obtain ⟨pPerm, rShift, wHalf, σ0, G_fac, hσ0, hGfac_sub, hGfac_disj,
    hGfac_H2, hGfac_Hbr, hGfac_Htr, hGfac_reg, hcnt_out_bounds, hcnt_in_bounds⟩ :=
    prime_shift_slices hp_prime hp5 hbase_disj hσ0_base
      (fun t => (hF_sub_G' t).trans hG'_sub_D) hF_disj hF_H2 hF_Hbr
      (fun t => Disjoint.mono_left ((hF_sub_G' t).trans hG'_sub_main) hDmain_Htrim)
      (fun t c a1 a2 => hsub_reg a1 a2 (hF_reg_div t c))
  have hr_base_pos : 0 < r_base := by
    have h1 : 1 ≤ ((r : ℝ) / (n : ℝ) - η_cut) * (L : ℝ) / P.β₁ := by
      have h2 : (r : ℝ) / (n : ℝ) - η_cut = (1 - η / 4) * ((r : ℝ) / (n : ℝ)) := by
        dsimp only [η_cut]; ring
      rw [h2]
      have h3 : α / 2 ≤ (1 - η / 4) * ((r : ℝ) / (n : ℝ)) := by
        have hαrn : α ≤ (r : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hr_lb
        nlinarith only [hαrn, hα0, hη1]
      have h4 : 16 * (P.p : ℝ) / α ≤ (L : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM'_L)
      have h5 : 16 * (P.p : ℝ) ≤ α * (L : ℝ) := by
        have := (div_le_iff₀ hα0).mp h4; linarith only [this]
      rw [le_div_iff₀ hβ₁0]
      nlinarith only [h3, h5, hp5_r, hβ₁1, hL_r]
    exact Nat.floor_pos.mpr h1
  have hrp_pos : 0 < rp := Nat.mul_pos hr_base_pos (by omega)
  have hrp_ub : (rp : ℝ) ≤ R_rp_ub := by
    have h1 : (r_base : ℝ) ≤ (L : ℝ) / P.β₁ := by
      have hle1 : (r : ℝ) / (n : ℝ) - η_cut ≤ 1 := by
        have : (r : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hr_le_n
        linarith only [this, hη_cut_pos]
      exact hr_base_le.trans (div_le_div_of_nonneg_right (by nlinarith only [hle1, hL_r]) (le_of_lt hβ₁0))
    have h2 : ((P.p - 1 : ℕ) : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast Nat.sub_le P.p 1
    dsimp only [rp, R_rp_ub]
    push_cast
    calc (r_base : ℝ) * ((P.p - 1 : ℕ) : ℝ)
        ≤ ((L : ℝ) / P.β₁) * (P.p : ℝ) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ ((M : ℝ) / P.β₁) * (P.p : ℝ) := by
          gcongr
      _ = (M : ℝ) * (P.p : ℝ) / P.β₁ := by ring
  -- Step 13: Define s_half, kap, D_cap, d_trim, d_full, dMinRem
  set s_half : ℕ :=
    Nat.ceil ((8 * ε_slice / δ_markov + 6 * ε_slice) * (M_base : ℝ) + ((rp * (L * L) : ℕ) : ℝ) + 4)
  have hs_half_lb :
      (8 * ε_slice / δ_markov + 6 * ε_slice) * (M_base : ℝ) + ((rp * (L * L) : ℕ) : ℝ) + 4 ≤ (s_half : ℝ) :=
    Nat.le_ceil _
  have hs_half_pos : 1 ≤ s_half := by
    have : (1 : ℝ) ≤ (s_half : ℝ) := by
      have : 0 ≤ (8 * ε_slice / δ_markov + 6 * ε_slice) * (M_base : ℝ) + ((rp * (L * L) : ℕ) : ℝ) := by positivity
      linarith only [hs_half_lb, this]
    exact_mod_cast this
  have hs_half_ub : (s_half : ℝ) ≤ (14 * ε_slice / δ_markov) * (M_base : ℝ) + B_shalf_add := by
    have h1 : (s_half : ℝ) <
        ((8 * ε_slice / δ_markov + 6 * ε_slice) * (M_base : ℝ) + ((rp * (L * L) : ℕ) : ℝ) + 4) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : 6 * ε_slice ≤ 6 * ε_slice / δ_markov := by
      rw [le_div_iff₀ hδm_pos]; nlinarith only [hδm_le1, hε_slice_pos]
    have h3 : ((rp * (L * L) : ℕ) : ℝ) ≤ R_rp_ub * ((M : ℝ) * (M : ℝ)) := by
      push_cast
      have hLL : (L : ℝ) * (L : ℝ) ≤ (M : ℝ) * (M : ℝ) := mul_le_mul hL_le_M_r hL_le_M_r (by positivity) (by positivity)
      exact mul_le_mul hrp_ub hLL (by positivity) (by positivity)
    have h4 : (8 * ε_slice / δ_markov + 6 * ε_slice) * (M_base : ℝ) ≤
        (14 * ε_slice / δ_markov) * (M_base : ℝ) := by
      have : 8 * ε_slice / δ_markov + 6 * ε_slice ≤ 14 * ε_slice / δ_markov := by
        have : 8 * ε_slice / δ_markov + 6 * ε_slice / δ_markov = 14 * ε_slice / δ_markov := by ring
        linarith only [h2, this]
      exact mul_le_mul_of_nonneg_right this (le_of_lt hM_base_pos)
    dsimp only [B_shalf_add]
    linarith only [h1, h3, h4]
  -- Superregularity budget: 2 * ε_slice + 4 * s_half / M_base ≤ P.epsBal
  have hsuper_eps : 2 * ε_slice + 4 * (s_half : ℝ) / (M_base : ℝ) ≤ P.epsBal := by
    have h1 : 4 * (s_half : ℝ) / (M_base : ℝ) ≤
        56 * ε_slice / δ_markov + 4 * B_shalf_add / (M_base : ℝ) := by
      rw [div_le_iff₀ hM_base_pos]
      have hEq : (56 * ε_slice / δ_markov + 4 * B_shalf_add / (M_base : ℝ)) * (M_base : ℝ) =
          4 * ((14 * ε_slice / δ_markov) * (M_base : ℝ) + B_shalf_add) := by
        field_simp [ne_of_gt hM_base_pos]; ring
      linarith only [hs_half_ub, hEq]
    have h2 : 2 * ε_slice + 56 * ε_slice / δ_markov ≤ P.epsBal / 2 := by
      have h2a : 2 * ε_slice ≤ 2 * ε_slice / δ_markov := by rw [le_div_iff₀ hδm_pos]; nlinarith only [hδm_le1, hε_slice_pos]
      have h2b : 60 * ε_slice / δ_markov ≤ P.epsBal / 2 := by
        rw [div_le_iff₀ hδm_pos]; linarith only [hε_slice_epsBal]
      have hEq : 2 * ε_slice / δ_markov + 56 * ε_slice / δ_markov ≤ 60 * ε_slice / δ_markov := by
        have : 0 ≤ ε_slice / δ_markov := by positivity
        rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]
        linarith only [this]
      linarith only [h2a, h2b, hEq]
    have h3 : 4 * B_shalf_add / (M_base : ℝ) ≤ P.epsBal / 2 := by
      have hceil : 16 * B_shalf_add / (P.epsBal * c_Mbase) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_b3)
      have h3a : 16 * B_shalf_add ≤ P.epsBal * (c_Mbase * (n : ℝ)) := by
        have := (div_le_iff₀ (mul_pos hepsBal0 hc_Mbase_pos)).mp hceil
        linarith only [this]
      have h3b : 16 * B_shalf_add ≤ P.epsBal * (M_base : ℝ) :=
        h3a.trans (mul_le_mul_of_nonneg_left hM_base_lb (le_of_lt hepsBal0))
      rw [div_le_iff₀ hM_base_pos]
      have hEq : P.epsBal / 2 * (M_base : ℝ) = (P.epsBal * (M_base : ℝ)) / 2 := by ring
      rw [hEq]
      calc 4 * B_shalf_add ≤ 8 * B_shalf_add := by linarith only [hB_shalf_pos]
        _ = (16 * B_shalf_add) / 2 := by ring
        _ ≤ (P.epsBal * (M_base : ℝ)) / 2 := div_le_div_of_nonneg_right h3b (by norm_num)
    linarith only [h1, h2, h3]
  have h2shalf_le : 2 * (s_half : ℝ) ≤ (P.epsBal / 2) * (M_base : ℝ) := by
    have h1 : 4 * (s_half : ℝ) / (M_base : ℝ) ≤ P.epsBal := by linarith only [hsuper_eps, hε_slice_pos]
    have h2 := (div_le_iff₀ hM_base_pos).mp h1
    linarith only [h2]
  have h2shalf_half : 4 * s_half ≤ M_base := by
    have h1 : 4 * (s_half : ℝ) ≤ (M_base : ℝ) := by
      have hle1 : P.epsBal ≤ 1 := le_of_lt hepsBal1
      nlinarith only [h2shalf_le, hle1, hM_base_pos]
    exact_mod_cast h1
  set m_trim : ℕ := M_base - 2 * s_half
  have hm_trim_r : (m_trim : ℝ) = (M_base : ℝ) - 2 * (s_half : ℝ) := by
    dsimp only [m_trim]
    rw [Nat.cast_sub (by omega)]
    push_cast; rfl
  have hm_trim_le_Mbase : (m_trim : ℝ) ≤ (M_base : ℝ) := by
    exact_mod_cast Nat.sub_le M_base (2 * s_half)
  have hm_trim_ge_half : (M_base : ℝ) / 2 ≤ (m_trim : ℝ) := by
    have : 2 * (s_half : ℝ) ≤ (M_base : ℝ) / 2 := by
      have : (4 * s_half : ℝ) ≤ (M_base : ℝ) := by exact_mod_cast h2shalf_half
      linarith only [this]
    linarith only [hm_trim_r, this]
  have hm_trim_ge_eps : (1 - P.epsBal / 2) * (M_base : ℝ) ≤ (m_trim : ℝ) := by linarith only [hm_trim_r, h2shalf_le]
  have hm_trim_even : 2 ∣ m_trim := by
    dsimp only [m_trim]
    exact Nat.dvd_sub' hM_even (dvd_mul_right 2 s_half)
  have hm_trim_half_r : ((m_trim / 2 : ℕ) : ℝ) = (m_trim : ℝ) / 2 := by
    rw [Nat.cast_div hm_trim_even (by norm_num)]; norm_num
  have hm_min_ok : m_min + 32 ≤ M_base := by
    have h1 : 2 * P.p * (m_min + 32) ≤ M_base * P.p := by rw [hM_base_eq]; exact hm_div_2p_mmin
    have h2 : 2 * (m_min + 32) * P.p ≤ M_base * P.p := by linarith only [h1]
    have h3 : 2 * (m_min + 32) ≤ M_base := Nat.le_of_mul_le_mul_right h2 hp_pos
    omega
  have hm_pos : 16 ≤ m_trim := by omega
  have hm_min_le : m_min ≤ m_trim := by
    have h1 : 2 * (m_min + 32) ≤ M_base := by
      have h1' : 2 * P.p * (m_min + 32) ≤ M_base * P.p := by rw [hM_base_eq]; exact hm_div_2p_mmin
      exact Nat.le_of_mul_le_mul_right (by linarith only [h1']) hp_pos
    omega
  -- Define kap := Nat.floor (c_kap * m_trim)
  set kap : ℕ := Nat.floor (c_kap * (m_trim : ℝ))
  have hkap_lb : 2 ≤ c_kap * (m_trim : ℝ) := by
    have hceil : 4 / (c_kap * c_Mbase) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_b2)
    have h1 : 4 ≤ c_kap * (c_Mbase * (n : ℝ)) := by
      have := (div_le_iff₀ (mul_pos hc_kap_pos hc_Mbase_pos)).mp hceil
      linarith only [this]
    have h2 : 4 ≤ c_kap * (M_base : ℝ) := h1.trans (mul_le_mul_of_nonneg_left hM_base_lb (le_of_lt hc_kap_pos))
    nlinarith only [h2, hm_trim_ge_half, hc_kap_pos]
  have hkap_pos : 0 < kap := Nat.floor_pos.mpr (by linarith only [hkap_lb])
  have hkap_le : (kap : ℝ) ≤ c_kap * (m_trim : ℝ) := Nat.floor_le (by positivity)
  have hkap_ge : c_kap * (m_trim : ℝ) - 1 ≤ (kap : ℝ) := by
    linarith only [Nat.lt_floor_add_one (c_kap * (m_trim : ℝ))]
  have hkap_approx : |(kap : ℝ) - c_kap * (m_trim : ℝ)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [hkap_le, hkap_ge]
  -- Define D_cap := Nat.floor (c_Dcap * m_trim)
  set D_cap : ℕ := Nat.floor (c_Dcap * (m_trim : ℝ))
  have hDcap_le : (D_cap : ℝ) ≤ c_Dcap * (m_trim : ℝ) := Nat.floor_le (by positivity)
  have hDcap_ge : c_Dcap * (m_trim : ℝ) - 1 ≤ (D_cap : ℝ) := by
    linarith only [Nat.lt_floor_add_one (c_Dcap * (m_trim : ℝ))]
  have hDcap_pos : 8 ≤ D_cap := by
    have hceil : 32 / (c_Dcap * c_Mbase) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_b4)
    have h1 : 32 ≤ c_Dcap * (c_Mbase * (n : ℝ)) := by
      have := (div_le_iff₀ (mul_pos hc_Dcap_pos hc_Mbase_pos)).mp hceil
      linarith only [this]
    have h2 : 32 ≤ c_Dcap * (M_base : ℝ) := h1.trans (mul_le_mul_of_nonneg_left hM_base_lb (le_of_lt hc_Dcap_pos))
    have h3 : (8 : ℝ) ≤ (D_cap : ℝ) := by nlinarith only [h2, hm_trim_ge_half, hDcap_ge, hc_Dcap_pos]
    exact_mod_cast h3
  have hDcap_ge_quarter : c_Dcap * (M_base : ℝ) / 4 ≤ (D_cap : ℝ) := by
    have hceil : 32 / (c_Dcap * c_Mbase) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_b4)
    have h1 : 32 ≤ c_Dcap * (c_Mbase * (n : ℝ)) := by
      have := (div_le_iff₀ (mul_pos hc_Dcap_pos hc_Mbase_pos)).mp hceil
      linarith only [this]
    have h2 : 32 ≤ c_Dcap * (M_base : ℝ) := h1.trans (mul_le_mul_of_nonneg_left hM_base_lb (le_of_lt hc_Dcap_pos))
    nlinarith only [h2, hm_trim_ge_half, hDcap_ge, hc_Dcap_pos]
  have hL_bridge_cap : 4 * (L * L) ≤ D_cap := by
    have hceil : 16 * (M : ℝ) * (M : ℝ) / (c_Dcap * c_Mbase) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_b4)
    have h1 : 16 * (M : ℝ) * (M : ℝ) ≤ c_Dcap * (c_Mbase * (n : ℝ)) := by
      have := (div_le_iff₀ (mul_pos hc_Dcap_pos hc_Mbase_pos)).mp hceil
      linarith only [this]
    have h2 : 16 * (M : ℝ) * (M : ℝ) ≤ c_Dcap * (M_base : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_left hM_base_lb (le_of_lt hc_Dcap_pos))
    have h3 : ((4 * (L * L) : ℕ) : ℝ) ≤ (D_cap : ℝ) := by
      push_cast
      have hLL : (L : ℝ) * (L : ℝ) ≤ (M : ℝ) * (M : ℝ) := mul_le_mul hL_le_M_r hL_le_M_r (by positivity) (by positivity)
      linarith only [h2, hLL, hDcap_ge_quarter]
    exact_mod_cast h3
  -- Define d_trim, d_full, dMinRem
  set d_trim_r : ℝ := ((1 - ε_ref) * ((r : ℝ) / (2 * (K_trim : ℝ)) - 2 * ε_reg * (n : ℝ)) - ε_ref * (n : ℝ)) / (2 * (P.p : ℝ))
  set d_trim : ℕ := Nat.floor d_trim_r
  have hd_trim_ge_half : c_trim * (n : ℝ) / 2 ≤ (d_trim : ℝ) := by
    have h1 : (r : ℝ) / (2 * (K_trim : ℝ)) ≥ α * (n : ℝ) / (2 * (K_trim : ℝ)) :=
      div_le_div_of_nonneg_right hr_lb (by positivity)
    have h2 : 2 * ε_reg * (n : ℝ) ≤ α * (n : ℝ) / (16 * (K_trim : ℝ)) := by
      have : 2 * ε_reg ≤ α / (16 * (K_trim : ℝ)) := by
        have hEq : α / (16 * (K_trim : ℝ)) = 2 * (α / (32 * (K_trim : ℝ))) := by ring
        linarith only [hεreg_K, hEq]
      have hmul := mul_le_mul_of_nonneg_right this (le_of_lt hn_pos)
      have hEq : α / (16 * (K_trim : ℝ)) * (n : ℝ) = α * (n : ℝ) / (16 * (K_trim : ℝ)) := by ring
      linarith only [hmul, hEq]
    have h3 : ε_ref * (n : ℝ) ≤ α * (n : ℝ) / (32 * (K_trim : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hεref_K (le_of_lt hn_pos)
      have hEq : α / (32 * (K_trim : ℝ)) * (n : ℝ) = α * (n : ℝ) / (32 * (K_trim : ℝ)) := by ring
      linarith only [hmul, hEq]
    have h4 : (1 - ε_ref) ≥ 3 / 4 := by
      have : ε_ref ≤ 1 / 400 := by
        have : 1 / (400 * (P.p : ℝ)) ≤ 1 / 400 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hp5_r]
        linarith only [hεref_400p, this]
      linarith only [this]
    have hnum : α * (n : ℝ) / (8 * (K_trim : ℝ)) ≤
        (1 - ε_ref) * ((r : ℝ) / (2 * (K_trim : ℝ)) - 2 * ε_reg * (n : ℝ)) - ε_ref * (n : ℝ) := by
      have hsub : (7 / 16) * (α * (n : ℝ) / (K_trim : ℝ)) ≤ (r : ℝ) / (2 * (K_trim : ℝ)) - 2 * ε_reg * (n : ℝ) := by
        have hEq1 : α * (n : ℝ) / (2 * (K_trim : ℝ)) = (8 / 16) * (α * (n : ℝ) / (K_trim : ℝ)) := by ring
        have hEq2 : α * (n : ℝ) / (16 * (K_trim : ℝ)) = (1 / 16) * (α * (n : ℝ) / (K_trim : ℝ)) := by ring
        linarith only [h1, h2, hEq1, hEq2]
      have hmul : (3 / 4) * ((7 / 16) * (α * (n : ℝ) / (K_trim : ℝ))) ≤
          (1 - ε_ref) * ((r : ℝ) / (2 * (K_trim : ℝ)) - 2 * ε_reg * (n : ℝ)) :=
        mul_le_mul h4 hsub (by positivity) (by linarith only [h4])
      have hEq3 : α * (n : ℝ) / (32 * (K_trim : ℝ)) = (1 / 32) * (α * (n : ℝ) / (K_trim : ℝ)) := by ring
      have hEq4 : α * (n : ℝ) / (8 * (K_trim : ℝ)) = (4 / 32) * (α * (n : ℝ) / (K_trim : ℝ)) := by ring
      have hnn : 0 ≤ α * (n : ℝ) / (K_trim : ℝ) := by positivity
      linarith only [hmul, h3, hEq3, hEq4, hnn]
    have hdiv : c_trim * (n : ℝ) ≤ d_trim_r := by
      have hEq : c_trim * (n : ℝ) = (α * (n : ℝ) / (8 * (K_trim : ℝ))) / (2 * (P.p : ℝ)) := by
        dsimp only [c_trim]; ring
      rw [hEq]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    have hfl : d_trim_r - 1 ≤ (d_trim : ℝ) := by linarith only [Nat.lt_floor_add_one d_trim_r]
    have h1_le : 1 ≤ c_trim * (n : ℝ) / 2 := by
      have hceil : 64 / c_trim ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn_b5)
      have := (div_le_iff₀ hc_trim_pos).mp hceil
      linarith only [this]
    linarith only [hdiv, hfl, h1_le]
  set d_full_r : ℝ := ((1 - ε_ref) * ((r : ℝ) - 2 * ε_reg * (n : ℝ)) - ε_ref * (n : ℝ)) / (2 * (P.p : ℝ))
  set d_full : ℕ := Nat.floor d_full_r
  have hd_full_ge : (1 - η / 64) * (r : ℝ) / (2 * (P.p : ℝ)) ≤ (d_full : ℝ) := by
    have h1 : 2 * ε_reg * (n : ℝ) ≤ (η / 256) * (r : ℝ) := by
      have h1a : 2 * ε_reg * (n : ℝ) ≤ (η * α / 256) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hεreg_η]) (le_of_lt hn_pos)
      have h1b : (η * α / 256) * (n : ℝ) = (η / 256) * (α * (n : ℝ)) := by ring
      nlinarith only [h1a, h1b, hr_lb, hη0]
    have h2 : ε_ref * (n : ℝ) ≤ (η / 512) * (r : ℝ) := by
      have h2a : ε_ref * (n : ℝ) ≤ (η * α / 512) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hεref_η (le_of_lt hn_pos)
      have h2b : (η * α / 512) * (n : ℝ) = (η / 512) * (α * (n : ℝ)) := by ring
      nlinarith only [h2a, h2b, hr_lb, hη0]
    have h3 : ε_ref * (r : ℝ) ≤ (η / 512) * (r : ℝ) := by
      have : ε_ref ≤ η / 512 := by
        have hle : η * α / 512 ≤ η / 512 := by nlinarith only [hη0, hα1]
        linarith only [hεref_η, hle]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hnum : (1 - η / 128) * (r : ℝ) ≤ (1 - ε_ref) * ((r : ℝ) - 2 * ε_reg * (n : ℝ)) - ε_ref * (n : ℝ) := by
      have hnn : 0 ≤ 2 * ε_reg * (n : ℝ) := by positivity
      have hεnn : 0 ≤ ε_ref := le_of_lt hεref_pos
      have hmul : 0 ≤ ε_ref * (2 * ε_reg * (n : ℝ)) := mul_nonneg hεnn hnn
      linarith only [h1, h2, h3, hmul]
    have hdiv : (1 - η / 128) * (r : ℝ) / (2 * (P.p : ℝ)) ≤ d_full_r :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have hfl : d_full_r - 1 ≤ (d_full : ℝ) := by linarith only [Nat.lt_floor_add_one d_full_r]
    have h1_le : 1 ≤ (η / 128) * (r : ℝ) / (2 * (P.p : ℝ)) := by
      have hceil : 256 * (M : ℝ) * (P.p : ℝ) / (η * α * P.β₁) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn_b5)
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      have hβ1' : P.β₁ ≤ 1 := le_of_lt hβ₁1
      have h256 : 256 * (P.p : ℝ) ≤ η * (α * (n : ℝ)) := by
        have h := (div_le_iff₀ (by positivity : 0 < η * α * P.β₁)).mp hceil
        have ha : 256 * (P.p : ℝ) ≤ 256 * (M : ℝ) * (P.p : ℝ) := by nlinarith only [hM1, hp_r]
        have hb : η * α * P.β₁ * (n : ℝ) ≤ η * (α * (n : ℝ)) := by
          have hnn : 0 ≤ η * α * (n : ℝ) := by positivity
          nlinarith only [hβ1', hnn]
        linarith only [h, ha, hb]
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [h256, hr_lb, hη0]
    have hEq : (1 - η / 128) * (r : ℝ) / (2 * (P.p : ℝ)) - (η / 128) * (r : ℝ) / (2 * (P.p : ℝ)) =
        (1 - η / 64) * (r : ℝ) / (2 * (P.p : ℝ)) := by ring
    linarith only [hdiv, hfl, h1_le, hEq]
  set dMinRem : ℕ := d_full - L * s_half
  have hLshalf_le_η : ((L * s_half : ℕ) : ℝ) ≤ (η / 64) * (r : ℝ) / (2 * (P.p : ℝ)) := by
    push_cast
    have h1 : (L : ℝ) * (s_half : ℝ) ≤ (14 * ε_slice / δ_markov) * ((L : ℝ) * (M_base : ℝ)) + (L : ℝ) * B_shalf_add := by
      have := mul_le_mul_of_nonneg_left hs_half_ub (le_of_lt hL_r)
      linarith only [this]
    have hLM_le : (L : ℝ) * (M_base : ℝ) ≤ (n : ℝ) / (P.p : ℝ) := by
      rw [hM_base_r, mul_div_assoc', div_le_div_iff_of_pos_right hp_r]
      exact hLm_div_le_n
    have hterm1 : (14 * ε_slice / δ_markov) * ((L : ℝ) * (M_base : ℝ)) ≤ (η / 128) * (r : ℝ) / (2 * (P.p : ℝ)) := by
      have h14 : 14 * ε_slice / δ_markov ≤ η * α / 256 := by
        rw [div_le_iff₀ hδm_pos]
        have hEq : η * α / 256 * δ_markov = (η * α * δ_markov) / 256 := by ring
        rw [hEq]
        have hnn : 0 ≤ η * α * δ_markov := by positivity
        linarith only [hε_slice_η, hnn]
      have hmul := mul_le_mul h14 hLM_le (by positivity) (by positivity)
      have hEq1 : (η * α / 256) * ((n : ℝ) / (P.p : ℝ)) = (η / 128) * (α * (n : ℝ)) / (2 * (P.p : ℝ)) := by ring
      have h2 : (η / 128) * (α * (n : ℝ)) / (2 * (P.p : ℝ)) ≤ (η / 128) * (r : ℝ) / (2 * (P.p : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_lb (by positivity)) (by positivity)
      linarith only [hmul, hEq1, h2]
    have hterm2 : (L : ℝ) * B_shalf_add ≤ (η / 128) * (r : ℝ) / (2 * (P.p : ℝ)) := by
      have hceil : 64 * (M : ℝ) * (P.p : ℝ) * B_shalf_add /
          (min c_exc0 (min c_trim (η * α / (64 * (P.p : ℝ))))) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_b4)
      have hmin_pos : 0 < min c_exc0 (min c_trim (η * α / (64 * (P.p : ℝ)))) :=
        lt_min hc_exc0_pos (lt_min hc_trim_pos (by positivity))
      have h2 := (div_le_iff₀ hmin_pos).mp hceil
      have hmin_le : min c_exc0 (min c_trim (η * α / (64 * (P.p : ℝ)))) ≤ η * α / (64 * (P.p : ℝ)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h3 : 64 * (M : ℝ) * (P.p : ℝ) * B_shalf_add ≤ (η * α / (64 * (P.p : ℝ))) * (n : ℝ) :=
        h2.trans ((mul_le_mul_of_nonneg_left hmin_le (le_of_lt hn_pos)).trans (by rw [mul_comm]))
      have h4 : (L : ℝ) * B_shalf_add ≤ (M : ℝ) * (P.p : ℝ) * B_shalf_add := by
        have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by linarith only [hp5_r]
        have : (L : ℝ) ≤ (M : ℝ) * (P.p : ℝ) := by nlinarith only [hL_le_M_r, hp1, hM_r]
        exact mul_le_mul_of_nonneg_right this (le_of_lt hB_shalf_pos)
      have h5 : (η * α / (64 * (P.p : ℝ))) * (n : ℝ) / 64 ≤ (η / 128) * (r : ℝ) / (2 * (P.p : ℝ)) := by
        have hEq1 : (η * α / (64 * (P.p : ℝ))) * (n : ℝ) / 64 = (η / 2048) * (α * (n : ℝ)) / (2 * (P.p : ℝ)) := by ring
        rw [hEq1]
        have : (η / 2048) * (α * (n : ℝ)) ≤ (η / 128) * (r : ℝ) := by nlinarith only [hr_lb, hη0, hα0, hn_pos]
        exact div_le_div_of_nonneg_right this (by positivity)
      have h3' : (M : ℝ) * (P.p : ℝ) * B_shalf_add ≤ (η * α / (64 * (P.p : ℝ))) * (n : ℝ) / 64 := by
        linarith only [h3]
      exact h4.trans (h3'.trans h5)
    have hEq : (η / 128) * (r : ℝ) / (2 * (P.p : ℝ)) + (η / 128) * (r : ℝ) / (2 * (P.p : ℝ)) =
        (η / 64) * (r : ℝ) / (2 * (P.p : ℝ)) := by ring
    linarith only [h1, hterm1, hterm2, hEq]
  have hLshalf_le_dfull : L * s_half ≤ d_full := by
    have : ((L * s_half : ℕ) : ℝ) ≤ (d_full : ℝ) := by
      have hle : (η / 64) * (r : ℝ) / (2 * (P.p : ℝ)) ≤ (1 - η / 64) * (r : ℝ) / (2 * (P.p : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hrnn : (0 : ℝ) ≤ (r : ℝ) := by positivity
        nlinarith only [hη1, hrnn]
      linarith only [hLshalf_le_η, hd_full_ge, hle]
    exact_mod_cast this
  have hdMinRem_ge : (1 - η / 32) * (r : ℝ) / (2 * (P.p : ℝ)) ≤ (dMinRem : ℝ) := by
    have hsub : (dMinRem : ℝ) = (d_full : ℝ) - ((L * s_half : ℕ) : ℝ) := by
      dsimp only [dMinRem]; exact Nat.cast_sub hLshalf_le_dfull
    have hEq : (1 - η / 64) * (r : ℝ) / (2 * (P.p : ℝ)) - (η / 64) * (r : ℝ) / (2 * (P.p : ℝ)) =
        (1 - η / 32) * (r : ℝ) / (2 * (P.p : ℝ)) := by ring
    linarith only [hsub, hd_full_ge, hLshalf_le_η, hEq]
  -- Step 14: Verify remaining RegBaseCertV3V2 fields and assemble!
  refine ⟨{
    rp := rp
    hrp := hrp_pos
    kap := kap
    hkap := hkap_pos
    M_base := M_base
    hM_even := hM_even
    s_half := s_half
    hs_half_pos := hs_half_pos
    hm_pos := hm_pos
    hm_min := hm_min_le
    hcount := ?_
    hcountle := ?_
    hkap_approx := hkap_approx
    hkap_lb := hkap_lb
    hrp_small := ?_
    L := L
    hL3 := hL3
    hL_lb := hL_lb
    hk_small := ?_
    ε_slice := ε_slice
    hε_slice_pos := hε_slice_pos
    hε_slice_le1 := hε_slice_le1
    δ_markov := δ_markov
    hδ_markov_pos := hδm_pos
    hδ_markov_le1 := hδm_le1
    hs_half_lb := hs_half_lb
    hsuper_eps := hsuper_eps
    base := base
    hbase_disj := hbase_disj
    hbase_card := hbase_card
    baseW := baseW
    hbaseW_sub := hbaseW_sub
    hbaseW_disj := hbaseW_disj
    hbaseW_card := fun b j => by rw [hM_half]; exact hbaseW_card b j
    R0 := R0
    hR0_loop := hR0_loop
    hR0_deg := hR0_deg
    hR0_exp := hR0_exp
    H2 := H2
    hH2sub := hH2_sub_G'.trans hG'_sub_D
    hH2_base := ?_
    H_bridge := H_bridge
    hHbridge_sub := hHbr_sub_G'.trans hG'_sub_D
    d_bridge := d_bridge
    hd_bridge_pos := hdbr_pos
    hHbridge_reg := fun e he a b => hsub_reg a b (hHbr_reg_div e he)
    hHbridge_kap := ?_
    H_trim := H_trim
    hHtrim_sub := hHtrim_sub
    d_trim := d_trim
    hHtrim_out := ?_
    hHtrim_in := ?_
    d_full := d_full
    hD_full_out := ?_
    hD_full_in := ?_
    dMinRem := dMinRem
    hdMinRem_le := by dsimp only [dMinRem]; omega
    D_cap := D_cap
    hD_cap_pos := hDcap_pos
    hD_cap_le := by
      refine hDcap_le.trans ?_
      dsimp only [c_Dcap]
      rw [min_mul_of_nonneg _ _ (by positivity)]
    hL_bridge_cap := hL_bridge_cap
    hHtrim_slack := ?_
    pPerm := pPerm
    rShift := rShift
    wHalf := wHalf
    σ0 := σ0
    hσ0 := hσ0
    G_fac := G_fac
    hGfac_sub := hGfac_sub
    hGfac_disj := hGfac_disj
    hGfac_disj_H2 := hGfac_H2
    hGfac_disj_Hbridge := hGfac_Hbr
    hGfac_disj_Htrim := hGfac_Htr
    hH2_disj_Hbridge := hH2_Hbr
    hH2_disj_Htrim := Disjoint.mono_left (hH2_sub_G'.trans hG'_sub_main) hDmain_Htrim
    hHbridge_disj_Htrim := Disjoint.mono_left (hHbr_sub_G'.trans hG'_sub_main) hDmain_Htrim
    hGfac_reg := hGfac_reg
    hexc_small_base := ?_
    hcnt_out_le := ?_
    hcnt_in_le := ?_
    hexc0_cap_out_base := ?_
    hexc0_cap_in_base := ?_
    hchernoff_kap := ?_
    hchernoff_cap := ?_
  }⟩
  · -- hcount: (1 - η) * r ≤ rp * kap
    push_cast
    have hrp_eq : (rp : ℝ) = (r_base : ℝ) * ((P.p - 1 : ℕ) : ℝ) := by dsimp only [rp]; push_cast; rfl
    rw [hrp_eq]
    have hL_p_M : (1 - 2 * ε_reg) * (n : ℝ) ≤ (L : ℝ) * (P.p : ℝ) * (M_base : ℝ) := by
      have hsum := equalPartition_card_sum P_div
      have hsumr : (P_div.exc.card : ℝ) + (L : ℝ) * (m_div : ℝ) = (n : ℝ) := by
        rw [← hVcard]; exact_mod_cast hsum
      have hEq : (L : ℝ) * (P.p : ℝ) * (M_base : ℝ) = (L : ℝ) * (m_div : ℝ) := by
        rw [hM_base_r]; field_simp [ne_of_gt hp_r]; ring
      linarith only [hsumr, hEq, hPdiv_exc_le]
    have h1_p : (1 - η / 64) * (P.p : ℝ) ≤ ((P.p - 1 : ℕ) : ℝ) := by
      have hsub : ((P.p - 1 : ℕ) : ℝ) = (P.p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hsub]
      have hα42_small : P.α_42 ≤ η / 1000 := by
        have h1 : P.α_42 ≤ η * α * ν / 1000 := by
          have : 0 ≤ P.β₁ + P.β₂ + P.dH3 + P.epsBal + P.epsS + P.dH2 + P.εH2 + P.α'_42 := by positivity
          linarith only [hV2_sum, this]
        have hαν : α * ν ≤ 1 := by nlinarith only [hα0, hα1, hν0, hντ, hτ1]
        nlinarith only [h1, hαν, hη0]
      have h8 : 8 ≤ (η / 1000) * (P.p : ℝ) := h8_α42p.trans (mul_le_mul_of_nonneg_right hα42_small (le_of_lt hp_r))
      linarith only [h8]
    have hkap_c : (1 - η / 2) * P.β₁ * (1 - P.epsBal / 2) * (M_base : ℝ) - 1 ≤ (kap : ℝ) := by
      have h1 : (1 - η / 2) * P.β₁ * (m_trim : ℝ) ≤ c_kap * (m_trim : ℝ) :=
        mul_le_mul_of_nonneg_right hβ1_kap (by positivity)
      have h2 : (1 - η / 2) * P.β₁ * ((1 - P.epsBal / 2) * (M_base : ℝ)) ≤ (1 - η / 2) * P.β₁ * (m_trim : ℝ) :=
        mul_le_mul_of_nonneg_left hm_trim_ge_eps (mul_nonneg (by linarith only [hη1]) (le_of_lt hβ₁0))
      linarith only [hkap_ge, h1, h2]
    have h1_kap_small : 1 ≤ (η / 64) * P.β₁ * (M_base : ℝ) := by
      have hceil : 256 * (M : ℝ) * (P.p : ℝ) / (η * α * P.β₁) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn_b5)
      have h1 := (div_le_iff₀ (by positivity : 0 < η * α * P.β₁)).mp hceil
      have h2 : 128 ≤ η * P.β₁ * (c_Mbase * (n : ℝ)) := by
        have hEq : η * P.β₁ * (c_Mbase * (n : ℝ)) = (η * P.β₁ * (n : ℝ)) / (2 * (M : ℝ) * (P.p : ℝ)) := by
          dsimp only [c_Mbase]; ring
        rw [hEq, le_div_iff₀ (by positivity)]
        have hle : η * α * P.β₁ * (n : ℝ) ≤ η * P.β₁ * (n : ℝ) := by
          have hnn : 0 ≤ η * P.β₁ * (n : ℝ) := by positivity
          nlinarith only [hα1, hnn]
        linarith only [h1, hle]
      have h3 : 128 ≤ η * P.β₁ * (M_base : ℝ) := h2.trans (mul_le_mul_of_nonneg_left hM_base_lb (by positivity))
      linarith only [h3]
    have hkap_lo : (1 - η / 2 - η / 32) * P.β₁ * (M_base : ℝ) ≤ (kap : ℝ) := by
      have hepsBal_small : P.epsBal ≤ η / 1000 := by
        have h1 : P.epsBal ≤ η * α * ν / 1000 := by
          have : 0 ≤ P.β₁ + P.β₂ + P.dH3 + P.epsS + P.dH2 + P.εH2 + P.α'_42 + P.α_42 := by positivity
          linarith only [hV2_sum, this]
        have hαν : α * ν ≤ 1 := by nlinarith only [hα0, hα1, hν0, hντ, hτ1]
        nlinarith only [h1, hαν, hη0]
      have h1 : (1 - η / 2 - η / 64) ≤ (1 - η / 2) * (1 - P.epsBal / 2) := by nlinarith only [hepsBal_small, hη0, hη1]
      have h2 : (1 - η / 2 - η / 64) * P.β₁ * (M_base : ℝ) ≤ (1 - η / 2) * P.β₁ * (1 - P.epsBal / 2) * (M_base : ℝ) := by
        have hnn : 0 ≤ P.β₁ * (M_base : ℝ) := by positivity
        nlinarith only [h1, hnn]
      linarith only [hkap_c, h1_kap_small, h2]
    have hrbase_lo : (1 - η / 4 - η / 32) * ((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁ ≤ (r_base : ℝ) := by
      have hEq : ((r : ℝ) / (n : ℝ) - η_cut) = (1 - η / 4) * ((r : ℝ) / (n : ℝ)) := by
        dsimp only [η_cut]; ring
      rw [hEq] at hr_base_ge
      have h1_le : 1 ≤ (η / 32) * ((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁ := by
        have hceil : 32 / (η * α) ≤ (L : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM'_L)
        have h1 := (div_le_iff₀ (mul_pos hη0 hα0)).mp hceil
        have h2 : α ≤ (r : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hr_lb
        rw [le_div_iff₀ hβ₁0]
        have hβ1' : P.β₁ ≤ 1 := le_of_lt hβ₁1
        have h3 : 32 ≤ η * ((r : ℝ) / (n : ℝ)) * (L : ℝ) := by
          calc 32 ≤ (L : ℝ) * (η * α) := h1
            _ = η * α * (L : ℝ) := by ring
            _ ≤ η * ((r : ℝ) / (n : ℝ)) * (L : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (le_of_lt hη0)) (le_of_lt hL_r)
        linarith only [h3, hβ1']
      have hsub : (1 - η / 4) * ((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁ -
          (η / 32) * ((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁ =
          (1 - η / 4 - η / 32) * ((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁ := by ring
      linarith only [hr_base_ge, h1_le, hsub]
    -- Multiply the three lower bounds together
    have hprod1 : ((1 - η / 4 - η / 32) * ((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁) *
        ((1 - η / 64) * (P.p : ℝ)) * ((1 - η / 2 - η / 32) * P.β₁ * (M_base : ℝ)) ≤
        (r_base : ℝ) * ((P.p - 1 : ℕ) : ℝ) * (kap : ℝ) := by
      have ha : 0 ≤ (1 - η / 4 - η / 32) * ((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁ := by
        have : 0 ≤ 1 - η / 4 - η / 32 := by linarith only [hη1]
        positivity
      have hb : 0 ≤ (1 - η / 64) * (P.p : ℝ) := by
        have : 0 ≤ 1 - η / 64 := by linarith only [hη1]
        positivity
      have hc : 0 ≤ (1 - η / 2 - η / 32) * P.β₁ * (M_base : ℝ) := by
        have : 0 ≤ 1 - η / 2 - η / 32 := by linarith only [hη1]
        positivity
      have hab := mul_le_mul hrbase_lo h1_p hb (le_trans ha hrbase_lo)
      exact mul_le_mul hab hkap_lo hc (mul_nonneg (le_trans ha hrbase_lo) (by positivity))
    have hEq_prod :
        ((1 - η / 4 - η / 32) * ((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁) *
          ((1 - η / 64) * (P.p : ℝ)) * ((1 - η / 2 - η / 32) * P.β₁ * (M_base : ℝ)) =
        (1 - η / 4 - η / 32) * (1 - η / 64) * (1 - η / 2 - η / 32) *
          ((r : ℝ) / (n : ℝ)) * ((L : ℝ) * (P.p : ℝ) * (M_base : ℝ)) := by
      field_simp [ne_of_gt hβ₁0]; ring
    rw [hEq_prod] at hprod1
    have hmul_LM :
        (1 - η / 4 - η / 32) * (1 - η / 64) * (1 - η / 2 - η / 32) * (1 - 2 * ε_reg) * (r : ℝ) ≤
        (1 - η / 4 - η / 32) * (1 - η / 64) * (1 - η / 2 - η / 32) *
          ((r : ℝ) / (n : ℝ)) * ((L : ℝ) * (P.p : ℝ) * (M_base : ℝ)) := by
      have hcoef : 0 ≤ (1 - η / 4 - η / 32) * (1 - η / 64) * (1 - η / 2 - η / 32) * ((r : ℝ) / (n : ℝ)) := by
        have : 0 ≤ 1 - η / 4 - η / 32 := by linarith only [hη1]
        have : 0 ≤ 1 - η / 64 := by linarith only [hη1]
        have : 0 ≤ 1 - η / 2 - η / 32 := by linarith only [hη1]
        positivity
      have h1 := mul_le_mul_of_nonneg_left hL_p_M hcoef
      have hEq2 : (1 - η / 4 - η / 32) * (1 - η / 64) * (1 - η / 2 - η / 32) * ((r : ℝ) / (n : ℝ)) *
          ((1 - 2 * ε_reg) * (n : ℝ)) =
          (1 - η / 4 - η / 32) * (1 - η / 64) * (1 - η / 2 - η / 32) * (1 - 2 * ε_reg) * (r : ℝ) := by
        field_simp [ne_of_gt hn_pos]; ring
      linarith only [h1, hEq2]
    have hcoef_ge : 1 - η ≤ (1 - η / 4 - η / 32) * (1 - η / 64) * (1 - η / 2 - η / 32) * (1 - 2 * ε_reg) := by
      have h2ε_η : 2 * ε_reg ≤ η / 64 := by
        have hle : η * α / 512 ≤ η / 512 := by nlinarith only [hη0, hα1]
        linarith only [hεreg_η, hle, hη0]
      have h1 : 1 - 7 * η / 8 ≤ (1 - η / 4 - η / 32) * (1 - η / 64) * (1 - η / 2 - η / 32) := by
        have ha : (1 - η / 4 - η / 32) * (1 - η / 64) ≥ 1 - 19 * η / 64 := by nlinarith only [hη0, hη1]
        have hb : 0 ≤ 1 - η / 2 - η / 32 := by linarith only [hη1]
        have hc : (1 - 19 * η / 64) * (1 - η / 2 - η / 32) ≤
            (1 - η / 4 - η / 32) * (1 - η / 64) * (1 - η / 2 - η / 32) :=
          mul_le_mul_of_nonneg_right ha hb
        nlinarith only [hc, hη0, hη1]
      have h2 : (1 - 7 * η / 8) * (1 - η / 64) ≤
          (1 - η / 4 - η / 32) * (1 - η / 64) * (1 - η / 2 - η / 32) * (1 - 2 * ε_reg) :=
        mul_le_mul h1 (by linarith only [h2ε_η]) (by linarith only [h2ε_η, hη1]) (by linarith only [h1, hη1])
      nlinarith only [h2, hη0, hη1]
    have hfinal : (1 - η) * (r : ℝ) ≤
        (1 - η / 4 - η / 32) * (1 - η / 64) * (1 - η / 2 - η / 32) * (1 - 2 * ε_reg) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef_ge (by positivity)
    linarith only [hprod1, hmul_LM, hfinal]
  · -- hcountle: rp * kap ≤ r
    suffices hR : ((rp * kap : ℕ) : ℝ) ≤ (r : ℝ) by exact_mod_cast hR
    push_cast
    have hrp_eq : (rp : ℝ) = (r_base : ℝ) * ((P.p - 1 : ℕ) : ℝ) := by dsimp only [rp]; push_cast; rfl
    rw [hrp_eq]
    have hkap_ub : (kap : ℝ) ≤ P.β₁ * (M_base : ℝ) := by
      calc (kap : ℝ) ≤ c_kap * (m_trim : ℝ) := hkap_le
        _ ≤ P.β₁ * (M_base : ℝ) := mul_le_mul hc_kap_le_β₁ hm_trim_le_Mbase (by positivity) (le_of_lt hβ₁0)
    have hp1_le : ((P.p - 1 : ℕ) : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast Nat.sub_le P.p 1
    have hrbase_ub : (r_base : ℝ) ≤ ((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁ :=
      hr_base_le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hη_cut_pos]) (le_of_lt hL_r)) (le_of_lt hβ₁0))
    have hprod : (r_base : ℝ) * ((P.p - 1 : ℕ) : ℝ) * (kap : ℝ) ≤
        (((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁) * (P.p : ℝ) * (P.β₁ * (M_base : ℝ)) := by
      have h1 := mul_le_mul hrbase_ub hp1_le (by positivity) (by positivity)
      exact mul_le_mul h1 hkap_ub (by positivity) (by positivity)
    have hEq : (((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁) * (P.p : ℝ) * (P.β₁ * (M_base : ℝ)) =
        ((r : ℝ) / (n : ℝ)) * ((L : ℝ) * (m_div : ℝ)) := by
      rw [hM_base_r]; field_simp [ne_of_gt hβ₁0, ne_of_gt hp_r]; ring
    rw [hEq] at hprod
    have hLm_le_n : (L : ℝ) * (m_div : ℝ) ≤ (n : ℝ) := hLm_div_le_n
    have hfin : ((r : ℝ) / (n : ℝ)) * ((L : ℝ) * (m_div : ℝ)) ≤ (r : ℝ) := by
      calc ((r : ℝ) / (n : ℝ)) * ((L : ℝ) * (m_div : ℝ))
          ≤ ((r : ℝ) / (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hLm_le_n (by positivity)
        _ = (r : ℝ) := div_mul_cancel₀ _ (ne_of_gt hn_pos)
    linarith only [hprod, hfin]
  · -- hrp_small: 16 * (rp + 1) ≤ balDH2 * (m_trim / 2)
    rw [hm_trim_half_r]
    have hceil : 64 * (R_rp_ub + 1) / (dH2_bal * c_Mbase) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) hn_b3)
    have h1 : 64 * (R_rp_ub + 1) ≤ dH2_bal * (c_Mbase * (n : ℝ)) := by
      have := (div_le_iff₀ (mul_pos hdH2_bal_pos hc_Mbase_pos)).mp hceil
      linarith only [this]
    have h2 : 64 * (R_rp_ub + 1) ≤ dH2_bal * (M_base : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_left hM_base_lb (le_of_lt hdH2_bal_pos))
    push_cast
    nlinarith only [h2, hrp_ub, hm_trim_ge_half, hdH2_bal_pos]
  · -- hk_small: L * P.p ≤ (P.α'_42 / 64) * (P.β₂ - eps12 P.epsBal) * balDH2 * m_trim
    have hceil : 128 * (M : ℝ) * (P.p : ℝ) /
        (P.α'_42 * (P.β₂ - eps12 P.epsBal) * dH2_bal * c_Mbase) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_b3)
    have h1 : 128 * (M : ℝ) * (P.p : ℝ) ≤
        P.α'_42 * (P.β₂ - eps12 P.epsBal) * dH2_bal * (c_Mbase * (n : ℝ)) := by
      have := (div_le_iff₀ (by positivity : 0 < P.α'_42 * (P.β₂ - eps12 P.epsBal) * dH2_bal * c_Mbase)).mp hceil
      linarith only [this]
    have h2 : 128 * (M : ℝ) * (P.p : ℝ) ≤
        P.α'_42 * (P.β₂ - eps12 P.epsBal) * dH2_bal * (M_base : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_left hM_base_lb (by positivity))
    push_cast
    have h3 : (L : ℝ) * (P.p : ℝ) ≤ (M : ℝ) * (P.p : ℝ) := mul_le_mul_of_nonneg_right hL_le_M_r (le_of_lt hp_r)
    have h4 : P.α'_42 * (P.β₂ - eps12 P.epsBal) * dH2_bal * ((M_base : ℝ) / 2) ≤
        P.α'_42 * (P.β₂ - eps12 P.epsBal) * dH2_bal * (m_trim : ℝ) :=
      mul_le_mul_of_nonneg_left hm_trim_ge_half (by positivity)
    linarith only [h2, h3, h4]
  · -- hH2_base
    intro e he a b A hA B hB hAcard hBcard
    refine pairPart_card_of_epsDRegular (hsub_reg a b (hH2_reg_div e he))
      (hbase_card _) (hbase_card _) hA hB hAcard hBcard ?_ ?_
    · rw [hm_trim_half_r]; nlinarith only [hm_trim_ge_half, hε_slice_16, hM_base_pos]
    · dsimp only [d_H2_use]; linarith only [hε_slice_H2, hdH2_bal_pos]
  · -- hHbridge_kap: kap ≤ (d_bridge - 2 * ε_slice) * (m_trim / 2)
    rw [hm_trim_half_r]
    have h1 : 3 * P.β₁ ≤ d_bridge - 2 * ε_slice := by dsimp only [d_bridge]; linarith only [hε_slice_β1, hβ₁0]
    have h2 : (3 / 2) * P.β₁ * (m_trim : ℝ) ≤ (d_bridge - 2 * ε_slice) * ((m_trim : ℝ) / 2) := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (m_trim : ℝ) / 2)
      linarith only [this]
    have h3 : (kap : ℝ) ≤ P.β₁ * (m_trim : ℝ) :=
      hkap_le.trans (mul_le_mul_of_nonneg_right hc_kap_le_β₁ (by positivity))
    have hnn : 0 ≤ P.β₁ * (m_trim : ℝ) := by positivity
    linarith only [h2, h3, hnn]
  · -- hHtrim_out
    intro v a b
    have h1 := hbaseW_out 1 v a b
    dsimp only [Gs, Matrix.cons_val_one, Matrix.head_cons] at h1
    have h2 : d_trim_r ≤
        ((1 - ε_ref) * ((dOut H_trim v : ℝ) - (P_div.exc.card : ℝ)) - ε_ref * (n : ℝ)) / (2 * (P.p : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hdeg := (hHtrim_degOut v).1
      have hsub : (r : ℝ) / (2 * (K_trim : ℝ)) - 2 * ε_reg * (n : ℝ) ≤ (dOut H_trim v : ℝ) - (P_div.exc.card : ℝ) := by
        linarith only [hdeg, hPdiv_exc_le]
      have hmul := mul_le_mul_of_nonneg_left hsub (by linarith only [hεref_lt1] : 0 ≤ 1 - ε_ref)
      linarith only [hmul]
    exact Nat.floor_le_of_le (h2.trans h1)
  · -- hHtrim_in
    intro v a b
    have h1 := hbaseW_in 1 v a b
    dsimp only [Gs, Matrix.cons_val_one, Matrix.head_cons] at h1
    have h2 : d_trim_r ≤
        ((1 - ε_ref) * ((dIn H_trim v : ℝ) - (P_div.exc.card : ℝ)) - ε_ref * (n : ℝ)) / (2 * (P.p : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hdeg := (hHtrim_degIn v).1
      have hsub : (r : ℝ) / (2 * (K_trim : ℝ)) - 2 * ε_reg * (n : ℝ) ≤ (dIn H_trim v : ℝ) - (P_div.exc.card : ℝ) := by
        linarith only [hdeg, hPdiv_exc_le]
      have hmul := mul_le_mul_of_nonneg_left hsub (by linarith only [hεref_lt1] : 0 ≤ 1 - ε_ref)
      linarith only [hmul]
    exact Nat.floor_le_of_le (h2.trans h1)
  · -- hD_full_out
    intro v a b
    have h1 := hbaseW_out 0 v a b
    dsimp only [Gs, Matrix.cons_val_zero] at h1
    rw [(hDreg v).1] at h1
    have h2 : d_full_r ≤
        ((1 - ε_ref) * ((r : ℝ) - (P_div.exc.card : ℝ)) - ε_ref * (n : ℝ)) / (2 * (P.p : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hmul := mul_le_mul_of_nonneg_left (by linarith only [hPdiv_exc_le] : (r : ℝ) - 2 * ε_reg * (n : ℝ) ≤ (r : ℝ) - (P_div.exc.card : ℝ)) (by linarith only [hεref_lt1] : 0 ≤ 1 - ε_ref)
      linarith only [hmul]
    exact Nat.floor_le_of_le (h2.trans h1)
  · -- hD_full_in
    intro v a b
    have h1 := hbaseW_in 0 v a b
    dsimp only [Gs, Matrix.cons_val_zero] at h1
    rw [(hDreg v).2] at h1
    have h2 : d_full_r ≤
        ((1 - ε_ref) * ((r : ℝ) - (P_div.exc.card : ℝ)) - ε_ref * (n : ℝ)) / (2 * (P.p : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hmul := mul_le_mul_of_nonneg_left (by linarith only [hPdiv_exc_le] : (r : ℝ) - 2 * ε_reg * (n : ℝ) ≤ (r : ℝ) - (P_div.exc.card : ℝ)) (by linarith only [hεref_lt1] : 0 ≤ 1 - ε_ref)
      linarith only [hmul]
    exact Nat.floor_le_of_le (h2.trans h1)
  · -- hHtrim_slack: L*s_half + ⌊δ_markov*rp⌋*kap + (L*P.p*(2*s_half)*kap)/(D_cap/4) + kap ≤ d_trim
    suffices hR :
        ((L * s_half + Nat.floor (δ_markov * (rp : ℝ)) * kap +
          (L * P.p * (2 * s_half) * kap) / (D_cap / 4) + kap : ℕ) : ℝ) ≤ (d_trim : ℝ) by
      exact_mod_cast hR
    push_cast
    have hLm_le_n : (L : ℝ) * (P.p : ℝ) * (M_base : ℝ) ≤ (n : ℝ) := hLP_Mbase_le_n
    -- Term 1: L * s_half ≤ c_trim * n / 16
    have ht1 : (L : ℝ) * (s_half : ℝ) ≤ c_trim * (n : ℝ) / 16 := by
      have h1 : (L : ℝ) * (s_half : ℝ) ≤
          (14 * ε_slice / δ_markov) * ((L : ℝ) * (M_base : ℝ)) + (L : ℝ) * B_shalf_add := by
        have := mul_le_mul_of_nonneg_left hs_half_ub (le_of_lt hL_r)
        linarith only [this]
      have hLM : (L : ℝ) * (M_base : ℝ) ≤ (n : ℝ) := by
        have hle : (L : ℝ) * (M_base : ℝ) ≤ (L : ℝ) * (P.p : ℝ) * (M_base : ℝ) := by
          have hnn : (0 : ℝ) ≤ (L : ℝ) * (M_base : ℝ) := by positivity
          nlinarith only [hp5_r, hnn]
        linarith only [hle, hLm_le_n]
      have h14 : 14 * ε_slice / δ_markov ≤ c_trim / 32 := by
        rw [div_le_iff₀ hδm_pos]
        have hEq : c_trim / 32 * δ_markov = c_trim * δ_markov / 32 := by ring
        rw [hEq]
        have hnn : 0 ≤ c_trim * δ_markov := by positivity
        linarith only [hε_slice_trim1, hnn]
      have h1a : (14 * ε_slice / δ_markov) * ((L : ℝ) * (M_base : ℝ)) ≤ c_trim * (n : ℝ) / 32 := by
        have := mul_le_mul h14 hLM (by positivity) (by positivity)
        linarith only [this]
      have h1b : (L : ℝ) * B_shalf_add ≤ c_trim * (n : ℝ) / 32 := by
        have hceil : 64 * (M : ℝ) * (P.p : ℝ) * B_shalf_add /
            (min c_exc0 (min c_trim (η * α / (64 * (P.p : ℝ))))) ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_b4)
        have hmin_pos : 0 < min c_exc0 (min c_trim (η * α / (64 * (P.p : ℝ)))) :=
          lt_min hc_exc0_pos (lt_min hc_trim_pos (by positivity))
        have h2 := (div_le_iff₀ hmin_pos).mp hceil
        have hmin_le : min c_exc0 (min c_trim (η * α / (64 * (P.p : ℝ)))) ≤ c_trim :=
          (min_le_right _ _).trans (min_le_left _ _)
        have h3 : 64 * (M : ℝ) * (P.p : ℝ) * B_shalf_add ≤ c_trim * (n : ℝ) :=
          h2.trans ((mul_le_mul_of_nonneg_left hmin_le (le_of_lt hn_pos)).trans (by rw [mul_comm]))
        have h4 : (L : ℝ) * B_shalf_add ≤ (M : ℝ) * (P.p : ℝ) * B_shalf_add := by
          have : (L : ℝ) ≤ (M : ℝ) * (P.p : ℝ) := by nlinarith only [hL_le_M_r, hp5_r, hM_r]
          exact mul_le_mul_of_nonneg_right this (le_of_lt hB_shalf_pos)
        have hnn : 0 ≤ c_trim * (n : ℝ) := by positivity
        calc (L : ℝ) * B_shalf_add ≤ (M : ℝ) * (P.p : ℝ) * B_shalf_add := h4
          _ = (64 * (M : ℝ) * (P.p : ℝ) * B_shalf_add) / 64 := by ring
          _ ≤ (c_trim * (n : ℝ)) / 64 := div_le_div_of_nonneg_right h3 (by norm_num)
          _ ≤ (c_trim * (n : ℝ)) / 32 := div_le_div_of_nonneg_left hnn (by norm_num) (by norm_num)
      linarith only [h1, h1a, h1b]
    -- Term 2: ⌊δ_markov * rp⌋ * kap ≤ c_trim * n / 8
    have ht2 : (Nat.floor (δ_markov * (rp : ℝ)) : ℝ) * (kap : ℝ) ≤ c_trim * (n : ℝ) / 8 := by
      have hfl : (Nat.floor (δ_markov * (rp : ℝ)) : ℝ) ≤ δ_markov * (rp : ℝ) := Nat.floor_le (by positivity)
      have hrp_kap : (rp : ℝ) * (kap : ℝ) ≤ (n : ℝ) := by
        have hkap_ub : (kap : ℝ) ≤ P.β₁ * (M_base : ℝ) :=
          hkap_le.trans (mul_le_mul hc_kap_le_β₁ hm_trim_le_Mbase (by positivity) (le_of_lt hβ₁0))
        have hrp_eq : (rp : ℝ) = (r_base : ℝ) * ((P.p - 1 : ℕ) : ℝ) := by dsimp only [rp]; push_cast; rfl
        rw [hrp_eq]
        have hrbase_ub : (r_base : ℝ) ≤ (L : ℝ) / P.β₁ := by
          have hle1 : (r : ℝ) / (n : ℝ) - η_cut ≤ 1 := by
            have : (r : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hr_le_n
            linarith only [this, hη_cut_pos]
          exact hr_base_le.trans (div_le_div_of_nonneg_right (by nlinarith only [hle1, hL_r]) (le_of_lt hβ₁0))
        have hp1 : ((P.p - 1 : ℕ) : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast Nat.sub_le P.p 1
        have h1 := mul_le_mul (mul_le_mul hrbase_ub hp1 (by positivity) (by positivity)) hkap_ub (by positivity) (by positivity)
        have hEq : ((L : ℝ) / P.β₁) * (P.p : ℝ) * (P.β₁ * (M_base : ℝ)) = (L : ℝ) * (P.p : ℝ) * (M_base : ℝ) := by
          field_simp [ne_of_gt hβ₁0]; ring
        linarith only [h1, hEq, hLm_le_n]
      have hδ : δ_markov ≤ c_trim / 8 := min_le_right _ _
      calc (Nat.floor (δ_markov * (rp : ℝ)) : ℝ) * (kap : ℝ)
          ≤ (δ_markov * (rp : ℝ)) * (kap : ℝ) := mul_le_mul_of_nonneg_right hfl (by positivity)
        _ = δ_markov * ((rp : ℝ) * (kap : ℝ)) := by ring
        _ ≤ (c_trim / 8) * (n : ℝ) := mul_le_mul hδ hrp_kap (by positivity) (by positivity)
        _ = c_trim * (n : ℝ) / 8 := by ring
    -- Term 3: (L * P.p * (2 * s_half) * kap) / (D_cap / 4) ≤ c_trim * n / 16
    have ht3 : (((L * P.p * (2 * s_half) * kap) / (D_cap / 4) : ℕ) : ℝ) ≤ c_trim * (n : ℝ) / 16 := by
      have hD4_pos : 0 < D_cap / 4 := by omega
      have hD4_ge : c_Dcap * (M_base : ℝ) / 32 ≤ ((D_cap / 4 : ℕ) : ℝ) := by
        have h1 : ((D_cap : ℕ) : ℝ) / 4 - 1 ≤ ((D_cap / 4 : ℕ) : ℝ) := by
          have := Nat.div_add_mod D_cap 4
          have hmod : D_cap % 4 < 4 := Nat.mod_lt _ (by norm_num)
          have h1r : 4 * ((D_cap / 4 : ℕ) : ℝ) + ((D_cap % 4 : ℕ) : ℝ) = (D_cap : ℝ) := by exact_mod_cast this
          have hmr : ((D_cap % 4 : ℕ) : ℝ) < 4 := by exact_mod_cast hmod
          linarith only [h1r, hmr]
        have h2 : (D_cap : ℝ) / 8 ≤ ((D_cap / 4 : ℕ) : ℝ) := by
          have : (8 : ℝ) ≤ (D_cap : ℝ) := by exact_mod_cast hDcap_pos
          linarith only [h1, this]
        linarith only [h2, hDcap_ge_quarter]
      have hdiv_le : (((L * P.p * (2 * s_half) * kap) / (D_cap / 4) : ℕ) : ℝ) ≤
          ((L * P.p * (2 * s_half) * kap : ℕ) : ℝ) / ((D_cap / 4 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have hkap_ub : (kap : ℝ) ≤ P.β₁ * (M_base : ℝ) :=
        hkap_le.trans (mul_le_mul hc_kap_le_β₁ hm_trim_le_Mbase (by positivity) (le_of_lt hβ₁0))
      have hratio : (kap : ℝ) / ((D_cap / 4 : ℕ) : ℝ) ≤ 32 * P.β₁ / c_Dcap := by
        rw [div_le_iff₀ (by exact_mod_cast hD4_pos)]
        have h1 := mul_le_mul_of_nonneg_left hD4_ge (by positivity : 0 ≤ 32 * P.β₁ / c_Dcap)
        have hEq : (32 * P.β₁ / c_Dcap) * (c_Dcap * (M_base : ℝ) / 32) = P.β₁ * (M_base : ℝ) := by
          field_simp [ne_of_gt hc_Dcap_pos]; ring
        linarith only [hkap_ub, h1, hEq]
      have h3a : (((L * P.p * (2 * s_half) * kap) / (D_cap / 4) : ℕ) : ℝ) ≤
          ((L : ℝ) * (P.p : ℝ) * (2 * (s_half : ℝ))) * (32 * P.β₁ / c_Dcap) := by
        have hEq : ((L * P.p * (2 * s_half) * kap : ℕ) : ℝ) / ((D_cap / 4 : ℕ) : ℝ) =
            ((L : ℝ) * (P.p : ℝ) * (2 * (s_half : ℝ))) * ((kap : ℝ) / ((D_cap / 4 : ℕ) : ℝ)) := by
          push_cast; ring
        rw [hEq] at hdiv_le
        exact hdiv_le.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
      have h2s : (L : ℝ) * (P.p : ℝ) * (2 * (s_half : ℝ)) ≤
          (28 * ε_slice / δ_markov) * (n : ℝ) + 2 * (M : ℝ) * (P.p : ℝ) * B_shalf_add := by
        have h1 := mul_le_mul_of_nonneg_left hs_half_ub (by positivity : 0 ≤ 2 * (L : ℝ) * (P.p : ℝ))
        have h2 : (28 * ε_slice / δ_markov) * ((L : ℝ) * (P.p : ℝ) * (M_base : ℝ)) ≤
            (28 * ε_slice / δ_markov) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hLm_le_n (by positivity)
        have h3 : 2 * (L : ℝ) * (P.p : ℝ) * B_shalf_add ≤ 2 * (M : ℝ) * (P.p : ℝ) * B_shalf_add := by
          have hLP : (L : ℝ) * (P.p : ℝ) ≤ (M : ℝ) * (P.p : ℝ) := mul_le_mul_of_nonneg_right hL_le_M_r (le_of_lt hp_r)
          nlinarith only [hLP, hB_shalf_pos]
        calc (L : ℝ) * (P.p : ℝ) * (2 * (s_half : ℝ))
            = 2 * (L : ℝ) * (P.p : ℝ) * (s_half : ℝ) := by ring
          _ ≤ 2 * (L : ℝ) * (P.p : ℝ) * ((14 * ε_slice / δ_markov) * (M_base : ℝ) + B_shalf_add) := h1
          _ = (28 * ε_slice / δ_markov) * ((L : ℝ) * (P.p : ℝ) * (M_base : ℝ)) +
                2 * (L : ℝ) * (P.p : ℝ) * B_shalf_add := by ring
          _ ≤ (28 * ε_slice / δ_markov) * (n : ℝ) + 2 * (M : ℝ) * (P.p : ℝ) * B_shalf_add := add_le_add h2 h3
      have h3b : (28 * ε_slice / δ_markov) * (n : ℝ) * (32 * P.β₁ / c_Dcap) ≤ c_trim * (n : ℝ) / 32 := by
        have hcoef : (28 * ε_slice / δ_markov) * (32 * P.β₁ / c_Dcap) ≤ c_trim / 32 := by
          have h1 : ε_slice * (32000 * P.β₁) ≤ c_trim * c_Dcap * δ_markov := by
            have := (le_div_iff₀ (by positivity : 0 < 32000 * P.β₁)).mp hε_slice_trim3
            linarith only [this]
          rw [div_mul_div_comm, div_le_iff₀ (mul_pos hδm_pos hc_Dcap_pos)]
          have hEq : c_trim / 32 * (δ_markov * c_Dcap) = c_trim * c_Dcap * δ_markov / 32 := by ring
          rw [hEq]
          calc 28 * ε_slice * (32 * P.β₁)
              = (896 / 1000) * (ε_slice * (1000 * P.β₁)) := by ring
            _ ≤ ε_slice * (1000 * P.β₁) := by
                have hpos : 0 ≤ ε_slice * (1000 * P.β₁) := by positivity
                linarith only [hpos]
            _ = (ε_slice * (32000 * P.β₁)) / 32 := by ring
            _ ≤ (c_trim * c_Dcap * δ_markov) / 32 := div_le_div_of_nonneg_right h1 (by norm_num)
        have := mul_le_mul_of_nonneg_right hcoef (le_of_lt hn_pos)
        linarith only [this]
      have h3c : 2 * (M : ℝ) * (P.p : ℝ) * B_shalf_add * (32 * P.β₁ / c_Dcap) ≤ c_trim * (n : ℝ) / 32 := by
        have hceil : 2048 * (M : ℝ) * (P.p : ℝ) * B_shalf_add * P.β₁ / (c_trim * c_Dcap) ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) hn_b4)
        have h1 : 2048 * (M : ℝ) * (P.p : ℝ) * B_shalf_add * P.β₁ ≤ c_trim * c_Dcap * (n : ℝ) := by
          have := (div_le_iff₀ (mul_pos hc_trim_pos hc_Dcap_pos)).mp hceil
          linarith only [this]
        have hEq : 2 * (M : ℝ) * (P.p : ℝ) * B_shalf_add * (32 * P.β₁ / c_Dcap) =
            (2048 * (M : ℝ) * (P.p : ℝ) * B_shalf_add * P.β₁) / (32 * c_Dcap) := by ring
        rw [hEq, div_le_iff₀ (by positivity : (0 : ℝ) < 32 * c_Dcap)]
        have hEq2 : c_trim * (n : ℝ) / 32 * (32 * c_Dcap) = c_trim * c_Dcap * (n : ℝ) := by ring
        rw [hEq2]; exact h1
      have := mul_le_mul_of_nonneg_right h2s (by positivity : 0 ≤ 32 * P.β₁ / c_Dcap)
      linarith only [h3a, h3b, h3c, this]
    -- Term 4: kap ≤ c_trim * n / 16
    have ht4 : (kap : ℝ) ≤ c_trim * (n : ℝ) / 16 := by
      have hkap_ub : (kap : ℝ) ≤ (M_base : ℝ) := by
        have h1 : (kap : ℝ) ≤ P.β₁ * (m_trim : ℝ) := hkap_le.trans (mul_le_mul_of_nonneg_right hc_kap_le_β₁ (by positivity))
        have h2 : P.β₁ * (m_trim : ℝ) ≤ 1 * (M_base : ℝ) :=
          mul_le_mul (le_of_lt hβ₁1) hm_trim_le_Mbase (by positivity) (by norm_num)
        linarith only [h1, h2]
      have hL_ge : 16 / c_trim ≤ (L : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hM'_L)
      have h1 : (16 / c_trim) * (M_base : ℝ) ≤ (L : ℝ) * (M_base : ℝ) :=
        mul_le_mul_of_nonneg_right hL_ge (le_of_lt hM_base_pos)
      have h2 : (L : ℝ) * (M_base : ℝ) ≤ (n : ℝ) := by
        have hle : (L : ℝ) * (M_base : ℝ) ≤ (L : ℝ) * (P.p : ℝ) * (M_base : ℝ) := by
          have hnn : 0 ≤ (L : ℝ) * (M_base : ℝ) := by positivity
          nlinarith only [hp5_r, hnn]
        linarith only [hle, hLm_le_n]
      have h3 : 16 * (M_base : ℝ) ≤ c_trim * (n : ℝ) := by
        have : (16 / c_trim) * (M_base : ℝ) ≤ (n : ℝ) := h1.trans h2
        rw [div_mul_eq_mul_div, div_le_iff₀ hc_trim_pos] at this
        linarith only [this]
      linarith only [hkap_ub, h3]
    linarith only [ht1, ht2, ht3, ht4, hd_trim_ge_half]
  · -- hexc_small_base
    rw [hbase_uncov, hVcard]
    push_cast
    have hLm_le_n : (L : ℝ) * (P.p : ℝ) * (M_base : ℝ) ≤ (n : ℝ) := hLP_Mbase_le_n
    have h1 : (L : ℝ) * (P.p : ℝ) * (2 * (s_half : ℝ)) ≤ (P.epsBal / 2) * (n : ℝ) := by
      calc (L : ℝ) * (P.p : ℝ) * (2 * (s_half : ℝ))
          ≤ (L : ℝ) * (P.p : ℝ) * ((P.epsBal / 2) * (M_base : ℝ)) :=
            mul_le_mul_of_nonneg_left h2shalf_le (by positivity)
        _ = (P.epsBal / 2) * ((L : ℝ) * (P.p : ℝ) * (M_base : ℝ)) := by ring
        _ ≤ (P.epsBal / 2) * (n : ℝ) := mul_le_mul_of_nonneg_left hLm_le_n (by positivity)
    have h2 : (P.epsBal / 2) * (n : ℝ) ≤ (n : ℝ) / 4 := by
      have heps2 : P.epsBal ≤ 1 / 2 := by
        have h : P.epsBal ≤ η * α * ν / 1000 := by
          have : 0 ≤ P.β₁ + P.β₂ + P.dH3 + P.epsS + P.dH2 + P.εH2 + P.α'_42 + P.α_42 := by positivity
          linarith only [hV2_sum, this]
        have hprod : η * α * ν ≤ 1 := by
          have hαν : α * ν ≤ 1 := by nlinarith only [hα0, hα1, hν0, hντ, hτ1]
          nlinarith only [hη0, hη1, hαν]
        linarith only [h, hprod]
      nlinarith only [heps2, hn_pos]
    have h3 : 2 * ε_reg * (n : ℝ) ≤ (n : ℝ) / 4 := by nlinarith only [hεreg_16, hn_pos]
    linarith only [hPdiv_exc_le, h1, h2, h3]
  · -- hcnt_out_le
    intro a b
    push_cast
    have hcnt : ((Finset.univ.filter (fun i : Fin rp =>
        pPerm i (finRotate P.p (rShift i)) = a ∧ wHalf i = b)).card : ℝ) ≤
        ((r_base : ℝ) / (2 * (P.p : ℝ)) + 1) * ((P.p - 1 : ℕ) : ℝ) := by
      have h1 : ((Finset.univ.filter (fun i : Fin rp =>
          pPerm i (finRotate P.p (rShift i)) = a ∧ wHalf i = b)).card : ℝ) ≤
          (((r_base / (2 * P.p) + 1) * (P.p - 1) : ℕ) : ℝ) := by
        exact_mod_cast (hcnt_out_bounds a b).2
      push_cast at h1
      have hdiv : ((r_base / (2 * P.p) : ℕ) : ℝ) ≤ (r_base : ℝ) / (2 * (P.p : ℝ)) := by
        have := Nat.cast_div_le (m := r_base) (n := 2 * P.p) (α := ℝ)
        push_cast at this; exact this
      have hnn : (0 : ℝ) ≤ ((P.p - 1 : ℕ) : ℝ) := by positivity
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hdiv]) hnn)
    have hkap_ub : (kap : ℝ) ≤ P.β₁ * (M_base : ℝ) :=
      hkap_le.trans (mul_le_mul hc_kap_le_β₁ (by exact_mod_cast Nat.sub_le M_base (2 * s_half)) (by positivity) (le_of_lt hβ₁0))
    have hterm1 : ((r_base : ℝ) / (2 * (P.p : ℝ))) * ((P.p - 1 : ℕ) : ℝ) * (kap : ℝ) ≤
        (1 - η / 4) * (r : ℝ) / (2 * (P.p : ℝ)) := by
      have hEq : (r : ℝ) / (n : ℝ) - η_cut = (1 - η / 4) * ((r : ℝ) / (n : ℝ)) := by
        dsimp only [η_cut]; ring
      rw [hEq] at hr_base_le
      have hp1 : ((P.p - 1 : ℕ) : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast Nat.sub_le P.p 1
      have h1 : (r_base : ℝ) / (2 * (P.p : ℝ)) * ((P.p - 1 : ℕ) : ℝ) * (kap : ℝ) ≤
          (((1 - η / 4) * ((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁) / (2 * (P.p : ℝ))) * (P.p : ℝ) * (P.β₁ * (M_base : ℝ)) := by
        have h1η : 0 ≤ 1 - η / 4 := by linarith only [hη1]
        have ha : (r_base : ℝ) / (2 * (P.p : ℝ)) ≤ ((1 - η / 4) * ((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁) / (2 * (P.p : ℝ)) :=
          div_le_div_of_nonneg_right hr_base_le (by positivity)
        have hb := mul_le_mul ha hp1 (by positivity) (by positivity)
        exact mul_le_mul hb hkap_ub (by positivity) (by positivity)
      have hEq2 : (((1 - η / 4) * ((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁) / (2 * (P.p : ℝ))) * (P.p : ℝ) * (P.β₁ * (M_base : ℝ)) =
          ((1 - η / 4) * (r : ℝ) / (2 * (P.p : ℝ))) * (((L : ℝ) * (m_div : ℝ)) / (n : ℝ)) := by
        rw [hM_base_r]; field_simp [ne_of_gt hβ₁0, ne_of_gt hp_r, ne_of_gt hn_pos]; ring
      rw [hEq2] at h1
      have hLm_le : ((L : ℝ) * (m_div : ℝ)) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; exact hLm_div_le_n
      have h2 : ((1 - η / 4) * (r : ℝ) / (2 * (P.p : ℝ))) * (((L : ℝ) * (m_div : ℝ)) / (n : ℝ)) ≤
          (1 - η / 4) * (r : ℝ) / (2 * (P.p : ℝ)) := by
        have hnn : 0 ≤ (1 - η / 4) * (r : ℝ) / (2 * (P.p : ℝ)) := by
          have : 0 ≤ 1 - η / 4 := by linarith only [hη1]
          positivity
        nlinarith only [hLm_le, hnn]
      linarith only [h1, h2]
    have hterm2 : ((P.p - 1 : ℕ) : ℝ) * (kap : ℝ) ≤ (η / 32) * (r : ℝ) / (2 * (P.p : ℝ)) := by
      have hp1 : ((P.p - 1 : ℕ) : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast Nat.sub_le P.p 1
      have h1 : ((P.p - 1 : ℕ) : ℝ) * (kap : ℝ) ≤ (P.p : ℝ) * (M_base : ℝ) := by
        have : (kap : ℝ) ≤ (M_base : ℝ) :=
          hkap_ub.trans (by have hβ1' : P.β₁ ≤ 1 := le_of_lt hβ₁1; nlinarith only [hβ1', hM_base_pos])
        exact mul_le_mul hp1 this (by positivity) (by positivity)
      have hL_ge : 64 * (P.p : ℝ) / (η * α) ≤ (L : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hM'_L)
      have hLM_le : (L : ℝ) * ((P.p : ℝ) * (M_base : ℝ)) ≤ (n : ℝ) := by
        rw [← mul_assoc]; exact hLP_Mbase_le_n
      have h2 : (64 * (P.p : ℝ) / (η * α)) * ((P.p : ℝ) * (M_base : ℝ)) ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_right hL_ge (by positivity)).trans hLM_le
      have h3 : (P.p : ℝ) * (M_base : ℝ) ≤ (η * α * (n : ℝ)) / (64 * (P.p : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have := (div_le_iff₀ (mul_pos hη0 hα0)).mp (by rw [← div_mul_eq_mul_div]; exact h2 : (64 * (P.p : ℝ) * ((P.p : ℝ) * (M_base : ℝ))) / (η * α) ≤ (n : ℝ))
        linarith only [this]
      have h4 : (η * α * (n : ℝ)) / (64 * (P.p : ℝ)) ≤ (η / 32) * (r : ℝ) / (2 * (P.p : ℝ)) := by
        have hEq : (η * α * (n : ℝ)) / (64 * (P.p : ℝ)) = (η / 32) * (α * (n : ℝ)) / (2 * (P.p : ℝ)) := by ring
        rw [hEq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_lb (by positivity)) (by positivity)
      linarith only [h1, h3, h4]
    have hprod : ((Finset.univ.filter (fun i : Fin rp =>
        pPerm i (finRotate P.p (rShift i)) = a ∧ wHalf i = b)).card : ℝ) * (kap : ℝ) ≤
        (1 - η / 4 + η / 32) * (r : ℝ) / (2 * (P.p : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hcnt (by positivity : (0 : ℝ) ≤ (kap : ℝ))
      have hEq : ((r_base : ℝ) / (2 * (P.p : ℝ)) + 1) * ((P.p - 1 : ℕ) : ℝ) * (kap : ℝ) =
          (r_base : ℝ) / (2 * (P.p : ℝ)) * ((P.p - 1 : ℕ) : ℝ) * (kap : ℝ) + ((P.p - 1 : ℕ) : ℝ) * (kap : ℝ) := by ring
      have hEq2 : (1 - η / 4) * (r : ℝ) / (2 * (P.p : ℝ)) + (η / 32) * (r : ℝ) / (2 * (P.p : ℝ)) =
          (1 - η / 4 + η / 32) * (r : ℝ) / (2 * (P.p : ℝ)) := by ring
      linarith only [h1, hEq, hEq2, hterm1, hterm2]
    have hrhs : (1 - η / 4 + η / 32) * (r : ℝ) / (2 * (P.p : ℝ)) ≤ (1 - η / 8) * (dMinRem : ℝ) := by
      have h1 : (1 - η / 8) * ((1 - η / 32) * (r : ℝ) / (2 * (P.p : ℝ))) ≤ (1 - η / 8) * (dMinRem : ℝ) :=
        mul_le_mul_of_nonneg_left hdMinRem_ge (by linarith only [hη1])
      have h2 : 1 - η / 4 + η / 32 ≤ (1 - η / 8) * (1 - η / 32) := by nlinarith only [hη0, hη1]
      have h3 : (1 - η / 4 + η / 32) * ((r : ℝ) / (2 * (P.p : ℝ))) ≤
          (1 - η / 8) * (1 - η / 32) * ((r : ℝ) / (2 * (P.p : ℝ))) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have hEqA : (1 - η / 4 + η / 32) * (r : ℝ) / (2 * (P.p : ℝ)) =
          (1 - η / 4 + η / 32) * ((r : ℝ) / (2 * (P.p : ℝ))) := by ring
      have hEqB : (1 - η / 8) * ((1 - η / 32) * (r : ℝ) / (2 * (P.p : ℝ))) =
          (1 - η / 8) * (1 - η / 32) * ((r : ℝ) / (2 * (P.p : ℝ))) := by ring
      linarith only [h1, h3, hEqA, hEqB]
    linarith only [hprod, hrhs]
  · -- hcnt_in_le (identical to hcnt_out_le using hcnt_in_bounds)
    intro a b
    push_cast
    have hcnt : ((Finset.univ.filter (fun i : Fin rp =>
        pPerm i (rShift i) = a ∧ wHalf i = b)).card : ℝ) ≤
        ((r_base : ℝ) / (2 * (P.p : ℝ)) + 1) * ((P.p - 1 : ℕ) : ℝ) := by
      have h1 : ((Finset.univ.filter (fun i : Fin rp =>
          pPerm i (rShift i) = a ∧ wHalf i = b)).card : ℝ) ≤
          (((r_base / (2 * P.p) + 1) * (P.p - 1) : ℕ) : ℝ) := by
        exact_mod_cast (hcnt_in_bounds a b).2
      push_cast at h1
      have hdiv : ((r_base / (2 * P.p) : ℕ) : ℝ) ≤ (r_base : ℝ) / (2 * (P.p : ℝ)) := by
        have := Nat.cast_div_le (m := r_base) (n := 2 * P.p) (α := ℝ)
        push_cast at this; exact this
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hdiv]) (by positivity))
    have hkap_ub : (kap : ℝ) ≤ P.β₁ * (M_base : ℝ) :=
      hkap_le.trans (mul_le_mul hc_kap_le_β₁ (by exact_mod_cast Nat.sub_le M_base (2 * s_half)) (by positivity) (le_of_lt hβ₁0))
    have hterm1 : ((r_base : ℝ) / (2 * (P.p : ℝ))) * ((P.p - 1 : ℕ) : ℝ) * (kap : ℝ) ≤
        (1 - η / 4) * (r : ℝ) / (2 * (P.p : ℝ)) := by
      have hEq : (r : ℝ) / (n : ℝ) - η_cut = (1 - η / 4) * ((r : ℝ) / (n : ℝ)) := by
        dsimp only [η_cut]; ring
      rw [hEq] at hr_base_le
      have hp1 : ((P.p - 1 : ℕ) : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast Nat.sub_le P.p 1
      have h1 : (r_base : ℝ) / (2 * (P.p : ℝ)) * ((P.p - 1 : ℕ) : ℝ) * (kap : ℝ) ≤
          (((1 - η / 4) * ((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁) / (2 * (P.p : ℝ))) * (P.p : ℝ) * (P.β₁ * (M_base : ℝ)) := by
        have h1η : 0 ≤ 1 - η / 4 := by linarith only [hη1]
        have ha : (r_base : ℝ) / (2 * (P.p : ℝ)) ≤ ((1 - η / 4) * ((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁) / (2 * (P.p : ℝ)) :=
          div_le_div_of_nonneg_right hr_base_le (by positivity)
        have hb := mul_le_mul ha hp1 (by positivity) (by positivity)
        exact mul_le_mul hb hkap_ub (by positivity) (by positivity)
      have hEq2 : (((1 - η / 4) * ((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁) / (2 * (P.p : ℝ))) * (P.p : ℝ) * (P.β₁ * (M_base : ℝ)) =
          ((1 - η / 4) * (r : ℝ) / (2 * (P.p : ℝ))) * (((L : ℝ) * (m_div : ℝ)) / (n : ℝ)) := by
        rw [hM_base_r]; field_simp [ne_of_gt hβ₁0, ne_of_gt hp_r, ne_of_gt hn_pos]; ring
      rw [hEq2] at h1
      have hLm_le : ((L : ℝ) * (m_div : ℝ)) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; exact hLm_div_le_n
      have h2 : ((1 - η / 4) * (r : ℝ) / (2 * (P.p : ℝ))) * (((L : ℝ) * (m_div : ℝ)) / (n : ℝ)) ≤
          (1 - η / 4) * (r : ℝ) / (2 * (P.p : ℝ)) := by
        have hnn : 0 ≤ (1 - η / 4) * (r : ℝ) / (2 * (P.p : ℝ)) := by
          have : 0 ≤ 1 - η / 4 := by linarith only [hη1]
          positivity
        nlinarith only [hLm_le, hnn]
      linarith only [h1, h2]
    have hterm2 : ((P.p - 1 : ℕ) : ℝ) * (kap : ℝ) ≤ (η / 32) * (r : ℝ) / (2 * (P.p : ℝ)) := by
      have hp1 : ((P.p - 1 : ℕ) : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast Nat.sub_le P.p 1
      have h1 : ((P.p - 1 : ℕ) : ℝ) * (kap : ℝ) ≤ (P.p : ℝ) * (M_base : ℝ) := by
        have : (kap : ℝ) ≤ (M_base : ℝ) :=
          hkap_ub.trans (by have hβ1' : P.β₁ ≤ 1 := le_of_lt hβ₁1; nlinarith only [hβ1', hM_base_pos])
        exact mul_le_mul hp1 this (by positivity) (by positivity)
      have hL_ge : 64 * (P.p : ℝ) / (η * α) ≤ (L : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hM'_L)
      have hLM_le : (L : ℝ) * ((P.p : ℝ) * (M_base : ℝ)) ≤ (n : ℝ) := by
        rw [← mul_assoc]; exact hLP_Mbase_le_n
      have h2 : (64 * (P.p : ℝ) / (η * α)) * ((P.p : ℝ) * (M_base : ℝ)) ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_right hL_ge (by positivity)).trans hLM_le
      have h3 : (P.p : ℝ) * (M_base : ℝ) ≤ (η * α * (n : ℝ)) / (64 * (P.p : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have := (div_le_iff₀ (mul_pos hη0 hα0)).mp (by rw [← div_mul_eq_mul_div]; exact h2 : (64 * (P.p : ℝ) * ((P.p : ℝ) * (M_base : ℝ))) / (η * α) ≤ (n : ℝ))
        linarith only [this]
      have h4 : (η * α * (n : ℝ)) / (64 * (P.p : ℝ)) ≤ (η / 32) * (r : ℝ) / (2 * (P.p : ℝ)) := by
        have hEq : (η * α * (n : ℝ)) / (64 * (P.p : ℝ)) = (η / 32) * (α * (n : ℝ)) / (2 * (P.p : ℝ)) := by ring
        rw [hEq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_lb (by positivity)) (by positivity)
      linarith only [h1, h3, h4]
    have hprod : ((Finset.univ.filter (fun i : Fin rp =>
        pPerm i (rShift i) = a ∧ wHalf i = b)).card : ℝ) * (kap : ℝ) ≤
        (1 - η / 4 + η / 32) * (r : ℝ) / (2 * (P.p : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hcnt (by positivity : (0 : ℝ) ≤ (kap : ℝ))
      have hEq : ((r_base : ℝ) / (2 * (P.p : ℝ)) + 1) * ((P.p - 1 : ℕ) : ℝ) * (kap : ℝ) =
          (r_base : ℝ) / (2 * (P.p : ℝ)) * ((P.p - 1 : ℕ) : ℝ) * (kap : ℝ) + ((P.p - 1 : ℕ) : ℝ) * (kap : ℝ) := by ring
      have hEq2 : (1 - η / 4) * (r : ℝ) / (2 * (P.p : ℝ)) + (η / 32) * (r : ℝ) / (2 * (P.p : ℝ)) =
          (1 - η / 4 + η / 32) * (r : ℝ) / (2 * (P.p : ℝ)) := by ring
      linarith only [h1, hEq, hEq2, hterm1, hterm2]
    have hrhs : (1 - η / 4 + η / 32) * (r : ℝ) / (2 * (P.p : ℝ)) ≤ (1 - η / 8) * (dMinRem : ℝ) := by
      have h1 : (1 - η / 8) * ((1 - η / 32) * (r : ℝ) / (2 * (P.p : ℝ))) ≤ (1 - η / 8) * (dMinRem : ℝ) :=
        mul_le_mul_of_nonneg_left hdMinRem_ge (by linarith only [hη1])
      have h2 : 1 - η / 4 + η / 32 ≤ (1 - η / 8) * (1 - η / 32) := by nlinarith only [hη0, hη1]
      have h3 : (1 - η / 4 + η / 32) * ((r : ℝ) / (2 * (P.p : ℝ))) ≤
          (1 - η / 8) * (1 - η / 32) * ((r : ℝ) / (2 * (P.p : ℝ))) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have hEqA : (1 - η / 4 + η / 32) * (r : ℝ) / (2 * (P.p : ℝ)) =
          (1 - η / 4 + η / 32) * ((r : ℝ) / (2 * (P.p : ℝ))) := by ring
      have hEqB : (1 - η / 8) * ((1 - η / 32) * (r : ℝ) / (2 * (P.p : ℝ))) =
          (1 - η / 8) * (1 - η / 32) * ((r : ℝ) / (2 * (P.p : ℝ))) := by ring
      linarith only [h1, h3, hEqA, hEqB]
    linarith only [hprod, hrhs]
  · -- hexc0_cap_out_base
    intro i
    rw [hbase_uncov]
    suffices hR :
        ((8 * (P_div.exc.card + L * P.p * (2 * s_half)) : ℕ) : ℝ) ≤
        ((Finset.univ.filter (fun j : Fin rp =>
          pPerm j (finRotate P.p (rShift j)) = pPerm i (finRotate P.p (rShift i)) ∧
          wHalf j = wHalf i)).card * D_cap : ℕ) by
      exact_mod_cast hR
    push_cast
    -- Upper bound LHS ≤ c_exc0 * n
    have hLm_le_n : (L : ℝ) * (P.p : ℝ) * (M_base : ℝ) ≤ (n : ℝ) := hLP_Mbase_le_n
    have hlhs : 8 * ((P_div.exc.card : ℝ) + (L : ℝ) * (P.p : ℝ) * (2 * (s_half : ℝ))) ≤ c_exc0 * (n : ℝ) := by
      have h1 : 8 * (P_div.exc.card : ℝ) ≤ c_exc0 * (n : ℝ) / 4 := by
        have : 16 * ε_reg ≤ c_exc0 / 4 := by linarith only [hεreg_exc0]
        have := mul_le_mul_of_nonneg_right this (le_of_lt hn_pos)
        linarith only [this, hPdiv_exc_le]
      have h2s := mul_le_mul_of_nonneg_left hs_half_ub (by positivity : 0 ≤ 16 * (L : ℝ) * (P.p : ℝ))
      have h2a : (224 * ε_slice / δ_markov) * ((L : ℝ) * (P.p : ℝ) * (M_base : ℝ)) ≤ c_exc0 * (n : ℝ) / 4 := by
        have hcoef : 224 * ε_slice / δ_markov ≤ c_exc0 / 4 := by
          rw [div_le_iff₀ hδm_pos]
          have hEq : c_exc0 / 4 * δ_markov = c_exc0 * δ_markov / 4 := by ring
          rw [hEq]
          have hnn : 0 ≤ c_exc0 * δ_markov := by positivity
          linarith only [hε_slice_exc0, hnn]
        have := mul_le_mul hcoef hLm_le_n (by positivity) (by positivity)
        linarith only [this]
      have h2b : 16 * (L : ℝ) * (P.p : ℝ) * B_shalf_add ≤ c_exc0 * (n : ℝ) / 4 := by
        have hceil : 64 * (M : ℝ) * (P.p : ℝ) * B_shalf_add /
            (min c_exc0 (min c_trim (η * α / (64 * (P.p : ℝ))))) ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_b4)
        have hmin_pos : 0 < min c_exc0 (min c_trim (η * α / (64 * (P.p : ℝ)))) :=
          lt_min hc_exc0_pos (lt_min hc_trim_pos (by positivity))
        have h2 := (div_le_iff₀ hmin_pos).mp hceil
        have h3 : 64 * (M : ℝ) * (P.p : ℝ) * B_shalf_add ≤ c_exc0 * (n : ℝ) :=
          h2.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hn_pos)).trans (by rw [mul_comm]))
        have h4 : 16 * (L : ℝ) * (P.p : ℝ) * B_shalf_add ≤ 16 * (M : ℝ) * (P.p : ℝ) * B_shalf_add := by
          have hLP : (L : ℝ) * (P.p : ℝ) ≤ (M : ℝ) * (P.p : ℝ) := mul_le_mul_of_nonneg_right hL_le_M_r (le_of_lt hp_r)
          nlinarith only [hLP, hB_shalf_pos]
        calc 16 * (L : ℝ) * (P.p : ℝ) * B_shalf_add
            ≤ 16 * (M : ℝ) * (P.p : ℝ) * B_shalf_add := h4
          _ = (64 * (M : ℝ) * (P.p : ℝ) * B_shalf_add) / 4 := by ring
          _ ≤ (c_exc0 * (n : ℝ)) / 4 := div_le_div_of_nonneg_right h3 (by norm_num)
      have hEq : 16 * (L : ℝ) * (P.p : ℝ) * ((14 * ε_slice / δ_markov) * (M_base : ℝ) + B_shalf_add) =
          (224 * ε_slice / δ_markov) * ((L : ℝ) * (P.p : ℝ) * (M_base : ℝ)) +
            16 * (L : ℝ) * (P.p : ℝ) * B_shalf_add := by ring
      have hEq2 : 8 * ((P_div.exc.card : ℝ) + (L : ℝ) * (P.p : ℝ) * (2 * (s_half : ℝ))) =
          8 * (P_div.exc.card : ℝ) + 16 * (L : ℝ) * (P.p : ℝ) * (s_half : ℝ) := by ring
      linarith only [h1, h2s, h2a, h2b, hEq, hEq2]
    -- Lower bound RHS ≥ c_exc0 * n
    have hcnt_lo : (α / (16 * P.β₁)) * (L : ℝ) ≤
        ((Finset.univ.filter (fun j : Fin rp =>
          pPerm j (finRotate P.p (rShift j)) = pPerm i (finRotate P.p (rShift i)) ∧
          wHalf j = wHalf i)).card : ℝ) := by
      have h1 : (((r_base / (2 * P.p)) * (P.p - 1) : ℕ) : ℝ) ≤
          ((Finset.univ.filter (fun j : Fin rp =>
            pPerm j (finRotate P.p (rShift j)) = pPerm i (finRotate P.p (rShift i)) ∧
            wHalf j = wHalf i)).card : ℝ) := by
        exact_mod_cast (hcnt_out_bounds _ _).1
      push_cast at h1
      have hrb : α * (L : ℝ) / (2 * P.β₁) ≤ (r_base : ℝ) := by
        have hEq : (r : ℝ) / (n : ℝ) - η_cut = (1 - η / 4) * ((r : ℝ) / (n : ℝ)) := by
          dsimp only [η_cut]; ring
        rw [hEq] at hr_base_ge
        have hαr : (3 / 4) * α ≤ (1 - η / 4) * ((r : ℝ) / (n : ℝ)) := by
          have hαrn : α ≤ (r : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hr_lb
          nlinarith only [hαrn, hα0, hη1]
        have hL16 : 16 * (P.p : ℝ) / α ≤ (L : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM'_L)
        have h16 : 16 * (P.p : ℝ) ≤ α * (L : ℝ) := by
          have := (div_le_iff₀ hα0).mp hL16; linarith only [this]
        have h1_le : 1 ≤ α * (L : ℝ) / (4 * P.β₁) := by
          rw [le_div_iff₀ (by positivity)]
          have hβ1' : P.β₁ ≤ 1 := le_of_lt hβ₁1
          nlinarith only [h16, hp5_r, hβ1']
        have hmul : (3 / 4) * α * (L : ℝ) / P.β₁ ≤ (1 - η / 4) * ((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hαr (le_of_lt hL_r)) (le_of_lt hβ₁0)
        have hEq2 : (3 / 4) * α * (L : ℝ) / P.β₁ - α * (L : ℝ) / (4 * P.β₁) = α * (L : ℝ) / (2 * P.β₁) := by ring
        linarith only [hr_base_ge, hmul, h1_le, hEq2]
      have hdiv_ge : (r_base : ℝ) / (2 * (P.p : ℝ)) - 1 ≤ ((r_base / (2 * P.p) : ℕ) : ℝ) := by
        have := Nat.div_add_mod r_base (2 * P.p)
        have hmod : r_base % (2 * P.p) < 2 * P.p := Nat.mod_lt _ (by omega)
        have h1r : (2 * (P.p : ℝ)) * ((r_base / (2 * P.p) : ℕ) : ℝ) + ((r_base % (2 * P.p) : ℕ) : ℝ) = (r_base : ℝ) := by
          exact_mod_cast this
        have hmr : ((r_base % (2 * P.p) : ℕ) : ℝ) < 2 * (P.p : ℝ) := by exact_mod_cast hmod
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        linarith only [h1r, hmr]
      have hdiv_lo : α * (L : ℝ) / (8 * (P.p : ℝ) * P.β₁) ≤ ((r_base / (2 * P.p) : ℕ) : ℝ) := by
        have hL16 : 16 * (P.p : ℝ) / α ≤ (L : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM'_L)
        have h16 : 16 * (P.p : ℝ) ≤ α * (L : ℝ) := by
          have := (div_le_iff₀ hα0).mp hL16; linarith only [this]
        have h1_le : 1 ≤ α * (L : ℝ) / (8 * (P.p : ℝ) * P.β₁) := by
          rw [le_div_iff₀ (by positivity)]
          have hβ1' : P.β₁ ≤ 1 := le_of_lt hβ₁1
          nlinarith only [h16, hp5_r, hβ1']
        have hrb_div : α * (L : ℝ) / (4 * (P.p : ℝ) * P.β₁) ≤ (r_base : ℝ) / (2 * (P.p : ℝ)) := by
          have := div_le_div_of_nonneg_right hrb (by positivity : (0 : ℝ) ≤ 2 * (P.p : ℝ))
          have hEq : α * (L : ℝ) / (2 * P.β₁) / (2 * (P.p : ℝ)) = α * (L : ℝ) / (4 * (P.p : ℝ) * P.β₁) := by ring
          linarith only [this, hEq]
        have hEq2 : α * (L : ℝ) / (4 * (P.p : ℝ) * P.β₁) - α * (L : ℝ) / (8 * (P.p : ℝ) * P.β₁) =
            α * (L : ℝ) / (8 * (P.p : ℝ) * P.β₁) := by ring
        linarith only [hdiv_ge, hrb_div, h1_le, hEq2]
      have hp1_ge : (P.p : ℝ) / 2 ≤ ((P.p - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; simp; linarith only [hp5_r]
      have hmul := mul_le_mul hdiv_lo hp1_ge (by positivity) (by positivity)
      have hEq : (α * (L : ℝ) / (8 * (P.p : ℝ) * P.β₁)) * ((P.p : ℝ) / 2) = (α / (16 * P.β₁)) * (L : ℝ) := by
        field_simp [ne_of_gt hp_r, ne_of_gt hβ₁0]; ring
      linarith only [h1, hmul, hEq]
    have hrhs : c_exc0 * (n : ℝ) ≤
        ((Finset.univ.filter (fun j : Fin rp =>
          pPerm j (finRotate P.p (rShift j)) = pPerm i (finRotate P.p (rShift i)) ∧
          wHalf j = wHalf i)).card : ℝ) * (D_cap : ℝ) := by
      have h1 := mul_le_mul hcnt_lo hDcap_ge_quarter (by positivity) (by positivity)
      have hLM_ge : (n : ℝ) / (2 * (P.p : ℝ)) ≤ (L : ℝ) * (M_base : ℝ) := by
        rw [hM_base_r, mul_div_assoc', ← div_div, div_le_div_iff_of_pos_right hp_r]
        exact hLm_div_ge
      have h2 : ((α / (16 * P.β₁)) * (L : ℝ)) * (c_Dcap * (M_base : ℝ) / 4) =
          (α * c_Dcap / (64 * P.β₁)) * ((L : ℝ) * (M_base : ℝ)) := by ring
      have h3 : c_exc0 * (n : ℝ) = (α * c_Dcap / (64 * P.β₁)) * ((n : ℝ) / (2 * (P.p : ℝ))) := by
        dsimp only [c_exc0]; ring
      have h4 := mul_le_mul_of_nonneg_left hLM_ge (by positivity : 0 ≤ α * c_Dcap / (64 * P.β₁))
      linarith only [h1, h2, h3, h4]
    linarith only [hlhs, hrhs]
  · -- hexc0_cap_in_base (identical to hexc0_cap_out_base using hcnt_in_bounds)
    intro i
    rw [hbase_uncov]
    suffices hR :
        ((8 * (P_div.exc.card + L * P.p * (2 * s_half)) : ℕ) : ℝ) ≤
        ((Finset.univ.filter (fun j : Fin rp =>
          pPerm j (rShift j) = pPerm i (rShift i) ∧ wHalf j = wHalf i)).card * D_cap : ℕ) by
      exact_mod_cast hR
    push_cast
    have hLm_le_n : (L : ℝ) * (P.p : ℝ) * (M_base : ℝ) ≤ (n : ℝ) := hLP_Mbase_le_n
    have hlhs : 8 * ((P_div.exc.card : ℝ) + (L : ℝ) * (P.p : ℝ) * (2 * (s_half : ℝ))) ≤ c_exc0 * (n : ℝ) := by
      have h1 : 8 * (P_div.exc.card : ℝ) ≤ c_exc0 * (n : ℝ) / 4 := by
        have : 16 * ε_reg ≤ c_exc0 / 4 := by linarith only [hεreg_exc0]
        have := mul_le_mul_of_nonneg_right this (le_of_lt hn_pos)
        linarith only [this, hPdiv_exc_le]
      have h2s := mul_le_mul_of_nonneg_left hs_half_ub (by positivity : 0 ≤ 16 * (L : ℝ) * (P.p : ℝ))
      have h2a : (224 * ε_slice / δ_markov) * ((L : ℝ) * (P.p : ℝ) * (M_base : ℝ)) ≤ c_exc0 * (n : ℝ) / 4 := by
        have hcoef : 224 * ε_slice / δ_markov ≤ c_exc0 / 4 := by
          rw [div_le_iff₀ hδm_pos]
          have hEq : c_exc0 / 4 * δ_markov = c_exc0 * δ_markov / 4 := by ring
          rw [hEq]
          have hnn : 0 ≤ c_exc0 * δ_markov := by positivity
          linarith only [hε_slice_exc0, hnn]
        have := mul_le_mul hcoef hLm_le_n (by positivity) (by positivity)
        linarith only [this]
      have h2b : 16 * (L : ℝ) * (P.p : ℝ) * B_shalf_add ≤ c_exc0 * (n : ℝ) / 4 := by
        have hceil : 64 * (M : ℝ) * (P.p : ℝ) * B_shalf_add /
            (min c_exc0 (min c_trim (η * α / (64 * (P.p : ℝ))))) ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_b4)
        have hmin_pos : 0 < min c_exc0 (min c_trim (η * α / (64 * (P.p : ℝ)))) :=
          lt_min hc_exc0_pos (lt_min hc_trim_pos (by positivity))
        have h2 := (div_le_iff₀ hmin_pos).mp hceil
        have h3 : 64 * (M : ℝ) * (P.p : ℝ) * B_shalf_add ≤ c_exc0 * (n : ℝ) :=
          h2.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hn_pos)).trans (by rw [mul_comm]))
        have h4 : 16 * (L : ℝ) * (P.p : ℝ) * B_shalf_add ≤ 16 * (M : ℝ) * (P.p : ℝ) * B_shalf_add := by
          have hLP : (L : ℝ) * (P.p : ℝ) ≤ (M : ℝ) * (P.p : ℝ) := mul_le_mul_of_nonneg_right hL_le_M_r (le_of_lt hp_r)
          nlinarith only [hLP, hB_shalf_pos]
        calc 16 * (L : ℝ) * (P.p : ℝ) * B_shalf_add
            ≤ 16 * (M : ℝ) * (P.p : ℝ) * B_shalf_add := h4
          _ = (64 * (M : ℝ) * (P.p : ℝ) * B_shalf_add) / 4 := by ring
          _ ≤ (c_exc0 * (n : ℝ)) / 4 := div_le_div_of_nonneg_right h3 (by norm_num)
      have hEq : 16 * (L : ℝ) * (P.p : ℝ) * ((14 * ε_slice / δ_markov) * (M_base : ℝ) + B_shalf_add) =
          (224 * ε_slice / δ_markov) * ((L : ℝ) * (P.p : ℝ) * (M_base : ℝ)) +
            16 * (L : ℝ) * (P.p : ℝ) * B_shalf_add := by ring
      have hEq2 : 8 * ((P_div.exc.card : ℝ) + (L : ℝ) * (P.p : ℝ) * (2 * (s_half : ℝ))) =
          8 * (P_div.exc.card : ℝ) + 16 * (L : ℝ) * (P.p : ℝ) * (s_half : ℝ) := by ring
      linarith only [h1, h2s, h2a, h2b, hEq, hEq2]
    have hcnt_lo : (α / (16 * P.β₁)) * (L : ℝ) ≤
        ((Finset.univ.filter (fun j : Fin rp =>
          pPerm j (rShift j) = pPerm i (rShift i) ∧ wHalf j = wHalf i)).card : ℝ) := by
      have h1 : (((r_base / (2 * P.p)) * (P.p - 1) : ℕ) : ℝ) ≤
          ((Finset.univ.filter (fun j : Fin rp =>
            pPerm j (rShift j) = pPerm i (rShift i) ∧ wHalf j = wHalf i)).card : ℝ) := by
        exact_mod_cast (hcnt_in_bounds _ _).1
      push_cast at h1
      have hrb : α * (L : ℝ) / (2 * P.β₁) ≤ (r_base : ℝ) := by
        have hEq : (r : ℝ) / (n : ℝ) - η_cut = (1 - η / 4) * ((r : ℝ) / (n : ℝ)) := by
          dsimp only [η_cut]; ring
        rw [hEq] at hr_base_ge
        have hαr : (3 / 4) * α ≤ (1 - η / 4) * ((r : ℝ) / (n : ℝ)) := by
          have hαrn : α ≤ (r : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hr_lb
          nlinarith only [hαrn, hα0, hη1]
        have hL16 : 16 * (P.p : ℝ) / α ≤ (L : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM'_L)
        have h16 : 16 * (P.p : ℝ) ≤ α * (L : ℝ) := by
          have := (div_le_iff₀ hα0).mp hL16; linarith only [this]
        have h1_le : 1 ≤ α * (L : ℝ) / (4 * P.β₁) := by
          rw [le_div_iff₀ (by positivity)]
          have hβ1' : P.β₁ ≤ 1 := le_of_lt hβ₁1
          nlinarith only [h16, hp5_r, hβ1']
        have hmul : (3 / 4) * α * (L : ℝ) / P.β₁ ≤ (1 - η / 4) * ((r : ℝ) / (n : ℝ)) * (L : ℝ) / P.β₁ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hαr (le_of_lt hL_r)) (le_of_lt hβ₁0)
        have hEq2 : (3 / 4) * α * (L : ℝ) / P.β₁ - α * (L : ℝ) / (4 * P.β₁) = α * (L : ℝ) / (2 * P.β₁) := by ring
        linarith only [hr_base_ge, hmul, h1_le, hEq2]
      have hdiv_ge : (r_base : ℝ) / (2 * (P.p : ℝ)) - 1 ≤ ((r_base / (2 * P.p) : ℕ) : ℝ) := by
        have := Nat.div_add_mod r_base (2 * P.p)
        have hmod : r_base % (2 * P.p) < 2 * P.p := Nat.mod_lt _ (by omega)
        have h1r : (2 * (P.p : ℝ)) * ((r_base / (2 * P.p) : ℕ) : ℝ) + ((r_base % (2 * P.p) : ℕ) : ℝ) = (r_base : ℝ) := by
          exact_mod_cast this
        have hmr : ((r_base % (2 * P.p) : ℕ) : ℝ) < 2 * (P.p : ℝ) := by exact_mod_cast hmod
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        linarith only [h1r, hmr]
      have hdiv_lo : α * (L : ℝ) / (8 * (P.p : ℝ) * P.β₁) ≤ ((r_base / (2 * P.p) : ℕ) : ℝ) := by
        have hL16 : 16 * (P.p : ℝ) / α ≤ (L : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM'_L)
        have h16 : 16 * (P.p : ℝ) ≤ α * (L : ℝ) := by
          have := (div_le_iff₀ hα0).mp hL16; linarith only [this]
        have h1_le : 1 ≤ α * (L : ℝ) / (8 * (P.p : ℝ) * P.β₁) := by
          rw [le_div_iff₀ (by positivity)]
          have hβ1' : P.β₁ ≤ 1 := le_of_lt hβ₁1
          nlinarith only [h16, hp5_r, hβ1']
        have hrb_div : α * (L : ℝ) / (4 * (P.p : ℝ) * P.β₁) ≤ (r_base : ℝ) / (2 * (P.p : ℝ)) := by
          have := div_le_div_of_nonneg_right hrb (by positivity : (0 : ℝ) ≤ 2 * (P.p : ℝ))
          have hEq : α * (L : ℝ) / (2 * P.β₁) / (2 * (P.p : ℝ)) = α * (L : ℝ) / (4 * (P.p : ℝ) * P.β₁) := by ring
          linarith only [this, hEq]
        have hEq2 : α * (L : ℝ) / (4 * (P.p : ℝ) * P.β₁) - α * (L : ℝ) / (8 * (P.p : ℝ) * P.β₁) =
            α * (L : ℝ) / (8 * (P.p : ℝ) * P.β₁) := by ring
        linarith only [hdiv_ge, hrb_div, h1_le, hEq2]
      have hp1_ge : (P.p : ℝ) / 2 ≤ ((P.p - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; simp; linarith only [hp5_r]
      have hmul := mul_le_mul hdiv_lo hp1_ge (by positivity) (by positivity)
      have hEq : (α * (L : ℝ) / (8 * (P.p : ℝ) * P.β₁)) * ((P.p : ℝ) / 2) = (α / (16 * P.β₁)) * (L : ℝ) := by
        field_simp [ne_of_gt hp_r, ne_of_gt hβ₁0]; ring
      linarith only [h1, hmul, hEq]
    have hrhs : c_exc0 * (n : ℝ) ≤
        ((Finset.univ.filter (fun j : Fin rp =>
          pPerm j (rShift j) = pPerm i (rShift i) ∧ wHalf j = wHalf i)).card : ℝ) * (D_cap : ℝ) := by
      have h1 := mul_le_mul hcnt_lo hDcap_ge_quarter (by positivity) (by positivity)
      have hLM_ge : (n : ℝ) / (2 * (P.p : ℝ)) ≤ (L : ℝ) * (M_base : ℝ) := by
        rw [hM_base_r, mul_div_assoc', ← div_div, div_le_div_iff_of_pos_right hp_r]
        exact hLm_div_ge
      have h2 : ((α / (16 * P.β₁)) * (L : ℝ)) * (c_Dcap * (M_base : ℝ) / 4) =
          (α * c_Dcap / (64 * P.β₁)) * ((L : ℝ) * (M_base : ℝ)) := by ring
      have h3 : c_exc0 * (n : ℝ) = (α * c_Dcap / (64 * P.β₁)) * ((n : ℝ) / (2 * (P.p : ℝ))) := by
        dsimp only [c_exc0]; ring
      have h4 := mul_le_mul_of_nonneg_left hLM_ge (by positivity : 0 ≤ α * c_Dcap / (64 * P.β₁))
      linarith only [h1, h2, h3, h4]
    linarith only [hlhs, hrhs]
  · -- hchernoff_kap: 8 * rp * n < exp((η/16)^2 * kap / 2)
    rw [hVcard]; push_cast
    have h1 : 8 * (rp : ℝ) * (n : ℝ) ≤ C_rp_lin * (n : ℝ) := by
      dsimp only [C_rp_lin]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp_ub (by norm_num)) (le_of_lt hn_pos)
    have hbig : 2 * C_rp_lin / c_exp_kap ^ 2 < (n : ℝ) := by
      have hceil : (Nat.ceil (2 * C_rp_lin / c_exp_kap ^ 2) + 1 : ℕ) ≤ n :=
        le_trans (le_max_left _ _) hn_b5
      have hceilr : (Nat.ceil (2 * C_rp_lin / c_exp_kap ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hceil
      have := Nat.le_ceil (2 * C_rp_lin / c_exp_kap ^ 2)
      linarith only [hceilr, this]
    have hexp := exp_gt_linear_const hc_exp_kap_pos hn_pos hbig
    have hkap_ge_n : c_kap * c_Mbase / 4 * (n : ℝ) ≤ (kap : ℝ) := by
      have h1' : c_kap * (M_base : ℝ) / 2 - 1 ≤ (kap : ℝ) := by nlinarith only [hkap_ge, hm_trim_ge_half, hc_kap_pos]
      have h2' : 1 ≤ c_kap * (M_base : ℝ) / 4 := by
        have hceil : 4 / (c_kap * c_Mbase) ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_b2)
        have ha : 4 ≤ c_kap * (c_Mbase * (n : ℝ)) := by
          have := (div_le_iff₀ (mul_pos hc_kap_pos hc_Mbase_pos)).mp hceil; linarith only [this]
        have hb : 4 ≤ c_kap * (M_base : ℝ) := ha.trans (mul_le_mul_of_nonneg_left hM_base_lb (le_of_lt hc_kap_pos))
        linarith only [hb]
      have h3' : c_kap * c_Mbase / 4 * (n : ℝ) ≤ c_kap * (M_base : ℝ) / 4 := by
        have := mul_le_mul_of_nonneg_left hM_base_lb (by positivity : 0 ≤ c_kap / 4)
        linarith only [this]
      linarith only [h1', h2', h3']
    have hexp_le : Real.exp (c_exp_kap * (n : ℝ)) ≤ Real.exp ((η / 16) ^ 2 * (kap : ℝ) / 2) := by
      refine Real.exp_le_exp.mpr ?_
      dsimp only [c_exp_kap]
      have := mul_le_mul_of_nonneg_left hkap_ge_n (by positivity : 0 ≤ (η / 16) ^ 2 / 2)
      linarith only [this]
    linarith only [h1, hexp, hexp_le]
  · -- hchernoff_cap: 8 * rp * n < exp(D_cap / 64)
    rw [hVcard]; push_cast
    have h1 : 8 * (rp : ℝ) * (n : ℝ) ≤ C_rp_lin * (n : ℝ) := by
      dsimp only [C_rp_lin]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp_ub (by norm_num)) (le_of_lt hn_pos)
    have hbig : 2 * C_rp_lin / c_exp_cap ^ 2 < (n : ℝ) := by
      have hceil : (Nat.ceil (2 * C_rp_lin / c_exp_cap ^ 2) + 1 : ℕ) ≤ n :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_b5
      have hceilr : (Nat.ceil (2 * C_rp_lin / c_exp_cap ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hceil
      have := Nat.le_ceil (2 * C_rp_lin / c_exp_cap ^ 2)
      linarith only [hceilr, this]
    have hexp := exp_gt_linear_const hc_exp_cap_pos hn_pos hbig
    have hDcap_ge_n : c_Dcap * c_Mbase / 4 * (n : ℝ) ≤ (D_cap : ℝ) := by
      have h1' := mul_le_mul_of_nonneg_left hM_base_lb (by positivity : 0 ≤ c_Dcap / 4)
      linarith only [h1', hDcap_ge_quarter]
    have hexp_le : Real.exp (c_exp_cap * (n : ℝ)) ≤ Real.exp ((D_cap : ℝ) / 64) := by
      refine Real.exp_le_exp.mpr ?_
      dsimp only [c_exp_cap]
      linarith only [hDcap_ge_n]
    linarith only [h1, hexp, hexp_le]

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.Main
