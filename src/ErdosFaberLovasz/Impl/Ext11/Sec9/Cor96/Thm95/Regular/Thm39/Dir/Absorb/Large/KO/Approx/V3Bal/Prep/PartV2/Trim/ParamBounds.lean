import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepPartV2Split

/-!
# Quantitative Parameter Bounds for `V3_BAL_PREP_PART_V2_TRIM`

Extracts the clean arithmetic consequences of `GoodS5ParamsV3Bal α τ ν η P` and
`RegBaseCertV3V2 V D α τ ν η r P m_min` used by `SliceTrimBuild` and `Main`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.ParamBounds

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoV2
open ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV3Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepPartV2Split

lemma finRotate_val {p : ℕ} (hp : 0 < p) (a : Fin p) :
    (finRotate p a).1 = (a.1 + 1) % p := by
  cases p with
  | zero => omega
  | succ p' =>
    cases p' with
    | zero =>
      fin_cases a
      simp
    | succ p'' =>
      rw [finRotate_succ_apply, Fin.val_add_one]
      split_ifs with h
      · have : a.1 = p'' + 1 := congrArg Fin.val h
        rw [this]; simp
      · have hne : a.1 ≠ p'' + 1 := fun h1 => h (Fin.ext h1)
        exact (Nat.mod_eq_of_lt (by omega)).symm

lemma finRotate_ne_self {p : ℕ} (hp : 2 ≤ p) (a : Fin p) : finRotate p a ≠ a := by
  intro h
  have h1 := congrArg Fin.val h
  rw [finRotate_val (by omega)] at h1
  by_cases ha : a.1 + 1 < p
  · rw [Nat.mod_eq_of_lt ha] at h1; omega
  · have : a.1 + 1 = p := by omega
    rw [this, Nat.mod_self] at h1; omega

section Params

variable {α τ ν η : ℝ} {P : S5Params}

lemma valid_of_goodV3 (hP : GoodS5ParamsV3Bal α τ ν η P) : ValidS5Params α τ ν η P :=
  hP.1.1.1

lemma p_ge_five (hP : GoodS5ParamsV3Bal α τ ν η P) : 5 ≤ P.p :=
  (valid_of_goodV3 hP).2.2.2.2.2.2.2.2.1

lemma alpha_pos (hP : GoodS5ParamsV3Bal α τ ν η P) : 0 < α :=
  (valid_of_goodV3 hP).1

lemma alpha_lt_one (hP : GoodS5ParamsV3Bal α τ ν η P) : α < 1 :=
  (valid_of_goodV3 hP).2.1

lemma nu_pos (hP : GoodS5ParamsV3Bal α τ ν η P) : 0 < ν :=
  (valid_of_goodV3 hP).2.2.2.2.1

lemma nu_lt_one (hP : GoodS5ParamsV3Bal α τ ν η P) : ν < 1 := by
  have h1 := (valid_of_goodV3 hP).2.2.2.1
  have h2 := (valid_of_goodV3 hP).2.2.2.2.2.1
  linarith

lemma eta_pos (hP : GoodS5ParamsV3Bal α τ ν η P) : 0 < η :=
  (valid_of_goodV3 hP).2.2.2.2.2.2.1

lemma eta_lt_one (hP : GoodS5ParamsV3Bal α τ ν η P) : η < 1 :=
  (valid_of_goodV3 hP).2.2.2.2.2.2.2.1

lemma tau_lt_deg (hP : GoodS5ParamsV3Bal α τ ν η P) : 3 * τ < 3 * α / 4 := by
  have hα := alpha_pos hP
  have hτα : τ ≤ α / 600 := hP.1.2.1
  linarith

lemma beta1_bounds (hP : GoodS5ParamsV3Bal α τ ν η P) : 0 < P.β₁ ∧ P.β₁ < 1 :=
  ⟨(valid_of_goodV3 hP).2.2.2.2.2.2.2.2.2.2.2.2.1,
   (valid_of_goodV3 hP).2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

lemma small_params_sum (hP : GoodS5ParamsV3Bal α τ ν η P) :
    P.β₁ + P.β₂ + P.dH3 + P.epsBal + P.epsS + P.dH2 + P.εH2 + P.α'_42 + P.α_42 ≤ 1 / 1000 := by
  have hsum := hP.1.2.2.2.2.2.2.2.2
  have hα0 := alpha_pos hP
  have hα1 := alpha_lt_one hP
  have hν0 := nu_pos hP
  have hν1 := nu_lt_one hP
  have hη0 := eta_pos hP
  have hη1 := eta_lt_one hP
  have h1 : η * α ≤ 1 := by nlinarith
  have hprod : η * α * ν ≤ 1 := by nlinarith
  linarith

lemma epsBal_le (hP : GoodS5ParamsV3Bal α τ ν η P) : P.epsBal ≤ 1 / 1000 := by
  have hv := valid_of_goodV3 hP
  have hsum := small_params_sum hP
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hβ₁, _, hdH3, _, hβ₂, _, _, _, _, _, _, _, _, _, hεS, _, _, _, _, hα'42, _, hα42, _, _, _, _, hεH2, _, hdH2, _, _⟩
  linarith

lemma alpha42_le (hP : GoodS5ParamsV3Bal α τ ν η P) :
    P.α'_42 ≤ 1 / 1000 ∧ P.α_42 ≤ 1 / 1000 := by
  have hv := valid_of_goodV3 hP
  have hsum := small_params_sum hP
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hβ₁, _, hdH3, _, hβ₂, _, _, hepsB, _, _, _, _, _, _, hεS, _, _, _, _, hα'42, _, hα42, _, _, _, _, hεH2, _, hdH2, _, _⟩
  exact ⟨by linarith, by linarith⟩

end Params

section CertBounds

variable {V : Type} [Fintype V] [DecidableEq V]
variable {D : Finset (V × V)} {α τ ν η : ℝ} {r : ℕ} {P : S5Params} {m_min : ℕ}

lemma kap_ge_100_Dcap (hP : GoodS5ParamsV3Bal α τ ν η P)
    (cert : RegBaseCertV3V2 V D α τ ν η r P m_min) :
    100 * cert.D_cap ≤ cert.kap := by
  have ⟨hα'42, hα42⟩ := alpha42_le hP
  have hDcap := cert.hD_cap_le
  have hDcap1 : (cert.D_cap : ℝ) ≤
      (P.α'_42 / 2) * (P.β₂ - eps12 P.epsBal) * ((cert.M_base - 2 * cert.s_half : ℕ) : ℝ) :=
    hDcap.trans (min_le_left _ _)
  have hkap_lo : (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) *
      ((cert.M_base - 2 * cert.s_half : ℕ) : ℝ) - 1 ≤ (cert.kap : ℝ) := by
    have := (abs_sub_le_iff.mp cert.hkap_approx).2
    linarith
  have hkap_lb := cert.hkap_lb
  have hX_nonneg : 0 ≤ (P.β₂ - eps12 P.epsBal) * ((cert.M_base - 2 * cert.s_half : ℕ) : ℝ) := by
    have hv := valid_of_goodV3 hP
    rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hβ2m, _, _⟩
    exact mul_nonneg hβ2m.le (Nat.cast_nonneg _)
  have h100R : (100 * cert.D_cap : ℝ) ≤ (cert.kap : ℝ) := by
    have h1 : (100 * cert.D_cap : ℝ) ≤
        (100 * (P.α'_42 / 2)) * ((P.β₂ - eps12 P.epsBal) *
          ((cert.M_base - 2 * cert.s_half : ℕ) : ℝ)) := by nlinarith
    have h2 : (100 * (P.α'_42 / 2)) ≤ (1 / 2) * (1 - P.α_42) := by linarith
    have h3 : (100 * (P.α'_42 / 2)) * ((P.β₂ - eps12 P.epsBal) *
          ((cert.M_base - 2 * cert.s_half : ℕ) : ℝ)) ≤
        (1 / 2) * ((1 - P.α_42) * (P.β₂ - eps12 P.epsBal) *
          ((cert.M_base - 2 * cert.s_half : ℕ) : ℝ)) := by
      have := mul_le_mul_of_nonneg_right h2 hX_nonneg
      linarith
    linarith
  exact_mod_cast h100R

lemma s_half_le_M_div_4000 (hP : GoodS5ParamsV3Bal α τ ν η P)
    (cert : RegBaseCertV3V2 V D α τ ν η r P m_min) :
    4000 * cert.s_half ≤ cert.M_base := by
  have heps := epsBal_le hP
  have hM_pos : (0 : ℝ) < (cert.M_base : ℝ) := by
    have := cert.hm_pos; exact_mod_cast (show 0 < cert.M_base by omega)
  have h1 : 4 * (cert.s_half : ℝ) / (cert.M_base : ℝ) ≤ 1 / 1000 := by
    have := cert.hsuper_eps
    have := cert.hε_slice_pos
    linarith
  have h2 : 4 * (cert.s_half : ℝ) ≤ (1 / 1000) * (cert.M_base : ℝ) := by
    rwa [div_le_iff₀ hM_pos] at h1
  have h3 : ((4000 * cert.s_half : ℕ) : ℝ) ≤ (cert.M_base : ℝ) := by
    push_cast; linarith
  exact_mod_cast h3

lemma m_div_2_ge_M_div_4 (hP : GoodS5ParamsV3Bal α τ ν η P)
    (cert : RegBaseCertV3V2 V D α τ ν η r P m_min) :
    cert.M_base / 4 ≤ (cert.M_base - 2 * cert.s_half) / 2 := by
  have h4000 := s_half_le_M_div_4000 hP cert
  omega

lemma four_eps_M_le_s_half (cert : RegBaseCertV3V2 V D α τ ν η r P m_min) :
    14 * cert.ε_slice * (cert.M_base : ℝ) ≤ (cert.s_half : ℝ) := by
  have hlb := cert.hs_half_lb
  have hε := cert.hε_slice_pos
  have hδ := cert.hδ_markov_pos
  have hδ1 := cert.hδ_markov_le1
  have hM : (0 : ℝ) ≤ (cert.M_base : ℝ) := Nat.cast_nonneg _
  have hdiv : 8 * cert.ε_slice ≤ 8 * cert.ε_slice / cert.δ_markov := by
    rw [le_div_iff₀ hδ]; nlinarith
  have hnat : (0 : ℝ) ≤ ((cert.rp * (cert.L * cert.L) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma eps_slice_le_delta_div_8000 (hP : GoodS5ParamsV3Bal α τ ν η P)
    (cert : RegBaseCertV3V2 V D α τ ν η r P m_min) :
    4 * cert.ε_slice ≤ cert.δ_markov / 8000 := by
  have h4000 := s_half_le_M_div_4000 hP cert
  have hM_pos : (0 : ℝ) < (cert.M_base : ℝ) := by
    have := cert.hm_pos; exact_mod_cast (show 0 < cert.M_base by omega)
  have hlb := cert.hs_half_lb
  have hε := cert.hε_slice_pos
  have hδ := cert.hδ_markov_pos
  have h1 : (8 * cert.ε_slice / cert.δ_markov) * (cert.M_base : ℝ) ≤ (cert.s_half : ℝ) := by
    have hnat : (0 : ℝ) ≤ ((cert.rp * (cert.L * cert.L) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h2 : (cert.s_half : ℝ) ≤ (cert.M_base : ℝ) / 4000 := by
    have : ((4000 * cert.s_half : ℕ) : ℝ) ≤ (cert.M_base : ℝ) := by exact_mod_cast h4000
    push_cast at this; linarith
  have h3 : 8 * cert.ε_slice / cert.δ_markov ≤ 1 / 4000 := by
    have : (8 * cert.ε_slice / cert.δ_markov) * (cert.M_base : ℝ) ≤ (1 / 4000) * (cert.M_base : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right this hM_pos
  rw [div_le_iff₀ hδ] at h3
  linarith

end CertBounds

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.ParamBounds
