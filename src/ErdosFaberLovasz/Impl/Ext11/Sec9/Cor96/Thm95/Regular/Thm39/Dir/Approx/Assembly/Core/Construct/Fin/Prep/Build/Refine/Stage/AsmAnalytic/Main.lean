import Mathlib
import ErdosFaberLovasz.Specs.SecFiveFinPrepRefineCoreSplit
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.Main
import ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.RightShift
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmAnalytic.Helpers

/-!
# Sections 5.1--5.2 (Osthus--Staden): analytic core without the Ore--Ryser inequality

Proves `ErdosFaberLovasz.Specs.SecFiveFinPrepRefineCoreSplit.AnalyticCoreStatement`:
from the mainline regularity kit (`regularity_kit_fixed`, i.e. Lemmas 3.3 and 3.5 of
Osthus--Staden), for every good parameter tuple `P`, requested `L_req, M_req, C ≥ 1`
and `ε_0 ∈ (0, P.β₁ / 100]`, every sufficiently large loopless `r`-regular robust
`(ν, τ')`-outexpander `D` with `r ≥ α n` yields a `PrepCoreAnalytic`:

* the degree-form diregularity partition of Lemma 3.3 with `k = L` clusters of
  common size `M_cl = m ≥ M_req` covering at least `98/100` of `V`;
* the reduced high-density digraph `R_red = reducedHighGraph ε d' P G'` with
  `d' = 2 resRho0 P + 2 resRho1 P + P.dH2 + ε_0 + P.β₁`, which is a robust
  `(P.νR, P.τR)`-expander by Lemma 3.5 and has minimum semidegree at least
  `P.αR * k` by the double counting of `reduced_min_semidegree`;
* the cleaned subdigraph `G' ⊆ D` with `ε_0`-regular pairs of density at least
  `capShift + P.β₁` on `R_red`, support out/in degrees at least `3`, and the
  bounded cluster count `C * k ≤ M_cl` obtained by choosing `n0` large.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmAnalytic.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
open ErdosFaberLovasz.Specs.SecFiveFinPrepPack
open ErdosFaberLovasz.Specs.SecFiveFinPrepMultSplit
open ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncondSetupSplit
open ErdosFaberLovasz.Specs.SecFiveFinPrepRefineCoreSplit
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmAnalytic.Helpers
open ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.RightShift
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity

set_option maxHeartbeats 1600000 in
theorem analytic_core_statement : AnalyticCoreStatement := by
  intro α τ' ν η P hGood L_req M_req C ε_0 hε0 hε0_le hC
  -- Unpack the good parameter hypotheses.
  rcases hGood with ⟨hValid, hcount, hνR4, h3τ, hαR2, hsum, hγ, hβ1le100⟩
  rcases hValid with
     ⟨hα0, hα1, hτ0, hτ1, hν0, hντ, _, _,
     _, _, _, _, hβ10, hβ11, hdH30, _,
     hβ20, hβ21, h19, hεb0, _, _, h100eβ2, _,
     _, _, hεs0, _, _, hdiff0, _, hα'0,
     _, hα420, _, _, _, _, hεH20, _,
     hdH20, hdH21, _, hαR0, hαR1, hνR0, hντR, h100τ⟩
  -- `dhi` (density threshold) and the regularity error `ε`.
  set dhi : ℝ := 2 * resRho0 P + 2 * resRho1 P + P.dH2 + ε_0 + P.β₁ with hdhi_def
  clear_value dhi
  have heps12_pos : 0 < eps12 P.epsBal := Real.rpow_pos_of_pos hεb0 _
  have hdhi_eq : dhi = 12 * (P.β₂ - eps12 P.epsBal) + P.dH2 + ε_0 + P.β₁ := by
    simp only [hdhi_def, resRho0, resRho1]
    ring
  -- The sum bound from `GoodS5Params`.
  set S : ℝ := P.β₁ + P.β₂ + P.dH3 + P.epsBal + P.epsS + P.dH2 + P.εH2 + P.α'_42 + P.α_42
    with hS_def
  clear_value S
  have hS_le : S ≤ α * ν / 1000 := hsum
  have hβ1_le_S : P.β₁ ≤ S := by
    rw [hS_def]
    linarith only [hβ20, hdH30, hεb0, hεs0, hdH20, hεH20, hα'0, hα420]
  have hβ1β2_le_S : P.β₁ + P.β₂ ≤ S := by
    rw [hS_def]
    linarith only [hdH30, hεb0, hεs0, hdH20, hεH20, hα'0, hα420]
  have hβ2_le_half : P.β₂ ≤ S / 2 := by linarith only [h19, hdH30, hβ1β2_le_S]
  have hdH2_le_S : P.dH2 ≤ S := by
    rw [hS_def]
    linarith only [hβ10, hβ20, hdH30, hεb0, hεs0, hεH20, hα'0, hα420]
  have hε0_le_β1 : ε_0 ≤ P.β₁ := by linarith only [hε0_le, hβ10]
  have hdiff_le : P.β₂ - eps12 P.epsBal ≤ P.β₂ := by linarith only [heps12_pos]
  have hdhi_le_S : dhi ≤ 9 * S := by
    rw [hdhi_eq]
    linarith only [hβ2_le_half, hdiff_le, hdH2_le_S, hε0_le_β1, hβ1_le_S]
  have hν1 : ν < 1 := lt_of_le_of_lt hντ hτ1
  have hdhi_le_αν : dhi * 1000 ≤ 9 * (α * ν) := by linarith only [hdhi_le_S, hS_le]
  have hdhi_pos : 0 < dhi := by
    rw [hdhi_eq]; linarith only [hdiff0, hdH20, hε0, hβ10]
  have hdhi_le_α100 : dhi ≤ α / 100 := by
    have h1 : α * ν ≤ α := by
      have h2 : α * ν ≤ α * 1 := mul_le_mul_of_nonneg_left (le_of_lt hν1) (le_of_lt hα0)
      linarith only [h2]
    have h2 : dhi * 1000 ≤ 9 * α := by linarith only [hdhi_le_αν, h1]
    linarith only [hα0, h2]
  have hdhi_lt_one : dhi < 1 := by linarith only [hdhi_le_α100, hα0, hα1]
  have hdhi_le_one : dhi ≤ 1 := le_of_lt hdhi_lt_one
  have hdhi_le_ν20 : 20 * dhi ≤ ν := by
    have h1 : α * ν ≤ ν := by
      have h2 : α * ν ≤ 1 * ν := mul_le_mul_of_nonneg_right (le_of_lt hα1) (le_of_lt hν0)
      linarith only [h2]
    have h2 : dhi * 1000 ≤ 9 * ν := by linarith only [hdhi_le_αν, h1]
    linarith only [hν0, h2]
  have hdhi_le_ν : dhi ≤ ν := by linarith only [hdhi_pos, hdhi_le_ν20]
  have hτR_lt_one : P.τR < 1 := by linarith only [h100τ, hαR1]
  have h12τ : 12 * τ' ≤ 1 := by linarith only [h3τ, h100τ, hαR1]
  -- The regularity error parameter.
  set ε : ℝ := min (min ε_0 (dhi / 100)) (min (ν ^ 2 / 200) (1 / 100)) with hε_def
  clear_value ε
  have hε_pos : 0 < ε := by
    rw [hε_def]
    exact lt_min (lt_min hε0 (by positivity)) (lt_min (by positivity) (by norm_num))
  have hε_le_ε0 : ε ≤ ε_0 := by
    rw [hε_def]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le_dhi : 100 * ε ≤ dhi := by
    have h1 : ε ≤ dhi / 100 := by
      rw [hε_def]
      exact le_trans (min_le_left _ _) (min_le_right _ _)
    linarith only [h1]
  have hε_le_ν2 : 200 * ε ≤ ν ^ 2 := by
    have h1 : ε ≤ ν ^ 2 / 200 := by
      rw [hε_def]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    linarith only [h1]
  have hε_le_1 : ε ≤ 1 / 100 := by
    rw [hε_def]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hε_lt_one : ε < 1 := by linarith only [hε_le_1]
  -- Lemma 3.5 (second component of the fixed regularity kit).
  obtain ⟨M0, hM0_one, h35spec⟩ :=
    regularity_kit_fixed.2.1 ε dhi dhi ν τ' hε_pos hε_lt_one hdhi_pos le_rfl hdhi_le_ν
      hντ h12τ hdhi_le_ν20 hε_le_ν2 hε_le_dhi
  -- Choose `M'` large enough for `L_req`, `3` and `αR * L ≥ 3`.
  set M' : ℕ := max (max (max 3 L_req) (Nat.ceil (3 / P.αR))) M0 with hM'_def
  have hM'3 : 3 ≤ M' := by
    have h1 : 3 ≤ max 3 L_req := le_max_left _ _
    have h2 : max 3 L_req ≤ max (max 3 L_req) (Nat.ceil (3 / P.αR)) := le_max_left _ _
    exact le_trans (le_trans h1 h2) (le_max_left _ _)
  have hM'Lreq : L_req ≤ M' := by
    have h1 : L_req ≤ max 3 L_req := le_max_right _ _
    have h2 : max 3 L_req ≤ max (max 3 L_req) (Nat.ceil (3 / P.αR)) := le_max_left _ _
    exact le_trans (le_trans h1 h2) (le_max_left _ _)
  have hM'1 : 1 ≤ M' := by omega
  have hM0_le_M' : M0 ≤ M' := le_max_right _ _
  have hceil_le : Nat.ceil (3 / P.αR) ≤ M' := by
    have h2 : Nat.ceil (3 / P.αR) ≤ max (max 3 L_req) (Nat.ceil (3 / P.αR)) :=
      le_max_right _ _
    exact le_trans h2 (le_max_left _ _)
  have hαR_M' : 3 ≤ P.αR * (M' : ℝ) := by
    have h1 : (Nat.ceil (3 / P.αR) : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hceil_le
    have h2 : 3 / P.αR ≤ (M' : ℝ) := le_trans (Nat.le_ceil _) h1
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hαR0)
    have h4 : P.αR * (3 / P.αR) = 3 := by field_simp
    linarith only [h3, h4]
  -- Lemma 3.3 (first component of the fixed regularity kit).
  obtain ⟨M, n0_33, hn0_33, hM'_le_M, h33spec⟩ :=
    regularity_kit_fixed.1 ε hε_pos hε_lt_one M' hM'1
  obtain ⟨n0_35, hn0_35, h35app⟩ := h35spec M' hM0_le_M'
  have hM_pos : 0 < M := by omega
  -- Final threshold `n0`.
  refine ⟨max (max n0_33 n0_35) (max 3 (max (2 * M * M_req) (2 * C * M * M))), ?_, ?_⟩
  · have h1 : 3 ≤ max 3 (max (2 * M * M_req) (2 * C * M * M)) := le_max_left _ _
    exact le_trans h1 (le_max_right _ _)
  intro n hn V _ _ hcardV D hDloop hDexp r hr hDreg
  have hn33 : n0_33 ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn35 : n0_35 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnMreq : 2 * M * M_req ≤ n := by
    have h1 : 2 * M * M_req ≤ max (2 * M * M_req) (2 * C * M * M) := le_max_left _ _
    have h2 : max (2 * M * M_req) (2 * C * M * M) ≤
        max 3 (max (2 * M * M_req) (2 * C * M * M)) := le_max_right _ _
    have h3 : max 3 (max (2 * M * M_req) (2 * C * M * M)) ≤
        max (max n0_33 n0_35) (max 3 (max (2 * M * M_req) (2 * C * M * M))) :=
      le_max_right _ _
    exact le_trans (le_trans (le_trans h1 h2) h3) hn
  have hnCM : 2 * C * M * M ≤ n := by
    have h1 : 2 * C * M * M ≤ max (2 * M * M_req) (2 * C * M * M) := le_max_right _ _
    have h2 : max (2 * M * M_req) (2 * C * M * M) ≤
        max 3 (max (2 * M * M_req) (2 * C * M * M)) := le_max_right _ _
    have h3 : max 3 (max (2 * M * M_req) (2 * C * M * M)) ≤
        max (max n0_33 n0_35) (max 3 (max (2 * M * M_req) (2 * C * M * M))) :=
      le_max_right _ _
    exact le_trans (le_trans (le_trans h1 h2) h3) hn
  -- Apply Lemma 3.3 with `d = dhi`.
  obtain ⟨L, m, Ppart, G', hM'L, hLM, hexc, hG'sub, hdeg, hno_intra, hreg⟩ :=
    h33spec n hn33 (V := V) hcardV D dhi (le_of_lt hdhi_pos) hdhi_le_one
  have hL3 : 3 ≤ L := le_trans hM'3 hM'L
  have hL_Lreq : L_req ≤ L := le_trans hM'Lreq hM'L
  have hLM' : (M' : ℝ) ≤ (L : ℝ) := by exact_mod_cast hM'L
  have hLM_R : (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast hLM
  have hpart : n = Ppart.exc.card + L * m := by
    rw [← hcardV]; exact partition_card_eq Ppart
  have hLm_bound : (1 - ε) * (n : ℝ) ≤ ((L * m : ℕ) : ℝ) := by
    have h2 : ((n : ℕ) : ℝ) = (Ppart.exc.card : ℝ) + ((L * m : ℕ) : ℝ) := by
      exact_mod_cast hpart
    have h3 : (Ppart.exc.card : ℝ) ≤ ε * (n : ℝ) := hexc
    linarith only [h2, h3]
  have hLm_ge : (1 - ε) * (n : ℝ) ≤ (L : ℝ) * (m : ℝ) := by
    have h := hLm_bound
    simpa [Nat.cast_mul] using h
  have hLm_posR : (0 : ℝ) < (L : ℝ) * (m : ℝ) := by
    have hn0R : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h1 : (0 : ℝ) < 1 - ε := by linarith only [hε_le_1]
    have h2 : (0 : ℝ) < (1 - ε) * (n : ℝ) := mul_pos h1 hn0R
    linarith only [hLm_ge, h2]
  have hLm_pos : 0 < L * m := Nat.cast_pos.mp (by simpa [Nat.cast_mul] using hLm_posR)
  have hm_pos : 0 < m := by
    by_contra hm
    have hm0 : m = 0 := by omega
    simp [hm0] at hLm_pos
  have hM_ge_mul : (L : ℝ) * (m : ℝ) ≤ (M : ℝ) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right hLM_R (Nat.cast_nonneg m)
  have hMm_bound : (1 - ε) * (n : ℝ) ≤ (M : ℝ) * (m : ℝ) := le_trans hLm_ge hM_ge_mul
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have h1mε : (1 : ℝ) ≤ 2 * (1 - ε) := by linarith only [hε_le_1]
  -- `M_req ≤ m`.
  have hMmin : M_req ≤ m := by
    have h1 : 2 * (M : ℝ) * (M_req : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnMreq
    have h3 : (0 : ℝ) ≤ 1 - ε := by linarith only [hε_le_1]
    have h4 : (1 - ε) * (2 * (M : ℝ) * (M_req : ℝ)) ≤ (1 - ε) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left h1 h3
    have hMMnn : (0 : ℝ) ≤ (M : ℝ) * (M_req : ℝ) :=
      mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg M_req)
    have h5 : (M : ℝ) * (M_req : ℝ) ≤ 2 * (1 - ε) * ((M : ℝ) * (M_req : ℝ)) := by
      have h6 := mul_le_mul_of_nonneg_right h1mε hMMnn
      linarith only [h6]
    have h7 : 2 * (1 - ε) * ((M : ℝ) * (M_req : ℝ)) ≤ (M : ℝ) * (m : ℝ) := by
      have h8 : (1 - ε) * (2 * (M : ℝ) * (M_req : ℝ)) =
          2 * (1 - ε) * ((M : ℝ) * (M_req : ℝ)) := by ring
      linarith only [h4, h8, hMm_bound]
    have h9 : (M : ℝ) * (M_req : ℝ) ≤ (M : ℝ) * (m : ℝ) := le_trans h5 h7
    exact_mod_cast le_of_mul_le_mul_left h9 hM_posR
  -- `C * L ≤ m`.
  have hbounded : C * L ≤ m := by
    have h1 : 2 * (C : ℝ) * (M : ℝ) * (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnCM
    have h3 : (0 : ℝ) ≤ 1 - ε := by linarith only [hε_le_1]
    have h4 : (1 - ε) * (2 * (C : ℝ) * (M : ℝ) * (M : ℝ)) ≤ (1 - ε) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left h1 h3
    have hCMnn : (0 : ℝ) ≤ (C : ℝ) * (M : ℝ) * (M : ℝ) := by positivity
    have h5 : (C : ℝ) * (M : ℝ) * (M : ℝ) ≤
        2 * (1 - ε) * ((C : ℝ) * (M : ℝ) * (M : ℝ)) := by
      have h6 := mul_le_mul_of_nonneg_right h1mε hCMnn
      linarith only [h6]
    have h7 : 2 * (1 - ε) * ((C : ℝ) * (M : ℝ) * (M : ℝ)) ≤ (M : ℝ) * (m : ℝ) := by
      have h8 : (1 - ε) * (2 * (C : ℝ) * (M : ℝ) * (M : ℝ)) =
          2 * (1 - ε) * ((C : ℝ) * (M : ℝ) * (M : ℝ)) := by ring
      linarith only [h4, h8, hMm_bound]
    have h9 : (M : ℝ) * ((C : ℝ) * (M : ℝ)) ≤ (M : ℝ) * (m : ℝ) := by
      have h10 : (M : ℝ) * ((C : ℝ) * (M : ℝ)) = (C : ℝ) * (M : ℝ) * (M : ℝ) := by ring
      linarith only [h5, h7, h10]
    have h6 : (C : ℝ) * (M : ℝ) ≤ (m : ℝ) := le_of_mul_le_mul_left h9 hM_posR
    have h7' : (C : ℝ) * (L : ℝ) ≤ (C : ℝ) * (M : ℝ) :=
      mul_le_mul_of_nonneg_left hLM_R (Nat.cast_nonneg C)
    have h8' : ((C * L : ℕ) : ℝ) ≤ (m : ℝ) := by
      push_cast
      linarith only [h7', h6]
    exact_mod_cast h8'
  -- Cover bound.
  have hcover : (98 / 100 : ℝ) * (Fintype.card V : ℝ) ≤ ((L * m : ℕ) : ℝ) := by
    rw [hcardV]
    have h2 : ((n : ℕ) : ℝ) = (Ppart.exc.card : ℝ) + ((L * m : ℕ) : ℝ) := by
      exact_mod_cast hpart
    have h3 : (Ppart.exc.card : ℝ) ≤ (1 / 100) * (n : ℝ) := by
      have h4 : (Ppart.exc.card : ℝ) ≤ ε * (n : ℝ) := hexc
      have h5 : ε * (n : ℝ) ≤ (1 / 100) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hε_le_1 (Nat.cast_nonneg n)
      linarith only [h4, h5]
    have h6 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith only [h2, h3, h6]
  -- Reduced digraph and its expansion from Lemma 3.5.
  let R : Finset (Fin L × Fin L) := reducedHighGraph ε dhi Ppart G'
  have h35res : IsRobustOutExpander (ν / 4) (3 * τ') R :=
    h35app n hn35 (V := V) hcardV L m Ppart G' D hM'L hexc hG'sub hdeg hno_intra hreg hDexp
  have hRred_exp : IsRobustOutExpander P.νR P.τR R :=
    isRobustOutExpander_mono (ν := ν / 4) (ν' := P.νR) (τ := 3 * τ') (τ' := P.τR)
      (by linarith only [hνR4]) h3τ hτR_lt_one h35res
  have hRred_loop : IsLooplessDigraph R := reduced_isLoopless ε dhi Ppart G'
  -- Minimum semidegree via the double counting of `reduced_min_semidegree`.
  have hdegG : ∀ v : V, α * (n : ℝ) ≤ (dOut D v : ℝ) ∧ α * (n : ℝ) ≤ (dIn D v : ℝ) := by
    intro v
    rw [(hDreg v).1, (hDreg v).2]
    exact ⟨hr, hr⟩
  have hmin := reduced_min_semidegree (V := V) (α := α) (d := dhi) (ε := ε)
    hα0 hdhi_pos hdhi_le_α100 hε_pos hε_le_dhi hcardV hm_pos D G' Ppart hdegG hexc hdeg
    hno_intra hreg
  have hmin' : ∀ j : Fin L, (α / 2) * (L : ℝ) ≤ (dOut R j : ℝ) ∧
      (α / 2) * (L : ℝ) ≤ (dIn R j : ℝ) := by simpa [R] using hmin
  have hRred_deg : ∀ j : Fin L,
      P.αR * (L : ℝ) ≤ (dOut R j : ℝ) ∧ P.αR * (L : ℝ) ≤ (dIn R j : ℝ) := by
    intro j
    have h := hmin' j
    have hle : P.αR * (L : ℝ) ≤ (α / 2) * (L : ℝ) :=
      mul_le_mul_of_nonneg_right hαR2 (Nat.cast_nonneg L)
    exact ⟨le_trans hle h.1, le_trans hle h.2⟩
  -- Pair regularity and density on `R`.
  have hR_mem : ∀ j j' : Fin L, (j, j') ∈ R →
      j ≠ j' ∧ IsEpsRegular ε G' (Ppart.cl j) (Ppart.cl j') ∧
        dhi ≤ pairDensity G' (Ppart.cl j) (Ppart.cl j') := by
    intro j j' hj
    simp only [R, reducedHighGraph, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨hj.1, hj.2.1, hj.2.2⟩
  have hG'_reg : ∀ j j' : Fin L, (j, j') ∈ R →
      IsEpsRegular ε_0 G' (Ppart.cl j) (Ppart.cl j') := by
    intro j j' hj
    exact isEpsRegular_mono hε_le_ε0 (hreg j j' (hR_mem j j' hj).1).1
  have hdens_plus : ∀ j j' : Fin L, (j, j') ∈ R →
      2 * resRho0 P + 2 * resRho1 P + P.dH2 + ε_0 + P.β₁ ≤
        pairDensity G' (Ppart.cl j) (Ppart.cl j') := by
    intro j j' hj
    have h := (hR_mem j j' hj).2.2
    rwa [hdhi_def] at h
  have hdens : ∀ j j' : Fin L, (j, j') ∈ R →
      2 * resRho0 P + 2 * resRho1 P + P.dH2 + ε_0 ≤
        pairDensity G' (Ppart.cl j) (Ppart.cl j') := by
    intro j j' hj
    have h := hdens_plus j j' hj
    linarith only [h, hβ10]
  -- Support degrees.
  have hαR_L : 3 ≤ P.αR * (L : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hLM' (le_of_lt hαR0)
    linarith only [hαR_M', h1]
  have hsupp_out : ∀ j : Fin L,
      3 ≤ (Finset.univ.filter (fun j' : Fin L => (j, j') ∈ R)).card := by
    intro j
    rw [← dOut_eq_filter]
    have h1 : (3 : ℝ) ≤ (dOut R j : ℝ) := le_trans hαR_L (hRred_deg j).1
    exact_mod_cast h1
  have hsupp_in : ∀ j : Fin L,
      3 ≤ (Finset.univ.filter (fun j' : Fin L => (j', j) ∈ R)).card := by
    intro j
    rw [← dIn_eq_filter]
    have h1 : (3 : ℝ) ≤ (dIn R j : ℝ) := le_trans hαR_L (hRred_deg j).2
    exact_mod_cast h1
  exact ⟨{
    k := L
    hk3 := hL3
    hk_min := hL_Lreq
    M_cl := m
    hM_pos := hm_pos
    hM_min := hMmin
    cl0 := Ppart.cl
    hcl0_card := fun j => Ppart.hcard j
    hcl0_disj := cl_disjoint Ppart
    hcover_large := hcover
    R_red := R
    hRred_loop := hRred_loop
    hRred_exp := hRred_exp
    hRred_deg := hRred_deg
    G' := G'
    hG'_sub := hG'sub
    hG'_reg := hG'_reg
    hdens := hdens
    hdens_plus := hdens_plus
    hbounded := hbounded
    hsupp_out := hsupp_out
    hsupp_in := hsupp_in
  }⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmAnalytic.Main
