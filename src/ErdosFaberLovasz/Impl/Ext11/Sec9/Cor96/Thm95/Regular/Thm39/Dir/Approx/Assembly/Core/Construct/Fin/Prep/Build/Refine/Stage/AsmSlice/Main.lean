import Mathlib
import ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncondSplit
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.Trim
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.Refine

/-!
# Sections 5.2--5.3 (Osthus--Staden): slice refinement, extraction, and unwinding

Proves `BoundedPackedRefineStatement` from `PrepRefineKit` (using only `kit.uniform_core`).
For each of the `S.T` regular 1-factors `G_fac t`, we trim each cluster to a common size
`M_trim = 2 * q * h` (`q = ⌊95 / (100 * (1 - P.γ))⌋`), apply `kit.uniform_core` with
`ℓ = 2 * q` to `(G_fac t, H0p, H0m, H1p, H1m, H2)`, pair the subclusters into `q` blocks
of even size `m = 2 * h`, and use `CycleColor.sliceColor` to obtain `q^2` pairwise
edge-disjoint `FullPrepSlice` instances per factor, assembling a `PrepSliceFamily` of
`N = q * q * S.T` slices.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
open ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages
open ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncondSplit
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.Trim
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.Refine

set_option maxHeartbeats 800000 in
theorem bounded_packed_refine : BoundedPackedRefineStatement := by
  intro kit α τ' ν η P hP L_min m_min
  rcases hP with ⟨hV, hcount_p, _, _, _, _, h1mg_le, hβ1_le⟩
  rcases hV with ⟨hα0, hα1, hτ0, hτ1, hν0, hντ, hη0, hη1, _, _, hγ0, hγ1, hβ1_0, hβ1_1,
    hdH3_0, _, hβ2_0, _, hdH3β2, hepsBal0, hepsBal1, h100eps_dH3, _, _, _, _, _, _, _,
    hβ2m0, hβ2m1, hα'0, _, hα42_0, hα42_le, _, _, _, hεH2_0, hεH2_1, hdH2_0, _, _, _, _, _, _, _⟩
  have h1mg_pos : 0 < 1 - P.γ := by linarith
  let q : ℕ := Nat.floor (95 / (100 * (1 - P.γ)))
  have hq_ge9 : 9 ≤ q := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 100 * (1 - P.γ))]
    push_cast
    linarith
  have hq1 : 1 ≤ q := by omega
  have hq_ub : (q : ℝ) ≤ 95 / (100 * (1 - P.γ)) :=
    Nat.floor_le (by positivity)
  have hq_lb : (85 / 100 : ℝ) ≤ (q : ℝ) * (1 - P.γ) := by
    have hlt := Nat.sub_one_lt_floor (95 / (100 * (1 - P.γ)))
    have hmul : (95 / (100 * (1 - P.γ)) - 1) * (1 - P.γ) < (q : ℝ) * (1 - P.γ) :=
      mul_lt_mul_of_pos_right hlt h1mg_pos
    have hsimp : (95 / (100 * (1 - P.γ)) - 1) * (1 - P.γ) = 95 / 100 - (1 - P.γ) := by
      field_simp [ne_of_gt h1mg_pos]
      ring
    linarith
  have hresEpsR_pos : 0 < resEpsR P := by unfold resEpsR; linarith
  have hresRho0_pos : 0 < resRho0 P := by unfold resRho0; linarith
  have hresRho0_le1 : resRho0 P ≤ 1 := by
    unfold resRho0
    have heps12_pos : 0 < eps12 P.epsBal := Real.rpow_pos_of_pos hepsBal0 _
    linarith
  have hε_target_pos : 0 < min (min P.epsBal (resEpsR P)) P.εH2 :=
    lt_min (lt_min hepsBal0 hresEpsR_pos) hεH2_0
  let ε_target : ℝ := min (min P.epsBal (resEpsR P)) P.εH2
  have hεt_le : ε_target ≤ P.epsBal ∧ ε_target ≤ resEpsR P ∧ ε_target ≤ P.εH2 :=
    ⟨le_trans (min_le_left _ _) (min_le_left _ _),
     le_trans (min_le_left _ _) (min_le_right _ _),
     min_le_right _ _⟩
  have hεt1 : ε_target ≤ 1 := le_trans hεt_le.1 (le_of_lt hepsBal1)
  let d_min : ℝ := min P.β₁ (resRho0 P)
  have hd_min_pos : 0 < d_min := lt_min hβ1_0 hresRho0_pos
  let ε_u : ℝ := min (ε_target / 2) (min (d_min / 2) (1 / 2))
  have hεu0 : 0 < ε_u := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hεu1 : ε_u < 1 := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
  let ε_req : ℝ := min (ε_u / 50) (min (ε_target / (4 * (q : ℝ))) (1 / 2100))
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hε_req_pos : 0 < ε_req :=
    lt_min (by linarith) (lt_min (div_pos hε_target_pos (by positivity)) (by norm_num))
  have hε_small : 21 * ε_req ≤ 1 / 100 := by
    have h : ε_req ≤ 1 / 2100 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hε_slice1 : 4 * (q : ℝ) * ε_req ≤ ε_target := by
    have h : ε_req ≤ ε_target / (4 * (q : ℝ)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h4q : (0 : ℝ) < 4 * (q : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt h4q)
    rw [mul_div_cancel₀ _ (ne_of_gt h4q)] at hmul
    exact hmul
  have hε_slice2 : 2 * ε_req ≤ ε_target := by
    have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have h := mul_le_mul_of_nonneg_right hq1_r (le_of_lt hε_req_pos)
    linarith [hε_slice1]
  have hε_u_le_t : ε_u ≤ ε_target / 2 := min_le_left _ _
  have hε_u_le_d : ε_u ≤ d_min / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_req_le_u : ε_req ≤ ε_u / 50 := min_le_left _ _
  have hε_sum : ε_u + 25 * ε_req ≤ ε_target := by linarith
  have hd_min_le : ε_u ≤ P.β₁ - 25 * ε_req ∧ ε_u ≤ resRho0 P - 25 * ε_req ∧ ε_u ≤ resRho1 P - 25 * ε_req := by
    have h1 : ε_u ≤ d_min - 25 * ε_req := by linarith
    have hβ1_ge : d_min ≤ P.β₁ := min_le_left _ _
    have hρ0_ge : d_min ≤ resRho0 P := min_le_right _ _
    have hρ1_eq : resRho1 P = resRho0 P := rfl
    refine ⟨by linarith, by linarith, by rw [hρ1_eq]; linarith⟩
  obtain ⟨m0, k0, _, _, hcore⟩ :=
    kit.uniform_core.exists_uniform ε_u 0 (2 * q) 6 hεu0 hεu1 le_rfl (by omega)
  let c_kap : ℝ := (1 - P.α_42) * (P.β₂ - eps12 P.epsBal)
  have hc_kap_pos : 0 < c_kap := mul_pos (by linarith) hβ2m0
  let L_req : ℕ := max L_min (max k0 (Nat.ceil (1 / (α * η)) + 1))
  let M_req : ℕ :=
    max (max m_min 3)
      (max (2 * m0)
        (max (Nat.ceil ((1 + 2 * (q : ℝ)) / ε_req) + 1)
          (max (4 * q * max 3 m_min) (4 * q * (Nat.ceil (100 / c_kap) + 1)))))
  refine ⟨ε_req, L_req, M_req, 2, hε_req_pos, le_max_left _ _,
    le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), by omega, ?_⟩
  intro V _ _ D r _ _ hαr _ S hCS
  classical
  have hMcl_ge : M_req ≤ S.M_cl := S.hM_min
  have hM_large : (1 + 2 * (q : ℝ)) ≤ ε_req * (S.M_cl : ℝ) := by
    have h1 : Nat.ceil ((1 + 2 * (q : ℝ)) / ε_req) ≤ S.M_cl := by
      have : Nat.ceil ((1 + 2 * (q : ℝ)) / ε_req) + 1 ≤ M_req :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      omega
    have h2 : (1 + 2 * (q : ℝ)) / ε_req ≤ (S.M_cl : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt hε_req_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hε_req_pos)] at this
  set h := trimHalfSize S.M_cl ε_req q
  set M_trim := 2 * q * h
  set m := 2 * h
  have htb := trimHalfSize_bounds hq1 hε_req_pos hε_small hM_large
  have hk0 : k0 ≤ S.k :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) S.hk_min
  have hm0 : m0 ≤ M_trim := by
    have h1 : 2 * m0 ≤ S.M_cl :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMcl_ge
    have h1r : (2 : ℝ) * (m0 : ℝ) ≤ (S.M_cl : ℝ) := by exact_mod_cast h1
    have hm0_r : (m0 : ℝ) ≤ (M_trim : ℝ) := by linarith [htb.2.1]
    exact_mod_cast hm0_r
  have hkm : S.k ≤ M_trim := by
    have h1r : (2 : ℝ) * (S.k : ℝ) ≤ (S.M_cl : ℝ) := by exact_mod_cast hCS
    have hk_r : (S.k : ℝ) ≤ (M_trim : ℝ) := by linarith [htb.2.1]
    exact_mod_cast hk_r
  have hMtrim_r : (M_trim : ℝ) = (q : ℝ) * (m : ℝ) := by
    dsimp only [M_trim, m]; push_cast; ring
  have hm_ge_max : max 3 m_min ≤ m := by
    have h1 : 4 * q * max 3 m_min ≤ S.M_cl :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) hMcl_ge
    have h1r : (4 : ℝ) * (q : ℝ) * ((max 3 m_min : ℕ) : ℝ) ≤ (S.M_cl : ℝ) := by exact_mod_cast h1
    have hnn : (0 : ℝ) ≤ (q : ℝ) * ((max 3 m_min : ℕ) : ℝ) := by positivity
    have hqm : (q : ℝ) * ((max 3 m_min : ℕ) : ℝ) ≤ (q : ℝ) * (m : ℝ) := by
      linarith [htb.2.1, hMtrim_r, h1r]
    exact_mod_cast le_of_mul_le_mul_left hqm hq_pos_r
  have hm0_ge3 : 3 ≤ m := le_trans (le_max_left _ _) hm_ge_max
  have hm_min_le : m_min ≤ m := le_trans (le_max_right _ _) hm_ge_max
  have hm_ge_kap : (100 / c_kap : ℝ) ≤ (m : ℝ) := by
    have h1 : 4 * q * (Nat.ceil (100 / c_kap) + 1) ≤ S.M_cl :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) hMcl_ge
    have h1r : (4 : ℝ) * (q : ℝ) * ((Nat.ceil (100 / c_kap) : ℝ) + 1) ≤ (S.M_cl : ℝ) := by
      exact_mod_cast h1
    have hnn : (0 : ℝ) ≤ (q : ℝ) * ((Nat.ceil (100 / c_kap) : ℝ) + 1) := by positivity
    have hqm : (q : ℝ) * (Nat.ceil (100 / c_kap) : ℝ) ≤ (q : ℝ) * (m : ℝ) := by
      linarith [htb.2.1, hMtrim_r, h1r]
    exact le_trans (Nat.le_ceil _) (le_of_mul_le_mul_left hqm hq_pos_r)
  have hd_01 : 0 ≤ P.β₁ ∧ P.β₁ ≤ 1 ∧ 0 ≤ resRho0 P ∧ resRho0 P ≤ 1 ∧ 0 ≤ resRho1 P ∧ resRho1 P ≤ 1 :=
    ⟨le_of_lt hβ1_0, le_of_lt hβ1_1, le_of_lt hresRho0_pos, hresRho0_le1,
     le_of_lt hresRho0_pos, hresRho0_le1⟩
  have hfactor : ∀ t : Fin S.T,
      ∃ slices : Fin q × Fin q → FullPrepSlice V D m L_min P,
        (∀ p₁ p₂, p₁ ≠ p₂ → Disjoint (slices p₁).G (slices p₂).G) ∧
        (∀ p, (slices p).G ⊆ S.G_fac t) ∧
        (∀ p (j : Fin (slices p).k) (b₁ b₂ : Fin 2),
          IsSuperregular (resEpsR P) (resRho0 P) S.H0p
            ((slices p).cl2 j b₁) ((slices p).cl2 ((slices p).σ j) b₂)) ∧
        (∀ p (j : Fin (slices p).k) (b₁ b₂ : Fin 2),
          IsSuperregular (resEpsR P) (resRho0 P) S.H0m
            ((slices p).cl2 j b₁) ((slices p).cl2 ((slices p).σ j) b₂)) ∧
        (∀ p (j : Fin (slices p).k),
          IsSuperregular (resEpsR P) (resRho1 P) S.H1p
            ((slices p).cl j) ((slices p).cl ((slices p).σ j))) ∧
        (∀ p (j : Fin (slices p).k),
          IsSuperregular (resEpsR P) (resRho1 P) S.H1m
            ((slices p).cl j) ((slices p).cl ((slices p).σ j))) ∧
        (∀ p (j j' : Fin (slices p).k), (j, j') ∈ (slices p).R_red → ∀ b₁ b₂ : Fin 2,
          IsEpsDRegular P.εH2 P.dH2 S.H2
            ((slices p).cl2 j b₁) ((slices p).cl2 j' b₂)) := by
    intro t
    exact extract_slices_for_factor S t (le_max_left _ _) hq1 hq_ub hγ1 hε_req_pos hε_small
      hM_large hεu0 hεt1 hεt_le ⟨hε_slice1, hε_slice2⟩ hε_sum hd_min_le hd_01
      (fun k' m' hk' hm' hkm' hdvd hVle P0 Gs => by
        obtain ⟨P', hU, _⟩ := hcore k' m' hk' hm' hkm' hdvd hVle P0 Gs
        exact ⟨P', hU⟩)
      hk0 hm0 hkm
  choose slices_t hdisj_t hsub_t hH0p_t hH0m_t hH1p_t hH1m_t hH2_t using hfactor
  let eN : Fin (q * q * S.T) ≃ (Fin q × Fin q) × Fin S.T :=
    finProdFinEquiv.symm.trans (Equiv.prodCongrLeft (fun _ => finProdFinEquiv.symm))
  let slices : Fin (q * q * S.T) → FullPrepSlice V D m L_min P :=
    fun i => slices_t (eN i).2 (eN i).1
  have hV_ge_kM : S.k * S.M_cl ≤ Fintype.card V := by
    have hbi : (Finset.univ.biUnion S.cl0).card = S.k * S.M_cl := by
      rw [Finset.card_biUnion]
      · simp [S.hcl0_card]
      · intro j _ j' _ hne; exact S.hcl0_disj j j' hne
    rw [← hbi]
    exact Finset.card_le_univ _
  have hV_pos : 0 < Fintype.card V :=
    lt_of_lt_of_le (Nat.mul_pos (lt_of_lt_of_le (by omega) S.hk3) S.hM_pos) hV_ge_kM
  have hV_pos_r : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hV_pos
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (mul_pos hα0 hV_pos_r) hαr
  have hT_pos : 0 < S.T := by
    have hk_pos_r : (0 : ℝ) < (S.k : ℝ) := by
      have : 3 ≤ S.k := S.hk3; exact_mod_cast (by omega : 0 < S.k)
    have hlhs_pos : (0 : ℝ) < (80 / 100 : ℝ) * ((r : ℝ) / (Fintype.card V : ℝ)) * (S.k : ℝ) /
        ((102 / 100 : ℝ) * P.β₁) := by positivity
    have hTr : (0 : ℝ) < (S.T : ℝ) := lt_of_lt_of_le hlhs_pos S.hT_ge
    exact_mod_cast hTr
  let kap : ℕ := Nat.floor (c_kap * (m : ℝ))
  have hckap_m_ge100 : (100 : ℝ) ≤ c_kap * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm_ge_kap (le_of_lt hc_kap_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hc_kap_pos)] at this
  have hkap_pos : 0 < kap := by
    have h1 : (99 : ℝ) < (kap : ℝ) := by
      have hlt := Nat.sub_one_lt_floor (c_kap * (m : ℝ))
      linarith only [hlt, hckap_m_ge100]
    exact_mod_cast (by linarith only [h1] : (0 : ℝ) < (kap : ℝ))
  have hkap_ge99 : (99 / 100 : ℝ) * (c_kap * (m : ℝ)) ≤ (kap : ℝ) := by
    have hlt := Nat.sub_one_lt_floor (c_kap * (m : ℝ))
    linarith only [hlt, hckap_m_ge100]
  have hkap_le_ck : (kap : ℝ) ≤ c_kap * (m : ℝ) :=
    Nat.floor_le (by positivity)
  have hkap_approx : |(kap : ℝ) - c_kap * (m : ℝ)| ≤ 1 := by
    have hlt := Nat.sub_one_lt_floor (c_kap * (m : ℝ))
    rw [abs_sub_le_iff]; constructor
    · linarith only [hkap_le_ck]
    · linarith only [hlt]
  have hepsBal_le_eps12 : P.epsBal ≤ eps12 P.epsBal := by
    unfold eps12
    have h1 := Real.rpow_le_rpow_of_exponent_ge hepsBal0 (le_of_lt hepsBal1)
      (by norm_num : (1 : ℝ) / 12 ≤ 1)
    simpa [Real.rpow_one] using h1
  have hβ1_sub : (99 / 100 : ℝ) * P.β₁ ≤ P.β₁ - P.epsBal := by
    linarith only [hepsBal_le_eps12, h100eps_dH3, hdH3β2, hβ2_0]
  have hcap : (1 - η) * (r : ℝ) ≤ ((q * q * S.T : ℕ) : ℝ) * (kap : ℝ) := by
    have hcov : (98 / 100 : ℝ) * (Fintype.card V : ℝ) ≤ (S.k : ℝ) * (S.M_cl : ℝ) := by
      simpa [Nat.cast_mul] using S.hcover_large
    have hqkm_ge : (99 / 100 : ℝ) * (98 / 100 : ℝ) * (Fintype.card V : ℝ) ≤
        (q : ℝ) * ((S.k : ℝ) * (m : ℝ)) := by
      have hk_nn : (0 : ℝ) ≤ (S.k : ℝ) := by positivity
      have h1 : (q : ℝ) * ((S.k : ℝ) * (m : ℝ)) = (S.k : ℝ) * (M_trim : ℝ) := by
        rw [hMtrim_r]; ring
      have h2 := mul_le_mul_of_nonneg_left htb.2.1 hk_nn
      rw [h1]; linarith only [hcov, h2]
    have hT_mul : (80 / 100 : ℝ) * (r : ℝ) * (S.k : ℝ) ≤
        (S.T : ℝ) * ((102 / 100 : ℝ) * P.β₁ * (Fintype.card V : ℝ)) := by
      have h := S.hT_ge
      have hden : 0 < (102 / 100 : ℝ) * P.β₁ := by positivity
      have h1 := (div_le_iff₀ hden).mp h
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hV_pos_r)
      have hsimp : (80 / 100 : ℝ) * ((r : ℝ) / (Fintype.card V : ℝ)) * (S.k : ℝ) *
          (Fintype.card V : ℝ) = (80 / 100 : ℝ) * (r : ℝ) * (S.k : ℝ) := by
        field_simp [ne_of_gt hV_pos_r]; ring
      linarith only [h2, hsimp]
    have hck_lb : 2 * (1 - η) * ((99 / 100 : ℝ) * P.β₁) * (1 - P.γ) ≤ c_kap := by
      have h1mη : 0 < 1 - η := by linarith only [hη1]
      have h1 := mul_le_mul_of_nonneg_left hβ1_sub (le_of_lt h1mη)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt h1mg_pos)
      change _ ≤ (1 - P.α_42) * (P.β₂ - eps12 P.epsBal)
      linarith only [h2, hcount_p]
    have hq_ck_lb : 2 * (85 / 100 : ℝ) * (99 / 100 : ℝ) * (1 - η) * P.β₁ ≤ (q : ℝ) * c_kap := by
      have h1mη : 0 < 1 - η := by linarith only [hη1]
      have h1 := mul_le_mul_of_nonneg_left hck_lb (le_of_lt hq_pos_r)
      have h2 := mul_le_mul_of_nonneg_left hq_lb
        (show (0 : ℝ) ≤ 2 * (1 - η) * ((99 / 100 : ℝ) * P.β₁) by positivity)
      ring_nf at h1 h2 ⊢
      linarith only [h1, h2]
    have hlhs_eq : ((q * q * S.T : ℕ) : ℝ) * (kap : ℝ) =
        (q : ℝ) * (q : ℝ) * (S.T : ℝ) * (kap : ℝ) := by push_cast; ring
    rw [hlhs_eq]
    have hstep1 : (99 / 100 : ℝ) * ((q : ℝ) * (q : ℝ) * (S.T : ℝ) * (c_kap * (m : ℝ))) ≤
        (q : ℝ) * (q : ℝ) * (S.T : ℝ) * (kap : ℝ) := by
      have hnn : (0 : ℝ) ≤ (q : ℝ) * (q : ℝ) * (S.T : ℝ) := by positivity
      have h := mul_le_mul_of_nonneg_left hkap_ge99 hnn
      ring_nf at h ⊢; linarith only [h]
    have hden_pos : (0 : ℝ) < (102 / 100 : ℝ) * P.β₁ * (Fintype.card V : ℝ) := by positivity
    suffices hmul : (1 - η) * (r : ℝ) * ((102 / 100 : ℝ) * P.β₁ * (Fintype.card V : ℝ)) ≤
        (q : ℝ) * (q : ℝ) * (S.T : ℝ) * (kap : ℝ) * ((102 / 100 : ℝ) * P.β₁ * (Fintype.card V : ℝ)) by
      exact le_of_mul_le_mul_right hmul hden_pos
    have hstep2 : (80 / 100 : ℝ) * (r : ℝ) * ((q : ℝ) * ((S.k : ℝ) * (m : ℝ))) * ((q : ℝ) * c_kap) ≤
        (q : ℝ) * (q : ℝ) * (S.T : ℝ) * (c_kap * (m : ℝ)) *
          ((102 / 100 : ℝ) * P.β₁ * (Fintype.card V : ℝ)) := by
      have hnn : (0 : ℝ) ≤ (q : ℝ) * (q : ℝ) * c_kap * (m : ℝ) := by positivity
      have h3 := mul_le_mul_of_nonneg_left hT_mul hnn
      ring_nf at h3 ⊢; linarith only [h3]
    have hstep3 : (80 / 100 : ℝ) * (r : ℝ) * ((99 / 100 : ℝ) * (98 / 100 : ℝ) * (Fintype.card V : ℝ)) *
        (2 * (85 / 100 : ℝ) * (99 / 100 : ℝ) * (1 - η) * P.β₁) ≤
        (80 / 100 : ℝ) * (r : ℝ) * ((q : ℝ) * ((S.k : ℝ) * (m : ℝ))) * ((q : ℝ) * c_kap) := by
      have h1 : (0 : ℝ) ≤ (80 / 100 : ℝ) * (r : ℝ) := by positivity
      have h4 : (0 : ℝ) ≤ 2 * (85 / 100 : ℝ) * (99 / 100 : ℝ) * (1 - η) * P.β₁ := by
        have h1mη : 0 < 1 - η := by linarith only [hη1]
        positivity
      have hA := mul_le_mul_of_nonneg_left hqkm_ge h1
      exact mul_le_mul hA hq_ck_lb h4 (by positivity)
    have hconst : (1 - η) * (r : ℝ) * ((102 / 100 : ℝ) * P.β₁ * (Fintype.card V : ℝ)) ≤
        (99 / 100 : ℝ) * ((80 / 100 : ℝ) * (r : ℝ) * ((99 / 100 : ℝ) * (98 / 100 : ℝ) * (Fintype.card V : ℝ)) *
          (2 * (85 / 100 : ℝ) * (99 / 100 : ℝ) * (1 - η) * P.β₁)) := by
      have hnn : (0 : ℝ) ≤ (1 - η) * (r : ℝ) * P.β₁ * (Fintype.card V : ℝ) := by
        have h1mη : 0 < 1 - η := by linarith only [hη1]
        positivity
      have h := mul_le_mul_of_nonneg_right
        (by norm_num : (102 / 100 : ℝ) ≤
          (99 / 100) * ((80 / 100) * ((99 / 100) * (98 / 100)) * (2 * (85 / 100) * (99 / 100)))) hnn
      ring_nf at h ⊢; linarith only [h]
    have h3' := mul_le_mul_of_nonneg_left hstep3 (by norm_num : (0 : ℝ) ≤ (99 / 100 : ℝ))
    have h2' := mul_le_mul_of_nonneg_left hstep2 (by norm_num : (0 : ℝ) ≤ (99 / 100 : ℝ))
    have h1' := mul_le_mul_of_nonneg_right hstep1 (le_of_lt hden_pos)
    ring_nf at h1' h2' h3' hconst ⊢
    linarith only [h1', h2', h3', hconst]
  have hkap_small : (kap : ℝ) ≤ η * (r : ℝ) := by
    have hkap_le_m : (kap : ℝ) ≤ (m : ℝ) := by
      have hc1 : c_kap ≤ 1 := by
        have h := mul_le_mul (by linarith only [hα42_0] : 1 - P.α_42 ≤ 1) (le_of_lt hβ2m1)
          (le_of_lt hβ2m0) (by norm_num)
        change (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) ≤ 1
        linarith only [h]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
      have h := mul_le_mul_of_nonneg_right hc1 hm_nn
      linarith only [h, hkap_le_ck]
    have hm_le_Mcl : (m : ℝ) ≤ (S.M_cl : ℝ) := by
      have hle : M_trim ≤ S.M_cl := le_trans htb.2.2 (Nat.sub_le _ _)
      have hle_r : (M_trim : ℝ) ≤ (S.M_cl : ℝ) := by exact_mod_cast hle
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
      have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have h := mul_le_mul_of_nonneg_right hq1r hm_nn
      rw [hMtrim_r] at hle_r; linarith only [h, hle_r]
    have hkM_le_V : (S.k : ℝ) * (S.M_cl : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV_ge_kM
    have hk_ge_ceil : 1 / (α * η) ≤ (S.k : ℝ) := by
      have h1 : Nat.ceil (1 / (α * η)) ≤ S.k := by
        have : Nat.ceil (1 / (α * η)) + 1 ≤ L_req :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        exact le_trans (by omega) S.hk_min
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h1_le_αηk : 1 ≤ α * η * (S.k : ℝ) := by
      have hαη : 0 < α * η := mul_pos hα0 hη0
      have := mul_le_mul_of_nonneg_left hk_ge_ceil (le_of_lt hαη)
      rwa [mul_div_cancel₀ _ (ne_of_gt hαη)] at this
    have hk_pos_r : (0 : ℝ) < (S.k : ℝ) := by
      have : 3 ≤ S.k := S.hk3; exact_mod_cast (by omega : 0 < S.k)
    have hkkap_le_V : (S.k : ℝ) * (kap : ℝ) ≤ (Fintype.card V : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (le_trans hkap_le_m hm_le_Mcl) (le_of_lt hk_pos_r)
      linarith only [h, hkM_le_V]
    have hstepA : (kap : ℝ) ≤ α * η * (S.k : ℝ) * (kap : ℝ) := by
      have h := mul_le_mul_of_nonneg_right h1_le_αηk (show (0 : ℝ) ≤ (kap : ℝ) by positivity)
      linarith only [h]
    have hstepB : α * η * (S.k : ℝ) * (kap : ℝ) ≤ α * η * (Fintype.card V : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hkkap_le_V (le_of_lt (mul_pos hα0 hη0))
      linarith only [h]
    have hstepC : α * η * (Fintype.card V : ℝ) ≤ η * (r : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hαr (le_of_lt hη0)
      linarith only [h]
    linarith only [hstepA, hstepB, hstepC]
  have hkap_le_res : (kap : ℝ) ≤ (resRho0 P - resEpsR P) * ((m : ℝ) / 2) := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have hck_le : c_kap ≤ (resRho0 P - resEpsR P) / 2 := by
      unfold resRho0 resEpsR
      have h1 : c_kap ≤ P.β₂ - eps12 P.epsBal := by
        have h := mul_le_mul_of_nonneg_right (by linarith only [hα42_0] : 1 - P.α_42 ≤ 1) (le_of_lt hβ2m0)
        change (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) ≤ P.β₂ - eps12 P.epsBal
        linarith only [h]
      linarith only [h1, hβ2m0]
    have h := mul_le_mul_of_nonneg_right hck_le hm_nn
    linarith only [h, hkap_le_ck]
  refine ⟨{
    N := q * q * S.T
    hN := by positivity
    m := m
    hm0 := hm0_ge3
    hm_min := hm_min_le
    hm_even := ⟨h, rfl⟩
    kap := kap
    hkap := hkap_pos
    hkap_approx := hkap_approx
    hcap := hcap
    hkap_small := hkap_small
    slices := slices
    hdisjSlices := fun i₁ i₂ hne => by
      have hne' : eN i₁ ≠ eN i₂ := fun heq => hne (eN.injective heq)
      by_cases ht : (eN i₁).2 = (eN i₂).2
      · have hp : (eN i₁).1 ≠ (eN i₂).1 := fun hp => hne' (Prod.ext hp ht)
        dsimp only [slices]
        rw [ht]
        exact hdisj_t (eN i₂).2 _ _ hp
      · exact Disjoint.mono (hsub_t (eN i₁).2 (eN i₁).1)
          (hsub_t (eN i₂).2 (eN i₂).1) (S.hGfac_disj _ _ ht)
    H0p := S.H0p
    H0m := S.H0m
    H1p := S.H1p
    H1m := S.H1m
    H2 := S.H2
    ρ0 := resRho0 P
    ρ1 := resRho1 P
    εR := resEpsR P
    hεR0 := hresEpsR_pos
    hρ0 := by unfold resEpsR resRho0; linarith
    hρ1 := by unfold resEpsR resRho1; linarith
    hHsub := S.hHsub
    hHslices := fun i =>
      Disjoint.mono_left (hsub_t (eN i).2 (eN i).1) (S.hGfac_disj_res (eN i).2)
    hHsep := S.hHsep
    hH0psup := fun i j b₁ b₂ => hH0p_t (eN i).2 (eN i).1 j b₁ b₂
    hH0msup := fun i j b₁ b₂ => hH0m_t (eN i).2 (eN i).1 j b₁ b₂
    hH1psup := fun i j => hH1p_t (eN i).2 (eN i).1 j
    hH1msup := fun i j => hH1m_t (eN i).2 (eN i).1 j
    hH2reg := fun i j j' hjj' b₁ b₂ => hH2_t (eN i).2 (eN i).1 j j' hjj' b₁ b₂
    hkap_le := hkap_le_res
  }⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.Main
