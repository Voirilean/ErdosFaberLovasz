import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39DirKoTrueAux
import ErdosFaberLovasz.Specs.Thm39DirKoV2
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.L42T.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Flow.P43.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.L45G.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Slice.Helpers
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Slice.SliceStep
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Merge.SliceMerge

/-!
# Sections 5.9--5.11 of Osthus--Staden (V2): `SliceMergeV2Statement`

Turns any `BalCert V D r η P m_min` (with `GoodS5ParamsV2 α τ' ν η P` and
sufficiently large `m_min`) into at least `(1 - η) r` pairwise edge-disjoint
directed Hamilton cycles of `D`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.SliceMerge.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoTrueAux
open ErdosFaberLovasz.Specs.Thm39DirKoV2
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.L42T.Main
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Flow.P43
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.L45G.Main
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Slice.Helpers
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Slice.SliceStep
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Merge

/-- Paper-faithful deletion budget using `8 ≤ α_42 * p` and `β₂ ≤ β₁`:
`κ / (p - 4) + 1 ≤ β₁ * m / p` for `m ≥ 4 * p / (α_42 * β₁)`. -/
private lemma del_bound_of_params_v2 {p κ m : ℕ} {β₁ dH3 β₂ α_42 epsBal : ℝ}
    (hp5 : 5 ≤ p) (hβ₁0 : 0 < β₁) (hdH30 : 0 < dH3) (hsum_le : dH3 + β₂ ≤ β₁)
    (hα42_0 : 0 < α_42) (hα42_half : α_42 ≤ 1 / 2)
    (hepsBal0 : 0 < epsBal)
    (h8 : 8 ≤ α_42 * (p : ℝ))
    (hkap_approx : |(κ : ℝ) - (1 - α_42) * (β₂ - eps12 epsBal) * (m : ℝ)| ≤ 1)
    (hm_large : 4 * (p : ℝ) / (α_42 * β₁) ≤ (m : ℝ)) :
    ((κ / (p - 4) + 1 : ℕ) : ℝ) ≤ β₁ * (m : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_pos_nat : 0 < p - 4 := by omega
  have hq_pos : (0 : ℝ) < ((p - 4 : ℕ) : ℝ) := by exact_mod_cast hq_pos_nat
  have hq_ge1 : (1 : ℝ) ≤ ((p - 4 : ℕ) : ℝ) := by exact_mod_cast hq_pos_nat
  have hq_cast : ((p - 4 : ℕ) : ℝ) = (p : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ p)]; norm_num
  have heps12_nonneg : 0 ≤ eps12 epsBal := Real.rpow_nonneg (le_of_lt hepsBal0) _
  have hβ₂_sub_le : β₂ - eps12 epsBal ≤ β₁ := by linarith
  have hcoef : (1 - α_42) * (β₂ - eps12 epsBal) ≤ (1 - α_42) * β₁ := by nlinarith
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hkap_le : (κ : ℝ) ≤ (1 - α_42) * β₁ * (m : ℝ) + 1 := by
    have habs := (abs_le.mp hkap_approx).2
    have hmul : (1 - α_42) * (β₂ - eps12 epsBal) * (m : ℝ) ≤ (1 - α_42) * β₁ * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef hm_nonneg
    linarith
  have hdiv_le : ((κ / (p - 4) : ℕ) : ℝ) ≤ (κ : ℝ) / ((p - 4 : ℕ) : ℝ) := Nat.cast_div_le
  have hcast : ((κ / (p - 4) + 1 : ℕ) : ℝ) = ((κ / (p - 4) : ℕ) : ℝ) + 1 := by push_cast; rfl
  rw [hcast]
  have hstep1 : (κ : ℝ) / ((p - 4 : ℕ) : ℝ) ≤
      ((1 - α_42) * β₁ * (m : ℝ) + 1) / ((p - 4 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hkap_le (le_of_lt hq_pos)
  have hstep2 : (1 : ℝ) / ((p - 4 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hq_pos]; exact hq_ge1
  have hkey : (1 - α_42) * (p : ℝ) ≤ (1 - α_42 / 2) * ((p - 4 : ℕ) : ℝ) := by
    rw [hq_cast]; nlinarith
  have hstep3 : (1 - α_42) * β₁ * (m : ℝ) / ((p - 4 : ℕ) : ℝ) ≤
      (1 - α_42 / 2) * β₁ * (m : ℝ) / (p : ℝ) := by
    rw [div_le_div_iff₀ hq_pos hp_pos]
    have hbm_nonneg : 0 ≤ β₁ * (m : ℝ) := mul_nonneg (le_of_lt hβ₁0) hm_nonneg
    nlinarith
  have hstep4 : (2 : ℝ) ≤ (α_42 / 2) * β₁ * (m : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    have hαβ_pos : 0 < α_42 * β₁ := mul_pos hα42_0 hβ₁0
    have h1 : 4 * (p : ℝ) ≤ (m : ℝ) * (α_42 * β₁) := (div_le_iff₀ hαβ_pos).mp hm_large
    linarith
  have hsplit : ((1 - α_42) * β₁ * (m : ℝ) + 1) / ((p - 4 : ℕ) : ℝ) =
      (1 - α_42) * β₁ * (m : ℝ) / ((p - 4 : ℕ) : ℝ) + 1 / ((p - 4 : ℕ) : ℝ) := add_div _ _ _
  have hsum : (1 - α_42 / 2) * β₁ * (m : ℝ) / (p : ℝ) +
      (α_42 / 2) * β₁ * (m : ℝ) / (p : ℝ) = β₁ * (m : ℝ) / (p : ℝ) := by ring
  linarith

theorem slice_merge_v2 : SliceMergeV2Statement := by
  intro α τ' ν η P hP
  obtain ⟨_, _, _, _, _, _, _, _,
    hp5, _hp_prime,
    _hγ0, _hγ1,
    hβ₁0, hβ₁1,
    hdH30, hdH31,
    hβ₂0, hβ₂1,
    hsum_le,
    hepsB0, hepsB1,
    h100_dH3, h100_β₂,
    heps12_le_p, hβ₁p_le_dH3,
    hepsS_eq, hepsS0, hepsS1, h100_epsS,
    hβ42_0, hβ42_1,
    hα'0, hα'1,
    hα42_0, hα42_half,
    h100_β42, h100_α', h100_α,
    _hεH20, _hεH21, _hdH20, _hdH21, _h100_H2,
    _hαR0, _hαR1, _hνR0, _hνRτ, _h100_τR⟩ := hP.1
  have h100_nl : 100 * eps12 P.epsBal ≤ P.α_42 * (P.β₂ - eps12 P.epsBal) := hP.2.1
  have h8 : 8 ≤ P.α_42 * (P.p : ℝ) := hP.2.2
  have hP36 : Proposition36Statement := regularity_kit_fixed.2.2.1
  have hL37 : Lemma37Statement := regularity_kit_fixed.2.2.2.1
  have heps12_0 : 0 < eps12 P.epsBal := Real.rpow_pos_of_pos hepsB0 _
  have heps12_1 : eps12 P.epsBal < 1 := by linarith
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by positivity
  have hβ₁p_pos : 0 < P.β₁ / (P.p : ℝ) := div_pos hβ₁0 hp_pos
  have hα42_1 : P.α_42 < 1 := by linarith
  have h2α'_le : 2 * P.α'_42 ≤ 1 - P.α_42 := by linarith
  let γ37 : Fin 2 → ℝ := fun k => if k.1 = 0 then P.dH3 else P.β₂
  have hγ37_pos : ∀ k : Fin 2, 0 < γ37 k := fun k => by
    fin_cases k <;> simp [γ37, hdH30, hβ₂0]
  have hγ37_sum : (∑ k : Fin 2, γ37 k) ≤ P.β₁ := by
    rw [Fin.sum_univ_two]; simpa [γ37] using hsum_le
  have hγ37_le1 : ∀ k : Fin 2, γ37 k ≤ 1 := fun k => by
    fin_cases k <;> simp [γ37] <;> linarith
  have hγ37_100 : ∀ k : Fin 2, 100 * eps12 P.epsBal ≤ γ37 k := fun k => by
    fin_cases k <;> simp [γ37, h100_dH3, h100_β₂]
  obtain ⟨m0_37, _hm0_37, h37⟩ :=
    hL37 P.epsBal P.β₁ hepsB0 hepsB1 hβ₁0 hβ₁1.le 2 (by omega) γ37
      hγ37_pos hγ37_sum hγ37_le1 hγ37_100
  obtain ⟨m0_36, _hm0_36, h36⟩ :=
    hP36 (eps12 P.epsBal) P.dH3 (P.β₁ / (P.p : ℝ))
      heps12_0 hβ₁p_pos heps12_le_p hβ₁p_le_dH3 hdH31
  obtain ⟨m0_42, _hm0_42, h42⟩ :=
    lemma42_true (eps12 P.epsBal) (P.β₂ - eps12 P.epsBal) P.α'_42 P.α_42
      heps12_0 heps12_1 hβ42_0 hβ42_1 hα'0 hα'1 hα42_0 hα42_1
      h100_β42 h100_α' h100_α h2α'_le h100_nl
  obtain ⟨m0_45, _hm0_45, hL45_step⟩ :=
    lemma45_general_fixed P.epsS P.dH3 hepsS0 hepsS1 hdH30 hdH31 h100_epsS
  let c_gap : ℝ := ((1 - P.α_42) - P.α'_42) * (P.β₂ - eps12 P.epsBal)
  have hc_gap_pos : 0 < c_gap := by
    have h1 : 0 < (1 - P.α_42) - P.α'_42 := by linarith
    exact mul_pos h1 hβ42_0
  let m0_gap : ℕ := Nat.ceil (2 / c_gap) + 1
  let m0_del : ℕ := Nat.ceil (4 * (P.p : ℝ) / (P.α_42 * P.β₁)) + 3
  refine ⟨max (max (max m0_37 m0_36) (max m0_42 m0_gap)) (max m0_45 m0_del), ?_⟩
  intro m_min hm_min V _ _ D r hDloop bal
  have hm_ge : max (max (max m0_37 m0_36) (max m0_42 m0_gap)) (max m0_45 m0_del) ≤ bal.m :=
    le_trans hm_min bal.hm_min
  have hm37 : m0_37 ≤ bal.m := by omega
  have hm36 : m0_36 ≤ bal.m := by omega
  have hm42 : m0_42 ≤ bal.m := by omega
  have hmgap : m0_gap ≤ bal.m := by omega
  have hm45 : m0_45 ≤ bal.m := by omega
  have hmdel : m0_del ≤ bal.m := by omega
  have hred_le_kap :
      P.α'_42 * (P.β₂ - eps12 P.epsBal) * (bal.m : ℝ) ≤ (bal.kap : ℝ) := by
    have hm_ge_ceil : (2 / c_gap) ≤ (bal.m : ℝ) := by
      have h1 : (Nat.ceil (2 / c_gap) : ℝ) ≤ (bal.m : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hmgap
      exact le_trans (Nat.le_ceil _) h1
    have h2_le : 2 ≤ c_gap * (bal.m : ℝ) := by
      have := (div_le_iff₀ hc_gap_pos).mp hm_ge_ceil
      linarith
    have hkap_lo : (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) * (bal.m : ℝ) - 1 ≤ (bal.kap : ℝ) := by
      have := (abs_le.mp bal.hkap_approx).1
      linarith
    dsimp only [c_gap] at h2_le
    linarith
  have hm_large : 4 * (P.p : ℝ) / (P.α_42 * P.β₁) ≤ (bal.m : ℝ) := by
    have h1 : 4 * (P.p : ℝ) / (P.α_42 * P.β₁) ≤
        (Nat.ceil (4 * (P.p : ℝ) / (P.α_42 * P.β₁)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * (P.p : ℝ) / (P.α_42 * P.β₁)) : ℝ) ≤ (bal.m : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (4 * (P.p : ℝ) / (P.α_42 * P.β₁)) ≤ bal.m)
    exact le_trans h1 h2
  have hdel_bound :
      ((bal.kap / (P.p - 4) + 1 : ℕ) : ℝ) ≤ P.β₁ * (bal.m : ℝ) / (P.p : ℝ) :=
    del_bound_of_params_v2 hp5 hβ₁0 hdH30 hsum_le hα42_0 hα42_half hepsB0 h8 bal.hkap_approx hm_large
  have hL45_at : L45At P.epsS P.dH3 bal.m := by
    intro V' instF' instDec' k hk hk3 Vc hcardVc hdisjVc J G F hJne hVcSub hSup hFof hPM hReach hWind
    exact hL45_step bal.m hm45 k hk hk3 Vc hcardVc hdisjVc J G F
      hJne hVcSub hSup hFof hPM hReach hWind
  let redB : ℝ := P.α'_42 * (P.β₂ - eps12 P.epsBal) * (bal.m : ℝ)
  have hslice_hc : ∀ i : Fin bal.rp,
      ∃ C : Fin bal.kap → Finset (V × V),
        (∀ t, IsDirHamiltonCycle D (C t)) ∧
        (∀ t, C t ⊆ (bal.slices i).G) ∧
        (∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (C t₁) (C t₂)) := by
    intro i
    let S := bal.slices i
    obtain ⟨rs, H3i, hGsub_bal, hH3sub_bal, hH3_disj_own, hH3_stable⟩ :
        ∃ (rs : ReadySlice D bal.kap bal.m P.p redB P.dH3 P.epsS) (H3i : Finset (V × V)),
          rs.G ⊆ S.G ∧ H3i ⊆ S.G ∧ Disjoint H3i rs.G ∧
          ∀ j : Fin rs.k,
            StableSuperregular P.epsS P.dH3
              (pairPart H3i (rs.cl j) (rs.cl (rs.σ j)))
              (rs.cl j) (rs.cl (rs.σ j))
              (P.β₁ * (bal.m : ℝ) / (P.p : ℝ)) := by
      refine build_ready_slice hDloop prop43_fixed S hred_le_kap ?_ ?_
      · intro j
        have hdisjAB : Disjoint (S.cl j) (S.cl (S.σ j)) := S.hdisj j (S.σ j) (S.hσ j).symm
        have hmem_pair : ∀ a ∈ pairPart (S.G \ S.R) (S.cl j) (S.cl (S.σ j)),
            a.1 ∈ S.cl j ∧ a.2 ∈ S.cl (S.σ j) := fun a ha => (Finset.mem_filter.mp ha).2
        obtain ⟨J, hJsub, hJdisj, hJsup⟩ :=
          (h37 bal.m hm37 (S.cl j) (S.cl (S.σ j)) (S.hcard j) (S.hcard (S.σ j)) hdisjAB
            (pairPart (S.G \ S.R) (S.cl j) (S.cl (S.σ j))) hmem_pair).2 (S.hSup j)
        have hJ0sup : IsSuperregular (eps12 P.epsBal) P.dH3 (J 0) (S.cl j) (S.cl (S.σ j)) := by
          simpa [γ37] using hJsup 0
        have hJ1sup : IsSuperregular (eps12 P.epsBal) ((P.β₂ - eps12 P.epsBal) + eps12 P.epsBal)
            (J 1) (S.cl j) (S.cl (S.σ j)) := by
          have hEq : (P.β₂ - eps12 P.epsBal) + eps12 P.epsBal = P.β₂ := by ring
          rw [hEq]; simpa [γ37] using hJsup 1
        have hJ1mem : ∀ a ∈ J 1, a.1 ∈ S.cl j ∧ a.2 ∈ S.cl (S.σ j) :=
          fun a ha => hmem_pair a (hJsub 1 ha)
        let mplus : S.cl j → ℕ := fun a => (S.R.filter (fun e => e.1 = (a : V))).card
        let mminus : S.cl (S.σ j) → ℕ := fun b => (S.R.filter (fun e => e.2 = (b : V))).card
        have hmplus_le : ∀ a : S.cl j,
            (mplus a : ℝ) ≤ P.α'_42 * (P.β₂ - eps12 P.epsBal) * (bal.m : ℝ) := by
          intro a
          have ha_nexc : (a : V) ∉ S.exc := fun hmem => (S.hcover (a : V)).mp hmem j a.2
          exact S.hDegOut (a : V) ha_nexc
        have hmminus_le : ∀ b : S.cl (S.σ j),
            (mminus b : ℝ) ≤ P.α'_42 * (P.β₂ - eps12 P.epsBal) * (bal.m : ℝ) := by
          intro b
          have hb_nexc : (b : V) ∉ S.exc := fun hmem => (S.hcover (b : V)).mp hmem (S.σ j) b.2
          exact S.hDegIn (b : V) hb_nexc
        have hsum_eq : ∑ a : S.cl j, mplus a = ∑ b : S.cl (S.σ j), mminus b := by
          rw [sum_filter_fst_eq, sum_filter_snd_eq]; exact S.hBal j
        obtain ⟨Hp, hHp_sub, hHp_out, hHp_in⟩ :=
          h42 bal.m hm42 (S.cl j) (S.cl (S.σ j)) (J 1) (S.hcard j) (S.hcard (S.σ j)) hdisjAB
            hJ1mem hJ1sup bal.kap bal.hkap_approx mplus mminus hmplus_le hmminus_le hsum_eq
        refine ⟨J 0, Hp, hJsub 0, hHp_sub.trans (hJsub 1), ?_, hJ0sup, hHp_out, hHp_in⟩
        exact Finset.disjoint_of_subset_right hHp_sub (hJdisj 0 1 (by decide))
      · intro j H3p hH3_sub hH3_sup H' hH'sub hH'deg
        have hdisjAB : Disjoint (S.cl j) (S.cl (S.σ j)) := S.hdisj j (S.σ j) (S.hσ j).symm
        have hH3mem : ∀ a ∈ H3p, a.1 ∈ S.cl j ∧ a.2 ∈ S.cl (S.σ j) :=
          fun a ha => (Finset.mem_filter.mp (hH3_sub ha)).2
        have hdel : ∀ x : V,
            ((H3p.filter (fun p => (p.1 = x ∨ p.2 = x) ∧ p ∉ H')).card : ℝ) ≤
              (P.β₁ / (P.p : ℝ)) * (bal.m : ℝ) := by
          intro x
          have hEqF : H3p.filter (fun p => (p.1 = x ∨ p.2 = x) ∧ p ∉ H') =
              H3p.filter (fun a => a ∉ H' ∧ (a.1 = x ∨ a.2 = x)) := by
            ext a; simp only [Finset.mem_filter]; tauto
          rw [hEqF]
          have hring : (P.β₁ / (P.p : ℝ)) * (bal.m : ℝ) = P.β₁ * (bal.m : ℝ) / (P.p : ℝ) := by ring
          rw [hring]; exact hH'deg x
        have hres := (h36 bal.m hm36 (S.cl j) (S.cl (S.σ j)) (S.cl j) (S.cl (S.σ j))
          H3p H' (S.hcard j) (S.hcard (S.σ j)) hdisjAB
          (Finset.Subset.refl _) (Finset.Subset.refl _)
          (by simp; positivity) (by simp; positivity)
          hH'sub hH3mem hdel).2 hH3_sup
        rw [← hepsS_eq] at hres
        exact hres
    obtain ⟨C, hC_hc, hC_sub, hC_disj⟩ :=
      merge_slice rs bal.hkap bal.hm0 hp5 H3i (hH3sub_bal.trans S.hGsub) hH3_disj_own
        (fun j _ _ _ _ => hH3_stable j) hdel_bound hL45_at
    exact ⟨C, hC_hc, fun t => (hC_sub t).trans (Finset.union_subset hGsub_bal hH3sub_bal), hC_disj⟩
  choose Cfam hCfam_hc hCfam_sub hCfam_disj using hslice_hc
  refine ⟨bal.rp * bal.kap, bal.hcount, bal.hcountle,
    fun idx => Cfam (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2, ?_, ?_⟩
  · intro idx
    exact hCfam_hc (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  · intro idx₁ idx₂ hne
    set p₁ := finProdFinEquiv.symm idx₁
    set p₂ := finProdFinEquiv.symm idx₂
    change Disjoint (Cfam p₁.1 p₁.2) (Cfam p₂.1 p₂.2)
    have hp_ne : p₁ ≠ p₂ := fun heq => hne (finProdFinEquiv.symm.injective heq)
    by_cases hi : p₁.1 = p₂.1
    · have ht : p₁.2 ≠ p₂.2 := fun hteq => hp_ne (Prod.ext hi hteq)
      rw [hi]; exact hCfam_disj p₂.1 p₁.2 p₂.2 ht
    · exact Disjoint.mono (hCfam_sub p₁.1 p₁.2) (hCfam_sub p₂.1 p₂.2)
        (bal.hdisjSlices p₁.1 p₂.1 hi)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.SliceMerge.Main
