import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoTrueS5Stages
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Merge.SliceMerge

/-!
# Section 5.11 (Osthus--Staden, true toolkit): `MergeStageTrue`

Proves `ErdosFaberLovasz.Specs.Thm39DirKoTrueS5Stages.MergeStageTrue` by
applying `merge_slice` independently to each of the `r_p` pairwise edge-disjoint
slices of a `ReadyCertTrue` and assembling the resulting `r_p · κ` directed
Hamilton cycles.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Merge.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoTrueS5Stages
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Merge

/-- Quantitative deletion budget: `κ / (p - 4) + 1 ≤ β₁ m / p` for sufficiently large `m`. -/
private lemma del_bound_of_params {p κ m : ℕ} {β₁ β₂ α_42 epsBal : ℝ}
    (hp5 : 5 ≤ p) (hβ₁0 : 0 < β₁) (h10β₂ : 10 * β₂ ≤ β₁)
    (hα42_0 : 0 < α_42) (hepsBal0 : 0 < epsBal) (hβ₂_sub : 0 < β₂ - eps12 epsBal)
    (hkap_approx : |(κ : ℝ) - (1 - α_42) * (β₂ - eps12 epsBal) * (m : ℝ)| ≤ 1)
    (hm_large : 4 * (p : ℝ) / β₁ ≤ (m : ℝ)) :
    ((κ / (p - 4) + 1 : ℕ) : ℝ) ≤ β₁ * (m : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_pos_nat : 0 < p - 4 := by omega
  have hq_pos : (0 : ℝ) < ((p - 4 : ℕ) : ℝ) := by exact_mod_cast hq_pos_nat
  have hq_ge1 : (1 : ℝ) ≤ ((p - 4 : ℕ) : ℝ) := by exact_mod_cast hq_pos_nat
  have hp_le_5q : (p : ℝ) ≤ 5 * ((p - 4 : ℕ) : ℝ) := by
    have : p ≤ 5 * (p - 4) := by omega
    exact_mod_cast this
  have heps12_nonneg : 0 ≤ eps12 epsBal := Real.rpow_nonneg (le_of_lt hepsBal0) _
  have hcoef : (1 - α_42) * (β₂ - eps12 epsBal) ≤ β₁ / 10 := by
    have h1 : (1 - α_42) * (β₂ - eps12 epsBal) ≤ 1 * (β₂ - eps12 epsBal) := by nlinarith
    linarith
  have hkap_le : (κ : ℝ) ≤ (β₁ / 10) * (m : ℝ) + 1 := by
    have habs := (abs_le.mp hkap_approx).2
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmul : (1 - α_42) * (β₂ - eps12 epsBal) * (m : ℝ) ≤ (β₁ / 10) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef hm_nonneg
    linarith
  have hdiv_le : ((κ / (p - 4) : ℕ) : ℝ) ≤ (κ : ℝ) / ((p - 4 : ℕ) : ℝ) :=
    Nat.cast_div_le
  have hcast : ((κ / (p - 4) + 1 : ℕ) : ℝ) = ((κ / (p - 4) : ℕ) : ℝ) + 1 := by push_cast; rfl
  rw [hcast]
  have hstep1 : (κ : ℝ) / ((p - 4 : ℕ) : ℝ) ≤ ((β₁ / 10) * (m : ℝ) + 1) / ((p - 4 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hkap_le (le_of_lt hq_pos)
  have hstep2 : (1 : ℝ) / ((p - 4 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hq_pos]; exact hq_ge1
  have hstep3 : (β₁ / 10) * (m : ℝ) / ((p - 4 : ℕ) : ℝ) ≤ (β₁ / 2) * (m : ℝ) / (p : ℝ) := by
    rw [div_le_div_iff₀ hq_pos hp_pos]
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hbm_nonneg : 0 ≤ β₁ * (m : ℝ) := mul_nonneg (le_of_lt hβ₁0) hm_nonneg
    nlinarith
  have hstep4 : (2 : ℝ) ≤ (β₁ / 2) * (m : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    have h1 : 4 * (p : ℝ) ≤ (m : ℝ) * β₁ := (div_le_iff₀ hβ₁0).mp hm_large
    linarith
  have hsplit : ((β₁ / 10) * (m : ℝ) + 1) / ((p - 4 : ℕ) : ℝ) =
      (β₁ / 10) * (m : ℝ) / ((p - 4 : ℕ) : ℝ) + 1 / ((p - 4 : ℕ) : ℝ) := add_div _ _ _
  have hsum : (β₁ / 2) * (m : ℝ) / (p : ℝ) + (β₁ / 2) * (m : ℝ) / (p : ℝ) =
      β₁ * (m : ℝ) / (p : ℝ) := by ring
  linarith

/-- **Section 5.11 of Osthus--Staden (true toolkit)**: merging the 1-factors of a
`ReadyCertTrue` into at least `(1 - η) r` pairwise edge-disjoint directed Hamilton
cycles of `D`. -/
theorem merge_stage_true : MergeStageTrue := by
  intro _hreg _hflow _hmer haux α τ' ν η P _hα0 _hα1 _hτ0 _hτ1 _hν0 _hντ _hη0 _hη1 hgood
  have hL45_all := haux.2.2.2.2
  rcases hgood with ⟨⟨hvalid, _, _, _, _, _, _, _⟩, _, h10β₂⟩
  rcases hvalid with
    ⟨_, _, _, _, _, _, _, _, hp5, _, _, _, hβ₁0, _, hdH30, hdH31, _, _, _,
     hepsBal0, _, _, _, _, _, _, hepsS0, hepsS1, h100S, hβ₂_sub, _, _, _, hα42_0, _⟩
  obtain ⟨m0_L45, hm0_L45_3, hL45_step⟩ :=
    hL45_all P.epsS P.dH3 hepsS0 hepsS1 hdH30 hdH31 h100S
  refine ⟨max m0_L45 (Nat.ceil (4 * (P.p : ℝ) / P.β₁) + 3), ?_⟩
  intro m_min hm_min V instF instDec D r n _hcard _hloop _hexp _hr _hregD c
  have hm_ge_L45 : m0_L45 ≤ c.base.m := le_trans (le_max_left _ _) (le_trans hm_min c.hm_min)
  have hm_ge_ceil : Nat.ceil (4 * (P.p : ℝ) / P.β₁) + 3 ≤ c.base.m :=
    le_trans (le_max_right _ _) (le_trans hm_min c.hm_min)
  have hm_large : 4 * (P.p : ℝ) / P.β₁ ≤ (c.base.m : ℝ) := by
    have h1 : 4 * (P.p : ℝ) / P.β₁ ≤ (Nat.ceil (4 * (P.p : ℝ) / P.β₁) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * (P.p : ℝ) / P.β₁) : ℝ) ≤ (c.base.m : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (4 * (P.p : ℝ) / P.β₁) ≤ c.base.m)
    exact le_trans h1 h2
  have hdel_bound :
      ((c.base.kap / (c.base.p - 4) + 1 : ℕ) : ℝ) ≤
        c.base.β₁ * (c.base.m : ℝ) / (c.base.p : ℝ) := by
    rw [c.hp_eq, c.hβ₁_eq]
    exact del_bound_of_params hp5 hβ₁0 h10β₂ hα42_0 hepsBal0 hβ₂_sub c.hkap_approx hm_large
  have hL45_at : L45At c.base.epsS c.base.dS c.base.m := by
    rw [c.hepsS_eq, c.hdS_eq]
    intro V' instF' instDec' k hk hk3 Vc hcardVc hdisjVc J G F hJne hVcSub hSup hFof hPM hReach hWind
    exact hL45_step c.base.m hm_ge_L45 k hk hk3 Vc hcardVc hdisjVc J G F
      hJne hVcSub hSup hFof hPM hReach hWind
  have hslice_merge : ∀ i : Fin c.base.rp,
      ∃ C : Fin c.base.kap → Finset (V × V),
        (∀ t, IsDirHamiltonCycle D (C t)) ∧
        (∀ t, C t ⊆ (c.base.slices i).G ∪ c.base.H3 i) ∧
        (∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (C t₁) (C t₂)) := fun i =>
    merge_slice (c.base.slices i) c.base.hkap c.base.hm0 c.base.hp5
      (c.base.H3 i) (c.base.hH3sub i) (c.base.hH3disj i i) (c.base.hH3sup i)
      hdel_bound hL45_at
  choose Cfam hCfam_hc hCfam_sub hCfam_disj using hslice_merge
  refine ⟨c.base.rp * c.base.kap, c.base.hcount, c.base.hcountle,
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
      rw [hi]
      exact hCfam_disj p₂.1 p₁.2 p₂.2 ht
    · have hsub1 := hCfam_sub p₁.1 p₁.2
      have hsub2 := hCfam_sub p₂.1 p₂.2
      refine Disjoint.mono hsub1 hsub2 ?_
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨c.base.hdisjSlices p₁.1 p₂.1 hi, (c.base.hH3disj p₂.1 p₁.1).symm⟩,
        ⟨c.base.hH3disj p₁.1 p₂.1, c.hH3disjSelf p₁.1 p₂.1 hi⟩⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Merge.Main
