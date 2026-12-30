import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39DirKoTrueAux
import ErdosFaberLovasz.Specs.Thm39DirKoTrueS5Stages
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Slice.Helpers
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Slice.SliceStep

/-!
# Sections 5.9--5.10 of Osthus--Staden (true toolkit): `SliceStageTrue`

Proves `ErdosFaberLovasz.Specs.Thm39DirKoTrueS5Stages.SliceStageTrue`, turning
a `BalCert` into an enriched `ReadyCertTrue` using Lemma 3.7(ii), Proposition
3.6(ii), `Lemma42TrueStatement`, and `Proposition43FixedStatement`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Slice.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoTrueAux
open ErdosFaberLovasz.Specs.Thm39DirKoTrueS5Stages
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Slice.Helpers
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Slice.SliceStep

theorem slice_stage_true : SliceStageTrue := by
  intro hreg hflow _hmer _haux α τ' ν η P hα0 hα1 hτ'0 hτ'1 hν0 hντ hη0 hη1 hP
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
    _hαR0, _hαR1, _hνR0, _hνRτ, _h100_τR⟩ := hP.1.1
  have h100_nl : 100 * eps12 P.epsBal ≤ P.α_42 * (P.β₂ - eps12 P.epsBal) := hP.2.1
  have hP36 : Proposition36Statement := hreg.2.2.1
  have hL37 : Lemma37Statement := hreg.2.2.2.1
  have hL42 : Lemma42TrueStatement := hflow.2.1
  have hP43 : Proposition43FixedStatement := hflow.2.2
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
    rw [Fin.sum_univ_two]
    simpa [γ37] using hsum_le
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
    hL42 (eps12 P.epsBal) (P.β₂ - eps12 P.epsBal) P.α'_42 P.α_42
      heps12_0 heps12_1 hβ42_0 hβ42_1 hα'0 hα'1 hα42_0 hα42_1
      h100_β42 h100_α' h100_α h2α'_le h100_nl
  let c_gap : ℝ := ((1 - P.α_42) - P.α'_42) * (P.β₂ - eps12 P.epsBal)
  have hc_gap_pos : 0 < c_gap := by
    have h1 : 0 < (1 - P.α_42) - P.α'_42 := by linarith
    exact mul_pos h1 hβ42_0
  let m0_gap : ℕ := Nat.ceil (2 / c_gap) + 1
  refine ⟨max (max m0_37 m0_36) (max m0_42 m0_gap), ?_⟩
  intro m_min hm_min V _ _ D r hDloop bal
  have hm37 : m0_37 ≤ bal.m :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hm_min bal.hm_min)
  have hm36 : m0_36 ≤ bal.m :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans hm_min bal.hm_min)
  have hm42 : m0_42 ≤ bal.m :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hm_min bal.hm_min)
  have hmgap : m0_gap ≤ bal.m :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hm_min bal.hm_min)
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
  have hm_pos : (0 : ℝ) < (bal.m : ℝ) := by
    have : 0 < bal.m := by have := bal.hm0; omega
    exact Nat.cast_pos.mpr this
  let redB : ℝ := P.α'_42 * (P.β₂ - eps12 P.epsBal) * (bal.m : ℝ)
  have hredB_pos : 0 < redB := mul_pos (mul_pos hα'0 hβ42_0) hm_pos
  have hslice_build : ∀ i : Fin bal.rp,
      ∃ (rs : ReadySlice D bal.kap bal.m P.p redB P.dH3 P.epsS) (H3i : Finset (V × V)),
        rs.G ⊆ (bal.slices i).G ∧
        H3i ⊆ (bal.slices i).G ∧
        Disjoint H3i rs.G ∧
        ∀ j : Fin rs.k,
          StableSuperregular P.epsS P.dH3
            (pairPart H3i (rs.cl j) (rs.cl (rs.σ j)))
            (rs.cl j) (rs.cl (rs.σ j))
            (P.β₁ * (bal.m : ℝ) / (P.p : ℝ)) := by
    intro i
    let S := bal.slices i
    refine build_ready_slice hDloop hP43 S hred_le_kap ?_ ?_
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
        rw [hEq]
        simpa [γ37] using hJsup 1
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
        rw [sum_filter_fst_eq, sum_filter_snd_eq]
        exact S.hBal j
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
        rw [hring]
        exact hH'deg x
      have hres := (h36 bal.m hm36 (S.cl j) (S.cl (S.σ j)) (S.cl j) (S.cl (S.σ j))
        H3p H' (S.hcard j) (S.hcard (S.σ j)) hdisjAB
        (Finset.Subset.refl _) (Finset.Subset.refl _)
        (by simp; positivity) (by simp; positivity)
        hH'sub hH3mem hdel).2 hH3_sup
      rw [← hepsS_eq] at hres
      exact hres
  choose rs H3 hGsub_bal hH3sub_bal hH3_disj_own hH3_stable using hslice_build
  refine ⟨{
    base := {
      rp := bal.rp
      kap := bal.kap
      hkap := bal.hkap
      m := bal.m
      hm0 := bal.hm0
      p := P.p
      hp5 := hp5
      β₁ := P.β₁
      hβ₁0 := hβ₁0
      hβ₁1 := hβ₁1
      redB := redB
      hredB := hredB_pos
      epsS := P.epsS
      heps0 := hepsS0
      heps1 := hepsS1
      dS := P.dH3
      hdS0 := hdH30
      hdS1 := hdH31
      htele := h100_epsS
      slices := rs
      hdisjSlices := fun i j hij =>
        Disjoint.mono (hGsub_bal i) (hGsub_bal j) (bal.hdisjSlices i j hij)
      H3 := H3
      hH3sub := fun i => (hH3sub_bal i).trans (bal.slices i).hGsub
      hH3disj := fun i j => by
        by_cases hij : i = j
        · subst hij; exact hH3_disj_own i
        · exact Disjoint.mono (hH3sub_bal i) (hGsub_bal j) (bal.hdisjSlices i j hij)
      hH3sup := fun i j _ _ _ _ => hH3_stable i j
      hcount := bal.hcount
      hcountle := bal.hcountle
    }
    hm_min := bal.hm_min
    hp_eq := rfl
    hβ₁_eq := rfl
    hepsS_eq := rfl
    hdS_eq := rfl
    hkap_approx := bal.hkap_approx
    hH3disjSelf := fun i j hij =>
      Disjoint.mono (hH3sub_bal i) (hH3sub_bal j) (bal.hdisjSlices i j hij)
  }⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Slice.Main
