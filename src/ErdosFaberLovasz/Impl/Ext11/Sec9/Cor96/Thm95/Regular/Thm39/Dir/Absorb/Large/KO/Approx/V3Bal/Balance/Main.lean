import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoV3Bal
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Balance.RobustFlow
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Balance.MatchingPeel

/-!
# Osthus–Staden Sections 5.8–5.9: Balancing `RedCertV2` into `BalCert` under `GoodS5ParamsV3Bal`

Proves `ErdosFaberLovasz.Specs.Thm39DirKoV3Bal.BalanceV3Statement`:
1. For each slice `i : Fin rc.rp`, computes a vertex- and edge-capacitated integer balancing
   flow `f_i` on `R_star_i` via `RobustFlow.exists_robust_balancing_flow`, and aggregates it
   along `balEdge` into demands `F_i : Fin k_i → Fin k_i → ℕ` on `Tout_i × Tin_i`.
2. Independently for each base-cluster pair `(a, b) : Fin K_base × Fin K_base`, sequentially
   peels pairwise edge-disjoint subgraphs from `pairPart H2 (base a) (base b)` across slices
   `i : Fin rc.rp` using `MatchingPeel.peel_bounded_degree`.
3. Assembles `R_i := R_red_i ∪ R_bal_i`, `G_i := G0_i ∪ R_i`, verifying all `BalSlice` and
   `BalCert` invariants.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Balance.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoV2
open ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalBuild
open ErdosFaberLovasz.Specs.Thm39DirKoV3Bal
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Balance.RobustFlow
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Balance.MatchingPeel

section ParameterBounds

private lemma balDH2_pos {α τ ν η : ℝ} {P : S5Params}
    (hP : GoodS5ParamsV3Bal α τ ν η P) : 0 < balDH2 α ν η P := by
  rcases hP.1.1.1 with ⟨hα0, _, _, _, hν0, _, hη0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdH2_0, _, _⟩
  unfold balDH2
  exact lt_min hdH2_0 (by positivity)

private lemma balDH2_le_one {α τ ν η : ℝ} {P : S5Params}
    (hP : GoodS5ParamsV3Bal α τ ν η P) : balDH2 α ν η P ≤ 1 := by
  rcases hP.1.1.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdH2_1, _⟩
  unfold balDH2
  exact le_trans (min_le_left _ _) (le_of_lt hdH2_1)

private lemma balNuStar_pos {α τ ν η : ℝ} {P : S5Params}
    (hP : GoodS5ParamsV3Bal α τ ν η P) : 0 < balNuStar ν := by
  have hν0 : 0 < ν := hP.1.1.1.2.2.2.2.1
  unfold balNuStar; positivity

private lemma balNuStar_le_balTauStar {α τ ν η : ℝ} {P : S5Params}
    (hP : GoodS5ParamsV3Bal α τ ν η P) : balNuStar ν ≤ balTauStar τ := by
  have hV := hP.1.1.1
  have hν0 : 0 < ν := hV.2.2.2.2.1
  have hντ : ν ≤ τ := hV.2.2.2.2.2.1
  have hτ1 : τ < 1 := hV.2.2.2.1
  have hν1 : ν ≤ 1 := le_trans hντ (le_of_lt hτ1)
  unfold balNuStar balTauStar
  have h1 : (ν / 4) ^ 3 ≤ ν / 4 := by nlinarith [sq_nonneg (ν / 4)]
  linarith

private lemma four_balTauStar_le_balAlphaStar {α τ ν η : ℝ} {P : S5Params}
    (hP : GoodS5ParamsV3Bal α τ ν η P) : 4 * balTauStar τ ≤ balAlphaStar α := by
  have hα0 : 0 < α := hP.1.1.1.1
  have hτα : τ ≤ α / 600 := hP.1.2.1
  unfold balTauStar balAlphaStar
  linarith

private lemma balDeltaRed_nonneg {α τ ν η : ℝ} {P : S5Params}
    (hP : GoodS5ParamsV3Bal α τ ν η P) : 0 ≤ balDeltaRed α τ ν η P := by
  rcases hP.1.1.1 with ⟨_, _, hτ0, _, _, _, _, _, hp5, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hβ2e, _, hα', _, _, hα42, _⟩
  have hdH2 : 0 < balDH2 α ν η P := balDH2_pos hP
  have hνs : 0 < balNuStar ν := balNuStar_pos hP
  have hτs : 0 < balTauStar τ := by unfold balTauStar; positivity
  have hp : (0 : ℝ) < (P.p : ℝ) := by positivity
  unfold balDeltaRed
  have h1m : 0 ≤ 1 - P.α_42 := by linarith
  positivity

/-- Global bound `rc.rp ≤ 4 * |V| / (P.β₁ * rc.m)` from pairwise disjointness of
`(slices i).G0` and `(slices i).R_red` inside `D`. -/
private lemma rp_mul_beta1_mul_m_le {V : Type} [Fintype V] [DecidableEq V]
    {D : Finset (V × V)} {α τ ν η : ℝ} {r : ℕ} {P : S5Params} {m_min : ℕ}
    (hP : GoodS5ParamsV3Bal α τ ν η P)
    (rc : RedCertV2 V D α τ ν η r P m_min) :
    (rc.rp : ℝ) * (P.β₁ / 4) * (rc.m : ℝ) ≤ (Fintype.card V : ℝ) := by
  rcases hP.1.1.1 with ⟨_, _, _, _, _, _, _, hη1, _, _, _, _, hβ1_pos, _, hdH3_pos, _, _, _, hdH3_β2, he0, he1, _, h100, _⟩
  have h1m_β1 : (1 - η / 2) * P.β₁ ≤ (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) := hP.1.2.2.2.2.2.1
  -- Pick any vertex v0 ∈ V (exists since rp > 0, k ≥ 3, m ≥ 16)
  let S0 := rc.slices ⟨0, rc.hrp⟩
  have hk0 : 0 < S0.k := by have := S0.hk3; omega
  have hcl_ne : (S0.cl ⟨0, hk0⟩).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc := S0.hcard ⟨0, hk0⟩
    rw [hemp, Finset.card_empty] at hc
    have := rc.hm0; omega
  obtain ⟨v0, _⟩ := hcl_ne
  -- For every slice i, dOut (G0_i ∪ R_red_i) v0 ≥ (P.β₁ / 4) * m
  have hslice_deg : ∀ i : Fin rc.rp,
      (P.β₁ / 4) * (rc.m : ℝ) ≤ (dOut ((rc.slices i).G0 ∪ (rc.slices i).R_red) v0 : ℝ) := by
    intro i
    let Si := rc.slices i
    have hdisj_i : Disjoint Si.G0 Si.R_red := Si.hDisjG0R
    have hsplit : dOut (Si.G0 ∪ Si.R_red) v0 = dOut Si.G0 v0 + dOut Si.R_red v0 := by
      unfold dOut
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_i)]
    by_cases hv : v0 ∈ Si.exc
    · have hR : dOut Si.R_red v0 = rc.kap := Si.hExcOut v0 hv
      have hkap_ge : (1 / 2) * ((1 - P.α_42) * (P.β₂ - eps12 P.epsBal) * (rc.m : ℝ)) ≤ (rc.kap : ℝ) := by
        have h1 := (abs_le.mp rc.hkap_approx).1
        have h2 := rc.hkap_lb
        linarith
      have hβ1_le : (P.β₁ / 4) * (rc.m : ℝ) ≤ (rc.kap : ℝ) := by
        have hm0 : (0 : ℝ) ≤ (rc.m : ℝ) := Nat.cast_nonneg _
        have hhalf : (1 / 2 : ℝ) * P.β₁ ≤ (1 - η / 2) * P.β₁ := by nlinarith only [hη1, hβ1_pos]
        nlinarith only [hkap_ge, h1m_β1, hhalf, hm0]
      have hge : (rc.kap : ℝ) ≤ (dOut (Si.G0 ∪ Si.R_red) v0 : ℝ) := by
        rw [hsplit, hR, Nat.cast_add]; linarith only [Nat.cast_nonneg (α := ℝ) (dOut Si.G0 v0)]
      linarith only [hβ1_le, hge]
    · have hex : ∃ j : Fin Si.k, v0 ∈ Si.cl j := by
        by_contra hnot; push_neg at hnot
        exact hv ((Si.hcover v0).mpr hnot)
      obtain ⟨j, hj⟩ := hex
      have hsup := (Si.hG0Sup j).2.1 v0 hj
      have h1 := (abs_le.mp hsup).1
      rw [Si.hcard (Si.σ j)] at h1
      have hpair_le : pairArcCard (pairPart Si.G0 (Si.cl j) (Si.cl (Si.σ j))) {v0} (Si.cl (Si.σ j)) ≤
          dOut Si.G0 v0 := by
        unfold pairArcCard pairPart dOut
        refine Finset.card_le_card fun a ha => ?_
        simp only [Finset.mem_filter, Finset.mem_singleton] at ha ⊢
        exact ⟨ha.1.1, ha.2.1⟩
      have heps_le : P.epsBal ≤ P.β₁ / 2 := by
        have h12 : P.epsBal ≤ eps12 P.epsBal := by
          unfold eps12
          calc P.epsBal = Real.rpow P.epsBal 1 := (Real.rpow_one P.epsBal).symm
            _ ≤ Real.rpow P.epsBal ((1 : ℝ) / 12) :=
              Real.rpow_le_rpow_of_exponent_ge he0 (le_of_lt he1) (by norm_num)
        have hβ2_le : P.β₂ ≤ P.β₁ := by linarith
        linarith
      have hG0_ge : (P.β₁ / 4) * (rc.m : ℝ) ≤ (dOut Si.G0 v0 : ℝ) := by
        have hleR : (pairArcCard (pairPart Si.G0 (Si.cl j) (Si.cl (Si.σ j))) {v0} (Si.cl (Si.σ j)) : ℝ) ≤
            (dOut Si.G0 v0 : ℝ) := by exact_mod_cast hpair_le
        have hm0 : (0 : ℝ) ≤ (rc.m : ℝ) := Nat.cast_nonneg _
        nlinarith only [h1, hleR, heps_le, hβ1_pos, hm0]
      have hge : (dOut Si.G0 v0 : ℝ) ≤ (dOut (Si.G0 ∪ Si.R_red) v0 : ℝ) := by
        rw [hsplit, Nat.cast_add]; linarith only [Nat.cast_nonneg (α := ℝ) (dOut Si.R_red v0)]
      linarith only [hG0_ge, hge]
  -- Sum over all i : Fin rc.rp; the sets (G0_i ∪ R_red_i) are pairwise disjoint subsets of D
  have hsum_le_D : ∑ i : Fin rc.rp, dOut ((rc.slices i).G0 ∪ (rc.slices i).R_red) v0 ≤ dOut D v0 := by
    have hdisj_all : ∀ i ∈ (Finset.univ : Finset (Fin rc.rp)),
        ∀ j ∈ (Finset.univ : Finset (Fin rc.rp)), i ≠ j →
        Disjoint (((rc.slices i).G0 ∪ (rc.slices i).R_red).filter (fun a => a.1 = v0))
                 (((rc.slices j).G0 ∪ (rc.slices j).R_red).filter (fun a => a.1 = v0)) := by
      intro i _ j _ hij
      refine Finset.disjoint_filter_filter ?_
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨rc.hdisjG0 i j hij, rc.hdisjG0R i j⟩,
             ⟨(rc.hdisjG0R j i).symm, rc.hdisjR i j hij⟩⟩
    have hsub_D : (Finset.univ : Finset (Fin rc.rp)).biUnion
        (fun i => ((rc.slices i).G0 ∪ (rc.slices i).R_red).filter (fun a => a.1 = v0)) ⊆
        D.filter (fun a => a.1 = v0) := by
      intro a ha
      rcases Finset.mem_biUnion.mp ha with ⟨i, _, hai⟩
      rcases Finset.mem_filter.mp hai with ⟨haU, ha1⟩
      refine Finset.mem_filter.mpr ⟨?_, ha1⟩
      rcases Finset.mem_union.mp haU with haG | haR
      · exact (rc.slices i).hG0sub haG
      · exact (rc.slices i).hRredSub haR
    unfold dOut
    rw [← Finset.card_biUnion hdisj_all]
    exact Finset.card_le_card hsub_D
  have hdOut_le : dOut D v0 ≤ Fintype.card V := by
    unfold dOut
    have hinj : Set.InjOn Prod.snd (D.filter (fun a => a.1 = v0) : Set (V × V)) := by
      intro a ha b hb hEq
      exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hEq
    calc (D.filter (fun a => a.1 = v0)).card
        = ((D.filter (fun a => a.1 = v0)).image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  have hsum_R : (rc.rp : ℝ) * (P.β₁ / 4) * (rc.m : ℝ) ≤
      (∑ i : Fin rc.rp, (dOut ((rc.slices i).G0 ∪ (rc.slices i).R_red) v0 : ℝ)) := by
    calc (rc.rp : ℝ) * (P.β₁ / 4) * (rc.m : ℝ)
        = ∑ _i : Fin rc.rp, ((P.β₁ / 4) * (rc.m : ℝ)) := by simp [mul_assoc]
      _ ≤ ∑ i : Fin rc.rp, (dOut ((rc.slices i).G0 ∪ (rc.slices i).R_red) v0 : ℝ) :=
          Finset.sum_le_sum fun i _ => hslice_deg i
  have hle_V : (∑ i : Fin rc.rp, (dOut ((rc.slices i).G0 ∪ (rc.slices i).R_red) v0 : ℝ)) ≤
      (Fintype.card V : ℝ) := by
    exact_mod_cast le_trans hsum_le_D hdOut_le
  linarith

/-- Consequence: for every slice `i`, `rc.rp * P.β₁ ≤ 32 * P.p * |(Tout_i ∪ Tin_i)|`. -/
private lemma rp_beta1_le_32_p_Kstar {V : Type} [Fintype V] [DecidableEq V]
    {D : Finset (V × V)} {α τ ν η : ℝ} {r : ℕ} {P : S5Params} {m_min : ℕ}
    (hP : GoodS5ParamsV3Bal α τ ν η P)
    (rc : RedCertV2 V D α τ ν η r P m_min)
    (i : Fin rc.rp) :
    (rc.rp : ℝ) * P.β₁ ≤ 32 * (P.p : ℝ) * (((rc.slices i).Tout ∪ (rc.slices i).Tin).card : ℝ) := by
  have h1 := rp_mul_beta1_mul_m_le hP rc
  have h2 := (rc.slices i).hTall_ratio
  have hm_pos : (0 : ℝ) < (rc.m : ℝ) := by have := rc.hm0; positivity
  have hmul : (rc.rp : ℝ) * P.β₁ * (rc.m : ℝ) ≤
      32 * (P.p : ℝ) * (((rc.slices i).Tout ∪ (rc.slices i).Tin).card : ℝ) * (rc.m : ℝ) := by
    linarith
  exact le_of_mul_le_mul_right hmul hm_pos

end ParameterBounds

section SliceBalancing

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Helper: `Tout` and `Tin` are disjoint in any `RedSliceV2` (from `hSpacing` at `t = 1`). -/
private lemma disjoint_Tout_Tin {D H2 : Finset (V × V)} {K_base : ℕ} {base : Fin K_base → Finset V}
    {α τ ν η : ℝ} {kap m : ℕ} {P : S5Params}
    (hP : GoodS5ParamsV3Bal α τ ν η P)
    (S : RedSliceV2 V D H2 K_base base α τ ν η kap m P) :
    Disjoint S.Tout S.Tin := by
  rw [Finset.disjoint_left]
  intro v hvOut hvIn
  rw [S.hTin_eq] at hvIn
  rcases Finset.mem_image.mp hvIn with ⟨u, huOut, rfl⟩
  have hp5 : 5 ≤ P.p := hP.1.1.1.2.2.2.2.2.2.2.2.1
  have hsp := S.hSpacing u huOut 1 (le_refl 1) (by omega)
  simp only [pow_one] at hsp
  exact hsp hvOut

/-- Aggregated balancing flow `F : Fin S.k → Fin S.k → ℕ` on `Tout × Tin` for a single slice. -/
private structure SliceFlow {D H2 : Finset (V × V)} {K_base : ℕ} {base : Fin K_base → Finset V}
    {α τ ν η : ℝ} {kap m : ℕ} {P : S5Params}
    (S : RedSliceV2 V D H2 K_base base α τ ν η kap m P) (C_edge C_vtx : ℕ) where
  F : Fin S.k → Fin S.k → ℕ
  hsupp : ∀ u v, 0 < F u v → u ∈ S.Tout ∧ v ∈ S.Tin
  hcap : ∀ u v, F u v ≤ 4 * C_edge
  hdense : ∀ u v, 0 < F u v →
    balDH2 α ν η P * ((m / 2 : ℕ) : ℝ) ^ 2 ≤ ((pairPart H2 (S.W u) (S.W v)).card : ℝ)
  hout_le : ∀ u ∈ S.Tout, ∑ v ∈ S.Tin, F u v ≤ 2 * C_vtx
  hin_le : ∀ v ∈ S.Tin, ∑ u ∈ S.Tout, F u v ≤ 2 * C_vtx
  hbal : ∀ j ∈ S.Tout,
    (S.R_red.filter (fun a => a.1 ∈ S.cl j)).card + ∑ v ∈ S.Tin, F j v =
    (S.R_red.filter (fun a => a.2 ∈ S.cl (S.σ j))).card + ∑ u ∈ S.Tout, F u (S.σ j)

/-- Construct `SliceFlow` for a single slice `S` via `RobustFlow.exists_robust_balancing_flow`. -/
private lemma exists_sliceFlow {D H2 : Finset (V × V)} {K_base : ℕ} {base : Fin K_base → Finset V}
    {α τ ν η : ℝ} {kap m : ℕ} {P : S5Params}
    (hP : GoodS5ParamsV3Bal α τ ν η P)
    (S : RedSliceV2 V D H2 K_base base α τ ν η kap m P) :
    let U := S.Tout ∪ S.Tin
    let M : ℝ := balDeltaRed α τ ν η P * (m : ℝ) ^ 2
    let C_edge : ℕ := Nat.ceil (2 * M / ((balNuStar ν) ^ 2 * (U.card : ℝ)))
    let C_vtx : ℕ := Nat.ceil (2 * M / balNuStar ν)
    Nonempty (SliceFlow S C_edge C_vtx) := by
  intro U M C_edge C_vtx
  have hdisj : Disjoint S.Tout S.Tin := disjoint_Tout_Tin hP S
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
    have hne : U.Nonempty := S.hTout_nonempty.mono Finset.subset_union_left
    exact_mod_cast hne.card_pos
  have hνs_pos : 0 < balNuStar ν := balNuStar_pos hP
  have hαs_pos : 0 < balAlphaStar α := by have := hP.1.1.1.1; unfold balAlphaStar; positivity
  have hντ : balNuStar ν ≤ balTauStar τ := balNuStar_le_balTauStar hP
  have hτα : 4 * balTauStar τ ≤ balAlphaStar α := four_balTauStar_le_balAlphaStar hP
  have hM_nonneg : 0 ≤ M := mul_nonneg (balDeltaRed_nonneg hP) (sq_nonneg _)
  -- Define demand on Fin S.k: supported on Tout, zero on Tin
  let aCnt : Fin S.k → ℕ := fun j => (S.R_red.filter (fun a => a.1 ∈ S.cl j)).card
  let bCnt : Fin S.k → ℕ := fun j => (S.R_red.filter (fun a => a.2 ∈ S.cl (S.σ j))).card
  let demand : Fin S.k → ℤ := fun u =>
    if u ∈ S.Tout then (bCnt u : ℤ) - (aCnt u : ℤ) else 0
  -- Prove ∑ u ∈ U, demand u = 0
  have hsum_a : ∑ j ∈ S.Tout, aCnt j + S.exc.card * kap = S.R_red.card := by
    have hpart : S.R_red = S.R_red.filter (fun a => a.1 ∉ S.exc) ∪ S.R_red.filter (fun a => a.1 ∈ S.exc) := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj_p : Disjoint (S.R_red.filter (fun a => a.1 ∉ S.exc)) (S.R_red.filter (fun a => a.1 ∈ S.exc)) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have h1 : (S.R_red.filter (fun a => a.1 ∉ S.exc)).card = ∑ j ∈ S.Tout, aCnt j := by
      have hbi : S.R_red.filter (fun a => a.1 ∉ S.exc) =
          S.Tout.biUnion (fun j => S.R_red.filter (fun a => a.1 ∈ S.cl j)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨ha, hne⟩
          obtain ⟨j, hj, haw⟩ := S.hRred_out_supp a ha hne
          exact ⟨j, hj, ha, S.hWsub j haw⟩
        · rintro ⟨j, _, ha, hacl⟩
          refine ⟨ha, fun hexc => (S.hcover a.1).mp hexc j hacl⟩
      rw [hbi, Finset.card_biUnion]
      intro j1 _ j2 _ hne
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact Finset.disjoint_left.mp (S.hdisj j1 j2 hne) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have h2 : (S.R_red.filter (fun a => a.1 ∈ S.exc)).card = S.exc.card * kap := by
      have hbi : S.R_red.filter (fun a => a.1 ∈ S.exc) =
          S.exc.biUnion (fun x => S.R_red.filter (fun a => a.1 = x)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨ha, hx⟩; exact ⟨a.1, hx, ha, rfl⟩
        · rintro ⟨x, hx, ha, rfl⟩; exact ⟨ha, hx⟩
      rw [hbi, Finset.card_biUnion]
      · calc ∑ x ∈ S.exc, (S.R_red.filter (fun a => a.1 = x)).card
            = ∑ _x ∈ S.exc, kap := Finset.sum_congr rfl fun x hx => S.hExcOut x hx
          _ = S.exc.card * kap := by simp
      · intro x1 _ x2 _ hne
        rw [Finset.disjoint_left]; intro a h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    conv_rhs => rw [hpart, Finset.card_union_of_disjoint hdisj_p, h1, h2]
  have hsum_b : ∑ j ∈ S.Tout, bCnt j + S.exc.card * kap = S.R_red.card := by
    have hpart : S.R_red = S.R_red.filter (fun a => a.2 ∉ S.exc) ∪ S.R_red.filter (fun a => a.2 ∈ S.exc) := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj_p : Disjoint (S.R_red.filter (fun a => a.2 ∉ S.exc)) (S.R_red.filter (fun a => a.2 ∈ S.exc)) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have h1 : (S.R_red.filter (fun a => a.2 ∉ S.exc)).card = ∑ j ∈ S.Tout, bCnt j := by
      have hbi : S.R_red.filter (fun a => a.2 ∉ S.exc) =
          S.Tout.biUnion (fun j => S.R_red.filter (fun a => a.2 ∈ S.cl (S.σ j))) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨ha, hne⟩
          obtain ⟨j', hj', haw⟩ := S.hRred_in_supp a ha hne
          rw [S.hTin_eq] at hj'
          rcases Finset.mem_image.mp hj' with ⟨j, hj, rfl⟩
          exact ⟨j, hj, ha, S.hWsub (S.σ j) haw⟩
        · rintro ⟨j, _, ha, hacl⟩
          refine ⟨ha, fun hexc => (S.hcover a.2).mp hexc (S.σ j) hacl⟩
      rw [hbi, Finset.card_biUnion]
      intro j1 _ j2 _ hne
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact Finset.disjoint_left.mp (S.hdisj (S.σ j1) (S.σ j2) (fun h => hne (S.σ.injective h)))
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have h2 : (S.R_red.filter (fun a => a.2 ∈ S.exc)).card = S.exc.card * kap := by
      have hbi : S.R_red.filter (fun a => a.2 ∈ S.exc) =
          S.exc.biUnion (fun x => S.R_red.filter (fun a => a.2 = x)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨ha, hx⟩; exact ⟨a.2, hx, ha, rfl⟩
        · rintro ⟨x, hx, ha, rfl⟩; exact ⟨ha, hx⟩
      rw [hbi, Finset.card_biUnion]
      · calc ∑ x ∈ S.exc, (S.R_red.filter (fun a => a.2 = x)).card
            = ∑ _x ∈ S.exc, kap := Finset.sum_congr rfl fun x hx => S.hExcIn x hx
          _ = S.exc.card * kap := by simp
      · intro x1 _ x2 _ hne
        rw [Finset.disjoint_left]; intro a h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    conv_rhs => rw [hpart, Finset.card_union_of_disjoint hdisj_p, h1, h2]
  have hbal_dem : ∑ u ∈ U, demand u = 0 := by
    rw [Finset.sum_union hdisj]
    have hTin0 : ∑ u ∈ S.Tin, demand u = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hnot : u ∉ S.Tout := Finset.disjoint_right.mp hdisj hu
      simp [demand, hnot]
    rw [hTin0, add_zero]
    have hTout_eq : ∑ u ∈ S.Tout, demand u = ∑ u ∈ S.Tout, ((bCnt u : ℤ) - (aCnt u : ℤ)) :=
      Finset.sum_congr rfl fun u hu => by simp [demand, hu]
    rw [hTout_eq, Finset.sum_sub_distrib]
    have hEqN : ∑ u ∈ S.Tout, bCnt u = ∑ u ∈ S.Tout, aCnt u := by omega
    have hEqZ : (∑ u ∈ S.Tout, (bCnt u : ℤ)) = ∑ u ∈ S.Tout, (aCnt u : ℤ) := by exact_mod_cast hEqN
    omega
  have hbd_dem : ∀ u ∈ U, |(demand u : ℝ)| ≤ M := by
    intro u _
    by_cases hu : u ∈ S.Tout
    · simp only [demand, if_pos hu, Int.cast_sub, Int.cast_natCast]
      rw [abs_sub_comm]
      exact S.hRred_imbal u hu
    · simp only [demand, if_neg hu, Int.cast_zero, abs_zero]
      exact hM_nonneg
  -- Verify capacity inequalities
  have hC_edge : 2 * M ≤ (C_edge : ℝ) * (balNuStar ν) ^ 2 * (U.card : ℝ) := by
    have hpos : 0 < (balNuStar ν) ^ 2 * (U.card : ℝ) := by positivity
    have h1 := Nat.le_ceil (2 * M / ((balNuStar ν) ^ 2 * (U.card : ℝ)))
    have h2 := (div_le_iff₀ hpos).mp h1
    linarith
  have hC_edge_α : M ≤ (C_edge : ℝ) * (balAlphaStar α / 2) * (U.card : ℝ) := by
    have hν2_le : (balNuStar ν) ^ 2 ≤ balAlphaStar α := by
      have hν_le_1 : balNuStar ν ≤ 1 := by
        have hV := hP.1.1.1
        have : ν ≤ 1 := le_trans hV.2.2.2.2.2.1 (le_of_lt hV.2.2.2.1)
        unfold balNuStar; nlinarith [hV.2.2.2.2.1, sq_nonneg (ν / 4)]
      have h1 : (balNuStar ν) ^ 2 ≤ balNuStar ν := by nlinarith
      linarith
    have hmul : (C_edge : ℝ) * (balNuStar ν) ^ 2 * (U.card : ℝ) ≤
        (C_edge : ℝ) * balAlphaStar α * (U.card : ℝ) := by
      have h0 : 0 ≤ (C_edge : ℝ) * (U.card : ℝ) := by positivity
      nlinarith
    linarith
  have hC_vtx : 2 * M ≤ (C_vtx : ℝ) * balNuStar ν := by
    have h1 := Nat.le_ceil (2 * M / balNuStar ν)
    exact (div_le_iff₀ hνs_pos).mp h1
  have hC_vtx_M : M ≤ (C_vtx : ℝ) := by
    have hν_le_1 : balNuStar ν ≤ 1 := by
      have hV := hP.1.1.1
      have : ν ≤ 1 := le_trans hV.2.2.2.2.2.1 (le_of_lt hV.2.2.2.1)
      unfold balNuStar; nlinarith [hV.2.2.2.2.1, sq_nonneg (ν / 4)]
    have h1 : (C_vtx : ℝ) * balNuStar ν ≤ (C_vtx : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hν_le_1 (Nat.cast_nonneg _)
    linarith
  obtain ⟨f, hf_supp, hf_cap, hf_vtx, hf_bal⟩ :=
    exists_robust_balancing_flow U S.R_star (balAlphaStar α) (balTauStar τ) (balNuStar ν) M
      hαs_pos hνs_pos hντ hτα hM_nonneg S.hRstar_sub S.hRstar_deg S.hRstar_exp
      demand hbal_dem hbd_dem C_edge C_vtx hC_edge hC_edge_α hC_vtx hC_vtx_M
  -- Aggregate f along balEdge
  let F : Fin S.k → Fin S.k → ℕ := fun u v =>
    if u ∈ S.Tout ∧ v ∈ S.Tin then
      f u v + f u (S.σ.symm v) + f (S.σ u) v + f (S.σ u) (S.σ.symm v)
    else 0
  have hbalEdge_four : ∀ u ∈ S.Tout, ∀ v ∈ S.Tin,
      balEdge S.σ S.Tin u v = (u, v) ∧
      balEdge S.σ S.Tin u (S.σ.symm v) = (u, v) ∧
      balEdge S.σ S.Tin (S.σ u) v = (u, v) ∧
      balEdge S.σ S.Tin (S.σ u) (S.σ.symm v) = (u, v) := by
    intro u hu v hv
    have hu_not_in : u ∉ S.Tin := Finset.disjoint_left.mp hdisj hu
    have hσu_in : S.σ u ∈ S.Tin := by rw [S.hTin_eq]; exact Finset.mem_image_of_mem _ hu
    have hσv_out : S.σ.symm v ∈ S.Tout := by
      rw [S.hTin_eq] at hv
      rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
      simpa using hw
    have hσv_not_in : S.σ.symm v ∉ S.Tin := Finset.disjoint_left.mp hdisj hσv_out
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [balEdge, hu_not_in, hv, hσu_in, hσv_not_in]
  -- Sum identities for F
  have hsum_F_out : ∀ u ∈ S.Tout,
      ∑ v ∈ S.Tin, F u v = ∑ w ∈ U, f u w + ∑ w ∈ U, f (S.σ u) w := by
    intro u hu
    have h1 : ∑ v ∈ S.Tin, F u v =
        (∑ v ∈ S.Tin, f u v + ∑ v ∈ S.Tin, f u (S.σ.symm v)) +
        (∑ v ∈ S.Tin, f (S.σ u) v + ∑ v ∈ S.Tin, f (S.σ u) (S.σ.symm v)) := by
      have hcongr : ∑ v ∈ S.Tin, F u v =
          ∑ v ∈ S.Tin, ((f u v + f u (S.σ.symm v)) + (f (S.σ u) v + f (S.σ u) (S.σ.symm v))) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        dsimp only [F]; rw [if_pos ⟨hu, hv⟩]; ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hbij : ∀ g : Fin S.k → ℕ, ∑ v ∈ S.Tin, g (S.σ.symm v) = ∑ w ∈ S.Tout, g w := by
      intro g
      rw [S.hTin_eq, Finset.sum_image (fun a _ b _ h => S.σ.injective h)]
      simp
    rw [h1, hbij (f u), hbij (f (S.σ u)),
        add_comm (∑ v ∈ S.Tin, f u v), add_comm (∑ v ∈ S.Tin, f (S.σ u) v),
        ← Finset.sum_union hdisj, ← Finset.sum_union hdisj]
  have hsum_F_in : ∀ v ∈ S.Tin,
      ∑ u ∈ S.Tout, F u v = ∑ w ∈ U, f w v + ∑ w ∈ U, f w (S.σ.symm v) := by
    intro v hv
    have h1 : ∑ u ∈ S.Tout, F u v =
        (∑ u ∈ S.Tout, f u v + ∑ u ∈ S.Tout, f (S.σ u) v) +
        (∑ u ∈ S.Tout, f u (S.σ.symm v) + ∑ u ∈ S.Tout, f (S.σ u) (S.σ.symm v)) := by
      have hcongr : ∑ u ∈ S.Tout, F u v =
          ∑ u ∈ S.Tout, ((f u v + f (S.σ u) v) + (f u (S.σ.symm v) + f (S.σ u) (S.σ.symm v))) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        dsimp only [F]; rw [if_pos ⟨hu, hv⟩]; ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hbij : ∀ g : Fin S.k → ℕ, ∑ u ∈ S.Tout, g (S.σ u) = ∑ w ∈ S.Tin, g w := by
      intro g
      rw [S.hTin_eq, Finset.sum_image (fun a _ b _ h => S.σ.injective h)]
    rw [h1, hbij (fun w => f w v), hbij (fun w => f w (S.σ.symm v)),
        ← Finset.sum_union hdisj, ← Finset.sum_union hdisj]
  refine ⟨⟨F, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u v hpos
    by_contra hnot
    simp only [F, if_neg hnot] at hpos
    omega
  · intro u v
    by_cases h : u ∈ S.Tout ∧ v ∈ S.Tin
    · simp only [F, if_pos h]
      have h1 := hf_cap u v
      have h2 := hf_cap u (S.σ.symm v)
      have h3 := hf_cap (S.σ u) v
      have h4 := hf_cap (S.σ u) (S.σ.symm v)
      omega
    · simp [F, h]
  · intro u v hpos
    have huv : u ∈ S.Tout ∧ v ∈ S.Tin := by
      by_contra hnot; simp only [F, if_neg hnot] at hpos; omega
    simp only [F, if_pos huv] at hpos
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hbalEdge_four u huv.1 v huv.2
    by_cases h1 : 0 < f u v
    · have := S.hH2_dense (u, v) (hf_supp u v h1)
      simpa only [hb1] using this
    · by_cases h2 : 0 < f u (S.σ.symm v)
      · have := S.hH2_dense (u, S.σ.symm v) (hf_supp u (S.σ.symm v) h2)
        simpa only [hb2] using this
      · by_cases h3 : 0 < f (S.σ u) v
        · have := S.hH2_dense (S.σ u, v) (hf_supp (S.σ u) v h3)
          simpa only [hb3] using this
        · have h4 : 0 < f (S.σ u) (S.σ.symm v) := by omega
          have := S.hH2_dense (S.σ u, S.σ.symm v) (hf_supp (S.σ u) (S.σ.symm v) h4)
          simpa only [hb4] using this
  · intro u hu
    rw [hsum_F_out u hu]
    have h1 := (hf_vtx u (Finset.mem_union_left _ hu)).1
    have hσu_in : S.σ u ∈ S.Tin := by rw [S.hTin_eq]; exact Finset.mem_image_of_mem _ hu
    have h2 := (hf_vtx (S.σ u) (Finset.mem_union_right _ hσu_in)).1
    omega
  · intro v hv
    rw [hsum_F_in v hv]
    have h1 := (hf_vtx v (Finset.mem_union_right _ hv)).2
    have hσv_out : S.σ.symm v ∈ S.Tout := by
      rw [S.hTin_eq] at hv; rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩; simpa using hw
    have h2 := (hf_vtx (S.σ.symm v) (Finset.mem_union_left _ hσv_out)).2
    omega
  · intro j hj
    have hσj_in : S.σ j ∈ S.Tin := by rw [S.hTin_eq]; exact Finset.mem_image_of_mem _ hj
    have hσj_not_out : S.σ j ∉ S.Tout := Finset.disjoint_right.mp hdisj hσj_in
    rw [hsum_F_out j hj, hsum_F_in (S.σ j) hσj_in, Equiv.symm_apply_apply]
    have hb1 := hf_bal j (Finset.mem_union_left _ hj)
    have hb2 := hf_bal (S.σ j) (Finset.mem_union_right _ hσj_in)
    have hd1 : demand j = (bCnt j : ℤ) - (aCnt j : ℤ) := if_pos hj
    have hd2 : demand (S.σ j) = 0 := if_neg hσj_not_out
    rw [hd1] at hb1
    rw [hd2] at hb2
    rw [← Nat.cast_sum, ← Nat.cast_sum] at hb1 hb2
    change aCnt j + (∑ w ∈ U, f j w + ∑ w ∈ U, f (S.σ j) w) =
      bCnt j + (∑ w ∈ U, f w (S.σ j) + ∑ w ∈ U, f w j)
    omega

end SliceBalancing

section SequentialPeeling

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Sequential peeling of `rp` edge-disjoint bounded-degree subgraphs from a single
base-cluster pair `H_ab ⊆ base a × base b`. -/
private lemma peel_base_pair_seq
    {rp n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (H_ab : Finset (V × V))
    (A B : Fin rp → Finset V)
    (q cap_i : Fin rp → ℕ)
    (hA : ∀ i, (A i).card = n)
    (hB : ∀ i, (B i).card = n)
    (hq_le : ∀ i, q i ≤ cap_i i)
    (hdense : ∀ i, 0 < q i →
      (∑ j : Fin rp, cap_i j) + s * (2 * n) ≤ (pairPart H_ab (A i) (B i)).card) :
    ∃ E : Fin rp → Finset (V × V),
      (∀ i, E i ⊆ pairPart H_ab (A i) (B i)) ∧
      (∀ i, (E i).card = q i) ∧
      (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
      (∀ i (x : V), ((E i).filter (fun a => a.1 = x)).card ≤ q i / s + 1) ∧
      (∀ i (y : V), ((E i).filter (fun a => a.2 = y)).card ≤ q i / s + 1) := by
  suffices hprefix : ∀ (t : ℕ) (ht : t ≤ rp),
      ∃ E : Fin t → Finset (V × V),
        (∀ i : Fin t, E i ⊆ pairPart H_ab (A ⟨i.1, by omega⟩) (B ⟨i.1, by omega⟩)) ∧
        (∀ i : Fin t, (E i).card = q ⟨i.1, by omega⟩) ∧
        (∀ i j : Fin t, i ≠ j → Disjoint (E i) (E j)) ∧
        (∀ (i : Fin t) (x : V), ((E i).filter (fun a => a.1 = x)).card ≤ q ⟨i.1, by omega⟩ / s + 1) ∧
        (∀ (i : Fin t) (y : V), ((E i).filter (fun a => a.2 = y)).card ≤ q ⟨i.1, by omega⟩ / s + 1) by
    exact hprefix rp (le_refl rp)
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
           fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ t ih =>
    intro ht
    obtain ⟨Eprev, hsub_p, hcard_p, hdisj_p, hout_p, hin_p⟩ := ih (by omega)
    let i0 : Fin rp := ⟨t, ht⟩
    let used : Finset (V × V) := Finset.univ.biUnion Eprev
    -- Pick Enew ⊆ pairPart H_ab (A i0) (B i0) \ used
    have hex_new : ∃ Enew : Finset (V × V),
        Enew ⊆ pairPart H_ab (A i0) (B i0) \ used ∧
        Enew.card = q i0 ∧
        (∀ x : V, (Enew.filter (fun a => a.1 = x)).card ≤ q i0 / s + 1) ∧
        (∀ y : V, (Enew.filter (fun a => a.2 = y)).card ≤ q i0 / s + 1) := by
      by_cases hq0 : q i0 = 0
      · exact ⟨∅, Finset.empty_subset _, hq0.symm, fun _ => by simp, fun _ => by simp⟩
      have hqpos : 0 < q i0 := Nat.pos_of_ne_zero hq0
      have hused_le : used.card ≤ ∑ j : Fin t, cap_i ⟨j.1, by omega⟩ := by
        calc used.card
            ≤ ∑ j : Fin t, (Eprev j).card := Finset.card_biUnion_le
          _ = ∑ j : Fin t, q ⟨j.1, by omega⟩ := Finset.sum_congr rfl fun j _ => hcard_p j
          _ ≤ ∑ j : Fin t, cap_i ⟨j.1, by omega⟩ := Finset.sum_le_sum fun j _ => hq_le _
      have hsum_le_total : (∑ j : Fin t, cap_i ⟨j.1, by omega⟩) + cap_i i0 ≤ ∑ j : Fin rp, cap_i j := by
        let emb : Fin (t + 1) ↪ Fin rp := ⟨fun j => ⟨j.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have h1 : (∑ j : Fin t, cap_i ⟨j.1, by omega⟩) + cap_i i0 = ∑ j : Fin (t + 1), cap_i (emb j) := by
          rw [Fin.sum_univ_castSucc]; rfl
        rw [h1, ← Finset.sum_map Finset.univ emb cap_i]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hcard_sdiff : (pairPart H_ab (A i0) (B i0)).card ≤
          (pairPart H_ab (A i0) (B i0) \ used).card + used.card := by
        have hsub : pairPart H_ab (A i0) (B i0) ⊆ (pairPart H_ab (A i0) (B i0) \ used) ∪ used := by
          intro a ha
          by_cases h : a ∈ used
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, h⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hdense0 := hdense i0 hqpos
      have hq_cap := hq_le i0
      have hrem_card : q i0 + s * (2 * n) ≤ (pairPart H_ab (A i0) (B i0) \ used).card := by omega
      have hrem_mem : ∀ a ∈ pairPart H_ab (A i0) (B i0) \ used, a.1 ∈ A i0 ∧ a.2 ∈ B i0 := by
        intro a ha
        have h1 := (Finset.mem_sdiff.mp ha).1
        exact (Finset.mem_filter.mp h1).2
      exact peel_bounded_degree (hA i0) (hB i0) hn s hs (q i0) _ hrem_mem hrem_card
    obtain ⟨Enew, hnew_sub, hnew_card, hnew_out, hnew_in⟩ := hex_new
    have hnew_disj : ∀ j : Fin t, Disjoint (Eprev j) Enew := by
      intro j
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have hnot : a ∉ used := (Finset.mem_sdiff.mp (hnew_sub ha2)).2
      exact hnot (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ha1⟩)
    let E : Fin (t + 1) → Finset (V × V) := Fin.snoc Eprev Enew
    refine ⟨E, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [E, Fin.snoc_last, i0] using Finset.Subset.trans hnew_sub Finset.sdiff_subset
      · simpa [E, Fin.snoc_castSucc] using hsub_p j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [E, Fin.snoc_last, i0] using hnew_card
      · simpa [E, Fin.snoc_castSucc] using hcard_p j
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun h => (h rfl).elim) (fun j' _ => ?_) j
        simpa [E, Fin.snoc_last, Fin.snoc_castSucc] using (hnew_disj j').symm
      · refine Fin.lastCases (fun _ => ?_) (fun j' hij => ?_) j
        · simpa [E, Fin.snoc_last, Fin.snoc_castSucc] using hnew_disj i'
        · have hne : i' ≠ j' := fun h => hij (congrArg Fin.castSucc h)
          simpa [E, Fin.snoc_castSucc] using hdisj_p i' j' hne
    · intro i x
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [E, Fin.snoc_last, i0] using hnew_out x
      · simpa [E, Fin.snoc_castSucc] using hout_p j x
    · intro i y
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [E, Fin.snoc_last, i0] using hnew_in y
      · simpa [E, Fin.snoc_castSucc] using hin_p j y

end SequentialPeeling

section Assembly

variable {V : Type} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 800000 in
/-- Global edge-disjointness budget: `∑_i 4 * C_edge_i + s * m ≤ balDH2 * (m / 2)^2`. -/
private lemma global_peel_budget
    {D : Finset (V × V)} {α τ ν η : ℝ} {r : ℕ} {P : S5Params} {m_min : ℕ}
    (hP : GoodS5ParamsV3Bal α τ ν η P)
    (rc : RedCertV2 V D α τ ν η r P m_min) :
    let M : ℝ := balDeltaRed α τ ν η P * (rc.m : ℝ) ^ 2
    let C_edge : Fin rc.rp → ℕ := fun i =>
      Nat.ceil (2 * M / ((balNuStar ν) ^ 2 * (((rc.slices i).Tout ∪ (rc.slices i).Tin).card : ℝ)))
    let s : ℕ := Nat.floor (balDH2 α ν η P * (rc.m : ℝ) / 8)
    ((∑ i : Fin rc.rp, 4 * C_edge i : ℕ) : ℝ) + ((s * rc.m : ℕ) : ℝ) ≤
      balDH2 α ν η P * ((rc.m / 2 : ℕ) : ℝ) ^ 2 := by
  intro M C_edge s
  rcases hP.1.1.1 with ⟨hα0, hα1, hτ0, hτ1, hν0, hντ, hη0, hη1, hp5, _, _, _, hβ1_pos, _, hdH3_pos, _, hβ2_pos, _, hdH3_β2, hepsBal_pos, _, _, _, _, _, _, hepsS_pos, _, _, hβ2e_pos, _, hα'42_pos, _, hα42_pos, hα42_half, _⟩
  have hsum_v3 : P.β₁ + P.β₂ + P.dH3 + P.epsBal + P.epsS + P.α'_42 + P.α_42 ≤
      η * α ^ 2 * ν ^ 4 / 100000 := hP.2.1
  have hα'_le_v3 : P.α'_42 ≤ η * α ^ 2 * ν ^ 4 / 100000 := by linarith
  have hdH2_pos : 0 < balDH2 α ν η P := balDH2_pos hP
  have hνs_pos : 0 < balNuStar ν := balNuStar_pos hP
  have hm_even : ((rc.m / 2 : ℕ) : ℝ) = (rc.m : ℝ) / 2 := by
    obtain ⟨t, ht⟩ := rc.hm_even
    rw [ht, Nat.mul_div_right t (by omega)]; push_cast; ring
  have hm_ge16 : (16 : ℝ) ≤ (rc.m : ℝ) := by exact_mod_cast rc.hm0
  have hrp_pos : (0 : ℝ) < (rc.rp : ℝ) := by exact_mod_cast rc.hrp
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by positivity
  -- Term s * m ≤ (1/2) * balDH2 * (m/2)^2
  have hs_le : ((s * rc.m : ℕ) : ℝ) ≤ (1 / 2) * balDH2 α ν η P * ((rc.m / 2 : ℕ) : ℝ) ^ 2 := by
    have hfl : (s : ℝ) ≤ balDH2 α ν η P * (rc.m : ℝ) / 8 :=
      Nat.floor_le (by positivity)
    push_cast
    rw [hm_even]
    nlinarith
  -- Term 4 * rp ≤ (1/4) * balDH2 * (m/2)^2
  have h4rp_le : 4 * (rc.rp : ℝ) ≤ (1 / 4) * balDH2 α ν η P * ((rc.m / 2 : ℕ) : ℝ) ^ 2 := by
    have h1 := rc.hrp_small
    have hm2_ge8 : (8 : ℝ) ≤ ((rc.m / 2 : ℕ) : ℝ) := by rw [hm_even]; linarith
    have h2 : 4 * (rc.rp : ℝ) ≤ (1 / 4) * balDH2 α ν η P * ((rc.m / 2 : ℕ) : ℝ) := by
      push_cast at h1; linarith
    have h3 : 0 ≤ (1 / 4) * balDH2 α ν η P * ((rc.m / 2 : ℕ) : ℝ) := by positivity
    nlinarith
  -- Per-slice bound on 4 * C_edge i
  have hslice_ce : ∀ i : Fin rc.rp,
      (4 * C_edge i : ℝ) ≤
        256 * (P.p : ℝ) * M / ((rc.rp : ℝ) * P.β₁ * (balNuStar ν) ^ 2) + 4 := by
    intro i
    set Ki : ℝ := (((rc.slices i).Tout ∪ (rc.slices i).Tin).card : ℝ)
    have hKi_pos : 0 < Ki := by
      have hne : ((rc.slices i).Tout ∪ (rc.slices i).Tin).Nonempty :=
        (rc.slices i).hTout_nonempty.mono Finset.subset_union_left
      dsimp only [Ki]; exact_mod_cast hne.card_pos
    have hM_nn : 0 ≤ M := mul_nonneg (balDeltaRed_nonneg hP) (sq_nonneg _)
    have hceil : (C_edge i : ℝ) < 2 * M / ((balNuStar ν) ^ 2 * Ki) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hinv : 1 / Ki ≤ 32 * (P.p : ℝ) / ((rc.rp : ℝ) * P.β₁) := by
      rw [div_le_div_iff₀ hKi_pos (by positivity)]
      have h := rp_beta1_le_32_p_Kstar hP rc i
      linarith
    have hterm : 8 * M / ((balNuStar ν) ^ 2 * Ki) ≤
        256 * (P.p : ℝ) * M / ((rc.rp : ℝ) * P.β₁ * (balNuStar ν) ^ 2) := by
      have hrew1 : 8 * M / ((balNuStar ν) ^ 2 * Ki) = (8 * M / (balNuStar ν) ^ 2) * (1 / Ki) := by ring
      have hrew2 : 256 * (P.p : ℝ) * M / ((rc.rp : ℝ) * P.β₁ * (balNuStar ν) ^ 2) =
          (8 * M / (balNuStar ν) ^ 2) * (32 * (P.p : ℝ) / ((rc.rp : ℝ) * P.β₁)) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h4mul : 4 * (2 * M / ((balNuStar ν) ^ 2 * Ki)) = 8 * M / ((balNuStar ν) ^ 2 * Ki) := by ring
    linarith
  -- Sum over i : Fin rc.rp
  have hsum_ce : ((∑ i : Fin rc.rp, 4 * C_edge i : ℕ) : ℝ) ≤
      256 * (P.p : ℝ) * M / (P.β₁ * (balNuStar ν) ^ 2) + 4 * (rc.rp : ℝ) := by
    push_cast
    calc ∑ i : Fin rc.rp, (4 : ℝ) * (C_edge i : ℝ)
        ≤ ∑ _i : Fin rc.rp, (256 * (P.p : ℝ) * M / ((rc.rp : ℝ) * P.β₁ * (balNuStar ν) ^ 2) + 4) :=
          Finset.sum_le_sum fun i _ => hslice_ce i
      _ = (rc.rp : ℝ) * (256 * (P.p : ℝ) * M / ((rc.rp : ℝ) * P.β₁ * (balNuStar ν) ^ 2) + 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 256 * (P.p : ℝ) * M / (P.β₁ * (balNuStar ν) ^ 2) + 4 * (rc.rp : ℝ) := by
          have hrp_ne : (rc.rp : ℝ) ≠ 0 := ne_of_gt hrp_pos
          have hβ1_ne : P.β₁ ≠ 0 := ne_of_gt hβ1_pos
          have hνs_ne : balNuStar ν ≠ 0 := ne_of_gt hνs_pos
          field_simp [hrp_ne, hβ1_ne, hνs_ne]; ring
  -- Bound 256 * P.p * M / (P.β₁ * (balNuStar ν)^2) ≤ (1/4) * balDH2 * (m/2)^2
  have hmain_le : 256 * (P.p : ℝ) * M / (P.β₁ * (balNuStar ν) ^ 2) ≤
      (1 / 4) * balDH2 α ν η P * ((rc.m / 2 : ℕ) : ℝ) ^ 2 := by
    rw [hm_even]
    have hM_eq : M = P.α'_42 * (P.β₂ - eps12 P.epsBal) * (1 - P.α_42) *
        balDH2 α ν η P * balNuStar ν * balTauStar τ / (10000 * (P.p : ℝ)) * (rc.m : ℝ) ^ 2 := rfl
    have hcancel : 256 * (P.p : ℝ) * M / (P.β₁ * (balNuStar ν) ^ 2) =
        (256 / 10000) * ((P.β₂ - eps12 P.epsBal) / P.β₁) * (1 - P.α_42) *
        (P.α'_42 * balTauStar τ / balNuStar ν) * balDH2 α ν η P * (rc.m : ℝ) ^ 2 := by
      rw [hM_eq]
      have hp_ne : (P.p : ℝ) ≠ 0 := ne_of_gt hp_pos
      have hβ1_ne : P.β₁ ≠ 0 := ne_of_gt hβ1_pos
      have hνs_ne : balNuStar ν ≠ 0 := ne_of_gt hνs_pos
      field_simp [hp_ne, hβ1_ne, hνs_ne]; ring
    rw [hcancel]
    have hfrac1 : (P.β₂ - eps12 P.epsBal) / P.β₁ ≤ 1 := by
      rw [div_le_one hβ1_pos]
      have he12 : 0 ≤ eps12 P.epsBal := by unfold eps12; exact Real.rpow_nonneg (le_of_lt hepsBal_pos) _
      linarith only [hdH3_pos, hdH3_β2, he12]
    have hfrac2 : P.α'_42 * balTauStar τ / balNuStar ν ≤ 1 := by
      rw [div_le_one hνs_pos]
      unfold balTauStar balNuStar
      have h1 : P.α'_42 * (6 * τ) ≤ (η * α ^ 2 * ν ^ 4 / 100000) * 6 := by
        nlinarith only [hα'_le_v3, hα'42_pos, hτ0, hτ1]
      have h2 : η * α ^ 2 * ν ≤ 1 := by
        have hα2 : α ^ 2 ≤ 1 := by nlinarith only [hα0, hα1]
        have hν1 : ν ≤ 1 := le_trans hντ (le_of_lt hτ1)
        have hηα2 : η * α ^ 2 ≤ 1 := by nlinarith only [hη0, hη1, hα2, sq_nonneg α]
        nlinarith only [hηα2, hν0, hν1, mul_nonneg (le_of_lt hη0) (sq_nonneg α)]
      have h3 : (η * α ^ 2 * ν ^ 4 / 100000) * 6 ≤ (ν / 4) ^ 3 := by
        have hν3_nn : 0 ≤ ν ^ 3 := pow_nonneg (le_of_lt hν0) 3
        have hrew : (η * α ^ 2 * ν ^ 4 / 100000) * 6 = (6 / 100000) * (η * α ^ 2 * ν) * ν ^ 3 := by ring
        have hrew2 : (ν / 4) ^ 3 = (1 / 64) * ν ^ 3 := by ring
        rw [hrew, hrew2]
        nlinarith only [h2, hν3_nn]
      linarith only [h1, h3]
    have hprod_le : (256 / 10000 : ℝ) * ((P.β₂ - eps12 P.epsBal) / P.β₁) * (1 - P.α_42) *
        (P.α'_42 * balTauStar τ / balNuStar ν) ≤ 1 / 16 := by
      have hf1_nn : 0 ≤ (P.β₂ - eps12 P.epsBal) / P.β₁ := div_nonneg (le_of_lt hβ2e_pos) (le_of_lt hβ1_pos)
      have hf2_nn : 0 ≤ P.α'_42 * balTauStar τ / balNuStar ν :=
        div_nonneg (mul_nonneg (le_of_lt hα'42_pos) (by unfold balTauStar; linarith only [hτ0])) (le_of_lt hνs_pos)
      have h1m_le : 1 - P.α_42 ≤ 1 := by linarith only [hα42_pos]
      have h1m_nn : 0 ≤ 1 - P.α_42 := by linarith only [hα42_half]
      have hp1 : ((P.β₂ - eps12 P.epsBal) / P.β₁) * (1 - P.α_42) ≤ 1 := by
        nlinarith only [hfrac1, hf1_nn, h1m_le, h1m_nn]
      have hp1_nn : 0 ≤ ((P.β₂ - eps12 P.epsBal) / P.β₁) * (1 - P.α_42) := mul_nonneg hf1_nn h1m_nn
      have hp2 : ((P.β₂ - eps12 P.epsBal) / P.β₁) * (1 - P.α_42) * (P.α'_42 * balTauStar τ / balNuStar ν) ≤ 1 := by
        nlinarith only [hp1, hp1_nn, hfrac2, hf2_nn]
      linarith only [hp2]
    have hfac_nn : 0 ≤ balDH2 α ν η P * (rc.m : ℝ) ^ 2 := mul_nonneg (le_of_lt hdH2_pos) (sq_nonneg _)
    have hrew : (1 / 4 : ℝ) * balDH2 α ν η P * ((rc.m : ℝ) / 2) ^ 2 = (1 / 16) * (balDH2 α ν η P * (rc.m : ℝ) ^ 2) := by ring
    rw [hrew]
    nlinarith only [hprod_le, hfac_nn]
  linarith only [hs_le, h4rp_le, hsum_ce, hmain_le]

set_option maxHeartbeats 800000 in
/-- Per-vertex degree bound for `R_bal i`. -/
private lemma vertex_deg_budget
    {D : Finset (V × V)} {α τ ν η : ℝ} {r : ℕ} {P : S5Params} {m_min : ℕ}
    (hP : GoodS5ParamsV3Bal α τ ν η P)
    (rc : RedCertV2 V D α τ ν η r P m_min)
    (i : Fin rc.rp) :
    let M : ℝ := balDeltaRed α τ ν η P * (rc.m : ℝ) ^ 2
    let C_vtx : ℕ := Nat.ceil (2 * M / balNuStar ν)
    let s : ℕ := Nat.floor (balDH2 α ν η P * (rc.m : ℝ) / 8)
    (2 * (C_vtx : ℝ)) / (s : ℝ) + ((rc.slices i).k : ℝ) ≤
      (P.α'_42 / 2) * (P.β₂ - eps12 P.epsBal) * (rc.m : ℝ) := by
  intro M C_vtx s
  rcases hP.1.1.1 with ⟨hα0, hα1, hτ0, _, _, _, _, _, hp5, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hβ2e_pos, _, hα'42_pos, _, hα42_pos, hα42_half, _⟩
  have hτα : τ ≤ α / 600 := hP.1.2.1
  have hdH2_pos : 0 < balDH2 α ν η P := balDH2_pos hP
  have hdH2_le1 : balDH2 α ν η P ≤ 1 := balDH2_le_one hP
  have hνs_pos : 0 < balNuStar ν := balNuStar_pos hP
  have hm_even : ((rc.m / 2 : ℕ) : ℝ) = (rc.m : ℝ) / 2 := by
    obtain ⟨t, ht⟩ := rc.hm_even
    rw [ht, Nat.mul_div_right t (by omega)]; push_cast; ring
  have hm_pos : (0 : ℝ) < (rc.m : ℝ) := by have := rc.hm0; positivity
  -- Lower bound on s: 8 ≤ s and balDH2 * m / 16 ≤ s
  have h64 : (64 : ℝ) ≤ balDH2 α ν η P * (rc.m : ℝ) := by
    have h1 := rc.hrp_small
    have hrp1 : (2 : ℝ) ≤ ((rc.rp + 1 : ℕ) : ℝ) := by
      have := rc.hrp; exact_mod_cast (show 2 ≤ rc.rp + 1 by omega)
    rw [hm_even] at h1
    linarith
  have hs_ge8 : (8 : ℝ) ≤ (s : ℝ) := by
    have h8 : 8 ≤ s := Nat.le_floor (by linarith)
    exact_mod_cast h8
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hs_lb : balDH2 α ν η P * (rc.m : ℝ) / 16 ≤ (s : ℝ) := by
    have hlt := Nat.lt_floor_add_one (balDH2 α ν η P * (rc.m : ℝ) / 8)
    linarith
  -- Upper bound on C_vtx
  have hM_nn : 0 ≤ M := mul_nonneg (balDeltaRed_nonneg hP) (sq_nonneg _)
  have hCvtx_lt : (C_vtx : ℝ) < 2 * M / balNuStar ν + 1 := Nat.ceil_lt_add_one (by positivity)
  have hterm1 : (4 * M / balNuStar ν) / (s : ℝ) ≤
      (1 / 16) * P.α'_42 * (P.β₂ - eps12 P.epsBal) * (rc.m : ℝ) := by
    have h1 : (4 * M / balNuStar ν) / (s : ℝ) ≤ (4 * M / balNuStar ν) / (balDH2 α ν η P * (rc.m : ℝ) / 16) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hs_lb
    have hrew : (4 * M / balNuStar ν) / (balDH2 α ν η P * (rc.m : ℝ) / 16) =
        (64 * (1 - P.α_42) * balTauStar τ / (10000 * (P.p : ℝ))) *
          (P.α'_42 * (P.β₂ - eps12 P.epsBal) * (rc.m : ℝ)) := by
      have hp_ne : (P.p : ℝ) ≠ 0 := by positivity
      have hd_ne : balDH2 α ν η P ≠ 0 := ne_of_gt hdH2_pos
      have hm_ne : (rc.m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hνs_ne : balNuStar ν ≠ 0 := ne_of_gt hνs_pos
      change (4 * (balDeltaRed α τ ν η P * (rc.m : ℝ) ^ 2) / balNuStar ν) /
          (balDH2 α ν η P * (rc.m : ℝ) / 16) = _
      unfold balDeltaRed
      field_simp [hp_ne, hd_ne, hm_ne, hνs_ne]; ring
    have hcoeff : 64 * (1 - P.α_42) * balTauStar τ / (10000 * (P.p : ℝ)) ≤ 1 / 16 := by
      rw [div_le_iff₀ (by positivity)]
      unfold balTauStar
      have hτ_le : τ ≤ 1 / 600 := by linarith only [hτα, hα1]
      have hp_ge : (5 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast hp5
      nlinarith only [hτ0, hτ_le, hα42_pos, hα42_half, hp_ge]
    have hbase_nn : 0 ≤ P.α'_42 * (P.β₂ - eps12 P.epsBal) * (rc.m : ℝ) :=
      mul_nonneg (mul_nonneg (le_of_lt hα'42_pos) (le_of_lt hβ2e_pos)) (le_of_lt hm_pos)
    rw [hrew] at h1
    nlinarith only [h1, hcoeff, hbase_nn]
  have hterm2 : (2 : ℝ) / (s : ℝ) ≤ 1 := by
    rw [div_le_one hs_pos]; linarith only [hs_ge8]
  have hk_ge1 : (1 : ℝ) ≤ ((rc.slices i).k : ℝ) := by
    have := (rc.slices i).hk3; exact_mod_cast (show 1 ≤ (rc.slices i).k by omega)
  have hk_ub : ((rc.slices i).k : ℝ) ≤ (P.α'_42 / 64) * (P.β₂ - eps12 P.epsBal) * (rc.m : ℝ) := by
    have h1 := (rc.slices i).hk_small
    have h2 : (P.α'_42 / 64) * (P.β₂ - eps12 P.epsBal) * balDH2 α ν η P * (rc.m : ℝ) ≤
        (P.α'_42 / 64) * (P.β₂ - eps12 P.epsBal) * 1 * (rc.m : ℝ) := by
      have hnn : 0 ≤ (P.α'_42 / 64) * (P.β₂ - eps12 P.epsBal) * (rc.m : ℝ) :=
        mul_nonneg (mul_nonneg (by linarith only [hα'42_pos]) (le_of_lt hβ2e_pos)) (le_of_lt hm_pos)
      nlinarith only [hdH2_le1, hnn]
    linarith only [h1, h2]
  have hdiv_add : (2 * (C_vtx : ℝ)) / (s : ℝ) ≤ (4 * M / balNuStar ν) / (s : ℝ) + (2 : ℝ) / (s : ℝ) := by
    have h1 : 2 * (C_vtx : ℝ) ≤ 4 * M / balNuStar ν + 2 := by
      have h2m : 2 * (2 * M / balNuStar ν) = 4 * M / balNuStar ν := by ring
      linarith only [hCvtx_lt, h2m]
    calc (2 * (C_vtx : ℝ)) / (s : ℝ)
        ≤ (4 * M / balNuStar ν + 2) / (s : ℝ) := div_le_div_of_nonneg_right h1 (le_of_lt hs_pos)
      _ = (4 * M / balNuStar ν) / (s : ℝ) + 2 / (s : ℝ) := add_div _ _ _
  linarith only [hdiv_add, hterm1, hterm2, hk_ge1, hk_ub]

/-- **Main Theorem (`BalanceV3Statement`)**: Balance any `RedCertV2` into `BalCert`
under `GoodS5ParamsV3Bal`. -/
theorem balance_v3 : BalanceV3Statement := by
  intro α τ ν η P hP m_min V _ _ D r _hDloop rc
  classical
  have hV := hP.1.1.1
  have hp5 : 5 ≤ P.p := hV.2.2.2.2.2.2.2.2.1
  have hdH2_pos : 0 < balDH2 α ν η P := balDH2_pos hP
  have hm_even_eq : 2 * (rc.m / 2) = rc.m := Nat.mul_div_cancel' rc.hm_even
  have hm2_pos : 0 < rc.m / 2 := by have := rc.hm0; omega
  -- Step 1: Choose per-slice aggregated flows `sf i`
  let M : ℝ := balDeltaRed α τ ν η P * (rc.m : ℝ) ^ 2
  let C_edge : Fin rc.rp → ℕ := fun i =>
    Nat.ceil (2 * M / ((balNuStar ν) ^ 2 * (((rc.slices i).Tout ∪ (rc.slices i).Tin).card : ℝ)))
  let C_vtx : Fin rc.rp → ℕ := fun _ => Nat.ceil (2 * M / balNuStar ν)
  let sf : ∀ i : Fin rc.rp, SliceFlow (rc.slices i) (C_edge i) (C_vtx i) :=
    fun i => Classical.choice (exists_sliceFlow hP (rc.slices i))
  -- Step 2: Peeling step size s = floor(balDH2 * m / 8) ≥ 8
  let s : ℕ := Nat.floor (balDH2 α ν η P * (rc.m : ℝ) / 8)
  have hs_ge8 : 8 ≤ s := by
    have hm_even : ((rc.m / 2 : ℕ) : ℝ) = (rc.m : ℝ) / 2 := by
      obtain ⟨t, ht⟩ := rc.hm_even; rw [ht, Nat.mul_div_right t (by omega)]; push_cast; ring
    have h1 := rc.hrp_small
    have hrp1 : (2 : ℝ) ≤ ((rc.rp + 1 : ℕ) : ℝ) := by
      have := rc.hrp; exact_mod_cast (show 2 ≤ rc.rp + 1 by omega)
    rw [hm_even] at h1
    exact Nat.le_floor (by linarith)
  have hs_pos : 0 < s := by omega
  have hbudget := global_peel_budget hP rc
  -- Step 3: For each base pair (a, b), peel pairwise edge-disjoint subgraphs across all slices i
  let hasPair (a b : Fin rc.K_base) (i : Fin rc.rp) : Prop :=
    ∃ u ∈ (rc.slices i).Tout, ∃ v ∈ (rc.slices i).Tin,
      (rc.slices i).baseIdx u = a ∧ (rc.slices i).baseIdx v = b
  let peelBase (a b : Fin rc.K_base) :
      { E : Fin rc.rp → Finset (V × V) //
        (∀ i, E i ⊆ pairPart rc.H2 (rc.base a) (rc.base b)) ∧
        (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
        (∀ i (u v : Fin (rc.slices i).k),
          u ∈ (rc.slices i).Tout → v ∈ (rc.slices i).Tin →
          (rc.slices i).baseIdx u = a → (rc.slices i).baseIdx v = b →
          E i ⊆ pairPart rc.H2 ((rc.slices i).W u) ((rc.slices i).W v) ∧
          (E i).card = (sf i).F u v ∧
          (∀ x : V, ((E i).filter (fun e => e.1 = x)).card ≤ (sf i).F u v / s + 1) ∧
          (∀ y : V, ((E i).filter (fun e => e.2 = y)).card ≤ (sf i).F u v / s + 1)) ∧
        (∀ i, ¬ hasPair a b i → E i = ∅) } := by
    let H_ab := pairPart rc.H2 (rc.base a) (rc.base b)
    let uPick (i : Fin rc.rp) : Fin (rc.slices i).k :=
      if h : hasPair a b i then Classical.choose h else ⟨0, by have := (rc.slices i).hk3; omega⟩
    let vPick (i : Fin rc.rp) : Fin (rc.slices i).k :=
      if h : hasPair a b i then Classical.choose (Classical.choose_spec h).2 else ⟨0, by have := (rc.slices i).hk3; omega⟩
    have huvPick_eq : ∀ (i : Fin rc.rp) (h : hasPair a b i) (u v : Fin (rc.slices i).k),
        u ∈ (rc.slices i).Tout → v ∈ (rc.slices i).Tin →
        (rc.slices i).baseIdx u = a → (rc.slices i).baseIdx v = b →
        uPick i = u ∧ vPick i = v := by
      intro i h u v _ _ hu hv
      have hu' : (rc.slices i).baseIdx (uPick i) = a := by
        simp only [uPick, dif_pos h]
        exact (Classical.choose_spec (Classical.choose_spec h).2).2.1
      have hv' : (rc.slices i).baseIdx (vPick i) = b := by
        simp only [vPick, dif_pos h]
        exact (Classical.choose_spec (Classical.choose_spec h).2).2.2
      exact ⟨(rc.slices i).baseIdx.injective (hu'.trans hu.symm),
             (rc.slices i).baseIdx.injective (hv'.trans hv.symm)⟩
    let A : Fin rc.rp → Finset V := fun i => (rc.slices i).W (uPick i)
    let B : Fin rc.rp → Finset V := fun i => (rc.slices i).W (vPick i)
    let q : Fin rc.rp → ℕ := fun i => if hasPair a b i then (sf i).F (uPick i) (vPick i) else 0
    have hA : ∀ i, (A i).card = rc.m / 2 := fun i => (rc.slices i).hWcard (uPick i)
    have hB : ∀ i, (B i).card = rc.m / 2 := fun i => (rc.slices i).hWcard (vPick i)
    have hq_le : ∀ i, q i ≤ 4 * C_edge i := by
      intro i; dsimp only [q]; split_ifs
      · exact (sf i).hcap _ _
      · exact Nat.zero_le _
    have hpair_eq : ∀ i, hasPair a b i → pairPart H_ab (A i) (B i) = pairPart rc.H2 (A i) (B i) := by
      intro i h
      have hu' : (rc.slices i).baseIdx (uPick i) = a := by
        simp only [uPick, dif_pos h]
        exact (Classical.choose_spec (Classical.choose_spec h).2).2.1
      have hv' : (rc.slices i).baseIdx (vPick i) = b := by
        simp only [vPick, dif_pos h]
        exact (Classical.choose_spec (Classical.choose_spec h).2).2.2
      ext e
      simp only [H_ab, pairPart, Finset.mem_filter, A, B]
      constructor
      · rintro ⟨⟨he, _, _⟩, h1, h2⟩; exact ⟨he, h1, h2⟩
      · rintro ⟨he, h1, h2⟩
        refine ⟨⟨he, ?_, ?_⟩, h1, h2⟩
        · rw [← hu']; exact (rc.slices i).hWbase (uPick i) h1
        · rw [← hv']; exact (rc.slices i).hWbase (vPick i) h2
    have hdense : ∀ i, 0 < q i →
        (∑ j : Fin rc.rp, 4 * C_edge j) + s * (2 * (rc.m / 2)) ≤ (pairPart H_ab (A i) (B i)).card := by
      intro i hqpos
      have hp : hasPair a b i := by
        by_contra hnot; simp only [q, if_neg hnot] at hqpos; omega
      simp only [q, if_pos hp] at hqpos
      rw [hpair_eq i hp, hm_even_eq]
      have hd := (sf i).hdense (uPick i) (vPick i) hqpos
      have hR : ((∑ j : Fin rc.rp, 4 * C_edge j : ℕ) : ℝ) + ((s * rc.m : ℕ) : ℝ) ≤
          ((pairPart rc.H2 (A i) (B i)).card : ℝ) := le_trans hbudget hd
      exact_mod_cast hR
    have hex := peel_base_pair_seq hm2_pos hs_pos H_ab A B q (fun i => 4 * C_edge i) hA hB hq_le hdense
    refine ⟨Classical.choose hex, ?_, ?_, ?_, ?_⟩
    · intro i
      exact Finset.Subset.trans ((Classical.choose_spec hex).1 i) (Finset.filter_subset _ _)
    · exact (Classical.choose_spec hex).2.2.1
    · intro i u v hu hv hbu hbv
      have hp : hasPair a b i := ⟨u, hu, v, hv, hbu, hbv⟩
      obtain ⟨hu_eq, hv_eq⟩ := huvPick_eq i hp u v hu hv hbu hbv
      have hsub1 := (Classical.choose_spec hex).1 i
      rw [hpair_eq i hp] at hsub1
      have hcard1 := (Classical.choose_spec hex).2.1 i
      have hout1 := (Classical.choose_spec hex).2.2.2.1 i
      have hin1 := (Classical.choose_spec hex).2.2.2.2 i
      simp only [A, B, q, if_pos hp, hu_eq, hv_eq] at hsub1 hcard1 hout1 hin1
      exact ⟨hsub1, hcard1, hout1, hin1⟩
    · intro i hnot
      have hc := (Classical.choose_spec hex).2.1 i
      simp only [q, if_neg hnot] at hc
      exact Finset.card_eq_zero.mp hc
  let E (a b : Fin rc.K_base) (i : Fin rc.rp) : Finset (V × V) := (peelBase a b).1 i
  let R_bal (i : Fin rc.rp) : Finset (V × V) :=
    (Finset.univ : Finset (Fin rc.K_base × Fin rc.K_base)).biUnion (fun ab => E ab.1 ab.2 i)
  -- Key properties of R_bal
  have hRbal_sub_H2 : ∀ i, R_bal i ⊆ rc.H2 := by
    intro i e he
    rcases Finset.mem_biUnion.mp he with ⟨⟨a, b⟩, _, hea⟩
    exact (Finset.mem_filter.mp ((peelBase a b).2.1 i hea)).1
  have hRbal_disj : ∀ i j, i ≠ j → Disjoint (R_bal i) (R_bal j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    rcases Finset.mem_biUnion.mp hei with ⟨⟨a1, b1⟩, _, he1⟩
    rcases Finset.mem_biUnion.mp hej with ⟨⟨a2, b2⟩, _, he2⟩
    have hm1 := Finset.mem_filter.mp ((peelBase a1 b1).2.1 i he1)
    have hm2 := Finset.mem_filter.mp ((peelBase a2 b2).2.1 j he2)
    have ha_eq : a1 = a2 := by
      by_contra hne
      exact Finset.disjoint_left.mp (rc.hbase_disj a1 a2 hne) hm1.2.1 hm2.2.1
    have hb_eq : b1 = b2 := by
      by_contra hne
      exact Finset.disjoint_left.mp (rc.hbase_disj b1 b2 hne) hm1.2.2 hm2.2.2
    subst ha_eq; subst hb_eq
    exact Finset.disjoint_left.mp ((peelBase a1 b1).2.2.1 i j hij) he1 he2
  -- Support of R_bal i: every edge goes from W u (u ∈ Tout) to W v (v ∈ Tin)
  have hRbal_supp : ∀ i e, e ∈ R_bal i →
      ∃ u ∈ (rc.slices i).Tout, ∃ v ∈ (rc.slices i).Tin,
        e.1 ∈ (rc.slices i).W u ∧ e.2 ∈ (rc.slices i).W v := by
    intro i e he
    rcases Finset.mem_biUnion.mp he with ⟨⟨a, b⟩, _, hea⟩
    by_cases hp : hasPair a b i
    · rcases hp with ⟨u, hu, v, hv, hbu, hbv⟩
      have hsub := ((peelBase a b).2.2.2.1 i u v hu hv hbu hbv).1 hea
      exact ⟨u, hu, v, hv, (Finset.mem_filter.mp hsub).2.1, (Finset.mem_filter.mp hsub).2.2⟩
    · dsimp only [E] at hea
      rw [(peelBase a b).2.2.2.2 i hp] at hea
      exact (Finset.not_mem_empty _ hea).elim
  -- Out-filter of R_bal i on cl j
  have hRbal_filter_out_eq : ∀ (i : Fin rc.rp) (j : Fin (rc.slices i).k),
      j ∈ (rc.slices i).Tout →
      (R_bal i).filter (fun e => e.1 ∈ (rc.slices i).cl j) =
      (rc.slices i).Tin.biUnion (fun v => E ((rc.slices i).baseIdx j) ((rc.slices i).baseIdx v) i) := by
    intro i j hj
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨heR, he1⟩
      rcases Finset.mem_biUnion.mp heR with ⟨⟨a, b⟩, _, hea⟩
      by_cases hp : hasPair a b i
      · rcases hp with ⟨u, hu, v, hv, hbu, hbv⟩
        have hsub := ((peelBase a b).2.2.2.1 i u v hu hv hbu hbv).1 hea
        have he1u : e.1 ∈ (rc.slices i).cl u := (rc.slices i).hWsub u (Finset.mem_filter.mp hsub).2.1
        have huj : u = j := by
          by_contra hne
          exact Finset.disjoint_left.mp ((rc.slices i).hdisj u j hne) he1u he1
        subst huj; subst hbu; subst hbv
        exact ⟨v, hv, hea⟩
      · dsimp only [E] at hea; rw [(peelBase a b).2.2.2.2 i hp] at hea; exact (Finset.not_mem_empty _ hea).elim
    · rintro ⟨v, hv, hea⟩
      have hsub := ((peelBase ((rc.slices i).baseIdx j) ((rc.slices i).baseIdx v)).2.2.2.1
        i j v hj hv rfl rfl).1 hea
      refine ⟨Finset.mem_biUnion.mpr ⟨((rc.slices i).baseIdx j, (rc.slices i).baseIdx v),
                Finset.mem_univ _, hea⟩,
              (rc.slices i).hWsub j (Finset.mem_filter.mp hsub).2.1⟩
  -- In-filter of R_bal i on cl j'
  have hRbal_filter_in_eq : ∀ (i : Fin rc.rp) (j' : Fin (rc.slices i).k),
      j' ∈ (rc.slices i).Tin →
      (R_bal i).filter (fun e => e.2 ∈ (rc.slices i).cl j') =
      (rc.slices i).Tout.biUnion (fun u => E ((rc.slices i).baseIdx u) ((rc.slices i).baseIdx j') i) := by
    intro i j' hj'
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨heR, he2⟩
      rcases Finset.mem_biUnion.mp heR with ⟨⟨a, b⟩, _, hea⟩
      by_cases hp : hasPair a b i
      · rcases hp with ⟨u, hu, v, hv, hbu, hbv⟩
        have hsub := ((peelBase a b).2.2.2.1 i u v hu hv hbu hbv).1 hea
        have he2v : e.2 ∈ (rc.slices i).cl v := (rc.slices i).hWsub v (Finset.mem_filter.mp hsub).2.2
        have hvj : v = j' := by
          by_contra hne
          exact Finset.disjoint_left.mp ((rc.slices i).hdisj v j' hne) he2v he2
        subst hvj; subst hbu; subst hbv
        exact ⟨u, hu, hea⟩
      · dsimp only [E] at hea; rw [(peelBase a b).2.2.2.2 i hp] at hea; exact (Finset.not_mem_empty _ hea).elim
    · rintro ⟨u, hu, hea⟩
      have hsub := ((peelBase ((rc.slices i).baseIdx u) ((rc.slices i).baseIdx j')).2.2.2.1
        i u j' hu hj' rfl rfl).1 hea
      refine ⟨Finset.mem_biUnion.mpr ⟨((rc.slices i).baseIdx u, (rc.slices i).baseIdx j'),
                Finset.mem_univ _, hea⟩,
              (rc.slices i).hWsub j' (Finset.mem_filter.mp hsub).2.2⟩
  -- Step 4: Build each BalSlice i
  let buildSlice (i : Fin rc.rp) : BalSlice V D rc.kap rc.m P :=
    let S := rc.slices i
    let R := S.R_red ∪ R_bal i
    let G := S.G0 ∪ R
    have hdisj_RRbal : Disjoint S.R_red (R_bal i) :=
      Finset.disjoint_of_subset_right (hRbal_sub_H2 i) S.hDisjRredH2
    have hdisj_G0R : Disjoint S.G0 R :=
      Finset.disjoint_union_right.mpr ⟨S.hDisjG0R,
        Finset.disjoint_of_subset_right (hRbal_sub_H2 i) (rc.hdisjG0H2 i)⟩
    have hdisj_TT : Disjoint S.Tout S.Tin := disjoint_Tout_Tin hP S
    have hRbal_no_exc : ∀ e ∈ R_bal i, e.1 ∉ S.exc ∧ e.2 ∉ S.exc := by
      intro e he
      obtain ⟨u, _, v, _, h1, h2⟩ := hRbal_supp i e he
      exact ⟨fun hx => (S.hcover e.1).mp hx u (S.hWsub u h1),
             fun hx => (S.hcover e.2).mp hx v (S.hWsub v h2)⟩
    have hR_out_supp : ∀ e ∈ R, e.1 ∉ S.exc → ∃ j ∈ S.Tout, e.1 ∈ S.W j := by
      intro e he hne
      rcases Finset.mem_union.mp he with he1 | he2
      · exact S.hRred_out_supp e he1 hne
      · obtain ⟨u, hu, _, _, h1, _⟩ := hRbal_supp i e he2
        exact ⟨u, hu, h1⟩
    have hR_in_supp : ∀ e ∈ R, e.2 ∉ S.exc → ∃ j ∈ S.Tin, e.2 ∈ S.W j := by
      intro e he hne
      rcases Finset.mem_union.mp he with he1 | he2
      · exact S.hRred_in_supp e he1 hne
      · obtain ⟨_, _, v, hv, _, h2⟩ := hRbal_supp i e he2
        exact ⟨v, hv, h2⟩
    have hBal_i : ∀ j : Fin S.k,
        (R.filter (fun a => a.1 ∈ S.cl j)).card = (R.filter (fun a => a.2 ∈ S.cl (S.σ j))).card := by
      intro j
      by_cases hj : j ∈ S.Tout
      · have hσj : S.σ j ∈ S.Tin := by rw [S.hTin_eq]; exact Finset.mem_image_of_mem _ hj
        have hL_split : (R.filter (fun a => a.1 ∈ S.cl j)).card =
            (S.R_red.filter (fun a => a.1 ∈ S.cl j)).card + ((R_bal i).filter (fun a => a.1 ∈ S.cl j)).card := by
          rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_RRbal)]
        have hR_split : (R.filter (fun a => a.2 ∈ S.cl (S.σ j))).card =
            (S.R_red.filter (fun a => a.2 ∈ S.cl (S.σ j))).card + ((R_bal i).filter (fun a => a.2 ∈ S.cl (S.σ j))).card := by
          rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_RRbal)]
        have hL_bal : ((R_bal i).filter (fun a => a.1 ∈ S.cl j)).card = ∑ v ∈ S.Tin, (sf i).F j v := by
          rw [hRbal_filter_out_eq i j hj, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun v hv => ?_
            exact ((peelBase (S.baseIdx j) (S.baseIdx v)).2.2.2.1 i j v hj hv rfl rfl).2.1
          · intro v1 hv1 v2 hv2 hne
            rw [Finset.disjoint_left]; intro e h1 h2
            have hs1 := ((peelBase (S.baseIdx j) (S.baseIdx v1)).2.2.2.1 i j v1 hj hv1 rfl rfl).1 h1
            have hs2 := ((peelBase (S.baseIdx j) (S.baseIdx v2)).2.2.2.1 i j v2 hj hv2 rfl rfl).1 h2
            exact Finset.disjoint_left.mp (S.hdisj v1 v2 hne)
              (S.hWsub v1 (Finset.mem_filter.mp hs1).2.2) (S.hWsub v2 (Finset.mem_filter.mp hs2).2.2)
        have hR_bal_c : ((R_bal i).filter (fun a => a.2 ∈ S.cl (S.σ j))).card = ∑ u ∈ S.Tout, (sf i).F u (S.σ j) := by
          rw [hRbal_filter_in_eq i (S.σ j) hσj, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun u hu => ?_
            exact ((peelBase (S.baseIdx u) (S.baseIdx (S.σ j))).2.2.2.1 i u (S.σ j) hu hσj rfl rfl).2.1
          · intro u1 hu1 u2 hu2 hne
            rw [Finset.disjoint_left]; intro e h1 h2
            have hs1 := ((peelBase (S.baseIdx u1) (S.baseIdx (S.σ j))).2.2.2.1 i u1 (S.σ j) hu1 hσj rfl rfl).1 h1
            have hs2 := ((peelBase (S.baseIdx u2) (S.baseIdx (S.σ j))).2.2.2.1 i u2 (S.σ j) hu2 hσj rfl rfl).1 h2
            exact Finset.disjoint_left.mp (S.hdisj u1 u2 hne)
              (S.hWsub u1 (Finset.mem_filter.mp hs1).2.1) (S.hWsub u2 (Finset.mem_filter.mp hs2).2.1)
        rw [hL_split, hR_split, hL_bal, hR_bal_c]
        exact (sf i).hbal j hj
      · have hL0 : R.filter (fun a => a.1 ∈ S.cl j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro a ha ha1
          have hne : a.1 ∉ S.exc := fun hx => (S.hcover a.1).mp hx j ha1
          obtain ⟨j', hj', haw⟩ := hR_out_supp a ha hne
          have hEq : j = j' := by
            by_contra hneq; exact Finset.disjoint_left.mp (S.hdisj j j' hneq) ha1 (S.hWsub j' haw)
          exact hj (hEq ▸ hj')
        have hR0 : R.filter (fun a => a.2 ∈ S.cl (S.σ j)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro a ha ha2
          have hne : a.2 ∉ S.exc := fun hx => (S.hcover a.2).mp hx (S.σ j) ha2
          obtain ⟨j', hj', haw⟩ := hR_in_supp a ha hne
          have hEq : S.σ j = j' := by
            by_contra hneq; exact Finset.disjoint_left.mp (S.hdisj (S.σ j) j' hneq) ha2 (S.hWsub j' haw)
          rw [← hEq, S.hTin_eq] at hj'
          rcases Finset.mem_image.mp hj' with ⟨w, hw, hσw⟩
          exact hj ((S.σ.injective hσw) ▸ hw)
        rw [hL0, hR0]
    have hOutSub : redOutClusters S.cl R ⊆ S.Tout := by
      intro j hj
      unfold redOutClusters at hj
      rcases Finset.mem_filter.mp hj with ⟨_, hpos⟩
      rcases hpos with ⟨a, haR, ha1⟩
      have hne : a.1 ∉ S.exc := fun hx => (S.hcover a.1).mp hx j ha1
      obtain ⟨j', hj', haw⟩ := hR_out_supp a haR hne
      have hEq : j = j' := by
        by_contra hneq; exact Finset.disjoint_left.mp (S.hdisj j j' hneq) ha1 (S.hWsub j' haw)
      exact hEq ▸ hj'
    have hInSub : redInClusters S.cl R ⊆ S.Tin := by
      intro j hj
      unfold redInClusters at hj
      rcases Finset.mem_filter.mp hj with ⟨_, hpos⟩
      rcases hpos with ⟨a, haR, ha2⟩
      have hne : a.2 ∉ S.exc := fun hx => (S.hcover a.2).mp hx j ha2
      obtain ⟨j', hj', haw⟩ := hR_in_supp a haR hne
      have hEq : j = j' := by
        by_contra hneq; exact Finset.disjoint_left.mp (S.hdisj j j' hneq) ha2 (S.hWsub j' haw)
      exact hEq ▸ hj'
    { k := S.k
      hk3 := S.hk3
      cl := S.cl
      σ := S.σ
      hσ := S.hσ
      hcard := S.hcard
      hdisj := S.hdisj
      hcyc := S.hcyc
      exc := S.exc
      hcover := S.hcover
      G := G
      hGsub := Finset.union_subset S.hG0sub (Finset.union_subset S.hRredSub (Finset.Subset.trans (hRbal_sub_H2 i) rc.hH2sub))
      R := R
      hRsub := Finset.subset_union_right
      hExcIndep := by
        intro a ha ha1
        rcases Finset.mem_union.mp ha with haG0 | haR
        · obtain ⟨j, hj1, _⟩ := S.hG0Nonred a haG0
          exact ((S.hcover a.1).mp ha1 j hj1).elim
        · rcases Finset.mem_union.mp haR with haRed | haBal
          · exact S.hExcIndep a haRed ha1
          · exact ((hRbal_no_exc a haBal).1 ha1).elim
      hNonred := by
        intro a ha hnotR
        rcases Finset.mem_union.mp ha with haG0 | haR
        · exact S.hG0Nonred a haG0
        · exact (hnotR haR).elim
      hExcOut := by
        intro x hx
        have hEq : R.filter (fun a => a.1 = x) = S.R_red.filter (fun a => a.1 = x) := by
          ext a; simp only [R, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨haRed | haBal, rfl⟩
            · exact ⟨haRed, rfl⟩
            · exact ((hRbal_no_exc a haBal).1 hx).elim
          · rintro ⟨haRed, h1⟩; exact ⟨Or.inl haRed, h1⟩
        rw [hEq]; exact S.hExcOut x hx
      hExcIn := by
        intro x hx
        have hEq : R.filter (fun a => a.2 = x) = S.R_red.filter (fun a => a.2 = x) := by
          ext a; simp only [R, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨haRed | haBal, rfl⟩
            · exact ⟨haRed, rfl⟩
            · exact ((hRbal_no_exc a haBal).2 hx).elim
          · rintro ⟨haRed, h2⟩; exact ⟨Or.inl haRed, h2⟩
        rw [hEq]; exact S.hExcIn x hx
      hDegOut := by
        intro y hy
        rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_RRbal)]
        push_cast
        have h1 := S.hRred_degOut y hy
        have h2 : (((R_bal i).filter (fun a => a.1 = y)).card : ℝ) ≤
            (P.α'_42 / 2) * (P.β₂ - eps12 P.epsBal) * (rc.m : ℝ) := by
          by_cases hex : ∃ j ∈ S.Tout, y ∈ S.cl j
          · obtain ⟨j, hj, hycl⟩ := hex
            have hsub : (R_bal i).filter (fun a => a.1 = y) ⊆
                S.Tin.biUnion (fun v => (E (S.baseIdx j) (S.baseIdx v) i).filter (fun a => a.1 = y)) := by
              intro a ha
              rcases Finset.mem_filter.mp ha with ⟨haBal, rfl⟩
              have ha' : a ∈ (R_bal i).filter (fun e => e.1 ∈ S.cl j) := Finset.mem_filter.mpr ⟨haBal, hycl⟩
              rw [hRbal_filter_out_eq i j hj] at ha'
              rcases Finset.mem_biUnion.mp ha' with ⟨v, hv, hav⟩
              exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hav, rfl⟩⟩
            have hcard_le : ((R_bal i).filter (fun a => a.1 = y)).card ≤
                ∑ v ∈ S.Tin, ((sf i).F j v / s + 1) := by
              calc ((R_bal i).filter (fun a => a.1 = y)).card
                  ≤ (S.Tin.biUnion (fun v => (E (S.baseIdx j) (S.baseIdx v) i).filter (fun a => a.1 = y))).card :=
                    Finset.card_le_card hsub
                _ ≤ ∑ v ∈ S.Tin, ((E (S.baseIdx j) (S.baseIdx v) i).filter (fun a => a.1 = y)).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ v ∈ S.Tin, ((sf i).F j v / s + 1) :=
                    Finset.sum_le_sum fun v hv =>
                      ((peelBase (S.baseIdx j) (S.baseIdx v)).2.2.2.1 i j v hj hv rfl rfl).2.2.1 y
            have hreal_le : (((R_bal i).filter (fun a => a.1 = y)).card : ℝ) ≤
                (2 * (C_vtx i : ℝ)) / (s : ℝ) + (S.k : ℝ) := by
              have h1' : (((R_bal i).filter (fun a => a.1 = y)).card : ℝ) ≤
                  ∑ v ∈ S.Tin, ((((sf i).F j v / s : ℕ) : ℝ) + 1) := by exact_mod_cast hcard_le
              have hdiv_le : ∀ v ∈ S.Tin, (((sf i).F j v / s : ℕ) : ℝ) ≤ ((sf i).F j v : ℝ) / (s : ℝ) := by
                intro v _
                rw [le_div_iff₀ (by exact_mod_cast hs_pos)]
                exact_mod_cast Nat.div_mul_le_self ((sf i).F j v) s
              have hsum_F : (∑ v ∈ S.Tin, ((sf i).F j v : ℝ)) ≤ 2 * (C_vtx i : ℝ) := by
                exact_mod_cast (sf i).hout_le j hj
              have hTin_le : (S.Tin.card : ℝ) ≤ (S.k : ℝ) := by
                exact_mod_cast (show S.Tin.card ≤ S.k from by simpa using Finset.card_le_univ S.Tin)
              calc (((R_bal i).filter (fun a => a.1 = y)).card : ℝ)
                  ≤ ∑ v ∈ S.Tin, (((sf i).F j v : ℝ) / (s : ℝ) + 1) :=
                    le_trans h1' (Finset.sum_le_sum fun v hv => by linarith [hdiv_le v hv])
                _ = (∑ v ∈ S.Tin, ((sf i).F j v : ℝ)) / (s : ℝ) + (S.Tin.card : ℝ) := by
                    rw [Finset.sum_add_distrib, ← Finset.sum_div]; simp
                _ ≤ (2 * (C_vtx i : ℝ)) / (s : ℝ) + (S.k : ℝ) := by
                    have hdiv := div_le_div_of_nonneg_right hsum_F (Nat.cast_nonneg s)
                    linarith
            exact le_trans hreal_le (vertex_deg_budget hP rc i)
          · have hemp : (R_bal i).filter (fun a => a.1 = y) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro a ha h1
              obtain ⟨u, hu, _, _, haw, _⟩ := hRbal_supp i a ha
              exact hex ⟨u, hu, h1 ▸ S.hWsub u haw⟩
            rw [hemp, Finset.card_empty, Nat.cast_zero]
            rcases hV with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hβ2e, _, hα', _⟩
            positivity
        linarith
      hDegIn := by
        intro y hy
        rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_RRbal)]
        push_cast
        have h1 := S.hRred_degIn y hy
        have h2 : (((R_bal i).filter (fun a => a.2 = y)).card : ℝ) ≤
            (P.α'_42 / 2) * (P.β₂ - eps12 P.epsBal) * (rc.m : ℝ) := by
          by_cases hex : ∃ j' ∈ S.Tin, y ∈ S.cl j'
          · obtain ⟨j', hj', hycl⟩ := hex
            have hsub : (R_bal i).filter (fun a => a.2 = y) ⊆
                S.Tout.biUnion (fun u => (E (S.baseIdx u) (S.baseIdx j') i).filter (fun a => a.2 = y)) := by
              intro a ha
              rcases Finset.mem_filter.mp ha with ⟨haBal, rfl⟩
              have ha' : a ∈ (R_bal i).filter (fun e => e.2 ∈ S.cl j') := Finset.mem_filter.mpr ⟨haBal, hycl⟩
              rw [hRbal_filter_in_eq i j' hj'] at ha'
              rcases Finset.mem_biUnion.mp ha' with ⟨u, hu, hau⟩
              exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hau, rfl⟩⟩
            have hcard_le : ((R_bal i).filter (fun a => a.2 = y)).card ≤
                ∑ u ∈ S.Tout, ((sf i).F u j' / s + 1) := by
              calc ((R_bal i).filter (fun a => a.2 = y)).card
                  ≤ (S.Tout.biUnion (fun u => (E (S.baseIdx u) (S.baseIdx j') i).filter (fun a => a.2 = y))).card :=
                    Finset.card_le_card hsub
                _ ≤ ∑ u ∈ S.Tout, ((E (S.baseIdx u) (S.baseIdx j') i).filter (fun a => a.2 = y)).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ u ∈ S.Tout, ((sf i).F u j' / s + 1) :=
                    Finset.sum_le_sum fun u hu =>
                      ((peelBase (S.baseIdx u) (S.baseIdx j')).2.2.2.1 i u j' hu hj' rfl rfl).2.2.2 y
            have hreal_le : (((R_bal i).filter (fun a => a.2 = y)).card : ℝ) ≤
                (2 * (C_vtx i : ℝ)) / (s : ℝ) + (S.k : ℝ) := by
              have h1' : (((R_bal i).filter (fun a => a.2 = y)).card : ℝ) ≤
                  ∑ u ∈ S.Tout, ((((sf i).F u j' / s : ℕ) : ℝ) + 1) := by exact_mod_cast hcard_le
              have hdiv_le : ∀ u ∈ S.Tout, (((sf i).F u j' / s : ℕ) : ℝ) ≤ ((sf i).F u j' : ℝ) / (s : ℝ) := by
                intro u _
                rw [le_div_iff₀ (by exact_mod_cast hs_pos)]
                exact_mod_cast Nat.div_mul_le_self ((sf i).F u j') s
              have hsum_F : (∑ u ∈ S.Tout, ((sf i).F u j' : ℝ)) ≤ 2 * (C_vtx i : ℝ) := by
                exact_mod_cast (sf i).hin_le j' hj'
              have hTout_le : (S.Tout.card : ℝ) ≤ (S.k : ℝ) := by
                exact_mod_cast (show S.Tout.card ≤ S.k from by simpa using Finset.card_le_univ S.Tout)
              calc (((R_bal i).filter (fun a => a.2 = y)).card : ℝ)
                  ≤ ∑ u ∈ S.Tout, (((sf i).F u j' : ℝ) / (s : ℝ) + 1) :=
                    le_trans h1' (Finset.sum_le_sum fun u hu => by linarith [hdiv_le u hu])
                _ = (∑ u ∈ S.Tout, ((sf i).F u j' : ℝ)) / (s : ℝ) + (S.Tout.card : ℝ) := by
                    rw [Finset.sum_add_distrib, ← Finset.sum_div]; simp
                _ ≤ (2 * (C_vtx i : ℝ)) / (s : ℝ) + (S.k : ℝ) := by
                    have hdiv := div_le_div_of_nonneg_right hsum_F (Nat.cast_nonneg s)
                    linarith
            exact le_trans hreal_le (vertex_deg_budget hP rc i)
          · have hemp : (R_bal i).filter (fun a => a.2 = y) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro a ha h2
              obtain ⟨_, _, v, hv, _, haw⟩ := hRbal_supp i a ha
              exact hex ⟨v, hv, h2 ▸ S.hWsub v haw⟩
            rw [hemp, Finset.card_empty, Nat.cast_zero]
            rcases hV with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hβ2e, _, hα', _⟩
            positivity
        linarith
      hRed6 := hdisj_TT.mono hOutSub hInSub
      hRed5out := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨a0, ha0R, ha01⟩
        have hpos : 0 < (R.filter (fun a => a.1 ∈ S.cl j)).card :=
          Finset.card_pos.mpr ⟨a0, Finset.mem_filter.mpr ⟨ha0R, ha01⟩⟩
        refine ⟨?_, ?_⟩
        · unfold redInClusters
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hBal_i j] at hpos
          obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
          exact ⟨b, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩
        · intro t ht1 ht2 hmem
          have hjOut : j ∈ S.Tout := hOutSub hj
          rcases Finset.mem_union.mp hmem with hOut | hIn
          · have huOut : (S.σ.symm ^ t) j ∈ S.Tout := hOutSub hOut
            have hsp := S.hSpacing ((S.σ.symm ^ t) j) huOut t ht1 (by omega)
            have hcancel : (S.σ ^ t) ((S.σ.symm ^ t) j) = j := by
              rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.inv_def, inv_pow, mul_inv_cancel]; rfl
            rw [hcancel] at hsp
            exact hsp hjOut
          · have huIn : (S.σ.symm ^ t) j ∈ S.Tin := hInSub hIn
            rw [S.hTin_eq] at huIn
            rcases Finset.mem_image.mp huIn with ⟨w, hwOut, hwEq⟩
            have hsp := S.hSpacing w hwOut (t + 1) (by omega) (by omega)
            have hcancel : (S.σ ^ (t + 1)) w = j := by
              rw [pow_succ, Equiv.Perm.mul_apply, hwEq, ← Equiv.Perm.mul_apply, ← Equiv.Perm.inv_def, inv_pow, mul_inv_cancel]; rfl
            rw [hcancel] at hsp
            exact hsp hjOut
      hRed5in := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨a0, ha0R, ha02⟩
        have hpos : 0 < (R.filter (fun a => a.2 ∈ S.cl j)).card :=
          Finset.card_pos.mpr ⟨a0, Finset.mem_filter.mpr ⟨ha0R, ha02⟩⟩
        refine ⟨?_, ?_⟩
        · unfold redOutClusters
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hb := hBal_i (S.σ.symm j)
          rw [Equiv.apply_symm_apply] at hb
          rw [← hb] at hpos
          obtain ⟨b, hb'⟩ := Finset.card_pos.mp hpos
          exact ⟨b, (Finset.mem_filter.mp hb').1, (Finset.mem_filter.mp hb').2⟩
        · intro t ht1 ht2 hmem
          have hjIn : j ∈ S.Tin := hInSub hj
          rw [S.hTin_eq] at hjIn
          rcases Finset.mem_image.mp hjIn with ⟨w, hwOut, rfl⟩
          rcases Finset.mem_union.mp hmem with hOut | hIn
          · have huOut : (S.σ ^ t) (S.σ w) ∈ S.Tout := hOutSub hOut
            have hsp := S.hSpacing w hwOut (t + 1) (by omega) (by omega)
            rw [pow_succ, Equiv.Perm.mul_apply] at hsp
            exact hsp huOut
          · have huIn : (S.σ ^ t) (S.σ w) ∈ S.Tin := hInSub hIn
            rw [S.hTin_eq] at huIn
            rcases Finset.mem_image.mp huIn with ⟨w', hw'Out, hw'Eq⟩
            have hsp := S.hSpacing w hwOut t ht1 (by omega)
            have hcomm : S.σ ((S.σ ^ t) w) = (S.σ ^ t) (S.σ w) := by
              rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ]
            have heq : (S.σ ^ t) w = w' := S.σ.injective (hcomm.trans hw'Eq.symm)
            rw [heq] at hsp
            exact hsp hw'Out
      hRed4 := by
        intro j _
        refine ⟨S.W j, S.hWsub j, ?_, ?_, ?_⟩
        · rw [S.hWcard j]
          have : ((rc.m / 2 : ℕ) : ℝ) = (rc.m : ℝ) / 2 := by
            obtain ⟨t, ht⟩ := rc.hm_even; rw [ht, Nat.mul_div_right t (by omega)]; push_cast; ring
          linarith
        · intro a ha ha1
          have hne : a.1 ∉ S.exc := fun hx => (S.hcover a.1).mp hx j ha1
          obtain ⟨j', _, haw⟩ := hR_out_supp a ha hne
          have hEq : j = j' := by
            by_contra hneq; exact Finset.disjoint_left.mp (S.hdisj j j' hneq) ha1 (S.hWsub j' haw)
          exact hEq ▸ haw
        · intro a ha ha2
          have hne : a.2 ∉ S.exc := fun hx => (S.hcover a.2).mp hx j ha2
          obtain ⟨j', _, haw⟩ := hR_in_supp a ha hne
          have hEq : j = j' := by
            by_contra hneq; exact Finset.disjoint_left.mp (S.hdisj j j' hneq) ha2 (S.hWsub j' haw)
          exact hEq ▸ haw
      hRed0 := by
        obtain ⟨ℓ, hℓ, c, x, hx_inj, hx_exc, hcov, hdeg0⟩ := S.hRed0
        refine ⟨ℓ, hℓ, c, x, hx_inj, hx_exc, hcov, fun j => ?_⟩
        have hout_eq : outTo R (x j) ((permOrbit S.σ (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion S.cl) =
            outTo S.R_red (x j) ((permOrbit S.σ (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion S.cl) := by
          unfold outTo
          congr 1; ext a; simp only [R, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨haRed | haBal, h1, h2⟩
            · exact ⟨haRed, h1, h2⟩
            · exact ((hRbal_no_exc a haBal).1 (h1 ▸ hx_exc j)).elim
          · rintro ⟨haRed, h1, h2⟩; exact ⟨Or.inl haRed, h1, h2⟩
        have hin_eq : inFrom R (x j) ((permOrbit S.σ (c j)).biUnion S.cl) =
            inFrom S.R_red (x j) ((permOrbit S.σ (c j)).biUnion S.cl) := by
          unfold inFrom
          congr 1; ext a; simp only [R, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨haRed | haBal, h1, h2⟩
            · exact ⟨haRed, h1, h2⟩
            · exact ((hRbal_no_exc a haBal).2 (h1 ▸ hx_exc j)).elim
          · rintro ⟨haRed, h1, h2⟩; exact ⟨Or.inl haRed, h1, h2⟩
        rw [hout_eq, hin_eq]
        exact hdeg0 j
      hBal := hBal_i
      hSup := by
        intro j
        have hsdiff : G \ R = S.G0 := by
          dsimp only [G]
          rw [Finset.union_sdiff_cancel_right hdisj_G0R]
        rw [hsdiff]
        exact S.hG0Sup j }
  refine ⟨{
    rp := rc.rp
    hrp := rc.hrp
    kap := rc.kap
    hkap := rc.hkap
    m := rc.m
    hm0 := by have := rc.hm0; omega
    hm_min := rc.hm_min
    hcount := rc.hcount
    hcountle := rc.hcountle
    hkap_approx := rc.hkap_approx
    slices := buildSlice
    hdisjSlices := by
      intro i j hij
      dsimp only [buildSlice]
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left,
          Finset.disjoint_union_right, Finset.disjoint_union_right,
          Finset.disjoint_union_right, Finset.disjoint_union_right,
          Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨rc.hdisjG0 i j hij, rc.hdisjG0R i j,
              Finset.disjoint_of_subset_right (hRbal_sub_H2 j) (rc.hdisjG0H2 i)⟩,
             ⟨(rc.hdisjG0R j i).symm, rc.hdisjR i j hij,
              Finset.disjoint_of_subset_right (hRbal_sub_H2 j) (rc.slices i).hDisjRredH2⟩,
             ⟨(Finset.disjoint_of_subset_right (hRbal_sub_H2 i) (rc.hdisjG0H2 j)).symm,
              (Finset.disjoint_of_subset_right (hRbal_sub_H2 i) (rc.slices j).hDisjRredH2).symm,
              hRbal_disj i j hij⟩⟩
  }⟩

end Assembly

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Balance.Main
