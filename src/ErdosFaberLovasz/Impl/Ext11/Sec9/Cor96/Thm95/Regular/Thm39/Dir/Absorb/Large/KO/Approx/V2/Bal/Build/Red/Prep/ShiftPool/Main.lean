import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedShiftSplit
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.ShiftPool.Equitable

/-!
# Osthus--Staden Section 5.3 (`V2_BBUILD_RED_S13_SH_POOL`)

Proves `RegPoolShiftV2Statement`: from any `RegPartShiftCertV2`, partitions the
remaining edge set `D_rem` across the `rp` slices via equitable bipartite
edge-partitioning on each `(color, half)` bucket and attaches a single bridge
vertex `x₀ ∈ exc` (valid since `liftPerm (σ0 i)` has a single orbit), yielding
`RegPrepShiftCertV2`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.ShiftPool.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoV2
open ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalBuild
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedSplit
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedPrepSplit
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedShiftSplit
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.ShiftPool.Equitable

section Helpers

private lemma cap_bound_of_equitable {excCard kap dMinRem D_cap k : ℕ}
    (hkap : 0 < kap) (hk : 0 < k) (hD_cap_pos : 1 ≤ D_cap)
    (hcnt : k * kap ≤ dMinRem) (hexc_cap : 4 * (excCard * kap) ≤ dMinRem * D_cap) :
    kap * ((excCard + k - 1) / k) ≤ (dMinRem / k) * D_cap := by
  have hkap_le_dmin : kap ≤ dMinRem / k := by
    rw [Nat.le_div_iff_mul_le hk]
    linarith
  by_cases hle : k ≤ excCard
  · have hdmin_pos : 1 ≤ dMinRem / k := le_trans hkap hkap_le_dmin
    have hdMinRem_le : dMinRem ≤ 2 * k * (dMinRem / k) := by
      have hdiv := Nat.div_add_mod dMinRem k
      have hmod := Nat.mod_lt dMinRem hk
      nlinarith
    have hdmax_le : k * ((excCard + k - 1) / k) ≤ 2 * excCard := by
      have h1 : k * ((excCard + k - 1) / k) ≤ excCard + k - 1 := by
        rw [mul_comm]; exact Nat.div_mul_le_self _ _
      omega
    have hmul : 2 * k * (kap * ((excCard + k - 1) / k)) ≤ 2 * k * ((dMinRem / k) * D_cap) := by
      calc 2 * k * (kap * ((excCard + k - 1) / k))
          = 2 * kap * (k * ((excCard + k - 1) / k)) := by ring
        _ ≤ 2 * kap * (2 * excCard) := Nat.mul_le_mul_left _ hdmax_le
        _ = 4 * (excCard * kap) := by ring
        _ ≤ dMinRem * D_cap := hexc_cap
        _ ≤ (2 * k * (dMinRem / k)) * D_cap := Nat.mul_le_mul_right _ hdMinRem_le
        _ = 2 * k * ((dMinRem / k) * D_cap) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  · have hdmax_le1 : (excCard + k - 1) / k ≤ 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred hk]
      omega
    calc kap * ((excCard + k - 1) / k)
        ≤ kap * 1 := Nat.mul_le_mul_left _ hdmax_le1
      _ = kap := mul_one _
      _ ≤ dMinRem / k := hkap_le_dmin
      _ = (dMinRem / k) * 1 := (mul_one _).symm
      _ ≤ (dMinRem / k) * D_cap := Nat.mul_le_mul_left _ hD_cap_pos

private lemma sliceTin_biUnion_eq {V : Type} [Fintype V] [DecidableEq V]
    {L p : ℕ} (baseW : Fin 2 → Fin (L * p) → Finset V)
    (pPerm : Equiv.Perm (Fin p)) (rShift : Fin p) (b : Fin 2) :
    (sliceTin L p rShift).biUnion (fun j => baseW b (sliceBasePerm pPerm j)) =
      (Finset.univ.image (fun c : Fin L =>
        finProdFinEquiv (c, pPerm (finRotate p rShift)))).biUnion (baseW b) := by
  ext v
  simp only [Finset.mem_biUnion, sliceTin, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨c, rfl⟩, hv⟩
    rw [sliceBasePerm_apply_pair] at hv
    exact ⟨finProdFinEquiv (c, pPerm (finRotate p rShift)), ⟨c, rfl⟩, hv⟩
  · rintro ⟨j, ⟨c, rfl⟩, hv⟩
    exact ⟨finProdFinEquiv (c, finRotate p rShift), ⟨c, rfl⟩, by
      rwa [sliceBasePerm_apply_pair]⟩

private lemma sliceTout_biUnion_eq {V : Type} [Fintype V] [DecidableEq V]
    {L p : ℕ} (baseW : Fin 2 → Fin (L * p) → Finset V)
    (pPerm : Equiv.Perm (Fin p)) (rShift : Fin p) (b : Fin 2) :
    (sliceTout L p rShift).biUnion (fun j => baseW b (sliceBasePerm pPerm j)) =
      (Finset.univ.image (fun c : Fin L =>
        finProdFinEquiv (c, pPerm rShift))).biUnion (baseW b) := by
  ext v
  simp only [Finset.mem_biUnion, sliceTout, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨c, rfl⟩, hv⟩
    rw [sliceBasePerm_apply_pair] at hv
    exact ⟨finProdFinEquiv (c, pPerm rShift), ⟨c, rfl⟩, hv⟩
  · rintro ⟨j, ⟨c, rfl⟩, hv⟩
    exact ⟨finProdFinEquiv (c, rShift), ⟨c, rfl⟩, by
      rwa [sliceBasePerm_apply_pair]⟩

private lemma card_filter_snd_le_exc {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (exc : Finset V) (hE : ∀ e ∈ E, e.1 ∈ exc) (y : V) :
    (E.filter (fun e => e.2 = y)).card ≤ exc.card := by
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter] at he ⊢
    exact hE e he.1
  · intro e1 he1 e2 he2 hfst
    simp only [Finset.mem_coe, Finset.mem_filter] at he1 he2
    exact Prod.ext hfst (he1.2.trans he2.2.symm)

private lemma card_filter_fst_le_exc {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (exc : Finset V) (hE : ∀ e ∈ E, e.2 ∈ exc) (y : V) :
    (E.filter (fun e => e.1 = y)).card ≤ exc.card := by
  refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter] at he ⊢
    exact hE e he.1
  · intro e1 he1 e2 he2 hsnd
    simp only [Finset.mem_coe, Finset.mem_filter] at he1 he2
    exact Prod.ext (he1.2.trans he2.2.symm) hsnd

end Helpers

/-- **Section 5.3 (`V2_BBUILD_RED_S13_SH_POOL`)**: build `RegPrepShiftCertV2`
from any `RegPartShiftCertV2`. -/
theorem reg_pool_shift_v2 : RegPoolShiftV2Statement := by
  intro α τ ν η P hP m_min V _ _ D r _hDloop C
  classical
  have hPval : ValidS5Params α τ ν η P := hP.1.1
  have hp5 : 5 ≤ P.p := by unfold ValidS5Params at hPval; tauto
  have hLp_pos : 0 < C.L * P.p := Nat.mul_pos (by have := C.hL3; omega) (by omega)
  let x0 : V := C.hexc_nonempty.choose
  have hx0_exc : x0 ∈ C.exc := C.hexc_nonempty.choose_spec
  let c0 : Fin (C.L * P.p) := ⟨0, hLp_pos⟩
  -- Define the 2 * P.p disjoint vertex buckets B_{a, b}.
  let bucketV : Fin P.p → Fin 2 → Finset V := fun a b =>
    (Finset.univ.image (fun c : Fin C.L => finProdFinEquiv (c, a))).biUnion (C.baseW b)
  have hbucket_disj_exc : ∀ (a : Fin P.p) (b : Fin 2), Disjoint C.exc (bucketV a b) := by
    intro a b
    rw [Finset.disjoint_left]
    intro v hv_exc hv_b
    rcases Finset.mem_biUnion.mp hv_b with ⟨j, _, hv_j⟩
    exact (C.hcover v).mp hv_exc j (C.hbaseW_sub b j hv_j)
  have hbucket_disj : ∀ (a1 a2 : Fin P.p) (b1 b2 : Fin 2),
      (a1, b1) ≠ (a2, b2) → Disjoint (bucketV a1 b1) (bucketV a2 b2) := by
    intro a1 a2 b1 b2 hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_biUnion.mp hv1 with ⟨j1, hj1, hvj1⟩
    rcases Finset.mem_biUnion.mp hv2 with ⟨j2, hj2, hvj2⟩
    rcases Finset.mem_image.mp hj1 with ⟨c1, _, rfl⟩
    rcases Finset.mem_image.mp hj2 with ⟨c2, _, rfl⟩
    by_cases hjeq : finProdFinEquiv (c1, a1) = finProdFinEquiv (c2, a2)
    · have hpair := finProdFinEquiv.injective hjeq
      have haeq : a1 = a2 := congrArg Prod.snd hpair
      have hbeq : b1 ≠ b2 := fun hb => hne (Prod.ext haeq hb)
      rw [hjeq] at hvj1
      fin_cases b1 <;> fin_cases b2
      · exact hbeq rfl
      · exact Finset.disjoint_left.mp (C.hbaseW_disj _) hvj1 hvj2
      · exact Finset.disjoint_left.mp (C.hbaseW_disj _) hvj2 hvj1
      · exact hbeq rfl
    · exact Finset.disjoint_left.mp (C.hbase_disj _ _ hjeq)
        (C.hbaseW_sub b1 _ hvj1) (C.hbaseW_sub b2 _ hvj2)
  -- Outgoing and incoming edge pools per (a, b) bucket inside C.D_rem.
  let Eout : Fin P.p → Fin 2 → Finset (V × V) := fun a b =>
    C.D_rem.filter (fun e => e.1 ∈ C.exc ∧ e.2 ∈ bucketV a b)
  let Ein : Fin P.p → Fin 2 → Finset (V × V) := fun a b =>
    C.D_rem.filter (fun e => e.2 ∈ C.exc ∧ e.1 ∈ bucketV a b)
  -- Slice index buckets for outgoing and incoming red edges.
  let outS : Fin P.p → Fin 2 → Finset (Fin C.rp) := fun a b =>
    Finset.univ.filter (fun i : Fin C.rp =>
      C.pPerm i (finRotate P.p (C.rShift i)) = a ∧ C.wHalf i = b)
  let inS : Fin P.p → Fin 2 → Finset (Fin C.rp) := fun a b =>
    Finset.univ.filter (fun i : Fin C.rp =>
      C.pPerm i (C.rShift i) = a ∧ C.wHalf i = b)
  -- Equitable partition of Eout a b across outS a b (whenever nonempty).
  have hout_part : ∀ (a : Fin P.p) (b : Fin 2), (outS a b).Nonempty →
      ∃ f : Fin (outS a b).card → Finset (V × V),
        (∀ idx, f idx ⊆ Eout a b) ∧
        (∀ idx1 idx2, idx1 ≠ idx2 → Disjoint (f idx1) (f idx2)) ∧
        (∀ v ∈ C.exc, ∀ idx,
          C.dMinRem / (outS a b).card ≤ ((f idx).filter (fun e => e.1 = v)).card) ∧
        (∀ y ∈ bucketV a b, ∀ idx,
          ((f idx).filter (fun e => e.2 = y)).card ≤
            (C.exc.card + (outS a b).card - 1) / (outS a b).card) := by
    intro a b hne
    have hk : 0 < (outS a b).card := Finset.card_pos.mpr hne
    obtain ⟨f, hsub, hdisj, hlo, hhi⟩ := exists_equitable_bipartite_partition
      C.exc (bucketV a b) (Eout a b) (fun e he => (Finset.mem_filter.mp he).2) (outS a b).card hk
    refine ⟨f, hsub, hdisj, ?_, ?_⟩
    · intro v hv idx
      have hdeg : C.dMinRem ≤ ((Eout a b).filter (fun e => e.1 = v)).card := by
        refine (C.hD_rem_out_color v hv a b).trans (Finset.card_le_card ?_)
        intro e he
        simp only [Finset.mem_filter, Eout, bucketV] at he ⊢
        exact ⟨⟨he.1, he.2.1 ▸ hv, he.2.2⟩, he.2.1⟩
      exact (Nat.div_le_div_right hdeg).trans (hlo v hv idx)
    · intro y hy idx
      have hdeg : ((Eout a b).filter (fun e => e.2 = y)).card ≤ C.exc.card :=
        card_filter_snd_le_exc (Eout a b) C.exc (fun e he => (Finset.mem_filter.mp he).2.1) y
      exact (hhi y hy idx).trans (Nat.div_le_div_right (by omega))
  -- Equitable partition of Ein a b across inS a b (via swap).
  have hin_part : ∀ (a : Fin P.p) (b : Fin 2), (inS a b).Nonempty →
      ∃ f : Fin (inS a b).card → Finset (V × V),
        (∀ idx, f idx ⊆ Ein a b) ∧
        (∀ idx1 idx2, idx1 ≠ idx2 → Disjoint (f idx1) (f idx2)) ∧
        (∀ v ∈ C.exc, ∀ idx,
          C.dMinRem / (inS a b).card ≤ ((f idx).filter (fun e => e.2 = v)).card) ∧
        (∀ y ∈ bucketV a b, ∀ idx,
          ((f idx).filter (fun e => e.1 = y)).card ≤
            (C.exc.card + (inS a b).card - 1) / (inS a b).card) := by
    intro a b hne
    have hk : 0 < (inS a b).card := Finset.card_pos.mpr hne
    let Esw := (Ein a b).image Prod.swap
    have hEsw : ∀ e ∈ Esw, e.1 ∈ C.exc ∧ e.2 ∈ bucketV a b := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
      exact (Finset.mem_filter.mp he0).2
    obtain ⟨g, hsub, hdisj, hlo, hhi⟩ := exists_equitable_bipartite_partition
      C.exc (bucketV a b) Esw hEsw (inS a b).card hk
    refine ⟨fun idx => (g idx).image Prod.swap, ?_, ?_, ?_, ?_⟩
    · intro idx e he
      rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
      rcases Finset.mem_image.mp (hsub idx he0) with ⟨e1, he1, heq⟩
      rw [← heq, Prod.swap_swap]; exact he1
    · intro idx1 idx2 hne_idx
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨e1, h1, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨e2, h2, heq⟩
      have : e1 = e2 := Prod.swap_injective heq.symm
      subst this
      exact Finset.disjoint_left.mp (hdisj idx1 idx2 hne_idx) h1 h2
    · intro v hv idx
      have hcard_eq : (((g idx).image Prod.swap).filter (fun e => e.2 = v)).card =
          ((g idx).filter (fun e => e.1 = v)).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ Prod.swap_injective]
        rfl
      rw [hcard_eq]
      have hdeg_sw : (Esw.filter (fun e => e.1 = v)).card =
          ((Ein a b).filter (fun e => e.2 = v)).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ Prod.swap_injective]
        rfl
      have hdeg : C.dMinRem ≤ (Esw.filter (fun e => e.1 = v)).card := by
        rw [hdeg_sw]
        refine (C.hD_rem_in_color v hv a b).trans (Finset.card_le_card ?_)
        intro e he
        simp only [Finset.mem_filter, Ein, bucketV] at he ⊢
        exact ⟨⟨he.1, he.2.1 ▸ hv, he.2.2⟩, he.2.1⟩
      exact (Nat.div_le_div_right hdeg).trans (hlo v hv idx)
    · intro y hy idx
      have hcard_eq : (((g idx).image Prod.swap).filter (fun e => e.1 = y)).card =
          ((g idx).filter (fun e => e.2 = y)).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ Prod.swap_injective]
        rfl
      rw [hcard_eq]
      have hdeg : (Esw.filter (fun e => e.2 = y)).card ≤ C.exc.card :=
        card_filter_snd_le_exc Esw C.exc (fun e he => (hEsw e he).1) y
      exact (hhi y hy idx).trans (Nat.div_le_div_right (by omega))
  -- Choose the per-bucket partitions and assign Hout i, Hin i to each slice i : Fin C.rp.
  choose fOut hfOut_sub hfOut_disj hfOut_lo hfOut_hi using hout_part
  choose fIn hfIn_sub hfIn_disj hfIn_lo hfIn_hi using hin_part
  let aOut : Fin C.rp → Fin P.p := fun i => C.pPerm i (finRotate P.p (C.rShift i))
  let aIn : Fin C.rp → Fin P.p := fun i => C.pPerm i (C.rShift i)
  have hi_out : ∀ i : Fin C.rp, i ∈ outS (aOut i) (C.wHalf i) := fun i =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl, rfl⟩
  have hi_in : ∀ i : Fin C.rp, i ∈ inS (aIn i) (C.wHalf i) := fun i =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl, rfl⟩
  let Hout : Fin C.rp → Finset (V × V) := fun i =>
    let a := aOut i
    let b := C.wHalf i
    fOut a b ⟨i, hi_out i⟩ ((outS a b).equivFin ⟨i, hi_out i⟩)
  let Hin : Fin C.rp → Finset (V × V) := fun i =>
    let a := aIn i
    let b := C.wHalf i
    fIn a b ⟨i, hi_in i⟩ ((inS a b).equivFin ⟨i, hi_in i⟩)
  let Hred : Fin C.rp → Finset (V × V) := fun i => Hout i ∪ Hin i
  have hHout_sub_E : ∀ i : Fin C.rp, Hout i ⊆ Eout (aOut i) (C.wHalf i) := fun i =>
    hfOut_sub (aOut i) (C.wHalf i) ⟨i, hi_out i⟩ _
  have hHin_sub_E : ∀ i : Fin C.rp, Hin i ⊆ Ein (aIn i) (C.wHalf i) := fun i =>
    hfIn_sub (aIn i) (C.wHalf i) ⟨i, hi_in i⟩ _
  have hHred_sub_Drem : ∀ i : Fin C.rp, Hred i ⊆ C.D_rem := fun i =>
    Finset.union_subset
      ((hHout_sub_E i).trans (Finset.filter_subset _ _))
      ((hHin_sub_E i).trans (Finset.filter_subset _ _))
  have hHout_disj_Hin : ∀ i j : Fin C.rp, Disjoint (Hout i) (Hin j) := by
    intro i j
    rw [Finset.disjoint_left]
    intro e hei hej
    have h1 := (Finset.mem_filter.mp (hHout_sub_E i hei)).2.1
    have h2 := (Finset.mem_filter.mp (hHin_sub_E j hej)).2.2
    exact Finset.disjoint_left.mp (hbucket_disj_exc (aIn j) (C.wHalf j)) h1 h2
  have hHout_eq : ∀ (a : Fin P.p) (b : Fin 2) (j : Fin C.rp)
      (ha : aOut j = a) (hb : C.wHalf j = b) (hne : (outS a b).Nonempty) (hj : j ∈ outS a b),
      Hout j = fOut a b hne ((outS a b).equivFin ⟨j, hj⟩) := by
    intro a b j ha hb hne hj; subst ha; subst hb; rfl
  have hHin_eq : ∀ (a : Fin P.p) (b : Fin 2) (j : Fin C.rp)
      (ha : aIn j = a) (hb : C.wHalf j = b) (hne : (inS a b).Nonempty) (hj : j ∈ inS a b),
      Hin j = fIn a b hne ((inS a b).equivFin ⟨j, hj⟩) := by
    intro a b j ha hb hne hj; subst ha; subst hb; rfl
  have hHout_disj : ∀ i j : Fin C.rp, i ≠ j → Disjoint (Hout i) (Hout j) := by
    intro i j hij
    by_cases hsame : (aOut i, C.wHalf i) = (aOut j, C.wHalf j)
    · have ha : aOut j = aOut i := (congrArg Prod.fst hsame).symm
      have hb : C.wHalf j = C.wHalf i := (congrArg Prod.snd hsame).symm
      have hj_mem : j ∈ outS (aOut i) (C.wHalf i) := ha ▸ hb ▸ hi_out j
      have hne_idx :
          (outS (aOut i) (C.wHalf i)).equivFin ⟨i, hi_out i⟩ ≠
          (outS (aOut i) (C.wHalf i)).equivFin ⟨j, hj_mem⟩ := by
        intro h
        exact hij (congrArg Subtype.val ((outS (aOut i) (C.wHalf i)).equivFin.injective h))
      rw [hHout_eq (aOut i) (C.wHalf i) j ha hb ⟨i, hi_out i⟩ hj_mem]
      exact hfOut_disj (aOut i) (C.wHalf i) ⟨i, hi_out i⟩ _ _ hne_idx
    · rw [Finset.disjoint_left]
      intro e hei hej
      have h1 := (Finset.mem_filter.mp (hHout_sub_E i hei)).2.2
      have h2 := (Finset.mem_filter.mp (hHout_sub_E j hej)).2.2
      exact Finset.disjoint_left.mp (hbucket_disj _ _ _ _ hsame) h1 h2
  have hHin_disj : ∀ i j : Fin C.rp, i ≠ j → Disjoint (Hin i) (Hin j) := by
    intro i j hij
    by_cases hsame : (aIn i, C.wHalf i) = (aIn j, C.wHalf j)
    · have ha : aIn j = aIn i := (congrArg Prod.fst hsame).symm
      have hb : C.wHalf j = C.wHalf i := (congrArg Prod.snd hsame).symm
      have hj_mem : j ∈ inS (aIn i) (C.wHalf i) := ha ▸ hb ▸ hi_in j
      have hne_idx :
          (inS (aIn i) (C.wHalf i)).equivFin ⟨i, hi_in i⟩ ≠
          (inS (aIn i) (C.wHalf i)).equivFin ⟨j, hj_mem⟩ := by
        intro h
        exact hij (congrArg Subtype.val ((inS (aIn i) (C.wHalf i)).equivFin.injective h))
      rw [hHin_eq (aIn i) (C.wHalf i) j ha hb ⟨i, hi_in i⟩ hj_mem]
      exact hfIn_disj (aIn i) (C.wHalf i) ⟨i, hi_in i⟩ _ _ hne_idx
    · rw [Finset.disjoint_left]
      intro e hei hej
      have h1 := (Finset.mem_filter.mp (hHin_sub_E i hei)).2.2
      have h2 := (Finset.mem_filter.mp (hHin_sub_E j hej)).2.2
      exact Finset.disjoint_left.mp (hbucket_disj _ _ _ _ hsame) h1 h2
  -- Build each RegPrepShiftSliceV2.
  let mkSlice : Fin C.rp → RegPrepShiftSliceV2 V D C.L P C.base C.R0 α τ ν η C.kap C.m := fun i =>
    let kOut := (outS (aOut i) (C.wHalf i)).card
    let kIn := (inS (aIn i) (C.wHalf i)).card
    have hkOut_pos : 0 < kOut := Finset.card_pos.mpr ⟨i, hi_out i⟩
    have hkIn_pos : 0 < kIn := Finset.card_pos.mpr ⟨i, hi_in i⟩
    let dMinOut := C.dMinRem / kOut
    let dMaxOut := (C.exc.card + kOut - 1) / kOut
    let dMinIn := C.dMinRem / kIn
    let dMaxIn := (C.exc.card + kIn - 1) / kIn
    { hk_small := C.hk_small
      pPerm := C.pPerm i
      cl := fun j => C.base (sliceBasePerm (C.pPerm i) j)
      hcl_base := fun _ => Finset.Subset.rfl
      hcard := fun j => C.hbase_card (sliceBasePerm (C.pPerm i) j)
      exc := C.exc
      hcover := fun v => by
        rw [C.hcover v]
        constructor
        · intro h j; exact h (sliceBasePerm (C.pPerm i) j)
        · intro h j
          have := h ((sliceBasePerm (C.pPerm i)).symm j)
          simpa using this
      hexc_small := C.hexc_small
      σ0 := C.σ0 i
      hσ0 := C.hσ0 i
      rShift := C.rShift i
      G0 := C.G0 i
      hG0sub := C.hG0sub i
      hG0Nonred := C.hG0Nonred i
      hG0Sup := C.hG0Sup i
      W := fun j => C.baseW (C.wHalf i) (sliceBasePerm (C.pPerm i) j)
      hWsub := fun j => C.hbaseW_sub (C.wHalf i) (sliceBasePerm (C.pPerm i) j)
      hWcard := fun j => C.hbaseW_card (C.wHalf i) (sliceBasePerm (C.pPerm i) j)
      ℓ := 1
      hℓ := Nat.one_pos
      c := fun _ => c0
      x := fun _ => x0
      hx_inj := fun a b _ => Subsingleton.elim a b
      hx_exc := fun _ => hx0_exc
      hcov_orb := fun j => ⟨⟨0, Nat.one_pos⟩, by rw [C.hσ0_single i c0]; exact Finset.mem_univ j⟩
      Hred := Hred i
      hHred_sub := (hHred_sub_Drem i).trans C.hD_rem_sub
      dMinOut := dMinOut
      dMaxOut := dMaxOut
      dMinIn := dMinIn
      dMaxIn := dMaxIn
      hdMinOut := by
        rw [Nat.le_div_iff_mul_le hkOut_pos, mul_comm]
        exact C.hcnt_out_le (aOut i) (C.wHalf i)
      hdMinIn := by
        rw [Nat.le_div_iff_mul_le hkIn_pos, mul_comm]
        exact C.hcnt_in_le (aIn i) (C.wHalf i)
      hHred_degOut := fun v hv _ => by
        rw [sliceTin_biUnion_eq]
        refine (hfOut_lo (aOut i) (C.wHalf i) ⟨i, hi_out i⟩ v hv
          ((outS (aOut i) (C.wHalf i)).equivFin ⟨i, hi_out i⟩)).trans (Finset.card_le_card ?_)
        intro e he
        rw [Finset.mem_filter] at he ⊢
        refine ⟨Finset.mem_union_left _ he.1, he.2, (Finset.mem_filter.mp (hHout_sub_E i he.1)).2.2⟩
      hHred_degOut_bridge := fun j => by
        rw [C.hσ0_single i c0, Finset.inter_univ, sliceTin_biUnion_eq]
        dsimp only
        refine (hfOut_lo (aOut i) (C.wHalf i) ⟨i, hi_out i⟩ x0 hx0_exc
          ((outS (aOut i) (C.wHalf i)).equivFin ⟨i, hi_out i⟩)).trans (Finset.card_le_card ?_)
        intro e he
        rw [Finset.mem_filter] at he ⊢
        refine ⟨Finset.mem_union_left _ he.1, he.2, (Finset.mem_filter.mp (hHout_sub_E i he.1)).2.2⟩
      hHred_degIn := fun v hv _ => by
        rw [sliceTout_biUnion_eq]
        refine (hfIn_lo (aIn i) (C.wHalf i) ⟨i, hi_in i⟩ v hv
          ((inS (aIn i) (C.wHalf i)).equivFin ⟨i, hi_in i⟩)).trans (Finset.card_le_card ?_)
        intro e he
        rw [Finset.mem_filter] at he ⊢
        refine ⟨Finset.mem_union_right _ he.1, he.2, (Finset.mem_filter.mp (hHin_sub_E i he.1)).2.2⟩
      hHred_degIn_bridge := fun j => by
        rw [C.hσ0_single i c0, Finset.inter_univ, sliceTout_biUnion_eq]
        dsimp only
        refine (hfIn_lo (aIn i) (C.wHalf i) ⟨i, hi_in i⟩ x0 hx0_exc
          ((inS (aIn i) (C.wHalf i)).equivFin ⟨i, hi_in i⟩)).trans (Finset.card_le_card ?_)
        intro e he
        rw [Finset.mem_filter] at he ⊢
        refine ⟨Finset.mem_union_right _ he.1, he.2, (Finset.mem_filter.mp (hHin_sub_E i he.1)).2.2⟩
      hHred_maxOut := fun y _hy => by
        by_cases hyb : y ∈ bucketV (aOut i) (C.wHalf i)
        · refine le_trans (Finset.card_le_card ?_) (hfOut_hi (aOut i) (C.wHalf i) ⟨i, hi_out i⟩ y hyb
            ((outS (aOut i) (C.wHalf i)).equivFin ⟨i, hi_out i⟩))
          intro e he
          rw [Finset.mem_filter] at he ⊢
          rcases Finset.mem_union.mp he.1 with h1 | h2
          · exact ⟨h1, he.2.2⟩
          · exfalso
            exact Finset.disjoint_left.mp (hbucket_disj_exc (aIn i) (C.wHalf i))
              he.2.1 (Finset.mem_filter.mp (hHin_sub_E i h2)).2.2
        · have hempty : ((Hred i).filter (fun a => a.1 ∈ C.exc ∧ a.2 = y)) = ∅ := by
            rw [Finset.eq_empty_iff_forall_not_mem]
            intro e he
            rw [Finset.mem_filter] at he
            rcases Finset.mem_union.mp he.1 with h1 | h2
            · exact hyb (he.2.2 ▸ (Finset.mem_filter.mp (hHout_sub_E i h1)).2.2)
            · exact Finset.disjoint_left.mp (hbucket_disj_exc (aIn i) (C.wHalf i))
                he.2.1 (Finset.mem_filter.mp (hHin_sub_E i h2)).2.2
          rw [hempty, Finset.card_empty]
          exact Nat.zero_le _
      hHred_maxIn := fun y _hy => by
        by_cases hyb : y ∈ bucketV (aIn i) (C.wHalf i)
        · refine le_trans (Finset.card_le_card ?_) (hfIn_hi (aIn i) (C.wHalf i) ⟨i, hi_in i⟩ y hyb
            ((inS (aIn i) (C.wHalf i)).equivFin ⟨i, hi_in i⟩))
          intro e he
          rw [Finset.mem_filter] at he ⊢
          rcases Finset.mem_union.mp he.1 with h1 | h2
          · exfalso
            exact Finset.disjoint_left.mp (hbucket_disj_exc (aOut i) (C.wHalf i))
              he.2.1 (Finset.mem_filter.mp (hHout_sub_E i h1)).2.2
          · exact ⟨h2, he.2.2⟩
        · have hempty : ((Hred i).filter (fun a => a.2 ∈ C.exc ∧ a.1 = y)) = ∅ := by
            rw [Finset.eq_empty_iff_forall_not_mem]
            intro e he
            rw [Finset.mem_filter] at he
            rcases Finset.mem_union.mp he.1 with h1 | h2
            · exact Finset.disjoint_left.mp (hbucket_disj_exc (aOut i) (C.wHalf i))
                he.2.1 (Finset.mem_filter.mp (hHout_sub_E i h1)).2.2
            · exact hyb (he.2.2 ▸ (Finset.mem_filter.mp (hHin_sub_E i h2)).2.2)
          rw [hempty, Finset.card_empty]
          exact Nat.zero_le _
      hCapOut := ⟨C.D_cap, C.hD_cap_le,
        cap_bound_of_equitable C.hkap hkOut_pos C.hD_cap_pos
          (C.hcnt_out_le (aOut i) (C.wHalf i)) C.hexc_cap⟩
      hCapIn := ⟨C.D_cap, C.hD_cap_le,
        cap_bound_of_equitable C.hkap hkIn_pos C.hD_cap_pos
          (C.hcnt_in_le (aIn i) (C.wHalf i)) C.hexc_cap⟩ }
  exact ⟨{
    rp := C.rp
    hrp := C.hrp
    kap := C.kap
    hkap := C.hkap
    m := C.m
    hm0 := C.hm0
    hm_min := C.hm_min
    hm_even := C.hm_even
    hcount := C.hcount
    hcountle := C.hcountle
    hkap_approx := C.hkap_approx
    hkap_lb := C.hkap_lb
    hrp_small := C.hrp_small
    L := C.L
    hL3 := C.hL3
    hL_lb := C.hL_lb
    base := C.base
    hbase_disj := C.hbase_disj
    R0 := C.R0
    hR0_loop := C.hR0_loop
    hR0_deg := C.hR0_deg
    hR0_exp := C.hR0_exp
    H2 := C.H2
    hH2sub := C.hH2sub
    hH2_base := C.hH2_base
    slices := mkSlice
    hdisjG0 := C.hdisjG0
    hdisjG0H2 := C.hdisjG0H2
    hdisjHredG0 := fun i j =>
      Disjoint.mono_right (hHred_sub_Drem j) (C.hD_rem_disjG0 i)
    hdisjHredH2 := fun i =>
      Disjoint.mono_left (hHred_sub_Drem i) C.hD_rem_disjH2
    hdisjHred := fun i j hij =>
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hHout_disj i j hij, hHout_disj_Hin i j⟩,
         Finset.disjoint_union_right.mpr ⟨(hHout_disj_Hin j i).symm, hHin_disj i j hij⟩⟩
  }⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.ShiftPool.Main
