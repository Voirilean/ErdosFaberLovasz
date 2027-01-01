import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.TrimBridgeBuild

/-!
# Main Assembly for `V3_BAL_PREP_PART_V2_TRIM` (`reg_trim_local_v3_v2`)

Combines `TrimBridgeBuild.build_trim_data` with two-pass `greedy_assign_edges` on `H_trim`
to construct `Hlocal i = Hbridge_slice i ∪ E_out i ∪ E_in i`, `H2'`, `D_rem_out`, and
`D_rem_in`, proving `RegTrimLocalV3V2Statement`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoV2
open ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedPrepSplit
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedShiftSplit
open ErdosFaberLovasz.Specs.Thm39DirKoV3Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepSplitV2
open ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepPartV2Split
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.ParamBounds
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.TrimSuperreg
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.GreedyLocal
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.WalkBridge
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.SliceTrimBuild
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.TrimBridgeBuild

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma layer_diff_card_le
    {D : Finset (V × V)} {α τ ν η : ℝ} {r : ℕ} {P : S5Params} {m_min : ℕ}
    (cert : RegBaseCertV3V2 V D α τ ν η r P m_min)
    (td : TrimData cert) (i : Fin cert.rp) (a0 : Fin P.p) :
    ((Finset.univ.biUnion (fun c : Fin cert.L =>
        cert.baseW (cert.wHalf i) (finProdFinEquiv (c, cert.pPerm i a0)))) \
      ((Finset.univ.image (fun c : Fin cert.L => finProdFinEquiv (c, a0))).biUnion (td.W i))).card ≤
      cert.L * cert.s_half := by
  classical
  have hsub : (Finset.univ.biUnion (fun c : Fin cert.L =>
        cert.baseW (cert.wHalf i) (finProdFinEquiv (c, cert.pPerm i a0)))) \
      ((Finset.univ.image (fun c : Fin cert.L => finProdFinEquiv (c, a0))).biUnion (td.W i)) ⊆
      Finset.univ.biUnion (fun c : Fin cert.L =>
        cert.baseW (cert.wHalf i) (finProdFinEquiv (c, cert.pPerm i a0)) \
          td.W i (finProdFinEquiv (c, a0))) := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvB, hvNotW⟩
    rcases Finset.mem_biUnion.mp hvB with ⟨c, _, hvc⟩
    refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hvc, fun hW => hvNotW ?_⟩⟩
    exact Finset.mem_biUnion.mpr ⟨finProdFinEquiv (c, a0),
      Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, hW⟩
  calc _ ≤ ∑ c : Fin cert.L,
        (cert.baseW (cert.wHalf i) (finProdFinEquiv (c, cert.pPerm i a0)) \
          td.W i (finProdFinEquiv (c, a0))).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ _c : Fin cert.L, cert.s_half := by
        refine Finset.sum_congr rfl (fun c _ => ?_)
        have hWsub : td.W i (finProdFinEquiv (c, a0)) ⊆
            cert.baseW (cert.wHalf i) (finProdFinEquiv (c, cert.pPerm i a0)) := by
          have h1 := (td.hW_sub_U i (finProdFinEquiv (c, a0))).trans (td.hU_sub _ _)
          simpa [sliceBasePerm] using h1
        rw [Finset.card_sdiff hWsub, cert.hbaseW_card, td.hW_card]
        have := cert.hM_even; have := cert.hm_pos; omega
    _ = cert.L * cert.s_half := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma out_deg_into_layer_ge
    (H : Finset (V × V)) (v : V) (Layer Wset : Finset V) (d_min diff_cap : ℕ)
    (hH : d_min ≤ (H.filter (fun e => e.1 = v ∧ e.2 ∈ Layer)).card)
    (hdiff : (Layer \ Wset).card ≤ diff_cap) :
    d_min - diff_cap ≤ (H.filter (fun e => e.1 = v ∧ e.2 ∈ Wset)).card := by
  classical
  have hsub : H.filter (fun e => e.1 = v ∧ e.2 ∈ Layer) ⊆
      H.filter (fun e => e.1 = v ∧ e.2 ∈ Wset) ∪
      (Layer \ Wset).image (fun y => (v, y)) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heH, he1, heL⟩
    by_cases hW : e.2 ∈ Wset
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, he1, hW⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨e.2, Finset.mem_sdiff.mpr ⟨heL, hW⟩, Prod.ext he1.symm rfl⟩)
  have hle : (H.filter (fun e => e.1 = v ∧ e.2 ∈ Layer)).card ≤
      (H.filter (fun e => e.1 = v ∧ e.2 ∈ Wset)).card + (Layer \ Wset).card := by
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ + ((Layer \ Wset).image (fun y => (v, y))).card := Finset.card_union_le _ _
      _ ≤ _ + (Layer \ Wset).card := Nat.add_le_add_left Finset.card_image_le _
  omega

private lemma in_deg_from_layer_ge
    (H : Finset (V × V)) (v : V) (Layer Wset : Finset V) (d_min diff_cap : ℕ)
    (hH : d_min ≤ (H.filter (fun e => e.2 = v ∧ e.1 ∈ Layer)).card)
    (hdiff : (Layer \ Wset).card ≤ diff_cap) :
    d_min - diff_cap ≤ (H.filter (fun e => e.2 = v ∧ e.1 ∈ Wset)).card := by
  classical
  have hsub : H.filter (fun e => e.2 = v ∧ e.1 ∈ Layer) ⊆
      H.filter (fun e => e.2 = v ∧ e.1 ∈ Wset) ∪
      (Layer \ Wset).image (fun y => (y, v)) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heH, he2, heL⟩
    by_cases hW : e.1 ∈ Wset
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, he2, hW⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨e.1, Finset.mem_sdiff.mpr ⟨heL, hW⟩, Prod.ext rfl he2.symm⟩)
  have hle : (H.filter (fun e => e.2 = v ∧ e.1 ∈ Layer)).card ≤
      (H.filter (fun e => e.2 = v ∧ e.1 ∈ Wset)).card + (Layer \ Wset).card := by
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ + ((Layer \ Wset).image (fun y => (y, v))).card := Finset.card_union_le _ _
      _ ≤ _ + (Layer \ Wset).card := Nat.add_le_add_left Finset.card_image_le _
  omega

/-- Constructs disjoint `E_out, E_in ⊆ cert.H_trim` covering all non-bridge trimmed vertices. -/
private lemma build_trim_edges
    {D : Finset (V × V)} {α τ ν η : ℝ} {r : ℕ} {P : S5Params} {m_min : ℕ}
    (hP : GoodS5ParamsV3Bal α τ ν η P)
    (cert : RegBaseCertV3V2 V D α τ ν η r P m_min)
    (td : TrimData cert) :
    ∃ E_out E_in : Fin cert.rp → Finset (V × V),
      (∀ i, E_out i ⊆ cert.H_trim) ∧
      (∀ i, E_in i ⊆ cert.H_trim) ∧
      (∀ i j, i ≠ j → Disjoint (E_out i) (E_out j)) ∧
      (∀ i j, i ≠ j → Disjoint (E_in i) (E_in j)) ∧
      (∀ i j, Disjoint (E_out i) (E_in j)) ∧
      (∀ i, ∀ e ∈ E_out i, e.1 ∈ td.trim_nb i ∧ e.2 ∈ (sliceTin cert.L P.p (cert.rShift i)).biUnion (td.W i)) ∧
      (∀ i, ∀ e ∈ E_in i, e.2 ∈ td.trim_nb i ∧ e.1 ∈ (sliceTout cert.L P.p (cert.rShift i)).biUnion (td.W i)) ∧
      (∀ i, ∀ v ∈ td.trim_nb i, ((E_out i).filter (fun e => e.1 = v)).card = cert.kap) ∧
      (∀ i, ∀ v ∈ td.trim_nb i, ((E_in i).filter (fun e => e.2 = v)).card = cert.kap) ∧
      (∀ i, ∀ y : V, ((E_out i).filter (fun e => e.2 = y)).card ≤ cert.D_cap / 4) ∧
      (∀ i, ∀ y : V, ((E_in i).filter (fun e => e.1 = y)).card ≤ cert.D_cap / 4) := by
  classical
  let C_loc : ℕ := cert.D_cap / 4
  have hCloc : 0 < C_loc := by have := cert.hD_cap_pos; omega
  let N_trim : ℕ := cert.L * P.p * (2 * td.B_max)
  let T_out : Fin cert.rp → Finset V := fun i =>
    (sliceTin cert.L P.p (cert.rShift i)).biUnion (td.W i)
  let T_in : Fin cert.rp → Finset V := fun i =>
    (sliceTout cert.L P.p (cert.rShift i)).biUnion (td.W i)
  have hTout_deg : ∀ i v, cert.d_trim - cert.L * cert.s_half ≤
      (cert.H_trim.filter (fun e => e.1 = v ∧ e.2 ∈ T_out i)).card := by
    intro i v
    apply out_deg_into_layer_ge cert.H_trim v
      (Finset.univ.biUnion (fun c : Fin cert.L =>
        cert.baseW (cert.wHalf i) (finProdFinEquiv (c, cert.pPerm i (finRotate P.p (cert.rShift i))))))
      (T_out i) cert.d_trim (cert.L * cert.s_half)
    · have h := cert.hHtrim_out v (cert.pPerm i (finRotate P.p (cert.rShift i))) (cert.wHalf i)
      convert h using 2
      ext e; simp
    · exact layer_diff_card_le cert td i (finRotate P.p (cert.rShift i))
  have hTin_deg : ∀ i v, cert.d_trim - cert.L * cert.s_half ≤
      (cert.H_trim.filter (fun e => e.2 = v ∧ e.1 ∈ T_in i)).card := by
    intro i v
    apply in_deg_from_layer_ge cert.H_trim v
      (Finset.univ.biUnion (fun c : Fin cert.L =>
        cert.baseW (cert.wHalf i) (finProdFinEquiv (c, cert.pPerm i (cert.rShift i)))))
      (T_in i) cert.d_trim (cert.L * cert.s_half)
    · have h := cert.hHtrim_in v (cert.pPerm i (cert.rShift i)) (cert.wHalf i)
      convert h using 2
      ext e; simp
    · exact layer_diff_card_le cert td i (cert.rShift i)
  let H_rev : Finset (V × V) := cert.H_trim.image Prod.swap
  have hHrev_deg : ∀ i v, cert.d_trim - cert.L * cert.s_half ≤
      (H_rev.filter (fun e => e.1 = v ∧ e.2 ∈ T_in i)).card := by
    intro i v
    have hcard : (H_rev.filter (fun e => e.1 = v ∧ e.2 ∈ T_in i)).card =
        (cert.H_trim.filter (fun e => e.2 = v ∧ e.1 ∈ T_in i)).card := by
      refine Finset.card_bij (fun e _ => e.swap) ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heR, he1, he2⟩
        rcases Finset.mem_image.mp heR with ⟨e0, he0, rfl⟩
        exact Finset.mem_filter.mpr ⟨he0, he1, he2⟩
      · intro e1 _ e2 _ h; exact Prod.swap_injective h
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heH, he2, he1⟩
        exact ⟨e.swap, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, heH, rfl⟩, he2, he1⟩,
          Prod.swap_swap e⟩
    rw [hcard]; exact hTin_deg i v
  have hslack : td.T * cert.kap + (cert.L * P.p * (2 * cert.s_half) * cert.kap) / C_loc + cert.kap ≤
      cert.d_trim - cert.L * cert.s_half := by
    have h := cert.hHtrim_slack
    rw [← td.hT_def] at h
    dsimp only [C_loc]
    omega
  have hN_le_full : N_trim ≤ cert.L * P.p * (2 * cert.s_half) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 td.hB_max_le)
  have hswap_sub : ∀ E : Finset (V × V), E ⊆ H_rev → E.image Prod.swap ⊆ cert.H_trim := by
    intro E hE e he
    rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
    rcases Finset.mem_image.mp (hE he0) with ⟨e1, he1, heq⟩
    rw [← heq, Prod.swap_swap]; exact he1
  have hswap_disj : ∀ E1 E2 : Finset (V × V), Disjoint E1 E2 →
      Disjoint (E1.image Prod.swap) (E2.image Prod.swap) := by
    intro E1 E2 hd
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, hb, hab⟩
    exact Finset.disjoint_left.mp hd ha (Prod.swap_injective hab ▸ hb)
  have hswap_deg2 : ∀ E : Finset (V × V), ∀ v : V,
      ((E.image Prod.swap).filter (fun e => e.2 = v)).card = (E.filter (fun e => e.1 = v)).card := by
    intro E v
    refine Finset.card_bij (fun e _ => e.swap) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heI, he2⟩
      rcases Finset.mem_image.mp heI with ⟨e0, he0, rfl⟩
      exact Finset.mem_filter.mpr ⟨he0, he2⟩
    · intro a _ b _ h; exact Prod.swap_injective h
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, he1⟩
      exact ⟨e.swap, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, heE, rfl⟩, he1⟩,
        Prod.swap_swap e⟩
  have hswap_deg1 : ∀ E : Finset (V × V), ∀ y : V,
      ((E.image Prod.swap).filter (fun e => e.1 = y)).card = (E.filter (fun e => e.2 = y)).card := by
    intro E y
    refine Finset.card_bij (fun e _ => e.swap) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heI, he1⟩
      rcases Finset.mem_image.mp heI with ⟨e0, he0, rfl⟩
      exact Finset.mem_filter.mpr ⟨he0, he1⟩
    · intro a _ b _ h; exact Prod.swap_injective h
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, he2⟩
      exact ⟨e.swap, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, heE, rfl⟩, he2⟩,
        Prod.swap_swap e⟩
  -- Case split: `rp = 1`, `rp ≥ 2 ∧ T ≤ 1`, `rp ≥ 2 ∧ T ≥ 2`
  by_cases hrp1 : cert.rp = 1
  · let C_glob := cert.rp * N_trim * cert.kap + 1
    have hdiv0 : (cert.rp * N_trim * cert.kap) / C_glob = 0 :=
      Nat.div_eq_of_lt (Nat.lt_succ_self _)
    have hfreq0 : ∀ i : Fin cert.rp, ∀ v ∈ td.trim_nb i,
        (Finset.univ.filter (fun i' : Fin cert.rp => i'.1 < i.1 ∧ v ∈ td.trim_nb i')).card ≤ 0 := by
      intro i _ _
      have hi0 : i.1 = 0 := by omega
      simp [hi0]
    have hNdiv : (cert.L * P.p * (2 * td.B_max) * cert.kap) / C_loc ≤
        (cert.L * P.p * (2 * cert.s_half) * cert.kap) / C_loc :=
      Nat.div_le_div_right (Nat.mul_le_mul_right cert.kap hN_le_full)
    obtain ⟨E_out, ho_sub, _, ho_disj, ho_mem, ho_deg, ho_loc, _⟩ :=
      greedy_assign_edges (T_prev := 0) (D_used0 := 0) hCloc (Nat.succ_pos _)
        cert.H_trim ∅ td.trim_nb T_out td.htrim_nb_card hfreq0 (fun _ _ _ => by simp)
        (fun i v _ => by
          rw [hdiv0]; have := hTout_deg i v; omega)
    obtain ⟨E_in_r, hi_sub, _, hi_disj, hi_mem, hi_deg, hi_loc, _⟩ :=
      greedy_assign_edges (T_prev := 0) (D_used0 := 0) hCloc (Nat.succ_pos _)
        H_rev ∅ td.trim_nb T_in td.htrim_nb_card hfreq0 (fun _ _ _ => by simp)
        (fun i v _ => by
          rw [hdiv0]; have := hHrev_deg i v; omega)
    refine ⟨E_out, fun i => (E_in_r i).image Prod.swap, ho_sub,
      fun i => hswap_sub _ (hi_sub i), ho_disj,
      fun i j h => hswap_disj _ _ (hi_disj i j h), ?_, ho_mem, ?_, ho_deg,
      fun i v hv => by rw [hswap_deg2]; exact hi_deg i v hv, ho_loc,
      fun i y => by rw [hswap_deg1]; exact hi_loc i y⟩
    · intro i j
      have hij : i = j := by ext; omega
      subst hij
      rw [Finset.disjoint_left]
      intro e heO heI
      have he2W : e.2 ∈ T_out i := (ho_mem i e heO).2
      rcases Finset.mem_image.mp heI with ⟨e0, he0, rfl⟩
      have he2Exc : e0.1 ∈ td.exc i :=
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (by
          rw [← td.htrim_nb_def]; exact (hi_mem i e0 he0).1)).1).1
      rcases Finset.mem_biUnion.mp he2W with ⟨j0, _, hj0⟩
      exact (td.hexc_def i e0.1).mp he2Exc j0 (by rw [td.hcl_def]; exact Finset.mem_union_left _ hj0)
    · intro i e he
      rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
      exact hi_mem i e0 he0
  · have hrp2 : 2 ≤ cert.rp := by have := cert.hrp; omega
    by_cases hT1 : td.T ≤ 1
    · -- Case 2: `rp ≥ 2 ∧ T ≤ 1`
      let U_all : Finset V := Finset.univ.biUnion td.trim_nb
      let T_out' : Fin cert.rp → Finset V := fun i => T_out i \ U_all
      have hfreq0 : ∀ i : Fin cert.rp, ∀ v ∈ td.trim_nb i,
          (Finset.univ.filter (fun i' : Fin cert.rp => i'.1 < i.1 ∧ v ∈ td.trim_nb i')).card ≤ 0 := by
        intro i v hv
        have htot := (td.htrim_nb_freq v).trans td.hT_self_le
        simp only [hT1, ↓reduceIte] at htot
        have hsub : insert i (Finset.univ.filter (fun i' : Fin cert.rp => i'.1 < i.1 ∧ v ∈ td.trim_nb i')) ⊆
            Finset.univ.filter (fun i' : Fin cert.rp => v ∈ td.trim_nb i') := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj').2.2⟩
        have hnotmem : i ∉ Finset.univ.filter (fun i' : Fin cert.rp => i'.1 < i.1 ∧ v ∈ td.trim_nb i') := by
          simp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_not_mem hnotmem] at hle
        omega
      have hB_eq : td.B_max = cert.L * cert.L := by simp [td.hB_max_def, hT1]
      have hrpL2_le : cert.rp * (cert.L * cert.L) ≤ cert.s_half := by
        have hlb := cert.hs_half_lb
        have hnn : 0 ≤ (8 * cert.ε_slice / cert.δ_markov + 6 * cert.ε_slice) * (cert.M_base : ℝ) := by
          have := cert.hε_slice_pos; have := cert.hδ_markov_pos; positivity
        exact_mod_cast (show ((cert.rp * (cert.L * cert.L) : ℕ) : ℝ) ≤ (cert.s_half : ℝ) by linarith)
      have hUall_inter : ∀ i : Fin cert.rp, (T_out i ∩ U_all).card ≤ cert.L * cert.s_half := by
        intro i
        have hsub : T_out i ∩ U_all ⊆
            (sliceTin cert.L P.p (cert.rShift i)).biUnion (fun j =>
              Finset.univ.biUnion (fun i' : Fin cert.rp =>
                td.U (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j) ∩ td.trim_nb i')) := by
          intro v hv
          rcases Finset.mem_inter.mp hv with ⟨hvT, hvU⟩
          rcases Finset.mem_biUnion.mp hvT with ⟨j, hj, hvW⟩
          rcases Finset.mem_biUnion.mp hvU with ⟨i', _, hvtr⟩
          exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _,
            Finset.mem_inter.mpr ⟨td.hW_sub_U i j hvW, hvtr⟩⟩⟩
        calc (T_out i ∩ U_all).card
            ≤ ∑ j ∈ sliceTin cert.L P.p (cert.rShift i),
                (Finset.univ.biUnion (fun i' : Fin cert.rp =>
                  td.U (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j) ∩ td.trim_nb i')).card :=
              (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          _ ≤ ∑ j ∈ sliceTin cert.L P.p (cert.rShift i),
                ∑ i' : Fin cert.rp,
                  (td.U (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j) ∩ td.trim_nb i').card :=
              Finset.sum_le_sum (fun j _ => Finset.card_biUnion_le)
          _ ≤ ∑ _j ∈ sliceTin cert.L P.p (cert.rShift i), cert.s_half := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              have hper : ∀ i' : Fin cert.rp,
                  (td.U (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j) ∩ td.trim_nb i').card ≤
                    td.B_max := by
                intro i'
                set b := cert.wHalf i
                set k := sliceBasePerm (cert.pPerm i) j
                let j' := (sliceBasePerm (cert.pPerm i')).symm k
                have hkj' : sliceBasePerm (cert.pPerm i') j' = k := Equiv.apply_symm_apply _ _
                have hsub' : td.U b k ∩ td.trim_nb i' ⊆
                    td.U b k \ (if cert.wHalf i' = b then td.W i' j' else td.W_opp i' j') := by
                  intro v hv
                  rcases Finset.mem_inter.mp hv with ⟨hvU, hvtr⟩
                  have hvExc : v ∈ td.exc i' :=
                    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (by rwa [← td.htrim_nb_def])).1).1
                  have hvNotCl : v ∉ td.cl i' j' := (td.hexc_def i' v).mp hvExc j'
                  refine Finset.mem_sdiff.mpr ⟨hvU, ?_⟩
                  split_ifs
                  · exact fun h => hvNotCl (by rw [td.hcl_def]; exact Finset.mem_union_left _ h)
                  · exact fun h => hvNotCl (by rw [td.hcl_def]; exact Finset.mem_union_right _ h)
                have hcard' : (td.U b k \ (if cert.wHalf i' = b then td.W i' j' else td.W_opp i' j')).card =
                    td.B_max := by
                  split_ifs with hb
                  · have hsubW : td.W i' j' ⊆ td.U b k := by
                      have := td.hW_sub_U i' j'; rwa [hb, hkj'] at this
                    rw [Finset.card_sdiff hsubW, td.hU_card, td.hW_card]; omega
                  · have hbo : oppHalf (cert.wHalf i') = b := by
                      rcases fin2_eq_or_opp (cert.wHalf i') b with h | h
                      · exact absurd h.symm hb
                      · exact h.symm
                    have hsubO : td.W_opp i' j' ⊆ td.U b k := by
                      have := td.hWopp_sub_U i' j'; rwa [hbo, hkj'] at this
                    rw [Finset.card_sdiff hsubO, td.hU_card, td.hWopp_card]; omega
                exact (Finset.card_le_card hsub').trans_eq hcard'
              calc ∑ i' : Fin cert.rp,
                    (td.U (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j) ∩ td.trim_nb i').card
                  ≤ ∑ _i' : Fin cert.rp, td.B_max := Finset.sum_le_sum (fun i' _ => hper i')
                _ = cert.rp * td.B_max := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
                _ ≤ cert.s_half := by rw [hB_eq]; exact hrpL2_le
          _ = (sliceTin cert.L P.p (cert.rShift i)).card * cert.s_half := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ cert.L * cert.s_half := by
              refine Nat.mul_le_mul_right _ ?_
              calc (sliceTin cert.L P.p (cert.rShift i)).card
                  ≤ (Finset.univ : Finset (Fin cert.L)).card := Finset.card_image_le
                _ = cert.L := by simp
      have h2B_le : 2 * td.B_max ≤ cert.s_half := by
        rw [hB_eq]
        have : 2 * (cert.L * cert.L) ≤ cert.rp * (cert.L * cert.L) :=
          Nat.mul_le_mul_right _ hrp2
        omega
      have hkap100 := kap_ge_100_Dcap hP cert
      have hp5 := p_ge_five hP
      have hN_half_plus : (N_trim * cert.kap) / C_loc + cert.L * cert.s_half ≤
          (cert.L * P.p * (2 * cert.s_half) * cert.kap) / C_loc := by
        have h1 : N_trim * cert.kap + cert.L * cert.s_half * C_loc ≤
            cert.L * P.p * (2 * cert.s_half) * cert.kap := by
          have hA : N_trim * cert.kap ≤ cert.L * P.p * cert.s_half * cert.kap := by
            dsimp only [N_trim]
            have : cert.L * P.p * (2 * td.B_max) ≤ cert.L * P.p * cert.s_half :=
              Nat.mul_le_mul_left _ h2B_le
            exact Nat.mul_le_mul_right cert.kap this
          have hB : cert.L * cert.s_half * C_loc ≤ cert.L * P.p * cert.s_half * cert.kap := by
            have hC : C_loc ≤ cert.kap := by dsimp only [C_loc]; omega
            calc cert.L * cert.s_half * C_loc
                ≤ cert.L * cert.s_half * cert.kap := Nat.mul_le_mul_left _ hC
              _ = cert.L * 1 * cert.s_half * cert.kap := by ring
              _ ≤ cert.L * P.p * cert.s_half * cert.kap := by
                  have : cert.L * 1 ≤ cert.L * P.p := Nat.mul_le_mul_left _ (by omega)
                  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
          have hCeq : cert.L * P.p * (2 * cert.s_half) * cert.kap =
              cert.L * P.p * cert.s_half * cert.kap + cert.L * P.p * cert.s_half * cert.kap := by ring
          omega
        calc (N_trim * cert.kap) / C_loc + cert.L * cert.s_half
            = (N_trim * cert.kap + cert.L * cert.s_half * C_loc) / C_loc := by
              rw [Nat.add_mul_div_right _ _ hCloc]
          _ ≤ (cert.L * P.p * (2 * cert.s_half) * cert.kap) / C_loc := Nat.div_le_div_right h1
      let C_glob := cert.rp * N_trim * cert.kap + 1
      have hdiv0 : (cert.rp * N_trim * cert.kap) / C_glob = 0 :=
        Nat.div_eq_of_lt (Nat.lt_succ_self _)
      obtain ⟨E_out, ho_sub, _, ho_disj, ho_mem, ho_deg, ho_loc, _⟩ :=
        greedy_assign_edges (T_prev := 0) (D_used0 := 0) hCloc (Nat.succ_pos _)
          cert.H_trim ∅ td.trim_nb T_out' td.htrim_nb_card hfreq0 (fun _ _ _ => by simp)
          (fun i v _ => by
            rw [hdiv0]
            have h1 := out_deg_into_layer_ge cert.H_trim v (T_out i) (T_out' i)
              (cert.d_trim - cert.L * cert.s_half) (cert.L * cert.s_half) (hTout_deg i v) (by
                have heq : T_out i \ T_out' i = T_out i ∩ U_all := by
                  ext x; simp [T_out']
                rw [heq]; exact hUall_inter i)
            dsimp only [N_trim] at hN_half_plus
            omega)
      obtain ⟨E_in_r, hi_sub, _, hi_disj, hi_mem, hi_deg, hi_loc, _⟩ :=
        greedy_assign_edges (T_prev := 0) (D_used0 := 0) hCloc (Nat.succ_pos _)
          H_rev ∅ td.trim_nb T_in td.htrim_nb_card hfreq0 (fun _ _ _ => by simp)
          (fun i v _ => by
            rw [hdiv0]
            have hNdiv : (cert.L * P.p * (2 * td.B_max) * cert.kap) / C_loc ≤
                (cert.L * P.p * (2 * cert.s_half) * cert.kap) / C_loc :=
              Nat.div_le_div_right (Nat.mul_le_mul_right cert.kap hN_le_full)
            have := hHrev_deg i v; omega)
      refine ⟨E_out, fun i => (E_in_r i).image Prod.swap, ho_sub,
        fun i => hswap_sub _ (hi_sub i), ho_disj,
        fun i j h => hswap_disj _ _ (hi_disj i j h), ?_,
        fun i e he => ⟨(ho_mem i e he).1, Finset.sdiff_subset (ho_mem i e he).2⟩,
        fun i e he => by rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩; exact hi_mem i e0 he0,
        ho_deg, fun i v hv => by rw [hswap_deg2]; exact hi_deg i v hv, ho_loc,
        fun i y => by rw [hswap_deg1]; exact hi_loc i y⟩
      intro i j
      rw [Finset.disjoint_left]
      intro e heO heI
      have he2NotU : e.2 ∉ U_all := (Finset.mem_sdiff.mp (ho_mem i e heO).2).2
      rcases Finset.mem_image.mp heI with ⟨e0, he0, rfl⟩
      exact he2NotU (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, (hi_mem j e0 he0).1⟩)
    · -- Case 3: `rp ≥ 2 ∧ T ≥ 2`
      have hT2 : 2 ≤ td.T := by omega
      have hB_eq : td.B_max = Nat.floor (4 * cert.ε_slice * (cert.M_base : ℝ)) + cert.L * cert.L := by
        simp [td.hB_max_def, hT1]
      have hT_le_real : (td.T : ℝ) ≤ cert.δ_markov * (cert.rp : ℝ) := by
        rw [td.hT_def]; exact Nat.floor_le (by have := cert.hδ_markov_pos; positivity)
      have hT_lt_real : cert.δ_markov * (cert.rp : ℝ) < (td.T : ℝ) + 1 := by
        rw [td.hT_def]; exact Nat.lt_floor_add_one _
      have hrpL2_le : cert.rp * (cert.L * cert.L) ≤ cert.s_half := by
        have hlb := cert.hs_half_lb
        have hnn : 0 ≤ (8 * cert.ε_slice / cert.δ_markov + 6 * cert.ε_slice) * (cert.M_base : ℝ) := by
          have := cert.hε_slice_pos; have := cert.hδ_markov_pos; positivity
        exact_mod_cast (show ((cert.rp * (cert.L * cert.L) : ℕ) : ℝ) ≤ (cert.s_half : ℝ) by linarith only [hlb, hnn])
      have h2B_le : 2 * td.B_max ≤ cert.s_half := by
        rw [hB_eq]
        have hfl : (Nat.floor (4 * cert.ε_slice * (cert.M_base : ℝ)) : ℝ) ≤
            4 * cert.ε_slice * (cert.M_base : ℝ) :=
          Nat.floor_le (by have := cert.hε_slice_pos; positivity)
        have h2L2 : 2 * ((cert.L : ℝ) * (cert.L : ℝ)) ≤ ((cert.rp * (cert.L * cert.L) : ℕ) : ℝ) := by
          have h : ((2 * (cert.L * cert.L) : ℕ) : ℝ) ≤ ((cert.rp * (cert.L * cert.L) : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_right (cert.L * cert.L) hrp2
          simpa [Nat.cast_mul] using h
        have hlb := cert.hs_half_lb
        have hε := cert.hε_slice_pos; have hδ := cert.hδ_markov_pos; have hδ1 := cert.hδ_markov_le1
        have hdiv : 8 * cert.ε_slice ≤ 8 * cert.ε_slice / cert.δ_markov := by
          rw [le_div_iff₀ hδ]; nlinarith only [hε, hδ, hδ1]
        have hdivM : 8 * cert.ε_slice * (cert.M_base : ℝ) ≤
            (8 * cert.ε_slice / cert.δ_markov) * (cert.M_base : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
        have h6M : 0 ≤ 6 * cert.ε_slice * (cert.M_base : ℝ) := by positivity
        have hR : ((2 * (Nat.floor (4 * cert.ε_slice * (cert.M_base : ℝ)) + cert.L * cert.L) : ℕ) : ℝ) ≤
            (cert.s_half : ℝ) := by
          push_cast; linarith only [hfl, h2L2, hlb, hdivM, h6M]
        exact_mod_cast hR
      have hpad_div_le : (cert.rp * td.B_max) / ((cert.M_base - 2 * cert.s_half) / 2) ≤ td.T / 100 := by
        have hm2 := m_div_2_ge_M_div_4 hP cert
        have h4000 := s_half_le_M_div_4000 hP cert
        have heps_d := eps_slice_le_delta_div_8000 hP cert
        have hfl : (Nat.floor (4 * cert.ε_slice * (cert.M_base : ℝ)) : ℝ) ≤
            4 * cert.ε_slice * (cert.M_base : ℝ) :=
          Nat.floor_le (by have := cert.hε_slice_pos; positivity)
        have hM_ge16 : 16 ≤ cert.M_base := by have := cert.hm_pos; omega
        have hM4_pos : (0 : ℝ) < ((cert.M_base / 4 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < cert.M_base / 4 by omega)
        have hM_le_4q : (cert.M_base : ℝ) ≤ 4 * ((cert.M_base / 4 : ℕ) : ℝ) + 3 := by
          exact_mod_cast (show cert.M_base ≤ 4 * (cert.M_base / 4) + 3 by omega)
        have hM_le_5q : (cert.M_base : ℝ) ≤ 5 * ((cert.M_base / 4 : ℕ) : ℝ) := by
          have h4q : (4 : ℝ) ≤ ((cert.M_base / 4 : ℕ) : ℝ) := by
            exact_mod_cast (show 4 ≤ cert.M_base / 4 by omega)
          linarith only [hM_le_4q, h4q]
        have hprodR : ((cert.rp * td.B_max : ℕ) : ℝ) ≤
            (cert.δ_markov * (cert.rp : ℝ) / 8000 + 1 / 4000) * (cert.M_base : ℝ) := by
          rw [hB_eq]; push_cast
          have hA : (Nat.floor (4 * cert.ε_slice * (cert.M_base : ℝ)) : ℝ) ≤
              (cert.δ_markov / 8000) * (cert.M_base : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_right heps_d (Nat.cast_nonneg (α := ℝ) cert.M_base)
            linarith only [hfl, hmul]
          have h1 : (cert.rp : ℝ) * (Nat.floor (4 * cert.ε_slice * (cert.M_base : ℝ)) : ℝ) ≤
              (cert.δ_markov * (cert.rp : ℝ) / 8000) * (cert.M_base : ℝ) :=
            (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) cert.rp)).trans_eq (by ring)
          have h2 : (cert.rp : ℝ) * ((cert.L : ℝ) * (cert.L : ℝ)) ≤ (1 / 4000) * (cert.M_base : ℝ) := by
            have hA' : ((cert.rp * (cert.L * cert.L) : ℕ) : ℝ) ≤ (cert.s_half : ℝ) := by
              exact_mod_cast hrpL2_le
            have hB' : ((4000 * cert.s_half : ℕ) : ℝ) ≤ (cert.M_base : ℝ) := by exact_mod_cast h4000
            push_cast at hA' hB'; linarith only [hA', hB']
          rw [mul_add]
          exact (add_le_add h1 h2).trans_eq (by ring)
        have hnum_lt : ((cert.rp * td.B_max : ℕ) : ℝ) <
            ((td.T / 100 + 1 : ℕ) : ℝ) * (((cert.M_base - 2 * cert.s_half) / 2 : ℕ) : ℝ) := by
          have hT100 : (td.T : ℝ) / 100 < ((td.T / 100 + 1 : ℕ) : ℝ) := by
            have hN : td.T < 100 * (td.T / 100 + 1) := by omega
            have hR : (td.T : ℝ) < 100 * ((td.T / 100 + 1 : ℕ) : ℝ) := by exact_mod_cast hN
            linarith only [hR]
          have hq_le : ((cert.M_base / 4 : ℕ) : ℝ) ≤ (((cert.M_base - 2 * cert.s_half) / 2 : ℕ) : ℝ) := by
            exact_mod_cast hm2
          have hcoeff : 5 * (cert.δ_markov * (cert.rp : ℝ) / 8000 + 1 / 4000) <
              ((td.T / 100 + 1 : ℕ) : ℝ) := by
            have hTge2 : (2 : ℝ) ≤ (td.T : ℝ) := by exact_mod_cast hT2
            linarith only [hT100, hT_lt_real, hTge2]
          have hnn : 0 ≤ cert.δ_markov * (cert.rp : ℝ) / 8000 + 1 / 4000 := by
            have := cert.hδ_markov_pos; positivity
          have h1 : ((cert.rp * td.B_max : ℕ) : ℝ) ≤
              5 * (cert.δ_markov * (cert.rp : ℝ) / 8000 + 1 / 4000) * ((cert.M_base / 4 : ℕ) : ℝ) :=
            hprodR.trans ((mul_le_mul_of_nonneg_left hM_le_5q hnn).trans_eq (by ring))
          have h2 : 5 * (cert.δ_markov * (cert.rp : ℝ) / 8000 + 1 / 4000) * ((cert.M_base / 4 : ℕ) : ℝ) <
              ((td.T / 100 + 1 : ℕ) : ℝ) * ((cert.M_base / 4 : ℕ) : ℝ) :=
            mul_lt_mul_of_pos_right hcoeff hM4_pos
          have h3 : ((td.T / 100 + 1 : ℕ) : ℝ) * ((cert.M_base / 4 : ℕ) : ℝ) ≤
              ((td.T / 100 + 1 : ℕ) : ℝ) * (((cert.M_base - 2 * cert.s_half) / 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hq_le (Nat.cast_nonneg _)
          exact (h1.trans_lt h2).trans_le h3
        have hnum_ltN : cert.rp * td.B_max < (td.T / 100 + 1) * ((cert.M_base - 2 * cert.s_half) / 2) := by
          exact_mod_cast hnum_lt
        have hlt_div : (cert.rp * td.B_max) / ((cert.M_base - 2 * cert.s_half) / 2) < td.T / 100 + 1 :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm ((cert.M_base - 2 * cert.s_half) / 2)]; exact hnum_ltN)
        omega
      have hhalf_le : Nat.floor ((cert.δ_markov / 2) * (cert.rp : ℝ)) ≤ td.T / 2 := by
        have h1 : (2 * Nat.floor ((cert.δ_markov / 2) * (cert.rp : ℝ)) : ℝ) ≤
            cert.δ_markov * (cert.rp : ℝ) := by
          have hfl := Nat.floor_le (a := (cert.δ_markov / 2) * (cert.rp : ℝ))
            (by have := cert.hδ_markov_pos; positivity)
          linarith only [hfl]
        have h2 : 2 * Nat.floor ((cert.δ_markov / 2) * (cert.rp : ℝ)) ≤ td.T := by
          rw [td.hT_def]; exact Nat.le_floor (by push_cast; linarith only [h1])
        omega
      have hTself_bound : td.T_self ≤ td.T / 2 + td.T / 100 + 1 := by
        have h := td.hT_self_le
        simp only [hT1, ↓reduceIte] at h
        omega
      have hTself_le_T : td.T_self ≤ td.T := by omega
      let T_prev : ℕ := td.T_self - 1
      have h6_rem : td.T + 1 ≤ 6 * (td.T - T_prev) := by dsimp only [T_prev]; omega
      let C_glob_out : ℕ := (td.T - T_prev) * cert.kap
      have hCglob_pos : 0 < C_glob_out := Nat.mul_pos (by dsimp only [T_prev]; omega) cert.hkap
      have hfreq_prev : ∀ i : Fin cert.rp, ∀ v ∈ td.trim_nb i,
          (Finset.univ.filter (fun i' : Fin cert.rp => i'.1 < i.1 ∧ v ∈ td.trim_nb i')).card ≤ T_prev := by
        intro i v hv
        have htot := td.htrim_nb_freq v
        have hsub : insert i (Finset.univ.filter (fun i' : Fin cert.rp => i'.1 < i.1 ∧ v ∈ td.trim_nb i')) ⊆
            Finset.univ.filter (fun i' : Fin cert.rp => v ∈ td.trim_nb i') := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj').2.2⟩
        have hnotmem : i ∉ Finset.univ.filter (fun i' : Fin cert.rp => i'.1 < i.1 ∧ v ∈ td.trim_nb i') := by
          simp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_not_mem hnotmem] at hle
        omega
      have hTprev_plus : T_prev * cert.kap + C_glob_out ≤ td.T * cert.kap := by
        dsimp only [T_prev, C_glob_out]
        have hsum : (td.T_self - 1) * cert.kap + (td.T - (td.T_self - 1)) * cert.kap =
            (td.T_self - 1 + (td.T - (td.T_self - 1))) * cert.kap := by ring
        rw [hsum]
        exact Nat.mul_le_mul_right cert.kap (by omega)
      have hglob_div_le : (cert.rp * N_trim * cert.kap) / C_glob_out ≤ 12 * (cert.L * P.p * cert.s_half) := by
        have h6C : cert.δ_markov * (cert.rp : ℝ) * (cert.kap : ℝ) ≤ 6 * (C_glob_out : ℝ) := by
          have h6R : ((td.T + 1 : ℕ) : ℝ) ≤ 6 * ((td.T - T_prev : ℕ) : ℝ) := by
            exact_mod_cast h6_rem
          have hkapR : (0 : ℝ) ≤ (cert.kap : ℝ) := Nat.cast_nonneg _
          have hmul := mul_le_mul_of_nonneg_right (hT_lt_real.le.trans (by push_cast at h6R; exact h6R)) hkapR
          dsimp only [C_glob_out]; push_cast; linarith only [hmul]
        have hB_div : (td.B_max : ℝ) ≤ cert.δ_markov * (cert.s_half : ℝ) := by
          rw [hB_eq]; push_cast
          have hfl : (Nat.floor (4 * cert.ε_slice * (cert.M_base : ℝ)) : ℝ) ≤
              4 * cert.ε_slice * (cert.M_base : ℝ) :=
            Nat.floor_le (by have := cert.hε_slice_pos; positivity)
          have hlb := cert.hs_half_lb
          have hδ := cert.hδ_markov_pos; have hε := cert.hε_slice_pos
          have h8eq : cert.δ_markov * ((8 * cert.ε_slice / cert.δ_markov) * (cert.M_base : ℝ)) =
              8 * cert.ε_slice * (cert.M_base : ℝ) := by field_simp [hδ.ne']
          have hL2 : ((cert.L : ℝ) * (cert.L : ℝ)) ≤
              cert.δ_markov * ((cert.rp * (cert.L * cert.L) : ℕ) : ℝ) := by
            push_cast
            have h2T : (2 : ℝ) ≤ (td.T : ℝ) := by exact_mod_cast hT2
            have h2le : (1 : ℝ) ≤ cert.δ_markov * (cert.rp : ℝ) := by linarith only [h2T, hT_le_real]
            have hL2nn : (0 : ℝ) ≤ (cert.L : ℝ) * (cert.L : ℝ) := by positivity
            exact (by linarith only [hL2nn] : (cert.L : ℝ) * (cert.L : ℝ) ≤ 1 * ((cert.L : ℝ) * (cert.L : ℝ))).trans
              ((mul_le_mul_of_nonneg_right h2le hL2nn).trans_eq (by ring))
          have h4M_le_8M : 4 * cert.ε_slice * (cert.M_base : ℝ) ≤
              cert.δ_markov * ((8 * cert.ε_slice / cert.δ_markov) * (cert.M_base : ℝ)) := by
            rw [h8eq]
            have hMnn : (0 : ℝ) ≤ cert.ε_slice * (cert.M_base : ℝ) := by positivity
            linarith only [hMnn]
          have h1 : (Nat.floor (4 * cert.ε_slice * (cert.M_base : ℝ)) : ℝ) + ((cert.L : ℝ) * (cert.L : ℝ)) ≤
              cert.δ_markov * ((8 * cert.ε_slice / cert.δ_markov) * (cert.M_base : ℝ) +
                ((cert.rp * (cert.L * cert.L) : ℕ) : ℝ)) := by
            rw [mul_add]; linarith only [hfl, h4M_le_8M, hL2]
          have h2 : (8 * cert.ε_slice / cert.δ_markov) * (cert.M_base : ℝ) +
              ((cert.rp * (cert.L * cert.L) : ℕ) : ℝ) ≤ (cert.s_half : ℝ) := by
            have h6nn : 0 ≤ 6 * cert.ε_slice * (cert.M_base : ℝ) := by positivity
            linarith only [hlb, h6nn]
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hδ.le)
        have hnum_le : ((cert.rp * N_trim * cert.kap : ℕ) : ℝ) ≤
            ((12 * (cert.L * P.p * cert.s_half) : ℕ) : ℝ) * (C_glob_out : ℝ) := by
          dsimp only [N_trim]; push_cast
          have h1 : (cert.rp : ℝ) * ((cert.L : ℝ) * (P.p : ℝ) * (2 * (td.B_max : ℝ))) * (cert.kap : ℝ) ≤
              2 * ((cert.L : ℝ) * (P.p : ℝ) * (cert.s_half : ℝ)) *
                (cert.δ_markov * (cert.rp : ℝ) * (cert.kap : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_left hB_div
              (show (0 : ℝ) ≤ 2 * (cert.L : ℝ) * (P.p : ℝ) * (cert.rp : ℝ) * (cert.kap : ℝ) by positivity)
            exact (by ring : (cert.rp : ℝ) * ((cert.L : ℝ) * (P.p : ℝ) * (2 * (td.B_max : ℝ))) * (cert.kap : ℝ) =
              2 * (cert.L : ℝ) * (P.p : ℝ) * (cert.rp : ℝ) * (cert.kap : ℝ) * (td.B_max : ℝ)) ▸
              hmul.trans_eq (by ring)
          have h2 : 2 * ((cert.L : ℝ) * (P.p : ℝ) * (cert.s_half : ℝ)) *
              (cert.δ_markov * (cert.rp : ℝ) * (cert.kap : ℝ)) ≤
              2 * ((cert.L : ℝ) * (P.p : ℝ) * (cert.s_half : ℝ)) * (6 * (C_glob_out : ℝ)) :=
            mul_le_mul_of_nonneg_left h6C (by positivity)
          exact (h1.trans h2).trans_eq (by ring)
        have hnum_leN : cert.rp * N_trim * cert.kap ≤ 12 * (cert.L * P.p * cert.s_half) * C_glob_out := by
          exact_mod_cast hnum_le
        exact Nat.div_le_of_le_mul (by rw [mul_comm C_glob_out]; exact hnum_leN)
      have hdiv_sum : (N_trim * cert.kap) / C_loc + (cert.rp * N_trim * cert.kap) / C_glob_out ≤
          (cert.L * P.p * (2 * cert.s_half) * cert.kap) / C_loc := by
        have hkap100 := kap_ge_100_Dcap hP cert
        have hA : N_trim * cert.kap ≤ cert.L * P.p * cert.s_half * cert.kap := by
          dsimp only [N_trim]
          exact Nat.mul_le_mul_right cert.kap (Nat.mul_le_mul_left _ h2B_le)
        have hB : 12 * (cert.L * P.p * cert.s_half) * C_loc ≤ cert.L * P.p * cert.s_half * cert.kap := by
          have h12C : 12 * C_loc ≤ cert.kap := by dsimp only [C_loc]; omega
          calc 12 * (cert.L * P.p * cert.s_half) * C_loc
              = cert.L * P.p * cert.s_half * (12 * C_loc) := by ring
            _ ≤ cert.L * P.p * cert.s_half * cert.kap := Nat.mul_le_mul_left _ h12C
        have hCeq : cert.L * P.p * (2 * cert.s_half) * cert.kap =
            cert.L * P.p * cert.s_half * cert.kap + cert.L * P.p * cert.s_half * cert.kap := by ring
        calc (N_trim * cert.kap) / C_loc + (cert.rp * N_trim * cert.kap) / C_glob_out
            ≤ (N_trim * cert.kap) / C_loc + 12 * (cert.L * P.p * cert.s_half) :=
              Nat.add_le_add_left hglob_div_le _
          _ = (N_trim * cert.kap + 12 * (cert.L * P.p * cert.s_half) * C_loc) / C_loc := by
              rw [Nat.add_mul_div_right _ _ hCloc]
          _ ≤ (cert.L * P.p * (2 * cert.s_half) * cert.kap) / C_loc :=
              Nat.div_le_div_right (by omega)
      -- Pass 1: `E_out`
      obtain ⟨E_out, ho_sub, _, ho_disj, ho_mem, ho_deg, ho_loc, ho_glob⟩ :=
        greedy_assign_edges (kap := cert.kap) (T_prev := T_prev) (D_used0 := 0) hCloc hCglob_pos
          cert.H_trim ∅ td.trim_nb T_out td.htrim_nb_card hfreq_prev (fun _ _ _ => by simp)
          (fun i v _ => by
            have hTprev_le : T_prev ≤ td.T := by dsimp only [T_prev]; omega
            have hTprev_mul : T_prev * cert.kap ≤ td.T * cert.kap := Nat.mul_le_mul_right _ hTprev_le
            dsimp only [N_trim] at hdiv_sum
            have := hTout_deg i v; omega)
      -- Pass 2: `E_in_r` avoiding `(⋃ E_out).image Prod.swap`
      let used0_in : Finset (V × V) := (Finset.univ.biUnion E_out).image Prod.swap
      let C_glob_in := cert.rp * N_trim * cert.kap + 1
      have hdiv0_in : (cert.rp * N_trim * cert.kap) / C_glob_in = 0 :=
        Nat.div_eq_of_lt (Nat.lt_succ_self _)
      obtain ⟨E_in_r, hi_sub, hi_used0, hi_disj, hi_mem, hi_deg, hi_loc, _⟩ :=
        greedy_assign_edges (kap := cert.kap) (T_prev := T_prev) (D_used0 := C_glob_out) hCloc (Nat.succ_pos _)
          H_rev used0_in td.trim_nb T_in td.htrim_nb_card hfreq_prev
          (fun _ v _ => by
            rw [hswap_deg1]; exact ho_glob v)
          (fun i v _ => by
            rw [hdiv0_in]
            have hNdiv : (cert.L * P.p * (2 * td.B_max) * cert.kap) / C_loc ≤
                (cert.L * P.p * (2 * cert.s_half) * cert.kap) / C_loc :=
              Nat.div_le_div_right (Nat.mul_le_mul_right cert.kap hN_le_full)
            have := hHrev_deg i v; omega)
      refine ⟨E_out, fun i => (E_in_r i).image Prod.swap, ho_sub,
        fun i => hswap_sub _ (hi_sub i), ho_disj,
        fun i j h => hswap_disj _ _ (hi_disj i j h), ?_, ho_mem,
        fun i e he => by rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩; exact hi_mem i e0 he0,
        ho_deg, fun i v hv => by rw [hswap_deg2]; exact hi_deg i v hv, ho_loc,
        fun i y => by rw [hswap_deg1]; exact hi_loc i y⟩
      intro i j
      rw [Finset.disjoint_left]
      intro e heO heI
      rcases Finset.mem_image.mp heI with ⟨e0, he0, rfl⟩
      have he0_used : e0 ∈ used0_in :=
        Finset.mem_image.mpr ⟨e0.swap, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, heO⟩,
          Prod.swap_swap e0⟩
      exact Finset.disjoint_left.mp (hi_used0 j) he0 he0_used

end Helpers

/-- Main theorem for `V3_BAL_PREP_PART_V2_TRIM`. -/
theorem reg_trim_local_v3_v2 : RegTrimLocalV3V2Statement := by
  intro α τ ν η P hP m_min V _ _ D r _hDloop cert
  classical
  obtain ⟨td⟩ := build_trim_data hP cert
  obtain ⟨E_out, E_in, ho_sub, hi_sub, ho_disj, hi_disj, hoi_disj,
    ho_mem, hi_mem, ho_deg, hi_deg, ho_loc, hi_loc⟩ := build_trim_edges hP cert td
  let m : ℕ := cert.M_base - 2 * cert.s_half
  let base_out : Fin (cert.L * P.p) → Finset V := fun k => td.U 0 k ∪ td.U 1 k
  let H2' : Finset (V × V) := cert.H2.filter (fun e => e.1 ∉ td.exc0 ∧ e.2 ∉ td.exc0)
  let D_rem_out : Finset (V × V) := D.filter (fun e => e.1 ∈ td.exc0 ∧ e.2 ∉ td.exc0)
  let D_rem_in : Finset (V × V) := D.filter (fun e => e.1 ∉ td.exc0 ∧ e.2 ∈ td.exc0)
  let Hlocal : Fin cert.rp → Finset (V × V) := fun i =>
    td.Hbridge_slice i ∪ (E_out i ∪ E_in i)
  have hbase_out_sub : ∀ k, base_out k ⊆ cert.base k := fun k =>
    Finset.union_subset ((td.hU_sub 0 k).trans (cert.hbaseW_sub 0 k))
      ((td.hU_sub 1 k).trans (cert.hbaseW_sub 1 k))
  have hbase_out_disj_exc0 : ∀ k, Disjoint td.exc0 (base_out k) := fun k =>
    Finset.disjoint_union_right.mpr ⟨td.hexc0_disj_U 0 k, td.hexc0_disj_U 1 k⟩
  have hHlocal_not_exc0 : ∀ i, ∀ a ∈ Hlocal i, a.1 ∉ td.exc0 ∧ a.2 ∉ td.exc0 := by
    intro i a ha
    rcases Finset.mem_union.mp ha with hbr | htr
    · exact td.hHbr_not_exc0 i a hbr
    · rcases Finset.mem_union.mp htr with ho | hi
      · rcases ho_mem i a ho with ⟨h1, h2⟩
        rw [td.htrim_nb_def] at h1
        have h1' : a.1 ∉ td.exc0 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2
        rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hj⟩
        exact ⟨h1', fun h => Finset.disjoint_left.mp (td.hexc0_disj_U _ _) h (td.hW_sub_U i j hj)⟩
      · rcases hi_mem i a hi with ⟨h2, h1⟩
        rw [td.htrim_nb_def] at h2
        have h2' : a.2 ∉ td.exc0 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
        rcases Finset.mem_biUnion.mp h1 with ⟨j, _, hj⟩
        exact ⟨fun h => Finset.disjoint_left.mp (td.hexc0_disj_U _ _) h (td.hW_sub_U i j hj), h2'⟩
  let slices : Fin cert.rp →
      RegPartTrimSliceV3V2 V D cert.L P base_out td.U td.exc0 cert.R0 cert.kap m cert.D_cap := fun i =>
    { pPerm := cert.pPerm i
      rShift := cert.rShift i
      wHalf := cert.wHalf i
      cl := td.cl i
      hcl_base := fun j => by
        rw [td.hcl_def]
        refine Finset.union_subset ?_ ?_
        · have hW := td.hW_sub_U i j
          generalize hbi : cert.wHalf i = bi at hW
          fin_cases bi
          · exact hW.trans Finset.subset_union_left
          · exact hW.trans Finset.subset_union_right
        · have hWo := td.hWopp_sub_U i j
          generalize hbi : cert.wHalf i = bi at hWo
          fin_cases bi
          · simp [oppHalf] at hWo; exact hWo.trans Finset.subset_union_right
          · simp [oppHalf] at hWo; exact hWo.trans Finset.subset_union_left
      hcard := td.hcl_card i
      exc := td.exc i
      hcover := td.hexc_def i
      hexc0_sub := td.hexc0_sub i
      hexc_small := td.hexc_small i
      σ0 := cert.σ0 i
      hσ0 := cert.hσ0 i
      G0 := td.G0 i
      hG0sub := (td.hG0_sub_Gfac i).trans (cert.hGfac_sub i)
      hG0Nonred := td.hG0_nonred i
      hG0Sup := td.hG0_sup i
      W := td.W i
      hWsub := fun j => by rw [td.hcl_def]; exact Finset.subset_union_left
      hWbaseW := td.hW_sub_U i
      hWcard := td.hW_card i
      ℓ := td.ℓ
      hℓ := td.hℓ
      c := td.c i
      x := td.x i
      hx_inj := fun t₁ t₂ h => (td.hx_inj_glob i i t₁ t₂ h).2
      hx_exc := td.hx_exc i
      hcov_orb := td.hcov_orb i
      Hlocal := Hlocal i
      hHlocal_sub := Finset.union_subset ((td.hHbr_sub i).trans cert.hHbridge_sub)
        (Finset.union_subset ((ho_sub i).trans cert.hHtrim_sub) ((hi_sub i).trans cert.hHtrim_sub))
      hHlocal_degOut_bridge := fun t => (td.hHbr_degOut i t).trans
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
      hHlocal_degIn_bridge := fun t => (td.hHbr_degIn i t).trans
        (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
      hHlocal_degOut_trim := fun v hv hv0 hvnx => by
        have hvtr : v ∈ td.trim_nb i := by
          rw [td.htrim_nb_def]
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hv, hv0⟩, hvnx⟩
        rw [← ho_deg i v hvtr]
        refine Finset.card_le_card (fun a ha => ?_)
        rcases Finset.mem_filter.mp ha with ⟨haO, ha1⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_union_left _ haO),
          ha1, (ho_mem i a haO).2⟩
      hHlocal_degIn_trim := fun v hv hv0 hvnx => by
        have hvtr : v ∈ td.trim_nb i := by
          rw [td.htrim_nb_def]
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hv, hv0⟩, hvnx⟩
        rw [← hi_deg i v hvtr]
        refine Finset.card_le_card (fun a ha => ?_)
        rcases Finset.mem_filter.mp ha with ⟨haI, ha2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_union_right _ haI),
          ha2, (hi_mem i a haI).2⟩
      hHlocal_maxOut := fun y hy => by
        have hsub : (Hlocal i).filter (fun a => a.1 ∈ td.exc i ∧ a.2 = y) ⊆
            (td.Hbridge_slice i).filter (fun a => a.1 ∈ td.exc i ∧ a.2 = y) ∪
            (E_out i).filter (fun a => a.2 = y) := by
          intro a ha
          rcases Finset.mem_filter.mp ha with ⟨haH, ha1, ha2⟩
          rcases Finset.mem_union.mp haH with hbr | htr
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbr, ha1, ha2⟩)
          · rcases Finset.mem_union.mp htr with ho | hi
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ho, ha2⟩)
            · exfalso
              have ha2tr := (hi_mem i a hi).1
              rw [td.htrim_nb_def] at ha2tr
              exact hy (ha2 ▸ (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha2tr).1).1)
        calc ((Hlocal i).filter (fun a => a.1 ∈ td.exc i ∧ a.2 = y)).card
            ≤ ((td.Hbridge_slice i).filter (fun a => a.1 ∈ td.exc i ∧ a.2 = y)).card +
              ((E_out i).filter (fun a => a.2 = y)).card :=
              (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          _ ≤ cert.D_cap / 4 + cert.D_cap / 4 := Nat.add_le_add (td.hHbr_maxOut i y hy) (ho_loc i y)
          _ ≤ cert.D_cap / 2 := by omega
      hHlocal_maxIn := fun y hy => by
        have hsub : (Hlocal i).filter (fun a => a.2 ∈ td.exc i ∧ a.1 = y) ⊆
            (td.Hbridge_slice i).filter (fun a => a.2 ∈ td.exc i ∧ a.1 = y) ∪
            (E_in i).filter (fun a => a.1 = y) := by
          intro a ha
          rcases Finset.mem_filter.mp ha with ⟨haH, ha2, ha1⟩
          rcases Finset.mem_union.mp haH with hbr | htr
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbr, ha2, ha1⟩)
          · rcases Finset.mem_union.mp htr with ho | hi
            · exfalso
              have ha1tr := (ho_mem i a ho).1
              rw [td.htrim_nb_def] at ha1tr
              exact hy (ha1 ▸ (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha1tr).1).1)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, ha1⟩)
        calc ((Hlocal i).filter (fun a => a.2 ∈ td.exc i ∧ a.1 = y)).card
            ≤ ((td.Hbridge_slice i).filter (fun a => a.2 ∈ td.exc i ∧ a.1 = y)).card +
              ((E_in i).filter (fun a => a.1 = y)).card :=
              (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          _ ≤ cert.D_cap / 4 + cert.D_cap / 4 := Nat.add_le_add (td.hHbr_maxIn i y hy) (hi_loc i y)
          _ ≤ cert.D_cap / 2 := by omega }
  exact ⟨{
    rp := cert.rp
    hrp := cert.hrp
    kap := cert.kap
    hkap := cert.hkap
    m := m
    hm0 := cert.hm_pos
    hm_min := cert.hm_min
    hm_even := Nat.dvd_sub' cert.hM_even ⟨cert.s_half, rfl⟩
    hcount := cert.hcount
    hcountle := cert.hcountle
    hkap_approx := cert.hkap_approx
    hkap_lb := cert.hkap_lb
    hrp_small := cert.hrp_small
    L := cert.L
    hL3 := cert.hL3
    hL_lb := cert.hL_lb
    hk_small := cert.hk_small
    base := base_out
    hbase_disj := fun a b h => (cert.hbase_disj a b h).mono (hbase_out_sub a) (hbase_out_sub b)
    baseW := td.U
    hbaseW_sub := fun b k => by fin_cases b <;> [exact Finset.subset_union_left; exact Finset.subset_union_right]
    hbaseW_disj := fun k => (cert.hbaseW_disj k).mono (td.hU_sub 0 k) (td.hU_sub 1 k)
    exc0 := td.exc0
    R0 := cert.R0
    hR0_loop := cert.hR0_loop
    hR0_deg := cert.hR0_deg
    hR0_exp := cert.hR0_exp
    H2 := H2'
    hH2sub := (Finset.filter_subset _ _).trans cert.hH2sub
    hH2_base := fun e he a b A hA B hB hAc hBc => by
      have hpp : pairPart H2' A B = pairPart cert.H2 A B := by
        ext p
        simp only [pairPart, H2', Finset.mem_filter]
        constructor
        · rintro ⟨⟨hp, _, _⟩, h1, h2⟩; exact ⟨hp, h1, h2⟩
        · rintro ⟨hp, h1, h2⟩
          exact ⟨⟨hp, fun h => Finset.disjoint_left.mp (hbase_out_disj_exc0 _) h (hA h1),
            fun h => Finset.disjoint_left.mp (hbase_out_disj_exc0 _) h (hB h2)⟩, h1, h2⟩
      rw [hpp]
      exact cert.hH2_base e he a b A (hA.trans (hbase_out_sub _)) B (hB.trans (hbase_out_sub _)) hAc hBc
    dMinRem := cert.dMinRem
    D_cap := cert.D_cap
    hD_cap_pos := cert.hD_cap_pos
    hD_cap_le := cert.hD_cap_le
    slices := slices
    hdisjG0 := fun i j h => (cert.hGfac_disj i j h).mono (td.hG0_sub_Gfac i) (td.hG0_sub_Gfac j)
    hdisjG0H2 := fun i => (cert.hGfac_disj_H2 i).mono (td.hG0_sub_Gfac i) (Finset.filter_subset _ _)
    hdisjHlocal := fun i j h => by
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨td.hHbr_disj i j h,
        Finset.disjoint_union_right.mpr
          ⟨cert.hHbridge_disj_Htrim.mono (td.hHbr_sub i) (ho_sub j),
           cert.hHbridge_disj_Htrim.mono (td.hHbr_sub i) (hi_sub j)⟩⟩,
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
          ⟨cert.hHbridge_disj_Htrim.symm.mono (ho_sub i) (td.hHbr_sub j),
           Finset.disjoint_union_right.mpr ⟨ho_disj i j h, hoi_disj i j⟩⟩,
          Finset.disjoint_union_right.mpr
          ⟨cert.hHbridge_disj_Htrim.symm.mono (hi_sub i) (td.hHbr_sub j),
           Finset.disjoint_union_right.mpr ⟨(hoi_disj j i).symm, hi_disj i j h⟩⟩⟩⟩
    hdisjHlocalG0 := fun i j => Finset.disjoint_union_right.mpr
      ⟨(cert.hGfac_disj_Hbridge i).mono (td.hG0_sub_Gfac i) (td.hHbr_sub j),
       Finset.disjoint_union_right.mpr
         ⟨(cert.hGfac_disj_Htrim i).mono (td.hG0_sub_Gfac i) (ho_sub j),
          (cert.hGfac_disj_Htrim i).mono (td.hG0_sub_Gfac i) (hi_sub j)⟩⟩
    hdisjHlocalH2 := fun i => Finset.disjoint_union_left.mpr
      ⟨cert.hH2_disj_Hbridge.symm.mono (td.hHbr_sub i) (Finset.filter_subset _ _),
       Finset.disjoint_union_left.mpr
         ⟨cert.hH2_disj_Htrim.symm.mono (ho_sub i) (Finset.filter_subset _ _),
          cert.hH2_disj_Htrim.symm.mono (hi_sub i) (Finset.filter_subset _ _)⟩⟩
    D_rem_out := D_rem_out
    D_rem_in := D_rem_in
    hD_rem_out_sub := Finset.filter_subset _ _
    hD_rem_in_sub := Finset.filter_subset _ _
    hD_rem_disj := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    hD_rem_out_disjG0 := fun i => Finset.disjoint_left.mpr (fun e hG hR =>
      (td.hG0_disj_exc0 i e hG).1 (Finset.mem_filter.mp hR).2.1)
    hD_rem_in_disjG0 := fun i => Finset.disjoint_left.mpr (fun e hG hR =>
      (td.hG0_disj_exc0 i e hG).2 (Finset.mem_filter.mp hR).2.2)
    hD_rem_out_disjH2 := Finset.disjoint_left.mpr (fun e hR hH =>
      (Finset.mem_filter.mp hH).2.1 (Finset.mem_filter.mp hR).2.1)
    hD_rem_in_disjH2 := Finset.disjoint_left.mpr (fun e hR hH =>
      (Finset.mem_filter.mp hH).2.2 (Finset.mem_filter.mp hR).2.2)
    hD_rem_out_disjHlocal := fun i => Finset.disjoint_left.mpr (fun e hL hR =>
      (hHlocal_not_exc0 i e hL).1 (Finset.mem_filter.mp hR).2.1)
    hD_rem_in_disjHlocal := fun i => Finset.disjoint_left.mpr (fun e hL hR =>
      (hHlocal_not_exc0 i e hL).2 (Finset.mem_filter.mp hR).2.2)
    hcnt_out_le := cert.hcnt_out_le
    hcnt_in_le := cert.hcnt_in_le
    hexc0_cap_out := fun i => (Nat.mul_le_mul_left 8 td.hexc0_card).trans (cert.hexc0_cap_out_base i)
    hexc0_cap_in := fun i => (Nat.mul_le_mul_left 8 td.hexc0_card).trans (cert.hexc0_cap_in_base i)
    hD_rem_out_slice := fun i v hv0 _ => by
      have h1 := out_deg_into_layer_ge D v
        (Finset.univ.biUnion (fun c : Fin cert.L =>
          cert.baseW (cert.wHalf i) (finProdFinEquiv (c, cert.pPerm i (finRotate P.p (cert.rShift i))))))
        ((sliceTin cert.L P.p (cert.rShift i)).biUnion (td.W i)) cert.d_full (cert.L * cert.s_half)
        (by
          have h := cert.hD_full_out v (cert.pPerm i (finRotate P.p (cert.rShift i))) (cert.wHalf i)
          convert h using 2; ext e; simp)
        (layer_diff_card_le cert td i (finRotate P.p (cert.rShift i)))
      have heq : D_rem_out.filter (fun e => e.1 = v ∧
          e.2 ∈ (sliceTin cert.L P.p (cert.rShift i)).biUnion (td.W i)) =
          D.filter (fun e => e.1 = v ∧
          e.2 ∈ (sliceTin cert.L P.p (cert.rShift i)).biUnion (td.W i)) := by
        ext e; simp only [D_rem_out, Finset.mem_filter]
        constructor
        · rintro ⟨⟨heD, _, _⟩, h1, h2⟩; exact ⟨heD, h1, h2⟩
        · rintro ⟨heD, rfl, h2⟩
          rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hj⟩
          exact ⟨⟨heD, hv0, fun h => Finset.disjoint_left.mp (td.hexc0_disj_U _ _) h
            (td.hW_sub_U i j hj)⟩, rfl, h2⟩
      rw [heq]
      have := cert.hdMinRem_le; omega
    hD_rem_in_slice := fun i v hv0 _ => by
      have h1 := in_deg_from_layer_ge D v
        (Finset.univ.biUnion (fun c : Fin cert.L =>
          cert.baseW (cert.wHalf i) (finProdFinEquiv (c, cert.pPerm i (cert.rShift i)))))
        ((sliceTout cert.L P.p (cert.rShift i)).biUnion (td.W i)) cert.d_full (cert.L * cert.s_half)
        (by
          have h := cert.hD_full_in v (cert.pPerm i (cert.rShift i)) (cert.wHalf i)
          convert h using 2; ext e; simp)
        (layer_diff_card_le cert td i (cert.rShift i))
      have heq : D_rem_in.filter (fun e => e.2 = v ∧
          e.1 ∈ (sliceTout cert.L P.p (cert.rShift i)).biUnion (td.W i)) =
          D.filter (fun e => e.2 = v ∧
          e.1 ∈ (sliceTout cert.L P.p (cert.rShift i)).biUnion (td.W i)) := by
        ext e; simp only [D_rem_in, Finset.mem_filter]
        constructor
        · rintro ⟨⟨heD, _, _⟩, he2, he1⟩; exact ⟨heD, he2, he1⟩
        · rintro ⟨heD, rfl, he1⟩
          rcases Finset.mem_biUnion.mp he1 with ⟨j, _, hj⟩
          exact ⟨⟨heD, fun h => Finset.disjoint_left.mp (td.hexc0_disj_U _ _) h
            (td.hW_sub_U i j hj), hv0⟩, rfl, he1⟩
      rw [heq]
      have := cert.hdMinRem_le; omega
    hchernoff_kap := cert.hchernoff_kap
    hchernoff_cap := cert.hchernoff_cap
  }⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.Main
