import ErdosFaberLovasz.Specs.Thm39DirKoV3Bal
import ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepSplitV2
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.Asm.RStar
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PoolV2.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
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
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.Asm

section ShiftPoolBuild

variable {V : Type} [Fintype V] [DecidableEq V]
  {D : Finset (V × V)} {L : ℕ} {P : S5Params}
  {base : Fin (L * P.p) → Finset V} {R0 : Finset (Fin L × Fin L)}
  {α τ ν η : ℝ} {kap m : ℕ}

private noncomputable def mkPoolOutShift
    (s : RegPrepShiftSliceV2 V D L P base R0 α τ ν η kap m) : Finset (V × V) := by
  classical
  exact s.Hred.filter (fun a =>
    a.1 ∈ s.exc ∧
    a.2 ∈ (sliceTin L P.p s.rShift).biUnion s.W ∧
    ∀ j : Fin s.ℓ, a.1 = s.x j →
      a.2 ∈ (sliceTin L P.p s.rShift ∩
        permOrbit (liftPerm s.σ0) (s.c ⟨(j.1 + 1) % s.ℓ, Nat.mod_lt _ s.hℓ⟩)).biUnion s.W)

private noncomputable def mkPoolInShift
    (s : RegPrepShiftSliceV2 V D L P base R0 α τ ν η kap m) : Finset (V × V) := by
  classical
  exact s.Hred.filter (fun a =>
    a.2 ∈ s.exc ∧
    a.1 ∈ (sliceTout L P.p s.rShift).biUnion s.W ∧
    ∀ j : Fin s.ℓ, a.2 = s.x j →
      a.1 ∈ (sliceTout L P.p s.rShift ∩
        permOrbit (liftPerm s.σ0) (s.c j)).biUnion s.W)

private lemma mkPoolOutShift_sub (s : RegPrepShiftSliceV2 V D L P base R0 α τ ν η kap m) :
    mkPoolOutShift s ⊆ s.Hred :=
  Finset.filter_subset _ _

private lemma mkPoolInShift_sub (s : RegPrepShiftSliceV2 V D L P base R0 α τ ν η kap m) :
    mkPoolInShift s ⊆ s.Hred :=
  Finset.filter_subset _ _

private lemma mkPoolOutShift_degOut (s : RegPrepShiftSliceV2 V D L P base R0 α τ ν η kap m) :
    ∀ v ∈ s.exc, s.dMinOut ≤ ((mkPoolOutShift s).filter (fun a => a.1 = v)).card := by
  classical
  intro v hv
  by_cases hbr : ∃ j : Fin s.ℓ, v = s.x j
  · rcases hbr with ⟨j, rfl⟩
    refine (s.hHred_degOut_bridge j).trans (Finset.card_le_card ?_)
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨?_, ha.2.1⟩
    rw [mkPoolOutShift, Finset.mem_filter]
    refine ⟨ha.1, ha.2.1.symm ▸ hv, ?_, ?_⟩
    · rcases Finset.mem_biUnion.mp ha.2.2 with ⟨i, hi, ha2⟩
      exact Finset.mem_biUnion.mpr ⟨i, (Finset.mem_inter.mp hi).1, ha2⟩
    · intro j' hj'
      have hjj : j = j' := s.hx_inj (ha.2.1.symm.trans hj')
      subst hjj
      exact ha.2.2
  · push_neg at hbr
    refine (s.hHred_degOut v hv hbr).trans (Finset.card_le_card ?_)
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨?_, ha.2.1⟩
    rw [mkPoolOutShift, Finset.mem_filter]
    refine ⟨ha.1, ha.2.1.symm ▸ hv, ha.2.2,
      fun j hj => False.elim (hbr j (ha.2.1.symm.trans hj))⟩

private lemma mkPoolInShift_degIn (s : RegPrepShiftSliceV2 V D L P base R0 α τ ν η kap m) :
    ∀ v ∈ s.exc, s.dMinIn ≤ ((mkPoolInShift s).filter (fun a => a.2 = v)).card := by
  classical
  intro v hv
  by_cases hbr : ∃ j : Fin s.ℓ, v = s.x j
  · rcases hbr with ⟨j, rfl⟩
    refine (s.hHred_degIn_bridge j).trans (Finset.card_le_card ?_)
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨?_, ha.2.1⟩
    rw [mkPoolInShift, Finset.mem_filter]
    refine ⟨ha.1, ha.2.1.symm ▸ hv, ?_, ?_⟩
    · rcases Finset.mem_biUnion.mp ha.2.2 with ⟨i, hi, ha1⟩
      exact Finset.mem_biUnion.mpr ⟨i, (Finset.mem_inter.mp hi).1, ha1⟩
    · intro j' hj'
      have hjj : j = j' := s.hx_inj (ha.2.1.symm.trans hj')
      subst hjj
      exact ha.2.2
  · push_neg at hbr
    refine (s.hHred_degIn v hv hbr).trans (Finset.card_le_card ?_)
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨?_, ha.2.1⟩
    rw [mkPoolInShift, Finset.mem_filter]
    refine ⟨ha.1, ha.2.1.symm ▸ hv, ha.2.2,
      fun j hj => False.elim (hbr j (ha.2.1.symm.trans hj))⟩

private lemma mkPoolOutShift_degIn (s : RegPrepShiftSliceV2 V D L P base R0 α τ ν η kap m) :
    ∀ y : V, y ∉ s.exc → ((mkPoolOutShift s).filter (fun a => a.2 = y)).card ≤ s.dMaxOut := by
  classical
  intro y hy
  refine (Finset.card_le_card ?_).trans (s.hHred_maxOut y hy)
  intro a ha
  rw [Finset.mem_filter] at ha ⊢
  rw [mkPoolOutShift, Finset.mem_filter] at ha
  exact ⟨ha.1.1, ha.1.2.1, ha.2⟩

private lemma mkPoolInShift_degOut (s : RegPrepShiftSliceV2 V D L P base R0 α τ ν η kap m) :
    ∀ y : V, y ∉ s.exc → ((mkPoolInShift s).filter (fun a => a.1 = y)).card ≤ s.dMaxIn := by
  classical
  intro y hy
  refine (Finset.card_le_card ?_).trans (s.hHred_maxIn y hy)
  intro a ha
  rw [Finset.mem_filter] at ha ⊢
  rw [mkPoolInShift, Finset.mem_filter] at ha
  exact ⟨ha.1.1, ha.1.2.1, ha.2⟩

end ShiftPoolBuild

private noncomputable def mkPrepSliceShift {V : Type} [Fintype V] [DecidableEq V]
    {D : Finset (V × V)} {α τ ν η : ℝ} {r : ℕ} {P : S5Params} {m_min : ℕ}
    (hP : GoodS5ParamsV2Bal α τ ν η P)
    (C : RegPrepShiftCertV2 V D α τ ν η r P m_min)
    (i : Fin C.rp) :
    PrepSliceV2 V D C.H2 (C.L * P.p) C.base α τ ν η C.kap C.m P := by
  classical
  let s := C.slices i
  have hV := hP.1.1
  have hα0 : 0 < α := hV.1
  have hτ1 : τ < 1 := hV.2.2.2.1
  have hν0 : 0 < ν := hV.2.2.2.2.1
  have hντ : ν ≤ τ := hV.2.2.2.2.2.1
  have hp5 : 5 ≤ P.p := hV.2.2.2.2.2.2.2.2.1
  have hp2 : 2 ≤ P.p := by omega
  have hτα : τ ≤ α / 600 := hP.2.1
  have hdisj_cl : ∀ j j' : Fin (C.L * P.p), j ≠ j' → Disjoint (s.cl j) (s.cl j') :=
    fun j j' hne =>
      (C.hbase_disj _ _ (fun h => hne ((sliceBasePerm s.pPerm).injective h))).mono
        (s.hcl_base j) (s.hcl_base j')
  refine
    { k := C.L * P.p
      hk3 := by nlinarith [C.hL3, hp5]
      hk_small := s.hk_small
      cl := s.cl
      σ := liftPerm s.σ0
      hσ := liftPerm_ne_self hp2 s.σ0
      hcard := s.hcard
      hdisj := hdisj_cl
      hcyc := liftPerm_orbit_card_ge_three hp5 s.σ0
      exc := s.exc
      hcover := s.hcover
      G0 := s.G0
      hG0sub := s.hG0sub
      hG0Nonred := s.hG0Nonred
      hG0Sup := s.hG0Sup
      Tout := sliceTout C.L P.p s.rShift
      Tin := sliceTin C.L P.p s.rShift
      hTout_nonempty := sliceTout_nonempty (by have := C.hL3; omega) s.rShift
      hTin_eq := sliceTin_eq_image_liftPerm s.σ0 s.rShift
      hSpacing := fun u hu t ht1 ht2 => sliceSpacing hp2 s.σ0 s.rShift hu ht1 ht2
      hTall_ratio := ?_
      baseIdx := (sliceBasePerm s.pPerm).toEmbedding
      W := s.W
      hWsub := s.hWsub
      hWbase := fun j => (s.hWsub j).trans (s.hcl_base j)
      hWcard := s.hWcard
      R_star := mkRStar s.σ0 s.rShift C.R0
      hRstar_sub := fun e he => by
        rw [mkRStar, Finset.mem_filter, Finset.mem_product] at he
        exact he.1
      hRstar_loop := fun e he => by
        rw [mkRStar, Finset.mem_filter] at he
        exact he.2.1
      hRstar_deg := ?_
      hRstar_exp := fun S hS_sub hS_lo hS_hi =>
        mkRStar_exp hp2 s.σ0 s.rShift C.R0 hα0 hν0 hντ hτα hτ1 C.hL_lb C.hR0_deg C.hR0_exp
          S hS_sub hS_lo hS_hi
      hH2_dense := ?_
      ℓ := s.ℓ
      hℓ := s.hℓ
      c := s.c
      x := s.x
      hx_inj := s.hx_inj
      hx_exc := s.hx_exc
      hcov_orb := s.hcov_orb
      PoolOut := mkPoolOutShift s
      PoolIn := mkPoolInShift s
      hPoolOut_sub := (mkPoolOutShift_sub s).trans s.hHred_sub
      hPoolIn_sub := (mkPoolInShift_sub s).trans s.hHred_sub
      hPoolOut_shape := fun a ha => by
        rw [mkPoolOutShift, Finset.mem_filter] at ha
        rcases Finset.mem_biUnion.mp ha.2.2.1 with ⟨j, hj, ha2⟩
        exact ⟨ha.2.1, j, hj, ha2⟩
      hPoolIn_shape := fun a ha => by
        rw [mkPoolInShift, Finset.mem_filter] at ha
        rcases Finset.mem_biUnion.mp ha.2.2.1 with ⟨j, hj, ha1⟩
        exact ⟨ha.2.1, j, hj, ha1⟩
      hPoolOut_bridge := fun j a ha hax => by
        rw [mkPoolOutShift, Finset.mem_filter] at ha
        rcases Finset.mem_biUnion.mp (ha.2.2.2 j hax) with ⟨u, hu, ha2⟩
        exact Finset.mem_biUnion.mpr ⟨u, (Finset.mem_inter.mp hu).2, s.hWsub u ha2⟩
      hPoolIn_bridge := fun j a ha hax => by
        rw [mkPoolInShift, Finset.mem_filter] at ha
        rcases Finset.mem_biUnion.mp (ha.2.2.2 j hax) with ⟨u, hu, ha1⟩
        exact Finset.mem_biUnion.mpr ⟨u, (Finset.mem_inter.mp hu).2, s.hWsub u ha1⟩
      dMinOut := s.dMinOut
      dMaxOut := s.dMaxOut
      dMinIn := s.dMinIn
      dMaxIn := s.dMaxIn
      hdMinOut := s.hdMinOut
      hdMinIn := s.hdMinIn
      hPoolOut_degOut := mkPoolOutShift_degOut s
      hPoolOut_degIn := mkPoolOutShift_degIn s
      hPoolIn_degIn := mkPoolInShift_degIn s
      hPoolIn_degOut := mkPoolInShift_degOut s
      hCapOut := s.hCapOut
      hCapIn := s.hCapIn }
  · have hcov : (Finset.univ : Finset V) ⊆ s.exc ∪ Finset.univ.biUnion s.cl := by
      intro v _
      by_cases hv : v ∈ s.exc
      · exact Finset.mem_union_left _ hv
      · rw [s.hcover] at hv
        push_neg at hv
        rcases hv with ⟨j, hj⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)
    have hcard_u : (Finset.univ.biUnion s.cl).card = C.L * P.p * C.m := by
      rw [Finset.card_biUnion (fun a _ b _ hab => hdisj_cl a b hab)]
      simp [s.hcard]
    have hVle : Fintype.card V ≤ s.exc.card + C.L * P.p * C.m := by
      calc Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
        _ ≤ (s.exc ∪ Finset.univ.biUnion s.cl).card := Finset.card_le_card hcov
        _ ≤ s.exc.card + (Finset.univ.biUnion s.cl).card := Finset.card_union_le _ _
        _ = s.exc.card + C.L * P.p * C.m := by rw [hcard_u]
    have hVle_r : (Fintype.card V : ℝ) ≤
        (s.exc.card : ℝ) + (C.L : ℝ) * (P.p : ℝ) * (C.m : ℝ) := by
      exact_mod_cast hVle
    have hTcard : ((sliceTout C.L P.p s.rShift ∪ sliceTin C.L P.p s.rShift).card : ℝ) =
        2 * (C.L : ℝ) := by
      exact_mod_cast sliceUnion_card hp2 s.rShift
    rw [hTcard]
    have hnn : 0 ≤ (P.p : ℝ) * (C.L : ℝ) * (C.m : ℝ) := by positivity
    nlinarith [s.hexc_small]
  · intro u hu
    have hTcard : ((sliceTout C.L P.p s.rShift ∪ sliceTin C.L P.p s.rShift).card : ℝ) =
        2 * (C.L : ℝ) := by
      exact_mod_cast sliceUnion_card hp2 s.rShift
    have hL_alpha : (1 : ℝ) ≤ (α / 2) * (C.L : ℝ) := by
      have hLnn : (0 : ℝ) ≤ (C.L : ℝ) := Nat.cast_nonneg C.L
      nlinarith [C.hL_lb]
    rw [hTcard, balAlphaStar]
    constructor
    · have h1 : 2 * (dOut C.R0 (headL s.σ0 s.rShift u) : ℝ) ≤
          (dOut (mkRStar s.σ0 s.rShift C.R0) u : ℝ) + 1 := by
        exact_mod_cast mkRStar_dOut_ge hp2 s.σ0 s.rShift C.R0 hu
      have h2 := (C.hR0_deg (headL s.σ0 s.rShift u)).1
      linarith
    · have h1 : 2 * (dIn C.R0 (tailL s.σ0 s.rShift u) : ℝ) ≤
          (dIn (mkRStar s.σ0 s.rShift C.R0) u : ℝ) + 1 := by
        exact_mod_cast mkRStar_dIn_ge hp2 s.σ0 s.rShift C.R0 hu
      have h2 := (C.hR0_deg (tailL s.σ0 s.rShift u)).2
      linarith
  · intro e he
    rw [mkRStar, Finset.mem_filter, Finset.mem_product] at he
    have hbe := balEdge_eq_pair hp2 s.σ0 s.rShift he.1.1 he.1.2
    dsimp only
    rw [hbe]
    have hsub1 : s.W (finProdFinEquiv (headL s.σ0 s.rShift e.1, s.rShift)) ⊆
        C.base (finProdFinEquiv (headL s.σ0 s.rShift e.1, s.pPerm s.rShift)) := by
      rw [← sliceBasePerm_apply_pair s.pPerm]
      exact (s.hWsub _).trans (s.hcl_base _)
    have hsub2 : s.W (finProdFinEquiv (tailL s.σ0 s.rShift e.2, finRotate P.p s.rShift)) ⊆
        C.base (finProdFinEquiv (tailL s.σ0 s.rShift e.2, s.pPerm (finRotate P.p s.rShift))) := by
      rw [← sliceBasePerm_apply_pair s.pPerm]
      exact (s.hWsub _).trans (s.hcl_base _)
    exact C.hH2_base (headL s.σ0 s.rShift e.1, tailL s.σ0 s.rShift e.2) he.2.2
      (s.pPerm s.rShift) (s.pPerm (finRotate P.p s.rShift))
      _ hsub1 _ hsub2 (s.hWcard _) (s.hWcard _)

private noncomputable def prepCertOfShift {V : Type} [Fintype V] [DecidableEq V]
    {D : Finset (V × V)} {α τ ν η : ℝ} {r : ℕ} {P : S5Params} {m_min : ℕ}
    (hP : GoodS5ParamsV2Bal α τ ν η P)
    (C : RegPrepShiftCertV2 V D α τ ν η r P m_min) :
    PrepCertV2 V D α τ ν η r P m_min :=
  { rp := C.rp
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
    K_base := C.L * P.p
    base := C.base
    hbase_disj := C.hbase_disj
    H2 := C.H2
    hH2sub := C.hH2sub
    slices := mkPrepSliceShift hP C
    hdisjG0 := C.hdisjG0
    hdisjG0H2 := C.hdisjG0H2
    hdisjPoolG0 := fun i j =>
      (C.hdisjHredG0 i j).mono_right
        (Finset.union_subset (mkPoolOutShift_sub (C.slices j))
          (mkPoolInShift_sub (C.slices j)))
    hdisjPoolH2 := fun i =>
      (C.hdisjHredH2 i).mono_left
        (Finset.union_subset (mkPoolOutShift_sub (C.slices i))
          (mkPoolInShift_sub (C.slices i)))
    hdisjPool := fun i j hij =>
      (C.hdisjHred i j hij).mono
        (Finset.union_subset (mkPoolOutShift_sub (C.slices i))
          (mkPoolInShift_sub (C.slices i)))
        (Finset.union_subset (mkPoolOutShift_sub (C.slices j))
          (mkPoolInShift_sub (C.slices j))) }

theorem prep_v3 : PrepV3Statement := by
  intro α τ ν η P hP m_min
  rcases ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Main.reg_part_trim_v3_v2
      α τ ν η P hP m_min with ⟨n0, hn0, hpart⟩
  refine ⟨n0, hn0, fun n hn V _ _ hV D hDloop hDexp r hr hDreg => ?_⟩
  rcases hpart n hn hV D hDloop hDexp r hr hDreg with ⟨C_part⟩
  rcases ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PoolV2.Main.reg_pool_trim_v3_v2
      α τ ν η P hP m_min D r hDloop C_part with ⟨C_shift⟩
  exact ⟨prepCertOfShift hP.1 C_shift⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.Main
