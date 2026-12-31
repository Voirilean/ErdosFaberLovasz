import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepSplitV2
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.Pool.Bucket

/-!
# Osthus--Staden Section 5.3 (V2): Probabilistic Red-Edge Pool Partition (`V3_BAL_PREP_POOL_V2`)

Partitions `D_rem_out` and `D_rem_in` (restricted to global exceptional vertices `exc0`)
across the `2 * P.p` `(color, half)` buckets via `exists_bucket_partition`, then merges
with per-slice `Hlocal` (covering bridges and `exc \ exc0`) to build `RegPrepShiftCertV2`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PoolV2.Main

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
open ErdosFaberLovasz.Specs.Thm39DirKoV3Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepSplitV2
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.Pool.Bucket

private lemma baseW_pair_eq {V : Type} [Fintype V] [DecidableEq V] {L p : ℕ}
    (base : Fin (L * p) → Finset V) (baseW : Fin 2 → Fin (L * p) → Finset V)
    (hbase_disj : ∀ a b : Fin (L * p), a ≠ b → Disjoint (base a) (base b))
    (hbaseW_sub : ∀ b : Fin 2, ∀ j : Fin (L * p), baseW b j ⊆ base j)
    (hbaseW_disj : ∀ j : Fin (L * p), Disjoint (baseW 0 j) (baseW 1 j))
    {v : V} {a a' : Fin p} {b b' : Fin 2} {c c' : Fin L}
    (h1 : v ∈ baseW b (finProdFinEquiv (c, a)))
    (h2 : v ∈ baseW b' (finProdFinEquiv (c', a'))) :
    a = a' ∧ b = b' := by
  have hb1 : v ∈ base (finProdFinEquiv (c, a)) := hbaseW_sub b _ h1
  have hb2 : v ∈ base (finProdFinEquiv (c', a')) := hbaseW_sub b' _ h2
  have hjeq : finProdFinEquiv (c, a) = finProdFinEquiv (c', a') := by
    by_contra hne
    exact Finset.disjoint_left.mp (hbase_disj _ _ hne) hb1 hb2
  have hpair : (c, a) = (c', a') := finProdFinEquiv.injective hjeq
  have ha : a = a' := congrArg Prod.snd hpair
  have h2' : v ∈ baseW b' (finProdFinEquiv (c, a)) := by rwa [hjeq]
  have hb : b = b' := by
    fin_cases b <;> fin_cases b'
    · rfl
    · exfalso; exact Finset.disjoint_left.mp (hbaseW_disj _) h1 h2'
    · exfalso; exact Finset.disjoint_left.mp (hbaseW_disj _) h2' h1
    · rfl
  exact ⟨ha, hb⟩

/-- **Main theorem for `V3_BAL_PREP_POOL_V2`**: Osthus--Staden Section 5.3 probabilistic
partition of `D_rem_out` and `D_rem_in` for `exc0` across `(color, half)` buckets,
merged with `Hlocal` into `RegPrepShiftCertV2`. -/
theorem reg_pool_trim_v3_v2 : RegPoolTrimV3V2Statement := by
  intro α τ ν η P hP m_min V _ _ D r _hD cert
  rcases hP.1.1.1 with ⟨_, _, _, _, _, _, hη0, hη1, _⟩
  let aOut : Fin cert.rp → Fin P.p := fun i =>
    (cert.slices i).pPerm (finRotate P.p (cert.slices i).rShift)
  let aIn : Fin cert.rp → Fin P.p := fun i =>
    (cert.slices i).pPerm (cert.slices i).rShift
  let bucketOut : Fin P.p → Fin 2 → Finset (V × V) := fun a b =>
    cert.D_rem_out.filter (fun e =>
      e.1 ∈ cert.exc0 ∧ ∃ c : Fin cert.L, e.2 ∈ cert.baseW b (finProdFinEquiv (c, a)))
  let bucketIn : Fin P.p → Fin 2 → Finset (V × V) := fun a b =>
    cert.D_rem_in.filter (fun e =>
      e.2 ∈ cert.exc0 ∧ ∃ c : Fin cert.L, e.1 ∈ cert.baseW b (finProdFinEquiv (c, a)))
  let Sout : Fin P.p → Fin 2 → Finset (Fin cert.rp) := fun a b =>
    Finset.univ.filter (fun i => aOut i = a ∧ (cert.slices i).wHalf = b)
  let Sin : Fin P.p → Fin 2 → Finset (Fin cert.rp) := fun a b =>
    Finset.univ.filter (fun i => aIn i = a ∧ (cert.slices i).wHalf = b)
  have hOut_mem : ∀ i : Fin cert.rp, ∀ e ∈ cert.D_rem_out, e.1 ∈ cert.exc0 →
      e.2 ∈ (sliceTin cert.L P.p (cert.slices i).rShift).biUnion (cert.slices i).W →
      e ∈ bucketOut (aOut i) (cert.slices i).wHalf := by
    intro i e he h1 h2
    refine Finset.mem_filter.mpr ⟨he, h1, ?_⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨j, hj, hvW⟩
    rcases Finset.mem_image.mp hj with ⟨c, _, rfl⟩
    refine ⟨c, ?_⟩
    have := (cert.slices i).hWbaseW (finProdFinEquiv (c, finRotate P.p (cert.slices i).rShift)) hvW
    simpa [sliceBasePerm_apply_pair, aOut] using this
  have hIn_mem : ∀ i : Fin cert.rp, ∀ e ∈ cert.D_rem_in, e.2 ∈ cert.exc0 →
      e.1 ∈ (sliceTout cert.L P.p (cert.slices i).rShift).biUnion (cert.slices i).W →
      e ∈ bucketIn (aIn i) (cert.slices i).wHalf := by
    intro i e he h2 h1
    refine Finset.mem_filter.mpr ⟨he, h2, ?_⟩
    rcases Finset.mem_biUnion.mp h1 with ⟨j, hj, hvW⟩
    rcases Finset.mem_image.mp hj with ⟨c, _, rfl⟩
    refine ⟨c, ?_⟩
    have := (cert.slices i).hWbaseW (finProdFinEquiv (c, (cert.slices i).rShift)) hvW
    simpa [sliceBasePerm_apply_pair, aIn] using this
  have hOut_bucket : ∀ a : Fin P.p, ∀ b : Fin 2,
      ∃ H : Fin cert.rp → Finset (V × V),
        (∀ i, H i ⊆ bucketOut a b) ∧
        (∀ i j, i ≠ j → Disjoint (H i) (H j)) ∧
        (∀ i ∈ Sout a b, ∀ v,
          (v ∈ cert.exc0 ∧ ∀ j : Fin (cert.slices i).ℓ, v ≠ (cert.slices i).x j) →
          cert.kap ≤ (H i ∩ (bucketOut a b).filter (fun e =>
            e.1 = v ∧ e.2 ∈ (sliceTin cert.L P.p (cert.slices i).rShift).biUnion (cert.slices i).W)).card) ∧
        (∀ i ∈ Sout a b, ∀ y, y ∉ (cert.slices i).exc →
          (H i ∩ (bucketOut a b).filter (fun e =>
            e.1 ∈ cert.exc0 ∧ e.2 = y)).card ≤ cert.D_cap / 2) := by
    intro a b
    refine exists_bucket_partition (bucketOut a b) (Sout a b) cert.kap cert.dMinRem cert.D_cap η
      hη0 hη1
      (fun i v => (bucketOut a b).filter (fun e =>
        e.1 = v ∧ e.2 ∈ (sliceTin cert.L P.p (cert.slices i).rShift).biUnion (cert.slices i).W))
      (fun i v => v ∈ cert.exc0 ∧ ∀ j : Fin (cert.slices i).ℓ, v ≠ (cert.slices i).x j)
      (fun _ y => (bucketOut a b).filter (fun e => e.1 ∈ cert.exc0 ∧ e.2 = y))
      (fun i y => y ∉ (cert.slices i).exc)
      (fun _ _ _ => Finset.filter_subset _ _)
      (fun _ _ _ => Finset.filter_subset _ _)
      ?_ ?_ (cert.hcnt_out_le a b) cert.hchernoff_kap cert.hchernoff_cap
    · intro i hi v ⟨hv, hnb⟩
      rcases (Finset.mem_filter.mp hi).2 with ⟨ha, hb⟩
      have hsub : cert.D_rem_out.filter (fun e =>
          e.1 = v ∧ e.2 ∈ (sliceTin cert.L P.p (cert.slices i).rShift).biUnion (cert.slices i).W) ⊆
          (bucketOut a b).filter (fun e =>
            e.1 = v ∧ e.2 ∈ (sliceTin cert.L P.p (cert.slices i).rShift).biUnion (cert.slices i).W) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heD, he1, he2⟩
        refine Finset.mem_filter.mpr ⟨?_, he1, he2⟩
        rw [← ha, ← hb]
        exact hOut_mem i e heD (he1.symm ▸ hv) he2
      exact (cert.hD_rem_out_slice i v hv hnb).trans (Finset.card_le_card hsub)
    · intro i hi y _
      rcases (Finset.mem_filter.mp hi).2 with ⟨ha, hb⟩
      have hcard_le : ((bucketOut a b).filter (fun e =>
          e.1 ∈ cert.exc0 ∧ e.2 = y)).card ≤ cert.exc0.card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun e he => (Finset.mem_filter.mp he).2.1) ?_
        intro e1 he1 e2 he2 hfst
        exact Prod.ext hfst ((Finset.mem_filter.mp he1).2.2.trans (Finset.mem_filter.mp he2).2.2.symm)
      have hcap : 8 * cert.exc0.card ≤ (Sout a b).card * cert.D_cap := by
        simpa [Sout, aOut, ha, hb] using cert.hexc0_cap_out i
      exact (Nat.mul_le_mul_left 8 hcard_le).trans hcap
  have hIn_bucket : ∀ a : Fin P.p, ∀ b : Fin 2,
      ∃ H : Fin cert.rp → Finset (V × V),
        (∀ i, H i ⊆ bucketIn a b) ∧
        (∀ i j, i ≠ j → Disjoint (H i) (H j)) ∧
        (∀ i ∈ Sin a b, ∀ v,
          (v ∈ cert.exc0 ∧ ∀ j : Fin (cert.slices i).ℓ, v ≠ (cert.slices i).x j) →
          cert.kap ≤ (H i ∩ (bucketIn a b).filter (fun e =>
            e.2 = v ∧ e.1 ∈ (sliceTout cert.L P.p (cert.slices i).rShift).biUnion (cert.slices i).W)).card) ∧
        (∀ i ∈ Sin a b, ∀ y, y ∉ (cert.slices i).exc →
          (H i ∩ (bucketIn a b).filter (fun e =>
            e.2 ∈ cert.exc0 ∧ e.1 = y)).card ≤ cert.D_cap / 2) := by
    intro a b
    refine exists_bucket_partition (bucketIn a b) (Sin a b) cert.kap cert.dMinRem cert.D_cap η
      hη0 hη1
      (fun i v => (bucketIn a b).filter (fun e =>
        e.2 = v ∧ e.1 ∈ (sliceTout cert.L P.p (cert.slices i).rShift).biUnion (cert.slices i).W))
      (fun i v => v ∈ cert.exc0 ∧ ∀ j : Fin (cert.slices i).ℓ, v ≠ (cert.slices i).x j)
      (fun _ y => (bucketIn a b).filter (fun e => e.2 ∈ cert.exc0 ∧ e.1 = y))
      (fun i y => y ∉ (cert.slices i).exc)
      (fun _ _ _ => Finset.filter_subset _ _)
      (fun _ _ _ => Finset.filter_subset _ _)
      ?_ ?_ (cert.hcnt_in_le a b) cert.hchernoff_kap cert.hchernoff_cap
    · intro i hi v ⟨hv, hnb⟩
      rcases (Finset.mem_filter.mp hi).2 with ⟨ha, hb⟩
      have hsub : cert.D_rem_in.filter (fun e =>
          e.2 = v ∧ e.1 ∈ (sliceTout cert.L P.p (cert.slices i).rShift).biUnion (cert.slices i).W) ⊆
          (bucketIn a b).filter (fun e =>
            e.2 = v ∧ e.1 ∈ (sliceTout cert.L P.p (cert.slices i).rShift).biUnion (cert.slices i).W) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heD, he2, he1⟩
        refine Finset.mem_filter.mpr ⟨?_, he2, he1⟩
        rw [← ha, ← hb]
        exact hIn_mem i e heD (he2.symm ▸ hv) he1
      exact (cert.hD_rem_in_slice i v hv hnb).trans (Finset.card_le_card hsub)
    · intro i hi y _
      rcases (Finset.mem_filter.mp hi).2 with ⟨ha, hb⟩
      have hcard_le : ((bucketIn a b).filter (fun e =>
          e.2 ∈ cert.exc0 ∧ e.1 = y)).card ≤ cert.exc0.card := by
        refine Finset.card_le_card_of_injOn Prod.snd (fun e he => (Finset.mem_filter.mp he).2.1) ?_
        intro e1 he1 e2 he2 hsnd
        exact Prod.ext ((Finset.mem_filter.mp he1).2.2.trans (Finset.mem_filter.mp he2).2.2.symm) hsnd
      have hcap : 8 * cert.exc0.card ≤ (Sin a b).card * cert.D_cap := by
        simpa [Sin, aIn, ha, hb] using cert.hexc0_cap_in i
      exact (Nat.mul_le_mul_left 8 hcard_le).trans hcap
  choose HoutRaw hHoutRaw_sub hHoutRaw_disj hHoutRaw_low hHoutRaw_high using hOut_bucket
  choose HinRaw hHinRaw_sub hHinRaw_disj hHinRaw_low hHinRaw_high using hIn_bucket
  let Hout : Fin cert.rp → Finset (V × V) := fun i =>
    (HoutRaw (aOut i) (cert.slices i).wHalf i).filter (fun e =>
      e.2 ∈ (sliceTin cert.L P.p (cert.slices i).rShift).biUnion (cert.slices i).W)
  let Hin : Fin cert.rp → Finset (V × V) := fun i =>
    (HinRaw (aIn i) (cert.slices i).wHalf i).filter (fun e =>
      e.1 ∈ (sliceTout cert.L P.p (cert.slices i).rShift).biUnion (cert.slices i).W)
  let Hred : Fin cert.rp → Finset (V × V) := fun i =>
    (cert.slices i).Hlocal ∪ Hout i ∪ Hin i
  have hHout_sub_rem : ∀ i, Hout i ⊆ cert.D_rem_out := fun i =>
    (Finset.filter_subset _ _).trans ((hHoutRaw_sub _ _ i).trans (Finset.filter_subset _ _))
  have hHin_sub_rem : ∀ i, Hin i ⊆ cert.D_rem_in := fun i =>
    (Finset.filter_subset _ _).trans ((hHinRaw_sub _ _ i).trans (Finset.filter_subset _ _))
  have hHout_disj : ∀ i j, i ≠ j → Disjoint (Hout i) (Hout j) := by
    intro i j hij
    by_cases heq : aOut i = aOut j ∧ (cert.slices i).wHalf = (cert.slices j).wHalf
    · rcases heq with ⟨ha, hb⟩
      have hd : Disjoint (HoutRaw (aOut i) (cert.slices i).wHalf i)
          (HoutRaw (aOut j) (cert.slices j).wHalf j) := by
        simpa [ha, hb] using hHoutRaw_disj (aOut i) (cert.slices i).wHalf i j hij
      exact hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · refine Finset.disjoint_left.mpr (fun e hei hej => ?_)
      have h1 := (Finset.mem_filter.mp (hHoutRaw_sub _ _ i (Finset.mem_filter.mp hei).1)).2.2
      have h2 := (Finset.mem_filter.mp (hHoutRaw_sub _ _ j (Finset.mem_filter.mp hej).1)).2.2
      rcases h1 with ⟨c1, hc1⟩; rcases h2 with ⟨c2, hc2⟩
      exact heq (baseW_pair_eq cert.base cert.baseW cert.hbase_disj cert.hbaseW_sub cert.hbaseW_disj hc1 hc2)
  have hHin_disj : ∀ i j, i ≠ j → Disjoint (Hin i) (Hin j) := by
    intro i j hij
    by_cases heq : aIn i = aIn j ∧ (cert.slices i).wHalf = (cert.slices j).wHalf
    · rcases heq with ⟨ha, hb⟩
      have hd : Disjoint (HinRaw (aIn i) (cert.slices i).wHalf i)
          (HinRaw (aIn j) (cert.slices j).wHalf j) := by
        simpa [ha, hb] using hHinRaw_disj (aIn i) (cert.slices i).wHalf i j hij
      exact hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · refine Finset.disjoint_left.mpr (fun e hei hej => ?_)
      have h1 := (Finset.mem_filter.mp (hHinRaw_sub _ _ i (Finset.mem_filter.mp hei).1)).2.2
      have h2 := (Finset.mem_filter.mp (hHinRaw_sub _ _ j (Finset.mem_filter.mp hej).1)).2.2
      rcases h1 with ⟨c1, hc1⟩; rcases h2 with ⟨c2, hc2⟩
      exact heq (baseW_pair_eq cert.base cert.baseW cert.hbase_disj cert.hbaseW_sub cert.hbaseW_disj hc1 hc2)
  refine ⟨{
    rp := cert.rp, hrp := cert.hrp, kap := cert.kap, hkap := cert.hkap
    m := cert.m, hm0 := cert.hm0, hm_min := cert.hm_min, hm_even := cert.hm_even
    hcount := cert.hcount, hcountle := cert.hcountle
    hkap_approx := cert.hkap_approx, hkap_lb := cert.hkap_lb, hrp_small := cert.hrp_small
    L := cert.L, hL3 := cert.hL3, hL_lb := cert.hL_lb
    base := cert.base, hbase_disj := cert.hbase_disj
    R0 := cert.R0, hR0_loop := cert.hR0_loop, hR0_deg := cert.hR0_deg, hR0_exp := cert.hR0_exp
    H2 := cert.H2, hH2sub := cert.hH2sub, hH2_base := cert.hH2_base
    slices := fun i =>
      let s := cert.slices i
      { hk_small := cert.hk_small, pPerm := s.pPerm, cl := s.cl, hcl_base := s.hcl_base
        hcard := s.hcard, exc := s.exc, hcover := s.hcover, hexc_small := s.hexc_small
        σ0 := s.σ0, hσ0 := s.hσ0, rShift := s.rShift
        G0 := s.G0, hG0sub := s.hG0sub, hG0Nonred := s.hG0Nonred, hG0Sup := s.hG0Sup
        W := s.W, hWsub := s.hWsub, hWcard := s.hWcard
        ℓ := s.ℓ, hℓ := s.hℓ, c := s.c, x := s.x
        hx_inj := s.hx_inj, hx_exc := s.hx_exc, hcov_orb := s.hcov_orb
        Hred := Hred i
        hHred_sub := Finset.union_subset
          (Finset.union_subset s.hHlocal_sub ((hHout_sub_rem i).trans cert.hD_rem_out_sub))
          ((hHin_sub_rem i).trans cert.hD_rem_in_sub)
        dMinOut := cert.kap, dMaxOut := cert.D_cap
        dMinIn := cert.kap, dMaxIn := cert.D_cap
        hdMinOut := le_rfl, hdMinIn := le_rfl
        hHred_degOut := fun v hv hnb => by
          by_cases hv0 : v ∈ cert.exc0
          · have hi : i ∈ Sout (aOut i) s.wHalf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
            have h1 := hHoutRaw_low (aOut i) s.wHalf i hi v ⟨hv0, hnb⟩
            refine h1.trans (Finset.card_le_card (fun e he => ?_))
            rcases Finset.mem_inter.mp he with ⟨heH, heF⟩
            rcases Finset.mem_filter.mp heF with ⟨_, he1, he2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨heH, he2⟩)), he1, he2⟩
          · exact (s.hHlocal_degOut_trim v hv hv0 hnb).trans (Finset.card_le_card
              (Finset.filter_subset_filter _ ((Finset.subset_union_left).trans Finset.subset_union_left)))
        hHred_degOut_bridge := fun j =>
          (s.hHlocal_degOut_bridge j).trans (Finset.card_le_card (Finset.filter_subset_filter _
            ((Finset.subset_union_left).trans Finset.subset_union_left)))
        hHred_degIn := fun v hv hnb => by
          by_cases hv0 : v ∈ cert.exc0
          · have hi : i ∈ Sin (aIn i) s.wHalf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
            have h1 := hHinRaw_low (aIn i) s.wHalf i hi v ⟨hv0, hnb⟩
            refine h1.trans (Finset.card_le_card (fun e he => ?_))
            rcases Finset.mem_inter.mp he with ⟨heH, heF⟩
            rcases Finset.mem_filter.mp heF with ⟨_, he2, he1⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨heH, he1⟩), he2, he1⟩
          · exact (s.hHlocal_degIn_trim v hv hv0 hnb).trans (Finset.card_le_card
              (Finset.filter_subset_filter _ ((Finset.subset_union_left).trans Finset.subset_union_left)))
        hHred_degIn_bridge := fun j =>
          (s.hHlocal_degIn_bridge j).trans (Finset.card_le_card (Finset.filter_subset_filter _
            ((Finset.subset_union_left).trans Finset.subset_union_left)))
        hHred_maxOut := fun y hy => by
          have hi : i ∈ Sout (aOut i) s.wHalf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
          have hsub : (Hred i).filter (fun a => a.1 ∈ s.exc ∧ a.2 = y) ⊆
              s.Hlocal.filter (fun a => a.1 ∈ s.exc ∧ a.2 = y) ∪
              (HoutRaw (aOut i) s.wHalf i ∩
                (bucketOut (aOut i) s.wHalf).filter (fun e => e.1 ∈ cert.exc0 ∧ e.2 = y)) := by
            intro a ha
            rcases Finset.mem_filter.mp ha with ⟨haR, ha1, ha2⟩
            rcases Finset.mem_union.mp haR with haLO | haI
            · rcases Finset.mem_union.mp haLO with haL | haO
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haL, ha1, ha2⟩)
              · have haOR := (Finset.mem_filter.mp haO).1
                have haB := hHoutRaw_sub _ _ i haOR
                exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨haOR,
                  Finset.mem_filter.mpr ⟨haB, (Finset.mem_filter.mp haB).2.1, ha2⟩⟩)
            · exfalso
              rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp haI).2 with ⟨j, _, hjW⟩
              exact (s.hcover a.1).mp ha1 j (s.hWsub j hjW)
          have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hl := s.hHlocal_maxOut y hy
          have ho : (HoutRaw (aOut i) s.wHalf i ∩
              (bucketOut (aOut i) s.wHalf).filter (fun e => e.1 ∈ cert.exc0 ∧ e.2 = y)).card ≤
              cert.D_cap / 2 := hHoutRaw_high (aOut i) s.wHalf i hi y hy
          omega
        hHred_maxIn := fun y hy => by
          have hi : i ∈ Sin (aIn i) s.wHalf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
          have hsub : (Hred i).filter (fun a => a.2 ∈ s.exc ∧ a.1 = y) ⊆
              s.Hlocal.filter (fun a => a.2 ∈ s.exc ∧ a.1 = y) ∪
              (HinRaw (aIn i) s.wHalf i ∩
                (bucketIn (aIn i) s.wHalf).filter (fun e => e.2 ∈ cert.exc0 ∧ e.1 = y)) := by
            intro a ha
            rcases Finset.mem_filter.mp ha with ⟨haR, ha2, ha1⟩
            rcases Finset.mem_union.mp haR with haLO | haI
            · rcases Finset.mem_union.mp haLO with haL | haO
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haL, ha2, ha1⟩)
              · exfalso
                rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp haO).2 with ⟨j, _, hjW⟩
                exact (s.hcover a.2).mp ha2 j (s.hWsub j hjW)
            · have haIR := (Finset.mem_filter.mp haI).1
              have haB := hHinRaw_sub _ _ i haIR
              exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨haIR,
                Finset.mem_filter.mpr ⟨haB, (Finset.mem_filter.mp haB).2.1, ha1⟩⟩)
          have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hl := s.hHlocal_maxIn y hy
          have ho : (HinRaw (aIn i) s.wHalf i ∩
              (bucketIn (aIn i) s.wHalf).filter (fun e => e.2 ∈ cert.exc0 ∧ e.1 = y)).card ≤
              cert.D_cap / 2 := hHinRaw_high (aIn i) s.wHalf i hi y hy
          omega
        hCapOut := ⟨cert.D_cap, cert.hD_cap_le, le_rfl⟩
        hCapIn := ⟨cert.D_cap, cert.hD_cap_le, le_rfl⟩ }
    hdisjG0 := cert.hdisjG0, hdisjG0H2 := cert.hdisjG0H2
    hdisjHredG0 := fun i j =>
      Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨cert.hdisjHlocalG0 i j, (cert.hD_rem_out_disjG0 i).mono_right (hHout_sub_rem j)⟩,
        (cert.hD_rem_in_disjG0 i).mono_right (hHin_sub_rem j)⟩
    hdisjHredH2 := fun i =>
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨cert.hdisjHlocalH2 i, cert.hD_rem_out_disjH2.mono_left (hHout_sub_rem i)⟩,
        cert.hD_rem_in_disjH2.mono_left (hHin_sub_rem i)⟩
    hdisjHred := fun i j hij => by
      have dLO : Disjoint (cert.slices i).Hlocal (Hout j) :=
        (cert.hD_rem_out_disjHlocal i).mono_right (hHout_sub_rem j)
      have dLI : Disjoint (cert.slices i).Hlocal (Hin j) :=
        (cert.hD_rem_in_disjHlocal i).mono_right (hHin_sub_rem j)
      have dOL : Disjoint (Hout i) (cert.slices j).Hlocal :=
        (cert.hD_rem_out_disjHlocal j).symm.mono_left (hHout_sub_rem i)
      have dIL : Disjoint (Hin i) (cert.slices j).Hlocal :=
        (cert.hD_rem_in_disjHlocal j).symm.mono_left (hHin_sub_rem i)
      have dOI : Disjoint (Hout i) (Hin j) :=
        cert.hD_rem_disj.mono (hHout_sub_rem i) (hHin_sub_rem j)
      have dIO : Disjoint (Hin i) (Hout j) :=
        cert.hD_rem_disj.symm.mono (hHin_sub_rem i) (hHout_sub_rem j)
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
          ⟨cert.hdisjHlocal i j hij, dLO⟩, dLI⟩,
         Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
          ⟨dOL, hHout_disj i j hij⟩, dOI⟩⟩,
        Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
          ⟨dIL, dIO⟩, hHin_disj i j hij⟩⟩
  }⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PoolV2.Main
