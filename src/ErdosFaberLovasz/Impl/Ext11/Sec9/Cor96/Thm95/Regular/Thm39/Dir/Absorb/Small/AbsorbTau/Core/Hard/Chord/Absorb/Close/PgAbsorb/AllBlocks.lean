import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb.StyleBreak

/-!
# Lemma 8.1 (Part 3): Multi-block assembly of `r_max * (s_PE - 1) + k` acyclic layers

Applies `ChordBalanceStatement.1` to 1-factorize `H` into `F : Fin k → Finset (V × V)`,
runs `style_break_block` on each `F t` with block `PGc.CB t`, and collects all unused
exceptional systems `PGc.CB t' idx` (`k ≤ t' < r_max`) as singleton layers.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

section AllBlocks

private lemma div_lt_of_lt_mul {a b c : ℕ} (hb : 0 < b) (h : a < c * b) : a / b < c :=
  (Nat.div_lt_iff_lt_mul hb).mpr h

private lemma add_div_lt_rmax {k s1 r_max i s : ℕ} (hs1 : 0 < s1) (hkr : k ≤ r_max)
    (htot : k * s + (r_max - k) * s1 = r_max * s1 + k)
    (hi : i < r_max * s1 + k) (hge : ¬ i < k * s) :
    k + (i - k * s) / s1 < r_max := by
  have hlt : i - k * s < (r_max - k) * s1 := by omega
  have hd : (i - k * s) / s1 < r_max - k := div_lt_of_lt_mul hs1 hlt
  omega

private lemma mul_add_lt_mul {a b c d : ℕ} (ha : a < c) (hb : b < d) : d * a + b < c * d := by
  have h1 : (a + 1) * d ≤ c * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt ha)
  nlinarith

theorem decompose_all_blocks {V : Type} [Fintype V] [DecidableEq V]
    {L m L1 n r_max k : ℕ} (hL : 0 < L)
    {δ0 d η ν : ℝ}
    {D CA_chord : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)}
    (hCB_stmt : ChordBalanceStatement)
    (hcardV : Fintype.card V = n)
    (hD_loop : IsLooplessDigraph D)
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV_cov : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i)
    (hB : 239 ≤ closeV3SPEBlocks ν)
    (PGc : PgCert hL m L1 δ0 d η ν D CA_chord V0 Vc R r_max)
    (hk1 : 1 ≤ k) (hkr : k ≤ r_max)
    (H : Finset (V × V)) (hH_sub : H ⊆ D) (hH_disj : Disjoint H (PGc.PG ∪ CA_chord))
    (hH_reg : IsDigraphRegular H k) (hH_noV0 : ∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) :
    ∃ Q : Fin (r_max * (closeV3SPE ν - 1) + k) → Finset (V × V),
      (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
      Finset.univ.biUnion Q =
        (Finset.univ.biUnion fun t : Fin r_max => Finset.univ.biUnion (PGc.CB t)) ∪ H ∧
      (∀ i, NoClosedCycle (Q i)) ∧
      (∀ i, ∀ v ∈ V0, dOut (Q i) v = 1 ∧ dIn (Q i) v = 1) ∧
      (∀ i, ∀ v ∉ V0, dOut (Q i) v ≤ 1 ∧ dIn (Q i) v ≤ 1) ∧
      (∀ i, (Q i).card ≤ (2 * n / closeV3SPE ν + 1) + 2 * V0.card) ∧
      (∀ i, ∃ J : Finset (Fin 50), J.card ≤ 3 ∧
        ∀ a ∈ Q i,
          (a.1 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.1 ∈ PGc.sty.style c b) ∧
          (a.2 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.2 ∈ PGc.sty.style c b)) := by
  have hH_loop : IsLooplessDigraph H := fun a ha => hD_loop a (hH_sub ha)
  obtain ⟨F, hF_disj, hF_union, hF_prop⟩ := hCB_stmt.1 V0 H k hk1 hH_loop hH_reg hH_noV0
  set B : ℕ := closeV3SPEBlocks ν
  set s1 : ℕ := closeV3SPE ν - 1
  set s : ℕ := closeV3SPE ν
  have hs1_eq : s1 = 50 * B := by unfold s1 B closeV3SPE; omega
  have hs1_pos : 0 < s1 := by omega
  have hs_pos : 0 < s := by unfold s closeV3SPE; omega
  let eIdx : Fin (50 * B) ≃ Fin s1 := finCongr hs1_eq.symm
  have hF_sub : ∀ t : Fin k, F t ⊆ H := fun t => by
    rw [← hF_union]; exact Finset.subset_biUnion_of_mem F (Finset.mem_univ t)
  have hH_disj_PG : Disjoint H PGc.PG := hH_disj.mono_right Finset.subset_union_left
  have hblock : ∀ t : Fin k,
      let t' : Fin r_max := ⟨t.1, Nat.lt_of_lt_of_le t.2 hkr⟩
      ∃ Qb : Fin (50 * B + 1) → Finset (V × V),
        (∀ i j, i ≠ j → Disjoint (Qb i) (Qb j)) ∧
        Finset.univ.biUnion Qb = F t ∪ Finset.univ.biUnion (PGc.CB t') ∧
        (∀ i, NoClosedCycle (Qb i)) ∧
        (∀ i, ∀ v ∈ V0, dOut (Qb i) v = 1 ∧ dIn (Qb i) v = 1) ∧
        (∀ i, ∀ v ∉ V0, dOut (Qb i) v ≤ 1 ∧ dIn (Qb i) v ≤ 1) ∧
        (∀ i, (Qb i).card ≤ (2 * n / (50 * B + 1) + 1) + 2 * V0.card) ∧
        (∀ i, ∃ J : Finset (Fin 50), J.card ≤ 3 ∧
          ∀ a ∈ Qb i,
            (a.1 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.1 ∈ PGc.sty.style c b) ∧
            (a.2 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.2 ∈ PGc.sty.style c b)) := by
    intro t
    let t' : Fin r_max := ⟨t.1, Nat.lt_of_lt_of_le t.2 hkr⟩
    let cbS' : Fin (50 * B) → Fin 50 := fun idx => PGc.cbStyle (eIdx idx)
    let CB' : Fin (50 * B) → Finset (V × V) := fun idx => PGc.CB t' (eIdx idx)
    have hbi_eq : Finset.univ.biUnion CB' = Finset.univ.biUnion (PGc.CB t') := by
      ext a; simp only [CB', Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨idx, h⟩ => ⟨eIdx idx, h⟩, fun ⟨idx, h⟩ => ⟨eIdx.symm idx, by simpa using h⟩⟩
    have hcbS_card : ∀ b : Fin 50, (Finset.univ.filter (fun idx => cbS' idx = b)).card = B := fun b => by
      have heq : (Finset.univ.filter (fun idx : Fin (50 * B) => cbS' idx = b)).map eIdx.toEmbedding =
          Finset.univ.filter (fun idx : Fin s1 => PGc.cbStyle idx = b) := by
        ext idx; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, cbS']
        exact ⟨fun ⟨j, hj, heq⟩ => heq ▸ hj, fun h => ⟨eIdx.symm idx, by simpa using h, by simp⟩⟩
      rw [← Finset.card_map eIdx.toEmbedding, heq]; exact PGc.hcbStyle_card b
    have hres := style_break_block hcardV hVc_disj hV_cov PGc.sty hB cbS' hcbS_card CB'
      (fun i j hij => PGc.hCB_disj t' t' (eIdx i) (eIdx j) (fun h => hij (eIdx.injective (Prod.mk.inj h).2)))
      (fun idx => PGc.hCB_full t' (eIdx idx))
      (fun idx a ha => PGc.hCB_style t' (eIdx idx) a ha)
      (fun v hv => by rw [hbi_eq]; exact PGc.hCB_block_vdisj t' v hv)
      (F t) (hF_prop t).1 (fun a ha => hH_loop a (hF_sub t ha)) (hF_prop t).2
      (fun idx => hH_disj_PG.mono (hF_sub t) (PGc.hCB_sub t' (eIdx idx)))
    simpa only [hbi_eq] using hres
  let Qb : Fin k → Fin s → Finset (V × V) := fun t => Classical.choose (hblock t)
  have hQb_spec : ∀ t : Fin k,
      let t' : Fin r_max := ⟨t.1, Nat.lt_of_lt_of_le t.2 hkr⟩
      (∀ i j, i ≠ j → Disjoint (Qb t i) (Qb t j)) ∧
      Finset.univ.biUnion (Qb t) = F t ∪ Finset.univ.biUnion (PGc.CB t') ∧
      (∀ i, NoClosedCycle (Qb t i)) ∧
      (∀ i, ∀ v ∈ V0, dOut (Qb t i) v = 1 ∧ dIn (Qb t i) v = 1) ∧
      (∀ i, ∀ v ∉ V0, dOut (Qb t i) v ≤ 1 ∧ dIn (Qb t i) v ≤ 1) ∧
      (∀ i, (Qb t i).card ≤ (2 * n / s + 1) + 2 * V0.card) ∧
      (∀ i, ∃ J : Finset (Fin 50), J.card ≤ 3 ∧
        ∀ a ∈ Qb t i,
          (a.1 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.1 ∈ PGc.sty.style c b) ∧
          (a.2 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.2 ∈ PGc.sty.style c b)) :=
    fun t => Classical.choose_spec (hblock t)
  have hQb_sub : ∀ (t : Fin k) (r : Fin s),
      Qb t r ⊆ F t ∪ Finset.univ.biUnion (PGc.CB ⟨t.1, Nat.lt_of_lt_of_le t.2 hkr⟩) := fun t r => by
    rw [← (hQb_spec t).2.1]; exact Finset.subset_biUnion_of_mem (Qb t) (Finset.mem_univ r)
  have htot_eq : k * s + (r_max - k) * s1 = r_max * s1 + k := by
    have h1 : s = s1 + 1 := by unfold s s1 closeV3SPE; omega
    rw [h1, mul_add, mul_one]
    have h2 : k * s1 + (r_max - k) * s1 = r_max * s1 := by
      rw [← add_mul, Nat.add_sub_of_le hkr]
    omega
  let Q : Fin (r_max * s1 + k) → Finset (V × V) := fun i =>
    if h : i.1 < k * s then
      Qb ⟨i.1 / s, div_lt_of_lt_mul hs_pos h⟩ ⟨i.1 % s, Nat.mod_lt _ hs_pos⟩
    else
      PGc.CB ⟨k + (i.1 - k * s) / s1, add_div_lt_rmax hs1_pos hkr htot_eq i.2 h⟩
        ⟨(i.1 - k * s) % s1, Nat.mod_lt _ hs1_pos⟩
  have hCB_acyc : ∀ (t' : Fin r_max) (idx : Fin s1), NoClosedCycle (PGc.CB t' idx) := fun t' idx => by
    rw [← Finset.empty_union (PGc.CB t' idx)]
    refine noClosedCycle_union_of_dead_ends noClosedCycle_empty (fun a ha => ?_)
    rw [Finset.empty_union]
    have hfull := PGc.hCB_full t' idx
    have hsub : PGc.CB t' idx ⊆ Finset.univ.biUnion (PGc.CB t') :=
      Finset.subset_biUnion_of_mem (PGc.CB t') (Finset.mem_univ idx)
    rcases hfull.incident a ha with h1 | h2
    · left
      have ha2 : a.2 ∉ V0 := fun h2 => hfull.cross a ha ⟨h1, h2⟩
      have hdin : 1 ≤ dIn (Finset.univ.biUnion (PGc.CB t')) a.2 :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨hsub ha, rfl⟩⟩
      have hvd := PGc.hCB_block_vdisj t' a.2 ha2
      have := dOut_mono hsub a.2; omega
    · right
      have ha1 : a.1 ∉ V0 := fun h1 => hfull.cross a ha ⟨h1, h2⟩
      have hdout : 1 ≤ dOut (Finset.univ.biUnion (PGc.CB t')) a.1 :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨hsub ha, rfl⟩⟩
      have hvd := PGc.hCB_block_vdisj t' a.1 ha1
      have := dIn_mono hsub a.1; omega
  have hBlock_disj : ∀ (t1 t2 : Fin r_max), t1 ≠ t2 →
      Disjoint (Finset.univ.biUnion (PGc.CB t1)) (Finset.univ.biUnion (PGc.CB t2)) := fun t1 t2 hne =>
    (Finset.disjoint_biUnion_left _ _ _).mpr (fun i1 _ =>
      (Finset.disjoint_biUnion_right _ _ _).mpr (fun i2 _ =>
        PGc.hCB_disj t1 t2 i1 i2 (fun h => hne (Prod.mk.inj h).1)))
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i1 i2 hne; dsimp only [Q]; split_ifs with h1 h2 h2
    · set t1 : Fin k := ⟨i1.1 / s, div_lt_of_lt_mul hs_pos h1⟩
      set t2 : Fin k := ⟨i2.1 / s, div_lt_of_lt_mul hs_pos h2⟩
      by_cases ht : t1 = t2
      · rw [ht]
        apply (hQb_spec t2).1
        intro hmod
        have hdiv : i1.1 / s = i2.1 / s := congrArg Fin.val ht
        have hrem : i1.1 % s = i2.1 % s := congrArg (Fin.val : Fin s → ℕ) hmod
        have hm1 := Nat.div_add_mod i1.1 s
        have hm2 := Nat.div_add_mod i2.1 s
        exact hne (Fin.ext (by rw [← hm1, ← hm2, hdiv, hrem]))
      · refine Disjoint.mono (hQb_sub t1 _) (hQb_sub t2 _) ?_
        have htn : (⟨t1.1, Nat.lt_of_lt_of_le t1.2 hkr⟩ : Fin r_max) ≠ ⟨t2.1, Nat.lt_of_lt_of_le t2.2 hkr⟩ :=
          fun h => ht (Fin.ext (congrArg (Fin.val : Fin r_max → ℕ) h))
        exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr
            ⟨hF_disj t1 t2 ht, (Finset.disjoint_biUnion_right _ _ _).mpr (fun idx _ => hH_disj_PG.mono (hF_sub t1) (PGc.hCB_sub _ idx))⟩,
           Finset.disjoint_union_right.mpr
            ⟨((Finset.disjoint_biUnion_right _ _ _).mpr (fun idx _ => hH_disj_PG.mono (hF_sub t2) (PGc.hCB_sub _ idx))).symm,
             hBlock_disj _ _ htn⟩⟩
    · refine Disjoint.mono_left (hQb_sub _ _) ?_
      have htn : (⟨i1.1 / s, Nat.lt_of_lt_of_le (div_lt_of_lt_mul hs_pos h1) hkr⟩ : Fin r_max) ≠
          ⟨k + (i2.1 - k * s) / s1, add_div_lt_rmax hs1_pos hkr htot_eq i2.2 h2⟩ := fun h => by
        have hval : i1.1 / s = k + (i2.1 - k * s) / s1 := congrArg (Fin.val : Fin r_max → ℕ) h
        have hdiv : i1.1 / s < k := div_lt_of_lt_mul hs_pos h1
        have hnn : 0 ≤ (i2.1 - k * s) / s1 := Nat.zero_le _
        omega
      exact Finset.disjoint_union_left.mpr
        ⟨hH_disj_PG.mono (hF_sub _) (PGc.hCB_sub _ _),
         (Finset.disjoint_biUnion_left _ _ _).mpr (fun idx _ => PGc.hCB_disj _ _ idx _ (fun h => htn (Prod.mk.inj h).1))⟩
    · refine Disjoint.mono_right (hQb_sub _ _) ?_
      have htn : (⟨k + (i1.1 - k * s) / s1, add_div_lt_rmax hs1_pos hkr htot_eq i1.2 h1⟩ : Fin r_max) ≠
          ⟨i2.1 / s, Nat.lt_of_lt_of_le (div_lt_of_lt_mul hs_pos h2) hkr⟩ := fun h => by
        have hval : k + (i1.1 - k * s) / s1 = i2.1 / s := congrArg (Fin.val : Fin r_max → ℕ) h
        have hdiv : i2.1 / s < k := div_lt_of_lt_mul hs_pos h2
        have hnn : 0 ≤ (i1.1 - k * s) / s1 := Nat.zero_le _
        omega
      exact Finset.disjoint_union_right.mpr
        ⟨(hH_disj_PG.mono (hF_sub _) (PGc.hCB_sub _ _)).symm,
         (Finset.disjoint_biUnion_right _ _ _).mpr (fun idx _ => PGc.hCB_disj _ _ _ idx (fun h => htn (Prod.mk.inj h).1))⟩
    · apply PGc.hCB_disj
      intro heq
      have h1' : k + (i1.1 - k * s) / s1 = k + (i2.1 - k * s) / s1 :=
        congrArg (Fin.val : Fin r_max → ℕ) (Prod.mk.inj heq).1
      have h2' : (i1.1 - k * s) % s1 = (i2.1 - k * s) % s1 :=
        congrArg (Fin.val : Fin s1 → ℕ) (Prod.mk.inj heq).2
      have hd : (i1.1 - k * s) / s1 = (i2.1 - k * s) / s1 := by omega
      have hm1 := Nat.div_add_mod (i1.1 - k * s) s1
      have hm2 := Nat.div_add_mod (i2.1 - k * s) s1
      have hoff : i1.1 - k * s = i2.1 - k * s := by rw [← hm1, ← hm2, hd, h2']
      exact hne (Fin.ext (by omega))
  · ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i, hi⟩; dsimp only [Q] at hi; split_ifs at hi with h
      · rcases Finset.mem_union.mp (hQb_sub _ _ hi) with hF | hCB
        · exact Or.inr (hF_sub _ hF)
        · rcases Finset.mem_biUnion.mp hCB with ⟨idx, _, hidx⟩
          exact Or.inl ⟨_, idx, hidx⟩
      · exact Or.inl ⟨_, _, hi⟩
    · rintro (⟨t', idx, hidx⟩ | hH)
      · by_cases htk : t'.1 < k
        · let t : Fin k := ⟨t'.1, htk⟩
          have hmem : a ∈ Finset.univ.biUnion (Qb t) := by
            rw [(hQb_spec t).2.1]
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, by simpa [t] using hidx⟩)
          rcases Finset.mem_biUnion.mp hmem with ⟨r, _, hr⟩
          have hlt : s * t.1 + r.1 < k * s := mul_add_lt_mul t.2 r.2
          have hlt_tot : s * t.1 + r.1 < r_max * s1 + k := by omega
          refine ⟨⟨s * t.1 + r.1, hlt_tot⟩, ?_⟩
          simp only [Q, hlt, ↓reduceDIte]
          have ht_eq : (⟨(s * t.1 + r.1) / s, div_lt_of_lt_mul hs_pos hlt⟩ : Fin k) = t := by
            ext; dsimp; rw [Nat.mul_add_div hs_pos, Nat.div_eq_of_lt r.2, add_zero]
          have hr_eq : (⟨(s * t.1 + r.1) % s, Nat.mod_lt _ hs_pos⟩ : Fin s) = r := by
            ext; dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
          rw [ht_eq, hr_eq]; exact hr
        · let off := s1 * (t'.1 - k) + idx.1
          have hoff_lt : off < (r_max - k) * s1 := mul_add_lt_mul (by omega) idx.2
          have hlt_tot : k * s + off < r_max * s1 + k := by omega
          have hge : ¬ (k * s + off < k * s) := by omega
          refine ⟨⟨k * s + off, hlt_tot⟩, ?_⟩
          simp only [Q, hge, ↓reduceDIte]
          have hsub : k * s + off - k * s = off := Nat.add_sub_cancel_left _ _
          have hdiv : off / s1 = t'.1 - k := by
            dsimp only [off]; rw [Nat.mul_add_div hs1_pos, Nat.div_eq_of_lt idx.2, add_zero]
          have hmod : off % s1 = idx.1 := by
            dsimp only [off]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt idx.2]
          have ht'_eq : (⟨k + (k * s + off - k * s) / s1, add_div_lt_rmax hs1_pos hkr htot_eq hlt_tot hge⟩ : Fin r_max) = t' := by
            ext; dsimp; rw [hsub, hdiv]; omega
          have hidx_eq : (⟨(k * s + off - k * s) % s1, Nat.mod_lt _ hs1_pos⟩ : Fin s1) = idx := by
            ext; dsimp; rw [hsub, hmod]
          rw [ht'_eq, hidx_eq]; exact hidx
      · rw [← hF_union] at hH
        rcases Finset.mem_biUnion.mp hH with ⟨t, _, ht⟩
        have hmem : a ∈ Finset.univ.biUnion (Qb t) := by
          rw [(hQb_spec t).2.1]; exact Finset.mem_union_left _ ht
        rcases Finset.mem_biUnion.mp hmem with ⟨r, _, hr⟩
        have hlt : s * t.1 + r.1 < k * s := mul_add_lt_mul t.2 r.2
        have hlt_tot : s * t.1 + r.1 < r_max * s1 + k := by omega
        refine ⟨⟨s * t.1 + r.1, hlt_tot⟩, ?_⟩
        simp only [Q, hlt, ↓reduceDIte]
        have ht_eq : (⟨(s * t.1 + r.1) / s, div_lt_of_lt_mul hs_pos hlt⟩ : Fin k) = t := by
          ext; dsimp; rw [Nat.mul_add_div hs_pos, Nat.div_eq_of_lt r.2, add_zero]
        have hr_eq : (⟨(s * t.1 + r.1) % s, Nat.mod_lt _ hs_pos⟩ : Fin s) = r := by
          ext; dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
        rw [ht_eq, hr_eq]; exact hr
  · intro i; dsimp only [Q]; split_ifs
    · exact (hQb_spec _).2.2.1 _
    · exact hCB_acyc _ _
  · intro i; dsimp only [Q]; split_ifs
    · exact (hQb_spec _).2.2.2.1 _
    · intro v hv; exact ⟨(PGc.hCB_full _ _).out_one v hv, (PGc.hCB_full _ _).in_one v hv⟩
  · intro i; dsimp only [Q]; split_ifs with h
    · exact (hQb_spec _).2.2.2.2.1 _
    · intro v hv
      set t' : Fin r_max := ⟨k + (i.1 - k * s) / s1, add_div_lt_rmax hs1_pos hkr htot_eq i.2 h⟩
      set idx : Fin s1 := ⟨(i.1 - k * s) % s1, Nat.mod_lt _ hs1_pos⟩
      have hsub : PGc.CB t' idx ⊆ Finset.univ.biUnion (PGc.CB t') :=
        Finset.subset_biUnion_of_mem (PGc.CB t') (Finset.mem_univ idx)
      have hvd := PGc.hCB_block_vdisj t' v hv
      have ho := dOut_mono hsub v; have hi := dIn_mono hsub v; omega
  · intro i; dsimp only [Q]; split_ifs
    · exact (hQb_spec _).2.2.2.2.2.1 _
    · rw [fullException_card (PGc.hCB_full _ _)]; exact Nat.le_add_left _ _
  · intro i; dsimp only [Q]; split_ifs with h
    · exact (hQb_spec _).2.2.2.2.2.2 _
    · set idx : Fin s1 := ⟨(i.1 - k * s) % s1, Nat.mod_lt _ hs1_pos⟩
      refine ⟨{PGc.cbStyle idx}, by simp, fun a ha => ?_⟩
      constructor
      · intro ha1; obtain ⟨c, hc⟩ := (PGc.hCB_style _ idx a ha).1 ha1
        exact ⟨c, PGc.cbStyle idx, Finset.mem_singleton_self _, hc⟩
      · intro ha2; obtain ⟨c, hc⟩ := (PGc.hCB_style _ idx a ha).2 ha2
        exact ⟨c, PGc.cbStyle idx, Finset.mem_singleton_self _, hc⟩

end AllBlocks

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb
