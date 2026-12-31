import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb.StyleBreakExc
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb.ChunkHint

/-!
# Lemma 8.1 (Part 2): Full block 50-style layer decomposition

Greedily pairs the bounded-size acyclic chunks of `Ft \ H_exc` (from `ChunkHint`) with
style-disjoint exceptional systems in `RemIdx`, and combines with `style_break_exc` to
yield `50 * B + 1` pairwise disjoint acyclic layers.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux

section StyleBreak

private lemma greedy_pair_chunks {B : ℕ}
    (cbStyle : Fin (50 * B) → Fin 50)
    (RemIdx : Finset (Fin (50 * B)))
    (hRem_card : ∀ c : Fin 50, c ≠ 0 → c ≠ 1 →
      (RemIdx.filter (fun idx => cbStyle idx = c)).card = B)
    {α : Type} (chunks : List (α × Fin 50 × Fin 50)) (hlen : chunks.length ≤ 46 * B) :
    ∃ assign : Fin chunks.length → Fin (50 * B),
      Function.Injective assign ∧
      (∀ r : Fin chunks.length, assign r ∈ RemIdx) ∧
      (∀ r : Fin chunks.length,
        cbStyle (assign r) ≠ (chunks.get r).2.1 ∧ cbStyle (assign r) ≠ (chunks.get r).2.2) := by
  classical
  have hind : ∀ k : ℕ, (hk : k ≤ chunks.length) →
      ∃ assign : Fin k → Fin (50 * B),
        Function.Injective assign ∧
        (∀ r : Fin k, assign r ∈ RemIdx) ∧
        (∀ r : Fin k,
          cbStyle (assign r) ≠ (chunks.get ⟨r.1, by omega⟩).2.1 ∧
          cbStyle (assign r) ≠ (chunks.get ⟨r.1, by omega⟩).2.2) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
    | succ k ih =>
      intro hk
      obtain ⟨prev, hprev_inj, hprev_rem, hprev_st⟩ := ih (by omega)
      set used : Finset (Fin (50 * B)) := Finset.univ.image prev
      have hused_card : used.card ≤ k := by
        calc used.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by simp
      set a := (chunks.get ⟨k, by omega⟩).2.1
      set b := (chunks.get ⟨k, by omega⟩).2.2
      set GoodStyles : Finset (Fin 50) := Finset.univ \ ({(0 : Fin 50), 1, a, b} : Finset (Fin 50))
      have hGS_card : 46 ≤ GoodStyles.card := by
        have hbad : ({(0 : Fin 50), 1, a, b} : Finset (Fin 50)).card ≤ 4 := by
          calc ({(0 : Fin 50), 1, a, b} : Finset (Fin 50)).card
              ≤ ({(1 : Fin 50), a, b} : Finset (Fin 50)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({a, b} : Finset (Fin 50)).card + 1 + 1 := by linarith [Finset.card_insert_le (1 : Fin 50) {a, b}]
            _ ≤ 4 := by linarith [Finset.card_le_two (a := a) (b := b)]
        have hsdiff := Finset.card_sdiff (Finset.subset_univ ({(0 : Fin 50), 1, a, b} : Finset (Fin 50)))
        simp only [Finset.card_univ, Fintype.card_fin] at hsdiff
        rw [show GoodStyles.card = 50 - ({(0 : Fin 50), 1, a, b} : Finset (Fin 50)).card from hsdiff]
        omega
      set Avail : Finset (Fin (50 * B)) := RemIdx.filter (fun idx => cbStyle idx ∈ GoodStyles)
      have hAvail_card : 46 * B ≤ Avail.card := by
        have hbi : Avail = GoodStyles.biUnion (fun c => RemIdx.filter (fun idx => cbStyle idx = c)) := by
          ext idx; simp only [Avail, Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun ⟨hr, hg⟩ => ⟨cbStyle idx, hg, hr, rfl⟩, fun ⟨_, hg, hr, heq⟩ => ⟨hr, heq ▸ hg⟩⟩
        rw [hbi, Finset.card_biUnion]
        · have hpt : ∀ c ∈ GoodStyles, (RemIdx.filter (fun idx => cbStyle idx = c)).card = B := fun c hc => by
            have hnot := (Finset.mem_sdiff.mp hc).2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact hRem_card c hnot.1 hnot.2.1
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right B hGS_card
        · intro c1 _ c2 _ hne
          rw [Finset.disjoint_left]; intro idx h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hne_sdiff : (Avail \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        omega
      obtain ⟨idx0, hidx0⟩ := hne_sdiff
      rcases Finset.mem_sdiff.mp hidx0 with ⟨hidx0_av, hidx0_not⟩
      rcases Finset.mem_filter.mp hidx0_av with ⟨hidx0_rem, hidx0_gs⟩
      have hidx0_ab : cbStyle idx0 ≠ a ∧ cbStyle idx0 ≠ b := by
        have hnot := (Finset.mem_sdiff.mp hidx0_gs).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact ⟨hnot.2.2.1, hnot.2.2.2⟩
      let next : Fin (k + 1) → Fin (50 * B) := fun r =>
        if h : r.1 < k then prev ⟨r.1, h⟩ else idx0
      refine ⟨next, ?_, ?_, ?_⟩
      · intro r1 r2 heq
        dsimp only [next] at heq
        by_cases h1 : r1.1 < k <;> by_cases h2 : r2.1 < k <;> simp only [h1, h2, ↓reduceDIte] at heq
        · exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (hprev_inj heq))
        · exact absurd (heq ▸ Finset.mem_image_of_mem prev (Finset.mem_univ (⟨r1.1, h1⟩ : Fin k))) hidx0_not
        · exact absurd (heq.symm ▸ Finset.mem_image_of_mem prev (Finset.mem_univ (⟨r2.1, h2⟩ : Fin k))) hidx0_not
        · exact Fin.ext (by omega)
      · intro r; dsimp only [next]; split_ifs with h
        · exact hprev_rem ⟨r.1, h⟩
        · exact hidx0_rem
      · intro r; dsimp only [next]; split_ifs with h
        · exact hprev_st ⟨r.1, h⟩
        · have hr : (⟨r.1, by omega⟩ : Fin chunks.length) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hr]; exact hidx0_ab
  exact hind chunks.length le_rfl

/-- Acyclicity, degree, cardinality, and 3-style properties of a paired layer `A ∪ CB idx`. -/
private lemma paired_chunk_props {V : Type} [DecidableEq V] {L m B q : ℕ}
    {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV_cov : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i)
    (sty : StylePartition (m := m) (K := 50) Vc)
    (cbStyle : Fin (50 * B) → Fin 50)
    (CB : Fin (50 * B) → Finset (V × V))
    (hCB_full : ∀ idx, FullException V0 (CB idx))
    (hCB_style : ∀ idx a, a ∈ CB idx →
      (a.1 ∉ V0 → ∃ c : Fin L, a.1 ∈ sty.style c (cbStyle idx)) ∧
      (a.2 ∉ V0 → ∃ c : Fin L, a.2 ∈ sty.style c (cbStyle idx)))
    (hCB_vdisj : ∀ v : V, v ∉ V0 →
      dOut (Finset.univ.biUnion CB) v + dIn (Finset.univ.biUnion CB) v ≤ 1)
    (idx : Fin (50 * B)) (A : Finset (V × V)) (a0 b0 : Fin 50)
    (hA_noV0 : ∀ e ∈ A, e.1 ∉ V0 ∧ e.2 ∉ V0)
    (hA_deg : ∀ v : V, dOut A v ≤ 1 ∧ dIn A v ≤ 1)
    (hA_card : A.card ≤ q) (hA_acyc : NoClosedCycle A)
    (hA_sty : ∀ e ∈ A, vStyle sty e.1 = a0 ∧ vStyle sty e.2 = b0)
    (hdisj : Disjoint A (CB idx)) (hne : cbStyle idx ≠ a0 ∧ cbStyle idx ≠ b0) :
    NoClosedCycle (A ∪ CB idx) ∧
    (∀ v ∈ V0, dOut (A ∪ CB idx) v = 1 ∧ dIn (A ∪ CB idx) v = 1) ∧
    (∀ v ∉ V0, dOut (A ∪ CB idx) v ≤ 1 ∧ dIn (A ∪ CB idx) v ≤ 1) ∧
    (A ∪ CB idx).card ≤ q + 2 * V0.card ∧
    (∃ J : Finset (Fin 50), J.card ≤ 3 ∧
      ∀ a ∈ A ∪ CB idx,
        (a.1 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.1 ∈ sty.style c b) ∧
        (a.2 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.2 ∈ sty.style c b)) := by
  have hCB_sub_all : CB idx ⊆ Finset.univ.biUnion CB :=
    Finset.subset_biUnion_of_mem CB (Finset.mem_univ idx)
  have hA_vdisj : ∀ v : V, v ∉ V0 → vStyle sty v = cbStyle idx → dOut A v = 0 ∧ dIn A v = 0 := by
    intro v _ hvs
    constructor
    · rw [dOut_eq_zero_iff]; intro w hvw; exact hne.1 (hvs.symm.trans (hA_sty (v, w) hvw).1)
    · rw [dIn_eq_zero_iff]; intro u huv; exact hne.2 (hvs.symm.trans (hA_sty (u, v) huv).2)
  have hA_V0 : ∀ v ∈ V0, dOut A v = 0 ∧ dIn A v = 0 := fun v hv =>
    ⟨dOut_eq_zero_iff.mpr (fun w hvw => (hA_noV0 (v, w) hvw).1 hv),
     dIn_eq_zero_iff.mpr (fun u huv => (hA_noV0 (u, v) huv).2 hv)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine noClosedCycle_union_of_dead_ends hA_acyc (fun a ha => ?_)
    have hfull := hCB_full idx
    rcases hfull.incident a ha with h1 | h2
    · left
      have ha2 : a.2 ∉ V0 := fun h2 => hfull.cross a ha ⟨h1, h2⟩
      obtain ⟨c, hc⟩ := (hCB_style idx a ha).2 ha2
      have h0 := (hA_vdisj a.2 ha2 (vStyle_eq_of_mem hVc_disj sty hc)).1
      have hdin : 1 ≤ dIn (Finset.univ.biUnion CB) a.2 :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨hCB_sub_all ha, rfl⟩⟩
      have hvd := hCB_vdisj a.2 ha2
      have hC0 : dOut (CB idx) a.2 = 0 := by have := dOut_mono hCB_sub_all a.2; omega
      rw [dOut_union_disj hdisj a.2, h0, hC0]
    · right
      have ha1 : a.1 ∉ V0 := fun h1 => hfull.cross a ha ⟨h1, h2⟩
      obtain ⟨c, hc⟩ := (hCB_style idx a ha).1 ha1
      have h0 := (hA_vdisj a.1 ha1 (vStyle_eq_of_mem hVc_disj sty hc)).2
      have hdout : 1 ≤ dOut (Finset.univ.biUnion CB) a.1 :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨hCB_sub_all ha, rfl⟩⟩
      have hvd := hCB_vdisj a.1 ha1
      have hC0 : dIn (CB idx) a.1 = 0 := by have := dIn_mono hCB_sub_all a.1; omega
      rw [dIn_union_disj hdisj a.1, h0, hC0]
  · intro v hv
    rw [dOut_union_disj hdisj v, dIn_union_disj hdisj v, (hA_V0 v hv).1, (hA_V0 v hv).2, zero_add, zero_add]
    exact ⟨(hCB_full idx).out_one v hv, (hCB_full idx).in_one v hv⟩
  · intro v hv
    rw [dOut_union_disj hdisj v, dIn_union_disj hdisj v]
    by_cases hvs : vStyle sty v = cbStyle idx
    · have h0 := hA_vdisj v hv hvs
      have hvd := hCB_vdisj v hv
      have ho := dOut_mono hCB_sub_all v; have hi := dIn_mono hCB_sub_all v; omega
    · have hC0 : dOut (CB idx) v = 0 ∧ dIn (CB idx) v = 0 :=
        ⟨dOut_eq_zero_iff.mpr (fun w hvw => by
            obtain ⟨c, hc⟩ := (hCB_style idx (v, w) hvw).1 hv
            exact hvs (vStyle_eq_of_mem hVc_disj sty hc)),
         dIn_eq_zero_iff.mpr (fun u huv => by
            obtain ⟨c, hc⟩ := (hCB_style idx (u, v) huv).2 hv
            exact hvs (vStyle_eq_of_mem hVc_disj sty hc))⟩
      have hAd := hA_deg v; omega
  · rw [Finset.card_union_of_disjoint hdisj, fullException_card (hCB_full idx)]; omega
  · refine ⟨{a0, b0, cbStyle idx}, ?_, fun a ha => ?_⟩
    · calc ({a0, b0, cbStyle idx} : Finset (Fin 50)).card
          ≤ ({b0, cbStyle idx} : Finset (Fin 50)).card + 1 := Finset.card_insert_le _ _
        _ ≤ 3 := by linarith [Finset.card_le_two (a := b0) (b := cbStyle idx)]
    · rcases Finset.mem_union.mp ha with h1 | h2
      · have hst := hA_sty a h1
        constructor
        · intro ha1; obtain ⟨c, hc⟩ := mem_style_vStyle hV_cov sty ha1
          rw [hst.1] at hc; exact ⟨c, a0, Finset.mem_insert_self _ _, hc⟩
        · intro ha2; obtain ⟨c, hc⟩ := mem_style_vStyle hV_cov sty ha2
          rw [hst.2] at hc; exact ⟨c, b0, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hc⟩
      · constructor
        · intro ha1; obtain ⟨c, hc⟩ := (hCB_style idx a h2).1 ha1
          exact ⟨c, cbStyle idx, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hc⟩
        · intro ha2; obtain ⟨c, hc⟩ := (hCB_style idx a h2).2 ha2
          exact ⟨c, cbStyle idx, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hc⟩

private lemma sub_101_lt {B i : ℕ} (hi : i < 50 * B + 1) (hge : ¬ i < 101) :
    i - 101 < 50 * B - 100 := by omega

private lemma style_break_union {V : Type} [DecidableEq V] {B : ℕ}
    {V0 : Finset V} {CB : Fin (50 * B) → Finset (V × V)} {Ft H_int : Finset (V × V)}
    (hHint_eq : H_int = Ft.filter (fun a => a.1 ∉ V0 ∧ a.2 ∉ V0))
    (hHint_sub : H_int ⊆ Ft)
    {idxExc : Fin 100 → Fin (50 * B)} {Q_exc : Fin 101 → Finset (V × V)}
    (hQexc_mem : ∀ a, (∃ j : Fin 101, a ∈ Q_exc j) ↔
      (a ∈ Ft ∧ (a.1 ∈ V0 ∨ a.2 ∈ V0)) ∨ ∃ i : Fin 100, a ∈ CB (idxExc i))
    {chunks : List (Finset (V × V) × Fin 50 × Fin 50)}
    (hch_sub : ∀ r : Fin chunks.length, (chunks.get r).1 ⊆ H_int)
    (hch_cov : ∀ e ∈ H_int, ∃ r : Fin chunks.length, e ∈ (chunks.get r).1)
    {RemIdx : Finset (Fin (50 * B))}
    (hRem_mem : ∀ idx, idx ∈ RemIdx ↔ ∀ i : Fin 100, idxExc i ≠ idx)
    {assign : Fin chunks.length → Fin (50 * B)}
    (hassign_inj : Function.Injective assign) (hassign_rem : ∀ r, assign r ∈ RemIdx)
    (eRem : Fin (50 * B - 100) ≃ {idx // idx ∈ RemIdx})
    (hB : 239 ≤ B)
    (Q_rem : Fin (50 * B) → Finset (V × V))
    (hQrem_eq : ∀ idx, Q_rem idx =
      @dite _ (∃ r : Fin chunks.length, assign r = idx) (Classical.propDecidable _)
        (fun h => (chunks.get (Classical.choose h)).1 ∪ CB idx) (fun _ => CB idx))
    (Q : Fin (50 * B + 1) → Finset (V × V))
    (hQ_lt : ∀ (i : Fin (50 * B + 1)) (h : i.1 < 101), Q i = Q_exc ⟨i.1, h⟩)
    (hQ_ge : ∀ (i : Fin (50 * B + 1)) (h : ¬ i.1 < 101), Q i = Q_rem (eRem ⟨i.1 - 101, sub_101_lt i.2 h⟩).1) :
    Finset.univ.biUnion Q = Ft ∪ Finset.univ.biUnion CB := by
  have hQrem_sub : ∀ idx a, a ∈ Q_rem idx → a ∈ Ft ∨ ∃ j, a ∈ CB j := fun idx a ha => by
    rw [hQrem_eq idx] at ha
    by_cases hr : ∃ r : Fin chunks.length, assign r = idx
    · rw [dif_pos hr] at ha
      rcases Finset.mem_union.mp ha with h1 | h2
      · exact Or.inl (hHint_sub (hch_sub _ h1))
      · exact Or.inr ⟨idx, h2⟩
    · rw [dif_neg hr] at ha; exact Or.inr ⟨idx, ha⟩
  have hQrem_CB : ∀ idx a, a ∈ CB idx → a ∈ Q_rem idx := fun idx a ha => by
    rw [hQrem_eq idx]
    by_cases hr : ∃ r : Fin chunks.length, assign r = idx
    · rw [dif_pos hr]; exact Finset.mem_union_right _ ha
    · rw [dif_neg hr]; exact ha
  have hQrem_ch : ∀ (r : Fin chunks.length) a, a ∈ (chunks.get r).1 → a ∈ Q_rem (assign r) := fun r a ha => by
    rw [hQrem_eq (assign r)]
    have hex : ∃ r' : Fin chunks.length, assign r' = assign r := ⟨r, rfl⟩
    rw [dif_pos hex, hassign_inj (Classical.choose_spec hex)]
    exact Finset.mem_union_left _ ha
  have hRem_hit : ∀ (idx : Fin (50 * B)) (hrem : idx ∈ RemIdx) a, a ∈ Q_rem idx →
      ∃ i : Fin (50 * B + 1), a ∈ Q i := fun idx hrem a ha => by
    let k : Fin (50 * B - 100) := eRem.symm ⟨idx, hrem⟩
    have hlt : 101 + k.1 < 50 * B + 1 := by omega
    have hge : ¬ (101 + k.1 < 101) := by omega
    refine ⟨⟨101 + k.1, hlt⟩, ?_⟩
    rw [hQ_ge ⟨101 + k.1, hlt⟩ hge]
    have hk : (⟨101 + k.1 - 101, sub_101_lt hlt hge⟩ : Fin (50 * B - 100)) = k := Fin.ext (by dsimp; omega)
    rw [hk]; simpa [k] using ha
  ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i.1 < 101
    · rw [hQ_lt i h] at hi
      rcases (hQexc_mem a).mp ⟨⟨i.1, h⟩, hi⟩ with ⟨hFt, _⟩ | ⟨j, hj⟩
      · exact Or.inl hFt
      · exact Or.inr ⟨idxExc j, hj⟩
    · rw [hQ_ge i h] at hi; exact hQrem_sub _ a hi
  · rintro (hFt | ⟨idx, hidx⟩)
    · by_cases hV0 : a.1 ∈ V0 ∨ a.2 ∈ V0
      · obtain ⟨j, hj⟩ := (hQexc_mem a).mpr (Or.inl ⟨hFt, hV0⟩)
        refine ⟨⟨j.1, by omega⟩, ?_⟩; rw [hQ_lt ⟨j.1, by omega⟩ j.2]; exact hj
      · push_neg at hV0
        obtain ⟨r, hr⟩ := hch_cov a (hHint_eq ▸ Finset.mem_filter.mpr ⟨hFt, hV0⟩)
        exact hRem_hit (assign r) (hassign_rem r) a (hQrem_ch r a hr)
    · by_cases himg : ∃ i : Fin 100, idxExc i = idx
      · obtain ⟨i, rfl⟩ := himg
        obtain ⟨j, hj⟩ := (hQexc_mem a).mpr (Or.inr ⟨i, hidx⟩)
        refine ⟨⟨j.1, by omega⟩, ?_⟩; rw [hQ_lt ⟨j.1, by omega⟩ j.2]; exact hj
      · push_neg at himg
        exact hRem_hit idx ((hRem_mem idx).mpr himg) a (hQrem_CB idx a hidx)

/-- Decompose a single 1-factor `Ft` plus its block `CB` of `50 * B` exceptional systems
into `50 * B + 1` pairwise disjoint acyclic layers. -/
theorem style_break_block {V : Type} [Fintype V] [DecidableEq V] {L m B n : ℕ}
    (hcardV : Fintype.card V = n)
    {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV_cov : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i)
    (sty : StylePartition (m := m) (K := 50) Vc)
    (hB : 239 ≤ B)
    (cbStyle : Fin (50 * B) → Fin 50)
    (hcbStyle_card : ∀ b : Fin 50, (Finset.univ.filter (fun idx => cbStyle idx = b)).card = B)
    (CB : Fin (50 * B) → Finset (V × V))
    (hCB_disj : ∀ i j, i ≠ j → Disjoint (CB i) (CB j))
    (hCB_full : ∀ idx, FullException V0 (CB idx))
    (hCB_style : ∀ idx a, a ∈ CB idx →
      (a.1 ∉ V0 → ∃ c : Fin L, a.1 ∈ sty.style c (cbStyle idx)) ∧
      (a.2 ∉ V0 → ∃ c : Fin L, a.2 ∈ sty.style c (cbStyle idx)))
    (hCB_vdisj : ∀ v : V, v ∉ V0 →
      dOut (Finset.univ.biUnion CB) v + dIn (Finset.univ.biUnion CB) v ≤ 1)
    (Ft : Finset (V × V))
    (hFt_reg : IsDigraphRegular Ft 1) (hFt_loop : IsLooplessDigraph Ft)
    (hFt_noV0 : ∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ Ft)
    (hFt_disj : ∀ idx, Disjoint Ft (CB idx)) :
    ∃ Q : Fin (50 * B + 1) → Finset (V × V),
      (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
      Finset.univ.biUnion Q = Ft ∪ Finset.univ.biUnion CB ∧
      (∀ i, NoClosedCycle (Q i)) ∧
      (∀ i, ∀ v ∈ V0, dOut (Q i) v = 1 ∧ dIn (Q i) v = 1) ∧
      (∀ i, ∀ v ∉ V0, dOut (Q i) v ≤ 1 ∧ dIn (Q i) v ≤ 1) ∧
      (∀ i, (Q i).card ≤ (2 * n / (50 * B + 1) + 1) + 2 * V0.card) ∧
      (∀ i, ∃ J : Finset (Fin 50), J.card ≤ 3 ∧
        ∀ a ∈ Q i,
          (a.1 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.1 ∈ sty.style c b) ∧
          (a.2 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.2 ∈ sty.style c b)) := by
  let H_int := Ft.filter (fun a => a.1 ∉ V0 ∧ a.2 ∉ V0)
  have hHint_sub : H_int ⊆ Ft := Finset.filter_subset _ _
  obtain ⟨idxExc, Q_exc, hidx_inj, hidx_01, hQexc_disj, hQexc_union,
    hQexc_acyc, hQexc_V0, hQexc_deg, hQexc_card, hQexc_sty⟩ :=
    style_break_exc hVc_disj hV_cov sty (by omega) cbStyle hcbStyle_card CB
      hCB_disj hCB_full hCB_style hCB_vdisj Ft hFt_reg hFt_loop hFt_noV0 hFt_disj
  obtain ⟨chunks, hch_len, hch_prop, hch_pw, hch_cov⟩ :=
    chunk_hint hcardV sty hB Ft H_int hHint_sub hFt_reg hFt_loop
  let q : ℕ := 2 * n / (50 * B + 1) + 1
  let RemIdx : Finset (Fin (50 * B)) := Finset.univ \ Finset.univ.image idxExc
  have hRem_style : ∀ c : Fin 50, c ≠ 0 → c ≠ 1 →
      (RemIdx.filter (fun idx => cbStyle idx = c)).card = B := fun c hc0 hc1 => by
    have heq : RemIdx.filter (fun idx => cbStyle idx = c) =
        Finset.univ.filter (fun idx => cbStyle idx = c) := by
      ext idx; simp only [RemIdx, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.mem_image, not_exists]
      refine ⟨fun h => h.2, fun h => ⟨fun i heq => ?_, h⟩⟩
      rcases hidx_01 i with h0 | h1
      · exact hc0 (h.symm.trans (heq ▸ h0))
      · exact hc1 (h.symm.trans (heq ▸ h1))
    rw [heq]; exact hcbStyle_card c
  obtain ⟨assign, hassign_inj, hassign_rem, hassign_st⟩ :=
    greedy_pair_chunks cbStyle RemIdx hRem_style chunks hch_len
  let Q_rem : Fin (50 * B) → Finset (V × V) := fun idx =>
    @dite _ (∃ r : Fin chunks.length, assign r = idx) (Classical.propDecidable _)
      (fun h => (chunks.get (Classical.choose h)).1 ∪ CB idx) (fun _ => CB idx)
  have hRem_card : RemIdx.card = 50 * B - 100 := by
    rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
  let eRem : Fin (50 * B - 100) ≃ {idx // idx ∈ RemIdx} :=
    (Finset.equivFinOfCardEq hRem_card).symm
  let Q : Fin (50 * B + 1) → Finset (V × V) := fun i =>
    if h : i.1 < 101 then Q_exc ⟨i.1, h⟩ else Q_rem (eRem ⟨i.1 - 101, sub_101_lt i.2 h⟩).1
  have hchunk_disj_CB : ∀ r idx, Disjoint (chunks.get r).1 (CB idx) := fun r idx =>
    (hFt_disj idx).mono_left ((hch_prop r).1.trans hHint_sub)
  have hQrem_disj : ∀ idx1 idx2, idx1 ≠ idx2 → Disjoint (Q_rem idx1) (Q_rem idx2) := by
    intro idx1 idx2 hne; dsimp only [Q_rem]; split_ifs with h1 h2 h2
    · have hr_ne : Classical.choose h1 ≠ Classical.choose h2 := fun heq =>
        hne ((Classical.choose_spec h1).symm.trans (heq ▸ Classical.choose_spec h2))
      exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hch_pw _ _ hr_ne, hchunk_disj_CB _ _⟩,
         Finset.disjoint_union_right.mpr ⟨(hchunk_disj_CB _ _).symm, hCB_disj _ _ hne⟩⟩
    · exact Finset.disjoint_union_left.mpr ⟨hchunk_disj_CB _ _, hCB_disj _ _ hne⟩
    · exact Finset.disjoint_union_right.mpr ⟨(hchunk_disj_CB _ _).symm, hCB_disj _ _ hne⟩
    · exact hCB_disj _ _ hne
  have hQexc_disj_Qrem : ∀ (i : Fin 101) (idx : Fin (50 * B)), idx ∈ RemIdx →
      Disjoint (Q_exc i) (Q_rem idx) := by
    intro i idx hidx
    have hQsub : Q_exc i ⊆ Ft.filter (fun a => a.1 ∈ V0 ∨ a.2 ∈ V0) ∪ (Finset.univ.image idxExc).biUnion CB := by
      rw [← hQexc_union]; exact Finset.subset_biUnion_of_mem Q_exc (Finset.mem_univ i)
    have hdisj_exc_int : Disjoint (Ft.filter (fun a => a.1 ∈ V0 ∨ a.2 ∈ V0)) H_int := by
      rw [Finset.disjoint_left]; intro a h1 h2
      rcases (Finset.mem_filter.mp h1).2 with h | h
      · exact (Finset.mem_filter.mp h2).2.1 h
      · exact (Finset.mem_filter.mp h2).2.2 h
    have hnot_img : idx ∉ Finset.univ.image idxExc := (Finset.mem_sdiff.mp hidx).2
    have hdisj_CB_img : Disjoint ((Finset.univ.image idxExc).biUnion CB) (CB idx) :=
      (Finset.disjoint_biUnion_left _ _ _).mpr (fun j hj => hCB_disj j idx (fun heq => hnot_img (heq ▸ hj)))
    have hdisj_exc_CB : Disjoint (Ft.filter (fun a => a.1 ∈ V0 ∨ a.2 ∈ V0)) (CB idx) :=
      (hFt_disj idx).mono_left (Finset.filter_subset _ _)
    refine Disjoint.mono_left hQsub ?_
    dsimp only [Q_rem]; split_ifs with h
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hdisj_exc_int.mono_right (hch_prop _).1, hdisj_exc_CB⟩,
         Finset.disjoint_union_right.mpr ⟨(Finset.disjoint_biUnion_left _ _ _).mpr (fun j _ => (hchunk_disj_CB _ j).symm), hdisj_CB_img⟩⟩
    · exact Finset.disjoint_union_left.mpr ⟨hdisj_exc_CB, hdisj_CB_img⟩
  have hQrem_props : ∀ idx : Fin (50 * B),
      NoClosedCycle (Q_rem idx) ∧
      (∀ v ∈ V0, dOut (Q_rem idx) v = 1 ∧ dIn (Q_rem idx) v = 1) ∧
      (∀ v ∉ V0, dOut (Q_rem idx) v ≤ 1 ∧ dIn (Q_rem idx) v ≤ 1) ∧
      (Q_rem idx).card ≤ q + 2 * V0.card ∧
      (∃ J : Finset (Fin 50), J.card ≤ 3 ∧
        ∀ a ∈ Q_rem idx,
          (a.1 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.1 ∈ sty.style c b) ∧
          (a.2 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.2 ∈ sty.style c b)) := by
    intro idx; dsimp only [Q_rem]; split_ifs with h
    · set r := Classical.choose h
      have hpr := hch_prop r
      exact paired_chunk_props hVc_disj hV_cov sty cbStyle CB hCB_full hCB_style hCB_vdisj idx
        (chunks.get r).1 (chunks.get r).2.1 (chunks.get r).2.2
        (fun e he => (Finset.mem_filter.mp (hpr.1 he)).2)
        (fun v => ⟨le_trans (dOut_mono (hpr.1.trans hHint_sub) v) (by rw [(hFt_reg v).1]),
                   le_trans (dIn_mono (hpr.1.trans hHint_sub) v) (by rw [(hFt_reg v).2])⟩)
        hpr.2.1 hpr.2.2.1 hpr.2.2.2 (hchunk_disj_CB r idx)
        (by rw [← Classical.choose_spec h]; exact hassign_st r)
    · have hp := paired_chunk_props hVc_disj hV_cov sty cbStyle CB hCB_full hCB_style hCB_vdisj idx
        ∅ (cbStyle idx + 1) (cbStyle idx + 1) (by simp)
        (fun _ => ⟨by simp [dOut], by simp [dIn]⟩) (Nat.zero_le q) noClosedCycle_empty
        (by simp) (Finset.disjoint_empty_left _)
        (by constructor <;> (intro h; have := congrArg Fin.val h; revert this; change _ → False; simp [Fin.val_add]; omega))
      simpa only [Finset.empty_union] using hp
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i1 i2 hne; dsimp only [Q]; split_ifs with h1 h2 h2
    · exact hQexc_disj _ _ (fun h => hne (Fin.ext (congrArg (Fin.val : Fin 101 → ℕ) h)))
    · exact hQexc_disj_Qrem _ _ (eRem _).2
    · exact (hQexc_disj_Qrem _ _ (eRem _).2).symm
    · apply hQrem_disj; intro heq
      have hsub := eRem.injective (Subtype.ext heq)
      exact hne (Fin.ext (by have := congrArg Fin.val hsub; dsimp at this; omega))
  · have hQexc_mem : ∀ a, (∃ j : Fin 101, a ∈ Q_exc j) ↔
        (a ∈ Ft ∧ (a.1 ∈ V0 ∨ a.2 ∈ V0)) ∨ ∃ i : Fin 100, a ∈ CB (idxExc i) := fun a => by
      have h := Finset.ext_iff.mp hQexc_union a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_filter, Finset.mem_image] at h
      rw [h]; constructor
      · rintro (h1 | ⟨idx, ⟨i, rfl⟩, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨i, h2⟩
      · rintro (h1 | ⟨i, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨idxExc i, ⟨i, rfl⟩, h2⟩
    have hRem_mem : ∀ idx, idx ∈ RemIdx ↔ ∀ i : Fin 100, idxExc i ≠ idx := fun idx => by
      simp [RemIdx]
    exact style_break_union rfl hHint_sub hQexc_mem (fun r => (hch_prop r).1) hch_cov hRem_mem
      hassign_inj hassign_rem eRem hB Q_rem (fun _ => rfl) Q
      (fun i h => dif_pos h) (fun i h => dif_neg h)
  · intro i; dsimp only [Q]; split_ifs with h
    · exact hQexc_acyc _
    · exact (hQrem_props _).1
  · intro i; dsimp only [Q]; split_ifs with h
    · exact hQexc_V0 _
    · exact (hQrem_props _).2.1
  · intro i; dsimp only [Q]; split_ifs with h
    · exact hQexc_deg _
    · exact (hQrem_props _).2.2.1
  · intro i; dsimp only [Q]; split_ifs with h
    · rw [hQexc_card _]; exact Nat.le_add_left _ _
    · exact (hQrem_props _).2.2.2.1
  · intro i; dsimp only [Q]; split_ifs with h
    · obtain ⟨J, hJ2, hJ⟩ := hQexc_sty _; exact ⟨J, by omega, hJ⟩
    · exact (hQrem_props _).2.2.2.2

end StyleBreak

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb
