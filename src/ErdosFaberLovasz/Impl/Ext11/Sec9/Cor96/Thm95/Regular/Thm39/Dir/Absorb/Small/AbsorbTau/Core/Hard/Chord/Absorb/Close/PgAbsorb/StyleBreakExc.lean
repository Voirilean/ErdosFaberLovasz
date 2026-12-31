import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb.CycleBreak

/-!
# Lemma 8.1 (Part 1): 50-style cycle breaking of `V0`-incident arcs

Splits the `V0`-incident arcs `H_exc` of a single 1-factor `Ft` by the style of their
unique `V \ V0` endpoint, breaks directed cycles into 100 acyclic single-style pieces,
pairs each piece with a style-disjoint exceptional system `CB (idxExc i)` of style `0` or `1`,
and collects the leftovers into a 101st acyclic layer.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux

section StyleBreakExc

/-- Decompose the `V0`-incident arcs of `Ft` together with 100 style-`{0,1}` exceptional systems
into 101 pairwise disjoint acyclic layers, each of size `2 * |V0|` and using at most 2 styles. -/
theorem style_break_exc {V : Type} [DecidableEq V] {L m B : ℕ}
    {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV_cov : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i)
    (sty : StylePartition (m := m) (K := 50) Vc)
    (hB : 100 ≤ B)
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
    let H_exc := Ft.filter (fun a => a.1 ∈ V0 ∨ a.2 ∈ V0)
    ∃ (idxExc : Fin 100 → Fin (50 * B)) (Q : Fin 101 → Finset (V × V)),
      Function.Injective idxExc ∧
      (∀ i : Fin 100, cbStyle (idxExc i) = (0 : Fin 50) ∨ cbStyle (idxExc i) = (1 : Fin 50)) ∧
      (∀ i j : Fin 101, i ≠ j → Disjoint (Q i) (Q j)) ∧
      Finset.univ.biUnion Q = H_exc ∪ (Finset.univ.image idxExc).biUnion CB ∧
      (∀ i : Fin 101, NoClosedCycle (Q i)) ∧
      (∀ i : Fin 101, ∀ v ∈ V0, dOut (Q i) v = 1 ∧ dIn (Q i) v = 1) ∧
      (∀ i : Fin 101, ∀ v ∉ V0, dOut (Q i) v ≤ 1 ∧ dIn (Q i) v ≤ 1) ∧
      (∀ i : Fin 101, (Q i).card = 2 * V0.card) ∧
      (∀ i : Fin 101, ∃ J : Finset (Fin 50), J.card ≤ 2 ∧
        ∀ a ∈ Q i,
          (a.1 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.1 ∈ sty.style c b) ∧
          (a.2 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.2 ∈ sty.style c b)) := by
  classical
  intro H_exc
  let excVert : V × V → V := fun a => if a.1 ∈ V0 then a.2 else a.1
  let Hb : Fin 50 → Finset (V × V) := fun b => H_exc.filter (fun a => vStyle sty (excVert a) = b)
  have hsplit : ∀ b : Fin 50, ∃ A1 A2 : Finset (V × V),
      Disjoint A1 A2 ∧ A1 ∪ A2 = Hb b ∧ NoClosedCycle A1 ∧ NoClosedCycle A2 := fun b =>
    split_acyclic_two (Hb b)
      (fun a ha => hFt_loop a (Finset.filter_subset _ _ (Finset.filter_subset _ _ ha)))
      (fun v => ⟨le_trans (dOut_mono ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) v) (by rw [(hFt_reg v).1]),
                 le_trans (dIn_mono ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) v) (by rw [(hFt_reg v).2])⟩)
  let Hb1 : Fin 50 → Finset (V × V) := fun b => Classical.choose (hsplit b)
  let Hb2 : Fin 50 → Finset (V × V) := fun b => Classical.choose (Classical.choose_spec (hsplit b))
  have hHb_spec : ∀ b : Fin 50, Disjoint (Hb1 b) (Hb2 b) ∧ Hb1 b ∪ Hb2 b = Hb b ∧
      NoClosedCycle (Hb1 b) ∧ NoClosedCycle (Hb2 b) :=
    fun b => Classical.choose_spec (Classical.choose_spec (hsplit b))
  let st : Fin 100 → Fin 50 := fun i => ⟨i.1 / 2, by omega⟩
  let Hexc : Fin 100 → Finset (V × V) := fun i => if i.1 % 2 = 0 then Hb1 (st i) else Hb2 (st i)
  have hHexc_sub : ∀ i : Fin 100, Hexc i ⊆ Hb (st i) := fun i => by
    dsimp only [Hexc]; split_ifs
    · exact (hHb_spec (st i)).2.1 ▸ Finset.subset_union_left
    · exact (hHb_spec (st i)).2.1 ▸ Finset.subset_union_right
  have hHexc_disj : ∀ i j : Fin 100, i ≠ j → Disjoint (Hexc i) (Hexc j) := by
    intro i j hij
    by_cases hst : st i = st j
    · have hmod : i.1 % 2 ≠ j.1 % 2 := by
        intro hEq; apply hij; ext
        have hdiv : i.1 / 2 = j.1 / 2 := congrArg Fin.val hst
        omega
      dsimp only [Hexc]; split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hmod
      · rw [hst]; exact (hHb_spec (st j)).1
      · rw [hst]; exact (hHb_spec (st j)).1.symm
      · exfalso; exact hmod (by omega)
    · rw [Finset.disjoint_left]; intro a hai haj
      have h1 := (Finset.mem_filter.mp (hHexc_sub i hai)).2
      have h2 := (Finset.mem_filter.mp (hHexc_sub j haj)).2
      exact hst (h1.symm.trans h2)
  have hHexc_union : Finset.univ.biUnion Hexc = H_exc := by
    ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩; exact (Finset.mem_filter.mp (hHexc_sub i hi)).1
    · intro ha
      set b := vStyle sty (excVert a)
      have haHb : a ∈ Hb1 b ∪ Hb2 b := by
        rw [(hHb_spec b).2.1]; exact Finset.mem_filter.mpr ⟨ha, rfl⟩
      rcases Finset.mem_union.mp haHb with h1 | h2
      · refine ⟨⟨2 * b.1, by omega⟩, ?_⟩
        have hst : st ⟨2 * b.1, by omega⟩ = b := Fin.ext (by dsimp [st]; omega)
        simp only [Hexc, Nat.mul_mod_right, ↓reduceIte, hst]; exact h1
      · refine ⟨⟨2 * b.1 + 1, by omega⟩, ?_⟩
        have hst : st ⟨2 * b.1 + 1, by omega⟩ = b := Fin.ext (by dsimp [st]; omega)
        have hmod : (2 * b.1 + 1) % 2 ≠ 0 := by omega
        simp only [Hexc, hmod, ↓reduceIte, hst]; exact h2
  have hHexc_acyc : ∀ i : Fin 100, NoClosedCycle (Hexc i) := fun i => by
    dsimp only [Hexc]; split_ifs
    · exact (hHb_spec (st i)).2.2.1
    · exact (hHb_spec (st i)).2.2.2
  have hHexc_style : ∀ (i : Fin 100) (a : V × V), a ∈ Hexc i →
      (a.1 ∉ V0 → ∃ c : Fin L, a.1 ∈ sty.style c (st i)) ∧
      (a.2 ∉ V0 → ∃ c : Fin L, a.2 ∈ sty.style c (st i)) := fun i a ha => by
    have hmem := Finset.mem_filter.mp (hHexc_sub i ha)
    have hinc := (Finset.mem_filter.mp hmem.1).2
    have hFt := (Finset.mem_filter.mp hmem.1).1
    constructor
    · intro h1
      have h2 : a.2 ∈ V0 := hinc.resolve_left h1
      have hev : excVert a = a.1 := by simp [excVert, h1]
      rw [← hmem.2, hev]; exact mem_style_vStyle hV_cov sty h1
    · intro h2
      have h1 : a.1 ∈ V0 := hinc.resolve_right h2
      have hev : excVert a = a.2 := by simp [excVert, h1]
      rw [← hmem.2, hev]; exact mem_style_vStyle hV_cov sty h2
  -- Choose 100 distinct CB indices of style 0 (for st i ≠ 0) or style 1 (for st i = 0).
  let S0 := Finset.univ.filter (fun idx : Fin (50 * B) => cbStyle idx = (0 : Fin 50))
  let S1 := Finset.univ.filter (fun idx : Fin (50 * B) => cbStyle idx = (1 : Fin 50))
  have hS0 : S0.card = B := hcbStyle_card 0
  have hS1 : S1.card = B := hcbStyle_card 1
  let e0 := S0.equivFin.symm
  let e1 := S1.equivFin.symm
  let idxExc : Fin 100 → Fin (50 * B) := fun i =>
    if st i = (0 : Fin 50) then (e1 ⟨i.1, by omega⟩).1 else (e0 ⟨i.1, by omega⟩).1
  have hidx_style : ∀ i : Fin 100,
      cbStyle (idxExc i) = if st i = (0 : Fin 50) then (1 : Fin 50) else (0 : Fin 50) := fun i => by
    dsimp only [idxExc]; split_ifs with h
    · exact (Finset.mem_filter.mp (e1 ⟨i.1, by omega⟩).2).2
    · exact (Finset.mem_filter.mp (e0 ⟨i.1, by omega⟩).2).2
  have hidx_ne_st : ∀ i : Fin 100, cbStyle (idxExc i) ≠ st i := fun i => by
    rw [hidx_style i]; split_ifs with h
    · rw [h]; decide
    · exact fun heq => h heq.symm
  have hidx_inj : Function.Injective idxExc := by
    intro i j hij
    by_cases hi : st i = 0 <;> by_cases hj : st j = 0
    · simp only [idxExc, hi, hj, ↓reduceIte] at hij
      have hsub := e1.injective (Subtype.ext hij)
      exact Fin.ext (by simpa using congrArg Fin.val hsub)
    · exfalso
      have h1 := hidx_style i; rw [if_pos hi] at h1
      have h2 := hidx_style j; rw [if_neg hj] at h2
      rw [hij] at h1; exact absurd (h1.symm.trans h2) (by decide)
    · exfalso
      have h1 := hidx_style i; rw [if_neg hi] at h1
      have h2 := hidx_style j; rw [if_pos hj] at h2
      rw [hij] at h1; exact absurd (h1.symm.trans h2) (by decide)
    · simp only [idxExc, hi, hj, ↓reduceIte] at hij
      have hsub := e0.injective (Subtype.ext hij)
      exact Fin.ext (by simpa using congrArg Fin.val hsub)
  -- Build CEPS'_i, CEPS_rem_i, Q_0..99, and Q_100.
  let CEPS : Fin 100 → Finset (V × V) := fun i => CB (idxExc i)
  let CEPS' : Fin 100 → Finset (V × V) := fun i =>
    (CEPS i).filter (fun a => (a.1 ∈ V0 → dOut (Hexc i) a.1 = 0) ∧ (a.2 ∈ V0 → dIn (Hexc i) a.2 = 0))
  let CEPS_rem : Fin 100 → Finset (V × V) := fun i => CEPS i \ CEPS' i
  let Q100 : Finset (V × V) := Finset.univ.biUnion CEPS_rem
  let Q : Fin 101 → Finset (V × V) := fun i =>
    if h : i.1 < 100 then Hexc ⟨i.1, h⟩ ∪ CEPS' ⟨i.1, h⟩ else Q100
  have hCEPS_disj : ∀ i j : Fin 100, i ≠ j → Disjoint (CEPS i) (CEPS j) :=
    fun i j hij => hCB_disj _ _ (fun h => hij (hidx_inj h))
  have hHexc_disj_CEPS : ∀ i j : Fin 100, Disjoint (Hexc i) (CEPS j) := fun i j =>
    (hFt_disj (idxExc j)).mono_left ((hHexc_sub i).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
  have hCB_sub_all : ∀ idx, CB idx ⊆ Finset.univ.biUnion CB :=
    fun idx => Finset.subset_biUnion_of_mem CB (Finset.mem_univ idx)
  have hCEPS_rem_V0 : ∀ (i : Fin 100) (u : V), u ∈ V0 →
      dOut (CEPS_rem i) u = dOut (Hexc i) u ∧ dIn (CEPS_rem i) u = dIn (Hexc i) u := by
    intro i u hu
    have hfull := hCB_full (idxExc i)
    have hout_le : dOut (Hexc i) u ≤ 1 :=
      le_trans (dOut_mono ((hHexc_sub i).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))) u)
        (by rw [(hFt_reg u).1])
    have hin_le : dIn (Hexc i) u ≤ 1 :=
      le_trans (dIn_mono ((hHexc_sub i).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))) u)
        (by rw [(hFt_reg u).2])
    constructor
    · by_cases h0 : dOut (Hexc i) u = 0
      · have hfilt : (CEPS_rem i).filter (fun a => a.1 = u) = ∅ := by
          ext a; simp only [CEPS_rem, CEPS', Finset.mem_filter, Finset.mem_sdiff,
            Finset.not_mem_empty, iff_false, not_and, not_not]
          rintro ⟨ha, hnot⟩ rfl
          exact hnot ha (fun _ => h0) (fun h2 => absurd ⟨hu, h2⟩ (hfull.cross a ha))
        have hc : dOut (CEPS_rem i) u = 0 := by unfold dOut; rw [hfilt]; simp
        omega
      · have hfilt : (CEPS_rem i).filter (fun a => a.1 = u) = (CEPS i).filter (fun a => a.1 = u) := by
          ext a; simp only [CEPS_rem, CEPS', Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨fun ⟨⟨ha, _⟩, heq⟩ => ⟨ha, heq⟩,
            fun ⟨ha, heq⟩ => ⟨⟨ha, fun h => h0 (heq ▸ h.2.1 (heq ▸ hu))⟩, heq⟩⟩
        have hc : dOut (CEPS_rem i) u = dOut (CEPS i) u := by unfold dOut; rw [hfilt]
        have h1 : dOut (CEPS i) u = 1 := hfull.out_one u hu
        omega
    · by_cases h0 : dIn (Hexc i) u = 0
      · have hfilt : (CEPS_rem i).filter (fun a => a.2 = u) = ∅ := by
          ext a; simp only [CEPS_rem, CEPS', Finset.mem_filter, Finset.mem_sdiff,
            Finset.not_mem_empty, iff_false, not_and, not_not]
          rintro ⟨ha, hnot⟩ rfl
          exact hnot ha (fun h1 => absurd ⟨h1, hu⟩ (hfull.cross a ha)) (fun _ => h0)
        have hc : dIn (CEPS_rem i) u = 0 := by unfold dIn; rw [hfilt]; simp
        omega
      · have hfilt : (CEPS_rem i).filter (fun a => a.2 = u) = (CEPS i).filter (fun a => a.2 = u) := by
          ext a; simp only [CEPS_rem, CEPS', Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨fun ⟨⟨ha, _⟩, heq⟩ => ⟨ha, heq⟩,
            fun ⟨ha, heq⟩ => ⟨⟨ha, fun h => h0 (heq ▸ h.2.2 (heq ▸ hu))⟩, heq⟩⟩
        have hc : dIn (CEPS_rem i) u = dIn (CEPS i) u := by unfold dIn; rw [hfilt]
        have h1 : dIn (CEPS i) u = 1 := hfull.in_one u hu
        omega
  have hQ_V0 : ∀ i : Fin 101, ∀ v ∈ V0, dOut (Q i) v = 1 ∧ dIn (Q i) v = 1 := by
    intro i v hv
    dsimp only [Q]; split_ifs with hi
    · set j : Fin 100 := ⟨i.1, hi⟩
      have hdisj : Disjoint (Hexc j) (CEPS' j) :=
        (hHexc_disj_CEPS j j).mono_right (Finset.filter_subset _ _)
      have hrem := hCEPS_rem_V0 j v hv
      have hfull := hCB_full (idxExc j)
      have hsub : CEPS' j ⊆ CEPS j := Finset.filter_subset _ _
      have hCEPS'_out : dOut (CEPS' j) v + dOut (CEPS_rem j) v = dOut (CEPS j) v := by
        rw [← dOut_union_disj Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
      have hCEPS'_in : dIn (CEPS' j) v + dIn (CEPS_rem j) v = dIn (CEPS j) v := by
        rw [← dIn_union_disj Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
      rw [dOut_union_disj hdisj v, dIn_union_disj hdisj v]
      have h1 : dOut (CEPS j) v = 1 := hfull.out_one v hv
      have h2 : dIn (CEPS j) v = 1 := hfull.in_one v hv
      omega
    · rw [dOut_biUnion_disj _ _ (fun a _ b _ hab =>
          (hCEPS_disj a b hab).mono Finset.sdiff_subset Finset.sdiff_subset) v,
          dIn_biUnion_disj _ _ (fun a _ b _ hab =>
          (hCEPS_disj a b hab).mono Finset.sdiff_subset Finset.sdiff_subset) v]
      have hso : ∑ j : Fin 100, dOut (CEPS_rem j) v = dOut H_exc v := by
        rw [← hHexc_union, dOut_biUnion_disj _ _ (fun a _ b _ hab => hHexc_disj a b hab) v]
        exact Finset.sum_congr rfl (fun j _ => (hCEPS_rem_V0 j v hv).1)
      have hsi : ∑ j : Fin 100, dIn (CEPS_rem j) v = dIn H_exc v := by
        rw [← hHexc_union, dIn_biUnion_disj _ _ (fun a _ b _ hab => hHexc_disj a b hab) v]
        exact Finset.sum_congr rfl (fun j _ => (hCEPS_rem_V0 j v hv).2)
      have hHout : dOut H_exc v = dOut Ft v := by
        have hf : H_exc.filter (fun a => a.1 = v) = Ft.filter (fun a => a.1 = v) := by
          ext a; simp only [H_exc, Finset.mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inl (h.2 ▸ hv)⟩, h.2⟩⟩
        unfold dOut; rw [hf]
      have hHin : dIn H_exc v = dIn Ft v := by
        have hf : H_exc.filter (fun a => a.2 = v) = Ft.filter (fun a => a.2 = v) := by
          ext a; simp only [H_exc, Finset.mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inr (h.2 ▸ hv)⟩, h.2⟩⟩
        unfold dIn; rw [hf]
      rw [hso, hsi, hHout, hHin]; exact hFt_reg v
  have hQ_vdisj_CEPS' : ∀ (j : Fin 100) (v : V), v ∉ V0 →
      (vStyle sty v = cbStyle (idxExc j)) → dOut (Hexc j) v = 0 ∧ dIn (Hexc j) v = 0 := by
    intro j v hv hvs
    constructor
    · rw [dOut_eq_zero_iff]; intro w hvw
      obtain ⟨c, hc⟩ := (hHexc_style j (v, w) hvw).1 hv
      exact hidx_ne_st j (hvs.symm.trans (vStyle_eq_of_mem hVc_disj sty hc))
    · rw [dIn_eq_zero_iff]; intro u huv
      obtain ⟨c, hc⟩ := (hHexc_style j (u, v) huv).2 hv
      exact hidx_ne_st j (hvs.symm.trans (vStyle_eq_of_mem hVc_disj sty hc))
  refine ⟨idxExc, Q, hidx_inj, ?_, ?_, ?_, ?_, hQ_V0, ?_, ?_, ?_⟩
  · intro i; rw [hidx_style i]; split_ifs <;> simp
  · intro i1 i2 hne
    dsimp only [Q]; split_ifs with h1 h2 h2
    · have hne' : (⟨i1.1, h1⟩ : Fin 100) ≠ ⟨i2.1, h2⟩ :=
        fun h => hne (Fin.ext (congrArg (Fin.val : Fin 100 → ℕ) h))
      exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr
          ⟨hHexc_disj _ _ hne', (hHexc_disj_CEPS _ _).mono_right (Finset.filter_subset _ _)⟩,
         Finset.disjoint_union_right.mpr
          ⟨((hHexc_disj_CEPS _ _).mono_right (Finset.filter_subset _ _)).symm,
           (hCEPS_disj _ _ hne').mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩⟩
    · refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact (Finset.disjoint_biUnion_right _ _ _).mpr (fun j _ => (hHexc_disj_CEPS _ j).mono_right Finset.sdiff_subset)
      · refine (Finset.disjoint_biUnion_right _ _ _).mpr (fun j _ => ?_)
        by_cases heq : (⟨i1.1, h1⟩ : Fin 100) = j
        · subst heq; exact Finset.disjoint_sdiff
        · exact (hCEPS_disj _ j heq).mono (Finset.filter_subset _ _) Finset.sdiff_subset
    · refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
      · exact (Finset.disjoint_biUnion_left _ _ _).mpr (fun j _ => ((hHexc_disj_CEPS _ j).mono_right Finset.sdiff_subset).symm)
      · refine (Finset.disjoint_biUnion_left _ _ _).mpr (fun j _ => ?_)
        by_cases heq : j = ⟨i2.1, h2⟩
        · subst heq; exact Finset.disjoint_sdiff.symm
        · exact (hCEPS_disj j _ heq).mono Finset.sdiff_subset (Finset.filter_subset _ _)
    · exfalso; exact hne (Fin.ext (by omega))
  · ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨i, hi⟩
      dsimp only [Q] at hi; split_ifs at hi with h
      · rcases Finset.mem_union.mp hi with h1 | h2
        · exact Or.inl (hHexc_union ▸ Finset.mem_biUnion.mpr ⟨⟨i.1, h⟩, Finset.mem_univ _, h1⟩)
        · exact Or.inr ⟨idxExc ⟨i.1, h⟩, ⟨⟨i.1, h⟩, rfl⟩, Finset.filter_subset _ _ h2⟩
      · rcases Finset.mem_biUnion.mp hi with ⟨j, _, hj⟩
        exact Or.inr ⟨idxExc j, ⟨j, rfl⟩, Finset.sdiff_subset hj⟩
    · rintro (h1 | ⟨idx, ⟨j, rfl⟩, h2⟩)
      · rw [← hHexc_union] at h1
        rcases Finset.mem_biUnion.mp h1 with ⟨j, _, hj⟩
        refine ⟨⟨j.1, by omega⟩, ?_⟩
        simp only [Q, j.2, ↓reduceDIte, Finset.mem_union]; exact Or.inl hj
      · by_cases hmem : a ∈ CEPS' j
        · refine ⟨⟨j.1, by omega⟩, ?_⟩
          simp only [Q, j.2, ↓reduceDIte, Finset.mem_union]; exact Or.inr hmem
        · refine ⟨⟨100, by omega⟩, ?_⟩
          simp only [Q, lt_irrefl, ↓reduceDIte, Q100, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨j, Finset.mem_sdiff.mpr ⟨h2, hmem⟩⟩
  · -- NoClosedCycle (Q i)
    intro i; dsimp only [Q]; split_ifs with hi
    · set j : Fin 100 := ⟨i.1, hi⟩
      refine noClosedCycle_union_of_dead_ends (hHexc_acyc j) (fun a ha => ?_)
      have haC : a ∈ CEPS j := Finset.filter_subset _ _ ha
      have hfull := hCB_full (idxExc j)
      have hdisj : Disjoint (Hexc j) (CEPS' j) :=
        (hHexc_disj_CEPS j j).mono_right (Finset.filter_subset _ _)
      have hCEPS'_sub : CEPS' j ⊆ CEPS j := Finset.filter_subset _ _
      rcases hfull.incident a haC with h1 | h2
      · left
        have ha2 : a.2 ∉ V0 := fun h2 => hfull.cross a haC ⟨h1, h2⟩
        obtain ⟨c, hc⟩ := (hCB_style (idxExc j) a haC).2 ha2
        have hHexc0 := (hQ_vdisj_CEPS' j a.2 ha2 (vStyle_eq_of_mem hVc_disj sty hc)).1
        have hdin : 1 ≤ dIn (Finset.univ.biUnion CB) a.2 :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨hCB_sub_all (idxExc j) haC, rfl⟩⟩
        have hvd := hCB_vdisj a.2 ha2
        have hC0 : dOut (CEPS' j) a.2 = 0 := by
          have := dOut_mono (hCEPS'_sub.trans (hCB_sub_all (idxExc j))) a.2; omega
        rw [dOut_union_disj hdisj a.2, hHexc0, hC0]
      · right
        have ha1 : a.1 ∉ V0 := fun h1 => hfull.cross a haC ⟨h1, h2⟩
        obtain ⟨c, hc⟩ := (hCB_style (idxExc j) a haC).1 ha1
        have hHexc0 := (hQ_vdisj_CEPS' j a.1 ha1 (vStyle_eq_of_mem hVc_disj sty hc)).2
        have hdout : 1 ≤ dOut (Finset.univ.biUnion CB) a.1 :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨hCB_sub_all (idxExc j) haC, rfl⟩⟩
        have hvd := hCB_vdisj a.1 ha1
        have hC0 : dIn (CEPS' j) a.1 = 0 := by
          have := dIn_mono (hCEPS'_sub.trans (hCB_sub_all (idxExc j))) a.1; omega
        rw [dIn_union_disj hdisj a.1, hHexc0, hC0]
    · have hQ100_sub : Q100 ⊆ Finset.univ.biUnion CB :=
        Finset.biUnion_subset.mpr (fun j _ => Finset.sdiff_subset.trans (hCB_sub_all (idxExc j)))
      rw [← Finset.empty_union Q100]
      refine noClosedCycle_union_of_dead_ends noClosedCycle_empty (fun a ha => ?_)
      rw [Finset.empty_union]
      rcases Finset.mem_biUnion.mp ha with ⟨j, _, hj⟩
      have haC : a ∈ CEPS j := Finset.sdiff_subset hj
      have hfull := hCB_full (idxExc j)
      rcases hfull.incident a haC with h1 | h2
      · left
        have ha2 : a.2 ∉ V0 := fun h2 => hfull.cross a haC ⟨h1, h2⟩
        have hdin : 1 ≤ dIn (Finset.univ.biUnion CB) a.2 :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨hCB_sub_all (idxExc j) haC, rfl⟩⟩
        have hvd := hCB_vdisj a.2 ha2
        have := dOut_mono hQ100_sub a.2; omega
      · right
        have ha1 : a.1 ∉ V0 := fun h1 => hfull.cross a haC ⟨h1, h2⟩
        have hdout : 1 ≤ dOut (Finset.univ.biUnion CB) a.1 :=
          Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨hCB_sub_all (idxExc j) haC, rfl⟩⟩
        have hvd := hCB_vdisj a.1 ha1
        have := dIn_mono hQ100_sub a.1; omega
  · -- V \ V0 degree ≤ 1
    intro i v hv; dsimp only [Q]; split_ifs with hi
    · set j : Fin 100 := ⟨i.1, hi⟩
      have hCEPS'_sub : CEPS' j ⊆ CEPS j := Finset.filter_subset _ _
      have hHexc_sub_Ft : Hexc j ⊆ Ft :=
        (hHexc_sub j).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      have hdisj : Disjoint (Hexc j) (CEPS' j) :=
        (hHexc_disj_CEPS j j).mono_right hCEPS'_sub
      rw [dOut_union_disj hdisj v, dIn_union_disj hdisj v]
      by_cases hvs : vStyle sty v = cbStyle (idxExc j)
      · have h0 := hQ_vdisj_CEPS' j v hv hvs
        have hvd := hCB_vdisj v hv
        have ho := dOut_mono (hCEPS'_sub.trans (hCB_sub_all (idxExc j))) v
        have hi' := dIn_mono (hCEPS'_sub.trans (hCB_sub_all (idxExc j))) v
        omega
      · have hC0 : dOut (CEPS' j) v = 0 ∧ dIn (CEPS' j) v = 0 := by
          constructor
          · rw [dOut_eq_zero_iff]; intro w hvw
            obtain ⟨c, hc⟩ := (hCB_style (idxExc j) (v, w) (hCEPS'_sub hvw)).1 hv
            exact hvs (vStyle_eq_of_mem hVc_disj sty hc)
          · rw [dIn_eq_zero_iff]; intro u huv
            obtain ⟨c, hc⟩ := (hCB_style (idxExc j) (u, v) (hCEPS'_sub huv)).2 hv
            exact hvs (vStyle_eq_of_mem hVc_disj sty hc)
        have ho := dOut_mono hHexc_sub_Ft v
        have hi' := dIn_mono hHexc_sub_Ft v
        have hr := hFt_reg v; omega
    · have hQ100_sub : Q100 ⊆ Finset.univ.biUnion CB :=
        Finset.biUnion_subset.mpr (fun j _ => Finset.sdiff_subset.trans (hCB_sub_all (idxExc j)))
      have hvd := hCB_vdisj v hv
      have ho := dOut_mono hQ100_sub v; have hi' := dIn_mono hQ100_sub v; omega
  · -- card = 2 * V0.card
    intro i
    refine card_eq_two_mul_V0 ?_ ?_ (hQ_V0 i)
    · intro a ha; dsimp only [Q] at ha; split_ifs at ha with hi
      · rcases Finset.mem_union.mp ha with h1 | h2
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hHexc_sub _ h1)).1).2
        · exact (hCB_full _).incident a (Finset.filter_subset _ _ h2)
      · rcases Finset.mem_biUnion.mp ha with ⟨j, _, hj⟩
        exact (hCB_full _).incident a (Finset.sdiff_subset hj)
    · intro a ha; dsimp only [Q] at ha; split_ifs at ha with hi
      · rcases Finset.mem_union.mp ha with h1 | h2
        · rintro ⟨h1', h2'⟩
          exact hFt_noV0 a.1 a.2 h1' h2' (Finset.mem_filter.mp (Finset.mem_filter.mp (hHexc_sub _ h1)).1).1
        · exact (hCB_full _).cross a (Finset.filter_subset _ _ h2)
      · rcases Finset.mem_biUnion.mp ha with ⟨j, _, hj⟩
        exact (hCB_full _).cross a (Finset.sdiff_subset hj)
  · -- styles ≤ 2
    intro i; dsimp only [Q]; split_ifs with hi
    · set j : Fin 100 := ⟨i.1, hi⟩
      refine ⟨{st j, cbStyle (idxExc j)}, Finset.card_le_two, fun a ha => ?_⟩
      rcases Finset.mem_union.mp ha with h1 | h2
      · constructor
        · intro ha1; obtain ⟨c, hc⟩ := (hHexc_style j a h1).1 ha1
          exact ⟨c, st j, Finset.mem_insert_self _ _, hc⟩
        · intro ha2; obtain ⟨c, hc⟩ := (hHexc_style j a h1).2 ha2
          exact ⟨c, st j, Finset.mem_insert_self _ _, hc⟩
      · constructor
        · intro ha1; obtain ⟨c, hc⟩ := (hCB_style (idxExc j) a (Finset.filter_subset _ _ h2)).1 ha1
          exact ⟨c, cbStyle (idxExc j), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hc⟩
        · intro ha2; obtain ⟨c, hc⟩ := (hCB_style (idxExc j) a (Finset.filter_subset _ _ h2)).2 ha2
          exact ⟨c, cbStyle (idxExc j), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hc⟩
    · refine ⟨{(0 : Fin 50), (1 : Fin 50)}, Finset.card_le_two, fun a ha => ?_⟩
      rcases Finset.mem_biUnion.mp ha with ⟨j, _, hj⟩
      have hst01 : cbStyle (idxExc j) ∈ ({(0 : Fin 50), (1 : Fin 50)} : Finset (Fin 50)) := by
        rw [hidx_style j]; split_ifs <;> simp
      constructor
      · intro ha1; obtain ⟨c, hc⟩ := (hCB_style (idxExc j) a (Finset.sdiff_subset hj)).1 ha1
        exact ⟨c, cbStyle (idxExc j), hst01, hc⟩
      · intro ha2; obtain ⟨c, hc⟩ := (hCB_style (idxExc j) a (Finset.sdiff_subset hj)).2 ha2
        exact ⟨c, cbStyle (idxExc j), hst01, hc⟩

end StyleBreakExc

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb
