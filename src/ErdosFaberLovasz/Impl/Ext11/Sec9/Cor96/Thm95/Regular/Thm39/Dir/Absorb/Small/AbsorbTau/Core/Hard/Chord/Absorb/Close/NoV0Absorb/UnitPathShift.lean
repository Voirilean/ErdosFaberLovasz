import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirAux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux

section UnitPathShift

variable {V StepIdx : Type} [DecidableEq V] [Fintype StepIdx] [DecidableEq StepIdx] {s : ℕ}

/-- A vertex `w` is isolated in arc set `G` iff both its out-degree and in-degree are `0`. -/
def isIso (G : Finset (V × V)) (w : V) : Prop :=
  dOut G w = 0 ∧ dIn G w = 0

instance (G : Finset (V × V)) (w : V) : Decidable (isIso G w) := by
  unfold isIso; infer_instance

/-- Dynamic state of the chord-step arc assignment across prefix layers `Fin s`. -/
structure TransferState (V StepIdx : Type) (s : ℕ) where
  cur : StepIdx → Fin s → Finset (V × V)
  movedIn : Fin s → ℕ
  movedOut : Fin s → ℕ
  midMoves : Fin s → ℕ

/-- All chord-bundle arcs currently residing in prefix layer `j`. -/
def curBu (st : TransferState V StepIdx s) (j : Fin s) : Finset (V × V) :=
  Finset.univ.biUnion (fun idx : StepIdx => st.cur idx j)

/-- Full arc set currently residing in prefix layer `j` (fixed base plus current chord arcs). -/
def curLayer (base : Fin s → Finset (V × V)) (st : TransferState V StepIdx s)
    (j : Fin s) : Finset (V × V) :=
  base j ∪ curBu st j

/-- Initial chord-bundle arcs residing in prefix layer `j`. -/
def initBu (init : StepIdx → Fin s → Finset (V × V)) (j : Fin s) : Finset (V × V) :=
  Finset.univ.biUnion (fun idx : StepIdx => init idx j)

/-- Invariants maintained across every unit-by-unit augmenting path shift. -/
structure ValidState (V0 : Finset V) (base : Fin s → Finset (V × V))
    (init : StepIdx → Fin s → Finset (V × V))
    (st : TransferState V StepIdx s) : Prop where
  hdisj : ∀ (idx : StepIdx) (j1 j2 : Fin s), j1 ≠ j2 → Disjoint (st.cur idx j1) (st.cur idx j2)
  hunion : ∀ idx : StepIdx, Finset.univ.biUnion (st.cur idx) = Finset.univ.biUnion (init idx)
  hvdisj : ∀ (j : Fin s) (v : V), v ∉ V0 →
    dOut (curLayer base st j) v + dIn (curLayer base st j) v ≤ 1
  hnoV0 : ∀ (idx : StepIdx) (j : Fin s) (a : V × V), a ∈ st.cur idx j → a.1 ∉ V0 ∧ a.2 ∉ V0
  hmoveIn : ∀ j : Fin s, (curBu st j \ initBu init j).card ≤ st.movedIn j
  hmoveOut : ∀ j : Fin s, (initBu init j \ curBu st j).card ≤ st.movedOut j
  hmid_le : ∀ j : Fin s, st.midMoves j ≤ st.movedIn j + st.movedOut j

/-- Reverse transfer edge `j' → j`: layer `j'` currently holds an arc of step `idx` whose
both endpoints are isolated in layer `j`'s current state. -/
def CanMove (base : Fin s → Finset (V × V)) (st : TransferState V StepIdx s)
    (idx : StepIdx) (j' j : Fin s) : Prop :=
  ∃ e ∈ st.cur idx j', isIso (curLayer base st j) e.1 ∧ isIso (curLayer base st j) e.2

/-- A simple directed augmenting path `[j_0, j_1, …, j_ℓ]` (`ℓ ≥ 1`) in the reverse transfer
graph for step `idx`, where each step `j_{r+1} → j_r` satisfies `CanMove`. -/
def IsAugPath (base : Fin s → Finset (V × V)) (st : TransferState V StepIdx s)
    (idx : StepIdx) (p : List (Fin s)) : Prop :=
  p.Nodup ∧ 2 ≤ p.length ∧
    ∀ (r : ℕ) (hr : r + 1 < p.length),
      CanMove base st idx (p[r + 1]'hr) (p[r]'(Nat.lt_of_succ_lt hr))

lemma dOut_mono {A B : Finset (V × V)} (h : A ⊆ B) (v : V) : dOut A v ≤ dOut B v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma dIn_mono {A B : Finset (V × V)} (h : A ⊆ B) (v : V) : dIn A v ≤ dIn B v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma isIso_of_subset {A B : Finset (V × V)} (h : A ⊆ B) {w : V} (hw : isIso B w) :
    isIso A w :=
  ⟨Nat.eq_zero_of_le_zero (hw.1 ▸ dOut_mono h w),
   Nat.eq_zero_of_le_zero (hw.2 ▸ dIn_mono h w)⟩

lemma dOut_insert_le (G : Finset (V × V)) (e : V × V) (v : V) :
    dOut (insert e G) v ≤ dOut G v + (if e.1 = v then 1 else 0) := by
  unfold dOut
  rw [Finset.filter_insert]
  split_ifs with h
  · exact Finset.card_insert_le _ _
  · exact le_rfl

lemma dIn_insert_le (G : Finset (V × V)) (e : V × V) (v : V) :
    dIn (insert e G) v ≤ dIn G v + (if e.2 = v then 1 else 0) := by
  unfold dIn
  rw [Finset.filter_insert]
  split_ifs with h
  · exact Finset.card_insert_le _ _
  · exact le_rfl

lemma ValidState.cur_step_disj {V0 : Finset V} {base : Fin s → Finset (V × V)}
    {init : StepIdx → Fin s → Finset (V × V)} {st : TransferState V StepIdx s}
    (hV : ValidState V0 base init st)
    (hinit_disj : ∀ (idx1 idx2 : StepIdx) (j1 j2 : Fin s),
      (idx1, j1) ≠ (idx2, j2) → Disjoint (init idx1 j1) (init idx2 j2))
    (idx1 idx2 : StepIdx) (j1 j2 : Fin s) (hne : (idx1, j1) ≠ (idx2, j2)) :
    Disjoint (st.cur idx1 j1) (st.cur idx2 j2) := by
  by_cases hidx : idx1 = idx2
  · subst hidx
    exact hV.hdisj idx1 j1 j2 (fun hj => hne (by subst hj; rfl))
  · have hsub1 : st.cur idx1 j1 ⊆ Finset.univ.biUnion (init idx1) := by
      rw [← hV.hunion idx1]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ j1)
    have hsub2 : st.cur idx2 j2 ⊆ Finset.univ.biUnion (init idx2) := by
      rw [← hV.hunion idx2]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ j2)
    refine Disjoint.mono hsub1 hsub2 ?_
    rw [Finset.disjoint_biUnion_left]
    intro a _
    rw [Finset.disjoint_biUnion_right]
    intro b _
    exact hinit_disj idx1 idx2 a b (fun h => hidx (Prod.mk.inj h).1)

lemma ValidState.curBu_disj {V0 : Finset V} {base : Fin s → Finset (V × V)}
    {init : StepIdx → Fin s → Finset (V × V)} {st : TransferState V StepIdx s}
    (hV : ValidState V0 base init st)
    (hinit_disj : ∀ (idx1 idx2 : StepIdx) (j1 j2 : Fin s),
      (idx1, j1) ≠ (idx2, j2) → Disjoint (init idx1 j1) (init idx2 j2))
    (j1 j2 : Fin s) (hne : j1 ≠ j2) :
    Disjoint (curBu st j1) (curBu st j2) := by
  unfold curBu
  rw [Finset.disjoint_biUnion_left]
  intro idx1 _
  rw [Finset.disjoint_biUnion_right]
  intro idx2 _
  exact hV.cur_step_disj hinit_disj idx1 idx2 j1 j2 (fun h => hne (Prod.mk.inj h).2)

omit [DecidableEq StepIdx] in
lemma ValidState.curBu_union {V0 : Finset V} {base : Fin s → Finset (V × V)}
    {init : StepIdx → Fin s → Finset (V × V)} {st : TransferState V StepIdx s}
    (hV : ValidState V0 base init st) :
    Finset.univ.biUnion (curBu st) =
      Finset.univ.biUnion (fun idx : StepIdx => Finset.univ.biUnion (init idx)) := by
  ext a
  simp only [curBu, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, idx, ha⟩
    have ha_bi : a ∈ Finset.univ.biUnion (init idx) := by
      rw [← hV.hunion idx]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ha⟩
    rcases Finset.mem_biUnion.mp ha_bi with ⟨j', _, ha'⟩
    exact ⟨idx, j', ha'⟩
  · rintro ⟨idx, j, ha⟩
    have ha' : a ∈ Finset.univ.biUnion (st.cur idx) := by
      rw [hV.hunion idx]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ha⟩
    rcases Finset.mem_biUnion.mp ha' with ⟨j', _, ha''⟩
    exact ⟨j', idx, ha''⟩

lemma ValidState.step_sdiff_le_movedOut {V0 : Finset V} {base : Fin s → Finset (V × V)}
    {init : StepIdx → Fin s → Finset (V × V)} {st : TransferState V StepIdx s}
    (hV : ValidState V0 base init st)
    (hinit_disj : ∀ (idx1 idx2 : StepIdx) (j1 j2 : Fin s),
      (idx1, j1) ≠ (idx2, j2) → Disjoint (init idx1 j1) (init idx2 j2))
    (idx : StepIdx) (j : Fin s) :
    (init idx j \ st.cur idx j).card ≤ st.movedOut j := by
  refine le_trans (Finset.card_le_card ?_) (hV.hmoveOut j)
  intro a ha
  rcases Finset.mem_sdiff.mp ha with ⟨hainit, hanot⟩
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, hainit⟩, ?_⟩
  intro hacur
  rcases Finset.mem_biUnion.mp hacur with ⟨idx', _, ha'⟩
  by_cases hidx : idx' = idx
  · subst hidx; exact hanot ha'
  · have ha_union : a ∈ Finset.univ.biUnion (init idx') := by
      rw [← hV.hunion idx']; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ha'⟩
    rcases Finset.mem_biUnion.mp ha_union with ⟨j', _, haj'⟩
    exact Finset.disjoint_left.mp
      (hinit_disj idx idx' j j' (fun h => hidx (Prod.mk.inj h).1.symm)) hainit haj'

/-- Single-edge transfer of one arc `e ∈ st.cur idx j_from` into `j_to` (`j_to ≠ j_from`). -/
def shiftOneEdge (st : TransferState V StepIdx s) (idx : StepIdx)
    (j_to j_from : Fin s) (e : V × V) (midFlag : Fin s → ℕ) :
    TransferState V StepIdx s where
  cur idx' j :=
    if idx' = idx then
      if j = j_to then insert e (st.cur idx j_to)
      else if j = j_from then (st.cur idx j_from).erase e
      else st.cur idx j
    else st.cur idx' j
  movedIn j := st.movedIn j + (if j = j_to then 1 else 0)
  movedOut j := st.movedOut j + (if j = j_from then 1 else 0)
  midMoves j := st.midMoves j + midFlag j

lemma shiftOneEdge_curBu_eq {V0 : Finset V} {base : Fin s → Finset (V × V)}
    {init : StepIdx → Fin s → Finset (V × V)} {st : TransferState V StepIdx s}
    (hV : ValidState V0 base init st)
    (hinit_disj : ∀ (idx1 idx2 : StepIdx) (j1 j2 : Fin s),
      (idx1, j1) ≠ (idx2, j2) → Disjoint (init idx1 j1) (init idx2 j2))
    {idx : StepIdx} {j_to j_from : Fin s} (hne : j_to ≠ j_from)
    {e : V × V} (he : e ∈ st.cur idx j_from) (midFlag : Fin s → ℕ) (j : Fin s) :
    curBu (shiftOneEdge st idx j_to j_from e midFlag) j =
      if j = j_to then insert e (curBu st j_to)
      else if j = j_from then (curBu st j_from).erase e
      else curBu st j := by
  ext a
  simp only [curBu, shiftOneEdge]
  by_cases hj1 : j = j_to
  · subst hj1
    simp only [ite_true, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨idx', ha⟩
      by_cases h : idx' = idx
      · subst h; simp only [ite_true, Finset.mem_insert] at ha
        exact ha.elim Or.inl (fun h' => Or.inr ⟨idx', h'⟩)
      · simp only [h, ite_false] at ha; exact Or.inr ⟨idx', ha⟩
    · rintro (rfl | ⟨idx', ha⟩)
      · exact ⟨idx, by simp⟩
      · refine ⟨idx', ?_⟩
        by_cases h : idx' = idx
        · subst h; simp [ha]
        · simp [h, ha]
  · by_cases hj2 : j = j_from
    · subst hj2
      simp only [hj1, ite_false, ite_true, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_erase]
      constructor
      · rintro ⟨idx', ha⟩
        by_cases h : idx' = idx
        · subst h; simp only [ite_true, Finset.mem_erase] at ha
          exact ⟨ha.1, idx', ha.2⟩
        · simp only [h, ite_false] at ha
          refine ⟨?_, idx', ha⟩
          intro hae; subst hae
          exact Finset.disjoint_left.mp
            (hV.cur_step_disj hinit_disj idx idx' j j (fun eq => h (Prod.mk.inj eq).1.symm))
            he ha
      · rintro ⟨hane, idx', ha⟩
        refine ⟨idx', ?_⟩
        by_cases h : idx' = idx
        · subst h; simp [hane, ha]
        · simp [h, ha]
    · simp only [hj1, hj2, ite_false, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨idx', ha⟩ <;> refine ⟨idx', ?_⟩
      · by_cases h : idx' = idx
        · subst h; simpa [hj1, hj2] using ha
        · simpa [h] using ha
      · by_cases h : idx' = idx
        · subst h; simpa [hj1, hj2] using ha
        · simpa [h] using ha

lemma shiftOneEdge_valid {V0 : Finset V} {base : Fin s → Finset (V × V)}
    {init : StepIdx → Fin s → Finset (V × V)} {st : TransferState V StepIdx s}
    (hV : ValidState V0 base init st)
    (hinit_disj : ∀ (idx1 idx2 : StepIdx) (j1 j2 : Fin s),
      (idx1, j1) ≠ (idx2, j2) → Disjoint (init idx1 j1) (init idx2 j2))
    {idx : StepIdx} {j_to j_from : Fin s} (hne : j_to ≠ j_from)
    {e : V × V} (he : e ∈ st.cur idx j_from)
    (he1 : isIso (curLayer base st j_to) e.1)
    (he2 : isIso (curLayer base st j_to) e.2)
    {midFlag : Fin s → ℕ}
    (hmidFlag : ∀ j : Fin s, midFlag j ≤ (if j = j_to then 1 else 0) + (if j = j_from then 1 else 0)) :
    ValidState V0 base init (shiftOneEdge st idx j_to j_from e midFlag) := by
  have he_noV0 := hV.hnoV0 idx j_from e he
  have he_ne_ends : e.1 ≠ e.2 := by
    intro heq
    have hlayer : e ∈ curLayer base st j_from :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, he⟩)
    have h1 : 1 ≤ dOut (curLayer base st j_from) e.1 :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨hlayer, rfl⟩⟩
    have h2 : 1 ≤ dIn (curLayer base st j_from) e.1 :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨hlayer, heq.symm⟩⟩
    have h3 := hV.hvdisj j_from e.1 he_noV0.1
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx' j1 j2 hjne
    dsimp only [shiftOneEdge]
    by_cases hidx : idx' = idx
    · rcases hidx with rfl; simp only [ite_true]
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have hmem_cur : ∀ j, a ∈ (if j = j_to then insert e (st.cur idx' j_to)
          else if j = j_from then (st.cur idx' j_from).erase e else st.cur idx' j) →
          (j = j_to ∧ a = e) ∨ (a ∈ st.cur idx' j ∧ ¬(j = j_from ∧ a = e)) := by
        intro j haj
        by_cases h1 : j = j_to
        · subst h1; simp only [ite_true, Finset.mem_insert] at haj
          exact haj.elim (fun h => Or.inl ⟨rfl, h⟩) (fun h => Or.inr ⟨h, fun c => hne c.1⟩)
        · by_cases h2 : j = j_from
          · subst h2; simp only [h1, ite_false, ite_true, Finset.mem_erase] at haj
            exact Or.inr ⟨haj.2, fun c => haj.1 c.2⟩
          · simp only [h1, h2, ite_false] at haj
            exact Or.inr ⟨haj, fun c => h2 c.1⟩
      rcases hmem_cur j1 ha1 with ⟨rfl, rfl⟩ | ⟨h1a, h1n⟩
      · rcases hmem_cur j2 ha2 with ⟨h2, _⟩ | ⟨h2a, h2n⟩
        · exact hjne h2.symm
        · have hj2_from : j2 = j_from := by
            by_contra hne2
            exact Finset.disjoint_left.mp (hV.hdisj idx' j_from j2 (Ne.symm hne2)) he h2a
          exact h2n ⟨hj2_from, rfl⟩
      · rcases hmem_cur j2 ha2 with ⟨rfl, rfl⟩ | ⟨h2a, _⟩
        · have hj1_from : j1 = j_from := by
            by_contra hne1
            exact Finset.disjoint_left.mp (hV.hdisj idx' j_from j1 (Ne.symm hne1)) he h1a
          exact h1n ⟨hj1_from, rfl⟩
        · exact Finset.disjoint_left.mp (hV.hdisj idx' j1 j2 hjne) h1a h2a
    · simp only [hidx, ite_false]; exact hV.hdisj idx' j1 j2 hjne
  · intro idx'
    dsimp only [shiftOneEdge]
    by_cases hidx : idx' = idx
    · rcases hidx with rfl; simp only [ite_true]
      rw [← hV.hunion idx']
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, haj⟩
        by_cases h1 : j = j_to
        · rcases h1 with rfl; simp only [ite_true, Finset.mem_insert] at haj
          exact haj.elim (fun h => ⟨j_from, h ▸ he⟩) (fun h => ⟨j, h⟩)
        · by_cases h2 : j = j_from
          · rcases h2 with rfl; simp only [h1, ite_false, ite_true, Finset.mem_erase] at haj
            exact ⟨j, haj.2⟩
          · simp only [h1, h2, ite_false] at haj; exact ⟨j, haj⟩
      · rintro ⟨j, haj⟩
        by_cases hae : a = e
        · subst hae; exact ⟨j_to, by simp⟩
        · refine ⟨j, ?_⟩
          by_cases h1 : j = j_to
          · subst h1; simp [haj]
          · by_cases h2 : j = j_from
            · subst h2; simp [h1, hae, haj]
            · simp [h1, h2, haj]
    · simp only [hidx, ite_false]; exact hV.hunion idx'
  · intro j v hv
    have hbu := shiftOneEdge_curBu_eq hV hinit_disj hne he midFlag j
    unfold curLayer
    rw [hbu]
    by_cases h1 : j = j_to
    · rcases h1 with rfl; simp only [ite_true]
      have hsub : base j ∪ insert e (curBu st j) ⊆ insert e (curLayer base st j) := by
        intro a ha
        rcases Finset.mem_union.mp ha with hb | hc
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hb)
        · rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hc')
      have hle := add_le_add (dOut_mono hsub v) (dIn_mono hsub v)
      have ho := dOut_insert_le (curLayer base st j) e v
      have hi := dIn_insert_le (curLayer base st j) e v
      by_cases hv1 : e.1 = v
      · rcases hv1 with rfl
        have hv2 : e.2 ≠ e.1 := Ne.symm he_ne_ends
        simp only [ite_true, hv2, ite_false, he1.1, he1.2] at ho hi
        omega
      · by_cases hv2 : e.2 = v
        · rcases hv2 with rfl
          simp only [hv1, ite_false, ite_true, he2.1, he2.2] at ho hi
          omega
        · simp only [hv1, hv2, ite_false] at ho hi
          have hprev := hV.hvdisj j v hv
          omega
    · by_cases h2 : j = j_from
      · rcases h2 with rfl; simp only [h1, ite_false, ite_true]
        have hsub : base j ∪ (curBu st j).erase e ⊆ curLayer base st j :=
          Finset.union_subset_union_right (Finset.erase_subset _ _)
        exact le_trans (add_le_add (dOut_mono hsub v) (dIn_mono hsub v)) (hV.hvdisj j v hv)
      · simp only [h1, h2, ite_false]
        exact hV.hvdisj j v hv
  · intro idx' j a ha
    dsimp only [shiftOneEdge] at ha
    by_cases hidx : idx' = idx
    · rcases hidx with rfl; simp only [ite_true] at ha
      by_cases h1 : j = j_to
      · rcases h1 with rfl; simp only [ite_true, Finset.mem_insert] at ha
        exact ha.elim (fun h => h ▸ he_noV0) (hV.hnoV0 idx' j a)
      · by_cases h2 : j = j_from
        · rcases h2 with rfl; simp only [h1, ite_false, ite_true, Finset.mem_erase] at ha
          exact hV.hnoV0 idx' j a ha.2
        · simp only [h1, h2, ite_false] at ha; exact hV.hnoV0 idx' j a ha
    · simp only [hidx, ite_false] at ha; exact hV.hnoV0 idx' j a ha
  · intro j
    rw [shiftOneEdge_curBu_eq hV hinit_disj hne he midFlag j]
    dsimp only [shiftOneEdge]
    by_cases h1 : j = j_to
    · rcases h1 with rfl; simp only [ite_true]
      have hsub : insert e (curBu st j) \ initBu init j ⊆
          insert e (curBu st j \ initBu init j) := by
        intro a ha
        rcases Finset.mem_sdiff.mp ha with ⟨ha1, ha2⟩
        rcases Finset.mem_insert.mp ha1 with rfl | ha1'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨ha1', ha2⟩)
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (hV.hmoveIn j) 1))
    · by_cases h2 : j = j_from
      · rcases h2 with rfl; simp only [h1, ite_false, ite_true, add_zero]
        exact le_trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) Finset.Subset.rfl))
          (hV.hmoveIn j)
      · simp only [h1, h2, ite_false, add_zero]; exact hV.hmoveIn j
  · intro j
    rw [shiftOneEdge_curBu_eq hV hinit_disj hne he midFlag j]
    dsimp only [shiftOneEdge]
    by_cases h1 : j = j_to
    · rcases h1 with rfl; simp only [ite_true, hne, ite_false, add_zero]
      exact le_trans (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert _ _)))
        (hV.hmoveOut j)
    · by_cases h2 : j = j_from
      · rcases h2 with rfl; simp only [h1, ite_false, ite_true]
        have hsub : initBu init j \ (curBu st j).erase e ⊆
            insert e (initBu init j \ curBu st j) := by
          intro a ha
          rcases Finset.mem_sdiff.mp ha with ⟨ha1, ha2⟩
          by_cases hae : a = e
          · subst hae; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨ha1, fun hc => ha2 (Finset.mem_erase.mpr ⟨hae, hc⟩)⟩)
        exact le_trans (Finset.card_le_card hsub)
          (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (hV.hmoveOut j) 1))
      · simp only [h1, h2, ite_false, add_zero]; exact hV.hmoveOut j
  · intro j
    dsimp only [shiftOneEdge]
    have h1 := hV.hmid_le j
    have h2 := hmidFlag j
    omega

lemma shiftOneEdge_curLayer_subset_of_ne {V0 : Finset V} {base : Fin s → Finset (V × V)}
    {init : StepIdx → Fin s → Finset (V × V)} {st : TransferState V StepIdx s}
    (hV : ValidState V0 base init st)
    (hinit_disj : ∀ (idx1 idx2 : StepIdx) (j1 j2 : Fin s),
      (idx1, j1) ≠ (idx2, j2) → Disjoint (init idx1 j1) (init idx2 j2))
    {idx : StepIdx} {j_to j_from : Fin s} (hne : j_to ≠ j_from)
    {e : V × V} (he : e ∈ st.cur idx j_from) (midFlag : Fin s → ℕ)
    {j : Fin s} (hj : j ≠ j_to) :
    curLayer base (shiftOneEdge st idx j_to j_from e midFlag) j ⊆ curLayer base st j := by
  unfold curLayer
  rw [shiftOneEdge_curBu_eq hV hinit_disj hne he midFlag j]
  by_cases h2 : j = j_from
  · subst h2; simp only [hj, ite_false, ite_true]
    exact Finset.union_subset_union_right (Finset.erase_subset _ _)
  · simp only [hj, h2, ite_false]; exact Finset.Subset.rfl

/-- **Module 4A Main Theorem**: Shifting one arc backward along each edge of a simple
augmenting path `p = [j_0, …, j_ℓ]` preserves `ValidState`, increases `|(cur idx j_0)|` by `+1`,
decreases `|(cur idx j_ℓ)|` by `-1`, preserves all other layer cardinalities, and increases
`movedIn`, `movedOut`, `midMoves` by at most `1, 1, 2` on path vertices (and `0` outside). -/
theorem shift_along_aug_path {V0 : Finset V} {base : Fin s → Finset (V × V)}
    {init : StepIdx → Fin s → Finset (V × V)}
    (hinit_disj : ∀ (idx1 idx2 : StepIdx) (j1 j2 : Fin s),
      (idx1, j1) ≠ (idx2, j2) → Disjoint (init idx1 j1) (init idx2 j2))
    {idx : StepIdx} {p : List (Fin s)} :
    ∀ {st : TransferState V StepIdx s},
      ValidState V0 base init st →
      (hP : IsAugPath base st idx p) →
      ∃ st' : TransferState V StepIdx s,
        ValidState V0 base init st' ∧
        (∀ idx' : StepIdx, idx' ≠ idx → st'.cur idx' = st.cur idx') ∧
        (st'.cur idx (p[0]'(by have := hP.2.1; omega))).card =
          (st.cur idx (p[0]'(by have := hP.2.1; omega))).card + 1 ∧
        1 ≤ (st.cur idx (p[p.length - 1]'(by have := hP.2.1; omega))).card ∧
        (st'.cur idx (p[p.length - 1]'(by have := hP.2.1; omega))).card =
          (st.cur idx (p[p.length - 1]'(by have := hP.2.1; omega))).card - 1 ∧
        (∀ j : Fin s, j ≠ p[0]'(by have := hP.2.1; omega) →
          j ≠ p[p.length - 1]'(by have := hP.2.1; omega) →
          (st'.cur idx j).card = (st.cur idx j).card) ∧
        (∀ j : Fin s, st'.movedIn j = st.movedIn j +
          (if j ∈ p ∧ j ≠ p[p.length - 1]'(by have := hP.2.1; omega) then 1 else 0)) ∧
        (∀ j : Fin s, st'.movedOut j = st.movedOut j +
          (if j ∈ p ∧ j ≠ p[0]'(by have := hP.2.1; omega) then 1 else 0)) ∧
        (∀ j : Fin s, st'.midMoves j = st.midMoves j +
          (if j ∈ p ∧ j ≠ p[0]'(by have := hP.2.1; omega) ∧
            j ≠ p[p.length - 1]'(by have := hP.2.1; omega) then 2 else 0)) ∧
        ∑ j : Fin s, st'.movedIn j = (∑ j : Fin s, st.movedIn j) + (p.length - 1) ∧
        ∑ j : Fin s, st'.movedOut j = (∑ j : Fin s, st.movedOut j) + (p.length - 1) := by
  induction p with
  | nil => intro st _ hP; exact absurd hP.2.1 (by simp)
  | cons j0 rest ih =>
    intro st hV hP
    cases rest with
    | nil => exact absurd hP.2.1 (by simp)
    | cons j1 tl =>
      rcases hP with ⟨hnodup, hlen, hedges⟩
      have hne01 : j0 ≠ j1 := by
        intro h; subst h
        have := List.nodup_cons.mp hnodup
        exact this.1 (by simp)
      have hcan0 : CanMove base st idx j1 j0 := hedges 0 (by simp)
      rcases hcan0 with ⟨e0, he0, he0_1, he0_2⟩
      have he0_not_j0 : e0 ∉ st.cur idx j0 := fun h =>
        Finset.disjoint_left.mp (hV.hdisj idx j1 j0 hne01.symm) he0 h
      cases tl with
      | nil =>
        -- Base case: path of length 2, `[j0, j1]`.
        let st1 := shiftOneEdge st idx j0 j1 e0 (fun _ => 0)
        have hV1 : ValidState V0 base init st1 :=
          shiftOneEdge_valid hV hinit_disj hne01 he0 he0_1 he0_2 (fun _ => by omega)
        refine ⟨st1, hV1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro idx' hne; funext j; simp [st1, shiftOneEdge, hne]
        · simp [st1, shiftOneEdge, Finset.card_insert_of_not_mem he0_not_j0]
        · exact Finset.card_pos.mpr ⟨e0, he0⟩
        · simp [st1, shiftOneEdge, hne01.symm, Finset.card_erase_of_mem he0]
        · intro j hj0 hj1
          simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_one_sub_one,
            List.getElem_cons_zero, List.getElem_cons_succ] at hj0 hj1
          simp [st1, shiftOneEdge, hj0, hj1]
        · intro j
          simp only [st1, shiftOneEdge, List.length_cons, List.length_nil, Nat.reduceAdd,
            Nat.add_one_sub_one, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
            List.not_mem_nil, or_false]
          by_cases hj : j = j0
          · rcases hj with rfl; simp [hne01]
          · by_cases hj1 : j = j1
            · rcases hj1 with rfl; simp [hne01.symm]
            · simp [hj, hj1]
        · intro j
          simp only [st1, shiftOneEdge, List.length_cons, List.length_nil, Nat.reduceAdd,
            Nat.add_one_sub_one, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil, or_false]
          by_cases hj : j = j1
          · rcases hj with rfl; simp [hne01.symm]
          · by_cases hj0 : j = j0
            · rcases hj0 with rfl; simp [hne01]
            · simp [hj, hj0]
        · intro j
          simp only [st1, shiftOneEdge, add_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
            Nat.add_one_sub_one, List.getElem_cons_zero, List.getElem_cons_succ, List.mem_cons,
            List.not_mem_nil, or_false]
          by_cases hj0 : j = j0 <;> by_cases hj1 : j = j1 <;> simp [hj0, hj1]
        · simp [st1, shiftOneEdge, Finset.sum_add_distrib]
        · simp [st1, shiftOneEdge, Finset.sum_add_distrib]
      | cons j2 tl2 =>
        -- Inductive step: shift edge `j1 → j0` first, then apply IH to `j1 :: j2 :: tl2`.
        let st1 := shiftOneEdge st idx j0 j1 e0 (fun j => if j = j1 then 1 else 0)
        have hV1 : ValidState V0 base init st1 :=
          shiftOneEdge_valid hV hinit_disj hne01 he0 he0_1 he0_2 (fun j => by
            by_cases h1 : j = j1 <;> by_cases h0 : j = j0 <;> simp [h1, h0])
        have hj0_not_rest : j0 ∉ (j1 :: j2 :: tl2) := (List.nodup_cons.mp hnodup).1
        have hP_rest : IsAugPath base st1 idx (j1 :: j2 :: tl2) := by
          refine ⟨(List.nodup_cons.mp hnodup).2, by simp, ?_⟩
          intro r hr
          have hcan_orig := hedges (r + 1) (by simpa using Nat.succ_lt_succ hr)
          rcases hcan_orig with ⟨er, her, her1, her2⟩
          have hr1_ne_j0 : (j1 :: j2 :: tl2)[r + 1]'hr ≠ j0 := fun h =>
            hj0_not_rest (h ▸ List.getElem_mem hr)
          have hr1_ne_j1 : (j1 :: j2 :: tl2)[r + 1]'hr ≠ j1 := by
            have hnodup_rest := (List.nodup_cons.mp hnodup).2
            intro h
            have h0eq : (j1 :: j2 :: tl2)[0]'(by simp) = (j1 :: j2 :: tl2)[r + 1]'hr := by
              simpa using h.symm
            have := (List.Nodup.getElem_inj_iff hnodup_rest).mp h0eq
            omega
          have hr_ne_j0 : (j1 :: j2 :: tl2)[r]'(Nat.lt_of_succ_lt hr) ≠ j0 := fun h =>
            hj0_not_rest (h ▸ List.getElem_mem (Nat.lt_of_succ_lt hr))
          refine ⟨er, ?_, ?_, ?_⟩
          · dsimp only [st1, shiftOneEdge]
            simp only [ite_true, hr1_ne_j0, hr1_ne_j1, ite_false]
            exact her
          · exact isIso_of_subset
              (shiftOneEdge_curLayer_subset_of_ne hV hinit_disj hne01 he0 _ hr_ne_j0) her1
          · exact isIso_of_subset
              (shiftOneEdge_curLayer_subset_of_ne hV hinit_disj hne01 he0 _ hr_ne_j0) her2
        obtain ⟨st', hV', hother, hcard_j1, hcard_a_ge, hcard_a, hcard_mid,
          hmIn, hmOut, hmMid, hsumIn, hsumOut⟩ := ih hV1 hP_rest
        set a := (j1 :: j2 :: tl2)[(j1 :: j2 :: tl2).length - 1]'(by simp) with ha_def
        have ha_eq : (j0 :: j1 :: j2 :: tl2)[(j0 :: j1 :: j2 :: tl2).length - 1]'(by simp) = a := by
          simp [ha_def]
        have hj0_ne_a : j0 ≠ a := fun h =>
          hj0_not_rest (h ▸ ha_def ▸ List.getElem_mem (by simp))
        have hj1_ne_a : j1 ≠ a := by
          have hnodup_rest := (List.nodup_cons.mp hnodup).2
          intro h
          have h0eq : (j1 :: j2 :: tl2)[0]'(by simp) =
              (j1 :: j2 :: tl2)[(j1 :: j2 :: tl2).length - 1]'(by simp) := by simpa [ha_def] using h
          have := (List.Nodup.getElem_inj_iff hnodup_rest).mp h0eq
          simp at this
        have hst1_j0_card : (st1.cur idx j0).card = (st.cur idx j0).card + 1 := by
          simp [st1, shiftOneEdge, Finset.card_insert_of_not_mem he0_not_j0]
        have hst1_j1_card : (st1.cur idx j1).card = (st.cur idx j1).card - 1 := by
          simp [st1, shiftOneEdge, hne01.symm, Finset.card_erase_of_mem he0]
        have hst_j1_ge1 : 1 ≤ (st.cur idx j1).card := Finset.card_pos.mpr ⟨e0, he0⟩
        have hst1_a_eq : st1.cur idx a = st.cur idx a := by
          dsimp only [st1, shiftOneEdge]
          simp only [ite_true, hj0_ne_a.symm, hj1_ne_a.symm, ite_false]
        let st'' : TransferState V StepIdx s :=
          { cur := st'.cur
            movedIn := st'.movedIn
            movedOut := st'.movedOut
            midMoves := fun j => st'.midMoves j + (if j = j1 then 1 else 0) }
        have hV'' : ValidState V0 base init st'' := by
          refine ⟨hV'.hdisj, hV'.hunion, hV'.hvdisj, hV'.hnoV0, hV'.hmoveIn, hV'.hmoveOut, ?_⟩
          intro j
          dsimp only [st'']
          by_cases hj1 : j = j1
          · rcases hj1 with rfl
            rw [hmMid j, hmIn j, hmOut j]
            simp only [st1, shiftOneEdge, List.getElem_cons_zero, ne_eq, not_true_eq_false,
              false_and, and_false, ite_false, add_zero, ite_true, hne01.symm, hj1_ne_a,
              List.mem_cons, true_or, and_self, not_false_eq_true]
            have := hV.hmid_le j
            omega
          · simp only [hj1, ite_false, add_zero]; exact hV'.hmid_le j
        refine ⟨st'', hV'', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro idx' hne
          change st'.cur idx' = st.cur idx'
          rw [hother idx' hne]
          funext j; simp [st1, shiftOneEdge, hne]
        · change (st'.cur idx j0).card = (st.cur idx j0).card + 1
          rw [hcard_mid j0 hne01 hj0_ne_a, hst1_j0_card]
        · rw [ha_eq, ← hst1_a_eq]; exact hcard_a_ge
        · change (st'.cur idx ((j0 :: j1 :: j2 :: tl2)[(j0 :: j1 :: j2 :: tl2).length - 1]'(by simp))).card = _
          rw [ha_eq, hcard_a, hst1_a_eq]
        · intro j hj0 hja
          simp only [List.getElem_cons_zero] at hj0
          rw [ha_eq] at hja
          change (st'.cur idx j).card = (st.cur idx j).card
          by_cases hj1 : j = j1
          · rcases hj1 with rfl
            have h1 := hcard_j1
            simp only [List.getElem_cons_zero] at h1
            rw [h1, hst1_j1_card]; omega
          · rw [hcard_mid j hj1 hja]
            simp [st1, shiftOneEdge, hj0, hj1]
        · intro j
          change st'.movedIn j = _
          rw [hmIn j, ha_eq]
          dsimp only [st1, shiftOneEdge]
          by_cases hj0 : j = j0
          · rcases hj0 with rfl; simp [hj0_not_rest, hj0_ne_a]
          · simp only [hj0, ite_false, add_zero, List.mem_cons, false_or]
        · intro j
          change st'.movedOut j = _
          rw [hmOut j]
          dsimp only [st1, shiftOneEdge]
          simp only [List.getElem_cons_zero]
          by_cases hj1 : j = j1
          · rcases hj1 with rfl; simp [hne01.symm]
          · by_cases hj0 : j = j0
            · rcases hj0 with rfl; simp [hj1, hj0_not_rest]
            · simp [hj1, hj0]
        · intro j
          dsimp only [st'']
          rw [hmMid j, ha_eq]
          dsimp only [st1, shiftOneEdge]
          simp only [List.getElem_cons_zero]
          by_cases hj1 : j = j1
          · rcases hj1 with rfl
            simp only [ite_true, ne_eq, not_true_eq_false, false_and, and_false, ite_false,
              add_zero, List.mem_cons, true_or, false_or, hne01.symm, hj1_ne_a, not_false_eq_true,
              and_self]
          · by_cases hj0 : j = j0
            · rcases hj0 with rfl; simp [hj1, hj0_not_rest]
            · simp [hj1, hj0]
        · change ∑ j : Fin s, st'.movedIn j = _
          rw [hsumIn]
          have h1 : ∑ j : Fin s, st1.movedIn j = (∑ j : Fin s, st.movedIn j) + 1 := by
            simp [st1, shiftOneEdge, Finset.sum_add_distrib]
          rw [h1]; simp; omega
        · change ∑ j : Fin s, st'.movedOut j = _
          rw [hsumOut]
          have h1 : ∑ j : Fin s, st1.movedOut j = (∑ j : Fin s, st.movedOut j) + 1 := by
            simp [st1, shiftOneEdge, Finset.sum_add_distrib]
          rw [h1]; simp; omega

end UnitPathShift

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb
