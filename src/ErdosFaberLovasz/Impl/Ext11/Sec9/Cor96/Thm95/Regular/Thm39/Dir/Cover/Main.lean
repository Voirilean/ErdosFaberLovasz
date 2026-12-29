import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirCoverAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Tillson.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Thm62.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirCoverAux

section CycleDegreeBounds

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma dOut_le_one_of_isDirHamiltonCycle {D C : Finset (V × V)}
    (hC : IsDirHamiltonCycle D C) (v : V) : dOut C v ≤ 1 := by
  rcases hC with ⟨hn, _, f, rfl⟩
  unfold dOut
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  rw [Finset.mem_filter, Finset.mem_image] at ha hb
  rcases ha with ⟨⟨i, _, rfl⟩, hia⟩
  rcases hb with ⟨⟨j, _, rfl⟩, hjb⟩
  simp only [dirCycleEdge] at hia hjb ⊢
  have hij : i = j := f.injective (hia.trans hjb.symm)
  subst hij
  rfl

private lemma dIn_le_one_of_isDirHamiltonCycle {D C : Finset (V × V)}
    (hC : IsDirHamiltonCycle D C) (v : V) : dIn C v ≤ 1 := by
  rcases hC with ⟨hn, _, f, rfl⟩
  unfold dIn
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  rw [Finset.mem_filter, Finset.mem_image] at ha hb
  rcases ha with ⟨⟨i, _, rfl⟩, hia⟩
  rcases hb with ⟨⟨j, _, rfl⟩, hjb⟩
  simp only [dirCycleEdge] at hia hjb ⊢
  have hmod : (⟨(i.1 + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩ : Fin (Fintype.card V)) =
      ⟨(j.1 + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩ :=
    f.injective (hia.trans hjb.symm)
  have hval : (i.1 + 1) % Fintype.card V = (j.1 + 1) % Fintype.card V :=
    congrArg Fin.val hmod
  have hij : i = j := by
    ext
    have hi := i.2
    have hj := j.2
    by_cases hi1 : i.1 + 1 < Fintype.card V <;> by_cases hj1 : j.1 + 1 < Fintype.card V
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hval; omega
    · have hj2 : j.1 + 1 = Fintype.card V := by omega
      rw [Nat.mod_eq_of_lt hi1, hj2, Nat.mod_self] at hval; omega
    · have hi2 : i.1 + 1 = Fintype.card V := by omega
      rw [hi2, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hval; omega
    · omega
  subst hij
  rfl

private lemma inNbrs_card_le_one_of_isDirHamiltonCycle {D C : Finset (V × V)}
    (hC : IsDirHamiltonCycle D C) (v : V) : (inNbrs C v).card ≤ 1 := by
  have hle : (inNbrs C v).card ≤ dIn C v := by
    unfold inNbrs dIn
    calc (Finset.univ.filter (fun u => (u, v) ∈ C)).card
        = ((Finset.univ.filter (fun u => (u, v) ∈ C)).image (fun u => (u, v))).card := by
            rw [Finset.card_image_of_injective]
            intro x y h; exact (Prod.mk.inj h).1
      _ ≤ (C.filter (fun a => a.2 = v)).card := by
            apply Finset.card_le_card
            intro a ha
            rw [Finset.mem_image] at ha
            rcases ha with ⟨u, hu, rfl⟩
            rw [Finset.mem_filter] at hu ⊢
            exact ⟨hu.2, rfl⟩
  exact hle.trans (dIn_le_one_of_isDirHamiltonCycle hC v)

private lemma dOut_sdiff_biUnion_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Finset (V × V)) (C : ι → Finset (V × V))
    (hC : ∀ i, IsDirHamiltonCycle D (C i)) (v : V) :
    dOut D v ≤ dOut (D \ Finset.univ.biUnion C) v + Fintype.card ι := by
  unfold dOut
  have hsub : D.filter (fun a => a.1 = v) ⊆
      (D \ Finset.univ.biUnion C).filter (fun a => a.1 = v) ∪
      (Finset.univ.biUnion C).filter (fun a => a.1 = v) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_sdiff]
    by_cases h : a ∈ Finset.univ.biUnion C
    · exact Or.inr ⟨h, ha.2⟩
    · exact Or.inl ⟨⟨ha.1, h⟩, ha.2⟩
  calc (D.filter (fun a => a.1 = v)).card
      ≤ ((D \ Finset.univ.biUnion C).filter (fun a => a.1 = v) ∪
          (Finset.univ.biUnion C).filter (fun a => a.1 = v)).card := Finset.card_le_card hsub
    _ ≤ ((D \ Finset.univ.biUnion C).filter (fun a => a.1 = v)).card +
          ((Finset.univ.biUnion C).filter (fun a => a.1 = v)).card := Finset.card_union_le _ _
    _ ≤ ((D \ Finset.univ.biUnion C).filter (fun a => a.1 = v)).card + Fintype.card ι := by
        apply Nat.add_le_add_left
        have hbi : (Finset.univ.biUnion C).filter (fun a => a.1 = v) =
            Finset.univ.biUnion (fun i => (C i).filter (fun a => a.1 = v)) := by
          ext a; simp [and_comm]
        rw [hbi]
        calc (Finset.univ.biUnion (fun i => (C i).filter (fun a => a.1 = v))).card
            ≤ ∑ i : ι, ((C i).filter (fun a => a.1 = v)).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum (fun i _ => dOut_le_one_of_isDirHamiltonCycle (hC i) v)
          _ = Fintype.card ι := by simp

private lemma dIn_sdiff_biUnion_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Finset (V × V)) (C : ι → Finset (V × V))
    (hC : ∀ i, IsDirHamiltonCycle D (C i)) (v : V) :
    dIn D v ≤ dIn (D \ Finset.univ.biUnion C) v + Fintype.card ι := by
  unfold dIn
  have hsub : D.filter (fun a => a.2 = v) ⊆
      (D \ Finset.univ.biUnion C).filter (fun a => a.2 = v) ∪
      (Finset.univ.biUnion C).filter (fun a => a.2 = v) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_sdiff]
    by_cases h : a ∈ Finset.univ.biUnion C
    · exact Or.inr ⟨h, ha.2⟩
    · exact Or.inl ⟨⟨ha.1, h⟩, ha.2⟩
  calc (D.filter (fun a => a.2 = v)).card
      ≤ ((D \ Finset.univ.biUnion C).filter (fun a => a.2 = v) ∪
          (Finset.univ.biUnion C).filter (fun a => a.2 = v)).card := Finset.card_le_card hsub
    _ ≤ ((D \ Finset.univ.biUnion C).filter (fun a => a.2 = v)).card +
          ((Finset.univ.biUnion C).filter (fun a => a.2 = v)).card := Finset.card_union_le _ _
    _ ≤ ((D \ Finset.univ.biUnion C).filter (fun a => a.2 = v)).card + Fintype.card ι := by
        apply Nat.add_le_add_left
        have hbi : (Finset.univ.biUnion C).filter (fun a => a.2 = v) =
            Finset.univ.biUnion (fun i => (C i).filter (fun a => a.2 = v)) := by
          ext a; simp [and_comm]
        rw [hbi]
        calc (Finset.univ.biUnion (fun i => (C i).filter (fun a => a.2 = v))).card
            ≤ ∑ i : ι, ((C i).filter (fun a => a.2 = v)).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum (fun i _ => dIn_le_one_of_isDirHamiltonCycle (hC i) v)
          _ = Fintype.card ι := by simp

private lemma inNbrs_inter_sdiff_biUnion_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Finset (V × V)) (C : ι → Finset (V × V))
    (hC : ∀ i, IsDirHamiltonCycle D (C i)) (v : V) (S : Finset V) :
    (inNbrs D v ∩ S).card ≤ (inNbrs (D \ Finset.univ.biUnion C) v ∩ S).card + Fintype.card ι := by
  have hsub : inNbrs D v ∩ S ⊆
      (inNbrs (D \ Finset.univ.biUnion C) v ∩ S) ∪ Finset.univ.biUnion (fun i => inNbrs (C i) v) := by
    intro u hu
    simp only [Finset.mem_inter, inNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion] at hu ⊢
    by_cases h : ∃ i, (u, v) ∈ C i
    · exact Or.inr h
    · exact Or.inl ⟨⟨hu.1, h⟩, hu.2⟩
  calc (inNbrs D v ∩ S).card
      ≤ ((inNbrs (D \ Finset.univ.biUnion C) v ∩ S) ∪
          Finset.univ.biUnion (fun i => inNbrs (C i) v)).card := Finset.card_le_card hsub
    _ ≤ (inNbrs (D \ Finset.univ.biUnion C) v ∩ S).card +
          (Finset.univ.biUnion (fun i => inNbrs (C i) v)).card := Finset.card_union_le _ _
    _ ≤ (inNbrs (D \ Finset.univ.biUnion C) v ∩ S).card + Fintype.card ι := by
        apply Nat.add_le_add_left
        calc (Finset.univ.biUnion (fun i => inNbrs (C i) v)).card
            ≤ ∑ i : ι, (inNbrs (C i) v).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum (fun i _ => inNbrs_card_le_one_of_isDirHamiltonCycle (hC i) v)
          _ = Fintype.card ι := by simp

end CycleDegreeBounds

section PathContraction

variable {V : Type} [Fintype V] [DecidableEq V]

private def keepEdge {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V)) (k : ℕ) : Prop :=
  ∃ hk : k + 1 < m, (q ⟨k, by omega⟩, q ⟨k + 1, hk⟩) ∈ Di

private instance {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V)) : DecidablePred (keepEdge q Di) :=
  fun k =>
    if h : k + 1 < m then
      if hmem : (q ⟨k, by omega⟩, q ⟨k + 1, h⟩) ∈ Di then
        isTrue ⟨h, hmem⟩
      else
        isFalse (fun ⟨_, hm⟩ => hmem hm)
    else
      isFalse (fun ⟨h', _⟩ => h h')

private def isStart {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V)) (k : ℕ) : Prop :=
  k < m ∧ (k = 0 ∨ ¬ keepEdge q Di (k - 1))

private instance {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V)) : DecidablePred (isStart q Di) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ ¬ _)))

private def runEnd {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V)) (k : ℕ) : ℕ :=
  if h : k + 1 < m ∧ keepEdge q Di k then runEnd q Di (k + 1) else k
termination_by m - k

private def runStart {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V)) (j : ℕ) : ℕ :=
  if h : 0 < j ∧ keepEdge q Di (j - 1) then runStart q Di (j - 1) else j
termination_by j

private lemma le_runEnd {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V)) (k : ℕ) :
    k ≤ runEnd q Di k := by
  unfold runEnd
  split_ifs with h
  · have := le_runEnd q Di (k + 1); omega
  · exact le_rfl
termination_by m - k

private lemma runEnd_lt {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V)) (k : ℕ) (hk : k < m) :
    runEnd q Di k < m := by
  unfold runEnd
  split_ifs with h
  · exact runEnd_lt q Di (k + 1) h.1
  · exact hk
termination_by m - k

private lemma keepEdge_of_between_runEnd {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V))
    (k j : ℕ) (hkj : k ≤ j) (hj : j < runEnd q Di k) :
    keepEdge q Di j := by
  unfold runEnd at hj
  split_ifs at hj with h
  · by_cases heq : k = j
    · subst heq; exact h.2
    · exact keepEdge_of_between_runEnd q Di (k + 1) j (by omega) hj
  · omega
termination_by m - k

private lemma not_keepEdge_runEnd {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V)) (k : ℕ) :
    ¬ keepEdge q Di (runEnd q Di k) := by
  unfold runEnd
  split_ifs with h
  · exact not_keepEdge_runEnd q Di (k + 1)
  · intro hk
    exact h ⟨hk.1, hk⟩
termination_by m - k

private lemma runEnd_eq_of_between {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V))
    (k j : ℕ) (hkj : k ≤ j) (hj : j ≤ runEnd q Di k) :
    runEnd q Di j = runEnd q Di k := by
  by_cases hje : j = runEnd q Di k
  · subst hje
    conv_lhs => unfold runEnd
    have hnk : ¬ (runEnd q Di k + 1 < m ∧ keepEdge q Di (runEnd q Di k)) :=
      fun h => not_keepEdge_runEnd q Di k h.2
    rw [dif_neg hnk]
  · have hlt : j < runEnd q Di k := by omega
    have hkj' : keepEdge q Di j := keepEdge_of_between_runEnd q Di k j hkj hlt
    conv_lhs => unfold runEnd
    rw [dif_pos ⟨hkj'.1, hkj'⟩]
    exact runEnd_eq_of_between q Di k (j + 1) (by omega) (by omega)
termination_by runEnd q Di k - j

private lemma isStart_inj_of_runEnd_eq {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V))
    {a b : ℕ} (ha : isStart q Di a) (hb : isStart q Di b)
    (heq : runEnd q Di a = runEnd q Di b) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : b ≤ runEnd q Di a := by rw [heq]; exact le_runEnd q Di b
    have hk : keepEdge q Di (b - 1) :=
      keepEdge_of_between_runEnd q Di a (b - 1) (by omega) (by omega)
    rcases hb.2 with rfl | hnk
    · omega
    · exact hnk hk
  · have hle : a ≤ runEnd q Di b := by rw [← heq]; exact le_runEnd q Di a
    have hk : keepEdge q Di (a - 1) :=
      keepEdge_of_between_runEnd q Di b (a - 1) (by omega) (by omega)
    rcases ha.2 with rfl | hnk
    · omega
    · exact hnk hk

private lemma runStart_le {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V)) (j : ℕ) :
    runStart q Di j ≤ j := by
  unfold runStart
  split_ifs with h
  · have := runStart_le q Di (j - 1); omega
  · exact le_rfl
termination_by j

private lemma isStart_runStart {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V))
    (j : ℕ) (hj : j < m) : isStart q Di (runStart q Di j) := by
  unfold runStart
  split_ifs with h
  · exact isStart_runStart q Di (j - 1) (by omega)
  · refine ⟨hj, ?_⟩
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    · exact Or.inr (fun hk => h ⟨by omega, hk⟩)
termination_by j

private lemma le_runEnd_runStart {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V)) (j : ℕ) :
    j ≤ runEnd q Di (runStart q Di j) := by
  unfold runStart
  split_ifs with h
  · have h1 := le_runEnd_runStart q Di (j - 1)
    have h2 : runEnd q Di (j - 1) = runEnd q Di (runStart q Di (j - 1)) :=
      runEnd_eq_of_between q Di (runStart q Di (j - 1)) (j - 1) (runStart_le q Di (j - 1)) h1
    rw [← h2]
    unfold runEnd
    have hlt : (j - 1) + 1 < m := by have := h.2.1; omega
    rw [dif_pos ⟨hlt, h.2⟩]
    have h3 := le_runEnd q Di ((j - 1) + 1)
    omega
  · exact le_runEnd q Di j
termination_by j

private lemma runStart_eq_of_between {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V))
    {a j : ℕ} (ha : isStart q Di a) (haj : a ≤ j) (hje : j ≤ runEnd q Di a) :
    runStart q Di j = a := by
  have h1 : runEnd q Di (runStart q Di j) = runEnd q Di j :=
    (runEnd_eq_of_between q Di (runStart q Di j) j (runStart_le q Di j) (le_runEnd_runStart q Di j)).symm
  have h2 : runEnd q Di j = runEnd q Di a := runEnd_eq_of_between q Di a j haj hje
  have hjm : j < m := lt_of_le_of_lt hje (runEnd_lt q Di a ha.1)
  exact isStart_inj_of_runEnd_eq q Di (isStart_runStart q Di j hjm) ha (h1.trans h2)

/-- List of vertices along the maximal kept run starting at `a`. -/
private def runList {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V))
    (a : ℕ) (ha : a < m) : List V :=
  (List.finRange (runEnd q Di a + 1 - a)).map (fun t =>
    q ⟨a + t.1, by
      have hre := runEnd_lt q Di a ha
      have ht := t.2
      omega⟩)

private lemma runList_ne_nil {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V))
    (a : ℕ) (ha : a < m) : runList q Di a ha ≠ [] := by
  unfold runList
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
  have := le_runEnd q Di a
  omega

private lemma runList_head {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V))
    (a : ℕ) (ha : a < m) :
    (runList q Di a ha).head (runList_ne_nil q Di a ha) = q ⟨a, ha⟩ := by
  rw [List.head_eq_getElem]
  simp [runList]

private lemma runList_getLast {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V))
    (a : ℕ) (ha : a < m) :
    (runList q Di a ha).getLast (runList_ne_nil q Di a ha) = q ⟨runEnd q Di a, runEnd_lt q Di a ha⟩ := by
  rw [List.getLast_eq_getElem]
  simp only [runList, List.getElem_map, List.getElem_finRange, List.length_map, List.length_finRange]
  congr 1
  ext
  dsimp
  have := le_runEnd q Di a
  omega

private lemma runList_nodup {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V))
    (a : ℕ) (ha : a < m) : (runList q Di a ha).Nodup := by
  unfold runList
  apply List.Nodup.map _ (List.nodup_finRange _)
  intro x y hxy
  have hfin := q.injective hxy
  have hval := congrArg Fin.val hfin
  ext; dsimp at hval; omega

private lemma mem_runList_iff {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V))
    (a : ℕ) (ha : a < m) (v : V) :
    v ∈ runList q Di a ha ↔ ∃ j : Fin m, a ≤ j.1 ∧ j.1 ≤ runEnd q Di a ∧ q j = v := by
  simp only [runList, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨a + t.1, by have := runEnd_lt q Di a ha; have := t.2; omega⟩, by dsimp; omega, ?_, rfl⟩
    dsimp; have := t.2; omega
  · rintro ⟨j, h1, h2, rfl⟩
    refine ⟨⟨j.1 - a, by omega⟩, ?_⟩
    congr 1; ext; dsimp; omega

private lemma runList_adj_mem {m : ℕ} (q : Fin m ↪ V) (Di : Finset (V × V))
    (a : ℕ) (ha : a < m) (r : ℕ) (hr : r + 1 < (runList q Di a ha).length) :
    ((runList q Di a ha)[r]'(by omega), (runList q Di a ha)[r + 1]'hr) ∈ Di := by
  simp only [runList, List.length_map, List.length_finRange] at hr
  simp only [runList, List.getElem_map, List.getElem_finRange]
  have hk : keepEdge q Di (a + r) :=
    keepEdge_of_between_runEnd q Di a (a + r) (by omega) (by omega)
  rcases hk with ⟨hlt, hmem⟩
  have hEq : (q ⟨a + r, by have := runEnd_lt q Di a ha; omega⟩,
      q ⟨a + (r + 1), by have := runEnd_lt q Di a ha; omega⟩) =
      (q ⟨a + r, by omega⟩, q ⟨a + r + 1, hlt⟩) :=
    Prod.ext rfl (congrArg q (Fin.ext (by dsimp; omega)))
  simpa only [hEq] using hmem

/-- Helper for adjacent pairs in a flattened list of non-empty lists. -/
private lemma flatMap_adj_mem {α β : Type} {P : β → β → Prop} (blocks : List α) (f : α → List β)
    (hne : ∀ x ∈ blocks, f x ≠ [])
    (hinner : ∀ x ∈ blocks, ∀ r (hr : r + 1 < (f x).length),
      P ((f x)[r]'(by omega)) ((f x)[r + 1]'hr))
    (hbetween : ∀ s (hs : s + 1 < blocks.length),
      P ((f (blocks[s]'(by omega))).getLast (hne _ (List.getElem_mem _)))
        ((f (blocks[s + 1]'hs)).head (hne _ (List.getElem_mem _))))
    (r : ℕ) (hr : r + 1 < (blocks.flatMap f).length) :
    P ((blocks.flatMap f)[r]'(by omega)) ((blocks.flatMap f)[r + 1]'hr) := by
  induction blocks generalizing r with
  | nil => simp at hr
  | cons b bs ih =>
    simp only [List.flatMap_cons] at hr ⊢
    have hb_ne : f b ≠ [] := hne b (by simp)
    by_cases h1 : r + 1 < (f b).length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact hinner b (by simp) r h1
    · by_cases h2 : r < (f b).length
      · have hreq : r = (f b).length - 1 := by omega
        rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
        have hidx0 : r + 1 - (f b).length = 0 := by omega
        cases bs with
        | nil => simp only [List.flatMap_nil, List.append_nil] at hr; omega
        | cons b' bs' =>
          have hb'_ne : f b' ≠ [] := hne b' (by simp)
          have hhead : ((b' :: bs').flatMap f)[r + 1 - (f b).length]'(by
              simp only [List.length_append] at hr; omega) =
              (f b').head hb'_ne := by
            simp only [hidx0, List.flatMap_cons]
            rw [List.getElem_append_left (List.length_pos_of_ne_nil hb'_ne), List.head_eq_getElem]
          rw [hhead]
          have hlast : (f b)[r]'h2 = (f b).getLast hb_ne := by
            rw [List.getLast_eq_getElem]; congr 1
          rw [hlast]
          exact hbetween 0 (by simp)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hidx : r + 1 - (f b).length = (r - (f b).length) + 1 := by omega
        simp only [hidx]
        exact ih
          (fun x hx => hne x (by simp [hx]))
          (fun x hx => hinner x (by simp [hx]))
          (fun s hs => hbetween (s + 1) (by simpa using hs))
          (r - (f b).length) (by simp only [List.length_append] at hr; omega)

private lemma flatMap_head {α β : Type} (blocks : List α) (f : α → List β)
    (hb : blocks ≠ []) (hne : ∀ x ∈ blocks, f x ≠ []) :
    (blocks.flatMap f).head (by
      cases blocks with
      | nil => exact (hb rfl).elim
      | cons b bs =>
        simp only [List.flatMap_cons]
        intro h
        exact hne b (by simp) (List.append_eq_nil_iff.mp h).1) =
    (f (blocks.head hb)).head (hne _ (List.head_mem hb)) := by
  cases blocks with
  | nil => exact (hb rfl).elim
  | cons b bs =>
    simp only [List.flatMap_cons, List.head_cons]
    exact List.head_append_of_ne_nil (hne b (by simp))

private lemma flatMap_getLast {α β : Type} (blocks : List α) (f : α → List β)
    (hb : blocks ≠ []) (hne : ∀ x ∈ blocks, f x ≠ []) :
    (blocks.flatMap f).getLast (by
      cases blocks with
      | nil => exact (hb rfl).elim
      | cons b bs =>
        simp only [List.flatMap_cons]
        intro h
        exact hne b (by simp) (List.append_eq_nil_iff.mp h).1) =
    (f (blocks.getLast hb)).getLast (hne _ (List.getLast_mem hb)) := by
  induction blocks with
  | nil => exact (hb rfl).elim
  | cons b bs ih =>
    cases bs with
    | nil => simp
    | cons b' bs' =>
      have hbs : b' :: bs' ≠ [] := List.cons_ne_nil _ _
      have hne' : ∀ x ∈ b' :: bs', f x ≠ [] := fun x hx => hne x (by simp [hx])
      have hfl_ne : f b' ++ bs'.flatMap f ≠ [] := by
        intro h
        exact hne b' (by simp) (List.append_eq_nil_iff.mp h).1
      simp only [List.flatMap_cons, List.getLast_cons hbs]
      rw [List.getLast_append_of_ne_nil hfl_ne]
      exact ih hbs hne'

/-- Sublist membership for adjacent pairs in a flattened list. -/
private lemma exists_adj_in_flatMap {α β : Type} (blocks : List α) (f : α → List β)
    {x : α} (hx : x ∈ blocks) {r : ℕ} (hr : r + 1 < (f x).length) :
    ∃ pos : ℕ, ∃ hpos : pos + 1 < (blocks.flatMap f).length,
      (blocks.flatMap f)[pos]'(by omega) = (f x)[r]'(by omega) ∧
      (blocks.flatMap f)[pos + 1]'hpos = (f x)[r + 1]'hr := by
  induction blocks with
  | nil => simp at hx
  | cons b bs ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · refine ⟨r, by simp only [List.flatMap_cons, List.length_append]; omega, ?_, ?_⟩
      · simp only [List.flatMap_cons]
        rw [List.getElem_append_left (by omega)]
      · simp only [List.flatMap_cons]
        rw [List.getElem_append_left hr]
    · rcases ih hx with ⟨pos, hpos, h1, h2⟩
      refine ⟨(f b).length + pos, by simp only [List.flatMap_cons, List.length_append]; omega, ?_, ?_⟩
      · simp only [List.flatMap_cons]
        rw [List.getElem_append_right (by omega)]
        simpa [Nat.add_sub_cancel_left] using h1
      · simp only [List.flatMap_cons]
        rw [List.getElem_append_right (by omega)]
        have : (f b).length + pos + 1 - (f b).length = pos + 1 := by omega
        simpa [this] using h2

/-- Expand a directed Hamilton cycle `f'` on a contracted vertex set `W` back into
a directed Hamilton cycle of `D` contained in `Di` and containing all internal run arcs. -/
private lemma expand_cycle_along_runs
    {W : Type} [Fintype W] [DecidableEq W]
    {D Di : Finset (V × V)} (hDi_sub : Di ⊆ D)
    (hn_ge3 : 3 ≤ Fintype.card V)
    (startV endV : W → V) (runListW : W → List V)
    (hrunListW_ne : ∀ x : W, runListW x ≠ [])
    (hrunListW_head : ∀ x : W, (runListW x).head (hrunListW_ne x) = startV x)
    (hrunListW_last : ∀ x : W, (runListW x).getLast (hrunListW_ne x) = endV x)
    (hrunListW_nodup : ∀ x : W, (runListW x).Nodup)
    (hrunListW_disj : ∀ x y : W, x ≠ y → ∀ v : V, v ∈ runListW x → v ∉ runListW y)
    (hrunListW_cover : ∀ v : V, ∃ x : W, v ∈ runListW x)
    (hrunListW_adj : ∀ (x : W) (idx : ℕ) (hidx : idx + 1 < (runListW x).length),
      ((runListW x)[idx]'(by omega), (runListW x)[idx + 1]'hidx) ∈ Di)
    (hn'_ge3 : 3 ≤ Fintype.card W)
    (f' : Fin (Fintype.card W) ≃ W)
    (hf'_edge : ∀ s : Fin (Fintype.card W),
      (endV (f' s), startV (f' ⟨(s.1 + 1) % Fintype.card W, Nat.mod_lt _ (by omega)⟩)) ∈ Di) :
    ∃ Cnew : Finset (V × V),
      IsDirHamiltonCycle D Cnew ∧
      Cnew ⊆ Di ∧
      (∀ (x : W) (idx : ℕ) (hidx : idx + 1 < (runListW x).length),
        ((runListW x)[idx]'(by omega), (runListW x)[idx + 1]'hidx) ∈ Cnew) := by
  let n' := Fintype.card W
  let blocks : List W := (List.finRange n').map f'
  have hblocks_len : blocks.length = n' := by simp [blocks]
  have hblocks_ne : blocks ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [blocks, List.length_map, List.length_finRange, List.length_nil] at hlen
    omega
  have hblocks_nodup : blocks.Nodup :=
    List.Nodup.map f'.injective (List.nodup_finRange n')
  have hblocks_get : ∀ (s : ℕ) (hs : s < blocks.length),
      blocks[s]'hs = f' ⟨s, by change s < n'; rw [← hblocks_len]; exact hs⟩ := by
    intro s hs
    simp only [blocks, List.getElem_map]
    rw [List.getElem_finRange]
    congr 1
  let L : List V := blocks.flatMap runListW
  have hL_nodup : L.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun x _ => hrunListW_nodup x, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab v hva hvb
    have hne : blocks[a]'ha ≠ blocks[b]'hb := by
      intro heq
      have : a = b := hblocks_nodup.getElem_inj_iff.mp heq
      omega
    exact hrunListW_disj _ _ hne v hva hvb
  have hL_mem : ∀ v : V, v ∈ L := by
    intro v
    rcases hrunListW_cover v with ⟨x, hx⟩
    rw [List.mem_flatMap]
    refine ⟨x, ?_, hx⟩
    simp only [blocks, List.mem_map, List.mem_finRange, true_and]
    exact ⟨f'.symm x, f'.apply_symm_apply x⟩
  have hL_len : L.length = Fintype.card V := by
    have h1 : L.toFinset = Finset.univ := by
      ext v; simp [hL_mem v]
    rw [← List.toFinset_card_of_nodup hL_nodup, h1, Finset.card_univ]
  let f_fun : Fin (Fintype.card V) → V := fun r => L[r.1]'(by rw [hL_len]; exact r.2)
  have hf_bij : Function.Bijective f_fun := by
    constructor
    · intro r1 r2 h
      exact Fin.ext (hL_nodup.getElem_inj_iff.mp h)
    · intro v
      rcases List.getElem_of_mem (hL_mem v) with ⟨idx, hidx, hval⟩
      exact ⟨⟨idx, by rw [← hL_len]; exact hidx⟩, hval⟩
  let f : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f_fun hf_bij
  let Cnew : Finset (V × V) := Finset.univ.image (dirCycleEdge (by omega : 0 < Fintype.card V) f)
  have hCnew_sub_Di : Cnew ⊆ Di := by
    intro a ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨r, _, rfl⟩
    simp only [dirCycleEdge, f, Equiv.ofBijective_apply, f_fun]
    by_cases hr1 : r.1 + 1 < Fintype.card V
    · have hmod : (r.1 + 1) % Fintype.card V = r.1 + 1 := Nat.mod_eq_of_lt hr1
      simp only [hmod]
      refine flatMap_adj_mem (P := fun u v => (u, v) ∈ Di) blocks runListW
        (fun x _ => hrunListW_ne x) (fun x _ idx hidx => hrunListW_adj x idx hidx) ?_
        r.1 (by rw [hL_len]; exact hr1)
      intro s hs
      have hs_lt : s + 1 < n' := by rw [← hblocks_len]; exact hs
      have h1 : blocks[s]'(by omega) = f' ⟨s, by omega⟩ := hblocks_get s (by omega)
      have h2 : blocks[s + 1]'hs = f' ⟨s + 1, hs_lt⟩ := hblocks_get (s + 1) hs
      rw [hrunListW_last, hrunListW_head, h1, h2]
      have hmod' : (s + 1) % Fintype.card W = s + 1 := Nat.mod_eq_of_lt hs_lt
      have he := hf'_edge ⟨s, by omega⟩
      simpa [hmod'] using he
    · have hreq : r.1 + 1 = Fintype.card V := by have := r.2; omega
      have hmod : (r.1 + 1) % Fintype.card V = 0 := by rw [hreq, Nat.mod_self]
      simp only [hmod]
      have hL_ne : L ≠ [] := by
        intro h; have := congrArg List.length h; simp [hL_len] at this; omega
      have hlast : L[r.1]'(by rw [hL_len]; exact r.2) = L.getLast hL_ne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hhead : L[0]'(by rw [hL_len]; omega) = L.head hL_ne := by
        rw [List.head_eq_getElem]
      rw [hlast, hhead]
      rw [flatMap_getLast blocks runListW hblocks_ne (fun x _ => hrunListW_ne x)]
      rw [flatMap_head blocks runListW hblocks_ne (fun x _ => hrunListW_ne x)]
      rw [hrunListW_last, hrunListW_head]
      have hbl_last : blocks.getLast hblocks_ne = f' ⟨n' - 1, by omega⟩ := by
        rw [List.getLast_eq_getElem, hblocks_get]
        congr 1; apply Fin.ext; simp [hblocks_len]
      have hbl_head : blocks.head hblocks_ne = f' ⟨0, by omega⟩ := by
        rw [List.head_eq_getElem, hblocks_get]
      rw [hbl_last, hbl_head]
      have he := hf'_edge ⟨n' - 1, by omega⟩
      have hmod' : (n' - 1 + 1) % Fintype.card W = 0 := by
        have : n' - 1 + 1 = Fintype.card W := by omega
        rw [this, Nat.mod_self]
      simpa [hmod'] using he
  refine ⟨Cnew, ⟨hn_ge3, hCnew_sub_Di.trans hDi_sub, f, rfl⟩, hCnew_sub_Di, ?_⟩
  intro x idx hidx
  have hx_blocks : x ∈ blocks := by
    simp only [blocks, List.mem_map, List.mem_finRange, true_and]
    exact ⟨f'.symm x, f'.apply_symm_apply x⟩
  rcases exists_adj_in_flatMap blocks runListW hx_blocks hidx with ⟨pos, hpos, h1, h2⟩
  have hpos_L : pos + 1 < L.length := hpos
  have hpos_lt : pos < Fintype.card V := by rw [← hL_len]; omega
  have hmod : (pos + 1) % Fintype.card V = pos + 1 := Nat.mod_eq_of_lt (by rw [← hL_len]; exact hpos_L)
  rw [Finset.mem_image]
  refine ⟨⟨pos, hpos_lt⟩, Finset.mem_univ _, ?_⟩
  simp only [dirCycleEdge, f, Equiv.ofBijective_apply, f_fun, hmod]
  exact Prod.ext h1 h2

set_option maxHeartbeats 800000 in
/-- One inductive step of Lemma 11.1: contract all remaining arcs along an injective
path `q : Fin m ↪ V`, apply `RobustOutExpanderHamiltonCycleStatement` on the contracted
digraph, and expand the resulting Hamilton cycle back to `D \ ⋃ Cprev`. -/
private lemma extend_path_to_hamilton_cycle
    {α ε ν τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hν0 : 0 < ν) (hντ : ν ≤ τ) (hτ1 : τ < 1)
    (hεα : ε ≤ α / 16) (hεν : ε ≤ ν / 16) (hτα : τ ≤ α / 2)
    {n0' : ℕ} (hn0'_ge3 : 3 ≤ n0')
    (hn0'_hc : ∀ n' : ℕ, n0' ≤ n' →
      ∀ {W : Type} [Fintype W] [DecidableEq W], Fintype.card W = n' →
      ∀ D' : Finset (W × W), IsLooplessDigraph D' →
        IsRobustOutExpander (ν - ε) (τ + 2 * ε) D' →
        (∀ w : W, (α - 2 * ε) * (n' : ℝ) ≤ (dOut D' w : ℝ) ∧
          (α - 2 * ε) * (n' : ℝ) ≤ (dIn D' w : ℝ)) →
        ∃ C' : Finset (W × W), IsDirHamiltonCycle D' C')
    {n : ℕ} (hn_card : Fintype.card V = n) (hn_ge3 : 3 ≤ n)
    (hn_large : (n0' : ℝ) ≤ (1 - ε) * (n : ℝ))
    {D : Finset (V × V)} (hloop : IsLooplessDigraph D)
    (hexp : IsRobustOutExpander ν τ D)
    (hdeg : ∀ v : V, α * (n : ℝ) ≤ (dOut D v : ℝ) ∧ α * (n : ℝ) ≤ (dIn D v : ℝ))
    {i : ℕ} (hi : (i : ℝ) ≤ ε * (n : ℝ))
    (Cprev : Fin i → Finset (V × V))
    (hCprev : ∀ j, IsDirHamiltonCycle D (Cprev j))
    {m : ℕ} (hm1 : 1 ≤ m) (hmε : (m : ℝ) ≤ ε * (n : ℝ))
    (q : Fin m ↪ V) :
    ∃ Cnew : Finset (V × V),
      IsDirHamiltonCycle D Cnew ∧
      (∀ j : Fin i, Disjoint Cnew (Cprev j)) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < m,
        (q ⟨k, by omega⟩, q ⟨k + 1, hk⟩) ∈ D \ Finset.univ.biUnion Cprev →
        (q ⟨k, by omega⟩, q ⟨k + 1, hk⟩) ∈ Cnew) := by
  classical
  let U : Finset (V × V) := Finset.univ.biUnion Cprev
  let Di : Finset (V × V) := D \ U
  let inV' : V → Prop := fun v =>
    (∀ j : Fin m, q j ≠ v) ∨ ∃ j : Fin m, q j = v ∧ isStart q Di j.1
  let W := { v : V // inV' v }
  letI : Fintype W := Subtype.fintype inV'
  letI : DecidableEq W := inferInstance
  let endV : W → V := fun x =>
    if h : ∃ j : Fin m, q j = x.1 then
      let j := Classical.choose h
      q ⟨runEnd q Di j.1, runEnd_lt q Di j.1 j.2⟩
    else x.1
  let runListW : W → List V := fun x =>
    if h : ∃ j : Fin m, q j = x.1 then
      let j := Classical.choose h
      runList q Di j.1 j.2
    else [x.1]
  have hrunListW_ne : ∀ x : W, runListW x ≠ [] := by
    intro x; simp only [runListW]
    split_ifs with h
    · exact runList_ne_nil q Di _ _
    · exact List.cons_ne_nil _ _
  have hrunListW_head : ∀ x : W, (runListW x).head (hrunListW_ne x) = x.1 := by
    intro x; simp only [runListW]
    split_ifs with h
    · rw [runList_head]; exact Classical.choose_spec h
    · rfl
  have hrunListW_last : ∀ x : W, (runListW x).getLast (hrunListW_ne x) = endV x := by
    intro x; simp only [runListW, endV]
    split_ifs with h
    · exact runList_getLast q Di _ _
    · rfl
  have hrunListW_nodup : ∀ x : W, (runListW x).Nodup := by
    intro x; simp only [runListW]
    split_ifs with h
    · exact runList_nodup q Di _ _
    · exact List.nodup_singleton _
  have h_isStart_of_mem : ∀ (x : W) (j : Fin m), q j = x.1 → isStart q Di j.1 := by
    intro x j hj
    rcases x.2 with hno | ⟨j', hj', hst⟩
    · exact (hno j hj).elim
    · have : j = j' := q.injective (hj.trans hj'.symm)
      subst this; exact hst
  have hendV_inj : Function.Injective endV := by
    intro x y hxy
    simp only [endV] at hxy
    split_ifs at hxy with hx hy hy'
    · have hfin := q.injective hxy
      have hval : runEnd q Di (Classical.choose hx).1 = runEnd q Di (Classical.choose hy).1 :=
        congrArg Fin.val hfin
      have hstx := h_isStart_of_mem x _ (Classical.choose_spec hx)
      have hsty := h_isStart_of_mem y _ (Classical.choose_spec hy)
      have heq : (Classical.choose hx).1 = (Classical.choose hy).1 :=
        isStart_inj_of_runEnd_eq q Di hstx hsty hval
      have hfin2 : Classical.choose hx = Classical.choose hy := Fin.ext heq
      apply Subtype.ext
      rw [← Classical.choose_spec hx, ← Classical.choose_spec hy, hfin2]
    · exfalso; exact hy ⟨⟨runEnd q Di (Classical.choose hx).1,
        runEnd_lt q Di (Classical.choose hx).1 (Classical.choose hx).2⟩, hxy⟩
    · exfalso; exact hx ⟨⟨runEnd q Di (Classical.choose hy').1,
        runEnd_lt q Di (Classical.choose hy').1 (Classical.choose hy').2⟩, hxy.symm⟩
    · exact Subtype.ext hxy
  have hrunListW_disj : ∀ x y : W, x ≠ y → ∀ v : V, v ∈ runListW x → v ∉ runListW y := by
    intro x y hxy v hvx hvy
    simp only [runListW] at hvx hvy
    split_ifs at hvx hvy with hx hy hy'
    · rw [mem_runList_iff] at hvx hvy
      rcases hvx with ⟨j1, h1a, h1b, rfl⟩
      rcases hvy with ⟨j2, h2a, h2b, hj2⟩
      have hjeq : j2 = j1 := q.injective hj2
      subst hjeq
      have hstx := h_isStart_of_mem x _ (Classical.choose_spec hx)
      have hsty := h_isStart_of_mem y _ (Classical.choose_spec hy)
      have hs1 := runStart_eq_of_between q Di hstx h1a h1b
      have hs2 := runStart_eq_of_between q Di hsty h2a h2b
      have hceq : Classical.choose hx = Classical.choose hy := Fin.ext (hs1.symm.trans hs2)
      apply hxy; apply Subtype.ext
      rw [← Classical.choose_spec hx, ← Classical.choose_spec hy, hceq]
    · rw [mem_runList_iff] at hvx
      simp only [List.mem_singleton] at hvy
      rcases hvx with ⟨j, _, _, rfl⟩
      exact hy ⟨j, hvy⟩
    · simp only [List.mem_singleton] at hvx
      rw [mem_runList_iff] at hvy
      rcases hvy with ⟨j, _, _, rfl⟩
      exact hx ⟨j, hvx⟩
    · simp only [List.mem_singleton] at hvx hvy
      exact hxy (Subtype.ext (hvx.symm.trans hvy))
  have hrunListW_cover : ∀ v : V, ∃ x : W, v ∈ runListW x := by
    intro v
    by_cases h : ∃ j : Fin m, q j = v
    · rcases h with ⟨j, rfl⟩
      have hst := isStart_runStart q Di j.1 j.2
      let a : Fin m := ⟨runStart q Di j.1, hst.1⟩
      let x : W := ⟨q a, Or.inr ⟨a, rfl, hst⟩⟩
      refine ⟨x, ?_⟩
      simp only [runListW]
      have hx : ∃ j' : Fin m, q j' = x.1 := ⟨a, rfl⟩
      rw [dif_pos hx]
      have hch : Classical.choose hx = a := q.injective (Classical.choose_spec hx)
      rw [mem_runList_iff]
      refine ⟨j, ?_, ?_, rfl⟩
      · rw [hch]; exact runStart_le q Di j.1
      · rw [hch]; exact le_runEnd_runStart q Di j.1
    · push_neg at h
      let x : W := ⟨v, Or.inl h⟩
      refine ⟨x, ?_⟩
      simp only [runListW]
      have hx : ¬ ∃ j : Fin m, q j = x.1 := by push_neg; exact h
      rw [dif_neg hx]
      simp [x]
  -- Cardinality of W
  let n' := Fintype.card W
  have hn'_le : n' ≤ n := by
    rw [← hn_card]
    exact Fintype.card_subtype_le inV'
  have hcard_not : (Finset.univ.filter (fun v : V => ¬ inV' v)).card ≤ m - 1 := by
    have hsub : (Finset.univ.filter (fun v : V => ¬ inV' v)) ⊆
        (Finset.univ.filter (fun j : Fin m => j.1 ≠ 0)).image q := by
      intro v hv
      rw [Finset.mem_filter] at hv
      have hnot := hv.2
      simp only [inV', not_or, not_forall, not_not, not_exists] at hnot
      rcases hnot.1 with ⟨j, rfl⟩
      rw [Finset.mem_image]
      refine ⟨j, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hj0
      exact hnot.2 j ⟨rfl, j.2, Or.inl hj0⟩
    calc (Finset.univ.filter (fun v : V => ¬ inV' v)).card
        ≤ ((Finset.univ.filter (fun j : Fin m => j.1 ≠ 0)).image q).card := Finset.card_le_card hsub
      _ = (Finset.univ.filter (fun j : Fin m => j.1 ≠ 0)).card := Finset.card_image_of_injective _ q.injective
      _ = m - 1 := by
          have h0 : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
          have hfilt : Finset.univ.filter (fun j : Fin m => j.1 ≠ 0) =
              Finset.univ.erase ⟨0, by omega⟩ := by
            ext j; simp [Fin.ext_iff]
          rw [hfilt, Finset.card_erase_of_mem h0, Finset.card_fin]
  have hsum_W : n' + (Finset.univ.filter (fun v : V => ¬ inV' v)).card = n := by
    rw [← hn_card]
    have h1 : n' = (Finset.univ.filter inV').card := Fintype.card_subtype inV'
    rw [h1]
    exact Finset.filter_card_add_filter_neg_card_eq_card inV'
  have hW_compl_le : n - n' ≤ m - 1 := by omega
  have hn'_ge : (1 - ε) * (n : ℝ) ≤ (n' : ℝ) := by
    have hnat : n ≤ n' + m := by omega
    have hreal : (n : ℝ) ≤ (n' : ℝ) + (m : ℝ) := by exact_mod_cast hnat
    linarith
  have hn0'_le_n' : n0' ≤ n' := by
    have : (n0' : ℝ) ≤ (n' : ℝ) := le_trans hn_large hn'_ge
    exact_mod_cast this
  -- Contracted digraph D' on W
  let D' : Finset (W × W) := Finset.univ.filter (fun a => a.1 ≠ a.2 ∧ (endV a.1, a.2.1) ∈ Di)
  have hD'_loop : IsLooplessDigraph D' := by
    intro a ha
    rw [Finset.mem_filter] at ha
    exact ha.2.1
  -- Semidegree bounds on D'
  have hD'_deg : ∀ w : W, (α - 2 * ε) * (n' : ℝ) ≤ (dOut D' w : ℝ) ∧
      (α - 2 * ε) * (n' : ℝ) ≤ (dIn D' w : ℝ) := by
    intro w
    have hα'_nn : 0 ≤ α - 2 * ε := by linarith
    have hn'_le_r : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'_le
    constructor
    · let outGood : Finset W := Finset.univ.filter (fun y : W => y ≠ w ∧ (endV w, y.1) ∈ Di)
      have hout_le : outGood.card ≤ dOut D' w := by
        unfold dOut
        calc outGood.card
            = (outGood.image (fun y => (w, y))).card := by
                rw [Finset.card_image_of_injective]
                intro x y h; exact (Prod.mk.inj h).2
          _ ≤ (D'.filter (fun a => a.1 = w)).card := by
                apply Finset.card_le_card
                intro a ha
                rw [Finset.mem_image] at ha
                rcases ha with ⟨y, hy, rfl⟩
                rw [Finset.mem_filter] at hy ⊢
                refine ⟨?_, rfl⟩
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _, hy.2.1.symm, hy.2.2⟩
      have hSout : dOut Di (endV w) ≤ outGood.card + (Finset.univ.filter (fun v : V => ¬ inV' v)).card + 1 := by
        let Sout : Finset V := (Di.filter (fun a => a.1 = endV w)).image Prod.snd
        have hSout_card : Sout.card = dOut Di (endV w) := by
          unfold dOut
          apply Finset.card_image_of_injOn
          intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_filter] at ha hb
          exact Prod.ext (ha.2.trans hb.2.symm) hab
        rw [← hSout_card]
        have hsub : Sout ⊆ outGood.image Subtype.val ∪
            (Finset.univ.filter (fun v : V => ¬ inV' v)) ∪ {w.1} := by
          intro v hv
          rw [Finset.mem_image] at hv
          rcases hv with ⟨a, ha, rfl⟩
          rw [Finset.mem_filter] at ha
          rw [Finset.mem_union, Finset.mem_union]
          by_cases hv_in : inV' a.2
          · by_cases hvw : a.2 = w.1
            · exact Or.inr (Finset.mem_singleton.mpr hvw)
            · left; left
              rw [Finset.mem_image]
              refine ⟨⟨a.2, hv_in⟩, ?_, rfl⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_, ?_⟩
              · intro heq; exact hvw (congrArg Subtype.val heq)
              · rw [← ha.2]; exact ha.1
          · left; right
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hv_in⟩
        calc Sout.card
            ≤ (outGood.image Subtype.val ∪ (Finset.univ.filter (fun v : V => ¬ inV' v)) ∪ {w.1}).card :=
                Finset.card_le_card hsub
          _ ≤ (outGood.image Subtype.val ∪ (Finset.univ.filter (fun v : V => ¬ inV' v))).card + 1 :=
                (Finset.card_union_le _ _).trans (by simp)
          _ ≤ (outGood.image Subtype.val).card + (Finset.univ.filter (fun v : V => ¬ inV' v)).card + 1 := by
                have := Finset.card_union_le (outGood.image Subtype.val)
                  (Finset.univ.filter (fun v : V => ¬ inV' v))
                omega
          _ = outGood.card + (Finset.univ.filter (fun v : V => ¬ inV' v)).card + 1 := by
                rw [Finset.card_image_of_injective _ Subtype.val_injective]
      have hd1 : dOut D (endV w) ≤ dOut Di (endV w) + i := by
        simpa [Di, U] using dOut_sdiff_biUnion_le D Cprev hCprev (endV w)
      have hd2 : dOut D (endV w) ≤ dOut D' w + i + m := by omega
      have hd2_r : (dOut D (endV w) : ℝ) ≤ (dOut D' w : ℝ) + (i : ℝ) + (m : ℝ) := by exact_mod_cast hd2
      have hd0 := (hdeg (endV w)).1
      nlinarith
    · let inGood : Finset W := Finset.univ.filter (fun x : W => x ≠ w ∧ (endV x, w.1) ∈ Di)
      have hin_le : inGood.card ≤ dIn D' w := by
        unfold dIn
        calc inGood.card
            = (inGood.image (fun x => (x, w))).card := by
                rw [Finset.card_image_of_injective]
                intro x y h; exact (Prod.mk.inj h).1
          _ ≤ (D'.filter (fun a => a.2 = w)).card := by
                apply Finset.card_le_card
                intro a ha
                rw [Finset.mem_image] at ha
                rcases ha with ⟨x, hx, rfl⟩
                rw [Finset.mem_filter] at hx ⊢
                refine ⟨?_, rfl⟩
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_univ _, hx.2.1, hx.2.2⟩
      have hSin : dIn Di w.1 ≤ inGood.card + (n - n') + 1 := by
        let Sin : Finset V := (Di.filter (fun a => a.2 = w.1)).image Prod.fst
        have hSin_card : Sin.card = dIn Di w.1 := by
          unfold dIn
          apply Finset.card_image_of_injOn
          intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_filter] at ha hb
          exact Prod.ext hab (ha.2.trans hb.2.symm)
        rw [← hSin_card]
        let endRange : Finset V := Finset.univ.image endV
        have hendRange_card : endRange.card = n' := by
          rw [Finset.card_image_of_injective _ hendV_inj, Finset.card_univ]
        have hcompl_card : (Finset.univ \ endRange).card = n - n' := by
          rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, hn_card, hendRange_card]
        have hsub : Sin ⊆ inGood.image endV ∪ (Finset.univ \ endRange) ∪ {endV w} := by
          intro u hu
          rw [Finset.mem_image] at hu
          rcases hu with ⟨a, ha, rfl⟩
          rw [Finset.mem_filter] at ha
          rw [Finset.mem_union, Finset.mem_union]
          by_cases hu_in : a.1 ∈ endRange
          · rw [Finset.mem_image] at hu_in
            rcases hu_in with ⟨x, _, hxu⟩
            by_cases hxw : x = w
            · subst hxw; exact Or.inr (Finset.mem_singleton.mpr hxu.symm)
            · left; left
              rw [Finset.mem_image]
              refine ⟨x, ?_, hxu⟩
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, hxw, ?_⟩
              rw [hxu, ← ha.2]; exact ha.1
          · left; right
            rw [Finset.mem_sdiff]
            exact ⟨Finset.mem_univ _, hu_in⟩
        calc Sin.card
            ≤ (inGood.image endV ∪ (Finset.univ \ endRange) ∪ {endV w}).card := Finset.card_le_card hsub
          _ ≤ (inGood.image endV ∪ (Finset.univ \ endRange)).card + 1 :=
                (Finset.card_union_le _ _).trans (by simp)
          _ ≤ (inGood.image endV).card + (Finset.univ \ endRange).card + 1 := by
                have := Finset.card_union_le (inGood.image endV) (Finset.univ \ endRange)
                omega
          _ = inGood.card + (n - n') + 1 := by
                rw [Finset.card_image_of_injective _ hendV_inj, hcompl_card]
      have hd1 : dIn D w.1 ≤ dIn Di w.1 + i := by
        simpa [Di, U] using dIn_sdiff_biUnion_le D Cprev hCprev w.1
      have hd2 : dIn D w.1 ≤ dIn D' w + i + m := by omega
      have hd2_r : (dIn D w.1 : ℝ) ≤ (dIn D' w : ℝ) + (i : ℝ) + (m : ℝ) := by exact_mod_cast hd2
      have hd0 := (hdeg w.1).2
      nlinarith
  -- Robust outexpansion of D'
  have hD'_exp : IsRobustOutExpander (ν - ε) (τ + 2 * ε) D' := by
    refine ⟨by linarith, by linarith, ?_⟩
    intro S' hS'_lo hS'_hi
    have hn'_le_r : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'_le
    have hν'_nn : 0 ≤ ν - ε := by linarith
    let S : Finset V := S'.image endV
    have hS_card : S.card = S'.card := Finset.card_image_of_injective _ hendV_inj
    have hS_lo : τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) := by
      rw [hn_card, hS_card]
      have h1 : τ * (n : ℝ) ≤ (τ + 2 * ε) * ((1 - ε) * (n : ℝ)) := by
        have : 0 ≤ ε * (2 - τ - 2 * ε) * (n : ℝ) := by
          have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        linarith
      have h2 : (τ + 2 * ε) * ((1 - ε) * (n : ℝ)) ≤ (τ + 2 * ε) * (n' : ℝ) := by
        have : 0 ≤ τ + 2 * ε := by linarith
        nlinarith
      linarith
    have hS_hi : (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) := by
      rw [hn_card, hS_card]
      have : 0 ≤ 1 - (τ + 2 * ε) := by linarith
      nlinarith
    have hRN_D := hexp.2.2 S hS_lo hS_hi
    rw [hn_card] at hRN_D
    let Y : Finset V := robustOutNbrs ν D S \ Finset.univ.image q
    have hY_card : (robustOutNbrs ν D S).card ≤ Y.card + m := by
      have hsub : robustOutNbrs ν D S ⊆ Y ∪ Finset.univ.image q := by
        intro v hv
        rw [Finset.mem_union, Finset.mem_sdiff]
        by_cases hq : v ∈ Finset.univ.image q
        · exact Or.inr hq
        · exact Or.inl ⟨hv, hq⟩
      calc (robustOutNbrs ν D S).card
          ≤ (Y ∪ Finset.univ.image q).card := Finset.card_le_card hsub
        _ ≤ Y.card + (Finset.univ.image q).card := Finset.card_union_le _ _
        _ = Y.card + m := by rw [Finset.card_image_of_injective _ q.injective, Finset.card_fin]
    let Y' : Finset W := Finset.univ.filter (fun y : W => y.1 ∈ Y)
    have hY'_eq : Y'.image Subtype.val = Y := by
      ext v
      simp only [Finset.mem_image, Y', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hv
        have hnotq : ∀ j : Fin m, q j ≠ v := by
          intro j hj
          have hmem : v ∈ Finset.univ.image q := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
          exact (Finset.mem_sdiff.mp hv).2 hmem
        exact ⟨⟨v, Or.inl hnotq⟩, hv, rfl⟩
    have hY'_card : Y'.card = Y.card := by
      rw [← hY'_eq, Finset.card_image_of_injective _ Subtype.val_injective]
    have hY'_sub : Y' ⊆ robustOutNbrs (ν - ε) D' S' := by
      intro y hy
      simp only [Y', Finset.mem_filter, Finset.mem_univ, true_and, Y, Finset.mem_sdiff,
        robustOutNbrs] at hy ⊢
      have hy_notq : ¬ ∃ j : Fin m, q j = y.1 := by
        rintro ⟨j, hj⟩
        exact hy.2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
      have hy_end : endV y = y.1 := by
        simp only [endV, dif_neg hy_notq]
      have hy_rn : ν * (n : ℝ) ≤ ((inNbrs D y.1 ∩ S).card : ℝ) := by
        rw [← hn_card]; exact hy.1
      have hdrop := inNbrs_inter_sdiff_biUnion_le D Cprev hCprev y.1 S
      simp only [Fintype.card_fin] at hdrop
      have hdrop_r : ((inNbrs D y.1 ∩ S).card : ℝ) ≤ ((inNbrs Di y.1 ∩ S).card : ℝ) + (i : ℝ) := by
        exact_mod_cast hdrop
      have hmap : (inNbrs Di y.1 ∩ S).card ≤ (inNbrs D' y ∩ S').card := by
        have hsub : inNbrs Di y.1 ∩ S ⊆ (inNbrs D' y ∩ S').image endV := by
          intro u hu
          rw [Finset.mem_inter] at hu
          rw [Finset.mem_image] at hu
          rcases hu with ⟨hu_in, ⟨x, hxS', rfl⟩⟩
          rw [Finset.mem_image]
          refine ⟨x, ?_, rfl⟩
          rw [Finset.mem_inter]
          refine ⟨?_, hxS'⟩
          simp only [inNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu_in ⊢
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, hu_in⟩
          intro hxy
          dsimp at hxy
          rw [hxy, hy_end] at hu_in
          exact hloop (y.1, y.1) (Finset.mem_sdiff.mp hu_in).1 rfl
        calc (inNbrs Di y.1 ∩ S).card
            ≤ ((inNbrs D' y ∩ S').image endV).card := Finset.card_le_card hsub
          _ = (inNbrs D' y ∩ S').card := Finset.card_image_of_injective _ hendV_inj
      have hmap_r : ((inNbrs Di y.1 ∩ S).card : ℝ) ≤ ((inNbrs D' y ∩ S').card : ℝ) := by
        exact_mod_cast hmap
      nlinarith
    have hcard_le : (Y'.card : ℝ) ≤ ((robustOutNbrs (ν - ε) D' S').card : ℝ) := by
      exact_mod_cast Finset.card_le_card hY'_sub
    have hY_card_r : ((robustOutNbrs ν D S).card : ℝ) ≤ (Y.card : ℝ) + (m : ℝ) := by
      exact_mod_cast hY_card
    rw [hY'_card] at hcard_le
    rw [hS_card] at hRN_D
    nlinarith
  -- Apply Theorem 6.2 to D'
  rcases hn0'_hc n' hn0'_le_n' rfl D' hD'_loop hD'_exp hD'_deg with ⟨C', hn'_ge3, hC'_sub, f', hC'_eq⟩
  -- Expand C' back to a Hamilton cycle of Di via `expand_cycle_along_runs`
  have hrunListW_adj : ∀ (x : W) (idx : ℕ) (hidx : idx + 1 < (runListW x).length),
      ((runListW x)[idx]'(by omega), (runListW x)[idx + 1]'hidx) ∈ Di := by
    intro x idx hidx
    simp only [runListW] at hidx ⊢
    split_ifs at hidx ⊢ with hx
    · exact runList_adj_mem q Di _ _ idx hidx
    · simp at hidx
  have hf'_edge : ∀ s : Fin (Fintype.card W),
      (endV (f' s), (f' ⟨(s.1 + 1) % Fintype.card W, Nat.mod_lt _ (by omega)⟩).1) ∈ Di := by
    intro s
    have hmemC' : dirCycleEdge (by omega : 0 < Fintype.card W) f' s ∈ C' := by
      rw [hC'_eq]
      exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
    have hmemD' : dirCycleEdge (by omega : 0 < Fintype.card W) f' s ∈ D' := hC'_sub hmemC'
    rw [Finset.mem_filter] at hmemD'
    exact hmemD'.2.2
  have hcard_ge3 : 3 ≤ Fintype.card V := by rw [hn_card]; exact hn_ge3
  rcases expand_cycle_along_runs (W := W) (D := D) (Di := Di) Finset.sdiff_subset hcard_ge3
    Subtype.val endV runListW hrunListW_ne hrunListW_head hrunListW_last hrunListW_nodup
    hrunListW_disj hrunListW_cover hrunListW_adj hn'_ge3 f' hf'_edge
    with ⟨Cnew, hCnew, hCnew_sub_Di, hCnew_run⟩
  refine ⟨Cnew, hCnew, ?_, ?_⟩
  · intro j
    rw [Finset.disjoint_left]
    intro a ha haC
    have haDi := hCnew_sub_Di ha
    exact (Finset.mem_sdiff.mp haDi).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, haC⟩)
  · intro k hk hmemDi
    have hkeep : keepEdge q Di k := ⟨hk, hmemDi⟩
    have hst := isStart_runStart q Di k (by omega)
    let a : Fin m := ⟨runStart q Di k, hst.1⟩
    let x : W := ⟨q a, Or.inr ⟨a, rfl, hst⟩⟩
    have hx_ex : ∃ j' : Fin m, q j' = x.1 := ⟨a, rfl⟩
    have hx_ch : Classical.choose hx_ex = a := q.injective (Classical.choose_spec hx_ex)
    have hka : a.1 ≤ k := runStart_le q Di k
    have hkre : k < runEnd q Di a.1 := by
      have hle : k ≤ runEnd q Di a.1 := le_runEnd_runStart q Di k
      by_contra hge
      have heq : k = runEnd q Di a.1 := by omega
      rw [heq] at hkeep
      exact not_keepEdge_runEnd q Di a.1 hkeep
    have hrl_eq : runListW x = runList q Di a.1 a.2 := by
      simp only [runListW, dif_pos hx_ex, hx_ch]
    have hidx_lt : (k - a.1) + 1 < (runListW x).length := by
      rw [hrl_eq]; simp only [runList, List.length_map, List.length_finRange]; omega
    have hval1 : (runListW x)[k - a.1]'(by omega) = q ⟨k, by omega⟩ := by
      simp only [hrl_eq, runList, List.getElem_map, List.getElem_finRange]
      congr 1; ext; dsimp; omega
    have hval2 : (runListW x)[(k - a.1) + 1]'hidx_lt = q ⟨k + 1, hk⟩ := by
      simp only [hrl_eq, runList, List.getElem_map, List.getElem_finRange]
      congr 1; ext; dsimp; omega
    have hmem := hCnew_run x (k - a.1) hidx_lt
    rwa [hval1, hval2] at hmem

set_option maxHeartbeats 400000 in
/-- Build `t` pairwise edge-disjoint directed Hamilton cycles covering a family of `t`
injective paths of length `≥ 1` and `≤ ε n`. -/
private lemma build_cycles_along_paths
    {α ε ν τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hν0 : 0 < ν) (hντ : ν ≤ τ) (hτ1 : τ < 1)
    (hεα : ε ≤ α / 16) (hεν : ε ≤ ν / 16) (hτα : τ ≤ α / 2)
    {n0' : ℕ} (hn0'_ge3 : 3 ≤ n0')
    (hn0'_hc : ∀ n' : ℕ, n0' ≤ n' →
      ∀ {W : Type} [Fintype W] [DecidableEq W], Fintype.card W = n' →
      ∀ D' : Finset (W × W), IsLooplessDigraph D' →
        IsRobustOutExpander (ν - ε) (τ + 2 * ε) D' →
        (∀ w : W, (α - 2 * ε) * (n' : ℝ) ≤ (dOut D' w : ℝ) ∧
          (α - 2 * ε) * (n' : ℝ) ≤ (dIn D' w : ℝ)) →
        ∃ C' : Finset (W × W), IsDirHamiltonCycle D' C')
    {n : ℕ} (hn_card : Fintype.card V = n) (hn_ge3 : 3 ≤ n)
    (hn_large : (n0' : ℝ) ≤ (1 - ε) * (n : ℝ))
    {D : Finset (V × V)} (hloop : IsLooplessDigraph D)
    (hexp : IsRobustOutExpander ν τ D)
    (hdeg : ∀ v : V, α * (n : ℝ) ≤ (dOut D v : ℝ) ∧ α * (n : ℝ) ≤ (dIn D v : ℝ))
    (t : ℕ) (ht : (t : ℝ) ≤ ε * (n : ℝ))
    (ms : Fin t → ℕ) (hms1 : ∀ i, 1 ≤ ms i) (hmsε : ∀ i, (ms i : ℝ) ≤ ε * (n : ℝ))
    (qs : ∀ i : Fin t, Fin (ms i) ↪ V) :
    ∃ C : Fin t → Finset (V × V),
      (∀ i, IsDirHamiltonCycle D (C i)) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      (∀ i : Fin t, ∀ k : ℕ, ∀ hk : k + 1 < ms i,
        (qs i ⟨k, by omega⟩, qs i ⟨k + 1, hk⟩) ∈ D →
        ∃ j : Fin t, (qs i ⟨k, by omega⟩, qs i ⟨k + 1, hk⟩) ∈ C j) := by
  -- Induct on prefix length `s ≤ t`
  suffices ∀ s : ℕ, ∀ hs : s ≤ t,
      ∃ C : Fin s → Finset (V × V),
        (∀ i, IsDirHamiltonCycle D (C i)) ∧
        (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
        (∀ i : Fin s, ∀ k : ℕ, ∀ hk : k + 1 < ms ⟨i.1, by omega⟩,
          (qs ⟨i.1, by omega⟩ ⟨k, by omega⟩, qs ⟨i.1, by omega⟩ ⟨k + 1, hk⟩) ∈ D →
          ∃ j : Fin s, (qs ⟨i.1, by omega⟩ ⟨k, by omega⟩, qs ⟨i.1, by omega⟩ ⟨k + 1, hk⟩) ∈ C j) by
    exact this t le_rfl
  intro s
  induction s with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ s ih =>
    intro hst
    rcases ih (by omega) with ⟨Cprev, hCprev, hdisj, hcov⟩
    have hs_le : (s : ℝ) ≤ ε * (n : ℝ) := by
      have : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : s ≤ t)
      linarith
    let idx : Fin t := ⟨s, by omega⟩
    rcases extend_path_to_hamilton_cycle hα0 hα1 hε0 hε1 hν0 hντ hτ1 hεα hεν hτα
      hn0'_ge3 hn0'_hc hn_card hn_ge3 hn_large hloop hexp hdeg hs_le Cprev hCprev
      (hms1 idx) (hmsε idx) (qs idx) with ⟨Cnew, hCnew, hCnew_disj, hCnew_cov⟩
    let C : Fin (s + 1) → Finset (V × V) := fun i =>
      if hi : i.1 < s then Cprev ⟨i.1, hi⟩ else Cnew
    refine ⟨C, ?_, ?_, ?_⟩
    · intro i
      dsimp only [C]
      split_ifs with hi
      · exact hCprev ⟨i.1, hi⟩
      · exact hCnew
    · intro i j hij
      dsimp only [C]
      split_ifs with hi hj hj'
      · refine hdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ ?_
        intro h
        exact hij (Fin.ext (congrArg (Fin.val : Fin s → ℕ) h))
      · exact (hCnew_disj ⟨i.1, hi⟩).symm
      · exact hCnew_disj ⟨j.1, hj'⟩
      · exfalso; exact hij (Fin.ext (by omega))
    · intro i k hk hmemD
      by_cases hi : i.1 < s
      · rcases hcov ⟨i.1, hi⟩ k hk hmemD with ⟨j, hj⟩
        refine ⟨⟨j.1, by omega⟩, ?_⟩
        dsimp only [C]
        rw [dif_pos j.2]
        exact hj
      · have his : i.1 = s := by omega
        have heq : (⟨i.1, by omega⟩ : Fin t) = idx := Fin.ext his
        have hstep : ∀ (it : Fin t) (hk' : k + 1 < ms it),
            (qs it ⟨k, by omega⟩, qs it ⟨k + 1, hk'⟩) ∈ D →
            it = idx →
            ∃ j : Fin (s + 1), (qs it ⟨k, by omega⟩, qs it ⟨k + 1, hk'⟩) ∈ C j := by
          rintro _ hk' hmemD' rfl
          by_cases hprev : (qs idx ⟨k, by omega⟩, qs idx ⟨k + 1, hk'⟩) ∈ Finset.univ.biUnion Cprev
          · rw [Finset.mem_biUnion] at hprev
            rcases hprev with ⟨j, _, hj⟩
            refine ⟨⟨j.1, by omega⟩, ?_⟩
            dsimp only [C]
            rw [dif_pos j.2]
            exact hj
          · refine ⟨⟨s, by omega⟩, ?_⟩
            dsimp only [C]
            rw [dif_neg (Nat.lt_irrefl s)]
            exact hCnew_cov k hk' (Finset.mem_sdiff.mpr ⟨hmemD', hprev⟩)
        exact hstep ⟨i.1, by omega⟩ hk hmemD heq

end PathContraction

theorem cover_edges : CoverEdgesStatement := by
  intro α ε ν τ hα0 hα1 hε0 hε1 hν0 hντ hτ1 hεα hεν hτα
  have hthm62 : RobustOutExpanderHamiltonCycleStatement :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Thm62.robust_outexpander_hamilton_cycle
  have htillson : TillsonDecompStatement :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Tillson.tillson_decomp
  rcases hthm62 (α - 2 * ε) (ν - ε) (τ + 2 * ε)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    with ⟨n0', hn0'_ge3, hn0'_hc⟩
  let n0 : ℕ := max 3 (max (Nat.ceil (42 / ε)) (Nat.ceil ((n0' : ℝ) / (1 - ε))))
  refine ⟨n0, le_max_left _ _, ?_⟩
  intro n hn V _ _ hn_card D hloop hexp hdeg V0 hV0
  have hn_ge3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have h42_le : (42 : ℝ) ≤ ε * (n : ℝ) := by
    have h1 : (Nat.ceil (42 / ε) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have h2 : 42 / ε ≤ (n : ℝ) := le_trans (Nat.le_ceil _) h1
    linarith [(div_le_iff₀ hε0).mp h2]
  have hn_large : (n0' : ℝ) ≤ (1 - ε) * (n : ℝ) := by
    have h1 : (Nat.ceil ((n0' : ℝ) / (1 - ε)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have h2 : (n0' : ℝ) / (1 - ε) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) h1
    have h1ε : 0 < 1 - ε := by linarith
    linarith [(div_le_iff₀ h1ε).mp h2]
  by_cases hV0_big : 8 ≤ V0.card
  · -- Case 1: |V0| ≥ 8 — use Tillson's decomposition of K_m into m directed Hamilton paths
    let m := V0.card
    rcases htillson m hV0_big with ⟨p, hp⟩
    let eV0 : Fin m ≃ { v : V // v ∈ V0 } := (Fintype.equivFinOfCardEq (Fintype.card_coe V0)).symm
    let qs : ∀ i : Fin m, Fin m ↪ V := fun i =>
      ⟨fun k => (eV0 (p i k)).1, fun a b h =>
        (p i).injective (eV0.injective (Subtype.ext h))⟩
    have hm1 : ∀ _i : Fin m, 1 ≤ m := fun _ => by omega
    have hmε : ∀ _i : Fin m, (m : ℝ) ≤ ε * (n : ℝ) := fun _ => hV0
    rcases build_cycles_along_paths hα0 hα1 hε0 hε1 hν0 hντ hτ1 hεα hεν hτα
      hn0'_ge3 hn0'_hc hn_card hn_ge3 hn_large hloop hexp hdeg m hV0
      (fun _ => m) hm1 hmε qs with ⟨C, hC, hdisj, hcov⟩
    refine ⟨m, hV0, C, hC, hdisj, ?_⟩
    intro u v hu hv huv
    have hne : u ≠ v := hloop (u, v) huv
    let x : Fin m := eV0.symm ⟨u, hu⟩
    let y : Fin m := eV0.symm ⟨v, hv⟩
    have hxy : x ≠ y := by
      intro h
      have := eV0.symm.injective h
      exact hne (congrArg Subtype.val this)
    rcases hp x y hxy with ⟨i, k, hk, hx, hy⟩
    have hq1 : qs i ⟨k, by omega⟩ = u := by
      simp only [qs, Function.Embedding.coeFn_mk, hx, x, Equiv.apply_symm_apply]
    have hq2 : qs i ⟨k + 1, hk⟩ = v := by
      simp only [qs, Function.Embedding.coeFn_mk, hy, y, Equiv.apply_symm_apply]
    have hmem' : (qs i ⟨k, by omega⟩, qs i ⟨k + 1, hk⟩) ∈ D := by rw [hq1, hq2]; exact huv
    rcases hcov i k hk hmem' with ⟨j, hj⟩
    rw [hq1, hq2] at hj
    exact ⟨j, hj⟩
  · -- Case 2: |V0| ≤ 7 — cover each arc of D[V0] individually (at most 42 arcs ≤ ε n)
    let DV0 : Finset (V × V) := D.filter (fun a => a.1 ∈ V0 ∧ a.2 ∈ V0)
    let t := DV0.card
    have ht_le_42 : t ≤ 42 := by
      have hsub : DV0 ⊆ (V0 ×ˢ V0).filter (fun a => a.1 ≠ a.2) := by
        intro a ha
        rw [Finset.mem_filter] at ha ⊢
        exact ⟨Finset.mem_product.mpr ha.2, hloop a ha.1⟩
      have hcard_le : DV0.card ≤ V0.card * V0.card := by
        calc DV0.card ≤ (V0 ×ˢ V0).card := Finset.card_le_card (hsub.trans (Finset.filter_subset _ _))
          _ = V0.card * V0.card := Finset.card_product V0 V0
      -- For V0.card ≤ 7, remove diagonal: |DV0| ≤ V0.card * (V0.card - 1) ≤ 7 * 6 = 42
      have hdiag : (V0 ×ˢ V0).filter (fun a => a.1 = a.2) = V0.image (fun v => (v, v)) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hu, _⟩, rfl⟩; exact ⟨u, hu, rfl, rfl⟩
        · rintro ⟨w, hw, rfl, rfl⟩; exact ⟨⟨hw, hw⟩, rfl⟩
      have hdiag_card : ((V0 ×ˢ V0).filter (fun a => a.1 = a.2)).card = V0.card := by
        rw [hdiag, Finset.card_image_of_injective]
        intro x y h; exact (Prod.mk.inj h).1
      have hsum := Finset.filter_card_add_filter_neg_card_eq_card (s := V0 ×ˢ V0) (fun a => a.1 = a.2)
      rw [hdiag_card, Finset.card_product] at hsum
      have hsub2 : DV0.card ≤ ((V0 ×ˢ V0).filter (fun a => ¬ a.1 = a.2)).card :=
        Finset.card_le_card hsub
      have h7 : V0.card ≤ 7 := by omega
      nlinarith
    have ht_le : (t : ℝ) ≤ ε * (n : ℝ) := by
      have : (t : ℝ) ≤ 42 := by exact_mod_cast ht_le_42
      linarith
    let eDV0 : Fin t ≃ { a : V × V // a ∈ DV0 } :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe DV0)).symm
    let qs : ∀ i : Fin t, Fin 2 ↪ V := fun i =>
      ⟨fun k => if k.1 = 0 then (eDV0 i).1.1 else (eDV0 i).1.2, by
        intro a b hab
        have hne : (eDV0 i).1.1 ≠ (eDV0 i).1.2 := hloop _ (Finset.mem_filter.mp (eDV0 i).2).1
        fin_cases a <;> fin_cases b <;> simp_all⟩
    have hm1 : ∀ _i : Fin t, 1 ≤ (2 : ℕ) := fun _ => by omega
    have hmε : ∀ _i : Fin t, ((2 : ℕ) : ℝ) ≤ ε * (n : ℝ) := fun _ => by
      have : ((2 : ℕ) : ℝ) ≤ 42 := by norm_num
      linarith
    rcases build_cycles_along_paths hα0 hα1 hε0 hε1 hν0 hντ hτ1 hεα hεν hτα
      hn0'_ge3 hn0'_hc hn_card hn_ge3 hn_large hloop hexp hdeg t ht_le
      (fun _ => 2) hm1 hmε qs with ⟨C, hC, hdisj, hcov⟩
    refine ⟨t, ht_le, C, hC, hdisj, ?_⟩
    intro u v hu hv huv
    have hmemDV0 : (u, v) ∈ DV0 := Finset.mem_filter.mpr ⟨huv, hu, hv⟩
    let i : Fin t := eDV0.symm ⟨(u, v), hmemDV0⟩
    have hi_eq : (eDV0 i).1 = (u, v) := by simp [i]
    have hq0 : qs i ⟨0, by omega⟩ = u := by simp [qs, hi_eq]
    have hq1 : qs i ⟨1, by omega⟩ = v := by simp [qs, hi_eq]
    have hmem' : (qs i ⟨0, by omega⟩, qs i ⟨1, by omega⟩) ∈ D := by rw [hq0, hq1]; exact huv
    rcases hcov i 0 (by omega) hmem' with ⟨j, hj⟩
    rw [hq0, hq1] at hj
    exact ⟨j, hj⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover
