import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Merge.Walks

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Merge

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

section PathAbsorb

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Existence of an arc in `G'` between two sufficiently large subsets `X ⊆ P.cl u` and `Y ⊆ P.cl w`
when `(u, w) ∈ reducedHighGraph ε d P G'`. -/
lemma exists_arc_of_reduced_edge
    {ε d : ℝ} {L m : ℕ} {P : EqualPartition V L m} {G' : Finset (V × V)}
    {u w : Fin L} {X Y : Finset V}
    (hε0 : 0 < ε) (hd : ε < d)
    (hR : (u, w) ∈ reducedHighGraph ε d P G')
    (hXsub : X ⊆ P.cl u) (hYsub : Y ⊆ P.cl w)
    (hXcard : ε * (m : ℝ) ≤ (X.card : ℝ))
    (hYcard : ε * (m : ℝ) ≤ (Y.card : ℝ))
    (hm_pos : 0 < m) :
    ∃ x ∈ X, ∃ y ∈ Y, (x, y) ∈ G' := by
  simp only [reducedHighGraph, Finset.mem_filter, Finset.mem_univ, true_and] at hR
  obtain ⟨_, hreg, hdens⟩ := hR
  have hXcard' : ε * ((P.cl u).card : ℝ) ≤ (X.card : ℝ) := by
    rw [EqualPartition.cl, P.hcard u]; exact hXcard
  have hYcard' : ε * ((P.cl w).card : ℝ) ≤ (Y.card : ℝ) := by
    rw [EqualPartition.cl, P.hcard w]; exact hYcard
  have hdiff := hreg X Y hXsub hYsub hXcard' hYcard'
  have hXY_dens : 0 < pairDensity G' X Y := by
    have h1 := (abs_le.mp hdiff).2
    linarith
  unfold pairDensity at hXY_dens
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hXpos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (mul_pos hε0 hm_posR) hXcard
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (mul_pos hε0 hm_posR) hYcard
  have hnum_pos : (0 : ℝ) < (pairArcCard G' X Y : ℝ) := by
    by_contra hle
    push_neg at hle
    have h0 : (pairArcCard G' X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hle (by positivity)
    linarith
  have hcard_pos : 0 < pairArcCard G' X Y := by exact_mod_cast hnum_pos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
  simp only [pairArcCard, Finset.mem_filter] at hp
  exact ⟨p.1, hp.2.1, p.2, hp.2.2, hp.1⟩

omit [Fintype V] in
/-- Helper: out-degree after inserting a single arc `(x, y)` not already in `F`. -/
lemma dOut_insert_of_not_mem (F : Finset (V × V)) (x y : V) (hxy : (x, y) ∉ F) (v : V) :
    dOut (insert (x, y) F) v = dOut F v + if v = x then 1 else 0 := by
  unfold dOut
  by_cases h : v = x
  · subst h
    rw [Finset.filter_insert]
    simp only [↓reduceIte]
    have hnot : (v, y) ∉ F.filter (fun a => a.1 = v) := fun hm => hxy (Finset.mem_filter.mp hm).1
    rw [Finset.card_insert_of_not_mem hnot]
  · rw [Finset.filter_insert]
    have hne : (x, y).1 ≠ v := Ne.symm h
    simp [hne, h]

omit [Fintype V] in
/-- Helper: in-degree after inserting a single arc `(x, y)` not already in `F`. -/
lemma dIn_insert_of_not_mem (F : Finset (V × V)) (x y : V) (hxy : (x, y) ∉ F) (v : V) :
    dIn (insert (x, y) F) v = dIn F v + if v = y then 1 else 0 := by
  unfold dIn
  by_cases h : v = y
  · subst h
    rw [Finset.filter_insert]
    simp only [↓reduceIte]
    have hnot : (x, v) ∉ F.filter (fun a => a.2 = v) := fun hm => hxy (Finset.mem_filter.mp hm).1
    rw [Finset.card_insert_of_not_mem hnot]
  · rw [Finset.filter_insert]
    have hne : (x, y).2 ≠ v := Ne.symm h
    simp [hne, h]

omit [Fintype V] in
/-- Helper: if `dOut F x = 0`, then `(x, y) ∉ F`. -/
lemma not_mem_of_dOut_eq_zero (F : Finset (V × V)) (x y : V) (h : dOut F x = 0) :
    (x, y) ∉ F := by
  intro hmem
  have : (x, y) ∈ F.filter (fun a => a.1 = x) := Finset.mem_filter.mpr ⟨hmem, rfl⟩
  have hpos : 0 < dOut F x := Finset.card_pos.mpr ⟨(x, y), this⟩
  omega

/-- State of the partial path-absorption and balancing subdigraph `F ⊆ G`. -/
structure AbsorbState {L : ℕ} (G : Finset (V × V)) (σ : Equiv.Perm (Fin L))
    (V' : Fin L → Finset V) where
  F : Finset (V × V)
  doneExc : Finset V
  usedOut : Finset V
  usedIn : Finset V
  hFsub : F ⊆ G
  hFloop : IsLooplessDigraph F
  hdoneSub : doneExc ⊆ Finset.univ \ Finset.univ.biUnion V'
  hOutSub : usedOut ⊆ Finset.univ.biUnion V'
  hInSub : usedIn ⊆ Finset.univ.biUnion V'
  hdisjUsed : Disjoint usedOut usedIn
  hdOut : ∀ v : V, dOut F v = if (v ∈ doneExc ∨ v ∈ usedOut) then 1 else 0
  hdIn : ∀ v : V, dIn F v = if (v ∈ doneExc ∨ v ∈ usedIn) then 1 else 0
  hbal : ∀ i : Fin L, (V' i ∩ usedOut).card = (V' (σ i) ∩ usedIn).card
  hreach : ∀ v : V, v ∈ doneExc ∨ v ∈ usedOut →
    ∃ t ∈ usedIn, Relation.ReflTransGen (fun x y => (x, y) ∈ F) v t

/-- Empty initial state. -/
def AbsorbState.empty {L : ℕ} (G : Finset (V × V)) (σ : Equiv.Perm (Fin L))
    (V' : Fin L → Finset V) : AbsorbState G σ V' where
  F := ∅
  doneExc := ∅
  usedOut := ∅
  usedIn := ∅
  hFsub := Finset.empty_subset _
  hFloop := fun _ h => (Finset.not_mem_empty _ h).elim
  hdoneSub := Finset.empty_subset _
  hOutSub := Finset.empty_subset _
  hInSub := Finset.empty_subset _
  hdisjUsed := Finset.disjoint_empty_left _
  hdOut := fun _ => by simp [dOut]
  hdIn := fun _ => by simp [dIn]
  hbal := fun _ => by simp
  hreach := fun _ h => by simp at h

/-- A slightly weaker state without `hbal`, used transiently while walking along a balancing chain. -/
structure UnbalState {L : ℕ} (G : Finset (V × V)) (V' : Fin L → Finset V) where
  F : Finset (V × V)
  doneExc : Finset V
  usedOut : Finset V
  usedIn : Finset V
  hFsub : F ⊆ G
  hFloop : IsLooplessDigraph F
  hdoneSub : doneExc ⊆ Finset.univ \ Finset.univ.biUnion V'
  hOutSub : usedOut ⊆ Finset.univ.biUnion V'
  hInSub : usedIn ⊆ Finset.univ.biUnion V'
  hdisjUsed : Disjoint usedOut usedIn
  hdOut : ∀ v : V, dOut F v = if (v ∈ doneExc ∨ v ∈ usedOut) then 1 else 0
  hdIn : ∀ v : V, dIn F v = if (v ∈ doneExc ∨ v ∈ usedIn) then 1 else 0
  hreach : ∀ v : V, v ∈ doneExc ∨ v ∈ usedOut →
    ∃ t ∈ usedIn, Relation.ReflTransGen (fun x y => (x, y) ∈ F) v t

/-- Add a single arc `(x, y) ∈ G` with `x ∈ V' u \ (usedOut ∪ usedIn)` and
`y ∈ V' w \ (usedOut ∪ usedIn)` (`x ≠ y`) to an `UnbalState`. -/
def UnbalState.addArc {L : ℕ} {G : Finset (V × V)} {V' : Fin L → Finset V}
    (st : UnbalState G V') {u w : Fin L} {x y : V}
    (hxV : x ∈ V' u) (hyV : y ∈ V' w)
    (hxNot : x ∉ st.usedOut ∪ st.usedIn) (hyNot : y ∉ st.usedOut ∪ st.usedIn)
    (hxy_ne : x ≠ y) (hxyG : (x, y) ∈ G) :
    UnbalState G V' := by
  have hxCore : x ∈ Finset.univ.biUnion V' := Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hxV⟩
  have hyCore : y ∈ Finset.univ.biUnion V' := Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, hyV⟩
  have hxNotDone : x ∉ st.doneExc := fun h => (Finset.mem_sdiff.mp (st.hdoneSub h)).2 hxCore
  have hyNotDone : y ∉ st.doneExc := fun h => (Finset.mem_sdiff.mp (st.hdoneSub h)).2 hyCore
  have hxNotOut : x ∉ st.usedOut := fun h => hxNot (Finset.mem_union_left _ h)
  have hxNotIn : x ∉ st.usedIn := fun h => hxNot (Finset.mem_union_right _ h)
  have hyNotOut : y ∉ st.usedOut := fun h => hyNot (Finset.mem_union_left _ h)
  have hyNotIn : y ∉ st.usedIn := fun h => hyNot (Finset.mem_union_right _ h)
  have hxyNotF : (x, y) ∉ st.F := not_mem_of_dOut_eq_zero st.F x y (by
    rw [st.hdOut x]; simp [hxNotDone, hxNotOut])
  refine
    { F := insert (x, y) st.F
      doneExc := st.doneExc
      usedOut := insert x st.usedOut
      usedIn := insert y st.usedIn
      hFsub := Finset.insert_subset hxyG st.hFsub
      hFloop := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | haF
        · exact hxy_ne
        · exact st.hFloop a haF
      hdoneSub := st.hdoneSub
      hOutSub := Finset.insert_subset hxCore st.hOutSub
      hInSub := Finset.insert_subset hyCore st.hInSub
      hdisjUsed := by
        rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
        refine ⟨?_, ?_, ?_⟩
        · simp [hxy_ne, hxNotIn]
        · exact hyNotOut
        · exact st.hdisjUsed
      hdOut := fun v => by
        rw [dOut_insert_of_not_mem st.F x y hxyNotF v, st.hdOut v]
        by_cases hvx : v = x
        · subst hvx; simp [hxNotDone, hxNotOut]
        · simp [hvx]
      hdIn := fun v => by
        rw [dIn_insert_of_not_mem st.F x y hxyNotF v, st.hdIn v]
        by_cases hvy : v = y
        · subst hvy; simp [hyNotDone, hyNotIn]
        · simp [hvy]
      hreach := fun v hv => by
        rcases hv with hdone | hout
        · obtain ⟨t, htIn, hrt⟩ := st.hreach v (Or.inl hdone)
          refine ⟨t, Finset.mem_insert_of_mem htIn, ?_⟩
          exact Relation.ReflTransGen.mono (fun _ _ h => Finset.mem_insert_of_mem h) hrt
        · rcases Finset.mem_insert.mp hout with rfl | hout'
          · exact ⟨y, Finset.mem_insert_self y _,
              Relation.ReflTransGen.single (Finset.mem_insert_self _ _)⟩
          · obtain ⟨t, htIn, hrt⟩ := st.hreach v (Or.inr hout')
            refine ⟨t, Finset.mem_insert_of_mem htIn, ?_⟩
            exact Relation.ReflTransGen.mono (fun _ _ h => Finset.mem_insert_of_mem h) hrt }

/-- Add a 2-arc path `s → v → t` absorbing an exceptional vertex `v ∈ Exc \ doneExc`
with `s ∈ V' a \ Used`, `t ∈ V' b \ Used`, `s ≠ t`. -/
def UnbalState.addExcPath {L : ℕ} {G : Finset (V × V)} {V' : Fin L → Finset V}
    (st : UnbalState G V') {a b : Fin L} {s v t : V}
    (hvExc : v ∈ Finset.univ \ Finset.univ.biUnion V') (hvNotDone : v ∉ st.doneExc)
    (hsV : s ∈ V' a) (htV : t ∈ V' b)
    (hsNot : s ∉ st.usedOut ∪ st.usedIn) (htNot : t ∉ st.usedOut ∪ st.usedIn)
    (hst_ne : s ≠ t) (hsvG : (s, v) ∈ G) (hvtG : (v, t) ∈ G) :
    UnbalState G V' := by
  have hsCore : s ∈ Finset.univ.biUnion V' := Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hsV⟩
  have htCore : t ∈ Finset.univ.biUnion V' := Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, htV⟩
  have hvNotCore : v ∉ Finset.univ.biUnion V' := (Finset.mem_sdiff.mp hvExc).2
  have hsv_ne : s ≠ v := fun h => hvNotCore (h ▸ hsCore)
  have hvt_ne : v ≠ t := fun h => hvNotCore (h ▸ htCore)
  have hsNotDone : s ∉ st.doneExc := fun h => (Finset.mem_sdiff.mp (st.hdoneSub h)).2 hsCore
  have htNotDone : t ∉ st.doneExc := fun h => (Finset.mem_sdiff.mp (st.hdoneSub h)).2 htCore
  have hvNotOut : v ∉ st.usedOut := fun h => hvNotCore (st.hOutSub h)
  have hvNotIn : v ∉ st.usedIn := fun h => hvNotCore (st.hInSub h)
  have hsNotOut : s ∉ st.usedOut := fun h => hsNot (Finset.mem_union_left _ h)
  have hsNotIn : s ∉ st.usedIn := fun h => hsNot (Finset.mem_union_right _ h)
  have htNotOut : t ∉ st.usedOut := fun h => htNot (Finset.mem_union_left _ h)
  have htNotIn : t ∉ st.usedIn := fun h => htNot (Finset.mem_union_right _ h)
  have hsvNotF : (s, v) ∉ st.F := not_mem_of_dOut_eq_zero st.F s v (by
    rw [st.hdOut s]; simp [hsNotDone, hsNotOut])
  have hvtNotF : (v, t) ∉ st.F := not_mem_of_dOut_eq_zero st.F v t (by
    rw [st.hdOut v]; simp [hvNotDone, hvNotOut])
  have hvtNotIns : (v, t) ∉ insert (s, v) st.F := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact hsv_ne (congrArg Prod.fst h).symm
    · exact hvtNotF h
  refine
    { F := insert (v, t) (insert (s, v) st.F)
      doneExc := insert v st.doneExc
      usedOut := insert s st.usedOut
      usedIn := insert t st.usedIn
      hFsub := Finset.insert_subset hvtG (Finset.insert_subset hsvG st.hFsub)
      hFloop := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp1
        · exact hvt_ne
        · rcases Finset.mem_insert.mp hp1 with rfl | hp2
          · exact hsv_ne
          · exact st.hFloop p hp2
      hdoneSub := Finset.insert_subset hvExc st.hdoneSub
      hOutSub := Finset.insert_subset hsCore st.hOutSub
      hInSub := Finset.insert_subset htCore st.hInSub
      hdisjUsed := by
        rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
        refine ⟨?_, ?_, ?_⟩
        · simp [hst_ne, hsNotIn]
        · exact htNotOut
        · exact st.hdisjUsed
      hdOut := fun u => by
        rw [dOut_insert_of_not_mem _ v t hvtNotIns u,
            dOut_insert_of_not_mem st.F s v hsvNotF u, st.hdOut u]
        by_cases huv : u = v
        · subst huv; simp [hsv_ne.symm, hvNotDone, hvNotOut]
        · by_cases hus : u = s
          · subst hus; simp [hsv_ne, hsNotDone, hsNotOut]
          · simp [huv, hus]
      hdIn := fun u => by
        rw [dIn_insert_of_not_mem _ v t hvtNotIns u,
            dIn_insert_of_not_mem st.F s v hsvNotF u, st.hdIn u]
        by_cases hut : u = t
        · subst hut; simp [hvt_ne.symm, htNotDone, htNotIn]
        · by_cases huv : u = v
          · subst huv; simp [hvt_ne, hvNotDone, hvNotIn]
          · simp [hut, huv]
      hreach := fun u hu => by
        rcases hu with hdone | hout
        · rcases Finset.mem_insert.mp hdone with rfl | hdone'
          · exact ⟨t, Finset.mem_insert_self t _,
              Relation.ReflTransGen.single (Finset.mem_insert_self _ _)⟩
          · obtain ⟨t0, ht0In, hrt⟩ := st.hreach u (Or.inl hdone')
            refine ⟨t0, Finset.mem_insert_of_mem ht0In, ?_⟩
            exact Relation.ReflTransGen.mono
              (fun _ _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)) hrt
        · rcases Finset.mem_insert.mp hout with rfl | hout'
          · refine ⟨t, Finset.mem_insert_self t _, ?_⟩
            exact Relation.ReflTransGen.trans
              (Relation.ReflTransGen.single (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
              (Relation.ReflTransGen.single (Finset.mem_insert_self _ _))
          · obtain ⟨t0, ht0In, hrt⟩ := st.hreach u (Or.inr hout')
            refine ⟨t0, Finset.mem_insert_of_mem ht0In, ?_⟩
            exact Relation.ReflTransGen.mono
              (fun _ _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)) hrt }

lemma UnbalState.addExcPath_F {L : ℕ} {G : Finset (V × V)} {V' : Fin L → Finset V}
    (st : UnbalState G V') {a b : Fin L} {s v t : V}
    (hvExc : v ∈ Finset.univ \ Finset.univ.biUnion V') (hvNotDone : v ∉ st.doneExc)
    (hsV : s ∈ V' a) (htV : t ∈ V' b)
    (hsNot : s ∉ st.usedOut ∪ st.usedIn) (htNot : t ∉ st.usedOut ∪ st.usedIn)
    (hst_ne : s ≠ t) (hsvG : (s, v) ∈ G) (hvtG : (v, t) ∈ G) :
    (st.addExcPath hvExc hvNotDone hsV htV hsNot htNot hst_ne hsvG hvtG).F =
      insert (v, t) (insert (s, v) st.F) := rfl

lemma UnbalState.addExcPath_doneExc {L : ℕ} {G : Finset (V × V)} {V' : Fin L → Finset V}
    (st : UnbalState G V') {a b : Fin L} {s v t : V}
    (hvExc : v ∈ Finset.univ \ Finset.univ.biUnion V') (hvNotDone : v ∉ st.doneExc)
    (hsV : s ∈ V' a) (htV : t ∈ V' b)
    (hsNot : s ∉ st.usedOut ∪ st.usedIn) (htNot : t ∉ st.usedOut ∪ st.usedIn)
    (hst_ne : s ≠ t) (hsvG : (s, v) ∈ G) (hvtG : (v, t) ∈ G) :
    (st.addExcPath hvExc hvNotDone hsV htV hsNot htNot hst_ne hsvG hvtG).doneExc =
      insert v st.doneExc := rfl

lemma UnbalState.addExcPath_usedOut {L : ℕ} {G : Finset (V × V)} {V' : Fin L → Finset V}
    (st : UnbalState G V') {a b : Fin L} {s v t : V}
    (hvExc : v ∈ Finset.univ \ Finset.univ.biUnion V') (hvNotDone : v ∉ st.doneExc)
    (hsV : s ∈ V' a) (htV : t ∈ V' b)
    (hsNot : s ∉ st.usedOut ∪ st.usedIn) (htNot : t ∉ st.usedOut ∪ st.usedIn)
    (hst_ne : s ≠ t) (hsvG : (s, v) ∈ G) (hvtG : (v, t) ∈ G) :
    (st.addExcPath hvExc hvNotDone hsV htV hsNot htNot hst_ne hsvG hvtG).usedOut =
      insert s st.usedOut := rfl

lemma UnbalState.addExcPath_usedIn {L : ℕ} {G : Finset (V × V)} {V' : Fin L → Finset V}
    (st : UnbalState G V') {a b : Fin L} {s v t : V}
    (hvExc : v ∈ Finset.univ \ Finset.univ.biUnion V') (hvNotDone : v ∉ st.doneExc)
    (hsV : s ∈ V' a) (htV : t ∈ V' b)
    (hsNot : s ∉ st.usedOut ∪ st.usedIn) (htNot : t ∉ st.usedOut ∪ st.usedIn)
    (hst_ne : s ≠ t) (hsvG : (s, v) ∈ G) (hvtG : (v, t) ∈ G) :
    (st.addExcPath hvExc hvNotDone hsV htV hsNot htNot hst_ne hsvG hvtG).usedIn =
      insert t st.usedIn := rfl

/-- Walk along a `Nodup` right-shifted chain `w` (`(u, σ v) ∈ R`), adding one arc `(x_q, y_q) ∈ G'`
per consecutive pair `(u, v)` of `w` from `V' u \ Used` to `V' (σ v) \ Used`.
Returns the new `UnbalState` with exact cluster-count updates. -/
lemma add_right_shift_walk
    {ε d : ℝ} {L m : ℕ} {P : EqualPartition V L m} {G G' : Finset (V × V)}
    {σ : Equiv.Perm (Fin L)} {V' : Fin L → Finset V}
    (hε0 : 0 < ε) (hd : ε < d) (hm_pos : 0 < m)
    (hG'sub : G' ⊆ G) (hG'loop : IsLooplessDigraph G')
    (hV'sub : ∀ i : Fin L, V' i ⊆ P.cl i)
    (hV'disj : ∀ i j : Fin L, i ≠ j → Disjoint (V' i) (V' j))
    (w : List (Fin L)) (hnodup : w.Nodup)
    (hchain : w.Chain' (fun u v => (u, σ v) ∈ reducedHighGraph ε d P G'))
    (st : UnbalState G V')
    (hroom : ∀ i : Fin L, i ∈ w →
      ε * (m : ℝ) + (w.length : ℝ) + 2 ≤ ((V' i \ (st.usedOut ∪ st.usedIn)).card : ℝ) ∧
      ε * (m : ℝ) + (w.length : ℝ) + 2 ≤ ((V' (σ i) \ (st.usedOut ∪ st.usedIn)).card : ℝ)) :
    ∀ a b : Fin L, w.head? = some a → w.getLast? = some b →
    ∃ st' : UnbalState G V',
      st.F ⊆ st'.F ∧
      st'.doneExc = st.doneExc ∧
      (st'.usedOut ∪ st'.usedIn).card ≤ (st.usedOut ∪ st.usedIn).card + 2 * (w.length - 1) ∧
      (∀ i : Fin L,
        (V' i ∩ st'.usedOut).card =
          (V' i ∩ st.usedOut).card + (if i ∈ w ∧ i ≠ b then 1 else 0)) ∧
      (∀ i : Fin L,
        (V' (σ i) ∩ st'.usedIn).card =
          (V' (σ i) ∩ st.usedIn).card + (if i ∈ w ∧ i ≠ a then 1 else 0)) ∧
      (∀ i : Fin L, i ∉ w → V' i ∩ st'.usedOut = V' i ∩ st.usedOut) ∧
      (∀ i : Fin L, i ∉ w → V' (σ i) ∩ st'.usedIn = V' (σ i) ∩ st.usedIn) := by
  induction w generalizing st with
  | nil =>
    intro a b hh; simp at hh
  | cons a t ih =>
    intro a' b hh hl
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      refine ⟨st, Finset.Subset.rfl, rfl, by simp, ?_, ?_, ?_, ?_⟩
      · intro i; simp
      · intro i; simp
      · intro i _; rfl
      · intro i _; rfl
    | cons v rest =>
      have huvR : (a, σ v) ∈ reducedHighGraph ε d P G' := (List.chain_cons.mp hchain).1
      have hchain_tail : (v :: rest).Chain' (fun x y => (x, σ y) ∈ reducedHighGraph ε d P G') :=
        List.Chain'.tail hchain
      have hnodup_a : a ∉ (v :: rest) := (List.nodup_cons.mp hnodup).1
      have hnodup_tail : (v :: rest).Nodup := (List.nodup_cons.mp hnodup).2
      have ha_ne_v : a ≠ v := fun h => hnodup_a (h ▸ List.mem_cons_self _ _)
      have ha_room := (hroom a (List.mem_cons_self _ _)).1
      have hv_room := (hroom v (List.mem_cons_of_mem _ (List.mem_cons_self _ _))).2
      have hXa : ε * (m : ℝ) ≤ ((V' a \ (st.usedOut ∪ st.usedIn)).card : ℝ) := by
        have : (0 : ℝ) ≤ ((a :: v :: rest).length : ℝ) := Nat.cast_nonneg _
        linarith
      have hYv : ε * (m : ℝ) ≤ ((V' (σ v) \ (st.usedOut ∪ st.usedIn)).card : ℝ) := by
        have : (0 : ℝ) ≤ ((a :: v :: rest).length : ℝ) := Nat.cast_nonneg _
        linarith
      obtain ⟨x, hx, y, hy, hxyG'⟩ := exists_arc_of_reduced_edge hε0 hd huvR
        (Finset.sdiff_subset.trans (hV'sub a))
        (Finset.sdiff_subset.trans (hV'sub (σ v)))
        hXa hYv hm_pos
      rw [Finset.mem_sdiff] at hx hy
      have hxy_ne : x ≠ y := hG'loop (x, y) hxyG'
      let st1 := st.addArc hx.1 hy.1 hx.2 hy.2 hxy_ne (hG'sub hxyG')
      have hst1_used : st1.usedOut ∪ st1.usedIn = insert x (insert y (st.usedOut ∪ st.usedIn)) := by
        ext z
        simp only [st1, UnbalState.addArc, Finset.mem_union, Finset.mem_insert]
        tauto
      have hst1_card : (st1.usedOut ∪ st1.usedIn).card ≤ (st.usedOut ∪ st.usedIn).card + 2 := by
        rw [hst1_used]
        calc
          (insert x (insert y (st.usedOut ∪ st.usedIn))).card
            ≤ (insert y (st.usedOut ∪ st.usedIn)).card + 1 := Finset.card_insert_le _ _
          _ ≤ (st.usedOut ∪ st.usedIn).card + 1 + 1 := by
              have := Finset.card_insert_le y (st.usedOut ∪ st.usedIn); omega
          _ = (st.usedOut ∪ st.usedIn).card + 2 := by omega
      have hroom_tail : ∀ i : Fin L, i ∈ (v :: rest) →
          ε * (m : ℝ) + ((v :: rest).length : ℝ) + 2 ≤ ((V' i \ (st1.usedOut ∪ st1.usedIn)).card : ℝ) ∧
          ε * (m : ℝ) + ((v :: rest).length : ℝ) + 2 ≤ ((V' (σ i) \ (st1.usedOut ∪ st1.usedIn)).card : ℝ) := by
        intro i hi
        have hri := hroom i (List.mem_cons_of_mem _ hi)
        have hlen_eq : ((a :: v :: rest).length : ℝ) = ((v :: rest).length : ℝ) + 1 := by
          simp
        have hdrop : ∀ j : Fin L,
            ((V' j \ (st.usedOut ∪ st.usedIn)).card : ℝ) - 1 ≤
              ((V' j \ (st1.usedOut ∪ st1.usedIn)).card : ℝ) := by
          intro j
          -- `x ∈ V' a`, `y ∈ V' (σ v)`, and `a ≠ σ v` (since `(a, σ v) ∈ R` is loopless),
          -- so at most 1 of `{x, y}` lies in `V' j`!
          have ha_ne_sv : a ≠ σ v := by
            simp only [reducedHighGraph, Finset.mem_filter, Finset.mem_univ, true_and] at huvR
            exact huvR.1
          have hsub : V' j \ (st.usedOut ∪ st.usedIn) ⊆
              (V' j \ (st1.usedOut ∪ st1.usedIn)) ∪
                (if j = a then {x} else if j = σ v then {y} else ∅) := by
            intro z hz
            rw [Finset.mem_sdiff] at hz
            by_cases hz1 : z ∈ st1.usedOut ∪ st1.usedIn
            · rw [hst1_used, Finset.mem_insert, Finset.mem_insert] at hz1
              rcases hz1 with rfl | rfl | hz0
              · have hja : j = a := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hV'disj j a hne) hz.1 hx.1
                simp [hja]
              · have hjv : j = σ v := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hV'disj j (σ v) hne) hz.1 hy.1
                have hjne : j ≠ a := by rw [hjv]; exact ha_ne_sv.symm
                exact Finset.mem_union_right _ (by simp [hjv, ha_ne_sv.symm])
              · exact (hz.2 hz0).elim
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz.1, hz1⟩)
          have hcard_le : (V' j \ (st.usedOut ∪ st.usedIn)).card ≤
              (V' j \ (st1.usedOut ∪ st1.usedIn)).card + 1 := by
            calc
              (V' j \ (st.usedOut ∪ st.usedIn)).card
                ≤ ((V' j \ (st1.usedOut ∪ st1.usedIn)) ∪
                    (if j = a then {x} else if j = σ v then {y} else ∅)).card :=
                  Finset.card_le_card hsub
              _ ≤ (V' j \ (st1.usedOut ∪ st1.usedIn)).card +
                    (if j = a then ({x} : Finset V) else if j = σ v then {y} else ∅).card :=
                  Finset.card_union_le _ _
              _ ≤ (V' j \ (st1.usedOut ∪ st1.usedIn)).card + 1 := by
                  split_ifs <;> simp
          have hcard_leR : ((V' j \ (st.usedOut ∪ st.usedIn)).card : ℝ) ≤
              ((V' j \ (st1.usedOut ∪ st1.usedIn)).card : ℝ) + 1 := by exact_mod_cast hcard_le
          linarith
        constructor
        · have := hdrop i; linarith
        · have := hdrop (σ i); linarith
      have hl_tail : (v :: rest).getLast? = some b := by simpa using hl
      obtain ⟨st', hFsub', hdone', hcard', hout', hin', hnotOut', hnotIn'⟩ :=
        ih hnodup_tail hchain_tail st1 hroom_tail v b rfl hl_tail
      have hb_in_tail : b ∈ (v :: rest) := by
        obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.mp hl_tail
        rw [hl']; simp
      have ha_ne_b : a ≠ b := fun h => hnodup_a (h ▸ hb_in_tail)
      have hst1_out : ∀ i : Fin L,
          (V' i ∩ st1.usedOut).card = (V' i ∩ st.usedOut).card + (if i = a then 1 else 0) := by
        intro i
        simp only [st1, UnbalState.addArc]
        by_cases hia : i = a
        · subst hia
          have heq : V' i ∩ insert x st.usedOut = insert x (V' i ∩ st.usedOut) := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hz1, rfl | hz2⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hz1, hz2⟩
            · rintro (rfl | ⟨hz1, hz2⟩)
              · exact ⟨hx.1, Or.inl rfl⟩
              · exact ⟨hz1, Or.inr hz2⟩
          rw [heq, Finset.card_insert_of_not_mem (fun h => hx.2 (Finset.mem_union_left _ (Finset.mem_inter.mp h).2))]
          simp
        · have heq : V' i ∩ insert x st.usedOut = V' i ∩ st.usedOut := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hz1, rfl | hz2⟩
              · exact (Finset.disjoint_left.mp (hV'disj i a hia) hz1 hx.1).elim
              · exact ⟨hz1, hz2⟩
            · rintro ⟨hz1, hz2⟩; exact ⟨hz1, Or.inr hz2⟩
          rw [heq]; simp [hia]
      have hst1_in : ∀ i : Fin L,
          (V' (σ i) ∩ st1.usedIn).card = (V' (σ i) ∩ st.usedIn).card + (if i = v then 1 else 0) := by
        intro i
        simp only [st1, UnbalState.addArc]
        by_cases hiv : i = v
        · subst hiv
          have heq : V' (σ i) ∩ insert y st.usedIn = insert y (V' (σ i) ∩ st.usedIn) := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hz1, rfl | hz2⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hz1, hz2⟩
            · rintro (rfl | ⟨hz1, hz2⟩)
              · exact ⟨hy.1, Or.inl rfl⟩
              · exact ⟨hz1, Or.inr hz2⟩
          rw [heq, Finset.card_insert_of_not_mem (fun h => hy.2 (Finset.mem_union_right _ (Finset.mem_inter.mp h).2))]
          simp
        · have hne : σ i ≠ σ v := fun h => hiv (σ.injective h)
          have heq : V' (σ i) ∩ insert y st.usedIn = V' (σ i) ∩ st.usedIn := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hz1, rfl | hz2⟩
              · exact (Finset.disjoint_left.mp (hV'disj (σ i) (σ v) hne) hz1 hy.1).elim
              · exact ⟨hz1, hz2⟩
            · rintro ⟨hz1, hz2⟩; exact ⟨hz1, Or.inr hz2⟩
          rw [heq]; simp [hiv]
      refine ⟨st', (Finset.subset_insert (x, y) st.F).trans hFsub', hdone', ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons] at hcard' ⊢; omega
      · intro i
        rw [hout' i, hst1_out i]
        by_cases hia : i = a
        · subst hia; simp [hnodup_a, ha_ne_b]
        · simp [hia]
      · intro i
        rw [hin' i, hst1_in i]
        by_cases hiv : i = v
        · subst hiv; simp [ha_ne_v.symm]
        · by_cases hia : i = a
          · subst hia; simp [hnodup_a, hiv]
          · simp [hia, hiv]
      · intro i hi
        have hia : i ≠ a := fun h => hi (h ▸ List.mem_cons_self _ _)
        have hit : i ∉ (v :: rest) := fun h => hi (List.mem_cons_of_mem _ h)
        rw [hnotOut' i hit]
        simp only [st1, UnbalState.addArc]
        ext z; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hz1, rfl | hz2⟩
          · exact (Finset.disjoint_left.mp (hV'disj i a hia) hz1 hx.1).elim
          · exact ⟨hz1, hz2⟩
        · rintro ⟨hz1, hz2⟩; exact ⟨hz1, Or.inr hz2⟩
      · intro i hi
        have hiv : i ≠ v := fun h => hi (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self _ _))
        have hit : i ∉ (v :: rest) := fun h => hi (List.mem_cons_of_mem _ h)
        rw [hnotIn' i hit]
        simp only [st1, UnbalState.addArc]
        have hne : σ i ≠ σ v := fun h => hiv (σ.injective h)
        ext z; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hz1, rfl | hz2⟩
          · exact (Finset.disjoint_left.mp (hV'disj (σ i) (σ v) hne) hz1 hy.1).elim
          · exact ⟨hz1, hz2⟩
        · rintro ⟨hz1, hz2⟩; exact ⟨hz1, Or.inr hz2⟩

end PathAbsorb

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Merge
