import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Basic

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Main

section Cycles

variable {V : Type} [Fintype V] [DecidableEq V]

lemma dirCycleEdge_injective {n : ℕ} (hn : 0 < n) (f : Fin n ≃ V) :
    Function.Injective (fun i : Fin n => dirCycleEdge hn f i) := by
  intro i j h
  exact f.injective (congrArg Prod.fst h)

lemma isDirHamiltonCycle_card (D C : Finset (V × V)) (h : IsDirHamiltonCycle D C) :
    C.card = Fintype.card V := by
  classical
  rcases h with ⟨hn3, hsub, f, hC⟩
  subst hC
  have hn0 : 0 < Fintype.card V := by omega
  have hinj := dirCycleEdge_injective hn0 f
  rw [Finset.card_image_of_injective _ hinj]
  simp

lemma isDirHamiltonCycle_dOut (D C : Finset (V × V)) (h : IsDirHamiltonCycle D C) (v : V) :
    dOut C v = 1 := by
  classical
  rcases h with ⟨hn3, hsub, f, hC⟩
  subst hC
  have hn0 : 0 < Fintype.card V := by omega
  let g : Fin (Fintype.card V) → V × V := fun i => dirCycleEdge hn0 f i
  let j : Fin (Fintype.card V) := f.symm v
  have hfilter : (Finset.univ.image g).filter (fun a => a.1 = v) = {g j} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      have hij : i = j := by
        apply f.injective
        simpa [j] using hi
      subst hij
      rfl
    · intro h
      subst h
      exact ⟨⟨j, rfl⟩, by simp [g, j, dirCycleEdge]⟩
  rw [dOut, hfilter]
  simp

def nextIdx (n : ℕ) (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩

def prevIdx (n : ℕ) (hn : 0 < n) (j : Fin n) : Fin n :=
  ⟨(j.1 + n - 1) % n, Nat.mod_lt _ hn⟩

lemma nextIdx_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (nextIdx n hn) := by
  intro i j h
  apply Fin.ext
  have hval : (i.1 + 1) % n = (j.1 + 1) % n := congrArg Fin.val h
  by_cases hi : i.1 + 1 < n
  · have hival : (i.1 + 1) % n = i.1 + 1 := Nat.mod_eq_of_lt hi
    by_cases hj : j.1 + 1 < n
    · have hjval : (j.1 + 1) % n = j.1 + 1 := Nat.mod_eq_of_lt hj
      omega
    · have hjeq : j.1 + 1 = n := by omega
      have hjval : (j.1 + 1) % n = 0 := by rw [hjeq, Nat.mod_self]
      omega
  · have hieq : i.1 + 1 = n := by omega
    have hival : (i.1 + 1) % n = 0 := by rw [hieq, Nat.mod_self]
    by_cases hj : j.1 + 1 < n
    · have hjval : (j.1 + 1) % n = j.1 + 1 := Nat.mod_eq_of_lt hj
      omega
    · have hjeq : j.1 + 1 = n := by omega
      omega

lemma nextIdx_prev {n : ℕ} (hn : 0 < n) (j : Fin n) :
    nextIdx n hn (prevIdx n hn j) = j := by
  apply Fin.ext
  simp only [nextIdx, prevIdx]
  by_cases hj : j.1 = 0
  · have h1 : (j.1 + n - 1) % n = n - 1 := by
      rw [hj]
      have : n - 1 < n := by omega
      rw [show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt this]
    rw [h1]
    have : n - 1 + 1 = n := by omega
    rw [this, Nat.mod_self, hj]
  · have hjn : j.1 + n - 1 = (j.1 - 1) + n := by omega
    have hsub : j.1 - 1 < n := by omega
    rw [hjn, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
    have : j.1 - 1 + 1 = j.1 := by omega
    rw [this, Nat.mod_eq_of_lt j.2]

lemma isDirHamiltonCycle_dIn (D C : Finset (V × V)) (h : IsDirHamiltonCycle D C) (v : V) :
    dIn C v = 1 := by
  classical
  rcases h with ⟨hn3, hsub, f, hC⟩
  subst hC
  have hn0 : 0 < Fintype.card V := by omega
  let g : Fin (Fintype.card V) → V × V := fun i => dirCycleEdge hn0 f i
  have hgsecond : ∀ i : Fin (Fintype.card V),
      (g i).2 = f (nextIdx (Fintype.card V) hn0 i) := by
    intro i
    simp only [g, dirCycleEdge, nextIdx]
  let j : Fin (Fintype.card V) := f.symm v
  let i0 : Fin (Fintype.card V) := prevIdx (Fintype.card V) hn0 j
  have hprev : nextIdx (Fintype.card V) hn0 i0 = j := nextIdx_prev hn0 j
  have hfilter : (Finset.univ.image g).filter (fun a => a.2 = v) = {g i0} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      have hi' : f (nextIdx (Fintype.card V) hn0 i) = v := by
        rw [← hgsecond i]
        exact hi
      have hrot : nextIdx (Fintype.card V) hn0 i = j := by
        have := congrArg (fun x => f.symm x) hi'
        simpa [j] using this
      have hrot' : nextIdx (Fintype.card V) hn0 i = nextIdx (Fintype.card V) hn0 i0 := by
        rw [hrot, hprev]
      have hii : i = i0 := nextIdx_injective hn0 hrot'
      subst hii
      rfl
    · intro h
      subst h
      refine ⟨⟨i0, rfl⟩, ?_⟩
      rw [hgsecond i0, hprev]
      simp [j]
  rw [dIn, hfilter]
  simp

lemma dOut_biUnion_fin {t : ℕ} (C : Fin t → Finset (V × V))
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (v : V) :
    dOut ((Finset.univ : Finset (Fin t)).biUnion C) v = ∑ i : Fin t, dOut (C i) v := by
  classical
  rw [dOut, Finset.filter_biUnion, Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun i _ => rfl)
  · intro i _ j _ hij
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj i j hij)

lemma dIn_biUnion_fin {t : ℕ} (C : Fin t → Finset (V × V))
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (v : V) :
    dIn ((Finset.univ : Finset (Fin t)).biUnion C) v = ∑ i : Fin t, dIn (C i) v := by
  classical
  rw [dIn, Finset.filter_biUnion, Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun i _ => rfl)
  · intro i _ j _ hij
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj i j hij)

lemma isDigraphRegular_biUnion_cycles {t : ℕ} {D : Finset (V × V)}
    (C : Fin t → Finset (V × V))
    (hC : ∀ i, IsDirHamiltonCycle D (C i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    IsDigraphRegular ((Finset.univ : Finset (Fin t)).biUnion C) t := by
  intro v
  constructor
  · rw [dOut_biUnion_fin C hdisj v]
    have h1 : ∀ i, dOut (C i) v = 1 := fun i => isDirHamiltonCycle_dOut D (C i) (hC i) v
    simp [h1]
  · rw [dIn_biUnion_fin C hdisj v]
    have h1 : ∀ i, dIn (C i) v = 1 := fun i => isDirHamiltonCycle_dIn D (C i) (hC i) v
    simp [h1]

lemma isDirHamiltonCycle_mono {D E C : Finset (V × V)}
    (hC : IsDirHamiltonCycle D C) (hsub : C ⊆ E) : IsDirHamiltonCycle E C := by
  rcases hC with ⟨hn, hsubD, f, heq⟩
  exact ⟨hn, hsub, f, heq⟩

lemma disjoint_fin_append {α : Type} [DecidableEq α] {m n : ℕ}
    (C1 : Fin m → Finset α) (C2 : Fin n → Finset α)
    (h1 : ∀ i j, i ≠ j → Disjoint (C1 i) (C1 j))
    (h2 : ∀ i j, i ≠ j → Disjoint (C2 i) (C2 j))
    (h12 : ∀ i j, Disjoint (C1 i) (C2 j)) :
    ∀ i j : Fin (m + n), i ≠ j → Disjoint (Fin.append C1 C2 i) (Fin.append C1 C2 j) := by
  intro i j hij
  revert hij
  refine Fin.addCases (motive := fun i => i ≠ j → Disjoint (Fin.append C1 C2 i) (Fin.append C1 C2 j)) ?_ ?_ i
  · intro i1
    refine Fin.addCases (motive := fun j => Fin.castAdd n i1 ≠ j →
      Disjoint (Fin.append C1 C2 (Fin.castAdd n i1)) (Fin.append C1 C2 j)) ?_ ?_ j
    · intro j1 hij
      rw [Fin.append_left, Fin.append_left]
      exact h1 i1 j1 (by intro h; apply hij; rw [h])
    · intro j2 _
      rw [Fin.append_left, Fin.append_right]
      exact h12 i1 j2
  · intro i2
    refine Fin.addCases (motive := fun j => Fin.natAdd m i2 ≠ j →
      Disjoint (Fin.append C1 C2 (Fin.natAdd m i2)) (Fin.append C1 C2 j)) ?_ ?_ j
    · intro j1 _
      rw [Fin.append_right, Fin.append_left]
      exact (h12 j1 i2).symm
    · intro j2 hij
      rw [Fin.append_right, Fin.append_right]
      exact h2 i2 j2 (by intro h; apply hij; rw [h])

lemma biUnion_fin_append {α : Type} [DecidableEq α] {m n : ℕ}
    (C1 : Fin m → Finset α) (C2 : Fin n → Finset α) :
    (Finset.univ : Finset (Fin (m + n))).biUnion (Fin.append C1 C2) =
      (Finset.univ : Finset (Fin m)).biUnion C1 ∪
      (Finset.univ : Finset (Fin n)).biUnion C2 := by
  ext a
  constructor
  · intro ha
    rw [Finset.mem_biUnion] at ha
    obtain ⟨i, -, hi⟩ := ha
    revert hi
    refine Fin.addCases (motive := fun i => a ∈ Fin.append C1 C2 i →
      a ∈ (Finset.univ : Finset (Fin m)).biUnion C1 ∪
        (Finset.univ : Finset (Fin n)).biUnion C2) ?_ ?_ i
    · intro i1 hi
      rw [Fin.append_left] at hi
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i1, Finset.mem_univ _, hi⟩)
    · intro i2 hi
      rw [Fin.append_right] at hi
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i2, Finset.mem_univ _, hi⟩)
  · intro ha
    rcases Finset.mem_union.mp ha with h | h
    · rw [Finset.mem_biUnion] at h
      obtain ⟨i1, -, hi⟩ := h
      exact Finset.mem_biUnion.mpr
        ⟨Fin.castAdd n i1, Finset.mem_univ _, by rw [Fin.append_left]; exact hi⟩
    · rw [Finset.mem_biUnion] at h
      obtain ⟨i2, -, hi⟩ := h
      exact Finset.mem_biUnion.mpr
        ⟨Fin.natAdd m i2, Finset.mem_univ _, by rw [Fin.append_right]; exact hi⟩

lemma hasDirHamiltonDecomposition_union {D1 D2 : Finset (V × V)} {r1 r2 : ℕ}
    (hdisjD : Disjoint D1 D2)
    (h1 : HasDirHamiltonDecomposition D1 r1) (h2 : HasDirHamiltonDecomposition D2 r2) :
    HasDirHamiltonDecomposition (D1 ∪ D2) (r1 + r2) := by
  classical
  rcases h1 with ⟨C1, hcyc1, hdisj1, hunion1⟩
  rcases h2 with ⟨C2, hcyc2, hdisj2, hunion2⟩
  refine ⟨Fin.append C1 C2, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (motive := fun i => IsDirHamiltonCycle (D1 ∪ D2) (Fin.append C1 C2 i)) ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      rcases hcyc1 j with ⟨hn, hsub, f, heq⟩
      exact ⟨hn, fun a ha => Finset.mem_union_left D2 (hsub ha), f, heq⟩
    · intro j
      rw [Fin.append_right]
      rcases hcyc2 j with ⟨hn, hsub, f, heq⟩
      exact ⟨hn, fun a ha => Finset.mem_union_right D1 (hsub ha), f, heq⟩
  · exact disjoint_fin_append C1 C2 hdisj1 hdisj2 (fun i j => by
      rcases hcyc1 i with ⟨-, hsub1, -⟩
      rcases hcyc2 j with ⟨-, hsub2, -⟩
      exact hdisjD.mono hsub1 hsub2)
  · rw [biUnion_fin_append, hunion1, hunion2]

lemma hasDirHamiltonDecomposition_of_biUnion_cycles {D : Finset (V × V)} {t : ℕ}
    (C : Fin t → Finset (V × V)) (hcyc : ∀ i, IsDirHamiltonCycle D (C i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    HasDirHamiltonDecomposition ((Finset.univ : Finset (Fin t)).biUnion C) t := by
  refine ⟨C, ?_, hdisj, rfl⟩
  intro i
  exact isDirHamiltonCycle_mono (hcyc i)
    (fun a ha => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩)

def finCastLEFun {m k : ℕ} (h : m ≤ k) (i : Fin m) : Fin k :=
  ⟨i.1, lt_of_lt_of_le i.2 h⟩

lemma finCastLEFun_injective {m k : ℕ} (h : m ≤ k) :
    Function.Injective (finCastLEFun h) := by
  intro i j hij
  apply Fin.ext
  exact congrArg (fun x : Fin k => x.1) hij

end Cycles

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Main
