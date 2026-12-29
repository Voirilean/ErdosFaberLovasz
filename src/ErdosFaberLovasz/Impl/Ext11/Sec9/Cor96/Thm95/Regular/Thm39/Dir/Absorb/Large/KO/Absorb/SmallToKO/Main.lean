import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39AbsorbAux
import ErdosFaberLovasz.Specs.Thm39AbsorbKOAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39AbsorbKOAux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.SmallToKO

set_option linter.unusedSectionVars false

section Basic

variable {V : Type} [Fintype V] [DecidableEq V]

lemma dOut_union_of_disjoint {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    dOut (A ∪ B) v = dOut A v + dOut B v := by
  unfold dOut
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

lemma dIn_union_of_disjoint {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    dIn (A ∪ B) v = dIn A v + dIn B v := by
  unfold dIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

lemma dOut_sdiff_of_subset {A B : Finset (V × V)} (h : A ⊆ B) (v : V) :
    dOut (B \ A) v = dOut B v - dOut A v := by
  have hunion : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset h
  have hdisj : Disjoint A (B \ A) := Finset.disjoint_sdiff
  have heq := dOut_union_of_disjoint hdisj v
  rw [hunion] at heq
  omega

lemma dIn_sdiff_of_subset {A B : Finset (V × V)} (h : A ⊆ B) (v : V) :
    dIn (B \ A) v = dIn B v - dIn A v := by
  have hunion : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset h
  have hdisj : Disjoint A (B \ A) := Finset.disjoint_sdiff
  have heq := dIn_union_of_disjoint hdisj v
  rw [hunion] at heq
  omega

lemma dOut_le_card (D : Finset (V × V)) (v : V) : dOut D v ≤ Fintype.card V := by
  unfold dOut
  have h : (D.filter (fun a => a.1 = v)).card ≤ (Finset.univ : Finset V).card := by
    refine Finset.card_le_card_of_injOn (fun a : V × V => a.2) ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) hab
  simpa using h

lemma eq_of_subset_of_dOut_eq {A B : Finset (V × V)} (hsub : A ⊆ B)
    (h : ∀ v, dOut A v = dOut B v) : A = B := by
  by_contra hne
  have hdiff : (B \ A).Nonempty := by
    rw [Finset.sdiff_nonempty]
    exact fun h' => hne (Finset.Subset.antisymm hsub h')
  obtain ⟨x, hx⟩ := hdiff
  rw [Finset.mem_sdiff] at hx
  obtain ⟨hxB, hxA⟩ := hx
  have h1 : dOut (A ∪ (B \ A)) x.1 = dOut A x.1 + dOut (B \ A) x.1 :=
    dOut_union_of_disjoint Finset.disjoint_sdiff x.1
  rw [Finset.union_sdiff_of_subset hsub] at h1
  have h2 : 1 ≤ dOut (B \ A) x.1 := by
    unfold dOut
    have hmem : x ∈ (B \ A).filter (fun a => a.1 = x.1) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_sdiff.mpr ⟨hxB, hxA⟩, rfl⟩
    exact Finset.one_le_card.mpr ⟨x, hmem⟩
  have := h x.1
  omega

lemma card_inNbrs_eq_dIn (D : Finset (V × V)) (x : V) :
    (inNbrs D x).card = dIn D x := by
  unfold inNbrs dIn
  refine Finset.card_bij (fun u _ => (u, x)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hu ⊢
    exact hu
  · intro u₁ _ u₂ _ h
    exact (Prod.mk.inj h).1
  · intro a ha
    simp only [Finset.mem_filter] at ha
    refine ⟨a.1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← ha.2]; exact ha.1
    · exact Prod.ext rfl ha.2.symm

lemma isDigraphRegular_union {A B : Finset (V × V)} {a b : ℕ}
    (hdisj : Disjoint A B) (hA : IsDigraphRegular A a) (hB : IsDigraphRegular B b) :
    IsDigraphRegular (A ∪ B) (a + b) := by
  intro v
  constructor
  · rw [dOut_union_of_disjoint hdisj v, (hA v).1, (hB v).1]
  · rw [dIn_union_of_disjoint hdisj v, (hA v).2, (hB v).2]

lemma isDigraphRegular_sdiff {D A : Finset (V × V)} {r ra : ℕ}
    (hAD : A ⊆ D) (hD : IsDigraphRegular D r) (hA : IsDigraphRegular A ra) :
    IsDigraphRegular (D \ A) (r - ra) := by
  intro v
  constructor
  · rw [dOut_sdiff_of_subset hAD, (hD v).1, (hA v).1]
  · rw [dIn_sdiff_of_subset hAD, (hD v).2, (hA v).2]

lemma isRobustOutExpander_sdiff_of_dIn_le {ν ν' τ : ℝ} {D A : Finset (V × V)} {q : ℕ}
    (hexp : IsRobustOutExpander ν τ D)
    (hν'ν : ν' ≤ ν) (hν'τ : ν' ≤ τ)
    (hq : (q : ℝ) ≤ (ν - ν') * (Fintype.card V : ℝ))
    (hdIn : ∀ v, dIn A v ≤ q) :
    IsRobustOutExpander ν' τ (D \ A) := by
  rcases hexp with ⟨_, hτ1, hS⟩
  refine ⟨hν'τ, hτ1, fun S hSlo hShi => ?_⟩
  have hSν := hS S hSlo hShi
  have hN0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hsub : robustOutNbrs ν D S ⊆ robustOutNbrs ν' (D \ A) S := by
    intro x hx
    simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hsub2 : inNbrs D x ∩ S ⊆ (inNbrs (D \ A) x ∩ S) ∪ (inNbrs A x) := by
      intro u hu
      rw [Finset.mem_inter] at hu
      obtain ⟨huIn, huS⟩ := hu
      rw [inNbrs, Finset.mem_filter] at huIn
      obtain ⟨_, huD⟩ := huIn
      rw [Finset.mem_union]
      by_cases huA : (u, x) ∈ A
      · exact Or.inr (by rw [inNbrs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, huA⟩)
      · left
        rw [Finset.mem_inter]
        refine ⟨?_, huS⟩
        rw [inNbrs, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨huD, huA⟩⟩
    have hc1 : (inNbrs D x ∩ S).card ≤
        (inNbrs (D \ A) x ∩ S).card + (inNbrs A x).card := by
      refine le_trans (Finset.card_le_card hsub2) ?_
      exact Finset.card_union_le _ _
    have hc3 : (inNbrs A x).card = dIn A x := card_inNbrs_eq_dIn A x
    have hc4 : dIn A x ≤ q := hdIn x
    have hc1' : (inNbrs D x ∩ S).card ≤ (inNbrs (D \ A) x ∩ S).card + q := by
      omega
    have hcardR : ν * (Fintype.card V : ℝ) ≤
        ((inNbrs (D \ A) x ∩ S).card : ℝ) + (q : ℝ) := by
      have hle : ((inNbrs D x ∩ S).card : ℝ) ≤
          ((inNbrs (D \ A) x ∩ S).card : ℝ) + (q : ℝ) := by
        exact_mod_cast hc1'
      linarith
    nlinarith
  have hcardle : ((robustOutNbrs ν D S).card : ℝ) ≤ ((robustOutNbrs ν' (D \ A) S).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hmul : ν' * (Fintype.card V : ℝ) ≤ ν * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right hν'ν hN0
  linarith

end Basic

section HamCycle

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The cyclic successor `i ↦ i + 1 mod n` on `Fin n` for `n > 0`. -/
def nextFin {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩

lemma nextFin_injective {n : ℕ} (hn : 0 < n) : Function.Injective (nextFin hn) := by
  intro i j h
  have hval : (i.1 + 1) % n = (j.1 + 1) % n := by
    simpa [nextFin] using congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  have h1 : i.1 + 1 ≤ n := hi
  have h2 : j.1 + 1 ≤ n := hj
  rcases Nat.lt_or_eq_of_le h1 with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt] at hval
    rcases Nat.lt_or_eq_of_le h2 with hlt2 | heq2
    · rw [Nat.mod_eq_of_lt hlt2] at hval; exact Fin.ext (by omega)
    · rw [heq2, Nat.mod_self] at hval; exact Fin.ext (by omega)
  · rw [heq, Nat.mod_self] at hval
    rcases Nat.lt_or_eq_of_le h2 with hlt2 | heq2
    · rw [Nat.mod_eq_of_lt hlt2] at hval; exact Fin.ext (by omega)
    · rw [heq2, Nat.mod_self] at hval; exact Fin.ext (by omega)

lemma dirCycleEdge_eq_nextFin {n : ℕ} (hn : 0 < n) (f : Fin n ≃ V) (i : Fin n) :
    dirCycleEdge hn f i = (f i, f (nextFin hn i)) := rfl

lemma dOut_dirCycleImage {n : ℕ} (hn : 0 < n) (f : Fin n ≃ V) (v : V) :
    dOut (Finset.univ.image (dirCycleEdge hn f)) v = 1 := by
  classical
  have himg : (Finset.univ.image (dirCycleEdge hn f))
      = Finset.univ.image (fun i : Fin n => (f i, f (nextFin hn i))) := by
    apply Finset.image_congr
    intro i _
    rfl
  rw [himg]
  unfold dOut
  have hset : (Finset.univ.image (fun i : Fin n => (f i, f (nextFin hn i)))).filter
        (fun a => a.1 = v)
      = {(v, f (nextFin hn (f.symm v)))} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      have hfi : i = f.symm v := by
        apply f.injective
        simpa using hi
      rw [hfi]
      simp
    · rintro rfl
      exact ⟨⟨f.symm v, by simp⟩, by simp⟩
  rw [hset]
  simp

lemma dIn_dirCycleImage {n : ℕ} (hn : 0 < n) (f : Fin n ≃ V) (v : V) :
    dIn (Finset.univ.image (dirCycleEdge hn f)) v = 1 := by
  classical
  have himg : (Finset.univ.image (dirCycleEdge hn f))
      = Finset.univ.image (fun i : Fin n => (f i, f (nextFin hn i))) := by
    apply Finset.image_congr
    intro i _
    rfl
  rw [himg]
  unfold dIn
  set j : Fin n := f.symm v with hj
  have hfj : f j = v := by simp [j]
  let i0 : Fin n := if h : j.1 = 0 then ⟨n - 1, by omega⟩ else ⟨j.1 - 1, by omega⟩
  have hnext_i0 : nextFin hn i0 = j := by
    apply Fin.ext
    simp only [nextFin, i0]
    split_ifs with h
    · have h1 : n - 1 + 1 = n := by omega
      rw [h1, Nat.mod_self]
      exact h.symm
    · have hjlt := j.isLt
      have h1 : j.1 - 1 + 1 = j.1 := by omega
      rw [h1, Nat.mod_eq_of_lt hjlt]
  have hset : (Finset.univ.image (fun i : Fin n => (f i, f (nextFin hn i)))).filter
        (fun a => a.2 = v)
      = {(f i0, v)} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      have hnext_eq : nextFin hn i = j := by
        apply f.injective
        rw [hfj]
        exact hi
      have hi0 : i = i0 := by
        apply nextFin_injective hn
        rw [hnext_eq, hnext_i0]
      rw [hi0]
      simp [hfj, hnext_i0]
    · rintro rfl
      exact ⟨⟨i0, by simp [hfj, hnext_i0]⟩, rfl⟩
  rw [hset]
  simp

lemma isDirHamiltonCycle_dOut {D C : Finset (V × V)} (h : IsDirHamiltonCycle D C) (v : V) :
    dOut C v = 1 := by
  rcases h with ⟨hn3, _, f, hC⟩
  rw [hC]
  exact dOut_dirCycleImage (by omega) f v

lemma isDirHamiltonCycle_dIn {D C : Finset (V × V)} (h : IsDirHamiltonCycle D C) (v : V) :
    dIn C v = 1 := by
  rcases h with ⟨hn3, _, f, hC⟩
  rw [hC]
  exact dIn_dirCycleImage (by omega) f v

lemma isDirHamiltonCycle_subset {D C : Finset (V × V)} (h : IsDirHamiltonCycle D C) :
    C ⊆ D := h.2.1

lemma isDirHamiltonCycle_mono_subset {D D' C : Finset (V × V)}
    (h : IsDirHamiltonCycle D C) (hC : C ⊆ D') : IsDirHamiltonCycle D' C := by
  rcases h with ⟨hn, _, f, hC'⟩
  exact ⟨hn, hC, f, hC'⟩

lemma isDigraphRegular_of_isDirHamiltonCycle {D C : Finset (V × V)}
    (h : IsDirHamiltonCycle D C) : IsDigraphRegular C 1 := by
  intro v
  exact ⟨isDirHamiltonCycle_dOut h v, isDirHamiltonCycle_dIn h v⟩

end HamCycle

section BiUnion

variable {V : Type} [Fintype V] [DecidableEq V]

lemma dOut_biUnion_of_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ι → Finset (V × V)) (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hdeg : ∀ i, ∀ v, dOut (C i) v = 1) (v : V) :
    dOut (Finset.univ.biUnion C) v = Fintype.card ι := by
  classical
  have hgen : ∀ s : Finset ι, dOut (s.biUnion C) v = s.card := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp [dOut]
    · intro a s ha ih
      have hdisj' : Disjoint (C a) (s.biUnion C) := by
        rw [Finset.disjoint_biUnion_right]
        intro i hi
        exact hdisj a i (fun h => ha (h ▸ hi))
      rw [Finset.biUnion_insert, dOut_union_of_disjoint hdisj', ih,
        Finset.card_insert_of_not_mem ha, hdeg a v, Nat.add_comm]
  simpa using hgen Finset.univ

lemma dIn_biUnion_of_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ι → Finset (V × V)) (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hdeg : ∀ i, ∀ v, dIn (C i) v = 1) (v : V) :
    dIn (Finset.univ.biUnion C) v = Fintype.card ι := by
  classical
  have hgen : ∀ s : Finset ι, dIn (s.biUnion C) v = s.card := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp [dIn]
    · intro a s ha ih
      have hdisj' : Disjoint (C a) (s.biUnion C) := by
        rw [Finset.disjoint_biUnion_right]
        intro i hi
        exact hdisj a i (fun h => ha (h ▸ hi))
      rw [Finset.biUnion_insert, dIn_union_of_disjoint hdisj', ih,
        Finset.card_insert_of_not_mem ha, hdeg a v, Nat.add_comm]
  simpa using hgen Finset.univ

lemma isDigraphRegular_biUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ι → Finset (V × V)) (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hham : ∀ i, IsDirHamiltonCycle (Finset.univ.biUnion C) (C i)) :
    IsDigraphRegular (Finset.univ.biUnion C) (Fintype.card ι) := by
  intro v
  exact ⟨dOut_biUnion_of_disjoint C hdisj (fun i => isDirHamiltonCycle_dOut (hham i)) v,
    dIn_biUnion_of_disjoint C hdisj (fun i => isDirHamiltonCycle_dIn (hham i)) v⟩

lemma isDigraphRegular_biUnion' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Finset (V × V)} (C : ι → Finset (V × V))
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hham : ∀ i, IsDirHamiltonCycle D (C i)) :
    IsDigraphRegular (Finset.univ.biUnion C) (Fintype.card ι) := by
  intro v
  exact ⟨dOut_biUnion_of_disjoint C hdisj (fun i => isDirHamiltonCycle_dOut (hham i)) v,
    dIn_biUnion_of_disjoint C hdisj (fun i => isDirHamiltonCycle_dIn (hham i)) v⟩

lemma biUnion_subset_of_forall_subset {ι : Type*} [Fintype ι] {D : Finset (V × V)}
    (C : ι → Finset (V × V)) (h : ∀ i, C i ⊆ D) :
    (Finset.univ.biUnion C) ⊆ D := by
  intro x hx
  rw [Finset.mem_biUnion] at hx
  obtain ⟨i, _, hi⟩ := hx
  exact h i hi

end BiUnion

section Decomp

variable {V : Type} [Fintype V] [DecidableEq V]

lemma hasDirHamiltonDecomposition_union {A B : Finset (V × V)} {a b : ℕ}
    (hdisj : Disjoint A B)
    (hA : HasDirHamiltonDecomposition A a)
    (hB : HasDirHamiltonDecomposition B b) :
    HasDirHamiltonDecomposition (A ∪ B) (a + b) := by
  classical
  obtain ⟨CA, hCAham, hCAdisj, hCAuni⟩ := hA
  obtain ⟨CB, hCBham, hCBdisj, hCBuni⟩ := hB
  let C : Fin (a + b) → Finset (V × V) := fun i =>
    match finSumFinEquiv.symm i with
    | Sum.inl j => CA j
    | Sum.inr j => CB j
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i
    cases h : finSumFinEquiv.symm i with
    | inl j =>
      have : C i = CA j := by simp [C, h]
      rw [this]
      exact isDirHamiltonCycle_mono_subset (hCAham j)
        (Finset.Subset.trans (isDirHamiltonCycle_subset (hCAham j)) Finset.subset_union_left)
    | inr j =>
      have : C i = CB j := by simp [C, h]
      rw [this]
      exact isDirHamiltonCycle_mono_subset (hCBham j)
        (Finset.Subset.trans (isDirHamiltonCycle_subset (hCBham j)) Finset.subset_union_right)
  · intro i j hij
    cases hi : finSumFinEquiv.symm i with
    | inl p =>
      cases hj : finSumFinEquiv.symm j with
      | inl q =>
        have hpq : p ≠ q := by
          intro hpq
          subst hpq
          exact hij (finSumFinEquiv.symm.injective (by rw [hi, hj]))
        have h1 : C i = CA p := by simp [C, hi]
        have h2 : C j = CA q := by simp [C, hj]
        rw [h1, h2]
        exact hCAdisj p q hpq
      | inr q =>
        have h1 : C i = CA p := by simp [C, hi]
        have h2 : C j = CB q := by simp [C, hj]
        rw [h1, h2]
        exact Disjoint.mono (isDirHamiltonCycle_subset (hCAham p))
          (isDirHamiltonCycle_subset (hCBham q)) hdisj
    | inr p =>
      cases hj : finSumFinEquiv.symm j with
      | inl q =>
        have h1 : C i = CB p := by simp [C, hi]
        have h2 : C j = CA q := by simp [C, hj]
        rw [h1, h2]
        exact Disjoint.mono (isDirHamiltonCycle_subset (hCBham p))
          (isDirHamiltonCycle_subset (hCAham q)) hdisj.symm
      | inr q =>
        have hpq : p ≠ q := by
          intro hpq
          subst hpq
          exact hij (finSumFinEquiv.symm.injective (by rw [hi, hj]))
        have h1 : C i = CB p := by simp [C, hi]
        have h2 : C j = CB q := by simp [C, hj]
        rw [h1, h2]
        exact hCBdisj p q hpq
  · have hbi : Finset.univ.biUnion C =
        (Finset.univ.biUnion CA) ∪ (Finset.univ.biUnion CB) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        cases h : finSumFinEquiv.symm i with
        | inl p =>
          left
          refine ⟨p, ?_⟩
          have : C i = CA p := by simp [C, h]
          rwa [this] at hi
        | inr p =>
          right
          refine ⟨p, ?_⟩
          have : C i = CB p := by simp [C, h]
          rwa [this] at hi
      · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
        · refine ⟨finSumFinEquiv (Sum.inl p), ?_⟩
          simp [C, hp]
        · refine ⟨finSumFinEquiv (Sum.inr p), ?_⟩
          simp [C, hp]
    rw [hbi, hCAuni, hCBuni]

lemma hasDirHamiltonDecomposition_of_union_eq {A B D : Finset (V × V)} {a b r : ℕ}
    (hD : A ∪ B = D) (hr : a + b = r)
    (h : HasDirHamiltonDecomposition (A ∪ B) (a + b)) :
    HasDirHamiltonDecomposition D r := by
  subst hD
  subst hr
  exact h

end Decomp


section MainAssembly

variable {V : Type} [Fintype V] [DecidableEq V]

lemma isRobustOutExpander_mono_tau {ν τ τ' : ℝ} {D : Finset (V × V)}
    (h : IsRobustOutExpander ν τ D) (hτ : τ ≤ τ') (hτ' : τ' < 1) :
    IsRobustOutExpander ν τ' D := by
  rcases h with ⟨hντ, _, hS⟩
  refine ⟨le_trans hντ hτ, hτ', fun S hSlo hShi => ?_⟩
  have hN0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  exact hS S (le_trans (mul_le_mul_of_nonneg_right hτ hN0) hSlo)
    (le_trans hShi (mul_le_mul_of_nonneg_right (by linarith) hN0))


set_option maxHeartbeats 2000000 in
theorem small_to_ko : SmallToKOStatement := by
  intro hAbs hApprox hCover α hα0 hα1
  obtain ⟨τA, hτA0, hτA1, hAbsτ⟩ := hAbs α hα0 hα1
  obtain ⟨τP, hτP0, hτP1, hAppτ⟩ := hApprox (α / 2) (by linarith) (by linarith)
  let τ : ℝ := min (min τA τP) (α / 4)
  have hτ0 : 0 < τ := lt_min (lt_min hτA0 hτP0) (by linarith)
  have hτ1 : τ < 1 := by
    have h1 : τ ≤ τA := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hτA : τ ≤ τA := le_trans (min_le_left _ _) (min_le_left _ _)
  have hτP : τ ≤ τP := le_trans (min_le_left _ _) (min_le_right _ _)
  have hτα4 : τ ≤ α / 4 := min_le_right _ _
  refine ⟨τ, hτ0, hτ1, ?_⟩
  intro ν hν0 hντ
  have hντA : ν ≤ τA := le_trans hντ hτA
  -- parameter δ0
  let δ0 : ℝ := min (min (α / 64) (ν / 64)) (1 / 2)
  have hδ00 : 0 < δ0 := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hδ01 : δ0 < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ0α : δ0 ≤ α / 64 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ0ν : δ0 ≤ ν / 64 := le_trans (min_le_left _ _) (min_le_right _ _)
  obtain ⟨γ, hγ0, hγδ0, nA, hnA3, hAbsn⟩ := hAbsτ ν hν0 hντA δ0 hδ00 hδ01
  obtain ⟨Nγ, hNγ⟩ := exists_nat_gt (1 / γ)
  have hNγ1 : (1 : ℝ) ≤ γ * (Nγ : ℝ) := by
    have hmul : γ * (1 / γ) < γ * (Nγ : ℝ) := mul_lt_mul_of_pos_left hNγ hγ0
    have hinv : γ * (1 / γ) = 1 := by field_simp
    linarith
  -- parameter ε
  let ε : ℝ := min (min (α / 32) (ν / 32)) (1 / 2)
  have hε0 : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεα32 : ε ≤ α / 32 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hεν32 : ε ≤ ν / 32 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ0ε : δ0 ≤ ε := by
    have h1 : δ0 ≤ min (α / 64) (ν / 64) := min_le_left _ _
    have h2 : δ0 ≤ 1 / 2 := min_le_right _ _
    have h3 : min (α / 64) (ν / 64) ≤ min (α / 32) (ν / 32) := by
      apply min_le_min <;> linarith
    exact le_min (le_trans h1 h3) h2
  -- parameter η
  let η : ℝ := min γ (1 / 2)
  have hη0 : 0 < η := lt_min hγ0 (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hηγ : η ≤ γ := min_le_left _ _
  -- Cover and Approx thresholds
  obtain ⟨nC, hnC3, hCovn⟩ := hCover (α / 2) ε (ν / 2) τ (by linarith) (by linarith)
    hε0 hε1 (by linarith) (by linarith) hτ1 (by linarith) (by linarith) (by linarith)
  obtain ⟨nP, hnP3, hAppn⟩ := hAppτ (ν / 2) (by linarith) (le_trans (by linarith) hτP)
    η hη0 hη1
  let n0 : ℕ := max (max nA (max nC nP)) Nγ
  have hn03 : 3 ≤ n0 := le_trans hnA3 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨n0, hn03, ?_⟩
  intro n hn V _ _ hcard D hloop hexp r hr hreg
  have hn3 : 3 ≤ n := le_trans hn03 hn
  have hAn : nA ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hCn : nC ≤ n :=
    le_trans (le_trans (le_trans (le_max_left nC nP) (le_max_right nA (max nC nP)))
      (le_max_left _ _)) hn
  have hPn : nP ≤ n :=
    le_trans (le_trans (le_trans (le_max_right nC nP) (le_max_right nA (max nC nP)))
      (le_max_left _ _)) hn
  have hNgn : Nγ ≤ n := le_trans (le_max_right _ _) hn
  have hγn : (1 : ℝ) ≤ γ * (n : ℝ) := by
    have h1 : γ * (Nγ : ℝ) ≤ γ * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hNgn) (le_of_lt hγ0)
    linarith
  have hNpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hFr : (Fintype.card V : ℝ) = (n : ℝ) := by exact_mod_cast hcard
  -- vertices nonempty
  have hVnonempty : Nonempty V := by
    apply Fintype.card_pos_iff.mp
    omega
  obtain ⟨v0⟩ := hVnonempty
  -- Abs
  have hexpA : IsRobustOutExpander ν τA D :=
    isRobustOutExpander_mono_tau hexp hτA hτA1
  obtain ⟨A, ra, V0, hAD, hAreg, hrale, hV0le, hAbsorb⟩ :=
    hAbsn n hAn hcard D hloop hexpA r hr hreg
  -- R := D \ A
  let R : Finset (V × V) := D \ A
  have hRD : R ⊆ D := Finset.sdiff_subset
  have hADeq : A ∪ R = D := Finset.union_sdiff_of_subset hAD
  have hRreg : IsDigraphRegular R (r - ra) := isDigraphRegular_sdiff hAD hreg hAreg
  have hRloop : IsLooplessDigraph R := fun a ha => hloop a (hRD ha)
  have hra_le : ra ≤ r := by
    have h1 : (ra : ℝ) ≤ δ0 * (n : ℝ) := hrale
    have h2 : δ0 * (n : ℝ) ≤ (α / 64) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hδ0α (le_of_lt hNpos)
    have h3 : (α / 64) * (n : ℝ) ≤ (r : ℝ) := by
      have : (α / 64) * (n : ℝ) ≤ α * (n : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hNpos); linarith
      linarith
    exact_mod_cast (le_trans h1 (le_trans h2 h3))
  have hRexp : IsRobustOutExpander (ν / 2) τ R := by
    have hq : (ra : ℝ) ≤ (ν - ν / 2) * (Fintype.card V : ℝ) := by
      rw [hFr]
      have h1 : (ra : ℝ) ≤ δ0 * (n : ℝ) := hrale
      have h2 : δ0 * (n : ℝ) ≤ (ν / 64) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hδ0ν (le_of_lt hNpos)
      have h3 : (ν / 64) * (n : ℝ) ≤ (ν - ν / 2) * (n : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hNpos); linarith
      linarith
    exact isRobustOutExpander_sdiff_of_dIn_le (ν := ν) (ν' := ν / 2) (τ := τ)
      (D := D) (A := A) (q := ra) hexp (by linarith) (by linarith) hq
      (fun v => by rw [(hAreg v).2])
  have hRdeg : ∀ v : V, (α / 2) * (n : ℝ) ≤ (dOut R v : ℝ) ∧
      (α / 2) * (n : ℝ) ≤ (dIn R v : ℝ) := by
    intro v
    have hdv := hRreg v
    rw [hdv.1, hdv.2]
    have hcast : ((r - ra : ℕ) : ℝ) = (r : ℝ) - (ra : ℝ) := by
      rw [Nat.cast_sub hra_le]
    rw [hcast]
    have h1 : (ra : ℝ) ≤ (α / 64) * (n : ℝ) := le_trans hrale
      (mul_le_mul_of_nonneg_right hδ0α (le_of_lt hNpos))
    have h2 : (α / 64) * (n : ℝ) ≤ (α / 2) * (n : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hNpos); linarith
    constructor <;> linarith [hr]
  -- Cover
  have hV0ε : (V0.card : ℝ) ≤ ε * (n : ℝ) :=
    le_trans hV0le (mul_le_mul_of_nonneg_right hδ0ε (le_of_lt hNpos))
  obtain ⟨t, htle, Ccov, hCcovham, hCcovdisj, hCcovcov⟩ :=
    hCovn n hCn hcard R hRloop hRexp hRdeg V0 hV0ε
  -- Ucov and R1
  let Ucov : Finset (V × V) := Finset.univ.biUnion Ccov
  let R1 : Finset (V × V) := R \ Ucov
  have hCcovU : ∀ i, Ccov i ⊆ Ucov := fun i =>
    Finset.subset_biUnion_of_mem Ccov (Finset.mem_univ i)
  have hUsub : Ucov ⊆ R :=
    biUnion_subset_of_forall_subset Ccov (fun i => isDirHamiltonCycle_subset (hCcovham i))
  have hUcovreg : IsDigraphRegular Ucov t := by
    have h := isDigraphRegular_biUnion' (D := R) Ccov hCcovdisj hCcovham
    simpa [Ucov] using h
  have hR1sub : R1 ⊆ R := Finset.sdiff_subset
  have hR1reg : IsDigraphRegular R1 (r - ra - t) := by
    have h := isDigraphRegular_sdiff hUsub hRreg hUcovreg
    simpa [R1] using h
  have hR1loop : IsLooplessDigraph R1 := fun a ha => hloop a (hRD (hR1sub ha))
  have hR1D : R1 ⊆ D := Finset.Subset.trans hR1sub hRD
  have hR1exp : IsRobustOutExpander (ν / 2) τ R1 := by
    have hUeq : R1 = D \ (A ∪ Ucov) := by
      ext x
      simp only [R1, R, Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [hUeq]
    have hdIn : ∀ v : V, dIn (A ∪ Ucov) v ≤ ra + t := by
      intro v
      have hdisjAU : Disjoint A Ucov := by
        rw [Finset.disjoint_left]
        intro x hxA hxU
        have hxR : x ∈ R := hUsub hxU
        exact (Finset.mem_sdiff.mp hxR).2 hxA
      rw [dIn_union_of_disjoint hdisjAU v, (hAreg v).2]
      have hUin : dIn Ucov v = t := (hUcovreg v).2
      omega
    have hq : ((ra + t : ℕ) : ℝ) ≤ (ν - ν / 2) * (Fintype.card V : ℝ) := by
      rw [hFr]
      push_cast
      have h1 : (ra : ℝ) ≤ (ν / 64) * (n : ℝ) := le_trans hrale
        (mul_le_mul_of_nonneg_right hδ0ν (le_of_lt hNpos))
      have h2 : (t : ℝ) ≤ (ν / 32) * (n : ℝ) := le_trans htle
        (mul_le_mul_of_nonneg_right hεν32 (le_of_lt hNpos))
      have h3 : (ν / 64) * (n : ℝ) + (ν / 32) * (n : ℝ) ≤ (ν - ν / 2) * (n : ℝ) := by
        have hsum : ν / 64 + ν / 32 ≤ ν - ν / 2 := by linarith
        calc (ν / 64) * (n : ℝ) + (ν / 32) * (n : ℝ) = (ν / 64 + ν / 32) * (n : ℝ) := by ring
          _ ≤ (ν - ν / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hsum (le_of_lt hNpos)
      linarith
    exact isRobustOutExpander_sdiff_of_dIn_le (ν := ν) (ν' := ν / 2) (τ := τ)
      (D := D) (A := A ∪ Ucov) (q := ra + t) hexp (by linarith) (by linarith) hq hdIn
  have hrt : ra + t ≤ r := by
    have h1 : (ra : ℝ) ≤ (α / 64) * (n : ℝ) := le_trans hrale
      (mul_le_mul_of_nonneg_right hδ0α (le_of_lt hNpos))
    have h2 : (t : ℝ) ≤ (α / 32) * (n : ℝ) := le_trans htle
      (mul_le_mul_of_nonneg_right hεα32 (le_of_lt hNpos))
    have h3 : ((ra + t : ℕ) : ℝ) ≤ (r : ℝ) := by
      push_cast; linarith [hr]
    exact_mod_cast h3
  have hR1deg : ∀ v : V, (α / 2) * (n : ℝ) ≤ (dOut R1 v : ℝ) ∧
      (α / 2) * (n : ℝ) ≤ (dIn R1 v : ℝ) := by
    intro v
    have hdv := hR1reg v
    rw [hdv.1, hdv.2]
    have hcast : ((r - ra - t : ℕ) : ℝ) = (r : ℝ) - (ra : ℝ) - (t : ℝ) := by
      have h1 : r - ra - t = r - (ra + t) := by omega
      rw [h1, Nat.cast_sub hrt]
      push_cast; ring
    rw [hcast]
    have h1 : (ra : ℝ) ≤ (α / 64) * (n : ℝ) := le_trans hrale
      (mul_le_mul_of_nonneg_right hδ0α (le_of_lt hNpos))
    have h2 : (t : ℝ) ≤ (α / 32) * (n : ℝ) := le_trans htle
      (mul_le_mul_of_nonneg_right hεα32 (le_of_lt hNpos))
    constructor <;> linarith [hr]
  have hR1deg' : (α / 2) * (n : ℝ) ≤ ((r - ra - t : ℕ) : ℝ) := by
    have h1 := (hR1deg v0).1
    rw [(hR1reg v0).1] at h1
    exact h1
  -- Approx
  have hR1expP : IsRobustOutExpander (ν / 2) τP R1 :=
    isRobustOutExpander_mono_tau hR1exp hτP hτP1
  obtain ⟨k, hklo, hkhi, Cap, hCapham, hCapdisj⟩ :=
    hAppn n hPn hcard R1 hR1loop hR1expP (r - ra - t) hR1deg' hR1reg
  let d : ℕ := r - ra - t - k
  have hd_cast : (d : ℝ) = ((r - ra - t : ℕ) : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub hkhi]
  have hd_le_η : (d : ℝ) ≤ η * ((r - ra - t : ℕ) : ℝ) := by
    have hk := hklo
    rw [hd_cast]
    have hexpη : (1 - η) * ((r - ra - t : ℕ) : ℝ) =
        ((r - ra - t : ℕ) : ℝ) - η * ((r - ra - t : ℕ) : ℝ) := by ring
    linarith
  have hr_le_n : r ≤ n := by
    have h1 : dOut D v0 = r := (hreg v0).1
    have h2 : dOut D v0 ≤ Fintype.card V := dOut_le_card D v0
    omega
  have hd_le_γ : (d : ℝ) ≤ γ * (n : ℝ) := by
    have h1 : (d : ℝ) ≤ η * ((r - ra - t : ℕ) : ℝ) := hd_le_η
    have h2 : η * ((r - ra - t : ℕ) : ℝ) ≤ η * (n : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hη0)
      exact_mod_cast (show r - ra - t ≤ n by omega)
    have h3 : η * (n : ℝ) ≤ γ * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hηγ (le_of_lt hNpos)
    exact le_trans h1 (le_trans h2 h3)
  have hkpos : 1 ≤ k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    rw [hkz] at hklo
    have hα2 : 0 < α / 2 := by linarith
    have hr1pos : 0 < ((r - ra - t : ℕ) : ℝ) :=
      lt_of_lt_of_le (mul_pos hα2 hNpos) hR1deg'
    have hη1' : 0 < 1 - η := by linarith
    have hmul : 0 < (1 - η) * ((r - ra - t : ℕ) : ℝ) := mul_pos hη1' hr1pos
    have hklo0 : (1 - η) * ((r - ra - t : ℕ) : ℝ) ≤ 0 := by simpa using hklo
    exact absurd hklo0 (not_le.mpr hmul)
  -- main leftover construction
  have hmain : ∃ (krem hdeg : ℕ) (Crem : Fin krem → Finset (V × V))
      (Urem H : Finset (V × V)),
      (∀ j, IsDirHamiltonCycle R1 (Crem j)) ∧
      (∀ j1 j2, j1 ≠ j2 → Disjoint (Crem j1) (Crem j2)) ∧
      Urem = Finset.univ.biUnion Crem ∧
      IsDigraphRegular Urem krem ∧
      Urem ⊆ R1 ∧
      IsDigraphRegular H hdeg ∧
      H ⊆ R1 ∧
      1 ≤ hdeg ∧
      (hdeg : ℝ) ≤ γ * (n : ℝ) ∧
      R1 = Urem ∪ H ∧
      Disjoint Urem H ∧
      ra + hdeg + krem + t = r := by
    by_cases hd0 : d = 0
    · have hkr : k = r - ra - t := by
        have hk1 : k ≤ r - ra - t := hkhi
        have hd0' : r - ra - t - k = 0 := hd0
        omega
      let ilast : Fin k := ⟨k - 1, by omega⟩
      let emb : Fin (k - 1) → Fin k := fun j => ⟨j.1, by omega⟩
      let H : Finset (V × V) := Cap ilast
      let Crem : Fin (k - 1) → Finset (V × V) := fun j => Cap (emb j)
      let Urem : Finset (V × V) := Finset.univ.biUnion Crem
      have hCremham : ∀ j, IsDirHamiltonCycle R1 (Crem j) :=
        fun j => hCapham _
      have hCremdisj : ∀ j1 j2, j1 ≠ j2 → Disjoint (Crem j1) (Crem j2) := by
        intro j1 j2 hj
        have hne : emb j1 ≠ emb j2 := by
          intro h
          apply hj
          exact Fin.ext (by simpa using congrArg (fun i : Fin k => i.1) h)
        exact hCapdisj _ _ hne
      have hUremreg : IsDigraphRegular Urem (k - 1) := by
        have h := isDigraphRegular_biUnion' (D := R1) Crem hCremdisj hCremham
        rw [show Fintype.card (Fin (k - 1)) = k - 1 by simp] at h
        exact h
      have hUremsub : Urem ⊆ R1 :=
        biUnion_subset_of_forall_subset Crem
          (fun j => isDirHamiltonCycle_subset (hCremham j))
      have hHreg : IsDigraphRegular H 1 :=
        isDigraphRegular_of_isDirHamiltonCycle (hCapham ilast)
      have hHsub : H ⊆ R1 := isDirHamiltonCycle_subset (hCapham ilast)
      have hHdegγ : ((1 : ℕ) : ℝ) ≤ γ * (n : ℝ) := by simpa using hγn
      have hUap_sub : Finset.univ.biUnion Cap ⊆ R1 :=
        biUnion_subset_of_forall_subset Cap (fun i => isDirHamiltonCycle_subset (hCapham i))
      have hUap_reg : IsDigraphRegular (Finset.univ.biUnion Cap) k := by
        have h := isDigraphRegular_biUnion' (D := R1) Cap hCapdisj hCapham
        rw [show Fintype.card (Fin k) = k by simp] at h
        exact h
      have hUap_eq : Finset.univ.biUnion Cap = R1 := by
        apply eq_of_subset_of_dOut_eq hUap_sub
        intro v
        rw [(hUap_reg v).1, (hR1reg v).1, hkr]
      have hHmemU : H ⊆ Finset.univ.biUnion Cap :=
        Finset.subset_biUnion_of_mem Cap (Finset.mem_univ ilast)
      have hUrem_eq : Urem = (Finset.univ.biUnion Cap) \ H := by
        ext x
        rw [Finset.mem_sdiff]
        constructor
        · intro hx
          obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
          refine ⟨Finset.mem_biUnion.mpr ⟨emb j, Finset.mem_univ _, hxj⟩, ?_⟩
          intro hxH
          have hne : emb j ≠ ilast := by
            intro h
            have hv : j.1 = k - 1 := by
              simpa using congrArg (fun i : Fin k => i.1) h
            have := j.isLt
            omega
          exact Finset.disjoint_left.mp (hCapdisj _ _ hne) hxj hxH
        · intro hx
          obtain ⟨hxU, hxH⟩ := hx
          obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hxU
          have hne : i ≠ ilast := by
            intro h
            apply hxH
            change x ∈ Cap ilast
            rw [← h]
            exact hxi
          have hlt : i.val < k - 1 := by
            have hltk := i.isLt
            have hnev : i.val ≠ k - 1 := by
              intro h
              apply hne
              exact Fin.ext h
            omega
          refine Finset.mem_biUnion.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, ?_⟩
          have hcast : emb ⟨i.val, hlt⟩ = i := by
            apply Fin.ext
            rfl
          simp only [Crem]
          rw [hcast]
          exact hxi
      have hR1eq : R1 = Urem ∪ H := by
        have h1 : (Finset.univ.biUnion Cap) \ H ∪ H = Finset.univ.biUnion Cap :=
          Finset.sdiff_union_of_subset hHmemU
        calc R1 = Finset.univ.biUnion Cap := hUap_eq.symm
          _ = ((Finset.univ.biUnion Cap) \ H) ∪ H := h1.symm
          _ = Urem ∪ H := by rw [← hUrem_eq]
      have hdisjUH : Disjoint Urem H := by
        rw [hUrem_eq]
        exact Finset.disjoint_sdiff.symm
      have harith : ra + 1 + (k - 1) + t = r := by
        omega
      exact ⟨k - 1, 1, Crem, Urem, H, hCremham, hCremdisj, rfl, hUremreg, hUremsub,
        hHreg, hHsub, le_rfl, hHdegγ, hR1eq, hdisjUH, harith⟩
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      let Crem : Fin k → Finset (V × V) := Cap
      let Urem : Finset (V × V) := Finset.univ.biUnion Crem
      let H : Finset (V × V) := R1 \ Urem
      have hUremreg : IsDigraphRegular Urem k := by
        have h := isDigraphRegular_biUnion' (D := R1) Cap hCapdisj hCapham
        rw [show Fintype.card (Fin k) = k by simp] at h
        exact h
      have hUremsub : Urem ⊆ R1 :=
        biUnion_subset_of_forall_subset Crem
          (fun j => isDirHamiltonCycle_subset (hCapham j))
      have hHreg : IsDigraphRegular H (r - ra - t - k) :=
        isDigraphRegular_sdiff hUremsub hR1reg hUremreg
      have hHsub : H ⊆ R1 := Finset.sdiff_subset
      have hR1eq : R1 = Urem ∪ H := (Finset.union_sdiff_of_subset hUremsub).symm
      have hdisjUH : Disjoint Urem H := Finset.disjoint_sdiff
      have harith : ra + d + k + t = r := by
        have h1 : d = r - ra - t - k := rfl
        omega
      exact ⟨k, d, Crem, Urem, H, fun j => hCapham j, hCapdisj, rfl, hUremreg, hUremsub,
        hHreg, hHsub, hd1, hd_le_γ, hR1eq, hdisjUH, harith⟩
  obtain ⟨krem, hdeg, Crem, Urem, H, hCremham, hCremdisj, hUremdef, hUremreg,
    hUremsub, hHreg, hHsub, hHdeg1, hHdegγ, hR1eq, hdisjUH, harith⟩ := hmain
  -- absorption
  have hHsubD : H ⊆ D := Finset.Subset.trans hHsub hR1D
  have hdisjHA : Disjoint H A := by
    rw [Finset.disjoint_left]
    intro x hxH hxA
    have hxR : x ∈ R := hR1sub (hHsub hxH)
    exact (Finset.mem_sdiff.mp hxR).2 hxA
  have hR1noV0 : ∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ R1 := by
    intro u v hu hv huv
    have huvR : (u, v) ∈ R := hR1sub huv
    obtain ⟨i, hi⟩ := hCcovcov u v hu hv huvR
    exact (Finset.mem_sdiff.mp huv).2
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
  have hHnoV0 : ∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H :=
    fun u v hu hv huv => hR1noV0 u v hu hv (hHsub huv)
  obtain ⟨Cabs, hCabsHam, hCabsDisj, hCabsUni⟩ :=
    hAbsorb hdeg hHdeg1 hHdegγ H hHsubD hdisjHA hHreg hHnoV0
  -- decompositions of the three blocks
  have hUcovDecomp : HasDirHamiltonDecomposition Ucov t := by
    refine ⟨Ccov, ?_, hCcovdisj, rfl⟩
    intro i
    exact isDirHamiltonCycle_mono_subset (hCcovham i) (hCcovU i)
  have hUremDecomp : HasDirHamiltonDecomposition Urem krem := by
    refine ⟨Crem, ?_, hCremdisj, ?_⟩
    · intro j
      have hsub : Crem j ⊆ Urem := by
        rw [hUremdef]
        exact Finset.subset_biUnion_of_mem Crem (Finset.mem_univ j)
      exact isDirHamiltonCycle_mono_subset (hCremham j) hsub
    · exact hUremdef.symm
  have hAbsDecomp : HasDirHamiltonDecomposition (A ∪ H) (ra + hdeg) :=
    ⟨Cabs, hCabsHam, hCabsDisj, hCabsUni⟩
  -- disjointness between the blocks
  have hdisjAUrem : Disjoint A Urem := by
    rw [Finset.disjoint_left]
    intro x hxA hxU
    have hxR : x ∈ R := hR1sub (hUremsub hxU)
    exact (Finset.mem_sdiff.mp hxR).2 hxA
  have hdisjAH_Urem : Disjoint (A ∪ H) Urem := by
    rw [Finset.disjoint_union_left]
    exact ⟨hdisjAUrem, hdisjUH.symm⟩
  have hdisjAUcov : Disjoint A Ucov := by
    rw [Finset.disjoint_left]
    intro x hxA hxU
    have hxR : x ∈ R := hUsub hxU
    exact (Finset.mem_sdiff.mp hxR).2 hxA
  have hdisjHUcov : Disjoint H Ucov := by
    rw [Finset.disjoint_left]
    intro x hxH hxU
    have hxR1 : x ∈ R1 := hHsub hxH
    exact (Finset.mem_sdiff.mp hxR1).2 hxU
  have hdisjUremUcov : Disjoint Urem Ucov := by
    rw [Finset.disjoint_left]
    intro x hxU hxUc
    have hxR1 : x ∈ R1 := hUremsub hxU
    exact (Finset.mem_sdiff.mp hxR1).2 hxUc
  have hdisj1 : Disjoint ((A ∪ H) ∪ Urem) Ucov := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, hdisjUremUcov⟩
    rw [Finset.disjoint_union_left]
    exact ⟨hdisjAUcov, hdisjHUcov⟩
  -- union
  have hRDeq : Ucov ∪ R1 = R := Finset.union_sdiff_of_subset hUsub
  have hunionD : ((A ∪ H) ∪ Urem) ∪ Ucov = D := by
    have hx : ∀ x : V × V, x ∈ ((A ∪ H) ∪ Urem) ∪ Ucov ↔ x ∈ D := by
      intro x
      have e1 : x ∈ A ∪ R ↔ x ∈ D := by rw [hADeq]
      have e2 : x ∈ Ucov ∪ R1 ↔ x ∈ R := by rw [hRDeq]
      have e3 : x ∈ Urem ∪ H ↔ x ∈ R1 := by rw [hR1eq]
      simp only [Finset.mem_union] at e1 e2 e3 ⊢
      tauto
    ext x
    exact hx x
  -- combine
  have hcomb1 := hasDirHamiltonDecomposition_union hdisjAH_Urem hAbsDecomp hUremDecomp
  have hcomb2 := hasDirHamiltonDecomposition_union hdisj1 hcomb1 hUcovDecomp
  have hfinal : HasDirHamiltonDecomposition D (ra + hdeg + krem + t) := by
    rw [← hunionD]
    exact hcomb2
  rwa [harith] at hfinal

end MainAssembly

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.SmallToKO
