import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.Main

/-!
# Directed Kühn–Osthus theorem from the three paper ingredients

Development file for the reduction of `DirectedKOStatement` from
`ApproxKOStatement` (Theorem 1.3), `CoverEdgesStatement` (Lemma 11.1) and
`RobustAbsorberStatement` (Lemma 11.2).
-/

set_option maxHeartbeats 4000000

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma dOut_union_of_disjoint {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    dOut (A ∪ B) v = dOut A v + dOut B v := by
  unfold dOut
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

omit [Fintype V] in
private lemma dIn_union_of_disjoint {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    dIn (A ∪ B) v = dIn A v + dIn B v := by
  unfold dIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

omit [Fintype V] in
private lemma dOut_sdiff {D A : Finset (V × V)} (hA : A ⊆ D) (v : V) :
    dOut (D \ A) v = dOut D v - dOut A v := by
  have h1 : Disjoint (D \ A) A := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp ha).2 hb
  have h2 : (D \ A) ∪ A = D := Finset.sdiff_union_of_subset hA
  have h := dOut_union_of_disjoint h1 v
  rw [h2] at h
  omega

omit [Fintype V] in
private lemma dIn_sdiff {D A : Finset (V × V)} (hA : A ⊆ D) (v : V) :
    dIn (D \ A) v = dIn D v - dIn A v := by
  have h1 : Disjoint (D \ A) A := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp ha).2 hb
  have h2 : (D \ A) ∪ A = D := Finset.sdiff_union_of_subset hA
  have h := dIn_union_of_disjoint h1 v
  rw [h2] at h
  omega

omit [Fintype V] in
private lemma dOut_biUnion_disjoint {ι : Type*} [Fintype ι] (C : ι → Finset (V × V))
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (v : V) :
    dOut (Finset.univ.biUnion C) v = ∑ i, dOut (C i) v := by
  unfold dOut
  have hfilt : (Finset.univ.biUnion C).filter (fun a => a.1 = v)
      = Finset.univ.biUnion (fun i => (C i).filter (fun a => a.1 = v)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    tauto
  have hcard := Finset.card_biUnion (s := Finset.univ)
    (t := fun i => (C i).filter (fun a => a.1 = v)) (by
      intro i _ j _ hij
      exact (hdisj i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [hfilt, hcard]

omit [Fintype V] in
private lemma dIn_biUnion_disjoint {ι : Type*} [Fintype ι] (C : ι → Finset (V × V))
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (v : V) :
    dIn (Finset.univ.biUnion C) v = ∑ i, dIn (C i) v := by
  unfold dIn
  have hfilt : (Finset.univ.biUnion C).filter (fun a => a.2 = v)
      = Finset.univ.biUnion (fun i => (C i).filter (fun a => a.2 = v)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    tauto
  have hcard := Finset.card_biUnion (s := Finset.univ)
    (t := fun i => (C i).filter (fun a => a.2 = v)) (by
      intro i _ j _ hij
      exact (hdisj i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [hfilt, hcard]

private lemma pred_succ_mod_eq {n a b : ℕ} (hn : 0 < n) (ha : a < n) (hb : b < n)
    (h : (a + 1) % n = b) : a = (b + n - 1) % n := by
  have ha1 : a + 1 ≤ n := by omega
  rcases Nat.lt_or_eq_of_le ha1 with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt] at h
    have hb1 : 1 ≤ b := by omega
    have hbn : b + n - 1 = a + n := by omega
    rw [hbn, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · rw [heq, Nat.mod_self] at h
    have hb0 : b = 0 := h.symm
    subst hb0
    have h2 : 0 + n - 1 = a := by omega
    rw [h2, Nat.mod_eq_of_lt ha]

private lemma succ_mod_pred_eq {n a b : ℕ} (hn : 0 < n) (hb : b < n)
    (h : a = (b + n - 1) % n) : (a + 1) % n = b := by
  subst h
  rcases Nat.eq_zero_or_pos b with hb0 | hbpos
  · subst hb0
    have hinner : (0 + n - 1) % n = n - 1 := by
      have h1 : 0 + n - 1 = n - 1 := by omega
      rw [h1]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hinner]
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  · have hbn : b + n - 1 = (b - 1) + n := by omega
    have hb1 : b - 1 < n := by omega
    have hinner : (b + n - 1) % n = b - 1 := by
      rw [hbn, Nat.add_mod_right, Nat.mod_eq_of_lt hb1]
    rw [hinner]
    have h2 : b - 1 + 1 = b := by omega
    rw [h2, Nat.mod_eq_of_lt hb]

private lemma dOut_image_dirCycleEdge (hn0 : 0 < Fintype.card V)
    (f : Fin (Fintype.card V) ≃ V) (v : V) :
    dOut (Finset.univ.image (dirCycleEdge hn0 f)) v = 1 := by
  classical
  unfold dOut
  let j : Fin (Fintype.card V) := f.symm v
  have hf : f j = v := Equiv.apply_symm_apply f v
  have hset : (Finset.univ.image (dirCycleEdge hn0 f)).filter (fun a => a.1 = v)
      = {(dirCycleEdge hn0 f j)} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      have hi : i = j := by
        have h' : f i = f j := by
          simp only [dirCycleEdge] at h
          rw [h, hf]
        exact f.injective h'
      rw [hi]
    · rintro rfl
      exact ⟨⟨j, rfl⟩, by simp [dirCycleEdge, hf]⟩
  rw [hset, Finset.card_singleton]

private lemma dIn_image_dirCycleEdge (hn0 : 0 < Fintype.card V)
    (f : Fin (Fintype.card V) ≃ V) (v : V) :
    dIn (Finset.univ.image (dirCycleEdge hn0 f)) v = 1 := by
  classical
  unfold dIn
  let n := Fintype.card V
  have hn : 0 < n := hn0
  let j : Fin n := f.symm v
  have hf : f j = v := Equiv.apply_symm_apply f v
  let i0 : Fin n := ⟨(j.1 + n - 1) % n, Nat.mod_lt _ hn⟩
  have hi0val : i0.1 = (j.1 + n - 1) % n := rfl
  have hi0prop : (⟨(i0.1 + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := by
    apply Fin.ext
    exact succ_mod_pred_eq hn j.2 hi0val
  have hset : (Finset.univ.image (dirCycleEdge hn0 f)).filter (fun a => a.2 = v)
      = {(dirCycleEdge hn0 f i0)} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      have h' : (⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := by
        apply f.injective
        simp only [dirCycleEdge] at h
        rw [h, hf]
      have hi : i = i0 := by
        apply Fin.ext
        have h2 := congrArg Fin.val h'
        exact pred_succ_mod_eq hn i.2 j.2 h2
      rw [hi]
    · rintro rfl
      refine ⟨⟨i0, rfl⟩, ?_⟩
      show f ⟨(i0.1 + 1) % Fintype.card V, Nat.mod_lt _ hn0⟩ = v
      exact (congrArg f hi0prop).trans hf
  rw [hset, Finset.card_singleton]

private lemma isDirHamiltonCycle_regular {D C : Finset (V × V)}
    (h : IsDirHamiltonCycle D C) : IsDigraphRegular C 1 := by
  obtain ⟨hn, hCD, f, hC⟩ := h
  intro v
  rw [hC]
  exact ⟨dOut_image_dirCycleEdge (by omega) f v, dIn_image_dirCycleEdge (by omega) f v⟩

end Helpers


section Removal

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma isDirHamiltonCycle_subset {D C : Finset (V × V)}
    (h : IsDirHamiltonCycle D C) : C ⊆ D := by
  obtain ⟨hn, hCD, f, hC⟩ := h
  exact hCD

private lemma isDirHamiltonCycle_mono {D D' C : Finset (V × V)} (hsub : D ⊆ D')
    (h : IsDirHamiltonCycle D C) : IsDirHamiltonCycle D' C := by
  obtain ⟨hn, hCD, f, hC⟩ := h
  exact ⟨hn, hCD.trans hsub, f, hC⟩

private lemma inNbrs_card (A : Finset (V × V)) (v : V) : (inNbrs A v).card = dIn A v := by
  classical
  unfold inNbrs dIn
  refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.2, rfl⟩
  · intro a _ b _ h
    exact congrArg Prod.fst h
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine ⟨p.1, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by
        have hpeq : (p.1, v) = p := Prod.ext rfl hp.2.symm
        rw [hpeq]; exact hp.1⟩
    · exact Prod.ext rfl hp.2.symm

private lemma inNbrs_inter_card_le (D A : Finset (V × V)) (S : Finset V) (v : V) :
    (inNbrs D v ∩ S).card ≤ (inNbrs (D \ A) v ∩ S).card + (inNbrs A v).card := by
  classical
  have hsub : inNbrs D v ∩ S ⊆ (inNbrs (D \ A) v ∩ S) ∪ inNbrs A v := by
    intro u hu
    rw [Finset.mem_inter] at hu
    obtain ⟨hu1, hu2⟩ := hu
    rw [inNbrs] at hu1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1
    by_cases hA : (u, v) ∈ A
    · exact Finset.mem_union_right _ (by simp [inNbrs, hA])
    · refine Finset.mem_union_left _ ?_
      simp only [Finset.mem_inter, inNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff]
      exact ⟨⟨hu1, hA⟩, hu2⟩
  calc (inNbrs D v ∩ S).card ≤ ((inNbrs (D \ A) v ∩ S) ∪ inNbrs A v).card :=
        Finset.card_le_card hsub
    _ ≤ (inNbrs (D \ A) v ∩ S).card + (inNbrs A v).card := Finset.card_union_le _ _

private lemma isRobustOutExpander_sdiff {D A : Finset (V × V)} {n : ℕ} {ν ν' τ ra : ℝ}
    (hcard : Fintype.card V = n) (hn : 0 < n)
    (hexp : IsRobustOutExpander ν τ D)
    (hdIn : ∀ v : V, (dIn A v : ℝ) ≤ ra)
    (hν'0 : 0 < ν') (hν'le : ν' ≤ τ) (hν'ν : ν' ≤ ν)
    (hν : ν' * (n : ℝ) + ra ≤ ν * (n : ℝ)) :
    IsRobustOutExpander ν' τ (D \ A) := by
  refine ⟨hν'le, hexp.2.1, ?_⟩
  intro S hS1 hS2
  have h := hexp.2.2 S hS1 hS2
  have hsub : robustOutNbrs ν D S ⊆ robustOutNbrs ν' (D \ A) S := by
    intro x hx
    simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hx' : ν * (n : ℝ) ≤ ((inNbrs D x ∩ S).card : ℝ) := by rwa [hcard] at hx
    have hle := inNbrs_inter_card_le D A S x
    have hle' : ((inNbrs D x ∩ S).card : ℝ) ≤ ((inNbrs (D \ A) x ∩ S).card : ℝ) + ra := by
      have h1 : ((inNbrs D x ∩ S).card : ℝ)
          ≤ ((inNbrs (D \ A) x ∩ S).card + (inNbrs A x).card : ℕ) := by
        exact_mod_cast hle
      have h2 : ((inNbrs A x).card : ℝ) = (dIn A x : ℝ) := by rw [inNbrs_card]
      have h3 : (dIn A x : ℝ) ≤ ra := hdIn x
      push_cast at h1
      linarith
    have : ν' * (n : ℝ) ≤ ((inNbrs (D \ A) x ∩ S).card : ℝ) := by linarith
    rwa [hcard]
  have h' : (S.card : ℝ) + ν * (n : ℝ) ≤ ((robustOutNbrs ν D S).card : ℝ) := by
    rwa [hcard] at h
  calc (S.card : ℝ) + ν' * (Fintype.card V : ℝ)
      = (S.card : ℝ) + ν' * (n : ℝ) := by rw [hcard]
    _ ≤ (S.card : ℝ) + ν * (n : ℝ) := by
        have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have := mul_le_mul_of_nonneg_right hν'ν hnR
        linarith
    _ ≤ ((robustOutNbrs ν D S).card : ℝ) := h'
    _ ≤ ((robustOutNbrs ν' (D \ A) S).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub

private lemma isRobustOutExpander_mono_tau {D : Finset (V × V)} {ν τ τ' : ℝ}
    (hexp : IsRobustOutExpander ν τ D) (hττ' : τ ≤ τ') (hτ'1 : τ' < 1) :
    IsRobustOutExpander ν τ' D := by
  refine ⟨le_trans hexp.1 hττ', hτ'1, ?_⟩
  intro S hS1 hS2
  have hc : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hS1' : τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) := by nlinarith
  have hS2' : (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) := by nlinarith
  exact hexp.2.2 S hS1' hS2'

private lemma biUnion_cycles_regular {ι : Type*} [Fintype ι] {D : Finset (V × V)}
    (C : ι → Finset (V × V)) (hcyc : ∀ i, IsDirHamiltonCycle D (C i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    IsDigraphRegular (Finset.univ.biUnion C) (Fintype.card ι) := by
  intro v
  have hreg : ∀ i, IsDigraphRegular (C i) 1 := fun i => isDirHamiltonCycle_regular (hcyc i)
  constructor
  · rw [dOut_biUnion_disjoint C hdisj v]
    simp [fun i => (hreg i v).1]
  · rw [dIn_biUnion_disjoint C hdisj v]
    simp [fun i => (hreg i v).2]

private lemma biUnion_subset_of {ι : Type*} [Fintype ι] {D : Finset (V × V)}
    (C : ι → Finset (V × V))
    (h : ∀ i, C i ⊆ D) : (Finset.univ.biUnion C) ⊆ D := by
  intro a ha
  rw [Finset.mem_biUnion] at ha
  obtain ⟨i, _, hi⟩ := ha
  exact h i hi

private lemma dOut_le_card (D : Finset (V × V)) (v : V) : dOut D v ≤ Fintype.card V := by
  unfold dOut
  have hinj : Set.InjOn Prod.snd (D.filter (fun a => a.1 = v) : Set (V × V)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    exact Prod.ext (ha.2.trans hb.2.symm) hab
  calc (D.filter (fun a => a.1 = v)).card
      = ((D.filter (fun a => a.1 = v)).image Prod.snd).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card V := Finset.card_univ

private lemma ceil_lt_add_one (x : ℝ) (hx : 0 < x) :
    (Nat.ceil x : ℝ) < x + 1 := by
  by_contra h
  push_neg at h
  have h1 : x ≤ ((Nat.ceil x - 1 : ℕ) : ℝ) := by
    have hpos : 1 ≤ Nat.ceil x := Nat.ceil_pos.mpr hx
    push_cast [hpos]
    linarith
  have h2 : Nat.ceil x ≤ Nat.ceil x - 1 := Nat.ceil_le.mpr h1
  have hpos : 1 ≤ Nat.ceil x := Nat.ceil_pos.mpr hx
  omega

end Removal


section Assembly

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux

theorem directed_ko_of_ingredients
    (hApprox : ApproxKOStatement)
    (hCover : CoverEdgesStatement)
    (hAbsorb : RobustAbsorberStatement) :
    DirectedKOStatement := by
  intro α hα0 hα1
  obtain ⟨τa, hτa0, hτa1, hAbs⟩ := hAbsorb α hα0 hα1
  obtain ⟨τp, hτp0, hτp1, hApr⟩ := hApprox (α / 2) (by linarith) (by linarith)
  let τ : ℝ := min τa (min τp (α / 8))
  have hτ0 : 0 < τ := by
    simp only [τ]
    exact lt_min hτa0 (lt_min hτp0 (by linarith))
  have hτ1 : τ < 1 := by
    simp only [τ]
    exact lt_of_le_of_lt (min_le_left _ _) hτa1
  have hτa : τ ≤ τa := by simp only [τ]; exact min_le_left _ _
  have hτp : τ ≤ τp := by
    simp only [τ]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hτα : τ ≤ α / 8 := by
    simp only [τ]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨τ, hτ0, hτ1, ?_⟩
  intro ν hν0 hντ
  have hντa : ν ≤ τa := le_trans hντ hτa
  have hντp : ν ≤ τp := le_trans hντ hτp
  have hντα : ν ≤ α / 8 := le_trans hντ hτα
  let δ0 : ℝ := min (ν / 32) (α / 32)
  have hδ00 : 0 < δ0 := by
    simp only [δ0]; exact lt_min (by linarith) (by linarith)
  have hδ01 : δ0 < 1 := by
    have h1 : δ0 ≤ ν / 32 := by simp only [δ0]; exact min_le_left _ _
    linarith
  have hδ0ν : δ0 ≤ ν / 32 := by simp only [δ0]; exact min_le_left _ _
  have hδ0α : δ0 ≤ α / 32 := by simp only [δ0]; exact min_le_right _ _
  let η : ℝ := δ0 / 2
  have hη0 : 0 < η := by simp only [η]; linarith
  have hη1 : η < 1 := by simp only [η]; linarith
  obtain ⟨nA, hnA3, hAprop⟩ := hAbs ν hν0 hντa δ0 hδ00 hδ01
  obtain ⟨nP, hnP3, hPprop⟩ := hApr (ν / 4) (by linarith) (by linarith) η hη0 hη1
  obtain ⟨nC, hnC3, hCprop⟩ := hCover (α / 2) δ0 (ν / 2) τ (by linarith) (by linarith)
      hδ00 hδ01 (by linarith) (by linarith) hτ1 (by linarith [hδ0α]) (by linarith [hδ0ν])
      (by linarith)
  let Cbig : ℕ := Nat.ceil (256 / (α * δ0))
  have hCbig : 256 / (α * δ0) ≤ (Cbig : ℝ) := Nat.le_ceil _
  let n0 : ℕ := max 3 (max nA (max nP (max nC Cbig)))
  have hn0_3 : 3 ≤ n0 := by simp only [n0]; omega
  have hn0_A : nA ≤ n0 := by simp only [n0]; omega
  have hn0_P : nP ≤ n0 := by simp only [n0]; omega
  have hn0_C : nC ≤ n0 := by simp only [n0]; omega
  have hn0_Cbig : Cbig ≤ n0 := by simp only [n0]; omega
  refine ⟨n0, hn0_3, ?_⟩
  intro n hn V instFV instDE hcard D hloop hexp r hr hreg
  have hn3 : 3 ≤ n := le_trans hn0_3 hn
  have hnA : nA ≤ n := le_trans hn0_A hn
  have hnP : nP ≤ n := le_trans hn0_P hn
  have hnC : nC ≤ n := le_trans hn0_C hn
  have hnCbig : (Cbig : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans hn0_Cbig hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hbig : 256 / (α * δ0) ≤ (n : ℝ) := le_trans hCbig hnCbig
  have hαδ0 : 0 < α * δ0 := mul_pos hα0 hδ00
  have hn256 : 256 ≤ α * δ0 * n := by
    have h1 := (div_le_iff₀ hαδ0).mp hbig
    have h2 : (n : ℝ) * (α * δ0) = α * δ0 * n := by ring
    linarith
  have hδn256 : 256 ≤ δ0 * n := by
    have h1 : 0 ≤ δ0 * n := by positivity
    nlinarith [hn256, hα0, hα1, h1]
  have hαn256 : 256 ≤ α * n := by
    have h1 : 0 ≤ α * n := by positivity
    nlinarith [hn256, hδ00, hδ01, h1]
  have hr32 : 32 ≤ r := by
    have h1 : (32 : ℝ) ≤ (r : ℝ) := by linarith [hr, hαn256]
    exact_mod_cast h1
  have hr32R : (32 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr32
  have hr_le_n : r ≤ n := by
    have hVpos : 0 < Fintype.card V := by rw [hcard]; omega
    have hne : Nonempty V := Fintype.card_pos_iff.mp hVpos
    obtain ⟨v⟩ := hne
    have h1 : dOut D v = r := (hreg v).1
    have h2 : dOut D v ≤ Fintype.card V := dOut_le_card D v
    omega
  have hr_le_nR : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr_le_n
  let κ : ℕ := Nat.ceil (η * (r : ℝ))
  have hκ_ge : η * (r : ℝ) ≤ (κ : ℝ) := Nat.le_ceil _
  have hηr_pos : 0 < η * (r : ℝ) := by positivity
  have hκ_lt : (κ : ℝ) < η * (r : ℝ) + 1 := ceil_lt_add_one _ hηr_pos
  have hκ1 : 1 ≤ κ := by
    have hpos : 0 < κ := Nat.ceil_pos.mpr hηr_pos
    omega
  have hκ_le_δn : (κ : ℝ) ≤ δ0 * n := by
    have h1 : η * (r : ℝ) ≤ (δ0 / 2) * (n : ℝ) := by
      have h2 : η * (r : ℝ) = (δ0 / 2) * (r : ℝ) := by simp [η]
      rw [h2]
      exact mul_le_mul_of_nonneg_left hr_le_nR (by linarith)
    have h2 : (δ0 / 2) * (n : ℝ) + 1 ≤ δ0 * n := by linarith [hδn256]
    linarith
  -- absorber
  have hexp_a : IsRobustOutExpander ν τa D :=
    isRobustOutExpander_mono_tau hexp hτa hτa1
  obtain ⟨A, ra, V0, hAD, hAreg, hra_le, hV0_le, hAbsorbProp⟩ :=
    hAprop n hnA (V := V) hcard D hloop hexp_a r hr hreg κ hκ1 hκ_le_δn
  have hra_le_r : ra ≤ r := by
    have h1 : (ra : ℝ) ≤ (α / 32) * (n : ℝ) := by
      have h2 : δ0 * (n : ℝ) ≤ (α / 32) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hδ0α (le_of_lt hnpos)
      linarith
    have h2 : (α / 32) * (n : ℝ) ≤ (r : ℝ) := by
      have h3 : (α / 32) ≤ α := by linarith
      have h4 : (α / 32) * (n : ℝ) ≤ α * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h3 (le_of_lt hnpos)
      linarith
    exact_mod_cast le_trans h1 h2
  -- D1 = D \ A
  let D1 : Finset (V × V) := D \ A
  have hD1sub : D1 ⊆ D := Finset.sdiff_subset
  have hD1loop : IsLooplessDigraph D1 := fun a ha => hloop a (hD1sub ha)
  have hD1reg : IsDigraphRegular D1 (r - ra) := by
    intro v
    constructor
    · show dOut (D \ A) v = r - ra
      rw [dOut_sdiff hAD v, (hreg v).1, (hAreg v).1]
    · show dIn (D \ A) v = r - ra
      rw [dIn_sdiff hAD v, (hreg v).2, (hAreg v).2]
  have hD1exp : IsRobustOutExpander (ν / 2) τ D1 := by
    have h := isRobustOutExpander_sdiff (D := D) (A := A) (n := n) (ν := ν) (ν' := ν / 2)
      (τ := τ) (ra := (ra : ℝ)) hcard (by omega) hexp ?_ (by linarith) (by linarith)
      (by linarith) ?_
    · simpa [D1] using h
    · intro v; rw [(hAreg v).2]
    · nlinarith [hra_le, hδ0ν, hnpos]
  have hD1min : ∀ v : V, (α / 2) * (n : ℝ) ≤ (dOut D1 v : ℝ) ∧
      (α / 2) * (n : ℝ) ≤ (dIn D1 v : ℝ) := by
    intro v
    have hge : (α / 2) * (n : ℝ) ≤ ((r - ra : ℕ) : ℝ) := by
      have hcast : ((r - ra : ℕ) : ℝ) = (r : ℝ) - (ra : ℝ) := by
        push_cast [hra_le_r]; ring
      rw [hcast]
      have h1 : (ra : ℝ) ≤ (α / 32) * (n : ℝ) := by
        have h2 : δ0 * (n : ℝ) ≤ (α / 32) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hδ0α (le_of_lt hnpos)
        linarith
      have h3 : (α / 32) * (n : ℝ) ≤ α * (n : ℝ) := by
        have h4 : (α / 32) ≤ α := by linarith
        exact mul_le_mul_of_nonneg_right h4 (le_of_lt hnpos)
      linarith
    constructor
    · rw [(hD1reg v).1]; exact hge
    · rw [(hD1reg v).2]; exact hge
  -- cover
  obtain ⟨t, ht_le, Cc, hCccyc, hCcdisj, hCccov⟩ :=
    hCprop n hnC (V := V) hcard D1 hD1loop hD1exp hD1min V0 hV0_le
  let Uc : Finset (V × V) := Finset.univ.biUnion Cc
  have hCcd : ∀ i, Cc i ⊆ D1 := fun i => isDirHamiltonCycle_subset (hCccyc i)
  have hUcsub : Uc ⊆ D1 := biUnion_subset_of Cc hCcd
  have hUcreg : IsDigraphRegular Uc t := by
    have h := biUnion_cycles_regular Cc hCccyc hCcdisj
    simpa [Uc] using h
  -- D2 = D1 \ Uc
  let D2 : Finset (V × V) := D1 \ Uc
  have hD2sub : D2 ⊆ D1 := Finset.sdiff_subset
  have hD2subD : D2 ⊆ D := subset_trans hD2sub hD1sub
  have hD2loop : IsLooplessDigraph D2 := fun a ha => hD1loop a (hD2sub ha)
  have hD2reg : IsDigraphRegular D2 (r - ra - t) := by
    intro v
    constructor
    · show dOut (D1 \ Uc) v = r - ra - t
      rw [dOut_sdiff hUcsub v, (hD1reg v).1, (hUcreg v).1]
    · show dIn (D1 \ Uc) v = r - ra - t
      rw [dIn_sdiff hUcsub v, (hD1reg v).2, (hUcreg v).2]
  have hD2exp : IsRobustOutExpander (ν / 4) τ D2 := by
    have h := isRobustOutExpander_sdiff (D := D1) (A := Uc) (n := n) (ν := ν / 2)
      (ν' := ν / 4) (τ := τ) (ra := (t : ℝ)) hcard (by omega) hD1exp ?_ (by linarith)
      (by linarith) (by linarith) ?_
    · simpa [D2] using h
    · intro v; rw [(hUcreg v).2]
    · nlinarith [ht_le, hδ0ν, hnpos]
  have hD2noV0 : ∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ D2 := by
    intro u v hu hv hmem
    have h1 : (u, v) ∈ D1 := hD2sub hmem
    have h2 : (u, v) ∉ Uc := (Finset.mem_sdiff.mp hmem).2
    obtain ⟨i, hi⟩ := hCccov u v hu hv h1
    exact h2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
  -- numeric bounds for r2
  have hra_t_le : (ra : ℝ) + (t : ℝ) ≤ (α / 16) * (n : ℝ) := by
    have h1 : (ra : ℝ) ≤ (α / 32) * (n : ℝ) := by nlinarith [hra_le, hδ0α, hnpos]
    have h2 : (t : ℝ) ≤ (α / 32) * (n : ℝ) := by nlinarith [ht_le, hδ0α, hnpos]
    linarith
  have hra_t_le_r : ra + t ≤ r := by
    have h1 : ((ra + t : ℕ) : ℝ) ≤ (r : ℝ) := by
      push_cast
      nlinarith [hra_t_le, hr]
    exact_mod_cast h1
  have hr2_eq : ((r - ra - t : ℕ) : ℝ) = (r : ℝ) - (ra : ℝ) - (t : ℝ) := by
    have h1 : r - ra - t = r - (ra + t) := by omega
    rw [h1, Nat.cast_sub hra_t_le_r, Nat.cast_add]
    ring
  have hr2_ge : (15 / 16 : ℝ) * (r : ℝ) ≤ ((r - ra - t : ℕ) : ℝ) := by
    rw [hr2_eq]; nlinarith [hra_t_le, hr]
  have hD2min : ∀ v : V, (α / 2) * (n : ℝ) ≤ (dOut D2 v : ℝ) ∧
      (α / 2) * (n : ℝ) ≤ (dIn D2 v : ℝ) := by
    intro v
    have hge : (α / 2) * (n : ℝ) ≤ ((r - ra - t : ℕ) : ℝ) := by
      nlinarith [hr2_ge, hr32R, hr]
    constructor
    · rw [(hD2reg v).1]; exact hge
    · rw [(hD2reg v).2]; exact hge
  -- approx
  have hr2_ge' : (α / 2) * (n : ℝ) ≤ ((r - ra - t : ℕ) : ℝ) := by
    nlinarith [hr2_ge, hr32R, hr]
  have hD2exp_p : IsRobustOutExpander (ν / 4) τp D2 :=
    isRobustOutExpander_mono_tau hD2exp hτp hτp1
  obtain ⟨k, hk_ge, hk_le, Capp, hCappcyc, hCappdisj⟩ :=
    hPprop n hnP (V := V) hcard D2 hD2loop hD2exp_p (r - ra - t) hr2_ge' hD2reg
  -- κ ≤ r2 and the subfamily of approximate cycles with leftover κ
  have hκ_le_r2 : κ ≤ r - ra - t := by
    have hκr : (κ : ℝ) < (r : ℝ) / 32 := by
      have hδ : η ≤ α / 64 := by
        change δ0 / 2 ≤ α / 64
        linarith [hδ0α]
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
      have h2 : η * (r : ℝ) ≤ (α / 64) * (r : ℝ) := by
        have hηe : η = δ0 / 2 := rfl
        rw [hηe]
        exact mul_le_mul_of_nonneg_right hδ hr0
      have h3 : (α / 64) * (r : ℝ) ≤ (r : ℝ) / 64 := by nlinarith [hr0, hα1, hr32R]
      have h1 : η * (r : ℝ) ≤ (r : ℝ) / 64 := le_trans h2 h3
      linarith [hκ_lt, h1, hr32R]
    have hlt : (κ : ℝ) < ((r - ra - t : ℕ) : ℝ) := by
      rw [hr2_eq]
      nlinarith [hκr, hra_t_le, hr, hr32R]
    exact_mod_cast le_of_lt hlt
  have hm'_le_k : r - ra - t - κ ≤ k := by
    have hηr2 : η * ((r - ra - t : ℕ) : ℝ) ≤ (κ : ℝ) := by
      have h1 : ((r - ra - t : ℕ) : ℝ) ≤ (r : ℝ) := by
        rw [hr2_eq]; nlinarith [hra_t_le, hr]
      have h2 : η * ((r - ra - t : ℕ) : ℝ) ≤ η * (r : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hη0)
      exact le_trans h2 hκ_ge
    have hcast2 : ((r - ra - t - κ : ℕ) : ℝ) = ((r - ra - t : ℕ) : ℝ) - (κ : ℝ) := by
      push_cast [hκ_le_r2]; ring
    have : ((r - ra - t - κ : ℕ) : ℝ) ≤ (k : ℝ) := by
      rw [hcast2]
      linarith [hk_ge, hηr2]
    exact_mod_cast this
  let C' : Fin (r - ra - t - κ) → Finset (V × V) :=
    fun i => Capp (Fin.castLE hm'_le_k i)
  have hC'cyc : ∀ i, IsDirHamiltonCycle D2 (C' i) := fun i => hCappcyc _
  have hC'disj : ∀ i j, i ≠ j → Disjoint (C' i) (C' j) := by
    intro i j hij
    refine hCappdisj _ _ ?_
    intro h
    have hval : i.1 = j.1 := congrArg (fun x : Fin k => x.1) h
    exact hij (Fin.ext hval)
  let U : Finset (V × V) := Finset.univ.biUnion C'
  have hC'sub : ∀ i, C' i ⊆ D2 := fun i => isDirHamiltonCycle_subset (hC'cyc i)
  have hUsub : U ⊆ D2 := biUnion_subset_of C' hC'sub
  have hUreg : IsDigraphRegular U (r - ra - t - κ) := by
    have h := biUnion_cycles_regular C' hC'cyc hC'disj
    simpa [U] using h
  let H : Finset (V × V) := D2 \ U
  have hHsubD2 : H ⊆ D2 := Finset.sdiff_subset
  have hHreg : IsDigraphRegular H κ := by
    intro v
    constructor
    · show dOut (D2 \ U) v = κ
      rw [dOut_sdiff hUsub v, (hD2reg v).1, (hUreg v).1]
      omega
    · show dIn (D2 \ U) v = κ
      rw [dIn_sdiff hUsub v, (hD2reg v).2, (hUreg v).2]
      omega
  have hHsubD : H ⊆ D := subset_trans hHsubD2 hD2subD
  have hHdisjA : Disjoint H A := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have ha1 : a ∈ D1 := hD2sub (Finset.mem_sdiff.mp ha).1
    exact (Finset.mem_sdiff.mp ha1).2 hb
  have hHV0 : ∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H := by
    intro u v hu hv hmem
    exact hD2noV0 u v hu hv (Finset.mem_sdiff.mp hmem).1
  obtain ⟨Ca, hCacyc, hCadisj, hCaunion⟩ := hAbsorbProp H hHsubD hHdisjA hHreg hHV0
  -- assemble
  have hAHsub : A ∪ H ⊆ D := Finset.union_subset hAD hHsubD
  have hCc_sub_D : ∀ a, Cc a ⊆ D := fun a => subset_trans (hCcd a) hD1sub
  have hC'_sub_D : ∀ b, C' b ⊆ D := fun b => subset_trans (hC'sub b) hD2subD
  have hCa_sub_D : ∀ c, Ca c ⊆ D := by
    intro c x hx
    have hmem : x ∈ Finset.univ.biUnion Ca :=
      Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hx⟩
    rw [hCaunion] at hmem
    exact hAHsub hmem
  have hCc_sub_Uc : ∀ a, Cc a ⊆ Uc := fun a x hx =>
    Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hx⟩
  have hC'_sub_U : ∀ b, C' b ⊆ U := fun b x hx =>
    Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hx⟩
  have hCa_sub_AH : ∀ c, Ca c ⊆ A ∪ H := by
    intro c x hx
    have hmem : x ∈ Finset.univ.biUnion Ca :=
      Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hx⟩
    rwa [hCaunion] at hmem
  have hdisj_A_D1 : Disjoint A D1 := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 hx
  have hdisj_D2_Uc : Disjoint D2 Uc := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 hy
  have hdisj_H_U : Disjoint H U := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 hy
  have hdisj_A_U : Disjoint A U :=
    hdisj_A_D1.mono (le_refl A) (subset_trans hUsub hD2sub)
  have hrt : t + (r - ra - t - κ) + (ra + κ) = r := by omega
  let e0 : ((Fin t ⊕ Fin (r - ra - t - κ)) ⊕ Fin (ra + κ)) ≃ Fin r :=
    Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_sum, Fintype.card_fin]
      exact hrt)
  let e : Fin r ≃ ((Fin t ⊕ Fin (r - ra - t - κ)) ⊕ Fin (ra + κ)) := e0.symm
  let Cfin : Fin r → Finset (V × V) := fun i =>
    match e i with
    | Sum.inl (Sum.inl a) => Cc a
    | Sum.inl (Sum.inr b) => C' b
    | Sum.inr c => Ca c
  refine ⟨Cfin, ?_, ?_, ?_⟩
  · intro i
    rcases h : e i with (a | b) | c
    · simp only [Cfin, h]
      exact isDirHamiltonCycle_mono hD1sub (hCccyc a)
    · simp only [Cfin, h]
      exact isDirHamiltonCycle_mono hD2subD (hC'cyc b)
    · simp only [Cfin, h]
      exact isDirHamiltonCycle_mono hAHsub (hCacyc c)
  · intro i j hij
    have hne : e i ≠ e j := fun h => hij (e.injective h)
    rcases hi : e i with (ai | bi) | ci <;> rcases hj : e j with (aj | bj) | cj
    · simp only [Cfin, hi, hj]
      exact hCcdisj ai aj (by intro h; exact hne (by rw [hi, hj, h]))
    · simp only [Cfin, hi, hj]
      exact (hdisj_D2_Uc.mono (hC'sub bj) (hCc_sub_Uc ai)).symm
    · simp only [Cfin, hi, hj]
      have h1 : Disjoint (Cc ai) A := hdisj_A_D1.symm.mono (hCcd ai) (le_refl A)
      have h2 : Disjoint (Cc ai) H :=
        (hdisj_D2_Uc.mono hHsubD2 (hCc_sub_Uc ai)).symm
      rw [Finset.disjoint_left] at h1 h2 ⊢
      intro x hx hy
      rcases Finset.mem_union.mp (hCa_sub_AH cj hy) with h | h
      · exact h1 hx h
      · exact h2 hx h
    · simp only [Cfin, hi, hj]
      exact hdisj_D2_Uc.mono (hC'sub bi) (hCc_sub_Uc aj)
    · simp only [Cfin, hi, hj]
      exact hC'disj bi bj (by intro h; exact hne (by rw [hi, hj, h]))
    · simp only [Cfin, hi, hj]
      have h1 : Disjoint (C' bi) A := hdisj_A_U.symm.mono (hC'_sub_U bi) (le_refl A)
      have h2 : Disjoint (C' bi) H := hdisj_H_U.symm.mono (hC'_sub_U bi) (le_refl H)
      rw [Finset.disjoint_left] at h1 h2 ⊢
      intro x hx hy
      rcases Finset.mem_union.mp (hCa_sub_AH cj hy) with h | h
      · exact h1 hx h
      · exact h2 hx h
    · simp only [Cfin, hi, hj]
      have hAc : Disjoint A (Cc aj) := hdisj_A_D1.mono (le_refl A) (hCcd aj)
      have hHc : Disjoint H (Cc aj) := hdisj_D2_Uc.mono hHsubD2 (hCc_sub_Uc aj)
      rw [Finset.disjoint_left] at hAc hHc ⊢
      intro x hx hy
      rcases Finset.mem_union.mp (hCa_sub_AH ci hx) with h | h
      · exact hAc h hy
      · exact hHc h hy
    · simp only [Cfin, hi, hj]
      have hAu : Disjoint A (C' bj) := hdisj_A_U.mono (le_refl A) (hC'_sub_U bj)
      have hHu : Disjoint H (C' bj) := hdisj_H_U.mono (le_refl H) (hC'_sub_U bj)
      rw [Finset.disjoint_left] at hAu hHu ⊢
      intro x hx hy
      rcases Finset.mem_union.mp (hCa_sub_AH ci hx) with h | h
      · exact hAu h hy
      · exact hHu h hy
    · simp only [Cfin, hi, hj]
      exact hCadisj ci cj (by intro h; exact hne (by rw [hi, hj, h]))
  · have hce : Uc = Finset.univ.biUnion Cc := rfl
    have hUe : U = Finset.univ.biUnion C' := rfl
    have hbij0 : Finset.univ.biUnion Cfin
        = Finset.univ.biUnion Cc ∪ Finset.univ.biUnion C' ∪ Finset.univ.biUnion Ca := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Cfin]
      constructor
      · rintro ⟨i, hi⟩
        rcases h : e i with (a | b) | c
        · simp only [h] at hi
          exact Or.inl (Or.inl ⟨a, hi⟩)
        · simp only [h] at hi
          exact Or.inl (Or.inr ⟨b, hi⟩)
        · simp only [h] at hi
          exact Or.inr ⟨c, hi⟩
      · rintro ((⟨a, ha⟩ | ⟨b, hb⟩) | ⟨c, hc⟩)
        · exact ⟨e.symm (Sum.inl (Sum.inl a)), by simp only [Equiv.apply_symm_apply]; exact ha⟩
        · exact ⟨e.symm (Sum.inl (Sum.inr b)), by simp only [Equiv.apply_symm_apply]; exact hb⟩
        · exact ⟨e.symm (Sum.inr c), by simp only [Equiv.apply_symm_apply]; exact hc⟩
    have hbij : Finset.univ.biUnion Cfin = Uc ∪ U ∪ (A ∪ H) := by
      rw [hce, hUe, ← hCaunion]
      exact hbij0
    have h1 : U ∪ H = D2 := by
      apply Finset.Subset.antisymm
      · intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · exact hUsub h
        · exact (Finset.mem_sdiff.mp h).1
      · intro x hx
        by_cases h : x ∈ U
        · exact Finset.mem_union.mpr (Or.inl h)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx, h⟩))
    have h2 : Uc ∪ D2 = D1 := by
      apply Finset.Subset.antisymm
      · intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · exact hUcsub h
        · exact hD2sub h
      · intro x hx
        by_cases h : x ∈ Uc
        · exact Finset.mem_union.mpr (Or.inl h)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx, h⟩))
    have h3 : D1 ∪ A = D := Finset.sdiff_union_of_subset hAD
    rw [hbij]
    calc Uc ∪ U ∪ (A ∪ H) = Uc ∪ (U ∪ (A ∪ H)) := by
          ext x; simp only [Finset.mem_union]; tauto
      _ = Uc ∪ (A ∪ (U ∪ H)) := by ext x; simp only [Finset.mem_union]; tauto
      _ = Uc ∪ (A ∪ D2) := by rw [h1]
      _ = A ∪ (Uc ∪ D2) := by ext x; simp only [Finset.mem_union]; tauto
      _ = A ∪ D1 := by rw [h2]
      _ = D1 ∪ A := Finset.union_comm _ _
      _ = D := h3

theorem directed_ko : DirectedKOStatement :=
  directed_ko_of_ingredients
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.approx_ko
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.cover_edges
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.robust_absorber

end Assembly

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO
