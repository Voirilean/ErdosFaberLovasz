import ErdosFaberLovasz.Specs.Thm39DirAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Main

section Basic

variable {V : Type} [Fintype V] [DecidableEq V]

lemma card_inNbrs_le_dIn (D : Finset (V × V)) (x : V) :
    (inNbrs D x).card ≤ dIn D x := by
  classical
  have hsub : (inNbrs D x).image (fun u : V => (u, x)) ⊆ D.filter (fun a => a.2 = x) := by
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨u, hu, rfl⟩ := ha
    rw [inNbrs, Finset.mem_filter] at hu
    exact Finset.mem_filter.mpr ⟨hu.2, rfl⟩
  have hcard := Finset.card_le_card hsub
  have hinj : Function.Injective (fun u : V => (u, x)) := by
    intro u w h
    exact congrArg Prod.fst h
  rw [Finset.card_image_of_injective _ hinj] at hcard
  simpa [dIn] using hcard

lemma robustOutNbrs_subset_sdiff
    (D A : Finset (V × V)) (hAD : A ⊆ D) (ν : ℝ) (ra : ℕ)
    (hAreg : IsDigraphRegular A ra)
    (hsmall : (ra : ℝ) ≤ (ν / 2) * (Fintype.card V : ℝ)) :
    ∀ S : Finset V, robustOutNbrs ν D S ⊆ robustOutNbrs (ν / 2) (D \ A) S := by
  classical
  intro S x hx
  rw [robustOutNbrs, Finset.mem_filter] at hx ⊢
  obtain ⟨-, hxineq⟩ := hx
  have hP : ν * (Fintype.card V : ℝ) ≤ ((inNbrs D x ∩ S).card : ℝ) := hxineq
  have hQsubP : inNbrs (D \ A) x ∩ S ⊆ inNbrs D x ∩ S := by
    intro u hu
    have hu1 : u ∈ inNbrs (D \ A) x := (Finset.mem_inter.mp hu).1
    have huS : u ∈ S := (Finset.mem_inter.mp hu).2
    have huD : (u, x) ∈ D := by
      have h := hu1
      rw [inNbrs, Finset.mem_filter] at h
      exact (Finset.mem_sdiff.mp h.2).1
    rw [Finset.mem_inter]
    refine ⟨?_, huS⟩
    rw [inNbrs, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, huD⟩
  have hPdiff : (inNbrs D x ∩ S) \ (inNbrs (D \ A) x ∩ S) ⊆ inNbrs A x := by
    intro u hu
    have huP : u ∈ inNbrs D x ∩ S := (Finset.mem_sdiff.mp hu).1
    have hnotQ : u ∉ inNbrs (D \ A) x ∩ S := (Finset.mem_sdiff.mp hu).2
    have huS : u ∈ S := (Finset.mem_inter.mp huP).2
    have huD : (u, x) ∈ D := by
      have h := (Finset.mem_inter.mp huP).1
      rw [inNbrs, Finset.mem_filter] at h
      exact h.2
    have huA : (u, x) ∈ A := by
      by_contra hA
      apply hnotQ
      rw [Finset.mem_inter]
      refine ⟨?_, huS⟩
      rw [inNbrs, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨huD, hA⟩⟩
    rw [inNbrs, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, huA⟩
  have hcarddiff : ((inNbrs D x ∩ S) \ (inNbrs (D \ A) x ∩ S)).card ≤ ra := by
    have h1 := Finset.card_le_card hPdiff
    have h2 := card_inNbrs_le_dIn A x
    have h3 : dIn A x = ra := (hAreg x).2
    omega
  have hunion : (inNbrs (D \ A) x ∩ S) ∪ ((inNbrs D x ∩ S) \ (inNbrs (D \ A) x ∩ S)) = (inNbrs D x ∩ S) :=
    Finset.union_sdiff_of_subset hQsubP
  have hdisj : Disjoint (inNbrs (D \ A) x ∩ S) ((inNbrs D x ∩ S) \ (inNbrs (D \ A) x ∩ S)) := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro u hu
    rw [Finset.mem_inter, Finset.mem_sdiff] at hu
    exact hu.2.2 hu.1
  have hcardP : ((inNbrs D x ∩ S).card : ℝ) =
      ((inNbrs (D \ A) x ∩ S).card : ℝ) +
      (((inNbrs D x ∩ S) \ (inNbrs (D \ A) x ∩ S)).card : ℝ) := by
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hc
    exact_mod_cast hc
  have hNnonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hrareal : ((ra : ℕ) : ℝ) ≤ (ν / 2) * (Fintype.card V : ℝ) := hsmall
  have hcarddiffreal : ((((inNbrs D x ∩ S) \ (inNbrs (D \ A) x ∩ S)).card : ℕ) : ℝ) ≤ (ra : ℝ) := by
    exact_mod_cast hcarddiff
  have : (ν / 2) * (Fintype.card V : ℝ) ≤ ((inNbrs (D \ A) x ∩ S).card : ℝ) := by
    nlinarith
  exact ⟨Finset.mem_univ _, this⟩

lemma isRobustOutExpander_sdiff
    (D A : Finset (V × V)) (hAD : A ⊆ D) (ν τ : ℝ) (hD : IsRobustOutExpander ν τ D)
    (hν0 : 0 < ν) (ra : ℕ) (hAreg : IsDigraphRegular A ra)
    (hsmall : (ra : ℝ) ≤ (ν / 2) * (Fintype.card V : ℝ)) :
    IsRobustOutExpander (ν / 2) τ (D \ A) := by
  rcases hD with ⟨hντ, hτ1, hrob⟩
  refine ⟨by linarith, hτ1, ?_⟩
  intro S hS1 hS2
  have hsub := robustOutNbrs_subset_sdiff D A hAD ν ra hAreg hsmall S
  have hcardle := Finset.card_le_card hsub
  have h := hrob S hS1 hS2
  have hNnonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hcardle' : ((robustOutNbrs ν D S).card : ℝ) ≤ ((robustOutNbrs (ν / 2) (D \ A) S).card : ℝ) := by
    exact_mod_cast hcardle
  nlinarith

lemma isRobustOutExpander_mono_tau
    (ν τ τ' : ℝ) (D : Finset (V × V)) (h : IsRobustOutExpander ν τ D)
    (hττ' : τ ≤ τ') (hτ'1 : τ' < 1) (hντ' : ν ≤ τ') :
    IsRobustOutExpander ν τ' D := by
  rcases h with ⟨hντ, hτ1, hrob⟩
  refine ⟨hντ', hτ'1, ?_⟩
  intro S hS1 hS2
  apply hrob S
  · have hNnonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hNnonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    nlinarith

section Degrees

lemma card_sdiff_subset' {α : Type} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) :
    (t \ s).card = t.card - s.card := by
  exact Finset.card_sdiff h

lemma dOut_sdiff_of_subset (D A : Finset (V × V)) (hAD : A ⊆ D) (v : V) :
    dOut (D \ A) v = dOut D v - dOut A v := by
  classical
  rw [dOut, dOut, dOut]
  have hfilt : (D \ A).filter (fun a => a.1 = v) =
      D.filter (fun a => a.1 = v) \ A.filter (fun a => a.1 = v) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hfilt]
  exact card_sdiff_subset' (by
    intro a ha
    exact Finset.mem_filter.mpr ⟨hAD (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩)

lemma dIn_sdiff_of_subset (D A : Finset (V × V)) (hAD : A ⊆ D) (v : V) :
    dIn (D \ A) v = dIn D v - dIn A v := by
  classical
  rw [dIn, dIn, dIn]
  have hfilt : (D \ A).filter (fun a => a.2 = v) =
      D.filter (fun a => a.2 = v) \ A.filter (fun a => a.2 = v) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hfilt]
  exact card_sdiff_subset' (by
    intro a ha
    exact Finset.mem_filter.mpr ⟨hAD (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩)

lemma dOut_union_of_disjoint (A B : Finset (V × V)) (h : Disjoint A B) (v : V) :
    dOut (A ∪ B) v = dOut A v + dOut B v := by
  classical
  rw [dOut, dOut, dOut, Finset.filter_union]
  apply Finset.card_union_of_disjoint
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

lemma dIn_union_of_disjoint (A B : Finset (V × V)) (h : Disjoint A B) (v : V) :
    dIn (A ∪ B) v = dIn A v + dIn B v := by
  classical
  rw [dIn, dIn, dIn, Finset.filter_union]
  apply Finset.card_union_of_disjoint
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

lemma isDigraphRegular_sdiff (D A : Finset (V × V)) (hAD : A ⊆ D) {r ra : ℕ}
    (hD : IsDigraphRegular D r) (hA : IsDigraphRegular A ra) :
    IsDigraphRegular (D \ A) (r - ra) := by
  intro v
  constructor
  · rw [dOut_sdiff_of_subset D A hAD v, (hD v).1, (hA v).1]
  · rw [dIn_sdiff_of_subset D A hAD v, (hD v).2, (hA v).2]

lemma dOut_le_card (D : Finset (V × V)) (v : V) :
    dOut D v ≤ Fintype.card V := by
  classical
  have hsub : D.filter (fun a => a.1 = v) ⊆
      (Finset.univ : Finset V).image (fun w : V => (v, w)) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_image]
    exact ⟨a.2, Finset.mem_univ _, Prod.ext ha.2.symm rfl⟩
  have hcard := Finset.card_le_card hsub
  have hinj : Function.Injective (fun w : V => (v, w)) := by
    intro x y h
    exact congrArg Prod.snd h
  rw [Finset.card_image_of_injective _ hinj] at hcard
  simpa [dOut] using hcard

lemma dIn_le_card (D : Finset (V × V)) (v : V) :
    dIn D v ≤ Fintype.card V := by
  classical
  have hsub : D.filter (fun a => a.2 = v) ⊆
      (Finset.univ : Finset V).image (fun w : V => (w, v)) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_image]
    exact ⟨a.1, Finset.mem_univ _, Prod.ext rfl ha.2.symm⟩
  have hcard := Finset.card_le_card hsub
  have hinj : Function.Injective (fun w : V => (w, v)) := by
    intro x y h
    exact congrArg Prod.fst h
  rw [Finset.card_image_of_injective _ hinj] at hcard
  simpa [dIn] using hcard

lemma dOut_mono {D A : Finset (V × V)} (hAD : A ⊆ D) (v : V) :
    dOut A v ≤ dOut D v := by
  classical
  apply Finset.card_le_card
  intro a ha
  rw [Finset.mem_filter] at ha ⊢
  exact ⟨hAD ha.1, ha.2⟩

end Degrees

end Basic

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Main
