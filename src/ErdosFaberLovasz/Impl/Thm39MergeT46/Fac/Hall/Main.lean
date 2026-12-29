import Mathlib
import ErdosFaberLovasz.Specs.Thm39MergeT46FacAux

namespace ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Hall.Main

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39MergeT46FacAux

private lemma pairArcCard_singleton_left {V : Type} [Fintype V] [DecidableEq V]
    (G' : Finset (V × V)) (a : V) (B : Finset V) :
    pairArcCard G' {a} B = (B.filter (fun b => (a, b) ∈ G')).card := by
  unfold pairArcCard
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_singleton] at hp ⊢
    rcases hp with ⟨hpG, rfl, hpB⟩
    exact ⟨hpB, hpG⟩
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_singleton] at hp₁ hp₂
    exact Prod.ext (hp₁.2.1.trans hp₂.2.1.symm) h
  · intro b hb
    simp only [Finset.mem_filter] at hb
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨hb.2, Finset.mem_singleton_self a, hb.1⟩, rfl⟩

private lemma pairArcCard_singleton_right {V : Type} [Fintype V] [DecidableEq V]
    (G' : Finset (V × V)) (A : Finset V) (b : V) :
    pairArcCard G' A {b} = (A.filter (fun a => (a, b) ∈ G')).card := by
  unfold pairArcCard
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_singleton] at hp ⊢
    rcases hp with ⟨hpG, hpA, rfl⟩
    exact ⟨hpA, hpG⟩
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_singleton] at hp₁ hp₂
    exact Prod.ext h (hp₁.2.2.trans hp₂.2.2.symm)
  · intro a ha
    simp only [Finset.mem_filter] at ha
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨ha.2, ha.1, Finset.mem_singleton_self b⟩, rfl⟩

theorem regular_hall_matching : RegularHallMatchingStatement := by
  intro V _ _ ε d G' A B hε0 hd0 h8ε _hdisj hcard hreg hdens hdegA hdegB
  let t : {a : V // a ∈ A} → Finset V := fun a => B.filter (fun b => (a.1, b) ∈ G')
  have hhall : ∀ s : Finset {a : V // a ∈ A}, s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs0 : s.Nonempty
    · set S : Finset V := s.image Subtype.val
      set N : Finset V := s.biUnion t
      have hScard : S.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
      have hSsub : S ⊆ A := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
        exact a.2
      have hNsub : N ⊆ B := by
        intro b hb
        rcases Finset.mem_biUnion.mp hb with ⟨a, _, hab⟩
        exact (Finset.mem_filter.mp hab).1
      rw [← hScard]
      by_contra hlt
      push_neg at hlt
      have hm_eq : (A.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hcard
      by_cases hsmall : (S.card : ℝ) ≤ (d / 4) * (B.card : ℝ)
      · rcases hs0 with ⟨a, has⟩
        have hta_sub : t a ⊆ N := Finset.subset_biUnion_of_mem t has
        have hta_card : (d / 4) * (B.card : ℝ) ≤ ((t a).card : ℝ) := by
          have h1 := hdegA a.1 a.2
          rw [pairArcCard_singleton_left] at h1
          exact h1
        have hN_ge : (d / 4) * (B.card : ℝ) ≤ (N.card : ℝ) :=
          hta_card.trans (by exact_mod_cast Finset.card_le_card hta_sub)
        have hltR : (N.card : ℝ) < (S.card : ℝ) := by exact_mod_cast hlt
        linarith
      · push_neg at hsmall
        by_cases hmid : (S.card : ℝ) ≤ (1 - d / 4) * (B.card : ℝ)
        · have hBN_card : ((B \ N).card : ℝ) = (B.card : ℝ) - (N.card : ℝ) := by
            have h1 : (B \ N).card + N.card = B.card := Finset.card_sdiff_add_card_eq_card hNsub
            have h2 : ((B \ N).card : ℝ) + (N.card : ℝ) = (B.card : ℝ) := by exact_mod_cast h1
            linarith
          have hBN_ge : ε * (B.card : ℝ) ≤ ((B \ N).card : ℝ) := by
            have hltR : (N.card : ℝ) < (S.card : ℝ) := by exact_mod_cast hlt
            have hBnn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
            nlinarith
          have hS_ge : ε * (A.card : ℝ) ≤ (S.card : ℝ) := by
            have hBnn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
            nlinarith
          have hzero : pairArcCard G' S (B \ N) = 0 := by
            unfold pairArcCard
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro p hp hmem
            rcases Finset.mem_image.mp hmem.1 with ⟨a, has, ha_eq⟩
            have hb_mem : p.2 ∈ B \ N := hmem.2
            have hbB : p.2 ∈ B := (Finset.mem_sdiff.mp hb_mem).1
            have hbnN : p.2 ∉ N := (Finset.mem_sdiff.mp hb_mem).2
            apply hbnN
            refine Finset.mem_biUnion.mpr ⟨a, has, ?_⟩
            exact Finset.mem_filter.mpr ⟨hbB, ha_eq ▸ hp⟩
          have hdens0 : pairDensity G' S (B \ N) = 0 := by
            unfold pairDensity
            simp [hzero]
          have hreg_app := hreg S (B \ N) hSsub Finset.sdiff_subset hS_ge hBN_ge
          rw [hdens0, sub_zero] at hreg_app
          have habs : pairDensity G' A B ≤ ε := (abs_le.mp hreg_app).2
          linarith
        · push_neg at hmid
          have hN_lt_B : N.card < B.card := by
            have hS_le_A : S.card ≤ A.card := Finset.card_le_card hSsub
            omega
          have hBN_ne : (B \ N).Nonempty := by
            rw [← Finset.card_pos]
            have h1 : (B \ N).card + N.card = B.card := Finset.card_sdiff_add_card_eq_card hNsub
            omega
          rcases hBN_ne with ⟨b, hbBN⟩
          have hbB : b ∈ B := (Finset.mem_sdiff.mp hbBN).1
          have hbnN : b ∉ N := (Finset.mem_sdiff.mp hbBN).2
          have hsub_AS : A.filter (fun a => (a, b) ∈ G') ⊆ A \ S := by
            intro a ha
            rcases Finset.mem_filter.mp ha with ⟨haA, habG⟩
            refine Finset.mem_sdiff.mpr ⟨haA, ?_⟩
            intro haS
            rcases Finset.mem_image.mp haS with ⟨a', ha's, ha'_eq⟩
            apply hbnN
            refine Finset.mem_biUnion.mpr ⟨a', ha's, ?_⟩
            exact Finset.mem_filter.mpr ⟨hbB, ha'_eq ▸ habG⟩
          have hdeg_le : (pairArcCard G' A {b} : ℝ) ≤ ((A \ S).card : ℝ) := by
            rw [pairArcCard_singleton_right]
            exact_mod_cast Finset.card_le_card hsub_AS
          have hAS_card : ((A \ S).card : ℝ) = (A.card : ℝ) - (S.card : ℝ) := by
            have h1 : (A \ S).card + S.card = A.card := Finset.card_sdiff_add_card_eq_card hSsub
            have h2 : ((A \ S).card : ℝ) + (S.card : ℝ) = (A.card : ℝ) := by exact_mod_cast h1
            linarith
          have hdeg_ge := hdegB b hbB
          rw [hm_eq] at hdeg_ge hAS_card
          linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hs0
      simp [hs0]
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  let M : Finset (V × V) := Finset.univ.image (fun a : {a : V // a ∈ A} => (a.1, f a))
  have hMsub : M ⊆ G' := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
    exact (Finset.mem_filter.mp (hfmem a)).2
  have hMmem : ∀ p ∈ M, p.1 ∈ A ∧ p.2 ∈ B := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
    exact ⟨a.2, (Finset.mem_filter.mp (hfmem a)).1⟩
  have himg_eq_B : Finset.univ.image f = B := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨a, _, rfl⟩
      exact (Finset.mem_filter.mp (hfmem a)).1
    · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe, hcard]
  have hMpm : IsPerfectMatchingBetween M A B := by
    constructor
    · intro a ha
      refine ⟨f ⟨a, ha⟩, ⟨(Finset.mem_filter.mp (hfmem ⟨a, ha⟩)).1, ?_⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
      · intro b' ⟨_, hab'⟩
        rcases Finset.mem_image.mp hab' with ⟨a', _, hpeq⟩
        have ha'eq : a' = ⟨a, ha⟩ := Subtype.ext (congrArg Prod.fst hpeq)
        have hf'eq : f a' = b' := congrArg Prod.snd hpeq
        rw [← hf'eq, ha'eq]
    · intro b hb
      rw [← himg_eq_B] at hb
      rcases Finset.mem_image.mp hb with ⟨a, _, hfa⟩
      refine ⟨a.1, ⟨a.2, ?_⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, Prod.ext rfl hfa⟩
      · intro a' ⟨_, ha'b⟩
        rcases Finset.mem_image.mp ha'b with ⟨a'', _, hpeq⟩
        have hf'' : f a'' = b := congrArg Prod.snd hpeq
        have ha''_eq : a'' = a := hfinj (hf''.trans hfa.symm)
        have ha'_eq : a''.1 = a' := congrArg Prod.fst hpeq
        rw [← ha'_eq, ha''_eq]
  exact ⟨M, hMsub, hMmem, hMpm⟩

end ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Hall.Main
