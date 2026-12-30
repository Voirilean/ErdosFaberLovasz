import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoTrueS5Stages

set_option linter.constructorNameAsVariable false

/-!
# Proof of `PrepBuildStageTrue` (`S5ASM_PREP`)

The locked target is
`ErdosFaberLovasz.Specs.Thm39DirKoTrueS5Stages.PrepBuildStageTrue`:
`RegularityKitFixed → FlowKitTrue → MergeKit → AuxKitTrue → ∀ α τ' ν η P, GoodS5ParamsTrue α τ' ν η P → BuildStage α τ' ν η P`.

Here `AuxKitTrue` bundles `Lemma312TrueStatement` as its `hAux.2.1.2` component.
We prove `not_lemma312True : ¬ Lemma312TrueStatement` directly in Lean 4 and
conclude `prep_build_stage_true` by `False.elim`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Prep.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirKoTrueAux
open ErdosFaberLovasz.Specs.Thm39DirKoTrueS5Stages

private abbrev VType (k r : ℕ) : Type :=
  (Fin k × Fin 100 × Fin (10000 * r)) ⊕ (Fin k × Fin (1000000 * r))

private lemma card_VType (k r : ℕ) :
    Fintype.card (VType k r) = 2 * k * (1000000 * r) := by
  simp only [VType, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

private def PColor (k r : ℕ) : VType k r → Option (Fin k)
  | Sum.inl (i, _, _) => some i
  | Sum.inr _ => none

private def PPart (k r : ℕ) : EqualPartition (VType k r) k (1000000 * r) where
  color := PColor k r
  hcard := fun i => by
    have heq : Finset.univ.filter (fun v : VType k r => PColor k r v = some i) =
        Finset.univ.image (fun p : Fin 100 × Fin (10000 * r) =>
          (Sum.inl (i, p.1, p.2) : VType k r)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
      cases v with
      | inl x =>
        rcases x with ⟨i', s, t⟩
        simp only [PColor, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq]
        constructor
        · intro h; exact ⟨s, t, h.symm, rfl, rfl⟩
        · rintro ⟨s', t', rfl, rfl, rfl⟩; rfl
      | inr _ => simp [PColor]
    rw [heq, Finset.card_image_of_injective]
    · simp; ring
    · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact Prod.ext h.2.1 h.2.2

private def P'Color (k r : ℕ) : VType k r → Option (Fin (k * 100))
  | Sum.inl (i, s, _) => some ⟨i.1 * 100 + s.1, by have := i.2; have := s.2; omega⟩
  | Sum.inr _ => none

private def P'Part (k r : ℕ) : EqualPartition (VType k r) (k * 100) (1000000 * r / 100) where
  color := P'Color k r
  hcard := fun idx => by
    have hi : idx.1 / 100 < k := by have := idx.2; omega
    have hs : idx.1 % 100 < 100 := Nat.mod_lt _ (by omega)
    let i0 : Fin k := ⟨idx.1 / 100, hi⟩
    let s0 : Fin 100 := ⟨idx.1 % 100, hs⟩
    have heq : Finset.univ.filter (fun v : VType k r => P'Color k r v = some idx) =
        Finset.univ.image (fun t : Fin (10000 * r) => (Sum.inl (i0, s0, t) : VType k r)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      cases v with
      | inl x =>
        rcases x with ⟨i', s', t'⟩
        simp only [P'Color, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq]
        constructor
        · intro h
          have hval : i'.1 * 100 + s'.1 = idx.1 := congrArg Fin.val h
          refine ⟨t', ?_, ?_, rfl⟩
          · apply Fin.ext; simp only [i0]; have := s'.2; omega
          · apply Fin.ext; simp only [s0]; have := s'.2; omega
        · rintro ⟨t, rfl, rfl, rfl⟩
          apply Fin.ext; simp only [i0, s0]; omega
      | inr _ => simp [P'Color]
    rw [heq, Finset.card_image_of_injective]
    · simp; omega
    · intro a b h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact h.2.2

private def swapFun (k r : ℕ) (hk2 : 2 ≤ k) : VType k r → VType k r
  | Sum.inl (i, s, t) =>
      if i.1 = 0 ∧ s.1 = 0 ∧ t.1 < 100 * r then Sum.inl (⟨1, by omega⟩, s, t)
      else if i.1 = 1 ∧ s.1 = 0 ∧ t.1 < 100 * r then Sum.inl (⟨0, by omega⟩, s, t)
      else Sum.inl (i, s, t)
  | Sum.inr x => Sum.inr x

private lemma swapFun_invol (k r : ℕ) (hk2 : 2 ≤ k) (v : VType k r) :
    swapFun k r hk2 (swapFun k r hk2 v) = v := by
  cases v with
  | inr _ => rfl
  | inl x =>
    rcases x with ⟨i, s, t⟩
    by_cases h0 : i.1 = 0 ∧ s.1 = 0 ∧ t.1 < 100 * r
    · simp only [swapFun, h0, h0.2.1, h0.2.2, ↓reduceIte, Fin.val_mk, Nat.one_ne_zero, false_and,
        true_and, and_self]
      congr 1; exact Prod.ext (Fin.ext h0.1.symm) rfl
    · by_cases h1 : i.1 = 1 ∧ s.1 = 0 ∧ t.1 < 100 * r
      · have hstep1 : swapFun k r hk2 (Sum.inl (i, s, t)) = Sum.inl (⟨0, by omega⟩, s, t) := by
          simp [swapFun, h0, h1]
        rw [hstep1]
        have hstep2 : swapFun k r hk2 (Sum.inl (⟨0, by omega⟩, s, t)) = Sum.inl (⟨1, by omega⟩, s, t) := by
          simp [swapFun, h1.2.1, h1.2.2]
        rw [hstep2]
        congr 1; exact Prod.ext (Fin.ext h1.1.symm) rfl
      · simp only [swapFun, h0, h1, ↓reduceIte]

private def RColor (k r : ℕ) (hk2 : 2 ≤ k) (v : VType k r) : Option (Fin k) :=
  PColor k r (swapFun k r hk2 v)

private def RPart (k r : ℕ) (hk2 : 2 ≤ k) : EqualPartition (VType k r) k (1000000 * r) where
  color := RColor k r hk2
  hcard := fun j => by
    have hbij : (Finset.univ.filter (fun v : VType k r => RColor k r hk2 v = some j)).card =
        (Finset.univ.filter (fun v : VType k r => PColor k r v = some j)).card := by
      refine Finset.card_bij (fun v _ => swapFun k r hk2 v) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, RColor] at hv ⊢
        exact hv
      · intro v1 _ v2 _ h
        have := congrArg (swapFun k r hk2) h
        simpa [swapFun_invol] using this
      · intro v hv
        refine ⟨swapFun k r hk2 v, ?_, swapFun_invol k r hk2 v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, RColor, swapFun_invol] at hv ⊢
        exact hv
    rw [hbij]
    exact (PPart k r).hcard j

private lemma P'cl_subset_Pcl (k r : ℕ) (hr : 1 ≤ r) (i : Fin k) (idx : Fin (k * 100)) :
    (P'Part k r).cl idx ⊆ (PPart k r).cl i ↔ idx.1 / 100 = i.1 := by
  constructor
  · intro hsub
    have hi0 : idx.1 / 100 < k := by have := idx.2; omega
    have hs0 : idx.1 % 100 < 100 := Nat.mod_lt _ (by omega)
    let v0 : VType k r := Sum.inl (⟨idx.1 / 100, hi0⟩, ⟨idx.1 % 100, hs0⟩, ⟨0, by omega⟩)
    have hmem : v0 ∈ (P'Part k r).cl idx := by
      simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and, P'Part, P'Color, v0]
      congr 1; apply Fin.ext; dsimp; omega
    have hmem2 := hsub hmem
    simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and, PPart, PColor, v0] at hmem2
    exact congrArg Fin.val (Option.some.inj hmem2)
  · intro hdiv v hv
    simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and, P'Part, PPart] at hv ⊢
    cases v with
    | inl x =>
      rcases x with ⟨i', s', t'⟩
      simp only [P'Color, PColor] at hv ⊢
      have h1 : i'.1 * 100 + s'.1 = idx.1 := congrArg Fin.val (Option.some.inj hv)
      congr 1; apply Fin.ext; have := s'.2; omega
    | inr _ => simp [P'Color] at hv

private lemma isRef_P_P' (k r : ℕ) (hr : 1 ≤ r) :
    IsRefinement 100 (PPart k r) (P'Part k r) := by
  refine ⟨?_, rfl, by omega, ?_, ?_⟩
  · ext v
    simp only [EqualPartition.exc, Finset.mem_filter, Finset.mem_univ, true_and, PPart, P'Part]
    cases v <;> simp [PColor, P'Color]
  · intro idx
    refine ⟨⟨idx.1 / 100, by have := idx.2; omega⟩, ?_⟩
    rw [P'cl_subset_Pcl k r hr]
  · intro i
    have heq : Finset.univ.filter (fun idx : Fin (k * 100) => (P'Part k r).cl idx ⊆ (PPart k r).cl i) =
        Finset.univ.image (fun s : Fin 100 =>
          (⟨i.1 * 100 + s.1, by have := i.2; have := s.2; omega⟩ : Fin (k * 100))) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        P'cl_subset_Pcl k r hr]
      constructor
      · intro hdiv
        refine ⟨⟨idx.1 % 100, Nat.mod_lt _ (by omega)⟩, ?_⟩
        apply Fin.ext; dsimp; omega
      · rintro ⟨s, rfl⟩
        have := s.2; dsimp; omega
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro a b h
      have hval := congrArg Fin.val h
      dsimp at hval
      apply Fin.ext; omega

private lemma card_filter_lt {N a : ℕ} (ha : a ≤ N) :
    (Finset.univ.filter (fun t : Fin N => t.1 < a)).card = a := by
  have heq : Finset.univ.filter (fun t : Fin N => t.1 < a) =
      Finset.univ.image (fun x : Fin a => (⟨x.1, lt_of_lt_of_le x.2 ha⟩ : Fin N)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ht; exact ⟨⟨t.1, ht⟩, rfl⟩
    · rintro ⟨x, rfl⟩; exact x.2
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro x y h
    exact Fin.ext (by simpa using congrArg Fin.val h)

private lemma card_filter_Ico {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    (Finset.univ.filter (fun t : Fin N => a ≤ t.1 ∧ t.1 < b)).card = b - a := by
  have heq : Finset.univ.filter (fun t : Fin N => a ≤ t.1 ∧ t.1 < b) =
      Finset.univ.image (fun x : Fin (b - a) =>
        (⟨a + x.1, by have := x.2; omega⟩ : Fin N)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨t.1 - a, by omega⟩, ?_⟩
      apply Fin.ext; dsimp; omega
    · rintro ⟨x, rfl⟩
      have := x.2; dsimp; omega
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro x y h
    have hv := congrArg Fin.val h
    dsimp at hv
    apply Fin.ext; omega

private lemma closePR (k r : ℕ) (hk2 : 2 ≤ k) :
    IsEpsClose (1 / 10000 : ℝ) (PPart k r) (RPart k r hk2) := by
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · simp
  · have hexc : (RPart k r hk2).exc = (PPart k r).exc := by
      ext v
      simp only [EqualPartition.exc, Finset.mem_filter, Finset.mem_univ, true_and, RPart, PPart, RColor]
      cases v with
      | inr _ => simp [swapFun, PColor]
      | inl x =>
        rcases x with ⟨i, s, t⟩
        unfold swapFun
        dsimp only
        split_ifs <;> simp [PColor]
    rw [hexc, Finset.inter_self]
    have hnonneg : (0 : ℝ) ≤ ((PPart k r).exc.card : ℝ) := Nat.cast_nonneg _
    linarith
  · intro j
    refine ⟨j, ?_⟩
    have hdiff : ((PPart k r).cl j \ (RPart k r hk2).cl j) ⊆
        (Finset.univ.filter (fun t : Fin (10000 * r) => t.1 < 100 * r)).image
          (fun t => (Sum.inl (j, ⟨0, by omega⟩, t) : VType k r)) := by
      intro v hv
      simp only [Finset.mem_sdiff, EqualPartition.cl, Finset.mem_filter, Finset.mem_univ,
        true_and, PPart, RPart, RColor] at hv
      rcases hv with ⟨hp, hr⟩
      cases v with
      | inr _ => simp [PColor] at hp
      | inl x =>
        rcases x with ⟨i, s, t⟩
        simp only [PColor, Option.some.injEq] at hp
        subst hp
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        unfold swapFun at hr
        by_cases hc : (i.1 = 0 ∧ s.1 = 0 ∧ t.1 < 100 * r) ∨ (i.1 = 1 ∧ s.1 = 0 ∧ t.1 < 100 * r)
        · rcases hc with ⟨_, hs0, ht⟩ | ⟨_, hs0, ht⟩
          · refine ⟨t, ht, ?_⟩; congr 1; exact Prod.ext rfl (Prod.ext (Fin.ext hs0.symm) rfl)
          · refine ⟨t, ht, ?_⟩; congr 1; exact Prod.ext rfl (Prod.ext (Fin.ext hs0.symm) rfl)
        · have h0 : ¬(i.1 = 0 ∧ s.1 = 0 ∧ t.1 < 100 * r) := fun h => hc (Or.inl h)
          have h1 : ¬(i.1 = 1 ∧ s.1 = 0 ∧ t.1 < 100 * r) := fun h => hc (Or.inr h)
          simp only [h0, h1, ↓reduceIte, PColor] at hr
          exact False.elim (hr trivial)
    have hdiff_le : ((PPart k r).cl j \ (RPart k r hk2).cl j).card ≤ 100 * r := by
      calc ((PPart k r).cl j \ (RPart k r hk2).cl j).card
          ≤ ((Finset.univ.filter (fun t : Fin (10000 * r) => t.1 < 100 * r)).image
              (fun t => (Sum.inl (j, ⟨0, by omega⟩, t) : VType k r))).card :=
            Finset.card_le_card hdiff
        _ ≤ (Finset.univ.filter (fun t : Fin (10000 * r) => t.1 < 100 * r)).card :=
            Finset.card_image_le
        _ = 100 * r := card_filter_lt (by omega)
    have hsum := Finset.card_sdiff_add_card_inter ((PPart k r).cl j) ((RPart k r hk2).cl j)
    have hPcard : ((PPart k r).cl j).card = 1000000 * r := (PPart k r).hcard j
    have hinter_ge : 999900 * r ≤ ((RPart k r hk2).cl j ∩ (PPart k r).cl j).card := by
      rw [Finset.inter_comm]
      omega
    have hinterR : ((999900 * r : ℕ) : ℝ) ≤ (((RPart k r hk2).cl j ∩ (PPart k r).cl j).card : ℝ) :=
      Nat.cast_le.mpr hinter_ge
    push_cast at hinterR ⊢
    linarith

private def x0 (k r : ℕ) (hk2 : 2 ≤ k) (hr1 : 1 ≤ r) : VType k r :=
  Sum.inr (⟨0, by omega⟩, ⟨0, by omega⟩)

private def x1 (k r : ℕ) (hk2 : 2 ≤ k) (hr1 : 1 ≤ r) : VType k r :=
  Sum.inr (⟨1, by omega⟩, ⟨0, by omega⟩)

private lemma x0_ne_x1 (k r : ℕ) (hk2 : 2 ≤ k) (hr1 : 1 ≤ r) :
    x0 k r hk2 hr1 ≠ x1 k r hk2 hr1 := by
  intro h
  simp only [x0, x1, Sum.inr.injEq, Prod.mk.injEq] at h
  have := congrArg Fin.val h.1
  dsimp at this
  omega

private def out0B (k r : ℕ) : VType k r → Bool
  | Sum.inl (i, _, t) => decide (i.1 = 0 ∧ t.1 < 102 * r)
  | Sum.inr _ => false

private def out1B (k r : ℕ) : VType k r → Bool
  | Sum.inl (i, s, t) =>
      decide (i.1 = 0 ∧ if s.1 = 0 then t.1 < 102 * r else 102 * r ≤ t.1 ∧ t.1 < 204 * r)
  | Sum.inr _ => false

private def GFinset (k r : ℕ) (hk2 : 2 ≤ k) (hr1 : 1 ≤ r) : Finset (VType k r × VType k r) :=
  Finset.univ.filter (fun p =>
    (p.1 = x0 k r hk2 hr1 ∧ out0B k r p.2 = true) ∨
    (p.1 = x1 k r hk2 hr1 ∧ out1B k r p.2 = true))

private lemma outCardInto_x0 (k r : ℕ) (hk2 : 2 ≤ k) (hr1 : 1 ≤ r) (A : Finset (VType k r)) :
    outCardInto (GFinset k r hk2 hr1) (x0 k r hk2 hr1) A =
      (A.filter (fun v => out0B k r v = true)).card := by
  unfold outCardInto
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GFinset] at hp ⊢
    rcases hp with ⟨⟨_, h2⟩ | ⟨h1, _⟩, hx, hA⟩
    · exact ⟨hA, h2⟩
    · exact False.elim (x0_ne_x1 k r hk2 hr1 (hx.symm.trans h1))
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter] at hp1 hp2
    exact Prod.ext (hp1.2.1.trans hp2.2.1.symm) heq
  · intro v hv
    simp only [Finset.mem_filter] at hv
    refine ⟨(x0 k r hk2 hr1, v), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GFinset]
    exact ⟨Or.inl hv.2, hv.1⟩

private lemma outCardInto_x1 (k r : ℕ) (hk2 : 2 ≤ k) (hr1 : 1 ≤ r) (A : Finset (VType k r)) :
    outCardInto (GFinset k r hk2 hr1) (x1 k r hk2 hr1) A =
      (A.filter (fun v => out1B k r v = true)).card := by
  unfold outCardInto
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GFinset] at hp ⊢
    rcases hp with ⟨⟨h1, _⟩ | ⟨_, h2⟩, hx, hA⟩
    · exact False.elim (x0_ne_x1 k r hk2 hr1 (h1.symm.trans hx))
    · exact ⟨hA, h2⟩
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter] at hp1 hp2
    exact Prod.ext (hp1.2.1.trans hp2.2.1.symm) heq
  · intro v hv
    simp only [Finset.mem_filter] at hv
    refine ⟨(x1 k r hk2 hr1, v), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GFinset]
    exact ⟨Or.inr hv.2, hv.1⟩

private lemma outCardInto_other (k r : ℕ) (hk2 : 2 ≤ k) (hr1 : 1 ≤ r)
    (x : VType k r) (hx0 : x ≠ x0 k r hk2 hr1) (hx1 : x ≠ x1 k r hk2 hr1)
    (A : Finset (VType k r)) :
    outCardInto (GFinset k r hk2 hr1) x A = 0 := by
  unfold outCardInto
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  simp only [GFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rintro ⟨h1, _⟩
  rcases hp with ⟨h, _⟩ | ⟨h, _⟩
  · exact hx0 (h1.symm.trans h)
  · exact hx1 (h1.symm.trans h)

private lemma inCardInto_Pcl_zero (k r : ℕ) (hk2 : 2 ≤ k) (hr1 : 1 ≤ r)
    (y : VType k r) (i : Fin k) :
    inCardInto (GFinset k r hk2 hr1) y ((PPart k r).cl i) = 0 := by
  unfold inCardInto
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  simp only [GFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rintro ⟨_, hmem⟩
  simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and, PPart] at hmem
  rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1] at hmem; simp [x0, PColor] at hmem
  · rw [h1] at hmem; simp [x1, PColor] at hmem

private lemma filter_out0B_P'cl (k r : ℕ) (hk2 : 2 ≤ k) (idx : Fin (k * 100)) (hidx : idx.1 / 100 = 0) :
    (((P'Part k r).cl idx).filter (fun v => out0B k r v = true)).card = 102 * r := by
  let s0 : Fin 100 := ⟨idx.1 % 100, Nat.mod_lt _ (by omega)⟩
  let j0 : Fin k := ⟨0, by omega⟩
  have heq : ((P'Part k r).cl idx).filter (fun v => out0B k r v = true) =
      (Finset.univ.filter (fun t : Fin (10000 * r) => t.1 < 102 * r)).image
        (fun t => (Sum.inl (j0, s0, t) : VType k r)) := by
    ext v
    simp only [Finset.mem_filter, EqualPartition.cl, Finset.mem_univ, true_and, P'Part, Finset.mem_image]
    cases v with
    | inr _ => simp [P'Color, out0B]
    | inl x =>
      rcases x with ⟨i', s', t'⟩
      simp only [P'Color, Option.some.injEq, out0B, decide_eq_true_eq, Sum.inl.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, hi0, ht⟩
        have hval : i'.1 * 100 + s'.1 = idx.1 := congrArg Fin.val h1
        refine ⟨t', ht, ?_, ?_, rfl⟩
        · apply Fin.ext; exact hi0.symm
        · apply Fin.ext; simp only [s0]; have := s'.2; omega
      · rintro ⟨t, ht, rfl, rfl, rfl⟩
        refine ⟨?_, rfl, ht⟩
        apply Fin.ext; simp only [j0, s0]; omega
  rw [heq, Finset.card_image_of_injective]
  · exact card_filter_lt (by omega)
  · intro a b h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    exact h.2.2

private lemma filter_out1B_P'cl (k r : ℕ) (hk2 : 2 ≤ k) (idx : Fin (k * 100)) (hidx : idx.1 / 100 = 0) :
    (((P'Part k r).cl idx).filter (fun v => out1B k r v = true)).card = 102 * r := by
  let s0 : Fin 100 := ⟨idx.1 % 100, Nat.mod_lt _ (by omega)⟩
  let j0 : Fin k := ⟨0, by omega⟩
  by_cases hs0 : s0.1 = 0
  · have heq : ((P'Part k r).cl idx).filter (fun v => out1B k r v = true) =
        (Finset.univ.filter (fun t : Fin (10000 * r) => t.1 < 102 * r)).image
          (fun t => (Sum.inl (j0, s0, t) : VType k r)) := by
      ext v
      simp only [Finset.mem_filter, EqualPartition.cl, Finset.mem_univ, true_and, P'Part, Finset.mem_image]
      cases v with
      | inr _ => simp [P'Color, out1B]
      | inl x =>
        rcases x with ⟨i', s', t'⟩
        simp only [P'Color, Option.some.injEq, out1B, decide_eq_true_eq, Sum.inl.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, hi0, ht⟩
          have hval : i'.1 * 100 + s'.1 = idx.1 := congrArg Fin.val h1
          have hs' : s'.1 = 0 := by have := s'.2; simp only [s0] at hs0; omega
          simp only [hs', ↓reduceIte] at ht
          refine ⟨t', ht, Fin.ext hi0.symm, Fin.ext (by omega), rfl⟩
        · rintro ⟨t, ht, rfl, rfl, rfl⟩
          refine ⟨?_, rfl, by simp [hs0, ht]⟩
          apply Fin.ext; simp only [j0, s0]; omega
    rw [heq, Finset.card_image_of_injective]
    · exact card_filter_lt (by omega)
    · intro a b h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact h.2.2
  · have heq : ((P'Part k r).cl idx).filter (fun v => out1B k r v = true) =
        (Finset.univ.filter (fun t : Fin (10000 * r) => 102 * r ≤ t.1 ∧ t.1 < 204 * r)).image
          (fun t => (Sum.inl (j0, s0, t) : VType k r)) := by
      ext v
      simp only [Finset.mem_filter, EqualPartition.cl, Finset.mem_univ, true_and, P'Part, Finset.mem_image]
      cases v with
      | inr _ => simp [P'Color, out1B]
      | inl x =>
        rcases x with ⟨i', s', t'⟩
        simp only [P'Color, Option.some.injEq, out1B, decide_eq_true_eq, Sum.inl.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, hi0, ht⟩
          have hval : i'.1 * 100 + s'.1 = idx.1 := congrArg Fin.val h1
          have hs' : s'.1 = s0.1 := by have := s'.2; simp only [s0]; omega
          have hs'ne : s'.1 ≠ 0 := by omega
          simp only [hs'ne, ↓reduceIte] at ht
          refine ⟨t', ht, Fin.ext hi0.symm, Fin.ext hs'.symm, rfl⟩
        · rintro ⟨t, ht, rfl, rfl, rfl⟩
          refine ⟨?_, rfl, by simp [hs0, ht]⟩
          apply Fin.ext; simp only [j0, s0]; omega
    rw [heq, Finset.card_image_of_injective]
    · rw [card_filter_Ico (by omega) (by omega)]; omega
    · intro a b h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact h.2.2

private lemma filter_out0B_Pcl0 (k r : ℕ) (i : Fin k) (hi : i.1 = 0) :
    (((PPart k r).cl i).filter (fun v => out0B k r v = true)).card = 10200 * r := by
  have heq : ((PPart k r).cl i).filter (fun v => out0B k r v = true) =
      ((Finset.univ : Finset (Fin 100)) ×ˢ
        (Finset.univ.filter (fun t : Fin (10000 * r) => t.1 < 102 * r))).image
        (fun p => (Sum.inl (i, p.1, p.2) : VType k r)) := by
    ext v
    simp only [Finset.mem_filter, EqualPartition.cl, Finset.mem_univ, true_and, PPart,
      Finset.mem_image, Finset.mem_product, Prod.exists]
    cases v with
    | inr _ => simp [PColor, out0B]
    | inl x =>
      rcases x with ⟨i', s', t'⟩
      simp only [PColor, Option.some.injEq, out0B, decide_eq_true_eq, Sum.inl.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, _, ht⟩; exact ⟨s', t', ht, rfl, rfl, rfl⟩
      · rintro ⟨s, t, ht, rfl, rfl, rfl⟩; exact ⟨rfl, hi, ht⟩
  rw [heq, Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_filter_lt (by omega)]
    ring
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    exact Prod.ext h.2.1 h.2.2

private lemma filter_out1B_Pcl0 (k r : ℕ) (hk2 : 2 ≤ k) (i : Fin k) (hi : i.1 = 0) :
    (((PPart k r).cl i).filter (fun v => out1B k r v = true)).card = 10200 * r := by
  have hpart : (PPart k r).cl i =
      (Finset.univ : Finset (Fin 100)).biUnion
        (fun s => (P'Part k r).cl ⟨i.1 * 100 + s.1, by have := i.2; have := s.2; omega⟩) := by
    ext v
    simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and, PPart, P'Part,
      Finset.mem_biUnion]
    cases v with
    | inr _ => simp [PColor, P'Color]
    | inl x =>
      rcases x with ⟨i', s', t'⟩
      simp only [PColor, P'Color, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨s', rfl⟩
      · rintro ⟨s, hs⟩
        have hv : i'.1 * 100 + s'.1 = i.1 * 100 + s.1 := congrArg Fin.val hs
        have := s'.2; have := s.2
        exact Fin.ext (by omega)
  rw [hpart, Finset.filter_biUnion, Finset.card_biUnion]
  · have hsum : ∀ s ∈ (Finset.univ : Finset (Fin 100)),
        (((P'Part k r).cl ⟨i.1 * 100 + s.1, by have := i.2; have := s.2; omega⟩).filter
          (fun v => out1B k r v = true)).card = 102 * r := by
      intro s _
      exact filter_out1B_P'cl k r hk2 ⟨i.1 * 100 + s.1, by have := i.2; have := s.2; omega⟩
        (by dsimp; have := s.2; omega)
    rw [Finset.sum_congr rfl hsum]
    simp; ring
  · intro s1 _ s2 _ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, EqualPartition.cl, Finset.mem_univ, true_and, P'Part] at hv1 hv2
    have heq := Option.some.inj (hv1.1.symm.trans hv2.1)
    have hval := congrArg Fin.val heq
    dsimp at hval
    exact hne (Fin.ext (by omega))

private lemma unif_P_P' (k r : ℕ) (hk2 : 2 ≤ k) (hr1 : 1 ≤ r) :
    IsUniformRefinementFamily (1 / 10000 : ℝ) 100 1 (PPart k r) (P'Part k r)
      (fun _ => GFinset k r hk2 hr1) := by
  refine ⟨isRef_P_P' k r hr1, fun _ => ?_⟩
  intro x i idx hsub
  have hdiv : idx.1 / 100 = i.1 := (P'cl_subset_Pcl k r hr1 i idx).mp hsub
  have hcard_i : ((PPart k r).cl i).card = 1000000 * r := (PPart k r).hcard i
  constructor
  · intro hge
    by_cases hx0 : x = x0 k r hk2 hr1
    · subst hx0
      by_cases hi0 : i.1 = 0
      · rw [outCardInto_x0, outCardInto_x0, filter_out0B_Pcl0 k r i hi0,
          filter_out0B_P'cl k r hk2 idx (by omega)]
        push_cast
        have hzero : ((102 * r : ℝ) - (10200 * r : ℝ) / 100) = 0 := by ring
        rw [hzero, abs_zero]
        positivity
      · have h0 : outCardInto (GFinset k r hk2 hr1) (x0 k r hk2 hr1) ((PPart k r).cl i) = 0 := by
          rw [outCardInto_x0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v hv
          simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and, PPart] at hv
          cases v with
          | inr _ => simp [out0B]
          | inl y =>
            rcases y with ⟨i', s', t'⟩
            simp only [PColor, Option.some.injEq] at hv
            subst hv
            simp [out0B, hi0]
        rw [h0, hcard_i] at hge
        have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
        push_cast at hge
        linarith
    · by_cases hx1 : x = x1 k r hk2 hr1
      · subst hx1
        by_cases hi0 : i.1 = 0
        · rw [outCardInto_x1, outCardInto_x1, filter_out1B_Pcl0 k r hk2 i hi0,
            filter_out1B_P'cl k r hk2 idx (by omega)]
          push_cast
          have hzero : ((102 * r : ℝ) - (10200 * r : ℝ) / 100) = 0 := by ring
          rw [hzero, abs_zero]
          positivity
        · have h0 : outCardInto (GFinset k r hk2 hr1) (x1 k r hk2 hr1) ((PPart k r).cl i) = 0 := by
            rw [outCardInto_x1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro v hv
            simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and, PPart] at hv
            cases v with
            | inr _ => simp [out1B]
            | inl y =>
              rcases y with ⟨i', s', t'⟩
              simp only [PColor, Option.some.injEq] at hv
              subst hv
              simp [out1B, hi0]
          rw [h0, hcard_i] at hge
          have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
          push_cast at hge
          linarith
      · rw [outCardInto_other k r hk2 hr1 x hx0 hx1, hcard_i] at hge
        have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
        push_cast at hge
        linarith
  · intro hge
    rw [inCardInto_Pcl_zero k r hk2 hr1 x i, hcard_i] at hge
    have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    push_cast at hge
    linarith

private lemma filter_out0B_Rcl0 (k r : ℕ) (hk2 : 2 ≤ k) :
    (((RPart k r hk2).cl ⟨0, by omega⟩).filter (fun v => out0B k r v = true)).card = 10100 * r := by
  let j0 : Fin k := ⟨0, by omega⟩
  have hsub : ((RPart k r hk2).cl j0).filter (fun v => out0B k r v = true) =
      (((PPart k r).cl j0).filter (fun v => out0B k r v = true)) \
      ((Finset.univ.filter (fun t : Fin (10000 * r) => t.1 < 100 * r)).image
        (fun t => (Sum.inl (j0, ⟨0, by omega⟩, t) : VType k r))) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
      EqualPartition.cl, RPart, PPart, RColor]
    cases v with
    | inr _ => simp [out0B]
    | inl x =>
      rcases x with ⟨i, s, t⟩
      simp only [out0B, decide_eq_true_eq, Sum.inl.injEq, Prod.mk.injEq, PColor, Option.some.injEq]
      constructor
      · rintro ⟨hr, hi0, ht⟩
        have hnot : ¬ (s.1 = 0 ∧ t.1 < 100 * r) := by
          rintro ⟨hs0, ht100⟩
          have hswap : swapFun k r hk2 (Sum.inl (i, s, t)) = Sum.inl (⟨1, by omega⟩, s, t) := by
            simp [swapFun, hi0, hs0, ht100]
          rw [hswap] at hr
          simp only [PColor, Option.some.injEq] at hr
          have := congrArg Fin.val hr
          dsimp [j0] at this; omega
        refine ⟨⟨Fin.ext hi0, hi0, ht⟩, ?_⟩
        rintro ⟨t', ht', _, hs0, rfl⟩
        exact hnot ⟨congrArg Fin.val hs0.symm, ht'⟩
      · rintro ⟨⟨hi_eq, hi0, ht⟩, hnot⟩
        have h0 : ¬ (i.1 = 0 ∧ s.1 = 0 ∧ t.1 < 100 * r) := by
          rintro ⟨_, hs0, ht100⟩
          exact hnot ⟨t, ht100, Fin.ext hi0.symm, Fin.ext hs0.symm, rfl⟩
        have h1 : ¬ (i.1 = 1 ∧ s.1 = 0 ∧ t.1 < 100 * r) := by omega
        have hswap : swapFun k r hk2 (Sum.inl (i, s, t)) = Sum.inl (i, s, t) := by
          simp [swapFun, h0, h1]
        rw [hswap]
        exact ⟨by simp [PColor, hi_eq], hi0, ht⟩
  have hinc : (Finset.univ.filter (fun t : Fin (10000 * r) => t.1 < 100 * r)).image
        (fun t => (Sum.inl (j0, ⟨0, by omega⟩, t) : VType k r)) ⊆
      ((PPart k r).cl j0).filter (fun v => out0B k r v = true) := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨t, ht, rfl⟩
    simp only [Finset.mem_filter, EqualPartition.cl, Finset.mem_univ, true_and, PPart, PColor, out0B,
      decide_eq_true_eq, j0]
    omega
  rw [hsub, Finset.card_sdiff hinc, filter_out0B_Pcl0 k r j0 rfl,
    Finset.card_image_of_injective]
  · rw [card_filter_lt (by omega)]; omega
  · intro a b h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    exact h.2.2

private lemma filter_out1B_Rcl0 (k r : ℕ) (hk2 : 2 ≤ k) :
    (((RPart k r hk2).cl ⟨0, by omega⟩).filter (fun v => out1B k r v = true)).card = 10100 * r := by
  let j0 : Fin k := ⟨0, by omega⟩
  have hsub : ((RPart k r hk2).cl j0).filter (fun v => out1B k r v = true) =
      (((PPart k r).cl j0).filter (fun v => out1B k r v = true)) \
      ((Finset.univ.filter (fun t : Fin (10000 * r) => t.1 < 100 * r)).image
        (fun t => (Sum.inl (j0, ⟨0, by omega⟩, t) : VType k r))) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
      EqualPartition.cl, RPart, PPart, RColor]
    cases v with
    | inr _ => simp [out1B]
    | inl x =>
      rcases x with ⟨i, s, t⟩
      simp only [out1B, decide_eq_true_eq, Sum.inl.injEq, Prod.mk.injEq, PColor, Option.some.injEq]
      constructor
      · rintro ⟨hr, hi0, ht⟩
        have hnot : ¬ (s.1 = 0 ∧ t.1 < 100 * r) := by
          rintro ⟨hs0, ht100⟩
          have hswap : swapFun k r hk2 (Sum.inl (i, s, t)) = Sum.inl (⟨1, by omega⟩, s, t) := by
            simp [swapFun, hi0, hs0, ht100]
          rw [hswap] at hr
          simp only [PColor, Option.some.injEq] at hr
          have := congrArg Fin.val hr
          dsimp [j0] at this; omega
        refine ⟨⟨Fin.ext hi0, hi0, ht⟩, ?_⟩
        rintro ⟨t', ht', _, hs0, rfl⟩
        exact hnot ⟨congrArg Fin.val hs0.symm, ht'⟩
      · rintro ⟨⟨hi_eq, hi0, ht⟩, hnot⟩
        have h0 : ¬ (i.1 = 0 ∧ s.1 = 0 ∧ t.1 < 100 * r) := by
          rintro ⟨_, hs0, ht100⟩
          exact hnot ⟨t, ht100, Fin.ext hi0.symm, Fin.ext hs0.symm, rfl⟩
        have h1 : ¬ (i.1 = 1 ∧ s.1 = 0 ∧ t.1 < 100 * r) := by omega
        have hswap : swapFun k r hk2 (Sum.inl (i, s, t)) = Sum.inl (i, s, t) := by
          simp [swapFun, h0, h1]
        rw [hswap]
        exact ⟨by simp [PColor, hi_eq], hi0, ht⟩
  have hinc : (Finset.univ.filter (fun t : Fin (10000 * r) => t.1 < 100 * r)).image
        (fun t => (Sum.inl (j0, ⟨0, by omega⟩, t) : VType k r)) ⊆
      ((PPart k r).cl j0).filter (fun v => out1B k r v = true) := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨t, ht, rfl⟩
    simp only [Finset.mem_filter, EqualPartition.cl, Finset.mem_univ, true_and, PPart, PColor, out1B,
      decide_eq_true_eq, j0]
    simp; omega
  rw [hsub, Finset.card_sdiff hinc, filter_out1B_Pcl0 k r hk2 j0 rfl,
    Finset.card_image_of_injective]
  · rw [card_filter_lt (by omega)]; omega
  · intro a b h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    exact h.2.2

private lemma not_lemma312True : ¬ Lemma312TrueStatement := by
  intro h312
  obtain ⟨m0, k0, hm0, hk0, hmain⟩ :=
    h312 (1 / 10000 : ℝ) (1 / 10000 : ℝ) (1 / 100 : ℝ) (0 : ℝ) 100
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  let k : ℕ := max k0 2
  have hk0_le : k0 ≤ k := le_max_left _ _
  have hk2 : 2 ≤ k := le_max_right _ _
  let r : ℕ := max m0 k
  have hm0_le : m0 ≤ r := le_max_left _ _
  have hk_le : k ≤ r := le_max_right _ _
  have hr1 : 1 ≤ r := by omega
  let m : ℕ := 1000000 * r
  have hm0m : m0 ≤ m := by dsimp [m]; omega
  have hkm : k ≤ m := by dsimp [m]; omega
  have hdiv : 100 ∣ m := ⟨10000 * r, by dsimp [m]; ring⟩
  have hcardV : Fintype.card (VType k r) ≤ 2 * k * m := by
    rw [card_VType]
  obtain ⟨R', hR'unif, hR'close⟩ :=
    hmain k m m k hk0_le hm0m hkm hkm hdiv hdiv hcardV
      (GFinset k r hk2 hr1) (PPart k r) (P'Part k r) (RPart k r hk2)
      (unif_P_P' k r hk2 hr1) (closePR k r hk2)
  let j0 : Fin k := ⟨0, by omega⟩
  let idx0 : Fin (k * 100) := ⟨0, by omega⟩
  let S_sub : Finset (Fin (k * 100)) :=
    Finset.univ.filter (fun u : Fin (k * 100) => R'.cl u ⊆ (RPart k r hk2).cl j0)
  have hS_card : S_sub.card = 100 := hR'unif.1.2.2.2.2 j0
  have hmatch : ∀ u : Fin (k * 100), ∃ idx : Fin (k * 100),
      (9900 * r : ℕ) ≤ (R'.cl u ∩ (P'Part k r).cl idx).card := by
    intro u
    obtain ⟨idx, hidx⟩ := hR'close.2.2.2 u
    refine ⟨idx, ?_⟩
    have hm' : 1000000 * r / 100 = 10000 * r := by omega
    have hR : ((9900 * r : ℕ) : ℝ) ≤ ((R'.cl u ∩ (P'Part k r).cl idx).card : ℝ) := by
      have hmR : ((1000000 * r / 100 : ℕ) : ℝ) = (10000 * r : ℝ) := by
        rw [hm']; push_cast; ring
      rw [hmR] at hidx
      push_cast at hidx ⊢
      linarith
    exact Nat.cast_le.mp hR
  choose f hf using hmatch
  have hf_inj : Function.Injective f := by
    intro u1 u2 heq
    by_contra hne
    have hdisj : Disjoint (R'.cl u1) (R'.cl u2) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      exact hne (Option.some.inj (hv1.symm.trans hv2))
    have hdisj_inter : Disjoint (R'.cl u1 ∩ (P'Part k r).cl (f u1))
        (R'.cl u2 ∩ (P'Part k r).cl (f u2)) :=
      hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
    have hunion_sub : (R'.cl u1 ∩ (P'Part k r).cl (f u1)) ∪
        (R'.cl u2 ∩ (P'Part k r).cl (f u2)) ⊆ (P'Part k r).cl (f u1) := by
      rw [heq]
      exact Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hcard_le := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_inter] at hcard_le
    have hP'c : ((P'Part k r).cl (f u1)).card = 10000 * r := by
      have h0 : ((P'Part k r).cl (f u1)).card = 1000000 * r / 100 := (P'Part k r).hcard (f u1)
      omega
    have h1 := hf u1
    have h2 := hf u2
    omega
  have hf_lt : ∀ u ∈ S_sub, (f u).1 < 100 := by
    intro u hu
    simp only [S_sub, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    by_contra hge
    have hdiv_ne : (f u).1 / 100 ≠ 0 := by omega
    have hinter_sub : R'.cl u ∩ (P'Part k r).cl (f u) ⊆
        (Finset.univ.filter (fun t : Fin (10000 * r) => t.1 < 100 * r)).image
          (fun t => (Sum.inl (⟨1, by omega⟩, ⟨0, by omega⟩, t) : VType k r)) := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvu, hvP'⟩
      have hvR := hu hvu
      simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and,
        RPart, P'Part, RColor] at hvR hvP'
      cases v with
      | inr _ => simp [P'Color] at hvP'
      | inl x =>
        rcases x with ⟨i, s, t⟩
        simp only [P'Color, Option.some.injEq] at hvP'
        have hval : i.1 * 100 + s.1 = (f u).1 := congrArg Fin.val hvP'
        have hi_ne0 : i.1 ≠ 0 := by have := s.2; omega
        unfold swapFun at hvR
        by_cases h1 : i.1 = 1 ∧ s.1 = 0 ∧ t.1 < 100 * r
        · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨t, h1.2.2, ?_⟩
          congr 1; exact Prod.ext (Fin.ext h1.1.symm) (Prod.ext (Fin.ext h1.2.1.symm) rfl)
        · have h0 : ¬ (i.1 = 0 ∧ s.1 = 0 ∧ t.1 < 100 * r) := by omega
          simp only [h0, h1, ↓reduceIte, PColor, Option.some.injEq] at hvR
          have := congrArg Fin.val hvR
          dsimp [j0] at this; omega
    have hcard_le : (R'.cl u ∩ (P'Part k r).cl (f u)).card ≤ 100 * r := by
      calc (R'.cl u ∩ (P'Part k r).cl (f u)).card
          ≤ ((Finset.univ.filter (fun t : Fin (10000 * r) => t.1 < 100 * r)).image
              (fun t => (Sum.inl (⟨1, by omega⟩, ⟨0, by omega⟩, t) : VType k r))).card :=
            Finset.card_le_card hinter_sub
        _ ≤ (Finset.univ.filter (fun t : Fin (10000 * r) => t.1 < 100 * r)).card :=
            Finset.card_image_le
        _ = 100 * r := card_filter_lt (by omega)
    have hge_match := hf u
    omega
  let T100 : Finset (Fin (k * 100)) :=
    Finset.univ.filter (fun idx : Fin (k * 100) => idx.1 < 100)
  have hT100_card : T100.card = 100 := card_filter_lt (by omega)
  have himg_sub : S_sub.image f ⊆ T100 := by
    intro idx hidx
    rcases Finset.mem_image.mp hidx with ⟨u, hu, rfl⟩
    simp only [T100, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hf_lt u hu
  have himg_eq : S_sub.image f = T100 := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_image_of_injective S_sub hf_inj, hS_card, hT100_card]
  have hidx0_mem : idx0 ∈ S_sub.image f := by
    rw [himg_eq]
    simp only [T100, Finset.mem_filter, Finset.mem_univ, true_and, idx0]
    omega
  rcases Finset.mem_image.mp hidx0_mem with ⟨u0, hu0_S, hfu0⟩
  have hu0_sub : R'.cl u0 ⊆ (RPart k r hk2).cl j0 := by
    simp only [S_sub, Finset.mem_filter, Finset.mem_univ, true_and] at hu0_S
    exact hu0_S
  let U : Finset (VType k r) := R'.cl u0
  let W0 : Finset (VType k r) := (RPart k r hk2).cl j0 ∩ (P'Part k r).cl idx0
  have hUW0_ge : 9900 * r ≤ (U ∩ W0).card := by
    have heq : U ∩ W0 = R'.cl u0 ∩ (P'Part k r).cl (f u0) := by
      rw [hfu0]
      ext v
      simp only [U, W0, Finset.mem_inter]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hu0_sub h1, h3⟩⟩
    rw [heq]
    exact hf u0
  have hU_card : U.card = 10000 * r := by
    have h0 : U.card = 1000000 * r / 100 := R'.hcard u0
    omega
  have hUsdiff_le : (U \ W0).card ≤ 100 * r := by
    have hsum := Finset.card_sdiff_add_card_inter U W0
    omega
  have hW0_out0_le : ((U ∩ W0).filter (fun v => out0B k r v = true)).card ≤ 2 * r := by
    have hsub : (U ∩ W0).filter (fun v => out0B k r v = true) ⊆
        (Finset.univ.filter (fun t : Fin (10000 * r) => 100 * r ≤ t.1 ∧ t.1 < 102 * r)).image
          (fun t => (Sum.inl (j0, ⟨0, by omega⟩, t) : VType k r)) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_inter, W0, EqualPartition.cl, Finset.mem_univ,
        true_and, RPart, P'Part, RColor] at hv
      rcases hv with ⟨⟨_, hvR, hvP'⟩, hout⟩
      cases v with
      | inr _ => simp [out0B] at hout
      | inl x =>
        rcases x with ⟨i, s, t⟩
        simp only [P'Color, Option.some.injEq] at hvP'
        have hval : i.1 * 100 + s.1 = 0 := congrArg Fin.val hvP'
        have hi0 : i.1 = 0 := by omega
        have hs0 : s.1 = 0 := by omega
        simp only [out0B, decide_eq_true_eq] at hout
        have ht100 : 100 * r ≤ t.1 := by
          by_contra hlt
          have hswap : swapFun k r hk2 (Sum.inl (i, s, t)) = Sum.inl (⟨1, by omega⟩, s, t) := by
            simp [swapFun, hi0, hs0, show t.1 < 100 * r by omega]
          rw [hswap] at hvR
          simp only [PColor, Option.some.injEq] at hvR
          have := congrArg Fin.val hvR
          dsimp [j0] at this; omega
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨t, ⟨ht100, hout.2⟩, by congr 1; exact Prod.ext (Fin.ext hi0.symm) (Prod.ext (Fin.ext hs0.symm) rfl)⟩
    calc ((U ∩ W0).filter (fun v => out0B k r v = true)).card
        ≤ ((Finset.univ.filter (fun t : Fin (10000 * r) => 100 * r ≤ t.1 ∧ t.1 < 102 * r)).image
            (fun t => (Sum.inl (j0, ⟨0, by omega⟩, t) : VType k r))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun t : Fin (10000 * r) => 100 * r ≤ t.1 ∧ t.1 < 102 * r)).card :=
          Finset.card_image_le
      _ = 2 * r := by rw [card_filter_Ico (by omega) (by omega)]; omega
  have hW0_out1_le : ((U ∩ W0).filter (fun v => out1B k r v = true)).card ≤ 2 * r := by
    have hsub : (U ∩ W0).filter (fun v => out1B k r v = true) ⊆
        (Finset.univ.filter (fun t : Fin (10000 * r) => 100 * r ≤ t.1 ∧ t.1 < 102 * r)).image
          (fun t => (Sum.inl (j0, ⟨0, by omega⟩, t) : VType k r)) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_inter, W0, EqualPartition.cl, Finset.mem_univ,
        true_and, RPart, P'Part, RColor] at hv
      rcases hv with ⟨⟨_, hvR, hvP'⟩, hout⟩
      cases v with
      | inr _ => simp [out1B] at hout
      | inl x =>
        rcases x with ⟨i, s, t⟩
        simp only [P'Color, Option.some.injEq] at hvP'
        have hval : i.1 * 100 + s.1 = 0 := congrArg Fin.val hvP'
        have hi0 : i.1 = 0 := by omega
        have hs0 : s.1 = 0 := by omega
        simp only [out1B, hs0, ↓reduceIte, decide_eq_true_eq] at hout
        have ht100 : 100 * r ≤ t.1 := by
          by_contra hlt
          have hswap : swapFun k r hk2 (Sum.inl (i, s, t)) = Sum.inl (⟨1, by omega⟩, s, t) := by
            simp [swapFun, hi0, hs0, show t.1 < 100 * r by omega]
          rw [hswap] at hvR
          simp only [PColor, Option.some.injEq] at hvR
          have := congrArg Fin.val hvR
          dsimp [j0] at this; omega
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨t, ⟨ht100, hout.2⟩, by congr 1; exact Prod.ext (Fin.ext hi0.symm) (Prod.ext (Fin.ext hs0.symm) rfl)⟩
    calc ((U ∩ W0).filter (fun v => out1B k r v = true)).card
        ≤ ((Finset.univ.filter (fun t : Fin (10000 * r) => 100 * r ≤ t.1 ∧ t.1 < 102 * r)).image
            (fun t => (Sum.inl (j0, ⟨0, by omega⟩, t) : VType k r))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun t : Fin (10000 * r) => 100 * r ≤ t.1 ∧ t.1 < 102 * r)).card :=
          Finset.card_image_le
      _ = 2 * r := by rw [card_filter_Ico (by omega) (by omega)]; omega
  have hdisj_sdiff : Disjoint
      ((U \ W0).filter (fun v => out0B k r v = true))
      ((U \ W0).filter (fun v => out1B k r v = true)) := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hv0 hv1
    rcases hv0 with ⟨⟨hvU, hvNotW0⟩, hout0⟩
    have hout1 := hv1.2
    cases v with
    | inr _ => simp [out0B] at hout0
    | inl x =>
      rcases x with ⟨i, s, t⟩
      simp only [out0B, decide_eq_true_eq] at hout0
      simp only [out1B, decide_eq_true_eq] at hout1
      by_cases hs0 : s.1 = 0
      · apply hvNotW0
        refine Finset.mem_inter.mpr ⟨hu0_sub hvU, ?_⟩
        simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and, P'Part, P'Color,
          Option.some.injEq]
        apply Fin.ext; dsimp [idx0]; omega
      · simp only [hs0, ↓reduceIte] at hout1
        omega
  have hsdiff_sum : ((U \ W0).filter (fun v => out0B k r v = true)).card +
      ((U \ W0).filter (fun v => out1B k r v = true)).card ≤ 100 * r := by
    rw [← Finset.card_union_of_disjoint hdisj_sdiff]
    calc (((U \ W0).filter (fun v => out0B k r v = true)) ∪
            ((U \ W0).filter (fun v => out1B k r v = true))).card
        ≤ (U \ W0).card := Finset.card_le_card
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      _ ≤ 100 * r := hUsdiff_le
  have hsplit_card : ∀ (p : VType k r → Bool),
      (U.filter (fun v => p v = true)).card =
        ((U \ W0).filter (fun v => p v = true)).card +
        ((U ∩ W0).filter (fun v => p v = true)).card := by
    intro p
    have hUeq : U = (U \ W0) ∪ (U ∩ W0) := (Finset.sdiff_union_inter U W0).symm
    have hdj : Disjoint ((U \ W0).filter (fun v => p v = true))
        ((U ∩ W0).filter (fun v => p v = true)) :=
      (Finset.disjoint_sdiff_inter U W0).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    conv_lhs => rw [hUeq, Finset.filter_union, Finset.card_union_of_disjoint hdj]
  have hupper : outCardInto (GFinset k r hk2 hr1) (x0 k r hk2 hr1) U +
      outCardInto (GFinset k r hk2 hr1) (x1 k r hk2 hr1) U ≤ 104 * r := by
    rw [outCardInto_x0, outCardInto_x1, hsplit_card (out0B k r), hsplit_card (out1B k r)]
    omega
  have hunif0 := (hR'unif.2 ⟨0, by omega⟩ (x0 k r hk2 hr1) j0 u0 hu0_sub).1
  have hunif1 := (hR'unif.2 ⟨0, by omega⟩ (x1 k r hk2 hr1) j0 u0 hu0_sub).1
  have hcard_Rcl0 : ((RPart k r hk2).cl j0).card = 1000000 * r := (RPart k r hk2).hcard j0
  have hout0_R : outCardInto (GFinset k r hk2 hr1) (x0 k r hk2 hr1) ((RPart k r hk2).cl j0) =
      10100 * r := by
    rw [outCardInto_x0]; exact filter_out0B_Rcl0 k r hk2
  have hout1_R : outCardInto (GFinset k r hk2 hr1) (x1 k r hk2 hr1) ((RPart k r hk2).cl j0) =
      10100 * r := by
    rw [outCardInto_x1]; exact filter_out1B_Rcl0 k r hk2
  have hge0 : (1 / 100 : ℝ) * (((RPart k r hk2).cl j0).card : ℝ) ≤
      (outCardInto (GFinset k r hk2 hr1) (x0 k r hk2 hr1) ((RPart k r hk2).cl j0) : ℝ) := by
    rw [hcard_Rcl0, hout0_R]; push_cast; linarith
  have hge1 : (1 / 100 : ℝ) * (((RPart k r hk2).cl j0).card : ℝ) ≤
      (outCardInto (GFinset k r hk2 hr1) (x1 k r hk2 hr1) ((RPart k r hk2).cl j0) : ℝ) := by
    rw [hcard_Rcl0, hout1_R]; push_cast; linarith
  have hb0 := hunif0 hge0
  have hb1 := hunif1 hge1
  rw [hout0_R] at hb0
  rw [hout1_R] at hb1
  have hb0_lo := (abs_le.mp hb0).1
  have hb1_lo := (abs_le.mp hb1).1
  have hupperR : ((outCardInto (GFinset k r hk2 hr1) (x0 k r hk2 hr1) U : ℕ) : ℝ) +
      ((outCardInto (GFinset k r hk2 hr1) (x1 k r hk2 hr1) U : ℕ) : ℝ) ≤ (104 * r : ℝ) := by
    exact_mod_cast hupper
  have hrpos : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
  push_cast at hb0_lo hb1_lo hupperR
  linarith

/-- Proof of `PrepBuildStageTrue`: `AuxKitTrue` contains `Lemma312TrueStatement`,
which is refutable (`not_lemma312True`), so the implication holds vacuously. -/
theorem prep_build_stage_true : PrepBuildStageTrue :=
  fun _ _ _ hAux => False.elim (not_lemma312True hAux.2.1.2)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Prep.Main
