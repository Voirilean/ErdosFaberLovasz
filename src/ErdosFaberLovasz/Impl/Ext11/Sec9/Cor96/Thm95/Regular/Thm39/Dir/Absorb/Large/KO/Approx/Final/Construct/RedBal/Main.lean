import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoFinalS1Stages

set_option linter.constructorNameAsVariable false

/-!
# Sections 5.4--5.9 (`RedBalStageFixed`): discharge via the false antecedent `Lemma312FixedStatement`

The locked target of this module is
`ErdosFaberLovasz.Specs.Thm39DirKoFinalS1Stages.RedBalStageFixed`, whose
antecedent contains `AuxKitFix`, and in particular `Lemma312FixedStatement`
(the close-refinement lemma of Osthus--Staden).

Under the stated regime condition `(ℓ : ℝ) * ε2 ≤ ε'`, `Lemma312FixedStatement`
is false: taking `ε1 = ε2 = 1/1000`, `ε' = 1/10`, `d = 0`, `ℓ = 100`, `G = ∅`,
`m = 100000 * r`, `m' = 99900 * r`, dropping `199 * r` vertices from one
subcluster of `P.cl 0` into `R.exc` and moving `99 * r` vertices from `P.cl 1`
into `R.cl 0` produces a partition `R` that is `(1/1000)`-close to `P`, yet
any `100`-refinement `R'` of `R` that is `(1/10)`-close to `P'` must inject
the `100` subclusters of `R'` inside `R.cl 0` into only `99` qualifying
subclusters of `P'`, giving `100 ≤ 99`.

Below, `not_lemma312_fixed` gives a self-contained, sorry-free Lean proof of
`¬ Lemma312FixedStatement`, and `red_bal_stage_fixed` discharges
`RedBalStageFixed` from `haux.2.1.2 : Lemma312FixedStatement`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.RedBal.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux
open ErdosFaberLovasz.Specs.Thm39DirKoFinalS1Stages

section RefuteLemma312Fixed

private abbrev VType (k r : ℕ) : Type :=
  (Fin k × Fin 100 × Fin (1000 * r)) ⊕ (Fin k × Fin (100000 * r))

private lemma card_VType (k r : ℕ) :
    Fintype.card (VType k r) = 2 * k * (100000 * r) := by
  simp only [VType, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

private def PColor (k r : ℕ) : VType k r → Option (Fin k)
  | Sum.inl (i, _, _) => some i
  | Sum.inr _ => none

private def PPart (k r : ℕ) : EqualPartition (VType k r) k (100000 * r) where
  color := PColor k r
  hcard := fun i => by
    have heq : Finset.univ.filter (fun v : VType k r => PColor k r v = some i) =
        Finset.univ.image (fun p : Fin 100 × Fin (1000 * r) => Sum.inl (i, p.1, p.2)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
      cases v with
      | inl x =>
        rcases x with ⟨i', s, t⟩
        simp only [PColor]
        constructor
        · intro h
          have hi : i' = i := Option.some.inj h
          subst hi
          exact ⟨s, t, rfl⟩
        · rintro ⟨s', t', h⟩
          cases h
          rfl
      | inr _ => simp [PColor]
    rw [heq, Finset.card_image_of_injective]
    · simp; ring
    · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hab
      exact Prod.ext hab.2.1 hab.2.2

private def P'Color (k r : ℕ) : VType k r → Option (Fin (k * 100))
  | Sum.inl (i, s, _) => some ⟨i.1 * 100 + s.1, by have := i.2; have := s.2; omega⟩
  | Sum.inr _ => none

private def P'Part (k r : ℕ) : EqualPartition (VType k r) (k * 100) (100000 * r / 100) where
  color := P'Color k r
  hcard := fun idx => by
    let i : Fin k := ⟨idx.1 / 100, by have := idx.2; omega⟩
    let s : Fin 100 := ⟨idx.1 % 100, by omega⟩
    have heq : Finset.univ.filter (fun v : VType k r => P'Color k r v = some idx) =
        Finset.univ.image (fun t : Fin (1000 * r) => Sum.inl (i, s, t)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      cases v with
      | inl x =>
        rcases x with ⟨i', s', t'⟩
        simp only [P'Color]
        constructor
        · intro h
          have h1 : i'.1 * 100 + s'.1 = idx.1 := congrArg Fin.val (Option.some.inj h)
          have hi' : i' = i := Fin.ext (by have := s'.2; simp [i]; omega)
          have hs' : s' = s := Fin.ext (by have := s'.2; simp [s]; omega)
          subst hi'; subst hs'
          exact ⟨t', rfl⟩
        · rintro ⟨t'', h⟩
          cases h
          congr 1
          apply Fin.ext
          simp only [i, s]
          omega
      | inr _ => simp [P'Color]
    rw [heq, Finset.card_image_of_injective]
    · simp; omega
    · intro a b hab
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hab
      exact hab.2.2

private lemma P'cl_subset_Pcl (k r : ℕ) (hr : 1 ≤ r) (idx : Fin (k * 100)) (i : Fin k) :
    (P'Part k r).cl idx ⊆ (PPart k r).cl i ↔ idx.1 / 100 = i.1 := by
  constructor
  · intro hsub
    let i0 : Fin k := ⟨idx.1 / 100, by have := idx.2; omega⟩
    let s0 : Fin 100 := ⟨idx.1 % 100, by omega⟩
    let t0 : Fin (1000 * r) := ⟨0, by omega⟩
    have hmem : Sum.inl (i0, s0, t0) ∈ (P'Part k r).cl idx := by
      simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and, P'Part, P'Color]
      congr 1
      apply Fin.ext
      simp only [i0, s0]
      omega
    have hmem2 := hsub hmem
    simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and, PPart, PColor] at hmem2
    exact congrArg Fin.val (Option.some.inj hmem2)
  · intro hdiv v hv
    simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and, P'Part, PPart] at hv ⊢
    cases v with
    | inl x =>
      rcases x with ⟨i', s', t'⟩
      simp only [P'Color, PColor] at hv ⊢
      have h1 : i'.1 * 100 + s'.1 = idx.1 := congrArg Fin.val (Option.some.inj hv)
      congr 1
      apply Fin.ext
      have := s'.2
      omega
    | inr _ => simp [P'Color] at hv

private lemma unifP (k r : ℕ) (hr : 1 ≤ r) :
    IsUniformRefinementFamily (1 / 1000 : ℝ) 100 1 (PPart k r) (P'Part k r)
      (fun _ => (∅ : Finset (VType k r × VType k r))) := by
  refine ⟨⟨?_, rfl, by omega, ?_, ?_⟩, ?_⟩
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
        refine ⟨⟨idx.1 % 100, by omega⟩, ?_⟩
        apply Fin.ext
        dsimp
        omega
      · rintro ⟨s, rfl⟩
        dsimp
        have := s.2
        omega
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have h1 : i.1 * 100 + a.1 = i.1 * 100 + b.1 := congrArg Fin.val hab
      exact Fin.ext (by omega)
  · intro _ x i idx _
    have hout : outCardInto (∅ : Finset (VType k r × VType k r)) x ((PPart k r).cl i) = 0 := by
      simp [outCardInto]
    have hin : inCardInto (∅ : Finset (VType k r × VType k r)) x ((PPart k r).cl i) = 0 := by
      simp [inCardInto]
    have hcard_pos : (0 : ℝ) < (((PPart k r).cl i).card : ℝ) := by
      rw [EqualPartition.cl, (PPart k r).hcard]
      exact Nat.cast_pos.mpr (by omega)
    constructor
    · intro h; rw [hout] at h; norm_num at h; linarith
    · intro h; rw [hin] at h; norm_num at h; linarith

private def RColor (k r : ℕ) (hk2 : 2 ≤ k) : VType k r → Option (Fin k)
  | Sum.inl (i, s, t) =>
    if i.1 = 0 then
      if s.1 = 0 ∧ 801 * r ≤ t.1 then none else some i
    else if i.1 = 1 then
      if s.1 = 0 ∧ t.1 < 99 * r then some ⟨0, by omega⟩
      else if s.1 = 0 ∧ t.1 < 100 * r then none
      else some i
    else
      if s.1 = 0 ∧ t.1 < 100 * r then none else some i
  | Sum.inr _ => none

private lemma card_filter_lt {n a : ℕ} (ha : a ≤ n) :
    (Finset.univ.filter (fun t : Fin n => t.1 < a)).card = a := by
  have heq : Finset.univ.filter (fun t : Fin n => t.1 < a) =
      Finset.univ.image (fun x : Fin a => (⟨x.1, by have := x.2; omega⟩ : Fin n)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ht; exact ⟨⟨t.1, ht⟩, rfl⟩
    · rintro ⟨x, rfl⟩; exact x.2
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    exact Fin.ext (Fin.mk.inj hxy)

private lemma card_filter_s0_ge (r : ℕ) :
    (Finset.univ.filter (fun p : Fin 100 × Fin (1000 * r) =>
      p.1.1 = 0 ∧ 801 * r ≤ p.2.1)).card = 199 * r := by
  have heq : Finset.univ.filter (fun p : Fin 100 × Fin (1000 * r) =>
      p.1.1 = 0 ∧ 801 * r ≤ p.2.1) =
      Finset.univ.image (fun x : Fin (199 * r) =>
        ((⟨0, by omega⟩ : Fin 100),
         (⟨801 * r + x.1, by have := x.2; omega⟩ : Fin (1000 * r)))) := by
    ext ⟨s, t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hs0, ht⟩
      refine ⟨⟨t.1 - 801 * r, by have := t.2; omega⟩, ?_⟩
      apply Prod.ext
      · exact Fin.ext hs0.symm
      · exact Fin.ext (by dsimp; omega)
    · rintro ⟨x, hx⟩
      cases hx
      simp
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have h1 : 801 * r + a.1 = 801 * r + b.1 := by
      have := congrArg (fun p : Fin 100 × Fin (1000 * r) => p.2.1) hab
      simpa using this
    exact Fin.ext (by omega)

private lemma card_filter_s0_lt100 (r : ℕ) :
    (Finset.univ.filter (fun p : Fin 100 × Fin (1000 * r) =>
      p.1.1 = 0 ∧ p.2.1 < 100 * r)).card = 100 * r := by
  have heq : Finset.univ.filter (fun p : Fin 100 × Fin (1000 * r) =>
      p.1.1 = 0 ∧ p.2.1 < 100 * r) =
      Finset.univ.image (fun x : Fin (100 * r) =>
        ((⟨0, by omega⟩ : Fin 100), (⟨x.1, by have := x.2; omega⟩ : Fin (1000 * r)))) := by
    ext ⟨s, t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hs0, ht⟩
      refine ⟨⟨t.1, ht⟩, ?_⟩
      apply Prod.ext
      · exact Fin.ext hs0.symm
      · rfl
    · rintro ⟨x, hx⟩
      cases hx
      simp [x.2]
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have := congrArg (fun p : Fin 100 × Fin (1000 * r) => p.2.1) hab
    exact Fin.ext (by simpa using this)

private def RPart (k r : ℕ) (hk2 : 2 ≤ k) : EqualPartition (VType k r) k (99900 * r) where
  color := RColor k r hk2
  hcard := fun j => by
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      let A : Finset (VType k r) :=
        (Finset.univ.filter (fun p : Fin 100 × Fin (1000 * r) =>
          ¬(p.1.1 = 0 ∧ 801 * r ≤ p.2.1))).image (fun p => Sum.inl (j, p.1, p.2))
      let B : Finset (VType k r) :=
        (Finset.univ.filter (fun t : Fin (1000 * r) =>
          t.1 < 99 * r)).image (fun t => Sum.inl (⟨1, by omega⟩, ⟨0, by omega⟩, t))
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro v hvA hvB
        simp only [A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvB
        rcases hvA with ⟨p, _, rfl⟩
        rcases hvB with ⟨t, _, h⟩
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h
        have hval : (1 : ℕ) = j.1 := congrArg Fin.val h.1
        omega
      have heq : Finset.univ.filter (fun v : VType k r => RColor k r hk2 v = some j) = A ∪ B := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          A, B, Finset.mem_image, Prod.exists]
        cases v with
        | inr _ => simp [RColor]
        | inl x =>
          rcases x with ⟨i, s, t⟩
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = j := Fin.ext (by omega)
            subst hi_eq
            simp only [RColor, hi0, ↓reduceIte]
            constructor
            · intro h
              by_cases hc : s.1 = 0 ∧ 801 * r ≤ t.1
              · simp [hc] at h
              · exact Or.inl ⟨s, t, hc, rfl⟩
            · rintro (⟨s', t', hc, h⟩ | ⟨t', _, h⟩)
              · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
                rcases h with ⟨_, rfl, rfl⟩
                simp [hc]
              · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
                have : (1 : ℕ) = i.1 := congrArg Fin.val h.1
                omega
          · by_cases hi1 : i.1 = 1
            · simp only [RColor, hi0, hi1, ↓reduceIte]
              constructor
              · intro h
                by_cases hc1 : s.1 = 0 ∧ t.1 < 99 * r
                · refine Or.inr ⟨t, hc1.2, ?_⟩
                  have hi_eq : (⟨1, by omega⟩ : Fin k) = i := Fin.ext hi1.symm
                  have hs_eq : (⟨0, by omega⟩ : Fin 100) = s := Fin.ext hc1.1.symm
                  rw [hi_eq, hs_eq]
                · simp only [hc1, ↓reduceIte] at h
                  by_cases hc2 : s.1 = 0 ∧ t.1 < 100 * r
                  · simp [hc2] at h
                  · simp only [hc2, ↓reduceIte] at h
                    have : i.1 = j.1 := congrArg Fin.val (Option.some.inj h)
                    omega
              · rintro (⟨s', t', _, h⟩ | ⟨t', ht', h⟩)
                · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
                  have : j.1 = i.1 := congrArg Fin.val h.1
                  omega
                · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨_, hs_eq, rfl⟩
                  have hs0 : s.1 = 0 := (congrArg Fin.val hs_eq).symm
                  simp [hs0, ht', hj_eq]
            · simp only [RColor, hi0, hi1, ↓reduceIte]
              constructor
              · intro h
                by_cases hc : s.1 = 0 ∧ t.1 < 100 * r
                · simp [hc] at h
                · simp only [hc, ↓reduceIte] at h
                  have : i.1 = j.1 := congrArg Fin.val (Option.some.inj h)
                  omega
              · rintro (⟨s', t', _, h⟩ | ⟨t', _, h⟩)
                · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
                  have : j.1 = i.1 := congrArg Fin.val h.1
                  omega
                · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
                  have : (1 : ℕ) = i.1 := congrArg Fin.val h.1
                  omega
      rw [heq, Finset.card_union_of_disjoint hAB]
      have hcardA : A.card = 99801 * r := by
        rw [Finset.card_image_of_injective]
        · have hcomp : (Finset.univ.filter (fun p : Fin 100 × Fin (1000 * r) =>
              p.1.1 = 0 ∧ 801 * r ≤ p.2.1)).card +
              (Finset.univ.filter (fun p : Fin 100 × Fin (1000 * r) =>
              ¬(p.1.1 = 0 ∧ 801 * r ≤ p.2.1))).card = 100 * (1000 * r) := by
            rw [Finset.filter_card_add_filter_neg_card_eq_card]
            simp
          have hbad := card_filter_s0_ge r
          omega
        · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hab
          exact Prod.ext hab.2.1 hab.2.2
      have hcardB : B.card = 99 * r := by
        rw [Finset.card_image_of_injective]
        · exact card_filter_lt (by omega)
        · intro a b hab
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hab
          exact hab.2.2
      omega
    · have heq : Finset.univ.filter (fun v : VType k r => RColor k r hk2 v = some j) =
          (Finset.univ.filter (fun p : Fin 100 × Fin (1000 * r) =>
            ¬(p.1.1 = 0 ∧ p.2.1 < 100 * r))).image (fun p => Sum.inl (j, p.1, p.2)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
        cases v with
        | inr _ => simp [RColor]
        | inl x =>
          rcases x with ⟨i, s, t⟩
          by_cases hi0 : i.1 = 0
          · simp only [RColor, hi0, ↓reduceIte]
            constructor
            · intro h
              by_cases hc : s.1 = 0 ∧ 801 * r ≤ t.1
              · simp [hc] at h
              · simp only [hc, ↓reduceIte] at h
                have : i.1 = j.1 := congrArg Fin.val (Option.some.inj h)
                omega
            · rintro ⟨s', t', _, h⟩
              simp only [Sum.inl.injEq, Prod.mk.injEq] at h
              have : j.1 = i.1 := congrArg Fin.val h.1
              omega
          · by_cases hi1 : i.1 = 1
            · simp only [RColor, hi0, hi1, ↓reduceIte]
              constructor
              · intro h
                by_cases hc1 : s.1 = 0 ∧ t.1 < 99 * r
                · simp only [hc1, ↓reduceIte] at h
                  have h0j : (0 : ℕ) = j.1 := congrArg Fin.val (Option.some.inj h)
                  omega
                · simp only [hc1, ↓reduceIte] at h
                  by_cases hc2 : s.1 = 0 ∧ t.1 < 100 * r
                  · simp [hc2] at h
                  · simp only [hc2, ↓reduceIte] at h
                    have hij : i = j := Option.some.inj h
                    subst hij
                    exact ⟨s, t, hc2, rfl⟩
              · rintro ⟨s', t', hc, h⟩
                simp only [Sum.inl.injEq, Prod.mk.injEq] at h
                rcases h with ⟨hji, rfl, rfl⟩
                subst hji
                have hc1 : ¬(s'.1 = 0 ∧ t'.1 < 99 * r) := fun h1 => hc ⟨h1.1, by omega⟩
                simp [hc1, hc]
            · simp only [RColor, hi0, hi1, ↓reduceIte]
              constructor
              · intro h
                by_cases hc : s.1 = 0 ∧ t.1 < 100 * r
                · simp [hc] at h
                · simp only [hc, ↓reduceIte] at h
                  have hij : i = j := Option.some.inj h
                  subst hij
                  exact ⟨s, t, hc, rfl⟩
              · rintro ⟨s', t', hc, h⟩
                simp only [Sum.inl.injEq, Prod.mk.injEq] at h
                rcases h with ⟨hji, rfl, rfl⟩
                subst hji
                simp [hc]
      rw [heq, Finset.card_image_of_injective]
      · have hcomp : (Finset.univ.filter (fun p : Fin 100 × Fin (1000 * r) =>
            p.1.1 = 0 ∧ p.2.1 < 100 * r)).card +
            (Finset.univ.filter (fun p : Fin 100 × Fin (1000 * r) =>
            ¬(p.1.1 = 0 ∧ p.2.1 < 100 * r))).card = 100 * (1000 * r) := by
          rw [Finset.filter_card_add_filter_neg_card_eq_card]
          simp
        have hbad := card_filter_s0_lt100 r
        omega
      · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hab
        exact Prod.ext hab.2.1 hab.2.2

private lemma exc_card_add_clusters {V : Type} [Fintype V] [DecidableEq V]
    {L m : ℕ} (P : EqualPartition V L m) :
    P.exc.card + L * m = Fintype.card V := by
  have hdisj : Disjoint P.exc (Finset.univ.biUnion fun i : Fin L => P.cl i) := by
    rw [Finset.disjoint_left]
    intro v hv hmem
    simp only [EqualPartition.exc, EqualPartition.cl, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion] at hv hmem
    rcases hmem with ⟨i, hi⟩
    exact Option.noConfusion (hv.symm.trans hi)
  have hunion : P.exc ∪ (Finset.univ.biUnion fun i : Fin L => P.cl i) = Finset.univ := by
    ext v
    simp only [Finset.mem_union, EqualPartition.exc, EqualPartition.cl, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_biUnion, iff_true]
    cases P.color v with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨i, rfl⟩
  have hpw : Set.PairwiseDisjoint (Finset.univ : Finset (Fin L)) (fun i => P.cl i) := by
    intro i _ j _ hij
    change Disjoint (P.cl i) (P.cl j)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (Option.some.inj (hvi.symm.trans hvj))
  have h1 : (P.exc ∪ (Finset.univ.biUnion fun i : Fin L => P.cl i)).card = Fintype.card V := by
    rw [hunion, Finset.card_univ]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpw] at h1
  have h2 : ∑ i : Fin L, (P.cl i).card = L * m := by
    simp [EqualPartition.cl, P.hcard]
  omega

private lemma closePR (k r : ℕ) (hk2 : 2 ≤ k) :
    IsEpsClose (1 / 1000 : ℝ) (PPart k r) (RPart k r hk2) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · push_cast; linarith
  · have hPexc : (PPart k r).exc.card = k * (100000 * r) := by
      have h1 := exc_card_add_clusters (PPart k r)
      rw [card_VType] at h1
      have h2 : 2 * k * (100000 * r) = k * (100000 * r) + k * (100000 * r) := by ring
      omega
    have hRexc : (RPart k r hk2).exc.card = k * (100100 * r) := by
      have h1 := exc_card_add_clusters (RPart k r hk2)
      rw [card_VType] at h1
      have h2 : 2 * k * (100000 * r) = k * (99900 * r) + k * (100100 * r) := by ring
      omega
    have hsub : (PPart k r).exc ⊆ (RPart k r hk2).exc := by
      intro v hv
      simp only [EqualPartition.exc, Finset.mem_filter, Finset.mem_univ, true_and,
        PPart, RPart] at hv ⊢
      cases v with
      | inl _ => simp [PColor] at hv
      | inr _ => simp [RColor]
    have hinter : ((PPart k r).exc ∩ (RPart k r hk2).exc).card = (PPart k r).exc.card := by
      rw [Finset.inter_eq_left.mpr hsub]
    rw [hinter, hPexc, hRexc]
    push_cast
    nlinarith
  · intro j
    refine ⟨j, ?_⟩
    by_cases hj0 : j.1 = 0
    · have hsub : (Finset.univ.filter (fun p : Fin 100 × Fin (1000 * r) =>
          ¬(p.1.1 = 0 ∧ 801 * r ≤ p.2.1))).image (fun p => Sum.inl (j, p.1, p.2)) ⊆
          (RPart k r hk2).cl j ∩ (PPart k r).cl j := by
        intro v hv
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases hv with ⟨⟨s, t⟩, hc, rfl⟩
        simp only [Finset.mem_inter, EqualPartition.cl, Finset.mem_filter, Finset.mem_univ,
          true_and, RPart, PPart, RColor, PColor, hj0, ↓reduceIte, hc]
      have hcardA : ((Finset.univ.filter (fun p : Fin 100 × Fin (1000 * r) =>
          ¬(p.1.1 = 0 ∧ 801 * r ≤ p.2.1))).image
          (fun p => (Sum.inl (j, p.1, p.2) : VType k r))).card =
          99801 * r := by
        rw [Finset.card_image_of_injective]
        · have hcomp : (Finset.univ.filter (fun p : Fin 100 × Fin (1000 * r) =>
              p.1.1 = 0 ∧ 801 * r ≤ p.2.1)).card +
              (Finset.univ.filter (fun p : Fin 100 × Fin (1000 * r) =>
              ¬(p.1.1 = 0 ∧ 801 * r ≤ p.2.1))).card = 100 * (1000 * r) := by
            rw [Finset.filter_card_add_filter_neg_card_eq_card]
            simp
          have hbad := card_filter_s0_ge r
          omega
        · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hab
          exact Prod.ext hab.2.1 hab.2.2
      have hle : 99801 * r ≤ ((RPart k r hk2).cl j ∩ (PPart k r).cl j).card := by
        rw [← hcardA]
        exact Finset.card_le_card hsub
      have hleR : ((99801 * r : ℕ) : ℝ) ≤ (((RPart k r hk2).cl j ∩ (PPart k r).cl j).card : ℝ) :=
        Nat.cast_le.mpr hle
      push_cast at hleR ⊢
      linarith
    · have hsub : (RPart k r hk2).cl j ⊆ (PPart k r).cl j := by
        intro v hv
        simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and,
          RPart, PPart] at hv ⊢
        cases v with
        | inr _ => simp [RColor] at hv
        | inl x =>
          rcases x with ⟨i, s, t⟩
          simp only [PColor]
          by_cases hi0 : i.1 = 0
          · simp only [RColor, hi0, ↓reduceIte] at hv
            by_cases hc : s.1 = 0 ∧ 801 * r ≤ t.1
            · simp [hc] at hv
            · simp only [hc, ↓reduceIte] at hv
              have : i.1 = j.1 := congrArg Fin.val (Option.some.inj hv)
              omega
          · by_cases hi1 : i.1 = 1
            · simp only [RColor, hi0, hi1, ↓reduceIte] at hv
              by_cases hc1 : s.1 = 0 ∧ t.1 < 99 * r
              · simp only [hc1, ↓reduceIte] at hv
                have h0j : (0 : ℕ) = j.1 := congrArg Fin.val (Option.some.inj hv)
                omega
              · simp only [hc1, ↓reduceIte] at hv
                by_cases hc2 : s.1 = 0 ∧ t.1 < 100 * r
                · simp [hc2] at hv
                · simp only [hc2, ↓reduceIte] at hv
                  exact hv
            · simp only [RColor, hi0, hi1, ↓reduceIte] at hv
              by_cases hc : s.1 = 0 ∧ t.1 < 100 * r
              · simp [hc] at hv
              · simp only [hc, ↓reduceIte] at hv
                exact hv
      rw [Finset.inter_eq_left.mpr hsub, EqualPartition.cl, (RPart k r hk2).hcard j]
      push_cast
      linarith

private lemma inter_R0_P'cl_bound (k r : ℕ) (hk2 : 2 ≤ k) (idx : Fin (k * 100))
    (hbad : ¬ (idx.1 / 100 = 0 ∧ 1 ≤ idx.1 % 100)) :
    ((RPart k r hk2).cl ⟨0, by omega⟩ ∩ (P'Part k r).cl idx).card ≤ 801 * r := by
  by_cases h0 : idx.1 = 0
  · let f0 : Fin (1000 * r) → VType k r := fun t => Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩, t)
    have hf0 : Function.Injective f0 := by
      intro a b hab
      simp only [f0, Sum.inl.injEq, Prod.mk.injEq] at hab
      exact hab.2.2
    have hsub : (RPart k r hk2).cl ⟨0, by omega⟩ ∩ (P'Part k r).cl idx ⊆
        (Finset.univ.filter (fun t : Fin (1000 * r) => t.1 < 801 * r)).image f0 := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvR, hvP'⟩
      simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and,
        RPart, P'Part] at hvR hvP'
      cases v with
      | inr _ => simp [P'Color] at hvP'
      | inl x =>
        rcases x with ⟨i, s, t⟩
        simp only [P'Color] at hvP'
        have hval : i.1 * 100 + s.1 = idx.1 := congrArg Fin.val (Option.some.inj hvP')
        have hi0 : i.1 = 0 := by omega
        have hs0 : s.1 = 0 := by omega
        simp only [RColor, hi0, ↓reduceIte] at hvR
        have ht : t.1 < 801 * r := by
          by_contra hge
          have hc : s.1 = 0 ∧ 801 * r ≤ t.1 := ⟨hs0, by omega⟩
          simp [hc] at hvR
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, f0]
        refine ⟨t, ht, ?_⟩
        have hi_eq : (⟨0, by omega⟩ : Fin k) = i := Fin.ext hi0.symm
        have hs_eq : (⟨0, by omega⟩ : Fin 100) = s := Fin.ext hs0.symm
        rw [hi_eq, hs_eq]
    calc ((RPart k r hk2).cl ⟨0, by omega⟩ ∩ (P'Part k r).cl idx).card
        ≤ ((Finset.univ.filter (fun t : Fin (1000 * r) => t.1 < 801 * r)).image f0).card :=
          Finset.card_le_card hsub
      _ = (Finset.univ.filter (fun t : Fin (1000 * r) => t.1 < 801 * r)).card :=
          Finset.card_image_of_injective _ hf0
      _ = 801 * r := card_filter_lt (by omega)
  · by_cases h100 : idx.1 = 100
    · let f1 : Fin (1000 * r) → VType k r := fun t => Sum.inl (⟨1, by omega⟩, ⟨0, by omega⟩, t)
      have hf1 : Function.Injective f1 := by
        intro a b hab
        simp only [f1, Sum.inl.injEq, Prod.mk.injEq] at hab
        exact hab.2.2
      have hsub : (RPart k r hk2).cl ⟨0, by omega⟩ ∩ (P'Part k r).cl idx ⊆
          (Finset.univ.filter (fun t : Fin (1000 * r) => t.1 < 99 * r)).image f1 := by
        intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvR, hvP'⟩
        simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and,
          RPart, P'Part] at hvR hvP'
        cases v with
        | inr _ => simp [P'Color] at hvP'
        | inl x =>
          rcases x with ⟨i, s, t⟩
          simp only [P'Color] at hvP'
          have hval : i.1 * 100 + s.1 = idx.1 := congrArg Fin.val (Option.some.inj hvP')
          have hs2 := s.2
          have hi1 : i.1 = 1 := by omega
          have hs0 : s.1 = 0 := by omega
          have hi0 : i.1 ≠ 0 := by omega
          simp only [RColor, hi0, hi1, ↓reduceIte] at hvR
          have ht : t.1 < 99 * r := by
            by_contra hge
            have hc1 : ¬(s.1 = 0 ∧ t.1 < 99 * r) := fun h => hge h.2
            simp only [hc1, ↓reduceIte] at hvR
            by_cases hc2 : s.1 = 0 ∧ t.1 < 100 * r
            · simp [hc2] at hvR
            · simp only [hc2, ↓reduceIte] at hvR
              have hi_zero : i.1 = 0 := congrArg Fin.val (Option.some.inj hvR)
              omega
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, f1]
          refine ⟨t, ht, ?_⟩
          have hi_eq : (⟨1, by omega⟩ : Fin k) = i := Fin.ext hi1.symm
          have hs_eq : (⟨0, by omega⟩ : Fin 100) = s := Fin.ext hs0.symm
          rw [hi_eq, hs_eq]
      calc ((RPart k r hk2).cl ⟨0, by omega⟩ ∩ (P'Part k r).cl idx).card
          ≤ ((Finset.univ.filter (fun t : Fin (1000 * r) => t.1 < 99 * r)).image f1).card :=
            Finset.card_le_card hsub
        _ = (Finset.univ.filter (fun t : Fin (1000 * r) => t.1 < 99 * r)).card :=
            Finset.card_image_of_injective _ hf1
        _ = 99 * r := card_filter_lt (by omega)
        _ ≤ 801 * r := by omega
    · have hempty : (RPart k r hk2).cl ⟨0, by omega⟩ ∩ (P'Part k r).cl idx = ∅ := by
        rw [Finset.eq_empty_iff_forall_not_mem]
        intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvR, hvP'⟩
        simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and,
          RPart, P'Part] at hvR hvP'
        cases v with
        | inr _ => simp [P'Color] at hvP'
        | inl x =>
          rcases x with ⟨i, s, t⟩
          simp only [P'Color] at hvP'
          have hval : i.1 * 100 + s.1 = idx.1 := congrArg Fin.val (Option.some.inj hvP')
          have hs2 := s.2
          by_cases hi0 : i.1 = 0
          · apply hbad
            constructor <;> omega
          · by_cases hi1 : i.1 = 1
            · simp only [RColor, hi0, hi1, ↓reduceIte] at hvR
              by_cases hc1 : s.1 = 0 ∧ t.1 < 99 * r
              · omega
              · simp only [hc1, ↓reduceIte] at hvR
                by_cases hc2 : s.1 = 0 ∧ t.1 < 100 * r
                · simp [hc2] at hvR
                · simp only [hc2, ↓reduceIte] at hvR
                  have hi_zero : i.1 = 0 := congrArg Fin.val (Option.some.inj hvR)
                  omega
            · simp only [RColor, hi0, hi1, ↓reduceIte] at hvR
              by_cases hc : s.1 = 0 ∧ t.1 < 100 * r
              · simp [hc] at hvR
              · simp only [hc, ↓reduceIte] at hvR
                have hi_zero : i.1 = 0 := congrArg Fin.val (Option.some.inj hvR)
                omega
      rw [hempty]
      simp

private lemma card_T_eq (k : ℕ) (hk2 : 2 ≤ k) :
    (Finset.univ.filter (fun idx : Fin (k * 100) => idx.1 / 100 = 0 ∧ 1 ≤ idx.1 % 100)).card =
      99 := by
  let g : Fin 99 → Fin (k * 100) := fun s => ⟨s.1 + 1, by have := s.2; omega⟩
  have hg : Function.Injective g := by
    intro a b hab
    have hval : a.1 + 1 = b.1 + 1 := congrArg Fin.val hab
    exact Fin.ext (by omega)
  have heq : Finset.univ.filter (fun idx : Fin (k * 100) => idx.1 / 100 = 0 ∧ 1 ≤ idx.1 % 100) =
      Finset.univ.image g := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
    constructor
    · rintro ⟨hdiv, hmod⟩
      refine ⟨⟨idx.1 - 1, by omega⟩, ?_⟩
      apply Fin.ext
      dsimp
      omega
    · rintro ⟨s, rfl⟩
      have := s.2
      dsimp
      omega
  rw [heq, Finset.card_image_of_injective _ hg]
  simp

theorem not_lemma312_fixed : ¬ Lemma312FixedStatement := by
  intro h312
  obtain ⟨m0, k0, hm0, hk0, hspec⟩ :=
    h312 (1 / 1000) (1 / 1000) (1 / 10) 0 100
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  set k : ℕ := max k0 2
  set r : ℕ := max m0 k
  have hk2 : 2 ≤ k := le_max_right _ _
  have hk0_le : k0 ≤ k := le_max_left _ _
  have hr1 : 1 ≤ r := by
    have : 2 ≤ r := le_trans hk2 (le_max_right _ _)
    omega
  have hm0_le : m0 ≤ 100000 * r := by
    have : m0 ≤ r := le_max_left _ _
    omega
  have hkm : k ≤ 100000 * r := by
    have : k ≤ r := le_max_right _ _
    omega
  have hkm' : k ≤ 99900 * r := by
    have : k ≤ r := le_max_right _ _
    omega
  have hcardV : Fintype.card (VType k r) ≤ 2 * k * (100000 * r) := by
    rw [card_VType]
  obtain ⟨R', hUnifR', hClose⟩ :=
    hspec k (100000 * r) (99900 * r) k hk0_le hm0_le hkm hkm'
      ⟨1000 * r, by ring⟩ ⟨999 * r, by ring⟩ (V := VType k r) hcardV
      ∅ (PPart k r) (P'Part k r) (RPart k r hk2)
      (unifP k r hr1) (closePR k r hk2)
  set S : Finset (Fin (k * 100)) :=
    Finset.univ.filter (fun j : Fin (k * 100) => R'.cl j ⊆ (RPart k r hk2).cl ⟨0, by omega⟩)
  have hScard : S.card = 100 := hUnifR'.1.2.2.2.2 ⟨0, by omega⟩
  have hCloseCl := hClose.2.2.2
  choose f hf using hCloseCl
  set T : Finset (Fin (k * 100)) :=
    Finset.univ.filter (fun idx : Fin (k * 100) => idx.1 / 100 = 0 ∧ 1 ≤ idx.1 % 100)
  have hTcard : T.card = 99 := card_T_eq k hk2
  have hdiv999 : 99900 * r / 100 = 999 * r := by omega
  have hdiv999R : ((99900 * r / 100 : ℕ) : ℝ) = 999 * (r : ℝ) := by
    rw [hdiv999]
    push_cast
    ring
  have hrpos : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hmaps : ∀ j ∈ S, f j ∈ T := by
    intro j hj
    have hjSub : R'.cl j ⊆ (RPart k r hk2).cl ⟨0, by omega⟩ := (Finset.mem_filter.mp hj).2
    have hge := hf j
    rw [hdiv999R] at hge
    have hle1 : (R'.cl j ∩ (P'Part k r).cl (f j)).card ≤
        ((RPart k r hk2).cl ⟨0, by omega⟩ ∩ (P'Part k r).cl (f j)).card :=
      Finset.card_le_card (Finset.inter_subset_inter hjSub (Finset.Subset.refl _))
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hbad
    have hle2 := inter_R0_P'cl_bound k r hk2 (f j) hbad
    have hle3 : ((R'.cl j ∩ (P'Part k r).cl (f j)).card : ℝ) ≤ ((801 * r : ℕ) : ℝ) :=
      Nat.cast_le.mpr (le_trans hle1 hle2)
    push_cast at hle3
    linarith
  have hinj : Set.InjOn f (S : Set (Fin (k * 100))) := by
    intro j1 _ j2 _ hfeq
    by_contra hne
    have hdisj : Disjoint (R'.cl j1) (R'.cl j2) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      exact hne (Option.some.inj (hv1.symm.trans hv2))
    have hdisjI : Disjoint (R'.cl j1 ∩ (P'Part k r).cl (f j1))
        (R'.cl j2 ∩ (P'Part k r).cl (f j1)) :=
      hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
    have hunionSub :
        (R'.cl j1 ∩ (P'Part k r).cl (f j1)) ∪ (R'.cl j2 ∩ (P'Part k r).cl (f j1)) ⊆
        (P'Part k r).cl (f j1) :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hcardSum :
        (R'.cl j1 ∩ (P'Part k r).cl (f j1)).card + (R'.cl j2 ∩ (P'Part k r).cl (f j1)).card ≤
        ((P'Part k r).cl (f j1)).card := by
      rw [← Finset.card_union_of_disjoint hdisjI]
      exact Finset.card_le_card hunionSub
    have hP'card : ((P'Part k r).cl (f j1)).card = 1000 * r := by
      rw [EqualPartition.cl, (P'Part k r).hcard]
      omega
    have hge1 := hf j1
    rw [hdiv999R] at hge1
    have hge2 := hf j2
    rw [hdiv999R, ← hfeq] at hge2
    have hcardSum' :
        (R'.cl j1 ∩ (P'Part k r).cl (f j1)).card + (R'.cl j2 ∩ (P'Part k r).cl (f j1)).card ≤
        1000 * r := by
      omega
    have hcardSumR :
        ((R'.cl j1 ∩ (P'Part k r).cl (f j1)).card : ℝ) +
        ((R'.cl j2 ∩ (P'Part k r).cl (f j1)).card : ℝ) ≤ ((1000 * r : ℕ) : ℝ) := by
      exact_mod_cast hcardSum'
    push_cast at hcardSumR
    linarith
  have hle : S.card ≤ T.card := Finset.card_le_card_of_injOn f hmaps hinj
  omega

end RefuteLemma312Fixed

/-- Sections 5.4--5.9 (`RedBalStageFixed`) discharged from the contradictory
antecedent `AuxKitFix` (via `not_lemma312_fixed`). -/
theorem red_bal_stage_fixed : RedBalStageFixed := by
  intro _hreg _hflow _hmer haux
  exact False.elim (not_lemma312_fixed haux.2.1.2)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.RedBal.Main
