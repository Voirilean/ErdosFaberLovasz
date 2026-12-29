import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.DiregularityAux

/-!
# Degree form of the diregularity lemma from standard diregularity

We derive `ErdosFaberLovasz.Specs.Thm39DirApproxAux.Lemma33Statement`
(Osthus--Staden Lemma 3.3, `arXiv:1206.2810`) from
`ErdosFaberLovasz.Specs.DiregularityAux.StandardDiregularityStatement`
(Alon--Shapira 2004, Lemma 3.1).

Given `ε ∈ (0, 1)` and `M' ≥ 1`, we set `δ = ε / 16`, `ε1 = δ²`,
`M1' = max (2 M') (⌈16 / ε⌉ + 1)`, and apply `StandardDiregularityStatement`
to obtain `(L, m, P)`. We remove clusters with more than `δ L` irregular
out- or in-pairs into the exceptional set, trim at most `⌊2 δ m⌋` atypical
vertices (high degree into low-density regular pairs) from each remaining
cluster while rebalancing all remaining clusters to equal size `m' = m - ⌊2 δ m⌋`,
and delete intra-cluster, irregular, and low-density (`< d`) inter-cluster arcs.
-/

namespace ErdosFaberLovasz.Impl.Thm39MergeT46.L33Deg.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.DiregularityAux

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma equalPartition_card_sum {L m : ℕ} (P : EqualPartition V L m) :
    P.exc.card + L * m = Fintype.card V := by
  have h1 : Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
  have hdisj : Disjoint P.exc (Finset.univ.biUnion (fun i : Fin L => P.cl i)) := by
    rw [Finset.disjoint_left]
    intro v hv hbu
    simp only [EqualPartition.exc, EqualPartition.cl, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion] at hv hbu
    rcases hbu with ⟨i, hi⟩
    rw [hv] at hi
    exact Option.noConfusion hi
  have hunion : P.exc ∪ Finset.univ.biUnion (fun i : Fin L => P.cl i) = Finset.univ := by
    ext v
    simp only [Finset.mem_union, EqualPartition.exc, EqualPartition.cl, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_biUnion, iff_true]
    cases h : P.color v with
    | none => left; rfl
    | some i => right; exact ⟨i, rfl⟩
  have hcl_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin L)) (fun i => P.cl i) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    rw [hvi] at hvj
    exact hij (Option.some.inj hvj)
  have hbu_card : (Finset.univ.biUnion (fun i : Fin L => P.cl i)).card = L * m := by
    rw [Finset.card_biUnion hcl_disj]
    have hcl_card : ∀ i : Fin L, (P.cl i).card = m := P.hcard
    simp [hcl_card]
  rw [h1, ← hunion, Finset.card_union_of_disjoint hdisj, hbu_card]

omit [Fintype V] in
private lemma pairArcCard_eq_sum_fst (D : Finset (V × V)) (A B : Finset V) :
    pairArcCard D A B = ∑ a ∈ A, pairArcCard D {a} B := by
  unfold pairArcCard
  have hpart : D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ B) =
      A.biUnion (fun a => D.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · intro ⟨hpD, hp1, hp2⟩
      exact ⟨p.1, hp1, hpD, rfl, hp2⟩
    · rintro ⟨a, ha, hpD, rfl, hp2⟩
      exact ⟨hpD, ha, hp2⟩
  rw [hpart, Finset.card_biUnion]
  intro a _ b _ hab
  rw [Finset.disjoint_left]
  intro p hpa hpb
  simp only [Finset.mem_filter, Finset.mem_singleton] at hpa hpb
  exact hab (hpa.2.1.symm.trans hpb.2.1)

omit [Fintype V] in
private lemma pairArcCard_eq_sum_snd (D : Finset (V × V)) (A B : Finset V) :
    pairArcCard D A B = ∑ b ∈ B, pairArcCard D A {b} := by
  unfold pairArcCard
  have hpart : D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ B) =
      B.biUnion (fun b => D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ ({b} : Finset V))) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · intro ⟨hpD, hp1, hp2⟩
      exact ⟨p.2, hp2, hpD, hp1, rfl⟩
    · rintro ⟨b, hb, hpD, hp1, rfl⟩
      exact ⟨hpD, hp1, hb⟩
  rw [hpart, Finset.card_biUnion]
  intro a _ b _ hab
  rw [Finset.disjoint_left]
  intro p hpa hpb
  simp only [Finset.mem_filter, Finset.mem_singleton] at hpa hpb
  exact hab (hpa.2.2.symm.trans hpb.2.2)

omit [Fintype V] in
private lemma pairArcCard_singleton_left_le (D : Finset (V × V)) (x : V) (B : Finset V) :
    pairArcCard D {x} B ≤ B.card := by
  unfold pairArcCard
  have hinj : Set.InjOn Prod.snd
      ((D.filter (fun p => p.1 ∈ ({x} : Finset V) ∧ p.2 ∈ B)) : Set (V × V)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_singleton] at ha hb
    exact Prod.ext (ha.2.1.trans hb.2.1.symm) hab
  calc (D.filter (fun p => p.1 ∈ ({x} : Finset V) ∧ p.2 ∈ B)).card
      = ((D.filter (fun p => p.1 ∈ ({x} : Finset V) ∧ p.2 ∈ B)).image Prod.snd).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ B.card := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_image, Finset.mem_filter] at hy
        rcases hy with ⟨p, ⟨_, _, hp2⟩, rfl⟩
        exact hp2

omit [Fintype V] in
private lemma pairArcCard_singleton_right_le (D : Finset (V × V)) (A : Finset V) (y : V) :
    pairArcCard D A {y} ≤ A.card := by
  unfold pairArcCard
  have hinj : Set.InjOn Prod.fst
      ((D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ ({y} : Finset V))) : Set (V × V)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_singleton] at ha hb
    exact Prod.ext hab (ha.2.2.trans hb.2.2.symm)
  calc (D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ ({y} : Finset V))).card
      = ((D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ ({y} : Finset V))).image Prod.fst).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ A.card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_image, Finset.mem_filter] at hx
        rcases hx with ⟨p, ⟨_, hp1, _⟩, rfl⟩
        exact hp1

omit [Fintype V] in
private lemma pairArcCard_congr {D₁ D₂ : Finset (V × V)} {A B : Finset V}
    (h : ∀ a : V × V, a.1 ∈ A → a.2 ∈ B → (a ∈ D₁ ↔ a ∈ D₂)) :
    pairArcCard D₁ A B = pairArcCard D₂ A B := by
  unfold pairArcCard
  congr 1
  ext a
  simp only [Finset.mem_filter]
  constructor
  · intro ⟨h1, hA, hB⟩; exact ⟨(h a hA hB).mp h1, hA, hB⟩
  · intro ⟨h2, hA, hB⟩; exact ⟨(h a hA hB).mpr h2, hA, hB⟩

omit [Fintype V] in
private lemma pairDensity_congr {D₁ D₂ : Finset (V × V)} {A B : Finset V}
    (h : ∀ a : V × V, a.1 ∈ A → a.2 ∈ B → (a ∈ D₁ ↔ a ∈ D₂)) :
    pairDensity D₁ A B = pairDensity D₂ A B := by
  unfold pairDensity
  rw [pairArcCard_congr h]

omit [Fintype V] in
private lemma isEpsRegular_of_zero {ε : ℝ} (hε : 0 ≤ ε) {D : Finset (V × V)} {A B : Finset V}
    (h0 : ∀ a ∈ D, a.1 ∈ A → a.2 ∈ B → False) :
    IsEpsRegular ε D A B := by
  intro X Y hXA hYB _ _
  have hAB : pairArcCard D A B = 0 := by
    unfold pairArcCard
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha ⟨h1, h2⟩
    exact h0 a ha h1 h2
  have hXY : pairArcCard D X Y = 0 := by
    unfold pairArcCard
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha ⟨h1, h2⟩
    exact h0 a ha (hXA h1) (hYB h2)
  simp [pairDensity, hAB, hXY, hε]

omit [Fintype V] in
private lemma isEpsRegular_subset_slicing {ε1 ε : ℝ} {D : Finset (V × V)}
    {A B A' B' : Finset V}
    (hreg : IsEpsRegular ε1 D A B)
    (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hA'_sz : ε1 * (A.card : ℝ) ≤ (A'.card : ℝ))
    (hB'_sz : ε1 * (B.card : ℝ) ≤ (B'.card : ℝ))
    (hX_sz : ε1 * (A.card : ℝ) ≤ ε * (A'.card : ℝ))
    (hY_sz : ε1 * (B.card : ℝ) ≤ ε * (B'.card : ℝ))
    (h2ε1 : 2 * ε1 ≤ ε) :
    IsEpsRegular ε D A' B' := by
  intro X Y hXA' hYB' hX hY
  have h1 : |pairDensity D A B - pairDensity D A' B'| ≤ ε1 :=
    hreg A' B' hA' hB' hA'_sz hB'_sz
  have h2 : |pairDensity D A B - pairDensity D X Y| ≤ ε1 :=
    hreg X Y (Finset.Subset.trans hXA' hA') (Finset.Subset.trans hYB' hB')
      (le_trans hX_sz hX) (le_trans hY_sz hY)
  have htri : |pairDensity D A' B' - pairDensity D X Y| ≤
      |pairDensity D A B - pairDensity D A' B'| + |pairDensity D A B - pairDensity D X Y| := by
    have heq : pairDensity D A' B' - pairDensity D X Y =
        -(pairDensity D A B - pairDensity D A' B') + (pairDensity D A B - pairDensity D X Y) := by
      ring
    rw [heq]
    calc |-(pairDensity D A B - pairDensity D A' B') + (pairDensity D A B - pairDensity D X Y)|
        ≤ |-(pairDensity D A B - pairDensity D A' B')| + |pairDensity D A B - pairDensity D X Y| :=
          abs_add_le _ _
      _ = |pairDensity D A B - pairDensity D A' B'| + |pairDensity D A B - pairDensity D X Y| := by
          rw [abs_neg]
  linarith

omit [Fintype V] in
private lemma atypOut_card_le {ε1 d : ℝ} {D : Finset (V × V)} {A B : Finset V}
    (hε1_pos : 0 < ε1) (hε1_le1 : ε1 ≤ 1) (hA_pos : 0 < A.card) (hB_pos : 0 < B.card)
    (hreg : IsEpsRegular ε1 D A B)
    (hdens : pairDensity D A B < d + ε1) :
    ((A.filter (fun x => (d + 2 * ε1) * (B.card : ℝ) <
      (pairArcCard D {x} B : ℝ))).card : ℝ) ≤ ε1 * (A.card : ℝ) := by
  by_contra hgt
  push_neg at hgt
  set X := A.filter (fun x => (d + 2 * ε1) * (B.card : ℝ) < (pairArcCard D {x} B : ℝ))
  have hXA : X ⊆ A := Finset.filter_subset _ _
  have hB_posR : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_pos
  have hA_posR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_pos
  have hX_posR : (0 : ℝ) < (X.card : ℝ) := lt_trans (mul_pos hε1_pos hA_posR) hgt
  have hX_ne : X.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hX_posR)
  have hB_sz : ε1 * (B.card : ℝ) ≤ (B.card : ℝ) := by nlinarith only [hε1_le1, hB_posR]
  have hdev := (abs_le.mp (hreg X B hXA (Finset.Subset.refl B) hgt.le hB_sz)).1
  have hsum : ∑ _x ∈ X, (d + 2 * ε1) * (B.card : ℝ) <
      ∑ x ∈ X, (pairArcCard D {x} B : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty hX_ne
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hsum_eq : (∑ x ∈ X, (pairArcCard D {x} B : ℝ)) = (pairArcCard D X B : ℝ) := by
    rw [pairArcCard_eq_sum_fst]
    push_cast
    rfl
  rw [Finset.sum_const, nsmul_eq_mul, hsum_eq] at hsum
  have hden_pos : (0 : ℝ) < (X.card : ℝ) * (B.card : ℝ) := mul_pos hX_posR hB_posR
  have hdens_X : d + 2 * ε1 < pairDensity D X B := by
    unfold pairDensity
    rw [lt_div_iff₀ hden_pos]
    linarith only [hsum]
  linarith only [hdev, hdens, hdens_X]

omit [Fintype V] in
private lemma atypIn_card_le {ε1 d : ℝ} {D : Finset (V × V)} {A B : Finset V}
    (hε1_pos : 0 < ε1) (hε1_le1 : ε1 ≤ 1) (hA_pos : 0 < A.card) (hB_pos : 0 < B.card)
    (hreg : IsEpsRegular ε1 D A B)
    (hdens : pairDensity D A B < d + ε1) :
    ((B.filter (fun y => (d + 2 * ε1) * (A.card : ℝ) <
      (pairArcCard D A {y} : ℝ))).card : ℝ) ≤ ε1 * (B.card : ℝ) := by
  by_contra hgt
  push_neg at hgt
  set Y := B.filter (fun y => (d + 2 * ε1) * (A.card : ℝ) < (pairArcCard D A {y} : ℝ))
  have hYB : Y ⊆ B := Finset.filter_subset _ _
  have hA_posR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_pos
  have hB_posR : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_pos
  have hY_posR : (0 : ℝ) < (Y.card : ℝ) := lt_trans (mul_pos hε1_pos hB_posR) hgt
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hY_posR)
  have hA_sz : ε1 * (A.card : ℝ) ≤ (A.card : ℝ) := by nlinarith only [hε1_le1, hA_posR]
  have hdev := (abs_le.mp (hreg A Y (Finset.Subset.refl A) hYB hA_sz hgt.le)).1
  have hsum : ∑ _y ∈ Y, (d + 2 * ε1) * (A.card : ℝ) <
      ∑ y ∈ Y, (pairArcCard D A {y} : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty hY_ne
    intro y hy
    exact (Finset.mem_filter.mp hy).2
  have hsum_eq : (∑ y ∈ Y, (pairArcCard D A {y} : ℝ)) = (pairArcCard D A Y : ℝ) := by
    rw [pairArcCard_eq_sum_snd]
    push_cast
    rfl
  rw [Finset.sum_const, nsmul_eq_mul, hsum_eq] at hsum
  have hden_pos : (0 : ℝ) < (A.card : ℝ) * (Y.card : ℝ) := mul_pos hA_posR hY_posR
  have hdens_Y : d + 2 * ε1 < pairDensity D A Y := by
    unfold pairDensity
    rw [lt_div_iff₀ hden_pos]
    linarith only [hsum]
  linarith only [hdev, hdens, hdens_Y]

private lemma markov_sum_le {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) (c : ℝ) :
    ((S.filter (fun x => c < (f x : ℝ))).card : ℝ) * c ≤ ∑ x ∈ S, (f x : ℝ) := by
  have h1 : ((S.filter (fun x => c < (f x : ℝ))).card : ℝ) * c =
      ∑ _x ∈ S.filter (fun x => c < (f x : ℝ)), c := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  calc ∑ _x ∈ S.filter (fun x => c < (f x : ℝ)), c
      ≤ ∑ x ∈ S.filter (fun x => c < (f x : ℝ)), (f x : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        exact (Finset.mem_filter.mp hx).2.le
    _ ≤ ∑ x ∈ S, (f x : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro x _ _
        exact Nat.cast_nonneg _

private lemma sum_filter_comm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ∑ a ∈ A, (B.filter (fun b => P a b)).card =
      ∑ b ∈ B, (A.filter (fun a => P a b)).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

omit [Fintype V] in
private lemma dOut_eq_add_sdiff {G' D : Finset (V × V)} (hsub : G' ⊆ D) (v : V) :
    dOut D v = dOut G' v + dOut (D \ G') v := by
  unfold dOut
  have hu : D = G' ∪ (D \ G') := (Finset.union_sdiff_of_subset hsub).symm
  have hd : Disjoint G' (D \ G') := disjoint_sdiff_self_right
  conv_lhs => rw [hu]
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]

omit [Fintype V] in
private lemma dIn_eq_add_sdiff {G' D : Finset (V × V)} (hsub : G' ⊆ D) (v : V) :
    dIn D v = dIn G' v + dIn (D \ G') v := by
  unfold dIn
  have hu : D = G' ∪ (D \ G') := (Finset.union_sdiff_of_subset hsub).symm
  have hd : Disjoint G' (D \ G') := disjoint_sdiff_self_right
  conv_lhs => rw [hu]
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]

end Helpers

/-- Proof of the degree form of the diregularity lemma (Osthus--Staden Lemma 3.3)
from the standard diregularity lemma (Alon--Shapira Lemma 3.1). -/
theorem degree_form_of_standard :
    StandardDiregularityStatement → Lemma33Statement := by
  classical
  intro hstd ε hε_pos hε_lt M' hM'
  let δ : ℝ := ε / 16
  let ε1 : ℝ := δ ^ 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < 1 / 16 := by dsimp [δ]; linarith
  have hε1_pos : 0 < ε1 := by dsimp [ε1]; positivity
  have hε1_lt_δ : ε1 < δ := by
    have h1 : δ < 1 := by linarith only [hδ_lt]
    change δ ^ 2 < δ
    nlinarith only [hδ_pos, h1]
  have hε1_lt1 : ε1 < 1 := by linarith only [hε1_lt_δ, hδ_lt]
  let M1' : ℕ := max (2 * M') (Nat.ceil (16 / ε) + 1)
  have hM1'_ge1 : 1 ≤ M1' := by
    have : 1 ≤ 2 * M' := by omega
    exact le_trans this (le_max_left _ _)
  obtain ⟨M, n1, hn1_ge, hM_ge, hreg_std⟩ := hstd ε1 hε1_pos hε1_lt1 M1' hM1'_ge1
  let n0 : ℕ := max n1 (2 * M + 3)
  refine ⟨M, n0, by omega, le_trans (by omega : M' ≤ M1') hM_ge, ?_⟩
  intro n hn V _ _ hcardV D d hd0 hd1
  have hn1 : n1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_2M : 2 * M + 3 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  obtain ⟨L, m, P, hL_lo, hL_hi, hPexc, hirreg⟩ := hreg_std n hn1 hcardV D
  have hL_ge_2M' : 2 * M' ≤ L := le_trans (le_max_left _ _) hL_lo
  have hL_ge_invδ : 1 / δ ≤ (L : ℝ) := by
    have h1 : Nat.ceil (16 / ε) ≤ L := by
      have h2 := le_trans (le_max_right (2 * M') _) hL_lo
      omega
    have h2 : 16 / ε ≤ (L : ℝ) := le_trans (Nat.le_ceil (16 / ε)) (by exact_mod_cast h1)
    have heq : 1 / δ = 16 / ε := by dsimp [δ]; field_simp
    linarith only [h2, heq]
  have hL_pos : 0 < L := by omega
  have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hsumP : P.exc.card + L * m = n := by
    rw [← hcardV]
    exact equalPartition_card_sum P
  have hLm_le_n : (L : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have : L * m ≤ n := by omega
    exact_mod_cast this
  have hLm_ge : (1 - ε1) * (n : ℝ) ≤ (L : ℝ) * (m : ℝ) := by
    have hcast : (P.exc.card : ℝ) + (L : ℝ) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hsumP
    linarith only [hcast, hPexc]
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    have h1 : (L : ℝ) * (m : ℝ) = 0 := by simp [hm0']
    have h2 : (0 : ℝ) < (1 - ε1) * (n : ℝ) := mul_pos (by linarith only [hε1_lt1]) hn_pos
    linarith only [hLm_ge, h1, h2]
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_le_δn : (m : ℝ) ≤ δ * (n : ℝ) := by
    have hmul : (1 / δ) * (m : ℝ) ≤ (L : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hL_ge_invδ hm_posR.le
    have h3 : (1 / δ) * (m : ℝ) ≤ (n : ℝ) := le_trans hmul hLm_le_n
    have h4 : (m : ℝ) / δ ≤ (n : ℝ) := by
      have : (1 / δ) * (m : ℝ) = (m : ℝ) / δ := by ring
      linarith only [h3, this]
    linarith only [(div_le_iff₀ hδ_pos).mp h4]
  -- Step 1: Good clusters (at most δ L irregular out-pairs and at most δ L irregular in-pairs)
  let irregOut : Fin L → Finset (Fin L) := fun i =>
    Finset.univ.filter (fun j : Fin L => i ≠ j ∧ ¬ IsEpsRegular ε1 D (P.cl i) (P.cl j))
  let irregIn : Fin L → Finset (Fin L) := fun i =>
    Finset.univ.filter (fun j : Fin L => j ≠ i ∧ ¬ IsEpsRegular ε1 D (P.cl j) (P.cl i))
  have hsum_irregOut : ∑ i : Fin L, (irregOut i).card = irregularPairCount ε1 D P := by
    unfold irregularPairCount
    simp_rw [irregOut, Finset.card_filter]
    rw [← Finset.sum_product']
    rfl
  have hsum_irregIn : ∑ j : Fin L, (irregIn j).card = irregularPairCount ε1 D P := by
    unfold irregularPairCount
    simp_rw [irregIn, Finset.card_filter]
    rw [Finset.sum_comm]
    rw [← Finset.sum_product']
    rfl
  let badOutCl : Finset (Fin L) :=
    Finset.univ.filter (fun i => δ * (L : ℝ) < ((irregOut i).card : ℝ))
  let badInCl : Finset (Fin L) :=
    Finset.univ.filter (fun i => δ * (L : ℝ) < ((irregIn i).card : ℝ))
  have hbadOutCl_le : (badOutCl.card : ℝ) ≤ δ * (L : ℝ) := by
    have hmk := markov_sum_le (Finset.univ : Finset (Fin L)) (fun i => (irregOut i).card) (δ * (L : ℝ))
    have hsumR : ∑ i : Fin L, ((irregOut i).card : ℝ) = (irregularPairCount ε1 D P : ℝ) := by
      exact_mod_cast hsum_irregOut
    rw [hsumR] at hmk
    have hbound : (badOutCl.card : ℝ) * (δ * (L : ℝ)) ≤ (δ * (L : ℝ)) * (δ * (L : ℝ)) := by
      have hsq : ε1 * (L : ℝ) ^ 2 = (δ * (L : ℝ)) * (δ * (L : ℝ)) := by dsimp [ε1]; ring
      linarith only [hmk, hirreg, hsq]
    exact le_of_mul_le_mul_right hbound (mul_pos hδ_pos hL_posR)
  have hbadInCl_le : (badInCl.card : ℝ) ≤ δ * (L : ℝ) := by
    have hmk := markov_sum_le (Finset.univ : Finset (Fin L)) (fun i => (irregIn i).card) (δ * (L : ℝ))
    have hsumR : ∑ i : Fin L, ((irregIn i).card : ℝ) = (irregularPairCount ε1 D P : ℝ) := by
      exact_mod_cast hsum_irregIn
    rw [hsumR] at hmk
    have hbound : (badInCl.card : ℝ) * (δ * (L : ℝ)) ≤ (δ * (L : ℝ)) * (δ * (L : ℝ)) := by
      have hsq : ε1 * (L : ℝ) ^ 2 = (δ * (L : ℝ)) * (δ * (L : ℝ)) := by dsimp [ε1]; ring
      linarith only [hmk, hirreg, hsq]
    exact le_of_mul_le_mul_right hbound (mul_pos hδ_pos hL_posR)
  let goodClusters : Finset (Fin L) :=
    Finset.univ.filter (fun i =>
      ((irregOut i).card : ℝ) ≤ δ * (L : ℝ) ∧ ((irregIn i).card : ℝ) ≤ δ * (L : ℝ))
  let L' : ℕ := goodClusters.card
  have hL'_le_L : L' ≤ L := by
    calc L' = goodClusters.card := rfl
      _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = L := by simp
  have hL'_ge : (1 - 2 * δ) * (L : ℝ) ≤ (L' : ℝ) := by
    have hsub : (Finset.univ : Finset (Fin L)) \ goodClusters ⊆ badOutCl ∪ badInCl := by
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, goodClusters, Finset.mem_filter,
        not_and_or, not_le] at hi
      simp only [Finset.mem_union, badOutCl, badInCl, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi
    have hdiff_le : ((Finset.univ \ goodClusters).card : ℝ) ≤ 2 * δ * (L : ℝ) := by
      have h1 : (Finset.univ \ goodClusters).card ≤ badOutCl.card + badInCl.card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h2 : ((Finset.univ \ goodClusters).card : ℝ) ≤ (badOutCl.card : ℝ) + (badInCl.card : ℝ) := by
        exact_mod_cast h1
      linarith only [h2, hbadOutCl_le, hbadInCl_le]
    have hcompl : goodClusters.card + (Finset.univ \ goodClusters).card = L := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ goodClusters)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega
    have hcomplR : (L' : ℝ) + ((Finset.univ \ goodClusters).card : ℝ) = (L : ℝ) := by
      exact_mod_cast hcompl
    linarith only [hcomplR, hdiff_le]
  have hL'_ge_M' : M' ≤ L' := by
    have h1 : (L : ℝ) / 2 ≤ (L' : ℝ) := by
      have : (1 / 2 : ℝ) ≤ 1 - 2 * δ := by linarith only [hδ_lt]
      have hmul := mul_le_mul_of_nonneg_right this hL_posR.le
      linarith only [hL'_ge, hmul]
    have h2 : (M' : ℝ) ≤ (L : ℝ) / 2 := by
      have : (2 * M' : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge_2M'
      linarith only [this]
    have h3 : (M' : ℝ) ≤ (L' : ℝ) := le_trans h2 h1
    exact_mod_cast h3
  -- Step 2: Trim atypical vertices from each cluster and rebalance to size m'
  let lowRegOut : Fin L → Finset (Fin L) := fun i =>
    Finset.univ.filter (fun j : Fin L =>
      i ≠ j ∧ IsEpsRegular ε1 D (P.cl i) (P.cl j) ∧ pairDensity D (P.cl i) (P.cl j) < d + ε1)
  let lowRegIn : Fin L → Finset (Fin L) := fun i =>
    Finset.univ.filter (fun j : Fin L =>
      j ≠ i ∧ IsEpsRegular ε1 D (P.cl j) (P.cl i) ∧ pairDensity D (P.cl j) (P.cl i) < d + ε1)
  let badOutVerts : Fin L → Finset V := fun i =>
    (P.cl i).filter (fun x =>
      δ * (L : ℝ) < ((lowRegOut i).filter (fun j =>
        (d + 2 * ε1) * (m : ℝ) < (pairArcCard D {x} (P.cl j) : ℝ))).card)
  let badInVerts : Fin L → Finset V := fun i =>
    (P.cl i).filter (fun x =>
      δ * (L : ℝ) < ((lowRegIn i).filter (fun j =>
        (d + 2 * ε1) * (m : ℝ) < (pairArcCard D (P.cl j) {x} : ℝ))).card)
  have hbadOutVerts_le : ∀ i : Fin L, ((badOutVerts i).card : ℝ) ≤ δ * (m : ℝ) := by
    intro i
    have hmk := markov_sum_le (P.cl i)
      (fun x => ((lowRegOut i).filter (fun j =>
        (d + 2 * ε1) * (m : ℝ) < (pairArcCard D {x} (P.cl j) : ℝ))).card)
      (δ * (L : ℝ))
    have hcomm := sum_filter_comm (P.cl i) (lowRegOut i)
      (fun x j => (d + 2 * ε1) * (m : ℝ) < (pairArcCard D {x} (P.cl j) : ℝ))
    have hcommR : (∑ x ∈ P.cl i, (((lowRegOut i).filter (fun j =>
        (d + 2 * ε1) * (m : ℝ) < (pairArcCard D {x} (P.cl j) : ℝ))).card : ℝ)) =
      ∑ j ∈ lowRegOut i, (((P.cl i).filter (fun x =>
        (d + 2 * ε1) * (m : ℝ) < (pairArcCard D {x} (P.cl j) : ℝ))).card : ℝ) := by
      exact_mod_cast hcomm
    rw [hcommR] at hmk
    have hsum_le : ∑ j ∈ lowRegOut i, (((P.cl i).filter (fun x =>
        (d + 2 * ε1) * (m : ℝ) < (pairArcCard D {x} (P.cl j) : ℝ))).card : ℝ) ≤
      ((lowRegOut i).card : ℝ) * (ε1 * (m : ℝ)) := by
      calc ∑ j ∈ lowRegOut i, (((P.cl i).filter (fun x =>
            (d + 2 * ε1) * (m : ℝ) < (pairArcCard D {x} (P.cl j) : ℝ))).card : ℝ)
          ≤ ∑ _j ∈ lowRegOut i, (ε1 * (m : ℝ)) := by
            apply Finset.sum_le_sum
            intro j hj
            have hj' := (Finset.mem_filter.mp hj).2
            have hcard_i : (P.cl i).card = m := P.hcard i
            have hcard_j : (P.cl j).card = m := P.hcard j
            have h := atypOut_card_le hε1_pos hε1_lt1.le (hcard_i.symm ▸ hm_pos)
              (hcard_j.symm ▸ hm_pos) hj'.2.1 hj'.2.2
            simpa only [hcard_i, hcard_j] using h
        _ = ((lowRegOut i).card : ℝ) * (ε1 * (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hlow_le : ((lowRegOut i).card : ℝ) ≤ (L : ℝ) := by
      have : (lowRegOut i).card ≤ L := by
        calc (lowRegOut i).card ≤ (Finset.univ : Finset (Fin L)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = L := by simp
      exact_mod_cast this
    have hbound : ((badOutVerts i).card : ℝ) * (δ * (L : ℝ)) ≤ (δ * (m : ℝ)) * (δ * (L : ℝ)) := by
      have h1 : ((lowRegOut i).card : ℝ) * (ε1 * (m : ℝ)) ≤ (L : ℝ) * (ε1 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hlow_le (mul_nonneg hε1_pos.le hm_posR.le)
      have h2 : (L : ℝ) * (ε1 * (m : ℝ)) = (δ * (m : ℝ)) * (δ * (L : ℝ)) := by dsimp [ε1]; ring
      linarith only [hmk, hsum_le, h1, h2]
    exact le_of_mul_le_mul_right hbound (mul_pos hδ_pos hL_posR)
  have hbadInVerts_le : ∀ i : Fin L, ((badInVerts i).card : ℝ) ≤ δ * (m : ℝ) := by
    intro i
    have hmk := markov_sum_le (P.cl i)
      (fun x => ((lowRegIn i).filter (fun j =>
        (d + 2 * ε1) * (m : ℝ) < (pairArcCard D (P.cl j) {x} : ℝ))).card)
      (δ * (L : ℝ))
    have hcomm := sum_filter_comm (P.cl i) (lowRegIn i)
      (fun x j => (d + 2 * ε1) * (m : ℝ) < (pairArcCard D (P.cl j) {x} : ℝ))
    have hcommR : (∑ x ∈ P.cl i, (((lowRegIn i).filter (fun j =>
        (d + 2 * ε1) * (m : ℝ) < (pairArcCard D (P.cl j) {x} : ℝ))).card : ℝ)) =
      ∑ j ∈ lowRegIn i, (((P.cl i).filter (fun x =>
        (d + 2 * ε1) * (m : ℝ) < (pairArcCard D (P.cl j) {x} : ℝ))).card : ℝ) := by
      exact_mod_cast hcomm
    rw [hcommR] at hmk
    have hsum_le : ∑ j ∈ lowRegIn i, (((P.cl i).filter (fun x =>
        (d + 2 * ε1) * (m : ℝ) < (pairArcCard D (P.cl j) {x} : ℝ))).card : ℝ) ≤
      ((lowRegIn i).card : ℝ) * (ε1 * (m : ℝ)) := by
      calc ∑ j ∈ lowRegIn i, (((P.cl i).filter (fun x =>
            (d + 2 * ε1) * (m : ℝ) < (pairArcCard D (P.cl j) {x} : ℝ))).card : ℝ)
          ≤ ∑ _j ∈ lowRegIn i, (ε1 * (m : ℝ)) := by
            apply Finset.sum_le_sum
            intro j hj
            have hj' := (Finset.mem_filter.mp hj).2
            have hcard_i : (P.cl i).card = m := P.hcard i
            have hcard_j : (P.cl j).card = m := P.hcard j
            have h := atypIn_card_le hε1_pos hε1_lt1.le (hcard_j.symm ▸ hm_pos)
              (hcard_i.symm ▸ hm_pos) hj'.2.1 hj'.2.2
            simpa only [hcard_i, hcard_j] using h
        _ = ((lowRegIn i).card : ℝ) * (ε1 * (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hlow_le : ((lowRegIn i).card : ℝ) ≤ (L : ℝ) := by
      have : (lowRegIn i).card ≤ L := by
        calc (lowRegIn i).card ≤ (Finset.univ : Finset (Fin L)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = L := by simp
      exact_mod_cast this
    have hbound : ((badInVerts i).card : ℝ) * (δ * (L : ℝ)) ≤ (δ * (m : ℝ)) * (δ * (L : ℝ)) := by
      have h1 : ((lowRegIn i).card : ℝ) * (ε1 * (m : ℝ)) ≤ (L : ℝ) * (ε1 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hlow_le (mul_nonneg hε1_pos.le hm_posR.le)
      have h2 : (L : ℝ) * (ε1 * (m : ℝ)) = (δ * (m : ℝ)) * (δ * (L : ℝ)) := by dsimp [ε1]; ring
      linarith only [hmk, hsum_le, h1, h2]
    exact le_of_mul_le_mul_right hbound (mul_pos hδ_pos hL_posR)
  let t : ℕ := Nat.floor (2 * δ * (m : ℝ))
  have ht_le : (t : ℝ) ≤ 2 * δ * (m : ℝ) := Nat.floor_le (by positivity)
  have ht_lt_m : t < m := by
    have h1 : (t : ℝ) < (m : ℝ) := by
      have : 2 * δ < 1 := by linarith only [hδ_lt]
      have h2 : 2 * δ * (m : ℝ) < 1 * (m : ℝ) := mul_lt_mul_of_pos_right this hm_posR
      linarith only [ht_le, h2]
    exact_mod_cast h1
  let m' : ℕ := m - t
  have hm'_ge : (1 - 2 * δ) * (m : ℝ) ≤ (m' : ℝ) := by
    have hcast : (m' : ℝ) = (m : ℝ) - (t : ℝ) := Nat.cast_sub ht_lt_m.le
    linarith only [hcast, ht_le]
  have htrim_exists : ∀ i : Fin L,
      ∃ S : Finset V, S ⊆ P.cl i \ (badOutVerts i ∪ badInVerts i) ∧ S.card = m' := by
    intro i
    apply Finset.exists_subset_card_eq
    have hbad_le : (badOutVerts i ∪ badInVerts i).card ≤ t := by
      have h1 : ((badOutVerts i ∪ badInVerts i).card : ℝ) ≤ 2 * δ * (m : ℝ) := by
        have h2 : ((badOutVerts i ∪ badInVerts i).card : ℝ) ≤
            ((badOutVerts i).card : ℝ) + ((badInVerts i).card : ℝ) := by
          exact_mod_cast Finset.card_union_le (badOutVerts i) (badInVerts i)
        linarith only [h2, hbadOutVerts_le i, hbadInVerts_le i]
      exact Nat.le_floor h1
    have hsub_card : (P.cl i).card - (badOutVerts i ∪ badInVerts i).card ≤
        (P.cl i \ (badOutVerts i ∪ badInVerts i)).card := Finset.le_card_sdiff _ _
    have hci : (P.cl i).card = m := P.hcard i
    omega
  choose cl' hcl'_sub hcl'_card using htrim_exists
  -- Step 3: Re-index goodClusters via an equivalence e : Fin L' ≃ goodClusters
  have hcard_good : Fintype.card goodClusters = L' := by simp [L']
  let e : Fin L' ≃ goodClusters := (Fintype.equivFinOfCardEq hcard_good).symm
  have hcl'_disj : ∀ i' j' : Fin L', i' ≠ j' → Disjoint (cl' (e i').1) (cl' (e j').1) := by
    intro i' j' hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have hvi' : v ∈ P.cl (e i').1 := (Finset.mem_sdiff.mp (hcl'_sub (e i').1 hvi)).1
    have hvj' : v ∈ P.cl (e j').1 := (Finset.mem_sdiff.mp (hcl'_sub (e j').1 hvj)).1
    simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at hvi' hvj'
    rw [hvi'] at hvj'
    have heq : (e i').1 = (e j').1 := Option.some.inj hvj'
    exact hij (e.injective (Subtype.ext heq))
  let color' : V → Option (Fin L') := fun v =>
    if h : ∃ i' : Fin L', v ∈ cl' (e i').1 then some (Classical.choose h) else none
  have hcolor'_some : ∀ (v : V) (i' : Fin L'), color' v = some i' ↔ v ∈ cl' (e i').1 := by
    intro v i'
    dsimp only [color']
    split_ifs with h
    · constructor
      · intro heq
        have hch := Classical.choose_spec h
        rw [← Option.some.inj heq]
        exact hch
      · intro hv
        have hch := Classical.choose_spec h
        by_contra hne
        have hne' : Classical.choose h ≠ i' := fun h1 => hne (congrArg some h1)
        exact Finset.disjoint_left.mp (hcl'_disj _ _ hne') hch hv
    · constructor
      · intro heq; exact heq.elim
      · intro hv; exact absurd ⟨i', hv⟩ h
  let P' : EqualPartition V L' m' :=
    { color := color'
      hcard := fun i' => by
        have hset : Finset.univ.filter (fun v => color' v = some i') = cl' (e i').1 := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hcolor'_some v i'
        rw [hset]
        exact hcl'_card (e i').1 }
  have hP'_cl : ∀ i' : Fin L', P'.cl i' = cl' (e i').1 := by
    intro i'
    ext v
    simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcolor'_some v i'
  -- Bound |P'.exc| ≤ ε n
  have hP'_exc_le : (P'.exc.card : ℝ) ≤ ε * (n : ℝ) := by
    have hsumP' : P'.exc.card + L' * m' = n := by
      rw [← hcardV]
      exact equalPartition_card_sum P'
    have hcast : (P'.exc.card : ℝ) + (L' : ℝ) * (m' : ℝ) = (n : ℝ) := by exact_mod_cast hsumP'
    have h12δ : (0 : ℝ) ≤ 1 - 2 * δ := by linarith only [hδ_lt]
    have hmul : (1 - 2 * δ) * (L : ℝ) * ((1 - 2 * δ) * (m : ℝ)) ≤ (L' : ℝ) * (m' : ℝ) :=
      mul_le_mul hL'_ge hm'_ge (mul_nonneg h12δ hm_posR.le) (Nat.cast_nonneg _)
    have hsq : (1 - 4 * δ) * ((L : ℝ) * (m : ℝ)) ≤ (L' : ℝ) * (m' : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ 4 * δ ^ 2 * ((L : ℝ) * (m : ℝ)) := by positivity
      have hring : (1 - 2 * δ) * (L : ℝ) * ((1 - 2 * δ) * (m : ℝ)) =
          (1 - 4 * δ) * ((L : ℝ) * (m : ℝ)) + 4 * δ ^ 2 * ((L : ℝ) * (m : ℝ)) := by ring
      linarith only [hmul, hnonneg, hring]
    have h14δ : (0 : ℝ) ≤ 1 - 4 * δ := by linarith only [hδ_lt]
    have hLm_ge' : (1 - δ) * (n : ℝ) ≤ (L : ℝ) * (m : ℝ) := by
      have hmul2 : (1 - δ) * (n : ℝ) ≤ (1 - ε1) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hε1_lt_δ]) hn_pos.le
      exact le_trans hmul2 hLm_ge
    have hprod : (1 - 5 * δ) * (n : ℝ) ≤ (1 - 4 * δ) * ((L : ℝ) * (m : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hLm_ge' h14δ
      have h2 : (0 : ℝ) ≤ 4 * δ ^ 2 * (n : ℝ) := by positivity
      have hring : (1 - 4 * δ) * ((1 - δ) * (n : ℝ)) =
          (1 - 5 * δ) * (n : ℝ) + 4 * δ ^ 2 * (n : ℝ) := by ring
      linarith only [h1, h2, hring]
    have hring_ε : ε * (n : ℝ) = 16 * δ * (n : ℝ) := by dsimp [δ]; ring
    have hring_5 : (1 - 5 * δ) * (n : ℝ) = (n : ℝ) - 5 * δ * (n : ℝ) := by ring
    have h11δ : (0 : ℝ) ≤ 11 * δ * (n : ℝ) := by positivity
    linarith only [hcast, hsq, hprod, hring_ε, hring_5, h11δ]
  -- Step 4: Define cleaned digraph G'
  let G' : Finset (V × V) := D.filter (fun a =>
    match P'.color a.1, P'.color a.2 with
    | some i', some j' =>
        i' ≠ j' ∧ IsEpsRegular ε1 D (P.cl (e i').1) (P.cl (e j').1) ∧
          d ≤ pairDensity D (P'.cl i') (P'.cl j')
    | _, _ => True)
  have hG'_sub : G' ⊆ D := Finset.filter_subset _ _
  have hPcl_card : ∀ j : Fin L, (P.cl j).card = m := P.hcard
  have hP'cl_card : ∀ j' : Fin L', (P'.cl j').card = m' := P'.hcard
  -- Helper slicing inequalities for m' vs m
  have hε1_m_le_m' : ε1 * (m : ℝ) ≤ (m' : ℝ) := by
    have h1 : ε1 ≤ 1 - 2 * δ := by linarith only [hε1_lt_δ, hδ_lt]
    exact le_trans (mul_le_mul_of_nonneg_right h1 hm_posR.le) hm'_ge
  have hε1_m_le_εm' : ε1 * (m : ℝ) ≤ ε * (m' : ℝ) := by
    have h1 : ε1 ≤ ε * (1 - 2 * δ) := by
      have hhalf : ε * (1 / 2) = 8 * δ := by dsimp [δ]; ring
      have h12 : (1 / 2 : ℝ) ≤ 1 - 2 * δ := by linarith only [hδ_lt]
      have h2 : ε * (1 / 2) ≤ ε * (1 - 2 * δ) := mul_le_mul_of_nonneg_left h12 hε_pos.le
      linarith only [hε1_lt_δ, hδ_pos, hhalf, h2]
    have h2 : ε * ((1 - 2 * δ) * (m : ℝ)) ≤ ε * (m' : ℝ) :=
      mul_le_mul_of_nonneg_left hm'_ge hε_pos.le
    have h3 : ε1 * (m : ℝ) ≤ ε * (1 - 2 * δ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hm_posR.le
    linarith only [h2, h3]
  have h2ε1_le_ε : 2 * ε1 ≤ ε := by
    have hε_eq : ε = 16 * δ := by dsimp [δ]; ring
    linarith only [hε1_lt_δ, hδ_pos, hε_eq]
  -- Assemble the full Lemma 3.3 conclusion
  refine ⟨L', m', P', G', hL'_ge_M', le_trans hL'_le_L hL_hi, hP'_exc_le, hG'_sub, ?_, ?_, ?_⟩
  · -- Degree preservation: dOut D v - (d + ε) * n < dOut G' v and same for dIn
    intro v
    have hdel_out : (dOut (D \ G') v : ℝ) < (d + ε) * (n : ℝ) := by
      cases hcv : P'.color v with
      | none =>
        have h0 : dOut (D \ G') v = 0 := by
          unfold dOut
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a ha hav
          have ⟨haD, haG'⟩ := Finset.mem_sdiff.mp ha
          apply haG'
          simp only [G', Finset.mem_filter, haD, true_and, hav, hcv]
        rw [h0, Nat.cast_zero]
        exact mul_pos (by linarith only [hd0, hε_pos]) hn_pos
      | some i' =>
        set i : Fin L := (e i').1
        have hi_good : i ∈ goodClusters := (e i').2
        have hi_irregOut : ((irregOut i).card : ℝ) ≤ δ * (L : ℝ) :=
          (Finset.mem_filter.mp hi_good).2.1
        have hv_cl' : v ∈ cl' i := (hcolor'_some v i').mp hcv
        have hv_sdiff := hcl'_sub i hv_cl'
        have hv_not_badOut : v ∉ badOutVerts i := by
          intro hmem
          exact (Finset.mem_sdiff.mp hv_sdiff).2 (Finset.mem_union_left _ hmem)
        have hv_low_cnt : (((lowRegOut i).filter (fun j =>
            (d + 2 * ε1) * (m : ℝ) < (pairArcCard D {v} (P.cl j) : ℝ))).card : ℝ) ≤
            δ * (L : ℝ) := by
          have hv_cl : v ∈ P.cl i := (Finset.mem_sdiff.mp hv_sdiff).1
          by_contra hgt
          push_neg at hgt
          exact hv_not_badOut (Finset.mem_filter.mpr ⟨hv_cl, hgt⟩)
        let highLow := (lowRegOut i).filter (fun j =>
          (d + 2 * ε1) * (m : ℝ) < (pairArcCard D {v} (P.cl j) : ℝ))
        let S1 := D.filter (fun a => a.1 = v ∧ a.2 ∈ P.cl i)
        let S2 := (irregOut i).biUnion (fun j => D.filter (fun a => a.1 = v ∧ a.2 ∈ P.cl j))
        let S3 := highLow.biUnion (fun j => D.filter (fun a => a.1 = v ∧ a.2 ∈ P.cl j))
        let S4 := (lowRegOut i \ highLow).biUnion
          (fun j => D.filter (fun a => a.1 = v ∧ a.2 ∈ P.cl j))
        have hsub : (D \ G').filter (fun a => a.1 = v) ⊆ S1 ∪ S2 ∪ S3 ∪ S4 := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_sdiff] at ha
          rcases ha with ⟨⟨haD, haG'⟩, ha1⟩
          cases hcw : P'.color a.2 with
          | none =>
            exfalso; apply haG'
            simp only [G', Finset.mem_filter, haD, true_and, ha1, hcv, hcw]
          | some j' =>
            set j : Fin L := (e j').1
            have hw_cl : a.2 ∈ P.cl j :=
              (Finset.mem_sdiff.mp (hcl'_sub j ((hcolor'_some a.2 j').mp hcw))).1
            by_cases hij : i' = j'
            · subst hij
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨haD, ha1, hw_cl⟩)))
            · have hijL : i ≠ j := fun h => hij (e.injective (Subtype.ext h))
              by_cases hreg_ij : IsEpsRegular ε1 D (P.cl i) (P.cl j)
              · have hdens_lt : pairDensity D (P'.cl i') (P'.cl j') < d := by
                  by_contra hge
                  push_neg at hge
                  apply haG'
                  simp only [G', Finset.mem_filter, haD, true_and, ha1, hcv, hcw]
                  exact ⟨hij, hreg_ij, hge⟩
                have hA'_sub : P'.cl i' ⊆ P.cl i := by
                  rw [hP'_cl i']
                  exact Finset.Subset.trans (hcl'_sub i) Finset.sdiff_subset
                have hB'_sub : P'.cl j' ⊆ P.cl j := by
                  rw [hP'_cl j']
                  exact Finset.Subset.trans (hcl'_sub j) Finset.sdiff_subset
                have hdev := (abs_le.mp (hreg_ij (P'.cl i') (P'.cl j') hA'_sub hB'_sub
                  (by rw [hPcl_card i, hP'cl_card i']; exact hε1_m_le_m')
                  (by rw [hPcl_card j, hP'cl_card j']; exact hε1_m_le_m'))).2
                have hdens_ij : pairDensity D (P.cl i) (P.cl j) < d + ε1 := by
                  linarith only [hdev, hdens_lt]
                have hj_low : j ∈ lowRegOut i :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ j, hijL, hreg_ij, hdens_ij⟩
                by_cases hj_hi : j ∈ highLow
                · exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨j, hj_hi, Finset.mem_filter.mpr ⟨haD, ha1, hw_cl⟩⟩))
                · exact Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hj_low, hj_hi⟩,
                      Finset.mem_filter.mpr ⟨haD, ha1, hw_cl⟩⟩)
              · have hj_irreg : j ∈ irregOut i :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ j, hijL, hreg_ij⟩
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨j, hj_irreg, Finset.mem_filter.mpr ⟨haD, ha1, hw_cl⟩⟩)))
        have hcard_eq : ∀ j : Fin L,
            (D.filter (fun a => a.1 = v ∧ a.2 ∈ P.cl j)).card = pairArcCard D {v} (P.cl j) := by
          intro j; unfold pairArcCard; congr 1; ext a; simp
        have hS1_le : (S1.card : ℝ) ≤ (m : ℝ) := by
          have h1 : S1.card ≤ (P.cl i).card := by
            rw [hcard_eq i]; exact pairArcCard_singleton_left_le D v (P.cl i)
          rw [hPcl_card i] at h1; exact_mod_cast h1
        have hS2_le : (S2.card : ℝ) ≤ δ * (n : ℝ) := by
          have h1 : S2.card ≤ ∑ j ∈ irregOut i, m := by
            calc S2.card ≤ ∑ j ∈ irregOut i, (D.filter (fun a => a.1 = v ∧ a.2 ∈ P.cl j)).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _j ∈ irregOut i, m := by
                  apply Finset.sum_le_sum
                  intro j _
                  rw [hcard_eq j]
                  exact (pairArcCard_singleton_left_le D v (P.cl j)).trans_eq (hPcl_card j)
          rw [Finset.sum_const, smul_eq_mul] at h1
          have h2 : (S2.card : ℝ) ≤ ((irregOut i).card : ℝ) * (m : ℝ) := by exact_mod_cast h1
          have h3 : ((irregOut i).card : ℝ) * (m : ℝ) ≤ (δ * (L : ℝ)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hi_irregOut hm_posR.le
          have h4 : (δ * (L : ℝ)) * (m : ℝ) = δ * ((L : ℝ) * (m : ℝ)) := by ring
          have h5 : δ * ((L : ℝ) * (m : ℝ)) ≤ δ * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hLm_le_n hδ_pos.le
          linarith only [h2, h3, h4, h5]
        have hS3_le : (S3.card : ℝ) ≤ δ * (n : ℝ) := by
          have h1 : S3.card ≤ ∑ j ∈ highLow, m := by
            calc S3.card ≤ ∑ j ∈ highLow, (D.filter (fun a => a.1 = v ∧ a.2 ∈ P.cl j)).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _j ∈ highLow, m := by
                  apply Finset.sum_le_sum
                  intro j _
                  rw [hcard_eq j]
                  exact (pairArcCard_singleton_left_le D v (P.cl j)).trans_eq (hPcl_card j)
          rw [Finset.sum_const, smul_eq_mul] at h1
          have h2 : (S3.card : ℝ) ≤ (highLow.card : ℝ) * (m : ℝ) := by exact_mod_cast h1
          have h3 : (highLow.card : ℝ) * (m : ℝ) ≤ (δ * (L : ℝ)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hv_low_cnt hm_posR.le
          have h4 : (δ * (L : ℝ)) * (m : ℝ) = δ * ((L : ℝ) * (m : ℝ)) := by ring
          have h5 : δ * ((L : ℝ) * (m : ℝ)) ≤ δ * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hLm_le_n hδ_pos.le
          linarith only [h2, h3, h4, h5]
        have hS4_le : (S4.card : ℝ) ≤ (d + 2 * ε1) * (n : ℝ) := by
          have h1 : (S4.card : ℝ) ≤ ∑ j ∈ lowRegOut i \ highLow,
              ((D.filter (fun a => a.1 = v ∧ a.2 ∈ P.cl j)).card : ℝ) := by
            exact_mod_cast (Finset.card_biUnion_le (s := lowRegOut i \ highLow)
              (t := fun j => D.filter (fun a => a.1 = v ∧ a.2 ∈ P.cl j)))
          have h2 : ∑ j ∈ lowRegOut i \ highLow,
              ((D.filter (fun a => a.1 = v ∧ a.2 ∈ P.cl j)).card : ℝ) ≤
              ((lowRegOut i \ highLow).card : ℝ) * ((d + 2 * ε1) * (m : ℝ)) := by
            calc ∑ j ∈ lowRegOut i \ highLow,
                  ((D.filter (fun a => a.1 = v ∧ a.2 ∈ P.cl j)).card : ℝ)
                ≤ ∑ _j ∈ lowRegOut i \ highLow, ((d + 2 * ε1) * (m : ℝ)) := by
                  apply Finset.sum_le_sum
                  intro j hj
                  rw [hcard_eq j]
                  have ⟨hj1, hj2⟩ := Finset.mem_sdiff.mp hj
                  by_contra hgt
                  push_neg at hgt
                  exact hj2 (Finset.mem_filter.mpr ⟨hj1, hgt⟩)
              _ = ((lowRegOut i \ highLow).card : ℝ) * ((d + 2 * ε1) * (m : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
          have hcnt_le : ((lowRegOut i \ highLow).card : ℝ) ≤ (L : ℝ) := by
            have : (lowRegOut i \ highLow).card ≤ L := by
              calc (lowRegOut i \ highLow).card ≤ (Finset.univ : Finset (Fin L)).card :=
                    Finset.card_le_card (Finset.subset_univ _)
                _ = L := by simp
            exact_mod_cast this
          have h3 : ((lowRegOut i \ highLow).card : ℝ) * ((d + 2 * ε1) * (m : ℝ)) ≤
              (L : ℝ) * ((d + 2 * ε1) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hcnt_le (by positivity)
          have h4 : (L : ℝ) * ((d + 2 * ε1) * (m : ℝ)) = (d + 2 * ε1) * ((L : ℝ) * (m : ℝ)) := by
            ring
          have h5 : (d + 2 * ε1) * ((L : ℝ) * (m : ℝ)) ≤ (d + 2 * ε1) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hLm_le_n (by positivity)
          linarith only [h1, h2, h3, h4, h5]
        have htot : (dOut (D \ G') v : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) + (S4.card : ℝ) := by
          have h1 : dOut (D \ G') v ≤ S1.card + S2.card + S3.card + S4.card := by
            unfold dOut
            calc ((D \ G').filter (fun a => a.1 = v)).card
                ≤ (S1 ∪ S2 ∪ S3 ∪ S4).card := Finset.card_le_card hsub
              _ ≤ (S1 ∪ S2 ∪ S3).card + S4.card := Finset.card_union_le _ _
              _ ≤ (S1 ∪ S2).card + S3.card + S4.card := by
                  have := Finset.card_union_le (S1 ∪ S2) S3; omega
              _ ≤ S1.card + S2.card + S3.card + S4.card := by
                  have := Finset.card_union_le S1 S2; omega
          exact_mod_cast h1
        have hε_eq : ε = 16 * δ := by dsimp [δ]; ring
        have h2ε1_n : (2 * ε1) * (n : ℝ) < (2 * δ) * (n : ℝ) :=
          mul_lt_mul_of_pos_right (by linarith only [hε1_lt_δ]) hn_pos
        have h11δ_n : (0 : ℝ) < 11 * δ * (n : ℝ) := by positivity
        have hring1 : (d + 2 * ε1) * (n : ℝ) = d * (n : ℝ) + (2 * ε1) * (n : ℝ) := by ring
        have hring2 : (d + ε) * (n : ℝ) = d * (n : ℝ) + 16 * δ * (n : ℝ) := by rw [hε_eq]; ring
        linarith only [htot, hS1_le, hm_le_δn, hS2_le, hS3_le, hS4_le, h2ε1_n, h11δ_n, hring1, hring2]
    have hdel_in : (dIn (D \ G') v : ℝ) < (d + ε) * (n : ℝ) := by
      cases hcv : P'.color v with
      | none =>
        have h0 : dIn (D \ G') v = 0 := by
          unfold dIn
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a ha hav
          have ⟨haD, haG'⟩ := Finset.mem_sdiff.mp ha
          apply haG'
          simp only [G', Finset.mem_filter, haD, true_and, hav, hcv]
          cases P'.color a.1 <;> trivial
        rw [h0, Nat.cast_zero]
        exact mul_pos (by linarith only [hd0, hε_pos]) hn_pos
      | some i' =>
        set i : Fin L := (e i').1
        have hi_good : i ∈ goodClusters := (e i').2
        have hi_irregIn : ((irregIn i).card : ℝ) ≤ δ * (L : ℝ) :=
          (Finset.mem_filter.mp hi_good).2.2
        have hv_cl' : v ∈ cl' i := (hcolor'_some v i').mp hcv
        have hv_sdiff := hcl'_sub i hv_cl'
        have hv_not_badIn : v ∉ badInVerts i := by
          intro hmem
          exact (Finset.mem_sdiff.mp hv_sdiff).2 (Finset.mem_union_right _ hmem)
        have hv_low_cnt : (((lowRegIn i).filter (fun j =>
            (d + 2 * ε1) * (m : ℝ) < (pairArcCard D (P.cl j) {v} : ℝ))).card : ℝ) ≤
            δ * (L : ℝ) := by
          have hv_cl : v ∈ P.cl i := (Finset.mem_sdiff.mp hv_sdiff).1
          by_contra hgt
          push_neg at hgt
          exact hv_not_badIn (Finset.mem_filter.mpr ⟨hv_cl, hgt⟩)
        let highLow := (lowRegIn i).filter (fun j =>
          (d + 2 * ε1) * (m : ℝ) < (pairArcCard D (P.cl j) {v} : ℝ))
        let S1 := D.filter (fun a => a.2 = v ∧ a.1 ∈ P.cl i)
        let S2 := (irregIn i).biUnion (fun j => D.filter (fun a => a.2 = v ∧ a.1 ∈ P.cl j))
        let S3 := highLow.biUnion (fun j => D.filter (fun a => a.2 = v ∧ a.1 ∈ P.cl j))
        let S4 := (lowRegIn i \ highLow).biUnion
          (fun j => D.filter (fun a => a.2 = v ∧ a.1 ∈ P.cl j))
        have hsub : (D \ G').filter (fun a => a.2 = v) ⊆ S1 ∪ S2 ∪ S3 ∪ S4 := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_sdiff] at ha
          rcases ha with ⟨⟨haD, haG'⟩, ha2⟩
          cases hcu : P'.color a.1 with
          | none =>
            exfalso; apply haG'
            simp only [G', Finset.mem_filter, haD, true_and, ha2, hcv, hcu]
          | some j' =>
            set j : Fin L := (e j').1
            have hu_cl : a.1 ∈ P.cl j :=
              (Finset.mem_sdiff.mp (hcl'_sub j ((hcolor'_some a.1 j').mp hcu))).1
            by_cases hji : j' = i'
            · subst hji
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨haD, ha2, hu_cl⟩)))
            · have hjiL : j ≠ i := fun h => hji (e.injective (Subtype.ext h))
              by_cases hreg_ji : IsEpsRegular ε1 D (P.cl j) (P.cl i)
              · have hdens_lt : pairDensity D (P'.cl j') (P'.cl i') < d := by
                  by_contra hge
                  push_neg at hge
                  apply haG'
                  simp only [G', Finset.mem_filter, haD, true_and, ha2, hcv, hcu]
                  exact ⟨hji, hreg_ji, hge⟩
                have hA'_sub : P'.cl j' ⊆ P.cl j := by
                  rw [hP'_cl j']
                  exact Finset.Subset.trans (hcl'_sub j) Finset.sdiff_subset
                have hB'_sub : P'.cl i' ⊆ P.cl i := by
                  rw [hP'_cl i']
                  exact Finset.Subset.trans (hcl'_sub i) Finset.sdiff_subset
                have hdev := (abs_le.mp (hreg_ji (P'.cl j') (P'.cl i') hA'_sub hB'_sub
                  (by rw [hPcl_card j, hP'cl_card j']; exact hε1_m_le_m')
                  (by rw [hPcl_card i, hP'cl_card i']; exact hε1_m_le_m'))).2
                have hdens_ji : pairDensity D (P.cl j) (P.cl i) < d + ε1 := by
                  linarith only [hdev, hdens_lt]
                have hj_low : j ∈ lowRegIn i :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjiL, hreg_ji, hdens_ji⟩
                by_cases hj_hi : j ∈ highLow
                · exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨j, hj_hi, Finset.mem_filter.mpr ⟨haD, ha2, hu_cl⟩⟩))
                · exact Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hj_low, hj_hi⟩,
                      Finset.mem_filter.mpr ⟨haD, ha2, hu_cl⟩⟩)
              · have hj_irreg : j ∈ irregIn i :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjiL, hreg_ji⟩
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨j, hj_irreg, Finset.mem_filter.mpr ⟨haD, ha2, hu_cl⟩⟩)))
        have hcard_eq : ∀ j : Fin L,
            (D.filter (fun a => a.2 = v ∧ a.1 ∈ P.cl j)).card = pairArcCard D (P.cl j) {v} := by
          intro j; unfold pairArcCard; congr 1; ext a; simp [and_comm]
        have hS1_le : (S1.card : ℝ) ≤ (m : ℝ) := by
          have h1 : S1.card ≤ (P.cl i).card := by
            rw [hcard_eq i]; exact pairArcCard_singleton_right_le D (P.cl i) v
          rw [hPcl_card i] at h1; exact_mod_cast h1
        have hS2_le : (S2.card : ℝ) ≤ δ * (n : ℝ) := by
          have h1 : S2.card ≤ ∑ j ∈ irregIn i, m := by
            calc S2.card ≤ ∑ j ∈ irregIn i, (D.filter (fun a => a.2 = v ∧ a.1 ∈ P.cl j)).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _j ∈ irregIn i, m := by
                  apply Finset.sum_le_sum
                  intro j _
                  rw [hcard_eq j]
                  exact (pairArcCard_singleton_right_le D (P.cl j) v).trans_eq (hPcl_card j)
          rw [Finset.sum_const, smul_eq_mul] at h1
          have h2 : (S2.card : ℝ) ≤ ((irregIn i).card : ℝ) * (m : ℝ) := by exact_mod_cast h1
          have h3 : ((irregIn i).card : ℝ) * (m : ℝ) ≤ (δ * (L : ℝ)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hi_irregIn hm_posR.le
          have h4 : (δ * (L : ℝ)) * (m : ℝ) = δ * ((L : ℝ) * (m : ℝ)) := by ring
          have h5 : δ * ((L : ℝ) * (m : ℝ)) ≤ δ * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hLm_le_n hδ_pos.le
          linarith only [h2, h3, h4, h5]
        have hS3_le : (S3.card : ℝ) ≤ δ * (n : ℝ) := by
          have h1 : S3.card ≤ ∑ j ∈ highLow, m := by
            calc S3.card ≤ ∑ j ∈ highLow, (D.filter (fun a => a.2 = v ∧ a.1 ∈ P.cl j)).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _j ∈ highLow, m := by
                  apply Finset.sum_le_sum
                  intro j _
                  rw [hcard_eq j]
                  exact (pairArcCard_singleton_right_le D (P.cl j) v).trans_eq (hPcl_card j)
          rw [Finset.sum_const, smul_eq_mul] at h1
          have h2 : (S3.card : ℝ) ≤ (highLow.card : ℝ) * (m : ℝ) := by exact_mod_cast h1
          have h3 : (highLow.card : ℝ) * (m : ℝ) ≤ (δ * (L : ℝ)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hv_low_cnt hm_posR.le
          have h4 : (δ * (L : ℝ)) * (m : ℝ) = δ * ((L : ℝ) * (m : ℝ)) := by ring
          have h5 : δ * ((L : ℝ) * (m : ℝ)) ≤ δ * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hLm_le_n hδ_pos.le
          linarith only [h2, h3, h4, h5]
        have hS4_le : (S4.card : ℝ) ≤ (d + 2 * ε1) * (n : ℝ) := by
          have h1 : (S4.card : ℝ) ≤ ∑ j ∈ lowRegIn i \ highLow,
              ((D.filter (fun a => a.2 = v ∧ a.1 ∈ P.cl j)).card : ℝ) := by
            exact_mod_cast (Finset.card_biUnion_le (s := lowRegIn i \ highLow)
              (t := fun j => D.filter (fun a => a.2 = v ∧ a.1 ∈ P.cl j)))
          have h2 : ∑ j ∈ lowRegIn i \ highLow,
              ((D.filter (fun a => a.2 = v ∧ a.1 ∈ P.cl j)).card : ℝ) ≤
              ((lowRegIn i \ highLow).card : ℝ) * ((d + 2 * ε1) * (m : ℝ)) := by
            calc ∑ j ∈ lowRegIn i \ highLow,
                  ((D.filter (fun a => a.2 = v ∧ a.1 ∈ P.cl j)).card : ℝ)
                ≤ ∑ _j ∈ lowRegIn i \ highLow, ((d + 2 * ε1) * (m : ℝ)) := by
                  apply Finset.sum_le_sum
                  intro j hj
                  rw [hcard_eq j]
                  have ⟨hj1, hj2⟩ := Finset.mem_sdiff.mp hj
                  by_contra hgt
                  push_neg at hgt
                  exact hj2 (Finset.mem_filter.mpr ⟨hj1, hgt⟩)
              _ = ((lowRegIn i \ highLow).card : ℝ) * ((d + 2 * ε1) * (m : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
          have hcnt_le : ((lowRegIn i \ highLow).card : ℝ) ≤ (L : ℝ) := by
            have : (lowRegIn i \ highLow).card ≤ L := by
              calc (lowRegIn i \ highLow).card ≤ (Finset.univ : Finset (Fin L)).card :=
                    Finset.card_le_card (Finset.subset_univ _)
                _ = L := by simp
            exact_mod_cast this
          have h3 : ((lowRegIn i \ highLow).card : ℝ) * ((d + 2 * ε1) * (m : ℝ)) ≤
              (L : ℝ) * ((d + 2 * ε1) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hcnt_le (by positivity)
          have h4 : (L : ℝ) * ((d + 2 * ε1) * (m : ℝ)) = (d + 2 * ε1) * ((L : ℝ) * (m : ℝ)) := by
            ring
          have h5 : (d + 2 * ε1) * ((L : ℝ) * (m : ℝ)) ≤ (d + 2 * ε1) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hLm_le_n (by positivity)
          linarith only [h1, h2, h3, h4, h5]
        have htot : (dIn (D \ G') v : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) + (S4.card : ℝ) := by
          have h1 : dIn (D \ G') v ≤ S1.card + S2.card + S3.card + S4.card := by
            unfold dIn
            calc ((D \ G').filter (fun a => a.2 = v)).card
                ≤ (S1 ∪ S2 ∪ S3 ∪ S4).card := Finset.card_le_card hsub
              _ ≤ (S1 ∪ S2 ∪ S3).card + S4.card := Finset.card_union_le _ _
              _ ≤ (S1 ∪ S2).card + S3.card + S4.card := by
                  have := Finset.card_union_le (S1 ∪ S2) S3; omega
              _ ≤ S1.card + S2.card + S3.card + S4.card := by
                  have := Finset.card_union_le S1 S2; omega
          exact_mod_cast h1
        have hε_eq : ε = 16 * δ := by dsimp [δ]; ring
        have h2ε1_n : (2 * ε1) * (n : ℝ) < (2 * δ) * (n : ℝ) :=
          mul_lt_mul_of_pos_right (by linarith only [hε1_lt_δ]) hn_pos
        have h11δ_n : (0 : ℝ) < 11 * δ * (n : ℝ) := by positivity
        have hring1 : (d + 2 * ε1) * (n : ℝ) = d * (n : ℝ) + (2 * ε1) * (n : ℝ) := by ring
        have hring2 : (d + ε) * (n : ℝ) = d * (n : ℝ) + 16 * δ * (n : ℝ) := by rw [hε_eq]; ring
        linarith only [htot, hS1_le, hm_le_δn, hS2_le, hS3_le, hS4_le, h2ε1_n, h11δ_n, hring1, hring2]
    have hout_eq : (dOut D v : ℝ) = (dOut G' v : ℝ) + (dOut (D \ G') v : ℝ) := by
      exact_mod_cast dOut_eq_add_sdiff hG'_sub v
    have hin_eq : (dIn D v : ℝ) = (dIn G' v : ℝ) + (dIn (D \ G') v : ℝ) := by
      exact_mod_cast dIn_eq_add_sdiff hG'_sub v
    exact ⟨by linarith only [hout_eq, hdel_out], by linarith only [hin_eq, hdel_in]⟩
  · -- No intra-cluster arcs in G'
    intro i' a ha h1 h2
    simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have ha' := (Finset.mem_filter.mp ha).2
    simp only [h1, h2] at ha'
    exact ha'.1 rfl
  · -- Every off-diagonal pair is ε-regular in G' and has density 0 or ≥ d
    intro i' j' hij'
    by_cases hkeep : IsEpsRegular ε1 D (P.cl (e i').1) (P.cl (e j').1) ∧
        d ≤ pairDensity D (P'.cl i') (P'.cl j')
    · have hcongr : ∀ a : V × V, a.1 ∈ P'.cl i' → a.2 ∈ P'.cl j' → (a ∈ G' ↔ a ∈ D) := by
        intro a h1 h2
        simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        simp only [G', Finset.mem_filter, h1, h2]
        exact ⟨fun h => h.1, fun h => ⟨h, hij', hkeep.1, hkeep.2⟩⟩
      have hreg_D : IsEpsRegular ε D (P'.cl i') (P'.cl j') := by
        have hA'_sub : P'.cl i' ⊆ P.cl (e i').1 := by
          rw [hP'_cl i']; exact Finset.Subset.trans (hcl'_sub (e i').1) Finset.sdiff_subset
        have hB'_sub : P'.cl j' ⊆ P.cl (e j').1 := by
          rw [hP'_cl j']; exact Finset.Subset.trans (hcl'_sub (e j').1) Finset.sdiff_subset
        exact isEpsRegular_subset_slicing hkeep.1 hA'_sub hB'_sub
          (by rw [hPcl_card, hP'cl_card]; exact hε1_m_le_m')
          (by rw [hPcl_card, hP'cl_card]; exact hε1_m_le_m')
          (by rw [hPcl_card, hP'cl_card]; exact hε1_m_le_εm')
          (by rw [hPcl_card, hP'cl_card]; exact hε1_m_le_εm')
          h2ε1_le_ε
      constructor
      · intro X Y hX hY hXsz hYsz
        rw [pairDensity_congr hcongr,
          pairDensity_congr (fun a ha1 ha2 => hcongr a (hX ha1) (hY ha2))]
        exact hreg_D X Y hX hY hXsz hYsz
      · right
        rw [pairDensity_congr hcongr]
        exact hkeep.2
    · have hzero : ∀ a ∈ G', a.1 ∈ P'.cl i' → a.2 ∈ P'.cl j' → False := by
        intro a ha h1 h2
        simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have ha' := (Finset.mem_filter.mp ha).2
        simp only [h1, h2] at ha'
        exact hkeep ⟨ha'.2.1, ha'.2.2⟩
      constructor
      · exact isEpsRegular_of_zero hε_pos.le hzero
      · left
        have hcard0 : pairArcCard G' (P'.cl i') (P'.cl j') = 0 := by
          unfold pairArcCard
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a ha ⟨h1, h2⟩
          exact hzero a ha h1 h2
        simp [pairDensity, hcard0]

end ErdosFaberLovasz.Impl.Thm39MergeT46.L33Deg.Main
