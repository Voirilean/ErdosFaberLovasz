import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux

/-!
# Pair arc-count helpers and bad-vertex cardinality bounds for regular pairs

Basic `Finset` identities for `pairArcCard`, `outCardInto`, `inCardInto`, monotonicity of
regularity/superregularity in `ε`, and the standard `< 2 * ε * |A|` bound on vertices whose
degree in an `(ε, d)`-regular pair deviates from `d * |B|` by more than `2 * ε * |B|`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.PairAux

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux

section BasicHelpers

variable {V : Type} [Fintype V] [DecidableEq V]

lemma outCardInto_eq_pairArcCard_singleton (H : Finset (V × V)) (x : V) (B : Finset V) :
    outCardInto H x B = pairArcCard H {x} B := by
  simp [outCardInto, pairArcCard]

lemma inCardInto_eq_pairArcCard_singleton (H : Finset (V × V)) (x : V) (A : Finset V) :
    inCardInto H x A = pairArcCard H A {x} := by
  simp [inCardInto, pairArcCard, and_comm]

lemma pairArcCard_le_right (H : Finset (V × V)) (x : V) (B : Finset V) :
    pairArcCard H {x} B ≤ B.card := by
  have hsub : (H.filter (fun a => a.1 ∈ ({x} : Finset V) ∧ a.2 ∈ B)).image Prod.snd ⊆ B := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2.2
  have hinj : Set.InjOn Prod.snd (H.filter (fun a => a.1 ∈ ({x} : Finset V) ∧ a.2 ∈ B) : Set (V × V)) := by
    intro a ha b hb hab
    have ha1 : a.1 = x := by simpa using (Finset.mem_filter.mp ha).2.1
    have hb1 : b.1 = x := by simpa using (Finset.mem_filter.mp hb).2.1
    exact Prod.ext (ha1.trans hb1.symm) hab
  calc
    pairArcCard H {x} B
        = ((H.filter (fun a => a.1 ∈ ({x} : Finset V) ∧ a.2 ∈ B)).image Prod.snd).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ B.card := Finset.card_le_card hsub

lemma pairArcCard_le_left (H : Finset (V × V)) (A : Finset V) (y : V) :
    pairArcCard H A {y} ≤ A.card := by
  have hsub : (H.filter (fun a => a.1 ∈ A ∧ a.2 ∈ ({y} : Finset V))).image Prod.fst ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2.1
  have hinj : Set.InjOn Prod.fst (H.filter (fun a => a.1 ∈ A ∧ a.2 ∈ ({y} : Finset V)) : Set (V × V)) := by
    intro a ha b hb hab
    have ha2 : a.2 = y := by simpa using (Finset.mem_filter.mp ha).2.2
    have hb2 : b.2 = y := by simpa using (Finset.mem_filter.mp hb).2.2
    exact Prod.ext hab (ha2.trans hb2.symm)
  calc
    pairArcCard H A {y}
        = ((H.filter (fun a => a.1 ∈ A ∧ a.2 ∈ ({y} : Finset V))).image Prod.fst).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ A.card := Finset.card_le_card hsub

lemma pairArcCard_sum_left (H : Finset (V × V)) (A B : Finset V) :
    pairArcCard H A B = ∑ a ∈ A, pairArcCard H {a} B := by
  unfold pairArcCard
  have hbi : H.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B) =
      A.biUnion (fun a => H.filter (fun e => e.1 ∈ ({a} : Finset V) ∧ e.2 ∈ B)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨he, h1, h2⟩; exact ⟨e.1, h1, he, rfl, h2⟩
    · rintro ⟨a, ha, he, rfl, h2⟩; exact ⟨he, ha, h2⟩
  rw [hbi, Finset.card_biUnion]
  intro a _ b _ hab
  rw [Finset.disjoint_left]
  intro e he1 he2
  have h1 : e.1 = a := by simpa using (Finset.mem_filter.mp he1).2.1
  have h2 : e.1 = b := by simpa using (Finset.mem_filter.mp he2).2.1
  exact hab (h1.symm.trans h2)

lemma pairArcCard_sum_right (H : Finset (V × V)) (A B : Finset V) :
    pairArcCard H A B = ∑ b ∈ B, pairArcCard H A {b} := by
  unfold pairArcCard
  have hbi : H.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B) =
      B.biUnion (fun b => H.filter (fun e => e.1 ∈ A ∧ e.2 ∈ ({b} : Finset V))) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨he, h1, h2⟩; exact ⟨e.2, h2, he, h1, rfl⟩
    · rintro ⟨b, hb, he, h1, rfl⟩; exact ⟨he, h1, hb⟩
  rw [hbi, Finset.card_biUnion]
  intro a _ b _ hab
  rw [Finset.disjoint_left]
  intro e he1 he2
  have h1 : e.2 = a := by simpa using (Finset.mem_filter.mp he1).2.2
  have h2 : e.2 = b := by simpa using (Finset.mem_filter.mp he2).2.2
  exact hab (h1.symm.trans h2)

lemma pairArcCard_mono_right (H : Finset (V × V)) (A : Finset V) {B' B : Finset V} (hB : B' ⊆ B) :
    pairArcCard H A B' ≤ pairArcCard H A B :=
  Finset.card_le_card (fun _ ha => by
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.1, hB ha.2.2⟩)

lemma pairArcCard_mono_left (H : Finset (V × V)) {A' A : Finset V} (hA : A' ⊆ A) (B : Finset V) :
    pairArcCard H A' B ≤ pairArcCard H A B :=
  Finset.card_le_card (fun _ ha => by
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, hA ha.2.1, ha.2.2⟩)

lemma pairArcCard_singleton_right_diff (H : Finset (V × V)) (a : V) {B' B : Finset V}
    (hB : B' ⊆ B) :
    pairArcCard H {a} B ≤ pairArcCard H {a} B' + (B \ B').card := by
  have hsub : H.filter (fun e => e.1 ∈ ({a} : Finset V) ∧ e.2 ∈ B) ⊆
      H.filter (fun e => e.1 ∈ ({a} : Finset V) ∧ e.2 ∈ B') ∪
      H.filter (fun e => e.1 ∈ ({a} : Finset V) ∧ e.2 ∈ B \ B') := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_union] at he ⊢
    by_cases hmem : e.2 ∈ B'
    · exact Or.inl ⟨he.1, he.2.1, hmem⟩
    · exact Or.inr ⟨he.1, he.2.1, Finset.mem_sdiff.mpr ⟨he.2.2, hmem⟩⟩
  calc
    pairArcCard H {a} B
        ≤ (H.filter (fun e => e.1 ∈ ({a} : Finset V) ∧ e.2 ∈ B') ∪
            H.filter (fun e => e.1 ∈ ({a} : Finset V) ∧ e.2 ∈ B \ B')).card :=
          Finset.card_le_card hsub
    _ ≤ pairArcCard H {a} B' + pairArcCard H {a} (B \ B') := Finset.card_union_le _ _
    _ ≤ pairArcCard H {a} B' + (B \ B').card := by
          gcongr; exact pairArcCard_le_right H a (B \ B')

lemma pairArcCard_singleton_left_diff (H : Finset (V × V)) {A' A : Finset V} (hA : A' ⊆ A) (b : V) :
    pairArcCard H A {b} ≤ pairArcCard H A' {b} + (A \ A').card := by
  have hsub : H.filter (fun e => e.1 ∈ A ∧ e.2 ∈ ({b} : Finset V)) ⊆
      H.filter (fun e => e.1 ∈ A' ∧ e.2 ∈ ({b} : Finset V)) ∪
      H.filter (fun e => e.1 ∈ A \ A' ∧ e.2 ∈ ({b} : Finset V)) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_union] at he ⊢
    by_cases hmem : e.1 ∈ A'
    · exact Or.inl ⟨he.1, hmem, he.2.2⟩
    · exact Or.inr ⟨he.1, Finset.mem_sdiff.mpr ⟨he.2.1, hmem⟩, he.2.2⟩
  calc
    pairArcCard H A {b}
        ≤ (H.filter (fun e => e.1 ∈ A' ∧ e.2 ∈ ({b} : Finset V)) ∪
            H.filter (fun e => e.1 ∈ A \ A' ∧ e.2 ∈ ({b} : Finset V))).card :=
          Finset.card_le_card hsub
    _ ≤ pairArcCard H A' {b} + pairArcCard H (A \ A') {b} := Finset.card_union_le _ _
    _ ≤ pairArcCard H A' {b} + (A \ A').card := by
          gcongr; exact pairArcCard_le_left H (A \ A') b

lemma pairArcCard_union_right (H : Finset (V × V)) (A : Finset V) {B0 B1 : Finset V}
    (hdisj : Disjoint B0 B1) :
    pairArcCard H A (B0 ∪ B1) = pairArcCard H A B0 + pairArcCard H A B1 := by
  unfold pairArcCard
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  · rw [Finset.disjoint_left]
    intro e h0 h1
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h0).2.2 (Finset.mem_filter.mp h1).2.2

lemma pairArcCard_union_left (H : Finset (V × V)) {A0 A1 : Finset V}
    (hdisj : Disjoint A0 A1) (B : Finset V) :
    pairArcCard H (A0 ∪ A1) B = pairArcCard H A0 B + pairArcCard H A1 B := by
  unfold pairArcCard
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  · rw [Finset.disjoint_left]
    intro e h0 h1
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h0).2.1 (Finset.mem_filter.mp h1).2.1

lemma isEpsDRegular_mono {ε₁ ε₂ d : ℝ} {H : Finset (V × V)} {A B : Finset V}
    (hle : ε₁ ≤ ε₂) (h : IsEpsDRegular ε₁ d H A B) : IsEpsDRegular ε₂ d H A B := by
  refine ⟨fun X Y hX hY hXc hYc => ?_, le_trans h.2 hle⟩
  have h1 : ε₁ * (A.card : ℝ) ≤ (X.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) hXc
  have h2 : ε₁ * (B.card : ℝ) ≤ (Y.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) hYc
  exact le_trans (h.1 X Y hX hY h1 h2) hle

lemma isSuperregular_mono {ε₁ ε₂ d : ℝ} {H : Finset (V × V)} {A B : Finset V}
    (hle : ε₁ ≤ ε₂) (h : IsSuperregular ε₁ d H A B) : IsSuperregular ε₂ d H A B :=
  ⟨isEpsDRegular_mono hle h.1,
    fun a ha => le_trans (h.2.1 a ha) (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)),
    fun b hb => le_trans (h.2.2 b hb) (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))⟩

end BasicHelpers

section BadVertexCount

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma card_bad_out_hi_lt {ε d : ℝ} {H : Finset (V × V)} {A B : Finset V}
    (hreg : IsEpsDRegular ε d H A B) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hA : 0 < A.card) (hB : 0 < B.card) :
    ((A.filter (fun a => (d + 2 * ε) * (B.card : ℝ) < (pairArcCard H {a} B : ℝ))).card : ℝ) <
      ε * (A.card : ℝ) := by
  set X := A.filter (fun a => (d + 2 * ε) * (B.card : ℝ) < (pairArcCard H {a} B : ℝ))
  by_contra hge
  push_neg at hge
  have hXpos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (by positivity) hge
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by positivity
  have hXne : X.Nonempty := Finset.card_pos.mp (by exact_mod_cast hXpos)
  have hdiff : |pairDensity H A B - pairDensity H X B| ≤ ε :=
    hreg.1 X B (Finset.filter_subset _ _) Finset.Subset.rfl hge (by nlinarith)
  have hdens_le : pairDensity H X B ≤ d + 2 * ε := by
    have h1 := (abs_sub_le_iff.mp hdiff).2
    have h2 := (abs_sub_le_iff.mp hreg.2).1
    linarith
  have hsum_gt : (X.card : ℝ) * ((d + 2 * ε) * (B.card : ℝ)) < (pairArcCard H X B : ℝ) := by
    rw [pairArcCard_sum_left, Nat.cast_sum]
    calc
      (X.card : ℝ) * ((d + 2 * ε) * (B.card : ℝ))
          = ∑ _a ∈ X, ((d + 2 * ε) * (B.card : ℝ)) := by simp
      _ < ∑ a ∈ X, (pairArcCard H {a} B : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hXne (fun a ha => (Finset.mem_filter.mp ha).2)
  have hdens_gt : d + 2 * ε < pairDensity H X B := by
    unfold pairDensity
    rw [lt_div_iff₀ (mul_pos hXpos hBpos)]
    linarith
  linarith

private lemma card_bad_out_lo_lt {ε d : ℝ} {H : Finset (V × V)} {A B : Finset V}
    (hreg : IsEpsDRegular ε d H A B) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hA : 0 < A.card) (hB : 0 < B.card) :
    ((A.filter (fun a => (pairArcCard H {a} B : ℝ) < (d - 2 * ε) * (B.card : ℝ))).card : ℝ) <
      ε * (A.card : ℝ) := by
  set X := A.filter (fun a => (pairArcCard H {a} B : ℝ) < (d - 2 * ε) * (B.card : ℝ))
  by_contra hge
  push_neg at hge
  have hXpos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (by positivity) hge
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by positivity
  have hXne : X.Nonempty := Finset.card_pos.mp (by exact_mod_cast hXpos)
  have hdiff : |pairDensity H A B - pairDensity H X B| ≤ ε :=
    hreg.1 X B (Finset.filter_subset _ _) Finset.Subset.rfl hge (by nlinarith)
  have hdens_ge : d - 2 * ε ≤ pairDensity H X B := by
    have h1 := (abs_sub_le_iff.mp hdiff).1
    have h2 := (abs_sub_le_iff.mp hreg.2).2
    linarith
  have hsum_lt : (pairArcCard H X B : ℝ) < (X.card : ℝ) * ((d - 2 * ε) * (B.card : ℝ)) := by
    rw [pairArcCard_sum_left, Nat.cast_sum]
    calc
      ∑ a ∈ X, (pairArcCard H {a} B : ℝ)
          < ∑ _a ∈ X, ((d - 2 * ε) * (B.card : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hXne (fun a ha => (Finset.mem_filter.mp ha).2)
      _ = (X.card : ℝ) * ((d - 2 * ε) * (B.card : ℝ)) := by simp
  have hdens_lt : pairDensity H X B < d - 2 * ε := by
    unfold pairDensity
    rw [div_lt_iff₀ (mul_pos hXpos hBpos)]
    linarith
  linarith

lemma card_bad_out_lt {ε d : ℝ} {H : Finset (V × V)} {A B : Finset V}
    (hreg : IsEpsDRegular ε d H A B) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hA : 0 < A.card) (hB : 0 < B.card) :
    ((A.filter (fun a => 2 * ε * (B.card : ℝ) <
        |(pairArcCard H {a} B : ℝ) - d * (B.card : ℝ)|)).card : ℝ) <
      2 * ε * (A.card : ℝ) := by
  have hsub : A.filter (fun a => 2 * ε * (B.card : ℝ) <
        |(pairArcCard H {a} B : ℝ) - d * (B.card : ℝ)|) ⊆
      A.filter (fun a => (d + 2 * ε) * (B.card : ℝ) < (pairArcCard H {a} B : ℝ)) ∪
      A.filter (fun a => (pairArcCard H {a} B : ℝ) < (d - 2 * ε) * (B.card : ℝ)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_union] at ha ⊢
    rcases lt_abs.mp ha.2 with h1 | h2
    · exact Or.inl ⟨ha.1, by linarith⟩
    · exact Or.inr ⟨ha.1, by linarith⟩
  have hle : ((A.filter (fun a => 2 * ε * (B.card : ℝ) <
        |(pairArcCard H {a} B : ℝ) - d * (B.card : ℝ)|)).card : ℝ) ≤
      ((A.filter (fun a => (d + 2 * ε) * (B.card : ℝ) < (pairArcCard H {a} B : ℝ))).card : ℝ) +
      ((A.filter (fun a => (pairArcCard H {a} B : ℝ) < (d - 2 * ε) * (B.card : ℝ))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith [card_bad_out_hi_lt hreg hε0 hε1 hA hB, card_bad_out_lo_lt hreg hε0 hε1 hA hB]

private lemma card_bad_in_hi_lt {ε d : ℝ} {H : Finset (V × V)} {A B : Finset V}
    (hreg : IsEpsDRegular ε d H A B) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hA : 0 < A.card) (hB : 0 < B.card) :
    ((B.filter (fun b => (d + 2 * ε) * (A.card : ℝ) < (pairArcCard H A {b} : ℝ))).card : ℝ) <
      ε * (B.card : ℝ) := by
  set Y := B.filter (fun b => (d + 2 * ε) * (A.card : ℝ) < (pairArcCard H A {b} : ℝ))
  by_contra hge
  push_neg at hge
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (by positivity) hge
  have hApos : (0 : ℝ) < (A.card : ℝ) := by positivity
  have hYne : Y.Nonempty := Finset.card_pos.mp (by exact_mod_cast hYpos)
  have hdiff : |pairDensity H A B - pairDensity H A Y| ≤ ε :=
    hreg.1 A Y Finset.Subset.rfl (Finset.filter_subset _ _) (by nlinarith) hge
  have hdens_le : pairDensity H A Y ≤ d + 2 * ε := by
    have h1 := (abs_sub_le_iff.mp hdiff).2
    have h2 := (abs_sub_le_iff.mp hreg.2).1
    linarith
  have hsum_gt : (Y.card : ℝ) * ((d + 2 * ε) * (A.card : ℝ)) < (pairArcCard H A Y : ℝ) := by
    rw [pairArcCard_sum_right, Nat.cast_sum]
    calc
      (Y.card : ℝ) * ((d + 2 * ε) * (A.card : ℝ))
          = ∑ _b ∈ Y, ((d + 2 * ε) * (A.card : ℝ)) := by simp
      _ < ∑ b ∈ Y, (pairArcCard H A {b} : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hYne (fun b hb => (Finset.mem_filter.mp hb).2)
  have hdens_gt : d + 2 * ε < pairDensity H A Y := by
    unfold pairDensity
    rw [lt_div_iff₀ (mul_pos hApos hYpos)]
    linarith
  linarith

private lemma card_bad_in_lo_lt {ε d : ℝ} {H : Finset (V × V)} {A B : Finset V}
    (hreg : IsEpsDRegular ε d H A B) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hA : 0 < A.card) (hB : 0 < B.card) :
    ((B.filter (fun b => (pairArcCard H A {b} : ℝ) < (d - 2 * ε) * (A.card : ℝ))).card : ℝ) <
      ε * (B.card : ℝ) := by
  set Y := B.filter (fun b => (pairArcCard H A {b} : ℝ) < (d - 2 * ε) * (A.card : ℝ))
  by_contra hge
  push_neg at hge
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (by positivity) hge
  have hApos : (0 : ℝ) < (A.card : ℝ) := by positivity
  have hYne : Y.Nonempty := Finset.card_pos.mp (by exact_mod_cast hYpos)
  have hdiff : |pairDensity H A B - pairDensity H A Y| ≤ ε :=
    hreg.1 A Y Finset.Subset.rfl (Finset.filter_subset _ _) (by nlinarith) hge
  have hdens_ge : d - 2 * ε ≤ pairDensity H A Y := by
    have h1 := (abs_sub_le_iff.mp hdiff).1
    have h2 := (abs_sub_le_iff.mp hreg.2).2
    linarith
  have hsum_lt : (pairArcCard H A Y : ℝ) < (Y.card : ℝ) * ((d - 2 * ε) * (A.card : ℝ)) := by
    rw [pairArcCard_sum_right, Nat.cast_sum]
    calc
      ∑ b ∈ Y, (pairArcCard H A {b} : ℝ)
          < ∑ _b ∈ Y, ((d - 2 * ε) * (A.card : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hYne (fun b hb => (Finset.mem_filter.mp hb).2)
      _ = (Y.card : ℝ) * ((d - 2 * ε) * (A.card : ℝ)) := by simp
  have hdens_lt : pairDensity H A Y < d - 2 * ε := by
    unfold pairDensity
    rw [div_lt_iff₀ (mul_pos hApos hYpos)]
    linarith
  linarith

lemma card_bad_in_lt {ε d : ℝ} {H : Finset (V × V)} {A B : Finset V}
    (hreg : IsEpsDRegular ε d H A B) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hA : 0 < A.card) (hB : 0 < B.card) :
    ((B.filter (fun b => 2 * ε * (A.card : ℝ) <
        |(pairArcCard H A {b} : ℝ) - d * (A.card : ℝ)|)).card : ℝ) <
      2 * ε * (B.card : ℝ) := by
  have hsub : B.filter (fun b => 2 * ε * (A.card : ℝ) <
        |(pairArcCard H A {b} : ℝ) - d * (A.card : ℝ)|) ⊆
      B.filter (fun b => (d + 2 * ε) * (A.card : ℝ) < (pairArcCard H A {b} : ℝ)) ∪
      B.filter (fun b => (pairArcCard H A {b} : ℝ) < (d - 2 * ε) * (A.card : ℝ)) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_union] at hb ⊢
    rcases lt_abs.mp hb.2 with h1 | h2
    · exact Or.inl ⟨hb.1, by linarith⟩
    · exact Or.inr ⟨hb.1, by linarith⟩
  have hle : ((B.filter (fun b => 2 * ε * (A.card : ℝ) <
        |(pairArcCard H A {b} : ℝ) - d * (A.card : ℝ)|)).card : ℝ) ≤
      ((B.filter (fun b => (d + 2 * ε) * (A.card : ℝ) < (pairArcCard H A {b} : ℝ))).card : ℝ) +
      ((B.filter (fun b => (pairArcCard H A {b} : ℝ) < (d - 2 * ε) * (A.card : ℝ))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith [card_bad_in_hi_lt hreg hε0 hε1 hA hB, card_bad_in_lo_lt hreg hε0 hε1 hA hB]

end BadVertexCount

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.PairAux
