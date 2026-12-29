import Mathlib
import ErdosFaberLovasz.Specs.DiregularityAux

/-!
# Standard Diregularity Lemma (Alon–Shapira)

This module proves `ErdosFaberLovasz.Specs.DiregularityAux.StandardDiregularityStatement`
via the standard directed energy-increment argument.
-/

namespace ErdosFaberLovasz.Impl.Thm39MergeT46.L33Std.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.DiregularityAux

section DensityAndEnergy

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma pairArcCard_le_mul (D : Finset (V × V)) (A B : Finset V) :
    pairArcCard D A B ≤ A.card * B.card := by
  unfold pairArcCard
  have hsub : D.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B) ⊆ A ×ˢ B := by
    intro a ha
    rw [Finset.mem_filter] at ha
    exact Finset.mem_product.mpr ha.2
  exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_product])

private lemma pairDensity_nonneg (D : Finset (V × V)) (A B : Finset V) :
    0 ≤ pairDensity D A B := by
  unfold pairDensity
  positivity

private lemma pairDensity_le_one (D : Finset (V × V)) (A B : Finset V) :
    pairDensity D A B ≤ 1 := by
  unfold pairDensity
  by_cases h0 : (A.card : ℝ) * (B.card : ℝ) = 0
  · rw [h0, div_zero]; norm_num
  · have hpos : 0 < (A.card : ℝ) * (B.card : ℝ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [div_le_one hpos]
    exact_mod_cast pairArcCard_le_mul D A B

private lemma mul_pairDensity_eq (D : Finset (V × V)) (A B : Finset V) :
    ((A.card : ℝ) * (B.card : ℝ)) * pairDensity D A B = (pairArcCard D A B : ℝ) := by
  unfold pairDensity
  by_cases h0 : (A.card : ℝ) * (B.card : ℝ) = 0
  · rw [h0, zero_mul]
    have hcard0 : A.card * B.card = 0 := by exact_mod_cast h0
    have hle := pairArcCard_le_mul D A B
    have hzero : pairArcCard D A B = 0 := Nat.eq_zero_of_le_zero (by omega)
    simp [hzero]
  · exact mul_div_cancel₀ _ h0

private def fiberPart {α : Type} [DecidableEq α] (A : Finset V) (f : V → α) (a : α) : Finset V :=
  A.filter (fun v => f v = a)

private lemma sum_card_fiberPart {α : Type} [Fintype α] [DecidableEq α]
    (A : Finset V) (f : V → α) :
    ∑ a : α, (fiberPart A f a).card = A.card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := A) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simpa [fiberPart] using h.symm

private lemma sum_pairArcCard_fiberPart {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (D : Finset (V × V)) (A B : Finset V)
    (f : V → α) (g : V → β) :
    ∑ a : α, ∑ b : β, pairArcCard D (fiberPart A f a) (fiberPart B g b) = pairArcCard D A B := by
  classical
  unfold pairArcCard
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun p : V × V => (f p.1, g p.2))
    (s := D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ B))
    (t := (Finset.univ : Finset (α × β)))
    (fun _ _ => Finset.mem_univ _)
  rw [h, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  congr 1
  ext p
  simp only [fiberPart, Finset.mem_filter, Prod.mk.injEq]
  tauto

/-- Variance identity for the directed density on a product of two fiber partitions. -/
private lemma energy_variance {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (D : Finset (V × V)) (A B : Finset V)
    (hA : 0 < A.card) (hB : 0 < B.card) (f : V → α) (g : V → β) :
    pairDensity D A B ^ 2 +
      ∑ a : α, ∑ b : β,
        (((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ) /
          ((A.card : ℝ) * (B.card : ℝ))) *
          (pairDensity D (fiberPart A f a) (fiberPart B g b) - pairDensity D A B) ^ 2 =
    ∑ a : α, ∑ b : β,
      (((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ) /
        ((A.card : ℝ) * (B.card : ℝ))) *
        pairDensity D (fiberPart A f a) (fiberPart B g b) ^ 2 := by
  have hAB_pos : 0 < (A.card : ℝ) * (B.card : ℝ) := by positivity
  have hAB_ne : (A.card : ℝ) * (B.card : ℝ) ≠ 0 := ne_of_gt hAB_pos
  have hw_sum : ∑ a : α, ∑ b : β,
      ((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ) /
        ((A.card : ℝ) * (B.card : ℝ)) = 1 := by
    have h1 : ∑ a : α, ∑ b : β,
        ((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ) =
        (A.card : ℝ) * (B.card : ℝ) := by
      have ha : (∑ a : α, ((fiberPart A f a).card : ℝ)) = (A.card : ℝ) := by
        exact_mod_cast sum_card_fiberPart A f
      have hb : (∑ b : β, ((fiberPart B g b).card : ℝ)) = (B.card : ℝ) := by
        exact_mod_cast sum_card_fiberPart B g
      calc ∑ a : α, ∑ b : β, ((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ)
          = ∑ a : α, ((fiberPart A f a).card : ℝ) * ∑ b : β, ((fiberPart B g b).card : ℝ) := by
            apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
        _ = (∑ a : α, ((fiberPart A f a).card : ℝ)) * (B.card : ℝ) := by
            rw [hb, ← Finset.sum_mul]
        _ = (A.card : ℝ) * (B.card : ℝ) := by rw [ha]
    calc ∑ a : α, ∑ b : β,
          ((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ) /
            ((A.card : ℝ) * (B.card : ℝ))
        = (∑ a : α, ∑ b : β, ((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ)) /
            ((A.card : ℝ) * (B.card : ℝ)) := by
          simp_rw [← Finset.sum_div]
      _ = 1 := by rw [h1, div_self hAB_ne]
  have hd_sum : ∑ a : α, ∑ b : β,
      (((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ) /
        ((A.card : ℝ) * (B.card : ℝ))) *
        pairDensity D (fiberPart A f a) (fiberPart B g b) =
      pairDensity D A B := by
    have h1 : ∀ a b,
        (((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ) /
          ((A.card : ℝ) * (B.card : ℝ))) *
          pairDensity D (fiberPart A f a) (fiberPart B g b) =
        (pairArcCard D (fiberPart A f a) (fiberPart B g b) : ℝ) /
          ((A.card : ℝ) * (B.card : ℝ)) := by
      intro a b
      rw [div_mul_eq_mul_div, mul_pairDensity_eq]
    simp_rw [h1, ← Finset.sum_div]
    have hs : (∑ a : α, ∑ b : β, (pairArcCard D (fiberPart A f a) (fiberPart B g b) : ℝ)) =
        (pairArcCard D A B : ℝ) := by
      exact_mod_cast sum_pairArcCard_fiberPart D A B f g
    rw [hs]; rfl
  have hexp : ∀ a b,
      (((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ) /
        ((A.card : ℝ) * (B.card : ℝ))) *
        (pairDensity D (fiberPart A f a) (fiberPart B g b) - pairDensity D A B) ^ 2 =
      (((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ) /
        ((A.card : ℝ) * (B.card : ℝ))) *
        pairDensity D (fiberPart A f a) (fiberPart B g b) ^ 2 -
      2 * pairDensity D A B *
        ((((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ) /
          ((A.card : ℝ) * (B.card : ℝ))) *
          pairDensity D (fiberPart A f a) (fiberPart B g b)) +
      pairDensity D A B ^ 2 *
        (((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ) /
          ((A.card : ℝ) * (B.card : ℝ))) := by
    intro a b; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hd_sum, hw_sum]
  ring

/-- Monotonicity of weighted energy under partitioning a pair `(A, B)`. -/
private lemma energy_le_fiberPart {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (D : Finset (V × V)) (A B : Finset V)
    (f : V → α) (g : V → β) :
    ((A.card : ℝ) * (B.card : ℝ)) * pairDensity D A B ^ 2 ≤
    ∑ a : α, ∑ b : β,
      ((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ) *
        pairDensity D (fiberPart A f a) (fiberPart B g b) ^ 2 := by
  by_cases hA : A.card = 0
  · simp [hA]
    apply Finset.sum_nonneg; intro a _
    apply Finset.sum_nonneg; intro b _; positivity
  · by_cases hB : B.card = 0
    · simp [hB]
      apply Finset.sum_nonneg; intro a _
      apply Finset.sum_nonneg; intro b _; positivity
    · have hApos : 0 < A.card := Nat.pos_of_ne_zero hA
      have hBpos : 0 < B.card := Nat.pos_of_ne_zero hB
      have hABpos : 0 < (A.card : ℝ) * (B.card : ℝ) := by positivity
      have hvar := energy_variance D A B hApos hBpos f g
      have hnn : 0 ≤ ∑ a : α, ∑ b : β,
          (((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ) /
            ((A.card : ℝ) * (B.card : ℝ))) *
            (pairDensity D (fiberPart A f a) (fiberPart B g b) - pairDensity D A B) ^ 2 := by
        apply Finset.sum_nonneg; intro a _
        apply Finset.sum_nonneg; intro b _; positivity
      have hle : pairDensity D A B ^ 2 ≤
          ∑ a : α, ∑ b : β,
            (((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ) /
              ((A.card : ℝ) * (B.card : ℝ))) *
              pairDensity D (fiberPart A f a) (fiberPart B g b) ^ 2 := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hABpos)
      rw [Finset.mul_sum] at hmul
      refine le_trans hmul (le_of_eq ?_)
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      have hne : (A.card : ℝ) * (B.card : ℝ) ≠ 0 := ne_of_gt hABpos
      field_simp [hne]

/-- Monotonicity of weighted energy under refining fiber partitions. -/
private lemma energy_refinement_mono {α α' β β' : Type}
    [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']
    (D : Finset (V × V)) (A B : Finset V)
    (f : V → α) (f' : V → α') (πA : α' → α) (hπA : ∀ v ∈ A, f v = πA (f' v))
    (g : V → β) (g' : V → β') (πB : β' → β) (hπB : ∀ v ∈ B, g v = πB (g' v)) :
    ∑ a : α, ∑ b : β,
      ((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ) *
        pairDensity D (fiberPart A f a) (fiberPart B g b) ^ 2 ≤
    ∑ a' : α', ∑ b' : β',
      ((fiberPart A f' a').card : ℝ) * ((fiberPart B g' b').card : ℝ) *
        pairDensity D (fiberPart A f' a') (fiberPart B g' b') ^ 2 := by
  have hstep : ∀ a : α, ∀ b : β,
      ((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ) *
        pairDensity D (fiberPart A f a) (fiberPart B g b) ^ 2 ≤
      ∑ a' : α', ∑ b' : β',
        if πA a' = a ∧ πB b' = b then
          ((fiberPart A f' a').card : ℝ) * ((fiberPart B g' b').card : ℝ) *
            pairDensity D (fiberPart A f' a') (fiberPart B g' b') ^ 2
        else 0 := by
    intro a b
    refine le_trans (energy_le_fiberPart D (fiberPart A f a) (fiberPart B g b) f' g') (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    by_cases hcond : πA a' = a ∧ πB b' = b
    · rw [if_pos hcond]
      have hfa : fiberPart (fiberPart A f a) f' a' = fiberPart A f' a' := by
        ext v
        simp only [fiberPart, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hvA, _⟩, hv'⟩; exact ⟨hvA, hv'⟩
        · rintro ⟨hvA, hv'⟩
          refine ⟨⟨hvA, ?_⟩, hv'⟩
          rw [hπA v hvA, hv', hcond.1]
      have hgb : fiberPart (fiberPart B g b) g' b' = fiberPart B g' b' := by
        ext v
        simp only [fiberPart, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hvB, _⟩, hv'⟩; exact ⟨hvB, hv'⟩
        · rintro ⟨hvB, hv'⟩
          refine ⟨⟨hvB, ?_⟩, hv'⟩
          rw [hπB v hvB, hv', hcond.2]
      rw [hfa, hgb]
    · rw [if_neg hcond]
      rcases not_and_or.mp hcond with hneA | hneB
      · have hemp : fiberPart (fiberPart A f a) f' a' = ∅ := by
          ext v; simp only [fiberPart, Finset.mem_filter, Finset.not_mem_empty, iff_false]
          rintro ⟨⟨hvA, hva⟩, hv'⟩
          have := hπA v hvA
          rw [hv', hva] at this
          exact hneA this.symm
        simp [hemp]
      · have hemp : fiberPart (fiberPart B g b) g' b' = ∅ := by
          ext v; simp only [fiberPart, Finset.mem_filter, Finset.not_mem_empty, iff_false]
          rintro ⟨⟨hvB, hvb⟩, hv'⟩
          have := hπB v hvB
          rw [hv', hvb] at this
          exact hneB this.symm
        simp [hemp]
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hstep a b))
  refine le_trans hsum (le_of_eq ?_)
  trans (∑ a' : α', ∑ b' : β', ∑ a : α, ∑ b : β,
    if πA a' = a ∧ πB b' = b then
      ((fiberPart A f' a').card : ℝ) * ((fiberPart B g' b').card : ℝ) *
        pairDensity D (fiberPart A f' a') (fiberPart B g' b') ^ 2
    else 0)
  · conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
      arg 2; ext a'
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a' _
    rw [Finset.sum_comm]
  · apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    have h1 : (∑ a : α, ∑ b : β,
        if πA a' = a ∧ πB b' = b then
          ((fiberPart A f' a').card : ℝ) * ((fiberPart B g' b').card : ℝ) *
            pairDensity D (fiberPart A f' a') (fiberPart B g' b') ^ 2
        else 0) =
      (∑ a : α, if πA a' = a then
        (∑ b : β, if πB b' = b then
          ((fiberPart A f' a').card : ℝ) * ((fiberPart B g' b').card : ℝ) *
            pairDensity D (fiberPart A f' a') (fiberPart B g' b') ^ 2
        else 0) else 0) := by
      apply Finset.sum_congr rfl; intro a _
      by_cases ha : πA a' = a
      · simp [ha]
      · simp [ha]
    rw [h1]
    simp

/-- An `ε`-irregular pair `(A, B)` with witness `(X, Y)` gains at least `ε^4` in
weighted energy under any refinement of `{X, A \ X}` and `{Y, B \ Y}`. -/
private lemma energy_irregular_gain {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ε : ℝ) (hε : 0 < ε) (D : Finset (V × V))
    (A B X Y : Finset V) (hA : 0 < A.card) (hB : 0 < B.card)
    (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hXc : ε * (A.card : ℝ) ≤ (X.card : ℝ)) (hYc : ε * (B.card : ℝ) ≤ (Y.card : ℝ))
    (hdiff : ε < |pairDensity D A B - pairDensity D X Y|)
    (f : V → α) (πA : α → Bool) (hπA : ∀ v ∈ A, decide (v ∈ X) = πA (f v))
    (g : V → β) (πB : β → Bool) (hπB : ∀ v ∈ B, decide (v ∈ Y) = πB (g v)) :
    ((A.card : ℝ) * (B.card : ℝ)) * (pairDensity D A B ^ 2 + ε ^ 4) ≤
    ∑ a : α, ∑ b : β,
      ((fiberPart A f a).card : ℝ) * ((fiberPart B g b).card : ℝ) *
        pairDensity D (fiberPart A f a) (fiberPart B g b) ^ 2 := by
  have hABpos : 0 < (A.card : ℝ) * (B.card : ℝ) := by positivity
  have hABne : (A.card : ℝ) * (B.card : ℝ) ≠ 0 := ne_of_gt hABpos
  let f0 : V → Bool := fun v => decide (v ∈ X)
  let g0 : V → Bool := fun v => decide (v ∈ Y)
  have hfX : fiberPart A f0 true = X := by
    ext v; simp only [fiberPart, f0, Finset.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hXA h, h⟩⟩
  have hgY : fiberPart B g0 true = Y := by
    ext v; simp only [fiberPart, g0, Finset.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hYB h, h⟩⟩
  have hvar := energy_variance D A B hA hB f0 g0
  have hterm_ge : ε ^ 4 ≤
      ∑ a : Bool, ∑ b : Bool,
        (((fiberPart A f0 a).card : ℝ) * ((fiberPart B g0 b).card : ℝ) /
          ((A.card : ℝ) * (B.card : ℝ))) *
          (pairDensity D (fiberPart A f0 a) (fiberPart B g0 b) - pairDensity D A B) ^ 2 := by
    have hsingle : (((fiberPart A f0 true).card : ℝ) * ((fiberPart B g0 true).card : ℝ) /
        ((A.card : ℝ) * (B.card : ℝ))) *
        (pairDensity D (fiberPart A f0 true) (fiberPart B g0 true) - pairDensity D A B) ^ 2 ≤
        ∑ a : Bool, ∑ b : Bool,
          (((fiberPart A f0 a).card : ℝ) * ((fiberPart B g0 b).card : ℝ) /
            ((A.card : ℝ) * (B.card : ℝ))) *
            (pairDensity D (fiberPart A f0 a) (fiberPart B g0 b) - pairDensity D A B) ^ 2 := by
      have hnn : ∀ a b : Bool,
          0 ≤ (((fiberPart A f0 a).card : ℝ) * ((fiberPart B g0 b).card : ℝ) /
            ((A.card : ℝ) * (B.card : ℝ))) *
            (pairDensity D (fiberPart A f0 a) (fiberPart B g0 b) - pairDensity D A B) ^ 2 :=
        fun a b => by positivity
      simp only [Fintype.sum_bool]
      linarith only [hnn true false, hnn false true, hnn false false]
    refine le_trans ?_ hsingle
    rw [hfX, hgY]
    have hwt : ε ^ 2 ≤ ((X.card : ℝ) * (Y.card : ℝ)) / ((A.card : ℝ) * (B.card : ℝ)) := by
      rw [le_div_iff₀ hABpos]
      have hmul : (ε * (A.card : ℝ)) * (ε * (B.card : ℝ)) ≤ (X.card : ℝ) * (Y.card : ℝ) :=
        mul_le_mul hXc hYc (by positivity) (by positivity)
      linarith
    have hsq : ε ^ 2 ≤ (pairDensity D X Y - pairDensity D A B) ^ 2 := by
      have habs : |pairDensity D X Y - pairDensity D A B| =
          |pairDensity D A B - pairDensity D X Y| := abs_sub_comm _ _
      rw [← sq_abs (pairDensity D X Y - pairDensity D A B), habs]
      exact pow_le_pow_left₀ (le_of_lt hε) (le_of_lt hdiff) 2
    calc ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
      _ ≤ (((X.card : ℝ) * (Y.card : ℝ)) / ((A.card : ℝ) * (B.card : ℝ))) *
            (pairDensity D X Y - pairDensity D A B) ^ 2 :=
          mul_le_mul hwt hsq (by positivity) (by positivity)
  have hbase : ((A.card : ℝ) * (B.card : ℝ)) * (pairDensity D A B ^ 2 + ε ^ 4) ≤
      ∑ a : Bool, ∑ b : Bool,
        ((fiberPart A f0 a).card : ℝ) * ((fiberPart B g0 b).card : ℝ) *
          pairDensity D (fiberPart A f0 a) (fiberPart B g0 b) ^ 2 := by
    have hle : pairDensity D A B ^ 2 + ε ^ 4 ≤
        ∑ a : Bool, ∑ b : Bool,
          (((fiberPart A f0 a).card : ℝ) * ((fiberPart B g0 b).card : ℝ) /
            ((A.card : ℝ) * (B.card : ℝ))) *
            pairDensity D (fiberPart A f0 a) (fiberPart B g0 b) ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hABpos)
    rw [Finset.mul_sum] at hmul
    refine le_trans hmul (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    field_simp [hABne]
  exact le_trans hbase (energy_refinement_mono D A B f0 f πA hπA g0 g πB hπB)

/-- Directed index (energy) of an `EqualPartition`. -/
private noncomputable def partEnergy (D : Finset (V × V)) {L m : ℕ}
    (P : EqualPartition V L m) : ℝ :=
  (∑ i : Fin L, ∑ j : Fin L, pairDensity D (P.cl i) (P.cl j) ^ 2) / ((L : ℝ) ^ 2)

private lemma partEnergy_nonneg (D : Finset (V × V)) {L m : ℕ} (P : EqualPartition V L m) :
    0 ≤ partEnergy D P := by
  unfold partEnergy
  apply div_nonneg
  · apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _; positivity
  · positivity

private lemma partEnergy_le_one (D : Finset (V × V)) {L m : ℕ}
    (P : EqualPartition V L m) (hL : 0 < L) :
    partEnergy D P ≤ 1 := by
  unfold partEnergy
  have hLpos : 0 < (L : ℝ) ^ 2 := by positivity
  rw [div_le_one hLpos]
  calc ∑ i : Fin L, ∑ j : Fin L, pairDensity D (P.cl i) (P.cl j) ^ 2
      ≤ ∑ _i : Fin L, ∑ _j : Fin L, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        have h0 := pairDensity_nonneg D (P.cl i) (P.cl j)
        have h1 := pairDensity_le_one D (P.cl i) (P.cl j)
        nlinarith
    _ = (L : ℝ) ^ 2 := by simp [sq]

end DensityAndEnergy

section InitialPartition

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma equalPartition_exc_card_add {L m : ℕ} (P : EqualPartition V L m) :
    P.exc.card + L * m = Fintype.card V := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := P.color) (s := Finset.univ)
    (t := (Finset.univ : Finset (Option (Fin L)))) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.sum_option] at h
  have hnone : Finset.univ.filter (fun v : V => P.color v = none) = P.exc := rfl
  have hsome : ∑ i : Fin L, (Finset.univ.filter (fun v : V => P.color v = some i)).card = L * m := by
    simp [P.hcard]
  rw [hnone, hsome] at h
  exact h.symm

/-- Initial equal partition of `V` into `L` clusters of size `n / L` and an
exceptional set of size `n % L`. -/
private noncomputable def initialPartition {n : ℕ} (hcard : Fintype.card V = n)
    (L : ℕ) (hL : 0 < L) : EqualPartition V L (n / L) := by
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let m := n / L
  refine
    { color := fun v =>
        if h : (e v).1 < L * m then
          if hm : 0 < m then
            some ⟨(e v).1 / m, (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using h)⟩
          else none
        else none
      hcard := ?_ }
  intro i
  by_cases hm : 0 < m
  · have hbij : (Finset.univ.filter (fun v : V =>
        (if h : (e v).1 < L * m then
          if hm' : 0 < m then
            some ⟨(e v).1 / m, (Nat.div_lt_iff_lt_mul hm').mpr (by simpa [mul_comm] using h)⟩
          else none
        else none) = some i)).card = (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij
        (fun v hv => ⟨(e v).1 % m, Nat.mod_lt _ hm⟩)
        (fun _ _ => Finset.mem_univ _)
        ?_ ?_
      · intro v1 hv1 v2 hv2 heq
        rw [Finset.mem_filter] at hv1 hv2
        have h1 := hv1.2; have h2 := hv2.2
        simp only [dif_pos hm] at h1 h2
        split_ifs at h1 with hlt1
        simp only [Option.some.injEq, Fin.ext_iff] at h1
        split_ifs at h2 with hlt2
        simp only [Option.some.injEq, Fin.ext_iff] at h2
        have hmod : (e v1).1 % m = (e v2).1 % m := congrArg Fin.val heq
        have hdiv : (e v1).1 / m = (e v2).1 / m := by rw [h1, h2]
        have hval : (e v1).1 = (e v2).1 := by
          rw [← Nat.div_add_mod (e v1).1 m, ← Nat.div_add_mod (e v2).1 m, hdiv, hmod]
        exact e.injective (Fin.ext hval)
      · intro r _
        have hlt_Lm : i.1 * m + r.1 < L * m := by
          have hi : i.1 + 1 ≤ L := i.2
          have hmul : (i.1 + 1) * m ≤ L * m := Nat.mul_le_mul_right m hi
          linarith [r.2]
        have hLm_le_n : L * m ≤ n := Nat.mul_div_le n L
        have hlt_n : i.1 * m + r.1 < n := lt_of_lt_of_le hlt_Lm hLm_le_n
        refine ⟨e.symm ⟨i.1 * m + r.1, hlt_n⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [Equiv.apply_symm_apply, dif_pos hlt_Lm, dif_pos hm, Option.some.injEq,
            Fin.ext_iff]
          rw [mul_comm i.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero]
        · ext
          simp only [Equiv.apply_symm_apply]
          rw [mul_comm i.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
    simpa using hbij
  · dsimp only [m] at hm ⊢
    have hm0 : n / L = 0 := Nat.eq_zero_of_not_pos hm
    simp [hm, hm0]

end InitialPartition

section RefinementStep

variable {V : Type} [Fintype V] [DecidableEq V]

private abbrev AtomIdx (L : ℕ) := (Fin L → Bool) × (Fin L → Bool)

private lemma card_atomIdx (L : ℕ) : Fintype.card (AtomIdx L) = 4 ^ L := by
  simp only [AtomIdx, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← mul_pow]
  norm_num

set_option maxHeartbeats 800000 in
/-- One energy-increment + equitabilisation step for the standard diregularity lemma. -/
private lemma energy_increment_step
    (ε : ℝ) (hε : 0 < ε)
    (D : Finset (V × V))
    {L m : ℕ} (hL : 0 < L) (P : EqualPartition V L m)
    (t : ℕ) (ht : 2 ≤ t) (hm_ge : t ^ 2 * 4 ^ L ≤ m)
    (hirr : ε * (L : ℝ) ^ 2 < (irregularPairCount ε D P : ℝ)) :
    let s := (t - 1) * 4 ^ L
    let m' := m / (t * 4 ^ L)
    ∃ P' : EqualPartition V (L * s) m',
      (P'.exc.card : ℝ) ≤ (P.exc.card : ℝ) + (2 / (t : ℝ)) * (Fintype.card V : ℝ) ∧
      partEnergy D P + ε ^ 5 - 4 / (t : ℝ) < partEnergy D P' := by
  classical
  intro s m'
  have h4pos : 0 < 4 ^ L := by positivity
  have htpos : 0 < t := by omega
  have htfpos : 0 < t * 4 ^ L := Nat.mul_pos htpos h4pos
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_ge
  have hm'_ge_t : t ≤ m' := by
    rw [Nat.le_div_iff_mul_le htfpos]
    calc t * (t * 4 ^ L) = t ^ 2 * 4 ^ L := by ring
      _ ≤ m := hm_ge
  have hm'_pos : 0 < m' := lt_of_lt_of_le htpos hm'_ge_t
  have hs_pos : 0 < s := Nat.mul_pos (by omega) h4pos
  -- Step 1: Choose witnesses `(wX i j, wY i j)` for each irregular off-diagonal pair `(i, j)`.
  have hwit : ∀ i j : Fin L,
      ∃ X Y : Finset V,
        (i ≠ j ∧ ¬ IsEpsRegular ε D (P.cl i) (P.cl j)) →
          X ⊆ P.cl i ∧ Y ⊆ P.cl j ∧
          ε * ((P.cl i).card : ℝ) ≤ (X.card : ℝ) ∧
          ε * ((P.cl j).card : ℝ) ≤ (Y.card : ℝ) ∧
          ε < |pairDensity D (P.cl i) (P.cl j) - pairDensity D X Y| := by
    intro i j
    by_cases h : i ≠ j ∧ ¬ IsEpsRegular ε D (P.cl i) (P.cl j)
    · have hnot := h.2
      unfold IsEpsRegular at hnot
      push_neg at hnot
      rcases hnot with ⟨X, Y, hX, hY, hXc, hYc, hdiff⟩
      exact ⟨X, Y, fun _ => ⟨hX, hY, hXc, hYc, hdiff⟩⟩
    · exact ⟨∅, ∅, fun hc => absurd hc h⟩
  choose wX wY hwXY using hwit
  -- Step 2: Atom partition of each cluster `P.cl i`.
  let atomMap : Fin L → V → AtomIdx L :=
    fun i v => (fun j => decide (v ∈ wX i j), fun j => decide (v ∈ wY j i))
  let A : Fin L → AtomIdx L → Finset V := fun i a => fiberPart (P.cl i) (atomMap i) a
  let q : Fin L → AtomIdx L → ℕ := fun i a => (A i a).card / m'
  let S : Fin L → ℕ := fun i => ∑ a : AtomIdx L, q i a
  have hs_le_S : ∀ i : Fin L, s ≤ S i := by
    intro i
    have hsumA : ∑ a : AtomIdx L, (A i a).card = m := by
      rw [sum_card_fiberPart]; exact P.hcard i
    have hle : ∑ a : AtomIdx L, (A i a).card ≤ ∑ a : AtomIdx L, (q i a * m' + m') := by
      apply Finset.sum_le_sum; intro a _
      have hdiv := Nat.div_add_mod (A i a).card m'
      have hmod := Nat.mod_lt (A i a).card hm'_pos
      have : q i a * m' = m' * ((A i a).card / m') := mul_comm _ _
      omega
    rw [hsumA, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      card_atomIdx, smul_eq_mul] at hle
    have htm' : t * 4 ^ L * m' ≤ m := Nat.mul_div_le m (t * 4 ^ L)
    have hcomb : t * 4 ^ L * m' ≤ (S i + 4 ^ L) * m' := by
      calc t * 4 ^ L * m' ≤ m := htm'
        _ ≤ S i * m' + 4 ^ L * m' := hle
        _ = (S i + 4 ^ L) * m' := by ring
    have hcancel : t * 4 ^ L ≤ S i + 4 ^ L := Nat.le_of_mul_le_mul_right hcomb hm'_pos
    have hsub : (t - 1) * 4 ^ L + 4 ^ L = t * 4 ^ L := by
      have : t = (t - 1) + 1 := by omega
      conv_rhs => rw [this]
      ring
    dsimp only [s]
    omega
  -- Step 3: Enumerate full blocks of size `m'` inside each cluster `P.cl i`.
  obtain ⟨eA⟩ : Nonempty (∀ i a, {v // v ∈ A i a} ≃ Fin (A i a).card) :=
    ⟨fun i a => (A i a).equivFin⟩
  obtain ⟨eBlk⟩ : Nonempty (∀ i, (Σ a : AtomIdx L, Fin (q i a)) ≃ Fin (S i)) :=
    ⟨fun i => Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, S])⟩
  -- Helper: classify a vertex `v ∈ P.cl i` into a kept block `r : Fin s` or discarded (`none`).
  let blkOf : ∀ i : Fin L, ∀ v : V, v ∈ P.cl i → Option (Fin s) := fun i v hv =>
    let a := atomMap i v
    have hva : v ∈ A i a := Finset.mem_filter.mpr ⟨hv, rfl⟩
    let idx := (eA i a ⟨v, hva⟩).1
    if hq : idx / m' < q i a then
      let b := eBlk i ⟨a, ⟨idx / m', hq⟩⟩
      if hb : b.1 < s then some ⟨b.1, hb⟩ else none
    else none
  -- Construct `P' : EqualPartition V (L * s) m'`
  let color' : V → Option (Fin (L * s)) := fun v =>
    match hcol : P.color v with
    | none => none
    | some i =>
      have hv : v ∈ P.cl i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩
      match blkOf i v hv with
      | none => none
      | some r => some (finProdFinEquiv (i, r))
  have hcl'_eq : ∀ (i : Fin L) (r : Fin s),
      Finset.univ.filter (fun v => color' v = some (finProdFinEquiv (i, r))) =
      (A i (eBlk i |>.symm ⟨r.1, lt_of_lt_of_le r.2 (hs_le_S i)⟩).1).filter (fun v =>
        ∃ hva : v ∈ A i (eBlk i |>.symm ⟨r.1, lt_of_lt_of_le r.2 (hs_le_S i)⟩).1,
          (eA i _ ⟨v, hva⟩).1 / m' = (eBlk i |>.symm ⟨r.1, lt_of_lt_of_le r.2 (hs_le_S i)⟩).2.1) := by
    intro i r
    have hblk_r : eBlk i ((eBlk i).symm ⟨r.1, lt_of_lt_of_le r.2 (hs_le_S i)⟩) =
        ⟨r.1, lt_of_lt_of_le r.2 (hs_le_S i)⟩ := (eBlk i).apply_symm_apply _
    generalize hp0 : (eBlk i).symm ⟨r.1, lt_of_lt_of_le r.2 (hs_le_S i)⟩ = p0 at hblk_r ⊢
    rcases p0 with ⟨a0, j0⟩
    dsimp only at hblk_r ⊢
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hcol'
      dsimp only [color'] at hcol'
      split at hcol'
      · exact Option.noConfusion hcol'
      · rename_i i' hcv
        have hv' : v ∈ P.cl i' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩
        split at hcol'
        · exact Option.noConfusion hcol'
        · rename_i r' hbo
          simp only [Option.some.injEq] at hcol'
          have hir := finProdFinEquiv.injective hcol'
          have hi : i' = i := congrArg Prod.fst hir
          have hr : r' = r := congrArg Prod.snd hir
          subst hi; subst hr
          dsimp only [blkOf] at hbo
          split_ifs at hbo with hq hb <;> try exact Option.noConfusion hbo
          simp only [Option.some.injEq, Fin.ext_iff] at hbo
          have hbeq : eBlk i' ⟨atomMap i' v, ⟨(eA i' (atomMap i' v) ⟨v, _⟩).1 / m', hq⟩⟩ =
              eBlk i' ⟨a0, j0⟩ := by
            rw [hblk_r]; exact Fin.ext hbo
          have hsig := (eBlk i').injective hbeq
          have ha_eq : atomMap i' v = a0 := congrArg Sigma.fst hsig
          have hva0 : v ∈ A i' a0 := Finset.mem_filter.mpr ⟨hv', ha_eq⟩
          refine ⟨hva0, hva0, ?_⟩
          cases ha_eq
          have hj_eq : (⟨(eA i' (atomMap i' v) ⟨v, hva0⟩).1 / m', hq⟩ : Fin (q i' (atomMap i' v))) =
              j0 := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
          exact congrArg Fin.val hj_eq
    · rintro ⟨hva0, _, hdiv⟩
      have hv : v ∈ P.cl i := (Finset.mem_filter.mp hva0).1
      have ha_eq : atomMap i v = a0 := (Finset.mem_filter.mp hva0).2
      have hcv : P.color v = some i := (Finset.mem_filter.mp hv).2
      have hbo : blkOf i v hv = some r := by
        dsimp only [blkOf]
        have hq : (eA i (atomMap i v) ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩).1 / m' < q i (atomMap i v) := by
          cases ha_eq
          rw [hdiv]; exact j0.2
        rw [dif_pos hq]
        have heq_b : eBlk i ⟨atomMap i v, ⟨(eA i (atomMap i v) ⟨v, _⟩).1 / m', hq⟩⟩ =
            ⟨r.1, lt_of_lt_of_le r.2 (hs_le_S i)⟩ := by
          rw [← hblk_r]; congr 1
          cases ha_eq
          congr 1; exact Fin.ext hdiv
        rw [heq_b, dif_pos r.2]
      dsimp only [color']
      split
      · rename_i hnone; rw [hcv] at hnone; exact Option.noConfusion hnone
      · rename_i i' hsome
        have hi : i' = i := Option.some.inj (hcv.symm.trans hsome).symm
        subst hi
        rw [hbo]
  have hP'_card : ∀ k : Fin (L * s),
      (Finset.univ.filter (fun v => color' v = some k)).card = m' := by
    intro k
    obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [hcl'_eq i r]
    let a0 := ((eBlk i).symm ⟨r.1, lt_of_lt_of_le r.2 (hs_le_S i)⟩).1
    let j0 := ((eBlk i).symm ⟨r.1, lt_of_lt_of_le r.2 (hs_le_S i)⟩).2
    have hbij : ((A i a0).filter (fun v =>
        ∃ hva : v ∈ A i a0, (eA i a0 ⟨v, hva⟩).1 / m' = j0.1)).card =
        (Finset.univ : Finset (Fin m')).card := by
      refine Finset.card_bij
        (fun v hv => ⟨(eA i a0 ⟨v, (Finset.mem_filter.mp hv).1⟩).1 % m', Nat.mod_lt _ hm'_pos⟩)
        (fun _ _ => Finset.mem_univ _)
        ?_ ?_
      · intro v1 hv1 v2 hv2 heq
        rcases Finset.mem_filter.mp hv1 with ⟨hva1, _, hd1⟩
        rcases Finset.mem_filter.mp hv2 with ⟨hva2, _, hd2⟩
        have hmod : (eA i a0 ⟨v1, hva1⟩).1 % m' = (eA i a0 ⟨v2, hva2⟩).1 % m' :=
          congrArg Fin.val heq
        have hd : (eA i a0 ⟨v1, hva1⟩).1 / m' = (eA i a0 ⟨v2, hva2⟩).1 / m' := by rw [hd1, hd2]
        have hval : (eA i a0 ⟨v1, hva1⟩).1 = (eA i a0 ⟨v2, hva2⟩).1 := by
          rw [← Nat.div_add_mod (eA i a0 ⟨v1, hva1⟩).1 m',
            ← Nat.div_add_mod (eA i a0 ⟨v2, hva2⟩).1 m', hd, hmod]
        have hsub : (⟨v1, hva1⟩ : {v // v ∈ A i a0}) = ⟨v2, hva2⟩ :=
          (eA i a0).injective (Fin.ext hval)
        exact congrArg Subtype.val hsub
      · intro u _
        have hlt : j0.1 * m' + u.1 < (A i a0).card := by
          have hj : j0.1 + 1 ≤ q i a0 := j0.2
          have hmul : (j0.1 + 1) * m' ≤ q i a0 * m' := Nat.mul_le_mul_right m' hj
          have hqm : q i a0 * m' ≤ (A i a0).card := by
            rw [mul_comm]; exact Nat.mul_div_le (A i a0).card m'
          linarith only [u.2, hmul, hqm]
        let v := ((eA i a0).symm ⟨j0.1 * m' + u.1, hlt⟩).1
        have hva : v ∈ A i a0 := ((eA i a0).symm ⟨j0.1 * m' + u.1, hlt⟩).2
        refine ⟨v, Finset.mem_filter.mpr ⟨hva, hva, ?_⟩, ?_⟩
        · have hev : eA i a0 ⟨v, hva⟩ = ⟨j0.1 * m' + u.1, hlt⟩ := (eA i a0).apply_symm_apply _
          rw [hev]; dsimp only
          rw [mul_comm j0.1 m', Nat.mul_add_div hm'_pos, Nat.div_eq_of_lt u.2, add_zero]
        · ext
          dsimp only
          have hev : eA i a0 ⟨v, hva⟩ = ⟨j0.1 * m' + u.1, hlt⟩ := (eA i a0).apply_symm_apply _
          rw [hev]; dsimp only
          rw [mul_comm j0.1 m', Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
    simpa using hbij
  let P' : EqualPartition V (L * s) m' := { color := color', hcard := hP'_card }
  have hPcl : ∀ i : Fin L, (P.cl i).card = m := fun i => P.hcard i
  have hP'cl : ∀ k : Fin (L * s), (P'.cl k).card = m' := fun k => P'.hcard k
  have hsm'_lb : (1 - 2 / (t : ℝ)) * (m : ℝ) ≤ (s : ℝ) * (m' : ℝ) := by
    have hm'_gt : (m : ℝ) / ((t : ℝ) * (4 ^ L : ℝ)) - 1 < (m' : ℝ) := by
      have hnat : m < (m' + 1) * (t * 4 ^ L) := by
        have h1 := Nat.div_add_mod m (t * 4 ^ L)
        have h2 := Nat.mod_lt m htfpos
        have h3 : (m' + 1) * (t * 4 ^ L) = t * 4 ^ L * (m / (t * 4 ^ L)) + t * 4 ^ L := by
          dsimp only [m']; ring
        omega
      have hcast : (m : ℝ) < ((m' : ℝ) + 1) * ((t : ℝ) * (4 ^ L : ℝ)) := by exact_mod_cast hnat
      have htf_r : 0 < (t : ℝ) * (4 ^ L : ℝ) := by positivity
      rw [sub_lt_iff_lt_add, div_lt_iff₀ htf_r]
      exact hcast
    have hs_eq : (s : ℝ) = ((t : ℝ) - 1) * (4 ^ L : ℝ) := by
      have hsub_t : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
      dsimp only [s]
      rw [Nat.cast_mul, hsub_t, Nat.cast_pow]; norm_num
    have htm_bound : (t : ℝ) * (4 ^ L : ℝ) ≤ (m : ℝ) / (t : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (t : ℝ))]
      have hcast : (t : ℝ) ^ 2 * (4 ^ L : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      linarith only [hcast]
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hm'_gt) (by positivity : (0 : ℝ) ≤ (s : ℝ))
    have h1 : (s : ℝ) * ((m : ℝ) / ((t : ℝ) * (4 ^ L : ℝ)) - 1) =
        (1 - 1 / (t : ℝ)) * (m : ℝ) - ((t : ℝ) - 1) * (4 ^ L : ℝ) := by
      rw [hs_eq]
      have htne : (t : ℝ) ≠ 0 := by positivity
      have h4ne : (4 : ℝ) ^ L ≠ 0 := by positivity
      field_simp [htne, h4ne]; ring
    have h2 : ((t : ℝ) - 1) * (4 ^ L : ℝ) ≤ (m : ℝ) / (t : ℝ) := by
      have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ L := by positivity
      nlinarith only [htm_bound, h4nn]
    have h3 : (1 - 2 / (t : ℝ)) * (m : ℝ) = (1 - 1 / (t : ℝ)) * (m : ℝ) - (m : ℝ) / (t : ℝ) := by
      ring
    linarith only [hmul, h1, h2, h3]
  refine ⟨P', ?_, ?_⟩
  -- Step 4: Bound on `P'.exc.card`.
  · have htotP := equalPartition_exc_card_add P
    have htotP' := equalPartition_exc_card_add P'
    have hLm_le_V : (L : ℝ) * (m : ℝ) ≤ (Fintype.card V : ℝ) := by
      have : L * m ≤ Fintype.card V := by omega
      exact_mod_cast this
    have hex_diff : (P'.exc.card : ℝ) - (P.exc.card : ℝ) =
        (L : ℝ) * ((m : ℝ) - (s : ℝ) * (m' : ℝ)) := by
      have h1 : (P.exc.card : ℝ) + (L : ℝ) * (m : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast htotP
      have h2 : (P'.exc.card : ℝ) + ((L : ℝ) * (s : ℝ)) * (m' : ℝ) = (Fintype.card V : ℝ) := by
        have : P'.exc.card + L * s * m' = Fintype.card V := htotP'
        exact_mod_cast this
      linarith only [h1, h2]
    have hLnn : (0 : ℝ) ≤ (L : ℝ) := by positivity
    have htnn : (0 : ℝ) ≤ 2 / (t : ℝ) := by positivity
    nlinarith only [hex_diff, hsm'_lb, hLm_le_V, hLnn, htnn]
  -- Step 5: Energy increment bound `partEnergy D P + ε^5 - 4 / t < partEnergy D P'`.
  · -- Define the refinement map `g i : V → Fin s ⊕ AtomIdx L` on `P.cl i`.
    let g : Fin L → V → Fin s ⊕ AtomIdx L := fun i v =>
      if hv : v ∈ P.cl i then
        match blkOf i v hv with
        | some r => Sum.inl r
        | none => Sum.inr (atomMap i v)
      else Sum.inr (atomMap i v)
    let π : Fin L → (Fin s ⊕ AtomIdx L) → AtomIdx L := fun i x =>
      match x with
      | Sum.inl r => ((eBlk i).symm ⟨r.1, lt_of_lt_of_le r.2 (hs_le_S i)⟩).1
      | Sum.inr a => a
    have hπ_ref : ∀ i : Fin L, ∀ v ∈ P.cl i, atomMap i v = π i (g i v) := by
      intro i v hv
      simp only [g, dif_pos hv]
      cases hbo : blkOf i v hv with
      | none => rfl
      | some r =>
        dsimp only [π]
        dsimp only [blkOf] at hbo
        split_ifs at hbo with hq hb <;> try exact Option.noConfusion hbo
        simp only [Option.some.injEq, Fin.ext_iff] at hbo
        have hbeq : eBlk i ⟨atomMap i v, ⟨(eA i (atomMap i v) ⟨v, _⟩).1 / m', hq⟩⟩ =
            ⟨r.1, lt_of_lt_of_le r.2 (hs_le_S i)⟩ := Fin.ext hbo
        have hsym := congrArg (eBlk i).symm hbeq
        rw [Equiv.symm_apply_apply] at hsym
        exact congrArg Sigma.fst hsym
    have hfiber_inl : ∀ (i : Fin L) (r : Fin s),
        fiberPart (P.cl i) (g i) (Sum.inl r) = P'.cl (finProdFinEquiv (i, r)) := by
      intro i r
      ext v
      simp only [fiberPart, EqualPartition.cl, P', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hv, hgv⟩
        have hv_cl : v ∈ P.cl i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        simp only [g, dif_pos hv_cl] at hgv
        cases hbo : blkOf i v hv_cl with
        | none => simp [hbo] at hgv
        | some r' =>
          simp only [hbo, Sum.inl.injEq] at hgv
          subst hgv
          dsimp only [color']
          split
          · rename_i hnone; rw [hv] at hnone; exact Option.noConfusion hnone
          · rename_i i' hsome
            have hi : i' = i := Option.some.inj (hv.symm.trans hsome).symm
            subst hi
            rw [hbo]
      · intro hcol'
        dsimp only [color'] at hcol'
        split at hcol'
        · exact Option.noConfusion hcol'
        · rename_i i' hcv
          have hv' : v ∈ P.cl i' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩
          split at hcol'
          · exact Option.noConfusion hcol'
          · rename_i r' hbo
            simp only [Option.some.injEq] at hcol'
            have hir := finProdFinEquiv.injective hcol'
            have hi : i' = i := congrArg Prod.fst hir
            have hr : r' = r := congrArg Prod.snd hir
            subst hi; subst hr
            refine ⟨hcv, ?_⟩
            simp only [g, dif_pos hv', hbo]
    -- Per-pair lower bound in terms of `g i` and `g j`.
    have hsm'_le_m : s * m' ≤ m := by
      have h1 : s * m' ≤ t * 4 ^ L * m' := Nat.mul_le_mul_right m' (Nat.mul_le_mul_right _ (by omega))
      exact le_trans h1 (Nat.mul_div_le m (t * 4 ^ L))
    have hsm'_lb_r : (1 - 2 / (t : ℝ)) * (m : ℝ) ≤ (s : ℝ) * (m' : ℝ) := hsm'_lb
    have hloss_pair : ∀ i j : Fin L,
        (∑ x : Fin s ⊕ AtomIdx L, ∑ y : Fin s ⊕ AtomIdx L,
          ((fiberPart (P.cl i) (g i) x).card : ℝ) * ((fiberPart (P.cl j) (g j) y).card : ℝ) *
            pairDensity D (fiberPart (P.cl i) (g i) x) (fiberPart (P.cl j) (g j) y) ^ 2) /
          ((m : ℝ) ^ 2) ≤
        (∑ r : Fin s, ∑ r' : Fin s,
          pairDensity D (P'.cl (finProdFinEquiv (i, r))) (P'.cl (finProdFinEquiv (j, r'))) ^ 2) /
          ((s : ℝ) ^ 2) + 4 / (t : ℝ) := by
      intro i j
      have hm2_pos : 0 < (m : ℝ) ^ 2 := by positivity
      have hs2_pos : 0 < (s : ℝ) ^ 2 := by positivity
      -- Split the `Sum` over `Fin s ⊕ AtomIdx L` into kept (`inl × inl`) and discarded parts.
      rw [Fintype.sum_sum_type]
      simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
      have hkept : (∑ r : Fin s, ∑ r' : Fin s,
          ((fiberPart (P.cl i) (g i) (Sum.inl r)).card : ℝ) *
            ((fiberPart (P.cl j) (g j) (Sum.inl r')).card : ℝ) *
            pairDensity D (fiberPart (P.cl i) (g i) (Sum.inl r))
              (fiberPart (P.cl j) (g j) (Sum.inl r')) ^ 2) / ((m : ℝ) ^ 2) ≤
          (∑ r : Fin s, ∑ r' : Fin s,
            pairDensity D (P'.cl (finProdFinEquiv (i, r)))
              (P'.cl (finProdFinEquiv (j, r'))) ^ 2) / ((s : ℝ) ^ 2) := by
        have hrew : ∀ r r' : Fin s,
            ((fiberPart (P.cl i) (g i) (Sum.inl r)).card : ℝ) *
              ((fiberPart (P.cl j) (g j) (Sum.inl r')).card : ℝ) *
              pairDensity D (fiberPart (P.cl i) (g i) (Sum.inl r))
                (fiberPart (P.cl j) (g j) (Sum.inl r')) ^ 2 =
            ((m' : ℝ) ^ 2) *
              pairDensity D (P'.cl (finProdFinEquiv (i, r)))
                (P'.cl (finProdFinEquiv (j, r'))) ^ 2 := by
          intro r r'
          rw [hfiber_inl i r, hfiber_inl j r', hP'cl, hP'cl]
          ring
        simp_rw [hrew, ← Finset.mul_sum]
        have hratio : (m' : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ 1 / (s : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ hm2_pos hs2_pos, one_mul]
          have hcast : (s : ℝ) * (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsm'_le_m
          have hsq : ((s : ℝ) * (m' : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hcast 2
          linarith
        have hsum_nn : 0 ≤ ∑ r : Fin s, ∑ r' : Fin s,
            pairDensity D (P'.cl (finProdFinEquiv (i, r)))
              (P'.cl (finProdFinEquiv (j, r'))) ^ 2 := by
          apply Finset.sum_nonneg; intro r _
          apply Finset.sum_nonneg; intro r' _; positivity
        calc ((m' : ℝ) ^ 2 * ∑ r : Fin s, ∑ r' : Fin s,
              pairDensity D (P'.cl (finProdFinEquiv (i, r)))
                (P'.cl (finProdFinEquiv (j, r'))) ^ 2) / (m : ℝ) ^ 2
            = ((m' : ℝ) ^ 2 / (m : ℝ) ^ 2) * ∑ r : Fin s, ∑ r' : Fin s,
                pairDensity D (P'.cl (finProdFinEquiv (i, r)))
                  (P'.cl (finProdFinEquiv (j, r'))) ^ 2 := by ring
          _ ≤ (1 / (s : ℝ) ^ 2) * ∑ r : Fin s, ∑ r' : Fin s,
                pairDensity D (P'.cl (finProdFinEquiv (i, r)))
                  (P'.cl (finProdFinEquiv (j, r'))) ^ 2 :=
              mul_le_mul_of_nonneg_right hratio hsum_nn
          _ = (∑ r : Fin s, ∑ r' : Fin s,
                pairDensity D (P'.cl (finProdFinEquiv (i, r)))
                  (P'.cl (finProdFinEquiv (j, r'))) ^ 2) / (s : ℝ) ^ 2 := by ring
      -- Bound the three discarded sums using `pairDensity^2 ≤ 1`.
      have hcard_i_inr : ∑ a : AtomIdx L, ((fiberPart (P.cl i) (g i) (Sum.inr a)).card : ℝ) =
          (m : ℝ) - (s : ℝ) * (m' : ℝ) := by
        have htot : (∑ x : Fin s ⊕ AtomIdx L, ((fiberPart (P.cl i) (g i) x).card : ℝ)) = (m : ℝ) := by
          have := sum_card_fiberPart (P.cl i) (g i)
          rw [hPcl i] at this
          exact_mod_cast this
        rw [Fintype.sum_sum_type] at htot
        have hinl : ∑ r : Fin s, ((fiberPart (P.cl i) (g i) (Sum.inl r)).card : ℝ) =
            (s : ℝ) * (m' : ℝ) := by
          have : ∀ r : Fin s, (fiberPart (P.cl i) (g i) (Sum.inl r)).card = m' := by
            intro r; rw [hfiber_inl i r, hP'cl]
          simp [this]
        linarith
      have hcard_j_inr : ∑ b : AtomIdx L, ((fiberPart (P.cl j) (g j) (Sum.inr b)).card : ℝ) =
          (m : ℝ) - (s : ℝ) * (m' : ℝ) := by
        have htot : (∑ y : Fin s ⊕ AtomIdx L, ((fiberPart (P.cl j) (g j) y).card : ℝ)) = (m : ℝ) := by
          have := sum_card_fiberPart (P.cl j) (g j)
          rw [hPcl j] at this
          exact_mod_cast this
        rw [Fintype.sum_sum_type] at htot
        have hinl : ∑ r' : Fin s, ((fiberPart (P.cl j) (g j) (Sum.inl r')).card : ℝ) =
            (s : ℝ) * (m' : ℝ) := by
          have : ∀ r' : Fin s, (fiberPart (P.cl j) (g j) (Sum.inl r')).card = m' := by
            intro r'; rw [hfiber_inl j r', hP'cl]
          simp [this]
        linarith
      have hcard_i_inl : ∑ r : Fin s, ((fiberPart (P.cl i) (g i) (Sum.inl r)).card : ℝ) =
          (s : ℝ) * (m' : ℝ) := by
        have : ∀ r : Fin s, (fiberPart (P.cl i) (g i) (Sum.inl r)).card = m' := by
          intro r; rw [hfiber_inl i r, hP'cl]
        simp [this]
      have hcard_j_inl : ∑ r' : Fin s, ((fiberPart (P.cl j) (g j) (Sum.inl r')).card : ℝ) =
          (s : ℝ) * (m' : ℝ) := by
        have : ∀ r' : Fin s, (fiberPart (P.cl j) (g j) (Sum.inl r')).card = m' := by
          intro r'; rw [hfiber_inl j r', hP'cl]
        simp [this]
      have hle_one_sq : ∀ (X Y : Finset V), pairDensity D X Y ^ 2 ≤ 1 := by
        intro X Y
        have h0 := pairDensity_nonneg D X Y
        have h1 := pairDensity_le_one D X Y
        nlinarith
      have hdisc1 : ∑ r : Fin s, ∑ b : AtomIdx L,
          ((fiberPart (P.cl i) (g i) (Sum.inl r)).card : ℝ) *
            ((fiberPart (P.cl j) (g j) (Sum.inr b)).card : ℝ) *
            pairDensity D (fiberPart (P.cl i) (g i) (Sum.inl r))
              (fiberPart (P.cl j) (g j) (Sum.inr b)) ^ 2 ≤
          ((s : ℝ) * (m' : ℝ)) * ((m : ℝ) - (s : ℝ) * (m' : ℝ)) := by
        calc _ ≤ ∑ r : Fin s, ∑ b : AtomIdx L,
              ((fiberPart (P.cl i) (g i) (Sum.inl r)).card : ℝ) *
                ((fiberPart (P.cl j) (g j) (Sum.inr b)).card : ℝ) := by
              apply Finset.sum_le_sum; intro r _
              apply Finset.sum_le_sum; intro b _
              have := hle_one_sq (fiberPart (P.cl i) (g i) (Sum.inl r))
                (fiberPart (P.cl j) (g j) (Sum.inr b))
              nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (fiberPart (P.cl i) (g i) (Sum.inl r)).card)
                (Nat.cast_nonneg (α := ℝ) (fiberPart (P.cl j) (g j) (Sum.inr b)).card)]
          _ = (∑ r : Fin s, ((fiberPart (P.cl i) (g i) (Sum.inl r)).card : ℝ)) *
              (∑ b : AtomIdx L, ((fiberPart (P.cl j) (g j) (Sum.inr b)).card : ℝ)) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = ((s : ℝ) * (m' : ℝ)) * ((m : ℝ) - (s : ℝ) * (m' : ℝ)) := by
              rw [hcard_i_inl, hcard_j_inr]
      have hdisc2 : ∑ a : AtomIdx L, ∑ r' : Fin s,
          ((fiberPart (P.cl i) (g i) (Sum.inr a)).card : ℝ) *
            ((fiberPart (P.cl j) (g j) (Sum.inl r')).card : ℝ) *
            pairDensity D (fiberPart (P.cl i) (g i) (Sum.inr a))
              (fiberPart (P.cl j) (g j) (Sum.inl r')) ^ 2 ≤
          ((m : ℝ) - (s : ℝ) * (m' : ℝ)) * ((s : ℝ) * (m' : ℝ)) := by
        calc _ ≤ ∑ a : AtomIdx L, ∑ r' : Fin s,
              ((fiberPart (P.cl i) (g i) (Sum.inr a)).card : ℝ) *
                ((fiberPart (P.cl j) (g j) (Sum.inl r')).card : ℝ) := by
              apply Finset.sum_le_sum; intro a _
              apply Finset.sum_le_sum; intro r' _
              have := hle_one_sq (fiberPart (P.cl i) (g i) (Sum.inr a))
                (fiberPart (P.cl j) (g j) (Sum.inl r'))
              nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (fiberPart (P.cl i) (g i) (Sum.inr a)).card)
                (Nat.cast_nonneg (α := ℝ) (fiberPart (P.cl j) (g j) (Sum.inl r')).card)]
          _ = (∑ a : AtomIdx L, ((fiberPart (P.cl i) (g i) (Sum.inr a)).card : ℝ)) *
              (∑ r' : Fin s, ((fiberPart (P.cl j) (g j) (Sum.inl r')).card : ℝ)) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = ((m : ℝ) - (s : ℝ) * (m' : ℝ)) * ((s : ℝ) * (m' : ℝ)) := by
              rw [hcard_i_inr, hcard_j_inl]
      have hdisc3 : ∑ a : AtomIdx L, ∑ b : AtomIdx L,
          ((fiberPart (P.cl i) (g i) (Sum.inr a)).card : ℝ) *
            ((fiberPart (P.cl j) (g j) (Sum.inr b)).card : ℝ) *
            pairDensity D (fiberPart (P.cl i) (g i) (Sum.inr a))
              (fiberPart (P.cl j) (g j) (Sum.inr b)) ^ 2 ≤
          ((m : ℝ) - (s : ℝ) * (m' : ℝ)) * ((m : ℝ) - (s : ℝ) * (m' : ℝ)) := by
        calc _ ≤ ∑ a : AtomIdx L, ∑ b : AtomIdx L,
              ((fiberPart (P.cl i) (g i) (Sum.inr a)).card : ℝ) *
                ((fiberPart (P.cl j) (g j) (Sum.inr b)).card : ℝ) := by
              apply Finset.sum_le_sum; intro a _
              apply Finset.sum_le_sum; intro b _
              have := hle_one_sq (fiberPart (P.cl i) (g i) (Sum.inr a))
                (fiberPart (P.cl j) (g j) (Sum.inr b))
              nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (fiberPart (P.cl i) (g i) (Sum.inr a)).card)
                (Nat.cast_nonneg (α := ℝ) (fiberPart (P.cl j) (g j) (Sum.inr b)).card)]
          _ = (∑ a : AtomIdx L, ((fiberPart (P.cl i) (g i) (Sum.inr a)).card : ℝ)) *
              (∑ b : AtomIdx L, ((fiberPart (P.cl j) (g j) (Sum.inr b)).card : ℝ)) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = ((m : ℝ) - (s : ℝ) * (m' : ℝ)) * ((m : ℝ) - (s : ℝ) * (m' : ℝ)) := by
              rw [hcard_i_inr, hcard_j_inr]
      have hdisc_tot : (((s : ℝ) * (m' : ℝ)) * ((m : ℝ) - (s : ℝ) * (m' : ℝ)) +
          (((m : ℝ) - (s : ℝ) * (m' : ℝ)) * ((s : ℝ) * (m' : ℝ)) +
          ((m : ℝ) - (s : ℝ) * (m' : ℝ)) * ((m : ℝ) - (s : ℝ) * (m' : ℝ)))) / ((m : ℝ) ^ 2) ≤
          4 / (t : ℝ) := by
        rw [div_le_iff₀ hm2_pos]
        have hsm_le : (s : ℝ) * (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsm'_le_m
        have hsm_nn : 0 ≤ (s : ℝ) * (m' : ℝ) := by positivity
        have hm_nn : 0 ≤ (m : ℝ) := by positivity
        have hdiff_le : (m : ℝ) - (s : ℝ) * (m' : ℝ) ≤ (2 / (t : ℝ)) * (m : ℝ) := by linarith
        have hid : ((s : ℝ) * (m' : ℝ)) * ((m : ℝ) - (s : ℝ) * (m' : ℝ)) +
            (((m : ℝ) - (s : ℝ) * (m' : ℝ)) * ((s : ℝ) * (m' : ℝ)) +
            ((m : ℝ) - (s : ℝ) * (m' : ℝ)) * ((m : ℝ) - (s : ℝ) * (m' : ℝ))) =
            ((m : ℝ) - (s : ℝ) * (m' : ℝ)) * ((m : ℝ) + (s : ℝ) * (m' : ℝ)) := by ring
        rw [hid]
        have hsum_le : (m : ℝ) + (s : ℝ) * (m' : ℝ) ≤ 2 * (m : ℝ) := by linarith
        have hmul := mul_le_mul hdiff_le hsum_le (by positivity) (by positivity)
        exact le_trans hmul (le_of_eq (by ring))
      rw [add_div, add_div]
      have hdiv_disc : (∑ r : Fin s, ∑ b : AtomIdx L,
            ((fiberPart (P.cl i) (g i) (Sum.inl r)).card : ℝ) *
              ((fiberPart (P.cl j) (g j) (Sum.inr b)).card : ℝ) *
              pairDensity D (fiberPart (P.cl i) (g i) (Sum.inl r))
                (fiberPart (P.cl j) (g j) (Sum.inr b)) ^ 2) / (m : ℝ) ^ 2 +
          ((∑ a : AtomIdx L, ∑ r' : Fin s,
            ((fiberPart (P.cl i) (g i) (Sum.inr a)).card : ℝ) *
              ((fiberPart (P.cl j) (g j) (Sum.inl r')).card : ℝ) *
              pairDensity D (fiberPart (P.cl i) (g i) (Sum.inr a))
                (fiberPart (P.cl j) (g j) (Sum.inl r')) ^ 2) +
          (∑ a : AtomIdx L, ∑ b : AtomIdx L,
            ((fiberPart (P.cl i) (g i) (Sum.inr a)).card : ℝ) *
              ((fiberPart (P.cl j) (g j) (Sum.inr b)).card : ℝ) *
              pairDensity D (fiberPart (P.cl i) (g i) (Sum.inr a))
                (fiberPart (P.cl j) (g j) (Sum.inr b)) ^ 2)) / (m : ℝ) ^ 2 ≤ 4 / (t : ℝ) := by
        rw [← add_div]
        exact le_trans (div_le_div_of_nonneg_right (by linarith [hdisc1, hdisc2, hdisc3])
          (le_of_lt hm2_pos)) hdisc_tot
      linarith
    -- Now combine per-pair lower bounds from `energy_le_fiberPart` / `energy_irregular_gain`
    -- with `hloss_pair` and average over `(i, j)`.
    have hpair_lb : ∀ i j : Fin L,
        pairDensity D (P.cl i) (P.cl j) ^ 2 +
          (if i ≠ j ∧ ¬ IsEpsRegular ε D (P.cl i) (P.cl j) then ε ^ 4 else 0) ≤
        (∑ r : Fin s, ∑ r' : Fin s,
          pairDensity D (P'.cl (finProdFinEquiv (i, r)))
            (P'.cl (finProdFinEquiv (j, r'))) ^ 2) / ((s : ℝ) ^ 2) + 4 / (t : ℝ) := by
      intro i j
      have hm2_pos : 0 < (m : ℝ) ^ 2 := by positivity
      have hcard_ij : ((P.cl i).card : ℝ) * ((P.cl j).card : ℝ) = (m : ℝ) ^ 2 := by
        rw [hPcl i, hPcl j]; ring
      have hmid : pairDensity D (P.cl i) (P.cl j) ^ 2 +
            (if i ≠ j ∧ ¬ IsEpsRegular ε D (P.cl i) (P.cl j) then ε ^ 4 else 0) ≤
          (∑ x : Fin s ⊕ AtomIdx L, ∑ y : Fin s ⊕ AtomIdx L,
            ((fiberPart (P.cl i) (g i) x).card : ℝ) * ((fiberPart (P.cl j) (g j) y).card : ℝ) *
              pairDensity D (fiberPart (P.cl i) (g i) x) (fiberPart (P.cl j) (g j) y) ^ 2) /
            ((m : ℝ) ^ 2) := by
        rw [le_div_iff₀ hm2_pos, mul_comm, ← hcard_ij]
        by_cases hcond : i ≠ j ∧ ¬ IsEpsRegular ε D (P.cl i) (P.cl j)
        · rw [if_pos hcond]
          rcases hwXY i j hcond with ⟨hX, hY, hXc, hYc, hdiff⟩
          have hAi : 0 < (P.cl i).card := by rw [hPcl i]; exact hm_pos
          have hBj : 0 < (P.cl j).card := by rw [hPcl j]; exact hm_pos
          have h1 := energy_irregular_gain ε hε D (P.cl i) (P.cl j) (wX i j) (wY i j)
            hAi hBj hX hY hXc hYc hdiff
            (atomMap i) (fun a => a.1 j) (fun _ _ => rfl)
            (atomMap j) (fun b => b.2 i) (fun _ _ => rfl)
          exact le_trans h1
            (energy_refinement_mono D (P.cl i) (P.cl j) (atomMap i) (g i) (π i) (hπ_ref i)
              (atomMap j) (g j) (π j) (hπ_ref j))
        · rw [if_neg hcond, add_zero]
          exact energy_le_fiberPart D (P.cl i) (P.cl j) (g i) (g j)
      exact le_trans hmid (hloss_pair i j)
    have hsum_all := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpair_lb i j))
    simp_rw [Finset.sum_add_distrib] at hsum_all
    have hL2_pos : 0 < (L : ℝ) ^ 2 := by positivity
    have hP'_eq : partEnergy D P' =
        (∑ i : Fin L, ∑ j : Fin L,
          (∑ r : Fin s, ∑ r' : Fin s,
            pairDensity D (P'.cl (finProdFinEquiv (i, r)))
              (P'.cl (finProdFinEquiv (j, r'))) ^ 2) / ((s : ℝ) ^ 2)) / ((L : ℝ) ^ 2) := by
      unfold partEnergy
      have h1 : (∑ k : Fin (L * s), ∑ k' : Fin (L * s), pairDensity D (P'.cl k) (P'.cl k') ^ 2) =
          ∑ i : Fin L, ∑ j : Fin L, ∑ r : Fin s, ∑ r' : Fin s,
            pairDensity D (P'.cl (finProdFinEquiv (i, r)))
              (P'.cl (finProdFinEquiv (j, r'))) ^ 2 := by
        rw [← Equiv.sum_comp finProdFinEquiv]
        simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
      rw [h1]
      simp_rw [← Finset.sum_div]
      rw [div_div, ← mul_pow, Nat.cast_mul, mul_comm (L : ℝ) (s : ℝ)]
    have hirr_sum : (∑ i : Fin L, ∑ j : Fin L,
        if i ≠ j ∧ ¬ IsEpsRegular ε D (P.cl i) (P.cl j) then ε ^ 4 else 0) =
        (irregularPairCount ε D P : ℝ) * ε ^ 4 := by
      unfold irregularPairCount
      have h1 : (∑ i : Fin L, ∑ j : Fin L,
          if i ≠ j ∧ ¬ IsEpsRegular ε D (P.cl i) (P.cl j) then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun p : Fin L × Fin L =>
            p.1 ≠ p.2 ∧ ¬ IsEpsRegular ε D (P.cl p.1) (P.cl p.2))).card : ℝ) := by
        rw [← Fintype.sum_prod_type', Finset.sum_boole]
      calc (∑ i : Fin L, ∑ j : Fin L,
              if i ≠ j ∧ ¬ IsEpsRegular ε D (P.cl i) (P.cl j) then ε ^ 4 else 0)
          = (∑ i : Fin L, ∑ j : Fin L,
              (if i ≠ j ∧ ¬ IsEpsRegular ε D (P.cl i) (P.cl j) then (1 : ℝ) else 0) * ε ^ 4) := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            split_ifs <;> ring
        _ = (∑ i : Fin L, ∑ j : Fin L,
              if i ≠ j ∧ ¬ IsEpsRegular ε D (P.cl i) (P.cl j) then (1 : ℝ) else 0) * ε ^ 4 := by
            simp_rw [← Finset.sum_mul]
        _ = _ := by rw [h1]
    have hconst : (∑ _i : Fin L, ∑ _j : Fin L, (4 / (t : ℝ))) = (L : ℝ) ^ 2 * (4 / (t : ℝ)) := by
      simp [sq]; ring
    rw [hirr_sum, hconst] at hsum_all
    have hdiv := div_le_div_of_nonneg_right hsum_all (le_of_lt hL2_pos)
    rw [add_div, add_div, mul_div_cancel_left₀ _ (ne_of_gt hL2_pos)] at hdiv
    rw [← hP'_eq] at hdiv
    have he5 : ε ^ 5 < ((irregularPairCount ε D P : ℝ) * ε ^ 4) / ((L : ℝ) ^ 2) := by
      rw [lt_div_iff₀ hL2_pos]
      have hmul := mul_lt_mul_of_pos_right hirr (by positivity : (0 : ℝ) < ε ^ 4)
      linarith
    unfold partEnergy at *
    linarith

end RefinementStep

section TowerAndMain

/-- Number of clusters after `k` refinement steps starting from `L0` with parameter `t`. -/
private def towerL (t L0 : ℕ) : ℕ → ℕ
  | 0 => L0
  | k + 1 => towerL t L0 k * ((t - 1) * 4 ^ (towerL t L0 k))

private lemma towerL_mono {t L0 : ℕ} (ht : 2 ≤ t) (k : ℕ) :
    towerL t L0 k ≤ towerL t L0 (k + 1) := by
  simp only [towerL]
  have h1 : 1 ≤ (t - 1) * 4 ^ (towerL t L0 k) :=
    Nat.mul_pos (by omega) (by positivity)
  exact Nat.le_mul_of_pos_right _ h1

private lemma towerL_le_of_le {t L0 : ℕ} (ht : 2 ≤ t) {a b : ℕ} (hab : a ≤ b) :
    towerL t L0 a ≤ towerL t L0 b := by
  induction hab with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (towerL_mono ht _)

private lemma towerL_pos {t L0 : ℕ} (ht : 2 ≤ t) (hL0 : 0 < L0) (k : ℕ) :
    0 < towerL t L0 k :=
  lt_of_lt_of_le hL0 (towerL_le_of_le ht (Nat.zero_le k))

/-- Minimum cluster size required at step `k` so that `T - k` further steps can
be carried out with `m_j ≥ t^2 * 4^{L_j}`. -/
private def minClusterSize (t L0 T : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 =>
    let k := T - (r + 1)
    let L := towerL t L0 k
    max (t ^ 2 * 4 ^ L) (t * 4 ^ L * minClusterSize t L0 T r)

/-- **Standard Diregularity Lemma** (Alon–Shapira 2004, Lemma 3.1). -/
theorem standard_diregularity : StandardDiregularityStatement := by
  intro ε hε hε1 M' hM'
  let T : ℕ := Nat.ceil (2 / ε ^ 5) + 1
  let t : ℕ := max 2 (max (Nat.ceil (8 / ε ^ 5)) (Nat.ceil (4 * (T : ℝ) / ε)))
  have ht2 : 2 ≤ t := le_max_left _ _
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht_e5 : 4 / (t : ℝ) ≤ ε ^ 5 / 2 := by
    have h1 : 8 / ε ^ 5 ≤ (t : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right 2 _))
    rw [div_le_iff₀ ht_pos]
    have he5 : (0 : ℝ) < ε ^ 5 := by positivity
    have h2 : 8 ≤ (t : ℝ) * ε ^ 5 := (div_le_iff₀ he5).mp h1
    linarith
  have ht_exc : (T : ℝ) * (2 / (t : ℝ)) ≤ ε / 2 := by
    have h1 : 4 * (T : ℝ) / ε ≤ (t : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right 2 _)))
    have h2 : 4 * (T : ℝ) ≤ (t : ℝ) * ε := (div_le_iff₀ hε).mp h1
    have h3 : (T : ℝ) * 2 ≤ (ε / 2) * (t : ℝ) := by linarith
    calc (T : ℝ) * (2 / (t : ℝ)) = ((T : ℝ) * 2) / (t : ℝ) := by ring
      _ ≤ ((ε / 2) * (t : ℝ)) / (t : ℝ) := div_le_div_of_nonneg_right h3 (le_of_lt ht_pos)
      _ = ε / 2 := mul_div_cancel_right₀ _ (ne_of_gt ht_pos)
  have hT_ge : 1 < (T : ℝ) * (ε ^ 5 / 2) := by
    have h1 : 2 / ε ^ 5 ≤ (Nat.ceil (2 / ε ^ 5) : ℝ) := Nat.le_ceil _
    have hT_eq : (T : ℝ) = (Nat.ceil (2 / ε ^ 5) : ℝ) + 1 := by simp [T]
    have he5 : (0 : ℝ) < ε ^ 5 := by positivity
    have h2 : 2 ≤ (Nat.ceil (2 / ε ^ 5) : ℝ) * ε ^ 5 := (div_le_iff₀ he5).mp h1
    rw [hT_eq]
    nlinarith
  let M := towerL t M' T
  let B0 := minClusterSize t M' T T
  let n0 := max 3 (max (Nat.ceil (2 * (M' : ℝ) / ε)) (M' * B0))
  refine ⟨M, n0, le_max_left _ _, towerL_le_of_le ht2 (Nat.zero_le T), ?_⟩
  intro n hn V _ _ hcard D
  have hM'_pos : 0 < M' := by omega
  -- Inductively build partitions `P_k` for `k ≤ T` until we find an `ε`-regular one.
  have hloop : ∀ k : ℕ, k ≤ T →
      (∃ (L m : ℕ) (P : EqualPartition V L m),
        M' ≤ L ∧ L ≤ M ∧
        (P.exc.card : ℝ) ≤ ε * (n : ℝ) ∧
        (irregularPairCount ε D P : ℝ) ≤ ε * (L : ℝ) ^ 2) ∨
      (∃ (m : ℕ) (P : EqualPartition V (towerL t M' k) m),
        minClusterSize t M' T (T - k) ≤ m ∧
        (P.exc.card : ℝ) ≤ (ε / 2 + (k : ℝ) * (2 / (t : ℝ))) * (n : ℝ) ∧
        (k : ℝ) * (ε ^ 5 / 2) ≤ partEnergy D P) := by
    intro k
    induction k with
    | zero =>
      intro _
      right
      refine ⟨n / M', initialPartition hcard M' hM'_pos, ?_, ?_, ?_⟩
      · simp only [Nat.sub_zero]
        rw [Nat.le_div_iff_mul_le hM'_pos]
        have hle : M' * B0 ≤ n :=
          le_trans (le_trans (le_max_right _ _) (le_max_right 3 _)) hn
        simpa [B0, mul_comm] using hle
      · have htot := equalPartition_exc_card_add (initialPartition hcard M' hM'_pos)
        rw [hcard] at htot
        have hrem : (initialPartition hcard M' hM'_pos).exc.card < M' := by
          have h1 := Nat.div_add_mod n M'
          have h2 := Nat.mod_lt n hM'_pos
          omega
        have h1 : 2 * (M' : ℝ) / ε ≤ (n : ℝ) :=
          le_trans (Nat.le_ceil _) (by
            exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right 3 _)) hn)
        have h2 : (M' : ℝ) ≤ (ε / 2) * (n : ℝ) := by
          have := (div_le_iff₀ hε).mp h1
          linarith
        have hrem_r : ((initialPartition hcard M' hM'_pos).exc.card : ℝ) ≤ (M' : ℝ) := by
          exact_mod_cast le_of_lt hrem
        simp only [Nat.cast_zero, zero_mul, add_zero]
        linarith
      · simp only [Nat.cast_zero, zero_mul]
        exact partEnergy_nonneg D _
    | succ k ih =>
      intro hkT
      have hk_le : k ≤ T := Nat.le_of_succ_le hkT
      rcases ih hk_le with hdone | ⟨m, P, hm_ge, hexc, henergy⟩
      · exact Or.inl hdone
      · by_cases hirr : (irregularPairCount ε D P : ℝ) ≤ ε * (towerL t M' k : ℝ) ^ 2
        · left
          refine ⟨towerL t M' k, m, P,
            towerL_le_of_le ht2 (Nat.zero_le k),
            towerL_le_of_le ht2 hk_le, ?_, hirr⟩
          have hk_le_T : (k : ℝ) ≤ (T : ℝ) := by exact_mod_cast hk_le
          have h2t : (k : ℝ) * (2 / (t : ℝ)) ≤ ε / 2 :=
            le_trans (mul_le_mul_of_nonneg_right hk_le_T (by positivity)) ht_exc
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
          nlinarith
        · right
          push_neg at hirr
          have hr_eq : T - k = (T - (k + 1)) + 1 := by omega
          rw [hr_eq] at hm_ge
          simp only [minClusterSize, ← hr_eq] at hm_ge
          have hkk : T - (T - k) = k := by omega
          rw [hkk] at hm_ge
          have hm_t2 : t ^ 2 * 4 ^ (towerL t M' k) ≤ m := le_trans (le_max_left _ _) hm_ge
          have hm_next : t * 4 ^ (towerL t M' k) * minClusterSize t M' T (T - (k + 1)) ≤ m :=
            le_trans (le_max_right _ _) hm_ge
          obtain ⟨P', hexc', henergy'⟩ :=
            energy_increment_step ε hε D (towerL_pos ht2 hM'_pos k) P t ht2 hm_t2 hirr
          refine ⟨m / (t * 4 ^ (towerL t M' k)), P', ?_, ?_, ?_⟩
          · rw [Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by positivity))]
            simpa [mul_comm] using hm_next
          · rw [hcard] at hexc'
            have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
            rw [hcast]
            linarith
          · have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
            rw [hcast]
            linarith
  rcases hloop T (le_refl T) with hdone | ⟨m, P, _, _, henergy⟩
  · exact hdone
  · exfalso
    have hle1 := partEnergy_le_one D P (towerL_pos ht2 hM'_pos T)
    linarith

end TowerAndMain

end ErdosFaberLovasz.Impl.Thm39MergeT46.L33Std.Main
