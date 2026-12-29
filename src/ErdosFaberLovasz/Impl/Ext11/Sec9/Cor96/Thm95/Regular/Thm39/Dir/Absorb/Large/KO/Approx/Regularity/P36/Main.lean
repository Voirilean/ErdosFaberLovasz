import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.P36

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

section Helpers

variable {V : Type} [DecidableEq V]

private lemma pairArcCard_le_mul (D : Finset (V × V)) (A B : Finset V) :
    pairArcCard D A B ≤ A.card * B.card := by
  unfold pairArcCard
  have hsub : D.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B) ⊆ A ×ˢ B := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact hp.2
  calc
    (D.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B)).card ≤ (A ×ˢ B).card := Finset.card_le_card hsub
    _ = A.card * B.card := Finset.card_product A B

private lemma pairDensity_nonneg (D : Finset (V × V)) (A B : Finset V) :
    0 ≤ pairDensity D A B := by
  unfold pairDensity
  positivity

private lemma pairDensity_le_one (D : Finset (V × V)) (A B : Finset V) :
    pairDensity D A B ≤ 1 := by
  unfold pairDensity
  have hle : (pairArcCard D A B : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
    exact_mod_cast pairArcCard_le_mul D A B
  by_cases h0 : (A.card : ℝ) * (B.card : ℝ) = 0
  · rw [h0, div_zero]
    norm_num
  · have hpos : 0 < (A.card : ℝ) * (B.card : ℝ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    exact (div_le_one hpos).2 hle

private lemma pairArcCard_mono_digraph {D' D : Finset (V × V)} (hsub : D' ⊆ D)
    (A B : Finset V) :
    pairArcCard D' A B ≤ pairArcCard D A B := by
  unfold pairArcCard
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hsub hp.1, hp.2⟩

private lemma pairArcCard_mono_sets (D : Finset (V × V))
    {A' A B' B : Finset V} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    pairArcCard D A' B' ≤ pairArcCard D A B := by
  unfold pairArcCard
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hA hp.2.1, hB hp.2.2⟩

private lemma pairArcCard_singleton_left_le (D : Finset (V × V)) (a : V) (B : Finset V) :
    pairArcCard D {a} B ≤ B.card := by
  simpa using pairArcCard_le_mul D {a} B

private lemma pairArcCard_singleton_right_le (D : Finset (V × V)) (A : Finset V) (b : V) :
    pairArcCard D A {b} ≤ A.card := by
  simpa using pairArcCard_le_mul D A {b}

private lemma pairArcCard_diff_le_left {D' D : Finset (V × V)} (hsub : D' ⊆ D)
    (X Y : Finset V) (bound : ℝ)
    (hdel : ∀ x : V,
      ((D.filter (fun p => (p.1 = x ∨ p.2 = x) ∧ p ∉ D')).card : ℝ) ≤ bound) :
    (pairArcCard D X Y : ℝ) - (pairArcCard D' X Y : ℝ) ≤ (X.card : ℝ) * bound := by
  have hle : pairArcCard D' X Y ≤ pairArcCard D X Y := pairArcCard_mono_digraph hsub X Y
  have hdiff_nat :
      pairArcCard D X Y - pairArcCard D' X Y =
        ((D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)) \
          (D'.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y))).card := by
    unfold pairArcCard
    have hs : D'.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y) ⊆ D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y) := by
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hsub hp.1, hp.2⟩
    exact (Finset.card_sdiff hs).symm
  have hcover :
      (D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)) \ (D'.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)) ⊆
        X.biUnion (fun x => D.filter (fun p => (p.1 = x ∨ p.2 = x) ∧ p ∉ D')) := by
    intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_biUnion] at hp ⊢
    refine ⟨p.1, hp.1.2.1, hp.1.1, Or.inl rfl, ?_⟩
    intro hp'
    exact hp.2 ⟨hp', hp.1.2⟩
  have hcard_le :
      ((D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)) \
          (D'.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y))).card ≤
        ∑ x ∈ X, (D.filter (fun p => (p.1 = x ∨ p.2 = x) ∧ p ∉ D')).card :=
    le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
  have hreal :
      (pairArcCard D X Y : ℝ) - (pairArcCard D' X Y : ℝ) =
        ((pairArcCard D X Y - pairArcCard D' X Y : ℕ) : ℝ) := by
    exact (Nat.cast_sub hle).symm
  rw [hreal, hdiff_nat]
  calc
    (((D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)) \
        (D'.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y))).card : ℝ)
      ≤ ((∑ x ∈ X, (D.filter (fun p => (p.1 = x ∨ p.2 = x) ∧ p ∉ D')).card : ℕ) : ℝ) := by
        exact_mod_cast hcard_le
    _ = ∑ x ∈ X, ((D.filter (fun p => (p.1 = x ∨ p.2 = x) ∧ p ∉ D')).card : ℝ) := by
        push_cast; rfl
    _ ≤ ∑ _x ∈ X, bound := Finset.sum_le_sum (fun x _ => hdel x)
    _ = (X.card : ℝ) * bound := by simp

private lemma pairDensity_diff_bounds {D' D : Finset (V × V)} (hsub : D' ⊆ D)
    (X Y : Finset V) (hX : 0 < X.card) (hY : 0 < Y.card) (bound : ℝ)
    (hdel : ∀ x : V,
      ((D.filter (fun p => (p.1 = x ∨ p.2 = x) ∧ p ∉ D')).card : ℝ) ≤ bound) :
    0 ≤ pairDensity D X Y - pairDensity D' X Y ∧
      pairDensity D X Y - pairDensity D' X Y ≤ bound / (Y.card : ℝ) := by
  have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.2 hX
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.2 hY
  have hXYpos : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) := mul_pos hXpos hYpos
  unfold pairDensity
  rw [← sub_div]
  constructor
  · apply div_nonneg _ hXYpos.le
    have hle : (pairArcCard D' X Y : ℝ) ≤ (pairArcCard D X Y : ℝ) := by
      exact_mod_cast pairArcCard_mono_digraph hsub X Y
    linarith
  · have hnum := pairArcCard_diff_le_left hsub X Y bound hdel
    calc
      ((pairArcCard D X Y : ℝ) - (pairArcCard D' X Y : ℝ)) / ((X.card : ℝ) * (Y.card : ℝ))
        ≤ ((X.card : ℝ) * bound) / ((X.card : ℝ) * (Y.card : ℝ)) :=
          div_le_div_of_nonneg_right hnum hXYpos.le
      _ = bound / (Y.card : ℝ) := by
          field_simp [hXpos.ne', hYpos.ne']
          ring

private lemma pairArcCard_singleton_left_diff {D' D : Finset (V × V)} (hsub : D' ⊆ D)
    {B' B : Finset V} (hB : B' ⊆ B) (a : V) (bound1 bound2 : ℝ)
    (hBdel : ((B \ B').card : ℝ) ≤ bound1)
    (hDdel : ((D.filter (fun p => (p.1 = a ∨ p.2 = a) ∧ p ∉ D')).card : ℝ) ≤ bound2) :
    0 ≤ (pairArcCard D {a} B : ℝ) - (pairArcCard D' {a} B' : ℝ) ∧
      (pairArcCard D {a} B : ℝ) - (pairArcCard D' {a} B' : ℝ) ≤ bound1 + bound2 := by
  have hle_nat : pairArcCard D' {a} B' ≤ pairArcCard D {a} B :=
    le_trans (pairArcCard_mono_digraph hsub {a} B') (pairArcCard_mono_sets D (subset_refl _) hB)
  constructor
  · have : (pairArcCard D' {a} B' : ℝ) ≤ (pairArcCard D {a} B : ℝ) := by exact_mod_cast hle_nat
    linarith
  · have hs : D'.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B') ⊆
        D.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B) := by
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hsub hp.1, hp.2.1, hB hp.2.2⟩
    have hcover :
        (D.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B)) \
          (D'.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B')) ⊆
          (({a} : Finset V) ×ˢ (B \ B')) ∪
            D.filter (fun p => (p.1 = a ∨ p.2 = a) ∧ p ∉ D') := by
      intro p hp
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union,
        Finset.mem_product, Finset.mem_singleton] at hp ⊢
      by_cases hp' : p ∈ D'
      · left
        refine ⟨hp.1.2.1, hp.1.2.2, ?_⟩
        intro hb'
        exact hp.2 ⟨hp', hp.1.2.1, hb'⟩
      · right
        exact ⟨hp.1.1, Or.inl hp.1.2.1, hp'⟩
    have hcard_le :
        pairArcCard D {a} B - pairArcCard D' {a} B' ≤
          (B \ B').card + (D.filter (fun p => (p.1 = a ∨ p.2 = a) ∧ p ∉ D')).card := by
      unfold pairArcCard
      rw [← Finset.card_sdiff hs]
      calc
        ((D.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B)) \
            (D'.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B'))).card
          ≤ ((({a} : Finset V) ×ˢ (B \ B')) ∪
              D.filter (fun p => (p.1 = a ∨ p.2 = a) ∧ p ∉ D')).card :=
            Finset.card_le_card hcover
        _ ≤ (({a} : Finset V) ×ˢ (B \ B')).card +
              (D.filter (fun p => (p.1 = a ∨ p.2 = a) ∧ p ∉ D')).card :=
            Finset.card_union_le _ _
        _ = (B \ B').card +
              (D.filter (fun p => (p.1 = a ∨ p.2 = a) ∧ p ∉ D')).card := by
            simp
    have hreal : (pairArcCard D {a} B : ℝ) - (pairArcCard D' {a} B' : ℝ) =
        ((pairArcCard D {a} B - pairArcCard D' {a} B' : ℕ) : ℝ) :=
      (Nat.cast_sub hle_nat).symm
    rw [hreal]
    have hcast : ((pairArcCard D {a} B - pairArcCard D' {a} B' : ℕ) : ℝ) ≤
        ((B \ B').card : ℝ) + ((D.filter (fun p => (p.1 = a ∨ p.2 = a) ∧ p ∉ D')).card : ℝ) := by
      exact_mod_cast hcard_le
    linarith

private lemma pairArcCard_singleton_right_diff {D' D : Finset (V × V)} (hsub : D' ⊆ D)
    {A' A : Finset V} (hA : A' ⊆ A) (b : V) (bound1 bound2 : ℝ)
    (hAdel : ((A \ A').card : ℝ) ≤ bound1)
    (hDdel : ((D.filter (fun p => (p.1 = b ∨ p.2 = b) ∧ p ∉ D')).card : ℝ) ≤ bound2) :
    0 ≤ (pairArcCard D A {b} : ℝ) - (pairArcCard D' A' {b} : ℝ) ∧
      (pairArcCard D A {b} : ℝ) - (pairArcCard D' A' {b} : ℝ) ≤ bound1 + bound2 := by
  have hle_nat : pairArcCard D' A' {b} ≤ pairArcCard D A {b} :=
    le_trans (pairArcCard_mono_digraph hsub A' {b}) (pairArcCard_mono_sets D hA (subset_refl _))
  constructor
  · have : (pairArcCard D' A' {b} : ℝ) ≤ (pairArcCard D A {b} : ℝ) := by exact_mod_cast hle_nat
    linarith
  · have hs : D'.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ ({b} : Finset V)) ⊆
        D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ ({b} : Finset V)) := by
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hsub hp.1, hA hp.2.1, hp.2.2⟩
    have hcover :
        (D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ ({b} : Finset V))) \
          (D'.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ ({b} : Finset V))) ⊆
          ((A \ A') ×ˢ ({b} : Finset V)) ∪
            D.filter (fun p => (p.1 = b ∨ p.2 = b) ∧ p ∉ D') := by
      intro p hp
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union,
        Finset.mem_product, Finset.mem_singleton] at hp ⊢
      by_cases hp' : p ∈ D'
      · left
        refine ⟨⟨hp.1.2.1, ?_⟩, hp.1.2.2⟩
        intro ha'
        exact hp.2 ⟨hp', ha', hp.1.2.2⟩
      · right
        exact ⟨hp.1.1, Or.inr hp.1.2.2, hp'⟩
    have hcard_le :
        pairArcCard D A {b} - pairArcCard D' A' {b} ≤
          (A \ A').card + (D.filter (fun p => (p.1 = b ∨ p.2 = b) ∧ p ∉ D')).card := by
      unfold pairArcCard
      rw [← Finset.card_sdiff hs]
      calc
        ((D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ ({b} : Finset V))) \
            (D'.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ ({b} : Finset V)))).card
          ≤ (((A \ A') ×ˢ ({b} : Finset V)) ∪
              D.filter (fun p => (p.1 = b ∨ p.2 = b) ∧ p ∉ D')).card :=
            Finset.card_le_card hcover
        _ ≤ ((A \ A') ×ˢ ({b} : Finset V)).card +
              (D.filter (fun p => (p.1 = b ∨ p.2 = b) ∧ p ∉ D')).card :=
            Finset.card_union_le _ _
        _ = (A \ A').card +
              (D.filter (fun p => (p.1 = b ∨ p.2 = b) ∧ p ∉ D')).card := by
            simp
    have hreal : (pairArcCard D A {b} : ℝ) - (pairArcCard D' A' {b} : ℝ) =
        ((pairArcCard D A {b} - pairArcCard D' A' {b} : ℕ) : ℝ) :=
      (Nat.cast_sub hle_nat).symm
    rw [hreal]
    have hcast : ((pairArcCard D A {b} - pairArcCard D' A' {b} : ℕ) : ℝ) ≤
        ((A \ A').card : ℝ) + ((D.filter (fun p => (p.1 = b ∨ p.2 = b) ∧ p ∉ D')).card : ℝ) := by
      exact_mod_cast hcard_le
    linarith

private lemma card_subset_ge {A' A : Finset V} {m : ℕ} {d' : ℝ}
    (hA : A.card = m) (hsub : A' ⊆ A) (hdel : ((A \ A').card : ℝ) ≤ d' * (m : ℝ)) :
    (1 - d') * (m : ℝ) ≤ (A'.card : ℝ) := by
  have hsum : ((A \ A').card : ℝ) + (A'.card : ℝ) = (m : ℝ) := by
    have hnat : (A \ A').card + A'.card = A.card := Finset.card_sdiff_add_card_eq_card hsub
    rw [hA] at hnat
    exact_mod_cast hnat
  linarith

end Helpers

theorem prop36 : Proposition36Statement := by
  intro ε d d' hε0 hd'0 hεd' hd'd hd1
  refine ⟨3, le_refl 3, ?_⟩
  intro m hm V _ _ A B A' B' D D' hAcard hBcard _hdisj hA'sub hB'sub hAdel hBdel hD'sub _hD hDdel
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd0 : 0 < d := lt_of_lt_of_le hd'0 hd'd
  have hsq_pos : 0 < Real.sqrt d' := Real.sqrt_pos.2 hd'0
  have hsq_sq : Real.sqrt d' * Real.sqrt d' = d' := Real.mul_self_sqrt hd'0.le
  by_cases hbig : (1 : ℝ) / 4 ≤ d'
  · have hge1 : (1 : ℝ) ≤ 2 * Real.sqrt d' := by
      nlinarith only [hsq_pos, hsq_sq, hbig]
    have hreg_big : IsEpsDRegular (2 * Real.sqrt d') d D' A' B' := by
      refine ⟨?_, ?_⟩
      · intro X Y _ _ _ _
        have h1 := pairDensity_nonneg D' A' B'
        have h2 := pairDensity_le_one D' A' B'
        have h3 := pairDensity_nonneg D' X Y
        have h4 := pairDensity_le_one D' X Y
        rw [abs_le]
        constructor <;> linarith only [h1, h2, h3, h4, hge1]
      · have h1 := pairDensity_nonneg D' A' B'
        have h2 := pairDensity_le_one D' A' B'
        rw [abs_le]
        constructor <;> linarith only [h1, h2, hd0, hd1, hge1]
    refine ⟨fun _ => hreg_big, fun _ => ?_⟩
    refine ⟨hreg_big, ?_, ?_⟩
    · intro a _
      have h0 : (0 : ℝ) ≤ (pairArcCard D' {a} B' : ℝ) := Nat.cast_nonneg _
      have h1 : (pairArcCard D' {a} B' : ℝ) ≤ (B'.card : ℝ) := by
        exact_mod_cast pairArcCard_singleton_left_le D' a B'
      have hB0 : (0 : ℝ) ≤ (B'.card : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> nlinarith only [h0, h1, hB0, hd0, hd1, hge1]
    · intro b _
      have h0 : (0 : ℝ) ≤ (pairArcCard D' A' {b} : ℝ) := Nat.cast_nonneg _
      have h1 : (pairArcCard D' A' {b} : ℝ) ≤ (A'.card : ℝ) := by
        exact_mod_cast pairArcCard_singleton_right_le D' A' b
      have hA0 : (0 : ℝ) ≤ (A'.card : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> nlinarith only [h0, h1, hA0, hd0, hd1, hge1]
  · push_neg at hbig
    have hsq_lt : Real.sqrt d' < 1 / 2 := by
      nlinarith only [hsq_pos, hsq_sq, hbig]
    have h1md'_pos : 0 < 1 - d' := by linarith only [hbig]
    have hA'ge : (1 - d') * (m : ℝ) ≤ (A'.card : ℝ) := card_subset_ge hAcard hA'sub hAdel
    have hB'ge : (1 - d') * (m : ℝ) ≤ (B'.card : ℝ) := card_subset_ge hBcard hB'sub hBdel
    have hA'pos_r : (0 : ℝ) < (A'.card : ℝ) := lt_of_lt_of_le (mul_pos h1md'_pos hm_pos) hA'ge
    have hB'pos_r : (0 : ℝ) < (B'.card : ℝ) := lt_of_lt_of_le (mul_pos h1md'_pos hm_pos) hB'ge
    have hA'pos : 0 < A'.card := Nat.cast_pos.1 hA'pos_r
    have hB'pos : 0 < B'.card := Nat.cast_pos.1 hB'pos_r
    have hΔ1 := pairDensity_diff_bounds hD'sub A' B' hA'pos hB'pos (d' * (m : ℝ)) hDdel
    have hΔ1_le : pairDensity D A' B' - pairDensity D' A' B' ≤ d' / (1 - d') := by
      calc
        pairDensity D A' B' - pairDensity D' A' B'
          ≤ d' * (m : ℝ) / (B'.card : ℝ) := hΔ1.2
        _ ≤ d' * (m : ℝ) / ((1 - d') * (m : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos h1md'_pos hm_pos) hB'ge
        _ = d' / (1 - d') := by
          field_simp [hm_pos.ne', h1md'_pos.ne']
          ring
    have hreg_small : IsEpsDRegular ε d D A B → IsEpsDRegular (2 * Real.sqrt d') d D' A' B' := by
      intro hreg
      have hε_le_1md' : ε ≤ 1 - d' := by linarith only [hεd', hbig]
      have hA'eps : ε * (A.card : ℝ) ≤ (A'.card : ℝ) := by
        rw [hAcard]
        exact le_trans (mul_le_mul_of_nonneg_right hε_le_1md' hm_pos.le) hA'ge
      have hB'eps : ε * (B.card : ℝ) ≤ (B'.card : ℝ) := by
        rw [hBcard]
        exact le_trans (mul_le_mul_of_nonneg_right hε_le_1md' hm_pos.le) hB'ge
      have hAB_A'B' : |pairDensity D A B - pairDensity D A' B'| ≤ ε :=
        hreg.1 A' B' hA'sub hB'sub hA'eps hB'eps
      refine ⟨?_, ?_⟩
      · intro X Y hXsub hYsub hXcard hYcard
        have hXge : 2 * Real.sqrt d' * ((1 - d') * (m : ℝ)) ≤ (X.card : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hA'ge (by positivity)) hXcard
        have hYge : 2 * Real.sqrt d' * ((1 - d') * (m : ℝ)) ≤ (Y.card : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hB'ge (by positivity)) hYcard
        have hXpos_r : (0 : ℝ) < (X.card : ℝ) :=
          lt_of_lt_of_le (by positivity) hXge
        have hYpos_r : (0 : ℝ) < (Y.card : ℝ) :=
          lt_of_lt_of_le (by positivity) hYge
        have hε_le_prod : ε ≤ 2 * Real.sqrt d' * (1 - d') := by
          nlinarith only [hεd', hsq_pos, hsq_lt, hsq_sq, hbig]
        have hXeps : ε * (A.card : ℝ) ≤ (X.card : ℝ) := by
          rw [hAcard]
          calc
            ε * (m : ℝ) ≤ (2 * Real.sqrt d' * (1 - d')) * (m : ℝ) :=
              mul_le_mul_of_nonneg_right hε_le_prod hm_pos.le
            _ = 2 * Real.sqrt d' * ((1 - d') * (m : ℝ)) := by ring
            _ ≤ (X.card : ℝ) := hXge
        have hYeps : ε * (B.card : ℝ) ≤ (Y.card : ℝ) := by
          rw [hBcard]
          calc
            ε * (m : ℝ) ≤ (2 * Real.sqrt d' * (1 - d')) * (m : ℝ) :=
              mul_le_mul_of_nonneg_right hε_le_prod hm_pos.le
            _ = 2 * Real.sqrt d' * ((1 - d') * (m : ℝ)) := by ring
            _ ≤ (Y.card : ℝ) := hYge
        have hAB_XY : |pairDensity D A B - pairDensity D X Y| ≤ ε :=
          hreg.1 X Y (subset_trans hXsub hA'sub) (subset_trans hYsub hB'sub) hXeps hYeps
        have hΔ2 := pairDensity_diff_bounds hD'sub X Y (Nat.cast_pos.1 hXpos_r)
          (Nat.cast_pos.1 hYpos_r) (d' * (m : ℝ)) hDdel
        have hΔ2_le : pairDensity D X Y - pairDensity D' X Y ≤
            Real.sqrt d' / (2 * (1 - d')) := by
          have hden_pos : 0 < 2 * Real.sqrt d' * ((1 - d') * (m : ℝ)) := by positivity
          calc
            pairDensity D X Y - pairDensity D' X Y
              ≤ d' * (m : ℝ) / (Y.card : ℝ) := hΔ2.2
            _ ≤ d' * (m : ℝ) / (2 * Real.sqrt d' * ((1 - d') * (m : ℝ))) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hYge
            _ = Real.sqrt d' / (2 * (1 - d')) := by
              field_simp [hsq_pos.ne', h1md'_pos.ne', hm_pos.ne']
              calc
                d' * (m : ℝ) * (2 * (1 - d'))
                  = (Real.sqrt d' * Real.sqrt d') * (m : ℝ) * (2 * (1 - d')) := by rw [hsq_sq]
                _ = Real.sqrt d' * (2 * Real.sqrt d' * ((1 - d') * (m : ℝ))) := by ring
        have hΔ1_le2 : pairDensity D A' B' - pairDensity D' A' B' ≤
            Real.sqrt d' / (2 * (1 - d')) := by
          have hcmp : d' / (1 - d') ≤ Real.sqrt d' / (2 * (1 - d')) := by
            rw [div_le_div_iff₀ h1md'_pos (by positivity)]
            have h2d' : 2 * d' ≤ Real.sqrt d' := by
              nlinarith only [hsq_pos, hsq_lt, hsq_sq]
            nlinarith only [h2d', h1md'_pos]
          exact le_trans hΔ1_le hcmp
        have haux1 : |pairDensity D A B - pairDensity D A' B'| ≤ d' := le_trans hAB_A'B' hεd'
        have haux2 : |pairDensity D A B - pairDensity D X Y| ≤ d' := le_trans hAB_XY hεd'
        rw [abs_le] at haux1 haux2 ⊢
        have hfrac : Real.sqrt d' / (2 * (1 - d')) ≤ (2 : ℝ) / 3 * Real.sqrt d' := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith only [hsq_pos, hbig]
        have h2d'_le : 2 * d' ≤ Real.sqrt d' := by
          nlinarith only [hsq_pos, hsq_lt, hsq_sq]
        constructor <;> linarith only [haux1.1, haux1.2, haux2.1, haux2.2, hΔ1.1, hΔ1_le2, hΔ2.1, hΔ2_le, hfrac, h2d'_le, hsq_pos]
      · have h1 := hreg.2
        have h2 := hAB_A'B'
        rw [abs_le] at h1 h2 ⊢
        have hfrac : d' / (1 - d') ≤ (4 : ℝ) / 3 * d' := by
          rw [div_le_iff₀ h1md'_pos]
          nlinarith only [hd'0, hbig]
        have h10_3 : (10 : ℝ) / 3 * d' ≤ 2 * Real.sqrt d' := by
          nlinarith only [hsq_pos, hsq_lt, hsq_sq]
        constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hεd', hΔ1.1, hΔ1_le, hfrac, h10_3, hsq_pos]
    refine ⟨hreg_small, ?_⟩
    intro hsup
    refine ⟨hreg_small hsup.1, ?_, ?_⟩
    · intro a ha
      have haA : a ∈ A := hA'sub ha
      have hdeg := hsup.2.1 a haA
      rw [hBcard] at hdeg
      have hdiff := pairArcCard_singleton_left_diff hD'sub hB'sub a (d' * (m : ℝ)) (d' * (m : ℝ))
        hBdel (hDdel a)
      have hB'le : (B'.card : ℝ) ≤ (m : ℝ) := by
        rw [← hBcard]
        exact_mod_cast Finset.card_le_card hB'sub
      rw [abs_le] at hdeg ⊢
      have hdm : d * ((m : ℝ) - (B'.card : ℝ)) ≤ d' * (m : ℝ) := by
        have hsub_le : (m : ℝ) - (B'.card : ℝ) ≤ d' * (m : ℝ) := by linarith only [hB'ge]
        have hsub_nonneg : 0 ≤ (m : ℝ) - (B'.card : ℝ) := by linarith only [hB'le]
        nlinarith only [hd0, hd1, hsub_le, hsub_nonneg]
      have hdm_nonneg : 0 ≤ d * ((m : ℝ) - (B'.card : ℝ)) := by
        have hsub_nonneg : 0 ≤ (m : ℝ) - (B'.card : ℝ) := by linarith only [hB'le]
        exact mul_nonneg hd0.le hsub_nonneg
      have h3 : 3 * d' * (m : ℝ) ≤ 2 * Real.sqrt d' * (B'.card : ℝ) := by
        have hcore : 3 * d' ≤ 2 * Real.sqrt d' * (1 - d') := by
          nlinarith only [hsq_pos, hsq_lt, hsq_sq]
        calc
          3 * d' * (m : ℝ) ≤ 2 * Real.sqrt d' * (1 - d') * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hcore hm_pos.le
          _ = 2 * Real.sqrt d' * ((1 - d') * (m : ℝ)) := by ring
          _ ≤ 2 * Real.sqrt d' * (B'.card : ℝ) :=
            mul_le_mul_of_nonneg_left hB'ge (by positivity)
      have hεm : ε * (m : ℝ) ≤ d' * (m : ℝ) := mul_le_mul_of_nonneg_right hεd' hm_pos.le
      constructor <;> linarith only [hdeg.1, hdeg.2, hdiff.1, hdiff.2, hdm, hdm_nonneg, h3, hεm, hd'0, hm_pos]
    · intro b hb
      have hbB : b ∈ B := hB'sub hb
      have hdeg := hsup.2.2 b hbB
      rw [hAcard] at hdeg
      have hdiff := pairArcCard_singleton_right_diff hD'sub hA'sub b (d' * (m : ℝ)) (d' * (m : ℝ))
        hAdel (hDdel b)
      have hA'le : (A'.card : ℝ) ≤ (m : ℝ) := by
        rw [← hAcard]
        exact_mod_cast Finset.card_le_card hA'sub
      rw [abs_le] at hdeg ⊢
      have hdm : d * ((m : ℝ) - (A'.card : ℝ)) ≤ d' * (m : ℝ) := by
        have hsub_le : (m : ℝ) - (A'.card : ℝ) ≤ d' * (m : ℝ) := by linarith only [hA'ge]
        have hsub_nonneg : 0 ≤ (m : ℝ) - (A'.card : ℝ) := by linarith only [hA'le]
        nlinarith only [hd0, hd1, hsub_le, hsub_nonneg]
      have hdm_nonneg : 0 ≤ d * ((m : ℝ) - (A'.card : ℝ)) := by
        have hsub_nonneg : 0 ≤ (m : ℝ) - (A'.card : ℝ) := by linarith only [hA'le]
        exact mul_nonneg hd0.le hsub_nonneg
      have h3 : 3 * d' * (m : ℝ) ≤ 2 * Real.sqrt d' * (A'.card : ℝ) := by
        have hcore : 3 * d' ≤ 2 * Real.sqrt d' * (1 - d') := by
          nlinarith only [hsq_pos, hsq_lt, hsq_sq]
        calc
          3 * d' * (m : ℝ) ≤ 2 * Real.sqrt d' * (1 - d') * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hcore hm_pos.le
          _ = 2 * Real.sqrt d' * ((1 - d') * (m : ℝ)) := by ring
          _ ≤ 2 * Real.sqrt d' * (A'.card : ℝ) :=
            mul_le_mul_of_nonneg_left hA'ge (by positivity)
      have hεm : ε * (m : ℝ) ≤ d' * (m : ℝ) := mul_le_mul_of_nonneg_right hεd' hm_pos.le
      constructor <;> linarith only [hdeg.1, hdeg.2, hdiff.1, hdiff.2, hdm, hdm_nonneg, h3, hεm, hd'0, hm_pos]

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.P36
