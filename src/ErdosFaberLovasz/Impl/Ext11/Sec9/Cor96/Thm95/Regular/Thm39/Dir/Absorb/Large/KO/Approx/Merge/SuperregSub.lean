import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirApproxAux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Merge

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

section SuperregSub

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma pairArcCard_le_mul_sub (G' : Finset (V × V)) (A B : Finset V) :
    pairArcCard G' A B ≤ A.card * B.card := by
  unfold pairArcCard
  calc
    (G'.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B)).card
      ≤ (A ×ˢ B).card := by
        refine Finset.card_le_card ?_
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact hp.2
    _ = A.card * B.card := Finset.card_product A B

omit [Fintype V] in
private lemma pairArcCard_singleton_mono_right_sub (G' : Finset (V × V)) (a : V)
    {B' B : Finset V} (hsub : B' ⊆ B) :
    pairArcCard G' {a} B' ≤ pairArcCard G' {a} B := by
  unfold pairArcCard
  refine Finset.card_le_card ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_singleton] at hp ⊢
  exact ⟨hp.1, hp.2.1, hsub hp.2.2⟩

omit [Fintype V] in
private lemma pairArcCard_singleton_sdiff_right_sub (G' : Finset (V × V)) (a : V)
    (B' B : Finset V) :
    pairArcCard G' {a} B ≤ pairArcCard G' {a} B' + (B \ B').card := by
  have hpart : G'.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B) ⊆
      G'.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B') ∪
      G'.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B \ B') := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_union, Finset.mem_sdiff] at hp ⊢
    by_cases h2 : p.2 ∈ B'
    · left; exact ⟨hp.1, hp.2.1, h2⟩
    · right; exact ⟨hp.1, hp.2.1, hp.2.2, h2⟩
  have hle1 : pairArcCard G' {a} B ≤ pairArcCard G' {a} B' + pairArcCard G' {a} (B \ B') :=
    (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
  have hle2 : pairArcCard G' {a} (B \ B') ≤ (B \ B').card := by
    simpa using pairArcCard_le_mul_sub G' {a} (B \ B')
  omega

omit [Fintype V] in
private lemma pairArcCard_singleton_mono_left_sub (G' : Finset (V × V)) (b : V)
    {A' A : Finset V} (hsub : A' ⊆ A) :
    pairArcCard G' A' {b} ≤ pairArcCard G' A {b} := by
  unfold pairArcCard
  refine Finset.card_le_card ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_singleton] at hp ⊢
  exact ⟨hp.1, hsub hp.2.1, hp.2.2⟩

omit [Fintype V] in
private lemma pairArcCard_singleton_sdiff_left_sub (G' : Finset (V × V)) (b : V)
    (A' A : Finset V) :
    pairArcCard G' A {b} ≤ pairArcCard G' A' {b} + (A \ A').card := by
  have hpart : G'.filter (fun p => p.1 ∈ A ∧ p.2 ∈ ({b} : Finset V)) ⊆
      G'.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ ({b} : Finset V)) ∪
      G'.filter (fun p => p.1 ∈ A \ A' ∧ p.2 ∈ ({b} : Finset V)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_union, Finset.mem_sdiff] at hp ⊢
    by_cases h1 : p.1 ∈ A'
    · left; exact ⟨hp.1, h1, hp.2.2⟩
    · right; exact ⟨hp.1, ⟨hp.2.1, h1⟩, hp.2.2⟩
  have hle1 : pairArcCard G' A {b} ≤ pairArcCard G' A' {b} + pairArcCard G' (A \ A') {b} :=
    (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
  have hle2 : pairArcCard G' (A \ A') {b} ≤ (A \ A').card := by
    simpa using pairArcCard_le_mul_sub G' (A \ A') {b}
  omega

set_option maxHeartbeats 600000 in
/-- Deleting at most `η * m'` vertices from each side of a `(10ε, d_pair)`-superregular
pair `(V1, V2)` of equal size `m'` preserves superregularity (with error `ε_out`) and
satisfies all hypotheses needed for `RegularHallMatchingStatement`. -/
lemma superreg_subset_inherit
    {ε η d d_pair ε_out : ℝ} {m' : ℕ}
    {G' : Finset (V × V)} {V1 V2 A B : Finset V}
    (hε0 : 0 < ε) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hd0 : 0 < d) (hdp_lo : d ≤ d_pair) (hdp_hi : d_pair ≤ 1)
    (h20ε_d : 20 * ε ≤ d / 8) (h4η_d : 4 * η ≤ d / 8)
    (h20ε_out : 20 * ε + 4 * η ≤ ε_out)
    (hV1 : V1.card = m') (hV2 : V2.card = m')
    (hAsub : A ⊆ V1) (hBsub : B ⊆ V2)
    (hAdel : ((V1 \ A).card : ℝ) ≤ η * (m' : ℝ))
    (hBdel : ((V2 \ B).card : ℝ) ≤ η * (m' : ℝ))
    (hsup : IsSuperregular (10 * ε) d_pair G' V1 V2) :
    IsSuperregular ε_out d_pair G' A B ∧
    IsEpsRegular (20 * ε) G' A B ∧
    d_pair / 2 ≤ pairDensity G' A B ∧
    (∀ a ∈ A, (d_pair / 4) * (B.card : ℝ) ≤ (pairArcCard G' {a} B : ℝ)) ∧
    (∀ b ∈ B, (d_pair / 4) * (A.card : ℝ) ≤ (pairArcCard G' A {b} : ℝ)) := by
  have hm'_nonneg : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
  have hA_card_ge : (1 - η) * (m' : ℝ) ≤ (A.card : ℝ) := by
    have h1 : V1.card = A.card + (V1 \ A).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAsub]
    have h1R : (m' : ℝ) = (A.card : ℝ) + ((V1 \ A).card : ℝ) := by
      rw [← hV1]; exact_mod_cast h1
    linarith
  have hB_card_ge : (1 - η) * (m' : ℝ) ≤ (B.card : ℝ) := by
    have h1 : V2.card = B.card + (V2 \ B).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBsub]
    have h1R : (m' : ℝ) = (B.card : ℝ) + ((V2 \ B).card : ℝ) := by
      rw [← hV2]; exact_mod_cast h1
    linarith
  have hA_card_le : (A.card : ℝ) ≤ (m' : ℝ) := by
    rw [← hV1]; exact_mod_cast Finset.card_le_card hAsub
  have hB_card_le : (B.card : ℝ) ≤ (m' : ℝ) := by
    rw [← hV2]; exact_mod_cast Finset.card_le_card hBsub
  have h10ε_le : 10 * ε ≤ 1 - η := by linarith
  have hAB_dens : |pairDensity G' V1 V2 - pairDensity G' A B| ≤ 10 * ε := by
    refine hsup.1.1 A B hAsub hBsub ?_ ?_
    · rw [hV1]; nlinarith
    · rw [hV2]; nlinarith
  have hreg20 : IsEpsRegular (20 * ε) G' A B := by
    intro X Y hXA hYB hX hY
    have hXV1 : X ⊆ V1 := hXA.trans hAsub
    have hYV2 : Y ⊆ V2 := hYB.trans hBsub
    have hX10 : 10 * ε * (V1.card : ℝ) ≤ (X.card : ℝ) := by
      rw [hV1]; nlinarith
    have hY10 : 10 * ε * (V2.card : ℝ) ≤ (Y.card : ℝ) := by
      rw [hV2]; nlinarith
    have hXY := hsup.1.1 X Y hXV1 hYV2 hX10 hY10
    have htri := abs_sub_le (pairDensity G' A B) (pairDensity G' V1 V2) (pairDensity G' X Y)
    rw [abs_sub_comm (pairDensity G' A B) (pairDensity G' V1 V2)] at htri
    linarith
  have hreg_out : IsEpsRegular ε_out G' A B := by
    intro X Y hXA hYB hX hY
    have h20 : 20 * ε ≤ ε_out := by linarith
    have hX20 : 20 * ε * (A.card : ℝ) ≤ (X.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right h20 (Nat.cast_nonneg _)) hX
    have hY20 : 20 * ε * (B.card : ℝ) ≤ (Y.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right h20 (Nat.cast_nonneg _)) hY
    exact le_trans (hreg20 X Y hXA hYB hX20 hY20) h20
  have hdens_diff : |pairDensity G' A B - d_pair| ≤ 20 * ε := by
    have htri := abs_sub_le (pairDensity G' A B) (pairDensity G' V1 V2) d_pair
    rw [abs_sub_comm (pairDensity G' A B) (pairDensity G' V1 V2)] at htri
    linarith [hsup.1.2]
  have hdens_out : |pairDensity G' A B - d_pair| ≤ ε_out := by linarith
  have hdens_lo : d_pair / 2 ≤ pairDensity G' A B := by
    have h1 := (abs_le.mp hdens_diff).1
    linarith
  have hdegA_out : ∀ a ∈ A, |(pairArcCard G' {a} B : ℝ) - d_pair * (B.card : ℝ)| ≤
      (20 * ε + 2 * η) * (B.card : ℝ) := by
    intro a ha
    have ha1 := hsup.2.1 a (hAsub ha)
    rw [hV2] at ha1
    have hle_up : (pairArcCard G' {a} B : ℝ) ≤ (pairArcCard G' {a} V2 : ℝ) := by
      exact_mod_cast pairArcCard_singleton_mono_right_sub G' a hBsub
    have hle_lo : (pairArcCard G' {a} V2 : ℝ) ≤ (pairArcCard G' {a} B : ℝ) + ((V2 \ B).card : ℝ) := by
      exact_mod_cast pairArcCard_singleton_sdiff_right_sub G' a B V2
    have h1 := (abs_le.mp ha1).1
    have h2 := (abs_le.mp ha1).2
    have h10εm : 10 * ε * (m' : ℝ) ≤ 20 * ε * (B.card : ℝ) := by
      have : (m' : ℝ) ≤ 2 * (B.card : ℝ) := by linarith [mul_le_mul_of_nonneg_right hη4 hm'_nonneg]
      nlinarith
    have hηm : η * (m' : ℝ) ≤ 2 * η * (B.card : ℝ) := by
      have : (m' : ℝ) ≤ 2 * (B.card : ℝ) := by linarith [mul_le_mul_of_nonneg_right hη4 hm'_nonneg]
      nlinarith
    have hd_sub : d_pair * ((m' : ℝ) - (B.card : ℝ)) ≤ η * (m' : ℝ) := by
      have hsub1 : (m' : ℝ) - (B.card : ℝ) ≤ η * (m' : ℝ) := by linarith
      have hsub0 : 0 ≤ (m' : ℝ) - (B.card : ℝ) := by linarith
      calc
        d_pair * ((m' : ℝ) - (B.card : ℝ)) ≤ 1 * ((m' : ℝ) - (B.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hdp_hi hsub0
        _ ≤ η * (m' : ℝ) := by linarith
    have hd_nonneg : 0 ≤ d_pair * ((m' : ℝ) - (B.card : ℝ)) :=
      mul_nonneg (le_trans (le_of_lt hd0) hdp_lo) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  have hdegB_out : ∀ b ∈ B, |(pairArcCard G' A {b} : ℝ) - d_pair * (A.card : ℝ)| ≤
      (20 * ε + 2 * η) * (A.card : ℝ) := by
    intro b hb
    have hb1 := hsup.2.2 b (hBsub hb)
    rw [hV1] at hb1
    have hle_up : (pairArcCard G' A {b} : ℝ) ≤ (pairArcCard G' V1 {b} : ℝ) := by
      exact_mod_cast pairArcCard_singleton_mono_left_sub G' b hAsub
    have hle_lo : (pairArcCard G' V1 {b} : ℝ) ≤ (pairArcCard G' A {b} : ℝ) + ((V1 \ A).card : ℝ) := by
      exact_mod_cast pairArcCard_singleton_sdiff_left_sub G' b A V1
    have h1 := (abs_le.mp hb1).1
    have h2 := (abs_le.mp hb1).2
    have h10εm : 10 * ε * (m' : ℝ) ≤ 20 * ε * (A.card : ℝ) := by
      have : (m' : ℝ) ≤ 2 * (A.card : ℝ) := by linarith [mul_le_mul_of_nonneg_right hη4 hm'_nonneg]
      nlinarith
    have hηm : η * (m' : ℝ) ≤ 2 * η * (A.card : ℝ) := by
      have : (m' : ℝ) ≤ 2 * (A.card : ℝ) := by linarith [mul_le_mul_of_nonneg_right hη4 hm'_nonneg]
      nlinarith
    have hd_sub : d_pair * ((m' : ℝ) - (A.card : ℝ)) ≤ η * (m' : ℝ) := by
      have hsub1 : (m' : ℝ) - (A.card : ℝ) ≤ η * (m' : ℝ) := by linarith
      have hsub0 : 0 ≤ (m' : ℝ) - (A.card : ℝ) := by linarith
      calc
        d_pair * ((m' : ℝ) - (A.card : ℝ)) ≤ 1 * ((m' : ℝ) - (A.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hdp_hi hsub0
        _ ≤ η * (m' : ℝ) := by linarith
    have hd_nonneg : 0 ≤ d_pair * ((m' : ℝ) - (A.card : ℝ)) :=
      mul_nonneg (le_trans (le_of_lt hd0) hdp_lo) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  refine ⟨⟨⟨hreg_out, hdens_out⟩, ?_, ?_⟩, hreg20, hdens_lo, ?_, ?_⟩
  · intro a ha
    exact le_trans (hdegA_out a ha) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  · intro b hb
    exact le_trans (hdegB_out b hb) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  · intro a ha
    have h1 := (abs_le.mp (hdegA_out a ha)).1
    have h2 : (20 * ε + 2 * η) * (B.card : ℝ) ≤ (3 / 4 * d_pair) * (B.card : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  · intro b hb
    have h1 := (abs_le.mp (hdegB_out b hb)).1
    have h2 : (20 * ε + 2 * η) * (A.card : ℝ) ≤ (3 / 4 * d_pair) * (A.card : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith

end SuperregSub

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Merge
