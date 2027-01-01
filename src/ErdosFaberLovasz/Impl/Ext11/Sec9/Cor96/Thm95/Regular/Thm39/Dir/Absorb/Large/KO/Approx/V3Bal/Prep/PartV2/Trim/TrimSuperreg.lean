import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-!
# Equal-Half Bad-Vertex Trimming & Markov Helpers (`V3_BAL_PREP_PART_V2_TRIM`)

Provides:
1. Four bad-vertex cardinality bounds (`< ε * M`) for an `(ε, d)`-regular pair `(A, B)` of
   equal size `M`.
2. `isSuperregular_of_trimmed`: deleting `2 * s_half` vertices from each side (containing
   all bad vertices) yields `(epsBal, d)`-superregularity whenever
   `2 * ε + 4 * s_half / M ≤ epsBal` and `d + epsBal ≤ 2`.
3. `exists_subset_of_card_le`: padding any subset `U ⊆ S` (`U.card ≤ s ≤ S.card`) to a
   subset `R ⊆ S` of exact card `s`.
4. `markov_bad_card_le`: Markov upper bound on vertices appearing in more than
   `⌊δ * rp⌋` bad sets across `Fin rp`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.TrimSuperreg

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

section PairHelpers

variable {V : Type} [DecidableEq V]

lemma pairArcCard_eq_sum_left (D : Finset (V × V)) (A B : Finset V) :
    pairArcCard D A B = ∑ a ∈ A, pairArcCard D {a} B := by
  unfold pairArcCard
  have hEq :
      D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ B) =
        A.biUnion (fun a => D.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨hpD, hp1, hp2⟩; exact ⟨p.1, hp1, hpD, rfl, hp2⟩
    · rintro ⟨a, haA, hpD, rfl, hp2⟩; exact ⟨hpD, haA, hp2⟩
  rw [hEq, Finset.card_biUnion]
  intro a _ b _ hab
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_filter, Finset.mem_singleton] at hp1 hp2
  exact hab (hp1.2.1.symm.trans hp2.2.1)

lemma pairArcCard_eq_sum_right (D : Finset (V × V)) (A B : Finset V) :
    pairArcCard D A B = ∑ b ∈ B, pairArcCard D A {b} := by
  unfold pairArcCard
  have hEq :
      D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ B) =
        B.biUnion (fun b => D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ ({b} : Finset V))) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨hpD, hp1, hp2⟩; exact ⟨p.2, hp2, hpD, hp1, rfl⟩
    · rintro ⟨b, hbB, hpD, hp1, rfl⟩; exact ⟨hpD, hp1, hbB⟩
  rw [hEq, Finset.card_biUnion]
  intro a _ b _ hab
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_filter, Finset.mem_singleton] at hp1 hp2
  exact hab (hp1.2.2.symm.trans hp2.2.2)

lemma pairArcCard_mono_right (D : Finset (V × V)) (A B₁ B₂ : Finset V) (hB : B₁ ⊆ B₂) :
    pairArcCard D A B₁ ≤ pairArcCard D A B₂ := by
  unfold pairArcCard
  exact Finset.card_le_card (fun p hp => by
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hB hp.2.2⟩)

lemma pairArcCard_mono_left (D : Finset (V × V)) (A₁ A₂ B : Finset V) (hA : A₁ ⊆ A₂) :
    pairArcCard D A₁ B ≤ pairArcCard D A₂ B := by
  unfold pairArcCard
  exact Finset.card_le_card (fun p hp => by
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hA hp.2.1, hp.2.2⟩)

lemma pairArcCard_singleton_sdiff (D : Finset (V × V)) (a : V) (B R : Finset V) :
    pairArcCard D {a} B ≤ pairArcCard D {a} (B \ R) + R.card := by
  unfold pairArcCard
  have hsub :
      D.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B) ⊆
        D.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B \ R) ∪
          R.image (fun b => (a, b)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_singleton] at hp
    rcases hp with ⟨hpD, hp1, hp2⟩
    by_cases hR : p.2 ∈ R
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.2, hR, by cases p; simp_all⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hpD, Finset.mem_singleton.mpr hp1, Finset.mem_sdiff.mpr ⟨hp2, hR⟩⟩)
  calc
    (D.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B)).card
        ≤ (D.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B \ R) ∪
            R.image (fun b => (a, b))).card := Finset.card_le_card hsub
    _ ≤ (D.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B \ R)).card +
          (R.image (fun b => (a, b))).card := Finset.card_union_le _ _
    _ ≤ (D.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B \ R)).card + R.card :=
          Nat.add_le_add_left Finset.card_image_le _

lemma pairArcCard_sdiff_singleton (D : Finset (V × V)) (A R : Finset V) (b : V) :
    pairArcCard D A {b} ≤ pairArcCard D (A \ R) {b} + R.card := by
  unfold pairArcCard
  have hsub :
      D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ ({b} : Finset V)) ⊆
        D.filter (fun p => p.1 ∈ A \ R ∧ p.2 ∈ ({b} : Finset V)) ∪
          R.image (fun a => (a, b)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_singleton] at hp
    rcases hp with ⟨hpD, hp1, hp2⟩
    by_cases hR : p.1 ∈ R
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.1, hR, by cases p; simp_all⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hpD, Finset.mem_sdiff.mpr ⟨hp1, hR⟩, Finset.mem_singleton.mpr hp2⟩)
  calc
    (D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ ({b} : Finset V))).card
        ≤ (D.filter (fun p => p.1 ∈ A \ R ∧ p.2 ∈ ({b} : Finset V)) ∪
            R.image (fun a => (a, b))).card := Finset.card_le_card hsub
    _ ≤ (D.filter (fun p => p.1 ∈ A \ R ∧ p.2 ∈ ({b} : Finset V))).card +
          (R.image (fun a => (a, b))).card := Finset.card_union_le _ _
    _ ≤ (D.filter (fun p => p.1 ∈ A \ R ∧ p.2 ∈ ({b} : Finset V))).card + R.card :=
          Nat.add_le_add_left Finset.card_image_le _

lemma badOutLow_card_lt {ε d : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1)
    {D : Finset (V × V)} {A B B' : Finset V}
    (hA_pos : 0 < A.card) (hB'_pos : 0 < B'.card) (hB'_sub : B' ⊆ B)
    (hB'_ge : ε * (B.card : ℝ) ≤ (B'.card : ℝ))
    (hreg : IsEpsDRegular ε d D A B) :
    ((A.filter (fun a => (pairArcCard D {a} B' : ℝ) < (d - 2 * ε) * (B'.card : ℝ))).card : ℝ) <
      ε * (A.card : ℝ) := by
  classical
  set X := A.filter (fun a => (pairArcCard D {a} B' : ℝ) < (d - 2 * ε) * (B'.card : ℝ))
  by_contra hle; push_neg at hle
  have hAposR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_pos
  have hB'posR : (0 : ℝ) < (B'.card : ℝ) := Nat.cast_pos.mpr hB'_pos
  have hXposR : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (mul_pos hε hAposR) hle
  have hXne : X.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hXposR)
  have hregXB' : |pairDensity D A B - pairDensity D X B'| ≤ ε :=
    hreg.1 X B' (Finset.filter_subset _ _) hB'_sub hle hB'_ge
  have hdensXB' : d - 2 * ε ≤ pairDensity D X B' := by
    have h1 := (abs_sub_le_iff.mp hreg.2).2
    have h2 := (abs_sub_le_iff.mp hregXB').1
    linarith
  have hsum_lt : (pairArcCard D X B' : ℝ) < (X.card : ℝ) * ((d - 2 * ε) * (B'.card : ℝ)) := by
    rw [pairArcCard_eq_sum_left, Nat.cast_sum]
    calc ∑ a ∈ X, (pairArcCard D {a} B' : ℝ)
        < ∑ _a ∈ X, (d - 2 * ε) * (B'.card : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hXne (fun a ha => (Finset.mem_filter.mp ha).2)
      _ = (X.card : ℝ) * ((d - 2 * ε) * (B'.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hdens_lt : pairDensity D X B' < d - 2 * ε := by
    unfold pairDensity; rw [div_lt_iff₀ (mul_pos hXposR hB'posR)]; linarith
  linarith

lemma badOutHigh_card_lt {ε d : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {D : Finset (V × V)} {A B : Finset V}
    (hA_pos : 0 < A.card) (hB_pos : 0 < B.card)
    (hreg : IsEpsDRegular ε d D A B) :
    ((A.filter (fun a => (d + 2 * ε) * (B.card : ℝ) < (pairArcCard D {a} B : ℝ))).card : ℝ) <
      ε * (A.card : ℝ) := by
  classical
  set X := A.filter (fun a => (d + 2 * ε) * (B.card : ℝ) < (pairArcCard D {a} B : ℝ))
  by_contra hle; push_neg at hle
  have hAposR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_pos
  have hBposR : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_pos
  have hXposR : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (mul_pos hε hAposR) hle
  have hXne : X.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hXposR)
  have hregXB : |pairDensity D A B - pairDensity D X B| ≤ ε :=
    hreg.1 X B (Finset.filter_subset _ _) (Finset.Subset.refl B) hle (by nlinarith)
  have hdensXB : pairDensity D X B ≤ d + 2 * ε := by
    have h1 := (abs_sub_le_iff.mp hreg.2).1
    have h2 := (abs_sub_le_iff.mp hregXB).2
    linarith
  have hsum_gt : (X.card : ℝ) * ((d + 2 * ε) * (B.card : ℝ)) < (pairArcCard D X B : ℝ) := by
    rw [pairArcCard_eq_sum_left, Nat.cast_sum]
    calc (X.card : ℝ) * ((d + 2 * ε) * (B.card : ℝ))
        = ∑ _a ∈ X, (d + 2 * ε) * (B.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ a ∈ X, (pairArcCard D {a} B : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hXne (fun a ha => (Finset.mem_filter.mp ha).2)
  have hdens_gt : d + 2 * ε < pairDensity D X B := by
    unfold pairDensity; rw [lt_div_iff₀ (mul_pos hXposR hBposR)]; linarith
  linarith

lemma badInLow_card_lt {ε d : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1)
    {D : Finset (V × V)} {A A' B : Finset V}
    (hA'_pos : 0 < A'.card) (hB_pos : 0 < B.card) (hA'_sub : A' ⊆ A)
    (hA'_ge : ε * (A.card : ℝ) ≤ (A'.card : ℝ))
    (hreg : IsEpsDRegular ε d D A B) :
    ((B.filter (fun b => (pairArcCard D A' {b} : ℝ) < (d - 2 * ε) * (A'.card : ℝ))).card : ℝ) <
      ε * (B.card : ℝ) := by
  classical
  set Y := B.filter (fun b => (pairArcCard D A' {b} : ℝ) < (d - 2 * ε) * (A'.card : ℝ))
  by_contra hle; push_neg at hle
  have hA'posR : (0 : ℝ) < (A'.card : ℝ) := Nat.cast_pos.mpr hA'_pos
  have hBposR : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_pos
  have hYposR : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (mul_pos hε hBposR) hle
  have hYne : Y.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hYposR)
  have hregA'Y : |pairDensity D A B - pairDensity D A' Y| ≤ ε :=
    hreg.1 A' Y hA'_sub (Finset.filter_subset _ _) hA'_ge hle
  have hdensA'Y : d - 2 * ε ≤ pairDensity D A' Y := by
    have h1 := (abs_sub_le_iff.mp hreg.2).2
    have h2 := (abs_sub_le_iff.mp hregA'Y).1
    linarith
  have hsum_lt : (pairArcCard D A' Y : ℝ) < (Y.card : ℝ) * ((d - 2 * ε) * (A'.card : ℝ)) := by
    rw [pairArcCard_eq_sum_right, Nat.cast_sum]
    calc ∑ b ∈ Y, (pairArcCard D A' {b} : ℝ)
        < ∑ _b ∈ Y, (d - 2 * ε) * (A'.card : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hYne (fun b hb => (Finset.mem_filter.mp hb).2)
      _ = (Y.card : ℝ) * ((d - 2 * ε) * (A'.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hdens_lt : pairDensity D A' Y < d - 2 * ε := by
    unfold pairDensity; rw [div_lt_iff₀ (mul_pos hA'posR hYposR)]; linarith
  linarith

lemma badInHigh_card_lt {ε d : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {D : Finset (V × V)} {A B : Finset V}
    (hA_pos : 0 < A.card) (hB_pos : 0 < B.card)
    (hreg : IsEpsDRegular ε d D A B) :
    ((B.filter (fun b => (d + 2 * ε) * (A.card : ℝ) < (pairArcCard D A {b} : ℝ))).card : ℝ) <
      ε * (B.card : ℝ) := by
  classical
  set Y := B.filter (fun b => (d + 2 * ε) * (A.card : ℝ) < (pairArcCard D A {b} : ℝ))
  by_contra hle; push_neg at hle
  have hAposR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_pos
  have hBposR : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_pos
  have hYposR : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (mul_pos hε hBposR) hle
  have hYne : Y.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hYposR)
  have hregAY : |pairDensity D A B - pairDensity D A Y| ≤ ε :=
    hreg.1 A Y (Finset.Subset.refl A) (Finset.filter_subset _ _) (by nlinarith) hle
  have hdensAY : pairDensity D A Y ≤ d + 2 * ε := by
    have h1 := (abs_sub_le_iff.mp hreg.2).1
    have h2 := (abs_sub_le_iff.mp hregAY).2
    linarith
  have hsum_gt : (Y.card : ℝ) * ((d + 2 * ε) * (A.card : ℝ)) < (pairArcCard D A Y : ℝ) := by
    rw [pairArcCard_eq_sum_right, Nat.cast_sum]
    calc (Y.card : ℝ) * ((d + 2 * ε) * (A.card : ℝ))
        = ∑ _b ∈ Y, (d + 2 * ε) * (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ b ∈ Y, (pairArcCard D A {b} : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hYne (fun b hb => (Finset.mem_filter.mp hb).2)
  have hdens_gt : d + 2 * ε < pairDensity D A Y := by
    unfold pairDensity; rw [lt_div_iff₀ (mul_pos hAposR hYposR)]; linarith
  linarith

lemma pairArcCard_filter_pairPart (D : Finset (V × V)) (A B X Y : Finset V)
    (hX : X ⊆ A) (hY : Y ⊆ B) :
    pairArcCard (D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ B)) X Y = pairArcCard D X Y := by
  unfold pairArcCard
  congr 1
  ext p
  simp only [Finset.mem_filter]
  tauto

private lemma trimmed_deg_abs_le {ε d epsBal x_full x_trim : ℝ} {M s_half : ℕ}
    (hε_pos : 0 < ε) (hepsBal_lt1 : epsBal < 1) (hd_nonneg : 0 ≤ d) (hd_le1 : d ≤ 1)
    (h2s_le_M : 2 * s_half ≤ M) (hM_pos : (0 : ℝ) < (M : ℝ))
    (hsuper : 2 * ε + 4 * (s_half : ℝ) / (M : ℝ) ≤ epsBal)
    (hgood_lo : (d - 2 * ε) * (M : ℝ) ≤ x_full)
    (hgood_hi : x_full ≤ (d + 2 * ε) * (M : ℝ))
    (hlo : x_full ≤ x_trim + (2 * s_half : ℝ))
    (hhi : x_trim ≤ x_full) :
    |x_trim - d * ((M - 2 * s_half : ℕ) : ℝ)| ≤
      epsBal * ((M - 2 * s_half : ℕ) : ℝ) := by
  have hs_nonneg : (0 : ℝ) ≤ (s_half : ℝ) := Nat.cast_nonneg _
  have hepsBal_pos : 0 < epsBal := by
    have : (0 : ℝ) ≤ 4 * (s_half : ℝ) / (M : ℝ) := by positivity
    linarith
  have hsuperM : 2 * ε * (M : ℝ) + 4 * (s_half : ℝ) ≤ epsBal * (M : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hsuper hM_pos.le
    rw [add_mul, div_mul_cancel₀ _ hM_pos.ne'] at hmul
    linarith
  rw [Nat.cast_sub h2s_le_M]; push_cast
  have hlo_eq : d * ((M : ℝ) - 2 * (s_half : ℝ)) - epsBal * ((M : ℝ) - 2 * (s_half : ℝ)) =
      d * (M : ℝ) - epsBal * (M : ℝ) - d * (2 * (s_half : ℝ)) + epsBal * (2 * (s_half : ℝ)) := by ring
  have hhi_eq : d * ((M : ℝ) - 2 * (s_half : ℝ)) + epsBal * ((M : ℝ) - 2 * (s_half : ℝ)) =
      d * (M : ℝ) + epsBal * (M : ℝ) - (d + epsBal) * (2 * (s_half : ℝ)) := by ring
  have hlo_g : (d - 2 * ε) * (M : ℝ) = d * (M : ℝ) - 2 * ε * (M : ℝ) := by ring
  have hhi_g : (d + 2 * ε) * (M : ℝ) = d * (M : ℝ) + 2 * ε * (M : ℝ) := by ring
  have h4 : 0 ≤ d * (2 * (s_half : ℝ)) := mul_nonneg hd_nonneg (by linarith)
  have h5 : epsBal * (2 * (s_half : ℝ)) ≤ 1 * (2 * (s_half : ℝ)) :=
    mul_le_mul_of_nonneg_right hepsBal_lt1.le (by linarith)
  have h6 : (d + epsBal) * (2 * (s_half : ℝ)) ≤ 2 * (2 * (s_half : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Deleting `2 * s_half` vertices from each side of an `(ε, d)`-regular pair `(A, B)` of
card `M` (avoiding all 4 bad sets) produces an `(epsBal, d)`-superregular pair `(A', B')`
of card `m = M - 2 * s_half`. -/
lemma isSuperregular_of_trimmed {ε d epsBal : ℝ} {M s_half : ℕ}
    (hε_pos : 0 < ε) (hepsBal_lt1 : epsBal < 1) (hd_nonneg : 0 ≤ d) (hd_le1 : d ≤ 1)
    (hm_pos : 1 ≤ M - 2 * s_half)
    (hsuper : 2 * ε + 4 * (s_half : ℝ) / (M : ℝ) ≤ epsBal)
    {D : Finset (V × V)} {A B A' B' : Finset V}
    (hA : A.card = M) (hB : B.card = M)
    (hA'sub : A' ⊆ A) (hB'sub : B' ⊆ B)
    (hA'card : A'.card = M - 2 * s_half) (hB'card : B'.card = M - 2 * s_half)
    (hreg : IsEpsDRegular ε d D A B)
    (hgoodA : ∀ a ∈ A', (d - 2 * ε) * (M : ℝ) ≤ (pairArcCard D {a} B : ℝ) ∧
      (pairArcCard D {a} B : ℝ) ≤ (d + 2 * ε) * (M : ℝ))
    (hgoodB : ∀ b ∈ B', (d - 2 * ε) * (M : ℝ) ≤ (pairArcCard D A {b} : ℝ) ∧
      (pairArcCard D A {b} : ℝ) ≤ (d + 2 * ε) * (M : ℝ)) :
    IsSuperregular epsBal d (D.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')) A' B' := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h2s_le_M : 2 * s_half ≤ M := by omega
  have h4s_lt_M : 4 * (s_half : ℝ) < (M : ℝ) := by
    have h1 : 4 * (s_half : ℝ) / (M : ℝ) < 1 := by linarith
    exact (div_lt_one hM_pos).mp h1
  have hm_ge_half : (M : ℝ) / 2 ≤ ((M - 2 * s_half : ℕ) : ℝ) := by
    rw [Nat.cast_sub h2s_le_M]; push_cast; linarith
  have h2ε_le_eps : 2 * ε ≤ epsBal := by
    have : 0 ≤ 4 * (s_half : ℝ) / (M : ℝ) := by positivity
    linarith
  have hεM_le_m : ε * (M : ℝ) ≤ ((M - 2 * s_half : ℕ) : ℝ) := by
    have hε_half : ε ≤ 1 / 2 := by linarith
    nlinarith
  have hA'B'_dens : |pairDensity D A B - pairDensity D A' B'| ≤ ε := by
    apply hreg.1 A' B' hA'sub hB'sub
    · rw [hA, hA'card]; exact hεM_le_m
    · rw [hB, hB'card]; exact hεM_le_m
  have hD_eq : ∀ X Y, X ⊆ A' → Y ⊆ B' →
      pairDensity (D.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')) X Y = pairDensity D X Y := by
    intro X Y hX hY
    unfold pairDensity
    rw [pairArcCard_filter_pairPart D A' B' X Y hX hY]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro X Y hX hY hXcard hYcard
    rw [hD_eq A' B' (Finset.Subset.refl _) (Finset.Subset.refl _), hD_eq X Y hX hY]
    have hXge : ε * (A.card : ℝ) ≤ (X.card : ℝ) := by
      rw [hA]; rw [hA'card] at hXcard
      have : ε * (M : ℝ) ≤ epsBal * ((M - 2 * s_half : ℕ) : ℝ) := by nlinarith
      linarith
    have hYge : ε * (B.card : ℝ) ≤ (Y.card : ℝ) := by
      rw [hB]; rw [hB'card] at hYcard
      have : ε * (M : ℝ) ≤ epsBal * ((M - 2 * s_half : ℕ) : ℝ) := by nlinarith
      linarith
    have hXY : |pairDensity D A B - pairDensity D X Y| ≤ ε :=
      hreg.1 X Y (hX.trans hA'sub) (hY.trans hB'sub) hXge hYge
    have htri : |pairDensity D A' B' - pairDensity D X Y| ≤
        |pairDensity D A' B' - pairDensity D A B| + |pairDensity D A B - pairDensity D X Y| :=
      abs_sub_le _ _ _
    rw [abs_sub_comm (pairDensity D A' B') (pairDensity D A B)] at htri
    linarith
  · rw [hD_eq A' B' (Finset.Subset.refl _) (Finset.Subset.refl _)]
    have htri : |pairDensity D A' B' - d| ≤
        |pairDensity D A' B' - pairDensity D A B| + |pairDensity D A B - d| :=
      abs_sub_le _ _ _
    rw [abs_sub_comm (pairDensity D A' B') (pairDensity D A B)] at htri
    have := hreg.2
    linarith
  · intro a ha
    rw [pairArcCard_filter_pairPart D A' B' {a} B' (Finset.singleton_subset_iff.mpr ha) (Finset.Subset.refl _)]
    rw [hB'card]
    have hga := hgoodA a ha
    have hsdiff_card : (B \ B').card = 2 * s_half := by
      rw [Finset.card_sdiff hB'sub, hB, hB'card]; omega
    have hlo_nat : pairArcCard D {a} B ≤ pairArcCard D {a} B' + (B \ B').card := by
      have h1 := pairArcCard_singleton_sdiff D a B (B \ B')
      rwa [Finset.sdiff_sdiff_eq_self hB'sub] at h1
    have hhi_nat : pairArcCard D {a} B' ≤ pairArcCard D {a} B :=
      pairArcCard_mono_right D {a} B' B hB'sub
    have hloR : (pairArcCard D {a} B : ℝ) ≤ (pairArcCard D {a} B' : ℝ) + (2 * s_half : ℝ) := by
      have : (pairArcCard D {a} B : ℝ) ≤ (pairArcCard D {a} B' : ℝ) + ((B \ B').card : ℝ) := by
        exact_mod_cast hlo_nat
      rw [hsdiff_card] at this; push_cast at this; linarith
    have hhiR : (pairArcCard D {a} B' : ℝ) ≤ (pairArcCard D {a} B : ℝ) := by exact_mod_cast hhi_nat
    exact trimmed_deg_abs_le hε_pos hepsBal_lt1 hd_nonneg hd_le1 h2s_le_M hM_pos hsuper
      hga.1 hga.2 hloR hhiR
  · intro b hb
    rw [pairArcCard_filter_pairPart D A' B' A' {b} (Finset.Subset.refl _) (Finset.singleton_subset_iff.mpr hb)]
    rw [hA'card]
    have hgb := hgoodB b hb
    have hsdiff_card : (A \ A').card = 2 * s_half := by
      rw [Finset.card_sdiff hA'sub, hA, hA'card]; omega
    have hlo_nat : pairArcCard D A {b} ≤ pairArcCard D A' {b} + (A \ A').card := by
      have h1 := pairArcCard_sdiff_singleton D A (A \ A') b
      rwa [Finset.sdiff_sdiff_eq_self hA'sub] at h1
    have hhi_nat : pairArcCard D A' {b} ≤ pairArcCard D A {b} :=
      pairArcCard_mono_left D A' A {b} hA'sub
    have hloR : (pairArcCard D A {b} : ℝ) ≤ (pairArcCard D A' {b} : ℝ) + (2 * s_half : ℝ) := by
      have : (pairArcCard D A {b} : ℝ) ≤ (pairArcCard D A' {b} : ℝ) + ((A \ A').card : ℝ) := by
        exact_mod_cast hlo_nat
      rw [hsdiff_card] at this; push_cast at this; linarith
    have hhiR : (pairArcCard D A' {b} : ℝ) ≤ (pairArcCard D A {b} : ℝ) := by exact_mod_cast hhi_nat
    exact trimmed_deg_abs_le hε_pos hepsBal_lt1 hd_nonneg hd_le1 h2s_le_M hM_pos hsuper
      hgb.1 hgb.2 hloR hhiR

lemma exists_subset_of_card_le {S U : Finset V} {s : ℕ}
    (hUS : U ⊆ S) (hUs : U.card ≤ s) (hsS : s ≤ S.card) :
    ∃ R : Finset V, U ⊆ R ∧ R ⊆ S ∧ R.card = s := by
  have hcard : s - U.card ≤ (S \ U).card := by
    rw [Finset.card_sdiff hUS]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨U ∪ T, Finset.subset_union_left, Finset.union_subset hUS (hTsub.trans Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hTsub), hTcard]
  omega

/-- Markov inequality on a finite set `S` over `Fin rp` bad sets. -/
lemma markov_bad_card_le {rp : ℕ} {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (S : Finset V) (B : Fin rp → Finset V)
    (hB : ∀ i : Fin rp, ((S ∩ B i).card : ℝ) ≤ C) :
    ((S.filter (fun v => Nat.floor (δ * (rp : ℝ)) <
      (Finset.univ.filter (fun i : Fin rp => v ∈ B i)).card)).card : ℝ) ≤ C / δ := by
  classical
  set T := S.filter (fun v => Nat.floor (δ * (rp : ℝ)) <
    (Finset.univ.filter (fun i : Fin rp => v ∈ B i)).card)
  have hsum_le : ∑ v ∈ T, ((Finset.univ.filter (fun i : Fin rp => v ∈ B i)).card : ℝ) ≤
      (rp : ℝ) * C := by
    calc ∑ v ∈ T, ((Finset.univ.filter (fun i : Fin rp => v ∈ B i)).card : ℝ)
        ≤ ∑ v ∈ S, ((Finset.univ.filter (fun i : Fin rp => v ∈ B i)).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = ∑ i : Fin rp, ((S ∩ B i).card : ℝ) := by
          have hnat : ∑ v ∈ S, (Finset.univ.filter (fun i : Fin rp => v ∈ B i)).card =
              ∑ i : Fin rp, (S ∩ B i).card := by
            simp_rw [Finset.card_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
          exact_mod_cast hnat
      _ ≤ ∑ _i : Fin rp, C := Finset.sum_le_sum (fun i _ => hB i)
      _ = (rp : ℝ) * C := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_ge : (T.card : ℝ) * (δ * (rp : ℝ)) ≤
      ∑ v ∈ T, ((Finset.univ.filter (fun i : Fin rp => v ∈ B i)).card : ℝ) := by
    calc (T.card : ℝ) * (δ * (rp : ℝ))
        = ∑ _v ∈ T, (δ * (rp : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ T, ((Finset.univ.filter (fun i : Fin rp => v ∈ B i)).card : ℝ) := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          have hgt : Nat.floor (δ * (rp : ℝ)) + 1 ≤
              (Finset.univ.filter (fun i : Fin rp => v ∈ B i)).card :=
            Nat.succ_le_of_lt (Finset.mem_filter.mp hv).2
          have hgtR : ((Nat.floor (δ * (rp : ℝ)) : ℝ) + 1) ≤
              ((Finset.univ.filter (fun i : Fin rp => v ∈ B i)).card : ℝ) := by
            exact_mod_cast hgt
          have hfl : δ * (rp : ℝ) < (Nat.floor (δ * (rp : ℝ)) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          linarith
  by_cases hrp0 : rp = 0
  · subst hrp0
    have hT0 : T = ∅ := by
      ext v; simp [T]
    rw [hT0, Finset.card_empty, Nat.cast_zero]
    exact div_nonneg hC hδ.le
  · have hrp_pos : (0 : ℝ) < (rp : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrp0)
    rw [le_div_iff₀ hδ]
    have h1 : (T.card : ℝ) * δ * (rp : ℝ) ≤ C * (rp : ℝ) := by linarith
    exact le_of_mul_le_mul_right h1 hrp_pos

end PairHelpers

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.TrimSuperreg
