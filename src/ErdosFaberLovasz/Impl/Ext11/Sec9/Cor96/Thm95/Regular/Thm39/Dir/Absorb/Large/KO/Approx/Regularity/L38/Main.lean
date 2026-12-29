import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux

/-!
# Lemma 3.8 of Osthus–Staden (fixed for two-sided superregularity)

Proves `ErdosFaberLovasz.Specs.Thm39DirKoApproxAux.Lemma38FixedStatement`:
given a cyclic chain of `(ε, γ)`-regular pairs `(Vc i, Vc (i + 1))` of equal size
`m ≥ 3` (with `0 < ε`, `10 * ε ≤ γ ≤ 1`), deleting `s = ⌊4 * ε * m⌋` vertices from
each cluster (containing all vertices with out-degree to the next cluster or in-degree
from the previous cluster outside `[(γ - 2ε) m, (γ + 2ε) m]`) yields equal-size
subclusters `V' i ⊆ Vc i` of size `mp = m - s ≥ (1 - 4ε) m` forming a cyclic chain
of `(12ε, γ)`-superregular pairs in `D' = D`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.L38

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux

section Helpers

private def cycPred {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.1 + k - 1) % k, Nat.mod_lt _ hk⟩

private lemma cycSucc_cycPred {k : ℕ} (hk : 0 < k) (i : Fin k) :
    cycSucc hk (cycPred hk i) = i := by
  ext
  simp only [cycSucc, cycPred]
  by_cases hi : i.1 = 0
  · rw [hi, zero_add]
    have hk1 : k - 1 < k := by omega
    rw [Nat.mod_eq_of_lt hk1]
    have : k - 1 + 1 = k := by omega
    rw [this, Nat.mod_self]
  · have h1 : i.1 + k - 1 = (i.1 - 1) + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < k)]
    have h2 : i.1 - 1 + 1 = i.1 := by omega
    rw [h2, Nat.mod_eq_of_lt i.2]

private lemma cycPred_cycSucc {k : ℕ} (hk : 0 < k) (i : Fin k) :
    cycPred hk (cycSucc hk i) = i := by
  ext
  simp only [cycSucc, cycPred]
  by_cases hi : i.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hi]
    have h1 : i.1 + 1 + k - 1 = i.1 + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  · have h1 : i.1 + 1 = k := by omega
    rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
    omega

private lemma pairArcCard_eq_sum_left {V : Type} [DecidableEq V]
    (D : Finset (V × V)) (A B : Finset V) :
    pairArcCard D A B = ∑ a ∈ A, pairArcCard D {a} B := by
  unfold pairArcCard
  have hEq :
      D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ B) =
        A.biUnion (fun a => D.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨hpD, hp1, hp2⟩
      exact ⟨p.1, hp1, hpD, rfl, hp2⟩
    · rintro ⟨a, haA, hpD, rfl, hp2⟩
      exact ⟨hpD, haA, hp2⟩
  rw [hEq, Finset.card_biUnion]
  intro a _ b _ hab
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_filter, Finset.mem_singleton] at hp1 hp2
  exact hab (hp1.2.1.symm.trans hp2.2.1)

private lemma pairArcCard_eq_sum_right {V : Type} [DecidableEq V]
    (D : Finset (V × V)) (A B : Finset V) :
    pairArcCard D A B = ∑ b ∈ B, pairArcCard D A {b} := by
  unfold pairArcCard
  have hEq :
      D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ B) =
        B.biUnion (fun b => D.filter (fun p => p.1 ∈ A ∧ p.2 ∈ ({b} : Finset V))) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨hpD, hp1, hp2⟩
      exact ⟨p.2, hp2, hpD, hp1, rfl⟩
    · rintro ⟨b, hbB, hpD, hp1, rfl⟩
      exact ⟨hpD, hp1, hbB⟩
  rw [hEq, Finset.card_biUnion]
  intro a _ b _ hab
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_filter, Finset.mem_singleton] at hp1 hp2
  exact hab (hp1.2.2.symm.trans hp2.2.2)

private lemma pairArcCard_mono_right {V : Type} [DecidableEq V]
    (D : Finset (V × V)) (A B₁ B₂ : Finset V) (hB : B₁ ⊆ B₂) :
    pairArcCard D A B₁ ≤ pairArcCard D A B₂ := by
  unfold pairArcCard
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, hB hp.2.2⟩

private lemma pairArcCard_mono_left {V : Type} [DecidableEq V]
    (D : Finset (V × V)) (A₁ A₂ B : Finset V) (hA : A₁ ⊆ A₂) :
    pairArcCard D A₁ B ≤ pairArcCard D A₂ B := by
  unfold pairArcCard
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hA hp.2.1, hp.2.2⟩

private lemma pairArcCard_singleton_sdiff {V : Type} [DecidableEq V]
    (D : Finset (V × V)) (a : V) (B R : Finset V) :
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

private lemma pairArcCard_sdiff_singleton {V : Type} [DecidableEq V]
    (D : Finset (V × V)) (A R : Finset V) (b : V) :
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

private lemma badOutLow_card_lt {V : Type} [Fintype V] [DecidableEq V]
    {ε γ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {m : ℕ} (hm : 0 < m)
    {D : Finset (V × V)} {A B : Finset V}
    (hA : A.card = m) (hB : B.card = m)
    (hreg : IsEpsDRegular ε γ D A B) :
    ((A.filter (fun a => (pairArcCard D {a} B : ℝ) < (γ - 2 * ε) * (m : ℝ))).card : ℝ) <
      ε * (m : ℝ) := by
  set X := A.filter (fun a => (pairArcCard D {a} B : ℝ) < (γ - 2 * ε) * (m : ℝ))
  by_contra hle
  push_neg at hle
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (by positivity) hle
  have hX_ne : X.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hX_pos)
  have hregXB : |pairDensity D A B - pairDensity D X B| ≤ ε := by
    apply hreg.1 X B (Finset.filter_subset _ _) (Finset.Subset.refl B)
    · simpa [hA] using hle
    · rw [hB]; nlinarith
  have hdensXB : γ - 2 * ε ≤ pairDensity D X B := by
    have h1 := (abs_sub_le_iff.mp hreg.2).2
    have h2 := (abs_sub_le_iff.mp hregXB).1
    linarith
  have hsum_lt : (pairArcCard D X B : ℝ) < (X.card : ℝ) * ((γ - 2 * ε) * (m : ℝ)) := by
    rw [pairArcCard_eq_sum_left, Nat.cast_sum]
    calc
      ∑ a ∈ X, (pairArcCard D {a} B : ℝ)
          < ∑ _a ∈ X, (γ - 2 * ε) * (m : ℝ) := by
            apply Finset.sum_lt_sum_of_nonempty hX_ne
            intro a ha
            exact (Finset.mem_filter.mp ha).2
      _ = (X.card : ℝ) * ((γ - 2 * ε) * (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hdens_lt : pairDensity D X B < γ - 2 * ε := by
    unfold pairDensity
    rw [hB, div_lt_iff₀ (mul_pos hX_pos hm_pos)]
    linarith
  linarith

private lemma badOutHigh_card_lt {V : Type} [Fintype V] [DecidableEq V]
    {ε γ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {m : ℕ} (hm : 0 < m)
    {D : Finset (V × V)} {A B : Finset V}
    (hA : A.card = m) (hB : B.card = m)
    (hreg : IsEpsDRegular ε γ D A B) :
    ((A.filter (fun a => (γ + 2 * ε) * (m : ℝ) < (pairArcCard D {a} B : ℝ))).card : ℝ) <
      ε * (m : ℝ) := by
  set X := A.filter (fun a => (γ + 2 * ε) * (m : ℝ) < (pairArcCard D {a} B : ℝ))
  by_contra hle
  push_neg at hle
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (by positivity) hle
  have hX_ne : X.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hX_pos)
  have hregXB : |pairDensity D A B - pairDensity D X B| ≤ ε := by
    apply hreg.1 X B (Finset.filter_subset _ _) (Finset.Subset.refl B)
    · simpa [hA] using hle
    · rw [hB]; nlinarith
  have hdensXB : pairDensity D X B ≤ γ + 2 * ε := by
    have h1 := (abs_sub_le_iff.mp hreg.2).1
    have h2 := (abs_sub_le_iff.mp hregXB).2
    linarith
  have hsum_gt : (X.card : ℝ) * ((γ + 2 * ε) * (m : ℝ)) < (pairArcCard D X B : ℝ) := by
    rw [pairArcCard_eq_sum_left, Nat.cast_sum]
    calc
      (X.card : ℝ) * ((γ + 2 * ε) * (m : ℝ))
          = ∑ _a ∈ X, (γ + 2 * ε) * (m : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ a ∈ X, (pairArcCard D {a} B : ℝ) := by
            apply Finset.sum_lt_sum_of_nonempty hX_ne
            intro a ha
            exact (Finset.mem_filter.mp ha).2
  have hdens_gt : γ + 2 * ε < pairDensity D X B := by
    unfold pairDensity
    rw [hB, lt_div_iff₀ (mul_pos hX_pos hm_pos)]
    linarith
  linarith

private lemma badInLow_card_lt {V : Type} [Fintype V] [DecidableEq V]
    {ε γ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {m : ℕ} (hm : 0 < m)
    {D : Finset (V × V)} {A B : Finset V}
    (hA : A.card = m) (hB : B.card = m)
    (hreg : IsEpsDRegular ε γ D A B) :
    ((B.filter (fun b => (pairArcCard D A {b} : ℝ) < (γ - 2 * ε) * (m : ℝ))).card : ℝ) <
      ε * (m : ℝ) := by
  set Y := B.filter (fun b => (pairArcCard D A {b} : ℝ) < (γ - 2 * ε) * (m : ℝ))
  by_contra hle
  push_neg at hle
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hY_pos : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (by positivity) hle
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hY_pos)
  have hregAY : |pairDensity D A B - pairDensity D A Y| ≤ ε := by
    apply hreg.1 A Y (Finset.Subset.refl A) (Finset.filter_subset _ _)
    · rw [hA]; nlinarith
    · simpa [hB] using hle
  have hdensAY : γ - 2 * ε ≤ pairDensity D A Y := by
    have h1 := (abs_sub_le_iff.mp hreg.2).2
    have h2 := (abs_sub_le_iff.mp hregAY).1
    linarith
  have hsum_lt : (pairArcCard D A Y : ℝ) < (Y.card : ℝ) * ((γ - 2 * ε) * (m : ℝ)) := by
    rw [pairArcCard_eq_sum_right, Nat.cast_sum]
    calc
      ∑ b ∈ Y, (pairArcCard D A {b} : ℝ)
          < ∑ _b ∈ Y, (γ - 2 * ε) * (m : ℝ) := by
            apply Finset.sum_lt_sum_of_nonempty hY_ne
            intro b hb
            exact (Finset.mem_filter.mp hb).2
      _ = (Y.card : ℝ) * ((γ - 2 * ε) * (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hdens_lt : pairDensity D A Y < γ - 2 * ε := by
    unfold pairDensity
    rw [hA, div_lt_iff₀ (mul_pos hm_pos hY_pos)]
    linarith
  linarith

private lemma badInHigh_card_lt {V : Type} [Fintype V] [DecidableEq V]
    {ε γ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {m : ℕ} (hm : 0 < m)
    {D : Finset (V × V)} {A B : Finset V}
    (hA : A.card = m) (hB : B.card = m)
    (hreg : IsEpsDRegular ε γ D A B) :
    ((B.filter (fun b => (γ + 2 * ε) * (m : ℝ) < (pairArcCard D A {b} : ℝ))).card : ℝ) <
      ε * (m : ℝ) := by
  set Y := B.filter (fun b => (γ + 2 * ε) * (m : ℝ) < (pairArcCard D A {b} : ℝ))
  by_contra hle
  push_neg at hle
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hY_pos : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (by positivity) hle
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hY_pos)
  have hregAY : |pairDensity D A B - pairDensity D A Y| ≤ ε := by
    apply hreg.1 A Y (Finset.Subset.refl A) (Finset.filter_subset _ _)
    · rw [hA]; nlinarith
    · simpa [hB] using hle
  have hdensAY : pairDensity D A Y ≤ γ + 2 * ε := by
    have h1 := (abs_sub_le_iff.mp hreg.2).1
    have h2 := (abs_sub_le_iff.mp hregAY).2
    linarith
  have hsum_gt : (Y.card : ℝ) * ((γ + 2 * ε) * (m : ℝ)) < (pairArcCard D A Y : ℝ) := by
    rw [pairArcCard_eq_sum_right, Nat.cast_sum]
    calc
      (Y.card : ℝ) * ((γ + 2 * ε) * (m : ℝ))
          = ∑ _b ∈ Y, (γ + 2 * ε) * (m : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ b ∈ Y, (pairArcCard D A {b} : ℝ) := by
            apply Finset.sum_lt_sum_of_nonempty hY_ne
            intro b hb
            exact (Finset.mem_filter.mp hb).2
  have hdens_gt : γ + 2 * ε < pairDensity D A Y := by
    unfold pairDensity
    rw [hA, lt_div_iff₀ (mul_pos hm_pos hY_pos)]
    linarith
  linarith

end Helpers

/-- Proof of `Lemma38FixedStatement`. -/
theorem lemma38_fixed : Lemma38FixedStatement := by
  intro ε γ hε h10ε hγ1
  refine ⟨3, le_rfl, ?_⟩
  intro k m hk hm3 V _ _ D Vc hVc_card _hVc_disj hVc_reg
  classical
  have hε10 : ε ≤ 1 / 10 := by linarith
  have hε1 : ε ≤ 1 := by linarith
  have hγ0 : 0 ≤ γ := by linarith
  have hm_pos : 0 < m := by omega
  set s : ℕ := Nat.floor (4 * ε * (m : ℝ))
  have hs_le_real : (s : ℝ) ≤ 4 * ε * (m : ℝ) := Nat.floor_le (by positivity)
  have hs_le_twofifths : (s : ℝ) ≤ (2 / 5 : ℝ) * (m : ℝ) := by
    have h1 : 4 * ε * (m : ℝ) ≤ (2 / 5 : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
    linarith
  have hs_le_m : s ≤ m := by
    have hreal : (s : ℝ) ≤ (m : ℝ) := by
      have : (2 / 5 : ℝ) * (m : ℝ) ≤ (m : ℝ) :=
        mul_le_of_le_one_left (Nat.cast_nonneg m) (by norm_num)
      linarith
    exact_mod_cast hreal
  set badOutLow : Fin k → Finset V := fun i =>
    (Vc i).filter (fun a => (pairArcCard D {a} (Vc (cycSucc hk i)) : ℝ) < (γ - 2 * ε) * (m : ℝ))
  set badOutHigh : Fin k → Finset V := fun i =>
    (Vc i).filter (fun a => (γ + 2 * ε) * (m : ℝ) < (pairArcCard D {a} (Vc (cycSucc hk i)) : ℝ))
  set badInLow : Fin k → Finset V := fun i =>
    (Vc i).filter (fun b => (pairArcCard D (Vc (cycPred hk i)) {b} : ℝ) < (γ - 2 * ε) * (m : ℝ))
  set badInHigh : Fin k → Finset V := fun i =>
    (Vc i).filter (fun b => (γ + 2 * ε) * (m : ℝ) < (pairArcCard D (Vc (cycPred hk i)) {b} : ℝ))
  set bad : Fin k → Finset V := fun i =>
    (badOutLow i ∪ badOutHigh i) ∪ (badInLow i ∪ badInHigh i)
  have hbad_sub : ∀ i : Fin k, bad i ⊆ Vc i := fun i =>
    Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hbad_card : ∀ i : Fin k, (bad i).card ≤ s := by
    intro i
    have h1 : ((badOutLow i).card : ℝ) < ε * (m : ℝ) :=
      badOutLow_card_lt hε hε1 hm_pos (hVc_card i) (hVc_card (cycSucc hk i)) (hVc_reg i)
    have h2 : ((badOutHigh i).card : ℝ) < ε * (m : ℝ) :=
      badOutHigh_card_lt hε hε1 hm_pos (hVc_card i) (hVc_card (cycSucc hk i)) (hVc_reg i)
    have hreg_pred : IsEpsDRegular ε γ D (Vc (cycPred hk i)) (Vc i) := by
      simpa [cycSucc_cycPred hk i] using hVc_reg (cycPred hk i)
    have h3 : ((badInLow i).card : ℝ) < ε * (m : ℝ) :=
      badInLow_card_lt hε hε1 hm_pos (hVc_card (cycPred hk i)) (hVc_card i) hreg_pred
    have h4 : ((badInHigh i).card : ℝ) < ε * (m : ℝ) :=
      badInHigh_card_lt hε hε1 hm_pos (hVc_card (cycPred hk i)) (hVc_card i) hreg_pred
    have hcard_le : (bad i).card ≤
        ((badOutLow i).card + (badOutHigh i).card) +
          ((badInLow i).card + (badInHigh i).card) := by
      calc
        (bad i).card ≤ (badOutLow i ∪ badOutHigh i).card + (badInLow i ∪ badInHigh i).card :=
          Finset.card_union_le _ _
        _ ≤ ((badOutLow i).card + (badOutHigh i).card) +
              ((badInLow i).card + (badInHigh i).card) :=
          Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
    have hcard_leR : ((bad i).card : ℝ) ≤
        ((badOutLow i).card : ℝ) + ((badOutHigh i).card : ℝ) +
          ((badInLow i).card : ℝ) + ((badInHigh i).card : ℝ) := by
      have : ((bad i).card : ℝ) ≤
          ((((badOutLow i).card + (badOutHigh i).card) +
            ((badInLow i).card + (badInHigh i).card) : ℕ) : ℝ) := by
        exact_mod_cast hcard_le
      push_cast at this
      linarith
    exact Nat.le_floor (by linarith)
  have hex_rm : ∀ i : Fin k, ∃ rm : Finset V, bad i ⊆ rm ∧ rm ⊆ Vc i ∧ rm.card = s := by
    intro i
    have hdiff_card : s - (bad i).card ≤ (Vc i \ bad i).card := by
      rw [Finset.card_sdiff (hbad_sub i), hVc_card i]
      have := hbad_card i
      omega
    obtain ⟨extra, hextra_sub, hextra_card⟩ := Finset.exists_subset_card_eq hdiff_card
    refine ⟨bad i ∪ extra, Finset.subset_union_left, ?_, ?_⟩
    · exact Finset.union_subset (hbad_sub i)
        (Finset.Subset.trans hextra_sub Finset.sdiff_subset)
    · have hdisj : Disjoint (bad i) extra :=
        Finset.disjoint_of_subset_right hextra_sub disjoint_sdiff_self_right
      rw [Finset.card_union_of_disjoint hdisj, hextra_card]
      have := hbad_card i
      omega
  choose rm hbad_rm hrm_sub hrm_card using hex_rm
  set mp : ℕ := m - s
  set V' : Fin k → Finset V := fun i => Vc i \ rm i
  have hmp_real : (mp : ℝ) = (m : ℝ) - (s : ℝ) := Nat.cast_sub hs_le_m
  have hmp_ge_threefifths : (3 / 5 : ℝ) * (m : ℝ) ≤ (mp : ℝ) := by linarith
  have hV'_card : ∀ i : Fin k, (V' i).card = mp := by
    intro i
    rw [Finset.card_sdiff (hrm_sub i), hVc_card i, hrm_card i]
  refine ⟨mp, V', D, ?_, ?_, fun i => Finset.sdiff_subset, hV'_card, Finset.Subset.refl D, ?_⟩
  · linarith
  · have : mp ≤ m := Nat.sub_le m s
    exact_mod_cast this
  · intro i
    set j : Fin k := cycSucc hk i
    have hpred : cycPred hk j = i := cycPred_cycSucc hk i
    have hreg := hVc_reg i
    have hεm_le_mp : ε * (m : ℝ) ≤ (mp : ℝ) := by
      have h1 : ε * (m : ℝ) ≤ (3 / 5 : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
      linarith
    have hεm_le_12εmp : ε * (m : ℝ) ≤ 12 * ε * (mp : ℝ) := by
      have h1 : 12 * ε * ((3 / 5 : ℝ) * (m : ℝ)) ≤ 12 * ε * (mp : ℝ) :=
        mul_le_mul_of_nonneg_left hmp_ge_threefifths (by linarith)
      have h2 : ε * (m : ℝ) ≤ 12 * ε * ((3 / 5 : ℝ) * (m : ℝ)) := by
        have : ε * (m : ℝ) ≤ (36 / 5 * ε) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
        linarith
      linarith
    have hbase : |pairDensity D (Vc i) (Vc j) - pairDensity D (V' i) (V' j)| ≤ ε := by
      apply hreg.1 (V' i) (V' j) Finset.sdiff_subset Finset.sdiff_subset
      · rw [hVc_card i, hV'_card i]; exact hεm_le_mp
      · rw [hVc_card j, hV'_card j]; exact hεm_le_mp
    have h6εm_le_12εmp : 6 * ε * (m : ℝ) ≤ 12 * ε * (mp : ℝ) := by
      have h1 : 12 * ε * ((3 / 5 : ℝ) * (m : ℝ)) ≤ 12 * ε * (mp : ℝ) :=
        mul_le_mul_of_nonneg_left hmp_ge_threefifths (by linarith)
      have h2 : 6 * ε * (m : ℝ) ≤ 12 * ε * ((3 / 5 : ℝ) * (m : ℝ)) := by
        have : (6 * ε) * (m : ℝ) ≤ (36 / 5 * ε) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
        linarith
      linarith
    have hγs_le : γ * (s : ℝ) ≤ (s : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg s) hγ1
    have hγs_nonneg : 0 ≤ γ * (s : ℝ) :=
      mul_nonneg hγ0 (Nat.cast_nonneg s)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · -- IsEpsRegular (12 * ε) D (V' i) (V' j)
      intro X Y hX hY hXc hYc
      have hXY : |pairDensity D (Vc i) (Vc j) - pairDensity D X Y| ≤ ε := by
        apply hreg.1 X Y (Finset.Subset.trans hX Finset.sdiff_subset)
          (Finset.Subset.trans hY Finset.sdiff_subset)
        · rw [hVc_card i]
          rw [hV'_card i] at hXc
          linarith
        · rw [hVc_card j]
          rw [hV'_card j] at hYc
          linarith
      have htri :
          |pairDensity D (V' i) (V' j) - pairDensity D X Y| ≤
            |pairDensity D (Vc i) (Vc j) - pairDensity D (V' i) (V' j)| +
              |pairDensity D (Vc i) (Vc j) - pairDensity D X Y| := by
        rw [abs_sub_comm (pairDensity D (Vc i) (Vc j)) (pairDensity D (V' i) (V' j))]
        exact abs_sub_le _ _ _
      linarith
    · -- |pairDensity D (V' i) (V' j) - γ| ≤ 12 * ε
      have htri :
          |pairDensity D (V' i) (V' j) - γ| ≤
            |pairDensity D (Vc i) (Vc j) - pairDensity D (V' i) (V' j)| +
              |pairDensity D (Vc i) (Vc j) - γ| := by
        rw [abs_sub_comm (pairDensity D (Vc i) (Vc j)) (pairDensity D (V' i) (V' j))]
        exact abs_sub_le _ _ _
      linarith [hreg.2]
    · -- Out-degree bound for a ∈ V' i
      intro a ha
      rw [hV'_card j]
      have ha_in : a ∈ Vc i := (Finset.mem_sdiff.mp ha).1
      have ha_nrm : a ∉ rm i := (Finset.mem_sdiff.mp ha).2
      have ha_nbadL : a ∉ badOutLow i := fun h =>
        ha_nrm (hbad_rm i (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have ha_nbadH : a ∉ badOutHigh i := fun h =>
        ha_nrm (hbad_rm i (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hlow : (γ - 2 * ε) * (m : ℝ) ≤ (pairArcCard D {a} (Vc j) : ℝ) := by
        by_contra hlt
        push_neg at hlt
        exact ha_nbadL (Finset.mem_filter.mpr ⟨ha_in, hlt⟩)
      have hhigh : (pairArcCard D {a} (Vc j) : ℝ) ≤ (γ + 2 * ε) * (m : ℝ) := by
        by_contra hlt
        push_neg at hlt
        exact ha_nbadH (Finset.mem_filter.mpr ⟨ha_in, hlt⟩)
      have hmono : (pairArcCard D {a} (V' j) : ℝ) ≤ (pairArcCard D {a} (Vc j) : ℝ) := by
        exact_mod_cast pairArcCard_mono_right D {a} (V' j) (Vc j) Finset.sdiff_subset
      have hsdiff : (pairArcCard D {a} (Vc j) : ℝ) ≤ (pairArcCard D {a} (V' j) : ℝ) + (s : ℝ) := by
        have h := pairArcCard_singleton_sdiff D a (Vc j) (rm j)
        rw [hrm_card j] at h
        exact_mod_cast h
      have hγm : γ * (m : ℝ) = γ * (mp : ℝ) + γ * (s : ℝ) := by
        rw [hmp_real]; ring
      rw [abs_sub_le_iff]
      constructor <;> linarith
    · -- In-degree bound for b ∈ V' j
      intro b hb
      rw [hV'_card i]
      have hb_in : b ∈ Vc j := (Finset.mem_sdiff.mp hb).1
      have hb_nrm : b ∉ rm j := (Finset.mem_sdiff.mp hb).2
      have hb_nbadL : b ∉ badInLow j := fun h =>
        hb_nrm (hbad_rm j (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
      have hb_nbadH : b ∉ badInHigh j := fun h =>
        hb_nrm (hbad_rm j (Finset.mem_union_right _ (Finset.mem_union_right _ h)))
      have hlow : (γ - 2 * ε) * (m : ℝ) ≤ (pairArcCard D (Vc i) {b} : ℝ) := by
        by_contra hlt
        push_neg at hlt
        exact hb_nbadL (Finset.mem_filter.mpr ⟨hb_in, by simpa [hpred] using hlt⟩)
      have hhigh : (pairArcCard D (Vc i) {b} : ℝ) ≤ (γ + 2 * ε) * (m : ℝ) := by
        by_contra hlt
        push_neg at hlt
        exact hb_nbadH (Finset.mem_filter.mpr ⟨hb_in, by simpa [hpred] using hlt⟩)
      have hmono : (pairArcCard D (V' i) {b} : ℝ) ≤ (pairArcCard D (Vc i) {b} : ℝ) := by
        exact_mod_cast pairArcCard_mono_left D (V' i) (Vc i) {b} Finset.sdiff_subset
      have hsdiff : (pairArcCard D (Vc i) {b} : ℝ) ≤ (pairArcCard D (V' i) {b} : ℝ) + (s : ℝ) := by
        have h := pairArcCard_sdiff_singleton D (Vc i) (rm i) b
        rw [hrm_card i] at h
        exact_mod_cast h
      have hγm : γ * (m : ℝ) = γ * (mp : ℝ) + γ * (s : ℝ) := by
        rw [hmp_real]; ring
      rw [abs_sub_le_iff]
      constructor <;> linarith

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.L38
