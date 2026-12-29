import Mathlib
import ErdosFaberLovasz.Specs.Thm39MergeT46FacAux

namespace ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Trim.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39MergeT46FacAux

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma pairArcCard_le_mul (G' : Finset (V × V)) (A B : Finset V) :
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
private lemma pairDensity_le_one (G' : Finset (V × V)) (A B : Finset V) :
    pairDensity G' A B ≤ 1 := by
  unfold pairDensity
  by_cases h0 : (A.card : ℝ) * (B.card : ℝ) = 0
  · rw [h0, div_zero]; norm_num
  · have hpos : 0 < (A.card : ℝ) * (B.card : ℝ) :=
      lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Ne.symm h0)
    rw [div_le_one hpos]
    exact_mod_cast pairArcCard_le_mul G' A B

omit [Fintype V] in
private lemma pairArcCard_eq_sum_left (G' : Finset (V × V)) (X B : Finset V) :
    pairArcCard G' X B = ∑ a ∈ X, pairArcCard G' {a} B := by
  unfold pairArcCard
  have hdisj : Set.PairwiseDisjoint (X : Set V)
      (fun a => G'.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ B)) := by
    intro u _ v _ huv
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_singleton] at hp1 hp2
    exact huv (hp1.2.1.symm.trans hp2.2.1)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h1, h2⟩; exact ⟨p.1, h1, hp, rfl, h2⟩
  · rintro ⟨a, ha, hp, rfl, h2⟩; exact ⟨hp, ha, h2⟩

omit [Fintype V] in
private lemma pairArcCard_eq_sum_right (G' : Finset (V × V)) (A Y : Finset V) :
    pairArcCard G' A Y = ∑ b ∈ Y, pairArcCard G' A {b} := by
  unfold pairArcCard
  have hdisj : Set.PairwiseDisjoint (Y : Set V)
      (fun b => G'.filter (fun p => p.1 ∈ A ∧ p.2 ∈ ({b} : Finset V))) := by
    intro u _ v _ huv
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_singleton] at hp1 hp2
    exact huv (hp1.2.2.symm.trans hp2.2.2)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, h1, h2⟩; exact ⟨p.2, h2, hp, h1, rfl⟩
  · rintro ⟨b, hb, hp, h1, rfl⟩; exact ⟨hp, h1, hb⟩

omit [Fintype V] in
private lemma pairArcCard_singleton_mono_right (G' : Finset (V × V)) (a : V)
    {B' B : Finset V} (hsub : B' ⊆ B) :
    pairArcCard G' {a} B' ≤ pairArcCard G' {a} B := by
  unfold pairArcCard
  refine Finset.card_le_card ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_singleton] at hp ⊢
  exact ⟨hp.1, hp.2.1, hsub hp.2.2⟩

omit [Fintype V] in
private lemma pairArcCard_singleton_sdiff_right (G' : Finset (V × V)) (a : V)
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
    simpa using pairArcCard_le_mul G' {a} (B \ B')
  omega

omit [Fintype V] in
private lemma pairArcCard_singleton_mono_left (G' : Finset (V × V)) (b : V)
    {A' A : Finset V} (hsub : A' ⊆ A) :
    pairArcCard G' A' {b} ≤ pairArcCard G' A {b} := by
  unfold pairArcCard
  refine Finset.card_le_card ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_singleton] at hp ⊢
  exact ⟨hp.1, hsub hp.2.1, hp.2.2⟩

omit [Fintype V] in
private lemma pairArcCard_singleton_sdiff_left (G' : Finset (V × V)) (b : V)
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
    simpa using pairArcCard_le_mul G' (A \ A') {b}
  omega

private lemma bad_out_lo_lt {ε : ℝ} {G' : Finset (V × V)} {A B : Finset V} {m : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hm0 : 0 < m)
    (hA : A.card = m) (hB : B.card = m) (hreg : IsEpsRegular ε G' A B) :
    ((A.filter (fun a => (pairArcCard G' {a} B : ℝ) <
      (pairDensity G' A B - ε) * (m : ℝ))).card : ℝ) < ε * (m : ℝ) := by
  set X := A.filter (fun a => (pairArcCard G' {a} B : ℝ) < (pairDensity G' A B - ε) * (m : ℝ))
  by_contra hge
  push_neg at hge
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hXpos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (mul_pos hε0 hm_pos) hge
  have hXne : X.Nonempty := Finset.card_pos.mp (by exact_mod_cast hXpos)
  have hreg_app := hreg X B (Finset.filter_subset _ _) (Finset.Subset.refl B)
    (by rw [hA]; exact hge) (by rw [hB]; nlinarith)
  have hdens_ge : pairDensity G' A B - ε ≤ pairDensity G' X B := by
    have := (abs_le.mp hreg_app).2
    linarith
  have hsum_lt : (pairArcCard G' X B : ℝ) < (X.card : ℝ) * ((pairDensity G' A B - ε) * (m : ℝ)) := by
    rw [pairArcCard_eq_sum_left, Nat.cast_sum]
    calc
      ∑ a ∈ X, (pairArcCard G' {a} B : ℝ)
        < ∑ _a ∈ X, ((pairDensity G' A B - ε) * (m : ℝ)) := by
            refine Finset.sum_lt_sum_of_nonempty hXne (fun a ha => ?_)
            exact (Finset.mem_filter.mp ha).2
      _ = (X.card : ℝ) * ((pairDensity G' A B - ε) * (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hdens_lt : pairDensity G' X B < pairDensity G' A B - ε := by
    change (pairArcCard G' X B : ℝ) / ((X.card : ℝ) * (B.card : ℝ)) < pairDensity G' A B - ε
    rw [hB, div_lt_iff₀ (mul_pos hXpos hm_pos)]
    have hring : (pairDensity G' A B - ε) * ((X.card : ℝ) * (m : ℝ)) =
        (X.card : ℝ) * ((pairDensity G' A B - ε) * (m : ℝ)) := by ring
    linarith
  linarith

private lemma bad_out_hi_lt {ε : ℝ} {G' : Finset (V × V)} {A B : Finset V} {m : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hm0 : 0 < m)
    (hA : A.card = m) (hB : B.card = m) (hreg : IsEpsRegular ε G' A B) :
    ((A.filter (fun a => (pairDensity G' A B + ε) * (m : ℝ) <
      (pairArcCard G' {a} B : ℝ))).card : ℝ) < ε * (m : ℝ) := by
  set X := A.filter (fun a => (pairDensity G' A B + ε) * (m : ℝ) < (pairArcCard G' {a} B : ℝ))
  by_contra hge
  push_neg at hge
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hXpos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (mul_pos hε0 hm_pos) hge
  have hXne : X.Nonempty := Finset.card_pos.mp (by exact_mod_cast hXpos)
  have hreg_app := hreg X B (Finset.filter_subset _ _) (Finset.Subset.refl B)
    (by rw [hA]; exact hge) (by rw [hB]; nlinarith)
  have hdens_le : pairDensity G' X B ≤ pairDensity G' A B + ε := by
    have := (abs_le.mp hreg_app).1
    linarith
  have hsum_gt : (X.card : ℝ) * ((pairDensity G' A B + ε) * (m : ℝ)) < (pairArcCard G' X B : ℝ) := by
    rw [pairArcCard_eq_sum_left, Nat.cast_sum]
    calc
      (X.card : ℝ) * ((pairDensity G' A B + ε) * (m : ℝ))
        = ∑ _a ∈ X, ((pairDensity G' A B + ε) * (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ a ∈ X, (pairArcCard G' {a} B : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty hXne (fun a ha => ?_)
            exact (Finset.mem_filter.mp ha).2
  have hdens_gt : pairDensity G' A B + ε < pairDensity G' X B := by
    change pairDensity G' A B + ε < (pairArcCard G' X B : ℝ) / ((X.card : ℝ) * (B.card : ℝ))
    rw [hB, lt_div_iff₀ (mul_pos hXpos hm_pos)]
    have hring : (pairDensity G' A B + ε) * ((X.card : ℝ) * (m : ℝ)) =
        (X.card : ℝ) * ((pairDensity G' A B + ε) * (m : ℝ)) := by ring
    linarith
  linarith

private lemma bad_in_lo_lt {ε : ℝ} {G' : Finset (V × V)} {A B : Finset V} {m : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hm0 : 0 < m)
    (hA : A.card = m) (hB : B.card = m) (hreg : IsEpsRegular ε G' A B) :
    ((B.filter (fun b => (pairArcCard G' A {b} : ℝ) <
      (pairDensity G' A B - ε) * (m : ℝ))).card : ℝ) < ε * (m : ℝ) := by
  set Y := B.filter (fun b => (pairArcCard G' A {b} : ℝ) < (pairDensity G' A B - ε) * (m : ℝ))
  by_contra hge
  push_neg at hge
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (mul_pos hε0 hm_pos) hge
  have hYne : Y.Nonempty := Finset.card_pos.mp (by exact_mod_cast hYpos)
  have hreg_app := hreg A Y (Finset.Subset.refl A) (Finset.filter_subset _ _)
    (by rw [hA]; nlinarith) (by rw [hB]; exact hge)
  have hdens_ge : pairDensity G' A B - ε ≤ pairDensity G' A Y := by
    have := (abs_le.mp hreg_app).2
    linarith
  have hsum_lt : (pairArcCard G' A Y : ℝ) < (Y.card : ℝ) * ((pairDensity G' A B - ε) * (m : ℝ)) := by
    rw [pairArcCard_eq_sum_right, Nat.cast_sum]
    calc
      ∑ b ∈ Y, (pairArcCard G' A {b} : ℝ)
        < ∑ _b ∈ Y, ((pairDensity G' A B - ε) * (m : ℝ)) := by
            refine Finset.sum_lt_sum_of_nonempty hYne (fun b hb => ?_)
            exact (Finset.mem_filter.mp hb).2
      _ = (Y.card : ℝ) * ((pairDensity G' A B - ε) * (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hdens_lt : pairDensity G' A Y < pairDensity G' A B - ε := by
    change (pairArcCard G' A Y : ℝ) / ((A.card : ℝ) * (Y.card : ℝ)) < pairDensity G' A B - ε
    rw [hA, div_lt_iff₀ (mul_pos hm_pos hYpos)]
    have hring : (pairDensity G' A B - ε) * ((m : ℝ) * (Y.card : ℝ)) =
        (Y.card : ℝ) * ((pairDensity G' A B - ε) * (m : ℝ)) := by ring
    linarith
  linarith

private lemma bad_in_hi_lt {ε : ℝ} {G' : Finset (V × V)} {A B : Finset V} {m : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hm0 : 0 < m)
    (hA : A.card = m) (hB : B.card = m) (hreg : IsEpsRegular ε G' A B) :
    ((B.filter (fun b => (pairDensity G' A B + ε) * (m : ℝ) <
      (pairArcCard G' A {b} : ℝ))).card : ℝ) < ε * (m : ℝ) := by
  set Y := B.filter (fun b => (pairDensity G' A B + ε) * (m : ℝ) < (pairArcCard G' A {b} : ℝ))
  by_contra hge
  push_neg at hge
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (mul_pos hε0 hm_pos) hge
  have hYne : Y.Nonempty := Finset.card_pos.mp (by exact_mod_cast hYpos)
  have hreg_app := hreg A Y (Finset.Subset.refl A) (Finset.filter_subset _ _)
    (by rw [hA]; nlinarith) (by rw [hB]; exact hge)
  have hdens_le : pairDensity G' A Y ≤ pairDensity G' A B + ε := by
    have := (abs_le.mp hreg_app).1
    linarith
  have hsum_gt : (Y.card : ℝ) * ((pairDensity G' A B + ε) * (m : ℝ)) < (pairArcCard G' A Y : ℝ) := by
    rw [pairArcCard_eq_sum_right, Nat.cast_sum]
    calc
      (Y.card : ℝ) * ((pairDensity G' A B + ε) * (m : ℝ))
        = ∑ _b ∈ Y, ((pairDensity G' A B + ε) * (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ b ∈ Y, (pairArcCard G' A {b} : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty hYne (fun b hb => ?_)
            exact (Finset.mem_filter.mp hb).2
  have hdens_gt : pairDensity G' A B + ε < pairDensity G' A Y := by
    change pairDensity G' A B + ε < (pairArcCard G' A Y : ℝ) / ((A.card : ℝ) * (Y.card : ℝ))
    rw [hA, lt_div_iff₀ (mul_pos hm_pos hYpos)]
    have hring : (pairDensity G' A B + ε) * ((m : ℝ) * (Y.card : ℝ)) =
        (Y.card : ℝ) * ((pairDensity G' A B + ε) * (m : ℝ)) := by ring
    linarith
  linarith

end Helpers

theorem superreg_trim : SuperregTrimStatement := by
  intro ε d hε0 hε1 hd0 hεd
  refine ⟨3, le_refl 3, ?_⟩
  intro V _ _ G' L m P σ hm _hderang hreg
  by_cases hL0 : L = 0
  · subst hL0
    refine ⟨m, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, le_refl m,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
    have hm0 : 0 < m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
    have hPcard : ∀ j : Fin L, (P.cl j).card = m := fun j => P.hcard j
    let i0 : Fin L := ⟨0, hLpos⟩
    have hd1 : d ≤ 1 := (hreg i0).2.trans (pairDensity_le_one G' (P.cl i0) (P.cl (σ i0)))
    have hε_small : ε ≤ 1 / 100 := by linarith
    let d_pair : Fin L → ℝ := fun i => pairDensity G' (P.cl i) (P.cl (σ i))
    have hd_pair : ∀ i : Fin L, d ≤ d_pair i ∧ d_pair i ≤ 1 := fun i =>
      ⟨(hreg i).2, pairDensity_le_one G' (P.cl i) (P.cl (σ i))⟩
    classical
    let badOutLo : Fin L → Finset V := fun i =>
      (P.cl i).filter (fun a => (pairArcCard G' {a} (P.cl (σ i)) : ℝ) < (d_pair i - ε) * (m : ℝ))
    let badOutHi : Fin L → Finset V := fun i =>
      (P.cl i).filter (fun a => (d_pair i + ε) * (m : ℝ) < (pairArcCard G' {a} (P.cl (σ i)) : ℝ))
    let badInLo : Fin L → Finset V := fun i =>
      (P.cl i).filter (fun b =>
        (pairArcCard G' (P.cl (σ.symm i)) {b} : ℝ) < (d_pair (σ.symm i) - ε) * (m : ℝ))
    let badInHi : Fin L → Finset V := fun i =>
      (P.cl i).filter (fun b =>
        (d_pair (σ.symm i) + ε) * (m : ℝ) < (pairArcCard G' (P.cl (σ.symm i)) {b} : ℝ))
    let Bad : Fin L → Finset V := fun i =>
      ((badOutLo i ∪ badOutHi i) ∪ badInLo i) ∪ badInHi i
    let k : ℕ := Nat.floor (4 * ε * (m : ℝ))
    have hk_le_real : (k : ℝ) ≤ 4 * ε * (m : ℝ) :=
      Nat.floor_le (by positivity)
    have hk_le_m : k ≤ m := by
      have : (k : ℝ) ≤ (m : ℝ) := by nlinarith
      exact_mod_cast this
    let m' : ℕ := m - k
    have hm'_le_m : m' ≤ m := Nat.sub_le m k
    have hm'_eq_real : (m' : ℝ) = (m : ℝ) - (k : ℝ) := by
      exact Nat.cast_sub hk_le_m
    have hm'_lo_4 : (1 - 4 * ε) * (m : ℝ) ≤ (m' : ℝ) := by linarith
    have hm'_lo_5 : (1 - 5 * ε) * (m : ℝ) ≤ (m' : ℝ) := by nlinarith
    have hBad_card : ∀ i : Fin L, (Bad i).card ≤ k := by
      intro i
      have h1 : ((badOutLo i).card : ℝ) < ε * (m : ℝ) :=
        bad_out_lo_lt hε0 hε1 hm0 (P.hcard i) (P.hcard (σ i)) (hreg i).1
      have h2 : ((badOutHi i).card : ℝ) < ε * (m : ℝ) :=
        bad_out_hi_lt hε0 hε1 hm0 (P.hcard i) (P.hcard (σ i)) (hreg i).1
      have h3 : ((badInLo i).card : ℝ) < ε * (m : ℝ) := by
        have h := bad_in_lo_lt hε0 hε1 hm0 (hPcard (σ.symm i)) (hPcard (σ (σ.symm i)))
          (hreg (σ.symm i)).1
        have hEq : (P.cl (σ (σ.symm i))).filter (fun b =>
            (pairArcCard G' (P.cl (σ.symm i)) {b} : ℝ) <
            (pairDensity G' (P.cl (σ.symm i)) (P.cl (σ (σ.symm i))) - ε) * (m : ℝ)) =
            badInLo i := by
          simp only [badInLo, d_pair, Equiv.apply_symm_apply]
        rwa [hEq] at h
      have h4 : ((badInHi i).card : ℝ) < ε * (m : ℝ) := by
        have h := bad_in_hi_lt hε0 hε1 hm0 (hPcard (σ.symm i)) (hPcard (σ (σ.symm i)))
          (hreg (σ.symm i)).1
        have hEq : (P.cl (σ (σ.symm i))).filter (fun b =>
            (pairDensity G' (P.cl (σ.symm i)) (P.cl (σ (σ.symm i))) + ε) * (m : ℝ) <
            (pairArcCard G' (P.cl (σ.symm i)) {b} : ℝ)) =
            badInHi i := by
          simp only [badInHi, d_pair, Equiv.apply_symm_apply]
        rwa [hEq] at h
      have hU : (Bad i).card ≤ (badOutLo i).card + (badOutHi i).card +
          (badInLo i).card + (badInHi i).card := by
        calc
          (Bad i).card ≤ ((badOutLo i ∪ badOutHi i) ∪ badInLo i).card + (badInHi i).card :=
            Finset.card_union_le _ _
          _ ≤ (badOutLo i ∪ badOutHi i).card + (badInLo i).card + (badInHi i).card := by
            linarith [Finset.card_union_le (badOutLo i ∪ badOutHi i) (badInLo i)]
          _ ≤ (badOutLo i).card + (badOutHi i).card + (badInLo i).card + (badInHi i).card := by
            linarith [Finset.card_union_le (badOutLo i) (badOutHi i)]
      have hBadR : ((Bad i).card : ℝ) ≤ 4 * ε * (m : ℝ) := by
        have hUR : ((Bad i).card : ℝ) ≤ ((badOutLo i).card : ℝ) + ((badOutHi i).card : ℝ) +
            ((badInLo i).card : ℝ) + ((badInHi i).card : ℝ) := by exact_mod_cast hU
        linarith
      exact Nat.le_floor hBadR
    have hBad_sub : ∀ i : Fin L, Bad i ⊆ P.cl i := by
      intro i
      refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_
      · exact Finset.filter_subset _ _
      · exact Finset.filter_subset _ _
      · exact Finset.filter_subset _ _
      · exact Finset.filter_subset _ _
    have hV'_ex : ∀ i : Fin L, ∃ s : Finset V, s ⊆ P.cl i \ Bad i ∧ s.card = m' := by
      intro i
      refine Finset.exists_subset_card_eq ?_
      have hsdiff : (P.cl i \ Bad i).card + (Bad i).card = (P.cl i).card :=
        Finset.card_sdiff_add_card_eq_card (hBad_sub i)
      have hcl : (P.cl i).card = m := P.hcard i
      have hbk := hBad_card i
      omega
    choose V' hV'good hV'card using hV'_ex
    have hV'sub : ∀ i : Fin L, V' i ⊆ P.cl i := fun i =>
      (hV'good i).trans Finset.sdiff_subset
    have hm'_ge_frac : (24 / 25 : ℝ) * (m : ℝ) ≤ (m' : ℝ) := by nlinarith
    have h5em_le : 5 * ε * (m : ℝ) ≤ 10 * ε * (m' : ℝ) := by
      have hm_le : 5 * (m : ℝ) ≤ 10 * (m' : ℝ) := by linarith
      calc
        5 * ε * (m : ℝ) = ε * (5 * (m : ℝ)) := by ring
        _ ≤ ε * (10 * (m' : ℝ)) := mul_le_mul_of_nonneg_left hm_le hε0.le
        _ = 10 * ε * (m' : ℝ) := by ring
    have hV'sreg : ∀ i : Fin L, IsSuperregular (10 * ε) (d_pair i) G' (V' i) (V' (σ i)) := by
      intro i
      have hV'dens : |d_pair i - pairDensity G' (V' i) (V' (σ i))| ≤ ε := by
        apply (hreg i).1 (V' i) (V' (σ i)) (hV'sub i) (hV'sub (σ i))
        · rw [hPcard i, hV'card i]; nlinarith
        · rw [hPcard (σ i), hV'card (σ i)]; nlinarith
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro X Y hX hY hXcard hYcard
        have hXbig : ε * ((P.cl i).card : ℝ) ≤ (X.card : ℝ) := by
          rw [hPcard i]
          rw [hV'card i] at hXcard
          linarith
        have hYbig : ε * ((P.cl (σ i)).card : ℝ) ≤ (Y.card : ℝ) := by
          rw [hPcard (σ i)]
          rw [hV'card (σ i)] at hYcard
          linarith
        have hXY := (hreg i).1 X Y (hX.trans (hV'sub i)) (hY.trans (hV'sub (σ i))) hXbig hYbig
        have htri : |pairDensity G' (V' i) (V' (σ i)) - pairDensity G' X Y| ≤
            |pairDensity G' (V' i) (V' (σ i)) - d_pair i| + |d_pair i - pairDensity G' X Y| := by
          have := abs_add_le (pairDensity G' (V' i) (V' (σ i)) - d_pair i)
            (d_pair i - pairDensity G' X Y)
          simpa [sub_add_sub_cancel] using this
        rw [abs_sub_comm] at hV'dens
        linarith
      · rw [abs_sub_comm] at hV'dens
        linarith
      · intro a ha
        have ha_good := hV'good i ha
        have ha_cl : a ∈ P.cl i := (Finset.mem_sdiff.mp ha_good).1
        have ha_nbad : a ∉ Bad i := (Finset.mem_sdiff.mp ha_good).2
        have hlo : (d_pair i - ε) * (m : ℝ) ≤ (pairArcCard G' {a} (P.cl (σ i)) : ℝ) := by
          by_contra hlt
          push_neg at hlt
          apply ha_nbad
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨ha_cl, hlt⟩)))
        have hhi : (pairArcCard G' {a} (P.cl (σ i)) : ℝ) ≤ (d_pair i + ε) * (m : ℝ) := by
          by_contra hgt
          push_neg at hgt
          apply ha_nbad
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨ha_cl, hgt⟩)))
        have hmono : (pairArcCard G' {a} (V' (σ i)) : ℝ) ≤
            (pairArcCard G' {a} (P.cl (σ i)) : ℝ) := by
          exact_mod_cast pairArcCard_singleton_mono_right G' a (hV'sub (σ i))
        have hsdiff_card : (P.cl (σ i) \ V' (σ i)).card = k := by
          have h1 := Finset.card_sdiff_add_card_eq_card (hV'sub (σ i))
          rw [hPcard (σ i), hV'card (σ i)] at h1
          omega
        have hsdiff : (pairArcCard G' {a} (P.cl (σ i)) : ℝ) ≤
            (pairArcCard G' {a} (V' (σ i)) : ℝ) + (k : ℝ) := by
          have h1 := pairArcCard_singleton_sdiff_right G' a (V' (σ i)) (P.cl (σ i))
          rw [hsdiff_card] at h1
          exact_mod_cast h1
        rw [hV'card (σ i), abs_le]
        have hd_bounds := hd_pair i
        have hdp_nn : 0 ≤ d_pair i := by linarith
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hdk_le : d_pair i * (k : ℝ) ≤ (k : ℝ) := mul_le_of_le_one_left hk_nn hd_bounds.2
        have hdk_nn : 0 ≤ d_pair i * (k : ℝ) := mul_nonneg hdp_nn hk_nn
        have hdm' : d_pair i * (m' : ℝ) = d_pair i * (m : ℝ) - d_pair i * (k : ℝ) := by
          rw [hm'_eq_real]; ring
        have hlo' : d_pair i * (m : ℝ) - ε * (m : ℝ) ≤ (pairArcCard G' {a} (P.cl (σ i)) : ℝ) := by
          linarith
        have hhi' : (pairArcCard G' {a} (P.cl (σ i)) : ℝ) ≤ d_pair i * (m : ℝ) + ε * (m : ℝ) := by
          linarith
        constructor <;> linarith
      · intro b hb
        have hb_good := hV'good (σ i) hb
        have hb_cl : b ∈ P.cl (σ i) := (Finset.mem_sdiff.mp hb_good).1
        have hb_nbad : b ∉ Bad (σ i) := (Finset.mem_sdiff.mp hb_good).2
        have hlo : (d_pair i - ε) * (m : ℝ) ≤ (pairArcCard G' (P.cl i) {b} : ℝ) := by
          by_contra hlt
          push_neg at hlt
          apply hb_nbad
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_filter.mpr ⟨hb_cl, ?_⟩
          simpa only [Equiv.symm_apply_apply] using hlt
        have hhi : (pairArcCard G' (P.cl i) {b} : ℝ) ≤ (d_pair i + ε) * (m : ℝ) := by
          by_contra hgt
          push_neg at hgt
          apply hb_nbad
          refine Finset.mem_union_right _ ?_
          refine Finset.mem_filter.mpr ⟨hb_cl, ?_⟩
          simpa only [Equiv.symm_apply_apply] using hgt
        have hmono : (pairArcCard G' (V' i) {b} : ℝ) ≤
            (pairArcCard G' (P.cl i) {b} : ℝ) := by
          exact_mod_cast pairArcCard_singleton_mono_left G' b (hV'sub i)
        have hsdiff_card : (P.cl i \ V' i).card = k := by
          have h1 := Finset.card_sdiff_add_card_eq_card (hV'sub i)
          rw [hPcard i, hV'card i] at h1
          omega
        have hsdiff : (pairArcCard G' (P.cl i) {b} : ℝ) ≤
            (pairArcCard G' (V' i) {b} : ℝ) + (k : ℝ) := by
          have h1 := pairArcCard_singleton_sdiff_left G' b (V' i) (P.cl i)
          rw [hsdiff_card] at h1
          exact_mod_cast h1
        rw [hV'card i, abs_le]
        have hd_bounds := hd_pair i
        have hdp_nn : 0 ≤ d_pair i := by linarith
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hdk_le : d_pair i * (k : ℝ) ≤ (k : ℝ) := mul_le_of_le_one_left hk_nn hd_bounds.2
        have hdk_nn : 0 ≤ d_pair i * (k : ℝ) := mul_nonneg hdp_nn hk_nn
        have hdm' : d_pair i * (m' : ℝ) = d_pair i * (m : ℝ) - d_pair i * (k : ℝ) := by
          rw [hm'_eq_real]; ring
        have hlo' : d_pair i * (m : ℝ) - ε * (m : ℝ) ≤ (pairArcCard G' (P.cl i) {b} : ℝ) := by
          linarith
        have hhi' : (pairArcCard G' (P.cl i) {b} : ℝ) ≤ d_pair i * (m : ℝ) + ε * (m : ℝ) := by
          linarith
        constructor <;> linarith
    exact ⟨m', V', d_pair, hm'_lo_5, hm'_le_m, hV'sub, hV'card, hd_pair, hV'sreg⟩

end ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Trim.Main
