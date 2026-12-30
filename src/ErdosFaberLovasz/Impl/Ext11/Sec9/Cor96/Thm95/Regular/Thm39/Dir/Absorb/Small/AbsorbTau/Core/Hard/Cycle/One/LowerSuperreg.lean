import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Impl.Thm39MergeL45.SuperregMerge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Lower Superregularity and Bounded-Degree Deletion (`EFL_CORE_HARD_CYCLE_ONE`)

Lightweight wrapper around `IsSuperregular` requiring only lower bounds on pair
densities and vertex degrees (monotonic under deleting arbitrary subsets of arcs).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One

open scoped BigOperators
open Finset
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Impl.Thm39MergeL45.SuperregMerge

section LowerSuperreg

variable {V : Type} [Fintype V] [DecidableEq V]

/-- One-sided lower `(ε, d)`-superregularity on `(A, B)`: every sufficiently large
pair `(X, Y)` has density `≥ d - ε`, and every vertex in `A` (resp. `B`) has
at least `(d - ε) |B|` out-neighbours in `B` (resp. `(d - ε) |A|` in-neighbours in `A`). -/
def IsLowerSuperregular (ε d : ℝ) (G : Finset (V × V)) (A B : Finset V) : Prop :=
  (∀ X Y : Finset V, X ⊆ A → Y ⊆ B →
    ε * (A.card : ℝ) ≤ (X.card : ℝ) → ε * (B.card : ℝ) ≤ (Y.card : ℝ) →
    d - ε ≤ pairDensity G X Y) ∧
  (∀ a ∈ A, (d - ε) * (B.card : ℝ) ≤ (pairArcCard G {a} B : ℝ)) ∧
  (∀ b ∈ B, (d - ε) * (A.card : ℝ) ≤ (pairArcCard G A {b} : ℝ))

lemma isLowerSuperregular_of_isSuperregular {ε d : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {G : Finset (V × V)} {A B : Finset V} (h : IsSuperregular ε d G A B) :
    IsLowerSuperregular (2 * ε) d G A B := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y hXA hYB hX hY
    have hX' : ε * (A.card : ℝ) ≤ (X.card : ℝ) := by linarith
    have hY' : ε * (B.card : ℝ) ≤ (Y.card : ℝ) := by linarith
    have h1 := (abs_le.mp (h.1.1 X Y hXA hYB hX' hY')).2
    have h2 := (abs_le.mp h.1.2).1
    linarith
  · intro a ha
    have h1 := (abs_le.mp (h.2.1 a ha)).1
    nlinarith [Nat.cast_nonneg (α := ℝ) B.card]
  · intro b hb
    have h1 := (abs_le.mp (h.2.2 b hb)).1
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]

lemma pairArcCard_ge_of_lowerSuperregular {ε d : ℝ} {G : Finset (V × V)} {A B X Y : Finset V}
    (hreg : IsLowerSuperregular ε d G A B)
    (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hX : ε * (A.card : ℝ) ≤ (X.card : ℝ)) (hY : ε * (B.card : ℝ) ≤ (Y.card : ℝ))
    (hXpos : 0 < X.card) (hYpos : 0 < Y.card) :
    (d - ε) * (X.card : ℝ) * (Y.card : ℝ) ≤ (pairArcCard G X Y : ℝ) := by
  have hdens := hreg.1 X Y hXA hYB hX hY
  have hXY_pos : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) := by positivity
  rw [pairDensity, le_div_iff₀ hXY_pos] at hdens
  linarith

lemma exists_arc_of_lowerSuperregular {ε d : ℝ} {G : Finset (V × V)} {A B X Y : Finset V}
    (hreg : IsLowerSuperregular ε d G A B) (hεd : ε < d)
    (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hX : ε * (A.card : ℝ) ≤ (X.card : ℝ)) (hY : ε * (B.card : ℝ) ≤ (Y.card : ℝ))
    (hXpos : 0 < X.card) (hYpos : 0 < Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y, (x, y) ∈ G := by
  have hge := pairArcCard_ge_of_lowerSuperregular hreg hXA hYB hX hY hXpos hYpos
  have hpos_r : (0 : ℝ) < (pairArcCard G X Y : ℝ) := by
    have hdε : 0 < d - ε := sub_pos.mpr hεd
    have : 0 < (d - ε) * (X.card : ℝ) * (Y.card : ℝ) := by positivity
    linarith
  have hpos : 0 < pairArcCard G X Y := by exact_mod_cast hpos_r
  rw [pairArcCard, Finset.card_pos] at hpos
  rcases hpos with ⟨⟨x, y⟩, hxy⟩
  simp only [Finset.mem_filter] at hxy
  exact ⟨x, hxy.2.1, y, hxy.2.2, hxy.1⟩

lemma regular_bad_out_card_lt_lower {ε d : ℝ} (hε : 0 < ε)
    {G : Finset (V × V)} {A B X Y : Finset V}
    (hreg : IsLowerSuperregular ε d G A B)
    (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hApos : 0 < A.card) (hYpos : 0 < Y.card)
    (hY : ε * (B.card : ℝ) ≤ (Y.card : ℝ)) :
    ((X.filter (fun x => ((Y.filter (fun y => (x, y) ∈ G)).card : ℝ) <
      (d - ε) * (Y.card : ℝ))).card : ℝ) < ε * (A.card : ℝ) := by
  set Z := X.filter (fun x => ((Y.filter (fun y => (x, y) ∈ G)).card : ℝ) <
    (d - ε) * (Y.card : ℝ))
  by_contra hge; push_neg at hge
  have hZpos_r : (0 : ℝ) < (Z.card : ℝ) := by
    have : 0 < ε * (A.card : ℝ) := by positivity
    linarith
  have hZpos : 0 < Z.card := by exact_mod_cast hZpos_r
  have hlower := pairArcCard_ge_of_lowerSuperregular hreg
    ((Finset.filter_subset _ _).trans hXA) hYB hge hY hZpos hYpos
  have hupper : (pairArcCard G Z Y : ℝ) < (Z.card : ℝ) * ((d - ε) * (Y.card : ℝ)) := by
    rw [pairArcCard_eq_sum_out, Nat.cast_sum]
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hZpos)
      (f := fun x => ((Y.filter (fun y => (x, y) ∈ G)).card : ℝ))
      (g := fun _ => (d - ε) * (Y.card : ℝ))
      (fun x hx => (Finset.mem_filter.mp hx).2)
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  linarith

lemma regular_bad_in_card_lt_lower {ε d : ℝ} (hε : 0 < ε)
    {G : Finset (V × V)} {A B X Y : Finset V}
    (hreg : IsLowerSuperregular ε d G A B)
    (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hXpos : 0 < X.card) (hBpos : 0 < B.card)
    (hX : ε * (A.card : ℝ) ≤ (X.card : ℝ)) :
    ((Y.filter (fun y => ((X.filter (fun x => (x, y) ∈ G)).card : ℝ) <
      (d - ε) * (X.card : ℝ))).card : ℝ) < ε * (B.card : ℝ) := by
  set Z := Y.filter (fun y => ((X.filter (fun x => (x, y) ∈ G)).card : ℝ) <
    (d - ε) * (X.card : ℝ))
  by_contra hge; push_neg at hge
  have hZpos_r : (0 : ℝ) < (Z.card : ℝ) := by
    have : 0 < ε * (B.card : ℝ) := by positivity
    linarith
  have hZpos : 0 < Z.card := by exact_mod_cast hZpos_r
  have hlower := pairArcCard_ge_of_lowerSuperregular hreg
    hXA ((Finset.filter_subset _ _).trans hYB) hX hge hXpos hZpos
  have hupper : (pairArcCard G X Z : ℝ) < (Z.card : ℝ) * ((d - ε) * (X.card : ℝ)) := by
    rw [pairArcCard_eq_sum_in, Nat.cast_sum]
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hZpos)
      (f := fun y => ((X.filter (fun x => (x, y) ∈ G)).card : ℝ))
      (g := fun _ => (d - ε) * (X.card : ℝ))
      (fun y hy => (Finset.mem_filter.mp hy).2)
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  linarith

/-- Removing a subdigraph `R` with out-degree `≤ Δ` on `A` and in-degree `≤ Δ` on `B`
(`Δ ≤ ε² m`) from an `(ε, d)`-superregular pair `(A, B)` gives a `(3ε, d)`-superregular pair. -/
lemma isSuperregular_sdiff_boundedDeg_twoSided
    {ε d : ℝ} {m Δ : ℕ}
    (hε0 : 0 < ε) (hε1 : 3 * ε ≤ 1) (hm : 1 ≤ m)
    (hΔ : (Δ : ℝ) ≤ ε * ε * (m : ℝ))
    {A B : Finset V} (hA : A.card = m) (hB : B.card = m)
    {G R : Finset (V × V)} (hsup : IsSuperregular ε d G A B)
    (hout : ∀ a ∈ A, pairArcCard R {a} B ≤ Δ)
    (hin : ∀ b ∈ B, pairArcCard R A {b} ≤ Δ) :
    IsSuperregular (3 * ε) d (G \ R) A B := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hΔ_le_εm : (Δ : ℝ) ≤ ε * (m : ℝ) := by nlinarith only [hΔ, hε0, hε1, hm_pos]
  have hpair_sdiff : ∀ X Y : Finset V,
      pairArcCard G X Y ≤ pairArcCard (G \ R) X Y + pairArcCard R X Y := by
    intro X Y
    unfold pairArcCard
    have hsub : G.filter (fun p => p.1 ∈ X ∧ p.2 ∈ Y) ⊆
        (G \ R).filter (fun p => p.1 ∈ X ∧ p.2 ∈ Y) ∪
        R.filter (fun p => p.1 ∈ X ∧ p.2 ∈ Y) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hp ⊢
      by_cases hR : p ∈ R
      · right; exact ⟨hR, hp.2⟩
      · left; exact ⟨⟨hp.1, hR⟩, hp.2⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hpair_mono : ∀ X Y : Finset V, pairArcCard (G \ R) X Y ≤ pairArcCard G X Y := by
    intro X Y
    unfold pairArcCard
    exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  have hR_le_out : ∀ X Y : Finset V, X ⊆ A → Y ⊆ B → pairArcCard R X Y ≤ X.card * Δ := by
    intro X Y hXA hYB
    rw [pairArcCard_eq_sum_out]
    calc ∑ x ∈ X, (Y.filter (fun y => (x, y) ∈ R)).card
      ≤ ∑ x ∈ X, (B.filter (fun y => (x, y) ∈ R)).card :=
        Finset.sum_le_sum fun x _ => Finset.card_le_card (Finset.filter_subset_filter _ hYB)
      _ = ∑ x ∈ X, pairArcCard R {x} B :=
        Finset.sum_congr rfl fun x _ => (pairArcCard_singleton_left R x B).symm
      _ ≤ ∑ _x ∈ X, Δ := Finset.sum_le_sum fun x hx => hout x (hXA hx)
      _ = X.card * Δ := by simp
  have hdens_diff : ∀ X Y : Finset V, X ⊆ A → Y ⊆ B →
      ε * (A.card : ℝ) ≤ (X.card : ℝ) → ε * (B.card : ℝ) ≤ (Y.card : ℝ) →
      |pairDensity (G \ R) X Y - pairDensity G X Y| ≤ ε := by
    intro X Y hXA hYB hX hY
    have hXpos : (0 : ℝ) < (X.card : ℝ) := by rw [hA] at hX; nlinarith only [hX, hε0, hm_pos]
    have hYpos : (0 : ℝ) < (Y.card : ℝ) := by rw [hB] at hY; nlinarith only [hY, hε0, hm_pos]
    have hXYpos : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) := by positivity
    have hle1 : (pairArcCard (G \ R) X Y : ℝ) ≤ (pairArcCard G X Y : ℝ) := by
      exact_mod_cast hpair_mono X Y
    have hle2 : (pairArcCard G X Y : ℝ) ≤ (pairArcCard (G \ R) X Y : ℝ) + (X.card : ℝ) * (Δ : ℝ) := by
      have := (hpair_sdiff X Y).trans (Nat.add_le_add_left (hR_le_out X Y hXA hYB) _)
      exact_mod_cast this
    have hdiv_le : pairDensity (G \ R) X Y ≤ pairDensity G X Y := by
      unfold pairDensity; exact div_le_div_of_nonneg_right hle1 (le_of_lt hXYpos)
    have hdiv_ge : pairDensity G X Y - ε ≤ pairDensity (G \ R) X Y := by
      unfold pairDensity
      have herr : ((X.card : ℝ) * (Δ : ℝ)) / ((X.card : ℝ) * (Y.card : ℝ)) ≤ ε := by
        rw [div_le_iff₀ hXYpos]
        rw [hB] at hY
        have hΔ_le : (Δ : ℝ) ≤ ε * (Y.card : ℝ) := by nlinarith only [hΔ, hY, hε0, hm_pos]
        nlinarith only [hΔ_le, hXpos]
      have hsub : (pairArcCard G X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ)) -
          (pairArcCard (G \ R) X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ)) ≤
          ((X.card : ℝ) * (Δ : ℝ)) / ((X.card : ℝ) * (Y.card : ℝ)) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hXYpos)
      linarith
    rw [abs_le]; constructor <;> linarith
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro X Y hXA hYB hX hY
    have hX' : ε * (A.card : ℝ) ≤ (X.card : ℝ) := by linarith
    have hY' : ε * (B.card : ℝ) ≤ (Y.card : ℝ) := by linarith
    have h1 := hsup.1.1 X Y hXA hYB hX' hY'
    have h2 := hdens_diff A B subset_rfl subset_rfl (by nlinarith) (by nlinarith)
    have h3 := hdens_diff X Y hXA hYB hX' hY'
    have htri := abs_sub_le (pairDensity (G \ R) A B) (pairDensity G A B) (pairDensity (G \ R) X Y)
    have htri2 := abs_sub_le (pairDensity G A B) (pairDensity G X Y) (pairDensity (G \ R) X Y)
    rw [abs_sub_comm (pairDensity G X Y) (pairDensity (G \ R) X Y)] at htri2
    linarith
  · have h1 := hsup.1.2
    have h2 := hdens_diff A B subset_rfl subset_rfl (by nlinarith) (by nlinarith)
    have htri := abs_sub_le (pairDensity (G \ R) A B) (pairDensity G A B) d
    linarith
  · intro a ha
    have h1 := hsup.2.1 a ha
    have hle1 : (pairArcCard (G \ R) {a} B : ℝ) ≤ (pairArcCard G {a} B : ℝ) := by
      exact_mod_cast hpair_mono {a} B
    have hle2 : (pairArcCard G {a} B : ℝ) ≤ (pairArcCard (G \ R) {a} B : ℝ) + (Δ : ℝ) := by
      have := (hpair_sdiff {a} B).trans (Nat.add_le_add_left (hout a ha) _)
      exact_mod_cast this
    rw [hB] at h1 ⊢
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  · intro b hb
    have h1 := hsup.2.2 b hb
    have hle1 : (pairArcCard (G \ R) A {b} : ℝ) ≤ (pairArcCard G A {b} : ℝ) := by
      exact_mod_cast hpair_mono A {b}
    have hle2 : (pairArcCard G A {b} : ℝ) ≤ (pairArcCard (G \ R) A {b} : ℝ) + (Δ : ℝ) := by
      have := (hpair_sdiff A {b}).trans (Nat.add_le_add_left (hin b hb) _)
      exact_mod_cast this
    rw [hA] at h1 ⊢
    rw [abs_le] at h1 ⊢
    constructor <;> linarith

lemma lowerSuperreg_sdiff_of_superreg
    {ε d : ℝ} {m Δ : ℕ}
    (hε0 : 0 < ε) (hε1 : 6 * ε ≤ 1) (hm : 1 ≤ m)
    (hΔ : (Δ : ℝ) ≤ ε * ε * (m : ℝ))
    {A B : Finset V} (hA : A.card = m) (hB : B.card = m)
    {G R : Finset (V × V)} (hsup : IsSuperregular ε d G A B)
    (hout : ∀ a ∈ A, pairArcCard R {a} B ≤ Δ)
    (hin : ∀ b ∈ B, pairArcCard R A {b} ≤ Δ) :
    IsLowerSuperregular (6 * ε) d (G \ R) A B := by
  have h := isLowerSuperregular_of_isSuperregular (by linarith : 0 < 3 * ε) (by linarith : 3 * ε ≤ 1)
    (isSuperregular_sdiff_boundedDeg_twoSided hε0 (by linarith) hm hΔ hA hB hsup hout hin)
  simpa only [show (2 : ℝ) * (3 * ε) = 6 * ε by ring] using h

/-- Hall's Marriage Theorem for `(ε, d)`-lower-superregular pairs with `10 * ε ≤ d`. -/
theorem exists_perfectMatching_of_lowerSuperregular
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hεd : 10 * ε ≤ d)
    {m : ℕ} (hm : 1 ≤ m) {A B : Finset V} (hA : A.card = m) (hB : B.card = m)
    {G : Finset (V × V)} (hreg : IsLowerSuperregular ε d G A B) :
    ∃ M : {a // a ∈ A} ≃ {b // b ∈ B}, ∀ a : {a // a ∈ A}, (a.1, (M a).1) ∈ G := by
  let t : {a // a ∈ A} → Finset {b // b ∈ B} :=
    fun a => Finset.univ.filter (fun b => (a.1, b.1) ∈ G)
  have ht_card : ∀ a : {a // a ∈ A}, (t a).card = pairArcCard G {a.1} B := by
    intro a
    rw [pairArcCard_singleton_left]
    refine Finset.card_bij (fun b _ => b.1)
      (fun b hb => Finset.mem_filter.mpr ⟨b.2, (Finset.mem_filter.mp hb).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).1⟩,
        by simp [t, (Finset.mem_filter.mp hy).2], rfl⟩)
  have hcardA : Fintype.card {a // a ∈ A} = m := by rw [Fintype.card_coe, hA]
  have hcardB : Fintype.card {b // b ∈ B} = m := by rw [Fintype.card_coe, hB]
  have hHall : ∀ s : Finset {a // a ∈ A}, s.card ≤ (s.biUnion t).card := by
    intro s
    set N := s.biUnion t
    by_cases hs0 : s.card = 0
    · omega
    · by_cases hsmall : (s.card : ℝ) ≤ (d - ε) * (m : ℝ)
      · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hs0) with ⟨a, ha⟩
        have hdeg := hreg.2.1 a.1 a.2
        rw [hB, ← ht_card a] at hdeg
        have hle : ((t a).card : ℝ) ≤ (N.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.subset_biUnion_of_mem t ha)
        have : (s.card : ℝ) ≤ (N.card : ℝ) := by linarith
        exact_mod_cast this
      · by_cases hlarge : (m : ℝ) - (d - ε) * (m : ℝ) < (s.card : ℝ)
        · -- Complement argument on `B \ N`
          by_contra hlt; push_neg at hlt
          set C : Finset {b // b ∈ B} := Finset.univ \ N
          have hC_card : C.card = m - N.card := by
            rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, hcardB]
          have hC_pos : 0 < C.card := by
            have : s.card ≤ m := by rw [← hcardA]; exact Finset.card_le_univ s
            omega
          rcases Finset.card_pos.mp hC_pos with ⟨b, hb⟩
          have hb_notN : b ∉ N := (Finset.mem_sdiff.mp hb).2
          have hno : ∀ a ∈ s, (a.1, b.1) ∉ G := fun a ha hmem =>
            hb_notN (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩)
          have hdeg_b := hreg.2.2 b.1 b.2
          rw [hA] at hdeg_b
          have hin_le : pairArcCard G A {b.1} ≤ m - s.card := by
            rw [pairArcCard_singleton_right]
            have hsub : A.filter (fun x => (x, b.1) ∈ G) ⊆ A \ (s.image Subtype.val) := by
              intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hxA, hxb⟩
              refine Finset.mem_sdiff.mpr ⟨hxA, fun hxS => ?_⟩
              rcases Finset.mem_image.mp hxS with ⟨a, ha, rfl⟩
              exact hno a ha hxb
            have hsc : (s.image Subtype.val).card = s.card :=
              Finset.card_image_of_injective _ Subtype.val_injective
            have hsubA : s.image Subtype.val ⊆ A := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2
            calc (A.filter (fun x => (x, b.1) ∈ G)).card
              ≤ (A \ s.image Subtype.val).card := Finset.card_le_card hsub
              _ = A.card - (s.image Subtype.val).card := Finset.card_sdiff hsubA
              _ = m - s.card := by rw [hA, hsc]
          have hin_le_r : (pairArcCard G A {b.1} : ℝ) ≤ (m : ℝ) - (s.card : ℝ) := by
            have hs_le : s.card ≤ m := by rw [← hcardA]; exact Finset.card_le_univ s
            have hcast : ((pairArcCard G A {b.1} : ℕ) : ℝ) ≤ ((m - s.card : ℕ) : ℝ) := by
              exact_mod_cast hin_le
            rwa [Nat.cast_sub hs_le] at hcast
          linarith
        · -- Middle range: `(d - ε) m < |s| ≤ m - (d - ε) m`
          push_neg at hsmall hlarge
          by_contra hlt; push_neg at hlt
          set C : Finset {b // b ∈ B} := Finset.univ \ N
          have hC_card : C.card = m - N.card := by
            rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, hcardB]
          have hs_le_m : s.card ≤ m := by rw [← hcardA]; exact Finset.card_le_univ s
          have hC_ge : m - s.card ≤ C.card := by omega
          have hX_ge : ε * (A.card : ℝ) ≤ ((s.image Subtype.val).card : ℝ) := by
            rw [hA, Finset.card_image_of_injective _ Subtype.val_injective]
            have : (0 : ℝ) < (m : ℝ) := by positivity
            nlinarith only [hsmall, hεd, this]
          have hY_ge : ε * (B.card : ℝ) ≤ ((C.image Subtype.val).card : ℝ) := by
            rw [hB, Finset.card_image_of_injective _ Subtype.val_injective]
            have hC_ge_r : (m : ℝ) - (s.card : ℝ) ≤ (C.card : ℝ) := by
              have : ((m - s.card : ℕ) : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hC_ge
              rwa [Nat.cast_sub hs_le_m] at this
            have : (0 : ℝ) < (m : ℝ) := by positivity
            nlinarith only [hlarge, hC_ge_r, hεd, this]
          have hC_pos : 0 < C.card := by omega
          rcases exists_arc_of_lowerSuperregular hreg (by linarith)
              (fun x hx => by rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2)
              (fun y hy => by rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩; exact b.2)
              hX_ge hY_ge
              (by rw [Finset.card_image_of_injective _ Subtype.val_injective]; omega)
              (by rw [Finset.card_image_of_injective _ Subtype.val_injective]; omega) with
            ⟨x, hx, y, hy, hxy⟩
          rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
          exact (Finset.mem_sdiff.mp hb).2
            (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩)
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall with ⟨f, hf_inj, hf_mem⟩
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [hcardA, hcardB]⟩
  exact ⟨Equiv.ofBijective f hf_bij, fun a => (Finset.mem_filter.mp (hf_mem a)).2⟩

end LowerSuperreg

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One
