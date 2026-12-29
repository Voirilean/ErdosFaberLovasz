import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupAux

/-!
# Superregularizing a cyclic sequence of ε-regular pairs

Proves `ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupAux.CyclicSuperregStatement`:
given a partition `V = V0' ∪ Vc' 0 ∪ ... ∪ Vc' (L - 1)` into equal clusters of size `m' ≥ 2`
and a reduced digraph `R` whose pairs are `(ε / 4, ≥ 2 d)`-regular and which contains the
cyclic Hamilton cycle `i → i + 1`, deleting exactly `s = ⌊(ε / 2) m'⌋` vertices per cluster
(containing all vertices with low out-degree to the next cluster or low in-degree from the
previous cluster) and moving them into `V0'` produces an `(ε, ≥ d)`-superregular cyclic
blow-up setup.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Sreg

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupAux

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

private lemma badOut_card_lt {V : Type} [Fintype V] [DecidableEq V]
    {ε d : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {m' : ℕ} (hm' : 0 < m')
    {D : Finset (V × V)} {A B : Finset V}
    (hA : A.card = m') (hB : B.card = m')
    (hreg : IsEpsRegular (ε / 4) D A B)
    (hdens : 2 * d ≤ pairDensity D A B) :
    ((A.filter (fun a => (pairArcCard D {a} B : ℝ) < (2 * d - ε / 4) * (m' : ℝ))).card : ℝ) <
      (ε / 4) * (m' : ℝ) := by
  set X := A.filter (fun a => (pairArcCard D {a} B : ℝ) < (2 * d - ε / 4) * (m' : ℝ))
  by_contra hle
  push_neg at hle
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (by positivity) hle
  have hX_ne : X.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hX_pos)
  have hregXB : |pairDensity D A B - pairDensity D X B| ≤ ε / 4 := by
    apply hreg X B (Finset.filter_subset _ _) (Finset.Subset.refl B)
    · simpa [hA] using hle
    · rw [hB]; nlinarith
  have hdensXB : 2 * d - ε / 4 ≤ pairDensity D X B := by
    have := (abs_sub_le_iff.mp hregXB).1
    linarith
  have hsum_lt : (pairArcCard D X B : ℝ) < (X.card : ℝ) * ((2 * d - ε / 4) * (m' : ℝ)) := by
    rw [pairArcCard_eq_sum_left, Nat.cast_sum]
    calc
      ∑ a ∈ X, (pairArcCard D {a} B : ℝ)
          < ∑ _a ∈ X, (2 * d - ε / 4) * (m' : ℝ) := by
            apply Finset.sum_lt_sum_of_nonempty hX_ne
            intro a ha
            exact (Finset.mem_filter.mp ha).2
      _ = (X.card : ℝ) * ((2 * d - ε / 4) * (m' : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hdens_lt : pairDensity D X B < 2 * d - ε / 4 := by
    unfold pairDensity
    rw [hB, div_lt_iff₀ (mul_pos hX_pos hm'_pos)]
    linarith
  linarith

private lemma badIn_card_lt {V : Type} [Fintype V] [DecidableEq V]
    {ε d : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {m' : ℕ} (hm' : 0 < m')
    {D : Finset (V × V)} {A B : Finset V}
    (hA : A.card = m') (hB : B.card = m')
    (hreg : IsEpsRegular (ε / 4) D A B)
    (hdens : 2 * d ≤ pairDensity D A B) :
    ((B.filter (fun b => (pairArcCard D A {b} : ℝ) < (2 * d - ε / 4) * (m' : ℝ))).card : ℝ) <
      (ε / 4) * (m' : ℝ) := by
  set Y := B.filter (fun b => (pairArcCard D A {b} : ℝ) < (2 * d - ε / 4) * (m' : ℝ))
  by_contra hle
  push_neg at hle
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'
  have hY_pos : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (by positivity) hle
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hY_pos)
  have hregAY : |pairDensity D A B - pairDensity D A Y| ≤ ε / 4 := by
    apply hreg A Y (Finset.Subset.refl A) (Finset.filter_subset _ _)
    · rw [hA]; nlinarith
    · simpa [hB] using hle
  have hdensAY : 2 * d - ε / 4 ≤ pairDensity D A Y := by
    have := (abs_sub_le_iff.mp hregAY).1
    linarith
  have hsum_lt : (pairArcCard D A Y : ℝ) < (Y.card : ℝ) * ((2 * d - ε / 4) * (m' : ℝ)) := by
    rw [pairArcCard_eq_sum_right, Nat.cast_sum]
    calc
      ∑ b ∈ Y, (pairArcCard D A {b} : ℝ)
          < ∑ _b ∈ Y, (2 * d - ε / 4) * (m' : ℝ) := by
            apply Finset.sum_lt_sum_of_nonempty hY_ne
            intro b hb
            exact (Finset.mem_filter.mp hb).2
      _ = (Y.card : ℝ) * ((2 * d - ε / 4) * (m' : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hdens_lt : pairDensity D A Y < 2 * d - ε / 4 := by
    unfold pairDensity
    rw [hA, div_lt_iff₀ (mul_pos hm'_pos hY_pos)]
    linarith
  linarith

end Helpers

/-- Proof of `CyclicSuperregStatement`. -/
theorem cyclic_superreg : CyclicSuperregStatement := by
  intro α ν τ ε d hα hα1 hτ hτ1 hν hντ hd hd1 hε hεd
  refine ⟨2, by omega, ?_⟩
  intro V _ _ L m' hL hm'2 D V0' Vc' R hVc'_card hVc'_disj hV0'_disj hV0'_card hcover
    hR_loop hR_exp hR_deg hR_reg hR_cyc
  classical
  have hε1 : ε ≤ 1 := by linarith
  have hm'_pos : 0 < m' := by omega
  set s : ℕ := Nat.floor ((ε / 2) * (m' : ℝ))
  have hs_le_real : (s : ℝ) ≤ (ε / 2) * (m' : ℝ) :=
    Nat.floor_le (by positivity)
  have h2s_le_m' : 2 * s ≤ m' := by
    have hreal : (2 * s : ℝ) ≤ (m' : ℝ) := by
      have : (ε / 2) * (m' : ℝ) ≤ (1 / 2) * (m' : ℝ) := by nlinarith
      push_cast
      linarith
    exact_mod_cast hreal
  have hs_le_m' : s ≤ m' := by omega
  set badOut : Fin L → Finset V := fun i =>
    (Vc' i).filter (fun a => (pairArcCard D {a} (Vc' (cycSucc hL i)) : ℝ) <
      (2 * d - ε / 4) * (m' : ℝ))
  set badIn : Fin L → Finset V := fun i =>
    (Vc' i).filter (fun b => (pairArcCard D (Vc' (cycPred hL i)) {b} : ℝ) <
      (2 * d - ε / 4) * (m' : ℝ))
  set bad : Fin L → Finset V := fun i => badOut i ∪ badIn i
  have hbad_sub : ∀ i : Fin L, bad i ⊆ Vc' i := fun i =>
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hbad_card : ∀ i : Fin L, (bad i).card ≤ s := by
    intro i
    have hout : ((badOut i).card : ℝ) < (ε / 4) * (m' : ℝ) := by
      have hpair := hR_reg (i, cycSucc hL i) (hR_cyc i)
      exact badOut_card_lt hε hε1 hm'_pos (hVc'_card i) (hVc'_card (cycSucc hL i))
        hpair.1 hpair.2
    have hin : ((badIn i).card : ℝ) < (ε / 4) * (m' : ℝ) := by
      have hcyc' : (cycPred hL i, i) ∈ R := by
        simpa [cycSucc_cycPred hL i] using hR_cyc (cycPred hL i)
      have hpair := hR_reg (cycPred hL i, i) hcyc'
      exact badIn_card_lt hε hε1 hm'_pos (hVc'_card (cycPred hL i)) (hVc'_card i)
        hpair.1 hpair.2
    have hsum : ((bad i).card : ℝ) ≤ (ε / 2) * (m' : ℝ) := by
      have hle : (bad i).card ≤ (badOut i).card + (badIn i).card :=
        Finset.card_union_le _ _
      have hleR : ((bad i).card : ℝ) ≤ ((badOut i).card : ℝ) + ((badIn i).card : ℝ) := by
        exact_mod_cast hle
      linarith
    exact Nat.le_floor hsum
  have hex_rm : ∀ i : Fin L, ∃ rm : Finset V, bad i ⊆ rm ∧ rm ⊆ Vc' i ∧ rm.card = s := by
    intro i
    have hdiff_card : s - (bad i).card ≤ (Vc' i \ bad i).card := by
      rw [Finset.card_sdiff (hbad_sub i), hVc'_card i]
      have := hbad_card i
      omega
    obtain ⟨extra, hextra_sub, hextra_card⟩ :=
      Finset.exists_subset_card_eq hdiff_card
    refine ⟨bad i ∪ extra, Finset.subset_union_left, ?_, ?_⟩
    · exact Finset.union_subset (hbad_sub i)
        (Finset.Subset.trans hextra_sub Finset.sdiff_subset)
    · have hdisj : Disjoint (bad i) extra :=
        Finset.disjoint_of_subset_right hextra_sub disjoint_sdiff_self_right
      rw [Finset.card_union_of_disjoint hdisj, hextra_card]
      have := hbad_card i
      omega
  choose rm hbad_rm hrm_sub hrm_card using hex_rm
  set m : ℕ := m' - s
  set Vc : Fin L → Finset V := fun i => Vc' i \ rm i
  set V0 : Finset V := V0' ∪ Finset.univ.biUnion rm
  have hm_pos : 0 < m := by omega
  have hm_real : (m : ℝ) = (m' : ℝ) - (s : ℝ) := Nat.cast_sub hs_le_m'
  have hm_ge_half : (1 / 2 : ℝ) * (m' : ℝ) ≤ (m : ℝ) := by
    have : (s : ℝ) ≤ (1 / 2 : ℝ) * (m' : ℝ) := by
      have : (2 * s : ℝ) ≤ (m' : ℝ) := by exact_mod_cast h2s_le_m'
      linarith
    linarith
  have hm_le_m' : (m : ℝ) ≤ (m' : ℝ) := by
    have : m ≤ m' := Nat.sub_le m' s
    exact_mod_cast this
  have hVc_card : ∀ i : Fin L, (Vc i).card = m := by
    intro i
    rw [Finset.card_sdiff (hrm_sub i), hVc'_card i, hrm_card i]
  have hLm'_le_N : (L * m' : ℝ) ≤ (Fintype.card V : ℝ) := by
    have hcard_bi : (Finset.univ.biUnion Vc').card = L * m' := by
      rw [Finset.card_biUnion]
      · simp [hVc'_card]
      · intro i _ j _ hij
        exact hVc'_disj i j hij
    have hle : (Finset.univ.biUnion Vc').card ≤ Fintype.card V :=
      Finset.card_le_univ _
    rw [hcard_bi] at hle
    exact_mod_cast hle
  refine ⟨V0, m, Vc, ?_⟩
  refine ⟨hm_pos, hVc_card, ?_, ?_, ?_, ?_, hR_loop, hR_exp, hR_deg, ?_, hR_cyc, ?_, ?_⟩
  · -- Pairwise disjointness of Vc
    intro i j hij
    exact (hVc'_disj i j hij).mono Finset.sdiff_subset Finset.sdiff_subset
  · -- Disjoint V0 (Vc i)
    intro i
    rw [Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset (hV0'_disj i), ?_⟩
    rw [Finset.disjoint_biUnion_left]
    intro j _
    by_cases hij : j = i
    · subst hij
      exact disjoint_sdiff_self_right
    · exact (hVc'_disj j i hij).mono (hrm_sub j) Finset.sdiff_subset
  · -- |V0| ≤ ε |V|
    have hbi_le : (Finset.univ.biUnion rm).card ≤ L * s := by
      calc
        (Finset.univ.biUnion rm).card ≤ ∑ i : Fin L, (rm i).card := Finset.card_biUnion_le
        _ = L * s := by simp [hrm_card]
    have hV0_le : V0.card ≤ V0'.card + L * s :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left hbi_le _)
    have hV0_leR : (V0.card : ℝ) ≤ (V0'.card : ℝ) + (L : ℝ) * (s : ℝ) := by
      exact_mod_cast hV0_le
    have hLs_le : (L : ℝ) * (s : ℝ) ≤ (ε / 2) * (Fintype.card V : ℝ) := by
      calc
        (L : ℝ) * (s : ℝ) ≤ (L : ℝ) * ((ε / 2) * (m' : ℝ)) :=
          mul_le_mul_of_nonneg_left hs_le_real (Nat.cast_nonneg L)
        _ = (ε / 2) * ((L : ℝ) * (m' : ℝ)) := by ring
        _ ≤ (ε / 2) * (Fintype.card V : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa [Nat.cast_mul] using hLm'_le_N
    have hN_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    have h34 : (3 / 4 * ε) * (Fintype.card V : ℝ) ≤ ε * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hN_nn
    linarith
  · -- Covering of V
    intro v
    rcases hcover v with hv0 | ⟨i, hvi⟩
    · exact Or.inl (Finset.mem_union_left _ hv0)
    · by_cases hrmv : v ∈ rm i
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hrmv⟩))
      · exact Or.inr ⟨i, Finset.mem_sdiff.mpr ⟨hvi, hrmv⟩⟩
  · -- Regularity and density ≥ d for all p ∈ R
    intro p hp
    have hpair := hR_reg p hp
    have hq_le_m : (ε / 4) * (m' : ℝ) ≤ (m : ℝ) := by
      have h1 : (ε / 4) * (m' : ℝ) ≤ (1 / 2) * (m' : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m')
      linarith
    have hq_le_em : (ε / 4) * (m' : ℝ) ≤ ε * (m : ℝ) := by
      have h1 : ε * ((1 / 2 : ℝ) * (m' : ℝ)) ≤ ε * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hm_ge_half hε.le
      have h2 : (ε / 4) * (m' : ℝ) ≤ ε * ((1 / 2 : ℝ) * (m' : ℝ)) := by
        have : (ε / 4) * (m' : ℝ) ≤ (ε / 2) * (m' : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m')
        linarith
      linarith
    have hbase : |pairDensity D (Vc' p.1) (Vc' p.2) - pairDensity D (Vc p.1) (Vc p.2)| ≤ ε / 4 := by
      apply hpair.1 (Vc p.1) (Vc p.2) Finset.sdiff_subset Finset.sdiff_subset
      · rw [hVc'_card p.1, hVc_card p.1]; exact hq_le_m
      · rw [hVc'_card p.2, hVc_card p.2]; exact hq_le_m
    refine ⟨?_, ?_⟩
    · intro X Y hX hY hXc hYc
      have hXY : |pairDensity D (Vc' p.1) (Vc' p.2) - pairDensity D X Y| ≤ ε / 4 := by
        apply hpair.1 X Y (Finset.Subset.trans hX Finset.sdiff_subset)
          (Finset.Subset.trans hY Finset.sdiff_subset)
        · rw [hVc'_card p.1]
          rw [hVc_card p.1] at hXc
          linarith
        · rw [hVc'_card p.2]
          rw [hVc_card p.2] at hYc
          linarith
      have htri :
          |pairDensity D (Vc p.1) (Vc p.2) - pairDensity D X Y| ≤
            |pairDensity D (Vc' p.1) (Vc' p.2) - pairDensity D (Vc p.1) (Vc p.2)| +
              |pairDensity D (Vc' p.1) (Vc' p.2) - pairDensity D X Y| := by
        rw [abs_sub_comm (pairDensity D (Vc' p.1) (Vc' p.2)) (pairDensity D (Vc p.1) (Vc p.2))]
        exact abs_sub_le _ _ _
      linarith
    · have := (abs_sub_le_iff.mp hbase).1
      linarith [hpair.2]
  · -- Minimum out-degree along cyclic edges
    intro i a ha
    have ha_in : a ∈ Vc' i := (Finset.mem_sdiff.mp ha).1
    have ha_nrm : a ∉ rm i := (Finset.mem_sdiff.mp ha).2
    have ha_nbadOut : a ∉ badOut i := fun h =>
      ha_nrm (hbad_rm i (Finset.mem_union_left _ h))
    have hdeg_old : (2 * d - ε / 4) * (m' : ℝ) ≤
        (pairArcCard D {a} (Vc' (cycSucc hL i)) : ℝ) := by
      by_contra hlt
      push_neg at hlt
      exact ha_nbadOut (Finset.mem_filter.mpr ⟨ha_in, hlt⟩)
    have hsdiff := pairArcCard_singleton_sdiff D a (Vc' (cycSucc hL i)) (rm (cycSucc hL i))
    rw [hrm_card (cycSucc hL i)] at hsdiff
    have hsdiffR : (pairArcCard D {a} (Vc' (cycSucc hL i)) : ℝ) ≤
        (pairArcCard D {a} (Vc (cycSucc hL i)) : ℝ) + (s : ℝ) := by
      exact_mod_cast hsdiff
    have hdm : (d - ε) * (m : ℝ) ≤ (d - ε) * (m' : ℝ) :=
      mul_le_mul_of_nonneg_left hm_le_m' (by linarith)
    have hdm' : (d - ε) * (m' : ℝ) ≤ (2 * d - 3 * ε / 4) * (m' : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m')
    linarith
  · -- Minimum in-degree along cyclic edges
    intro i b hb
    set j : Fin L := cycSucc hL i
    have hpred : cycPred hL j = i := cycPred_cycSucc hL i
    have hb_in : b ∈ Vc' j := (Finset.mem_sdiff.mp hb).1
    have hb_nrm : b ∉ rm j := (Finset.mem_sdiff.mp hb).2
    have hb_nbadIn : b ∉ badIn j := fun h =>
      hb_nrm (hbad_rm j (Finset.mem_union_right _ h))
    have hdeg_old : (2 * d - ε / 4) * (m' : ℝ) ≤ (pairArcCard D (Vc' i) {b} : ℝ) := by
      by_contra hlt
      push_neg at hlt
      exact hb_nbadIn (Finset.mem_filter.mpr ⟨hb_in, by simpa [hpred] using hlt⟩)
    have hsdiff := pairArcCard_sdiff_singleton D (Vc' i) (rm i) b
    rw [hrm_card i] at hsdiff
    have hsdiffR : (pairArcCard D (Vc' i) {b} : ℝ) ≤
        (pairArcCard D (Vc i) {b} : ℝ) + (s : ℝ) := by
      exact_mod_cast hsdiff
    have hdm : (d - ε) * (m : ℝ) ≤ (d - ε) * (m' : ℝ) :=
      mul_le_mul_of_nonneg_left hm_le_m' (by linarith)
    have hdm' : (d - ε) * (m' : ℝ) ≤ (2 * d - 3 * ε / 4) * (m' : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m')
    linarith

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Sreg
