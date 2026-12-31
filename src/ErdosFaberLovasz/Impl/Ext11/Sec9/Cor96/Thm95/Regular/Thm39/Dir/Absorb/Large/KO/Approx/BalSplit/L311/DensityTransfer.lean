import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoTrueAux

/-!
# Pair-density preservation and (super)regularity transfer for Lemma 3.11

From an `η`-uniform `ℓ`-refinement with `2 * ℓ * η ≤ ε`, proves that every
subcluster pair `(A', B') ⊆ (A, B)` preserves `pairDensity` within `ε`, and
transfers `(ε, d)`-regularity and `(ε, d)`-superregularity to `(ε', d)`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.BalSplit.L311.DensityTransfer

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux

lemma outCardInto_le_card {V : Type} [DecidableEq V]
    (H : Finset (V × V)) (x : V) (A : Finset V) :
    outCardInto H x A ≤ A.card := by
  unfold outCardInto
  calc (H.filter (fun a => a.1 = x ∧ a.2 ∈ A)).card
      ≤ (A.image (fun y => (x, y))).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter] at hp
        exact Finset.mem_image.mpr ⟨p.2, hp.2.2, Prod.ext hp.2.1.symm rfl⟩
    _ ≤ A.card := Finset.card_image_le

lemma inCardInto_le_card {V : Type} [DecidableEq V]
    (H : Finset (V × V)) (x : V) (A : Finset V) :
    inCardInto H x A ≤ A.card := by
  unfold inCardInto
  calc (H.filter (fun a => a.2 = x ∧ a.1 ∈ A)).card
      ≤ (A.image (fun y => (y, x))).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter] at hp
        exact Finset.mem_image.mpr ⟨p.1, hp.2.2, Prod.ext rfl hp.2.1.symm⟩
    _ ≤ A.card := Finset.card_image_le

lemma outCardInto_mono {V : Type} [DecidableEq V]
    (H : Finset (V × V)) (x : V) {A' A : Finset V} (h : A' ⊆ A) :
    outCardInto H x A' ≤ outCardInto H x A := by
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, h hp.2.2⟩

lemma inCardInto_mono {V : Type} [DecidableEq V]
    (H : Finset (V × V)) (x : V) {A' A : Finset V} (h : A' ⊆ A) :
    inCardInto H x A' ≤ inCardInto H x A := by
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, h hp.2.2⟩

lemma pairArcCard_eq_sum_outCardInto {V : Type} [DecidableEq V]
    (H : Finset (V × V)) (A B : Finset V) :
    pairArcCard H A B = ∑ a ∈ A, outCardInto H a B := by
  unfold pairArcCard outCardInto
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hpH, hp1, hp2⟩
      exact ⟨p.1, hp1, hpH, rfl, hp2⟩
    · rintro ⟨a, ha, hpH, rfl, hp2⟩
      exact ⟨hpH, ha, hp2⟩
  · intro a₁ _ a₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    exact hne (hp1.2.1.symm.trans hp2.2.1)

lemma pairArcCard_eq_sum_inCardInto {V : Type} [DecidableEq V]
    (H : Finset (V × V)) (A B : Finset V) :
    pairArcCard H A B = ∑ b ∈ B, inCardInto H b A := by
  unfold pairArcCard inCardInto
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hpH, hp1, hp2⟩
      exact ⟨p.2, hp2, hpH, rfl, hp1⟩
    · rintro ⟨b, hb, hpH, rfl, hp1⟩
      exact ⟨hpH, hp1, hb⟩
  · intro b₁ _ b₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    exact hne (hp1.2.1.symm.trans hp2.2.1)

private lemma deg_approx_all {η ℓ q d d' : ℝ}
    (hη0 : 0 < η) (hℓ : 1 ≤ ℓ) (hq0 : 0 ≤ q)
    (hd0 : 0 ≤ d) (hd'0 : 0 ≤ d') (hd'le : d' ≤ d) (hd_top : d ≤ ℓ * q)
    (hunif : η * (ℓ * q) ≤ d → |d' - d / ℓ| ≤ η * (d / ℓ)) :
    |d' - d / ℓ| ≤ ℓ * η * q := by
  have hℓpos : 0 < ℓ := by linarith
  by_cases hbig : η * (ℓ * q) ≤ d
  · have h1 := hunif hbig
    have h2 : d / ℓ ≤ q := by rw [div_le_iff₀ hℓpos]; linarith
    have h3 : η * (d / ℓ) ≤ η * q := mul_le_mul_of_nonneg_left h2 (le_of_lt hη0)
    have hηq0 : 0 ≤ η * q := mul_nonneg (le_of_lt hη0) hq0
    have h4 : η * q ≤ ℓ * (η * q) := le_mul_of_one_le_left hηq0 hℓ
    linarith
  · push_neg at hbig
    have hdiv_le : d / ℓ ≤ d := div_le_self hd0 hℓ
    have hdiv_nonneg : 0 ≤ d / ℓ := div_nonneg hd0 (le_of_lt hℓpos)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- From `η`-uniformity of `A' ⊆ A` and `B' ⊆ B` (`|A| = |B| = ℓ * q`,
`|A'| = |B'| = q`), the pair density changes by at most `2 * ℓ * η`. -/
theorem density_diff_of_uniform {V : Type} [DecidableEq V]
    {H : Finset (V × V)} {A B A' B' : Finset V} {ℓ q : ℕ} {η : ℝ}
    (hη0 : 0 < η) (hℓ : 1 ≤ ℓ) (hq : 1 ≤ q)
    (hA : A.card = ℓ * q) (hB : B.card = ℓ * q)
    (hA' : A'.card = q) (hB' : B'.card = q)
    (hA'A : A' ⊆ A) (hB'B : B' ⊆ B)
    (hout : ∀ a ∈ A', η * (B.card : ℝ) ≤ (outCardInto H a B : ℝ) →
      |(outCardInto H a B' : ℝ) - (outCardInto H a B : ℝ) / (ℓ : ℝ)| ≤
        η * ((outCardInto H a B : ℝ) / (ℓ : ℝ)))
    (hin : ∀ b ∈ B, η * (A.card : ℝ) ≤ (inCardInto H b A : ℝ) →
      |(inCardInto H b A' : ℝ) - (inCardInto H b A : ℝ) / (ℓ : ℝ)| ≤
        η * ((inCardInto H b A : ℝ) / (ℓ : ℝ))) :
    |pairDensity H A' B' - pairDensity H A B| ≤ 2 * (ℓ : ℝ) * η := by
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hAcast : (A.card : ℝ) = (ℓ : ℝ) * (q : ℝ) := by exact_mod_cast hA
  have hBcast : (B.card : ℝ) = (ℓ : ℝ) * (q : ℝ) := by exact_mod_cast hB
  have hA'cast : (A'.card : ℝ) = (q : ℝ) := by exact_mod_cast hA'
  have hB'cast : (B'.card : ℝ) = (q : ℝ) := by exact_mod_cast hB'
  -- Step 1: |pairDensity H A' B' - pairDensity H A' B| ≤ ℓ * η
  have hstep1 : |pairDensity H A' B' - pairDensity H A' B| ≤ (ℓ : ℝ) * η := by
    have hsum :
        |((pairArcCard H A' B' : ℝ) - (pairArcCard H A' B : ℝ) / (ℓ : ℝ))| ≤
          (q : ℝ) * ((ℓ : ℝ) * η * (q : ℝ)) := by
      rw [pairArcCard_eq_sum_outCardInto H A' B', pairArcCard_eq_sum_outCardInto H A' B]
      push_cast
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      calc |∑ a ∈ A', ((outCardInto H a B' : ℝ) - (outCardInto H a B : ℝ) / (ℓ : ℝ))|
          ≤ ∑ a ∈ A', |(outCardInto H a B' : ℝ) - (outCardInto H a B : ℝ) / (ℓ : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ A', ((ℓ : ℝ) * η * (q : ℝ)) := by
            apply Finset.sum_le_sum
            intro a ha
            apply deg_approx_all hη0 hℓ1 (le_of_lt hqpos) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            · exact_mod_cast outCardInto_mono H a hB'B
            · rw [← hBcast]; exact_mod_cast outCardInto_le_card H a B
            · intro hbig; rw [← hBcast] at hbig; exact hout a ha hbig
        _ = (q : ℝ) * ((ℓ : ℝ) * η * (q : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hA'cast]
    have hrew : pairDensity H A' B' - pairDensity H A' B =
        ((pairArcCard H A' B' : ℝ) - (pairArcCard H A' B : ℝ) / (ℓ : ℝ)) / ((q : ℝ) * (q : ℝ)) := by
      unfold pairDensity
      rw [hA'cast, hB'cast, hBcast]
      field_simp [ne_of_gt hℓpos, ne_of_gt hqpos]; ring
    rw [hrew, abs_div, abs_of_pos (by positivity : 0 < (q : ℝ) * (q : ℝ)),
      div_le_iff₀ (by positivity : 0 < (q : ℝ) * (q : ℝ))]
    linarith
  -- Step 2: |pairDensity H A' B - pairDensity H A B| ≤ ℓ * η
  have hstep2 : |pairDensity H A' B - pairDensity H A B| ≤ (ℓ : ℝ) * η := by
    have hsum :
        |((pairArcCard H A' B : ℝ) - (pairArcCard H A B : ℝ) / (ℓ : ℝ))| ≤
          ((ℓ : ℝ) * (q : ℝ)) * ((ℓ : ℝ) * η * (q : ℝ)) := by
      rw [pairArcCard_eq_sum_inCardInto H A' B, pairArcCard_eq_sum_inCardInto H A B]
      push_cast
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      calc |∑ b ∈ B, ((inCardInto H b A' : ℝ) - (inCardInto H b A : ℝ) / (ℓ : ℝ))|
          ≤ ∑ b ∈ B, |(inCardInto H b A' : ℝ) - (inCardInto H b A : ℝ) / (ℓ : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ B, ((ℓ : ℝ) * η * (q : ℝ)) := by
            apply Finset.sum_le_sum
            intro b hb
            apply deg_approx_all hη0 hℓ1 (le_of_lt hqpos) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            · exact_mod_cast inCardInto_mono H b hA'A
            · rw [← hAcast]; exact_mod_cast inCardInto_le_card H b A
            · intro hbig; rw [← hAcast] at hbig; exact hin b hb hbig
        _ = ((ℓ : ℝ) * (q : ℝ)) * ((ℓ : ℝ) * η * (q : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hBcast]
    have hrew : pairDensity H A' B - pairDensity H A B =
        ((pairArcCard H A' B : ℝ) - (pairArcCard H A B : ℝ) / (ℓ : ℝ)) /
          ((q : ℝ) * ((ℓ : ℝ) * (q : ℝ))) := by
      unfold pairDensity
      rw [hA'cast, hAcast, hBcast]
      field_simp [ne_of_gt hℓpos, ne_of_gt hqpos]; ring
    rw [hrew, abs_div, abs_of_pos (by positivity : 0 < (q : ℝ) * ((ℓ : ℝ) * (q : ℝ))),
      div_le_iff₀ (by positivity : 0 < (q : ℝ) * ((ℓ : ℝ) * (q : ℝ)))]
    linarith
  have htri : |pairDensity H A' B' - pairDensity H A B| ≤
      |pairDensity H A' B' - pairDensity H A' B| +
      |pairDensity H A' B - pairDensity H A B| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (pairDensity H A' B' - pairDensity H A' B)
        (pairDensity H A' B - pairDensity H A B)
  linarith

private lemma pairArcCard_singleton_left {V : Type} [DecidableEq V]
    (H : Finset (V × V)) (a : V) (B : Finset V) :
    pairArcCard H {a} B = outCardInto H a B := by
  simp [pairArcCard, outCardInto]

private lemma pairArcCard_singleton_right {V : Type} [DecidableEq V]
    (H : Finset (V × V)) (A : Finset V) (b : V) :
    pairArcCard H A {b} = inCardInto H b A := by
  simp [pairArcCard, inCardInto, and_comm]

private lemma cl_card {V : Type} [Fintype V] [DecidableEq V] {L m : ℕ}
    (P : EqualPartition V L m) (i : Fin L) : (P.cl i).card = m :=
  P.hcard i

theorem transfer_epsDRegular {V : Type} [Fintype V] [DecidableEq V]
    {ε ε' d : ℝ} {ℓ k m : ℕ}
    (hε0 : 0 < ε) (h100ε : 100 * ε ≤ ε') (hℓε : (ℓ : ℝ) * ε ≤ ε')
    (hℓ : 1 ≤ ℓ) (hdiv : ℓ ∣ m)
    {P : EqualPartition V k m} {P' : EqualPartition V (k * ℓ) (m / ℓ)}
    {H : Finset (V × V)} {i w : Fin k} {i' w' : Fin (k * ℓ)}
    (hi : P'.cl i' ⊆ P.cl i) (hw : P'.cl w' ⊆ P.cl w)
    (hdens : |pairDensity H (P'.cl i') (P'.cl w') - pairDensity H (P.cl i) (P.cl w)| ≤ ε)
    (hreg : IsEpsDRegular ε d H (P.cl i) (P.cl w)) :
    IsEpsDRegular ε' d H (P'.cl i') (P'.cl w') := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ)
  have hcard_m' : ((m / ℓ : ℕ) : ℝ) = (m : ℝ) / (ℓ : ℝ) := Nat.cast_div hdiv (ne_of_gt hℓpos)
  refine ⟨?_, ?_⟩
  · intro X Y hX hY hXcard hYcard
    have hXlarge : ε * ((P.cl i).card : ℝ) ≤ (X.card : ℝ) := by
      have h1 : ε * ((P.cl i).card : ℝ) = ((ℓ : ℝ) * ε) * ((P'.cl i').card : ℝ) := by
        rw [cl_card P i, cl_card P' i', hcard_m']
        field_simp [ne_of_gt hℓpos]; ring
      have h2 := mul_le_mul_of_nonneg_right hℓε (Nat.cast_nonneg (P'.cl i').card)
      linarith
    have hYlarge : ε * ((P.cl w).card : ℝ) ≤ (Y.card : ℝ) := by
      have h1 : ε * ((P.cl w).card : ℝ) = ((ℓ : ℝ) * ε) * ((P'.cl w').card : ℝ) := by
        rw [cl_card P w, cl_card P' w', hcard_m']
        field_simp [ne_of_gt hℓpos]; ring
      have h2 := mul_le_mul_of_nonneg_right hℓε (Nat.cast_nonneg (P'.cl w').card)
      linarith
    have hparent := hreg.1 X Y (hX.trans hi) (hY.trans hw) hXlarge hYlarge
    have htri :
        |pairDensity H (P'.cl i') (P'.cl w') - pairDensity H X Y| ≤
          |pairDensity H (P'.cl i') (P'.cl w') - pairDensity H (P.cl i) (P.cl w)| +
          |pairDensity H (P.cl i) (P.cl w) - pairDensity H X Y| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le
          (pairDensity H (P'.cl i') (P'.cl w') - pairDensity H (P.cl i) (P.cl w))
          (pairDensity H (P.cl i) (P.cl w) - pairDensity H X Y)
    linarith
  · have htri :
        |pairDensity H (P'.cl i') (P'.cl w') - d| ≤
          |pairDensity H (P'.cl i') (P'.cl w') - pairDensity H (P.cl i) (P.cl w)| +
          |pairDensity H (P.cl i) (P.cl w) - d| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le
          (pairDensity H (P'.cl i') (P'.cl w') - pairDensity H (P.cl i) (P.cl w))
          (pairDensity H (P.cl i) (P.cl w) - d)
    have h2 := hreg.2
    linarith

private lemma transfer_deg_bound {ε ε' d m_real ℓ_real deg deg' : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hd1 : d ≤ 1)
    (h100ε : 100 * ε ≤ ε') (h100d : 100 * ε ≤ d)
    (hℓpos : 0 < ℓ_real) (hm0 : 0 ≤ m_real)
    (hparent : |deg - d * m_real| ≤ ε * m_real)
    (hunif : ε * m_real ≤ deg → |deg' - deg / ℓ_real| ≤ ε * (deg / ℓ_real)) :
    |deg' - d * (m_real / ℓ_real)| ≤ ε' * (m_real / ℓ_real) := by
  have hm'0 : 0 ≤ m_real / ℓ_real := div_nonneg hm0 (le_of_lt hℓpos)
  have hdeg_lo : (d - ε) * m_real ≤ deg := by have := (abs_le.mp hparent).1; linarith
  have hdeg_hi : deg ≤ (d + ε) * m_real := by have := (abs_le.mp hparent).2; linarith
  have hdeg_ge_eps : ε * m_real ≤ deg := by nlinarith
  have hu := hunif hdeg_ge_eps
  have hdiv_parent : |deg / ℓ_real - d * (m_real / ℓ_real)| ≤ ε * (m_real / ℓ_real) := by
    have hrew : deg / ℓ_real - d * (m_real / ℓ_real) = (deg - d * m_real) / ℓ_real := by ring
    rw [hrew, abs_div, abs_of_pos hℓpos]
    have hmul : ε * (m_real / ℓ_real) = (ε * m_real) / ℓ_real := by ring
    rw [hmul]
    exact div_le_div_of_nonneg_right hparent (le_of_lt hℓpos)
  have hdeg_div_hi : deg / ℓ_real ≤ 2 * (m_real / ℓ_real) := by
    have h2 : deg ≤ 2 * m_real := by nlinarith
    have h3 := div_le_div_of_nonneg_right h2 (le_of_lt hℓpos)
    simpa [mul_div_assoc] using h3
  have htri :
      |deg' - d * (m_real / ℓ_real)| ≤
        |deg' - deg / ℓ_real| + |deg / ℓ_real - d * (m_real / ℓ_real)| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (deg' - deg / ℓ_real) (deg / ℓ_real - d * (m_real / ℓ_real))
  nlinarith

theorem transfer_superregular {V : Type} [Fintype V] [DecidableEq V]
    {ε ε' d : ℝ} {ℓ k m : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hd1 : d ≤ 1)
    (h100ε : 100 * ε ≤ ε') (h100d : 100 * ε ≤ d) (hℓε : (ℓ : ℝ) * ε ≤ ε')
    (hℓ : 1 ≤ ℓ) (hdiv : ℓ ∣ m)
    {P : EqualPartition V k m} {P' : EqualPartition V (k * ℓ) (m / ℓ)}
    {H : Finset (V × V)} {i w : Fin k} {i' w' : Fin (k * ℓ)}
    (hi : P'.cl i' ⊆ P.cl i) (hw : P'.cl w' ⊆ P.cl w)
    (hunif : IsUniformRef H ε ℓ P P')
    (hdens : |pairDensity H (P'.cl i') (P'.cl w') - pairDensity H (P.cl i) (P.cl w)| ≤ ε)
    (hsup : IsSuperregular ε d H (P.cl i) (P.cl w)) :
    IsSuperregular ε' d H (P'.cl i') (P'.cl w') := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ)
  have hcard_m' : ((m / ℓ : ℕ) : ℝ) = (m : ℝ) / (ℓ : ℝ) := Nat.cast_div hdiv (ne_of_gt hℓpos)
  refine ⟨transfer_epsDRegular hε0 h100ε hℓε hℓ hdiv hi hw hdens hsup.1, ?_, ?_⟩
  · intro a ha
    have hpar := hsup.2.1 a (hi ha)
    rw [pairArcCard_singleton_left, cl_card P w] at hpar
    rw [pairArcCard_singleton_left, cl_card P' w', hcard_m']
    have hu := (hunif a w w' hw).1
    rw [cl_card P w] at hu
    exact transfer_deg_bound hε0 hε1 hd1 h100ε h100d hℓpos (Nat.cast_nonneg m) hpar hu
  · intro b hb
    have hpar := hsup.2.2 b (hw hb)
    rw [pairArcCard_singleton_right, cl_card P i] at hpar
    rw [pairArcCard_singleton_right, cl_card P' i', hcard_m']
    have hu := (hunif b i i' hi).2
    rw [cl_card P i] at hu
    exact transfer_deg_bound hε0 hε1 hd1 h100ε h100d hℓpos (Nat.cast_nonneg m) hpar hu

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.BalSplit.L311.DensityTransfer
