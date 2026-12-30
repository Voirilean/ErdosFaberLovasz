import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoTrueAux
import ErdosFaberLovasz.Specs.Thm39DirKoTrueRefineKit

/-!
# Lemma 3.11 (Osthus--Staden, true form): deterministic transfer from `UniformRefinementCore`

Given an `ε`-uniform `ℓ`-refinement `P'` of an equal partition `P` whose pair densities on
every subcluster pair `(P'.cl i', P'.cl w') ⊆ (P.cl i, P.cl w)` stay within `ε` of the parent
pair density, every `(ε, d)`-regular pair `(P.cl i, P.cl w)` transfers to an `(ε', d)`-regular
pair `(P'.cl i', P'.cl w')`, and every `(ε, d)`-superregular pair transfers to an
`(ε', d)`-superregular pair, under the parameter inequalities `100 * ε ≤ ε'`, `100 * ε ≤ d`,
and `ℓ * ε ≤ ε'`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.L311Derive.Main

open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirKoTrueAux
open ErdosFaberLovasz.Specs.Thm39DirKoTrueRefineKit

private lemma cl_card {V : Type} [Fintype V] [DecidableEq V] {L m : ℕ}
    (P : EqualPartition V L m) (i : Fin L) : (P.cl i).card = m :=
  P.hcard i

private lemma pairArcCard_singleton_left {V : Type} [DecidableEq V]
    (H : Finset (V × V)) (a : V) (B : Finset V) :
    pairArcCard H {a} B = outCardInto H a B := by
  simp [pairArcCard, outCardInto]

private lemma pairArcCard_singleton_right {V : Type} [DecidableEq V]
    (H : Finset (V × V)) (A : Finset V) (b : V) :
    pairArcCard H A {b} = inCardInto H b A := by
  simp [pairArcCard, inCardInto, and_comm]

private lemma transfer_epsDRegular {V : Type} [Fintype V] [DecidableEq V]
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
  have hcard_m' : ((m / ℓ : ℕ) : ℝ) = (m : ℝ) / (ℓ : ℝ) := by
    exact Nat.cast_div hdiv (ne_of_gt hℓpos)
  refine ⟨?_, ?_⟩
  · intro X Y hX hY hXcard hYcard
    have hXsub : X ⊆ P.cl i := hX.trans hi
    have hYsub : Y ⊆ P.cl w := hY.trans hw
    have hXlarge : ε * ((P.cl i).card : ℝ) ≤ (X.card : ℝ) := by
      have h1 : ε * ((P.cl i).card : ℝ) = ((ℓ : ℝ) * ε) * ((P'.cl i').card : ℝ) := by
        rw [cl_card P i, cl_card P' i', hcard_m']
        field_simp [ne_of_gt hℓpos]; ring
      have h2 : ((ℓ : ℝ) * ε) * ((P'.cl i').card : ℝ) ≤ ε' * ((P'.cl i').card : ℝ) :=
        mul_le_mul_of_nonneg_right hℓε (Nat.cast_nonneg _)
      linarith
    have hYlarge : ε * ((P.cl w).card : ℝ) ≤ (Y.card : ℝ) := by
      have h1 : ε * ((P.cl w).card : ℝ) = ((ℓ : ℝ) * ε) * ((P'.cl w').card : ℝ) := by
        rw [cl_card P w, cl_card P' w', hcard_m']
        field_simp [ne_of_gt hℓpos]; ring
      have h2 : ((ℓ : ℝ) * ε) * ((P'.cl w').card : ℝ) ≤ ε' * ((P'.cl w').card : ℝ) :=
        mul_le_mul_of_nonneg_right hℓε (Nat.cast_nonneg _)
      linarith
    have hparent := hreg.1 X Y hXsub hYsub hXlarge hYlarge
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
  have hdeg_lo : (d - ε) * m_real ≤ deg := by
    have := (abs_le.mp hparent).1
    linarith
  have hdeg_hi : deg ≤ (d + ε) * m_real := by
    have := (abs_le.mp hparent).2
    linarith
  have hdeg_ge_eps : ε * m_real ≤ deg := by
    have h1 : ε * m_real ≤ (d - ε) * m_real := by
      nlinarith
    linarith
  have hu := hunif hdeg_ge_eps
  have hdiv_parent : |deg / ℓ_real - d * (m_real / ℓ_real)| ≤ ε * (m_real / ℓ_real) := by
    have hrew : deg / ℓ_real - d * (m_real / ℓ_real) = (deg - d * m_real) / ℓ_real := by
      ring
    rw [hrew, abs_div, abs_of_pos hℓpos]
    have hmul : ε * (m_real / ℓ_real) = (ε * m_real) / ℓ_real := by ring
    rw [hmul]
    exact div_le_div_of_nonneg_right hparent (le_of_lt hℓpos)
  have hdeg_div_hi : deg / ℓ_real ≤ 2 * (m_real / ℓ_real) := by
    have h2 : deg ≤ 2 * m_real := by nlinarith
    have h3 : deg / ℓ_real ≤ (2 * m_real) / ℓ_real :=
      div_le_div_of_nonneg_right h2 (le_of_lt hℓpos)
    simpa [mul_div_assoc] using h3
  have htri :
      |deg' - d * (m_real / ℓ_real)| ≤
        |deg' - deg / ℓ_real| + |deg / ℓ_real - d * (m_real / ℓ_real)| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (deg' - deg / ℓ_real) (deg / ℓ_real - d * (m_real / ℓ_real))
  nlinarith

theorem lemma311_of_core (h : UniformRefinementCore) : Lemma311TrueStatement := by
  intro ε ε' d ℓ t hε0 hε1 hε'0 hε'1 hd0 hd1 hℓ hεε' h100ε h100d hℓε
  obtain ⟨m0, k0, hm0, hk0, hcore⟩ := h.exists_uniform ε ε ℓ t hε0 hε1 (le_of_lt hε0) hℓ
  refine ⟨m0, k0, hm0, hk0, ?_⟩
  intro k m hk hm hkm hdiv V _ _ hV P Gs
  obtain ⟨P', hunif, hdens⟩ := hcore k m hk hm hkm hdiv hV P Gs
  refine ⟨P', hunif, ?_⟩
  intro j i w i' w' hi hw
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ)
  have hcard_m' : ((m / ℓ : ℕ) : ℝ) = (m : ℝ) / (ℓ : ℝ) := by
    exact Nat.cast_div hdiv (ne_of_gt hℓpos)
  have hreg_step :
      IsEpsDRegular ε d (Gs j) (P.cl i) (P.cl w) →
        IsEpsDRegular ε' d (Gs j) (P'.cl i') (P'.cl w') :=
    transfer_epsDRegular hε0 h100ε hℓε hℓ hdiv hi hw (hdens j i w i' w' hi hw)
  refine ⟨?_, hreg_step⟩
  intro hsup
  refine ⟨hreg_step hsup.1, ?_, ?_⟩
  · intro a ha
    have haP : a ∈ P.cl i := hi ha
    have hpar := hsup.2.1 a haP
    rw [pairArcCard_singleton_left, cl_card P w] at hpar
    rw [pairArcCard_singleton_left, cl_card P' w', hcard_m']
    have hu := (hunif.2 j a w w' hw).1
    rw [cl_card P w] at hu
    exact transfer_deg_bound hε0 hε1 hd1 h100ε h100d hℓpos (Nat.cast_nonneg m) hpar hu
  · intro b hb
    have hbP : b ∈ P.cl w := hw hb
    have hpar := hsup.2.2 b hbP
    rw [pairArcCard_singleton_right, cl_card P i] at hpar
    rw [pairArcCard_singleton_right, cl_card P' i', hcard_m']
    have hu := (hunif.2 j b i i' hi).2
    rw [cl_card P i] at hu
    exact transfer_deg_bound hε0 hε1 hd1 h100ε h100d hℓpos (Nat.cast_nonneg m) hpar hu

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.L311Derive.Main
