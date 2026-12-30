import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
import ErdosFaberLovasz.Specs.SecFiveFinPrepPack

/-!
# Helper lemmas for bounded Lemma 3.7 carving (`AsmCarve`)

Provides pair-density monotonicity/congruence lemmas and the 5-reservoir plus
`c`-factor target density vector `carveGamma` used by `AsmCarve.Main`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmCarve.Helpers

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
open ErdosFaberLovasz.Specs.SecFiveFinPrepPack

section BasicHelpers

variable {V : Type} [DecidableEq V]

lemma pairArcCard_le_mul (D : Finset (V × V)) (A B : Finset V) :
    pairArcCard D A B ≤ A.card * B.card := by
  have hsub : D.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B) ⊆ A ×ˢ B := by
    intro a ha
    rw [Finset.mem_filter] at ha
    exact Finset.mem_product.mpr ha.2
  calc
    pairArcCard D A B = (D.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B)).card := rfl
    _ ≤ (A ×ˢ B).card := Finset.card_le_card hsub
    _ = A.card * B.card := Finset.card_product A B

lemma pairDensity_nonneg (D : Finset (V × V)) (A B : Finset V) :
    0 ≤ pairDensity D A B := by
  unfold pairDensity
  positivity

lemma pairDensity_le_one (D : Finset (V × V)) (A B : Finset V) :
    pairDensity D A B ≤ 1 := by
  unfold pairDensity
  by_cases h0 : (A.card : ℝ) * (B.card : ℝ) = 0
  · rw [h0, div_zero]
    norm_num
  · have hpos : 0 < (A.card : ℝ) * (B.card : ℝ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [div_le_one hpos]
    have hle : (pairArcCard D A B : ℝ) ≤ ((A.card * B.card : ℕ) : ℝ) := by
      exact_mod_cast pairArcCard_le_mul D A B
    simpa [Nat.cast_mul] using hle

lemma pairArcCard_eq_of_eq_on {H₁ H₂ : Finset (V × V)} {A B X Y : Finset V}
    (hX : X ⊆ A) (hY : Y ⊆ B)
    (hEq : ∀ a : V × V, a.1 ∈ A → a.2 ∈ B → (a ∈ H₁ ↔ a ∈ H₂)) :
    pairArcCard H₁ X Y = pairArcCard H₂ X Y := by
  unfold pairArcCard
  congr 1
  ext a
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨ha, h1, h2⟩
    exact ⟨(hEq a (hX h1) (hY h2)).mp ha, h1, h2⟩
  · rintro ⟨ha, h1, h2⟩
    exact ⟨(hEq a (hX h1) (hY h2)).mpr ha, h1, h2⟩

lemma pairDensity_eq_of_eq_on {H₁ H₂ : Finset (V × V)} {A B X Y : Finset V}
    (hX : X ⊆ A) (hY : Y ⊆ B)
    (hEq : ∀ a : V × V, a.1 ∈ A → a.2 ∈ B → (a ∈ H₁ ↔ a ∈ H₂)) :
    pairDensity H₁ X Y = pairDensity H₂ X Y := by
  unfold pairDensity
  rw [pairArcCard_eq_of_eq_on hX hY hEq]

lemma isEpsRegular_congr {ε : ℝ} {H₁ H₂ : Finset (V × V)} {A B : Finset V}
    (hEq : ∀ a : V × V, a.1 ∈ A → a.2 ∈ B → (a ∈ H₁ ↔ a ∈ H₂))
    (hreg : IsEpsRegular ε H₁ A B) :
    IsEpsRegular ε H₂ A B := by
  intro X Y hX hY hXsz hYsz
  rw [← pairDensity_eq_of_eq_on (Finset.Subset.refl A) (Finset.Subset.refl B) hEq,
      ← pairDensity_eq_of_eq_on hX hY hEq]
  exact hreg X Y hX hY hXsz hYsz

lemma isEpsDRegular_congr {ε d : ℝ} {H₁ H₂ : Finset (V × V)} {A B : Finset V}
    (hEq : ∀ a : V × V, a.1 ∈ A → a.2 ∈ B → (a ∈ H₁ ↔ a ∈ H₂))
    (hreg : IsEpsDRegular ε d H₁ A B) :
    IsEpsDRegular ε d H₂ A B := by
  refine ⟨isEpsRegular_congr hEq hreg.1, ?_⟩
  rw [← pairDensity_eq_of_eq_on (Finset.Subset.refl A) (Finset.Subset.refl B) hEq]
  exact hreg.2

lemma pairPart_eq_on (D : Finset (V × V)) (A B : Finset V) :
    ∀ a : V × V, a.1 ∈ A → a.2 ∈ B → (a ∈ D ↔ a ∈ pairPart D A B) := by
  intro a ha1 ha2
  simp [pairPart, ha1, ha2]

lemma eps12_pos {ε : ℝ} (hε : 0 < ε) : 0 < eps12 ε :=
  Real.rpow_pos_of_pos hε _

lemma eps12_le_of_le_pow {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (h : ε ≤ δ ^ 12) :
    eps12 ε ≤ δ := by
  unfold eps12
  calc
    ε ^ ((1 : ℝ) / 12) ≤ (δ ^ 12) ^ ((1 : ℝ) / 12) :=
      Real.rpow_le_rpow hε h (by positivity)
    _ = (δ ^ ((12 : ℕ) : ℝ)) ^ ((1 : ℝ) / 12) := by rw [Real.rpow_natCast]
    _ = δ ^ (((12 : ℕ) : ℝ) * ((1 : ℝ) / 12)) := by rw [← Real.rpow_mul hδ]
    _ = δ := by norm_num

end BasicHelpers

section CarveVector

lemma valid_params_extract {α τ' ν η : ℝ} {P : S5Params}
    (hGood : GoodS5Params α τ' ν η P) :
    0 < P.β₁ ∧ P.β₁ < 1 ∧ 0 < P.dH2 ∧ P.dH2 < 1 ∧
      0 < P.β₂ - eps12 P.epsBal ∧ P.α'_42 < 1 ∧
      100 * (P.β₂ - eps12 P.epsBal) ≤ P.α'_42 := by
  rcases hGood.1 with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _,
      hβ₁0, hβ₁1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hdiff0, _, _, hα'1, _, _, _, h100diff, _, _, _, hdH20, hdH21, _⟩
  exact ⟨hβ₁0, hβ₁1, hdH20, hdH21, hdiff0, hα'1, h100diff⟩

/-- Target densities for the 5 reservoir digraphs followed by `c` regular 1-factors. -/
noncomputable def carveGamma (P : S5Params) (c : ℕ) (idx : Fin (5 + c)) : ℝ :=
  if idx.val = 0 then resRho0 P
  else if idx.val = 1 then resRho0 P
  else if idx.val = 2 then resRho1 P
  else if idx.val = 3 then resRho1 P
  else if idx.val = 4 then P.dH2
  else P.β₁

lemma carveGamma_of_ge_five (P : S5Params) (c : ℕ) (idx : Fin (5 + c)) (h5 : 5 ≤ idx.val) :
    carveGamma P c idx = P.β₁ := by
  unfold carveGamma
  split_ifs <;> first | rfl | omega

lemma carveGamma_sum (P : S5Params) (c : ℕ) :
    (∑ idx : Fin (5 + c), carveGamma P c idx) =
      2 * resRho0 P + 2 * resRho1 P + P.dH2 + (c : ℝ) * P.β₁ := by
  rw [Fin.sum_univ_add]
  have h1 :
      (∑ i : Fin 5, carveGamma P c (Fin.castAdd c i)) =
        2 * resRho0 P + 2 * resRho1 P + P.dH2 := by
    rw [Fin.sum_univ_five]
    have hv0 : (Fin.castAdd c (0 : Fin 5)).val = 0 := rfl
    have hv1 : (Fin.castAdd c (1 : Fin 5)).val = 1 := rfl
    have hv2 : (Fin.castAdd c (2 : Fin 5)).val = 2 := rfl
    have hv3 : (Fin.castAdd c (3 : Fin 5)).val = 3 := rfl
    have hv4 : (Fin.castAdd c (4 : Fin 5)).val = 4 := rfl
    simp only [carveGamma, hv0, hv1, hv2, hv3, hv4]
    norm_num
    ring
  have h2 :
      (∑ j : Fin c, carveGamma P c (Fin.natAdd 5 j)) = (c : ℝ) * P.β₁ := by
    have hconst : ∀ j : Fin c, carveGamma P c (Fin.natAdd 5 j) = P.β₁ := fun j =>
      carveGamma_of_ge_five P c (Fin.natAdd 5 j) (Nat.le_add_right 5 j.val)
    simp [hconst]
  rw [h1, h2]

lemma carveGamma_pos {α τ' ν η : ℝ} {P : S5Params}
    (hGood : GoodS5Params α τ' ν η P) (c : ℕ) (idx : Fin (5 + c)) :
    0 < carveGamma P c idx := by
  rcases valid_params_extract hGood with ⟨hβ₁0, _, hdH20, _, hdiff0, _, _⟩
  have hr0 : 0 < resRho0 P := by unfold resRho0; linarith
  have hr1 : 0 < resRho1 P := by unfold resRho1; linarith
  unfold carveGamma
  split_ifs <;> assumption

lemma carveGamma_le_one {α τ' ν η : ℝ} {P : S5Params}
    (hGood : GoodS5Params α τ' ν η P) (c : ℕ) (idx : Fin (5 + c)) :
    carveGamma P c idx ≤ 1 := by
  rcases valid_params_extract hGood with ⟨_, hβ₁1, _, hdH21, _, hα'1, h100diff⟩
  have hr0 : resRho0 P ≤ 1 := by unfold resRho0; linarith
  have hr1 : resRho1 P ≤ 1 := by unfold resRho1; linarith
  unfold carveGamma
  split_ifs
  · exact hr0
  · exact hr0
  · exact hr1
  · exact hr1
  · exact le_of_lt hdH21
  · exact le_of_lt hβ₁1

lemma carveGamma_ge_min (P : S5Params) (c : ℕ) (idx : Fin (5 + c)) :
    min (resRho0 P) (min P.dH2 P.β₁) ≤ carveGamma P c idx := by
  have hres : resRho1 P = resRho0 P := rfl
  unfold carveGamma
  split_ifs
  · exact min_le_left _ _
  · exact min_le_left _ _
  · rw [hres]; exact min_le_left _ _
  · rw [hres]; exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

end CarveVector

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmCarve.Helpers
