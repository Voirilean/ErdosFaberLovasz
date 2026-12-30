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
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.L37.Main

/-!
# Section 5.2 (Osthus--Staden): Lemma 3.7 Carving from `PrepMultiSetup`

Proves `ErdosFaberLovasz.Specs.SecFiveFinPrepPack.PrepCarveFromMultiStatement`:
given good Section 5.1 parameters `P` and `ε_req > 0`, we choose a grid resolution
`N_grid` with `ε_0 = 1 / N_grid` small enough that `ε_0 ≤ P.β₁ / 100`,
`eps12 ε_0 ≤ ε_req`, and `100 * eps12 ε_0 ≤ min(resRho0 P, P.dH2, P.β₁)`.
Discretizing every reduced pair density `pairDensity G' (cl0 j) (cl0 j')` onto
`{1 / N_grid, …, N_grid / N_grid}` and bounding the multiplicity
`c(j, j') ≤ ⌊1 / P.β₁⌋`, Lemma 3.7 yields a uniform cluster-size threshold `M_0`
that carves each pair `(cl0 j, cl0 j')` of `R_red` into five pairwise-disjoint
regular reservoir pieces and `c(j, j')` regular 1-factor pieces of density `P.β₁`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Pack.Carve.Main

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
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.L37

section BasicHelpers

variable {V : Type} [DecidableEq V]

private lemma pairArcCard_le_mul (D : Finset (V × V)) (A B : Finset V) :
    pairArcCard D A B ≤ A.card * B.card := by
  have hsub : D.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B) ⊆ A ×ˢ B := by
    intro a ha
    rw [Finset.mem_filter] at ha
    exact Finset.mem_product.mpr ha.2
  calc
    pairArcCard D A B = (D.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B)).card := rfl
    _ ≤ (A ×ˢ B).card := Finset.card_le_card hsub
    _ = A.card * B.card := Finset.card_product A B

private lemma pairDensity_nonneg (D : Finset (V × V)) (A B : Finset V) :
    0 ≤ pairDensity D A B := by
  unfold pairDensity
  positivity

private lemma pairDensity_le_one (D : Finset (V × V)) (A B : Finset V) :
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

private lemma pairArcCard_eq_of_eq_on {H₁ H₂ : Finset (V × V)} {A B X Y : Finset V}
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

private lemma pairDensity_eq_of_eq_on {H₁ H₂ : Finset (V × V)} {A B X Y : Finset V}
    (hX : X ⊆ A) (hY : Y ⊆ B)
    (hEq : ∀ a : V × V, a.1 ∈ A → a.2 ∈ B → (a ∈ H₁ ↔ a ∈ H₂)) :
    pairDensity H₁ X Y = pairDensity H₂ X Y := by
  unfold pairDensity
  rw [pairArcCard_eq_of_eq_on hX hY hEq]

private lemma isEpsRegular_congr {ε : ℝ} {H₁ H₂ : Finset (V × V)} {A B : Finset V}
    (hEq : ∀ a : V × V, a.1 ∈ A → a.2 ∈ B → (a ∈ H₁ ↔ a ∈ H₂))
    (hreg : IsEpsRegular ε H₁ A B) :
    IsEpsRegular ε H₂ A B := by
  intro X Y hX hY hXsz hYsz
  rw [← pairDensity_eq_of_eq_on (Finset.Subset.refl A) (Finset.Subset.refl B) hEq,
      ← pairDensity_eq_of_eq_on hX hY hEq]
  exact hreg X Y hX hY hXsz hYsz

private lemma isEpsDRegular_congr {ε d : ℝ} {H₁ H₂ : Finset (V × V)} {A B : Finset V}
    (hEq : ∀ a : V × V, a.1 ∈ A → a.2 ∈ B → (a ∈ H₁ ↔ a ∈ H₂))
    (hreg : IsEpsDRegular ε d H₁ A B) :
    IsEpsDRegular ε d H₂ A B := by
  refine ⟨isEpsRegular_congr hEq hreg.1, ?_⟩
  rw [← pairDensity_eq_of_eq_on (Finset.Subset.refl A) (Finset.Subset.refl B) hEq]
  exact hreg.2

private lemma pairPart_eq_on (D : Finset (V × V)) (A B : Finset V) :
    ∀ a : V × V, a.1 ∈ A → a.2 ∈ B → (a ∈ D ↔ a ∈ pairPart D A B) := by
  intro a ha1 ha2
  simp [pairPart, ha1, ha2]

private lemma eps12_pos {ε : ℝ} (hε : 0 < ε) : 0 < eps12 ε :=
  Real.rpow_pos_of_pos hε _

private lemma eps12_le_of_le_pow {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (h : ε ≤ δ ^ 12) :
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

private lemma valid_params_extract {α τ' ν η : ℝ} {P : S5Params}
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
private noncomputable def carveGamma (P : S5Params) (c : ℕ) (idx : Fin (5 + c)) : ℝ :=
  if idx.val = 0 then resRho0 P
  else if idx.val = 1 then resRho0 P
  else if idx.val = 2 then resRho1 P
  else if idx.val = 3 then resRho1 P
  else if idx.val = 4 then P.dH2
  else P.β₁

private lemma carveGamma_of_ge_five (P : S5Params) (c : ℕ) (idx : Fin (5 + c)) (h5 : 5 ≤ idx.val) :
    carveGamma P c idx = P.β₁ := by
  unfold carveGamma
  split_ifs <;> first | rfl | omega

private lemma carveGamma_sum (P : S5Params) (c : ℕ) :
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

private lemma carveGamma_pos {α τ' ν η : ℝ} {P : S5Params}
    (hGood : GoodS5Params α τ' ν η P) (c : ℕ) (idx : Fin (5 + c)) :
    0 < carveGamma P c idx := by
  rcases valid_params_extract hGood with ⟨hβ₁0, _, hdH20, _, hdiff0, _, _⟩
  have hr0 : 0 < resRho0 P := by unfold resRho0; linarith
  have hr1 : 0 < resRho1 P := by unfold resRho1; linarith
  unfold carveGamma
  split_ifs <;> assumption

private lemma carveGamma_le_one {α τ' ν η : ℝ} {P : S5Params}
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

private lemma carveGamma_ge_min (P : S5Params) (c : ℕ) (idx : Fin (5 + c)) :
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

/-- **Section 5.2 (Osthus--Staden)**: Lemma 3.7 carving of the five reservoir
digraphs `H0p, H0m, H1p, H1m, H2` and `T` edge-disjoint `(ε_reg, β₁)`-regular
1-factors `G_fac` from a `PrepMultiSetup`. -/
theorem prep_carve_from_multi : PrepCarveFromMultiStatement := by
  intro α τ' ν η P hGood ε_req hε_req
  rcases valid_params_extract hGood with ⟨hβ₁0, _, hdH20, _, hdiff0, _, _⟩
  have hr0_pos : 0 < resRho0 P := by unfold resRho0; linarith
  have hr1_pos : 0 < resRho1 P := by unfold resRho1; linarith
  -- Choose grid resolution `N_grid` and `ε_0 = 1 / N_grid`.
  set γ_min : ℝ := min (resRho0 P) (min P.dH2 P.β₁)
  have hγ_min_pos : 0 < γ_min := lt_min hr0_pos (lt_min hdH20 hβ₁0)
  set δ : ℝ := min ε_req (min (γ_min / 100) (1 / 2))
  have hδ_pos : 0 < δ := lt_min hε_req (lt_min (by positivity) (by norm_num))
  have hδ_le_req : δ ≤ ε_req := min_le_left _ _
  have hδ_le_γ : δ ≤ γ_min / 100 := le_trans (min_le_right _ _) (min_le_left _ _)
  set bound : ℝ := min (δ ^ 12) (P.β₁ / 100)
  have hbound_pos : 0 < bound := lt_min (by positivity) (by positivity)
  set N_grid : ℕ := Nat.ceil (1 / bound) + 2
  have hN_ge2 : 2 ≤ N_grid := by omega
  have hN_pos : (0 : ℝ) < (N_grid : ℝ) := by positivity
  set ε_0 : ℝ := 1 / (N_grid : ℝ)
  have hε0_pos : 0 < ε_0 := by positivity
  have hε0_lt1 : ε_0 < 1 := by
    rw [show ε_0 = 1 / (N_grid : ℝ) from rfl, div_lt_one hN_pos]
    exact_mod_cast (show 1 < N_grid by omega)
  have hε0_le_bound : ε_0 ≤ bound := by
    have hceil : 1 / bound ≤ (Nat.ceil (1 / bound) : ℝ) := Nat.le_ceil _
    have hN_ge_inv : 1 / bound ≤ (N_grid : ℝ) := by
      have : (Nat.ceil (1 / bound) : ℝ) ≤ (N_grid : ℝ) := by
        exact_mod_cast (show Nat.ceil (1 / bound) ≤ N_grid by omega)
      linarith
    rw [show ε_0 = 1 / (N_grid : ℝ) from rfl, div_le_iff₀ hN_pos]
    have := mul_le_mul_of_nonneg_left hN_ge_inv (le_of_lt hbound_pos)
    rw [mul_div_cancel₀ _ (ne_of_gt hbound_pos)] at this
    linarith
  have hε0_le_β₁ : ε_0 ≤ P.β₁ / 100 := le_trans hε0_le_bound (min_le_right _ _)
  have hε0_le_δ12 : ε_0 ≤ δ ^ 12 := le_trans hε0_le_bound (min_le_left _ _)
  have heps12_le_δ : eps12 ε_0 ≤ δ :=
    eps12_le_of_le_pow (le_of_lt hε0_pos) (le_of_lt hδ_pos) hε0_le_δ12
  have heps12_le_req : eps12 ε_0 ≤ ε_req := le_trans heps12_le_δ hδ_le_req
  have h100_eps12 : ∀ c : ℕ, ∀ idx : Fin (5 + c), 100 * eps12 ε_0 ≤ carveGamma P c idx := by
    intro c idx
    have h1 : 100 * eps12 ε_0 ≤ γ_min := by linarith
    exact le_trans h1 (carveGamma_ge_min P c idx)
  -- For each valid grid point `(q, c)`, extract `m0(q, c)` from Lemma 3.7.
  have hgrid : ∀ q c : ℕ,
      ∃ m0 : ℕ, 3 ≤ m0 ∧
        (1 ≤ q → q ≤ N_grid →
          2 * resRho0 P + 2 * resRho1 P + P.dH2 + (c : ℝ) * P.β₁ ≤ (q : ℝ) / (N_grid : ℝ) →
          ∀ m : ℕ, m0 ≤ m →
          ∀ {V : Type} [Fintype V] [DecidableEq V],
          ∀ (X Y : Finset V), X.card = m → Y.card = m → Disjoint X Y →
          ∀ G : Finset (V × V), (∀ a ∈ G, a.1 ∈ X ∧ a.2 ∈ Y) →
          IsEpsDRegular ε_0 ((q : ℝ) / (N_grid : ℝ)) G X Y →
          ∃ J : Fin (5 + c) → Finset (V × V),
            (∀ idx, J idx ⊆ G) ∧
            (∀ idx₁ idx₂, idx₁ ≠ idx₂ → Disjoint (J idx₁) (J idx₂)) ∧
            (∀ idx, IsEpsDRegular (eps12 ε_0) (carveGamma P c idx) (J idx) X Y)) := by
    intro q c
    by_cases hcond :
        1 ≤ q ∧ q ≤ N_grid ∧
          2 * resRho0 P + 2 * resRho1 P + P.dH2 + (c : ℝ) * P.β₁ ≤ (q : ℝ) / (N_grid : ℝ)
    · rcases hcond with ⟨hq1, hqN, hsum⟩
      have hd0 : 0 < (q : ℝ) / (N_grid : ℝ) := by
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
        exact div_pos hqpos hN_pos
      have hd1 : (q : ℝ) / (N_grid : ℝ) ≤ 1 := by
        rw [div_le_one hN_pos]
        exact_mod_cast hqN
      have hsum' : (∑ idx : Fin (5 + c), carveGamma P c idx) ≤ (q : ℝ) / (N_grid : ℝ) := by
        rw [carveGamma_sum]
        exact hsum
      obtain ⟨m0, hm0_3, hm0_spec⟩ :=
        lemma37 ε_0 ((q : ℝ) / (N_grid : ℝ)) hε0_pos hε0_lt1 hd0 hd1
          (5 + c) (by omega) (carveGamma P c)
          (carveGamma_pos hGood c) hsum' (carveGamma_le_one hGood c) (h100_eps12 c)
      refine ⟨m0, hm0_3, fun _ _ _ m hm {V} _ _ X Y hX hY hXY G hG hreg => ?_⟩
      obtain ⟨J, hJsub, hJdisj, hJreg, _⟩ :=
        (hm0_spec m hm X Y hX hY hXY G hG).1 hreg
      exact ⟨J, hJsub, hJdisj, hJreg⟩
    · refine ⟨3, le_rfl, fun hq1 hqN hsum => False.elim (hcond ⟨hq1, hqN, hsum⟩)⟩
  classical
  let gridM0 : ℕ → ℕ → ℕ := fun q c => Classical.choose (hgrid q c)
  have hgridM0_spec : ∀ q c : ℕ,
      3 ≤ gridM0 q c ∧
      (1 ≤ q → q ≤ N_grid →
        2 * resRho0 P + 2 * resRho1 P + P.dH2 + (c : ℝ) * P.β₁ ≤ (q : ℝ) / (N_grid : ℝ) →
        ∀ m : ℕ, gridM0 q c ≤ m →
        ∀ {V : Type} [Fintype V] [DecidableEq V],
        ∀ (X Y : Finset V), X.card = m → Y.card = m → Disjoint X Y →
        ∀ G : Finset (V × V), (∀ a ∈ G, a.1 ∈ X ∧ a.2 ∈ Y) →
        IsEpsDRegular ε_0 ((q : ℝ) / (N_grid : ℝ)) G X Y →
        ∃ J : Fin (5 + c) → Finset (V × V),
          (∀ idx, J idx ⊆ G) ∧
          (∀ idx₁ idx₂, idx₁ ≠ idx₂ → Disjoint (J idx₁) (J idx₂)) ∧
          (∀ idx, IsEpsDRegular (eps12 ε_0) (carveGamma P c idx) (J idx) X Y)) :=
    fun q c => Classical.choose_spec (hgrid q c)
  -- Uniform maximum over the finite grid `{1, …, N_grid} × {0, …, C_max}`.
  set C_max : ℕ := Nat.floor (1 / P.β₁)
  set gridSet : Finset (ℕ × ℕ) := Finset.Icc 1 N_grid ×ˢ Finset.range (C_max + 1)
  set M_0 : ℕ := max 3 (gridSet.sup (fun p => gridM0 p.1 p.2))
  refine ⟨ε_0, M_0, hε0_pos, hε0_le_β₁, le_max_left _ _, ?_⟩
  intro V _ _ D r L_req M_req hM_req S
  -- Per-pair multiplicity and discretized density in `R_red`.
  let F_pair : Fin S.k × Fin S.k → Finset (Fin S.T) :=
    fun p => Finset.univ.filter (fun t : Fin S.T => S.σ t p.1 = p.2)
  let c_pair : Fin S.k × Fin S.k → ℕ := fun p => (F_pair p).card
  -- For every `(j, j') ∈ S.R_red`, apply Lemma 3.7 to `pairPart S.G' (S.cl0 j) (S.cl0 j')`.
  have hcarve_pair : ∀ p : Fin S.k × Fin S.k, p ∈ S.R_red →
      ∃ J : Fin (5 + c_pair p) → Finset (V × V),
        (∀ idx, J idx ⊆ pairPart S.G' (S.cl0 p.1) (S.cl0 p.2)) ∧
        (∀ idx₁ idx₂, idx₁ ≠ idx₂ → Disjoint (J idx₁) (J idx₂)) ∧
        (∀ idx, IsEpsDRegular (eps12 ε_0) (carveGamma P (c_pair p) idx)
          (J idx) (S.cl0 p.1) (S.cl0 p.2)) := by
    intro p hp
    set d_act : ℝ := pairDensity S.G' (S.cl0 p.1) (S.cl0 p.2)
    have hd_act_le1 : d_act ≤ 1 := pairDensity_le_one S.G' (S.cl0 p.1) (S.cl0 p.2)
    have hcap_p :
        2 * resRho0 P + 2 * resRho1 P + P.dH2 + (c_pair p : ℝ) * P.β₁ + ε_0 ≤ d_act :=
      S.hcap p.1 p.2 hp
    have hc_le : c_pair p ≤ C_max := by
      have hmul : (c_pair p : ℝ) * P.β₁ ≤ 1 := by linarith
      have hdiv : (c_pair p : ℝ) ≤ 1 / P.β₁ := by
        rw [le_div_iff₀ hβ₁0]
        exact hmul
      exact Nat.le_floor hdiv
    set q : ℕ := Nat.floor (d_act * (N_grid : ℝ))
    have hd_act_ge_ε0 : ε_0 ≤ d_act := by
      have hc0 : (0 : ℝ) ≤ (c_pair p : ℝ) * P.β₁ := by positivity
      linarith
    have hq1 : 1 ≤ q := by
      apply Nat.le_floor
      simp only [Nat.cast_one]
      have h1 : (1 : ℝ) = ε_0 * (N_grid : ℝ) := by
        rw [show ε_0 = 1 / (N_grid : ℝ) from rfl, one_div_mul_cancel (ne_of_gt hN_pos)]
      rw [h1]
      exact mul_le_mul_of_nonneg_right hd_act_ge_ε0 (le_of_lt hN_pos)
    have hqN : q ≤ N_grid := by
      have hle : d_act * (N_grid : ℝ) ≤ (N_grid : ℝ) := by
        nlinarith
      have hfl : (q : ℝ) ≤ d_act * (N_grid : ℝ) := Nat.floor_le (by
        have := pairDensity_nonneg S.G' (S.cl0 p.1) (S.cl0 p.2)
        positivity)
      exact_mod_cast le_trans hfl hle
    have hq_div_le : (q : ℝ) / (N_grid : ℝ) ≤ d_act := by
      rw [div_le_iff₀ hN_pos]
      exact Nat.floor_le (by
        have := pairDensity_nonneg S.G' (S.cl0 p.1) (S.cl0 p.2)
        positivity)
    have hd_act_lt : d_act < (q : ℝ) / (N_grid : ℝ) + ε_0 := by
      have hlt : d_act * (N_grid : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiv := (div_lt_div_iff_of_pos_right hN_pos).mpr hlt
      rw [mul_div_cancel_right₀ _ (ne_of_gt hN_pos), add_div] at hdiv
      simpa [ε_0] using hdiv
    have hsum_le :
        2 * resRho0 P + 2 * resRho1 P + P.dH2 + (c_pair p : ℝ) * P.β₁ ≤
          (q : ℝ) / (N_grid : ℝ) := by
      linarith
    have hmem_grid : (q, c_pair p) ∈ gridSet := by
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      exact ⟨⟨hq1, hqN⟩, Nat.lt_succ_of_le hc_le⟩
    have hm_ge : gridM0 q (c_pair p) ≤ S.M_cl := by
      have h1 : gridM0 q (c_pair p) ≤ gridSet.sup (fun x => gridM0 x.1 x.2) :=
        Finset.le_sup (f := fun x : ℕ × ℕ => gridM0 x.1 x.2) hmem_grid
      exact le_trans h1 (le_trans (le_max_right _ _) (le_trans hM_req S.hM_min))
    have hdisj : Disjoint (S.cl0 p.1) (S.cl0 p.2) :=
      S.hcl0_disj p.1 p.2 (S.hRred_loop p hp)
    have hsub_part : ∀ a ∈ pairPart S.G' (S.cl0 p.1) (S.cl0 p.2),
        a.1 ∈ S.cl0 p.1 ∧ a.2 ∈ S.cl0 p.2 := by
      intro a ha
      exact (Finset.mem_filter.mp ha).2
    have hreg_part :
        IsEpsDRegular ε_0 ((q : ℝ) / (N_grid : ℝ))
          (pairPart S.G' (S.cl0 p.1) (S.cl0 p.2)) (S.cl0 p.1) (S.cl0 p.2) := by
      refine ⟨isEpsRegular_congr (pairPart_eq_on S.G' (S.cl0 p.1) (S.cl0 p.2))
        (S.hG'_reg p.1 p.2 hp), ?_⟩
      rw [← pairDensity_eq_of_eq_on (Finset.Subset.refl _) (Finset.Subset.refl _)
        (pairPart_eq_on S.G' (S.cl0 p.1) (S.cl0 p.2))]
      rw [abs_le]
      constructor <;> linarith
    exact (hgridM0_spec q (c_pair p)).2 hq1 hqN hsum_le S.M_cl hm_ge
      (S.cl0 p.1) (S.cl0 p.2) (S.hcl0_card p.1) (S.hcl0_card p.2) hdisj
      (pairPart S.G' (S.cl0 p.1) (S.cl0 p.2)) hsub_part hreg_part
  -- Extract the per-pair carved families `J` and bijections `e_pair : F_pair p ≃ Fin (c_pair p)`.
  let J : ∀ p : Fin S.k × Fin S.k, p ∈ S.R_red → Fin (5 + c_pair p) → Finset (V × V) :=
    fun p hp => Classical.choose (hcarve_pair p hp)
  have hJ_sub : ∀ (p : Fin S.k × Fin S.k) (hp : p ∈ S.R_red) (idx : Fin (5 + c_pair p)),
      J p hp idx ⊆ pairPart S.G' (S.cl0 p.1) (S.cl0 p.2) :=
    fun p hp => (Classical.choose_spec (hcarve_pair p hp)).1
  have hJ_disj : ∀ (p : Fin S.k × Fin S.k) (hp : p ∈ S.R_red)
      (idx₁ idx₂ : Fin (5 + c_pair p)), idx₁ ≠ idx₂ → Disjoint (J p hp idx₁) (J p hp idx₂) :=
    fun p hp => (Classical.choose_spec (hcarve_pair p hp)).2.1
  have hJ_reg : ∀ (p : Fin S.k × Fin S.k) (hp : p ∈ S.R_red) (idx : Fin (5 + c_pair p)),
      IsEpsDRegular (eps12 ε_0) (carveGamma P (c_pair p) idx)
        (J p hp idx) (S.cl0 p.1) (S.cl0 p.2) :=
    fun p hp => (Classical.choose_spec (hcarve_pair p hp)).2.2
  have hJ_mem_cl : ∀ (p : Fin S.k × Fin S.k) (hp : p ∈ S.R_red) {idx : Fin (5 + c_pair p)}
      {a : V × V}, a ∈ J p hp idx → a.1 ∈ S.cl0 p.1 ∧ a.2 ∈ S.cl0 p.2 := by
    intro p hp idx a ha
    exact (Finset.mem_filter.mp (hJ_sub p hp idx ha)).2
  have hJ_sub_D : ∀ (p : Fin S.k × Fin S.k) (hp : p ∈ S.R_red) {idx : Fin (5 + c_pair p)},
      J p hp idx ⊆ D := by
    intro p hp idx a ha
    exact S.hG'_sub (Finset.mem_filter.mp (hJ_sub p hp idx ha)).1
  -- Distinct reduced pairs have disjoint carved subgraphs because clusters are pairwise disjoint.
  have hJ_pair_eq_of_mem : ∀ (p₁ p₂ : Fin S.k × Fin S.k)
      (hp₁ : p₁ ∈ S.R_red) (hp₂ : p₂ ∈ S.R_red)
      {idx₁ : Fin (5 + c_pair p₁)} {idx₂ : Fin (5 + c_pair p₂)} {a : V × V},
      a ∈ J p₁ hp₁ idx₁ → a ∈ J p₂ hp₂ idx₂ → p₁ = p₂ := by
    intro p₁ p₂ hp₁ hp₂ idx₁ idx₂ a ha₁ ha₂
    have h1 := hJ_mem_cl p₁ hp₁ ha₁
    have h2 := hJ_mem_cl p₂ hp₂ ha₂
    have hf : p₁.1 = p₂.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp (S.hcl0_disj p₁.1 p₂.1 hne) h1.1 h2.1
    have hs : p₁.2 = p₂.2 := by
      by_contra hne
      exact Finset.disjoint_left.mp (S.hcl0_disj p₁.2 p₂.2 hne) h1.2 h2.2
    exact Prod.ext hf hs
  let e_pair : ∀ p : Fin S.k × Fin S.k, F_pair p ≃ Fin (c_pair p) :=
    fun p => Fintype.equivFinOfCardEq (Fintype.card_coe (F_pair p))
  -- Assemble the five reservoir digraphs and `T` regular 1-factors.
  let resPiece : Fin 5 → Finset (V × V) := fun rIdx =>
    S.R_red.attach.biUnion (fun p => J p.1 p.2 ⟨rIdx.val, by omega⟩)
  let H0p : Finset (V × V) := resPiece 0
  let H0m : Finset (V × V) := resPiece 1
  let H1p : Finset (V × V) := resPiece 2
  let H1m : Finset (V × V) := resPiece 3
  let H2  : Finset (V × V) := resPiece 4
  let facIdx : ∀ (t : Fin S.T) (j : Fin S.k), Fin (5 + c_pair (j, S.σ t j)) :=
    fun t j =>
      ⟨5 + (e_pair (j, S.σ t j) ⟨t, by simp [F_pair]⟩).val, by
        have hlt := (e_pair (j, S.σ t j) ⟨t, by simp [F_pair]⟩).isLt
        omega⟩
  let G_fac : Fin S.T → Finset (V × V) := fun t =>
    Finset.univ.biUnion (fun j : Fin S.k => J (j, S.σ t j) (S.hσ_R t j) (facIdx t j))
  -- Subsets of `D`.
  have hres_sub_D : ∀ rIdx : Fin 5, resPiece rIdx ⊆ D := by
    intro rIdx a ha
    rw [Finset.mem_biUnion] at ha
    rcases ha with ⟨p, _, hap⟩
    exact hJ_sub_D p.1 p.2 hap
  have hGfac_sub : ∀ t : Fin S.T, G_fac t ⊆ D := by
    intro t a ha
    rw [Finset.mem_biUnion] at ha
    rcases ha with ⟨j, _, haj⟩
    exact hJ_sub_D (j, S.σ t j) (S.hσ_R t j) haj
  -- Disjointness among reservoir digraphs.
  have hres_disj : ∀ r₁ r₂ : Fin 5, r₁ ≠ r₂ → Disjoint (resPiece r₁) (resPiece r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Finset.mem_biUnion] at ha₁ ha₂
    rcases ha₁ with ⟨⟨p₁, hp₁⟩, _, h1⟩
    rcases ha₂ with ⟨⟨p₂, hp₂⟩, _, h2⟩
    have hp_eq : p₁ = p₂ := hJ_pair_eq_of_mem p₁ p₂ hp₁ hp₂ h1 h2
    subst hp_eq
    have hidx_ne : (⟨r₁.val, by omega⟩ : Fin (5 + c_pair p₁)) ≠ ⟨r₂.val, by omega⟩ := by
      intro h
      apply hne
      exact Fin.ext (by simpa using congrArg Fin.val h)
    exact Finset.disjoint_left.mp (hJ_disj p₁ hp₁ _ _ hidx_ne) h1 h2
  -- Disjointness between `G_fac t` and each `resPiece rIdx`.
  have hGfac_disj_resPiece : ∀ (t : Fin S.T) (rIdx : Fin 5), Disjoint (G_fac t) (resPiece rIdx) := by
    intro t rIdx
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Finset.mem_biUnion] at ha₁ ha₂
    rcases ha₁ with ⟨j, _, h1⟩
    rcases ha₂ with ⟨⟨p, hp⟩, _, h2⟩
    have hp_eq : (j, S.σ t j) = p := hJ_pair_eq_of_mem (j, S.σ t j) p (S.hσ_R t j) hp h1 h2
    subst hp_eq
    have hidx_ne : facIdx t j ≠ ⟨rIdx.val, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      simp [facIdx] at hv
      omega
    exact Finset.disjoint_left.mp (hJ_disj (j, S.σ t j) hp _ _ hidx_ne) h1 h2
  -- Disjointness between `G_fac t₁` and `G_fac t₂` for `t₁ ≠ t₂`.
  have hGfac_disj : ∀ t₁ t₂ : Fin S.T, t₁ ≠ t₂ → Disjoint (G_fac t₁) (G_fac t₂) := by
    intro t₁ t₂ hne
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Finset.mem_biUnion] at ha₁ ha₂
    rcases ha₁ with ⟨j₁, _, h1⟩
    rcases ha₂ with ⟨j₂, _, h2⟩
    have hp_eq : (j₁, S.σ t₁ j₁) = (j₂, S.σ t₂ j₂) :=
      hJ_pair_eq_of_mem (j₁, S.σ t₁ j₁) (j₂, S.σ t₂ j₂) (S.hσ_R t₁ j₁) (S.hσ_R t₂ j₂) h1 h2
    have hj_eq : j₁ = j₂ := congrArg Prod.fst hp_eq
    subst hj_eq
    have hσ_eq : S.σ t₁ j₁ = S.σ t₂ j₁ := congrArg Prod.snd hp_eq
    have h2' : a ∈ J (j₁, S.σ t₁ j₁) (S.hσ_R t₁ j₁)
        ⟨5 + (e_pair (j₁, S.σ t₁ j₁) ⟨t₂, by simp [F_pair, hσ_eq.symm]⟩).val, by
          have hlt := (e_pair (j₁, S.σ t₁ j₁) ⟨t₂, by simp [F_pair, hσ_eq.symm]⟩).isLt
          omega⟩ := by
      have hcast : ∀ (j' : Fin S.k) (hjj : S.σ t₂ j₁ = j') (hp' : (j₁, j') ∈ S.R_red),
          a ∈ J (j₁, j') hp'
            ⟨5 + (e_pair (j₁, j') ⟨t₂, by simp [F_pair, hjj]⟩).val, by
              have hlt := (e_pair (j₁, j') ⟨t₂, by simp [F_pair, hjj]⟩).isLt
              omega⟩ →
          j' = S.σ t₁ j₁ →
          a ∈ J (j₁, S.σ t₁ j₁) (S.hσ_R t₁ j₁)
            ⟨5 + (e_pair (j₁, S.σ t₁ j₁) ⟨t₂, by simp [F_pair, hσ_eq.symm]⟩).val, by
              have hlt := (e_pair (j₁, S.σ t₁ j₁) ⟨t₂, by simp [F_pair, hσ_eq.symm]⟩).isLt
              omega⟩ := by
        rintro _ hjj hp' ha rfl
        exact ha
      exact hcast (S.σ t₂ j₁) rfl (S.hσ_R t₂ j₁) h2 hσ_eq.symm
    have hidx_ne :
        facIdx t₁ j₁ ≠
          ⟨5 + (e_pair (j₁, S.σ t₁ j₁) ⟨t₂, by simp [F_pair, hσ_eq.symm]⟩).val, by
            have hlt := (e_pair (j₁, S.σ t₁ j₁) ⟨t₂, by simp [F_pair, hσ_eq.symm]⟩).isLt
            omega⟩ := by
      intro h
      have hv : (e_pair (j₁, S.σ t₁ j₁) ⟨t₁, by simp [F_pair]⟩).val =
          (e_pair (j₁, S.σ t₁ j₁) ⟨t₂, by simp [F_pair, hσ_eq.symm]⟩).val := by
        have := congrArg Fin.val h
        simp [facIdx] at this
        exact this
      have he_eq : e_pair (j₁, S.σ t₁ j₁) ⟨t₁, by simp [F_pair]⟩ =
          e_pair (j₁, S.σ t₁ j₁) ⟨t₂, by simp [F_pair, hσ_eq.symm]⟩ := Fin.ext hv
      have ht_eq := (e_pair (j₁, S.σ t₁ j₁)).injective he_eq
      exact hne (congrArg Subtype.val ht_eq)
    exact Finset.disjoint_left.mp (hJ_disj (j₁, S.σ t₁ j₁) (S.hσ_R t₁ j₁) _ _ hidx_ne) h1 h2'
  -- Regularity transfer for `resPiece rIdx` on `(cl0 j, cl0 j')`.
  have hres_reg : ∀ (rIdx : Fin 5) (j j' : Fin S.k) (hp : (j, j') ∈ S.R_red),
      IsEpsDRegular (eps12 ε_0) (carveGamma P (c_pair (j, j')) ⟨rIdx.val, by omega⟩)
        (resPiece rIdx) (S.cl0 j) (S.cl0 j') := by
    intro rIdx j j' hp
    apply isEpsDRegular_congr _ (hJ_reg (j, j') hp ⟨rIdx.val, by omega⟩)
    intro a ha1 ha2
    constructor
    · intro ha
      exact Finset.mem_biUnion.mpr ⟨⟨(j, j'), hp⟩, Finset.mem_attach _ _, ha⟩
    · intro ha
      rw [Finset.mem_biUnion] at ha
      rcases ha with ⟨⟨p, hp'⟩, _, hap⟩
      have hcl := hJ_mem_cl p hp' hap
      have hf : p.1 = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (S.hcl0_disj p.1 j hne) hcl.1 ha1
      have hs : p.2 = j' := by
        by_contra hne
        exact Finset.disjoint_left.mp (S.hcl0_disj p.2 j' hne) hcl.2 ha2
      have hp_eq : p = (j, j') := Prod.ext hf hs
      subst hp_eq
      exact hap
  -- Regularity transfer for `G_fac t` on `(cl0 j, cl0 (σ t j))`.
  have hGfac_reg : ∀ (t : Fin S.T) (j : Fin S.k),
      IsEpsDRegular (eps12 ε_0) P.β₁ (G_fac t) (S.cl0 j) (S.cl0 (S.σ t j)) := by
    intro t j
    have hγ : carveGamma P (c_pair (j, S.σ t j)) (facIdx t j) = P.β₁ :=
      carveGamma_of_ge_five P (c_pair (j, S.σ t j)) (facIdx t j) (Nat.le_add_right 5 _)
    rw [← hγ]
    apply isEpsDRegular_congr _ (hJ_reg (j, S.σ t j) (S.hσ_R t j) (facIdx t j))
    intro a ha1 ha2
    constructor
    · intro ha
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ha⟩
    · intro ha
      rw [Finset.mem_biUnion] at ha
      rcases ha with ⟨j', _, haj'⟩
      have hcl := hJ_mem_cl (j', S.σ t j') (S.hσ_R t j') haj'
      have hj_eq : j' = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (S.hcl0_disj j' j hne) hcl.1 ha1
      subst hj_eq
      exact haj'
  -- Assemble the `PrepPackedSetup`.
  exact ⟨{
    k := S.k
    hk3 := S.hk3
    hk_min := S.hk_min
    M_cl := S.M_cl
    hM_pos := S.hM_pos
    hM_min := S.hM_min
    cl0 := S.cl0
    hcl0_card := S.hcl0_card
    hcl0_disj := S.hcl0_disj
    hcover_large := S.hcover_large
    R_red := S.R_red
    hRred_loop := S.hRred_loop
    hRred_exp := S.hRred_exp
    hRred_deg := S.hRred_deg
    H0p := H0p
    H0m := H0m
    H1p := H1p
    H1m := H1m
    H2 := H2
    hHsub := ⟨hres_sub_D 0, hres_sub_D 1, hres_sub_D 2, hres_sub_D 3, hres_sub_D 4⟩
    hHsep := ⟨
      hres_disj 0 1 (by decide), hres_disj 0 2 (by decide), hres_disj 0 3 (by decide),
      hres_disj 0 4 (by decide), hres_disj 1 2 (by decide), hres_disj 1 3 (by decide),
      hres_disj 1 4 (by decide), hres_disj 2 3 (by decide), hres_disj 2 4 (by decide),
      hres_disj 3 4 (by decide)⟩
    ε_reg := eps12 ε_0
    hε_pos := eps12_pos hε0_pos
    hε_le := heps12_le_req
    hH0p_reg := fun j j' hp => by simpa [carveGamma] using hres_reg 0 j j' hp
    hH0m_reg := fun j j' hp => by simpa [carveGamma] using hres_reg 1 j j' hp
    hH1p_reg := fun j j' hp => by simpa [carveGamma] using hres_reg 2 j j' hp
    hH1m_reg := fun j j' hp => by simpa [carveGamma] using hres_reg 3 j j' hp
    hH2_reg := fun j j' hp => by simpa [carveGamma] using hres_reg 4 j j' hp
    T := S.T
    σ := S.σ
    hσ_R := S.hσ_R
    hσ_cyc := S.hσ_cyc
    G_fac := G_fac
    hGfac_sub := hGfac_sub
    hGfac_disj_res := fun t => by
      simp only [Finset.disjoint_union_right]
      exact ⟨⟨⟨⟨hGfac_disj_resPiece t 0, hGfac_disj_resPiece t 1⟩,
        hGfac_disj_resPiece t 2⟩, hGfac_disj_resPiece t 3⟩, hGfac_disj_resPiece t 4⟩
    hGfac_disj := hGfac_disj
    hGfac_reg := hGfac_reg
    hT_ge := S.hT_ge
  }⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Pack.Carve.Main
