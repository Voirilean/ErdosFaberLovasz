import ErdosFaberLovasz.Specs.Kahn46VuAux
import ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux

/-!
# Vu decomposition: parameter choice and top-level assembly

This file proves `Vu.Revised.GraphDecompositionTheorem` from the four component
theorems in `ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux`:
- `AmbientRegularPartitionsTheorem`
- `DensePiecesTheorem`
- `TestsAndOmissionsTheorem`
- `SignedCutTheorem`

Given `0 < ε ≤ 1`, we set `a = ε / 2`, `b = ε / 8`, `R = ⌈4 / ε⌉₊ + 2`,
`δ = ε / 200`, and `C = max 10 (2 / δ)`. For any `η > 0`, we choose
`lam = η / 6`, `q = lam / 8`, `r = ⌈1 / q⌉₊`, `ω`, `ρ`, `K` (from
`hamb`), `h`, and `D₀` so that all hypotheses of `hpieces`, `hamb`, `htests`,
and `hsigned` hold for every `D ≥ D₀`.
-/

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46VuDecompAssemble

open Finset
open ErdosFaberLovasz.Specs.Kahn46VuAux
open ErdosFaberLovasz.Specs.Kahn46VuAux.Vu
open ErdosFaberLovasz.Specs.Kahn46VuAux.Vu.Revised
open ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux

private lemma maxCodegree_le_of_degree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) : maxCodegree G ≤ D := by
  classical
  unfold maxCodegree
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro y _
  calc
    Fintype.card (G.commonNeighbors x y)
        = (G.commonNeighbors x y).toFinset.card := (Set.toFinset_card _).symm
    _ ≤ (G.neighborFinset x).card := by
        apply Finset.card_le_card
        intro z hz
        rw [Set.mem_toFinset] at hz
        rw [SimpleGraph.mem_neighborFinset]
        exact hz.1
    _ = G.degree x := SimpleGraph.card_neighborFinset_eq_degree G x
    _ ≤ D := hdeg x

private lemma real_le_nat_of_ceil_le {x : ℝ} {n : ℕ} (h : ⌈x⌉₊ ≤ n) : x ≤ (n : ℝ) :=
  (Nat.le_ceil x).trans (by exact_mod_cast h)

/-- Helper for choosing `ω` and `ρ` satisfying all error bounds of
`AmbientRegularPartitionsTheorem`, `TestsAndOmissionsTheorem`, and
`SignedCutTheorem`. -/
private lemma exists_omega_rho {δ η : ℝ} {r : ℕ}
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1) (hη : 0 < η) (hr_pos : 0 < r) :
    ∃ ω ρ : ℝ,
      0 < ω ∧ (r : ℝ) ^ 2 * ω ≤ 1 ∧
      0 < ρ ∧ ρ < 1 / 4 ∧ 8 * (r : ℝ) * √ρ ≤ δ ∧
      2 * (r : ℝ) * √((ρ / δ + ρ + 2 * √ρ) / δ) + (r : ℝ) ^ 2 * ω / δ + η / 6 ≤ η / 2 := by
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hr_sq_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  set ω : ℝ := min 1 (η * δ / 6) / (r : ℝ) ^ 2
  have hω_pos : 0 < ω := div_pos (lt_min zero_lt_one (by positivity)) hr_sq_pos
  have hr2ω_le_one : (r : ℝ) ^ 2 * ω ≤ 1 := by
    rw [show (r : ℝ) ^ 2 * ω = min 1 (η * δ / 6) from mul_div_cancel₀ _ hr_sq_pos.ne']
    exact min_le_left _ _
  have hr2ω_div_δ : (r : ℝ) ^ 2 * ω / δ ≤ η / 6 := by
    have h1 : (r : ℝ) ^ 2 * ω ≤ η * δ / 6 := by
      rw [show (r : ℝ) ^ 2 * ω = min 1 (η * δ / 6) from mul_div_cancel₀ _ hr_sq_pos.ne']
      exact min_le_right _ _
    calc
      (r : ℝ) ^ 2 * ω / δ ≤ (η * δ / 6) / δ := div_le_div_of_nonneg_right h1 hδ_pos.le
      _ = η / 6 := by field_simp [hδ_pos.ne']; ring
  set t : ℝ := min (1 / 2) (min (δ / (8 * (r : ℝ))) (η * δ / (24 * (r : ℝ))))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_δ : t ≤ δ / (8 * (r : ℝ)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht_le_η : t ≤ η * δ / (24 * (r : ℝ)) := le_trans (min_le_right _ _) (min_le_right _ _)
  set ρ : ℝ := t ^ 4
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt_quarter : ρ < 1 / 4 := by
    have h1 : t ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ ht_pos.le ht_le_half 4
    have h2 : (1 / 2 : ℝ) ^ 4 < 1 / 4 := by norm_num
    exact lt_of_le_of_lt h1 h2
  have hsqrt_ρ : √ρ = t ^ 2 := by
    have h4 : ρ = (t ^ 2) ^ 2 := by ring
    rw [h4, Real.sqrt_sq (by positivity)]
  have h8r_sqrt_ρ : 8 * (r : ℝ) * √ρ ≤ δ := by
    rw [hsqrt_ρ]
    have ht2 : t ^ 2 ≤ t := by nlinarith
    have hden : (0 : ℝ) < 8 * (r : ℝ) := by positivity
    have hmul : 8 * (r : ℝ) * t ≤ δ := (le_div_iff₀' hden).mp ht_le_δ
    have hstep : 8 * (r : ℝ) * t ^ 2 ≤ 8 * (r : ℝ) * t :=
      mul_le_mul_of_nonneg_left ht2 hden.le
    exact hstep.trans hmul
  have hsigned_err :
      2 * (r : ℝ) * √((ρ / δ + ρ + 2 * √ρ) / δ) + (r : ℝ) ^ 2 * ω / δ + η / 6 ≤ η / 2 := by
    have hρ_le_sqrt : ρ ≤ √ρ := by
      rw [hsqrt_ρ]
      have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith
      have hmul : t ^ 2 * t ^ 2 ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right ht2_le1 (sq_nonneg t)
      have hpow : ρ = t ^ 2 * t ^ 2 := by ring
      linarith
    have h1_le_invδ : 1 ≤ 1 / δ := (one_le_div hδ_pos).mpr hδ_le_one
    have hsqrt_le_div : √ρ ≤ √ρ / δ := by
      calc
        √ρ = √ρ * 1 := (mul_one _).symm
        _ ≤ √ρ * (1 / δ) := mul_le_mul_of_nonneg_left h1_le_invδ (Real.sqrt_nonneg ρ)
        _ = √ρ / δ := by ring
    have hinner : (ρ / δ + ρ + 2 * √ρ) / δ ≤ (2 * t / δ) ^ 2 := by
      have h1 : ρ / δ ≤ √ρ / δ := div_le_div_of_nonneg_right hρ_le_sqrt hδ_pos.le
      have h2 : ρ ≤ √ρ / δ := hρ_le_sqrt.trans hsqrt_le_div
      have h3 : 2 * √ρ ≤ 2 * (√ρ / δ) := by linarith
      have h4 : √ρ / δ + √ρ / δ + 2 * (√ρ / δ) = 4 * √ρ / δ := by ring
      have hnum : ρ / δ + ρ + 2 * √ρ ≤ 4 * √ρ / δ := by linarith
      calc
        (ρ / δ + ρ + 2 * √ρ) / δ ≤ (4 * √ρ / δ) / δ :=
          div_le_div_of_nonneg_right hnum hδ_pos.le
        _ = (2 * t / δ) ^ 2 := by
          rw [hsqrt_ρ]
          field_simp [hδ_pos.ne']
          ring
    have hsqrt_bound : √((ρ / δ + ρ + 2 * √ρ) / δ) ≤ 2 * t / δ :=
      (Real.sqrt_le_sqrt hinner).trans (by rw [Real.sqrt_sq (by positivity)])
    have hterm1 : 2 * (r : ℝ) * √((ρ / δ + ρ + 2 * √ρ) / δ) ≤ η / 6 := by
      have hden : (0 : ℝ) < 24 * (r : ℝ) := by positivity
      have ht' : 24 * (r : ℝ) * t ≤ η * δ := (le_div_iff₀' hden).mp ht_le_η
      have hmul : 2 * (r : ℝ) * (2 * t / δ) ≤ η / 6 := by
        calc
          2 * (r : ℝ) * (2 * t / δ) = (4 * (r : ℝ) * t) / δ := by ring
          _ ≤ (η * δ / 6) / δ := div_le_div_of_nonneg_right (by linarith) hδ_pos.le
          _ = η / 6 := by field_simp [hδ_pos.ne']; ring
      exact (mul_le_mul_of_nonneg_left hsqrt_bound (by positivity)).trans hmul
    linarith
  exact ⟨ω, ρ, hω_pos, hr2ω_le_one, hρ_pos, hρ_lt_quarter, h8r_sqrt_ρ, hsigned_err⟩

/-- Helper verifying the lower/upper bounds on `s = (1 - ε / 8) * k`. -/
private lemma s_bounds {ε D m k : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hεD : 3 ≤ ε * D)
    (hm0 : 0 ≤ m) (hmD : m ≤ D) (hk : m + ε * D - 1 < k) :
    (1 / 2) * ε * D ≤ (1 - ε / 8) * k ∧
    1 ≤ (1 - ε / 8) * k ∧
    m + 8 * (ε / 200) * D ≤ (1 - ε / 8) * k := by
  have h1 : (1 / 2) * ε * D ≤ (1 - ε / 8) * k := by
    have h1b : 7 / 8 ≤ 1 - ε / 8 := by linarith
    have hke : ε * D - 1 ≤ k := by linarith
    have hmul : (7 / 8 : ℝ) * (ε * D - 1) ≤ (1 - ε / 8) * k := by nlinarith
    linarith
  have h2 : 1 ≤ (1 - ε / 8) * k := by linarith
  have h3 : m + 8 * (ε / 200) * D ≤ (1 - ε / 8) * k := by
    have h1b_nonneg : 0 ≤ 1 - ε / 8 := by linarith
    have hmul : (1 - ε / 8) * (m + ε * D - 1) ≤ (1 - ε / 8) * k :=
      mul_le_mul_of_nonneg_left hk.le h1b_nonneg
    have hεm : ε * m ≤ ε * D := mul_le_mul_of_nonneg_left hmD hε.le
    have hε2D : ε * (ε * D) ≤ ε * D := by nlinarith
    nlinarith
  exact ⟨h1, h2, h3⟩

/-- Top-level assembly of Proposition 3.1 (`GraphDecompositionTheorem`) from its
four modular components. -/
theorem graph_decomposition
    (hamb : AmbientRegularPartitionsTheorem)
    (hpieces : DensePiecesTheorem)
    (htests : TestsAndOmissionsTheorem)
    (hsigned : SignedCutTheorem) :
    GraphDecompositionTheorem := by
  intro ε hε hε1
  let a : ℝ := ε / 2
  let b : ℝ := ε / 8
  let δ : ℝ := ε / 200
  let R : ℕ := ⌈4 / ε⌉₊ + 2
  let C : ℝ := max 10 (2 / δ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_quarter : δ ≤ 1 / 4 := by dsimp [δ]; linarith
  have hδ_le_one : δ ≤ 1 := by linarith
  have ha : 0 < a ∧ a < 1 := ⟨by positivity, by dsimp [a]; linarith⟩
  have hb : 0 < b ∧ b < 1 := ⟨by positivity, by dsimp [b]; linarith⟩
  have hC2 : 2 ≤ C := le_trans (by norm_num) (le_max_left 10 (2 / δ))
  have hC4 : 4 ≤ C := le_trans (by norm_num) (le_max_left 10 (2 / δ))
  have hCδ : 1 / δ ≤ C :=
    (div_le_div_of_nonneg_right (by norm_num) hδ_pos.le).trans (le_max_right 10 (2 / δ))
  refine ⟨a, b, R, C, ha, hb, hC2, ?_⟩
  intro η hη
  let lam : ℝ := η / 6
  have hlam_pos : 0 < lam := by positivity
  let q : ℝ := lam / 8
  have hq_pos : 0 < q := by positivity
  let r : ℕ := ⌈1 / q⌉₊
  have hr_pos : 0 < r := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨ω, ρ, hω_pos, hr2ω_le_one, hρ_pos, hρ_lt_quarter, h8r_sqrt_ρ, hsigned_err⟩ :=
    exists_omega_rho hδ_pos hδ_le_one hη hr_pos
  have hρ_le_one : ρ ≤ 1 := by linarith
  -- Obtain K from AmbientRegularPartitionsTheorem
  obtain ⟨K, _hK_pos, hK⟩ := hamb ρ ω hρ_pos hρ_lt_quarter hω_pos r 1 (by norm_num)
  -- Choose h and D₀ for TestsAndOmissionsTheorem and degree/floor bounds
  let h : ℕ := ⌈4 * ((r * K * (r + 1) : ℕ) : ℝ) / η⌉₊ + 1
  have hh_pos : 0 < h := Nat.succ_pos _
  have hh_real_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
  have hh_bound : ((r * K * (r + 1) : ℕ) : ℝ) / (h : ℝ) ≤ η / 4 := by
    have hceil : 4 * ((r * K * (r + 1) : ℕ) : ℝ) / η ≤ (h : ℝ) := by
      have h1 : 4 * ((r * K * (r + 1) : ℕ) : ℝ) / η ≤
          (⌈4 * ((r * K * (r + 1) : ℕ) : ℝ) / η⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 * ((r * K * (r + 1) : ℕ) : ℝ) / η⌉₊ : ℝ) ≤ (h : ℝ) := by
        dsimp [h]; push_cast; linarith
      exact h1.trans h2
    have hmul : 4 * ((r * K * (r + 1) : ℕ) : ℝ) ≤ η * (h : ℝ) := by
      have := (div_le_iff₀ hη).mp hceil
      linarith
    rw [div_le_iff₀ hh_real_pos]
    linarith
  let B : ℕ := (r * K) * 2 ^ (∑ n ∈ range r, (2 * r * h ^ 2) ^ n)
  let D₀ : ℕ := max (1 + 2 * r) (max (⌈3 / ε⌉₊ + 1) (⌈4 * (B : ℝ) / η⌉₊ + 1))
  refine ⟨D₀, ?_⟩
  intro D hD V _ _ G _ hdeg
  have hD_12r : 1 + 2 * r ≤ D := le_trans (le_max_left _ _) hD
  have hD_pos : 0 < D := by omega
  have hD_real_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hD_eps : 3 / ε ≤ (D : ℝ) := by
    have h1 : ⌈3 / ε⌉₊ ≤ D := by
      have hle : ⌈3 / ε⌉₊ + 1 ≤ D :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
      omega
    exact real_le_nat_of_ceil_le h1
  have hεD_ge3 : 3 ≤ ε * (D : ℝ) := by
    have := (div_le_iff₀ hε).mp hD_eps
    linarith
  have hD_B : 4 * (B : ℝ) / η ≤ (D : ℝ) := by
    have h1 : ⌈4 * (B : ℝ) / η⌉₊ ≤ D := by
      have hle : ⌈4 * (B : ℝ) / η⌉₊ + 1 ≤ D :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
      omega
    exact real_le_nat_of_ceil_le h1
  have hB_le : (B : ℝ) ≤ η * (D : ℝ) / 4 := by
    have := (div_le_iff₀ hη).mp hD_B
    linarith
  -- Bounds on k = ⌊maxCodegree G + ε * D⌋₊
  dsimp only
  set k : ℕ := ⌊(maxCodegree G : ℝ) + ε * (D : ℝ)⌋₊
  have hm_nonneg : (0 : ℝ) ≤ (maxCodegree G : ℝ) := Nat.cast_nonneg _
  have hm_le_D : (maxCodegree G : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast maxCodegree_le_of_degree_le G hdeg
  have hk_gt : (maxCodegree G : ℝ) + ε * (D : ℝ) - 1 < (k : ℝ) := by
    have := Nat.sub_one_lt_floor ((maxCodegree G : ℝ) + ε * (D : ℝ))
    linarith
  have haD_le_k : a * (D : ℝ) ≤ (k : ℝ) := by
    dsimp [a]
    linarith
  have hk_le_2D : k ≤ 2 * D := by
    apply Nat.floor_le_of_le
    push_cast
    nlinarith
  refine ⟨haD_le_k, hk_le_2D, ?_⟩
  -- Build the dense piece family F via DensePiecesTheorem
  obtain ⟨F, hPF, hFmult⟩ := hpieces V G D hdeg lam hlam_pos
  have hFsize : ∀ P ∈ F, P.card ≤ 2 * D := fun P hP => (hPF.1 P hP).2.2.1
  -- Index F by I = Fin F.card
  let e : Fin F.card ≃ {P // P ∈ F} := (F.equivFin).symm
  have hpart_ex : ∀ i : Fin F.card, ∃ R : Finpartition (e i).1,
      R.parts.card ≤ K ∧ (∀ A ∈ R.parts, A.card ≤ (e i).1.card / 1 + 1) ∧
      (∀ A ∈ R.parts, ∀ Q ∈ F, ω * D < (((e i).1 ∩ Q).card : ℝ) → A ⊆ Q ∨ Disjoint A Q) ∧
      (by classical exact ∑ p ∈ (R.parts ×ˢ R.parts).filter (fun p => irregularPair G ρ p.1 p.2),
        (p.1.card : ℝ) * p.2.card) ≤ ρ * ((e i).1.card : ℝ) ^ 2 :=
    fun i => hK V G F D hD_pos hFmult hFsize (e i).1 (e i).2
  let d : Classes G D r K ω ρ δ (Fin F.card) :=
    { piece := fun i => (e i).1
      partition := fun i => Classical.choose (hpart_ex i)
      size := fun i => hFsize (e i).1 (e i).2
      multiplicity := fun x => by
        have hcard :
            (univ.filter fun i : Fin F.card => x ∈ (e i).1).card =
            (F.filter fun P => x ∈ P).card := by
          refine Finset.card_bij (fun i _ => (e i).1) ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_filter] at hi ⊢
            exact ⟨(e i).2, hi.2⟩
          · intro i₁ _ i₂ _ hEq
            exact e.injective (Subtype.ext hEq)
          · intro P hP
            rw [Finset.mem_filter] at hP
            refine ⟨e.symm ⟨P, hP.1⟩, ?_, ?_⟩
            · rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, by simpa using hP.2⟩
            · simp
        rw [hcard]
        exact hFmult x
      num := fun i => (Classical.choose_spec (hpart_ex i)).1
      refines := fun i A hA j _ hcap =>
        (Classical.choose_spec (hpart_ex i)).2.2.1 A hA (e j).1 (e j).2 hcap
      irregular := fun i => (Classical.choose_spec (hpart_ex i)).2.2.2 }
  -- Apply TestsAndOmissionsTheorem with s = (1 - b) * k
  let s : ℝ := (1 - b) * (k : ℝ)
  obtain ⟨hs_ge_half_epsD, hs_ge1, hs_codeg⟩ :=
    s_bounds hε hε1 hεD_ge3 hm_nonneg hm_le_D hk_gt
  have htests_budget :
      ((r * K) * ((2 ^ (∑ n ∈ range r, (2 * r * h ^ 2) ^ n)) + (r + 1) * (D / h)) : ℕ) ≤
        η * (D : ℝ) / 2 := by
    have hdiv_le : ((D / h : ℕ) : ℝ) ≤ (D : ℝ) / (h : ℝ) := Nat.cast_div_le
    have hsplit :
        (((r * K) * ((2 ^ (∑ n ∈ range r, (2 * r * h ^ 2) ^ n)) + (r + 1) * (D / h)) : ℕ) : ℝ) =
        (B : ℝ) + ((r * K * (r + 1) : ℕ) : ℝ) * ((D / h : ℕ) : ℝ) := by
      dsimp [B]
      push_cast
      ring
    rw [hsplit]
    have hterm2 :
        ((r * K * (r + 1) : ℕ) : ℝ) * ((D / h : ℕ) : ℝ) ≤ η * (D : ℝ) / 4 := by
      calc
        ((r * K * (r + 1) : ℕ) : ℝ) * ((D / h : ℕ) : ℝ)
            ≤ ((r * K * (r + 1) : ℕ) : ℝ) * ((D : ℝ) / (h : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
        _ = (((r * K * (r + 1) : ℕ) : ℝ) / (h : ℝ)) * (D : ℝ) := by ring
        _ ≤ (η / 4) * (D : ℝ) := mul_le_mul_of_nonneg_right hh_bound hD_real_pos.le
        _ = η * (D : ℝ) / 4 := by ring
    linarith
  obtain ⟨U, hU_union, hU_size, hU_card, hU_omit⟩ :=
    htests V (Fin F.card) G D r K ω ρ δ d s η h hh_pos hD_pos hs_ge1
      hω_pos.le hr2ω_le_one hρ_pos.le h8r_sqrt_ρ hδ_pos.le hδ_le_quarter
      hdeg hs_codeg htests_budget
  -- Verify remaining hypotheses of SignedCutTheorem
  have hU_card_R : ∀ x, (U x).card ≤ R := by
    intro x
    have h1 : ((U x).card : ℝ) ≤ 2 * (D : ℝ) / s + 1 := hU_card x
    have h2 : 2 * (D : ℝ) / s ≤ 4 / ε := by
      have hhalf_pos : 0 < (1 / 2) * ε * (D : ℝ) := by positivity
      calc
        2 * (D : ℝ) / s ≤ 2 * (D : ℝ) / ((1 / 2) * ε * (D : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hhalf_pos hs_ge_half_epsD
        _ = 4 / ε := by field_simp [hε.ne', hD_real_pos.ne']; ring
    have h3 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h4 : ((U x).card : ℝ) ≤ (R : ℝ) := by
      dsimp [R]
      push_cast
      linarith
    exact_mod_cast h4
  have huncov : ∀ X Y : Finset V, X.card ≤ D → Y.card ≤ D →
      (∑ x ∈ X, ∑ y ∈ Y, d.uncovered x y) ≤ lam * (D : ℝ) ^ 2 := by
    classical
    intro X Y hX hY
    have hEq : ∀ x y : V,
        d.uncovered x y = if (uncoveredGraph G F).Adj x y then (1 : ℝ) else 0 := by
      intro x y
      dsimp [Classes.uncovered, uncoveredGraph, jointPieces]
      have hiff :
          (G.Adj x y ∧ ¬(univ.filter fun i : Fin F.card => x ∈ (e i).1 ∧ y ∈ (e i).1).Nonempty) ↔
          (G.Adj x y ∧ ∀ P ∈ F, x ∈ P → y ∉ P) := by
        constructor
        · rintro ⟨hG, hne⟩
          refine ⟨hG, fun P hP hx hy => hne ?_⟩
          refine ⟨e.symm ⟨P, hP⟩, ?_⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simpa using hx, by simpa using hy⟩
        · rintro ⟨hG, hall⟩
          refine ⟨hG, ?_⟩
          rintro ⟨i, hi⟩
          rw [Finset.mem_filter] at hi
          exact hall (e i).1 (e i).2 hi.2.1 hi.2.2
      by_cases hcond : G.Adj x y ∧ ∀ P ∈ F, x ∈ P → y ∉ P
      · rw [if_pos (hiff.mpr hcond), if_pos hcond]
      · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]
    calc
      ∑ x ∈ X, ∑ y ∈ Y, d.uncovered x y
          = ∑ x ∈ X, ∑ y ∈ Y, if (uncoveredGraph G F).Adj x y then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hEq x y
      _ ≤ lam * (D : ℝ) ^ 2 := hPF.2.2 X Y hX hY
  exact hsigned V (Fin F.card) G D r K ω ρ δ d k R b C η lam U
    hω_pos.le hr2ω_le_one hρ_pos hρ_le_one h8r_sqrt_ρ
    hδ_pos hδ_le_one hC4 hCδ hD_12r hdeg huncov hsigned_err
    hU_union hU_card_R hU_size hU_omit hη.le

end ErdosFaberLovasz.Impl.Thm61.Kahn46VuDecompAssemble
