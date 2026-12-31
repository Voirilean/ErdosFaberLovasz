import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.BalSplit.L311.SingleSplit

/-!
# Multi-part uniform cluster partition for Lemma 3.11

By induction on `r` (`1 ≤ r ≤ ℓ`), repeatedly extracts balanced subsets of size `q`
via `SingleSplit.exists_balanced_slice`, partitioning a cluster `C` of size `ℓ * q`
into `ℓ` pairwise disjoint subsets of size `q` that preserve every large
intersection `|C ∩ F a| ≥ η * |C|` within relative error `η`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.BalSplit.L311.ClusterRefine

open scoped BigOperators
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.BalSplit.L311.SingleSplit

private lemma card_inter_sdiff_add {V : Type*} [DecidableEq V]
    {C S A : Finset V} (hSC : S ⊆ C) :
    ((C \ S) ∩ A).card + (S ∩ A).card = (C ∩ A).card := by
  have hdisj : Disjoint ((C \ S) ∩ A) (S ∩ A) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left Finset.sdiff_disjoint)
  have hunion : ((C \ S) ∩ A) ∪ (S ∩ A) = C ∩ A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨hxC, _⟩, hxA⟩ | ⟨hxS, hxA⟩)
      · exact ⟨hxC, hxA⟩
      · exact ⟨hSC hxS, hxA⟩
    · rintro ⟨hxC, hxA⟩
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hxS, hxA⟩
      · exact Or.inl ⟨⟨hxC, hxS⟩, hxA⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma step_err_arith {η μ q c_card s_card : ℝ} {ℓ r1 : ℕ}
    (hℓ : 1 ≤ ℓ) (hr2 : 2 ≤ r1) (hη0 : 0 < η) (hη1 : η < 1) (hq0 : 0 ≤ q)
    (hμ : η * q ≤ μ)
    (hinv : |c_card - (r1 : ℝ) * μ| ≤ (((ℓ - r1 : ℕ) : ℝ) / (ℓ : ℝ)) * η * μ)
    (happrox : (η / 2) * ((r1 : ℝ) * q) ≤ c_card →
      |s_card - c_card / (r1 : ℝ)| ≤
        (η ^ 2 / (8 * (ℓ : ℝ))) * (c_card / (r1 : ℝ)) + (η ^ 2 / (8 * (ℓ : ℝ))) * q) :
    |s_card - c_card / (r1 : ℝ)| ≤ (3 / 8) * (η / (ℓ : ℝ)) * μ := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hrpos : (0 : ℝ) < (r1 : ℝ) := by exact_mod_cast (by omega : 0 < r1)
  have hr_ge2 : (2 : ℝ) ≤ (r1 : ℝ) := by exact_mod_cast hr2
  have hμ0 : 0 ≤ μ := le_trans (mul_nonneg (le_of_lt hη0) hq0) hμ
  have hratio : (((ℓ - r1 : ℕ) : ℝ) / (ℓ : ℝ)) ≤ 1 := by
    rw [div_le_one hℓpos]; exact_mod_cast Nat.sub_le ℓ r1
  have hinv_le : |c_card - (r1 : ℝ) * μ| ≤ η * μ := by
    have := mul_le_mul_of_nonneg_right hratio (mul_nonneg (le_of_lt hη0) hμ0)
    linarith
  have hlo : ((r1 : ℝ) - η) * μ ≤ c_card := by have := (abs_le.mp hinv_le).1; linarith
  have hhi : c_card ≤ ((r1 : ℝ) + η) * μ := by have := (abs_le.mp hinv_le).2; linarith
  have hC_large : (η / 2) * ((r1 : ℝ) * q) ≤ c_card := by
    have h1 : ((r1 : ℝ) / 2) * (η * q) ≤ ((r1 : ℝ) / 2) * μ :=
      mul_le_mul_of_nonneg_left hμ (by positivity)
    have h2 : ((r1 : ℝ) / 2) * μ ≤ ((r1 : ℝ) - η) * μ :=
      mul_le_mul_of_nonneg_right (by linarith) hμ0
    linarith
  have ha := happrox hC_large
  have hdiv_hi : c_card / (r1 : ℝ) ≤ 2 * μ := by
    rw [div_le_iff₀ hrpos]
    have h1 : ((r1 : ℝ) + η) * μ ≤ (2 * (r1 : ℝ)) * μ :=
      mul_le_mul_of_nonneg_right (by linarith) hμ0
    linarith
  have hδ0 : 0 ≤ η ^ 2 / (8 * (ℓ : ℝ)) := by positivity
  have hη2 : η ^ 2 ≤ η := by
    have := mul_le_mul_of_nonneg_left (le_of_lt hη1) (le_of_lt hη0)
    linarith [sq η]
  have ht1 : (η ^ 2 / (8 * (ℓ : ℝ))) * (c_card / (r1 : ℝ)) ≤ (2 / 8) * (η / (ℓ : ℝ)) * μ := by
    have h1 := mul_le_mul_of_nonneg_left hdiv_hi hδ0
    have h2 : (η ^ 2 / (8 * (ℓ : ℝ))) * (2 * μ) = (2 / 8) * (η ^ 2 / (ℓ : ℝ)) * μ := by ring
    have h3 : (2 / 8) * (η ^ 2 / (ℓ : ℝ)) * μ ≤ (2 / 8) * (η / (ℓ : ℝ)) * μ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hη2 (le_of_lt hℓpos)) (by norm_num))
        hμ0
    linarith
  have ht2 : (η ^ 2 / (8 * (ℓ : ℝ))) * q ≤ (1 / 8) * (η / (ℓ : ℝ)) * μ := by
    have hrew : (η ^ 2 / (8 * (ℓ : ℝ))) * q = (1 / 8) * (η / (ℓ : ℝ)) * (η * q) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hμ (by positivity)
  linarith

private lemma slice_bound_arith {η μ c_card s_card : ℝ} {ℓ r1 : ℕ}
    (hℓ : 1 ≤ ℓ) (hr2 : 2 ≤ r1) (hη0 : 0 < η) (hμ0 : 0 ≤ μ)
    (hinv : |c_card - (r1 : ℝ) * μ| ≤ (((ℓ - r1 : ℕ) : ℝ) / (ℓ : ℝ)) * η * μ)
    (herr : |s_card - c_card / (r1 : ℝ)| ≤ (3 / 8) * (η / (ℓ : ℝ)) * μ) :
    |s_card - μ| ≤ η * μ := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hrpos : (0 : ℝ) < (r1 : ℝ) := by exact_mod_cast (by omega : 0 < r1)
  have hdiv_par : |c_card / (r1 : ℝ) - μ| ≤
      (((ℓ - r1 : ℕ) : ℝ) / ((r1 : ℝ) * (ℓ : ℝ))) * η * μ := by
    have hrew : c_card / (r1 : ℝ) - μ = (c_card - (r1 : ℝ) * μ) / (r1 : ℝ) := by
      field_simp [ne_of_gt hrpos]
    rw [hrew, abs_div, abs_of_pos hrpos]
    have h1 := div_le_div_of_nonneg_right hinv (le_of_lt hrpos)
    have h2 : (((ℓ - r1 : ℕ) : ℝ) / (ℓ : ℝ)) * η * μ / (r1 : ℝ) =
        (((ℓ - r1 : ℕ) : ℝ) / ((r1 : ℝ) * (ℓ : ℝ))) * η * μ := by ring
    linarith
  have htri : |s_card - μ| ≤ |s_card - c_card / (r1 : ℝ)| + |c_card / (r1 : ℝ) - μ| := by
    simpa [sub_add_sub_cancel] using abs_add_le (s_card - c_card / (r1 : ℝ)) (c_card / (r1 : ℝ) - μ)
  have hcoeff1 : (3 / 8 : ℝ) * (η / (ℓ : ℝ)) ≤ (3 / 8 : ℝ) * η := by
    have := div_le_self (le_of_lt hη0) (by exact_mod_cast hℓ : (1 : ℝ) ≤ (ℓ : ℝ))
    linarith
  have hcoeff2 : (((ℓ - r1 : ℕ) : ℝ) / ((r1 : ℝ) * (ℓ : ℝ))) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hsub : ((ℓ - r1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast Nat.sub_le ℓ r1
    have hr_ge2 : (2 : ℝ) ≤ (r1 : ℝ) := by exact_mod_cast hr2
    have hmul := mul_le_mul_of_nonneg_right hr_ge2 (le_of_lt hℓpos)
    linarith
  have hημ0 : 0 ≤ η * μ := mul_nonneg (le_of_lt hη0) hμ0
  have hb1 := mul_le_mul_of_nonneg_right hcoeff1 hμ0
  have hb2 := mul_le_mul_of_nonneg_right hcoeff2 hημ0
  linarith

private lemma rem_inv_arith {η μ c_card s_card c'_card : ℝ} {ℓ r : ℕ}
    (hrℓ : r + 1 ≤ ℓ) (hη0 : 0 < η) (hμ0 : 0 ≤ μ)
    (hadd : c'_card + s_card = c_card)
    (hinv : |c_card - ((r + 1 : ℕ) : ℝ) * μ| ≤ (((ℓ - (r + 1) : ℕ) : ℝ) / (ℓ : ℝ)) * η * μ)
    (herr : |s_card - c_card / ((r + 1 : ℕ) : ℝ)| ≤ (3 / 8) * (η / (ℓ : ℝ)) * μ) :
    |c'_card - (r : ℝ) * μ| ≤ (((ℓ - r : ℕ) : ℝ) / (ℓ : ℝ)) * η * μ := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hrpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + 1)
  have hident : c'_card - (r : ℝ) * μ =
      ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) * (c_card - ((r + 1 : ℕ) : ℝ) * μ) -
      (s_card - c_card / ((r + 1 : ℕ) : ℝ)) := by
    have hC'eq : c'_card = c_card - s_card := by linarith
    rw [hC'eq]
    field_simp [ne_of_gt hrpos]
    ring
  rw [hident]
  have htri := abs_sub
    (((r : ℝ) / ((r + 1 : ℕ) : ℝ)) * (c_card - ((r + 1 : ℕ) : ℝ) * μ))
    (s_card - c_card / ((r + 1 : ℕ) : ℝ))
  have habs_mul : |((r : ℝ) / ((r + 1 : ℕ) : ℝ)) * (c_card - ((r + 1 : ℕ) : ℝ) * μ)| ≤
      |c_card - ((r + 1 : ℕ) : ℝ) * μ| := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hfrac : (r : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hrpos]; exact_mod_cast Nat.le_succ r
    exact mul_le_of_le_one_left (abs_nonneg _) hfrac
  have hnat_step : (ℓ - r : ℕ) = (ℓ - (r + 1) : ℕ) + 1 := by omega
  have hreal_step : (((ℓ - r : ℕ) : ℝ) / (ℓ : ℝ)) * η * μ =
      (((ℓ - (r + 1) : ℕ) : ℝ) / (ℓ : ℝ)) * η * μ + (η / (ℓ : ℝ)) * μ := by
    rw [hnat_step]; push_cast; field_simp [ne_of_gt hℓpos]; ring
  have hημℓ : 0 ≤ (η / (ℓ : ℝ)) * μ := by positivity
  linarith

private lemma exists_uniform_partition_aux {V : Type*} [DecidableEq V]
    {ℓ q M : ℕ} {F : Fin M → Finset V} {μ : Fin M → ℝ} {η : ℝ}
    (hℓ : 1 ≤ ℓ) (hq : 1 ≤ q) (hη0 : 0 < η) (hη1 : η < 1)
    (hprob : ((2 * M + 2 : ℕ) : ℝ) *
      Real.exp (-(((η ^ 2 / (8 * (ℓ : ℝ))) ^ 2) / 3) * ((η / 2) * (q : ℝ))) ≤ 1 / 2) :
    ∀ r : ℕ, 1 ≤ r → r ≤ ℓ →
    ∀ C : Finset V, C.card = r * q →
    (∀ a : Fin M, η * (q : ℝ) ≤ μ a →
      |((C ∩ F a).card : ℝ) - (r : ℝ) * μ a| ≤
        (((ℓ - r : ℕ) : ℝ) / (ℓ : ℝ)) * η * μ a) →
    ∃ parts : Fin r → Finset V,
      (∀ u : Fin r, (parts u).card = q) ∧
      (∀ u v : Fin r, u ≠ v → Disjoint (parts u) (parts v)) ∧
      (Finset.univ.biUnion parts = C) ∧
      (∀ (u : Fin r) (a : Fin M), η * (q : ℝ) ≤ μ a →
        |((parts u ∩ F a).card : ℝ) - μ a| ≤ η * μ a) := by
  intro r
  induction r with
  | zero => intro hr0; omega
  | succ r ih =>
    intro hr1 hrℓ C hCcard hinv
    by_cases hr_eq : r = 0
    · subst hr_eq
      refine ⟨fun _ => C, ?_, ?_, ?_, ?_⟩
      · intro _; simpa using hCcard
      · intro u v huv; exact False.elim (huv (Fin.ext (by omega)))
      · ext x; simp
      · intro _ a hμ
        have h1 := hinv a hμ
        have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
        have hratio : (((ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ)) ≤ 1 := by
          rw [div_le_one hℓpos]; exact_mod_cast Nat.sub_le ℓ 1
        have hμ0 : 0 ≤ μ a := le_trans (mul_nonneg (le_of_lt hη0) (Nat.cast_nonneg q)) hμ
        have hmul := mul_le_mul_of_nonneg_right hratio (mul_nonneg (le_of_lt hη0) hμ0)
        simpa using h1.trans (by linarith)
    · have hr2 : 2 ≤ r + 1 := by omega
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
      let δ : ℝ := η ^ 2 / (8 * (ℓ : ℝ))
      have hδ0 : 0 < δ := by positivity
      have hδ1 : δ < 1 := by
        dsimp only [δ]
        rw [div_lt_one (by positivity)]
        have hη2 : η ^ 2 < 1 := by
          have := mul_lt_mul_of_pos_left hη1 hη0
          linarith [sq η]
        have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        linarith
      obtain ⟨S', hS'C, hS'card, hS'approx⟩ :=
        exists_balanced_slice hr2 hq hCcard hη0 hη1 hδ0 hδ1 hprob
      have hstep_err : ∀ a : Fin M, η * (q : ℝ) ≤ μ a →
          |((S' ∩ F a).card : ℝ) - ((C ∩ F a).card : ℝ) / ((r + 1 : ℕ) : ℝ)| ≤
            (3 / 8) * (η / (ℓ : ℝ)) * μ a := fun a hμ =>
        step_err_arith hℓ hr2 hη0 hη1 (Nat.cast_nonneg q) hμ (hinv a hμ) (fun hL => by
          have hCeq : (C.card : ℝ) = ((r + 1 : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast hCcard
          rw [← hCeq] at hL
          exact hS'approx a hL)
      have hS'_bound : ∀ a : Fin M, η * (q : ℝ) ≤ μ a →
          |((S' ∩ F a).card : ℝ) - μ a| ≤ η * μ a := fun a hμ =>
        slice_bound_arith hℓ hr2 hη0
          (le_trans (mul_nonneg (le_of_lt hη0) (Nat.cast_nonneg q)) hμ)
          (hinv a hμ) (hstep_err a hμ)
      let C' : Finset V := C \ S'
      have hC'card : C'.card = r * q := by
        dsimp only [C']
        rw [Finset.card_sdiff hS'C, hCcard, hS'card]
        have : (r + 1) * q = r * q + q := by ring
        omega
      have hC'inv : ∀ a : Fin M, η * (q : ℝ) ≤ μ a →
          |((C' ∩ F a).card : ℝ) - (r : ℝ) * μ a| ≤
            (((ℓ - r : ℕ) : ℝ) / (ℓ : ℝ)) * η * μ a := fun a hμ =>
        rem_inv_arith hrℓ hη0
          (le_trans (mul_nonneg (le_of_lt hη0) (Nat.cast_nonneg q)) hμ)
          (by exact_mod_cast card_inter_sdiff_add hS'C) (hinv a hμ) (hstep_err a hμ)
      obtain ⟨parts', hcard', hdisj', hunion', hbound'⟩ :=
        ih (by omega) (by omega) C' hC'card hC'inv
      let parts : Fin (r + 1) → Finset V := Fin.cons S' parts'
      refine ⟨parts, ?_, ?_, ?_, ?_⟩
      · intro u
        refine Fin.cases ?_ ?_ u
        · simpa [parts] using hS'card
        · intro i; simpa [parts] using hcard' i
      · intro u v huv
        revert huv
        refine Fin.cases ?_ ?_ u <;> refine Fin.cases ?_ ?_ v
        · intro huv; exact False.elim (huv rfl)
        · intro j _
          simp only [parts, Fin.cons_zero, Fin.cons_succ]
          have hsub : parts' j ⊆ C' := by
            rw [← hunion']; exact Finset.subset_biUnion_of_mem parts' (Finset.mem_univ j)
          exact Finset.disjoint_of_subset_right hsub Finset.sdiff_disjoint.symm
        · intro i _
          simp only [parts, Fin.cons_zero, Fin.cons_succ]
          have hsub : parts' i ⊆ C' := by
            rw [← hunion']; exact Finset.subset_biUnion_of_mem parts' (Finset.mem_univ i)
          exact Finset.disjoint_of_subset_left hsub Finset.sdiff_disjoint
        · intro j i huv
          simp only [parts, Fin.cons_succ]
          exact hdisj' i j (fun h => huv (congrArg Fin.succ h))
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu⟩
          refine Fin.cases ?_ ?_ u hu
          · intro hx; exact hS'C hx
          · intro i hx
            have hxC' : x ∈ C' := by
              rw [← hunion']; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
            exact (Finset.mem_sdiff.mp hxC').1
        · intro hxC
          by_cases hxS' : x ∈ S'
          · exact ⟨0, by simpa [parts] using hxS'⟩
          · have hxC' : x ∈ C' := Finset.mem_sdiff.mpr ⟨hxC, hxS'⟩
            rw [← hunion'] at hxC'
            rcases Finset.mem_biUnion.mp hxC' with ⟨i, _, hxi⟩
            exact ⟨i.succ, by simpa [parts] using hxi⟩
      · intro u a hμ
        refine Fin.cases ?_ ?_ u
        · simpa [parts] using hS'_bound a hμ
        · intro i; simpa [parts] using hbound' i a hμ

/-- Partition a cluster `C` of cardinality `ℓ * q` (`1 ≤ ℓ`, `1 ≤ q`) into `ℓ`
pairwise disjoint subsets of cardinality `q` preserving every large intersection
`|C ∩ F a| ≥ η * |C|` within relative error `η`. -/
theorem exists_uniform_cluster_partition {V : Type*} [DecidableEq V]
    {C : Finset V} {ℓ q M : ℕ} {F : Fin M → Finset V} {η : ℝ}
    (hℓ : 1 ≤ ℓ) (hq : 1 ≤ q) (hCcard : C.card = ℓ * q)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hprob : ((2 * M + 2 : ℕ) : ℝ) *
      Real.exp (-(((η ^ 2 / (8 * (ℓ : ℝ))) ^ 2) / 3) * ((η / 2) * (q : ℝ))) ≤ 1 / 2) :
    ∃ parts : Fin ℓ → Finset V,
      (∀ u : Fin ℓ, (parts u).card = q) ∧
      (∀ u v : Fin ℓ, u ≠ v → Disjoint (parts u) (parts v)) ∧
      (Finset.univ.biUnion parts = C) ∧
      (∀ (u : Fin ℓ) (a : Fin M),
        η * (C.card : ℝ) ≤ ((C ∩ F a).card : ℝ) →
        |((parts u ∩ F a).card : ℝ) - ((C ∩ F a).card : ℝ) / (ℓ : ℝ)| ≤
          η * (((C ∩ F a).card : ℝ) / (ℓ : ℝ))) := by
  let μ : Fin M → ℝ := fun a => ((C ∩ F a).card : ℝ) / (ℓ : ℝ)
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hinv : ∀ a : Fin M, η * (q : ℝ) ≤ μ a →
      |((C ∩ F a).card : ℝ) - (ℓ : ℝ) * μ a| ≤
        (((ℓ - ℓ : ℕ) : ℝ) / (ℓ : ℝ)) * η * μ a := by
    intro a _
    have hmul : (ℓ : ℝ) * μ a = ((C ∩ F a).card : ℝ) := by
      dsimp only [μ]; field_simp [ne_of_gt hℓpos]
    rw [hmul, sub_self, abs_zero]; simp
  obtain ⟨parts, hcard, hdisj, hunion, hbound⟩ :=
    exists_uniform_partition_aux (μ := μ) hℓ hq hη0 hη1 hprob ℓ hℓ (le_refl ℓ) C hCcard hinv
  refine ⟨parts, hcard, hdisj, hunion, ?_⟩
  intro u a hlarge
  have hμ : η * (q : ℝ) ≤ μ a := by
    dsimp only [μ]
    rw [le_div_iff₀ hℓpos]
    have hCeq : (C.card : ℝ) = (ℓ : ℝ) * (q : ℝ) := by exact_mod_cast hCcard
    rw [hCeq] at hlarge; linarith
  exact hbound u a hμ

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.BalSplit.L311.ClusterRefine
