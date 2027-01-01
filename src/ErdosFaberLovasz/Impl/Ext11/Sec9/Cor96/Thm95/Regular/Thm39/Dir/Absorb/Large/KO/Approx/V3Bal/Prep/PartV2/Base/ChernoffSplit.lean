import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.Pool.Chernoff

/-!
# 2-Way Chernoff Split (`D = D_main ⊔ H_trim`) for `V3_BAL_PREP_PART_V2_BASE`

Splits an `r`-regular digraph `D` on `n` vertices (`r ≥ α n`) by a uniform
`Fin K`-coloring of its arcs into `H_trim` (color `0`) and `D_main` (colors `≠ 0`),
guaranteeing for every vertex `v` that both `dOut H_trim v` and `dIn H_trim v`
lie in `[r / (2 * K), 4 * r / K]`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.ChernoffSplit

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.Pool.Chernoff

/-- For any positive constant `c > 0`, `4 * n * exp(-c * n) < 1` for all large `n`. -/
lemma exists_four_mul_exp_lt_one (c : ℝ) (hc : 0 < c) :
    ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
      (4 : ℝ) * (n : ℝ) * Real.exp (-(c * (n : ℝ))) < 1 := by
  have h1 : ∃ N : ℕ, (8 : ℝ) / c ^ 2 + 3 ≤ (N : ℝ) := exists_nat_ge _
  rcases h1 with ⟨N, hN⟩
  refine ⟨max N 3, le_max_right _ _, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 3 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast (by omega : 0 < n)
  have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hcn : (0 : ℝ) < c * (n : ℝ) := mul_pos hc hn_pos
  have hexp : (c * (n : ℝ)) ^ 2 / 2 < Real.exp (c * (n : ℝ)) := by
    have h2 := Real.sum_le_exp_of_nonneg (le_of_lt hcn) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h2
    linarith
  have h8 : (4 : ℝ) * (n : ℝ) < (c * (n : ℝ)) ^ 2 / 2 := by
    have hcn2 : 8 < c ^ 2 * (n : ℝ) := by
      have hdiv : 8 / c ^ 2 < (n : ℝ) := by linarith
      have hc2 : (0 : ℝ) < c ^ 2 := sq_pos_of_pos hc
      have := (div_lt_iff₀ hc2).mp hdiv
      linarith
    have hmul : 8 * (n : ℝ) < (c ^ 2 * (n : ℝ)) * (n : ℝ) :=
      mul_lt_mul_of_pos_right hcn2 hn_pos
    nlinarith
  have hlt : (4 : ℝ) * (n : ℝ) < Real.exp (c * (n : ℝ)) := lt_trans h8 hexp
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  exact hlt

/-- 2-way uniform Chernoff split of an `r`-regular digraph `D` into `D_main` and `H_trim`. -/
theorem exists_trim_split (α : ℝ) (hα : 0 < α) (K : ℕ) (hK : 2 ≤ K) :
    ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ (D : Finset (V × V)) (r : ℕ),
      α * (n : ℝ) ≤ (r : ℝ) →
      IsDigraphRegular D r →
      ∃ D_main H_trim : Finset (V × V),
        D_main ⊆ D ∧ H_trim ⊆ D ∧ Disjoint D_main H_trim ∧ D_main ∪ H_trim = D ∧
        (∀ v : V,
          (r : ℝ) / (2 * (K : ℝ)) ≤ (dOut H_trim v : ℝ) ∧
          (dOut H_trim v : ℝ) ≤ 4 * (r : ℝ) / (K : ℝ)) ∧
        (∀ v : V,
          (r : ℝ) / (2 * (K : ℝ)) ≤ (dIn H_trim v : ℝ) ∧
          (dIn H_trim v : ℝ) ≤ 4 * (r : ℝ) / (K : ℝ)) := by
  have hKpos : 0 < K := by omega
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  have hc_pos : 0 < α / (8 * (K : ℝ)) := by positivity
  obtain ⟨n0, hn0_3, hn0⟩ := exists_four_mul_exp_lt_one (α / (8 * (K : ℝ))) hc_pos
  refine ⟨n0, hn0_3, fun n hn V _ _ hVcard D r hr_lb hDreg => ?_⟩
  let c0 : Fin K := ⟨0, hKpos⟩
  let outSet : V → Finset (V × V) := fun v => D.filter (fun e => e.1 = v)
  let inSet : V → Finset (V × V) := fun v => D.filter (fun e => e.2 = v)
  have hout_card : ∀ v : V, (outSet v).card = r := fun v => (hDreg v).1
  have hin_card : ∀ v : V, (inSet v).card = r := fun v => (hDreg v).2
  let badOutLo : V → ((V × V) → Fin K) → Prop := fun v ω =>
    (((outSet v).filter (fun e => ω e = c0)).card : ℝ) ≤ (r : ℝ) / (2 * (K : ℝ))
  let badOutHi : V → ((V × V) → Fin K) → Prop := fun v ω =>
    4 * (r : ℝ) / (K : ℝ) ≤ (((outSet v).filter (fun e => ω e = c0)).card : ℝ)
  let badInLo : V → ((V × V) → Fin K) → Prop := fun v ω =>
    (((inSet v).filter (fun e => ω e = c0)).card : ℝ) ≤ (r : ℝ) / (2 * (K : ℝ))
  let badInHi : V → ((V × V) → Fin K) → Prop := fun v ω =>
    4 * (r : ℝ) / (K : ℝ) ≤ (((inSet v).filter (fun e => ω e = c0)).card : ℝ)
  let bad : ((V × V) → Fin K) → Prop := fun ω =>
    ((∃ v ∈ (Finset.univ : Finset V), badOutLo v ω) ∨
     (∃ v ∈ (Finset.univ : Finset V), badOutHi v ω)) ∨
    ((∃ v ∈ (Finset.univ : Finset V), badInLo v ω) ∨
     (∃ v ∈ (Finset.univ : Finset V), badInHi v ω))
  have hbound_lo : ∀ (A : Finset (V × V)), A.card = r →
      unifProb (fun ω : (V × V) → Fin K =>
        ((A.filter (fun e => ω e = c0)).card : ℝ) ≤ (r : ℝ) / (2 * (K : ℝ))) ≤
      Real.exp (-(α / (8 * (K : ℝ)) * (n : ℝ))) := by
    intro A hA
    have h1 := unifProb_chernoff_lower hKpos A c0 (a := (r : ℝ) / (2 * (K : ℝ)))
      (δ := (1 : ℝ) / 2) (by norm_num) (by rw [hA]; ring_nf; rfl)
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    rw [hA]
    have hdiv : α * (n : ℝ) / (8 * (K : ℝ)) ≤ (r : ℝ) / (8 * (K : ℝ)) :=
      div_le_div_of_nonneg_right hr_lb (by positivity)
    have hEq1 : ((1 : ℝ) / 2) ^ 2 * ((r : ℝ) / (K : ℝ)) / 2 = (r : ℝ) / (8 * (K : ℝ)) := by ring
    have hEq2 : α / (8 * (K : ℝ)) * (n : ℝ) = α * (n : ℝ) / (8 * (K : ℝ)) := by ring
    linarith
  have hbound_hi : ∀ (A : Finset (V × V)), A.card = r →
      unifProb (fun ω : (V × V) → Fin K =>
        4 * (r : ℝ) / (K : ℝ) ≤ ((A.filter (fun e => ω e = c0)).card : ℝ)) ≤
      Real.exp (-(α / (8 * (K : ℝ)) * (n : ℝ))) := by
    intro A hA
    have hμ : 8 * (A.card : ℝ) ≤ (K : ℝ) * (8 * (r : ℝ) / (K : ℝ)) := by
      rw [hA, mul_div_cancel₀ _ (ne_of_gt hKr)]
    have h1 := unifProb_chernoff_upper hKpos A c0 (D := 8 * (r : ℝ) / (K : ℝ)) hμ
    have hEqD : 8 * (r : ℝ) / (K : ℝ) / 2 = 4 * (r : ℝ) / (K : ℝ) := by ring
    rw [hEqD] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hdiv : α * (n : ℝ) / (8 * (K : ℝ)) ≤ 2 * (r : ℝ) / (K : ℝ) := by
      have : α * (n : ℝ) / (8 * (K : ℝ)) ≤ (r : ℝ) / (8 * (K : ℝ)) :=
        div_le_div_of_nonneg_right hr_lb (by positivity)
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
      have : (r : ℝ) / (8 * (K : ℝ)) ≤ 2 * (r : ℝ) / (K : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hKr]; nlinarith
      linarith
    have hEq1 : -(8 * (r : ℝ) / (K : ℝ)) / 4 = -(2 * (r : ℝ) / (K : ℝ)) := by ring
    have hEq2 : α / (8 * (K : ℝ)) * (n : ℝ) = α * (n : ℝ) / (8 * (K : ℝ)) := by ring
    linarith
  have hprob_lt : unifProb bad < 1 := by
    have hsum1 : unifProb (fun ω => ∃ v ∈ (Finset.univ : Finset V), badOutLo v ω) ≤
        (n : ℝ) * Real.exp (-(α / (8 * (K : ℝ)) * (n : ℝ))) := by
      refine (unifProb_biUnion_le Finset.univ badOutLo).trans ?_
      calc ∑ v ∈ (Finset.univ : Finset V), unifProb (badOutLo v)
          ≤ ∑ _v ∈ (Finset.univ : Finset V), Real.exp (-(α / (8 * (K : ℝ)) * (n : ℝ))) :=
            Finset.sum_le_sum fun v _ => hbound_lo (outSet v) (hout_card v)
        _ = (n : ℝ) * Real.exp (-(α / (8 * (K : ℝ)) * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, hVcard, nsmul_eq_mul]
    have hsum2 : unifProb (fun ω => ∃ v ∈ (Finset.univ : Finset V), badOutHi v ω) ≤
        (n : ℝ) * Real.exp (-(α / (8 * (K : ℝ)) * (n : ℝ))) := by
      refine (unifProb_biUnion_le Finset.univ badOutHi).trans ?_
      calc ∑ v ∈ (Finset.univ : Finset V), unifProb (badOutHi v)
          ≤ ∑ _v ∈ (Finset.univ : Finset V), Real.exp (-(α / (8 * (K : ℝ)) * (n : ℝ))) :=
            Finset.sum_le_sum fun v _ => hbound_hi (outSet v) (hout_card v)
        _ = (n : ℝ) * Real.exp (-(α / (8 * (K : ℝ)) * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, hVcard, nsmul_eq_mul]
    have hsum3 : unifProb (fun ω => ∃ v ∈ (Finset.univ : Finset V), badInLo v ω) ≤
        (n : ℝ) * Real.exp (-(α / (8 * (K : ℝ)) * (n : ℝ))) := by
      refine (unifProb_biUnion_le Finset.univ badInLo).trans ?_
      calc ∑ v ∈ (Finset.univ : Finset V), unifProb (badInLo v)
          ≤ ∑ _v ∈ (Finset.univ : Finset V), Real.exp (-(α / (8 * (K : ℝ)) * (n : ℝ))) :=
            Finset.sum_le_sum fun v _ => hbound_lo (inSet v) (hin_card v)
        _ = (n : ℝ) * Real.exp (-(α / (8 * (K : ℝ)) * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, hVcard, nsmul_eq_mul]
    have hsum4 : unifProb (fun ω => ∃ v ∈ (Finset.univ : Finset V), badInHi v ω) ≤
        (n : ℝ) * Real.exp (-(α / (8 * (K : ℝ)) * (n : ℝ))) := by
      refine (unifProb_biUnion_le Finset.univ badInHi).trans ?_
      calc ∑ v ∈ (Finset.univ : Finset V), unifProb (badInHi v)
          ≤ ∑ _v ∈ (Finset.univ : Finset V), Real.exp (-(α / (8 * (K : ℝ)) * (n : ℝ))) :=
            Finset.sum_le_sum fun v _ => hbound_hi (inSet v) (hin_card v)
        _ = (n : ℝ) * Real.exp (-(α / (8 * (K : ℝ)) * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, hVcard, nsmul_eq_mul]
    have hu : unifProb bad ≤ 4 * (n : ℝ) * Real.exp (-(α / (8 * (K : ℝ)) * (n : ℝ))) := by
      have ha := unifProb_union_le
        (fun ω => (∃ v ∈ (Finset.univ : Finset V), badOutLo v ω) ∨
          (∃ v ∈ (Finset.univ : Finset V), badOutHi v ω))
        (fun ω => (∃ v ∈ (Finset.univ : Finset V), badInLo v ω) ∨
          (∃ v ∈ (Finset.univ : Finset V), badInHi v ω))
      have hb := unifProb_union_le
        (fun ω => ∃ v ∈ (Finset.univ : Finset V), badOutLo v ω)
        (fun ω => ∃ v ∈ (Finset.univ : Finset V), badOutHi v ω)
      have hc := unifProb_union_le
        (fun ω => ∃ v ∈ (Finset.univ : Finset V), badInLo v ω)
        (fun ω => ∃ v ∈ (Finset.univ : Finset V), badInHi v ω)
      linarith
    exact lt_of_le_of_lt hu (hn0 n hn)
  obtain ⟨ω, hω⟩ := exists_not_of_unifProb_lt_one hKpos bad hprob_lt
  let H_trim : Finset (V × V) := D.filter (fun e => ω e = c0)
  let D_main : Finset (V × V) := D.filter (fun e => ω e ≠ c0)
  refine ⟨D_main, H_trim, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2
  · ext e
    simp only [D_main, H_trim, Finset.mem_union, Finset.mem_filter]
    by_cases h : ω e = c0 <;> simp [h]
  · intro v
    have hout_eq : dOut H_trim v = ((outSet v).filter (fun e => ω e = c0)).card := by
      simp only [dOut, H_trim, outSet, Finset.filter_filter]
      congr 1; ext e; simp only [Finset.mem_filter]; tauto
    rw [hout_eq]
    have h1 : ¬ badOutLo v ω := fun h => hω (Or.inl (Or.inl ⟨v, Finset.mem_univ v, h⟩))
    have h2 : ¬ badOutHi v ω := fun h => hω (Or.inl (Or.inr ⟨v, Finset.mem_univ v, h⟩))
    exact ⟨le_of_not_ge h1, le_of_not_ge h2⟩
  · intro v
    have hin_eq : dIn H_trim v = ((inSet v).filter (fun e => ω e = c0)).card := by
      simp only [dIn, H_trim, inSet, Finset.filter_filter]
      congr 1; ext e; simp only [Finset.mem_filter]; tauto
    rw [hin_eq]
    have h1 : ¬ badInLo v ω := fun h => hω (Or.inr (Or.inl ⟨v, Finset.mem_univ v, h⟩))
    have h2 : ¬ badInHi v ω := fun h => hω (Or.inr (Or.inr ⟨v, Finset.mem_univ v, h⟩))
    exact ⟨le_of_not_ge h1, le_of_not_ge h2⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.ChernoffSplit
