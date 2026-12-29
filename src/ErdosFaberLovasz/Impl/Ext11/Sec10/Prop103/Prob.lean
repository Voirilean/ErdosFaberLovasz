import Mathlib

/-!
# Probabilistic tools for Proposition 10.3

This file develops elementary finite probabilistic machinery for the proof of
Proposition 10.3 of Kang--Kelly--Kühn--Methuku--Osthus (arXiv:2101.04698v3):

* a binomial tail bound (the weight-one case of the weighted Chernoff inequality,
  Theorem 4.1 of the paper);
* a finite "random subset" union bound: if a list of deviation events has total
  bad weight `< 1`, then some subset avoids all of them.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec10.Prop103.Prob

open scoped BigOperators

/-- The binomial weight `C(m,k) p^k (1-p)^(m-k)`. -/
noncomputable def binomWeight (p : ℝ) (m k : ℕ) : ℝ :=
  (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)

lemma binomWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m k : ℕ) :
    0 ≤ binomWeight p m k := by
  unfold binomWeight
  have h1 : 0 ≤ p ^ k := pow_nonneg hp0 k
  have h2 : 0 ≤ (1 - p) ^ (m - k) := pow_nonneg (by linarith) _
  positivity

lemma sum_binomWeight (p : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), binomWeight p m k = 1 := by
  have h := add_pow (1 - p) p m
  rw [show 1 - p + p = 1 by ring, one_pow] at h
  rw [h]
  rw [← Finset.sum_range_reflect (fun k => binomWeight p m k) (m + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < m + 1 := Finset.mem_range.mp hk
  have hk'' : k ≤ m := Nat.lt_succ_iff.mp hk'
  have hsub : m + 1 - 1 - k = m - k := by omega
  unfold binomWeight
  rw [hsub, Nat.choose_symm hk'']
  have hcard : m - (m - k) = k := Nat.sub_sub_self hk''
  rw [hcard]
  ring

lemma sum_binomWeight_mul_exp (p : ℝ) (m : ℕ) (lam : ℝ) :
    ∑ k ∈ Finset.range (m + 1), binomWeight p m k * Real.exp (lam * k)
      = (1 - p + p * Real.exp lam) ^ m := by
  rw [← Finset.sum_range_reflect
    (fun k => binomWeight p m k * Real.exp (lam * k)) (m + 1)]
  have h := add_pow (1 - p) (p * Real.exp lam) m
  rw [h]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < m + 1 := Finset.mem_range.mp hk
  have hk'' : k ≤ m := Nat.lt_succ_iff.mp hk'
  have hsub : m + 1 - 1 - k = m - k := by omega
  rw [hsub]
  unfold binomWeight
  rw [Nat.choose_symm hk'']
  have hcard : m - (m - k) = k := Nat.sub_sub_self hk''
  rw [hcard]
  rw [mul_pow]
  rw [← Real.exp_nat_mul]
  rw [show lam * (m - k : ℕ) = (m - k : ℕ) * lam by ring]
  ring

lemma mgf_bound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) (lam : ℝ) :
    (1 - p + p * Real.exp lam) ^ m ≤ Real.exp (p * m * (Real.exp lam - 1)) := by
  have hbase : 0 ≤ 1 - p + p * Real.exp lam := by
    have := Real.exp_pos lam
    nlinarith
  have hx : 1 - p + p * Real.exp lam ≤ Real.exp (p * (Real.exp lam - 1)) := by
    have h := Real.add_one_le_exp (p * (Real.exp lam - 1))
    linarith
  calc (1 - p + p * Real.exp lam) ^ m
      ≤ (Real.exp (p * (Real.exp lam - 1))) ^ m := pow_le_pow_left hbase hx m
    _ = Real.exp (↑m * (p * (Real.exp lam - 1))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp (p * m * (Real.exp lam - 1)) := by
        congr 1
        ring

lemma binom_upper_tail (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => p * m + t < (k : ℝ)),
      binomWeight p m k ≤ Real.exp (-t ^ 2 / (4 * (p * m + t))) := by
  by_cases ht0 : t = 0
  · subst ht0
    have hsub : (Finset.range (m + 1)).filter (fun k : ℕ => p * m + 0 < (k : ℝ)) ⊆
        Finset.range (m + 1) := Finset.filter_subset _ _
    calc ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => p * m + 0 < (k : ℝ)),
            binomWeight p m k
        ≤ ∑ k ∈ Finset.range (m + 1), binomWeight p m k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun k _ _ => binomWeight_nonneg hp0.le hp1.le m k)
      _ = 1 := sum_binomWeight p m
      _ = Real.exp (-(0:ℝ) ^ 2 / (4 * (p * m + 0))) := by simp
  · set μ : ℝ := p * m with hμ
    set lam : ℝ := t / (2 * (μ + t)) with hlam
    have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hμ0 : 0 ≤ μ := by positivity
    have hden : 0 < μ + t := by linarith
    have hlam0 : 0 ≤ lam := div_nonneg ht (by linarith)
    have hlam1 : lam ≤ 1 := by
      rw [div_le_one (by linarith)]
      nlinarith
    have hlamabs : |lam| ≤ 1 := by rw [abs_of_nonneg hlam0]; exact hlam1
    have hstep1 :
        Real.exp (lam * (μ + t)) *
          ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => μ + t < (k : ℝ)),
            binomWeight p m k
          ≤ ∑ k ∈ Finset.range (m + 1), binomWeight p m k * Real.exp (lam * k) := by
      rw [Finset.mul_sum]
      have hsub : (Finset.range (m + 1)).filter (fun k : ℕ => μ + t < (k : ℝ)) ⊆
          Finset.range (m + 1) := Finset.filter_subset _ _
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
      · apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_filter] at hk
        have hklt : μ + t < (k : ℝ) := hk.2
        have hExp : Real.exp (lam * (μ + t)) ≤ Real.exp (lam * k) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left (le_of_lt hklt) hlam0
          linarith
        calc Real.exp (lam * (μ + t)) * binomWeight p m k
            ≤ Real.exp (lam * k) * binomWeight p m k :=
              mul_le_mul_of_nonneg_right hExp (binomWeight_nonneg hp0.le hp1.le m k)
          _ = binomWeight p m k * Real.exp (lam * k) := by ring
      · intro k _ _
        exact mul_nonneg (binomWeight_nonneg hp0.le hp1.le m k) (Real.exp_pos _).le
    have hstep2 : ∑ k ∈ Finset.range (m + 1), binomWeight p m k * Real.exp (lam * k)
        ≤ Real.exp (μ * (Real.exp lam - 1)) := by
      rw [sum_binomWeight_mul_exp]
      simpa [μ] using mgf_bound hp0.le hp1.le m lam
    have hcomb := hstep1.trans hstep2
    have hexp_pos : 0 < Real.exp (lam * (μ + t)) := Real.exp_pos _
    have hsum_le : ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => μ + t < (k : ℝ)),
          binomWeight p m k
        ≤ Real.exp (μ * (Real.exp lam - 1) - lam * (μ + t)) := by
      have hdiv : Real.exp (μ * (Real.exp lam - 1)) / Real.exp (lam * (μ + t))
          = Real.exp (μ * (Real.exp lam - 1) - lam * (μ + t)) := by
        rw [← Real.exp_sub]
      rw [← hdiv]
      exact (le_div_iff₀ hexp_pos).mpr (by rwa [mul_comm] at hcomb)
    have hexp_bound : μ * (Real.exp lam - 1) - lam * (μ + t) ≤ -t ^ 2 / (4 * (μ + t)) := by
      have hquad : Real.exp lam - 1 ≤ lam + lam ^ 2 := by
        have h := Real.abs_exp_sub_one_sub_id_le hlamabs
        have h2 : Real.exp lam - 1 - lam ≤ |Real.exp lam - 1 - lam| := le_abs_self _
        linarith
      have h1 : μ * (Real.exp lam - 1) ≤ μ * (lam + lam ^ 2) :=
        mul_le_mul_of_nonneg_left hquad hμ0
      have h2 : μ * (lam + lam ^ 2) - lam * (μ + t) = μ * lam ^ 2 - lam * t := by ring
      have h3 : μ * lam ^ 2 - lam * t = -t ^ 2 * (μ + 2 * t) / (4 * (μ + t) ^ 2) := by
        rw [hlam]
        field_simp
        ring
      have h4 : -t ^ 2 * (μ + 2 * t) / (4 * (μ + t) ^ 2) ≤ -t ^ 2 / (4 * (μ + t)) := by
        have hd1 : 0 < 4 * (μ + t) ^ 2 := by positivity
        have hd2 : 0 < 4 * (μ + t) := by positivity
        rw [div_le_div_iff hd1 hd2]
        nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) ht, mul_nonneg (sq_nonneg t) hμ0]
      linarith
    calc ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => μ + t < (k : ℝ)),
            binomWeight p m k
        ≤ Real.exp (μ * (Real.exp lam - 1) - lam * (μ + t)) := hsum_le
      _ ≤ Real.exp (-t ^ 2 / (4 * (μ + t))) := Real.exp_le_exp.mpr hexp_bound
      _ = Real.exp (-t ^ 2 / (4 * (p * m + t))) := by simp [μ]

lemma lam_sq_sub_le {μ t lam : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t) (hden : 0 < μ + t)
    (hlam : lam = t / (2 * (μ + t))) :
    μ * lam ^ 2 - lam * t ≤ -t ^ 2 / (4 * (μ + t)) := by
  have h3 : μ * lam ^ 2 - lam * t = -t ^ 2 * (μ + 2 * t) / (4 * (μ + t) ^ 2) := by
    rw [hlam]
    field_simp
    ring
  have h4 : -t ^ 2 * (μ + 2 * t) / (4 * (μ + t) ^ 2) ≤ -t ^ 2 / (4 * (μ + t)) := by
    have hd1 : 0 < 4 * (μ + t) ^ 2 := by positivity
    have hd2 : 0 < 4 * (μ + t) := by positivity
    rw [div_le_div_iff hd1 hd2]
    nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) ht, mul_nonneg (sq_nonneg t) hμ]
  linarith

lemma binom_lower_tail (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => (k : ℝ) < p * m - t),
      binomWeight p m k ≤ Real.exp (-t ^ 2 / (4 * (p * m + t))) := by
  by_cases ht0 : t = 0
  · subst ht0
    have hsub : (Finset.range (m + 1)).filter (fun k : ℕ => (k : ℝ) < p * m - 0) ⊆
        Finset.range (m + 1) := Finset.filter_subset _ _
    calc ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => (k : ℝ) < p * m - 0),
            binomWeight p m k
        ≤ ∑ k ∈ Finset.range (m + 1), binomWeight p m k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun k _ _ => binomWeight_nonneg hp0.le hp1.le m k)
      _ = 1 := sum_binomWeight p m
      _ = Real.exp (-(0:ℝ) ^ 2 / (4 * (p * m + 0))) := by simp
  · set μ : ℝ := p * m with hμ
    set lam : ℝ := t / (2 * (μ + t)) with hlam
    have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hμ0 : 0 ≤ μ := by positivity
    have hden : 0 < μ + t := by linarith
    have hlam0 : 0 ≤ lam := div_nonneg ht (by linarith)
    have hlam1 : lam ≤ 1 := by
      rw [div_le_one (by linarith)]
      nlinarith
    have hlamabs : |lam| ≤ 1 := by rw [abs_of_nonneg hlam0]; exact hlam1
    have hstep1 :
        Real.exp (-(lam * (μ - t))) *
          ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => (k : ℝ) < μ - t),
            binomWeight p m k
          ≤ ∑ k ∈ Finset.range (m + 1), binomWeight p m k * Real.exp (-(lam * k)) := by
      rw [Finset.mul_sum]
      have hsub : (Finset.range (m + 1)).filter (fun k : ℕ => (k : ℝ) < μ - t) ⊆
          Finset.range (m + 1) := Finset.filter_subset _ _
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
      · apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_filter] at hk
        have hklt : (k : ℝ) < μ - t := hk.2
        have hExp : Real.exp (-(lam * (μ - t))) ≤ Real.exp (-(lam * k)) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left (le_of_lt hklt) hlam0
          linarith
        calc Real.exp (-(lam * (μ - t))) * binomWeight p m k
            ≤ Real.exp (-(lam * k)) * binomWeight p m k :=
              mul_le_mul_of_nonneg_right hExp (binomWeight_nonneg hp0.le hp1.le m k)
          _ = binomWeight p m k * Real.exp (-(lam * k)) := by ring
      · intro k _ _
        exact mul_nonneg (binomWeight_nonneg hp0.le hp1.le m k) (Real.exp_pos _).le
    have hstep2 :
        ∑ k ∈ Finset.range (m + 1), binomWeight p m k * Real.exp (-(lam * k))
          ≤ Real.exp (μ * (Real.exp (-lam) - 1)) := by
      have hrew : ∑ k ∈ Finset.range (m + 1), binomWeight p m k * Real.exp (-(lam * k))
          = ∑ k ∈ Finset.range (m + 1), binomWeight p m k * Real.exp ((-lam) * k) := by
        apply Finset.sum_congr rfl
        intro k _
        congr 1
        ring
      rw [hrew, sum_binomWeight_mul_exp]
      simpa [μ] using mgf_bound hp0.le hp1.le m (-lam)
    have hcomb := hstep1.trans hstep2
    have hexp_pos : 0 < Real.exp (-(lam * (μ - t))) := Real.exp_pos _
    have hsum_le :
        ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => (k : ℝ) < μ - t),
            binomWeight p m k
          ≤ Real.exp (μ * (Real.exp (-lam) - 1) + lam * (μ - t)) := by
      have hdiv : Real.exp (μ * (Real.exp (-lam) - 1)) / Real.exp (-(lam * (μ - t)))
          = Real.exp (μ * (Real.exp (-lam) - 1) + lam * (μ - t)) := by
        rw [← Real.exp_sub]
        congr 1
        ring
      rw [← hdiv]
      exact (le_div_iff₀ hexp_pos).mpr (by rwa [mul_comm] at hcomb)
    have hexp_bound :
        μ * (Real.exp (-lam) - 1) + lam * (μ - t) ≤ -t ^ 2 / (4 * (μ + t)) := by
      have hquad : Real.exp (-lam) - 1 ≤ -lam + lam ^ 2 := by
        have h := Real.abs_exp_sub_one_sub_id_le (x := -lam) (by simpa [abs_neg] using hlamabs)
        have h2 : Real.exp (-lam) - 1 - (-lam) ≤ |Real.exp (-lam) - 1 - (-lam)| := le_abs_self _
        rw [show (-lam) ^ 2 = lam ^ 2 by ring] at h
        linarith
      have h1 : μ * (Real.exp (-lam) - 1) ≤ μ * (-lam + lam ^ 2) :=
        mul_le_mul_of_nonneg_left hquad hμ0
      have h2 : μ * (-lam + lam ^ 2) + lam * (μ - t) = μ * lam ^ 2 - lam * t := by ring
      have h3 := lam_sq_sub_le hμ0 ht hden hlam
      linarith
    calc ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => (k : ℝ) < μ - t),
            binomWeight p m k
        ≤ Real.exp (μ * (Real.exp (-lam) - 1) + lam * (μ - t)) := hsum_le
      _ ≤ Real.exp (-t ^ 2 / (4 * (μ + t))) := Real.exp_le_exp.mpr hexp_bound
      _ = Real.exp (-t ^ 2 / (4 * (p * m + t))) := by simp [μ]

lemma sum_union_le {α : Type*} [DecidableEq α] {f : α → ℝ} {s t : Finset α}
    (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (f := f) (s₁ := s) (s₂ := t)
  have hpos : 0 ≤ ∑ x ∈ s ∩ t, f x := by
    apply Finset.sum_nonneg
    intro x hx
    apply hf
    rw [Finset.mem_union]
    exact Or.inl (Finset.mem_inter.mp hx).1
  linarith

lemma binom_two_sided (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => t < |(k : ℝ) - p * m|),
      binomWeight p m k ≤ 2 * Real.exp (-t ^ 2 / (4 * (p * m + t))) := by
  have hsub : (Finset.range (m + 1)).filter (fun k : ℕ => t < |(k : ℝ) - p * m|) ⊆
      (Finset.range (m + 1)).filter (fun k : ℕ => p * m + t < (k : ℝ)) ∪
      (Finset.range (m + 1)).filter (fun k : ℕ => (k : ℝ) < p * m - t) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_union]
    have hk' := hk.1
    have hgt : t < |(k : ℝ) - p * m| := hk.2
    rcases lt_or_ge (p * m + t) (k : ℝ) with h | h
    · left
      exact Finset.mem_filter.mpr ⟨hk', h⟩
    · right
      have hx : (k : ℝ) - p * m < -t := by
        rcases lt_abs.mp hgt with hpos | hneg
        · linarith
        · linarith
      exact Finset.mem_filter.mpr ⟨hk', by linarith⟩
  have h1 : ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => t < |(k : ℝ) - p * m|),
        binomWeight p m k
      ≤ ∑ k ∈ ((Finset.range (m + 1)).filter (fun k : ℕ => p * m + t < (k : ℝ)) ∪
      (Finset.range (m + 1)).filter (fun k : ℕ => (k : ℝ) < p * m - t)),
        binomWeight p m k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => binomWeight_nonneg hp0.le hp1.le m k)
  have h2 : ∑ k ∈ ((Finset.range (m + 1)).filter (fun k : ℕ => p * m + t < (k : ℝ)) ∪
      (Finset.range (m + 1)).filter (fun k : ℕ => (k : ℝ) < p * m - t)),
        binomWeight p m k
      ≤ ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => p * m + t < (k : ℝ)),
          binomWeight p m k
        + ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => (k : ℝ) < p * m - t),
          binomWeight p m k :=
    sum_union_le (fun k _ => binomWeight_nonneg hp0.le hp1.le m k)
  have hu := binom_upper_tail p hp0 hp1 m t ht
  have hl := binom_lower_tail p hp0 hp1 m t ht
  linarith

/-! ### Weighted subsets and the union bound -/

/-- Weight of a subset `R` of a finite set `E` under the product Bernoulli`(p)` measure. -/
noncomputable def subsetWeight {β : Type*} [DecidableEq β] (E : Finset β) (p : ℝ)
    (R : Finset β) : ℝ :=
  p ^ R.card * (1 - p) ^ (E.card - R.card)

lemma subsetWeight_nonneg {β : Type*} [DecidableEq β] {E : Finset β} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : Finset β) : 0 ≤ subsetWeight E p R := by
  unfold subsetWeight
  have h1 : 0 ≤ p ^ R.card := pow_nonneg hp0 _
  have h2 : 0 ≤ (1 - p) ^ (E.card - R.card) := pow_nonneg (by linarith) _
  positivity

lemma sum_subsetWeight_inter_eq_aux {β : Type*} [DecidableEq β] (A B : Finset β)
    (hAB : Disjoint A B) (p : ℝ) (k : ℕ) :
    ∑ R ∈ (A ∪ B).powerset.filter (fun R => (R ∩ A).card = k),
        p ^ R.card * (1 - p) ^ ((A ∪ B).card - R.card)
      = (A.card.choose k : ℝ) * p ^ k * (1 - p) ^ (A.card - k) := by
  revert hAB
  refine Finset.induction_on B ?_ ?_
  · intro hAB
    rw [Finset.union_empty]
    have hfilter : A.powerset.filter (fun R => (R ∩ A).card = k) = A.powersetCard k := by
      ext R
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hRA, hcard⟩
        have hInt : R ∩ A = R := Finset.inter_eq_left.mpr hRA
        exact ⟨hRA, by rwa [hInt] at hcard⟩
      · rintro ⟨hRA, hk⟩
        have hInt : R ∩ A = R := Finset.inter_eq_left.mpr hRA
        exact ⟨hRA, by rw [hInt]; exact hk⟩
    rw [hfilter]
    have hconst : ∀ R ∈ A.powersetCard k,
        p ^ R.card * (1 - p) ^ (A.card - R.card) = p ^ k * (1 - p) ^ (A.card - k) := by
      intro R hR
      rw [Finset.mem_powersetCard] at hR
      rw [hR.2]
    rw [Finset.sum_congr rfl hconst]
    rw [Finset.sum_const, Finset.card_powersetCard]
    simp only [nsmul_eq_mul]
    ring
  · intro b B hb ih hAB
    have hbA : b ∉ A := fun h => Finset.disjoint_left.mp hAB h (Finset.mem_insert_self b B)
    have hAB' : Disjoint A B := by
      rw [Finset.disjoint_left] at hAB ⊢
      intro x hxA hxB
      exact hAB hxA (Finset.mem_insert_of_mem hxB)
    have hbS : b ∉ A ∪ B := by
      rw [Finset.mem_union]; push_neg; exact ⟨hbA, hb⟩
    rw [Finset.union_insert, Finset.powerset_insert]
    set P : Finset β → Prop := fun R => (R ∩ A).card = k
    have hdisj : Disjoint ((A ∪ B).powerset)
        (Finset.image (insert b) (A ∪ B).powerset) := by
      rw [Finset.disjoint_left]
      intro R hR hR'
      have hRS : R ⊆ A ∪ B := Finset.mem_powerset.mp hR
      have hbR : b ∉ R := fun h => hbS (hRS h)
      rcases Finset.mem_image.mp hR' with ⟨R0, _, rfl⟩
      exact hbR (Finset.mem_insert_self b R0)
    have hdisjf : Disjoint (((A ∪ B).powerset).filter P)
        ((Finset.image (insert b) (A ∪ B).powerset).filter P) :=
      hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [Finset.filter_union, Finset.sum_union hdisjf]
    have hfirst : ∑ R ∈ ((A ∪ B).powerset).filter P,
          p ^ R.card * (1 - p) ^ ((insert b (A ∪ B)).card - R.card)
        = (1 - p) * ∑ R ∈ ((A ∪ B).powerset).filter P,
          p ^ R.card * (1 - p) ^ ((A ∪ B).card - R.card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro R hR
      rw [Finset.mem_filter] at hR
      have hRS : R ⊆ A ∪ B := Finset.mem_powerset.mp hR.1
      have hcardR : R.card ≤ (A ∪ B).card := Finset.card_le_card hRS
      have hcardE : (insert b (A ∪ B)).card = (A ∪ B).card + 1 :=
        Finset.card_insert_of_not_mem hbS
      have hsub : (A ∪ B).card + 1 - R.card = ((A ∪ B).card - R.card) + 1 := by omega
      rw [hcardE, hsub, pow_succ]
      ring
    rw [hfirst]
    have hfilter_img : (Finset.image (insert b) (A ∪ B).powerset).filter P
        = Finset.image (insert b) (((A ∪ B).powerset).filter P) := by
      ext R
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨R0, hR0, rfl⟩, hcond⟩
        refine ⟨R0, ⟨hR0, ?_⟩, rfl⟩
        have hinter : (insert b R0) ∩ A = R0 ∩ A := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hx | hx, hxA⟩
            · exact absurd (hx ▸ hxA) hbA
            · exact ⟨hx, hxA⟩
          · rintro ⟨hx, hxA⟩
            exact ⟨Or.inr hx, hxA⟩
        dsimp only [P] at hcond
        rwa [hinter] at hcond
      · rintro ⟨R0, ⟨hR0, hcond⟩, rfl⟩
        refine ⟨⟨R0, hR0, rfl⟩, ?_⟩
        have hinter : (insert b R0) ∩ A = R0 ∩ A := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hx | hx, hxA⟩
            · exact absurd (hx ▸ hxA) hbA
            · exact ⟨hx, hxA⟩
          · rintro ⟨hx, hxA⟩
            exact ⟨Or.inr hx, hxA⟩
        dsimp only [P] at hcond ⊢
        rw [hinter]
        exact hcond
    rw [hfilter_img]
    have hinj : ∀ R1 ∈ ((A ∪ B).powerset).filter P,
        ∀ R2 ∈ ((A ∪ B).powerset).filter P,
          insert b R1 = insert b R2 → R1 = R2 := by
      intro R1 h1 R2 h2 hEq
      have h1' := Finset.mem_filter.mp h1
      have h2' := Finset.mem_filter.mp h2
      have hb1 : b ∉ R1 := fun h => hbS (Finset.mem_powerset.mp h1'.1 h)
      have hb2 : b ∉ R2 := fun h => hbS (Finset.mem_powerset.mp h2'.1 h)
      ext x
      have hmem := congrArg (fun X => x ∈ X) hEq
      simp only [Finset.mem_insert] at hmem
      constructor
      · intro hx
        have hne : x ≠ b := fun h => hb1 (h ▸ hx)
        rcases hmem.mp (Or.inr hx) with h | h
        · exact absurd h hne
        · exact h
      · intro hx
        have hne : x ≠ b := fun h => hb2 (h ▸ hx)
        rcases hmem.mpr (Or.inr hx) with h | h
        · exact absurd h hne
        · exact h
    rw [Finset.sum_image hinj]
    have hsecond : ∑ R0 ∈ ((A ∪ B).powerset).filter P,
          p ^ (insert b R0).card * (1 - p) ^ ((insert b (A ∪ B)).card - (insert b R0).card)
        = p * ∑ R0 ∈ ((A ∪ B).powerset).filter P,
          p ^ R0.card * (1 - p) ^ ((A ∪ B).card - R0.card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro R0 hR0
      rw [Finset.mem_filter] at hR0
      have hR0S : R0 ⊆ A ∪ B := Finset.mem_powerset.mp hR0.1
      have hbR0 : b ∉ R0 := fun h => hbS (hR0S h)
      have hcardR0 : R0.card ≤ (A ∪ B).card := Finset.card_le_card hR0S
      rw [Finset.card_insert_of_not_mem hbR0, Finset.card_insert_of_not_mem hbS]
      have hsub : (A ∪ B).card + 1 - (R0.card + 1) = (A ∪ B).card - R0.card := by omega
      rw [hsub, pow_succ]
      ring
    rw [hsecond, ih hAB']
    ring

lemma sum_subsetWeight_inter_eq {β : Type*} [DecidableEq β] (E A : Finset β) (hA : A ⊆ E)
    (p : ℝ) (k : ℕ) :
    ∑ R ∈ E.powerset.filter (fun R => (R ∩ A).card = k), subsetWeight E p R
      = binomWeight p A.card k := by
  have hE : A ∪ (E \ A) = E := by
    rw [Finset.union_comm, Finset.sdiff_union_of_subset hA]
  have hdisj : Disjoint A (E \ A) := Finset.disjoint_sdiff
  rw [← hE]
  unfold subsetWeight binomWeight
  exact sum_subsetWeight_inter_eq_aux A (E \ A) hdisj p k

lemma sum_subsetWeight_powerset {β : Type*} [DecidableEq β] (E : Finset β) (p : ℝ) :
    ∑ R ∈ E.powerset, subsetWeight E p R = 1 := by
  have hmaps : ∀ R ∈ E.powerset, (R ∩ E).card ∈ Finset.range (E.card + 1) := by
    intro R hR
    rw [Finset.mem_range]
    have hsub : R ∩ E ⊆ E := Finset.inter_subset_right
    have hle : (R ∩ E).card ≤ E.card := Finset.card_le_card hsub
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun R : Finset β => (R ∩ E).card) hmaps
    (f := fun R => subsetWeight E p R)]
  have hinner : ∀ k ∈ Finset.range (E.card + 1),
      ∑ R ∈ E.powerset.filter (fun R => (R ∩ E).card = k), subsetWeight E p R
        = binomWeight p E.card k := by
    intro k _
    exact sum_subsetWeight_inter_eq E E (Finset.Subset.refl E) p k
  rw [Finset.sum_congr rfl hinner]
  exact sum_binomWeight p E.card

lemma sum_bad_subsetWeight_eq {β : Type*} [DecidableEq β] (E A : Finset β) (hA : A ⊆ E)
    (p t : ℝ) :
    ∑ R ∈ E.powerset.filter (fun R => t < |((R ∩ A).card : ℝ) - p * ((A.card : ℝ))|),
        subsetWeight E p R
      = ∑ k ∈ (Finset.range (A.card + 1)).filter (fun k : ℕ => t < |(k : ℝ) - p * ((A.card : ℝ))|),
          binomWeight p A.card k := by
  have hmaps_all : ∀ R ∈ E.powerset, (R ∩ A).card ∈ Finset.range (A.card + 1) := by
    intro R _
    rw [Finset.mem_range]
    have hle : (R ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hmaps : ∀ R ∈ E.powerset.filter (fun R => t < |((R ∩ A).card : ℝ) - p * ((A.card : ℝ))|),
      (R ∩ A).card ∈ Finset.range (A.card + 1) :=
    fun R hR => hmaps_all R (Finset.mem_filter.mp hR).1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun R : Finset β => (R ∩ A).card) hmaps
    (f := fun R => subsetWeight E p R)]
  have hinner : ∀ k ∈ Finset.range (A.card + 1),
      ∑ R ∈ (E.powerset.filter (fun R => t < |((R ∩ A).card : ℝ) - p * ((A.card : ℝ))|)).filter
          (fun R => (R ∩ A).card = k),
        subsetWeight E p R
      = if t < |(k : ℝ) - p * ((A.card : ℝ))| then binomWeight p A.card k else 0 := by
    intro k _
    by_cases hk : t < |(k : ℝ) - p * ((A.card : ℝ))|
    · rw [if_pos hk]
      have hsetEq : (E.powerset.filter
            (fun R => t < |((R ∩ A).card : ℝ) - p * ((A.card : ℝ))|)).filter
            (fun R => (R ∩ A).card = k)
          = E.powerset.filter (fun R => (R ∩ A).card = k) := by
        ext R
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hR, _⟩, hRk⟩
          exact ⟨hR, hRk⟩
        · rintro ⟨hR, hRk⟩
          refine ⟨⟨hR, ?_⟩, hRk⟩
          rw [hRk]
          exact hk
      rw [hsetEq]
      exact sum_subsetWeight_inter_eq E A hA p k
    · rw [if_neg hk]
      have hempty : (E.powerset.filter
            (fun R => t < |((R ∩ A).card : ℝ) - p * ((A.card : ℝ))|)).filter
            (fun R => (R ∩ A).card = k) = ∅ := by
        rw [Finset.eq_empty_iff_forall_not_mem]
        intro R hR
        rw [Finset.mem_filter, Finset.mem_filter] at hR
        exact hk (hR.2 ▸ hR.1.2)
      rw [hempty, Finset.sum_empty]
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_filter]

lemma sum_biUnion_le {ι α : Type*} [DecidableEq ι] [DecidableEq α] {f : α → ℝ}
    {s : Finset ι} {t : ι → Finset α}
    (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _; simp
  · intro a s ha ih hf
    rw [Finset.biUnion_insert]
    have hf1 : ∀ x ∈ t a ∪ s.biUnion t, 0 ≤ f x := by
      intro x hx
      apply hf
      rw [Finset.mem_biUnion]
      rw [Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact ⟨a, Finset.mem_insert_self a s, hx⟩
      · rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
        exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩
    calc ∑ x ∈ t a ∪ s.biUnion t, f x
        ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := sum_union_le hf1
      _ ≤ ∑ x ∈ t a, f x + ∑ i ∈ s, ∑ x ∈ t i, f x := by
          have hih := ih (fun x hx => hf x (by
            rw [Finset.mem_biUnion] at hx ⊢
            rcases hx with ⟨i, hi, hxi⟩
            exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩))
          linarith
      _ = ∑ i ∈ insert a s, ∑ x ∈ t i, f x := by
          rw [Finset.sum_insert ha]

lemma sum_image_le' {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β} {s : Finset α} {g : β → ℝ}
    (h : ∀ a ∈ s, 0 ≤ g (f a)) :
    ∑ b ∈ s.image f, g b ≤ ∑ a ∈ s, g (f a) := by
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _; simp
  · intro a s ha ih h
    by_cases hmem : f a ∈ s.image f
    · have himg : (insert a s).image f = s.image f := by
        rw [Finset.image_insert]
        exact Finset.insert_eq_of_mem hmem
      rw [himg, Finset.sum_insert ha]
      have hih := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
      have hga : 0 ≤ g (f a) := h a (Finset.mem_insert_self a s)
      linarith
    · rw [Finset.image_insert, Finset.sum_insert hmem, Finset.sum_insert ha]
      have hih := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
      linarith

/-- The finite union-bound statement used to produce the random reservoir. -/
def GoodSubsetStatement : Prop :=
  ∀ {β : Type*} [DecidableEq β] (E : Finset β) (p : ℝ), 0 < p → p < 1 →
    ∀ (I : Finset (Finset β × ℝ)),
      (∀ i ∈ I, i.1 ⊆ E ∧ 0 ≤ i.2) →
      (∑ i ∈ I, 2 * Real.exp (- i.2 ^ 2 / (4 * (p * ((i.1).card : ℝ) + i.2)))) < 1 →
      ∃ R ∈ E.powerset, ∀ i ∈ I,
        |(((R ∩ i.1).card : ℝ) - p * ((i.1).card : ℝ))| ≤ i.2

theorem goodSubset : GoodSubsetStatement := by
  intro β _ E p hp0 hp1 I hI hsum
  classical
  let bad : Finset β × ℝ → Finset (Finset β) := fun i =>
    E.powerset.filter (fun R => i.2 < |((R ∩ i.1).card : ℝ) - p * ((i.1).card : ℝ)|)
  have hU_sub : I.biUnion bad ⊆ E.powerset := by
    intro R hR
    rcases Finset.mem_biUnion.mp hR with ⟨i, hi, hRi⟩
    exact (Finset.mem_filter.mp hRi).1
  have hU_le : ∑ R ∈ I.biUnion bad, subsetWeight E p R
      ≤ ∑ i ∈ I, ∑ R ∈ bad i, subsetWeight E p R :=
    sum_biUnion_le (fun R _ => subsetWeight_nonneg hp0.le hp1.le R)
  have hbad_bound : ∀ i ∈ I, ∑ R ∈ bad i, subsetWeight E p R
      ≤ 2 * Real.exp (- i.2 ^ 2 / (4 * (p * ((i.1).card : ℝ) + i.2))) := by
    intro i hi
    have hsub : i.1 ⊆ E := (hI i hi).1
    have ht : 0 ≤ i.2 := (hI i hi).2
    have heq := sum_bad_subsetWeight_eq E i.1 hsub p i.2
    have hbad_eq : bad i = E.powerset.filter
        (fun R => i.2 < |((R ∩ i.1).card : ℝ) - p * ((i.1).card : ℝ)|) := rfl
    rw [hbad_eq, heq]
    exact binom_two_sided p hp0 hp1 (i.1).card i.2 ht
  have hW_lt : ∑ R ∈ I.biUnion bad, subsetWeight E p R < 1 := by
    calc ∑ R ∈ I.biUnion bad, subsetWeight E p R
        ≤ ∑ i ∈ I, ∑ R ∈ bad i, subsetWeight E p R := hU_le
      _ ≤ ∑ i ∈ I, 2 * Real.exp (- i.2 ^ 2 / (4 * (p * ((i.1).card : ℝ) + i.2))) :=
          Finset.sum_le_sum hbad_bound
      _ < 1 := hsum
  have hW_total : ∑ R ∈ E.powerset, subsetWeight E p R = 1 :=
    sum_subsetWeight_powerset E p
  by_contra hno
  push_neg at hno
  have hU_eq : I.biUnion bad = E.powerset := by
    apply Finset.Subset.antisymm hU_sub
    intro R hR
    rcases hno R hR with ⟨i, hi, hRi⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hR, hRi⟩⟩
  rw [hU_eq, hW_total] at hW_lt
  exact lt_irrefl 1 hW_lt
