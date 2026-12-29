import Mathlib

/-!
# Finite Product Bernoulli Probability Space and Concentration Inequalities

Provides an elementary finite-sum product Bernoulli space on `Fin m → Bool` with
per-coordinate probabilities `p : Fin m → ℝ`, together with:
* linearity and monotonicity of expectation (`prodExp`),
* product formula for independent coordinates (`prodExp_prod_coord`, `prodProb_cylinder`),
* Bernoulli-weighted McDiarmid / Azuma-Bernstein bounded-differences inequality
  (`prodProb_upper_tail`, `prodProb_lower_tail`, `prodProb_two_sided`), which
  simultaneously yields both McDiarmid concentration and Chernoff bounds,
* finite union bound (`exists_good_of_sum_prodProb_lt_one`).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc

open scoped BigOperators

/-- Product Bernoulli weight of outcome `x : Fin m → Bool`. -/
noncomputable def prodWeight {m : ℕ} (p : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
  ∏ k : Fin m, if x k then p k else 1 - p k

/-- Expectation of `f` under independent Bernoulli(`p k`) coordinates. -/
noncomputable def prodExp {m : ℕ} (p : Fin m → ℝ) (f : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ x : Fin m → Bool, prodWeight p x * f x

/-- Probability of a decidable event `P` under independent Bernoulli(`p k`) coordinates. -/
noncomputable def prodProb {m : ℕ} (p : Fin m → ℝ) (P : (Fin m → Bool) → Prop)
    [DecidablePred P] : ℝ :=
  ∑ x ∈ Finset.univ.filter P, prodWeight p x

lemma prodWeight_nonneg {m : ℕ} {p : Fin m → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (x : Fin m → Bool) :
    0 ≤ prodWeight p x := by
  unfold prodWeight
  apply Finset.prod_nonneg
  intro k _
  cases h : x k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    linarith [hp1 k]
  · simp only [↓reduceIte]
    exact hp0 k

/-- Split a sum over `Fin (m + 1) → Bool` into the head bit `b : Bool` and tail `y : Fin m → Bool`. -/
lemma sum_fin_succ_bool {m : ℕ} {α : Type*} [AddCommMonoid α]
    (F : (Fin (m + 1) → Bool) → α) :
    (∑ x : Fin (m + 1) → Bool, F x) =
      (∑ y : Fin m → Bool, F (Fin.cons true y)) +
      (∑ y : Fin m → Bool, F (Fin.cons false y)) := by
  let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun q => Fin.cons q.1 q.2
      invFun := fun x => (x 0, fun k => x k.succ)
      left_inv := fun ⟨b, y⟩ => by
        ext <;> simp
      right_inv := fun x => by
        ext k
        refine Fin.cases ?_ ?_ k <;> simp }
  rw [← Equiv.sum_comp e F]
  rw [Fintype.sum_prod_type]
  simp [e, Fintype.sum_bool]

lemma prodWeight_cons {m : ℕ} (p : Fin (m + 1) → ℝ) (b : Bool) (y : Fin m → Bool) :
    prodWeight p (Fin.cons b y) =
      (if b then p 0 else 1 - p 0) * prodWeight (fun k => p k.succ) y := by
  unfold prodWeight
  rw [Fin.prod_univ_succ]
  simp

lemma prodExp_succ {m : ℕ} (p : Fin (m + 1) → ℝ) (f : (Fin (m + 1) → Bool) → ℝ) :
    prodExp p f =
      p 0 * prodExp (fun k => p k.succ) (fun y => f (Fin.cons true y)) +
      (1 - p 0) * prodExp (fun k => p k.succ) (fun y => f (Fin.cons false y)) := by
  unfold prodExp
  rw [sum_fin_succ_bool]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [prodWeight_cons]
    simp [mul_assoc]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [prodWeight_cons]
    simp [mul_assoc]

lemma sum_prodWeight {m : ℕ} (p : Fin m → ℝ) :
    (∑ x : Fin m → Bool, prodWeight p x) = 1 := by
  induction m with
  | zero =>
    have h1 : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp [funext_iff]
    simp [prodWeight, h1]
  | succ m ih =>
    have h := prodExp_succ p (fun _ => (1 : ℝ))
    simp only [prodExp, mul_one] at h
    rw [h, ih (fun k => p k.succ)]
    ring

lemma prodExp_const {m : ℕ} (p : Fin m → ℝ) (c : ℝ) :
    prodExp p (fun _ => c) = c := by
  unfold prodExp
  rw [← Finset.sum_mul, sum_prodWeight, one_mul]

lemma prodExp_add {m : ℕ} (p : Fin m → ℝ) (f g : (Fin m → Bool) → ℝ) :
    prodExp p (fun x => f x + g x) = prodExp p f + prodExp p g := by
  unfold prodExp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma prodExp_sub {m : ℕ} (p : Fin m → ℝ) (f g : (Fin m → Bool) → ℝ) :
    prodExp p (fun x => f x - g x) = prodExp p f - prodExp p g := by
  unfold prodExp
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma prodExp_mul_left {m : ℕ} (p : Fin m → ℝ) (c : ℝ) (f : (Fin m → Bool) → ℝ) :
    prodExp p (fun x => c * f x) = c * prodExp p f := by
  unfold prodExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma prodExp_sum {m : ℕ} {ι : Type*} (p : Fin m → ℝ) (s : Finset ι)
    (f : ι → (Fin m → Bool) → ℝ) :
    prodExp p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, prodExp p (f i) := by
  unfold prodExp
  calc ∑ x : Fin m → Bool, prodWeight p x * ∑ i ∈ s, f i x
      = ∑ x : Fin m → Bool, ∑ i ∈ s, prodWeight p x * f i x := by
          refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
    _ = ∑ i ∈ s, ∑ x : Fin m → Bool, prodWeight p x * f i x := Finset.sum_comm

lemma prodExp_mono {m : ℕ} {p : Fin m → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    {f g : (Fin m → Bool) → ℝ} (hfg : ∀ x, f x ≤ g x) :
    prodExp p f ≤ prodExp p g := by
  unfold prodExp
  refine Finset.sum_le_sum fun x _ => ?_
  exact mul_le_mul_of_nonneg_left (hfg x) (prodWeight_nonneg hp0 hp1 x)

lemma abs_prodExp_le {m : ℕ} {p : Fin m → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    {f : (Fin m → Bool) → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    |prodExp p f| ≤ B := by
  unfold prodExp
  calc |∑ x : Fin m → Bool, prodWeight p x * f x|
      ≤ ∑ x : Fin m → Bool, |prodWeight p x * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Fin m → Bool, prodWeight p x * |f x| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (prodWeight_nonneg hp0 hp1 x)]
    _ ≤ ∑ x : Fin m → Bool, prodWeight p x * B := by
        refine Finset.sum_le_sum fun x _ => ?_
        exact mul_le_mul_of_nonneg_left (hB x) (prodWeight_nonneg hp0 hp1 x)
    _ = B := by rw [← Finset.sum_mul, sum_prodWeight, one_mul]

lemma prodProb_eq_prodExp_ite {m : ℕ} (p : Fin m → ℝ) (P : (Fin m → Bool) → Prop)
    [DecidablePred P] :
    prodProb p P = prodExp p (fun x => if P x then (1 : ℝ) else 0) := by
  unfold prodProb prodExp
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => by
    by_cases hx : P x <;> simp [hx]

lemma prodProb_nonneg {m : ℕ} {p : Fin m → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    0 ≤ prodProb p P := by
  unfold prodProb
  exact Finset.sum_nonneg fun x _ => prodWeight_nonneg hp0 hp1 x

lemma prodProb_mono {m : ℕ} {p : Fin m → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    {P Q : (Fin m → Bool) → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x, P x → Q x) :
    prodProb p P ≤ prodProb p Q := by
  unfold prodProb
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => prodWeight_nonneg hp0 hp1 x)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hPQ x hx

lemma prodProb_or_le {m : ℕ} {p : Fin m → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (P Q : (Fin m → Bool) → Prop) [DecidablePred P] [DecidablePred Q] :
    prodProb p (fun x => P x ∨ Q x) ≤ prodProb p P + prodProb p Q := by
  rw [prodProb_eq_prodExp_ite, prodProb_eq_prodExp_ite, prodProb_eq_prodExp_ite, ← prodExp_add]
  refine prodExp_mono hp0 hp1 fun x => ?_
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ]

lemma prodProb_exists_le {m : ℕ} {ι : Type*} {p : Fin m → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (s : Finset ι) (P : ι → (Fin m → Bool) → Prop) [∀ i, DecidablePred (P i)] :
    prodProb p (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, prodProb p (P i) := by
  rw [prodProb_eq_prodExp_ite]
  simp_rw [prodProb_eq_prodExp_ite]
  rw [← prodExp_sum]
  refine prodExp_mono hp0 hp1 fun x => ?_
  by_cases h : ∃ i ∈ s, P i x
  · rw [if_pos h]
    rcases h with ⟨i0, hi0, hPi0⟩
    have hle : (if P i0 x then (1 : ℝ) else 0) ≤ ∑ i ∈ s, (if P i x then (1 : ℝ) else 0) :=
      Finset.single_le_sum (f := fun i => if P i x then (1 : ℝ) else 0)
        (fun i _ => by dsimp only; split_ifs <;> norm_num) hi0
    simpa [hPi0] using hle
  · rw [if_neg h]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

/-- Finite union bound: if total bad probability is `< 1`, some outcome avoids all bad events. -/
lemma exists_good_of_sum_prodProb_lt_one {m : ℕ} {ι : Type*} {p : Fin m → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (s : Finset ι) (Bad : ι → (Fin m → Bool) → Prop) [∀ i, DecidablePred (Bad i)]
    (hlt : ∑ i ∈ s, prodProb p (Bad i) < 1) :
    ∃ x : Fin m → Bool, ∀ i ∈ s, ¬ Bad i x := by
  by_contra hall
  push_neg at hall
  have h1 : prodProb p (fun x => ∃ i ∈ s, Bad i x) = 1 := by
    unfold prodProb
    have hfilt : Finset.univ.filter (fun x => ∃ i ∈ s, Bad i x) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hall x
    rw [hfilt, sum_prodWeight]
  have hle := prodProb_exists_le hp0 hp1 s Bad
  linarith

/-- Product formula for independent coordinates. -/
lemma prodExp_prod_coord {m : ℕ} (p : Fin m → ℝ) (g : Fin m → Bool → ℝ) :
    prodExp p (fun x => ∏ k : Fin m, g k (x k)) =
      ∏ k : Fin m, (p k * g k true + (1 - p k) * g k false) := by
  induction m with
  | zero =>
    simp [prodExp_const]
  | succ m ih =>
    rw [prodExp_succ, Fin.prod_univ_succ]
    have htrue :
        prodExp (fun k => p k.succ)
            (fun y => ∏ k : Fin (m + 1), g k ((Fin.cons true y : Fin (m + 1) → Bool) k)) =
          g 0 true * ∏ k : Fin m, (p k.succ * g k.succ true + (1 - p k.succ) * g k.succ false) := by
      have hfun : (fun y : Fin m → Bool =>
            ∏ k : Fin (m + 1), g k ((Fin.cons true y : Fin (m + 1) → Bool) k)) =
          fun y => g 0 true * ∏ k : Fin m, g k.succ (y k) := by
        ext y
        rw [Fin.prod_univ_succ]
        simp
      rw [hfun, prodExp_mul_left, ih (fun k => p k.succ) (fun k => g k.succ)]
    have hfalse :
        prodExp (fun k => p k.succ)
            (fun y => ∏ k : Fin (m + 1), g k ((Fin.cons false y : Fin (m + 1) → Bool) k)) =
          g 0 false * ∏ k : Fin m, (p k.succ * g k.succ true + (1 - p k.succ) * g k.succ false) := by
      have hfun : (fun y : Fin m → Bool =>
            ∏ k : Fin (m + 1), g k ((Fin.cons false y : Fin (m + 1) → Bool) k)) =
          fun y => g 0 false * ∏ k : Fin m, g k.succ (y k) := by
        ext y
        rw [Fin.prod_univ_succ]
        simp
      rw [hfun, prodExp_mul_left, ih (fun k => p k.succ) (fun k => g k.succ)]
    rw [htrue, hfalse]
    ring

/-- Exact probability of a cylinder event fixing disjoint sets `A` (to `true`) and `B` (to `false`). -/
lemma prodProb_cylinder {m : ℕ} (p : Fin m → ℝ) (A B : Finset (Fin m)) (hAB : Disjoint A B) :
    prodProb p (fun x => (∀ k ∈ A, x k = true) ∧ (∀ k ∈ B, x k = false)) =
      (∏ k ∈ A, p k) * (∏ k ∈ B, (1 - p k)) := by
  let g : Fin m → Bool → ℝ := fun k b =>
    if k ∈ A then (if b then 1 else 0)
    else if k ∈ B then (if b then 0 else 1)
    else 1
  have hind : (fun x : Fin m → Bool =>
      if (∀ k ∈ A, x k = true) ∧ (∀ k ∈ B, x k = false) then (1 : ℝ) else 0) =
      fun x => ∏ k : Fin m, g k (x k) := by
    ext x
    by_cases h : (∀ k ∈ A, x k = true) ∧ (∀ k ∈ B, x k = false)
    · rw [if_pos h]
      symm
      apply Finset.prod_eq_one
      intro k _
      by_cases hkA : k ∈ A
      · simp [g, hkA, h.1 k hkA]
      · by_cases hkB : k ∈ B
        · simp [g, hkA, hkB, h.2 k hkB]
        · simp [g, hkA, hkB]
    · rw [if_neg h]
      symm
      apply Finset.prod_eq_zero_iff.mpr
      by_cases hA : ∀ k ∈ A, x k = true
      · have hB : ¬ ∀ k ∈ B, x k = false := fun hB => h ⟨hA, hB⟩
        push_neg at hB
        rcases hB with ⟨k, hkB, hxk⟩
        have hkA : k ∉ A := Finset.disjoint_right.mp hAB hkB
        refine ⟨k, Finset.mem_univ k, ?_⟩
        have hxt : x k = true := by cases h' : x k <;> simp_all
        simp [g, hkA, hkB, hxt]
      · push_neg at hA
        rcases hA with ⟨k, hkA, hxk⟩
        refine ⟨k, Finset.mem_univ k, ?_⟩
        have hxf : x k = false := by cases h' : x k <;> simp_all
        simp [g, hkA, hxf]
  rw [prodProb_eq_prodExp_ite, hind, prodExp_prod_coord]
  have hdisj : Disjoint (A ∪ B) (Finset.univ \ (A ∪ B)) := Finset.disjoint_sdiff
  have huniv : (Finset.univ : Finset (Fin m)) = (A ∪ B) ∪ (Finset.univ \ (A ∪ B)) :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
  conv_lhs => rw [huniv]
  rw [Finset.prod_union hdisj, Finset.prod_union hAB]
  have h1 : ∏ k ∈ A, (p k * g k true + (1 - p k) * g k false) = ∏ k ∈ A, p k := by
    refine Finset.prod_congr rfl fun k hk => ?_
    simp [g, hk]
  have h2 : ∏ k ∈ B, (p k * g k true + (1 - p k) * g k false) = ∏ k ∈ B, (1 - p k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkA : k ∉ A := Finset.disjoint_right.mp hAB hk
    simp [g, hkA, hk]
  have h3 : ∏ k ∈ Finset.univ \ (A ∪ B), (p k * g k true + (1 - p k) * g k false) = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    have hnot : k ∉ A ∪ B := (Finset.mem_sdiff.mp hk).2
    have hkA : k ∉ A := fun h => hnot (Finset.mem_union_left B h)
    have hkB : k ∉ B := fun h => hnot (Finset.mem_union_right A h)
    simp [g, hkA, hkB]
  rw [h1, h2, h3, mul_one]

/-- One-step MGF bound for a centered Bernoulli(`p`) increment of size `Δ` with `|λ Δ| ≤ 1`. -/
lemma bernoulli_mgf_step {p Δ c lam : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    (hΔ : |Δ| ≤ c) (hlamc : |lam| * c ≤ 1) :
    p * Real.exp (lam * (1 - p) * Δ) + (1 - p) * Real.exp (-lam * p * Δ) ≤
      Real.exp (p * c ^ 2 * lam ^ 2) := by
  set u : ℝ := lam * Δ with hu
  have hu_abs : |u| ≤ 1 := by
    rw [hu, abs_mul]
    calc |lam| * |Δ| ≤ |lam| * c := mul_le_mul_of_nonneg_left hΔ (abs_nonneg lam)
      _ ≤ 1 := hlamc
  have hfactor :
      p * Real.exp (lam * (1 - p) * Δ) + (1 - p) * Real.exp (-lam * p * Δ) =
        Real.exp (-p * u) * (1 + p * (Real.exp u - 1)) := by
    have h1 : lam * (1 - p) * Δ = -p * u + u := by rw [hu]; ring
    have h2 : -lam * p * Δ = -p * u := by rw [hu]; ring
    rw [h1, h2, Real.exp_add]
    ring
  rw [hfactor]
  have hle1 : 1 + p * (Real.exp u - 1) ≤ Real.exp (p * (Real.exp u - 1)) := by
    have := Real.add_one_le_exp (p * (Real.exp u - 1))
    linarith
  have hle2 : Real.exp (-p * u) * (1 + p * (Real.exp u - 1)) ≤
      Real.exp (p * (Real.exp u - 1 - u)) := by
    calc Real.exp (-p * u) * (1 + p * (Real.exp u - 1))
        ≤ Real.exp (-p * u) * Real.exp (p * (Real.exp u - 1)) :=
          mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
      _ = Real.exp (-p * u + p * (Real.exp u - 1)) := (Real.exp_add _ _).symm
      _ = Real.exp (p * (Real.exp u - 1 - u)) := by congr 1; ring
  have hquad : Real.exp u - 1 - u ≤ u ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le hu_abs
    linarith [le_abs_self (Real.exp u - 1 - u)]
  have hu2 : u ^ 2 ≤ c ^ 2 * lam ^ 2 := by
    have hΔ2 : Δ ^ 2 ≤ c ^ 2 := by
      have hc0 : 0 ≤ c := le_trans (abs_nonneg Δ) hΔ
      nlinarith [sq_abs Δ, abs_nonneg Δ]
    calc u ^ 2 = Δ ^ 2 * lam ^ 2 := by rw [hu]; ring
      _ ≤ c ^ 2 * lam ^ 2 := mul_le_mul_of_nonneg_right hΔ2 (sq_nonneg lam)
  calc Real.exp (-p * u) * (1 + p * (Real.exp u - 1))
      ≤ Real.exp (p * (Real.exp u - 1 - u)) := hle2
    _ ≤ Real.exp (p * (c ^ 2 * lam ^ 2)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (le_trans hquad hu2) hp0
    _ = Real.exp (p * c ^ 2 * lam ^ 2) := by congr 1; ring

/-- Exponential MGF bound for Bernoulli-weighted bounded-differences functions. -/
lemma prodExp_exp_le {m : ℕ} (p : Fin m → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (f : (Fin m → Bool) → ℝ) (c : Fin m → ℝ)
    (hlip : ∀ (x : Fin m → Bool) (k : Fin m),
      |f (Function.update x k true) - f (Function.update x k false)| ≤ c k)
    (lam : ℝ) (hlam : ∀ k, |lam| * c k ≤ 1) :
    prodExp p (fun x => Real.exp (lam * (f x - prodExp p f))) ≤
      Real.exp (lam ^ 2 * ∑ k : Fin m, p k * (c k) ^ 2) := by
  induction m with
  | zero =>
    have hf : ∀ x : Fin 0 → Bool, f x - prodExp p f = 0 := by
      intro x
      have hx : ∀ y : Fin 0 → Bool, f y = f x := fun y => by
        congr 1; ext k; exact Fin.elim0 k
      have hμ : prodExp p f = f x := by
        have : f = fun _ => f x := funext hx
        rw [this, prodExp_const]
      linarith
    simp [hf, prodExp_const]
  | succ m ih =>
    let p' : Fin m → ℝ := fun k => p k.succ
    let fT : (Fin m → Bool) → ℝ := fun y => f (Fin.cons true y)
    let fF : (Fin m → Bool) → ℝ := fun y => f (Fin.cons false y)
    let μT : ℝ := prodExp p' fT
    let μF : ℝ := prodExp p' fF
    let Δ : ℝ := μT - μF
    have hμ : prodExp p f = p 0 * μT + (1 - p 0) * μF := prodExp_succ p f
    have hΔ : |Δ| ≤ c 0 := by
      have hsub : Δ = prodExp p' (fun y => fT y - fF y) := (prodExp_sub p' fT fF).symm
      rw [hsub]
      refine abs_prodExp_le (fun k => hp0 k.succ) (fun k => hp1 k.succ) fun y => ?_
      have hT : (Fin.cons true y : Fin (m + 1) → Bool) =
          Function.update (Fin.cons false y : Fin (m + 1) → Bool) 0 true := by
        ext k; refine Fin.cases ?_ ?_ k
        · simp
        · intro i; simp [Function.update_of_ne (Fin.succ_ne_zero i)]
      have hF : (Fin.cons false y : Fin (m + 1) → Bool) =
          Function.update (Fin.cons false y : Fin (m + 1) → Bool) 0 false := by
        ext k; refine Fin.cases ?_ ?_ k
        · simp
        · intro i; simp [Function.update_of_ne (Fin.succ_ne_zero i)]
      have h := hlip (Fin.cons false y) 0
      rwa [← hT, ← hF] at h
    have hlipT : ∀ (y : Fin m → Bool) (k : Fin m),
        |fT (Function.update y k true) - fT (Function.update y k false)| ≤ c k.succ := by
      intro y k
      have h1 : (Fin.cons true (Function.update y k true) : Fin (m + 1) → Bool) =
          Function.update (Fin.cons true y : Fin (m + 1) → Bool) k.succ true := by
        ext j; refine Fin.cases ?_ ?_ j
        · simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
        · intro j'; by_cases hj : j' = k
          · subst hj; simp
          · simp [Function.update_of_ne hj, Function.update_of_ne (Fin.succ_inj.ne.mpr hj)]
      have h2 : (Fin.cons true (Function.update y k false) : Fin (m + 1) → Bool) =
          Function.update (Fin.cons true y : Fin (m + 1) → Bool) k.succ false := by
        ext j; refine Fin.cases ?_ ?_ j
        · simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
        · intro j'; by_cases hj : j' = k
          · subst hj; simp
          · simp [Function.update_of_ne hj, Function.update_of_ne (Fin.succ_inj.ne.mpr hj)]
      simpa only [fT, h1, h2] using hlip (Fin.cons true y) k.succ
    have hlipF : ∀ (y : Fin m → Bool) (k : Fin m),
        |fF (Function.update y k true) - fF (Function.update y k false)| ≤ c k.succ := by
      intro y k
      have h1 : (Fin.cons false (Function.update y k true) : Fin (m + 1) → Bool) =
          Function.update (Fin.cons false y : Fin (m + 1) → Bool) k.succ true := by
        ext j; refine Fin.cases ?_ ?_ j
        · simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
        · intro j'; by_cases hj : j' = k
          · subst hj; simp
          · simp [Function.update_of_ne hj, Function.update_of_ne (Fin.succ_inj.ne.mpr hj)]
      have h2 : (Fin.cons false (Function.update y k false) : Fin (m + 1) → Bool) =
          Function.update (Fin.cons false y : Fin (m + 1) → Bool) k.succ false := by
        ext j; refine Fin.cases ?_ ?_ j
        · simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
        · intro j'; by_cases hj : j' = k
          · subst hj; simp
          · simp [Function.update_of_ne hj, Function.update_of_ne (Fin.succ_inj.ne.mpr hj)]
      simpa only [fF, h1, h2] using hlip (Fin.cons false y) k.succ
    have ihT := ih p' (fun k => hp0 k.succ) (fun k => hp1 k.succ) fT (fun k => c k.succ)
      hlipT (fun k => hlam k.succ)
    have ihF := ih p' (fun k => hp0 k.succ) (fun k => hp1 k.succ) fF (fun k => c k.succ)
      hlipF (fun k => hlam k.succ)
    set Vtail : ℝ := ∑ k : Fin m, p' k * (c k.succ) ^ 2
    rw [prodExp_succ]
    have htermT :
        prodExp p' (fun y => Real.exp (lam * (fT y - prodExp p f))) =
          Real.exp (lam * (1 - p 0) * Δ) *
            prodExp p' (fun y => Real.exp (lam * (fT y - μT))) := by
      rw [← prodExp_mul_left]
      congr 1; ext y
      rw [← Real.exp_add]
      congr 1
      rw [hμ]
      dsimp only [Δ]
      ring
    have htermF :
        prodExp p' (fun y => Real.exp (lam * (fF y - prodExp p f))) =
          Real.exp (-lam * p 0 * Δ) *
            prodExp p' (fun y => Real.exp (lam * (fF y - μF))) := by
      rw [← prodExp_mul_left]
      congr 1; ext y
      rw [← Real.exp_add]
      congr 1
      rw [hμ]
      dsimp only [Δ]
      ring
    rw [htermT, htermF]
    have hstep1 :
        p 0 * (Real.exp (lam * (1 - p 0) * Δ) *
            prodExp p' (fun y => Real.exp (lam * (fT y - μT)))) +
        (1 - p 0) * (Real.exp (-lam * p 0 * Δ) *
            prodExp p' (fun y => Real.exp (lam * (fF y - μF)))) ≤
        (p 0 * Real.exp (lam * (1 - p 0) * Δ) +
            (1 - p 0) * Real.exp (-lam * p 0 * Δ)) * Real.exp (lam ^ 2 * Vtail) := by
      have h1 : p 0 * (Real.exp (lam * (1 - p 0) * Δ) *
            prodExp p' (fun y => Real.exp (lam * (fT y - μT)))) ≤
          p 0 * (Real.exp (lam * (1 - p 0) * Δ) * Real.exp (lam ^ 2 * Vtail)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ihT (Real.exp_pos _).le) (hp0 0)
      have h2 : (1 - p 0) * (Real.exp (-lam * p 0 * Δ) *
            prodExp p' (fun y => Real.exp (lam * (fF y - μF)))) ≤
          (1 - p 0) * (Real.exp (-lam * p 0 * Δ) * Real.exp (lam ^ 2 * Vtail)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ihF (Real.exp_pos _).le) (by linarith [hp1 0])
      linarith
    have hstep2 := bernoulli_mgf_step (hp0 0) (hp1 0) hΔ (hlam 0)
    calc p 0 * (Real.exp (lam * (1 - p 0) * Δ) *
            prodExp p' (fun y => Real.exp (lam * (fT y - μT)))) +
        (1 - p 0) * (Real.exp (-lam * p 0 * Δ) *
            prodExp p' (fun y => Real.exp (lam * (fF y - μF))))
        ≤ (p 0 * Real.exp (lam * (1 - p 0) * Δ) +
            (1 - p 0) * Real.exp (-lam * p 0 * Δ)) * Real.exp (lam ^ 2 * Vtail) := hstep1
      _ ≤ Real.exp (p 0 * (c 0) ^ 2 * lam ^ 2) * Real.exp (lam ^ 2 * Vtail) :=
          mul_le_mul_of_nonneg_right hstep2 (Real.exp_pos _).le
      _ = Real.exp (lam ^ 2 * ∑ k : Fin (m + 1), p k * (c k) ^ 2) := by
          rw [← Real.exp_add, Fin.sum_univ_succ]
          congr 1
          dsimp only [Vtail, p']
          ring

/-- Upper tail bound of Bernoulli-weighted McDiarmid's inequality. -/
theorem prodProb_upper_tail {m : ℕ} (p : Fin m → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (f : (Fin m → Bool) → ℝ) (c : Fin m → ℝ) (C : ℝ)
    (hC : ∀ k, c k ≤ C) (hCpos : 0 ≤ C)
    (hlip : ∀ (x : Fin m → Bool) (k : Fin m),
      |f (Function.update x k true) - f (Function.update x k false)| ≤ c k)
    (t : ℝ) (ht : 0 < t) :
    let V := ∑ k : Fin m, p k * (c k) ^ 2
    prodProb p (fun x => f x - prodExp p f > t) ≤
      Real.exp (-t ^ 2 / (4 * V + 2 * C * t)) := by
  intro V
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun k _ => mul_nonneg (hp0 k) (sq_nonneg (c k))
  by_cases hden0 : 2 * V + C * t = 0
  · -- Then V = 0 and C = 0, so f is constant!
    have hVzero : V = 0 := by nlinarith
    have hCzero : C = 0 := by nlinarith
    have hczero : ∀ k, c k = 0 := fun k => by
      have h0 : 0 ≤ c k := le_trans (abs_nonneg _) (hlip (fun _ => false) k)
      linarith [hC k]
    have hconst : ∀ x y : Fin m → Bool, f x = f y := by
      intro x y
      have hstep : ∀ s : Finset (Fin m), ∀ z : Fin m → Bool,
          f (fun k => if k ∈ s then x k else z k) = f z := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro z; simp
        | @insert a s ha ih =>
          intro z
          let z1 : Fin m → Bool := fun k => if k ∈ s then x k else z k
          have hupd : (fun k => if k ∈ insert a s then x k else z k) =
              Function.update z1 a (x a) := by
            ext k
            by_cases hk : k = a
            · subst hk; simp
            · simp [hk, z1]
          rw [hupd]
          have hdiff : |f (Function.update z1 a true) - f (Function.update z1 a false)| = 0 := by
            have := hlip z1 a
            rw [hczero a] at this
            exact le_antisymm this (abs_nonneg _)
          have heq : f (Function.update z1 a true) = f (Function.update z1 a false) :=
            sub_eq_zero.mp (abs_eq_zero.mp hdiff)
          have hsame : f (Function.update z1 a (x a)) = f z1 := by
            have hz1 : z1 = Function.update z1 a (z1 a) := (Function.update_eq_self a z1).symm
            conv_rhs => rw [hz1]
            cases hx : x a <;> cases hz : z1 a <;> simp [heq]
          rw [hsame, ih z]
      simpa using hstep Finset.univ y
    have hzero : ∀ x, f x - prodExp p f = 0 := by
      intro x
      have : f = fun _ => f x := funext (fun y => hconst y x)
      rw [this, prodExp_const, sub_self]
    have hprob0 : prodProb p (fun x => f x - prodExp p f > t) = 0 := by
      unfold prodProb
      have hfilt : Finset.univ.filter (fun x => f x - prodExp p f > t) = ∅ := by
        ext x; simp [hzero x, not_lt.mpr ht.le]
      rw [hfilt, Finset.sum_empty]
    rw [hprob0]
    exact (Real.exp_pos _).le
  · have hden : 0 < 2 * V + C * t := lt_of_le_of_ne (by nlinarith) (Ne.symm hden0)
    set lam : ℝ := t / (2 * V + C * t) with hlam_def
    have hlam0 : 0 < lam := div_pos ht hden
    have hlam_c : ∀ k, |lam| * c k ≤ 1 := by
      intro k
      rw [abs_of_pos hlam0]
      have hck : c k ≤ C := hC k
      have h1 : lam * c k ≤ lam * C := mul_le_mul_of_nonneg_left hck hlam0.le
      have h2 : lam * C ≤ 1 := by
        rw [hlam_def, div_mul_eq_mul_div, div_le_one hden]
        linarith
      exact le_trans h1 h2
    have hmarkov : Real.exp (lam * t) * prodProb p (fun x => f x - prodExp p f > t) ≤
        prodExp p (fun x => Real.exp (lam * (f x - prodExp p f))) := by
      rw [prodProb_eq_prodExp_ite, ← prodExp_mul_left]
      refine prodExp_mono hp0 hp1 fun x => ?_
      by_cases hx : f x - prodExp p f > t
      · rw [if_pos hx, mul_one]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le hlam0.le)
      · rw [if_neg hx, mul_zero]
        exact (Real.exp_pos _).le
    have hmgf := prodExp_exp_le p hp0 hp1 f c hlip lam hlam_c
    have hcomb : prodProb p (fun x => f x - prodExp p f > t) ≤
        Real.exp (lam ^ 2 * V - lam * t) := by
      have hdiv : Real.exp (lam ^ 2 * V - lam * t) =
          Real.exp (lam ^ 2 * V) / Real.exp (lam * t) := Real.exp_sub _ _
      rw [hdiv, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact le_trans hmarkov hmgf
    refine le_trans hcomb (Real.exp_le_exp.mpr ?_)
    have h4den : 0 < 4 * V + 2 * C * t := by linarith
    have halg : lam ^ 2 * V - lam * t = -t ^ 2 * (V + C * t) / (2 * V + C * t) ^ 2 := by
      rw [hlam_def]
      field_simp [hden.ne']
      ring
    rw [halg, div_le_div_iff₀ (sq_pos_of_pos hden) h4den]
    nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (mul_nonneg hCpos ht.le),
      mul_nonneg (sq_nonneg t) hV0]

/-- Lower tail bound of Bernoulli-weighted McDiarmid's inequality. -/
theorem prodProb_lower_tail {m : ℕ} (p : Fin m → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (f : (Fin m → Bool) → ℝ) (c : Fin m → ℝ) (C : ℝ)
    (hC : ∀ k, c k ≤ C) (hCpos : 0 ≤ C)
    (hlip : ∀ (x : Fin m → Bool) (k : Fin m),
      |f (Function.update x k true) - f (Function.update x k false)| ≤ c k)
    (t : ℝ) (ht : 0 < t) :
    let V := ∑ k : Fin m, p k * (c k) ^ 2
    prodProb p (fun x => prodExp p f - f x > t) ≤
      Real.exp (-t ^ 2 / (4 * V + 2 * C * t)) := by
  intro V
  have hlip_neg : ∀ (x : Fin m → Bool) (k : Fin m),
      |(-f (Function.update x k true)) - (-f (Function.update x k false))| ≤ c k := by
    intro x k
    rw [show -f (Function.update x k true) - -f (Function.update x k false) =
        -(f (Function.update x k true) - f (Function.update x k false)) by ring, abs_neg]
    exact hlip x k
  have hneg_exp : prodExp p (fun x => -f x) = -prodExp p f := by
    have h := prodExp_mul_left p (-1) f
    simpa using h
  have h := prodProb_upper_tail p hp0 hp1 (fun x => -f x) c C hC hCpos hlip_neg t ht
  simpa only [hneg_exp, neg_sub_neg] using h

/-- Two-sided tail bound of Bernoulli-weighted McDiarmid's inequality. -/
theorem prodProb_two_sided {m : ℕ} (p : Fin m → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (f : (Fin m → Bool) → ℝ) (c : Fin m → ℝ) (C : ℝ)
    (hC : ∀ k, c k ≤ C) (hCpos : 0 ≤ C)
    (hlip : ∀ (x : Fin m → Bool) (k : Fin m),
      |f (Function.update x k true) - f (Function.update x k false)| ≤ c k)
    (t : ℝ) (ht : 0 < t) :
    let V := ∑ k : Fin m, p k * (c k) ^ 2
    prodProb p (fun x => |f x - prodExp p f| > t) ≤
      2 * Real.exp (-t ^ 2 / (4 * V + 2 * C * t)) := by
  intro V
  have hsub : ∀ x, |f x - prodExp p f| > t →
      (f x - prodExp p f > t) ∨ (prodExp p f - f x > t) := by
    intro x hx
    rw [gt_iff_lt, lt_abs] at hx
    rcases hx with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  calc prodProb p (fun x => |f x - prodExp p f| > t)
      ≤ prodProb p (fun x => (f x - prodExp p f > t) ∨ (prodExp p f - f x > t)) :=
        prodProb_mono hp0 hp1 hsub
    _ ≤ prodProb p (fun x => f x - prodExp p f > t) +
        prodProb p (fun x => prodExp p f - f x > t) := prodProb_or_le hp0 hp1 _ _
    _ ≤ Real.exp (-t ^ 2 / (4 * V + 2 * C * t)) +
        Real.exp (-t ^ 2 / (4 * V + 2 * C * t)) :=
        add_le_add (prodProb_upper_tail p hp0 hp1 f c C hC hCpos hlip t ht)
          (prodProb_lower_tail p hp0 hp1 f c C hC hCpos hlip t ht)
    _ = 2 * Real.exp (-t ^ 2 / (4 * V + 2 * C * t)) := by ring

/-- Upper tail bound for a sum of independent Bernoulli indicators on `S : Finset (Fin m)`. -/
theorem prodProb_card_upper_tail {m : ℕ} (p : Fin m → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (S : Finset (Fin m)) (t : ℝ) (ht : 0 < t) :
    let μ := ∑ k ∈ S, p k
    prodProb p (fun x => ((S.filter (fun k => x k = true)).card : ℝ) - μ > t) ≤
      Real.exp (-t ^ 2 / (4 * μ + 2 * t)) := by
  intro μ
  let f : (Fin m → Bool) → ℝ := fun x => ((S.filter (fun k => x k = true)).card : ℝ)
  let c : Fin m → ℝ := fun k => if k ∈ S then 1 else 0
  have hμ : prodExp p f = μ := by
    have hf : f = fun x => ∑ k ∈ S, (if x k = true then (1 : ℝ) else 0) := by
      ext x
      simp [f, Finset.sum_boole]
    rw [hf, prodExp_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcyl := prodProb_cylinder p {k} ∅ (Finset.disjoint_empty_right _)
    simp only [Finset.mem_singleton, forall_eq, Finset.not_mem_empty, false_implies,
      implies_true, and_true, Finset.prod_singleton, Finset.prod_empty, mul_one] at hcyl
    rw [← prodProb_eq_prodExp_ite, hcyl]
  have hV : ∑ k : Fin m, p k * (c k) ^ 2 = μ := by
    have huniv : (Finset.univ : Finset (Fin m)) = S ∪ (Finset.univ \ S) :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ S)).symm
    calc ∑ k : Fin m, p k * (c k) ^ 2
        = ∑ k ∈ S, p k * (c k) ^ 2 + ∑ k ∈ Finset.univ \ S, p k * (c k) ^ 2 := by
          conv_lhs => rw [huniv]
          exact Finset.sum_union Finset.disjoint_sdiff
      _ = ∑ k ∈ S, p k * 1 ^ 2 + ∑ k ∈ Finset.univ \ S, p k * 0 ^ 2 := by
          congr 1
          · refine Finset.sum_congr rfl fun k hk => by simp [c, hk]
          · refine Finset.sum_congr rfl fun k hk => by
              have hns : k ∉ S := (Finset.mem_sdiff.mp hk).2
              simp [c, hns]
      _ = μ := by simp [μ]
  have hlip : ∀ (x : Fin m → Bool) (k : Fin m),
      |f (Function.update x k true) - f (Function.update x k false)| ≤ c k := by
    intro x k
    have hcard : ∀ b : Bool,
        f (Function.update x k b) =
          ∑ j ∈ S, (if Function.update x k b j = true then (1 : ℝ) else 0) := fun b => by
      simp [f, Finset.sum_boole]
    rw [hcard true, hcard false, ← Finset.sum_sub_distrib]
    by_cases hk : k ∈ S
    · have hsingle :
          ∑ j ∈ S, ((if Function.update x k true j = true then (1 : ℝ) else 0) -
              (if Function.update x k false j = true then (1 : ℝ) else 0)) = 1 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [Function.update_of_ne hjk]
        · intro h; exact absurd hk h
      rw [hsingle]
      simp [c, hk]
    · have hzero :
          ∑ j ∈ S, ((if Function.update x k true j = true then (1 : ℝ) else 0) -
              (if Function.update x k false j = true then (1 : ℝ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        simp [Function.update_of_ne hjk]
      rw [hzero]
      simp [c, hk]
  have h := prodProb_upper_tail p hp0 hp1 f c 1
    (fun k => by dsimp only [c]; split_ifs <;> norm_num) (by norm_num) hlip t ht
  simpa only [f, hμ, hV, mul_one] using h

/-- Conditioned coordinate probability vector fixing coordinates in `S` to match `x0`. -/
def pCond {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) (x0 : Fin m → Bool) : Fin m → ℝ :=
  fun k => if k ∈ S then (if x0 k then 1 else 0) else p k

lemma pCond_nonneg {m : ℕ} {p : Fin m → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (S : Finset (Fin m)) (x0 : Fin m → Bool) (k : Fin m) :
    0 ≤ pCond p S x0 k := by
  unfold pCond
  split_ifs
  · norm_num
  · norm_num
  · exact hp0 k

lemma pCond_le_one {m : ℕ} {p : Fin m → ℝ} (hp1 : ∀ k, p k ≤ 1)
    (S : Finset (Fin m)) (x0 : Fin m → Bool) (k : Fin m) :
    pCond p S x0 k ≤ 1 := by
  unfold pCond
  split_ifs
  · norm_num
  · norm_num
  · exact hp1 k

/-- Under `pCond p S x0`, any outcome `x` disagreeing with `x0` on `S` has weight `0`. -/
lemma prodWeight_pCond_eq_zero {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m))
    (x0 x : Fin m → Bool) (k : Fin m) (hkS : k ∈ S) (hne : x k ≠ x0 k) :
    prodWeight (pCond p S x0) x = 0 := by
  unfold prodWeight
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  unfold pCond
  rw [if_pos hkS]
  cases hx : x k <;> cases hx0 : x0 k <;> simp_all

/-- Replacing coordinates in `S` by `x0` leaves `prodExp (pCond p S x0)` unchanged. -/
lemma prodExp_pCond_congr {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) (x0 : Fin m → Bool)
    (f g : (Fin m → Bool) → ℝ)
    (hfg : ∀ x, (∀ k ∈ S, x k = x0 k) → f x = g x) :
    prodExp (pCond p S x0) f = prodExp (pCond p S x0) g := by
  unfold prodExp
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : ∀ k ∈ S, x k = x0 k
  · rw [hfg x h]
  · push_neg at h
    rcases h with ⟨k, hkS, hne⟩
    rw [prodWeight_pCond_eq_zero p S x0 x k hkS hne, zero_mul, zero_mul]

/-- Tower law for `pCond`: `E_p[E_{pCond S x0}[f]] = E_p[f]`. -/
lemma prodExp_pCond {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) (f : (Fin m → Bool) → ℝ) :
    prodExp p (fun x0 => prodExp (pCond p S x0) f) = prodExp p f := by
  induction m with
  | zero =>
    have h1 : ∀ x0 : Fin 0 → Bool, pCond p S x0 = p := fun x0 => by
      ext k; exact Fin.elim0 k
    simp [h1, prodExp_const]
  | succ m ih =>
    let p' : Fin m → ℝ := fun k => p k.succ
    let S' : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => k.succ ∈ S)
    have hpCond_tail : ∀ (b : Bool) (y0 : Fin m → Bool),
        (fun k : Fin m => pCond p S (Fin.cons b y0) k.succ) = pCond p' S' y0 := by
      intro b y0
      ext k
      simp [pCond, p', S']
    rw [prodExp_succ, prodExp_succ]
    by_cases h0 : (0 : Fin (m + 1)) ∈ S
    · have hT : ∀ y0 : Fin m → Bool,
          prodExp (pCond p S (Fin.cons true y0)) f =
            prodExp (pCond p' S' y0) (fun y => f (Fin.cons true y)) := by
        intro y0
        rw [prodExp_succ, hpCond_tail]
        simp [pCond, h0]
      have hF : ∀ y0 : Fin m → Bool,
          prodExp (pCond p S (Fin.cons false y0)) f =
            prodExp (pCond p' S' y0) (fun y => f (Fin.cons false y)) := by
        intro y0
        rw [prodExp_succ, hpCond_tail]
        simp [pCond, h0]
      simp_rw [hT, hF]
      rw [ih p' S' (fun y => f (Fin.cons true y)), ih p' S' (fun y => f (Fin.cons false y))]
    · have hB : ∀ (b : Bool) (y0 : Fin m → Bool),
          prodExp (pCond p S (Fin.cons b y0)) f =
            p 0 * prodExp (pCond p' S' y0) (fun y => f (Fin.cons true y)) +
            (1 - p 0) * prodExp (pCond p' S' y0) (fun y => f (Fin.cons false y)) := by
        intro b y0
        rw [prodExp_succ, hpCond_tail]
        simp [pCond, h0]
      simp_rw [hB]
      rw [prodExp_add, prodExp_mul_left, prodExp_mul_left,
        ih p' S' (fun y => f (Fin.cons true y)), ih p' S' (fun y => f (Fin.cons false y))]
      ring

/-- Two-stage conditioning probability bound on `Fin m → Bool`. -/
theorem prodProb_cond_le {m : ℕ} {p : Fin m → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (S : Finset (Fin m))
    (Good1 Bad : (Fin m → Bool) → Prop) [DecidablePred Good1] [DecidablePred Bad]
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hcond : ∀ x0, Good1 x0 → prodProb (pCond p S x0) Bad ≤ δ) :
    prodProb p Bad ≤ prodProb p (fun x => ¬ Good1 x) + δ := by
  have h1 : prodProb p Bad = prodExp p (fun x0 => prodProb (pCond p S x0) Bad) := by
    rw [prodProb_eq_prodExp_ite, ← prodExp_pCond p S]
    congr 1; ext x0
    exact (prodProb_eq_prodExp_ite _ _).symm
  rw [h1, prodProb_eq_prodExp_ite, ← prodExp_const p δ, ← prodExp_add]
  refine prodExp_mono hp0 hp1 fun x0 => ?_
  by_cases hg : Good1 x0
  · simp only [hg, not_true_eq_false, ↓reduceIte, zero_add]
    exact hcond x0 hg
  · simp only [hg, not_false_eq_true, ↓reduceIte]
    have hle1 : prodProb (pCond p S x0) Bad ≤ 1 := by
      calc prodProb (pCond p S x0) Bad
          = prodExp (pCond p S x0) (fun x => if Bad x then (1 : ℝ) else 0) :=
            prodProb_eq_prodExp_ite _ _
        _ ≤ prodExp (pCond p S x0) (fun _ => (1 : ℝ)) :=
            prodExp_mono (pCond_nonneg hp0 S x0) (pCond_le_one hp1 S x0)
              (fun x => by split_ifs <;> norm_num)
        _ = 1 := prodExp_const _ 1
    linarith

end ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc
