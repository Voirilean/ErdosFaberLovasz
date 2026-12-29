import ErdosFaberLovasz.Specs.Kahn46VuColoringAux

/-!
# Vu colouring: Lovász-local-lemma finishing blow

We prove `FinishStateTheorem` using independent positive-mass vertex choices and
the finite asymmetric Lovász Local Lemma with weights `x_e = 2 * P(A_e)`.
-/

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46VuFinish

open Finset
open ErdosFaberLovasz.Specs.Kahn46VuAux.Vu
open ErdosFaberLovasz.Specs.Kahn46VuColoringAux

section ElementaryBounds

/-- Weierstrass product lower bound: for `u i ∈ [0, 1]`, `1 - ∑ u i ≤ ∏ (1 - u i)`. -/
private lemma one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → ℝ) (hu0 : ∀ i ∈ s, 0 ≤ u i) (hu1 : ∀ i ∈ s, u i ≤ 1) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ u a := hu0 a (Finset.mem_insert_self a s)
    have ha1 : u a ≤ 1 := hu1 a (Finset.mem_insert_self a s)
    have hs_ih : 1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i) :=
      ih (fun i hi => hu0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hu1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, u i :=
      Finset.sum_nonneg (fun i hi => hu0 i (Finset.mem_insert_of_mem hi))
    have h1 : (1 - u a) * (1 - ∑ i ∈ s, u i) ≤ (1 - u a) * ∏ i ∈ s, (1 - u i) :=
      mul_le_mul_of_nonneg_left hs_ih (by linarith)
    nlinarith

end ElementaryBounds

section FiniteProductLaw

/-- Product probability weight of an assignment `f : V → C`. -/
private def prodMass {V C : Type*} [Fintype V] (q : V → C → ℝ) (f : V → C) : ℝ :=
  ∏ v : V, q v (f v)

/-- Probability of an event `E` under the product distribution `q`. -/
private noncomputable def prodProb {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    (q : V → C → ℝ) (E : (V → C) → Prop) : ℝ := by
  classical
  exact ∑ f : V → C, if E f then prodMass q f else 0

private lemma prodMass_nonneg {V C : Type*} [Fintype V] {q : V → C → ℝ}
    (hq0 : ∀ v c, 0 ≤ q v c) (f : V → C) : 0 ≤ prodMass q f :=
  Finset.prod_nonneg (fun v _ => hq0 v (f v))

private lemma sum_prodMass_eq_one {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    {q : V → C → ℝ} (hq1 : ∀ v, ∑ c : C, q v c = 1) :
    ∑ f : V → C, prodMass q f = 1 := by
  unfold prodMass
  rw [← Fintype.prod_sum]
  simp [hq1]

private lemma prodProb_congr {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    (q : V → C → ℝ) {E₁ E₂ : (V → C) → Prop} (h : ∀ f, E₁ f ↔ E₂ f) :
    prodProb q E₁ = prodProb q E₂ := by
  classical
  unfold prodProb
  refine Finset.sum_congr rfl (fun f _ => ?_)
  by_cases h1 : E₁ f
  · simp [h1, (h f).mp h1]
  · simp [h1, mt (h f).mpr h1]

private lemma prodProb_nonneg {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    {q : V → C → ℝ} (hq0 : ∀ v c, 0 ≤ q v c) (E : (V → C) → Prop) :
    0 ≤ prodProb q E := by
  classical
  unfold prodProb
  refine Finset.sum_nonneg (fun f _ => ?_)
  split_ifs
  · exact prodMass_nonneg hq0 f
  · exact le_refl 0

private lemma prodProb_mono {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    {q : V → C → ℝ} (hq0 : ∀ v c, 0 ≤ q v c) {E₁ E₂ : (V → C) → Prop}
    (h : ∀ f, E₁ f → E₂ f) :
    prodProb q E₁ ≤ prodProb q E₂ := by
  classical
  unfold prodProb
  refine Finset.sum_le_sum (fun f _ => ?_)
  by_cases h1 : E₁ f
  · simp [h1, h f h1]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact prodMass_nonneg hq0 f
    · exact le_refl 0

private lemma prodProb_true {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    {q : V → C → ℝ} (hq1 : ∀ v, ∑ c : C, q v c = 1) :
    prodProb q (fun _ => True) = 1 := by
  classical
  unfold prodProb
  simp [sum_prodMass_eq_one hq1]

private lemma prodProb_and_not {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    (q : V → C → ℝ) (A B : (V → C) → Prop) :
    prodProb q (fun f => ¬ A f ∧ B f) =
      prodProb q B - prodProb q (fun f => A f ∧ B f) := by
  classical
  unfold prodProb
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  by_cases hA : A f <;> by_cases hB : B f <;> simp [hA, hB]

/-- Equivalence splitting `V → C` along a subset `S : Finset V`. -/
private def piSplitEquiv {V C : Type*} [DecidableEq V] (S : Finset V) :
    (V → C) ≃ (({v : V // v ∈ S} → C) × ({v : V // v ∉ S} → C)) where
  toFun f := (fun v => f v.1, fun v => f v.1)
  invFun p v := if hv : v ∈ S then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩
  left_inv f := by
    ext v
    by_cases hv : v ∈ S <;> simp [hv]
  right_inv p := by
    ext v
    · simp [v.2]
    · simp [v.2]

private lemma prodMass_split {V C : Type*} [Fintype V] [DecidableEq V]
    (q : V → C → ℝ) (S : Finset V) (f : V → C) :
    prodMass q f =
      (∏ v : {v : V // v ∈ S}, q v.1 (f v.1)) *
      (∏ v : {v : V // v ∉ S}, q v.1 (f v.1)) := by
  unfold prodMass
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : V => v ∈ S)]
  congr 1
  · have h1 : Finset.univ.filter (fun v : V => v ∈ S) = S := by ext v; simp
    rw [h1]
    exact Finset.prod_subtype S (fun _ => Iff.rfl) (fun v => q v (f v))
  · have h2 : Finset.univ.filter (fun v : V => v ∉ S) = Sᶜ := by ext v; simp
    rw [h2]
    exact Finset.prod_subtype Sᶜ (fun v => by simp) (fun v => q v (f v))

/-- Events depending on disjoint coordinate sets are independent under `prodProb`. -/
private lemma prodProb_indep_of_disjoint_support {V C : Type*}
    [Fintype V] [DecidableEq V] [Fintype C]
    {q : V → C → ℝ} (hq1 : ∀ v, ∑ c : C, q v c = 1)
    (S : Finset V) (E₁ E₂ : (V → C) → Prop)
    (hE₁ : ∀ f g, (∀ v ∈ S, f v = g v) → (E₁ f ↔ E₁ g))
    (hE₂ : ∀ f g, (∀ v ∉ S, f v = g v) → (E₂ f ↔ E₂ g)) :
    prodProb q (fun f => E₁ f ∧ E₂ f) = prodProb q E₁ * prodProb q E₂ := by
  classical
  let e := piSplitEquiv (C := C) S
  let μ₁ : ({v : V // v ∈ S} → C) → ℝ := fun f₁ => ∏ v, q v.1 (f₁ v)
  let μ₂ : ({v : V // v ∉ S} → C) → ℝ := fun f₂ => ∏ v, q v.1 (f₂ v)
  have hμ₁_sum : ∑ f₁, μ₁ f₁ = 1 := by
    simp only [μ₁, ← Fintype.prod_sum, hq1, Finset.prod_const_one]
  have hμ₂_sum : ∑ f₂, μ₂ f₂ = 1 := by
    simp only [μ₂, ← Fintype.prod_sum, hq1, Finset.prod_const_one]
  let E₁' : ({v : V // v ∈ S} → C) → Prop :=
    fun f₁ => ∃ f : V → C, (∀ v : {v : V // v ∈ S}, f v.1 = f₁ v) ∧ E₁ f
  let E₂' : ({v : V // v ∉ S} → C) → Prop :=
    fun f₂ => ∃ f : V → C, (∀ v : {v : V // v ∉ S}, f v.1 = f₂ v) ∧ E₂ f
  have hE₁_iff : ∀ f : V → C, E₁ f ↔ E₁' (e f).1 := by
    intro f
    constructor
    · intro hf; exact ⟨f, fun _ => rfl, hf⟩
    · rintro ⟨g, hfg, hg⟩
      exact (hE₁ f g (fun v hv => (hfg ⟨v, hv⟩).symm)).mpr hg
  have hE₂_iff : ∀ f : V → C, E₂ f ↔ E₂' (e f).2 := by
    intro f
    constructor
    · intro hf; exact ⟨f, fun _ => rfl, hf⟩
    · rintro ⟨g, hfg, hg⟩
      exact (hE₂ f g (fun v hv => (hfg ⟨v, hv⟩).symm)).mpr hg
  have hsplit_sum : ∀ (P : ({v : V // v ∈ S} → C) → ({v : V // v ∉ S} → C) → ℝ),
      (∑ f : V → C, P (e f).1 (e f).2 * prodMass q f) =
        ∑ f₁, ∑ f₂, P f₁ f₂ * (μ₁ f₁ * μ₂ f₂) := by
    intro P
    calc ∑ f : V → C, P (e f).1 (e f).2 * prodMass q f
        = ∑ f : V → C, P (e f).1 (e f).2 * (μ₁ (e f).1 * μ₂ (e f).2) := by
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [prodMass_split q S f]; rfl
      _ = ∑ p : ({v : V // v ∈ S} → C) × ({v : V // v ∉ S} → C),
            P p.1 p.2 * (μ₁ p.1 * μ₂ p.2) :=
          Equiv.sum_comp e (fun p => P p.1 p.2 * (μ₁ p.1 * μ₂ p.2))
      _ = ∑ f₁, ∑ f₂, P f₁ f₂ * (μ₁ f₁ * μ₂ f₂) := Fintype.sum_prod_type _
  have hLHS : prodProb q (fun f => E₁ f ∧ E₂ f) =
      (∑ f₁, if E₁' f₁ then μ₁ f₁ else 0) * (∑ f₂, if E₂' f₂ then μ₂ f₂ else 0) := by
    unfold prodProb
    calc _ = ∑ f : V → C, ((if E₁' (e f).1 then (1 : ℝ) else 0) *
              (if E₂' (e f).2 then (1 : ℝ) else 0)) * prodMass q f := by
            refine Finset.sum_congr rfl (fun f _ => ?_)
            by_cases h1 : E₁ f <;> by_cases h2 : E₂ f
            · simp [h1, h2, (hE₁_iff f).mp h1, (hE₂_iff f).mp h2]
            · simp [h1, h2, mt (hE₂_iff f).mpr h2]
            · simp [h1, h2, mt (hE₁_iff f).mpr h1]
            · simp [h1, h2, mt (hE₁_iff f).mpr h1]
      _ = ∑ f₁, ∑ f₂, ((if E₁' f₁ then (1 : ℝ) else 0) *
            (if E₂' f₂ then (1 : ℝ) else 0)) * (μ₁ f₁ * μ₂ f₂) :=
            hsplit_sum (fun f₁ f₂ => (if E₁' f₁ then (1 : ℝ) else 0) *
              (if E₂' f₂ then (1 : ℝ) else 0))
      _ = (∑ f₁, if E₁' f₁ then μ₁ f₁ else 0) * (∑ f₂, if E₂' f₂ then μ₂ f₂ else 0) := by
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl (fun f₁ _ => Finset.sum_congr rfl (fun f₂ _ => ?_))
            by_cases h1 : E₁' f₁ <;> by_cases h2 : E₂' f₂ <;> simp [h1, h2]
  have hP1 : prodProb q E₁ = ∑ f₁, if E₁' f₁ then μ₁ f₁ else 0 := by
    unfold prodProb
    calc _ = ∑ f : V → C, (if E₁' (e f).1 then (1 : ℝ) else 0) * prodMass q f := by
            refine Finset.sum_congr rfl (fun f _ => ?_)
            by_cases h1 : E₁ f
            · simp [h1, (hE₁_iff f).mp h1]
            · simp [h1, mt (hE₁_iff f).mpr h1]
      _ = ∑ f₁, ∑ f₂, (if E₁' f₁ then (1 : ℝ) else 0) * (μ₁ f₁ * μ₂ f₂) :=
            hsplit_sum (fun f₁ _ => if E₁' f₁ then (1 : ℝ) else 0)
      _ = ∑ f₁, if E₁' f₁ then μ₁ f₁ else 0 := by
            refine Finset.sum_congr rfl (fun f₁ _ => ?_)
            by_cases h1 : E₁' f₁
            · simp only [h1, ↓reduceIte, one_mul, ← Finset.mul_sum, hμ₂_sum, mul_one]
            · simp [h1]
  have hP2 : prodProb q E₂ = ∑ f₂, if E₂' f₂ then μ₂ f₂ else 0 := by
    unfold prodProb
    calc _ = ∑ f : V → C, (if E₂' (e f).2 then (1 : ℝ) else 0) * prodMass q f := by
            refine Finset.sum_congr rfl (fun f _ => ?_)
            by_cases h2 : E₂ f
            · simp [h2, (hE₂_iff f).mp h2]
            · simp [h2, mt (hE₂_iff f).mpr h2]
      _ = ∑ f₁, ∑ f₂, (if E₂' f₂ then (1 : ℝ) else 0) * (μ₁ f₁ * μ₂ f₂) :=
            hsplit_sum (fun _ f₂ => if E₂' f₂ then (1 : ℝ) else 0)
      _ = ∑ f₂, if E₂' f₂ then μ₂ f₂ else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun f₂ _ => ?_)
            by_cases h2 : E₂' f₂
            · simp only [h2, ↓reduceIte, one_mul, ← Finset.sum_mul, hμ₁_sum, one_mul]
            · simp [h2]
  rw [hLHS, hP1, hP2]

/-- Probability of a single coordinate taking value `c`. -/
private lemma prodProb_single {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    {q : V → C → ℝ} (hq1 : ∀ v, ∑ c : C, q v c = 1) (x : V) (c : C) :
    prodProb q (fun f => f x = c) = q x c := by
  classical
  let e := piSplitEquiv (C := C) ({x} : Finset V)
  have h1 : prodProb q (fun f => f x = c) =
      ∑ p : ({v : V // v ∈ ({x} : Finset V)} → C) × ({v : V // v ∉ ({x} : Finset V)} → C),
        (if p.1 ⟨x, Finset.mem_singleton_self x⟩ = c then (1 : ℝ) else 0) *
        ((∏ v : {v : V // v ∈ ({x} : Finset V)}, q v.1 (p.1 v)) *
         (∏ v : {v : V // v ∉ ({x} : Finset V)}, q v.1 (p.2 v))) := by
    unfold prodProb
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [prodMass_split q {x} f]
    change (if f x = c then _ else 0) = (if f x = c then 1 else 0) * _
    by_cases hfc : f x = c
    · simp only [hfc, ↓reduceIte, one_mul]; rfl
    · simp only [hfc, ↓reduceIte, zero_mul]
  rw [h1, Fintype.sum_prod_type]
  have hrest : ∑ f₂ : ({v : V // v ∉ ({x} : Finset V)} → C),
      ∏ v : {v : V // v ∉ ({x} : Finset V)}, q v.1 (f₂ v) = 1 := by
    rw [← Fintype.prod_sum]; simp [hq1]
  have h2 : ∀ f₁ : ({v : V // v ∈ ({x} : Finset V)} → C),
      ∑ f₂ : ({v : V // v ∉ ({x} : Finset V)} → C),
        (if f₁ ⟨x, Finset.mem_singleton_self x⟩ = c then (1 : ℝ) else 0) *
        ((∏ v : {v : V // v ∈ ({x} : Finset V)}, q v.1 (f₁ v)) *
         (∏ v : {v : V // v ∉ ({x} : Finset V)}, q v.1 (f₂ v))) =
      if f₁ ⟨x, Finset.mem_singleton_self x⟩ = c then q x c else 0 := by
    intro f₁
    have hprod1 : (∏ v : {v : V // v ∈ ({x} : Finset V)}, q v.1 (f₁ v)) =
        q x (f₁ ⟨x, Finset.mem_singleton_self x⟩) := by
      have huniv : (Finset.univ : Finset {v : V // v ∈ ({x} : Finset V)}) =
          {⟨x, Finset.mem_singleton_self x⟩} := by
        ext ⟨v, hv⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Finset.mem_singleton.mp hv
      rw [huniv, Finset.prod_singleton]
    rw [hprod1]
    by_cases hc : f₁ ⟨x, Finset.mem_singleton_self x⟩ = c
    · simp only [hc, ↓reduceIte, one_mul, ← Finset.mul_sum, hrest, mul_one]
    · simp [hc]
  simp_rw [h2]
  let e1 : ({v : V // v ∈ ({x} : Finset V)} → C) ≃ C :=
    { toFun := fun f₁ => f₁ ⟨x, Finset.mem_singleton_self x⟩
      invFun := fun c' _ => c'
      left_inv := fun f₁ => by
        ext ⟨v, hv⟩
        have hvx : v = x := Finset.mem_singleton.mp hv
        subst hvx; rfl
      right_inv := fun _ => rfl }
  calc ∑ f₁ : ({v : V // v ∈ ({x} : Finset V)} → C),
        (if f₁ ⟨x, Finset.mem_singleton_self x⟩ = c then q x c else 0)
      = ∑ c' : C, if c' = c then q x c else 0 :=
        Equiv.sum_comp e1 (fun c' => if c' = c then q x c else 0)
    _ = q x c := by simp

/-- Probability of two distinct coordinates taking values `c₁, c₂`. -/
private lemma prodProb_pair {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    {q : V → C → ℝ} (hq1 : ∀ v, ∑ c : C, q v c = 1)
    {x y : V} (hxy : x ≠ y) (c₁ c₂ : C) :
    prodProb q (fun f => f x = c₁ ∧ f y = c₂) = q x c₁ * q y c₂ := by
  rw [prodProb_indep_of_disjoint_support hq1 {x} (fun f => f x = c₁) (fun f => f y = c₂)
        (fun f g h => by dsimp only; rw [h x (Finset.mem_singleton_self x)])
        (fun f g h => by dsimp only; rw [h y (by simp [hxy.symm])]),
      prodProb_single hq1 x c₁, prodProb_single hq1 y c₂]

end FiniteProductLaw

section AsymmetricLLL

/-- Finite Asymmetric Lovász Local Lemma on `prodProb`. -/
private lemma asymmetric_lll {V C ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq ι]
    {q : V → C → ℝ} (hq0 : ∀ v c, 0 ≤ q v c) (hq1 : ∀ v, ∑ c : C, q v c = 1)
    (B : Finset ι)
    (A : ι → (V → C) → Prop)
    (supp : ι → Finset V)
    (hsupp : ∀ e ∈ B, ∀ f g, (∀ v ∈ supp e, f v = g v) → (A e f ↔ A e g))
    (x : ι → ℝ)
    (hx0 : ∀ e ∈ B, 0 ≤ x e)
    (hx1 : ∀ e ∈ B, x e < 1)
    (hlll : ∀ e ∈ B,
      prodProb q (A e) ≤
        x e * ∏ j ∈ B.filter (fun j => j ≠ e ∧ ¬ Disjoint (supp j) (supp e)), (1 - x j)) :
    0 < prodProb q (fun f => ∀ e ∈ B, ¬ A e f) := by
  classical
  let Γ : ι → Finset ι := fun e => B.filter (fun j => j ≠ e ∧ ¬ Disjoint (supp j) (supp e))
  let avoid : Finset ι → (V → C) → Prop := fun S f => ∀ j ∈ S, ¬ A j f
  have hclaim : ∀ n : ℕ, ∀ S : Finset ι, S ⊆ B → S.card = n →
      0 < prodProb q (avoid S) ∧
      ∀ e ∈ B, e ∉ S →
        prodProb q (fun f => A e f ∧ avoid S f) ≤ x e * prodProb q (avoid S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hSB hScard
      have hpos : 0 < prodProb q (avoid S) := by
        rcases Finset.eq_empty_or_nonempty S with rfl | ⟨j₀, hj₀⟩
        · have heq : prodProb q (avoid ∅) = prodProb q (fun _ => True) :=
            prodProb_congr q (fun f => by simp [avoid])
          rw [heq, prodProb_true hq1]
          norm_num
        · let S' := S.erase j₀
          have hS'B : S' ⊆ B := Finset.Subset.trans (Finset.erase_subset _ _) hSB
          have hS'card : S'.card < n := by
            rw [← hScard]
            exact Finset.card_erase_lt_of_mem hj₀
          obtain ⟨hpos', hcond'⟩ := ih S'.card hS'card S' hS'B rfl
          have hrew : prodProb q (avoid S) = prodProb q (fun f => ¬ A j₀ f ∧ avoid S' f) := by
            refine prodProb_congr q (fun f => ?_)
            simp only [avoid, S', Finset.mem_erase]
            exact ⟨fun h => ⟨h j₀ hj₀, fun j hj => h j hj.2⟩,
              fun ⟨h0, h1⟩ j hj => by
                by_cases hjj : j = j₀
                · subst hjj; exact h0
                · exact h1 j ⟨hjj, hj⟩⟩
          rw [hrew, prodProb_and_not]
          have hbound := hcond' j₀ (hSB hj₀) (Finset.not_mem_erase j₀ S)
          have h1x : 0 < 1 - x j₀ := by linarith [hx1 j₀ (hSB hj₀)]
          nlinarith only [hpos', hbound, h1x]
      refine ⟨hpos, ?_⟩
      intro e heB heS
      let S₁ := S.filter (fun j => ¬ Disjoint (supp j) (supp e))
      let S₂ := S.filter (fun j => Disjoint (supp j) (supp e))
      have hS₁_sub_Γ : S₁ ⊆ Γ e := by
        intro j hj
        simp only [S₁, Finset.mem_filter] at hj
        simp only [Γ, Finset.mem_filter]
        refine ⟨hSB hj.1, ?_, hj.2⟩
        intro hje; subst hje; exact heS hj.1
      have hS₂_sub_S : S₂ ⊆ S := Finset.filter_subset _ _
      have hS₁_disj_S₂ : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [S₁, S₂, Finset.mem_filter] at hj1 hj2
        exact hj1.2 hj2.2
      have hS_eq : S₁ ∪ S₂ = S := by
        ext j
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
        tauto
      have hindep : prodProb q (fun f => A e f ∧ avoid S₂ f) =
          prodProb q (A e) * prodProb q (avoid S₂) := by
        apply prodProb_indep_of_disjoint_support hq1 (supp e) (A e) (avoid S₂)
        · exact hsupp e heB
        · intro f g hfg
          simp only [avoid]
          refine forall₂_congr (fun j hj => ?_)
          have hjS₂ : j ∈ S ∧ Disjoint (supp j) (supp e) := Finset.mem_filter.mp hj
          have hsub : ∀ v ∈ supp j, f v = g v := fun v hv =>
            hfg v (Finset.disjoint_left.mp hjS₂.2 hv)
          exact not_congr (hsupp j (hSB hjS₂.1) f g hsub)
      have hnum : prodProb q (fun f => A e f ∧ avoid S f) ≤
          prodProb q (A e) * prodProb q (avoid S₂) := by
        rw [← hindep]
        exact prodProb_mono hq0 (fun f ⟨hAe, hS⟩ => ⟨hAe, fun j hj => hS j (hS₂_sub_S hj)⟩)
      have hden_T : ∀ T : Finset ι, T ⊆ S₁ →
          (∏ j ∈ T, (1 - x j)) * prodProb q (avoid S₂) ≤ prodProb q (avoid (T ∪ S₂)) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _
          simp
        | @insert a T ha ihT =>
          intro hTS₁
          have haS₁ : a ∈ S₁ := hTS₁ (Finset.mem_insert_self a T)
          have hT_sub : T ⊆ S₁ := Finset.Subset.trans (Finset.subset_insert a T) hTS₁
          have hTS₂_sub_S : T ∪ S₂ ⊆ S := by
            rw [← hS_eq]
            exact Finset.union_subset_union_left hT_sub
          have ha_not_TS₂ : a ∉ T ∪ S₂ := by
            intro hmem
            rcases Finset.mem_union.mp hmem with hT | hS₂
            · exact ha hT
            · exact Finset.disjoint_left.mp hS₁_disj_S₂ haS₁ hS₂
          have ha_mem_S : a ∈ S := (Finset.mem_filter.mp haS₁).1
          have hTS₂_lt : (T ∪ S₂).card < n := by
            rw [← hScard]
            exact Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨hTS₂_sub_S, fun heq => by
                rw [heq] at ha_not_TS₂; exact ha_not_TS₂ ha_mem_S⟩)
          have hTS₂_B : T ∪ S₂ ⊆ B := Finset.Subset.trans hTS₂_sub_S hSB
          obtain ⟨_, hcond_a⟩ := ih (T ∪ S₂).card hTS₂_lt (T ∪ S₂) hTS₂_B rfl
          have hstep_a : (1 - x a) * prodProb q (avoid (T ∪ S₂)) ≤
              prodProb q (avoid (insert a T ∪ S₂)) := by
            have hrew : prodProb q (avoid (insert a T ∪ S₂)) =
                prodProb q (fun f => ¬ A a f ∧ avoid (T ∪ S₂) f) := by
              refine prodProb_congr q (fun f => ?_)
              simp only [avoid, Finset.insert_union, Finset.mem_insert]
              exact ⟨fun h => ⟨h a (Or.inl rfl), fun j hj => h j (Or.inr hj)⟩,
                fun ⟨h0, h1⟩ j hj => by rcases hj with rfl | hj; exact h0; exact h1 j hj⟩
            rw [hrew, prodProb_and_not]
            have hb := hcond_a a (hSB ha_mem_S) ha_not_TS₂
            linarith
          have h1xa : 0 ≤ 1 - x a := le_of_lt (by linarith [hx1 a (hSB ha_mem_S)])
          rw [Finset.prod_insert ha, mul_assoc]
          exact le_trans (mul_le_mul_of_nonneg_left (ihT hT_sub) h1xa) hstep_a
      have hden_S₁ : (∏ j ∈ S₁, (1 - x j)) * prodProb q (avoid S₂) ≤ prodProb q (avoid S) := by
        simpa [hS_eq] using hden_T S₁ (Finset.Subset.refl _)
      have hprod_ge : ∏ j ∈ Γ e, (1 - x j) ≤ ∏ j ∈ S₁, (1 - x j) := by
        have hrew : ∏ j ∈ Γ e, (1 - x j) =
            (∏ j ∈ S₁, (1 - x j)) * (∏ j ∈ Γ e \ S₁, (1 - x j)) := by
          rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS₁_sub_Γ]
        rw [hrew]
        have h1 : 0 ≤ ∏ j ∈ S₁, (1 - x j) :=
          Finset.prod_nonneg (fun j hj => by
            have hjB : j ∈ B := (Finset.mem_filter.mp (hS₁_sub_Γ hj)).1
            linarith [hx1 j hjB])
        have h2 : ∏ j ∈ Γ e \ S₁, (1 - x j) ≤ 1 :=
          Finset.prod_le_one
            (fun j hj => by
              have hjB : j ∈ B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1
              linarith [hx1 j hjB])
            (fun j hj => by
              have hjB : j ∈ B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1
              linarith [hx0 j hjB])
        exact mul_le_of_le_one_right h1 h2
      have hden_Γ : (∏ j ∈ Γ e, (1 - x j)) * prodProb q (avoid S₂) ≤ prodProb q (avoid S) :=
        le_trans (mul_le_mul_of_nonneg_right hprod_ge (prodProb_nonneg hq0 _)) hden_S₁
      calc prodProb q (fun f => A e f ∧ avoid S f)
          ≤ prodProb q (A e) * prodProb q (avoid S₂) := hnum
        _ ≤ (x e * ∏ j ∈ Γ e, (1 - x j)) * prodProb q (avoid S₂) :=
            mul_le_mul_of_nonneg_right (hlll e heB) (prodProb_nonneg hq0 _)
        _ = x e * ((∏ j ∈ Γ e, (1 - x j)) * prodProb q (avoid S₂)) := by ring
        _ ≤ x e * prodProb q (avoid S) := mul_le_mul_of_nonneg_left hden_Γ (hx0 e heB)
  exact (hclaim B.card B (Finset.Subset.refl _) rfl).1

end AsymmetricLLL

section FinishProof

/-- Main theorem proving `FinishStateTheorem` via independent positive-mass sampling
and the asymmetric Lovász Local Lemma. -/
theorem finish_state : FinishStateTheorem := by
  intro V C _ _ _ _ G _ L k hk_pos s tests a b τ cap hrb htau
  classical
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  -- Per-vertex colour distribution `q`: Dirac on `c₀` if pre-coloured, `s.weight / k` otherwise.
  let q : V → C → ℝ := fun v c =>
    match s.color v with
    | some c₀ => if c = c₀ then 1 else 0
    | none => s.weight v c / (k : ℝ)
  have hq0 : ∀ v c, 0 ≤ q v c := by
    intro v c
    dsimp [q]
    cases h : s.color v with
    | some c₀ => dsimp only; split_ifs <;> norm_num
    | none => exact div_nonneg (s.nonneg v c) (le_of_lt hk_rpos)
  have hq1 : ∀ v, ∑ c : C, q v c = 1 := by
    intro v
    dsimp [q]
    cases h : s.color v with
    | some c₀ => simp
    | none =>
      rw [← Finset.sum_div, s.total v h, div_self (ne_of_gt hk_rpos)]
  have hq_pos_mem : ∀ v c, 0 < q v c → c ∈ L v := by
    intro v c hpos
    dsimp [q] at hpos
    cases h : s.color v with
    | some c₀ =>
      rw [h] at hpos
      by_cases hcc : c = c₀
      · subst hcc; exact s.listed v c h
      · simp [hcc] at hpos
    | none =>
      rw [h] at hpos
      by_contra hnot
      rw [s.outside v c hnot, zero_div] at hpos
      exact lt_irrefl 0 hpos
  have hq_pos_color : ∀ v c c₀, 0 < q v c → s.color v = some c₀ → c = c₀ := by
    intro v c c₀ hpos hcol
    dsimp [q] at hpos
    rw [hcol] at hpos
    by_contra hne
    simp [hne] at hpos
  have hq_le_weight_div : ∀ v c, s.color v = none → q v c = s.weight v c / (k : ℝ) := by
    intro v c hnone
    dsimp [q]; rw [hnone]
  have hnbr_sum_le : ∀ v c, s.color v = none → 0 < q v c →
      ∑ w ∈ G.neighborFinset v, (if s.color w = none then q w c else 0) ≤ 1 / 8 := by
    intro v c hvnone hqvc
    have hw_pos : 0 < s.weight v c := by
      rw [hq_le_weight_div v c hvnone] at hqvc
      exact (div_pos_iff_of_pos_right hk_rpos).mp hqvc
    have hnb := (hrb.2 v c hw_pos).2
    have hterm : ∀ w ∈ G.neighborFinset v,
        (if s.color w = none then q w c else 0) ≤ s.weight w c / (k : ℝ) := by
      intro w _
      split_ifs with hwn
      · rw [hq_le_weight_div w c hwn]
      · exact div_nonneg (s.nonneg w c) (le_of_lt hk_rpos)
    calc ∑ w ∈ G.neighborFinset v, (if s.color w = none then q w c else 0)
        ≤ ∑ w ∈ G.neighborFinset v, s.weight w c / (k : ℝ) := Finset.sum_le_sum hterm
      _ = (∑ w ∈ G.neighborFinset v, s.weight w c) / (k : ℝ) := (Finset.sum_div _ _ _).symm
      _ ≤ ((1 / a) * (k : ℝ) * τ) / (k : ℝ) :=
          div_le_div_of_nonneg_right hnb (le_of_lt hk_rpos)
      _ = τ / a := by
          have h1 : (1 / a) * (k : ℝ) * τ = ((1 / a) * τ) * (k : ℝ) := by ring
          rw [h1, mul_div_cancel_right₀ _ (ne_of_gt hk_rpos), one_div_mul_eq_div]
      _ ≤ 1 / 8 := htau
  let ord : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let B : Finset (V × V × C) :=
    Finset.univ.filter (fun e =>
      G.Adj e.1 e.2.1 ∧ ord e.1 < ord e.2.1 ∧
      s.color e.1 = none ∧ s.color e.2.1 = none ∧
      0 < q e.1 e.2.2 ∧ 0 < q e.2.1 e.2.2)
  let A : (V × V × C) → (V → C) → Prop := fun e f => f e.1 = e.2.2 ∧ f e.2.1 = e.2.2
  let supp : (V × V × C) → Finset V := fun e => {e.1, e.2.1}
  let xw : (V × V × C) → ℝ := fun e => 2 * q e.1 e.2.2 * q e.2.1 e.2.2
  have hsupp : ∀ e ∈ B, ∀ f g, (∀ v ∈ supp e, f v = g v) → (A e f ↔ A e g) := by
    intro e _ f g hfg
    simp only [A]
    rw [hfg e.1 (by simp [supp]), hfg e.2.1 (by simp [supp])]
  have hxw0 : ∀ e ∈ B, 0 ≤ xw e := by
    intro e _
    dsimp [xw]
    exact mul_nonneg (mul_nonneg (by norm_num) (hq0 e.1 e.2.2)) (hq0 e.2.1 e.2.2)
  have hincident_le : ∀ v : V,
      ∑ e' ∈ B.filter (fun e' => v ∈ supp e'), xw e' ≤ 1 / 4 := by
    intro v
    by_cases hvnone : s.color v = none
    · let φ : (V × V × C) → (V × C) := fun e' =>
        if e'.1 = v then (e'.2.1, e'.2.2) else (e'.1, e'.2.2)
      let T : Finset (V × C) := (G.neighborFinset v) ×ˢ Finset.univ
      have hφ_mem : ∀ e' ∈ B.filter (fun e' => v ∈ supp e'), φ e' ∈ T := by
        intro e' he'
        simp only [Finset.mem_filter, B, supp, Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with ⟨⟨_, hadj, _, _, _, _, _⟩, hv1 | hv2⟩
        · subst hv1
          simp only [φ, ↓reduceIte, T, Finset.mem_product, SimpleGraph.mem_neighborFinset,
            Finset.mem_univ, and_true]
          exact hadj
        · subst hv2
          have hne : e'.1 ≠ e'.2.1 := hadj.ne
          simp only [φ, hne, ↓reduceIte, T, Finset.mem_product, SimpleGraph.mem_neighborFinset,
            Finset.mem_univ, and_true]
          exact hadj.symm
      have hφ_inj : Set.InjOn φ (B.filter (fun e' => v ∈ supp e')) := by
        intro e₁ he₁ e₂ he₂ hφeq
        simp only [Finset.mem_coe, Finset.mem_filter, B, supp,
          Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
        rcases he₁ with ⟨⟨_, hadj₁, hord₁, _, _, _, _⟩, hv₁ | hv₁⟩ <;>
        rcases he₂ with ⟨⟨_, hadj₂, hord₂, _, _, _, _⟩, hv₂ | hv₂⟩
        · simp only [φ, hv₁.symm, hv₂.symm, ↓reduceIte, Prod.mk.injEq] at hφeq
          ext
          · exact hv₁.symm.trans hv₂
          · exact hφeq.1
          · exact hφeq.2
        · exfalso
          have hne₂ : e₂.1 ≠ v := by rw [hv₂]; exact hadj₂.ne
          simp only [φ, hv₁.symm, hne₂, ↓reduceIte, Prod.mk.injEq] at hφeq
          have h1 : ord v < ord e₁.2.1 := by rw [hv₁]; exact hord₁
          have h2 : ord e₂.1 < ord v := by rw [hv₂]; exact hord₂
          rw [hφeq.1] at h1
          exact lt_asymm h1 h2
        · exfalso
          have hne₁ : e₁.1 ≠ v := by rw [hv₁]; exact hadj₁.ne
          simp only [φ, hne₁, hv₂.symm, ↓reduceIte, Prod.mk.injEq] at hφeq
          have h1 : ord e₁.1 < ord v := by rw [hv₁]; exact hord₁
          have h2 : ord v < ord e₂.2.1 := by rw [hv₂]; exact hord₂
          rw [hφeq.1] at h1
          exact lt_asymm h1 h2
        · have hne₁ : e₁.1 ≠ v := by rw [hv₁]; exact hadj₁.ne
          have hne₂ : e₂.1 ≠ v := by rw [hv₂]; exact hadj₂.ne
          simp only [φ, hne₁, hne₂, ↓reduceIte, Prod.mk.injEq] at hφeq
          ext
          · exact hφeq.1
          · exact hv₁.symm.trans hv₂
          · exact hφeq.2
      have hterm_eq : ∀ e' ∈ B.filter (fun e' => v ∈ supp e'),
          xw e' = 2 * q v (φ e').2 *
            (if s.color (φ e').1 = none then q (φ e').1 (φ e').2 else 0) := by
        intro e' he'
        simp only [Finset.mem_filter, B, supp, Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with ⟨⟨_, hadj, _, hc1, hc2, _, _⟩, hv1 | hv2⟩
        · subst hv1
          simp only [φ, ↓reduceIte, hc2, xw]
        · subst hv2
          have hne : e'.1 ≠ e'.2.1 := hadj.ne
          simp only [φ, hne, ↓reduceIte, hc1, xw]
          ring
      let g : V × C → ℝ := fun p =>
        2 * q v p.2 * (if s.color p.1 = none then q p.1 p.2 else 0)
      have hg0 : ∀ p ∈ T, 0 ≤ g p := by
        intro p _
        dsimp [g]
        refine mul_nonneg (mul_nonneg (by norm_num) (hq0 v p.2)) ?_
        split_ifs
        · exact hq0 p.1 p.2
        · exact le_refl 0
      calc ∑ e' ∈ B.filter (fun e' => v ∈ supp e'), xw e'
          = ∑ e' ∈ B.filter (fun e' => v ∈ supp e'), g (φ e') :=
            Finset.sum_congr rfl hterm_eq
        _ = ∑ p ∈ (B.filter (fun e' => v ∈ supp e')).image φ, g p :=
            (Finset.sum_image hφ_inj).symm
        _ ≤ ∑ p ∈ T, g p := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hφ_mem) (fun p hp _ => hg0 p hp)
        _ = ∑ c : C, ∑ w ∈ G.neighborFinset v, g (w, c) := by
            rw [Finset.sum_product, Finset.sum_comm]
        _ = ∑ c : C, (2 * q v c) *
              (∑ w ∈ G.neighborFinset v, if s.color w = none then q w c else 0) := by
            refine Finset.sum_congr rfl (fun c _ => ?_)
            simp only [g, Finset.mul_sum]
        _ ≤ ∑ c : C, (2 * q v c) * (1 / 8) := by
            refine Finset.sum_le_sum (fun c _ => ?_)
            rcases lt_or_eq_of_le (hq0 v c) with hpos | heq
            · exact mul_le_mul_of_nonneg_left (hnbr_sum_le v c hvnone hpos) (by linarith)
            · simp [← heq]
        _ = (1 / 4) * ∑ c : C, q v c := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun c _ => by ring)
        _ = 1 / 4 := by rw [hq1 v, mul_one]
    · have hemp : B.filter (fun e' => v ∈ supp e') = ∅ := by
        rw [Finset.eq_empty_iff_forall_not_mem]
        intro e' he'
        simp only [Finset.mem_filter, B, supp, Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with ⟨⟨_, _, _, hc1, hc2, _, _⟩, rfl | rfl⟩
        · exact hvnone hc1
        · exact hvnone hc2
      rw [hemp, Finset.sum_empty]
      norm_num
  have hxw1 : ∀ e ∈ B, xw e < 1 := by
    intro e he
    have hmem : e ∈ B.filter (fun e' => e.1 ∈ supp e') :=
      Finset.mem_filter.mpr ⟨he, by simp [supp]⟩
    have hle : xw e ≤ ∑ e' ∈ B.filter (fun e' => e.1 ∈ supp e'), xw e' :=
      Finset.single_le_sum (fun e' he' => hxw0 e' (Finset.mem_filter.mp he').1) hmem
    linarith [hincident_le e.1]
  have hlll : ∀ e ∈ B,
      prodProb q (A e) ≤
        xw e * ∏ j ∈ B.filter (fun j => j ≠ e ∧ ¬ Disjoint (supp j) (supp e)), (1 - xw j) := by
    intro e he
    let Γe := B.filter (fun j => j ≠ e ∧ ¬ Disjoint (supp j) (supp e))
    have hsub : Γe ⊆ B.filter (fun j => e.1 ∈ supp j) ∪ B.filter (fun j => e.2.1 ∈ supp j) := by
      intro j hj
      simp only [Γe, Finset.mem_filter] at hj
      have hnotdisj : ∃ v, v ∈ supp j ∧ v ∈ supp e := Finset.not_disjoint_iff.mp hj.2.2
      rcases hnotdisj with ⟨v, hvj, hve⟩
      simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hve
      rw [Finset.mem_union]
      rcases hve with rfl | rfl
      · exact Or.inl (Finset.mem_filter.mpr ⟨hj.1, hvj⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hj.1, hvj⟩)
    have hxw_nn : ∀ j : V × V × C, 0 ≤ xw j := fun j =>
      mul_nonneg (mul_nonneg (by norm_num) (hq0 j.1 j.2.2)) (hq0 j.2.1 j.2.2)
    have hunion_le : ∑ j ∈ B.filter (fun j => e.1 ∈ supp j) ∪ B.filter (fun j => e.2.1 ∈ supp j), xw j ≤
        (∑ j ∈ B.filter (fun j => e.1 ∈ supp j), xw j) +
        (∑ j ∈ B.filter (fun j => e.2.1 ∈ supp j), xw j) := by
      have h := Finset.sum_union_inter (s₁ := B.filter (fun j => e.1 ∈ supp j))
        (s₂ := B.filter (fun j => e.2.1 ∈ supp j)) (f := xw)
      have hinter_nn : 0 ≤ ∑ j ∈ B.filter (fun j => e.1 ∈ supp j) ∩
          B.filter (fun j => e.2.1 ∈ supp j), xw j :=
        Finset.sum_nonneg (fun j _ => hxw_nn j)
      linarith
    have hsum_le : ∑ j ∈ Γe, xw j ≤ 1 / 2 := by
      calc ∑ j ∈ Γe, xw j
          ≤ ∑ j ∈ B.filter (fun j => e.1 ∈ supp j) ∪ B.filter (fun j => e.2.1 ∈ supp j), xw j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hxw_nn j)
        _ ≤ (∑ j ∈ B.filter (fun j => e.1 ∈ supp j), xw j) +
            (∑ j ∈ B.filter (fun j => e.2.1 ∈ supp j), xw j) := hunion_le
        _ ≤ 1 / 4 + 1 / 4 := add_le_add (hincident_le e.1) (hincident_le e.2.1)
        _ = 1 / 2 := by norm_num
    have hprod_ge : 1 / 2 ≤ ∏ j ∈ Γe, (1 - xw j) := by
      have hw := one_sub_sum_le_prod_one_sub Γe xw
        (fun j hj => hxw0 j (Finset.mem_filter.mp hj).1)
        (fun j hj => le_of_lt (hxw1 j (Finset.mem_filter.mp hj).1))
      linarith
    have hAe : prodProb q (A e) = q e.1 e.2.2 * q e.2.1 e.2.2 := by
      have hadj : G.Adj e.1 e.2.1 := (Finset.mem_filter.mp he).2.1
      exact prodProb_pair hq1 hadj.ne e.2.2 e.2.2
    rw [hAe]
    have hnn : 0 ≤ xw e := hxw0 e he
    have hmul : xw e * (1 / 2) ≤ xw e * ∏ j ∈ Γe, (1 - xw j) :=
      mul_le_mul_of_nonneg_left hprod_ge hnn
    dsimp [xw] at hmul ⊢
    linarith
  have hpos := asymmetric_lll hq0 hq1 B A supp hsupp xw hxw0 hxw1 hlll
  have hex : ∃ f : V → C, (∀ e ∈ B, ¬ A e f) ∧ 0 < prodMass q f := by
    by_contra hall
    push_neg at hall
    have hzero : prodProb q (fun f => ∀ e ∈ B, ¬ A e f) = 0 := by
      unfold prodProb
      refine Finset.sum_eq_zero (fun f _ => ?_)
      split_ifs with hf
      · exact le_antisymm (hall f hf) (prodMass_nonneg hq0 f)
      · rfl
    linarith
  rcases hex with ⟨f, hf_avoid, hf_mass⟩
  have hqf_pos : ∀ v : V, 0 < q v (f v) := by
    intro v
    by_contra hle
    have hzero : q v (f v) = 0 := le_antisymm (not_lt.mp hle) (hq0 v (f v))
    have hm0 : prodMass q f = 0 := by
      unfold prodMass
      exact Finset.prod_eq_zero (Finset.mem_univ v) hzero
    linarith
  refine ⟨f, fun v => hq_pos_mem v (f v) (hqf_pos v),
    fun v c hcol => hq_pos_color v (f v) c (hqf_pos v) hcol, ?_⟩
  intro x y hxy hfx_eq
  cases hx : s.color x with
  | some cx =>
    have hfx : f x = cx := hq_pos_color x (f x) cx (hqf_pos x) hx
    cases hy : s.color y with
    | some cy =>
      have hfy : f y = cy := hq_pos_color y (f y) cy (hqf_pos y) hy
      have hce : cx = cy := hfx.symm.trans (hfx_eq.trans hfy)
      subst hce
      exact s.proper x y cx hxy hx hy
    | none =>
      have hqy : 0 < q y cx := by rw [← hfx, hfx_eq]; exact hqf_pos y
      rw [hq_le_weight_div y cx hy, s.blocked y x cx hxy.symm hx, zero_div] at hqy
      exact lt_irrefl 0 hqy
  | none =>
    cases hy : s.color y with
    | some cy =>
      have hfy : f y = cy := hq_pos_color y (f y) cy (hqf_pos y) hy
      have hqx : 0 < q x cy := by rw [← hfy, ← hfx_eq]; exact hqf_pos x
      rw [hq_le_weight_div x cy hx, s.blocked x y cy hxy hy, zero_div] at hqx
      exact lt_irrefl 0 hqx
    | none =>
      have hne_ord : ord x ≠ ord y := ord.injective.ne hxy.ne
      rcases lt_or_gt_of_ne hne_ord with hlt | hgt
      · have hmem : (x, y, f x) ∈ B := by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hxy, hlt, hx, hy, hqf_pos x, ?_⟩
          rw [hfx_eq]; exact hqf_pos y
        exact hf_avoid (x, y, f x) hmem ⟨rfl, hfx_eq.symm⟩
      · have hmem : (y, x, f y) ∈ B := by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hxy.symm, hgt, hy, hx, hqf_pos y, ?_⟩
          rw [← hfx_eq]; exact hqf_pos x
        exact hf_avoid (y, x, f y) hmem ⟨rfl, hfx_eq⟩

end FinishProof

end ErdosFaberLovasz.Impl.Thm61.Kahn46VuFinish
