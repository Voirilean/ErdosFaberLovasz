import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter

/-!
# Random Step Model and Analytic Probability Bounds for the Rödl Nibble

Defines the finite coordinate space `Coord V m D`, the per-coordinate Bernoulli
probabilities `pCoord`, the deterministic next-state constructor `nextState`, and
the elementary analytic bounds on `p`, `p_dum`, `p_ph`, and `(1 - p)^(-(|E a| - 1))`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepModel

open scoped BigOperators
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter

/-- Coordinates of the single-round product Bernoulli space. -/
inductive Coord (V : Type) (m D : ℕ) where
  | act (a : Fin m) (i : Fin D)
  | thin (a : Fin m) (i : Fin D)
  | dum (v : V) (i : Fin D)
  | ph (a : Fin m)
  deriving DecidableEq

/-- Equivalence of `Coord V m D` with a finite sum type, yielding `Fintype`. -/
def coordEquivSum (V : Type) (m D : ℕ) :
    Coord V m D ≃ (Fin m × Fin D) ⊕ (Fin m × Fin D) ⊕ (V × Fin D) ⊕ Fin m where
  toFun
    | .act a i => Sum.inl (a, i)
    | .thin a i => Sum.inr (Sum.inl (a, i))
    | .dum v i => Sum.inr (Sum.inr (Sum.inl (v, i)))
    | .ph a => Sum.inr (Sum.inr (Sum.inr a))
  invFun
    | Sum.inl (a, i) => .act a i
    | Sum.inr (Sum.inl (a, i)) => .thin a i
    | Sum.inr (Sum.inr (Sum.inl (v, i))) => .dum v i
    | Sum.inr (Sum.inr (Sum.inr a)) => .ph a
  left_inv c := by cases c <;> rfl
  right_inv s := by
    rcases s with ⟨a, i⟩ | (⟨a, i⟩ | (⟨v, i⟩ | a)) <;> rfl

noncomputable instance instFintypeCoord {V : Type} [Fintype V] {m D : ℕ} :
    Fintype (Coord V m D) :=
  Fintype.ofEquiv _ (coordEquivSum V m D).symm

/-- Canonical numbering of coordinates as `Fin N`. -/
noncomputable def coordEquivFin (V : Type) [Fintype V] (m D : ℕ) :
    Coord V m D ≃ Fin (Fintype.card (Coord V m D)) :=
  Fintype.equivFin (Coord V m D)

section StepConstruction

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}
variable (E : Fin m → Finset V) (BV : Fin D → Finset V)
variable (st : NibbleState E BV)

/-- Read the activation bit for `(a, i)`. -/
noncomputable def actB (x : Fin (Fintype.card (Coord V m D)) → Bool)
    (a : Fin m) (i : Fin D) : Bool :=
  x (coordEquivFin V m D (.act a i))

/-- Read the thinning bit for `(a, i)` (`true` means thinned out / discarded). -/
noncomputable def thinB (x : Fin (Fintype.card (Coord V m D)) → Bool)
    (a : Fin m) (i : Fin D) : Bool :=
  x (coordEquivFin V m D (.thin a i))

/-- Read the dummy vertex-cover bit for `(v, i)`. -/
noncomputable def dumB (x : Fin (Fintype.card (Coord V m D)) → Bool)
    (v : V) (i : Fin D) : Bool :=
  x (coordEquivFin V m D (.dum v i))

/-- Read the phantom edge-deletion bit for `a`. -/
noncomputable def phB (x : Fin (Fintype.card (Coord V m D)) → Bool)
    (a : Fin m) : Bool :=
  x (coordEquivFin V m D (.ph a))

/-- Active edge-colour pair `(a, i)` in `st`. -/
def actOn (x : Fin (Fintype.card (Coord V m D)) → Bool) (a : Fin m) (i : Fin D) : Prop :=
  a ∈ st.H_cur ∧ i ∈ st.L_cur a ∧ actB x a i = true

noncomputable instance instDecActOn (x : Fin (Fintype.card (Coord V m D)) → Bool)
    (a : Fin m) (i : Fin D) : Decidable (actOn E BV st x a i) := by
  unfold actOn; infer_instance

/-- Conflict for `(a, i)`: either `a` is also activated in another colour `j ≠ i`,
or another edge `b ≠ a` intersecting `E a` is activated in colour `i`. -/
def conflict (x : Fin (Fintype.card (Coord V m D)) → Bool) (a : Fin m) (i : Fin D) : Prop :=
  (∃ j ∈ st.L_cur a, j ≠ i ∧ actOn E BV st x a j) ∨
  (∃ b ∈ st.H_cur, b ≠ a ∧ (E a ∩ E b).Nonempty ∧ actOn E BV st x b i)

noncomputable instance instDecConflict (x : Fin (Fintype.card (Coord V m D)) → Bool)
    (a : Fin m) (i : Fin D) : Decidable (conflict E BV st x a i) := by
  unfold conflict; infer_instance

/-- Conflict-free surviving activation `(a, i)`. -/
def keep (x : Fin (Fintype.card (Coord V m D)) → Bool) (a : Fin m) (i : Fin D) : Prop :=
  actOn E BV st x a i ∧ ¬ conflict E BV st x a i

noncomputable instance instDecKeep (x : Fin (Fintype.card (Coord V m D)) → Bool)
    (a : Fin m) (i : Fin D) : Decidable (keep E BV st x a i) := by
  unfold keep; infer_instance

/-- Newly added matching edges for colour `i`. -/
noncomputable def M_add (x : Fin (Fintype.card (Coord V m D)) → Bool) (i : Fin D) :
    Finset (Fin m) :=
  st.H_cur.filter (fun a => keep E BV st x a i)

/-- Newly covered (real or dummy) vertices for colour `i`. -/
noncomputable def U_add (x : Fin (Fintype.card (Coord V m D)) → Bool) (i : Fin D) :
    Finset V :=
  idxVerts E (M_add E BV st x i) ∪ (Finset.univ \ st.U_cur i).filter (fun v => dumB x v i = true)

/-- Newly phantom-deleted edges. -/
noncomputable def Ph_add (x : Fin (Fintype.card (Coord V m D)) → Bool) :
    Finset (Fin m) :=
  st.H_cur.filter (fun a => phB x a = true ∧ ∀ i : Fin D, ¬ keep E BV st x a i)

/-- Deterministic next `NibbleState` produced by outcome `x`. -/
noncomputable def nextState (x : Fin (Fintype.card (Coord V m D)) → Bool) :
    NibbleState E BV where
  H_cur := st.H_cur.filter (fun a => phB x a = false ∧ ∀ i : Fin D, ¬ keep E BV st x a i)
  M_cur := fun i => st.M_cur i ∪ M_add E BV st x i
  U_cur := fun i => st.U_cur i ∪ U_add E BV st x i
  L_cur := fun a =>
    (st.L_cur a).filter (fun i =>
      Disjoint (E a) (st.U_cur i ∪ U_add E BV st x i) ∧ thinB x a i = false)
  PhKill := st.PhKill ∪ Ph_add E BV st x
  hMatch := by
    intro i a ha b hb hab
    rcases Finset.mem_union.mp ha with haM | haA <;>
      rcases Finset.mem_union.mp hb with hbM | hbA
    · exact st.hMatch i a haM b hbM hab
    · have hb' := Finset.mem_filter.mp hbA
      have hdisjU : Disjoint (E b) (st.U_cur i) := st.hListDisj b hb'.1 i hb'.2.1.2.1
      have haU : E a ⊆ st.U_cur i := fun v hv =>
        st.hCoverU i (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, haM, hv⟩))
      exact (hdisjU.mono_right haU).symm
    · have ha' := Finset.mem_filter.mp haA
      have hdisjU : Disjoint (E a) (st.U_cur i) := st.hListDisj a ha'.1 i ha'.2.1.2.1
      have hbU : E b ⊆ st.U_cur i := fun v hv =>
        st.hCoverU i (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hbM, hv⟩))
      exact hdisjU.mono_right hbU
    · have ha' := Finset.mem_filter.mp haA
      have hb' := Finset.mem_filter.mp hbA
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hnon : (E a ∩ E b).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      exact ha'.2.2 (Or.inr ⟨b, hb'.1, hab.symm, hnon, hb'.2.1⟩)
  hDisjM := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro a ha hb
    rcases Finset.mem_union.mp ha with haM | haA <;>
      rcases Finset.mem_union.mp hb with hbM | hbA
    · exact Finset.disjoint_left.mp (st.hDisjM i j hij) haM hbM
    · exact Finset.disjoint_left.mp (st.hDisjHM i) (Finset.mem_filter.mp hbA).1 haM
    · exact Finset.disjoint_left.mp (st.hDisjHM j) (Finset.mem_filter.mp haA).1 hbM
    · have ha' := Finset.mem_filter.mp haA
      have hb' := Finset.mem_filter.mp hbA
      exact ha'.2.2 (Or.inl ⟨j, hb'.2.1.2.1, hij.symm, hb'.2.1⟩)
  hDisjBV := by
    intro i a ha
    rcases Finset.mem_union.mp ha with haM | haA
    · exact st.hDisjBV i a haM
    · have ha' := Finset.mem_filter.mp haA
      have hdisjU := st.hListDisj a ha'.1 i ha'.2.1.2.1
      have hBVU : BV i ⊆ st.U_cur i := fun v hv => st.hCoverU i (Finset.mem_union_left _ hv)
      exact hdisjU.mono_right hBVU
  hCoverU := by
    intro i v hv
    rcases Finset.mem_union.mp hv with hvBV | hvM
    · exact Finset.mem_union_left _ (st.hCoverU i (Finset.mem_union_left _ hvBV))
    · rcases Finset.mem_biUnion.mp hvM with ⟨a, ha, hva⟩
      rcases Finset.mem_union.mp ha with haM | haA
      · exact Finset.mem_union_left _
          (st.hCoverU i (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, haM, hva⟩)))
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, haA, hva⟩))
  hListDisj := by
    intro a _ i hi
    exact (Finset.mem_filter.mp hi).2.1
  hPartH := by
    intro a
    rcases st.hPartH a with haH | haPh | ⟨i, haM⟩
    · by_cases hkeep : ∃ i : Fin D, keep E BV st x a i
      · rcases hkeep with ⟨i, hi⟩
        exact Or.inr (Or.inr ⟨i, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haH, hi⟩)⟩)
      · push_neg at hkeep
        cases hph : phB x a
        · exact Or.inl (Finset.mem_filter.mpr ⟨haH, hph, hkeep⟩)
        · exact Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haH, hph, hkeep⟩)))
    · exact Or.inr (Or.inl (Finset.mem_union_left _ haPh))
    · exact Or.inr (Or.inr ⟨i, Finset.mem_union_left _ haM⟩)
  hDisjHPh := by
    rw [Finset.disjoint_left]
    intro a haH haPh
    have haH' := Finset.mem_filter.mp haH
    rcases Finset.mem_union.mp haPh with haOld | haNew
    · exact Finset.disjoint_left.mp st.hDisjHPh haH'.1 haOld
    · have h1 := (Finset.mem_filter.mp haNew).2.1
      have h2 := haH'.2.1
      rw [h1] at h2
      exact Bool.noConfusion h2
  hDisjHM := by
    intro i
    rw [Finset.disjoint_left]
    intro a haH haM
    have haH' := Finset.mem_filter.mp haH
    rcases Finset.mem_union.mp haM with haOld | haNew
    · exact Finset.disjoint_left.mp (st.hDisjHM i) haH'.1 haOld
    · exact haH'.2.2 i (Finset.mem_filter.mp haNew).2
  hDisjPhM := by
    intro i
    rw [Finset.disjoint_left]
    intro a haPh haM
    rcases Finset.mem_union.mp haPh with haPhOld | haPhNew <;>
      rcases Finset.mem_union.mp haM with haMOld | haMNew
    · exact Finset.disjoint_left.mp (st.hDisjPhM i) haPhOld haMOld
    · exact Finset.disjoint_left.mp st.hDisjHPh (Finset.mem_filter.mp haMNew).1 haPhOld
    · exact Finset.disjoint_left.mp (st.hDisjHM i) (Finset.mem_filter.mp haPhNew).1 haMOld
    · exact (Finset.mem_filter.mp haPhNew).2.2 i (Finset.mem_filter.mp haMNew).2

end StepConstruction

section AnalyticBounds

/-- Bernoulli's inequality: `1 - d * p ≤ (1 - p) ^ d` for `0 ≤ p ≤ 1`. -/
lemma one_sub_mul_le_pow {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * p ≤ (1 - p) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 - (d : ℝ) * p) * (1 - p) ≤ (1 - p) ^ d * (1 - p) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 1 - ((d : ℝ) + 1) * p ≤ (1 - (d : ℝ) * p) * (1 - p) := by
      have hdp : 0 ≤ (d : ℝ) * p ^ 2 := by positivity
      linarith [show (1 - (d : ℝ) * p) * (1 - p) = 1 - ((d : ℝ) + 1) * p + (d : ℝ) * p ^ 2 by ring]
    exact le_trans h2 h1

/-- Quadratic upper bound: `(1 - p) ^ d ≤ 1 - d * p + (d * p) ^ 2` for `0 ≤ p ≤ 1`. -/
lemma pow_one_sub_le_quad {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    (1 - p) ^ d ≤ 1 - (d : ℝ) * p + ((d : ℝ) * p) ^ 2 := by
  have hexp1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p); linarith
  have hpow : (1 - p) ^ d ≤ Real.exp (-((d : ℝ) * p)) := by
    calc (1 - p) ^ d ≤ (Real.exp (-p)) ^ d := pow_le_pow_left₀ (by linarith) hexp1 d
      _ = Real.exp ((d : ℝ) * (-p)) := (Real.exp_nat_mul (-p) d).symm
      _ = Real.exp (-((d : ℝ) * p)) := by congr 1; ring
  by_cases hdp : (d : ℝ) * p ≤ 1
  · have habs : |-((d : ℝ) * p)| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]; exact hdp
    have hquad := Real.abs_exp_sub_one_sub_id_le habs
    have hle := le_abs_self (Real.exp (-((d : ℝ) * p)) - 1 - (-((d : ℝ) * p)))
    have hsq : (-((d : ℝ) * p)) ^ 2 = ((d : ℝ) * p) ^ 2 := neg_sq _
    linarith
  · push_neg at hdp
    have h1 : (1 - p) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith

/-- If `0 < η ≤ 1/2` and `0 ≤ p ≤ 1` and `(d : ℝ) * p ≤ η`, then
`q := 1 - (1 - η) / (1 - p)^d` satisfies `0 ≤ q ≤ 1` and
`(1 - q) * (1 - p)^d = 1 - η`. -/
lemma deficit_prob_props {η p : ℝ} {d : ℕ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hdp : (d : ℝ) * p ≤ η) :
    let q := 1 - (1 - η) / (1 - p) ^ d
    0 ≤ q ∧ q ≤ 1 ∧ (1 - q) * (1 - p) ^ d = 1 - η ∧
      q ≤ 2 * (η - (d : ℝ) * p + η ^ 2) := by
  intro q
  have h1p_pos : 0 < 1 - p := by linarith
  have hpow_pos : 0 < (1 - p) ^ d := pow_pos h1p_pos d
  have hpow_ge : 1 - η ≤ (1 - p) ^ d := by
    have := one_sub_mul_le_pow hp0 hp1.le d
    linarith
  have hdiv_le1 : (1 - η) / (1 - p) ^ d ≤ 1 := (div_le_one hpow_pos).mpr hpow_ge
  have hdiv_nonneg : 0 ≤ (1 - η) / (1 - p) ^ d := div_nonneg (by linarith) hpow_pos.le
  refine ⟨by dsimp only [q]; linarith, by dsimp only [q]; linarith, ?_, ?_⟩
  · dsimp only [q]
    have h1 : 1 - (1 - (1 - η) / (1 - p) ^ d) = (1 - η) / (1 - p) ^ d := by ring
    rw [h1, div_mul_cancel₀ _ hpow_pos.ne']
  · dsimp only [q]
    have hq_eq : 1 - (1 - η) / (1 - p) ^ d = ((1 - p) ^ d - (1 - η)) / (1 - p) ^ d := by
      field_simp [hpow_pos.ne']
    rw [hq_eq]
    have hnum : (1 - p) ^ d - (1 - η) ≤ η - (d : ℝ) * p + η ^ 2 := by
      have hquad := pow_one_sub_le_quad hp0 hp1.le d
      have hsq : ((d : ℝ) * p) ^ 2 ≤ η ^ 2 := by
        nlinarith [mul_nonneg (Nat.cast_nonneg d) hp0]
      linarith
    have hden_ge : (1 : ℝ) / 2 ≤ (1 - p) ^ d := by linarith
    have hnum0 : 0 ≤ η - (d : ℝ) * p + η ^ 2 := by
      have : 0 ≤ η ^ 2 := sq_nonneg η
      linarith
    calc ((1 - p) ^ d - (1 - η)) / (1 - p) ^ d
        ≤ (η - (d : ℝ) * p + η ^ 2) / (1 - p) ^ d :=
          div_le_div_of_nonneg_right hnum hpow_pos.le
      _ ≤ (η - (d : ℝ) * p + η ^ 2) / (1 / 2) :=
          div_le_div_of_nonneg_left hnum0 (by norm_num) hden_ge
      _ = 2 * (η - (d : ℝ) * p + η ^ 2) := by ring

/-- Tighter upper bound on `q = 1 - (1 - η) / (1 - p)^d` when `η ≤ 1 / 11`. -/
lemma deficit_prob_le_tight {η p : ℝ} {d : ℕ}
    (_hη0 : 0 < η) (hη1 : η ≤ 1 / 11) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hdp : (d : ℝ) * p ≤ η) :
    1 - (1 - η) / (1 - p) ^ d ≤ (11 / 10 : ℝ) * (η - (d : ℝ) * p + η ^ 2) := by
  have h1p_pos : 0 < 1 - p := by linarith
  have hpow_pos : 0 < (1 - p) ^ d := pow_pos h1p_pos d
  have hpow_ge : 1 - η ≤ (1 - p) ^ d := by
    have := one_sub_mul_le_pow hp0 hp1.le d
    linarith
  have hq_eq : 1 - (1 - η) / (1 - p) ^ d = ((1 - p) ^ d - (1 - η)) / (1 - p) ^ d := by
    field_simp [hpow_pos.ne']
  rw [hq_eq]
  have hnum : (1 - p) ^ d - (1 - η) ≤ η - (d : ℝ) * p + η ^ 2 := by
    have hquad := pow_one_sub_le_quad hp0 hp1.le d
    have hsq : ((d : ℝ) * p) ^ 2 ≤ η ^ 2 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg d) hp0]
    linarith
  have hden_ge : (10 : ℝ) / 11 ≤ (1 - p) ^ d := by linarith
  have hnum0 : 0 ≤ η - (d : ℝ) * p + η ^ 2 := by
    have : 0 ≤ η ^ 2 := sq_nonneg η
    linarith
  calc ((1 - p) ^ d - (1 - η)) / (1 - p) ^ d
      ≤ (η - (d : ℝ) * p + η ^ 2) / (1 - p) ^ d :=
        div_le_div_of_nonneg_right hnum hpow_pos.le
    _ ≤ (η - (d : ℝ) * p + η ^ 2) / (10 / 11) :=
        div_le_div_of_nonneg_left hnum0 (by norm_num) hden_ge
    _ = (11 / 10 : ℝ) * (η - (d : ℝ) * p + η ^ 2) := by ring

/-- Upper bound on `(1 - p)^(-k) - 1 ≤ 2 * k * p` when `k * p ≤ 1 / 2`. -/
lemma inv_pow_one_sub_le {p : ℝ} {k : ℕ} (hp0 : 0 ≤ p) (hkp : (k : ℝ) * p ≤ 1 / 2) :
    1 / (1 - p) ^ k ≤ 1 + 2 * (k : ℝ) * p := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk0)
    have hp1 : p ≤ 1 := by nlinarith
    have h1p_ge : 1 - (k : ℝ) * p ≤ (1 - p) ^ k := one_sub_mul_le_pow hp0 hp1 k
    have h12 : (1 : ℝ) / 2 ≤ (1 - p) ^ k := by linarith
    have hpow_pos : 0 < (1 - p) ^ k := by linarith
    rw [div_le_iff₀ hpow_pos]
    have hmul : (1 + 2 * (k : ℝ) * p) * (1 - (k : ℝ) * p) ≤ (1 + 2 * (k : ℝ) * p) * (1 - p) ^ k :=
      mul_le_mul_of_nonneg_left h1p_ge (by positivity)
    have hquad : 1 ≤ (1 + 2 * (k : ℝ) * p) * (1 - (k : ℝ) * p) := by
      have : (1 + 2 * (k : ℝ) * p) * (1 - (k : ℝ) * p) =
          1 + (k : ℝ) * p * (1 - 2 * ((k : ℝ) * p)) := by ring
      rw [this]
      have h1 : 0 ≤ (k : ℝ) * p := mul_nonneg (Nat.cast_nonneg k) hp0
      have h2 : 0 ≤ 1 - 2 * ((k : ℝ) * p) := by linarith
      nlinarith
    exact le_trans hquad hmul

end AnalyticBounds

end ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepModel
