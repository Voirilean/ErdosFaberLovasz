import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepModel
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepAct
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepActConc

/-!
# Conflict Tail Bounds (Part 1: C1 and C2) for the Rödl Nibble Step

Proves exponential upper-tail bounds for the conflict corrections:
* **(C1)** `|(U_act x i \ (nextState x).U_cur i)| ≤ 20 * r^2 * η^2 * n`,
* **(C2)** `|((nextState x).H_cur \ H_act x).filter (w ∈ E ·)| ≤ 20 * r^2 * η^2 * D0`,

together with reusable coordinate-level `prodProb_upper_tail_coord`,
`prodExp_bit_true`, and the `h2` second-moment expectation lemmas.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf1

open scoped BigOperators
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepModel
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepAct
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepActConc

section CommonHelpers

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

/-- The 2-Lipschitz threshold-at-2 function `h2(d) = if 2 ≤ d then d else 0`. -/
def h2 (d : ℕ) : ℝ := if 2 ≤ d then (d : ℝ) else 0

lemma h2_nonneg (d : ℕ) : 0 ≤ h2 d := by
  unfold h2; split_ifs <;> positivity

lemma h2_abs_sub_le_two {d1 d2 : ℕ} (h : (d1 ≤ d2 + 1) ∧ (d2 ≤ d1 + 1)) :
    |h2 d1 - h2 d2| ≤ 2 := by
  unfold h2
  rcases h with ⟨h1, h2'⟩
  have hd12 : (d1 : ℝ) ≤ (d2 : ℝ) + 1 := by exact_mod_cast h1
  have hd21 : (d2 : ℝ) ≤ (d1 : ℝ) + 1 := by exact_mod_cast h2'
  split_ifs with ha hb
  · rw [abs_le]; constructor <;> linarith
  · have : d1 ≤ 2 := by omega
    have : (d1 : ℝ) ≤ 2 := by exact_mod_cast this
    have : (0 : ℝ) ≤ (d1 : ℝ) := Nat.cast_nonneg d1
    rw [abs_le]; constructor <;> linarith
  · have : d2 ≤ 2 := by omega
    have : (d2 : ℝ) ≤ 2 := by exact_mod_cast this
    have : (0 : ℝ) ≤ (d2 : ℝ) := Nat.cast_nonneg d2
    rw [abs_le]; constructor <;> linarith
  · simp

/-- Expectation of a single Bernoulli indicator `I(x k = true)`. -/
lemma prodExp_bit_true {N : ℕ} {p : Fin N → ℝ} (k : Fin N) :
    prodExp p (fun x => if x k = true then (1 : ℝ) else 0) = p k := by
  rw [← prodProb_eq_prodExp_ite]
  have hcyl := prodProb_cylinder p {k} ∅ (Finset.disjoint_empty_right _)
  simp only [Finset.mem_singleton, forall_eq, Finset.not_mem_empty, false_implies,
    implies_true, and_true, Finset.prod_singleton, Finset.prod_empty, mul_one] at hcyl
  exact hcyl

/-- Expectation of `I(x k = true ∧ x l = true)` for distinct coordinates `k ≠ l`. -/
lemma prodExp_and_pair {N : ℕ} {p : Fin N → ℝ} {k l : Fin N} (hkl : k ≠ l) :
    prodExp p (fun x => if x k = true ∧ x l = true then (1 : ℝ) else 0) = p k * p l := by
  rw [← prodProb_eq_prodExp_ite]
  have hcyl := prodProb_cylinder p {k, l} ∅ (Finset.disjoint_empty_right _)
  have heq : prodProb p (fun x => x k = true ∧ x l = true) =
      prodProb p (fun x => (∀ j ∈ ({k, l} : Finset (Fin N)), x j = true) ∧
        (∀ j ∈ (∅ : Finset (Fin N)), x j = false)) :=
    StepAct.prodProb_congr p fun x => by simp
  rw [heq, hcyl, Finset.prod_pair hkl, Finset.prod_empty, mul_one]

/-- Weighted second-moment expectation bound:
`E[1[|S_on| ≥ 2] * ∑_{k ∈ S_on} w k] ≤ (∑_{k ∈ S} w k * p k) * (∑_{l ∈ S} p l)`. -/
lemma prodExp_weighted_ge2_le {N : ℕ} {p : Fin N → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (S : Finset (Fin N)) (w : Fin N → ℝ) (hw0 : ∀ k ∈ S, 0 ≤ w k) :
    prodExp p (fun x =>
        if 2 ≤ (S.filter (fun k => x k = true)).card
        then ∑ k ∈ S.filter (fun k => x k = true), w k else 0) ≤
      (∑ k ∈ S, w k * p k) * (∑ l ∈ S, p l) := by
  have hpt : ∀ x : Fin N → Bool,
      (if 2 ≤ (S.filter (fun k => x k = true)).card
        then ∑ k ∈ S.filter (fun k => x k = true), w k else 0) ≤
      ∑ k ∈ S, ∑ l ∈ S,
        if k ≠ l then w k * (if x k = true ∧ x l = true then (1 : ℝ) else 0) else 0 := by
    intro x
    by_cases h2c : 2 ≤ (S.filter (fun k => x k = true)).card
    · rw [if_pos h2c, Finset.sum_filter]
      refine Finset.sum_le_sum fun k hk => ?_
      by_cases hxk : x k = true
      · rw [if_pos hxk]
        have hex : ∃ l ∈ S, l ≠ k ∧ x l = true := by
          have hcard_pos : 0 < ((S.filter (fun j => x j = true)).erase k).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hk, hxk⟩)]
            omega
          obtain ⟨l, hl⟩ := Finset.card_pos.mp hcard_pos
          rcases Finset.mem_erase.mp hl with ⟨hlk, hlf⟩
          rcases Finset.mem_filter.mp hlf with ⟨hlS, hxl⟩
          exact ⟨l, hlS, hlk, hxl⟩
        rcases hex with ⟨l0, hl0S, hl0k, hxl0⟩
        have hterm_nn : ∀ l ∈ S,
            0 ≤ (if k ≠ l then w k * (if x k = true ∧ x l = true then (1 : ℝ) else 0) else 0) := by
          intro l _; split_ifs
          · exact mul_nonneg (hw0 k hk) (by norm_num)
          · exact mul_nonneg (hw0 k hk) (by norm_num)
          · exact le_rfl
        have hle := Finset.single_le_sum hterm_nn hl0S
        rw [if_pos hl0k.symm, if_pos ⟨hxk, hxl0⟩, mul_one] at hle
        exact hle
      · rw [if_neg hxk]
        refine Finset.sum_nonneg fun l _ => ?_
        split_ifs
        · exact mul_nonneg (hw0 k hk) (by norm_num)
        · exact mul_nonneg (hw0 k hk) (by norm_num)
        · exact le_rfl
    · rw [if_neg h2c]
      refine Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun l _ => ?_
      split_ifs
      · exact mul_nonneg (hw0 k hk) (by norm_num)
      · exact mul_nonneg (hw0 k hk) (by norm_num)
      · exact le_rfl
  calc prodExp p (fun x =>
          if 2 ≤ (S.filter (fun k => x k = true)).card
          then ∑ k ∈ S.filter (fun k => x k = true), w k else 0)
      ≤ prodExp p (fun x => ∑ k ∈ S, ∑ l ∈ S,
          if k ≠ l then w k * (if x k = true ∧ x l = true then (1 : ℝ) else 0) else 0) :=
        prodExp_mono hp0 hp1 hpt
    _ = ∑ k ∈ S, ∑ l ∈ S, prodExp p (fun x =>
          if k ≠ l then w k * (if x k = true ∧ x l = true then (1 : ℝ) else 0) else 0) := by
        rw [prodExp_sum]
        refine Finset.sum_congr rfl fun k _ => prodExp_sum p S _
    _ = ∑ k ∈ S, ∑ l ∈ S, (if k ≠ l then w k * (p k * p l) else 0) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        by_cases hkl : k ≠ l
        · simp_rw [if_pos hkl]
          rw [prodExp_mul_left, prodExp_and_pair hkl]
        · simp_rw [if_neg hkl]
          exact prodExp_const p 0
    _ ≤ ∑ k ∈ S, ∑ l ∈ S, w k * (p k * p l) := by
        refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l _ => ?_
        by_cases hkl : k ≠ l
        · rw [if_pos hkl]
        · rw [if_neg hkl]
          exact mul_nonneg (hw0 k hk) (mul_nonneg (hp0 k) (hp0 l))
    _ = (∑ k ∈ S, w k * p k) * (∑ l ∈ S, p l) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring

/-- Unweighted `h2` expectation bound: `E[h2(|S_on|)] ≤ (∑_{k ∈ S} p k)^2`. -/
lemma prodExp_h2_le {N : ℕ} {p : Fin N → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (S : Finset (Fin N)) :
    prodExp p (fun x => h2 ((S.filter (fun k => x k = true)).card)) ≤ (∑ k ∈ S, p k) ^ 2 := by
  have h := prodExp_weighted_ge2_le hp0 hp1 S (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
  simpa [h2, sq] using h

omit [DecidableEq V] in
/-- Coordinate-indexed version of `prodProb_upper_tail` with explicit bounds `μ_ub` and `V_ub`. -/
theorem prodProb_upper_tail_coord_of_bounds
    {p : Fin (Fintype.card (Coord V m D)) → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (f : (Fin (Fintype.card (Coord V m D)) → Bool) → ℝ)
    (c : Coord V m D → ℝ) (C : ℝ)
    (hC : ∀ u, c u ≤ C) (hC0 : 0 ≤ C)
    (hlip : ∀ (x : Fin (Fintype.card (Coord V m D)) → Bool) (u : Coord V m D),
      |f (Function.update x (coordEquivFin V m D u) true) -
       f (Function.update x (coordEquivFin V m D u) false)| ≤ c u)
    {μ_ub V_ub t : ℝ} (ht : 0 < t) (hμ : prodExp p f ≤ μ_ub)
    (hV : ∑ u : Coord V m D, p (coordEquivFin V m D u) * (c u) ^ 2 ≤ V_ub)
    (hden_pos : 0 < 4 * (∑ u : Coord V m D, p (coordEquivFin V m D u) * (c u) ^ 2) + 2 * C * t) :
    prodProb p (fun x => f x > μ_ub + t) ≤
      Real.exp (-(t ^ 2 / (4 * V_ub + 2 * C * t))) := by
  let c' : Fin (Fintype.card (Coord V m D)) → ℝ := fun k => c ((coordEquivFin V m D).symm k)
  have hV_eq : (∑ k : Fin (Fintype.card (Coord V m D)), p k * (c' k) ^ 2) =
      ∑ u : Coord V m D, p (coordEquivFin V m D u) * (c u) ^ 2 := by
    rw [← Equiv.sum_comp (coordEquivFin V m D)]
    refine Finset.sum_congr rfl fun u _ => by simp [c']
  have hmono : prodProb p (fun x => f x > μ_ub + t) ≤
      prodProb p (fun x => f x - prodExp p f > t) :=
    Conc.prodProb_mono hp0 hp1 fun x hx => by linarith
  have htail := prodProb_upper_tail p hp0 hp1 f c' C (fun k => hC _) hC0
    (fun x k => by simpa [c'] using hlip x ((coordEquivFin V m D).symm k)) t ht
  rw [hV_eq] at htail
  refine le_trans hmono (le_trans htail ?_)
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg t) hden_pos (by linarith)

/-- Sum of `pAct` over all active pairs `(a, i)` in colour `i` is at most `η * n`. -/
lemma sum_act_col_mul_pAct_le {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (i : Fin D) :
    ((st.H_cur.filter (fun a => i ∈ st.L_cur a)).card : ℝ) * pAct r η D0 t ε_t ≤
      η * (Fintype.card V : ℝ) := by
  have hsub : st.H_cur.filter (fun a => i ∈ st.L_cur a) ⊆
      (Finset.univ : Finset V).biUnion (fun u => st.H_cur.filter (fun a => u ∈ E a ∧ i ∈ st.L_cur a)) := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    obtain ⟨u, hu⟩ := ctx.hlin.1 a
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_filter.mpr ⟨ha'.1, hu, ha'.2⟩⟩
  have hcard_r : ((st.H_cur.filter (fun a => i ∈ st.L_cur a)).card : ℝ) ≤
      ∑ u : V, (availDeg E st.H_cur st.L_cur u i : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  calc ((st.H_cur.filter (fun a => i ∈ st.L_cur a)).card : ℝ) * pAct r η D0 t ε_t
      ≤ (∑ u : V, (availDeg E st.H_cur st.L_cur u i : ℝ)) * pAct r η D0 t ε_t :=
        mul_le_mul_of_nonneg_right hcard_r (pAct_pos ctx).le
    _ = ∑ u : V, (availDeg E st.H_cur st.L_cur u i : ℝ) * pAct r η D0 t ε_t := Finset.sum_mul _ _ _
    _ ≤ ∑ _u : V, η := by
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hu : u ∈ st.U_cur i
        · have hzero : availDeg E st.H_cur st.L_cur u i = 0 := by
            unfold availDeg
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro a ha ⟨hua, hia⟩
            exact Finset.disjoint_left.mp (st.hListDisj a ha i hia) hua hu
          simp [hzero, ctx.hη0.le]
        · exact availDeg_mul_pAct_le ctx i u hu
    _ = η * (Fintype.card V : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Number of active colours for edge `a`. -/
noncomputable def colActCard (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (x : Fin (Fintype.card (Coord V m D)) → Bool) (a : Fin m) : ℕ :=
  ((st.L_cur a).filter (fun i => actOn E BV st x a i)).card

/-- Number of active edges incident to vertex `u` in colour `i`. -/
noncomputable def degActCard (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (x : Fin (Fintype.card (Coord V m D)) → Bool) (u : V) (i : Fin D) : ℕ :=
  (st.H_cur.filter (fun a => u ∈ E a ∧ actOn E BV st x a i)).card

lemma two_le_colActCard_of_edge_conflict {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {st : NibbleState E BV} {x : Fin (Fintype.card (Coord V m D)) → Bool}
    {a : Fin m} {i j : Fin D} (hi : actOn E BV st x a i) (hj : actOn E BV st x a j)
    (hji : j ≠ i) : 2 ≤ colActCard E BV st x a := by
  unfold colActCard
  have hsub : ({i, j} : Finset (Fin D)) ⊆ (st.L_cur a).filter (fun k => actOn E BV st x a k) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hi.2.1, hi⟩
    · exact Finset.mem_filter.mpr ⟨hj.2.1, hj⟩
  calc 2 = ({i, j} : Finset (Fin D)).card := (Finset.card_pair hji.symm).symm
    _ ≤ ((st.L_cur a).filter (fun k => actOn E BV st x a k)).card := Finset.card_le_card hsub

lemma two_le_degActCard_of_vert_conflict {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {st : NibbleState E BV} {x : Fin (Fintype.card (Coord V m D)) → Bool}
    {a b : Fin m} {u : V} {i : Fin D} (hab : b ≠ a)
    (hua : u ∈ E a) (hub : u ∈ E b)
    (ha : actOn E BV st x a i) (hb : actOn E BV st x b i) :
    2 ≤ degActCard E BV st x u i := by
  unfold degActCard
  have hsub : ({a, b} : Finset (Fin m)) ⊆ st.H_cur.filter (fun e => u ∈ E e ∧ actOn E BV st x e i) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha.1, hua, ha⟩
    · exact Finset.mem_filter.mpr ⟨hb.1, hub, hb⟩
  calc 2 = ({a, b} : Finset (Fin m)).card := (Finset.card_pair hab.symm).symm
    _ ≤ (st.H_cur.filter (fun e => u ∈ E e ∧ actOn E BV st x e i)).card := Finset.card_le_card hsub

lemma colActCard_update_of_ne {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {st : NibbleState E BV} (x : Fin (Fintype.card (Coord V m D)) → Bool)
    (a : Fin m) (u : Coord V m D) (b : Bool)
    (hu : ∀ j ∈ st.L_cur a, u ≠ .act a j) :
    colActCard E BV st (Function.update x (coordEquivFin V m D u) b) a = colActCard E BV st x a := by
  unfold colActCard
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  have hne : coordEquivFin V m D (.act a j) ≠ coordEquivFin V m D u :=
    fun h => hu j hj ((coordEquivFin V m D).injective h).symm
  simp [actOn, actB, Function.update_of_ne hne]

lemma degActCard_update_of_ne {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {st : NibbleState E BV} (x : Fin (Fintype.card (Coord V m D)) → Bool)
    (u : V) (i : Fin D) (c : Coord V m D) (b : Bool)
    (hc : ∀ a ∈ st.H_cur, u ∈ E a → i ∈ st.L_cur a → c ≠ .act a i) :
    degActCard E BV st (Function.update x (coordEquivFin V m D c) b) u i = degActCard E BV st x u i := by
  unfold degActCard
  congr 1
  refine Finset.filter_congr fun a ha => ?_
  by_cases hua : u ∈ E a
  · by_cases hia : i ∈ st.L_cur a
    · have hne : coordEquivFin V m D (.act a i) ≠ coordEquivFin V m D c :=
        fun h => hc a ha hua hia ((coordEquivFin V m D).injective h).symm
      simp [hua, hia, actOn, actB, Function.update_of_ne hne]
    · simp [hua, hia, actOn]
  · simp [hua]

lemma degActCard_update_diff_le_one {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {st : NibbleState E BV} (x : Fin (Fintype.card (Coord V m D)) → Bool)
    (u : V) (a : Fin m) (i : Fin D) :
    degActCard E BV st (Function.update x (coordEquivFin V m D (.act a i)) true) u i ≤
      degActCard E BV st (Function.update x (coordEquivFin V m D (.act a i)) false) u i + 1 ∧
    degActCard E BV st (Function.update x (coordEquivFin V m D (.act a i)) false) u i ≤
      degActCard E BV st (Function.update x (coordEquivFin V m D (.act a i)) true) u i + 1 := by
  let xT := Function.update x (coordEquivFin V m D (.act a i)) true
  let xF := Function.update x (coordEquivFin V m D (.act a i)) false
  have hdiff : ∀ e ∈ st.H_cur, e ≠ a → (actOn E BV st xT e i ↔ actOn E BV st xF e i) := by
    intro e _ hea
    have hne : coordEquivFin V m D (.act e i) ≠ coordEquivFin V m D (.act a i) := by
      intro h; exact hea (by injection ((coordEquivFin V m D).injective h))
    simp [xT, xF, actOn, actB, Function.update_of_ne hne]
  have hsub1 : st.H_cur.filter (fun e => u ∈ E e ∧ actOn E BV st xT e i) ⊆
      insert a (st.H_cur.filter (fun e => u ∈ E e ∧ actOn E BV st xF e i)) := by
    intro e he
    by_cases hea : e = a
    · subst hea; exact Finset.mem_insert_self _ _
    · rcases Finset.mem_filter.mp he with ⟨heH, hue, heT⟩
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨heH, hue, (hdiff e heH hea).mp heT⟩)
  have hsub2 : st.H_cur.filter (fun e => u ∈ E e ∧ actOn E BV st xF e i) ⊆
      insert a (st.H_cur.filter (fun e => u ∈ E e ∧ actOn E BV st xT e i)) := by
    intro e he
    by_cases hea : e = a
    · subst hea; exact Finset.mem_insert_self _ _
    · rcases Finset.mem_filter.mp he with ⟨heH, hue, heF⟩
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨heH, hue, (hdiff e heH hea).mpr heF⟩)
  exact ⟨le_trans (Finset.card_le_card hsub1) (Finset.card_insert_le _ _),
         le_trans (Finset.card_le_card hsub2) (Finset.card_insert_le _ _)⟩

end CommonHelpers

/-! ## (C1): Conflict Bound on Uncovered Vertices `U_act x i \ (nextState x).U_cur i` -/

section ConfC1

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

noncomputable def confC1EdgeCount (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (x : Fin (Fintype.card (Coord V m D)) → Bool) (i : Fin D) : ℝ :=
  ((st.H_cur.filter (fun a => actOn E BV st x a i ∧
      ∃ j ∈ st.L_cur a, j ≠ i ∧ actOn E BV st x a j)).card : ℝ)

noncomputable def confC1VertCount (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (x : Fin (Fintype.card (Coord V m D)) → Bool) (i : Fin D) : ℝ :=
  ∑ u : V, h2 (degActCard E BV st x u i)

lemma card_U_act_sdiff_next_le {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (x : Fin (Fintype.card (Coord V m D)) → Bool) (i : Fin D) :
    ((U_act E BV st x i \ (nextState E BV st x).U_cur i).card : ℝ) ≤
      (r : ℝ) * confC1EdgeCount E BV st x i + (r : ℝ) * confC1VertCount E BV st x i := by
  let A_edge := st.H_cur.filter (fun a => actOn E BV st x a i ∧
      ∃ j ∈ st.L_cur a, j ≠ i ∧ actOn E BV st x a j)
  let A_vert := st.H_cur.filter (fun a => actOn E BV st x a i ∧
      ∃ b ∈ st.H_cur, b ≠ a ∧ (E a ∩ E b).Nonempty ∧ actOn E BV st x b i)
  have hsub : U_act E BV st x i \ (nextState E BV st x).U_cur i ⊆
      A_edge.biUnion E ∪ A_vert.biUnion E := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv_act, hv_not_next⟩
    have hv_not_U : v ∉ st.U_cur i := fun h => hv_not_next (Finset.mem_union_left _ h)
    have hv_not_dum : dumB x v i ≠ true := by
      intro hd
      apply hv_not_next
      exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not_U⟩, hd⟩))
    simp only [U_act, Finset.mem_union, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_univ, true_and] at hv_act
    rcases hv_act with hU | ⟨_, hd | ⟨a, haH, hva, hact⟩⟩
    · exact absurd hU hv_not_U
    · exact absurd hd hv_not_dum
    · have hnot_keep : ¬ keep E BV st x a i := by
        intro hk
        apply hv_not_next
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨haH, hk⟩, hva⟩))
      have hconf : conflict E BV st x a i := by
        by_contra hnc; exact hnot_keep ⟨hact, hnc⟩
      rcases hconf with hedge | hvert
      · exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨haH, hact, hedge⟩, hva⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨haH, hact, hvert⟩, hva⟩)
  have hcard1 : (A_edge.biUnion E).card ≤ r * A_edge.card := by
    calc (A_edge.biUnion E).card ≤ ∑ a ∈ A_edge, (E a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ A_edge, r := Finset.sum_le_sum fun a _ => ctx.hcard a
      _ = r * A_edge.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard2 : (A_vert.biUnion E).card ≤ r * A_vert.card := by
    calc (A_vert.biUnion E).card ≤ ∑ a ∈ A_vert, (E a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ A_vert, r := Finset.sum_le_sum fun a _ => ctx.hcard a
      _ = r * A_vert.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hAvert_sub : A_vert ⊆
      ((Finset.univ : Finset V).filter (fun u => 2 ≤ degActCard E BV st x u i)).biUnion
        (fun u => st.H_cur.filter (fun a => u ∈ E a ∧ actOn E BV st x a i)) := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haH, ha_act, b, _, hba, ⟨u, hu⟩, hb_act⟩
    rcases Finset.mem_inter.mp hu with ⟨hua, hub⟩
    exact Finset.mem_biUnion.mpr ⟨u,
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, two_le_degActCard_of_vert_conflict hba hua hub ha_act hb_act⟩,
      Finset.mem_filter.mpr ⟨haH, hua, ha_act⟩⟩
  have hAvert_le : (A_vert.card : ℝ) ≤ confC1VertCount E BV st x i := by
    have hnat : A_vert.card ≤
        ∑ u ∈ (Finset.univ : Finset V).filter (fun u => 2 ≤ degActCard E BV st x u i),
          degActCard E BV st x u i :=
      le_trans (Finset.card_le_card hAvert_sub) Finset.card_biUnion_le
    have hr' : (A_vert.card : ℝ) ≤
        ∑ u ∈ (Finset.univ : Finset V).filter (fun u => 2 ≤ degActCard E BV st x u i),
          (degActCard E BV st x u i : ℝ) := by exact_mod_cast hnat
    rw [Finset.sum_filter] at hr'
    exact hr'
  have htot_r : ((U_act E BV st x i \ (nextState E BV st x).U_cur i).card : ℝ) ≤
      (r : ℝ) * (A_edge.card : ℝ) + (r : ℝ) * (A_vert.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hcard1 hcard2))
  exact le_trans htot_r (add_le_add le_rfl (mul_le_mul_of_nonneg_left hAvert_le (Nat.cast_nonneg r)))

lemma prodProb_confC1Edge_gt {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (i : Fin D) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => confC1EdgeCount E BV st x i > 10 * (r : ℝ) * η ^ 2 * (Fintype.card V : ℝ)) ≤
      Real.exp (-(η * (Fintype.card V : ℝ) / 4)) +
      Real.exp (-((r : ℝ) * η ^ 2 * (Fintype.card V : ℝ))) := by
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  let p := pAct r η D0 t ε_t
  let n : ℝ := (Fintype.card V : ℝ)
  have hp0 := pVec_nonneg ctx
  have hp1 := pVec_le_one ctx
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  have hn_pos : 0 < n := cardV_pos ctx
  have hη0 := ctx.hη0
  let Ai_all : Finset (Fin m) := st.H_cur.filter (fun a => i ∈ st.L_cur a)
  let S1 : Finset (Fin (Fintype.card (Coord V m D))) :=
    Ai_all.image (fun a => coordEquivFin V m D (.act a i))
  let Good1 : (Fin (Fintype.card (Coord V m D)) → Bool) → Prop :=
    fun x0 => ((S1.filter (fun k => x0 k = true)).card : ℝ) ≤ 3 * η * n
  have hinj_i : Function.Injective (fun a : Fin m => coordEquivFin V m D (.act a i)) := by
    intro a1 a2 h; have h' := (coordEquivFin V m D).injective h; injection h'
  have hcond_le := prodProb_cond_le hp0 hp1 S1 Good1
    (fun x => confC1EdgeCount E BV st x i > 10 * (r : ℝ) * η ^ 2 * n)
    (Real.exp_nonneg _)
    (by
      intro x0 hgood1
      let pc := pCond pv S1 x0
      have hpc0 := pCond_nonneg hp0 S1 x0
      have hpc1 := pCond_le_one hp1 S1 x0
      let A0 : Finset (Fin m) := Ai_all.filter (fun a => actB x0 a i = true)
      have hA0_le : (A0.card : ℝ) ≤ 3 * η * n := by
        have hnat : A0.card = (S1.filter (fun k => x0 k = true)).card := by
          rw [← Finset.card_image_of_injective A0 hinj_i]
          congr 1; ext k
          simp only [Finset.mem_image, Finset.mem_filter, S1, A0, actB]
          constructor
          · rintro ⟨a, ⟨ha, hxa⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hxa⟩
          · rintro ⟨⟨a, ha, rfl⟩, hxa⟩; exact ⟨a, ⟨ha, hxa⟩, rfl⟩
        have hcard : (A0.card : ℝ) = ((S1.filter (fun k => x0 k = true)).card : ℝ) := by exact_mod_cast hnat
        rw [hcard]; exact hgood1
      let f0 : (Fin (Fintype.card (Coord V m D)) → Bool) → ℝ := fun x =>
        ((A0.filter (fun a => ∃ j ∈ st.L_cur a, j ≠ i ∧ actOn E BV st x a j)).card : ℝ)
      have heq_prob : prodProb pc (fun x => confC1EdgeCount E BV st x i > 10 * (r : ℝ) * η ^ 2 * n) =
          prodProb pc (fun x => f0 x > 10 * (r : ℝ) * η ^ 2 * n) := by
        rw [prodProb_eq_prodExp_ite, prodProb_eq_prodExp_ite]
        refine prodExp_pCond_congr pv S1 x0 _ _ fun x hx => ?_
        have hset : st.H_cur.filter (fun a => actOn E BV st x a i ∧
              ∃ j ∈ st.L_cur a, j ≠ i ∧ actOn E BV st x a j) =
            A0.filter (fun a => ∃ j ∈ st.L_cur a, j ≠ i ∧ actOn E BV st x a j) := by
          ext a
          simp only [Finset.mem_filter, A0, Ai_all, actOn, actB]
          constructor
          · rintro ⟨haH, ⟨_, hia, hxa⟩, hex⟩
            have haS : coordEquivFin V m D (.act a i) ∈ S1 :=
              Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haH, hia⟩, rfl⟩
            exact ⟨⟨⟨haH, hia⟩, by rw [← hx _ haS]; exact hxa⟩, hex⟩
          · rintro ⟨⟨⟨haH, hia⟩, hxa0⟩, hex⟩
            have haS : coordEquivFin V m D (.act a i) ∈ S1 :=
              Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haH, hia⟩, rfl⟩
            exact ⟨haH, ⟨haH, hia, by rw [hx _ haS]; exact hxa0⟩, hex⟩
        simp only [confC1EdgeCount, f0, hset]
      rw [heq_prob]
      have hpc_act_ne : ∀ (a : Fin m) (j : Fin D), j ≠ i →
          pc (coordEquivFin V m D (.act a j)) = pCoordOf E BV st r η p (.act a j) := by
        intro a j hji
        have hnotS : coordEquivFin V m D (.act a j) ∉ S1 := by
          simp only [S1, Finset.mem_image]
          rintro ⟨a', _, h⟩
          have h' := (coordEquivFin V m D).injective h
          injection h' with _ hj; exact hji hj.symm
        simp [pc, pCond, hnotS, pv, pVec_apply, p]
      have hμ_f0 : prodExp pc f0 ≤ 3 * η ^ 2 * n := by
        have hpt : ∀ x, f0 x ≤ ∑ a ∈ A0, ∑ j ∈ (st.L_cur a).erase i,
            if x (coordEquivFin V m D (.act a j)) = true then (1 : ℝ) else 0 := by
          intro x
          dsimp only [f0]; rw [Finset.card_filter]; push_cast
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases hex : ∃ j ∈ st.L_cur a, j ≠ i ∧ actOn E BV st x a j
          · rw [if_pos hex]
            rcases hex with ⟨j, hjL, hji, _, _, hxj⟩
            have hle := Finset.single_le_sum
              (f := fun j' => if x (coordEquivFin V m D (.act a j')) = true then (1 : ℝ) else 0)
              (fun j' _ => by dsimp only; split_ifs <;> norm_num) (Finset.mem_erase.mpr ⟨hji, hjL⟩)
            dsimp only at hle
            dsimp only [actB] at hxj
            rw [if_pos hxj] at hle; exact hle
          · rw [if_neg hex]
            exact Finset.sum_nonneg fun j' _ => by split_ifs <;> norm_num
        calc prodExp pc f0
            ≤ prodExp pc (fun x => ∑ a ∈ A0, ∑ j ∈ (st.L_cur a).erase i,
                if x (coordEquivFin V m D (.act a j)) = true then (1 : ℝ) else 0) :=
              prodExp_mono hpc0 hpc1 hpt
          _ = ∑ a ∈ A0, ∑ j ∈ (st.L_cur a).erase i,
                prodExp pc (fun x => if x (coordEquivFin V m D (.act a j)) = true then (1 : ℝ) else 0) := by
              rw [prodExp_sum]; refine Finset.sum_congr rfl fun a _ => prodExp_sum pc _ _
          _ = ∑ a ∈ A0, ∑ _j ∈ (st.L_cur a).erase i, p := by
              refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun j hj => ?_
              have haH : a ∈ st.H_cur := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
              have hji : j ≠ i := (Finset.mem_erase.mp hj).1
              have hjL : j ∈ st.L_cur a := (Finset.mem_erase.mp hj).2
              rw [prodExp_bit_true, hpc_act_ne a j hji]
              simp [pCoordOf, haH, hjL]
          _ ≤ ∑ a ∈ A0, ((st.L_cur a).card : ℝ) * p := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) (pAct_pos ctx).le
          _ ≤ ∑ _a ∈ A0, η := Finset.sum_le_sum fun a ha =>
              listCard_mul_pAct_le ctx a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
          _ = (A0.card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (3 * η * n) * η := mul_le_mul_of_nonneg_right hA0_le hη0.le
          _ = 3 * η ^ 2 * n := by ring
      let c0 : Coord V m D → ℝ := fun u =>
        match u with
        | .act a j => if a ∈ A0 ∧ j ∈ st.L_cur a ∧ j ≠ i then 1 else 0
        | _ => 0
      have hc0_le1 : ∀ u, c0 u ≤ 1 := fun u => by
        cases u with
        | act a j => simp only [c0]; split_ifs <;> norm_num
        | _ => simp only [c0]; norm_num
      have hlip0 : ∀ x u, |f0 (Function.update x (coordEquivFin V m D u) true) -
          f0 (Function.update x (coordEquivFin V m D u) false)| ≤ c0 u := by
        intro x u
        cases u with
        | act a j =>
          by_cases hcond : a ∈ A0 ∧ j ∈ st.L_cur a ∧ j ≠ i
          · rcases hcond with ⟨ha0, hjL, hji⟩
            simp [c0, ha0, hjL, hji]
            dsimp only [f0]
            refine le_trans (abs_card_sub_le _ _ ({a} : Finset (Fin m)) ?_ ?_) (by simp)
            · intro a' ha'
              rcases Finset.mem_sdiff.mp ha' with ⟨h1, h2'⟩
              by_contra hne
              have hne' : a' ≠ a := fun h => hne (Finset.mem_singleton.mpr h)
              apply h2'
              rcases Finset.mem_filter.mp h1 with ⟨ha'0, k, hkL, hki, hkH, hkL', hkx⟩
              refine Finset.mem_filter.mpr ⟨ha'0, k, hkL, hki, hkH, hkL', ?_⟩
              have hneq : coordEquivFin V m D (.act a' k) ≠ coordEquivFin V m D (.act a j) := by
                intro h; exact hne' (by injection ((coordEquivFin V m D).injective h))
              simpa [actB, Function.update_of_ne hneq] using hkx
            · intro a' ha'
              rcases Finset.mem_sdiff.mp ha' with ⟨h1, h2'⟩
              by_contra hne
              have hne' : a' ≠ a := fun h => hne (Finset.mem_singleton.mpr h)
              apply h2'
              rcases Finset.mem_filter.mp h1 with ⟨ha'0, k, hkL, hki, hkH, hkL', hkx⟩
              refine Finset.mem_filter.mpr ⟨ha'0, k, hkL, hki, hkH, hkL', ?_⟩
              have hneq : coordEquivFin V m D (.act a' k) ≠ coordEquivFin V m D (.act a j) := by
                intro h; exact hne' (by injection ((coordEquivFin V m D).injective h))
              simpa [actB, Function.update_of_ne hneq] using hkx
          · simp only [c0, hcond, ↓reduceIte]
            have heq : f0 (Function.update x (coordEquivFin V m D (.act a j)) true) =
                f0 (Function.update x (coordEquivFin V m D (.act a j)) false) := by
              dsimp only [f0]; congr 2
              refine Finset.filter_congr fun a' ha' => exists_congr fun k =>
                and_congr_right fun hkL => and_congr_right fun hki => ?_
              have hneq : coordEquivFin V m D (.act a' k) ≠ coordEquivFin V m D (.act a j) := by
                intro h; have h' := (coordEquivFin V m D).injective h
                injection h' with ha_eq hk_eq; subst ha_eq; subst hk_eq; exact hcond ⟨ha', hkL, hki⟩
              simp [actOn, actB, Function.update_of_ne hneq]
            rw [heq, sub_self, abs_zero]
        | thin a j =>
          simp only [c0]
          have heq : f0 (Function.update x (coordEquivFin V m D (.thin a j)) true) =
              f0 (Function.update x (coordEquivFin V m D (.thin a j)) false) := by
            dsimp only [f0]; congr 2
            refine Finset.filter_congr fun a' _ => exists_congr fun k =>
              and_congr_right fun _ => and_congr_right fun _ => ?_
            have hneq : coordEquivFin V m D (.act a' k) ≠ coordEquivFin V m D (.thin a j) :=
              fun h => absurd ((coordEquivFin V m D).injective h) (by simp)
            simp [actOn, actB, Function.update_of_ne hneq]
          rw [heq, sub_self, abs_zero]
        | dum v j =>
          simp only [c0]
          have heq : f0 (Function.update x (coordEquivFin V m D (.dum v j)) true) =
              f0 (Function.update x (coordEquivFin V m D (.dum v j)) false) := by
            dsimp only [f0]; congr 2
            refine Finset.filter_congr fun a' _ => exists_congr fun k =>
              and_congr_right fun _ => and_congr_right fun _ => ?_
            have hneq : coordEquivFin V m D (.act a' k) ≠ coordEquivFin V m D (.dum v j) :=
              fun h => absurd ((coordEquivFin V m D).injective h) (by simp)
            simp [actOn, actB, Function.update_of_ne hneq]
          rw [heq, sub_self, abs_zero]
        | ph a =>
          simp only [c0]
          have heq : f0 (Function.update x (coordEquivFin V m D (.ph a)) true) =
              f0 (Function.update x (coordEquivFin V m D (.ph a)) false) := by
            dsimp only [f0]; congr 2
            refine Finset.filter_congr fun a' _ => exists_congr fun k =>
              and_congr_right fun _ => and_congr_right fun _ => ?_
            have hneq : coordEquivFin V m D (.act a' k) ≠ coordEquivFin V m D (.ph a) :=
              fun h => absurd ((coordEquivFin V m D).injective h) (by simp)
            simp [actOn, actB, Function.update_of_ne hneq]
          rw [heq, sub_self, abs_zero]
      have hV0 : ∑ u : Coord V m D, pc (coordEquivFin V m D u) * (c0 u) ^ 2 ≤ 3 * η ^ 2 * n := by
        rw [sum_coord_eq]
        have hthin : ∑ a : Fin m, ∑ j : Fin D, pc (coordEquivFin V m D (.thin a j)) * (c0 (.thin a j)) ^ 2 = 0 := by simp [c0]
        have hdum : ∑ v : V, ∑ j : Fin D, pc (coordEquivFin V m D (.dum v j)) * (c0 (.dum v j)) ^ 2 = 0 := by simp [c0]
        have hph : ∑ a : Fin m, pc (coordEquivFin V m D (.ph a)) * (c0 (.ph a)) ^ 2 = 0 := by simp [c0]
        rw [hthin, hdum, hph, add_zero, add_zero, add_zero]
        calc ∑ a : Fin m, ∑ j : Fin D, pc (coordEquivFin V m D (.act a j)) * (c0 (.act a j)) ^ 2
            = ∑ a ∈ A0, ∑ _j ∈ (st.L_cur a).erase i, p := by
              rw [← Finset.sum_subset (Finset.subset_univ A0)]
              · refine Finset.sum_congr rfl fun a ha => ?_
                rw [← Finset.sum_subset (Finset.subset_univ ((st.L_cur a).erase i))]
                · refine Finset.sum_congr rfl fun j hj => ?_
                  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
                  have hjL : j ∈ st.L_cur a := (Finset.mem_erase.mp hj).2
                  have haH : a ∈ st.H_cur := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
                  rw [hpc_act_ne a j hji]
                  simp [c0, pCoordOf, ha, haH, hjL, hji]
                · intro j _ hj
                  have : ¬ (a ∈ A0 ∧ j ∈ st.L_cur a ∧ j ≠ i) := fun ⟨_, hjL, hji⟩ =>
                    hj (Finset.mem_erase.mpr ⟨hji, hjL⟩)
                  simp [c0, this]
              · intro a _ ha; refine Finset.sum_eq_zero fun j _ => by simp [c0, ha]
          _ ≤ ∑ a ∈ A0, ((st.L_cur a).card : ℝ) * p := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) (pAct_pos ctx).le
          _ ≤ ∑ _a ∈ A0, η := Finset.sum_le_sum fun a ha =>
              listCard_mul_pAct_le ctx a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
          _ = (A0.card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (3 * η * n) * η := mul_le_mul_of_nonneg_right hA0_le hη0.le
          _ = 3 * η ^ 2 * n := by ring
      let t0 : ℝ := 7 * (r : ℝ) * η ^ 2 * n
      have ht0_pos : 0 < t0 := by positivity
      have hμ_f0' : prodExp pc f0 ≤ 3 * (r : ℝ) * η ^ 2 * n := by
        have : 0 ≤ 3 * η ^ 2 * n := by positivity
        nlinarith
      have h10 : 10 * (r : ℝ) * η ^ 2 * n = 3 * (r : ℝ) * η ^ 2 * n + t0 := by dsimp only [t0]; ring
      rw [h10]
      have hV0_nn : 0 ≤ ∑ u : Coord V m D, pc (coordEquivFin V m D u) * (c0 u) ^ 2 :=
        Finset.sum_nonneg fun u _ => mul_nonneg (hpc0 _) (sq_nonneg _)
      have hden_pos : 0 < 4 * (∑ u : Coord V m D, pc (coordEquivFin V m D u) * (c0 u) ^ 2) + 2 * 1 * t0 := by
        linarith
      have htail := prodProb_upper_tail_coord_of_bounds hpc0 hpc1 f0 c0 1 hc0_le1
        zero_le_one hlip0 ht0_pos hμ_f0' hV0 hden_pos
      refine le_trans htail ?_
      apply Real.exp_le_exp.mpr
      rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
      dsimp only [t0]
      have hr2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
      calc (r : ℝ) * η ^ 2 * n * (4 * (3 * η ^ 2 * n) + 2 * 1 * (7 * (r : ℝ) * η ^ 2 * n))
          = (12 * (r : ℝ) + 14 * (r : ℝ) ^ 2) * (η ^ 2 * n) ^ 2 := by ring
        _ ≤ (49 * (r : ℝ) ^ 2) * (η ^ 2 * n) ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        _ = (7 * (r : ℝ) * η ^ 2 * n) ^ 2 := by ring)
  refine le_trans hcond_le (add_le_add ?_ le_rfl)
  have hS1_sum : ∑ k ∈ S1, pv k ≤ η * n := by
    rw [Finset.sum_image (fun a1 _ a2 _ h => hinj_i h)]
    have heq : ∑ a ∈ Ai_all, pv (coordEquivFin V m D (.act a i)) = (Ai_all.card : ℝ) * p := by
      calc ∑ a ∈ Ai_all, pv (coordEquivFin V m D (.act a i))
          = ∑ _a ∈ Ai_all, p := Finset.sum_congr rfl fun a ha => by
              have ha' := Finset.mem_filter.mp ha
              simp [pv, pVec_apply, pCoordOf, ha'.1, ha'.2, p]
        _ = (Ai_all.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [heq]; exact sum_act_col_mul_pAct_le ctx i
  have hnotGood1 : prodProb pv (fun x => ¬ Good1 x) ≤
      prodProb pv (fun x => ((S1.filter (fun k => x k = true)).card : ℝ) -
        (∑ k ∈ S1, pv k) > 2 * η * n) := by
    refine Conc.prodProb_mono hp0 hp1 fun x hx => ?_
    dsimp only [Good1] at hx; push_neg at hx; linarith
  have ht1_pos : 0 < 2 * η * n := by positivity
  have hcard_tail := prodProb_card_upper_tail pv hp0 hp1 S1 (2 * η * n) ht1_pos
  refine le_trans hnotGood1 (le_trans hcard_tail ?_)
  apply Real.exp_le_exp.mpr
  have hμ1_nn : 0 ≤ ∑ k ∈ S1, pv k := Finset.sum_nonneg fun k _ => hp0 k
  have hden1_pos : 0 < 4 * (∑ k ∈ S1, pv k) + 2 * (2 * η * n) := by linarith
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden1_pos]
  calc η * n / 4 * (4 * (∑ k ∈ S1, pv k) + 2 * (2 * η * n))
      ≤ η * n / 4 * (4 * (η * n) + 2 * (2 * η * n)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * (η * n) ^ 2 := by ring
    _ ≤ 4 * (η * n) ^ 2 := by nlinarith
    _ = (2 * η * n) ^ 2 := by ring

lemma prodProb_confC1Vert_gt {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (i : Fin D) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => confC1VertCount E BV st x i > 10 * (r : ℝ) * η ^ 2 * (Fintype.card V : ℝ)) ≤
      Real.exp (-(η ^ 3 * (Fintype.card V : ℝ))) := by
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  let p := pAct r η D0 t ε_t
  let n : ℝ := (Fintype.card V : ℝ)
  have hp0 := pVec_nonneg ctx
  have hp1 := pVec_le_one ctx
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  have hn_pos : 0 < n := cardV_pos ctx
  have hη0 := ctx.hη0
  have hη_ub := η_le_inv_16000 ctx
  have hinj_i : Function.Injective (fun a : Fin m => coordEquivFin V m D (.act a i)) := by
    intro a1 a2 h; have h' := (coordEquivFin V m D).injective h; injection h'
  have hμ : prodExp pv (fun x => confC1VertCount E BV st x i) ≤ η ^ 2 * n := by
    unfold confC1VertCount
    rw [prodExp_sum]
    calc ∑ u : V, prodExp pv (fun x => h2 (degActCard E BV st x u i))
        ≤ ∑ _u : V, η ^ 2 := by
          refine Finset.sum_le_sum fun u _ => ?_
          let Eu : Finset (Fin m) := st.H_cur.filter (fun a => u ∈ E a ∧ i ∈ st.L_cur a)
          let Su : Finset (Fin (Fintype.card (Coord V m D))) :=
            Eu.image (fun a => coordEquivFin V m D (.act a i))
          have hcard_eq : ∀ x, degActCard E BV st x u i = (Su.filter (fun k => x k = true)).card := by
            intro x
            unfold degActCard
            have hf : st.H_cur.filter (fun a => u ∈ E a ∧ actOn E BV st x a i) =
                Eu.filter (fun a => actB x a i = true) := by
              ext a; simp only [Finset.mem_filter, Eu, actOn]; tauto
            rw [hf, ← Finset.card_image_of_injective _ hinj_i]
            congr 1; ext k
            simp only [Finset.mem_image, Finset.mem_filter, Su, actB]
            constructor
            · rintro ⟨a, ⟨ha, hxa⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hxa⟩
            · rintro ⟨⟨a, ha, rfl⟩, hxa⟩; exact ⟨a, ⟨ha, hxa⟩, rfl⟩
          simp_rw [hcard_eq]
          refine le_trans (prodExp_h2_le hp0 hp1 Su) ?_
          have hsum_le : ∑ k ∈ Su, pv k ≤ η := by
            rw [Finset.sum_image (fun a1 _ a2 _ h => hinj_i h)]
            have heq : ∑ a ∈ Eu, pv (coordEquivFin V m D (.act a i)) = (availDeg E st.H_cur st.L_cur u i : ℝ) * p := by
              calc ∑ a ∈ Eu, pv (coordEquivFin V m D (.act a i))
                  = ∑ _a ∈ Eu, p := Finset.sum_congr rfl fun a ha => by
                      have ha' := Finset.mem_filter.mp ha
                      simp [pv, pVec_apply, pCoordOf, ha'.1, ha'.2.2, p]
                _ = (Eu.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
                _ = (availDeg E st.H_cur st.L_cur u i : ℝ) * p := rfl
            rw [heq]
            by_cases hu : u ∈ st.U_cur i
            · have hzero : availDeg E st.H_cur st.L_cur u i = 0 := by
                unfold availDeg
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro a ha ⟨hua, hia⟩
                exact Finset.disjoint_left.mp (st.hListDisj a ha i hia) hua hu
              simp [hzero, hη0.le]
            · exact availDeg_mul_pAct_le ctx i u hu
          have hsum_nn : 0 ≤ ∑ k ∈ Su, pv k := Finset.sum_nonneg fun k _ => hp0 k
          nlinarith
      _ = η ^ 2 * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  let c : Coord V m D → ℝ := fun u =>
    match u with
    | .act a j => if j = i ∧ a ∈ st.H_cur ∧ i ∈ st.L_cur a then 2 * (r : ℝ) else 0
    | _ => 0
  have hC : ∀ u, c u ≤ 2 * (r : ℝ) := fun u => by
    cases u <;> (simp only [c]; first | positivity | (split_ifs <;> linarith))
  have hlip : ∀ x u, |confC1VertCount E BV st (Function.update x (coordEquivFin V m D u) true) i -
      confC1VertCount E BV st (Function.update x (coordEquivFin V m D u) false) i| ≤ c u := by
    intro x u
    cases u with
    | act a j =>
      by_cases hcond : j = i ∧ a ∈ st.H_cur ∧ i ∈ st.L_cur a
      · rcases hcond with ⟨rfl, haH, hia⟩
        simp only [c, haH, hia, and_self, ↓reduceIte]
        unfold confC1VertCount
        rw [← Finset.sum_sub_distrib]
        calc |∑ v : V, (h2 (degActCard E BV st (Function.update x (coordEquivFin V m D (.act a j)) true) v j) -
                h2 (degActCard E BV st (Function.update x (coordEquivFin V m D (.act a j)) false) v j))|
            ≤ ∑ v : V, |h2 (degActCard E BV st (Function.update x (coordEquivFin V m D (.act a j)) true) v j) -
                h2 (degActCard E BV st (Function.update x (coordEquivFin V m D (.act a j)) false) v j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ v ∈ E a, |h2 (degActCard E BV st (Function.update x (coordEquivFin V m D (.act a j)) true) v j) -
                h2 (degActCard E BV st (Function.update x (coordEquivFin V m D (.act a j)) false) v j)| := by
              rw [← Finset.sum_subset (Finset.subset_univ (E a))]
              intro v _ hv
              rw [degActCard_update_of_ne x v j (.act a j) true
                    (fun a' _ hva' _ h => by injection h with ha'; subst ha'; exact hv hva'),
                  degActCard_update_of_ne x v j (.act a j) false
                    (fun a' _ hva' _ h => by injection h with ha'; subst ha'; exact hv hva'),
                  sub_self, abs_zero]
          _ ≤ ∑ _v ∈ E a, (2 : ℝ) :=
              Finset.sum_le_sum fun v _ => h2_abs_sub_le_two (degActCard_update_diff_le_one x v a j)
          _ = 2 * ((E a).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ 2 * (r : ℝ) := by
              have hle : ((E a).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hcard a
              linarith
      · simp only [c, hcond, ↓reduceIte]
        have heq : confC1VertCount E BV st (Function.update x (coordEquivFin V m D (.act a j)) true) i =
            confC1VertCount E BV st (Function.update x (coordEquivFin V m D (.act a j)) false) i := by
          unfold confC1VertCount
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [degActCard_update_of_ne x v i (.act a j) true (fun a' ha' _ hia' h => by
                injection h with ha_eq hj_eq; subst ha_eq; subst hj_eq; exact hcond ⟨rfl, ha', hia'⟩),
              degActCard_update_of_ne x v i (.act a j) false (fun a' ha' _ hia' h => by
                injection h with ha_eq hj_eq; subst ha_eq; subst hj_eq; exact hcond ⟨rfl, ha', hia'⟩)]
        rw [heq, sub_self, abs_zero]
    | thin a j =>
      simp only [c]
      have heq : confC1VertCount E BV st (Function.update x (coordEquivFin V m D (.thin a j)) true) i =
          confC1VertCount E BV st (Function.update x (coordEquivFin V m D (.thin a j)) false) i := by
        unfold confC1VertCount
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [degActCard_update_of_ne x v i (.thin a j) true (fun _ _ _ _ h => by cases h),
            degActCard_update_of_ne x v i (.thin a j) false (fun _ _ _ _ h => by cases h)]
      rw [heq, sub_self, abs_zero]
    | dum v j =>
      simp only [c]
      have heq : confC1VertCount E BV st (Function.update x (coordEquivFin V m D (.dum v j)) true) i =
          confC1VertCount E BV st (Function.update x (coordEquivFin V m D (.dum v j)) false) i := by
        unfold confC1VertCount
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [degActCard_update_of_ne x u i (.dum v j) true (fun _ _ _ _ h => by cases h),
            degActCard_update_of_ne x u i (.dum v j) false (fun _ _ _ _ h => by cases h)]
      rw [heq, sub_self, abs_zero]
    | ph a =>
      simp only [c]
      have heq : confC1VertCount E BV st (Function.update x (coordEquivFin V m D (.ph a)) true) i =
          confC1VertCount E BV st (Function.update x (coordEquivFin V m D (.ph a)) false) i := by
        unfold confC1VertCount
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [degActCard_update_of_ne x u i (.ph a) true (fun _ _ _ _ h => by cases h),
            degActCard_update_of_ne x u i (.ph a) false (fun _ _ _ _ h => by cases h)]
      rw [heq, sub_self, abs_zero]
  have hV : ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c u) ^ 2 ≤ 4 * (r : ℝ) ^ 2 * η * n := by
    rw [sum_coord_eq]
    have hthin : ∑ a : Fin m, ∑ j : Fin D, pv (coordEquivFin V m D (.thin a j)) * (c (.thin a j)) ^ 2 = 0 := by simp [c]
    have hdum : ∑ v : V, ∑ j : Fin D, pv (coordEquivFin V m D (.dum v j)) * (c (.dum v j)) ^ 2 = 0 := by simp [c]
    have hph : ∑ a : Fin m, pv (coordEquivFin V m D (.ph a)) * (c (.ph a)) ^ 2 = 0 := by simp [c]
    rw [hthin, hdum, hph, add_zero, add_zero, add_zero]
    let Ai := st.H_cur.filter (fun a => i ∈ st.L_cur a)
    calc ∑ a : Fin m, ∑ j : Fin D, pv (coordEquivFin V m D (.act a j)) * (c (.act a j)) ^ 2
        = ∑ _a ∈ Ai, p * (2 * (r : ℝ)) ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ Ai)]
          · refine Finset.sum_congr rfl fun a ha => ?_
            have ha' := Finset.mem_filter.mp ha
            rw [Finset.sum_eq_single i]
            · simp [c, pv, pVec_apply, pCoordOf, ha'.1, ha'.2, p]
            · intro j _ hji; simp [c, hji]
            · intro h; exact absurd (Finset.mem_univ i) h
          · intro a _ ha
            refine Finset.sum_eq_zero fun j _ => ?_
            have : ¬ (j = i ∧ a ∈ st.H_cur ∧ i ∈ st.L_cur a) := by
              rintro ⟨rfl, haH, hia⟩; exact ha (Finset.mem_filter.mpr ⟨haH, hia⟩)
            simp [c, this]
      _ = ((Ai.card : ℝ) * p) * (4 * (r : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (η * n) * (4 * (r : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (sum_act_col_mul_pAct_le ctx i) (by positivity)
      _ = 4 * (r : ℝ) ^ 2 * η * n := by ring
  let tv : ℝ := 9 * (r : ℝ) * η ^ 2 * n
  have htv_pos : 0 < tv := by positivity
  have hμ' : prodExp pv (fun x => confC1VertCount E BV st x i) ≤ (r : ℝ) * η ^ 2 * n := by
    have : 0 ≤ η ^ 2 * n := by positivity
    nlinarith
  have h10 : 10 * (r : ℝ) * η ^ 2 * n = (r : ℝ) * η ^ 2 * n + tv := by dsimp only [tv]; ring
  rw [h10]
  have hV_nn : 0 ≤ ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c u) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hp0 _) (sq_nonneg _)
  have hden_pos : 0 < 4 * (∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c u) ^ 2) + 2 * (2 * (r : ℝ)) * tv := by
    have : 0 < 2 * (2 * (r : ℝ)) * tv := by positivity
    linarith
  have htail := prodProb_upper_tail_coord_of_bounds hp0 hp1
    (fun x => confC1VertCount E BV st x i) c (2 * (r : ℝ)) hC (by positivity)
    hlip htv_pos hμ' hV hden_pos
  refine le_trans htail ?_
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
  dsimp only [tv]
  have hη1 : η ≤ 1 := le_trans hη_ub (by norm_num)
  calc η ^ 3 * n * (4 * (4 * (r : ℝ) ^ 2 * η * n) + 2 * (2 * (r : ℝ)) * (9 * (r : ℝ) * η ^ 2 * n))
      = (16 + 36 * η) * ((r : ℝ) ^ 2 * η ^ 4 * n ^ 2) := by ring
    _ ≤ 81 * ((r : ℝ) ^ 2 * η ^ 4 * n ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (9 * (r : ℝ) * η ^ 2 * n) ^ 2 := by ring

/-- Combined (C1) conflict tail bound:
`P(|U_act x i \ (nextState x).U_cur i| > 20 * r^2 * η^2 * n) ≤ 3 * exp(-η^3 * n)`. -/
theorem prodProb_U_act_sdiff_next_gt {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (i : Fin D) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => ((U_act E BV st x i \ (nextState E BV st x).U_cur i).card : ℝ) >
        20 * (r : ℝ) ^ 2 * η ^ 2 * (Fintype.card V : ℝ)) ≤
      3 * Real.exp (-(η ^ 3 * (Fintype.card V : ℝ))) := by
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  let n : ℝ := (Fintype.card V : ℝ)
  have hp0 := pVec_nonneg ctx
  have hp1 := pVec_le_one ctx
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  have hn_pos : 0 < n := cardV_pos ctx
  have hη0 := ctx.hη0
  have hη_ub := η_le_inv_16000 ctx
  have hsub : prodProb pv (fun x => ((U_act E BV st x i \ (nextState E BV st x).U_cur i).card : ℝ) >
        20 * (r : ℝ) ^ 2 * η ^ 2 * n) ≤
      prodProb pv (fun x => confC1EdgeCount E BV st x i > 10 * (r : ℝ) * η ^ 2 * n ∨
        confC1VertCount E BV st x i > 10 * (r : ℝ) * η ^ 2 * n) := by
    refine Conc.prodProb_mono hp0 hp1 fun x hx => ?_
    have hdet := card_U_act_sdiff_next_le ctx x i
    by_contra h
    push_neg at h
    rcases h with ⟨h1, h2'⟩
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := by linarith
    have h1' : (r : ℝ) * confC1EdgeCount E BV st x i ≤ 10 * (r : ℝ) ^ 2 * η ^ 2 * n := by
      have := mul_le_mul_of_nonneg_left h1 hr0; linarith
    have h2'' : (r : ℝ) * confC1VertCount E BV st x i ≤ 10 * (r : ℝ) ^ 2 * η ^ 2 * n := by
      have := mul_le_mul_of_nonneg_left h2' hr0; linarith
    linarith
  have hor := Conc.prodProb_or_le hp0 hp1
    (fun x => confC1EdgeCount E BV st x i > 10 * (r : ℝ) * η ^ 2 * n)
    (fun x => confC1VertCount E BV st x i > 10 * (r : ℝ) * η ^ 2 * n)
  have hE := prodProb_confC1Edge_gt ctx i
  have hV := prodProb_confC1Vert_gt ctx i
  have hexp1 : Real.exp (-(η * n / 4)) ≤ Real.exp (-(η ^ 3 * n)) := by
    apply Real.exp_le_exp.mpr
    have hηn : 0 ≤ η * n := by positivity
    have : η ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  have hexp2 : Real.exp (-((r : ℝ) * η ^ 2 * n)) ≤ Real.exp (-(η ^ 3 * n)) := by
    apply Real.exp_le_exp.mpr
    have hη2n : 0 ≤ η ^ 2 * n := by positivity
    have : η ≤ (r : ℝ) := by linarith
    nlinarith
  calc prodProb pv (fun x => ((U_act E BV st x i \ (nextState E BV st x).U_cur i).card : ℝ) >
          20 * (r : ℝ) ^ 2 * η ^ 2 * n)
      ≤ prodProb pv (fun x => confC1EdgeCount E BV st x i > 10 * (r : ℝ) * η ^ 2 * n) +
        prodProb pv (fun x => confC1VertCount E BV st x i > 10 * (r : ℝ) * η ^ 2 * n) :=
        le_trans hsub hor
    _ ≤ (Real.exp (-(η * n / 4)) + Real.exp (-((r : ℝ) * η ^ 2 * n))) +
        Real.exp (-(η ^ 3 * n)) := add_le_add hE hV
    _ ≤ 3 * Real.exp (-(η ^ 3 * n)) := by linarith

end ConfC1

/-! ## (C2): Conflict Bound on Surviving Degree `((nextState x).H_cur \ H_act x).filter (w ∈ E ·)` -/

section ConfC2

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

noncomputable def confC2EdgeCount (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (x : Fin (Fintype.card (Coord V m D)) → Bool) (w : V) : ℝ :=
  ((st.H_cur.filter (fun a => w ∈ E a ∧ 2 ≤ colActCard E BV st x a)).card : ℝ)

noncomputable def confC2SelfCount (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (x : Fin (Fintype.card (Coord V m D)) → Bool) (w : V) : ℝ :=
  ∑ i : Fin D, h2 (degActCard E BV st x w i)

noncomputable def confC2OtherCount (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (x : Fin (Fintype.card (Coord V m D)) → Bool) (w : V) : ℝ :=
  ((st.H_cur.filter (fun a => w ∈ E a ∧
      ∃ i ∈ st.L_cur a, actOn E BV st x a i ∧
      ∃ b ∈ st.H_cur, w ∉ E b ∧ ((E a \ {w}) ∩ E b).Nonempty ∧ actOn E BV st x b i)).card : ℝ)

lemma card_H_next_sdiff_act_deg_le {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {st : NibbleState E BV} (x : Fin (Fintype.card (Coord V m D)) → Bool) (w : V) :
    ((((nextState E BV st x).H_cur \ H_act E BV st x).filter (fun a => w ∈ E a)).card : ℝ) ≤
      confC2EdgeCount E BV st x w + confC2SelfCount E BV st x w + confC2OtherCount E BV st x w := by
  let S_edge := st.H_cur.filter (fun a => w ∈ E a ∧ 2 ≤ colActCard E BV st x a)
  let S_self := st.H_cur.filter (fun a => w ∈ E a ∧
      ∃ i ∈ st.L_cur a, actOn E BV st x a i ∧ 2 ≤ degActCard E BV st x w i)
  let S_other := st.H_cur.filter (fun a => w ∈ E a ∧
      ∃ i ∈ st.L_cur a, actOn E BV st x a i ∧
      ∃ b ∈ st.H_cur, w ∉ E b ∧ ((E a \ {w}) ∩ E b).Nonempty ∧ actOn E BV st x b i)
  have hsub : ((nextState E BV st x).H_cur \ H_act E BV st x).filter (fun a => w ∈ E a) ⊆
      (S_edge ∪ S_self) ∪ S_other := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_sdiff, hwa⟩
    rcases Finset.mem_sdiff.mp ha_sdiff with ⟨ha_next, ha_not_act⟩
    rcases Finset.mem_filter.mp ha_next with ⟨haH, hphF, hnot_keep⟩
    have hex_act : ∃ i ∈ st.L_cur a, actOn E BV st x a i := by
      by_contra hno
      push_neg at hno
      apply ha_not_act
      exact Finset.mem_filter.mpr ⟨haH, hphF, hno⟩
    rcases hex_act with ⟨i, hiL, hi_act⟩
    have hconf : conflict E BV st x a i := by
      by_contra hnc; exact hnot_keep i ⟨hi_act, hnc⟩
    rcases hconf with ⟨j, _, hji, hj_act⟩ | ⟨b, hbH, hba, ⟨u, hu⟩, hb_act⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨haH, hwa, two_le_colActCard_of_edge_conflict hi_act hj_act hji⟩))
    · by_cases hwb : w ∈ E b
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨haH, hwa, i, hiL, hi_act,
            two_le_degActCard_of_vert_conflict hba hwa hwb hi_act hb_act⟩))
      · rcases Finset.mem_inter.mp hu with ⟨hua, hub⟩
        have huw : u ≠ w := fun h => hwb (h ▸ hub)
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨haH, hwa, i, hiL, hi_act, b, hbH, hwb,
            ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hua, Finset.not_mem_singleton.mpr huw⟩, hub⟩⟩,
            hb_act⟩)
  have hSself_sub : S_self ⊆
      ((Finset.univ : Finset (Fin D)).filter (fun i => 2 ≤ degActCard E BV st x w i)).biUnion
        (fun i => st.H_cur.filter (fun a => w ∈ E a ∧ actOn E BV st x a i)) := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haH, hwa, i, _, hi_act, h2i⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2i⟩,
      Finset.mem_filter.mpr ⟨haH, hwa, hi_act⟩⟩
  have hSself_le : (S_self.card : ℝ) ≤ confC2SelfCount E BV st x w := by
    have hnat : S_self.card ≤
        ∑ i ∈ (Finset.univ : Finset (Fin D)).filter (fun i => 2 ≤ degActCard E BV st x w i),
          degActCard E BV st x w i :=
      le_trans (Finset.card_le_card hSself_sub) Finset.card_biUnion_le
    have hr' : (S_self.card : ℝ) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin D)).filter (fun i => 2 ≤ degActCard E BV st x w i),
          (degActCard E BV st x w i : ℝ) := by exact_mod_cast hnat
    rw [Finset.sum_filter] at hr'
    exact hr'
  have htot_r : ((((nextState E BV st x).H_cur \ H_act E BV st x).filter (fun a => w ∈ E a)).card : ℝ) ≤
      (S_edge.card : ℝ) + (S_self.card : ℝ) + (S_other.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  unfold confC2EdgeCount confC2OtherCount
  linarith

lemma prodProb_confC2Edge_gt {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (w : V) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => confC2EdgeCount E BV st x w > 10 * (r : ℝ) ^ 2 * η ^ 2 * D0) ≤
      Real.exp (-((r : ℝ) ^ 4 * η ^ 3 * D0)) := by
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  let p := pAct r η D0 t ε_t
  let Hw : Finset (Fin m) := st.H_cur.filter (fun a => w ∈ E a)
  have hp0 := pVec_nonneg ctx
  have hp1 := pVec_le_one ctx
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  have hD0_pos : 0 < D0 := D0_pos ctx
  have hη0 := ctx.hη0
  have hHw_le : (Hw.card : ℝ) ≤ D0 := by
    have hsub : Hw ⊆ Finset.univ.filter (fun a : Fin m => w ∈ E a) := by
      intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (ctx.hdeg_D0 w)
  have hμ : prodExp pv (fun x => confC2EdgeCount E BV st x w) ≤ η ^ 2 * D0 := by
    have hpt : ∀ x, confC2EdgeCount E BV st x w ≤ ∑ a ∈ Hw, h2 (colActCard E BV st x a) := by
      intro x
      unfold confC2EdgeCount
      have hfilt : st.H_cur.filter (fun a => w ∈ E a ∧ 2 ≤ colActCard E BV st x a) =
          Hw.filter (fun a => 2 ≤ colActCard E BV st x a) := by
        ext a; simp only [Finset.mem_filter, Hw]; tauto
      rw [hfilt, Finset.card_filter]; push_cast
      refine Finset.sum_le_sum fun a _ => ?_
      unfold h2
      split_ifs with h2a
      · have : (2 : ℝ) ≤ (colActCard E BV st x a : ℝ) := by exact_mod_cast h2a
        linarith
      · exact le_rfl
    calc prodExp pv (fun x => confC2EdgeCount E BV st x w)
        ≤ prodExp pv (fun x => ∑ a ∈ Hw, h2 (colActCard E BV st x a)) := prodExp_mono hp0 hp1 hpt
      _ = ∑ a ∈ Hw, prodExp pv (fun x => h2 (colActCard E BV st x a)) := prodExp_sum pv Hw _
      _ ≤ ∑ _a ∈ Hw, η ^ 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have haH : a ∈ st.H_cur := (Finset.mem_filter.mp ha).1
          let Sa : Finset (Fin (Fintype.card (Coord V m D))) :=
            (st.L_cur a).image (fun i => coordEquivFin V m D (.act a i))
          have hinj : Function.Injective (fun i : Fin D => coordEquivFin V m D (.act a i)) := by
            intro i1 i2 h; have h' := (coordEquivFin V m D).injective h; injection h'
          have hcard_eq : ∀ x, colActCard E BV st x a = (Sa.filter (fun k => x k = true)).card := by
            intro x
            unfold colActCard
            have hf : (st.L_cur a).filter (fun i => actOn E BV st x a i) =
                (st.L_cur a).filter (fun i => actB x a i = true) := by
              ext i; simp [actOn, haH]
            rw [hf, ← Finset.card_image_of_injective _ hinj]
            congr 1; ext k
            simp only [Finset.mem_image, Finset.mem_filter, Sa, actB]
            constructor
            · rintro ⟨i, ⟨hi, hxi⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hxi⟩
            · rintro ⟨⟨i, hi, rfl⟩, hxi⟩; exact ⟨i, ⟨hi, hxi⟩, rfl⟩
          simp_rw [hcard_eq]
          refine le_trans (prodExp_h2_le hp0 hp1 Sa) ?_
          have hsum_le : ∑ k ∈ Sa, pv k ≤ η := by
            rw [Finset.sum_image (fun i1 _ i2 _ h => hinj h)]
            calc ∑ i ∈ st.L_cur a, pv (coordEquivFin V m D (.act a i))
                = ∑ _i ∈ st.L_cur a, p := Finset.sum_congr rfl fun i hi => by
                    simp [pv, pVec_apply, pCoordOf, haH, hi, p]
              _ = ((st.L_cur a).card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ η := listCard_mul_pAct_le ctx a haH
          have hsum_nn : 0 ≤ ∑ k ∈ Sa, pv k := Finset.sum_nonneg fun k _ => hp0 k
          nlinarith
      _ = (Hw.card : ℝ) * η ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D0 * η ^ 2 := mul_le_mul_of_nonneg_right hHw_le (sq_nonneg _)
      _ = η ^ 2 * D0 := by ring
  let c : Coord V m D → ℝ := fun u =>
    match u with
    | .act a i => if a ∈ Hw ∧ i ∈ st.L_cur a then 1 else 0
    | _ => 0
  have hC : ∀ u, c u ≤ 1 := fun u => by
    cases u with
    | act a i => simp only [c]; split_ifs <;> norm_num
    | _ => simp only [c]; norm_num
  have hlip : ∀ x u, |confC2EdgeCount E BV st (Function.update x (coordEquivFin V m D u) true) w -
      confC2EdgeCount E BV st (Function.update x (coordEquivFin V m D u) false) w| ≤ c u := by
    intro x u
    cases u with
    | act a i =>
      by_cases hcond : a ∈ Hw ∧ i ∈ st.L_cur a
      · rcases hcond with ⟨haHw, hiL⟩
        simp only [c, haHw, hiL, and_self, ↓reduceIte]
        unfold confC2EdgeCount
        refine le_trans (abs_card_sub_le _ _ ({a} : Finset (Fin m)) ?_ ?_) (by simp)
        · intro a' ha'
          rcases Finset.mem_sdiff.mp ha' with ⟨h1, h2'⟩
          by_contra hne
          have hne' : a' ≠ a := fun h => hne (Finset.mem_singleton.mpr h)
          apply h2'
          rcases Finset.mem_filter.mp h1 with ⟨ha'H, hwa', hcol⟩
          refine Finset.mem_filter.mpr ⟨ha'H, hwa', ?_⟩
          have hc1 := colActCard_update_of_ne (st := st) x a' (.act a i) true
            (fun j _ h => by injection h with ha _; exact hne' ha.symm)
          have hc2 := colActCard_update_of_ne (st := st) x a' (.act a i) false
            (fun j _ h => by injection h with ha _; exact hne' ha.symm)
          rw [hc2, ← hc1]; exact hcol
        · intro a' ha'
          rcases Finset.mem_sdiff.mp ha' with ⟨h1, h2'⟩
          by_contra hne
          have hne' : a' ≠ a := fun h => hne (Finset.mem_singleton.mpr h)
          apply h2'
          rcases Finset.mem_filter.mp h1 with ⟨ha'H, hwa', hcol⟩
          refine Finset.mem_filter.mpr ⟨ha'H, hwa', ?_⟩
          have hc1 := colActCard_update_of_ne (st := st) x a' (.act a i) true
            (fun j _ h => by injection h with ha _; exact hne' ha.symm)
          have hc2 := colActCard_update_of_ne (st := st) x a' (.act a i) false
            (fun j _ h => by injection h with ha _; exact hne' ha.symm)
          rw [hc1, ← hc2]; exact hcol
      · simp only [c, hcond, ↓reduceIte]
        have heq : confC2EdgeCount E BV st (Function.update x (coordEquivFin V m D (.act a i)) true) w =
            confC2EdgeCount E BV st (Function.update x (coordEquivFin V m D (.act a i)) false) w := by
          unfold confC2EdgeCount; congr 2
          refine Finset.filter_congr fun a' ha' => and_congr_right fun hwa' => ?_
          rw [colActCard_update_of_ne x a' (.act a i) true (fun j hj h => by
                injection h with ha_eq hi_eq; subst ha_eq; subst hi_eq
                exact hcond ⟨Finset.mem_filter.mpr ⟨ha', hwa'⟩, hj⟩),
              colActCard_update_of_ne x a' (.act a i) false (fun j hj h => by
                injection h with ha_eq hi_eq; subst ha_eq; subst hi_eq
                exact hcond ⟨Finset.mem_filter.mpr ⟨ha', hwa'⟩, hj⟩)]
        rw [heq, sub_self, abs_zero]
    | thin a i =>
      simp only [c]
      have heq : confC2EdgeCount E BV st (Function.update x (coordEquivFin V m D (.thin a i)) true) w =
          confC2EdgeCount E BV st (Function.update x (coordEquivFin V m D (.thin a i)) false) w := by
        unfold confC2EdgeCount; congr 2
        refine Finset.filter_congr fun a' _ => and_congr_right fun _ => ?_
        rw [colActCard_update_of_ne x a' (.thin a i) true (fun _ _ h => by cases h),
            colActCard_update_of_ne x a' (.thin a i) false (fun _ _ h => by cases h)]
      rw [heq, sub_self, abs_zero]
    | dum v i =>
      simp only [c]
      have heq : confC2EdgeCount E BV st (Function.update x (coordEquivFin V m D (.dum v i)) true) w =
          confC2EdgeCount E BV st (Function.update x (coordEquivFin V m D (.dum v i)) false) w := by
        unfold confC2EdgeCount; congr 2
        refine Finset.filter_congr fun a' _ => and_congr_right fun _ => ?_
        rw [colActCard_update_of_ne x a' (.dum v i) true (fun _ _ h => by cases h),
            colActCard_update_of_ne x a' (.dum v i) false (fun _ _ h => by cases h)]
      rw [heq, sub_self, abs_zero]
    | ph a =>
      simp only [c]
      have heq : confC2EdgeCount E BV st (Function.update x (coordEquivFin V m D (.ph a)) true) w =
          confC2EdgeCount E BV st (Function.update x (coordEquivFin V m D (.ph a)) false) w := by
        unfold confC2EdgeCount; congr 2
        refine Finset.filter_congr fun a' _ => and_congr_right fun _ => ?_
        rw [colActCard_update_of_ne x a' (.ph a) true (fun _ _ h => by cases h),
            colActCard_update_of_ne x a' (.ph a) false (fun _ _ h => by cases h)]
      rw [heq, sub_self, abs_zero]
  have hV : ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c u) ^ 2 ≤ η * D0 := by
    rw [sum_coord_eq]
    have hthin : ∑ a : Fin m, ∑ j : Fin D, pv (coordEquivFin V m D (.thin a j)) * (c (.thin a j)) ^ 2 = 0 := by simp [c]
    have hdum : ∑ v : V, ∑ j : Fin D, pv (coordEquivFin V m D (.dum v j)) * (c (.dum v j)) ^ 2 = 0 := by simp [c]
    have hph : ∑ a : Fin m, pv (coordEquivFin V m D (.ph a)) * (c (.ph a)) ^ 2 = 0 := by simp [c]
    rw [hthin, hdum, hph, add_zero, add_zero, add_zero]
    calc ∑ a : Fin m, ∑ i : Fin D, pv (coordEquivFin V m D (.act a i)) * (c (.act a i)) ^ 2
        = ∑ a ∈ Hw, ((st.L_cur a).card : ℝ) * p := by
          rw [← Finset.sum_subset (Finset.subset_univ Hw)]
          · refine Finset.sum_congr rfl fun a ha => ?_
            have haH : a ∈ st.H_cur := (Finset.mem_filter.mp ha).1
            rw [← Finset.sum_subset (Finset.subset_univ (st.L_cur a))]
            · calc ∑ i ∈ st.L_cur a, pv (coordEquivFin V m D (.act a i)) * (c (.act a i)) ^ 2
                  = ∑ _i ∈ st.L_cur a, p := Finset.sum_congr rfl fun i hi => by
                      simp [c, pv, pVec_apply, pCoordOf, ha, haH, hi, p]
                _ = ((st.L_cur a).card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
            · intro i _ hi; simp [c, hi]
          · intro a _ ha; refine Finset.sum_eq_zero fun i _ => by simp [c, ha]
      _ ≤ ∑ _a ∈ Hw, η := Finset.sum_le_sum fun a ha =>
          listCard_mul_pAct_le ctx a (Finset.mem_filter.mp ha).1
      _ = (Hw.card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D0 * η := mul_le_mul_of_nonneg_right hHw_le hη0.le
      _ = η * D0 := by ring
  let te : ℝ := 9 * (r : ℝ) ^ 2 * η ^ 2 * D0
  have hte_pos : 0 < te := by positivity
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hμ' : prodExp pv (fun x => confC2EdgeCount E BV st x w) ≤ (r : ℝ) ^ 2 * η ^ 2 * D0 := by
    have : 0 ≤ η ^ 2 * D0 := by positivity
    nlinarith
  have h10 : 10 * (r : ℝ) ^ 2 * η ^ 2 * D0 = (r : ℝ) ^ 2 * η ^ 2 * D0 + te := by dsimp only [te]; ring
  rw [h10]
  have hV_nn : 0 ≤ ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c u) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hp0 _) (sq_nonneg _)
  have hden_pos : 0 < 4 * (∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c u) ^ 2) + 2 * 1 * te := by
    linarith
  have htail := prodProb_upper_tail_coord_of_bounds hp0 hp1
    (fun x => confC2EdgeCount E BV st x w) c 1 hC zero_le_one hlip hte_pos hμ' hV hden_pos
  refine le_trans htail ?_
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
  dsimp only [te]
  have hr2η : (r : ℝ) ^ 2 * η ≤ 1 := le_trans (r_sq_mul_η_le ctx) (by norm_num)
  calc (r : ℝ) ^ 4 * η ^ 3 * D0 * (4 * (η * D0) + 2 * 1 * (9 * (r : ℝ) ^ 2 * η ^ 2 * D0))
      = (4 + 18 * ((r : ℝ) ^ 2 * η)) * ((r : ℝ) ^ 4 * η ^ 4 * D0 ^ 2) := by ring
    _ ≤ 81 * ((r : ℝ) ^ 4 * η ^ 4 * D0 ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (9 * (r : ℝ) ^ 2 * η ^ 2 * D0) ^ 2 := by ring

lemma prodProb_confC2Self_gt {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (w : V) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => confC2SelfCount E BV st x w > 5 * (r : ℝ) ^ 2 * η ^ 2 * D0) ≤
      Real.exp (-((r : ℝ) ^ 4 * η ^ 3 * D0 / 4)) := by
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  let p := pAct r η D0 t ε_t
  let Hw : Finset (Fin m) := st.H_cur.filter (fun a => w ∈ E a)
  have hp0 := pVec_nonneg ctx
  have hp1 := pVec_le_one ctx
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  have hD0_pos : 0 < D0 := D0_pos ctx
  have hη0 := ctx.hη0
  have hHw_le : (Hw.card : ℝ) ≤ D0 := by
    have hsub : Hw ⊆ Finset.univ.filter (fun a : Fin m => w ∈ E a) := by
      intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (ctx.hdeg_D0 w)
  have hμ : prodExp pv (fun x => confC2SelfCount E BV st x w) ≤ η ^ 2 * D0 := by
    unfold confC2SelfCount
    rw [prodExp_sum]
    have hterm : ∀ i : Fin D,
        prodExp pv (fun x => h2 (degActCard E BV st x w i)) ≤
          η * ((availDeg E st.H_cur st.L_cur w i : ℝ) * p) := by
      intro i
      let Ei := st.H_cur.filter (fun a => w ∈ E a ∧ i ∈ st.L_cur a)
      let Si : Finset (Fin (Fintype.card (Coord V m D))) :=
        Ei.image (fun a => coordEquivFin V m D (.act a i))
      have hinj : Function.Injective (fun a : Fin m => coordEquivFin V m D (.act a i)) := by
        intro a1 a2 h; have h' := (coordEquivFin V m D).injective h; injection h'
      have hcard_eq : ∀ x, degActCard E BV st x w i = (Si.filter (fun k => x k = true)).card := by
        intro x
        unfold degActCard
        have hf : st.H_cur.filter (fun a => w ∈ E a ∧ actOn E BV st x a i) =
            Ei.filter (fun a => actB x a i = true) := by
          ext a; simp only [Finset.mem_filter, Ei, actOn]; tauto
        rw [hf, ← Finset.card_image_of_injective _ hinj]
        congr 1; ext k
        simp only [Finset.mem_image, Finset.mem_filter, Si, actB]
        constructor
        · rintro ⟨a, ⟨ha, hxa⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hxa⟩
        · rintro ⟨⟨a, ha, rfl⟩, hxa⟩; exact ⟨a, ⟨ha, hxa⟩, rfl⟩
      simp_rw [hcard_eq]
      refine le_trans (prodExp_h2_le hp0 hp1 Si) ?_
      have hsum_eq : ∑ k ∈ Si, pv k = (availDeg E st.H_cur st.L_cur w i : ℝ) * p := by
        rw [Finset.sum_image (fun a1 _ a2 _ h => hinj h)]
        calc ∑ a ∈ Ei, pv (coordEquivFin V m D (.act a i))
            = ∑ _a ∈ Ei, p := Finset.sum_congr rfl fun a ha => by
                have ha' := Finset.mem_filter.mp ha
                simp [pv, pVec_apply, pCoordOf, ha'.1, ha'.2.2, p]
          _ = (Ei.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (availDeg E st.H_cur st.L_cur w i : ℝ) * p := rfl
      rw [hsum_eq]
      have hle_η : (availDeg E st.H_cur st.L_cur w i : ℝ) * p ≤ η := by
        by_cases hw : w ∈ st.U_cur i
        · have hzero : availDeg E st.H_cur st.L_cur w i = 0 := by
            unfold availDeg
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro a ha ⟨hwa, hia⟩
            exact Finset.disjoint_left.mp (st.hListDisj a ha i hia) hwa hw
          simp [hzero, hη0.le]
        · exact availDeg_mul_pAct_le ctx i w hw
      have hnn : 0 ≤ (availDeg E st.H_cur st.L_cur w i : ℝ) * p :=
        mul_nonneg (Nat.cast_nonneg _) (pAct_pos ctx).le
      nlinarith
    have hsum_deg : ∑ i : Fin D, (availDeg E st.H_cur st.L_cur w i : ℝ) * p ≤ η * D0 := by
      have hswap : ∑ i : Fin D, (availDeg E st.H_cur st.L_cur w i : ℝ) =
          ∑ a ∈ Hw, ((st.L_cur a).card : ℝ) := by
        have h1 : ∀ i : Fin D, (availDeg E st.H_cur st.L_cur w i : ℝ) =
            ∑ a ∈ Hw, if i ∈ st.L_cur a then (1 : ℝ) else 0 := by
          intro i
          unfold availDeg
          have hf : st.H_cur.filter (fun a => w ∈ E a ∧ i ∈ st.L_cur a) =
              Hw.filter (fun a => i ∈ st.L_cur a) := by
            ext a; simp only [Finset.mem_filter, Hw]; tauto
          rw [hf, Finset.sum_boole]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_boole]
        congr 2; ext i; simp
      calc ∑ i : Fin D, (availDeg E st.H_cur st.L_cur w i : ℝ) * p
          = (∑ i : Fin D, (availDeg E st.H_cur st.L_cur w i : ℝ)) * p := (Finset.sum_mul _ _ _).symm
        _ = (∑ a ∈ Hw, ((st.L_cur a).card : ℝ)) * p := by rw [hswap]
        _ = ∑ a ∈ Hw, ((st.L_cur a).card : ℝ) * p := Finset.sum_mul _ _ _
        _ ≤ ∑ _a ∈ Hw, η := Finset.sum_le_sum fun a ha =>
            listCard_mul_pAct_le ctx a (Finset.mem_filter.mp ha).1
        _ = (Hw.card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ D0 * η := mul_le_mul_of_nonneg_right hHw_le hη0.le
        _ = η * D0 := by ring
    calc ∑ i : Fin D, prodExp pv (fun x => h2 (degActCard E BV st x w i))
        ≤ ∑ i : Fin D, η * ((availDeg E st.H_cur st.L_cur w i : ℝ) * p) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = η * ∑ i : Fin D, (availDeg E st.H_cur st.L_cur w i : ℝ) * p := (Finset.mul_sum _ _ _).symm
      _ ≤ η * (η * D0) := mul_le_mul_of_nonneg_left hsum_deg hη0.le
      _ = η ^ 2 * D0 := by ring
  let c : Coord V m D → ℝ := fun u =>
    match u with
    | .act a i => if a ∈ Hw ∧ i ∈ st.L_cur a then 2 else 0
    | _ => 0
  have hC : ∀ u, c u ≤ 2 := fun u => by
    cases u <;> (simp only [c]; try norm_num; try (split_ifs <;> norm_num))
  have hlip : ∀ x u, |confC2SelfCount E BV st (Function.update x (coordEquivFin V m D u) true) w -
      confC2SelfCount E BV st (Function.update x (coordEquivFin V m D u) false) w| ≤ c u := by
    intro x u
    cases u with
    | act a i =>
      by_cases hcond : a ∈ Hw ∧ i ∈ st.L_cur a
      · rcases hcond with ⟨haHw, hiL⟩
        simp only [c, haHw, hiL, and_self, ↓reduceIte]
        unfold confC2SelfCount
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · exact h2_abs_sub_le_two (degActCard_update_diff_le_one x w a i)
        · intro j _ hji
          rw [degActCard_update_of_ne x w j (.act a i) true (fun _ _ _ _ h => by injection h with _ hj; exact hji hj.symm),
              degActCard_update_of_ne x w j (.act a i) false (fun _ _ _ _ h => by injection h with _ hj; exact hji hj.symm),
              sub_self]
        · intro h; exact absurd (Finset.mem_univ i) h
      · simp only [c, hcond, ↓reduceIte]
        have heq : confC2SelfCount E BV st (Function.update x (coordEquivFin V m D (.act a i)) true) w =
            confC2SelfCount E BV st (Function.update x (coordEquivFin V m D (.act a i)) false) w := by
          unfold confC2SelfCount
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [degActCard_update_of_ne x w j (.act a i) true (fun a' ha' hwa' hja' h => by
                injection h with ha_eq hj_eq; subst ha_eq; subst hj_eq
                exact hcond ⟨Finset.mem_filter.mpr ⟨ha', hwa'⟩, hja'⟩),
              degActCard_update_of_ne x w j (.act a i) false (fun a' ha' hwa' hja' h => by
                injection h with ha_eq hj_eq; subst ha_eq; subst hj_eq
                exact hcond ⟨Finset.mem_filter.mpr ⟨ha', hwa'⟩, hja'⟩)]
        rw [heq, sub_self, abs_zero]
    | thin a i =>
      simp only [c]
      have heq : confC2SelfCount E BV st (Function.update x (coordEquivFin V m D (.thin a i)) true) w =
          confC2SelfCount E BV st (Function.update x (coordEquivFin V m D (.thin a i)) false) w := by
        unfold confC2SelfCount
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [degActCard_update_of_ne x w j (.thin a i) true (fun _ _ _ _ h => by cases h),
            degActCard_update_of_ne x w j (.thin a i) false (fun _ _ _ _ h => by cases h)]
      rw [heq, sub_self, abs_zero]
    | dum v i =>
      simp only [c]
      have heq : confC2SelfCount E BV st (Function.update x (coordEquivFin V m D (.dum v i)) true) w =
          confC2SelfCount E BV st (Function.update x (coordEquivFin V m D (.dum v i)) false) w := by
        unfold confC2SelfCount
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [degActCard_update_of_ne x w j (.dum v i) true (fun _ _ _ _ h => by cases h),
            degActCard_update_of_ne x w j (.dum v i) false (fun _ _ _ _ h => by cases h)]
      rw [heq, sub_self, abs_zero]
    | ph a =>
      simp only [c]
      have heq : confC2SelfCount E BV st (Function.update x (coordEquivFin V m D (.ph a)) true) w =
          confC2SelfCount E BV st (Function.update x (coordEquivFin V m D (.ph a)) false) w := by
        unfold confC2SelfCount
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [degActCard_update_of_ne x w j (.ph a) true (fun _ _ _ _ h => by cases h),
            degActCard_update_of_ne x w j (.ph a) false (fun _ _ _ _ h => by cases h)]
      rw [heq, sub_self, abs_zero]
  have hV : ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c u) ^ 2 ≤ 4 * η * D0 := by
    rw [sum_coord_eq]
    have hthin : ∑ a : Fin m, ∑ j : Fin D, pv (coordEquivFin V m D (.thin a j)) * (c (.thin a j)) ^ 2 = 0 := by simp [c]
    have hdum : ∑ v : V, ∑ j : Fin D, pv (coordEquivFin V m D (.dum v j)) * (c (.dum v j)) ^ 2 = 0 := by simp [c]
    have hph : ∑ a : Fin m, pv (coordEquivFin V m D (.ph a)) * (c (.ph a)) ^ 2 = 0 := by simp [c]
    rw [hthin, hdum, hph, add_zero, add_zero, add_zero]
    calc ∑ a : Fin m, ∑ i : Fin D, pv (coordEquivFin V m D (.act a i)) * (c (.act a i)) ^ 2
        = 4 * ∑ a ∈ Hw, ((st.L_cur a).card : ℝ) * p := by
          rw [← Finset.sum_subset (Finset.subset_univ Hw), Finset.mul_sum]
          · refine Finset.sum_congr rfl fun a ha => ?_
            have haH : a ∈ st.H_cur := (Finset.mem_filter.mp ha).1
            rw [← Finset.sum_subset (Finset.subset_univ (st.L_cur a))]
            · calc ∑ i ∈ st.L_cur a, pv (coordEquivFin V m D (.act a i)) * (c (.act a i)) ^ 2
                  = ∑ _i ∈ st.L_cur a, (4 * p) := Finset.sum_congr rfl fun i hi => by
                      simp [c, pv, pVec_apply, pCoordOf, ha, haH, hi, p]; ring
                _ = 4 * (((st.L_cur a).card : ℝ) * p) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
            · intro i _ hi; simp [c, hi]
          · intro a _ ha; refine Finset.sum_eq_zero fun i _ => by simp [c, ha]
      _ ≤ 4 * ∑ _a ∈ Hw, η := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a ha => listCard_mul_pAct_le ctx a (Finset.mem_filter.mp ha).1)
          (by norm_num)
      _ = 4 * ((Hw.card : ℝ) * η) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (D0 * η) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHw_le hη0.le) (by norm_num)
      _ = 4 * η * D0 := by ring
  let ts : ℝ := 4 * (r : ℝ) ^ 2 * η ^ 2 * D0
  have hts_pos : 0 < ts := by positivity
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hμ' : prodExp pv (fun x => confC2SelfCount E BV st x w) ≤ (r : ℝ) ^ 2 * η ^ 2 * D0 := by
    have : 0 ≤ η ^ 2 * D0 := by positivity
    nlinarith
  have h5 : 5 * (r : ℝ) ^ 2 * η ^ 2 * D0 = (r : ℝ) ^ 2 * η ^ 2 * D0 + ts := by dsimp only [ts]; ring
  rw [h5]
  have hV_nn : 0 ≤ ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c u) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hp0 _) (sq_nonneg _)
  have hden_pos : 0 < 4 * (∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c u) ^ 2) + 2 * 2 * ts := by
    linarith
  have htail := prodProb_upper_tail_coord_of_bounds hp0 hp1
    (fun x => confC2SelfCount E BV st x w) c 2 hC (by norm_num) hlip hts_pos hμ' hV hden_pos
  refine le_trans htail ?_
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
  dsimp only [ts]
  have hr2η : (r : ℝ) ^ 2 * η ≤ 1 := le_trans (r_sq_mul_η_le ctx) (by norm_num)
  calc (r : ℝ) ^ 4 * η ^ 3 * D0 / 4 * (4 * (4 * η * D0) + 2 * 2 * (4 * (r : ℝ) ^ 2 * η ^ 2 * D0))
      = (4 + 4 * ((r : ℝ) ^ 2 * η)) * ((r : ℝ) ^ 4 * η ^ 4 * D0 ^ 2) := by ring
    _ ≤ 16 * ((r : ℝ) ^ 4 * η ^ 4 * D0 ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (4 * (r : ℝ) ^ 2 * η ^ 2 * D0) ^ 2 := by ring

lemma prodProb_confC2Other_gt {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (w : V) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => confC2OtherCount E BV st x w > 5 * (r : ℝ) ^ 2 * η ^ 2 * D0) ≤
      Real.exp (-(η * D0 / 6)) + Real.exp (-((r : ℝ) * η ^ 2 * D0 / 2)) := by
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  let p := pAct r η D0 t ε_t
  let Hw : Finset (Fin m) := st.H_cur.filter (fun a => w ∈ E a)
  have hp0 := pVec_nonneg ctx
  have hp1 := pVec_le_one ctx
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  have hD0_pos : 0 < D0 := D0_pos ctx
  have hη0 := ctx.hη0
  have hHw_le : (Hw.card : ℝ) ≤ D0 := by
    have hsub : Hw ⊆ Finset.univ.filter (fun a : Fin m => w ∈ E a) := by
      intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (ctx.hdeg_D0 w)
  let PairsW : Finset (Fin m × Fin D) := (Hw.sigma (fun a => st.L_cur a)).map
    ⟨fun ⟨a, i⟩ => (a, i), fun ⟨a1, i1⟩ ⟨a2, i2⟩ h => by injection h with h1 h2; subst h1; subst h2; rfl⟩
  let S1 : Finset (Fin (Fintype.card (Coord V m D))) :=
    PairsW.image (fun ai => coordEquivFin V m D (.act ai.1 ai.2))
  let Good1 : (Fin (Fintype.card (Coord V m D)) → Bool) → Prop :=
    fun x0 => ((S1.filter (fun k => x0 k = true)).card : ℝ) ≤ 2 * η * D0
  have hinj_pair : Function.Injective (fun ai : Fin m × Fin D => coordEquivFin V m D (.act ai.1 ai.2)) := by
    intro ⟨a1, i1⟩ ⟨a2, i2⟩ h
    have h' := (coordEquivFin V m D).injective h
    injection h' with ha hi; subst ha; subst hi; rfl
  have hmem_PairsW : ∀ (a : Fin m) (i : Fin D), (a, i) ∈ PairsW ↔ a ∈ Hw ∧ i ∈ st.L_cur a := by
    intro a i; simp [PairsW]
  have hcond_le := prodProb_cond_le hp0 hp1 S1 Good1
    (fun x => confC2OtherCount E BV st x w > 5 * (r : ℝ) ^ 2 * η ^ 2 * D0)
    (Real.exp_nonneg _)
    (by
      intro x0 hgood1
      let pc := pCond pv S1 x0
      have hpc0 := pCond_nonneg hp0 S1 x0
      have hpc1 := pCond_le_one hp1 S1 x0
      let A0 : Finset (Fin m × Fin D) := PairsW.filter (fun ai => actB x0 ai.1 ai.2 = true)
      have hA0_le : (A0.card : ℝ) ≤ 2 * η * D0 := by
        have hnat : A0.card = (S1.filter (fun k => x0 k = true)).card := by
          rw [← Finset.card_image_of_injective A0 hinj_pair]
          congr 1; ext k
          simp only [Finset.mem_image, Finset.mem_filter, S1, A0, actB]
          constructor
          · rintro ⟨ai, ⟨hai, hxai⟩, rfl⟩; exact ⟨⟨ai, hai, rfl⟩, hxai⟩
          · rintro ⟨⟨ai, hai, rfl⟩, hxai⟩; exact ⟨ai, ⟨hai, hxai⟩, rfl⟩
        have hcard : (A0.card : ℝ) = ((S1.filter (fun k => x0 k = true)).card : ℝ) := by exact_mod_cast hnat
        rw [hcard]; exact hgood1
      let f0 : (Fin (Fintype.card (Coord V m D)) → Bool) → ℝ := fun x =>
        ((A0.filter (fun ai => ∃ b ∈ st.H_cur, w ∉ E b ∧
            ((E ai.1 \ {w}) ∩ E b).Nonempty ∧ actOn E BV st x b ai.2)).card : ℝ)
      have hle_prob : prodProb pc (fun x => confC2OtherCount E BV st x w > 5 * (r : ℝ) ^ 2 * η ^ 2 * D0) ≤
          prodProb pc (fun x => f0 x > 5 * (r : ℝ) ^ 2 * η ^ 2 * D0) := by
        rw [prodProb_eq_prodExp_ite, prodProb_eq_prodExp_ite]
        rw [prodExp_pCond_congr pv S1 x0 _ (fun x =>
          if (∀ k ∈ S1, x k = x0 k) ∧ confC2OtherCount E BV st x w > 5 * (r : ℝ) ^ 2 * η ^ 2 * D0
          then (1 : ℝ) else 0) (fun x hx => by
            dsimp only
            by_cases hgt : confC2OtherCount E BV st x w > 5 * (r : ℝ) ^ 2 * η ^ 2 * D0
            · rw [if_pos hgt, if_pos ⟨hx, hgt⟩]
            · rw [if_neg hgt, if_neg (fun h => hgt h.2)])]
        refine prodExp_mono hpc0 hpc1 fun x => ?_
        by_cases h1 : (∀ k ∈ S1, x k = x0 k) ∧ confC2OtherCount E BV st x w > 5 * (r : ℝ) ^ 2 * η ^ 2 * D0
        · rcases h1 with ⟨hxS, hgt⟩
          have hle_f0 : confC2OtherCount E BV st x w ≤ f0 x := by
            unfold confC2OtherCount; dsimp only [f0]
            have hsub_img : st.H_cur.filter (fun a => w ∈ E a ∧
                  ∃ i ∈ st.L_cur a, actOn E BV st x a i ∧
                  ∃ b ∈ st.H_cur, w ∉ E b ∧ ((E a \ {w}) ∩ E b).Nonempty ∧ actOn E BV st x b i) ⊆
                (A0.filter (fun ai => ∃ b ∈ st.H_cur, w ∉ E b ∧
                  ((E ai.1 \ {w}) ∩ E b).Nonempty ∧ actOn E BV st x b ai.2)).image Prod.fst := by
              intro a ha
              rcases Finset.mem_filter.mp ha with ⟨haH, hwa, i, hiL, ha_act, hex⟩
              have haiP : (a, i) ∈ PairsW := (hmem_PairsW a i).mpr ⟨Finset.mem_filter.mpr ⟨haH, hwa⟩, hiL⟩
              have hS : coordEquivFin V m D (.act a i) ∈ S1 := Finset.mem_image.mpr ⟨(a, i), haiP, rfl⟩
              have hx0 : actB x0 a i = true := by dsimp only [actB]; rw [← hxS _ hS]; exact ha_act.2.2
              exact Finset.mem_image.mpr ⟨(a, i),
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haiP, hx0⟩, hex⟩, rfl⟩
            exact_mod_cast le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
          rw [if_pos ⟨hxS, hgt⟩, if_pos (lt_of_lt_of_le hgt hle_f0)]
        · rw [if_neg h1]; split_ifs <;> norm_num
      refine le_trans hle_prob ?_
      have hpc_act_notW : ∀ (b : Fin m) (i : Fin D), w ∉ E b →
          pc (coordEquivFin V m D (.act b i)) = pCoordOf E BV st r η p (.act b i) := by
        intro b i hwb
        have hnotS : coordEquivFin V m D (.act b i) ∉ S1 := by
          simp only [S1, Finset.mem_image]
          rintro ⟨⟨a, j⟩, haj, h⟩
          have h' := (coordEquivFin V m D).injective h
          injection h' with hab _; subst hab
          exact hwb (Finset.mem_filter.mp ((hmem_PairsW a j).mp haj).1).2
        simp [pc, pCond, hnotS, pv, pVec_apply, p]
      have hμ_f0 : prodExp pc f0 ≤ 2 * (r : ℝ) * η ^ 2 * D0 := by
        have hpt : ∀ x, f0 x ≤ ∑ ai ∈ A0, ∑ u ∈ E ai.1 \ {w},
            ∑ b ∈ st.H_cur.filter (fun b => w ∉ E b ∧ u ∈ E b ∧ ai.2 ∈ st.L_cur b),
              if x (coordEquivFin V m D (.act b ai.2)) = true then (1 : ℝ) else 0 := by
          intro x
          dsimp only [f0]; rw [Finset.card_filter]; push_cast
          refine Finset.sum_le_sum fun ai _ => ?_
          by_cases hex : ∃ b ∈ st.H_cur, w ∉ E b ∧ ((E ai.1 \ {w}) ∩ E b).Nonempty ∧ actOn E BV st x b ai.2
          · rw [if_pos hex]
            rcases hex with ⟨b, hbH, hwb, ⟨u, hu⟩, _, hbiL, hxb⟩
            rcases Finset.mem_inter.mp hu with ⟨hu1, hu2⟩
            have hinner : (1 : ℝ) ≤ ∑ b' ∈ st.H_cur.filter (fun b' => w ∉ E b' ∧ u ∈ E b' ∧ ai.2 ∈ st.L_cur b'),
                if x (coordEquivFin V m D (.act b' ai.2)) = true then (1 : ℝ) else 0 := by
              have hmem : b ∈ st.H_cur.filter (fun b' => w ∉ E b' ∧ u ∈ E b' ∧ ai.2 ∈ st.L_cur b') :=
                Finset.mem_filter.mpr ⟨hbH, hwb, hu2, hbiL⟩
              have hle := Finset.single_le_sum
                (f := fun b' => if x (coordEquivFin V m D (.act b' ai.2)) = true then (1 : ℝ) else 0)
                (fun b' _ => by dsimp only; split_ifs <;> norm_num) hmem
              dsimp only at hle
              dsimp only [actB] at hxb
              rw [if_pos hxb] at hle; exact hle
            have houter := Finset.single_le_sum
              (f := fun u' => ∑ b' ∈ st.H_cur.filter (fun b' => w ∉ E b' ∧ u' ∈ E b' ∧ ai.2 ∈ st.L_cur b'),
                if x (coordEquivFin V m D (.act b' ai.2)) = true then (1 : ℝ) else 0)
              (fun u' _ => Finset.sum_nonneg fun b' _ => by split_ifs <;> norm_num) hu1
            exact le_trans hinner houter
          · rw [if_neg hex]
            exact Finset.sum_nonneg fun u' _ => Finset.sum_nonneg fun b' _ => by split_ifs <;> norm_num
        calc prodExp pc f0
            ≤ prodExp pc (fun x => ∑ ai ∈ A0, ∑ u ∈ E ai.1 \ {w},
                ∑ b ∈ st.H_cur.filter (fun b => w ∉ E b ∧ u ∈ E b ∧ ai.2 ∈ st.L_cur b),
                  if x (coordEquivFin V m D (.act b ai.2)) = true then (1 : ℝ) else 0) :=
              prodExp_mono hpc0 hpc1 hpt
          _ = ∑ ai ∈ A0, ∑ u ∈ E ai.1 \ {w},
                ∑ b ∈ st.H_cur.filter (fun b => w ∉ E b ∧ u ∈ E b ∧ ai.2 ∈ st.L_cur b),
                  prodExp pc (fun x => if x (coordEquivFin V m D (.act b ai.2)) = true then (1 : ℝ) else 0) := by
              rw [prodExp_sum]
              refine Finset.sum_congr rfl fun ai _ => ?_
              rw [prodExp_sum]
              refine Finset.sum_congr rfl fun u _ => prodExp_sum pc _ _
          _ ≤ ∑ _ai ∈ A0, (r : ℝ) * η := by
              refine Finset.sum_le_sum fun ai _ => ?_
              calc ∑ u ∈ E ai.1 \ {w},
                      ∑ b ∈ st.H_cur.filter (fun b => w ∉ E b ∧ u ∈ E b ∧ ai.2 ∈ st.L_cur b),
                        prodExp pc (fun x => if x (coordEquivFin V m D (.act b ai.2)) = true then (1 : ℝ) else 0)
                  = ∑ u ∈ E ai.1 \ {w},
                      ((st.H_cur.filter (fun b => w ∉ E b ∧ u ∈ E b ∧ ai.2 ∈ st.L_cur b)).card : ℝ) * p := by
                    refine Finset.sum_congr rfl fun u _ => ?_
                    calc ∑ b ∈ st.H_cur.filter (fun b => w ∉ E b ∧ u ∈ E b ∧ ai.2 ∈ st.L_cur b),
                            prodExp pc (fun x => if x (coordEquivFin V m D (.act b ai.2)) = true then (1 : ℝ) else 0)
                        = ∑ _b ∈ st.H_cur.filter (fun b => w ∉ E b ∧ u ∈ E b ∧ ai.2 ∈ st.L_cur b), p := by
                          refine Finset.sum_congr rfl fun b hb => ?_
                          have hb' := Finset.mem_filter.mp hb
                          rw [prodExp_bit_true, hpc_act_notW b ai.2 hb'.2.1]
                          simp [pCoordOf, hb'.1, hb'.2.2.2]
                      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ∑ _u ∈ E ai.1 \ {w}, η := by
                    refine Finset.sum_le_sum fun u _ => ?_
                    have hsub : st.H_cur.filter (fun b => w ∉ E b ∧ u ∈ E b ∧ ai.2 ∈ st.L_cur b) ⊆
                        st.H_cur.filter (fun b => u ∈ E b ∧ ai.2 ∈ st.L_cur b) := by
                      intro b hb; rcases Finset.mem_filter.mp hb with ⟨h1, _, h2, h3⟩
                      exact Finset.mem_filter.mpr ⟨h1, h2, h3⟩
                    have hcard_le : ((st.H_cur.filter (fun b => w ∉ E b ∧ u ∈ E b ∧ ai.2 ∈ st.L_cur b)).card : ℝ) ≤
                        (availDeg E st.H_cur st.L_cur u ai.2 : ℝ) := by exact_mod_cast Finset.card_le_card hsub
                    refine le_trans (mul_le_mul_of_nonneg_right hcard_le (pAct_pos ctx).le) ?_
                    by_cases hu : u ∈ st.U_cur ai.2
                    · have hzero : availDeg E st.H_cur st.L_cur u ai.2 = 0 := by
                        unfold availDeg
                        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                        intro b hb ⟨hub, hbi⟩
                        exact Finset.disjoint_left.mp (st.hListDisj b hb ai.2 hbi) hub hu
                      simp [hzero, hη0.le]
                    · exact availDeg_mul_pAct_le ctx ai.2 u hu
                _ = ((E ai.1 \ {w}).card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (r : ℝ) * η := mul_le_mul_of_nonneg_right
                    (by exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) (ctx.hcard ai.1)) hη0.le
          _ = (A0.card : ℝ) * ((r : ℝ) * η) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * η * D0) * ((r : ℝ) * η) := mul_le_mul_of_nonneg_right hA0_le (by positivity)
          _ = 2 * (r : ℝ) * η ^ 2 * D0 := by ring
      let c0 : Coord V m D → ℝ := fun u =>
        match u with
        | .act b i =>
            if b ∈ st.H_cur ∧ w ∉ E b ∧ i ∈ st.L_cur b ∧
                ∃ a : Fin m, (a, i) ∈ A0 ∧ ((E a \ {w}) ∩ E b).Nonempty
            then (r : ℝ) else 0
        | _ => 0
      have hc0_le : ∀ u, c0 u ≤ (r : ℝ) := fun u => by
        cases u with
        | act b i => simp only [c0]; split_ifs <;> linarith
        | _ => simp only [c0]; positivity
      have hlip0 : ∀ x u, |f0 (Function.update x (coordEquivFin V m D u) true) -
          f0 (Function.update x (coordEquivFin V m D u) false)| ≤ c0 u := by
        intro x u
        cases u with
        | act b i =>
          by_cases hcond : b ∈ st.H_cur ∧ w ∉ E b ∧ i ∈ st.L_cur b ∧
              ∃ a : Fin m, (a, i) ∈ A0 ∧ ((E a \ {w}) ∩ E b).Nonempty
          · rcases hcond with ⟨hbH, hwb, hbiL, hex_a⟩
            simp only [c0, hbH, hwb, hbiL, hex_a, and_self, ↓reduceIte]
            let Hit : Finset (Fin m × Fin D) :=
              A0.filter (fun ai => ai.2 = i ∧ ((E ai.1 \ {w}) ∩ E b).Nonempty)
            have hHit_le : (Hit.card : ℝ) ≤ (r : ℝ) := by
              have hcard_nat : Hit.card ≤ (E b).card := by
                have hex_u : ∀ ai ∈ Hit, ∃ u ∈ E b, u ∈ E ai.1 \ {w} := by
                  intro ai hai
                  rcases (Finset.mem_filter.mp hai).2.2 with ⟨u, hu⟩
                  exact ⟨u, (Finset.mem_inter.mp hu).2, (Finset.mem_inter.mp hu).1⟩
                classical
                let f_u : Fin m × Fin D → V := fun ai =>
                  if h : ai ∈ Hit then (hex_u ai h).choose else w
                have hmaps : Set.MapsTo f_u Hit (E b) := by
                  intro ai hai
                  have hai' : ai ∈ Hit := Finset.mem_coe.mp hai
                  rw [Finset.mem_coe]
                  dsimp only [f_u]; rw [dif_pos hai']
                  exact (hex_u ai hai').choose_spec.1
                have hinj_u : Set.InjOn f_u Hit := by
                  intro ai1 h1 ai2 h2 heq
                  have h1' : ai1 ∈ Hit := Finset.mem_coe.mp h1
                  have h2' : ai2 ∈ Hit := Finset.mem_coe.mp h2
                  dsimp only [f_u] at heq
                  rw [dif_pos h1', dif_pos h2'] at heq
                  have hu1 := (hex_u ai1 h1').choose_spec.2
                  have hu2 := (hex_u ai2 h2').choose_spec.2
                  rw [heq] at hu1
                  have hu_ne_w : (hex_u ai2 h2').choose ≠ w :=
                    Finset.not_mem_singleton.mp (Finset.mem_sdiff.mp hu2).2
                  have hw1 : w ∈ E ai1.1 :=
                    (Finset.mem_filter.mp ((hmem_PairsW ai1.1 ai1.2).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1').1).1).1).2
                  have hw2 : w ∈ E ai2.1 :=
                    (Finset.mem_filter.mp ((hmem_PairsW ai2.1 ai2.2).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2').1).1).1).2
                  have ha_eq : ai1.1 = ai2.1 :=
                    ctx.hlin.2 _ w hu_ne_w ai1.1 ai2.1 (Finset.mem_sdiff.mp hu1).1 hw1 (Finset.mem_sdiff.mp hu2).1 hw2
                  have hi_eq : ai1.2 = ai2.2 :=
                    ((Finset.mem_filter.mp h1').2.1).trans ((Finset.mem_filter.mp h2').2.1).symm
                  exact Prod.ext ha_eq hi_eq
                exact Finset.card_le_card_of_injOn f_u hmaps hinj_u
              exact_mod_cast le_trans hcard_nat (ctx.hcard b)
            refine le_trans (abs_card_sub_le _ _ Hit ?_ ?_) hHit_le
            · intro ai hai
              rcases Finset.mem_sdiff.mp hai with ⟨h1, h2'⟩
              rcases Finset.mem_filter.mp h1 with ⟨hai0, b', hb'H, hwb', hinter, hb'H', hb'L, hxb'⟩
              by_contra hnotHit
              apply h2'
              refine Finset.mem_filter.mpr ⟨hai0, b', hb'H, hwb', hinter, hb'H', hb'L, ?_⟩
              have hneq : coordEquivFin V m D (.act b' ai.2) ≠ coordEquivFin V m D (.act b i) := by
                intro h; have h' := (coordEquivFin V m D).injective h
                injection h' with hb_eq hi_eq; subst hb_eq; subst hi_eq
                exact hnotHit (Finset.mem_filter.mpr ⟨hai0, rfl, hinter⟩)
              simpa [actB, Function.update_of_ne hneq] using hxb'
            · intro ai hai
              rcases Finset.mem_sdiff.mp hai with ⟨h1, h2'⟩
              rcases Finset.mem_filter.mp h1 with ⟨hai0, b', hb'H, hwb', hinter, hb'H', hb'L, hxb'⟩
              by_contra hnotHit
              apply h2'
              refine Finset.mem_filter.mpr ⟨hai0, b', hb'H, hwb', hinter, hb'H', hb'L, ?_⟩
              have hneq : coordEquivFin V m D (.act b' ai.2) ≠ coordEquivFin V m D (.act b i) := by
                intro h; have h' := (coordEquivFin V m D).injective h
                injection h' with hb_eq hi_eq; subst hb_eq; subst hi_eq
                exact hnotHit (Finset.mem_filter.mpr ⟨hai0, rfl, hinter⟩)
              simpa [actB, Function.update_of_ne hneq] using hxb'
          · simp only [c0, hcond, ↓reduceIte]
            have heq : f0 (Function.update x (coordEquivFin V m D (.act b i)) true) =
                f0 (Function.update x (coordEquivFin V m D (.act b i)) false) := by
              dsimp only [f0]; congr 2
              refine Finset.filter_congr fun ai hai => exists_congr fun b' =>
                and_congr_right fun hb'H => and_congr_right fun hwb' =>
                and_congr_right fun hinter => ?_
              by_cases hbi : b' = b ∧ ai.2 = i
              · rcases hbi with ⟨rfl, rfl⟩
                by_cases hbL : ai.2 ∈ st.L_cur b'
                · exact absurd ⟨hb'H, hwb', hbL, ai.1, hai, hinter⟩ hcond
                · simp [actOn, hbL]
              · have hneq : coordEquivFin V m D (.act b' ai.2) ≠ coordEquivFin V m D (.act b i) := by
                  intro h; have h' := (coordEquivFin V m D).injective h
                  injection h' with hb_eq hi_eq; exact hbi ⟨hb_eq, hi_eq⟩
                simp [actOn, actB, Function.update_of_ne hneq]
            rw [heq, sub_self, abs_zero]
        | thin b i =>
          simp only [c0]
          have heq : f0 (Function.update x (coordEquivFin V m D (.thin b i)) true) =
              f0 (Function.update x (coordEquivFin V m D (.thin b i)) false) := by
            dsimp only [f0]; congr 2
            refine Finset.filter_congr fun ai _ => exists_congr fun b' =>
              and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
            have hneq : coordEquivFin V m D (.act b' ai.2) ≠ coordEquivFin V m D (.thin b i) :=
              fun h => absurd ((coordEquivFin V m D).injective h) (by simp)
            simp [actOn, actB, Function.update_of_ne hneq]
          rw [heq, sub_self, abs_zero]
        | dum v i =>
          simp only [c0]
          have heq : f0 (Function.update x (coordEquivFin V m D (.dum v i)) true) =
              f0 (Function.update x (coordEquivFin V m D (.dum v i)) false) := by
            dsimp only [f0]; congr 2
            refine Finset.filter_congr fun ai _ => exists_congr fun b' =>
              and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
            have hneq : coordEquivFin V m D (.act b' ai.2) ≠ coordEquivFin V m D (.dum v i) :=
              fun h => absurd ((coordEquivFin V m D).injective h) (by simp)
            simp [actOn, actB, Function.update_of_ne hneq]
          rw [heq, sub_self, abs_zero]
        | ph b =>
          simp only [c0]
          have heq : f0 (Function.update x (coordEquivFin V m D (.ph b)) true) =
              f0 (Function.update x (coordEquivFin V m D (.ph b)) false) := by
            dsimp only [f0]; congr 2
            refine Finset.filter_congr fun ai _ => exists_congr fun b' =>
              and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
            have hneq : coordEquivFin V m D (.act b' ai.2) ≠ coordEquivFin V m D (.ph b) :=
              fun h => absurd ((coordEquivFin V m D).injective h) (by simp)
            simp [actOn, actB, Function.update_of_ne hneq]
          rw [heq, sub_self, abs_zero]
      have hV0 : ∑ u : Coord V m D, pc (coordEquivFin V m D u) * (c0 u) ^ 2 ≤
          2 * (r : ℝ) ^ 3 * η ^ 2 * D0 := by
        rw [sum_coord_eq]
        have hthin : ∑ a : Fin m, ∑ j : Fin D, pc (coordEquivFin V m D (.thin a j)) * (c0 (.thin a j)) ^ 2 = 0 := by simp [c0]
        have hdum : ∑ v : V, ∑ j : Fin D, pc (coordEquivFin V m D (.dum v j)) * (c0 (.dum v j)) ^ 2 = 0 := by simp [c0]
        have hph : ∑ a : Fin m, pc (coordEquivFin V m D (.ph a)) * (c0 (.ph a)) ^ 2 = 0 := by simp [c0]
        rw [hthin, hdum, hph, add_zero, add_zero, add_zero]
        let HitPairs : Finset (Fin m × Fin D) :=
          Finset.univ.filter (fun bi => bi.1 ∈ st.H_cur ∧ w ∉ E bi.1 ∧ bi.2 ∈ st.L_cur bi.1 ∧
            ∃ a : Fin m, (a, bi.2) ∈ A0 ∧ ((E a \ {w}) ∩ E bi.1).Nonempty)
        have hsum_eq : ∑ b : Fin m, ∑ i : Fin D,
            pc (coordEquivFin V m D (.act b i)) * (c0 (.act b i)) ^ 2 =
            (HitPairs.card : ℝ) * (p * (r : ℝ) ^ 2) := by
          rw [← Fintype.sum_prod_type', ← Finset.sum_subset (Finset.subset_univ HitPairs)]
          · calc ∑ bi ∈ HitPairs, pc (coordEquivFin V m D (.act bi.1 bi.2)) * (c0 (.act bi.1 bi.2)) ^ 2
                = ∑ _bi ∈ HitPairs, (p * (r : ℝ) ^ 2) := by
                  refine Finset.sum_congr rfl fun bi hbi => ?_
                  have hbi' := (Finset.mem_filter.mp hbi).2
                  rw [hpc_act_notW bi.1 bi.2 hbi'.2.1]
                  simp [c0, pCoordOf, hbi'.1, hbi'.2.1, hbi'.2.2.1, hbi'.2.2.2]
              _ = (HitPairs.card : ℝ) * (p * (r : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          · intro bi _ hbi
            have : ¬ (bi.1 ∈ st.H_cur ∧ w ∉ E bi.1 ∧ bi.2 ∈ st.L_cur bi.1 ∧
                ∃ a : Fin m, (a, bi.2) ∈ A0 ∧ ((E a \ {w}) ∩ E bi.1).Nonempty) :=
              fun h => hbi (Finset.mem_filter.mpr ⟨Finset.mem_univ bi, h⟩)
            simp [c0, this]
        rw [hsum_eq]
        have hHit_sub : HitPairs ⊆ A0.biUnion (fun ai =>
            (E ai.1 \ {w}).biUnion (fun u =>
              (st.H_cur.filter (fun b => u ∈ E b ∧ ai.2 ∈ st.L_cur b)).image (fun b => (b, ai.2)))) := by
          intro ⟨b, i⟩ hbi
          rcases (Finset.mem_filter.mp hbi).2 with ⟨hbH, _, hbiL, a, hai0, ⟨u, hu⟩⟩
          rcases Finset.mem_inter.mp hu with ⟨hu1, hu2⟩
          exact Finset.mem_biUnion.mpr ⟨(a, i), hai0,
            Finset.mem_biUnion.mpr ⟨u, hu1,
              Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hbH, hu2, hbiL⟩, rfl⟩⟩⟩
        have hHit_r : (HitPairs.card : ℝ) ≤
            ∑ ai ∈ A0, ∑ u ∈ E ai.1 \ {w}, (availDeg E st.H_cur st.L_cur u ai.2 : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hHit_sub)
            (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun ai _ =>
              le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun u _ => Finset.card_image_le)))
        calc (HitPairs.card : ℝ) * (p * (r : ℝ) ^ 2)
            = ((HitPairs.card : ℝ) * p) * (r : ℝ) ^ 2 := by ring
          _ ≤ ((∑ ai ∈ A0, ∑ u ∈ E ai.1 \ {w}, (availDeg E st.H_cur st.L_cur u ai.2 : ℝ)) * p) * (r : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHit_r (pAct_pos ctx).le) (sq_nonneg _)
          _ = (∑ ai ∈ A0, ∑ u ∈ E ai.1 \ {w}, (availDeg E st.H_cur st.L_cur u ai.2 : ℝ) * p) * (r : ℝ) ^ 2 := by
              rw [Finset.sum_mul]; congr 1
              refine Finset.sum_congr rfl fun ai _ => Finset.sum_mul _ _ _
          _ ≤ (∑ _ai ∈ A0, ((r : ℝ) * η)) * (r : ℝ) ^ 2 := by
              refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun ai _ => ?_) (sq_nonneg _)
              calc ∑ u ∈ E ai.1 \ {w}, (availDeg E st.H_cur st.L_cur u ai.2 : ℝ) * p
                  ≤ ∑ _u ∈ E ai.1 \ {w}, η := by
                    refine Finset.sum_le_sum fun u _ => ?_
                    by_cases hu : u ∈ st.U_cur ai.2
                    · have hzero : availDeg E st.H_cur st.L_cur u ai.2 = 0 := by
                        unfold availDeg
                        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                        intro b hb ⟨hub, hbi⟩
                        exact Finset.disjoint_left.mp (st.hListDisj b hb ai.2 hbi) hub hu
                      simp [hzero, hη0.le]
                    · exact availDeg_mul_pAct_le ctx ai.2 u hu
                _ = ((E ai.1 \ {w}).card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (r : ℝ) * η := mul_le_mul_of_nonneg_right
                    (by exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) (ctx.hcard ai.1)) hη0.le
          _ = (A0.card : ℝ) * (r : ℝ) ^ 3 * η := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (2 * η * D0) * (r : ℝ) ^ 3 * η :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA0_le (by positivity)) hη0.le
          _ = 2 * (r : ℝ) ^ 3 * η ^ 2 * D0 := by ring
      let t0 : ℝ := 3 * (r : ℝ) ^ 2 * η ^ 2 * D0
      have ht0_pos : 0 < t0 := by positivity
      have hμ_f0' : prodExp pc f0 ≤ 2 * (r : ℝ) ^ 2 * η ^ 2 * D0 := by
        have : 0 ≤ 2 * (r : ℝ) * η ^ 2 * D0 := by positivity
        nlinarith
      have h5 : 5 * (r : ℝ) ^ 2 * η ^ 2 * D0 = 2 * (r : ℝ) ^ 2 * η ^ 2 * D0 + t0 := by
        dsimp only [t0]; ring
      rw [h5]
      have hV0_nn : 0 ≤ ∑ u : Coord V m D, pc (coordEquivFin V m D u) * (c0 u) ^ 2 :=
        Finset.sum_nonneg fun u _ => mul_nonneg (hpc0 _) (sq_nonneg _)
      have hden_pos : 0 < 4 * (∑ u : Coord V m D, pc (coordEquivFin V m D u) * (c0 u) ^ 2) + 2 * (r : ℝ) * t0 := by
        have : 0 < 2 * (r : ℝ) * t0 := by positivity
        linarith
      have htail := prodProb_upper_tail_coord_of_bounds hpc0 hpc1 f0 c0 (r : ℝ) hc0_le
        (by linarith) hlip0 ht0_pos hμ_f0' hV0 hden_pos
      refine le_trans htail ?_
      apply Real.exp_le_exp.mpr
      rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
      dsimp only [t0]
      calc (r : ℝ) * η ^ 2 * D0 / 2 * (4 * (2 * (r : ℝ) ^ 3 * η ^ 2 * D0) + 2 * (r : ℝ) * (3 * (r : ℝ) ^ 2 * η ^ 2 * D0))
          = 7 * ((r : ℝ) ^ 4 * η ^ 4 * D0 ^ 2) := by ring
        _ ≤ 9 * ((r : ℝ) ^ 4 * η ^ 4 * D0 ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (3 * (r : ℝ) ^ 2 * η ^ 2 * D0) ^ 2 := by ring)
  refine le_trans hcond_le (add_le_add ?_ le_rfl)
  have hS1_sum : ∑ k ∈ S1, pv k ≤ η * D0 := by
    rw [Finset.sum_image (fun ai1 _ ai2 _ h => hinj_pair h)]
    have heq : ∑ ai ∈ PairsW, pv (coordEquivFin V m D (.act ai.1 ai.2)) =
        ∑ a ∈ Hw, ((st.L_cur a).card : ℝ) * p := by
      calc ∑ ai ∈ PairsW, pv (coordEquivFin V m D (.act ai.1 ai.2))
          = ∑ x ∈ Hw.sigma (fun a => st.L_cur a), pv (coordEquivFin V m D (.act x.1 x.2)) := by
            simp [PairsW]
        _ = ∑ a ∈ Hw, ∑ i ∈ st.L_cur a, pv (coordEquivFin V m D (.act a i)) := Finset.sum_sigma _ _ _
        _ = ∑ a ∈ Hw, ((st.L_cur a).card : ℝ) * p := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have haH : a ∈ st.H_cur := (Finset.mem_filter.mp ha).1
            calc ∑ i ∈ st.L_cur a, pv (coordEquivFin V m D (.act a i))
                = ∑ _i ∈ st.L_cur a, p := Finset.sum_congr rfl fun i hi => by
                    simp [pv, pVec_apply, pCoordOf, haH, hi, p]
              _ = ((st.L_cur a).card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [heq]
    calc ∑ a ∈ Hw, ((st.L_cur a).card : ℝ) * p
        ≤ ∑ _a ∈ Hw, η := Finset.sum_le_sum fun a ha => listCard_mul_pAct_le ctx a (Finset.mem_filter.mp ha).1
      _ = (Hw.card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D0 * η := mul_le_mul_of_nonneg_right hHw_le hη0.le
      _ = η * D0 := by ring
  have hnotGood1 : prodProb pv (fun x => ¬ Good1 x) ≤
      prodProb pv (fun x => ((S1.filter (fun k => x k = true)).card : ℝ) -
        (∑ k ∈ S1, pv k) > η * D0) := by
    refine Conc.prodProb_mono hp0 hp1 fun x hx => ?_
    dsimp only [Good1] at hx; push_neg at hx; linarith
  have ht1_pos : 0 < η * D0 := by positivity
  have hcard_tail := prodProb_card_upper_tail pv hp0 hp1 S1 (η * D0) ht1_pos
  refine le_trans hnotGood1 (le_trans hcard_tail ?_)
  apply Real.exp_le_exp.mpr
  have hμ1_nn : 0 ≤ ∑ k ∈ S1, pv k := Finset.sum_nonneg fun k _ => hp0 k
  have hden1_pos : 0 < 4 * (∑ k ∈ S1, pv k) + 2 * (η * D0) := by linarith
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden1_pos]
  calc η * D0 / 6 * (4 * (∑ k ∈ S1, pv k) + 2 * (η * D0))
      ≤ η * D0 / 6 * (4 * (η * D0) + 2 * (η * D0)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (η * D0) ^ 2 := by ring

/-- Combined (C2) conflict tail bound:
`P(|((nextState x).H_cur \ H_act x).filter (w ∈ E ·)| > 20 * r^2 * η^2 * D0) ≤ 4 * exp(-η^3 * D0 / 4)`. -/
theorem prodProb_H_next_sdiff_act_deg_gt {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (w : V) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => ((((nextState E BV st x).H_cur \ H_act E BV st x).filter (fun a => w ∈ E a)).card : ℝ) >
        20 * (r : ℝ) ^ 2 * η ^ 2 * D0) ≤
      4 * Real.exp (-(η ^ 3 * D0 / 4)) := by
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  have hp0 := pVec_nonneg ctx
  have hp1 := pVec_le_one ctx
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  have hD0_pos : 0 < D0 := D0_pos ctx
  have hη0 := ctx.hη0
  have hη_ub := η_le_inv_16000 ctx
  have hsub : prodProb pv (fun x => ((((nextState E BV st x).H_cur \ H_act E BV st x).filter (fun a => w ∈ E a)).card : ℝ) >
        20 * (r : ℝ) ^ 2 * η ^ 2 * D0) ≤
      prodProb pv (fun x =>
        (confC2EdgeCount E BV st x w > 10 * (r : ℝ) ^ 2 * η ^ 2 * D0 ∨
         confC2SelfCount E BV st x w > 5 * (r : ℝ) ^ 2 * η ^ 2 * D0) ∨
        confC2OtherCount E BV st x w > 5 * (r : ℝ) ^ 2 * η ^ 2 * D0) := by
    refine Conc.prodProb_mono hp0 hp1 fun x hx => ?_
    have hdet := card_H_next_sdiff_act_deg_le (st := st) x w
    by_contra h
    push_neg at h
    rcases h with ⟨⟨h1, h2'⟩, h3⟩
    linarith
  have hor1 := Conc.prodProb_or_le hp0 hp1
    (fun x => confC2EdgeCount E BV st x w > 10 * (r : ℝ) ^ 2 * η ^ 2 * D0 ∨
              confC2SelfCount E BV st x w > 5 * (r : ℝ) ^ 2 * η ^ 2 * D0)
    (fun x => confC2OtherCount E BV st x w > 5 * (r : ℝ) ^ 2 * η ^ 2 * D0)
  have hor2 := Conc.prodProb_or_le hp0 hp1
    (fun x => confC2EdgeCount E BV st x w > 10 * (r : ℝ) ^ 2 * η ^ 2 * D0)
    (fun x => confC2SelfCount E BV st x w > 5 * (r : ℝ) ^ 2 * η ^ 2 * D0)
  have h1 := prodProb_confC2Edge_gt ctx w
  have h2' := prodProb_confC2Self_gt ctx w
  have h3 := prodProb_confC2Other_gt ctx w
  have hr4 : (1 : ℝ) ≤ (r : ℝ) ^ 4 := by
    have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hη3D : 0 ≤ η ^ 3 * D0 := by positivity
  have hexp1 : Real.exp (-((r : ℝ) ^ 4 * η ^ 3 * D0)) ≤ Real.exp (-(η ^ 3 * D0 / 4)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have hexp2 : Real.exp (-((r : ℝ) ^ 4 * η ^ 3 * D0 / 4)) ≤ Real.exp (-(η ^ 3 * D0 / 4)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have hexp3 : Real.exp (-(η * D0 / 6)) ≤ Real.exp (-(η ^ 3 * D0 / 4)) := by
    apply Real.exp_le_exp.mpr
    have hηD : 0 ≤ η * D0 := by positivity
    have : η ^ 2 / 4 ≤ 1 / 6 := by nlinarith
    nlinarith
  have hexp4 : Real.exp (-((r : ℝ) * η ^ 2 * D0 / 2)) ≤ Real.exp (-(η ^ 3 * D0 / 4)) := by
    apply Real.exp_le_exp.mpr
    have hη2D : 0 ≤ η ^ 2 * D0 := by positivity
    have : η / 4 ≤ (r : ℝ) / 2 := by linarith
    nlinarith
  calc prodProb pv (fun x => ((((nextState E BV st x).H_cur \ H_act E BV st x).filter (fun a => w ∈ E a)).card : ℝ) >
          20 * (r : ℝ) ^ 2 * η ^ 2 * D0)
      ≤ prodProb pv (fun x => confC2EdgeCount E BV st x w > 10 * (r : ℝ) ^ 2 * η ^ 2 * D0) +
        prodProb pv (fun x => confC2SelfCount E BV st x w > 5 * (r : ℝ) ^ 2 * η ^ 2 * D0) +
        prodProb pv (fun x => confC2OtherCount E BV st x w > 5 * (r : ℝ) ^ 2 * η ^ 2 * D0) :=
        le_trans hsub (le_trans hor1 (add_le_add hor2 le_rfl))
    _ ≤ Real.exp (-((r : ℝ) ^ 4 * η ^ 3 * D0)) +
        Real.exp (-((r : ℝ) ^ 4 * η ^ 3 * D0 / 4)) +
        (Real.exp (-(η * D0 / 6)) + Real.exp (-((r : ℝ) * η ^ 2 * D0 / 2))) :=
        add_le_add (add_le_add h1 h2') h3
    _ ≤ 4 * Real.exp (-(η ^ 3 * D0 / 4)) := by linarith

end ConfC2

end ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf1
