import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepModel
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepAct
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepActConc
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf1

/-!
# Conflict Tail Bounds (Part 2: C3) for the Rödl Nibble Step

Proves the exponential upper-tail bound for list survival conflicts:
* **(C3)** `|((nextState x).L_cur a \ L_act x a)| ≤ 20 * r^2 * η^2 * Dt`,

together with shared helpers (`availDeg_mul_pAct_le_any`, `sum_inter_mul_pAct_le`,
`exists_conflict_of_mem_U_act_sdiff_next`, `prodExp_exists_bit_le`) reused by `StepConf3`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf2

open scoped BigOperators
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepModel
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepAct
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepActConc
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf1

section LocalHelpers

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

/-- Available degree of `u` in colour `i` times `pAct` is always `≤ η` (even if `u ∈ U_cur i`). -/
lemma availDeg_mul_pAct_le_any {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (u : V) (i : Fin D) :
    (availDeg E st.H_cur st.L_cur u i : ℝ) * pAct r η D0 t ε_t ≤ η := by
  by_cases hu : u ∈ st.U_cur i
  · have hzero : availDeg E st.H_cur st.L_cur u i = 0 := by
      unfold availDeg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha ⟨hua, hia⟩
      exact Finset.disjoint_left.mp (st.hListDisj a ha i hia) hua hu
    simp [hzero, ctx.hη0.le]
  · exact availDeg_mul_pAct_le ctx i u hu

/-- Sum of `pAct` over all `b ∈ st.H_cur` intersecting a vertex set `T` with `i ∈ L_cur b`
is at most `T.card * η`. -/
lemma sum_inter_mul_pAct_le {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (T : Finset V) (i : Fin D) :
    ((st.H_cur.filter (fun b => (E b ∩ T).Nonempty ∧ i ∈ st.L_cur b)).card : ℝ) *
        pAct r η D0 t ε_t ≤ (T.card : ℝ) * η := by
  have hsub : st.H_cur.filter (fun b => (E b ∩ T).Nonempty ∧ i ∈ st.L_cur b) ⊆
      T.biUnion (fun u => st.H_cur.filter (fun b => u ∈ E b ∧ i ∈ st.L_cur b)) := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbH, ⟨u, hu⟩, hbi⟩
    rcases Finset.mem_inter.mp hu with ⟨hub, huT⟩
    exact Finset.mem_biUnion.mpr ⟨u, huT, Finset.mem_filter.mpr ⟨hbH, hub, hbi⟩⟩
  have hcard : ((st.H_cur.filter (fun b => (E b ∩ T).Nonempty ∧ i ∈ st.L_cur b)).card : ℝ) ≤
      ∑ u ∈ T, (availDeg E st.H_cur st.L_cur u i : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  calc ((st.H_cur.filter (fun b => (E b ∩ T).Nonempty ∧ i ∈ st.L_cur b)).card : ℝ) *
          pAct r η D0 t ε_t
      ≤ (∑ u ∈ T, (availDeg E st.H_cur st.L_cur u i : ℝ)) * pAct r η D0 t ε_t :=
        mul_le_mul_of_nonneg_right hcard (pAct_pos ctx).le
    _ = ∑ u ∈ T, (availDeg E st.H_cur st.L_cur u i : ℝ) * pAct r η D0 t ε_t :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _u ∈ T, η := Finset.sum_le_sum fun u _ => availDeg_mul_pAct_le_any ctx u i
    _ = (T.card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Any vertex `v ∈ U_act x i \ (nextState x).U_cur i` is covered by some `b ∈ st.H_cur`
with `actOn x b i` and `conflict x b i`. -/
lemma exists_conflict_of_mem_U_act_sdiff_next {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {st : NibbleState E BV} {x : Fin (Fintype.card (Coord V m D)) → Bool}
    {i : Fin D} {v : V}
    (hv : v ∈ U_act E BV st x i \ (nextState E BV st x).U_cur i) :
    ∃ b ∈ st.H_cur, v ∈ E b ∧ actOn E BV st x b i ∧ conflict E BV st x b i := by
  rcases Finset.mem_sdiff.mp hv with ⟨hv_act, hv_not_next⟩
  have hv_not_U : v ∉ st.U_cur i := fun h => hv_not_next (Finset.mem_union_left _ h)
  have hv_not_dum : dumB x v i ≠ true := by
    intro hd
    apply hv_not_next
    exact Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not_U⟩, hd⟩))
  simp only [U_act, Finset.mem_union, Finset.mem_filter,
    Finset.mem_sdiff, Finset.mem_univ, true_and] at hv_act
  rcases hv_act with hU | ⟨_, hd | ⟨b, hbH, hvb, hact⟩⟩
  · exact absurd hU hv_not_U
  · exact absurd hd hv_not_dum
  · have hnot_keep : ¬ keep E BV st x b i := by
      intro hk
      apply hv_not_next
      exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hbH, hk⟩, hvb⟩))
    have hconf : conflict E BV st x b i := by
      by_contra hnc; exact hnot_keep ⟨hact, hnc⟩
    exact ⟨b, hbH, hvb, hact, hconf⟩

/-- Bound on `prodExp` of an `∃` indicator over a finite set of coordinates. -/
lemma prodExp_exists_bit_le {N : ℕ} {p : Fin N → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (T : Finset (Fin N)) :
    prodExp p (fun x => if (∃ k ∈ T, x k = true) then (1 : ℝ) else 0) ≤ ∑ k ∈ T, p k := by
  have hpt : ∀ x : Fin N → Bool,
      (if (∃ k ∈ T, x k = true) then (1 : ℝ) else 0) ≤
        ∑ k ∈ T, (if x k = true then (1 : ℝ) else 0) := by
    intro x
    split_ifs with h
    · rcases h with ⟨k0, hk0, hxk0⟩
      have hle : (if x k0 = true then (1 : ℝ) else 0) ≤
          ∑ k ∈ T, (if x k = true then (1 : ℝ) else 0) :=
        Finset.single_le_sum (f := fun k => if x k = true then (1 : ℝ) else 0)
          (fun k _ => by dsimp only; split_ifs <;> norm_num) hk0
      rw [if_pos hxk0] at hle
      exact hle
    · exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
  calc prodExp p (fun x => if (∃ k ∈ T, x k = true) then (1 : ℝ) else 0)
      ≤ prodExp p (fun x => ∑ k ∈ T, (if x k = true then (1 : ℝ) else 0)) :=
        prodExp_mono hp0 hp1 hpt
    _ = ∑ k ∈ T, prodExp p (fun x => if x k = true then (1 : ℝ) else 0) := prodExp_sum p T _
    _ = ∑ k ∈ T, p k := Finset.sum_congr rfl fun k _ => prodExp_bit_true k

/-- Non-negative sum over a union is at most the sum of sums. -/
lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s1 s2 : Finset α}
    {f : α → ℝ} (hf : ∀ x ∈ s1 ∩ s2, 0 ≤ f x) :
    ∑ x ∈ s1 ∪ s2, f x ≤ (∑ x ∈ s1, f x) + (∑ x ∈ s2, f x) := by
  have h := Finset.sum_union_inter (s₁ := s1) (s₂ := s2) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s1 ∩ s2, f x := Finset.sum_nonneg hf
  linarith

end LocalHelpers

/-! ## (C3): Conflict Bound on List Survival `(nextState x).L_cur a \ L_act x a` -/

section ConfC3

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

private noncomputable def c3Ha (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (a : Fin m) : Finset (Fin m) :=
  st.H_cur.filter (fun b => (E b ∩ E a).Nonempty)

private noncomputable def c3Da (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (a : Fin m)
    (x : Fin (Fintype.card (Coord V m D)) → Bool) (i : Fin D) : ℕ :=
  ((c3Ha E BV st a).filter (fun b => actOn E BV st x b i)).card

private noncomputable def c3Wa (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (a : Fin m)
    (x : Fin (Fintype.card (Coord V m D)) → Bool) (b : Fin m) : ℕ :=
  ((st.L_cur a ∩ st.L_cur b).filter (fun i => actOn E BV st x b i)).card

private noncomputable def c3F1 (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (a : Fin m)
    (x : Fin (Fintype.card (Coord V m D)) → Bool) : ℝ :=
  (((st.L_cur a).filter (fun i => 2 ≤ c3Da E BV st a x i)).card : ℝ)

private noncomputable def c3F2 (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (a : Fin m)
    (x : Fin (Fintype.card (Coord V m D)) → Bool) : ℝ :=
  ∑ b ∈ c3Ha E BV st a, h2 (c3Wa E BV st a x b)

/-- Conditioning bound for `Good1 x ∧ Bad x` when `Good1` depends only on coordinates in `S`. -/
lemma prodProb_good_and_bad_le {N : ℕ} {p : Fin N → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    (S : Finset (Fin N))
    (Good1 Bad : (Fin N → Bool) → Prop) [DecidablePred Good1] [DecidablePred Bad]
    (hGood1 : ∀ x y, (∀ k ∈ S, x k = y k) → (Good1 x ↔ Good1 y))
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hcond : ∀ x0, Good1 x0 → prodProb (pCond p S x0) Bad ≤ δ) :
    prodProb p (fun x => Good1 x ∧ Bad x) ≤ δ := by
  have h1 : prodProb p (fun x => Good1 x ∧ Bad x) =
      prodExp p (fun x0 => prodProb (pCond p S x0) (fun x => Good1 x ∧ Bad x)) := by
    rw [prodProb_eq_prodExp_ite, ← prodExp_pCond p S]
    congr 1; ext x0; exact (prodProb_eq_prodExp_ite _ _).symm
  rw [h1, ← prodExp_const p δ]
  refine prodExp_mono hp0 hp1 fun x0 => ?_
  by_cases hg : Good1 x0
  · refine le_trans ?_ (hcond x0 hg)
    exact Conc.prodProb_mono (pCond_nonneg hp0 S x0) (pCond_le_one hp1 S x0) fun x hx => hx.2
  · have hzero : prodProb (pCond p S x0) (fun x => Good1 x ∧ Bad x) = 0 := by
      rw [prodProb_eq_prodExp_ite]
      trans prodExp (pCond p S x0) (fun _ => (0 : ℝ))
      · refine prodExp_pCond_congr p S x0 _ _ fun x hxy => ?_
        have hng : ¬ Good1 x := fun hx => hg ((hGood1 x x0 hxy).mp hx)
        simp [hng]
      · exact prodExp_const _ 0
    rw [hzero]; exact hδ0

lemma prodProb_congr_of_pCond {N : ℕ} {p : Fin N → ℝ}
    (_hp0 : ∀ k, 0 ≤ p k) (_hp1 : ∀ k, p k ≤ 1)
    (S : Finset (Fin N)) (x0 : Fin N → Bool)
    {P Q : (Fin N → Bool) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, (∀ k ∈ S, x k = x0 k) → (P x ↔ Q x)) :
    prodProb (pCond p S x0) P = prodProb (pCond p S x0) Q := by
  rw [prodProb_eq_prodExp_ite, prodProb_eq_prodExp_ite]
  exact prodExp_pCond_congr p S x0 _ _ fun x hxy => by simp [h x hxy]

private noncomputable def c3F3 (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (a : Fin m)
    (x : Fin (Fintype.card (Coord V m D)) → Bool) : ℝ :=
  ((((c3Ha E BV st a) ×ˢ st.L_cur a).filter (fun bi =>
    actOn E BV st x bi.1 bi.2 ∧ c3Wa E BV st a x bi.1 ≤ 1 ∧
    ∃ j ∈ st.L_cur bi.1 \ st.L_cur a, actOn E BV st x bi.1 j)).card : ℝ)

private noncomputable def c3F4 (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (a : Fin m)
    (x : Fin (Fintype.card (Coord V m D)) → Bool) : ℝ :=
  ((((c3Ha E BV st a) ×ˢ st.L_cur a).filter (fun bi =>
    actOn E BV st x bi.1 bi.2 ∧ c3Da E BV st a x bi.2 ≤ 1 ∧
    ∃ c ∈ st.H_cur \ c3Ha E BV st a, (E bi.1 ∩ E c).Nonempty ∧ actOn E BV st x c bi.2)).card : ℝ)

private noncomputable def c3SaPairs (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (a : Fin m) : Finset (Fin m × Fin D) :=
  ((c3Ha E BV st a) ×ˢ st.L_cur a).filter (fun bi => bi.2 ∈ st.L_cur bi.1)

private noncomputable def c3Sa (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (a : Fin m) : Finset (Fin (Fintype.card (Coord V m D))) :=
  (c3SaPairs E BV st a).image (fun bi => coordEquivFin V m D (.act bi.1 bi.2))

private lemma c3_ha_mul_p_le {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (a : Fin m) (i : Fin D) :
    (((c3Ha E BV st a).filter (fun b => i ∈ st.L_cur b)).card : ℝ) * pAct r η D0 t ε_t ≤
      (r : ℝ) * η := by
  have heq : (c3Ha E BV st a).filter (fun b => i ∈ st.L_cur b) =
      st.H_cur.filter (fun b => (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur b) := by
    ext b; simp [c3Ha, and_assoc]
  rw [heq]
  have h1 := sum_inter_mul_pAct_le ctx (E a) i
  have hEa : ((E a).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hcard a
  exact le_trans h1 (mul_le_mul_of_nonneg_right hEa ctx.hη0.le)

private lemma c3_sum_Sa_le {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (a : Fin m) (ha : a ∈ st.H_cur) :
    (∑ i ∈ st.L_cur a, ∑ _b ∈ (c3Ha E BV st a).filter (fun b => i ∈ st.L_cur b), pAct r η D0 t ε_t) ≤
      (21 / 20 : ℝ) * (r : ℝ) * η * Dt r η D0 t := by
  have hLa_le : ((st.L_cur a).card : ℝ) ≤ (21 / 20 : ℝ) * Dt r η D0 t := by
    have hub := ctx.hinv.list_ub a ha
    have hε := ctx.hε_ub
    have hDt_pos : 0 < Dt r η D0 t := by unfold Dt; linarith [ctx.hDt_ge1]
    change ((st.L_cur a).card : ℝ) ≤ (1 + ε_t) * Dt r η D0 t at hub
    nlinarith
  calc (∑ i ∈ st.L_cur a, ∑ _b ∈ (c3Ha E BV st a).filter (fun b => i ∈ st.L_cur b), pAct r η D0 t ε_t)
      = ∑ i ∈ st.L_cur a, (((c3Ha E BV st a).filter (fun b => i ∈ st.L_cur b)).card : ℝ) * pAct r η D0 t ε_t :=
        Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _i ∈ st.L_cur a, (r : ℝ) * η := Finset.sum_le_sum fun i _ => c3_ha_mul_p_le ctx a i
    _ = ((st.L_cur a).card : ℝ) * ((r : ℝ) * η) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((21 / 20 : ℝ) * Dt r η D0 t) * ((r : ℝ) * η) :=
        mul_le_mul_of_nonneg_right hLa_le (mul_nonneg (Nat.cast_nonneg r) ctx.hη0.le)
    _ = (21 / 20 : ℝ) * (r : ℝ) * η * Dt r η D0 t := by ring

set_option maxHeartbeats 800000 in
private lemma c3_f1_bound {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (a : Fin m) (ha : a ∈ st.H_cur) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => c3F1 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t) ≤
      Real.exp (-(η ^ 3 * Dt r η D0 t / 5)) := by
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  let p := pAct r η D0 t ε_t
  let DtV := Dt r η D0 t
  have hp0 : ∀ k, 0 ≤ pv k := pVec_nonneg ctx
  have hp1 : ∀ k, pv k ≤ 1 := pVec_le_one ctx
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  have hη0 : 0 < η := ctx.hη0
  have hDt_pos : 0 < DtV := by dsimp only [DtV, Dt]; linarith [ctx.hDt_ge1]
  have hη_r2 : (r : ℝ) ^ 2 * η ≤ 1 / 16000 := by
    have h1 := ctx.hη_ub; rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hLa_le : ((st.L_cur a).card : ℝ) ≤ (21 / 20 : ℝ) * DtV := by
    have hub := ctx.hinv.list_ub a ha
    have hε := ctx.hε_ub
    change ((st.L_cur a).card : ℝ) ≤ (1 + ε_t) * DtV at hub
    nlinarith
  have hμ1 : prodExp pv (c3F1 E BV st a) ≤ (21 / 20 : ℝ) * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
    have hf1_eq : ∀ x, c3F1 E BV st a x = ∑ i ∈ st.L_cur a, (if 2 ≤ c3Da E BV st a x i then (1 : ℝ) else 0) := by
      intro x; unfold c3F1; rw [Finset.card_filter]; simp
    have hμ_le : prodExp pv (c3F1 E BV st a) ≤ ∑ i ∈ st.L_cur a, prodExp pv (fun x => h2 (c3Da E BV st a x i)) := by
      rw [show prodExp pv (c3F1 E BV st a) = prodExp pv (fun x => ∑ i ∈ st.L_cur a,
          if 2 ≤ c3Da E BV st a x i then (1 : ℝ) else 0) by congr 1; ext x; exact hf1_eq x,
        prodExp_sum pv (st.L_cur a)]
      refine Finset.sum_le_sum fun i _ => prodExp_mono hp0 hp1 fun x => ?_
      unfold h2; split_ifs with h2d
      · exact_mod_cast (show 1 ≤ c3Da E BV st a x i by omega)
      · exact le_rfl
    refine le_trans hμ_le ?_
    have hterm : ∀ i ∈ st.L_cur a, prodExp pv (fun x => h2 (c3Da E BV st a x i)) ≤ ((r : ℝ) * η) ^ 2 := by
      intro i _
      let Bi := (c3Ha E BV st a).filter (fun b => i ∈ st.L_cur b)
      let Ti := Bi.image (fun b => coordEquivFin V m D (.act b i))
      have hinj : Function.Injective (fun b : Fin m => coordEquivFin V m D (.act b i)) := by
        intro b1 b2 h; have := (coordEquivFin V m D).injective h; injection this
      have hda_eq : ∀ x, c3Da E BV st a x i = (Ti.filter (fun k => x k = true)).card := by
        intro x; unfold c3Da; dsimp only [Ti]
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
        congr 1; ext b; simp only [Bi, c3Ha, Finset.mem_filter, actOn, actB]; tauto
      rw [show prodExp pv (fun x => h2 (c3Da E BV st a x i)) =
          prodExp pv (fun x => h2 ((Ti.filter (fun k => x k = true)).card)) by
            congr 1; ext x; rw [hda_eq x]]
      refine le_trans (prodExp_h2_le hp0 hp1 Ti) ?_
      have hsum_Ti : (∑ k ∈ Ti, pv k) = (Bi.card : ℝ) * p := by
        dsimp only [Ti]; rw [Finset.sum_image (fun b1 _ b2 _ h => hinj h)]
        calc ∑ b ∈ Bi, pv (coordEquivFin V m D (.act b i))
            = ∑ _b ∈ Bi, p := Finset.sum_congr rfl fun b hb => by
                rcases Finset.mem_filter.mp hb with ⟨hbHa, hbi⟩
                dsimp only [pv]; rw [pVec_apply]
                simp [pCoordOf, (Finset.mem_filter.mp hbHa).1, hbi, p]
          _ = (Bi.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_Ti]
      exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pAct_pos ctx).le) (c3_ha_mul_p_le ctx a i) 2
    calc ∑ i ∈ st.L_cur a, prodExp pv (fun x => h2 (c3Da E BV st a x i))
        ≤ ∑ _i ∈ st.L_cur a, ((r : ℝ) * η) ^ 2 := Finset.sum_le_sum hterm
      _ = ((st.L_cur a).card : ℝ) * ((r : ℝ) * η) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((21 / 20 : ℝ) * DtV) * ((r : ℝ) * η) ^ 2 :=
          mul_le_mul_of_nonneg_right hLa_le (sq_nonneg _)
      _ = (21 / 20 : ℝ) * (r : ℝ) ^ 2 * η ^ 2 * DtV := by ring
  let c1 : Coord V m D → ℝ := fun u =>
    match u with
    | .act b i => if b ∈ c3Ha E BV st a ∧ i ∈ st.L_cur a ∧ i ∈ st.L_cur b then 1 else 0
    | _ => 0
  have hc1_le : ∀ u, c1 u ≤ 1 := fun u => by
    cases u with
    | act b i => simp only [c1]; split_ifs <;> norm_num
    | _ => simp only [c1]; norm_num
  have hlip1 : ∀ x u, |c3F1 E BV st a (Function.update x (coordEquivFin V m D u) true) -
      c3F1 E BV st a (Function.update x (coordEquivFin V m D u) false)| ≤ c1 u := by
    intro x u
    cases u with
    | act b i =>
      by_cases hcond : b ∈ c3Ha E BV st a ∧ i ∈ st.L_cur a ∧ i ∈ st.L_cur b
      · simp only [c1, hcond, ↓reduceIte]
        unfold c3F1
        refine le_trans (abs_card_sub_le _ _ ({i} : Finset (Fin D)) ?_ ?_) (by simp)
        · intro j hj
          rcases Finset.mem_sdiff.mp hj with ⟨h1, h2'⟩
          by_contra hne
          have hji : j ≠ i := fun h => hne (Finset.mem_singleton.mpr h)
          apply h2'
          rcases Finset.mem_filter.mp h1 with ⟨hjL, hda_j⟩
          refine Finset.mem_filter.mpr ⟨hjL, ?_⟩
          have heq_da : c3Da E BV st a (Function.update x (coordEquivFin V m D (.act b i)) false) j =
              c3Da E BV st a (Function.update x (coordEquivFin V m D (.act b i)) true) j := by
            unfold c3Da; congr 1
            refine Finset.filter_congr fun e _ => ?_
            have hne_c : coordEquivFin V m D (.act e j) ≠ coordEquivFin V m D (.act b i) := by
              intro h; exact hji (by injection ((coordEquivFin V m D).injective h))
            simp [actOn, actB, Function.update_of_ne hne_c]
          rw [heq_da]; exact hda_j
        · intro j hj
          rcases Finset.mem_sdiff.mp hj with ⟨h1, h2'⟩
          by_contra hne
          have hji : j ≠ i := fun h => hne (Finset.mem_singleton.mpr h)
          apply h2'
          rcases Finset.mem_filter.mp h1 with ⟨hjL, hda_j⟩
          refine Finset.mem_filter.mpr ⟨hjL, ?_⟩
          have heq_da : c3Da E BV st a (Function.update x (coordEquivFin V m D (.act b i)) true) j =
              c3Da E BV st a (Function.update x (coordEquivFin V m D (.act b i)) false) j := by
            unfold c3Da; congr 1
            refine Finset.filter_congr fun e _ => ?_
            have hne_c : coordEquivFin V m D (.act e j) ≠ coordEquivFin V m D (.act b i) := by
              intro h; exact hji (by injection ((coordEquivFin V m D).injective h))
            simp [actOn, actB, Function.update_of_ne hne_c]
          rw [heq_da]; exact hda_j
      · simp only [c1, hcond, ↓reduceIte]
        have heq : c3F1 E BV st a (Function.update x (coordEquivFin V m D (.act b i)) true) =
            c3F1 E BV st a (Function.update x (coordEquivFin V m D (.act b i)) false) := by
          unfold c3F1; congr 2
          refine Finset.filter_congr fun j hjL => ?_
          have heq_da : c3Da E BV st a (Function.update x (coordEquivFin V m D (.act b i)) true) j =
              c3Da E BV st a (Function.update x (coordEquivFin V m D (.act b i)) false) j := by
            unfold c3Da; congr 1
            refine Finset.filter_congr fun e heHa => ?_
            by_cases he : e = b ∧ j = i
            · rcases he with ⟨rfl, rfl⟩
              have hnotL : j ∉ st.L_cur e := fun h => hcond ⟨heHa, hjL, h⟩
              simp [actOn, hnotL]
            · have hne_c : coordEquivFin V m D (.act e j) ≠ coordEquivFin V m D (.act b i) := by
                intro h; have := (coordEquivFin V m D).injective h; injection this with h1 h2'
                exact he ⟨h1, h2'⟩
              simp [actOn, actB, Function.update_of_ne hne_c]
          rw [heq_da]
        rw [heq, sub_self, abs_zero]
    | thin b i =>
      simp only [c1]
      have heq : c3F1 E BV st a (Function.update x (coordEquivFin V m D (.thin b i)) true) =
          c3F1 E BV st a (Function.update x (coordEquivFin V m D (.thin b i)) false) := by
        unfold c3F1; congr 2
        refine Finset.filter_congr fun j _ => ?_
        have heq_da : c3Da E BV st a (Function.update x (coordEquivFin V m D (.thin b i)) true) j =
            c3Da E BV st a (Function.update x (coordEquivFin V m D (.thin b i)) false) j := by
          unfold c3Da; congr 1
          refine Finset.filter_congr fun e _ => ?_
          have hne_c : coordEquivFin V m D (.act e j) ≠ coordEquivFin V m D (.thin b i) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq_da]
      rw [heq, sub_self, abs_zero]
    | dum v i =>
      simp only [c1]
      have heq : c3F1 E BV st a (Function.update x (coordEquivFin V m D (.dum v i)) true) =
          c3F1 E BV st a (Function.update x (coordEquivFin V m D (.dum v i)) false) := by
        unfold c3F1; congr 2
        refine Finset.filter_congr fun j _ => ?_
        have heq_da : c3Da E BV st a (Function.update x (coordEquivFin V m D (.dum v i)) true) j =
            c3Da E BV st a (Function.update x (coordEquivFin V m D (.dum v i)) false) j := by
          unfold c3Da; congr 1
          refine Finset.filter_congr fun e _ => ?_
          have hne_c : coordEquivFin V m D (.act e j) ≠ coordEquivFin V m D (.dum v i) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq_da]
      rw [heq, sub_self, abs_zero]
    | ph b =>
      simp only [c1]
      have heq : c3F1 E BV st a (Function.update x (coordEquivFin V m D (.ph b)) true) =
          c3F1 E BV st a (Function.update x (coordEquivFin V m D (.ph b)) false) := by
        unfold c3F1; congr 2
        refine Finset.filter_congr fun j _ => ?_
        have heq_da : c3Da E BV st a (Function.update x (coordEquivFin V m D (.ph b)) true) j =
            c3Da E BV st a (Function.update x (coordEquivFin V m D (.ph b)) false) j := by
          unfold c3Da; congr 1
          refine Finset.filter_congr fun e _ => ?_
          have hne_c : coordEquivFin V m D (.act e j) ≠ coordEquivFin V m D (.ph b) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq_da]
      rw [heq, sub_self, abs_zero]
  have hV1 : ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c1 u) ^ 2 ≤
      (21 / 20 : ℝ) * (r : ℝ) * η * DtV := by
    rw [sum_coord_eq]
    have h0_1 : ∑ b : Fin m, ∑ i : Fin D, pv (coordEquivFin V m D (.thin b i)) *
        (c1 (.thin b i)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c1]
    have h0_2 : ∑ v : V, ∑ i : Fin D, pv (coordEquivFin V m D (.dum v i)) *
        (c1 (.dum v i)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c1]
    have h0_3 : ∑ b : Fin m, pv (coordEquivFin V m D (.ph b)) *
        (c1 (.ph b)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => by simp [c1]
    rw [h0_1, h0_2, h0_3, add_zero, add_zero, add_zero, Finset.sum_comm]
    have hEq : (∑ i : Fin D, ∑ b : Fin m, pv (coordEquivFin V m D (.act b i)) *
        (c1 (.act b i)) ^ 2) =
        ∑ i ∈ st.L_cur a, ∑ _b ∈ (c3Ha E BV st a).filter (fun b => i ∈ st.L_cur b), p := by
      rw [← Finset.sum_subset (Finset.subset_univ (st.L_cur a))]
      · refine Finset.sum_congr rfl fun i hiL => ?_
        rw [← Finset.sum_subset (Finset.subset_univ ((c3Ha E BV st a).filter (fun b => i ∈ st.L_cur b)))]
        · refine Finset.sum_congr rfl fun b hb => ?_
          rcases Finset.mem_filter.mp hb with ⟨hbHa, hbi⟩
          dsimp only [pv]; rw [pVec_apply]
          simp [pCoordOf, c1, hbHa, hiL, hbi, (Finset.mem_filter.mp hbHa).1, p]
        · intro b _ hb; simp only [c1]
          rw [if_neg (fun h => hb (Finset.mem_filter.mpr ⟨h.1, h.2.2⟩))]; simp
      · intro i _ hi; refine Finset.sum_eq_zero fun b _ => ?_
        simp only [c1]; rw [if_neg (fun h => hi h.2.1)]; simp
    rw [hEq]; exact c3_sum_Sa_le ctx a ha
  let t1 := 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV
  have ht1_pos : 0 < t1 := by positivity
  have hV1_nn : 0 ≤ ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c1 u) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hp0 _) (sq_nonneg _)
  have htail := prodProb_upper_tail_coord_of_bounds hp0 hp1 (c3F1 E BV st a) c1 1 hc1_le (by norm_num)
    hlip1 ht1_pos hμ1 hV1 (by linarith)
  refine le_trans (Conc.prodProb_mono hp0 hp1 fun x hx => ?_) (le_trans htail ?_)
  · dsimp only [t1] at *; linarith [show (0 : ℝ) ≤ (r : ℝ) ^ 2 * η ^ 2 * DtV by positivity]
  · apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    have hden_pos : 0 < 4 * ((21 / 20 : ℝ) * (r : ℝ) * η * DtV) + 2 * 1 * t1 := by positivity
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    have hden_le : 4 * ((21 / 20 : ℝ) * (r : ℝ) * η * DtV) + 2 * 1 * t1 ≤
        5 * (r : ℝ) * η * DtV := by
      dsimp only [t1]
      have hrη : (r : ℝ) * η ≤ 1 / 16000 := by nlinarith
      have h1 : (r : ℝ) ^ 2 * η ^ 2 * DtV ≤ (r : ℝ) * η * DtV * (1 / 16000) := by
        have : (r : ℝ) ^ 2 * η ^ 2 * DtV = (r : ℝ) * η * DtV * ((r : ℝ) * η) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hrη (by positivity)
      linarith
    have hnum_ge : η ^ 3 * DtV * (5 * (r : ℝ) * η * DtV) ≤ 5 * t1 ^ 2 := by
      dsimp only [t1]
      have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
        have h1 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr1
        nlinarith
      have hbase : 0 ≤ η ^ 4 * DtV ^ 2 := by positivity
      nlinarith
    nlinarith [show 0 ≤ η ^ 3 * DtV by positivity]

private lemma c3_f2_bound {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (a : Fin m) (ha : a ∈ st.H_cur) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => c3F2 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t) ≤
      Real.exp (-(η ^ 3 * Dt r η D0 t / 5)) := by
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  let p := pAct r η D0 t ε_t
  let DtV := Dt r η D0 t
  have hp0 : ∀ k, 0 ≤ pv k := pVec_nonneg ctx
  have hp1 : ∀ k, pv k ≤ 1 := pVec_le_one ctx
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  have hη0 : 0 < η := ctx.hη0
  have hDt_pos : 0 < DtV := by dsimp only [DtV, Dt]; linarith [ctx.hDt_ge1]
  have hη_r2 : (r : ℝ) ^ 2 * η ≤ 1 / 16000 := by
    have h1 := ctx.hη_ub; rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hμ2 : prodExp pv (c3F2 E BV st a) ≤ (21 / 20 : ℝ) * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
    unfold c3F2
    rw [prodExp_sum pv (c3Ha E BV st a)]
    have hterm : ∀ b ∈ c3Ha E BV st a, prodExp pv (fun x => h2 (c3Wa E BV st a x b)) ≤
        (((st.L_cur a ∩ st.L_cur b).card : ℝ) * p) * η := by
      intro b hbHa
      let Lb := st.L_cur a ∩ st.L_cur b
      let Tb := Lb.image (fun i => coordEquivFin V m D (.act b i))
      have hinj : Function.Injective (fun i : Fin D => coordEquivFin V m D (.act b i)) := by
        intro i1 i2 h; have := (coordEquivFin V m D).injective h; injection this
      have hwa_eq : ∀ x, c3Wa E BV st a x b = (Tb.filter (fun k => x k = true)).card := by
        intro x; unfold c3Wa; dsimp only [Tb]
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
        congr 1; ext i
        simp only [Lb, Finset.mem_filter, Finset.mem_inter, actOn, actB,
          (Finset.mem_filter.mp hbHa).1, true_and]; tauto
      rw [show prodExp pv (fun x => h2 (c3Wa E BV st a x b)) =
          prodExp pv (fun x => h2 ((Tb.filter (fun k => x k = true)).card)) by
            congr 1; ext x; rw [hwa_eq x]]
      refine le_trans (prodExp_h2_le hp0 hp1 Tb) ?_
      have hsum_Tb : (∑ k ∈ Tb, pv k) = (Lb.card : ℝ) * p := by
        dsimp only [Tb]; rw [Finset.sum_image (fun i1 _ i2 _ h => hinj h)]
        calc ∑ i ∈ Lb, pv (coordEquivFin V m D (.act b i))
            = ∑ _i ∈ Lb, p := Finset.sum_congr rfl fun i hi => by
                dsimp only [pv]; rw [pVec_apply]
                simp [pCoordOf, (Finset.mem_filter.mp hbHa).1, (Finset.mem_inter.mp hi).2, p]
          _ = (Lb.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_Tb, sq]
      have hLb_p : (Lb.card : ℝ) * p ≤ η := by
        have hc : (Lb.card : ℝ) ≤ ((st.L_cur b).card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.inter_subset_right
        exact le_trans (mul_le_mul_of_nonneg_right hc (pAct_pos ctx).le)
          (listCard_mul_pAct_le ctx b (Finset.mem_filter.mp hbHa).1)
      exact mul_le_mul_of_nonneg_left hLb_p (mul_nonneg (Nat.cast_nonneg _) (pAct_pos ctx).le)
    calc ∑ b ∈ c3Ha E BV st a, prodExp pv (fun x => h2 (c3Wa E BV st a x b))
        ≤ ∑ b ∈ c3Ha E BV st a, (((st.L_cur a ∩ st.L_cur b).card : ℝ) * p) * η := Finset.sum_le_sum hterm
      _ = (∑ b ∈ c3Ha E BV st a, ∑ _i ∈ st.L_cur a ∩ st.L_cur b, p) * η := by
          rw [← Finset.sum_mul]; congr 1
          refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (∑ i ∈ st.L_cur a, ∑ _b ∈ (c3Ha E BV st a).filter (fun b => i ∈ st.L_cur b), p) * η := by
          congr 1
          trans (∑ b ∈ c3Ha E BV st a, ∑ i ∈ st.L_cur a, if i ∈ st.L_cur b then p else 0)
          · refine Finset.sum_congr rfl fun b _ => by
              rw [← Finset.sum_filter]
              exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
      _ ≤ ((21 / 20 : ℝ) * (r : ℝ) * η * DtV) * η :=
          mul_le_mul_of_nonneg_right (c3_sum_Sa_le ctx a ha) hη0.le
      _ ≤ (21 / 20 : ℝ) * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
          have hr_le : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
          nlinarith [show 0 ≤ η ^ 2 * DtV by positivity]
  let c2 : Coord V m D → ℝ := fun u =>
    match u with
    | .act b i => if b ∈ c3Ha E BV st a ∧ i ∈ st.L_cur a ∧ i ∈ st.L_cur b then 2 else 0
    | _ => 0
  have hc2_le : ∀ u, c2 u ≤ 2 := fun u => by
    cases u with
    | act b i => simp only [c2]; split_ifs <;> norm_num
    | _ => simp only [c2]; norm_num
  have hlip2 : ∀ x u, |c3F2 E BV st a (Function.update x (coordEquivFin V m D u) true) -
      c3F2 E BV st a (Function.update x (coordEquivFin V m D u) false)| ≤ c2 u := by
    intro x u
    cases u with
    | act b i =>
      by_cases hcond : b ∈ c3Ha E BV st a ∧ i ∈ st.L_cur a ∧ i ∈ st.L_cur b
      · simp only [c2, hcond, ↓reduceIte]
        unfold c3F2
        rw [← Finset.sum_sub_distrib]
        have hzero : ∀ e ∈ c3Ha E BV st a, e ≠ b →
            h2 (c3Wa E BV st a (Function.update x (coordEquivFin V m D (.act b i)) true) e) -
            h2 (c3Wa E BV st a (Function.update x (coordEquivFin V m D (.act b i)) false) e) = 0 := by
          intro e _ heb
          have heq : c3Wa E BV st a (Function.update x (coordEquivFin V m D (.act b i)) true) e =
              c3Wa E BV st a (Function.update x (coordEquivFin V m D (.act b i)) false) e := by
            unfold c3Wa; congr 1
            refine Finset.filter_congr fun j _ => ?_
            have hne_c : coordEquivFin V m D (.act e j) ≠ coordEquivFin V m D (.act b i) := by
              intro h; exact heb (by injection ((coordEquivFin V m D).injective h))
            simp [actOn, actB, Function.update_of_ne hne_c]
          rw [heq, sub_self]
        rw [Finset.sum_eq_single b hzero (fun h => absurd hcond.1 h)]
        apply h2_abs_sub_le_two
        let xT := Function.update x (coordEquivFin V m D (.act b i)) true
        let xF := Function.update x (coordEquivFin V m D (.act b i)) false
        have hsub1 : (st.L_cur a ∩ st.L_cur b).filter (fun j => actOn E BV st xT b j) ⊆
            insert i ((st.L_cur a ∩ st.L_cur b).filter (fun j => actOn E BV st xF b j)) := by
          intro j hj
          by_cases hji : j = i
          · subst hji; exact Finset.mem_insert_self _ _
          · rcases Finset.mem_filter.mp hj with ⟨hjI, hjT⟩
            have hne_c : coordEquivFin V m D (.act b j) ≠ coordEquivFin V m D (.act b i) := by
              intro h; exact hji (by injection ((coordEquivFin V m D).injective h))
            refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hjI, ?_⟩)
            simpa [xT, xF, actOn, actB, Function.update_of_ne hne_c] using hjT
        have hsub2 : (st.L_cur a ∩ st.L_cur b).filter (fun j => actOn E BV st xF b j) ⊆
            insert i ((st.L_cur a ∩ st.L_cur b).filter (fun j => actOn E BV st xT b j)) := by
          intro j hj
          by_cases hji : j = i
          · subst hji; exact Finset.mem_insert_self _ _
          · rcases Finset.mem_filter.mp hj with ⟨hjI, hjF⟩
            have hne_c : coordEquivFin V m D (.act b j) ≠ coordEquivFin V m D (.act b i) := by
              intro h; exact hji (by injection ((coordEquivFin V m D).injective h))
            refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hjI, ?_⟩)
            simpa [xT, xF, actOn, actB, Function.update_of_ne hne_c] using hjF
        exact ⟨le_trans (Finset.card_le_card hsub1) (Finset.card_insert_le _ _),
               le_trans (Finset.card_le_card hsub2) (Finset.card_insert_le _ _)⟩
      · simp only [c2, hcond, ↓reduceIte]
        have heq : c3F2 E BV st a (Function.update x (coordEquivFin V m D (.act b i)) true) =
            c3F2 E BV st a (Function.update x (coordEquivFin V m D (.act b i)) false) := by
          unfold c3F2; refine Finset.sum_congr rfl fun e heHa => ?_
          congr 1; unfold c3Wa; congr 1
          refine Finset.filter_congr fun j hjI => ?_
          by_cases he : e = b ∧ j = i
          · rcases he with ⟨rfl, rfl⟩
            exact absurd ⟨heHa, (Finset.mem_inter.mp hjI).1, (Finset.mem_inter.mp hjI).2⟩ hcond
          · have hne_c : coordEquivFin V m D (.act e j) ≠ coordEquivFin V m D (.act b i) := by
              intro h; have := (coordEquivFin V m D).injective h; injection this with h1 h2'
              exact he ⟨h1, h2'⟩
            simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
    | thin b i =>
      simp only [c2]
      have heq : c3F2 E BV st a (Function.update x (coordEquivFin V m D (.thin b i)) true) =
          c3F2 E BV st a (Function.update x (coordEquivFin V m D (.thin b i)) false) := by
        unfold c3F2; refine Finset.sum_congr rfl fun e _ => ?_
        congr 1; unfold c3Wa; congr 1
        refine Finset.filter_congr fun j _ => ?_
        have hne_c : coordEquivFin V m D (.act e j) ≠ coordEquivFin V m D (.thin b i) := by
          intro h; exact nomatch (coordEquivFin V m D).injective h
        simp [actOn, actB, Function.update_of_ne hne_c]
      rw [heq, sub_self, abs_zero]
    | dum v i =>
      simp only [c2]
      have heq : c3F2 E BV st a (Function.update x (coordEquivFin V m D (.dum v i)) true) =
          c3F2 E BV st a (Function.update x (coordEquivFin V m D (.dum v i)) false) := by
        unfold c3F2; refine Finset.sum_congr rfl fun e _ => ?_
        congr 1; unfold c3Wa; congr 1
        refine Finset.filter_congr fun j _ => ?_
        have hne_c : coordEquivFin V m D (.act e j) ≠ coordEquivFin V m D (.dum v i) := by
          intro h; exact nomatch (coordEquivFin V m D).injective h
        simp [actOn, actB, Function.update_of_ne hne_c]
      rw [heq, sub_self, abs_zero]
    | ph b =>
      simp only [c2]
      have heq : c3F2 E BV st a (Function.update x (coordEquivFin V m D (.ph b)) true) =
          c3F2 E BV st a (Function.update x (coordEquivFin V m D (.ph b)) false) := by
        unfold c3F2; refine Finset.sum_congr rfl fun e _ => ?_
        congr 1; unfold c3Wa; congr 1
        refine Finset.filter_congr fun j _ => ?_
        have hne_c : coordEquivFin V m D (.act e j) ≠ coordEquivFin V m D (.ph b) := by
          intro h; exact nomatch (coordEquivFin V m D).injective h
        simp [actOn, actB, Function.update_of_ne hne_c]
      rw [heq, sub_self, abs_zero]
  have hV2 : ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c2 u) ^ 2 ≤
      (21 / 5 : ℝ) * (r : ℝ) * η * DtV := by
    rw [sum_coord_eq]
    have h0_1 : ∑ b : Fin m, ∑ i : Fin D, pv (coordEquivFin V m D (.thin b i)) *
        (c2 (.thin b i)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c2]
    have h0_2 : ∑ v : V, ∑ i : Fin D, pv (coordEquivFin V m D (.dum v i)) *
        (c2 (.dum v i)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c2]
    have h0_3 : ∑ b : Fin m, pv (coordEquivFin V m D (.ph b)) *
        (c2 (.ph b)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => by simp [c2]
    rw [h0_1, h0_2, h0_3, add_zero, add_zero, add_zero, Finset.sum_comm]
    have hEq : (∑ i : Fin D, ∑ b : Fin m, pv (coordEquivFin V m D (.act b i)) *
        (c2 (.act b i)) ^ 2) =
        4 * (∑ i ∈ st.L_cur a, ∑ _b ∈ (c3Ha E BV st a).filter (fun b => i ∈ st.L_cur b), p) := by
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (st.L_cur a))]
      · refine Finset.sum_congr rfl fun i hiL => ?_
        rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ ((c3Ha E BV st a).filter (fun b => i ∈ st.L_cur b)))]
        · refine Finset.sum_congr rfl fun b hb => ?_
          rcases Finset.mem_filter.mp hb with ⟨hbHa, hbi⟩
          dsimp only [pv]; rw [pVec_apply]
          simp [pCoordOf, c2, hbHa, hiL, hbi, (Finset.mem_filter.mp hbHa).1, p]; ring
        · intro b _ hb; simp only [c2]
          rw [if_neg (fun h => hb (Finset.mem_filter.mpr ⟨h.1, h.2.2⟩))]; simp
      · intro i _ hi; refine Finset.sum_eq_zero fun b _ => ?_
        simp only [c2]; rw [if_neg (fun h => hi h.2.1)]; simp
    rw [hEq]; linarith [c3_sum_Sa_le ctx a ha]
  let t2 := 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV
  have ht2_pos : 0 < t2 := by positivity
  have hV2_nn : 0 ≤ ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c2 u) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hp0 _) (sq_nonneg _)
  have htail := prodProb_upper_tail_coord_of_bounds hp0 hp1 (c3F2 E BV st a) c2 2 hc2_le (by norm_num)
    hlip2 ht2_pos hμ2 hV2 (by linarith)
  refine le_trans (Conc.prodProb_mono hp0 hp1 fun x hx => ?_) (le_trans htail ?_)
  · dsimp only [t2] at *; linarith [show (0 : ℝ) ≤ (r : ℝ) ^ 2 * η ^ 2 * DtV by positivity]
  · apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    have hden_pos : 0 < 4 * ((21 / 5 : ℝ) * (r : ℝ) * η * DtV) + 2 * 2 * t2 := by positivity
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    have hden_le : 4 * ((21 / 5 : ℝ) * (r : ℝ) * η * DtV) + 2 * 2 * t2 ≤
        20 * (r : ℝ) * η * DtV := by
      dsimp only [t2]
      have hrη : (r : ℝ) * η ≤ 1 / 16000 := by nlinarith
      have h1 : (r : ℝ) ^ 2 * η ^ 2 * DtV ≤ (r : ℝ) * η * DtV * (1 / 16000) := by
        have : (r : ℝ) ^ 2 * η ^ 2 * DtV = (r : ℝ) * η * DtV * ((r : ℝ) * η) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hrη (by positivity)
      linarith
    have hnum_ge : η ^ 3 * DtV * (20 * (r : ℝ) * η * DtV) ≤ 5 * t2 ^ 2 := by
      dsimp only [t2]
      have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
        have h1 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr1
        nlinarith
      have hbase : 0 ≤ η ^ 4 * DtV ^ 2 := by positivity
      nlinarith
    nlinarith [show 0 ≤ η ^ 3 * DtV by positivity]

private lemma c3_notGoodA_bound {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (a : Fin m) (ha : a ∈ st.H_cur) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => ¬ (((c3Sa E BV st a).filter (fun k => x k = true)).card : ℝ) ≤
        2 * (r : ℝ) * η * Dt r η D0 t) ≤
      Real.exp (-(η ^ 3 * Dt r η D0 t / 5)) := by
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  let p := pAct r η D0 t ε_t
  let DtV := Dt r η D0 t
  have hp0 : ∀ k, 0 ≤ pv k := pVec_nonneg ctx
  have hp1 : ∀ k, pv k ≤ 1 := pVec_le_one ctx
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  have hη0 : 0 < η := ctx.hη0
  have hη_le : η ≤ 1 / 16000 := η_le_inv_16000 ctx
  have hDt_pos : 0 < DtV := by dsimp only [DtV, Dt]; linarith [ctx.hDt_ge1]
  have hinj_Sa : Function.Injective (fun bi : Fin m × Fin D =>
      coordEquivFin V m D (.act bi.1 bi.2)) := by
    intro bi1 bi2 h; have := (coordEquivFin V m D).injective h
    injection this with h1 h2'; exact Prod.ext h1 h2'
  have hsum_Sa' : ∑ k ∈ c3Sa E BV st a, pv k ≤ (21 / 20 : ℝ) * (r : ℝ) * η * DtV := by
    unfold c3Sa
    rw [Finset.sum_image (fun x1 _ x2 _ h => hinj_Sa h)]
    have heq : ∑ bi ∈ c3SaPairs E BV st a, pv (coordEquivFin V m D (.act bi.1 bi.2)) =
        ∑ i ∈ st.L_cur a, ∑ _b ∈ (c3Ha E BV st a).filter (fun b => i ∈ st.L_cur b), p := by
      calc ∑ bi ∈ c3SaPairs E BV st a, pv (coordEquivFin V m D (.act bi.1 bi.2))
          = ∑ _bi ∈ c3SaPairs E BV st a, p := Finset.sum_congr rfl fun bi hbi => by
              rcases Finset.mem_filter.mp hbi with ⟨hprod, hbiL⟩
              rcases Finset.mem_product.mp hprod with ⟨hbHa, _⟩
              dsimp only [pv]; rw [pVec_apply]
              simp [pCoordOf, (Finset.mem_filter.mp hbHa).1, hbiL, p]
        _ = ∑ b ∈ c3Ha E BV st a, ∑ i ∈ st.L_cur a, if i ∈ st.L_cur b then p else 0 := by
            unfold c3SaPairs; rw [Finset.sum_filter, Finset.sum_product]
        _ = ∑ i ∈ st.L_cur a, ∑ _b ∈ (c3Ha E BV st a).filter (fun b => i ∈ st.L_cur b), p := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
    rw [heq]; exact c3_sum_Sa_le ctx a ha
  let ta := (19 / 20 : ℝ) * (r : ℝ) * η * DtV
  have hta_pos : 0 < ta := by positivity
  have htail := prodProb_card_upper_tail pv hp0 hp1 (c3Sa E BV st a) ta hta_pos
  have hmono : prodProb pv (fun x => ¬ (((c3Sa E BV st a).filter (fun k => x k = true)).card : ℝ) ≤
        2 * (r : ℝ) * η * DtV) ≤
      prodProb pv (fun x => (((c3Sa E BV st a).filter (fun k => x k = true)).card : ℝ) -
        ∑ k ∈ c3Sa E BV st a, pv k > ta) := by
    refine Conc.prodProb_mono hp0 hp1 fun x hx => ?_
    push_neg at hx; dsimp only [ta]; linarith
  refine le_trans hmono (le_trans htail ?_)
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_le_neg_iff]
  have hden_pos : 0 < 4 * (∑ k ∈ c3Sa E BV st a, pv k) + 2 * ta := by
    have : 0 ≤ ∑ k ∈ c3Sa E BV st a, pv k := Finset.sum_nonneg fun k _ => hp0 k
    linarith
  rw [div_le_div_iff₀ (by norm_num) hden_pos]
  have hden_le : 4 * (∑ k ∈ c3Sa E BV st a, pv k) + 2 * ta ≤ 7 * (r : ℝ) * η * DtV := by
    dsimp only [ta]; linarith [show 0 ≤ (r : ℝ) * η * DtV by positivity]
  have hnum_ge : η ^ 3 * DtV * (7 * (r : ℝ) * η * DtV) ≤ 5 * ta ^ 2 := by
    dsimp only [ta]
    have hη2 : η ^ 2 ≤ 1 / 16000 := by nlinarith
    have hbase : 0 ≤ (r : ℝ) * η ^ 2 * DtV ^ 2 := by positivity
    nlinarith
  nlinarith [show 0 ≤ η ^ 3 * DtV by positivity]

set_option maxHeartbeats 800000 in
private lemma c3_f3_bound {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (a : Fin m) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => (((c3Sa E BV st a).filter (fun k => x k = true)).card : ℝ) ≤
        2 * (r : ℝ) * η * Dt r η D0 t ∧
        c3F3 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t) ≤
      Real.exp (-(η ^ 3 * Dt r η D0 t / 5)) := by
  classical
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  let p := pAct r η D0 t ε_t
  let DtV := Dt r η D0 t
  have hp0 : ∀ k, 0 ≤ pv k := pVec_nonneg ctx
  have hp1 : ∀ k, pv k ≤ 1 := pVec_le_one ctx
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  have hη0 : 0 < η := ctx.hη0
  have hη_le : η ≤ 1 / 16000 := η_le_inv_16000 ctx
  have hDt_pos : 0 < DtV := by dsimp only [DtV, Dt]; linarith [ctx.hDt_ge1]
  have hinj_Sa : Function.Injective (fun bi : Fin m × Fin D =>
      coordEquivFin V m D (.act bi.1 bi.2)) := by
    intro bi1 bi2 h; have := (coordEquivFin V m D).injective h
    injection this with h1 h2'; exact Prod.ext h1 h2'
  let GoodA : (Fin (Fintype.card (Coord V m D)) → Bool) → Prop :=
    fun x0 => (((c3Sa E BV st a).filter (fun k => x0 k = true)).card : ℝ) ≤ 2 * (r : ℝ) * η * DtV
  refine prodProb_good_and_bad_le hp0 hp1 (c3Sa E BV st a) GoodA
    (fun x => c3F3 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
    (fun x y hxy => by
      have hfilt : (c3Sa E BV st a).filter (fun k => x k = true) =
          (c3Sa E BV st a).filter (fun k => y k = true) :=
        Finset.filter_congr fun k hk => by rw [hxy k hk]
      dsimp only [GoodA]; rw [hfilt])
    (Real.exp_nonneg _) ?_
  · intro x0 hgood
    let pc := pCond pv (c3Sa E BV st a) x0
    have hpc0 : ∀ k, 0 ≤ pc k := pCond_nonneg hp0 (c3Sa E BV st a) x0
    have hpc1 : ∀ k, pc k ≤ 1 := pCond_le_one hp1 (c3Sa E BV st a) x0
    let P0 : Finset (Fin m × Fin D) :=
      (c3SaPairs E BV st a).filter (fun bi => actB x0 bi.1 bi.2 = true)
    have hP0_le : (P0.card : ℝ) ≤ 2 * (r : ℝ) * η * DtV := by
      have heq : P0.card = ((c3Sa E BV st a).filter (fun k => x0 k = true)).card := by
        unfold c3Sa; dsimp only [P0]
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj_Sa]; congr 1
      rw [heq]; exact hgood
    let P0u : Finset (Fin m × Fin D) := P0.filter (fun bi => c3Wa E BV st a x0 bi.1 ≤ 1)
    have hP0u_le : (P0u.card : ℝ) ≤ 2 * (r : ℝ) * η * DtV :=
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hP0_le
    have hP0u_uniq : ∀ b i1 i2, (b, i1) ∈ P0u → (b, i2) ∈ P0u → i1 = i2 := by
      intro b i1 i2 h1 h2'
      by_contra hne
      have hwa1 := (Finset.mem_filter.mp h1).2
      have h1' := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
      have h2'' := Finset.mem_filter.mp (Finset.mem_filter.mp h2').1
      have h1p := Finset.mem_filter.mp h1'.1
      have h2p := Finset.mem_filter.mp h2''.1
      have hbH := (Finset.mem_filter.mp (Finset.mem_product.mp h1p.1).1).1
      have hpair : ({i1, i2} : Finset (Fin D)) ⊆
          (st.L_cur a ∩ st.L_cur b).filter (fun i => actOn E BV st x0 b i) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_inter.mpr ⟨(Finset.mem_product.mp h1p.1).2, h1p.2⟩, ⟨hbH, h1p.2, h1'.2⟩⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_inter.mpr ⟨(Finset.mem_product.mp h2p.1).2, h2p.2⟩, ⟨hbH, h2p.2, h2''.2⟩⟩
      have h2le : 2 ≤ c3Wa E BV st a x0 b := by
        calc 2 = ({i1, i2} : Finset (Fin D)).card := (Finset.card_pair hne).symm
          _ ≤ c3Wa E BV st a x0 b := Finset.card_le_card hpair
      dsimp only at hwa1
      omega
    let g3 : (Fin (Fintype.card (Coord V m D)) → Bool) → ℝ := fun x =>
      ((P0u.filter (fun bi =>
        ∃ j ∈ st.L_cur bi.1 \ st.L_cur a, actOn E BV st x bi.1 j)).card : ℝ)
    have heq_prob : prodProb pc (fun x => c3F3 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) =
        prodProb pc (fun x => g3 x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) := by
      refine prodProb_congr_of_pCond hp0 hp1 (c3Sa E BV st a) x0 fun x hxS => ?_
      have hact_eq : ∀ b ∈ c3Ha E BV st a, ∀ i ∈ st.L_cur a,
          actOn E BV st x b i ↔ actOn E BV st x0 b i := by
        intro b hbHa i hiLa
        by_cases hbiL : i ∈ st.L_cur b
        · have hk : coordEquivFin V m D (.act b i) ∈ c3Sa E BV st a :=
            Finset.mem_image.mpr ⟨(b, i),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbHa, hiLa⟩, hbiL⟩, rfl⟩
          simp [actOn, actB, hxS _ hk]
        · simp [actOn, hbiL]
      have hwa_eq : ∀ b ∈ c3Ha E BV st a, c3Wa E BV st a x b = c3Wa E BV st a x0 b := by
        intro b hbHa; unfold c3Wa; congr 1
        refine Finset.filter_congr fun i hiI => hact_eq b hbHa i (Finset.mem_inter.mp hiI).1
      have hf3_eq : c3F3 E BV st a x = g3 x := by
        unfold c3F3; dsimp only [g3]; congr 2; ext bi
        rcases bi with ⟨b, i⟩
        simp only [P0u, P0, c3SaPairs, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨hbHa, hiLa⟩, hact_x, hwa_x, hex⟩
          have hact0 := (hact_eq b hbHa i hiLa).mp hact_x
          rw [hwa_eq b hbHa] at hwa_x
          exact ⟨⟨⟨⟨⟨hbHa, hiLa⟩, hact0.2.1⟩, hact0.2.2⟩, hwa_x⟩, hex⟩
        · rintro ⟨⟨⟨⟨⟨hbHa, hiLa⟩, hbiL⟩, hact0b⟩, hwa0⟩, hex⟩
          have hbH := (Finset.mem_filter.mp hbHa).1
          have hact_x := (hact_eq b hbHa i hiLa).mpr ⟨hbH, hbiL, hact0b⟩
          rw [← hwa_eq b hbHa] at hwa0
          exact ⟨⟨hbHa, hiLa⟩, hact_x, hwa0, hex⟩
      rw [hf3_eq]
    rw [heq_prob]
    have hpc_out : ∀ b j, j ∉ st.L_cur a →
        pc (coordEquivFin V m D (.act b j)) = pCoordOf E BV st r η p (.act b j) := by
      intro b j hj
      have hnot : coordEquivFin V m D (.act b j) ∉ c3Sa E BV st a := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨⟨b', j'⟩, hmem', heq⟩
        have := (coordEquivFin V m D).injective heq
        injection this with _ hj'; subst hj'
        exact hj (Finset.mem_product.mp (Finset.mem_filter.mp hmem').1).2
      simp [pc, pCond, hnot, pv, pVec_apply, p]
    have hμ3 : prodExp pc g3 ≤ 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
      have hg3_eq : ∀ x, g3 x = ∑ bi ∈ P0u,
          (if (∃ j ∈ st.L_cur bi.1 \ st.L_cur a, actOn E BV st x bi.1 j) then (1 : ℝ) else 0) := by
        intro x; dsimp only [g3]; rw [Finset.card_filter]; simp
      rw [show prodExp pc g3 = prodExp pc (fun x => ∑ bi ∈ P0u,
          if (∃ j ∈ st.L_cur bi.1 \ st.L_cur a, actOn E BV st x bi.1 j) then (1 : ℝ) else 0) by
            congr 1; ext x; exact hg3_eq x,
        prodExp_sum pc P0u]
      have hterm : ∀ bi ∈ P0u, prodExp pc (fun x =>
          if (∃ j ∈ st.L_cur bi.1 \ st.L_cur a, actOn E BV st x bi.1 j) then (1 : ℝ) else 0) ≤ η := by
        intro bi hbi
        have hbH : bi.1 ∈ st.H_cur :=
          (Finset.mem_filter.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hbi).1).1).1).1).1
        let Tbi := (st.L_cur bi.1 \ st.L_cur a).image (fun j => coordEquivFin V m D (.act bi.1 j))
        have hinj : Function.Injective (fun j : Fin D => coordEquivFin V m D (.act bi.1 j)) := by
          intro j1 j2 h; have := (coordEquivFin V m D).injective h; injection this
        have heq_i : ∀ x, (if (∃ j ∈ st.L_cur bi.1 \ st.L_cur a, actOn E BV st x bi.1 j)
            then (1 : ℝ) else 0) = (if (∃ k ∈ Tbi, x k = true) then (1 : ℝ) else 0) := by
          intro x; congr 1; apply propext
          simp only [Tbi, Finset.mem_image, exists_exists_and_eq_and, Finset.mem_sdiff]
          constructor
          · rintro ⟨j, ⟨hj1, hj2⟩, _, _, hact⟩; exact ⟨j, ⟨hj1, hj2⟩, hact⟩
          · rintro ⟨j, ⟨hj1, hj2⟩, hact⟩; exact ⟨j, ⟨hj1, hj2⟩, hbH, hj1, hact⟩
        rw [show prodExp pc (fun x => if (∃ j ∈ st.L_cur bi.1 \ st.L_cur a,
            actOn E BV st x bi.1 j) then (1 : ℝ) else 0) =
            prodExp pc (fun x => if (∃ k ∈ Tbi, x k = true) then (1 : ℝ) else 0) by
              congr 1; ext x; exact heq_i x]
        refine le_trans (prodExp_exists_bit_le hpc0 hpc1 Tbi) ?_
        dsimp only [Tbi]; rw [Finset.sum_image (fun j1 _ j2 _ h => hinj h)]
        calc ∑ j ∈ st.L_cur bi.1 \ st.L_cur a, pc (coordEquivFin V m D (.act bi.1 j))
            = ∑ _j ∈ st.L_cur bi.1 \ st.L_cur a, p := Finset.sum_congr rfl fun j hj => by
                rcases Finset.mem_sdiff.mp hj with ⟨hj1, hj2⟩
                rw [hpc_out bi.1 j hj2]; simp [pCoordOf, hbH, hj1, p]
          _ = ((st.L_cur bi.1 \ st.L_cur a).card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((st.L_cur bi.1).card : ℝ) * p :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset)
                (pAct_pos ctx).le
          _ ≤ η := listCard_mul_pAct_le ctx bi.1 hbH
      calc ∑ bi ∈ P0u, prodExp pc _
          ≤ ∑ _bi ∈ P0u, η := Finset.sum_le_sum hterm
        _ = (P0u.card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (r : ℝ) * η * DtV) * η := mul_le_mul_of_nonneg_right hP0u_le hη0.le
        _ ≤ 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
            have hr_le : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
            nlinarith [show 0 ≤ η ^ 2 * DtV by positivity]
    let c3 : Coord V m D → ℝ := fun u =>
      match u with
      | .act b j => if (∃ i, (b, i) ∈ P0u) ∧ j ∈ st.L_cur b \ st.L_cur a then 1 else 0
      | _ => 0
    have hc3_le : ∀ u, c3 u ≤ 1 := fun u => by
      cases u with
      | act b j => simp only [c3]; split_ifs <;> norm_num
      | _ => simp only [c3]; norm_num
    have hlip3 : ∀ x u, |g3 (Function.update x (coordEquivFin V m D u) true) -
        g3 (Function.update x (coordEquivFin V m D u) false)| ≤ c3 u := by
      intro x u
      cases u with
      | act b j =>
        by_cases hcond : (∃ i, (b, i) ∈ P0u) ∧ j ∈ st.L_cur b \ st.L_cur a
        · simp only [c3, hcond, ↓reduceIte]
          rcases hcond with ⟨⟨i0, hi0⟩, hjS⟩
          dsimp only [g3]
          refine le_trans (abs_card_sub_le _ _ ({(b, i0)} : Finset (Fin m × Fin D)) ?_ ?_) (by simp)
          · intro bi hbi
            rcases Finset.mem_sdiff.mp hbi with ⟨h1, h2'⟩
            by_contra hne
            have hbi_ne : bi ≠ (b, i0) := fun h => hne (Finset.mem_singleton.mpr h)
            simp only [Finset.mem_filter] at h1
            rcases h1 with ⟨hbiP, k, hkS, hkH, hkL, hkx⟩
            have hbb : bi.1 ≠ b := by
              intro heq
              exact hbi_ne (Prod.ext heq (hP0u_uniq b bi.2 i0 (heq ▸ hbiP) hi0))
            have hne_c : coordEquivFin V m D (.act bi.1 k) ≠ coordEquivFin V m D (.act b j) := by
              intro h; exact hbb (by injection ((coordEquivFin V m D).injective h))
            apply h2'
            simp only [Finset.mem_filter]
            exact ⟨hbiP, k, hkS, hkH, hkL, by simpa [actB, Function.update_of_ne hne_c] using hkx⟩
          · intro bi hbi
            rcases Finset.mem_sdiff.mp hbi with ⟨h1, h2'⟩
            by_contra hne
            have hbi_ne : bi ≠ (b, i0) := fun h => hne (Finset.mem_singleton.mpr h)
            simp only [Finset.mem_filter] at h1
            rcases h1 with ⟨hbiP, k, hkS, hkH, hkL, hkx⟩
            have hbb : bi.1 ≠ b := by
              intro heq
              exact hbi_ne (Prod.ext heq (hP0u_uniq b bi.2 i0 (heq ▸ hbiP) hi0))
            have hne_c : coordEquivFin V m D (.act bi.1 k) ≠ coordEquivFin V m D (.act b j) := by
              intro h; exact hbb (by injection ((coordEquivFin V m D).injective h))
            apply h2'
            simp only [Finset.mem_filter]
            exact ⟨hbiP, k, hkS, hkH, hkL, by simpa [actB, Function.update_of_ne hne_c] using hkx⟩
        · simp only [c3, hcond, ↓reduceIte]
          have heq : g3 (Function.update x (coordEquivFin V m D (.act b j)) true) =
              g3 (Function.update x (coordEquivFin V m D (.act b j)) false) := by
            dsimp only [g3]; congr 2; ext bi; simp only [Finset.mem_filter]
            refine and_congr_right fun hbi => ?_
            refine exists_congr fun k => and_congr_right fun hkS => ?_
            by_cases hbk : bi.1 = b ∧ k = j
            · rcases hbk with ⟨hb1, rfl⟩
              exact absurd ⟨⟨bi.2, hb1 ▸ hbi⟩, hb1 ▸ hkS⟩ hcond
            · have hne_c : coordEquivFin V m D (.act bi.1 k) ≠ coordEquivFin V m D (.act b j) := by
                intro h; have := (coordEquivFin V m D).injective h; injection this with h1 h2'
                exact hbk ⟨h1, h2'⟩
              simp [actOn, actB, Function.update_of_ne hne_c]
          rw [heq, sub_self, abs_zero]
      | thin b j =>
        simp only [c3]
        have heq : g3 (Function.update x (coordEquivFin V m D (.thin b j)) true) =
            g3 (Function.update x (coordEquivFin V m D (.thin b j)) false) := by
          dsimp only [g3]; congr 2; ext bi; simp only [Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          refine exists_congr fun k => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act bi.1 k) ≠ coordEquivFin V m D (.thin b j) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
      | dum v j =>
        simp only [c3]
        have heq : g3 (Function.update x (coordEquivFin V m D (.dum v j)) true) =
            g3 (Function.update x (coordEquivFin V m D (.dum v j)) false) := by
          dsimp only [g3]; congr 2; ext bi; simp only [Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          refine exists_congr fun k => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act bi.1 k) ≠ coordEquivFin V m D (.dum v j) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
      | ph b =>
        simp only [c3]
        have heq : g3 (Function.update x (coordEquivFin V m D (.ph b)) true) =
            g3 (Function.update x (coordEquivFin V m D (.ph b)) false) := by
          dsimp only [g3]; congr 2; ext bi; simp only [Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          refine exists_congr fun k => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act bi.1 k) ≠ coordEquivFin V m D (.ph b) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
    have hV3 : ∑ u : Coord V m D, pc (coordEquivFin V m D u) * (c3 u) ^ 2 ≤
        2 * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
      rw [sum_coord_eq]
      have h0_1 : ∑ b : Fin m, ∑ j : Fin D, pc (coordEquivFin V m D (.thin b j)) *
          (c3 (.thin b j)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c3]
      have h0_2 : ∑ v : V, ∑ j : Fin D, pc (coordEquivFin V m D (.dum v j)) *
          (c3 (.dum v j)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c3]
      have h0_3 : ∑ b : Fin m, pc (coordEquivFin V m D (.ph b)) *
          (c3 (.ph b)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => by simp [c3]
      rw [h0_1, h0_2, h0_3, add_zero, add_zero, add_zero]
      let B0 := P0u.image Prod.fst
      have hB0_card : B0.card ≤ P0u.card := Finset.card_image_le
      calc ∑ b : Fin m, ∑ j : Fin D, pc (coordEquivFin V m D (.act b j)) * (c3 (.act b j)) ^ 2
          = ∑ b ∈ B0, ∑ _j ∈ st.L_cur b \ st.L_cur a, p := by
            rw [← Finset.sum_subset (Finset.subset_univ B0)]
            · refine Finset.sum_congr rfl fun b hbB0 => ?_
              obtain ⟨⟨b', i0⟩, hbi0, hb'eq⟩ := Finset.mem_image.mp hbB0
              dsimp only at hb'eq; subst hb'eq
              have hbH : b' ∈ st.H_cur :=
                (Finset.mem_filter.mp (Finset.mem_product.mp
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hbi0).1).1).1).1).1
              rw [← Finset.sum_subset (Finset.subset_univ (st.L_cur b' \ st.L_cur a))]
              · refine Finset.sum_congr rfl fun j hjS => ?_
                rcases Finset.mem_sdiff.mp hjS with ⟨hj1, hj2⟩
                rw [hpc_out b' j hj2]
                simp [pCoordOf, c3, hbH, hj1, hj2, p, show ∃ i, (b', i) ∈ P0u from ⟨i0, hbi0⟩]
              · intro j _ hj; simp only [c3]; rw [if_neg (fun h => hj h.2)]; simp
            · intro b _ hb; refine Finset.sum_eq_zero fun j _ => ?_
              simp only [c3]
              rw [if_neg (fun h => hb (Finset.mem_image.mpr ⟨(b, h.1.choose), h.1.choose_spec, rfl⟩))]
              simp
        _ ≤ ∑ _b ∈ B0, η := by
            refine Finset.sum_le_sum fun b hb => ?_
            obtain ⟨⟨b', i0⟩, hbi0, hb'eq⟩ := Finset.mem_image.mp hb
            dsimp only at hb'eq; subst hb'eq
            have hbH : b' ∈ st.H_cur :=
              (Finset.mem_filter.mp (Finset.mem_product.mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hbi0).1).1).1).1).1
            rw [Finset.sum_const, nsmul_eq_mul]
            exact le_trans (mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) (pAct_pos ctx).le)
              (listCard_mul_pAct_le ctx b' hbH)
        _ = (B0.card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P0u.card : ℝ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast hB0_card) hη0.le
        _ ≤ (2 * (r : ℝ) * η * DtV) * η := mul_le_mul_of_nonneg_right hP0u_le hη0.le
        _ ≤ 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
            have hr_le : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
            nlinarith [show 0 ≤ η ^ 2 * DtV by positivity]
    let t3 := 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV
    have ht3_pos : 0 < t3 := by positivity
    have hV3_nn : 0 ≤ ∑ u : Coord V m D, pc (coordEquivFin V m D u) * (c3 u) ^ 2 :=
      Finset.sum_nonneg fun u _ => mul_nonneg (hpc0 _) (sq_nonneg _)
    have htail := prodProb_upper_tail_coord_of_bounds hpc0 hpc1 g3 c3 1 hc3_le (by norm_num)
      hlip3 ht3_pos hμ3 hV3 (by linarith)
    refine le_trans (Conc.prodProb_mono hpc0 hpc1 fun x hx => ?_) (le_trans htail ?_)
    · dsimp only [t3] at *; linarith
    · apply Real.exp_le_exp.mpr
      rw [neg_le_neg_iff]
      have hden_pos : 0 < 4 * (2 * (r : ℝ) ^ 2 * η ^ 2 * DtV) + 2 * 1 * t3 := by positivity
      rw [div_le_div_iff₀ (by norm_num) hden_pos]
      dsimp only [t3]
      have hbase : 0 ≤ (r : ℝ) ^ 2 * η ^ 4 * DtV ^ 2 := by positivity
      have hη1 : η ≤ 1 := le_trans hη_le (by norm_num)
      have h1 : η ^ 3 * DtV * (12 * (r : ℝ) ^ 2 * η ^ 2 * DtV) ≤
          12 * (r : ℝ) ^ 2 * η ^ 4 * DtV ^ 2 := by
        have : η ^ 3 * DtV * (12 * (r : ℝ) ^ 2 * η ^ 2 * DtV) =
            (12 * (r : ℝ) ^ 2 * η ^ 4 * DtV ^ 2) * η := by ring
        rw [this]; nlinarith
      have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr1
      nlinarith

set_option maxHeartbeats 800000 in
private lemma c3_f4_bound {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (a : Fin m) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => (((c3Sa E BV st a).filter (fun k => x k = true)).card : ℝ) ≤
        2 * (r : ℝ) * η * Dt r η D0 t ∧
        c3F4 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t) ≤
      Real.exp (-(η ^ 3 * Dt r η D0 t / 5)) := by
  classical
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  let p := pAct r η D0 t ε_t
  let DtV := Dt r η D0 t
  have hp0 : ∀ k, 0 ≤ pv k := pVec_nonneg ctx
  have hp1 : ∀ k, pv k ≤ 1 := pVec_le_one ctx
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  have hη0 : 0 < η := ctx.hη0
  have hη_le : η ≤ 1 / 16000 := η_le_inv_16000 ctx
  have hDt_pos : 0 < DtV := by dsimp only [DtV, Dt]; linarith [ctx.hDt_ge1]
  have hinj_Sa : Function.Injective (fun bi : Fin m × Fin D =>
      coordEquivFin V m D (.act bi.1 bi.2)) := by
    intro bi1 bi2 h; have := (coordEquivFin V m D).injective h
    injection this with h1 h2'; exact Prod.ext h1 h2'
  let GoodA : (Fin (Fintype.card (Coord V m D)) → Bool) → Prop :=
    fun x0 => (((c3Sa E BV st a).filter (fun k => x0 k = true)).card : ℝ) ≤ 2 * (r : ℝ) * η * DtV
  refine prodProb_good_and_bad_le hp0 hp1 (c3Sa E BV st a) GoodA
    (fun x => c3F4 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
    (fun x y hxy => by
      have hfilt : (c3Sa E BV st a).filter (fun k => x k = true) =
          (c3Sa E BV st a).filter (fun k => y k = true) :=
        Finset.filter_congr fun k hk => by rw [hxy k hk]
      dsimp only [GoodA]; rw [hfilt])
    (Real.exp_nonneg _) ?_
  · intro x0 hgood
    let pc := pCond pv (c3Sa E BV st a) x0
    have hpc0 : ∀ k, 0 ≤ pc k := pCond_nonneg hp0 (c3Sa E BV st a) x0
    have hpc1 : ∀ k, pc k ≤ 1 := pCond_le_one hp1 (c3Sa E BV st a) x0
    let P0 : Finset (Fin m × Fin D) :=
      (c3SaPairs E BV st a).filter (fun bi => actB x0 bi.1 bi.2 = true)
    have hP0_le : (P0.card : ℝ) ≤ 2 * (r : ℝ) * η * DtV := by
      have heq : P0.card = ((c3Sa E BV st a).filter (fun k => x0 k = true)).card := by
        unfold c3Sa; dsimp only [P0]
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj_Sa]; congr 1
      rw [heq]; exact hgood
    let P0v : Finset (Fin m × Fin D) := P0.filter (fun bi => c3Da E BV st a x0 bi.2 ≤ 1)
    have hP0v_le : (P0v.card : ℝ) ≤ 2 * (r : ℝ) * η * DtV :=
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hP0_le
    have hP0v_uniq : ∀ b1 b2 i, (b1, i) ∈ P0v → (b2, i) ∈ P0v → b1 = b2 := by
      intro b1 b2 i h1 h2'
      by_contra hne
      have hda1 := (Finset.mem_filter.mp h1).2
      have h1' := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
      have h2'' := Finset.mem_filter.mp (Finset.mem_filter.mp h2').1
      have h1p := Finset.mem_filter.mp h1'.1
      have h2p := Finset.mem_filter.mp h2''.1
      have hb1Ha := (Finset.mem_product.mp h1p.1).1
      have hb2Ha := (Finset.mem_product.mp h2p.1).1
      have hpair : ({b1, b2} : Finset (Fin m)) ⊆ (c3Ha E BV st a).filter (fun e => actOn E BV st x0 e i) := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hb1Ha, (Finset.mem_filter.mp hb1Ha).1, h1p.2, h1'.2⟩
        · exact Finset.mem_filter.mpr ⟨hb2Ha, (Finset.mem_filter.mp hb2Ha).1, h2p.2, h2''.2⟩
      have h2le : 2 ≤ c3Da E BV st a x0 i := by
        calc 2 = ({b1, b2} : Finset (Fin m)).card := (Finset.card_pair hne).symm
          _ ≤ c3Da E BV st a x0 i := Finset.card_le_card hpair
      dsimp only at hda1
      omega
    let g4 : (Fin (Fintype.card (Coord V m D)) → Bool) → ℝ := fun x =>
      ((P0v.filter (fun bi =>
        ∃ c ∈ st.H_cur \ c3Ha E BV st a, (E bi.1 ∩ E c).Nonempty ∧ actOn E BV st x c bi.2)).card : ℝ)
    have heq_prob : prodProb pc (fun x => c3F4 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) =
        prodProb pc (fun x => g4 x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) := by
      refine prodProb_congr_of_pCond hp0 hp1 (c3Sa E BV st a) x0 fun x hxS => ?_
      have hact_eq : ∀ b ∈ c3Ha E BV st a, ∀ i ∈ st.L_cur a,
          actOn E BV st x b i ↔ actOn E BV st x0 b i := by
        intro b hbHa i hiLa
        by_cases hbiL : i ∈ st.L_cur b
        · have hk : coordEquivFin V m D (.act b i) ∈ c3Sa E BV st a :=
            Finset.mem_image.mpr ⟨(b, i),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbHa, hiLa⟩, hbiL⟩, rfl⟩
          simp [actOn, actB, hxS _ hk]
        · simp [actOn, hbiL]
      have hda_eq : ∀ i ∈ st.L_cur a, c3Da E BV st a x i = c3Da E BV st a x0 i := by
        intro i hiLa; unfold c3Da; congr 1
        refine Finset.filter_congr fun b hbHa => hact_eq b hbHa i hiLa
      have hf4_eq : c3F4 E BV st a x = g4 x := by
        unfold c3F4; dsimp only [g4]; congr 2; ext bi
        rcases bi with ⟨b, i⟩
        simp only [P0v, P0, c3SaPairs, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨hbHa, hiLa⟩, hact_x, hda_x, hex⟩
          have hact0 := (hact_eq b hbHa i hiLa).mp hact_x
          rw [hda_eq i hiLa] at hda_x
          exact ⟨⟨⟨⟨⟨hbHa, hiLa⟩, hact0.2.1⟩, hact0.2.2⟩, hda_x⟩, hex⟩
        · rintro ⟨⟨⟨⟨⟨hbHa, hiLa⟩, hbiL⟩, hact0b⟩, hda0⟩, hex⟩
          have hbH := (Finset.mem_filter.mp hbHa).1
          have hact_x := (hact_eq b hbHa i hiLa).mpr ⟨hbH, hbiL, hact0b⟩
          rw [← hda_eq i hiLa] at hda0
          exact ⟨⟨hbHa, hiLa⟩, hact_x, hda0, hex⟩
      rw [hf4_eq]
    rw [heq_prob]
    have hpc_out : ∀ c i, c ∉ c3Ha E BV st a →
        pc (coordEquivFin V m D (.act c i)) = pCoordOf E BV st r η p (.act c i) := by
      intro c i hc
      have hnot : coordEquivFin V m D (.act c i) ∉ c3Sa E BV st a := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨⟨c', i'⟩, hmem', heq⟩
        have := (coordEquivFin V m D).injective heq
        injection this with hc' _; subst hc'
        exact hc (Finset.mem_product.mp (Finset.mem_filter.mp hmem').1).1
      simp [pc, pCond, hnot, pv, pVec_apply, p]
    have hμ4 : prodExp pc g4 ≤ 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
      have hg4_eq : ∀ x, g4 x = ∑ bi ∈ P0v,
          (if (∃ c ∈ st.H_cur \ c3Ha E BV st a, (E bi.1 ∩ E c).Nonempty ∧ actOn E BV st x c bi.2)
            then (1 : ℝ) else 0) := by
        intro x; dsimp only [g4]; rw [Finset.card_filter]; simp
      rw [show prodExp pc g4 = prodExp pc (fun x => ∑ bi ∈ P0v,
          if (∃ c ∈ st.H_cur \ c3Ha E BV st a, (E bi.1 ∩ E c).Nonempty ∧ actOn E BV st x c bi.2)
            then (1 : ℝ) else 0) by congr 1; ext x; exact hg4_eq x,
        prodExp_sum pc P0v]
      have hterm : ∀ bi ∈ P0v, prodExp pc (fun x =>
          if (∃ c ∈ st.H_cur \ c3Ha E BV st a, (E bi.1 ∩ E c).Nonempty ∧ actOn E BV st x c bi.2)
            then (1 : ℝ) else 0) ≤ (r : ℝ) * η := by
        intro bi _
        let Cbi := (st.H_cur \ c3Ha E BV st a).filter (fun c => (E bi.1 ∩ E c).Nonempty ∧ bi.2 ∈ st.L_cur c)
        let Tbi := Cbi.image (fun c => coordEquivFin V m D (.act c bi.2))
        have hinj : Function.Injective (fun c : Fin m => coordEquivFin V m D (.act c bi.2)) := by
          intro c1 c2 h; have := (coordEquivFin V m D).injective h; injection this
        have heq_i : ∀ x, (if (∃ c ∈ st.H_cur \ c3Ha E BV st a,
            (E bi.1 ∩ E c).Nonempty ∧ actOn E BV st x c bi.2) then (1 : ℝ) else 0) =
            (if (∃ k ∈ Tbi, x k = true) then (1 : ℝ) else 0) := by
          intro x; congr 1; apply propext
          simp only [Tbi, Cbi, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff,
            exists_exists_and_eq_and, actOn, actB]
          constructor
          · rintro ⟨c, ⟨hcH, hcHa⟩, hne, _, hcL, hact⟩; exact ⟨c, ⟨⟨hcH, hcHa⟩, hne, hcL⟩, hact⟩
          · rintro ⟨c, ⟨⟨hcH, hcHa⟩, hne, hcL⟩, hact⟩; exact ⟨c, ⟨hcH, hcHa⟩, hne, hcH, hcL, hact⟩
        rw [show prodExp pc (fun x => if (∃ c ∈ st.H_cur \ c3Ha E BV st a,
            (E bi.1 ∩ E c).Nonempty ∧ actOn E BV st x c bi.2) then (1 : ℝ) else 0) =
            prodExp pc (fun x => if (∃ k ∈ Tbi, x k = true) then (1 : ℝ) else 0) by
              congr 1; ext x; exact heq_i x]
        refine le_trans (prodExp_exists_bit_le hpc0 hpc1 Tbi) ?_
        dsimp only [Tbi]; rw [Finset.sum_image (fun c1 _ c2 _ h => hinj h)]
        calc ∑ c ∈ Cbi, pc (coordEquivFin V m D (.act c bi.2))
            = ∑ _c ∈ Cbi, p := Finset.sum_congr rfl fun c hc => by
                rcases Finset.mem_filter.mp hc with ⟨hcS, _, hcL⟩
                rcases Finset.mem_sdiff.mp hcS with ⟨hcH, hcHa⟩
                rw [hpc_out c bi.2 hcHa]; simp [pCoordOf, hcH, hcL, p]
          _ = (Cbi.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((st.H_cur.filter (fun c => (E c ∩ E bi.1).Nonempty ∧ bi.2 ∈ st.L_cur c)).card : ℝ) * p := by
              have hsub : Cbi ⊆ st.H_cur.filter (fun c => (E c ∩ E bi.1).Nonempty ∧ bi.2 ∈ st.L_cur c) := by
                intro c hc
                rcases Finset.mem_filter.mp hc with ⟨hcS, hne, hcL⟩
                rw [Finset.inter_comm] at hne
                exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hcS).1, hne, hcL⟩
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (pAct_pos ctx).le
          _ ≤ ((E bi.1).card : ℝ) * η := sum_inter_mul_pAct_le ctx (E bi.1) bi.2
          _ ≤ (r : ℝ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast ctx.hcard bi.1) hη0.le
      calc ∑ bi ∈ P0v, prodExp pc _
          ≤ ∑ _bi ∈ P0v, (r : ℝ) * η := Finset.sum_le_sum hterm
        _ = (P0v.card : ℝ) * ((r : ℝ) * η) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (r : ℝ) * η * DtV) * ((r : ℝ) * η) :=
            mul_le_mul_of_nonneg_right hP0v_le (by positivity)
        _ = 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV := by ring
    let c4 : Coord V m D → ℝ := fun u =>
      match u with
      | .act c i =>
          if c ∈ st.H_cur \ c3Ha E BV st a ∧ i ∈ st.L_cur c ∧
            ∃ b, (b, i) ∈ P0v ∧ (E b ∩ E c).Nonempty then 1 else 0
      | _ => 0
    have hc4_le : ∀ u, c4 u ≤ 1 := fun u => by
      cases u with
      | act c i => simp only [c4]; split_ifs <;> norm_num
      | _ => simp only [c4]; norm_num
    have hlip4 : ∀ x u, |g4 (Function.update x (coordEquivFin V m D u) true) -
        g4 (Function.update x (coordEquivFin V m D u) false)| ≤ c4 u := by
      intro x u
      cases u with
      | act c i =>
        by_cases hcond : c ∈ st.H_cur \ c3Ha E BV st a ∧ i ∈ st.L_cur c ∧
            ∃ b, (b, i) ∈ P0v ∧ (E b ∩ E c).Nonempty
        · simp only [c4, hcond, ↓reduceIte]
          rcases hcond with ⟨_, _, ⟨b0, hb0, _⟩⟩
          dsimp only [g4]
          refine le_trans (abs_card_sub_le _ _ ({(b0, i)} : Finset (Fin m × Fin D)) ?_ ?_) (by simp)
          · intro bi hbi
            rcases Finset.mem_sdiff.mp hbi with ⟨h1, h2'⟩
            by_contra hne
            have hbi_ne : bi ≠ (b0, i) := fun h => hne (Finset.mem_singleton.mpr h)
            rcases Finset.mem_filter.mp h1 with ⟨hbiP, c', hc'S, hne', hc'H, hc'L, hc'x⟩
            have hii : bi.2 ≠ i := by
              intro heq
              exact hbi_ne (Prod.ext (hP0v_uniq bi.1 b0 i (heq ▸ hbiP) hb0) heq)
            have hne_c : coordEquivFin V m D (.act c' bi.2) ≠ coordEquivFin V m D (.act c i) := by
              intro h; exact hii (by injection ((coordEquivFin V m D).injective h))
            apply h2'
            refine Finset.mem_filter.mpr ⟨hbiP, c', hc'S, hne', hc'H, hc'L, ?_⟩
            simpa [actB, Function.update_of_ne hne_c] using hc'x
          · intro bi hbi
            rcases Finset.mem_sdiff.mp hbi with ⟨h1, h2'⟩
            by_contra hne
            have hbi_ne : bi ≠ (b0, i) := fun h => hne (Finset.mem_singleton.mpr h)
            rcases Finset.mem_filter.mp h1 with ⟨hbiP, c', hc'S, hne', hc'H, hc'L, hc'x⟩
            have hii : bi.2 ≠ i := by
              intro heq
              exact hbi_ne (Prod.ext (hP0v_uniq bi.1 b0 i (heq ▸ hbiP) hb0) heq)
            have hne_c : coordEquivFin V m D (.act c' bi.2) ≠ coordEquivFin V m D (.act c i) := by
              intro h; exact hii (by injection ((coordEquivFin V m D).injective h))
            apply h2'
            refine Finset.mem_filter.mpr ⟨hbiP, c', hc'S, hne', hc'H, hc'L, ?_⟩
            simpa [actB, Function.update_of_ne hne_c] using hc'x
        · simp only [c4, hcond, ↓reduceIte]
          have heq : g4 (Function.update x (coordEquivFin V m D (.act c i)) true) =
              g4 (Function.update x (coordEquivFin V m D (.act c i)) false) := by
            dsimp only [g4]; congr 2
            refine Finset.filter_congr fun bi hbi => ?_
            refine exists_congr fun c' => and_congr_right fun hc'S => and_congr_right fun hne' => ?_
            by_cases hci : c' = c ∧ bi.2 = i
            · rcases hci with ⟨rfl, hi2⟩
              by_cases hcL : bi.2 ∈ st.L_cur c'
              · exact absurd ⟨hc'S, hi2 ▸ hcL, ⟨bi.1, hi2 ▸ hbi, hne'⟩⟩ hcond
              · simp [actOn, hcL]
            · have hne_c : coordEquivFin V m D (.act c' bi.2) ≠ coordEquivFin V m D (.act c i) := by
                intro h; have := (coordEquivFin V m D).injective h; injection this with h1 h2'
                exact hci ⟨h1, h2'⟩
              simp [actOn, actB, Function.update_of_ne hne_c]
          rw [heq, sub_self, abs_zero]
      | thin c i =>
        simp only [c4]
        have heq : g4 (Function.update x (coordEquivFin V m D (.thin c i)) true) =
            g4 (Function.update x (coordEquivFin V m D (.thin c i)) false) := by
          dsimp only [g4]; congr 2
          refine Finset.filter_congr fun bi _ => ?_
          refine exists_congr fun c' => and_congr_right fun _ => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act c' bi.2) ≠ coordEquivFin V m D (.thin c i) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
      | dum v i =>
        simp only [c4]
        have heq : g4 (Function.update x (coordEquivFin V m D (.dum v i)) true) =
            g4 (Function.update x (coordEquivFin V m D (.dum v i)) false) := by
          dsimp only [g4]; congr 2
          refine Finset.filter_congr fun bi _ => ?_
          refine exists_congr fun c' => and_congr_right fun _ => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act c' bi.2) ≠ coordEquivFin V m D (.dum v i) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
      | ph c =>
        simp only [c4]
        have heq : g4 (Function.update x (coordEquivFin V m D (.ph c)) true) =
            g4 (Function.update x (coordEquivFin V m D (.ph c)) false) := by
          dsimp only [g4]; congr 2
          refine Finset.filter_congr fun bi _ => ?_
          refine exists_congr fun c' => and_congr_right fun _ => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act c' bi.2) ≠ coordEquivFin V m D (.ph c) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
    have hV4 : ∑ u : Coord V m D, pc (coordEquivFin V m D u) * (c4 u) ^ 2 ≤
        2 * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
      rw [sum_coord_eq]
      have h0_1 : ∑ c : Fin m, ∑ i : Fin D, pc (coordEquivFin V m D (.thin c i)) *
          (c4 (.thin c i)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c4]
      have h0_2 : ∑ v : V, ∑ i : Fin D, pc (coordEquivFin V m D (.dum v i)) *
          (c4 (.dum v i)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c4]
      have h0_3 : ∑ c : Fin m, pc (coordEquivFin V m D (.ph c)) *
          (c4 (.ph c)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => by simp [c4]
      rw [h0_1, h0_2, h0_3, add_zero, add_zero, add_zero]
      calc ∑ c : Fin m, ∑ i : Fin D, pc (coordEquivFin V m D (.act c i)) * (c4 (.act c i)) ^ 2
          ≤ ∑ c : Fin m, ∑ i : Fin D, ∑ bi ∈ P0v,
              if c ∈ st.H_cur \ c3Ha E BV st a ∧ i = bi.2 ∧ i ∈ st.L_cur c ∧ (E bi.1 ∩ E c).Nonempty
              then p else 0 := by
            refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => ?_
            by_cases hcond : c ∈ st.H_cur \ c3Ha E BV st a ∧ i ∈ st.L_cur c ∧
                ∃ b, (b, i) ∈ P0v ∧ (E b ∩ E c).Nonempty
            · rcases hcond with ⟨hcS, hiL, b0, hb0, hne0⟩
              rcases Finset.mem_sdiff.mp hcS with ⟨hcH, hcHa⟩
              have hpc_eq : pc (coordEquivFin V m D (.act c i)) * (c4 (.act c i)) ^ 2 = p := by
                rw [hpc_out c i hcHa]
                simp [pCoordOf, c4, hcH, hcHa, hiL, p,
                  show ∃ b, (b, i) ∈ P0v ∧ (E b ∩ E c).Nonempty from ⟨b0, hb0, hne0⟩]
              rw [hpc_eq]
              have hle : (if c ∈ st.H_cur \ c3Ha E BV st a ∧ i = (b0, i).2 ∧ i ∈ st.L_cur c ∧
                  (E (b0, i).1 ∩ E c).Nonempty then p else 0) ≤
                  ∑ bi ∈ P0v, if c ∈ st.H_cur \ c3Ha E BV st a ∧ i = bi.2 ∧ i ∈ st.L_cur c ∧
                    (E bi.1 ∩ E c).Nonempty then p else 0 :=
                Finset.single_le_sum (s := P0v)
                  (f := fun bi => if c ∈ st.H_cur \ c3Ha E BV st a ∧ i = bi.2 ∧ i ∈ st.L_cur c ∧
                    (E bi.1 ∩ E c).Nonempty then p else 0)
                  (fun bi _ => by dsimp only; split_ifs; exact (pAct_pos ctx).le; exact le_rfl) hb0
              rw [if_pos ⟨Finset.mem_sdiff.mpr ⟨hcH, hcHa⟩, rfl, hiL, hne0⟩] at hle
              exact hle
            · simp only [c4, hcond, ↓reduceIte, sq, mul_zero]
              exact Finset.sum_nonneg fun bi _ => by split_ifs; exact (pAct_pos ctx).le; exact le_rfl
        _ = ∑ bi ∈ P0v, ∑ c : Fin m, ∑ i : Fin D,
              if c ∈ st.H_cur \ c3Ha E BV st a ∧ i = bi.2 ∧ i ∈ st.L_cur c ∧ (E bi.1 ∩ E c).Nonempty
              then p else 0 := by
            rw [Finset.sum_comm]
            trans ∑ i : Fin D, ∑ bi ∈ P0v, ∑ c : Fin m,
              if c ∈ st.H_cur \ c3Ha E BV st a ∧ i = bi.2 ∧ i ∈ st.L_cur c ∧ (E bi.1 ∩ E c).Nonempty
              then p else 0
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun bi _ => Finset.sum_comm
        _ ≤ ∑ _bi ∈ P0v, (r : ℝ) * η := by
            refine Finset.sum_le_sum fun bi _ => ?_
            have hinner : ∀ c : Fin m, (∑ i : Fin D,
                if c ∈ st.H_cur \ c3Ha E BV st a ∧ i = bi.2 ∧ i ∈ st.L_cur c ∧ (E bi.1 ∩ E c).Nonempty
                then p else 0) =
                if c ∈ st.H_cur \ c3Ha E BV st a ∧ bi.2 ∈ st.L_cur c ∧ (E bi.1 ∩ E c).Nonempty then p else 0 := by
              intro c
              rw [Finset.sum_eq_single bi.2]
              · simp
              · intro i _ hi; rw [if_neg (fun h => hi h.2.1)]
              · intro h; exact absurd (Finset.mem_univ bi.2) h
            simp_rw [hinner]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hsub : (Finset.univ.filter (fun c : Fin m =>
                c ∈ st.H_cur \ c3Ha E BV st a ∧ bi.2 ∈ st.L_cur c ∧ (E bi.1 ∩ E c).Nonempty)) ⊆
                st.H_cur.filter (fun c => (E c ∩ E bi.1).Nonempty ∧ bi.2 ∈ st.L_cur c) := by
              intro c hc
              rcases (Finset.mem_filter.mp hc).2 with ⟨hcS, hcL, hne⟩
              rw [Finset.inter_comm] at hne
              exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hcS).1, hne, hcL⟩
            calc ((Finset.univ.filter _).card : ℝ) * p
                ≤ ((st.H_cur.filter (fun c => (E c ∩ E bi.1).Nonempty ∧ bi.2 ∈ st.L_cur c)).card : ℝ) * p :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (pAct_pos ctx).le
              _ ≤ ((E bi.1).card : ℝ) * η := sum_inter_mul_pAct_le ctx (E bi.1) bi.2
              _ ≤ (r : ℝ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast ctx.hcard bi.1) hη0.le
        _ = (P0v.card : ℝ) * ((r : ℝ) * η) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (r : ℝ) * η * DtV) * ((r : ℝ) * η) :=
            mul_le_mul_of_nonneg_right hP0v_le (by positivity)
        _ = 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV := by ring
    let t4 := 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV
    have ht4_pos : 0 < t4 := by positivity
    have hV4_nn : 0 ≤ ∑ u : Coord V m D, pc (coordEquivFin V m D u) * (c4 u) ^ 2 :=
      Finset.sum_nonneg fun u _ => mul_nonneg (hpc0 _) (sq_nonneg _)
    have htail := prodProb_upper_tail_coord_of_bounds hpc0 hpc1 g4 c4 1 hc4_le (by norm_num)
      hlip4 ht4_pos hμ4 hV4 (by linarith)
    refine le_trans (Conc.prodProb_mono hpc0 hpc1 fun x hx => ?_) (le_trans htail ?_)
    · dsimp only [t4] at *; linarith
    · apply Real.exp_le_exp.mpr
      rw [neg_le_neg_iff]
      have hden_pos : 0 < 4 * (2 * (r : ℝ) ^ 2 * η ^ 2 * DtV) + 2 * 1 * t4 := by positivity
      rw [div_le_div_iff₀ (by norm_num) hden_pos]
      dsimp only [t4]
      have hbase : 0 ≤ (r : ℝ) ^ 2 * η ^ 4 * DtV ^ 2 := by positivity
      have hη1 : η ≤ 1 := le_trans hη_le (by norm_num)
      have h1 : η ^ 3 * DtV * (12 * (r : ℝ) ^ 2 * η ^ 2 * DtV) ≤
          12 * (r : ℝ) ^ 2 * η ^ 4 * DtV ^ 2 := by
        have : η ^ 3 * DtV * (12 * (r : ℝ) ^ 2 * η ^ 2 * DtV) =
            (12 * (r : ℝ) ^ 2 * η ^ 4 * DtV ^ 2) * η := by ring
        rw [this]; nlinarith
      have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr1
      nlinarith

/-- **(C3)**: Exponential upper tail on `|(nextState x).L_cur a \ L_act x a|`. -/
theorem prodProb_L_next_sdiff_act_gt
    {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (a : Fin m) (ha : a ∈ st.H_cur) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => (((nextState E BV st x).L_cur a \ L_act E BV st x a).card : ℝ) >
        20 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t) ≤
      5 * Real.exp (-(η ^ 3 * Dt r η D0 t / 5)) := by
  classical
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  let DtV := Dt r η D0 t
  have hp0 : ∀ k, 0 ≤ pv k := pVec_nonneg ctx
  have hp1 : ∀ k, pv k ≤ 1 := pVec_le_one ctx
  have hη0 : 0 < η := ctx.hη0
  have hDt_pos : 0 < DtV := by dsimp only [DtV, Dt]; linarith [ctx.hDt_ge1]
  let GoodA : (Fin (Fintype.card (Coord V m D)) → Bool) → Prop :=
    fun x0 => (((c3Sa E BV st a).filter (fun k => x0 k = true)).card : ℝ) ≤ 2 * (r : ℝ) * η * DtV
  have hdet : ∀ x, (((nextState E BV st x).L_cur a \ L_act E BV st x a).card : ℝ) ≤
      c3F1 E BV st a x + c3F2 E BV st a x + c3F3 E BV st a x + c3F4 E BV st a x := by
    intro x
    let Ha := c3Ha E BV st a
    let S_all := (nextState E BV st x).L_cur a \ L_act E BV st x a
    let S1 := (st.L_cur a).filter (fun i => 2 ≤ c3Da E BV st a x i)
    let S2 := (st.L_cur a).filter (fun i => ∃ b ∈ Ha, actOn E BV st x b i ∧ 2 ≤ c3Wa E BV st a x b)
    let S3 := (st.L_cur a).filter (fun i => ∃ b ∈ Ha, actOn E BV st x b i ∧ c3Wa E BV st a x b ≤ 1 ∧
      ∃ j ∈ st.L_cur b \ st.L_cur a, actOn E BV st x b j)
    let S4 := (st.L_cur a).filter (fun i => ∃ b ∈ Ha, actOn E BV st x b i ∧ c3Da E BV st a x i ≤ 1 ∧
      ∃ c ∈ st.H_cur \ Ha, (E b ∩ E c).Nonempty ∧ actOn E BV st x c i)
    have hsub : S_all ⊆ S1 ∪ S2 ∪ S3 ∪ S4 := by
      intro i hi
      rcases Finset.mem_sdiff.mp hi with ⟨hi_next, hi_not_act⟩
      have hi_next' := Finset.mem_filter.mp hi_next
      have hiL : i ∈ st.L_cur a := hi_next'.1
      have hdisj_next : Disjoint (E a) ((nextState E BV st x).U_cur i) := hi_next'.2.1
      have hthin : thinB x a i = false := hi_next'.2.2
      have hnot_disj : ¬ Disjoint (E a) (U_act E BV st x i) := by
        intro hd; exact hi_not_act (Finset.mem_filter.mpr ⟨hiL, hd, hthin⟩)
      rw [Finset.not_disjoint_iff] at hnot_disj
      rcases hnot_disj with ⟨v, hva, hv_act⟩
      have hv_not_next : v ∉ (nextState E BV st x).U_cur i :=
        Finset.disjoint_left.mp hdisj_next hva
      obtain ⟨b, hbH, hvb, hact_b, hconf_b⟩ :=
        exists_conflict_of_mem_U_act_sdiff_next (Finset.mem_sdiff.mpr ⟨hv_act, hv_not_next⟩)
      have hbHa : b ∈ Ha :=
        Finset.mem_filter.mpr ⟨hbH, ⟨v, Finset.mem_inter.mpr ⟨hvb, hva⟩⟩⟩
      by_cases hda : 2 ≤ c3Da E BV st a x i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hiL, hda⟩)))
      · by_cases hwa : 2 ≤ c3Wa E BV st a x b
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hiL, b, hbHa, hact_b, hwa⟩)))
        · rcases hconf_b with ⟨j, hjL, hji, hact_j⟩ | ⟨c, hcH, hcb, hbc_ne, hact_c⟩
          · have hj_not_La : j ∉ st.L_cur a := by
              intro hjLa; apply hwa
              have hpair : ({i, j} : Finset (Fin D)) ⊆
                  (st.L_cur a ∩ st.L_cur b).filter (fun k => actOn E BV st x b k) := by
                intro k hk
                simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                rcases hk with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hiL, hact_b.2.1⟩, hact_b⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hjLa, hjL⟩, hact_j⟩
              calc 2 = ({i, j} : Finset (Fin D)).card := (Finset.card_pair hji.symm).symm
                _ ≤ c3Wa E BV st a x b := Finset.card_le_card hpair
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hiL, b, hbHa, hact_b, by omega,
                j, Finset.mem_sdiff.mpr ⟨hjL, hj_not_La⟩, hact_j⟩))
          · have hc_not_Ha : c ∉ Ha := by
              intro hcHa; apply hda
              have hpair : ({b, c} : Finset (Fin m)) ⊆ Ha.filter (fun e => actOn E BV st x e i) := by
                intro e he
                simp only [Finset.mem_insert, Finset.mem_singleton] at he
                rcases he with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨hbHa, hact_b⟩
                · exact Finset.mem_filter.mpr ⟨hcHa, hact_c⟩
              calc 2 = ({b, c} : Finset (Fin m)).card := (Finset.card_pair hcb.symm).symm
                _ ≤ c3Da E BV st a x i := Finset.card_le_card hpair
            exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hiL, b, hbHa, hact_b, by omega,
                c, Finset.mem_sdiff.mpr ⟨hcH, hc_not_Ha⟩, hbc_ne, hact_c⟩)
    have hS2_le : (S2.card : ℝ) ≤ c3F2 E BV st a x := by
      have hsub2 : S2 ⊆ (Ha.filter (fun b => 2 ≤ c3Wa E BV st a x b)).biUnion
          (fun b => (st.L_cur a ∩ st.L_cur b).filter (fun i => actOn E BV st x b i)) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiL, b, hbHa, hact_b, hwa⟩
        exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hbHa, hwa⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hiL, hact_b.2.1⟩, hact_b⟩⟩
      have hcard2 : S2.card ≤ ∑ b ∈ Ha.filter (fun b => 2 ≤ c3Wa E BV st a x b), c3Wa E BV st a x b :=
        le_trans (Finset.card_le_card hsub2) Finset.card_biUnion_le
      calc (S2.card : ℝ) ≤ ∑ b ∈ Ha.filter (fun b => 2 ≤ c3Wa E BV st a x b), (c3Wa E BV st a x b : ℝ) := by
            exact_mod_cast hcard2
        _ = c3F2 E BV st a x := by
            unfold c3F2; rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun b _ => by simp [h2]
    have hS3_le : (S3.card : ℝ) ≤ c3F3 E BV st a x := by
      unfold c3F3
      have hsub3 : S3 ⊆ (((c3Ha E BV st a) ×ˢ st.L_cur a).filter (fun bi =>
          actOn E BV st x bi.1 bi.2 ∧ c3Wa E BV st a x bi.1 ≤ 1 ∧
          ∃ j ∈ st.L_cur bi.1 \ st.L_cur a, actOn E BV st x bi.1 j)).image Prod.snd := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiL, b, hbHa, hact_b, hwa1, hex⟩
        rw [Finset.mem_image]
        refine ⟨(b, i), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hbHa, hiL⟩, hact_b, hwa1, hex⟩
      have hle : S3.card ≤ (((c3Ha E BV st a) ×ˢ st.L_cur a).filter (fun bi =>
          actOn E BV st x bi.1 bi.2 ∧ c3Wa E BV st a x bi.1 ≤ 1 ∧
          ∃ j ∈ st.L_cur bi.1 \ st.L_cur a, actOn E BV st x bi.1 j)).card :=
        le_trans (Finset.card_le_card hsub3) Finset.card_image_le
      have hcast : (S3.card : ℝ) ≤ ((((c3Ha E BV st a) ×ˢ st.L_cur a).filter (fun bi =>
          actOn E BV st x bi.1 bi.2 ∧ c3Wa E BV st a x bi.1 ≤ 1 ∧
          ∃ j ∈ st.L_cur bi.1 \ st.L_cur a, actOn E BV st x bi.1 j)).card : ℝ) := by
        exact_mod_cast hle
      exact hcast
    have hS4_le : (S4.card : ℝ) ≤ c3F4 E BV st a x := by
      have hsub4 : S4 ⊆ ((Ha ×ˢ st.L_cur a).filter (fun bi =>
          actOn E BV st x bi.1 bi.2 ∧ c3Da E BV st a x bi.2 ≤ 1 ∧
          ∃ c ∈ st.H_cur \ Ha, (E bi.1 ∩ E c).Nonempty ∧ actOn E BV st x c bi.2)).image Prod.snd := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiL, b, hbHa, hact_b, hda1, hex⟩
        exact Finset.mem_image.mpr ⟨(b, i),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbHa, hiL⟩, hact_b, hda1, hex⟩, rfl⟩
      unfold c3F4
      have hle : S4.card ≤ ((Ha ×ˢ st.L_cur a).filter (fun bi =>
          actOn E BV st x bi.1 bi.2 ∧ c3Da E BV st a x bi.2 ≤ 1 ∧
          ∃ c ∈ st.H_cur \ Ha, (E bi.1 ∩ E c).Nonempty ∧ actOn E BV st x c bi.2)).card :=
        le_trans (Finset.card_le_card hsub4) Finset.card_image_le
      exact_mod_cast hle
    have hcard_union : S_all.card ≤ S1.card + S2.card + S3.card + S4.card := by
      calc S_all.card ≤ (S1 ∪ S2 ∪ S3 ∪ S4).card := Finset.card_le_card hsub
        _ ≤ (S1 ∪ S2 ∪ S3).card + S4.card := Finset.card_union_le _ _
        _ ≤ (S1 ∪ S2).card + S3.card + S4.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ S1.card + S2.card + S3.card + S4.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    have hcard_r : (S_all.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) + (S4.card : ℝ) := by
      exact_mod_cast hcard_union
    have hS1_eq : (S1.card : ℝ) = c3F1 E BV st a x := rfl
    linarith
  have h1 : prodProb pv (fun x => (((nextState E BV st x).L_cur a \ L_act E BV st x a).card : ℝ) >
      20 * (r : ℝ) ^ 2 * η ^ 2 * DtV) ≤
      prodProb pv (fun x => c3F1 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV ∨
        (c3F2 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV ∨
        ((¬ GoodA x) ∨
        ((GoodA x ∧ c3F3 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) ∨
        (GoodA x ∧ c3F4 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV))))) := by
    refine Conc.prodProb_mono hp0 hp1 fun x hx => ?_
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨h1', h2', hg, h3', h4'⟩
    have := h3' hg
    have := h4' hg
    linarith [hdet x, show (0 : ℝ) ≤ (r : ℝ) ^ 2 * η ^ 2 * DtV by positivity]
  have u1 := Conc.prodProb_or_le hp0 hp1
    (fun x => c3F1 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
    (fun x => c3F2 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV ∨
      ((¬ GoodA x) ∨
      ((GoodA x ∧ c3F3 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) ∨
      (GoodA x ∧ c3F4 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV))))
  have u2 := Conc.prodProb_or_le hp0 hp1
    (fun x => c3F2 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
    (fun x => (¬ GoodA x) ∨
      ((GoodA x ∧ c3F3 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) ∨
      (GoodA x ∧ c3F4 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)))
  have u3 := Conc.prodProb_or_le hp0 hp1
    (fun x => ¬ GoodA x)
    (fun x => (GoodA x ∧ c3F3 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) ∨
      (GoodA x ∧ c3F4 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV))
  have u4 := Conc.prodProb_or_le hp0 hp1
    (fun x => GoodA x ∧ c3F3 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
    (fun x => GoodA x ∧ c3F4 E BV st a x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
  have hb1 := c3_f1_bound ctx a ha
  have hb2 := c3_f2_bound ctx a ha
  have hbG := c3_notGoodA_bound ctx a ha
  have hb3 := c3_f3_bound ctx a
  have hb4 := c3_f4_bound ctx a
  dsimp only [pv, DtV, GoodA] at h1 u1 u2 u3 u4
  linarith

end ConfC3

end ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf2
