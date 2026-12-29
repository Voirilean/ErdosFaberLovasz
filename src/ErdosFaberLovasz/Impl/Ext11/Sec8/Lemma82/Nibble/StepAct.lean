import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepModel

/-!
# Activation-Only Expectations and Concentration for the Rödl Nibble Step

Defines the shared single-step hypothesis bundle `StepCtx`, the per-coordinate
Bernoulli probability vector `pVec`, the activation-only survival sets
(`U_act`, `H_act`, `L_act`, `availDegAct`), and proves:
* `pVec` lies in `[0, 1]` with tight upper bounds on `p_dum` and `p_ph`,
* exact expectations of `S \ U_act i`, `H_act_deg w`, `|L_act a|`, `availDegAct v i`,
* McDiarmid/Chernoff concentration tail bounds for all 6 conflict-free quantities
  (`dumAdd`, `phAdd`, `S \ U_act i`, `H_act_deg w`, `|L_act a|`, `availDegAct v i`).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepAct

open scoped BigOperators
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepModel

/-- Bundled hypotheses for a single Rödl Nibble step. -/
structure StepCtx {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}
    (E : Fin m → Finset V) (BV : Fin D → Finset V) (FV : Finset (Finset V))
    (r : ℕ) (β η D0 : ℝ) (t : ℕ) (ε_t ζ_t : ℝ)
    (st : NibbleState E BV) : Prop where
  hr : 1 ≤ r
  hη0 : 0 < η
  hη_ub : η ≤ 1 / (16000 * (r : ℝ) ^ 2)
  hD_le_n : (D : ℝ) ≤ (Fintype.card V : ℝ)
  hD_ge1 : 1 ≤ D
  hlin : IsLinearIndexed E
  hcard : ∀ a, (E a).card ≤ r
  hβ0 : 0 < β
  hβ_ub : β ≤ 1 / 40
  hD0_lo : (D : ℝ) ≤ D0
  hD0_hi : D0 ≤ 2 * (D : ℝ)
  hdeg_D0 : ∀ w : V, ((Finset.univ.filter (fun a : Fin m => w ∈ E a)).card : ℝ) ≤ D0
  hε0 : 0 ≤ ε_t
  hε_ub : ε_t ≤ 1 / 20
  hζ0 : 0 ≤ ζ_t
  hDt_ge1 : 1 ≤ (1 - η) ^ (r * t) * D0
  hinv : NibbleInv E BV FV r β η D0 t ε_t ζ_t st

section ProbVector

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

/-- Target degree scale at round `t`. -/
def Dt (r : ℕ) (η D0 : ℝ) (t : ℕ) : ℝ := (1 - η) ^ (r * t) * D0

/-- Per-pair activation probability `p = η / ((1 + ε_t) * D_t)`. -/
noncomputable def pAct (r : ℕ) (η D0 : ℝ) (t : ℕ) (ε_t : ℝ) : ℝ :=
  η / ((1 + ε_t) * Dt r η D0 t)

/-- Per-coordinate probability on `Coord V m D`. -/
noncomputable def pCoordOf (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (r : ℕ) (η p : ℝ) : Coord V m D → ℝ
  | .act a i => if a ∈ st.H_cur ∧ i ∈ st.L_cur a then p else 0
  | .thin a i => if a ∈ st.H_cur ∧ i ∈ st.L_cur a then 1 - (1 - η) ^ (r - (E a).card) else 0
  | .dum v i =>
      if v ∉ st.U_cur i then 1 - (1 - η) / (1 - p) ^ (availDeg E st.H_cur st.L_cur v i) else 0
  | .ph a =>
      if a ∈ st.H_cur then 1 - (1 - η) / (1 - p) ^ (st.L_cur a).card else 0

/-- Per-coordinate probability vector indexed by `Fin (Fintype.card (Coord V m D))`. -/
noncomputable def pVec (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (r : ℕ) (η p : ℝ) :
    Fin (Fintype.card (Coord V m D)) → ℝ :=
  fun k => pCoordOf E BV st r η p ((coordEquivFin V m D).symm k)

lemma pVec_apply (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (r : ℕ) (η p : ℝ) (c : Coord V m D) :
    pVec E BV st r η p (coordEquivFin V m D c) = pCoordOf E BV st r η p c := by
  simp [pVec]

lemma η_le_inv_16000 {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) :
    η ≤ 1 / 16000 := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have h1 : 1 / (16000 * (r : ℝ) ^ 2) ≤ 1 / 16000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact le_trans ctx.hη_ub h1

lemma pAct_pos {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) :
    0 < pAct r η D0 t ε_t := by
  unfold pAct Dt
  have hden : 0 < (1 + ε_t) * ((1 - η) ^ (r * t) * D0) := by
    have h1 : 0 < 1 + ε_t := by linarith [ctx.hε0]
    have h2 : 0 < (1 - η) ^ (r * t) * D0 := by linarith [ctx.hDt_ge1]
    exact mul_pos h1 h2
  exact div_pos ctx.hη0 hden

lemma pAct_le_η {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) :
    pAct r η D0 t ε_t ≤ η := by
  unfold pAct Dt
  have hden : 1 ≤ (1 + ε_t) * ((1 - η) ^ (r * t) * D0) := by
    have h1 : 1 ≤ 1 + ε_t := by linarith [ctx.hε0]
    nlinarith [ctx.hDt_ge1]
  exact div_le_self ctx.hη0.le hden

lemma pAct_lt_one {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) :
    pAct r η D0 t ε_t < 1 :=
  lt_of_le_of_lt (pAct_le_η ctx) (lt_of_le_of_lt (η_le_inv_16000 ctx) (by norm_num))

lemma availDeg_mul_pAct_le {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (i : Fin D) (v : V) (hv : v ∉ st.U_cur i) :
    (availDeg E st.H_cur st.L_cur v i : ℝ) * pAct r η D0 t ε_t ≤ η := by
  have hub := ctx.hinv.deg_ub i v hv
  have hden_pos : 0 < (1 + ε_t) * Dt r η D0 t := by
    have h1 : 0 < 1 + ε_t := by linarith [ctx.hε0]
    have h2 : 0 < Dt r η D0 t := by unfold Dt; linarith [ctx.hDt_ge1]
    exact mul_pos h1 h2
  unfold pAct
  rw [mul_div_assoc', div_le_iff₀ hden_pos]
  calc (availDeg E st.H_cur st.L_cur v i : ℝ) * η
      ≤ (1 + ε_t) * Dt r η D0 t * η := by
        unfold Dt; exact mul_le_mul_of_nonneg_right hub ctx.hη0.le
    _ = η * ((1 + ε_t) * Dt r η D0 t) := by ring

lemma listCard_mul_pAct_le {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (a : Fin m) (ha : a ∈ st.H_cur) :
    ((st.L_cur a).card : ℝ) * pAct r η D0 t ε_t ≤ η := by
  have hub := ctx.hinv.list_ub a ha
  have hden_pos : 0 < (1 + ε_t) * Dt r η D0 t := by
    have h1 : 0 < 1 + ε_t := by linarith [ctx.hε0]
    have h2 : 0 < Dt r η D0 t := by unfold Dt; linarith [ctx.hDt_ge1]
    exact mul_pos h1 h2
  unfold pAct
  rw [mul_div_assoc', div_le_iff₀ hden_pos]
  calc ((st.L_cur a).card : ℝ) * η
      ≤ (1 + ε_t) * Dt r η D0 t * η := by
        unfold Dt; exact mul_le_mul_of_nonneg_right hub ctx.hη0.le
    _ = η * ((1 + ε_t) * Dt r η D0 t) := by ring

lemma pCoordOf_nonneg {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) (c : Coord V m D) :
    0 ≤ pCoordOf E BV st r η (pAct r η D0 t ε_t) c := by
  have hη1 : η ≤ 1 / 2 := le_trans (η_le_inv_16000 ctx) (by norm_num)
  have hp0 := (pAct_pos ctx).le
  have hp1 := pAct_lt_one ctx
  cases c with
  | act a i =>
    dsimp only [pCoordOf]
    split_ifs
    · exact hp0
    · exact le_refl 0
  | thin a i =>
    dsimp only [pCoordOf]
    split_ifs
    · have hpow : (1 - η) ^ (r - (E a).card) ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith [ctx.hη0])
      linarith
    · exact le_refl 0
  | dum v i =>
    dsimp only [pCoordOf]
    split_ifs with hv
    · exact le_refl 0
    · exact (deficit_prob_props ctx.hη0 hη1 hp0 hp1 (availDeg_mul_pAct_le ctx i v hv)).1
  | ph a =>
    dsimp only [pCoordOf]
    split_ifs with ha
    · exact (deficit_prob_props ctx.hη0 hη1 hp0 hp1 (listCard_mul_pAct_le ctx a ha)).1
    · exact le_refl 0

lemma pCoordOf_le_one {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) (c : Coord V m D) :
    pCoordOf E BV st r η (pAct r η D0 t ε_t) c ≤ 1 := by
  have hη1 : η ≤ 1 / 2 := le_trans (η_le_inv_16000 ctx) (by norm_num)
  have hp0 := (pAct_pos ctx).le
  have hp1 := pAct_lt_one ctx
  cases c with
  | act a i =>
    dsimp only [pCoordOf]
    split_ifs
    · exact hp1.le
    · norm_num
  | thin a i =>
    dsimp only [pCoordOf]
    split_ifs
    · have hpow : 0 ≤ (1 - η) ^ (r - (E a).card) := pow_nonneg (by linarith) _
      linarith
    · norm_num
  | dum v i =>
    dsimp only [pCoordOf]
    split_ifs with hv
    · norm_num
    · exact (deficit_prob_props ctx.hη0 hη1 hp0 hp1 (availDeg_mul_pAct_le ctx i v hv)).2.1
  | ph a =>
    dsimp only [pCoordOf]
    split_ifs with ha
    · exact (deficit_prob_props ctx.hη0 hη1 hp0 hp1 (listCard_mul_pAct_le ctx a ha)).2.1
    · norm_num

lemma pVec_nonneg {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) (k : Fin (Fintype.card (Coord V m D))) :
    0 ≤ pVec E BV st r η (pAct r η D0 t ε_t) k :=
  pCoordOf_nonneg ctx _

lemma pVec_le_one {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) (k : Fin (Fintype.card (Coord V m D))) :
    pVec E BV st r η (pAct r η D0 t ε_t) k ≤ 1 :=
  pCoordOf_le_one ctx _

/-- Tight upper bound on `p_dum v i` for `v ∉ st.U_cur i`. -/
lemma pDum_le {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (i : Fin D) (v : V) (hv : v ∉ st.U_cur i) :
    pCoordOf E BV st r η (pAct r η D0 t ε_t) (.dum v i) ≤
      (11 / 10 : ℝ) * ((3 * β + 2 * ε_t) * η + η ^ 2) := by
  simp only [pCoordOf, if_pos hv]
  have hη11 : η ≤ 1 / 11 := le_trans (η_le_inv_16000 ctx) (by norm_num)
  have htight := deficit_prob_le_tight ctx.hη0 hη11 (pAct_pos ctx).le (pAct_lt_one ctx)
    (availDeg_mul_pAct_le ctx i v hv)
  have hlb := ctx.hinv.deg_lb i v hv
  have hDt_pos : 0 < Dt r η D0 t := by unfold Dt; linarith [ctx.hDt_ge1]
  have h1ε_ge1 : 1 ≤ 1 + ε_t := by linarith [ctx.hε0]
  have hdp_ge : (1 - 3 * β - 2 * ε_t) * η ≤
      (availDeg E st.H_cur st.L_cur v i : ℝ) * pAct r η D0 t ε_t := by
    unfold pAct
    rw [mul_div_assoc', le_div_iff₀ (mul_pos (by linarith) hDt_pos)]
    have hmul : (1 - 3 * β - ε_t) * Dt r η D0 t * η ≤
        (availDeg E st.H_cur st.L_cur v i : ℝ) * η :=
      mul_le_mul_of_nonneg_right hlb ctx.hη0.le
    have hquad : (1 - 3 * β - 2 * ε_t) * (1 + ε_t) ≤ 1 - 3 * β - ε_t := by
      have : (1 - 3 * β - 2 * ε_t) * (1 + ε_t) =
          (1 - 3 * β - ε_t) - 3 * β * ε_t - 2 * ε_t ^ 2 := by ring
      nlinarith [sq_nonneg ε_t, mul_nonneg ctx.hβ0.le ctx.hε0]
    have h2 : (1 - 3 * β - 2 * ε_t) * η * ((1 + ε_t) * Dt r η D0 t) ≤
        (1 - 3 * β - ε_t) * Dt r η D0 t * η := by
      calc (1 - 3 * β - 2 * ε_t) * η * ((1 + ε_t) * Dt r η D0 t)
          = ((1 - 3 * β - 2 * ε_t) * (1 + ε_t)) * (Dt r η D0 t * η) := by ring
        _ ≤ (1 - 3 * β - ε_t) * (Dt r η D0 t * η) :=
            mul_le_mul_of_nonneg_right hquad (mul_nonneg hDt_pos.le ctx.hη0.le)
        _ = (1 - 3 * β - ε_t) * Dt r η D0 t * η := by ring
    exact le_trans h2 hmul
  linarith

/-- Tight upper bound on `p_ph a` for `a ∈ st.H_cur`. -/
lemma pPh_le {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (a : Fin m) (ha : a ∈ st.H_cur) :
    pCoordOf E BV st r η (pAct r η D0 t ε_t) (.ph a) ≤
      (11 / 10 : ℝ) * ((2 * β + 2 * ε_t) * η + η ^ 2) := by
  simp only [pCoordOf, if_pos ha]
  have hη11 : η ≤ 1 / 11 := le_trans (η_le_inv_16000 ctx) (by norm_num)
  have htight := deficit_prob_le_tight ctx.hη0 hη11 (pAct_pos ctx).le (pAct_lt_one ctx)
    (listCard_mul_pAct_le ctx a ha)
  have hlb := ctx.hinv.list_lb a ha
  have hDt_pos : 0 < Dt r η D0 t := by unfold Dt; linarith [ctx.hDt_ge1]
  have hdp_ge : (1 - 2 * β - 2 * ε_t) * η ≤
      ((st.L_cur a).card : ℝ) * pAct r η D0 t ε_t := by
    unfold pAct
    rw [mul_div_assoc', le_div_iff₀ (mul_pos (by linarith [ctx.hε0]) hDt_pos)]
    have hmul : (1 - 2 * β - ε_t) * Dt r η D0 t * η ≤ ((st.L_cur a).card : ℝ) * η :=
      mul_le_mul_of_nonneg_right hlb ctx.hη0.le
    have hquad : (1 - 2 * β - 2 * ε_t) * (1 + ε_t) ≤ 1 - 2 * β - ε_t := by
      have : (1 - 2 * β - 2 * ε_t) * (1 + ε_t) =
          (1 - 2 * β - ε_t) - 2 * β * ε_t - 2 * ε_t ^ 2 := by ring
      nlinarith [sq_nonneg ε_t, mul_nonneg ctx.hβ0.le ctx.hε0]
    have h2 : (1 - 2 * β - 2 * ε_t) * η * ((1 + ε_t) * Dt r η D0 t) ≤
        (1 - 2 * β - ε_t) * Dt r η D0 t * η := by
      calc (1 - 2 * β - 2 * ε_t) * η * ((1 + ε_t) * Dt r η D0 t)
          = ((1 - 2 * β - 2 * ε_t) * (1 + ε_t)) * (Dt r η D0 t * η) := by ring
        _ ≤ (1 - 2 * β - ε_t) * (Dt r η D0 t * η) :=
            mul_le_mul_of_nonneg_right hquad (mul_nonneg hDt_pos.le ctx.hη0.le)
        _ = (1 - 2 * β - ε_t) * Dt r η D0 t * η := by ring
    exact le_trans h2 hmul
  linarith

/-- Cylinder probability lemma lifted directly to `Coord V m D`. -/
lemma prodProb_cylinder_coord (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (r : ℕ) (η p : ℝ)
    (A B : Finset (Coord V m D)) (hAB : Disjoint A B) :
    prodProb (pVec E BV st r η p)
      (fun x => (∀ c ∈ A, x (coordEquivFin V m D c) = true) ∧
                (∀ c ∈ B, x (coordEquivFin V m D c) = false)) =
      (∏ c ∈ A, pCoordOf E BV st r η p c) * (∏ c ∈ B, (1 - pCoordOf E BV st r η p c)) := by
  let e := coordEquivFin V m D
  have hdisj : Disjoint (A.image e) (B.image e) := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    rcases Finset.mem_image.mp hkA with ⟨c1, hc1, rfl⟩
    rcases Finset.mem_image.mp hkB with ⟨c2, hc2, heq⟩
    have : c2 = c1 := e.injective heq
    subst this
    exact Finset.disjoint_left.mp hAB hc1 hc2
  have hprob_eq :
      prodProb (pVec E BV st r η p)
        (fun x => (∀ c ∈ A, x (e c) = true) ∧ (∀ c ∈ B, x (e c) = false)) =
      prodProb (pVec E BV st r η p)
        (fun x => (∀ k ∈ A.image e, x k = true) ∧ (∀ k ∈ B.image e, x k = false)) := by
    unfold prodProb
    congr 1
    ext x
    simp
  rw [hprob_eq, prodProb_cylinder (pVec E BV st r η p) (A.image e) (B.image e) hdisj]
  rw [Finset.prod_image (fun c1 _ c2 _ h => e.injective h),
      Finset.prod_image (fun c1 _ c2 _ h => e.injective h)]
  congr 1
  · refine Finset.prod_congr rfl fun c _ => pVec_apply E BV st r η p c
  · refine Finset.prod_congr rfl fun c _ => by rw [pVec_apply]

/-- Pointwise equivalence for `prodProb` (avoids `DecidablePred` motive issues in `rw`). -/
lemma prodProb_congr {N : ℕ} (p : Fin N → ℝ) {P Q : (Fin N → Bool) → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x ↔ Q x) :
    prodProb p P = prodProb p Q := by
  unfold prodProb
  congr 1
  ext x
  simp [h]

/-- Two-sided McDiarmid tail bound lifted directly to `Coord V m D`. -/
lemma prodProb_two_sided_coord {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (f : (Fin (Fintype.card (Coord V m D)) → Bool) → ℝ)
    (c : Coord V m D → ℝ) (C : ℝ) (hC : ∀ k, c k ≤ C) (hC0 : 0 ≤ C)
    (hlip : ∀ x (k : Coord V m D),
      |f (Function.update x (coordEquivFin V m D k) true) -
       f (Function.update x (coordEquivFin V m D k) false)| ≤ c k)
    (dev : ℝ) (hdev : 0 < dev) :
    let pv := pVec E BV st r η (pAct r η D0 t ε_t)
    let Vvar := ∑ k : Coord V m D, pCoordOf E BV st r η (pAct r η D0 t ε_t) k * (c k) ^ 2
    prodProb pv (fun x => |f x - prodExp pv f| > dev) ≤
      2 * Real.exp (-dev ^ 2 / (4 * Vvar + 2 * C * dev)) := by
  intro pv Vvar
  let e := coordEquivFin V m D
  have hVeq : ∑ k : Fin (Fintype.card (Coord V m D)), pv k * (c (e.symm k)) ^ 2 = Vvar := by
    dsimp only [Vvar, pv, pVec]
    exact Equiv.sum_comp e.symm (fun k => pCoordOf E BV st r η (pAct r η D0 t ε_t) k * (c k) ^ 2)
  have h := prodProb_two_sided pv (pVec_nonneg ctx) (pVec_le_one ctx) f
    (fun k => c (e.symm k)) C (fun k => hC (e.symm k)) hC0
    (fun x k => by simpa [e] using hlip x (e.symm k)) dev hdev
  simpa only [hVeq] using h

end ProbVector

section ActivationOnly

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}
variable (E : Fin m → Finset V) (BV : Fin D → Finset V) (st : NibbleState E BV)

/-- Activation-only vertex cover `U_act x i ⊇ (nextState x).U_cur i`. -/
noncomputable def U_act (x : Fin (Fintype.card (Coord V m D)) → Bool) (i : Fin D) : Finset V :=
  st.U_cur i ∪
    (Finset.univ \ st.U_cur i).filter
      (fun v => dumB x v i = true ∨ ∃ a ∈ st.H_cur, v ∈ E a ∧ actOn E BV st x a i)

/-- Activation-only surviving edges `H_act x ⊆ (nextState x).H_cur`. -/
noncomputable def H_act (x : Fin (Fintype.card (Coord V m D)) → Bool) : Finset (Fin m) :=
  st.H_cur.filter (fun a => phB x a = false ∧ ∀ i ∈ st.L_cur a, ¬ actOn E BV st x a i)

/-- Activation-only surviving colour list `L_act x a ⊆ (nextState x).L_cur a`. -/
noncomputable def L_act (x : Fin (Fintype.card (Coord V m D)) → Bool) (a : Fin m) : Finset (Fin D) :=
  (st.L_cur a).filter (fun i => Disjoint (E a) (U_act E BV st x i) ∧ thinB x a i = false)

/-- Activation-only surviving available edges at `(v, i)` ignoring whether `v` itself is covered. -/
noncomputable def availSetActNoV (x : Fin (Fintype.card (Coord V m D)) → Bool)
    (v : V) (i : Fin D) : Finset (Fin m) :=
  (st.H_cur.filter (fun a => v ∈ E a ∧ i ∈ st.L_cur a)).filter
    (fun a => a ∈ H_act E BV st x ∧ Disjoint (E a \ {v}) (U_act E BV st x i) ∧ thinB x a i = false)

lemma U_next_subset_U_act (x : Fin (Fintype.card (Coord V m D)) → Bool) (i : Fin D) :
    (nextState E BV st x).U_cur i ⊆ U_act E BV st x i := by
  intro v hv
  rcases Finset.mem_union.mp hv with hvOld | hvNew
  · exact Finset.mem_union_left _ hvOld
  · by_cases hvU : v ∈ st.U_cur i
    · exact Finset.mem_union_left _ hvU
    · apply Finset.mem_union_right
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvU⟩, ?_⟩
      rcases Finset.mem_union.mp hvNew with hvM | hvD
      · rcases Finset.mem_biUnion.mp hvM with ⟨a, ha, hva⟩
        have ha' := Finset.mem_filter.mp ha
        exact Or.inr ⟨a, ha'.1, hva, ha'.2.1⟩
      · exact Or.inl (Finset.mem_filter.mp hvD).2

lemma H_act_subset_H_next (x : Fin (Fintype.card (Coord V m D)) → Bool) :
    H_act E BV st x ⊆ (nextState E BV st x).H_cur := by
  intro a ha
  have ha' := Finset.mem_filter.mp ha
  rw [nextState, Finset.mem_filter]
  refine ⟨ha'.1, ha'.2.1, fun i hkeep => ?_⟩
  exact ha'.2.2 i hkeep.1.2.1 hkeep.1

lemma L_act_subset_L_next (x : Fin (Fintype.card (Coord V m D)) → Bool) (a : Fin m) :
    L_act E BV st x a ⊆ (nextState E BV st x).L_cur a := by
  intro i hi
  have hi' := Finset.mem_filter.mp hi
  rw [nextState, Finset.mem_filter]
  exact ⟨hi'.1, hi'.2.1.mono_right (U_next_subset_U_act E BV st x i), hi'.2.2⟩

lemma availSetActNoV_subset_next (x : Fin (Fintype.card (Coord V m D)) → Bool)
    (v : V) (i : Fin D) (hv : v ∉ (nextState E BV st x).U_cur i) :
    availSetActNoV E BV st x v i ⊆
      (nextState E BV st x).H_cur.filter (fun a => v ∈ E a ∧ i ∈ (nextState E BV st x).L_cur a) := by
  intro a ha
  have ha' := Finset.mem_filter.mp ha
  have ha0 := Finset.mem_filter.mp ha'.1
  rw [Finset.mem_filter]
  refine ⟨H_act_subset_H_next E BV st x ha'.2.1, ha0.2.1, ?_⟩
  rw [nextState, Finset.mem_filter]
  refine ⟨ha0.2.2, ?_, ha'.2.2.2⟩
  rw [Finset.disjoint_left]
  intro u hua huU
  by_cases huv : u = v
  · subst huv; exact hv huU
  · exact Finset.disjoint_left.mp (ha'.2.2.1.mono_right (U_next_subset_U_act E BV st x i))
      (Finset.mem_sdiff.mpr ⟨hua, by simp [huv]⟩) huU

end ActivationOnly

section Expectations

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

/-- Exact probability that `v ∉ U_act x i` (for `v ∉ st.U_cur i`) is `1 - η`. -/
lemma prodProb_not_mem_U_act {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (i : Fin D) (v : V) (hv : v ∉ st.U_cur i) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t)) (fun x => v ∉ U_act E BV st x i) = 1 - η := by
  let Evi := st.H_cur.filter (fun a => v ∈ E a ∧ i ∈ st.L_cur a)
  let B : Finset (Coord V m D) := insert (.dum v i) (Evi.image (fun a => Coord.act a i))
  have hnotmem : Coord.dum v i ∉ Evi.image (fun a => Coord.act a i) := by
    simp
  have heq_pred : (fun x : Fin (Fintype.card (Coord V m D)) → Bool => v ∉ U_act E BV st x i) =
      fun x => (∀ c ∈ (∅ : Finset (Coord V m D)), x (coordEquivFin V m D c) = true) ∧
               (∀ c ∈ B, x (coordEquivFin V m D c) = false) := by
    ext x
    simp only [Finset.not_mem_empty, false_implies, implies_true, true_and, U_act,
      Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      hv, false_or, not_and, not_or, not_exists, B, Finset.mem_insert, Finset.mem_image,
      forall_eq_or_imp, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro h
      have h1 := h not_false
      refine ⟨?_, ?_⟩
      · cases hd : dumB x v i
        · exact hd
        · exact absurd hd h1.1
      · intro a ha
        have ha' := Finset.mem_filter.mp ha
        cases hb : actB x a i
        · exact hb
        · exfalso
          exact h1.2 a ha'.1 ha'.2.1 ⟨ha'.1, ha'.2.2, hb⟩
    · rintro ⟨hd, ha⟩ _
      refine ⟨by rw [dumB]; simp [hd], ?_⟩
      intro a haH hva hact
      have hmem : a ∈ Evi := Finset.mem_filter.mpr ⟨haH, hva, hact.2.1⟩
      have hfalse := ha a hmem
      have htrue := hact.2.2
      unfold actB at htrue
      rw [hfalse] at htrue
      exact Bool.noConfusion htrue
  rw [prodProb_congr _ (fun x => iff_of_eq (congrFun heq_pred x)),
      prodProb_cylinder_coord E BV st r η (pAct r η D0 t ε_t) ∅ B
        (Finset.disjoint_empty_left _)]
  rw [Finset.prod_empty, one_mul, Finset.prod_insert hnotmem,
      Finset.prod_image (fun a1 _ a2 _ h => by injection h)]
  have hprod_act :
      ∏ a ∈ Evi, (1 - pCoordOf E BV st r η (pAct r η D0 t ε_t) (.act a i)) =
        (1 - pAct r η D0 t ε_t) ^ (availDeg E st.H_cur st.L_cur v i) := by
    have hcongr : ∏ a ∈ Evi, (1 - pCoordOf E BV st r η (pAct r η D0 t ε_t) (.act a i)) =
        ∏ _a ∈ Evi, (1 - pAct r η D0 t ε_t) := by
      refine Finset.prod_congr rfl fun a ha => ?_
      have ha' := Finset.mem_filter.mp ha
      simp [pCoordOf, ha'.1, ha'.2.2]
    rw [hcongr, Finset.prod_const]
    rfl
  rw [hprod_act]
  simp only [pCoordOf, if_pos hv]
  exact (deficit_prob_props ctx.hη0 (le_trans (η_le_inv_16000 ctx) (by norm_num))
    (pAct_pos ctx).le (pAct_lt_one ctx) (availDeg_mul_pAct_le ctx i v hv)).2.2.1

/-- Exact expectation of `|(S \ U_act x i)|` equals `(1 - η) * |(S \ st.U_cur i)|`. -/
lemma prodExp_S_sdiff_U_act {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (i : Fin D) (S : Finset V) :
    prodExp (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => ((S \ U_act E BV st x i).card : ℝ)) =
      (1 - η) * ((S \ st.U_cur i).card : ℝ) := by
  have hcard : ∀ x, ((S \ U_act E BV st x i).card : ℝ) =
      ∑ v ∈ S \ st.U_cur i, (if v ∉ U_act E BV st x i then (1 : ℝ) else 0) := by
    intro x
    have hfilt : S \ U_act E BV st x i = (S \ st.U_cur i).filter (fun v => v ∉ U_act E BV st x i) := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · intro ⟨hvS, hvU⟩
        exact ⟨⟨hvS, fun h => hvU (Finset.mem_union_left _ h)⟩, hvU⟩
      · intro ⟨⟨hvS, _⟩, hvU⟩
        exact ⟨hvS, hvU⟩
    rw [Finset.sum_boole, ← hfilt]
  simp_rw [hcard]
  rw [prodExp_sum]
  calc ∑ v ∈ S \ st.U_cur i,
          prodExp (pVec E BV st r η (pAct r η D0 t ε_t))
            (fun x => if v ∉ U_act E BV st x i then (1 : ℝ) else 0)
      = ∑ v ∈ S \ st.U_cur i, (1 - η) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [← prodProb_eq_prodExp_ite]
          exact prodProb_not_mem_U_act ctx i v (Finset.mem_sdiff.mp hv).2
    _ = (1 - η) * ((S \ st.U_cur i).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Exact probability that `a ∈ H_act x` (for `a ∈ st.H_cur`) is `1 - η`. -/
lemma prodProb_mem_H_act {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (a : Fin m) (ha : a ∈ st.H_cur) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t)) (fun x => a ∈ H_act E BV st x) = 1 - η := by
  let B : Finset (Coord V m D) :=
    insert (Coord.ph (V := V) a) ((st.L_cur a).image (fun i => (Coord.act a i : Coord V m D)))
  have hnotmem : (Coord.ph (V := V) a) ∉
      (st.L_cur a).image (fun i => (Coord.act a i : Coord V m D)) := by simp
  have heq_pred : (fun x : Fin (Fintype.card (Coord V m D)) → Bool => a ∈ H_act E BV st x) =
      fun x => (∀ c ∈ (∅ : Finset (Coord V m D)), x (coordEquivFin V m D c) = true) ∧
               (∀ c ∈ B, x (coordEquivFin V m D c) = false) := by
    ext x
    simp only [Finset.not_mem_empty, false_implies, implies_true, true_and, H_act,
      Finset.mem_filter, ha, true_and, B, Finset.mem_insert, Finset.mem_image,
      forall_eq_or_imp, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · rintro ⟨hph, hact⟩
      refine ⟨hph, fun i hi => ?_⟩
      cases hb : actB x a i
      · exact hb
      · exact absurd ⟨ha, hi, hb⟩ (hact i hi)
    · rintro ⟨hph, hact⟩
      refine ⟨hph, fun i hi h => ?_⟩
      have hf := hact i hi
      have ht := h.2.2
      unfold actB at ht
      rw [hf] at ht
      exact Bool.noConfusion ht
  rw [prodProb_congr _ (fun x => iff_of_eq (congrFun heq_pred x)),
      prodProb_cylinder_coord E BV st r η (pAct r η D0 t ε_t) ∅ B
        (Finset.disjoint_empty_left _)]
  rw [Finset.prod_empty, one_mul, Finset.prod_insert hnotmem,
      Finset.prod_image (fun i1 _ i2 _ h => by injection h)]
  have hprod_act :
      ∏ i ∈ st.L_cur a, (1 - pCoordOf E BV st r η (pAct r η D0 t ε_t) (.act a i)) =
        (1 - pAct r η D0 t ε_t) ^ (st.L_cur a).card := by
    have hcongr : ∏ i ∈ st.L_cur a, (1 - pCoordOf E BV st r η (pAct r η D0 t ε_t) (.act a i)) =
        ∏ _i ∈ st.L_cur a, (1 - pAct r η D0 t ε_t) :=
      Finset.prod_congr rfl fun i hi => by simp [pCoordOf, ha, hi]
    rw [hcongr, Finset.prod_const]
  rw [hprod_act]
  simp only [pCoordOf, if_pos ha]
  exact (deficit_prob_props ctx.hη0 (le_trans (η_le_inv_16000 ctx) (by norm_num))
    (pAct_pos ctx).le (pAct_lt_one ctx) (listCard_mul_pAct_le ctx a ha)).2.2.1

/-- Exact expectation of `|(H_act x).filter (w ∈ E ·)|` equals `(1 - η) * deg_{H_cur}(w)`. -/
lemma prodExp_H_act_deg {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) (w : V) :
    prodExp (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => (((H_act E BV st x).filter (fun a => w ∈ E a)).card : ℝ)) =
      (1 - η) * ((st.H_cur.filter (fun a => w ∈ E a)).card : ℝ) := by
  have hcard : ∀ x, (((H_act E BV st x).filter (fun a => w ∈ E a)).card : ℝ) =
      ∑ a ∈ st.H_cur.filter (fun a => w ∈ E a), (if a ∈ H_act E BV st x then (1 : ℝ) else 0) := by
    intro x
    have hfilt : (H_act E BV st x).filter (fun a => w ∈ E a) =
        (st.H_cur.filter (fun a => w ∈ E a)).filter (fun a => a ∈ H_act E BV st x) := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨ha1, haw⟩
        exact ⟨⟨(Finset.mem_filter.mp ha1).1, haw⟩, ha1⟩
      · intro ⟨⟨_, haw⟩, ha1⟩
        exact ⟨ha1, haw⟩
    rw [Finset.sum_boole, ← hfilt]
  simp_rw [hcard]
  rw [prodExp_sum]
  calc ∑ a ∈ st.H_cur.filter (fun a => w ∈ E a),
          prodExp (pVec E BV st r η (pAct r η D0 t ε_t))
            (fun x => if a ∈ H_act E BV st x then (1 : ℝ) else 0)
      = ∑ _a ∈ st.H_cur.filter (fun a => w ∈ E a), (1 - η) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [← prodProb_eq_prodExp_ite]
          exact prodProb_mem_H_act ctx a (Finset.mem_filter.mp ha).1
    _ = (1 - η) * ((st.H_cur.filter (fun a => w ∈ E a)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Linearity identity: for `a ∈ st.H_cur` and `i ∈ st.L_cur a`,
`∑_{u ∈ E a} availDeg(u, i) = |{b ∈ st.H_cur : (E b ∩ E a).Nonempty ∧ i ∈ L_cur b}| + (|E a| - 1)`. -/
lemma sum_availDeg_edge {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {st : NibbleState E BV} (hlin : IsLinearIndexed E)
    (a : Fin m) (ha : a ∈ st.H_cur) (i : Fin D) (hi : i ∈ st.L_cur a) :
    ∑ u ∈ E a, availDeg E st.H_cur st.L_cur u i =
      (st.H_cur.filter (fun b => (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur b)).card + ((E a).card - 1) := by
  let S_ne := st.H_cur.filter (fun b => b ≠ a ∧ (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur b)
  let F : V → Finset (Fin m) := fun u =>
    st.H_cur.filter (fun b => b ≠ a ∧ u ∈ E b ∧ i ∈ st.L_cur b)
  have hpart_u : ∀ u ∈ E a, availDeg E st.H_cur st.L_cur u i = (F u).card + 1 := by
    intro u hu
    unfold availDeg
    have hsplit : st.H_cur.filter (fun b => u ∈ E b ∧ i ∈ st.L_cur b) = insert a (F u) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_insert, F]
      constructor
      · intro ⟨hbH, hub, hib⟩
        by_cases hba : b = a
        · exact Or.inl hba
        · exact Or.inr ⟨hbH, hba, hub, hib⟩
      · rintro (rfl | ⟨hbH, _, hub, hib⟩)
        · exact ⟨ha, hu, hi⟩
        · exact ⟨hbH, hub, hib⟩
    have hnot : a ∉ F u := by simp [F]
    rw [hsplit, Finset.card_insert_of_not_mem hnot]
  have hdisjF : ((E a : Set V)).PairwiseDisjoint F := by
    intro u1 hu1 u2 hu2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    have h1 := Finset.mem_filter.mp hb1
    have h2 := Finset.mem_filter.mp hb2
    have hba := hlin.2 u1 u2 hne b a h1.2.2.1 h2.2.2.1 hu1 hu2
    exact h1.2.1 hba
  have hbi : (E a).biUnion F = S_ne := by
    ext b
    simp only [Finset.mem_biUnion, Finset.mem_filter, F, S_ne]
    constructor
    · rintro ⟨u, hua, hbH, hba, hub, hib⟩
      exact ⟨hbH, hba, ⟨u, Finset.mem_inter.mpr ⟨hub, hua⟩⟩, hib⟩
    · rintro ⟨hbH, hba, ⟨u, hu⟩, hib⟩
      exact ⟨u, (Finset.mem_inter.mp hu).2, hbH, hba, (Finset.mem_inter.mp hu).1, hib⟩
  have hsum_F : ∑ u ∈ E a, (F u).card = S_ne.card := by
    rw [← Finset.card_biUnion hdisjF, hbi]
  have hS_full : st.H_cur.filter (fun b => (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur b) = insert a S_ne := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_insert, S_ne]
    constructor
    · intro ⟨hbH, hne, hib⟩
      by_cases hba : b = a
      · exact Or.inl hba
      · exact Or.inr ⟨hbH, hba, hne, hib⟩
    · rintro (hba | ⟨hbH, _, hne, hib⟩)
      · rw [hba]; exact ⟨ha, by simpa using hlin.1 a, hi⟩
      · exact ⟨hbH, hne, hib⟩
  have ha_not_Sne : a ∉ S_ne := by simp [S_ne]
  have hcard_a : 1 ≤ (E a).card := Finset.Nonempty.card_pos (hlin.1 a)
  calc ∑ u ∈ E a, availDeg E st.H_cur st.L_cur u i
      = ∑ u ∈ E a, ((F u).card + 1) := Finset.sum_congr rfl hpart_u
    _ = (∑ u ∈ E a, (F u).card) + (E a).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ = S_ne.card + (E a).card := by rw [hsum_F]
    _ = (S_ne.card + 1) + ((E a).card - 1) := by omega
    _ = (st.H_cur.filter (fun b => (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur b)).card + ((E a).card - 1) := by
        rw [hS_full, Finset.card_insert_of_not_mem ha_not_Sne]

/-- Exact probability that `i ∈ L_act x a` (for `a ∈ st.H_cur`, `i ∈ st.L_cur a`) is
`(1 - η)^r / (1 - p)^(|E a| - 1)`. -/
lemma prodProb_mem_L_act {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (a : Fin m) (ha : a ∈ st.H_cur) (i : Fin D) (hi : i ∈ st.L_cur a) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t)) (fun x => i ∈ L_act E BV st x a) =
      (1 - η) ^ r / (1 - pAct r η D0 t ε_t) ^ ((E a).card - 1) := by
  let p := pAct r η D0 t ε_t
  let B_act := st.H_cur.filter (fun b => (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur b)
  let B_coord : Finset (Coord V m D) :=
    insert (.thin a i) ((E a).image (fun u => Coord.dum u i) ∪ B_act.image (fun b => Coord.act b i))
  have hdisj_Ea : Disjoint (E a) (st.U_cur i) := st.hListDisj a ha i hi
  have heq_pred : (fun x : Fin (Fintype.card (Coord V m D)) → Bool => i ∈ L_act E BV st x a) =
      fun x => (∀ c ∈ (∅ : Finset (Coord V m D)), x (coordEquivFin V m D c) = true) ∧
               (∀ c ∈ B_coord, x (coordEquivFin V m D c) = false) := by
    ext x
    simp only [Finset.not_mem_empty, false_implies, implies_true, true_and, L_act,
      Finset.mem_filter, hi, true_and, B_coord, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, forall_eq_or_imp]
    constructor
    · rintro ⟨hdisj, hthin⟩
      refine ⟨hthin, fun c hc => ?_⟩
      rcases hc with ⟨u, hua, rfl⟩ | ⟨b, hb, rfl⟩
      · have hu_notU : u ∉ U_act E BV st x i := Finset.disjoint_left.mp hdisj hua
        have hu_notCur : u ∉ st.U_cur i := Finset.disjoint_left.mp hdisj_Ea hua
        cases hd : dumB x u i
        · exact hd
        · exfalso
          exact hu_notU (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notCur⟩, Or.inl hd⟩))
      · have hb' := Finset.mem_filter.mp hb
        rcases hb'.2.1 with ⟨u, hu⟩
        have hub := (Finset.mem_inter.mp hu).1
        have hua := (Finset.mem_inter.mp hu).2
        have hu_notU : u ∉ U_act E BV st x i := Finset.disjoint_left.mp hdisj hua
        have hu_notCur : u ∉ st.U_cur i := Finset.disjoint_left.mp hdisj_Ea hua
        cases hact : actB x b i
        · exact hact
        · exfalso
          exact hu_notU (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notCur⟩,
              Or.inr ⟨b, hb'.1, hub, ⟨hb'.1, hb'.2.2, hact⟩⟩⟩))
    · rintro ⟨hthin, hrest⟩
      refine ⟨?_, hthin⟩
      rw [Finset.disjoint_left]
      intro u hua huU
      have hu_notCur : u ∉ st.U_cur i := Finset.disjoint_left.mp hdisj_Ea hua
      rcases Finset.mem_union.mp huU with huCur | huNew
      · exact hu_notCur huCur
      · rcases (Finset.mem_filter.mp huNew).2 with hd | ⟨b, hbH, hub, hact⟩
        · have hf := hrest (.dum u i) (Or.inl ⟨u, hua, rfl⟩)
          unfold dumB at hd; rw [hf] at hd; exact Bool.noConfusion hd
        · have hb_mem : b ∈ B_act :=
            Finset.mem_filter.mpr ⟨hbH, ⟨u, Finset.mem_inter.mpr ⟨hub, hua⟩⟩, hact.2.1⟩
          have hf := hrest (.act b i) (Or.inr ⟨b, hb_mem, rfl⟩)
          have ht := hact.2.2; unfold actB at ht; rw [hf] at ht; exact Bool.noConfusion ht
  rw [prodProb_congr _ (fun x => iff_of_eq (congrFun heq_pred x)),
      prodProb_cylinder_coord E BV st r η p ∅ B_coord (Finset.disjoint_empty_left _)]
  rw [Finset.prod_empty, one_mul]
  have hnot_thin : Coord.thin a i ∉
      ((E a).image (fun u => Coord.dum u i) ∪ B_act.image (fun b => Coord.act b i)) := by
    simp
  have hdisj_du : Disjoint ((E a).image (fun u => Coord.dum u i))
      (B_act.image (fun b => Coord.act b i)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rcases Finset.mem_image.mp hc1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨_, _, h⟩
    cases h
  rw [Finset.prod_insert hnot_thin, Finset.prod_union hdisj_du,
      Finset.prod_image (fun u1 _ u2 _ h => by injection h),
      Finset.prod_image (fun b1 _ b2 _ h => by injection h)]
  have hthin_val : 1 - pCoordOf E BV st r η p (.thin a i) = (1 - η) ^ (r - (E a).card) := by
    simp [pCoordOf, ha, hi]
  have hact_val : ∏ b ∈ B_act, (1 - pCoordOf E BV st r η p (.act b i)) = (1 - p) ^ B_act.card := by
    have hc : ∏ b ∈ B_act, (1 - pCoordOf E BV st r η p (.act b i)) = ∏ _b ∈ B_act, (1 - p) :=
      Finset.prod_congr rfl fun b hb => by
        have hb' := Finset.mem_filter.mp hb
        simp [pCoordOf, hb'.1, hb'.2.2]
    rw [hc, Finset.prod_const]
  have h1p_pos : 0 < 1 - p := by linarith [pAct_lt_one ctx]
  have hpow_ne : (1 - p) ^ ((E a).card - 1) ≠ 0 := (pow_pos h1p_pos _).ne'
  have hdum_prod :
      (∏ u ∈ E a, (1 - pCoordOf E BV st r η p (.dum u i))) * (1 - p) ^ (∑ u ∈ E a, availDeg E st.H_cur st.L_cur u i) =
        (1 - η) ^ (E a).card := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    have hc : ∏ u ∈ E a, ((1 - pCoordOf E BV st r η p (.dum u i)) *
          (1 - p) ^ availDeg E st.H_cur st.L_cur u i) = ∏ _u ∈ E a, (1 - η) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      have hu_notCur : u ∉ st.U_cur i := Finset.disjoint_left.mp hdisj_Ea hu
      simp only [pCoordOf, if_pos hu_notCur]
      exact (deficit_prob_props ctx.hη0 (le_trans (η_le_inv_16000 ctx) (by norm_num))
        (pAct_pos ctx).le (pAct_lt_one ctx) (availDeg_mul_pAct_le ctx i u hu_notCur)).2.2.1
    rw [hc, Finset.prod_const]
  have hsum_eq := sum_availDeg_edge ctx.hlin a ha i hi
  rw [hthin_val, hact_val, eq_div_iff hpow_ne]
  have hcard_le : (E a).card ≤ r := ctx.hcard a
  calc (1 - η) ^ (r - (E a).card) *
        ((∏ u ∈ E a, (1 - pCoordOf E BV st r η p (.dum u i))) * (1 - p) ^ B_act.card) *
        (1 - p) ^ ((E a).card - 1)
      = (1 - η) ^ (r - (E a).card) *
        ((∏ u ∈ E a, (1 - pCoordOf E BV st r η p (.dum u i))) *
          ((1 - p) ^ B_act.card * (1 - p) ^ ((E a).card - 1))) := by ring
    _ = (1 - η) ^ (r - (E a).card) *
        ((∏ u ∈ E a, (1 - pCoordOf E BV st r η p (.dum u i))) *
          (1 - p) ^ (∑ u ∈ E a, availDeg E st.H_cur st.L_cur u i)) := by
        rw [← pow_add, ← hsum_eq]
    _ = (1 - η) ^ (r - (E a).card) * (1 - η) ^ (E a).card := by rw [hdum_prod]
    _ = (1 - η) ^ r := by rw [← pow_add, Nat.sub_add_cancel hcard_le]

/-- Exact probability that `a ∈ availSetActNoV x v i` (for `a ∈ E(v, i)`) is
`(1 - η)^r / (1 - p)^(|E a| - 1)`. -/
lemma prodProb_mem_availSetActNoV {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) (a : Fin m) (ha : a ∈ st.H_cur) (hva : v ∈ E a) (hi : i ∈ st.L_cur a) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => a ∈ availSetActNoV E BV st x v i) =
      (1 - η) ^ r / (1 - pAct r η D0 t ε_t) ^ ((E a).card - 1) := by
  let p := pAct r η D0 t ε_t
  let B_other := st.H_cur.filter (fun b => b ≠ a ∧ ((E a \ {v}) ∩ E b).Nonempty ∧ i ∈ st.L_cur b)
  let B_coord : Finset (Coord V m D) :=
    insert (.thin a i)
      (insert (.ph a)
        ((st.L_cur a).image (fun j => Coord.act a j) ∪
          ((E a \ {v}).image (fun u => Coord.dum u i) ∪
            B_other.image (fun b => Coord.act b i))))
  have hdisj_Ea : Disjoint (E a) (st.U_cur i) := st.hListDisj a ha i hi
  have heq_pred :
      (fun x : Fin (Fintype.card (Coord V m D)) → Bool => a ∈ availSetActNoV E BV st x v i) =
      fun x => (∀ c ∈ (∅ : Finset (Coord V m D)), x (coordEquivFin V m D c) = true) ∧
               (∀ c ∈ B_coord, x (coordEquivFin V m D c) = false) := by
    ext x
    simp only [Finset.not_mem_empty, false_implies, implies_true, true_and, availSetActNoV,
      H_act, Finset.mem_filter, ha, hva, hi, true_and, B_coord, Finset.mem_insert,
      Finset.mem_union, Finset.mem_image, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨hph, hnoact⟩, hdisj, hthin⟩
      refine ⟨hthin, hph, fun c hc => ?_⟩
      rcases hc with ⟨j, hj, rfl⟩ | (⟨u, hu, rfl⟩ | ⟨b, hb, rfl⟩)
      · cases hb : actB x a j
        · exact hb
        · exact absurd ⟨ha, hj, hb⟩ (hnoact j hj)
      · have hua : u ∈ E a := (Finset.mem_sdiff.mp hu).1
        have hu_notU : u ∉ U_act E BV st x i := Finset.disjoint_left.mp hdisj hu
        have hu_notCur : u ∉ st.U_cur i := Finset.disjoint_left.mp hdisj_Ea hua
        cases hd : dumB x u i
        · exact hd
        · exfalso
          exact hu_notU (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notCur⟩, Or.inl hd⟩))
      · have hb' := Finset.mem_filter.mp hb
        rcases hb'.2.2.1 with ⟨u, hu⟩
        have hu_ea := (Finset.mem_inter.mp hu).1
        have hub := (Finset.mem_inter.mp hu).2
        have hua : u ∈ E a := (Finset.mem_sdiff.mp hu_ea).1
        have hu_notU : u ∉ U_act E BV st x i := Finset.disjoint_left.mp hdisj hu_ea
        have hu_notCur : u ∉ st.U_cur i := Finset.disjoint_left.mp hdisj_Ea hua
        cases hact : actB x b i
        · exact hact
        · exfalso
          exact hu_notU (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notCur⟩,
              Or.inr ⟨b, hb'.1, hub, ⟨hb'.1, hb'.2.2.2, hact⟩⟩⟩))
    · rintro ⟨hthin, hph, hrest⟩
      refine ⟨⟨hph, fun j hj hact => ?_⟩, ?_, hthin⟩
      · have hf := hrest (.act a j) (Or.inl ⟨j, hj, rfl⟩)
        have ht := hact.2.2; unfold actB at ht; rw [hf] at ht; exact Bool.noConfusion ht
      · rw [Finset.disjoint_left]
        intro u hu huU
        have hua : u ∈ E a := (Finset.mem_sdiff.mp hu).1
        have hu_notCur : u ∉ st.U_cur i := Finset.disjoint_left.mp hdisj_Ea hua
        rcases Finset.mem_union.mp huU with huCur | huNew
        · exact hu_notCur huCur
        · rcases (Finset.mem_filter.mp huNew).2 with hd | ⟨b, hbH, hub, hact⟩
          · have hf := hrest (.dum u i) (Or.inr (Or.inl ⟨u, hu, rfl⟩))
            unfold dumB at hd; rw [hf] at hd; exact Bool.noConfusion hd
          · by_cases hba : b = a
            · subst hba
              have hf := hrest (.act b i) (Or.inl ⟨i, hi, rfl⟩)
              have ht := hact.2.2; unfold actB at ht; rw [hf] at ht; exact Bool.noConfusion ht
            · have hb_mem : b ∈ B_other :=
                Finset.mem_filter.mpr ⟨hbH, hba, ⟨u, Finset.mem_inter.mpr ⟨hu, hub⟩⟩, hact.2.1⟩
              have hf := hrest (.act b i) (Or.inr (Or.inr ⟨b, hb_mem, rfl⟩))
              have ht := hact.2.2; unfold actB at ht; rw [hf] at ht; exact Bool.noConfusion ht
  rw [prodProb_congr _ (fun x => iff_of_eq (congrFun heq_pred x)),
      prodProb_cylinder_coord E BV st r η p ∅ B_coord (Finset.disjoint_empty_left _)]
  rw [Finset.prod_empty, one_mul]
  have h1 : (Coord.thin (V := V) a i) ∉
      insert (Coord.ph (V := V) a)
        ((st.L_cur a).image (fun j => (Coord.act a j : Coord V m D)) ∪
          ((E a \ {v}).image (fun u => (Coord.dum u i : Coord V m D)) ∪
            B_other.image (fun b => (Coord.act b i : Coord V m D)))) := by simp
  have h2 : (Coord.ph (V := V) a) ∉
      ((st.L_cur a).image (fun j => (Coord.act a j : Coord V m D)) ∪
        ((E a \ {v}).image (fun u => (Coord.dum u i : Coord V m D)) ∪
          B_other.image (fun b => (Coord.act b i : Coord V m D)))) := by simp
  have h3 : Disjoint ((st.L_cur a).image (fun j => Coord.act a j))
      ((E a \ {v}).image (fun u => Coord.dum u i) ∪ B_other.image (fun b => Coord.act b i)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rcases Finset.mem_image.mp hc1 with ⟨j, _, rfl⟩
    rcases Finset.mem_union.mp hc2 with hc2a | hc2b
    · rcases Finset.mem_image.mp hc2a with ⟨_, _, h⟩; cases h
    · rcases Finset.mem_image.mp hc2b with ⟨b, hb, h⟩
      have hba : b = a := by injection h
      exact (Finset.mem_filter.mp hb).2.1 hba
  have h4 : Disjoint ((E a \ {v}).image (fun u => Coord.dum u i))
      (B_other.image (fun b => Coord.act b i)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rcases Finset.mem_image.mp hc1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨_, _, h⟩; cases h
  rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_union h3, Finset.prod_union h4,
      Finset.prod_image (fun j1 _ j2 _ h => by injection h),
      Finset.prod_image (fun u1 _ u2 _ h => by injection h),
      Finset.prod_image (fun b1 _ b2 _ h => by injection h)]
  have hthin_val : 1 - pCoordOf E BV st r η p (.thin a i) = (1 - η) ^ (r - (E a).card) := by
    simp [pCoordOf, ha, hi]
  have hph_act : (1 - pCoordOf E BV st r η p (.ph a)) *
      (∏ j ∈ st.L_cur a, (1 - pCoordOf E BV st r η p (.act a j))) = 1 - η := by
    have hc : ∏ j ∈ st.L_cur a, (1 - pCoordOf E BV st r η p (.act a j)) = (1 - p) ^ (st.L_cur a).card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun j hj => by simp [pCoordOf, ha, hj]
    rw [hc]
    simp only [pCoordOf, if_pos ha]
    exact (deficit_prob_props ctx.hη0 (le_trans (η_le_inv_16000 ctx) (by norm_num))
      (pAct_pos ctx).le (pAct_lt_one ctx) (listCard_mul_pAct_le ctx a ha)).2.2.1
  have hBother_val : ∏ b ∈ B_other, (1 - pCoordOf E BV st r η p (.act b i)) = (1 - p) ^ B_other.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun b hb => by
      have hb' := Finset.mem_filter.mp hb
      simp [pCoordOf, hb'.1, hb'.2.2.2]
  -- By linearity, B_other.card = ∑ u ∈ E a \ {v}, (availDeg u i - 1)
  have hBother_card : B_other.card + ((E a).card - 1) =
      ∑ u ∈ E a \ {v}, availDeg E st.H_cur st.L_cur u i := by
    let F : V → Finset (Fin m) := fun u =>
      st.H_cur.filter (fun b => b ≠ a ∧ u ∈ E b ∧ i ∈ st.L_cur b)
    have hdisjF : (((E a \ {v} : Finset V) : Set V)).PairwiseDisjoint F := by
      intro u1 hu1 u2 hu2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      have h1 := Finset.mem_filter.mp hb1
      have h2 := Finset.mem_filter.mp hb2
      exact h1.2.1 (ctx.hlin.2 u1 u2 hne b a h1.2.2.1 h2.2.2.1
        (Finset.mem_sdiff.mp hu1).1 (Finset.mem_sdiff.mp hu2).1)
    have hbi : (E a \ {v}).biUnion F = B_other := by
      ext b
      simp only [Finset.mem_biUnion, Finset.mem_filter, F, B_other]
      constructor
      · rintro ⟨u, hu, hbH, hba, hub, hib⟩
        exact ⟨hbH, hba, ⟨u, Finset.mem_inter.mpr ⟨hu, hub⟩⟩, hib⟩
      · rintro ⟨hbH, hba, ⟨u, hu⟩, hib⟩
        exact ⟨u, (Finset.mem_inter.mp hu).1, hbH, hba, (Finset.mem_inter.mp hu).2, hib⟩
    have hpart_u : ∀ u ∈ E a \ {v}, availDeg E st.H_cur st.L_cur u i = (F u).card + 1 := by
      intro u hu
      have hua : u ∈ E a := (Finset.mem_sdiff.mp hu).1
      unfold availDeg
      have hsplit : st.H_cur.filter (fun b => u ∈ E b ∧ i ∈ st.L_cur b) = insert a (F u) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_insert, F]
        constructor
        · intro ⟨hbH, hub, hib⟩
          by_cases hba : b = a
          · exact Or.inl hba
          · exact Or.inr ⟨hbH, hba, hub, hib⟩
        · rintro (rfl | ⟨hbH, _, hub, hib⟩)
          · exact ⟨ha, hua, hi⟩
          · exact ⟨hbH, hub, hib⟩
      have hnot : a ∉ F u := by simp [F]
      rw [hsplit, Finset.card_insert_of_not_mem hnot]
    have hcard_sdiff : (E a \ {v}).card = (E a).card - 1 := by
      rw [Finset.card_sdiff (Finset.singleton_subset_iff.mpr hva), Finset.card_singleton]
    calc B_other.card + ((E a).card - 1)
        = ((E a \ {v}).biUnion F).card + (E a \ {v}).card := by rw [hbi, hcard_sdiff]
      _ = (∑ u ∈ E a \ {v}, (F u).card) + (E a \ {v}).card := by rw [Finset.card_biUnion hdisjF]
      _ = ∑ u ∈ E a \ {v}, ((F u).card + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ u ∈ E a \ {v}, availDeg E st.H_cur st.L_cur u i :=
          (Finset.sum_congr rfl hpart_u).symm
  have hdum_prod :
      (∏ u ∈ E a \ {v}, (1 - pCoordOf E BV st r η p (.dum u i))) *
        (1 - p) ^ (∑ u ∈ E a \ {v}, availDeg E st.H_cur st.L_cur u i) =
        (1 - η) ^ ((E a).card - 1) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    have hc : ∏ u ∈ E a \ {v}, ((1 - pCoordOf E BV st r η p (.dum u i)) *
          (1 - p) ^ availDeg E st.H_cur st.L_cur u i) = ∏ _u ∈ E a \ {v}, (1 - η) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      have hu_notCur : u ∉ st.U_cur i := Finset.disjoint_left.mp hdisj_Ea (Finset.mem_sdiff.mp hu).1
      simp only [pCoordOf, if_pos hu_notCur]
      exact (deficit_prob_props ctx.hη0 (le_trans (η_le_inv_16000 ctx) (by norm_num))
        (pAct_pos ctx).le (pAct_lt_one ctx) (availDeg_mul_pAct_le ctx i u hu_notCur)).2.2.1
    rw [hc, Finset.prod_const, Finset.card_sdiff (Finset.singleton_subset_iff.mpr hva),
      Finset.card_singleton]
  have h1p_pos : 0 < 1 - p := by linarith [pAct_lt_one ctx]
  have hpow_ne : (1 - p) ^ ((E a).card - 1) ≠ 0 := (pow_pos h1p_pos _).ne'
  have hcard_pos : 1 ≤ (E a).card := Finset.Nonempty.card_pos (ctx.hlin.1 a)
  have hcard_le : (E a).card ≤ r := ctx.hcard a
  rw [hthin_val, hBother_val, eq_div_iff hpow_ne]
  calc (1 - η) ^ (r - (E a).card) *
        ((1 - pCoordOf E BV st r η p (.ph a)) *
          ((∏ j ∈ st.L_cur a, (1 - pCoordOf E BV st r η p (.act a j))) *
            ((∏ u ∈ E a \ {v}, (1 - pCoordOf E BV st r η p (.dum u i))) * (1 - p) ^ B_other.card))) *
        (1 - p) ^ ((E a).card - 1)
      = (1 - η) ^ (r - (E a).card) *
        ((1 - pCoordOf E BV st r η p (.ph a)) *
          (∏ j ∈ st.L_cur a, (1 - pCoordOf E BV st r η p (.act a j)))) *
        ((∏ u ∈ E a \ {v}, (1 - pCoordOf E BV st r η p (.dum u i))) *
          ((1 - p) ^ B_other.card * (1 - p) ^ ((E a).card - 1))) := by ring
    _ = (1 - η) ^ (r - (E a).card) * (1 - η) *
        ((∏ u ∈ E a \ {v}, (1 - pCoordOf E BV st r η p (.dum u i))) *
          (1 - p) ^ (∑ u ∈ E a \ {v}, availDeg E st.H_cur st.L_cur u i)) := by
        rw [hph_act, ← pow_add, hBother_card]
    _ = (1 - η) ^ (r - (E a).card) * (1 - η) * (1 - η) ^ ((E a).card - 1) := by rw [hdum_prod]
    _ = (1 - η) ^ (r - (E a).card + 1 + ((E a).card - 1)) := by
        rw [← pow_succ, ← pow_add]
    _ = (1 - η) ^ r := by congr 1; omega

/-- Expectation bounds for `|L_act x a|`. -/
lemma prodExp_L_act_bounds {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (a : Fin m) (ha : a ∈ st.H_cur) :
    (1 - η) ^ r * ((st.L_cur a).card : ℝ) ≤
      prodExp (pVec E BV st r η (pAct r η D0 t ε_t)) (fun x => ((L_act E BV st x a).card : ℝ)) ∧
    prodExp (pVec E BV st r η (pAct r η D0 t ε_t)) (fun x => ((L_act E BV st x a).card : ℝ)) ≤
      (1 - η) ^ r * (1 + 2 * (r : ℝ) * pAct r η D0 t ε_t) * ((st.L_cur a).card : ℝ) := by
  let p := pAct r η D0 t ε_t
  have hcard : ∀ x, ((L_act E BV st x a).card : ℝ) =
      ∑ i ∈ st.L_cur a, (if i ∈ L_act E BV st x a then (1 : ℝ) else 0) := by
    intro x
    have hfilt : L_act E BV st x a = (st.L_cur a).filter (fun i => i ∈ L_act E BV st x a) := by
      ext i; simp [L_act]
    rw [Finset.sum_boole, ← hfilt]
  have hexp : prodExp (pVec E BV st r η p) (fun x => ((L_act E BV st x a).card : ℝ)) =
      ((1 - η) ^ r / (1 - p) ^ ((E a).card - 1)) * ((st.L_cur a).card : ℝ) := by
    simp_rw [hcard]
    rw [prodExp_sum]
    calc ∑ i ∈ st.L_cur a, prodExp (pVec E BV st r η p) (fun x => if i ∈ L_act E BV st x a then (1 : ℝ) else 0)
        = ∑ _i ∈ st.L_cur a, ((1 - η) ^ r / (1 - p) ^ ((E a).card - 1)) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [← prodProb_eq_prodExp_ite]
            exact prodProb_mem_L_act ctx a ha i hi
      _ = ((1 - η) ^ r / (1 - p) ^ ((E a).card - 1)) * ((st.L_cur a).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hexp]
  have hp0 := (pAct_pos ctx).le
  have hp1 := pAct_lt_one ctx
  have hpow_le1 : (1 - p) ^ ((E a).card - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hpow_pos : 0 < (1 - p) ^ ((E a).card - 1) := pow_pos (by linarith) _
  have h1η_pos : 0 ≤ (1 - η) ^ r := pow_nonneg (by linarith [η_le_inv_16000 ctx]) r
  have hkp : (((E a).card - 1 : ℕ) : ℝ) * p ≤ 1 / 2 := by
    have hk_le : (((E a).card - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by
      have : (E a).card - 1 ≤ r := le_trans (Nat.sub_le _ _) (ctx.hcard a)
      exact_mod_cast this
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
    calc (((E a).card - 1 : ℕ) : ℝ) * p
        ≤ (r : ℝ) * η := mul_le_mul hk_le (pAct_le_η ctx) hp0 (by positivity)
      _ ≤ (r : ℝ) * (1 / (16000 * (r : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left ctx.hη_ub (by positivity)
      _ ≤ 1 / 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have hinv_le := inv_pow_one_sub_le hp0 hkp
  have hk_le : (((E a).card - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by
    have : (E a).card - 1 ≤ r := le_trans (Nat.sub_le _ _) (ctx.hcard a)
    exact_mod_cast this
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact (le_div_iff₀ hpow_pos).mpr (by nlinarith)
  · refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc (1 - η) ^ r / (1 - p) ^ ((E a).card - 1)
        = (1 - η) ^ r * (1 / (1 - p) ^ ((E a).card - 1)) := by ring
      _ ≤ (1 - η) ^ r * (1 + 2 * (((E a).card - 1 : ℕ) : ℝ) * p) :=
          mul_le_mul_of_nonneg_left hinv_le h1η_pos
      _ ≤ (1 - η) ^ r * (1 + 2 * (r : ℝ) * p) := by
          refine mul_le_mul_of_nonneg_left ?_ h1η_pos
          nlinarith

/-- Expectation bounds for `|availSetActNoV x v i|`. -/
lemma prodExp_availSetActNoV_bounds {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) :
    (1 - η) ^ r * (availDeg E st.H_cur st.L_cur v i : ℝ) ≤
      prodExp (pVec E BV st r η (pAct r η D0 t ε_t))
        (fun x => ((availSetActNoV E BV st x v i).card : ℝ)) ∧
    prodExp (pVec E BV st r η (pAct r η D0 t ε_t))
        (fun x => ((availSetActNoV E BV st x v i).card : ℝ)) ≤
      (1 - η) ^ r * (1 + 2 * (r : ℝ) * pAct r η D0 t ε_t) *
        (availDeg E st.H_cur st.L_cur v i : ℝ) := by
  let p := pAct r η D0 t ε_t
  let Evi := st.H_cur.filter (fun a => v ∈ E a ∧ i ∈ st.L_cur a)
  have hcard : ∀ x, ((availSetActNoV E BV st x v i).card : ℝ) =
      ∑ a ∈ Evi, (if a ∈ availSetActNoV E BV st x v i then (1 : ℝ) else 0) := by
    intro x
    have hfilt : availSetActNoV E BV st x v i = Evi.filter (fun a => a ∈ availSetActNoV E BV st x v i) := by
      ext a; simp [availSetActNoV, Evi]
    rw [Finset.sum_boole, ← hfilt]
  simp_rw [hcard]
  rw [prodExp_sum]
  have hp0 := (pAct_pos ctx).le
  have hp1 := pAct_lt_one ctx
  have h1η_pos : 0 ≤ (1 - η) ^ r := pow_nonneg (by linarith [η_le_inv_16000 ctx]) r
  have hterm : ∀ a ∈ Evi,
      (1 - η) ^ r ≤
        prodExp (pVec E BV st r η p) (fun x => if a ∈ availSetActNoV E BV st x v i then (1 : ℝ) else 0) ∧
      prodExp (pVec E BV st r η p) (fun x => if a ∈ availSetActNoV E BV st x v i then (1 : ℝ) else 0) ≤
        (1 - η) ^ r * (1 + 2 * (r : ℝ) * p) := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    rw [← prodProb_eq_prodExp_ite, prodProb_mem_availSetActNoV ctx v i a ha'.1 ha'.2.1 ha'.2.2]
    have hpow_le1 : (1 - p) ^ ((E a).card - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hpow_pos : 0 < (1 - p) ^ ((E a).card - 1) := pow_pos (by linarith) _
    have hk_le : (((E a).card - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by
      have : (E a).card - 1 ≤ r := le_trans (Nat.sub_le _ _) (ctx.hcard a)
      exact_mod_cast this
    have hkp : (((E a).card - 1 : ℕ) : ℝ) * p ≤ 1 / 2 := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
      calc (((E a).card - 1 : ℕ) : ℝ) * p
          ≤ (r : ℝ) * η := mul_le_mul hk_le (pAct_le_η ctx) hp0 (by positivity)
        _ ≤ (r : ℝ) * (1 / (16000 * (r : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left ctx.hη_ub (by positivity)
        _ ≤ 1 / 2 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have hinv_le := inv_pow_one_sub_le hp0 hkp
    constructor
    · exact (le_div_iff₀ hpow_pos).mpr (by nlinarith)
    · calc (1 - η) ^ r / (1 - p) ^ ((E a).card - 1)
          = (1 - η) ^ r * (1 / (1 - p) ^ ((E a).card - 1)) := by ring
        _ ≤ (1 - η) ^ r * (1 + 2 * (((E a).card - 1 : ℕ) : ℝ) * p) :=
            mul_le_mul_of_nonneg_left hinv_le h1η_pos
        _ ≤ (1 - η) ^ r * (1 + 2 * (r : ℝ) * p) := by
            refine mul_le_mul_of_nonneg_left ?_ h1η_pos; nlinarith
  constructor
  · calc (1 - η) ^ r * (availDeg E st.H_cur st.L_cur v i : ℝ)
        = ∑ _a ∈ Evi, (1 - η) ^ r := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
      _ ≤ ∑ a ∈ Evi, prodExp (pVec E BV st r η p)
            (fun x => if a ∈ availSetActNoV E BV st x v i then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun a ha => (hterm a ha).1
  · calc ∑ a ∈ Evi, prodExp (pVec E BV st r η p)
            (fun x => if a ∈ availSetActNoV E BV st x v i then (1 : ℝ) else 0)
        ≤ ∑ _a ∈ Evi, ((1 - η) ^ r * (1 + 2 * (r : ℝ) * p)) :=
          Finset.sum_le_sum fun a ha => (hterm a ha).2
      _ = (1 - η) ^ r * (1 + 2 * (r : ℝ) * p) * (availDeg E st.H_cur st.L_cur v i : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

end Expectations

end ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepAct
