import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepModel
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepAct
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepActConc
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf1
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf2
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf3A
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf3B

/-!
# Single-Step Rödl Nibble Assembly (`StepMain`)

Combines the 6 activation-only concentration bounds (`StepActConc`) and the 4 conflict
tail bounds (`StepConf1`, `StepConf2`, `StepConf3B`) via a 10-event finite union bound
(`Conc.exists_good_of_sum_prodProb_lt_one`) to prove `nibble_step : NibbleStepStatement`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepMain

open scoped BigOperators
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepModel
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepAct
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepActConc
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf1
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf2
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf3A
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf3B

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

/-- Every edge in `st.H_cur` is nonempty and each vertex has degree `≤ D0`,
so `|st.H_cur| ≤ D0 * n`. -/
private lemma card_H_cur_le_D0_mul_n {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) :
    (st.H_cur.card : ℝ) ≤ D0 * (Fintype.card V : ℝ) := by
  have hnat : st.H_cur.card ≤ ∑ w : V, (Finset.univ.filter (fun a : Fin m => w ∈ E a)).card := by
    calc st.H_cur.card = ∑ _a ∈ st.H_cur, 1 := by simp
      _ ≤ ∑ a ∈ st.H_cur, (E a).card :=
          Finset.sum_le_sum fun a _ => Finset.Nonempty.card_pos (ctx.hlin.1 a)
      _ ≤ ∑ a : Fin m, (E a).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = ∑ a : Fin m, ∑ w : V, (if w ∈ E a then 1 else 0) :=
          Finset.sum_congr rfl fun a _ => by simp
      _ = ∑ w : V, ∑ a : Fin m, (if w ∈ E a then 1 else 0) := Finset.sum_comm
      _ = ∑ w : V, (Finset.univ.filter (fun a : Fin m => w ∈ E a)).card :=
          Finset.sum_congr rfl fun w _ => by rw [Finset.sum_boole, Nat.cast_id]
  calc (st.H_cur.card : ℝ)
      ≤ ∑ w : V, ((Finset.univ.filter (fun a : Fin m => w ∈ E a)).card : ℝ) := by
        exact_mod_cast hnat
    _ ≤ ∑ _w : V, D0 := Finset.sum_le_sum fun w _ => ctx.hdeg_D0 w
    _ = D0 * (Fintype.card V : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Elementary threshold bound: for `x ≥ 1` and `x ≥ (168 / A)^4` with `A > 0`,
`37 * x^2 * x^(log x) * exp(-(A / 2) * x^(1/2)) < 1`. -/
private lemma union_coeff_mul_exp_lt_one {x A : ℝ} (hx1 : 1 ≤ x) (hA : 0 < A)
    (hx_ge : (168 / A) ^ (4 : ℕ) ≤ x) :
    37 * x ^ 2 * x ^ (Real.log x) * Real.exp (-(A / 2) * x ^ ((1 : ℝ) / 2)) < 1 := by
  have hx0 : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h37 : (37 : ℝ) < Real.exp 4 := by
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h4 : (2.7 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h4
    norm_num at h4 ⊢
    linarith
  have hprod : 37 * x ^ 2 * x ^ (Real.log x) <
      Real.exp (4 + 2 * Real.log x + (Real.log x) ^ 2) := by
    have hx2 : x ^ (2 : ℕ) = Real.exp (2 * Real.log x) := by
      rw [show (2 : ℝ) * Real.log x = ((2 : ℕ) : ℝ) * Real.log x by norm_num,
        Real.exp_nat_mul, Real.exp_log hx0]
    have hxlog : x ^ (Real.log x) = Real.exp ((Real.log x) ^ 2) := by
      rw [Real.rpow_def_of_pos hx0, sq]
    rw [hx2, hxlog, Real.exp_add, Real.exp_add]
    have hpos : 0 < Real.exp (2 * Real.log x) * Real.exp ((Real.log x) ^ 2) := by positivity
    nlinarith
  have hlog_le : Real.log x ≤ 8 * x ^ ((1 : ℝ) / 8) := by
    have h1 : Real.log (x ^ ((1 : ℝ) / 8)) ≤ x ^ ((1 : ℝ) / 8) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)
    rw [Real.log_rpow hx0] at h1
    linarith
  have hx18_ge1 : 1 ≤ x ^ ((1 : ℝ) / 8) := Real.one_le_rpow hx1 (by norm_num)
  have hx14_eq : (x ^ ((1 : ℝ) / 8)) ^ 2 = x ^ ((1 : ℝ) / 4) := by
    rw [sq, ← Real.rpow_add hx0]; norm_num
  have hx18_le14 : x ^ ((1 : ℝ) / 8) ≤ x ^ ((1 : ℝ) / 4) := by
    rw [← hx14_eq]; nlinarith
  have hx14_ge1 : 1 ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow hx1 (by norm_num)
  have hpoly : 4 + 2 * Real.log x + (Real.log x) ^ 2 ≤ 84 * x ^ ((1 : ℝ) / 4) := by
    have hsq : (Real.log x) ^ 2 ≤ 64 * x ^ ((1 : ℝ) / 4) := by
      calc (Real.log x) ^ 2 ≤ (8 * x ^ ((1 : ℝ) / 8)) ^ 2 := by nlinarith
        _ = 64 * (x ^ ((1 : ℝ) / 8)) ^ 2 := by ring
        _ = 64 * x ^ ((1 : ℝ) / 4) := by rw [hx14_eq]
    nlinarith
  have hx14_ge : 168 / A ≤ x ^ ((1 : ℝ) / 4) := by
    have h1 : ((168 / A) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hx_ge (by norm_num)
    have h2 : ((168 / A) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 168 / A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hx12_eq : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = x ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hx0]; norm_num
  have h84_le : 84 * x ^ ((1 : ℝ) / 4) ≤ (A / 2) * x ^ ((1 : ℝ) / 2) := by
    have hmul : (168 / A) * (A / 2) = 84 := by field_simp; ring
    have hle : (168 / A) * (A / 2) ≤ x ^ ((1 : ℝ) / 4) * (A / 2) :=
      mul_le_mul_of_nonneg_right hx14_ge (by positivity)
    rw [hmul] at hle
    calc 84 * x ^ ((1 : ℝ) / 4)
        ≤ (x ^ ((1 : ℝ) / 4) * (A / 2)) * x ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (A / 2) * (x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4)) := by ring
      _ = (A / 2) * x ^ ((1 : ℝ) / 2) := by rw [hx12_eq]
  have hexp_le : Real.exp (4 + 2 * Real.log x + (Real.log x) ^ 2) ≤
      Real.exp ((A / 2) * x ^ ((1 : ℝ) / 2)) :=
    Real.exp_le_exp.mpr (le_trans hpoly h84_le)
  have hlt : 37 * x ^ 2 * x ^ (Real.log x) < Real.exp ((A / 2) * x ^ ((1 : ℝ) / 2)) :=
    lt_of_lt_of_le hprod hexp_le
  have hneg : Real.exp (-(A / 2) * x ^ ((1 : ℝ) / 2)) =
      (Real.exp ((A / 2) * x ^ ((1 : ℝ) / 2)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  exact hlt

end Helpers

set_option maxHeartbeats 1600000 in
/-- Main single-step Rödl Nibble theorem (`NibbleStepStatement`). -/
theorem nibble_step : NibbleStepStatement := by
  intro r hr η hη0 hη_ub c_deg hc_deg
  let A : ℝ := η ^ 4 * c_deg
  have hA : 0 < A := by positivity
  let n0 : ℕ := max 1 (Nat.ceil (max ((168 / A) ^ (4 : ℕ)) ((2 / (η * c_deg)) ^ (2 : ℕ))))
  refine ⟨n0, le_max_left _ _, ?_⟩
  intro n hn V _ _ hcardV m D hD_le_n hD_ge1 E hlin hcard BV FV hFV β D0 hβ0 hβ_ub
    hD0_lo hD0_hi hdeg_D0 t ε_t ζ_t hε0 hε_ub hζ0 hDt_c st hinv
  classical
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hceil_le : max ((168 / A) ^ (4 : ℕ)) ((2 / (η * c_deg)) ^ (2 : ℕ)) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (max ((168 / A) ^ (4 : ℕ)) ((2 / (η * c_deg)) ^ (2 : ℕ))) ≤ n :=
      le_trans (le_max_right _ _) hn
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hn_ge_A : (168 / A) ^ (4 : ℕ) ≤ (n : ℝ) := le_trans (le_max_left _ _) hceil_le
  have hn_ge_2η : (2 / (η * c_deg)) ^ (2 : ℕ) ≤ (n : ℝ) := le_trans (le_max_right _ _) hceil_le
  have hn12_ge : 2 / (η * c_deg) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : ((2 / (η * c_deg)) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hn_ge_2η (by norm_num)
    have h2 : ((2 / (η * c_deg)) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) = 2 / (η * c_deg) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hDt_ge_2η : 2 / η ≤ (1 - η) ^ (r * t) * D0 := by
    have hmul : c_deg * (2 / (η * c_deg)) = 2 / η := by field_simp; ring
    calc 2 / η = c_deg * (2 / (η * c_deg)) := hmul.symm
      _ ≤ c_deg * (n : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hn12_ge hc_deg.le
      _ ≤ (1 - η) ^ (r * t) * D0 := hDt_c
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hη_16000 : η ≤ 1 / 16000 := by
    have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    have h1 : 1 / (16000 * (r : ℝ) ^ 2) ≤ 1 / 16000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact le_trans hη_ub h1
  have hDt_ge1 : 1 ≤ (1 - η) ^ (r * t) * D0 := by
    have : (1 : ℝ) ≤ 2 / η := by rw [le_div_iff₀ hη0]; linarith
    linarith
  have ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st :=
    { hr := hr, hη0 := hη0, hη_ub := hη_ub,
      hD_le_n := by simpa [hcardV] using hD_le_n,
      hD_ge1 := hD_ge1, hlin := hlin, hcard := hcard,
      hβ0 := hβ0, hβ_ub := hβ_ub, hD0_lo := hD0_lo, hD0_hi := hD0_hi,
      hdeg_D0 := hdeg_D0, hε0 := hε0, hε_ub := hε_ub, hζ0 := hζ0,
      hDt_ge1 := hDt_ge1, hinv := hinv }
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  let DtV := Dt r η D0 t
  have hp0 : ∀ k, 0 ≤ pv k := pVec_nonneg ctx
  have hp1 : ∀ k, pv k ≤ 1 := pVec_le_one ctx
  have hDt_pos : 0 < DtV := Dt_pos ctx
  have hD0_pos : 0 < D0 := D0_pos ctx
  have hDt_le_D0 : DtV ≤ D0 := by
    unfold DtV Dt
    have hpow : (1 - η) ^ (r * t) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  have hD0_le_2n : D0 ≤ 2 * (n : ℝ) := by linarith
  have hDt_le_2n : DtV ≤ 2 * (n : ℝ) := le_trans hDt_le_D0 hD0_le_2n
  -- Common exponent E0 = (A / 2) * n^(1/2)
  let E0 : ℝ := (A / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)
  have hE0_le_η4Dt : E0 ≤ η ^ 4 * DtV := by
    dsimp only [E0, A]
    have : η ^ 4 * (c_deg * (n : ℝ) ^ ((1 : ℝ) / 2)) ≤ η ^ 4 * DtV :=
      mul_le_mul_of_nonneg_left hDt_c (by positivity)
    have hnn : 0 ≤ η ^ 4 * (c_deg * (n : ℝ) ^ ((1 : ℝ) / 2)) := by positivity
    linarith
  have hE0_le_η4n : E0 ≤ η ^ 4 * (n : ℝ) := by
    have hDt_c' : c_deg * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ DtV := hDt_c
    have : DtV / 2 ≤ (n : ℝ) := by linarith
    dsimp only [E0, A]
    have h1 : (η ^ 4 * c_deg / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = η ^ 4 * (c_deg * (n : ℝ) ^ ((1 : ℝ) / 2) / 2) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hE0_le_η4D0 : E0 ≤ η ^ 4 * D0 := le_trans hE0_le_η4Dt (mul_le_mul_of_nonneg_left hDt_le_D0 (by positivity))
  -- Define the 10 bad events
  let Bad : Fin 10 → (Fin (Fintype.card (Coord V m D)) → Bool) → Prop
    | 0 => fun x => ∃ i ∈ (Finset.univ : Finset (Fin D)),
        ((dumAdd E BV st x i).card : ℝ) >
          (4 * β * η + 3 * ε_t * η + 52 * (r : ℝ) ^ 2 * η ^ 2) * (Fintype.card V : ℝ)
    | 1 => fun x => ∃ w ∈ (Finset.univ : Finset V),
        ((phAdd E BV st x w).card : ℝ) >
          (4 * β * η + 3 * ε_t * η + 52 * (r : ℝ) ^ 2 * η ^ 2) * D0
    | 2 => fun x => ∃ p ∈ ((Finset.univ : Finset (Fin D)) ×ˢ FV),
        |((p.2 \ U_act E BV st x p.1).card : ℝ) -
          (1 - η) * ((p.2 \ st.U_cur p.1).card : ℝ)| >
          50 * (r : ℝ) ^ 2 * η ^ 2 * (Fintype.card V : ℝ)
    | 3 => fun x => ∃ w ∈ (Finset.univ : Finset V),
        |(((H_act E BV st x).filter (fun a => w ∈ E a)).card : ℝ) -
          (1 - η) * ((st.H_cur.filter (fun a => w ∈ E a)).card : ℝ)| >
          50 * (r : ℝ) ^ 2 * η ^ 2 * D0
    | 4 => fun x => ∃ a ∈ st.H_cur,
        |((L_act E BV st x a).card : ℝ) -
          prodExp pv (fun y => ((L_act E BV st y a).card : ℝ))| >
          30 * (r : ℝ) ^ 2 * η ^ 2 * DtV
    | 5 => fun x => ∃ p ∈ ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset (Fin D))).filter
          (fun p => p.1 ∉ st.U_cur p.2),
        |((availSetActNoV E BV st x p.1 p.2).card : ℝ) -
          prodExp pv (fun y => ((availSetActNoV E BV st y p.1 p.2).card : ℝ))| >
          30 * (r : ℝ) ^ 2 * η ^ 2 * DtV
    | 6 => fun x => ∃ i ∈ (Finset.univ : Finset (Fin D)),
        ((U_act E BV st x i \ (nextState E BV st x).U_cur i).card : ℝ) >
          20 * (r : ℝ) ^ 2 * η ^ 2 * (Fintype.card V : ℝ)
    | 7 => fun x => ∃ w ∈ (Finset.univ : Finset V),
        ((((nextState E BV st x).H_cur \ H_act E BV st x).filter (fun a => w ∈ E a)).card : ℝ) >
          20 * (r : ℝ) ^ 2 * η ^ 2 * D0
    | 8 => fun x => ∃ a ∈ st.H_cur,
        (((nextState E BV st x).L_cur a \ L_act E BV st x a).card : ℝ) >
          20 * (r : ℝ) ^ 2 * η ^ 2 * DtV
    | 9 => fun x => ∃ p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset (Fin D)),
        ((availSetNextNoV E BV st x p.1 p.2 \ availSetActNoV E BV st x p.1 p.2).card : ℝ) >
          24 * (r : ℝ) ^ 2 * η ^ 2 * DtV
  -- Bound each of the 10 bad probabilities by C_k * exp(-E0)
  have hr4 : (1 : ℝ) ≤ (r : ℝ) ^ 4 := one_le_pow₀ hr1
  have hr3 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr1
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr1
  have hB0 : prodProb pv (Bad 0) ≤ (n : ℝ) * Real.exp (-E0) := by
    refine le_trans (prodProb_exists_le hp0 hp1 _ _) ?_
    calc ∑ i : Fin D, prodProb pv (fun x => ((dumAdd E BV st x i).card : ℝ) >
            (4 * β * η + 3 * ε_t * η + 52 * (r : ℝ) ^ 2 * η ^ 2) * (Fintype.card V : ℝ))
        ≤ ∑ _i : Fin D, Real.exp (-E0) := by
          refine Finset.sum_le_sum fun i _ => le_trans (prodProb_dumAdd_gt ctx i) ?_
          apply Real.exp_le_exp.mpr; rw [hcardV]; nlinarith [show 0 ≤ η ^ 4 * (n : ℝ) by positivity]
      _ = (D : ℝ) * Real.exp (-E0) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (n : ℝ) * Real.exp (-E0) := mul_le_mul_of_nonneg_right hD_le_n (Real.exp_nonneg _)
  have hB1 : prodProb pv (Bad 1) ≤ (n : ℝ) * Real.exp (-E0) := by
    refine le_trans (prodProb_exists_le hp0 hp1 _ _) ?_
    calc ∑ w : V, prodProb pv (fun x => ((phAdd E BV st x w).card : ℝ) >
            (4 * β * η + 3 * ε_t * η + 52 * (r : ℝ) ^ 2 * η ^ 2) * D0)
        ≤ ∑ _w : V, Real.exp (-E0) := by
          refine Finset.sum_le_sum fun w _ => le_trans (prodProb_phAdd_gt ctx w) ?_
          apply Real.exp_le_exp.mpr; nlinarith [show 0 ≤ η ^ 4 * D0 by positivity]
      _ = (n : ℝ) * Real.exp (-E0) := by rw [Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]
  have hB2 : prodProb pv (Bad 2) ≤ 2 * (n : ℝ) * (n : ℝ) ^ (Real.log (n : ℝ)) * Real.exp (-E0) := by
    refine le_trans (prodProb_exists_le hp0 hp1 _ _) ?_
    calc ∑ p ∈ (Finset.univ : Finset (Fin D)) ×ˢ FV,
            prodProb pv (fun x => |((p.2 \ U_act E BV st x p.1).card : ℝ) -
              (1 - η) * ((p.2 \ st.U_cur p.1).card : ℝ)| > 50 * (r : ℝ) ^ 2 * η ^ 2 * (Fintype.card V : ℝ))
        ≤ ∑ _p ∈ (Finset.univ : Finset (Fin D)) ×ˢ FV, (2 * Real.exp (-E0)) := by
          refine Finset.sum_le_sum fun p _ => le_trans (prodProb_S_sdiff_U_act_dev ctx p.1 p.2) ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          rw [hcardV]
          have h1 : η ^ 4 * (n : ℝ) ≤ (r : ℝ) ^ 2 * η ^ 3 * (n : ℝ) := by
            have : η ≤ (r : ℝ) ^ 2 := by linarith only [hη_16000, hr2]
            calc η ^ 4 * (n : ℝ) = η * (η ^ 3 * (n : ℝ)) := by ring
              _ ≤ (r : ℝ) ^ 2 * (η ^ 3 * (n : ℝ)) := mul_le_mul_of_nonneg_right this (by positivity)
              _ = (r : ℝ) ^ 2 * η ^ 3 * (n : ℝ) := by ring
          linarith only [hE0_le_η4n, h1]
      _ = ((D : ℝ) * (FV.card : ℝ)) * (2 * Real.exp (-E0)) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ ((n : ℝ) * (n : ℝ) ^ (Real.log (n : ℝ))) * (2 * Real.exp (-E0)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hD_le_n hFV (Nat.cast_nonneg _) hn_pos.le
      _ = 2 * (n : ℝ) * (n : ℝ) ^ (Real.log (n : ℝ)) * Real.exp (-E0) := by ring
  have hB3 : prodProb pv (Bad 3) ≤ 2 * (n : ℝ) * Real.exp (-E0) := by
    refine le_trans (prodProb_exists_le hp0 hp1 _ _) ?_
    calc ∑ w : V, prodProb pv (fun x => |(((H_act E BV st x).filter (fun a => w ∈ E a)).card : ℝ) -
            (1 - η) * ((st.H_cur.filter (fun a => w ∈ E a)).card : ℝ)| > 50 * (r : ℝ) ^ 2 * η ^ 2 * D0)
        ≤ ∑ _w : V, (2 * Real.exp (-E0)) := by
          refine Finset.sum_le_sum fun w _ => le_trans (prodProb_H_act_deg_dev ctx w) ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          nlinarith [show 0 ≤ η ^ 4 * D0 by positivity]
      _ = 2 * (n : ℝ) * Real.exp (-E0) := by
          rw [Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]; ring
  have hHcur_le : (st.H_cur.card : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    have h1 := card_H_cur_le_D0_mul_n ctx
    rw [hcardV] at h1
    nlinarith
  have hB4 : prodProb pv (Bad 4) ≤ 4 * (n : ℝ) ^ 2 * Real.exp (-E0) := by
    refine le_trans (prodProb_exists_le hp0 hp1 _ _) ?_
    calc ∑ a ∈ st.H_cur, prodProb pv (fun x => |((L_act E BV st x a).card : ℝ) -
            prodExp pv (fun y => ((L_act E BV st y a).card : ℝ))| > 30 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
        ≤ ∑ _a ∈ st.H_cur, (2 * Real.exp (-E0)) := by
          refine Finset.sum_le_sum fun a ha => le_trans (prodProb_L_act_dev ctx a ha) ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          nlinarith [show 0 ≤ η ^ 4 * DtV by positivity]
      _ = (st.H_cur.card : ℝ) * (2 * Real.exp (-E0)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (n : ℝ) ^ 2) * (2 * Real.exp (-E0)) := mul_le_mul_of_nonneg_right hHcur_le (by positivity)
      _ = 4 * (n : ℝ) ^ 2 * Real.exp (-E0) := by ring
  have hB5 : prodProb pv (Bad 5) ≤ 2 * (n : ℝ) ^ 2 * Real.exp (-E0) := by
    refine le_trans (prodProb_exists_le hp0 hp1 _ _) ?_
    let S5 := ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset (Fin D))).filter (fun p => p.1 ∉ st.U_cur p.2)
    have hS5_card : (S5.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hle : S5.card ≤ Fintype.card V * D := by
        calc S5.card ≤ ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset (Fin D))).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = Fintype.card V * D := by rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fin]
      calc (S5.card : ℝ) ≤ (n : ℝ) * (D : ℝ) := by rw [← hcardV]; exact_mod_cast hle
        _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hD_le_n hn_pos.le
        _ = (n : ℝ) ^ 2 := by ring
    calc ∑ p ∈ S5, prodProb pv (fun x => |((availSetActNoV E BV st x p.1 p.2).card : ℝ) -
            prodExp pv (fun y => ((availSetActNoV E BV st y p.1 p.2).card : ℝ))| > 30 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
        ≤ ∑ _p ∈ S5, (2 * Real.exp (-E0)) := by
          refine Finset.sum_le_sum fun p hp =>
            le_trans (prodProb_availSetActNoV_dev ctx p.1 p.2 (Finset.mem_filter.mp hp).2) ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          nlinarith [show 0 ≤ η ^ 4 * DtV by positivity]
      _ = (S5.card : ℝ) * (2 * Real.exp (-E0)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * (2 * Real.exp (-E0)) := mul_le_mul_of_nonneg_right hS5_card (by positivity)
      _ = 2 * (n : ℝ) ^ 2 * Real.exp (-E0) := by ring
  have hB6 : prodProb pv (Bad 6) ≤ 3 * (n : ℝ) * Real.exp (-E0) := by
    refine le_trans (prodProb_exists_le hp0 hp1 _ _) ?_
    calc ∑ i : Fin D, prodProb pv (fun x => ((U_act E BV st x i \ (nextState E BV st x).U_cur i).card : ℝ) >
            20 * (r : ℝ) ^ 2 * η ^ 2 * (Fintype.card V : ℝ))
        ≤ ∑ _i : Fin D, (3 * Real.exp (-E0)) := by
          refine Finset.sum_le_sum fun i _ => le_trans (prodProb_U_act_sdiff_next_gt ctx i) ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          rw [hcardV]
          have : η ^ 4 * (n : ℝ) ≤ η ^ 3 * (n : ℝ) := by
            calc η ^ 4 * (n : ℝ) = η * (η ^ 3 * (n : ℝ)) := by ring
              _ ≤ 1 * (η ^ 3 * (n : ℝ)) := mul_le_mul_of_nonneg_right (by linarith only [hη_16000]) (by positivity)
              _ = η ^ 3 * (n : ℝ) := one_mul _
          linarith only [hE0_le_η4n, this]
      _ = (D : ℝ) * (3 * Real.exp (-E0)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (3 * Real.exp (-E0)) := mul_le_mul_of_nonneg_right hD_le_n (by positivity)
      _ = 3 * (n : ℝ) * Real.exp (-E0) := by ring
  have hB7 : prodProb pv (Bad 7) ≤ 4 * (n : ℝ) * Real.exp (-E0) := by
    refine le_trans (prodProb_exists_le hp0 hp1 _ _) ?_
    calc ∑ w : V, prodProb pv (fun x => ((((nextState E BV st x).H_cur \ H_act E BV st x).filter (fun a => w ∈ E a)).card : ℝ) >
            20 * (r : ℝ) ^ 2 * η ^ 2 * D0)
        ≤ ∑ _w : V, (4 * Real.exp (-E0)) := by
          refine Finset.sum_le_sum fun w _ => le_trans (prodProb_H_next_sdiff_act_deg_gt ctx w) ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have : η ^ 4 * D0 ≤ η ^ 3 * D0 / 4 := by
            calc η ^ 4 * D0 = η * (η ^ 3 * D0) := by ring
              _ ≤ (1 / 4) * (η ^ 3 * D0) := mul_le_mul_of_nonneg_right (by linarith only [hη_16000]) (by positivity)
              _ = η ^ 3 * D0 / 4 := by ring
          linarith only [hE0_le_η4D0, this]
      _ = 4 * (n : ℝ) * Real.exp (-E0) := by rw [Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]; ring
  have hB8 : prodProb pv (Bad 8) ≤ 10 * (n : ℝ) ^ 2 * Real.exp (-E0) := by
    refine le_trans (prodProb_exists_le hp0 hp1 _ _) ?_
    calc ∑ a ∈ st.H_cur, prodProb pv (fun x => (((nextState E BV st x).L_cur a \ L_act E BV st x a).card : ℝ) >
            20 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
        ≤ ∑ _a ∈ st.H_cur, (5 * Real.exp (-E0)) := by
          refine Finset.sum_le_sum fun a ha => le_trans (prodProb_L_next_sdiff_act_gt ctx a ha) ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have : η ^ 4 * DtV ≤ η ^ 3 * DtV / 5 := by
            calc η ^ 4 * DtV = η * (η ^ 3 * DtV) := by ring
              _ ≤ (1 / 5) * (η ^ 3 * DtV) := mul_le_mul_of_nonneg_right (by linarith only [hη_16000]) (by positivity)
              _ = η ^ 3 * DtV / 5 := by ring
          linarith only [hE0_le_η4Dt, this]
      _ = (st.H_cur.card : ℝ) * (5 * Real.exp (-E0)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (n : ℝ) ^ 2) * (5 * Real.exp (-E0)) := mul_le_mul_of_nonneg_right hHcur_le (by positivity)
      _ = 10 * (n : ℝ) ^ 2 * Real.exp (-E0) := by ring
  have hB9 : prodProb pv (Bad 9) ≤ 8 * (n : ℝ) ^ 2 * Real.exp (-E0) := by
    refine le_trans (prodProb_exists_le hp0 hp1 _ _) ?_
    calc ∑ p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset (Fin D)),
            prodProb pv (fun x => ((availSetNextNoV E BV st x p.1 p.2 \ availSetActNoV E BV st x p.1 p.2).card : ℝ) >
              24 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
        ≤ ∑ _p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset (Fin D)), (8 * Real.exp (-E0)) := by
          refine Finset.sum_le_sum fun p _ => le_trans (prodProb_availSetNextNoV_sdiff_act_gt ctx p.1 p.2) ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have hη_10r2 : η ≤ 1 / (10 * (r : ℝ) ^ 2) :=
            le_trans hη_ub (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hr2])
          have : η ^ 4 * DtV ≤ η ^ 3 / (10 * (r : ℝ) ^ 2) * DtV := by
            have h1 : η ^ 4 * DtV = (η ^ 3 * DtV) * η := by ring
            have h2 : η ^ 3 / (10 * (r : ℝ) ^ 2) * DtV = (η ^ 3 * DtV) * (1 / (10 * (r : ℝ) ^ 2)) := by ring
            rw [h1, h2]
            exact mul_le_mul_of_nonneg_left hη_10r2 (by positivity)
          linarith only [hE0_le_η4Dt, this]
      _ = ((n : ℝ) * (D : ℝ)) * (8 * Real.exp (-E0)) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Finset.card_univ,
            Fintype.card_fin, hcardV, nsmul_eq_mul]; push_cast; ring
      _ ≤ ((n : ℝ) * (n : ℝ)) * (8 * Real.exp (-E0)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_le_n hn_pos.le) (by positivity)
      _ = 8 * (n : ℝ) ^ 2 * Real.exp (-E0) := by ring
  have hsum_lt : ∑ k : Fin 10, prodProb pv (Bad k) < 1 := by
    have hsum10 : ∑ k : Fin 10, prodProb pv (Bad k) =
        prodProb pv (Bad 0) + prodProb pv (Bad 1) + prodProb pv (Bad 2) +
        prodProb pv (Bad 3) + prodProb pv (Bad 4) + prodProb pv (Bad 5) +
        prodProb pv (Bad 6) + prodProb pv (Bad 7) + prodProb pv (Bad 8) +
        prodProb pv (Bad 9) := by
      simp [Fin.sum_univ_succ, add_assoc]; convert rfl
    rw [hsum10]
    have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
    have hlog_ge1 : 1 ≤ (n : ℝ) ^ (Real.log (n : ℝ)) := Real.one_le_rpow hn1 (Real.log_nonneg hn1)
    have hle1 : (n : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (Real.log (n : ℝ)) := by nlinarith only [hn_le_n2, hlog_ge1, hn1]
    have hle2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (Real.log (n : ℝ)) := by nlinarith only [hlog_ge1, hn1]
    have hle3 : (n : ℝ) * (n : ℝ) ^ (Real.log (n : ℝ)) ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (Real.log (n : ℝ)) := by
      exact mul_le_mul_of_nonneg_right hn_le_n2 (by positivity)
    have hexp_nn : 0 ≤ Real.exp (-E0) := Real.exp_nonneg _
    have hbound : prodProb pv (Bad 0) + prodProb pv (Bad 1) + prodProb pv (Bad 2) +
        prodProb pv (Bad 3) + prodProb pv (Bad 4) + prodProb pv (Bad 5) +
        prodProb pv (Bad 6) + prodProb pv (Bad 7) + prodProb pv (Bad 8) +
        prodProb pv (Bad 9) ≤
        37 * (n : ℝ) ^ 2 * (n : ℝ) ^ (Real.log (n : ℝ)) * Real.exp (-E0) := by
      calc prodProb pv (Bad 0) + prodProb pv (Bad 1) + prodProb pv (Bad 2) +
            prodProb pv (Bad 3) + prodProb pv (Bad 4) + prodProb pv (Bad 5) +
            prodProb pv (Bad 6) + prodProb pv (Bad 7) + prodProb pv (Bad 8) +
            prodProb pv (Bad 9)
          ≤ (11 * (n : ℝ) + 24 * (n : ℝ) ^ 2 + 2 * (n : ℝ) * (n : ℝ) ^ (Real.log (n : ℝ))) *
              Real.exp (-E0) := by linarith
        _ ≤ (37 * (n : ℝ) ^ 2 * (n : ℝ) ^ (Real.log (n : ℝ))) * Real.exp (-E0) :=
            mul_le_mul_of_nonneg_right (by linarith) hexp_nn
        _ = 37 * (n : ℝ) ^ 2 * (n : ℝ) ^ (Real.log (n : ℝ)) * Real.exp (-E0) := by ring
    have hlt := union_coeff_mul_exp_lt_one hn1 hA hn_ge_A
    have hE0_eq : -E0 = -(A / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by dsimp only [E0]; ring
    rw [hE0_eq] at hbound
    exact lt_of_le_of_lt hbound hlt
  obtain ⟨x, hx⟩ := exists_good_of_sum_prodProb_lt_one hp0 hp1 Finset.univ Bad hsum_lt
  have hg0 : ∀ i : Fin D, ((dumAdd E BV st x i).card : ℝ) ≤
      (4 * β * η + 3 * ε_t * η + 52 * (r : ℝ) ^ 2 * η ^ 2) * (Fintype.card V : ℝ) := fun i => by
    have h := hx 0 (Finset.mem_univ 0); dsimp only [Bad] at h; push_neg at h; exact h i (Finset.mem_univ i)
  have hg1 : ∀ w : V, ((phAdd E BV st x w).card : ℝ) ≤
      (4 * β * η + 3 * ε_t * η + 52 * (r : ℝ) ^ 2 * η ^ 2) * D0 := fun w => by
    have h := hx 1 (Finset.mem_univ 1); dsimp only [Bad] at h; push_neg at h; exact h w (Finset.mem_univ w)
  have hg2 : ∀ i : Fin D, ∀ S ∈ FV,
      |((S \ U_act E BV st x i).card : ℝ) - (1 - η) * ((S \ st.U_cur i).card : ℝ)| ≤
        50 * (r : ℝ) ^ 2 * η ^ 2 * (Fintype.card V : ℝ) := fun i S hS => by
    have h := hx 2 (Finset.mem_univ 2); dsimp only [Bad] at h; push_neg at h
    exact h (i, S) (Finset.mem_product.mpr ⟨Finset.mem_univ i, hS⟩)
  have hg3 : ∀ w : V,
      |(((H_act E BV st x).filter (fun a => w ∈ E a)).card : ℝ) -
        (1 - η) * ((st.H_cur.filter (fun a => w ∈ E a)).card : ℝ)| ≤
        50 * (r : ℝ) ^ 2 * η ^ 2 * D0 := fun w => by
    have h := hx 3 (Finset.mem_univ 3); dsimp only [Bad] at h; push_neg at h; exact h w (Finset.mem_univ w)
  have hg4 : ∀ a ∈ st.H_cur,
      |((L_act E BV st x a).card : ℝ) - prodExp pv (fun y => ((L_act E BV st y a).card : ℝ))| ≤
        30 * (r : ℝ) ^ 2 * η ^ 2 * DtV := fun a ha => by
    have h := hx 4 (Finset.mem_univ 4); dsimp only [Bad] at h; push_neg at h; exact h a ha
  have hg5 : ∀ v : V, ∀ i : Fin D, v ∉ st.U_cur i →
      |((availSetActNoV E BV st x v i).card : ℝ) -
        prodExp pv (fun y => ((availSetActNoV E BV st y v i).card : ℝ))| ≤
        30 * (r : ℝ) ^ 2 * η ^ 2 * DtV := fun v i hv => by
    have h := hx 5 (Finset.mem_univ 5); dsimp only [Bad] at h; push_neg at h
    exact h (v, i) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ v, Finset.mem_univ i⟩, hv⟩)
  have hg6 : ∀ i : Fin D, ((U_act E BV st x i \ (nextState E BV st x).U_cur i).card : ℝ) ≤
      20 * (r : ℝ) ^ 2 * η ^ 2 * (Fintype.card V : ℝ) := fun i => by
    have h := hx 6 (Finset.mem_univ 6); dsimp only [Bad] at h; push_neg at h; exact h i (Finset.mem_univ i)
  have hg7 : ∀ w : V,
      ((((nextState E BV st x).H_cur \ H_act E BV st x).filter (fun a => w ∈ E a)).card : ℝ) ≤
        20 * (r : ℝ) ^ 2 * η ^ 2 * D0 := fun w => by
    have h := hx 7 (Finset.mem_univ 7); dsimp only [Bad] at h; push_neg at h; exact h w (Finset.mem_univ w)
  have hg8 : ∀ a ∈ st.H_cur,
      (((nextState E BV st x).L_cur a \ L_act E BV st x a).card : ℝ) ≤
        20 * (r : ℝ) ^ 2 * η ^ 2 * DtV := fun a ha => by
    have h := hx 8 (Finset.mem_univ 8); dsimp only [Bad] at h; push_neg at h; exact h a ha
  have hg9 : ∀ v : V, ∀ i : Fin D,
      ((availSetNextNoV E BV st x v i \ availSetActNoV E BV st x v i).card : ℝ) ≤
        24 * (r : ℝ) ^ 2 * η ^ 2 * DtV := fun v i => by
    have h := hx 9 (Finset.mem_univ 9); dsimp only [Bad] at h; push_neg at h
    exact h (v, i) (Finset.mem_product.mpr ⟨Finset.mem_univ v, Finset.mem_univ i⟩)
  -- Common analytic inequalities for the 8 invariants
  have h1η_r_ge : (99 / 100 : ℝ) ≤ (1 - η) ^ r := by
    have h1 := one_sub_mul_le_pow hη0.le (by linarith) r
    have h2 := r_mul_η_le ctx
    linarith
  have h1η_r_le1 : (1 - η) ^ r ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h1η_r_nn : 0 ≤ (1 - η) ^ r := by linarith
  have hDt_next_eq : (1 - η) ^ (r * (t + 1)) * D0 = (1 - η) ^ r * DtV := by
    dsimp only [DtV, Dt]
    rw [mul_add, mul_one, pow_add]; ring
  have h2rη_le : 2 * (r : ℝ) * η ≤ (r : ℝ) ^ 2 * η ^ 2 * DtV := by
    have h1 : 2 ≤ η * DtV := by
      rw [mul_comm, ← div_le_iff₀ hη0]; exact hDt_ge_2η
    calc 2 * (r : ℝ) * η = (r : ℝ) * η * 2 := by ring
      _ ≤ (r : ℝ) * η * (η * DtV) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (r : ℝ) * (η ^ 2 * DtV) := by ring
      _ ≤ (r : ℝ) ^ 2 * (η ^ 2 * DtV) := mul_le_mul_of_nonneg_right (by nlinarith only [hr1]) (by positivity)
      _ = (r : ℝ) ^ 2 * η ^ 2 * DtV := by ring
  have hterm_nn : 0 ≤ (r : ℝ) ^ 2 * η ^ 2 * DtV := by positivity
  -- Verify all 8 NibbleInv fields for `nextState E BV st x`
  refine ⟨nextState E BV st x, ?_⟩
  refine {
    list_ub := ?_
    list_lb := ?_
    deg_ub := ?_
    deg_lb := ?_
    pseudo := ?_
    dum_ub := ?_
    rem_deg_ub := ?_
    ph_deg_ub := ?_
  }
  · -- 1. list_ub
    intro a ha_next
    have ha : a ∈ st.H_cur := (Finset.mem_filter.mp ha_next).1
    have hsplit : (((nextState E BV st x).L_cur a).card : ℝ) ≤
        ((L_act E BV st x a).card : ℝ) +
        (((nextState E BV st x).L_cur a \ L_act E BV st x a).card : ℝ) := by
      have hsub : (nextState E BV st x).L_cur a ⊆
          L_act E BV st x a ∪ ((nextState E BV st x).L_cur a \ L_act E BV st x a) := fun i hi => by
        by_cases h : i ∈ L_act E BV st x a
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hdev := (abs_le.mp (hg4 a ha)).2
    have hconf := hg8 a ha
    have hexp_ub := (prodExp_L_act_bounds ctx a ha).2
    have hLp : ((st.L_cur a).card : ℝ) * pAct r η D0 t ε_t ≤ η := listCard_mul_pAct_le ctx a ha
    have hL_ub : ((st.L_cur a).card : ℝ) ≤ (1 + ε_t) * DtV := hinv.list_ub a ha
    have hexp_simp : (1 - η) ^ r * (1 + 2 * (r : ℝ) * pAct r η D0 t ε_t) * ((st.L_cur a).card : ℝ) ≤
        (1 - η) ^ r * (1 + ε_t) * DtV + (r : ℝ) ^ 2 * η ^ 2 * DtV := by
      have h1 : (1 - η) ^ r * (1 + 2 * (r : ℝ) * pAct r η D0 t ε_t) * ((st.L_cur a).card : ℝ) =
          (1 - η) ^ r * ((st.L_cur a).card : ℝ) +
          (1 - η) ^ r * (2 * (r : ℝ)) * (((st.L_cur a).card : ℝ) * pAct r η D0 t ε_t) := by ring
      rw [h1]
      have h2 : (1 - η) ^ r * ((st.L_cur a).card : ℝ) ≤ (1 - η) ^ r * ((1 + ε_t) * DtV) :=
        mul_le_mul_of_nonneg_left hL_ub h1η_r_nn
      have h3 : (1 - η) ^ r * (2 * (r : ℝ)) * (((st.L_cur a).card : ℝ) * pAct r η D0 t ε_t) ≤
          (1 - η) ^ r * (2 * (r : ℝ)) * η :=
        mul_le_mul_of_nonneg_left hLp (by positivity)
      have h4 : (1 - η) ^ r * (2 * (r : ℝ)) * η ≤ 2 * (r : ℝ) * η := by
        nlinarith only [h1η_r_le1, show 0 ≤ 2 * (r : ℝ) * η by positivity]
      linarith
    rw [hDt_next_eq]
    have h51 : 51 * ((r : ℝ) ^ 2 * η ^ 2 * DtV) ≤ 100 * (1 - η) ^ r * ((r : ℝ) ^ 2 * η ^ 2 * DtV) := by
      nlinarith only [h1η_r_ge, hterm_nn]
    linarith
  · -- 2. list_lb
    intro a ha_next
    have ha : a ∈ st.H_cur := (Finset.mem_filter.mp ha_next).1
    have hsub : ((L_act E BV st x a).card : ℝ) ≤ (((nextState E BV st x).L_cur a).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (L_act_subset_L_next E BV st x a)
    have hdev := (abs_le.mp (hg4 a ha)).1
    have hexp_lb := (prodExp_L_act_bounds ctx a ha).1
    have hL_lb : (1 - 2 * β - ε_t) * DtV ≤ ((st.L_cur a).card : ℝ) := hinv.list_lb a ha
    have hmul : (1 - η) ^ r * ((1 - 2 * β - ε_t) * DtV) ≤ (1 - η) ^ r * ((st.L_cur a).card : ℝ) :=
      mul_le_mul_of_nonneg_left hL_lb h1η_r_nn
    rw [hDt_next_eq]
    have h30 : 30 * ((r : ℝ) ^ 2 * η ^ 2 * DtV) ≤ 100 * (1 - η) ^ r * ((r : ℝ) ^ 2 * η ^ 2 * DtV) := by
      nlinarith only [h1η_r_ge, hterm_nn]
    linarith
  · -- 3. deg_ub
    intro i v hv_next
    have hv : v ∉ st.U_cur i := fun h => hv_next (Finset.mem_union_left _ h)
    have hsub1 : (availDeg E (nextState E BV st x).H_cur (nextState E BV st x).L_cur v i : ℝ) ≤
        ((availSetNextNoV E BV st x v i).card : ℝ) := by
      unfold availDeg
      exact_mod_cast Finset.card_le_card (availSetNext_subset_availSetNextNoV E BV st x v i)
    have hsplit : ((availSetNextNoV E BV st x v i).card : ℝ) ≤
        ((availSetActNoV E BV st x v i).card : ℝ) +
        ((availSetNextNoV E BV st x v i \ availSetActNoV E BV st x v i).card : ℝ) := by
      have hsub : availSetNextNoV E BV st x v i ⊆
          availSetActNoV E BV st x v i ∪ (availSetNextNoV E BV st x v i \ availSetActNoV E BV st x v i) :=
        fun a ha => by
          by_cases h : a ∈ availSetActNoV E BV st x v i
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, h⟩)
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hdev := (abs_le.mp (hg5 v i hv)).2
    have hconf := hg9 v i
    have hexp_ub := (prodExp_availSetActNoV_bounds ctx v i).2
    have hdp : (availDeg E st.H_cur st.L_cur v i : ℝ) * pAct r η D0 t ε_t ≤ η :=
      availDeg_mul_pAct_le ctx i v hv
    have hd_ub : (availDeg E st.H_cur st.L_cur v i : ℝ) ≤ (1 + ε_t) * DtV := hinv.deg_ub i v hv
    have hexp_simp : (1 - η) ^ r * (1 + 2 * (r : ℝ) * pAct r η D0 t ε_t) *
          (availDeg E st.H_cur st.L_cur v i : ℝ) ≤
        (1 - η) ^ r * (1 + ε_t) * DtV + (r : ℝ) ^ 2 * η ^ 2 * DtV := by
      have h1 : (1 - η) ^ r * (1 + 2 * (r : ℝ) * pAct r η D0 t ε_t) *
            (availDeg E st.H_cur st.L_cur v i : ℝ) =
          (1 - η) ^ r * (availDeg E st.H_cur st.L_cur v i : ℝ) +
          (1 - η) ^ r * (2 * (r : ℝ)) * ((availDeg E st.H_cur st.L_cur v i : ℝ) * pAct r η D0 t ε_t) := by ring
      rw [h1]
      have h2 : (1 - η) ^ r * (availDeg E st.H_cur st.L_cur v i : ℝ) ≤ (1 - η) ^ r * ((1 + ε_t) * DtV) :=
        mul_le_mul_of_nonneg_left hd_ub h1η_r_nn
      have h3 : (1 - η) ^ r * (2 * (r : ℝ)) * ((availDeg E st.H_cur st.L_cur v i : ℝ) * pAct r η D0 t ε_t) ≤
          (1 - η) ^ r * (2 * (r : ℝ)) * η :=
        mul_le_mul_of_nonneg_left hdp (by positivity)
      have h4 : (1 - η) ^ r * (2 * (r : ℝ)) * η ≤ 2 * (r : ℝ) * η := by
        nlinarith only [h1η_r_le1, show 0 ≤ 2 * (r : ℝ) * η by positivity]
      linarith
    rw [hDt_next_eq]
    have h55 : 55 * ((r : ℝ) ^ 2 * η ^ 2 * DtV) ≤ 100 * (1 - η) ^ r * ((r : ℝ) ^ 2 * η ^ 2 * DtV) := by
      nlinarith only [h1η_r_ge, hterm_nn]
    linarith
  · -- 4. deg_lb
    intro i v hv_next
    have hv : v ∉ st.U_cur i := fun h => hv_next (Finset.mem_union_left _ h)
    have hsub : ((availSetActNoV E BV st x v i).card : ℝ) ≤
        (availDeg E (nextState E BV st x).H_cur (nextState E BV st x).L_cur v i : ℝ) := by
      unfold availDeg
      exact_mod_cast Finset.card_le_card (availSetActNoV_subset_next E BV st x v i hv_next)
    have hdev := (abs_le.mp (hg5 v i hv)).1
    have hexp_lb := (prodExp_availSetActNoV_bounds ctx v i).1
    have hd_lb : (1 - 3 * β - ε_t) * DtV ≤ (availDeg E st.H_cur st.L_cur v i : ℝ) := hinv.deg_lb i v hv
    have hmul : (1 - η) ^ r * ((1 - 3 * β - ε_t) * DtV) ≤
        (1 - η) ^ r * (availDeg E st.H_cur st.L_cur v i : ℝ) :=
      mul_le_mul_of_nonneg_left hd_lb h1η_r_nn
    rw [hDt_next_eq]
    have h30 : 30 * ((r : ℝ) ^ 2 * η ^ 2 * DtV) ≤ 100 * (1 - η) ^ r * ((r : ℝ) ^ 2 * η ^ 2 * DtV) := by
      nlinarith only [h1η_r_ge, hterm_nn]
    linarith
  · -- 5. pseudo
    intro i S hS
    have hsub_act : S \ U_act E BV st x i ⊆ S \ (nextState E BV st x).U_cur i :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (U_next_subset_U_act E BV st x i)
    have hdiff_sub : (S \ (nextState E BV st x).U_cur i) \ (S \ U_act E BV st x i) ⊆
        U_act E BV st x i \ (nextState E BV st x).U_cur i := by
      intro u hu
      rcases Finset.mem_sdiff.mp hu with ⟨hu1, hu2⟩
      rcases Finset.mem_sdiff.mp hu1 with ⟨huS, huNotNext⟩
      have huAct : u ∈ U_act E BV st x i := by
        by_contra hnot
        exact hu2 (Finset.mem_sdiff.mpr ⟨huS, hnot⟩)
      exact Finset.mem_sdiff.mpr ⟨huAct, huNotNext⟩
    have hdiff_abs : |((S \ (nextState E BV st x).U_cur i).card : ℝ) -
        ((S \ U_act E BV st x i).card : ℝ)| ≤
        ((U_act E BV st x i \ (nextState E BV st x).U_cur i).card : ℝ) := by
      have hge : ((S \ U_act E BV st x i).card : ℝ) ≤ ((S \ (nextState E BV st x).U_cur i).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_act
      have hle : ((S \ (nextState E BV st x).U_cur i).card : ℝ) ≤
          ((S \ U_act E BV st x i).card : ℝ) +
          ((U_act E BV st x i \ (nextState E BV st x).U_cur i).card : ℝ) := by
        have hsub2 : S \ (nextState E BV st x).U_cur i ⊆
            (S \ U_act E BV st x i) ∪ (U_act E BV st x i \ (nextState E BV st x).U_cur i) := fun u hu => by
          by_cases h : u ∈ S \ U_act E BV st x i
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (hdiff_sub (Finset.mem_sdiff.mpr ⟨hu, h⟩))
        exact_mod_cast le_trans (Finset.card_le_card hsub2) (Finset.card_union_le _ _)
      rw [abs_of_nonneg (by linarith)]; linarith
    have h1 := le_trans hdiff_abs (hg6 i)
    have h2 := hg2 i S hS
    have h3 : |(1 - η) * ((S \ st.U_cur i).card : ℝ) - (1 - η) ^ (t + 1) * ((S \ BV i).card : ℝ)| ≤
        ε_t * (Fintype.card V : ℝ) := by
      have heq : (1 - η) * ((S \ st.U_cur i).card : ℝ) - (1 - η) ^ (t + 1) * ((S \ BV i).card : ℝ) =
          (1 - η) * (((S \ st.U_cur i).card : ℝ) - (1 - η) ^ t * ((S \ BV i).card : ℝ)) := by
        rw [pow_succ]; ring
      rw [heq, abs_mul, abs_of_nonneg (by linarith)]
      calc (1 - η) * |((S \ st.U_cur i).card : ℝ) - (1 - η) ^ t * ((S \ BV i).card : ℝ)|
          ≤ (1 - η) * (ε_t * (Fintype.card V : ℝ)) :=
            mul_le_mul_of_nonneg_left (hinv.pseudo i S hS) (by linarith)
        _ ≤ 1 * (ε_t * (Fintype.card V : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε_t * (Fintype.card V : ℝ) := one_mul _
    have htri : |((S \ (nextState E BV st x).U_cur i).card : ℝ) -
          (1 - η) ^ (t + 1) * ((S \ BV i).card : ℝ)| ≤
        |((S \ (nextState E BV st x).U_cur i).card : ℝ) - ((S \ U_act E BV st x i).card : ℝ)| +
        |((S \ U_act E BV st x i).card : ℝ) - (1 - η) * ((S \ st.U_cur i).card : ℝ)| +
        |(1 - η) * ((S \ st.U_cur i).card : ℝ) - (1 - η) ^ (t + 1) * ((S \ BV i).card : ℝ)| := by
      have hA := abs_sub_le ((S \ (nextState E BV st x).U_cur i).card : ℝ)
        ((S \ U_act E BV st x i).card : ℝ) ((1 - η) ^ (t + 1) * ((S \ BV i).card : ℝ))
      have hB := abs_sub_le ((S \ U_act E BV st x i).card : ℝ)
        ((1 - η) * ((S \ st.U_cur i).card : ℝ)) ((1 - η) ^ (t + 1) * ((S \ BV i).card : ℝ))
      linarith
    have hr2η2n : 0 ≤ (r : ℝ) ^ 2 * η ^ 2 * (Fintype.card V : ℝ) := by positivity
    linarith
  · -- 6. dum_ub
    intro i
    have hsub : (nextState E BV st x).U_cur i \ (BV i ∪ idxVerts E ((nextState E BV st x).M_cur i)) ⊆
        (st.U_cur i \ (BV i ∪ idxVerts E (st.M_cur i))) ∪ dumAdd E BV st x i := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvU, hvNotBM⟩
      rcases Finset.mem_union.mp hvU with hvOld | hvAdd
      · apply Finset.mem_union_left
        refine Finset.mem_sdiff.mpr ⟨hvOld, fun hbm => hvNotBM ?_⟩
        rcases Finset.mem_union.mp hbm with hbv | hm
        · exact Finset.mem_union_left _ hbv
        · apply Finset.mem_union_right
          rcases Finset.mem_biUnion.mp hm with ⟨a, ha, hva⟩
          exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_union_left _ ha, hva⟩
      · rcases Finset.mem_union.mp hvAdd with hvMadd | hvDum
        · exfalso; apply hvNotBM; apply Finset.mem_union_right
          rcases Finset.mem_biUnion.mp hvMadd with ⟨a, ha, hva⟩
          exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_union_right _ ha, hva⟩
        · exact Finset.mem_union_right _ hvDum
    have hcard_le : (((nextState E BV st x).U_cur i \
          (BV i ∪ idxVerts E ((nextState E BV st x).M_cur i))).card : ℝ) ≤
        ((st.U_cur i \ (BV i ∪ idxVerts E (st.M_cur i))).card : ℝ) + ((dumAdd E BV st x i).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h1 := hinv.dum_ub i
    have h2 := hg0 i
    have hr2η2n : 0 ≤ (r : ℝ) ^ 2 * η ^ 2 * (Fintype.card V : ℝ) := by positivity
    linarith
  · -- 7. rem_deg_ub
    intro w
    have hsub : ((nextState E BV st x).H_cur).filter (fun a => w ∈ E a) ⊆
        (H_act E BV st x).filter (fun a => w ∈ E a) ∪
        (((nextState E BV st x).H_cur \ H_act E BV st x).filter (fun a => w ∈ E a)) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haH, haw⟩
      by_cases hact : a ∈ H_act E BV st x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hact, haw⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨haH, hact⟩, haw⟩)
    have hsplit : ((((nextState E BV st x).H_cur).filter (fun a => w ∈ E a)).card : ℝ) ≤
        (((H_act E BV st x).filter (fun a => w ∈ E a)).card : ℝ) +
        ((((nextState E BV st x).H_cur \ H_act E BV st x).filter (fun a => w ∈ E a)).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h1 := (abs_le.mp (hg3 w)).2
    have h2 := hg7 w
    have h3 : (1 - η) * ((st.H_cur.filter (fun a => w ∈ E a)).card : ℝ) ≤
        (1 - η) ^ (t + 1) * ((Finset.univ.filter (fun a : Fin m => w ∈ E a)).card : ℝ) + ε_t * D0 := by
      calc (1 - η) * ((st.H_cur.filter (fun a => w ∈ E a)).card : ℝ)
          ≤ (1 - η) * ((1 - η) ^ t * ((Finset.univ.filter (fun a : Fin m => w ∈ E a)).card : ℝ) + ε_t * D0) :=
            mul_le_mul_of_nonneg_left (hinv.rem_deg_ub w) (by linarith)
        _ = (1 - η) ^ (t + 1) * ((Finset.univ.filter (fun a : Fin m => w ∈ E a)).card : ℝ) + (1 - η) * (ε_t * D0) := by
            rw [pow_succ]; ring
        _ ≤ (1 - η) ^ (t + 1) * ((Finset.univ.filter (fun a : Fin m => w ∈ E a)).card : ℝ) + 1 * (ε_t * D0) := by
            nlinarith only [hη0, show 0 ≤ ε_t * D0 by positivity]
        _ = (1 - η) ^ (t + 1) * ((Finset.univ.filter (fun a : Fin m => w ∈ E a)).card : ℝ) + ε_t * D0 := by ring
    have hr2η2D0 : 0 ≤ (r : ℝ) ^ 2 * η ^ 2 * D0 := by positivity
    linarith
  · -- 8. ph_deg_ub
    intro w
    have hsub : ((nextState E BV st x).PhKill).filter (fun a => w ∈ E a) ⊆
        (st.PhKill).filter (fun a => w ∈ E a) ∪ phAdd E BV st x w := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haPh, haw⟩
      rcases Finset.mem_union.mp haPh with haOld | haNew
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haOld, haw⟩)
      · rcases Finset.mem_filter.mp haNew with ⟨haH, hph, _⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haH, haw⟩, hph⟩)
    have hcard_le : ((((nextState E BV st x).PhKill).filter (fun a => w ∈ E a)).card : ℝ) ≤
        (((st.PhKill).filter (fun a => w ∈ E a)).card : ℝ) + ((phAdd E BV st x w).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h1 := hinv.ph_deg_ub w
    have h2 := hg1 w
    have hr2η2D0 : 0 ≤ (r : ℝ) ^ 2 * η ^ 2 * D0 := by positivity
    linarith

end ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepMain
