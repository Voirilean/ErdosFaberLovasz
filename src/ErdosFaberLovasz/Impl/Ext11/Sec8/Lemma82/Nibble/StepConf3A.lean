import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepModel
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepAct
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepActConc
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf1
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf2

/-!
# Conflict Tail Bounds (Part 3A: C4 Part A) for the Rödl Nibble Step

Defines `availSetNextNoV` and proves Part A of **(C4)**:
exponential upper tail on `|{a ∈ c4Evi v i : a ∈ (nextState x).H_cur \ H_act x}|`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf3A

open scoped BigOperators
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepModel
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepAct
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepActConc
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf1
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf2

section AvailNextNoV

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

/-- Available edges at `(v, i)` in `nextState x`, ignoring whether `v` itself is covered. -/
noncomputable def availSetNextNoV (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (x : Fin (Fintype.card (Coord V m D)) → Bool)
    (v : V) (i : Fin D) : Finset (Fin m) :=
  (st.H_cur.filter (fun a => v ∈ E a ∧ i ∈ st.L_cur a)).filter
    (fun a => a ∈ (nextState E BV st x).H_cur ∧
      Disjoint (E a \ {v}) ((nextState E BV st x).U_cur i) ∧
      thinB x a i = false)

/-- When `v ∉ (nextState x).U_cur i`, the next available edges at `(v, i)` lie in `availSetNextNoV`. -/
lemma availSetNext_subset_availSetNextNoV (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (x : Fin (Fintype.card (Coord V m D)) → Bool)
    (v : V) (i : Fin D) :
    (nextState E BV st x).H_cur.filter (fun a => v ∈ E a ∧ i ∈ (nextState E BV st x).L_cur a) ⊆
      availSetNextNoV E BV st x v i := by
  intro a ha
  rcases Finset.mem_filter.mp ha with ⟨haH_next, hva, hiL_next⟩
  have haH : a ∈ st.H_cur := (Finset.mem_filter.mp haH_next).1
  have hiL_next' := Finset.mem_filter.mp hiL_next
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haH, hva, hiL_next'.1⟩,
    haH_next, hiL_next'.2.1.mono_left Finset.sdiff_subset, hiL_next'.2.2⟩

/-- Current available edges at `(v, i)`. -/
def c4Evi (E : Fin m → Finset V) {BV : Fin D → Finset V}
    (st : NibbleState E BV) (v : V) (i : Fin D) : Finset (Fin m) :=
  st.H_cur.filter (fun a => v ∈ E a ∧ i ∈ st.L_cur a)

lemma c4_Evi_card_le {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) :
    ((c4Evi E st v i).card : ℝ) ≤ (21 / 20 : ℝ) * Dt r η D0 t := by
  have hDt_pos : 0 < Dt r η D0 t := by unfold Dt; linarith [ctx.hDt_ge1]
  by_cases hv : v ∈ st.U_cur i
  · have hemp : c4Evi E st v i = ∅ := by
      rw [Finset.eq_empty_iff_forall_not_mem]
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haH, hva, hia⟩
      exact Finset.disjoint_left.mp (st.hListDisj a haH i hia) hva hv
    rw [hemp]; simp; positivity
  · have hub := ctx.hinv.deg_ub i v hv
    have hε := ctx.hε_ub
    change ((c4Evi E st v i).card : ℝ) ≤ (1 + ε_t) * Dt r η D0 t at hub
    nlinarith

lemma c4_sum_Sa_le {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) :
    ∑ a ∈ c4Evi E st v i, ∑ _j ∈ st.L_cur a, pAct r η D0 t ε_t ≤
      (21 / 20 : ℝ) * η * Dt r η D0 t := by
  calc ∑ a ∈ c4Evi E st v i, ∑ _j ∈ st.L_cur a, pAct r η D0 t ε_t
      = ∑ a ∈ c4Evi E st v i, ((st.L_cur a).card : ℝ) * pAct r η D0 t ε_t :=
        Finset.sum_congr rfl fun a _ => by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _a ∈ c4Evi E st v i, η :=
        Finset.sum_le_sum fun a ha => listCard_mul_pAct_le ctx a (Finset.mem_filter.mp ha).1
    _ = ((c4Evi E st v i).card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((21 / 20 : ℝ) * Dt r η D0 t) * η :=
        mul_le_mul_of_nonneg_right (c4_Evi_card_le ctx v i) ctx.hη0.le
    _ = (21 / 20 : ℝ) * η * Dt r η D0 t := by ring

end AvailNextNoV

section ConfC4PartA

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

private noncomputable def c4Na (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (x : Fin (Fintype.card (Coord V m D)) → Bool) (a : Fin m) : ℕ :=
  ((st.L_cur a).filter (fun j => actOn E BV st x a j)).card

private noncomputable def c4Ej (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (v : V) (i : Fin D)
    (x : Fin (Fintype.card (Coord V m D)) → Bool) (j : Fin D) : ℕ :=
  ((c4Evi E st v i).filter (fun a => actOn E BV st x a j)).card

private noncomputable def c4FA1 (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (v : V) (i : Fin D)
    (x : Fin (Fintype.card (Coord V m D)) → Bool) : ℝ :=
  (((c4Evi E st v i).filter (fun a => 2 ≤ c4Na E BV st x a)).card : ℝ)

private noncomputable def c4FA2 (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (v : V) (i : Fin D)
    (x : Fin (Fintype.card (Coord V m D)) → Bool) : ℝ :=
  ∑ j : Fin D, h2 (c4Ej E BV st v i x j)

private noncomputable def c4FA3 (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (v : V) (i : Fin D)
    (x : Fin (Fintype.card (Coord V m D)) → Bool) : ℝ :=
  ((((c4Evi E st v i) ×ˢ (Finset.univ : Finset (Fin D))).filter (fun aj =>
    actOn E BV st x aj.1 aj.2 ∧ c4Ej E BV st v i x aj.2 ≤ 1 ∧
    ∃ c ∈ st.H_cur \ c4Evi E st v i, (E aj.1 ∩ E c).Nonempty ∧ actOn E BV st x c aj.2)).card : ℝ)

private def c4SaPairs (E : Fin m → Finset V) {BV : Fin D → Finset V}
    (st : NibbleState E BV) (v : V) (i : Fin D) : Finset (Fin m × Fin D) :=
  ((c4Evi E st v i) ×ˢ (Finset.univ : Finset (Fin D))).filter (fun aj => aj.2 ∈ st.L_cur aj.1)

private noncomputable def c4Sa (E : Fin m → Finset V) {BV : Fin D → Finset V}
    (st : NibbleState E BV) (v : V) (i : Fin D) : Finset (Fin (Fintype.card (Coord V m D))) :=
  (c4SaPairs E st v i).image (fun aj => coordEquivFin V m D (.act aj.1 aj.2))

set_option maxHeartbeats 800000 in
private lemma c4_fa1_bound {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => c4FA1 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t) ≤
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
  have hμ1 : prodExp pv (c4FA1 E BV st v i) ≤ (21 / 20 : ℝ) * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
    have hf_eq : ∀ x, c4FA1 E BV st v i x =
        ∑ a ∈ c4Evi E st v i, (if 2 ≤ c4Na E BV st x a then (1 : ℝ) else 0) := by
      intro x; unfold c4FA1; rw [Finset.card_filter]; simp
    have hμ_le : prodExp pv (c4FA1 E BV st v i) ≤
        ∑ a ∈ c4Evi E st v i, prodExp pv (fun x => h2 (c4Na E BV st x a)) := by
      rw [show prodExp pv (c4FA1 E BV st v i) = prodExp pv (fun x => ∑ a ∈ c4Evi E st v i,
          if 2 ≤ c4Na E BV st x a then (1 : ℝ) else 0) by congr 1; ext x; exact hf_eq x,
        prodExp_sum pv (c4Evi E st v i)]
      refine Finset.sum_le_sum fun a _ => prodExp_mono hp0 hp1 fun x => ?_
      unfold h2; split_ifs with h
      · exact_mod_cast le_trans (by norm_num : 1 ≤ 2) h
      · exact le_rfl
    have hterm : ∀ a ∈ c4Evi E st v i, prodExp pv (fun x => h2 (c4Na E BV st x a)) ≤ η ^ 2 := by
      intro a haE
      have haH : a ∈ st.H_cur := (Finset.mem_filter.mp haE).1
      let Sa := (st.L_cur a).image (fun j => coordEquivFin V m D (.act a j))
      have hinj : Function.Injective (fun j : Fin D => coordEquivFin V m D (.act a j)) := by
        intro j1 j2 h; have := (coordEquivFin V m D).injective h; injection this
      have hcard_eq : ∀ x, c4Na E BV st x a = (Sa.filter (fun k => x k = true)).card := by
        intro x; unfold c4Na; dsimp only [Sa]
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
        congr 1; ext j; simp [actOn, actB, haH]
      have h1 := prodExp_h2_le hp0 hp1 Sa
      have heq_f : (fun x => h2 (c4Na E BV st x a)) =
          (fun x => h2 ((Sa.filter (fun k => x k = true)).card)) := by
        ext x; rw [hcard_eq x]
      rw [heq_f]
      refine le_trans h1 ?_
      have hsum_eq : ∑ k ∈ Sa, pv k = ((st.L_cur a).card : ℝ) * p := by
        dsimp only [Sa]
        rw [Finset.sum_image (fun j1 _ j2 _ h => hinj h)]
        trans ∑ _j ∈ st.L_cur a, p
        · refine Finset.sum_congr rfl fun j hjL => ?_
          dsimp only [pv]; rw [pVec_apply]; simp [pCoordOf, haH, hjL, p]
        · rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pAct_pos ctx).le)
        (listCard_mul_pAct_le ctx a haH) 2
    calc prodExp pv (c4FA1 E BV st v i)
        ≤ ∑ a ∈ c4Evi E st v i, prodExp pv (fun x => h2 (c4Na E BV st x a)) := hμ_le
      _ ≤ ∑ _a ∈ c4Evi E st v i, η ^ 2 := Finset.sum_le_sum hterm
      _ = ((c4Evi E st v i).card : ℝ) * η ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((21 / 20 : ℝ) * DtV) * η ^ 2 :=
          mul_le_mul_of_nonneg_right (c4_Evi_card_le ctx v i) (sq_nonneg η)
      _ ≤ (21 / 20 : ℝ) * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
          have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr1
          nlinarith [show 0 ≤ η ^ 2 * DtV by positivity]
  let c1 : Coord V m D → ℝ := fun u =>
    match u with
    | .act a j => if a ∈ c4Evi E st v i ∧ j ∈ st.L_cur a then 1 else 0
    | _ => 0
  have hc1_le : ∀ u, c1 u ≤ 1 := fun u => by
    cases u with
    | act a j => simp only [c1]; split_ifs <;> norm_num
    | _ => simp only [c1]; norm_num
  have hlip1 : ∀ x u, |c4FA1 E BV st v i (Function.update x (coordEquivFin V m D u) true) -
      c4FA1 E BV st v i (Function.update x (coordEquivFin V m D u) false)| ≤ c1 u := by
    intro x u
    cases u with
    | act a j =>
      by_cases hcond : a ∈ c4Evi E st v i ∧ j ∈ st.L_cur a
      · simp only [c1, hcond, ↓reduceIte]
        unfold c4FA1
        refine le_trans (abs_card_sub_le _ _ ({a} : Finset (Fin m)) ?_ ?_) (by simp)
        · intro e he
          rcases Finset.mem_sdiff.mp he with ⟨h1, h2'⟩
          by_contra hne
          have hea : e ≠ a := fun h => hne (Finset.mem_singleton.mpr h)
          have hna_eq : c4Na E BV st (Function.update x (coordEquivFin V m D (.act a j)) true) e =
              c4Na E BV st (Function.update x (coordEquivFin V m D (.act a j)) false) e := by
            unfold c4Na; congr 1
            refine Finset.filter_congr fun k _ => ?_
            have hne_c : coordEquivFin V m D (.act e k) ≠ coordEquivFin V m D (.act a j) := by
              intro h; exact hea (by injection ((coordEquivFin V m D).injective h))
            simp [actOn, actB, Function.update_of_ne hne_c]
          rcases Finset.mem_filter.mp h1 with ⟨heE, h2le⟩
          rw [hna_eq] at h2le
          exact h2' (Finset.mem_filter.mpr ⟨heE, h2le⟩)
        · intro e he
          rcases Finset.mem_sdiff.mp he with ⟨h1, h2'⟩
          by_contra hne
          have hea : e ≠ a := fun h => hne (Finset.mem_singleton.mpr h)
          have hna_eq : c4Na E BV st (Function.update x (coordEquivFin V m D (.act a j)) true) e =
              c4Na E BV st (Function.update x (coordEquivFin V m D (.act a j)) false) e := by
            unfold c4Na; congr 1
            refine Finset.filter_congr fun k _ => ?_
            have hne_c : coordEquivFin V m D (.act e k) ≠ coordEquivFin V m D (.act a j) := by
              intro h; exact hea (by injection ((coordEquivFin V m D).injective h))
            simp [actOn, actB, Function.update_of_ne hne_c]
          rcases Finset.mem_filter.mp h1 with ⟨heE, h2le⟩
          rw [← hna_eq] at h2le
          exact h2' (Finset.mem_filter.mpr ⟨heE, h2le⟩)
      · simp only [c1, hcond, ↓reduceIte]
        have heq : c4FA1 E BV st v i (Function.update x (coordEquivFin V m D (.act a j)) true) =
            c4FA1 E BV st v i (Function.update x (coordEquivFin V m D (.act a j)) false) := by
          unfold c4FA1; congr 2
          refine Finset.filter_congr fun e heE => ?_
          have hna_eq : c4Na E BV st (Function.update x (coordEquivFin V m D (.act a j)) true) e =
              c4Na E BV st (Function.update x (coordEquivFin V m D (.act a j)) false) e := by
            unfold c4Na; congr 1
            refine Finset.filter_congr fun k hkL => ?_
            by_cases hke : e = a ∧ k = j
            · rcases hke with ⟨rfl, rfl⟩
              exact absurd ⟨heE, hkL⟩ hcond
            · have hne_c : coordEquivFin V m D (.act e k) ≠ coordEquivFin V m D (.act a j) := by
                intro h; have := (coordEquivFin V m D).injective h; injection this with h1 h2'
                exact hke ⟨h1, h2'⟩
              simp [actOn, actB, Function.update_of_ne hne_c]
          rw [hna_eq]
        rw [heq, sub_self, abs_zero]
    | thin a j =>
      simp only [c1]
      have heq : c4FA1 E BV st v i (Function.update x (coordEquivFin V m D (.thin a j)) true) =
          c4FA1 E BV st v i (Function.update x (coordEquivFin V m D (.thin a j)) false) := by
        unfold c4FA1; congr 2
        refine Finset.filter_congr fun e _ => ?_
        have hna_eq : c4Na E BV st (Function.update x (coordEquivFin V m D (.thin a j)) true) e =
            c4Na E BV st (Function.update x (coordEquivFin V m D (.thin a j)) false) e := by
          unfold c4Na; congr 1
          refine Finset.filter_congr fun k _ => ?_
          have hne_c : coordEquivFin V m D (.act e k) ≠ coordEquivFin V m D (.thin a j) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [hna_eq]
      rw [heq, sub_self, abs_zero]
    | dum w j =>
      simp only [c1]
      have heq : c4FA1 E BV st v i (Function.update x (coordEquivFin V m D (.dum w j)) true) =
          c4FA1 E BV st v i (Function.update x (coordEquivFin V m D (.dum w j)) false) := by
        unfold c4FA1; congr 2
        refine Finset.filter_congr fun e _ => ?_
        have hna_eq : c4Na E BV st (Function.update x (coordEquivFin V m D (.dum w j)) true) e =
            c4Na E BV st (Function.update x (coordEquivFin V m D (.dum w j)) false) e := by
          unfold c4Na; congr 1
          refine Finset.filter_congr fun k _ => ?_
          have hne_c : coordEquivFin V m D (.act e k) ≠ coordEquivFin V m D (.dum w j) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [hna_eq]
      rw [heq, sub_self, abs_zero]
    | ph a =>
      simp only [c1]
      have heq : c4FA1 E BV st v i (Function.update x (coordEquivFin V m D (.ph a)) true) =
          c4FA1 E BV st v i (Function.update x (coordEquivFin V m D (.ph a)) false) := by
        unfold c4FA1; congr 2
        refine Finset.filter_congr fun e _ => ?_
        have hna_eq : c4Na E BV st (Function.update x (coordEquivFin V m D (.ph a)) true) e =
            c4Na E BV st (Function.update x (coordEquivFin V m D (.ph a)) false) e := by
          unfold c4Na; congr 1
          refine Finset.filter_congr fun k _ => ?_
          have hne_c : coordEquivFin V m D (.act e k) ≠ coordEquivFin V m D (.ph a) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [hna_eq]
      rw [heq, sub_self, abs_zero]
  have hV1 : ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c1 u) ^ 2 ≤
      (21 / 20 : ℝ) * η * DtV := by
    rw [sum_coord_eq]
    have h0_1 : ∑ a : Fin m, ∑ j : Fin D, pv (coordEquivFin V m D (.thin a j)) *
        (c1 (.thin a j)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c1]
    have h0_2 : ∑ w : V, ∑ j : Fin D, pv (coordEquivFin V m D (.dum w j)) *
        (c1 (.dum w j)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c1]
    have h0_3 : ∑ a : Fin m, pv (coordEquivFin V m D (.ph a)) *
        (c1 (.ph a)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => by simp [c1]
    rw [h0_1, h0_2, h0_3, add_zero, add_zero, add_zero]
    have hEq : (∑ a : Fin m, ∑ j : Fin D, pv (coordEquivFin V m D (.act a j)) *
        (c1 (.act a j)) ^ 2) =
        ∑ a ∈ c4Evi E st v i, ∑ _j ∈ st.L_cur a, p := by
      rw [← Finset.sum_subset (Finset.subset_univ (c4Evi E st v i))]
      · refine Finset.sum_congr rfl fun a haE => ?_
        rw [← Finset.sum_subset (Finset.subset_univ (st.L_cur a))]
        · refine Finset.sum_congr rfl fun j hjL => ?_
          have haH : a ∈ st.H_cur := (Finset.mem_filter.mp haE).1
          dsimp only [pv]; rw [pVec_apply]; simp [c1, haE, hjL, pCoordOf, haH, p]
        · intro j _ hj; simp [c1, hj]
      · intro a _ ha; exact Finset.sum_eq_zero fun j _ => by simp [c1, ha]
    rw [hEq]; exact c4_sum_Sa_le ctx v i
  let t1 := (59 / 20 : ℝ) * (r : ℝ) ^ 2 * η ^ 2 * DtV
  have ht1_pos : 0 < t1 := by positivity
  have hV1_nn : 0 ≤ ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c1 u) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hp0 _) (sq_nonneg _)
  have htail := prodProb_upper_tail_coord_of_bounds hp0 hp1 (c4FA1 E BV st v i) c1 1 hc1_le
    (by norm_num) hlip1 ht1_pos hμ1 hV1 (by linarith)
  refine le_trans (Conc.prodProb_mono hp0 hp1 fun x hx => ?_) (le_trans htail ?_)
  · dsimp only [t1] at *; linarith
  · apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    have hden_pos : 0 < 4 * ((21 / 20 : ℝ) * η * DtV) + 2 * 1 * t1 := by positivity
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    have hden_le : 4 * ((21 / 20 : ℝ) * η * DtV) + 2 * 1 * t1 ≤ 5 * η * DtV := by
      dsimp only [t1]
      have h1 : (r : ℝ) ^ 2 * η ^ 2 * DtV ≤ η * DtV * (1 / 16000) := by
        have : (r : ℝ) ^ 2 * η ^ 2 * DtV = η * DtV * ((r : ℝ) ^ 2 * η) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hη_r2 (by positivity)
      linarith
    have hnum_ge : η ^ 3 * DtV * (5 * η * DtV) ≤ 5 * t1 ^ 2 := by
      dsimp only [t1]
      have hr4 : (1 : ℝ) ≤ (r : ℝ) ^ 4 := one_le_pow₀ hr1
      have hbase : 0 ≤ η ^ 4 * DtV ^ 2 := by positivity
      nlinarith
    nlinarith [show 0 ≤ η ^ 3 * DtV by positivity]

set_option maxHeartbeats 800000 in
private lemma c4_fa2_bound {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => c4FA2 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t) ≤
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
  have hμ2 : prodExp pv (c4FA2 E BV st v i) ≤ (21 / 20 : ℝ) * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
    unfold c4FA2
    rw [prodExp_sum pv Finset.univ]
    have hterm : ∀ j : Fin D, prodExp pv (fun x => h2 (c4Ej E BV st v i x j)) ≤
        (((c4Evi E st v i).filter (fun a => j ∈ st.L_cur a)).card : ℝ) * p * η := by
      intro j
      let Sj := ((c4Evi E st v i).filter (fun a => j ∈ st.L_cur a)).image
        (fun a => coordEquivFin V m D (.act a j))
      have hinj : Function.Injective (fun a : Fin m => coordEquivFin V m D (.act a j)) := by
        intro a1 a2 h; have := (coordEquivFin V m D).injective h; injection this
      have hcard_eq : ∀ x, c4Ej E BV st v i x j = (Sj.filter (fun k => x k = true)).card := by
        intro x; unfold c4Ej; dsimp only [Sj]
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
        congr 1; ext a; simp only [Finset.mem_filter, actOn, actB]
        constructor
        · rintro ⟨haE, _, hjL, hx⟩; exact ⟨⟨haE, hjL⟩, hx⟩
        · rintro ⟨⟨haE, hjL⟩, hx⟩; exact ⟨haE, (Finset.mem_filter.mp haE).1, hjL, hx⟩
      have h1 := prodExp_h2_le hp0 hp1 Sj
      have heq_f : (fun x => h2 (c4Ej E BV st v i x j)) =
          (fun x => h2 ((Sj.filter (fun k => x k = true)).card)) := by
        ext x; rw [hcard_eq x]
      rw [heq_f]
      refine le_trans h1 ?_
      have hsum_eq : ∑ k ∈ Sj, pv k =
          (((c4Evi E st v i).filter (fun a => j ∈ st.L_cur a)).card : ℝ) * p := by
        dsimp only [Sj]
        rw [Finset.sum_image (fun a1 _ a2 _ h => hinj h)]
        trans ∑ _a ∈ (c4Evi E st v i).filter (fun a => j ∈ st.L_cur a), p
        · refine Finset.sum_congr rfl fun a ha => ?_
          rcases Finset.mem_filter.mp ha with ⟨haE, hjL⟩
          dsimp only [pv]; rw [pVec_apply]
          simp [pCoordOf, (Finset.mem_filter.mp haE).1, hjL, p]
        · rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq, sq]
      have hsub : (c4Evi E st v i).filter (fun a => j ∈ st.L_cur a) ⊆
          st.H_cur.filter (fun a => v ∈ E a ∧ j ∈ st.L_cur a) := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haE, hjL⟩
        rcases Finset.mem_filter.mp haE with ⟨haH, hva, _⟩
        exact Finset.mem_filter.mpr ⟨haH, hva, hjL⟩
      have hle_η : (((c4Evi E st v i).filter (fun a => j ∈ st.L_cur a)).card : ℝ) * p ≤ η := by
        have hc : (((c4Evi E st v i).filter (fun a => j ∈ st.L_cur a)).card : ℝ) ≤
            (availDeg E st.H_cur st.L_cur v j : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        exact le_trans (mul_le_mul_of_nonneg_right hc (pAct_pos ctx).le)
          (availDeg_mul_pAct_le_any ctx v j)
      exact mul_le_mul_of_nonneg_left hle_η (mul_nonneg (Nat.cast_nonneg _) (pAct_pos ctx).le)
    calc ∑ j : Fin D, prodExp pv (fun x => h2 (c4Ej E BV st v i x j))
        ≤ ∑ j : Fin D, (((c4Evi E st v i).filter (fun a => j ∈ st.L_cur a)).card : ℝ) * p * η :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j : Fin D, ∑ _a ∈ (c4Evi E st v i).filter (fun a => j ∈ st.L_cur a), p) * η := by
          rw [← Finset.sum_mul]; congr 1
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (∑ a ∈ c4Evi E st v i, ∑ _j ∈ st.L_cur a, p) * η := by
          congr 1
          trans (∑ j : Fin D, ∑ a ∈ c4Evi E st v i, if j ∈ st.L_cur a then p else 0)
          · refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_filter]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => by
              rw [← Finset.sum_filter]
              exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl
      _ ≤ ((21 / 20 : ℝ) * η * DtV) * η :=
          mul_le_mul_of_nonneg_right (c4_sum_Sa_le ctx v i) hη0.le
      _ ≤ (21 / 20 : ℝ) * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
          have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr1
          nlinarith [show 0 ≤ η ^ 2 * DtV by positivity]
  let c2 : Coord V m D → ℝ := fun u =>
    match u with
    | .act a j => if a ∈ c4Evi E st v i ∧ j ∈ st.L_cur a then 2 else 0
    | _ => 0
  have hc2_le : ∀ u, c2 u ≤ 2 := fun u => by
    cases u with
    | act a j => simp only [c2]; split_ifs <;> norm_num
    | _ => simp only [c2]; norm_num
  have hlip2 : ∀ x u, |c4FA2 E BV st v i (Function.update x (coordEquivFin V m D u) true) -
      c4FA2 E BV st v i (Function.update x (coordEquivFin V m D u) false)| ≤ c2 u := by
    intro x u
    cases u with
    | act a j =>
      by_cases hcond : a ∈ c4Evi E st v i ∧ j ∈ st.L_cur a
      · simp only [c2, hcond, ↓reduceIte]
        unfold c4FA2
        rw [← Finset.sum_sub_distrib]
        have hzero : ∀ k ∈ (Finset.univ : Finset (Fin D)), k ≠ j →
            h2 (c4Ej E BV st v i (Function.update x (coordEquivFin V m D (.act a j)) true) k) -
            h2 (c4Ej E BV st v i (Function.update x (coordEquivFin V m D (.act a j)) false) k) = 0 := by
          intro k _ hkj
          have heq : c4Ej E BV st v i (Function.update x (coordEquivFin V m D (.act a j)) true) k =
              c4Ej E BV st v i (Function.update x (coordEquivFin V m D (.act a j)) false) k := by
            unfold c4Ej; congr 1
            refine Finset.filter_congr fun e _ => ?_
            have hne_c : coordEquivFin V m D (.act e k) ≠ coordEquivFin V m D (.act a j) := by
              intro h; exact hkj (by injection ((coordEquivFin V m D).injective h))
            simp [actOn, actB, Function.update_of_ne hne_c]
          rw [heq, sub_self]
        rw [Finset.sum_eq_single j hzero (fun h => absurd (Finset.mem_univ j) h)]
        apply h2_abs_sub_le_two
        let xT := Function.update x (coordEquivFin V m D (.act a j)) true
        let xF := Function.update x (coordEquivFin V m D (.act a j)) false
        have hsub1 : (c4Evi E st v i).filter (fun e => actOn E BV st xT e j) ⊆
            insert a ((c4Evi E st v i).filter (fun e => actOn E BV st xF e j)) := by
          intro e he
          by_cases hea : e = a
          · subst hea; exact Finset.mem_insert_self _ _
          · rcases Finset.mem_filter.mp he with ⟨heE, heT⟩
            have hne_c : coordEquivFin V m D (.act e j) ≠ coordEquivFin V m D (.act a j) := by
              intro h; exact hea (by injection ((coordEquivFin V m D).injective h))
            refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨heE, ?_⟩)
            simpa [xT, xF, actOn, actB, Function.update_of_ne hne_c] using heT
        have hsub2 : (c4Evi E st v i).filter (fun e => actOn E BV st xF e j) ⊆
            insert a ((c4Evi E st v i).filter (fun e => actOn E BV st xT e j)) := by
          intro e he
          by_cases hea : e = a
          · subst hea; exact Finset.mem_insert_self _ _
          · rcases Finset.mem_filter.mp he with ⟨heE, heF⟩
            have hne_c : coordEquivFin V m D (.act e j) ≠ coordEquivFin V m D (.act a j) := by
              intro h; exact hea (by injection ((coordEquivFin V m D).injective h))
            refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨heE, ?_⟩)
            simpa [xT, xF, actOn, actB, Function.update_of_ne hne_c] using heF
        exact ⟨le_trans (Finset.card_le_card hsub1) (Finset.card_insert_le _ _),
               le_trans (Finset.card_le_card hsub2) (Finset.card_insert_le _ _)⟩
      · simp only [c2, hcond, ↓reduceIte]
        have heq : c4FA2 E BV st v i (Function.update x (coordEquivFin V m D (.act a j)) true) =
            c4FA2 E BV st v i (Function.update x (coordEquivFin V m D (.act a j)) false) := by
          unfold c4FA2; refine Finset.sum_congr rfl fun k _ => ?_
          congr 1; unfold c4Ej; congr 1
          refine Finset.filter_congr fun e heE => ?_
          by_cases hke : e = a ∧ k = j
          · rcases hke with ⟨rfl, rfl⟩
            have hnotL : k ∉ st.L_cur e := fun h => hcond ⟨heE, h⟩
            simp [actOn, hnotL]
          · have hne_c : coordEquivFin V m D (.act e k) ≠ coordEquivFin V m D (.act a j) := by
              intro h; have := (coordEquivFin V m D).injective h; injection this with h1 h2'
              exact hke ⟨h1, h2'⟩
            simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
    | thin a j =>
      simp only [c2]
      have heq : c4FA2 E BV st v i (Function.update x (coordEquivFin V m D (.thin a j)) true) =
          c4FA2 E BV st v i (Function.update x (coordEquivFin V m D (.thin a j)) false) := by
        unfold c4FA2; refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; unfold c4Ej; congr 1
        refine Finset.filter_congr fun e _ => ?_
        have hne_c : coordEquivFin V m D (.act e k) ≠ coordEquivFin V m D (.thin a j) := by
          intro h; exact nomatch (coordEquivFin V m D).injective h
        simp [actOn, actB, Function.update_of_ne hne_c]
      rw [heq, sub_self, abs_zero]
    | dum w j =>
      simp only [c2]
      have heq : c4FA2 E BV st v i (Function.update x (coordEquivFin V m D (.dum w j)) true) =
          c4FA2 E BV st v i (Function.update x (coordEquivFin V m D (.dum w j)) false) := by
        unfold c4FA2; refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; unfold c4Ej; congr 1
        refine Finset.filter_congr fun e _ => ?_
        have hne_c : coordEquivFin V m D (.act e k) ≠ coordEquivFin V m D (.dum w j) := by
          intro h; exact nomatch (coordEquivFin V m D).injective h
        simp [actOn, actB, Function.update_of_ne hne_c]
      rw [heq, sub_self, abs_zero]
    | ph a =>
      simp only [c2]
      have heq : c4FA2 E BV st v i (Function.update x (coordEquivFin V m D (.ph a)) true) =
          c4FA2 E BV st v i (Function.update x (coordEquivFin V m D (.ph a)) false) := by
        unfold c4FA2; refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; unfold c4Ej; congr 1
        refine Finset.filter_congr fun e _ => ?_
        have hne_c : coordEquivFin V m D (.act e k) ≠ coordEquivFin V m D (.ph a) := by
          intro h; exact nomatch (coordEquivFin V m D).injective h
        simp [actOn, actB, Function.update_of_ne hne_c]
      rw [heq, sub_self, abs_zero]
  have hV2 : ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c2 u) ^ 2 ≤
      (21 / 5 : ℝ) * η * DtV := by
    rw [sum_coord_eq]
    have h0_1 : ∑ a : Fin m, ∑ j : Fin D, pv (coordEquivFin V m D (.thin a j)) *
        (c2 (.thin a j)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c2]
    have h0_2 : ∑ w : V, ∑ j : Fin D, pv (coordEquivFin V m D (.dum w j)) *
        (c2 (.dum w j)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c2]
    have h0_3 : ∑ a : Fin m, pv (coordEquivFin V m D (.ph a)) *
        (c2 (.ph a)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => by simp [c2]
    rw [h0_1, h0_2, h0_3, add_zero, add_zero, add_zero]
    have hEq : (∑ a : Fin m, ∑ j : Fin D, pv (coordEquivFin V m D (.act a j)) *
        (c2 (.act a j)) ^ 2) =
        4 * (∑ a ∈ c4Evi E st v i, ∑ _j ∈ st.L_cur a, p) := by
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (c4Evi E st v i))]
      · refine Finset.sum_congr rfl fun a haE => ?_
        rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (st.L_cur a))]
        · refine Finset.sum_congr rfl fun j hjL => ?_
          have haH : a ∈ st.H_cur := (Finset.mem_filter.mp haE).1
          dsimp only [pv]; rw [pVec_apply]; simp [c2, haE, hjL, pCoordOf, haH, p]; ring
        · intro j _ hj; simp [c2, hj]
      · intro a _ ha; exact Finset.sum_eq_zero fun j _ => by simp [c2, ha]
    rw [hEq]; linarith [c4_sum_Sa_le ctx v i]
  let t2 := (59 / 20 : ℝ) * (r : ℝ) ^ 2 * η ^ 2 * DtV
  have ht2_pos : 0 < t2 := by positivity
  have hV2_nn : 0 ≤ ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c2 u) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hp0 _) (sq_nonneg _)
  have htail := prodProb_upper_tail_coord_of_bounds hp0 hp1 (c4FA2 E BV st v i) c2 2 hc2_le
    (by norm_num) hlip2 ht2_pos hμ2 hV2 (by linarith)
  refine le_trans (Conc.prodProb_mono hp0 hp1 fun x hx => ?_) (le_trans htail ?_)
  · dsimp only [t2] at *; linarith
  · apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    have hden_pos : 0 < 4 * ((21 / 5 : ℝ) * η * DtV) + 2 * 2 * t2 := by positivity
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    have hden_le : 4 * ((21 / 5 : ℝ) * η * DtV) + 2 * 2 * t2 ≤ 17 * η * DtV := by
      dsimp only [t2]
      have h1 : (r : ℝ) ^ 2 * η ^ 2 * DtV ≤ η * DtV * (1 / 16000) := by
        have : (r : ℝ) ^ 2 * η ^ 2 * DtV = η * DtV * ((r : ℝ) ^ 2 * η) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hη_r2 (by positivity)
      linarith
    have hnum_ge : η ^ 3 * DtV * (17 * η * DtV) ≤ 5 * t2 ^ 2 := by
      dsimp only [t2]
      have hr4 : (1 : ℝ) ≤ (r : ℝ) ^ 4 := one_le_pow₀ hr1
      have hbase : 0 ≤ η ^ 4 * DtV ^ 2 := by positivity
      nlinarith
    nlinarith [show 0 ≤ η ^ 3 * DtV by positivity]

private lemma c4_notGoodA_bound {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => ¬ ((((c4Sa E st v i).filter (fun k => x k = true)).card : ℝ) ≤
        2 * η * Dt r η D0 t)) ≤
      Real.exp (-(η ^ 3 * Dt r η D0 t / 5)) := by
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  let p := pAct r η D0 t ε_t
  let DtV := Dt r η D0 t
  have hp0 : ∀ k, 0 ≤ pv k := pVec_nonneg ctx
  have hp1 : ∀ k, pv k ≤ 1 := pVec_le_one ctx
  have hη0 : 0 < η := ctx.hη0
  have hη_le : η ≤ 1 / 16000 := η_le_inv_16000 ctx
  have hDt_pos : 0 < DtV := by dsimp only [DtV, Dt]; linarith [ctx.hDt_ge1]
  have hinj_Sa : Function.Injective (fun aj : Fin m × Fin D =>
      coordEquivFin V m D (.act aj.1 aj.2)) := by
    intro aj1 aj2 h; have := (coordEquivFin V m D).injective h
    injection this with h1 h2'; exact Prod.ext h1 h2'
  have hsum_Sa : ∑ k ∈ c4Sa E st v i, pv k ≤ (21 / 20 : ℝ) * η * DtV := by
    unfold c4Sa
    rw [Finset.sum_image (fun aj1 _ aj2 _ h => hinj_Sa h)]
    have hEq : ∑ aj ∈ c4SaPairs E st v i, pv (coordEquivFin V m D (.act aj.1 aj.2)) =
        ∑ a ∈ c4Evi E st v i, ∑ _j ∈ st.L_cur a, p := by
      unfold c4SaPairs
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a haE => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp) fun j hj => ?_
      have hjL : j ∈ st.L_cur a := hj
      dsimp only [pv]; rw [pVec_apply]; simp [pCoordOf, (Finset.mem_filter.mp haE).1, hjL, p]
    rw [hEq]; exact c4_sum_Sa_le ctx v i
  let ta := 2 * η * DtV - ∑ k ∈ c4Sa E st v i, pv k
  have hta_ge : (19 / 20 : ℝ) * η * DtV ≤ ta := by dsimp only [ta]; linarith
  have hta_pos : 0 < ta := lt_of_lt_of_le (by positivity) hta_ge
  have htail := prodProb_card_upper_tail pv hp0 hp1 (c4Sa E st v i) ta hta_pos
  have hmono : prodProb pv (fun x => ¬ ((((c4Sa E st v i).filter (fun k => x k = true)).card : ℝ) ≤
        2 * η * DtV)) ≤
      prodProb pv (fun x => (((c4Sa E st v i).filter (fun k => x k = true)).card : ℝ) -
        ∑ k ∈ c4Sa E st v i, pv k > ta) := by
    refine Conc.prodProb_mono hp0 hp1 fun x hx => ?_
    push_neg at hx; dsimp only [ta]; linarith
  refine le_trans hmono (le_trans htail ?_)
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_le_neg_iff]
  have hden_pos : 0 < 4 * (∑ k ∈ c4Sa E st v i, pv k) + 2 * ta := by
    have : 0 ≤ ∑ k ∈ c4Sa E st v i, pv k := Finset.sum_nonneg fun k _ => hp0 k
    linarith
  rw [div_le_div_iff₀ (by norm_num) hden_pos]
  have hden_le : 4 * (∑ k ∈ c4Sa E st v i, pv k) + 2 * ta ≤ 7 * η * DtV := by
    dsimp only [ta]; linarith [show 0 ≤ η * DtV by positivity]
  have hnum_ge : η ^ 3 * DtV * (7 * η * DtV) ≤ 5 * ta ^ 2 := by
    dsimp only [ta]
    have hη2 : η ^ 2 ≤ 1 / 16000 := by nlinarith
    have hbase : 0 ≤ η ^ 2 * DtV ^ 2 := by positivity
    nlinarith
  nlinarith [show 0 ≤ η ^ 3 * DtV by positivity]

set_option maxHeartbeats 800000 in
private lemma c4_fa3_bound {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => (((c4Sa E st v i).filter (fun k => x k = true)).card : ℝ) ≤
        2 * η * Dt r η D0 t ∧
        c4FA3 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t) ≤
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
  have hinj_Sa : Function.Injective (fun aj : Fin m × Fin D =>
      coordEquivFin V m D (.act aj.1 aj.2)) := by
    intro aj1 aj2 h; have := (coordEquivFin V m D).injective h
    injection this with h1 h2'; exact Prod.ext h1 h2'
  let GoodA : (Fin (Fintype.card (Coord V m D)) → Bool) → Prop :=
    fun x0 => (((c4Sa E st v i).filter (fun k => x0 k = true)).card : ℝ) ≤ 2 * η * DtV
  refine prodProb_good_and_bad_le hp0 hp1 (c4Sa E st v i) GoodA
    (fun x => c4FA3 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
    (fun x y hxy => by
      have hfilt : (c4Sa E st v i).filter (fun k => x k = true) =
          (c4Sa E st v i).filter (fun k => y k = true) :=
        Finset.filter_congr fun k hk => by rw [hxy k hk]
      dsimp only [GoodA]; rw [hfilt])
    (Real.exp_nonneg _) ?_
  · intro x0 hgood
    let pc := pCond pv (c4Sa E st v i) x0
    have hpc0 : ∀ k, 0 ≤ pc k := pCond_nonneg hp0 (c4Sa E st v i) x0
    have hpc1 : ∀ k, pc k ≤ 1 := pCond_le_one hp1 (c4Sa E st v i) x0
    let P0 : Finset (Fin m × Fin D) :=
      (c4SaPairs E st v i).filter (fun aj => actB x0 aj.1 aj.2 = true)
    have hP0_le : (P0.card : ℝ) ≤ 2 * η * DtV := by
      have heq : P0.card = ((c4Sa E st v i).filter (fun k => x0 k = true)).card := by
        unfold c4Sa; dsimp only [P0]
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj_Sa]; congr 1
      rw [heq]; exact hgood
    let P0v : Finset (Fin m × Fin D) := P0.filter (fun aj => c4Ej E BV st v i x0 aj.2 ≤ 1)
    have hP0v_le : (P0v.card : ℝ) ≤ 2 * η * DtV :=
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hP0_le
    have hP0v_uniq : ∀ a1 a2 j, (a1, j) ∈ P0v → (a2, j) ∈ P0v → a1 = a2 := by
      intro a1 a2 j h1 h2'
      by_contra hne
      have hej1 := (Finset.mem_filter.mp h1).2
      have h1' := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
      have h2'' := Finset.mem_filter.mp (Finset.mem_filter.mp h2').1
      have h1p := Finset.mem_filter.mp h1'.1
      have h2p := Finset.mem_filter.mp h2''.1
      have ha1E := (Finset.mem_product.mp h1p.1).1
      have ha2E := (Finset.mem_product.mp h2p.1).1
      have hpair : ({a1, a2} : Finset (Fin m)) ⊆ (c4Evi E st v i).filter (fun e => actOn E BV st x0 e j) := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨ha1E, (Finset.mem_filter.mp ha1E).1, h1p.2, h1'.2⟩
        · exact Finset.mem_filter.mpr ⟨ha2E, (Finset.mem_filter.mp ha2E).1, h2p.2, h2''.2⟩
      have h2le : 2 ≤ c4Ej E BV st v i x0 j := by
        calc 2 = ({a1, a2} : Finset (Fin m)).card := (Finset.card_pair hne).symm
          _ ≤ c4Ej E BV st v i x0 j := Finset.card_le_card hpair
      dsimp only at hej1
      omega
    let g3 : (Fin (Fintype.card (Coord V m D)) → Bool) → ℝ := fun x =>
      ((P0v.filter (fun aj =>
        ∃ c ∈ st.H_cur \ c4Evi E st v i, (E aj.1 ∩ E c).Nonempty ∧ actOn E BV st x c aj.2)).card : ℝ)
    have heq_prob : prodProb pc (fun x => c4FA3 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) =
        prodProb pc (fun x => g3 x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) := by
      refine prodProb_congr_of_pCond hp0 hp1 (c4Sa E st v i) x0 fun x hxS => ?_
      have hact_eq : ∀ a ∈ c4Evi E st v i, ∀ j : Fin D,
          actOn E BV st x a j ↔ actOn E BV st x0 a j := by
        intro a haE j
        by_cases hajL : j ∈ st.L_cur a
        · have hk : coordEquivFin V m D (.act a j) ∈ c4Sa E st v i :=
            Finset.mem_image.mpr ⟨(a, j),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haE, Finset.mem_univ j⟩, hajL⟩, rfl⟩
          simp [actOn, actB, hxS _ hk]
        · simp [actOn, hajL]
      have hej_eq : ∀ j : Fin D, c4Ej E BV st v i x j = c4Ej E BV st v i x0 j := by
        intro j; unfold c4Ej; congr 1
        refine Finset.filter_congr fun a haE => hact_eq a haE j
      have hf3_eq : c4FA3 E BV st v i x = g3 x := by
        unfold c4FA3; dsimp only [g3]; congr 2; ext aj
        rcases aj with ⟨a, j⟩
        simp only [P0v, P0, c4SaPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨haE, hact_x, hej_x, hex⟩
          have hact0 := (hact_eq a haE j).mp hact_x
          rw [hej_eq j] at hej_x
          exact ⟨⟨⟨⟨haE, hact0.2.1⟩, hact0.2.2⟩, hej_x⟩, hex⟩
        · rintro ⟨⟨⟨⟨haE, hajL⟩, hact0b⟩, hej0⟩, hex⟩
          have haH := (Finset.mem_filter.mp haE).1
          have hact_x := (hact_eq a haE j).mpr ⟨haH, hajL, hact0b⟩
          rw [← hej_eq j] at hej0
          exact ⟨haE, hact_x, hej0, hex⟩
      rw [hf3_eq]
    rw [heq_prob]
    have hpc_out : ∀ c j, c ∉ c4Evi E st v i →
        pc (coordEquivFin V m D (.act c j)) = pCoordOf E BV st r η p (.act c j) := by
      intro c j hc
      have hnot : coordEquivFin V m D (.act c j) ∉ c4Sa E st v i := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨⟨c', j'⟩, hmem', heq⟩
        have := (coordEquivFin V m D).injective heq
        injection this with hc' _; subst hc'
        exact hc (Finset.mem_product.mp (Finset.mem_filter.mp hmem').1).1
      simp [pc, pCond, hnot, pv, pVec_apply, p]
    have hμ3 : prodExp pc g3 ≤ 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
      have hg_eq : ∀ x, g3 x = ∑ aj ∈ P0v,
          if (∃ c ∈ st.H_cur \ c4Evi E st v i, (E aj.1 ∩ E c).Nonempty ∧ actOn E BV st x c aj.2)
          then (1 : ℝ) else 0 := by
        intro x; dsimp only [g3]; rw [Finset.card_filter]; simp
      rw [show prodExp pc g3 = prodExp pc (fun x => ∑ aj ∈ P0v,
          if (∃ c ∈ st.H_cur \ c4Evi E st v i, (E aj.1 ∩ E c).Nonempty ∧ actOn E BV st x c aj.2)
          then (1 : ℝ) else 0) by congr 1; ext x; exact hg_eq x,
        prodExp_sum pc P0v]
      have hterm : ∀ aj ∈ P0v, prodExp pc (fun x =>
          if (∃ c ∈ st.H_cur \ c4Evi E st v i, (E aj.1 ∩ E c).Nonempty ∧ actOn E BV st x c aj.2)
          then (1 : ℝ) else 0) ≤ (r : ℝ) * η := by
        intro aj _
        let Caj := (st.H_cur \ c4Evi E st v i).filter
          (fun c => (E aj.1 ∩ E c).Nonempty ∧ aj.2 ∈ st.L_cur c)
        let Taj := Caj.image (fun c => coordEquivFin V m D (.act c aj.2))
        have hinj : Function.Injective (fun c : Fin m => coordEquivFin V m D (.act c aj.2)) := by
          intro c1 c2 h; have := (coordEquivFin V m D).injective h; injection this
        have hpred : ∀ x, (∃ c ∈ st.H_cur \ c4Evi E st v i,
            (E aj.1 ∩ E c).Nonempty ∧ actOn E BV st x c aj.2) ↔
            (∃ k ∈ Taj, x k = true) := by
          intro x; constructor
          · rintro ⟨c, hcS, hne, _, hcL, hcx⟩
            exact ⟨coordEquivFin V m D (.act c aj.2),
              Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcS, hne, hcL⟩, rfl⟩, hcx⟩
          · rintro ⟨k, hkT, hkx⟩
            rcases Finset.mem_image.mp hkT with ⟨c, hcF, rfl⟩
            rcases Finset.mem_filter.mp hcF with ⟨hcS, hne, hcL⟩
            exact ⟨c, hcS, hne, (Finset.mem_sdiff.mp hcS).1, hcL, hkx⟩
        have h1 : prodExp pc (fun x => if (∃ c ∈ st.H_cur \ c4Evi E st v i,
              (E aj.1 ∩ E c).Nonempty ∧ actOn E BV st x c aj.2) then (1 : ℝ) else 0) =
            prodExp pc (fun x => if (∃ k ∈ Taj, x k = true) then (1 : ℝ) else 0) := by
          congr 1; ext x; simp only [hpred x]
        rw [h1]
        refine le_trans (prodExp_exists_bit_le hpc0 hpc1 Taj) ?_
        dsimp only [Taj]
        rw [Finset.sum_image (fun c1 _ c2 _ h => hinj h)]
        calc ∑ c ∈ Caj, pc (coordEquivFin V m D (.act c aj.2))
            = ∑ _c ∈ Caj, p := Finset.sum_congr rfl fun c hc => by
                rcases Finset.mem_filter.mp hc with ⟨hcS, _, hcL⟩
                rcases Finset.mem_sdiff.mp hcS with ⟨hcH, hcNotE⟩
                rw [hpc_out c aj.2 hcNotE]; simp [pCoordOf, hcH, hcL, p]
          _ = (Caj.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((st.H_cur.filter (fun c => (E c ∩ E aj.1).Nonempty ∧ aj.2 ∈ st.L_cur c)).card : ℝ) * p := by
              have hsub : Caj ⊆ st.H_cur.filter (fun c => (E c ∩ E aj.1).Nonempty ∧ aj.2 ∈ st.L_cur c) := by
                intro c hc
                rcases Finset.mem_filter.mp hc with ⟨hcS, hne, hcL⟩
                rw [Finset.inter_comm] at hne
                exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hcS).1, hne, hcL⟩
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (pAct_pos ctx).le
          _ ≤ ((E aj.1).card : ℝ) * η := sum_inter_mul_pAct_le ctx (E aj.1) aj.2
          _ ≤ (r : ℝ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast ctx.hcard aj.1) hη0.le
      calc ∑ aj ∈ P0v, prodExp pc _
          ≤ ∑ _aj ∈ P0v, (r : ℝ) * η := Finset.sum_le_sum hterm
        _ = (P0v.card : ℝ) * ((r : ℝ) * η) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * η * DtV) * ((r : ℝ) * η) := mul_le_mul_of_nonneg_right hP0v_le (by positivity)
        _ ≤ 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
            have hr_le : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
            nlinarith [show 0 ≤ η ^ 2 * DtV by positivity]
    let c3 : Coord V m D → ℝ := fun u =>
      match u with
      | .act c j =>
          if c ∈ st.H_cur \ c4Evi E st v i ∧ j ∈ st.L_cur c ∧
            ∃ a, (a, j) ∈ P0v ∧ (E a ∩ E c).Nonempty then 1 else 0
      | _ => 0
    have hc3_le : ∀ u, c3 u ≤ 1 := fun u => by
      cases u with
      | act c j => simp only [c3]; split_ifs <;> norm_num
      | _ => simp only [c3]; norm_num
    have hlip3 : ∀ x u, |g3 (Function.update x (coordEquivFin V m D u) true) -
        g3 (Function.update x (coordEquivFin V m D u) false)| ≤ c3 u := by
      intro x u
      cases u with
      | act c j =>
        by_cases hcond : c ∈ st.H_cur \ c4Evi E st v i ∧ j ∈ st.L_cur c ∧
            ∃ a, (a, j) ∈ P0v ∧ (E a ∩ E c).Nonempty
        · simp only [c3, hcond, ↓reduceIte]
          rcases hcond with ⟨_, _, ⟨a0, ha0, _⟩⟩
          dsimp only [g3]
          refine le_trans (abs_card_sub_le _ _ ({(a0, j)} : Finset (Fin m × Fin D)) ?_ ?_) (by simp)
          · intro aj haj
            rcases Finset.mem_sdiff.mp haj with ⟨h1, h2'⟩
            by_contra hne
            have haj_ne : aj ≠ (a0, j) := fun h => hne (Finset.mem_singleton.mpr h)
            simp only [Finset.mem_filter] at h1
            rcases h1 with ⟨hajP, c', hc'S, hne', hc'H, hc'L, hc'x⟩
            have hjj : aj.2 ≠ j := by
              intro heq
              exact haj_ne (Prod.ext (hP0v_uniq aj.1 a0 j (heq ▸ hajP) ha0) heq)
            have hne_c : coordEquivFin V m D (.act c' aj.2) ≠ coordEquivFin V m D (.act c j) := by
              intro h; exact hjj (by injection ((coordEquivFin V m D).injective h))
            apply h2'
            simp only [Finset.mem_filter]
            exact ⟨hajP, c', hc'S, hne', hc'H, hc'L, by simpa [actB, Function.update_of_ne hne_c] using hc'x⟩
          · intro aj haj
            rcases Finset.mem_sdiff.mp haj with ⟨h1, h2'⟩
            by_contra hne
            have haj_ne : aj ≠ (a0, j) := fun h => hne (Finset.mem_singleton.mpr h)
            simp only [Finset.mem_filter] at h1
            rcases h1 with ⟨hajP, c', hc'S, hne', hc'H, hc'L, hc'x⟩
            have hjj : aj.2 ≠ j := by
              intro heq
              exact haj_ne (Prod.ext (hP0v_uniq aj.1 a0 j (heq ▸ hajP) ha0) heq)
            have hne_c : coordEquivFin V m D (.act c' aj.2) ≠ coordEquivFin V m D (.act c j) := by
              intro h; exact hjj (by injection ((coordEquivFin V m D).injective h))
            apply h2'
            simp only [Finset.mem_filter]
            exact ⟨hajP, c', hc'S, hne', hc'H, hc'L, by simpa [actB, Function.update_of_ne hne_c] using hc'x⟩
        · simp only [c3, hcond, ↓reduceIte]
          have heq : g3 (Function.update x (coordEquivFin V m D (.act c j)) true) =
              g3 (Function.update x (coordEquivFin V m D (.act c j)) false) := by
            dsimp only [g3]; congr 2; ext aj; simp only [Finset.mem_filter]
            refine and_congr_right fun haj => ?_
            refine exists_congr fun c' => and_congr_right fun hc'S => and_congr_right fun hne' => ?_
            by_cases hcj : c' = c ∧ aj.2 = j
            · rcases hcj with ⟨rfl, hj2⟩
              by_cases hcL : aj.2 ∈ st.L_cur c'
              · exact absurd ⟨hc'S, hj2 ▸ hcL, ⟨aj.1, hj2 ▸ haj, hne'⟩⟩ hcond
              · simp [actOn, hcL]
            · have hne_c : coordEquivFin V m D (.act c' aj.2) ≠ coordEquivFin V m D (.act c j) := by
                intro h; have := (coordEquivFin V m D).injective h; injection this with h1 h2'
                exact hcj ⟨h1, h2'⟩
              simp [actOn, actB, Function.update_of_ne hne_c]
          rw [heq, sub_self, abs_zero]
      | thin c j =>
        simp only [c3]
        have heq : g3 (Function.update x (coordEquivFin V m D (.thin c j)) true) =
            g3 (Function.update x (coordEquivFin V m D (.thin c j)) false) := by
          dsimp only [g3]; congr 2; ext aj; simp only [Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          refine exists_congr fun c' => and_congr_right fun _ => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act c' aj.2) ≠ coordEquivFin V m D (.thin c j) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
      | dum w j =>
        simp only [c3]
        have heq : g3 (Function.update x (coordEquivFin V m D (.dum w j)) true) =
            g3 (Function.update x (coordEquivFin V m D (.dum w j)) false) := by
          dsimp only [g3]; congr 2; ext aj; simp only [Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          refine exists_congr fun c' => and_congr_right fun _ => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act c' aj.2) ≠ coordEquivFin V m D (.dum w j) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
      | ph c =>
        simp only [c3]
        have heq : g3 (Function.update x (coordEquivFin V m D (.ph c)) true) =
            g3 (Function.update x (coordEquivFin V m D (.ph c)) false) := by
          dsimp only [g3]; congr 2; ext aj; simp only [Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          refine exists_congr fun c' => and_congr_right fun _ => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act c' aj.2) ≠ coordEquivFin V m D (.ph c) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
    have hV3 : ∑ u : Coord V m D, pc (coordEquivFin V m D u) * (c3 u) ^ 2 ≤
        2 * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
      rw [sum_coord_eq]
      have h0_1 : ∑ c : Fin m, ∑ j : Fin D, pc (coordEquivFin V m D (.thin c j)) *
          (c3 (.thin c j)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c3]
      have h0_2 : ∑ w : V, ∑ j : Fin D, pc (coordEquivFin V m D (.dum w j)) *
          (c3 (.dum w j)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c3]
      have h0_3 : ∑ c : Fin m, pc (coordEquivFin V m D (.ph c)) *
          (c3 (.ph c)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => by simp [c3]
      rw [h0_1, h0_2, h0_3, add_zero, add_zero, add_zero]
      calc ∑ c : Fin m, ∑ j : Fin D, pc (coordEquivFin V m D (.act c j)) * (c3 (.act c j)) ^ 2
          ≤ ∑ c : Fin m, ∑ j : Fin D, ∑ aj ∈ P0v,
              if c ∈ st.H_cur \ c4Evi E st v i ∧ j = aj.2 ∧ j ∈ st.L_cur c ∧ (E aj.1 ∩ E c).Nonempty
              then p else 0 := by
            refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun j _ => ?_
            by_cases hcond : c ∈ st.H_cur \ c4Evi E st v i ∧ j ∈ st.L_cur c ∧
                ∃ a, (a, j) ∈ P0v ∧ (E a ∩ E c).Nonempty
            · simp only [c3, hcond, ↓reduceIte, one_pow, mul_one]
              rcases hcond with ⟨hcS, hcL, ⟨a0, ha0, hne⟩⟩
              rcases Finset.mem_sdiff.mp hcS with ⟨hcH, hcNotE⟩
              rw [hpc_out c j hcNotE]; simp only [pCoordOf, hcH, hcL, and_self, ↓reduceIte]
              have hle := Finset.single_le_sum
                (f := fun aj : Fin m × Fin D =>
                  if c ∈ st.H_cur \ c4Evi E st v i ∧ j = aj.2 ∧ j ∈ st.L_cur c ∧ (E aj.1 ∩ E c).Nonempty
                  then p else 0)
                (fun aj _ => by dsimp only; split_ifs; exact (pAct_pos ctx).le; exact le_rfl) ha0
              simpa [hcS, hcL, hne, p] using hle
            · simp only [c3, hcond, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
              exact Finset.sum_nonneg fun aj _ => by split_ifs; exact (pAct_pos ctx).le; exact le_rfl
        _ = ∑ aj ∈ P0v, ∑ c : Fin m, ∑ j : Fin D,
              if c ∈ st.H_cur \ c4Evi E st v i ∧ j = aj.2 ∧ j ∈ st.L_cur c ∧ (E aj.1 ∩ E c).Nonempty
              then p else 0 := by
            trans ∑ c : Fin m, ∑ aj ∈ P0v, ∑ j : Fin D,
              if c ∈ st.H_cur \ c4Evi E st v i ∧ j = aj.2 ∧ j ∈ st.L_cur c ∧ (E aj.1 ∩ E c).Nonempty
              then p else 0
            · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ ≤ ∑ _aj ∈ P0v, (r : ℝ) * η := by
            refine Finset.sum_le_sum fun aj _ => ?_
            have hinner : (∑ c : Fin m, ∑ j : Fin D,
                if c ∈ st.H_cur \ c4Evi E st v i ∧ j = aj.2 ∧ j ∈ st.L_cur c ∧ (E aj.1 ∩ E c).Nonempty
                then p else 0) =
                (((st.H_cur \ c4Evi E st v i).filter
                  (fun c => aj.2 ∈ st.L_cur c ∧ (E aj.1 ∩ E c).Nonempty)).card : ℝ) * p := by
              trans (∑ c : Fin m,
                if c ∈ st.H_cur \ c4Evi E st v i ∧ aj.2 ∈ st.L_cur c ∧ (E aj.1 ∩ E c).Nonempty
                then p else 0)
              · refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_eq_single aj.2]
                · simp
                · intro j _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ aj.2) h
              · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                congr 1; norm_cast; apply congrArg Finset.card; ext c; simp [and_assoc]
            rw [hinner]
            calc (((st.H_cur \ c4Evi E st v i).filter
                    (fun c => aj.2 ∈ st.L_cur c ∧ (E aj.1 ∩ E c).Nonempty)).card : ℝ) * p
                ≤ ((st.H_cur.filter (fun c => (E c ∩ E aj.1).Nonempty ∧ aj.2 ∈ st.L_cur c)).card : ℝ) * p := by
                  have hsub : (st.H_cur \ c4Evi E st v i).filter
                      (fun c => aj.2 ∈ st.L_cur c ∧ (E aj.1 ∩ E c).Nonempty) ⊆
                      st.H_cur.filter (fun c => (E c ∩ E aj.1).Nonempty ∧ aj.2 ∈ st.L_cur c) := by
                    intro c hc
                    rcases Finset.mem_filter.mp hc with ⟨hcS, hcL, hne⟩
                    rw [Finset.inter_comm] at hne
                    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hcS).1, hne, hcL⟩
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (pAct_pos ctx).le
              _ ≤ ((E aj.1).card : ℝ) * η := sum_inter_mul_pAct_le ctx (E aj.1) aj.2
              _ ≤ (r : ℝ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast ctx.hcard aj.1) hη0.le
        _ = (P0v.card : ℝ) * ((r : ℝ) * η) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * η * DtV) * ((r : ℝ) * η) := mul_le_mul_of_nonneg_right hP0v_le (by positivity)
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

/-- **Part A of (C4)**: Exponential upper tail on `|{a ∈ c4Evi v i : a ∈ H_next \ H_act}|`. -/
theorem prodProb_Evi_H_next_sdiff_act_gt
    {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => (((c4Evi E st v i).filter
          (fun a => a ∈ (nextState E BV st x).H_cur \ H_act E BV st x)).card : ℝ) >
        12 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t) ≤
      4 * Real.exp (-(η ^ 3 * Dt r η D0 t / 5)) := by
  classical
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  let DtV := Dt r η D0 t
  have hp0 : ∀ k, 0 ≤ pv k := pVec_nonneg ctx
  have hp1 : ∀ k, pv k ≤ 1 := pVec_le_one ctx
  have hη0 : 0 < η := ctx.hη0
  have hDt_pos : 0 < DtV := by dsimp only [DtV, Dt]; linarith [ctx.hDt_ge1]
  let GoodA : (Fin (Fintype.card (Coord V m D)) → Bool) → Prop :=
    fun x0 => (((c4Sa E st v i).filter (fun k => x0 k = true)).card : ℝ) ≤ 2 * η * DtV
  have hdet : ∀ x, (((c4Evi E st v i).filter
        (fun a => a ∈ (nextState E BV st x).H_cur \ H_act E BV st x)).card : ℝ) ≤
      c4FA1 E BV st v i x + c4FA2 E BV st v i x + c4FA3 E BV st v i x := by
    intro x
    let Evi := c4Evi E st v i
    let S_all := Evi.filter (fun a => a ∈ (nextState E BV st x).H_cur \ H_act E BV st x)
    let S1 := Evi.filter (fun a => 2 ≤ c4Na E BV st x a)
    let S2 := Evi.filter (fun a => ∃ j ∈ st.L_cur a, actOn E BV st x a j ∧ 2 ≤ c4Ej E BV st v i x j)
    let S3 := Evi.filter (fun a => ∃ j : Fin D, actOn E BV st x a j ∧ c4Ej E BV st v i x j ≤ 1 ∧
      ∃ c ∈ st.H_cur \ Evi, (E a ∩ E c).Nonempty ∧ actOn E BV st x c j)
    have hsub : S_all ⊆ S1 ∪ S2 ∪ S3 := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haE, haDiff⟩
      rcases Finset.mem_sdiff.mp haDiff with ⟨haNext, haNotAct⟩
      have haNext' := Finset.mem_filter.mp haNext
      have haH : a ∈ st.H_cur := haNext'.1
      have hph : phB x a = false := haNext'.2.1
      have hno_keep : ∀ j, ¬ keep E BV st x a j := haNext'.2.2
      have hex_act : ∃ j ∈ st.L_cur a, actOn E BV st x a j := by
        by_contra hno
        push_neg at hno
        exact haNotAct (Finset.mem_filter.mpr ⟨haH, hph, hno⟩)
      rcases hex_act with ⟨j, hjL, hact_a⟩
      have hconf : conflict E BV st x a j := by
        by_contra hnc; exact hno_keep j ⟨hact_a, hnc⟩
      rcases hconf with ⟨k, hkL, hkj, hact_k⟩ | ⟨c, hcH, hca, hne, hact_c⟩
      · apply Finset.mem_union_left; apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨haE, ?_⟩
        have hpair : ({j, k} : Finset (Fin D)) ⊆ (st.L_cur a).filter (fun l => actOn E BV st x a l) := by
          intro l hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hjL, hact_a⟩
          · exact Finset.mem_filter.mpr ⟨hkL, hact_k⟩
        calc 2 = ({j, k} : Finset (Fin D)).card := (Finset.card_pair (Ne.symm hkj)).symm
          _ ≤ c4Na E BV st x a := Finset.card_le_card hpair
      · by_cases hej : 2 ≤ c4Ej E BV st v i x j
        · apply Finset.mem_union_left; apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨haE, j, hjL, hact_a, hej⟩
        · push_neg at hej
          have hej1 : c4Ej E BV st v i x j ≤ 1 := by omega
          have hcNotE : c ∉ Evi := by
            intro hcE
            have hpair : ({a, c} : Finset (Fin m)) ⊆ Evi.filter (fun e => actOn E BV st x e j) := by
              intro e he
              simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨haE, hact_a⟩
              · exact Finset.mem_filter.mpr ⟨hcE, hact_c⟩
            have h2le : 2 ≤ c4Ej E BV st v i x j := by
              calc 2 = ({a, c} : Finset (Fin m)).card := (Finset.card_pair (Ne.symm hca)).symm
                _ ≤ c4Ej E BV st v i x j := Finset.card_le_card hpair
            omega
          apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨haE, j, hact_a, hej1, c,
            Finset.mem_sdiff.mpr ⟨hcH, hcNotE⟩, hne, hact_c⟩
    have hS2_le : (S2.card : ℝ) ≤ c4FA2 E BV st v i x := by
      have hsub2 : S2 ⊆ ((Finset.univ : Finset (Fin D)).filter (fun j => 2 ≤ c4Ej E BV st v i x j)).biUnion
          (fun j => Evi.filter (fun a => actOn E BV st x a j)) := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haE, j, _, hact_a, h2le⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2le⟩,
          Finset.mem_filter.mpr ⟨haE, hact_a⟩⟩
      have hcard2 : S2.card ≤ ∑ j ∈ (Finset.univ : Finset (Fin D)).filter (fun j => 2 ≤ c4Ej E BV st v i x j),
          c4Ej E BV st v i x j :=
        le_trans (Finset.card_le_card hsub2) Finset.card_biUnion_le
      calc (S2.card : ℝ) ≤ ∑ j ∈ (Finset.univ : Finset (Fin D)).filter (fun j => 2 ≤ c4Ej E BV st v i x j),
            (c4Ej E BV st v i x j : ℝ) := by exact_mod_cast hcard2
        _ = c4FA2 E BV st v i x := by
            unfold c4FA2; rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => by simp [h2]
    have hS3_le : (S3.card : ℝ) ≤ c4FA3 E BV st v i x := by
      unfold c4FA3
      have hsub3 : S3 ⊆ ((Evi ×ˢ (Finset.univ : Finset (Fin D))).filter (fun aj =>
          actOn E BV st x aj.1 aj.2 ∧ c4Ej E BV st v i x aj.2 ≤ 1 ∧
          ∃ c ∈ st.H_cur \ Evi, (E aj.1 ∩ E c).Nonempty ∧ actOn E BV st x c aj.2)).image Prod.fst := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haE, j, hact_a, hej1, hex⟩
        rw [Finset.mem_image]
        refine ⟨(a, j), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨haE, hact_a, hej1, hex⟩
      have hle : S3.card ≤ ((Evi ×ˢ (Finset.univ : Finset (Fin D))).filter (fun aj =>
          actOn E BV st x aj.1 aj.2 ∧ c4Ej E BV st v i x aj.2 ≤ 1 ∧
          ∃ c ∈ st.H_cur \ Evi, (E aj.1 ∩ E c).Nonempty ∧ actOn E BV st x c aj.2)).card :=
        le_trans (Finset.card_le_card hsub3) Finset.card_image_le
      exact_mod_cast hle
    have hcard_union : S_all.card ≤ S1.card + S2.card + S3.card := by
      calc S_all.card ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hsub
        _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
        _ ≤ S1.card + S2.card + S3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hcard_r : (S_all.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
      exact_mod_cast hcard_union
    have hS1_eq : (S1.card : ℝ) = c4FA1 E BV st v i x := rfl
    linarith
  have h1 : prodProb pv (fun x => (((c4Evi E st v i).filter
        (fun a => a ∈ (nextState E BV st x).H_cur \ H_act E BV st x)).card : ℝ) >
      12 * (r : ℝ) ^ 2 * η ^ 2 * DtV) ≤
      prodProb pv (fun x => c4FA1 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV ∨
        (c4FA2 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV ∨
        ((¬ GoodA x) ∨
        (GoodA x ∧ c4FA3 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)))) := by
    refine Conc.prodProb_mono hp0 hp1 fun x hx => ?_
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨h1', h2', hg, h3'⟩
    have := h3' hg
    linarith [hdet x, show (0 : ℝ) ≤ (r : ℝ) ^ 2 * η ^ 2 * DtV by positivity]
  have u1 := Conc.prodProb_or_le hp0 hp1
    (fun x => c4FA1 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
    (fun x => c4FA2 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV ∨
      ((¬ GoodA x) ∨ (GoodA x ∧ c4FA3 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)))
  have u2 := Conc.prodProb_or_le hp0 hp1
    (fun x => c4FA2 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
    (fun x => (¬ GoodA x) ∨ (GoodA x ∧ c4FA3 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV))
  have u3 := Conc.prodProb_or_le hp0 hp1
    (fun x => ¬ GoodA x)
    (fun x => GoodA x ∧ c4FA3 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
  have hb1 := c4_fa1_bound ctx v i
  have hb2 := c4_fa2_bound ctx v i
  have hbG := c4_notGoodA_bound ctx v i
  have hb3 := c4_fa3_bound ctx v i
  dsimp only [pv, DtV, GoodA] at h1 u1 u2 u3
  linarith

end ConfC4PartA

end ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf3A
