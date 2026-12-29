import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepModel
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepAct
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepActConc
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf1
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf2
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf3A

/-!
# Conflict Tail Bounds (Part 3B: C4 Part B & Combined C4) for the Rödl Nibble Step

Proves Part B of **(C4)** and combines it with `StepConf3A` to establish the full
exponential upper-tail bound on `|(availSetNextNoV x v i \ availSetActNoV x v i)|`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf3B

open scoped BigOperators
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepModel
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepAct
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepActConc
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf1
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf2
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf3A

section ConfC4PartB

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

private def c4HB (E : Fin m → Finset V) {BV : Fin D → Finset V}
    (st : NibbleState E BV) (v : V) (i : Fin D) : Finset (Fin m) :=
  (st.H_cur \ c4Evi E st v i).filter
    (fun b => i ∈ st.L_cur b ∧ ∃ a ∈ c4Evi E st v i, (E a ∩ E b).Nonempty)

private noncomputable def c4wB (E : Fin m → Finset V) {BV : Fin D → Finset V}
    (st : NibbleState E BV) (v : V) (i : Fin D) (b : Fin m) : ℝ :=
  (((c4Evi E st v i).filter (fun a => (E a ∩ E b).Nonempty)).card : ℝ)

private noncomputable def c4dB (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (v : V) (i : Fin D)
    (x : Fin (Fintype.card (Coord V m D)) → Bool) (u : V) : ℕ :=
  ((c4HB E st v i).filter (fun b => u ∈ E b ∧ actOn E BV st x b i)).card

private noncomputable def c4FB2 (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (v : V) (i : Fin D)
    (x : Fin (Fintype.card (Coord V m D)) → Bool) : ℝ :=
  ∑ u : V,
    if 2 ≤ c4dB E BV st v i x u then
      ∑ b ∈ (c4HB E st v i).filter (fun b => u ∈ E b ∧ actOn E BV st x b i), c4wB E st v i b
    else 0

private noncomputable def c4SB (E : Fin m → Finset V) {BV : Fin D → Finset V}
    (st : NibbleState E BV) (v : V) (i : Fin D) :
    Finset (Fin (Fintype.card (Coord V m D))) :=
  (c4HB E st v i).image (fun b => coordEquivFin V m D (.act b i))

private noncomputable def c4WbSum (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (v : V) (i : Fin D)
    (x : Fin (Fintype.card (Coord V m D)) → Bool) : ℝ :=
  ∑ b ∈ (c4HB E st v i).filter (fun b => actB x b i = true), c4wB E st v i b

private noncomputable def c4FB1 (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (v : V) (i : Fin D)
    (x : Fin (Fintype.card (Coord V m D)) → Bool) : ℝ :=
  ∑ b ∈ (c4HB E st v i).filter (fun b =>
      actOn E BV st x b i ∧ ∃ j ∈ st.L_cur b \ {i}, actOn E BV st x b j),
    c4wB E st v i b

private noncomputable def c4FB3 (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (v : V) (i : Fin D)
    (x : Fin (Fintype.card (Coord V m D)) → Bool) : ℝ :=
  ∑ b ∈ (c4HB E st v i).filter (fun b =>
      actOn E BV st x b i ∧ (∀ u ∈ E b, c4dB E BV st v i x u ≤ 1) ∧
      ∃ c ∈ st.H_cur \ c4HB E st v i, (E b ∩ E c).Nonempty ∧ actOn E BV st x c i),
    c4wB E st v i b

private lemma c4_wB_nonneg (E : Fin m → Finset V) {BV : Fin D → Finset V}
    (st : NibbleState E BV) (v : V) (i : Fin D) (b : Fin m) :
    0 ≤ c4wB E st v i b := by
  unfold c4wB; exact Nat.cast_nonneg _

private lemma c4_wB_ge_one {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {st : NibbleState E BV} {v : V} {i : Fin D} {b : Fin m}
    (hb : b ∈ c4HB E st v i) :
    1 ≤ c4wB E st v i b := by
  unfold c4wB
  rcases (Finset.mem_filter.mp hb).2.2 with ⟨a, haE, hne⟩
  have hmem : a ∈ (c4Evi E st v i).filter (fun a => (E a ∩ E b).Nonempty) :=
    Finset.mem_filter.mpr ⟨haE, hne⟩
  have hpos : 0 < ((c4Evi E st v i).filter (fun a => (E a ∩ E b).Nonempty)).card :=
    Finset.card_pos.mpr ⟨a, hmem⟩
  exact_mod_cast hpos

private lemma c4_wB_le_r {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) {b : Fin m} (hb : b ∈ c4HB E st v i) :
    c4wB E st v i b ≤ (r : ℝ) := by
  classical
  have hb' := Finset.mem_filter.mp hb
  have hbS := Finset.mem_sdiff.mp hb'.1
  have hv_not_b : v ∉ E b := fun hvb =>
    hbS.2 (Finset.mem_filter.mpr ⟨hbS.1, hvb, hb'.2.1⟩)
  let Ab := (c4Evi E st v i).filter (fun a => (E a ∩ E b).Nonempty)
  have hcard : Ab.card ≤ (E b).card := by
    have hinj : ∀ a1 ∈ Ab, ∀ a2 ∈ Ab,
        (if h1 : (E a1 ∩ E b).Nonempty then h1.choose else v) =
        (if h2 : (E a2 ∩ E b).Nonempty then h2.choose else v) → a1 = a2 := by
      intro a1 ha1 a2 ha2 heq
      have hne1 : (E a1 ∩ E b).Nonempty := (Finset.mem_filter.mp ha1).2
      have hne2 : (E a2 ∩ E b).Nonempty := (Finset.mem_filter.mp ha2).2
      simp only [hne1, hne2, ↓reduceDIte] at heq
      let u := hne1.choose
      have hu1 : u ∈ E a1 ∩ E b := hne1.choose_spec
      have hu2 : u ∈ E a2 ∩ E b := by dsimp only [u]; rw [heq]; exact hne2.choose_spec
      have huv : u ≠ v := fun h => hv_not_b (h ▸ (Finset.mem_inter.mp hu1).2)
      have hv1 : v ∈ E a1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).2.1
      have hv2 : v ∈ E a2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).2.1
      exact ctx.hlin.2 v u huv.symm a1 a2 hv1 (Finset.mem_inter.mp hu1).1 hv2 (Finset.mem_inter.mp hu2).1
    have hmaps : ∀ a ∈ Ab, (if h : (E a ∩ E b).Nonempty then h.choose else v) ∈ E b := by
      intro a ha
      have hne : (E a ∩ E b).Nonempty := (Finset.mem_filter.mp ha).2
      simp only [hne, ↓reduceDIte]
      exact (Finset.mem_inter.mp hne.choose_spec).2
    exact Finset.card_le_card_of_injOn _ hmaps hinj
  unfold c4wB
  exact_mod_cast le_trans hcard (ctx.hcard b)

private lemma c4_sum_wB_mul_p_le {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) :
    ∑ b ∈ c4HB E st v i, c4wB E st v i b * pAct r η D0 t ε_t ≤
      (21 / 20 : ℝ) * (r : ℝ) * η * Dt r η D0 t := by
  let p := pAct r η D0 t ε_t
  have h1 : ∑ b ∈ c4HB E st v i, c4wB E st v i b * p =
      ∑ a ∈ c4Evi E st v i, ∑ _b ∈ (c4HB E st v i).filter (fun b => (E a ∩ E b).Nonempty), p := by
    trans ∑ b ∈ c4HB E st v i, ∑ a ∈ c4Evi E st v i, if (E a ∩ E b).Nonempty then p else 0
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_filter]
  rw [h1]
  calc ∑ a ∈ c4Evi E st v i, ∑ _b ∈ (c4HB E st v i).filter (fun b => (E a ∩ E b).Nonempty), p
      = ∑ a ∈ c4Evi E st v i, (((c4HB E st v i).filter (fun b => (E a ∩ E b).Nonempty)).card : ℝ) * p :=
        Finset.sum_congr rfl fun a _ => by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ c4Evi E st v i, ((st.H_cur.filter (fun b => (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur b)).card : ℝ) * p := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hsub : (c4HB E st v i).filter (fun b => (E a ∩ E b).Nonempty) ⊆
            st.H_cur.filter (fun b => (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur b) := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbHB, hne⟩
          rcases Finset.mem_filter.mp hbHB with ⟨hbS, hbiL, _⟩
          rw [Finset.inter_comm] at hne
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hbS).1, hne, hbiL⟩
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (pAct_pos ctx).le
    _ ≤ ∑ a ∈ c4Evi E st v i, ((E a).card : ℝ) * η :=
        Finset.sum_le_sum fun a _ => sum_inter_mul_pAct_le ctx (E a) i
    _ ≤ ∑ _a ∈ c4Evi E st v i, (r : ℝ) * η :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (by exact_mod_cast ctx.hcard a) ctx.hη0.le
    _ = ((c4Evi E st v i).card : ℝ) * ((r : ℝ) * η) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((21 / 20 : ℝ) * Dt r η D0 t) * ((r : ℝ) * η) :=
        mul_le_mul_of_nonneg_right (c4_Evi_card_le ctx v i) (mul_nonneg (Nat.cast_nonneg r) ctx.hη0.le)
    _ = (21 / 20 : ℝ) * (r : ℝ) * η * Dt r η D0 t := by ring

private lemma c4_sum_HB_mul_p_le {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) :
    ∑ _b ∈ c4HB E st v i, pAct r η D0 t ε_t ≤
      (21 / 20 : ℝ) * (r : ℝ) * η * Dt r η D0 t := by
  calc ∑ _b ∈ c4HB E st v i, pAct r η D0 t ε_t
      ≤ ∑ b ∈ c4HB E st v i, c4wB E st v i b * pAct r η D0 t ε_t :=
        Finset.sum_le_sum fun b hb => by
          have h1 := c4_wB_ge_one hb
          nlinarith [pAct_pos ctx]
    _ ≤ (21 / 20 : ℝ) * (r : ℝ) * η * Dt r η D0 t := c4_sum_wB_mul_p_le ctx v i

private lemma c4_exp_weaken {r : ℕ} {η DtV : ℝ} (hr1 : (1 : ℝ) ≤ (r : ℝ))
    (hη0 : 0 < η) (hDt_pos : 0 < DtV) :
    Real.exp (-(η ^ 3 * DtV / 5)) ≤
      Real.exp (-(η ^ 3 / (10 * (r : ℝ) ^ 2) * DtV)) := by
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff]
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr1
  have h1 : η ^ 3 / (10 * (r : ℝ) ^ 2) * DtV = (η ^ 3 * DtV) / (10 * (r : ℝ) ^ 2) := by ring
  rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hbase : 0 ≤ η ^ 3 * DtV := by positivity
  nlinarith

set_option maxHeartbeats 800000 in
private lemma c4_fb2_bound {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => c4FB2 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t) ≤
      Real.exp (-(η ^ 3 / (10 * (r : ℝ) ^ 2) * Dt r η D0 t)) := by
  classical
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
  have hμ2 : prodExp pv (c4FB2 E BV st v i) ≤ (21 / 20 : ℝ) * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
    unfold c4FB2
    rw [prodExp_sum pv Finset.univ]
    have hterm : ∀ u : V, prodExp pv (fun x =>
        if 2 ≤ c4dB E BV st v i x u then
          ∑ b ∈ (c4HB E st v i).filter (fun b => u ∈ E b ∧ actOn E BV st x b i), c4wB E st v i b
        else 0) ≤ (∑ b ∈ (c4HB E st v i).filter (fun b => u ∈ E b), c4wB E st v i b * p) * η := by
      intro u
      let Hu := (c4HB E st v i).filter (fun b => u ∈ E b)
      let Su := Hu.image (fun b => coordEquivFin V m D (.act b i))
      have hinj : Function.Injective (fun b : Fin m => coordEquivFin V m D (.act b i)) := by
        intro b1 b2 h; have := (coordEquivFin V m D).injective h; injection this
      let w : Fin (Fintype.card (Coord V m D)) → ℝ := fun k =>
        match (coordEquivFin V m D).symm k with
        | .act b _ => c4wB E st v i b
        | _ => 0
      have hw0 : ∀ k ∈ Su, 0 ≤ w k := fun k _ => by
        dsimp only [w]; cases (coordEquivFin V m D).symm k <;> simp [c4_wB_nonneg]
      have hcard_eq : ∀ x, c4dB E BV st v i x u = (Su.filter (fun k => x k = true)).card := by
        intro x; unfold c4dB; dsimp only [Su, Hu]
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
        congr 1; ext b; simp only [Finset.mem_filter, actOn, actB]
        constructor
        · rintro ⟨hbHB, hub, _, _, hx⟩; exact ⟨⟨hbHB, hub⟩, hx⟩
        · rintro ⟨⟨hbHB, hub⟩, hx⟩
          have hb' := Finset.mem_filter.mp hbHB
          exact ⟨hbHB, hub, (Finset.mem_sdiff.mp hb'.1).1, hb'.2.1, hx⟩
      have hsum_eq_x : ∀ x, (∑ b ∈ (c4HB E st v i).filter (fun b => u ∈ E b ∧ actOn E BV st x b i),
          c4wB E st v i b) = ∑ k ∈ Su.filter (fun k => x k = true), w k := by
        intro x; dsimp only [Su, Hu]
        rw [Finset.filter_image, Finset.sum_image (fun b1 _ b2 _ h => hinj h)]
        refine Finset.sum_congr ?_ fun b _ => by simp [w]
        ext b; simp only [Finset.mem_filter, actOn, actB]
        constructor
        · rintro ⟨hbHB, hub, _, _, hx⟩; exact ⟨⟨hbHB, hub⟩, hx⟩
        · rintro ⟨⟨hbHB, hub⟩, hx⟩
          have hb' := Finset.mem_filter.mp hbHB
          exact ⟨hbHB, hub, (Finset.mem_sdiff.mp hb'.1).1, hb'.2.1, hx⟩
      have h1 := prodExp_weighted_ge2_le hp0 hp1 Su w hw0
      have heq_fn : (fun x => if 2 ≤ c4dB E BV st v i x u then
            ∑ b ∈ (c4HB E st v i).filter (fun b => u ∈ E b ∧ actOn E BV st x b i), c4wB E st v i b
            else 0) =
          (fun x => if 2 ≤ (Su.filter (fun k => x k = true)).card then
            ∑ k ∈ Su.filter (fun k => x k = true), w k else 0) := by
        ext x; rw [hcard_eq x, hsum_eq_x x]
      rw [heq_fn]
      refine le_trans h1 ?_
      have hsum_w : ∑ k ∈ Su, w k * pv k = ∑ b ∈ Hu, c4wB E st v i b * p := by
        dsimp only [Su]
        rw [Finset.sum_image (fun b1 _ b2 _ h => hinj h)]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hbHB := (Finset.mem_filter.mp hb).1
        have hb' := Finset.mem_filter.mp hbHB
        dsimp only [pv, w]; rw [pVec_apply]; simp [pCoordOf, (Finset.mem_sdiff.mp hb'.1).1, hb'.2.1, p]
      have hsum_p : ∑ k ∈ Su, pv k ≤ η := by
        dsimp only [Su]
        rw [Finset.sum_image (fun b1 _ b2 _ h => hinj h)]
        have hEq : ∑ b ∈ Hu, pv (coordEquivFin V m D (.act b i)) = (Hu.card : ℝ) * p := by
          trans ∑ _b ∈ Hu, p
          · refine Finset.sum_congr rfl fun b hb => ?_
            have hbHB := (Finset.mem_filter.mp hb).1
            have hb' := Finset.mem_filter.mp hbHB
            dsimp only [pv]; rw [pVec_apply]; simp [pCoordOf, (Finset.mem_sdiff.mp hb'.1).1, hb'.2.1, p]
          · rw [Finset.sum_const, nsmul_eq_mul]
        rw [hEq]
        have hsub : Hu ⊆ st.H_cur.filter (fun b => u ∈ E b ∧ i ∈ st.L_cur b) := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbHB, hub⟩
          rcases Finset.mem_filter.mp hbHB with ⟨hbS, hbiL, _⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hbS).1, hub, hbiL⟩
        exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (pAct_pos ctx).le)
          (availDeg_mul_pAct_le_any ctx u i)
      rw [hsum_w]
      exact mul_le_mul_of_nonneg_left hsum_p
        (Finset.sum_nonneg fun b _ => mul_nonneg (c4_wB_nonneg E st v i b) (pAct_pos ctx).le)
    calc ∑ u : V, prodExp pv _
        ≤ ∑ u : V, (∑ b ∈ (c4HB E st v i).filter (fun b => u ∈ E b), c4wB E st v i b * p) * η :=
          Finset.sum_le_sum fun u _ => hterm u
      _ = (∑ u : V, ∑ b ∈ (c4HB E st v i).filter (fun b => u ∈ E b), c4wB E st v i b * p) * η := by
          rw [← Finset.sum_mul]
      _ = (∑ b ∈ c4HB E st v i, ((E b).card : ℝ) * (c4wB E st v i b * p)) * η := by
          congr 1
          trans ∑ u : V, ∑ b ∈ c4HB E st v i, if u ∈ E b then c4wB E st v i b * p else 0
          · refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_filter]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => by
              rw [← Finset.sum_filter]
              have heq : (Finset.univ : Finset V).filter (fun u => u ∈ E b) = E b := by ext u; simp
              rw [heq, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ b ∈ c4HB E st v i, (r : ℝ) * (c4wB E st v i b * p)) * η := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun b _ => ?_) hη0.le
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast ctx.hcard b)
            (mul_nonneg (c4_wB_nonneg E st v i b) (pAct_pos ctx).le)
      _ = (r : ℝ) * (∑ b ∈ c4HB E st v i, c4wB E st v i b * p) * η := by
          rw [← Finset.mul_sum]
      _ ≤ (r : ℝ) * ((21 / 20 : ℝ) * (r : ℝ) * η * DtV) * η :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (c4_sum_wB_mul_p_le ctx v i) (Nat.cast_nonneg r)) hη0.le
      _ = (21 / 20 : ℝ) * (r : ℝ) ^ 2 * η ^ 2 * DtV := by ring
  let c2 : Coord V m D → ℝ := fun u =>
    match u with
    | .act b j => if b ∈ c4HB E st v i ∧ j = i then 2 * (r : ℝ) ^ 2 else 0
    | _ => 0
  have hc2_le : ∀ u, c2 u ≤ 2 * (r : ℝ) ^ 2 := fun u => by
    cases u with
    | act b j => simp only [c2]; split_ifs; exact le_rfl; positivity
    | _ => simp only [c2]; positivity
  have hlip2 : ∀ x u, |c4FB2 E BV st v i (Function.update x (coordEquivFin V m D u) true) -
      c4FB2 E BV st v i (Function.update x (coordEquivFin V m D u) false)| ≤ c2 u := by
    intro x u
    cases u with
    | act b j =>
      by_cases hcond : b ∈ c4HB E st v i ∧ j = i
      · rcases hcond with ⟨hbHB, hji⟩; subst j
        simp only [c2, hbHB, and_self, ↓reduceIte]
        let xT := Function.update x (coordEquivFin V m D (.act b i)) true
        let xF := Function.update x (coordEquivFin V m D (.act b i)) false
        have hterm_le : ∀ w : V,
            |(if 2 ≤ c4dB E BV st v i xT w then
                ∑ e ∈ (c4HB E st v i).filter (fun e => w ∈ E e ∧ actOn E BV st xT e i), c4wB E st v i e
              else 0) -
             (if 2 ≤ c4dB E BV st v i xF w then
                ∑ e ∈ (c4HB E st v i).filter (fun e => w ∈ E e ∧ actOn E BV st xF e i), c4wB E st v i e
              else 0)| ≤ if w ∈ E b then 2 * (r : ℝ) else 0 := by
          intro w
          by_cases hwb : w ∈ E b
          · rw [if_pos hwb]
            let SF := (c4HB E st v i).filter (fun e => w ∈ E e ∧ actOn E BV st xF e i)
            let ST := (c4HB E st v i).filter (fun e => w ∈ E e ∧ actOn E BV st xT e i)
            have hb_not_F : b ∉ SF := by
              intro h; have := (Finset.mem_filter.mp h).2.2.2.2
              simp [xF, actB] at this
            have hST_eq : ST = insert b SF := by
              ext e; simp only [ST, SF, Finset.mem_insert, Finset.mem_filter]
              by_cases heb : e = b
              · subst heb
                have hb' := Finset.mem_filter.mp hbHB
                simp [actOn, actB, xT, xF, hbHB, hwb, (Finset.mem_sdiff.mp hb'.1).1, hb'.2.1]
              · have hne_c : coordEquivFin V m D (.act e i) ≠ coordEquivFin V m D (.act b i) := by
                  intro h; exact heb (by injection ((coordEquivFin V m D).injective h))
                simp [heb, xT, xF, actOn, actB, Function.update_of_ne hne_c]
            have hcard_T : c4dB E BV st v i xT w = SF.card + 1 := by
              change ST.card = SF.card + 1; rw [hST_eq, Finset.card_insert_of_not_mem hb_not_F]
            have hsum_T : ∑ e ∈ ST, c4wB E st v i e = c4wB E st v i b + ∑ e ∈ SF, c4wB E st v i e := by
              rw [hST_eq, Finset.sum_insert hb_not_F]
            change |(if 2 ≤ c4dB E BV st v i xT w then ∑ e ∈ ST, c4wB E st v i e else 0) -
                    (if 2 ≤ SF.card then ∑ e ∈ SF, c4wB E st v i e else 0)| ≤ 2 * (r : ℝ)
            rw [hcard_T, hsum_T]
            by_cases hSF2 : 2 ≤ SF.card
            · have hT2 : 2 ≤ SF.card + 1 := by omega
              rw [if_pos hT2, if_pos hSF2, add_sub_cancel_right, abs_of_nonneg (c4_wB_nonneg E st v i b)]
              have := c4_wB_le_r ctx v i hbHB
              linarith
            · rw [if_neg hSF2, sub_zero]
              by_cases hT2 : 2 ≤ SF.card + 1
              · rw [if_pos hT2]
                have hSF1 : SF.card = 1 := by omega
                obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hSF1
                have he0_mem : e0 ∈ SF := he0 ▸ Finset.mem_singleton_self e0
                have he0HB : e0 ∈ c4HB E st v i := (Finset.mem_filter.mp he0_mem).1
                rw [he0, Finset.sum_singleton]
                have hnn : 0 ≤ c4wB E st v i b + c4wB E st v i e0 :=
                  add_nonneg (c4_wB_nonneg E st v i b) (c4_wB_nonneg E st v i e0)
                rw [abs_of_nonneg hnn]
                linarith [c4_wB_le_r ctx v i hbHB, c4_wB_le_r ctx v i he0HB]
              · rw [if_neg hT2, abs_zero]; positivity
          · rw [if_neg hwb]
            have hfilt_eq : (c4HB E st v i).filter (fun e => w ∈ E e ∧ actOn E BV st xT e i) =
                (c4HB E st v i).filter (fun e => w ∈ E e ∧ actOn E BV st xF e i) := by
              refine Finset.filter_congr fun e _ => and_congr_right fun hwe => ?_
              have heb : e ≠ b := fun h => hwb (h ▸ hwe)
              have hne_c : coordEquivFin V m D (.act e i) ≠ coordEquivFin V m D (.act b i) := by
                intro h; exact heb (by injection ((coordEquivFin V m D).injective h))
              simp [xT, xF, actOn, actB, Function.update_of_ne hne_c]
            have hd_eq : c4dB E BV st v i xT w = c4dB E BV st v i xF w := by
              unfold c4dB; rw [hfilt_eq]
            rw [hd_eq, hfilt_eq, sub_self, abs_zero]
        unfold c4FB2
        rw [← Finset.sum_sub_distrib]
        calc |∑ w : V, _| ≤ ∑ w : V, |(if 2 ≤ c4dB E BV st v i xT w then _ else 0) -
              (if 2 ≤ c4dB E BV st v i xF w then _ else 0)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ w : V, if w ∈ E b then 2 * (r : ℝ) else 0 := Finset.sum_le_sum fun w _ => hterm_le w
          _ = ((E b).card : ℝ) * (2 * (r : ℝ)) := by
              rw [← Finset.sum_filter]
              have heq : (Finset.univ : Finset V).filter (fun w => w ∈ E b) = E b := by ext w; simp
              rw [heq, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (r : ℝ) * (2 * (r : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast ctx.hcard b) (by positivity)
          _ = 2 * (r : ℝ) ^ 2 := by ring
      · simp only [c2, hcond, ↓reduceIte]
        have heq : c4FB2 E BV st v i (Function.update x (coordEquivFin V m D (.act b j)) true) =
            c4FB2 E BV st v i (Function.update x (coordEquivFin V m D (.act b j)) false) := by
          unfold c4FB2; refine Finset.sum_congr rfl fun w _ => ?_
          have hfilt_eq : (c4HB E st v i).filter (fun e => w ∈ E e ∧
                actOn E BV st (Function.update x (coordEquivFin V m D (.act b j)) true) e i) =
              (c4HB E st v i).filter (fun e => w ∈ E e ∧
                actOn E BV st (Function.update x (coordEquivFin V m D (.act b j)) false) e i) := by
            refine Finset.filter_congr fun e heHB => and_congr_right fun _ => ?_
            have hne_c : coordEquivFin V m D (.act e i) ≠ coordEquivFin V m D (.act b j) := by
              intro h; have := (coordEquivFin V m D).injective h; injection this with h1 h2'
              exact hcond ⟨h1 ▸ heHB, h2'.symm⟩
            simp [actOn, actB, Function.update_of_ne hne_c]
          have hd_eq : c4dB E BV st v i (Function.update x (coordEquivFin V m D (.act b j)) true) w =
              c4dB E BV st v i (Function.update x (coordEquivFin V m D (.act b j)) false) w := by
            unfold c4dB; rw [hfilt_eq]
          rw [hd_eq, hfilt_eq]
        rw [heq, sub_self, abs_zero]
    | thin b j =>
      simp only [c2]
      have heq : c4FB2 E BV st v i (Function.update x (coordEquivFin V m D (.thin b j)) true) =
          c4FB2 E BV st v i (Function.update x (coordEquivFin V m D (.thin b j)) false) := by
        unfold c4FB2; refine Finset.sum_congr rfl fun w _ => ?_
        have hfilt_eq : (c4HB E st v i).filter (fun e => w ∈ E e ∧
              actOn E BV st (Function.update x (coordEquivFin V m D (.thin b j)) true) e i) =
            (c4HB E st v i).filter (fun e => w ∈ E e ∧
              actOn E BV st (Function.update x (coordEquivFin V m D (.thin b j)) false) e i) := by
          refine Finset.filter_congr fun e _ => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act e i) ≠ coordEquivFin V m D (.thin b j) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        have hd_eq : c4dB E BV st v i (Function.update x (coordEquivFin V m D (.thin b j)) true) w =
            c4dB E BV st v i (Function.update x (coordEquivFin V m D (.thin b j)) false) w := by
          unfold c4dB; rw [hfilt_eq]
        rw [hd_eq, hfilt_eq]
      rw [heq, sub_self, abs_zero]
    | dum w0 j =>
      simp only [c2]
      have heq : c4FB2 E BV st v i (Function.update x (coordEquivFin V m D (.dum w0 j)) true) =
          c4FB2 E BV st v i (Function.update x (coordEquivFin V m D (.dum w0 j)) false) := by
        unfold c4FB2; refine Finset.sum_congr rfl fun w _ => ?_
        have hfilt_eq : (c4HB E st v i).filter (fun e => w ∈ E e ∧
              actOn E BV st (Function.update x (coordEquivFin V m D (.dum w0 j)) true) e i) =
            (c4HB E st v i).filter (fun e => w ∈ E e ∧
              actOn E BV st (Function.update x (coordEquivFin V m D (.dum w0 j)) false) e i) := by
          refine Finset.filter_congr fun e _ => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act e i) ≠ coordEquivFin V m D (.dum w0 j) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        have hd_eq : c4dB E BV st v i (Function.update x (coordEquivFin V m D (.dum w0 j)) true) w =
            c4dB E BV st v i (Function.update x (coordEquivFin V m D (.dum w0 j)) false) w := by
          unfold c4dB; rw [hfilt_eq]
        rw [hd_eq, hfilt_eq]
      rw [heq, sub_self, abs_zero]
    | ph b =>
      simp only [c2]
      have heq : c4FB2 E BV st v i (Function.update x (coordEquivFin V m D (.ph b)) true) =
          c4FB2 E BV st v i (Function.update x (coordEquivFin V m D (.ph b)) false) := by
        unfold c4FB2; refine Finset.sum_congr rfl fun w _ => ?_
        have hfilt_eq : (c4HB E st v i).filter (fun e => w ∈ E e ∧
              actOn E BV st (Function.update x (coordEquivFin V m D (.ph b)) true) e i) =
            (c4HB E st v i).filter (fun e => w ∈ E e ∧
              actOn E BV st (Function.update x (coordEquivFin V m D (.ph b)) false) e i) := by
          refine Finset.filter_congr fun e _ => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act e i) ≠ coordEquivFin V m D (.ph b) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        have hd_eq : c4dB E BV st v i (Function.update x (coordEquivFin V m D (.ph b)) true) w =
            c4dB E BV st v i (Function.update x (coordEquivFin V m D (.ph b)) false) w := by
          unfold c4dB; rw [hfilt_eq]
        rw [hd_eq, hfilt_eq]
      rw [heq, sub_self, abs_zero]
  have hV2 : ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c2 u) ^ 2 ≤
      (21 / 5 : ℝ) * (r : ℝ) ^ 5 * η * DtV := by
    rw [sum_coord_eq]
    have h0_1 : ∑ b : Fin m, ∑ j : Fin D, pv (coordEquivFin V m D (.thin b j)) *
        (c2 (.thin b j)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c2]
    have h0_2 : ∑ w : V, ∑ j : Fin D, pv (coordEquivFin V m D (.dum w j)) *
        (c2 (.dum w j)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c2]
    have h0_3 : ∑ b : Fin m, pv (coordEquivFin V m D (.ph b)) *
        (c2 (.ph b)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => by simp [c2]
    rw [h0_1, h0_2, h0_3, add_zero, add_zero, add_zero]
    have hEq : (∑ b : Fin m, ∑ j : Fin D, pv (coordEquivFin V m D (.act b j)) *
        (c2 (.act b j)) ^ 2) =
        4 * (r : ℝ) ^ 4 * (∑ _b ∈ c4HB E st v i, p) := by
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (c4HB E st v i))]
      · refine Finset.sum_congr rfl fun b hbHB => ?_
        rw [Finset.sum_eq_single i]
        · have hb' := Finset.mem_filter.mp hbHB
          dsimp only [pv]; rw [pVec_apply]; simp [c2, hbHB, pCoordOf, (Finset.mem_sdiff.mp hb'.1).1, hb'.2.1, p]; ring
        · intro j _ hne; simp [c2, hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro b _ hb; exact Finset.sum_eq_zero fun j _ => by simp [c2, hb]
    rw [hEq]
    have hle := c4_sum_HB_mul_p_le ctx v i
    nlinarith [show 0 ≤ (r : ℝ) ^ 4 by positivity]
  let t2 := (59 / 20 : ℝ) * (r : ℝ) ^ 2 * η ^ 2 * DtV
  have ht2_pos : 0 < t2 := by positivity
  have hV2_nn : 0 ≤ ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (c2 u) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hp0 _) (sq_nonneg _)
  have htail := prodProb_upper_tail_coord_of_bounds hp0 hp1 (c4FB2 E BV st v i) c2
    (2 * (r : ℝ) ^ 2) hc2_le (by positivity) hlip2 ht2_pos hμ2 hV2
    (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hV2_nn) (by positivity))
  refine le_trans (Conc.prodProb_mono hp0 hp1 fun x hx => ?_) (le_trans htail ?_)
  · dsimp only [t2] at *; linarith
  · apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    have hden_pos : 0 < 4 * ((21 / 5 : ℝ) * (r : ℝ) ^ 5 * η * DtV) + 2 * (2 * (r : ℝ) ^ 2) * t2 := by positivity
    have h1 : η ^ 3 / (10 * (r : ℝ) ^ 2) * DtV = (η ^ 3 * DtV) / (10 * (r : ℝ) ^ 2) := by ring
    rw [h1, div_le_div_iff₀ (by positivity) hden_pos]
    have hden_le : 4 * ((21 / 5 : ℝ) * (r : ℝ) ^ 5 * η * DtV) + 2 * (2 * (r : ℝ) ^ 2) * t2 ≤
        17 * (r : ℝ) ^ 5 * η * DtV := by
      dsimp only [t2]
      have hη_le : η ≤ 1 / 16000 := η_le_inv_16000 ctx
      have hr45 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 5 := by
        have : (r : ℝ) ^ 5 = (r : ℝ) ^ 4 * (r : ℝ) := by ring
        rw [this]; nlinarith [show 0 ≤ (r : ℝ) ^ 4 by positivity]
      have h2 : (r : ℝ) ^ 4 * η ^ 2 * DtV ≤ (r : ℝ) ^ 5 * η * DtV * (1 / 16000) := by
        have : (r : ℝ) ^ 4 * η ^ 2 * DtV = ((r : ℝ) ^ 4 * η * DtV) * η := by ring
        rw [this]
        calc ((r : ℝ) ^ 4 * η * DtV) * η
            ≤ ((r : ℝ) ^ 5 * η * DtV) * η :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr45 hη0.le) hDt_pos.le) hη0.le
          _ ≤ ((r : ℝ) ^ 5 * η * DtV) * (1 / 16000) :=
              mul_le_mul_of_nonneg_left hη_le (by positivity)
      linarith
    have hnum_ge : η ^ 3 * DtV * (17 * (r : ℝ) ^ 5 * η * DtV) ≤
        10 * (r : ℝ) ^ 2 * t2 ^ 2 := by
      dsimp only [t2]
      have hr56 : (r : ℝ) ^ 5 ≤ (r : ℝ) ^ 6 := by
        have : (r : ℝ) ^ 6 = (r : ℝ) ^ 5 * (r : ℝ) := by ring
        rw [this]; nlinarith [show 0 ≤ (r : ℝ) ^ 5 by positivity]
      have hbase : 0 ≤ η ^ 4 * DtV ^ 2 := by positivity
      nlinarith
    nlinarith [show 0 ≤ η ^ 3 * DtV by positivity]

set_option maxHeartbeats 800000 in
private lemma c4_notGoodB_bound {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => ¬ (c4WbSum E BV st v i x ≤ 2 * (r : ℝ) * η * Dt r η D0 t)) ≤
      Real.exp (-(η ^ 3 / (10 * (r : ℝ) ^ 2) * Dt r η D0 t)) := by
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  let p := pAct r η D0 t ε_t
  let DtV := Dt r η D0 t
  have hp0 : ∀ k, 0 ≤ pv k := pVec_nonneg ctx
  have hp1 : ∀ k, pv k ≤ 1 := pVec_le_one ctx
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  have hη0 : 0 < η := ctx.hη0
  have hη_le : η ≤ 1 / 16000 := η_le_inv_16000 ctx
  have hDt_pos : 0 < DtV := by dsimp only [DtV, Dt]; linarith [ctx.hDt_ge1]
  have hμ : prodExp pv (c4WbSum E BV st v i) ≤ (21 / 20 : ℝ) * (r : ℝ) * η * DtV := by
    have heq : ∀ x, c4WbSum E BV st v i x =
        ∑ b ∈ c4HB E st v i, c4wB E st v i b * (if actB x b i = true then (1 : ℝ) else 0) := by
      intro x; unfold c4WbSum; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    rw [show prodExp pv (c4WbSum E BV st v i) = prodExp pv (fun x =>
          ∑ b ∈ c4HB E st v i, c4wB E st v i b * (if actB x b i = true then (1 : ℝ) else 0)) by
          congr 1; ext x; exact heq x,
        prodExp_sum pv (c4HB E st v i)]
    have hterm : ∀ b ∈ c4HB E st v i,
        prodExp pv (fun x => c4wB E st v i b * (if actB x b i = true then (1 : ℝ) else 0)) =
        c4wB E st v i b * p := by
      intro b hbHB
      rw [prodExp_mul_left]; unfold actB; rw [prodExp_bit_true]
      have hb' := Finset.mem_filter.mp hbHB
      dsimp only [pv]; rw [pVec_apply]; simp [pCoordOf, (Finset.mem_sdiff.mp hb'.1).1, hb'.2.1, p]
    rw [Finset.sum_congr rfl hterm]
    exact c4_sum_wB_mul_p_le ctx v i
  let cB : Coord V m D → ℝ := fun u =>
    match u with
    | .act b j => if b ∈ c4HB E st v i ∧ j = i then c4wB E st v i b else 0
    | _ => 0
  have hcB_le : ∀ u, cB u ≤ (r : ℝ) := fun u => by
    cases u with
    | act b j =>
      simp only [cB]; split_ifs with h
      · exact c4_wB_le_r ctx v i h.1
      · exact Nat.cast_nonneg r
    | _ => simp only [cB]; exact Nat.cast_nonneg r
  have hlipB : ∀ x u, |c4WbSum E BV st v i (Function.update x (coordEquivFin V m D u) true) -
      c4WbSum E BV st v i (Function.update x (coordEquivFin V m D u) false)| ≤ cB u := by
    intro x u
    cases u with
    | act b j =>
      by_cases hcond : b ∈ c4HB E st v i ∧ j = i
      · rcases hcond with ⟨hbHB, hji⟩; subst j
        simp only [cB, hbHB, and_self, ↓reduceIte]
        unfold c4WbSum
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
        have hzero : ∀ e ∈ c4HB E st v i, e ≠ b →
            (if actB (Function.update x (coordEquivFin V m D (.act b i)) true) e i = true
              then c4wB E st v i e else 0) -
            (if actB (Function.update x (coordEquivFin V m D (.act b i)) false) e i = true
              then c4wB E st v i e else 0) = 0 := by
          intro e _ heb
          have hne_c : coordEquivFin V m D (.act e i) ≠ coordEquivFin V m D (.act b i) := by
            intro h; exact heb (by injection ((coordEquivFin V m D).injective h))
          simp [actB, Function.update_of_ne hne_c]
        rw [Finset.sum_eq_single b hzero (fun h => absurd hbHB h)]
        simp [actB, abs_of_nonneg (c4_wB_nonneg E st v i b)]
      · simp only [cB, hcond, ↓reduceIte]
        have heq : c4WbSum E BV st v i (Function.update x (coordEquivFin V m D (.act b j)) true) =
            c4WbSum E BV st v i (Function.update x (coordEquivFin V m D (.act b j)) false) := by
          unfold c4WbSum; congr 1
          refine Finset.filter_congr fun e heHB => ?_
          have hne_c : coordEquivFin V m D (.act e i) ≠ coordEquivFin V m D (.act b j) := by
            intro h; have := (coordEquivFin V m D).injective h; injection this with h1 h2'
            exact hcond ⟨h1 ▸ heHB, h2'.symm⟩
          simp [actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
    | thin b j =>
      simp only [cB]
      have heq : c4WbSum E BV st v i (Function.update x (coordEquivFin V m D (.thin b j)) true) =
          c4WbSum E BV st v i (Function.update x (coordEquivFin V m D (.thin b j)) false) := by
        unfold c4WbSum; congr 1; refine Finset.filter_congr fun e _ => ?_
        have hne_c : coordEquivFin V m D (.act e i) ≠ coordEquivFin V m D (.thin b j) := by
          intro h; exact nomatch (coordEquivFin V m D).injective h
        simp [actB, Function.update_of_ne hne_c]
      rw [heq, sub_self, abs_zero]
    | dum w j =>
      simp only [cB]
      have heq : c4WbSum E BV st v i (Function.update x (coordEquivFin V m D (.dum w j)) true) =
          c4WbSum E BV st v i (Function.update x (coordEquivFin V m D (.dum w j)) false) := by
        unfold c4WbSum; congr 1; refine Finset.filter_congr fun e _ => ?_
        have hne_c : coordEquivFin V m D (.act e i) ≠ coordEquivFin V m D (.dum w j) := by
          intro h; exact nomatch (coordEquivFin V m D).injective h
        simp [actB, Function.update_of_ne hne_c]
      rw [heq, sub_self, abs_zero]
    | ph b =>
      simp only [cB]
      have heq : c4WbSum E BV st v i (Function.update x (coordEquivFin V m D (.ph b)) true) =
          c4WbSum E BV st v i (Function.update x (coordEquivFin V m D (.ph b)) false) := by
        unfold c4WbSum; congr 1; refine Finset.filter_congr fun e _ => ?_
        have hne_c : coordEquivFin V m D (.act e i) ≠ coordEquivFin V m D (.ph b) := by
          intro h; exact nomatch (coordEquivFin V m D).injective h
        simp [actB, Function.update_of_ne hne_c]
      rw [heq, sub_self, abs_zero]
  have hVB : ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (cB u) ^ 2 ≤
      (21 / 20 : ℝ) * (r : ℝ) ^ 2 * η * DtV := by
    rw [sum_coord_eq]
    have h0_1 : ∑ b : Fin m, ∑ j : Fin D, pv (coordEquivFin V m D (.thin b j)) *
        (cB (.thin b j)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [cB]
    have h0_2 : ∑ w : V, ∑ j : Fin D, pv (coordEquivFin V m D (.dum w j)) *
        (cB (.dum w j)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [cB]
    have h0_3 : ∑ b : Fin m, pv (coordEquivFin V m D (.ph b)) *
        (cB (.ph b)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => by simp [cB]
    rw [h0_1, h0_2, h0_3, add_zero, add_zero, add_zero]
    calc ∑ b : Fin m, ∑ j : Fin D, pv (coordEquivFin V m D (.act b j)) * (cB (.act b j)) ^ 2
        = ∑ b ∈ c4HB E st v i, p * (c4wB E st v i b) ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ (c4HB E st v i))]
          · refine Finset.sum_congr rfl fun b hbHB => ?_
            rw [Finset.sum_eq_single i]
            · have hb' := Finset.mem_filter.mp hbHB
              dsimp only [pv]; rw [pVec_apply]
              simp [cB, hbHB, pCoordOf, (Finset.mem_sdiff.mp hb'.1).1, hb'.2.1, p]
            · intro j _ hne; simp [cB, hne]
            · intro h; exact absurd (Finset.mem_univ i) h
          · intro b _ hb; exact Finset.sum_eq_zero fun j _ => by simp [cB, hb]
      _ ≤ ∑ b ∈ c4HB E st v i, (r : ℝ) * (c4wB E st v i b * p) := by
          refine Finset.sum_le_sum fun b hbHB => ?_
          have hle := c4_wB_le_r ctx v i hbHB
          have hnn := c4_wB_nonneg E st v i b
          have hp_nn : 0 ≤ p := (pAct_pos ctx).le
          calc p * (c4wB E st v i b) ^ 2 = c4wB E st v i b * (c4wB E st v i b * p) := by ring
            _ ≤ (r : ℝ) * (c4wB E st v i b * p) :=
                mul_le_mul_of_nonneg_right hle (mul_nonneg hnn hp_nn)
      _ = (r : ℝ) * (∑ b ∈ c4HB E st v i, c4wB E st v i b * p) := by rw [← Finset.mul_sum]
      _ ≤ (r : ℝ) * ((21 / 20 : ℝ) * (r : ℝ) * η * DtV) :=
          mul_le_mul_of_nonneg_left (c4_sum_wB_mul_p_le ctx v i) (Nat.cast_nonneg r)
      _ = (21 / 20 : ℝ) * (r : ℝ) ^ 2 * η * DtV := by ring
  let tb := (19 / 20 : ℝ) * (r : ℝ) * η * DtV
  have htb_pos : 0 < tb := by positivity
  have hVB_nn : 0 ≤ ∑ u : Coord V m D, pv (coordEquivFin V m D u) * (cB u) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hp0 _) (sq_nonneg _)
  have htail := prodProb_upper_tail_coord_of_bounds hp0 hp1 (c4WbSum E BV st v i) cB
    (r : ℝ) hcB_le (Nat.cast_nonneg r) hlipB htb_pos hμ hVB
    (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hVB_nn) (by positivity))
  refine le_trans (Conc.prodProb_mono hp0 hp1 fun x hx => ?_)
    (le_trans htail (le_trans ?_ (c4_exp_weaken hr1 hη0 hDt_pos)))
  · push_neg at hx; dsimp only [tb] at *; linarith
  · apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    have hden_pos : 0 < 4 * ((21 / 20 : ℝ) * (r : ℝ) ^ 2 * η * DtV) + 2 * (r : ℝ) * tb := by positivity
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    dsimp only [tb]
    have hη2 : η ^ 2 ≤ 1 / 16000 := by nlinarith
    have hbase : 0 ≤ (r : ℝ) ^ 2 * η ^ 2 * DtV ^ 2 := by positivity
    nlinarith

set_option maxHeartbeats 800000 in
private lemma c4_fb1_bound {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => c4WbSum E BV st v i x ≤ 2 * (r : ℝ) * η * Dt r η D0 t ∧
        c4FB1 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t) ≤
      Real.exp (-(η ^ 3 / (10 * (r : ℝ) ^ 2) * Dt r η D0 t)) := by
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
  let GoodB : (Fin (Fintype.card (Coord V m D)) → Bool) → Prop :=
    fun x0 => c4WbSum E BV st v i x0 ≤ 2 * (r : ℝ) * η * DtV
  refine le_trans (prodProb_good_and_bad_le hp0 hp1 (c4SB E st v i) GoodB
    (fun x => c4FB1 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
    (fun x y hxy => by
      have heq : c4WbSum E BV st v i x = c4WbSum E BV st v i y := by
        unfold c4WbSum; congr 1
        refine Finset.filter_congr fun b hbHB => ?_
        have hk : coordEquivFin V m D (.act b i) ∈ c4SB E st v i :=
          Finset.mem_image.mpr ⟨b, hbHB, rfl⟩
        simp [actB, hxy _ hk]
      dsimp only [GoodB]; rw [heq])
    (Real.exp_nonneg _) ?_) (c4_exp_weaken hr1 hη0 hDt_pos)
  · intro x0 hgood
    let pc := pCond pv (c4SB E st v i) x0
    have hpc0 : ∀ k, 0 ≤ pc k := pCond_nonneg hp0 (c4SB E st v i) x0
    have hpc1 : ∀ k, pc k ≤ 1 := pCond_le_one hp1 (c4SB E st v i) x0
    let B0 : Finset (Fin m) := (c4HB E st v i).filter (fun b => actB x0 b i = true)
    have hB0_w : ∑ b ∈ B0, c4wB E st v i b ≤ 2 * (r : ℝ) * η * DtV := hgood
    let g1 : (Fin (Fintype.card (Coord V m D)) → Bool) → ℝ := fun x =>
      ∑ b ∈ B0.filter (fun b => ∃ j ∈ st.L_cur b \ {i}, actOn E BV st x b j), c4wB E st v i b
    have heq_prob : prodProb pc (fun x => c4FB1 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) =
        prodProb pc (fun x => g1 x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) := by
      refine prodProb_congr_of_pCond hp0 hp1 (c4SB E st v i) x0 fun x hxS => ?_
      have hf1_eq : c4FB1 E BV st v i x = g1 x := by
        unfold c4FB1; dsimp only [g1]; congr 1; ext b
        simp only [B0, Finset.mem_filter]
        constructor
        · rintro ⟨hbHB, hact, hex⟩
          have hk : coordEquivFin V m D (.act b i) ∈ c4SB E st v i :=
            Finset.mem_image.mpr ⟨b, hbHB, rfl⟩
          exact ⟨⟨hbHB, by simpa [actB, hxS _ hk] using hact.2.2⟩, hex⟩
        · rintro ⟨⟨hbHB, hx0b⟩, hex⟩
          have hk : coordEquivFin V m D (.act b i) ∈ c4SB E st v i :=
            Finset.mem_image.mpr ⟨b, hbHB, rfl⟩
          have hb' := Finset.mem_filter.mp hbHB
          exact ⟨hbHB, ⟨(Finset.mem_sdiff.mp hb'.1).1, hb'.2.1,
            by simpa [actB, hxS _ hk] using hx0b⟩, hex⟩
      rw [hf1_eq]
    rw [heq_prob]
    have hpc_out : ∀ b j, j ≠ i →
        pc (coordEquivFin V m D (.act b j)) = pCoordOf E BV st r η p (.act b j) := by
      intro b j hji
      have hnot : coordEquivFin V m D (.act b j) ∉ c4SB E st v i := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨b', _, heq⟩
        have := (coordEquivFin V m D).injective heq
        injection this with _ hj'
        exact hji hj'.symm
      simp [pc, pCond, hnot, pv, pVec_apply, p]
    have hμ1 : prodExp pc g1 ≤ 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
      have hg_eq : ∀ x, g1 x = ∑ b ∈ B0, c4wB E st v i b *
          (if (∃ j ∈ st.L_cur b \ {i}, actOn E BV st x b j) then (1 : ℝ) else 0) := by
        intro x; dsimp only [g1]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [show prodExp pc g1 = prodExp pc (fun x => ∑ b ∈ B0, c4wB E st v i b *
            (if (∃ j ∈ st.L_cur b \ {i}, actOn E BV st x b j) then (1 : ℝ) else 0)) by
            congr 1; ext x; exact hg_eq x,
          prodExp_sum pc B0]
      have hterm : ∀ b ∈ B0, prodExp pc (fun x => c4wB E st v i b *
          (if (∃ j ∈ st.L_cur b \ {i}, actOn E BV st x b j) then (1 : ℝ) else 0)) ≤
          c4wB E st v i b * η := by
        intro b hbB0
        rw [prodExp_mul_left]
        refine mul_le_mul_of_nonneg_left ?_ (c4_wB_nonneg E st v i b)
        have hbHB := (Finset.mem_filter.mp hbB0).1
        have hbH := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hbHB).1).1
        let Tb := (st.L_cur b \ {i}).image (fun j => coordEquivFin V m D (.act b j))
        have hinj : Function.Injective (fun j : Fin D => coordEquivFin V m D (.act b j)) := by
          intro j1 j2 h; have := (coordEquivFin V m D).injective h; injection this
        have hpred : ∀ x, (∃ j ∈ st.L_cur b \ {i}, actOn E BV st x b j) ↔ (∃ k ∈ Tb, x k = true) := by
          intro x; constructor
          · rintro ⟨j, hjS, _, _, hjx⟩
            exact ⟨coordEquivFin V m D (.act b j), Finset.mem_image.mpr ⟨j, hjS, rfl⟩, hjx⟩
          · rintro ⟨k, hkT, hkx⟩
            rcases Finset.mem_image.mp hkT with ⟨j, hjS, rfl⟩
            exact ⟨j, hjS, hbH, (Finset.mem_sdiff.mp hjS).1, hkx⟩
        have h1 : prodExp pc (fun x => if (∃ j ∈ st.L_cur b \ {i}, actOn E BV st x b j) then (1 : ℝ) else 0) =
            prodExp pc (fun x => if (∃ k ∈ Tb, x k = true) then (1 : ℝ) else 0) := by
          congr 1; ext x; simp only [hpred x]
        rw [h1]
        refine le_trans (prodExp_exists_bit_le hpc0 hpc1 Tb) ?_
        dsimp only [Tb]
        rw [Finset.sum_image (fun j1 _ j2 _ h => hinj h)]
        calc ∑ j ∈ st.L_cur b \ {i}, pc (coordEquivFin V m D (.act b j))
            = ∑ _j ∈ st.L_cur b \ {i}, p := Finset.sum_congr rfl fun j hj => by
                rcases Finset.mem_sdiff.mp hj with ⟨hjL, hji⟩
                rw [hpc_out b j (by simpa using hji)]; simp [pCoordOf, hbH, hjL, p]
          _ = ((st.L_cur b \ {i}).card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((st.L_cur b).card : ℝ) * p :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset)
                (pAct_pos ctx).le
          _ ≤ η := listCard_mul_pAct_le ctx b hbH
      calc ∑ b ∈ B0, prodExp pc _
          ≤ ∑ b ∈ B0, c4wB E st v i b * η := Finset.sum_le_sum hterm
        _ = (∑ b ∈ B0, c4wB E st v i b) * η := by rw [← Finset.sum_mul]
        _ ≤ (2 * (r : ℝ) * η * DtV) * η := mul_le_mul_of_nonneg_right hB0_w hη0.le
        _ ≤ 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
            have hr_le : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
            nlinarith [show 0 ≤ η ^ 2 * DtV by positivity]
    let c1 : Coord V m D → ℝ := fun u =>
      match u with
      | .act b j => if b ∈ B0 ∧ j ∈ st.L_cur b \ {i} then c4wB E st v i b else 0
      | _ => 0
    have hc1_le : ∀ u, c1 u ≤ (r : ℝ) := fun u => by
      cases u with
      | act b j =>
        simp only [c1]; split_ifs with h
        · exact c4_wB_le_r ctx v i (Finset.mem_filter.mp h.1).1
        · exact Nat.cast_nonneg r
      | _ => simp only [c1]; exact Nat.cast_nonneg r
    have hlip1 : ∀ x u, |g1 (Function.update x (coordEquivFin V m D u) true) -
        g1 (Function.update x (coordEquivFin V m D u) false)| ≤ c1 u := by
      intro x u
      cases u with
      | act b j =>
        by_cases hcond : b ∈ B0 ∧ j ∈ st.L_cur b \ {i}
        · simp only [c1]; rw [if_pos hcond]
          dsimp only [g1]
          rw [Finset.sum_filter (s := B0), Finset.sum_filter (s := B0), ← Finset.sum_sub_distrib]
          have hzero : ∀ e ∈ B0, e ≠ b →
              (if (∃ k ∈ st.L_cur e \ {i}, actOn E BV st
                  (Function.update x (coordEquivFin V m D (.act b j)) true) e k)
                then c4wB E st v i e else 0) -
              (if (∃ k ∈ st.L_cur e \ {i}, actOn E BV st
                  (Function.update x (coordEquivFin V m D (.act b j)) false) e k)
                then c4wB E st v i e else 0) = 0 := by
            intro e _ heb
            have hiff : (∃ k ∈ st.L_cur e \ {i}, actOn E BV st
                  (Function.update x (coordEquivFin V m D (.act b j)) true) e k) ↔
                (∃ k ∈ st.L_cur e \ {i}, actOn E BV st
                  (Function.update x (coordEquivFin V m D (.act b j)) false) e k) := by
              refine exists_congr fun k => and_congr_right fun _ => ?_
              have hne_c : coordEquivFin V m D (.act e k) ≠ coordEquivFin V m D (.act b j) := by
                intro h; exact heb (by injection ((coordEquivFin V m D).injective h))
              simp [actOn, actB, Function.update_of_ne hne_c]
            simp only [hiff, sub_self]
          rw [Finset.sum_eq_single b hzero (fun h => absurd hcond.1 h)]
          have hnn := c4_wB_nonneg E st v i b
          split_ifs <;> simp [abs_of_nonneg hnn, hnn]
        · simp only [c1, hcond, ↓reduceIte]
          have heq : g1 (Function.update x (coordEquivFin V m D (.act b j)) true) =
              g1 (Function.update x (coordEquivFin V m D (.act b j)) false) := by
            dsimp only [g1]; congr 1; ext e; simp only [Finset.mem_filter]
            refine and_congr_right fun heB0 => exists_congr fun k => and_congr_right fun hkS => ?_
            by_cases hke : e = b ∧ k = j
            · rcases hke with ⟨rfl, rfl⟩
              exact absurd ⟨heB0, hkS⟩ hcond
            · have hne_c : coordEquivFin V m D (.act e k) ≠ coordEquivFin V m D (.act b j) := by
                intro h; have := (coordEquivFin V m D).injective h; injection this with h1 h2'
                exact hke ⟨h1, h2'⟩
              simp [actOn, actB, Function.update_of_ne hne_c]
          rw [heq, sub_self, abs_zero]
      | thin b j =>
        simp only [c1]
        have heq : g1 (Function.update x (coordEquivFin V m D (.thin b j)) true) =
            g1 (Function.update x (coordEquivFin V m D (.thin b j)) false) := by
          dsimp only [g1]; congr 1; ext e; simp only [Finset.mem_filter]
          refine and_congr_right fun _ => exists_congr fun k => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act e k) ≠ coordEquivFin V m D (.thin b j) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
      | dum w j =>
        simp only [c1]
        have heq : g1 (Function.update x (coordEquivFin V m D (.dum w j)) true) =
            g1 (Function.update x (coordEquivFin V m D (.dum w j)) false) := by
          dsimp only [g1]; congr 1; ext e; simp only [Finset.mem_filter]
          refine and_congr_right fun _ => exists_congr fun k => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act e k) ≠ coordEquivFin V m D (.dum w j) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
      | ph b =>
        simp only [c1]
        have heq : g1 (Function.update x (coordEquivFin V m D (.ph b)) true) =
            g1 (Function.update x (coordEquivFin V m D (.ph b)) false) := by
          dsimp only [g1]; congr 1; ext e; simp only [Finset.mem_filter]
          refine and_congr_right fun _ => exists_congr fun k => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act e k) ≠ coordEquivFin V m D (.ph b) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
    have hV1 : ∑ u : Coord V m D, pc (coordEquivFin V m D u) * (c1 u) ^ 2 ≤
        2 * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
      rw [sum_coord_eq]
      have h0_1 : ∑ b : Fin m, ∑ j : Fin D, pc (coordEquivFin V m D (.thin b j)) *
          (c1 (.thin b j)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c1]
      have h0_2 : ∑ w : V, ∑ j : Fin D, pc (coordEquivFin V m D (.dum w j)) *
          (c1 (.dum w j)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c1]
      have h0_3 : ∑ b : Fin m, pc (coordEquivFin V m D (.ph b)) *
          (c1 (.ph b)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => by simp [c1]
      rw [h0_1, h0_2, h0_3, add_zero, add_zero, add_zero]
      calc ∑ b : Fin m, ∑ j : Fin D, pc (coordEquivFin V m D (.act b j)) * (c1 (.act b j)) ^ 2
          = ∑ b ∈ B0, ∑ _j ∈ st.L_cur b \ {i}, p * (c4wB E st v i b) ^ 2 := by
            rw [← Finset.sum_subset (Finset.subset_univ B0)]
            · refine Finset.sum_congr rfl fun b hbB0 => ?_
              have hbHB := (Finset.mem_filter.mp hbB0).1
              have hbH := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hbHB).1).1
              rw [← Finset.sum_subset (Finset.subset_univ (st.L_cur b \ {i}))]
              · refine Finset.sum_congr rfl fun j hjS => ?_
                rcases Finset.mem_sdiff.mp hjS with ⟨hjL, hji⟩
                have hji' : j ≠ i := by simpa using hji
                rw [hpc_out b j hji']
                simp [c1, hbB0, hjS, pCoordOf, hbH, hjL, p, hji']
              · intro j _ hj; simp only [c1]; rw [if_neg (fun h => hj h.2)]; simp
            · intro b _ hb; exact Finset.sum_eq_zero fun j _ => by simp [c1, hb]
        _ ≤ ∑ b ∈ B0, (r : ℝ) * c4wB E st v i b * η := by
            refine Finset.sum_le_sum fun b hbB0 => ?_
            have hbHB := (Finset.mem_filter.mp hbB0).1
            have hbH := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hbHB).1).1
            rw [Finset.sum_const, nsmul_eq_mul]
            have hLp : ((st.L_cur b \ {i}).card : ℝ) * p ≤ η :=
              le_trans (mul_le_mul_of_nonneg_right
                (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) (pAct_pos ctx).le)
                (listCard_mul_pAct_le ctx b hbH)
            have hw_le := c4_wB_le_r ctx v i hbHB
            have hw_nn := c4_wB_nonneg E st v i b
            have h1 : ((st.L_cur b \ {i}).card : ℝ) * (p * (c4wB E st v i b) ^ 2) =
                (((st.L_cur b \ {i}).card : ℝ) * p) * (c4wB E st v i b) ^ 2 := by ring
            rw [h1]
            calc (((st.L_cur b \ {i}).card : ℝ) * p) * (c4wB E st v i b) ^ 2
                ≤ η * (c4wB E st v i b) ^ 2 := mul_le_mul_of_nonneg_right hLp (sq_nonneg _)
              _ ≤ η * ((r : ℝ) * c4wB E st v i b) := by
                  refine mul_le_mul_of_nonneg_left ?_ hη0.le
                  nlinarith [sq_nonneg (c4wB E st v i b)]
              _ = (r : ℝ) * c4wB E st v i b * η := by ring
        _ = (r : ℝ) * (∑ b ∈ B0, c4wB E st v i b) * η := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ (r : ℝ) * (2 * (r : ℝ) * η * DtV) * η :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB0_w (Nat.cast_nonneg r)) hη0.le
        _ = 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV := by ring
    let t1 := 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV
    have ht1_pos : 0 < t1 := by positivity
    have hV1_nn : 0 ≤ ∑ u : Coord V m D, pc (coordEquivFin V m D u) * (c1 u) ^ 2 :=
      Finset.sum_nonneg fun u _ => mul_nonneg (hpc0 _) (sq_nonneg _)
    have htail := prodProb_upper_tail_coord_of_bounds hpc0 hpc1 g1 c1 (r : ℝ) hc1_le
      (Nat.cast_nonneg r) hlip1 ht1_pos hμ1 hV1
      (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hV1_nn) (by positivity))
    refine le_trans (Conc.prodProb_mono hpc0 hpc1 fun x hx => ?_) (le_trans htail ?_)
    · dsimp only [t1] at *; linarith
    · apply Real.exp_le_exp.mpr
      rw [neg_le_neg_iff]
      have hden_pos : 0 < 4 * (2 * (r : ℝ) ^ 2 * η ^ 2 * DtV) + 2 * (r : ℝ) * t1 := by positivity
      rw [div_le_div_iff₀ (by norm_num) hden_pos]
      dsimp only [t1]
      have hden_le : 4 * (2 * (r : ℝ) ^ 2 * η ^ 2 * DtV) + 2 * (r : ℝ) * (2 * (r : ℝ) ^ 2 * η ^ 2 * DtV) ≤
          12 * (r : ℝ) ^ 3 * η ^ 2 * DtV := by
        have hr23 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := by
          have : (r : ℝ) ^ 3 = (r : ℝ) ^ 2 * (r : ℝ) := by ring
          rw [this]; nlinarith [show 0 ≤ (r : ℝ) ^ 2 by positivity]
        nlinarith [show 0 ≤ η ^ 2 * DtV by positivity]
      have hη1 : η ≤ 1 := le_trans hη_le (by norm_num)
      have h1 : η ^ 3 * DtV * (12 * (r : ℝ) ^ 3 * η ^ 2 * DtV) ≤
          12 * (r : ℝ) ^ 3 * η ^ 4 * DtV ^ 2 := by
        have : η ^ 3 * DtV * (12 * (r : ℝ) ^ 3 * η ^ 2 * DtV) =
            (12 * (r : ℝ) ^ 3 * η ^ 4 * DtV ^ 2) * η := by ring
        rw [this]; nlinarith [show 0 ≤ (r : ℝ) ^ 3 * η ^ 4 * DtV ^ 2 by positivity]
      have hr34 : (r : ℝ) ^ 3 ≤ (r : ℝ) ^ 4 := by
        have : (r : ℝ) ^ 4 = (r : ℝ) ^ 3 * (r : ℝ) := by ring
        rw [this]; nlinarith [show 0 ≤ (r : ℝ) ^ 3 by positivity]
      have hbase : 0 ≤ η ^ 4 * DtV ^ 2 := by positivity
      nlinarith [show 0 ≤ η ^ 3 * DtV by positivity]

set_option maxHeartbeats 800000 in
private lemma c4_fb3_bound {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => c4WbSum E BV st v i x ≤ 2 * (r : ℝ) * η * Dt r η D0 t ∧
        c4FB3 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t) ≤
      Real.exp (-(η ^ 3 / (10 * (r : ℝ) ^ 2) * Dt r η D0 t)) := by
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
  let GoodB : (Fin (Fintype.card (Coord V m D)) → Bool) → Prop :=
    fun x0 => c4WbSum E BV st v i x0 ≤ 2 * (r : ℝ) * η * DtV
  refine le_trans (prodProb_good_and_bad_le hp0 hp1 (c4SB E st v i) GoodB
    (fun x => c4FB3 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
    (fun x y hxy => by
      have heq : c4WbSum E BV st v i x = c4WbSum E BV st v i y := by
        unfold c4WbSum; congr 1
        refine Finset.filter_congr fun b hbHB => ?_
        have hk : coordEquivFin V m D (.act b i) ∈ c4SB E st v i :=
          Finset.mem_image.mpr ⟨b, hbHB, rfl⟩
        simp [actB, hxy _ hk]
      dsimp only [GoodB]; rw [heq])
    (Real.exp_nonneg _) ?_) (c4_exp_weaken hr1 hη0 hDt_pos)
  · intro x0 hgood
    let pc := pCond pv (c4SB E st v i) x0
    have hpc0 : ∀ k, 0 ≤ pc k := pCond_nonneg hp0 (c4SB E st v i) x0
    have hpc1 : ∀ k, pc k ≤ 1 := pCond_le_one hp1 (c4SB E st v i) x0
    let B0 : Finset (Fin m) := (c4HB E st v i).filter (fun b => actB x0 b i = true)
    let B0u : Finset (Fin m) := B0.filter (fun b => ∀ u ∈ E b, c4dB E BV st v i x0 u ≤ 1)
    have hB0u_w : ∑ b ∈ B0u, c4wB E st v i b ≤ 2 * (r : ℝ) * η * DtV :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun b _ _ => c4_wB_nonneg E st v i b)) hgood
    have hB0u_uniq : ∀ u : V, ∀ b1 ∈ B0u, ∀ b2 ∈ B0u, u ∈ E b1 → u ∈ E b2 → b1 = b2 := by
      intro u b1 hb1 b2 hb2 hu1 hu2
      by_contra hne
      have hd1 := (Finset.mem_filter.mp hb1).2 u hu1
      have hb1' := Finset.mem_filter.mp (Finset.mem_filter.mp hb1).1
      have hb2' := Finset.mem_filter.mp (Finset.mem_filter.mp hb2).1
      have hpair : ({b1, b2} : Finset (Fin m)) ⊆
          (c4HB E st v i).filter (fun b => u ∈ E b ∧ actOn E BV st x0 b i) := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · have hb' := Finset.mem_filter.mp hb1'.1
          exact Finset.mem_filter.mpr ⟨hb1'.1, hu1, (Finset.mem_sdiff.mp hb'.1).1, hb'.2.1, hb1'.2⟩
        · have hb' := Finset.mem_filter.mp hb2'.1
          exact Finset.mem_filter.mpr ⟨hb2'.1, hu2, (Finset.mem_sdiff.mp hb'.1).1, hb'.2.1, hb2'.2⟩
      have h2le : 2 ≤ c4dB E BV st v i x0 u := by
        calc 2 = ({b1, b2} : Finset (Fin m)).card := (Finset.card_pair hne).symm
          _ ≤ c4dB E BV st v i x0 u := Finset.card_le_card hpair
      omega
    let g3 : (Fin (Fintype.card (Coord V m D)) → Bool) → ℝ := fun x =>
      ∑ b ∈ B0u.filter (fun b =>
        ∃ c ∈ st.H_cur \ c4HB E st v i, (E b ∩ E c).Nonempty ∧ actOn E BV st x c i),
        c4wB E st v i b
    have heq_prob : prodProb pc (fun x => c4FB3 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) =
        prodProb pc (fun x => g3 x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) := by
      refine prodProb_congr_of_pCond hp0 hp1 (c4SB E st v i) x0 fun x hxS => ?_
      have hd_eq : ∀ u : V, c4dB E BV st v i x u = c4dB E BV st v i x0 u := by
        intro u; unfold c4dB; congr 1
        refine Finset.filter_congr fun b hbHB => and_congr_right fun _ => ?_
        have hk : coordEquivFin V m D (.act b i) ∈ c4SB E st v i :=
          Finset.mem_image.mpr ⟨b, hbHB, rfl⟩
        simp [actOn, actB, hxS _ hk]
      have hf3_eq : c4FB3 E BV st v i x = g3 x := by
        unfold c4FB3; dsimp only [g3]; congr 1; ext b
        simp only [B0u, B0, Finset.mem_filter]
        constructor
        · rintro ⟨hbHB, hact, hdu, hex⟩
          have hk : coordEquivFin V m D (.act b i) ∈ c4SB E st v i :=
            Finset.mem_image.mpr ⟨b, hbHB, rfl⟩
          exact ⟨⟨⟨hbHB, by simpa [actB, hxS _ hk] using hact.2.2⟩,
            fun u hu => by rw [← hd_eq u]; exact hdu u hu⟩, hex⟩
        · rintro ⟨⟨⟨hbHB, hx0b⟩, hdu0⟩, hex⟩
          have hk : coordEquivFin V m D (.act b i) ∈ c4SB E st v i :=
            Finset.mem_image.mpr ⟨b, hbHB, rfl⟩
          have hb' := Finset.mem_filter.mp hbHB
          exact ⟨hbHB, ⟨(Finset.mem_sdiff.mp hb'.1).1, hb'.2.1,
            by simpa [actB, hxS _ hk] using hx0b⟩,
            fun u hu => by rw [hd_eq u]; exact hdu0 u hu, hex⟩
      rw [hf3_eq]
    rw [heq_prob]
    have hpc_out : ∀ c, c ∉ c4HB E st v i →
        pc (coordEquivFin V m D (.act c i)) = pCoordOf E BV st r η p (.act c i) := by
      intro c hc
      have hnot : coordEquivFin V m D (.act c i) ∉ c4SB E st v i := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨c', hc'HB, heq⟩
        have := (coordEquivFin V m D).injective heq
        injection this with hc' _; subst hc'
        exact hc hc'HB
      simp [pc, pCond, hnot, pv, pVec_apply, p]
    have hμ3 : prodExp pc g3 ≤ 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV := by
      have hg_eq : ∀ x, g3 x = ∑ b ∈ B0u, c4wB E st v i b *
          (if (∃ c ∈ st.H_cur \ c4HB E st v i, (E b ∩ E c).Nonempty ∧ actOn E BV st x c i)
            then (1 : ℝ) else 0) := by
        intro x; dsimp only [g3]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [show prodExp pc g3 = prodExp pc (fun x => ∑ b ∈ B0u, c4wB E st v i b *
            (if (∃ c ∈ st.H_cur \ c4HB E st v i, (E b ∩ E c).Nonempty ∧ actOn E BV st x c i)
              then (1 : ℝ) else 0)) by congr 1; ext x; exact hg_eq x,
          prodExp_sum pc B0u]
      have hterm : ∀ b ∈ B0u, prodExp pc (fun x => c4wB E st v i b *
          (if (∃ c ∈ st.H_cur \ c4HB E st v i, (E b ∩ E c).Nonempty ∧ actOn E BV st x c i)
            then (1 : ℝ) else 0)) ≤ c4wB E st v i b * ((r : ℝ) * η) := by
        intro b _
        rw [prodExp_mul_left]
        refine mul_le_mul_of_nonneg_left ?_ (c4_wB_nonneg E st v i b)
        let Cb := (st.H_cur \ c4HB E st v i).filter
          (fun c => (E b ∩ E c).Nonempty ∧ i ∈ st.L_cur c)
        let Tb := Cb.image (fun c => coordEquivFin V m D (.act c i))
        have hinj : Function.Injective (fun c : Fin m => coordEquivFin V m D (.act c i)) := by
          intro c1 c2 h; have := (coordEquivFin V m D).injective h; injection this
        have hpred : ∀ x, (∃ c ∈ st.H_cur \ c4HB E st v i,
            (E b ∩ E c).Nonempty ∧ actOn E BV st x c i) ↔ (∃ k ∈ Tb, x k = true) := by
          intro x; constructor
          · rintro ⟨c, hcS, hne, _, hcL, hcx⟩
            exact ⟨coordEquivFin V m D (.act c i),
              Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcS, hne, hcL⟩, rfl⟩, hcx⟩
          · rintro ⟨k, hkT, hkx⟩
            rcases Finset.mem_image.mp hkT with ⟨c, hcF, rfl⟩
            rcases Finset.mem_filter.mp hcF with ⟨hcS, hne, hcL⟩
            exact ⟨c, hcS, hne, (Finset.mem_sdiff.mp hcS).1, hcL, hkx⟩
        have h1 : prodExp pc (fun x => if (∃ c ∈ st.H_cur \ c4HB E st v i,
              (E b ∩ E c).Nonempty ∧ actOn E BV st x c i) then (1 : ℝ) else 0) =
            prodExp pc (fun x => if (∃ k ∈ Tb, x k = true) then (1 : ℝ) else 0) := by
          congr 1; ext x; simp only [hpred x]
        rw [h1]
        refine le_trans (prodExp_exists_bit_le hpc0 hpc1 Tb) ?_
        dsimp only [Tb]
        rw [Finset.sum_image (fun c1 _ c2 _ h => hinj h)]
        calc ∑ c ∈ Cb, pc (coordEquivFin V m D (.act c i))
            = ∑ _c ∈ Cb, p := Finset.sum_congr rfl fun c hc => by
                rcases Finset.mem_filter.mp hc with ⟨hcS, _, hcL⟩
                rcases Finset.mem_sdiff.mp hcS with ⟨hcH, hcNotHB⟩
                rw [hpc_out c hcNotHB]; simp [pCoordOf, hcH, hcL, p]
          _ = (Cb.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((st.H_cur.filter (fun c => (E c ∩ E b).Nonempty ∧ i ∈ st.L_cur c)).card : ℝ) * p := by
              have hsub : Cb ⊆ st.H_cur.filter (fun c => (E c ∩ E b).Nonempty ∧ i ∈ st.L_cur c) := by
                intro c hc
                rcases Finset.mem_filter.mp hc with ⟨hcS, hne, hcL⟩
                rw [Finset.inter_comm] at hne
                exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hcS).1, hne, hcL⟩
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (pAct_pos ctx).le
          _ ≤ ((E b).card : ℝ) * η := sum_inter_mul_pAct_le ctx (E b) i
          _ ≤ (r : ℝ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast ctx.hcard b) hη0.le
      calc ∑ b ∈ B0u, prodExp pc _
          ≤ ∑ b ∈ B0u, c4wB E st v i b * ((r : ℝ) * η) := Finset.sum_le_sum hterm
        _ = (∑ b ∈ B0u, c4wB E st v i b) * ((r : ℝ) * η) := by rw [← Finset.sum_mul]
        _ ≤ (2 * (r : ℝ) * η * DtV) * ((r : ℝ) * η) :=
            mul_le_mul_of_nonneg_right hB0u_w (by positivity)
        _ = 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV := by ring
    let wC : Fin m → ℝ := fun c =>
      ∑ b ∈ B0u.filter (fun b => (E b ∩ E c).Nonempty), c4wB E st v i b
    have hwC_le : ∀ c : Fin m, wC c ≤ (r : ℝ) ^ 2 := by
      intro c
      have hcard : (B0u.filter (fun b => (E b ∩ E c).Nonempty)).card ≤ (E c).card := by
        let Bc := B0u.filter (fun b => (E b ∩ E c).Nonempty)
        have hinj : ∀ b1 ∈ Bc, ∀ b2 ∈ Bc,
            (if h1 : (E b1 ∩ E c).Nonempty then h1.choose else v) =
            (if h2 : (E b2 ∩ E c).Nonempty then h2.choose else v) → b1 = b2 := by
          intro b1 hb1 b2 hb2 heq
          have hne1 := (Finset.mem_filter.mp hb1).2
          have hne2 := (Finset.mem_filter.mp hb2).2
          simp only [hne1, hne2, ↓reduceDIte] at heq
          let u := hne1.choose
          have hu1 : u ∈ E b1 := (Finset.mem_inter.mp hne1.choose_spec).1
          have hu2 : u ∈ E b2 := (Finset.mem_inter.mp (heq ▸ hne2.choose_spec)).1
          exact hB0u_uniq u b1 (Finset.mem_filter.mp hb1).1 b2 (Finset.mem_filter.mp hb2).1 hu1 hu2
        have hmaps : ∀ b ∈ Bc, (if h : (E b ∩ E c).Nonempty then h.choose else v) ∈ E c := by
          intro b hb
          have hne := (Finset.mem_filter.mp hb).2
          simp only [hne, ↓reduceDIte]
          exact (Finset.mem_inter.mp hne.choose_spec).2
        exact Finset.card_le_card_of_injOn _ hmaps hinj
      calc wC c ≤ ∑ _b ∈ B0u.filter (fun b => (E b ∩ E c).Nonempty), (r : ℝ) :=
            Finset.sum_le_sum fun b hb =>
              c4_wB_le_r ctx v i (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).1
        _ = ((B0u.filter (fun b => (E b ∩ E c).Nonempty)).card : ℝ) * (r : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((E c).card : ℝ) * (r : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg r)
        _ ≤ (r : ℝ) * (r : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast ctx.hcard c) (Nat.cast_nonneg r)
        _ = (r : ℝ) ^ 2 := by ring
    let c3 : Coord V m D → ℝ := fun u =>
      match u with
      | .act c j => if c ∈ st.H_cur \ c4HB E st v i ∧ j = i ∧ i ∈ st.L_cur c then wC c else 0
      | _ => 0
    have hc3_le : ∀ u, c3 u ≤ (r : ℝ) ^ 2 := fun u => by
      cases u with
      | act c j =>
        simp only [c3]; split_ifs
        · exact hwC_le c
        · positivity
      | _ => simp only [c3]; positivity
    have hlip3 : ∀ x u, |g3 (Function.update x (coordEquivFin V m D u) true) -
        g3 (Function.update x (coordEquivFin V m D u) false)| ≤ c3 u := by
      intro x u
      cases u with
      | act c j =>
        by_cases hcond : c ∈ st.H_cur \ c4HB E st v i ∧ j = i ∧ i ∈ st.L_cur c
        · rcases hcond with ⟨hcS, hji, hcL⟩; subst j
          simp only [c3, hcS, hcL, and_self, ↓reduceIte]
          dsimp only [g3]
          rw [Finset.sum_filter (s := B0u), Finset.sum_filter (s := B0u), ← Finset.sum_sub_distrib]
          calc |∑ b ∈ B0u, _| ≤ ∑ b ∈ B0u,
                |(if (∃ c' ∈ st.H_cur \ c4HB E st v i, (E b ∩ E c').Nonempty ∧
                    actOn E BV st (Function.update x (coordEquivFin V m D (.act c i)) true) c' i)
                  then c4wB E st v i b else 0) -
                 (if (∃ c' ∈ st.H_cur \ c4HB E st v i, (E b ∩ E c').Nonempty ∧
                    actOn E BV st (Function.update x (coordEquivFin V m D (.act c i)) false) c' i)
                  then c4wB E st v i b else 0)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ b ∈ B0u, if (E b ∩ E c).Nonempty then c4wB E st v i b else 0 := by
                refine Finset.sum_le_sum fun b _ => ?_
                by_cases hne : (E b ∩ E c).Nonempty
                · rw [if_pos hne]
                  have hnn := c4_wB_nonneg E st v i b
                  split_ifs <;> simp [abs_of_nonneg hnn, hnn]
                · rw [if_neg hne]
                  have hiff : (∃ c' ∈ st.H_cur \ c4HB E st v i, (E b ∩ E c').Nonempty ∧
                        actOn E BV st (Function.update x (coordEquivFin V m D (.act c i)) true) c' i) ↔
                      (∃ c' ∈ st.H_cur \ c4HB E st v i, (E b ∩ E c').Nonempty ∧
                        actOn E BV st (Function.update x (coordEquivFin V m D (.act c i)) false) c' i) := by
                    refine exists_congr fun c' => and_congr_right fun _ => and_congr_right fun hne' => ?_
                    have hc'c : c' ≠ c := fun h => hne (h ▸ hne')
                    have hne_c : coordEquivFin V m D (.act c' i) ≠ coordEquivFin V m D (.act c i) := by
                      intro h; exact hc'c (by injection ((coordEquivFin V m D).injective h))
                    simp [actOn, actB, Function.update_of_ne hne_c]
                  simp only [hiff, sub_self, abs_zero, le_rfl]
            _ = wC c := by dsimp only [wC]; rw [← Finset.sum_filter (s := B0u)]
        · simp only [c3, hcond, ↓reduceIte]
          have heq : g3 (Function.update x (coordEquivFin V m D (.act c j)) true) =
              g3 (Function.update x (coordEquivFin V m D (.act c j)) false) := by
            dsimp only [g3]; congr 1; ext b; simp only [Finset.mem_filter]
            refine and_congr_right fun _ => exists_congr fun c' =>
              and_congr_right fun hc'S => and_congr_right fun _ => ?_
            by_cases hcj : c' = c ∧ j = i
            · rcases hcj with ⟨rfl, hji⟩; subst j
              by_cases hcL : i ∈ st.L_cur c'
              · exact absurd ⟨hc'S, rfl, hcL⟩ hcond
              · simp [actOn, hcL]
            · have hne_c : coordEquivFin V m D (.act c' i) ≠ coordEquivFin V m D (.act c j) := by
                intro h; have := (coordEquivFin V m D).injective h; injection this with h1 h2'
                exact hcj ⟨h1, h2'.symm⟩
              simp [actOn, actB, Function.update_of_ne hne_c]
          rw [heq, sub_self, abs_zero]
      | thin c j =>
        simp only [c3]
        have heq : g3 (Function.update x (coordEquivFin V m D (.thin c j)) true) =
            g3 (Function.update x (coordEquivFin V m D (.thin c j)) false) := by
          dsimp only [g3]; congr 1; ext b; simp only [Finset.mem_filter]
          refine and_congr_right fun _ => exists_congr fun c' =>
            and_congr_right fun _ => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act c' i) ≠ coordEquivFin V m D (.thin c j) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
      | dum w j =>
        simp only [c3]
        have heq : g3 (Function.update x (coordEquivFin V m D (.dum w j)) true) =
            g3 (Function.update x (coordEquivFin V m D (.dum w j)) false) := by
          dsimp only [g3]; congr 1; ext b; simp only [Finset.mem_filter]
          refine and_congr_right fun _ => exists_congr fun c' =>
            and_congr_right fun _ => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act c' i) ≠ coordEquivFin V m D (.dum w j) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
      | ph c =>
        simp only [c3]
        have heq : g3 (Function.update x (coordEquivFin V m D (.ph c)) true) =
            g3 (Function.update x (coordEquivFin V m D (.ph c)) false) := by
          dsimp only [g3]; congr 1; ext b; simp only [Finset.mem_filter]
          refine and_congr_right fun _ => exists_congr fun c' =>
            and_congr_right fun _ => and_congr_right fun _ => ?_
          have hne_c : coordEquivFin V m D (.act c' i) ≠ coordEquivFin V m D (.ph c) := by
            intro h; exact nomatch (coordEquivFin V m D).injective h
          simp [actOn, actB, Function.update_of_ne hne_c]
        rw [heq, sub_self, abs_zero]
    have hV3 : ∑ u : Coord V m D, pc (coordEquivFin V m D u) * (c3 u) ^ 2 ≤
        2 * (r : ℝ) ^ 4 * η ^ 2 * DtV := by
      rw [sum_coord_eq]
      have h0_1 : ∑ c : Fin m, ∑ j : Fin D, pc (coordEquivFin V m D (.thin c j)) *
          (c3 (.thin c j)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c3]
      have h0_2 : ∑ w : V, ∑ j : Fin D, pc (coordEquivFin V m D (.dum w j)) *
          (c3 (.dum w j)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [c3]
      have h0_3 : ∑ c : Fin m, pc (coordEquivFin V m D (.ph c)) *
          (c3 (.ph c)) ^ 2 = 0 := Finset.sum_eq_zero fun _ _ => by simp [c3]
      rw [h0_1, h0_2, h0_3, add_zero, add_zero, add_zero]
      let Cout := (st.H_cur \ c4HB E st v i).filter (fun c => i ∈ st.L_cur c)
      calc ∑ c : Fin m, ∑ j : Fin D, pc (coordEquivFin V m D (.act c j)) * (c3 (.act c j)) ^ 2
          = ∑ c ∈ Cout, p * (wC c) ^ 2 := by
            rw [← Finset.sum_subset (Finset.subset_univ Cout)]
            · refine Finset.sum_congr rfl fun c hc => ?_
              rcases Finset.mem_filter.mp hc with ⟨hcS, hcL⟩
              rcases Finset.mem_sdiff.mp hcS with ⟨hcH, hcNotHB⟩
              rw [Finset.sum_eq_single i]
              · rw [hpc_out c hcNotHB]; simp [c3, hcS, hcL, pCoordOf, hcH, hcNotHB, p]
              · intro j _ hne; simp [c3, hne]
              · intro h; exact absurd (Finset.mem_univ i) h
            · intro c _ hc
              refine Finset.sum_eq_zero fun j _ => ?_
              have hnot : ¬ (c ∈ st.H_cur \ c4HB E st v i ∧ j = i ∧ i ∈ st.L_cur c) := by
                rintro ⟨hcS, _, hcL⟩; exact hc (Finset.mem_filter.mpr ⟨hcS, hcL⟩)
              simp only [c3]; rw [if_neg hnot]; simp
        _ ≤ ∑ c ∈ Cout, (r : ℝ) ^ 2 * (p * wC c) := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hw0 : 0 ≤ wC c := Finset.sum_nonneg fun b _ => c4_wB_nonneg E st v i b
            have hwle := hwC_le c
            have hp_nn : 0 ≤ p := (pAct_pos ctx).le
            calc p * (wC c) ^ 2 = wC c * (p * wC c) := by ring
              _ ≤ (r : ℝ) ^ 2 * (p * wC c) :=
                  mul_le_mul_of_nonneg_right hwle (mul_nonneg hp_nn hw0)
        _ = (r : ℝ) ^ 2 * (∑ c ∈ Cout, ∑ b ∈ B0u, if (E b ∩ E c).Nonempty then p * c4wB E st v i b else 0) := by
            rw [← Finset.mul_sum]; congr 1
            refine Finset.sum_congr rfl fun c _ => ?_
            dsimp only [wC]; rw [Finset.mul_sum, Finset.sum_filter (s := B0u)]
        _ = (r : ℝ) ^ 2 * (∑ b ∈ B0u, c4wB E st v i b *
              (((Cout.filter (fun c => (E b ∩ E c).Nonempty)).card : ℝ) * p)) := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (r : ℝ) ^ 2 * (∑ b ∈ B0u, c4wB E st v i b * ((r : ℝ) * η)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (by positivity)
            refine mul_le_mul_of_nonneg_left ?_ (c4_wB_nonneg E st v i b)
            have hsub : Cout.filter (fun c => (E b ∩ E c).Nonempty) ⊆
                st.H_cur.filter (fun c => (E c ∩ E b).Nonempty ∧ i ∈ st.L_cur c) := by
              intro c hc
              rcases Finset.mem_filter.mp hc with ⟨hcOut, hne⟩
              rcases Finset.mem_filter.mp hcOut with ⟨hcS, hcL⟩
              rw [Finset.inter_comm] at hne
              exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hcS).1, hne, hcL⟩
            calc (((Cout.filter (fun c => (E b ∩ E c).Nonempty)).card : ℝ) * p)
                ≤ ((st.H_cur.filter (fun c => (E c ∩ E b).Nonempty ∧ i ∈ st.L_cur c)).card : ℝ) * p :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (pAct_pos ctx).le
              _ ≤ ((E b).card : ℝ) * η := sum_inter_mul_pAct_le ctx (E b) i
              _ ≤ (r : ℝ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast ctx.hcard b) hη0.le
        _ = (r : ℝ) ^ 2 * ((∑ b ∈ B0u, c4wB E st v i b) * ((r : ℝ) * η)) := by
            rw [← Finset.sum_mul]
        _ ≤ (r : ℝ) ^ 2 * ((2 * (r : ℝ) * η * DtV) * ((r : ℝ) * η)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB0u_w (by positivity)) (by positivity)
        _ = 2 * (r : ℝ) ^ 4 * η ^ 2 * DtV := by ring
    let t3 := 2 * (r : ℝ) ^ 2 * η ^ 2 * DtV
    have ht3_pos : 0 < t3 := by positivity
    have hV3_nn : 0 ≤ ∑ u : Coord V m D, pc (coordEquivFin V m D u) * (c3 u) ^ 2 :=
      Finset.sum_nonneg fun u _ => mul_nonneg (hpc0 _) (sq_nonneg _)
    have htail := prodProb_upper_tail_coord_of_bounds hpc0 hpc1 g3 c3 ((r : ℝ) ^ 2) hc3_le
      (by positivity) hlip3 ht3_pos hμ3 hV3
      (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hV3_nn) (by positivity))
    refine le_trans (Conc.prodProb_mono hpc0 hpc1 fun x hx => ?_) (le_trans htail ?_)
    · dsimp only [t3] at *; linarith
    · apply Real.exp_le_exp.mpr
      rw [neg_le_neg_iff]
      have hden_pos : 0 < 4 * (2 * (r : ℝ) ^ 4 * η ^ 2 * DtV) + 2 * (r : ℝ) ^ 2 * t3 := by positivity
      rw [div_le_div_iff₀ (by norm_num) hden_pos]
      dsimp only [t3]
      have hη1 : η ≤ 1 := le_trans hη_le (by norm_num)
      have h1 : η ^ 3 * DtV * (12 * (r : ℝ) ^ 4 * η ^ 2 * DtV) ≤
          12 * (r : ℝ) ^ 4 * η ^ 4 * DtV ^ 2 := by
        have : η ^ 3 * DtV * (12 * (r : ℝ) ^ 4 * η ^ 2 * DtV) =
            (12 * (r : ℝ) ^ 4 * η ^ 4 * DtV ^ 2) * η := by ring
        rw [this]; nlinarith [show 0 ≤ (r : ℝ) ^ 4 * η ^ 4 * DtV ^ 2 by positivity]
      have hbase : 0 ≤ (r : ℝ) ^ 4 * η ^ 4 * DtV ^ 2 := by positivity
      nlinarith

/-- **(C4)**: Exponential upper tail on `|availSetNextNoV x v i \ availSetActNoV x v i|`. -/
theorem prodProb_availSetNextNoV_sdiff_act_gt
    {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) :
    prodProb (pVec E BV st r η (pAct r η D0 t ε_t))
      (fun x => ((availSetNextNoV E BV st x v i \ availSetActNoV E BV st x v i).card : ℝ) >
        24 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t) ≤
      8 * Real.exp (-(η ^ 3 / (10 * (r : ℝ) ^ 2) * Dt r η D0 t)) := by
  classical
  let pv := pVec E BV st r η (pAct r η D0 t ε_t)
  let DtV := Dt r η D0 t
  have hp0 : ∀ k, 0 ≤ pv k := pVec_nonneg ctx
  have hp1 : ∀ k, pv k ≤ 1 := pVec_le_one ctx
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  have hη0 : 0 < η := ctx.hη0
  have hDt_pos : 0 < DtV := by dsimp only [DtV, Dt]; linarith [ctx.hDt_ge1]
  let GoodB : (Fin (Fintype.card (Coord V m D)) → Bool) → Prop :=
    fun x0 => c4WbSum E BV st v i x0 ≤ 2 * (r : ℝ) * η * DtV
  have hdet : ∀ x,
      ((availSetNextNoV E BV st x v i \ availSetActNoV E BV st x v i).card : ℝ) ≤
      (((c4Evi E st v i).filter
        (fun a => a ∈ (nextState E BV st x).H_cur \ H_act E BV st x)).card : ℝ) +
      c4FB1 E BV st v i x + c4FB2 E BV st v i x + c4FB3 E BV st v i x := by
    intro x
    let SA := (c4Evi E st v i).filter (fun a => a ∈ (nextState E BV st x).H_cur \ H_act E BV st x)
    let SB := (c4Evi E st v i).filter (fun a =>
      a ∈ H_act E BV st x ∧ ¬ Disjoint (E a \ {v}) (U_act E BV st x i) ∧
      Disjoint (E a \ {v}) ((nextState E BV st x).U_cur i))
    have hsub_AB : availSetNextNoV E BV st x v i \ availSetActNoV E BV st x v i ⊆ SA ∪ SB := by
      intro a ha
      rcases Finset.mem_sdiff.mp ha with ⟨haNext, haNotAct⟩
      rcases Finset.mem_filter.mp haNext with ⟨haE, haH_next, hdisj_next, hthin⟩
      by_cases haH_act : a ∈ H_act E BV st x
      · apply Finset.mem_union_right
        have hnot_disj : ¬ Disjoint (E a \ {v}) (U_act E BV st x i) := fun hdisj =>
          haNotAct (Finset.mem_filter.mpr ⟨haE, haH_act, hdisj, hthin⟩)
        exact Finset.mem_filter.mpr ⟨haE, haH_act, hnot_disj, hdisj_next⟩
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨haE, Finset.mem_sdiff.mpr ⟨haH_next, haH_act⟩⟩
    have hSB_le : (SB.card : ℝ) ≤ c4FB1 E BV st v i x + c4FB2 E BV st v i x + c4FB3 E BV st v i x := by
      let Bconf := (c4HB E st v i).filter (fun b => actOn E BV st x b i ∧ conflict E BV st x b i)
      have hsub_SB : SB ⊆ Bconf.biUnion (fun b => (c4Evi E st v i).filter (fun a => (E a ∩ E b).Nonempty)) := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haE, haH_act, hnot_disj, hdisj_next⟩
        rw [Finset.not_disjoint_iff] at hnot_disj
        rcases hnot_disj with ⟨u, huEa, huUact⟩
        have huNotUnext : u ∉ (nextState E BV st x).U_cur i :=
          Finset.disjoint_left.mp hdisj_next huEa
        obtain ⟨b, hbH, hub, hact_b, hconf_b⟩ :=
          exists_conflict_of_mem_U_act_sdiff_next (Finset.mem_sdiff.mpr ⟨huUact, huNotUnext⟩)
        have hba : b ≠ a := by
          intro h; subst h
          have := (Finset.mem_filter.mp haH_act).2.2 i hact_b.2.1
          exact this hact_b
        have huv : u ≠ v := by
          have := (Finset.mem_sdiff.mp huEa).2; simpa using this
        have hva : v ∈ E a := (Finset.mem_filter.mp haE).2.1
        have hua : u ∈ E a := (Finset.mem_sdiff.mp huEa).1
        have hv_not_b : v ∉ E b := fun hvb =>
          hba.symm (ctx.hlin.2 v u huv.symm a b hva hua hvb hub)
        have hbNotE : b ∉ c4Evi E st v i := fun h => hv_not_b (Finset.mem_filter.mp h).2.1
        have hne_ab : (E a ∩ E b).Nonempty := ⟨u, Finset.mem_inter.mpr ⟨hua, hub⟩⟩
        have hbHB : b ∈ c4HB E st v i :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbH, hbNotE⟩, hact_b.2.1, ⟨a, haE, hne_ab⟩⟩
        exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hbHB, hact_b, hconf_b⟩,
          Finset.mem_filter.mpr ⟨haE, hne_ab⟩⟩
      have hcard_SB : (SB.card : ℝ) ≤ ∑ b ∈ Bconf, c4wB E st v i b := by
        have hnat : SB.card ≤ ∑ b ∈ Bconf, ((c4Evi E st v i).filter (fun a => (E a ∩ E b).Nonempty)).card :=
          le_trans (Finset.card_le_card hsub_SB) Finset.card_biUnion_le
        unfold c4wB; exact_mod_cast hnat
      let B1 := (c4HB E st v i).filter (fun b =>
        actOn E BV st x b i ∧ ∃ j ∈ st.L_cur b \ {i}, actOn E BV st x b j)
      let B2 := (c4HB E st v i).filter (fun b =>
        actOn E BV st x b i ∧ ∃ u ∈ E b, 2 ≤ c4dB E BV st v i x u)
      let B3 := (c4HB E st v i).filter (fun b =>
        actOn E BV st x b i ∧ (∀ u ∈ E b, c4dB E BV st v i x u ≤ 1) ∧
        ∃ c ∈ st.H_cur \ c4HB E st v i, (E b ∩ E c).Nonempty ∧ actOn E BV st x c i)
      have hsub_B : Bconf ⊆ B1 ∪ B2 ∪ B3 := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbHB, hact_b, hconf_b⟩
        rcases hconf_b with ⟨j, hjL, hji, hact_j⟩ | ⟨c, hcH, hcb, hne_bc, hact_c⟩
        · apply Finset.mem_union_left; apply Finset.mem_union_left
          exact Finset.mem_filter.mpr ⟨hbHB, hact_b, j,
            Finset.mem_sdiff.mpr ⟨hjL, by simpa using hji⟩, hact_j⟩
        · by_cases hd2 : ∃ u ∈ E b, 2 ≤ c4dB E BV st v i x u
          · apply Finset.mem_union_left; apply Finset.mem_union_right
            exact Finset.mem_filter.mpr ⟨hbHB, hact_b, hd2⟩
          · push_neg at hd2
            have hd1 : ∀ u ∈ E b, c4dB E BV st v i x u ≤ 1 := fun u hu => by
              have := hd2 u hu; omega
            have hcNotHB : c ∉ c4HB E st v i := by
              intro hcHB
              rcases hne_bc with ⟨u, hu⟩
              rcases Finset.mem_inter.mp hu with ⟨hub, huc⟩
              have hpair : ({b, c} : Finset (Fin m)) ⊆
                  (c4HB E st v i).filter (fun e => u ∈ E e ∧ actOn E BV st x e i) := by
                intro e he
                simp only [Finset.mem_insert, Finset.mem_singleton] at he
                rcases he with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨hbHB, hub, hact_b⟩
                · exact Finset.mem_filter.mpr ⟨hcHB, huc, hact_c⟩
              have h2le : 2 ≤ c4dB E BV st v i x u := by
                calc 2 = ({b, c} : Finset (Fin m)).card := (Finset.card_pair hcb.symm).symm
                  _ ≤ c4dB E BV st v i x u := Finset.card_le_card hpair
              have := hd1 u hub; omega
            apply Finset.mem_union_right
            exact Finset.mem_filter.mpr ⟨hbHB, hact_b, hd1, c,
              Finset.mem_sdiff.mpr ⟨hcH, hcNotHB⟩, hne_bc, hact_c⟩
      have hB2_le : ∑ b ∈ B2, c4wB E st v i b ≤ c4FB2 E BV st v i x := by
        unfold c4FB2
        calc ∑ b ∈ B2, c4wB E st v i b
            ≤ ∑ b ∈ B2, ∑ u : V, if u ∈ E b ∧ 2 ≤ c4dB E BV st v i x u then c4wB E st v i b else 0 := by
              refine Finset.sum_le_sum fun b hb => ?_
              rcases (Finset.mem_filter.mp hb).2.2 with ⟨u0, hu0, h2le⟩
              have hle := Finset.single_le_sum
                (f := fun u : V => if u ∈ E b ∧ 2 ≤ c4dB E BV st v i x u then c4wB E st v i b else 0)
                (fun u _ => by dsimp only; split_ifs; exact c4_wB_nonneg E st v i b; exact le_rfl)
                (Finset.mem_univ u0)
              simpa [hu0, h2le] using hle
          _ = ∑ u : V, ∑ b ∈ B2, if u ∈ E b ∧ 2 ≤ c4dB E BV st v i x u then c4wB E st v i b else 0 :=
              Finset.sum_comm
          _ ≤ ∑ u : V, if 2 ≤ c4dB E BV st v i x u then
                ∑ b ∈ (c4HB E st v i).filter (fun b => u ∈ E b ∧ actOn E BV st x b i), c4wB E st v i b
                else 0 := by
              refine Finset.sum_le_sum fun u _ => ?_
              by_cases h2u : 2 ≤ c4dB E BV st v i x u
              · rw [if_pos h2u]
                have hsub : B2.filter (fun b => u ∈ E b) ⊆
                    (c4HB E st v i).filter (fun b => u ∈ E b ∧ actOn E BV st x b i) := by
                  intro b hb
                  rcases Finset.mem_filter.mp hb with ⟨hb2, hub⟩
                  rcases Finset.mem_filter.mp hb2 with ⟨hbHB, hact_b, _⟩
                  exact Finset.mem_filter.mpr ⟨hbHB, hub, hact_b⟩
                calc ∑ b ∈ B2, (if u ∈ E b ∧ 2 ≤ c4dB E BV st v i x u then c4wB E st v i b else 0)
                    = ∑ b ∈ B2.filter (fun b => u ∈ E b), c4wB E st v i b := by
                      rw [Finset.sum_filter (s := B2)]; refine Finset.sum_congr rfl fun b _ => by simp [h2u]
                  _ ≤ ∑ b ∈ (c4HB E st v i).filter (fun b => u ∈ E b ∧ actOn E BV st x b i), c4wB E st v i b :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => c4_wB_nonneg E st v i b
              · rw [if_neg h2u]
                exact le_of_eq (Finset.sum_eq_zero fun b _ => by simp [h2u])
      calc (SB.card : ℝ) ≤ ∑ b ∈ Bconf, c4wB E st v i b := hcard_SB
        _ ≤ ∑ b ∈ B1 ∪ B2 ∪ B3, c4wB E st v i b :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_B fun b _ _ => c4_wB_nonneg E st v i b
        _ ≤ (∑ b ∈ B1 ∪ B2, c4wB E st v i b) + ∑ b ∈ B3, c4wB E st v i b :=
            sum_union_le_of_nonneg (fun b _ => c4_wB_nonneg E st v i b)
        _ ≤ (∑ b ∈ B1, c4wB E st v i b) + (∑ b ∈ B2, c4wB E st v i b) + ∑ b ∈ B3, c4wB E st v i b := by
            have h12 : ∑ b ∈ B1 ∪ B2, c4wB E st v i b ≤
                (∑ b ∈ B1, c4wB E st v i b) + ∑ b ∈ B2, c4wB E st v i b :=
              sum_union_le_of_nonneg (fun b _ => c4_wB_nonneg E st v i b)
            linarith
        _ ≤ c4FB1 E BV st v i x + c4FB2 E BV st v i x + c4FB3 E BV st v i x := by
            have hB1_eq : ∑ b ∈ B1, c4wB E st v i b = c4FB1 E BV st v i x := rfl
            have hB3_eq : ∑ b ∈ B3, c4wB E st v i b = c4FB3 E BV st v i x := rfl
            linarith
    have hcard_AB : ((availSetNextNoV E BV st x v i \ availSetActNoV E BV st x v i).card : ℝ) ≤
        (SA.card : ℝ) + (SB.card : ℝ) := by
      have hnat : (availSetNextNoV E BV st x v i \ availSetActNoV E BV st x v i).card ≤
          SA.card + SB.card := le_trans (Finset.card_le_card hsub_AB) (Finset.card_union_le _ _)
      exact_mod_cast hnat
    linarith
  have h1 : prodProb pv (fun x =>
      ((availSetNextNoV E BV st x v i \ availSetActNoV E BV st x v i).card : ℝ) >
        24 * (r : ℝ) ^ 2 * η ^ 2 * DtV) ≤
      prodProb pv (fun x =>
        (((c4Evi E st v i).filter (fun a => a ∈ (nextState E BV st x).H_cur \ H_act E BV st x)).card : ℝ) >
          12 * (r : ℝ) ^ 2 * η ^ 2 * DtV ∨
        (c4FB2 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV ∨
        ((¬ GoodB x) ∨
        ((GoodB x ∧ c4FB1 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) ∨
        (GoodB x ∧ c4FB3 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV))))) := by
    refine Conc.prodProb_mono hp0 hp1 fun x hx => ?_
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨hA, hB2, hg, hB1, hB3⟩
    have := hB1 hg
    have := hB3 hg
    linarith [hdet x, show (0 : ℝ) ≤ (r : ℝ) ^ 2 * η ^ 2 * DtV by positivity]
  have u1 := Conc.prodProb_or_le hp0 hp1
    (fun x => (((c4Evi E st v i).filter (fun a => a ∈ (nextState E BV st x).H_cur \ H_act E BV st x)).card : ℝ) >
      12 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
    (fun x => c4FB2 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV ∨
      ((¬ GoodB x) ∨
      ((GoodB x ∧ c4FB1 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) ∨
      (GoodB x ∧ c4FB3 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV))))
  have u2 := Conc.prodProb_or_le hp0 hp1
    (fun x => c4FB2 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
    (fun x => (¬ GoodB x) ∨
      ((GoodB x ∧ c4FB1 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) ∨
      (GoodB x ∧ c4FB3 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)))
  have u3 := Conc.prodProb_or_le hp0 hp1
    (fun x => ¬ GoodB x)
    (fun x => (GoodB x ∧ c4FB1 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV) ∨
      (GoodB x ∧ c4FB3 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV))
  have u4 := Conc.prodProb_or_le hp0 hp1
    (fun x => GoodB x ∧ c4FB1 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
    (fun x => GoodB x ∧ c4FB3 E BV st v i x > 4 * (r : ℝ) ^ 2 * η ^ 2 * DtV)
  have hbA : prodProb pv (fun x => (((c4Evi E st v i).filter
      (fun a => a ∈ (nextState E BV st x).H_cur \ H_act E BV st x)).card : ℝ) >
      12 * (r : ℝ) ^ 2 * η ^ 2 * DtV) ≤
      4 * Real.exp (-(η ^ 3 / (10 * (r : ℝ) ^ 2) * DtV)) :=
    le_trans (prodProb_Evi_H_next_sdiff_act_gt ctx v i)
      (mul_le_mul_of_nonneg_left (c4_exp_weaken hr1 hη0 hDt_pos) (by norm_num))
  have hb2 := c4_fb2_bound ctx v i
  have hbG := c4_notGoodB_bound ctx v i
  have hb1 := c4_fb1_bound ctx v i
  have hb3 := c4_fb3_bound ctx v i
  dsimp only [pv, DtV, GoodB] at h1 u1 u2 u3 u4 hbA
  linarith

end ConfC4PartB

end ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepConf3B
