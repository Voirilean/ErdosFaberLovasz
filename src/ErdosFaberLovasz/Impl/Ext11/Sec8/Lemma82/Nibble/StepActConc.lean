import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepModel
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepAct

/-!
# Concentration Bounds for Activation-Only Quantities in the Rödl Nibble Step

Proves exponential tail bounds for all 6 conflict-free quantities:
1. `dumAdd`: new dummy-covered vertices in colour `i`,
2. `phAdd`: new phantom-deleted edges incident to vertex `w`,
3. `|S \ U_act x i|`: pseudorandomness of activation-only uncovered vertices,
4. `|(H_act x).filter (w ∈ E ·)|`: activation-only surviving degree at vertex `w`,
5. `|L_act x a|`: activation-only surviving colour list of edge `a`,
6. `|availSetActNoV x v i|`: activation-only surviving available degree at `(v, i)`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepActConc

open scoped BigOperators
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Conc
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepModel
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepAct

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

/-- Symmetric difference bound on `Finset.card` in `ℝ`. -/
lemma abs_card_sub_le {α : Type*} [DecidableEq α] (A B C : Finset α)
    (h1 : A \ B ⊆ C) (h2 : B \ A ⊆ C) :
    |(A.card : ℝ) - (B.card : ℝ)| ≤ (C.card : ℝ) := by
  have hAB : A.card ≤ B.card + C.card := by
    calc A.card ≤ (B ∪ (A \ B)).card :=
          Finset.card_le_card (fun x hx => by
            by_cases h : x ∈ B
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))
      _ ≤ B.card + (A \ B).card := Finset.card_union_le _ _
      _ ≤ B.card + C.card := Nat.add_le_add_left (Finset.card_le_card h1) _
  have hBA : B.card ≤ A.card + C.card := by
    calc B.card ≤ (A ∪ (B \ A)).card :=
          Finset.card_le_card (fun x hx => by
            by_cases h : x ∈ A
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))
      _ ≤ A.card + (B \ A).card := Finset.card_union_le _ _
      _ ≤ A.card + C.card := Nat.add_le_add_left (Finset.card_le_card h2) _
  have hAB' : (A.card : ℝ) ≤ (B.card : ℝ) + (C.card : ℝ) := by exact_mod_cast hAB
  have hBA' : (B.card : ℝ) ≤ (A.card : ℝ) + (C.card : ℝ) := by exact_mod_cast hBA
  rw [abs_le]
  constructor <;> linarith

/-- Monotonicity of `prodProb` when `P x → Q x`. -/
lemma prodProb_mono {N : ℕ} {p : Fin N → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    {P Q : (Fin N → Bool) → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x, P x → Q x) :
    prodProb p P ≤ prodProb p Q := by
  unfold prodProb
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hPQ x (Finset.mem_filter.mp hx).2⟩
  · intro x _ _
    exact prodWeight_nonneg hp0 hp1 x

/-- Decomposition of a sum over `Coord V m D` into its 4 constructors. -/
lemma sum_coord_eq {f : Coord V m D → ℝ} :
    ∑ c : Coord V m D, f c =
      (∑ a : Fin m, ∑ i : Fin D, f (.act a i)) +
      (∑ a : Fin m, ∑ i : Fin D, f (.thin a i)) +
      (∑ v : V, ∑ i : Fin D, f (.dum v i)) +
      (∑ a : Fin m, f (.ph a)) := by
  let sAct : Finset (Coord V m D) :=
    (Finset.univ : Finset (Fin m)).biUnion fun a =>
      (Finset.univ : Finset (Fin D)).image fun i => Coord.act a i
  let sThin : Finset (Coord V m D) :=
    (Finset.univ : Finset (Fin m)).biUnion fun a =>
      (Finset.univ : Finset (Fin D)).image fun i => Coord.thin a i
  let sDum : Finset (Coord V m D) :=
    (Finset.univ : Finset V).biUnion fun v =>
      (Finset.univ : Finset (Fin D)).image fun i => Coord.dum v i
  let sPh : Finset (Coord V m D) :=
    (Finset.univ : Finset (Fin m)).image fun a => Coord.ph a
  have huniv : (Finset.univ : Finset (Coord V m D)) = ((sAct ∪ sThin) ∪ sDum) ∪ sPh := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_union, sAct, sThin, sDum, sPh,
      Finset.mem_biUnion, Finset.mem_image, true_and, true_iff]
    cases c with
    | act a i => exact Or.inl (Or.inl (Or.inl ⟨a, i, rfl⟩))
    | thin a i => exact Or.inl (Or.inl (Or.inr ⟨a, i, rfl⟩))
    | dum v i => exact Or.inl (Or.inr ⟨v, i, rfl⟩)
    | ph a => exact Or.inr ⟨a, rfl⟩
  have hd1 : Disjoint sAct sThin := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [sAct, sThin, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
  have hd2 : Disjoint (sAct ∪ sThin) sDum := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [sAct, sThin, sDum, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_univ, true_and] at h1 h2
    rcases h2 with ⟨_, _, rfl⟩
    rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hd3 : Disjoint ((sAct ∪ sThin) ∪ sDum) sPh := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [sAct, sThin, sDum, sPh, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_univ, true_and] at h1 h2
    rcases h2 with ⟨_, rfl⟩
    rcases h1 with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
  have hAct : ∑ c ∈ sAct, f c = ∑ a : Fin m, ∑ i : Fin D, f (.act a i) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_image (fun i1 _ i2 _ h => by injection h)]
    · intro a1 _ a2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro c h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨i2, _, h⟩
      injection h with ha _
      exact hne ha.symm
  have hThin : ∑ c ∈ sThin, f c = ∑ a : Fin m, ∑ i : Fin D, f (.thin a i) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_image (fun i1 _ i2 _ h => by injection h)]
    · intro a1 _ a2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro c h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨i2, _, h⟩
      injection h with ha _
      exact hne ha.symm
  have hDum : ∑ c ∈ sDum, f c = ∑ v : V, ∑ i : Fin D, f (.dum v i) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_image (fun i1 _ i2 _ h => by injection h)]
    · intro v1 _ v2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro c h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨i2, _, h⟩
      injection h with hv _
      exact hne hv.symm
  have hPh : ∑ c ∈ sPh, f c = ∑ a : Fin m, f (.ph a) := by
    rw [Finset.sum_image (fun a1 _ a2 _ h => by injection h)]
  rw [huniv, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1,
      hAct, hThin, hDum, hPh]

/-- Crude upper bound `p_dum v i ≤ η` for every `(v, i)`. -/
lemma pDum_le_η {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) (v : V) (i : Fin D) :
    pCoordOf E BV st r η (pAct r η D0 t ε_t) (.dum v i) ≤ η := by
  by_cases hv : v ∈ st.U_cur i
  · simp [pCoordOf, hv, ctx.hη0.le]
  · have h := pDum_le ctx i v hv
    have hη := η_le_inv_16000 ctx
    have hβ := ctx.hβ_ub
    have hε := ctx.hε_ub
    have hη0 := ctx.hη0.le
    calc pCoordOf E BV st r η (pAct r η D0 t ε_t) (.dum v i)
        ≤ (11 / 10 : ℝ) * ((3 * β + 2 * ε_t) * η + η ^ 2) := h
      _ = ((11 / 10 : ℝ) * (3 * β + 2 * ε_t + η)) * η := by ring
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right (by linarith) hη0
      _ = η := one_mul η

/-- Crude upper bound `p_ph a ≤ η` for every `a`. -/
lemma pPh_le_η {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) (a : Fin m) :
    pCoordOf E BV st r η (pAct r η D0 t ε_t) (.ph a) ≤ η := by
  by_cases ha : a ∈ st.H_cur
  · have h := pPh_le ctx a ha
    have hη := η_le_inv_16000 ctx
    have hβ := ctx.hβ_ub
    have hε := ctx.hε_ub
    have hη0 := ctx.hη0.le
    calc pCoordOf E BV st r η (pAct r η D0 t ε_t) (.ph a)
        ≤ (11 / 10 : ℝ) * ((2 * β + 2 * ε_t) * η + η ^ 2) := h
      _ = ((11 / 10 : ℝ) * (2 * β + 2 * ε_t + η)) * η := by ring
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right (by linarith) hη0
      _ = η := one_mul η
  · simp [pCoordOf, ha, ctx.hη0.le]

/-- Upper bound `p_thin a i ≤ r * η` for every `(a, i)`. -/
lemma pThin_le_r_mul_η {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) (a : Fin m) (i : Fin D) :
    pCoordOf E BV st r η (pAct r η D0 t ε_t) (.thin a i) ≤ (r : ℝ) * η := by
  dsimp only [pCoordOf]
  split_ifs
  · have h1 := one_sub_mul_le_pow ctx.hη0.le (le_trans (η_le_inv_16000 ctx) (by norm_num))
      (r - (E a).card)
    have hle : ((r - (E a).card : ℕ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast Nat.sub_le r (E a).card
    have hmul : ((r - (E a).card : ℕ) : ℝ) * η ≤ (r : ℝ) * η :=
      mul_le_mul_of_nonneg_right hle ctx.hη0.le
    linarith
  · exact mul_nonneg (Nat.cast_nonneg _) ctx.hη0.le

/-- Helper: `r * η ≤ 1 / 16000`. -/
lemma r_mul_η_le {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) :
    (r : ℝ) * η ≤ 1 / 16000 := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  calc (r : ℝ) * η ≤ (r : ℝ) * (1 / (16000 * (r : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left ctx.hη_ub (by positivity)
    _ ≤ 1 / 16000 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

/-- Helper: `r^2 * η ≤ 1 / 16000`. -/
lemma r_sq_mul_η_le {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) :
    (r : ℝ) ^ 2 * η ≤ 1 / 16000 := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  calc (r : ℝ) ^ 2 * η ≤ (r : ℝ) ^ 2 * (1 / (16000 * (r : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left ctx.hη_ub (by positivity)
    _ = 1 / 16000 := by field_simp; ring

/-- Helper: `(Fintype.card V : ℝ) ≥ 1` since `1 ≤ D ≤ n`. -/
lemma cardV_pos {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) :
    (0 : ℝ) < (Fintype.card V : ℝ) := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast ctx.hD_ge1
  linarith [ctx.hD_le_n]

/-- Helper: `0 < D0`. -/
lemma D0_pos {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) :
    0 < D0 := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast ctx.hD_ge1
  linarith [ctx.hD0_lo]

/-- Helper: `0 < Dt r η D0 t`. -/
lemma Dt_pos {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ} {st : NibbleState E BV}
    (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) :
    0 < Dt r η D0 t := by
  unfold Dt; linarith [ctx.hDt_ge1]

/-- Number of edges in `st.H_cur` with colour `i` available is at most `(1 + ε_t) * Dt * n`. -/
lemma card_edges_with_colour_le {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) (i : Fin D) :
    ((st.H_cur.filter (fun a => i ∈ st.L_cur a)).card : ℝ) ≤
      (1 + ε_t) * Dt r η D0 t * (Fintype.card V : ℝ) := by
  have hnat : (st.H_cur.filter (fun a => i ∈ st.L_cur a)).card ≤
      ∑ v : V, availDeg E st.H_cur st.L_cur v i := by
    have h1 : (st.H_cur.filter (fun a => i ∈ st.L_cur a)).card ≤
        ∑ a ∈ st.H_cur.filter (fun a => i ∈ st.L_cur a), (E a).card := by
      calc (st.H_cur.filter (fun a => i ∈ st.L_cur a)).card
          = ∑ _a ∈ st.H_cur.filter (fun a => i ∈ st.L_cur a), 1 := by simp
        _ ≤ ∑ a ∈ st.H_cur.filter (fun a => i ∈ st.L_cur a), (E a).card :=
            Finset.sum_le_sum fun a _ => Finset.Nonempty.card_pos (ctx.hlin.1 a)
    have h2 : ∑ a ∈ st.H_cur.filter (fun a => i ∈ st.L_cur a), (E a).card =
        ∑ v : V, availDeg E st.H_cur st.L_cur v i := by
      have hL : ∑ a ∈ st.H_cur.filter (fun a => i ∈ st.L_cur a), (E a).card =
          ∑ a ∈ st.H_cur.filter (fun a => i ∈ st.L_cur a),
            ∑ v : V, (if v ∈ E a then 1 else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp
      rw [hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold availDeg
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext a
      simp [and_left_comm, and_comm]
    omega
  have hcast : ((st.H_cur.filter (fun a => i ∈ st.L_cur a)).card : ℝ) ≤
      ∑ v : V, (availDeg E st.H_cur st.L_cur v i : ℝ) := by exact_mod_cast hnat
  refine le_trans hcast ?_
  calc ∑ v : V, (availDeg E st.H_cur st.L_cur v i : ℝ)
      ≤ ∑ _v : V, ((1 + ε_t) * Dt r η D0 t) := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hv : v ∈ st.U_cur i
          · have hzero : availDeg E st.H_cur st.L_cur v i = 0 := by
              unfold availDeg
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro a ha hcond
              exact Finset.disjoint_left.mp (st.hListDisj a ha i hcond.2) hcond.1 hv
            rw [hzero, Nat.cast_zero]
            have h1 : 0 ≤ 1 + ε_t := by linarith [ctx.hε0]
            exact mul_nonneg h1 (Dt_pos ctx).le
          · exact ctx.hinv.deg_ub i v hv
    _ = (1 + ε_t) * Dt r η D0 t * (Fintype.card V : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end Helpers

/-! ### 1. Concentration for `dumAdd` (new dummy vertices in colour `i`) -/
section DumAddConc

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

/-- Set of newly dummy-covered vertices in colour `i`. -/
noncomputable def dumAdd (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (x : Fin (Fintype.card (Coord V m D)) → Bool) (i : Fin D) :
    Finset V :=
  (Finset.univ \ st.U_cur i).filter (fun v => dumB x v i = true)

theorem prodProb_dumAdd_gt {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) (i : Fin D) :
    let pv := pVec E BV st r η (pAct r η D0 t ε_t)
    let n := (Fintype.card V : ℝ)
    prodProb pv (fun x => ((dumAdd E BV st x i).card : ℝ) >
        (4 * β * η + 3 * ε_t * η + 52 * (r : ℝ) ^ 2 * η ^ 2) * n) ≤
      Real.exp (-((r : ℝ) ^ 4 * η ^ 4 * n)) := by
  intro pv n
  let e := coordEquivFin V m D
  let S : Finset (Fin (Fintype.card (Coord V m D))) :=
    (Finset.univ \ st.U_cur i).image (fun v => e (.dum v i))
  have hinj : Function.Injective (fun v : V => e (.dum v i)) := by
    intro v1 v2 h
    have h1 := e.injective h
    injection h1
  have hcard_eq : ∀ x, (dumAdd E BV st x i).card = (S.filter (fun k => x k = true)).card := by
    intro x
    unfold dumAdd
    have himg : ((Finset.univ \ st.U_cur i).filter (fun v => dumB x v i = true)).image
        (fun v => e (.dum v i)) = S.filter (fun k => x k = true) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, S, dumB]
      constructor
      · rintro ⟨v, ⟨hv, hxv⟩, rfl⟩
        exact ⟨⟨v, hv, rfl⟩, hxv⟩
      · rintro ⟨⟨v, hv, rfl⟩, hxv⟩
        exact ⟨v, ⟨hv, hxv⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hinj]
  let μ := ∑ k ∈ S, pv k
  have hμ_le : μ ≤ (11 / 10 : ℝ) * ((3 * β + 2 * ε_t) * η + η ^ 2) * n := by
    have hsum : μ = ∑ v ∈ Finset.univ \ st.U_cur i,
        pCoordOf E BV st r η (pAct r η D0 t ε_t) (.dum v i) := by
      dsimp only [μ, S]
      rw [Finset.sum_image (fun v1 _ v2 _ h => hinj h)]
      refine Finset.sum_congr rfl fun v _ => pVec_apply _ _ _ _ _ _ _
    rw [hsum]
    calc ∑ v ∈ Finset.univ \ st.U_cur i,
            pCoordOf E BV st r η (pAct r η D0 t ε_t) (.dum v i)
        ≤ ∑ _v ∈ Finset.univ \ st.U_cur i,
            ((11 / 10 : ℝ) * ((3 * β + 2 * ε_t) * η + η ^ 2)) :=
            Finset.sum_le_sum fun v hv => pDum_le ctx i v (Finset.mem_sdiff.mp hv).2
      _ = (11 / 10 : ℝ) * ((3 * β + 2 * ε_t) * η + η ^ 2) *
            ((Finset.univ \ st.U_cur i).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ (11 / 10 : ℝ) * ((3 * β + 2 * ε_t) * η + η ^ 2) * n := by
            have hβ0 := ctx.hβ0; have hε0 := ctx.hε0; have hη0 := ctx.hη0
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle : (Finset.univ \ st.U_cur i).card ≤ Fintype.card V :=
              le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
            dsimp only [n]; exact_mod_cast hle
  have hμ_crude : μ ≤ η * n := by
    have hη := η_le_inv_16000 ctx
    have hβ := ctx.hβ_ub
    have hε := ctx.hε_ub
    have hη0 := ctx.hη0.le
    have hn0 : 0 ≤ n := (cardV_pos ctx).le
    calc μ ≤ ((11 / 10 : ℝ) * (3 * β + 2 * ε_t + η)) * (η * n) := by
            linarith [hμ_le]
      _ ≤ 1 * (η * n) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hη0 hn0)
      _ = η * n := one_mul _
  let dev : ℝ := 50 * (r : ℝ) ^ 2 * η ^ 2 * n
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ctx.hr)
  have hdev_pos : 0 < dev := by
    dsimp only [dev]; exact mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr_pos))
      (sq_pos_of_pos ctx.hη0)) (cardV_pos ctx)
  have hmono : prodProb pv (fun x => ((dumAdd E BV st x i).card : ℝ) >
        (4 * β * η + 3 * ε_t * η + 52 * (r : ℝ) ^ 2 * η ^ 2) * n) ≤
      prodProb pv (fun x => ((S.filter (fun k => x k = true)).card : ℝ) - μ > dev) := by
    refine prodProb_mono (pVec_nonneg ctx) (pVec_le_one ctx) fun x hx => ?_
    rw [← hcard_eq x]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
      nlinarith
    have hη2n : 0 ≤ η ^ 2 * n := mul_nonneg (sq_nonneg η) (cardV_pos ctx).le
    have h11 : (11 / 10 : ℝ) * η ^ 2 * n ≤ 2 * (r : ℝ) ^ 2 * η ^ 2 * n := by nlinarith
    have hβn : 0 ≤ β * η * n := mul_nonneg (mul_nonneg ctx.hβ0.le ctx.hη0.le) (cardV_pos ctx).le
    have hεn : 0 ≤ ε_t * η * n := mul_nonneg (mul_nonneg ctx.hε0 ctx.hη0.le) (cardV_pos ctx).le
    have hsum_le : μ + dev ≤ (4 * β * η + 3 * ε_t * η + 52 * (r : ℝ) ^ 2 * η ^ 2) * n := by
      dsimp only [dev]
      linarith [hμ_le]
    linarith
  have htail := prodProb_card_upper_tail pv (pVec_nonneg ctx) (pVec_le_one ctx) S dev hdev_pos
  refine le_trans hmono (le_trans htail (Real.exp_le_exp.mpr ?_))
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun k _ => pVec_nonneg ctx k
  have hden_pos : 0 < 4 * μ + 2 * dev := by linarith
  have hdev_le : dev ≤ η * n := by
    dsimp only [dev]
    have h1 := r_sq_mul_η_le ctx
    have hηn : 0 ≤ η * n := mul_nonneg ctx.hη0.le (cardV_pos ctx).le
    calc 50 * (r : ℝ) ^ 2 * η ^ 2 * n
        = (50 * ((r : ℝ) ^ 2 * η)) * (η * n) := by ring
      _ ≤ 1 * (η * n) := mul_le_mul_of_nonneg_right (by linarith) hηn
      _ = η * n := one_mul _
  have hden_le : 4 * μ + 2 * dev ≤ 6 * η * n := by linarith
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
  have hη0 := ctx.hη0
  have hn_pos := cardV_pos ctx
  have hr4η4 : 0 ≤ (r : ℝ) ^ 4 * η ^ 4 * n := by positivity
  have hη1 : η ≤ 1 := le_trans (η_le_inv_16000 ctx) (by norm_num)
  calc (r : ℝ) ^ 4 * η ^ 4 * n * (4 * μ + 2 * dev)
      ≤ (r : ℝ) ^ 4 * η ^ 4 * n * (6 * η * n) := mul_le_mul_of_nonneg_left hden_le hr4η4
    _ = 6 * η * ((r : ℝ) ^ 4 * η ^ 4 * n ^ 2) := by ring
    _ ≤ 2500 * ((r : ℝ) ^ 4 * η ^ 4 * n ^ 2) := by
        refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = dev ^ 2 := by dsimp only [dev]; ring

end DumAddConc

/-! ### 2. Concentration for `phAdd` (new phantom-deleted edges incident to `w`) -/
section PhAddConc

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

/-- Set of newly phantom-deleted edges incident to `w`. -/
noncomputable def phAdd (E : Fin m → Finset V) (BV : Fin D → Finset V)
    (st : NibbleState E BV) (x : Fin (Fintype.card (Coord V m D)) → Bool) (w : V) :
    Finset (Fin m) :=
  (st.H_cur.filter (fun a => w ∈ E a)).filter (fun a => phB x a = true)

theorem prodProb_phAdd_gt {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) (w : V) :
    let pv := pVec E BV st r η (pAct r η D0 t ε_t)
    prodProb pv (fun x => ((phAdd E BV st x w).card : ℝ) >
        (4 * β * η + 3 * ε_t * η + 52 * (r : ℝ) ^ 2 * η ^ 2) * D0) ≤
      Real.exp (-((r : ℝ) ^ 4 * η ^ 4 * D0)) := by
  intro pv
  let e := coordEquivFin V m D
  let Hw := st.H_cur.filter (fun a => w ∈ E a)
  let S : Finset (Fin (Fintype.card (Coord V m D))) :=
    Hw.image (fun a => e (.ph a))
  have hinj : Function.Injective (fun a : Fin m => e (.ph a)) := by
    intro a1 a2 h
    have h1 := e.injective h
    injection h1
  have hcard_eq : ∀ x, (phAdd E BV st x w).card = (S.filter (fun k => x k = true)).card := by
    intro x
    unfold phAdd
    have himg : (Hw.filter (fun a => phB x a = true)).image (fun a => e (.ph a)) =
        S.filter (fun k => x k = true) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, S, phB]
      constructor
      · rintro ⟨a, ⟨ha, hxa⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hxa⟩
      · rintro ⟨⟨a, ha, rfl⟩, hxa⟩; exact ⟨a, ⟨ha, hxa⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hinj]
  let μ := ∑ k ∈ S, pv k
  have hHw_le : (Hw.card : ℝ) ≤ D0 := by
    have hsub : Hw ⊆ Finset.univ.filter (fun a : Fin m => w ∈ E a) := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
    have hcard : (Hw.card : ℝ) ≤ ((Finset.univ.filter (fun a : Fin m => w ∈ E a)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact le_trans hcard (ctx.hdeg_D0 w)
  have hμ_le : μ ≤ (11 / 10 : ℝ) * ((2 * β + 2 * ε_t) * η + η ^ 2) * D0 := by
    have hsum : μ = ∑ a ∈ Hw, pCoordOf E BV st r η (pAct r η D0 t ε_t) (.ph a) := by
      dsimp only [μ, S]
      rw [Finset.sum_image (fun a1 _ a2 _ h => hinj h)]
      refine Finset.sum_congr rfl fun a _ => pVec_apply _ _ _ _ _ _ _
    rw [hsum]
    calc ∑ a ∈ Hw, pCoordOf E BV st r η (pAct r η D0 t ε_t) (.ph a)
        ≤ ∑ _a ∈ Hw, ((11 / 10 : ℝ) * ((2 * β + 2 * ε_t) * η + η ^ 2)) :=
            Finset.sum_le_sum fun a ha => pPh_le ctx a (Finset.mem_filter.mp ha).1
      _ = (11 / 10 : ℝ) * ((2 * β + 2 * ε_t) * η + η ^ 2) * (Hw.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ (11 / 10 : ℝ) * ((2 * β + 2 * ε_t) * η + η ^ 2) * D0 := by
            have hβ0 := ctx.hβ0; have hε0 := ctx.hε0; have hη0 := ctx.hη0
            exact mul_le_mul_of_nonneg_left hHw_le (by positivity)
  have hD0pos := D0_pos ctx
  have hμ_crude : μ ≤ η * D0 := by
    have hη := η_le_inv_16000 ctx
    have hβ := ctx.hβ_ub
    have hε := ctx.hε_ub
    have hη0 := ctx.hη0.le
    calc μ ≤ ((11 / 10 : ℝ) * (2 * β + 2 * ε_t + η)) * (η * D0) := by linarith [hμ_le]
      _ ≤ 1 * (η * D0) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hη0 hD0pos.le)
      _ = η * D0 := one_mul _
  let dev : ℝ := 50 * (r : ℝ) ^ 2 * η ^ 2 * D0
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ctx.hr)
  have hdev_pos : 0 < dev := by
    dsimp only [dev]; exact mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr_pos))
      (sq_pos_of_pos ctx.hη0)) hD0pos
  have hmono : prodProb pv (fun x => ((phAdd E BV st x w).card : ℝ) >
        (4 * β * η + 3 * ε_t * η + 52 * (r : ℝ) ^ 2 * η ^ 2) * D0) ≤
      prodProb pv (fun x => ((S.filter (fun k => x k = true)).card : ℝ) - μ > dev) := by
    refine prodProb_mono (pVec_nonneg ctx) (pVec_le_one ctx) fun x hx => ?_
    rw [← hcard_eq x]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
      nlinarith
    have hη2D : 0 ≤ η ^ 2 * D0 := mul_nonneg (sq_nonneg η) hD0pos.le
    have h11 : (11 / 10 : ℝ) * η ^ 2 * D0 ≤ 2 * (r : ℝ) ^ 2 * η ^ 2 * D0 := by nlinarith
    have hβD : 0 ≤ β * η * D0 := mul_nonneg (mul_nonneg ctx.hβ0.le ctx.hη0.le) hD0pos.le
    have hεD : 0 ≤ ε_t * η * D0 := mul_nonneg (mul_nonneg ctx.hε0 ctx.hη0.le) hD0pos.le
    have hsum_le : μ + dev ≤ (4 * β * η + 3 * ε_t * η + 52 * (r : ℝ) ^ 2 * η ^ 2) * D0 := by
      dsimp only [dev]
      linarith [hμ_le]
    linarith
  have htail := prodProb_card_upper_tail pv (pVec_nonneg ctx) (pVec_le_one ctx) S dev hdev_pos
  refine le_trans hmono (le_trans htail (Real.exp_le_exp.mpr ?_))
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun k _ => pVec_nonneg ctx k
  have hden_pos : 0 < 4 * μ + 2 * dev := by linarith
  have hdev_le : dev ≤ η * D0 := by
    dsimp only [dev]
    have h1 := r_sq_mul_η_le ctx
    have hηD : 0 ≤ η * D0 := mul_nonneg ctx.hη0.le hD0pos.le
    calc 50 * (r : ℝ) ^ 2 * η ^ 2 * D0
        = (50 * ((r : ℝ) ^ 2 * η)) * (η * D0) := by ring
      _ ≤ 1 * (η * D0) := mul_le_mul_of_nonneg_right (by linarith) hηD
      _ = η * D0 := one_mul _
  have hden_le : 4 * μ + 2 * dev ≤ 6 * η * D0 := by linarith
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
  have hη0 := ctx.hη0
  have hr4η4 : 0 ≤ (r : ℝ) ^ 4 * η ^ 4 * D0 := by positivity
  have hη1 : η ≤ 1 := le_trans (η_le_inv_16000 ctx) (by norm_num)
  calc (r : ℝ) ^ 4 * η ^ 4 * D0 * (4 * μ + 2 * dev)
      ≤ (r : ℝ) ^ 4 * η ^ 4 * D0 * (6 * η * D0) := mul_le_mul_of_nonneg_left hden_le hr4η4
    _ = 6 * η * ((r : ℝ) ^ 4 * η ^ 4 * D0 ^ 2) := by ring
    _ ≤ 2500 * ((r : ℝ) ^ 4 * η ^ 4 * D0 ^ 2) := by
        refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = dev ^ 2 := by dsimp only [dev]; ring

end PhAddConc

/-! ### 3. Concentration for `|S \ U_act x i|` (pseudorandomness) -/
section PseudoActConc

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

theorem prodProb_S_sdiff_U_act_dev {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (i : Fin D) (S : Finset V) :
    let pv := pVec E BV st r η (pAct r η D0 t ε_t)
    let n := (Fintype.card V : ℝ)
    prodProb pv (fun x =>
        |((S \ U_act E BV st x i).card : ℝ) -
          (1 - η) * ((S \ st.U_cur i).card : ℝ)| > 50 * (r : ℝ) ^ 2 * η ^ 2 * n) ≤
      2 * Real.exp (-((r : ℝ) ^ 2 * η ^ 3 * n)) := by
  intro pv n
  let f : (Fin (Fintype.card (Coord V m D)) → Bool) → ℝ :=
    fun x => ((S \ U_act E BV st x i).card : ℝ)
  let c : Coord V m D → ℝ := fun k =>
    match k with
    | .act a j => if j = i ∧ a ∈ st.H_cur ∧ i ∈ st.L_cur a then (r : ℝ) else 0
    | .dum v j => if j = i ∧ v ∉ st.U_cur i then 1 else 0
    | .thin _ _ => 0
    | .ph _ => 0
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  have hC : ∀ k, c k ≤ (r : ℝ) := by
    intro k
    cases k with
    | act a j => dsimp only [c]; split_ifs <;> linarith
    | dum v j => dsimp only [c]; split_ifs <;> linarith
    | thin _ _ => dsimp only [c]; linarith
    | ph _ => dsimp only [c]; linarith
  have hlip : ∀ x (k : Coord V m D),
      |f (Function.update x (coordEquivFin V m D k) true) -
       f (Function.update x (coordEquivFin V m D k) false)| ≤ c k := by
    intro x k
    let x1 := Function.update x (coordEquivFin V m D k) true
    let x0 := Function.update x (coordEquivFin V m D k) false
    have hdiff_same : ∀ (k0 : Coord V m D),
        (∀ v, (v ∈ U_act E BV st x1 i ↔ v ∈ U_act E BV st x0 i)) →
        |f x1 - f x0| = 0 := by
      intro _ hiff
      have hset : S \ U_act E BV st x1 i = S \ U_act E BV st x0 i := by
        ext v; simp [hiff v]
      simp [f, hset]
    cases k with
    | thin a j =>
      have hsame : ∀ v, v ∈ U_act E BV st x1 i ↔ v ∈ U_act E BV st x0 i := by
        intro v
        simp only [U_act, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          true_and, dumB, actOn, actB, x1, x0]
        have hd : Function.update x (coordEquivFin V m D (.thin a j)) true
            (coordEquivFin V m D (.dum v i)) =
            Function.update x (coordEquivFin V m D (.thin a j)) false
            (coordEquivFin V m D (.dum v i)) := by
          have hne : coordEquivFin V m D (.dum v i) ≠ coordEquivFin V m D (.thin a j) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne]
        have ha : ∀ b, Function.update x (coordEquivFin V m D (.thin a j)) true
            (coordEquivFin V m D (.act b i)) =
            Function.update x (coordEquivFin V m D (.thin a j)) false
            (coordEquivFin V m D (.act b i)) := fun b => by
          have hne : coordEquivFin V m D (.act b i) ≠ coordEquivFin V m D (.thin a j) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne]
        simp only [hd, ha]
      rw [hdiff_same (.thin a j) hsame]
    | ph a =>
      have hsame : ∀ v, v ∈ U_act E BV st x1 i ↔ v ∈ U_act E BV st x0 i := by
        intro v
        simp only [U_act, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          true_and, dumB, actOn, actB, x1, x0]
        have hd : Function.update x (coordEquivFin V m D (.ph a)) true
            (coordEquivFin V m D (.dum v i)) =
            Function.update x (coordEquivFin V m D (.ph a)) false
            (coordEquivFin V m D (.dum v i)) := by
          have hne : coordEquivFin V m D (.dum v i) ≠ coordEquivFin V m D (.ph a) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne]
        have ha : ∀ b, Function.update x (coordEquivFin V m D (.ph a)) true
            (coordEquivFin V m D (.act b i)) =
            Function.update x (coordEquivFin V m D (.ph a)) false
            (coordEquivFin V m D (.act b i)) := fun b => by
          have hne : coordEquivFin V m D (.act b i) ≠ coordEquivFin V m D (.ph a) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne]
        simp only [hd, ha]
      rw [hdiff_same (.ph a) hsame]
    | dum v j =>
      by_cases hcond : j = i ∧ v ∉ st.U_cur i
      · simp only [c, if_pos hcond, f]
        have hsub : ∀ A B : Finset V,
            (∀ u, u ≠ v → (u ∈ A ↔ u ∈ B)) → A \ B ⊆ {v} := by
          intro A B hiff u hu
          rw [Finset.mem_sdiff] at hu
          rw [Finset.mem_singleton]
          by_contra huv
          exact hu.2 ((hiff u huv).mp hu.1)
        have hiff_ne : ∀ u, u ≠ v → (u ∈ S \ U_act E BV st x1 i ↔ u ∈ S \ U_act E BV st x0 i) := by
          intro u huv
          simp only [Finset.mem_sdiff, U_act, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, dumB, actOn, actB, x1, x0]
          have hd : Function.update x (coordEquivFin V m D (.dum v j)) true
              (coordEquivFin V m D (.dum u i)) =
              Function.update x (coordEquivFin V m D (.dum v j)) false
              (coordEquivFin V m D (.dum u i)) := by
            have hne : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.dum v j) :=
              fun h => by have := (coordEquivFin V m D).injective h; injection this with h1 _; exact huv h1
            simp [Function.update_of_ne hne]
          have ha : ∀ b, Function.update x (coordEquivFin V m D (.dum v j)) true
              (coordEquivFin V m D (.act b i)) =
              Function.update x (coordEquivFin V m D (.dum v j)) false
              (coordEquivFin V m D (.act b i)) := fun b => by
            have hne : coordEquivFin V m D (.act b i) ≠ coordEquivFin V m D (.dum v j) :=
              fun h => by have := (coordEquivFin V m D).injective h; cases this
            simp [Function.update_of_ne hne]
          simp only [hd, ha]
        have hle := abs_card_sub_le (S \ U_act E BV st x1 i) (S \ U_act E BV st x0 i) {v}
          (hsub _ _ hiff_ne) (hsub _ _ fun u hu => (hiff_ne u hu).symm)
        simpa using hle
      · simp only [c, if_neg hcond]
        have hsame : ∀ u, u ∈ U_act E BV st x1 i ↔ u ∈ U_act E BV st x0 i := by
          intro u
          simp only [U_act, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
            true_and, dumB, actOn, actB, x1, x0]
          have ha : ∀ b, Function.update x (coordEquivFin V m D (.dum v j)) true
              (coordEquivFin V m D (.act b i)) =
              Function.update x (coordEquivFin V m D (.dum v j)) false
              (coordEquivFin V m D (.act b i)) := fun b => by
            have hne : coordEquivFin V m D (.act b i) ≠ coordEquivFin V m D (.dum v j) :=
              fun h => by have := (coordEquivFin V m D).injective h; cases this
            simp [Function.update_of_ne hne]
          by_cases hu : u ∈ st.U_cur i
          · simp [hu]
          · have hne : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.dum v j) := by
              intro h
              have := (coordEquivFin V m D).injective h
              injection this with h1 h2
              exact hcond ⟨h2.symm, h1 ▸ hu⟩
            simp [hu, Function.update_of_ne hne, ha]
        rw [hdiff_same (.dum v j) hsame]
    | act a j =>
      by_cases hcond : j = i ∧ a ∈ st.H_cur ∧ i ∈ st.L_cur a
      · simp only [c, if_pos hcond, f]
        have hiff_ne : ∀ u, u ∉ E a →
            (u ∈ S \ U_act E BV st x1 i ↔ u ∈ S \ U_act E BV st x0 i) := by
          intro u hua
          simp only [Finset.mem_sdiff, U_act, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, dumB, actOn, actB, x1, x0]
          have hd : Function.update x (coordEquivFin V m D (.act a j)) true
              (coordEquivFin V m D (.dum u i)) =
              Function.update x (coordEquivFin V m D (.act a j)) false
              (coordEquivFin V m D (.dum u i)) := by
            have hne : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.act a j) :=
              fun h => by have := (coordEquivFin V m D).injective h; cases this
            simp [Function.update_of_ne hne]
          have hex : (∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                Function.update x (coordEquivFin V m D (.act a j)) true
                  (coordEquivFin V m D (.act b i)) = true) ↔
              (∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                Function.update x (coordEquivFin V m D (.act a j)) false
                  (coordEquivFin V m D (.act b i)) = true) := by
            constructor <;> rintro ⟨b, hbH, hub, _, hib, hact⟩
            · have hba : b ≠ a := fun h => hua (h ▸ hub)
              have hne : coordEquivFin V m D (.act b i) ≠ coordEquivFin V m D (.act a j) :=
                fun h => by have := (coordEquivFin V m D).injective h; injection this with h1 _; exact hba h1
              rw [Function.update_of_ne hne] at hact
              exact ⟨b, hbH, hub, hbH, hib, by rw [Function.update_of_ne hne]; exact hact⟩
            · have hba : b ≠ a := fun h => hua (h ▸ hub)
              have hne : coordEquivFin V m D (.act b i) ≠ coordEquivFin V m D (.act a j) :=
                fun h => by have := (coordEquivFin V m D).injective h; injection this with h1 _; exact hba h1
              rw [Function.update_of_ne hne] at hact
              exact ⟨b, hbH, hub, hbH, hib, by rw [Function.update_of_ne hne]; exact hact⟩
          simp only [hd, hex]
        have h1 : (S \ U_act E BV st x1 i) \ (S \ U_act E BV st x0 i) ⊆ E a := by
          intro u hu
          rw [Finset.mem_sdiff] at hu
          by_contra hua
          exact hu.2 ((hiff_ne u hua).mp hu.1)
        have h2 : (S \ U_act E BV st x0 i) \ (S \ U_act E BV st x1 i) ⊆ E a := by
          intro u hu
          rw [Finset.mem_sdiff] at hu
          by_contra hua
          exact hu.2 ((hiff_ne u hua).mpr hu.1)
        have hle := abs_card_sub_le (S \ U_act E BV st x1 i) (S \ U_act E BV st x0 i) (E a) h1 h2
        have hEa : ((E a).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hcard a
        exact le_trans hle hEa
      · simp only [c, if_neg hcond]
        have hsame : ∀ u, u ∈ U_act E BV st x1 i ↔ u ∈ U_act E BV st x0 i := by
          intro u
          simp only [U_act, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
            true_and, dumB, actOn, actB, x1, x0]
          have hd : Function.update x (coordEquivFin V m D (.act a j)) true
              (coordEquivFin V m D (.dum u i)) =
              Function.update x (coordEquivFin V m D (.act a j)) false
              (coordEquivFin V m D (.dum u i)) := by
            have hne : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.act a j) :=
              fun h => by have := (coordEquivFin V m D).injective h; cases this
            simp [Function.update_of_ne hne]
          have hex : (∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                Function.update x (coordEquivFin V m D (.act a j)) true
                  (coordEquivFin V m D (.act b i)) = true) ↔
              (∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                Function.update x (coordEquivFin V m D (.act a j)) false
                  (coordEquivFin V m D (.act b i)) = true) := by
            constructor <;> rintro ⟨b, hbH, hub, _, hib, hact⟩
            · have hne : coordEquivFin V m D (.act b i) ≠ coordEquivFin V m D (.act a j) := by
                intro h
                have := (coordEquivFin V m D).injective h
                injection this with h1 h2
                exact hcond ⟨h2.symm, h1 ▸ hbH, h1 ▸ hib⟩
              rw [Function.update_of_ne hne] at hact
              exact ⟨b, hbH, hub, hbH, hib, by rw [Function.update_of_ne hne]; exact hact⟩
            · have hne : coordEquivFin V m D (.act b i) ≠ coordEquivFin V m D (.act a j) := by
                intro h
                have := (coordEquivFin V m D).injective h
                injection this with h1 h2
                exact hcond ⟨h2.symm, h1 ▸ hbH, h1 ▸ hib⟩
              rw [Function.update_of_ne hne] at hact
              exact ⟨b, hbH, hub, hbH, hib, by rw [Function.update_of_ne hne]; exact hact⟩
          simp only [hd, hex]
        rw [hdiff_same (.act a j) hsame]
  let dev : ℝ := 50 * (r : ℝ) ^ 2 * η ^ 2 * n
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ctx.hr)
  have hdev_pos : 0 < dev := by
    dsimp only [dev]; exact mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr_pos))
      (sq_pos_of_pos ctx.hη0)) (cardV_pos ctx)
  have hexp := prodExp_S_sdiff_U_act ctx i S
  have htail := prodProb_two_sided_coord ctx f c (r : ℝ) hC (by positivity) hlip dev hdev_pos
  simp only [f, hexp] at htail
  refine le_trans htail (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  -- Variance bound: Vvar ≤ 2 * r^2 * η * n
  set Vvar := ∑ k : Coord V m D, pCoordOf E BV st r η (pAct r η D0 t ε_t) k * (c k) ^ 2
  have hV_le : Vvar ≤ 2 * (r : ℝ) ^ 2 * η * n := by
    dsimp only [Vvar]
    rw [sum_coord_eq]
    have hThin0 : ∑ a : Fin m, ∑ j : Fin D,
        pCoordOf E BV st r η (pAct r η D0 t ε_t) (.thin a j) * (c (.thin a j)) ^ 2 = 0 := by
      simp [c]
    have hPh0 : ∑ a : Fin m,
        pCoordOf E BV st r η (pAct r η D0 t ε_t) (.ph a) * (c (.ph a)) ^ 2 = 0 := by
      simp [c]
    have hDum_le : ∑ v : V, ∑ j : Fin D,
        pCoordOf E BV st r η (pAct r η D0 t ε_t) (.dum v j) * (c (.dum v j)) ^ 2 ≤ η * n := by
      calc ∑ v : V, ∑ j : Fin D,
              pCoordOf E BV st r η (pAct r η D0 t ε_t) (.dum v j) * (c (.dum v j)) ^ 2
          = ∑ v : V, pCoordOf E BV st r η (pAct r η D0 t ε_t) (.dum v i) *
              (if v ∉ st.U_cur i then (1 : ℝ) else 0) ^ 2 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_eq_single i]
              · simp [c]
              · intro j _ hji; simp [c, hji]
              · intro h; exact absurd (Finset.mem_univ i) h
        _ ≤ ∑ _v : V, η := by
              refine Finset.sum_le_sum fun v _ => ?_
              by_cases hv : v ∈ st.U_cur i
              · simp [hv, ctx.hη0.le]
              · simp only [if_pos hv, one_pow, mul_one]
                exact pDum_le_η ctx v i
        _ = η * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have hAct_le : ∑ a : Fin m, ∑ j : Fin D,
        pCoordOf E BV st r η (pAct r η D0 t ε_t) (.act a j) * (c (.act a j)) ^ 2 ≤
          (r : ℝ) ^ 2 * η * n := by
      have h1 : ∑ a : Fin m, ∑ j : Fin D,
          pCoordOf E BV st r η (pAct r η D0 t ε_t) (.act a j) * (c (.act a j)) ^ 2 =
          ∑ a ∈ st.H_cur.filter (fun a => i ∈ st.L_cur a), pAct r η D0 t ε_t * (r : ℝ) ^ 2 := by
        calc ∑ a : Fin m, ∑ j : Fin D,
                pCoordOf E BV st r η (pAct r η D0 t ε_t) (.act a j) * (c (.act a j)) ^ 2
            = ∑ a : Fin m,
                pCoordOf E BV st r η (pAct r η D0 t ε_t) (.act a i) * (c (.act a i)) ^ 2 := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_eq_single i]
                · intro j _ hji; simp [c, hji]
                · intro h; exact absurd (Finset.mem_univ i) h
          _ = ∑ a ∈ st.H_cur.filter (fun a => i ∈ st.L_cur a),
                pAct r η D0 t ε_t * (r : ℝ) ^ 2 := by
                rw [← Finset.sum_subset (Finset.subset_univ _)]
                · refine Finset.sum_congr rfl fun a ha => ?_
                  have ha' := Finset.mem_filter.mp ha
                  simp [pCoordOf, c, ha'.1, ha'.2]
                · intro a _ ha
                  have ha' : ¬(a ∈ st.H_cur ∧ i ∈ st.L_cur a) := by simpa using ha
                  simp [c, ha']
      rw [h1, Finset.sum_const, nsmul_eq_mul]
      have hcard := card_edges_with_colour_le ctx i
      have hden : 0 < (1 + ε_t) * Dt r η D0 t :=
        mul_pos (by linarith [ctx.hε0]) (Dt_pos ctx)
      calc ((st.H_cur.filter (fun a => i ∈ st.L_cur a)).card : ℝ) *
              (pAct r η D0 t ε_t * (r : ℝ) ^ 2)
          ≤ ((1 + ε_t) * Dt r η D0 t * n) * (pAct r η D0 t ε_t * (r : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hcard (mul_nonneg (pAct_pos ctx).le (sq_nonneg _))
        _ = (r : ℝ) ^ 2 * η * n := by
              unfold pAct
              field_simp [hden.ne']
              ring
    have hr2 : 1 ≤ (r : ℝ) ^ 2 := by nlinarith
    have hηn : 0 ≤ η * n := mul_nonneg ctx.hη0.le (cardV_pos ctx).le
    rw [hThin0, hPh0, add_zero, add_zero]
    nlinarith
  have hV0 : 0 ≤ Vvar :=
    Finset.sum_nonneg fun k _ => mul_nonneg (pCoordOf_nonneg ctx k) (sq_nonneg _)
  have hden_pos : 0 < 4 * Vvar + 2 * (r : ℝ) * dev := by
    have : 0 < 2 * (r : ℝ) * dev := mul_pos (mul_pos (by norm_num) hr_pos) hdev_pos
    linarith
  have hη0 := ctx.hη0
  have hn_pos := cardV_pos ctx
  have hCdev_le : 2 * (r : ℝ) * dev ≤ (r : ℝ) ^ 2 * η * n := by
    dsimp only [dev]
    have h1 := r_mul_η_le ctx
    have hr2ηn : 0 ≤ (r : ℝ) ^ 2 * η * n := by positivity
    calc 2 * (r : ℝ) * (50 * (r : ℝ) ^ 2 * η ^ 2 * n)
        = (100 * ((r : ℝ) * η)) * ((r : ℝ) ^ 2 * η * n) := by ring
      _ ≤ 1 * ((r : ℝ) ^ 2 * η * n) := mul_le_mul_of_nonneg_right (by linarith) hr2ηn
      _ = (r : ℝ) ^ 2 * η * n := one_mul _
  have hden_le : 4 * Vvar + 2 * (r : ℝ) * dev ≤ 9 * (r : ℝ) ^ 2 * η * n := by linarith
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
  have hr2η3 : 0 ≤ (r : ℝ) ^ 2 * η ^ 3 * n := by positivity
  calc (r : ℝ) ^ 2 * η ^ 3 * n * (4 * Vvar + 2 * (r : ℝ) * dev)
      ≤ (r : ℝ) ^ 2 * η ^ 3 * n * (9 * (r : ℝ) ^ 2 * η * n) :=
          mul_le_mul_of_nonneg_left hden_le hr2η3
    _ = 9 * ((r : ℝ) ^ 4 * η ^ 4 * n ^ 2) := by ring
    _ ≤ 2500 * ((r : ℝ) ^ 4 * η ^ 4 * n ^ 2) := by
          refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = dev ^ 2 := by dsimp only [dev]; ring

end PseudoActConc

/-! ### 4. Concentration for `|(H_act x).filter (w ∈ E ·)|` (remaining degree at `w`) -/
section RemDegActConc

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

theorem prodProb_H_act_deg_dev {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st) (w : V) :
    let pv := pVec E BV st r η (pAct r η D0 t ε_t)
    prodProb pv (fun x =>
        |(((H_act E BV st x).filter (fun a => w ∈ E a)).card : ℝ) -
          (1 - η) * ((st.H_cur.filter (fun a => w ∈ E a)).card : ℝ)| >
          50 * (r : ℝ) ^ 2 * η ^ 2 * D0) ≤
      2 * Real.exp (-((r : ℝ) ^ 4 * η ^ 4 * D0)) := by
  intro pv
  let Hw := st.H_cur.filter (fun a => w ∈ E a)
  let f : (Fin (Fintype.card (Coord V m D)) → Bool) → ℝ :=
    fun x => (((H_act E BV st x).filter (fun a => w ∈ E a)).card : ℝ)
  let c : Coord V m D → ℝ := fun k =>
    match k with
    | .ph a => if a ∈ Hw then 1 else 0
    | .act a i => if a ∈ Hw ∧ i ∈ st.L_cur a then 1 else 0
    | .thin _ _ => 0
    | .dum _ _ => 0
  have hC : ∀ k, c k ≤ 1 := by
    intro k; cases k <;> dsimp only [c] <;> (try split_ifs) <;> norm_num
  have hlip : ∀ x (k : Coord V m D),
      |f (Function.update x (coordEquivFin V m D k) true) -
       f (Function.update x (coordEquivFin V m D k) false)| ≤ c k := by
    intro x k
    let x1 := Function.update x (coordEquivFin V m D k) true
    let x0 := Function.update x (coordEquivFin V m D k) false
    have hsame_fn : (∀ a ∈ Hw, a ∈ H_act E BV st x1 ↔ a ∈ H_act E BV st x0) →
        |f x1 - f x0| = 0 := by
      intro hiff
      have hset : (H_act E BV st x1).filter (fun a => w ∈ E a) =
          (H_act E BV st x0).filter (fun a => w ∈ E a) := by
        ext a
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ha1, haw⟩
          have haH : a ∈ st.H_cur := (Finset.mem_filter.mp ha1).1
          exact ⟨(hiff a (Finset.mem_filter.mpr ⟨haH, haw⟩)).mp ha1, haw⟩
        · rintro ⟨ha0, haw⟩
          have haH : a ∈ st.H_cur := (Finset.mem_filter.mp ha0).1
          exact ⟨(hiff a (Finset.mem_filter.mpr ⟨haH, haw⟩)).mpr ha0, haw⟩
      simp [f, hset]
    cases k with
    | thin a i =>
      rw [hsame_fn]
      intro b _
      simp only [H_act, Finset.mem_filter, phB, actOn, actB, x1, x0]
      have hph : Function.update x (coordEquivFin V m D (.thin a i)) true (coordEquivFin V m D (.ph b)) =
          Function.update x (coordEquivFin V m D (.thin a i)) false (coordEquivFin V m D (.ph b)) := by
        have hne : coordEquivFin V m D (.ph b) ≠ coordEquivFin V m D (.thin a i) :=
          fun h => by have := (coordEquivFin V m D).injective h; cases this
        simp [Function.update_of_ne hne]
      have hact : ∀ j, Function.update x (coordEquivFin V m D (.thin a i)) true (coordEquivFin V m D (.act b j)) =
          Function.update x (coordEquivFin V m D (.thin a i)) false (coordEquivFin V m D (.act b j)) := fun j => by
        have hne : coordEquivFin V m D (.act b j) ≠ coordEquivFin V m D (.thin a i) :=
          fun h => by have := (coordEquivFin V m D).injective h; cases this
        simp [Function.update_of_ne hne]
      simp only [hph, hact]
    | dum v i =>
      rw [hsame_fn]
      intro b _
      simp only [H_act, Finset.mem_filter, phB, actOn, actB, x1, x0]
      have hph : Function.update x (coordEquivFin V m D (.dum v i)) true (coordEquivFin V m D (.ph b)) =
          Function.update x (coordEquivFin V m D (.dum v i)) false (coordEquivFin V m D (.ph b)) := by
        have hne : coordEquivFin V m D (.ph b) ≠ coordEquivFin V m D (.dum v i) :=
          fun h => by have := (coordEquivFin V m D).injective h; cases this
        simp [Function.update_of_ne hne]
      have hact : ∀ j, Function.update x (coordEquivFin V m D (.dum v i)) true (coordEquivFin V m D (.act b j)) =
          Function.update x (coordEquivFin V m D (.dum v i)) false (coordEquivFin V m D (.act b j)) := fun j => by
        have hne : coordEquivFin V m D (.act b j) ≠ coordEquivFin V m D (.dum v i) :=
          fun h => by have := (coordEquivFin V m D).injective h; cases this
        simp [Function.update_of_ne hne]
      simp only [hph, hact]
    | ph a =>
      by_cases ha : a ∈ Hw
      · simp only [c, if_pos ha, f]
        have hiff_ne : ∀ b, b ≠ a →
            (b ∈ (H_act E BV st x1).filter (fun b => w ∈ E b) ↔
             b ∈ (H_act E BV st x0).filter (fun b => w ∈ E b)) := by
          intro b hba
          simp only [Finset.mem_filter, H_act, phB, actOn, actB, x1, x0]
          have hph : Function.update x (coordEquivFin V m D (.ph a)) true (coordEquivFin V m D (.ph b)) =
              Function.update x (coordEquivFin V m D (.ph a)) false (coordEquivFin V m D (.ph b)) := by
            have hne : coordEquivFin V m D (.ph b) ≠ coordEquivFin V m D (.ph a) :=
              fun h => by have := (coordEquivFin V m D).injective h; injection this with h1; exact hba h1
            simp [Function.update_of_ne hne]
          have hact : ∀ j, Function.update x (coordEquivFin V m D (.ph a)) true (coordEquivFin V m D (.act b j)) =
              Function.update x (coordEquivFin V m D (.ph a)) false (coordEquivFin V m D (.act b j)) := fun j => by
            have hne : coordEquivFin V m D (.act b j) ≠ coordEquivFin V m D (.ph a) :=
              fun h => by have := (coordEquivFin V m D).injective h; cases this
            simp [Function.update_of_ne hne]
          simp only [hph, hact]
        have h1 : (H_act E BV st x1).filter (fun b => w ∈ E b) \
            (H_act E BV st x0).filter (fun b => w ∈ E b) ⊆ {a} := by
          intro b hb; rw [Finset.mem_sdiff] at hb; rw [Finset.mem_singleton]
          by_contra hba; exact hb.2 ((hiff_ne b hba).mp hb.1)
        have h2 : (H_act E BV st x0).filter (fun b => w ∈ E b) \
            (H_act E BV st x1).filter (fun b => w ∈ E b) ⊆ {a} := by
          intro b hb; rw [Finset.mem_sdiff] at hb; rw [Finset.mem_singleton]
          by_contra hba; exact hb.2 ((hiff_ne b hba).mpr hb.1)
        simpa using abs_card_sub_le _ _ {a} h1 h2
      · simp only [c, if_neg ha]
        rw [hsame_fn]
        intro b hb
        have hba : b ≠ a := fun h => ha (h ▸ hb)
        simp only [H_act, Finset.mem_filter, phB, actOn, actB, x1, x0]
        have hph : Function.update x (coordEquivFin V m D (.ph a)) true (coordEquivFin V m D (.ph b)) =
            Function.update x (coordEquivFin V m D (.ph a)) false (coordEquivFin V m D (.ph b)) := by
          have hne : coordEquivFin V m D (.ph b) ≠ coordEquivFin V m D (.ph a) :=
            fun h => by have := (coordEquivFin V m D).injective h; injection this with h1; exact hba h1
          simp [Function.update_of_ne hne]
        have hact : ∀ j, Function.update x (coordEquivFin V m D (.ph a)) true (coordEquivFin V m D (.act b j)) =
            Function.update x (coordEquivFin V m D (.ph a)) false (coordEquivFin V m D (.act b j)) := fun j => by
          have hne : coordEquivFin V m D (.act b j) ≠ coordEquivFin V m D (.ph a) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne]
        simp only [hph, hact]
    | act a i =>
      by_cases hcond : a ∈ Hw ∧ i ∈ st.L_cur a
      · simp only [c, if_pos hcond, f]
        have hiff_ne : ∀ b, b ≠ a →
            (b ∈ (H_act E BV st x1).filter (fun b => w ∈ E b) ↔
             b ∈ (H_act E BV st x0).filter (fun b => w ∈ E b)) := by
          intro b hba
          simp only [Finset.mem_filter, H_act, phB, actOn, actB, x1, x0]
          have hph : Function.update x (coordEquivFin V m D (.act a i)) true (coordEquivFin V m D (.ph b)) =
              Function.update x (coordEquivFin V m D (.act a i)) false (coordEquivFin V m D (.ph b)) := by
            have hne : coordEquivFin V m D (.ph b) ≠ coordEquivFin V m D (.act a i) :=
              fun h => by have := (coordEquivFin V m D).injective h; cases this
            simp [Function.update_of_ne hne]
          have hact : ∀ j, Function.update x (coordEquivFin V m D (.act a i)) true (coordEquivFin V m D (.act b j)) =
              Function.update x (coordEquivFin V m D (.act a i)) false (coordEquivFin V m D (.act b j)) := fun j => by
            have hne : coordEquivFin V m D (.act b j) ≠ coordEquivFin V m D (.act a i) :=
              fun h => by have := (coordEquivFin V m D).injective h; injection this with h1 _; exact hba h1
            simp [Function.update_of_ne hne]
          simp only [hph, hact]
        have h1 : (H_act E BV st x1).filter (fun b => w ∈ E b) \
            (H_act E BV st x0).filter (fun b => w ∈ E b) ⊆ {a} := by
          intro b hb; rw [Finset.mem_sdiff] at hb; rw [Finset.mem_singleton]
          by_contra hba; exact hb.2 ((hiff_ne b hba).mp hb.1)
        have h2 : (H_act E BV st x0).filter (fun b => w ∈ E b) \
            (H_act E BV st x1).filter (fun b => w ∈ E b) ⊆ {a} := by
          intro b hb; rw [Finset.mem_sdiff] at hb; rw [Finset.mem_singleton]
          by_contra hba; exact hb.2 ((hiff_ne b hba).mpr hb.1)
        simpa using abs_card_sub_le _ _ {a} h1 h2
      · simp only [c, if_neg hcond]
        rw [hsame_fn]
        intro b hb
        simp only [H_act, Finset.mem_filter, phB, actOn, actB, x1, x0]
        have hph : Function.update x (coordEquivFin V m D (.act a i)) true (coordEquivFin V m D (.ph b)) =
            Function.update x (coordEquivFin V m D (.act a i)) false (coordEquivFin V m D (.ph b)) := by
          have hne : coordEquivFin V m D (.ph b) ≠ coordEquivFin V m D (.act a i) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne]
        have hall : (∀ j ∈ st.L_cur b, ¬(b ∈ st.H_cur ∧ j ∈ st.L_cur b ∧
              Function.update x (coordEquivFin V m D (.act a i)) true (coordEquivFin V m D (.act b j)) = true)) ↔
            (∀ j ∈ st.L_cur b, ¬(b ∈ st.H_cur ∧ j ∈ st.L_cur b ∧
              Function.update x (coordEquivFin V m D (.act a i)) false (coordEquivFin V m D (.act b j)) = true)) := by
          refine forall₂_congr fun j hj => ?_
          have hne : coordEquivFin V m D (.act b j) ≠ coordEquivFin V m D (.act a i) := by
            intro h
            have := (coordEquivFin V m D).injective h
            injection this with h1 h2
            exact hcond ⟨h1 ▸ hb, h1 ▸ h2 ▸ hj⟩
          simp [Function.update_of_ne hne]
        simp only [hph, hall]
  let dev : ℝ := 50 * (r : ℝ) ^ 2 * η ^ 2 * D0
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ctx.hr)
  have hD0pos := D0_pos ctx
  have hdev_pos : 0 < dev := by
    dsimp only [dev]; exact mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr_pos))
      (sq_pos_of_pos ctx.hη0)) hD0pos
  have hexp := prodExp_H_act_deg ctx w
  have htail := prodProb_two_sided_coord ctx f c 1 hC (by norm_num) hlip dev hdev_pos
  simp only [f, hexp] at htail
  refine le_trans htail (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  -- Variance bound: Vvar ≤ 2 * η * D0
  set Vvar := ∑ k : Coord V m D, pCoordOf E BV st r η (pAct r η D0 t ε_t) k * (c k) ^ 2
  have hHw_le : (Hw.card : ℝ) ≤ D0 := by
    have hsub : Hw ⊆ Finset.univ.filter (fun a : Fin m => w ∈ E a) := fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (ctx.hdeg_D0 w)
  have hV_le : Vvar ≤ 2 * η * D0 := by
    dsimp only [Vvar]
    rw [sum_coord_eq]
    have hThin0 : ∑ a : Fin m, ∑ j : Fin D,
        pCoordOf E BV st r η (pAct r η D0 t ε_t) (.thin a j) * (c (.thin a j)) ^ 2 = 0 := by simp [c]
    have hDum0 : ∑ v : V, ∑ j : Fin D,
        pCoordOf E BV st r η (pAct r η D0 t ε_t) (.dum v j) * (c (.dum v j)) ^ 2 = 0 := by simp [c]
    have hPh_le : ∑ a : Fin m,
        pCoordOf E BV st r η (pAct r η D0 t ε_t) (.ph a) * (c (.ph a)) ^ 2 ≤ η * D0 := by
      have h1 : ∑ a : Fin m, pCoordOf E BV st r η (pAct r η D0 t ε_t) (.ph a) * (c (.ph a)) ^ 2 =
          ∑ a ∈ Hw, pCoordOf E BV st r η (pAct r η D0 t ε_t) (.ph a) := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun a ha => by simp [c, ha]
        · intro a _ ha; simp [c, ha]
      rw [h1]
      calc ∑ a ∈ Hw, pCoordOf E BV st r η (pAct r η D0 t ε_t) (.ph a)
          ≤ ∑ _a ∈ Hw, η := Finset.sum_le_sum fun a _ => pPh_le_η ctx a
        _ = η * (Hw.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ η * D0 := mul_le_mul_of_nonneg_left hHw_le ctx.hη0.le
    have hAct_le : ∑ a : Fin m, ∑ j : Fin D,
        pCoordOf E BV st r η (pAct r η D0 t ε_t) (.act a j) * (c (.act a j)) ^ 2 ≤ η * D0 := by
      have h1 : ∑ a : Fin m, ∑ j : Fin D,
          pCoordOf E BV st r η (pAct r η D0 t ε_t) (.act a j) * (c (.act a j)) ^ 2 =
          ∑ a ∈ Hw, ((st.L_cur a).card : ℝ) * pAct r η D0 t ε_t := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun a ha => ?_
          have haH : a ∈ st.H_cur := (Finset.mem_filter.mp ha).1
          rw [← Finset.sum_subset (Finset.subset_univ (st.L_cur a))]
          · calc ∑ j ∈ st.L_cur a,
                    pCoordOf E BV st r η (pAct r η D0 t ε_t) (.act a j) * (c (.act a j)) ^ 2
                = ∑ _j ∈ st.L_cur a, pAct r η D0 t ε_t := by
                    refine Finset.sum_congr rfl fun j hj => by simp [pCoordOf, c, ha, haH, hj]
              _ = ((st.L_cur a).card : ℝ) * pAct r η D0 t ε_t := by
                    rw [Finset.sum_const, nsmul_eq_mul]
          · intro j _ hj; simp [c, hj]
        · intro a _ ha; simp [c, ha]
      rw [h1]
      calc ∑ a ∈ Hw, ((st.L_cur a).card : ℝ) * pAct r η D0 t ε_t
          ≤ ∑ _a ∈ Hw, η := Finset.sum_le_sum fun a ha =>
              listCard_mul_pAct_le ctx a (Finset.mem_filter.mp ha).1
        _ = η * (Hw.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ η * D0 := mul_le_mul_of_nonneg_left hHw_le ctx.hη0.le
    rw [hThin0, hDum0, add_zero, add_zero]
    linarith
  have hV0 : 0 ≤ Vvar :=
    Finset.sum_nonneg fun k _ => mul_nonneg (pCoordOf_nonneg ctx k) (sq_nonneg _)
  have hden_pos : 0 < 4 * Vvar + 2 * 1 * dev := by linarith
  have hdev_le : 2 * 1 * dev ≤ η * D0 := by
    dsimp only [dev]
    have h1 := r_sq_mul_η_le ctx
    have hηD : 0 ≤ η * D0 := mul_nonneg ctx.hη0.le hD0pos.le
    calc 2 * 1 * (50 * (r : ℝ) ^ 2 * η ^ 2 * D0)
        = (100 * ((r : ℝ) ^ 2 * η)) * (η * D0) := by ring
      _ ≤ 1 * (η * D0) := mul_le_mul_of_nonneg_right (by linarith) hηD
      _ = η * D0 := one_mul _
  have hden_le : 4 * Vvar + 2 * 1 * dev ≤ 9 * η * D0 := by linarith
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
  have hη0 := ctx.hη0
  have hr4η4 : 0 ≤ (r : ℝ) ^ 4 * η ^ 4 * D0 := by positivity
  have hη1 : η ≤ 1 := le_trans (η_le_inv_16000 ctx) (by norm_num)
  calc (r : ℝ) ^ 4 * η ^ 4 * D0 * (4 * Vvar + 2 * 1 * dev)
      ≤ (r : ℝ) ^ 4 * η ^ 4 * D0 * (9 * η * D0) := mul_le_mul_of_nonneg_left hden_le hr4η4
    _ = 9 * η * ((r : ℝ) ^ 4 * η ^ 4 * D0 ^ 2) := by ring
    _ ≤ 2500 * ((r : ℝ) ^ 4 * η ^ 4 * D0 ^ 2) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = dev ^ 2 := by dsimp only [dev]; ring

end RemDegActConc

/-! ### 5. Concentration for `|L_act x a|` (surviving colour list of edge `a`) -/
section LActConc

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

theorem prodProb_L_act_dev {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (a : Fin m) (ha : a ∈ st.H_cur) :
    let pv := pVec E BV st r η (pAct r η D0 t ε_t)
    prodProb pv (fun x =>
        |((L_act E BV st x a).card : ℝ) -
          prodExp pv (fun y => ((L_act E BV st y a).card : ℝ))| >
          30 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t) ≤
      2 * Real.exp (-((r : ℝ) ^ 3 * η ^ 4 * Dt r η D0 t)) := by
  intro pv
  let f : (Fin (Fintype.card (Coord V m D)) → Bool) → ℝ :=
    fun x => ((L_act E BV st x a).card : ℝ)
  let c : Coord V m D → ℝ := fun k =>
    match k with
    | .thin b i => if b = a ∧ i ∈ st.L_cur a then 1 else 0
    | .dum u i => if u ∈ E a ∧ i ∈ st.L_cur a then 1 else 0
    | .act b i => if b ∈ st.H_cur ∧ (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur a ∧ i ∈ st.L_cur b then 1 else 0
    | .ph _ => 0
  have hC : ∀ k, c k ≤ 1 := by
    intro k; cases k <;> dsimp only [c] <;> (try split_ifs) <;> norm_num
  have hlip : ∀ x (k : Coord V m D),
      |f (Function.update x (coordEquivFin V m D k) true) -
       f (Function.update x (coordEquivFin V m D k) false)| ≤ c k := by
    intro x k
    let x1 := Function.update x (coordEquivFin V m D k) true
    let x0 := Function.update x (coordEquivFin V m D k) false
    have hsame_fn : (∀ i ∈ st.L_cur a, i ∈ L_act E BV st x1 a ↔ i ∈ L_act E BV st x0 a) →
        |f x1 - f x0| = 0 := by
      intro hiff
      have hset : L_act E BV st x1 a = L_act E BV st x0 a := by
        ext i
        by_cases hi : i ∈ st.L_cur a
        · exact hiff i hi
        · simp [L_act, hi]
      simp [f, hset]
    have hsingle_i : ∀ (i0 : Fin D),
        (∀ i ∈ st.L_cur a, i ≠ i0 → (i ∈ L_act E BV st x1 a ↔ i ∈ L_act E BV st x0 a)) →
        |f x1 - f x0| ≤ 1 := by
      intro i0 hiff
      have h1 : L_act E BV st x1 a \ L_act E BV st x0 a ⊆ {i0} := by
        intro i hi; rw [Finset.mem_sdiff] at hi; rw [Finset.mem_singleton]
        by_contra hne
        exact hi.2 ((hiff i (Finset.mem_filter.mp hi.1).1 hne).mp hi.1)
      have h2 : L_act E BV st x0 a \ L_act E BV st x1 a ⊆ {i0} := by
        intro i hi; rw [Finset.mem_sdiff] at hi; rw [Finset.mem_singleton]
        by_contra hne
        exact hi.2 ((hiff i (Finset.mem_filter.mp hi.1).1 hne).mpr hi.1)
      simpa [f] using abs_card_sub_le _ _ {i0} h1 h2
    -- For any coordinate with colour index `i0`, coordinates for other colours `i ≠ i0` are untouched
    cases k with
    | ph b =>
      rw [hsame_fn]
      intro i _
      simp only [L_act, Finset.mem_filter, Finset.disjoint_left, U_act, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_univ, true_and, thinB, dumB, actOn, actB, x1, x0]
      have ht : Function.update x (coordEquivFin V m D (.ph b)) true (coordEquivFin V m D (.thin a i)) =
          Function.update x (coordEquivFin V m D (.ph b)) false (coordEquivFin V m D (.thin a i)) := by
        have hne : coordEquivFin V m D (.thin a i) ≠ coordEquivFin V m D (.ph b) :=
          fun h => by have := (coordEquivFin V m D).injective h; cases this
        simp [Function.update_of_ne hne]
      have hd : ∀ u, Function.update x (coordEquivFin V m D (.ph b)) true (coordEquivFin V m D (.dum u i)) =
          Function.update x (coordEquivFin V m D (.ph b)) false (coordEquivFin V m D (.dum u i)) := fun u => by
        have hne : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.ph b) :=
          fun h => by have := (coordEquivFin V m D).injective h; cases this
        simp [Function.update_of_ne hne]
      have ha' : ∀ b', Function.update x (coordEquivFin V m D (.ph b)) true (coordEquivFin V m D (.act b' i)) =
          Function.update x (coordEquivFin V m D (.ph b)) false (coordEquivFin V m D (.act b' i)) := fun b' => by
        have hne : coordEquivFin V m D (.act b' i) ≠ coordEquivFin V m D (.ph b) :=
          fun h => by have := (coordEquivFin V m D).injective h; cases this
        simp [Function.update_of_ne hne]
      simp only [ht, hd, ha']
    | thin b i0 =>
      by_cases hcond : b = a ∧ i0 ∈ st.L_cur a
      · simp only [c, if_pos hcond]
        refine hsingle_i i0 fun i _ hne => ?_
        simp only [L_act, Finset.mem_filter, Finset.disjoint_left, U_act, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_univ, true_and, thinB, dumB, actOn, actB, x1, x0]
        have ht : Function.update x (coordEquivFin V m D (.thin b i0)) true (coordEquivFin V m D (.thin a i)) =
            Function.update x (coordEquivFin V m D (.thin b i0)) false (coordEquivFin V m D (.thin a i)) := by
          have hne' : coordEquivFin V m D (.thin a i) ≠ coordEquivFin V m D (.thin b i0) :=
            fun h => by have := (coordEquivFin V m D).injective h; injection this with _ h2; exact hne h2
          simp [Function.update_of_ne hne']
        have hd : ∀ u, Function.update x (coordEquivFin V m D (.thin b i0)) true (coordEquivFin V m D (.dum u i)) =
            Function.update x (coordEquivFin V m D (.thin b i0)) false (coordEquivFin V m D (.dum u i)) := fun u => by
          have hne' : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.thin b i0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have ha' : ∀ b', Function.update x (coordEquivFin V m D (.thin b i0)) true (coordEquivFin V m D (.act b' i)) =
            Function.update x (coordEquivFin V m D (.thin b i0)) false (coordEquivFin V m D (.act b' i)) := fun b' => by
          have hne' : coordEquivFin V m D (.act b' i) ≠ coordEquivFin V m D (.thin b i0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        simp only [ht, hd, ha']
      · simp only [c, if_neg hcond]
        rw [hsame_fn]
        intro i hi
        simp only [L_act, Finset.mem_filter, Finset.disjoint_left, U_act, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_univ, true_and, thinB, dumB, actOn, actB, x1, x0]
        have ht : Function.update x (coordEquivFin V m D (.thin b i0)) true (coordEquivFin V m D (.thin a i)) =
            Function.update x (coordEquivFin V m D (.thin b i0)) false (coordEquivFin V m D (.thin a i)) := by
          have hne' : coordEquivFin V m D (.thin a i) ≠ coordEquivFin V m D (.thin b i0) := by
            intro h
            have := (coordEquivFin V m D).injective h
            injection this with h1 h2
            exact hcond ⟨h1.symm, h2 ▸ hi⟩
          simp [Function.update_of_ne hne']
        have hd : ∀ u, Function.update x (coordEquivFin V m D (.thin b i0)) true (coordEquivFin V m D (.dum u i)) =
            Function.update x (coordEquivFin V m D (.thin b i0)) false (coordEquivFin V m D (.dum u i)) := fun u => by
          have hne' : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.thin b i0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have ha' : ∀ b', Function.update x (coordEquivFin V m D (.thin b i0)) true (coordEquivFin V m D (.act b' i)) =
            Function.update x (coordEquivFin V m D (.thin b i0)) false (coordEquivFin V m D (.act b' i)) := fun b' => by
          have hne' : coordEquivFin V m D (.act b' i) ≠ coordEquivFin V m D (.thin b i0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        simp only [ht, hd, ha']
    | dum u0 i0 =>
      by_cases hcond : u0 ∈ E a ∧ i0 ∈ st.L_cur a
      · simp only [c, if_pos hcond]
        refine hsingle_i i0 fun i _ hne => ?_
        simp only [L_act, Finset.mem_filter, Finset.disjoint_left, U_act, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_univ, true_and, thinB, dumB, actOn, actB, x1, x0]
        have ht : Function.update x (coordEquivFin V m D (.dum u0 i0)) true (coordEquivFin V m D (.thin a i)) =
            Function.update x (coordEquivFin V m D (.dum u0 i0)) false (coordEquivFin V m D (.thin a i)) := by
          have hne' : coordEquivFin V m D (.thin a i) ≠ coordEquivFin V m D (.dum u0 i0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have hd : ∀ u, Function.update x (coordEquivFin V m D (.dum u0 i0)) true (coordEquivFin V m D (.dum u i)) =
            Function.update x (coordEquivFin V m D (.dum u0 i0)) false (coordEquivFin V m D (.dum u i)) := fun u => by
          have hne' : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.dum u0 i0) :=
            fun h => by have := (coordEquivFin V m D).injective h; injection this with _ h2; exact hne h2
          simp [Function.update_of_ne hne']
        have ha' : ∀ b', Function.update x (coordEquivFin V m D (.dum u0 i0)) true (coordEquivFin V m D (.act b' i)) =
            Function.update x (coordEquivFin V m D (.dum u0 i0)) false (coordEquivFin V m D (.act b' i)) := fun b' => by
          have hne' : coordEquivFin V m D (.act b' i) ≠ coordEquivFin V m D (.dum u0 i0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        simp only [ht, hd, ha']
      · simp only [c, if_neg hcond]
        rw [hsame_fn]
        intro i hi
        simp only [L_act, Finset.mem_filter, Finset.disjoint_left, U_act, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_univ, true_and, thinB, dumB, actOn, actB, x1, x0]
        have ht : Function.update x (coordEquivFin V m D (.dum u0 i0)) true (coordEquivFin V m D (.thin a i)) =
            Function.update x (coordEquivFin V m D (.dum u0 i0)) false (coordEquivFin V m D (.thin a i)) := by
          have hne' : coordEquivFin V m D (.thin a i) ≠ coordEquivFin V m D (.dum u0 i0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have ha' : ∀ b', Function.update x (coordEquivFin V m D (.dum u0 i0)) true (coordEquivFin V m D (.act b' i)) =
            Function.update x (coordEquivFin V m D (.dum u0 i0)) false (coordEquivFin V m D (.act b' i)) := fun b' => by
          have hne' : coordEquivFin V m D (.act b' i) ≠ coordEquivFin V m D (.dum u0 i0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have hall : (∀ u ∈ E a, ¬(u ∈ st.U_cur i ∨ u ∉ st.U_cur i ∧
              (Function.update x (coordEquivFin V m D (.dum u0 i0)) true (coordEquivFin V m D (.dum u i)) = true ∨
                ∃ b' ∈ st.H_cur, u ∈ E b' ∧ b' ∈ st.H_cur ∧ i ∈ st.L_cur b' ∧
                  Function.update x (coordEquivFin V m D (.dum u0 i0)) true (coordEquivFin V m D (.act b' i)) = true))) ↔
            (∀ u ∈ E a, ¬(u ∈ st.U_cur i ∨ u ∉ st.U_cur i ∧
              (Function.update x (coordEquivFin V m D (.dum u0 i0)) false (coordEquivFin V m D (.dum u i)) = true ∨
                ∃ b' ∈ st.H_cur, u ∈ E b' ∧ b' ∈ st.H_cur ∧ i ∈ st.L_cur b' ∧
                  Function.update x (coordEquivFin V m D (.dum u0 i0)) false (coordEquivFin V m D (.act b' i)) = true))) := by
          refine forall₂_congr fun u hu => ?_
          have hne' : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.dum u0 i0) := by
            intro h
            have := (coordEquivFin V m D).injective h
            injection this with h1 h2
            exact hcond ⟨h1 ▸ hu, h2 ▸ hi⟩
          simp only [Function.update_of_ne hne', ha']
        simp only [ht, hall]
    | act b0 i0 =>
      by_cases hcond : b0 ∈ st.H_cur ∧ (E b0 ∩ E a).Nonempty ∧ i0 ∈ st.L_cur a ∧ i0 ∈ st.L_cur b0
      · simp only [c, if_pos hcond]
        refine hsingle_i i0 fun i _ hne => ?_
        simp only [L_act, Finset.mem_filter, Finset.disjoint_left, U_act, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_univ, true_and, thinB, dumB, actOn, actB, x1, x0]
        have ht : Function.update x (coordEquivFin V m D (.act b0 i0)) true (coordEquivFin V m D (.thin a i)) =
            Function.update x (coordEquivFin V m D (.act b0 i0)) false (coordEquivFin V m D (.thin a i)) := by
          have hne' : coordEquivFin V m D (.thin a i) ≠ coordEquivFin V m D (.act b0 i0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have hd : ∀ u, Function.update x (coordEquivFin V m D (.act b0 i0)) true (coordEquivFin V m D (.dum u i)) =
            Function.update x (coordEquivFin V m D (.act b0 i0)) false (coordEquivFin V m D (.dum u i)) := fun u => by
          have hne' : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.act b0 i0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have ha' : ∀ b', Function.update x (coordEquivFin V m D (.act b0 i0)) true (coordEquivFin V m D (.act b' i)) =
            Function.update x (coordEquivFin V m D (.act b0 i0)) false (coordEquivFin V m D (.act b' i)) := fun b' => by
          have hne' : coordEquivFin V m D (.act b' i) ≠ coordEquivFin V m D (.act b0 i0) :=
            fun h => by have := (coordEquivFin V m D).injective h; injection this with _ h2; exact hne h2
          simp [Function.update_of_ne hne']
        simp only [ht, hd, ha']
      · simp only [c, if_neg hcond]
        rw [hsame_fn]
        intro i hi
        simp only [L_act, Finset.mem_filter, Finset.disjoint_left, U_act, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_univ, true_and, thinB, dumB, actOn, actB, x1, x0]
        have ht : Function.update x (coordEquivFin V m D (.act b0 i0)) true (coordEquivFin V m D (.thin a i)) =
            Function.update x (coordEquivFin V m D (.act b0 i0)) false (coordEquivFin V m D (.thin a i)) := by
          have hne' : coordEquivFin V m D (.thin a i) ≠ coordEquivFin V m D (.act b0 i0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have hd : ∀ u, Function.update x (coordEquivFin V m D (.act b0 i0)) true (coordEquivFin V m D (.dum u i)) =
            Function.update x (coordEquivFin V m D (.act b0 i0)) false (coordEquivFin V m D (.dum u i)) := fun u => by
          have hne' : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.act b0 i0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have hall : (∀ u ∈ E a, ¬(u ∈ st.U_cur i ∨ u ∉ st.U_cur i ∧
              (Function.update x (coordEquivFin V m D (.act b0 i0)) true (coordEquivFin V m D (.dum u i)) = true ∨
                ∃ b' ∈ st.H_cur, u ∈ E b' ∧ b' ∈ st.H_cur ∧ i ∈ st.L_cur b' ∧
                  Function.update x (coordEquivFin V m D (.act b0 i0)) true (coordEquivFin V m D (.act b' i)) = true))) ↔
            (∀ u ∈ E a, ¬(u ∈ st.U_cur i ∨ u ∉ st.U_cur i ∧
              (Function.update x (coordEquivFin V m D (.act b0 i0)) false (coordEquivFin V m D (.dum u i)) = true ∨
                ∃ b' ∈ st.H_cur, u ∈ E b' ∧ b' ∈ st.H_cur ∧ i ∈ st.L_cur b' ∧
                  Function.update x (coordEquivFin V m D (.act b0 i0)) false (coordEquivFin V m D (.act b' i)) = true))) := by
          refine forall₂_congr fun u hu => ?_
          rw [hd u]
          have hex : (∃ b' ∈ st.H_cur, u ∈ E b' ∧ b' ∈ st.H_cur ∧ i ∈ st.L_cur b' ∧
                Function.update x (coordEquivFin V m D (.act b0 i0)) true (coordEquivFin V m D (.act b' i)) = true) ↔
              (∃ b' ∈ st.H_cur, u ∈ E b' ∧ b' ∈ st.H_cur ∧ i ∈ st.L_cur b' ∧
                Function.update x (coordEquivFin V m D (.act b0 i0)) false (coordEquivFin V m D (.act b' i)) = true) := by
            constructor <;> rintro ⟨b', hb'H, hub', _, hib', hact⟩
            · have hne' : coordEquivFin V m D (.act b' i) ≠ coordEquivFin V m D (.act b0 i0) := by
                intro h
                have := (coordEquivFin V m D).injective h
                injection this with h1 h2
                exact hcond ⟨h1 ▸ hb'H, ⟨u, Finset.mem_inter.mpr ⟨h1 ▸ hub', hu⟩⟩, h2 ▸ hi, h1 ▸ h2 ▸ hib'⟩
              rw [Function.update_of_ne hne'] at hact
              exact ⟨b', hb'H, hub', hb'H, hib', by rw [Function.update_of_ne hne']; exact hact⟩
            · have hne' : coordEquivFin V m D (.act b' i) ≠ coordEquivFin V m D (.act b0 i0) := by
                intro h
                have := (coordEquivFin V m D).injective h
                injection this with h1 h2
                exact hcond ⟨h1 ▸ hb'H, ⟨u, Finset.mem_inter.mpr ⟨h1 ▸ hub', hu⟩⟩, h2 ▸ hi, h1 ▸ h2 ▸ hib'⟩
              rw [Function.update_of_ne hne'] at hact
              exact ⟨b', hb'H, hub', hb'H, hib', by rw [Function.update_of_ne hne']; exact hact⟩
          simp only [hex]
        simp only [ht, hall]
  let dev : ℝ := 30 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ctx.hr)
  have hDtpos := Dt_pos ctx
  have hdev_pos : 0 < dev := by
    dsimp only [dev]; exact mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr_pos))
      (sq_pos_of_pos ctx.hη0)) hDtpos
  have htail := prodProb_two_sided_coord ctx f c 1 hC (by norm_num) hlip dev hdev_pos
  refine le_trans htail (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  -- Variance bound: Vvar ≤ 6 * r * η * Dt
  set Vvar := ∑ k : Coord V m D, pCoordOf E BV st r η (pAct r η D0 t ε_t) k * (c k) ^ 2
  have hL_le : ((st.L_cur a).card : ℝ) ≤ 2 * Dt r η D0 t := by
    have h1 := ctx.hinv.list_ub a ha
    have hε := ctx.hε_ub
    calc ((st.L_cur a).card : ℝ) ≤ (1 + ε_t) * Dt r η D0 t := h1
      _ ≤ 2 * Dt r η D0 t := mul_le_mul_of_nonneg_right (by linarith) hDtpos.le
  have hV_le : Vvar ≤ 6 * (r : ℝ) * η * Dt r η D0 t := by
    dsimp only [Vvar]
    rw [sum_coord_eq]
    have hPh0 : ∑ b : Fin m,
        pCoordOf E BV st r η (pAct r η D0 t ε_t) (.ph b) * (c (.ph b)) ^ 2 = 0 := by simp [c]
    have hThin_le : ∑ b : Fin m, ∑ i : Fin D,
        pCoordOf E BV st r η (pAct r η D0 t ε_t) (.thin b i) * (c (.thin b i)) ^ 2 ≤
          2 * (r : ℝ) * η * Dt r η D0 t := by
      have h1 : ∑ b : Fin m, ∑ i : Fin D,
          pCoordOf E BV st r η (pAct r η D0 t ε_t) (.thin b i) * (c (.thin b i)) ^ 2 =
          ∑ i ∈ st.L_cur a, pCoordOf E BV st r η (pAct r η D0 t ε_t) (.thin a i) := by
        rw [Finset.sum_eq_single a]
        · rw [← Finset.sum_subset (Finset.subset_univ (st.L_cur a))]
          · refine Finset.sum_congr rfl fun i hi => by simp [c, hi]
          · intro i _ hi; simp [c, hi]
        · intro b _ hba; simp [c, hba]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [h1]
      calc ∑ i ∈ st.L_cur a, pCoordOf E BV st r η (pAct r η D0 t ε_t) (.thin a i)
          ≤ ∑ _i ∈ st.L_cur a, ((r : ℝ) * η) := Finset.sum_le_sum fun i _ => pThin_le_r_mul_η ctx a i
        _ = (r : ℝ) * η * ((st.L_cur a).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ (r : ℝ) * η * (2 * Dt r η D0 t) :=
            mul_le_mul_of_nonneg_left hL_le (mul_nonneg hr_pos.le ctx.hη0.le)
        _ = 2 * (r : ℝ) * η * Dt r η D0 t := by ring
    have hDum_le : ∑ u : V, ∑ i : Fin D,
        pCoordOf E BV st r η (pAct r η D0 t ε_t) (.dum u i) * (c (.dum u i)) ^ 2 ≤
          2 * (r : ℝ) * η * Dt r η D0 t := by
      have h1 : ∑ u : V, ∑ i : Fin D,
          pCoordOf E BV st r η (pAct r η D0 t ε_t) (.dum u i) * (c (.dum u i)) ^ 2 =
          ∑ u ∈ E a, ∑ i ∈ st.L_cur a, pCoordOf E BV st r η (pAct r η D0 t ε_t) (.dum u i) := by
        rw [← Finset.sum_subset (Finset.subset_univ (E a))]
        · refine Finset.sum_congr rfl fun u hu => ?_
          rw [← Finset.sum_subset (Finset.subset_univ (st.L_cur a))]
          · refine Finset.sum_congr rfl fun i hi => by simp [c, hu, hi]
          · intro i _ hi; simp [c, hi]
        · intro u _ hu; simp [c, hu]
      rw [h1]
      calc ∑ u ∈ E a, ∑ i ∈ st.L_cur a, pCoordOf E BV st r η (pAct r η D0 t ε_t) (.dum u i)
          ≤ ∑ _u ∈ E a, ∑ _i ∈ st.L_cur a, η :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun i _ => pDum_le_η ctx u i
        _ = ((E a).card : ℝ) * (((st.L_cur a).card : ℝ) * η) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (r : ℝ) * (2 * Dt r η D0 t * η) := by
            refine mul_le_mul (by exact_mod_cast ctx.hcard a)
              (mul_le_mul_of_nonneg_right hL_le ctx.hη0.le)
              (mul_nonneg (Nat.cast_nonneg _) ctx.hη0.le) hr_pos.le
        _ = 2 * (r : ℝ) * η * Dt r η D0 t := by ring
    have hAct_le : ∑ b : Fin m, ∑ i : Fin D,
        pCoordOf E BV st r η (pAct r η D0 t ε_t) (.act b i) * (c (.act b i)) ^ 2 ≤
          2 * (r : ℝ) * η * Dt r η D0 t := by
      rw [Finset.sum_comm]
      have h1 : ∑ i : Fin D, ∑ b : Fin m,
          pCoordOf E BV st r η (pAct r η D0 t ε_t) (.act b i) * (c (.act b i)) ^ 2 =
          ∑ i ∈ st.L_cur a,
            ((st.H_cur.filter (fun b => (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur b)).card : ℝ) *
              pAct r η D0 t ε_t := by
        rw [← Finset.sum_subset (Finset.subset_univ (st.L_cur a))]
        · refine Finset.sum_congr rfl fun i hi => ?_
          let Bi := st.H_cur.filter (fun b => (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur b)
          rw [← Finset.sum_subset (Finset.subset_univ Bi)]
          · calc ∑ b ∈ Bi,
                    pCoordOf E BV st r η (pAct r η D0 t ε_t) (.act b i) * (c (.act b i)) ^ 2
                = ∑ _b ∈ Bi, pAct r η D0 t ε_t := by
                    refine Finset.sum_congr rfl fun b hb => ?_
                    have hb' := Finset.mem_filter.mp hb
                    simp [pCoordOf, c, hb'.1, hb'.2.1, hi, hb'.2.2]
              _ = (Bi.card : ℝ) * pAct r η D0 t ε_t := by rw [Finset.sum_const, nsmul_eq_mul]
          · intro b _ hb
            have hb' : ¬(b ∈ st.H_cur ∧ (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur b) := by
              simpa [Bi] using hb
            have hc0 : c (.act b i) = 0 := by
              dsimp only [c]; rw [if_neg]; intro h; exact hb' ⟨h.1, h.2.1, h.2.2.2⟩
            simp [hc0]
        · intro i _ hi; simp [c, hi]
      rw [h1]
      have hBi_le : ∀ i ∈ st.L_cur a,
          ((st.H_cur.filter (fun b => (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur b)).card : ℝ) *
            pAct r η D0 t ε_t ≤ (r : ℝ) * η := by
        intro i hi
        have hsub : st.H_cur.filter (fun b => (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur b) ⊆
            (E a).biUnion (fun u => st.H_cur.filter (fun b => u ∈ E b ∧ i ∈ st.L_cur b)) := by
          intro b hb
          have hb' := Finset.mem_filter.mp hb
          rcases hb'.2.1 with ⟨u, hu⟩
          exact Finset.mem_biUnion.mpr ⟨u, (Finset.mem_inter.mp hu).2,
            Finset.mem_filter.mpr ⟨hb'.1, (Finset.mem_inter.mp hu).1, hb'.2.2⟩⟩
        have hcard_nat : (st.H_cur.filter (fun b => (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur b)).card ≤
            ∑ u ∈ E a, availDeg E st.H_cur st.L_cur u i :=
          le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        have hcard_r : ((st.H_cur.filter (fun b => (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur b)).card : ℝ) ≤
            ∑ u ∈ E a, (availDeg E st.H_cur st.L_cur u i : ℝ) := by exact_mod_cast hcard_nat
        calc ((st.H_cur.filter (fun b => (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur b)).card : ℝ) *
                pAct r η D0 t ε_t
            ≤ (∑ u ∈ E a, (availDeg E st.H_cur st.L_cur u i : ℝ)) * pAct r η D0 t ε_t :=
                mul_le_mul_of_nonneg_right hcard_r (pAct_pos ctx).le
          _ = ∑ u ∈ E a, (availDeg E st.H_cur st.L_cur u i : ℝ) * pAct r η D0 t ε_t :=
                Finset.sum_mul _ _ _
          _ ≤ ∑ _u ∈ E a, η := by
                refine Finset.sum_le_sum fun u hu => ?_
                have huU : u ∉ st.U_cur i := Finset.disjoint_left.mp (st.hListDisj a ha i hi) hu
                exact availDeg_mul_pAct_le ctx i u huU
          _ = ((E a).card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (r : ℝ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast ctx.hcard a) ctx.hη0.le
      calc ∑ i ∈ st.L_cur a,
              ((st.H_cur.filter (fun b => (E b ∩ E a).Nonempty ∧ i ∈ st.L_cur b)).card : ℝ) *
                pAct r η D0 t ε_t
          ≤ ∑ _i ∈ st.L_cur a, ((r : ℝ) * η) := Finset.sum_le_sum hBi_le
        _ = (r : ℝ) * η * ((st.L_cur a).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ (r : ℝ) * η * (2 * Dt r η D0 t) :=
            mul_le_mul_of_nonneg_left hL_le (mul_nonneg hr_pos.le ctx.hη0.le)
        _ = 2 * (r : ℝ) * η * Dt r η D0 t := by ring
    rw [hPh0, add_zero]
    linarith
  have hV0 : 0 ≤ Vvar :=
    Finset.sum_nonneg fun k _ => mul_nonneg (pCoordOf_nonneg ctx k) (sq_nonneg _)
  have hden_pos : 0 < 4 * Vvar + 2 * 1 * dev := by linarith
  have hη0 := ctx.hη0
  have hdev_le : 2 * 1 * dev ≤ (r : ℝ) * η * Dt r η D0 t := by
    dsimp only [dev]
    have h1 := r_mul_η_le ctx
    have hrηD : 0 ≤ (r : ℝ) * η * Dt r η D0 t := by positivity
    calc 2 * 1 * (30 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t)
        = (60 * ((r : ℝ) * η)) * ((r : ℝ) * η * Dt r η D0 t) := by ring
      _ ≤ 1 * ((r : ℝ) * η * Dt r η D0 t) := mul_le_mul_of_nonneg_right (by linarith) hrηD
      _ = (r : ℝ) * η * Dt r η D0 t := one_mul _
  have hden_le : 4 * Vvar + 2 * 1 * dev ≤ 25 * (r : ℝ) * η * Dt r η D0 t := by linarith
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
  have hr3η4 : 0 ≤ (r : ℝ) ^ 3 * η ^ 4 * Dt r η D0 t := by positivity
  have hη1 : η ≤ 1 := le_trans (η_le_inv_16000 ctx) (by norm_num)
  calc (r : ℝ) ^ 3 * η ^ 4 * Dt r η D0 t * (4 * Vvar + 2 * 1 * dev)
      ≤ (r : ℝ) ^ 3 * η ^ 4 * Dt r η D0 t * (25 * (r : ℝ) * η * Dt r η D0 t) :=
          mul_le_mul_of_nonneg_left hden_le hr3η4
    _ = 25 * η * ((r : ℝ) ^ 4 * η ^ 4 * (Dt r η D0 t) ^ 2) := by ring
    _ ≤ 900 * ((r : ℝ) ^ 4 * η ^ 4 * (Dt r η D0 t) ^ 2) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = dev ^ 2 := by dsimp only [dev]; ring

end LActConc

/-! ### 6. Concentration for `|availSetActNoV x v i|` (available degree at `(v, i)`) -/
section AvailDegActConc

variable {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}

theorem prodProb_availSetActNoV_dev {E : Fin m → Finset V} {BV : Fin D → Finset V}
    {FV : Finset (Finset V)} {r : ℕ} {β η D0 : ℝ} {t : ℕ} {ε_t ζ_t : ℝ}
    {st : NibbleState E BV} (ctx : StepCtx E BV FV r β η D0 t ε_t ζ_t st)
    (v : V) (i : Fin D) (hv : v ∉ st.U_cur i) :
    let pv := pVec E BV st r η (pAct r η D0 t ε_t)
    prodProb pv (fun x =>
        |((availSetActNoV E BV st x v i).card : ℝ) -
          prodExp pv (fun y => ((availSetActNoV E BV st y v i).card : ℝ))| >
          30 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t) ≤
      2 * Real.exp (-((r : ℝ) * η ^ 4 * Dt r η D0 t)) := by
  intro pv
  let Evi := st.H_cur.filter (fun a => v ∈ E a ∧ i ∈ st.L_cur a)
  let Nv : Finset V := Evi.biUnion (fun a => E a \ {v})
  let f : (Fin (Fintype.card (Coord V m D)) → Bool) → ℝ :=
    fun x => ((availSetActNoV E BV st x v i).card : ℝ)
  let c : Coord V m D → ℝ := fun k =>
    match k with
    | .thin a j => if j = i ∧ a ∈ Evi then 1 else 0
    | .ph a => if a ∈ Evi then 1 else 0
    | .dum u j => if j = i ∧ u ∈ Nv then 1 else 0
    | .act b j =>
        if b ∈ Evi ∧ j ∈ st.L_cur b then 1
        else if j = i ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧ (E b ∩ Nv).Nonempty then (r : ℝ)
        else 0
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ctx.hr
  have hC : ∀ k, c k ≤ (r : ℝ) := by
    intro k
    cases k with
    | thin a j => dsimp only [c]; split_ifs <;> linarith
    | ph a => dsimp only [c]; split_ifs <;> linarith
    | dum u j => dsimp only [c]; split_ifs <;> linarith
    | act b j => dsimp only [c]; split_ifs <;> linarith
  have hlip : ∀ x (k : Coord V m D),
      |f (Function.update x (coordEquivFin V m D k) true) -
       f (Function.update x (coordEquivFin V m D k) false)| ≤ c k := by
    intro x k
    let x1 := Function.update x (coordEquivFin V m D k) true
    let x0 := Function.update x (coordEquivFin V m D k) false
    have hsame_fn : (∀ a ∈ Evi,
        a ∈ availSetActNoV E BV st x1 v i ↔ a ∈ availSetActNoV E BV st x0 v i) →
        |f x1 - f x0| = 0 := by
      intro hiff
      have hset : availSetActNoV E BV st x1 v i = availSetActNoV E BV st x0 v i := by
        ext a
        by_cases ha : a ∈ Evi
        · exact hiff a ha
        · simp [availSetActNoV, Evi] at ha ⊢
          tauto
      simp [f, hset]
    have hsingle_a : ∀ (a0 : Fin m),
        (∀ a ∈ Evi, a ≠ a0 →
          (a ∈ availSetActNoV E BV st x1 v i ↔ a ∈ availSetActNoV E BV st x0 v i)) →
        |f x1 - f x0| ≤ 1 := by
      intro a0 hiff
      have h1 : availSetActNoV E BV st x1 v i \ availSetActNoV E BV st x0 v i ⊆ {a0} := by
        intro a ha; rw [Finset.mem_sdiff] at ha; rw [Finset.mem_singleton]
        by_contra hne
        exact ha.2 ((hiff a (Finset.mem_filter.mp ha.1).1 hne).mp ha.1)
      have h2 : availSetActNoV E BV st x0 v i \ availSetActNoV E BV st x1 v i ⊆ {a0} := by
        intro a ha; rw [Finset.mem_sdiff] at ha; rw [Finset.mem_singleton]
        by_contra hne
        exact ha.2 ((hiff a (Finset.mem_filter.mp ha.1).1 hne).mpr ha.1)
      simpa [f] using abs_card_sub_le _ _ {a0} h1 h2
    cases k with
    | thin a0 j0 =>
      by_cases hcond : j0 = i ∧ a0 ∈ Evi
      · simp only [c, if_pos hcond]
        refine hsingle_a a0 fun a _ hne => ?_
        simp only [availSetActNoV, H_act, U_act, Finset.mem_filter, Finset.disjoint_left,
          Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
          thinB, phB, dumB, actOn, actB, x1, x0]
        have hph : Function.update x (coordEquivFin V m D (.thin a0 j0)) true (coordEquivFin V m D (.ph a)) =
            Function.update x (coordEquivFin V m D (.thin a0 j0)) false (coordEquivFin V m D (.ph a)) := by
          have hne' : coordEquivFin V m D (.ph a) ≠ coordEquivFin V m D (.thin a0 j0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have ht : Function.update x (coordEquivFin V m D (.thin a0 j0)) true (coordEquivFin V m D (.thin a i)) =
            Function.update x (coordEquivFin V m D (.thin a0 j0)) false (coordEquivFin V m D (.thin a i)) := by
          have hne' : coordEquivFin V m D (.thin a i) ≠ coordEquivFin V m D (.thin a0 j0) :=
            fun h => by have := (coordEquivFin V m D).injective h; injection this with h1 _; exact hne h1
          simp [Function.update_of_ne hne']
        have hd : ∀ u, Function.update x (coordEquivFin V m D (.thin a0 j0)) true (coordEquivFin V m D (.dum u i)) =
            Function.update x (coordEquivFin V m D (.thin a0 j0)) false (coordEquivFin V m D (.dum u i)) := fun u => by
          have hne' : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.thin a0 j0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have ha' : ∀ b j, Function.update x (coordEquivFin V m D (.thin a0 j0)) true (coordEquivFin V m D (.act b j)) =
            Function.update x (coordEquivFin V m D (.thin a0 j0)) false (coordEquivFin V m D (.act b j)) := fun b j => by
          have hne' : coordEquivFin V m D (.act b j) ≠ coordEquivFin V m D (.thin a0 j0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        simp only [hph, ht, hd, ha']
      · simp only [c, if_neg hcond]
        rw [hsame_fn]
        intro a ha
        simp only [availSetActNoV, H_act, U_act, Finset.mem_filter, Finset.disjoint_left,
          Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
          thinB, phB, dumB, actOn, actB, x1, x0]
        have hph : Function.update x (coordEquivFin V m D (.thin a0 j0)) true (coordEquivFin V m D (.ph a)) =
            Function.update x (coordEquivFin V m D (.thin a0 j0)) false (coordEquivFin V m D (.ph a)) := by
          have hne' : coordEquivFin V m D (.ph a) ≠ coordEquivFin V m D (.thin a0 j0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have ht : Function.update x (coordEquivFin V m D (.thin a0 j0)) true (coordEquivFin V m D (.thin a i)) =
            Function.update x (coordEquivFin V m D (.thin a0 j0)) false (coordEquivFin V m D (.thin a i)) := by
          have hne' : coordEquivFin V m D (.thin a i) ≠ coordEquivFin V m D (.thin a0 j0) := by
            intro h; have := (coordEquivFin V m D).injective h
            injection this with h1 h2; exact hcond ⟨h2.symm, h1 ▸ ha⟩
          simp [Function.update_of_ne hne']
        have hd : ∀ u, Function.update x (coordEquivFin V m D (.thin a0 j0)) true (coordEquivFin V m D (.dum u i)) =
            Function.update x (coordEquivFin V m D (.thin a0 j0)) false (coordEquivFin V m D (.dum u i)) := fun u => by
          have hne' : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.thin a0 j0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have ha' : ∀ b j, Function.update x (coordEquivFin V m D (.thin a0 j0)) true (coordEquivFin V m D (.act b j)) =
            Function.update x (coordEquivFin V m D (.thin a0 j0)) false (coordEquivFin V m D (.act b j)) := fun b j => by
          have hne' : coordEquivFin V m D (.act b j) ≠ coordEquivFin V m D (.thin a0 j0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        simp only [hph, ht, hd, ha']
    | ph a0 =>
      by_cases hcond : a0 ∈ Evi
      · simp only [c, if_pos hcond]
        refine hsingle_a a0 fun a _ hne => ?_
        simp only [availSetActNoV, H_act, U_act, Finset.mem_filter, Finset.disjoint_left,
          Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
          thinB, phB, dumB, actOn, actB, x1, x0]
        have hph : Function.update x (coordEquivFin V m D (.ph a0)) true (coordEquivFin V m D (.ph a)) =
            Function.update x (coordEquivFin V m D (.ph a0)) false (coordEquivFin V m D (.ph a)) := by
          have hne' : coordEquivFin V m D (.ph a) ≠ coordEquivFin V m D (.ph a0) :=
            fun h => by have := (coordEquivFin V m D).injective h; injection this with h1; exact hne h1
          simp [Function.update_of_ne hne']
        have ht : Function.update x (coordEquivFin V m D (.ph a0)) true (coordEquivFin V m D (.thin a i)) =
            Function.update x (coordEquivFin V m D (.ph a0)) false (coordEquivFin V m D (.thin a i)) := by
          have hne' : coordEquivFin V m D (.thin a i) ≠ coordEquivFin V m D (.ph a0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have hd : ∀ u, Function.update x (coordEquivFin V m D (.ph a0)) true (coordEquivFin V m D (.dum u i)) =
            Function.update x (coordEquivFin V m D (.ph a0)) false (coordEquivFin V m D (.dum u i)) := fun u => by
          have hne' : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.ph a0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have ha' : ∀ b j, Function.update x (coordEquivFin V m D (.ph a0)) true (coordEquivFin V m D (.act b j)) =
            Function.update x (coordEquivFin V m D (.ph a0)) false (coordEquivFin V m D (.act b j)) := fun b j => by
          have hne' : coordEquivFin V m D (.act b j) ≠ coordEquivFin V m D (.ph a0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        simp only [hph, ht, hd, ha']
      · simp only [c, if_neg hcond]
        rw [hsame_fn]
        intro a ha
        have hne : a ≠ a0 := fun h => hcond (h ▸ ha)
        simp only [availSetActNoV, H_act, U_act, Finset.mem_filter, Finset.disjoint_left,
          Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
          thinB, phB, dumB, actOn, actB, x1, x0]
        have hph : Function.update x (coordEquivFin V m D (.ph a0)) true (coordEquivFin V m D (.ph a)) =
            Function.update x (coordEquivFin V m D (.ph a0)) false (coordEquivFin V m D (.ph a)) := by
          have hne' : coordEquivFin V m D (.ph a) ≠ coordEquivFin V m D (.ph a0) :=
            fun h => by have := (coordEquivFin V m D).injective h; injection this with h1; exact hne h1
          simp [Function.update_of_ne hne']
        have ht : Function.update x (coordEquivFin V m D (.ph a0)) true (coordEquivFin V m D (.thin a i)) =
            Function.update x (coordEquivFin V m D (.ph a0)) false (coordEquivFin V m D (.thin a i)) := by
          have hne' : coordEquivFin V m D (.thin a i) ≠ coordEquivFin V m D (.ph a0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have hd : ∀ u, Function.update x (coordEquivFin V m D (.ph a0)) true (coordEquivFin V m D (.dum u i)) =
            Function.update x (coordEquivFin V m D (.ph a0)) false (coordEquivFin V m D (.dum u i)) := fun u => by
          have hne' : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.ph a0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have ha' : ∀ b j, Function.update x (coordEquivFin V m D (.ph a0)) true (coordEquivFin V m D (.act b j)) =
            Function.update x (coordEquivFin V m D (.ph a0)) false (coordEquivFin V m D (.act b j)) := fun b j => by
          have hne' : coordEquivFin V m D (.act b j) ≠ coordEquivFin V m D (.ph a0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        simp only [hph, ht, hd, ha']
    | dum u0 j0 =>
      by_cases hcond : j0 = i ∧ u0 ∈ Nv
      · simp only [c, if_pos hcond]
        rcases Finset.mem_biUnion.mp hcond.2 with ⟨a0, ha0, hu0a0⟩
        refine hsingle_a a0 fun a ha hne => ?_
        have hu0_not : u0 ∉ E a \ {v} := by
          intro hu0a
          have hvu0 : v ≠ u0 := fun h => (Finset.mem_sdiff.mp hu0a0).2 (by simp [h])
          exact hne (ctx.hlin.2 v u0 hvu0 a a0 (Finset.mem_filter.mp ha).2.1
            (Finset.mem_sdiff.mp hu0a).1 (Finset.mem_filter.mp ha0).2.1
            (Finset.mem_sdiff.mp hu0a0).1)
        simp only [availSetActNoV, H_act, U_act, Finset.mem_filter, Finset.disjoint_left,
          Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
          thinB, phB, dumB, actOn, actB, x1, x0]
        have hph : Function.update x (coordEquivFin V m D (.dum u0 j0)) true (coordEquivFin V m D (.ph a)) =
            Function.update x (coordEquivFin V m D (.dum u0 j0)) false (coordEquivFin V m D (.ph a)) := by
          have hne' : coordEquivFin V m D (.ph a) ≠ coordEquivFin V m D (.dum u0 j0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have ht : Function.update x (coordEquivFin V m D (.dum u0 j0)) true (coordEquivFin V m D (.thin a i)) =
            Function.update x (coordEquivFin V m D (.dum u0 j0)) false (coordEquivFin V m D (.thin a i)) := by
          have hne' : coordEquivFin V m D (.thin a i) ≠ coordEquivFin V m D (.dum u0 j0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have ha' : ∀ b j, Function.update x (coordEquivFin V m D (.dum u0 j0)) true (coordEquivFin V m D (.act b j)) =
            Function.update x (coordEquivFin V m D (.dum u0 j0)) false (coordEquivFin V m D (.act b j)) := fun b j => by
          have hne' : coordEquivFin V m D (.act b j) ≠ coordEquivFin V m D (.dum u0 j0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have hall : (∀ ⦃u : V⦄, u ∈ E a ∧ u ∉ ({v} : Finset V) →
              ¬(u ∈ st.U_cur i ∨ u ∉ st.U_cur i ∧
                (Function.update x (coordEquivFin V m D (.dum u0 j0)) true (coordEquivFin V m D (.dum u i)) = true ∨
                  ∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                    Function.update x (coordEquivFin V m D (.dum u0 j0)) true (coordEquivFin V m D (.act b i)) = true))) ↔
            (∀ ⦃u : V⦄, u ∈ E a ∧ u ∉ ({v} : Finset V) →
              ¬(u ∈ st.U_cur i ∨ u ∉ st.U_cur i ∧
                (Function.update x (coordEquivFin V m D (.dum u0 j0)) false (coordEquivFin V m D (.dum u i)) = true ∨
                  ∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                    Function.update x (coordEquivFin V m D (.dum u0 j0)) false (coordEquivFin V m D (.act b i)) = true))) := by
          refine forall₂_congr fun u hu => ?_
          have hne' : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.dum u0 j0) := by
            intro h; have := (coordEquivFin V m D).injective h
            injection this with h1 _
            exact hu0_not (Finset.mem_sdiff.mpr (h1 ▸ hu))
          simp only [Function.update_of_ne hne', ha']
        rw [hall]
        simp only [hph, ht, ha']
      · simp only [c, if_neg hcond]
        rw [hsame_fn]
        intro a ha
        simp only [availSetActNoV, H_act, U_act, Finset.mem_filter, Finset.disjoint_left,
          Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
          thinB, phB, dumB, actOn, actB, x1, x0]
        have hph : Function.update x (coordEquivFin V m D (.dum u0 j0)) true (coordEquivFin V m D (.ph a)) =
            Function.update x (coordEquivFin V m D (.dum u0 j0)) false (coordEquivFin V m D (.ph a)) := by
          have hne' : coordEquivFin V m D (.ph a) ≠ coordEquivFin V m D (.dum u0 j0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have ht : Function.update x (coordEquivFin V m D (.dum u0 j0)) true (coordEquivFin V m D (.thin a i)) =
            Function.update x (coordEquivFin V m D (.dum u0 j0)) false (coordEquivFin V m D (.thin a i)) := by
          have hne' : coordEquivFin V m D (.thin a i) ≠ coordEquivFin V m D (.dum u0 j0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have ha' : ∀ b j, Function.update x (coordEquivFin V m D (.dum u0 j0)) true (coordEquivFin V m D (.act b j)) =
            Function.update x (coordEquivFin V m D (.dum u0 j0)) false (coordEquivFin V m D (.act b j)) := fun b j => by
          have hne' : coordEquivFin V m D (.act b j) ≠ coordEquivFin V m D (.dum u0 j0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have hall : (∀ ⦃u : V⦄, u ∈ E a ∧ u ∉ ({v} : Finset V) →
              ¬(u ∈ st.U_cur i ∨ u ∉ st.U_cur i ∧
                (Function.update x (coordEquivFin V m D (.dum u0 j0)) true (coordEquivFin V m D (.dum u i)) = true ∨
                  ∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                    Function.update x (coordEquivFin V m D (.dum u0 j0)) true (coordEquivFin V m D (.act b i)) = true))) ↔
            (∀ ⦃u : V⦄, u ∈ E a ∧ u ∉ ({v} : Finset V) →
              ¬(u ∈ st.U_cur i ∨ u ∉ st.U_cur i ∧
                (Function.update x (coordEquivFin V m D (.dum u0 j0)) false (coordEquivFin V m D (.dum u i)) = true ∨
                  ∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                    Function.update x (coordEquivFin V m D (.dum u0 j0)) false (coordEquivFin V m D (.act b i)) = true))) := by
          refine forall₂_congr fun u hu => ?_
          have hne' : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.dum u0 j0) := by
            intro h; have := (coordEquivFin V m D).injective h
            injection this with h1 h2
            exact hcond ⟨h2.symm, Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_sdiff.mpr (h1 ▸ hu)⟩⟩
          simp only [Function.update_of_ne hne', ha']
        rw [hall]
        simp only [hph, ht, ha']
    | act b0 j0 =>
      by_cases h1 : b0 ∈ Evi ∧ j0 ∈ st.L_cur b0
      · simp only [c, if_pos h1]
        refine hsingle_a b0 fun a ha hne => ?_
        -- Since b0 ∈ Evi and a ∈ Evi and a ≠ b0, by linearity (E a \ {v}) ∩ E b0 = ∅!
        have hdisj_ab : ∀ u ∈ E a \ {v}, u ∉ E b0 := by
          intro u hu hub0
          have hvu : v ≠ u := fun h => (Finset.mem_sdiff.mp hu).2 (by simp [h])
          exact hne (ctx.hlin.2 v u hvu a b0 (Finset.mem_filter.mp ha).2.1
            (Finset.mem_sdiff.mp hu).1 (Finset.mem_filter.mp h1.1).2.1 hub0)
        simp only [availSetActNoV, H_act, U_act, Finset.mem_filter, Finset.disjoint_left,
          Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
          thinB, phB, dumB, actOn, actB, x1, x0]
        have hph : Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.ph a)) =
            Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.ph a)) := by
          have hne' : coordEquivFin V m D (.ph a) ≠ coordEquivFin V m D (.act b0 j0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have ht : Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.thin a i)) =
            Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.thin a i)) := by
          have hne' : coordEquivFin V m D (.thin a i) ≠ coordEquivFin V m D (.act b0 j0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have hd : ∀ u, Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.dum u i)) =
            Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.dum u i)) := fun u => by
          have hne' : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.act b0 j0) :=
            fun h => by have := (coordEquivFin V m D).injective h; cases this
          simp [Function.update_of_ne hne']
        have hact_a : ∀ j, Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.act a j)) =
            Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.act a j)) := fun j => by
          have hne' : coordEquivFin V m D (.act a j) ≠ coordEquivFin V m D (.act b0 j0) :=
            fun h => by have := (coordEquivFin V m D).injective h; injection this with h1 _; exact hne h1
          simp [Function.update_of_ne hne']
        have hall : (∀ u, u ∈ E a ∧ u ∉ ({v} : Finset V) →
              ¬(u ∈ st.U_cur i ∨ u ∉ st.U_cur i ∧
                (Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.dum u i)) = true ∨
                  ∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                    Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.act b i)) = true))) ↔
            (∀ u, u ∈ E a ∧ u ∉ ({v} : Finset V) →
              ¬(u ∈ st.U_cur i ∨ u ∉ st.U_cur i ∧
                (Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.dum u i)) = true ∨
                  ∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                    Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.act b i)) = true))) := by
          refine forall₂_congr fun u hu => ?_
          rw [hd u]
          have hex : (∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.act b i)) = true) ↔
              (∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.act b i)) = true) := by
            constructor <;> rintro ⟨b, hbH, hub, _, hib, hact⟩
            · have hbb0 : b ≠ b0 := fun h => hdisj_ab u (Finset.mem_sdiff.mpr hu) (h ▸ hub)
              have hne' : coordEquivFin V m D (.act b i) ≠ coordEquivFin V m D (.act b0 j0) :=
                fun h => by have := (coordEquivFin V m D).injective h; injection this with h1 _; exact hbb0 h1
              rw [Function.update_of_ne hne'] at hact
              exact ⟨b, hbH, hub, hbH, hib, by rw [Function.update_of_ne hne']; exact hact⟩
            · have hbb0 : b ≠ b0 := fun h => hdisj_ab u (Finset.mem_sdiff.mpr hu) (h ▸ hub)
              have hne' : coordEquivFin V m D (.act b i) ≠ coordEquivFin V m D (.act b0 j0) :=
                fun h => by have := (coordEquivFin V m D).injective h; injection this with h1 _; exact hbb0 h1
              rw [Function.update_of_ne hne'] at hact
              exact ⟨b, hbH, hub, hbH, hib, by rw [Function.update_of_ne hne']; exact hact⟩
          simp only [hex]
        simp only [hph, ht, hact_a, hall]
      · by_cases h2 : j0 = i ∧ b0 ∈ st.H_cur ∧ i ∈ st.L_cur b0 ∧ (E b0 ∩ Nv).Nonempty
        · simp only [c, if_neg h1, if_pos h2, f]
          -- At most |E b0| ≤ r edges a ∈ Evi can satisfy (E a \ {v}) ∩ E b0 ≠ ∅
          let hitSet := Evi.filter (fun a => (E a \ {v} ∩ E b0).Nonempty)
          have hhit_card : hitSet.card ≤ r := by
            have hle_b0 : hitSet.card ≤ (E b0).card := by
              classical
              let g : Fin m → V := fun a =>
                if h : (E a \ {v} ∩ E b0).Nonempty then h.choose else v
              have hg_mem : ∀ a ∈ hitSet, g a ∈ E b0 := by
                intro a ha
                have hne := (Finset.mem_filter.mp ha).2
                simp only [g, dif_pos hne]
                exact (Finset.mem_inter.mp hne.choose_spec).2
              have hg_inj : Set.InjOn g (hitSet : Set (Fin m)) := by
                intro a1 ha1 a2 ha2 hgeq
                have ha1' := Finset.mem_filter.mp ha1
                have ha2' := Finset.mem_filter.mp ha2
                have h1' := ha1'.2
                have h2' := ha2'.2
                have hu1 : g a1 ∈ E a1 \ {v} := by
                  simp only [g, dif_pos h1']; exact (Finset.mem_inter.mp h1'.choose_spec).1
                have hu2 : g a2 ∈ E a2 \ {v} := by
                  simp only [g, dif_pos h2']; exact (Finset.mem_inter.mp h2'.choose_spec).1
                have hvu : v ≠ g a1 := fun h => (Finset.mem_sdiff.mp hu1).2 (by simp [h])
                exact ctx.hlin.2 v (g a1) hvu a1 a2
                  (Finset.mem_filter.mp ha1'.1).2.1 (Finset.mem_sdiff.mp hu1).1
                  (Finset.mem_filter.mp ha2'.1).2.1 (hgeq ▸ (Finset.mem_sdiff.mp hu2).1)
              calc hitSet.card = (hitSet.image g).card := (Finset.card_image_of_injOn hg_inj).symm
                _ ≤ (E b0).card := Finset.card_le_card (Finset.image_subset_iff.mpr hg_mem)
            exact le_trans hle_b0 (ctx.hcard b0)
          have hiff_out : ∀ a ∈ Evi, a ∉ hitSet →
              (a ∈ availSetActNoV E BV st x1 v i ↔ a ∈ availSetActNoV E BV st x0 v i) := by
            intro a ha hnot
            have hdisj_ab : ∀ u ∈ E a \ {v}, u ∉ E b0 := by
              intro u hu hub0
              exact hnot (Finset.mem_filter.mpr ⟨ha, ⟨u, Finset.mem_inter.mpr ⟨hu, hub0⟩⟩⟩)
            have hab0 : a ≠ b0 := by
              intro h; subst h
              exact h1 ⟨ha, h2.1 ▸ (Finset.mem_filter.mp ha).2.2⟩
            simp only [availSetActNoV, H_act, U_act, Finset.mem_filter, Finset.disjoint_left,
              Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
              thinB, phB, dumB, actOn, actB, x1, x0]
            have hph : Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.ph a)) =
                Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.ph a)) := by
              have hne' : coordEquivFin V m D (.ph a) ≠ coordEquivFin V m D (.act b0 j0) :=
                fun h => by have := (coordEquivFin V m D).injective h; cases this
              simp [Function.update_of_ne hne']
            have ht : Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.thin a i)) =
                Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.thin a i)) := by
              have hne' : coordEquivFin V m D (.thin a i) ≠ coordEquivFin V m D (.act b0 j0) :=
                fun h => by have := (coordEquivFin V m D).injective h; cases this
              simp [Function.update_of_ne hne']
            have hd : ∀ u, Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.dum u i)) =
                Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.dum u i)) := fun u => by
              have hne' : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.act b0 j0) :=
                fun h => by have := (coordEquivFin V m D).injective h; cases this
              simp [Function.update_of_ne hne']
            have hact_a : ∀ j, Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.act a j)) =
                Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.act a j)) := fun j => by
              have hne' : coordEquivFin V m D (.act a j) ≠ coordEquivFin V m D (.act b0 j0) :=
                fun h => by have := (coordEquivFin V m D).injective h; injection this with h1 _; exact hab0 h1
              simp [Function.update_of_ne hne']
            have hall : (∀ u, u ∈ E a ∧ u ∉ ({v} : Finset V) →
                  ¬(u ∈ st.U_cur i ∨ u ∉ st.U_cur i ∧
                    (Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.dum u i)) = true ∨
                      ∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                        Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.act b i)) = true))) ↔
                (∀ u, u ∈ E a ∧ u ∉ ({v} : Finset V) →
                  ¬(u ∈ st.U_cur i ∨ u ∉ st.U_cur i ∧
                    (Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.dum u i)) = true ∨
                      ∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                        Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.act b i)) = true))) := by
              refine forall₂_congr fun u hu => ?_
              rw [hd u]
              have hex : (∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                    Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.act b i)) = true) ↔
                  (∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                    Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.act b i)) = true) := by
                constructor <;> rintro ⟨b, hbH, hub, _, hib, hact⟩
                · have hbb0 : b ≠ b0 := fun h => hdisj_ab u (Finset.mem_sdiff.mpr hu) (h ▸ hub)
                  have hne' : coordEquivFin V m D (.act b i) ≠ coordEquivFin V m D (.act b0 j0) :=
                    fun h => by have := (coordEquivFin V m D).injective h; injection this with h1 _; exact hbb0 h1
                  rw [Function.update_of_ne hne'] at hact
                  exact ⟨b, hbH, hub, hbH, hib, by rw [Function.update_of_ne hne']; exact hact⟩
                · have hbb0 : b ≠ b0 := fun h => hdisj_ab u (Finset.mem_sdiff.mpr hu) (h ▸ hub)
                  have hne' : coordEquivFin V m D (.act b i) ≠ coordEquivFin V m D (.act b0 j0) :=
                    fun h => by have := (coordEquivFin V m D).injective h; injection this with h1 _; exact hbb0 h1
                  rw [Function.update_of_ne hne'] at hact
                  exact ⟨b, hbH, hub, hbH, hib, by rw [Function.update_of_ne hne']; exact hact⟩
              simp only [hex]
            simp only [hph, ht, hact_a, hall]
          have hsub1 : availSetActNoV E BV st x1 v i \ availSetActNoV E BV st x0 v i ⊆ hitSet := by
            intro a ha; rw [Finset.mem_sdiff] at ha
            by_contra hnot
            exact ha.2 ((hiff_out a (Finset.mem_filter.mp ha.1).1 hnot).mp ha.1)
          have hsub2 : availSetActNoV E BV st x0 v i \ availSetActNoV E BV st x1 v i ⊆ hitSet := by
            intro a ha; rw [Finset.mem_sdiff] at ha
            by_contra hnot
            exact ha.2 ((hiff_out a (Finset.mem_filter.mp ha.1).1 hnot).mpr ha.1)
          exact le_trans (abs_card_sub_le _ _ hitSet hsub1 hsub2) (by exact_mod_cast hhit_card)
        · simp only [c, if_neg h1, if_neg h2]
          rw [hsame_fn]
          intro a ha
          simp only [availSetActNoV, H_act, U_act, Finset.mem_filter, Finset.disjoint_left,
            Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
            thinB, phB, dumB, actOn, actB, x1, x0]
          have hph : Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.ph a)) =
              Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.ph a)) := by
            have hne' : coordEquivFin V m D (.ph a) ≠ coordEquivFin V m D (.act b0 j0) :=
              fun h => by have := (coordEquivFin V m D).injective h; cases this
            simp [Function.update_of_ne hne']
          have ht : Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.thin a i)) =
              Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.thin a i)) := by
            have hne' : coordEquivFin V m D (.thin a i) ≠ coordEquivFin V m D (.act b0 j0) :=
              fun h => by have := (coordEquivFin V m D).injective h; cases this
            simp [Function.update_of_ne hne']
          have hd : ∀ u, Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.dum u i)) =
              Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.dum u i)) := fun u => by
            have hne' : coordEquivFin V m D (.dum u i) ≠ coordEquivFin V m D (.act b0 j0) :=
              fun h => by have := (coordEquivFin V m D).injective h; cases this
            simp [Function.update_of_ne hne']
          have hall_a : (∀ j ∈ st.L_cur a, ¬(a ∈ st.H_cur ∧ j ∈ st.L_cur a ∧
                Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.act a j)) = true)) ↔
              (∀ j ∈ st.L_cur a, ¬(a ∈ st.H_cur ∧ j ∈ st.L_cur a ∧
                Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.act a j)) = true)) := by
            refine forall₂_congr fun j hj => ?_
            have hne' : coordEquivFin V m D (.act a j) ≠ coordEquivFin V m D (.act b0 j0) := by
              intro h; have := (coordEquivFin V m D).injective h
              injection this with h1' h2'
              exact h1 ⟨h1' ▸ ha, h1' ▸ h2' ▸ hj⟩
            simp [Function.update_of_ne hne']
          have hall_u : (∀ u, u ∈ E a ∧ u ∉ ({v} : Finset V) →
                ¬(u ∈ st.U_cur i ∨ u ∉ st.U_cur i ∧
                  (Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.dum u i)) = true ∨
                    ∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                      Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.act b i)) = true))) ↔
              (∀ u, u ∈ E a ∧ u ∉ ({v} : Finset V) →
                ¬(u ∈ st.U_cur i ∨ u ∉ st.U_cur i ∧
                  (Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.dum u i)) = true ∨
                    ∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                      Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.act b i)) = true))) := by
            refine forall₂_congr fun u hu => ?_
            rw [hd u]
            have hex : (∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                  Function.update x (coordEquivFin V m D (.act b0 j0)) true (coordEquivFin V m D (.act b i)) = true) ↔
                (∃ b ∈ st.H_cur, u ∈ E b ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧
                  Function.update x (coordEquivFin V m D (.act b0 j0)) false (coordEquivFin V m D (.act b i)) = true) := by
              constructor <;> rintro ⟨b, hbH, hub, _, hib, hact⟩
              · have hne' : coordEquivFin V m D (.act b i) ≠ coordEquivFin V m D (.act b0 j0) := by
                  intro h; have := (coordEquivFin V m D).injective h
                  injection this with h1' h2'
                  exact h2 ⟨h2'.symm, h1' ▸ hbH, h1' ▸ hib,
                    ⟨u, Finset.mem_inter.mpr ⟨h1' ▸ hub,
                      Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_sdiff.mpr hu⟩⟩⟩⟩
                rw [Function.update_of_ne hne'] at hact
                exact ⟨b, hbH, hub, hbH, hib, by rw [Function.update_of_ne hne']; exact hact⟩
              · have hne' : coordEquivFin V m D (.act b i) ≠ coordEquivFin V m D (.act b0 j0) := by
                  intro h; have := (coordEquivFin V m D).injective h
                  injection this with h1' h2'
                  exact h2 ⟨h2'.symm, h1' ▸ hbH, h1' ▸ hib,
                    ⟨u, Finset.mem_inter.mpr ⟨h1' ▸ hub,
                      Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_sdiff.mpr hu⟩⟩⟩⟩
                rw [Function.update_of_ne hne'] at hact
                exact ⟨b, hbH, hub, hbH, hib, by rw [Function.update_of_ne hne']; exact hact⟩
            simp only [hex]
          simp only [hph, ht, hall_a, hall_u]
  let dev : ℝ := 30 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ctx.hr)
  have hDtpos := Dt_pos ctx
  have hdev_pos : 0 < dev := by
    dsimp only [dev]; exact mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr_pos))
      (sq_pos_of_pos ctx.hη0)) hDtpos
  have htail := prodProb_two_sided_coord ctx f c (r : ℝ) hC hr_pos.le hlip dev hdev_pos
  refine le_trans htail (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  -- Variance bound: Vvar ≤ 10 * r^3 * η * Dt
  set Vvar := ∑ k : Coord V m D, pCoordOf E BV st r η (pAct r η D0 t ε_t) k * (c k) ^ 2
  have hEvi_le : (Evi.card : ℝ) ≤ 2 * Dt r η D0 t := by
    have h1 := ctx.hinv.deg_ub i v hv
    have hε := ctx.hε_ub
    calc (Evi.card : ℝ) = (availDeg E st.H_cur st.L_cur v i : ℝ) := rfl
      _ ≤ (1 + ε_t) * Dt r η D0 t := h1
      _ ≤ 2 * Dt r η D0 t := mul_le_mul_of_nonneg_right (by linarith) hDtpos.le
  have hNv_le : (Nv.card : ℝ) ≤ (r : ℝ) * (Evi.card : ℝ) := by
    have hnat : Nv.card ≤ ∑ a ∈ Evi, (E a \ {v}).card := Finset.card_biUnion_le
    have hnat2 : ∑ a ∈ Evi, (E a \ {v}).card ≤ Evi.card * r := by
      calc ∑ a ∈ Evi, (E a \ {v}).card
          ≤ ∑ _a ∈ Evi, r := Finset.sum_le_sum fun a _ =>
              le_trans (Finset.card_le_card Finset.sdiff_subset) (ctx.hcard a)
        _ = Evi.card * r := by rw [Finset.sum_const, smul_eq_mul]
    have hfin : (Nv.card : ℝ) ≤ (Evi.card : ℝ) * (r : ℝ) := by exact_mod_cast le_trans hnat hnat2
    linarith
  have hV_le : Vvar ≤ 10 * (r : ℝ) ^ 3 * η * Dt r η D0 t := by
    dsimp only [Vvar]
    rw [sum_coord_eq]
    have hThin_le : ∑ a : Fin m, ∑ j : Fin D,
        pCoordOf E BV st r η (pAct r η D0 t ε_t) (.thin a j) * (c (.thin a j)) ^ 2 ≤
          2 * (r : ℝ) * η * Dt r η D0 t := by
      have h1 : ∑ a : Fin m, ∑ j : Fin D,
          pCoordOf E BV st r η (pAct r η D0 t ε_t) (.thin a j) * (c (.thin a j)) ^ 2 =
          ∑ a ∈ Evi, pCoordOf E BV st r η (pAct r η D0 t ε_t) (.thin a i) := by
        rw [← Finset.sum_subset (Finset.subset_univ Evi)]
        · refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.sum_eq_single i]
          · simp [c, ha]
          · intro j _ hji; simp [c, hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro a _ ha; simp [c, ha]
      rw [h1]
      calc ∑ a ∈ Evi, pCoordOf E BV st r η (pAct r η D0 t ε_t) (.thin a i)
          ≤ ∑ _a ∈ Evi, ((r : ℝ) * η) := Finset.sum_le_sum fun a _ => pThin_le_r_mul_η ctx a i
        _ = (r : ℝ) * η * (Evi.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ (r : ℝ) * η * (2 * Dt r η D0 t) :=
            mul_le_mul_of_nonneg_left hEvi_le (mul_nonneg hr_pos.le ctx.hη0.le)
        _ = 2 * (r : ℝ) * η * Dt r η D0 t := by ring
    have hPh_le : ∑ a : Fin m,
        pCoordOf E BV st r η (pAct r η D0 t ε_t) (.ph a) * (c (.ph a)) ^ 2 ≤
          2 * η * Dt r η D0 t := by
      have h1 : ∑ a : Fin m, pCoordOf E BV st r η (pAct r η D0 t ε_t) (.ph a) * (c (.ph a)) ^ 2 =
          ∑ a ∈ Evi, pCoordOf E BV st r η (pAct r η D0 t ε_t) (.ph a) := by
        rw [← Finset.sum_subset (Finset.subset_univ Evi)]
        · refine Finset.sum_congr rfl fun a ha => by simp [c, ha]
        · intro a _ ha; simp [c, ha]
      rw [h1]
      calc ∑ a ∈ Evi, pCoordOf E BV st r η (pAct r η D0 t ε_t) (.ph a)
          ≤ ∑ _a ∈ Evi, η := Finset.sum_le_sum fun a _ => pPh_le_η ctx a
        _ = η * (Evi.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ η * (2 * Dt r η D0 t) := mul_le_mul_of_nonneg_left hEvi_le ctx.hη0.le
        _ = 2 * η * Dt r η D0 t := by ring
    have hDum_le : ∑ u : V, ∑ j : Fin D,
        pCoordOf E BV st r η (pAct r η D0 t ε_t) (.dum u j) * (c (.dum u j)) ^ 2 ≤
          2 * (r : ℝ) * η * Dt r η D0 t := by
      have h1 : ∑ u : V, ∑ j : Fin D,
          pCoordOf E BV st r η (pAct r η D0 t ε_t) (.dum u j) * (c (.dum u j)) ^ 2 =
          ∑ u ∈ Nv, pCoordOf E BV st r η (pAct r η D0 t ε_t) (.dum u i) := by
        rw [← Finset.sum_subset (Finset.subset_univ Nv)]
        · refine Finset.sum_congr rfl fun u hu => ?_
          rw [Finset.sum_eq_single i]
          · simp [c, hu]
          · intro j _ hji; simp [c, hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro u _ hu; simp [c, hu]
      rw [h1]
      calc ∑ u ∈ Nv, pCoordOf E BV st r η (pAct r η D0 t ε_t) (.dum u i)
          ≤ ∑ _u ∈ Nv, η := Finset.sum_le_sum fun u _ => pDum_le_η ctx u i
        _ = η * (Nv.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ η * ((r : ℝ) * (Evi.card : ℝ)) := mul_le_mul_of_nonneg_left hNv_le ctx.hη0.le
        _ ≤ η * ((r : ℝ) * (2 * Dt r η D0 t)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEvi_le hr_pos.le) ctx.hη0.le
        _ = 2 * (r : ℝ) * η * Dt r η D0 t := by ring
    have hAct_le : ∑ b : Fin m, ∑ j : Fin D,
        pCoordOf E BV st r η (pAct r η D0 t ε_t) (.act b j) * (c (.act b j)) ^ 2 ≤
          2 * η * Dt r η D0 t + 2 * (r : ℝ) ^ 3 * η * Dt r η D0 t := by
      -- Upper bound `(c (.act b j))^2 ≤ (if b ∈ Evi ∧ j ∈ L_cur b then 1 else 0) + (if j = i ∧ b ∈ H_cur ∧ i ∈ L_cur b ∧ (E b ∩ Nv).Nonempty then r^2 else 0)`
      have hterm : ∀ b j,
          pCoordOf E BV st r η (pAct r η D0 t ε_t) (.act b j) * (c (.act b j)) ^ 2 ≤
            (if b ∈ Evi ∧ j ∈ st.L_cur b then pAct r η D0 t ε_t else 0) +
            (if j = i ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧ (E b ∩ Nv).Nonempty
              then pAct r η D0 t ε_t * (r : ℝ) ^ 2 else 0) := by
        intro b j
        dsimp only [c]
        by_cases h1 : b ∈ Evi ∧ j ∈ st.L_cur b
        · have hbH : b ∈ st.H_cur := (Finset.mem_filter.mp h1.1).1
          have hbj : b ∈ st.H_cur ∧ j ∈ st.L_cur b := ⟨hbH, h1.2⟩
          rw [if_pos h1, if_pos h1]
          simp only [pCoordOf, if_pos hbj, one_pow, mul_one]
          have hnonneg : 0 ≤ (if j = i ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧ (E b ∩ Nv).Nonempty
              then pAct r η D0 t ε_t * (r : ℝ) ^ 2 else 0) := by
            split_ifs
            · exact mul_nonneg (pAct_pos ctx).le (sq_nonneg _)
            · exact le_refl 0
          linarith
        · rw [if_neg h1, if_neg h1, zero_add]
          by_cases h2 : j = i ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧ (E b ∩ Nv).Nonempty
          · rw [if_pos h2, if_pos h2]
            have hbj : b ∈ st.H_cur ∧ j ∈ st.L_cur b := ⟨h2.2.1, h2.1 ▸ h2.2.2.1⟩
            simp [pCoordOf, hbj]
          · rw [if_neg h2, if_neg h2]
            simp
      have hsum_le : ∑ b : Fin m, ∑ j : Fin D,
          pCoordOf E BV st r η (pAct r η D0 t ε_t) (.act b j) * (c (.act b j)) ^ 2 ≤
          (∑ b : Fin m, ∑ j : Fin D, if b ∈ Evi ∧ j ∈ st.L_cur b then pAct r η D0 t ε_t else 0) +
          (∑ b : Fin m, ∑ j : Fin D,
            if j = i ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧ (E b ∩ Nv).Nonempty
              then pAct r η D0 t ε_t * (r : ℝ) ^ 2 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => hterm b j
      refine le_trans hsum_le (add_le_add ?_ ?_)
      · -- First part: ≤ 2 * η * Dt
        have h1 : ∑ b : Fin m, ∑ j : Fin D,
            (if b ∈ Evi ∧ j ∈ st.L_cur b then pAct r η D0 t ε_t else 0) =
            ∑ b ∈ Evi, ((st.L_cur b).card : ℝ) * pAct r η D0 t ε_t := by
          rw [← Finset.sum_subset (Finset.subset_univ Evi)]
          · refine Finset.sum_congr rfl fun b hb => ?_
            rw [← Finset.sum_subset (Finset.subset_univ (st.L_cur b))]
            · simp [hb, Finset.sum_const, nsmul_eq_mul]
            · intro j _ hj; simp [hj]
          · intro b _ hb; simp [hb]
        rw [h1]
        calc ∑ b ∈ Evi, ((st.L_cur b).card : ℝ) * pAct r η D0 t ε_t
            ≤ ∑ _b ∈ Evi, η := Finset.sum_le_sum fun b hb =>
                listCard_mul_pAct_le ctx b (Finset.mem_filter.mp hb).1
          _ = η * (Evi.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ η * (2 * Dt r η D0 t) := mul_le_mul_of_nonneg_left hEvi_le ctx.hη0.le
          _ = 2 * η * Dt r η D0 t := by ring
      · -- Second part: ≤ 2 * r^3 * η * Dt
        let Hhit := st.H_cur.filter (fun b => i ∈ st.L_cur b ∧ (E b ∩ Nv).Nonempty)
        have h2 : ∑ b : Fin m, ∑ j : Fin D,
            (if j = i ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧ (E b ∩ Nv).Nonempty
              then pAct r η D0 t ε_t * (r : ℝ) ^ 2 else 0) =
            (Hhit.card : ℝ) * (pAct r η D0 t ε_t * (r : ℝ) ^ 2) := by
          have hs : ∀ b : Fin m, ∑ j : Fin D,
              (if j = i ∧ b ∈ st.H_cur ∧ i ∈ st.L_cur b ∧ (E b ∩ Nv).Nonempty
                then pAct r η D0 t ε_t * (r : ℝ) ^ 2 else 0) =
              if b ∈ Hhit then pAct r η D0 t ε_t * (r : ℝ) ^ 2 else 0 := by
            intro b
            rw [Finset.sum_eq_single i]
            · simp [Hhit]
            · intro j _ hji; simp [hji]
            · intro h; exact absurd (Finset.mem_univ i) h
          simp_rw [hs]
          rw [← Finset.sum_subset (Finset.subset_univ Hhit)]
          · simp [Finset.sum_const, nsmul_eq_mul]
          · intro b _ hb; simp [hb]
        rw [h2]
        have hHhit_sub : Hhit ⊆ Nv.biUnion (fun u => st.H_cur.filter (fun b => u ∈ E b ∧ i ∈ st.L_cur b)) := by
          intro b hb
          have hb' := Finset.mem_filter.mp hb
          rcases hb'.2.2 with ⟨u, hu⟩
          exact Finset.mem_biUnion.mpr ⟨u, (Finset.mem_inter.mp hu).2,
            Finset.mem_filter.mpr ⟨hb'.1, (Finset.mem_inter.mp hu).1, hb'.2.1⟩⟩
        have hHhit_nat : Hhit.card ≤ ∑ u ∈ Nv, availDeg E st.H_cur st.L_cur u i :=
          le_trans (Finset.card_le_card hHhit_sub) Finset.card_biUnion_le
        have hHhit_r : (Hhit.card : ℝ) ≤ ∑ u ∈ Nv, (availDeg E st.H_cur st.L_cur u i : ℝ) := by
          exact_mod_cast hHhit_nat
        have hNu_disj : ∀ u ∈ Nv, u ∉ st.U_cur i := by
          intro u hu
          rcases Finset.mem_biUnion.mp hu with ⟨a, ha, hua⟩
          have ha' := Finset.mem_filter.mp ha
          exact Finset.disjoint_left.mp (st.hListDisj a ha'.1 i ha'.2.2) (Finset.mem_sdiff.mp hua).1
        calc (Hhit.card : ℝ) * (pAct r η D0 t ε_t * (r : ℝ) ^ 2)
            = ((Hhit.card : ℝ) * pAct r η D0 t ε_t) * (r : ℝ) ^ 2 := by ring
          _ ≤ ((∑ u ∈ Nv, (availDeg E st.H_cur st.L_cur u i : ℝ)) * pAct r η D0 t ε_t) * (r : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hHhit_r (pAct_pos ctx).le) (sq_nonneg _)
          _ = (∑ u ∈ Nv, (availDeg E st.H_cur st.L_cur u i : ℝ) * pAct r η D0 t ε_t) * (r : ℝ) ^ 2 := by
              rw [Finset.sum_mul]
          _ ≤ (∑ _u ∈ Nv, η) * (r : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum fun u hu => availDeg_mul_pAct_le ctx i u (hNu_disj u hu)) (sq_nonneg _)
          _ = (Nv.card : ℝ) * η * (r : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((r : ℝ) * (Evi.card : ℝ)) * η * (r : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hNv_le ctx.hη0.le) (sq_nonneg _)
          _ ≤ ((r : ℝ) * (2 * Dt r η D0 t)) * η * (r : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hEvi_le hr_pos.le) ctx.hη0.le) (sq_nonneg _)
          _ = 2 * (r : ℝ) ^ 3 * η * Dt r η D0 t := by ring
    have hr_sq : 1 ≤ (r : ℝ) ^ 2 := by nlinarith
    have hr2 : (r : ℝ) ≤ (r : ℝ) ^ 3 := by nlinarith
    have hr3 : 1 ≤ (r : ℝ) ^ 3 := by nlinarith
    have hηD : 0 ≤ η * Dt r η D0 t := mul_nonneg ctx.hη0.le hDtpos.le
    nlinarith
  have hV0 : 0 ≤ Vvar :=
    Finset.sum_nonneg fun k _ => mul_nonneg (pCoordOf_nonneg ctx k) (sq_nonneg _)
  have hden_pos : 0 < 4 * Vvar + 2 * (r : ℝ) * dev := by
    have : 0 < 2 * (r : ℝ) * dev := mul_pos (mul_pos (by norm_num) hr_pos) hdev_pos
    linarith
  have hη0 := ctx.hη0
  have hCdev_le : 2 * (r : ℝ) * dev ≤ (r : ℝ) ^ 3 * η * Dt r η D0 t := by
    dsimp only [dev]
    have hη := η_le_inv_16000 ctx
    have hr3ηD : 0 ≤ (r : ℝ) ^ 3 * η * Dt r η D0 t := by positivity
    calc 2 * (r : ℝ) * (30 * (r : ℝ) ^ 2 * η ^ 2 * Dt r η D0 t)
        = (60 * η) * ((r : ℝ) ^ 3 * η * Dt r η D0 t) := by ring
      _ ≤ 1 * ((r : ℝ) ^ 3 * η * Dt r η D0 t) := mul_le_mul_of_nonneg_right (by linarith) hr3ηD
      _ = (r : ℝ) ^ 3 * η * Dt r η D0 t := one_mul _
  have hden_le : 4 * Vvar + 2 * (r : ℝ) * dev ≤ 41 * (r : ℝ) ^ 3 * η * Dt r η D0 t := by linarith
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
  have hrη4 : 0 ≤ (r : ℝ) * η ^ 4 * Dt r η D0 t := by positivity
  have hη1 : η ≤ 1 := le_trans (η_le_inv_16000 ctx) (by norm_num)
  calc (r : ℝ) * η ^ 4 * Dt r η D0 t * (4 * Vvar + 2 * (r : ℝ) * dev)
      ≤ (r : ℝ) * η ^ 4 * Dt r η D0 t * (41 * (r : ℝ) ^ 3 * η * Dt r η D0 t) :=
          mul_le_mul_of_nonneg_left hden_le hrη4
    _ = 41 * η * ((r : ℝ) ^ 4 * η ^ 4 * (Dt r η D0 t) ^ 2) := by ring
    _ ≤ 900 * ((r : ℝ) ^ 4 * η ^ 4 * (Dt r η D0 t) ^ 2) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = dev ^ 2 := by dsimp only [dev]; ring

end AvailDegActConc

end ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepActConc
