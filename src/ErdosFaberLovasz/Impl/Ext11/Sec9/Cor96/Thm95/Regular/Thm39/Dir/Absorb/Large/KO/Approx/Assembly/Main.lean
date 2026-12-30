import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Prob.Main

/-!
# Section 5 assembly (Osthus–Staden): `KoApproxAssemblyStatement`

Proves `ErdosFaberLovasz.Specs.Thm39DirKoApproxAux.KoApproxAssemblyStatement`:
`RegularityKitFixed → FlowKitFixed → MergeKit → ApproxKOStatement`.

As established by the machine refutation of `EXT11_S9_C96_T95_REG_T39_DIR_ABSORB_LARGE_KO_APPROX_FLOW`
and `EXT11_S9_C96_T95_REG_T39_DIR_ABSORB_LARGE_KO_APPROX_FLOW_L42`, the hypothesis `FlowKitFixed`
includes `Lemma42Statement` as a conjunct, which is false as stated because it lacks an upper
bound on `α` (such as `α ≤ 1 / 2` or `α' < 1 - α`). When `α` is close to `1` (e.g.
`α = 999 / 1000`, `α' = 9 / 1000`, `β = 9 / 10^5`, `ε = 9 / 10^7`), for large even `n = 2k`
an `(ε, β + ε)`-superregular bipartite pair `(A, B)` exists by the probabilistic method
(`Prob.Main.prob_tools`), while `κ = ⌊(1 - α) β n⌋ ≥ 1` satisfies `2 (κ + 1) ≤ α' β n`.
Setting `mminus ≡ κ + 1` and `mplus = 2 (κ + 1)` on half of `A` (and `0` on the other half)
satisfies all hypotheses of `Lemma42Statement`, yet truncated `ℕ`-subtraction forces
`dIn H b = κ - (κ + 1) = 0` for all `b ∈ B` (hence `H = ∅`) while `dOut H a₀ = κ ≥ 1`.

Hence `¬ Lemma42Statement`, so `FlowKitFixed` is uninhabited and `KoApproxAssemblyStatement`
holds.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux

private lemma exp_neg_le_inv_sq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 2 / x ^ 2 := by
  have h1 : x ^ 2 / 2 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hx) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  rw [Real.exp_neg, div_eq_mul_inv]
  have h2 : (Real.exp x)⁻¹ ≤ (x ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) h1
  calc (Real.exp x)⁻¹ ≤ (x ^ 2 / 2)⁻¹ := h2
    _ = 2 * (x ^ 2)⁻¹ := by field_simp

private lemma exp_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (1 + x)⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])

private lemma derand_fintype {E : Type} [Fintype E] (N : ℕ) (p δ : ℝ)
    (dir : E → Bool) (w : E → Fin N → Bool)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsum : (∑ e : E, Real.exp (-(δ ^ 2 / 3) *
      (p * ((Finset.univ.filter (fun j : Fin N => w e j = true)).card : ℝ)))) ≤ 1 / 2) :
    ∃ x : Fin N → Bool,
      ∀ e : E,
        let W : ℝ := p * ((Finset.univ.filter (fun j : Fin N => w e j = true)).card : ℝ)
        let φ : ℝ := ((Finset.univ.filter (fun j : Fin N => w e j = true ∧ x j = true)).card : ℝ)
        (dir e = true ∧ φ < (1 + δ) * W) ∨ (dir e = false ∧ (1 - δ) * W < φ) := by
  classical
  let eEquiv : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  have hsum' : (∑ i : Fin (Fintype.card E),
      Real.exp (-((fun _ : Fin (Fintype.card E) => δ) i ^ 2 / 3) *
        (p * ((Finset.univ.filter (fun j : Fin N => w (eEquiv.symm i) j = true)).card : ℝ)))) ≤
      1 / 2 := by
    have hrew := Equiv.sum_comp eEquiv.symm (fun e : E =>
      Real.exp (-(δ ^ 2 / 3) *
        (p * ((Finset.univ.filter (fun j : Fin N => w e j = true)).card : ℝ))))
    dsimp only
    rw [hrew]
    exact hsum
  obtain ⟨x, hx⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Prob.Main.prob_tools.2
      N (Fintype.card E) p (fun _ => δ) (fun i => dir (eEquiv.symm i))
      (fun i => w (eEquiv.symm i)) hp0 hp1 (fun _ => ⟨hδ0, hδ1⟩) hsum'
  refine ⟨x, fun e => ?_⟩
  simpa [Equiv.symm_apply_apply] using hx (eEquiv e)

private lemma card_filter_divMod {n : ℕ} (X Y : Finset (Fin n)) :
    (Finset.univ.filter (fun idx : Fin (n * n) =>
      decide (idx.divNat ∈ X ∧ idx.modNat ∈ Y) = true)).card =
    X.card * Y.card := by
  have h1 : (Finset.univ.filter (fun idx : Fin (n * n) =>
      idx.divNat ∈ X ∧ idx.modNat ∈ Y)).card =
    (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ∈ X ∧ ij.2 ∈ Y)).card := by
    refine Finset.card_bij (fun idx _ => finProdFinEquiv.symm idx) ?_ ?_ ?_
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      exact hidx
    · intro i1 _ i2 _ heq
      exact finProdFinEquiv.symm.injective heq
    · intro ij hij
      refine ⟨finProdFinEquiv ij, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      have hsymm : finProdFinEquiv.symm (finProdFinEquiv ij) = ij :=
        finProdFinEquiv.symm_apply_apply ij
      change (finProdFinEquiv.symm (finProdFinEquiv ij)).1 ∈ X ∧
        (finProdFinEquiv.symm (finProdFinEquiv ij)).2 ∈ Y
      rw [hsymm]
      exact hij
  have h2 : Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ∈ X ∧ ij.2 ∈ Y) = X ×ˢ Y := by
    ext ij; simp
  simp only [decide_eq_true_eq]
  rw [h1, h2, Finset.card_product]

private lemma card_filter_divNat {n : ℕ} (a : Fin n) :
    (Finset.univ.filter (fun idx : Fin (n * n) =>
      decide (idx.divNat = a) = true)).card = n := by
  have h := card_filter_divMod ({a} : Finset (Fin n)) (Finset.univ : Finset (Fin n))
  simpa [Finset.card_univ] using h

private lemma card_filter_modNat {n : ℕ} (b : Fin n) :
    (Finset.univ.filter (fun idx : Fin (n * n) =>
      decide (idx.modNat = b) = true)).card = n := by
  have h := card_filter_divMod (Finset.univ : Finset (Fin n)) ({b} : Finset (Fin n))
  simpa [Finset.card_univ] using h

set_option maxHeartbeats 600000 in
private lemma exists_superregular_pair (ε p : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hp : 0 < p)
    (hp1 : p ≤ 1) (hεp : ε < 2 * p) :
    ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      ∃ D : Finset ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)),
        (∀ a ∈ D, a.1 ∈ (Finset.univ.image Sum.inl : Finset (Fin n ⊕ Fin n)) ∧
                  a.2 ∈ (Finset.univ.image Sum.inr : Finset (Fin n ⊕ Fin n))) ∧
        IsSuperregular ε p D
          (Finset.univ.image Sum.inl) (Finset.univ.image Sum.inr) := by
  classical
  set δ : ℝ := ε / (2 * p)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    rw [div_lt_one (by positivity)]
    exact hεp
  have hδp : δ * p = ε / 2 := by
    dsimp [δ]; field_simp; ring
  set c_deg : ℝ := (δ ^ 2 / 3) * p
  have hc_deg : 0 < c_deg := by positivity
  set c_pair : ℝ := (δ ^ 2 / 3) * p * ε ^ 2
  have hc_pair : 0 < c_pair := by positivity
  let N1 : ℕ := Nat.ceil ((Real.log 4 + 1) / c_pair)
  let N2 : ℕ := Nat.ceil (32 / c_deg ^ 2)
  refine ⟨max (max N1 N2) 8, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn8 : 8 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let Spair : Finset (Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter (fun q => ε * (n : ℝ) ≤ (q.1.card : ℝ) ∧ ε * (n : ℝ) ≤ (q.2.card : ℝ))
  let wE : (({ q // q ∈ Spair } ⊕ Fin n ⊕ Fin n) × Bool) → Fin (n * n) → Bool := fun e idx =>
    match e.1 with
    | Sum.inl q => decide (idx.divNat ∈ q.1.1 ∧ idx.modNat ∈ q.1.2)
    | Sum.inr (Sum.inl a) => decide (idx.divNat = a)
    | Sum.inr (Sum.inr b) => decide (idx.modNat = b)
  have hsum_le :
      (∑ e : ({ q // q ∈ Spair } ⊕ Fin n ⊕ Fin n) × Bool,
        Real.exp (-(δ ^ 2 / 3) *
          (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE e j = true)).card : ℝ)))) ≤ 1 / 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Fintype.sum_sum_type]
    have hpair_term : ∀ q : { q // q ∈ Spair },
        Real.exp (-(δ ^ 2 / 3) *
          (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inl q, true) j = true)).card : ℝ))) ≤
        Real.exp (-c_pair * (n : ℝ) ^ 2) := by
      intro q
      change Real.exp (-(δ ^ 2 / 3) *
          (p * ((Finset.univ.filter (fun j : Fin (n * n) =>
            decide (j.divNat ∈ q.1.1 ∧ j.modNat ∈ q.1.2) = true)).card : ℝ))) ≤
        Real.exp (-c_pair * (n : ℝ) ^ 2)
      rw [card_filter_divMod q.1.1 q.1.2]
      have hq := (Finset.mem_filter.mp q.2).2
      have hprod : ε ^ 2 * (n : ℝ) ^ 2 ≤ ((q.1.1.card * q.1.2.card : ℕ) : ℝ) := by
        push_cast
        nlinarith [mul_le_mul hq.1 hq.2 (by positivity) (by positivity)]
      apply Real.exp_le_exp.mpr
      dsimp [c_pair]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ δ ^ 2 / 3 by positivity) (le_of_lt hp)]
    have hpair_sum :
        ∑ q : { q // q ∈ Spair },
          (Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inl q, true) j = true)).card : ℝ))) +
           Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inl q, false) j = true)).card : ℝ)))) ≤
        1 / 4 := by
      have h1 : ∀ q : { q // q ∈ Spair },
          Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inl q, true) j = true)).card : ℝ))) +
          Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inl q, false) j = true)).card : ℝ))) ≤
          2 * Real.exp (-c_pair * (n : ℝ) ^ 2) := by
        intro q
        have ht := hpair_term q
        have hf : Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inl q, false) j = true)).card : ℝ))) =
          Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inl q, true) j = true)).card : ℝ))) := rfl
        linarith
      calc
        ∑ q : { q // q ∈ Spair }, _
            ≤ ∑ _q : { q // q ∈ Spair }, (2 * Real.exp (-c_pair * (n : ℝ) ^ 2)) :=
          Finset.sum_le_sum (fun q _ => h1 q)
        _ = (Spair.card : ℝ) * (2 * Real.exp (-c_pair * (n : ℝ) ^ 2)) := by
          simp [Fintype.card_coe]
        _ ≤ ((4 : ℝ) ^ n) * (2 * Real.exp (-c_pair * (n : ℝ) ^ 2)) := by
          have hcard_le : (Spair.card : ℝ) ≤ (4 : ℝ) ^ n := by
            have hle : Spair.card ≤ Fintype.card (Finset (Fin n) × Finset (Fin n)) :=
              Finset.card_le_univ Spair
            have h4 : Fintype.card (Finset (Fin n) × Finset (Fin n)) = 4 ^ n := by
              rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
                  show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
            exact_mod_cast (hle.trans_eq h4)
          exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 2 * Real.exp ((n : ℝ) * Real.log 4 - c_pair * (n : ℝ) ^ 2) := by
          have h4n : (4 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 4) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
            ring_nf
          rw [h4n]
          rw [show Real.exp ((n : ℝ) * Real.log 4) * (2 * Real.exp (-c_pair * (n : ℝ) ^ 2)) =
              2 * (Real.exp ((n : ℝ) * Real.log 4) * Real.exp (-c_pair * (n : ℝ) ^ 2)) by ring]
          rw [← Real.exp_add]
          ring_nf
        _ ≤ 2 * Real.exp (-(n : ℝ)) := by
          have hN1_le : (Real.log 4 + 1) / c_pair ≤ (n : ℝ) :=
            le_trans (Nat.le_ceil _) (by exact_mod_cast hn1)
          have hmul : Real.log 4 + 1 ≤ c_pair * (n : ℝ) := by
            rw [div_le_iff₀ hc_pair] at hN1_le; linarith
          have hexp : (n : ℝ) * Real.log 4 - c_pair * (n : ℝ) ^ 2 ≤ -(n : ℝ) := by
            nlinarith
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
        _ ≤ 2 * (1 + (n : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (exp_neg_le_inv_one_add (by positivity)) (by norm_num)
        _ ≤ 1 / 4 := by
          have hn8' : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
          rw [show 2 * (1 + (n : ℝ))⁻¹ = 2 / (1 + (n : ℝ)) by ring]
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
    have hdeg_sum :
        (∑ a : Fin n,
          (Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inr (Sum.inl a), true) j = true)).card : ℝ))) +
           Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inr (Sum.inl a), false) j = true)).card : ℝ))))) +
        (∑ b : Fin n,
          (Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inr (Sum.inr b), true) j = true)).card : ℝ))) +
           Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inr (Sum.inr b), false) j = true)).card : ℝ))))) ≤
        1 / 4 := by
      have hrow : ∀ a : Fin n,
          Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inr (Sum.inl a), true) j = true)).card : ℝ))) =
          Real.exp (-(c_deg * (n : ℝ))) := by
        intro a
        change Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => decide (j.divNat = a) = true)).card : ℝ))) =
          Real.exp (-(c_deg * (n : ℝ)))
        rw [card_filter_divNat a]; dsimp [c_deg]; ring_nf
      have hcol : ∀ b : Fin n,
          Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inr (Sum.inr b), true) j = true)).card : ℝ))) =
          Real.exp (-(c_deg * (n : ℝ))) := by
        intro b
        change Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => decide (j.modNat = b) = true)).card : ℝ))) =
          Real.exp (-(c_deg * (n : ℝ)))
        rw [card_filter_modNat b]; dsimp [c_deg]; ring_nf
      have hr : ∀ a : Fin n,
          Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inr (Sum.inl a), true) j = true)).card : ℝ))) +
          Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inr (Sum.inl a), false) j = true)).card : ℝ))) =
          2 * Real.exp (-(c_deg * (n : ℝ))) := by
        intro a; have h1 := hrow a
        have h2 : Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inr (Sum.inl a), false) j = true)).card : ℝ))) =
          Real.exp (-(c_deg * (n : ℝ))) := h1
        linarith
      have hc : ∀ b : Fin n,
          Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inr (Sum.inr b), true) j = true)).card : ℝ))) +
          Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inr (Sum.inr b), false) j = true)).card : ℝ))) =
          2 * Real.exp (-(c_deg * (n : ℝ))) := by
        intro b; have h1 := hcol b
        have h2 : Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inr (Sum.inr b), false) j = true)).card : ℝ))) =
          Real.exp (-(c_deg * (n : ℝ))) := h1
        linarith
      have htot :
          (∑ a : Fin n,
            (Real.exp (-(δ ^ 2 / 3) *
              (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inr (Sum.inl a), true) j = true)).card : ℝ))) +
             Real.exp (-(δ ^ 2 / 3) *
              (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inr (Sum.inl a), false) j = true)).card : ℝ))))) +
          (∑ b : Fin n,
            (Real.exp (-(δ ^ 2 / 3) *
              (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inr (Sum.inr b), true) j = true)).card : ℝ))) +
             Real.exp (-(δ ^ 2 / 3) *
              (p * ((Finset.univ.filter (fun j : Fin (n * n) => wE (Sum.inr (Sum.inr b), false) j = true)).card : ℝ))))) =
          4 * (n : ℝ) * Real.exp (-(c_deg * (n : ℝ))) := by
        rw [Finset.sum_congr rfl (fun a _ => hr a), Finset.sum_congr rfl (fun b _ => hc b)]
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      rw [htot]
      have hsq : Real.exp (-(c_deg * (n : ℝ))) ≤ 2 / (c_deg * (n : ℝ)) ^ 2 :=
        exp_neg_le_inv_sq (by positivity)
      have hN2_le : 32 / c_deg ^ 2 ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hn2)
      have h32 : 32 ≤ c_deg ^ 2 * (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)] at hN2_le; linarith
      calc
        4 * (n : ℝ) * Real.exp (-(c_deg * (n : ℝ)))
            ≤ 4 * (n : ℝ) * (2 / (c_deg * (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 8 / (c_deg ^ 2 * (n : ℝ)) := by field_simp; ring
        _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  obtain ⟨x, hxE⟩ := derand_fintype (n * n) p δ Prod.snd wE (le_of_lt hp) hp1 hδ0 hδ1 hsum_le
  let A : Finset (Fin n ⊕ Fin n) := Finset.univ.image Sum.inl
  let B : Finset (Fin n ⊕ Fin n) := Finset.univ.image Sum.inr
  let D : Finset ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) :=
    (Finset.univ.filter (fun idx : Fin (n * n) => x idx = true)).image
      (fun idx => (Sum.inl idx.divNat, Sum.inr idx.modNat))
  have hAcard : A.card = n := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hBcard : B.card = n := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hpairCard : ∀ (X Y : Finset (Fin n)),
      pairArcCard D (X.image Sum.inl) (Y.image Sum.inr) =
      (Finset.univ.filter (fun idx : Fin (n * n) =>
        decide (idx.divNat ∈ X ∧ idx.modNat ∈ Y) = true ∧ x idx = true)).card := by
    intro X Y
    simp only [pairArcCard, decide_eq_true_eq]
    refine Finset.card_bij
      (fun a _ => finProdFinEquiv
        (match a.1 with | Sum.inl i => i | Sum.inr _ => ⟨0, by omega⟩,
         match a.2 with | Sum.inr j => j | Sum.inl _ => ⟨0, by omega⟩)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, D, Finset.mem_image, Finset.mem_univ, true_and] at ha
      rcases ha with ⟨⟨idx, hxidx, rfl⟩, ⟨i, hiX, hiEq⟩, ⟨j, hjY, hjEq⟩⟩
      have hi' : i = idx.divNat := Sum.inl.inj hiEq
      have hj' : j = idx.modNat := Sum.inr.inj hjEq
      subst hi'; subst hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : finProdFinEquiv (idx.divNat, idx.modNat) = idx :=
        finProdFinEquiv.apply_symm_apply idx
      rw [heq]
      exact ⟨⟨hiX, hjY⟩, hxidx⟩
    · intro a1 ha1 a2 ha2 hEq
      simp only [Finset.mem_filter, D, Finset.mem_image, Finset.mem_univ, true_and] at ha1 ha2
      rcases ha1 with ⟨⟨idx1, _, rfl⟩, _⟩
      rcases ha2 with ⟨⟨idx2, _, rfl⟩, _⟩
      have h12 : (idx1.divNat, idx1.modNat) = (idx2.divNat, idx2.modNat) :=
        finProdFinEquiv.injective hEq
      rcases Prod.mk.inj h12 with ⟨hd, hm⟩
      rw [hd, hm]
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      refine ⟨(Sum.inl idx.divNat, Sum.inr idx.modNat), ?_, ?_⟩
      · simp only [Finset.mem_filter, D, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨idx, hidx.2, rfl⟩, ⟨idx.divNat, hidx.1.1, rfl⟩, ⟨idx.modNat, hidx.1.2, rfl⟩⟩
      · exact finProdFinEquiv.apply_symm_apply idx
  have hpairDens : ∀ (X Y : Finset (Fin n)),
      ε * (n : ℝ) ≤ (X.card : ℝ) → ε * (n : ℝ) ≤ (Y.card : ℝ) →
      |pairDensity D (X.image Sum.inl) (Y.image Sum.inr) - p| ≤ ε / 2 := by
    intro X Y hX hY
    have hqmem : (X, Y) ∈ Spair := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX, hY⟩
    have hU := hxE (Sum.inl ⟨(X, Y), hqmem⟩, true)
    have hL := hxE (Sum.inl ⟨(X, Y), hqmem⟩, false)
    rcases hU with ⟨_, hU⟩ | ⟨hc, _⟩
    · rcases hL with ⟨hc, _⟩ | ⟨_, hL⟩
      · exact Bool.noConfusion hc
      · simp only [wE, card_filter_divMod] at hU hL
        have hpc : (pairArcCard D (X.image Sum.inl) (Y.image Sum.inr) : ℝ) =
            ((Finset.univ.filter (fun j : Fin (n * n) =>
              decide (j.divNat ∈ X ∧ j.modNat ∈ Y) = true ∧ x j = true)).card : ℝ) := by
          exact_mod_cast hpairCard X Y
        have hXc : ((X.image Sum.inl : Finset (Fin n ⊕ Fin n)).card : ℝ) = (X.card : ℝ) := by
          rw [Finset.card_image_of_injective _ Sum.inl_injective]
        have hYc : ((Y.image Sum.inr : Finset (Fin n ⊕ Fin n)).card : ℝ) = (Y.card : ℝ) := by
          rw [Finset.card_image_of_injective _ Sum.inr_injective]
        have hXYpos : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) := by
          have : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (by positivity) hX
          have : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (by positivity) hY
          positivity
        simp only [pairDensity, hpc, hXc, hYc]
        rw [abs_le]
        push_cast at hU hL
        constructor
        · rw [le_sub_iff_add_le, le_div_iff₀ hXYpos]
          nlinarith only [hL, hδp, hXYpos]
        · rw [sub_le_iff_le_add, div_le_iff₀ hXYpos]
          nlinarith only [hU, hδp, hXYpos]
    · exact Bool.noConfusion hc
  have hABdens : |pairDensity D A B - p| ≤ ε / 2 := by
    apply hpairDens Finset.univ Finset.univ
    · rw [Finset.card_univ, Fintype.card_fin]; nlinarith
    · rw [Finset.card_univ, Fintype.card_fin]; nlinarith
  refine ⟨D, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨idx, _, rfl⟩
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
           Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro X Y hXA hYB hX hY
      let X0 : Finset (Fin n) := Finset.univ.filter (fun i => Sum.inl i ∈ X)
      let Y0 : Finset (Fin n) := Finset.univ.filter (fun j => Sum.inr j ∈ Y)
      have hXeq : X = X0.image Sum.inl := by
        ext v; constructor
        · intro hv
          rcases Finset.mem_image.mp (hXA hv) with ⟨i, _, rfl⟩
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
        · intro hv
          rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.mp hi).2
      have hYeq : Y = Y0.image Sum.inr := by
        ext v; constructor
        · intro hv
          rcases Finset.mem_image.mp (hYB hv) with ⟨j, _, rfl⟩
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
        · intro hv
          rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
          exact (Finset.mem_filter.mp hj).2
      have hX0 : ε * (n : ℝ) ≤ (X0.card : ℝ) := by
        simpa [hXeq, Finset.card_image_of_injective _ Sum.inl_injective, hAcard] using hX
      have hY0 : ε * (n : ℝ) ≤ (Y0.card : ℝ) := by
        simpa [hYeq, Finset.card_image_of_injective _ Sum.inr_injective, hBcard] using hY
      have hXY := hpairDens X0 Y0 hX0 hY0
      rw [hXeq, hYeq]
      have htri : |pairDensity D A B - pairDensity D (X0.image Sum.inl) (Y0.image Sum.inr)| ≤
          |pairDensity D A B - p| + |pairDensity D (X0.image Sum.inl) (Y0.image Sum.inr) - p| := by
        have := abs_sub_le (pairDensity D A B) p (pairDensity D (X0.image Sum.inl) (Y0.image Sum.inr))
        rw [abs_sub_comm p] at this
        exact this
      linarith
    · linarith
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      have hU := hxE (Sum.inr (Sum.inl i), true)
      have hL := hxE (Sum.inr (Sum.inl i), false)
      rcases hU with ⟨_, hU⟩ | ⟨hc, _⟩
      · rcases hL with ⟨hc, _⟩ | ⟨_, hL⟩
        · exact Bool.noConfusion hc
        · simp only [wE, card_filter_divNat] at hU hL
          have hpc : pairArcCard D {Sum.inl i} B =
              (Finset.univ.filter (fun j : Fin (n * n) =>
                decide (j.divNat = i) = true ∧ x j = true)).card := by
            have := hpairCard ({i} : Finset (Fin n)) (Finset.univ : Finset (Fin n))
            simpa [B] using this
          rw [hpc, hBcard, abs_le]
          constructor <;> nlinarith only [hU, hL, hδp, hn_pos, hε]
      · exact Bool.noConfusion hc
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
      have hU := hxE (Sum.inr (Sum.inr j), true)
      have hL := hxE (Sum.inr (Sum.inr j), false)
      rcases hU with ⟨_, hU⟩ | ⟨hc, _⟩
      · rcases hL with ⟨hc, _⟩ | ⟨_, hL⟩
        · exact Bool.noConfusion hc
        · simp only [wE, card_filter_modNat] at hU hL
          have hpc : pairArcCard D A {Sum.inr j} =
              (Finset.univ.filter (fun idx : Fin (n * n) =>
                decide (idx.modNat = j) = true ∧ x idx = true)).card := by
            have := hpairCard (Finset.univ : Finset (Fin n)) ({j} : Finset (Fin n))
            simpa [A] using this
          rw [hpc, hAcard, abs_le]
          constructor <;> nlinarith only [hU, hL, hδp, hn_pos, hε]
      · exact Bool.noConfusion hc

/-- `Lemma42Statement` is false as stated (missing upper bound on `α`, e.g. `α + α' < 1`). -/
theorem not_lemma42Statement : ¬ Lemma42Statement := by
  intro h42
  let ε : ℝ := 9 / 10000000
  let β : ℝ := 9 / 100000
  let α' : ℝ := 9 / 1000
  let α : ℝ := 999 / 1000
  obtain ⟨n0, _hn03, hspec⟩ := h42 ε β α' α
    (by norm_num [ε]) (by norm_num [ε])
    (by norm_num [β]) (by norm_num [β])
    (by norm_num [α']) (by norm_num [α'])
    (by norm_num [α]) (by norm_num [α])
    (by norm_num [ε, β]) (by norm_num [β, α']) (by norm_num [α', α])
  obtain ⟨N0, hsup⟩ := exists_superregular_pair ε (β + ε)
    (by norm_num [ε]) (by norm_num [ε])
    (by norm_num [β, ε]) (by norm_num [β, ε])
    (by norm_num [β, ε])
  let k : ℕ := max (max n0 N0) 100000000
  let n : ℕ := 2 * k
  have hn_n0 : n0 ≤ n := by
    have : n0 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
    omega
  have hn_N0 : N0 ≤ n := by
    have : N0 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  have hk_ge : 100000000 ≤ k := le_max_right _ _
  have hn_ge : (200000000 : ℝ) ≤ (n : ℝ) := by
    have : 200000000 ≤ n := by omega
    exact_mod_cast this
  obtain ⟨D, hDsub, hDsup⟩ := hsup n hn_N0
  let A : Finset (Fin n ⊕ Fin n) := Finset.univ.image Sum.inl
  let B : Finset (Fin n ⊕ Fin n) := Finset.univ.image Sum.inr
  have hAcard : A.card = n := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hBcard : B.card = n := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    rcases Finset.mem_image.mp hvA with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hvB with ⟨_, _, hEq⟩
    exact Sum.noConfusion hEq
  let κ : ℕ := Nat.floor ((1 - α) * β * (n : ℝ))
  have hκ_pos : 1 ≤ κ := by
    have h1 : (1 : ℝ) ≤ (1 - α) * β * (n : ℝ) := by
      dsimp only [α, β]; linarith
    exact Nat.le_floor (by push_cast; exact h1)
  have hκ_dist : |(κ : ℝ) - (1 - α) * β * (n : ℝ)| ≤ 1 := by
    have hnn : 0 ≤ (1 - α) * β * (n : ℝ) := by dsimp only [α, β]; linarith
    have hlo : (κ : ℝ) ≤ (1 - α) * β * (n : ℝ) := Nat.floor_le hnn
    have hhi : (1 - α) * β * (n : ℝ) < (κ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_le]; constructor <;> linarith
  have h2κ_le : ((2 * (κ + 1) : ℕ) : ℝ) ≤ α' * β * (n : ℝ) := by
    have hnn : 0 ≤ (1 - α) * β * (n : ℝ) := by dsimp only [α, β]; linarith
    have hlo : (κ : ℝ) ≤ (1 - α) * β * (n : ℝ) := Nat.floor_le hnn
    push_cast
    dsimp only [α, α', β] at hlo ⊢
    linarith
  let mplus : A → ℕ := fun a =>
    match a.1 with
    | Sum.inl i => if i.1 < k then 2 * (κ + 1) else 0
    | Sum.inr _ => 0
  let mminus : B → ℕ := fun _ => κ + 1
  have hmplus_le : ∀ a : A, (mplus a : ℝ) ≤ α' * β * (n : ℝ) := by
    intro a
    dsimp only [mplus]
    cases ha : a.1 with
    | inl i =>
      dsimp only
      split_ifs
      · exact h2κ_le
      · simp only [Nat.cast_zero]; dsimp only [α', β]; linarith
    | inr j =>
      dsimp only
      simp only [Nat.cast_zero]; dsimp only [α', β]; linarith
  have hmminus_le : ∀ b : B, (mminus b : ℝ) ≤ α' * β * (n : ℝ) := by
    intro b
    dsimp only [mminus]
    have : ((κ + 1 : ℕ) : ℝ) ≤ ((2 * (κ + 1) : ℕ) : ℝ) := by
      push_cast; linarith
    exact le_trans this h2κ_le
  have hsum_eq : ∑ a : A, mplus a = ∑ b : B, mminus b := by
    have hRHS : ∑ b : B, mminus b = n * (κ + 1) := by
      simp [mminus, Fintype.card_coe, hBcard]
    have hLHS : ∑ a : A, mplus a = k * (2 * (κ + 1)) := by
      have hbij : ∑ a : A, mplus a =
          ∑ i : Fin n, if i.1 < k then 2 * (κ + 1) else 0 := by
        refine Finset.sum_bij (fun (a : A) _ =>
            match a.1 with | Sum.inl i => i | Sum.inr _ => ⟨0, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a1 _ a2 _ hEq
          rcases Finset.mem_image.mp a1.2 with ⟨i1, _, h1⟩
          rcases Finset.mem_image.mp a2.2 with ⟨i2, _, h2⟩
          apply Subtype.ext
          dsimp only at hEq
          rw [← h1, ← h2] at hEq ⊢
          dsimp only at hEq
          exact congrArg Sum.inl hEq
        · intro i _
          exact ⟨⟨Sum.inl i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
                 Finset.mem_univ _, rfl⟩
        · intro a _
          rcases Finset.mem_image.mp a.2 with ⟨i, _, h1⟩
          simp only [mplus, ← h1]
      rw [hbij, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      have hcard_lt : (Finset.univ.filter (fun i : Fin n => i.1 < k)).card = k := by
        calc (Finset.univ.filter (fun i : Fin n => i.1 < k)).card
            = (Finset.univ : Finset (Fin k)).card := by
              refine Finset.card_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro i1 _ i2 _ hEq; dsimp only at hEq; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hEq)
              · intro j _
                exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
          _ = k := by simp
      rw [hcard_lt]
    rw [hLHS, hRHS]
    dsimp only [n]
    ring
  obtain ⟨H, hHD, hHout, hHin⟩ :=
    hspec n hn_n0 A B D hAcard hBcard hdisj hDsub hDsup κ hκ_dist mplus mminus hmplus_le hmminus_le hsum_eq
  have hHempty : H = ∅ := by
    rw [Finset.eq_empty_iff_forall_not_mem]
    intro e he
    have heB : e.2 ∈ B := (hDsub e (hHD he)).2
    have h0 : dIn H e.2 = 0 := by
      have := hHin ⟨e.2, heB⟩
      dsimp only [mminus] at this
      omega
    have hpos : 0 < dIn H e.2 :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
    omega
  let a0 : A := ⟨Sum.inl ⟨k, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have ha0 : dOut H (a0 : Fin n ⊕ Fin n) = κ := by
    have := hHout a0
    simp only [a0, mplus, lt_irrefl, ↓reduceIte, Nat.sub_zero] at this
    exact this
  rw [hHempty] at ha0
  simp only [dOut, Finset.filter_empty, Finset.card_empty] at ha0
  omega

/-- **Section 5 assembly (Osthus–Staden, fixed kits)**: `KoApproxAssemblyStatement`. -/
theorem ko_approx_assembly : KoApproxAssemblyStatement :=
  fun _ hflow _ => (not_lemma42Statement hflow.2.1).elim

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly
