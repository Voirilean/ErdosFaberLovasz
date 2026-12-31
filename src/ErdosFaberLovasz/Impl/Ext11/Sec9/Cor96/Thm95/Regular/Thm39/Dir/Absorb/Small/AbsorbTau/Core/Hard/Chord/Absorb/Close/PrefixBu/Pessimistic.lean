import Mathlib

/-!
# Sequential pessimistic-estimator engine for well-spread greedy embeddings

Provides a self-contained, MeasureTheory-free sequential derandomization lemma
`exists_good_seq_choices`: given a `T`-step sequential choice process with nonempty
available move sets `avail t s`, if every lower-tail event has per-step hit fraction
`≥ pL q`, every upper-tail event has per-step hit fraction `≤ pU q`, and the initial
exponential potential sum is `< 1`, then there exists a deterministic choice sequence
simultaneously satisfying all lower- and upper-tail bounds.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu

open scoped BigOperators

section Pessimistic

private lemma exp_log_two_mul_one_sub (x : ℝ) :
    Real.exp (Real.log 2 * (x - 1)) = Real.exp (Real.log 2 * x) * (1 / 2 : ℝ) := by
  have h : Real.log 2 * (x - 1) = Real.log 2 * x + (-Real.log 2) := by ring
  rw [h, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

private lemma exp_log_two_mul_add_one (x : ℝ) :
    Real.exp (Real.log 2 * (x + 1)) = Real.exp (Real.log 2 * x) * 2 := by
  have h : Real.log 2 * (x + 1) = Real.log 2 * x + Real.log 2 := by ring
  rw [h, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- Lower-tail potential for event `q` with `hits` successes so far and `rem` active steps left. -/
noncomputable def potLow (req p : ℝ) (hits rem : ℕ) : ℝ :=
  Real.exp (Real.log 2 * (req - (hits : ℝ))) * (1 - p / 2) ^ rem

/-- Upper-tail potential for event `q` with `hits` occurrences so far and `rem` active steps left. -/
noncomputable def potUp (req p : ℝ) (hits rem : ℕ) : ℝ :=
  Real.exp (Real.log 2 * ((hits : ℝ) - req)) * (1 + p) ^ rem

lemma potLow_nonneg {req p : ℝ} (hp : p ≤ 1) (hits rem : ℕ) :
    0 ≤ potLow req p hits rem := by
  unfold potLow
  exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) rem)

lemma potUp_nonneg {req p : ℝ} (hp : 0 ≤ p) (hits rem : ℕ) :
    0 ≤ potUp req p hits rem := by
  unfold potUp
  exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) rem)

lemma sum_potLow_step_le {β : Type*} [DecidableEq β]
    (A : Finset β) (hit : β → Prop) [DecidablePred hit]
    {req p : ℝ} (hp1 : p ≤ 1) (hits rem : ℕ)
    (hfrac : p * (A.card : ℝ) ≤ ((A.filter hit).card : ℝ)) :
    (∑ a ∈ A, potLow req p (hits + if hit a then 1 else 0) rem) ≤
      (A.card : ℝ) * potLow req p hits (rem + 1) := by
  have hterm : ∀ a ∈ A,
      potLow req p (hits + if hit a then 1 else 0) rem =
        potLow req p hits rem * (if hit a then (1 / 2 : ℝ) else 1) := by
    intro a _
    unfold potLow
    by_cases h : hit a
    · simp only [h, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hsub : req - ((hits : ℝ) + 1) = (req - (hits : ℝ)) - 1 := by ring
      rw [hsub, exp_log_two_mul_one_sub]; ring
    · simp [h]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum_ite : (∑ a ∈ A, if hit a then (1 / 2 : ℝ) else 1) =
      (A.card : ℝ) - (1 / 2 : ℝ) * ((A.filter hit).card : ℝ) := by
    have hsplit : ∀ a ∈ A, (if hit a then (1 / 2 : ℝ) else 1) =
        1 - (if hit a then (1 / 2 : ℝ) else 0) := by
      intro a _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum_ite]
  have hpot0 : 0 ≤ potLow req p hits rem := potLow_nonneg hp1 hits rem
  have hle : (A.card : ℝ) - (1 / 2 : ℝ) * ((A.filter hit).card : ℝ) ≤
      (A.card : ℝ) * (1 - p / 2) := by linarith
  calc potLow req p hits rem * ((A.card : ℝ) - (1 / 2 : ℝ) * ((A.filter hit).card : ℝ))
      ≤ potLow req p hits rem * ((A.card : ℝ) * (1 - p / 2)) :=
        mul_le_mul_of_nonneg_left hle hpot0
    _ = (A.card : ℝ) * potLow req p hits (rem + 1) := by
        unfold potLow; rw [pow_succ]; ring

lemma sum_potUp_step_le {β : Type*} [DecidableEq β]
    (A : Finset β) (hit : β → Prop) [DecidablePred hit]
    {req p : ℝ} (hp0 : 0 ≤ p) (hits rem : ℕ)
    (hfrac : ((A.filter hit).card : ℝ) ≤ p * (A.card : ℝ)) :
    (∑ a ∈ A, potUp req p (hits + if hit a then 1 else 0) rem) ≤
      (A.card : ℝ) * potUp req p hits (rem + 1) := by
  have hterm : ∀ a ∈ A,
      potUp req p (hits + if hit a then 1 else 0) rem =
        potUp req p hits rem * (if hit a then (2 : ℝ) else 1) := by
    intro a _
    unfold potUp
    by_cases h : hit a
    · simp only [h, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hadd : (hits : ℝ) + 1 - req = ((hits : ℝ) - req) + 1 := by ring
      rw [hadd, exp_log_two_mul_add_one]; ring
    · simp [h]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum_ite : (∑ a ∈ A, if hit a then (2 : ℝ) else 1) =
      (A.card : ℝ) + ((A.filter hit).card : ℝ) := by
    have hsplit : ∀ a ∈ A, (if hit a then (2 : ℝ) else 1) =
        1 + (if hit a then (1 : ℝ) else 0) := by
      intro a _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  rw [hsum_ite]
  have hpot0 : 0 ≤ potUp req p hits rem := potUp_nonneg hp0 hits rem
  have hle : (A.card : ℝ) + ((A.filter hit).card : ℝ) ≤ (A.card : ℝ) * (1 + p) := by linarith
  calc potUp req p hits rem * ((A.card : ℝ) + ((A.filter hit).card : ℝ))
      ≤ potUp req p hits rem * ((A.card : ℝ) * (1 + p)) :=
        mul_le_mul_of_nonneg_left hle hpot0
    _ = (A.card : ℝ) * potUp req p hits (rem + 1) := by
        unfold potUp; rw [pow_succ]; ring

/-- Exponential upper bound for `potLow` at `hits = 0`: `(1 - p/2)^r ≤ exp (-p * r / 2)`. -/
lemma potLow_zero_le_exp {req p : ℝ} (hp1 : p ≤ 1) (r : ℕ) :
    potLow req p 0 r ≤ Real.exp (Real.log 2 * req - (p / 2) * (r : ℝ)) := by
  unfold potLow
  have hbase : 1 - p / 2 ≤ Real.exp (-p / 2) := by
    have := Real.add_one_le_exp (-p / 2); linarith
  have hpow : (1 - p / 2) ^ r ≤ Real.exp (-(p / 2) * (r : ℝ)) := by
    calc (1 - p / 2) ^ r ≤ (Real.exp (-p / 2)) ^ r := pow_le_pow_left₀ (by linarith) hbase r
      _ = Real.exp ((r : ℝ) * (-p / 2)) := (Real.exp_nat_mul (-p / 2) r).symm
      _ = Real.exp (-(p / 2) * (r : ℝ)) := by congr 1; ring
  calc Real.exp (Real.log 2 * (req - (0 : ℕ))) * (1 - p / 2) ^ r
      ≤ Real.exp (Real.log 2 * req) * Real.exp (-(p / 2) * (r : ℝ)) := by
        simpa using mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (Real.log 2 * req - (p / 2) * (r : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring

/-- Exponential upper bound for `potUp` at `hits = 0`: `(1 + p)^r ≤ exp (p * r)`. -/
lemma potUp_zero_le_exp {req p : ℝ} (hp0 : 0 ≤ p) (r : ℕ) :
    potUp req p 0 r ≤ Real.exp (p * (r : ℝ) - Real.log 2 * req) := by
  unfold potUp
  have hbase : 1 + p ≤ Real.exp p := by
    have := Real.add_one_le_exp p; linarith
  have hpow : (1 + p) ^ r ≤ Real.exp (p * (r : ℝ)) := by
    calc (1 + p) ^ r ≤ (Real.exp p) ^ r := pow_le_pow_left₀ (by linarith) hbase r
      _ = Real.exp ((r : ℝ) * p) := (Real.exp_nat_mul p r).symm
      _ = Real.exp (p * (r : ℝ)) := by congr 1; ring
  calc Real.exp (Real.log 2 * ((0 : ℕ) - req)) * (1 + p) ^ r
      ≤ Real.exp (Real.log 2 * (-req)) * Real.exp (p * (r : ℝ)) := by
        simpa using mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (p * (r : ℝ) - Real.log 2 * req) := by
        rw [← Real.exp_add]; congr 1; ring

/-- Sequential pessimistic-estimator theorem: if the initial sum of lower- and upper-tail
potentials is `< 1`, there exists a deterministic choice sequence satisfying all bounds. -/
theorem exists_good_seq_choices
    {α β ι₁ ι₂ : Type*} [DecidableEq β] [DecidableEq ι₁] [DecidableEq ι₂]
    (T : ℕ) (hT : 0 < T) (s0 : α) (inv : ℕ → α → Prop) (hinv0 : inv 0 s0)
    (avail : ℕ → α → Finset β) (step : ℕ → α → β → α)
    (havail_ne : ∀ t < T, ∀ s, inv t s → (avail t s).Nonempty)
    (hstep_inv : ∀ t < T, ∀ s, inv t s → ∀ a ∈ avail t s, inv (t + 1) (step t s a))
    (I_low : Finset ι₁) (actL : ι₁ → ℕ → Prop) [∀ q, DecidablePred (actL q)]
    (hitL : ι₁ → ℕ → α → β → Prop) [∀ q t s, DecidablePred (hitL q t s)]
    (pL reqL : ι₁ → ℝ) (hpL : ∀ q ∈ I_low, 0 ≤ pL q ∧ pL q ≤ 1)
    (hfracL : ∀ t < T, ∀ s, inv t s → ∀ q ∈ I_low, actL q t →
      pL q * ((avail t s).card : ℝ) ≤ (((avail t s).filter (hitL q t s)).card : ℝ))
    (I_up : Finset ι₂) (actU : ι₂ → ℕ → Prop) [∀ q, DecidablePred (actU q)]
    (hitU : ι₂ → ℕ → α → β → Prop) [∀ q t s, DecidablePred (hitU q t s)]
    (pU reqU : ι₂ → ℝ) (hpU : ∀ q ∈ I_up, 0 ≤ pU q)
    (hfracU : ∀ t < T, ∀ s, inv t s → ∀ q ∈ I_up, actU q t →
      (((avail t s).filter (hitU q t s)).card : ℝ) ≤ pU q * ((avail t s).card : ℝ))
    (hinit : (∑ q ∈ I_low, potLow (reqL q) (pL q) 0 ((Finset.range T).filter (actL q)).card) +
        (∑ q ∈ I_up, potUp (reqU q) (pU q) 0 ((Finset.range T).filter (actU q)).card) < 1) :
    ∃ (tr : ℕ → α) (ch : ℕ → β),
      tr 0 = s0 ∧
      (∀ t ≤ T, inv t (tr t)) ∧
      (∀ t < T, ch t ∈ avail t (tr t) ∧ tr (t + 1) = step t (tr t) (ch t)) ∧
      (∀ q ∈ I_low, reqL q ≤
        (((Finset.range T).filter (fun t => actL q t ∧ hitL q t (tr t) (ch t))).card : ℝ)) ∧
      (∀ q ∈ I_up,
        (((Finset.range T).filter (fun t => actU q t ∧ hitU q t (tr t) (ch t))).card : ℝ) ≤
          reqU q) := by
  classical
  have hprefix : ∀ k ≤ T,
      ∃ (tr : ℕ → α) (ch : ℕ → β),
        tr 0 = s0 ∧
        (∀ t ≤ k, inv t (tr t)) ∧
        (∀ t < k, ch t ∈ avail t (tr t) ∧ tr (t + 1) = step t (tr t) (ch t)) ∧
        (∑ q ∈ I_low, potLow (reqL q) (pL q)
            ((Finset.range k).filter (fun t => actL q t ∧ hitL q t (tr t) (ch t))).card
            ((Finset.Ico k T).filter (actL q)).card) +
        (∑ q ∈ I_up, potUp (reqU q) (pU q)
            ((Finset.range k).filter (fun t => actU q t ∧ hitU q t (tr t) (ch t))).card
            ((Finset.Ico k T).filter (actU q)).card) < 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => s0, fun _ => Classical.choice ⟨(havail_ne 0 (by omega) s0 hinv0).choose⟩,
        rfl, fun t ht => by cases Nat.eq_zero_of_le_zero ht; exact hinv0,
        fun t ht => absurd ht (Nat.not_lt_zero t), ?_⟩
      simpa [Nat.Ico_zero_eq_range] using hinit
    | succ k ih =>
      intro hkT
      obtain ⟨tr, ch, htr0, hinv, hch, hpot⟩ := ih (Nat.le_of_succ_le hkT)
      have hk_lt : k < T := hkT
      have hinvk : inv k (tr k) := hinv k le_rfl
      let A := avail k (tr k)
      have hAne : A.Nonempty := havail_ne k hk_lt (tr k) hinvk
      have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.2 hAne.card_pos
      let hL_cur : ι₁ → ℕ := fun q =>
        ((Finset.range k).filter (fun t => actL q t ∧ hitL q t (tr t) (ch t))).card
      let hU_cur : ι₂ → ℕ := fun q =>
        ((Finset.range k).filter (fun t => actU q t ∧ hitU q t (tr t) (ch t))).card
      let remL : ι₁ → ℕ := fun q => ((Finset.Ico (k + 1) T).filter (actL q)).card
      let remU : ι₂ → ℕ := fun q => ((Finset.Ico (k + 1) T).filter (actU q)).card
      have hIco_split : Finset.Ico k T = insert k (Finset.Ico (k + 1) T) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hk_not_Ico : k ∉ Finset.Ico (k + 1) T := by simp
      let nextPot : β → ℝ := fun a =>
        (∑ q ∈ I_low, potLow (reqL q) (pL q)
            (hL_cur q + if actL q k ∧ hitL q k (tr k) a then 1 else 0) (remL q)) +
        (∑ q ∈ I_up, potUp (reqU q) (pU q)
            (hU_cur q + if actU q k ∧ hitU q k (tr k) a then 1 else 0) (remU q))
      have hsum_le : (∑ a ∈ A, nextPot a) ≤
          (A.card : ℝ) *
            ((∑ q ∈ I_low, potLow (reqL q) (pL q) (hL_cur q) ((Finset.Ico k T).filter (actL q)).card) +
             (∑ q ∈ I_up, potUp (reqU q) (pU q) (hU_cur q) ((Finset.Ico k T).filter (actU q)).card)) := by
        simp only [nextPot, Finset.sum_add_distrib]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        refine add_le_add ?_ ?_
        · rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun q hq => ?_
          by_cases hact : actL q k
          · have hrem : ((Finset.Ico k T).filter (actL q)).card = remL q + 1 := by
              rw [hIco_split, Finset.filter_insert, if_pos hact,
                Finset.card_insert_of_not_mem (fun h => hk_not_Ico (Finset.mem_filter.1 h).1)]
            rw [hrem]
            have hite : ∀ a ∈ A,
                (if actL q k ∧ hitL q k (tr k) a then 1 else 0) =
                  if hitL q k (tr k) a then 1 else 0 := fun a _ => by simp [hact]
            simp_rw [Finset.sum_congr rfl fun a ha => congrArg (fun n => potLow (reqL q) (pL q) (hL_cur q + n) (remL q)) (hite a ha)]
            exact sum_potLow_step_le A (hitL q k (tr k)) (hpL q hq).2 (hL_cur q) (remL q)
              (hfracL k hk_lt (tr k) hinvk q hq hact)
          · have hrem : ((Finset.Ico k T).filter (actL q)).card = remL q := by
              rw [hIco_split, Finset.filter_insert, if_neg hact]
            rw [hrem]
            have hite : ∀ a ∈ A,
                potLow (reqL q) (pL q) (hL_cur q + if actL q k ∧ hitL q k (tr k) a then 1 else 0) (remL q) =
                potLow (reqL q) (pL q) (hL_cur q) (remL q) := fun a _ => by simp [hact]
            rw [Finset.sum_congr rfl hite, Finset.sum_const, nsmul_eq_mul]
        · rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun q hq => ?_
          by_cases hact : actU q k
          · have hrem : ((Finset.Ico k T).filter (actU q)).card = remU q + 1 := by
              rw [hIco_split, Finset.filter_insert, if_pos hact,
                Finset.card_insert_of_not_mem (fun h => hk_not_Ico (Finset.mem_filter.1 h).1)]
            rw [hrem]
            have hite : ∀ a ∈ A,
                (if actU q k ∧ hitU q k (tr k) a then 1 else 0) =
                  if hitU q k (tr k) a then 1 else 0 := fun a _ => by simp [hact]
            simp_rw [Finset.sum_congr rfl fun a ha => congrArg (fun n => potUp (reqU q) (pU q) (hU_cur q + n) (remU q)) (hite a ha)]
            exact sum_potUp_step_le A (hitU q k (tr k)) (hpU q hq) (hU_cur q) (remU q)
              (hfracU k hk_lt (tr k) hinvk q hq hact)
          · have hrem : ((Finset.Ico k T).filter (actU q)).card = remU q := by
              rw [hIco_split, Finset.filter_insert, if_neg hact]
            rw [hrem]
            have hite : ∀ a ∈ A,
                potUp (reqU q) (pU q) (hU_cur q + if actU q k ∧ hitU q k (tr k) a then 1 else 0) (remU q) =
                potUp (reqU q) (pU q) (hU_cur q) (remU q) := fun a _ => by simp [hact]
            rw [Finset.sum_congr rfl hite, Finset.sum_const, nsmul_eq_mul]
      have hexists : ∃ a ∈ A, nextPot a < 1 := by
        by_contra hall; push_neg at hall
        have hge : (A.card : ℝ) ≤ ∑ a ∈ A, nextPot a := by
          calc (A.card : ℝ) = ∑ _a ∈ A, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ ∑ a ∈ A, nextPot a := Finset.sum_le_sum hall
        have hlt : ∑ a ∈ A, nextPot a < (A.card : ℝ) := by
          have := mul_lt_mul_of_pos_left hpot hApos; linarith
        linarith
      obtain ⟨a0, ha0A, ha0_pot⟩ := hexists
      let ch' : ℕ → β := fun t => if t = k then a0 else ch t
      let tr' : ℕ → α := fun t => if t = k + 1 then step k (tr k) a0 else tr t
      have htr'_le : ∀ t ≤ k, tr' t = tr t := fun t ht => if_neg (by omega)
      have hch'_lt : ∀ t < k, ch' t = ch t := fun t ht => if_neg (by omega)
      refine ⟨tr', ch', by simp [tr', htr0], ?_, ?_, ?_⟩
      · intro t ht
        rcases eq_or_lt_of_le ht with rfl | hlt
        · simp only [tr', ↓reduceIte]; exact hstep_inv k hk_lt (tr k) hinvk a0 ha0A
        · rw [htr'_le t (Nat.lt_succ_iff.1 hlt)]; exact hinv t (Nat.lt_succ_iff.1 hlt)
      · intro t ht
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 ht) with rfl | hlt
        · rw [htr'_le t le_rfl]; simp only [ch', tr', ↓reduceIte]; exact ⟨ha0A, trivial⟩
        · rw [hch'_lt t hlt, htr'_le t (le_of_lt hlt), htr'_le (t + 1) hlt]
          exact hch t hlt
      · have hL_eq : ∀ q ∈ I_low,
            ((Finset.range (k + 1)).filter (fun t => actL q t ∧ hitL q t (tr' t) (ch' t))).card =
              hL_cur q + if actL q k ∧ hitL q k (tr k) a0 then 1 else 0 := by
          intro q _
          rw [Finset.range_succ, Finset.filter_insert]
          have hcong : (Finset.range k).filter (fun t => actL q t ∧ hitL q t (tr' t) (ch' t)) =
              (Finset.range k).filter (fun t => actL q t ∧ hitL q t (tr t) (ch t)) := by
            refine Finset.filter_congr fun t ht => ?_
            have hlt : t < k := Finset.mem_range.1 ht
            rw [htr'_le t (le_of_lt hlt), hch'_lt t hlt]
          rw [hcong, htr'_le k le_rfl]; simp only [ch', ↓reduceIte]
          by_cases h : actL q k ∧ hitL q k (tr k) a0
          · rw [if_pos h, if_pos h, Finset.card_insert_of_not_mem (by simp)]
          · rw [if_neg h, if_neg h, add_zero]
        have hU_eq : ∀ q ∈ I_up,
            ((Finset.range (k + 1)).filter (fun t => actU q t ∧ hitU q t (tr' t) (ch' t))).card =
              hU_cur q + if actU q k ∧ hitU q k (tr k) a0 then 1 else 0 := by
          intro q _
          rw [Finset.range_succ, Finset.filter_insert]
          have hcong : (Finset.range k).filter (fun t => actU q t ∧ hitU q t (tr' t) (ch' t)) =
              (Finset.range k).filter (fun t => actU q t ∧ hitU q t (tr t) (ch t)) := by
            refine Finset.filter_congr fun t ht => ?_
            have hlt : t < k := Finset.mem_range.1 ht
            rw [htr'_le t (le_of_lt hlt), hch'_lt t hlt]
          rw [hcong, htr'_le k le_rfl]; simp only [ch', ↓reduceIte]
          by_cases h : actU q k ∧ hitU q k (tr k) a0
          · rw [if_pos h, if_pos h, Finset.card_insert_of_not_mem (by simp)]
          · rw [if_neg h, if_neg h, add_zero]
        have hsumL : (∑ q ∈ I_low, potLow (reqL q) (pL q)
            ((Finset.range (k + 1)).filter (fun t => actL q t ∧ hitL q t (tr' t) (ch' t))).card
            (remL q)) =
            ∑ q ∈ I_low, potLow (reqL q) (pL q)
              (hL_cur q + if actL q k ∧ hitL q k (tr k) a0 then 1 else 0) (remL q) :=
          Finset.sum_congr rfl fun q hq => by rw [hL_eq q hq]
        have hsumU : (∑ q ∈ I_up, potUp (reqU q) (pU q)
            ((Finset.range (k + 1)).filter (fun t => actU q t ∧ hitU q t (tr' t) (ch' t))).card
            (remU q)) =
            ∑ q ∈ I_up, potUp (reqU q) (pU q)
              (hU_cur q + if actU q k ∧ hitU q k (tr k) a0 then 1 else 0) (remU q) :=
          Finset.sum_congr rfl fun q hq => by rw [hU_eq q hq]
        simpa only [remL, remU, hsumL, hsumU] using ha0_pot
  obtain ⟨tr, ch, htr0, hinv, hch, hpot⟩ := hprefix T le_rfl
  simp only [Finset.Ico_self, Finset.filter_empty, Finset.card_empty] at hpot
  refine ⟨tr, ch, htr0, hinv, hch, ?_, ?_⟩
  · intro q hq
    have hterm_lt : potLow (reqL q) (pL q)
        ((Finset.range T).filter (fun t => actL q t ∧ hitL q t (tr t) (ch t))).card 0 < 1 := by
      have h1 : potLow (reqL q) (pL q)
          ((Finset.range T).filter (fun t => actL q t ∧ hitL q t (tr t) (ch t))).card 0 ≤
          ∑ q' ∈ I_low, potLow (reqL q') (pL q')
            ((Finset.range T).filter (fun t => actL q' t ∧ hitL q' t (tr t) (ch t))).card 0 :=
        Finset.single_le_sum
          (f := fun q' => potLow (reqL q') (pL q')
            ((Finset.range T).filter (fun t => actL q' t ∧ hitL q' t (tr t) (ch t))).card 0)
          (fun q' hq' => potLow_nonneg (hpL q' hq').2 _ _) hq
      have h2 : 0 ≤ ∑ q' ∈ I_up, potUp (reqU q') (pU q')
          ((Finset.range T).filter (fun t => actU q' t ∧ hitU q' t (tr t) (ch t))).card 0 :=
        Finset.sum_nonneg fun q' hq' => potUp_nonneg (hpU q' hq') _ _
      linarith only [h1, h2, hpot]
    unfold potLow at hterm_lt
    simp only [pow_zero, mul_one] at hterm_lt
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hneg : Real.log 2 * (reqL q -
        (((Finset.range T).filter (fun t => actL q t ∧ hitL q t (tr t) (ch t))).card : ℝ)) < 0 := by
      by_contra hge; push_neg at hge
      have h1 := Real.one_le_exp hge; linarith only [h1, hterm_lt]
    have hsub : reqL q -
        (((Finset.range T).filter (fun t => actL q t ∧ hitL q t (tr t) (ch t))).card : ℝ) < 0 :=
      (mul_neg_iff.1 hneg).resolve_right (fun h => not_lt_of_ge h.1.le hlog2) |>.2
    linarith only [hsub]
  · intro q hq
    have hterm_lt : potUp (reqU q) (pU q)
        ((Finset.range T).filter (fun t => actU q t ∧ hitU q t (tr t) (ch t))).card 0 < 1 := by
      have h1 : potUp (reqU q) (pU q)
          ((Finset.range T).filter (fun t => actU q t ∧ hitU q t (tr t) (ch t))).card 0 ≤
          ∑ q' ∈ I_up, potUp (reqU q') (pU q')
            ((Finset.range T).filter (fun t => actU q' t ∧ hitU q' t (tr t) (ch t))).card 0 :=
        Finset.single_le_sum
          (f := fun q' => potUp (reqU q') (pU q')
            ((Finset.range T).filter (fun t => actU q' t ∧ hitU q' t (tr t) (ch t))).card 0)
          (fun q' hq' => potUp_nonneg (hpU q' hq') _ _) hq
      have h2 : 0 ≤ ∑ q' ∈ I_low, potLow (reqL q') (pL q')
          ((Finset.range T).filter (fun t => actL q' t ∧ hitL q' t (tr t) (ch t))).card 0 :=
        Finset.sum_nonneg fun q' hq' => potLow_nonneg (hpL q' hq').2 _ _
      linarith only [h1, h2, hpot]
    unfold potUp at hterm_lt
    simp only [pow_zero, mul_one] at hterm_lt
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hneg : Real.log 2 *
        ((((Finset.range T).filter (fun t => actU q t ∧ hitU q t (tr t) (ch t))).card : ℝ) -
          reqU q) < 0 := by
      by_contra hge; push_neg at hge
      have h1 := Real.one_le_exp hge; linarith only [h1, hterm_lt]
    have hsub : (((Finset.range T).filter (fun t => actU q t ∧ hitU q t (tr t) (ch t))).card : ℝ) -
        reqU q < 0 :=
      (mul_neg_iff.1 hneg).resolve_right (fun h => not_lt_of_ge h.1.le hlog2) |>.2
    linarith only [hsub]

end Pessimistic

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu
