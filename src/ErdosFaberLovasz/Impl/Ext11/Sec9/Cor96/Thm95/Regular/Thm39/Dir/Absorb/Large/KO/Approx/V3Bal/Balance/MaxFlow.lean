import Mathlib

/-!
# Integer Max-Flow Min-Cut (Supply–Demand Circulation) on Finite Digraphs

Proves a self-contained integral supply–demand theorem on a finite capacitated
digraph `(α, cap)`: given non-negative supplies `sup` and demands `dem` with
`∑ x, sup x = ∑ x, dem x`, if every cut `S : Finset α` satisfies
`∑ x ∈ S, sup x ≤ ∑ x ∈ S, dem x + ∑ x ∈ S, ∑ y ∈ Sᶜ, cap x y`,
then there exists an integer flow `f : α → α → ℕ` with `f x y ≤ cap x y` and
`(∑ y, f x y : ℤ) - (∑ y, f y x : ℤ) = (sup x : ℤ) - (dem x : ℤ)` for all `x`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Balance.MaxFlow

open scoped BigOperators

section FlowNetwork

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A partial feasible flow `(f, sU, tU)` with `0 ≤ f ≤ cap`, `sU ≤ sup`, `tU ≤ dem`,
and flow conservation `sU x + ∑ y, f y x = tU x + ∑ y, f x y` at every vertex `x`. -/
private structure PartialFlow (cap : α → α → ℕ) (sup dem : α → ℕ) where
  f : α → α → ℕ
  sU : α → ℕ
  tU : α → ℕ
  hcap : ∀ x y, f x y ≤ cap x y
  hsU : ∀ x, sU x ≤ sup x
  htU : ∀ x, tU x ≤ dem x
  hcons : ∀ x, sU x + ∑ y : α, f y x = tU x + ∑ y : α, f x y

private def zeroFlow (cap : α → α → ℕ) (sup dem : α → ℕ) : PartialFlow cap sup dem where
  f := fun _ _ => 0
  sU := fun _ => 0
  tU := fun _ => 0
  hcap := fun _ _ => Nat.zero_le _
  hsU := fun _ => Nat.zero_le _
  htU := fun _ => Nat.zero_le _
  hcons := fun _ => by simp

private def flowVal {cap : α → α → ℕ} {sup dem : α → ℕ} (P : PartialFlow cap sup dem) : ℕ :=
  ∑ x : α, P.sU x

omit [DecidableEq α] in
private lemma flowVal_le {cap : α → α → ℕ} {sup dem : α → ℕ} (P : PartialFlow cap sup dem) :
    flowVal P ≤ ∑ x : α, sup x :=
  Finset.sum_le_sum fun x _ => P.hsU x

omit [DecidableEq α] in
private lemma sum_tU_eq_flowVal {cap : α → α → ℕ} {sup dem : α → ℕ} (P : PartialFlow cap sup dem) :
    ∑ x : α, P.tU x = flowVal P := by
  have h1 : ∑ x : α, (P.sU x + ∑ y : α, P.f y x) = ∑ x : α, (P.tU x + ∑ y : α, P.f x y) :=
    Finset.sum_congr rfl fun x _ => P.hcons x
  simp only [Finset.sum_add_distrib] at h1
  have hcomm : ∑ x : α, ∑ y : α, P.f y x = ∑ x : α, ∑ y : α, P.f x y := Finset.sum_comm
  unfold flowVal
  omega

/-- Residual edge relation: `x → y` if `f x y < cap x y` (forward) or `0 < f y x` (backward). -/
private def hasResEdge {cap : α → α → ℕ} {sup dem : α → ℕ}
    (P : PartialFlow cap sup dem) (x y : α) : Prop :=
  P.f x y < cap x y ∨ 0 < P.f y x

private instance {cap : α → α → ℕ} {sup dem : α → ℕ} (P : PartialFlow cap sup dem)
    (x y : α) : Decidable (hasResEdge P x y) := by
  unfold hasResEdge; infer_instance

/-- BFS reachability layers from unsaturated supply vertices `A0 = {x | sU x < sup x}`. -/
private def resLayer {cap : α → α → ℕ} {sup dem : α → ℕ}
    (P : PartialFlow cap sup dem) : ℕ → Finset α
  | 0 => Finset.univ.filter (fun x => P.sU x < sup x)
  | k + 1 =>
    let prev := resLayer P k
    prev ∪ Finset.univ.filter (fun y => ∃ x ∈ prev, hasResEdge P x y)

private lemma resLayer_mono {cap : α → α → ℕ} {sup dem : α → ℕ}
    (P : PartialFlow cap sup dem) : Monotone (resLayer P) := by
  refine monotone_nat_of_le_succ fun k => ?_
  simp only [resLayer]
  exact Finset.subset_union_left

private lemma exists_fixed_resLayer {cap : α → α → ℕ} {sup dem : α → ℕ}
    (P : PartialFlow cap sup dem) :
    ∃ N : ℕ, resLayer P (N + 1) = resLayer P N := by
  by_contra h
  push_neg at h
  have hlt : ∀ k : ℕ, (resLayer P k).card < (resLayer P (k + 1)).card := fun k =>
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨resLayer_mono P (Nat.le_succ k), (h k).symm⟩)
  have hge : ∀ k : ℕ, k ≤ (resLayer P k).card := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hlt k))
  have hle : (resLayer P (Fintype.card α + 1)).card ≤ Fintype.card α := Finset.card_le_univ _
  have := hge (Fintype.card α + 1)
  omega

/-- Extract a simple residual path from `resLayer P 0` to any `y ∈ resLayer P k` of minimal depth. -/
private lemma exists_res_path {cap : α → α → ℕ} {sup dem : α → ℕ}
    (P : PartialFlow cap sup dem) :
    ∀ (k : ℕ) (y : α),
      y ∈ resLayer P k →
      (∀ j < k, y ∉ resLayer P j) →
      ∃ seq : Fin (k + 1) → α,
        seq 0 ∈ resLayer P 0 ∧
        seq (Fin.last k) = y ∧
        Function.Injective seq ∧
        (∀ j : Fin k, hasResEdge P (seq j.castSucc) (seq j.succ)) := by
  intro k
  induction k with
  | zero =>
    intro y hy _
    refine ⟨fun _ => y, hy, rfl, fun i j _ => Fin.ext (by omega), fun j => Fin.elim0 j⟩
  | succ k ih =>
    intro y hy hmin
    have hy_not_k : y ∉ resLayer P k := hmin k (Nat.lt_succ_self k)
    have hy_unfold : y ∈ resLayer P k ∨ ∃ x ∈ resLayer P k, hasResEdge P x y := by
      simpa only [resLayer, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] using hy
    rcases hy_unfold with hyk | ⟨x, hx, hedge⟩
    · exact (hy_not_k hyk).elim
    -- Find minimal depth m ≤ k where x appears
    have hex : ∃ m, x ∈ resLayer P m := ⟨k, hx⟩
    let m := Nat.find hex
    have hm_mem : x ∈ resLayer P m := Nat.find_spec hex
    have hm_le : m ≤ k := Nat.find_min' hex hx
    have hm_eq : m = k := by
      by_contra hne
      have hlt : m < k := lt_of_le_of_ne hm_le hne
      have hy_m1 : y ∈ resLayer P (m + 1) := by
        simp only [resLayer, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        right; exact ⟨x, hm_mem, hedge⟩
      exact hmin (m + 1) (Nat.succ_lt_succ hlt) hy_m1
    have hx_min : ∀ j < k, x ∉ resLayer P j := by
      intro j hj
      rw [← hm_eq] at hj
      exact Nat.find_min hex hj
    obtain ⟨prev, h0, hlast, hinj, hstep⟩ := ih x hx hx_min
    -- Every vertex of prev is in resLayer P k, while y ∉ resLayer P k
    have hprev_in : ∀ i : Fin (k + 1), prev i ∈ resLayer P k := by
      intro i
      -- Prove prev i ∈ resLayer P i.1 by induction? Even simpler: prove by induction on i!
      -- Wait: if prev 0 ∈ resLayer P 0 and each step is a residual edge, then prev i ∈ resLayer P i.1 ⊆ resLayer P k.
      have hstep_mem : ∀ n (hn : n < k + 1), prev ⟨n, hn⟩ ∈ resLayer P n := by
        intro n
        induction n with
        | zero => intro _; exact h0
        | succ n ihn =>
          intro hn
          have hprev_n : prev ⟨n, by omega⟩ ∈ resLayer P n := ihn (by omega)
          have he : hasResEdge P (prev ⟨n, by omega⟩) (prev ⟨n + 1, hn⟩) :=
            hstep ⟨n, by omega⟩
          simp only [resLayer, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          right; exact ⟨prev ⟨n, by omega⟩, hprev_n, he⟩
      exact resLayer_mono P (Nat.le_of_lt_succ i.2) (hstep_mem i.1 i.2)
    let seq : Fin (k + 2) → α := Fin.snoc prev y
    refine ⟨seq, ?_, ?_, ?_, ?_⟩
    · simpa [seq, Fin.snoc] using h0
    · simp [seq, Fin.snoc_last]
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun _ => rfl) (fun j' hij => ?_) j
        exfalso
        have : y = prev j' := by simpa [seq, Fin.snoc_last, Fin.snoc_castSucc] using hij
        exact hy_not_k (this ▸ hprev_in j')
      · refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
        · exfalso
          have : prev i' = y := by simpa [seq, Fin.snoc_last, Fin.snoc_castSucc] using hij
          exact hy_not_k (this ▸ hprev_in i')
        · have : prev i' = prev j' := by simpa [seq, Fin.snoc_castSucc] using hij
          exact congrArg Fin.castSucc (hinj this)
    · intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · change hasResEdge P (seq (Fin.last k).castSucc) (seq (Fin.last (k + 1)))
        simp only [seq, Fin.snoc_castSucc, Fin.snoc_last, hlast]
        exact hedge
      · change hasResEdge P (seq j'.castSucc.castSucc) (seq j'.succ.castSucc)
        simp only [seq, Fin.snoc_castSucc]
        exact hstep j'

/-- Augment a partial flow along a simple residual path `seq : Fin (k + 1) → α`
from an unsaturated supply vertex `seq 0` to an unsaturated demand vertex `seq (Fin.last k)`. -/
private lemma exists_augmented_flow {cap : α → α → ℕ} {sup dem : α → ℕ}
    (P : PartialFlow cap sup dem) {k : ℕ} (seq : Fin (k + 1) → α)
    (h0 : P.sU (seq 0) < sup (seq 0))
    (hlast : P.tU (seq (Fin.last k)) < dem (seq (Fin.last k)))
    (hinj : Function.Injective seq)
    (hstep : ∀ j : Fin k, hasResEdge P (seq j.castSucc) (seq j.succ)) :
    ∃ P' : PartialFlow cap sup dem, flowVal P' = flowVal P + 1 := by
  classical
  -- For each step j : Fin k, decide whether it is a forward step (P.f u v < cap u v)
  -- or a backward step (otherwise, 0 < P.f v u).
  let isFwd : Fin k → Bool := fun j =>
    decide (P.f (seq j.castSucc) (seq j.succ) < cap (seq j.castSucc) (seq j.succ))
  let fwdDelta : α → α → ℕ := fun u v =>
    ∑ j : Fin k, if isFwd j = true ∧ seq j.castSucc = u ∧ seq j.succ = v then 1 else 0
  let bwdDelta : α → α → ℕ := fun u v =>
    ∑ j : Fin k, if isFwd j = false ∧ seq j.succ = u ∧ seq j.castSucc = v then 1 else 0
  -- Because `seq` is injective, each directed pair `(u, v)` appears at most once in `fwdDelta`
  -- and at most once in `bwdDelta`, and never in both!
  have hfwd_le_one : ∀ u v, fwdDelta u v ≤ 1 := by
    intro u v
    unfold fwdDelta
    by_cases hex : ∃ j : Fin k, isFwd j = true ∧ seq j.castSucc = u ∧ seq j.succ = v
    · rcases hex with ⟨j0, hj0⟩
      have hsum : (∑ j : Fin k, if isFwd j = true ∧ seq j.castSucc = u ∧ seq j.succ = v then 1 else 0) =
          (if isFwd j0 = true ∧ seq j0.castSucc = u ∧ seq j0.succ = v then 1 else 0) := by
        refine Finset.sum_eq_single j0 (fun j _ hjne => ?_) (fun h => (h (Finset.mem_univ j0)).elim)
        rw [if_neg]
        rintro ⟨_, hu, _⟩
        exact hjne (Fin.castSucc_injective k (hinj (hu.trans hj0.2.1.symm)))
      rw [hsum, if_pos hj0]
    · push_neg at hex
      have : ∀ j : Fin k, ¬ (isFwd j = true ∧ seq j.castSucc = u ∧ seq j.succ = v) := by
        intro j ⟨h1, h2, h3⟩; exact hex j h1 h2 h3
      simp [this]
  have hbwd_le_one : ∀ u v, bwdDelta u v ≤ 1 := by
    intro u v
    unfold bwdDelta
    by_cases hex : ∃ j : Fin k, isFwd j = false ∧ seq j.succ = u ∧ seq j.castSucc = v
    · rcases hex with ⟨j0, hj0⟩
      have hsum : (∑ j : Fin k, if isFwd j = false ∧ seq j.succ = u ∧ seq j.castSucc = v then 1 else 0) =
          (if isFwd j0 = false ∧ seq j0.succ = u ∧ seq j0.castSucc = v then 1 else 0) := by
        refine Finset.sum_eq_single j0 (fun j _ hjne => ?_) (fun h => (h (Finset.mem_univ j0)).elim)
        rw [if_neg]
        rintro ⟨_, hu, _⟩
        exact hjne (Fin.succ_injective k (hinj (hu.trans hj0.2.1.symm)))
      rw [hsum, if_pos hj0]
    · push_neg at hex
      have : ∀ j : Fin k, ¬ (isFwd j = false ∧ seq j.succ = u ∧ seq j.castSucc = v) := by
        intro j ⟨h1, h2, h3⟩; exact hex j h1 h2 h3
      simp [this]
  have hfwd_cap : ∀ u v, P.f u v + fwdDelta u v ≤ cap u v := by
    intro u v
    by_cases h0f : fwdDelta u v = 0
    · rw [h0f, add_zero]; exact P.hcap u v
    · have hex : ∃ j : Fin k, isFwd j = true ∧ seq j.castSucc = u ∧ seq j.succ = v := by
        by_contra h
        push_neg at h
        apply h0f
        unfold fwdDelta
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg]
        rintro ⟨h1, h2, h3⟩; exact h j h1 h2 h3
      rcases hex with ⟨j, hjf, hju, hjv⟩
      have hlt : P.f u v < cap u v := by
        have := of_decide_eq_true hjf
        rwa [hju, hjv] at this
      have h1 := hfwd_le_one u v
      omega
  have hbwd_le_f : ∀ u v, bwdDelta u v ≤ P.f u v := by
    intro u v
    by_cases h0b : bwdDelta u v = 0
    · rw [h0b]; exact Nat.zero_le _
    · have hex : ∃ j : Fin k, isFwd j = false ∧ seq j.succ = u ∧ seq j.castSucc = v := by
        by_contra h
        push_neg at h
        apply h0b
        unfold bwdDelta
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg]
        rintro ⟨h1, h2, h3⟩; exact h j h1 h2 h3
      rcases hex with ⟨j, hjf, hju, hjv⟩
      have hnf : ¬ P.f (seq j.castSucc) (seq j.succ) < cap (seq j.castSucc) (seq j.succ) :=
        of_decide_eq_false hjf
      have hpos : 0 < P.f u v := by
        rcases hstep j with h | h
        · exact (hnf h).elim
        · rwa [hju, hjv] at h
      have h1 := hbwd_le_one u v
      omega
  -- New flow: f' u v = P.f u v + fwdDelta u v - bwdDelta u v
  let f' : α → α → ℕ := fun u v => P.f u v + fwdDelta u v - bwdDelta u v
  let sU' : α → ℕ := fun x => P.sU x + if x = seq 0 then 1 else 0
  let tU' : α → ℕ := fun x => P.tU x + if x = seq (Fin.last k) then 1 else 0
  have hf'_eq : ∀ u v, f' u v + bwdDelta u v = P.f u v + fwdDelta u v := by
    intro u v
    have hle := hbwd_le_f u v
    dsimp only [f']
    omega
  -- Out/in sums of fwdDelta and bwdDelta at any vertex x
  have hnet : ∀ x : α,
      (∑ y : α, fwdDelta x y) + (∑ y : α, bwdDelta y x) + (if x = seq (Fin.last k) then 1 else 0) =
      (∑ y : α, fwdDelta y x) + (∑ y : α, bwdDelta x y) + (if x = seq 0 then 1 else 0) := by
    intro x
    have h1 : ∑ y : α, fwdDelta x y =
        ∑ j : Fin k, if isFwd j = true ∧ seq j.castSucc = x then 1 else 0 := by
      unfold fwdDelta
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hc : isFwd j = true ∧ seq j.castSucc = x
      · simp [hc]
      · rw [if_neg hc]
        refine Finset.sum_eq_zero fun y _ => if_neg fun h => hc ⟨h.1, h.2.1⟩
    have h2 : ∑ y : α, bwdDelta y x =
        ∑ j : Fin k, if isFwd j = false ∧ seq j.castSucc = x then 1 else 0 := by
      unfold bwdDelta
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hc : isFwd j = false ∧ seq j.castSucc = x
      · simp [hc]
      · rw [if_neg hc]
        refine Finset.sum_eq_zero fun y _ => if_neg fun h => hc ⟨h.1, h.2.2⟩
    have h3 : ∑ y : α, fwdDelta y x =
        ∑ j : Fin k, if isFwd j = true ∧ seq j.succ = x then 1 else 0 := by
      unfold fwdDelta
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hc : isFwd j = true ∧ seq j.succ = x
      · simp [hc]
      · rw [if_neg hc]
        refine Finset.sum_eq_zero fun y _ => if_neg fun h => hc ⟨h.1, h.2.2⟩
    have h4 : ∑ y : α, bwdDelta x y =
        ∑ j : Fin k, if isFwd j = false ∧ seq j.succ = x then 1 else 0 := by
      unfold bwdDelta
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hc : isFwd j = false ∧ seq j.succ = x
      · simp [hc]
      · rw [if_neg hc]
        refine Finset.sum_eq_zero fun y _ => if_neg fun h => hc ⟨h.1, h.2.1⟩
    rw [h1, h2, h3, h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hL : (∑ j : Fin k, ((if isFwd j = true ∧ seq j.castSucc = x then 1 else 0) +
        (if isFwd j = false ∧ seq j.castSucc = x then 1 else 0))) =
        ∑ j : Fin k, if seq j.castSucc = x then 1 else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      cases isFwd j <;> simp
    have hR : (∑ j : Fin k, ((if isFwd j = true ∧ seq j.succ = x then 1 else 0) +
        (if isFwd j = false ∧ seq j.succ = x then 1 else 0))) =
        ∑ j : Fin k, if seq j.succ = x then 1 else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      cases isFwd j <;> simp
    rw [hL, hR]
    -- Both sides equal ∑ i : Fin (k + 1), if seq i = x then 1 else 0!
    have hL2 : (∑ j : Fin k, if seq j.castSucc = x then 1 else 0) +
        (if x = seq (Fin.last k) then 1 else 0) =
        ∑ i : Fin (k + 1), if seq i = x then 1 else 0 := by
      rw [Fin.sum_univ_castSucc]
      congr 1; by_cases h : seq (Fin.last k) = x <;> simp [h, Ne.symm]
    have hR2 : (∑ j : Fin k, if seq j.succ = x then 1 else 0) +
        (if x = seq 0 then 1 else 0) =
        ∑ i : Fin (k + 1), if seq i = x then 1 else 0 := by
      rw [Fin.sum_univ_succ, add_comm]
      congr 1; by_cases h : seq 0 = x <;> simp [h, Ne.symm]
    rw [hL2, hR2]
  refine ⟨⟨f', sU', tU', ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u v
    have hle := hfwd_cap u v
    dsimp only [f']
    omega
  · intro x
    dsimp only [sU']
    split_ifs with hx
    · subst hx; omega
    · simp [P.hsU x]
  · intro x
    dsimp only [tU']
    split_ifs with hx
    · subst hx; omega
    · simp [P.htU x]
  · intro x
    have hcons := P.hcons x
    have hsum_in : ∑ y : α, f' y x + ∑ y : α, bwdDelta y x =
        ∑ y : α, P.f y x + ∑ y : α, fwdDelta y x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => hf'_eq y x
    have hsum_out : ∑ y : α, f' x y + ∑ y : α, bwdDelta x y =
        ∑ y : α, P.f x y + ∑ y : α, fwdDelta x y := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => hf'_eq x y
    have hnx := hnet x
    dsimp only [sU', tU']
    omega
  · unfold flowVal
    dsimp only [sU']
    rw [Finset.sum_add_distrib]
    simp

/-- **Integral Supply–Demand Theorem (Max-Flow Min-Cut)** on a finite capacitated digraph. -/
theorem exists_integral_flow (cap : α → α → ℕ) (sup dem : α → ℕ)
    (hbal : ∑ x : α, sup x = ∑ x : α, dem x)
    (hcut : ∀ S : Finset α,
      ∑ x ∈ S, sup x ≤ ∑ x ∈ S, dem x + ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, cap x y) :
    ∃ f : α → α → ℕ,
      (∀ x y, f x y ≤ cap x y) ∧
      (∀ x, (∑ y : α, f x y : ℤ) - (∑ y : α, f y x : ℤ) = (sup x : ℤ) - (dem x : ℤ)) := by
  classical
  -- Pick a partial flow maximizing `flowVal P`
  let vals : Finset ℕ := (Finset.range (∑ x : α, sup x + 1)).filter
    (fun v => ∃ P : PartialFlow cap sup dem, flowVal P = v)
  have hvals_ne : vals.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩⟩
    exact ⟨zeroFlow cap sup dem, by simp [flowVal, zeroFlow]⟩
  let vmax := vals.max' hvals_ne
  have hvmax_mem : vmax ∈ vals := Finset.max'_mem vals hvals_ne
  obtain ⟨P, hPval⟩ := (Finset.mem_filter.mp hvmax_mem).2
  -- Show no augmenting path reaches an unsaturated demand vertex
  obtain ⟨N, hNfix⟩ := exists_fixed_resLayer P
  let S : Finset α := resLayer P N
  have hno_sink : ∀ y ∈ S, P.tU y = dem y := by
    intro y hy
    by_contra hne
    have hlt : P.tU y < dem y := lt_of_le_of_ne (P.htU y) hne
    have hex : ∃ m, y ∈ resLayer P m := ⟨N, hy⟩
    let m := Nat.find hex
    have hm_mem : y ∈ resLayer P m := Nat.find_spec hex
    have hm_min : ∀ j < m, y ∉ resLayer P j := fun j hj => Nat.find_min hex hj
    obtain ⟨seq, h0, hlast, hinj, hstep⟩ := exists_res_path P m y hm_mem hm_min
    have h0_lt : P.sU (seq 0) < sup (seq 0) :=
      (Finset.mem_filter.mp h0).2
    rw [← hlast] at hlt
    obtain ⟨P', hP'val⟩ := exists_augmented_flow P seq h0_lt hlt hinj hstep
    have hP'_le : flowVal P' ≤ ∑ x : α, sup x := flowVal_le P'
    have hmem' : flowVal P' ∈ vals := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hP'_le), ⟨P', rfl⟩⟩
    have hle_max : flowVal P' ≤ vmax := Finset.le_max' vals _ hmem'
    omega
  -- No residual edge crosses from S to Sᶜ
  have hno_cross : ∀ x ∈ S, ∀ y ∈ Finset.univ \ S,
      P.f x y = cap x y ∧ P.f y x = 0 := by
    intro x hx y hy
    have hy_not : y ∉ S := (Finset.mem_sdiff.mp hy).2
    have hno_res : ¬ hasResEdge P x y := by
      intro hres
      have hy_succ : y ∈ resLayer P (N + 1) := by
        simp only [resLayer, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        right; exact ⟨x, hx, hres⟩
      rw [hNfix] at hy_succ
      exact hy_not hy_succ
    unfold hasResEdge at hno_res
    push_neg at hno_res
    exact ⟨le_antisymm (P.hcap x y) hno_res.1, Nat.eq_zero_of_le_zero hno_res.2⟩
  -- Sum flow conservation over x ∈ S
  have hS_cons : ∑ x ∈ S, P.sU x + ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, P.f y x =
      ∑ x ∈ S, P.tU x + ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, P.f x y := by
    have h0 : ∑ x ∈ S, (P.sU x + ∑ y : α, P.f y x) =
        ∑ x ∈ S, (P.tU x + ∑ y : α, P.f x y) :=
      Finset.sum_congr rfl fun x _ => P.hcons x
    simp only [Finset.sum_add_distrib] at h0
    have hsplit_in : ∀ x ∈ S, ∑ y : α, P.f y x =
        ∑ y ∈ S, P.f y x + ∑ y ∈ Finset.univ \ S, P.f y x := by
      intro x _
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    have hsplit_out : ∀ x ∈ S, ∑ y : α, P.f x y =
        ∑ y ∈ S, P.f x y + ∑ y ∈ Finset.univ \ S, P.f x y := by
      intro x _
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    rw [Finset.sum_congr rfl hsplit_in, Finset.sum_congr rfl hsplit_out,
        Finset.sum_add_distrib, Finset.sum_add_distrib] at h0
    have hcomm : ∑ x ∈ S, ∑ y ∈ S, P.f y x = ∑ x ∈ S, ∑ y ∈ S, P.f x y := Finset.sum_comm
    omega
  have hzero_in : ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, P.f y x = 0 := by
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => (hno_cross x hx y hy).2
  have hcap_out : ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, P.f x y =
      ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, cap x y := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => (hno_cross x hx y hy).1
  have htU_S : ∑ x ∈ S, P.tU x = ∑ x ∈ S, dem x :=
    Finset.sum_congr rfl fun x hx => hno_sink x hx
  rw [hzero_in, add_zero, hcap_out, htU_S] at hS_cons
  -- Hence ∑_{x ∈ S} sU x ≥ ∑_{x ∈ S} sup x, so sU x = sup x on S (and also on Sᶜ by resLayer 0 ⊆ S)
  have hsU_S_ge : ∑ x ∈ S, sup x ≤ ∑ x ∈ S, P.sU x := hS_cons ▸ hcut S
  have hsU_all : ∀ x : α, P.sU x = sup x := by
    intro x
    by_cases hx : x ∈ S
    · by_contra hne
      have hlt : P.sU x < sup x := lt_of_le_of_ne (P.hsU x) hne
      have hsum_lt : ∑ y ∈ S, P.sU y < ∑ y ∈ S, sup y :=
        Finset.sum_lt_sum (fun y _ => P.hsU y) ⟨x, hx, hlt⟩
      omega
    · by_contra hne
      have hlt : P.sU x < sup x := lt_of_le_of_ne (P.hsU x) hne
      have hx0 : x ∈ resLayer P 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩
      exact hx (resLayer_mono P (Nat.zero_le N) hx0)
  have htU_all : ∀ x : α, P.tU x = dem x := by
    have hsum_tU : ∑ x : α, P.tU x = ∑ x : α, dem x := by
      rw [sum_tU_eq_flowVal, flowVal, Finset.sum_congr rfl fun x _ => hsU_all x, hbal]
    intro x
    by_contra hne
    have hlt : P.tU x < dem x := lt_of_le_of_ne (P.htU x) hne
    have hsum_lt : ∑ y : α, P.tU y < ∑ y : α, dem y :=
      Finset.sum_lt_sum (fun y _ => P.htU y) ⟨x, Finset.mem_univ x, hlt⟩
    omega
  refine ⟨P.f, P.hcap, fun x => ?_⟩
  have hc := P.hcons x
  rw [hsU_all x, htU_all x] at hc
  have hcZ : (sup x : ℤ) + ((∑ y : α, P.f y x : ℕ) : ℤ) =
      (dem x : ℤ) + ((∑ y : α, P.f x y : ℕ) : ℤ) := by exact_mod_cast hc
  push_cast at hcZ
  omega

end FlowNetwork

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Balance.MaxFlow
