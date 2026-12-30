import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbChordAux

/-!
# Eulerian tour construction on a balanced directed multigraph containing a Hamilton cycle

Given a balanced edge-multiplicity function `mult : Fin L → Fin L → ℕ` that assigns at least
one copy to every arc `(a, cycSucc hL a)` of the Hamilton cycle, we construct a closed Eulerian
trace `trace : Fin N → Fin L` realizing `mult` by starting from the Hamilton cycle and
iteratively splicing in simple directed cycles extracted from the balanced residual.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Walk

open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux

/-- The cyclic list of consecutive directed pairs of a nonempty list. -/
def cyclicPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | a :: t => (a :: t).zip (t ++ [a])

/-- Multiplicity of `x` in `l`, defined via `Multiset.count` to avoid `BEq` instance diamonds. -/
def mcount {α : Type*} [DecidableEq α] (l : List α) (x : α) : ℕ :=
  (l : Multiset α).count x

lemma mcount_nil {α : Type*} [DecidableEq α] (x : α) :
    mcount ([] : List α) x = 0 := by
  simp [mcount]

lemma mcount_cons {α : Type*} [DecidableEq α] (a : α) (t : List α) (x : α) :
    mcount (a :: t) x = (if a = x then 1 else 0) + mcount t x := by
  simp only [mcount, Multiset.coe_count]
  rw [List.count_cons, add_comm]
  congr 1
  by_cases h : a = x
  · subst h; simp
  · simp [h, beq_false_of_ne h]

lemma mcount_append {α : Type*} [DecidableEq α] (l1 l2 : List α) (x : α) :
    mcount (l1 ++ l2) x = mcount l1 x + mcount l2 x := by
  simp [mcount]

lemma mcount_eq_of_perm {α : Type*} [DecidableEq α] {l1 l2 : List α} (h : l1.Perm l2) (x : α) :
    mcount l1 x = mcount l2 x := by
  simp only [mcount]
  rw [Multiset.coe_eq_coe.mpr h]

lemma mcount_le_one_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) (x : α) :
    mcount l x ≤ 1 := by
  have hnd : (l : Multiset α).Nodup := hl
  exact Multiset.nodup_iff_count_le_one.mp hnd x

lemma mcount_eq_zero_of_not_mem {α : Type*} [DecidableEq α] {l : List α} {x : α} (hx : x ∉ l) :
    mcount l x = 0 := by
  simp only [mcount]
  exact Multiset.count_eq_zero_of_not_mem hx

lemma cyclicPairs_length {α : Type*} (w : List α) :
    (cyclicPairs w).length = w.length := by
  cases w with
  | nil => rfl
  | cons a t => simp [cyclicPairs]

lemma cyclicPairs_map_fst {α : Type*} (w : List α) :
    (cyclicPairs w).map Prod.fst = w := by
  cases w with
  | nil => rfl
  | cons a t =>
    simp only [cyclicPairs]
    apply List.map_fst_zip
    simp

lemma cyclicPairs_map_snd_perm {α : Type*} (w : List α) :
    ((cyclicPairs w).map Prod.snd).Perm w := by
  cases w with
  | nil => simp [cyclicPairs]
  | cons a t =>
    have hmap : ((a :: t).zip (t ++ [a])).map Prod.snd = t ++ [a] := by
      apply List.map_snd_zip
      simp
    simp only [cyclicPairs, hmap]
    exact List.perm_append_singleton a t

lemma cyclicPairs_nodup {α : Type*} {w : List α} (hw : w.Nodup) :
    (cyclicPairs w).Nodup := by
  have h : ((cyclicPairs w).map Prod.fst).Nodup := by
    rw [cyclicPairs_map_fst]
    exact hw
  exact List.Nodup.of_map Prod.fst h

lemma cyclicPairs_rotate_perm {α : Type*} (p q : List α) (x : α) :
    (cyclicPairs (p ++ x :: q)).Perm (cyclicPairs (x :: (q ++ p))) := by
  cases p with
  | nil => simp [cyclicPairs]
  | cons a p' =>
    have h1 : cyclicPairs ((a :: p') ++ x :: q) =
        (a :: p').zip (p' ++ [x]) ++ (x :: q).zip (q ++ [a]) := by
      simp only [List.cons_append, cyclicPairs]
      have hlen : (a :: p').length = (p' ++ [x]).length := by simp
      have hEq1 : a :: (p' ++ x :: q) = (a :: p') ++ (x :: q) := by simp
      have hEq2 : (p' ++ x :: q) ++ [a] = (p' ++ [x]) ++ (q ++ [a]) := by simp [List.append_assoc]
      rw [hEq1, hEq2, List.zip_append hlen]
    have h2 : cyclicPairs (x :: (q ++ a :: p')) =
        (x :: q).zip (q ++ [a]) ++ (a :: p').zip (p' ++ [x]) := by
      simp only [cyclicPairs]
      have hlen : (x :: q).length = (q ++ [a]).length := by simp
      have hEq1 : x :: (q ++ a :: p') = (x :: q) ++ (a :: p') := by simp
      have hEq2 : (q ++ a :: p') ++ [x] = (q ++ [a]) ++ (p' ++ [x]) := by simp [List.append_assoc]
      rw [hEq1, hEq2, List.zip_append hlen]
    rw [h1, h2]
    exact List.perm_append_comm

lemma cyclicPairs_splice {α : Type*} (x : α) (s r : List α) :
    cyclicPairs ((x :: s) ++ (x :: r)) =
      cyclicPairs (x :: s) ++ cyclicPairs (x :: r) := by
  simp only [List.cons_append, cyclicPairs]
  have hlen : (x :: s).length = (s ++ [x]).length := by simp
  have hEq1 : x :: (s ++ x :: r) = (x :: s) ++ (x :: r) := by simp
  have hEq2 : (s ++ x :: r) ++ [x] = (s ++ [x]) ++ (r ++ [x]) := by simp [List.append_assoc]
  rw [hEq1, hEq2, List.zip_append hlen]

lemma mcount_map_fst_eq_sum {L : ℕ} (l : List (Fin L × Fin L)) (a : Fin L) :
    mcount (l.map Prod.fst) a = ∑ b : Fin L, mcount l (a, b) := by
  induction l with
  | nil => simp [mcount_nil]
  | cons p t ih =>
    rcases p with ⟨x, y⟩
    simp only [List.map_cons, mcount_cons, ih, Finset.sum_add_distrib]
    congr 1
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      have : ∀ b : Fin L, (if (x, y) = (x, b) then 1 else 0) = if b = y then 1 else 0 := by
        intro b
        by_cases h : b = y
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [this]
      simp
    · simp only [hxa, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro b _
      have hne : (x, y) ≠ (a, b) := fun h => hxa (congrArg Prod.fst h)
      simp [hne]

lemma mcount_map_snd_eq_sum {L : ℕ} (l : List (Fin L × Fin L)) (b : Fin L) :
    mcount (l.map Prod.snd) b = ∑ a : Fin L, mcount l (a, b) := by
  induction l with
  | nil => simp [mcount_nil]
  | cons p t ih =>
    rcases p with ⟨x, y⟩
    simp only [List.map_cons, mcount_cons, ih, Finset.sum_add_distrib]
    congr 1
    by_cases hyb : y = b
    · subst hyb
      simp only [↓reduceIte]
      have : ∀ a : Fin L, (if (x, y) = (a, y) then 1 else 0) = if a = x then 1 else 0 := by
        intro a
        by_cases h : a = x
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [this]
      simp
    · simp only [hyb, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro a _
      have hne : (x, y) ≠ (a, b) := fun h => hyb (congrArg Prod.snd h)
      simp [hne]

lemma cyclicPairs_balanced {L : ℕ} (w : List (Fin L)) (a : Fin L) :
    ∑ b : Fin L, mcount (cyclicPairs w) (a, b) =
      ∑ b : Fin L, mcount (cyclicPairs w) (b, a) := by
  rw [← mcount_map_fst_eq_sum, ← mcount_map_snd_eq_sum, cyclicPairs_map_fst]
  exact (mcount_eq_of_perm (cyclicPairs_map_snd_perm w) a).symm

lemma cyclicPairs_sum_count {L : ℕ} (w : List (Fin L)) :
    ∑ a : Fin L, ∑ b : Fin L, mcount (cyclicPairs w) (a, b) = w.length := by
  have h1 : ∀ a : Fin L, ∑ b : Fin L, mcount (cyclicPairs w) (a, b) = mcount w a := by
    intro a
    rw [← mcount_map_fst_eq_sum, cyclicPairs_map_fst]
  simp_rw [h1]
  have hsum : ∀ l : List (Fin L), ∑ a : Fin L, mcount l a = l.length := by
    intro l
    induction l with
    | nil => simp [mcount_nil]
    | cons x t ih =>
      simp only [mcount_cons, List.length_cons, Finset.sum_add_distrib, ih, add_comm]
      congr 1
      have : ∀ a : Fin L, (if x = a then 1 else 0) = if a = x then 1 else 0 := by
        intro a
        by_cases h : a = x
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [this]
      simp
  exact hsum w

/-- Extract a nonempty simple directed cycle from any nonzero balanced multiplicity `rem`. -/
lemma extract_simple_cycle {L : ℕ} (rem : Fin L → Fin L → ℕ)
    (hbal : ∀ a : Fin L, ∑ b : Fin L, rem a b = ∑ b : Fin L, rem b a)
    (hpos : ∃ a b : Fin L, 0 < rem a b) :
    ∃ c : List (Fin L), c ≠ [] ∧ c.Nodup ∧
      ∀ e ∈ cyclicPairs c, 0 < rem e.1 e.2 := by
  classical
  rcases hpos with ⟨a0, b0, hab0⟩
  let step : Fin L → Fin L := fun u =>
    if h : ∃ b : Fin L, 0 < rem u b then Classical.choose h else u
  have hstep : ∀ u : Fin L, (∃ b : Fin L, 0 < rem u b) → 0 < rem u (step u) := by
    intro u hu
    simp only [step, hu, ↓reduceDIte]
    exact Classical.choose_spec hu
  let f : ℕ → Fin L := fun n => Nat.rec a0 (fun _ acc => step acc) n
  have hf_has_out : ∀ n : ℕ, ∃ b : Fin L, 0 < rem (f n) b := by
    intro n
    induction n with
    | zero => exact ⟨b0, hab0⟩
    | succ n ih =>
      have hedge : 0 < rem (f n) (f (n + 1)) := hstep (f n) ih
      have hle_sum : rem (f n) (f (n + 1)) ≤ ∑ a : Fin L, rem a (f (n + 1)) :=
        Finset.single_le_sum (f := fun a => rem a (f (n + 1)))
          (fun a _ => Nat.zero_le _) (Finset.mem_univ (f n))
      have hin : 0 < ∑ a : Fin L, rem a (f (n + 1)) := lt_of_lt_of_le hedge hle_sum
      rw [← hbal (f (n + 1))] at hin
      by_contra hnone
      push_neg at hnone
      have hzero : ∑ b : Fin L, rem (f (n + 1)) b = 0 :=
        Finset.sum_eq_zero (fun b _ => Nat.eq_zero_of_le_zero (hnone b))
      omega
  have hf_edge : ∀ n : ℕ, 0 < rem (f n) (f (n + 1)) := fun n => hstep (f n) (hf_has_out n)
  have hex_rep : ∃ d : ℕ, 0 < d ∧ ∃ i : ℕ, f i = f (i + d) := by
    have hcard : Fintype.card (Fin L) < Fintype.card (Fin (L + 1)) := by simp
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (L + 1) => f k.1) hcard with
      ⟨u, v, hne, heq⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine ⟨v.1 - u.1, by omega, u.1, ?_⟩
      have : u.1 + (v.1 - u.1) = v.1 := by omega
      rw [this]
      exact heq
    · refine ⟨u.1 - v.1, by omega, v.1, ?_⟩
      have : v.1 + (u.1 - v.1) = u.1 := by omega
      rw [this]
      exact heq.symm
  letI : DecidablePred (fun n : ℕ => 0 < n ∧ ∃ i : ℕ, f i = f (i + n)) := Classical.decPred _
  let d := Nat.find (p := fun n : ℕ => 0 < n ∧ ∃ i : ℕ, f i = f (i + n)) hex_rep
  have hd_spec : 0 < d ∧ ∃ i : ℕ, f i = f (i + d) := Nat.find_spec hex_rep
  have hd_pos : 0 < d := hd_spec.1
  rcases hd_spec.2 with ⟨i, hi⟩
  let cyc : List (Fin L) := (List.range d).map (fun k => f (i + k))
  have hc_len : cyc.length = d := by simp [cyc]
  have hc_ne : cyc ≠ [] := by
    intro h
    rw [h] at hc_len
    simp at hc_len
    omega
  have hc_nodup : cyc.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro k1 k2 heq
    have hk1' : k1.1 < d := by simpa [hc_len] using k1.2
    have hk2' : k2.1 < d := by simpa [hc_len] using k2.2
    have hfeq : f (i + k1.1) = f (i + k2.1) := by
      simpa [cyc] using heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hmin := Nat.find_min hex_rep (m := k2.1 - k1.1) (by omega)
      apply hmin
      refine ⟨by omega, i + k1.1, ?_⟩
      have : i + k1.1 + (k2.1 - k1.1) = i + k2.1 := by omega
      rw [this]
      exact hfeq
    · have hmin := Nat.find_min hex_rep (m := k1.1 - k2.1) (by omega)
      apply hmin
      refine ⟨by omega, i + k2.1, ?_⟩
      have : i + k2.1 + (k1.1 - k2.1) = i + k1.1 := by omega
      rw [this]
      exact hfeq.symm
  have hc_edges : ∀ e ∈ cyclicPairs cyc, 0 < rem e.1 e.2 := by
    intro e he
    rw [List.mem_iff_getElem] at he
    rcases he with ⟨k, hk, hkeq⟩
    have hkd : k < d := by
      rw [cyclicPairs_length, hc_len] at hk
      exact hk
    cases hc_eq : cyc with
    | nil => exact (hc_ne hc_eq).elim
    | cons a t =>
      have hlen_at : (a :: t).length = d := by rw [← hc_eq, hc_len]
      have hzip : cyclicPairs cyc = (a :: t).zip (t ++ [a]) := by rw [hc_eq, cyclicPairs]
      have hk1 : k < (a :: t).length := by omega
      have hk2 : k < (t ++ [a]).length := by simp at hlen_at ⊢; omega
      have he_val : e = ((a :: t)[k], (t ++ [a])[k]) := by
        rw [← hkeq]
        simp [hzip]
      have hf1 : (a :: t)[k] = f (i + k) := by
        have hck : k < cyc.length := by omega
        have hget : cyc[k] = f (i + k) := by simp [cyc]
        simpa [hc_eq] using hget
      have hf2 : (t ++ [a])[k] = f (i + k + 1) := by
        by_cases hlast : k + 1 < d
        · have hkt : k < t.length := by simp at hlen_at; omega
          rw [List.getElem_append_left hkt]
          have hkat : k + 1 < (a :: t).length := by omega
          have hget : (a :: t)[k + 1] = t[k] := rfl
          rw [← hget]
          have hck1 : k + 1 < cyc.length := by omega
          have hcget : cyc[k + 1] = f (i + (k + 1)) := by simp [cyc]
          simpa [hc_eq, Nat.add_assoc] using hcget
        · have hkeq_t : k = t.length := by simp at hlen_at; omega
          have hkd_eq : k + 1 = d := by omega
          rw [List.getElem_append_right (by omega)]
          simp only [hkeq_t, Nat.sub_self, List.getElem_singleton]
          have hc0 : 0 < cyc.length := by omega
          have hget0 : cyc[0] = f (i + 0) := by simp [cyc]
          have ha : a = f i := by simpa [hc_eq] using hget0
          have hgoal : i + d = i + t.length + 1 := by omega
          rw [ha, hi, hgoal]
      rw [he_val, hf1, hf2]
      exact hf_edge (i + k)
  exact ⟨cyc, hc_ne, hc_nodup, hc_edges⟩

/-- Build a closed walk covering `base` plus any balanced residual `rem`,
provided `base` already visits every vertex of `Fin L`. -/
lemma extend_tour_by_balanced {L : ℕ} :
    ∀ (Erem : ℕ) (w : List (Fin L)) (rem : Fin L → Fin L → ℕ),
      w ≠ [] →
      (∀ x : Fin L, x ∈ w) →
      (∀ a : Fin L, ∑ b : Fin L, rem a b = ∑ b : Fin L, rem b a) →
      (∑ a : Fin L, ∑ b : Fin L, rem a b) = Erem →
      ∃ w' : List (Fin L), w' ≠ [] ∧
        ∀ a b : Fin L,
          mcount (cyclicPairs w') (a, b) = mcount (cyclicPairs w) (a, b) + rem a b := by
  intro Erem
  induction Erem using Nat.strong_induction_on with
  | h Erem ih =>
    intro w rem hw hcov hbal hsum
    by_cases hzero : ∀ a b : Fin L, rem a b = 0
    · refine ⟨w, hw, fun a b => by simp [hzero a b]⟩
    · push_neg at hzero
      rcases hzero with ⟨a0, b0, hne0⟩
      have hpos : ∃ a b : Fin L, 0 < rem a b := ⟨a0, b0, Nat.pos_of_ne_zero hne0⟩
      rcases extract_simple_cycle rem hbal hpos with ⟨c, hc_ne, hc_nodup, hc_edges⟩
      cases hc_eq : c with
      | nil => exact (hc_ne hc_eq).elim
      | cons x r =>
        have hx_mem : x ∈ w := hcov x
        rcases List.mem_iff_append.mp hx_mem with ⟨p, q, hw_eq⟩
        let w_rot : List (Fin L) := x :: (q ++ p)
        have hrot_perm : (cyclicPairs w).Perm (cyclicPairs w_rot) := by
          rw [hw_eq]
          exact cyclicPairs_rotate_perm p q x
        let w1 : List (Fin L) := w_rot ++ (x :: r)
        have hw1_ne : w1 ≠ [] := by simp [w1, w_rot]
        have hw1_cov : ∀ y : Fin L, y ∈ w1 := by
          intro y
          have hy : y ∈ w := hcov y
          rw [hw_eq] at hy
          simp only [w1, w_rot, List.mem_append, List.mem_cons] at hy ⊢
          tauto
        have hw1_count : ∀ a b : Fin L,
            mcount (cyclicPairs w1) (a, b) =
              mcount (cyclicPairs w) (a, b) + mcount (cyclicPairs c) (a, b) := by
          intro a b
          have hsp : cyclicPairs w1 = cyclicPairs w_rot ++ cyclicPairs (x :: r) :=
            cyclicPairs_splice x (q ++ p) r
          rw [hsp, mcount_append, ← hc_eq, mcount_eq_of_perm hrot_perm]
        have hc_le : ∀ a b : Fin L, mcount (cyclicPairs c) (a, b) ≤ rem a b := by
          intro a b
          by_cases hmem : (a, b) ∈ cyclicPairs c
          · exact le_trans (mcount_le_one_of_nodup (cyclicPairs_nodup hc_nodup) (a, b))
              (hc_edges (a, b) hmem)
          · rw [mcount_eq_zero_of_not_mem hmem]
            exact Nat.zero_le _
        let rem' : Fin L → Fin L → ℕ := fun a b => rem a b - mcount (cyclicPairs c) (a, b)
        have hrem'_bal : ∀ a : Fin L, ∑ b : Fin L, rem' a b = ∑ b : Fin L, rem' b a := by
          intro a
          have h1 : ∑ b : Fin L, rem' a b + ∑ b : Fin L, mcount (cyclicPairs c) (a, b) =
              ∑ b : Fin L, rem a b := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro b _
            exact Nat.sub_add_cancel (hc_le a b)
          have h2 : ∑ b : Fin L, rem' b a + ∑ b : Fin L, mcount (cyclicPairs c) (b, a) =
              ∑ b : Fin L, rem b a := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro b _
            exact Nat.sub_add_cancel (hc_le b a)
          have hc_bal := cyclicPairs_balanced c a
          have hba := hbal a
          omega
        have hrem'_sum : ∑ a : Fin L, ∑ b : Fin L, rem' a b + c.length = Erem := by
          rw [← hsum, ← cyclicPairs_sum_count c, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro a _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro b _
          exact Nat.sub_add_cancel (hc_le a b)
        have hc_len_pos : 0 < c.length := by rw [hc_eq]; simp
        have hlt : ∑ a : Fin L, ∑ b : Fin L, rem' a b < Erem := by omega
        rcases ih (∑ a : Fin L, ∑ b : Fin L, rem' a b) hlt w1 rem' hw1_ne hw1_cov hrem'_bal rfl with
          ⟨w', hw'_ne, hw'_count⟩
        refine ⟨w', hw'_ne, fun a b => ?_⟩
        rw [hw'_count a b, hw1_count a b]
        have hle := hc_le a b
        simp only [rem']
        omega

lemma fin_filter_card_eq_mcount {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    (Finset.univ.filter (fun k : Fin l.length => l[k.1] = x)).card = mcount l x := by
  induction l with
  | nil => simp [mcount_nil]
  | cons a t ih =>
    rw [mcount_cons, ← ih]
    rw [Fin.univ_succ, Finset.filter_cons]
    by_cases hax : a = x
    · simp only [Fin.val_zero, List.getElem_cons_zero, hax, ↓reduceIte, Finset.card_cons,
        Finset.filter_map, Finset.card_map]
      rw [add_comm]
      rfl
    · simp only [Fin.val_zero, List.getElem_cons_zero, hax, ↓reduceIte, zero_add,
        Finset.filter_map, Finset.card_map]
      rfl

lemma cyclicPairs_getElem {α : Type*} (w : List α) (hw : 0 < w.length) (k : Fin w.length) :
    (cyclicPairs w)[k.1]'(by rw [cyclicPairs_length]; exact k.2) =
      (w[k.1], w[(k.1 + 1) % w.length]'(Nat.mod_lt _ hw)) := by
  cases w with
  | nil => simp at hw
  | cons a t =>
    simp only [cyclicPairs, List.getElem_zip]
    congr 1
    have hk_lt : k.1 < t.length + 1 := k.2
    by_cases hlt : k.1 + 1 < t.length + 1
    · have hkt : k.1 < t.length := by omega
      rw [List.getElem_append_left hkt]
      have hmod : (k.1 + 1) % (t.length + 1) = k.1 + 1 := Nat.mod_eq_of_lt hlt
      simp [hmod]
    · have hkeq : k.1 = t.length := by omega
      rw [List.getElem_append_right (by omega)]
      have hmod : (k.1 + 1) % (t.length + 1) = 0 := by
        rw [hkeq]
        exact Nat.mod_self (t.length + 1)
      simp [hkeq, hmod]

lemma cyclicPairs_finRange_count {L : ℕ} (hL : 0 < L) (a b : Fin L) :
    mcount (cyclicPairs (List.finRange L)) (a, b) = if b = cycSucc hL a then 1 else 0 := by
  have hlen : (List.finRange L).length = L := List.length_finRange L
  have hlen_cp : (cyclicPairs (List.finRange L)).length = L := by
    rw [cyclicPairs_length, hlen]
  rw [← fin_filter_card_eq_mcount]
  have hcard :
      (Finset.univ.filter (fun k : Fin (cyclicPairs (List.finRange L)).length =>
        (cyclicPairs (List.finRange L))[k.1] = (a, b))).card =
      (Finset.univ.filter (fun k : Fin L =>
        (k, cycSucc hL k) = (a, b))).card := by
    refine Finset.card_bij (fun k _ => ⟨k.1, by omega⟩) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hget := cyclicPairs_getElem (List.finRange L) (by omega) ⟨k.1, by omega⟩
      have heq : (cyclicPairs (List.finRange L))[k.1] =
          ((List.finRange L)[k.1]'(by omega),
            (List.finRange L)[(k.1 + 1) % (List.finRange L).length]'(Nat.mod_lt _ (by omega))) := hget
      rw [heq] at hk
      simpa [List.getElem_finRange, cycSucc, hlen] using hk
    · intro k1 _ k2 _ h
      ext
      simpa using congrArg Fin.val h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨⟨k.1, by omega⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hget := cyclicPairs_getElem (List.finRange L) (by omega) ⟨k.1, by omega⟩
      rw [hget]
      simpa [List.getElem_finRange, cycSucc, hlen] using hk
  rw [hcard]
  by_cases hb : b = cycSucc hL a
  · subst hb
    simp only [↓reduceIte]
    have hfilt : Finset.univ.filter (fun k : Fin L => (k, cycSucc hL k) = (a, cycSucc hL a)) =
        {a} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ rfl⟩⟩
    rw [hfilt, Finset.card_singleton]
  · simp only [hb, ↓reduceIte]
    have hfilt : Finset.univ.filter (fun k : Fin L => (k, cycSucc hL k) = (a, b)) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false,
        Prod.mk.injEq]
      rintro ⟨rfl, h2⟩
      exact hb h2.symm
    rw [hfilt, Finset.card_empty]

/-- Main Eulerian tour theorem: any balanced directed multigraph on `Fin L` containing at least
one copy of every arc of the Hamilton cycle `i ↦ cycSucc hL i` admits a closed Eulerian trace. -/
theorem exists_euler_trace {L N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (mult : Fin L → Fin L → ℕ)
    (hbal : ∀ a : Fin L, ∑ b : Fin L, mult a b = ∑ b : Fin L, mult b a)
    (hcyc : ∀ a : Fin L, 1 ≤ mult a (cycSucc hL a))
    (hsum : ∑ a : Fin L, ∑ b : Fin L, mult a b = N) :
    ∃ trace : Fin N → Fin L,
      ∀ a b : Fin L,
        (Finset.univ.filter (fun k : Fin N =>
          trace k = a ∧ trace ⟨(k.1 + 1) % N, Nat.mod_lt _ hN⟩ = b)).card = mult a b := by
  let base : List (Fin L) := List.finRange L
  have hbase_ne : base ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [base] at this
    omega
  have hbase_cov : ∀ x : Fin L, x ∈ base := fun x => List.mem_finRange x
  let rem : Fin L → Fin L → ℕ := fun a b => mult a b - mcount (cyclicPairs base) (a, b)
  have hbase_le : ∀ a b : Fin L, mcount (cyclicPairs base) (a, b) ≤ mult a b := by
    intro a b
    rw [cyclicPairs_finRange_count hL a b]
    split_ifs with h
    · subst h; exact hcyc a
    · exact Nat.zero_le _
  have hrem_bal : ∀ a : Fin L, ∑ b : Fin L, rem a b = ∑ b : Fin L, rem b a := by
    intro a
    have h1 : ∑ b : Fin L, rem a b + ∑ b : Fin L, mcount (cyclicPairs base) (a, b) =
        ∑ b : Fin L, mult a b := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      exact Nat.sub_add_cancel (hbase_le a b)
    have h2 : ∑ b : Fin L, rem b a + ∑ b : Fin L, mcount (cyclicPairs base) (b, a) =
        ∑ b : Fin L, mult b a := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      exact Nat.sub_add_cancel (hbase_le b a)
    have hb_bal := cyclicPairs_balanced base a
    have hba := hbal a
    omega
  rcases extend_tour_by_balanced (∑ a : Fin L, ∑ b : Fin L, rem a b) base rem
      hbase_ne hbase_cov hrem_bal rfl with ⟨w, hw_ne, hw_count⟩
  have hw_mult : ∀ a b : Fin L, mcount (cyclicPairs w) (a, b) = mult a b := by
    intro a b
    rw [hw_count a b]
    simp only [rem]
    exact Nat.add_sub_of_le (hbase_le a b)
  have hw_len : w.length = N := by
    rw [← cyclicPairs_sum_count w]
    simp_rw [hw_mult]
    exact hsum
  have hw_pos : 0 < w.length := by omega
  let trace : Fin N → Fin L := fun k => w[k.1]'(by omega)
  refine ⟨trace, fun a b => ?_⟩
  rw [← hw_mult a b, ← fin_filter_card_eq_mcount]
  have hlen_cp : (cyclicPairs w).length = N := by rw [cyclicPairs_length, hw_len]
  refine Finset.card_bij (fun k _ => ⟨k.1, by omega⟩) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hget := cyclicPairs_getElem w hw_pos ⟨k.1, by omega⟩
    rw [hget]
    exact Prod.ext hk.1 (by simpa [trace, hw_len] using hk.2)
  · intro k1 _ k2 _ h
    ext
    simpa using congrArg Fin.val h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨⟨k.1, by omega⟩, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hget := cyclicPairs_getElem w hw_pos ⟨k.1, by omega⟩
    rw [hget] at hk
    have h1 := congrArg Prod.fst hk
    have h2 := congrArg Prod.snd hk
    exact ⟨h1, by simpa [trace, hw_len] using h2⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Walk
