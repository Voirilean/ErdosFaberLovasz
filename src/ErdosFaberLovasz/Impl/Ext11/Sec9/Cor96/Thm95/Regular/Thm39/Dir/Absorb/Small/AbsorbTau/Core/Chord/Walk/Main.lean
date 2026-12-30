import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Walk.Euler

/-!
# Universal walk in the reduced digraph (Kühn--Osthus Lemma 9.1)

We deduce `UniversalWalkStatement` from `ChordSequenceStatement`:
1. Select chord sequences `seq i` from `i` to `cycSucc hL i` greedily for `i = 0, ..., L - 1`,
   forbidding the set `W` of clusters whose accumulated chord out-degree has reached
   `B = ⌈48 / ν²⌉`. By Markov's inequality, `|W| ≤ (ν / 8) L`, so Lemma 7.2 applies at every step.
2. Each cluster accumulates at most `B + ⌊6 / ν⌋ + 1 ≤ ℓ0 - 1` outgoing chord edges.
3. Because the endpoints `seq i 0 = i` and `seq i (len i) = cycSucc hL i` both permute `Fin L`,
   the chord in-degree of `cycSucc hL u` equals the chord out-degree of `u`.
4. Adding `ℓ0 - outC a ≥ 1` copies of each cycle arc `(a, cycSucc hL a)` produces a balanced
   `ℓ0`-regular multiplicity supported on `R` containing the full Hamilton cycle, which
   `exists_euler_trace` converts into the required closed universal walk trace.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Walk

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbTauCoreStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux

lemma cycSucc_cycPred {L : ℕ} (hL : 0 < L) (i : Fin L) :
    cycSucc hL (cycPred hL i) = i := by
  ext
  simp only [cycSucc, cycPred]
  by_cases h0 : i.1 = 0
  · have h1 : (0 + L - 1) % L = L - 1 := by
      simp only [zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h0, h1]
    have h2 : L - 1 + 1 = L := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (i.1 + L - 1) % L = i.1 - 1 := by
      have hEq : i.1 + L - 1 = (i.1 - 1) + L := by omega
      rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : i.1 - 1 + 1 = i.1 := by omega
    rw [h2, Nat.mod_eq_of_lt i.2]

lemma cycPred_cycSucc {L : ℕ} (hL : 0 < L) (i : Fin L) :
    cycPred hL (cycSucc hL i) = i := by
  ext
  simp only [cycSucc, cycPred]
  by_cases hlast : i.1 + 1 < L
  · rw [Nat.mod_eq_of_lt hlast]
    have hEq : i.1 + 1 + L - 1 = i.1 + L := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  · have hi : i.1 + 1 = L := by omega
    rw [hi, Nat.mod_self]
    have hEq : 0 + L - 1 = i.1 := by omega
    rw [hEq, Nat.mod_eq_of_lt i.2]

lemma cycSucc_eq_iff {L : ℕ} (hL : 0 < L) (a b : Fin L) :
    cycSucc hL a = b ↔ a = cycPred hL b := by
  constructor
  · intro h; rw [← h, cycPred_cycSucc]
  · intro h; rw [h, cycSucc_cycPred]

/-- Internal chord out-degree of `u` contributed by clusters `i` with `i.1 < k`
(counting only steps `1 ≤ j.1 < len i`). -/
noncomputable def intOut {L : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (k : ℕ) (u : Fin L) : ℕ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.1 < k),
    (Finset.univ.filter (fun j : Fin (len i) =>
      1 ≤ j.1 ∧ cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = u)).card

/-- Total chord out-degree of `u` contributed by clusters `i` with `i.1 < k`. -/
noncomputable def totOut {L : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (k : ℕ) (u : Fin L) : ℕ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.1 < k),
    (Finset.univ.filter (fun j : Fin (len i) =>
      cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = u)).card

lemma intOut_le_totOut {L : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (k : ℕ) (u : Fin L) :
    intOut hL len seq k u ≤ totOut hL len seq k u := by
  classical
  unfold intOut totOut
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.2

lemma sum_totOut_eq_sum_len {L : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L) (k : ℕ) :
    ∑ u : Fin L, totOut hL len seq k u =
      ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.1 < k), len i := by
  classical
  unfold totOut
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hpart :
      ∑ u : Fin L, (Finset.univ.filter (fun j : Fin (len i) =>
        cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = u)).card =
      (Finset.univ : Finset (Fin (len i))).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext j
      simp
    · intro u _ v _ huv
      rw [Finset.disjoint_left]
      intro j hju hjv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hju hjv
      exact huv (hju.symm.trans hjv)
  simpa using hpart

lemma sum_chordCount_out {L : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L) (a : Fin L) :
    ∑ b : Fin L, chordCount hL len seq a b =
      ∑ i : Fin L, (Finset.univ.filter (fun j : Fin (len i) =>
        cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = a)).card := by
  classical
  unfold chordCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_biUnion]
  · congr 1
    ext j
    simp
  · intro b1 _ b2 _ hne
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    exact hne (hj1.2.symm.trans hj2.2)

lemma sum_chordCount_in {L : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L) (b : Fin L) :
    ∑ a : Fin L, chordCount hL len seq a b =
      ∑ i : Fin L, (Finset.univ.filter (fun j : Fin (len i) =>
        seq i ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = b)).card := by
  classical
  unfold chordCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_biUnion]
  · congr 1
    ext j
    simp
  · intro a1 _ a2 _ hne
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    exact hne (hj1.1.symm.trans hj2.1)

/-- For any single sequence `v : Fin (t + 1) → Fin L` and target cluster `y`,
the number of positions `j < t` with `v j = y` plus `[v t = y]` equals
the number of positions `j < t` with `v (j + 1) = y` plus `[v 0 = y]`. -/
lemma seq_visit_balance {L t : ℕ} (v : Fin (t + 1) → Fin L) (y : Fin L) :
    (Finset.univ.filter (fun j : Fin t => v ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = y)).card +
        (if v ⟨t, Nat.lt_succ_self t⟩ = y then 1 else 0) =
      (Finset.univ.filter (fun j : Fin t => v ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = y)).card +
        (if v ⟨0, Nat.succ_pos t⟩ = y then 1 else 0) := by
  classical
  simp only [Finset.card_filter]
  have h1 : (∑ j : Fin (t + 1), if v j = y then 1 else 0) =
      (∑ j : Fin t, if v ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = y then 1 else 0) +
        (if v ⟨t, Nat.lt_succ_self t⟩ = y then 1 else 0) :=
    Fin.sum_univ_castSucc (fun j : Fin (t + 1) => if v j = y then 1 else 0)
  have h2 : (∑ j : Fin (t + 1), if v j = y then 1 else 0) =
      (if v ⟨0, Nat.succ_pos t⟩ = y then 1 else 0) +
        (∑ j : Fin t, if v ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = y then 1 else 0) :=
    Fin.sum_univ_succ (fun j : Fin (t + 1) => if v j = y then 1 else 0)
  omega

/-- Exact balance between chord out-degree at `u` and chord in-degree at `cycSucc hL u`. -/
lemma chordCount_in_eq_out_pred {L : ℕ} (hL : 0 < L) (R : Finset (Fin L × Fin L))
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (hchord : ∀ i : Fin L, IsChordSequence hL R i (cycSucc hL i) (len i) (seq i))
    (b : Fin L) :
    ∑ a : Fin L, chordCount hL len seq a b =
      ∑ c : Fin L, chordCount hL len seq (cycPred hL b) c := by
  classical
  rw [sum_chordCount_in, sum_chordCount_out]
  have hsum_eq :
      (∑ i : Fin L, (Finset.univ.filter (fun j : Fin (len i) =>
          seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = b)).card) +
        (∑ i : Fin L, if cycSucc hL i = b then 1 else 0) =
      (∑ i : Fin L, (Finset.univ.filter (fun j : Fin (len i) =>
          seq i ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = b)).card) +
        (∑ i : Fin L, if i = b then 1 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hb := seq_visit_balance (seq i) b
    rw [(hchord i).start, (hchord i).finish] at hb
    exact hb
  have h1 : (∑ i : Fin L, if cycSucc hL i = b then 1 else 0) = 1 := by
    have : ∀ i : Fin L, (if cycSucc hL i = b then 1 else 0) =
        if i = cycPred hL b then 1 else 0 := by
      intro i
      simp [cycSucc_eq_iff]
    simp_rw [this]
    simp
  have h2 : (∑ i : Fin L, if i = b then 1 else 0) = 1 := by simp
  rw [h1, h2] at hsum_eq
  have hcore :
      ∑ i : Fin L, (Finset.univ.filter (fun j : Fin (len i) =>
          seq i ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = b)).card =
      ∑ i : Fin L, (Finset.univ.filter (fun j : Fin (len i) =>
          seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = b)).card := by omega
  rw [hcore]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; rw [h]
  · intro h
    have := congrArg (cycSucc hL) h
    simpa [cycSucc_cycPred] using this

/-- Greedy inductive construction of chord sequences for all clusters `i : Fin L`
with bounded internal chord out-degree at every cluster. -/
lemma exists_greedy_chord_family {L : ℕ} (hL : 0 < L) (R : Finset (Fin L × Fin L))
    (ν : ℝ) (hν : 0 < ν)
    (hstep : ∀ a b : Fin L, ∀ W : Finset (Fin L), (W.card : ℝ) ≤ (ν / 8) * (L : ℝ) →
      ∃ (t : ℕ) (v : Fin (t + 1) → Fin L),
        IsChordSequence hL R a b t v ∧ (t : ℝ) ≤ 6 / ν ∧
        (∀ j : Fin (t + 1), 1 ≤ j.1 → j.1 < t →
          v j ∉ W ∧ cycPred hL (v j) ∉ W)) :
    ∀ k : ℕ, k ≤ L →
      ∃ (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L),
        (∀ i : Fin L, i.1 < k → IsChordSequence hL R i (cycSucc hL i) (len i) (seq i)) ∧
        (∀ i : Fin L, i.1 < k → (len i : ℝ) ≤ 6 / ν) ∧
        (∀ u : Fin L, intOut hL len seq k u ≤ Nat.ceil (48 / ν ^ 2) + Nat.floor (6 / ν)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => 0, fun i _ => i, ?_, ?_, ?_⟩
    · intro i hi; omega
    · intro i hi; omega
    · intro u
      have hfilt : Finset.univ.filter (fun i : Fin L => i.1 < 0) = ∅ := by
        ext i; simp
      simp [intOut, hfilt]
  | succ k ih =>
    intro hkL
    rcases ih (by omega) with ⟨len, seq, hchord, hlen, hint⟩
    let B : ℕ := Nat.ceil (48 / ν ^ 2)
    let W : Finset (Fin L) := Finset.univ.filter (fun u : Fin L => B ≤ totOut hL len seq k u)
    have hW_card : (W.card : ℝ) ≤ (ν / 8) * (L : ℝ) := by
      have hB_le : (48 / ν ^ 2 : ℝ) ≤ (B : ℝ) := Nat.le_ceil (48 / ν ^ 2)
      have hmarkov_nat : B * W.card ≤ ∑ u : Fin L, totOut hL len seq k u := by
        calc
          B * W.card = ∑ _u ∈ W, B := by simp [mul_comm]
          _ ≤ ∑ u ∈ W, totOut hL len seq k u := by
            apply Finset.sum_le_sum
            intro u hu
            exact (Finset.mem_filter.mp hu).2
          _ ≤ ∑ u : Fin L, totOut hL len seq k u :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ W)
      have hmarkov : (B : ℝ) * (W.card : ℝ) ≤ (∑ u : Fin L, totOut hL len seq k u : ℝ) := by
        exact_mod_cast hmarkov_nat
      have hsum_le : (∑ u : Fin L, totOut hL len seq k u : ℝ) ≤ (6 / ν) * (L : ℝ) := by
        have hsum_eq : (∑ u : Fin L, (totOut hL len seq k u : ℝ)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.1 < k), (len i : ℝ) := by
          exact_mod_cast sum_totOut_eq_sum_len hL len seq k
        rw [hsum_eq]
        calc
          ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.1 < k), (len i : ℝ)
            ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin L => i.1 < k), (6 / ν) := by
              apply Finset.sum_le_sum
              intro i hi
              exact hlen i (Finset.mem_filter.mp hi).2
          _ = ((Finset.univ.filter (fun i : Fin L => i.1 < k)).card : ℝ) * (6 / ν) := by
              simp
          _ ≤ (L : ℝ) * (6 / ν) := by
              have hcard_le : (Finset.univ.filter (fun i : Fin L => i.1 < k)).card ≤ L := by
                calc
                  (Finset.univ.filter (fun i : Fin L => i.1 < k)).card
                    ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.subset_univ _)
                  _ = L := by simp
              have hcard_le' : ((Finset.univ.filter (fun i : Fin L => i.1 < k)).card : ℝ) ≤ (L : ℝ) := by
                exact_mod_cast hcard_le
              exact mul_le_mul_of_nonneg_right hcard_le' (by positivity)
          _ = (6 / ν) * (L : ℝ) := mul_comm _ _
      have h48 : (48 / ν ^ 2 : ℝ) * (W.card : ℝ) ≤ (6 / ν) * (L : ℝ) := by
        calc
          (48 / ν ^ 2 : ℝ) * (W.card : ℝ) ≤ (B : ℝ) * (W.card : ℝ) :=
            mul_le_mul_of_nonneg_right hB_le (Nat.cast_nonneg _)
          _ ≤ (∑ u : Fin L, totOut hL len seq k u : ℝ) := hmarkov
          _ ≤ (6 / ν) * (L : ℝ) := hsum_le
      have hν2 : 0 < ν ^ 2 := sq_pos_of_pos hν
      have h48' : (48 : ℝ) * (W.card : ℝ) ≤ (6 * ν) * (L : ℝ) := by
        have := mul_le_mul_of_nonneg_left h48 (le_of_lt hν2)
        have hlhs : ν ^ 2 * (48 / ν ^ 2 * (W.card : ℝ)) = 48 * (W.card : ℝ) := by
          field_simp
        have hrhs : ν ^ 2 * (6 / ν * (L : ℝ)) = 6 * ν * (L : ℝ) := by
          field_simp; ring
        linarith
      linarith
    let i0 : Fin L := ⟨k, by omega⟩
    rcases hstep i0 (cycSucc hL i0) W hW_card with ⟨t, v, hv_chord, ht_bound, hv_avoid⟩
    let len' : Fin L → ℕ := fun i => if i = i0 then t else len i
    let seq' : ∀ i : Fin L, Fin (len' i + 1) → Fin L := fun i =>
      if h : i = i0 then
        fun j => v (j.cast (by simp [len', h]))
      else
        fun j => seq i (j.cast (by simp [len', h]))
    have hseq'_eq_old : ∀ (i : Fin L) (hi : i ≠ i0) (j : Fin (len' i + 1)),
        seq' i j = seq i (j.cast (by simp [len', hi])) := by
      intro i hi j
      simp [seq', hi]
    have hseq'_eq_new : ∀ (j : Fin (len' i0 + 1)),
        seq' i0 j = v (j.cast (by simp [len'])) := by
      intro j
      simp [seq']
    refine ⟨len', seq', ?_, ?_, ?_⟩
    · intro i hi
      by_cases hii0 : i = i0
      · subst hii0
        refine ⟨?_, ?_, ?_⟩
        · simpa [hseq'_eq_new] using hv_chord.start
        · have hfin := hv_chord.finish
          have hcast : (⟨len' i0, Nat.lt_succ_self (len' i0)⟩ : Fin (len' i0 + 1)).cast
              (by simp [len']) = ⟨t, Nat.lt_succ_self t⟩ := by
            ext; simp [len']
          rw [hseq'_eq_new, hcast]
          exact hfin
        · intro j
          have hj' : j.1 < t := by simpa [len'] using j.2
          have hedge := hv_chord.edges ⟨j.1, hj'⟩
          simpa [hseq'_eq_new] using hedge
      · have hik : i.1 < k := by
          have : i.1 ≠ k := fun h => hii0 (Fin.ext h)
          omega
        have hc := hchord i hik
        refine ⟨?_, ?_, ?_⟩
        · simpa [hseq'_eq_old i hii0] using hc.start
        · have hcast : (⟨len' i, Nat.lt_succ_self (len' i)⟩ : Fin (len' i + 1)).cast
              (by simp [len', hii0]) = ⟨len i, Nat.lt_succ_self (len i)⟩ := by
            ext; simp [len', hii0]
          rw [hseq'_eq_old i hii0, hcast]
          exact hc.finish
        · intro j
          have hj' : j.1 < len i := by simpa [len', hii0] using j.2
          have hedge := hc.edges ⟨j.1, hj'⟩
          simpa [hseq'_eq_old i hii0] using hedge
    · intro i hi
      by_cases hii0 : i = i0
      · subst hii0; simpa [len'] using ht_bound
      · have hik : i.1 < k := by
          have : i.1 ≠ k := fun h => hii0 (Fin.ext h)
          omega
        simpa [len', hii0] using hlen i hik
    · intro u
      have hfilt_split :
          Finset.univ.filter (fun i : Fin L => i.1 < k + 1) =
            insert i0 (Finset.univ.filter (fun i : Fin L => i.1 < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          by_cases h : i.1 = k
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (by omega)
        · rintro (rfl | hi)
          · simp [i0]
          · omega
      have hi0_not_mem : i0 ∉ Finset.univ.filter (fun i : Fin L => i.1 < k) := by
        simp [i0]
      have hint_split :
          intOut hL len' seq' (k + 1) u =
            (Finset.univ.filter (fun j : Fin t =>
              1 ≤ j.1 ∧ cycPred hL (v ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = u)).card +
            intOut hL len seq k u := by
        unfold intOut
        rw [hfilt_split, Finset.sum_insert hi0_not_mem]
        congr 1
        · refine Finset.card_bij (fun j _ => ⟨j.1, by simpa [len'] using j.2⟩) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact ⟨hj.1, by simpa [hseq'_eq_new] using hj.2⟩
          · intro j1 _ j2 _ h
            ext; simpa using congrArg Fin.val h
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨⟨j.1, by simp [len']⟩, ?_, by ext; rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hj.1, by simpa [hseq'_eq_new] using hj.2⟩
        · apply Finset.sum_congr rfl
          intro i hi
          have hii0 : i ≠ i0 := by
            intro h
            exact hi0_not_mem (h ▸ hi)
          refine Finset.card_bij (fun j _ => ⟨j.1, by simpa [len', hii0] using j.2⟩) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact ⟨hj.1, by simpa [hseq'_eq_old i hii0] using hj.2⟩
          · intro j1 _ j2 _ h
            ext; simpa using congrArg Fin.val h
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨⟨j.1, by simp [len', hii0]⟩, ?_, by ext; rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hj.1, by simpa [hseq'_eq_old i hii0] using hj.2⟩
      rw [hint_split]
      by_cases huW : u ∈ W
      · have hnew_zero :
            (Finset.univ.filter (fun j : Fin t =>
              1 ≤ j.1 ∧ cycPred hL (v ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = u)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ h
          have hav := (hv_avoid ⟨j.1, Nat.lt_succ_of_lt j.2⟩ h.1 j.2).2
          rw [h.2] at hav
          exact hav huW
        rw [hnew_zero, zero_add]
        exact hint u
      · have htot_lt : totOut hL len seq k u < B := by
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at huW
          exact huW
        have hint_le_B : intOut hL len seq k u ≤ B :=
          le_trans (intOut_le_totOut hL len seq k u) (le_of_lt htot_lt)
        have hnew_le_t :
            (Finset.univ.filter (fun j : Fin t =>
              1 ≤ j.1 ∧ cycPred hL (v ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = u)).card ≤ t := by
          calc
            (Finset.univ.filter (fun j : Fin t =>
              1 ≤ j.1 ∧ cycPred hL (v ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = u)).card
              ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = t := by simp
        have ht_floor : t ≤ Nat.floor (6 / ν) := Nat.le_floor ht_bound
        have hnew_le : (Finset.univ.filter (fun j : Fin t =>
            1 ≤ j.1 ∧ cycPred hL (v ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = u)).card ≤ Nat.floor (6 / ν) :=
          le_trans hnew_le_t ht_floor
        omega

/-- **Kühn--Osthus Lemma 9.1**: Short chord sequences yield a universal walk for the cluster cycle. -/
theorem universal_walk_from_chord : UniversalWalkFromChordStatement := by
  classical
  intro hChordSeq α ν τ hα0 hα1 hν0 hντ hτα hτ6
  rcases hChordSeq α ν τ hα0 hα1 hν0 hντ hτα hτ6 with ⟨Lc, hLc7, hChord⟩
  refine ⟨Lc, hLc7, ?_⟩
  intro L hL hLcL R hLoop hExp hDeg hCyc ℓ0 hℓ0
  have hstep : ∀ a b : Fin L, ∀ W : Finset (Fin L), (W.card : ℝ) ≤ (ν / 8) * (L : ℝ) →
      ∃ (t : ℕ) (v : Fin (t + 1) → Fin L),
        IsChordSequence hL R a b t v ∧ (t : ℝ) ≤ 6 / ν ∧
        (∀ j : Fin (t + 1), 1 ≤ j.1 → j.1 < t →
          v j ∉ W ∧ cycPred hL (v j) ∉ W) :=
    hChord L hL hLcL R hLoop hExp hDeg hCyc
  rcases exists_greedy_chord_family hL R ν hν0 hstep L (le_refl L) with
    ⟨len, seq, hchord_lt, hlen_lt, hint_bound⟩
  have hchord : ∀ i : Fin L, IsChordSequence hL R i (cycSucc hL i) (len i) (seq i) :=
    fun i => hchord_lt i i.2
  have hlen : ∀ i : Fin L, (len i : ℝ) ≤ 3 / (ν / 2) := by
    intro i
    have h1 := hlen_lt i i.2
    have h2 : (3 / (ν / 2) : ℝ) = 6 / ν := by ring
    linarith
  let outC : Fin L → ℕ := fun a => ∑ b : Fin L, chordCount hL len seq a b
  have houtC_le : ∀ u : Fin L, outC u ≤ Nat.ceil (48 / ν ^ 2) + Nat.floor (6 / ν) + 1 := by
    intro u
    have hsum : outC u = ∑ i : Fin L, (Finset.univ.filter (fun j : Fin (len i) =>
        cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = u)).card :=
      sum_chordCount_out hL len seq u
    have hsplit : ∀ i : Fin L,
        (Finset.univ.filter (fun j : Fin (len i) =>
          cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = u)).card ≤
        (Finset.univ.filter (fun j : Fin (len i) =>
          1 ≤ j.1 ∧ cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = u)).card +
        (if i = cycSucc hL u then 1 else 0) := by
      intro i
      let S := Finset.univ.filter (fun j : Fin (len i) =>
        cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = u)
      let S1 := Finset.univ.filter (fun j : Fin (len i) =>
        1 ≤ j.1 ∧ cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = u)
      let S0 := Finset.univ.filter (fun j : Fin (len i) =>
        j.1 = 0 ∧ cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = u)
      have hsub : S ⊆ S1 ∪ S0 := by
        intro j hj
        simp only [S, S1, S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_cases h0 : j.1 = 0
        · exact Or.inr ⟨h0, hj⟩
        · exact Or.inl ⟨by omega, hj⟩
      have hS0 : S0.card ≤ if i = cycSucc hL u then 1 else 0 := by
        by_cases hi : i = cycSucc hL u
        · simp only [hi, ↓reduceIte]
          apply Finset.card_le_one.mpr
          intro j1 hj1 j2 hj2
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          exact Fin.ext (hj1.1.trans hj2.1.symm)
        · simp only [hi, ↓reduceIte]
          rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ h
          have hj0 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (len i + 1)) = ⟨0, Nat.succ_pos (len i)⟩ :=
            Fin.ext h.1
          rw [hj0, (hchord i).start] at h
          have heq : i = cycSucc hL u := by
            have := congrArg (cycSucc hL) h.2
            simpa [cycSucc_cycPred] using this
          exact hi heq
      calc
        S.card ≤ (S1 ∪ S0).card := Finset.card_le_card hsub
        _ ≤ S1.card + S0.card := Finset.card_union_le S1 S0
        _ ≤ S1.card + (if i = cycSucc hL u then 1 else 0) := Nat.add_le_add_left hS0 _
    have hfilt_all : Finset.univ.filter (fun i : Fin L => i.1 < L) = Finset.univ := by
      ext i; simp [i.2]
    have hint_eq : intOut hL len seq L u =
        ∑ i : Fin L, (Finset.univ.filter (fun j : Fin (len i) =>
          1 ≤ j.1 ∧ cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = u)).card := by
      simp [intOut, hfilt_all]
    calc
      outC u = ∑ i : Fin L, (Finset.univ.filter (fun j : Fin (len i) =>
          cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = u)).card := hsum
      _ ≤ ∑ i : Fin L, ((Finset.univ.filter (fun j : Fin (len i) =>
          1 ≤ j.1 ∧ cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = u)).card +
          (if i = cycSucc hL u then 1 else 0)) := Finset.sum_le_sum (fun i _ => hsplit i)
      _ = intOut hL len seq L u + 1 := by
          rw [Finset.sum_add_distrib, ← hint_eq]
          simp
      _ ≤ Nat.ceil (48 / ν ^ 2) + Nat.floor (6 / ν) + 1 :=
          Nat.add_le_add_right (hint_bound u) 1
  have houtC_lt_ℓ0 : ∀ u : Fin L, outC u + 1 ≤ ℓ0 := by
    intro u
    have hbound_nat := houtC_le u
    have hνle : ν ≤ 1 / 6 := le_trans hντ hτ6
    have hν2_pos : 0 < ν ^ 2 := sq_pos_of_pos hν0
    have hceil_lt : (Nat.ceil (48 / ν ^ 2) : ℝ) < 48 / ν ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hfloor_le : (Nat.floor (6 / ν) : ℝ) ≤ 6 / ν :=
      Nat.floor_le (by positivity)
    have h6ν : 6 / ν ≤ 1 / ν ^ 2 := by
      rw [div_le_div_iff₀ hν0 hν2_pos]
      nlinarith
    have h1ν2 : (1 : ℝ) ≤ 1 / ν ^ 2 := by
      rw [le_div_iff₀ hν2_pos]
      nlinarith
    have hdiv : (48 / ν ^ 2 : ℝ) + 1 / ν ^ 2 + 3 * (1 / ν ^ 2) < 144 / ν ^ 2 := by
      have h52 : (48 / ν ^ 2 : ℝ) + 1 / ν ^ 2 + 3 * (1 / ν ^ 2) = 52 / ν ^ 2 := by ring
      rw [h52]
      exact div_lt_div_of_pos_right (by norm_num) hν2_pos
    have hreal : ((outC u + 1 : ℕ) : ℝ) < (ℓ0 : ℝ) := by
      have hcast : (outC u : ℝ) ≤ (Nat.ceil (48 / ν ^ 2) : ℝ) + (Nat.floor (6 / ν) : ℝ) + 1 := by
        exact_mod_cast hbound_nat
      push_cast
      linarith
    have hnat : outC u + 1 < ℓ0 := by exact_mod_cast hreal
    exact le_of_lt hnat
  have hℓ0_pos : 0 < ℓ0 := by
    have h0 := houtC_lt_ℓ0 ⟨0, hL⟩
    omega
  let mult : Fin L → Fin L → ℕ := fun a b =>
    chordCount hL len seq a b + if b = cycSucc hL a then ℓ0 - outC a else 0
  have hmult_out : ∀ a : Fin L, ∑ b : Fin L, mult a b = ℓ0 := by
    intro a
    simp only [mult, Finset.sum_add_distrib]
    have hsum_ite : (∑ b : Fin L, if b = cycSucc hL a then ℓ0 - outC a else 0) = ℓ0 - outC a := by
      simp
    rw [hsum_ite]
    have hle : outC a ≤ ℓ0 := by
      have := houtC_lt_ℓ0 a; omega
    exact Nat.add_sub_of_le hle
  have hmult_in : ∀ b : Fin L, ∑ a : Fin L, mult a b = ℓ0 := by
    intro b
    simp only [mult, Finset.sum_add_distrib]
    have hsum_ite :
        (∑ a : Fin L, if b = cycSucc hL a then ℓ0 - outC a else 0) =
          ℓ0 - outC (cycPred hL b) := by
      have : ∀ a : Fin L, (if b = cycSucc hL a then ℓ0 - outC a else 0) =
          if a = cycPred hL b then ℓ0 - outC a else 0 := by
        intro a
        by_cases h : a = cycPred hL b
        · have hb : b = cycSucc hL a := ((cycSucc_eq_iff hL a b).mpr h).symm
          rw [if_pos hb, if_pos h]
        · have hb : b ≠ cycSucc hL a := fun heq => h ((cycSucc_eq_iff hL a b).mp heq.symm)
          rw [if_neg hb, if_neg h]
      simp_rw [this]
      simp
    rw [hsum_ite, chordCount_in_eq_out_pred hL R len seq hchord b]
    have hle : outC (cycPred hL b) ≤ ℓ0 := by
      have := houtC_lt_ℓ0 (cycPred hL b); omega
    exact Nat.add_sub_of_le hle
  have hmult_support : ∀ a b : Fin L, mult a b ≠ 0 → (a, b) ∈ R := by
    intro a b hne
    by_cases hcyc : b = cycSucc hL a
    · subst hcyc; exact hCyc a
    · have hc_ne : chordCount hL len seq a b ≠ 0 := by
        simpa [mult, hcyc] using hne
      unfold chordCount at hc_ne
      have hex : ∃ i : Fin L, (Finset.univ.filter (fun j : Fin (len i) =>
          cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = a ∧
          seq i ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = b)).card ≠ 0 := by
        by_contra hnone
        push_neg at hnone
        exact hc_ne (Finset.sum_eq_zero (fun i _ => hnone i))
      rcases hex with ⟨i, hi⟩
      rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hi) with ⟨j, hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [← hj.1, ← hj.2]
      exact (hchord i).edges j
  have hmult_cyc : ∀ a : Fin L, 1 ≤ mult a (cycSucc hL a) := by
    intro a
    have := houtC_lt_ℓ0 a
    simp only [mult, ↓reduceIte]
    omega
  have hN : 0 < ℓ0 * L := Nat.mul_pos hℓ0_pos hL
  have hsum_mult : ∑ a : Fin L, ∑ b : Fin L, mult a b = ℓ0 * L := by
    simp_rw [hmult_out]
    simp [mul_comm]
  have hbal : ∀ a : Fin L, ∑ b : Fin L, mult a b = ∑ b : Fin L, mult b a := by
    intro a
    rw [hmult_out a, hmult_in a]
  rcases exists_euler_trace hL hN mult hbal hmult_cyc hsum_mult with ⟨trace, htrace_count⟩
  have htrace_edge : ∀ k : Fin (ℓ0 * L),
      (trace k, trace ⟨(k.1 + 1) % (ℓ0 * L), Nat.mod_lt _ hN⟩) ∈ R := by
    intro k
    apply hmult_support
    rw [← htrace_count]
    apply ne_of_gt
    rw [Finset.card_pos]
    exact ⟨k, by simp⟩
  exact ⟨{
    len := len
    seq := seq
    chord := hchord
    len_bound := hlen
    mult := mult
    mult_support := hmult_support
    mult_out := hmult_out
    mult_in := hmult_in
    mult_cyclic := fun a b _ => by
      by_cases h : b = cycSucc hL a
      · exact Or.inl h
      · exact Or.inr (by simp [mult, h])
    chord_le_mult := fun a b => Nat.le_add_right _ _
    hN := hN
    trace := trace
    trace_edge := htrace_edge
    trace_count := htrace_count
  }⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Walk
