import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbChordAux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Seq

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux

private lemma cycSucc_cycPred {L : ℕ} (hL : 0 < L) (i : Fin L) :
    cycSucc hL (cycPred hL i) = i := by
  ext
  simp only [cycSucc, cycPred]
  have hi : i.1 < L := i.2
  by_cases h0 : i.1 = 0
  · have hpred : (i.1 + L - 1) % L = L - 1 := by
      have : i.1 + L - 1 = L - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hpred]
    have h1 : L - 1 + 1 = L := by omega
    rw [h1, Nat.mod_self, h0]
  · have hpred : (i.1 + L - 1) % L = i.1 - 1 := by
      have : i.1 + L - 1 = (i.1 - 1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hpred]
    have h2 : i.1 - 1 + 1 = i.1 := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

private lemma cycPred_cycSucc {L : ℕ} (hL : 0 < L) (i : Fin L) :
    cycPred hL (cycSucc hL i) = i := by
  ext
  simp only [cycSucc, cycPred]
  have hi : i.1 < L := i.2
  by_cases hlast : i.1 + 1 = L
  · have hsucc : (i.1 + 1) % L = 0 := by rw [hlast, Nat.mod_self]
    rw [hsucc]
    have h1 : 0 + L - 1 = L - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hsucc : (i.1 + 1) % L = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hsucc]
    have h1 : i.1 + 1 + L - 1 = i.1 + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma cycPred_injective {L : ℕ} (hL : 0 < L) :
    Function.Injective (cycPred hL) := by
  intro x y hxy
  have := congrArg (cycSucc hL) hxy
  simpa [cycSucc_cycPred] using this

private def outNbrs {L : ℕ} (R : Finset (Fin L × Fin L)) (u : Fin L) : Finset (Fin L) :=
  Finset.univ.filter (fun v => (u, v) ∈ R)

private lemma card_outNbrs {L : ℕ} (R : Finset (Fin L × Fin L)) (u : Fin L) :
    (outNbrs R u).card = dOut R u := by
  unfold outNbrs dOut
  refine Finset.card_bij (fun v _ => (u, v)) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp [hv]
  · intro v1 _ v2 _ h
    exact (Prod.mk.inj h).2
  · intro p hp
    simp only [Finset.mem_filter] at hp
    refine ⟨p.2, ?_, Prod.ext hp.2.symm rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hp.2]
    exact hp.1

private lemma card_inNbrs {L : ℕ} (R : Finset (Fin L × Fin L)) (v : Fin L) :
    (inNbrs R v).card = dIn R v := by
  unfold inNbrs dIn
  refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp [hu]
  · intro u1 _ u2 _ h
    exact (Prod.mk.inj h).1
  · intro p hp
    simp only [Finset.mem_filter] at hp
    refine ⟨p.1, ?_, Prod.ext rfl hp.2.symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hp.2]
    exact hp.1

private lemma card_sdiff_ge_real {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A.card : ℝ) - (B.card : ℝ) ≤ ((A \ B).card : ℝ) := by
  have h1 : A.card ≤ (A \ B).card + B.card := by
    calc A.card ≤ (A \ B ∪ B).card := Finset.card_le_card (by intro x hx; by_cases h : x ∈ B <;> simp [hx, h])
      _ ≤ (A \ B).card + B.card := Finset.card_union_le _ _
  have h2 : (A.card : ℝ) ≤ ((A \ B).card : ℝ) + (B.card : ℝ) := by exact_mod_cast h1
  linarith

private lemma extend_chord_sequence {L : ℕ} (hL : 0 < L)
    (R : Finset (Fin L × Fin L)) (a x y : Fin L) (t : ℕ)
    (v : Fin (t + 1) → Fin L) (B : Finset (Fin L))
    (hv : IsChordSequence hL R a x t v)
    (havoid : ∀ j : Fin (t + 1), 1 ≤ j.1 → v j ∉ B)
    (hedge : (cycPred hL x, y) ∈ R) :
    ∃ w : Fin (t + 2) → Fin L,
      IsChordSequence hL R a y (t + 1) w ∧
      (∀ j : Fin (t + 2), 1 ≤ j.1 → j.1 < t + 1 → w j ∉ B) ∧
      (y ∉ B → ∀ j : Fin (t + 2), 1 ≤ j.1 → w j ∉ B) := by
  let w : Fin (t + 2) → Fin L := fun j =>
    if hj : j.1 < t + 1 then v ⟨j.1, hj⟩ else y
  refine ⟨w, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa [w] using hv.start
    · simp [w]
    · intro j
      by_cases hj : j.1 < t
      · have hj1 : j.1 < t + 1 := by omega
        have hj2 : j.1 + 1 < t + 1 := by omega
        simp only [w, hj1, hj2, ↓reduceDIte]
        exact hv.edges ⟨j.1, hj⟩
      · have hjeq : j.1 = t := by omega
        have hj1 : j.1 < t + 1 := by omega
        have hj2 : ¬ j.1 + 1 < t + 1 := by omega
        simp only [w, hj1, hj2, ↓reduceDIte]
        have hlast : v ⟨j.1, hj1⟩ = x := by
          convert hv.finish using 2
          ext; exact hjeq
        rw [hlast]
        exact hedge
  · intro j hj1 hjt
    simp only [w, hjt, ↓reduceDIte]
    exact havoid ⟨j.1, hjt⟩ hj1
  · intro hy j hj1
    by_cases hjt : j.1 < t + 1
    · simp only [w, hjt, ↓reduceDIte]
      exact havoid ⟨j.1, hjt⟩ hj1
    · simp only [w, hjt, ↓reduceDIte]
      exact hy

private noncomputable def reachSet {L : ℕ} (hL : 0 < L)
    (R : Finset (Fin L × Fin L)) (ν : ℝ) (a : Fin L) (B : Finset (Fin L)) :
    ℕ → Finset (Fin L)
  | 0 => outNbrs R (cycPred hL a) \ B
  | k + 1 => robustOutNbrs (ν / 2) R ((reachSet hL R ν a B k).image (cycPred hL)) \ B

theorem chord_sequence : ChordSequenceStatement := by
  intro α ν τ hα0 hα1 hν0 hντ hτα hτ6
  refine ⟨7, le_rfl, ?_⟩
  intro L hL hL7 R _hloop hExp hdeg _hcyc a b W hW
  let B : Finset (Fin L) := W ∪ W.image (cycSucc hL)
  have hB_card : (B.card : ℝ) ≤ (ν / 4) * (L : ℝ) := by
    have h1 : B.card ≤ W.card + (W.image (cycSucc hL)).card := Finset.card_union_le _ _
    have h2 : (W.image (cycSucc hL)).card ≤ W.card := Finset.card_image_le
    have h3 : (B.card : ℝ) ≤ 2 * (W.card : ℝ) := by
      have : B.card ≤ 2 * W.card := by omega
      exact_mod_cast this
    linarith
  have hB_iff : ∀ x : Fin L, x ∉ B → x ∉ W ∧ cycPred hL x ∉ W := by
    intro x hx
    simp only [B, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hx
    refine ⟨hx.1, ?_⟩
    intro hpx
    exact hx.2 (cycPred hL x) hpx (cycSucc_cycPred hL x)
  let S : ℕ → Finset (Fin L) := reachSet hL R ν a B
  -- Every vertex in S k is reachable from a by a chord sequence of length k + 1 avoiding B
  have hReach : ∀ k : ℕ, ∀ x ∈ S k,
      ∃ v : Fin (k + 2) → Fin L,
        IsChordSequence hL R a x (k + 1) v ∧
        (∀ j : Fin (k + 2), 1 ≤ j.1 → v j ∉ B) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [S, reachSet, Finset.mem_sdiff, outNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      let v : Fin 2 → Fin L := fun j => if j.1 = 0 then a else x
      refine ⟨v, ?_, ?_⟩
      · refine ⟨by simp [v], by simp [v], ?_⟩
        intro j
        have hj0 : j.1 = 0 := by omega
        simp [v, hj0, hx.1]
      · intro j hj1
        have hne : j.1 ≠ 0 := by omega
        simp [v, hne, hx.2]
    | succ k ih =>
      intro y hy
      simp only [S, reachSet, Finset.mem_sdiff] at hy
      have hy_rob : y ∈ robustOutNbrs (ν / 2) R ((S k).image (cycPred hL)) := hy.1
      have hy_notB : y ∉ B := hy.2
      simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.card_fin] at hy_rob
      have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      have hcard_pos : 0 < (inNbrs R y ∩ (S k).image (cycPred hL)).card := by
        by_contra hc
        push_neg at hc
        have hc0 : (inNbrs R y ∩ (S k).image (cycPred hL)).card = 0 := Nat.eq_zero_of_le_zero hc
        rw [hc0] at hy_rob
        simp only [Nat.cast_zero] at hy_rob
        have : (0 : ℝ) < (ν / 2) * (L : ℝ) := by positivity
        linarith
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard_pos
      rw [Finset.mem_inter] at hu
      have huy : (u, y) ∈ R := by
        simpa [inNbrs] using hu.1
      obtain ⟨x, hxSk, hxu⟩ := Finset.mem_image.mp hu.2
      rw [← hxu] at huy
      obtain ⟨v, hv, havoid⟩ := ih x hxSk
      obtain ⟨w, hw, _, hw_all⟩ := extend_chord_sequence hL R a x y (k + 1) v B hv havoid huy
      exact ⟨w, hw, hw_all hy_notB⟩
  -- Size of S 0 is at least 2 * τ * L
  have hS0_card : 2 * τ * (L : ℝ) ≤ ((S 0).card : ℝ) := by
    have hout : (α / 2) * (L : ℝ) ≤ ((outNbrs R (cycPred hL a)).card : ℝ) := by
      rw [card_outNbrs]
      exact (hdeg (cycPred hL a)).1
    have hsdiff := card_sdiff_ge_real (outNbrs R (cycPred hL a)) B
    have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have : 2 * τ * (L : ℝ) ≤ (α / 2) * (L : ℝ) - (ν / 4) * (L : ℝ) := by nlinarith
    have hS0_eq : S 0 = outNbrs R (cycPred hL a) \ B := rfl
    rw [hS0_eq]
    linarith
  -- Find k ≤ ⌊4 / ν⌋ + 1 such that (1 - 2 * τ) * L < (S k).card
  let K : ℕ := Nat.floor (4 / ν) + 1
  have hex_k : ∃ k : ℕ, k ≤ K ∧ (1 - 2 * τ) * (L : ℝ) < ((S k).card : ℝ) := by
    by_contra hno
    push_neg at hno
    have hgrow : ∀ k : ℕ, k ≤ K →
        2 * τ * (L : ℝ) + (k : ℝ) * (ν / 4) * (L : ℝ) ≤ ((S k).card : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa using hS0_card
      | succ k ih =>
        intro hk
        have hk_le : k ≤ K := by omega
        have hSk_lo : 2 * τ * (L : ℝ) ≤ ((S k).card : ℝ) := by
          have := ih hk_le
          have : (0 : ℝ) ≤ (k : ℝ) * (ν / 4) * (L : ℝ) := by positivity
          linarith
        have hSk_hi : ((S k).card : ℝ) ≤ (1 - 2 * τ) * (L : ℝ) := hno k hk_le
        let P := (S k).image (cycPred hL)
        have hP_card : P.card = (S k).card :=
          Finset.card_image_of_injective _ (cycPred_injective hL)
        have hexp_step := hExp.2.2 P
          (by rw [Fintype.card_fin, hP_card]; exact hSk_lo)
          (by rw [Fintype.card_fin, hP_card]; exact hSk_hi)
        rw [Fintype.card_fin, hP_card] at hexp_step
        have hsdiff := card_sdiff_ge_real (robustOutNbrs (ν / 2) R P) B
        have hSk1_eq : S (k + 1) = robustOutNbrs (ν / 2) R P \ B := rfl
        rw [hSk1_eq]
        have hih := ih hk_le
        push_cast
        linarith
    have hK_lb := hgrow K le_rfl
    have hK_ub : ((S K).card : ℝ) ≤ (L : ℝ) := by
      have : (S K).card ≤ Fintype.card (Fin L) := Finset.card_le_univ _
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hfloor : 4 / ν < (K : ℝ) := by
      simpa [K] using Nat.lt_floor_add_one (4 / ν)
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hK_mul : (L : ℝ) < (K : ℝ) * (ν / 4) * (L : ℝ) := by
      have h1 : (1 : ℝ) < (K : ℝ) * (ν / 4) := by
        have h2 : (4 / ν) * (ν / 4) = 1 := by field_simp
        nlinarith
      nlinarith
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hν0 hντ
    have hτ_pos : (0 : ℝ) < 2 * τ * (L : ℝ) := by positivity
    linarith
  obtain ⟨k, hkK, hSk_big⟩ := hex_k
  -- Pigeonhole: (S k).image (cycPred hL) intersects inNbrs R b
  have hinter : (((S k).image (cycPred hL)) ∩ inNbrs R b).Nonempty := by
    have hP_card : ((S k).image (cycPred hL)).card = (S k).card :=
      Finset.card_image_of_injective _ (cycPred_injective hL)
    have hin_card : (α / 2) * (L : ℝ) ≤ ((inNbrs R b).card : ℝ) := by
      rw [card_inNbrs]
      exact (hdeg b).2
    have hsum_gt : (L : ℝ) < (((S k).image (cycPred hL)).card : ℝ) + ((inNbrs R b).card : ℝ) := by
      rw [hP_card]
      have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      nlinarith
    have hunion_le : ((((S k).image (cycPred hL)) ∪ inNbrs R b).card : ℝ) ≤ (L : ℝ) := by
      have : (((S k).image (cycPred hL)) ∪ inNbrs R b).card ≤ Fintype.card (Fin L) :=
        Finset.card_le_univ _
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hinc_exc :
        ((((S k).image (cycPred hL)) ∪ inNbrs R b).card : ℝ) +
        ((((S k).image (cycPred hL)) ∩ inNbrs R b).card : ℝ) =
        (((S k).image (cycPred hL)).card : ℝ) + ((inNbrs R b).card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter ((S k).image (cycPred hL)) (inNbrs R b)
    have hcard_pos : 0 < (((S k).image (cycPred hL)) ∩ inNbrs R b).card := by
      by_contra hc
      push_neg at hc
      have hc0 : (((S k).image (cycPred hL)) ∩ inNbrs R b).card = 0 := Nat.eq_zero_of_le_zero hc
      rw [hc0] at hinc_exc
      simp only [Nat.cast_zero, add_zero] at hinc_exc
      linarith
    exact Finset.card_pos.mp hcard_pos
  obtain ⟨u, hu⟩ := hinter
  rw [Finset.mem_inter] at hu
  obtain ⟨x, hxSk, hxu⟩ := Finset.mem_image.mp hu.1
  have hub : (cycPred hL x, b) ∈ R := by
    rw [hxu]
    simpa [inNbrs] using hu.2
  obtain ⟨v, hv, havoid⟩ := hReach k x hxSk
  obtain ⟨w, hw, hw_int, _⟩ := extend_chord_sequence hL R a x b (k + 1) v B hv havoid hub
  refine ⟨k + 2, w, hw, ?_, ?_⟩
  · have hk_le_real : (k : ℝ) ≤ (Nat.floor (4 / ν) : ℝ) + 1 := by
      have : k ≤ Nat.floor (4 / ν) + 1 := hkK
      exact_mod_cast this
    have hfloor_le : (Nat.floor (4 / ν) : ℝ) ≤ 4 / ν :=
      Nat.floor_le (by positivity)
    have hν_le : ν ≤ 1 / 6 := le_trans hντ hτ6
    have hdiv : (3 : ℝ) ≤ 2 / ν := by
      rw [le_div_iff₀ hν0]
      linarith
    have hsum_div : (4 : ℝ) / ν + 2 / ν = 6 / ν := by ring
    push_cast
    linarith
  · intro j hj1 hjt
    exact hB_iff (w j) (hw_int j hj1 hjt)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Seq
