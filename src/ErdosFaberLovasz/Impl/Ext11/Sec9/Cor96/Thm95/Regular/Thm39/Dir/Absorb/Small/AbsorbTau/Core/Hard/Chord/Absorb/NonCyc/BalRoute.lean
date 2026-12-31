import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbChordAux

/-!
# Greedy cluster-imbalance routing via `ChordSequenceStatement`

Given an integer demand vector `b0 : Fin L → ℤ` with `∑ c, b0 c = 0`, small total positive
mass `∑ (b0 c).toNat ≤ 2 ε L m`, and bounded per-cluster demand `|b0 c| ≤ (d / 200) m + 1`,
routes `b0` into a list of arcs `edges` in `R` with exact cluster imbalance cancellation and
bounded per-cluster total incidence `≤ (d / 50) m + 2`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux

section BalRoute

lemma cycPred_cycSucc {L : ℕ} (hL : 0 < L) (c : Fin L) : cycPred hL (cycSucc hL c) = c := by
  ext; simp only [cycPred, cycSucc]
  have hc := c.2
  by_cases h : c.1 + 1 < L
  · rw [Nat.mod_eq_of_lt h, show c.1 + 1 + L - 1 = c.1 + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hc]
  · have hEq : c.1 + 1 = L := by omega
    rw [hEq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

lemma cycSucc_cycPred {L : ℕ} (hL : 0 < L) (c : Fin L) : cycSucc hL (cycPred hL c) = c := by
  ext; simp only [cycPred, cycSucc]
  have hc := c.2
  by_cases h : c.1 = 0
  · have h1 : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h, zero_add, h1, show L - 1 + 1 = L by omega, Nat.mod_self]
  · have h1 : (c.1 + L - 1) % L = c.1 - 1 := by
      rw [show c.1 + L - 1 = (c.1 - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show c.1 - 1 + 1 = c.1 by omega, Nat.mod_eq_of_lt hc]

lemma cycSucc_inj {L : ℕ} (hL : 0 < L) {a b : Fin L} (h : cycSucc hL a = cycSucc hL b) : a = b := by
  have := congrArg (cycPred hL) h
  rwa [cycPred_cycSucc, cycPred_cycSucc] at this

private def seqEdges {L : ℕ} (hL : 0 < L) (t : ℕ) (v : Fin (t + 1) → Fin L) :
    List (Fin L × Fin L) :=
  (List.finRange t).map (fun k =>
    (cycPred hL (v ⟨k.1, Nat.lt_succ_of_lt k.2⟩), v ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩))

private lemma seqEdges_telescope {L : ℕ} (hL : 0 < L) (t : ℕ) (v : Fin (t + 1) → Fin L) (c : Fin L) :
    ((seqEdges hL t v).countP (fun p => decide (p.1 = c)) : ℤ) -
    ((seqEdges hL t v).countP (fun p => decide (p.2 = cycSucc hL c)) : ℤ) =
    (if cycPred hL (v ⟨0, Nat.succ_pos t⟩) = c then 1 else 0) -
    (if cycPred hL (v ⟨t, Nat.lt_succ_self t⟩) = c then 1 else 0) := by
  induction t with
  | zero =>
    simp [seqEdges]
  | succ t ih =>
    let v' : Fin (t + 1) → Fin L := fun j => v ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
    have hcons : seqEdges hL (t + 1) v =
        (cycPred hL (v ⟨0, Nat.succ_pos _⟩), v ⟨1, by omega⟩) :: seqEdges hL t v' := by
      unfold seqEdges
      rw [List.finRange_succ, List.map_cons, List.map_map]
      rfl
    rw [hcons, List.countP_cons, List.countP_cons]
    have hih := ih v'
    have hiff : v ⟨1, by omega⟩ = cycSucc hL c ↔ cycPred hL (v' ⟨0, Nat.succ_pos t⟩) = c := by
      constructor
      · intro h; simp only [v']; rw [h, cycPred_cycSucc]
      · intro h; simp only [v'] at h; rw [← h, cycSucc_cycPred]
    have hlast : v' ⟨t, Nat.lt_succ_self t⟩ = v ⟨t + 1, Nat.lt_succ_self (t + 1)⟩ := rfl
    rw [hlast] at hih
    by_cases h0 : cycPred hL (v ⟨0, Nat.succ_pos (t + 1)⟩) = c <;>
    by_cases h1 : cycPred hL (v' ⟨0, Nat.succ_pos t⟩) = c <;>
    simp only [h0, h1, hiff.2, decide_true, decide_false, ↓reduceIte] at hih ⊢
    · push_cast; linarith
    · have h1' : v ⟨1, by omega⟩ ≠ cycSucc hL c := fun h => h1 (hiff.1 h)
      simp only [h1', decide_false, ↓reduceIte]; push_cast; linarith
    · push_cast; linarith
    · have h1' : v ⟨1, by omega⟩ ≠ cycSucc hL c := fun h => h1 (hiff.1 h)
      simp only [h1', decide_false, ↓reduceIte]; push_cast; linarith

private lemma seqEdges_avoid_bounds {L : ℕ} (hL : 0 < L) (t : ℕ) (v : Fin (t + 1) → Fin L)
    (W : Finset (Fin L))
    (havoid : ∀ j : Fin (t + 1), 1 ≤ j.1 → j.1 < t → v j ∉ W ∧ cycPred hL (v j) ∉ W)
    {c : Fin L} (hcW : c ∈ W) :
    (seqEdges hL t v).countP (fun p => decide (p.1 = c)) ≤
      (if cycPred hL (v ⟨0, Nat.succ_pos t⟩) = c then 1 else 0) ∧
    (seqEdges hL t v).countP (fun p => decide (p.2 = c)) ≤
      (if v ⟨t, Nat.lt_succ_self t⟩ = c then 1 else 0) := by
  cases t with
  | zero => simp [seqEdges]
  | succ t =>
    constructor
    · unfold seqEdges
      rw [List.finRange_succ, List.map_cons, List.countP_cons]
      have hrest : ((List.finRange t).map (Fin.succ) |>.map (fun k : Fin (t + 1) =>
          (cycPred hL (v ⟨k.1, Nat.lt_succ_of_lt k.2⟩), v ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩))).countP
          (fun p => decide (p.1 = c)) = 0 := by
        rw [List.countP_eq_zero]
        intro p hp
        rw [List.map_map, List.mem_map] at hp
        obtain ⟨k, _, rfl⟩ := hp
        simp only [Function.comp_apply, Fin.val_succ, decide_eq_true_eq]
        intro heq
        have hav := (havoid ⟨k.1 + 1, by have := k.2; omega⟩ (by dsimp only; omega)
          (by dsimp only; have := k.2; omega)).2
        exact hav (heq ▸ hcW)
      rw [hrest, zero_add]
      by_cases h : cycPred hL (v ⟨0, Nat.succ_pos (t + 1)⟩) = c <;> simp [h]
    · unfold seqEdges
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.countP_append,
          List.countP_singleton]
      have hinit : ((List.finRange t).map (Fin.castSucc) |>.map (fun k : Fin (t + 1) =>
          (cycPred hL (v ⟨k.1, Nat.lt_succ_of_lt k.2⟩), v ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩))).countP
          (fun p => decide (p.2 = c)) = 0 := by
        rw [List.countP_eq_zero]
        intro p hp
        rw [List.map_map, List.mem_map] at hp
        obtain ⟨k, _, rfl⟩ := hp
        simp only [Function.comp_apply, Fin.coe_castSucc, decide_eq_true_eq]
        intro heq
        have hav := (havoid ⟨k.1 + 1, by have := k.2; omega⟩ (by dsimp only; omega)
          (by dsimp only; have := k.2; omega)).1
        exact hav (heq ▸ hcW)
      rw [hinit, zero_add]
      by_cases h : v ⟨t + 1, Nat.lt_succ_self (t + 1)⟩ = c <;> simp [h]

/-- Route a zero-sum integer cluster demand `b0 : Fin L → ℤ` into a list of arcs in `R`
with exact cluster balance and bounded per-cluster incidence. -/
theorem route_cluster_imbalance {L m : ℕ} (hL : 0 < L)
    (R : Finset (Fin L × Fin L)) (ν d ε : ℝ) (hν : 0 < ν) (hd0 : 0 < d)
    (hcs : ∀ a b : Fin L, ∀ W : Finset (Fin L), (W.card : ℝ) ≤ (ν / 8) * (L : ℝ) →
      ∃ (t : ℕ) (v : Fin (t + 1) → Fin L),
        IsChordSequence hL R a b t v ∧ (t : ℝ) ≤ 6 / ν ∧
        (∀ j : Fin (t + 1), 1 ≤ j.1 → j.1 < t → v j ∉ W ∧ cycPred hL (v j) ∉ W))
    (b0 : Fin L → ℤ)
    (hb0_sum : ∑ c : Fin L, b0 c = 0)
    (hb0_pos_sum : (∑ c : Fin L, (b0 c).toNat : ℝ) ≤ 2 * ε * (L : ℝ) * (m : ℝ))
    (hb0_abs : ∀ c : Fin L, ((b0 c).natAbs : ℝ) ≤ (d / 200) * (m : ℝ) + 1)
    (hMw_ge : (d / 400) * (m : ℝ) ≤ (Nat.floor ((d / 200) * (m : ℝ)) : ℝ))
    (hε_route : 76800 * ε ≤ d * ν ^ 2)
    (hstep_m : (12 / ν : ℝ) + 1 ≤ (d / 200) * (m : ℝ)) (hm : 0 < m) :
    ∃ edges : List (Fin L × Fin L),
      (∀ p ∈ edges, p ∈ R) ∧
      (∀ c : Fin L,
        (edges.countP (fun p => decide (p.1 = c)) : ℤ) -
        (edges.countP (fun p => decide (p.2 = cycSucc hL c)) : ℤ) = b0 c) ∧
      (∀ c : Fin L,
        (edges.countP (fun p => decide (p.1 = c)) +
         edges.countP (fun p => decide (p.2 = c)) : ℝ) ≤ (d / 50) * (m : ℝ) + 2) := by
  set Mw : ℕ := Nat.floor ((d / 200) * (m : ℝ))
  set S0 : ℕ := ∑ c : Fin L, (b0 c).toNat
  set Cstep : ℕ := Nat.ceil (12 / ν)
  have hstep_nat : (Cstep : ℝ) ≤ (d / 200) * (m : ℝ) := by
    have hlt : (Cstep : ℝ) < (12 / ν) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  -- Induction on remaining positive mass `K` of `b_rem`.
  have hroute : ∀ (K : ℕ) (b : Fin L → ℤ) (edges : List (Fin L × Fin L)),
      ∑ c : Fin L, b c = 0 →
      ∑ c : Fin L, (b c).toNat = K →
      (∀ p ∈ edges, p ∈ R) →
      (edges.length : ℝ) ≤ ((S0 - K : ℕ) : ℝ) * (6 / ν) →
      K ≤ S0 →
      (∀ c : Fin L,
        (edges.countP (fun p => decide (p.1 = c)) : ℤ) -
        (edges.countP (fun p => decide (p.2 = cycSucc hL c)) : ℤ) + b c = b0 c) →
      (∀ c : Fin L,
        (b c).toNat ≤ (b0 c).toNat ∧ (-b c).toNat ≤ (-b0 c).toNat) →
      (∀ c : Fin L,
        edges.countP (fun p => decide (p.1 = c)) + edges.countP (fun p => decide (p.2 = c)) ≤
        Mw + Cstep + ((b0 c).toNat - (b c).toNat) +
          ((-b0 (cycPred hL c)).toNat - (-b (cycPred hL c)).toNat)) →
      ∃ edges' : List (Fin L × Fin L),
        (∀ p ∈ edges', p ∈ R) ∧
        (∀ c : Fin L,
          (edges'.countP (fun p => decide (p.1 = c)) : ℤ) -
          (edges'.countP (fun p => decide (p.2 = cycSucc hL c)) : ℤ) = b0 c) ∧
        (∀ c : Fin L,
          edges'.countP (fun p => decide (p.1 = c)) + edges'.countP (fun p => decide (p.2 = c)) ≤
          Mw + Cstep + (b0 c).toNat + (-b0 (cycPred hL c)).toNat) := by
    intro K
    induction K with
    | zero =>
      intro b edges hbsum hK hR _ _ hbal _ hdeg
      have hb_zero : ∀ c : Fin L, b c = 0 := by
        have hpos0 : ∀ c : Fin L, (b c).toNat = 0 := fun c =>
          Nat.eq_zero_of_le_zero (hK ▸ Finset.single_le_sum (f := fun x => (b x).toNat)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))
        have hle0 : ∀ c : Fin L, b c ≤ 0 := fun c => by have := hpos0 c; omega
        intro c
        by_contra hne
        have hlt : b c < 0 := lt_of_le_of_ne (hle0 c) hne
        have hsum_neg : ∑ x : Fin L, b x < 0 := by
          have := Finset.sum_lt_sum (f := b) (g := fun _ => (0 : ℤ))
            (fun x _ => hle0 x) ⟨c, Finset.mem_univ c, hlt⟩
          simpa using this
        omega
      refine ⟨edges, hR, fun c => by simpa [hb_zero c] using hbal c, fun c => ?_⟩
      have := hdeg c
      simp [hb_zero c, hb_zero (cycPred hL c)] at this
      exact this
    | succ K ih =>
      intro b edges hbsum hK hR hlen hKS0 hbal hmono hdeg
      -- Pick `c0` with `b c0 > 0` and `c1` with `b c1 < 0`.
      have hex_pos : ∃ c0 : Fin L, 0 < b c0 := by
        by_contra hall; push_neg at hall
        have h0 : ∑ c : Fin L, (b c).toNat = 0 := Finset.sum_eq_zero fun c _ => by
          have := hall c; omega
        omega
      obtain ⟨c0, hc0⟩ := hex_pos
      have hex_neg : ∃ c1 : Fin L, b c1 < 0 := by
        by_contra hall; push_neg at hall
        have hsum_pos : 0 < ∑ c : Fin L, b c := by
          have := Finset.sum_lt_sum (f := fun _ => (0 : ℤ)) (g := b)
            (fun c _ => hall c) ⟨c0, Finset.mem_univ c0, hc0⟩
          simpa using this
        omega
      obtain ⟨c1, hc1⟩ := hex_neg
      have hc01 : c0 ≠ c1 := fun h => by subst h; omega
      -- Forbidden clusters `W` with accumulated incidence `≥ Mw`.
      let degE : Fin L → ℕ := fun c =>
        edges.countP (fun p => decide (p.1 = c)) + edges.countP (fun p => decide (p.2 = c))
      let W : Finset (Fin L) := Finset.univ.filter (fun c : Fin L => Mw ≤ degE c)
      have hW_card : (W.card : ℝ) ≤ (ν / 8) * (L : ℝ) := by
        have hsum_deg : ∑ c : Fin L, degE c = 2 * edges.length := by
          have h1 : ∀ l : List (Fin L × Fin L),
              ∑ c : Fin L, l.countP (fun p => decide (p.1 = c)) = l.length := by
            intro l; induction l with
            | nil => simp
            | cons p rest ihr =>
              simp only [List.countP_cons, Finset.sum_add_distrib, ihr, List.length_cons]
              have h1' : ∑ c : Fin L, (if decide (p.1 = c) = true then 1 else 0) = 1 := by simp
              omega
          have h2 : ∀ l : List (Fin L × Fin L),
              ∑ c : Fin L, l.countP (fun p => decide (p.2 = c)) = l.length := by
            intro l; induction l with
            | nil => simp
            | cons p rest ihr =>
              simp only [List.countP_cons, Finset.sum_add_distrib, ihr, List.length_cons]
              have h2' : ∑ c : Fin L, (if decide (p.2 = c) = true then 1 else 0) = 1 := by simp
              omega
          simp only [degE, Finset.sum_add_distrib, h1 edges, h2 edges]; omega
        have hmarkov : W.card * Mw ≤ 2 * edges.length := by
          calc W.card * Mw = ∑ _c ∈ W, Mw := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ c ∈ W, degE c := Finset.sum_le_sum fun c hc => (Finset.mem_filter.1 hc).2
            _ ≤ ∑ c : Fin L, degE c := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            _ = 2 * edges.length := hsum_deg
        have hSK_le : ((S0 - (K + 1) : ℕ) : ℝ) ≤ (S0 : ℝ) := by exact_mod_cast Nat.sub_le S0 (K + 1)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hdm_pos : (0 : ℝ) < (d / 400) * (m : ℝ) := by positivity
        have hS0_r : (S0 : ℝ) ≤ 2 * ε * (L : ℝ) * (m : ℝ) := by simpa [S0] using hb0_pos_sum
        have h1 : (W.card : ℝ) * ((d / 400) * (m : ℝ)) ≤ (24 / ν) * ε * (L : ℝ) * (m : ℝ) := by
          calc (W.card : ℝ) * ((d / 400) * (m : ℝ))
              ≤ (W.card : ℝ) * (Mw : ℝ) := mul_le_mul_of_nonneg_left hMw_ge (by positivity)
            _ ≤ 2 * (edges.length : ℝ) := by exact_mod_cast hmarkov
            _ ≤ 2 * (((S0 - (K + 1) : ℕ) : ℝ) * (6 / ν)) := by linarith
            _ ≤ 2 * ((S0 : ℝ) * (6 / ν)) := by
                have : (0 : ℝ) ≤ 6 / ν := by positivity
                nlinarith
            _ ≤ 2 * ((2 * ε * (L : ℝ) * (m : ℝ)) * (6 / ν)) := by
                have : (0 : ℝ) ≤ 6 / ν := by positivity
                nlinarith
            _ = (24 / ν) * ε * (L : ℝ) * (m : ℝ) := by ring
        have h2 : (24 / ν) * ε * (L : ℝ) * (m : ℝ) ≤ ((ν / 8) * (L : ℝ)) * ((d / 400) * (m : ℝ)) := by
          have hε' : (24 / ν) * ε ≤ (ν / 8) * (d / 400) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hν]
            linarith
          have hmul := mul_le_mul_of_nonneg_right hε' (show (0 : ℝ) ≤ (L : ℝ) * (m : ℝ) by positivity)
          linarith
        exact le_of_mul_le_mul_right (le_trans h1 h2) hdm_pos
      obtain ⟨t, v, hseq, ht_le, havoid⟩ := hcs (cycSucc hL c0) (cycSucc hL c1) W hW_card
      let addE := seqEdges hL t v
      let edges' := addE ++ edges
      let b' : Fin L → ℤ := fun c =>
        b c - (if c = c0 then 1 else 0) + (if c = c1 then 1 else 0)
      have hb'_sum : ∑ c : Fin L, b' c = 0 := by
        simp only [b', Finset.sum_add_distrib, Finset.sum_sub_distrib, hbsum,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; omega
      have hb'_K : ∑ c : Fin L, (b' c).toNat = K := by
        have hpoint : ∀ c : Fin L, (b' c).toNat + (if c = c0 then 1 else 0) = (b c).toNat := by
          intro c
          by_cases h0 : c = c0
          · subst h0; simp only [b', ↓reduceIte, hc01]; omega
          · by_cases h1 : c = c1
            · subst h1; simp only [b', h0, ↓reduceIte]; omega
            · simp [b', h0, h1]
        have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun c _ => hpoint c)
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hK] at hsum
        omega
      have hR' : ∀ p ∈ edges', p ∈ R := by
        intro p hp; rcases List.mem_append.1 hp with hp1 | hp2
        · unfold addE seqEdges at hp1
          obtain ⟨k, _, rfl⟩ := List.mem_map.1 hp1
          exact hseq.edges k
        · exact hR p hp2
      have hlen' : (edges'.length : ℝ) ≤ ((S0 - K : ℕ) : ℝ) * (6 / ν) := by
        rw [List.length_append, Nat.cast_add]
        have hadd_len : addE.length = t := by simp [addE, seqEdges]
        have hsub : S0 - K = S0 - (K + 1) + 1 := by omega
        rw [hadd_len, hsub, Nat.cast_add, Nat.cast_one]
        linarith
      have hbal' : ∀ c : Fin L,
          (edges'.countP (fun p => decide (p.1 = c)) : ℤ) -
          (edges'.countP (fun p => decide (p.2 = cycSucc hL c)) : ℤ) + b' c = b0 c := by
        intro c
        simp only [edges', List.countP_append, Nat.cast_add]
        have htel := seqEdges_telescope hL t v c
        rw [hseq.start, hseq.finish, cycPred_cycSucc, cycPred_cycSucc] at htel
        have htel' : (addE.countP (fun p => decide (p.1 = c)) : ℤ) -
            (addE.countP (fun p => decide (p.2 = cycSucc hL c)) : ℤ) =
            (if c = c0 then 1 else 0) - (if c = c1 then 1 else 0) := by
          simpa only [addE, eq_comm (a := c0), eq_comm (a := c1)] using htel
        have hbc := hbal c
        dsimp only [b']
        linarith
      have hmono' : ∀ c : Fin L, (b' c).toNat ≤ (b0 c).toNat ∧ (-b' c).toNat ≤ (-b0 c).toNat := by
        intro c; have hm := hmono c
        dsimp only [b']
        by_cases h0 : c = c0
        · subst h0; rw [if_pos rfl, if_neg hc01]; omega
        · by_cases h1 : c = c1
          · subst h1; rw [if_neg h0, if_pos rfl]; omega
          · rw [if_neg h0, if_neg h1]; omega
      have hdeg' : ∀ c : Fin L,
          edges'.countP (fun p => decide (p.1 = c)) + edges'.countP (fun p => decide (p.2 = c)) ≤
          Mw + Cstep + ((b0 c).toNat - (b' c).toNat) +
            ((-b0 (cycPred hL c)).toNat - (-b' (cycPred hL c)).toNat) := by
        intro c
        simp only [edges', List.countP_append]
        have hadd_le : addE.countP (fun p => decide (p.1 = c)) + addE.countP (fun p => decide (p.2 = c)) ≤ Cstep := by
          have h1 : addE.countP (fun p => decide (p.1 = c)) ≤ t := by
            calc addE.countP (fun p => decide (p.1 = c)) ≤ addE.length := List.countP_le_length _
              _ = t := by simp [addE, seqEdges]
          have h2 : addE.countP (fun p => decide (p.2 = c)) ≤ t := by
            calc addE.countP (fun p => decide (p.2 = c)) ≤ addE.length := List.countP_le_length _
              _ = t := by simp [addE, seqEdges]
          have h2t : ((2 * t : ℕ) : ℝ) ≤ (Cstep : ℝ) := by
            have hceil : (12 / ν : ℝ) ≤ (Cstep : ℝ) := Nat.le_ceil _
            have h26 : 2 * (6 / ν) = 12 / ν := by ring
            have : (2 * t : ℝ) ≤ 12 / ν := by linarith
            push_cast; linarith
          have h2t_nat : 2 * t ≤ Cstep := by exact_mod_cast h2t
          omega
        by_cases hcW : c ∈ W
        · have hav := seqEdges_avoid_bounds hL t v W havoid hcW
          rw [hseq.start, hseq.finish, cycPred_cycSucc] at hav
          have hold := hdeg c
          have hm1 := hmono c
          have hm2 := hmono (cycPred hL c)
          have hb'_c : (b0 c).toNat - (b' c).toNat =
              ((b0 c).toNat - (b c).toNat) + (if c0 = c then 1 else 0) := by
            have hbc_val : b' c = b c - (if c = c0 then 1 else 0) + (if c = c1 then 1 else 0) := rfl
            rw [hbc_val]
            by_cases h0 : c0 = c
            · have h0' : c = c0 := h0.symm
              have h1' : c ≠ c1 := fun h => hc01 (h0.trans h)
              have hc0' : 0 < b c := h0 ▸ hc0
              rw [if_pos h0', if_neg h1', if_pos h0]
              have hle := hm1.1
              clear * - hle hc0'; omega
            · have h0' : c ≠ c0 := fun h => h0 h.symm
              rw [if_neg h0', if_neg h0]
              by_cases h1 : c = c1
              · have hc1' : b c < 0 := h1 ▸ hc1
                rw [if_pos h1]
                clear * - hc1'; omega
              · rw [if_neg h1]; simp
          have hb'_p : (-b0 (cycPred hL c)).toNat - (-b' (cycPred hL c)).toNat =
              ((-b0 (cycPred hL c)).toNat - (-b (cycPred hL c)).toNat) +
              (if cycSucc hL c1 = c then 1 else 0) := by
            set pc := cycPred hL c
            have hbp_val : b' pc = b pc - (if pc = c0 then 1 else 0) + (if pc = c1 then 1 else 0) := rfl
            rw [hbp_val]
            by_cases h1 : cycSucc hL c1 = c
            · have hp1 : pc = c1 := by change cycPred hL c = c1; rw [← h1, cycPred_cycSucc]
              have hp0 : pc ≠ c0 := fun h => hc01 (h.symm.trans hp1)
              have hc1' : b pc < 0 := hp1 ▸ hc1
              rw [if_pos h1, if_neg hp0, if_pos hp1]
              have hle := hm2.2
              clear * - hle hc1'; omega
            · have hp1 : pc ≠ c1 := fun h => h1 (by rw [← h]; exact cycSucc_cycPred hL c)
              rw [if_neg h1, if_neg hp1]
              by_cases hp0 : pc = c0
              · have hc0' : 0 < b pc := hp0 ▸ hc0
                rw [if_pos hp0]
                clear * - hc0'; omega
              · rw [if_neg hp0]; simp
          have hav1 : addE.countP (fun p => decide (p.1 = c)) ≤ (if c0 = c then 1 else 0) := hav.1
          have hav2 : addE.countP (fun p => decide (p.2 = c)) ≤ (if cycSucc hL c1 = c then 1 else 0) := hav.2
          rw [hb'_c, hb'_p]
          clear * - hold hav1 hav2; omega
        · have hlt : degE c < Mw := by
            by_contra hge; push_neg at hge
            exact hcW (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
          have : degE c = edges.countP (fun p => decide (p.1 = c)) + edges.countP (fun p => decide (p.2 = c)) := rfl
          omega
      exact ih b' edges' hb'_sum hb'_K hR' hlen' (by omega) hbal' hmono' hdeg'
  obtain ⟨edges, hR, hbal, hdeg⟩ := hroute S0 b0 [] hb0_sum rfl (by simp)
    (by simp) le_rfl (fun c => by simp) (fun c => ⟨le_rfl, le_rfl⟩) (fun c => by simp)
  refine ⟨edges, hR, hbal, fun c => ?_⟩
  have h1 : (edges.countP (fun p => decide (p.1 = c)) + edges.countP (fun p => decide (p.2 = c)) : ℝ) ≤
      (Mw : ℝ) + (Cstep : ℝ) + ((b0 c).toNat : ℝ) + ((-b0 (cycPred hL c)).toNat : ℝ) := by
    exact_mod_cast hdeg c
  have hMw_le : (Mw : ℝ) ≤ (d / 200) * (m : ℝ) := Nat.floor_le (by positivity)
  have hb1 : ((b0 c).toNat : ℝ) ≤ (d / 200) * (m : ℝ) + 1 := by
    have : (b0 c).toNat ≤ (b0 c).natAbs := by omega
    exact le_trans (by exact_mod_cast this) (hb0_abs c)
  have hb2 : ((-b0 (cycPred hL c)).toNat : ℝ) ≤ (d / 200) * (m : ℝ) + 1 := by
    have : (-b0 (cycPred hL c)).toNat ≤ (b0 (cycPred hL c)).natAbs := by omega
    exact le_trans (by exact_mod_cast this) (hb0_abs (cycPred hL c))
  linarith

end BalRoute

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc
