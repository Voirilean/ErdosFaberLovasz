import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc.BalRoute
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb.Helpers

/-!
# Lemma 8.3 (Part 1): Chord-sequence imbalance routing and greedy `BrPE` matching embedding

Routes a zero-sum cluster imbalance `b0 : Fin L → ℤ` into a list of arcs in `R` with small
per-cluster multiplicity, then greedily embeds that list as a vertex-disjoint matching
inside `BrPE \ U_br` using only the 24 mid-styles `J_mid`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc

section MidRoute

private def seqEdgesPg {L : ℕ} (hL : 0 < L) (t : ℕ) (v : Fin (t + 1) → Fin L) :
    List (Fin L × Fin L) :=
  (List.finRange t).map (fun k =>
    (cycPred hL (v ⟨k.1, Nat.lt_succ_of_lt k.2⟩), v ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩))

private lemma seqEdgesPg_telescope {L : ℕ} (hL : 0 < L) (t : ℕ) (v : Fin (t + 1) → Fin L) (c : Fin L) :
    ((seqEdgesPg hL t v).countP (fun p => decide (p.1 = c)) : ℤ) -
    ((seqEdgesPg hL t v).countP (fun p => decide (p.2 = cycSucc hL c)) : ℤ) =
    (if cycPred hL (v ⟨0, Nat.succ_pos t⟩) = c then 1 else 0) -
    (if cycPred hL (v ⟨t, Nat.lt_succ_self t⟩) = c then 1 else 0) := by
  induction t with
  | zero => simp [seqEdgesPg]
  | succ t ih =>
    let v' : Fin (t + 1) → Fin L := fun j => v ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
    have hcons : seqEdgesPg hL (t + 1) v =
        (cycPred hL (v ⟨0, Nat.succ_pos _⟩), v ⟨1, by omega⟩) :: seqEdgesPg hL t v' := by
      unfold seqEdgesPg; rw [List.finRange_succ, List.map_cons, List.map_map]; rfl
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

private lemma seqEdgesPg_avoid {L : ℕ} (hL : 0 < L) (t : ℕ) (v : Fin (t + 1) → Fin L)
    (W : Finset (Fin L))
    (havoid : ∀ j : Fin (t + 1), 1 ≤ j.1 → j.1 < t → v j ∉ W ∧ cycPred hL (v j) ∉ W)
    {c : Fin L} (hcW : c ∈ W) :
    (seqEdgesPg hL t v).countP (fun p => decide (p.1 = c)) ≤
      (if cycPred hL (v ⟨0, Nat.succ_pos t⟩) = c then 1 else 0) ∧
    (seqEdgesPg hL t v).countP (fun p => decide (p.2 = c)) ≤
      (if v ⟨t, Nat.lt_succ_self t⟩ = c then 1 else 0) := by
  cases t with
  | zero => simp [seqEdgesPg]
  | succ t =>
    constructor
    · unfold seqEdgesPg
      rw [List.finRange_succ, List.map_cons, List.countP_cons]
      have hrest : ((List.finRange t).map (Fin.succ) |>.map (fun k : Fin (t + 1) =>
          (cycPred hL (v ⟨k.1, Nat.lt_succ_of_lt k.2⟩), v ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩))).countP
          (fun p => decide (p.1 = c)) = 0 := by
        rw [List.countP_eq_zero]; intro p hp
        rw [List.map_map, List.mem_map] at hp
        obtain ⟨k, _, rfl⟩ := hp
        simp only [Function.comp_apply, Fin.val_succ, decide_eq_true_eq]
        intro heq
        exact (havoid ⟨k.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).2 (heq ▸ hcW)
      rw [hrest, zero_add]
      by_cases h : cycPred hL (v ⟨0, Nat.succ_pos (t + 1)⟩) = c <;> simp [h]
    · unfold seqEdgesPg
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.countP_append,
        List.countP_singleton]
      have hinit : ((List.finRange t).map (Fin.castSucc) |>.map (fun k : Fin (t + 1) =>
          (cycPred hL (v ⟨k.1, Nat.lt_succ_of_lt k.2⟩), v ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩))).countP
          (fun p => decide (p.2 = c)) = 0 := by
        rw [List.countP_eq_zero]; intro p hp
        rw [List.map_map, List.mem_map] at hp
        obtain ⟨k, _, rfl⟩ := hp
        simp only [Function.comp_apply, Fin.coe_castSucc, decide_eq_true_eq]
        intro heq
        exact (havoid ⟨k.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).1 (heq ▸ hcW)
      rw [hinit, zero_add]
      by_cases h : v ⟨t + 1, Nat.lt_succ_self (t + 1)⟩ = c <;> simp [h]

private lemma sum_countP_fst_eq_length {L : ℕ} (edges : List (Fin L × Fin L)) :
    ∑ c : Fin L, edges.countP (fun p => decide (p.1 = c)) = edges.length := by
  induction edges with
  | nil => simp
  | cons e rest ih =>
    simp only [List.countP_cons, List.length_cons, Finset.sum_add_distrib, ih]
    have h1 : ∑ c : Fin L, (if decide (e.1 = c) = true then 1 else 0) = 1 := by
      simp [Finset.sum_ite_eq]
    omega

private lemma sum_countP_snd_eq_length {L : ℕ} (edges : List (Fin L × Fin L)) :
    ∑ c : Fin L, edges.countP (fun p => decide (p.2 = c)) = edges.length := by
  induction edges with
  | nil => simp
  | cons e rest ih =>
    simp only [List.countP_cons, List.length_cons, Finset.sum_add_distrib, ih]
    have h1 : ∑ c : Fin L, (if decide (e.2 = c) = true then 1 else 0) = 1 := by
      simp [Finset.sum_ite_eq]
    omega

private lemma route_toNat_pos_step {L : ℕ} {b0 b : Fin L → ℤ} {c0 c1 c : Fin L}
    (hc0 : 0 < b c0) (hc1 : b c1 < 0) (hc01 : c0 ≠ c1) (hm1 : (b c).toNat ≤ (b0 c).toNat) :
    (b0 c).toNat - (b c - (if c = c0 then 1 else 0) + (if c = c1 then 1 else 0)).toNat =
      ((b0 c).toNat - (b c).toNat) + (if c0 = c then 1 else 0) := by
  by_cases h0 : c0 = c
  · have h0' : c = c0 := h0.symm
    have h1' : c ≠ c1 := fun h => hc01 (h0.trans h)
    have hc0' : 0 < b c := h0 ▸ hc0
    rw [if_pos h0', if_neg h1', if_pos h0]; omega
  · have h0' : c ≠ c0 := fun h => h0 h.symm
    rw [if_neg h0', if_neg h0]
    by_cases h1 : c = c1
    · have hc1' : b c < 0 := h1 ▸ hc1; rw [if_pos h1]; omega
    · rw [if_neg h1]; simp

private lemma route_toNat_neg_step {L : ℕ} (hL : 0 < L) {b0 b : Fin L → ℤ} {c0 c1 c : Fin L}
    (hc0 : 0 < b c0) (hc1 : b c1 < 0) (hc01 : c0 ≠ c1)
    (hm2 : (-b (cycPred hL c)).toNat ≤ (-b0 (cycPred hL c)).toNat) :
    (-b0 (cycPred hL c)).toNat -
      (-(b (cycPred hL c) - (if cycPred hL c = c0 then 1 else 0) +
        (if cycPred hL c = c1 then 1 else 0))).toNat =
      ((-b0 (cycPred hL c)).toNat - (-b (cycPred hL c)).toNat) +
      (if cycSucc hL c1 = c then 1 else 0) := by
  set pc := cycPred hL c
  by_cases h1 : cycSucc hL c1 = c
  · have hp1 : pc = c1 := by change cycPred hL c = c1; rw [← h1, cycPred_cycSucc]
    have hp0 : pc ≠ c0 := fun h => hc01 (h.symm.trans hp1)
    have hc1' : b pc < 0 := hp1 ▸ hc1
    rw [if_pos h1, if_neg hp0, if_pos hp1]; omega
  · have hp1 : pc ≠ c1 := fun h => h1 (by rw [← h]; exact cycSucc_cycPred hL c)
    rw [if_neg h1, if_neg hp1]
    by_cases hp0 : pc = c0
    · have hc0' : 0 < b pc := hp0 ▸ hc0; rw [if_pos hp0]; omega
    · rw [if_neg hp0]; simp

/-- Route a zero-sum cluster imbalance `b0` using chord sequences in `R` with interior
threshold `⌊m / 100⌋`. -/
theorem route_imbalance_pg {L m sPE : ℕ} (hL : 0 < L) (hm : 200 ≤ m) (hsPE : 0 < sPE)
    {ν : ℝ} (hν : 0 < ν) {R : Finset (Fin L × Fin L)}
    (hcs : ∀ a b : Fin L, ∀ W : Finset (Fin L), (W.card : ℝ) ≤ (ν / 8) * (L : ℝ) →
      ∃ (t : ℕ) (v : Fin (t + 1) → Fin L),
        IsChordSequence hL R a b t v ∧ (t : ℝ) ≤ 6 / ν ∧
        (∀ j : Fin (t + 1), 1 ≤ j.1 → j.1 < t → v j ∉ W ∧ cycPred hL (v j) ∉ W))
    (b0 : Fin L → ℤ)
    (hb0_sum : ∑ c : Fin L, b0 c = 0)
    (hb0_pos_sum : ((∑ c : Fin L, (b0 c).toNat : ℕ) : ℝ) ≤ 7 * (L : ℝ) * (m : ℝ) / (sPE : ℝ))
    (hsPE_bound : (16800 : ℝ) / (ν * (sPE : ℝ)) ≤ ν / 8) :
    ∃ edges : List (Fin L × Fin L),
      (∀ p ∈ edges, p ∈ R) ∧
      (∀ c : Fin L,
        (edges.countP (fun p => decide (p.1 = c)) : ℤ) -
        (edges.countP (fun p => decide (p.2 = cycSucc hL c)) : ℤ) = b0 c) ∧
      (∀ c : Fin L,
        edges.countP (fun p => decide (p.1 = c)) + edges.countP (fun p => decide (p.2 = c)) ≤
        Nat.floor ((m : ℝ) / 100) + Nat.ceil (12 / ν) + (b0 c).toNat + (-b0 (cycPred hL c)).toNat) := by
  set Mw : ℕ := Nat.floor ((m : ℝ) / 100)
  set S0 : ℕ := ∑ c : Fin L, (b0 c).toNat
  set Cstep : ℕ := Nat.ceil (12 / ν)
  have hMw_ge : (m : ℝ) / 200 ≤ (Mw : ℝ) := by
    have hlt : (m : ℝ) / 100 - 1 < (Mw : ℝ) := Nat.sub_one_lt_floor _
    have hm200 : (200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hroute : ∀ (K : ℕ) (b : Fin L → ℤ) (edges : List (Fin L × Fin L)),
      ∑ c : Fin L, b c = 0 → ∑ c : Fin L, (b c).toNat = K →
      (∀ p ∈ edges, p ∈ R) →
      (edges.length : ℝ) ≤ ((S0 - K : ℕ) : ℝ) * (6 / ν) → K ≤ S0 →
      (∀ c : Fin L, (edges.countP (fun p => decide (p.1 = c)) : ℤ) -
        (edges.countP (fun p => decide (p.2 = cycSucc hL c)) : ℤ) + b c = b0 c) →
      (∀ c : Fin L, (b c).toNat ≤ (b0 c).toNat ∧ (-b c).toNat ≤ (-b0 c).toNat) →
      (∀ c : Fin L, edges.countP (fun p => decide (p.1 = c)) + edges.countP (fun p => decide (p.2 = c)) ≤
        Mw + Cstep + ((b0 c).toNat - (b c).toNat) +
          ((-b0 (cycPred hL c)).toNat - (-b (cycPred hL c)).toNat)) →
      ∃ edges' : List (Fin L × Fin L),
        (∀ p ∈ edges', p ∈ R) ∧
        (∀ c : Fin L, (edges'.countP (fun p => decide (p.1 = c)) : ℤ) -
          (edges'.countP (fun p => decide (p.2 = cycSucc hL c)) : ℤ) = b0 c) ∧
        (∀ c : Fin L, edges'.countP (fun p => decide (p.1 = c)) + edges'.countP (fun p => decide (p.2 = c)) ≤
          Mw + Cstep + (b0 c).toNat + (-b0 (cycPred hL c)).toNat) := by
    intro K
    induction K with
    | zero =>
      intro b edges hbsum hK hR _ _ hbal _ hdeg
      have hb_zero : ∀ c : Fin L, b c = 0 := by
        have hle0 : ∀ c : Fin L, b c ≤ 0 := fun c => by
          have := hK ▸ Finset.single_le_sum (f := fun x => (b x).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
          omega
        intro c; by_contra hne
        have hlt := Finset.sum_lt_sum (f := b) (g := fun _ => (0 : ℤ))
          (fun x _ => hle0 x) ⟨c, Finset.mem_univ c, lt_of_le_of_ne (hle0 c) hne⟩
        simp only [Finset.sum_const_zero] at hlt; omega
      refine ⟨edges, hR, fun c => by simpa [hb_zero c] using hbal c, fun c => ?_⟩
      simpa [hb_zero c, hb_zero (cycPred hL c)] using hdeg c
    | succ K ih =>
      intro b edges hbsum hK hR hlen hKS0 hbal hmono hdeg
      have hex_pos : ∃ c0 : Fin L, 0 < b c0 := by
        by_contra hall; push_neg at hall
        have : ∑ c : Fin L, (b c).toNat = 0 := Finset.sum_eq_zero (fun c _ => by have := hall c; omega)
        omega
      obtain ⟨c0, hc0⟩ := hex_pos
      have hex_neg : ∃ c1 : Fin L, b c1 < 0 := by
        by_contra hall; push_neg at hall
        have hgt := Finset.sum_lt_sum (f := fun _ => (0 : ℤ)) (g := b)
          (fun c _ => hall c) ⟨c0, Finset.mem_univ c0, hc0⟩
        simp only [Finset.sum_const_zero] at hgt; omega
      obtain ⟨c1, hc1⟩ := hex_neg
      have hc01 : c0 ≠ c1 := fun heq => by subst heq; omega
      let degE : Fin L → ℕ := fun c =>
        edges.countP (fun p => decide (p.1 = c)) + edges.countP (fun p => decide (p.2 = c))
      let W : Finset (Fin L) := Finset.univ.filter (fun c => Mw ≤ degE c)
      have hW_card : (W.card : ℝ) ≤ (ν / 8) * (L : ℝ) := by
        have hmarkov : W.card * Mw ≤ 2 * edges.length := by
          calc W.card * Mw = ∑ _c ∈ W, Mw := by simp
            _ ≤ ∑ c ∈ W, degE c := Finset.sum_le_sum (fun c hc => (Finset.mem_filter.mp hc).2)
            _ ≤ ∑ c : Fin L, degE c := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
            _ = 2 * edges.length := by
                simp only [degE, Finset.sum_add_distrib, sum_countP_fst_eq_length,
                  sum_countP_snd_eq_length]; ring
        have hm_pos : (0 : ℝ) < (m : ℝ) / 200 := by
          have : (200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        have hS0_r : (S0 : ℝ) ≤ 7 * (L : ℝ) * (m : ℝ) / (sPE : ℝ) := hb0_pos_sum
        have hsPE_pos : (0 : ℝ) < (sPE : ℝ) := by exact_mod_cast hsPE
        have h1 : (W.card : ℝ) * ((m : ℝ) / 200) ≤ (84 / (ν * (sPE : ℝ))) * (L : ℝ) * (m : ℝ) := by
          calc (W.card : ℝ) * ((m : ℝ) / 200)
              ≤ (W.card : ℝ) * (Mw : ℝ) := mul_le_mul_of_nonneg_left hMw_ge (by positivity)
            _ ≤ 2 * (edges.length : ℝ) := by exact_mod_cast hmarkov
            _ ≤ 2 * (((S0 - (K + 1) : ℕ) : ℝ) * (6 / ν)) := by linarith
            _ ≤ 2 * ((S0 : ℝ) * (6 / ν)) := by
                have hle : ((S0 - (K + 1) : ℕ) : ℝ) ≤ (S0 : ℝ) := by exact_mod_cast Nat.sub_le S0 (K + 1)
                have : (0 : ℝ) ≤ 6 / ν := by positivity
                nlinarith
            _ ≤ 2 * ((7 * (L : ℝ) * (m : ℝ) / (sPE : ℝ)) * (6 / ν)) := by
                have : (0 : ℝ) ≤ 6 / ν := by positivity
                nlinarith
            _ = (84 / (ν * (sPE : ℝ))) * (L : ℝ) * (m : ℝ) := by field_simp; ring
        have h2 : (84 / (ν * (sPE : ℝ))) * (L : ℝ) * (m : ℝ) =
            (16800 / (ν * (sPE : ℝ))) * (L : ℝ) * ((m : ℝ) / 200) := by ring
        have h3 : (16800 / (ν * (sPE : ℝ))) * (L : ℝ) * ((m : ℝ) / 200) ≤
            ((ν / 8) * (L : ℝ)) * ((m : ℝ) / 200) := by
          have : (0 : ℝ) ≤ (L : ℝ) * ((m : ℝ) / 200) := by positivity
          nlinarith
        exact le_of_mul_le_mul_right (by linarith) hm_pos
      obtain ⟨t, v, hseq, ht_le, havoid⟩ := hcs (cycSucc hL c0) (cycSucc hL c1) W hW_card
      let addE := seqEdgesPg hL t v
      let edges' := addE ++ edges
      let b' : Fin L → ℤ := fun c =>
        b c - (if c = c0 then 1 else 0) + (if c = c1 then 1 else 0)
      have hb'_sum : ∑ c : Fin L, b' c = 0 := by
        simp only [b', Finset.sum_add_distrib, Finset.sum_sub_distrib, hbsum,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; omega
      have hb'_K : ∑ c : Fin L, (b' c).toNat = K := by
        have hpoint : ∀ c : Fin L, (b' c).toNat + (if c = c0 then 1 else 0) = (b c).toNat := fun c => by
          by_cases h0 : c = c0
          · subst h0; simp only [b', ↓reduceIte, hc01]; omega
          · by_cases h1 : c = c1
            · subst h1; simp only [b', h0, ↓reduceIte]; omega
            · simp [b', h0, h1]
        have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun c _ => hpoint c)
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hK] at hsum
        omega
      have hR' : ∀ p ∈ edges', p ∈ R := fun p hp => by
        rcases List.mem_append.mp hp with hp1 | hp2
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp1; exact hseq.edges k
        · exact hR p hp2
      have hlen' : (edges'.length : ℝ) ≤ ((S0 - K : ℕ) : ℝ) * (6 / ν) := by
        rw [List.length_append, Nat.cast_add]
        have hadd_len : addE.length = t := by simp [addE, seqEdgesPg]
        have hsub : S0 - K = S0 - (K + 1) + 1 := by omega
        rw [hadd_len, hsub, Nat.cast_add, Nat.cast_one]; linarith
      have hbal' : ∀ c : Fin L, (edges'.countP (fun p => decide (p.1 = c)) : ℤ) -
          (edges'.countP (fun p => decide (p.2 = cycSucc hL c)) : ℤ) + b' c = b0 c := fun c => by
        simp only [edges', List.countP_append, Nat.cast_add]
        have htel := seqEdgesPg_telescope hL t v c
        rw [hseq.start, hseq.finish, cycPred_cycSucc, cycPred_cycSucc] at htel
        have htel' : (addE.countP (fun p => decide (p.1 = c)) : ℤ) -
            (addE.countP (fun p => decide (p.2 = cycSucc hL c)) : ℤ) =
            (if c = c0 then 1 else 0) - (if c = c1 then 1 else 0) := by
          simpa only [addE, eq_comm (a := c0), eq_comm (a := c1)] using htel
        have hbc := hbal c; dsimp only [b']; linarith
      have hmono' : ∀ c : Fin L, (b' c).toNat ≤ (b0 c).toNat ∧ (-b' c).toNat ≤ (-b0 c).toNat := fun c => by
        have hm' := hmono c; dsimp only [b']
        by_cases h0 : c = c0
        · subst h0; rw [if_pos rfl, if_neg hc01]; omega
        · by_cases h1 : c = c1
          · subst h1; rw [if_neg h0, if_pos rfl]; omega
          · rw [if_neg h0, if_neg h1]; omega
      have hdeg' : ∀ c : Fin L, edges'.countP (fun p => decide (p.1 = c)) +
          edges'.countP (fun p => decide (p.2 = c)) ≤
          Mw + Cstep + ((b0 c).toNat - (b' c).toNat) +
            ((-b0 (cycPred hL c)).toNat - (-b' (cycPred hL c)).toNat) := fun c => by
        simp only [edges', List.countP_append]
        have hadd_le : addE.countP (fun p => decide (p.1 = c)) + addE.countP (fun p => decide (p.2 = c)) ≤ Cstep := by
          have h1 : addE.countP (fun p => decide (p.1 = c)) ≤ t :=
            le_trans (List.countP_le_length _) (by simp [addE, seqEdgesPg])
          have h2 : addE.countP (fun p => decide (p.2 = c)) ≤ t :=
            le_trans (List.countP_le_length _) (by simp [addE, seqEdgesPg])
          have h2t : ((2 * t : ℕ) : ℝ) ≤ (Cstep : ℝ) := by
            have hceil : (12 / ν : ℝ) ≤ (Cstep : ℝ) := Nat.le_ceil _
            have h26 : 2 * (6 / ν) = 12 / ν := by ring
            have : (2 * t : ℝ) ≤ 12 / ν := by linarith
            push_cast; linarith
          have h2t_nat : 2 * t ≤ Cstep := by exact_mod_cast h2t
          omega
        by_cases hcW : c ∈ W
        · have hav := seqEdgesPg_avoid hL t v W havoid hcW
          rw [hseq.start, hseq.finish, cycPred_cycSucc] at hav
          have hold := hdeg c
          have hb'_c : (b0 c).toNat - (b' c).toNat =
              ((b0 c).toNat - (b c).toNat) + (if c0 = c then 1 else 0) :=
            route_toNat_pos_step hc0 hc1 hc01 (hmono c).1
          have hb'_p : (-b0 (cycPred hL c)).toNat - (-b' (cycPred hL c)).toNat =
              ((-b0 (cycPred hL c)).toNat - (-b (cycPred hL c)).toNat) +
              (if cycSucc hL c1 = c then 1 else 0) :=
            route_toNat_neg_step hL hc0 hc1 hc01 (hmono (cycPred hL c)).2
          have hav1 : addE.countP (fun p => decide (p.1 = c)) ≤ (if c0 = c then 1 else 0) := hav.1
          have hav2 : addE.countP (fun p => decide (p.2 = c)) ≤ (if cycSucc hL c1 = c then 1 else 0) := hav.2
          rw [hb'_c, hb'_p]
          clear * - hold hav1 hav2; omega
        · have hlt : degE c < Mw := by
            by_contra hge; push_neg at hge
            exact hcW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
          dsimp only [degE] at hlt; omega
      exact ih b' edges' hb'_sum hb'_K hR' hlen' (by omega) hbal' hmono' hdeg'
  exact hroute S0 b0 [] hb0_sum rfl (by simp) (by simp) le_rfl
    (fun c => by simp) (fun c => ⟨le_rfl, le_rfl⟩) (fun c => by simp)

/-- Greedily embed a list of cluster pairs `edges` (all in `R`) as a vertex-disjoint
matching `M ⊆ BrPE \ U_br` using only vertices from styles in `J_mid`. -/
theorem embed_mid_matching {V : Type} [Fintype V] [DecidableEq V] {L m N_tot : ℕ}
    (hm : 0 < m) {dR d : ℝ} (hdR : 0 < dR) (hd : 0 < d)
    {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (sty : StylePartition (m := m) (K := 50) Vc)
    {R : Finset (Fin L × Fin L)} (hR_loop : IsLooplessDigraph R)
    {BrPE U_br : Finset (V × V)}
    (hBr_dense : ∀ p ∈ R, ∀ X Y : Finset V, X ⊆ Vc p.1 → Y ⊆ Vc p.2 →
      (m : ℝ) / 5 ≤ (X.card : ℝ) → (m : ℝ) / 5 ≤ (Y.card : ℝ) →
      (dR * d / 4) * (X.card : ℝ) * (Y.card : ℝ) ≤ (pairArcCard BrPE X Y : ℝ))
    (hU_out : ∀ v : V, dOut U_br v ≤ N_tot)
    (hN_lt : (N_tot : ℝ) < (dR * d / 20) * (m : ℝ))
    (J_mid : Finset (Fin 50)) (edges : List (Fin L × Fin L))
    (hR_edges : ∀ p ∈ edges, p ∈ R)
    (hcap : ∀ c : Fin L,
      ((edges.countP (fun p => decide (p.1 = c)) +
        edges.countP (fun p => decide (p.2 = c)) : ℕ) : ℝ) + (m : ℝ) / 5 ≤
      ((J_mid.biUnion (sty.style c)).card : ℝ)) :
    ∃ M : Finset (V × V),
      M ⊆ BrPE \ U_br ∧
      (∀ v : V, dOut M v + dIn M v ≤ 1) ∧
      (∀ a ∈ M, (∃ c : Fin L, ∃ b ∈ J_mid, a.1 ∈ sty.style c b) ∧
                (∃ c : Fin L, ∃ b ∈ J_mid, a.2 ∈ sty.style c b)) ∧
      (∀ c : Fin L, clusterOut Vc M c = edges.countP (fun p => decide (p.1 = c))) ∧
      (∀ c : Fin L, clusterIn Vc M c = edges.countP (fun p => decide (p.2 = c))) := by
  classical
  induction edges with
  | nil =>
    refine ⟨∅, Finset.empty_subset _, fun _ => by simp [dOut, dIn],
      fun _ h => absurd h (Finset.not_mem_empty _),
      fun _ => by simp [clusterOut], fun _ => by simp [clusterIn]⟩
  | cons p rest ih =>
    have hR_p : p ∈ R := hR_edges p (List.mem_cons_self p rest)
    have hR_rest : ∀ q ∈ rest, q ∈ R := fun q hq => hR_edges q (List.mem_cons_of_mem p hq)
    have hcap_rest : ∀ c : Fin L,
        ((rest.countP (fun q => decide (q.1 = c)) +
          rest.countP (fun q => decide (q.2 = c)) : ℕ) : ℝ) + (m : ℝ) / 5 ≤
        ((J_mid.biUnion (sty.style c)).card : ℝ) := fun c => by
      have hc := hcap c
      simp only [List.countP_cons] at hc
      have hle : rest.countP (fun q => decide (q.1 = c)) + rest.countP (fun q => decide (q.2 = c)) ≤
          (rest.countP (fun q => decide (q.1 = c)) + if decide (p.1 = c) then 1 else 0) +
          (rest.countP (fun q => decide (q.2 = c)) + if decide (p.2 = c) then 1 else 0) := by omega
      have hle_r : ((rest.countP (fun q => decide (q.1 = c)) +
          rest.countP (fun q => decide (q.2 = c)) : ℕ) : ℝ) ≤
        (((rest.countP (fun q => decide (q.1 = c)) + if decide (p.1 = c) then 1 else 0) +
          (rest.countP (fun q => decide (q.2 = c)) + if decide (p.2 = c) then 1 else 0) : ℕ) : ℝ) := by
        exact_mod_cast hle
      linarith
    obtain ⟨M, hM_sub, hM_deg, hM_sty, hM_out, hM_in⟩ := ih hR_rest hcap_rest
    let Mid : Fin L → Finset V := fun c => J_mid.biUnion (sty.style c)
    have hMid_sub : ∀ c : Fin L, Mid c ⊆ Vc c := fun c =>
      Finset.biUnion_subset.mpr (fun b _ => sty.subset c b)
    let Free : Fin L → Finset V := fun c => (Mid c).filter (fun v => dOut M v = 0 ∧ dIn M v = 0)
    have hFree_card : ∀ c : Fin L, (m : ℝ) / 5 ≤ ((Free c).card : ℝ) := fun c => by
      let Used := (Mid c).filter (fun v => ¬ (dOut M v = 0 ∧ dIn M v = 0))
      have hpart : (Free c).card + Used.card = (Mid c).card :=
        Finset.filter_card_add_filter_neg_card_eq_card _
      have hUsed_le : Used.card ≤ rest.countP (fun q => decide (q.1 = c)) +
          rest.countP (fun q => decide (q.2 = c)) := by
        have hsum_out : clusterOut Vc M c = ∑ v ∈ Vc c, dOut M v := by
          unfold clusterOut dOut
          have heq : M.filter (fun a => a.1 ∈ Vc c) = (Vc c).biUnion (fun v => M.filter (fun a => a.1 = v)) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
            exact ⟨fun ⟨hm', h1⟩ => ⟨a.1, h1, hm', rfl⟩, fun ⟨_, hv, hm', h1⟩ => ⟨hm', h1 ▸ hv⟩⟩
          rw [heq, Finset.card_biUnion]
          intro x _ y _ hxy; rw [Finset.disjoint_left]; intro a hx hy
          exact hxy ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
        have hsum_in : clusterIn Vc M c = ∑ v ∈ Vc c, dIn M v := by
          unfold clusterIn dIn
          have heq : M.filter (fun a => a.2 ∈ Vc c) = (Vc c).biUnion (fun v => M.filter (fun a => a.2 = v)) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
            exact ⟨fun ⟨hm', h2⟩ => ⟨a.2, h2, hm', rfl⟩, fun ⟨_, hv, hm', h2⟩ => ⟨hm', h2 ▸ hv⟩⟩
          rw [heq, Finset.card_biUnion]
          intro x _ y _ hxy; rw [Finset.disjoint_left]; intro a hx hy
          exact hxy ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
        rw [← hM_out c, ← hM_in c, hsum_out, hsum_in, ← Finset.sum_add_distrib]
        calc Used.card = ∑ _v ∈ Used, 1 := by simp
          _ ≤ ∑ v ∈ Used, (dOut M v + dIn M v) := Finset.sum_le_sum (fun v hv => by
              have hnot := (Finset.mem_filter.mp hv).2; omega)
          _ ≤ ∑ v ∈ Vc c, (dOut M v + dIn M v) :=
              Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans (hMid_sub c))
      have hcap_r := hcap_rest c
      have h1 : ((Free c).card : ℝ) + (Used.card : ℝ) = ((Mid c).card : ℝ) := by exact_mod_cast hpart
      have h2 : (Used.card : ℝ) ≤ ((rest.countP (fun q => decide (q.1 = c)) +
          rest.countP (fun q => decide (q.2 = c)) : ℕ) : ℝ) := by exact_mod_cast hUsed_le
      linarith
    let X := Free p.1; let Y := Free p.2
    have hXsub : X ⊆ Vc p.1 := (Finset.filter_subset _ _).trans (hMid_sub p.1)
    have hYsub : Y ⊆ Vc p.2 := (Finset.filter_subset _ _).trans (hMid_sub p.2)
    have hBr_XY := hBr_dense p hR_p X Y hXsub hYsub (hFree_card p.1) (hFree_card p.2)
    have hU_XY : pairArcCard U_br X Y ≤ X.card * N_tot := by
      unfold pairArcCard
      have hsub : U_br.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y) ⊆
          X.biUnion (fun u => U_br.filter (fun a => a.1 = u)) := fun a ha => by
        rcases Finset.mem_filter.mp ha with ⟨haU, h1, _⟩
        exact Finset.mem_biUnion.mpr ⟨a.1, h1, Finset.mem_filter.mpr ⟨haU, rfl⟩⟩
      calc (U_br.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card
          ≤ (X.biUnion (fun u => U_br.filter (fun a => a.1 = u))).card := Finset.card_le_card hsub
        _ ≤ ∑ u ∈ X, dOut U_br u := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ X, N_tot := Finset.sum_le_sum (fun u _ => hU_out u)
        _ = X.card * N_tot := by simp
    have hX_pos : (0 : ℝ) < (X.card : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      linarith [hFree_card p.1]
    have hlt_arc : pairArcCard U_br X Y < pairArcCard BrPE X Y := by
      have h1 : (pairArcCard U_br X Y : ℝ) ≤ (X.card : ℝ) * (N_tot : ℝ) := by exact_mod_cast hU_XY
      have h2 : (X.card : ℝ) * (N_tot : ℝ) < (X.card : ℝ) * ((dR * d / 20) * (m : ℝ)) :=
        mul_lt_mul_of_pos_left hN_lt hX_pos
      have h3 : (X.card : ℝ) * ((dR * d / 20) * (m : ℝ)) ≤
          (dR * d / 4) * (X.card : ℝ) * (Y.card : ℝ) := by
        have hY : (m : ℝ) / 5 ≤ (Y.card : ℝ) := hFree_card p.2
        have hmul := mul_le_mul_of_nonneg_left hY (show (0 : ℝ) ≤ (dR * d / 4) * (X.card : ℝ) by positivity)
        linarith
      exact_mod_cast lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (le_trans h3 hBr_XY))
    have hne : ((BrPE.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)) \ U_br).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hsub : BrPE.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y) ⊆
          U_br.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y) := fun a ha =>
        Finset.mem_filter.mpr ⟨Finset.sdiff_eq_empty_iff_subset.mp hemp ha, (Finset.mem_filter.mp ha).2⟩
      have := Finset.card_le_card hsub; unfold pairArcCard at hlt_arc; omega
    obtain ⟨⟨u, w⟩, huw⟩ := hne
    rcases Finset.mem_sdiff.mp huw with ⟨huw_f, huw_notU⟩
    rcases Finset.mem_filter.mp huw_f with ⟨huw_Br, huX, hwY⟩
    have hu_free : dOut M u = 0 ∧ dIn M u = 0 := (Finset.mem_filter.mp huX).2
    have hw_free : dOut M w = 0 ∧ dIn M w = 0 := (Finset.mem_filter.mp hwY).2
    have huw_notM : (u, w) ∉ M := dOut_eq_zero_iff.mp hu_free.1 w
    have huw_ne : u ≠ w := fun heq => by
      subst heq
      exact Finset.disjoint_left.mp (hVc_disj p.1 p.2 (hR_loop p hR_p)) (hXsub huX) (hYsub hwY)
    refine ⟨insert (u, w) M, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.insert_subset (Finset.mem_sdiff.mpr ⟨huw_Br, huw_notU⟩) hM_sub
    · intro v
      have hout : dOut (insert (u, w) M) v = dOut M v + (if u = v then 1 else 0) := by
        unfold dOut; rw [Finset.filter_insert]; split_ifs with h
        · rw [Finset.card_insert_of_not_mem (fun hm' => huw_notM (Finset.mem_filter.mp hm').1)]
        · rfl
      have hin : dIn (insert (u, w) M) v = dIn M v + (if w = v then 1 else 0) := by
        unfold dIn; rw [Finset.filter_insert]; split_ifs with h
        · rw [Finset.card_insert_of_not_mem (fun hm' => huw_notM (Finset.mem_filter.mp hm').1)]
        · rfl
      rw [hout, hin]
      by_cases h1 : u = v
      · subst h1; simp only [↓reduceIte, huw_ne.symm]; omega
      · by_cases h2 : w = v
        · subst h2; simp only [h1, ↓reduceIte]; omega
        · simp only [h1, h2, ↓reduceIte, add_zero]; exact hM_deg v
    · intro a ha; rcases Finset.mem_insert.mp ha with rfl | haM
      · rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp huX).1 with ⟨bu, hbu, hub⟩
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hwY).1 with ⟨bw, hbw, hwb⟩
        exact ⟨⟨p.1, bu, hbu, hub⟩, ⟨p.2, bw, hbw, hwb⟩⟩
      · exact hM_sty a haM
    · intro c; unfold clusterOut; rw [Finset.filter_insert, List.countP_cons]
      have hiff : u ∈ Vc c ↔ p.1 = c :=
        ⟨fun huc => by by_contra hne; exact Finset.disjoint_left.mp (hVc_disj p.1 c hne) (hXsub huX) huc,
         fun heq => heq ▸ hXsub huX⟩
      by_cases hc : p.1 = c
      · simp only [hiff.mpr hc, hc, decide_true, ↓reduceIte]
        rw [Finset.card_insert_of_not_mem (fun hm' => huw_notM (Finset.mem_filter.mp hm').1)]
        exact congrArg (· + 1) (hM_out c)
      · simp only [show ¬ (u ∈ Vc c) from fun h => hc (hiff.mp h), hc, decide_false, ↓reduceIte, add_zero]
        exact hM_out c
    · intro c; unfold clusterIn; rw [Finset.filter_insert, List.countP_cons]
      have hiff : w ∈ Vc c ↔ p.2 = c :=
        ⟨fun hwc => by by_contra hne; exact Finset.disjoint_left.mp (hVc_disj p.2 c hne) (hYsub hwY) hwc,
         fun heq => heq ▸ hYsub hwY⟩
      by_cases hc : p.2 = c
      · simp only [hiff.mpr hc, hc, decide_true, ↓reduceIte]
        rw [Finset.card_insert_of_not_mem (fun hm' => huw_notM (Finset.mem_filter.mp hm').1)]
        exact congrArg (· + 1) (hM_in c)
      · simp only [show ¬ (w ∈ Vc c) from fun h => hc (hiff.mp h), hc, decide_false, ↓reduceIte, add_zero]
        exact hM_in c

end MidRoute

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb
