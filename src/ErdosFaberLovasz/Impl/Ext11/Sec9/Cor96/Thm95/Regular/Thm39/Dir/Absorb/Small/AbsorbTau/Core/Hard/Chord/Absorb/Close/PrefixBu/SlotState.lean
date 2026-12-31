import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu.LayerGeom

/-!
# Slot indexing, sequential state, and invariant preservation for `PrefixBu`

Defines the flattened slot index `t < K * (N_st * b0)` (with prefix layer `j : Fin K` outermost),
the sequential state `PrefixState`, the available-arc set `prefixAvail`, and proves that picking
any `a ∈ prefixAvail` preserves the full state invariant `PrefixInv` while keeping `prefixAvail`
dense (`≥ (d^3 / 32) * m^2`).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

section SlotState

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Prefix layer index `j : Fin (rE / 2)` lifted to `Fin rE`. -/
def toFull {rE : ℕ} (j : Fin (rE / 2)) : Fin rE :=
  ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.div_le_self rE 2)⟩

/-- Flattened chord-step index `(i, st)`. -/
abbrev StepIdx {L : ℕ} (len : Fin L → ℕ) := (i : Fin L) × Fin (len i)

/-- Source cluster of a chord step. -/
def stepCa {L : ℕ} (hL : 0 < L) (len : Fin L → ℕ)
    (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L) (st : StepIdx len) : Fin L :=
  cycPred hL (seq st.1 ⟨st.2.1, Nat.lt_succ_of_lt st.2.2⟩)

/-- Target cluster of a chord step. -/
def stepCb {L : ℕ} (len : Fin L → ℕ)
    (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L) (st : StepIdx len) : Fin L :=
  seq st.1 ⟨st.2.1 + 1, Nat.succ_lt_succ st.2.2⟩

/-- Slot decoding: layer index `j : Fin K`. -/
def slotJ {K N_st b0 : ℕ} {t : ℕ} (ht : t < K * (N_st * b0)) : Fin K :=
  ⟨t / (N_st * b0), Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩

/-- Slot decoding: step index `idx : Fin N_st`. -/
def slotStFin {K N_st b0 : ℕ} {t : ℕ} (ht : t < K * (N_st * b0)) : Fin N_st :=
  ⟨(t % (N_st * b0)) / b0, by
    have hpos : 0 < N_st * b0 := by
      by_contra h0; push_neg at h0
      have : N_st * b0 = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, mul_zero] at ht; omega
    have hrem : t % (N_st * b0) < N_st * b0 := Nat.mod_lt t hpos
    have hrem' : t % (N_st * b0) < b0 * N_st := Nat.lt_of_lt_of_eq hrem (Nat.mul_comm N_st b0)
    exact Nat.div_lt_of_lt_mul hrem'⟩

/-- Slot decoding: copy index `r : Fin b0`. -/
def slotR {K N_st b0 : ℕ} {t : ℕ} (ht : t < K * (N_st * b0)) : Fin b0 :=
  ⟨(t % (N_st * b0)) % b0, by
    have hb0 : 0 < b0 := by
      by_contra h0; push_neg at h0
      have : b0 = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, mul_zero, mul_zero] at ht; omega
    exact Nat.mod_lt _ hb0⟩

/-- Slot encoding `(j, idx, r) ↦ t < K * (N_st * b0)`. -/
def slotEnc {K N_st b0 : ℕ} (j : Fin K) (idx : Fin N_st) (r : Fin b0) : ℕ :=
  j.1 * (N_st * b0) + idx.1 * b0 + r.1

lemma slotEnc_lt {K N_st b0 : ℕ} (j : Fin K) (idx : Fin N_st) (r : Fin b0) :
    slotEnc j idx r < K * (N_st * b0) := by
  unfold slotEnc
  have h1 : idx.1 * b0 + r.1 < N_st * b0 := by
    have hidx : idx.1 + 1 ≤ N_st := idx.2
    have hmul : (idx.1 + 1) * b0 ≤ N_st * b0 := Nat.mul_le_mul_right b0 hidx
    have hr : r.1 < b0 := r.2
    nlinarith
  have hj : j.1 + 1 ≤ K := j.2
  have hmul : (j.1 + 1) * (N_st * b0) ≤ K * (N_st * b0) := Nat.mul_le_mul_right _ hj
  nlinarith

lemma slotJ_slotEnc {K N_st b0 : ℕ} (j : Fin K) (idx : Fin N_st) (r : Fin b0) :
    slotJ (slotEnc_lt j idx r) = j := by
  apply Fin.ext
  change (j.1 * (N_st * b0) + idx.1 * b0 + r.1) / (N_st * b0) = j.1
  have h1 : idx.1 * b0 + r.1 < N_st * b0 := by
    have hmul : (idx.1 + 1) * b0 ≤ N_st * b0 := Nat.mul_le_mul_right b0 idx.2
    have hr : r.1 < b0 := r.2
    nlinarith
  have hpos : 0 < N_st * b0 := by omega
  have heq : j.1 * (N_st * b0) + idx.1 * b0 + r.1 = (idx.1 * b0 + r.1) + (N_st * b0) * j.1 := by ring
  rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h1, zero_add]

lemma slotEnc_mod_layer {K N_st b0 : ℕ} (j : Fin K) (idx : Fin N_st) (r : Fin b0) :
    slotEnc j idx r % (N_st * b0) = idx.1 * b0 + r.1 := by
  unfold slotEnc
  have h1 : idx.1 * b0 + r.1 < N_st * b0 := by
    have hmul : (idx.1 + 1) * b0 ≤ N_st * b0 := Nat.mul_le_mul_right b0 idx.2
    have hr : r.1 < b0 := r.2
    nlinarith
  have heq : j.1 * (N_st * b0) + idx.1 * b0 + r.1 = (idx.1 * b0 + r.1) + (N_st * b0) * j.1 := by ring
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]

lemma slotStFin_slotEnc {K N_st b0 : ℕ} (j : Fin K) (idx : Fin N_st) (r : Fin b0) :
    slotStFin (slotEnc_lt j idx r) = idx := by
  apply Fin.ext
  change (slotEnc j idx r % (N_st * b0)) / b0 = idx.1
  rw [slotEnc_mod_layer]
  have hb0 : 0 < b0 := Nat.pos_of_ne_zero (by have := r.2; omega)
  have heq : idx.1 * b0 + r.1 = r.1 + b0 * idx.1 := by ring
  rw [heq, Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt r.2, zero_add]

lemma slotR_slotEnc {K N_st b0 : ℕ} (j : Fin K) (idx : Fin N_st) (r : Fin b0) :
    slotR (slotEnc_lt j idx r) = r := by
  apply Fin.ext
  change (slotEnc j idx r % (N_st * b0)) % b0 = r.1
  rw [slotEnc_mod_layer]
  have heq : idx.1 * b0 + r.1 = r.1 + b0 * idx.1 := by ring
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]

lemma slotEnc_decode {K N_st b0 : ℕ} {t : ℕ} (ht : t < K * (N_st * b0)) :
    slotEnc (slotJ ht) (slotStFin ht) (slotR ht) = t := by
  unfold slotEnc slotJ slotStFin slotR
  dsimp only
  have h1 := Nat.div_add_mod t (N_st * b0)
  have h2 := Nat.div_add_mod (t % (N_st * b0)) b0
  nlinarith

lemma slotJ_lt_iff {K N_st b0 : ℕ} {t : ℕ} (ht : t < K * (N_st * b0)) (j0 : Fin K) :
    (slotJ ht).1 < j0.1 ↔ t < j0.1 * (N_st * b0) := by
  have hpos : 0 < N_st * b0 := by
    by_contra h0; push_neg at h0
    have : N_st * b0 = 0 := Nat.eq_zero_of_le_zero h0
    rw [this, mul_zero] at ht; omega
  change t / (N_st * b0) < j0.1 ↔ t < j0.1 * (N_st * b0)
  exact Nat.div_lt_iff_lt_mul hpos

/-- Sequential state of the prefix-layered chord-bundle construction. -/
structure PrefixState (V : Type) [DecidableEq V] (K N_st : ℕ) where
  bu : Finset (V × V)
  layer : Fin K → Finset (V × V)
  step : Fin N_st → Fin K → Finset (V × V)

/-- Empty initial state. -/
def prefixInitState (V : Type) [DecidableEq V] (K N_st : ℕ) : PrefixState V K N_st :=
  ⟨∅, fun _ => ∅, fun _ _ => ∅⟩

/-- Update state at slot `t` by adding arc `a`. -/
def prefixStepFn {K N_st b0 : ℕ} (t : ℕ) (s : PrefixState V K N_st) (a : V × V) :
    PrefixState V K N_st :=
  if ht : t < K * (N_st * b0) then
    let j := slotJ ht
    let idx := slotStFin ht
    { bu := insert a s.bu
      layer := fun j' => if j' = j then insert a (s.layer j') else s.layer j'
      step := fun idx' j' =>
        if idx' = idx ∧ j' = j then insert a (s.step idx' j') else s.step idx' j' }
  else s

/-- Vertices saturated in global `Bu` degree (`≥ rE / 1000`). -/
def forbDeg {K N_st : ℕ} (rE : ℕ) (s : PrefixState V K N_st) : Finset V :=
  Finset.univ.filter (fun v : V => rE / 1000 ≤ dOut s.bu v + dIn s.bu v)

/-- Vertices already touched in prefix layer `j`. -/
def forbLay {K N_st : ℕ} (s : PrefixState V K N_st) (j : Fin K) : Finset V :=
  Finset.univ.filter (fun v : V => 0 < dOut (s.layer j) v ∨ 0 < dIn (s.layer j) v)

/-- Available arcs at slot `t` in state `s`. -/
def prefixAvail {L rE N_st b0 : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (eSt : Fin N_st ≃ StepIdx len)
    (D Be Bq : Finset (V × V)) (Vc : Fin L → Finset V)
    (E Q : Fin rE → Finset (V × V))
    (t : ℕ) (s : PrefixState V (rE / 2) N_st) : Finset (V × V) :=
  if ht : t < (rE / 2) * (N_st * b0) then
    let j := slotJ ht
    let st := eSt (slotStFin ht)
    let ca := stepCa hL len seq st
    let cb := stepCb len seq st
    let forb := forbDeg rE s ∪ forbLay s j
    let goodU := eqIsoSet Vc E Q (toFull j) ca \ forb
    let goodW := eqIsoSet Vc E Q (toFull j) cb \ forb
    (D \ (Be ∪ Bq ∪ s.bu)).filter (fun a => a.1 ∈ goodU ∧ a.2 ∈ goodW)
  else ∅

/-- State invariant maintained across all slots `t ≤ K * (N_st * b0)`. -/
structure PrefixInv {L rE N_st b0 : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (eSt : Fin N_st ≃ StepIdx len)
    (D Be Bq : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (E Q : Fin rE → Finset (V × V))
    (t : ℕ) (s : PrefixState V (rE / 2) N_st) : Prop where
  hbu_sub : s.bu ⊆ D
  hdisj_Be : Disjoint Be s.bu
  hdisj_Bq : Disjoint Bq s.bu
  hbu_noV0 : ∀ a ∈ s.bu, a.1 ∉ V0 ∧ a.2 ∉ V0
  hbu_card : s.bu.card = t
  hbu_eq : s.bu = Finset.univ.biUnion s.layer
  hlayer_eq : ∀ j : Fin (rE / 2), s.layer j = Finset.univ.biUnion (fun idx : Fin N_st => s.step idx j)
  hlayer_card : ∀ j : Fin (rE / 2), (s.layer j).card ≤ N_st * b0
  hstep_card : ∀ (idx : Fin N_st) (j : Fin (rE / 2)),
    (s.step idx j).card =
      ((Finset.range t).filter (fun t' => ∃ h : t' < (rE / 2) * (N_st * b0),
        slotJ h = j ∧ slotStFin h = idx)).card
  hstep_clusters : ∀ (idx : Fin N_st) (j : Fin (rE / 2)) (a : V × V),
    a ∈ s.step idx j → a.1 ∈ Vc (stepCa hL len seq (eSt idx)) ∧ a.2 ∈ Vc (stepCb len seq (eSt idx))
  hstep_disj : ∀ (idx1 idx2 : Fin N_st) (j1 j2 : Fin (rE / 2)),
    (idx1, j1) ≠ (idx2, j2) → Disjoint (s.step idx1 j1) (s.step idx2 j2)
  hlayer_deg : ∀ (j : Fin (rE / 2)) (v : V), dOut (s.layer j) v + dIn (s.layer j) v ≤ 1
  hlayer_EQ : ∀ (j : Fin (rE / 2)) (v : V),
    0 < dOut (s.layer j) v ∨ 0 < dIn (s.layer j) v →
      dOut (E (toFull j) ∪ Q (toFull j)) v = 0 ∧ dIn (E (toFull j) ∪ Q (toFull j)) v = 0
  hbu_deg : ∀ v : V, dOut s.bu v + dIn s.bu v ≤ rE / 1000

lemma prefixInitState_inv {L rE N_st b0 : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (eSt : Fin N_st ≃ StepIdx len)
    (D Be Bq : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (E Q : Fin rE → Finset (V × V)) :
    PrefixInv (b0 := b0) hL len seq eSt D Be Bq V0 Vc E Q 0 (prefixInitState V (rE / 2) N_st) := by
  refine ⟨Finset.empty_subset _, Finset.disjoint_empty_right _, Finset.disjoint_empty_right _,
    by simp [prefixInitState], by simp [prefixInitState], by ext x; simp [prefixInitState],
    by intro j; ext x; simp [prefixInitState], by intro j; simp [prefixInitState],
    by intro idx j; simp [prefixInitState], by intro idx j a ha; simp [prefixInitState] at ha,
    by intro _ _ _ _ _; exact Finset.disjoint_empty_left _,
    by intro j v; simp [prefixInitState, dOut, dIn],
    by intro j v h; simp [prefixInitState, dOut, dIn] at h,
    by intro v; simp [prefixInitState, dOut, dIn]⟩

private lemma dOut_insert_eq (B : Finset (V × V)) (a : V × V) (ha : a ∉ B) (v : V) :
    dOut (insert a B) v = dOut B v + if a.1 = v then 1 else 0 := by
  classical
  unfold dOut; rw [Finset.filter_insert]
  by_cases h : a.1 = v
  · rw [if_pos h, if_pos h, Finset.card_insert_of_not_mem (fun hm => ha (Finset.mem_filter.1 hm).1)]
  · rw [if_neg h, if_neg h, add_zero]

private lemma dIn_insert_eq (B : Finset (V × V)) (a : V × V) (ha : a ∉ B) (v : V) :
    dIn (insert a B) v = dIn B v + if a.2 = v then 1 else 0 := by
  classical
  unfold dIn; rw [Finset.filter_insert]
  by_cases h : a.2 = v
  · rw [if_pos h, if_pos h, Finset.card_insert_of_not_mem (fun hm => ha (Finset.mem_filter.1 hm).1)]
  · rw [if_neg h, if_neg h, add_zero]

lemma prefixStepFn_preserves_inv {L rE N_st b0 : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (eSt : Fin N_st ≃ StepIdx len)
    (D Be Bq : Finset (V × V)) (hD_loop : IsLooplessDigraph D)
    (V0 : Finset V) (Vc : Fin L → Finset V) (hV0_disj : ∀ c : Fin L, Disjoint V0 (Vc c))
    (E Q : Fin rE → Finset (V × V))
    (t : ℕ) (ht : t < (rE / 2) * (N_st * b0)) (s : PrefixState V (rE / 2) N_st)
    (hinv : PrefixInv (b0 := b0) hL len seq eSt D Be Bq V0 Vc E Q t s)
    (a : V × V) (ha : a ∈ prefixAvail (b0 := b0) hL len seq eSt D Be Bq Vc E Q t s) :
    PrefixInv (b0 := b0) hL len seq eSt D Be Bq V0 Vc E Q (t + 1) (prefixStepFn (b0 := b0) t s a) := by
  classical
  simp only [prefixAvail, dif_pos ht, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union] at ha
  rcases ha with ⟨⟨haD, haNot⟩, ⟨ha1_iso, ha1_nf⟩, ⟨ha2_iso, ha2_nf⟩⟩
  push_neg at haNot
  rcases haNot with ⟨⟨haNotBe, haNotBq⟩, haNotBu⟩
  have ha1_f := Finset.mem_filter.1 ha1_iso
  have ha2_f := Finset.mem_filter.1 ha2_iso
  have ha_ne : a.1 ≠ a.2 := hD_loop a haD
  let j0 := slotJ ht
  let idx0 := slotStFin ht
  have haNotLay : ∀ j', a ∉ s.layer j' := fun j' h =>
    haNotBu (by rw [hinv.hbu_eq]; exact Finset.mem_biUnion.2 ⟨j', Finset.mem_univ _, h⟩)
  have haNotStep : ∀ idx' j', a ∉ s.step idx' j' := fun idx' j' h =>
    haNotLay j' (by rw [hinv.hlayer_eq j']; exact Finset.mem_biUnion.2 ⟨idx', Finset.mem_univ _, h⟩)
  have hstep_card_new : ∀ (idx : Fin N_st) (j : Fin (rE / 2)),
      ((prefixStepFn (b0 := b0) t s a).step idx j).card =
        ((Finset.range (t + 1)).filter (fun t' => ∃ h : t' < (rE / 2) * (N_st * b0),
          slotJ h = j ∧ slotStFin h = idx)).card := by
    intro idx j
    simp only [prefixStepFn, dif_pos ht]
    rw [Finset.range_succ, Finset.filter_insert]
    by_cases hmatch : idx = idx0 ∧ j = j0
    · rcases hmatch with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨ht, rfl, rfl⟩,
        Finset.card_insert_of_not_mem (haNotStep _ _),
        Finset.card_insert_of_not_mem (by simp), hinv.hstep_card]
    · have hneg : ¬ (∃ h : t < (rE / 2) * (N_st * b0), slotJ h = j ∧ slotStFin h = idx) := by
        rintro ⟨_, hj, hi⟩; exact hmatch ⟨hi.symm, hj.symm⟩
      rw [if_neg hmatch, if_neg hneg, hinv.hstep_card]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hstep_card_new, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [prefixStepFn, dif_pos ht]; exact Finset.insert_subset haD hinv.hbu_sub
  · simp only [prefixStepFn, dif_pos ht, Finset.disjoint_insert_right]
    exact ⟨haNotBe, hinv.hdisj_Be⟩
  · simp only [prefixStepFn, dif_pos ht, Finset.disjoint_insert_right]
    exact ⟨haNotBq, hinv.hdisj_Bq⟩
  · intro x hx; simp only [prefixStepFn, dif_pos ht, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact ⟨fun h => Finset.disjoint_left.1 (hV0_disj _) h ha1_f.1,
             fun h => Finset.disjoint_left.1 (hV0_disj _) h ha2_f.1⟩
    · exact hinv.hbu_noV0 x hx
  · simp only [prefixStepFn, dif_pos ht, Finset.card_insert_of_not_mem haNotBu, hinv.hbu_card]
  · simp only [prefixStepFn, dif_pos ht]; ext x
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | hx)
      · exact ⟨j0, by simp [j0]⟩
      · rw [hinv.hbu_eq, Finset.mem_biUnion] at hx
        obtain ⟨j', _, hj'⟩ := hx
        refine ⟨j', ?_⟩
        by_cases h : j' = slotJ ht
        · rw [if_pos h]; exact Finset.mem_insert_of_mem hj'
        · rw [if_neg h]; exact hj'
    · rintro ⟨j', hj'⟩
      by_cases h : j' = slotJ ht
      · rw [if_pos h, Finset.mem_insert] at hj'
        rcases hj' with rfl | hj'
        · exact Or.inl rfl
        · exact Or.inr (by rw [hinv.hbu_eq]; exact Finset.mem_biUnion.2 ⟨j', Finset.mem_univ _, hj'⟩)
      · rw [if_neg h] at hj'
        exact Or.inr (by rw [hinv.hbu_eq]; exact Finset.mem_biUnion.2 ⟨j', Finset.mem_univ _, hj'⟩)
  · intro j; simp only [prefixStepFn, dif_pos ht]; ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    by_cases hj : j = slotJ ht
    · rw [if_pos hj]; simp only [hj, Finset.mem_insert, and_true]
      constructor
      · rintro (rfl | hx)
        · exact ⟨idx0, by simp [idx0]⟩
        · rw [hinv.hlayer_eq, Finset.mem_biUnion] at hx
          obtain ⟨idx', _, hidx'⟩ := hx
          refine ⟨idx', ?_⟩
          by_cases h : idx' = slotStFin ht
          · rw [if_pos h]; exact Finset.mem_insert_of_mem hidx'
          · rw [if_neg h]; exact hidx'
      · rintro ⟨idx', hidx'⟩
        by_cases h : idx' = slotStFin ht
        · rw [if_pos h, Finset.mem_insert] at hidx'
          rcases hidx' with rfl | hidx'
          · exact Or.inl rfl
          · exact Or.inr (by rw [hinv.hlayer_eq]; exact Finset.mem_biUnion.2 ⟨idx', Finset.mem_univ _, hidx'⟩)
        · rw [if_neg h] at hidx'
          exact Or.inr (by rw [hinv.hlayer_eq]; exact Finset.mem_biUnion.2 ⟨idx', Finset.mem_univ _, hidx'⟩)
    · rw [if_neg hj]
      simp only [hj, and_false, ↓reduceIte, hinv.hlayer_eq j, Finset.mem_biUnion, Finset.mem_univ, true_and]
  · intro j
    have hle : ((prefixStepFn (b0 := b0) t s a).layer j).card ≤
        ∑ idx : Fin N_st, ((prefixStepFn (b0 := b0) t s a).step idx j).card := by
      have hsub : (prefixStepFn (b0 := b0) t s a).layer j ⊆
          Finset.univ.biUnion (fun idx : Fin N_st => (prefixStepFn (b0 := b0) t s a).step idx j) := by
        intro x hx; simp only [prefixStepFn, dif_pos ht] at hx ⊢
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        by_cases hj : j = slotJ ht
        · rw [if_pos hj, Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact ⟨idx0, by simp [idx0, hj]⟩
          · rw [hinv.hlayer_eq, Finset.mem_biUnion] at hx
            obtain ⟨idx', _, hidx'⟩ := hx
            refine ⟨idx', ?_⟩
            by_cases h : idx' = slotStFin ht
            · rw [if_pos ⟨h, hj⟩]; exact Finset.mem_insert_of_mem hidx'
            · rw [if_neg (fun hh => h hh.1)]; exact hidx'
        · rw [if_neg hj] at hx
          rw [hinv.hlayer_eq j, Finset.mem_biUnion] at hx
          obtain ⟨idx', _, hidx'⟩ := hx; exact ⟨idx', by simp [hj, hidx']⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hterm : ∀ idx : Fin N_st, ((prefixStepFn (b0 := b0) t s a).step idx j).card ≤ b0 := by
      intro idx; rw [hstep_card_new idx j]
      let S := (Finset.range (t + 1)).filter (fun t' => ∃ h : t' < (rE / 2) * (N_st * b0),
        slotJ h = j ∧ slotStFin h = idx)
      have hsub : S ⊆ Finset.univ.image (fun r : Fin b0 => slotEnc j idx r) := by
        intro t' ht'
        obtain ⟨_, h', hj', hi'⟩ := Finset.mem_filter.1 ht'
        exact Finset.mem_image.2 ⟨slotR h', Finset.mem_univ _, by rw [← hj', ← hi', slotEnc_decode h']⟩
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
    calc ((prefixStepFn (b0 := b0) t s a).layer j).card
        ≤ ∑ idx : Fin N_st, ((prefixStepFn (b0 := b0) t s a).step idx j).card := hle
      _ ≤ ∑ _idx : Fin N_st, b0 := Finset.sum_le_sum fun idx _ => hterm idx
      _ = N_st * b0 := by simp
  · intro idx j x hx; simp only [prefixStepFn, dif_pos ht] at hx
    by_cases hmatch : idx = slotStFin ht ∧ j = slotJ ht
    · rw [if_pos hmatch, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · rw [hmatch.1]; exact ⟨ha1_f.1, ha2_f.1⟩
      · exact hinv.hstep_clusters idx j x hx
    · rw [if_neg hmatch] at hx; exact hinv.hstep_clusters idx j x hx
  · intro idx1 idx2 j1 j2 hne; simp only [prefixStepFn, dif_pos ht]
    by_cases h1 : idx1 = slotStFin ht ∧ j1 = slotJ ht
    · have h2 : ¬ (idx2 = slotStFin ht ∧ j2 = slotJ ht) := fun ⟨hi, hj⟩ => hne (by ext <;> simp [h1.1, h1.2, hi, hj])
      rw [if_pos h1, if_neg h2, Finset.disjoint_insert_left]
      exact ⟨haNotStep idx2 j2, hinv.hstep_disj idx1 idx2 j1 j2 hne⟩
    · by_cases h2 : idx2 = slotStFin ht ∧ j2 = slotJ ht
      · rw [if_neg h1, if_pos h2, Finset.disjoint_insert_right]
        exact ⟨haNotStep idx1 j1, hinv.hstep_disj idx1 idx2 j1 j2 hne⟩
      · rw [if_neg h1, if_neg h2]; exact hinv.hstep_disj idx1 idx2 j1 j2 hne
  · intro j v; simp only [prefixStepFn, dif_pos ht]
    by_cases hj : j = slotJ ht
    · rw [if_pos hj, dOut_insert_eq _ _ (haNotLay _), dIn_insert_eq _ _ (haNotLay _)]
      by_cases h1 : a.1 = v
      · have h2 : a.2 ≠ v := fun h => ha_ne (h1.trans h.symm)
        have hnf : v ∉ forbLay s (slotJ ht) := fun h => ha1_nf (Or.inr (h1 ▸ h))
        simp only [forbLay, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hnf
        rw [hj, if_pos h1, if_neg h2]; omega
      · by_cases h2 : a.2 = v
        · have hnf : v ∉ forbLay s (slotJ ht) := fun h => ha2_nf (Or.inr (h2 ▸ h))
          simp only [forbLay, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hnf
          rw [hj, if_neg h1, if_pos h2]; omega
        · rw [if_neg h1, if_neg h2]; have := hinv.hlayer_deg j v; omega
    · rw [if_neg hj]; exact hinv.hlayer_deg j v
  · intro j v hpos; simp only [prefixStepFn, dif_pos ht] at hpos
    by_cases hj : j = slotJ ht
    · rw [if_pos hj, dOut_insert_eq _ _ (haNotLay _), dIn_insert_eq _ _ (haNotLay _)] at hpos
      by_cases h1 : a.1 = v
      · rw [hj, ← h1]; exact ha1_f.2
      · by_cases h2 : a.2 = v
        · rw [hj, ← h2]; exact ha2_f.2
        · simp only [h1, h2, ↓reduceIte, add_zero] at hpos; exact hinv.hlayer_EQ j v hpos
    · rw [if_neg hj] at hpos; exact hinv.hlayer_EQ j v hpos
  · intro v; simp only [prefixStepFn, dif_pos ht]
    rw [dOut_insert_eq _ _ haNotBu, dIn_insert_eq _ _ haNotBu]
    by_cases h1 : a.1 = v
    · have h2 : a.2 ≠ v := fun h => ha_ne (h1.trans h.symm)
      have hnf : v ∉ forbDeg rE s := fun h => ha1_nf (Or.inl (h1 ▸ h))
      simp only [forbDeg, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnf
      rw [if_pos h1, if_neg h2]; omega
    · by_cases h2 : a.2 = v
      · have hnf : v ∉ forbDeg rE s := fun h => ha2_nf (Or.inl (h2 ▸ h))
        simp only [forbDeg, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnf
        rw [if_neg h1, if_pos h2]; omega
      · rw [if_neg h1, if_neg h2]; have := hinv.hbu_deg v; omega

/-- Upper bound on forbidden vertices `|forbDeg ∪ forbLay|` when `rE ≥ 2000`. -/
lemma forb_card_le {L rE N_st b0 : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (eSt : Fin N_st ≃ StepIdx len)
    (D Be Bq : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (E Q : Fin rE → Finset (V × V))
    (hrE_ge : 2000 ≤ rE) (t : ℕ) (ht : t ≤ (rE / 2) * (N_st * b0))
    (s : PrefixState V (rE / 2) N_st)
    (hinv : PrefixInv (b0 := b0) hL len seq eSt D Be Bq V0 Vc E Q t s) (j : Fin (rE / 2)) :
    ((forbDeg rE s ∪ forbLay s j).card : ℝ) ≤ (1502 : ℝ) * ((N_st * b0 : ℕ) : ℝ) := by
  classical
  have h1 : (forbDeg rE s).card * (rE / 1000) ≤ 2 * s.bu.card := by
    calc (forbDeg rE s).card * (rE / 1000)
        = ∑ _v ∈ forbDeg rE s, (rE / 1000) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ forbDeg rE s, (dOut s.bu v + dIn s.bu v) :=
          Finset.sum_le_sum fun v hv => (Finset.mem_filter.1 hv).2
      _ ≤ ∑ v : V, (dOut s.bu v + dIn s.bu v) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = 2 * s.bu.card := sum_deg_eq_two_mul_card s.bu
  have h2 : 2 * s.bu.card ≤ 1500 * (rE / 1000) * (N_st * b0) := by
    have hK : 2 * (rE / 2) ≤ 1500 * (rE / 1000) := by omega
    calc 2 * s.bu.card = 2 * t := by rw [hinv.hbu_card]
      _ ≤ 2 * ((rE / 2) * (N_st * b0)) := Nat.mul_le_mul_left 2 ht
      _ = (2 * (rE / 2)) * (N_st * b0) := by ring
      _ ≤ (1500 * (rE / 1000)) * (N_st * b0) := Nat.mul_le_mul_right _ hK
  have hrpos : 0 < rE / 1000 := by omega
  have hdeg_le : (forbDeg rE s).card ≤ 1500 * (N_st * b0) := by
    have : (forbDeg rE s).card * (rE / 1000) ≤ (1500 * (N_st * b0)) * (rE / 1000) := by
      have := le_trans h1 h2; linarith
    exact Nat.le_of_mul_le_mul_right this hrpos
  have hlay_le : (forbLay s j).card ≤ 2 * (N_st * b0) :=
    le_trans (touched_card_le_two_mul_card (s.layer j)) (Nat.mul_le_mul_left 2 (hinv.hlayer_card j))
  have hunion : (forbDeg rE s ∪ forbLay s j).card ≤ 1502 * (N_st * b0) := by
    have := Finset.card_union_le (forbDeg rE s) (forbLay s j); omega
  exact_mod_cast hunion

end SlotState

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu
