import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV2Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.CleanBu.LayerPool

/-!
# Greedy layered chord-bundle pool builder `build_layered_chord_pool`
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.CleanBu

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV2Aux

section BuildPool

variable {V : Type} [Fintype V] [DecidableEq V]

private def slotLayer {rE b0 : ℕ} (hb0 : 0 < b0) (s : Fin ((rE - rE / 2) * b0)) : Fin rE :=
  ⟨rE / 2 + s.1 / b0, by
    have hs2 : s.1 < b0 * (rE - rE / 2) := Nat.lt_of_lt_of_eq s.2 (mul_comm _ _)
    have hq : s.1 / b0 < rE - rE / 2 := Nat.div_lt_of_lt_mul hs2
    omega⟩

private lemma slotLayer_eq_iff {rE b0 : ℕ} (hb0 : 0 < b0)
    (s : Fin ((rE - rE / 2) * b0)) (j : Fin rE) :
    slotLayer hb0 s = j ↔
      rE / 2 ≤ j.1 ∧ (j.1 - rE / 2) * b0 ≤ s.1 ∧ s.1 < (j.1 - rE / 2 + 1) * b0 := by
  constructor
  · intro h
    have hv : rE / 2 + s.1 / b0 = j.1 := congrArg Fin.val h
    have h1 : rE / 2 ≤ j.1 := hv ▸ Nat.le_add_right _ _
    have hq : s.1 / b0 = j.1 - rE / 2 := by
      have := congrArg (fun t => t - rE / 2) hv
      simpa [Nat.add_sub_cancel_left] using this
    refine ⟨h1, ?_, ?_⟩
    · rw [← hq, mul_comm]; exact Nat.mul_div_le s.1 b0
    · have hmul : (j.1 - rE / 2 + 1) * b0 = b0 * (s.1 / b0) + b0 := by
        rw [← hq, add_mul, one_mul, mul_comm]
      rw [hmul]
      have hmod := Nat.div_add_mod s.1 b0
      have hlt := Nat.mod_lt s.1 hb0
      omega
  · rintro ⟨h1, hlo, hhi⟩
    apply Fin.ext
    change rE / 2 + s.1 / b0 = j.1
    have hge : j.1 - rE / 2 ≤ s.1 / b0 := (Nat.le_div_iff_mul_le hb0).2 hlo
    have hlt : s.1 / b0 < j.1 - rE / 2 + 1 := (Nat.div_lt_iff_lt_mul hb0).2 hhi
    omega

private lemma filter_slotLayer_card_le {L rE b0 : ℕ} (hb0 : 0 < b0)
    (S : Finset (Fin L × Fin ((rE - rE / 2) * b0))) (j : Fin rE) :
    (S.filter (fun y => slotLayer hb0 y.2 = j)).card ≤ L * b0 := by
  classical
  let T := (Finset.univ : Finset (Fin ((rE - rE / 2) * b0))).filter (fun s => slotLayer hb0 s = j)
  have hsub : S.filter (fun y => slotLayer hb0 y.2 = j) ⊆ (Finset.univ : Finset (Fin L)) ×ˢ T := by
    intro y hy; rw [Finset.mem_filter] at hy
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy.2⟩⟩
  have hT : T.card ≤ b0 := by
    let lo := (j.1 - rE / 2) * b0
    have hinj : T.card ≤ (Finset.Ico lo (lo + b0)).card := by
      refine Finset.card_le_card_of_injOn (fun s => s.1) ?_ ?_
      · intro s hs
        rw [Finset.mem_filter] at hs
        have ⟨_, hlo, hhi⟩ := (slotLayer_eq_iff hb0 s j).1 hs.2
        rw [Finset.mem_Ico]
        exact ⟨hlo, by dsimp only [lo]; nlinarith⟩
      · intro s1 _ s2 _ h; exact Fin.ext h
    simpa [Nat.card_Ico] using hinj
  calc (S.filter (fun y => slotLayer hb0 y.2 = j)).card
      ≤ ((Finset.univ : Finset (Fin L)) ×ˢ T).card := Finset.card_le_card hsub
    _ = L * T.card := by rw [Finset.card_product]; simp
    _ ≤ L * b0 := Nat.mul_le_mul_left L hT

/-- Greedily construct `Bu'` and `P'` with `Nu' = (rE - rE / 2) * b0` such that each layer
`layerBu b0 P' j` is vertex-disjoint from `E j ∪ Q j` and has `dOut + dIn ≤ 1`. -/
theorem build_layered_chord_pool {L m : ℕ} (hL : 0 < L) {ε d ν : ℝ} {ℓ0 : ℕ}
    (hd0 : 0 < d) (hε_d4 : ε ≤ d / 4) (hm : 0 < m) (hν : 0 < ν)
    (D Be Bq : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (R : Finset (Fin L × Fin L))
    (U : IsUniversalWalk hL R (ν / 2) ℓ0)
    (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hR_loopless : IsLooplessDigraph R)
    (hR_reg : ∀ p ∈ R, IsEpsRegular ε D (Vc p.1) (Vc p.2) ∧ d ≤ pairDensity D (Vc p.1) (Vc p.2))
    (hBe_V0 : ∀ a ∈ Be, a.1 ∈ V0 ∨ a.2 ∈ V0)
    (rE b0 : ℕ) (hrE16 : 1 ≤ rE / 16) (hb0 : 0 < b0)
    (E Q : Fin rE → Finset (V × V))
    (hEQ_free : ∀ (j : Fin rE) (c : Fin L),
      (((Vc c).filter (fun v => 0 < dOut (E j ∪ Q j) v ∨ 0 < dIn (E j ∪ Q j) v)).card : ℝ) ≤
        (1 - d / 2) * (m : ℝ))
    (hBq_pair : ∀ p ∈ R, (pairArcCard Bq (Vc p.1) (Vc p.2) : ℝ) ≤ (d ^ 3 / 64) * (m : ℝ) ^ 2)
    (hNu_pair : (L : ℝ) * (((rE - rE / 2) * b0 : ℕ) : ℝ) * (6 / ν) < (d ^ 3 / 64) * (m : ℝ) ^ 2)
    (hNu_deg : 2 * ((L : ℝ) * (((rE - rE / 2) * b0 : ℕ) : ℝ) * (6 / ν)) ≤
      (d / 16) * (m : ℝ) * ((rE / 16 : ℕ) : ℝ))
    (hLayer_small : 2 * ((L : ℝ) * (b0 : ℝ) * (6 / ν)) ≤ (d / 16) * (m : ℝ))
    (hstep_small : (12 / ν : ℝ) ≤ (d / 8) * (m : ℝ)) :
    let Nu' := (rE - rE / 2) * b0
    ∃ (Bu' : Finset (V × V)) (P' : Fin L → Fin Nu' → Finset (V × V)),
      Bu' ⊆ D ∧ Disjoint Be Bu' ∧ Disjoint Bq Bu' ∧
      (∀ a ∈ Bu', a.1 ∉ V0 ∧ a.2 ∉ V0) ∧
      (∀ (i1 i2 : Fin L) (s1 s2 : Fin Nu'), (i1, s1) ≠ (i2, s2) → Disjoint (P' i1 s1) (P' i2 s2)) ∧
      Bu' = Finset.univ.biUnion (fun i : Fin L => Finset.univ.biUnion (P' i)) ∧
      (∀ (i : Fin L) (s : Fin Nu'), IsChordSeqCopyV2 hL V0 Vc U i (P' i s)) ∧
      (∀ v : V, v ∉ V0 → dOut Bu' v + dIn Bu' v ≤ rE / 16) ∧
      (∀ (j : Fin rE) (v : V),
        dOut (layerBu b0 P' j) v + dIn (layerBu b0 P' j) v ≤ 1) ∧
      (∀ (j : Fin rE) (v : V),
        0 < dOut (layerBu b0 P' j) v ∨ 0 < dIn (layerBu b0 P' j) v →
        dOut (E j ∪ Q j) v = 0 ∧ dIn (E j ∪ Q j) v = 0) ∧
      (∀ (j : Fin rE), ((layerBu b0 P' j).card : ℝ) ≤ (L : ℝ) * (b0 : ℝ) * (6 / ν)) := by
  classical
  dsimp only
  set Nu' := (rE - rE / 2) * b0
  have hlen_le : ∀ i : Fin L, (U.len i : ℝ) ≤ 6 / ν := fun i => by
    have := U.len_bound i
    have hdiv : (3 : ℝ) / (ν / 2) = 6 / ν := by field_simp; ring
    linarith
  have hind : ∀ S : Finset (Fin L × Fin Nu'),
      ∃ F : Fin L × Fin Nu' → Finset (V × V),
        (∀ x ∈ S, F x ⊆ D) ∧ (∀ x ∈ S, Disjoint Be (F x)) ∧ (∀ x ∈ S, Disjoint Bq (F x)) ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (F x) (F y)) ∧
        (∀ x ∈ S, IsChordSeqCopyV2 hL V0 Vc U x.1 (F x)) ∧
        (∀ x ∈ S, (F x).card ≤ U.len x.1) ∧
        (∀ v : V, dOut (S.biUnion F) v + dIn (S.biUnion F) v ≤ rE / 16) ∧
        (∀ j : Fin rE, ∀ v : V,
          dOut ((S.filter (fun y => slotLayer hb0 y.2 = j)).biUnion F) v +
          dIn ((S.filter (fun y => slotLayer hb0 y.2 = j)).biUnion F) v ≤ 1) ∧
        (∀ x ∈ S, ∀ a ∈ F x,
          dOut (E (slotLayer hb0 x.2) ∪ Q (slotLayer hb0 x.2)) a.1 = 0 ∧
          dIn (E (slotLayer hb0 x.2) ∪ Q (slotLayer hb0 x.2)) a.1 = 0 ∧
          dOut (E (slotLayer hb0 x.2) ∪ Q (slotLayer hb0 x.2)) a.2 = 0 ∧
          dIn (E (slotLayer hb0 x.2) ∪ Q (slotLayer hb0 x.2)) a.2 = 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => ∅, by simp, by simp, by simp, by simp, by simp, by simp,
        fun _ => by simp [dOut, dIn], fun _ _ => by simp [dOut, dIn], by simp⟩
    | @insert x S hxS ih =>
      obtain ⟨F, hFD, hFBe, hFBq, hFdisj, hFcopy, hFcard, hFdeg, hFlayer, hFEQ⟩ := ih
      let B : Finset (V × V) := S.biUnion F
      let jx : Fin rE := slotLayer hb0 x.2
      let Sj : Finset (Fin L × Fin Nu') := S.filter (fun y => slotLayer hb0 y.2 = jx)
      let Bj : Finset (V × V) := Sj.biUnion F
      have hBcard : (B.card : ℝ) ≤ (L : ℝ) * (Nu' : ℝ) * (6 / ν) := by
        have h1 : B.card ≤ ∑ y ∈ S, (F y).card := Finset.card_biUnion_le
        have h2 : (∑ y ∈ S, (F y).card : ℝ) ≤ ∑ _y ∈ S, (6 / ν) := by
          push_cast
          exact Finset.sum_le_sum fun y hy => le_trans (by exact_mod_cast hFcard y hy) (hlen_le y.1)
        have hS_le : (S.card : ℝ) ≤ (L : ℝ) * (Nu' : ℝ) := by
          have hcard_le : S.card ≤ Fintype.card (Fin L × Fin Nu') := Finset.card_le_univ S
          have hft : Fintype.card (Fin L × Fin Nu') = L * Nu' := by simp
          exact_mod_cast hft ▸ hcard_le
        calc (B.card : ℝ) ≤ (∑ y ∈ S, (F y).card : ℝ) := by exact_mod_cast h1
          _ ≤ ∑ _y ∈ S, (6 / ν) := h2
          _ = (S.card : ℝ) * (6 / ν) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (L : ℝ) * (Nu' : ℝ) * (6 / ν) := mul_le_mul_of_nonneg_right hS_le (by positivity)
      have hBjcard : (Bj.card : ℝ) ≤ (L : ℝ) * (b0 : ℝ) * (6 / ν) := by
        have h1 : Bj.card ≤ ∑ y ∈ Sj, (F y).card := Finset.card_biUnion_le
        have h2 : (∑ y ∈ Sj, (F y).card : ℝ) ≤ ∑ _y ∈ Sj, (6 / ν) := by
          push_cast
          exact Finset.sum_le_sum fun y hy =>
            le_trans (by exact_mod_cast hFcard y (Finset.mem_filter.1 hy).1) (hlen_le y.1)
        have hSj_r : (Sj.card : ℝ) ≤ (L : ℝ) * (b0 : ℝ) := by
          exact_mod_cast filter_slotLayer_card_le hb0 S jx
        calc (Bj.card : ℝ) ≤ (∑ y ∈ Sj, (F y).card : ℝ) := by exact_mod_cast h1
          _ ≤ ∑ _y ∈ Sj, (6 / ν) := h2
          _ = (Sj.card : ℝ) * (6 / ν) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (L : ℝ) * (b0 : ℝ) * (6 / ν) := mul_le_mul_of_nonneg_right hSj_r (by positivity)
      let BadA : Finset (V × V) := Be ∪ Bq ∪ B
      have hBad_pair : ∀ p ∈ R, (pairArcCard BadA (Vc p.1) (Vc p.2) : ℝ) < (d ^ 3 / 32) * (m : ℝ) ^ 2 := by
        intro p hp
        have hBe0 : pairArcCard Be (Vc p.1) (Vc p.2) = 0 := by
          unfold pairArcCard; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
          intro a ha ⟨h1, h2⟩
          rcases hBe_V0 a ha with h0 | h0
          · exact Finset.disjoint_left.1 (hV0_disj p.1) h0 h1
          · exact Finset.disjoint_left.1 (hV0_disj p.2) h0 h2
        have hB_le : pairArcCard B (Vc p.1) (Vc p.2) ≤ B.card := Finset.card_filter_le _ _
        have hunion_le : pairArcCard BadA (Vc p.1) (Vc p.2) ≤
            pairArcCard Be (Vc p.1) (Vc p.2) + pairArcCard Bq (Vc p.1) (Vc p.2) +
            pairArcCard B (Vc p.1) (Vc p.2) := by
          unfold pairArcCard BadA
          rw [Finset.filter_union, Finset.filter_union]
          exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have hunion_r : (pairArcCard BadA (Vc p.1) (Vc p.2) : ℝ) ≤
            (pairArcCard Bq (Vc p.1) (Vc p.2) : ℝ) + (B.card : ℝ) := by
          have : pairArcCard BadA (Vc p.1) (Vc p.2) ≤ pairArcCard Bq (Vc p.1) (Vc p.2) + B.card := by omega
          exact_mod_cast this
        linarith [hBq_pair p hp]
      let ForbDeg : Finset V := Finset.univ.filter (fun v : V => rE / 16 ≤ dOut B v + dIn B v)
      let ForbEQ : Finset V := Finset.univ.filter (fun v : V => 0 < dOut (E jx ∪ Q jx) v ∨ 0 < dIn (E jx ∪ Q jx) v)
      let ForbLay : Finset V := Finset.univ.filter (fun v : V => 0 < dOut Bj v ∨ 0 < dIn Bj v)
      let ForbV : Finset V := ForbDeg ∪ ForbEQ ∪ ForbLay
      have hForbDeg_le : (ForbDeg.card : ℝ) ≤ (d / 16) * (m : ℝ) := by
        have hsum_ge : ForbDeg.card * (rE / 16) ≤ 2 * B.card := by
          calc ForbDeg.card * (rE / 16)
              = ∑ _v ∈ ForbDeg, (rE / 16) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ v ∈ ForbDeg, (dOut B v + dIn B v) :=
                Finset.sum_le_sum fun v hv => (Finset.mem_filter.1 hv).2
            _ ≤ ∑ v : V, (dOut B v + dIn B v) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            _ = 2 * B.card := sum_deg_eq_two_mul_card B
        have hr16_pos : (0 : ℝ) < ((rE / 16 : ℕ) : ℝ) := by exact_mod_cast hrE16
        have h1 : (ForbDeg.card : ℝ) * ((rE / 16 : ℕ) : ℝ) ≤ (d / 16) * (m : ℝ) * ((rE / 16 : ℕ) : ℝ) := by
          calc (ForbDeg.card : ℝ) * ((rE / 16 : ℕ) : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast hsum_ge
            _ ≤ 2 * ((L : ℝ) * (Nu' : ℝ) * (6 / ν)) := by linarith
            _ ≤ (d / 16) * (m : ℝ) * ((rE / 16 : ℕ) : ℝ) := hNu_deg
        exact le_of_mul_le_mul_right h1 hr16_pos
      have hForbLay_le : (ForbLay.card : ℝ) ≤ (d / 16) * (m : ℝ) := by
        have h1 : (ForbLay.card : ℝ) ≤ 2 * (Bj.card : ℝ) := by
          exact_mod_cast touched_card_le_two_mul_card Bj
        linarith
      let edges := chordSeqEdgeList hL U.len U.seq x.1
      have hedges_R : ∀ p ∈ edges, p ∈ R := by
        intro p hp; unfold edges chordSeqEdgeList at hp
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hp
        exact (U.chord x.1).edges j
      have hroom : ∀ c : Fin L,
          (((Vc c).filter (fun v => v ∈ ForbV)).card +
            edges.countP (fun p => decide (p.1 = c)) +
            edges.countP (fun p => decide (p.2 = c)) : ℝ) ≤ (1 - d / 4) * (m : ℝ) := by
        intro c
        have hsub : (Vc c).filter (fun v => v ∈ ForbV) ⊆
            (Vc c).filter (fun v => v ∈ ForbEQ) ∪ (ForbDeg ∪ ForbLay) := by
          intro v hv; rw [Finset.mem_filter] at hv
          simp only [ForbV, Finset.mem_union] at hv ⊢
          rcases hv.2 with (h1 | h2) | h3
          · exact Or.inr (Or.inl h1)
          · exact Or.inl (Finset.mem_filter.2 ⟨hv.1, h2⟩)
          · exact Or.inr (Or.inr h3)
        have hcard_f : ((Vc c).filter (fun v => v ∈ ForbV)).card ≤
            ((Vc c).filter (fun v => v ∈ ForbEQ)).card + ForbDeg.card + ForbLay.card := by
          calc ((Vc c).filter (fun v => v ∈ ForbV)).card
              ≤ ((Vc c).filter (fun v => v ∈ ForbEQ) ∪ (ForbDeg ∪ ForbLay)).card := Finset.card_le_card hsub
            _ ≤ ((Vc c).filter (fun v => v ∈ ForbEQ)).card + (ForbDeg ∪ ForbLay).card := Finset.card_union_le _ _
            _ ≤ ((Vc c).filter (fun v => v ∈ ForbEQ)).card + (ForbDeg.card + ForbLay.card) :=
                Nat.add_le_add_left (Finset.card_union_le _ _) _
            _ = _ := by omega
        have hEQ_eq : (Vc c).filter (fun v => v ∈ ForbEQ) =
            (Vc c).filter (fun v => 0 < dOut (E jx ∪ Q jx) v ∨ 0 < dIn (E jx ∪ Q jx) v) := by
          ext v; simp [ForbEQ]
        have hcard_fr : (((Vc c).filter (fun v => v ∈ ForbV)).card : ℝ) ≤
            (((Vc c).filter (fun v => 0 < dOut (E jx ∪ Q jx) v ∨ 0 < dIn (E jx ∪ Q jx) v)).card : ℝ) +
            (ForbDeg.card : ℝ) + (ForbLay.card : ℝ) := by
          rw [← hEQ_eq]; exact_mod_cast hcard_f
        have hc1 : (edges.countP (fun p => decide (p.1 = c)) : ℝ) ≤ (U.len x.1 : ℝ) := by
          exact_mod_cast le_trans (List.countP_le_length _) (by simp [edges, chordSeqEdgeList])
        have hc2 : (edges.countP (fun p => decide (p.2 = c)) : ℝ) ≤ (U.len x.1 : ℝ) := by
          exact_mod_cast le_trans (List.countP_le_length _) (by simp [edges, chordSeqEdgeList])
        have h26 : 2 * (6 / ν) = 12 / ν := by ring
        linarith [hEQ_free jx c, hlen_le x.1]
      obtain ⟨M, hMD, hMBad, hMnoV0, hMnoF, hMdeg, hMcard, hMout, hMin⟩ :=
        embed_edge_list_matching_small hd0 hε_d4 hm D BadA V0 Vc R
          hVc_card hVc_disj hV0_disj hR_loopless hR_reg hBad_pair ForbV edges hedges_R hroom
      have hM_Be : Disjoint Be M := (Finset.disjoint_union_right.1 (Finset.disjoint_union_right.1 hMBad).1).1.symm
      have hM_Bq : Disjoint Bq M := (Finset.disjoint_union_right.1 (Finset.disjoint_union_right.1 hMBad).1).2.symm
      have hM_B : Disjoint M B := (Finset.disjoint_union_right.1 hMBad).2
      have hM_Bj : Disjoint M Bj := Finset.disjoint_of_subset_right
        (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.filter_subset _ _)) hM_B
      have hM_copy : IsChordSeqCopyV2 hL V0 Vc U x.1 M := by
        refine ⟨fun u v huv => hMnoV0 (u, v) huv, hMdeg, ?_, ?_⟩
        · intro c; rw [hMout c]; exact chordSeqEdgeList_countP_fst hL U.len U.seq x.1 c
        · intro c; rw [hMin c]; exact chordSeqEdgeList_countP_snd hL U.len U.seq x.1 c
      have hM_card : M.card ≤ U.len x.1 := by rw [hMcard]; simp [edges, chordSeqEdgeList]
      let F' : Fin L × Fin Nu' → Finset (V × V) := fun y => if y = x then M else F y
      have hbi' : (insert x S).biUnion F' = M ∪ B := by
        rw [Finset.biUnion_insert]
        have hFx : F' x = M := by simp [F']
        rw [hFx]
        congr 1; refine Finset.biUnion_congr rfl fun y hy => ?_
        have hne : y ≠ x := fun h => hxS (h ▸ hy); simp [F', hne]
      refine ⟨F', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro y hy; rcases Finset.mem_insert.1 hy with rfl | hyS
        · simpa [F'] using hMD
        · have hne : y ≠ x := fun h => hxS (h ▸ hyS); simpa [F', hne] using hFD y hyS
      · intro y hy; rcases Finset.mem_insert.1 hy with rfl | hyS
        · simpa [F'] using hM_Be
        · have hne : y ≠ x := fun h => hxS (h ▸ hyS); simpa [F', hne] using hFBe y hyS
      · intro y hy; rcases Finset.mem_insert.1 hy with rfl | hyS
        · simpa [F'] using hM_Bq
        · have hne : y ≠ x := fun h => hxS (h ▸ hyS); simpa [F', hne] using hFBq y hyS
      · intro y hy z hz hyz
        rcases Finset.mem_insert.1 hy with rfl | hyS <;>
        rcases Finset.mem_insert.1 hz with rfl | hzS
        · exact absurd rfl hyz
        · have hne : z ≠ y := hyz.symm; simp only [F', ↓reduceIte, hne]
          exact Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem F hzS) hM_B
        · have hne : y ≠ z := hyz; simp only [F', ↓reduceIte, hne]
          exact (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem F hyS) hM_B).symm
        · have hny : y ≠ x := fun h => hxS (h ▸ hyS)
          have hnz : z ≠ x := fun h => hxS (h ▸ hzS)
          simp only [F', hny, hnz, ↓reduceIte]; exact hFdisj y hyS z hzS hyz
      · intro y hy; rcases Finset.mem_insert.1 hy with rfl | hyS
        · simpa [F'] using hM_copy
        · have hne : y ≠ x := fun h => hxS (h ▸ hyS); simpa [F', hne] using hFcopy y hyS
      · intro y hy; rcases Finset.mem_insert.1 hy with rfl | hyS
        · simpa [F'] using hM_card
        · have hne : y ≠ x := fun h => hxS (h ▸ hyS); simpa [F', hne] using hFcard y hyS
      · intro v; rw [hbi']
        have hout : dOut (M ∪ B) v = dOut M v + dOut B v := by
          unfold dOut; rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hM_B)]
        have hin : dIn (M ∪ B) v = dIn M v + dIn B v := by
          unfold dIn; rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hM_B)]
        rw [hout, hin]
        by_cases hM0 : dOut M v + dIn M v = 0
        · have hBv : dOut B v + dIn B v ≤ rE / 16 := hFdeg v
          omega
        · have hv_notF : v ∉ ForbV := by
            by_cases ho : 0 < dOut M v
            · obtain ⟨a, ha⟩ := Finset.card_pos.1 ho; rw [Finset.mem_filter] at ha
              exact ha.2 ▸ (hMnoF a ha.1).1
            · have hi : 0 < dIn M v := by omega
              obtain ⟨a, ha⟩ := Finset.card_pos.1 hi; rw [Finset.mem_filter] at ha
              exact ha.2 ▸ (hMnoF a ha.1).2
          have hlt : dOut B v + dIn B v < rE / 16 := by
            by_contra hge; push_neg at hge
            exact hv_notF (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)))
          have := hMdeg v; omega
      · intro j v
        by_cases hj : j = jx
        · subst hj
          have hfil : ((insert x S).filter (fun y => slotLayer hb0 y.2 = jx)).biUnion F' = M ∪ Bj := by
            rw [Finset.filter_insert, if_pos rfl, Finset.biUnion_insert]
            have hFx : F' x = M := by simp [F']
            rw [hFx]
            congr 1; refine Finset.biUnion_congr rfl fun y hy => ?_
            have hne : y ≠ x := fun h => hxS (h ▸ (Finset.mem_filter.1 hy).1)
            simp [F', hne]
          rw [hfil]
          have hout : dOut (M ∪ Bj) v = dOut M v + dOut Bj v := by
            unfold dOut; rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hM_Bj)]
          have hin : dIn (M ∪ Bj) v = dIn M v + dIn Bj v := by
            unfold dIn; rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hM_Bj)]
          rw [hout, hin]
          by_cases hM0 : dOut M v + dIn M v = 0
          · have hBjv : dOut Bj v + dIn Bj v ≤ 1 := hFlayer jx v
            omega
          · have hv_notF : v ∉ ForbV := by
              by_cases ho : 0 < dOut M v
              · obtain ⟨a, ha⟩ := Finset.card_pos.1 ho; rw [Finset.mem_filter] at ha
                exact ha.2 ▸ (hMnoF a ha.1).1
              · have hi : 0 < dIn M v := by omega
                obtain ⟨a, ha⟩ := Finset.card_pos.1 hi; rw [Finset.mem_filter] at ha
                exact ha.2 ▸ (hMnoF a ha.1).2
            have hBj0 : dOut Bj v = 0 ∧ dIn Bj v = 0 := by
              by_contra hpos; push_neg at hpos
              have hor : 0 < dOut Bj v ∨ 0 < dIn Bj v := by
                by_cases ho : 0 < dOut Bj v
                · exact Or.inl ho
                · exact Or.inr (Nat.pos_of_ne_zero (hpos (by omega)))
              exact hv_notF (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hor⟩))
            have := hMdeg v; omega
        · have hfil : ((insert x S).filter (fun y => slotLayer hb0 y.2 = j)).biUnion F' =
              (S.filter (fun y => slotLayer hb0 y.2 = j)).biUnion F := by
            rw [Finset.filter_insert, if_neg (Ne.symm hj)]
            refine Finset.biUnion_congr rfl fun y hy => ?_
            have hne : y ≠ x := fun h => hxS (h ▸ (Finset.mem_filter.1 hy).1)
            simp [F', hne]
          rw [hfil]; exact hFlayer j v
      · intro y hy a ha
        rcases Finset.mem_insert.1 hy with rfl | hyS
        · simp only [F', ↓reduceIte] at ha
          have ha1 := (hMnoF a ha).1
          have ha2 := (hMnoF a ha).2
          have h1 : ¬ (0 < dOut (E (slotLayer hb0 y.2) ∪ Q (slotLayer hb0 y.2)) a.1 ∨
              0 < dIn (E (slotLayer hb0 y.2) ∪ Q (slotLayer hb0 y.2)) a.1) := fun h =>
            ha1 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)))
          have h2 : ¬ (0 < dOut (E (slotLayer hb0 y.2) ∪ Q (slotLayer hb0 y.2)) a.2 ∨
              0 < dIn (E (slotLayer hb0 y.2) ∪ Q (slotLayer hb0 y.2)) a.2) := fun h =>
            ha2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)))
          exact ⟨by omega, by omega, by omega, by omega⟩
        · have hne : y ≠ x := fun h => hxS (h ▸ hyS)
          simp only [F', hne, ↓reduceIte] at ha
          exact hFEQ y hyS a ha
  obtain ⟨F, hFD, hFBe, hFBq, hFdisj, hFcopy, hFcard, hFdeg, hFlayer, hFEQ⟩ := hind Finset.univ
  let P' : Fin L → Fin Nu' → Finset (V × V) := fun i s => F (i, s)
  let Bu' : Finset (V × V) := Finset.univ.biUnion (fun i : Fin L => Finset.univ.biUnion (P' i))
  have hBu_eq : Bu' = (Finset.univ : Finset (Fin L × Fin Nu')).biUnion F := by
    ext a; simp [Bu', P', Finset.mem_biUnion]
  have hlayer_eq : ∀ j : Fin rE,
      layerBu b0 P' j = ((Finset.univ : Finset (Fin L × Fin Nu')).filter (fun y => slotLayer hb0 y.2 = j)).biUnion F := by
    intro j; ext a
    simp only [layerBu, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, P']
    by_cases hj : rE / 2 ≤ j.1
    · rw [if_pos hj]
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, s, ⟨hlo, hhi⟩, ha⟩
        exact ⟨(i, s), (slotLayer_eq_iff hb0 s j).2 ⟨hj, hlo, hhi⟩, ha⟩
      · rintro ⟨⟨i, s⟩, hs, ha⟩
        have ⟨_, hlo, hhi⟩ := (slotLayer_eq_iff hb0 s j).1 hs
        exact ⟨i, s, ⟨hlo, hhi⟩, ha⟩
    · rw [if_neg hj]
      simp only [Finset.not_mem_empty, false_iff, not_exists, not_and]
      intro y hy _
      exact hj ((slotLayer_eq_iff hb0 y.2 j).1 hy).1
  refine ⟨Bu', P', ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hBu_eq, Finset.biUnion_subset]; intro x _; exact hFD x (Finset.mem_univ x)
  · rw [hBu_eq, Finset.disjoint_biUnion_right]; intro x _; exact hFBe x (Finset.mem_univ x)
  · rw [hBu_eq, Finset.disjoint_biUnion_right]; intro x _; exact hFBq x (Finset.mem_univ x)
  · intro a ha; rw [hBu_eq, Finset.mem_biUnion] at ha
    obtain ⟨x, _, hax⟩ := ha; exact (hFcopy x (Finset.mem_univ x)).1 a.1 a.2 hax
  · intro i1 i2 s1 s2 hne; exact hFdisj (i1, s1) (Finset.mem_univ _) (i2, s2) (Finset.mem_univ _) hne
  · intro i s; exact hFcopy (i, s) (Finset.mem_univ _)
  · intro v _; rw [hBu_eq]; exact hFdeg v
  · intro j v; rw [hlayer_eq j]; exact hFlayer j v
  · intro j v hv
    rw [hlayer_eq j] at hv
    rcases hv with ho | hi
    · obtain ⟨a, ha⟩ := Finset.card_pos.1 ho
      rw [Finset.mem_filter, Finset.mem_biUnion] at ha
      obtain ⟨⟨y, hy, hay⟩, ha1⟩ := ha
      rw [Finset.mem_filter] at hy
      have h := hFEQ y (Finset.mem_univ _) a hay
      rw [hy.2, ha1] at h; exact ⟨h.1, h.2.1⟩
    · obtain ⟨a, ha⟩ := Finset.card_pos.1 hi
      rw [Finset.mem_filter, Finset.mem_biUnion] at ha
      obtain ⟨⟨y, hy, hay⟩, ha2⟩ := ha
      rw [Finset.mem_filter] at hy
      have h := hFEQ y (Finset.mem_univ _) a hay
      rw [hy.2, ha2] at h; exact ⟨h.2.2.1, h.2.2.2⟩
  · intro j
    rw [hlayer_eq j]
    let Sj := (Finset.univ : Finset (Fin L × Fin Nu')).filter (fun y => slotLayer hb0 y.2 = j)
    have h1 : (Sj.biUnion F).card ≤ ∑ y ∈ Sj, (F y).card := Finset.card_biUnion_le
    have h2 : (∑ y ∈ Sj, (F y).card : ℝ) ≤ ∑ _y ∈ Sj, (6 / ν) := by
      push_cast
      exact Finset.sum_le_sum fun y _ => le_trans (by exact_mod_cast hFcard y (Finset.mem_univ _)) (hlen_le y.1)
    have hSj_r : (Sj.card : ℝ) ≤ (L : ℝ) * (b0 : ℝ) := by
      exact_mod_cast filter_slotLayer_card_le (L := L) hb0 (Finset.univ : Finset (Fin L × Fin Nu')) j
    calc ((Sj.biUnion F).card : ℝ) ≤ (∑ y ∈ Sj, (F y).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ _y ∈ Sj, (6 / ν) := h2
      _ = (Sj.card : ℝ) * (6 / ν) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (b0 : ℝ) * (6 / ν) := mul_le_mul_of_nonneg_right hSj_r (by positivity)

end BuildPool

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.CleanBu
