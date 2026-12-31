import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc.RegularEmbed

/-!
# Greedy construction of the universal-walk chord-sequence pool `Bu`

Given a universal walk `U : IsUniversalWalk hL R (ν / 2) ℓ0` and a bundle count `Nu`,
greedily embeds `L * Nu` pairwise arc-disjoint chord-sequence copies `P i s ⊆ D \ (Be ∪ Bq)`
satisfying `IsChordSeqCopyV2` and `dOut Bu v + dIn Bu v ≤ rE / 16` for every `v ∉ V0`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux

section ChordPool

variable {V : Type} [Fintype V] [DecidableEq V]

private def chordSeqEdgeList {L : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (i : Fin L) : List (Fin L × Fin L) :=
  (List.finRange (len i)).map (fun j =>
    (cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩),
     seq i ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))

private lemma chordSeqEdgeList_countP_fst {L : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (i c : Fin L) :
    (chordSeqEdgeList hL len seq i).countP (fun p => decide (p.1 = c)) =
    chordSeqOut hL len seq i c := by
  classical
  unfold chordSeqEdgeList chordSeqOut
  rw [List.countP_map]
  have hlen : (Finset.univ.filter (fun j : Fin (len i) =>
      cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c)).card =
      ((List.finRange (len i)).filter (fun j : Fin (len i) =>
        decide (cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c))).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext j
    simp [List.mem_toFinset, List.mem_filter, List.mem_finRange]
  rw [hlen, List.countP_eq_length_filter]; rfl

private lemma chordSeqEdgeList_countP_snd {L : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (i c : Fin L) :
    (chordSeqEdgeList hL len seq i).countP (fun p => decide (p.2 = c)) =
    chordSeqIn hL len seq i c := by
  classical
  unfold chordSeqEdgeList chordSeqIn
  rw [List.countP_map]
  have hlen : (Finset.univ.filter (fun j : Fin (len i) =>
      seq i ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = c)).card =
      ((List.finRange (len i)).filter (fun j : Fin (len i) =>
        decide (seq i ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = c))).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext j
    simp [List.mem_toFinset, List.mem_filter, List.mem_finRange]
  rw [hlen, List.countP_eq_length_filter]; rfl

private lemma sum_deg_eq_two_mul_card (B : Finset (V × V)) :
    ∑ v : V, (dOut B v + dIn B v) = 2 * B.card := by
  classical
  have h1 : ∑ v : V, dOut B v = B.card := by
    have hbi : B = (Finset.univ : Finset V).biUnion (fun v => B.filter (fun a => a.1 = v)) := by
      ext a; simp [Finset.mem_biUnion, Finset.mem_filter]
    conv_rhs => rw [hbi]
    rw [Finset.card_biUnion]
    · rfl
    · intro u _ w _ huw; rw [Finset.disjoint_left]; intro a ha hb
      exact huw ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  have h2 : ∑ v : V, dIn B v = B.card := by
    have hbi : B = (Finset.univ : Finset V).biUnion (fun v => B.filter (fun a => a.2 = v)) := by
      ext a; simp [Finset.mem_biUnion, Finset.mem_filter]
    conv_rhs => rw [hbi]
    rw [Finset.card_biUnion]
    · rfl
    · intro u _ w _ huw; rw [Finset.disjoint_left]; intro a ha hb
      exact huw ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  rw [Finset.sum_add_distrib, h1, h2]; omega

/-- Greedily construct `L * Nu` pairwise arc-disjoint chord-sequence copies `P i s` in
`D \ (Be ∪ Bq)` with total semidegree `dOut Bu v + dIn Bu v ≤ rE / 16`. -/
theorem build_chord_pool {L m : ℕ} (hL : 0 < L) {ε d ν : ℝ} {ℓ0 : ℕ}
    (hd0 : 0 < d) (hε_d : ε ≤ d / 2) (hε_half : ε ≤ 1 / 2) (hm : 0 < m) (hν : 0 < ν)
    (D Be Bq : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (R : Finset (Fin L × Fin L))
    (U : IsUniversalWalk hL R (ν / 2) ℓ0)
    (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hR_loopless : IsLooplessDigraph R)
    (hR_reg : ∀ p ∈ R, IsEpsRegular ε D (Vc p.1) (Vc p.2) ∧ d ≤ pairDensity D (Vc p.1) (Vc p.2))
    (hBe_V0 : ∀ a ∈ Be, a.1 ∈ V0 ∨ a.2 ∈ V0)
    (hBq_pair : ∀ p ∈ R, (pairArcCard Bq (Vc p.1) (Vc p.2) : ℝ) ≤ (d / 16) * (m : ℝ) ^ 2)
    (rE Nu : ℕ) (hrE16 : 1 ≤ rE / 16)
    (hNu_pair : (L : ℝ) * (Nu : ℝ) * (6 / ν) < (d / 16) * (m : ℝ) ^ 2)
    (hNu_deg : 2 * ((L : ℝ) * (Nu : ℝ) * (6 / ν)) ≤ ((m : ℝ) / 4) * ((rE / 16 : ℕ) : ℝ))
    (hstep_small : (12 / ν : ℝ) ≤ (m : ℝ) / 4) :
    ∃ (Bu : Finset (V × V)) (P : Fin L → Fin Nu → Finset (V × V)),
      Bu ⊆ D ∧
      Disjoint Be Bu ∧
      Disjoint Bq Bu ∧
      (∀ a ∈ Bu, a.1 ∉ V0 ∧ a.2 ∉ V0) ∧
      (∀ (i1 i2 : Fin L) (s1 s2 : Fin Nu), (i1, s1) ≠ (i2, s2) → Disjoint (P i1 s1) (P i2 s2)) ∧
      Bu = Finset.univ.biUnion (fun i : Fin L => Finset.univ.biUnion (P i)) ∧
      (∀ (i : Fin L) (s : Fin Nu), IsChordSeqCopyV2 hL V0 Vc U i (P i s)) ∧
      (∀ v : V, v ∉ V0 → dOut Bu v + dIn Bu v ≤ rE / 16) := by
  classical
  -- Induction over `S : Finset (Fin L × Fin Nu)`.
  have hlen_le : ∀ i : Fin L, (U.len i : ℝ) ≤ 6 / ν := fun i => by
    have := U.len_bound i
    have hdiv : (3 : ℝ) / (ν / 2) = 6 / ν := by field_simp; ring
    linarith
  have hind : ∀ S : Finset (Fin L × Fin Nu),
      ∃ F : Fin L × Fin Nu → Finset (V × V),
        (∀ x ∈ S, F x ⊆ D) ∧
        (∀ x ∈ S, Disjoint Be (F x)) ∧
        (∀ x ∈ S, Disjoint Bq (F x)) ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (F x) (F y)) ∧
        (∀ x ∈ S, IsChordSeqCopyV2 hL V0 Vc U x.1 (F x)) ∧
        (∀ x ∈ S, (F x).card ≤ U.len x.1) ∧
        (∀ v : V, dOut (S.biUnion F) v + dIn (S.biUnion F) v ≤ rE / 16) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => ∅, by simp, by simp, by simp, by simp, by simp, by simp,
        fun _ => by simp [dOut, dIn]⟩
    | @insert x S hxS ih =>
      obtain ⟨F, hFD, hFBe, hFBq, hFdisj, hFcopy, hFcard, hFdeg⟩ := ih
      let B : Finset (V × V) := S.biUnion F
      have hBcard : (B.card : ℝ) ≤ (L : ℝ) * (Nu : ℝ) * (6 / ν) := by
        have h1 : B.card ≤ ∑ y ∈ S, (F y).card := Finset.card_biUnion_le
        have h2 : (∑ y ∈ S, (F y).card : ℝ) ≤ ∑ _y ∈ S, (6 / ν) := by
          push_cast
          exact Finset.sum_le_sum fun y hy => le_trans (by exact_mod_cast hFcard y hy) (hlen_le y.1)
        have hS_le : (S.card : ℝ) ≤ (L : ℝ) * (Nu : ℝ) := by
          have hcard_le : S.card ≤ Fintype.card (Fin L × Fin Nu) := Finset.card_le_univ S
          have hft : Fintype.card (Fin L × Fin Nu) = L * Nu := by simp
          exact_mod_cast hft ▸ hcard_le
        calc (B.card : ℝ) ≤ (∑ y ∈ S, (F y).card : ℝ) := by exact_mod_cast h1
          _ ≤ ∑ _y ∈ S, (6 / ν) := h2
          _ = (S.card : ℝ) * (6 / ν) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (L : ℝ) * (Nu : ℝ) * (6 / ν) := mul_le_mul_of_nonneg_right hS_le (by positivity)
      let BadA : Finset (V × V) := Be ∪ Bq ∪ B
      have hBad_pair : ∀ p ∈ R, (pairArcCard BadA (Vc p.1) (Vc p.2) : ℝ) < (d / 8) * (m : ℝ) ^ 2 := by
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
          have : pairArcCard BadA (Vc p.1) (Vc p.2) ≤ pairArcCard Bq (Vc p.1) (Vc p.2) + B.card := by
            omega
          exact_mod_cast this
        linarith [hBq_pair p hp]
      let ForbV : Finset V := Finset.univ.filter (fun v : V => rE / 16 ≤ dOut B v + dIn B v)
      have hForb_le : (ForbV.card : ℝ) ≤ (m : ℝ) / 4 := by
        have hsum_ge : ForbV.card * (rE / 16) ≤ 2 * B.card := by
          calc ForbV.card * (rE / 16)
              = ∑ _v ∈ ForbV, (rE / 16) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ v ∈ ForbV, (dOut B v + dIn B v) :=
                Finset.sum_le_sum fun v hv => (Finset.mem_filter.1 hv).2
            _ ≤ ∑ v : V, (dOut B v + dIn B v) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            _ = 2 * B.card := sum_deg_eq_two_mul_card B
        have hr16_pos : (0 : ℝ) < ((rE / 16 : ℕ) : ℝ) := by exact_mod_cast hrE16
        have h1 : (ForbV.card : ℝ) * ((rE / 16 : ℕ) : ℝ) ≤ ((m : ℝ) / 4) * ((rE / 16 : ℕ) : ℝ) := by
          calc (ForbV.card : ℝ) * ((rE / 16 : ℕ) : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast hsum_ge
            _ ≤ 2 * ((L : ℝ) * (Nu : ℝ) * (6 / ν)) := by linarith
            _ ≤ ((m : ℝ) / 4) * ((rE / 16 : ℕ) : ℝ) := hNu_deg
        exact le_of_mul_le_mul_right h1 hr16_pos
      let edges := chordSeqEdgeList hL U.len U.seq x.1
      have hedges_R : ∀ p ∈ edges, p ∈ R := by
        intro p hp; unfold edges chordSeqEdgeList at hp
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hp
        exact (U.chord x.1).edges j
      have hroom : ∀ c : Fin L,
          (((Vc c).filter (fun v => v ∈ ForbV)).card +
            edges.countP (fun p => decide (p.1 = c)) +
            edges.countP (fun p => decide (p.2 = c)) : ℝ) ≤ (m : ℝ) / 2 := by
        intro c
        have hf1 : ((Vc c).filter (fun v => v ∈ ForbV)).card ≤ ForbV.card :=
          Finset.card_le_card fun v hv => (Finset.mem_filter.1 hv).2
        have hc1 : edges.countP (fun p => decide (p.1 = c)) ≤ U.len x.1 := by
          calc edges.countP (fun p => decide (p.1 = c)) ≤ edges.length := List.countP_le_length _
            _ = U.len x.1 := by simp [edges, chordSeqEdgeList]
        have hc2 : edges.countP (fun p => decide (p.2 = c)) ≤ U.len x.1 := by
          calc edges.countP (fun p => decide (p.2 = c)) ≤ edges.length := List.countP_le_length _
            _ = U.len x.1 := by simp [edges, chordSeqEdgeList]
        have hf1_r : (((Vc c).filter (fun v => v ∈ ForbV)).card : ℝ) ≤ (ForbV.card : ℝ) := by
          exact_mod_cast hf1
        have hc1_r : (edges.countP (fun p => decide (p.1 = c)) : ℝ) ≤ (U.len x.1 : ℝ) := by
          exact_mod_cast hc1
        have hc2_r : (edges.countP (fun p => decide (p.2 = c)) : ℝ) ≤ (U.len x.1 : ℝ) := by
          exact_mod_cast hc2
        have h26 : 2 * (6 / ν) = 12 / ν := by ring
        linarith [hlen_le x.1]
      obtain ⟨M, hMD, hMBad, hMnoV0, hMnoF, hMdeg, hMcard, hMout, hMin⟩ :=
        embed_edge_list_matching hd0 hε_d hε_half hm D BadA V0 Vc R
          hVc_card hVc_disj hV0_disj hR_loopless hR_reg hBad_pair ForbV edges hedges_R hroom
      have hM_Be : Disjoint Be M := (Finset.disjoint_union_right.1 (Finset.disjoint_union_right.1 hMBad).1).1.symm
      have hM_Bq : Disjoint Bq M := (Finset.disjoint_union_right.1 (Finset.disjoint_union_right.1 hMBad).1).2.symm
      have hM_B : Disjoint M B := (Finset.disjoint_union_right.1 hMBad).2
      have hM_copy : IsChordSeqCopyV2 hL V0 Vc U x.1 M := by
        refine ⟨fun u v huv => hMnoV0 (u, v) huv, hMdeg, ?_, ?_⟩
        · intro c; rw [hMout c]; exact chordSeqEdgeList_countP_fst hL U.len U.seq x.1 c
        · intro c; rw [hMin c]; exact chordSeqEdgeList_countP_snd hL U.len U.seq x.1 c
      have hM_card : M.card ≤ U.len x.1 := by
        rw [hMcard]; simp [edges, chordSeqEdgeList]
      let F' : Fin L × Fin Nu → Finset (V × V) := fun y => if y = x then M else F y
      have hbi' : (insert x S).biUnion F' = M ∪ B := by
        rw [Finset.biUnion_insert]
        have hFx : F' x = M := if_pos rfl
        rw [hFx]
        congr 1; refine Finset.biUnion_congr rfl fun y hy => ?_
        have hne : y ≠ x := fun h => hxS (h ▸ hy)
        simp [F', hne]
      refine ⟨F', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro y hy; rcases Finset.mem_insert.1 hy with rfl | hyS
        · simpa [F'] using hMD
        · have hne : y ≠ x := fun h => hxS (h ▸ hyS)
          simpa [F', hne] using hFD y hyS
      · intro y hy; rcases Finset.mem_insert.1 hy with rfl | hyS
        · simpa [F'] using hM_Be
        · have hne : y ≠ x := fun h => hxS (h ▸ hyS)
          simpa [F', hne] using hFBe y hyS
      · intro y hy; rcases Finset.mem_insert.1 hy with rfl | hyS
        · simpa [F'] using hM_Bq
        · have hne : y ≠ x := fun h => hxS (h ▸ hyS)
          simpa [F', hne] using hFBq y hyS
      · intro y hy z hz hyz
        rcases Finset.mem_insert.1 hy with rfl | hyS <;>
        rcases Finset.mem_insert.1 hz with rfl | hzS
        · exact absurd rfl hyz
        · have hne : z ≠ y := hyz.symm
          simp only [F', ↓reduceIte, hne]
          exact Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem F hzS) hM_B
        · have hne : y ≠ z := hyz
          simp only [F', ↓reduceIte, hne]
          exact (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem F hyS) hM_B).symm
        · have hny : y ≠ x := fun h => hxS (h ▸ hyS)
          have hnz : z ≠ x := fun h => hxS (h ▸ hzS)
          simp only [F', hny, hnz, ↓reduceIte]
          exact hFdisj y hyS z hzS hyz
      · intro y hy; rcases Finset.mem_insert.1 hy with rfl | hyS
        · simpa [F'] using hM_copy
        · have hne : y ≠ x := fun h => hxS (h ▸ hyS)
          simpa [F', hne] using hFcopy y hyS
      · intro y hy; rcases Finset.mem_insert.1 hy with rfl | hyS
        · simpa [F'] using hM_card
        · have hne : y ≠ x := fun h => hxS (h ▸ hyS)
          simpa [F', hne] using hFcard y hyS
      · intro v
        rw [hbi']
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
            · obtain ⟨a, ha⟩ := Finset.card_pos.1 ho
              rw [Finset.mem_filter] at ha
              exact ha.2 ▸ (hMnoF a ha.1).1
            · have hi : 0 < dIn M v := by omega
              obtain ⟨a, ha⟩ := Finset.card_pos.1 hi
              rw [Finset.mem_filter] at ha
              exact ha.2 ▸ (hMnoF a ha.1).2
          have hlt : dOut B v + dIn B v < rE / 16 := by
            by_contra hge; push_neg at hge
            exact hv_notF (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
          have := hMdeg v; omega
  obtain ⟨F, hFD, hFBe, hFBq, hFdisj, hFcopy, _, hFdeg⟩ := hind Finset.univ
  let P : Fin L → Fin Nu → Finset (V × V) := fun i s => F (i, s)
  let Bu : Finset (V × V) := Finset.univ.biUnion (fun i : Fin L => Finset.univ.biUnion (P i))
  have hBu_eq : Bu = (Finset.univ : Finset (Fin L × Fin Nu)).biUnion F := by
    ext a; simp [Bu, P, Finset.mem_biUnion]
  refine ⟨Bu, P, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · rw [hBu_eq, Finset.biUnion_subset]; intro x _; exact hFD x (Finset.mem_univ x)
  · rw [hBu_eq, Finset.disjoint_biUnion_right]; intro x _; exact hFBe x (Finset.mem_univ x)
  · rw [hBu_eq, Finset.disjoint_biUnion_right]; intro x _; exact hFBq x (Finset.mem_univ x)
  · intro a ha; rw [hBu_eq, Finset.mem_biUnion] at ha
    obtain ⟨x, _, hax⟩ := ha
    exact (hFcopy x (Finset.mem_univ x)).1 a.1 a.2 hax
  · intro i1 i2 s1 s2 hne
    exact hFdisj (i1, s1) (Finset.mem_univ _) (i2, s2) (Finset.mem_univ _) hne
  · intro i s; exact hFcopy (i, s) (Finset.mem_univ _)
  · intro v _; rw [hBu_eq]; exact hFdeg v

end ChordPool

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc
