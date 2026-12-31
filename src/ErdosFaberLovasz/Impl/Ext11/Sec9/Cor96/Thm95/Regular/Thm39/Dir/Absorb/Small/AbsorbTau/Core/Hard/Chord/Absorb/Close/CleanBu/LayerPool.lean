import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV2Aux

/-!
# Layered greedy construction of clean chord-sequence bundles `Bu'`

Given an existing `BalancedNonCyclicCert` `(E, Q, Be, Bq)` and a per-layer bundle count `b0`,
greedily embeds `L * ((rE - rE / 2) * b0)` pairwise arc-disjoint chord-sequence copies
`P' i s ⊆ D \ (Be ∪ Bq)` partitioned into `rE - rE / 2` layers `layerBu b0 P' j`
(`j ∈ [rE / 2, rE)`), such that each layer is vertex-disjoint from `E j ∪ Q j` and has
semidegree `dOut + dIn ≤ 1`, while the total pool `Bu'` has `dOut Bu' v + dIn Bu' v ≤ rE / 16`.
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

section LayerPool

variable {V : Type} [Fintype V] [DecidableEq V]

def chordSeqEdgeList {L : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (i : Fin L) : List (Fin L × Fin L) :=
  (List.finRange (len i)).map (fun j =>
    (cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩),
     seq i ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩))

lemma chordSeqEdgeList_countP_fst {L : ℕ} (hL : 0 < L)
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

lemma chordSeqEdgeList_countP_snd {L : ℕ} (hL : 0 < L)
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

lemma sum_deg_eq_two_mul_card (B : Finset (V × V)) :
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

lemma touched_card_le_two_mul_card (B : Finset (V × V)) :
    (Finset.univ.filter (fun v : V => 0 < dOut B v ∨ 0 < dIn B v)).card ≤ 2 * B.card := by
  classical
  let T := Finset.univ.filter (fun v : V => 0 < dOut B v ∨ 0 < dIn B v)
  calc T.card = ∑ _v ∈ T, 1 := by simp
    _ ≤ ∑ v ∈ T, (dOut B v + dIn B v) :=
        Finset.sum_le_sum fun v hv => by
          have h := (Finset.mem_filter.1 hv).2; omega
    _ ≤ ∑ v : V, (dOut B v + dIn B v) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 2 * B.card := sum_deg_eq_two_mul_card B

/-- Inside an `(ε, ≥ d)`-regular pair `(A, B)` of equal size `m` with `ε ≤ d / 4`,
any subsets `X ⊆ A`, `Y ⊆ B` of size `≥ (d / 4) * m` contain at least `(d^3 / 32) * m^2`
arcs of `D`, hence at least one arc outside any `BadA` with strictly fewer arcs from `A` to `B`. -/
lemma exists_arc_in_regular_pair_small {ε d : ℝ} {m : ℕ}
    (hd0 : 0 < d) (hε_d4 : ε ≤ d / 4) (hm : 0 < m)
    {D BadA : Finset (V × V)} {A B X Y : Finset V}
    (hA : A.card = m) (hB : B.card = m)
    (hreg : IsEpsRegular ε D A B) (hdens : d ≤ pairDensity D A B)
    (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hX : (d / 4) * (m : ℝ) ≤ (X.card : ℝ)) (hY : (d / 4) * (m : ℝ) ≤ (Y.card : ℝ))
    (hBad : (pairArcCard BadA A B : ℝ) < (d ^ 3 / 32) * (m : ℝ) ^ 2) :
    ∃ u ∈ X, ∃ w ∈ Y, (u, w) ∈ D ∧ (u, w) ∉ BadA := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := by nlinarith
  have hY_pos : (0 : ℝ) < (Y.card : ℝ) := by nlinarith
  have hX_eps : ε * (A.card : ℝ) ≤ (X.card : ℝ) := by rw [hA]; nlinarith
  have hY_eps : ε * (B.card : ℝ) ≤ (Y.card : ℝ) := by rw [hB]; nlinarith
  have habs := hreg X Y hXA hYB hX_eps hY_eps
  have hdens_XY : d - ε ≤ pairDensity D X Y := by
    have := (abs_sub_le_iff.1 habs).1; linarith
  have hcard_D : (d ^ 3 / 32) * (m : ℝ) ^ 2 ≤ (pairArcCard D X Y : ℝ) := by
    have hmul : (d - ε) * ((X.card : ℝ) * (Y.card : ℝ)) ≤ (pairArcCard D X Y : ℝ) := by
      unfold pairDensity at hdens_XY
      have hXY_pos : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) := mul_pos hX_pos hY_pos
      have := mul_le_mul_of_nonneg_right hdens_XY (le_of_lt hXY_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hXY_pos)] at this
    have hXY_ge : (d / 4 * (m : ℝ)) * (d / 4 * (m : ℝ)) ≤ (X.card : ℝ) * (Y.card : ℝ) :=
      mul_le_mul hX hY (by positivity) (by positivity)
    have hd_half : d / 2 ≤ d - ε := by linarith
    have hprod : (d / 2) * ((d / 4 * (m : ℝ)) * (d / 4 * (m : ℝ))) = (d ^ 3 / 32) * (m : ℝ) ^ 2 := by ring
    have hstep1 : (d / 2) * ((d / 4 * (m : ℝ)) * (d / 4 * (m : ℝ))) ≤ (d - ε) * ((X.card : ℝ) * (Y.card : ℝ)) :=
      mul_le_mul hd_half hXY_ge (by positivity) (by linarith)
    linarith
  have hBad_XY : pairArcCard BadA X Y ≤ pairArcCard BadA A B := by
    unfold pairArcCard
    exact Finset.card_le_card fun a ha => by
      have ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ha
      exact Finset.mem_filter.2 ⟨h1, hXA h2, hYB h3⟩
  have hlt : pairArcCard BadA X Y < pairArcCard D X Y := by
    have hBad_r : (pairArcCard BadA X Y : ℝ) < (pairArcCard D X Y : ℝ) := by
      have : (pairArcCard BadA X Y : ℝ) ≤ (pairArcCard BadA A B : ℝ) := by exact_mod_cast hBad_XY
      linarith
    exact_mod_cast hBad_r
  have hne : ((D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)) \ BadA).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    have hsub : D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y) ⊆ BadA.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y) := by
      intro a ha
      exact Finset.mem_filter.2 ⟨hempty ha, (Finset.mem_filter.1 ha).2⟩
    have := Finset.card_le_card hsub
    unfold pairArcCard at hlt; omega
  obtain ⟨⟨u, w⟩, huw⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_filter] at huw
  exact ⟨u, huw.1.2.1, w, huw.1.2.2, huw.1.1, huw.2⟩

/-- Greedily embed a list of cluster pairs `edges` (all in `R`) as a matching `M ⊆ D \ BadA`
avoiding `ForbV ∪ V0` when at least `(d / 4) * m` vertices remain free in every cluster. -/
theorem embed_edge_list_matching_small {L m : ℕ} {ε d : ℝ}
    (hd0 : 0 < d) (hε_d4 : ε ≤ d / 4) (hm : 0 < m)
    (D BadA : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (R : Finset (Fin L × Fin L))
    (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hR_loopless : IsLooplessDigraph R)
    (hR_reg : ∀ p ∈ R, IsEpsRegular ε D (Vc p.1) (Vc p.2) ∧ d ≤ pairDensity D (Vc p.1) (Vc p.2))
    (hBad : ∀ p ∈ R, (pairArcCard BadA (Vc p.1) (Vc p.2) : ℝ) < (d ^ 3 / 32) * (m : ℝ) ^ 2)
    (ForbV : Finset V)
    (edges : List (Fin L × Fin L))
    (hedges_R : ∀ p ∈ edges, p ∈ R)
    (hroom : ∀ c : Fin L,
      (((Vc c).filter (fun v => v ∈ ForbV)).card +
        edges.countP (fun p => decide (p.1 = c)) +
        edges.countP (fun p => decide (p.2 = c)) : ℝ) ≤ (1 - d / 4) * (m : ℝ)) :
    ∃ M : Finset (V × V),
      M ⊆ D ∧
      Disjoint M BadA ∧
      (∀ a ∈ M, a.1 ∉ V0 ∧ a.2 ∉ V0) ∧
      (∀ a ∈ M, a.1 ∉ ForbV ∧ a.2 ∉ ForbV) ∧
      (∀ v : V, dOut M v + dIn M v ≤ 1) ∧
      M.card = edges.length ∧
      (∀ c : Fin L, clusterOut Vc M c = edges.countP (fun p => decide (p.1 = c))) ∧
      (∀ c : Fin L, clusterIn Vc M c = edges.countP (fun p => decide (p.2 = c))) := by
  classical
  induction edges generalizing ForbV with
  | nil =>
    refine ⟨∅, Finset.empty_subset _, Finset.disjoint_empty_left _, by simp, by simp,
      fun _ => by simp [dOut, dIn], rfl, fun _ => by simp [clusterOut], fun _ => by simp [clusterIn]⟩
  | cons p rest ih =>
    have hpR : p ∈ R := hedges_R p (List.mem_cons_self _ _)
    have hp_ne : p.1 ≠ p.2 := hR_loopless p hpR
    have hX_card : (d / 4) * (m : ℝ) ≤ ((Vc p.1 \ ForbV).card : ℝ) := by
      have hsdiff : (Vc p.1 \ ForbV).card + ((Vc p.1).filter (fun v => v ∈ ForbV)).card = m := by
        have h1 : Vc p.1 \ ForbV = (Vc p.1).filter (fun v => v ∉ ForbV) := by
          ext v; simp [Finset.mem_sdiff, Finset.mem_filter]
        rw [h1, add_comm, Finset.filter_card_add_filter_neg_card_eq_card, hVc_card p.1]
      have hroom_p1 := hroom p.1
      have hge0 : (0 : ℝ) ≤ ((p :: rest).countP (fun q => decide (q.1 = p.1)) : ℝ) +
          ((p :: rest).countP (fun q => decide (q.2 = p.1)) : ℝ) := by positivity
      have hsdiff_r : ((Vc p.1 \ ForbV).card : ℝ) + (((Vc p.1).filter (fun v => v ∈ ForbV)).card : ℝ) = (m : ℝ) := by
        exact_mod_cast hsdiff
      linarith
    have hY_card : (d / 4) * (m : ℝ) ≤ ((Vc p.2 \ ForbV).card : ℝ) := by
      have hsdiff : (Vc p.2 \ ForbV).card + ((Vc p.2).filter (fun v => v ∈ ForbV)).card = m := by
        have h1 : Vc p.2 \ ForbV = (Vc p.2).filter (fun v => v ∉ ForbV) := by
          ext v; simp [Finset.mem_sdiff, Finset.mem_filter]
        rw [h1, add_comm, Finset.filter_card_add_filter_neg_card_eq_card, hVc_card p.2]
      have hroom_p2 := hroom p.2
      have hge0 : (0 : ℝ) ≤ ((p :: rest).countP (fun q => decide (q.1 = p.2)) : ℝ) +
          ((p :: rest).countP (fun q => decide (q.2 = p.2)) : ℝ) := by positivity
      have hsdiff_r : ((Vc p.2 \ ForbV).card : ℝ) + (((Vc p.2).filter (fun v => v ∈ ForbV)).card : ℝ) = (m : ℝ) := by
        exact_mod_cast hsdiff
      linarith
    obtain ⟨u, hu, w, hw, huwD, huwBad⟩ :=
      exists_arc_in_regular_pair_small hd0 hε_d4 hm (hVc_card p.1) (hVc_card p.2)
        (hR_reg p hpR).1 (hR_reg p hpR).2 Finset.sdiff_subset Finset.sdiff_subset
        hX_card hY_card (hBad p hpR)
    have hu_cl : u ∈ Vc p.1 := (Finset.mem_sdiff.1 hu).1
    have hu_notF : u ∉ ForbV := (Finset.mem_sdiff.1 hu).2
    have hw_cl : w ∈ Vc p.2 := (Finset.mem_sdiff.1 hw).1
    have hw_notF : w ∉ ForbV := (Finset.mem_sdiff.1 hw).2
    have huw_ne : u ≠ w := fun h => Finset.disjoint_left.1 (hVc_disj p.1 p.2 hp_ne) hu_cl (h ▸ hw_cl)
    let ForbV' : Finset V := insert u (insert w ForbV)
    have hroom' : ∀ c : Fin L,
        (((Vc c).filter (fun v => v ∈ ForbV')).card +
          rest.countP (fun q => decide (q.1 = c)) +
          rest.countP (fun q => decide (q.2 = c)) : ℝ) ≤ (1 - d / 4) * (m : ℝ) := by
      intro c
      have hfilt_le : ((Vc c).filter (fun v => v ∈ ForbV')).card ≤
          ((Vc c).filter (fun v => v ∈ ForbV)).card +
          (if p.1 = c then 1 else 0) + (if p.2 = c then 1 else 0) := by
        have hsub : (Vc c).filter (fun v => v ∈ ForbV') ⊆
            (Vc c).filter (fun v => v ∈ ForbV) ∪
            ((if p.1 = c then {u} else ∅) ∪ (if p.2 = c then {w} else ∅)) := by
          intro v hv
          rw [Finset.mem_filter] at hv
          simp only [ForbV', Finset.mem_insert] at hv
          rcases hv.2 with rfl | rfl | hvF
          · have hc1 : p.1 = c := by
              by_contra hne; exact Finset.disjoint_left.1 (hVc_disj p.1 c hne) hu_cl hv.1
            simp [hc1]
          · have hc2 : p.2 = c := by
              by_contra hne; exact Finset.disjoint_left.1 (hVc_disj p.2 c hne) hw_cl hv.1
            simp [hc2]
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hv.1, hvF⟩)
        calc ((Vc c).filter (fun v => v ∈ ForbV')).card
            ≤ ((Vc c).filter (fun v => v ∈ ForbV) ∪
                ((if p.1 = c then ({u} : Finset V) else ∅) ∪ (if p.2 = c then ({w} : Finset V) else ∅))).card :=
              Finset.card_le_card hsub
          _ ≤ ((Vc c).filter (fun v => v ∈ ForbV)).card +
              ((if p.1 = c then ({u} : Finset V) else ∅).card + (if p.2 = c then ({w} : Finset V) else ∅).card) :=
              le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _)
          _ = ((Vc c).filter (fun v => v ∈ ForbV)).card +
              (if p.1 = c then 1 else 0) + (if p.2 = c then 1 else 0) := by
              split_ifs <;> simp <;> omega
      have hcp1 : (p :: rest).countP (fun q => decide (q.1 = c)) =
          rest.countP (fun q => decide (q.1 = c)) + (if p.1 = c then 1 else 0) := by
        rw [List.countP_cons]; by_cases h : p.1 = c <;> simp [h]
      have hcp2 : (p :: rest).countP (fun q => decide (q.2 = c)) =
          rest.countP (fun q => decide (q.2 = c)) + (if p.2 = c then 1 else 0) := by
        rw [List.countP_cons]; by_cases h : p.2 = c <;> simp [h]
      have hnat : ((Vc c).filter (fun v => v ∈ ForbV')).card +
          rest.countP (fun q => decide (q.1 = c)) + rest.countP (fun q => decide (q.2 = c)) ≤
          ((Vc c).filter (fun v => v ∈ ForbV)).card +
          (p :: rest).countP (fun q => decide (q.1 = c)) + (p :: rest).countP (fun q => decide (q.2 = c)) := by
        omega
      have hcast : (((Vc c).filter (fun v => v ∈ ForbV')).card +
          rest.countP (fun q => decide (q.1 = c)) + rest.countP (fun q => decide (q.2 = c)) : ℝ) ≤
          (((Vc c).filter (fun v => v ∈ ForbV)).card +
          (p :: rest).countP (fun q => decide (q.1 = c)) + (p :: rest).countP (fun q => decide (q.2 = c)) : ℝ) := by
        exact_mod_cast hnat
      exact le_trans hcast (hroom c)
    obtain ⟨M, hMD, hMBad, hMnoV0, hMnoF', hMdeg, hMcard, hMout, hMin⟩ :=
      ih ForbV' (fun q hq => hedges_R q (List.mem_cons_of_mem p hq)) hroom'
    have huw_notM : (u, w) ∉ M := fun h =>
      (hMnoF' (u, w) h).1 (Finset.mem_insert_self u _)
    have hu_M0 : dOut M u = 0 ∧ dIn M u = 0 := by
      constructor
      · unfold dOut; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
        intro a ha h1; exact (hMnoF' a ha).1 (h1 ▸ Finset.mem_insert_self u _)
      · unfold dIn; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
        intro a ha h2; exact (hMnoF' a ha).2 (h2 ▸ Finset.mem_insert_self u _)
    have hw_M0 : dOut M w = 0 ∧ dIn M w = 0 := by
      constructor
      · unfold dOut; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
        intro a ha h1; exact (hMnoF' a ha).1 (h1 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self w _))
      · unfold dIn; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
        intro a ha h2; exact (hMnoF' a ha).2 (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self w _))
    refine ⟨insert (u, w) M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.insert_subset huwD hMD
    · rw [Finset.disjoint_insert_left]; exact ⟨huwBad, hMBad⟩
    · intro a ha; rcases Finset.mem_insert.1 ha with rfl | haM
      · exact ⟨fun h => Finset.disjoint_left.1 (hV0_disj p.1) h hu_cl,
               fun h => Finset.disjoint_left.1 (hV0_disj p.2) h hw_cl⟩
      · exact hMnoV0 a haM
    · intro a ha; rcases Finset.mem_insert.1 ha with rfl | haM
      · exact ⟨hu_notF, hw_notF⟩
      · exact ⟨fun h => (hMnoF' a haM).1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)),
               fun h => (hMnoF' a haM).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩
    · intro v
      have hout : dOut (insert (u, w) M) v = dOut M v + (if u = v then 1 else 0) := by
        unfold dOut; rw [Finset.filter_insert]
        by_cases h : u = v
        · subst h; rw [if_pos rfl, if_pos rfl,
            Finset.card_insert_of_not_mem (fun hm => huw_notM (Finset.mem_filter.1 hm).1)]
        · simp [h]
      have hin : dIn (insert (u, w) M) v = dIn M v + (if w = v then 1 else 0) := by
        unfold dIn; rw [Finset.filter_insert]
        by_cases h : w = v
        · subst h; rw [if_pos rfl, if_pos rfl,
            Finset.card_insert_of_not_mem (fun hm => huw_notM (Finset.mem_filter.1 hm).1)]
        · simp [h]
      rw [hout, hin]
      by_cases huv : u = v
      · subst huv; rw [hu_M0.1, hu_M0.2, if_pos rfl, if_neg huw_ne.symm]
      · by_cases hwv : w = v
        · subst hwv; rw [hw_M0.1, hw_M0.2, if_neg huv, if_pos rfl]
        · rw [if_neg huv, if_neg hwv]; exact hMdeg v
    · rw [Finset.card_insert_of_not_mem huw_notM, hMcard, List.length_cons]
    · intro c
      unfold clusterOut; rw [Finset.filter_insert, List.countP_cons]
      have hiff : u ∈ Vc c ↔ p.1 = c := by
        constructor
        · intro h; by_contra hne; exact Finset.disjoint_left.1 (hVc_disj p.1 c hne) hu_cl h
        · rintro rfl; exact hu_cl
      by_cases hc : p.1 = c
      · rw [if_pos (hiff.2 hc), Finset.card_insert_of_not_mem (fun hm => huw_notM (Finset.mem_filter.1 hm).1)]
        simp [hc, ← hMout c, clusterOut]
      · rw [if_neg (fun h => hc (hiff.1 h))]
        simp [hc, ← hMout c, clusterOut]
    · intro c
      unfold clusterIn; rw [Finset.filter_insert, List.countP_cons]
      have hiff : w ∈ Vc c ↔ p.2 = c := by
        constructor
        · intro h; by_contra hne; exact Finset.disjoint_left.1 (hVc_disj p.2 c hne) hw_cl h
        · rintro rfl; exact hw_cl
      by_cases hc : p.2 = c
      · rw [if_pos (hiff.2 hc), Finset.card_insert_of_not_mem (fun hm => huw_notM (Finset.mem_filter.1 hm).1)]
        simp [hc, ← hMin c, clusterIn]
      · rw [if_neg (fun h => hc (hiff.1 h))]
        simp [hc, ← hMin c, clusterIn]

end LayerPool

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.CleanBu
