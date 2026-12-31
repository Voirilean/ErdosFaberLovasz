import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham.SingleLayer
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb.UnitPathShift
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb.GreedyHLeft
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb.BfsExpansion

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbTauCoreStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham

section LayerClose

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma dOut_sdiff_of_subset {A B : Finset (V × V)} (h : B ⊆ A) (v : V) :
    dOut (A \ B) v = dOut A v - dOut B v := by
  unfold dOut
  have heq : (A \ B).filter (fun a => a.1 = v) =
      A.filter (fun a => a.1 = v) \ B.filter (fun a => a.1 = v) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [heq, Finset.card_sdiff (Finset.filter_subset_filter _ h)]

omit [Fintype V] in
private lemma dIn_sdiff_of_subset {A B : Finset (V × V)} (h : B ⊆ A) (v : V) :
    dIn (A \ B) v = dIn A v - dIn B v := by
  unfold dIn
  have heq : (A \ B).filter (fun a => a.2 = v) =
      A.filter (fun a => a.2 = v) \ B.filter (fun a => a.2 = v) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [heq, Finset.card_sdiff (Finset.filter_subset_filter _ h)]

omit [Fintype V] in
private lemma dOut_union_disj {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    dOut (A ∪ B) v = dOut A v + dOut B v := by
  unfold dOut; rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

omit [Fintype V] in
private lemma dIn_union_disj {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    dIn (A ∪ B) v = dIn A v + dIn B v := by
  unfold dIn; rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

omit [Fintype V] in
/-- Any layer with `dOut + dIn ≤ 1` outside `V0`, `dOut ≤ 1 ∧ dIn ≤ 1` on `V0`, and no internal
arcs inside `V0` is acyclic (`NoClosedCycle`). -/
lemma noClosedCycle_of_deg_le_one {V0 : Finset V} {G : Finset (V × V)}
    (hdeg_out : ∀ v ∉ V0, dOut G v + dIn G v ≤ 1)
    (hdeg_V0 : ∀ v ∈ V0, dOut G v ≤ 1 ∧ dIn G v ≤ 1)
    (hcross : ∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ G) :
    NoClosedCycle G := by
  intro W hWne hW
  set E_W : Finset (V × V) := G.filter (fun a => a.1 ∈ W ∧ a.2 ∈ W)
  have hout_ge1 : ∀ u ∈ W, 1 ≤ dOut E_W u := fun u hu => by
    obtain ⟨v, hv, huv⟩ := hW u hu
    exact Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huv, hu, hv⟩, rfl⟩⟩
  have hin_le1 : ∀ u ∈ W, dIn E_W u ≤ 1 := fun u _ => by
    have hle : dIn E_W u ≤ dIn G u := dIn_mono (Finset.filter_subset _ _) u
    by_cases hu0 : u ∈ V0
    · exact le_trans hle (hdeg_V0 u hu0).2
    · have := hdeg_out u hu0; omega
  have hsum_out : ∑ u ∈ W, dOut E_W u = E_W.card := by
    unfold dOut
    rw [← Finset.card_biUnion]
    · congr 1; ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, ha, _⟩ => ha, fun ha => ⟨a.1, (Finset.mem_filter.mp ha).2.1, ha, rfl⟩⟩
    · intro u _ v _ huv
      rw [Finset.disjoint_left]; intro a h1 h2
      exact huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum_in : ∑ u ∈ W, dIn E_W u = E_W.card := by
    unfold dIn
    rw [← Finset.card_biUnion]
    · congr 1; ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, ha, _⟩ => ha, fun ha => ⟨a.2, (Finset.mem_filter.mp ha).2.2, ha, rfl⟩⟩
    · intro u _ v _ huv
      rw [Finset.disjoint_left]; intro a h1 h2
      exact huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hin_eq1 : ∀ u ∈ W, dIn E_W u = 1 := by
    intro u hu
    by_contra hne
    have hlt : dIn E_W u < 1 := Nat.lt_of_le_of_ne (hin_le1 u hu) hne
    have hsum_lt : ∑ x ∈ W, dIn E_W x < ∑ _x ∈ W, 1 :=
      Finset.sum_lt_sum (fun x hx => hin_le1 x hx) ⟨u, hu, hlt⟩
    have hsum_ge : ∑ _x ∈ W, 1 ≤ ∑ x ∈ W, dOut E_W x :=
      Finset.sum_le_sum (fun x hx => hout_ge1 x hx)
    omega
  have hcontra : ∀ u ∈ W, u ∉ V0 → False := fun u hu hu0 => by
    have h1 := hout_ge1 u hu
    have h2 := hin_eq1 u hu
    have h3 : dOut E_W u ≤ dOut G u := dOut_mono (Finset.filter_subset _ _) u
    have h4 : dIn E_W u ≤ dIn G u := dIn_mono (Finset.filter_subset _ _) u
    have h5 := hdeg_out u hu0
    omega
  obtain ⟨u0, hu0⟩ := hWne
  by_cases h0 : u0 ∈ V0
  · obtain ⟨v0, hv0, huv0⟩ := hW u0 hu0
    have hv0_not : v0 ∉ V0 := fun hv0' => hcross u0 v0 h0 hv0' huv0
    exact hcontra v0 hv0 hv0_not
  · exact hcontra u0 hu0 h0

/-- Sequential layer-by-layer closure of all `rE` layers (`[0, rE/2)` rebalanced + `[rE/2, rE)`
untouched) via `Close.Ham.close_single_layer`, leaving a `(rCA_chord - rE + k_left)`-regular
pure cyclic blow-up `H1 ⊆ Bc`. -/
theorem close_all_layers {L m n rE ℓ0 b0 k_left K_H n0_T46 rCA_chord : ℕ}
    {hL : 0 < L} (hL2 : 2 ≤ L) (hm_pos : 0 < m)
    {d η ν γ ε : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hηc0 : 0 < closeV3EtaChord d η ν)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hε_d32 : ε ≤ d / 32) (hn3 : 3 ≤ Fintype.card V)
    (hn0_le : (n0_T46 : ℝ) ≤ (d / 4) * (m : ℝ)) (hn0_pos : 3 ≤ n0_T46)
    (hm_large : (1 : ℝ) ≤
      (closeRhoCA d (closeV3EtaChord d η ν) * d * closeAlpha0 d (closeV3EtaChord d η ν) / 1024) * (m : ℝ))
    (hrE_ub : (rE : ℝ) ≤
      (closeRhoCA d (closeV3EtaChord d η ν) * d * closeAlpha0 d (closeV3EtaChord d η ν) / 32768) * (m : ℝ))
    (hKH_small : ((K_H : ℝ)) ≤ (1 / (10 : ℝ) ^ 20) * d ^ 5 * (b0 : ℝ))
    {D Bc H_left : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (hVc_card : ∀ i : Fin L, (Vc i).card = m)
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hV_cov : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i)
    (hD_reg : ∀ i : Fin L, IsEpsRegular ε D (Vc i) (Vc (cycSucc hL i)) ∧
      d ≤ pairDensity D (Vc i) (Vc (cycSucc hL i)))
    (C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (PB : PrefixCleanBuCert hL m d η ν γ n D V0 Vc R ℓ0 U rE C' C' b0)
    (hCert : GoodCyclicSliceCert hL m d (closeV3EtaChord d η ν) γ n
      D V0 Vc R ν ℓ0 U rE C' Bc rCA_chord)
    (hH_disj_all : Disjoint H_left (Bc ∪ (C'.Be ∪ C'.Bq ∪ C'.Bu)))
    (hH_reg : ∀ v ∉ V0, dOut H_left v = k_left ∧ dIn H_left v = k_left)
    {H : Fin (rE / 2) → Finset (V × V)}
    (hH_disj : ∀ j1 j2 : Fin (rE / 2), j1 ≠ j2 → Disjoint (H j1) (H j2))
    (hH_union : Finset.univ.biUnion H = H_left)
    (hH_noV0 : ∀ j : Fin (rE / 2), ∀ a ∈ H j, a.1 ∉ V0 ∧ a.2 ∉ V0)
    (hH_card : ∀ j : Fin (rE / 2), (H j).card ≤ K_H)
    {targetDemand : Fin (rE / 2) → Fin L → ℕ}
    (htarget_bal : ∀ (j : Fin (rE / 2)) (c : Fin L),
      (clusterOut Vc (H j) c : ℤ) +
        ∑ i : Fin L, (targetDemand j i : ℤ) * (chordSeqOut hL U.len U.seq i c : ℤ) =
      (clusterIn Vc (H j) (cycSucc hL c) : ℤ) +
        ∑ i : Fin L, (targetDemand j i : ℤ) * (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ))
    {st : TransferState V (ChordStepIdx U.len) (rE / 2)}
    (hV : ValidState V0 (fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j)
      (fun idx j => PB.stepArcs idx.1 idx.2 j) st)
    (hcard_exact : ∀ (idx : ChordStepIdx U.len) (j : Fin (rE / 2)),
      (st.cur idx j).card = targetDemand j idx.1)
    (hmove_fin : ∀ j : Fin (rE / 2),
      ((st.movedIn j + st.movedOut j : ℕ) : ℝ) ≤ (1 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ))
    (hT46 : ∀ {W : Type} [Fintype W] [DecidableEq W], n0_T46 ≤ Fintype.card W →
      ∀ G : Finset (W × W), IsLooplessDigraph G →
        IsRobustOutExpander (hamNuT46 d (closeV3EtaChord d η ν))
          (closeTau0 d (closeV3EtaChord d η ν)) G →
        (∀ v : W, closeAlpha0 d (closeV3EtaChord d η ν) * (Fintype.card W : ℝ) ≤ (dOut G v : ℝ) ∧
          closeAlpha0 d (closeV3EtaChord d η ν) * (Fintype.card W : ℝ) ≤ (dIn G v : ℝ)) →
        ∃ C : Finset (W × W), IsDirHamiltonCycle G C) :
    ∃ H1 : Finset (V × V),
      H1 ⊆ Bc ∧
      IsPureCyclicBlowup hL V0 Vc H1 (rCA_chord - rE + k_left) ∧
      HasDirHamiltonDecomposition (((Bc ∪ (C'.Be ∪ C'.Bq ∪ C'.Bu)) \ H1) ∪ H_left) rE := by
  let ηc := closeV3EtaChord d η ν
  let s := rE / 2
  let base : Fin (rE / 2) → Finset (V × V) := fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j
  let init : ChordStepIdx U.len → Fin (rE / 2) → Finset (V × V) := fun idx j => PB.stepArcs idx.1 idx.2 j
  have hinit_disj : ∀ (p1 p2 : ChordStepIdx U.len) (j1 j2 : Fin (rE / 2)),
      (p1, j1) ≠ (p2, j2) → Disjoint (init p1 j1) (init p2 j2) := init_step_disj PB
  have hBu_union : Finset.univ.biUnion (curBu st) = C'.Bu := by
    rw [hV.curBu_union, ← PB.hstep_Bu_eq]
    ext a
    simp only [init, Finset.mem_biUnion, Finset.mem_univ, true_and, Sigma.exists]
    constructor
    · rintro ⟨i, st', j, ha⟩
      refine ⟨j, ?_⟩
      rw [← PB.hstep_layer_eq j]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨st', Finset.mem_univ _, ha⟩⟩
    · rintro ⟨j, ha⟩
      rw [← PB.hstep_layer_eq j] at ha
      rcases Finset.mem_biUnion.mp ha with ⟨i, _, ha'⟩
      rcases Finset.mem_biUnion.mp ha' with ⟨st', _, ha''⟩
      exact ⟨i, st', j, ha''⟩
  have hcurBu_sub : ∀ j : Fin s, curBu st j ⊆ C'.Bu := fun j => by
    rw [← hBu_union]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ j)
  have hH_sub_Hleft : ∀ j : Fin s, H j ⊆ H_left := fun j => by
    rw [← hH_union]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ j)
  have hE_sub_Be : ∀ j : Fin rE, C'.E j ⊆ C'.Be := fun j => by
    rw [C'.hBe_eq]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ j)
  have hQ_sub_Bq : ∀ j : Fin rE, C'.Q j ⊆ C'.Bq := fun j => by
    rw [C'.hBq_eq]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ j)
  have hH_disj_Bnc : Disjoint H_left (C'.Be ∪ C'.Bq ∪ C'.Bu) :=
    hH_disj_all.mono_right Finset.subset_union_right
  -- Define the `rE` layers `P`.
  let P : Fin rE → Finset (V × V) := fun j =>
    if hj : j.1 < s then
      C'.E j ∪ C'.Q j ∪ H ⟨j.1, hj⟩ ∪ curBu st ⟨j.1, hj⟩
    else
      C'.E j ∪ C'.Q j
  -- 1. Pairwise disjointness of `P`.
  have hP_disj : ∀ j1 j2 : Fin rE, j1 ≠ j2 → Disjoint (P j1) (P j2) := by
    intro j1 j2 hne
    have hEQ_disj : Disjoint (C'.E j1 ∪ C'.Q j1) (C'.E j2 ∪ C'.Q j2) := by
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨C'.hE_disj j1 j2 hne, C'.hdisj_e_q.mono (hE_sub_Be j1) (hQ_sub_Bq j2)⟩,
        Finset.disjoint_union_right.mpr
        ⟨C'.hdisj_e_q.symm.mono (hQ_sub_Bq j1) (hE_sub_Be j2), C'.hQ_disj j1 j2 hne⟩⟩
    have hEQ_disj_H : ∀ (ja : Fin rE) (jb : Fin s), Disjoint (C'.E ja ∪ C'.Q ja) (H jb) := fun ja jb =>
      (hH_disj_Bnc.symm.mono
        (Finset.union_subset ((hE_sub_Be ja).trans (Finset.subset_union_left.trans Finset.subset_union_left))
          ((hQ_sub_Bq ja).trans (Finset.subset_union_right.trans Finset.subset_union_left)))
        (hH_sub_Hleft jb))
    have hEQ_disj_Bu : ∀ (ja : Fin rE) (jb : Fin s), Disjoint (C'.E ja ∪ C'.Q ja) (curBu st jb) := fun ja jb =>
      Finset.disjoint_union_left.mpr
        ⟨C'.hdisj_e_u.mono (hE_sub_Be ja) (hcurBu_sub jb),
         C'.hdisj_q_u.mono (hQ_sub_Bq ja) (hcurBu_sub jb)⟩
    have hH_disj_Bu : ∀ (ja jb : Fin s), Disjoint (H ja) (curBu st jb) := fun ja jb =>
      hH_disj_Bnc.mono (hH_sub_Hleft ja) ((hcurBu_sub jb).trans Finset.subset_union_right)
    dsimp only [P]
    by_cases h1 : j1.1 < s <;> by_cases h2 : j2.1 < s <;> simp only [h1, h2, dite_true, dite_false]
    · have hne' : (⟨j1.1, h1⟩ : Fin s) ≠ ⟨j2.1, h2⟩ := fun h => hne (Fin.ext (Fin.mk.inj h))
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
            ⟨hEQ_disj, hEQ_disj_H j1 ⟨j2.1, h2⟩⟩, hEQ_disj_Bu j1 ⟨j2.1, h2⟩⟩,
         Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
            ⟨(hEQ_disj_H j2 ⟨j1.1, h1⟩).symm, hH_disj ⟨j1.1, h1⟩ ⟨j2.1, h2⟩ hne'⟩,
            hH_disj_Bu ⟨j1.1, h1⟩ ⟨j2.1, h2⟩⟩⟩,
        Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
          ⟨(hEQ_disj_Bu j2 ⟨j1.1, h1⟩).symm, (hH_disj_Bu ⟨j2.1, h2⟩ ⟨j1.1, h1⟩).symm⟩,
          hV.curBu_disj hinit_disj ⟨j1.1, h1⟩ ⟨j2.1, h2⟩ hne'⟩⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨hEQ_disj, (hEQ_disj_H j2 ⟨j1.1, h1⟩).symm⟩, (hEQ_disj_Bu j2 ⟨j1.1, h1⟩).symm⟩
    · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨hEQ_disj, hEQ_disj_H j1 ⟨j2.1, h2⟩⟩, hEQ_disj_Bu j1 ⟨j2.1, h2⟩⟩
    · exact hEQ_disj
  -- 2. Exact union of `P`.
  have hP_union : Finset.univ.biUnion P = (C'.Be ∪ C'.Bq ∪ C'.Bu) ∪ H_left := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨j, haj⟩
      dsimp only [P] at haj
      by_cases hj : j.1 < s
      · simp only [hj, dite_true, Finset.mem_union] at haj
        rcases haj with ((hE | hQ) | hH) | hBu
        · exact Or.inl (Or.inl (Or.inl (hE_sub_Be j hE)))
        · exact Or.inl (Or.inl (Or.inr (hQ_sub_Bq j hQ)))
        · exact Or.inr (hH_sub_Hleft ⟨j.1, hj⟩ hH)
        · exact Or.inl (Or.inr (hcurBu_sub ⟨j.1, hj⟩ hBu))
      · simp only [hj, dite_false, Finset.mem_union] at haj
        rcases haj with hE | hQ
        · exact Or.inl (Or.inl (Or.inl (hE_sub_Be j hE)))
        · exact Or.inl (Or.inl (Or.inr (hQ_sub_Bq j hQ)))
    · rintro (((hBe | hBq) | hBu) | hH)
      · rw [C'.hBe_eq] at hBe
        rcases Finset.mem_biUnion.mp hBe with ⟨j, _, haj⟩
        refine ⟨j, ?_⟩; dsimp only [P]; split_ifs <;> simp [haj]
      · rw [C'.hBq_eq] at hBq
        rcases Finset.mem_biUnion.mp hBq with ⟨j, _, haj⟩
        refine ⟨j, ?_⟩; dsimp only [P]; split_ifs <;> simp [haj]
      · rw [← hBu_union] at hBu
        rcases Finset.mem_biUnion.mp hBu with ⟨j, _, haj⟩
        refine ⟨prefixFin j, ?_⟩
        have hj : (prefixFin j).1 < s := j.2
        dsimp only [P]; rw [dif_pos hj]
        exact Finset.mem_union_right _ haj
      · rw [← hH_union] at hH
        rcases Finset.mem_biUnion.mp hH with ⟨j, _, haj⟩
        refine ⟨prefixFin j, ?_⟩
        have hj : (prefixFin j).1 < s := j.2
        dsimp only [P]; rw [dif_pos hj]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ haj)
  -- 3. `V0` degree = 1, `V \ V0` degree sum ≤ 1, acyclicity.
  have hP_V0 : ∀ (j : Fin rE) (v : V), v ∈ V0 → dOut (P j) v = 1 ∧ dIn (P j) v = 1 := by
    intro j v hv
    have hE_1 : dOut (C'.E j) v = 1 ∧ dIn (C'.E j) v = 1 :=
      ⟨(C'.hE_full j).out_one v hv, (C'.hE_full j).in_one v hv⟩
    have hQ_0 : dOut (C'.Q j) v = 0 ∧ dIn (C'.Q j) v = 0 := by
      refine ⟨Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a ha h1 =>
          (C'.hBq_noV0 a (hQ_sub_Bq j ha)).1 (h1 ▸ hv)),
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a ha h2 =>
          (C'.hBq_noV0 a (hQ_sub_Bq j ha)).2 (h2 ▸ hv))⟩
    dsimp only [P]
    by_cases hj : j.1 < s
    · simp only [hj, dite_true]
      have hH_0 : dOut (H ⟨j.1, hj⟩) v = 0 ∧ dIn (H ⟨j.1, hj⟩) v = 0 :=
        ⟨Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a ha h1 =>
            (hH_noV0 ⟨j.1, hj⟩ a ha).1 (h1 ▸ hv)),
         Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a ha h2 =>
            (hH_noV0 ⟨j.1, hj⟩ a ha).2 (h2 ▸ hv))⟩
      have hBu_0 : dOut (curBu st ⟨j.1, hj⟩) v = 0 ∧ dIn (curBu st ⟨j.1, hj⟩) v = 0 :=
        ⟨Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a ha h1 =>
            (C'.hBu_noV0 a (hcurBu_sub ⟨j.1, hj⟩ ha)).1 (h1 ▸ hv)),
         Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a ha h2 =>
            (C'.hBu_noV0 a (hcurBu_sub ⟨j.1, hj⟩ ha)).2 (h2 ▸ hv))⟩
      have ho_ge : 1 ≤ dOut (C'.E j ∪ C'.Q j ∪ H ⟨j.1, hj⟩ ∪ curBu st ⟨j.1, hj⟩) v := by
        rw [← hE_1.1]
        exact dOut_mono (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)) v
      have hi_ge : 1 ≤ dIn (C'.E j ∪ C'.Q j ∪ H ⟨j.1, hj⟩ ∪ curBu st ⟨j.1, hj⟩) v := by
        rw [← hE_1.2]
        exact dIn_mono (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)) v
      have ho_le : dOut (C'.E j ∪ C'.Q j ∪ H ⟨j.1, hj⟩ ∪ curBu st ⟨j.1, hj⟩) v ≤
          dOut (C'.E j) v + dOut (C'.Q j) v + dOut (H ⟨j.1, hj⟩) v + dOut (curBu st ⟨j.1, hj⟩) v :=
        le_trans (dOut_union_le _ _ v) (Nat.add_le_add_right
          (le_trans (dOut_union_le _ _ v) (Nat.add_le_add_right (dOut_union_le _ _ v) _)) _)
      have hi_le : dIn (C'.E j ∪ C'.Q j ∪ H ⟨j.1, hj⟩ ∪ curBu st ⟨j.1, hj⟩) v ≤
          dIn (C'.E j) v + dIn (C'.Q j) v + dIn (H ⟨j.1, hj⟩) v + dIn (curBu st ⟨j.1, hj⟩) v :=
        le_trans (dIn_union_le _ _ v) (Nat.add_le_add_right
          (le_trans (dIn_union_le _ _ v) (Nat.add_le_add_right (dIn_union_le _ _ v) _)) _)
      omega
    · simp only [hj, dite_false]
      have ho_ge : 1 ≤ dOut (C'.E j ∪ C'.Q j) v := by
        rw [← hE_1.1]; exact dOut_mono Finset.subset_union_left v
      have hi_ge : 1 ≤ dIn (C'.E j ∪ C'.Q j) v := by
        rw [← hE_1.2]; exact dIn_mono Finset.subset_union_left v
      have ho_le := dOut_union_le (C'.E j) (C'.Q j) v
      have hi_le := dIn_union_le (C'.E j) (C'.Q j) v
      omega
  have hP_deg_sum : ∀ (j : Fin rE) (v : V), v ∉ V0 → dOut (P j) v + dIn (P j) v ≤ 1 := by
    intro j v hv
    dsimp only [P]
    by_cases hj : j.1 < s
    · simp only [hj, dite_true]
      have hj' : prefixFin ⟨j.1, hj⟩ = j := Fin.ext rfl
      have h1 := hV.hvdisj ⟨j.1, hj⟩ v hv
      dsimp only [curLayer] at h1
      rwa [hj'] at h1
    · simp only [hj, dite_false]; exact C'.hEQ_vdisj j v hv
  have hP_deg : ∀ (j : Fin rE) (v : V), v ∉ V0 → dOut (P j) v ≤ 1 ∧ dIn (P j) v ≤ 1 :=
    fun j v hv => by have := hP_deg_sum j v hv; omega
  have hP_acyc : ∀ j : Fin rE, NoClosedCycle (P j) := by
    intro j
    refine noClosedCycle_of_deg_le_one (hP_deg_sum j)
      (fun v hv => ⟨le_of_eq (hP_V0 j v hv).1, le_of_eq (hP_V0 j v hv).2⟩) ?_
    intro u v hu hv huv
    have hnotQ : (u, v) ∉ C'.Q j := fun h => (C'.hBq_noV0 (u, v) (hQ_sub_Bq j h)).1 hu
    have hnotE : (u, v) ∉ C'.E j := fun h => (C'.hE_full j).cross (u, v) h ⟨hu, hv⟩
    dsimp only [P] at huv
    by_cases hj : j.1 < s
    · simp only [hj, dite_true, Finset.mem_union] at huv
      rcases huv with ((hE | hQ) | hH) | hBu
      · exact hnotE hE
      · exact hnotQ hQ
      · exact (hH_noV0 ⟨j.1, hj⟩ (u, v) hH).1 hu
      · exact (C'.hBu_noV0 (u, v) (hcurBu_sub ⟨j.1, hj⟩ hBu)).1 hu
    · simp only [hj, dite_false, Finset.mem_union] at huv
      exact huv.elim hnotE hnotQ
  -- 4. Exact cluster balance of every layer `P j`.
  have hP_bal : ∀ (j : Fin rE) (c : Fin L),
      clusterOut Vc (P j) c = clusterIn Vc (P j) (cycSucc hL c) := by
    intro j c
    dsimp only [P]
    by_cases hj : j.1 < s
    · simp only [hj, dite_true]
      set jf : Fin s := ⟨j.1, hj⟩
      have hdisj1 : Disjoint (C'.E j ∪ C'.Q j) (H jf) :=
        hH_disj_Bnc.symm.mono
          (Finset.union_subset ((hE_sub_Be j).trans (Finset.subset_union_left.trans Finset.subset_union_left))
            ((hQ_sub_Bq j).trans (Finset.subset_union_right.trans Finset.subset_union_left)))
          (hH_sub_Hleft jf)
      have hdisj2 : Disjoint (C'.E j ∪ C'.Q j ∪ H jf) (curBu st jf) :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨C'.hdisj_e_u.mono (hE_sub_Be j) (hcurBu_sub jf),
             C'.hdisj_q_u.mono (hQ_sub_Bq j) (hcurBu_sub jf)⟩,
           hH_disj_Bnc.mono (hH_sub_Hleft jf) ((hcurBu_sub jf).trans Finset.subset_union_right)⟩
      have hclOut_split : clusterOut Vc (C'.E j ∪ C'.Q j ∪ H jf ∪ curBu st jf) c =
          clusterOut Vc (C'.E j ∪ C'.Q j) c + clusterOut Vc (H jf) c + clusterOut Vc (curBu st jf) c := by
        unfold clusterOut
        rw [Finset.filter_union, Finset.card_union_of_disjoint
            (hdisj2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          Finset.filter_union, Finset.card_union_of_disjoint
            (hdisj1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      have hclIn_split : clusterIn Vc (C'.E j ∪ C'.Q j ∪ H jf ∪ curBu st jf) (cycSucc hL c) =
          clusterIn Vc (C'.E j ∪ C'.Q j) (cycSucc hL c) +
          clusterIn Vc (H jf) (cycSucc hL c) +
          clusterIn Vc (curBu st jf) (cycSucc hL c) := by
        unfold clusterIn
        rw [Finset.filter_union, Finset.card_union_of_disjoint
            (hdisj2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          Finset.filter_union, Finset.card_union_of_disjoint
            (hdisj1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      -- Compute `clusterOut Vc (curBu st jf) c` and `clusterIn Vc (curBu st jf) (cycSucc hL c)`.
      have hbu_out : clusterOut Vc (curBu st jf) c =
          ∑ i : Fin L, targetDemand jf i * chordSeqOut hL U.len U.seq i c := by
        unfold clusterOut curBu
        rw [Finset.filter_biUnion, Finset.card_biUnion]
        · have hterm : ∀ idx : ChordStepIdx U.len,
              ((st.cur idx jf).filter (fun a => a.1 ∈ Vc c)).card =
              if cycPred hL (U.seq idx.1 ⟨idx.2.1, Nat.lt_succ_of_lt idx.2.2⟩) = c
              then targetDemand jf idx.1 else 0 := by
            intro idx
            have hcl_all : ∀ a ∈ st.cur idx jf,
                a.1 ∈ Vc (cycPred hL (U.seq idx.1 ⟨idx.2.1, Nat.lt_succ_of_lt idx.2.2⟩)) := by
              intro a ha
              have ha_bi : a ∈ Finset.univ.biUnion (init idx) := by
                rw [← hV.hunion idx]; exact Finset.mem_biUnion.mpr ⟨jf, Finset.mem_univ _, ha⟩
              rcases Finset.mem_biUnion.mp ha_bi with ⟨j', _, haj'⟩
              exact (PB.hstep_clusters idx.1 idx.2 j' a haj').1
            by_cases hc : cycPred hL (U.seq idx.1 ⟨idx.2.1, Nat.lt_succ_of_lt idx.2.2⟩) = c
            · simp only [hc, ite_true]
              rw [Finset.filter_true_of_mem (fun a ha => hc ▸ hcl_all a ha), hcard_exact idx jf]
            · simp only [hc, ite_false]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro a ha haVc
              exact Finset.disjoint_left.mp (hVc_disj _ _ hc) (hcl_all a ha) haVc
          simp_rw [hterm]
          rw [show (Finset.univ : Finset (ChordStepIdx U.len)) =
              Finset.univ.sigma (fun _ => Finset.univ) from Finset.univ_sigma_univ.symm,
            Finset.sum_sigma]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          classical
          unfold chordSeqOut
          dsimp only []
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
        · intro idx1 _ idx2 _ hne
          exact (hV.cur_step_disj hinit_disj idx1 idx2 jf jf (fun h => hne (Prod.mk.inj h).1)).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hbu_in : clusterIn Vc (curBu st jf) (cycSucc hL c) =
          ∑ i : Fin L, targetDemand jf i * chordSeqIn hL U.len U.seq i (cycSucc hL c) := by
        unfold clusterIn curBu
        rw [Finset.filter_biUnion, Finset.card_biUnion]
        · have hterm : ∀ idx : ChordStepIdx U.len,
              ((st.cur idx jf).filter (fun a => a.2 ∈ Vc (cycSucc hL c))).card =
              if U.seq idx.1 ⟨idx.2.1 + 1, Nat.succ_lt_succ idx.2.2⟩ = cycSucc hL c
              then targetDemand jf idx.1 else 0 := by
            intro idx
            have hcl_all : ∀ a ∈ st.cur idx jf,
                a.2 ∈ Vc (U.seq idx.1 ⟨idx.2.1 + 1, Nat.succ_lt_succ idx.2.2⟩) := by
              intro a ha
              have ha_bi : a ∈ Finset.univ.biUnion (init idx) := by
                rw [← hV.hunion idx]; exact Finset.mem_biUnion.mpr ⟨jf, Finset.mem_univ _, ha⟩
              rcases Finset.mem_biUnion.mp ha_bi with ⟨j', _, haj'⟩
              exact (PB.hstep_clusters idx.1 idx.2 j' a haj').2
            by_cases hc : U.seq idx.1 ⟨idx.2.1 + 1, Nat.succ_lt_succ idx.2.2⟩ = cycSucc hL c
            · simp only [hc, ite_true]
              rw [Finset.filter_true_of_mem (fun a ha => hc ▸ hcl_all a ha), hcard_exact idx jf]
            · simp only [hc, ite_false]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro a ha haVc
              exact Finset.disjoint_left.mp (hVc_disj _ _ hc) (hcl_all a ha) haVc
          simp_rw [hterm]
          rw [show (Finset.univ : Finset (ChordStepIdx U.len)) =
              Finset.univ.sigma (fun _ => Finset.univ) from Finset.univ_sigma_univ.symm,
            Finset.sum_sigma]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          classical
          unfold chordSeqIn
          dsimp only []
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
        · intro idx1 _ idx2 _ hne
          exact (hV.cur_step_disj hinit_disj idx1 idx2 jf jf (fun h => hne (Prod.mk.inj h).1)).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [hclOut_split, hclIn_split, C'.hEQ_bal j c, hbu_out, hbu_in]
      have hbalZ := htarget_bal jf c
      have hbalN : clusterOut Vc (H jf) c +
          ∑ i : Fin L, targetDemand jf i * chordSeqOut hL U.len U.seq i c =
          clusterIn Vc (H jf) (cycSucc hL c) +
          ∑ i : Fin L, targetDemand jf i * chordSeqIn hL U.len U.seq i (cycSucc hL c) := by
        exact_mod_cast hbalZ
      omega
    · simp only [hj, dite_false]; exact C'.hEQ_bal j c
  -- 5. Bound extra vertices touched by `P j` vs `C'.E j ∪ C'.Q j` in any cluster `Vc c`.
  have hextra_vc : ∀ (j : Fin rE) (c : Fin L),
      (((Vc c).filter (fun w =>
        (dOut (C'.E j ∪ C'.Q j) w = 0 ∧ dIn (C'.E j ∪ C'.Q j) w = 0) ∧
        ¬(dOut (P j) w = 0 ∧ dIn (P j) w = 0))).card : ℝ) ≤
      (closeRhoCA d ηc * d / 32) * (m : ℝ) := by
    intro j c
    dsimp only [P]
    by_cases hj : j.1 < s
    · simp only [hj, dite_true]
      set jf : Fin s := ⟨j.1, hj⟩
      have hj' : prefixFin jf = j := Fin.ext rfl
      have hinit_eq : initBu init jf = layerBuPrefix b0 C'.P j := by
        rw [← hj']; unfold initBu prefixFin
        rw [← PB.hstep_layer_eq jf]
        ext a; simp only [init, Finset.mem_biUnion, Finset.mem_univ, true_and, Sigma.exists]
      set diffJ : Finset (V × V) := H jf ∪ (curBu st jf \ initBu init jf)
      set BadV : Finset V := diffJ.biUnion (fun e => {e.1, e.2})
      have hsub : (Vc c).filter (fun w =>
          (dOut (C'.E j ∪ C'.Q j) w = 0 ∧ dIn (C'.E j ∪ C'.Q j) w = 0) ∧
          ¬(dOut (C'.E j ∪ C'.Q j ∪ H jf ∪ curBu st jf) w = 0 ∧
            dIn (C'.E j ∪ C'.Q j ∪ H jf ∪ curBu st jf) w = 0)) ⊆
          (Vc c).filter (fun w => 0 < dOut (layerBuPrefix b0 C'.P j) w ∨
            0 < dIn (layerBuPrefix b0 C'.P j) w) ∪ BadV := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwVc, ⟨hoEQ, hiEQ⟩, hnot⟩
        by_cases hbu : 0 < dOut (layerBuPrefix b0 C'.P j) w ∨ 0 < dIn (layerBuPrefix b0 C'.P j) w
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwVc, hbu⟩)
        · refine Finset.mem_union_right _ ?_
          by_contra hnotBad
          have hsubG : C'.E j ∪ C'.Q j ∪ H jf ∪ curBu st jf ⊆
              (C'.E j ∪ C'.Q j) ∪ layerBuPrefix b0 C'.P j ∪ diffJ := by
            intro a ha
            rcases Finset.mem_union.mp ha with h1 | hcur
            · rcases Finset.mem_union.mp h1 with hEQ | hH
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hEQ)
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ hH)
            · by_cases hainit : a ∈ initBu init jf
              · rw [hinit_eq] at hainit
                exact Finset.mem_union_left _ (Finset.mem_union_right _ hainit)
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hcur, hainit⟩))
          have hdo_diff : dOut diffJ w = 0 := by
            unfold dOut; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro a ha haw; exact hnotBad (Finset.mem_biUnion.mpr ⟨a, ha, by simp [haw]⟩)
          have hdi_diff : dIn diffJ w = 0 := by
            unfold dIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro a ha haw; exact hnotBad (Finset.mem_biUnion.mpr ⟨a, ha, by simp [haw]⟩)
          have ho := le_trans (dOut_mono hsubG w) (le_trans (dOut_union_le _ _ w)
            (Nat.add_le_add_right (dOut_union_le _ _ w) _))
          have hi := le_trans (dIn_mono hsubG w) (le_trans (dIn_union_le _ _ w)
            (Nat.add_le_add_right (dIn_union_le _ _ w) _))
          exact hnot ⟨by omega, by omega⟩
      have hBadV_card : BadV.card ≤ 2 * (H jf).card + 2 * st.movedIn jf := by
        have h1 : BadV.card ≤ ∑ e ∈ diffJ, ({e.1, e.2} : Finset V).card := Finset.card_biUnion_le
        have h2 : ∑ e ∈ diffJ, ({e.1, e.2} : Finset V).card ≤ ∑ _e ∈ diffJ, 2 :=
          Finset.sum_le_sum (fun _ _ => Finset.card_le_two)
        have h3 : diffJ.card ≤ (H jf).card + (curBu st jf \ initBu init jf).card :=
          Finset.card_union_le _ _
        have h4 : (curBu st jf \ initBu init jf).card ≤ st.movedIn jf := hV.hmoveIn jf
        simp only [Finset.sum_const, smul_eq_mul] at h2
        omega
      have hcard_le : ((Vc c).filter (fun w =>
          (dOut (C'.E j ∪ C'.Q j) w = 0 ∧ dIn (C'.E j ∪ C'.Q j) w = 0) ∧
          ¬(dOut (C'.E j ∪ C'.Q j ∪ H jf ∪ curBu st jf) w = 0 ∧
            dIn (C'.E j ∪ C'.Q j ∪ H jf ∪ curBu st jf) w = 0))).card ≤
          ((Vc c).filter (fun w => 0 < dOut (layerBuPrefix b0 C'.P j) w ∨
            0 < dIn (layerBuPrefix b0 C'.P j) w)).card + 2 * (H jf).card + 2 * st.movedIn jf := by
        have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        omega
      have hcardR : (((Vc c).filter (fun w =>
          (dOut (C'.E j ∪ C'.Q j) w = 0 ∧ dIn (C'.E j ∪ C'.Q j) w = 0) ∧
          ¬(dOut (C'.E j ∪ C'.Q j ∪ H jf ∪ curBu st jf) w = 0 ∧
            dIn (C'.E j ∪ C'.Q j ∪ H jf ∪ curBu st jf) w = 0))).card : ℝ) ≤
          (((Vc c).filter (fun w => 0 < dOut (layerBuPrefix b0 C'.P j) w ∨
            0 < dIn (layerBuPrefix b0 C'.P j) w)).card : ℝ) +
          2 * ((H jf).card : ℝ) + 2 * (st.movedIn jf : ℝ) := by exact_mod_cast hcard_le
      have hlayer := PB.hlayer_vc_card j c
      have hH_le : ((H jf).card : ℝ) ≤ (K_H : ℝ) := by exact_mod_cast hH_card jf
      have hmv := hmove_fin jf
      have hb0_le := PB.hb0_le
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hd4_le1 : d ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hd0) (le_of_lt hd1)
      have hd5_le1 : d ^ 5 ≤ 1 := pow_le_one₀ (le_of_lt hd0) (le_of_lt hd1)
      have hρCA_pos : 0 < closeRhoCA d ηc := lt_min (by positivity) (by positivity)
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hb0_small : (b0 : ℝ) ≤ (closeRhoCA d ηc * d / 100000) * (m : ℝ) := by
        have hd3 : d ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hd0) (le_of_lt hd1)
        have hd4_le_d : d ^ 4 ≤ d := by
          have := mul_le_mul_of_nonneg_left hd3 (le_of_lt hd0)
          have hpow : d * d ^ 3 = d ^ 4 := by ring
          linarith only [this, hpow]
        have hnum : closeRhoCA d ηc * d ^ 4 * ν ≤ closeRhoCA d ηc * d := by
          have h1 := mul_le_mul_of_nonneg_left hd4_le_d (le_of_lt hρCA_pos)
          have h2 := mul_le_mul_of_nonneg_left hν1 (by positivity : (0 : ℝ) ≤ closeRhoCA d ηc * d ^ 4)
          linarith only [h1, h2]
        have hdiv : closeRhoCA d ηc * d ^ 4 * ν / (100000 * (L : ℝ)) ≤
            closeRhoCA d ηc * d / 100000 := by
          have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
          have h1 : closeRhoCA d ηc * d ^ 4 * ν / (100000 * (L : ℝ)) ≤
              closeRhoCA d ηc * d ^ 4 * ν / 100000 := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            linarith only [hL1]
          have h2 : closeRhoCA d ηc * d ^ 4 * ν / 100000 ≤ closeRhoCA d ηc * d / 100000 :=
            div_le_div_of_nonneg_right hnum (by positivity)
          linarith only [h1, h2]
        have hmul := mul_le_mul_of_nonneg_right hdiv hm_nn
        linarith only [hb0_le, hmul]
      have hout_nn : (0 : ℝ) ≤ (st.movedOut jf : ℝ) := Nat.cast_nonneg _
      have hb0_nn : (0 : ℝ) ≤ (b0 : ℝ) := Nat.cast_nonneg _
      have hd5_b0 : d ^ 5 * (b0 : ℝ) ≤ (b0 : ℝ) := by
        have := mul_le_mul_of_nonneg_right hd5_le1 hb0_nn
        linarith only [this]
      have hmv_in : (st.movedIn jf : ℝ) ≤ (1 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ) := by
        push_cast at hmv; linarith only [hmv, hout_nn]
      have hpos_term : (0 : ℝ) ≤ closeRhoCA d ηc * d * (m : ℝ) := by positivity
      linarith only [hcardR, hlayer, hH_le, hKH_small, hmv_in, hd5_b0, hb0_small, hb0_nn, hpos_term]
    · simp only [hj, dite_false]
      have hemp : (Vc c).filter (fun w =>
          (dOut (C'.E j ∪ C'.Q j) w = 0 ∧ dIn (C'.E j ∪ C'.Q j) w = 0) ∧
          ¬(dOut (C'.E j ∪ C'.Q j) w = 0 ∧ dIn (C'.E j ∪ C'.Q j) w = 0)) = ∅ := by
        ext w; simp
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      have hρCA_pos : 0 < closeRhoCA d ηc := lt_min (by positivity) (by positivity)
      positivity
  -- 6. Derive `hBc_out`, `hBc_in`, `hD_out`, `hD_in` for `P j`.
  have hBc_out : ∀ (j : Fin rE) (i : Fin L) (u : V), u ∈ Vc i →
      (closeRhoCA d ηc * d / 16) * (m : ℝ) ≤
        (((Vc (cycSucc hL i)).filter (fun w =>
          (u, w) ∈ Bc ∧ dOut (P j) w = 0 ∧ dIn (P j) w = 0)).card : ℝ) := by
    intro j i u hu
    have h1 := hCert.hBc_avoid_out j i u hu
    have h2 := hextra_vc j (cycSucc hL i)
    have hsub : (Vc (cycSucc hL i)).filter (fun w =>
        (u, w) ∈ Bc ∧ dOut (C'.E j ∪ C'.Q j) w = 0 ∧ dIn (C'.E j ∪ C'.Q j) w = 0) ⊆
        (Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ Bc ∧ dOut (P j) w = 0 ∧ dIn (P j) w = 0) ∪
        (Vc (cycSucc hL i)).filter (fun w =>
          (dOut (C'.E j ∪ C'.Q j) w = 0 ∧ dIn (C'.E j ∪ C'.Q j) w = 0) ∧
          ¬(dOut (P j) w = 0 ∧ dIn (P j) w = 0)) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwV, hBc, ho, hi⟩
      by_cases hP : dOut (P j) w = 0 ∧ dIn (P j) w = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwV, hBc, hP.1, hP.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwV, ⟨ho, hi⟩, hP⟩)
    have hcard : (((Vc (cycSucc hL i)).filter (fun w =>
        (u, w) ∈ Bc ∧ dOut (C'.E j ∪ C'.Q j) w = 0 ∧ dIn (C'.E j ∪ C'.Q j) w = 0)).card : ℝ) ≤
        (((Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ Bc ∧ dOut (P j) w = 0 ∧ dIn (P j) w = 0)).card : ℝ) +
        (((Vc (cycSucc hL i)).filter (fun w =>
          (dOut (C'.E j ∪ C'.Q j) w = 0 ∧ dIn (C'.E j ∪ C'.Q j) w = 0) ∧
          ¬(dOut (P j) w = 0 ∧ dIn (P j) w = 0))).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hρCA_pos : 0 < closeRhoCA d ηc := lt_min (by positivity) (by positivity)
    have hpos : (0 : ℝ) ≤ closeRhoCA d ηc * d * (m : ℝ) := by positivity
    linarith only [h1, h2, hcard, hpos]
  have hBc_in : ∀ (j : Fin rE) (i : Fin L) (w : V), w ∈ Vc (cycSucc hL i) →
      (closeRhoCA d ηc * d / 16) * (m : ℝ) ≤
        (((Vc i).filter (fun u =>
          (u, w) ∈ Bc ∧ dOut (P j) u = 0 ∧ dIn (P j) u = 0)).card : ℝ) := by
    intro j i w hw
    have h1 := hCert.hBc_avoid_in j i w hw
    have h2 := hextra_vc j i
    have hsub : (Vc i).filter (fun u =>
        (u, w) ∈ Bc ∧ dOut (C'.E j ∪ C'.Q j) u = 0 ∧ dIn (C'.E j ∪ C'.Q j) u = 0) ⊆
        (Vc i).filter (fun u => (u, w) ∈ Bc ∧ dOut (P j) u = 0 ∧ dIn (P j) u = 0) ∪
        (Vc i).filter (fun u =>
          (dOut (C'.E j ∪ C'.Q j) u = 0 ∧ dIn (C'.E j ∪ C'.Q j) u = 0) ∧
          ¬(dOut (P j) u = 0 ∧ dIn (P j) u = 0)) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huV, hBc, ho, hi⟩
      by_cases hP : dOut (P j) u = 0 ∧ dIn (P j) u = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huV, hBc, hP.1, hP.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huV, ⟨ho, hi⟩, hP⟩)
    have hcard : (((Vc i).filter (fun u =>
        (u, w) ∈ Bc ∧ dOut (C'.E j ∪ C'.Q j) u = 0 ∧ dIn (C'.E j ∪ C'.Q j) u = 0)).card : ℝ) ≤
        (((Vc i).filter (fun u => (u, w) ∈ Bc ∧ dOut (P j) u = 0 ∧ dIn (P j) u = 0)).card : ℝ) +
        (((Vc i).filter (fun u =>
          (dOut (C'.E j ∪ C'.Q j) u = 0 ∧ dIn (C'.E j ∪ C'.Q j) u = 0) ∧
          ¬(dOut (P j) u = 0 ∧ dIn (P j) u = 0))).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hρCA_pos : 0 < closeRhoCA d ηc := lt_min (by positivity) (by positivity)
    have hpos : (0 : ℝ) ≤ closeRhoCA d ηc * d * (m : ℝ) := by positivity
    linarith only [h1, h2, hcard, hpos]
  have hD_out : ∀ (j : Fin rE) (i : Fin L) (u : V), u ∈ Vc i →
      (d / 4) * (m : ℝ) ≤
        (((Vc (cycSucc hL i)).filter (fun w =>
          (u, w) ∈ D ∧ dOut (P j) w = 0 ∧ dIn (P j) w = 0)).card : ℝ) := by
    intro j i u hu
    have h1 := C'.hEQ_avoid_D_out j i u hu
    have h2 := hextra_vc j (cycSucc hL i)
    have hsub : (Vc (cycSucc hL i)).filter (fun w =>
        (u, w) ∈ D ∧ dOut (C'.E j ∪ C'.Q j) w = 0 ∧ dIn (C'.E j ∪ C'.Q j) w = 0) ⊆
        (Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ D ∧ dOut (P j) w = 0 ∧ dIn (P j) w = 0) ∪
        (Vc (cycSucc hL i)).filter (fun w =>
          (dOut (C'.E j ∪ C'.Q j) w = 0 ∧ dIn (C'.E j ∪ C'.Q j) w = 0) ∧
          ¬(dOut (P j) w = 0 ∧ dIn (P j) w = 0)) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwV, hD, ho, hi⟩
      by_cases hP : dOut (P j) w = 0 ∧ dIn (P j) w = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwV, hD, hP.1, hP.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwV, ⟨ho, hi⟩, hP⟩)
    have hcard : (((Vc (cycSucc hL i)).filter (fun w =>
        (u, w) ∈ D ∧ dOut (C'.E j ∪ C'.Q j) w = 0 ∧ dIn (C'.E j ∪ C'.Q j) w = 0)).card : ℝ) ≤
        (((Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ D ∧ dOut (P j) w = 0 ∧ dIn (P j) w = 0)).card : ℝ) +
        (((Vc (cycSucc hL i)).filter (fun w =>
          (dOut (C'.E j ∪ C'.Q j) w = 0 ∧ dIn (C'.E j ∪ C'.Q j) w = 0) ∧
          ¬(dOut (P j) w = 0 ∧ dIn (P j) w = 0))).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hρCA_le1 : closeRhoCA d ηc ≤ 1 := le_trans (min_le_right _ _) (by linarith)
    have hdm_nn : (0 : ℝ) ≤ d * (m : ℝ) := by positivity
    have hextra_le : (closeRhoCA d ηc * d / 32) * (m : ℝ) ≤ (d / 32) * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_right hρCA_le1 hdm_nn
      linarith only [this]
    linarith only [h1, h2, hcard, hextra_le, hdm_nn]
  have hD_in : ∀ (j : Fin rE) (i : Fin L) (w : V), w ∈ Vc (cycSucc hL i) →
      (d / 4) * (m : ℝ) ≤
        (((Vc i).filter (fun u =>
          (u, w) ∈ D ∧ dOut (P j) u = 0 ∧ dIn (P j) u = 0)).card : ℝ) := by
    intro j i w hw
    have h1 := C'.hEQ_avoid_D_in j i w hw
    have h2 := hextra_vc j i
    have hsub : (Vc i).filter (fun u =>
        (u, w) ∈ D ∧ dOut (C'.E j ∪ C'.Q j) u = 0 ∧ dIn (C'.E j ∪ C'.Q j) u = 0) ⊆
        (Vc i).filter (fun u => (u, w) ∈ D ∧ dOut (P j) u = 0 ∧ dIn (P j) u = 0) ∪
        (Vc i).filter (fun u =>
          (dOut (C'.E j ∪ C'.Q j) u = 0 ∧ dIn (C'.E j ∪ C'.Q j) u = 0) ∧
          ¬(dOut (P j) u = 0 ∧ dIn (P j) u = 0)) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huV, hD, ho, hi⟩
      by_cases hP : dOut (P j) u = 0 ∧ dIn (P j) u = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huV, hD, hP.1, hP.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huV, ⟨ho, hi⟩, hP⟩)
    have hcard : (((Vc i).filter (fun u =>
        (u, w) ∈ D ∧ dOut (C'.E j ∪ C'.Q j) u = 0 ∧ dIn (C'.E j ∪ C'.Q j) u = 0)).card : ℝ) ≤
        (((Vc i).filter (fun u => (u, w) ∈ D ∧ dOut (P j) u = 0 ∧ dIn (P j) u = 0)).card : ℝ) +
        (((Vc i).filter (fun u =>
          (dOut (C'.E j ∪ C'.Q j) u = 0 ∧ dIn (C'.E j ∪ C'.Q j) u = 0) ∧
          ¬(dOut (P j) u = 0 ∧ dIn (P j) u = 0))).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hρCA_le1 : closeRhoCA d ηc ≤ 1 := le_trans (min_le_right _ _) (by linarith)
    have hdm_nn : (0 : ℝ) ≤ d * (m : ℝ) := by positivity
    have hextra_le : (closeRhoCA d ηc * d / 32) * (m : ℝ) ≤ (d / 32) * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_right hρCA_le1 hdm_nn
      linarith only [this]
    linarith only [h1, h2, hcard, hextra_le, hdm_nn]
  -- 7. Sequential closure over `t ≤ rE` via `Close.Ham.close_single_layer`.
  have hind : ∀ (t : ℕ) (ht : t ≤ rE), ∃ M : Fin t → Finset (V × V),
      (∀ j : Fin t, M j ⊆ Bc) ∧
      (∀ j1 j2 : Fin t, j1 ≠ j2 → Disjoint (M j1) (M j2)) ∧
      (∀ j : Fin t, Disjoint (P ⟨j.1, by omega⟩) (M j)) ∧
      (∀ j : Fin t, IsDirHamiltonCycle (P ⟨j.1, by omega⟩ ∪ M j) (P ⟨j.1, by omega⟩ ∪ M j)) ∧
      (∀ j : Fin t, ∀ v ∈ V0, dOut (M j) v = 0 ∧ dIn (M j) v = 0) ∧
      (∀ j : Fin t, ∀ v ∉ V0, dOut (M j) v = 1 - dOut (P ⟨j.1, by omega⟩) v ∧
        dIn (M j) v = 1 - dIn (P ⟨j.1, by omega⟩) v) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ t ih =>
      intro ht
      obtain ⟨M, hM_sub, hM_disj, hPM_disj, hM_ham, hM_V0, hM_deg⟩ := ih (by omega)
      set U_cur : Finset (V × V) := Finset.univ.biUnion M
      have hU_deg : ∀ v : V,
          (dOut U_cur v : ℝ) ≤ (closeRhoCA d ηc * d * closeAlpha0 d ηc / 32768) * (m : ℝ) ∧
          (dIn U_cur v : ℝ) ≤ (closeRhoCA d ηc * d * closeAlpha0 d ηc / 32768) * (m : ℝ) := by
        intro v
        have hOut_le : dOut U_cur v ≤ t := by
          rw [dOut_biUnion_disj _ _ (fun i _ j _ hij => hM_disj i j hij)]
          calc ∑ j : Fin t, dOut (M j) v ≤ ∑ _j : Fin t, 1 := Finset.sum_le_sum (fun j _ => by
                  by_cases hv : v ∈ V0
                  · rw [(hM_V0 j v hv).1]; omega
                  · rw [(hM_deg j v hv).1]; omega)
            _ = t := by simp
        have hIn_le : dIn U_cur v ≤ t := by
          rw [dIn_biUnion_disj _ _ (fun i _ j _ hij => hM_disj i j hij)]
          calc ∑ j : Fin t, dIn (M j) v ≤ ∑ _j : Fin t, 1 := Finset.sum_le_sum (fun j _ => by
                  by_cases hv : v ∈ V0
                  · rw [(hM_V0 j v hv).2]; omega
                  · rw [(hM_deg j v hv).2]; omega)
            _ = t := by simp
        exact ⟨le_trans (by exact_mod_cast (le_trans hOut_le (by omega : t ≤ rE))) hrE_ub,
          le_trans (by exact_mod_cast (le_trans hIn_le (by omega : t ≤ rE))) hrE_ub⟩
      let jt : Fin rE := ⟨t, by omega⟩
      obtain ⟨Mt, hMt_sub, hPt_disj, hMt_ham, hMt_V0, hMt_deg⟩ :=
        close_single_layer hL hL2 hm_pos hd0 hd1 hηc0 hε_d32 hn3 hn0_le hn0_pos hm_large
          hVc_card hVc_disj hV0_disj hV_cov hD_reg hCert.hBc_good_slice hU_deg
          (hP_acyc jt) (hP_V0 jt) (hP_deg jt) (hP_bal jt)
          (hBc_out jt) (hBc_in jt) (hD_out jt) (hD_in jt) hT46
      let M' : Fin (t + 1) → Finset (V × V) := fun j => if h : j.1 < t then M ⟨j.1, h⟩ else Mt
      have hMt_disj_U : Disjoint U_cur Mt := Finset.disjoint_left.mpr (fun p hpU hpMt =>
        (Finset.mem_sdiff.mp (hMt_sub hpMt)).2 hpU)
      refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; dsimp only [M']; by_cases h : j.1 < t <;> simp only [h, dite_true, dite_false]
        · exact hM_sub ⟨j.1, h⟩
        · exact hMt_sub.trans Finset.sdiff_subset
      · intro j1 j2 hne; dsimp only [M']
        by_cases h1 : j1.1 < t <;> by_cases h2 : j2.1 < t <;> simp only [h1, h2, dite_true, dite_false]
        · exact hM_disj ⟨j1.1, h1⟩ ⟨j2.1, h2⟩ (fun h => hne (Fin.ext (Fin.mk.inj h)))
        · exact hMt_disj_U.mono_left (Finset.subset_biUnion_of_mem M (Finset.mem_univ (⟨j1.1, h1⟩ : Fin t)))
        · exact (hMt_disj_U.mono_left (Finset.subset_biUnion_of_mem M (Finset.mem_univ (⟨j2.1, h2⟩ : Fin t)))).symm
        · have hj1 := j1.2; have hj2 := j2.2
          exact absurd (Fin.ext (by omega : j1.1 = j2.1)) hne
      · intro j; dsimp only [M']; by_cases h : j.1 < t <;> simp only [h, dite_true, dite_false]
        · exact hPM_disj ⟨j.1, h⟩
        · have hjlt := j.2
          have hj : (⟨j.1, by omega⟩ : Fin rE) = jt := Fin.ext (by dsimp [jt]; omega)
          rw [hj]; exact hPt_disj
      · intro j; dsimp only [M']; by_cases h : j.1 < t <;> simp only [h, dite_true, dite_false]
        · exact hM_ham ⟨j.1, h⟩
        · have hjlt := j.2
          have hj : (⟨j.1, by omega⟩ : Fin rE) = jt := Fin.ext (by dsimp [jt]; omega)
          rw [hj]; exact hMt_ham
      · intro j v hv; dsimp only [M']; by_cases h : j.1 < t <;> simp only [h, dite_true, dite_false]
        · exact hM_V0 ⟨j.1, h⟩ v hv
        · exact hMt_V0 v hv
      · intro j v hv; dsimp only [M']; by_cases h : j.1 < t <;> simp only [h, dite_true, dite_false]
        · exact hM_deg ⟨j.1, h⟩ v hv
        · have hjlt := j.2
          have hj : (⟨j.1, by omega⟩ : Fin rE) = jt := Fin.ext (by dsimp [jt]; omega)
          rw [hj]; exact hMt_deg v hv
  obtain ⟨M, hM_sub, hM_disj, hPM_disj, hM_ham, _, hM_deg⟩ := hind rE le_rfl
  set Bnc : Finset (V × V) := C'.Be ∪ C'.Bq ∪ C'.Bu
  set U_all : Finset (V × V) := Finset.univ.biUnion M
  set H1 : Finset (V × V) := Bc \ U_all
  have hU_sub_Bc : U_all ⊆ Bc := Finset.biUnion_subset.mpr (fun j _ => hM_sub j)
  refine ⟨H1, Finset.sdiff_subset, ?_, ?_⟩
  · -- `IsPureCyclicBlowup hL V0 Vc H1 (rCA_chord - rE + k_left)`
    refine ⟨fun u v huv => hCert.hBc_cyclic u v (Finset.sdiff_subset huv), fun v hv => ?_⟩
    have hP_sum_out : ∑ j : Fin rE, dOut (P j) v = dOut Bnc v + k_left := by
      rw [← dOut_biUnion_disj _ _ (fun i _ j _ hij => hP_disj i j hij), hP_union,
        dOut_union_disj hH_disj_Bnc.symm v, (hH_reg v hv).1]
    have hP_sum_in : ∑ j : Fin rE, dIn (P j) v = dIn Bnc v + k_left := by
      rw [← dIn_biUnion_disj _ _ (fun i _ j _ hij => hP_disj i j hij), hP_union,
        dIn_union_disj hH_disj_Bnc.symm v, (hH_reg v hv).2]
    have hU_out : dOut U_all v + (dOut Bnc v + k_left) = rE := by
      rw [← hP_sum_out, dOut_biUnion_disj _ _ (fun i _ j _ hij => hM_disj i j hij),
        ← Finset.sum_add_distrib]
      calc ∑ j : Fin rE, (dOut (M j) v + dOut (P j) v)
          = ∑ _j : Fin rE, 1 := Finset.sum_congr rfl (fun j _ => by
              have h1 := (hM_deg j v hv).1; simp only [Fin.eta] at h1
              have h2 := (hP_deg j v hv).1; omega)
        _ = rE := by simp
    have hU_in : dIn U_all v + (dIn Bnc v + k_left) = rE := by
      rw [← hP_sum_in, dIn_biUnion_disj _ _ (fun i _ j _ hij => hM_disj i j hij),
        ← Finset.sum_add_distrib]
      calc ∑ j : Fin rE, (dIn (M j) v + dIn (P j) v)
          = ∑ _j : Fin rE, 1 := Finset.sum_congr rfl (fun j _ => by
              have h1 := (hM_deg j v hv).2; simp only [Fin.eta] at h1
              have h2 := (hP_deg j v hv).2; omega)
        _ = rE := by simp
    have hBc_d := hCert.hBc_deg v hv
    have hrCA_ge := hCert.hrCA_ge
    rw [dOut_sdiff_of_subset hU_sub_Bc v, dIn_sdiff_of_subset hU_sub_Bc v, hBc_d.1, hBc_d.2]
    change (rCA_chord - dOut Bnc v) - dOut U_all v = rCA_chord - rE + k_left ∧
      (rCA_chord - dIn Bnc v) - dIn U_all v = rCA_chord - rE + k_left
    exact ⟨by omega, by omega⟩
  · -- `HasDirHamiltonDecomposition (((Bc ∪ Bnc) \ H1) ∪ H_left) rE`
    let Cfam : Fin rE → Finset (V × V) := fun j => P j ∪ M j
    have hU_eq : Finset.univ.biUnion Cfam = ((Bc ∪ Bnc) \ H1) ∪ H_left := by
      have hbi : Finset.univ.biUnion Cfam = (Bnc ∪ H_left) ∪ U_all := by
        rw [← hP_union]
        ext p; simp only [Cfam, U_all, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
        exact ⟨fun ⟨j, hj⟩ => hj.elim (fun h => Or.inl ⟨j, h⟩) (fun h => Or.inr ⟨j, h⟩),
          fun h => h.elim (fun ⟨j, hj⟩ => ⟨j, Or.inl hj⟩) (fun ⟨j, hj⟩ => ⟨j, Or.inr hj⟩)⟩
      rw [hbi]
      ext p
      simp only [Finset.mem_union, Finset.mem_sdiff, H1]
      constructor
      · rintro ((hBnc | hH) | hU)
        · left; refine ⟨Or.inr hBnc, fun hp => Finset.disjoint_left.mp hCert.hBc_disj hp.1 hBnc⟩
        · exact Or.inr hH
        · left; exact ⟨Or.inl (hU_sub_Bc hU), fun hp => hp.2 hU⟩
      · rintro (⟨hBc | hBnc, hnot⟩ | hH)
        · right; by_contra hU; exact hnot ⟨hBc, hU⟩
        · exact Or.inl (Or.inl hBnc)
        · exact Or.inl (Or.inr hH)
    refine ⟨Cfam, ?_, ?_, hU_eq⟩
    · intro j
      obtain ⟨h3, _, f, hf⟩ := hM_ham j
      refine ⟨h3, ?_, f, hf⟩
      rw [← hU_eq]; exact Finset.subset_biUnion_of_mem Cfam (Finset.mem_univ j)
    · intro j1 j2 hne
      have hdisj_Bc_P : ∀ j : Fin rE, Disjoint Bc (P j) := fun j => by
        have hP_sub : P j ⊆ Bnc ∪ H_left := by
          rw [← hP_union]; exact Finset.subset_biUnion_of_mem P (Finset.mem_univ j)
        exact (Finset.disjoint_union_right.mpr
          ⟨hCert.hBc_disj, (hH_disj_all.mono_right Finset.subset_union_left).symm⟩).mono_right hP_sub
      exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hP_disj j1 j2 hne, ((hdisj_Bc_P j1).mono_left (hM_sub j2)).symm⟩,
         Finset.disjoint_union_right.mpr ⟨(hdisj_Bc_P j2).mono_left (hM_sub j1), hM_disj j1 j2 hne⟩⟩

end LayerClose

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb
