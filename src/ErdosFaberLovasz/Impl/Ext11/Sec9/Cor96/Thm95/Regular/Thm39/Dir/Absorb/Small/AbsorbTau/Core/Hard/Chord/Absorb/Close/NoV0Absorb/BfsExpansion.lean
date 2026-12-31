import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb.UnitPathShift
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb.GreedyHLeft
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb.ClusterBalance

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbTauCoreStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

section BfsExpansion

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Index type for all chord steps `(i, st)` of a universal walk `U`. -/
abbrev ChordStepIdx {L : ℕ} (len : Fin L → ℕ) : Type :=
  (i : Fin L) × Fin (len i)

/-- Saturation threshold `5 · 10⁻¹⁰ · d⁵ · b0` on cumulative `movedIn j + movedOut j`. -/
noncomputable def satThresh (d : ℝ) (b0 : ℕ) : ℝ :=
  (5 / (10 : ℝ) ^ 10) * d ^ 5 * (b0 : ℝ)

omit [Fintype V] [DecidableEq V] in
/-- Saturated prefix layers excluded from intermediate BFS vertices. -/
noncomputable def satLayers {StepIdx : Type} {s : ℕ} (d : ℝ) (b0 : ℕ)
    (st : TransferState V StepIdx s) : Finset (Fin s) := by
  classical
  exact Finset.univ.filter (fun j => satThresh d b0 ≤ ((st.movedIn j + st.movedOut j : ℕ) : ℝ))

omit [Fintype V] in
/-- One-step reverse BFS neighborhood `N_raw(T) ⊆ Fin s \ T`. -/
noncomputable def rawNeighbors {StepIdx : Type} [Fintype StepIdx] {s : ℕ}
    (base : Fin s → Finset (V × V)) (st : TransferState V StepIdx s)
    (idx : StepIdx) (T : Finset (Fin s)) : Finset (Fin s) := by
  classical
  exact (Finset.univ \ T).filter (fun j' => ∃ j ∈ T, CanMove base st idx j' j)

omit [Fintype V] in
lemma mem_rawNeighbors {StepIdx : Type} [Fintype StepIdx] {s : ℕ}
    {base : Fin s → Finset (V × V)} {st : TransferState V StepIdx s}
    {idx : StepIdx} {T : Finset (Fin s)} {j' : Fin s} :
    j' ∈ rawNeighbors base st idx T ↔ j' ∉ T ∧ ∃ j ∈ T, CanMove base st idx j' j := by
  classical
  simp [rawNeighbors]

lemma init_step_disj {L m n rE ℓ0 b0 : ℕ} {hL : 0 < L} {d η ν γ : ℝ}
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    {C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE}
    (PB : PrefixCleanBuCert hL m d η ν γ n D V0 Vc R ℓ0 U rE C' C' b0)
    (p1 p2 : ChordStepIdx U.len) (j1 j2 : Fin (rE / 2))
    (hne : (p1, j1) ≠ (p2, j2)) :
    Disjoint (PB.stepArcs p1.1 p1.2 j1) (PB.stepArcs p2.1 p2.2 j2) :=
  PB.hstep_disj p1.1 p2.1 p1.2 p2.2 j1 j2 (fun h => by
    apply hne
    rcases p1 with ⟨i1, st1⟩; rcases p2 with ⟨i2, st2⟩
    cases h; rfl)

omit [Fintype V] in
/-- In a matching (`dOut + dIn ≤ 1` outside `V0`) with no `V0`-incident arcs, at most `|S|`
arcs can be incident to a vertex set `S`. -/
lemma card_filter_hit_le_card_of_matching {V0 : Finset V} {A : Finset (V × V)}
    (hnoV0 : ∀ e ∈ A, e.1 ∉ V0 ∧ e.2 ∉ V0)
    (hvdisj : ∀ v, v ∉ V0 → dOut A v + dIn A v ≤ 1)
    (S : Finset V) :
    (A.filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)).card ≤ S.card := by
  let f : V × V → V := fun e => if e.1 ∈ S then e.1 else e.2
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨_, h1 | h2⟩
    · simp [f, h1]
    · dsimp only [f]; split_ifs with h1 <;> assumption
  · intro e1 he1 e2 he2 hfeq
    by_contra hne
    rcases Finset.mem_filter.mp he1 with ⟨he1A, he1S⟩
    rcases Finset.mem_filter.mp he2 with ⟨he2A, he2S⟩
    set v := f e1
    have hv_e1 : e1.1 = v ∨ e1.2 = v := by
      dsimp only [v, f]; split_ifs <;> simp
    have hv_e2 : e2.1 = v ∨ e2.2 = v := by
      have : f e2 = v := hfeq.symm
      dsimp only [f] at this; split_ifs at this <;> simp [this]
    have hv_noV0 : v ∉ V0 := by
      rcases hv_e1 with h | h <;> rw [← h]
      · exact (hnoV0 e1 he1A).1
      · exact (hnoV0 e1 he1A).2
    have hdeg := hvdisj v hv_noV0
    have hge2 : 2 ≤ dOut A v + dIn A v := by
      rcases hv_e1 with h1 | h1 <;> rcases hv_e2 with h2 | h2
      · have hsub : ({e1, e2} : Finset (V × V)) ⊆ A.filter (fun a => a.1 = v) := by
          intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact Finset.mem_filter.mpr ⟨he1A, h1⟩
          · rcases Finset.mem_singleton.mp ha' with rfl
            exact Finset.mem_filter.mpr ⟨he2A, h2⟩
        have h2le : 2 ≤ dOut A v := by
          unfold dOut; exact le_trans (by rw [Finset.card_pair hne]) (Finset.card_le_card hsub)
        omega
      · have ho : 1 ≤ dOut A v := Finset.card_pos.mpr ⟨e1, Finset.mem_filter.mpr ⟨he1A, h1⟩⟩
        have hi : 1 ≤ dIn A v := Finset.card_pos.mpr ⟨e2, Finset.mem_filter.mpr ⟨he2A, h2⟩⟩
        omega
      · have ho : 1 ≤ dOut A v := Finset.card_pos.mpr ⟨e2, Finset.mem_filter.mpr ⟨he2A, h2⟩⟩
        have hi : 1 ≤ dIn A v := Finset.card_pos.mpr ⟨e1, Finset.mem_filter.mpr ⟨he1A, h1⟩⟩
        omega
      · have hsub : ({e1, e2} : Finset (V × V)) ⊆ A.filter (fun a => a.2 = v) := by
          intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact Finset.mem_filter.mpr ⟨he1A, h1⟩
          · rcases Finset.mem_singleton.mp ha' with rfl
            exact Finset.mem_filter.mpr ⟨he2A, h2⟩
        have h2le : 2 ≤ dIn A v := by
          unfold dIn; exact le_trans (by rw [Finset.card_pair hne]) (Finset.card_le_card hsub)
        omega
    omega

lemma eqIsoSet_card_ge {L m n rE ℓ0 : ℕ} {hL : 0 < L} {d γ ν : ℝ}
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (hm_pos : 0 < m) (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (j : Fin (rE / 2)) (c : Fin L) :
    (d / 2) * (m : ℝ) ≤ ((eqIsoSet Vc C'.E C'.Q (prefixFin j) c).card : ℝ) := by
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by rw [hVc_card (cycPred hL c)]; exact hm_pos)
  have h1 := C'.hEQ_avoid_D_out (prefixFin j) (cycPred hL c) u0 hu0
  rw [cycSucc_cycPred hL c] at h1
  have hsub : (Vc c).filter (fun w =>
      (u0, w) ∈ D ∧ dOut (C'.E (prefixFin j) ∪ C'.Q (prefixFin j)) w = 0 ∧
      dIn (C'.E (prefixFin j) ∪ C'.Q (prefixFin j)) w = 0) ⊆
      eqIsoSet Vc C'.E C'.Q (prefixFin j) c := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwV, _, ho, hi⟩
    exact Finset.mem_filter.mpr ⟨hwV, ho, hi⟩
  exact le_trans h1 (by exact_mod_cast Finset.card_le_card hsub)

lemma eqBuIsoSet_card_ge {L m n rE ℓ0 b0 : ℕ} {hL : 0 < L} {d η ν γ : ℝ}
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (hd0 : 0 < d) (hd1 : d < 1) (hm_pos : 0 < m) (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (PB : PrefixCleanBuCert hL m d η ν γ n D V0 Vc R ℓ0 U rE C' C' b0)
    (j : Fin (rE / 2)) (c : Fin L) :
    (499 / 1000 : ℝ) * d * (m : ℝ) ≤
      ((eqBuIsoSet Vc C'.E C'.Q b0 C'.P (prefixFin j) c).card : ℝ) := by
  have hIso := eqIsoSet_card_ge hm_pos hVc_card C' j c
  have hBu := PB.hlayer_vc_card (prefixFin j) c
  have hηc_le : closeV3EtaChord d η ν ≤ d ^ 2 / 100000 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hρCA_le : closeRhoCA d (closeV3EtaChord d η ν) ≤ d ^ 2 / 200000 :=
    le_trans (min_le_left _ _) (by linarith)
  have hcoef_le : closeRhoCA d (closeV3EtaChord d η ν) * d / 64 ≤ (1 / 1000 : ℝ) * d := by
    have hd2_le : d ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hsub : eqIsoSet Vc C'.E C'.Q (prefixFin j) c ⊆
      eqBuIsoSet Vc C'.E C'.Q b0 C'.P (prefixFin j) c ∪
      (Vc c).filter (fun w => 0 < dOut (layerBuPrefix b0 C'.P (prefixFin j)) w ∨
        0 < dIn (layerBuPrefix b0 C'.P (prefixFin j)) w) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwV, hoEQ, hiEQ⟩
    by_cases hbu : dOut (layerBuPrefix b0 C'.P (prefixFin j)) w = 0 ∧
        dIn (layerBuPrefix b0 C'.P (prefixFin j)) w = 0
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwV, ?_, ?_⟩)
      · have := dOut_union_le (C'.E (prefixFin j) ∪ C'.Q (prefixFin j))
          (layerBuPrefix b0 C'.P (prefixFin j)) w
        omega
      · have := dIn_union_le (C'.E (prefixFin j) ∪ C'.Q (prefixFin j))
          (layerBuPrefix b0 C'.P (prefixFin j)) w
        omega
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwV, ?_⟩)
      omega
  have hcard_le : (eqIsoSet Vc C'.E C'.Q (prefixFin j) c).card ≤
      (eqBuIsoSet Vc C'.E C'.Q b0 C'.P (prefixFin j) c).card +
      ((Vc c).filter (fun w => 0 < dOut (layerBuPrefix b0 C'.P (prefixFin j)) w ∨
        0 < dIn (layerBuPrefix b0 C'.P (prefixFin j)) w)).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcard_leR : ((eqIsoSet Vc C'.E C'.Q (prefixFin j) c).card : ℝ) ≤
      ((eqBuIsoSet Vc C'.E C'.Q b0 C'.P (prefixFin j) c).card : ℝ) +
      (((Vc c).filter (fun w => 0 < dOut (layerBuPrefix b0 C'.P (prefixFin j)) w ∨
        0 < dIn (layerBuPrefix b0 C'.P (prefixFin j)) w)).card : ℝ) := by
    exact_mod_cast hcard_le
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hBu_le : (closeRhoCA d (closeV3EtaChord d η ν) * d / 64) * (m : ℝ) ≤
      (1 / 1000 : ℝ) * d * (m : ℝ) := by
    nlinarith
  linarith

/-- Any pair `(j0, j')` satisfying the `PB.hstep_pair` overlap thresholds yields a live
transfer edge `CanMove base st ⟨i, stStep⟩ j' j0`. -/
lemma good_implies_canMove {L m n rE ℓ0 b0 : ℕ} {hL : 0 < L} {d η ν γ : ℝ}
    (hd0 : 0 < d) (hb0_pos : 0 < b0)
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (PB : PrefixCleanBuCert hL m d η ν γ n D V0 Vc R ℓ0 U rE C' C' b0)
    {H : Fin (rE / 2) → Finset (V × V)}
    {st : TransferState V (ChordStepIdx U.len) (rE / 2)}
    (hV : ValidState V0 (fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j)
      (fun idx j => PB.stepArcs idx.1 idx.2 j) st)
    (hmove_bd : ∀ j : Fin (rE / 2),
      ((st.movedIn j + st.movedOut j : ℕ) : ℝ) ≤ (1 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ))
    (hH_bd : ∀ j : Fin (rE / 2),
      ((H j).card : ℝ) ≤ (1 / (10 : ℝ) ^ 20) * d ^ 5 * (b0 : ℝ))
    (idx : ChordStepIdx U.len) (j0 j' : Fin (rE / 2)) (hne : j0 ≠ j')
    (hU : (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤
      ((eqBuIsoSet Vc C'.E C'.Q b0 C'.P (prefixFin j0)
          (cycPred hL (U.seq idx.1 ⟨idx.2.1, Nat.lt_succ_of_lt idx.2.2⟩)) ∩
        eqIsoSet Vc C'.E C'.Q (prefixFin j')
          (cycPred hL (U.seq idx.1 ⟨idx.2.1, Nat.lt_succ_of_lt idx.2.2⟩))).card : ℝ))
    (hW : (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤
      ((eqBuIsoSet Vc C'.E C'.Q b0 C'.P (prefixFin j0)
          (U.seq idx.1 ⟨idx.2.1 + 1, Nat.succ_lt_succ idx.2.2⟩) ∩
        eqIsoSet Vc C'.E C'.Q (prefixFin j')
          (U.seq idx.1 ⟨idx.2.1 + 1, Nat.succ_lt_succ idx.2.2⟩)).card : ℝ)) :
    CanMove (fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j) st idx j' j0 := by
  let base : Fin (rE / 2) → Finset (V × V) := fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j
  let init : ChordStepIdx U.len → Fin (rE / 2) → Finset (V × V) :=
    fun p j => PB.stepArcs p.1 p.2 j
  have hinit_disj : ∀ (p1 p2 : ChordStepIdx U.len) (j1 j2 : Fin (rE / 2)),
      (p1, j1) ≠ (p2, j2) → Disjoint (init p1 j1) (init p2 j2) := init_step_disj PB
  set ca := cycPred hL (U.seq idx.1 ⟨idx.2.1, Nat.lt_succ_of_lt idx.2.2⟩)
  set cb := U.seq idx.1 ⟨idx.2.1 + 1, Nat.succ_lt_succ idx.2.2⟩
  set U0 := eqBuIsoSet Vc C'.E C'.Q b0 C'.P (prefixFin j0) ca
  set W0 := eqBuIsoSet Vc C'.E C'.Q b0 C'.P (prefixFin j0) cb
  set A := (PB.stepArcs idx.1 idx.2 j').filter (fun e => e.1 ∈ U0 ∧ e.2 ∈ W0)
  have hA_ge : (1 / (10 : ℝ) ^ 8) * d ^ 5 * (b0 : ℝ) ≤ (A.card : ℝ) :=
    PB.hstep_pair idx.1 idx.2 j0 j' hne hU hW
  -- Newly occupied vertices in `j0` relative to `E ∪ Q ∪ initBu j0`.
  set diffJ0 : Finset (V × V) := H j0 ∪ (curBu st j0 \ initBu init j0)
  set BadV : Finset V := diffJ0.biUnion (fun e => {e.1, e.2})
  have hBadV_card : BadV.card ≤ 2 * (H j0).card + 2 * st.movedIn j0 := by
    have h1 : BadV.card ≤ ∑ e ∈ diffJ0, ({e.1, e.2} : Finset V).card := Finset.card_biUnion_le
    have h2 : ∑ e ∈ diffJ0, ({e.1, e.2} : Finset V).card ≤ ∑ _e ∈ diffJ0, 2 :=
      Finset.sum_le_sum (fun e _ => Finset.card_le_two)
    have h3 : diffJ0.card ≤ (H j0).card + (curBu st j0 \ initBu init j0).card :=
      Finset.card_union_le _ _
    have h4 : (curBu st j0 \ initBu init j0).card ≤ st.movedIn j0 := hV.hmoveIn j0
    simp only [Finset.sum_const, smul_eq_mul] at h2
    omega
  -- `A` is a matching on `V \ V0` because `A ⊆ layerBuPrefix b0 C'.P (prefixFin j')`.
  have hA_sub_bu : A ⊆ layerBuPrefix b0 C'.P (prefixFin j') := by
    intro e he
    have he' : e ∈ PB.stepArcs idx.1 idx.2 j' := (Finset.mem_filter.mp he).1
    unfold prefixFin
    rw [← PB.hstep_layer_eq j']
    exact Finset.mem_biUnion.mpr ⟨idx.1, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨idx.2, Finset.mem_univ _, he'⟩⟩
  have hA_noV0 : ∀ e ∈ A, e.1 ∉ V0 ∧ e.2 ∉ V0 := fun e he =>
    C'.hBu_noV0 e (PB.hstep_Bu_eq ▸ Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hA_sub_bu he⟩)
  have hA_vdisj : ∀ v, v ∉ V0 → dOut A v + dIn A v ≤ 1 := fun v hv => by
    have hsubL : A ⊆ C'.E (prefixFin j') ∪ C'.Q (prefixFin j') ∪
        layerBuPrefix b0 C'.P (prefixFin j') :=
      hA_sub_bu.trans Finset.subset_union_right
    exact le_trans (add_le_add (dOut_mono hsubL v) (dIn_mono hsubL v))
      (PB.hlayer_vdisj (prefixFin j') v hv)
  set A_moved : Finset (V × V) := A \ st.cur idx j'
  set A_hit : Finset (V × V) := A.filter (fun e => e.1 ∈ BadV ∨ e.2 ∈ BadV)
  have hAmoved_le : A_moved.card ≤ st.movedOut j' :=
    le_trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Finset.Subset.rfl))
      (hV.step_sdiff_le_movedOut hinit_disj idx j')
  have hAhit_le : A_hit.card ≤ BadV.card :=
    card_filter_hit_le_card_of_matching hA_noV0 hA_vdisj BadV
  set A_live : Finset (V × V) := A \ (A_moved ∪ A_hit)
  have hAlive_pos : 0 < A_live.card := by
    have hle : A.card ≤ A_live.card + A_moved.card + A_hit.card := by
      have h1 : A ⊆ A_live ∪ (A_moved ∪ A_hit) := fun e he => by
        by_cases hm : e ∈ A_moved ∪ A_hit
        · exact Finset.mem_union_right _ hm
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hm⟩)
      have h2 := le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
      have h3 := Finset.card_union_le A_moved A_hit
      omega
    have hleR : (A.card : ℝ) ≤ (A_live.card : ℝ) + (A_moved.card : ℝ) + (A_hit.card : ℝ) := by
      exact_mod_cast hle
    have hAmR : (A_moved.card : ℝ) ≤ (st.movedOut j' : ℝ) := by exact_mod_cast hAmoved_le
    have hAhR : (A_hit.card : ℝ) ≤ 2 * ((H j0).card : ℝ) + 2 * (st.movedIn j0 : ℝ) := by
      exact_mod_cast le_trans hAhit_le hBadV_card
    have hm1 := hmove_bd j'
    have hm2 := hmove_bd j0
    have hHj0 := hH_bd j0
    have hpos : (0 : ℝ) < d ^ 5 * (b0 : ℝ) := by positivity
    have hliveR : (0 : ℝ) < (A_live.card : ℝ) := by
      push_cast at hm1 hm2
      have : (0 : ℝ) ≤ (st.movedIn j' : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (st.movedOut j0 : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast hliveR
  obtain ⟨e, he_live⟩ := Finset.card_pos.mp hAlive_pos
  rcases Finset.mem_sdiff.mp he_live with ⟨heA, he_not⟩
  have he_cur : e ∈ st.cur idx j' := by
    by_contra hnot
    exact he_not (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heA, hnot⟩))
  have he_not_bad : e.1 ∉ BadV ∧ e.2 ∉ BadV := by
    have hnhit : e ∉ A_hit := fun h => he_not (Finset.mem_union_right _ h)
    simp only [A_hit, Finset.mem_filter, heA, true_and, not_or] at hnhit
    exact hnhit
  have hinit_eq : initBu init j0 = layerBuPrefix b0 C'.P (prefixFin j0) := by
    unfold initBu prefixFin
    rw [← PB.hstep_layer_eq j0]
    ext a
    simp only [init, Finset.mem_biUnion, Finset.mem_univ, true_and, Sigma.exists]
  have hiso_of_mem : ∀ w : V,
      dOut (C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0) ∪ layerBuPrefix b0 C'.P (prefixFin j0)) w = 0 →
      dIn (C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0) ∪ layerBuPrefix b0 C'.P (prefixFin j0)) w = 0 →
      w ∉ BadV → isIso (curLayer base st j0) w := by
    intro w ho hi hwnot
    have hsub : curLayer base st j0 ⊆
        (C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0) ∪ layerBuPrefix b0 C'.P (prefixFin j0)) ∪ diffJ0 := by
      intro a ha
      rcases Finset.mem_union.mp ha with hb | hc
      · rcases Finset.mem_union.mp hb with hEQ | hH
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hEQ)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hH)
      · by_cases hainit : a ∈ initBu init j0
        · rw [hinit_eq] at hainit
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hainit)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hc, hainit⟩))
    have hdo_diff : dOut diffJ0 w = 0 := by
      unfold dOut; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha haw
      exact hwnot (Finset.mem_biUnion.mpr ⟨a, ha, by simp [haw]⟩)
    have hdi_diff : dIn diffJ0 w = 0 := by
      unfold dIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha haw
      exact hwnot (Finset.mem_biUnion.mpr ⟨a, ha, by simp [haw]⟩)
    have h1 := le_trans (dOut_mono hsub w) (dOut_union_le _ _ w)
    have h2 := le_trans (dIn_mono hsub w) (dIn_union_le _ _ w)
    exact ⟨by omega, by omega⟩
  have heU0 : e.1 ∈ U0 := (Finset.mem_filter.mp heA).2.1
  have heW0 : e.2 ∈ W0 := (Finset.mem_filter.mp heA).2.2
  have he1_iso := hiso_of_mem e.1 (Finset.mem_filter.mp heU0).2.1
    (Finset.mem_filter.mp heU0).2.2 he_not_bad.1
  have he2_iso := hiso_of_mem e.2 (Finset.mem_filter.mp heW0).2.1
    (Finset.mem_filter.mp heW0).2.2 he_not_bad.2
  exact ⟨e, he_cur, he1_iso, he2_iso⟩

/-- Count of layers `j ∈ T` where vertex `w ∉ V0` is NOT isolated in `curLayer base st j`
is bounded by `badPrefixCount C'.E C'.Q T w + s / 500 + 2 * k_left`. -/
lemma blocked_layers_card_le {L m n rE ℓ0 b0 k_left : ℕ} {hL : 0 < L} {d η ν γ : ℝ}
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (PB : PrefixCleanBuCert hL m d η ν γ n D V0 Vc R ℓ0 U rE C' C' b0)
    {H_left : Finset (V × V)}
    (hH_reg : ∀ v ∉ V0, dOut H_left v = k_left ∧ dIn H_left v = k_left)
    {H : Fin (rE / 2) → Finset (V × V)}
    (hH_disj : ∀ j1 j2 : Fin (rE / 2), j1 ≠ j2 → Disjoint (H j1) (H j2))
    (hH_union : Finset.univ.biUnion H = H_left)
    {st : TransferState V (ChordStepIdx U.len) (rE / 2)}
    (hV : ValidState V0 (fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j)
      (fun idx j => PB.stepArcs idx.1 idx.2 j) st)
    (T : Finset (Fin (rE / 2))) {w : V} (hw : w ∉ V0) :
    (T.filter (fun j =>
      ¬isIso (curLayer (fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j) st j) w)).card ≤
      badPrefixCount C'.E C'.Q T w + (rE / 2) / 500 + 2 * k_left := by
  let s := rE / 2
  let base : Fin (rE / 2) → Finset (V × V) := fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j
  let init : ChordStepIdx U.len → Fin (rE / 2) → Finset (V × V) := fun p j => PB.stepArcs p.1 p.2 j
  have hinit_disj : ∀ (p1 p2 : ChordStepIdx U.len) (j1 j2 : Fin (rE / 2)),
      (p1, j1) ≠ (p2, j2) → Disjoint (init p1 j1) (init p2 j2) := init_step_disj PB
  let S_EQ : Finset (Fin s) := T.filter (fun j =>
    0 < dOut (C'.E (prefixFin j) ∪ C'.Q (prefixFin j)) w ∨
    0 < dIn (C'.E (prefixFin j) ∪ C'.Q (prefixFin j)) w)
  let S_Bu : Finset (Fin s) := Finset.univ.filter (fun j =>
    0 < dOut (curBu st j) w ∨ 0 < dIn (curBu st j) w)
  let S_H : Finset (Fin s) := Finset.univ.filter (fun j =>
    0 < dOut (H j) w ∨ 0 < dIn (H j) w)
  have hsub : T.filter (fun j => ¬isIso (curLayer base st j) w) ⊆ S_EQ ∪ S_Bu ∪ S_H := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjT, hnot⟩
    unfold isIso curLayer base at hnot
    have ho1 := dOut_union_le (C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j) (curBu st j) w
    have ho2 := dOut_union_le (C'.E (prefixFin j) ∪ C'.Q (prefixFin j)) (H j) w
    have hi1 := dIn_union_le (C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j) (curBu st j) w
    have hi2 := dIn_union_le (C'.E (prefixFin j) ∪ C'.Q (prefixFin j)) (H j) w
    by_cases h1 : 0 < dOut (C'.E (prefixFin j) ∪ C'.Q (prefixFin j)) w ∨
        0 < dIn (C'.E (prefixFin j) ∪ C'.Q (prefixFin j)) w
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjT, h1⟩))
    · by_cases h2 : 0 < dOut (curBu st j) w ∨ 0 < dIn (curBu st j) w
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        omega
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
  have hS_Bu : S_Bu.card ≤ (rE / 2) / 500 := by
    have h1 := incident_layers_card_le (curBu st) (hV.curBu_disj hinit_disj) w
    rw [hBu_union] at h1
    have h2 := PB.hBu_deg_tight w hw
    have hrE2 := (rE_eq_two_mul_half C').1
    change (Finset.univ.filter (fun j : Fin (rE / 2) =>
      0 < dOut (curBu st j) w ∨ 0 < dIn (curBu st j) w)).card ≤ (rE / 2) / 500
    omega
  have hS_H : S_H.card ≤ 2 * k_left := by
    have h1 := incident_layers_card_le H hH_disj w
    rw [hH_union] at h1
    have h2 := hH_reg w hw
    change (Finset.univ.filter (fun j : Fin (rE / 2) =>
      0 < dOut (H j) w ∨ 0 < dIn (H j) w)).card ≤ 2 * k_left
    omega
  have hcard : (T.filter (fun j => ¬isIso (curLayer base st j) w)).card ≤
      S_EQ.card + S_Bu.card + S_H.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (S_EQ ∪ S_Bu) S_H
    have h3 := Finset.card_union_le S_EQ S_Bu
    omega
  have hSEQ_eq : S_EQ.card = badPrefixCount C'.E C'.Q T w := rfl
  have hfinal : (T.filter (fun j => ¬isIso (curLayer base st j) w)).card ≤
      badPrefixCount C'.E C'.Q T w + (rE / 2) / 500 + 2 * k_left := by omega
  exact hfinal

/-- **Regime 1 (`1 ≤ |T| ≤ 0.335 · s`)**: reverse BFS expands by at least `8 · 10⁻¹¹ · d⁷ · s`
outside `Sat`. -/
lemma bfs_regime1_expand {L m n rE ℓ0 b0 : ℕ} {hL : 0 < L} {d η ν γ : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hm_pos : 0 < m) (hb0_pos : 0 < b0)
    (hs_ge : 10000 ≤ rE / 2)
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (hV0_disj : ∀ c : Fin L, Disjoint V0 (Vc c))
    (C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (PB : PrefixCleanBuCert hL m d η ν γ n D V0 Vc R ℓ0 U rE C' C' b0)
    {H : Fin (rE / 2) → Finset (V × V)}
    {st : TransferState V (ChordStepIdx U.len) (rE / 2)}
    (hV : ValidState V0 (fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j)
      (fun idx j => PB.stepArcs idx.1 idx.2 j) st)
    (hmove_bd : ∀ j : Fin (rE / 2),
      ((st.movedIn j + st.movedOut j : ℕ) : ℝ) ≤ (1 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ))
    (hsat_bd : ((satLayers d b0 st).card : ℝ) ≤ (1 / (10 : ℝ) ^ 11) * d ^ 7 * ((rE / 2 : ℕ) : ℝ))
    (hH_bd : ∀ j : Fin (rE / 2),
      ((H j).card : ℝ) ≤ (1 / (10 : ℝ) ^ 20) * d ^ 5 * (b0 : ℝ))
    (idx : ChordStepIdx U.len) {T : Finset (Fin (rE / 2))}
    (hT_ne : T.Nonempty) (hT_hi : (T.card : ℝ) ≤ (335 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ)) :
    (8 / (10 : ℝ) ^ 11) * d ^ 7 * ((rE / 2 : ℕ) : ℝ) ≤
      (((rawNeighbors (fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j) st idx T \
        satLayers d b0 st).card : ℕ) : ℝ) := by
  let s := rE / 2
  let base : Fin (rE / 2) → Finset (V × V) := fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j
  obtain ⟨j0, hj0⟩ := hT_ne
  let ca := cycPred hL (U.seq idx.1 ⟨idx.2.1, Nat.lt_succ_of_lt idx.2.2⟩)
  let cb := U.seq idx.1 ⟨idx.2.1 + 1, Nat.succ_lt_succ idx.2.2⟩
  let U0 := eqBuIsoSet Vc C'.E C'.Q b0 C'.P (prefixFin j0) ca
  let W0 := eqBuIsoSet Vc C'.E C'.Q b0 C'.P (prefixFin j0) cb
  let Tc : Finset (Fin (rE / 2)) := Finset.univ \ T
  let U' : Fin (rE / 2) → Finset V := fun j' => eqIsoSet Vc C'.E C'.Q (prefixFin j') ca
  let W' : Fin (rE / 2) → Finset V := fun j' => eqIsoSet Vc C'.E C'.Q (prefixFin j') cb
  have hU0_ge : (499 / 1000 : ℝ) * d * (m : ℝ) ≤ (U0.card : ℝ) :=
    eqBuIsoSet_card_ge hd0 hd1 hm_pos hVc_card C' PB j0 ca
  have hW0_ge : (499 / 1000 : ℝ) * d * (m : ℝ) ≤ (W0.card : ℝ) :=
    eqBuIsoSet_card_ge hd0 hd1 hm_pos hVc_card C' PB j0 cb
  -- Double counting over `(u, v) ∈ U0 ×ˢ W0` and `j' ∈ Tc`.
  have hpair_sum_eq :
      ∑ j' ∈ Tc, ((U0 ∩ U' j').card : ℝ) * ((W0 ∩ W' j').card : ℝ) =
      ∑ p ∈ U0 ×ˢ W0, ((Tc.filter (fun j' => p.1 ∈ U' j' ∧ p.2 ∈ W' j')).card : ℝ) := by
    have hnat : ∑ j' ∈ Tc, (U0 ∩ U' j').card * (W0 ∩ W' j').card =
        ∑ p ∈ U0 ×ˢ W0, (Tc.filter (fun j' => p.1 ∈ U' j' ∧ p.2 ∈ W' j')).card := by
      calc ∑ j' ∈ Tc, (U0 ∩ U' j').card * (W0 ∩ W' j').card
          = ∑ j' ∈ Tc, ((U0 ∩ U' j') ×ˢ (W0 ∩ W' j')).card := by simp [Finset.card_product]
        _ = ∑ j' ∈ Tc, ∑ p ∈ U0 ×ˢ W0, if p.1 ∈ U' j' ∧ p.2 ∈ W' j' then 1 else 0 := by
            refine Finset.sum_congr rfl (fun j' _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext p; simp only [Finset.mem_product, Finset.mem_inter, Finset.mem_filter]; tauto
        _ = ∑ p ∈ U0 ×ˢ W0, ∑ j' ∈ Tc, if p.1 ∈ U' j' ∧ p.2 ∈ W' j' then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ p ∈ U0 ×ˢ W0, (Tc.filter (fun j' => p.1 ∈ U' j' ∧ p.2 ∈ W' j')).card := by
            refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    exact_mod_cast hnat
  have hTc_card : (Tc.card : ℝ) = (s : ℝ) - (T.card : ℝ) := by
    have h1 : Tc.card = s - T.card := by
      rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h2 : T.card ≤ s := by simpa using Finset.card_le_univ T
    rw [h1, Nat.cast_sub h2]
  have hp_ge : ∀ p ∈ U0 ×ˢ W0,
      (14 / 1000 : ℝ) * (s : ℝ) ≤ ((Tc.filter (fun j' => p.1 ∈ U' j' ∧ p.2 ∈ W' j')).card : ℝ) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
    have hu_Vc : p.1 ∈ Vc ca := (Finset.mem_filter.mp hu).1
    have hv_Vc : p.2 ∈ Vc cb := (Finset.mem_filter.mp hv).1
    have hu_noV0 : p.1 ∉ V0 := fun h => Finset.disjoint_left.mp (hV0_disj ca) h hu_Vc
    have hv_noV0 : p.2 ∉ V0 := fun h => Finset.disjoint_left.mp (hV0_disj cb) h hv_Vc
    have hsub : Tc ⊆ Tc.filter (fun j' => p.1 ∈ U' j' ∧ p.2 ∈ W' j') ∪
        (Finset.univ.filter (fun j' : Fin (rE / 2) =>
          0 < dOut (C'.E (prefixFin j') ∪ C'.Q (prefixFin j')) p.1 ∨
          0 < dIn (C'.E (prefixFin j') ∪ C'.Q (prefixFin j')) p.1) ∪
         Finset.univ.filter (fun j' : Fin (rE / 2) =>
          0 < dOut (C'.E (prefixFin j') ∪ C'.Q (prefixFin j')) p.2 ∨
          0 < dIn (C'.E (prefixFin j') ∪ C'.Q (prefixFin j')) p.2)) := by
      intro j' hj'
      by_cases hgood : p.1 ∈ U' j' ∧ p.2 ∈ W' j'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj', hgood⟩)
      · refine Finset.mem_union_right _ ?_
        by_cases h1 : p.1 ∈ U' j'
        · have h2 : p.2 ∉ W' j' := fun h => hgood ⟨h1, h⟩
          simp only [W', eqIsoSet, Finset.mem_filter, hv_Vc, true_and, not_and_or] at h2
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          omega
        · simp only [U', eqIsoSet, Finset.mem_filter, hu_Vc, true_and, not_and_or] at h1
          refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          omega
    have hcard : Tc.card ≤ (Tc.filter (fun j' => p.1 ∈ U' j' ∧ p.2 ∈ W' j')).card +
        badPrefixCount C'.E C'.Q Finset.univ p.1 + badPrefixCount C'.E C'.Q Finset.univ p.2 := by
      have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le
        (Finset.univ.filter (fun j' : Fin (rE / 2) =>
          0 < dOut (C'.E (prefixFin j') ∪ C'.Q (prefixFin j')) p.1 ∨
          0 < dIn (C'.E (prefixFin j') ∪ C'.Q (prefixFin j')) p.1))
        (Finset.univ.filter (fun j' : Fin (rE / 2) =>
          0 < dOut (C'.E (prefixFin j') ∪ C'.Q (prefixFin j')) p.2 ∨
          0 < dIn (C'.E (prefixFin j') ∪ C'.Q (prefixFin j')) p.2))
      have hbp1 : (Finset.univ.filter (fun j' : Fin (rE / 2) =>
          0 < dOut (C'.E (prefixFin j') ∪ C'.Q (prefixFin j')) p.1 ∨
          0 < dIn (C'.E (prefixFin j') ∪ C'.Q (prefixFin j')) p.1)).card =
          badPrefixCount C'.E C'.Q Finset.univ p.1 := rfl
      have hbp2 : (Finset.univ.filter (fun j' : Fin (rE / 2) =>
          0 < dOut (C'.E (prefixFin j') ∪ C'.Q (prefixFin j')) p.2 ∨
          0 < dIn (C'.E (prefixFin j') ∪ C'.Q (prefixFin j')) p.2)).card =
          badPrefixCount C'.E C'.Q Finset.univ p.2 := rfl
      omega
    have hcardR : (Tc.card : ℝ) ≤ ((Tc.filter (fun j' => p.1 ∈ U' j' ∧ p.2 ∈ W' j')).card : ℝ) +
        (badPrefixCount C'.E C'.Q Finset.univ p.1 : ℝ) +
        (badPrefixCount C'.E C'.Q Finset.univ p.2 : ℝ) := by exact_mod_cast hcard
    have hb1 := badPrefixCount_univ_le_real C' hu_noV0
    have hb2 := badPrefixCount_univ_le_real C' hv_noV0
    have hsR : (10000 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
    linarith
  have hsum_lo : (348 / 100000 : ℝ) * d ^ 2 * (s : ℝ) * (m : ℝ) ^ 2 ≤
      ∑ j' ∈ Tc, ((U0 ∩ U' j').card : ℝ) * ((W0 ∩ W' j').card : ℝ) := by
    rw [hpair_sum_eq]
    have h1 : ∑ _p ∈ U0 ×ˢ W0, (14 / 1000 : ℝ) * (s : ℝ) ≤
        ∑ p ∈ U0 ×ˢ W0, ((Tc.filter (fun j' => p.1 ∈ U' j' ∧ p.2 ∈ W' j')).card : ℝ) :=
      Finset.sum_le_sum hp_ge
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul] at h1
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hprod : ((499 / 1000 : ℝ) * d * (m : ℝ)) * ((499 / 1000 : ℝ) * d * (m : ℝ)) ≤
        (U0.card : ℝ) * (W0.card : ℝ) :=
      mul_le_mul hU0_ge hW0_ge (by positivity) (by positivity)
    nlinarith
  -- Split `Tc` into `Good` and `Tc \ Good`.
  let Good : Finset (Fin s) := Tc.filter (fun j' =>
    (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((U0 ∩ U' j').card : ℝ) ∧
    (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((W0 ∩ W' j').card : ℝ))
  have hU_le_m : ∀ j', ((U0 ∩ U' j').card : ℝ) ≤ (m : ℝ) := fun j' => by
    have h1 : (U0 ∩ U' j').card ≤ (Vc ca).card :=
      Finset.card_le_card (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
    rw [hVc_card ca] at h1; exact_mod_cast h1
  have hW_le_m : ∀ j', ((W0 ∩ W' j').card : ℝ) ≤ (m : ℝ) := fun j' => by
    have h1 : (W0 ∩ W' j').card ≤ (Vc cb).card :=
      Finset.card_le_card (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
    rw [hVc_card cb] at h1; exact_mod_cast h1
  have hsum_hi : ∑ j' ∈ Tc, ((U0 ∩ U' j').card : ℝ) * ((W0 ∩ W' j').card : ℝ) ≤
      (Good.card : ℝ) * (m : ℝ) ^ 2 + (s : ℝ) * ((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Tc (fun j' =>
      (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((U0 ∩ U' j').card : ℝ) ∧
      (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((W0 ∩ W' j').card : ℝ))]
    have h1 : ∑ j' ∈ Good, ((U0 ∩ U' j').card : ℝ) * ((W0 ∩ W' j').card : ℝ) ≤
        (Good.card : ℝ) * (m : ℝ) ^ 2 := by
      calc ∑ j' ∈ Good, ((U0 ∩ U' j').card : ℝ) * ((W0 ∩ W' j').card : ℝ)
          ≤ ∑ _j' ∈ Good, (m : ℝ) ^ 2 := Finset.sum_le_sum (fun j' _ => by
              have hu := hU_le_m j'; have hw := hW_le_m j'
              have : (0 : ℝ) ≤ ((U0 ∩ U' j').card : ℝ) := Nat.cast_nonneg _
              have : (0 : ℝ) ≤ ((W0 ∩ W' j').card : ℝ) := Nat.cast_nonneg _
              nlinarith)
        _ = (Good.card : ℝ) * (m : ℝ) ^ 2 := by simp
    let Bad : Finset (Fin (rE / 2)) := Tc.filter (fun j' =>
      ¬((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((U0 ∩ U' j').card : ℝ) ∧
        (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((W0 ∩ W' j').card : ℝ)))
    have h2 : ∑ j' ∈ Bad, ((U0 ∩ U' j').card : ℝ) * ((W0 ∩ W' j').card : ℝ) ≤
        (s : ℝ) * ((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ^ 2) := by
      have hterm : ∀ j' ∈ Bad,
          ((U0 ∩ U' j').card : ℝ) * ((W0 ∩ W' j').card : ℝ) ≤
          (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ^ 2 := by
        intro j' hj'
        have hnot := (Finset.mem_filter.mp hj').2
        rw [not_and_or] at hnot
        have hu := hU_le_m j'; have hw := hW_le_m j'
        have hu0 : (0 : ℝ) ≤ ((U0 ∩ U' j').card : ℝ) := Nat.cast_nonneg _
        have hw0 : (0 : ℝ) ≤ ((W0 ∩ W' j').card : ℝ) := Nat.cast_nonneg _
        rcases hnot with h | h
        · have h1 : ((U0 ∩ U' j').card : ℝ) * ((W0 ∩ W' j').card : ℝ) ≤
              ((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ)) * (m : ℝ) :=
            mul_le_mul (le_of_not_ge h) hw hw0 (by positivity)
          linarith only [h1]
        · have h1 : ((U0 ∩ U' j').card : ℝ) * ((W0 ∩ W' j').card : ℝ) ≤
              (m : ℝ) * ((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ)) :=
            mul_le_mul hu (le_of_not_ge h) hw0 (by positivity)
          linarith only [h1]
      have hle_sum : ∑ j' ∈ Bad, ((U0 ∩ U' j').card : ℝ) * ((W0 ∩ W' j').card : ℝ) ≤
          (Bad.card : ℝ) * ((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ^ 2) := by
        calc _ ≤ ∑ _j' ∈ Bad, (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ^ 2 := Finset.sum_le_sum hterm
          _ = (Bad.card : ℝ) * ((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ^ 2) := by simp
      have hBad_le : (Bad.card : ℝ) ≤ (s : ℝ) := by
        exact_mod_cast (show Bad.card ≤ rE / 2 by simpa using Finset.card_le_univ Bad)
      exact le_trans hle_sum (mul_le_mul_of_nonneg_right hBad_le (by positivity))
    change ∑ j' ∈ Good, ((U0 ∩ U' j').card : ℝ) * ((W0 ∩ W' j').card : ℝ) +
      ∑ j' ∈ Bad, ((U0 ∩ U' j').card : ℝ) * ((W0 ∩ W' j').card : ℝ) ≤ _
    linarith only [h1, h2]
  have hGood_ge : (29 / 10000 : ℝ) * d ^ 2 * (s : ℝ) ≤ (Good.card : ℝ) := by
    have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    have hmul : ((29 / 10000 : ℝ) * d ^ 2 * (s : ℝ)) * (m : ℝ) ^ 2 ≤
        (Good.card : ℝ) * (m : ℝ) ^ 2 := by
      have hd2s_nn : (0 : ℝ) ≤ d ^ 2 * (s : ℝ) * (m : ℝ) ^ 2 := by positivity
      linarith only [hsum_lo, hsum_hi, hd2s_nn]
    exact le_of_mul_le_mul_right hmul hm2_pos
  have hGood_sub : Good ⊆ rawNeighbors base st idx T := by
    intro j' hj'
    rcases Finset.mem_filter.mp hj' with ⟨hj'Tc, hU', hW'⟩
    have hj'not : j' ∉ T := (Finset.mem_sdiff.mp hj'Tc).2
    have hj'ne : j0 ≠ j' := fun heq => hj'not (heq ▸ hj0)
    have hcan := good_implies_canMove hd0 hb0_pos C' PB hV hmove_bd hH_bd idx j0 j' hj'ne hU' hW'
    exact mem_rawNeighbors.mpr ⟨hj'not, j0, hj0, hcan⟩
  have hcard_diff : Good.card ≤ (rawNeighbors base st idx T \ satLayers d b0 st).card +
      (satLayers d b0 st).card := by
    have hsub : Good ⊆ (rawNeighbors base st idx T \ satLayers d b0 st) ∪ satLayers d b0 st :=
      fun j' hj' => by
        by_cases hs : j' ∈ satLayers d b0 st
        · exact Finset.mem_union_right _ hs
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hGood_sub hj', hs⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcard_diffR : (Good.card : ℝ) ≤
      ((rawNeighbors base st idx T \ satLayers d b0 st).card : ℝ) +
      ((satLayers d b0 st).card : ℝ) := by exact_mod_cast hcard_diff
  have hd7_le : d ^ 7 ≤ d ^ 2 := by
    have h5 : d ^ 5 ≤ 1 := pow_le_one₀ (le_of_lt hd0) (le_of_lt hd1)
    have hd2_nn : (0 : ℝ) ≤ d ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left h5 hd2_nn
    linarith only [this]
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hd7s : d ^ 7 * (s : ℝ) ≤ d ^ 2 * (s : ℝ) := mul_le_mul_of_nonneg_right hd7_le hs_nn
  have hscale : (29 / 10000 : ℝ) * d ^ 7 * (s : ℝ) ≤ (29 / 10000 : ℝ) * d ^ 2 * (s : ℝ) := by
    have := mul_le_mul_of_nonneg_left hd7s (by positivity : (0 : ℝ) ≤ 29 / 10000)
    linarith only [this]
  have hsat_bd' : ((satLayers d b0 st).card : ℝ) ≤ (1 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ) := hsat_bd
  linarith only [hGood_ge, hcard_diffR, hsat_bd', hscale]

private lemma avg_badPrefix_out {L m n rE ℓ0 : ℕ} {hL : 0 < L} {d γ ν : ℝ}
    (hd0 : 0 < d) (hm_pos : 0 < m)
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (Tc : Finset (Fin (rE / 2))) (c : Fin L) (S : Finset V) (Y : Finset (Fin (rE / 2)))
    (hSVc : S ⊆ Vc c) (hSge : (499 / 1000 : ℝ) * d * (m : ℝ) ≤ (S.card : ℝ))
    (hYeq : Y = Tc.filter (fun j' => (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤
      ((S ∩ eqIsoSet Vc C'.E C'.Q (prefixFin j') c).card : ℝ))) :
    ((Tc.card : ℝ) - (Y.card : ℝ) - (11 / 10000 : ℝ) * d * ((rE / 2 : ℕ) : ℝ)) * (S.card : ℝ) ≤
      ∑ w ∈ S, (badPrefixCount C'.E C'.Q Tc w : ℝ) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hSge
  have hswap : ∑ w ∈ S, ((Tc.card : ℝ) - (badPrefixCount C'.E C'.Q Tc w : ℝ)) =
      ∑ j' ∈ Tc, ((S ∩ eqIsoSet Vc C'.E C'.Q (prefixFin j') c).card : ℝ) := by
    have hnat : ∀ w ∈ S, Tc.card - badPrefixCount C'.E C'.Q Tc w =
        (Tc.filter (fun j' => w ∈ eqIsoSet Vc C'.E C'.Q (prefixFin j') c)).card := by
      intro w hw
      have hwV : w ∈ Vc c := hSVc hw
      have hcomp : Tc.filter (fun j' => w ∈ eqIsoSet Vc C'.E C'.Q (prefixFin j') c) =
          Tc \ Tc.filter (fun j' =>
            0 < dOut (C'.E (prefixFin j') ∪ C'.Q (prefixFin j')) w ∨
            0 < dIn (C'.E (prefixFin j') ∪ C'.Q (prefixFin j')) w) := by
        ext j'
        simp only [Finset.mem_filter, Finset.mem_sdiff, eqIsoSet, hwV, true_and]
        constructor
        · rintro ⟨hj, ho, hi⟩; exact ⟨hj, fun h => by rcases h.2 with h1 | h2 <;> omega⟩
        · rintro ⟨hj, hnot⟩
          refine ⟨hj, ?_, ?_⟩
          · by_contra ho; exact hnot ⟨hj, Or.inl (Nat.pos_of_ne_zero ho)⟩
          · by_contra hi; exact hnot ⟨hj, Or.inr (Nat.pos_of_ne_zero hi)⟩
      rw [hcomp, Finset.card_sdiff (Finset.filter_subset _ _)]
      rfl
    have h1 : ∑ w ∈ S, ((Tc.card : ℝ) - (badPrefixCount C'.E C'.Q Tc w : ℝ)) =
        ∑ w ∈ S, ((Tc.filter (fun j' => w ∈ eqIsoSet Vc C'.E C'.Q (prefixFin j') c)).card : ℝ) := by
      refine Finset.sum_congr rfl (fun w hw => ?_)
      have hle : badPrefixCount C'.E C'.Q Tc w ≤ Tc.card := Finset.card_filter_le _ _
      rw [← Nat.cast_sub hle, hnat w hw]
    rw [h1]
    have h2 : ∑ w ∈ S, (Tc.filter (fun j' => w ∈ eqIsoSet Vc C'.E C'.Q (prefixFin j') c)).card =
        ∑ j' ∈ Tc, (S ∩ eqIsoSet Vc C'.E C'.Q (prefixFin j') c).card := by
      calc ∑ w ∈ S, (Tc.filter (fun j' => w ∈ eqIsoSet Vc C'.E C'.Q (prefixFin j') c)).card
          = ∑ w ∈ S, ∑ j' ∈ Tc, if w ∈ eqIsoSet Vc C'.E C'.Q (prefixFin j') c then 1 else 0 := by
            refine Finset.sum_congr rfl (fun w _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        _ = ∑ j' ∈ Tc, ∑ w ∈ S, if w ∈ eqIsoSet Vc C'.E C'.Q (prefixFin j') c then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ j' ∈ Tc, (S ∩ eqIsoSet Vc C'.E C'.Q (prefixFin j') c).card := by
            refine Finset.sum_congr rfl (fun j' _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.filter_mem_eq_inter]
    exact_mod_cast h2
  have hsum_ub : ∑ j' ∈ Tc, ((S ∩ eqIsoSet Vc C'.E C'.Q (prefixFin j') c).card : ℝ) ≤
      (Y.card : ℝ) * (S.card : ℝ) + ((rE / 2 : ℕ) : ℝ) * ((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Tc (fun j' =>
      (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤
        ((S ∩ eqIsoSet Vc C'.E C'.Q (prefixFin j') c).card : ℝ))]
    rw [← hYeq]
    have h1 : ∑ j' ∈ Y, ((S ∩ eqIsoSet Vc C'.E C'.Q (prefixFin j') c).card : ℝ) ≤
        (Y.card : ℝ) * (S.card : ℝ) := by
      calc _ ≤ ∑ _j' ∈ Y, (S.card : ℝ) := Finset.sum_le_sum (fun j' _ => by
              exact_mod_cast Finset.card_le_card Finset.inter_subset_left)
        _ = (Y.card : ℝ) * (S.card : ℝ) := by simp
    let Yc : Finset (Fin (rE / 2)) := Tc.filter (fun j' => ¬(5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤
          ((S ∩ eqIsoSet Vc C'.E C'.Q (prefixFin j') c).card : ℝ))
    have h2 : ∑ j' ∈ Yc, ((S ∩ eqIsoSet Vc C'.E C'.Q (prefixFin j') c).card : ℝ) ≤
        ((rE / 2 : ℕ) : ℝ) * ((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ)) := by
      have hle_sum : ∑ j' ∈ Yc, ((S ∩ eqIsoSet Vc C'.E C'.Q (prefixFin j') c).card : ℝ) ≤
          (Yc.card : ℝ) * ((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ)) := by
        calc _ ≤ ∑ _j' ∈ Yc, (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) :=
              Finset.sum_le_sum (fun j' hj' => le_of_not_ge (Finset.mem_filter.mp hj').2)
          _ = (Yc.card : ℝ) * ((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ)) := by simp
      have hYc_le : (Yc.card : ℝ) ≤ ((rE / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show Yc.card ≤ rE / 2 by simpa using Finset.card_le_univ Yc)
      exact le_trans hle_sum (mul_le_mul_of_nonneg_right hYc_le (by positivity))
    change ∑ j' ∈ Y, ((S ∩ eqIsoSet Vc C'.E C'.Q (prefixFin j') c).card : ℝ) +
      ∑ j' ∈ Yc, ((S ∩ eqIsoSet Vc C'.E C'.Q (prefixFin j') c).card : ℝ) ≤ _
    linarith only [h1, h2]
  have hrem : ((rE / 2 : ℕ) : ℝ) * ((5 / 10000 : ℝ) * d ^ 2 * (m : ℝ)) ≤
      ((11 / 10000 : ℝ) * d * ((rE / 2 : ℕ) : ℝ)) * (S.card : ℝ) := by
    have hs_nn : (0 : ℝ) ≤ ((rE / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul : ((11 / 10000 : ℝ) * d * ((rE / 2 : ℕ) : ℝ)) * ((499 / 1000 : ℝ) * d * (m : ℝ)) ≤
        ((11 / 10000 : ℝ) * d * ((rE / 2 : ℕ) : ℝ)) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hSge (by positivity)
    have hdm_nn : (0 : ℝ) ≤ d ^ 2 * (m : ℝ) * ((rE / 2 : ℕ) : ℝ) := by positivity
    linarith only [hmul, hdm_nn]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hswap
  linarith only [hswap, hsum_ub, hrem]

private lemma markov_star_lower {L m n rE ℓ0 : ℕ} {hL : 0 < L} {d γ ν : ℝ}
    (hd0 : 0 < d) (hm_pos : 0 < m) (hs_ge : 10000 ≤ rE / 2)
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (T : Finset (Fin (rE / 2))) (j0 : Fin (rE / 2)) (c : Fin L) (S : Finset V)
    (hT_hi : (T.card : ℝ) ≤ (66 / 100 : ℝ) * ((rE / 2 : ℕ) : ℝ))
    (hSsub : S ⊆ eqIsoSet Vc C'.E C'.Q (prefixFin j0) c)
    (hSge : (499 / 1000 : ℝ) * d * (m : ℝ) ≤ (S.card : ℝ))
    (havg : 2 * (∑ w ∈ S, (badPrefixCount C'.E C'.Q T w : ℝ)) ≤
      ((T.card : ℝ) - (346 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ)) * (S.card : ℝ)) :
    (5 / 10000 : ℝ) * d * (m : ℝ) ≤
      (((eqIsoSet Vc C'.E C'.Q (prefixFin j0) c).filter (fun w =>
        2 * (badPrefixCount C'.E C'.Q T w : ℝ) ≤
          (T.card : ℝ) - (332 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ))).card : ℝ) := by
  let s := rE / 2
  let Sgood := S.filter (fun w =>
    2 * (badPrefixCount C'.E C'.Q T w : ℝ) ≤ (T.card : ℝ) - (332 / 1000 : ℝ) * (s : ℝ))
  have hbad_sum : ((S \ Sgood).card : ℝ) * ((T.card : ℝ) - (332 / 1000 : ℝ) * (s : ℝ)) ≤
      2 * (∑ w ∈ S, (badPrefixCount C'.E C'.Q T w : ℝ)) := by
    have h1 : ((S \ Sgood).card : ℝ) * ((T.card : ℝ) - (332 / 1000 : ℝ) * (s : ℝ)) ≤
        ∑ w ∈ S \ Sgood, 2 * (badPrefixCount C'.E C'.Q T w : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun w hw => ?_)
      have hnot : w ∉ Sgood := (Finset.mem_sdiff.mp hw).2
      have hwS : w ∈ S := (Finset.mem_sdiff.mp hw).1
      simp only [Sgood, Finset.mem_filter, hwS, true_and, not_le] at hnot
      exact le_of_lt hnot
    have h2 : ∑ w ∈ S \ Sgood, 2 * (badPrefixCount C'.E C'.Q T w : ℝ) ≤
        ∑ w ∈ S, 2 * (badPrefixCount C'.E C'.Q T w : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)
    rw [Finset.mul_sum]
    exact le_trans h1 h2
  have hcard_sdiff : ((S \ Sgood).card : ℝ) = (S.card : ℝ) - (Sgood.card : ℝ) := by
    have hsub : Sgood ⊆ S := Finset.filter_subset _ _
    rw [Finset.card_sdiff hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  rw [hcard_sdiff] at hbad_sum
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have : (10000 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
    linarith only [this]
  have hSgood_ge : (5 / 10000 : ℝ) * d * (m : ℝ) ≤ (Sgood.card : ℝ) := by
    have hpos : (0 : ℝ) ≤ (Sgood.card : ℝ) := Nat.cast_nonneg _
    have hchain : ((S.card : ℝ) - (Sgood.card : ℝ)) * ((T.card : ℝ) - (332 / 1000 : ℝ) * (s : ℝ)) ≤
        ((T.card : ℝ) - (346 / 1000 : ℝ) * (s : ℝ)) * (S.card : ℝ) := le_trans hbad_sum havg
    have hrearr : (14 / 1000 : ℝ) * (s : ℝ) * (S.card : ℝ) ≤
        (Sgood.card : ℝ) * ((T.card : ℝ) - (332 / 1000 : ℝ) * (s : ℝ)) := by linarith only [hchain]
    have hhi : (Sgood.card : ℝ) * ((T.card : ℝ) - (332 / 1000 : ℝ) * (s : ℝ)) ≤
        (Sgood.card : ℝ) * ((328 / 1000 : ℝ) * (s : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hT_hi]) hpos
    have hlo : (14 / 1000 : ℝ) * (s : ℝ) * ((499 / 1000 : ℝ) * d * (m : ℝ)) ≤
        (14 / 1000 : ℝ) * (s : ℝ) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hSge (by positivity)
    have hmul_s : ((5 / 10000 : ℝ) * d * (m : ℝ)) * ((328 / 1000 : ℝ) * (s : ℝ)) ≤
        (Sgood.card : ℝ) * ((328 / 1000 : ℝ) * (s : ℝ)) := by
      have hdm_nn : (0 : ℝ) ≤ d * (m : ℝ) * (s : ℝ) := by positivity
      linarith only [hlo, hrearr, hhi, hdm_nn]
    exact le_of_mul_le_mul_right hmul_s (by positivity)
  have hsub_star : Sgood ⊆ (eqIsoSet Vc C'.E C'.Q (prefixFin j0) c).filter (fun w =>
      2 * (badPrefixCount C'.E C'.Q T w : ℝ) ≤ (T.card : ℝ) - (332 / 1000 : ℝ) * (s : ℝ)) :=
    Finset.filter_subset_filter _ hSsub
  exact le_trans hSgood_ge (by exact_mod_cast Finset.card_le_card hsub_star)

/-- Helper for Regime 2b: from `|Good| < 10⁻³ d² s`, either `Ustar` or `Wstar` has size
`≥ 5 · 10⁻⁴ d m`. -/
lemma regime2b_large_star {L m n rE ℓ0 b0 : ℕ} {hL : 0 < L} {d η ν γ : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hm_pos : 0 < m) (hs_ge : 10000 ≤ rE / 2)
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (hV0_disj : ∀ c : Fin L, Disjoint V0 (Vc c))
    (C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (PB : PrefixCleanBuCert hL m d η ν γ n D V0 Vc R ℓ0 U rE C' C' b0)
    (idx : ChordStepIdx U.len) {T : Finset (Fin (rE / 2))} {j0 : Fin (rE / 2)}
    (hT_hi : (T.card : ℝ) ≤ (66 / 100 : ℝ) * ((rE / 2 : ℕ) : ℝ))
    (hGood_lt : (((Finset.univ \ T).filter (fun j' =>
      (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤
        ((eqBuIsoSet Vc C'.E C'.Q b0 C'.P (prefixFin j0)
            (cycPred hL (U.seq idx.1 ⟨idx.2.1, Nat.lt_succ_of_lt idx.2.2⟩)) ∩
          eqIsoSet Vc C'.E C'.Q (prefixFin j')
            (cycPred hL (U.seq idx.1 ⟨idx.2.1, Nat.lt_succ_of_lt idx.2.2⟩))).card : ℝ) ∧
      (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤
        ((eqBuIsoSet Vc C'.E C'.Q b0 C'.P (prefixFin j0)
            (U.seq idx.1 ⟨idx.2.1 + 1, Nat.succ_lt_succ idx.2.2⟩) ∩
          eqIsoSet Vc C'.E C'.Q (prefixFin j')
            (U.seq idx.1 ⟨idx.2.1 + 1, Nat.succ_lt_succ idx.2.2⟩)).card : ℝ))).card : ℝ) <
      (1 / 1000 : ℝ) * d ^ 2 * ((rE / 2 : ℕ) : ℝ)) :
    (5 / 10000 : ℝ) * d * (m : ℝ) ≤
      (((eqIsoSet Vc C'.E C'.Q (prefixFin j0)
          (cycPred hL (U.seq idx.1 ⟨idx.2.1, Nat.lt_succ_of_lt idx.2.2⟩))).filter (fun u =>
        2 * (badPrefixCount C'.E C'.Q T u : ℝ) ≤
          (T.card : ℝ) - (332 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ))).card : ℝ) ∨
    (5 / 10000 : ℝ) * d * (m : ℝ) ≤
      (((eqIsoSet Vc C'.E C'.Q (prefixFin j0)
          (U.seq idx.1 ⟨idx.2.1 + 1, Nat.succ_lt_succ idx.2.2⟩)).filter (fun w =>
        2 * (badPrefixCount C'.E C'.Q T w : ℝ) ≤
          (T.card : ℝ) - (332 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ))).card : ℝ) := by
  let s := rE / 2
  let ca := cycPred hL (U.seq idx.1 ⟨idx.2.1, Nat.lt_succ_of_lt idx.2.2⟩)
  let cb := U.seq idx.1 ⟨idx.2.1 + 1, Nat.succ_lt_succ idx.2.2⟩
  let U0 := eqBuIsoSet Vc C'.E C'.Q b0 C'.P (prefixFin j0) ca
  let W0 := eqBuIsoSet Vc C'.E C'.Q b0 C'.P (prefixFin j0) cb
  let Tc : Finset (Fin (rE / 2)) := Finset.univ \ T
  let U' : Fin (rE / 2) → Finset V := fun j' => eqIsoSet Vc C'.E C'.Q (prefixFin j') ca
  let W' : Fin (rE / 2) → Finset V := fun j' => eqIsoSet Vc C'.E C'.Q (prefixFin j') cb
  have hU0_ge : (499 / 1000 : ℝ) * d * (m : ℝ) ≤ (U0.card : ℝ) :=
    eqBuIsoSet_card_ge hd0 hd1 hm_pos hVc_card C' PB j0 ca
  have hW0_ge : (499 / 1000 : ℝ) * d * (m : ℝ) ≤ (W0.card : ℝ) :=
    eqBuIsoSet_card_ge hd0 hd1 hm_pos hVc_card C' PB j0 cb
  have hU0_pos : (0 : ℝ) < (U0.card : ℝ) := lt_of_lt_of_le (by positivity) hU0_ge
  have hW0_pos : (0 : ℝ) < (W0.card : ℝ) := lt_of_lt_of_le (by positivity) hW0_ge
  let Y1 : Finset (Fin s) := Tc.filter (fun j' => (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((U0 ∩ U' j').card : ℝ))
  let Y2 : Finset (Fin s) := Tc.filter (fun j' => (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((W0 ∩ W' j').card : ℝ))
  have hY12_sum : (Y1.card : ℝ) + (Y2.card : ℝ) <
      (Tc.card : ℝ) + (1 / 1000 : ℝ) * d ^ 2 * (s : ℝ) := by
    have hcard : Y1.card + Y2.card = (Y1 ∪ Y2).card + (Y1 ∩ Y2).card :=
      (Finset.card_union_add_card_inter Y1 Y2).symm
    have hsub : Y1 ∪ Y2 ⊆ Tc := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hinter : Y1 ∩ Y2 = Tc.filter (fun j' =>
        (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((U0 ∩ U' j').card : ℝ) ∧
        (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((W0 ∩ W' j').card : ℝ)) := by
      ext j'; simp only [Y1, Y2, Finset.mem_inter, Finset.mem_filter]; tauto
    have hle1 : (Y1 ∪ Y2).card ≤ Tc.card := Finset.card_le_card hsub
    have hcardR : (Y1.card : ℝ) + (Y2.card : ℝ) = ((Y1 ∪ Y2).card : ℝ) + ((Y1 ∩ Y2).card : ℝ) := by
      exact_mod_cast hcard
    have hle1R : ((Y1 ∪ Y2).card : ℝ) ≤ (Tc.card : ℝ) := by exact_mod_cast hle1
    rw [hinter] at hcardR
    linarith
  have havgU := avg_badPrefix_out hd0 hm_pos C' Tc ca U0 Y1 (Finset.filter_subset _ _) hU0_ge rfl
  have havgW := avg_badPrefix_out hd0 hm_pos C' Tc cb W0 Y2 (Finset.filter_subset _ _) hW0_ge rfl
  -- Convert `badPrefixCount Tc` lower bound to `badPrefixCount T` upper bound.
  have hbad_split : ∀ (w : V), w ∉ V0 →
      (badPrefixCount C'.E C'.Q T w : ℝ) + (badPrefixCount C'.E C'.Q Tc w : ℝ) ≤
        (325 / 1000 : ℝ) * (s : ℝ) + 4 := by
    intro w hw
    have hpart : badPrefixCount C'.E C'.Q T w + badPrefixCount C'.E C'.Q Tc w =
        badPrefixCount C'.E C'.Q Finset.univ w := by
      unfold badPrefixCount
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext j
        simp only [Tc, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      · exact Finset.disjoint_left.mpr (fun j h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1)
    have hpartR : (badPrefixCount C'.E C'.Q T w : ℝ) + (badPrefixCount C'.E C'.Q Tc w : ℝ) =
        (badPrefixCount C'.E C'.Q Finset.univ w : ℝ) := by exact_mod_cast hpart
    rw [hpartR]
    exact badPrefixCount_univ_le_real C' hw
  have hsum_in_U : ∑ u ∈ U0, (badPrefixCount C'.E C'.Q T u : ℝ) ≤
      ((325 / 1000 : ℝ) * (s : ℝ) + 4 -
        ((Tc.card : ℝ) - (Y1.card : ℝ) - (11 / 10000 : ℝ) * d * (s : ℝ))) * (U0.card : ℝ) := by
    have h1 : ∑ u ∈ U0, ((badPrefixCount C'.E C'.Q T u : ℝ) + (badPrefixCount C'.E C'.Q Tc u : ℝ)) ≤
        ∑ _u ∈ U0, ((325 / 1000 : ℝ) * (s : ℝ) + 4) :=
      Finset.sum_le_sum (fun u hu => hbad_split u (fun hv0 =>
        Finset.disjoint_left.mp (hV0_disj ca) hv0 (Finset.mem_filter.mp hu).1))
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hsum_in_W : ∑ w ∈ W0, (badPrefixCount C'.E C'.Q T w : ℝ) ≤
      ((325 / 1000 : ℝ) * (s : ℝ) + 4 -
        ((Tc.card : ℝ) - (Y2.card : ℝ) - (11 / 10000 : ℝ) * d * (s : ℝ))) * (W0.card : ℝ) := by
    have h1 : ∑ w ∈ W0, ((badPrefixCount C'.E C'.Q T w : ℝ) + (badPrefixCount C'.E C'.Q Tc w : ℝ)) ≤
        ∑ _w ∈ W0, ((325 / 1000 : ℝ) * (s : ℝ) + 4) :=
      Finset.sum_le_sum (fun w hw => hbad_split w (fun hv0 =>
        Finset.disjoint_left.mp (hV0_disj cb) hv0 (Finset.mem_filter.mp hw).1))
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hTc_card : (Tc.card : ℝ) = (s : ℝ) - (T.card : ℝ) := by
    have h1 : Tc.card = s - T.card := by
      rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h2 : T.card ≤ s := by simpa using Finset.card_le_univ T
    rw [h1, Nat.cast_sub h2]
  have hsum_avgs_real : ∀ (y1 y2 tc tcard sr dr : ℝ),
      y1 + y2 < tc + (1 / 1000 : ℝ) * dr ^ 2 * sr →
      tc = sr - tcard → 10000 ≤ sr → 0 < dr → dr < 1 →
      ((325 / 1000 : ℝ) * sr + 4 - (tc - y1 - (11 / 10000 : ℝ) * dr * sr)) +
      ((325 / 1000 : ℝ) * sr + 4 - (tc - y2 - (11 / 10000 : ℝ) * dr * sr)) ≤
      tcard - (346 / 1000 : ℝ) * sr := by
    intro y1 y2 tc tcard sr dr h1 h2 h3 h4 h5
    have hsr : (0 : ℝ) ≤ sr := by linarith only [h3]
    have hd2 : dr ^ 2 ≤ 1 := pow_le_one₀ (le_of_lt h4) (le_of_lt h5)
    have ha : (1 / 1000 : ℝ) * dr ^ 2 * sr ≤ (1 / 1000 : ℝ) * sr := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 (by positivity : (0 : ℝ) ≤ 1 / 1000)) hsr
      linarith only [this]
    have hb : (11 / 10000 : ℝ) * dr * sr ≤ (11 / 10000 : ℝ) * sr := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_lt h5) (by positivity : (0 : ℝ) ≤ 11 / 10000)) hsr
      linarith only [this]
    linarith only [h1, h2, h3, ha, hb]
  have hsum_avgs :
      ((325 / 1000 : ℝ) * (s : ℝ) + 4 - ((Tc.card : ℝ) - (Y1.card : ℝ) - (11 / 10000 : ℝ) * d * (s : ℝ))) +
      ((325 / 1000 : ℝ) * (s : ℝ) + 4 - ((Tc.card : ℝ) - (Y2.card : ℝ) - (11 / 10000 : ℝ) * d * (s : ℝ))) ≤
      (T.card : ℝ) - (346 / 1000 : ℝ) * (s : ℝ) :=
    hsum_avgs_real (Y1.card : ℝ) (Y2.card : ℝ) (Tc.card : ℝ) (T.card : ℝ) (s : ℝ) d
      hY12_sum hTc_card (by exact_mod_cast hs_ge) hd0 hd1
  have hU0_sub : U0 ⊆ eqIsoSet Vc C'.E C'.Q (prefixFin j0) ca := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huV, ho, hi⟩
    have h1 := dOut_mono (Finset.subset_union_left :
      C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0) ⊆
      C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0) ∪ layerBuPrefix b0 C'.P (prefixFin j0)) u
    have h2 := dIn_mono (Finset.subset_union_left :
      C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0) ⊆
      C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0) ∪ layerBuPrefix b0 C'.P (prefixFin j0)) u
    exact Finset.mem_filter.mpr ⟨huV, by omega, by omega⟩
  have hW0_sub : W0 ⊆ eqIsoSet Vc C'.E C'.Q (prefixFin j0) cb := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwV, ho, hi⟩
    have h1 := dOut_mono (Finset.subset_union_left :
      C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0) ⊆
      C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0) ∪ layerBuPrefix b0 C'.P (prefixFin j0)) w
    have h2 := dIn_mono (Finset.subset_union_left :
      C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0) ⊆
      C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0) ∪ layerBuPrefix b0 C'.P (prefixFin j0)) w
    exact Finset.mem_filter.mpr ⟨hwV, by omega, by omega⟩
  by_cases hUcase :
      2 * ((325 / 1000 : ℝ) * (s : ℝ) + 4 -
        ((Tc.card : ℝ) - (Y1.card : ℝ) - (11 / 10000 : ℝ) * d * (s : ℝ))) ≤
      (T.card : ℝ) - (346 / 1000 : ℝ) * (s : ℝ)
  · left
    refine markov_star_lower hd0 hm_pos hs_ge C' T j0 ca U0 hT_hi hU0_sub hU0_ge ?_
    have hmul := mul_le_mul_of_nonneg_right hUcase (le_of_lt hU0_pos)
    linarith only [hsum_in_U, hmul]
  · right
    have hWcase :
        2 * ((325 / 1000 : ℝ) * (s : ℝ) + 4 -
          ((Tc.card : ℝ) - (Y2.card : ℝ) - (11 / 10000 : ℝ) * d * (s : ℝ))) ≤
        (T.card : ℝ) - (346 / 1000 : ℝ) * (s : ℝ) := by linarith only [hUcase, hsum_avgs]
    refine markov_star_lower hd0 hm_pos hs_ge C' T j0 cb W0 hT_hi hW0_sub hW0_ge ?_
    have hmul := mul_le_mul_of_nonneg_right hWcase (le_of_lt hW0_pos)
    linarith only [hsum_in_W, hmul]

/-- **Regime 2 (`0.335 · s < |T| ≤ 0.66 · s`)**: reverse BFS expands by at least
`8 · 10⁻¹¹ · d⁷ · s` outside `Sat`. -/
lemma bfs_regime2_expand {L m n rE ℓ0 b0 k_left : ℕ} {hL : 0 < L} {d η ν γ : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hm_pos : 0 < m) (hb0_pos : 0 < b0)
    (hs_ge : 10000 ≤ rE / 2)
    (hk_bd : (k_left : ℝ) ≤ (1 / (10 : ℝ) ^ 10) * ((rE / 2 : ℕ) : ℝ))
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (hV0_disj : ∀ c : Fin L, Disjoint V0 (Vc c))
    (C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (PB : PrefixCleanBuCert hL m d η ν γ n D V0 Vc R ℓ0 U rE C' C' b0)
    {H_left : Finset (V × V)}
    (hH_reg : ∀ v ∉ V0, dOut H_left v = k_left ∧ dIn H_left v = k_left)
    {H : Fin (rE / 2) → Finset (V × V)}
    (hH_disj : ∀ j1 j2 : Fin (rE / 2), j1 ≠ j2 → Disjoint (H j1) (H j2))
    (hH_union : Finset.univ.biUnion H = H_left)
    {st : TransferState V (ChordStepIdx U.len) (rE / 2)}
    (hV : ValidState V0 (fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j)
      (fun idx j => PB.stepArcs idx.1 idx.2 j) st)
    (hmove_bd : ∀ j : Fin (rE / 2),
      ((st.movedIn j + st.movedOut j : ℕ) : ℝ) ≤ (1 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ))
    (hM_bd : ∑ j : Fin (rE / 2), (st.movedOut j : ℝ) ≤
      (1 / (10 : ℝ) ^ 11) * d ^ 7 * ((rE / 2 : ℕ) : ℝ) * (b0 : ℝ))
    (hsat_bd : ((satLayers d b0 st).card : ℝ) ≤ (1 / (10 : ℝ) ^ 11) * d ^ 7 * ((rE / 2 : ℕ) : ℝ))
    (hH_bd : ∀ j : Fin (rE / 2),
      ((H j).card : ℝ) ≤ (1 / (10 : ℝ) ^ 20) * d ^ 5 * (b0 : ℝ))
    (idx : ChordStepIdx U.len) {T : Finset (Fin (rE / 2))}
    (hT_lo : (335 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ) < (T.card : ℝ))
    (hT_hi : (T.card : ℝ) ≤ (66 / 100 : ℝ) * ((rE / 2 : ℕ) : ℝ)) :
    (8 / (10 : ℝ) ^ 11) * d ^ 7 * ((rE / 2 : ℕ) : ℝ) ≤
      (((rawNeighbors (fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j) st idx T \
        satLayers d b0 st).card : ℕ) : ℝ) := by
  let s := rE / 2
  let base : Fin (rE / 2) → Finset (V × V) := fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j
  let init : ChordStepIdx U.len → Fin (rE / 2) → Finset (V × V) := fun p j => PB.stepArcs p.1 p.2 j
  have hinit_disj : ∀ (p1 p2 : ChordStepIdx U.len) (j1 j2 : Fin (rE / 2)),
      (p1, j1) ≠ (p2, j2) → Disjoint (init p1 j1) (init p2 j2) := init_step_disj PB
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by
      have : (10000 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
      linarith
    exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < (335 / 1000 : ℝ) * (s : ℝ)) hT_lo))
  obtain ⟨j0, hj0⟩ := hT_ne
  let ca := cycPred hL (U.seq idx.1 ⟨idx.2.1, Nat.lt_succ_of_lt idx.2.2⟩)
  let cb := U.seq idx.1 ⟨idx.2.1 + 1, Nat.succ_lt_succ idx.2.2⟩
  let Tc : Finset (Fin (rE / 2)) := Finset.univ \ T
  let Good : Finset (Fin (rE / 2)) := Tc.filter (fun j' =>
    (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤
      ((eqBuIsoSet Vc C'.E C'.Q b0 C'.P (prefixFin j0) ca ∩
        eqIsoSet Vc C'.E C'.Q (prefixFin j') ca).card : ℝ) ∧
    (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤
      ((eqBuIsoSet Vc C'.E C'.Q b0 C'.P (prefixFin j0) cb ∩
        eqIsoSet Vc C'.E C'.Q (prefixFin j') cb).card : ℝ))
  by_cases hGood_big : (1 / 1000 : ℝ) * d ^ 2 * (s : ℝ) ≤ (Good.card : ℝ)
  · -- Subcase 2a: same `good_implies_canMove` argument as Regime 1.
    have hGood_sub : Good ⊆ rawNeighbors base st idx T := by
      intro j' hj'
      rcases Finset.mem_filter.mp hj' with ⟨hj'Tc, hU', hW'⟩
      have hj'not : j' ∉ T := (Finset.mem_sdiff.mp hj'Tc).2
      have hj'ne : j0 ≠ j' := fun heq => hj'not (heq ▸ hj0)
      have hcan := good_implies_canMove hd0 hb0_pos C' PB hV hmove_bd hH_bd idx j0 j' hj'ne hU' hW'
      exact mem_rawNeighbors.mpr ⟨hj'not, j0, hj0, hcan⟩
    have hcard_diff : Good.card ≤ (rawNeighbors base st idx T \ satLayers d b0 st).card +
        (satLayers d b0 st).card := by
      have hsub : Good ⊆ (rawNeighbors base st idx T \ satLayers d b0 st) ∪ satLayers d b0 st :=
        fun j' hj' => by
          by_cases hs : j' ∈ satLayers d b0 st
          · exact Finset.mem_union_right _ hs
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hGood_sub hj', hs⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcard_diffR : (Good.card : ℝ) ≤
        ((rawNeighbors base st idx T \ satLayers d b0 st).card : ℝ) +
        ((satLayers d b0 st).card : ℝ) := by exact_mod_cast hcard_diff
    have hd7_le : d ^ 7 ≤ d ^ 2 := by
      have h5 : d ^ 5 ≤ 1 := pow_le_one₀ (le_of_lt hd0) (le_of_lt hd1)
      nlinarith [pow_pos hd0 2]
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    nlinarith
  · -- Subcase 2b: use `regime2b_large_star` + `PB.hstep_T_out` / `PB.hstep_T_in`.
    push_neg at hGood_big
    -- Helper: any arc `(u, v)` with one endpoint satisfying `2 * b_in ≤ |T| - 0.332 s`
    -- has a currently free layer `j ∈ T`.
    have hex_free : ∀ (u v : V), u ∉ V0 → v ∉ V0 →
        (2 * (badPrefixCount C'.E C'.Q T u : ℝ) ≤ (T.card : ℝ) - (332 / 1000 : ℝ) * (s : ℝ) ∨
         2 * (badPrefixCount C'.E C'.Q T v : ℝ) ≤ (T.card : ℝ) - (332 / 1000 : ℝ) * (s : ℝ)) →
        ∃ j ∈ T, isIso (curLayer base st j) u ∧ isIso (curLayer base st j) v := by
      intro u v hu hv hhalf
      have hbu := blocked_layers_card_le C' PB hH_reg hH_disj hH_union hV T hu
      have hbv := blocked_layers_card_le C' PB hH_reg hH_disj hH_union hV T hv
      let Bu_set := T.filter (fun j => ¬isIso (curLayer base st j) u)
      let Bv_set := T.filter (fun j => ¬isIso (curLayer base st j) v)
      have hlt : (Bu_set ∪ Bv_set).card < T.card := by
        have h1 : (Bu_set ∪ Bv_set).card ≤ Bu_set.card + Bv_set.card := Finset.card_union_le _ _
        have hbu' : Bu_set.card ≤ badPrefixCount C'.E C'.Q T u + (rE / 2) / 500 + 2 * k_left := hbu
        have hbv' : Bv_set.card ≤ badPrefixCount C'.E C'.Q T v + (rE / 2) / 500 + 2 * k_left := hbv
        have h2 : ((Bu_set ∪ Bv_set).card : ℝ) ≤
            (badPrefixCount C'.E C'.Q T u : ℝ) + (badPrefixCount C'.E C'.Q T v : ℝ) +
            2 * (((rE / 2) / 500 : ℕ) : ℝ) + 4 * (k_left : ℝ) := by
          have : (Bu_set ∪ Bv_set).card ≤
              badPrefixCount C'.E C'.Q T u + badPrefixCount C'.E C'.Q T v +
              2 * ((rE / 2) / 500) + 4 * k_left := by omega
          exact_mod_cast this
        have hs500 : ((s / 500 : ℕ) : ℝ) ≤ (s : ℝ) / 500 := by
          have : (s / 500) * 500 ≤ s := Nat.div_mul_le_self s 500
          have hR : ((s / 500 : ℕ) : ℝ) * 500 ≤ (s : ℝ) := by exact_mod_cast this
          linarith
        have hbu_univ : (badPrefixCount C'.E C'.Q T u : ℝ) ≤ (325 / 1000 : ℝ) * (s : ℝ) + 4 :=
          le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T)))
            (badPrefixCount_univ_le_real C' hu)
        have hbv_univ : (badPrefixCount C'.E C'.Q T v : ℝ) ≤ (325 / 1000 : ℝ) * (s : ℝ) + 4 :=
          le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T)))
            (badPrefixCount_univ_le_real C' hv)
        have hsR : (10000 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
        have hltR : ((Bu_set ∪ Bv_set).card : ℝ) < (T.card : ℝ) := by
          rcases hhalf with h | h <;> linarith
        exact_mod_cast hltR
      have hne : (T \ (Bu_set ∪ Bv_set)).Nonempty := Finset.card_pos.mp (by
        have hsub : Bu_set ∪ Bv_set ⊆ T :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [Finset.card_sdiff hsub]; omega)
      obtain ⟨j, hj⟩ := hne
      rcases Finset.mem_sdiff.mp hj with ⟨hjT, hjnot⟩
      have hju : isIso (curLayer base st j) u := by
        by_contra hc; exact hjnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjT, hc⟩))
      have hjv : isIso (curLayer base st j) v := by
        by_contra hc; exact hjnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjT, hc⟩))
      exact ⟨j, hjT, hju, hjv⟩
    -- Common counting finisher once we have a predicate `pred` on `V × V` with total mass `≥ 10⁻¹⁰ d⁷ s b0`.
    have hfinish : ∀ (pred : V × V → Prop) [DecidablePred pred],
        (∀ j' ∈ Tc, ∀ e ∈ PB.stepArcs idx.1 idx.2 j', pred e →
          ∃ j ∈ T, isIso (curLayer base st j) e.1 ∧ isIso (curLayer base st j) e.2) →
        (1 / (10 : ℝ) ^ 10) * d ^ 7 * (s : ℝ) * (b0 : ℝ) ≤
          ∑ j' ∈ Tc, (((PB.stepArcs idx.1 idx.2 j').filter pred).card : ℝ) →
        (8 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ) ≤
          (((rawNeighbors base st idx T \ satLayers d b0 st).card : ℕ) : ℝ) := by
      intro pred _ hpred hmass
      let Sat := satLayers d b0 st
      let Nlive := rawNeighbors base st idx T \ Sat
      have hterm_le : ∀ j' ∈ Tc,
          (((PB.stepArcs idx.1 idx.2 j').filter pred).card : ℝ) ≤
          (if j' ∈ Sat then (b0 : ℝ) else 0) +
          (st.movedOut j' : ℝ) +
          (if j' ∈ Nlive then (b0 : ℝ) else 0) := by
        intro j' hj'
        have hcard_b0 : ((PB.stepArcs idx.1 idx.2 j').filter pred).card ≤ b0 :=
          le_trans (Finset.card_filter_le _ _) (le_of_eq (PB.hstep_card idx.1 idx.2 j'))
        have hcard_b0R : (((PB.stepArcs idx.1 idx.2 j').filter pred).card : ℝ) ≤ (b0 : ℝ) := by
          exact_mod_cast hcard_b0
        by_cases hjSat : j' ∈ Sat
        · simp only [hjSat, ite_true]
          have : (0 : ℝ) ≤ (st.movedOut j' : ℝ) := Nat.cast_nonneg _
          have : (0 : ℝ) ≤ (if j' ∈ Nlive then (b0 : ℝ) else 0) := by split_ifs <;> positivity
          linarith
        · simp only [hjSat, ite_false, zero_add]
          by_cases hjN : j' ∈ Nlive
          · simp only [hjN, ite_true]
            have : (0 : ℝ) ≤ (st.movedOut j' : ℝ) := Nat.cast_nonneg _
            linarith
          · simp only [hjN, ite_false, add_zero]
            have hsub : (PB.stepArcs idx.1 idx.2 j').filter pred ⊆ init idx j' \ st.cur idx j' := by
              intro e he
              rcases Finset.mem_filter.mp he with ⟨hestep, hepred⟩
              refine Finset.mem_sdiff.mpr ⟨hestep, fun hecur => ?_⟩
              obtain ⟨j, hjT, hj1, hj2⟩ := hpred j' hj' e hestep hepred
              have hcan : CanMove base st idx j' j := ⟨e, hecur, hj1, hj2⟩
              have hj'not : j' ∉ T := (Finset.mem_sdiff.mp hj').2
              exact hjN (Finset.mem_sdiff.mpr ⟨mem_rawNeighbors.mpr ⟨hj'not, j, hjT, hcan⟩, hjSat⟩)
            exact_mod_cast le_trans (Finset.card_le_card hsub)
              (hV.step_sdiff_le_movedOut hinit_disj idx j')
      have hsum_sat : ∑ j' : Fin (rE / 2), (if j' ∈ Sat then (b0 : ℝ) else 0) =
          (Sat.card : ℝ) * (b0 : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
      have hsum_live : ∑ j' : Fin (rE / 2), (if j' ∈ Nlive then (b0 : ℝ) else 0) =
          (Nlive.card : ℝ) * (b0 : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
      have hsum_le : ∑ j' ∈ Tc, (((PB.stepArcs idx.1 idx.2 j').filter pred).card : ℝ) ≤
          (Sat.card : ℝ) * (b0 : ℝ) + (∑ j' : Fin (rE / 2), (st.movedOut j' : ℝ)) +
          (Nlive.card : ℝ) * (b0 : ℝ) := by
        have h1 : ∑ j' ∈ Tc, (((PB.stepArcs idx.1 idx.2 j').filter pred).card : ℝ) ≤
            (∑ j' ∈ Tc, if j' ∈ Sat then (b0 : ℝ) else 0) +
            (∑ j' ∈ Tc, (st.movedOut j' : ℝ)) +
            (∑ j' ∈ Tc, if j' ∈ Nlive then (b0 : ℝ) else 0) := by
          have := Finset.sum_le_sum hterm_le
          simpa only [Finset.sum_add_distrib] using this
        have h2 : ∑ j' ∈ Tc, (if j' ∈ Sat then (b0 : ℝ) else 0) ≤
            ∑ j' : Fin (rE / 2), (if j' ∈ Sat then (b0 : ℝ) else 0) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => by split_ifs <;> positivity)
        have h3 : ∑ j' ∈ Tc, (st.movedOut j' : ℝ) ≤ ∑ j' : Fin (rE / 2), (st.movedOut j' : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
        have h4 : ∑ j' ∈ Tc, (if j' ∈ Nlive then (b0 : ℝ) else 0) ≤
            ∑ j' : Fin (rE / 2), (if j' ∈ Nlive then (b0 : ℝ) else 0) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => by split_ifs <;> positivity)
        linarith only [h1, h2, h3, h4, hsum_sat, hsum_live]
      have hb0_r : (0 : ℝ) < (b0 : ℝ) := by exact_mod_cast hb0_pos
      have hsat_mul : (Sat.card : ℝ) * (b0 : ℝ) ≤
          (1 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ) * (b0 : ℝ) := by
        have := mul_le_mul_of_nonneg_right hsat_bd (le_of_lt hb0_r)
        linarith only [this]
      have hlive_mul : ((8 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ)) * (b0 : ℝ) ≤
          (Nlive.card : ℝ) * (b0 : ℝ) := by
        linarith only [hsum_le, hmass, hsat_mul, hM_bd]
      exact le_of_mul_le_mul_right hlive_mul hb0_r
    rcases regime2b_large_star hd0 hd1 hm_pos hs_ge hVc_card hV0_disj C' PB idx hT_hi hGood_big with
      hUstar | hWstar
    · set Ustar := (eqIsoSet Vc C'.E C'.Q (prefixFin j0) ca).filter (fun u =>
        2 * (badPrefixCount C'.E C'.Q T u : ℝ) ≤ (T.card : ℝ) - (332 / 1000 : ℝ) * (s : ℝ))
      refine hfinish (fun e => e.1 ∈ Ustar) ?_
        (PB.hstep_T_out idx.1 idx.2 T j0 hj0 hT_lo hT_hi hUstar)
      intro j' _ e hestep heU
      have hcl := PB.hstep_clusters idx.1 idx.2 j' e hestep
      have hu : e.1 ∉ V0 := fun h => Finset.disjoint_left.mp (hV0_disj ca) h hcl.1
      have hv : e.2 ∉ V0 := fun h => Finset.disjoint_left.mp (hV0_disj cb) h hcl.2
      exact hex_free e.1 e.2 hu hv (Or.inl (Finset.mem_filter.mp heU).2)
    · set Wstar := (eqIsoSet Vc C'.E C'.Q (prefixFin j0) cb).filter (fun w =>
        2 * (badPrefixCount C'.E C'.Q T w : ℝ) ≤ (T.card : ℝ) - (332 / 1000 : ℝ) * (s : ℝ))
      refine hfinish (fun e => e.2 ∈ Wstar) ?_
        (PB.hstep_T_in idx.1 idx.2 T j0 hj0 hT_lo hT_hi hWstar)
      intro j' _ e hestep heW
      have hcl := PB.hstep_clusters idx.1 idx.2 j' e hestep
      have hu : e.1 ∉ V0 := fun h => Finset.disjoint_left.mp (hV0_disj ca) h hcl.1
      have hv : e.2 ∉ V0 := fun h => Finset.disjoint_left.mp (hV0_disj cb) h hcl.2
      exact hex_free e.1 e.2 hu hv (Or.inr (Finset.mem_filter.mp heW).2)

/-- **Regime 3 (`|T| > 0.66 · s`)**: any layer `a ∉ T` still holding at least one arc of step
`idx` has a direct reverse transfer edge `a → T` (so BFS terminates in 1 step). -/
lemma bfs_regime3_hit_surplus {L m n rE ℓ0 b0 k_left : ℕ} {hL : 0 < L} {d η ν γ : ℝ}
    (hs_ge : 10000 ≤ rE / 2)
    (hk_bd : (k_left : ℝ) ≤ (1 / (10 : ℝ) ^ 10) * ((rE / 2 : ℕ) : ℝ))
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (PB : PrefixCleanBuCert hL m d η ν γ n D V0 Vc R ℓ0 U rE C' C' b0)
    {H_left : Finset (V × V)}
    (hH_reg : ∀ v ∉ V0, dOut H_left v = k_left ∧ dIn H_left v = k_left)
    {H : Fin (rE / 2) → Finset (V × V)}
    (hH_disj : ∀ j1 j2 : Fin (rE / 2), j1 ≠ j2 → Disjoint (H j1) (H j2))
    (hH_union : Finset.univ.biUnion H = H_left)
    {st : TransferState V (ChordStepIdx U.len) (rE / 2)}
    (hV : ValidState V0 (fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j)
      (fun idx j => PB.stepArcs idx.1 idx.2 j) st)
    (idx : ChordStepIdx U.len) {T : Finset (Fin (rE / 2))}
    (hT_big : (66 / 100 : ℝ) * ((rE / 2 : ℕ) : ℝ) < (T.card : ℝ))
    {a : Fin (rE / 2)} (ha_not : a ∉ T) (ha_pos : 0 < (st.cur idx a).card) :
    a ∈ rawNeighbors (fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j) st idx T := by
  let s := rE / 2
  let base : Fin (rE / 2) → Finset (V × V) := fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j
  obtain ⟨e, he⟩ := Finset.card_pos.mp ha_pos
  have he_noV0 := hV.hnoV0 idx a e he
  have hbu := blocked_layers_card_le C' PB hH_reg hH_disj hH_union hV T he_noV0.1
  have hbv := blocked_layers_card_le C' PB hH_reg hH_disj hH_union hV T he_noV0.2
  let Bu_set := T.filter (fun j => ¬isIso (curLayer base st j) e.1)
  let Bv_set := T.filter (fun j => ¬isIso (curLayer base st j) e.2)
  have hlt : (Bu_set ∪ Bv_set).card < T.card := by
    have h1 : (Bu_set ∪ Bv_set).card ≤ Bu_set.card + Bv_set.card := Finset.card_union_le _ _
    have hbu' : Bu_set.card ≤ badPrefixCount C'.E C'.Q T e.1 + (rE / 2) / 500 + 2 * k_left := hbu
    have hbv' : Bv_set.card ≤ badPrefixCount C'.E C'.Q T e.2 + (rE / 2) / 500 + 2 * k_left := hbv
    have h2 : ((Bu_set ∪ Bv_set).card : ℝ) ≤
        (badPrefixCount C'.E C'.Q T e.1 : ℝ) + (badPrefixCount C'.E C'.Q T e.2 : ℝ) +
        2 * (((rE / 2) / 500 : ℕ) : ℝ) + 4 * (k_left : ℝ) := by
      have : (Bu_set ∪ Bv_set).card ≤
          badPrefixCount C'.E C'.Q T e.1 + badPrefixCount C'.E C'.Q T e.2 +
          2 * ((rE / 2) / 500) + 4 * k_left := by omega
      exact_mod_cast this
    have hs500 : ((s / 500 : ℕ) : ℝ) ≤ (s : ℝ) / 500 := by
      have : (s / 500) * 500 ≤ s := Nat.div_mul_le_self s 500
      have hR : ((s / 500 : ℕ) : ℝ) * 500 ≤ (s : ℝ) := by exact_mod_cast this
      linarith
    have hbu_univ : (badPrefixCount C'.E C'.Q T e.1 : ℝ) ≤ (325 / 1000 : ℝ) * (s : ℝ) + 4 :=
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T)))
        (badPrefixCount_univ_le_real C' he_noV0.1)
    have hbv_univ : (badPrefixCount C'.E C'.Q T e.2 : ℝ) ≤ (325 / 1000 : ℝ) * (s : ℝ) + 4 :=
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T)))
        (badPrefixCount_univ_le_real C' he_noV0.2)
    have hsR : (10000 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
    exact_mod_cast (show ((Bu_set ∪ Bv_set).card : ℝ) < (T.card : ℝ) by linarith)
  have hne : (T \ (Bu_set ∪ Bv_set)).Nonempty := Finset.card_pos.mp (by
    have hsub : Bu_set ∪ Bv_set ⊆ T :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [Finset.card_sdiff hsub]; omega)
  obtain ⟨j, hj⟩ := hne
  rcases Finset.mem_sdiff.mp hj with ⟨hjT, hjnot⟩
  have hju : isIso (curLayer base st j) e.1 := by
    by_contra hc; exact hjnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjT, hc⟩))
  have hjv : isIso (curLayer base st j) e.2 := by
    by_contra hc; exact hjnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjT, hc⟩))
  exact mem_rawNeighbors.mpr ⟨ha_not, j, hjT, e, he, hju, hjv⟩

/-- **Module 4B Main Theorem**: Combining Regimes 1–3, from any deficit layer `b` there exists
a simple augmenting path `p` to some surplus layer `a` of length `p.length - 1 ≤ 10¹⁰ / d⁷`
whose intermediate vertices all lie outside `satLayers d b0 st`. -/
theorem exists_short_aug_path {L m n rE ℓ0 b0 k_left : ℕ} {hL : 0 < L} {d η ν γ : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hm_pos : 0 < m) (hb0_pos : 0 < b0)
    (hs_ge : 10000 ≤ rE / 2)
    (hk_bd : (k_left : ℝ) ≤ (1 / (10 : ℝ) ^ 10) * ((rE / 2 : ℕ) : ℝ))
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (hV0_disj : ∀ c : Fin L, Disjoint V0 (Vc c))
    (C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (PB : PrefixCleanBuCert hL m d η ν γ n D V0 Vc R ℓ0 U rE C' C' b0)
    {H_left : Finset (V × V)}
    (hH_reg : ∀ v ∉ V0, dOut H_left v = k_left ∧ dIn H_left v = k_left)
    {H : Fin (rE / 2) → Finset (V × V)}
    (hH_disj : ∀ j1 j2 : Fin (rE / 2), j1 ≠ j2 → Disjoint (H j1) (H j2))
    (hH_union : Finset.univ.biUnion H = H_left)
    {st : TransferState V (ChordStepIdx U.len) (rE / 2)}
    (hV : ValidState V0 (fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j)
      (fun idx j => PB.stepArcs idx.1 idx.2 j) st)
    (hmove_bd : ∀ j : Fin (rE / 2),
      ((st.movedIn j + st.movedOut j : ℕ) : ℝ) ≤ (1 / (10 : ℝ) ^ 9) * d ^ 5 * (b0 : ℝ))
    (hM_bd : ∑ j : Fin (rE / 2), (st.movedOut j : ℝ) ≤
      (1 / (10 : ℝ) ^ 11) * d ^ 7 * ((rE / 2 : ℕ) : ℝ) * (b0 : ℝ))
    (hsat_bd : ((satLayers d b0 st).card : ℝ) ≤ (1 / (10 : ℝ) ^ 11) * d ^ 7 * ((rE / 2 : ℕ) : ℝ))
    (hH_bd : ∀ j : Fin (rE / 2),
      ((H j).card : ℝ) ≤ (1 / (10 : ℝ) ^ 20) * d ^ 5 * (b0 : ℝ))
    (idx : ChordStepIdx U.len) (target : Fin (rE / 2) → ℕ)
    (hsum_eq : ∑ j : Fin (rE / 2), (st.cur idx j).card = ∑ j : Fin (rE / 2), target j)
    (b : Fin (rE / 2)) (hb_def : (st.cur idx b).card < target b) :
    ∃ (p : List (Fin (rE / 2))) (hP : IsAugPath (fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j) st idx p),
      p[0]'(by have := hP.2.1; omega) = b ∧
      target (p[p.length - 1]'(by have := hP.2.1; omega)) <
        (st.cur idx (p[p.length - 1]'(by have := hP.2.1; omega))).card ∧
      (∀ j ∈ p, j ≠ b → j ≠ p[p.length - 1]'(by have := hP.2.1; omega) → j ∉ satLayers d b0 st) ∧
      ((p.length - 1 : ℕ) : ℝ) ≤ (10 : ℝ) ^ 10 / d ^ 7 := by
  classical
  let s := rE / 2
  let base : Fin (rE / 2) → Finset (V × V) := fun j => C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪ H j
  let Sat := satLayers d b0 st
  -- There exists at least one surplus layer `a0`.
  have hex_surplus : ∃ a0 : Fin (rE / 2), target a0 < (st.cur idx a0).card := by
    by_contra hno
    push_neg at hno
    have hlt : ∑ j : Fin (rE / 2), (st.cur idx j).card < ∑ j : Fin (rE / 2), target j :=
      Finset.sum_lt_sum (fun j _ => hno j) ⟨b, Finset.mem_univ b, hb_def⟩
    omega
  -- Reverse BFS reachable sets `T : ℕ → Finset (Fin (rE / 2))` avoiding `Sat` except at `b`.
  let T : ℕ → Finset (Fin (rE / 2)) := Nat.rec {b} (fun _ prev =>
    prev ∪ (rawNeighbors base st idx prev \ Sat))
  have hb_mem_T : ∀ r : ℕ, b ∈ T r := by
    intro r; induction r with
    | zero => simp [T]
    | succ r ih => exact Finset.mem_union_left _ ih
  -- Every vertex `x ∈ T r` has a simple path from `b` to `x` of length `≤ r` inside `T r`
  -- with all vertices other than `b` outside `Sat`.
  have hT_path : ∀ (r : ℕ) (x : Fin (rE / 2)), x ∈ T r →
      ∃ (p : List (Fin (rE / 2))) (hp1 : 1 ≤ p.length),
        p.Nodup ∧ p.length - 1 ≤ r ∧
        p[0]'(by omega) = b ∧ p[p.length - 1]'(by omega) = x ∧
        (∀ y ∈ p, y ∈ T r) ∧
        (∀ y ∈ p, y ≠ b → y ∉ Sat) ∧
        (∀ (k : ℕ) (hk : k + 1 < p.length),
          CanMove base st idx (p[k + 1]'hk) (p[k]'(Nat.lt_of_succ_lt hk))) := by
    intro r
    induction r with
    | zero =>
      intro x hx
      have hxb : x = b := Finset.mem_singleton.mp hx
      subst hxb
      refine ⟨[x], by simp, by simp, by simp, rfl, rfl, fun y hy => by simpa [T] using hy,
        fun y hy hne => absurd (List.mem_singleton.mp hy) hne, fun k hk => by simp at hk⟩
    | succ r ih =>
      intro x hx
      have hT_mono : T r ⊆ T (r + 1) := Finset.subset_union_left
      rcases Finset.mem_union.mp hx with hxprev | hxnew
      · obtain ⟨p, hlen1, hnd, hlenr, h0, hend, hinT, hnsat, hedg⟩ := ih x hxprev
        exact ⟨p, hlen1, hnd, by omega, h0, hend, fun y hy => hT_mono (hinT y hy), hnsat, hedg⟩
      · rcases Finset.mem_sdiff.mp hxnew with ⟨hxraw, hxnsat⟩
        rcases mem_rawNeighbors.mp hxraw with ⟨hxnot, y, hyT, hcan⟩
        obtain ⟨p, hlen1, hnd, hlenr, h0, hend, hinT, hnsat, hedg⟩ := ih y hyT
        have hxnotp : x ∉ p := fun h => hxnot (hinT x h)
        refine ⟨p ++ [x], by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]; exact ⟨hnd, by simp, fun a ha hxmem =>
            hxnotp (List.mem_singleton.mp hxmem ▸ ha)⟩
        · simp; omega
        · rw [List.getElem_append_left (by omega)]; exact h0
        · simp
        · intro z hz
          rcases List.mem_append.mp hz with hzp | hzx
          · exact hT_mono (hinT z hzp)
          · rw [List.mem_singleton.mp hzx]; exact hx
        · intro z hz hzb
          rcases List.mem_append.mp hz with hzp | hzx
          · exact hnsat z hzp hzb
          · rw [List.mem_singleton.mp hzx]; exact hxnsat
        · intro k hk
          simp only [List.length_append, List.length_singleton] at hk
          by_cases hklt : k + 1 < p.length
          · rw [List.getElem_append_left hklt, List.getElem_append_left (Nat.lt_of_succ_lt hklt)]
            exact hedg k hklt
          · have hkeq : k = p.length - 1 := by omega
            have h1 : (p ++ [x])[k + 1]'(by simp; omega) = x := by
              rw [List.getElem_append_right (by omega)]
              have : k + 1 - p.length = 0 := by omega
              simp [this]
            have h2 : (p ++ [x])[k]'(by simp; omega) = y := by
              rw [List.getElem_append_left (by omega)]
              convert hend using 2
            rw [h1, h2]; exact hcan
  -- Show BFS hits a surplus layer within `R := ⌊9 · 10⁹ / d⁷⌋ + 1` steps.
  set R : ℕ := Nat.floor ((9 * (10 : ℝ) ^ 9) / d ^ 7) + 1
  have hhit : ∃ r < R, ∃ a ∈ rawNeighbors base st idx (T r), target a < (st.cur idx a).card := by
    by_contra hno
    push_neg at hno
    have hT_nosurp : ∀ r ≤ R, ∀ x ∈ T r, (st.cur idx x).card ≤ target x := by
      intro r
      induction r with
      | zero =>
        intro _ x hx
        have hxb : x = b := Finset.mem_singleton.mp hx
        subst hxb; omega
      | succ r ih =>
        intro hr x hx
        rcases Finset.mem_union.mp hx with hxprev | hxnew
        · exact ih (by omega) x hxprev
        · exact hno r (by omega) x (Finset.mem_sdiff.mp hxnew).1
    have hT_le66 : ∀ r < R, (T r).card ≤ (66 / 100 : ℝ) * (s : ℝ) := by
      intro r hr
      by_contra hgt
      push_neg at hgt
      obtain ⟨a0, ha0_surp⟩ := hex_surplus
      have ha0_not : a0 ∉ T r := fun h => by
        have := hT_nosurp r (by omega) a0 h; omega
      have ha0_in := bfs_regime3_hit_surplus hs_ge hk_bd C' PB hH_reg hH_disj hH_union hV idx hgt
        ha0_not (by omega)
      have := hno r hr a0 ha0_in
      omega
    have hT_grow : ∀ r ≤ R,
        ((r : ℝ) * ((8 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ))) ≤ ((T r).card : ℝ) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have hdisj : Disjoint (T r) (rawNeighbors base st idx (T r) \ Sat) :=
          Finset.disjoint_left.mpr (fun x hxT hxN =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxN).1).1).2 hxT)
        have hcard_eq : (T (r + 1)).card = (T r).card + (rawNeighbors base st idx (T r) \ Sat).card :=
          Finset.card_union_of_disjoint hdisj
        have hcard_eqR : ((T (r + 1)).card : ℝ) =
            ((T r).card : ℝ) + ((rawNeighbors base st idx (T r) \ Sat).card : ℝ) := by
          exact_mod_cast hcard_eq
        have hT_ne : (T r).Nonempty := ⟨b, hb_mem_T r⟩
        have hstep_ge : (8 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ) ≤
            ((rawNeighbors base st idx (T r) \ Sat).card : ℝ) := by
          by_cases h1 : ((T r).card : ℝ) ≤ (335 / 1000 : ℝ) * (s : ℝ)
          · exact bfs_regime1_expand hd0 hd1 hm_pos hb0_pos hs_ge hVc_card hV0_disj C' PB hV
              hmove_bd hsat_bd hH_bd idx hT_ne h1
          · push_neg at h1
            exact bfs_regime2_expand hd0 hd1 hm_pos hb0_pos hs_ge hk_bd hVc_card hV0_disj C' PB
              hH_reg hH_disj hH_union hV hmove_bd hM_bd hsat_bd hH_bd idx h1 (hT_le66 r (by omega))
        rw [hcard_eqR, Nat.cast_succ]
        linarith
    have hR_card := hT_grow R le_rfl
    have hR_gt : (9 * (10 : ℝ) ^ 9) / d ^ 7 < (R : ℝ) := by
      dsimp only [R]; rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hs_pos : (0 : ℝ) < (s : ℝ) := by
      have : (10000 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
      linarith
    have hTR_gt : (72 / 100 : ℝ) * (s : ℝ) < ((T R).card : ℝ) := by
      have hd7_pos : (0 : ℝ) < d ^ 7 := pow_pos hd0 7
      have hmul : ((9 * (10 : ℝ) ^ 9) / d ^ 7) * ((8 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ)) <
          (R : ℝ) * ((8 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ)) :=
        mul_lt_mul_of_pos_right hR_gt (by positivity)
      have hsimp : ((9 * (10 : ℝ) ^ 9) / d ^ 7) * ((8 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ)) =
          (72 / 100 : ℝ) * (s : ℝ) := by field_simp; ring
      linarith
    -- Now `T R` has size `> 0.72 s > 0.66 s` — wait: what if `|T R| > s`? Even simpler,
    -- `T (R - 1)` ALREADY has size `≥ (R - 1) * ...`? Wait: check `R - 1` vs `T R`!
    -- Even better: `(T R).card ≤ s` doesn't contradict `0.72 s < |T R|`, so apply Regime 3
    -- to `T R`? Wait: we only assumed `hno` for `r < R`! So just check `|T (R - 1)|`!
    have hR1_card := hT_grow (R - 1) (by omega)
    have hR1_le := hT_le66 (R - 1) (by omega)
    have hR1_ge : (9 * (10 : ℝ) ^ 9) / d ^ 7 - 1 ≤ ((R - 1 : ℕ) : ℝ) := by
      have h1 : R - 1 = Nat.floor ((9 * (10 : ℝ) ^ 9) / d ^ 7) := by dsimp only [R]; omega
      rw [h1]
      linarith [Nat.lt_floor_add_one ((9 * (10 : ℝ) ^ 9) / d ^ 7)]
    have hd7_pos : (0 : ℝ) < d ^ 7 := pow_pos hd0 7
    have hd7_le1 : d ^ 7 ≤ 1 := pow_le_one₀ (le_of_lt hd0) (le_of_lt hd1)
    have hmul1 : ((9 * (10 : ℝ) ^ 9) / d ^ 7 - 1) * ((8 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ)) ≤
        ((R - 1 : ℕ) : ℝ) * ((8 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ)) :=
      mul_le_mul_of_nonneg_right hR1_ge (by positivity)
    have hsimp1 : ((9 * (10 : ℝ) ^ 9) / d ^ 7 - 1) * ((8 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ)) =
        (72 / 100 : ℝ) * (s : ℝ) - (8 / (10 : ℝ) ^ 11) * d ^ 7 * (s : ℝ) := by
      field_simp; ring
    nlinarith
  obtain ⟨r, hrR, a, ha_raw, ha_surp⟩ := hhit
  rcases mem_rawNeighbors.mp ha_raw with ⟨hanot, y, hyT, hcan⟩
  obtain ⟨p0, hlen0_1, hnd0, hlen0_r, h0, hend0, hinT0, hnsat0, hedg0⟩ := hT_path r y hyT
  have hanotp0 : a ∉ p0 := fun h => hanot (hinT0 a h)
  let p := p0 ++ [a]
  have hP : IsAugPath base st idx p := by
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_append]; exact ⟨hnd0, by simp, fun z hz hamem =>
        hanotp0 (List.mem_singleton.mp hamem ▸ hz)⟩
    · dsimp only [p]; simp; omega
    · intro k hk
      dsimp only [p] at hk ⊢
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hklt : k + 1 < p0.length
      · rw [List.getElem_append_left hklt, List.getElem_append_left (Nat.lt_of_succ_lt hklt)]
        exact hedg0 k hklt
      · have hkeq : k = p0.length - 1 := by omega
        have h1 : (p0 ++ [a])[k + 1]'(by simp; omega) = a := by
          rw [List.getElem_append_right (by omega)]
          have : k + 1 - p0.length = 0 := by omega
          simp [this]
        have h2 : (p0 ++ [a])[k]'(by simp; omega) = y := by
          rw [List.getElem_append_left (by omega)]
          convert hend0 using 2
        rw [h1, h2]; exact hcan
  refine ⟨p, hP, ?_, ?_, ?_, ?_⟩
  · dsimp only [p]; rw [List.getElem_append_left (by omega)]; exact h0
  · dsimp only [p]; simp [ha_surp]
  · intro z hz hzb hza
    dsimp only [p] at hz hza
    simp only [List.length_append, List.length_singleton, Nat.add_one_sub_one,
      List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hza
    rcases List.mem_append.mp hz with hzp0 | hza'
    · exact hnsat0 z hzp0 hzb
    · exact absurd (List.mem_singleton.mp hza') hza
  · have hplen : p.length - 1 ≤ R := by dsimp only [p]; simp; omega
    have hplenR : ((p.length - 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hplen
    have hR_le : (R : ℝ) ≤ (9 * (10 : ℝ) ^ 9) / d ^ 7 + 1 := by
      dsimp only [R]; rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (9 * (10 : ℝ) ^ 9) / d ^ 7)]
    have hd7_pos : (0 : ℝ) < d ^ 7 := pow_pos hd0 7
    have hd7_le1 : d ^ 7 ≤ 1 := pow_le_one₀ (le_of_lt hd0) (le_of_lt hd1)
    have h1_le : (1 : ℝ) ≤ (10 : ℝ) ^ 9 / d ^ 7 := by
      rw [le_div_iff₀ hd7_pos]; linarith
    have hadd : (9 * (10 : ℝ) ^ 9) / d ^ 7 + (10 : ℝ) ^ 9 / d ^ 7 = (10 : ℝ) ^ 10 / d ^ 7 := by ring
    linarith

end BfsExpansion

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb
