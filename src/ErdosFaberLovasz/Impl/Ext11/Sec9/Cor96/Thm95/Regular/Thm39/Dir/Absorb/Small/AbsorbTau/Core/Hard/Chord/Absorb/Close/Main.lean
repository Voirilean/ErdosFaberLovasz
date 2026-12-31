import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb.Main

/-!
# Parent reduction for `EFL_HC_S9_ABSORB_CLOSE` (`HardChordCloseFromNonCyclicStatement`)

Combines:
- already-completed `Close.Slice.close_slice` (`EFL_HC_S9_CLOSE_SLICE`),
- `Close.PrefixBu.prefix_bu_build` (`EFL_HC_S9_CLOSE_PREFIX_BU`),
- `Close.PgBuild.pg_build` (`EFL_HC_S9_CLOSE_PG_BUILD`),
- `Close.PgAbsorb.pg_absorb` (`EFL_HC_S9_CLOSE_PG_ABSORB`),
- `Close.NoV0Absorb.no_v0_absorb` (`EFL_HC_S9_CLOSE_NO_V0_ABSORB`),
with zero `sorry`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

private lemma dOut_union_disjoint {V : Type} [DecidableEq V]
    {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    dOut (A ∪ B) v = dOut A v + dOut B v := by
  unfold dOut
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma dIn_union_disjoint {V : Type} [DecidableEq V]
    {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    dIn (A ∪ B) v = dIn A v + dIn B v := by
  unfold dIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma isV0Biregular_union {V : Type} [Fintype V] [DecidableEq V]
    {V0 : Finset V} {A B : Finset (V × V)} {r1 e1 r2 e2 : ℕ}
    (hdisj : Disjoint A B)
    (hA : IsV0Biregular V0 A r1 e1) (hB : IsV0Biregular V0 B r2 e2) :
    IsV0Biregular V0 (A ∪ B) (r1 + r2) (e1 + e2) := by
  constructor
  · intro v hv
    rw [dOut_union_disjoint hdisj, dIn_union_disjoint hdisj]
    exact ⟨by rw [(hA.1 v hv).1, (hB.1 v hv).1], by rw [(hA.1 v hv).2, (hB.1 v hv).2]⟩
  · intro v hv
    rw [dOut_union_disjoint hdisj, dIn_union_disjoint hdisj]
    exact ⟨by rw [(hA.2 v hv).1, (hB.2 v hv).1], by rw [(hA.2 v hv).2, (hB.2 v hv).2]⟩

private lemma hasDirHamiltonDecomposition_union {V : Type} [Fintype V] [DecidableEq V]
    {A B : Finset (V × V)} {a b : ℕ}
    (hdisj : Disjoint A B)
    (hA : HasDirHamiltonDecomposition A a) (hB : HasDirHamiltonDecomposition B b) :
    HasDirHamiltonDecomposition (A ∪ B) (a + b) := by
  rcases hA with ⟨CA, hCA_cyc, hCA_disj, hCA_un⟩
  rcases hB with ⟨CB, hCB_cyc, hCB_disj, hCB_un⟩
  let C : Fin (a + b) → Finset (V × V) := fun i =>
    if hi : i.1 < a then CA ⟨i.1, hi⟩ else CB ⟨i.1 - a, by omega⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i
    dsimp [C]
    split_ifs with hi
    · rcases hCA_cyc ⟨i.1, hi⟩ with ⟨hn, hsub, f, hf⟩
      exact ⟨hn, hsub.trans Finset.subset_union_left, f, hf⟩
    · rcases hCB_cyc ⟨i.1 - a, by omega⟩ with ⟨hn, hsub, f, hf⟩
      exact ⟨hn, hsub.trans Finset.subset_union_right, f, hf⟩
  · intro i j hij
    dsimp [C]
    by_cases hi : i.1 < a <;> by_cases hj : j.1 < a <;> simp only [hi, hj, ↓reduceDIte]
    · exact hCA_disj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
    · have h1 : CA ⟨i.1, hi⟩ ⊆ A := (hCA_cyc ⟨i.1, hi⟩).2.1
      have h2 : CB ⟨j.1 - a, by omega⟩ ⊆ B := (hCB_cyc ⟨j.1 - a, by omega⟩).2.1
      exact hdisj.mono h1 h2
    · have h1 : CB ⟨i.1 - a, by omega⟩ ⊆ B := (hCB_cyc ⟨i.1 - a, by omega⟩).2.1
      have h2 : CA ⟨j.1, hj⟩ ⊆ A := (hCA_cyc ⟨j.1, hj⟩).2.1
      exact hdisj.symm.mono h1 h2
    · exact hCB_disj ⟨i.1 - a, by omega⟩ ⟨j.1 - a, by omega⟩
        (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
  · ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      dsimp [C] at hi
      split_ifs at hi with hlt
      · left; rw [← hCA_un]; exact Finset.mem_biUnion.2 ⟨⟨i.1, hlt⟩, Finset.mem_univ _, hi⟩
      · right; rw [← hCB_un]; exact Finset.mem_biUnion.2 ⟨⟨i.1 - a, by omega⟩, Finset.mem_univ _, hi⟩
    · rintro (heA | heB)
      · rw [← hCA_un] at heA
        rcases Finset.mem_biUnion.1 heA with ⟨i, _, hi⟩
        refine ⟨⟨i.1, by omega⟩, ?_⟩
        simp [C, i.2, hi]
      · rw [← hCB_un] at heB
        rcases Finset.mem_biUnion.1 heB with ⟨j, _, hj⟩
        refine ⟨⟨a + j.1, by omega⟩, ?_⟩
        have hnot : ¬ (a + j.1 < a) := by omega
        simp [C, hnot, hj]

private lemma dOut_biUnion_fin_eq {V : Type} [DecidableEq V] {r : ℕ}
    (E : Fin r → Finset (V × V))
    (hdisj : ∀ j1 j2 : Fin r, j1 ≠ j2 → Disjoint (E j1) (E j2)) (v : V) :
    dOut (Finset.univ.biUnion E) v = ∑ j : Fin r, dOut (E j) v := by
  unfold dOut
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  intro j1 _ j2 _ hj
  exact (hdisj j1 j2 hj).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma dIn_biUnion_fin_eq {V : Type} [DecidableEq V] {r : ℕ}
    (E : Fin r → Finset (V × V))
    (hdisj : ∀ j1 j2 : Fin r, j1 ≠ j2 → Disjoint (E j1) (E j2)) (v : V) :
    dIn (Finset.univ.biUnion E) v = ∑ j : Fin r, dIn (E j) v := by
  unfold dIn
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  intro j1 _ j2 _ hj
  exact (hdisj j1 j2 hj).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma dOut_zero_of_noV0 {V : Type} [DecidableEq V]
    {V0 : Finset V} {A : Finset (V × V)}
    (hno : ∀ a ∈ A, a.1 ∉ V0 ∧ a.2 ∉ V0) {v : V} (hv : v ∈ V0) :
    dOut A v = 0 ∧ dIn A v = 0 := by
  constructor
  · unfold dOut; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha heq; exact (hno a ha).1 (heq ▸ hv)
  · unfold dIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha heq; exact (hno a ha).2 (heq ▸ hv)

private lemma ca_chord_biregular {V : Type} [Fintype V] [DecidableEq V]
    {L : ℕ} (hL : 0 < L) {m : ℕ} {d η γ : ℝ} {n : ℕ}
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {ν : ℝ} {ℓ0 : ℕ}
    {U : IsUniversalWalk hL R (ν / 2) ℓ0} {rE : ℕ}
    (C : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    {Bc : Finset (V × V)} {rCA : ℕ}
    (hBc : GoodCyclicSliceCert hL m d η γ n D V0 Vc R ν ℓ0 U rE C Bc rCA)
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i)) :
    IsV0Biregular V0 (Bc ∪ (C.Be ∪ C.Bq ∪ C.Bu)) rCA rE := by
  let Bnc := C.Be ∪ C.Bq ∪ C.Bu
  have hBc_noV0 : ∀ a ∈ Bc, a.1 ∉ V0 ∧ a.2 ∉ V0 := by
    intro a ha
    rcases hBc.hBc_cyclic a.1 a.2 ha with ⟨i, hi1, hi2⟩
    exact ⟨fun h => Finset.disjoint_left.1 (hV0_disj i) h hi1,
      fun h => Finset.disjoint_left.1 (hV0_disj (cycSucc hL i)) h hi2⟩
  constructor
  · intro v hv
    have hdeg := hBc.hBc_deg v hv
    have hnon := C.hnoncyc_deg v hv
    have hle_out : dOut Bnc v ≤ rCA := le_trans hnon.1 (by have := hBc.hrCA_ge; omega)
    have hle_in : dIn Bnc v ≤ rCA := le_trans hnon.2 (by have := hBc.hrCA_ge; omega)
    rw [dOut_union_disjoint hBc.hBc_disj, dIn_union_disjoint hBc.hBc_disj, hdeg.1, hdeg.2]
    exact ⟨Nat.sub_add_cancel hle_out, Nat.sub_add_cancel hle_in⟩
  · intro v hv
    have hBc0 := dOut_zero_of_noV0 hBc_noV0 hv
    have hBq0 := dOut_zero_of_noV0 C.hBq_noV0 hv
    have hBu0 := dOut_zero_of_noV0 C.hBu_noV0 hv
    have hBe_out : dOut C.Be v = rE := by
      rw [C.hBe_eq, dOut_biUnion_fin_eq C.E C.hE_disj]
      calc ∑ j : Fin rE, dOut (C.E j) v = ∑ _j : Fin rE, 1 :=
            Finset.sum_congr rfl fun j _ => (C.hE_full j).out_one v hv
        _ = rE := by simp
    have hBe_in : dIn C.Be v = rE := by
      rw [C.hBe_eq, dIn_biUnion_fin_eq C.E C.hE_disj]
      calc ∑ j : Fin rE, dIn (C.E j) v = ∑ _j : Fin rE, 1 :=
            Finset.sum_congr rfl fun j _ => (C.hE_full j).in_one v hv
        _ = rE := by simp
    have hdisj_eq_u : Disjoint (C.Be ∪ C.Bq) C.Bu :=
      Finset.disjoint_union_left.2 ⟨C.hdisj_e_u, C.hdisj_q_u⟩
    rw [dOut_union_disjoint hBc.hBc_disj, dIn_union_disjoint hBc.hBc_disj]
    rw [dOut_union_disjoint hdisj_eq_u, dIn_union_disjoint hdisj_eq_u]
    rw [dOut_union_disjoint C.hdisj_e_q, dIn_union_disjoint C.hdisj_e_q]
    omega

private def prefixCleanBuCert_self {V : Type} [Fintype V] [DecidableEq V]
    {L : ℕ} {hL : 0 < L} {m : ℕ} {d η ν γ : ℝ} {n : ℕ}
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {ℓ0 : ℕ}
    {U : IsUniversalWalk hL R (ν / 2) ℓ0} {rE : ℕ}
    {C C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE} {b0 : ℕ}
    (PB : PrefixCleanBuCert hL m d η ν γ n D V0 Vc R ℓ0 U rE C C' b0) :
    PrefixCleanBuCert hL m d η ν γ n D V0 Vc R ℓ0 U rE C' C' b0 :=
  { hE_eq := rfl
    hQ_eq := rfl
    hBe_eq := rfl
    hBq_eq := rfl
    hNu_eq := PB.hNu_eq
    hb0_ge := PB.hb0_ge
    hb0_le := PB.hb0_le
    hlayer_vdisj := PB.hlayer_vdisj
    hBu_deg_tight := PB.hBu_deg_tight
    hlayer_vc_card := PB.hlayer_vc_card
    stepArcs := PB.stepArcs
    hstep_card := PB.hstep_card
    hstep_clusters := PB.hstep_clusters
    hstep_disj := PB.hstep_disj
    hstep_layer_eq := PB.hstep_layer_eq
    hstep_Bu_eq := PB.hstep_Bu_eq
    hstep_pair := PB.hstep_pair
    hstep_T_out := PB.hstep_T_out
    hstep_T_in := PB.hstep_T_in }

private lemma closeV3_params_pos {δ0 d η ν : ℝ} {L1 : ℕ}
    (hδ00 : 0 < δ0) (hd0 : 0 < d) (hη0 : 0 < η) (hηδ : η ≤ δ0 / 4) (hν0 : 0 < ν)
    (hL1 : 0 < L1) :
    0 < closeV3EtaChord d η ν ∧
    closeV3EtaChord d η ν ≤ η / 2 ∧
    closeV3EtaChord d η ν ≤ δ0 / 4 ∧
    0 < closeV3RhoE δ0 d η ν ∧
    closeV3RhoE δ0 d η ν ≤ δ0 / 4 ∧
    0 < closeV3RhoPG δ0 d η ν L1 ∧
    closeV3RhoPG δ0 d η ν L1 ≤ η / 4 ∧
    0 < closeV3GammaMax δ0 d η ν L1 ∧
    closeV3GammaMax δ0 d η ν L1 ≤ δ0 / 2 ∧
    closeV3GammaMax δ0 d η ν L1 ≤ closeGammaMax δ0 d (closeV3EtaChord d η ν) L1 := by
  have hL1R : (0 : ℝ) < (L1 : ℝ) := Nat.cast_pos.2 hL1
  have hηc_pos : 0 < closeV3EtaChord d η ν := by
    unfold closeV3EtaChord; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hηc_half : closeV3EtaChord d η ν ≤ η / 2 := min_le_left _ _
  have hηc_δ : closeV3EtaChord d η ν ≤ δ0 / 4 := by linarith
  have hρCA_pos : 0 < closeRhoCA d (closeV3EtaChord d η ν) := by
    unfold closeRhoCA; exact lt_min (by positivity) (by positivity)
  have hα0_pos : 0 < closeAlpha0 d (closeV3EtaChord d η ν) := by unfold closeAlpha0; positivity
  have hτ0_pos : 0 < closeTau0 d (closeV3EtaChord d η ν) := by unfold closeTau0; positivity
  have hν0_pos : 0 < closeNu0 d (closeV3EtaChord d η ν) := by
    unfold closeNu0; exact lt_min (by positivity) (by positivity)
  have hρE_pos : 0 < closeV3RhoE δ0 d η ν := by
    unfold closeV3RhoE closeRhoE
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hρE_δ : closeV3RhoE δ0 d η ν ≤ δ0 / 4 := min_le_left _ _
  have hρPG_pos : 0 < closeV3RhoPG δ0 d η ν L1 := by
    unfold closeV3RhoPG
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have hρPG_η4 : closeV3RhoPG δ0 d η ν L1 ≤ η / 4 := min_le_left _ _
  have hηPE_pos : 0 < closeV3EtaPE δ0 d η ν L1 := by unfold closeV3EtaPE; positivity
  have hdR_pos : 0 < closeV3DR δ0 d η ν L1 := by unfold closeV3DR; positivity
  have hsPE_pos : (0 : ℝ) < (closeV3SPE ν : ℝ) := by
    unfold closeV3SPE; positivity
  have hρCAPE_pos : 0 < closeRhoCA (d / 2) (closeV3EtaPE δ0 d η ν L1) := by
    unfold closeRhoCA; exact lt_min (by positivity) (by positivity)
  have hαPE_pos : 0 < closeAlpha0 (d / 2) (closeV3EtaPE δ0 d η ν L1) := by
    unfold closeAlpha0; positivity
  have hγc_pos : 0 < closeGammaMax δ0 d (closeV3EtaChord d η ν) L1 := by
    unfold closeGammaMax; exact lt_min (by positivity) (by positivity)
  have hγmax_pos : 0 < closeV3GammaMax δ0 d η ν L1 := by
    unfold closeV3GammaMax
    exact lt_min hγc_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hγmax_le_c : closeV3GammaMax δ0 d η ν L1 ≤ closeGammaMax δ0 d (closeV3EtaChord d η ν) L1 :=
    min_le_left _ _
  have hγmax_δ : closeV3GammaMax δ0 d η ν L1 ≤ δ0 / 2 :=
    le_trans hγmax_le_c (min_le_left _ _)
  exact ⟨hηc_pos, hηc_half, hηc_δ, hρE_pos, hρE_δ, hρPG_pos, hρPG_η4,
    hγmax_pos, hγmax_δ, hγmax_le_c⟩

set_option maxHeartbeats 800000 in
theorem hard_chord_close_from_noncyc : HardChordCloseFromNonCyclicStatement := by
  intro hCB α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  obtain ⟨L0_sl, hL0_sl7, ε0_sl, hε0_sl0, hε0_sl1, hε0_slδ, hSlice⟩ :=
    Slice.close_slice α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  obtain ⟨L0_pb, hL0_pb7, ε0_pb, hε0_pb0, hε0_pb1, hε0_pbδ, hPrefixBu⟩ :=
    PrefixBu.prefix_bu_build α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  obtain ⟨L0_pgb, hL0_pgb7, ε0_pgb, hε0_pgb0, hε0_pgb1, hε0_pgbδ, hPgBuild⟩ :=
    PgBuild.pg_build α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  obtain ⟨L0_pga, hL0_pga7, ε0_pga, hε0_pga0, hε0_pga1, hε0_pgaδ, hPgAbsorb⟩ :=
    PgAbsorb.pg_absorb hCB α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  obtain ⟨L0_nv, hL0_nv7, ε0_nv, hε0_nv0, hε0_nv1, hε0_nvδ, hNoV0⟩ :=
    NoV0Absorb.no_v0_absorb α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  let L0 : ℕ := max L0_sl (max L0_pb (max L0_pgb (max L0_pga L0_nv)))
  have hL0_7 : 7 ≤ L0 := le_trans hL0_sl7 (le_max_left _ _)
  let ε0 : ℝ := min ε0_sl (min ε0_pb (min ε0_pgb (min ε0_pga ε0_nv)))
  have hε0_pos : 0 < ε0 :=
    lt_min hε0_sl0 (lt_min hε0_pb0 (lt_min hε0_pgb0 (lt_min hε0_pga0 hε0_nv0)))
  have hε0_lt1 : ε0 < 1 := lt_of_le_of_lt (min_le_left _ _) hε0_sl1
  have hε0_δ : ε0 ≤ δ0 / 4 := le_trans (min_le_left _ _) hε0_slδ
  refine ⟨L0, hL0_7, ε0, hε0_pos, hε0_lt1, hε0_δ, ?_⟩
  intro L1 hL0L1 η hη0 hηδ
  have hL1_pos : 0 < L1 := by omega
  obtain ⟨hηc_pos, hηc_half, hηc_δ, hρE_pos, hρE_δ, hρPG_pos, hρPG_η4,
      hγmax_pos, hγmax_δ, hγmax_le_c⟩ :=
    closeV3_params_pos hδ00 hd0 hη0 hηδ hν0 hL1_pos
  have hL0_sl_L1 : L0_sl ≤ L1 := le_trans (le_max_left _ _) hL0L1
  have hL0_pb_L1 : L0_pb ≤ L1 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL0L1
  have hL0_pgb_L1 : L0_pgb ≤ L1 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL0L1
  have hL0_pga_L1 : L0_pga ≤ L1 :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL0L1
  have hL0_nv_L1 : L0_nv ≤ L1 :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL0L1
  obtain ⟨n0_sl, hn0_sl3, hSlice_n⟩ := hSlice L1 hL0_sl_L1 (closeV3EtaChord d η ν) hηc_pos hηc_δ
  obtain ⟨n0_pb, hn0_pb3, hPrefixBu_n⟩ := hPrefixBu L1 hL0_pb_L1 η hη0 hηδ
  obtain ⟨n0_pgb, hn0_pgb3, hPgBuild_n⟩ := hPgBuild L1 hL0_pgb_L1 η hη0 hηδ
  obtain ⟨n0_pga, hn0_pga3, hPgAbsorb_n⟩ := hPgAbsorb L1 hL0_pga_L1 η hη0 hηδ
  obtain ⟨n0_nv, hn0_nv3, hNoV0_n⟩ := hNoV0 L1 hL0_nv_L1 η hη0 hηδ
  let n0 : ℕ := max n0_sl (max n0_pb (max n0_pgb (max n0_pga n0_nv)))
  have hn0_3 : 3 ≤ n0 := le_trans hn0_sl3 (le_max_left _ _)
  refine ⟨closeV3RhoE δ0 d η ν, hρE_pos, hρE_δ,
    closeV3GammaMax δ0 d η ν L1, hγmax_pos, hγmax_δ, n0, hn0_3, ?_⟩
  intro n hn0 V _ _ hVcard D hD_loop hD_exp r hrα hD_reg ε hε0 hεle
    V0 L m Vc R hL0L hLL1 hsetup hm4 hrδ γ hγ0 hγle rE ℓ0 U hrE_ge hrE_le C
  have hε_sl : ε ≤ ε0_sl := le_trans hεle (min_le_left _ _)
  have hε_pb : ε ≤ ε0_pb := le_trans hεle (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_pgb : ε ≤ ε0_pgb :=
    le_trans hεle (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_pga : ε ≤ ε0_pga :=
    le_trans hεle (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hε_nv : ε ≤ ε0_nv :=
    le_trans hεle (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hn_sl : n0_sl ≤ n := le_trans (le_max_left _ _) hn0
  have hn_pb : n0_pb ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn0
  have hn_pgb : n0_pgb ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn0
  have hn_pga : n0_pga ≤ n :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn0
  have hn_nv : n0_nv ≤ n :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn0
  have hL_sl : L0_sl ≤ L := le_trans (le_max_left _ _) hL0L
  have hL_pb : L0_pb ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL0L
  have hL_pgb : L0_pgb ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL0L
  have hL_pga : L0_pga ≤ L :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL0L
  have hL_nv : L0_nv ≤ L :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL0L
  -- Step 1: replace C.Bu by a well-spread prefix-layered chord-bundle pool C'.Bu.
  obtain ⟨C', b0, ⟨PB⟩⟩ :=
    hPrefixBu_n n hn_pb hVcard D hD_loop hD_exp r hrα hD_reg ε hε0 hε_pb
      V0 L m Vc R hL_pb hLL1 hsetup hm4 hrδ γ hγ0 hγle rE ℓ0 U hrE_ge hrE_le C
  -- Step 2: construct the complementing pure cyclic slice Bc for C' via completed Close.Slice.
  have hγ_sl : γ ≤ closeGammaMax δ0 d (closeV3EtaChord d η ν) L1 := le_trans hγle hγmax_le_c
  obtain ⟨Bc, rCA_chord, hBc⟩ :=
    hSlice_n n hn_sl hVcard D hD_loop hD_exp r hrα hD_reg ε hε0 hε_sl
      V0 L m Vc R hL_sl hLL1 hsetup hm4 hrδ γ hγ0 hγ_sl rE ℓ0 U hrE_ge hrE_le C'
  let Bnc' := C'.Be ∪ C'.Bq ∪ C'.Bu
  let CA_chord := Bc ∪ Bnc'
  have hBnc'_sub : Bnc' ⊆ D :=
    Finset.union_subset (Finset.union_subset C'.hBe_sub C'.hBq_sub) C'.hBu_sub
  have hCA_chord_sub : CA_chord ⊆ D := Finset.union_subset hBc.hBc_sub hBnc'_sub
  have hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i) := hsetup.2.2.2.1
  have hCA_chord_bireg : IsV0Biregular V0 CA_chord rCA_chord rE :=
    ca_chord_biregular (by omega : 0 < L) C' hBc hV0_disj
  have hCA_chord_deg : ∀ v : V,
      (dOut CA_chord v : ℝ) ≤ closeV3EtaChord d η ν * (m : ℝ) ∧
      (dIn CA_chord v : ℝ) ≤ closeV3EtaChord d η ν * (m : ℝ) := by
    intro v
    by_cases hv : v ∈ V0
    · have h1 := hCA_chord_bireg.2 v hv
      have hrE_le_rCA : (rE : ℝ) ≤ (rCA_chord : ℝ) := by
        exact_mod_cast (by have := hBc.hrCA_ge; omega : rE ≤ rCA_chord)
      exact ⟨by rw [h1.1]; exact le_trans hrE_le_rCA hBc.hrCA_le,
        by rw [h1.2]; exact le_trans hrE_le_rCA hBc.hrCA_le⟩
    · have h1 := hCA_chord_bireg.1 v hv
      exact ⟨by rw [h1.1]; exact hBc.hrCA_le, by rw [h1.2]; exact hBc.hrCA_le⟩
  -- Step 3: branch on r_max = ⌊γ n⌋.
  let r_max : ℕ := Nat.floor (γ * (n : ℝ))
  by_cases hrmax0 : r_max = 0
  · -- Vacuous case: γ n < 1, so no k ≥ 1 satisfies k ≤ γ n.
    refine ⟨CA_chord, rCA_chord, rCA_chord - rE, hCA_chord_sub,
      by have := hBc.hrCA_ge; omega, Nat.sub_le _ _,
      le_trans hBc.hrCA_le (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)),
      by
        have hsub : rCA_chord - (rCA_chord - rE) = rE := by have := hBc.hrCA_ge; omega
        rw [hsub]; exact hCA_chord_bireg, ?_⟩
    intro k hk1 hkγ
    have hle_fl : k ≤ r_max := Nat.le_floor hkγ
    omega
  · -- Non-vacuous case: 1 ≤ r_max ≤ γ_max * n.
    have hrmax_ge1 : 1 ≤ r_max := Nat.pos_of_ne_zero hrmax0
    have hrmax_le_γn : (r_max : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (by positivity)
    have hrmax_le_max : (r_max : ℝ) ≤ closeV3GammaMax δ0 d η ν L1 * (n : ℝ) :=
      le_trans hrmax_le_γn (mul_le_mul_of_nonneg_right hγle (Nat.cast_nonneg n))
    -- Step 4: build the preprocessing graph PG ⊆ D \ CA_chord.
    obtain ⟨PGc⟩ :=
      hPgBuild_n n hn_pgb hVcard D hD_loop hD_exp r hrα hD_reg ε hε0 hε_pgb
        V0 L m Vc R hL_pgb hLL1 hsetup hm4 hrδ CA_chord hCA_chord_sub hCA_chord_deg
        r_max hrmax_ge1 hrmax_le_max
    let CA := PGc.PG ∪ CA_chord
    let rCA := rCA_chord + PGc.rPG
    let k_left := PGc.rPG - r_max * (closeV3SPE ν - 1)
    let d1 := (rCA_chord - rE) + k_left
    have hrE_lt : rE + 1 ≤ rCA_chord := hBc.hrCA_ge
    have hrmax_le : r_max * (closeV3SPE ν - 1) ≤ PGc.rPG := PGc.hrmax_le_rPG
    have hd1_ge1 : 1 ≤ d1 := by omega
    have hd1_le : d1 ≤ rCA := by omega
    have hrCA_le_η : (rCA : ℝ) ≤ η * (m : ℝ) := by
      have h1 : (rCA_chord : ℝ) ≤ (η / 2) * (m : ℝ) :=
        le_trans hBc.hrCA_le (mul_le_mul_of_nonneg_right hηc_half (Nat.cast_nonneg m))
      have h2 : (PGc.rPG : ℝ) ≤ (η / 4) * (m : ℝ) :=
        le_trans PGc.hrPG_le (mul_le_mul_of_nonneg_right hρPG_η4 (Nat.cast_nonneg m))
      have hcast : (rCA : ℝ) = (rCA_chord : ℝ) + (PGc.rPG : ℝ) := by exact_mod_cast rfl
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hCA_bireg : IsV0Biregular V0 CA rCA (rCA - d1) := by
      have h1 := isV0Biregular_union PGc.hPG_disj PGc.hPG_bireg hCA_chord_bireg
      have hrm : PGc.rPG + rCA_chord = rCA := by omega
      have hre : r_max * (closeV3SPE ν - 1) + rE = rCA - d1 := by omega
      rwa [hrm, hre] at h1
    refine ⟨CA, rCA, d1, Finset.union_subset PGc.hPG_sub hCA_chord_sub,
      hd1_ge1, hd1_le, hrCA_le_η, hCA_bireg, ?_⟩
    intro k hk1 hkγ H hH_sub hH_disj hH_reg hH_noV0
    have hk_le_rmax : k ≤ r_max := Nat.le_floor hkγ
    -- Step 5: preprocess H using PG to isolate V0 and leave k_left-regular H_left ⊆ PG.
    obtain ⟨H_left, hHl_sub, hHl_V0, hHl_main, hPG_decomp⟩ :=
      hPgAbsorb_n n hn_pga hVcard D hD_loop hD_exp r hrα hD_reg ε hε0 hε_pga
        V0 L m Vc R hL_pga hLL1 hsetup hm4 hrδ CA_chord hCA_chord_sub hCA_chord_deg
        r_max hrmax_ge1 hrmax_le_max PGc k hk1 hk_le_rmax H hH_sub hH_disj hH_reg hH_noV0
    -- Step 6: absorb V0-isolated H_left into CA_chord via prefix CleanBu + Close.Ham.
    have hkleft_le : (k_left : ℝ) ≤ closeV3RhoPG δ0 d η ν L1 * (m : ℝ) := by
      have hnat : k_left ≤ PGc.rPG := Nat.sub_le _ _
      exact le_trans (by exact_mod_cast hnat) PGc.hrPG_le
    have hHl_sub_D : H_left ⊆ D := hHl_sub.trans PGc.hPG_sub
    have hHl_disj_CAc : Disjoint H_left CA_chord := PGc.hPG_disj.mono_left hHl_sub
    obtain ⟨H1, hH1_sub_Bc, hH1_cyc, hCAc_decomp⟩ :=
      hNoV0_n n hn_nv hVcard D hD_loop hD_exp r hrα hD_reg ε hε0 hε_nv
        V0 L m Vc R hL_nv hLL1 hsetup hm4 hrδ γ hγ0 hγle rE ℓ0 U hrE_ge hrE_le
        C' b0 (prefixCleanBuCert_self PB) Bc rCA_chord hBc k_left hkleft_le H_left
        hHl_sub_D hHl_disj_CAc hHl_V0 hHl_main
    -- Step 7: combine the two edge-disjoint Hamilton decompositions.
    have hH1_sub_CAc : H1 ⊆ CA_chord := hH1_sub_Bc.trans Finset.subset_union_left
    have hH1_sub_CA : H1 ⊆ CA := hH1_sub_CAc.trans Finset.subset_union_right
    have hdisj_parts : Disjoint ((PGc.PG \ H_left) ∪ H) ((CA_chord \ H1) ∪ H_left) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact PGc.hPG_disj.mono Finset.sdiff_subset Finset.sdiff_subset
      · exact disjoint_sdiff_self_left
      · exact (Finset.disjoint_union_right.1 hH_disj).2.mono_right Finset.sdiff_subset
      · exact (Finset.disjoint_union_right.1 hH_disj).1.mono_right hHl_sub
    have hunion_eq :
        ((PGc.PG \ H_left) ∪ H) ∪ ((CA_chord \ H1) ∪ H_left) = (CA \ H1) ∪ H := by
      have hPG_H1 : Disjoint PGc.PG H1 := PGc.hPG_disj.mono_right hH1_sub_CAc
      ext a
      simp only [Finset.mem_union, Finset.mem_sdiff, CA]
      constructor
      · rintro ((⟨haPG, _⟩ | haH) | (⟨haCAc, haH1⟩ | haHl))
        · left; exact ⟨Or.inl haPG, fun h => Finset.disjoint_left.1 hPG_H1 haPG h⟩
        · exact Or.inr haH
        · exact Or.inl ⟨Or.inr haCAc, haH1⟩
        · have haPG := hHl_sub haHl
          exact Or.inl ⟨Or.inl haPG, fun h => Finset.disjoint_left.1 hPG_H1 haPG h⟩
      · rintro (⟨haPG | haCAc, haH1⟩ | haH)
        · by_cases haHl : a ∈ H_left
          · exact Or.inr (Or.inr haHl)
          · exact Or.inl (Or.inl ⟨haPG, haHl⟩)
        · exact Or.inr (Or.inl ⟨haCAc, haH1⟩)
        · exact Or.inl (Or.inr haH)
    have hcount_eq : (r_max * (closeV3SPE ν - 1) + k) + rE = rCA - d1 + k := by omega
    have hdecomp := hasDirHamiltonDecomposition_union hdisj_parts hPG_decomp hCAc_decomp
    rw [hunion_eq, hcount_eq] at hdecomp
    exact ⟨H1, hH1_sub_CA, hH1_cyc, hdecomp⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close
