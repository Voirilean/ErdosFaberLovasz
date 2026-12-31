import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb.MidStyleBalance

/-!
# Sequential balancing of all layers and final `H_left` assembly

Separates the `N_tot`-layer sequential induction (`balance_all_layers`) and final
leftover extraction (`assemble_hleft`) from `Main.lean` so every module stays compact
and fast to typecheck.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

section BalanceAll

theorem balance_all_layers {V : Type} [Fintype V] [DecidableEq V]
    {L m sPE N_tot : ℕ} (hL : 0 < L) (hm : 200 ≤ m) (hsPE : 0 < sPE)
    {ν dR d : ℝ} (hν : 0 < ν) (hdR : 0 < dR) (hd : 0 < d)
    {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hV_cov : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i)
    (sty : StylePartition (m := m) (K := 50) Vc)
    {R : Finset (Fin L × Fin L)} (hR_loop : IsLooplessDigraph R)
    (hcs : ∀ a b : Fin L, ∀ W : Finset (Fin L), (W.card : ℝ) ≤ (ν / 8) * (L : ℝ) →
      ∃ (t : ℕ) (v : Fin (t + 1) → Fin L),
        IsChordSequence hL R a b t v ∧ (t : ℝ) ≤ 6 / ν ∧
        (∀ j : Fin (t + 1), 1 ≤ j.1 → j.1 < t → v j ∉ W ∧ cycPred hL (v j) ∉ W))
    {BrPE : Finset (V × V)}
    (hBr_dense : ∀ p ∈ R, ∀ X Y : Finset V, X ⊆ Vc p.1 → Y ⊆ Vc p.2 →
      (m : ℝ) / 5 ≤ (X.card : ℝ) → (m : ℝ) / 5 ≤ (Y.card : ℝ) →
      (dR * d / 4) * (X.card : ℝ) * (Y.card : ℝ) ≤ (pairArcCard BrPE X Y : ℝ))
    (hN_lt : (N_tot : ℝ) < (dR * d / 20) * (m : ℝ))
    (hsPE_bound : (16800 : ℝ) / (ν * (sPE : ℝ)) ≤ ν / 8)
    (hm_mid : 12 / ν + 33 ≤ (15 / 100 : ℝ) * (m : ℝ))
    (Q : Fin N_tot → Finset (V × V))
    (hQ_disj_Br : ∀ j, Disjoint (Q j) BrPE)
    (hQ_acyc : ∀ j, NoClosedCycle (Q j))
    (hQ_V0 : ∀ j, ∀ v ∈ V0, dOut (Q j) v = 1 ∧ dIn (Q j) v = 1)
    (hQ_deg : ∀ j, ∀ v ∉ V0, dOut (Q j) v ≤ 1 ∧ dIn (Q j) v ≤ 1)
    (hQ_card : ∀ j, ((Q j).card : ℝ) ≤ 7 * (L : ℝ) * (m : ℝ) / (sPE : ℝ))
    (hQ_sty : ∀ j, ∃ J : Finset (Fin 50), J.card ≤ 3 ∧
      ∀ a ∈ Q j,
        (a.1 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.1 ∈ sty.style c b) ∧
        (a.2 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.2 ∈ sty.style c b)) :
    ∃ (M_br : Fin N_tot → Finset (V × V)) (Jf : Fin N_tot → Finset (Fin 50)),
      (∀ j, M_br j ⊆ BrPE) ∧
      (∀ j1 j2, j1 ≠ j2 → Disjoint (M_br j1) (M_br j2)) ∧
      (∀ j, NoClosedCycle (Q j ∪ M_br j)) ∧
      (∀ j, ∀ v ∈ V0, dOut (Q j ∪ M_br j) v = 1 ∧ dIn (Q j ∪ M_br j) v = 1) ∧
      (∀ j, ∀ v ∉ V0, dOut (Q j ∪ M_br j) v ≤ 1 ∧ dIn (Q j ∪ M_br j) v ≤ 1) ∧
      (∀ j, ∀ c : Fin L, clusterOut Vc (Q j ∪ M_br j) c = clusterIn Vc (Q j ∪ M_br j) (cycSucc hL c)) ∧
      (∀ j, 21 ≤ (Jf j).card) ∧
      (∀ j, ∀ c : Fin L, ∀ b ∈ Jf j, ∀ w ∈ sty.style c b,
        dOut (Q j ∪ M_br j) w = 0 ∧ dIn (Q j ∪ M_br j) w = 0) := by
  have hind : ∀ s : ℕ, (hs : s ≤ N_tot) →
      ∃ (M_br : Fin s → Finset (V × V)) (Jf : Fin s → Finset (Fin 50)),
        (∀ j : Fin s, M_br j ⊆ BrPE) ∧
        (∀ j1 j2 : Fin s, j1 ≠ j2 → Disjoint (M_br j1) (M_br j2)) ∧
        (∀ j : Fin s, ∀ v : V, dOut (M_br j) v + dIn (M_br j) v ≤ 1) ∧
        (∀ j : Fin s, NoClosedCycle (Q ⟨j.1, by omega⟩ ∪ M_br j)) ∧
        (∀ j : Fin s, ∀ v ∈ V0, dOut (Q ⟨j.1, by omega⟩ ∪ M_br j) v = 1 ∧ dIn (Q ⟨j.1, by omega⟩ ∪ M_br j) v = 1) ∧
        (∀ j : Fin s, ∀ v ∉ V0, dOut (Q ⟨j.1, by omega⟩ ∪ M_br j) v ≤ 1 ∧ dIn (Q ⟨j.1, by omega⟩ ∪ M_br j) v ≤ 1) ∧
        (∀ j : Fin s, ∀ c : Fin L, clusterOut Vc (Q ⟨j.1, by omega⟩ ∪ M_br j) c =
          clusterIn Vc (Q ⟨j.1, by omega⟩ ∪ M_br j) (cycSucc hL c)) ∧
        (∀ j : Fin s, 21 ≤ (Jf j).card) ∧
        (∀ j : Fin s, ∀ c : Fin L, ∀ b ∈ Jf j, ∀ w ∈ sty.style c b,
          dOut (Q ⟨j.1, by omega⟩ ∪ M_br j) w = 0 ∧ dIn (Q ⟨j.1, by omega⟩ ∪ M_br j) w = 0) := by
    intro s
    induction s with
    | zero =>
      exact fun _ => ⟨Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ s ih =>
      intro hs
      obtain ⟨M_br, Jf, hM_sub, hM_disj, hM_deg, hP_acyc, hP_V0, hP_deg, hP_bal, hJf_c, hJf_i⟩ := ih (by omega)
      set U_br : Finset (V × V) := Finset.univ.biUnion M_br
      have hU_out : ∀ v : V, dOut U_br v ≤ N_tot := fun v => by
        rw [dOut_biUnion_disj _ _ (fun i _ j _ hij => hM_disj i j hij)]
        calc ∑ j : Fin s, dOut (M_br j) v ≤ ∑ _j : Fin s, 1 := Finset.sum_le_sum (fun j _ => by have := hM_deg j v; omega)
          _ = s := by simp
          _ ≤ N_tot := by omega
      let js : Fin N_tot := ⟨s, by omega⟩
      obtain ⟨J, hJ_c, hJ_s⟩ := hQ_sty js
      obtain ⟨Ms, Jfs, hMs_sub, _, hMs_deg, hPs_acyc, hPs_V0, hPs_deg, hPs_bal, hJfs_c, hJfs_i⟩ :=
        balance_single_layer hL hm hsPE hν hdR hd hVc_disj hV0_disj hV_cov sty
          hR_loop hcs hBr_dense hU_out hN_lt hsPE_bound hm_mid (hQ_disj_Br js)
          (hQ_acyc js) (hQ_V0 js) (hQ_deg js) (hQ_card js) J hJ_c hJ_s
      let M_br' : Fin (s + 1) → Finset (V × V) := fun j => if h : j.1 < s then M_br ⟨j.1, h⟩ else Ms
      let Jf' : Fin (s + 1) → Finset (Fin 50) := fun j => if h : j.1 < s then Jf ⟨j.1, h⟩ else Jfs
      have hMs_disj_U : Disjoint U_br Ms := Finset.disjoint_left.mpr (fun p hpU hpMs =>
        (Finset.mem_sdiff.mp (hMs_sub hpMs)).2 hpU)
      refine ⟨M_br', Jf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; dsimp only [M_br']; split_ifs with h
        · exact hM_sub ⟨j.1, h⟩
        · exact hMs_sub.trans Finset.sdiff_subset
      · intro j1 j2 hne; dsimp only [M_br']; split_ifs with h1 h2 h2
        · exact hM_disj _ _ (fun h => hne (Fin.ext (congrArg (Fin.val : Fin s → ℕ) h)))
        · exact hMs_disj_U.mono_left (Finset.subset_biUnion_of_mem M_br (Finset.mem_univ (⟨j1.1, h1⟩ : Fin s)))
        · exact (hMs_disj_U.mono_left (Finset.subset_biUnion_of_mem M_br (Finset.mem_univ (⟨j2.1, h2⟩ : Fin s)))).symm
        · exact absurd (Fin.ext (by omega : j1.1 = j2.1)) hne
      · intro j; dsimp only [M_br']; split_ifs with h
        · exact hM_deg ⟨j.1, h⟩
        · exact hMs_deg
      · intro j; dsimp only [M_br']; split_ifs with h
        · exact hP_acyc ⟨j.1, h⟩
        · have hj : (⟨j.1, by omega⟩ : Fin N_tot) = js := Fin.ext (by dsimp [js]; omega)
          rw [hj]; exact hPs_acyc
      · intro j; dsimp only [M_br']; split_ifs with h
        · exact hP_V0 ⟨j.1, h⟩
        · have hj : (⟨j.1, by omega⟩ : Fin N_tot) = js := Fin.ext (by dsimp [js]; omega)
          rw [hj]; exact hPs_V0
      · intro j; dsimp only [M_br']; split_ifs with h
        · exact hP_deg ⟨j.1, h⟩
        · have hj : (⟨j.1, by omega⟩ : Fin N_tot) = js := Fin.ext (by dsimp [js]; omega)
          rw [hj]; exact hPs_deg
      · intro j; dsimp only [M_br']; split_ifs with h
        · exact hP_bal ⟨j.1, h⟩
        · have hj : (⟨j.1, by omega⟩ : Fin N_tot) = js := Fin.ext (by dsimp [js]; omega)
          rw [hj]; exact hPs_bal
      · intro j; dsimp only [Jf']; split_ifs with h
        · exact hJf_c ⟨j.1, h⟩
        · exact hJfs_c
      · intro j; dsimp only [M_br', Jf']; split_ifs with h
        · exact hJf_i ⟨j.1, h⟩
        · have hj : (⟨j.1, by omega⟩ : Fin N_tot) = js := Fin.ext (by dsimp [js]; omega)
          rw [hj]; exact hJfs_i
  obtain ⟨M_br, Jf, h1, h2, _, h4, h5, h6, h7, h8, h9⟩ := hind N_tot le_rfl
  exact ⟨M_br, Jf, h1, h2, fun j => by simpa [Fin.eta] using h4 j,
    fun j => by simpa [Fin.eta] using h5 j, fun j => by simpa [Fin.eta] using h6 j,
    fun j => by simpa [Fin.eta] using h7 j, h8, fun j => by simpa [Fin.eta] using h9 j⟩

theorem assemble_hleft {V : Type} [Fintype V] [DecidableEq V]
    {L m L1 r_max k : ℕ} (hL : 0 < L) {δ0 d η ν : ℝ}
    {D CA_chord : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)}
    (PGc : PgCert hL m L1 δ0 d η ν D CA_chord V0 Vc R r_max)
    {H : Finset (V × V)} (hH_disj_PG : Disjoint H PGc.PG) (hH_reg : IsDigraphRegular H k)
    (Q M_br M_bc : Fin (r_max * (closeV3SPE ν - 1) + k) → Finset (V × V))
    (hQ_disj : ∀ j1 j2, j1 ≠ j2 → Disjoint (Q j1) (Q j2))
    (hQ_union : Finset.univ.biUnion Q =
      (Finset.univ.biUnion fun t : Fin r_max => Finset.univ.biUnion (PGc.CB t)) ∪ H)
    (hQ_disj_Br : ∀ j, Disjoint (Q j) PGc.BrPE)
    (hQ_disj_Bc : ∀ j, Disjoint (Q j) PGc.BcPE)
    (hMbr_sub : ∀ j, M_br j ⊆ PGc.BrPE)
    (hMbr_disj : ∀ j1 j2, j1 ≠ j2 → Disjoint (M_br j1) (M_br j2))
    (hMbc_sub : ∀ j, M_bc j ⊆ PGc.BcPE)
    (hMbc_disj : ∀ j1 j2, j1 ≠ j2 → Disjoint (M_bc j1) (M_bc j2))
    (hPM_disj : ∀ j, Disjoint (Q j ∪ M_br j) (M_bc j))
    (hP_deg : ∀ j, ∀ v ∉ V0, dOut (Q j ∪ M_br j) v ≤ 1 ∧ dIn (Q j ∪ M_br j) v ≤ 1)
    (hMbc_deg : ∀ j, ∀ v ∉ V0,
      dOut (M_bc j) v = 1 - dOut (Q j ∪ M_br j) v ∧ dIn (M_bc j) v = 1 - dIn (Q j ∪ M_br j) v)
    (hMbc_ham : ∀ j, IsDirHamiltonCycle ((Q j ∪ M_br j) ∪ M_bc j) ((Q j ∪ M_br j) ∪ M_bc j)) :
    ∃ H_left : Finset (V × V),
      H_left ⊆ PGc.PG ∧
      (∀ v ∈ V0, dOut H_left v = 0 ∧ dIn H_left v = 0) ∧
      (∀ v ∉ V0, dOut H_left v = PGc.rPG - r_max * (closeV3SPE ν - 1) ∧
        dIn H_left v = PGc.rPG - r_max * (closeV3SPE ν - 1)) ∧
      HasDirHamiltonDecomposition ((PGc.PG \ H_left) ∪ H) (r_max * (closeV3SPE ν - 1) + k) := by
  let s1 : ℕ := closeV3SPE ν - 1
  let N_tot : ℕ := r_max * s1 + k
  set CB_all : Finset (V × V) := Finset.univ.biUnion fun t : Fin r_max => Finset.univ.biUnion (PGc.CB t)
  set U_br : Finset (V × V) := Finset.univ.biUnion M_br
  set U_bc : Finset (V × V) := Finset.univ.biUnion M_bc
  set Used_PG : Finset (V × V) := CB_all ∪ U_br ∪ U_bc
  set H_left : Finset (V × V) := PGc.PG \ Used_PG
  let P : Fin N_tot → Finset (V × V) := fun j => Q j ∪ M_br j
  let Cfam : Fin N_tot → Finset (V × V) := fun j => P j ∪ M_bc j
  have hCB_sub_PG : CB_all ⊆ PGc.PG :=
    Finset.biUnion_subset.mpr (fun t _ => Finset.biUnion_subset.mpr (fun idx _ => PGc.hCB_sub t idx))
  have hUsed_sub_PG : Used_PG ⊆ PGc.PG :=
    Finset.union_subset
      (Finset.union_subset hCB_sub_PG (Finset.biUnion_subset.mpr (fun j _ => (hMbr_sub j).trans PGc.hBrPE_sub)))
      (Finset.biUnion_subset.mpr (fun j _ => (hMbc_sub j).trans PGc.hBcPE_sub))
  have hCfam_disj : ∀ j1 j2 : Fin N_tot, j1 ≠ j2 → Disjoint (Cfam j1) (Cfam j2) := by
    intro j1 j2 hne
    have hP_disj : Disjoint (P j1) (P j2) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hQ_disj j1 j2 hne, (hQ_disj_Br j1).mono_right (hMbr_sub j2)⟩,
         Finset.disjoint_union_right.mpr ⟨((hQ_disj_Br j2).mono_right (hMbr_sub j1)).symm, hMbr_disj j1 j2 hne⟩⟩
    have hP_disj_Bc : ∀ j, Disjoint (P j) PGc.BcPE := fun j =>
      Finset.disjoint_union_left.mpr ⟨hQ_disj_Bc j, PGc.hdisj_Bc_Br.symm.mono_left (hMbr_sub j)⟩
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hP_disj, (hP_disj_Bc j1).mono_right (hMbc_sub j2)⟩,
       Finset.disjoint_union_right.mpr ⟨((hP_disj_Bc j2).mono_right (hMbc_sub j1)).symm, hMbc_disj j1 j2 hne⟩⟩
  have hCfam_union : Finset.univ.biUnion Cfam = Used_PG ∪ H := by
    have hbi : Finset.univ.biUnion Cfam = (Finset.univ.biUnion Q) ∪ U_br ∪ U_bc := by
      ext a; simp only [Cfam, P, U_br, U_bc, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨j, (hQ | hBr) | hBc⟩
        · exact Or.inl (Or.inl ⟨j, hQ⟩)
        · exact Or.inl (Or.inr ⟨j, hBr⟩)
        · exact Or.inr ⟨j, hBc⟩
      · rintro ((⟨j, hQ⟩ | ⟨j, hBr⟩) | ⟨j, hBc⟩)
        · exact ⟨j, Or.inl (Or.inl hQ)⟩
        · exact ⟨j, Or.inl (Or.inr hBr)⟩
        · exact ⟨j, Or.inr hBc⟩
    rw [hbi, hQ_union]; ext a; simp only [Used_PG, Finset.mem_union]; tauto
  have hUsed_eq_sdiff : PGc.PG \ H_left = Used_PG := by
    ext a; simp only [H_left, Finset.mem_sdiff]
    exact ⟨fun ⟨hPG, hnot⟩ => by by_contra hU; exact hnot ⟨hPG, hU⟩,
      fun hU => ⟨hUsed_sub_PG hU, fun h => h.2 hU⟩⟩
  refine ⟨H_left, Finset.sdiff_subset, ?_, ?_, ?_⟩
  · intro v hv
    have hCB_out : dOut CB_all v = r_max * s1 := by
      rw [dOut_biUnion_disj _ _ (fun t1 _ t2 _ hne =>
        (Finset.disjoint_biUnion_left _ _ _).mpr (fun i1 _ =>
          (Finset.disjoint_biUnion_right _ _ _).mpr (fun i2 _ =>
            PGc.hCB_disj t1 t2 i1 i2 (fun h => hne (Prod.mk.inj h).1)))) v]
      have hpt : ∀ t : Fin r_max, dOut (Finset.univ.biUnion (PGc.CB t)) v = s1 := fun t => by
        rw [dOut_biUnion_disj _ _ (fun i1 _ i2 _ hne => PGc.hCB_disj t t i1 i2 (fun h => hne (Prod.mk.inj h).2)) v]
        have h1 : ∀ idx : Fin s1, dOut (PGc.CB t idx) v = 1 := fun idx => (PGc.hCB_full t idx).out_one v hv
        rw [Finset.sum_congr rfl (fun idx _ => h1 idx), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl (fun t _ => hpt t), Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hCB_in : dIn CB_all v = r_max * s1 := by
      rw [dIn_biUnion_disj _ _ (fun t1 _ t2 _ hne =>
        (Finset.disjoint_biUnion_left _ _ _).mpr (fun i1 _ =>
          (Finset.disjoint_biUnion_right _ _ _).mpr (fun i2 _ =>
            PGc.hCB_disj t1 t2 i1 i2 (fun h => hne (Prod.mk.inj h).1)))) v]
      have hpt : ∀ t : Fin r_max, dIn (Finset.univ.biUnion (PGc.CB t)) v = s1 := fun t => by
        rw [dIn_biUnion_disj _ _ (fun i1 _ i2 _ hne => PGc.hCB_disj t t i1 i2 (fun h => hne (Prod.mk.inj h).2)) v]
        have h1 : ∀ idx : Fin s1, dIn (PGc.CB t idx) v = 1 := fun idx => (PGc.hCB_full t idx).in_one v hv
        rw [Finset.sum_congr rfl (fun idx _ => h1 idx), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl (fun t _ => hpt t), Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hCB_sub_Used : CB_all ⊆ Used_PG := Finset.subset_union_left.trans Finset.subset_union_left
    obtain ⟨hPG_out, hPG_in⟩ := PGc.hPG_bireg.2 v hv
    dsimp only [s1] at hCB_out hCB_in
    rw [dOut_sdiff_sub hUsed_sub_PG v, dIn_sdiff_sub hUsed_sub_PG v]
    have ho1 := dOut_mono hCB_sub_Used v; have ho2 := dOut_mono hUsed_sub_PG v
    have hi1 := dIn_mono hCB_sub_Used v; have hi2 := dIn_mono hUsed_sub_PG v
    exact ⟨by omega, by omega⟩
  · intro v hv
    have hdisj_Used_H : Disjoint Used_PG H := (hH_disj_PG.mono_right hUsed_sub_PG).symm
    have htot_out : dOut (Used_PG ∪ H) v = N_tot := by
      rw [← hCfam_union, dOut_biUnion_disj _ _ (fun i _ j _ hij => hCfam_disj i j hij) v]
      have hpt : ∀ j : Fin N_tot, dOut (Cfam j) v = 1 := fun j => by
        dsimp only [Cfam]; rw [dOut_union_disj (hPM_disj j) v]
        have h1 := (hMbc_deg j v hv).1; have h2 := (hP_deg j v hv).1; omega
      rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    have htot_in : dIn (Used_PG ∪ H) v = N_tot := by
      rw [← hCfam_union, dIn_biUnion_disj _ _ (fun i _ j _ hij => hCfam_disj i j hij) v]
      have hpt : ∀ j : Fin N_tot, dIn (Cfam j) v = 1 := fun j => by
        dsimp only [Cfam]; rw [dIn_union_disj (hPM_disj j) v]
        have h1 := (hMbc_deg j v hv).2; have h2 := (hP_deg j v hv).2; omega
      rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    rw [dOut_union_disj hdisj_Used_H v, (hH_reg v).1] at htot_out
    rw [dIn_union_disj hdisj_Used_H v, (hH_reg v).2] at htot_in
    dsimp only [N_tot] at htot_out htot_in
    have hUout : dOut Used_PG v = r_max * (closeV3SPE ν - 1) := Nat.add_right_cancel htot_out
    have hUin : dIn Used_PG v = r_max * (closeV3SPE ν - 1) := Nat.add_right_cancel htot_in
    obtain ⟨hPG_out, hPG_in⟩ := PGc.hPG_bireg.1 v hv
    rw [dOut_sdiff_sub hUsed_sub_PG v, dIn_sdiff_sub hUsed_sub_PG v, hPG_out, hPG_in, hUout, hUin]
    exact ⟨rfl, rfl⟩
  · rw [hUsed_eq_sdiff]
    refine ⟨Cfam, fun j => ?_, hCfam_disj, hCfam_union⟩
    obtain ⟨h3, _, f, hf⟩ := hMbc_ham j
    refine ⟨h3, ?_, f, hf⟩
    rw [← hCfam_union]; exact Finset.subset_biUnion_of_mem Cfam (Finset.mem_univ j)

end BalanceAll

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb
