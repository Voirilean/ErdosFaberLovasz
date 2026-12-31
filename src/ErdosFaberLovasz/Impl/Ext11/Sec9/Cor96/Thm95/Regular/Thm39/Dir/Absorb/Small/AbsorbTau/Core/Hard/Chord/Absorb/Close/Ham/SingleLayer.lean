import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham.SingleLayerHelpers
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham.AuxDigraph

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux

section SingleLayer

variable {V : Type} [Fintype V] [DecidableEq V]

-- Close a single acyclic cluster-balanced layer P into a directed Hamilton cycle using Bc \ U.
theorem close_single_layer
    {L m n0 : ℕ} (hL : 0 < L) (hL2 : 2 ≤ L) (hm_pos : 0 < m)
    {d η ε : ℝ} (hd : 0 < d) (hd1 : d < 1) (hη : 0 < η) (hε_le : ε ≤ d / 32)
    (hn3 : 3 ≤ Fintype.card V) (hn0_le : (n0 : ℝ) ≤ (d / 4) * (m : ℝ)) (hn0_pos : 3 ≤ n0)
    (hm_large : (1 : ℝ) ≤ (closeRhoCA d η * d * closeAlpha0 d η / 1024) * (m : ℝ))
    {D Bc U P : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_card : ∀ i, (Vc i).card = m)
    (hVc_disj : ∀ i j, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i, Disjoint V0 (Vc i))
    (hV_cov : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i)
    (hD_reg : ∀ i : Fin L, IsEpsRegular ε D (Vc i) (Vc (cycSucc hL i)) ∧
      d ≤ pairDensity D (Vc i) (Vc (cycSucc hL i)))
    (hBc_good : ∀ (i : Fin L) (X Y : Finset V), X ⊆ Vc i → Y ⊆ Vc (cycSucc hL i) →
      (closeTau0 d η / 2) * (m : ℝ) ≤ (X.card : ℝ) →
      (closeTau0 d η / 2) * (m : ℝ) ≤ (Y.card : ℝ) →
      ((closeRhoCA d η / 4) * pairDensity D X Y - closeRhoCA d η * d / 32) *
          (X.card : ℝ) * (Y.card : ℝ) ≤ (pairArcCard Bc X Y : ℝ))
    (hU_deg : ∀ v : V,
      (dOut U v : ℝ) ≤ (closeRhoCA d η * d * closeAlpha0 d η / 32768) * (m : ℝ) ∧
      (dIn U v : ℝ) ≤ (closeRhoCA d η * d * closeAlpha0 d η / 32768) * (m : ℝ))
    (hP_acyc : NoClosedCycle P)
    (hP_V0 : ∀ v ∈ V0, dOut P v = 1 ∧ dIn P v = 1)
    (hP_deg : ∀ v ∉ V0, dOut P v ≤ 1 ∧ dIn P v ≤ 1)
    (hP_bal : ∀ c : Fin L, clusterOut Vc P c = clusterIn Vc P (cycSucc hL c))
    (hBc_out : ∀ (i : Fin L) (u : V), u ∈ Vc i → (closeRhoCA d η * d / 16) * (m : ℝ) ≤
      (((Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ Bc ∧ dOut P w = 0 ∧ dIn P w = 0)).card : ℝ))
    (hBc_in : ∀ (i : Fin L) (w : V), w ∈ Vc (cycSucc hL i) → (closeRhoCA d η * d / 16) * (m : ℝ) ≤
      (((Vc i).filter (fun u => (u, w) ∈ Bc ∧ dOut P u = 0 ∧ dIn P u = 0)).card : ℝ))
    (hD_out : ∀ (i : Fin L) (u : V), u ∈ Vc i → (d / 4) * (m : ℝ) ≤
      (((Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ D ∧ dOut P w = 0 ∧ dIn P w = 0)).card : ℝ))
    (hD_in : ∀ (i : Fin L) (w : V), w ∈ Vc (cycSucc hL i) → (d / 4) * (m : ℝ) ≤
      (((Vc i).filter (fun u => (u, w) ∈ D ∧ dOut P u = 0 ∧ dIn P u = 0)).card : ℝ))
    (hT46 : ∀ {W : Type} [Fintype W] [DecidableEq W], n0 ≤ Fintype.card W →
      ∀ G : Finset (W × W), IsLooplessDigraph G →
        IsRobustOutExpander (hamNuT46 d η) (closeTau0 d η) G →
        (∀ v : W, closeAlpha0 d η * (Fintype.card W : ℝ) ≤ (dOut G v : ℝ) ∧
          closeAlpha0 d η * (Fintype.card W : ℝ) ≤ (dIn G v : ℝ)) →
        ∃ C : Finset (W × W), IsDirHamiltonCycle G C) :
    ∃ M : Finset (V × V), M ⊆ Bc \ U ∧ Disjoint P M ∧
      IsDirHamiltonCycle (P ∪ M) (P ∪ M) ∧
      (∀ v ∈ V0, dOut M v = 0 ∧ dIn M v = 0) ∧
      (∀ v ∉ V0, dOut M v = 1 - dOut P v ∧ dIn M v = 1 - dIn P v) := by
  let A : Fin L → Finset V := fun i => (Vc i).filter (fun v => dOut P v = 0)
  let B : Fin L → Finset V := fun i => (Vc i).filter (fun v => dIn P v = 0)
  have hAB : ∀ i : Fin L, (A i).card = (B (cycSucc hL i)).card :=
    card_zero_deg_eq hL hVc_card hV0_disj hP_deg hP_bal
  have hA_n0 : ∀ i : Fin L, n0 ≤ (A i).card := by
    intro i
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by rw [hVc_card (cycSucc hL i)]; exact hm_pos)
    have h1 := hD_in i w0 hw0
    have hsub : (Vc i).filter (fun u => (u, w0) ∈ D ∧ dOut P u = 0 ∧ dIn P u = 0) ⊆ A i :=
      fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.2.1⟩
    have hle : ((Vc i).filter (fun u => (u, w0) ∈ D ∧ dOut P u = 0 ∧ dIn P u = 0)).card ≤ (A i).card :=
      Finset.card_le_card hsub
    have hleR : (((Vc i).filter (fun u => (u, w0) ∈ D ∧ dOut P u = 0 ∧ dIn P u = 0)).card : ℝ) ≤
        ((A i).card : ℝ) := by exact_mod_cast hle
    exact_mod_cast le_trans hn0_le (le_trans h1 hleR)
  have hZ_ne : ∀ i : Fin L, ((Vc (cycSucc hL i)).filter (fun w => dOut P w = 0 ∧ dIn P w = 0)).Nonempty := by
    intro i
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by rw [hVc_card i]; exact hm_pos)
    have h1 := hD_out i u0 hu0
    have hpos : (0 : ℝ) < (d / 4) * (m : ℝ) := by positivity
    have hcard_pos : 0 < ((Vc (cycSucc hL i)).filter (fun w => (u0, w) ∈ D ∧ dOut P w = 0 ∧ dIn P w = 0)).card := by
      exact_mod_cast lt_of_lt_of_le hpos h1
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_pos
    exact ⟨z, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.2⟩⟩
  have hP_deg_all : ∀ v : V, dOut P v ≤ 1 ∧ dIn P v ≤ 1 := fun v => by
    by_cases hv : v ∈ V0
    · obtain ⟨h1, h2⟩ := hP_V0 v hv; exact ⟨le_of_eq h1, le_of_eq h2⟩
    · exact hP_deg v hv
  have hstep_aux : ∀ (i : Fin L) (g : {a // a ∈ A i} ≃ {b // b ∈ B (cycSucc hL i)}),
      ∃ f : Fin (A i).card ≃ {a // a ∈ A i},
        ∀ a : {a // a ∈ A i}, (a.1, (g (cycPerm (by have := hA_n0 i; omega) f a)).1) ∈ Bc \ U := by
    intro i g
    refine exists_cyclic_matching_of_good_slice hd hd1 hη hε_le
      (hVc_card i) (hVc_card (cycSucc hL i)) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (hD_reg i) (hBc_good i) ?_ ?_ ?_ ?_ hU_deg hm_large g hT46 (hA_n0 i) (lt_of_lt_of_le (by omega) (hA_n0 i))
    · intro u hu
      have hsub : (Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ Bc ∧ dOut P w = 0 ∧ dIn P w = 0) ⊆
          (B (cycSucc hL i)).filter (fun w => (u, w) ∈ Bc) := fun w hw => by
        rcases Finset.mem_filter.mp hw with ⟨hwV, hwBc, _, hwIn⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwV, hwIn⟩, hwBc⟩
      exact le_trans (hBc_out i u (Finset.mem_filter.mp hu).1) (by exact_mod_cast Finset.card_le_card hsub)
    · intro w hw
      have hsub : (Vc i).filter (fun u => (u, w) ∈ Bc ∧ dOut P u = 0 ∧ dIn P u = 0) ⊆
          (A i).filter (fun u => (u, w) ∈ Bc) := fun u hu => by
        rcases Finset.mem_filter.mp hu with ⟨huV, huBc, huOut, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huV, huOut⟩, huBc⟩
      exact le_trans (hBc_in i w (Finset.mem_filter.mp hw).1) (by exact_mod_cast Finset.card_le_card hsub)
    · intro u hu
      have hsub : (Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ D ∧ dOut P w = 0 ∧ dIn P w = 0) ⊆
          (B (cycSucc hL i)).filter (fun w => (u, w) ∈ D) := fun w hw => by
        rcases Finset.mem_filter.mp hw with ⟨hwV, hwD, _, hwIn⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwV, hwIn⟩, hwD⟩
      exact le_trans (hD_out i u (Finset.mem_filter.mp hu).1) (by exact_mod_cast Finset.card_le_card hsub)
    · intro w hw
      have hsub : (Vc i).filter (fun u => (u, w) ∈ D ∧ dOut P u = 0 ∧ dIn P u = 0) ⊆
          (A i).filter (fun u => (u, w) ∈ D) := fun u hu => by
        rcases Finset.mem_filter.mp hu with ⟨huV, huD, huOut, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huV, huOut⟩, huD⟩
      exact le_trans (hD_in i w (Finset.mem_filter.mp hw).1) (by exact_mod_cast Finset.card_le_card hsub)
  have hind : ∀ t : ℕ, t ≤ L - 1 → ∃ Mt : Finset (V × V),
      Mt ⊆ Bc \ U ∧ Disjoint P Mt ∧ NoClosedCycle (P ∪ Mt) ∧
      (∀ v : V, dOut (P ∪ Mt) v ≤ 1 ∧ dIn (P ∪ Mt) v ≤ 1) ∧
      (∀ v : V, dOut (P ∪ Mt) v = 0 ↔ ∃ i : Fin L, t ≤ i.1 ∧ v ∈ A i) ∧
      (∀ v : V, dIn (P ∪ Mt) v = 0 ↔ ∃ i : Fin L, (i.1 = 0 ∨ t + 1 ≤ i.1) ∧ v ∈ B i) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨∅, Finset.empty_subset _, Finset.disjoint_empty_right P, by simpa using hP_acyc,
        by simpa using hP_deg_all, ?_, ?_⟩
      · intro v; simp only [Finset.union_empty]
        constructor
        · intro h0
          rcases hV_cov v with hv0 | ⟨i, hi⟩
          · have := (hP_V0 v hv0).1; omega
          · exact ⟨i, Nat.zero_le _, Finset.mem_filter.mpr ⟨hi, h0⟩⟩
        · rintro ⟨i, _, hi⟩; exact (Finset.mem_filter.mp hi).2
      · intro v; simp only [Finset.union_empty]
        constructor
        · intro h0
          rcases hV_cov v with hv0 | ⟨i, hi⟩
          · have := (hP_V0 v hv0).2; omega
          · exact ⟨i, by omega, Finset.mem_filter.mpr ⟨hi, h0⟩⟩
        · rintro ⟨i, _, hi⟩; exact (Finset.mem_filter.mp hi).2
    | succ t ih =>
      intro ht
      obtain ⟨Mt, hMt_sub, hMt_disj, hQ_acyc, hQ_deg, hQ_out, hQ_in⟩ := ih (by omega)
      set Q := P ∪ Mt
      let it : Fin L := ⟨t, by omega⟩
      let jt : Fin L := ⟨t + 1, by omega⟩
      have hsucc : cycSucc hL it = jt := by
        ext; simp [cycSucc, it, jt, Nat.mod_eq_of_lt (by omega : t + 1 < L)]
      have hOutA : ∀ a ∈ A it, dOut Q a = 0 := fun a ha => (hQ_out a).mpr ⟨it, le_refl _, ha⟩
      have hInB : ∀ b ∈ B jt, dIn Q b = 0 := fun b hb => (hQ_in b).mpr ⟨jt, Or.inr (le_refl _), hb⟩
      set Sbad := (A it).filter (fun a => pathStart Q a ∈ B jt)
      have hSbad_inj : Set.InjOn (pathStart Q) (Sbad : Set V) := fun a1 ha1 a2 ha2 heq =>
        pathStart_inj_on_sinks hQ_acyc (fun x => (hQ_deg x).1)
          (hOutA a1 (Finset.mem_filter.mp ha1).1) (hOutA a2 (Finset.mem_filter.mp ha2).1) heq
      obtain ⟨g, hg_ext⟩ := exists_equiv_extending_inj (hsucc ▸ hAB it) (Finset.filter_subset _ _)
        (pathStart Q) (fun a ha => (Finset.mem_filter.mp ha).2) hSbad_inj
      have hnot_all_bad : ∃ a : {a // a ∈ A it}, pathStart Q a.1 ∉ B jt := by
        by_contra hall; push_neg at hall
        obtain ⟨z, hz⟩ := hZ_ne it
        rw [hsucc] at hz
        rcases Finset.mem_filter.mp hz with ⟨hzV, hzOut, hzIn⟩
        have hzA : z ∈ A jt := Finset.mem_filter.mpr ⟨hzV, hzOut⟩
        have hzB : z ∈ B jt := Finset.mem_filter.mpr ⟨hzV, hzIn⟩
        have hzQout : dOut Q z = 0 := (hQ_out z).mpr ⟨jt, by dsimp [jt]; omega, hzA⟩
        let ψ : {a // a ∈ A it} → {b // b ∈ B jt} := fun a => ⟨pathStart Q a.1, hall a⟩
        have hψ_inj : Function.Injective ψ := fun a1 a2 heq =>
          Subtype.ext (pathStart_inj_on_sinks hQ_acyc (fun x => (hQ_deg x).1)
            (hOutA a1.1 a1.2) (hOutA a2.1 a2.2) (congrArg Subtype.val heq))
        have hψ_surj : Function.Surjective ψ :=
          ((Fintype.bijective_iff_injective_and_card ψ).mpr
            ⟨hψ_inj, by simpa only [Fintype.card_coe] using (hsucc ▸ hAB it)⟩).2
        obtain ⟨a, ha⟩ := hψ_surj ⟨z, hzB⟩
        have hps : pathStart Q a.1 = z := congrArg Subtype.val ha
        have haz : a.1 = z := by
          have h1 := pathEnd_pathStart hQ_acyc (fun x => (hQ_deg x).1) a.1
          rw [pathEnd_eq_self_of_dOut_zero (hOutA a.1 a.2), hps,
            pathEnd_eq_self_of_dOut_zero hzQout] at h1
          exact h1.symm
        exact Finset.disjoint_left.mp (hVc_disj it jt (by intro h; have := congrArg Fin.val h; dsimp [it, jt] at this; omega))
          (Finset.mem_filter.mp a.2).1 (haz ▸ hzV)
      have hApos : 0 < (A it).card := by have := hA_n0 it; omega
      let g' : {a // a ∈ A it} ≃ {b // b ∈ B (cycSucc hL it)} :=
        g.trans (Equiv.subtypeEquivRight (fun x => by rw [hsucc]))
      obtain ⟨f, hf_mem⟩ := hstep_aux it g'
      set hbij : {a // a ∈ A it} ≃ {b // b ∈ B jt} := (cycPerm hApos f).trans g
      set Mstep : Finset (V × V) := Finset.univ.image (fun a : {a // a ∈ A it} => (a.1, (hbij a).1))
      have hMstep_sub : Mstep ⊆ Bc \ U := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩; exact hf_mem a
      have hQ_disj_Mstep : Disjoint Q Mstep := by
        rw [Finset.disjoint_left]; intro p hpQ hpM
        rcases Finset.mem_image.mp hpM with ⟨a, _, rfl⟩
        have h0 := hOutA a.1 a.2
        have hpos : 0 < dOut Q a.1 := Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hpQ, rfl⟩⟩
        omega
      have hdOut_step : ∀ v : V, dOut (Q ∪ Mstep) v = dOut Q v + if v ∈ A it then 1 else 0 := by
        intro v
        have hsp : dOut (Q ∪ Mstep) v = dOut Q v + dOut Mstep v := by
          unfold dOut; rw [Finset.filter_union, Finset.card_union_of_disjoint]
          exact hQ_disj_Mstep.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [hsp, dOut_bijection_matching hbij v]
      have hdIn_step : ∀ v : V, dIn (Q ∪ Mstep) v = dIn Q v + if v ∈ B jt then 1 else 0 := by
        intro v
        have hsp : dIn (Q ∪ Mstep) v = dIn Q v + dIn Mstep v := by
          unfold dIn; rw [Finset.filter_union, Finset.card_union_of_disjoint]
          exact hQ_disj_Mstep.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [hsp, dIn_bijection_matching hbij v]
      refine ⟨Mt ∪ Mstep, Finset.union_subset hMt_sub hMstep_sub,
        Finset.disjoint_union_right.mpr ⟨hMt_disj, hQ_disj_Mstep.mono_left Finset.subset_union_left⟩,
        (by
          rw [← Finset.union_assoc]
          exact noClosedCycle_union_cyclic_matching hQ_acyc hQ_deg hOutA hInB hApos f g
            (fun a ha => hg_ext a (Finset.mem_filter.mpr ⟨a.2, ha⟩)) hnot_all_bad), ?_, ?_, ?_⟩
      · intro v; rw [← Finset.union_assoc, hdOut_step v, hdIn_step v]
        constructor
        · split_ifs with hv
          · rw [hOutA v hv]
          · simpa using (hQ_deg v).1
        · split_ifs with hv
          · rw [hInB v hv]
          · simpa using (hQ_deg v).2
      · intro v; rw [← Finset.union_assoc, hdOut_step v]
        constructor
        · intro h0
          have hvnot : v ∉ A it := by intro hv; simp [hv] at h0
          simp only [hvnot, ↓reduceIte, add_zero] at h0
          rcases (hQ_out v).mp h0 with ⟨i, hi, hvA⟩
          refine ⟨i, ?_, hvA⟩
          by_cases heq : i = it
          · exact absurd (heq ▸ hvA) hvnot
          · have : i.1 ≠ t := fun h => heq (Fin.ext h); omega
        · rintro ⟨i, hi, hvA⟩
          have hvnot : v ∉ A it := fun hv => Finset.disjoint_left.mp
            (hVc_disj i it (by intro h; have := congrArg Fin.val h; dsimp [it] at this; omega))
            (Finset.mem_filter.mp hvA).1 (Finset.mem_filter.mp hv).1
          simp [hvnot, (hQ_out v).mpr ⟨i, by omega, hvA⟩]
      · intro v; rw [← Finset.union_assoc, hdIn_step v]
        constructor
        · intro h0
          have hvnot : v ∉ B jt := by intro hv; simp [hv] at h0
          simp only [hvnot, ↓reduceIte, add_zero] at h0
          rcases (hQ_in v).mp h0 with ⟨i, hi, hvB⟩
          refine ⟨i, ?_, hvB⟩
          rcases hi with hi0 | hit
          · exact Or.inl hi0
          · by_cases heq : i = jt
            · exact absurd (heq ▸ hvB) hvnot
            · have : i.1 ≠ t + 1 := fun h => heq (Fin.ext h); exact Or.inr (by omega)
        · rintro ⟨i, hi, hvB⟩
          have hvnot : v ∉ B jt := fun hv => Finset.disjoint_left.mp
            (hVc_disj i jt (by intro h; have := congrArg Fin.val h; dsimp [jt] at this; omega))
            (Finset.mem_filter.mp hvB).1 (Finset.mem_filter.mp hv).1
          simp [hvnot, (hQ_in v).mpr ⟨i, by rcases hi with h0 | h1; exact Or.inl h0; exact Or.inr (by omega), hvB⟩]
  obtain ⟨M1, hM1_sub, hM1_disj, hQ_acyc, hQ_deg, hQ_out, hQ_in⟩ := hind (L - 1) (le_refl _)
  set Q := P ∪ M1
  let ilast : Fin L := ⟨L - 1, by omega⟩
  let j0 : Fin L := ⟨0, hL⟩
  have hsucc_last : cycSucc hL ilast = j0 := by
    ext; simp only [cycSucc, ilast, j0]
    have : L - 1 + 1 = L := by omega
    rw [this, Nat.mod_self]
  have hA_iff : ∀ v : V, v ∈ A ilast ↔ dOut Q v = 0 := fun v => by
    rw [hQ_out v]; constructor
    · intro hv; exact ⟨ilast, le_refl _, hv⟩
    · rintro ⟨i, hi, hv⟩; have : i = ilast := Fin.ext (by have := i.2; dsimp [ilast] at hi ⊢; omega); rwa [← this]
  have hB_iff : ∀ v : V, v ∈ B j0 ↔ dIn Q v = 0 := fun v => by
    rw [hQ_in v]; constructor
    · intro hv; exact ⟨j0, Or.inl rfl, hv⟩
    · rintro ⟨i, hi, hv⟩; have : i = j0 := Fin.ext (by have := i.2; dsimp [j0]; omega); rwa [← this]
  let ψ : {a // a ∈ A ilast} → {b // b ∈ B j0} := fun a =>
    ⟨pathStart Q a.1, (hB_iff _).mpr (dIn_pathStart_eq_zero hQ_acyc a.1)⟩
  have hψ_inj : Function.Injective ψ := fun a1 a2 heq =>
    Subtype.ext (pathStart_inj_on_sinks hQ_acyc (fun x => (hQ_deg x).1)
      ((hA_iff _).mp a1.2) ((hA_iff _).mp a2.2) (congrArg Subtype.val heq))
  let glast : {a // a ∈ A ilast} ≃ {b // b ∈ B j0} := Equiv.ofBijective ψ
    ((Fintype.bijective_iff_injective_and_card ψ).mpr
      ⟨hψ_inj, by simpa only [Fintype.card_coe] using (hsucc_last ▸ hAB ilast)⟩)
  have hApos : 0 < (A ilast).card := by have := hA_n0 ilast; omega
  let glast' : {a // a ∈ A ilast} ≃ {b // b ∈ B (cycSucc hL ilast)} :=
    glast.trans (Equiv.subtypeEquivRight (fun x => by rw [hsucc_last]))
  obtain ⟨flast, hflast_mem⟩ := hstep_aux ilast glast'
  set Mlast : Finset (V × V) := Finset.univ.image (fun a : {a // a ∈ A ilast} =>
    (a.1, (glast (cycPerm hApos flast a)).1))
  have hMlast_sub : Mlast ⊆ Bc \ U := fun p hp => by
    rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩; exact hflast_mem a
  have hQ_disj_Mlast : Disjoint Q Mlast := by
    rw [Finset.disjoint_left]; intro p hpQ hpM
    rcases Finset.mem_image.mp hpM with ⟨a, _, rfl⟩
    have h0 := (hA_iff a.1).mp a.2
    have hpos : 0 < dOut Q a.1 := Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hpQ, rfl⟩⟩
    omega
  have hHam : IsDirHamiltonCycle (P ∪ (M1 ∪ Mlast)) (P ∪ (M1 ∪ Mlast)) := by
    rw [← Finset.union_assoc]
    exact isDirHamiltonCycle_union_cyclic_matching hn3 hQ_acyc hQ_deg hA_iff hB_iff hApos flast glast (fun _ => rfl)
  have hP_disj_M : Disjoint P (M1 ∪ Mlast) :=
    Finset.disjoint_union_right.mpr ⟨hM1_disj, hQ_disj_Mlast.mono_left Finset.subset_union_left⟩
  have hC_reg : ∀ v : V, dOut (P ∪ (M1 ∪ Mlast)) v = 1 ∧ dIn (P ∪ (M1 ∪ Mlast)) v = 1 :=
    dirHamiltonCycle_deg_one hHam
  have hdOut_M : ∀ v : V, dOut P v + dOut (M1 ∪ Mlast) v = 1 := fun v => by
    have hsp : dOut (P ∪ (M1 ∪ Mlast)) v = dOut P v + dOut (M1 ∪ Mlast) v := by
      unfold dOut; rw [Finset.filter_union, Finset.card_union_of_disjoint]
      exact hP_disj_M.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    linarith [(hC_reg v).1]
  have hdIn_M : ∀ v : V, dIn P v + dIn (M1 ∪ Mlast) v = 1 := fun v => by
    have hsp : dIn (P ∪ (M1 ∪ Mlast)) v = dIn P v + dIn (M1 ∪ Mlast) v := by
      unfold dIn; rw [Finset.filter_union, Finset.card_union_of_disjoint]
      exact hP_disj_M.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    linarith [(hC_reg v).2]
  refine ⟨M1 ∪ Mlast, Finset.union_subset hM1_sub hMlast_sub, hP_disj_M, hHam, ?_, ?_⟩
  · intro v hv; have := hP_V0 v hv; have := hdOut_M v; have := hdIn_M v; omega
  · intro v hv; have := hP_deg v hv; have := hdOut_M v; have := hdIn_M v; omega

end SingleLayer

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham
