import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.C4Chain

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Single-layer acyclic absorber with C4-chain and T switching triples

This module constructs one complete layer absorber for a contiguous cyclic cluster
interval `I_k` of length `len_k` followed by a `C_4`-prepared matching chain on
`T = 2 * N_half + 2` consecutive clusters `j_exit, ..., cycShift j_exit (T - 1)`:

1. `absorb_bad_vertices_on`: absorbs two-sided degree outliers only on `I_good`,
   preserving `dOut = 0` on `Vc j` and `dIn = 0` on `Vc (cycSucc j)` for `j ∉ I_good`.
2. `build_acyclic_entry_matching`: constructs a perfect matching `M_{a_k}` between
   `Vc a_k` and `Vc (cycSucc a_k)` whose addition to `P_rest` preserves `NoClosedCycle`.
3. `build_acyclic_layer_with_chain`: closes `P1 ∪ M_forb` into a directed Hamilton
   cycle `C` via `superreg_merge` over `I_good`, then deletes `⋃_{i ∈ I_k} M_i` to
   obtain an acyclic layer `L_k` containing the `C_4`-chain `φ`.
4. `build_layer_absorber`: sequentially builds `T` pairwise arc-disjoint switching
   triples `(C_sw^r, C_par0^r, C_par1^r)` on the reserved `C_4`-chain slots and proves
   that for any 1-regular pure cyclic blow-up `F_k` on `I_k` disjoint from `L_k ∪ Sw`,
   `L_k ∪ Sw ∪ F_k` decomposes into `3 * T + 1` pairwise arc-disjoint directed
   Hamilton cycles.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.LayerBuild

open scoped BigOperators Classical
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39MergeT46Aux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.Antipodal
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.SwitchAlgebra
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.ReducedWalk
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.V0SkeletonBuild
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.HamiltonClose
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.PathSwitch
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.C4Chain

section LayerHelpers

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Part 1: Subset bad-vertex absorption -/

private lemma insert_arc_dOut {P : Finset (V × V)} {a b : V} (hab_not : (a, b) ∉ P) (x : V) :
    dOut (insert (a, b) P) x = dOut P x + if x = a then 1 else 0 := by
  unfold dOut
  by_cases hxa : x = a
  · subst hxa
    rw [Finset.filter_insert, if_pos rfl, if_pos rfl,
      Finset.card_insert_of_not_mem (fun hm => hab_not (Finset.mem_filter.mp hm).1)]
  · rw [Finset.filter_insert, if_neg (Ne.symm hxa), if_neg hxa, add_zero]

private lemma insert_arc_dIn {P : Finset (V × V)} {a b : V} (hab_not : (a, b) ∉ P) (x : V) :
    dIn (insert (a, b) P) x = dIn P x + if x = b then 1 else 0 := by
  unfold dIn
  by_cases hxb : x = b
  · subst hxb
    rw [Finset.filter_insert, if_pos rfl, if_pos rfl,
      Finset.card_insert_of_not_mem (fun hm => hab_not (Finset.mem_filter.mp hm).1)]
  · rw [Finset.filter_insert, if_neg (Ne.symm hxb), if_neg hxb, add_zero]

private lemma absorb_bad_out_cluster_loc {L m : ℕ} (hL : 0 < L) {ε d η β_cur : ℝ}
    {D D_avail : Finset (V × V)}
    (hD_loopless : IsLooplessDigraph D) (hsub : D_avail ⊆ D)
    (hdiff : ∀ v : V, (dOut (D \ D_avail) v : ℝ) ≤ η * (m : ℝ))
    {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i, Disjoint V0 (Vc i))
    (i : Fin L)
    (hminOut : ∀ a ∈ Vc i, (d - ε) * (m : ℝ) ≤ (pairArcCard D {a} (Vc (cycSucc hL i)) : ℝ))
    {P0 : Finset (V × V)}
    (hP0_sub : P0 ⊆ D_avail)
    (hP0_on : ∀ v ∈ V0, dOut P0 v = 1 ∧ dIn P0 v = 1)
    (hP0_off : ∀ v ∉ V0, dOut P0 v ≤ 1 ∧ dIn P0 v ≤ 1)
    (hP0_acyc : NoClosedCycle P0)
    (hP0_bal : ∀ j : Fin L,
      ((Vc j).filter (fun u => dOut P0 u = 1)).card =
        ((Vc (cycSucc hL j)).filter (fun w => dIn P0 w = 1)).card)
    (hP0_out_cap : ∀ j : Fin L,
      (((Vc j).filter (fun u => dOut P0 u = 1)).card : ℝ) ≤ β_cur * (m : ℝ))
    (S_bad : Finset V) (hS_sub : S_bad ⊆ Vc i)
    (hslack : (2 * β_cur + 2 * (S_bad.card : ℝ) / (m : ℝ) + ε + η) * (m : ℝ) < d * (m : ℝ))
    (hm_pos : (0 : ℝ) < (m : ℝ)) :
    ∃ P1 : Finset (V × V),
      P0 ⊆ P1 ∧ P1 ⊆ D_avail ∧
      (∀ v ∈ V0, dOut P1 v = 1 ∧ dIn P1 v = 1) ∧
      (∀ v ∉ V0, dOut P1 v ≤ 1 ∧ dIn P1 v ≤ 1) ∧
      NoClosedCycle P1 ∧
      (∀ j : Fin L,
        ((Vc j).filter (fun u => dOut P1 u = 1)).card =
          ((Vc (cycSucc hL j)).filter (fun w => dIn P1 w = 1)).card) ∧
      (∀ j : Fin L,
        ((Vc j).filter (fun u => dOut P1 u = 1)).card ≤
          ((Vc j).filter (fun u => dOut P0 u = 1)).card + if j = i then S_bad.card else 0) ∧
      (∀ a ∈ S_bad, dOut P1 a = 1) := by
  induction S_bad using Finset.induction_on with
  | empty =>
    exact ⟨P0, Finset.Subset.refl _, hP0_sub, hP0_on, hP0_off, hP0_acyc, hP0_bal,
      fun j => by simp, fun _ h => absurd h (Finset.not_mem_empty _)⟩
  | @insert a T haT ih =>
    have hT_sub : T ⊆ Vc i := (Finset.subset_insert a T).trans hS_sub
    have ha_Vc : a ∈ Vc i := hS_sub (Finset.mem_insert_self a T)
    have hT_card : (insert a T).card = T.card + 1 := Finset.card_insert_of_not_mem haT
    have hslack_T : (2 * β_cur + 2 * (T.card : ℝ) / (m : ℝ) + ε + η) * (m : ℝ) < d * (m : ℝ) := by
      have hle : (T.card : ℝ) ≤ ((insert a T).card : ℝ) := by exact_mod_cast (by omega : T.card ≤ (insert a T).card)
      have hdiv : 2 * (T.card : ℝ) / (m : ℝ) * (m : ℝ) = 2 * (T.card : ℝ) := by field_simp
      have hdiv2 : 2 * ((insert a T).card : ℝ) / (m : ℝ) * (m : ℝ) = 2 * ((insert a T).card : ℝ) := by field_simp
      nlinarith only [hslack, hle, hdiv, hdiv2]
    rcases ih hT_sub hslack_T with ⟨P, hP0P, hPsub, hPon, hPoff, hPacyc, hPbal, hPcap, hPT⟩
    by_cases ha1 : dOut P a = 1
    · refine ⟨P, hP0P, hPsub, hPon, hPoff, hPacyc, hPbal, fun j => ?_, fun x hx => ?_⟩
      · have := hPcap j; split_ifs at this ⊢ <;> omega
      · rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact ha1
        · exact hPT x hxT
    · have ha_notV0 : a ∉ V0 := Finset.disjoint_right.mp (hV0_disj i) ha_Vc
      have ha0 : dOut P a = 0 := by have := (hPoff a ha_notV0).1; omega
      set B := Vc (cycSucc hL i)
      let N_av := B.filter (fun b => (a, b) ∈ D_avail)
      let Busy := B.filter (fun b => dOut P b = 1 ∨ dIn P b = 1)
      have hNav_ge : (d - ε - η) * (m : ℝ) ≤ (N_av.card : ℝ) := by
        have hD_le : pairArcCard D {a} B ≤ N_av.card + dOut (D \ D_avail) a := by
          have hsubU : D.filter (fun e => e.1 ∈ ({a} : Finset V) ∧ e.2 ∈ B) ⊆
              N_av.image (fun b => (a, b)) ∪ (D \ D_avail).filter (fun e => e.1 = a) := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heD, he1, he2⟩
            have hea : e.1 = a := Finset.mem_singleton.mp he1
            by_cases heAv : e ∈ D_avail
            · exact Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨e.2, Finset.mem_filter.mpr ⟨he2, hea ▸ heAv⟩, Prod.ext hea.symm rfl⟩)
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heD, heAv⟩, hea⟩)
          calc pairArcCard D {a} B
              ≤ (N_av.image (fun b => (a, b))).card + ((D \ D_avail).filter (fun e => e.1 = a)).card :=
                (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
            _ ≤ N_av.card + dOut (D \ D_avail) a := by
                gcongr
                · exact Finset.card_image_le
                · exact le_rfl
        have hD_leR : (pairArcCard D {a} B : ℝ) ≤ (N_av.card : ℝ) + (dOut (D \ D_avail) a : ℝ) := by
          exact_mod_cast hD_le
        have := hminOut a ha_Vc; have := hdiff a; linarith
      have hBusy_le : (Busy.card : ℝ) ≤ 2 * β_cur * (m : ℝ) + 2 * (T.card : ℝ) := by
        have hsubU : Busy ⊆ B.filter (fun b => dOut P b = 1) ∪ B.filter (fun b => dIn P b = 1) := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbB, h1 | h2⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbB, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbB, h2⟩)
        have hc1 : ((B.filter (fun b => dOut P b = 1)).card : ℝ) ≤ β_cur * (m : ℝ) + (T.card : ℝ) := by
          have hcap := hPcap (cycSucc hL i); have h0 := hP0_out_cap (cycSucc hL i)
          have hle : ((B.filter (fun b => dOut P b = 1)).card : ℝ) ≤
              (((Vc (cycSucc hL i)).filter (fun u => dOut P0 u = 1)).card : ℝ) + (T.card : ℝ) := by
            have : (B.filter (fun b => dOut P b = 1)).card ≤
                ((Vc (cycSucc hL i)).filter (fun u => dOut P0 u = 1)).card + T.card := by
              change ((Vc (cycSucc hL i)).filter (fun b => dOut P b = 1)).card ≤ _
              split_ifs at hcap <;> omega
            exact_mod_cast this
          linarith
        have hc2 : ((B.filter (fun b => dIn P b = 1)).card : ℝ) ≤ β_cur * (m : ℝ) + (T.card : ℝ) := by
          rw [← hPbal i]; have hcap := hPcap i; simp only [↓reduceIte] at hcap
          have h0 := hP0_out_cap i
          have hle : (((Vc i).filter (fun u => dOut P u = 1)).card : ℝ) ≤
              (((Vc i).filter (fun u => dOut P0 u = 1)).card : ℝ) + (T.card : ℝ) := by
            exact_mod_cast hcap
          linarith
        have htot : (Busy.card : ℝ) ≤ ((B.filter (fun b => dOut P b = 1)).card : ℝ) +
            ((B.filter (fun b => dIn P b = 1)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
        linarith
      have hne : (N_av \ Busy).Nonempty := by
        apply Finset.card_pos.mp
        have hle : (N_av.card : ℝ) ≤ ((N_av \ Busy).card : ℝ) + (Busy.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card (fun x hx => by
            by_cases h : x ∈ Busy
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))).trans
            (Finset.card_union_le _ _)
        have hdiv : 2 * ((insert a T).card : ℝ) / (m : ℝ) * (m : ℝ) = 2 * ((insert a T).card : ℝ) := by field_simp
        have hTle : (T.card : ℝ) ≤ ((insert a T).card : ℝ) := by exact_mod_cast (by omega : T.card ≤ (insert a T).card)
        have hposR : (0 : ℝ) < ((N_av \ Busy).card : ℝ) := by
          nlinarith only [hle, hNav_ge, hBusy_le, hslack, hdiv, hTle]
        exact_mod_cast hposR
      rcases hne with ⟨b, hb⟩
      rcases Finset.mem_sdiff.mp hb with ⟨hbN, hbNB⟩
      rcases Finset.mem_filter.mp hbN with ⟨hbB, habAv⟩
      have hb_notV0 : b ∉ V0 := Finset.disjoint_right.mp (hV0_disj (cycSucc hL i)) hbB
      have hb_out0 : dOut P b = 0 := by
        have hle := (hPoff b hb_notV0).1
        have hne1 : dOut P b ≠ 1 := fun h => hbNB (Finset.mem_filter.mpr ⟨hbB, Or.inl h⟩)
        omega
      have hb_in0 : dIn P b = 0 := by
        have hle := (hPoff b hb_notV0).2
        have hne1 : dIn P b ≠ 1 := fun h => hbNB (Finset.mem_filter.mpr ⟨hbB, Or.inr h⟩)
        omega
      have hab_ne : a ≠ b := hD_loopless (a, b) (hsub habAv)
      have hab_notP : (a, b) ∉ P := fun hmem => by
        have : 0 < dOut P a := Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
        omega
      set P' := insert (a, b) P
      refine ⟨P', hP0P.trans (Finset.subset_insert _ _), Finset.insert_subset habAv hPsub,
        ?_, ?_, noClosedCycle_insert_of_dOut_zero hPacyc hab_ne hb_out0, ?_, ?_, ?_⟩
      · intro v hv
        have h1 : v ≠ a := fun h => ha_notV0 (h ▸ hv)
        have h2 : v ≠ b := fun h => hb_notV0 (h ▸ hv)
        rw [insert_arc_dOut hab_notP, insert_arc_dIn hab_notP, if_neg h1, if_neg h2]
        simpa using hPon v hv
      · intro v hv
        rw [insert_arc_dOut hab_notP, insert_arc_dIn hab_notP]
        have hle := hPoff v hv
        constructor
        · split_ifs with h1
          · subst h1; omega
          · omega
        · split_ifs with h2
          · subst h2; omega
          · omega
      · intro j
        have hout_j : ((Vc j).filter (fun u => dOut P' u = 1)).card =
            ((Vc j).filter (fun u => dOut P u = 1)).card + if j = i then 1 else 0 := by
          by_cases hji : j = i
          · subst hji
            have heq : (Vc j).filter (fun u => dOut P' u = 1) =
                insert a ((Vc j).filter (fun u => dOut P u = 1)) := by
              ext x; simp only [P', Finset.mem_filter, Finset.mem_insert, insert_arc_dOut hab_notP]
              by_cases hxa : x = a
              · subst hxa; simp [ha_Vc, ha0]
              · simp [hxa]
            rw [heq, Finset.card_insert_of_not_mem (by simp [ha0]), if_pos rfl]
          · have ha_notj : a ∉ Vc j := Finset.disjoint_left.mp (hVc_disj i j (Ne.symm hji)) ha_Vc
            have heq : (Vc j).filter (fun u => dOut P' u = 1) =
                (Vc j).filter (fun u => dOut P u = 1) := by
              ext x; simp only [P', Finset.mem_filter, insert_arc_dOut hab_notP]
              constructor
              · rintro ⟨hx, h⟩; have hxa : x ≠ a := fun hEq => ha_notj (hEq ▸ hx)
                rw [if_neg hxa] at h; exact ⟨hx, by omega⟩
              · rintro ⟨hx, h⟩; have hxa : x ≠ a := fun hEq => ha_notj (hEq ▸ hx)
                rw [if_neg hxa]; exact ⟨hx, by omega⟩
            rw [heq, if_neg hji, add_zero]
        have hin_j : ((Vc (cycSucc hL j)).filter (fun w => dIn P' w = 1)).card =
            ((Vc (cycSucc hL j)).filter (fun w => dIn P w = 1)).card + if j = i then 1 else 0 := by
          by_cases hji : j = i
          · subst hji
            have heq : (Vc (cycSucc hL j)).filter (fun w => dIn P' w = 1) =
                insert b ((Vc (cycSucc hL j)).filter (fun w => dIn P w = 1)) := by
              ext x; simp only [P', Finset.mem_filter, Finset.mem_insert, insert_arc_dIn hab_notP]
              by_cases hxb : x = b
              · subst hxb; simp [B, hbB, hb_in0]
              · simp [hxb]
            rw [heq, Finset.card_insert_of_not_mem (by simp [hb_in0]), if_pos rfl]
          · have hneq : cycSucc hL i ≠ cycSucc hL j := fun h => hji (cycSucc_injective hL h).symm
            have hb_notj : b ∉ Vc (cycSucc hL j) :=
              Finset.disjoint_left.mp (hVc_disj _ _ hneq) hbB
            have heq : (Vc (cycSucc hL j)).filter (fun w => dIn P' w = 1) =
                (Vc (cycSucc hL j)).filter (fun w => dIn P w = 1) := by
              ext x; simp only [P', Finset.mem_filter, insert_arc_dIn hab_notP]
              constructor
              · rintro ⟨hx, h⟩; have hxb : x ≠ b := fun hEq => hb_notj (hEq ▸ hx)
                rw [if_neg hxb] at h; exact ⟨hx, by omega⟩
              · rintro ⟨hx, h⟩; have hxb : x ≠ b := fun hEq => hb_notj (hEq ▸ hx)
                rw [if_neg hxb]; exact ⟨hx, by omega⟩
            rw [heq, if_neg hji, add_zero]
        rw [hout_j, hin_j, hPbal j]
      · intro j
        have hout_j : ((Vc j).filter (fun u => dOut P' u = 1)).card ≤
            ((Vc j).filter (fun u => dOut P u = 1)).card + if j = i then 1 else 0 := by
          by_cases hji : j = i
          · subst hji
            have hsub' : (Vc j).filter (fun u => dOut P' u = 1) ⊆
                insert a ((Vc j).filter (fun u => dOut P u = 1)) := by
              intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxV, hd⟩
              rw [insert_arc_dOut hab_notP] at hd
              by_cases hxa : x = a
              · exact Finset.mem_insert.mpr (Or.inl hxa)
              · rw [if_neg hxa] at hd; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hxV, by omega⟩))
            rw [if_pos rfl]; exact (Finset.card_le_card hsub').trans (Finset.card_insert_le _ _)
          · have ha_notj : a ∉ Vc j := Finset.disjoint_left.mp (hVc_disj i j (Ne.symm hji)) ha_Vc
            have hsub' : (Vc j).filter (fun u => dOut P' u = 1) ⊆ (Vc j).filter (fun u => dOut P u = 1) := by
              intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxV, hd⟩
              rw [insert_arc_dOut hab_notP] at hd
              have hxa : x ≠ a := fun hEq => ha_notj (hEq ▸ hxV)
              rw [if_neg hxa] at hd; exact Finset.mem_filter.mpr ⟨hxV, by omega⟩
            rw [if_neg hji, add_zero]; exact Finset.card_le_card hsub'
        have := hPcap j; split_ifs at this hout_j ⊢ <;> omega
      · intro x hx
        rw [insert_arc_dOut hab_notP]
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · simp [ha0]
        · have hx1 := hPT x hxT
          have hxa : x ≠ a := fun h => by rw [h] at hx1; omega
          simp [hxa, hx1]

private lemma absorb_bad_in_cluster_loc {L m : ℕ} (hL : 0 < L) {ε d η β_cur : ℝ}
    {D D_avail : Finset (V × V)}
    (hD_loopless : IsLooplessDigraph D) (hsub : D_avail ⊆ D)
    (hdiff : ∀ v : V, (dIn (D \ D_avail) v : ℝ) ≤ η * (m : ℝ))
    {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i, Disjoint V0 (Vc i))
    (i : Fin L)
    (hminIn : ∀ b ∈ Vc (cycSucc hL i), (d - ε) * (m : ℝ) ≤ (pairArcCard D (Vc i) {b} : ℝ))
    {P0 : Finset (V × V)}
    (hP0_sub : P0 ⊆ D_avail)
    (hP0_on : ∀ v ∈ V0, dOut P0 v = 1 ∧ dIn P0 v = 1)
    (hP0_off : ∀ v ∉ V0, dOut P0 v ≤ 1 ∧ dIn P0 v ≤ 1)
    (hP0_acyc : NoClosedCycle P0)
    (hP0_bal : ∀ j : Fin L,
      ((Vc j).filter (fun u => dOut P0 u = 1)).card =
        ((Vc (cycSucc hL j)).filter (fun w => dIn P0 w = 1)).card)
    (hP0_out_cap : ∀ j : Fin L,
      (((Vc j).filter (fun u => dOut P0 u = 1)).card : ℝ) ≤ β_cur * (m : ℝ))
    (S_bad : Finset V) (hS_sub : S_bad ⊆ Vc (cycSucc hL i))
    (hslack : (2 * β_cur + 2 * (S_bad.card : ℝ) / (m : ℝ) + ε + η) * (m : ℝ) < d * (m : ℝ))
    (hm_pos : (0 : ℝ) < (m : ℝ)) :
    ∃ P1 : Finset (V × V),
      P0 ⊆ P1 ∧ P1 ⊆ D_avail ∧
      (∀ v ∈ V0, dOut P1 v = 1 ∧ dIn P1 v = 1) ∧
      (∀ v ∉ V0, dOut P1 v ≤ 1 ∧ dIn P1 v ≤ 1) ∧
      NoClosedCycle P1 ∧
      (∀ j : Fin L,
        ((Vc j).filter (fun u => dOut P1 u = 1)).card =
          ((Vc (cycSucc hL j)).filter (fun w => dIn P1 w = 1)).card) ∧
      (∀ j : Fin L,
        ((Vc j).filter (fun u => dOut P1 u = 1)).card ≤
          ((Vc j).filter (fun u => dOut P0 u = 1)).card + if j = i then S_bad.card else 0) ∧
      (∀ b ∈ S_bad, dIn P1 b = 1) := by
  induction S_bad using Finset.induction_on with
  | empty =>
    exact ⟨P0, Finset.Subset.refl _, hP0_sub, hP0_on, hP0_off, hP0_acyc, hP0_bal,
      fun j => by simp, fun _ h => absurd h (Finset.not_mem_empty _)⟩
  | @insert b T hbT ih =>
    have hT_sub : T ⊆ Vc (cycSucc hL i) := (Finset.subset_insert b T).trans hS_sub
    have hb_Vc : b ∈ Vc (cycSucc hL i) := hS_sub (Finset.mem_insert_self b T)
    have hT_card : (insert b T).card = T.card + 1 := Finset.card_insert_of_not_mem hbT
    have hslack_T : (2 * β_cur + 2 * (T.card : ℝ) / (m : ℝ) + ε + η) * (m : ℝ) < d * (m : ℝ) := by
      have hle : (T.card : ℝ) ≤ ((insert b T).card : ℝ) := by exact_mod_cast (by omega : T.card ≤ (insert b T).card)
      have hdiv : 2 * (T.card : ℝ) / (m : ℝ) * (m : ℝ) = 2 * (T.card : ℝ) := by field_simp
      have hdiv2 : 2 * ((insert b T).card : ℝ) / (m : ℝ) * (m : ℝ) = 2 * ((insert b T).card : ℝ) := by field_simp
      nlinarith only [hslack, hle, hdiv, hdiv2]
    rcases ih hT_sub hslack_T with ⟨P, hP0P, hPsub, hPon, hPoff, hPacyc, hPbal, hPcap, hPT⟩
    by_cases hb1 : dIn P b = 1
    · refine ⟨P, hP0P, hPsub, hPon, hPoff, hPacyc, hPbal, fun j => ?_, fun x hx => ?_⟩
      · have := hPcap j; split_ifs at this ⊢ <;> omega
      · rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hb1
        · exact hPT x hxT
    · have hb_notV0 : b ∉ V0 := Finset.disjoint_right.mp (hV0_disj (cycSucc hL i)) hb_Vc
      have hb0 : dIn P b = 0 := by have := (hPoff b hb_notV0).2; omega
      set A := Vc i
      let N_av := A.filter (fun a => (a, b) ∈ D_avail)
      let Busy := A.filter (fun a => dOut P a = 1 ∨ dIn P a = 1)
      have hNav_ge : (d - ε - η) * (m : ℝ) ≤ (N_av.card : ℝ) := by
        have hD_le : pairArcCard D A {b} ≤ N_av.card + dIn (D \ D_avail) b := by
          have hsubU : D.filter (fun e => e.1 ∈ A ∧ e.2 ∈ ({b} : Finset V)) ⊆
              N_av.image (fun a => (a, b)) ∪ (D \ D_avail).filter (fun e => e.2 = b) := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heD, he1, he2⟩
            have heb : e.2 = b := Finset.mem_singleton.mp he2
            by_cases heAv : e ∈ D_avail
            · exact Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨he1, heb ▸ heAv⟩, Prod.ext rfl heb.symm⟩)
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heD, heAv⟩, heb⟩)
          calc pairArcCard D A {b}
              ≤ (N_av.image (fun a => (a, b))).card + ((D \ D_avail).filter (fun e => e.2 = b)).card :=
                (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
            _ ≤ N_av.card + dIn (D \ D_avail) b := by
                gcongr
                · exact Finset.card_image_le
                · exact le_rfl
        have hD_leR : (pairArcCard D A {b} : ℝ) ≤ (N_av.card : ℝ) + (dIn (D \ D_avail) b : ℝ) := by
          exact_mod_cast hD_le
        have := hminIn b hb_Vc; have := hdiff b; linarith
      have hBusy_le : (Busy.card : ℝ) ≤ 2 * β_cur * (m : ℝ) + 2 * (T.card : ℝ) := by
        have hsubU : Busy ⊆ A.filter (fun a => dOut P a = 1) ∪ A.filter (fun a => dIn P a = 1) := by
          intro a ha
          rcases Finset.mem_filter.mp ha with ⟨haA, h1 | h2⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haA, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haA, h2⟩)
        have hc1 : ((A.filter (fun a => dOut P a = 1)).card : ℝ) ≤ β_cur * (m : ℝ) + (T.card : ℝ) := by
          have hcap := hPcap i; simp only [↓reduceIte] at hcap
          have h0 := hP0_out_cap i
          have hle : ((A.filter (fun a => dOut P a = 1)).card : ℝ) ≤
              (((Vc i).filter (fun u => dOut P0 u = 1)).card : ℝ) + (T.card : ℝ) := by
            exact_mod_cast hcap
          linarith
        have hc2 : ((A.filter (fun a => dIn P a = 1)).card : ℝ) ≤ β_cur * (m : ℝ) + (T.card : ℝ) := by
          have hbal_eq : (A.filter (fun a => dIn P a = 1)).card =
              ((Vc (cycPred hL i)).filter (fun u => dOut P u = 1)).card := by
            have := hPbal (cycPred hL i); rw [cycSucc_cycPred hL i] at this; exact this.symm
          rw [hbal_eq]
          have hcap := hPcap (cycPred hL i); have h0 := hP0_out_cap (cycPred hL i)
          have hle : (((Vc (cycPred hL i)).filter (fun u => dOut P u = 1)).card : ℝ) ≤
              (((Vc (cycPred hL i)).filter (fun u => dOut P0 u = 1)).card : ℝ) + (T.card : ℝ) := by
            have : ((Vc (cycPred hL i)).filter (fun u => dOut P u = 1)).card ≤
                ((Vc (cycPred hL i)).filter (fun u => dOut P0 u = 1)).card + T.card := by
              split_ifs at hcap <;> omega
            exact_mod_cast this
          linarith
        have htot : (Busy.card : ℝ) ≤ ((A.filter (fun a => dOut P a = 1)).card : ℝ) +
            ((A.filter (fun a => dIn P a = 1)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
        linarith
      have hne : (N_av \ Busy).Nonempty := by
        apply Finset.card_pos.mp
        have hle : (N_av.card : ℝ) ≤ ((N_av \ Busy).card : ℝ) + (Busy.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card (fun x hx => by
            by_cases h : x ∈ Busy
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))).trans
            (Finset.card_union_le _ _)
        have hdiv : 2 * ((insert b T).card : ℝ) / (m : ℝ) * (m : ℝ) = 2 * ((insert b T).card : ℝ) := by field_simp
        have hTle : (T.card : ℝ) ≤ ((insert b T).card : ℝ) := by exact_mod_cast (by omega : T.card ≤ (insert b T).card)
        have hposR : (0 : ℝ) < ((N_av \ Busy).card : ℝ) := by
          nlinarith only [hle, hNav_ge, hBusy_le, hslack, hdiv, hTle]
        exact_mod_cast hposR
      rcases hne with ⟨a, ha⟩
      rcases Finset.mem_sdiff.mp ha with ⟨haN, haNB⟩
      rcases Finset.mem_filter.mp haN with ⟨haA, habAv⟩
      have ha_notV0 : a ∉ V0 := Finset.disjoint_right.mp (hV0_disj i) haA
      have ha_out0 : dOut P a = 0 := by
        have hle := (hPoff a ha_notV0).1
        have hne1 : dOut P a ≠ 1 := fun h => haNB (Finset.mem_filter.mpr ⟨haA, Or.inl h⟩)
        omega
      have ha_in0 : dIn P a = 0 := by
        have hle := (hPoff a ha_notV0).2
        have hne1 : dIn P a ≠ 1 := fun h => haNB (Finset.mem_filter.mpr ⟨haA, Or.inr h⟩)
        omega
      have hab_ne : a ≠ b := hD_loopless (a, b) (hsub habAv)
      have hab_notP : (a, b) ∉ P := fun hmem => by
        have : 0 < dOut P a := Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
        omega
      have hdIn_le : ∀ w : V, dIn P w ≤ 1 := by
        intro w; by_cases hw : w ∈ V0
        · exact le_of_eq (hPon w hw).2
        · exact (hPoff w hw).2
      set P' := insert (a, b) P
      refine ⟨P', hP0P.trans (Finset.subset_insert _ _), Finset.insert_subset habAv hPsub,
        ?_, ?_, noClosedCycle_insert_of_dIn_zero hPacyc hdIn_le hab_ne ha_in0 hb0, ?_, ?_, ?_⟩
      · intro v hv
        have h1 : v ≠ a := fun h => ha_notV0 (h ▸ hv)
        have h2 : v ≠ b := fun h => hb_notV0 (h ▸ hv)
        rw [insert_arc_dOut hab_notP, insert_arc_dIn hab_notP, if_neg h1, if_neg h2]
        simpa using hPon v hv
      · intro v hv
        rw [insert_arc_dOut hab_notP, insert_arc_dIn hab_notP]
        have hle := hPoff v hv
        constructor
        · split_ifs with h1
          · subst h1; omega
          · omega
        · split_ifs with h2
          · subst h2; omega
          · omega
      · intro j
        have hout_j : ((Vc j).filter (fun u => dOut P' u = 1)).card =
            ((Vc j).filter (fun u => dOut P u = 1)).card + if j = i then 1 else 0 := by
          by_cases hji : j = i
          · subst hji
            have heq : (Vc j).filter (fun u => dOut P' u = 1) =
                insert a ((Vc j).filter (fun u => dOut P u = 1)) := by
              ext x; simp only [P', Finset.mem_filter, Finset.mem_insert, insert_arc_dOut hab_notP]
              by_cases hxa : x = a
              · subst hxa; simp [A, haA, ha_out0]
              · simp [hxa]
            rw [heq, Finset.card_insert_of_not_mem (by simp [ha_out0]), if_pos rfl]
          · have ha_notj : a ∉ Vc j := Finset.disjoint_left.mp (hVc_disj i j (Ne.symm hji)) haA
            have heq : (Vc j).filter (fun u => dOut P' u = 1) =
                (Vc j).filter (fun u => dOut P u = 1) := by
              ext x; simp only [P', Finset.mem_filter, insert_arc_dOut hab_notP]
              constructor
              · rintro ⟨hx, h⟩; have hxa : x ≠ a := fun hEq => ha_notj (hEq ▸ hx)
                rw [if_neg hxa] at h; exact ⟨hx, by omega⟩
              · rintro ⟨hx, h⟩; have hxa : x ≠ a := fun hEq => ha_notj (hEq ▸ hx)
                rw [if_neg hxa]; exact ⟨hx, by omega⟩
            rw [heq, if_neg hji, add_zero]
        have hin_j : ((Vc (cycSucc hL j)).filter (fun w => dIn P' w = 1)).card =
            ((Vc (cycSucc hL j)).filter (fun w => dIn P w = 1)).card + if j = i then 1 else 0 := by
          by_cases hji : j = i
          · subst hji
            have heq : (Vc (cycSucc hL j)).filter (fun w => dIn P' w = 1) =
                insert b ((Vc (cycSucc hL j)).filter (fun w => dIn P w = 1)) := by
              ext x; simp only [P', Finset.mem_filter, Finset.mem_insert, insert_arc_dIn hab_notP]
              by_cases hxb : x = b
              · subst hxb; simp [hb_Vc, hb0]
              · simp [hxb]
            rw [heq, Finset.card_insert_of_not_mem (by simp [hb0]), if_pos rfl]
          · have hneq : cycSucc hL i ≠ cycSucc hL j := fun h => hji (cycSucc_injective hL h).symm
            have hb_notj : b ∉ Vc (cycSucc hL j) :=
              Finset.disjoint_left.mp (hVc_disj _ _ hneq) hb_Vc
            have heq : (Vc (cycSucc hL j)).filter (fun w => dIn P' w = 1) =
                (Vc (cycSucc hL j)).filter (fun w => dIn P w = 1) := by
              ext x; simp only [P', Finset.mem_filter, insert_arc_dIn hab_notP]
              constructor
              · rintro ⟨hx, h⟩; have hxb : x ≠ b := fun hEq => hb_notj (hEq ▸ hx)
                rw [if_neg hxb] at h; exact ⟨hx, by omega⟩
              · rintro ⟨hx, h⟩; have hxb : x ≠ b := fun hEq => hb_notj (hEq ▸ hx)
                rw [if_neg hxb]; exact ⟨hx, by omega⟩
            rw [heq, if_neg hji, add_zero]
        rw [hout_j, hin_j, hPbal j]
      · intro j
        have hout_j : ((Vc j).filter (fun u => dOut P' u = 1)).card ≤
            ((Vc j).filter (fun u => dOut P u = 1)).card + if j = i then 1 else 0 := by
          by_cases hji : j = i
          · subst hji
            have hsub' : (Vc j).filter (fun u => dOut P' u = 1) ⊆
                insert a ((Vc j).filter (fun u => dOut P u = 1)) := by
              intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxV, hd⟩
              rw [insert_arc_dOut hab_notP] at hd
              by_cases hxa : x = a
              · exact Finset.mem_insert.mpr (Or.inl hxa)
              · rw [if_neg hxa] at hd; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hxV, by omega⟩))
            rw [if_pos rfl]; exact (Finset.card_le_card hsub').trans (Finset.card_insert_le _ _)
          · have ha_notj : a ∉ Vc j := Finset.disjoint_left.mp (hVc_disj i j (Ne.symm hji)) haA
            have hsub' : (Vc j).filter (fun u => dOut P' u = 1) ⊆ (Vc j).filter (fun u => dOut P u = 1) := by
              intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxV, hd⟩
              rw [insert_arc_dOut hab_notP] at hd
              have hxa : x ≠ a := fun hEq => ha_notj (hEq ▸ hxV)
              rw [if_neg hxa] at hd; exact Finset.mem_filter.mpr ⟨hxV, by omega⟩
            rw [if_neg hji, add_zero]; exact Finset.card_le_card hsub'
        have := hPcap j; split_ifs at this hout_j ⊢ <;> omega
      · intro x hx
        rw [insert_arc_dIn hab_notP]
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · simp [hb0]
        · have hx1 := hPT x hxT
          have hxb : x ≠ b := fun h => by rw [h] at hx1; omega
          simp [hxb, hx1]

/-- Absorbs all two-sided degree outliers ONLY on `I_good`, preserving `dOut = 0` on
`Vc j` and `dIn = 0` on `Vc (cycSucc hL j)` for every `j ∉ I_good`. -/
lemma absorb_bad_vertices_on {L m : ℕ} (hL : 0 < L)
    {α ν τ ε d η β0 : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {D D_avail : Finset (V × V)}
    (hD_loopless : IsLooplessDigraph D) (hsub : D_avail ⊆ D)
    (hdiff : ∀ v : V, (dOut (D \ D_avail) v : ℝ) ≤ η * (m : ℝ) ∧
      (dIn (D \ D_avail) v : ℝ) ≤ η * (m : ℝ))
    {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)}
    (hsetup : IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R)
    (hslack : 2 * β0 + 13 * ε + η < d)
    (I_good : Finset (Fin L))
    {P0 : Finset (V × V)}
    (hP0_sub : P0 ⊆ D_avail)
    (hP0_on : ∀ v ∈ V0, dOut P0 v = 1 ∧ dIn P0 v = 1)
    (hP0_off : ∀ v ∉ V0, dOut P0 v ≤ 1 ∧ dIn P0 v ≤ 1)
    (hP0_acyc : NoClosedCycle P0)
    (hP0_bal : ∀ j : Fin L,
      ((Vc j).filter (fun u => dOut P0 u = 1)).card =
        ((Vc (cycSucc hL j)).filter (fun w => dIn P0 w = 1)).card)
    (hP0_cap : ∀ j : Fin L,
      (((Vc j).filter (fun u => dOut P0 u = 1)).card : ℝ) ≤ β0 * (m : ℝ))
    (hP0_avoid : ∀ j ∉ I_good,
      (∀ u ∈ Vc j, dOut P0 u = 0) ∧ (∀ w ∈ Vc (cycSucc hL j), dIn P0 w = 0)) :
    ∃ P1 : Finset (V × V),
      P0 ⊆ P1 ∧ P1 ⊆ D_avail ∧
      (∀ v ∈ V0, dOut P1 v = 1 ∧ dIn P1 v = 1) ∧
      (∀ v ∉ V0, dOut P1 v ≤ 1 ∧ dIn P1 v ≤ 1) ∧
      NoClosedCycle P1 ∧
      (∀ j : Fin L,
        ((Vc j).filter (fun u => dOut P1 u = 1)).card =
          ((Vc (cycSucc hL j)).filter (fun w => dIn P1 w = 1)).card) ∧
      (∀ j : Fin L,
        (((Vc j).filter (fun u => dOut P1 u = 1)).card : ℝ) ≤ (β0 + 4 * ε) * (m : ℝ)) ∧
      (∀ j ∉ I_good,
        (∀ u ∈ Vc j, dOut P1 u = 0) ∧ (∀ w ∈ Vc (cycSucc hL j), dIn P1 w = 0)) ∧
      (∀ j ∈ I_good, ∀ a ∈ Vc j, dOut P1 a = 0 →
        |(pairArcCard D {a} (Vc (cycSucc hL j)) : ℝ) -
          pairDensity D (Vc j) (Vc (cycSucc hL j)) * (m : ℝ)| ≤ ε * (m : ℝ)) ∧
      (∀ j ∈ I_good, ∀ b ∈ Vc (cycSucc hL j), dIn P1 b = 0 →
        |(pairArcCard D (Vc j) {b} : ℝ) -
          pairDensity D (Vc j) (Vc (cycSucc hL j)) * (m : ℝ)| ≤ ε * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hsetup.1
  have hVc_card := hsetup.2.1
  have hVc_disj := hsetup.2.2.1
  have hV0_disj := hsetup.2.2.2.1
  have hR_reg := hsetup.2.2.2.2.2.2.2.2.2.1
  have hcyc_R := hsetup.2.2.2.2.2.2.2.2.2.2.1
  have hminOut := hsetup.2.2.2.2.2.2.2.2.2.2.2.1
  have hminIn := hsetup.2.2.2.2.2.2.2.2.2.2.2.2
  let BadOut : Fin L → Finset V := fun j =>
    (Vc j).filter (fun a => ε * (m : ℝ) <
      |(pairArcCard D {a} (Vc (cycSucc hL j)) : ℝ) -
        pairDensity D (Vc j) (Vc (cycSucc hL j)) * (m : ℝ)|)
  let BadIn : Fin L → Finset V := fun j =>
    (Vc (cycSucc hL j)).filter (fun b => ε * (m : ℝ) <
      |(pairArcCard D (Vc j) {b} : ℝ) -
        pairDensity D (Vc j) (Vc (cycSucc hL j)) * (m : ℝ)|)
  have hBadOut_lt : ∀ j : Fin L, ((BadOut j).card : ℝ) < 2 * ε * (m : ℝ) := by
    intro j
    have h := card_bad_out_twoSided_lt hε hε1 (by rw [hVc_card]; exact hsetup.1)
      (by rw [hVc_card]; exact hsetup.1) (hR_reg _ (hcyc_R j)).1
    simpa only [BadOut, hVc_card] using h
  have hBadIn_lt : ∀ j : Fin L, ((BadIn j).card : ℝ) < 2 * ε * (m : ℝ) := by
    intro j
    have h := card_bad_in_twoSided_lt hε hε1 (by rw [hVc_card]; exact hsetup.1)
      (by rw [hVc_card]; exact hsetup.1) (hR_reg _ (hcyc_R j)).1
    simpa only [BadIn, hVc_card] using h
  suffices hstep : ∀ (I : Finset (Fin L)), I ⊆ I_good →
      ∃ P : Finset (V × V),
        P0 ⊆ P ∧ P ⊆ D_avail ∧
        (∀ v ∈ V0, dOut P v = 1 ∧ dIn P v = 1) ∧
        (∀ v ∉ V0, dOut P v ≤ 1 ∧ dIn P v ≤ 1) ∧
        NoClosedCycle P ∧
        (∀ j : Fin L,
          ((Vc j).filter (fun u => dOut P u = 1)).card =
            ((Vc (cycSucc hL j)).filter (fun w => dIn P w = 1)).card) ∧
        (∀ j : Fin L,
          (((Vc j).filter (fun u => dOut P u = 1)).card : ℝ) ≤
            (β0 + if j ∈ I then 4 * ε else 0) * (m : ℝ)) ∧
        (∀ j ∉ I, ((Vc j).filter (fun u => dOut P u = 1)).card ≤
          ((Vc j).filter (fun u => dOut P0 u = 1)).card) ∧
        (∀ j ∈ I, (∀ a ∈ BadOut j, dOut P a = 1) ∧ (∀ b ∈ BadIn j, dIn P b = 1)) by
    rcases hstep I_good Finset.Subset.rfl with ⟨P1, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨P1, h1, h2, h3, h4, h5, h6, ?_, ?_, ?_, ?_⟩
    · intro j; have := h7 j; split_ifs at this
      · exact this
      · nlinarith only [this, hε, hm_pos]
    · intro j hj
      have hcard0 : ((Vc j).filter (fun u => dOut P0 u = 1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u hu; rw [(hP0_avoid j hj).1 u hu]; omega
      have hcard1 : ((Vc j).filter (fun u => dOut P1 u = 1)).card = 0 := by
        have := h8 j hj; omega
      have hcard1_in : ((Vc (cycSucc hL j)).filter (fun w => dIn P1 w = 1)).card = 0 := by
        rw [← h6 j]; exact hcard1
      constructor
      · intro u hu
        have hle := (h4 u (Finset.disjoint_right.mp (hV0_disj j) hu)).1
        have hne1 : dOut P1 u ≠ 1 := by
          intro h1'; exact Finset.not_mem_empty _ (Finset.card_eq_zero.mp hcard1 ▸ Finset.mem_filter.mpr ⟨hu, h1'⟩)
        omega
      · intro w hw
        have hle := (h4 w (Finset.disjoint_right.mp (hV0_disj (cycSucc hL j)) hw)).2
        have hne1 : dIn P1 w ≠ 1 := by
          intro h1'; exact Finset.not_mem_empty _ (Finset.card_eq_zero.mp hcard1_in ▸ Finset.mem_filter.mpr ⟨hw, h1'⟩)
        omega
    · intro j hj a haVc ha0
      by_contra hgt; push_neg at hgt
      have := (h9 j hj).1 a (Finset.mem_filter.mpr ⟨haVc, hgt⟩); omega
    · intro j hj b hbVc hb0
      by_contra hgt; push_neg at hgt
      have := (h9 j hj).2 b (Finset.mem_filter.mpr ⟨hbVc, hgt⟩); omega
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨P0, Finset.Subset.refl _, hP0_sub, hP0_on, hP0_off, hP0_acyc, hP0_bal,
      fun j => by simpa using hP0_cap j, fun _ _ => le_rfl, fun _ h => absurd h (Finset.not_mem_empty _)⟩
  | @insert i I' hiI' ih =>
    intro hsubI
    rcases ih ((Finset.subset_insert i I').trans hsubI) with
      ⟨P, hP0P, hPsub, hPon, hPoff, hPacyc, hPbal, hPcap, hPstay, hPbad⟩
    have hPcap_ub : ∀ j : Fin L, (((Vc j).filter (fun u => dOut P u = 1)).card : ℝ) ≤ (β0 + 4 * ε) * (m : ℝ) := by
      intro j; have := hPcap j; split_ifs at this
      · exact this
      · nlinarith only [this, hε, hm_pos]
    have hdiv_out : 2 * ((BadOut i).card : ℝ) / (m : ℝ) * (m : ℝ) = 2 * ((BadOut i).card : ℝ) := by field_simp
    have hslack1 : (2 * (β0 + 4 * ε) + 2 * ((BadOut i).card : ℝ) / (m : ℝ) + ε + η) * (m : ℝ) < d * (m : ℝ) := by
      have hbo := hBadOut_lt i; nlinarith only [hslack, hbo, hdiv_out, hm_pos]
    rcases absorb_bad_out_cluster_loc hL hD_loopless hsub (fun v => (hdiff v).1) hVc_disj hV0_disj i
        (hminOut i) hPsub hPon hPoff hPacyc hPbal hPcap_ub (BadOut i) (Finset.filter_subset _ _)
        hslack1 hm_pos with
      ⟨P', hPP', hP'sub, hP'on, hP'off, hP'acyc, hP'bal, hP'cap, hP'badOut⟩
    have hP'cap_ub : ∀ j : Fin L, (((Vc j).filter (fun u => dOut P' u = 1)).card : ℝ) ≤ (β0 + 4 * ε) * (m : ℝ) := by
      intro j
      have h1 : (((Vc j).filter (fun u => dOut P' u = 1)).card : ℝ) ≤
          (((Vc j).filter (fun u => dOut P u = 1)).card : ℝ) + if j = i then ((BadOut i).card : ℝ) else 0 := by
        have := hP'cap j; split_ifs at this ⊢ <;> exact_mod_cast this
      by_cases hji : j = i
      · subst hji; rw [if_pos rfl] at h1
        have h2 := hPcap j; rw [if_neg hiI', add_zero] at h2
        have h3 := hBadOut_lt j; nlinarith only [h1, h2, h3, hε, hm_pos]
      · rw [if_neg hji, add_zero] at h1; exact h1.trans (hPcap_ub j)
    have hdiv_in : 2 * ((BadIn i).card : ℝ) / (m : ℝ) * (m : ℝ) = 2 * ((BadIn i).card : ℝ) := by field_simp
    have hslack2 : (2 * (β0 + 4 * ε) + 2 * ((BadIn i).card : ℝ) / (m : ℝ) + ε + η) * (m : ℝ) < d * (m : ℝ) := by
      have hbi := hBadIn_lt i; nlinarith only [hslack, hbi, hdiv_in, hm_pos]
    rcases absorb_bad_in_cluster_loc hL hD_loopless hsub (fun v => (hdiff v).2) hVc_disj hV0_disj i
        (hminIn i) hP'sub hP'on hP'off hP'acyc hP'bal hP'cap_ub (BadIn i) (Finset.filter_subset _ _)
        hslack2 hm_pos with
      ⟨P'', hP'P'', hP''sub, hP''on, hP''off, hP''acyc, hP''bal, hP''cap, hP''badIn⟩
    have hmono_out : ∀ {Q1 Q2 : Finset (V × V)} {v : V}, Q1 ⊆ Q2 → dOut Q2 v ≤ 1 → dOut Q1 v = 1 → dOut Q2 v = 1 := by
      intro Q1 Q2 v hsubQ hle h1
      have hge : dOut Q1 v ≤ dOut Q2 v := Finset.card_le_card (Finset.filter_subset_filter _ hsubQ)
      omega
    have hmono_in : ∀ {Q1 Q2 : Finset (V × V)} {v : V}, Q1 ⊆ Q2 → dIn Q2 v ≤ 1 → dIn Q1 v = 1 → dIn Q2 v = 1 := by
      intro Q1 Q2 v hsubQ hle h1
      have hge : dIn Q1 v ≤ dIn Q2 v := Finset.card_le_card (Finset.filter_subset_filter _ hsubQ)
      omega
    refine ⟨P'', hP0P.trans (hPP'.trans hP'P''), hP''sub, hP''on, hP''off, hP''acyc, hP''bal, ?_, ?_, ?_⟩
    · intro j
      have h2 := hP''cap j; have h1 := hP'cap j; have h0 := hPcap j
      by_cases hji : j = i
      · subst hji
        simp only [Finset.mem_insert_self, ↓reduceIte] at h2 h1 ⊢
        rw [if_neg hiI', add_zero] at h0
        have hle : (((Vc j).filter (fun u => dOut P'' u = 1)).card : ℝ) ≤
            (((Vc j).filter (fun u => dOut P u = 1)).card : ℝ) + ((BadOut j).card : ℝ) + ((BadIn j).card : ℝ) := by
          have : ((Vc j).filter (fun u => dOut P'' u = 1)).card ≤
              ((Vc j).filter (fun u => dOut P u = 1)).card + (BadOut j).card + (BadIn j).card := by omega
          exact_mod_cast this
        have ho := hBadOut_lt j; have hi := hBadIn_lt j; nlinarith only [hle, h0, ho, hi]
      · rw [if_neg hji, add_zero] at h2 h1
        have hiff : j ∈ insert i I' ↔ j ∈ I' := by simp [hji]
        have hleP : (((Vc j).filter (fun u => dOut P'' u = 1)).card : ℝ) ≤
            (((Vc j).filter (fun u => dOut P u = 1)).card : ℝ) := by exact_mod_cast (h2.trans h1)
        by_cases hjI : j ∈ I'
        · rw [if_pos (hiff.mpr hjI)]; rw [if_pos hjI] at h0; exact hleP.trans h0
        · rw [if_neg (fun h => hjI (hiff.mp h))]; rw [if_neg hjI] at h0; exact hleP.trans h0
    · intro j hj
      have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self i I')
      have hjI' : j ∉ I' := fun h => hj (Finset.mem_insert_of_mem h)
      have h2 := hP''cap j; have h1 := hP'cap j
      rw [if_neg hji, add_zero] at h2 h1
      exact (h2.trans h1).trans (hPstay j hjI')
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjI'
      · refine ⟨fun a ha => hmono_out hP'P'' (hP''off a (Finset.disjoint_right.mp (hV0_disj j) (Finset.filter_subset _ _ ha))).1 (hP'badOut a ha),
          hP''badIn⟩
      · refine ⟨fun a ha => hmono_out (hPP'.trans hP'P'') (hP''off a (Finset.disjoint_right.mp (hV0_disj j) (Finset.filter_subset _ _ ha))).1 ((hPbad j hjI').1 a ha),
          fun b hb => hmono_in (hPP'.trans hP'P'') (hP''off b (Finset.disjoint_right.mp (hV0_disj (cycSucc hL j)) (Finset.filter_subset _ _ hb))).2 ((hPbad j hjI').2 b hb)⟩

/-! ### Part 2: Acyclic entry matching `M_{a_k}` -/

/-- `reachesIn P k x y` means there is a directed walk of length `k` from `x` to `y` in `P`. -/
def reachesIn (P : Finset (V × V)) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ w, reachesIn P k x w ∧ (w, y) ∈ P

private lemma reachesIn_unique_start {P : Finset (V × V)}
    (hdIn_le : ∀ w : V, dIn P w ≤ 1)
    {v1 v2 : V} (hv1 : dIn P v1 = 0) (hv2 : dIn P v2 = 0) :
    ∀ {k1 k2 : ℕ} {u : V}, reachesIn P k1 v1 u → reachesIn P k2 v2 u → v1 = v2 := by
  intro k1
  induction k1 with
  | zero =>
    intro k2 u h1 h2
    rcases h1 with rfl
    cases k2 with
    | zero => exact h2.symm
    | succ k2' =>
      rcases h2 with ⟨w, _, hwu⟩
      exfalso
      have hpos : 0 < dIn P v1 := Finset.card_pos.mpr ⟨(w, v1), Finset.mem_filter.mpr ⟨hwu, rfl⟩⟩
      omega
  | succ k1' ih =>
    intro k2 u h1 h2
    rcases h1 with ⟨w1, h1', hw1u⟩
    cases k2 with
    | zero =>
      rcases h2 with rfl
      exfalso
      have hpos : 0 < dIn P v2 := Finset.card_pos.mpr ⟨(w1, v2), Finset.mem_filter.mpr ⟨hw1u, rfl⟩⟩
      omega
    | succ k2' =>
      rcases h2 with ⟨w2, h2', hw2u⟩
      have hw : w1 = w2 := by
        have hEq := Finset.card_le_one.mp (hdIn_le u)
          (w1, u) (Finset.mem_filter.mpr ⟨hw1u, rfl⟩)
          (w2, u) (Finset.mem_filter.mpr ⟨hw2u, rfl⟩)
        exact congrArg Prod.fst hEq
      subst hw
      exact ih h1' h2'

/-- Builds a perfect matching `M_ak ⊆ D_avail` between `A` and `B` (`|A| = |B| = m`,
disjoint) such that `NoClosedCycle (P_rest ∪ M_ak)` whenever `NoClosedCycle P_rest`,
`dOut P_rest = 0` on `A`, `dIn P_rest = 0` on `B`, and `U_in = {u ∈ A | dIn P_rest u = 1}`
has size at most `(d / 8) * m`. -/
lemma build_acyclic_entry_matching {m : ℕ} {ε_low d : ℝ}
    (hε : 0 < ε_low) (hd : 0 < d) (hd1 : d < 1) (hεd : 40 * ε_low ≤ d) (hm_pos : 1 ≤ m)
    {D_avail P_rest : Finset (V × V)} {A B : Finset V}
    (hA : A.card = m) (hB : B.card = m) (hAB_disj : Disjoint A B)
    (hreg : IsLowerSuperregular ε_low d D_avail A B)
    (hP_acyc : NoClosedCycle P_rest)
    (hP_deg : ∀ v : V, dOut P_rest v ≤ 1 ∧ dIn P_rest v ≤ 1)
    (hP_outA : ∀ u ∈ A, dOut P_rest u = 0)
    (hP_inB : ∀ v ∈ B, dIn P_rest v = 0)
    (hUin_le : (((A.filter (fun u => dIn P_rest u = 1)).card : ℝ)) ≤ (d / 8) * (m : ℝ)) :
    ∃ M : Finset (V × V),
      M ⊆ D_avail ∧
      (∀ e ∈ M, e.1 ∈ A ∧ e.2 ∈ B) ∧
      IsPerfectMatchingBetween M A B ∧
      (∀ a ∈ A, dOut M a = 1) ∧ (∀ a ∉ A, dOut M a = 0) ∧
      (∀ b ∈ B, dIn M b = 1) ∧ (∀ b ∉ B, dIn M b = 0) ∧
      NoClosedCycle (P_rest ∪ M) := by
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  set U_in : Finset V := A.filter (fun u => dIn P_rest u = 1)
  set V_back : Finset V := B.filter (fun v => ∃ k : ℕ, ∃ u ∈ U_in, reachesIn P_rest k v u)
  have hVback_le : V_back.card ≤ U_in.card := by
    have hex : ∀ v : V, v ∈ V_back → ∃ u ∈ U_in, ∃ k : ℕ, reachesIn P_rest k v u := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨k, u, hu, hr⟩
      exact ⟨u, hu, k, hr⟩
    let f : V → V := fun v => if hv : v ∈ V_back then Classical.choose (hex v hv) else v
    refine Finset.card_le_card_of_injOn f (fun v hv => ?_) (fun v1 hv1 v2 hv2 hf => ?_)
    · dsimp only [f]; rw [dif_pos hv]; exact (Classical.choose_spec (hex v hv)).1
    · dsimp only [f] at hf
      have hv1' : v1 ∈ V_back := Finset.mem_coe.mp hv1
      have hv2' : v2 ∈ V_back := Finset.mem_coe.mp hv2
      rw [dif_pos hv1', dif_pos hv2'] at hf
      rcases (Classical.choose_spec (hex v1 hv1')).2 with ⟨k1, hr1⟩
      rcases (Classical.choose_spec (hex v2 hv2')).2 with ⟨k2, hr2⟩
      rw [← hf] at hr2
      exact reachesIn_unique_start (fun w => (hP_deg w).2)
        (hP_inB v1 (Finset.mem_filter.mp hv1').1) (hP_inB v2 (Finset.mem_filter.mp hv2').1) hr1 hr2
  -- Greedy injection `U_in → B \ V_back` inside `D_avail`
  have hgreedy : ∀ S : Finset V, S ⊆ U_in →
      ∃ f : V → V,
        (∀ u ∈ S, f u ∈ B \ V_back ∧ (u, f u) ∈ D_avail) ∧
        Set.InjOn f S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _; exact ⟨id, fun _ h => absurd h (Finset.not_mem_empty _), by simp⟩
    | @insert u T huT ih =>
      intro hsubS
      rcases ih ((Finset.subset_insert u T).trans hsubS) with ⟨f, hf, hfinj⟩
      have huA : u ∈ A := Finset.filter_subset _ _ (hsubS (Finset.mem_insert_self u T))
      set N_u := B.filter (fun b => (u, b) ∈ D_avail)
      have hNu_ge : (d - ε_low) * (m : ℝ) ≤ (N_u.card : ℝ) := by
        have h1 := hreg.2.1 u huA
        rw [hB] at h1
        have heq : pairArcCard D_avail {u} B = N_u.card := by
          unfold pairArcCard
          refine Finset.card_bij (fun e _ => e.2)
            (fun e he => by
              rcases Finset.mem_filter.mp he with ⟨heAv, h1', h2'⟩
              have he1 : e.1 = u := Finset.mem_singleton.mp h1'
              exact Finset.mem_filter.mpr ⟨h2', by rwa [show (u, e.2) = e from Prod.ext he1.symm rfl]⟩)
            (fun e1 he1 e2 he2 h2 => Prod.ext
              ((Finset.mem_singleton.mp (Finset.mem_filter.mp he1).2.1).trans
                (Finset.mem_singleton.mp (Finset.mem_filter.mp he2).2.1).symm) h2)
            (fun b hb => ⟨(u, b), Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hb).2, Finset.mem_singleton_self u, (Finset.mem_filter.mp hb).1⟩, rfl⟩)
        rw [← heq]; exact h1
      set ForbB := V_back ∪ T.image f
      have hForbB_le : (ForbB.card : ℝ) ≤ (d / 4) * (m : ℝ) := by
        have hc1 : ForbB.card ≤ V_back.card + (T.image f).card := Finset.card_union_le _ _
        have hc2 : (T.image f).card ≤ T.card := Finset.card_image_le
        have hc3 : T.card ≤ U_in.card := Finset.card_le_card ((Finset.subset_insert u T).trans hsubS)
        have hc : ForbB.card ≤ U_in.card + U_in.card := by omega
        have hcR : (ForbB.card : ℝ) ≤ (U_in.card : ℝ) + (U_in.card : ℝ) := by exact_mod_cast hc
        linarith
      have hne : (N_u \ ForbB).Nonempty := by
        apply Finset.card_pos.mp
        have hle : (N_u.card : ℝ) ≤ ((N_u \ ForbB).card : ℝ) + (ForbB.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card (fun x hx => by
            by_cases h : x ∈ ForbB
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))).trans
            (Finset.card_union_le _ _)
        have hposR : (0 : ℝ) < ((N_u \ ForbB).card : ℝ) := by nlinarith only [hle, hNu_ge, hForbB_le, hεd, hd, hm_posR]
        exact_mod_cast hposR
      rcases hne with ⟨b, hb⟩
      rcases Finset.mem_sdiff.mp hb with ⟨hbN, hbNF⟩
      rcases Finset.mem_filter.mp hbN with ⟨hbB, hubAv⟩
      refine ⟨fun x => if x = u then b else f x, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · simp only [↓reduceIte]
          exact ⟨Finset.mem_sdiff.mpr ⟨hbB, fun h => hbNF (Finset.mem_union_left _ h)⟩, hubAv⟩
        · have hxu : x ≠ u := fun h => huT (h ▸ hxT)
          simp only [if_neg hxu]; exact hf x hxT
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        by_cases hxu : x = u <;> by_cases hyu : y = u
        · exact hxu.trans hyu.symm
        · have hyT : y ∈ T := hy.resolve_left hyu
          simp only [if_pos hxu, if_neg hyu] at hxy
          exact absurd (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hyT, hxy.symm⟩)) hbNF
        · have hxT : x ∈ T := hx.resolve_left hxu
          simp only [if_neg hxu, if_pos hyu] at hxy
          exact absurd (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxT, hxy⟩)) hbNF
        · have hxT : x ∈ T := hx.resolve_left hxu
          have hyT : y ∈ T := hy.resolve_left hyu
          simp only [if_neg hxu, if_neg hyu] at hxy
          exact hfinj hxT hyT hxy
  rcases hgreedy U_in Finset.Subset.rfl with ⟨f, hf, hfinj⟩
  set ran : Finset V := U_in.image f
  have hran_sub : ran ⊆ B \ V_back := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩; exact (hf u hu).1
  have hran_subB : ran ⊆ B := hran_sub.trans Finset.sdiff_subset
  have hran_card : ran.card = U_in.card := Finset.card_image_of_injOn hfinj
  set A' := A \ U_in
  set B' := B \ ran
  have hA'card : A'.card = m - U_in.card := by
    rw [Finset.card_sdiff (Finset.filter_subset _ _), hA]
  have hB'card : B'.card = m - U_in.card := by
    rw [Finset.card_sdiff hran_subB, hB, hran_card]
  have hUin_le_m : U_in.card ≤ m := by
    rw [← hA]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hm'_ge_half : (1 / 2 : ℝ) * (m : ℝ) ≤ ((m - U_in.card : ℕ) : ℝ) := by
    rw [Nat.cast_sub hUin_le_m]; nlinarith only [hUin_le, hd1, hm_posR]
  have hm'_pos : 1 ≤ m - U_in.card := by
    have : (0 : ℝ) < ((m - U_in.card : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hreg' : IsLowerSuperregular (2 * ε_low) (d / 2) D_avail A' B' := by
    refine ⟨?_, ?_, ?_⟩
    · intro X Y hX hY hXsz hYsz
      rw [hA'card] at hXsz; rw [hB'card] at hYsz
      have hX_ge : ε_low * (A.card : ℝ) ≤ (X.card : ℝ) := by
        rw [hA]; nlinarith only [hXsz, hm'_ge_half, hε]
      have hY_ge : ε_low * (B.card : ℝ) ≤ (Y.card : ℝ) := by
        rw [hB]; nlinarith only [hYsz, hm'_ge_half, hε]
      have h1 := hreg.1 X Y (hX.trans Finset.sdiff_subset) (hY.trans Finset.sdiff_subset) hX_ge hY_ge
      linarith
    · intro a ha
      have haA : a ∈ A := Finset.sdiff_subset ha
      have h1 := hreg.2.1 a haA
      rw [hB] at h1
      have hle : pairArcCard D_avail {a} B ≤ pairArcCard D_avail {a} B' + ran.card := by
        have hsubU : D_avail.filter (fun e => e.1 ∈ ({a} : Finset V) ∧ e.2 ∈ B) ⊆
            D_avail.filter (fun e => e.1 ∈ ({a} : Finset V) ∧ e.2 ∈ B') ∪ ran.image (fun y => (a, y)) := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heAv, h1', h2'⟩
          have hea : e.1 = a := Finset.mem_singleton.mp h1'
          by_cases h2r : e.2 ∈ ran
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.2, h2r, Prod.ext hea.symm rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heAv, h1', Finset.mem_sdiff.mpr ⟨h2', h2r⟩⟩)
        exact (Finset.card_le_card hsubU).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
      have hleR : (pairArcCard D_avail {a} B : ℝ) ≤ (pairArcCard D_avail {a} B' : ℝ) + (U_in.card : ℝ) := by
        rw [← hran_card]; exact_mod_cast hle
      have hB'le : (B'.card : ℝ) ≤ (m : ℝ) := by
        rw [hB'card]; exact_mod_cast Nat.sub_le m U_in.card
      have hpos_c : 0 ≤ d / 2 - 2 * ε_low := by linarith only [hεd, hd]
      have hmul : (d / 2 - 2 * ε_low) * (B'.card : ℝ) ≤ (d / 2 - 2 * ε_low) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hB'le hpos_c
      nlinarith only [h1, hleR, hUin_le, hmul, hε, hεd, hd, hm_posR]
    · intro b hb
      have hbB : b ∈ B := Finset.sdiff_subset hb
      have h1 := hreg.2.2 b hbB
      rw [hA] at h1
      have hle : pairArcCard D_avail A {b} ≤ pairArcCard D_avail A' {b} + U_in.card := by
        have hsubU : D_avail.filter (fun e => e.1 ∈ A ∧ e.2 ∈ ({b} : Finset V)) ⊆
            D_avail.filter (fun e => e.1 ∈ A' ∧ e.2 ∈ ({b} : Finset V)) ∪ U_in.image (fun x => (x, b)) := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heAv, h1', h2'⟩
          have heb : e.2 = b := Finset.mem_singleton.mp h2'
          by_cases h1u : e.1 ∈ U_in
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1, h1u, Prod.ext rfl heb.symm⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heAv, Finset.mem_sdiff.mpr ⟨h1', h1u⟩, h2'⟩)
        exact (Finset.card_le_card hsubU).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
      have hleR : (pairArcCard D_avail A {b} : ℝ) ≤ (pairArcCard D_avail A' {b} : ℝ) + (U_in.card : ℝ) := by
        exact_mod_cast hle
      have hA'le : (A'.card : ℝ) ≤ (m : ℝ) := by
        rw [hA'card]; exact_mod_cast Nat.sub_le m U_in.card
      have hpos_c : 0 ≤ d / 2 - 2 * ε_low := by linarith only [hεd, hd]
      have hmul : (d / 2 - 2 * ε_low) * (A'.card : ℝ) ≤ (d / 2 - 2 * ε_low) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hA'le hpos_c
      nlinarith only [h1, hleR, hUin_le, hmul, hε, hεd, hd, hm_posR]
  rcases exists_perfectMatching_of_lowerSuperregular (by positivity) (by positivity)
      (by linarith only [hεd, hd]) hm'_pos hA'card hB'card hreg' with ⟨e', he'⟩
  -- Combine `f` on `U_in` with `e'` on `A'` into a bijection `g : {a // a ∈ A} ≃ {b // b ∈ B}`
  let toFun : {a // a ∈ A} → {b // b ∈ B} := fun x =>
    if hx : x.1 ∈ U_in then ⟨f x.1, Finset.sdiff_subset (hf x.1 hx).1⟩
    else ⟨(e' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).1,
      Finset.sdiff_subset (e' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).2⟩
  have hinj : Function.Injective toFun := by
    intro x y hxy
    dsimp only [toFun] at hxy
    split_ifs at hxy with hx hy hy
    · exact Subtype.ext (hfinj hx hy (by simpa using congrArg Subtype.val hxy))
    · exfalso
      have h1 : f x.1 ∈ ran := Finset.mem_image.mpr ⟨x.1, hx, rfl⟩
      have h2 := (Finset.mem_sdiff.mp (e' ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).2).2
      exact h2 ((by simpa using congrArg Subtype.val hxy : f x.1 = _).symm ▸ h1)
    · exfalso
      have h1 : f y.1 ∈ ran := Finset.mem_image.mpr ⟨y.1, hy, rfl⟩
      have h2 := (Finset.mem_sdiff.mp (e' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).2).2
      exact h2 ((by simpa using congrArg Subtype.val hxy : _ = f y.1) ▸ h1)
    · have hval : (e' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).1 =
          (e' ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).1 := by
        simpa using congrArg Subtype.val hxy
      have hsub : e' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩ =
          e' ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩ := Subtype.ext hval
      have hx'y' := e'.injective hsub
      exact Subtype.ext (by simpa using congrArg Subtype.val hx'y')
  let g : {a // a ∈ A} ≃ {b // b ∈ B} := Equiv.ofBijective toFun
    ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, by simp [hA, hB]⟩)
  let M : Finset (V × V) := Finset.univ.image (fun x : {a // a ∈ A} => (x.1, (g x).1))
  have hM_sub : M ⊆ D_avail := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    change (x.1, (toFun x).1) ∈ D_avail
    dsimp only [toFun]; split_ifs with hx
    · exact (hf x.1 hx).2
    · exact he' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
  have hM_AB : ∀ p ∈ M, p.1 ∈ A ∧ p.2 ∈ B := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩; exact ⟨x.2, (g x).2⟩
  have hM_pm : IsPerfectMatchingBetween M A B := by
    constructor
    · intro a ha
      refine ⟨(g ⟨a, ha⟩).1, ⟨(g ⟨a, ha⟩).2, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩⟩, ?_⟩
      rintro b ⟨_, hbM⟩; rcases Finset.mem_image.mp hbM with ⟨x, _, hx⟩
      have hxa : x = ⟨a, ha⟩ := Subtype.ext ((Prod.mk.injEq ..).mp hx).1
      subst hxa; exact ((Prod.mk.injEq ..).mp hx).2.symm
    · intro b hb
      refine ⟨(g.symm ⟨b, hb⟩).1, ⟨(g.symm ⟨b, hb⟩).2,
        Finset.mem_image.mpr ⟨g.symm ⟨b, hb⟩, Finset.mem_univ _, by simp⟩⟩, ?_⟩
      rintro a ⟨_, haM⟩; rcases Finset.mem_image.mp haM with ⟨x, _, hx⟩
      have hxb : g x = ⟨b, hb⟩ := Subtype.ext ((Prod.mk.injEq ..).mp hx).2
      have hx' : x = g.symm ⟨b, hb⟩ := by rw [← hxb, Equiv.symm_apply_apply]
      subst hx'; exact ((Prod.mk.injEq ..).mp hx).1.symm
  have hM_dOut1 : ∀ a ∈ A, dOut M a = 1 := by
    intro a ha
    have heq : M.filter (fun p => p.1 = a) = {(a, (g ⟨a, ha⟩).1)} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_singleton, M, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, rfl⟩, hxa⟩; simp only at hxa; subst hxa; rfl
      · rintro rfl; exact ⟨⟨⟨a, ha⟩, rfl⟩, rfl⟩
    unfold dOut; rw [heq, Finset.card_singleton]
  have hM_dOut0 : ∀ a ∉ A, dOut M a = 0 := by
    intro a ha; rw [dOut, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hpa; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩; exact ha (hpa ▸ x.2)
  have hM_dIn1 : ∀ b ∈ B, dIn M b = 1 := by
    intro b hb
    have heq : M.filter (fun p => p.2 = b) = {((g.symm ⟨b, hb⟩).1, b)} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_singleton, M, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, rfl⟩, hxb⟩
        have hxe : g x = ⟨b, hb⟩ := Subtype.ext hxb
        have hx : x = g.symm ⟨b, hb⟩ := by rw [← hxe, Equiv.symm_apply_apply]
        subst hx; exact Prod.ext rfl hxb
      · rintro rfl; exact ⟨⟨g.symm ⟨b, hb⟩, by simp⟩, rfl⟩
    unfold dIn; rw [heq, Finset.card_singleton]
  have hM_dIn0 : ∀ b ∉ B, dIn M b = 0 := by
    intro b hb; rw [dIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hpb; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩; exact hb (hpb ▸ (g x).2)
  refine ⟨M, hM_sub, hM_AB, hM_pm, hM_dOut1, hM_dOut0, hM_dIn1, hM_dIn0, ?_⟩
  -- Proof of `NoClosedCycle (P_rest ∪ M)`
  intro W hW_ne hW_step
  set W' : Finset V := W \ (A \ U_in)
  have hW'_step : ∀ x ∈ W', ∃ y ∈ W', (x, y) ∈ P_rest ∪ M := by
    intro x hx
    rcases hW_step x (Finset.sdiff_subset hx) with ⟨y, hyW, hxy⟩
    refine ⟨y, Finset.mem_sdiff.mpr ⟨hyW, fun hyAU => ?_⟩, hxy⟩
    rcases Finset.mem_sdiff.mp hyAU with ⟨hyA, hyNotU⟩
    rcases Finset.mem_union.mp hxy with hP | hM
    · have hpos : 0 < dIn P_rest y := Finset.card_pos.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hP, rfl⟩⟩
      have hle := (hP_deg y).2
      exact hyNotU (Finset.mem_filter.mpr ⟨hyA, by omega⟩)
    · exact Finset.disjoint_left.mp hAB_disj hyA (hM_AB (x, y) hM).2
  have hW'_ne : W'.Nonempty := by
    rcases hW_ne with ⟨x, hxW⟩
    by_cases hxAU : x ∈ A \ U_in
    · rcases hW_step x hxW with ⟨y, hyW, hxy⟩
      have hyNotAU : y ∉ A \ U_in := by
        intro hyAU
        rcases Finset.mem_sdiff.mp hyAU with ⟨hyA, hyNotU⟩
        rcases Finset.mem_union.mp hxy with hP | hM
        · have hpos : 0 < dIn P_rest y := Finset.card_pos.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hP, rfl⟩⟩
          have hle := (hP_deg y).2
          exact hyNotU (Finset.mem_filter.mpr ⟨hyA, by omega⟩)
        · exact Finset.disjoint_left.mp hAB_disj hyA (hM_AB (x, y) hM).2
      exact ⟨y, Finset.mem_sdiff.mpr ⟨hyW, hyNotAU⟩⟩
    · exact ⟨x, Finset.mem_sdiff.mpr ⟨hxW, hxAU⟩⟩
  by_cases hhit : (W' ∩ U_in).Nonempty
  · rcases hhit with ⟨u0, hu0⟩
    rcases Finset.mem_inter.mp hu0 with ⟨hu0W', hu0U⟩
    have hu0A : u0 ∈ A := Finset.filter_subset _ _ hu0U
    rcases hW'_step u0 hu0W' with ⟨v0, hv0W', hu0v0⟩
    have hu0v0M : (u0, v0) ∈ M := by
      rcases Finset.mem_union.mp hu0v0 with hP | hM
      · exfalso
        have hpos : 0 < dOut P_rest u0 := Finset.card_pos.mpr ⟨(u0, v0), Finset.mem_filter.mpr ⟨hP, rfl⟩⟩
        have h0 := hP_outA u0 hu0A; omega
      · exact hM
    have hv0_eq : v0 = f u0 := by
      rcases Finset.mem_image.mp hu0v0M with ⟨x, _, hx⟩
      have hxu : x = ⟨u0, hu0A⟩ := Subtype.ext ((Prod.mk.injEq ..).mp hx).1
      subst hxu
      have h2 := ((Prod.mk.injEq ..).mp hx).2
      change (toFun ⟨u0, hu0A⟩).1 = v0 at h2
      dsimp only [toFun] at h2; rw [dif_pos hu0U] at h2; exact h2.symm
    have hv0_notVback : v0 ∉ V_back := hv0_eq ▸ (Finset.mem_sdiff.mp (hf u0 hu0U).1).2
    have hv0_B : v0 ∈ B := hv0_eq ▸ (Finset.mem_sdiff.mp (hf u0 hu0U).1).1
    set Rset : Finset V := Finset.univ.filter (fun z => ∃ k : ℕ, reachesIn P_rest k v0 z)
    have hR_sub_W' : ∀ k : ℕ, ∀ z : V, reachesIn P_rest k v0 z → z ∈ W' := by
      intro k
      induction k with
      | zero => intro z hz; exact hz ▸ hv0W'
      | succ k ih =>
        intro z hz
        rcases hz with ⟨w, hrw, hwz⟩
        have hwW' := ih w hrw
        have hwNotA : w ∉ A := fun hwA => by
          have hpos : 0 < dOut P_rest w := Finset.card_pos.mpr ⟨(w, z), Finset.mem_filter.mpr ⟨hwz, rfl⟩⟩
          have h0 := hP_outA w hwA; omega
        rcases hW'_step w hwW' with ⟨z', hz'W', hwz'⟩
        have hwz'P : (w, z') ∈ P_rest := by
          rcases Finset.mem_union.mp hwz' with hP | hM
          · exact hP
          · exact absurd (hM_AB (w, z') hM).1 hwNotA
        have hzz' : z = z' := congrArg Prod.snd (Finset.card_le_one.mp (hP_deg w).1
          (w, z) (Finset.mem_filter.mpr ⟨hwz, rfl⟩)
          (w, z') (Finset.mem_filter.mpr ⟨hwz'P, rfl⟩))
        exact hzz' ▸ hz'W'
    refine hP_acyc Rset ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩⟩ ?_
    intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨k, hrk⟩
    have hzW' : z ∈ W' := hR_sub_W' k z hrk
    have hzNotU : z ∉ U_in := fun hzU =>
      hv0_notVback (Finset.mem_filter.mpr ⟨hv0_B, k, z, hzU, hrk⟩)
    have hzNotA : z ∉ A := fun hzA =>
      (Finset.mem_sdiff.mp hzW').2 (Finset.mem_sdiff.mpr ⟨hzA, hzNotU⟩)
    rcases hW'_step z hzW' with ⟨z', _, hzz'⟩
    have hzz'P : (z, z') ∈ P_rest := by
      rcases Finset.mem_union.mp hzz' with hP | hM
      · exact hP
      · exact absurd (hM_AB (z, z') hM).1 hzNotA
    exact ⟨z', Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + 1, z, hrk, hzz'P⟩, hzz'P⟩
  · refine hP_acyc W' hW'_ne fun x hx => ?_
    have hxNotA : x ∉ A := fun hxA => by
      by_cases hxU : x ∈ U_in
      · exact hhit ⟨x, Finset.mem_inter.mpr ⟨hx, hxU⟩⟩
      · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mpr ⟨hxA, hxU⟩)
    rcases hW'_step x hx with ⟨y, hyW', hxy⟩
    rcases Finset.mem_union.mp hxy with hP | hM
    · exact ⟨y, hyW', hP⟩
    · exact absurd (hM_AB (x, y) hM).1 hxNotA

/-! ### Part 3: Building the acyclic layer `L_k` containing the `C_4`-chain -/

private lemma cycShift_inj_of_lt {L : ℕ} (hL : 0 < L) (a : Fin L) {r1 r2 : ℕ}
    (hr1 : r1 < L) (hr2 : r2 < L) (h : cycShift hL a r1 = cycShift hL a r2) : r1 = r2 := by
  have hv := congrArg Fin.val h
  simp only [cycShift] at hv
  have h1 : (a.1 + r1) % L = (a.1 + r2) % L := hv
  have hlt1 : a.1 + r1 < 2 * L := by have := a.2; omega
  have hlt2 : a.1 + r2 < 2 * L := by have := a.2; omega
  by_cases c1 : a.1 + r1 < L <;> by_cases c2 : a.1 + r2 < L
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega : L ≤ a.1 + r2),
      Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rw [Nat.mod_eq_of_lt c2, Nat.mod_eq_sub_mod (by omega : L ≤ a.1 + r1),
      Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega : L ≤ a.1 + r1), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega : L ≤ a.1 + r2), Nat.mod_eq_of_lt (by omega)] at h1; omega

set_option maxHeartbeats 1200000 in
/-- Builds an acyclic layer `L_k ⊆ D_avail` covering `V0` and all clusters outside
`I_k = {cycShift a_k s | s < len_k}`, leaving `I_k` completely free (`dOut = 0` on
`Vc i` and `dIn = 0` on `Vc (cycSucc i)` for `i ∈ I_k`), and containing a full
`C_4`-prepared matching chain `φ` on `T = 2 * N_half + 2` consecutive clusters
starting at `j_exit = cycShift a_k len_k`. -/
theorem build_acyclic_layer_with_chain {L m len_k q N_half : ℕ} (hL : 0 < L)
    {α ν τ ε d η γ : ℝ} (hα : 0 < α) (hν : 0 < ν) (hτ : 0 < τ) (hε : 0 < ε) (hd : 0 < d) (hd1 : d < 1)
    (hγ_pos : 0 < γ) (hγ_le_α : γ ≤ α) (hγ_le_d : γ ≤ d)
    (hτα : τ ≤ α / 8) (hντ : ν ≤ τ)
    (hε_small : ε ≤ ν * γ / (1024 * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ)))
    (hε_half : ε ≤ 1 / 2)
    (hε_out : ε ≤ mergeEps d / 128) (hγ_out : γ ≤ mergeEps d / 8)
    (hη_out : η ≤ (mergeEps d) * (mergeEps d) / 16)
    (hη_d : η ≤ d / 16)
    (hcardV : 3 ≤ Fintype.card V)
    {D D_avail : Finset (V × V)} (hD_loopless : IsLooplessDigraph D) (hsub : D_avail ⊆ D)
    {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)}
    (hsetup : IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R)
    (hD_deg : ∀ v : V, (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) ≤ (dOut D_avail v : ℝ) ∧
      (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) ≤ (dIn D_avail v : ℝ))
    (hdiff : ∀ v : V, (dOut (D \ D_avail) v : ℝ) ≤ η * (m : ℝ) ∧
      (dIn (D \ D_avail) v : ℝ) ≤ η * (m : ℝ))
    (hm : (64 : ℝ) / γ ≤ (m : ℝ))
    (hm_d2 : 16 / (d * d) ≤ (m : ℝ))
    (hm_merge : 2 * mergeM0 hd hd1 ≤ m)
    (hq_bd : (4 * q : ℝ) ≤ (d * d / 4) * (m : ℝ))
    (a_k : Fin L) (hlen_pos : 1 ≤ len_k)
    (hforb_lt : len_k + (2 * N_half + 2) < L)
    (hforb_card : ((len_k + (2 * N_half + 2) : ℕ) : ℝ) ≤ (ν / 3) * (L : ℝ)) :
    let T := 2 * N_half + 2
    let I_k := (Finset.range len_k).image (cycShift hL a_k)
    let j_exit := cycShift hL a_k len_k
    ∃ (L_k : Finset (V × V)) (φ : ℕ → Fin m → V),
      L_k ⊆ D_avail ∧
      (∀ v ∈ V0, dOut L_k v = 1 ∧ dIn L_k v = 1) ∧
      (∀ i ∈ I_k, (∀ u ∈ Vc i, dOut L_k u = 0) ∧ (∀ w ∈ Vc (cycSucc hL i), dIn L_k w = 0)) ∧
      (∀ i ∉ I_k, (∀ u ∈ Vc i, dOut L_k u = 1) ∧ (∀ w ∈ Vc (cycSucc hL i), dIn L_k w = 1)) ∧
      NoClosedCycle L_k ∧
      (∀ r ≤ T, ∀ i : Fin m, φ r i ∈ Vc (cycShift hL j_exit r)) ∧
      (∀ r ≤ T, Function.Injective (φ r)) ∧
      (∀ r ≤ T, ∀ v ∈ Vc (cycShift hL j_exit r), ∃ i : Fin m, φ r i = v) ∧
      (∀ r < T, ∀ i : Fin m, (φ r i, φ (r + 1) i) ∈ L_k) ∧
      (∀ (r : Fin T) (p : Fin m × Fin m), p ∈ chunkPairs m q N_half r →
        (φ r.1 p.1, φ (r.1 + 1) p.2) ∈ D_avail \ L_k ∧
        (φ r.1 p.2, φ (r.1 + 1) p.1) ∈ D_avail \ L_k) := by
  intro T I_k j_exit
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hsetup.1
  have hVc_card := hsetup.2.1
  have hVc_disj := hsetup.2.2.1
  have hV0_disj := hsetup.2.2.2.1
  have hcover := hsetup.2.2.2.2.2.1
  set ε_out : ℝ := mergeEps d
  have hε_out0 : 0 < ε_out := by unfold ε_out mergeEps; positivity
  have hε_out_le_d : ε_out ≤ d / 100 := by
    unfold ε_out mergeEps
    have h1 : d ^ 10 ≤ d := by
      have : d ^ 9 ≤ 1 := pow_le_one₀ hd.le hd1.le
      calc d ^ 10 = d * d ^ 9 := by ring
        _ ≤ d * 1 := by nlinarith
        _ = d := by ring
    linarith
  have hε_out1 : ε_out < 1 := by linarith
  -- 1. Build lower-superregularity of `D_avail` on every cyclic pair `(Vc i, Vc (cycSucc i))`
  set ε_low : ℝ := d / 40
  have hε_low0 : 0 < ε_low := by unfold ε_low; positivity
  have hreg_all : ∀ i : Fin L, IsLowerSuperregular ε_low d D_avail (Vc i) (Vc (cycSucc hL i)) := by
    intro i
    refine lowerSuperreg_of_blowup_subset hL hε hd (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hsub hdiff hsetup i Finset.Subset.rfl Finset.Subset.rfl (hVc_card i) (hVc_card _) le_rfl
      (by simp) hε_low0 ?_ ?_ ?_
    · unfold ε_low; linarith only [hε_out, hε_out_le_d, hd]
    · unfold ε_low
      have h1 : ε_out * ε_out ≤ (d / 100) * (d / 100) := by nlinarith only [hε_out0, hε_out_le_d]
      nlinarith only [hη_out, h1, hd]
    · unfold ε_low
      have h1 : η ≤ ε_out / 16 := by nlinarith only [hη_out, hε_out0, hε_out1]
      linarith only [hε_out, h1, hε_out_le_d, hd]
  -- 2. Build `C_4`-prepared matching chain `φ` starting at `j_exit`
  rcases build_c4_matching_chain hL hε_low0 hd hd1 (by unfold ε_low; linarith) hsetup.1 hq_bd hm_d2
      hVc_card hreg_all j_exit with
    ⟨φ, hφ_mem, hφ_inj, hφ_surj, hφ_arc, hφ_c4⟩
  -- 3. Define `Ik_forb := {cycShift a_k s | s < len_k + T}` and `I_good := univ \ Ik_forb`
  set N_forb := len_k + T
  set Ik_forb : Finset (Fin L) := (Finset.range N_forb).image (cycShift hL a_k)
  set I_good : Finset (Fin L) := Finset.univ \ Ik_forb
  have hIk_forb_card : (Ik_forb.card : ℝ) ≤ (ν / 3) * (L : ℝ) := by
    have hc : Ik_forb.card ≤ N_forb := (Finset.card_image_le).trans (by simp)
    have hcR : (Ik_forb.card : ℝ) ≤ (N_forb : ℝ) := by exact_mod_cast hc
    exact hcR.trans hforb_card
  have hI_k_sub : I_k ⊆ Ik_forb := by
    intro i hi; rcases Finset.mem_image.mp hi with ⟨s, hs, rfl⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega), rfl⟩
  -- 4. Build V0-skeleton `S` avoiding `Ik_forb` (with `UsedV = ∅`)
  rcases build_v0_skeleton hL hα hν hτ hε hd hγ_pos hγ_le_α hγ_le_d hτα hντ hε_small hε_half
      hsub hsetup hD_deg (fun v => (hdiff v).1.trans (by nlinarith only [hη_d, hm_pos]))
      hm Ik_forb hIk_forb_card ∅ (Finset.disjoint_empty_left _) (fun i => by simp; positivity) with
    ⟨S, hS_sub, hS_on, hS_off, _, hS_avoid, hS_bal, hS_cap, _, hS_no_ht, hS_no_v0v0⟩
  have hS_acyc : NoClosedCycle S := noClosedCycle_of_v0_skeleton hS_on hS_off hS_no_v0v0.1 hS_no_v0v0.2
  -- 5. Absorb two-sided degree outliers ONLY on `I_good`
  have hslack_abs : 2 * (γ / 16) + 13 * ε + η < d := by
    linarith only [hγ_out, hε_out, hη_d, hε_out_le_d, hd]
  rcases absorb_bad_vertices_on hL hε (by linarith) hD_loopless hsub hdiff hsetup hslack_abs
      I_good hS_sub hS_on hS_off hS_acyc hS_bal hS_cap
      (fun j hj => hS_avoid j (by
        by_contra hnot; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩))) with
    ⟨P1, hSP1, hP1_sub, hP1_on, hP1_off, hP1_acyc, hP1_bal, hP1_cap, hP1_avoid, hP1_goodOut, hP1_goodIn⟩
  -- 6. Build matchings `M_forb_rest` on `Ik_forb \ {a_k}`:
  --    for `s ∈ [1, len_k)`, arbitrary perfect matching in `D_avail`;
  --    for `s ∈ [len_k, len_k + T)`, the `C_4`-chain matching from `φ`!
  have hM_forb_step : ∀ s : ℕ, s < N_forb → 1 ≤ s →
      ∃ M : Finset (V × V),
        M ⊆ D_avail ∧
        (∀ e ∈ M, e.1 ∈ Vc (cycShift hL a_k s) ∧ e.2 ∈ Vc (cycSucc hL (cycShift hL a_k s))) ∧
        (∀ a ∈ Vc (cycShift hL a_k s), dOut M a = 1) ∧
        (∀ a ∉ Vc (cycShift hL a_k s), dOut M a = 0) ∧
        (∀ b ∈ Vc (cycSucc hL (cycShift hL a_k s)), dIn M b = 1) ∧
        (∀ b ∉ Vc (cycSucc hL (cycShift hL a_k s)), dIn M b = 0) ∧
        (∀ r < T, s = len_k + r → ∀ i : Fin m, (φ r i, φ (r + 1) i) ∈ M) := by
    intro s hs hs1
    by_cases hslen : s < len_k
    · rcases exists_perfectMatching_of_lowerSuperregular hε_low0 hd (by unfold ε_low; linarith)
          hsetup.1 (hVc_card _) (hVc_card _) (hreg_all (cycShift hL a_k s)) with ⟨e, he⟩
      let M : Finset (V × V) := Finset.univ.image (fun x : {a // a ∈ Vc (cycShift hL a_k s)} => (x.1, (e x).1))
      refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, fun r _ hsr => by omega⟩
      · intro p hp; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩; exact he x
      · intro p hp; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩; exact ⟨x.2, (e x).2⟩
      · intro a ha
        have heq : M.filter (fun p => p.1 = a) = {(a, (e ⟨a, ha⟩).1)} := by
          ext p; simp only [Finset.mem_filter, Finset.mem_singleton, M, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨x, rfl⟩, hxa⟩; simp only at hxa; subst hxa; rfl
          · rintro rfl; exact ⟨⟨⟨a, ha⟩, rfl⟩, rfl⟩
        unfold dOut; rw [heq, Finset.card_singleton]
      · intro a ha; rw [dOut, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hpa; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩; exact ha (hpa ▸ x.2)
      · intro b hb
        have heq : M.filter (fun p => p.2 = b) = {((e.symm ⟨b, hb⟩).1, b)} := by
          ext p; simp only [Finset.mem_filter, Finset.mem_singleton, M, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨x, rfl⟩, hxb⟩
            have hxe : e x = ⟨b, hb⟩ := Subtype.ext hxb
            have hx : x = e.symm ⟨b, hb⟩ := by rw [← hxe, Equiv.symm_apply_apply]
            subst hx; exact Prod.ext rfl hxb
          · rintro rfl; exact ⟨⟨e.symm ⟨b, hb⟩, by simp⟩, rfl⟩
        unfold dIn; rw [heq, Finset.card_singleton]
      · intro b hb; rw [dIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hpb; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩; exact hb (hpb ▸ (e x).2)
    · set r := s - len_k
      have hrT : r < T := by omega
      have hsr_eq : cycShift hL j_exit r = cycShift hL a_k s := by
        dsimp only [j_exit]; rw [cycShift_add]; congr 1; omega
      have hsr1_eq : cycShift hL j_exit (r + 1) = cycSucc hL (cycShift hL a_k s) := by
        rw [cycShift_succ, hsr_eq]
      let M : Finset (V × V) := Finset.univ.image (fun i : Fin m => (φ r i, φ (r + 1) i))
      refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hφ_arc r hrT i
      · intro p hp; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        exact ⟨hsr_eq ▸ hφ_mem r (by omega) i, hsr1_eq ▸ hφ_mem (r + 1) (by omega) i⟩
      · intro a ha
        rcases hφ_surj r (by omega) a (hsr_eq.symm ▸ ha) with ⟨i0, hi0⟩
        have heq : M.filter (fun p => p.1 = a) = {(a, φ (r + 1) i0)} := by
          ext p; simp only [Finset.mem_filter, Finset.mem_singleton, M, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨i, rfl⟩, hia⟩
            have hii0 : i = i0 := hφ_inj r (by omega) (hia.trans hi0.symm)
            subst hii0; exact Prod.ext hi0 rfl
          · rintro rfl; exact ⟨⟨i0, Prod.ext hi0 rfl⟩, rfl⟩
        unfold dOut; rw [heq, Finset.card_singleton]
      · intro a ha; rw [dOut, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hpa; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        exact ha (hpa ▸ hsr_eq ▸ hφ_mem r (by omega) i)
      · intro b hb
        rcases hφ_surj (r + 1) (by omega) b (hsr1_eq.symm ▸ hb) with ⟨i0, hi0⟩
        have heq : M.filter (fun p => p.2 = b) = {(φ r i0, b)} := by
          ext p; simp only [Finset.mem_filter, Finset.mem_singleton, M, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨i, rfl⟩, hib⟩
            have hii0 : i = i0 := hφ_inj (r + 1) (by omega) (hib.trans hi0.symm)
            subst hii0; exact Prod.ext rfl hi0
          · rintro rfl; exact ⟨⟨i0, Prod.ext rfl hi0⟩, rfl⟩
        unfold dIn; rw [heq, Finset.card_singleton]
      · intro b hb; rw [dIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hpb; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        exact hb (hpb ▸ hsr1_eq ▸ hφ_mem (r + 1) (by omega) i)
      · intro r' hr' hsr' i
        have hrr' : r' = r := by omega
        subst hrr'; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let M_step : (s : ℕ) → Finset (V × V) := fun s =>
    if hs : s < N_forb ∧ 1 ≤ s then Classical.choose (hM_forb_step s hs.1 hs.2) else ∅
  have hM_step : ∀ s : ℕ, s < N_forb → 1 ≤ s →
      M_step s ⊆ D_avail ∧
      (∀ e ∈ M_step s, e.1 ∈ Vc (cycShift hL a_k s) ∧ e.2 ∈ Vc (cycSucc hL (cycShift hL a_k s))) ∧
      (∀ a ∈ Vc (cycShift hL a_k s), dOut (M_step s) a = 1) ∧
      (∀ a ∉ Vc (cycShift hL a_k s), dOut (M_step s) a = 0) ∧
      (∀ b ∈ Vc (cycSucc hL (cycShift hL a_k s)), dIn (M_step s) b = 1) ∧
      (∀ b ∉ Vc (cycSucc hL (cycShift hL a_k s)), dIn (M_step s) b = 0) ∧
      (∀ r < T, s = len_k + r → ∀ i : Fin m, (φ r i, φ (r + 1) i) ∈ M_step s) := by
    intro s hs hs1; dsimp only [M_step]; rw [dif_pos ⟨hs, hs1⟩]; exact Classical.choose_spec (hM_forb_step s hs hs1)
  set M_rest : Finset (V × V) := (Finset.Ico 1 N_forb).biUnion M_step
  set P_rest : Finset (V × V) := P1 ∪ M_rest
  have hM_step_disj : ∀ s1 ∈ Finset.Ico 1 N_forb, ∀ s2 ∈ Finset.Ico 1 N_forb, s1 ≠ s2 →
      Disjoint (M_step s1) (M_step s2) := by
    intro s1 hs1 s2 hs2 hne
    rw [Finset.mem_Ico] at hs1 hs2
    rw [Finset.disjoint_left]; intro e h1 h2
    have hc1 := ((hM_step s1 hs1.2 hs1.1).2.1 e h1).1
    have hc2 := ((hM_step s2 hs2.2 hs2.1).2.1 e h2).1
    have hcl_ne : cycShift hL a_k s1 ≠ cycShift hL a_k s2 := fun hEq =>
      hne (cycShift_inj_of_lt hL a_k (by omega) (by omega) hEq)
    exact Finset.disjoint_left.mp (hVc_disj _ _ hcl_ne) hc1 hc2
  have hP1_Mrest_disj : Disjoint P1 M_rest := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_biUnion.mp h2 with ⟨s, hs, hes⟩
    rw [Finset.mem_Ico] at hs
    have he1 : e.1 ∈ Vc (cycShift hL a_k s) := ((hM_step s hs.2 hs.1).2.1 e hes).1
    have hnotG : cycShift hL a_k s ∉ I_good := fun hG =>
      (Finset.mem_sdiff.mp hG).2 (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs.2, rfl⟩)
    have h0 := (hP1_avoid _ hnotG).1 e.1 he1
    have hpos : 0 < dOut P1 e.1 := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨h1, rfl⟩⟩
    omega
  have hdOut_Prest : ∀ v : V, dOut P_rest v = dOut P1 v + ∑ s ∈ Finset.Ico 1 N_forb, dOut (M_step s) v := by
    intro v
    have h1 : dOut P_rest v = dOut P1 v + dOut M_rest v := by
      unfold dOut P_rest
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hP1_Mrest_disj)]
    have h2 : dOut M_rest v = ∑ s ∈ Finset.Ico 1 N_forb, dOut (M_step s) v := by
      unfold dOut M_rest; rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro s1 hs1 s2 hs2 hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hM_step_disj s1 hs1 s2 hs2 hne)
    rw [h1, h2]
  have hdIn_Prest : ∀ v : V, dIn P_rest v = dIn P1 v + ∑ s ∈ Finset.Ico 1 N_forb, dIn (M_step s) v := by
    intro v
    have h1 : dIn P_rest v = dIn P1 v + dIn M_rest v := by
      unfold dIn P_rest
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hP1_Mrest_disj)]
    have h2 : dIn M_rest v = ∑ s ∈ Finset.Ico 1 N_forb, dIn (M_step s) v := by
      unfold dIn M_rest; rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro s1 hs1 s2 hs2 hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hM_step_disj s1 hs1 s2 hs2 hne)
    rw [h1, h2]
  have hPrest_deg : ∀ v : V, dOut P_rest v ≤ 1 ∧ dIn P_rest v ≤ 1 := by
    intro v
    rcases hcover v with hv0 | ⟨j, hvj⟩
    · have hso : ∑ s ∈ Finset.Ico 1 N_forb, dOut (M_step s) v = 0 :=
        Finset.sum_eq_zero fun s hs => (hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.2.2.1 v
          (fun h => Finset.disjoint_left.mp (hV0_disj _) hv0 h)
      have hsi : ∑ s ∈ Finset.Ico 1 N_forb, dIn (M_step s) v = 0 :=
        Finset.sum_eq_zero fun s hs => (hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.2.2.2.2.1 v
          (fun h => Finset.disjoint_left.mp (hV0_disj _) hv0 h)
      rw [hdOut_Prest, hdIn_Prest, hso, hsi, (hP1_on v hv0).1, (hP1_on v hv0).2]; omega
    · constructor
      · by_cases hjM : ∃ s ∈ Finset.Ico 1 N_forb, j = cycShift hL a_k s
        · rcases hjM with ⟨s0, hs0, rfl⟩
          have hnotG : cycShift hL a_k s0 ∉ I_good := fun hG =>
            (Finset.mem_sdiff.mp hG).2 (Finset.mem_image.mpr ⟨s0, Finset.mem_range.mpr (Finset.mem_Ico.mp hs0).2, rfl⟩)
          rw [hdOut_Prest, (hP1_avoid _ hnotG).1 v hvj, zero_add, Finset.sum_eq_single s0]
          · exact le_of_eq ((hM_step s0 (Finset.mem_Ico.mp hs0).2 (Finset.mem_Ico.mp hs0).1).2.2.1 v hvj)
          · intro s hs hne
            refine (hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.2.2.1 v (fun h => ?_)
            exact Finset.disjoint_left.mp (hVc_disj _ _ (fun hEq => hne (cycShift_inj_of_lt hL a_k
              (by have := (Finset.mem_Ico.mp hs).2; omega)
              (by have := (Finset.mem_Ico.mp hs0).2; omega) hEq))) h hvj
          · intro h; exact absurd hs0 h
        · push_neg at hjM
          have hso : ∑ s ∈ Finset.Ico 1 N_forb, dOut (M_step s) v = 0 :=
            Finset.sum_eq_zero fun s hs =>
              (hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.2.2.1 v
                (fun h => Finset.disjoint_left.mp (hVc_disj _ _ (Ne.symm (hjM s hs))) h hvj)
          rw [hdOut_Prest, hso, add_zero]
          exact (hP1_off v (Finset.disjoint_right.mp (hV0_disj j) hvj)).1
      · by_cases hjM : ∃ s ∈ Finset.Ico 1 N_forb, j = cycSucc hL (cycShift hL a_k s)
        · rcases hjM with ⟨s0, hs0, rfl⟩
          have hnotG : cycShift hL a_k s0 ∉ I_good := fun hG =>
            (Finset.mem_sdiff.mp hG).2 (Finset.mem_image.mpr ⟨s0, Finset.mem_range.mpr (Finset.mem_Ico.mp hs0).2, rfl⟩)
          rw [hdIn_Prest, (hP1_avoid _ hnotG).2 v hvj, zero_add, Finset.sum_eq_single s0]
          · exact le_of_eq ((hM_step s0 (Finset.mem_Ico.mp hs0).2 (Finset.mem_Ico.mp hs0).1).2.2.2.2.1 v hvj)
          · intro s hs hne
            refine (hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.2.2.2.2.1 v (fun h => ?_)
            exact Finset.disjoint_left.mp (hVc_disj _ _ (fun hEq => hne (cycShift_inj_of_lt hL a_k
              (by have := (Finset.mem_Ico.mp hs).2; omega)
              (by have := (Finset.mem_Ico.mp hs0).2; omega) (cycSucc_injective hL hEq)))) h hvj
          · intro h; exact absurd hs0 h
        · push_neg at hjM
          have hsi : ∑ s ∈ Finset.Ico 1 N_forb, dIn (M_step s) v = 0 :=
            Finset.sum_eq_zero fun s hs =>
              (hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.2.2.2.2.1 v
                (fun h => Finset.disjoint_left.mp (hVc_disj _ _ (Ne.symm (hjM s hs))) h hvj)
          rw [hdIn_Prest, hsi, add_zero]
          exact (hP1_off v (Finset.disjoint_right.mp (hV0_disj j) hvj)).2
  have hPrest_out_ak : ∀ u ∈ Vc a_k, dOut P_rest u = 0 := by
    intro u hu
    have hnotG : a_k ∉ I_good := fun hG =>
      (Finset.mem_sdiff.mp hG).2 (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), cycShift_zero hL a_k⟩)
    have hso : ∑ s ∈ Finset.Ico 1 N_forb, dOut (M_step s) u = 0 := by
      refine Finset.sum_eq_zero fun s hs =>
        (hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.2.2.1 u (fun h => ?_)
      have hne : cycShift hL a_k s ≠ a_k := fun hEq => by
        have := cycShift_inj_of_lt hL a_k (by have := (Finset.mem_Ico.mp hs).2; omega) hL
          (hEq.trans (cycShift_zero hL a_k).symm)
        have := (Finset.mem_Ico.mp hs).1; omega
      exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h hu
    rw [hdOut_Prest, (hP1_avoid _ hnotG).1 u hu, hso]
  have hPrest_in_bk : ∀ v ∈ Vc (cycSucc hL a_k), dIn P_rest v = 0 := by
    intro v hv
    have hnotG : a_k ∉ I_good := fun hG =>
      (Finset.mem_sdiff.mp hG).2 (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), cycShift_zero hL a_k⟩)
    have hsi : ∑ s ∈ Finset.Ico 1 N_forb, dIn (M_step s) v = 0 := by
      refine Finset.sum_eq_zero fun s hs =>
        (hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.2.2.2.2.1 v (fun h => ?_)
      have hne : cycSucc hL (cycShift hL a_k s) ≠ cycSucc hL a_k := fun hEq => by
        have h1 := cycSucc_injective hL hEq
        have := cycShift_inj_of_lt hL a_k (by have := (Finset.mem_Ico.mp hs).2; omega) hL
          (h1.trans (cycShift_zero hL a_k).symm)
        have := (Finset.mem_Ico.mp hs).1; omega
      exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h hv
    rw [hdIn_Prest, (hP1_avoid _ hnotG).2 v hv, hsi]
  have hPrest_acyc : NoClosedCycle P_rest := by
    suffices hdesc : ∀ d_rem : ℕ, d_rem ≤ N_forb - 1 →
        NoClosedCycle (P1 ∪ (Finset.Ico (N_forb - d_rem) N_forb).biUnion M_step) by
      have h1 := hdesc (N_forb - 1) le_rfl
      have hsub_eq : N_forb - (N_forb - 1) = 1 := by omega
      rw [hsub_eq] at h1; exact h1
    intro d_rem
    induction d_rem with
    | zero =>
      intro _
      have hemp : Finset.Ico (N_forb - 0) N_forb = ∅ := by simp
      rw [hemp, Finset.biUnion_empty, Finset.union_empty]; exact hP1_acyc
    | succ d_rem ih =>
      intro hd_rem
      set k := N_forb - (d_rem + 1)
      have hk_ge1 : 1 ≤ k := by omega
      have hk_lt : k < N_forb := by omega
      have hk1 : N_forb - d_rem = k + 1 := by omega
      have hQ_acyc : NoClosedCycle (P1 ∪ (Finset.Ico (k + 1) N_forb).biUnion M_step) := by
        rw [← hk1]; exact ih (by omega)
      have hIco : Finset.Ico k N_forb = insert k (Finset.Ico (k + 1) N_forb) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.biUnion_insert]
      intro W hW_ne hW_step
      set Q_next := P1 ∪ (Finset.Ico (k + 1) N_forb).biUnion M_step
      have hno_in_k : ∀ e ∈ P1 ∪ (M_step k ∪ (Finset.Ico (k + 1) N_forb).biUnion M_step),
          e.2 ∉ Vc (cycShift hL a_k k) := by
        intro e he h2k
        rcases Finset.mem_union.mp he with hP1e | hMe
        · have hnotG : cycShift hL a_k (k - 1) ∉ I_good := fun hG =>
            (Finset.mem_sdiff.mp hG).2 (Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩)
          have hsucc_eq : cycSucc hL (cycShift hL a_k (k - 1)) = cycShift hL a_k k := by
            rw [← cycShift_succ]; congr 1; omega
          have h0 := (hP1_avoid _ hnotG).2 e.2 (hsucc_eq.symm ▸ h2k)
          have hpos : 0 < dIn P1 e.2 := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨hP1e, rfl⟩⟩
          omega
        · rcases Finset.mem_union.mp hMe with hMk | hMgt
          · have h2s := ((hM_step k hk_lt hk_ge1).2.1 e hMk).2
            rw [← cycShift_succ] at h2s
            have hne : cycShift hL a_k (k + 1) ≠ cycShift hL a_k k := fun hEq => by
              have := cycShift_inj_of_lt hL a_k (by omega) (by omega) hEq; omega
            exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h2s h2k
          · rcases Finset.mem_biUnion.mp hMgt with ⟨s, hs, hes⟩
            rw [Finset.mem_Ico] at hs
            have h2s := ((hM_step s hs.2 (by omega)).2.1 e hes).2
            rw [← cycShift_succ] at h2s
            have hne : cycShift hL a_k (s + 1) ≠ cycShift hL a_k k := fun hEq => by
              have := cycShift_inj_of_lt hL a_k (by omega) (by omega) hEq; omega
            exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h2s h2k
      set W' := W \ Vc (cycShift hL a_k k)
      have hW'_ne : W'.Nonempty := by
        rcases hW_ne with ⟨x, hxW⟩
        rcases hW_step x hxW with ⟨y, hyW, hxy⟩
        exact ⟨y, Finset.mem_sdiff.mpr ⟨hyW, hno_in_k (x, y) hxy⟩⟩
      refine hQ_acyc W' hW'_ne fun x hx => ?_
      rcases Finset.mem_sdiff.mp hx with ⟨hxW, hxNotk⟩
      rcases hW_step x hxW with ⟨y, hyW, hxy⟩
      have hyW' : y ∈ W' := Finset.mem_sdiff.mpr ⟨hyW, hno_in_k (x, y) hxy⟩
      rcases Finset.mem_union.mp hxy with hP1e | hMe
      · exact ⟨y, hyW', Finset.mem_union_left _ hP1e⟩
      · rcases Finset.mem_union.mp hMe with hMk | hMgt
        · exact absurd ((hM_step k hk_lt hk_ge1).2.1 (x, y) hMk).1 hxNotk
        · exact ⟨y, hyW', Finset.mem_union_right _ hMgt⟩
  -- 7. Build acyclic entry matching `M_0` on `(Vc a_k, Vc (cycSucc a_k))`
  have hUin_eq : (Vc a_k).filter (fun u => dIn P_rest u = 1) = (Vc a_k).filter (fun u => dIn P1 u = 1) := by
    ext u; simp only [Finset.mem_filter, hdIn_Prest u]
    constructor
    · rintro ⟨hu, h1⟩
      have hsi : ∑ s ∈ Finset.Ico 1 N_forb, dIn (M_step s) u = 0 := by
        refine Finset.sum_eq_zero fun s hs =>
          (hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.2.2.2.2.1 u (fun h => ?_)
        rw [← cycShift_succ] at h
        have hne : cycShift hL a_k (s + 1) ≠ a_k := fun hEq => by
          have := cycShift_inj_of_lt hL a_k (by have := (Finset.mem_Ico.mp hs).2; omega) hL
            (hEq.trans (cycShift_zero hL a_k).symm)
          omega
        exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h hu
      rw [hsi, add_zero] at h1; exact ⟨hu, h1⟩
    · rintro ⟨hu, h1⟩
      have hsi : ∑ s ∈ Finset.Ico 1 N_forb, dIn (M_step s) u = 0 := by
        refine Finset.sum_eq_zero fun s hs =>
          (hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.2.2.2.2.1 u (fun h => ?_)
        rw [← cycShift_succ] at h
        have hne : cycShift hL a_k (s + 1) ≠ a_k := fun hEq => by
          have := cycShift_inj_of_lt hL a_k (by have := (Finset.mem_Ico.mp hs).2; omega) hL
            (hEq.trans (cycShift_zero hL a_k).symm)
          omega
        exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h hu
      rw [hsi, add_zero]; exact ⟨hu, h1⟩
  have hUin_le : (((Vc a_k).filter (fun u => dIn P_rest u = 1)).card : ℝ) ≤ (d / 8) * (m : ℝ) := by
    rw [hUin_eq]
    have hbal : ((Vc a_k).filter (fun u => dIn P1 u = 1)).card =
        ((Vc (cycPred hL a_k)).filter (fun u => dOut P1 u = 1)).card := by
      have := hP1_bal (cycPred hL a_k); rw [cycSucc_cycPred hL a_k] at this; exact this.symm
    rw [hbal]
    have hcap := hP1_cap (cycPred hL a_k)
    have hcoef : γ / 16 + 4 * ε ≤ d / 8 := by linarith only [hγ_out, hε_out, hε_out_le_d, hd]
    nlinarith only [hcap, hcoef, hm_pos]
  have hak_ne_succ : a_k ≠ cycSucc hL a_k := fun hEq =>
    hsetup.2.2.2.2.2.2.1 (a_k, cycSucc hL a_k) (hsetup.2.2.2.2.2.2.2.2.2.2.1 a_k) hEq
  rcases build_acyclic_entry_matching hε_low0 hd hd1 (by unfold ε_low; linarith) hsetup.1
      (hVc_card a_k) (hVc_card _) (hVc_disj _ _ hak_ne_succ) (hreg_all a_k)
      hPrest_acyc hPrest_deg hPrest_out_ak hPrest_in_bk hUin_le with
    ⟨M0, hM0_sub, hM0_AB, hM0_pm, hM0_dOut1, hM0_dOut0, hM0_dIn1, hM0_dIn0, hPforb_acyc⟩
  -- 8. Set up `superreg_merge` over `I_good`
  set M_forb_all : Finset (V × V) := M0 ∪ M_rest
  set P_forb : Finset (V × V) := P_rest ∪ M0
  have hPforb_eq : P_forb = P1 ∪ M_forb_all := by
    dsimp only [P_forb, P_rest, M_forb_all]; ext e; simp only [Finset.mem_union]; tauto
  let A : Fin L → Finset V := fun i => (Vc i).filter (fun u => dOut P1 u = 0)
  let B : Fin L → Finset V := fun i => (Vc (cycSucc hL i)).filter (fun w => dIn P1 w = 0)
  have hA_card : ∀ i : Fin L, (A i).card = m - ((Vc i).filter (fun u => dOut P1 u = 1)).card := by
    intro i
    have hpart : (Vc i).card = (A i).card + ((Vc i).filter (fun u => dOut P1 u = 1)).card := by
      have hdisj : Disjoint (A i) ((Vc i).filter (fun u => dOut P1 u = 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hunion : A i ∪ (Vc i).filter (fun u => dOut P1 u = 1) = Vc i := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, A]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hx
          have hle := (hP1_off x (Finset.disjoint_right.mp (hV0_disj i) hx)).1
          by_cases h0 : dOut P1 x = 0
          · exact Or.inl ⟨hx, h0⟩
          · exact Or.inr ⟨hx, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hVc_card i] at hpart; omega
  have hB_card : ∀ i : Fin L, (B i).card = (A i).card := by
    intro i
    have hpart : (Vc (cycSucc hL i)).card =
        (B i).card + ((Vc (cycSucc hL i)).filter (fun w => dIn P1 w = 1)).card := by
      have hdisj : Disjoint (B i) ((Vc (cycSucc hL i)).filter (fun w => dIn P1 w = 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hunion : B i ∪ (Vc (cycSucc hL i)).filter (fun w => dIn P1 w = 1) = Vc (cycSucc hL i) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, B]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hx
          have hle := (hP1_off x (Finset.disjoint_right.mp (hV0_disj _) hx)).2
          by_cases h0 : dIn P1 x = 0
          · exact Or.inl ⟨hx, h0⟩
          · exact Or.inr ⟨hx, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hVc_card, ← hP1_bal i] at hpart; rw [hA_card i]; omega
  set L' : ℕ := I_good.card
  let e_good : Fin L' ≃ {i : Fin L // i ∈ I_good} :=
    (Fintype.equivFinOfCardEq (by simp [L'])).symm
  let A' : Fin L' → Finset V := fun t => A (e_good t).1
  let B' : Fin L' → Finset V := fun t => B (e_good t).1
  let G_sub : Finset (V × V) :=
    Finset.univ.biUnion (fun t : Fin L' => D_avail.filter (fun e => e.1 ∈ A' t ∧ e.2 ∈ B' t))
  let G : Finset (V × V) := P_forb ∪ G_sub
  have hPforb_sub : P_forb ⊆ D_avail := by
    rw [hPforb_eq]
    exact Finset.union_subset hP1_sub (Finset.union_subset hM0_sub
      (Finset.biUnion_subset.mpr fun s hs => (hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).1))
  have hG_sub_Av : G_sub ⊆ D_avail :=
    Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _)
  have hG_Av : G ⊆ D_avail := Finset.union_subset hPforb_sub hG_sub_Av
  have hG_loopless : IsLooplessDigraph G := fun v hv => hD_loopless v (hsub (hG_Av hv))
  let d_pair : Fin L' → ℝ := fun t => pairDensity D (Vc (e_good t).1) (Vc (cycSucc hL (e_good t).1))
  have hd_pair_bounds : ∀ t : Fin L', d ≤ d_pair t ∧ d_pair t ≤ 1 := by
    intro t
    refine ⟨(hsetup.2.2.2.2.2.2.2.2.2.1 _ (hsetup.2.2.2.2.2.2.2.2.2.2.1 (e_good t).1)).2, ?_⟩
    unfold d_pair pairDensity
    rw [div_le_one (by rw [hVc_card, hVc_card]; positivity)]
    have hcard_le : pairArcCard D (Vc (e_good t).1) (Vc (cycSucc hL (e_good t).1)) ≤
        (Vc (e_good t).1).card * (Vc (cycSucc hL (e_good t).1)).card := by
      rw [← Finset.card_product]
      exact Finset.card_le_card (fun e he => by
        rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩; exact Finset.mem_product.mpr ⟨h1, h2⟩)
    exact_mod_cast hcard_le
  have hA_diff : ∀ i : Fin L, ((m - (A i).card : ℕ) : ℝ) ≤ (ε_out / 16) * (m : ℝ) := by
    intro i
    have hsub_eq : m - (A i).card = ((Vc i).filter (fun u => dOut P1 u = 1)).card := by
      have h1 := hA_card i
      have h2 : ((Vc i).filter (fun u => dOut P1 u = 1)).card ≤ m := by
        rw [← hVc_card i]; exact Finset.card_le_card (Finset.filter_subset _ _)
      omega
    rw [hsub_eq]
    have hcap := hP1_cap i
    have hcoef : γ / 16 + 4 * ε ≤ ε_out / 16 := by linarith only [hγ_out, hε_out, hε_out0]
    nlinarith only [hcap, hcoef, hm_pos]
  have hA_ge_half : ∀ i : Fin L, (1 / 2 : ℝ) * (m : ℝ) ≤ ((A i).card : ℝ) := by
    intro i
    have hm'_le : (A i).card ≤ m := by rw [← hVc_card i]; exact Finset.card_le_card (Finset.filter_subset _ _)
    have hsubR : ((m - (A i).card : ℕ) : ℝ) = (m : ℝ) - ((A i).card : ℝ) := Nat.cast_sub hm'_le
    have hdiff_i := hA_diff i
    nlinarith only [hdiff_i, hsubR, hε_out1, hm_pos]
  have hA_ge_m0 : ∀ t : Fin L', mergeM0 hd hd1 ≤ (A' t).card := by
    intro t
    have h1 := hA_ge_half (e_good t).1
    have h2 : (2 * mergeM0 hd hd1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_merge
    have : (mergeM0 hd hd1 : ℝ) ≤ ((A' t).card : ℝ) := by linarith
    exact_mod_cast this
  have hG_superreg : ∀ t : Fin L', IsSuperregular ε_out (d_pair t) G_sub (A' t) (B' t) := by
    intro t
    have hi := (e_good t).2
    have hm'_le : (A' t).card ≤ m := by rw [← hVc_card (e_good t).1]; exact Finset.card_le_card (Finset.filter_subset _ _)
    refine isSuperregular_sdiff_subset hε hε_out0 hε_out1 (by linarith) le_rfl hη_out
      (le_trans hd.le (hd_pair_bounds t).1) (hd_pair_bounds t).2
      hsetup.1 hm'_le (hA_diff (e_good t).1) hsub hdiff (hVc_card _) (hVc_card _) rfl (hB_card _)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) ?_
      (hsetup.2.2.2.2.2.2.2.2.2.1 _ (hsetup.2.2.2.2.2.2.2.2.2.2.1 (e_good t).1)).1 rfl
      (fun a ha => hP1_goodOut _ hi a (Finset.filter_subset _ _ ha) (Finset.mem_filter.mp ha).2)
      (fun b hb => hP1_goodIn _ hi b (Finset.filter_subset _ _ hb) (Finset.mem_filter.mp hb).2)
    intro u hu v hv
    simp only [G_sub, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨_, hAv, _, _⟩; exact hAv
    · intro hAv; exact ⟨t, hAv, hu, hv⟩
  -- Pick perfect matchings `M_good t` between `A' t` and `B' t`
  have hM_good_ex : ∀ t : Fin L',
      ∃ M : Finset (V × V), M ⊆ G_sub ∧
        (∀ e ∈ M, e.1 ∈ A' t ∧ e.2 ∈ B' t) ∧
        IsPerfectMatchingBetween M (A' t) (B' t) ∧
        (∀ a ∈ A' t, dOut M a = 1) ∧ (∀ a ∉ A' t, dOut M a = 0) ∧
        (∀ b ∈ B' t, dIn M b = 1) ∧ (∀ b ∉ B' t, dIn M b = 0) := by
    intro t
    have hlow := isLowerSuperregular_of_isSuperregular hε_out0 hε_out1.le (hG_superreg t)
    have hm'_pos : 1 ≤ (A' t).card := by
      have : (0 : ℝ) < ((A' t).card : ℝ) := by linarith [hA_ge_half (e_good t).1]
      exact_mod_cast this
    rcases exists_perfectMatching_of_lowerSuperregular (by positivity)
        (lt_of_lt_of_le hd (hd_pair_bounds t).1) (by linarith [(hd_pair_bounds t).1, hε_out_le_d])
        hm'_pos rfl (hB_card _) hlow with ⟨e, he⟩
    let M : Finset (V × V) := Finset.univ.image (fun x : {a // a ∈ A' t} => (x.1, (e x).1))
    refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩; exact he x
    · intro p hp; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩; exact ⟨x.2, (e x).2⟩
    · constructor
      · intro a ha
        refine ⟨(e ⟨a, ha⟩).1, ⟨(e ⟨a, ha⟩).2, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩⟩, ?_⟩
        rintro b ⟨_, hbM⟩; rcases Finset.mem_image.mp hbM with ⟨x, _, hx⟩
        have hxa : x = ⟨a, ha⟩ := Subtype.ext ((Prod.mk.injEq ..).mp hx).1
        subst hxa; exact ((Prod.mk.injEq ..).mp hx).2.symm
      · intro b hb
        refine ⟨(e.symm ⟨b, hb⟩).1, ⟨(e.symm ⟨b, hb⟩).2,
          Finset.mem_image.mpr ⟨e.symm ⟨b, hb⟩, Finset.mem_univ _, by simp⟩⟩, ?_⟩
        rintro a ⟨_, haM⟩; rcases Finset.mem_image.mp haM with ⟨x, _, hx⟩
        have hxb : e x = ⟨b, hb⟩ := Subtype.ext ((Prod.mk.injEq ..).mp hx).2
        have hx' : x = e.symm ⟨b, hb⟩ := by rw [← hxb, Equiv.symm_apply_apply]
        subst hx'; exact ((Prod.mk.injEq ..).mp hx).1.symm
    · intro a ha
      have heq : M.filter (fun p => p.1 = a) = {(a, (e ⟨a, ha⟩).1)} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_singleton, M, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨x, rfl⟩, hxa⟩; simp only at hxa; subst hxa; rfl
        · rintro rfl; exact ⟨⟨⟨a, ha⟩, rfl⟩, rfl⟩
      unfold dOut; rw [heq, Finset.card_singleton]
    · intro a ha; rw [dOut, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hpa; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩; exact ha (hpa ▸ x.2)
    · intro b hb
      have heq : M.filter (fun p => p.2 = b) = {((e.symm ⟨b, hb⟩).1, b)} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_singleton, M, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨x, rfl⟩, hxb⟩
          have hxe : e x = ⟨b, hb⟩ := Subtype.ext hxb
          have hx : x = e.symm ⟨b, hb⟩ := by rw [← hxe, Equiv.symm_apply_apply]
          subst hx; exact Prod.ext rfl hxb
        · rintro rfl; exact ⟨⟨e.symm ⟨b, hb⟩, by simp⟩, rfl⟩
      unfold dIn; rw [heq, Finset.card_singleton]
    · intro b hb; rw [dIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hpb; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩; exact hb (hpb ▸ (e x).2)
  let M_good : Fin L' → Finset (V × V) := fun t => Classical.choose (hM_good_ex t)
  have hM_good : ∀ t : Fin L', M_good t ⊆ G_sub ∧ (∀ e ∈ M_good t, e.1 ∈ A' t ∧ e.2 ∈ B' t) ∧
      IsPerfectMatchingBetween (M_good t) (A' t) (B' t) ∧
      (∀ a ∈ A' t, dOut (M_good t) a = 1) ∧ (∀ a ∉ A' t, dOut (M_good t) a = 0) ∧
      (∀ b ∈ B' t, dIn (M_good t) b = 1) ∧ (∀ b ∉ B' t, dIn (M_good t) b = 0) :=
    fun t => Classical.choose_spec (hM_good_ex t)
  let M_good_all := Finset.univ.biUnion M_good
  let F_tmp := P_forb ∪ M_good_all
  have hF_sub_G : F_tmp ⊆ G :=
    Finset.union_subset Finset.subset_union_left
      ((Finset.biUnion_subset.mpr fun t _ => (hM_good t).1).trans Finset.subset_union_right)
  have hPforb_Mgood_disj : Disjoint P_forb M_good_all := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_biUnion.mp h2 with ⟨t, _, het⟩
    have he1A : e.1 ∈ A' t := ((hM_good t).2.1 e het).1
    have he1Vc : e.1 ∈ Vc (e_good t).1 := Finset.filter_subset _ _ he1A
    have h0P1 : dOut P1 e.1 = 0 := (Finset.mem_filter.mp he1A).2
    rw [hPforb_eq] at h1
    rcases Finset.mem_union.mp h1 with hP1e | hMf
    · have hpos : 0 < dOut P1 e.1 := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨hP1e, rfl⟩⟩
      omega
    · rcases Finset.mem_union.mp hMf with hM0e | hMre
      · have he1ak : e.1 ∈ Vc a_k := (hM0_AB e hM0e).1
        have hne : a_k ≠ (e_good t).1 := fun hEq =>
          (Finset.mem_sdiff.mp (e_good t).2).2
            (hEq ▸ Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), cycShift_zero hL a_k⟩)
        exact Finset.disjoint_left.mp (hVc_disj _ _ hne) he1ak he1Vc
      · rcases Finset.mem_biUnion.mp hMre with ⟨s, hs, hes⟩
        have he1s : e.1 ∈ Vc (cycShift hL a_k s) := ((hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.1 e hes).1
        have hne : cycShift hL a_k s ≠ (e_good t).1 := fun hEq =>
          (Finset.mem_sdiff.mp (e_good t).2).2
            (hEq ▸ Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2, rfl⟩)
        exact Finset.disjoint_left.mp (hVc_disj _ _ hne) he1s he1Vc
  have hMgood_disj : ∀ t1 t2 : Fin L', t1 ≠ t2 → Disjoint (M_good t1) (M_good t2) := by
    intro t1 t2 hne; rw [Finset.disjoint_left]; intro e h1 h2
    have hcl : (e_good t1).1 ≠ (e_good t2).1 := fun hEq => hne (e_good.injective (Subtype.ext hEq))
    exact Finset.disjoint_left.mp (hVc_disj _ _ hcl)
      (Finset.filter_subset _ _ ((hM_good t1).2.1 e h1).1)
      (Finset.filter_subset _ _ ((hM_good t2).2.1 e h2).1)
  have hPrest_M0_disj : Disjoint P_rest M0 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have h0 := hPrest_out_ak e.1 (hM0_AB e h2).1
    have hpos : 0 < dOut P_rest e.1 := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨h1, rfl⟩⟩
    omega
  have hdOut_F : ∀ v : V, dOut F_tmp v = dOut P_rest v + dOut M0 v + ∑ t : Fin L', dOut (M_good t) v := by
    intro v
    have h1 : dOut F_tmp v = dOut P_forb v + dOut M_good_all v := by
      unfold dOut F_tmp; rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hPforb_Mgood_disj)]
    have h2 : dOut P_forb v = dOut P_rest v + dOut M0 v := by
      unfold dOut P_forb; rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hPrest_M0_disj)]
    have h3 : dOut M_good_all v = ∑ t : Fin L', dOut (M_good t) v := by
      unfold dOut M_good_all; rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro t1 _ t2 _ hne; exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hMgood_disj t1 t2 hne)
    rw [h1, h2, h3]
  have hdIn_F : ∀ v : V, dIn F_tmp v = dIn P_rest v + dIn M0 v + ∑ t : Fin L', dIn (M_good t) v := by
    intro v
    have h1 : dIn F_tmp v = dIn P_forb v + dIn M_good_all v := by
      unfold dIn F_tmp; rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hPforb_Mgood_disj)]
    have h2 : dIn P_forb v = dIn P_rest v + dIn M0 v := by
      unfold dIn P_forb; rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hPrest_M0_disj)]
    have h3 : dIn M_good_all v = ∑ t : Fin L', dIn (M_good t) v := by
      unfold dIn M_good_all; rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro t1 _ t2 _ hne; exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hMgood_disj t1 t2 hne)
    rw [h1, h2, h3]
  have hF_1fac : IsOneFactor F_tmp := by
    refine ⟨?_, fun v hv => hG_loopless v (hF_sub_G hv)⟩
    intro v
    rcases hcover v with hv0 | ⟨j, hvj⟩
    · have hso_r : ∑ s ∈ Finset.Ico 1 N_forb, dOut (M_step s) v = 0 :=
        Finset.sum_eq_zero fun s hs => (hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.2.2.1 v
          (fun h => Finset.disjoint_left.mp (hV0_disj _) hv0 h)
      have hsi_r : ∑ s ∈ Finset.Ico 1 N_forb, dIn (M_step s) v = 0 :=
        Finset.sum_eq_zero fun s hs => (hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.2.2.2.2.1 v
          (fun h => Finset.disjoint_left.mp (hV0_disj _) hv0 h)
      have hso_g : ∑ t : Fin L', dOut (M_good t) v = 0 :=
        Finset.sum_eq_zero fun t _ => (hM_good t).2.2.2.2.1 v
          (fun h => Finset.disjoint_left.mp (hV0_disj _) hv0 (Finset.filter_subset _ _ h))
      have hsi_g : ∑ t : Fin L', dIn (M_good t) v = 0 :=
        Finset.sum_eq_zero fun t _ => (hM_good t).2.2.2.2.2.2 v
          (fun h => Finset.disjoint_left.mp (hV0_disj _) hv0 (Finset.filter_subset _ _ h))
      rw [hdOut_F, hdIn_F, hdOut_Prest, hdIn_Prest, hso_r, hsi_r, hso_g, hsi_g,
        hM0_dOut0 v (fun h => Finset.disjoint_left.mp (hV0_disj _) hv0 h),
        hM0_dIn0 v (fun h => Finset.disjoint_left.mp (hV0_disj _) hv0 h)]
      simpa using hP1_on v hv0
    · constructor
      · by_cases hjG : j ∈ I_good
        · let t0 : Fin L' := e_good.symm ⟨j, hjG⟩
          have ht0_eq : (e_good t0).1 = j := congrArg Subtype.val (e_good.apply_symm_apply ⟨j, hjG⟩)
          have hso_r : ∑ s ∈ Finset.Ico 1 N_forb, dOut (M_step s) v = 0 :=
            Finset.sum_eq_zero fun s hs =>
              (hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.2.2.1 v (fun h => by
                have hne : cycShift hL a_k s ≠ j := fun hEq =>
                  (Finset.mem_sdiff.mp hjG).2 (hEq ▸ Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2, rfl⟩)
                exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h hvj)
          have hM0_0 : dOut M0 v = 0 := hM0_dOut0 v (fun h => by
            have hne : a_k ≠ j := fun hEq =>
              (Finset.mem_sdiff.mp hjG).2 (hEq ▸ Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), cycShift_zero hL a_k⟩)
            exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h hvj)
          rw [hdOut_F, hdOut_Prest, hso_r, hM0_0, add_zero, add_zero, Finset.sum_eq_single t0]
          · by_cases h0 : dOut P1 v = 0
            · rw [h0, zero_add, (hM_good t0).2.2.2.1 v (by simp only [A', A, ht0_eq, Finset.mem_filter]; exact ⟨hvj, h0⟩)]
            · have hle := (hP1_off v (Finset.disjoint_right.mp (hV0_disj j) hvj)).1
              rw [(hM_good t0).2.2.2.2.1 v (fun h => h0 (Finset.mem_filter.mp h).2)]; omega
          · intro t _ hne
            refine (hM_good t).2.2.2.2.1 v (fun h => ?_)
            have hcl : (e_good t).1 ≠ j := fun hEq => hne (e_good.injective (Subtype.ext (hEq.trans ht0_eq.symm)))
            exact Finset.disjoint_left.mp (hVc_disj _ _ hcl) (Finset.filter_subset _ _ h) hvj
          · intro h; exact absurd (Finset.mem_univ t0) h
        · have hjF : j ∈ Ik_forb := by
            by_contra hnot; exact hjG (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩)
          rcases Finset.mem_image.mp hjF with ⟨s0, hs0, rfl⟩
          rw [Finset.mem_range] at hs0
          have hso_g : ∑ t : Fin L', dOut (M_good t) v = 0 :=
            Finset.sum_eq_zero fun t _ => (hM_good t).2.2.2.2.1 v (fun h => by
              have hne : (e_good t).1 ≠ cycShift hL a_k s0 := fun hEq =>
                hjG (hEq ▸ (e_good t).2)
              exact Finset.disjoint_left.mp (hVc_disj _ _ hne) (Finset.filter_subset _ _ h) hvj)
          rw [hdOut_F, hso_g, add_zero]
          by_cases hs0_0 : s0 = 0
          · subst hs0_0; rw [cycShift_zero] at hvj
            rw [hPrest_out_ak v hvj, hM0_dOut1 v hvj]
          · have hs0_Ico : s0 ∈ Finset.Ico 1 N_forb := Finset.mem_Ico.mpr ⟨by omega, hs0⟩
            have hM0_0 : dOut M0 v = 0 := hM0_dOut0 v (fun h => by
              have hne : a_k ≠ cycShift hL a_k s0 := fun hEq => by
                exact hs0_0 (cycShift_inj_of_lt hL a_k hL (by omega) ((cycShift_zero hL a_k).trans hEq)).symm
              exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h hvj)
            rw [hdOut_Prest, (hP1_avoid _ hjG).1 v hvj, hM0_0, zero_add, add_zero, Finset.sum_eq_single s0]
            · exact (hM_step s0 hs0 (by omega)).2.2.1 v hvj
            · intro s hs hne
              refine (hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.2.2.1 v (fun h => ?_)
              exact Finset.disjoint_left.mp (hVc_disj _ _ (fun hEq => hne (cycShift_inj_of_lt hL a_k
                (by have := (Finset.mem_Ico.mp hs).2; omega) (by omega) hEq))) h hvj
            · intro h; exact absurd hs0_Ico h
      · let jp := cycPred hL j
        have hjp_succ : cycSucc hL jp = j := cycSucc_cycPred hL j
        by_cases hjpG : jp ∈ I_good
        · let t0 : Fin L' := e_good.symm ⟨jp, hjpG⟩
          have ht0_eq : (e_good t0).1 = jp := congrArg Subtype.val (e_good.apply_symm_apply ⟨jp, hjpG⟩)
          have hsi_r : ∑ s ∈ Finset.Ico 1 N_forb, dIn (M_step s) v = 0 :=
            Finset.sum_eq_zero fun s hs =>
              (hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.2.2.2.2.1 v (fun h => by
                have hne : cycSucc hL (cycShift hL a_k s) ≠ j := fun hEq => by
                  have hjp_eq : cycShift hL a_k s = jp := cycSucc_injective hL (hEq.trans hjp_succ.symm)
                  exact (Finset.mem_sdiff.mp hjpG).2 (hjp_eq ▸ Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2, rfl⟩)
                exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h hvj)
          have hM0_0 : dIn M0 v = 0 := hM0_dIn0 v (fun h => by
            have hne : cycSucc hL a_k ≠ j := fun hEq => by
              have hjp_eq : a_k = jp := cycSucc_injective hL (hEq.trans hjp_succ.symm)
              exact (Finset.mem_sdiff.mp hjpG).2 (hjp_eq ▸ Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), cycShift_zero hL a_k⟩)
            exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h hvj)
          rw [hdIn_F, hdIn_Prest, hsi_r, hM0_0, add_zero, add_zero, Finset.sum_eq_single t0]
          · by_cases h0 : dIn P1 v = 0
            · rw [h0, zero_add, (hM_good t0).2.2.2.2.2.1 v (by simp only [B', B, ht0_eq, hjp_succ, Finset.mem_filter]; exact ⟨hvj, h0⟩)]
            · have hle := (hP1_off v (Finset.disjoint_right.mp (hV0_disj j) hvj)).2
              rw [(hM_good t0).2.2.2.2.2.2 v (fun h => h0 (Finset.mem_filter.mp h).2)]; omega
          · intro t _ hne
            refine (hM_good t).2.2.2.2.2.2 v (fun h => ?_)
            have hcl : cycSucc hL (e_good t).1 ≠ j := fun hEq =>
              hne (e_good.injective (Subtype.ext ((cycSucc_injective hL (hEq.trans hjp_succ.symm)).trans ht0_eq.symm)))
            exact Finset.disjoint_left.mp (hVc_disj _ _ hcl) (Finset.filter_subset _ _ h) hvj
          · intro h; exact absurd (Finset.mem_univ t0) h
        · have hjpF : jp ∈ Ik_forb := by
            by_contra hnot; exact hjpG (Finset.mem_sdiff.mpr ⟨Finset.mem_univ jp, hnot⟩)
          rcases Finset.mem_image.mp hjpF with ⟨s0, hs0, hjp_eq⟩
          rw [Finset.mem_range] at hs0
          have hj_eq : j = cycSucc hL (cycShift hL a_k s0) := by rw [← hjp_succ, hjp_eq]
          have hsi_g : ∑ t : Fin L', dIn (M_good t) v = 0 :=
            Finset.sum_eq_zero fun t _ => (hM_good t).2.2.2.2.2.2 v (fun h => by
              have hne : cycSucc hL (e_good t).1 ≠ j := fun hEq =>
                hjpG ((cycSucc_injective hL (hEq.trans hjp_succ.symm)) ▸ (e_good t).2)
              exact Finset.disjoint_left.mp (hVc_disj _ _ hne) (Finset.filter_subset _ _ h) hvj)
          rw [hdIn_F, hsi_g, add_zero]
          by_cases hs0_0 : s0 = 0
          · subst hs0_0; rw [cycShift_zero] at hj_eq; rw [hj_eq] at hvj
            rw [hPrest_in_bk v hvj, hM0_dIn1 v hvj]
          · have hs0_Ico : s0 ∈ Finset.Ico 1 N_forb := Finset.mem_Ico.mpr ⟨by omega, hs0⟩
            have hM0_0 : dIn M0 v = 0 := hM0_dIn0 v (fun h => by
              have hne : cycSucc hL a_k ≠ j := fun hEq => by
                rw [hj_eq] at hEq
                have h1 := cycSucc_injective hL hEq
                exact hs0_0 (cycShift_inj_of_lt hL a_k hL (by omega) ((cycShift_zero hL a_k).trans h1)).symm
              exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h hvj)
            rw [hdIn_Prest, (hP1_avoid _ hjpG).2 v (hjp_succ.symm ▸ hvj), hM0_0, zero_add, add_zero, Finset.sum_eq_single s0]
            · exact (hM_step s0 hs0 (by omega)).2.2.2.2.1 v (hj_eq ▸ hvj)
            · intro s hs hne
              refine (hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.2.2.2.2.1 v (fun h => ?_)
              rw [hj_eq] at hvj
              exact Finset.disjoint_left.mp (hVc_disj _ _ (fun hEq => hne (cycShift_inj_of_lt hL a_k
                (by have := (Finset.mem_Ico.mp hs).2; omega) (by omega) (cycSucc_injective hL hEq)))) h hvj
            · intro h; exact absurd hs0_Ico h
  have hF_pm : ∀ t : Fin L', IsPerfectMatchingBetween F_tmp (A' t) (B' t) := by
    intro t
    have hF_eq : ∀ a ∈ A' t, ∀ b ∈ B' t, (a, b) ∈ F_tmp ↔ (a, b) ∈ M_good t := by
      intro a ha b hb
      constructor
      · intro habF
        rcases Finset.mem_union.mp habF with hPf | hMg
        · exfalso
          have h0P1 : dOut P1 a = 0 := (Finset.mem_filter.mp ha).2
          have haVc : a ∈ Vc (e_good t).1 := Finset.filter_subset _ _ ha
          rw [hPforb_eq] at hPf
          rcases Finset.mem_union.mp hPf with hP1e | hMf
          · have hpos : 0 < dOut P1 a := Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨hP1e, rfl⟩⟩
            omega
          · rcases Finset.mem_union.mp hMf with hM0e | hMre
            · have hne : a_k ≠ (e_good t).1 := fun hEq =>
                (Finset.mem_sdiff.mp (e_good t).2).2
                  (hEq ▸ Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), cycShift_zero hL a_k⟩)
              exact Finset.disjoint_left.mp (hVc_disj _ _ hne) (hM0_AB (a, b) hM0e).1 haVc
            · rcases Finset.mem_biUnion.mp hMre with ⟨s, hs, hes⟩
              have hne : cycShift hL a_k s ≠ (e_good t).1 := fun hEq =>
                (Finset.mem_sdiff.mp (e_good t).2).2
                  (hEq ▸ Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2, rfl⟩)
              exact Finset.disjoint_left.mp (hVc_disj _ _ hne)
                ((hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.1 (a, b) hes).1 haVc
        · rcases Finset.mem_biUnion.mp hMg with ⟨t', _, ht'⟩
          have hteq : t' = t := by
            by_contra hne
            have hcl : (e_good t').1 ≠ (e_good t).1 := fun hEq => hne (e_good.injective (Subtype.ext hEq))
            exact Finset.disjoint_left.mp (hVc_disj _ _ hcl)
              (Finset.filter_subset _ _ ((hM_good t').2.1 (a, b) ht').1) (Finset.filter_subset _ _ ha)
          subst hteq; exact ht'
      · intro hMt; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hMt⟩)
    constructor
    · intro a ha
      rcases (hM_good t).2.2.1.1 a ha with ⟨b, ⟨hbB, habM⟩, huniq⟩
      exact ⟨b, ⟨hbB, (hF_eq a ha b hbB).mpr habM⟩, fun b' hb' => huniq b' ⟨hb'.1, (hF_eq a ha b' hb'.1).mp hb'.2⟩⟩
    · intro b hb
      rcases (hM_good t).2.2.1.2 b hb with ⟨a, ⟨haA, habM⟩, huniq⟩
      exact ⟨a, ⟨haA, (hF_eq a haA b hb).mpr habM⟩, fun a' ha' => huniq a' ⟨ha'.1, (hF_eq a' ha'.1 b hb).mp ha'.2⟩⟩
  -- Connectivity for `superreg_merge` over `I_good`
  have hF_conn : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
      (∀ u v : V, (u, v) ∈ F_tmp → (u ∈ U ↔ v ∈ U)) →
      ∃ t : Fin L', (A' t ∩ U).Nonempty ∧ (A' t \ U).Nonempty := by
    intro U hU_ne hU_top hU_inv
    by_contra hno; push_neg at hno
    have hdich : ∀ i ∈ I_good, A i ⊆ U ∨ Disjoint (A i) U := by
      intro i hi
      let t : Fin L' := e_good.symm ⟨i, hi⟩
      have ht_eq : A' t = A i := by simp only [A', t, e_good.apply_symm_apply]
      by_cases h1 : (A i ∩ U).Nonempty
      · left; intro x hx; by_contra hxU
        exact hno t (ht_eq ▸ h1) ⟨x, Finset.mem_sdiff.mpr ⟨ht_eq ▸ hx, hxU⟩⟩
      · right; rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.mp h1
    have hhit : ∀ W : Finset V, W.Nonempty → (∀ u v : V, (u, v) ∈ F_tmp → (u ∈ W ↔ v ∈ W)) →
        ∃ i ∈ I_good, (A i ∩ W).Nonempty := by
      intro W hW_ne hW_inv
      by_contra hnoW; push_neg at hnoW
      refine hPforb_acyc W hW_ne fun u hu => ?_
      have h1 : 0 < dOut F_tmp u := by rw [(hF_1fac.1 u).1]; omega
      rcases Finset.card_pos.mp h1 with ⟨e, he⟩
      rcases Finset.mem_filter.mp he with ⟨heF, rfl⟩
      have hvW : e.2 ∈ W := (hW_inv e.1 e.2 heF).mp hu
      rcases Finset.mem_union.mp heF with hPf | hMg
      · exact ⟨e.2, hvW, hPf⟩
      · exfalso
        rcases Finset.mem_biUnion.mp hMg with ⟨t, _, ht⟩
        exact hnoW (e_good t).1 (e_good t).2 ⟨e.1, Finset.mem_inter.mpr ⟨((hM_good t).2.1 e ht).1, hu⟩⟩
    rcases hhit U hU_ne hU_inv with ⟨i1, hi1G, hi1_ne⟩
    have hi1_sub : A i1 ⊆ U := by
      rcases hdich i1 hi1G with h | h
      · exact h
      · exfalso; rw [Finset.disjoint_iff_inter_eq_empty] at h
        exact Finset.not_nonempty_iff_eq_empty.mpr h hi1_ne
    have hUc_ne : (Finset.univ \ U).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hU_top (Finset.Subset.antisymm (Finset.subset_univ _) h)
    have hUc_inv : ∀ u v : V, (u, v) ∈ F_tmp → (u ∈ Finset.univ \ U ↔ v ∈ Finset.univ \ U) := by
      intro u v huv; simp [hU_inv u v huv]
    rcases hhit (Finset.univ \ U) hUc_ne hUc_inv with ⟨i2, hi2G, x2, hx2⟩
    rcases Finset.mem_inter.mp hx2 with ⟨hx2A, hx2Uc⟩
    have hx2_notU : x2 ∉ U := (Finset.mem_sdiff.mp hx2Uc).2
    -- Helper: if `S ⊆ Vc j ∩ U` with `|S| > m/2` and `j ∈ I_good`, then `A j ⊆ U`
    have hgt_half_imp : ∀ j ∈ I_good, ∀ S : Finset V, S ⊆ Vc j → S ⊆ U → (m : ℝ) / 2 < (S.card : ℝ) → A j ⊆ U := by
      intro j hjG S hSVc hSU hS_gt
      have hSA_ne : (S ∩ A j).Nonempty := by
        apply Finset.card_pos.mp
        have hsum : S.card + (A j).card = (S ∪ A j).card + (S ∩ A j).card := (Finset.card_union_add_card_inter _ _).symm
        have hunion_le : (S ∪ A j).card ≤ m := by
          rw [← hVc_card j]; exact Finset.card_le_card (Finset.union_subset hSVc (Finset.filter_subset _ _))
        have hA_gt : (m : ℝ) / 2 < ((A j).card : ℝ) := by
          have hm'_le : (A j).card ≤ m := by rw [← hVc_card j]; exact Finset.card_le_card (Finset.filter_subset _ _)
          have hsubR : ((m - (A j).card : ℕ) : ℝ) = (m : ℝ) - ((A j).card : ℝ) := Nat.cast_sub hm'_le
          have hdi := hA_diff j; nlinarith only [hdi, hsubR, hε_out1, hm_pos]
        have hsumR : (S.card : ℝ) + ((A j).card : ℝ) = ((S ∪ A j).card : ℝ) + ((S ∩ A j).card : ℝ) := by exact_mod_cast hsum
        have hunionR : ((S ∪ A j).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hunion_le
        have hposR : (0 : ℝ) < ((S ∩ A j).card : ℝ) := by linarith
        exact_mod_cast hposR
      rcases hSA_ne with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxS, hxA⟩
      rcases hdich j hjG with h | h
      · exact h
      · exfalso; exact Finset.disjoint_left.mp h hxA (hSU hxS)
    -- Helper: stepping a subset `S ⊆ Vc j ∩ U` forward across a matching in `F_tmp` preserves cardinality
    have hstep_match : ∀ j : Fin L, (∀ x ∈ Vc j, ∃ y ∈ Vc (cycSucc hL j), (x, y) ∈ F_tmp) →
        ∀ S : Finset V, S ⊆ Vc j → S ⊆ U →
        ∃ S' : Finset V, S' ⊆ Vc (cycSucc hL j) ∧ S' ⊆ U ∧ S'.card = S.card := by
      intro j hMstep S hSVc hSU
      let g : V → V := fun x => if hx : x ∈ Vc j then Classical.choose (hMstep x hx) else x
      refine ⟨S.image g, ?_, ?_, Finset.card_image_of_injOn ?_⟩
      · intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
        dsimp only [g]; rw [dif_pos (hSVc hxS)]; exact (Classical.choose_spec (hMstep x (hSVc hxS))).1
      · intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
        dsimp only [g]; rw [dif_pos (hSVc hxS)]
        exact (hU_inv x _ (Classical.choose_spec (hMstep x (hSVc hxS))).2).mp (hSU hxS)
      · intro x1 hx1 x2 hx2 hEq
        dsimp only [g] at hEq
        rw [dif_pos (hSVc hx1), dif_pos (hSVc hx2)] at hEq
        have he1 := (Classical.choose_spec (hMstep x1 (hSVc hx1))).2
        have he2 := (Classical.choose_spec (hMstep x2 (hSVc hx2))).2
        rw [← hEq] at he2
        exact congrArg Prod.fst (Finset.card_le_one.mp (le_of_eq (hF_1fac.1 _).2)
          _ (Finset.mem_filter.mpr ⟨he1, rfl⟩) _ (Finset.mem_filter.mpr ⟨he2, rfl⟩))
    -- Propagate around `C_L`: maintain `∃ S ⊆ Vc (cycShift i1 k), S ⊆ U ∧ (m : ℝ) / 2 < S.card`
    have hprop : ∀ k : ℕ, ∃ S : Finset V, S ⊆ Vc (cycShift hL i1 k) ∧ S ⊆ U ∧ (m : ℝ) / 2 < (S.card : ℝ) := by
      intro k
      induction k with
      | zero =>
        refine ⟨A i1, by rw [cycShift_zero]; exact Finset.filter_subset _ _, hi1_sub, ?_⟩
        have hm'_le : (A i1).card ≤ m := by rw [← hVc_card i1]; exact Finset.card_le_card (Finset.filter_subset _ _)
        have hsubR : ((m - (A i1).card : ℕ) : ℝ) = (m : ℝ) - ((A i1).card : ℝ) := Nat.cast_sub hm'_le
        have hdi := hA_diff i1; nlinarith only [hdi, hsubR, hε_out1, hm_pos]
      | succ k ih =>
        rcases ih with ⟨S, hSVc, hSU, hS_gt⟩
        set j := cycShift hL i1 k
        rw [cycShift_succ]
        by_cases hjG : j ∈ I_good
        · have hAjU : A j ⊆ U := hgt_half_imp j hjG S hSVc hSU hS_gt
          let t : Fin L' := e_good.symm ⟨j, hjG⟩
          have ht_eq : (e_good t).1 = j := congrArg Subtype.val (e_good.apply_symm_apply ⟨j, hjG⟩)
          have hBjU : B j ⊆ U := by
            intro b hb
            have hb' : b ∈ B' t := by simp only [B', ht_eq]; exact hb
            rcases (hF_pm t).2 b hb' with ⟨a, ⟨haA', habF⟩, _⟩
            have haA : a ∈ A j := by simp only [A', ht_eq] at haA'; exact haA'
            exact (hU_inv a b habF).mp (hAjU haA)
          refine ⟨B j, Finset.filter_subset _ _, hBjU, ?_⟩
          rw [hB_card j]
          have hm'_le : (A j).card ≤ m := by rw [← hVc_card j]; exact Finset.card_le_card (Finset.filter_subset _ _)
          have hsubR : ((m - (A j).card : ℕ) : ℝ) = (m : ℝ) - ((A j).card : ℝ) := Nat.cast_sub hm'_le
          have hdi := hA_diff j; nlinarith only [hdi, hsubR, hε_out1, hm_pos]
        · have hjF : j ∈ Ik_forb := by
            by_contra hnot; exact hjG (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩)
          rcases Finset.mem_image.mp hjF with ⟨s0, hs0, hj_eq⟩
          rw [Finset.mem_range] at hs0
          have hMstep : ∀ x ∈ Vc j, ∃ y ∈ Vc (cycSucc hL j), (x, y) ∈ F_tmp := by
            intro x hx
            by_cases hs0_0 : s0 = 0
            · subst hs0_0; rw [cycShift_zero] at hj_eq; rw [← hj_eq] at hx ⊢
              rcases hM0_pm.1 x hx with ⟨y, ⟨hyB, hxyM⟩, _⟩
              exact ⟨y, hyB, Finset.mem_union_left _ (Finset.mem_union_right _ hxyM)⟩
            · have h1 : 0 < dOut (M_step s0) x := by
                rw [(hM_step s0 hs0 (by omega)).2.2.1 x (hj_eq ▸ hx)]; omega
              rcases Finset.card_pos.mp h1 with ⟨e, he⟩
              rcases Finset.mem_filter.mp he with ⟨heM, rfl⟩
              have he2 : e.2 ∈ Vc (cycSucc hL j) := by
                have := ((hM_step s0 hs0 (by omega)).2.1 e heM).2; rwa [hj_eq] at this
              exact ⟨e.2, he2, Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s0, Finset.mem_Ico.mpr ⟨by omega, hs0⟩, heM⟩)))⟩
          rcases hstep_match j hMstep S hSVc hSU with ⟨S', hS'Vc, hS'U, hS'card⟩
          exact ⟨S', hS'Vc, hS'U, hS'card ▸ hS_gt⟩
    have hk_hit : cycShift hL i1 (L + i2.1 - i1.1) = i2 := by
      apply Fin.ext; simp only [cycShift]
      have : i1.1 + (L + i2.1 - i1.1) = L + i2.1 := by have := i1.2; omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt i2.2]
    rcases hprop (L + i2.1 - i1.1) with ⟨S2, hS2Vc, hS2U, hS2_gt⟩
    rw [hk_hit] at hS2Vc
    exact hx2_notU (hgt_half_imp i2 hi2G S2 hS2Vc hS2U hS2_gt hx2A)
  -- 9. Call `superreg_merge` to obtain directed Hamilton cycle `C ⊆ G` containing `P_forb`
  rcases (Classical.choose_spec
    (ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.Main.superreg_merge ε_out d
      hε_out0 hε_out1 hd hd1 (by
        unfold ε_out mergeEps
        have h0 : (0 : ℝ) ≤ d ^ 10 := by positivity
        have h1 : (10 : ℝ) ^ 6 * (d ^ 10 / (2 * 10 ^ 6)) = d ^ 10 / 2 := by ring
        linarith))).2 hcardV G G_sub F_tmp hG_loopless Finset.subset_union_right hF_sub_G hF_1fac
      L' A' B' d_pair
      (fun t1 t2 hne => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hVc_disj _ _ (fun hEq => hne (e_good.injective (Subtype.ext hEq)))))
      (fun t1 t2 hne => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hVc_disj _ _ (fun hEq => hne (e_good.injective (Subtype.ext (cycSucc_injective hL hEq))))))
      (fun t => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hVc_disj _ _ (by
          intro hEq; exact hsetup.2.2.2.2.2.2.1 _ (hsetup.2.2.2.2.2.2.2.2.2.2.1 (e_good t).1) hEq)))
      (fun t => ⟨hA_ge_m0 t, (hB_card _).symm⟩)
      hd_pair_bounds hG_superreg hF_pm hF_conn with ⟨C, hC⟩
  have hPforb_sub_C : P_forb ⊆ C := by
    intro e hePf
    have hC_sub_G : C ⊆ G := hC.2.1
    rcases hC.2.2 with ⟨σ, hCeq⟩
    have hn_pos : 0 < Fintype.card V := by omega
    let idx := σ.symm e.1
    let e' : V × V := dirCycleEdge hn_pos σ idx
    have he'C : e' ∈ C := by rw [hCeq]; exact Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩
    have he'1 : e'.1 = e.1 := Equiv.apply_symm_apply σ e.1
    have he'Pf : e' ∈ P_forb := by
      rcases Finset.mem_union.mp (hC_sub_G he'C) with h | hGsub
      · exact h
      · exfalso
        rcases Finset.mem_biUnion.mp hGsub with ⟨t, _, ht⟩
        have he1A : e.1 ∈ A' t := he'1 ▸ (Finset.mem_filter.mp ht).2.1
        have h0P1 : dOut P1 e.1 = 0 := (Finset.mem_filter.mp he1A).2
        have he1Vc : e.1 ∈ Vc (e_good t).1 := Finset.filter_subset _ _ he1A
        rw [hPforb_eq] at hePf
        rcases Finset.mem_union.mp hePf with hP1e | hMf
        · have hpos : 0 < dOut P1 e.1 := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨hP1e, rfl⟩⟩
          omega
        · rcases Finset.mem_union.mp hMf with hM0e | hMre
          · have hne : a_k ≠ (e_good t).1 := fun hEq =>
              (Finset.mem_sdiff.mp (e_good t).2).2
                (hEq ▸ Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), cycShift_zero hL a_k⟩)
            exact Finset.disjoint_left.mp (hVc_disj _ _ hne) (hM0_AB e hM0e).1 he1Vc
          · rcases Finset.mem_biUnion.mp hMre with ⟨s, hs, hes⟩
            have hne : cycShift hL a_k s ≠ (e_good t).1 := fun hEq =>
              (Finset.mem_sdiff.mp (e_good t).2).2
                (hEq ▸ Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2, rfl⟩)
            exact Finset.disjoint_left.mp (hVc_disj _ _ hne)
              ((hM_step s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1).2.1 e hes).1 he1Vc
    have hdOut_Pf_le : dOut P_forb e.1 ≤ 1 := by
      have hsub : P_forb ⊆ F_tmp := Finset.subset_union_left
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (le_of_eq (hF_1fac.1 e.1).1)
    have heq : e = e' := Finset.card_le_one.mp hdOut_Pf_le _
      (Finset.mem_filter.mpr ⟨hePf, rfl⟩) _ (Finset.mem_filter.mpr ⟨he'Pf, he'1⟩)
    rwa [heq]
  -- 10. Delete `M_Ik = M0 ∪ ⋃_{s ∈ [1, len_k)} M_step s` from `C` to form `L_k`
  set M_Ik : Finset (V × V) := M0 ∪ (Finset.Ico 1 len_k).biUnion M_step
  set L_k : Finset (V × V) := C \ M_Ik
  have hMIk_sub_C : M_Ik ⊆ C := by
    refine (Finset.union_subset ?_ ?_).trans hPforb_sub_C
    · exact Finset.subset_union_right
    · exact (Finset.biUnion_subset.mpr fun s hs => (Finset.subset_biUnion_of_mem M_step
        (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs).1, by
          have hs2 := (Finset.mem_Ico.mp hs).2; change s < len_k + (2 * N_half + 2); omega⟩)).trans
        Finset.subset_union_right).trans
        Finset.subset_union_left
  have hC_deg : ∀ v : V, dOut C v = 1 ∧ dIn C v = 1 := by
    intro v
    rcases hC.2.2 with ⟨g, hCg⟩
    have hn : 0 < Fintype.card V := by omega
    have hCeq : C = permGraph (g.permCongr (stdCycle (Fintype.card V) hn)) := by
      ext ⟨x, y⟩; rw [hCg, mem_permGraph, Finset.mem_image]
      constructor
      · rintro ⟨i, _, hi⟩; unfold dirCycleEdge at hi; rcases Prod.mk.inj hi with ⟨rfl, rfl⟩
        simp [Equiv.permCongr_apply, stdCycle]
      · intro h; refine ⟨g.symm x, Finset.mem_univ _, ?_⟩
        unfold dirCycleEdge; refine Prod.ext (Equiv.apply_symm_apply g x) ?_
        simpa [Equiv.permCongr_apply, stdCycle] using h
    rw [hCeq]; exact ⟨permGraph_dOut _ v, permGraph_dIn _ v⟩
  have hMIk_deg_out : ∀ v : V, dOut M_Ik v = dOut M0 v + ∑ s ∈ Finset.Ico 1 len_k, dOut (M_step s) v := by
    intro v
    have hdisj0 : Disjoint M0 ((Finset.Ico 1 len_k).biUnion M_step) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_biUnion.mp h2 with ⟨s, hs, hes⟩
      have hne : a_k ≠ cycShift hL a_k s := fun hEq => by
        have := cycShift_inj_of_lt hL a_k hL (by have := (Finset.mem_Ico.mp hs).2; omega)
          ((cycShift_zero hL a_k).trans hEq)
        have := (Finset.mem_Ico.mp hs).1; omega
      exact Finset.disjoint_left.mp (hVc_disj _ _ hne) (hM0_AB e h1).1
        ((hM_step s (by have := (Finset.mem_Ico.mp hs).2; omega) (Finset.mem_Ico.mp hs).1).2.1 e hes).1
    unfold dOut M_Ik
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj0),
      Finset.filter_biUnion, Finset.card_biUnion]
    intro s1 hs1 s2 hs2 hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (hM_step_disj s1 (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs1).1, by have := (Finset.mem_Ico.mp hs1).2; omega⟩)
        s2 (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs2).1, by have := (Finset.mem_Ico.mp hs2).2; omega⟩) hne)
  have hMIk_deg_in : ∀ v : V, dIn M_Ik v = dIn M0 v + ∑ s ∈ Finset.Ico 1 len_k, dIn (M_step s) v := by
    intro v
    have hdisj0 : Disjoint M0 ((Finset.Ico 1 len_k).biUnion M_step) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_biUnion.mp h2 with ⟨s, hs, hes⟩
      have hne : a_k ≠ cycShift hL a_k s := fun hEq => by
        have := cycShift_inj_of_lt hL a_k hL (by have := (Finset.mem_Ico.mp hs).2; omega)
          ((cycShift_zero hL a_k).trans hEq)
        have := (Finset.mem_Ico.mp hs).1; omega
      exact Finset.disjoint_left.mp (hVc_disj _ _ hne) (hM0_AB e h1).1
        ((hM_step s (by have := (Finset.mem_Ico.mp hs).2; omega) (Finset.mem_Ico.mp hs).1).2.1 e hes).1
    unfold dIn M_Ik
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj0),
      Finset.filter_biUnion, Finset.card_biUnion]
    intro s1 hs1 s2 hs2 hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (hM_step_disj s1 (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs1).1, by have := (Finset.mem_Ico.mp hs1).2; omega⟩)
        s2 (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs2).1, by have := (Finset.mem_Ico.mp hs2).2; omega⟩) hne)
  have hdOut_Lk : ∀ v : V, dOut L_k v = 1 - dOut M_Ik v := by
    intro v
    have heq : (C \ M_Ik).filter (fun e => e.1 = v) = C.filter (fun e => e.1 = v) \ M_Ik.filter (fun e => e.1 = v) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    unfold dOut L_k; rw [heq, Finset.card_sdiff (Finset.filter_subset_filter _ hMIk_sub_C)]
    exact congrArg (· - dOut M_Ik v) (hC_deg v).1
  have hdIn_Lk : ∀ v : V, dIn L_k v = 1 - dIn M_Ik v := by
    intro v
    have heq : (C \ M_Ik).filter (fun e => e.2 = v) = C.filter (fun e => e.2 = v) \ M_Ik.filter (fun e => e.2 = v) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    unfold dIn L_k; rw [heq, Finset.card_sdiff (Finset.filter_subset_filter _ hMIk_sub_C)]
    exact congrArg (· - dIn M_Ik v) (hC_deg v).2
  have hLk_Ik : ∀ i ∈ I_k, (∀ u ∈ Vc i, dOut L_k u = 0) ∧ (∀ w ∈ Vc (cycSucc hL i), dIn L_k w = 0) := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨s0, hs0, rfl⟩
    rw [Finset.mem_range] at hs0
    constructor
    · intro u hu; rw [hdOut_Lk, hMIk_deg_out]
      by_cases hs0_0 : s0 = 0
      · subst hs0_0; rw [cycShift_zero] at hu; rw [hM0_dOut1 u hu]; omega
      · have hs0_Ico : s0 ∈ Finset.Ico 1 len_k := Finset.mem_Ico.mpr ⟨by omega, hs0⟩
        have hsum_ge : 1 ≤ ∑ s ∈ Finset.Ico 1 len_k, dOut (M_step s) u :=
          calc 1 = dOut (M_step s0) u := ((hM_step s0 (by omega) (by omega)).2.2.1 u hu).symm
            _ ≤ ∑ s ∈ Finset.Ico 1 len_k, dOut (M_step s) u :=
              Finset.single_le_sum (f := fun s => dOut (M_step s) u) (fun _ _ => Nat.zero_le _) hs0_Ico
        omega
    · intro w hw; rw [hdIn_Lk, hMIk_deg_in]
      by_cases hs0_0 : s0 = 0
      · subst hs0_0; rw [cycShift_zero] at hw; rw [hM0_dIn1 w hw]; omega
      · have hs0_Ico : s0 ∈ Finset.Ico 1 len_k := Finset.mem_Ico.mpr ⟨by omega, hs0⟩
        have hsum_ge : 1 ≤ ∑ s ∈ Finset.Ico 1 len_k, dIn (M_step s) w :=
          calc 1 = dIn (M_step s0) w := ((hM_step s0 (by omega) (by omega)).2.2.2.2.1 w hw).symm
            _ ≤ ∑ s ∈ Finset.Ico 1 len_k, dIn (M_step s) w :=
              Finset.single_le_sum (f := fun s => dIn (M_step s) w) (fun _ _ => Nat.zero_le _) hs0_Ico
        omega
  have hLk_notIk : ∀ i ∉ I_k, (∀ u ∈ Vc i, dOut L_k u = 1) ∧ (∀ w ∈ Vc (cycSucc hL i), dIn L_k w = 1) := by
    intro i hi
    constructor
    · intro u hu; rw [hdOut_Lk, hMIk_deg_out]
      have h0 : dOut M0 u = 0 := hM0_dOut0 u (fun h => by
        have hne : a_k ≠ i := fun hEq => hi (hEq ▸ Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), cycShift_zero hL a_k⟩)
        exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h hu)
      have hsum : ∑ s ∈ Finset.Ico 1 len_k, dOut (M_step s) u = 0 :=
        Finset.sum_eq_zero fun s hs =>
          (hM_step s (by have := (Finset.mem_Ico.mp hs).2; omega) (Finset.mem_Ico.mp hs).1).2.2.2.1 u (fun h => by
            have hne : cycShift hL a_k s ≠ i := fun hEq =>
              hi (hEq ▸ Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2, rfl⟩)
            exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h hu)
      rw [h0, hsum]
    · intro w hw; rw [hdIn_Lk, hMIk_deg_in]
      have h0 : dIn M0 w = 0 := hM0_dIn0 w (fun h => by
        have hne : cycSucc hL a_k ≠ cycSucc hL i := fun hEq =>
          hi ((cycSucc_injective hL hEq) ▸ Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), cycShift_zero hL a_k⟩)
        exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h hw)
      have hsum : ∑ s ∈ Finset.Ico 1 len_k, dIn (M_step s) w = 0 :=
        Finset.sum_eq_zero fun s hs =>
          (hM_step s (by have := (Finset.mem_Ico.mp hs).2; omega) (Finset.mem_Ico.mp hs).1).2.2.2.2.2.1 w (fun h => by
            have hne : cycSucc hL (cycShift hL a_k s) ≠ cycSucc hL i := fun hEq =>
              hi ((cycSucc_injective hL hEq) ▸ Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2, rfl⟩)
            exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h hw)
      rw [h0, hsum]
  have hLk_acyc : NoClosedCycle L_k := by
    intro U hU_ne hU_step
    rcases hC.2.2 with ⟨g, hCg⟩
    have hn : 0 < Fintype.card V := by omega
    let τ : Equiv.Perm V := g.permCongr (stdCycle (Fintype.card V) hn)
    have hCeq : C = permGraph τ := by
      ext ⟨x, y⟩; rw [hCg, mem_permGraph, Finset.mem_image]
      constructor
      · rintro ⟨i, _, hi⟩; unfold dirCycleEdge at hi; rcases Prod.mk.inj hi with ⟨rfl, rfl⟩
        simp [τ, Equiv.permCongr_apply, stdCycle]
      · intro h; refine ⟨g.symm x, Finset.mem_univ _, ?_⟩
        unfold dirCycleEdge; refine Prod.ext (Equiv.apply_symm_apply g x) ?_
        simpa [τ, Equiv.permCongr_apply, stdCycle] using h
    have hU_closed : ∀ x ∈ U, τ x ∈ U := by
      intro x hx
      rcases hU_step x hx with ⟨y, hyU, hxyLk⟩
      have hxyC : (x, y) ∈ permGraph τ := hCeq ▸ Finset.sdiff_subset hxyLk
      rw [mem_permGraph] at hxyC; rwa [hxyC]
    have hU_iter : ∀ k : ℕ, ∀ x ∈ U, (τ ^ k) x ∈ U := by
      intro k; induction k with
      | zero => intro x hx; simpa using hx
      | succ k ih =>
        intro x hx; rw [pow_succ', Equiv.Perm.mul_apply]; exact hU_closed _ (ih x hx)
    rcases hU_ne with ⟨u0, hu0U⟩
    -- Every `v : V` is in `U` since `stdCycle` is transitive
    have hU_all : ∀ v : V, v ∈ U := by
      intro v
      let i0 := g.symm u0
      let iv := g.symm v
      let d_step := (iv.1 + Fintype.card V - i0.1) % Fintype.card V
      have hiter_std : ∀ k : ℕ, ∀ j : Fin (Fintype.card V),
          ((stdCycle (Fintype.card V) hn) ^ k) j = ⟨(j.1 + k) % Fintype.card V, Nat.mod_lt _ hn⟩ := by
        intro k; induction k with
        | zero => intro j; apply Fin.ext; simp [Nat.mod_eq_of_lt j.2]
        | succ k ih =>
          intro j; rw [pow_succ', Equiv.Perm.mul_apply, ih]
          apply Fin.ext; simp [stdCycle, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
      have hτ_pow : (τ ^ d_step) u0 = v := by
        have hconj_all : ∀ k : ℕ, τ ^ k = g.permCongr ((stdCycle (Fintype.card V) hn) ^ k) := by
          intro k; induction k with
          | zero => ext x; simp [τ]
          | succ k ih =>
            ext x; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih]
            simp [τ, Equiv.permCongr_apply]
        have hconj := hconj_all d_step
        rw [hconj, Equiv.permCongr_apply, hiter_std]
        have hmod : (i0.1 + d_step) % Fintype.card V = iv.1 := by
          dsimp only [d_step]
          rw [Nat.add_mod_mod]
          have : i0.1 + (iv.1 + Fintype.card V - i0.1) = iv.1 + Fintype.card V := by have := i0.2; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt iv.2]
        have hfin : (⟨(i0.1 + d_step) % Fintype.card V, Nat.mod_lt _ hn⟩ : Fin (Fintype.card V)) = iv :=
          Fin.ext hmod
        change g ⟨(i0.1 + d_step) % Fintype.card V, _⟩ = v
        rw [hfin]; exact g.apply_symm_apply v
      rw [← hτ_pow]; exact hU_iter d_step u0 hu0U
    have hak_ne : (Vc a_k).Nonempty := Finset.card_pos.mp (by rw [hVc_card]; exact hsetup.1)
    rcases hak_ne with ⟨u_ak, hu_ak⟩
    rcases hU_step u_ak (hU_all u_ak) with ⟨y, _, hyLk⟩
    have h0 := (hLk_Ik a_k (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), cycShift_zero hL a_k⟩)).1 u_ak hu_ak
    have hpos : 0 < dOut L_k u_ak := Finset.card_pos.mpr ⟨(u_ak, y), Finset.mem_filter.mpr ⟨hyLk, rfl⟩⟩
    omega
  have hφ_in_Lk : ∀ r < T, ∀ i : Fin m, (φ r i, φ (r + 1) i) ∈ L_k := by
    intro r hr i
    have hmem_Mstep : (φ r i, φ (r + 1) i) ∈ M_step (len_k + r) :=
      (hM_step (len_k + r) (by omega) (by omega)).2.2.2.2.2.2 r hr rfl i
    have hmem_C : (φ r i, φ (r + 1) i) ∈ C := hPforb_sub_C
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨len_k + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hmem_Mstep⟩)))
    refine Finset.mem_sdiff.mpr ⟨hmem_C, fun hMIk => ?_⟩
    have h1r : φ r i ∈ Vc (cycShift hL a_k (len_k + r)) := by
      have := hφ_mem r (by omega) i; dsimp only [j_exit] at this; rwa [cycShift_add] at this
    rcases Finset.mem_union.mp hMIk with hM0e | hMre
    · have hne : a_k ≠ cycShift hL a_k (len_k + r) := fun hEq => by
        have := cycShift_inj_of_lt hL a_k hL (by omega) ((cycShift_zero hL a_k).trans hEq); omega
      exact Finset.disjoint_left.mp (hVc_disj _ _ hne) (hM0_AB _ hM0e).1 h1r
    · rcases Finset.mem_biUnion.mp hMre with ⟨s, hs, hes⟩
      rw [Finset.mem_Ico] at hs
      have hne : cycShift hL a_k s ≠ cycShift hL a_k (len_k + r) := fun hEq => by
        have := cycShift_inj_of_lt hL a_k (by omega) (by omega) hEq; omega
      exact Finset.disjoint_left.mp (hVc_disj _ _ hne)
        ((hM_step s (by omega) hs.1).2.1 _ hes).1 h1r
  refine ⟨L_k, φ, Finset.sdiff_subset.trans (hC.2.1.trans hG_Av), ?_, hLk_Ik, hLk_notIk, hLk_acyc,
    hφ_mem, hφ_inj, hφ_surj, hφ_in_Lk, ?_⟩
  · intro v hv0
    rw [hdOut_Lk, hdIn_Lk, hMIk_deg_out, hMIk_deg_in]
    have ho0 : dOut M0 v = 0 := hM0_dOut0 v (fun h => Finset.disjoint_left.mp (hV0_disj _) hv0 h)
    have hi0 : dIn M0 v = 0 := hM0_dIn0 v (fun h => Finset.disjoint_left.mp (hV0_disj _) hv0 h)
    have hso : ∑ s ∈ Finset.Ico 1 len_k, dOut (M_step s) v = 0 :=
      Finset.sum_eq_zero fun s hs => (hM_step s (by have := (Finset.mem_Ico.mp hs).2; omega) (Finset.mem_Ico.mp hs).1).2.2.2.1 v
        (fun h => Finset.disjoint_left.mp (hV0_disj _) hv0 h)
    have hsi : ∑ s ∈ Finset.Ico 1 len_k, dIn (M_step s) v = 0 :=
      Finset.sum_eq_zero fun s hs => (hM_step s (by have := (Finset.mem_Ico.mp hs).2; omega) (Finset.mem_Ico.mp hs).1).2.2.2.2.2.1 v
        (fun h => Finset.disjoint_left.mp (hV0_disj _) hv0 h)
    rw [ho0, hi0, hso, hsi]; exact ⟨rfl, rfl⟩
  · intro r p hp
    have hne_p : p.1 ≠ p.2 := chunkPairs_ne m q N_half r hp
    have h12 := hφ_c4 r p hp
    have hnotL : ∀ (x y1 y2 : V), (x, y1) ∈ L_k → y1 ≠ y2 → (x, y2) ∉ L_k := by
      intro x y1 y2 h1 hne h2
      have hd1 : dOut L_k x ≤ 1 := by rw [hdOut_Lk]; omega
      exact hne (congrArg Prod.snd (Finset.card_le_one.mp hd1 _ (Finset.mem_filter.mpr ⟨h1, rfl⟩)
        _ (Finset.mem_filter.mpr ⟨h2, rfl⟩)))
    exact ⟨Finset.mem_sdiff.mpr ⟨h12.1, hnotL _ _ _ (hφ_in_Lk r.1 r.2 p.1) (fun h => hne_p (hφ_inj (r.1 + 1) (by omega) h))⟩,
           Finset.mem_sdiff.mpr ⟨h12.2, hnotL _ _ _ (hφ_in_Lk r.1 r.2 p.2) (fun h => hne_p.symm (hφ_inj (r.1 + 1) (by omega) h))⟩⟩

/-! ### Part 4: Building one complete layer absorber (`L_k` + `T` switching triples) -/

/-- Converts a 1-factor `F` into a permutation `σ` with `permGraph σ = F`. -/
lemma exists_perm_of_isOneFactor {F : Finset (V × V)} (hF : IsOneFactor F) :
    ∃ σ : Equiv.Perm V, permGraph σ = F := by
  have hex : ∀ x : V, ∃ y : V, (x, y) ∈ F := by
    intro x
    have hpos : 0 < dOut F x := by rw [(hF.1 x).1]; omega
    rcases Finset.card_pos.mp hpos with ⟨e, he⟩
    rcases Finset.mem_filter.mp he with ⟨heF, rfl⟩
    exact ⟨e.2, heF⟩
  let f : V → V := fun x => Classical.choose (hex x)
  have hf_mem : ∀ x : V, (x, f x) ∈ F := fun x => Classical.choose_spec (hex x)
  have hf_inj : Function.Injective f := by
    intro x1 x2 hEq
    have h1 := hf_mem x1
    have h2 := hf_mem x2
    rw [← hEq] at h2
    exact congrArg Prod.fst (Finset.card_le_one.mp (le_of_eq (hF.1 (f x1)).2)
      _ (Finset.mem_filter.mpr ⟨h1, rfl⟩) _ (Finset.mem_filter.mpr ⟨h2, rfl⟩))
  let σ : Equiv.Perm V := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, ?_⟩
  ext ⟨x, y⟩; rw [mem_permGraph]
  constructor
  · intro h; subst h; exact hf_mem x
  · intro hxy
    exact congrArg Prod.snd (Finset.card_le_one.mp (le_of_eq (hF.1 x).1)
      _ (Finset.mem_filter.mpr ⟨hf_mem x, rfl⟩) _ (Finset.mem_filter.mpr ⟨hxy, rfl⟩))

set_option maxHeartbeats 4000000 in
/-- Builds one complete layer absorber `P_k = L_k ∪ Sw_k ⊆ D_avail` for the contiguous
cluster interval `I_k = {cycShift a_k s | s < len_k}`:
- `dOut P_k = dIn P_k = 3 * T + 1` on `V0` and on `Vc i` for `i ∉ I_k` (in-degree on `Vc (cycSucc i)`),
- `dOut P_k = 3 * T` on `Vc i` and `dIn P_k = 3 * T` on `Vc (cycSucc i)` for `i ∈ I_k`,
- For every 1-regular pure cyclic blow-up `F_k ⊆ D` supported on `I_k` and disjoint from `P_k`,
  `P_k ∪ F_k` has a directed Hamilton decomposition into `3 * T + 1` cycles! -/
theorem build_layer_absorber {L m len_k q N_half : ℕ} (hL : 0 < L) (hL7 : 7 ≤ L)
    {α ν τ ε d η γ : ℝ} (hα : 0 < α) (hν : 0 < ν) (hτ : 0 < τ) (hε : 0 < ε) (hd : 0 < d) (hd1 : d < 1)
    (hγ_pos : 0 < γ) (hγ_le_α : γ ≤ α) (hγ_le_d : γ ≤ d)
    (hτα : τ ≤ α / 8) (hντ : ν ≤ τ)
    (hε_small : ε ≤ ν * γ / (1024 * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ)))
    (hε_half : ε ≤ 1 / 2)
    (hε_cube : 24 * ε ≤ d * d * d / 8)
    (hε_out : ε ≤ mergeEps d / 128) (hγ_out : γ ≤ mergeEps d / 8)
    (hη_eps : η + ((3 * (2 * N_half + 2) + 4 : ℕ) : ℝ) / (m : ℝ) ≤ ε * ε)
    (hη_out : η + ((3 * (2 * N_half + 2) + 4 : ℕ) : ℝ) / (m : ℝ) ≤ (mergeEps d) * (mergeEps d) / 16)
    (hη_d : η + ((3 * (2 * N_half + 2) + 4 : ℕ) : ℝ) / (m : ℝ) ≤ d / 16)
    (hcardV : 3 ≤ Fintype.card V)
    {D D_avail : Finset (V × V)} (hD_loopless : IsLooplessDigraph D) (hsub : D_avail ⊆ D)
    {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)}
    (hsetup : IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R)
    (hD_deg : ∀ v : V, (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) + ((3 * (2 * N_half + 2) + 4 : ℕ) : ℝ) ≤ (dOut D_avail v : ℝ) ∧
      (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) + ((3 * (2 * N_half + 2) + 4 : ℕ) : ℝ) ≤ (dIn D_avail v : ℝ))
    (hdiff : ∀ v : V, (dOut (D \ D_avail) v : ℝ) ≤ η * (m : ℝ) ∧
      (dIn (D \ D_avail) v : ℝ) ≤ η * (m : ℝ))
    (hm : (64 : ℝ) / γ ≤ (m : ℝ))
    (hm_d3 : 64 / (d * d * d) ≤ (m : ℝ))
    (hm_merge : 2 * mergeM0 hd hd1 ≤ m)
    (hq_pos : 1 ≤ q) (hm_cov : m ≤ N_half * q)
    (hq_bd : (4 * q : ℝ) ≤ (d * d / 4) * (m : ℝ))
    (hq_cap : (4 * q + 12 : ℝ) ≤ (γ / 8) * (m : ℝ))
    (a_k : Fin L) (hlen_pos : 1 ≤ len_k)
    (hforb_lt : len_k + (2 * N_half + 2) < L)
    (hforb_card : ((len_k + (2 * N_half + 2) : ℕ) : ℝ) ≤ (ν / 3) * (L : ℝ)) :
    let T := 2 * N_half + 2
    let I_k := (Finset.range len_k).image (cycShift hL a_k)
    ∃ P_k : Finset (V × V),
      P_k ⊆ D_avail ∧
      (∀ v ∈ V0, dOut P_k v = 3 * T + 1 ∧ dIn P_k v = 3 * T + 1) ∧
      (∀ i ∈ I_k, (∀ u ∈ Vc i, dOut P_k u = 3 * T) ∧ (∀ w ∈ Vc (cycSucc hL i), dIn P_k w = 3 * T)) ∧
      (∀ i ∉ I_k, (∀ u ∈ Vc i, dOut P_k u = 3 * T + 1) ∧ (∀ w ∈ Vc (cycSucc hL i), dIn P_k w = 3 * T + 1)) ∧
      ∀ F_k : Finset (V × V),
        F_k ⊆ D → Disjoint F_k P_k →
        (∀ u v : V, (u, v) ∈ F_k → ∃ i ∈ I_k, u ∈ Vc i ∧ v ∈ Vc (cycSucc hL i)) →
        (∀ i ∈ I_k, (∀ u ∈ Vc i, dOut F_k u = 1) ∧ (∀ w ∈ Vc (cycSucc hL i), dIn F_k w = 1)) →
        HasDirHamiltonDecomposition (P_k ∪ F_k) (3 * T + 1) := by
  intro T I_k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hsetup.1
  have hVc_card := hsetup.2.1
  have hVc_disj := hsetup.2.2.1
  have hV0_disj := hsetup.2.2.2.1
  have hcover := hsetup.2.2.2.2.2.1
  have hm_d2 : 16 / (d * d) ≤ (m : ℝ) := by
    have h1 : 16 / (d * d) ≤ 64 / (d * d * d) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hd, hd1]
    linarith
  have hη_le_out : η ≤ (mergeEps d) * (mergeEps d) / 16 := by
    have : (0 : ℝ) ≤ ((3 * T + 4 : ℕ) : ℝ) / (m : ℝ) := by positivity
    linarith
  have hη_le_d : η ≤ d / 16 := by
    have : (0 : ℝ) ≤ ((3 * T + 4 : ℕ) : ℝ) / (m : ℝ) := by positivity
    linarith
  -- 1. Build acyclic layer `L_k` with `C_4`-chain `φ`
  rcases build_acyclic_layer_with_chain hL hα hν hτ hε hd hd1 hγ_pos hγ_le_α hγ_le_d hτα hντ
      hε_small hε_half hε_out hγ_out hη_le_out hη_le_d hcardV hD_loopless hsub hsetup
      (fun v => ⟨by have h0 : (0 : ℝ) ≤ ((3 * (2 * N_half + 2) + 4 : ℕ) : ℝ) := by positivity
                    linarith [(hD_deg v).1],
                 by have h0 : (0 : ℝ) ≤ ((3 * (2 * N_half + 2) + 4 : ℕ) : ℝ) := by positivity
                    linarith [(hD_deg v).2]⟩)
      hdiff hm hm_d2 hm_merge hq_bd a_k hlen_pos hforb_lt hforb_card with
    ⟨L_k, φ, hLk_sub, hLk_V0, hLk_Ik, hLk_notIk, hLk_acyc, hφ_mem, hφ_inj, hφ_surj, hφ_in_Lk, hφ_c4⟩
  set j_exit := cycShift hL a_k len_k
  -- 2. Define reserved cross-arcs `Cross_r` for each round `r : Fin T`
  let Cross_r : Fin T → Finset (V × V) := fun r =>
    ((chunkPairs m q N_half r).toFinset).biUnion (fun p =>
      {(φ r.1 p.1, φ (r.1 + 1) p.2), (φ r.1 p.2, φ (r.1 + 1) p.1)})
  let Cross_all : Finset (V × V) := Finset.univ.biUnion Cross_r
  have hCross_sub : Cross_all ⊆ D_avail \ L_k := by
    refine Finset.biUnion_subset.mpr fun r _ => Finset.biUnion_subset.mpr fun p hp => ?_
    have hp' := List.mem_toFinset.mp hp
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact (hφ_c4 r p hp').1
    · exact (hφ_c4 r p hp').2
  have hCross_deg : ∀ v : V, dOut Cross_all v ≤ 1 ∧ dIn Cross_all v ≤ 1 := by
    intro v
    constructor
    · refine Finset.card_le_one.mpr fun e1 he1 e2 he2 => ?_
      rcases Finset.mem_filter.mp he1 with ⟨he1C, hv1⟩
      rcases Finset.mem_filter.mp he2 with ⟨he2C, hv2⟩
      rcases Finset.mem_biUnion.mp he1C with ⟨r1, _, he1r⟩
      rcases Finset.mem_biUnion.mp he2C with ⟨r2, _, he2r⟩
      rcases Finset.mem_biUnion.mp he1r with ⟨p1, hp1, he1p⟩
      rcases Finset.mem_biUnion.mp he2r with ⟨p2, hp2, he2p⟩
      have hp1' := List.mem_toFinset.mp hp1; have hp2' := List.mem_toFinset.mp hp2
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1p he2p
      have hr_eq : r1 = r2 := by
        apply Fin.ext
        have h1 : v ∈ Vc (cycShift hL j_exit r1.1) := by
          rcases he1p with rfl | rfl <;> exact hv1 ▸ hφ_mem r1.1 (by omega) _
        have h2 : v ∈ Vc (cycShift hL j_exit r2.1) := by
          rcases he2p with rfl | rfl <;> exact hv2 ▸ hφ_mem r2.1 (by omega) _
        by_contra hne
        have hcl : cycShift hL j_exit r1.1 ≠ cycShift hL j_exit r2.1 := fun hEq =>
          hne (cycShift_inj_of_lt hL j_exit (by omega) (by omega) hEq)
        exact Finset.disjoint_left.mp (hVc_disj _ _ hcl) h1 h2
      subst hr_eq
      have hp_eq : p1 = p2 := by
        by_contra hne
        have hpw := chunkPairs_pairwise_disj m q N_half r1
        have hdisj : p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2 :=
          hpw.forall (fun a b h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩) hp1' hp2' hne
        rcases he1p with rfl | rfl <;> rcases he2p with rfl | rfl
        · exact hdisj.1 (hφ_inj r1.1 (by omega) (hv1.trans hv2.symm))
        · exact hdisj.2.1 (hφ_inj r1.1 (by omega) (hv1.trans hv2.symm))
        · exact hdisj.2.2.1 (hφ_inj r1.1 (by omega) (hv1.trans hv2.symm))
        · exact hdisj.2.2.2 (hφ_inj r1.1 (by omega) (hv1.trans hv2.symm))
      subst hp_eq
      rcases he1p with rfl | rfl <;> rcases he2p with rfl | rfl
      · rfl
      · exact absurd (hφ_inj r1.1 (by omega) (hv1.trans hv2.symm)) (chunkPairs_ne m q N_half r1 hp1')
      · exact absurd (hφ_inj r1.1 (by omega) (hv1.trans hv2.symm)) (chunkPairs_ne m q N_half r1 hp1').symm
      · rfl
    · refine Finset.card_le_one.mpr fun e1 he1 e2 he2 => ?_
      rcases Finset.mem_filter.mp he1 with ⟨he1C, hv1⟩
      rcases Finset.mem_filter.mp he2 with ⟨he2C, hv2⟩
      rcases Finset.mem_biUnion.mp he1C with ⟨r1, _, he1r⟩
      rcases Finset.mem_biUnion.mp he2C with ⟨r2, _, he2r⟩
      rcases Finset.mem_biUnion.mp he1r with ⟨p1, hp1, he1p⟩
      rcases Finset.mem_biUnion.mp he2r with ⟨p2, hp2, he2p⟩
      have hp1' := List.mem_toFinset.mp hp1; have hp2' := List.mem_toFinset.mp hp2
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1p he2p
      have hr_eq : r1 = r2 := by
        apply Fin.ext
        have h1 : v ∈ Vc (cycShift hL j_exit (r1.1 + 1)) := by
          rcases he1p with rfl | rfl <;> exact hv1 ▸ hφ_mem (r1.1 + 1) (by omega) _
        have h2 : v ∈ Vc (cycShift hL j_exit (r2.1 + 1)) := by
          rcases he2p with rfl | rfl <;> exact hv2 ▸ hφ_mem (r2.1 + 1) (by omega) _
        by_contra hne
        have hcl : cycShift hL j_exit (r1.1 + 1) ≠ cycShift hL j_exit (r2.1 + 1) := fun hEq =>
          hne (by have := cycShift_inj_of_lt hL j_exit (by omega) (by omega) hEq; omega)
        exact Finset.disjoint_left.mp (hVc_disj _ _ hcl) h1 h2
      subst hr_eq
      have hp_eq : p1 = p2 := by
        by_contra hne
        have hpw := chunkPairs_pairwise_disj m q N_half r1
        have hdisj : p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2 :=
          hpw.forall (fun a b h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩) hp1' hp2' hne
        rcases he1p with rfl | rfl <;> rcases he2p with rfl | rfl
        · exact hdisj.2.2.2 (hφ_inj (r1.1 + 1) (by omega) (hv1.trans hv2.symm))
        · exact hdisj.2.2.1 (hφ_inj (r1.1 + 1) (by omega) (hv1.trans hv2.symm))
        · exact hdisj.2.1 (hφ_inj (r1.1 + 1) (by omega) (hv1.trans hv2.symm))
        · exact hdisj.1 (hφ_inj (r1.1 + 1) (by omega) (hv1.trans hv2.symm))
      subst hp_eq
      rcases he1p with rfl | rfl <;> rcases he2p with rfl | rfl
      · rfl
      · exact absurd (hφ_inj (r1.1 + 1) (by omega) (hv1.trans hv2.symm)) (chunkPairs_ne m q N_half r1 hp1').symm
      · exact absurd (hφ_inj (r1.1 + 1) (by omega) (hv1.trans hv2.symm)) (chunkPairs_ne m q N_half r1 hp1')
      · rfl
  -- 3. Define `slots_of r` for each `r : Fin T`
  let slots_of : Fin T → List (C4Slot V L) := fun r =>
    (chunkPairs m q N_half r).map fun p =>
      { cl := cycShift hL j_exit r.1
        a := φ r.1 p.1
        a' := φ r.1 p.2
        b := φ (r.1 + 1) p.1
        b' := φ (r.1 + 1) p.2 }
  -- 4. Sequentially construct `T` switching triples `(C_sw r, C_par0 r, C_par1 r)`
  have hbuild_triples : ∀ k : ℕ, ∀ hk : k ≤ T,
      ∃ (C_sw C_par0 C_par1 : Fin k → Finset (V × V)),
        (∀ r : Fin k, C_sw r ⊆ D_avail \ L_k ∧ C_par0 r ⊆ D_avail \ L_k ∧ C_par1 r ⊆ D_avail \ L_k) ∧
        (∀ r : Fin k, Disjoint (C_sw r) (C_par0 r) ∧ Disjoint (C_sw r) (C_par1 r) ∧ Disjoint (C_par0 r) (C_par1 r)) ∧
        (∀ r1 r2 : Fin k, r1 ≠ r2 →
          Disjoint (C_sw r1 ∪ C_par0 r1 ∪ C_par1 r1) (C_sw r2 ∪ C_par0 r2 ∪ C_par1 r2)) ∧
        (∀ r : Fin k, IsDirHamiltonCycle D_avail (C_sw r) ∧ IsDirHamiltonCycle D_avail (C_par0 r) ∧
          IsDirHamiltonCycle D_avail (C_par1 r)) ∧
        (∀ r : Fin k, ∀ r' : Fin T, k ≤ r'.1 →
          Disjoint (C_sw r ∪ C_par0 r ∪ C_par1 r) (Cross_r r')) ∧
        (∀ (r : Fin k) (σ : Equiv.Perm V),
          Disjoint (permGraph σ) (C_sw r ∪ C_par0 r ∪ C_par1 r) →
          (∀ s ∈ slots_of ⟨r.1, by omega⟩, σ s.a = s.b ∧ σ s.a' = s.b') →
          ∃ (σ' : Equiv.Perm V) (H0 H1 H2 : Finset (V × V)),
            Disjoint (permGraph σ') H0 ∧ Disjoint (permGraph σ') H1 ∧ Disjoint (permGraph σ') H2 ∧
            Disjoint H0 H1 ∧ Disjoint H0 H2 ∧ Disjoint H1 H2 ∧
            permGraph σ' ∪ H0 ∪ H1 ∪ H2 = permGraph σ ∪ C_sw r ∪ C_par0 r ∪ C_par1 r ∧
            IsDirHamiltonCycle (permGraph σ ∪ C_sw r ∪ C_par0 r ∪ C_par1 r) H0 ∧
            IsDirHamiltonCycle (permGraph σ ∪ C_sw r ∪ C_par0 r ∪ C_par1 r) H1 ∧
            IsDirHamiltonCycle (permGraph σ ∪ C_sw r ∪ C_par0 r ∪ C_par1 r) H2 ∧
            (∀ s ∈ slots_of ⟨r.1, by omega⟩, σ'.SameCycle s.b s.b') ∧
            (∀ u v : V, σ.SameCycle u v → σ'.SameCycle u v) ∧
            (∀ x : V, (∀ s ∈ slots_of ⟨r.1, by omega⟩, x ≠ s.a ∧ x ≠ s.a') → σ' x = σ x)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun r => r.elim0, fun r => r.elim0, fun r => r.elim0,
        fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0,
        fun r => r.elim0, fun r => r.elim0⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨C_sw, C_par0, C_par1, hsub_t, hdisj_in, hdisj_bt, hHC_t, hdisj_cr, habs_t⟩
      let r_cur : Fin T := ⟨k, by omega⟩
      let Used_sw : Finset (V × V) := Finset.univ.biUnion (fun r : Fin k => C_sw r ∪ C_par0 r ∪ C_par1 r)
      let D_cur : Finset (V × V) := (((D_avail \ L_k) \ Used_sw) \ Cross_all) ∪ Cross_r r_cur
      have hDcur_sub_Av : D_cur ⊆ D_avail \ L_k := by
        refine Finset.union_subset (Finset.sdiff_subset.trans (Finset.sdiff_subset)) ?_
        exact (Finset.subset_biUnion_of_mem Cross_r (Finset.mem_univ r_cur)).trans hCross_sub
      have hDcur_sub : D_cur ⊆ D := hDcur_sub_Av.trans (Finset.sdiff_subset.trans hsub)
      have hDcur_disj_Used : Disjoint D_cur Used_sw := by
        rw [Finset.disjoint_left]; intro e he1 he2
        rcases Finset.mem_union.mp he1 with h1 | h2
        · exact (Finset.mem_sdiff.mp (Finset.sdiff_subset h1)).2 he2
        · rcases Finset.mem_biUnion.mp he2 with ⟨r, _, her⟩
          exact Finset.disjoint_left.mp (hdisj_cr r r_cur (by simp [r_cur])) her h2
      have hHC_deg : ∀ (C : Finset (V × V)), IsDirHamiltonCycle D_avail C → ∀ v : V, dOut C v = 1 ∧ dIn C v = 1 := by
        intro C hC v
        rcases hC.2.2 with ⟨g, hCg⟩
        have hn : 0 < Fintype.card V := by omega
        have hCeq : C = permGraph (g.permCongr (stdCycle (Fintype.card V) hn)) := by
          ext ⟨x, y⟩; rw [hCg, mem_permGraph, Finset.mem_image]
          constructor
          · rintro ⟨i, _, hi⟩; unfold dirCycleEdge at hi; rcases Prod.mk.inj hi with ⟨rfl, rfl⟩
            simp [Equiv.permCongr_apply, stdCycle]
          · intro h; refine ⟨g.symm x, Finset.mem_univ _, ?_⟩
            unfold dirCycleEdge; refine Prod.ext (Equiv.apply_symm_apply g x) ?_
            simpa [Equiv.permCongr_apply, stdCycle] using h
        rw [hCeq]; exact ⟨permGraph_dOut _ v, permGraph_dIn _ v⟩
      have hLk_deg_le : ∀ v : V, dOut L_k v ≤ 1 ∧ dIn L_k v ≤ 1 := by
        intro v
        rcases hcover v with hv0 | ⟨j, hvj⟩
        · exact ⟨le_of_eq (hLk_V0 v hv0).1, le_of_eq (hLk_V0 v hv0).2⟩
        · constructor
          · by_cases hj : j ∈ I_k
            · rw [(hLk_Ik j hj).1 v hvj]; omega
            · rw [(hLk_notIk j hj).1 v hvj]
          · let jp := cycPred hL j
            have hvj' : v ∈ Vc (cycSucc hL jp) := by rwa [cycSucc_cycPred]
            by_cases hjp : jp ∈ I_k
            · rw [(hLk_Ik jp hjp).2 v hvj']; omega
            · rw [(hLk_notIk jp hjp).2 v hvj']
      have hUsed_deg : ∀ v : V, dOut Used_sw v ≤ 3 * k ∧ dIn Used_sw v ≤ 3 * k := by
        intro v
        have ho : dOut Used_sw v ≤ ∑ r : Fin k, (dOut (C_sw r) v + dOut (C_par0 r) v + dOut (C_par1 r) v) := by
          unfold dOut Used_sw; rw [Finset.filter_biUnion]
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => ?_)
          rw [Finset.filter_union, Finset.filter_union]
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have hi : dIn Used_sw v ≤ ∑ r : Fin k, (dIn (C_sw r) v + dIn (C_par0 r) v + dIn (C_par1 r) v) := by
          unfold dIn Used_sw; rw [Finset.filter_biUnion]
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => ?_)
          rw [Finset.filter_union, Finset.filter_union]
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have hso : ∑ r : Fin k, (dOut (C_sw r) v + dOut (C_par0 r) v + dOut (C_par1 r) v) = 3 * k := by
          have : ∀ r : Fin k, dOut (C_sw r) v + dOut (C_par0 r) v + dOut (C_par1 r) v = 3 := fun r => by
            rw [(hHC_deg _ (hHC_t r).1 v).1, (hHC_deg _ (hHC_t r).2.1 v).1, (hHC_deg _ (hHC_t r).2.2 v).1]
          simp [this, mul_comm]
        have hsi : ∑ r : Fin k, (dIn (C_sw r) v + dIn (C_par0 r) v + dIn (C_par1 r) v) = 3 * k := by
          have : ∀ r : Fin k, dIn (C_sw r) v + dIn (C_par0 r) v + dIn (C_par1 r) v = 3 := fun r => by
            rw [(hHC_deg _ (hHC_t r).1 v).2, (hHC_deg _ (hHC_t r).2.1 v).2, (hHC_deg _ (hHC_t r).2.2 v).2]
          simp [this, mul_comm]
        exact ⟨hso ▸ ho, hsi ▸ hi⟩
      have hdiff_cur : ∀ v : V,
          (dOut (D \ D_cur) v : ℝ) ≤ (η + ((3 * k + 2 : ℕ) : ℝ) / (m : ℝ)) * (m : ℝ) ∧
          (dIn (D \ D_cur) v : ℝ) ≤ (η + ((3 * k + 2 : ℕ) : ℝ) / (m : ℝ)) * (m : ℝ) := by
        intro v
        have hsubD : D \ D_cur ⊆ (D \ D_avail) ∪ L_k ∪ Used_sw ∪ Cross_all := by
          intro e he; rcases Finset.mem_sdiff.mp he with ⟨heD, heNot⟩
          simp only [Finset.mem_union]
          by_cases hAv : e ∈ D_avail
          · by_cases hL : e ∈ L_k
            · left; left; right; exact hL
            · by_cases hU : e ∈ Used_sw
              · left; right; exact hU
              · by_cases hC : e ∈ Cross_all
                · right; exact hC
                · exfalso; exact heNot (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hAv, hL⟩, hU⟩, hC⟩))
          · left; left; left; exact Finset.mem_sdiff.mpr ⟨heD, hAv⟩
        have hmul : (η + ((3 * k + 2 : ℕ) : ℝ) / (m : ℝ)) * (m : ℝ) = η * (m : ℝ) + ((3 * k + 2 : ℕ) : ℝ) := by
          field_simp [ne_of_gt hm_pos]
        rw [hmul]
        constructor
        · have ho : dOut (D \ D_cur) v ≤ dOut (D \ D_avail) v + dOut L_k v + dOut Used_sw v + dOut Cross_all v := by
            unfold dOut
            calc ((D \ D_cur).filter (fun e => e.1 = v)).card
              ≤ (((D \ D_avail) ∪ L_k ∪ Used_sw ∪ Cross_all).filter (fun e => e.1 = v)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ hsubD)
              _ ≤ ((D \ D_avail).filter (fun e => e.1 = v)).card + (L_k.filter (fun e => e.1 = v)).card +
                  (Used_sw.filter (fun e => e.1 = v)).card + (Cross_all.filter (fun e => e.1 = v)).card := by
                rw [Finset.filter_union, Finset.filter_union, Finset.filter_union]
                exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
                  ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
          have h1 := (hLk_deg_le v).1; have h2 := (hUsed_deg v).1; have h3 := (hCross_deg v).1
          have hoR : (dOut (D \ D_cur) v : ℝ) ≤ (dOut (D \ D_avail) v : ℝ) + ((3 * k + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : dOut (D \ D_cur) v ≤ dOut (D \ D_avail) v + (3 * k + 2))
          linarith [(hdiff v).1]
        · have hi : dIn (D \ D_cur) v ≤ dIn (D \ D_avail) v + dIn L_k v + dIn Used_sw v + dIn Cross_all v := by
            unfold dIn
            calc ((D \ D_cur).filter (fun e => e.2 = v)).card
              ≤ (((D \ D_avail) ∪ L_k ∪ Used_sw ∪ Cross_all).filter (fun e => e.2 = v)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ hsubD)
              _ ≤ ((D \ D_avail).filter (fun e => e.2 = v)).card + (L_k.filter (fun e => e.2 = v)).card +
                  (Used_sw.filter (fun e => e.2 = v)).card + (Cross_all.filter (fun e => e.2 = v)).card := by
                rw [Finset.filter_union, Finset.filter_union, Finset.filter_union]
                exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
                  ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
          have h1 := (hLk_deg_le v).2; have h2 := (hUsed_deg v).2; have h3 := (hCross_deg v).2
          have hiR : (dIn (D \ D_cur) v : ℝ) ≤ (dIn (D \ D_avail) v : ℝ) + ((3 * k + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : dIn (D \ D_cur) v ≤ dIn (D \ D_avail) v + (3 * k + 2))
          linarith [(hdiff v).2]
      have hdeg_cur : ∀ v : V, (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) + 2 ≤ (dOut D_cur v : ℝ) ∧
          (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) + 2 ≤ (dIn D_cur v : ℝ) := by
        intro v
        have hsubAv : D_avail ⊆ D_cur ∪ L_k ∪ Used_sw ∪ Cross_all := by
          intro e he; simp only [Finset.mem_union]
          by_cases hL : e ∈ L_k
          · left; left; right; exact hL
          · by_cases hU : e ∈ Used_sw
            · left; right; exact hU
            · by_cases hC : e ∈ Cross_all
              · right; exact hC
              · left; left; left; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨he, hL⟩, hU⟩, hC⟩)
        constructor
        · have ho : dOut D_avail v ≤ dOut D_cur v + dOut L_k v + dOut Used_sw v + dOut Cross_all v := by
            unfold dOut
            calc (D_avail.filter (fun e => e.1 = v)).card
              ≤ ((D_cur ∪ L_k ∪ Used_sw ∪ Cross_all).filter (fun e => e.1 = v)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ hsubAv)
              _ ≤ (D_cur.filter (fun e => e.1 = v)).card + (L_k.filter (fun e => e.1 = v)).card +
                  (Used_sw.filter (fun e => e.1 = v)).card + (Cross_all.filter (fun e => e.1 = v)).card := by
                rw [Finset.filter_union, Finset.filter_union, Finset.filter_union]
                exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
                  ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
          have h1 := (hLk_deg_le v).1; have h2 := (hUsed_deg v).1; have h3 := (hCross_deg v).1
          have hoR : (dOut D_avail v : ℝ) ≤ (dOut D_cur v : ℝ) + ((3 * k + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : dOut D_avail v ≤ dOut D_cur v + (3 * k + 2))
          have hkle : ((3 * k + 2 : ℕ) : ℝ) + 2 ≤ ((3 * T + 4 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 3 * k + 2 + 2 ≤ 3 * T + 4)
          linarith [(hD_deg v).1]
        · have hi : dIn D_avail v ≤ dIn D_cur v + dIn L_k v + dIn Used_sw v + dIn Cross_all v := by
            unfold dIn
            calc (D_avail.filter (fun e => e.2 = v)).card
              ≤ ((D_cur ∪ L_k ∪ Used_sw ∪ Cross_all).filter (fun e => e.2 = v)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ hsubAv)
              _ ≤ (D_cur.filter (fun e => e.2 = v)).card + (L_k.filter (fun e => e.2 = v)).card +
                  (Used_sw.filter (fun e => e.2 = v)).card + (Cross_all.filter (fun e => e.2 = v)).card := by
                rw [Finset.filter_union, Finset.filter_union, Finset.filter_union]
                exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
                  ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
          have h1 := (hLk_deg_le v).2; have h2 := (hUsed_deg v).2; have h3 := (hCross_deg v).2
          have hiR : (dIn D_avail v : ℝ) ≤ (dIn D_cur v : ℝ) + ((3 * k + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : dIn D_avail v ≤ dIn D_cur v + (3 * k + 2))
          have hkle : ((3 * k + 2 : ℕ) : ℝ) + 2 ≤ ((3 * T + 4 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 3 * k + 2 + 2 ≤ 3 * T + 4)
          linarith [(hD_deg v).2]
      have hη_cur_le : η + ((3 * k + 2 : ℕ) : ℝ) / (m : ℝ) + 2 / (m : ℝ) ≤
          η + ((3 * T + 4 : ℕ) : ℝ) / (m : ℝ) := by
        have h1 : ((3 * k + 2 : ℕ) : ℝ) + 2 ≤ ((3 * T + 4 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 3 * k + 2 + 2 ≤ 3 * T + 4)
        have h2 : (((3 * k + 2 : ℕ) : ℝ) + 2) / (m : ℝ) ≤ ((3 * T + 4 : ℕ) : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right h1 hm_pos.le
        linarith [add_div ((3 * k + 2 : ℕ) : ℝ) (2 : ℝ) (m : ℝ)]
      -- Set up `j0` and `slots = slots_of r_cur`
      set j_r : Fin L := cycShift hL j_exit r_cur.1
      set j0 : Fin L := cycShift hL j_r (L - 4)
      set sls : List (C4Slot V L) := slots_of r_cur
      have hsls_len : sls.length ≤ q := by
        simp only [sls, slots_of, List.length_map]; exact chunkPairs_length_le m q N_half r_cur
      have hsls_cl : ∀ s ∈ sls,
          s.a ∈ Vc s.cl ∧ s.a' ∈ Vc s.cl ∧
          s.b ∈ Vc (cycSucc hL s.cl) ∧ s.b' ∈ Vc (cycSucc hL s.cl) ∧
          s.a ≠ s.a' ∧ s.b ≠ s.b' ∧
          (s.a', s.b) ∈ D_cur ∧ (s.a, s.b') ∈ D_cur := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨p, hp, rfl⟩
        have hne_p := chunkPairs_ne m q N_half r_cur hp
        have hsucc : cycSucc hL (cycShift hL j_exit r_cur.1) = cycShift hL j_exit (r_cur.1 + 1) :=
          (cycShift_succ hL j_exit r_cur.1).symm
        refine ⟨hφ_mem r_cur.1 (by omega) p.1, hφ_mem r_cur.1 (by omega) p.2,
          hsucc ▸ hφ_mem (r_cur.1 + 1) (by omega) p.1, hsucc ▸ hφ_mem (r_cur.1 + 1) (by omega) p.2,
          fun h => hne_p (hφ_inj r_cur.1 (by omega) h),
          fun h => hne_p (hφ_inj (r_cur.1 + 1) (by omega) h),
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, by simp⟩),
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, by simp⟩)⟩
      have hsls_pw : sls.Pairwise (fun s1 s2 => Disjoint s1.verts s2.verts) := by
        dsimp only [sls, slots_of]; rw [List.pairwise_map]
        refine (chunkPairs_pairwise_disj m q N_half r_cur).imp fun {p1 p2} hdisj => ?_
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hAB : ∀ u ∈ Vc (cycShift hL j_exit r_cur.1), ∀ v ∈ Vc (cycShift hL j_exit (r_cur.1 + 1)), u ≠ v := by
          intro u hu v hv hEq
          have hne : cycShift hL j_exit r_cur.1 ≠ cycShift hL j_exit (r_cur.1 + 1) := fun h => by
            have := cycShift_inj_of_lt hL j_exit (by omega) (by omega) h; omega
          exact Finset.disjoint_left.mp (hVc_disj _ _ hne) hu (hEq ▸ hv)
        simp only [C4Slot.verts, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl | rfl | rfl <;> rcases hx2 with h | h | h | h
        · exact hdisj.1 (hφ_inj r_cur.1 (by omega) h)
        · exact hdisj.2.1 (hφ_inj r_cur.1 (by omega) h)
        · exact hAB _ (hφ_mem r_cur.1 (by omega) _) _ (hφ_mem (r_cur.1 + 1) (by omega) _) h
        · exact hAB _ (hφ_mem r_cur.1 (by omega) _) _ (hφ_mem (r_cur.1 + 1) (by omega) _) h
        · exact hdisj.2.2.1 (hφ_inj r_cur.1 (by omega) h)
        · exact hdisj.2.2.2 (hφ_inj r_cur.1 (by omega) h)
        · exact hAB _ (hφ_mem r_cur.1 (by omega) _) _ (hφ_mem (r_cur.1 + 1) (by omega) _) h
        · exact hAB _ (hφ_mem r_cur.1 (by omega) _) _ (hφ_mem (r_cur.1 + 1) (by omega) _) h
        · exact (hAB _ (hφ_mem r_cur.1 (by omega) _) _ (hφ_mem (r_cur.1 + 1) (by omega) _)).symm h
        · exact (hAB _ (hφ_mem r_cur.1 (by omega) _) _ (hφ_mem (r_cur.1 + 1) (by omega) _)).symm h
        · exact hdisj.1 (hφ_inj (r_cur.1 + 1) (by omega) h)
        · exact hdisj.2.1 (hφ_inj (r_cur.1 + 1) (by omega) h)
        · exact (hAB _ (hφ_mem r_cur.1 (by omega) _) _ (hφ_mem (r_cur.1 + 1) (by omega) _)).symm h
        · exact (hAB _ (hφ_mem r_cur.1 (by omega) _) _ (hφ_mem (r_cur.1 + 1) (by omega) _)).symm h
        · exact hdisj.2.2.1 (hφ_inj (r_cur.1 + 1) (by omega) h)
        · exact hdisj.2.2.2 (hφ_inj (r_cur.1 + 1) (by omega) h)
      have hsls_all_cl : ∀ s ∈ sls, s.cl = j_r := by
        intro s hs; rcases List.mem_map.mp hs with ⟨p, _, rfl⟩; rfl
      have hdist_j0_jr : cycDistPos hL j0 j_r = 4 := by
        unfold cycDistPos
        have hj0_val : j0.1 = (j_r.1 + (L - 4)) % L := rfl
        have h1 : (j_r.1 + L - j0.1) % L = 4 := by
          rw [hj0_val]
          by_cases hlt : j_r.1 + (L - 4) < L
          · rw [Nat.mod_eq_of_lt hlt]
            have : j_r.1 + L - (j_r.1 + (L - 4)) = 4 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          · have hsub_lt : j_r.1 + (L - 4) - L < L := by have := j_r.2; omega
            rw [Nat.mod_eq_sub_mod (by omega : L ≤ j_r.1 + (L - 4)), Nat.mod_eq_of_lt hsub_lt]
            have : j_r.1 + L - (j_r.1 + (L - 4) - L) = L + 4 := by have := j_r.2; omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hne : j0 ≠ j_r := by
          intro hEq; rw [hEq] at h1
          have : j_r.1 + L - j_r.1 = L := by omega
          rw [this, Nat.mod_self] at h1; omega
        rw [if_neg hne, h1]
      have hdist_jr_jr : cycDistPos hL j_r j_r = L := by
        unfold cycDistPos
        have : (j_r.1 + L - j_r.1) % L = 0 := by
          have h1 : j_r.1 + L - j_r.1 = L := by omega
          rw [h1, Nat.mod_self]
        rw [this]; simp
      have hsls_gaps : ∀ (idx : ℕ) (hidx : idx < sls.length),
          let prev_cl := if h0 : idx = 0 then j0 else (sls[idx - 1]'(by omega)).cl
          4 ≤ cycDistPos hL prev_cl (sls[idx]'hidx).cl := by
        intro idx hidx
        have hcur_cl : (sls[idx]'hidx).cl = j_r := hsls_all_cl _ (List.getElem_mem hidx)
        dsimp only; split_ifs with h0
        · rw [hcur_cl, hdist_j0_jr]
        · have hprev_cl : (sls[idx - 1]'(by omega)).cl = j_r := hsls_all_cl _ (List.getElem_mem (by omega))
          rw [hprev_cl, hcur_cl, hdist_jr_jr]; omega
      have hASV_bd : ∀ j : Fin L, ((sls.foldr (fun s acc => s.verts ∪ acc) ∅) ∩ Vc j).card ≤ 2 * q := by
        intro j
        have hcard_fold : ∀ l : List (C4Slot V L),
            (∀ s ∈ l, s.a ∈ Vc j_r ∧ s.a' ∈ Vc j_r ∧ s.b ∈ Vc (cycSucc hL j_r) ∧ s.b' ∈ Vc (cycSucc hL j_r)) →
            ((l.foldr (fun s acc => s.verts ∪ acc) ∅) ∩ Vc j).card ≤ 2 * l.length := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons s tl ih =>
            intro hl
            simp only [List.foldr_cons, List.length_cons]
            have hsubU : (s.verts ∪ tl.foldr (fun s acc => s.verts ∪ acc) ∅) ∩ Vc j ⊆
                (s.verts ∩ Vc j) ∪ (tl.foldr (fun s acc => s.verts ∪ acc) ∅ ∩ Vc j) := by
              intro x hx; simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢
              rcases hx.1 with h1 | h2; exact Or.inl ⟨h1, hx.2⟩; exact Or.inr ⟨h2, hx.2⟩
            have hs_le : (s.verts ∩ Vc j).card ≤ 2 := by
              have hs_cl := hl s (List.mem_cons_self _ _)
              by_cases hj1 : j = j_r
              · subst hj1
                have hsub2 : s.verts ∩ Vc j_r ⊆ {s.a, s.a'} := by
                  intro x hx; rcases Finset.mem_inter.mp hx with ⟨hxV, hxj⟩
                  simp only [C4Slot.verts, Finset.mem_insert, Finset.mem_singleton] at hxV ⊢
                  rcases hxV with rfl | rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                  · exfalso; exact Finset.disjoint_left.mp (hVc_disj _ _ (fun hEq =>
                      hsetup.2.2.2.2.2.2.1 _ (hsetup.2.2.2.2.2.2.2.2.2.2.1 j_r) hEq)) hxj hs_cl.2.2.1
                  · exfalso; exact Finset.disjoint_left.mp (hVc_disj _ _ (fun hEq =>
                      hsetup.2.2.2.2.2.2.1 _ (hsetup.2.2.2.2.2.2.2.2.2.2.1 j_r) hEq)) hxj hs_cl.2.2.2
                exact (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))
              · by_cases hj2 : j = cycSucc hL j_r
                · subst hj2
                  have hsub2 : s.verts ∩ Vc (cycSucc hL j_r) ⊆ {s.b, s.b'} := by
                    intro x hx; rcases Finset.mem_inter.mp hx with ⟨hxV, hxj⟩
                    simp only [C4Slot.verts, Finset.mem_insert, Finset.mem_singleton] at hxV ⊢
                    rcases hxV with rfl | rfl | rfl | rfl
                    · exfalso; exact Finset.disjoint_left.mp (hVc_disj _ _ (fun hEq =>
                        hsetup.2.2.2.2.2.2.1 _ (hsetup.2.2.2.2.2.2.2.2.2.2.1 j_r) hEq.symm)) hxj hs_cl.1
                    · exfalso; exact Finset.disjoint_left.mp (hVc_disj _ _ (fun hEq =>
                        hsetup.2.2.2.2.2.2.1 _ (hsetup.2.2.2.2.2.2.2.2.2.2.1 j_r) hEq.symm)) hxj hs_cl.2.1
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                  exact (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by simp))
                · have hemp : s.verts ∩ Vc j = ∅ := by
                    rw [Finset.eq_empty_iff_forall_not_mem]; intro x hx
                    rcases Finset.mem_inter.mp hx with ⟨hxV, hxj⟩
                    simp only [C4Slot.verts, Finset.mem_insert, Finset.mem_singleton] at hxV
                    rcases hxV with rfl | rfl | rfl | rfl
                    · exact Finset.disjoint_left.mp (hVc_disj _ _ hj1) hxj hs_cl.1
                    · exact Finset.disjoint_left.mp (hVc_disj _ _ hj1) hxj hs_cl.2.1
                    · exact Finset.disjoint_left.mp (hVc_disj _ _ hj2) hxj hs_cl.2.2.1
                    · exact Finset.disjoint_left.mp (hVc_disj _ _ hj2) hxj hs_cl.2.2.2
                  rw [hemp]; simp
            have htl := ih (fun s' hs' => hl s' (List.mem_cons_of_mem _ hs'))
            exact (Finset.card_le_card hsubU).trans ((Finset.card_union_le _ _).trans (by omega))
        have h1 := hcard_fold sls (fun s hs => by
          have h := hsls_cl s hs; have hcl := hsls_all_cl s hs; rw [hcl] at h
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
        omega
      have hspan_bd : totalSlotSpan hL j0 sls ≤ q * L + 2 := by
        have hgo : ∀ (cur : Fin L) (l : List (C4Slot V L)),
            totalSlotSpan hL cur l ≤ l.length * L + 2 := by
          intro cur l
          induction l generalizing cur with
          | nil => simp [totalSlotSpan]
          | cons s tl ih =>
            simp only [totalSlotSpan, List.length_cons]
            have hd_le : cycDistPos hL cur s.cl ≤ L := by
              unfold cycDistPos; split_ifs with h0
              · exact le_rfl
              · exact le_of_lt (Nat.mod_lt _ hL)
            have htl := ih s.cl
            nlinarith
        have h1 := hgo j0 sls
        have h2 : sls.length * L ≤ q * L := Nat.mul_le_mul_right L hsls_len
        omega
      -- Call `build_switch_triple` on `D_cur`, `j0`, `sls`
      rcases build_switch_triple hL hL7 hα hν hτ hε hd hd1 hγ_pos hγ_le_α hγ_le_d
          hτα hντ hε_small hε_half hε_cube hε_out hγ_out
          (hη_cur_le.trans hη_eps) (hη_cur_le.trans hη_out) (hη_cur_le.trans hη_d)
          hcardV hD_loopless hDcur_sub hsetup hdeg_cur hdiff_cur hm hm_d3 hm_merge
          j0 sls hsls_cl hsls_pw hsls_gaps (2 * q) q hASV_bd hspan_bd
          (by push_cast; linarith) with
        ⟨C_sw_new, C_par0_new, C_par1_new, hsw_sub, h0_sub, h1_sub,
         hdisj_sw0, hdisj_sw1, hdisj_01, hHC_sw, hHC_0, hHC_1, habs_new⟩
      let C_sw' : Fin (k + 1) → Finset (V × V) := fun r => if hr : r.1 < k then C_sw ⟨r.1, hr⟩ else C_sw_new
      let C_par0' : Fin (k + 1) → Finset (V × V) := fun r => if hr : r.1 < k then C_par0 ⟨r.1, hr⟩ else C_par0_new
      let C_par1' : Fin (k + 1) → Finset (V × V) := fun r => if hr : r.1 < k then C_par1 ⟨r.1, hr⟩ else C_par1_new
      have hnew_sub_Av : C_sw_new ∪ C_par0_new ∪ C_par1_new ⊆ D_cur :=
        Finset.union_subset (Finset.union_subset hsw_sub h0_sub) h1_sub
      refine ⟨C_sw', C_par0', C_par1', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r; dsimp only [C_sw', C_par0', C_par1']; split_ifs with hr
        · exact hsub_t ⟨r.1, hr⟩
        · exact ⟨hsw_sub.trans hDcur_sub_Av, h0_sub.trans hDcur_sub_Av, h1_sub.trans hDcur_sub_Av⟩
      · intro r; dsimp only [C_sw', C_par0', C_par1']; split_ifs with hr
        · exact hdisj_in ⟨r.1, hr⟩
        · exact ⟨hdisj_sw0, hdisj_sw1, hdisj_01⟩
      · intro r1 r2 hne; dsimp only [C_sw', C_par0', C_par1']; split_ifs with h1 h2 h2
        · exact hdisj_bt ⟨r1.1, h1⟩ ⟨r2.1, h2⟩ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
        · exact Disjoint.symm (Disjoint.mono hnew_sub_Av
            (Finset.subset_biUnion_of_mem (fun r : Fin k => C_sw r ∪ C_par0 r ∪ C_par1 r)
              (Finset.mem_univ (⟨r1.1, h1⟩ : Fin k)))
            hDcur_disj_Used)
        · exact Disjoint.mono hnew_sub_Av
            (Finset.subset_biUnion_of_mem (fun r : Fin k => C_sw r ∪ C_par0 r ∪ C_par1 r)
              (Finset.mem_univ (⟨r2.1, h2⟩ : Fin k)))
            hDcur_disj_Used
        · exact absurd (Fin.ext (by omega : r1.1 = r2.1)) hne
      · intro r; dsimp only [C_sw', C_par0', C_par1']; split_ifs with hr
        · exact hHC_t ⟨r.1, hr⟩
        · exact ⟨⟨hHC_sw.1, hHC_sw.2.1.trans (hDcur_sub_Av.trans Finset.sdiff_subset), hHC_sw.2.2⟩,
                 ⟨hHC_0.1, hHC_0.2.1.trans (hDcur_sub_Av.trans Finset.sdiff_subset), hHC_0.2.2⟩,
                 ⟨hHC_1.1, hHC_1.2.1.trans (hDcur_sub_Av.trans Finset.sdiff_subset), hHC_1.2.2⟩⟩
      · intro r r' hr'; dsimp only [C_sw', C_par0', C_par1']; split_ifs with hr
        · exact hdisj_cr ⟨r.1, hr⟩ r' (by omega)
        · rw [Finset.disjoint_left]; intro e he1 he2
          have heDcur := hnew_sub_Av he1
          rcases Finset.mem_union.mp heDcur with hnotCr | hCr_cur
          · exact (Finset.mem_sdiff.mp hnotCr).2 (Finset.mem_biUnion.mpr ⟨r', Finset.mem_univ _, he2⟩)
          · -- `e ∈ Cross_r r_cur ∩ Cross_r r'` with `r_cur.1 = k < k + 1 ≤ r'.1`: tails are in disjoint clusters!
            rcases Finset.mem_biUnion.mp hCr_cur with ⟨p1, hp1, he1p⟩
            rcases Finset.mem_biUnion.mp he2 with ⟨p2, hp2, he2p⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at he1p he2p
            have h1 : e.1 ∈ Vc (cycShift hL j_exit r_cur.1) := by
              rcases he1p with rfl | rfl <;> exact hφ_mem r_cur.1 (by omega) _
            have h2 : e.1 ∈ Vc (cycShift hL j_exit r'.1) := by
              rcases he2p with rfl | rfl <;> exact hφ_mem r'.1 (by omega) _
            have hcl : cycShift hL j_exit r_cur.1 ≠ cycShift hL j_exit r'.1 := fun hEq => by
              have := cycShift_inj_of_lt hL j_exit (by omega) (by omega) hEq
              dsimp only [r_cur] at this; omega
            exact Finset.disjoint_left.mp (hVc_disj _ _ hcl) h1 h2
      · intro r σ hdisj hmatch
        dsimp only [C_sw', C_par0', C_par1'] at hdisj ⊢
        split_ifs at hdisj ⊢ with hr
        · exact habs_t ⟨r.1, hr⟩ σ hdisj hmatch
        · have hr_eq : (⟨r.1, by omega⟩ : Fin T) = r_cur := Fin.ext (by dsimp [r_cur]; omega)
          rw [hr_eq] at hmatch ⊢
          exact habs_new σ hdisj hmatch
  rcases hbuild_triples T le_rfl with ⟨C_sw, C_par0, C_par1, hsub_t, hdisj_in, hdisj_bt, hHC_t, _, habs_t⟩
  set Sw_all : Finset (V × V) := Finset.univ.biUnion (fun r : Fin T => C_sw r ∪ C_par0 r ∪ C_par1 r)
  set P_k : Finset (V × V) := L_k ∪ Sw_all
  have hLk_Sw_disj : Disjoint L_k Sw_all := by
    rw [Finset.disjoint_left]; intro e heL heSw
    rcases Finset.mem_biUnion.mp heSw with ⟨r, _, her⟩
    have heSub : e ∈ D_avail \ L_k := by
      rcases Finset.mem_union.mp her with h1 | h2
      · rcases Finset.mem_union.mp h1 with h1a | h1b
        · exact (hsub_t r).1 h1a
        · exact (hsub_t r).2.1 h1b
      · exact (hsub_t r).2.2 h2
    exact (Finset.mem_sdiff.mp heSub).2 heL
  have hHC_deg : ∀ (C : Finset (V × V)), IsDirHamiltonCycle D_avail C → ∀ v : V, dOut C v = 1 ∧ dIn C v = 1 := by
    intro C hC v
    rcases hC.2.2 with ⟨g, hCg⟩
    have hn : 0 < Fintype.card V := by omega
    have hCeq : C = permGraph (g.permCongr (stdCycle (Fintype.card V) hn)) := by
      ext ⟨x, y⟩; rw [hCg, mem_permGraph, Finset.mem_image]
      constructor
      · rintro ⟨i, _, hi⟩; unfold dirCycleEdge at hi; rcases Prod.mk.inj hi with ⟨rfl, rfl⟩
        simp [Equiv.permCongr_apply, stdCycle]
      · intro h; refine ⟨g.symm x, Finset.mem_univ _, ?_⟩
        unfold dirCycleEdge; refine Prod.ext (Equiv.apply_symm_apply g x) ?_
        simpa [Equiv.permCongr_apply, stdCycle] using h
    rw [hCeq]; exact ⟨permGraph_dOut _ v, permGraph_dIn _ v⟩
  have hSw_deg : ∀ v : V, dOut Sw_all v = 3 * T ∧ dIn Sw_all v = 3 * T := by
    intro v
    have ho : dOut Sw_all v = ∑ r : Fin T, (dOut (C_sw r) v + dOut (C_par0 r) v + dOut (C_par1 r) v) := by
      unfold dOut Sw_all; rw [Finset.filter_biUnion, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.filter_union,
          Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (Finset.disjoint_union_left.mpr ⟨(hdisj_in r).2.1, (hdisj_in r).2.2⟩)),
          Finset.filter_union,
          Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (hdisj_in r).1)]
      · intro r1 _ r2 _ hne
        exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj_bt r1 r2 hne)
    have hi : dIn Sw_all v = ∑ r : Fin T, (dIn (C_sw r) v + dIn (C_par0 r) v + dIn (C_par1 r) v) := by
      unfold dIn Sw_all; rw [Finset.filter_biUnion, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.filter_union,
          Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (Finset.disjoint_union_left.mpr ⟨(hdisj_in r).2.1, (hdisj_in r).2.2⟩)),
          Finset.filter_union,
          Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (hdisj_in r).1)]
      · intro r1 _ r2 _ hne
        exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj_bt r1 r2 hne)
    have h1 : ∀ r : Fin T, dOut (C_sw r) v + dOut (C_par0 r) v + dOut (C_par1 r) v = 3 := fun r => by
      rw [(hHC_deg _ (hHC_t r).1 v).1, (hHC_deg _ (hHC_t r).2.1 v).1, (hHC_deg _ (hHC_t r).2.2 v).1]
    have h2 : ∀ r : Fin T, dIn (C_sw r) v + dIn (C_par0 r) v + dIn (C_par1 r) v = 3 := fun r => by
      rw [(hHC_deg _ (hHC_t r).1 v).2, (hHC_deg _ (hHC_t r).2.1 v).2, (hHC_deg _ (hHC_t r).2.2 v).2]
    rw [ho, hi]; simp [h1, h2, mul_comm]
  have hdOut_Pk : ∀ v : V, dOut P_k v = dOut L_k v + 3 * T := by
    intro v; unfold dOut P_k
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hLk_Sw_disj)]
    exact congrArg (dOut L_k v + ·) (hSw_deg v).1
  have hdIn_Pk : ∀ v : V, dIn P_k v = dIn L_k v + 3 * T := by
    intro v; unfold dIn P_k
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hLk_Sw_disj)]
    exact congrArg (dIn L_k v + ·) (hSw_deg v).2
  refine ⟨P_k, Finset.union_subset hLk_sub (Finset.biUnion_subset.mpr fun r _ =>
      Finset.union_subset (Finset.union_subset ((hsub_t r).1.trans Finset.sdiff_subset)
        ((hsub_t r).2.1.trans Finset.sdiff_subset)) ((hsub_t r).2.2.trans Finset.sdiff_subset)),
    fun v hv0 => ⟨by rw [hdOut_Pk, (hLk_V0 v hv0).1]; omega, by rw [hdIn_Pk, (hLk_V0 v hv0).2]; omega⟩,
    fun i hi => ⟨fun u hu => by rw [hdOut_Pk, (hLk_Ik i hi).1 u hu]; omega,
                 fun w hw => by rw [hdIn_Pk, (hLk_Ik i hi).2 w hw]; omega⟩,
    fun i hi => ⟨fun u hu => by rw [hdOut_Pk, (hLk_notIk i hi).1 u hu]; omega,
                 fun w hw => by rw [hdIn_Pk, (hLk_notIk i hi).2 w hw]; omega⟩, ?_⟩
  -- 5. Absorption proof for any 1-regular pure cyclic blow-up `F_k` on `I_k` disjoint from `P_k`
  intro F_k hFk_sub hFk_disj hFk_supp hFk_deg
  have hFk_Lk_disj : Disjoint F_k L_k := Disjoint.mono_right Finset.subset_union_left hFk_disj
  have hFk_Sw_disj : Disjoint F_k Sw_all := Disjoint.mono_right Finset.subset_union_right hFk_disj
  have hFk_1fac : IsOneFactor (L_k ∪ F_k) := by
    refine ⟨?_, fun v hv => hD_loopless v ((Finset.union_subset (hLk_sub.trans hsub) hFk_sub) hv)⟩
    intro v
    have ho : dOut (L_k ∪ F_k) v = dOut L_k v + dOut F_k v := by
      unfold dOut; rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hFk_Lk_disj.symm)]
    have hi : dIn (L_k ∪ F_k) v = dIn L_k v + dIn F_k v := by
      unfold dIn; rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hFk_Lk_disj.symm)]
    rw [ho, hi]
    rcases hcover v with hv0 | ⟨j, hvj⟩
    · have hfo : dOut F_k v = 0 := by
        rw [dOut, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he h1; rcases hFk_supp e.1 e.2 he with ⟨i, _, hi1, _⟩
        exact Finset.disjoint_left.mp (hV0_disj i) hv0 (h1 ▸ hi1)
      have hfi : dIn F_k v = 0 := by
        rw [dIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he h2; rcases hFk_supp e.1 e.2 he with ⟨i, _, _, hi2⟩
        exact Finset.disjoint_left.mp (hV0_disj (cycSucc hL i)) hv0 (h2 ▸ hi2)
      rw [(hLk_V0 v hv0).1, (hLk_V0 v hv0).2, hfo, hfi]
      exact ⟨rfl, rfl⟩
    · constructor
      · by_cases hj : j ∈ I_k
        · rw [(hLk_Ik j hj).1 v hvj, (hFk_deg j hj).1 v hvj]
        · have hfo : dOut F_k v = 0 := by
            rw [dOut, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro e he h1; rcases hFk_supp e.1 e.2 he with ⟨i, hiI, hi1, _⟩
            exact Finset.disjoint_left.mp (hVc_disj i j (fun hEq => hj (hEq ▸ hiI))) hi1 (h1.symm ▸ hvj)
          rw [(hLk_notIk j hj).1 v hvj, hfo]
      · let jp := cycPred hL j
        have hvj' : v ∈ Vc (cycSucc hL jp) := by rwa [cycSucc_cycPred]
        by_cases hjp : jp ∈ I_k
        · rw [(hLk_Ik jp hjp).2 v hvj', (hFk_deg jp hjp).2 v hvj']
        · have hfi : dIn F_k v = 0 := by
            rw [dIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro e he h2; rcases hFk_supp e.1 e.2 he with ⟨i, hiI, _, hi2⟩
            have hne : cycSucc hL i ≠ j := fun hEq => by
              have hi_eq : i = jp := cycSucc_injective hL (hEq.trans (cycSucc_cycPred hL j).symm)
              exact hjp (hi_eq ▸ hiI)
            exact Finset.disjoint_left.mp (hVc_disj _ _ hne) hi2 (h2.symm ▸ hvj)
          rw [(hLk_notIk jp hjp).2 v hvj', hfi]
  rcases exists_perm_of_isOneFactor hFk_1fac with ⟨σ0, hσ0_eq⟩
  -- Every vertex is in the same `σ0`-cycle as some `φ 0 i`
  have hσ0_hit : ∀ u : V, ∃ i : Fin m, σ0.SameCycle u (φ 0 i) := by
    intro u
    set U : Finset V := Finset.univ.filter (fun x => σ0.SameCycle u x)
    have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Equiv.Perm.SameCycle.refl _ _⟩
    have hU_step : ∀ x ∈ U, σ0 x ∈ U ∧ (x, σ0 x) ∈ L_k ∪ F_k := by
      intro x hx
      have hsc := (Finset.mem_filter.mp hx).2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc.trans ⟨1, by simp⟩⟩, ?_⟩
      rw [← hσ0_eq, mem_permGraph]
    have hex_Fk : ∃ x ∈ U, (x, σ0 x) ∈ F_k := by
      by_contra hno; push_neg at hno
      refine hLk_acyc U ⟨u, huU⟩ fun x hx => ?_
      rcases hU_step x hx with ⟨hσxU, hmem⟩
      rcases Finset.mem_union.mp hmem with hLk | hF
      · exact ⟨σ0 x, hσxU, hLk⟩
      · exact absurd hF (hno x hx)
    rcases hex_Fk with ⟨x0, hx0U, hx0F⟩
    rcases hFk_supp x0 (σ0 x0) hx0F with ⟨i0, hi0I, hx0Vc, _⟩
    rcases Finset.mem_image.mp hi0I with ⟨s0, hs0, rfl⟩
    rw [Finset.mem_range] at hs0
    -- Walk forward `len_k - s0` steps through `F_k` to reach `Vc j_exit`
    have hwalk : ∀ d_step : ℕ, ∀ s : ℕ, s + d_step = len_k →
        ∀ x ∈ U, x ∈ Vc (cycShift hL a_k s) → ∃ y ∈ U, y ∈ Vc j_exit := by
      intro d_step
      induction d_step with
      | zero =>
        intro s hs x hxU hxVc
        have hsl : s = len_k := by omega
        subst hsl; exact ⟨x, hxU, hxVc⟩
      | succ d_step ih =>
        intro s hs x hxU hxVc
        rcases hU_step x hxU with ⟨hσxU, hmem⟩
        have hmemF : (x, σ0 x) ∈ F_k := by
          rcases Finset.mem_union.mp hmem with hLk | hF
          · exfalso
            have h0 := (hLk_Ik (cycShift hL a_k s) (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (by omega), rfl⟩)).1 x hxVc
            have hpos : 0 < dOut L_k x := Finset.card_pos.mpr ⟨(x, σ0 x), Finset.mem_filter.mpr ⟨hLk, rfl⟩⟩
            omega
          · exact hF
        rcases hFk_supp x (σ0 x) hmemF with ⟨i', _, hxVc', hσxVc'⟩
        have hi'_eq : i' = cycShift hL a_k s := by
          by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) hxVc' hxVc
        subst hi'_eq
        rw [← cycShift_succ] at hσxVc'
        exact ih (s + 1) (by omega) (σ0 x) hσxU hσxVc'
    rcases hwalk (len_k - s0) s0 (by omega) x0 hx0U hx0Vc with ⟨y, hyU, hyVc⟩
    rcases hφ_surj 0 (Nat.zero_le T) y (by rwa [cycShift_zero]) with ⟨i, hi⟩
    exact ⟨i, hi ▸ (Finset.mem_filter.mp hyU).2⟩
  -- Along the `C_4`-chain, `σ0 (φ r i) = φ (r + 1) i`, hence `σ0.SameCycle (φ 0 i) (φ r i)`
  have hσ0_chain : ∀ r < T, ∀ i : Fin m, σ0 (φ r i) = φ (r + 1) i := by
    intro r hr i
    have hmem : (φ r i, φ (r + 1) i) ∈ permGraph σ0 := hσ0_eq.symm ▸ Finset.mem_union_left _ (hφ_in_Lk r hr i)
    exact (mem_permGraph σ0 _ _).mp hmem
  have hσ0_sc_chain : ∀ r ≤ T, ∀ i : Fin m, σ0.SameCycle (φ 0 i) (φ r i) := by
    intro r
    induction r with
    | zero => intro _ i; exact Equiv.Perm.SameCycle.refl _ _
    | succ r ih =>
      intro hr i
      refine (ih (by omega) i).trans ?_
      rw [← hσ0_chain r (by omega) i]
      exact ⟨1, by simp⟩
  -- Apply the `T` switching triples sequentially
  have hsw_run : ∀ k : ℕ, k ≤ T →
      ∃ (σ : Equiv.Perm V) (H : Fin (3 * k) → Finset (V × V)),
        (∀ a : Fin (3 * k), Disjoint (permGraph σ) (H a)) ∧
        (∀ a b : Fin (3 * k), a ≠ b → Disjoint (H a) (H b)) ∧
        permGraph σ ∪ Finset.univ.biUnion H =
          permGraph σ0 ∪ (Finset.univ.filter (fun r : Fin T => r.1 < k)).biUnion
            (fun r => C_sw r ∪ C_par0 r ∪ C_par1 r) ∧
        (∀ a : Fin (3 * k), IsDirHamiltonCycle (P_k ∪ F_k) (H a)) ∧
        (∀ u v : V, σ0.SameCycle u v → σ.SameCycle u v) ∧
        (∀ r : Fin T, r.1 < k → ∀ p ∈ chunkPairs m q N_half r,
          σ.SameCycle (φ (r.1 + 1) p.1) (φ (r.1 + 1) p.2)) ∧
        (∀ r : Fin T, k ≤ r.1 → ∀ i : Fin m, σ (φ r.1 i) = φ (r.1 + 1) i) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨σ0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, ?_,
        fun a => a.elim0, fun _ _ h => h, fun r hr => by omega, fun r _ i => hσ0_chain r.1 r.2 i⟩
      have hemp : (Finset.univ.filter (fun r : Fin T => r.1 < 0)) = ∅ := by simp
      rw [hemp, Finset.biUnion_empty, Finset.union_empty]
      simp
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨σ, H, hdisj_σH, hdisj_HH, hunion_eq, hHC_H, hpres, hmerged, hfix⟩
      let r_cur : Fin T := ⟨k, by omega⟩
      have hdisj_σ_cur : Disjoint (permGraph σ) (C_sw r_cur ∪ C_par0 r_cur ∪ C_par1 r_cur) := by
        rw [Finset.disjoint_left]; intro e he1 he2
        have heU : e ∈ permGraph σ0 ∪ (Finset.univ.filter (fun r : Fin T => r.1 < k)).biUnion
            (fun r => C_sw r ∪ C_par0 r ∪ C_par1 r) := hunion_eq ▸ Finset.mem_union_left _ he1
        rcases Finset.mem_union.mp heU with h0 | hprev
        · rw [hσ0_eq] at h0
          rcases Finset.mem_union.mp h0 with hL | hF
          · exact Finset.disjoint_left.mp hLk_Sw_disj hL
              (Finset.mem_biUnion.mpr ⟨r_cur, Finset.mem_univ _, he2⟩)
          · exact Finset.disjoint_left.mp hFk_Sw_disj hF
              (Finset.mem_biUnion.mpr ⟨r_cur, Finset.mem_univ _, he2⟩)
        · rcases Finset.mem_biUnion.mp hprev with ⟨r', hr', her'⟩
          have hr'_lt : r'.1 < k := (Finset.mem_filter.mp hr').2
          exact Finset.disjoint_left.mp (hdisj_bt r' r_cur (fun hEq => by have := congrArg Fin.val hEq; dsimp [r_cur] at this; omega)) her' he2
      have hmatch_cur : ∀ s ∈ slots_of r_cur, σ s.a = s.b ∧ σ s.a' = s.b' := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨p, _, rfl⟩
        exact ⟨hfix r_cur le_rfl p.1, hfix r_cur le_rfl p.2⟩
      rcases habs_t r_cur σ hdisj_σ_cur hmatch_cur with
        ⟨σ', H0, H1, H2, hd_σ0, hd_σ1, hd_σ2, hd_01, hd_02, hd_12,
         hswap_eq, hHC0, hHC1, hHC2, hmerg_new, hpres_new, hfix_new⟩
      have hsub_PkFk : permGraph σ ∪ C_sw r_cur ∪ C_par0 r_cur ∪ C_par1 r_cur ⊆ P_k ∪ F_k := by
        have hσ_sub : permGraph σ ⊆ P_k ∪ F_k := by
          intro e he
          have heU : e ∈ permGraph σ0 ∪ (Finset.univ.filter (fun r : Fin T => r.1 < k)).biUnion
              (fun r => C_sw r ∪ C_par0 r ∪ C_par1 r) := hunion_eq ▸ Finset.mem_union_left _ he
          rcases Finset.mem_union.mp heU with h0 | hprev
          · rw [hσ0_eq] at h0; rcases Finset.mem_union.mp h0 with hL | hF
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hL)
            · exact Finset.mem_union_right _ hF
          · rcases Finset.mem_biUnion.mp hprev with ⟨r', _, her'⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r', Finset.mem_univ _, her'⟩))
        have hcur_sub : C_sw r_cur ∪ C_par0 r_cur ∪ C_par1 r_cur ⊆ P_k ∪ F_k :=
          (Finset.subset_biUnion_of_mem (fun r : Fin T => C_sw r ∪ C_par0 r ∪ C_par1 r) (Finset.mem_univ r_cur)).trans
            (Finset.subset_union_right.trans Finset.subset_union_left)
        intro e he; simp only [Finset.mem_union] at he
        rcases he with ((h1 | h2) | h3) | h4
        · exact hσ_sub h1
        · exact hcur_sub (Finset.mem_union_left _ (Finset.mem_union_left _ h2))
        · exact hcur_sub (Finset.mem_union_left _ (Finset.mem_union_right _ h3))
        · exact hcur_sub (Finset.mem_union_right _ h4)
      have hH_disj_new : ∀ a : Fin (3 * k), Disjoint (H a) (permGraph σ' ∪ H0 ∪ H1 ∪ H2) := by
        intro a; rw [hswap_eq, Finset.disjoint_left]; intro e heH he2
        simp only [Finset.mem_union] at he2
        rcases he2 with ((h1 | h2) | h3) | h4
        · exact Finset.disjoint_left.mp (hdisj_σH a) h1 heH
        · have heU : e ∈ permGraph σ0 ∪ (Finset.univ.filter (fun r : Fin T => r.1 < k)).biUnion
              (fun r => C_sw r ∪ C_par0 r ∪ C_par1 r) :=
            hunion_eq ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, heH⟩)
          have hcur : e ∈ C_sw r_cur ∪ C_par0 r_cur ∪ C_par1 r_cur := Finset.mem_union_left _ (Finset.mem_union_left _ h2)
          rcases Finset.mem_union.mp heU with h0 | hprev
          · rw [hσ0_eq] at h0; rcases Finset.mem_union.mp h0 with hL | hF
            · exact Finset.disjoint_left.mp hLk_Sw_disj hL (Finset.mem_biUnion.mpr ⟨r_cur, Finset.mem_univ _, hcur⟩)
            · exact Finset.disjoint_left.mp hFk_Sw_disj hF (Finset.mem_biUnion.mpr ⟨r_cur, Finset.mem_univ _, hcur⟩)
          · rcases Finset.mem_biUnion.mp hprev with ⟨r', hr', her'⟩
            have hr'_lt : r'.1 < k := (Finset.mem_filter.mp hr').2
            exact Finset.disjoint_left.mp (hdisj_bt r' r_cur (fun hEq => by have := congrArg Fin.val hEq; dsimp [r_cur] at this; omega)) her' hcur
        · have heU : e ∈ permGraph σ0 ∪ (Finset.univ.filter (fun r : Fin T => r.1 < k)).biUnion
              (fun r => C_sw r ∪ C_par0 r ∪ C_par1 r) :=
            hunion_eq ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, heH⟩)
          have hcur : e ∈ C_sw r_cur ∪ C_par0 r_cur ∪ C_par1 r_cur := Finset.mem_union_left _ (Finset.mem_union_right _ h3)
          rcases Finset.mem_union.mp heU with h0 | hprev
          · rw [hσ0_eq] at h0; rcases Finset.mem_union.mp h0 with hL | hF
            · exact Finset.disjoint_left.mp hLk_Sw_disj hL (Finset.mem_biUnion.mpr ⟨r_cur, Finset.mem_univ _, hcur⟩)
            · exact Finset.disjoint_left.mp hFk_Sw_disj hF (Finset.mem_biUnion.mpr ⟨r_cur, Finset.mem_univ _, hcur⟩)
          · rcases Finset.mem_biUnion.mp hprev with ⟨r', hr', her'⟩
            have hr'_lt : r'.1 < k := (Finset.mem_filter.mp hr').2
            exact Finset.disjoint_left.mp (hdisj_bt r' r_cur (fun hEq => by have := congrArg Fin.val hEq; dsimp [r_cur] at this; omega)) her' hcur
        · have heU : e ∈ permGraph σ0 ∪ (Finset.univ.filter (fun r : Fin T => r.1 < k)).biUnion
              (fun r => C_sw r ∪ C_par0 r ∪ C_par1 r) :=
            hunion_eq ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, heH⟩)
          have hcur : e ∈ C_sw r_cur ∪ C_par0 r_cur ∪ C_par1 r_cur := Finset.mem_union_right _ h4
          rcases Finset.mem_union.mp heU with h0 | hprev
          · rw [hσ0_eq] at h0; rcases Finset.mem_union.mp h0 with hL | hF
            · exact Finset.disjoint_left.mp hLk_Sw_disj hL (Finset.mem_biUnion.mpr ⟨r_cur, Finset.mem_univ _, hcur⟩)
            · exact Finset.disjoint_left.mp hFk_Sw_disj hF (Finset.mem_biUnion.mpr ⟨r_cur, Finset.mem_univ _, hcur⟩)
          · rcases Finset.mem_biUnion.mp hprev with ⟨r', hr', her'⟩
            have hr'_lt : r'.1 < k := (Finset.mem_filter.mp hr').2
            exact Finset.disjoint_left.mp (hdisj_bt r' r_cur (fun hEq => by have := congrArg Fin.val hEq; dsimp [r_cur] at this; omega)) her' hcur
      let H' : Fin (3 * (k + 1)) → Finset (V × V) := fun a =>
        if ha : a.1 < 3 * k then H ⟨a.1, ha⟩
        else if a.1 = 3 * k then H0
        else if a.1 = 3 * k + 1 then H1
        else H2
      refine ⟨σ', H', ?_, ?_, ?_, ?_, fun u v h => hpres_new u v (hpres u v h), ?_, ?_⟩
      · intro a; dsimp only [H']; split_ifs with ha h0 h1
        · exact Disjoint.symm (Disjoint.mono_right (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)) (hH_disj_new ⟨a.1, ha⟩))
        · exact hd_σ0
        · exact hd_σ1
        · exact hd_σ2
      · intro a b hne; dsimp only [H']
        by_cases ha : a.1 < 3 * k
        · rw [dif_pos ha]
          by_cases hb : b.1 < 3 * k
          · rw [dif_pos hb]; exact hdisj_HH ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
          · rw [dif_neg hb]; split_ifs
            · exact Disjoint.mono_right (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)) (hH_disj_new ⟨a.1, ha⟩)
            · exact Disjoint.mono_right (Finset.subset_union_right.trans Finset.subset_union_left) (hH_disj_new ⟨a.1, ha⟩)
            · exact Disjoint.mono_right Finset.subset_union_right (hH_disj_new ⟨a.1, ha⟩)
        · rw [dif_neg ha]
          by_cases hb : b.1 < 3 * k
          · rw [dif_pos hb]; split_ifs
            · exact (Disjoint.mono_right (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)) (hH_disj_new ⟨b.1, hb⟩)).symm
            · exact (Disjoint.mono_right (Finset.subset_union_right.trans Finset.subset_union_left) (hH_disj_new ⟨b.1, hb⟩)).symm
            · exact (Disjoint.mono_right Finset.subset_union_right (hH_disj_new ⟨b.1, hb⟩)).symm
          · rw [dif_neg hb]; split_ifs
            · exact absurd (Fin.ext (by omega : a.1 = b.1)) hne
            · exact hd_01
            · exact hd_02
            · exact hd_01.symm
            · exact absurd (Fin.ext (by omega : a.1 = b.1)) hne
            · exact hd_12
            · exact hd_02.symm
            · exact hd_12.symm
            · exact absurd (Fin.ext (by omega : a.1 = b.1)) hne
      · have hbi_eq : Finset.univ.biUnion H' = Finset.univ.biUnion H ∪ H0 ∪ H1 ∪ H2 := by
          ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro ⟨a, ha⟩; dsimp only [H'] at ha; split_ifs at ha with h1 h2 h3
            · left; left; left; exact ⟨⟨a.1, h1⟩, ha⟩
            · left; left; right; exact ha
            · left; right; exact ha
            · right; exact ha
          · rintro (((⟨a, ha⟩ | h0) | h1) | h2)
            · refine ⟨⟨a.1, by omega⟩, ?_⟩; dsimp only [H']; rw [dif_pos a.2]; exact ha
            · refine ⟨⟨3 * k, by omega⟩, ?_⟩; dsimp only [H']; rw [dif_neg (by omega), if_pos rfl]; exact h0
            · refine ⟨⟨3 * k + 1, by omega⟩, ?_⟩; dsimp only [H']; rw [dif_neg (by omega), if_neg (by omega), if_pos rfl]; exact h1
            · refine ⟨⟨3 * k + 2, by omega⟩, ?_⟩; dsimp only [H']; rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact h2
        have hflt_eq : Finset.univ.filter (fun r : Fin T => r.1 < k + 1) =
            insert r_cur (Finset.univ.filter (fun r : Fin T => r.1 < k)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, r_cur]; omega
        rw [hbi_eq, hflt_eq, Finset.biUnion_insert]
        calc permGraph σ' ∪ (Finset.univ.biUnion H ∪ H0 ∪ H1 ∪ H2)
            = (permGraph σ' ∪ H0 ∪ H1 ∪ H2) ∪ Finset.univ.biUnion H := by
              ext e; simp only [Finset.mem_union]; tauto
          _ = (permGraph σ ∪ C_sw r_cur ∪ C_par0 r_cur ∪ C_par1 r_cur) ∪ Finset.univ.biUnion H := by rw [hswap_eq]
          _ = (permGraph σ ∪ Finset.univ.biUnion H) ∪ (C_sw r_cur ∪ C_par0 r_cur ∪ C_par1 r_cur) := by
              ext e; simp only [Finset.mem_union]; tauto
          _ = (permGraph σ0 ∪ (Finset.univ.filter (fun r : Fin T => r.1 < k)).biUnion (fun r => C_sw r ∪ C_par0 r ∪ C_par1 r)) ∪
              (C_sw r_cur ∪ C_par0 r_cur ∪ C_par1 r_cur) := by rw [hunion_eq]
          _ = permGraph σ0 ∪ ((C_sw r_cur ∪ C_par0 r_cur ∪ C_par1 r_cur) ∪
              (Finset.univ.filter (fun r : Fin T => r.1 < k)).biUnion (fun r => C_sw r ∪ C_par0 r ∪ C_par1 r)) := by
              ext e; simp only [Finset.mem_union]; tauto
      · intro a; dsimp only [H']; split_ifs with ha h0 h1
        · exact hHC_H ⟨a.1, ha⟩
        · exact ⟨hHC0.1, hHC0.2.1.trans hsub_PkFk, hHC0.2.2⟩
        · exact ⟨hHC1.1, hHC1.2.1.trans hsub_PkFk, hHC1.2.2⟩
        · exact ⟨hHC2.1, hHC2.2.1.trans hsub_PkFk, hHC2.2.2⟩
      · intro r hr p hp
        by_cases hrk : r.1 < k
        · exact hpres_new _ _ (hmerged r hrk p hp)
        · have hreq : r = r_cur := Fin.ext (by dsimp [r_cur]; omega)
          subst hreq
          exact hmerg_new _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      · intro r hr i
        rw [hfix_new (φ r.1 i), hfix r (by omega) i]
        intro s hs
        rcases List.mem_map.mp hs with ⟨p, _, rfl⟩
        have h1 : φ r.1 i ∈ Vc (cycShift hL j_exit r.1) := hφ_mem r.1 (by omega) i
        have h2a : φ r_cur.1 p.1 ∈ Vc (cycShift hL j_exit r_cur.1) := hφ_mem r_cur.1 (by omega) p.1
        have h2b : φ r_cur.1 p.2 ∈ Vc (cycShift hL j_exit r_cur.1) := hφ_mem r_cur.1 (by omega) p.2
        have hcl : cycShift hL j_exit r.1 ≠ cycShift hL j_exit r_cur.1 := fun hEq => by
          have := cycShift_inj_of_lt hL j_exit (by omega) (by omega) hEq; dsimp [r_cur] at this; omega
        exact ⟨fun h => Finset.disjoint_left.mp (hVc_disj _ _ hcl) h1 (h ▸ h2a),
               fun h => Finset.disjoint_left.mp (hVc_disj _ _ hcl) h1 (h ▸ h2b)⟩
  rcases hsw_run T le_rfl with ⟨σT, H, hdisj_σH, hdisj_HH, hunion_eq, hHC_H, hpres, hmerged, _⟩
  -- 6. Show `σT` is a single Hamilton cycle!
  have hφ0_all_sc : ∀ i : ℕ, ∀ hi : i < m, σT.SameCycle (φ 0 ⟨0, hsetup.1⟩) (φ 0 ⟨i, hi⟩) := by
    intro i
    induction i with
    | zero => intro _; exact Equiv.Perm.SameCycle.refl _ _
    | succ i ih =>
      intro hi
      refine (ih (by omega)).trans ?_
      rcases chunkPairs_covers_step hq_pos hm_cov i hi with ⟨r, hr⟩
      have hsc1 : σT.SameCycle (φ 0 ⟨i, by omega⟩) (φ (r.1 + 1) ⟨i, by omega⟩) :=
        hpres _ _ (hσ0_sc_chain (r.1 + 1) (by omega) ⟨i, by omega⟩)
      have hsc2 : σT.SameCycle (φ (r.1 + 1) ⟨i, by omega⟩) (φ (r.1 + 1) ⟨i + 1, hi⟩) :=
        hmerged r r.2 _ hr
      have hsc3 : σT.SameCycle (φ (r.1 + 1) ⟨i + 1, hi⟩) (φ 0 ⟨i + 1, hi⟩) :=
        (hpres _ _ (hσ0_sc_chain (r.1 + 1) (by omega) ⟨i + 1, hi⟩)).symm
      exact hsc1.trans (hsc2.trans hsc3)
  have hσT_all_sc : ∀ u v : V, σT.SameCycle u v := by
    intro u v
    rcases hσ0_hit u with ⟨iu, hiu⟩
    rcases hσ0_hit v with ⟨iv, hiv⟩
    have h1 := hpres _ _ hiu
    have h2 := (hφ0_all_sc iu.1 iu.2).symm
    have h3 := hφ0_all_sc iv.1 iv.2
    have h4 := (hpres _ _ hiv).symm
    exact h1.trans (h2.trans (h3.trans h4))
  have hunion_full : permGraph σT ∪ Finset.univ.biUnion H = P_k ∪ F_k := by
    have hflt : Finset.univ.filter (fun r : Fin T => r.1 < T) = Finset.univ := by
      ext r; simp [r.2]
    rw [hunion_eq, hflt, hσ0_eq]
    ext e; simp only [P_k, Sw_all, Finset.mem_union]; tauto
  have hHC_σT : IsDirHamiltonCycle (P_k ∪ F_k) (permGraph σT) :=
    isDirHamiltonCycle_of_sameCycle σT hcardV
      (hunion_full ▸ Finset.subset_union_left) hσT_all_sc
  -- 7. Package `HasDirHamiltonDecomposition (P_k ∪ F_k) (3 * T + 1)`
  let H_all : Fin (3 * T + 1) → Finset (V × V) := fun a =>
    if ha : a.1 < 3 * T then H ⟨a.1, ha⟩ else permGraph σT
  refine ⟨H_all, ?_, ?_, ?_⟩
  · intro a; dsimp only [H_all]; split_ifs with ha
    · exact hHC_H ⟨a.1, ha⟩
    · exact hHC_σT
  · intro a b hne; dsimp only [H_all]; split_ifs with ha hb hb
    · exact hdisj_HH ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
    · exact (hdisj_σH ⟨a.1, ha⟩).symm
    · exact hdisj_σH ⟨b.1, hb⟩
    · exact absurd (Fin.ext (by omega : a.1 = b.1)) hne
  · rw [← hunion_full]
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨a, ha⟩; dsimp only [H_all] at ha; split_ifs at ha with hlt
      · exact Or.inr ⟨⟨a.1, hlt⟩, ha⟩
      · exact Or.inl ha
    · rintro (hσ | ⟨a, ha⟩)
      · refine ⟨⟨3 * T, by omega⟩, ?_⟩; dsimp only [H_all]; rw [dif_neg (by omega)]; exact hσ
      · refine ⟨⟨a.1, by omega⟩, ?_⟩; dsimp only [H_all]; rw [dif_pos a.2]; exact ha

end LayerHelpers

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.LayerBuild
