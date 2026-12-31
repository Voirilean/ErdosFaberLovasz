import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild.Params

/-!
# Greedy construction of `r_max` vertex-disjoint exceptional blocks `CB` (`Close/PgBuild`)
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

section ExceptionalBlocks

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Balanced assignment of `s_PE - 1 = 50 * closeV3SPEBlocks ν` indices to the 50 styles. -/
def cbStyleDef (ν : ℝ) : Fin (closeV3SPE ν - 1) → Fin 50 :=
  fun idx => ⟨idx.1 % 50, Nat.mod_lt _ (by norm_num)⟩

lemma cbStyleDef_card (ν : ℝ) (b : Fin 50) :
    (Finset.univ.filter (fun idx : Fin (closeV3SPE ν - 1) => cbStyleDef ν idx = b)).card =
      closeV3SPEBlocks ν := by
  have hlen : closeV3SPE ν - 1 = 50 * closeV3SPEBlocks ν := closeV3SPE_sub_one ν
  trans (Finset.univ : Finset (Fin (closeV3SPEBlocks ν))).card
  · refine Finset.card_bij
      (fun (idx : Fin (closeV3SPE ν - 1)) _ => (⟨idx.1 / 50, by omega⟩ : Fin (closeV3SPEBlocks ν))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i1 h1 i2 h2 hdiv
      have hb1 : i1.1 % 50 = b.1 := congrArg Fin.val (Finset.mem_filter.mp h1).2
      have hb2 : i2.1 % 50 = b.1 := congrArg Fin.val (Finset.mem_filter.mp h2).2
      have hq : i1.1 / 50 = i2.1 / 50 := congrArg Fin.val hdiv
      exact Fin.ext (by omega)
    · intro q _
      have hlt : 50 * q.1 + b.1 < closeV3SPE ν - 1 := by omega
      refine ⟨⟨50 * q.1 + b.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by dsimp [cbStyleDef]; omega)⟩,
        Fin.ext (by dsimp; omega)⟩
  · rw [Finset.card_univ, Fintype.card_fin]

omit [Fintype V] in
private lemma build_one_full_exc_aux
    (D' PrevArcs : Finset (V × V)) (V0 StyB UsedV : Finset V)
    (hDisj : Disjoint V0 StyB)
    (hOut : ∀ x ∈ V0, dOut PrevArcs x + UsedV.card + 2 * V0.card ≤ (StyB.filter (fun w => (x, w) ∈ D')).card)
    (hIn : ∀ x ∈ V0, dIn PrevArcs x + UsedV.card + 2 * V0.card ≤ (StyB.filter (fun u => (u, x) ∈ D')).card) :
    ∀ S : Finset V, S ⊆ V0 →
      ∃ (E : Finset (V × V)) (Used' : Finset V),
        E ⊆ D' \ PrevArcs ∧
        UsedV ⊆ Used' ∧
        Used'.card ≤ UsedV.card + 2 * S.card ∧
        (∀ a ∈ E, (a.1 ∈ S ∧ a.2 ∈ StyB ∧ a.2 ∈ Used' ∧ a.2 ∉ UsedV) ∨
          (a.2 ∈ S ∧ a.1 ∈ StyB ∧ a.1 ∈ Used' ∧ a.1 ∉ UsedV)) ∧
        (∀ x ∈ S, (E.filter (fun a => a.1 = x)).card = 1 ∧ (E.filter (fun a => a.2 = x)).card = 1) ∧
        (∀ v, v ∉ V0 → dOut E v + dIn E v ≤ 1) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨∅, UsedV, Finset.empty_subset _, Finset.Subset.refl _, by simp,
      fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ => by simp [dOut, dIn]⟩
  | @insert x S hxS ih =>
    intro hsub
    have hxV0 : x ∈ V0 := hsub (Finset.mem_insert_self x S)
    have hSV0 : S ⊆ V0 := (Finset.subset_insert x S).trans hsub
    obtain ⟨E, Used1, hE_sub, hU_sub, hU_card, hE_mem, hE_one, hE_vdisj⟩ := ih hSV0
    have hScard : S.card + 1 ≤ V0.card := by
      rw [← Finset.card_insert_of_not_mem hxS]; exact Finset.card_le_card hsub
    -- Pick out-neighbor w_out ∈ StyB \ Used1 with (x, w_out) ∈ D' \ PrevArcs
    let CandOut : Finset V := (StyB.filter (fun w => (x, w) ∈ D' ∧ (x, w) ∉ PrevArcs)) \ Used1
    have hCandOut_ne : CandOut.Nonempty := by
      have hcov : StyB.filter (fun w => (x, w) ∈ D') ⊆
          CandOut ∪ (StyB.filter (fun w => (x, w) ∈ PrevArcs)) ∪ Used1 := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwS, hwD⟩
        by_cases h1 : w ∈ Used1
        · exact Finset.mem_union_right _ h1
        · by_cases h2 : (x, w) ∈ PrevArcs
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwS, h2⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hwS, hwD, h2⟩, h1⟩))
      have hprev_le : (StyB.filter (fun w => (x, w) ∈ PrevArcs)).card ≤ dOut PrevArcs x := by
        refine Finset.card_le_card_of_injOn (fun w => (x, w)) ?_ ?_
        · intro w hw; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, rfl⟩
        · intro _ _ _ _ h; exact congrArg Prod.snd h
      have htot := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hO := hOut x hxV0
      exact Finset.card_pos.mp (by omega)
    obtain ⟨w_out, hw_out⟩ := hCandOut_ne
    have hw_out_notU1 : w_out ∉ Used1 := (Finset.mem_sdiff.mp hw_out).2
    have hw_out_Sty : w_out ∈ StyB := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw_out).1).1
    have hw_out_D : (x, w_out) ∈ D' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw_out).1).2.1
    have hw_out_notP : (x, w_out) ∉ PrevArcs := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw_out).1).2.2
    let Used2 : Finset V := insert w_out Used1
    have hU2_card : Used2.card ≤ UsedV.card + 2 * S.card + 1 := by
      dsimp only [Used2]; have := Finset.card_insert_le w_out Used1; omega
    -- Pick in-neighbor u_in ∈ StyB \ Used2 with (u_in, x) ∈ D' \ PrevArcs
    let CandIn : Finset V := (StyB.filter (fun u => (u, x) ∈ D' ∧ (u, x) ∉ PrevArcs)) \ Used2
    have hCandIn_ne : CandIn.Nonempty := by
      have hcov : StyB.filter (fun u => (u, x) ∈ D') ⊆
          CandIn ∪ (StyB.filter (fun u => (u, x) ∈ PrevArcs)) ∪ Used2 := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huS, huD⟩
        by_cases h1 : u ∈ Used2
        · exact Finset.mem_union_right _ h1
        · by_cases h2 : (u, x) ∈ PrevArcs
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huS, h2⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨huS, huD, h2⟩, h1⟩))
      have hprev_le : (StyB.filter (fun u => (u, x) ∈ PrevArcs)).card ≤ dIn PrevArcs x := by
        refine Finset.card_le_card_of_injOn (fun u => (u, x)) ?_ ?_
        · intro u hu; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩
        · intro _ _ _ _ h; exact congrArg Prod.fst h
      have htot := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hI := hIn x hxV0
      exact Finset.card_pos.mp (by omega)
    obtain ⟨u_in, hu_in⟩ := hCandIn_ne
    have hu_in_notU2 : u_in ∉ Used2 := (Finset.mem_sdiff.mp hu_in).2
    have hu_in_notU1 : u_in ∉ Used1 := fun h => hu_in_notU2 (Finset.mem_insert_of_mem h)
    have hu_ne_w : u_in ≠ w_out := fun h => hu_in_notU2 (h ▸ Finset.mem_insert_self w_out Used1)
    have hu_in_Sty : u_in ∈ StyB := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu_in).1).1
    have hu_in_D : (u_in, x) ∈ D' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu_in).1).2.1
    have hu_in_notP : (u_in, x) ∉ PrevArcs := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu_in).1).2.2
    have hw_notV0 : w_out ∉ V0 := Finset.disjoint_right.mp hDisj hw_out_Sty
    have hu_notV0 : u_in ∉ V0 := Finset.disjoint_right.mp hDisj hu_in_Sty
    have hE_no_x : ∀ a ∈ E, a.1 ≠ x ∧ a.2 ≠ x := by
      intro a ha
      rcases hE_mem a ha with ⟨h1, h2, _, _⟩ | ⟨h2, h1, _, _⟩
      · exact ⟨fun heq => hxS (heq ▸ h1), fun heq => Finset.disjoint_left.mp hDisj (heq ▸ hxV0) h2⟩
      · exact ⟨fun heq => Finset.disjoint_left.mp hDisj (heq ▸ hxV0) h1, fun heq => hxS (heq ▸ h2)⟩
    have hE_no_w : ∀ a ∈ E, a.1 ≠ w_out ∧ a.2 ≠ w_out := by
      intro a ha
      rcases hE_mem a ha with ⟨h1, _, h2U, _⟩ | ⟨h2, _, h1U, _⟩
      · exact ⟨fun heq => hw_notV0 (heq ▸ hSV0 h1), fun heq => hw_out_notU1 (heq ▸ h2U)⟩
      · exact ⟨fun heq => hw_out_notU1 (heq ▸ h1U), fun heq => hw_notV0 (heq ▸ hSV0 h2)⟩
    have hE_no_u : ∀ a ∈ E, a.1 ≠ u_in ∧ a.2 ≠ u_in := by
      intro a ha
      rcases hE_mem a ha with ⟨h1, _, h2U, _⟩ | ⟨h2, _, h1U, _⟩
      · exact ⟨fun heq => hu_notV0 (heq ▸ hSV0 h1), fun heq => hu_in_notU1 (heq ▸ h2U)⟩
      · exact ⟨fun heq => hu_in_notU1 (heq ▸ h1U), fun heq => hu_notV0 (heq ▸ hSV0 h2)⟩
    let E' : Finset (V × V) := insert (x, w_out) (insert (u_in, x) E)
    let Used' : Finset V := insert u_in Used2
    refine ⟨E', Used', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      simp only [E', Finset.mem_insert] at ha
      rcases ha with rfl | rfl | haE
      · exact Finset.mem_sdiff.mpr ⟨hw_out_D, hw_out_notP⟩
      · exact Finset.mem_sdiff.mpr ⟨hu_in_D, hu_in_notP⟩
      · exact hE_sub haE
    · exact hU_sub.trans ((Finset.subset_insert w_out Used1).trans (Finset.subset_insert u_in Used2))
    · rw [Finset.card_insert_of_not_mem hxS]
      dsimp only [Used']; have := Finset.card_insert_le u_in Used2; omega
    · intro a ha
      simp only [E', Finset.mem_insert] at ha
      rcases ha with rfl | rfl | haE
      · exact Or.inl ⟨Finset.mem_insert_self x S, hw_out_Sty,
          Finset.mem_insert_of_mem (Finset.mem_insert_self w_out Used1),
          fun h => hw_out_notU1 (hU_sub h)⟩
      · exact Or.inr ⟨Finset.mem_insert_self x S, hu_in_Sty,
          Finset.mem_insert_self u_in Used2,
          fun h => hu_in_notU1 (hU_sub h)⟩
      · rcases hE_mem a haE with ⟨h1, h2, hU, hnU⟩ | ⟨h2, h1, hU, hnU⟩
        · exact Or.inl ⟨Finset.mem_insert_of_mem h1, h2,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU), hnU⟩
        · exact Or.inr ⟨Finset.mem_insert_of_mem h2, h1,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU), hnU⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with hyx | hyS
      · subst hyx
        have hf1 : E'.filter (fun a => a.1 = y) = {(y, w_out)} := by
          ext a; simp only [E', Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | haE, h1⟩
            · rfl
            · dsimp at h1; exact (hu_notV0 (h1 ▸ hxV0)).elim
            · exact ((hE_no_x a haE).1 h1).elim
          · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
        have hf2 : E'.filter (fun a => a.2 = y) = {(u_in, y)} := by
          ext a; simp only [E', Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | haE, h2⟩
            · dsimp at h2; exact (hw_notV0 (h2 ▸ hxV0)).elim
            · rfl
            · exact ((hE_no_x a haE).2 h2).elim
          · rintro rfl; exact ⟨Or.inr (Or.inl rfl), rfl⟩
        rw [hf1, hf2]; simp
      · have hne : y ≠ x := fun h => hxS (h ▸ hyS)
        have hf1 : E'.filter (fun a => a.1 = y) = E.filter (fun a => a.1 = y) := by
          ext a; simp only [E', Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl | haE, h1⟩
            · exact (hne h1.symm).elim
            · dsimp at h1; exact (hu_notV0 (h1.symm ▸ hSV0 hyS)).elim
            · exact ⟨haE, h1⟩
          · rintro ⟨haE, h1⟩; exact ⟨Or.inr (Or.inr haE), h1⟩
        have hf2 : E'.filter (fun a => a.2 = y) = E.filter (fun a => a.2 = y) := by
          ext a; simp only [E', Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl | haE, h2⟩
            · dsimp at h2; exact (hw_notV0 (h2.symm ▸ hSV0 hyS)).elim
            · exact (hne h2.symm).elim
            · exact ⟨haE, h2⟩
          · rintro ⟨haE, h2⟩; exact ⟨Or.inr (Or.inr haE), h2⟩
        rw [hf1, hf2]; exact hE_one y hyS
    · intro v hv
      have hvx : v ≠ x := fun h => hv (h ▸ hxV0)
      by_cases hvw : v = w_out
      · have hf1 : E'.filter (fun a => a.1 = v) = ∅ := by
          ext a; simp only [E', Finset.mem_filter, Finset.mem_insert, Finset.not_mem_empty, iff_false]
          rintro ⟨rfl | rfl | haE, h1⟩
          · exact hvx h1.symm
          · exact hu_ne_w (h1.trans hvw)
          · exact (hE_no_w a haE).1 (h1.trans hvw)
        have hf2 : E'.filter (fun a => a.2 = v) = {(x, w_out)} := by
          ext a; simp only [E', Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | haE, h2⟩
            · rfl
            · exact (hvx h2.symm).elim
            · exact ((hE_no_w a haE).2 (h2.trans hvw)).elim
          · rintro rfl; exact ⟨Or.inl rfl, hvw.symm⟩
        simp [dOut, dIn, hf1, hf2]
      · by_cases hvu : v = u_in
        · have hf1 : E'.filter (fun a => a.1 = v) = {(u_in, x)} := by
            ext a; simp only [E', Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | haE, h1⟩
              · exact (hvx h1.symm).elim
              · rfl
              · exact ((hE_no_u a haE).1 (h1.trans hvu)).elim
            · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hvu.symm⟩
          have hf2 : E'.filter (fun a => a.2 = v) = ∅ := by
            ext a; simp only [E', Finset.mem_filter, Finset.mem_insert, Finset.not_mem_empty, iff_false]
            rintro ⟨rfl | rfl | haE, h2⟩
            · exact hu_ne_w (hvu.symm.trans h2.symm)
            · exact hvx h2.symm
            · exact (hE_no_u a haE).2 (h2.trans hvu)
          simp [dOut, dIn, hf1, hf2]
        · have hf1 : E'.filter (fun a => a.1 = v) = E.filter (fun a => a.1 = v) := by
            ext a; simp only [E', Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | rfl | haE, h1⟩
              · exact (hvx h1.symm).elim
              · exact (hvu h1.symm).elim
              · exact ⟨haE, h1⟩
            · rintro ⟨haE, h1⟩; exact ⟨Or.inr (Or.inr haE), h1⟩
          have hf2 : E'.filter (fun a => a.2 = v) = E.filter (fun a => a.2 = v) := by
            ext a; simp only [E', Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | rfl | haE, h2⟩
              · exact (hvw h2.symm).elim
              · exact (hvx h2.symm).elim
              · exact ⟨haE, h2⟩
            · rintro ⟨haE, h2⟩; exact ⟨Or.inr (Or.inr haE), h2⟩
          simp only [dOut, dIn, hf1, hf2]; exact hE_vdisj v hv

omit [Fintype V] in
private lemma build_one_full_exc
    (D' PrevArcs : Finset (V × V)) (V0 StyB UsedV : Finset V)
    (hDisj : Disjoint V0 StyB)
    (hOut : ∀ x ∈ V0, dOut PrevArcs x + UsedV.card + 2 * V0.card ≤ (StyB.filter (fun w => (x, w) ∈ D')).card)
    (hIn : ∀ x ∈ V0, dIn PrevArcs x + UsedV.card + 2 * V0.card ≤ (StyB.filter (fun u => (u, x) ∈ D')).card) :
    ∃ (E : Finset (V × V)) (Used' : Finset V),
      E ⊆ D' \ PrevArcs ∧
      UsedV ⊆ Used' ∧
      Used'.card ≤ UsedV.card + 2 * V0.card ∧
      FullException V0 E ∧
      (∀ a ∈ E, (a.1 ∉ V0 → a.1 ∈ StyB ∧ a.1 ∈ Used' ∧ a.1 ∉ UsedV) ∧
        (a.2 ∉ V0 → a.2 ∈ StyB ∧ a.2 ∈ Used' ∧ a.2 ∉ UsedV)) ∧
      (∀ v, v ∉ V0 → dOut E v + dIn E v ≤ 1) := by
  obtain ⟨E, Used', hE_sub, hU_sub, hU_card, hE_mem, hE_one, hE_vdisj⟩ :=
    build_one_full_exc_aux D' PrevArcs V0 StyB UsedV hDisj hOut hIn V0 (Finset.Subset.refl _)
  have hFE : FullException V0 E :=
    { incident := fun a ha => by rcases hE_mem a ha with ⟨h1, _⟩ | ⟨h2, _⟩; exact Or.inl h1; exact Or.inr h2
      cross := fun a ha ⟨h1, h2⟩ => by
        rcases hE_mem a ha with ⟨_, hS, _⟩ | ⟨_, hS, _⟩
        · exact Finset.disjoint_left.mp hDisj h2 hS
        · exact Finset.disjoint_left.mp hDisj h1 hS
      out_one := fun x hx => (hE_one x hx).1
      in_one := fun x hx => (hE_one x hx).2
      tails_inj := fun a ha b hb h1 => by
        have hcard1 : (E.filter (fun e => e.1 = a.1)).card ≤ 1 := by
          by_cases ha1 : a.1 ∈ V0
          · exact le_of_eq (hE_one a.1 ha1).1
          · have := hE_vdisj a.1 ha1; simp only [dOut] at this; omega
        have hmem_a : a ∈ E.filter (fun e => e.1 = a.1) := Finset.mem_filter.mpr ⟨ha, rfl⟩
        have hmem_b : b ∈ E.filter (fun e => e.1 = a.1) := Finset.mem_filter.mpr ⟨hb, h1.symm⟩
        exact Finset.card_le_one.mp hcard1 a hmem_a b hmem_b
      heads_inj := fun a ha b hb h2 => by
        have hcard1 : (E.filter (fun e => e.2 = a.2)).card ≤ 1 := by
          by_cases ha2 : a.2 ∈ V0
          · exact le_of_eq (hE_one a.2 ha2).2
          · have := hE_vdisj a.2 ha2; simp only [dIn] at this; omega
        have hmem_a : a ∈ E.filter (fun e => e.2 = a.2) := Finset.mem_filter.mpr ⟨ha, rfl⟩
        have hmem_b : b ∈ E.filter (fun e => e.2 = a.2) := Finset.mem_filter.mpr ⟨hb, h2.symm⟩
        exact Finset.card_le_one.mp hcard1 a hmem_a b hmem_b }
  refine ⟨E, Used', hE_sub, hU_sub, hU_card, hFE, ?_, hE_vdisj⟩
  intro a ha
  rcases hE_mem a ha with ⟨h1, h2S, h2U, h2nU⟩ | ⟨h2, h1S, h1U, h1nU⟩
  · exact ⟨fun h => (h h1).elim, fun _ => ⟨h2S, h2U, h2nU⟩⟩
  · exact ⟨fun _ => ⟨h1S, h1U, h1nU⟩, fun h => (h h2).elim⟩

omit [Fintype V] in
private lemma build_CB_block {L m : ℕ}
    (D' PrevArcs : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (sty : StylePartition (m := m) (K := 50) Vc)
    (K : ℕ) (styleOf : Fin K → Fin 50)
    (hOut : ∀ x ∈ V0, ∀ b : Fin 50,
      dOut PrevArcs x + 2 * K * V0.card ≤
        ((Finset.univ.biUnion fun i => sty.style i b).filter (fun w => (x, w) ∈ D')).card)
    (hIn : ∀ x ∈ V0, ∀ b : Fin 50,
      dIn PrevArcs x + 2 * K * V0.card ≤
        ((Finset.univ.biUnion fun i => sty.style i b).filter (fun u => (u, x) ∈ D')).card) :
    ∀ k, (hk : k ≤ K) → ∃ (B : Fin k → Finset (V × V)) (Used : Finset V),
      (∀ j, B j ⊆ D' \ PrevArcs) ∧
      (∀ j1 j2, j1 ≠ j2 → Disjoint (B j1) (B j2)) ∧
      (∀ j, FullException V0 (B j)) ∧
      (∀ j a, a ∈ B j →
        (a.1 ∉ V0 → (∃ c, a.1 ∈ sty.style c (styleOf ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) ∧ a.1 ∈ Used) ∧
        (a.2 ∉ V0 → (∃ c, a.2 ∈ sty.style c (styleOf ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) ∧ a.2 ∈ Used)) ∧
      Used.card ≤ 2 * k * V0.card ∧
      (∀ v, v ∉ V0 → dOut (Finset.univ.biUnion B) v + dIn (Finset.univ.biUnion B) v ≤ 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, ∅, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, by simp, fun _ _ => by simp [dOut, dIn]⟩
  | succ k ih =>
    intro hk_le
    obtain ⟨Bprev, Used, hsub, hdisj, hfull, hsty, hUcard, hvdisj⟩ := ih (by omega)
    let b : Fin 50 := styleOf ⟨k, hk_le⟩
    let StyB : Finset V := Finset.univ.biUnion fun i => sty.style i b
    have hDisjB : Disjoint V0 StyB := by
      rw [Finset.disjoint_biUnion_right]
      intro i _; exact (hV0_disj i).mono_right (sty.subset i b)
    have hOut' : ∀ x ∈ V0, dOut PrevArcs x + Used.card + 2 * V0.card ≤
        (StyB.filter (fun w => (x, w) ∈ D')).card := by
      intro x hx
      have h1 : dOut PrevArcs x + 2 * K * V0.card ≤ (StyB.filter (fun w => (x, w) ∈ D')).card := hOut x hx b
      have h2 : 2 * k * V0.card + 2 * V0.card ≤ 2 * K * V0.card := by nlinarith
      omega
    have hIn' : ∀ x ∈ V0, dIn PrevArcs x + Used.card + 2 * V0.card ≤
        (StyB.filter (fun u => (u, x) ∈ D')).card := by
      intro x hx
      have h1 : dIn PrevArcs x + 2 * K * V0.card ≤ (StyB.filter (fun u => (u, x) ∈ D')).card := hIn x hx b
      have h2 : 2 * k * V0.card + 2 * V0.card ≤ 2 * K * V0.card := by nlinarith
      omega
    obtain ⟨Enew, Used', hE_sub, hU_sub, hU'_card, hE_full, hE_mem, hE_vdisj⟩ :=
      build_one_full_exc D' PrevArcs V0 StyB Used hDisjB hOut' hIn'
    let B : Fin (k + 1) → Finset (V × V) := Fin.snoc Bprev Enew
    have hdisj_new : ∀ i : Fin k, Disjoint (Bprev i) Enew := by
      intro i
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      rcases (hE_full.incident a ha2) with h1 | h2
      · have ha2_n : a.2 ∉ V0 := fun h => hE_full.cross a ha2 ⟨h1, h⟩
        exact (hE_mem a ha2).2 ha2_n |>.2.2 ((hsty i a ha1).2 ha2_n).2
      · have ha1_n : a.1 ∉ V0 := fun h => hE_full.cross a ha2 ⟨h, h2⟩
        exact (hE_mem a ha2).1 ha1_n |>.2.2 ((hsty i a ha1).1 ha1_n).2
    refine ⟨B, Used', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [B] using hE_sub
      · simpa [B] using hsub i
    · intro j1 j2
      refine Fin.lastCases ?_ (fun i1 => ?_) j1 <;> refine Fin.lastCases ?_ (fun i2 => ?_) j2 <;> intro hne
      · exact (hne rfl).elim
      · simp only [B, Fin.snoc_last, Fin.snoc_castSucc]; exact (hdisj_new i2).symm
      · simp only [B, Fin.snoc_last, Fin.snoc_castSucc]; exact hdisj_new i1
      · simp only [B, Fin.snoc_castSucc]; exact hdisj i1 i2 (fun h => hne (congrArg Fin.castSucc h))
    · intro j; refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [B] using hE_full
      · simpa [B] using hfull i
    · intro j a ha
      refine Fin.lastCases (fun ha' => ?_) (fun i ha' => ?_) j ha
      · have haE : a ∈ Enew := by simpa [B] using ha'
        constructor
        · intro h1; rcases (hE_mem a haE).1 h1 with ⟨hS, hU, _⟩
          rcases Finset.mem_biUnion.mp hS with ⟨c, _, hc⟩
          exact ⟨⟨c, hc⟩, hU⟩
        · intro h2; rcases (hE_mem a haE).2 h2 with ⟨hS, hU, _⟩
          rcases Finset.mem_biUnion.mp hS with ⟨c, _, hc⟩
          exact ⟨⟨c, hc⟩, hU⟩
      · have haB : a ∈ Bprev i := by simpa [B] using ha'
        exact ⟨fun h1 => ⟨((hsty i a haB).1 h1).1, hU_sub ((hsty i a haB).1 h1).2⟩,
               fun h2 => ⟨((hsty i a haB).2 h2).1, hU_sub ((hsty i a haB).2 h2).2⟩⟩
    · nlinarith
    · intro v hv
      have hbi : Finset.univ.biUnion B = Finset.univ.biUnion Bprev ∪ Enew := by
        ext a; simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨j, hj⟩
          refine Fin.lastCases (fun h => Or.inr (by simpa using h))
            (fun i h => Or.inl ⟨i, by simpa using h⟩) j hj
        · rintro (⟨i, hi⟩ | hE)
          · exact ⟨i.castSucc, by simpa using hi⟩
          · exact ⟨Fin.last k, by simpa using hE⟩
      rw [hbi]
      by_cases hvU : v ∈ Used
      · have hE0 : dOut Enew v = 0 ∧ dIn Enew v = 0 := by
          constructor
          · rw [dOut, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro a ha h1; exact ((hE_mem a ha).1 (h1 ▸ hv)).2.2 (h1 ▸ hvU)
          · rw [dIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro a ha h2; exact ((hE_mem a ha).2 (h2 ▸ hv)).2.2 (h2 ▸ hvU)
        have hdo : dOut (Finset.univ.biUnion Bprev ∪ Enew) v ≤ dOut (Finset.univ.biUnion Bprev) v + dOut Enew v := by
          simp only [dOut, Finset.filter_union]; exact Finset.card_union_le _ _
        have hdi : dIn (Finset.univ.biUnion Bprev ∪ Enew) v ≤ dIn (Finset.univ.biUnion Bprev) v + dIn Enew v := by
          simp only [dIn, Finset.filter_union]; exact Finset.card_union_le _ _
        have := hvdisj v hv; omega
      · have hP0 : dOut (Finset.univ.biUnion Bprev) v = 0 ∧ dIn (Finset.univ.biUnion Bprev) v = 0 := by
          constructor
          · rw [dOut, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro a ha h1; rcases Finset.mem_biUnion.mp ha with ⟨i, _, hi⟩
            exact hvU (h1 ▸ ((hsty i a hi).1 (h1 ▸ hv)).2)
          · rw [dIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro a ha h2; rcases Finset.mem_biUnion.mp ha with ⟨i, _, hi⟩
            exact hvU (h2 ▸ ((hsty i a hi).2 (h2 ▸ hv)).2)
        have hdo : dOut (Finset.univ.biUnion Bprev ∪ Enew) v ≤ dOut (Finset.univ.biUnion Bprev) v + dOut Enew v := by
          simp only [dOut, Finset.filter_union]; exact Finset.card_union_le _ _
        have hdi : dIn (Finset.univ.biUnion Bprev ∪ Enew) v ≤ dIn (Finset.univ.biUnion Bprev) v + dIn Enew v := by
          simp only [dIn, Finset.filter_union]; exact Finset.card_union_le _ _
        have := hE_vdisj v hv; omega

omit [Fintype V] in
/-- Builds `r_max` pairwise arc-disjoint exceptional blocks `CB` inside `D'`. -/
theorem build_CB {L m : ℕ} {ν : ℝ}
    (D' : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (sty : StylePartition (m := m) (K := 50) Vc) (r_max : ℕ)
    (hOut : ∀ x ∈ V0, ∀ b : Fin 50,
      r_max * (closeV3SPE ν - 1) + 2 * (closeV3SPE ν - 1) * V0.card ≤
        ((Finset.univ.biUnion fun i => sty.style i b).filter (fun w => (x, w) ∈ D')).card)
    (hIn : ∀ x ∈ V0, ∀ b : Fin 50,
      r_max * (closeV3SPE ν - 1) + 2 * (closeV3SPE ν - 1) * V0.card ≤
        ((Finset.univ.biUnion fun i => sty.style i b).filter (fun u => (u, x) ∈ D')).card) :
    ∀ t ≤ r_max, ∃ CB : Fin t → Fin (closeV3SPE ν - 1) → Finset (V × V),
      (∀ s idx, CB s idx ⊆ D') ∧
      (∀ s1 s2 idx1 idx2, (s1, idx1) ≠ (s2, idx2) → Disjoint (CB s1 idx1) (CB s2 idx2)) ∧
      (∀ s idx, FullException V0 (CB s idx)) ∧
      (∀ s idx a, a ∈ CB s idx →
        (a.1 ∉ V0 → ∃ c : Fin L, a.1 ∈ sty.style c (cbStyleDef ν idx)) ∧
        (a.2 ∉ V0 → ∃ c : Fin L, a.2 ∈ sty.style c (cbStyleDef ν idx))) ∧
      (∀ s v, v ∉ V0 → dOut (Finset.univ.biUnion (CB s)) v + dIn (Finset.univ.biUnion (CB s)) v ≤ 1) ∧
      (∀ x ∈ V0, dOut (Finset.univ.biUnion fun s => Finset.univ.biUnion (CB s)) x = t * (closeV3SPE ν - 1) ∧
        dIn (Finset.univ.biUnion fun s => Finset.univ.biUnion (CB s)) x = t * (closeV3SPE ν - 1)) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0,
      fun s => s.elim0, fun _ _ => by simp [dOut, dIn]⟩
  | succ t ih =>
    intro ht_le
    obtain ⟨CBprev, hsub, hdisj, hfull, hsty, hvdisj, hdegV0⟩ := ih (by omega)
    let PrevArcs : Finset (V × V) := Finset.univ.biUnion fun s => Finset.univ.biUnion (CBprev s)
    have hOut' : ∀ x ∈ V0, ∀ b : Fin 50,
        dOut PrevArcs x + 2 * (closeV3SPE ν - 1) * V0.card ≤
          ((Finset.univ.biUnion fun i => sty.style i b).filter (fun w => (x, w) ∈ D')).card := by
      intro x hx b
      have h1 : dOut PrevArcs x = t * (closeV3SPE ν - 1) := (hdegV0 x hx).1
      have h2 := hOut x hx b
      have h3 : t * (closeV3SPE ν - 1) ≤ r_max * (closeV3SPE ν - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hIn' : ∀ x ∈ V0, ∀ b : Fin 50,
        dIn PrevArcs x + 2 * (closeV3SPE ν - 1) * V0.card ≤
          ((Finset.univ.biUnion fun i => sty.style i b).filter (fun u => (u, x) ∈ D')).card := by
      intro x hx b
      have h1 : dIn PrevArcs x = t * (closeV3SPE ν - 1) := (hdegV0 x hx).2
      have h2 := hIn x hx b
      have h3 : t * (closeV3SPE ν - 1) ≤ r_max * (closeV3SPE ν - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨Bnew, _, hBsub, hBdisj, hBfull, hBsty, _, hBvdisj⟩ :=
      build_CB_block D' PrevArcs V0 Vc hV0_disj sty (closeV3SPE ν - 1) (cbStyleDef ν) hOut' hIn'
        (closeV3SPE ν - 1) le_rfl
    let CB : Fin (t + 1) → Fin (closeV3SPE ν - 1) → Finset (V × V) := Fin.snoc CBprev Bnew
    have hBdisj_prev : ∀ s idx1 idx2, Disjoint (CBprev s idx1) (Bnew idx2) := by
      intro s idx1 idx2
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact (Finset.mem_sdiff.mp (hBsub idx2 ha2)).2
        (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨idx1, Finset.mem_univ _, ha1⟩⟩)
    refine ⟨CB, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s idx; refine Fin.lastCases ?_ (fun s' => ?_) s
      · simp only [CB, Fin.snoc_last]; exact (hBsub idx).trans Finset.sdiff_subset
      · simp only [CB, Fin.snoc_castSucc]; exact hsub s' idx
    · intro s1 s2 idx1 idx2
      refine Fin.lastCases ?_ (fun i1 => ?_) s1 <;> refine Fin.lastCases ?_ (fun i2 => ?_) s2 <;> intro hne
      · simp only [CB, Fin.snoc_last]
        exact hBdisj idx1 idx2 (fun h => hne (by rw [h]))
      · simp only [CB, Fin.snoc_last, Fin.snoc_castSucc]; exact (hBdisj_prev i2 idx2 idx1).symm
      · simp only [CB, Fin.snoc_last, Fin.snoc_castSucc]; exact hBdisj_prev i1 idx1 idx2
      · simp only [CB, Fin.snoc_castSucc]
        exact hdisj i1 i2 idx1 idx2 (fun h => hne (by
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl))
    · intro s idx; refine Fin.lastCases ?_ (fun s' => ?_) s
      · simpa [CB] using hBfull idx
      · simpa [CB] using hfull s' idx
    · intro s idx a ha
      refine Fin.lastCases (fun ha' => ?_) (fun s' ha' => ?_) s ha
      · have haB : a ∈ Bnew idx := by simpa [CB] using ha'
        exact ⟨fun h1 => ((hBsty idx a haB).1 h1).1, fun h2 => ((hBsty idx a haB).2 h2).1⟩
      · have haP : a ∈ CBprev s' idx := by simpa [CB] using ha'
        exact hsty s' idx a haP
    · intro s v hv
      refine Fin.lastCases ?_ (fun s' => ?_) s
      · simpa [CB] using hBvdisj v hv
      · simpa [CB] using hvdisj s' v hv
    · intro x hx
      have hbi : (Finset.univ.biUnion fun s => Finset.univ.biUnion (CB s)) =
          PrevArcs ∪ Finset.univ.biUnion Bnew := by
        ext a; simp only [CB, PrevArcs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨s, idx, h⟩
          refine Fin.lastCases (fun h' => Or.inr ⟨idx, by simpa using h'⟩)
            (fun s' h' => Or.inl ⟨s', idx, by simpa using h'⟩) s h
        · rintro (⟨s', idx, h'⟩ | ⟨idx, h'⟩)
          · exact ⟨s'.castSucc, idx, by simpa using h'⟩
          · exact ⟨Fin.last t, idx, by simpa using h'⟩
      have hdisjU : Disjoint PrevArcs (Finset.univ.biUnion Bnew) := by
        rw [Finset.disjoint_biUnion_right]
        intro idx _; rw [Finset.disjoint_biUnion_left]
        intro s _; rw [Finset.disjoint_biUnion_left]
        intro idx1 _; exact hBdisj_prev s idx1 idx
      have hB_out : dOut (Finset.univ.biUnion Bnew) x = closeV3SPE ν - 1 := by
        simp only [dOut, Finset.filter_biUnion]
        rw [Finset.card_biUnion]
        · rw [Finset.sum_congr rfl fun idx _ => (hBfull idx).out_one x hx]; simp
        · intro i _ j _ hij; exact (hBdisj i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hB_in : dIn (Finset.univ.biUnion Bnew) x = closeV3SPE ν - 1 := by
        simp only [dIn, Finset.filter_biUnion]
        rw [Finset.card_biUnion]
        · rw [Finset.sum_congr rfl fun idx _ => (hBfull idx).in_one x hx]; simp
        · intro i _ j _ hij; exact (hBdisj i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [hbi]
      constructor
      · simp only [dOut, Finset.filter_union]
        rw [Finset.card_union_of_disjoint (hdisjU.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        change dOut PrevArcs x + dOut (Finset.univ.biUnion Bnew) x = _
        rw [(hdegV0 x hx).1, hB_out]; ring
      · simp only [dIn, Finset.filter_union]
        rw [Finset.card_union_of_disjoint (hdisjU.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        change dIn PrevArcs x + dIn (Finset.univ.biUnion Bnew) x = _
        rw [(hdegV0 x hx).2, hB_in]; ring

end ExceptionalBlocks

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild
