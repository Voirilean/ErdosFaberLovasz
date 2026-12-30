import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.LowerSuperreg
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.ReducedWalk
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.V0SkeletonBuild
import ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.Main

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Closing acyclic balanced prefixes into directed Hamilton cycles

This module provides:
1. `NoClosedCycle`: characterization of acyclic `≤ 1`-regular prefixes and preservation
   under vertex-disjoint union and isolated-endpoint arc insertion.
2. `absorb_bad_vertices`: greedy absorption of the `< 2 ε m` degree-outlier vertices in
   each cyclic pair `(Vc i, Vc (cycSucc hL i))` into an acyclic balanced prefix `P1 ⊇ P0`.
3. `isSuperregular_sdiff_subset`: two-sided `IsSuperregular` preservation under deleting
   a bounded-degree subdigraph `D \ D_avail` and restricting to good subsets `(A', B')`.
4. `complete_1factor_layer`: builds a layer `Lk ⊆ D_avail` covering `V0` and all clusters
   outside `Ik` (leaving `Ik` completely free for a 1-regular pure cyclic blow-up `F_Ik`).
5. `close_prefix_to_hamilton_cycle`: closes any acyclic balanced prefix `E_pre ⊆ D_avail`
   into a directed Hamilton cycle `C ⊆ D_avail` with `E_pre ⊆ C` via `superreg_merge`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.HamiltonClose

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39MergeT46Aux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.ReducedWalk
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.V0SkeletonBuild

section Core

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma pairArcCard_eq_sum_out (D : Finset (V × V)) (A B : Finset V) :
    pairArcCard D A B = ∑ a ∈ A, pairArcCard D {a} B := by
  classical
  unfold pairArcCard
  rw [← Finset.card_biUnion]
  · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨he, h1, h2⟩; exact ⟨e.1, h1, he, rfl, h2⟩
    · rintro ⟨a, ha, he, rfl, h2⟩; exact ⟨he, ha, h2⟩
  · intro x _ y _ hxy; rw [Finset.disjoint_left]; intro e hx hy
    exact hxy ((Finset.mem_singleton.mp (Finset.mem_filter.mp hx).2.1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_filter.mp hy).2.1))

private lemma pairArcCard_eq_sum_in (D : Finset (V × V)) (A B : Finset V) :
    pairArcCard D A B = ∑ b ∈ B, pairArcCard D A {b} := by
  classical
  unfold pairArcCard
  rw [← Finset.card_biUnion]
  · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨he, h1, h2⟩; exact ⟨e.2, h2, he, h1, rfl⟩
    · rintro ⟨b, hb, he, h1, rfl⟩; exact ⟨he, h1, hb⟩
  · intro x _ y _ hxy; rw [Finset.disjoint_left]; intro e hx hy
    exact hxy ((Finset.mem_singleton.mp (Finset.mem_filter.mp hx).2.2).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_filter.mp hy).2.2))

/-- A subdigraph `P` has no closed directed cycle: no nonempty vertex set `U` has every
vertex sending an arc of `P` back into `U`. -/
def NoClosedCycle (P : Finset (V × V)) : Prop :=
  ∀ U : Finset V, U.Nonempty → (∀ u ∈ U, ∃ v ∈ U, (u, v) ∈ P) → False

lemma noClosedCycle_empty : NoClosedCycle (∅ : Finset (V × V)) := by
  intro U ⟨u, hu⟩ h
  rcases h u hu with ⟨_, _, hmem⟩
  exact Finset.not_mem_empty _ hmem

lemma noClosedCycle_insert_of_dOut_zero {P : Finset (V × V)} {a b : V}
    (hP : NoClosedCycle P) (hab : a ≠ b) (hb : dOut P b = 0) :
    NoClosedCycle (insert (a, b) P) := by
  intro U hU hstep
  have hb_not : b ∉ U := by
    intro hbU
    rcases hstep b hbU with ⟨v, _, hmem⟩
    rcases Finset.mem_insert.mp hmem with hEq | hmemP
    · exact hab ((Prod.mk.injEq ..).mp hEq).1.symm
    · have hpos : 0 < dOut P b := Finset.card_pos.mpr ⟨(b, v), Finset.mem_filter.mpr ⟨hmemP, rfl⟩⟩
      omega
  refine hP U hU fun u hu => ?_
  rcases hstep u hu with ⟨v, hv, hmem⟩
  rcases Finset.mem_insert.mp hmem with hEq | hmemP
  · exfalso; exact hb_not (((Prod.mk.injEq ..).mp hEq).2 ▸ hv)
  · exact ⟨v, hv, hmemP⟩

lemma noClosedCycle_insert_of_dIn_zero {P : Finset (V × V)} {a b : V}
    (hP : NoClosedCycle P) (hdIn_le : ∀ w : V, dIn P w ≤ 1)
    (hab : a ≠ b) (ha : dIn P a = 0) (hb : dIn P b = 0) :
    NoClosedCycle (insert (a, b) P) := by
  classical
  intro U hU hstep
  set P' := insert (a, b) P
  have hdIn'_le : ∀ w : V, dIn P' w ≤ 1 := by
    intro w
    by_cases hwb : w = b
    · rw [hwb]
      have hsub : P'.filter (fun e => e.2 = b) ⊆ {(a, b)} := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heP', he2⟩
        rcases Finset.mem_insert.mp heP' with hEq | heP
        · exact Finset.mem_singleton.mpr hEq
        · exfalso
          have : 0 < dIn P b := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heP, he2⟩⟩
          omega
      exact (Finset.card_le_card hsub).trans (by simp)
    · have heq : P'.filter (fun e => e.2 = w) = P.filter (fun e => e.2 = w) := by
        ext e; simp only [Finset.mem_filter, P', Finset.mem_insert]
        constructor
        · rintro ⟨rfl | h, rfl⟩
          · exact absurd rfl hwb
          · exact ⟨h, rfl⟩
        · rintro ⟨h, rfl⟩; exact ⟨Or.inr h, rfl⟩
      unfold dIn; rw [heq]; exact hdIn_le w
  have ha_in0 : dIn P' a = 0 := by
    rw [dIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he
    rcases Finset.mem_insert.mp he with rfl | heP
    · exact hab.symm
    · intro h2
      have : 0 < dIn P a := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heP, h2⟩⟩
      omega
  let f : {x // x ∈ U} → {x // x ∈ U} := fun x =>
    ⟨Classical.choose (hstep x.1 x.2), (Classical.choose_spec (hstep x.1 x.2)).1⟩
  have hf_mem : ∀ x : {x // x ∈ U}, (x.1, (f x).1) ∈ P' :=
    fun x => (Classical.choose_spec (hstep x.1 x.2)).2
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h1 : (x.1, (f x).1) ∈ P'.filter (fun e => e.2 = (f x).1) :=
      Finset.mem_filter.mpr ⟨hf_mem x, rfl⟩
    have h2 : (y.1, (f x).1) ∈ P'.filter (fun e => e.2 = (f x).1) :=
      Finset.mem_filter.mpr ⟨congrArg Subtype.val hxy ▸ hf_mem y, rfl⟩
    have heq := Finset.card_le_one.mp (hdIn'_le (f x).1) _ h1 _ h2
    exact Subtype.ext ((Prod.mk.injEq ..).mp heq).1
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  have ha_not : a ∉ U := by
    intro haU
    rcases hf_surj ⟨a, haU⟩ with ⟨x, hx⟩
    have hfa : (f x).1 = a := congrArg Subtype.val hx
    have hmem : (x.1, a) ∈ P' := by rw [← hfa]; exact hf_mem x
    have hpos : 0 < dIn P' a := Finset.card_pos.mpr ⟨(x.1, a), Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
    omega
  refine hP U hU fun u hu => ?_
  rcases hstep u hu with ⟨v, hv, hmem⟩
  rcases Finset.mem_insert.mp hmem with hEq | hmemP
  · exfalso; exact ha_not (((Prod.mk.injEq ..).mp hEq).1 ▸ hu)
  · exact ⟨v, hv, hmemP⟩

lemma noClosedCycle_of_v0_skeleton {V0 : Finset V} {S : Finset (V × V)}
    (hS_on : ∀ v ∈ V0, dOut S v = 1 ∧ dIn S v = 1)
    (hS_off : ∀ v ∉ V0, dOut S v ≤ 1 ∧ dIn S v ≤ 1)
    (hS_no_ht : ∀ v ∉ V0, ¬(dOut S v = 1 ∧ dIn S v = 1))
    (hS_no_v0v0 : ∀ e ∈ S, ¬(e.1 ∈ V0 ∧ e.2 ∈ V0)) :
    NoClosedCycle S := by
  classical
  intro U hU hstep
  have hdIn_le : ∀ w : V, dIn S w ≤ 1 := by
    intro w; by_cases hw : w ∈ V0
    · exact le_of_eq (hS_on w hw).2
    · exact (hS_off w hw).2
  let f : {x // x ∈ U} → {x // x ∈ U} := fun x =>
    ⟨Classical.choose (hstep x.1 x.2), (Classical.choose_spec (hstep x.1 x.2)).1⟩
  have hf_mem : ∀ x : {x // x ∈ U}, (x.1, (f x).1) ∈ S :=
    fun x => (Classical.choose_spec (hstep x.1 x.2)).2
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h1 : (x.1, (f x).1) ∈ S.filter (fun e => e.2 = (f x).1) :=
      Finset.mem_filter.mpr ⟨hf_mem x, rfl⟩
    have h2 : (y.1, (f x).1) ∈ S.filter (fun e => e.2 = (f x).1) :=
      Finset.mem_filter.mpr ⟨congrArg Subtype.val hxy ▸ hf_mem y, rfl⟩
    exact Subtype.ext ((Prod.mk.injEq ..).mp (Finset.card_le_one.mp (hdIn_le (f x).1) _ h1 _ h2)).1
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  have hU_sub : ∀ x ∈ U, x ∈ V0 := by
    intro x hx
    by_contra hxV0
    have hdOut_ge : 1 ≤ dOut S x :=
      Finset.card_pos.mpr ⟨(x, (f ⟨x, hx⟩).1), Finset.mem_filter.mpr ⟨hf_mem ⟨x, hx⟩, rfl⟩⟩
    rcases hf_surj ⟨x, hx⟩ with ⟨y, hy⟩
    have hfy : (f y).1 = x := congrArg Subtype.val hy
    have hdIn_ge : 1 ≤ dIn S x :=
      Finset.card_pos.mpr ⟨(y.1, x), Finset.mem_filter.mpr ⟨by rw [← hfy]; exact hf_mem y, rfl⟩⟩
    have hle := hS_off x hxV0
    exact hS_no_ht x hxV0 ⟨by omega, by omega⟩
  rcases hU with ⟨u, hu⟩
  rcases hstep u hu with ⟨v, hv, huv⟩
  exact hS_no_v0v0 (u, v) huv ⟨hU_sub u hu, hU_sub v hv⟩

lemma noClosedCycle_union_vertexDisjoint {P1 P2 : Finset (V × V)}
    (h1 : NoClosedCycle P1) (h2 : NoClosedCycle P2)
    (hdisj : ∀ e1 ∈ P1, ∀ e2 ∈ P2, e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) :
    NoClosedCycle (P1 ∪ P2) := by
  classical
  intro U ⟨u0, hu0⟩ hstep
  rcases hstep u0 hu0 with ⟨v0, _, hmem0⟩
  rcases Finset.mem_union.mp hmem0 with hP1 | hP2
  · let U1 := U.filter (fun u => ∃ v, (u, v) ∈ P1)
    have hU1_ne : U1.Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨hu0, v0, hP1⟩⟩
    refine h1 U1 hU1_ne fun u hu => ?_
    rcases Finset.mem_filter.mp hu with ⟨huU, w1, huw1⟩
    rcases hstep u huU with ⟨v, hvU, huv⟩
    have huv1 : (u, v) ∈ P1 := by
      rcases Finset.mem_union.mp huv with h | h
      · exact h
      · exact absurd rfl (hdisj (u, w1) huw1 (u, v) h).1
    rcases hstep v hvU with ⟨w, _, hvw⟩
    have hvw1 : (v, w) ∈ P1 := by
      rcases Finset.mem_union.mp hvw with h | h
      · exact h
      · exact absurd rfl (hdisj (u, v) huv1 (v, w) h).2.2.1
    exact ⟨v, Finset.mem_filter.mpr ⟨hvU, w, hvw1⟩, huv1⟩
  · let U2 := U.filter (fun u => ∃ v, (u, v) ∈ P2)
    have hU2_ne : U2.Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨hu0, v0, hP2⟩⟩
    refine h2 U2 hU2_ne fun u hu => ?_
    rcases Finset.mem_filter.mp hu with ⟨huU, w2, huw2⟩
    rcases hstep u huU with ⟨v, hvU, huv⟩
    have huv2 : (u, v) ∈ P2 := by
      rcases Finset.mem_union.mp huv with h | h
      · exact absurd rfl (hdisj (u, v) h (u, w2) huw2).1
      · exact h
    rcases hstep v hvU with ⟨w, _, hvw⟩
    have hvw2 : (v, w) ∈ P2 := by
      rcases Finset.mem_union.mp hvw with h | h
      · exact absurd rfl (hdisj (v, w) h (u, v) huv2).2.1
      · exact h
    exact ⟨v, Finset.mem_filter.mpr ⟨hvU, w, hvw2⟩, huv2⟩

/-! ### Degree-outlier counts from `ε`-regularity -/

lemma card_bad_out_twoSided_lt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {D : Finset (V × V)} {A B : Finset V} (hA_pos : 0 < A.card) (hB_pos : 0 < B.card)
    (hreg : IsEpsRegular ε D A B) :
    ((A.filter (fun a => ε * (B.card : ℝ) <
      |(pairArcCard D {a} B : ℝ) - pairDensity D A B * (B.card : ℝ)|)).card : ℝ) <
      2 * ε * (A.card : ℝ) := by
  classical
  set dAB := pairDensity D A B
  set S_lo := A.filter (fun a => (pairArcCard D {a} B : ℝ) < (dAB - ε) * (B.card : ℝ))
  set S_hi := A.filter (fun a => (dAB + ε) * (B.card : ℝ) < (pairArcCard D {a} B : ℝ))
  have hsub : A.filter (fun a => ε * (B.card : ℝ) <
      |(pairArcCard D {a} B : ℝ) - dAB * (B.card : ℝ)|) ⊆ S_lo ∪ S_hi := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haA, hgt⟩
    rw [lt_abs] at hgt
    rcases hgt with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haA, by linarith⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haA, by linarith⟩)
  have hA_posR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA_pos
  have hB_posR : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB_pos
  have hlo : (S_lo.card : ℝ) < ε * (A.card : ℝ) := by
    by_contra hge; push_neg at hge
    have hS_pos : (0 : ℝ) < (S_lo.card : ℝ) := by nlinarith only [hge, hε, hA_posR]
    have hsum_lt : (pairArcCard D S_lo B : ℝ) < (S_lo.card : ℝ) * ((dAB - ε) * (B.card : ℝ)) := by
      rw [pairArcCard_eq_sum_out, Nat.cast_sum]
      calc ∑ a ∈ S_lo, (pairArcCard D {a} B : ℝ)
          < ∑ _a ∈ S_lo, (dAB - ε) * (B.card : ℝ) :=
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by exact_mod_cast hS_pos))
              (fun a ha => (Finset.mem_filter.mp ha).2)
        _ = (S_lo.card : ℝ) * ((dAB - ε) * (B.card : ℝ)) := by simp
    have hdens_lt : pairDensity D S_lo B < dAB - ε := by
      unfold pairDensity
      rw [div_lt_iff₀ (mul_pos hS_pos hB_posR)]
      linarith
    have hreg_lo := hreg S_lo B (Finset.filter_subset _ _) Finset.Subset.rfl hge (by nlinarith only [hε1, hB_posR])
    have := (abs_le.mp hreg_lo).2
    linarith
  have hhi : (S_hi.card : ℝ) < ε * (A.card : ℝ) := by
    by_contra hge; push_neg at hge
    have hS_pos : (0 : ℝ) < (S_hi.card : ℝ) := by nlinarith only [hge, hε, hA_posR]
    have hsum_gt : (S_hi.card : ℝ) * ((dAB + ε) * (B.card : ℝ)) < (pairArcCard D S_hi B : ℝ) := by
      rw [pairArcCard_eq_sum_out, Nat.cast_sum]
      calc (S_hi.card : ℝ) * ((dAB + ε) * (B.card : ℝ))
          = ∑ _a ∈ S_hi, (dAB + ε) * (B.card : ℝ) := by simp
        _ < ∑ a ∈ S_hi, (pairArcCard D {a} B : ℝ) :=
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by exact_mod_cast hS_pos))
              (fun a ha => (Finset.mem_filter.mp ha).2)
    have hdens_gt : dAB + ε < pairDensity D S_hi B := by
      unfold pairDensity
      rw [lt_div_iff₀ (mul_pos hS_pos hB_posR)]
      linarith
    have hreg_hi := hreg S_hi B (Finset.filter_subset _ _) Finset.Subset.rfl hge (by nlinarith only [hε1, hB_posR])
    have := (abs_le.mp hreg_hi).1
    linarith
  have hle : ((A.filter (fun a => ε * (B.card : ℝ) <
      |(pairArcCard D {a} B : ℝ) - dAB * (B.card : ℝ)|)).card : ℝ) ≤
      (S_lo.card : ℝ) + (S_hi.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S_lo S_hi)
  linarith

lemma card_bad_in_twoSided_lt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {D : Finset (V × V)} {A B : Finset V} (hA_pos : 0 < A.card) (hB_pos : 0 < B.card)
    (hreg : IsEpsRegular ε D A B) :
    ((B.filter (fun b => ε * (A.card : ℝ) <
      |(pairArcCard D A {b} : ℝ) - pairDensity D A B * (A.card : ℝ)|)).card : ℝ) <
      2 * ε * (B.card : ℝ) := by
  classical
  set dAB := pairDensity D A B
  set S_lo := B.filter (fun b => (pairArcCard D A {b} : ℝ) < (dAB - ε) * (A.card : ℝ))
  set S_hi := B.filter (fun b => (dAB + ε) * (A.card : ℝ) < (pairArcCard D A {b} : ℝ))
  have hsub : B.filter (fun b => ε * (A.card : ℝ) <
      |(pairArcCard D A {b} : ℝ) - dAB * (A.card : ℝ)|) ⊆ S_lo ∪ S_hi := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbB, hgt⟩
    rw [lt_abs] at hgt
    rcases hgt with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbB, by linarith⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbB, by linarith⟩)
  have hA_posR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA_pos
  have hB_posR : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB_pos
  have hlo : (S_lo.card : ℝ) < ε * (B.card : ℝ) := by
    by_contra hge; push_neg at hge
    have hS_pos : (0 : ℝ) < (S_lo.card : ℝ) := by nlinarith only [hge, hε, hB_posR]
    have hsum_lt : (pairArcCard D A S_lo : ℝ) < (S_lo.card : ℝ) * ((dAB - ε) * (A.card : ℝ)) := by
      rw [pairArcCard_eq_sum_in, Nat.cast_sum]
      calc ∑ b ∈ S_lo, (pairArcCard D A {b} : ℝ)
          < ∑ _b ∈ S_lo, (dAB - ε) * (A.card : ℝ) :=
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by exact_mod_cast hS_pos))
              (fun b hb => (Finset.mem_filter.mp hb).2)
        _ = (S_lo.card : ℝ) * ((dAB - ε) * (A.card : ℝ)) := by simp
    have hdens_lt : pairDensity D A S_lo < dAB - ε := by
      unfold pairDensity
      rw [div_lt_iff₀ (mul_pos hA_posR hS_pos)]
      linarith
    have hreg_lo := hreg A S_lo Finset.Subset.rfl (Finset.filter_subset _ _) (by nlinarith only [hε1, hA_posR]) hge
    have := (abs_le.mp hreg_lo).2
    linarith
  have hhi : (S_hi.card : ℝ) < ε * (B.card : ℝ) := by
    by_contra hge; push_neg at hge
    have hS_pos : (0 : ℝ) < (S_hi.card : ℝ) := by nlinarith only [hge, hε, hB_posR]
    have hsum_gt : (S_hi.card : ℝ) * ((dAB + ε) * (A.card : ℝ)) < (pairArcCard D A S_hi : ℝ) := by
      rw [pairArcCard_eq_sum_in, Nat.cast_sum]
      calc (S_hi.card : ℝ) * ((dAB + ε) * (A.card : ℝ))
          = ∑ _b ∈ S_hi, (dAB + ε) * (A.card : ℝ) := by simp
        _ < ∑ b ∈ S_hi, (pairArcCard D A {b} : ℝ) :=
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by exact_mod_cast hS_pos))
              (fun b hb => (Finset.mem_filter.mp hb).2)
    have hdens_gt : dAB + ε < pairDensity D A S_hi := by
      unfold pairDensity
      rw [lt_div_iff₀ (mul_pos hA_posR hS_pos)]
      linarith
    have hreg_hi := hreg A S_hi Finset.Subset.rfl (Finset.filter_subset _ _) (by nlinarith only [hε1, hA_posR]) hge
    have := (abs_le.mp hreg_hi).1
    linarith
  have hle : ((B.filter (fun b => ε * (A.card : ℝ) <
      |(pairArcCard D A {b} : ℝ) - dAB * (A.card : ℝ)|)).card : ℝ) ≤
      (S_lo.card : ℝ) + (S_hi.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S_lo S_hi)
  linarith

/-! ### Two-sided `IsSuperregular` preservation under deletion and subsetting -/

lemma isSuperregular_sdiff_subset {m m' : ℕ} {ε ε_out η β d_i : ℝ}
    (hε0 : 0 < ε) (hε_out0 : 0 < ε_out) (hε_out1 : ε_out < 1)
    (hε_le : ε ≤ ε_out / 16) (hβ_le : β ≤ ε_out / 16) (hη_le : η ≤ ε_out * ε_out / 16)
    (hd_i0 : 0 ≤ d_i) (hd_i1 : d_i ≤ 1)
    (hm : 1 ≤ m) (hm'_le : m' ≤ m) (hm'_diff : ((m - m' : ℕ) : ℝ) ≤ β * (m : ℝ))
    {D D_avail G_sub : Finset (V × V)} (hsub : D_avail ⊆ D)
    (hdiff : ∀ v : V, (dOut (D \ D_avail) v : ℝ) ≤ η * (m : ℝ) ∧
      (dIn (D \ D_avail) v : ℝ) ≤ η * (m : ℝ))
    {A B A' B' : Finset V} (hA : A.card = m) (hB : B.card = m)
    (hA' : A'.card = m') (hB' : B'.card = m') (hA'sub : A' ⊆ A) (hB'sub : B' ⊆ B)
    (hG_eq : ∀ u ∈ A', ∀ v ∈ B', (u, v) ∈ G_sub ↔ (u, v) ∈ D_avail)
    (hreg : IsEpsRegular ε D A B) (hd_eq : pairDensity D A B = d_i)
    (hgoodA : ∀ a ∈ A', |(pairArcCard D {a} B : ℝ) - d_i * (m : ℝ)| ≤ ε * (m : ℝ))
    (hgoodB : ∀ b ∈ B', |(pairArcCard D A {b} : ℝ) - d_i * (m : ℝ)| ≤ ε * (m : ℝ)) :
    IsSuperregular ε_out d_i G_sub A' B' := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hβ_half : β ≤ 1 / 2 := by linarith
  have hm'_ge_half : (1 / 2 : ℝ) * (m : ℝ) ≤ (m' : ℝ) := by
    have hsubR : ((m - m' : ℕ) : ℝ) = (m : ℝ) - (m' : ℝ) := Nat.cast_sub hm'_le
    nlinarith only [hm'_diff, hsubR, hβ_half, hm_pos]
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by linarith
  have hη_le_εout : η ≤ ε_out / 16 := by nlinarith only [hη_le, hε_out0, hε_out1]
  have hG_pair : ∀ X Y : Finset V, X ⊆ A' → Y ⊆ B' → pairArcCard G_sub X Y = pairArcCard D_avail X Y := by
    intro X Y hX hY
    unfold pairArcCard; congr 1; ext ⟨u, v⟩
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, hu, hv⟩; exact ⟨(hG_eq u (hX hu) v (hY hv)).mp h1, hu, hv⟩
    · rintro ⟨h1, hu, hv⟩; exact ⟨(hG_eq u (hX hu) v (hY hv)).mpr h1, hu, hv⟩
  have hG_dens : ∀ X Y : Finset V, X ⊆ A' → Y ⊆ B' → pairDensity G_sub X Y = pairDensity D_avail X Y := by
    intro X Y hX hY; unfold pairDensity; rw [hG_pair X Y hX hY]
  have hdens_close : ∀ X Y : Finset V, X ⊆ A' → Y ⊆ B' →
      ε_out * (m' : ℝ) ≤ (X.card : ℝ) → ε_out * (m' : ℝ) ≤ (Y.card : ℝ) →
      |pairDensity D_avail X Y - d_i| ≤ (3 / 8 : ℝ) * ε_out := by
    intro X Y hX hY hXsz hYsz
    have hX_pos : (0 : ℝ) < (X.card : ℝ) := by nlinarith only [hXsz, hε_out0, hm'_pos]
    have hY_pos : (0 : ℝ) < (Y.card : ℝ) := by nlinarith only [hYsz, hε_out0, hm'_pos]
    have hY_ge : (ε_out / 2) * (m : ℝ) ≤ (Y.card : ℝ) := by nlinarith only [hYsz, hm'_ge_half, hε_out0]
    have hX_ge_ε : ε * (A.card : ℝ) ≤ (X.card : ℝ) := by
      rw [hA]; nlinarith only [hXsz, hm'_ge_half, hε_le, hε_out0, hm_pos]
    have hY_ge_ε : ε * (B.card : ℝ) ≤ (Y.card : ℝ) := by
      rw [hB]; nlinarith only [hY_ge, hε_le, hm_pos]
    have h1 := hreg X Y (hX.trans hA'sub) (hY.trans hB'sub) hX_ge_ε hY_ge_ε
    rw [hd_eq] at h1
    have hmono : pairArcCard D_avail X Y ≤ pairArcCard D X Y :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    have hsdiff : pairArcCard D X Y ≤ pairArcCard D_avail X Y + pairArcCard (D \ D_avail) X Y := by
      have hsubU : D.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) ⊆
          D_avail.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) ∪ (D \ D_avail).filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heD, hXY⟩
        by_cases hAv : e ∈ D_avail
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAv, hXY⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heD, hAv⟩, hXY⟩)
      exact (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
    have hR_le : (pairArcCard (D \ D_avail) X Y : ℝ) ≤ (X.card : ℝ) * (η * (m : ℝ)) := by
      rw [pairArcCard_eq_sum_out, Nat.cast_sum]
      calc ∑ x ∈ X, (pairArcCard (D \ D_avail) {x} Y : ℝ)
          ≤ ∑ x ∈ X, (dOut (D \ D_avail) x : ℝ) := by
            apply Finset.sum_le_sum; intro x _
            exact_mod_cast (Finset.card_le_card (fun e he => by
              rcases Finset.mem_filter.mp he with ⟨heR, hx, _⟩
              exact Finset.mem_filter.mpr ⟨heR, Finset.mem_singleton.mp hx⟩) :
              pairArcCard (D \ D_avail) {x} Y ≤ dOut (D \ D_avail) x)
        _ ≤ ∑ _x ∈ X, η * (m : ℝ) := Finset.sum_le_sum (fun x _ => (hdiff x).1)
        _ = (X.card : ℝ) * (η * (m : ℝ)) := by simp
    have hXY_pos : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) := mul_pos hX_pos hY_pos
    have hdiv_le : pairDensity D_avail X Y ≤ pairDensity D X Y := by
      unfold pairDensity; exact div_le_div_of_nonneg_right (by exact_mod_cast hmono) hXY_pos.le
    have hdiv_ge : pairDensity D X Y - ε_out / 8 ≤ pairDensity D_avail X Y := by
      unfold pairDensity
      have hnum : (pairArcCard D X Y : ℝ) - (pairArcCard D_avail X Y : ℝ) ≤ (X.card : ℝ) * (η * (m : ℝ)) := by
        have hsR : (pairArcCard D X Y : ℝ) ≤ (pairArcCard D_avail X Y : ℝ) + (pairArcCard (D \ D_avail) X Y : ℝ) := by
          exact_mod_cast hsdiff
        linarith
      have herr : ((X.card : ℝ) * (η * (m : ℝ))) / ((X.card : ℝ) * (Y.card : ℝ)) ≤ ε_out / 8 := by
        rw [div_le_iff₀ hXY_pos]
        have h1' : η * (m : ℝ) ≤ (ε_out / 8) * (Y.card : ℝ) := by
          nlinarith only [hη_le, hY_ge, hε_out0, hm_pos]
        nlinarith only [h1', hX_pos]
      have hsub_div : (pairArcCard D X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ)) -
          (pairArcCard D_avail X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ)) ≤
          ((X.card : ℝ) * (η * (m : ℝ))) / ((X.card : ℝ) * (Y.card : ℝ)) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right hnum hXY_pos.le
      linarith
    have h1' := abs_le.mp h1
    rw [abs_le]; constructor <;> linarith
  have hAB' := hdens_close A' B' Finset.Subset.rfl Finset.Subset.rfl
    (by rw [hA']; nlinarith only [hε_out1, hm'_pos]) (by rw [hB']; nlinarith only [hε_out1, hm'_pos])
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro X Y hX hY hXsz hYsz
    rw [hG_dens A' B' Finset.Subset.rfl Finset.Subset.rfl, hG_dens X Y hX hY]
    rw [hA'] at hXsz; rw [hB'] at hYsz
    have hXY := hdens_close X Y hX hY hXsz hYsz
    have htri := abs_sub_le (pairDensity D_avail A' B') d_i (pairDensity D_avail X Y)
    rw [abs_sub_comm d_i (pairDensity D_avail X Y)] at htri
    linarith
  · rw [hG_dens A' B' Finset.Subset.rfl Finset.Subset.rfl]
    linarith
  · intro a ha
    rw [hG_pair {a} B' (Finset.singleton_subset_iff.mpr ha) Finset.Subset.rfl, hB']
    have h1 := abs_le.mp (hgoodA a ha)
    have hle1 : pairArcCard D_avail {a} B' ≤ pairArcCard D {a} B :=
      Finset.card_le_card (fun e he => by
        rcases Finset.mem_filter.mp he with ⟨heAv, h1', h2'⟩
        exact Finset.mem_filter.mpr ⟨hsub heAv, h1', hB'sub h2'⟩)
    have hle2 : pairArcCard D {a} B ≤ pairArcCard D_avail {a} B' + dOut (D \ D_avail) a + (B \ B').card := by
      have hsubU : D.filter (fun e => e.1 ∈ ({a} : Finset V) ∧ e.2 ∈ B) ⊆
          D_avail.filter (fun e => e.1 ∈ ({a} : Finset V) ∧ e.2 ∈ B') ∪
          (D \ D_avail).filter (fun e => e.1 = a) ∪
          (B \ B').image (fun b => (a, b)) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heD, he1, he2⟩
        have hea : e.1 = a := Finset.mem_singleton.mp he1
        by_cases heB' : e.2 ∈ B'
        · by_cases heAv : e ∈ D_avail
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heAv, he1, heB'⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heD, heAv⟩, hea⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨e.2, Finset.mem_sdiff.mpr ⟨he2, heB'⟩, Prod.ext hea.symm rfl⟩)
      calc pairArcCard D {a} B
          ≤ (D_avail.filter (fun e => e.1 ∈ ({a} : Finset V) ∧ e.2 ∈ B') ∪
              (D \ D_avail).filter (fun e => e.1 = a)).card + ((B \ B').image (fun b => (a, b))).card :=
            (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
        _ ≤ pairArcCard D_avail {a} B' + dOut (D \ D_avail) a + (B \ B').card := by
            gcongr
            · exact Finset.card_union_le _ _
            · exact Finset.card_image_le
    have hBdiff : (B \ B').card = m - m' := by rw [Finset.card_sdiff hB'sub, hB, hB']
    rw [hBdiff] at hle2
    have hle1R : (pairArcCard D_avail {a} B' : ℝ) ≤ (pairArcCard D {a} B : ℝ) := by exact_mod_cast hle1
    have hle2R : (pairArcCard D {a} B : ℝ) ≤ (pairArcCard D_avail {a} B' : ℝ) +
        (dOut (D \ D_avail) a : ℝ) + ((m - m' : ℕ) : ℝ) := by exact_mod_cast hle2
    have hsubR : (m : ℝ) - (m' : ℝ) = ((m - m' : ℕ) : ℝ) := (Nat.cast_sub hm'_le).symm
    have hdi_diff : d_i * ((m : ℝ) - (m' : ℝ)) ≤ β * (m : ℝ) := by
      have hm_diff_nn : (0 : ℝ) ≤ (m : ℝ) - (m' : ℝ) := by rw [hsubR]; exact Nat.cast_nonneg _
      nlinarith only [hd_i1, hm_diff_nn, hm'_diff, hsubR]
    have hdi_nn : (0 : ℝ) ≤ d_i * ((m : ℝ) - (m' : ℝ)) := by
      have hm_diff_nn : (0 : ℝ) ≤ (m : ℝ) - (m' : ℝ) := by rw [hsubR]; exact Nat.cast_nonneg _
      exact mul_nonneg hd_i0 hm_diff_nn
    have hda := (hdiff a).1
    have hsum_le : (η + 2 * β + ε) * (m : ℝ) ≤ ε_out * (m' : ℝ) := by
      nlinarith only [hη_le_εout, hβ_le, hε_le, hm'_ge_half, hε_out0, hm_pos]
    rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, hle1R, hle2R, hda, hm'_diff, hdi_diff, hdi_nn, hsum_le]
  · intro b hb
    rw [hG_pair A' {b} Finset.Subset.rfl (Finset.singleton_subset_iff.mpr hb), hA']
    have h1 := abs_le.mp (hgoodB b hb)
    have hle1 : pairArcCard D_avail A' {b} ≤ pairArcCard D A {b} :=
      Finset.card_le_card (fun e he => by
        rcases Finset.mem_filter.mp he with ⟨heAv, h1', h2'⟩
        exact Finset.mem_filter.mpr ⟨hsub heAv, hA'sub h1', h2'⟩)
    have hle2 : pairArcCard D A {b} ≤ pairArcCard D_avail A' {b} + dIn (D \ D_avail) b + (A \ A').card := by
      have hsubU : D.filter (fun e => e.1 ∈ A ∧ e.2 ∈ ({b} : Finset V)) ⊆
          D_avail.filter (fun e => e.1 ∈ A' ∧ e.2 ∈ ({b} : Finset V)) ∪
          (D \ D_avail).filter (fun e => e.2 = b) ∪
          (A \ A').image (fun a => (a, b)) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heD, he1, he2⟩
        have heb : e.2 = b := Finset.mem_singleton.mp he2
        by_cases heA' : e.1 ∈ A'
        · by_cases heAv : e ∈ D_avail
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heAv, heA', he2⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heD, heAv⟩, heb⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨e.1, Finset.mem_sdiff.mpr ⟨he1, heA'⟩, Prod.ext rfl heb.symm⟩)
      calc pairArcCard D A {b}
          ≤ (D_avail.filter (fun e => e.1 ∈ A' ∧ e.2 ∈ ({b} : Finset V)) ∪
              (D \ D_avail).filter (fun e => e.2 = b)).card + ((A \ A').image (fun a => (a, b))).card :=
            (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
        _ ≤ pairArcCard D_avail A' {b} + dIn (D \ D_avail) b + (A \ A').card := by
            gcongr
            · exact Finset.card_union_le _ _
            · exact Finset.card_image_le
    have hAdiff : (A \ A').card = m - m' := by rw [Finset.card_sdiff hA'sub, hA, hA']
    rw [hAdiff] at hle2
    have hle1R : (pairArcCard D_avail A' {b} : ℝ) ≤ (pairArcCard D A {b} : ℝ) := by exact_mod_cast hle1
    have hle2R : (pairArcCard D A {b} : ℝ) ≤ (pairArcCard D_avail A' {b} : ℝ) +
        (dIn (D \ D_avail) b : ℝ) + ((m - m' : ℕ) : ℝ) := by exact_mod_cast hle2
    have hsubR : (m : ℝ) - (m' : ℝ) = ((m - m' : ℕ) : ℝ) := (Nat.cast_sub hm'_le).symm
    have hdi_diff : d_i * ((m : ℝ) - (m' : ℝ)) ≤ β * (m : ℝ) := by
      have hm_diff_nn : (0 : ℝ) ≤ (m : ℝ) - (m' : ℝ) := by rw [hsubR]; exact Nat.cast_nonneg _
      nlinarith only [hd_i1, hm_diff_nn, hm'_diff, hsubR]
    have hdi_nn : (0 : ℝ) ≤ d_i * ((m : ℝ) - (m' : ℝ)) := by
      have hm_diff_nn : (0 : ℝ) ≤ (m : ℝ) - (m' : ℝ) := by rw [hsubR]; exact Nat.cast_nonneg _
      exact mul_nonneg hd_i0 hm_diff_nn
    have hdb := (hdiff b).2
    have hsum_le : (η + 2 * β + ε) * (m : ℝ) ≤ ε_out * (m' : ℝ) := by
      nlinarith only [hη_le_εout, hβ_le, hε_le, hm'_ge_half, hε_out0, hm_pos]
    rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, hle1R, hle2R, hdb, hm'_diff, hdi_diff, hdi_nn, hsum_le]

/-! ### Greedy absorption of degree-outlier vertices into an acyclic balanced prefix -/

private lemma insert_arc_dOut {P : Finset (V × V)} {a b : V} (hab_not : (a, b) ∉ P) (x : V) :
    dOut (insert (a, b) P) x = dOut P x + if x = a then 1 else 0 := by
  classical
  unfold dOut
  by_cases hxa : x = a
  · subst hxa
    rw [Finset.filter_insert, if_pos rfl, if_pos rfl,
      Finset.card_insert_of_not_mem (fun hm => hab_not (Finset.mem_filter.mp hm).1)]
  · rw [Finset.filter_insert, if_neg (Ne.symm hxa), if_neg hxa, add_zero]

private lemma insert_arc_dIn {P : Finset (V × V)} {a b : V} (hab_not : (a, b) ∉ P) (x : V) :
    dIn (insert (a, b) P) x = dIn P x + if x = b then 1 else 0 := by
  classical
  unfold dIn
  by_cases hxb : x = b
  · subst hxb
    rw [Finset.filter_insert, if_pos rfl, if_pos rfl,
      Finset.card_insert_of_not_mem (fun hm => hab_not (Finset.mem_filter.mp hm).1)]
  · rw [Finset.filter_insert, if_neg (Ne.symm hxb), if_neg hxb, add_zero]

private lemma absorb_bad_out_cluster {L m : ℕ} (hL : 0 < L) {ε d η β_cur : ℝ}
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
  classical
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
        have := hminOut a ha_Vc
        have := hdiff a
        linarith
      have hBusy_le : (Busy.card : ℝ) ≤ 2 * β_cur * (m : ℝ) + 2 * (T.card : ℝ) := by
        have hsubU : Busy ⊆ B.filter (fun b => dOut P b = 1) ∪ B.filter (fun b => dIn P b = 1) := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbB, h1 | h2⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbB, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbB, h2⟩)
        have hc1 : ((B.filter (fun b => dOut P b = 1)).card : ℝ) ≤ β_cur * (m : ℝ) + (T.card : ℝ) := by
          have hcap := hPcap (cycSucc hL i)
          have h0 := hP0_out_cap (cycSucc hL i)
          have hle : ((B.filter (fun b => dOut P b = 1)).card : ℝ) ≤
              (((Vc (cycSucc hL i)).filter (fun u => dOut P0 u = 1)).card : ℝ) + (T.card : ℝ) := by
            have : (B.filter (fun b => dOut P b = 1)).card ≤
                ((Vc (cycSucc hL i)).filter (fun u => dOut P0 u = 1)).card + T.card := by
              change ((Vc (cycSucc hL i)).filter (fun b => dOut P b = 1)).card ≤ _
              split_ifs at hcap <;> omega
            exact_mod_cast this
          linarith
        have hc2 : ((B.filter (fun b => dIn P b = 1)).card : ℝ) ≤ β_cur * (m : ℝ) + (T.card : ℝ) := by
          rw [← hPbal i]
          have hcap := hPcap i; simp only [↓reduceIte] at hcap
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
        have := hPcap j
        split_ifs at this hout_j ⊢ <;> omega
      · intro x hx
        rw [insert_arc_dOut hab_notP]
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · simp [ha0]
        · have hx1 := hPT x hxT
          have hxa : x ≠ a := fun h => by rw [h] at hx1; omega
          simp [hxa, hx1]

private lemma absorb_bad_in_cluster {L m : ℕ} (hL : 0 < L) {ε d η β_cur : ℝ}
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
  classical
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
        have := hminIn b hb_Vc
        have := hdiff b
        linarith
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
            have := hPbal (cycPred hL i)
            rw [cycSucc_cycPred hL i] at this
            exact this.symm
          rw [hbal_eq]
          have hcap := hPcap (cycPred hL i)
          have h0 := hP0_out_cap (cycPred hL i)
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
        have := hPcap j
        split_ifs at this hout_j ⊢ <;> omega
      · intro x hx
        rw [insert_arc_dIn hab_notP]
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · simp [hb0]
        · have hx1 := hPT x hxT
          have hxb : x ≠ b := fun h => by rw [h] at hx1; omega
          simp [hxb, hx1]

/-- Absorbs all degree-outlier vertices across all `L` cyclic pairs `(Vc i, Vc (cycSucc hL i))`
into an acyclic balanced extension `P1 ⊇ P0`. -/
lemma absorb_bad_vertices {L m : ℕ} (hL : 0 < L)
    {α ν τ ε d η β0 : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {D D_avail : Finset (V × V)}
    (hD_loopless : IsLooplessDigraph D) (hsub : D_avail ⊆ D)
    (hdiff : ∀ v : V, (dOut (D \ D_avail) v : ℝ) ≤ η * (m : ℝ) ∧
      (dIn (D \ D_avail) v : ℝ) ≤ η * (m : ℝ))
    {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)}
    (hsetup : IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R)
    (hslack : 2 * β0 + 13 * ε + η < d)
    {P0 : Finset (V × V)}
    (hP0_sub : P0 ⊆ D_avail)
    (hP0_on : ∀ v ∈ V0, dOut P0 v = 1 ∧ dIn P0 v = 1)
    (hP0_off : ∀ v ∉ V0, dOut P0 v ≤ 1 ∧ dIn P0 v ≤ 1)
    (hP0_acyc : NoClosedCycle P0)
    (hP0_bal : ∀ j : Fin L,
      ((Vc j).filter (fun u => dOut P0 u = 1)).card =
        ((Vc (cycSucc hL j)).filter (fun w => dIn P0 w = 1)).card)
    (hP0_cap : ∀ j : Fin L,
      (((Vc j).filter (fun u => dOut P0 u = 1)).card : ℝ) ≤ β0 * (m : ℝ)) :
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
      (∀ j : Fin L, ∀ a ∈ Vc j, dOut P1 a = 0 →
        |(pairArcCard D {a} (Vc (cycSucc hL j)) : ℝ) -
          pairDensity D (Vc j) (Vc (cycSucc hL j)) * (m : ℝ)| ≤ ε * (m : ℝ)) ∧
      (∀ j : Fin L, ∀ b ∈ Vc (cycSucc hL j), dIn P1 b = 0 →
        |(pairArcCard D (Vc j) {b} : ℝ) -
          pairDensity D (Vc j) (Vc (cycSucc hL j)) * (m : ℝ)| ≤ ε * (m : ℝ)) := by
  classical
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
  suffices hstep : ∀ (I : Finset (Fin L)),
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
        (∀ j ∈ I, (∀ a ∈ BadOut j, dOut P a = 1) ∧ (∀ b ∈ BadIn j, dIn P b = 1)) by
    rcases hstep Finset.univ with ⟨P1, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨P1, h1, h2, h3, h4, h5, h6, fun j => by simpa using h7 j, ?_, ?_⟩
    · intro j a haVc ha0
      by_contra hgt; push_neg at hgt
      have := (h8 j (Finset.mem_univ j)).1 a (Finset.mem_filter.mpr ⟨haVc, hgt⟩); omega
    · intro j b hbVc hb0
      by_contra hgt; push_neg at hgt
      have := (h8 j (Finset.mem_univ j)).2 b (Finset.mem_filter.mpr ⟨hbVc, hgt⟩); omega
  intro I
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨P0, Finset.Subset.refl _, hP0_sub, hP0_on, hP0_off, hP0_acyc, hP0_bal,
      fun j => by simpa using hP0_cap j, fun _ h => absurd h (Finset.not_mem_empty _)⟩
  | @insert i I' hiI' ih =>
    rcases ih with ⟨P, hP0P, hPsub, hPon, hPoff, hPacyc, hPbal, hPcap, hPbad⟩
    have hPcap_ub : ∀ j : Fin L, (((Vc j).filter (fun u => dOut P u = 1)).card : ℝ) ≤ (β0 + 4 * ε) * (m : ℝ) := by
      intro j; have := hPcap j; split_ifs at this
      · exact this
      · nlinarith only [this, hε, hm_pos]
    have hdiv_out : 2 * ((BadOut i).card : ℝ) / (m : ℝ) * (m : ℝ) = 2 * ((BadOut i).card : ℝ) := by field_simp
    have hslack1 : (2 * (β0 + 4 * ε) + 2 * ((BadOut i).card : ℝ) / (m : ℝ) + ε + η) * (m : ℝ) < d * (m : ℝ) := by
      have hbo := hBadOut_lt i
      nlinarith only [hslack, hbo, hdiv_out, hm_pos]
    rcases absorb_bad_out_cluster hL hD_loopless hsub (fun v => (hdiff v).1) hVc_disj hV0_disj i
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
      have hbi := hBadIn_lt i
      nlinarith only [hslack, hbi, hdiv_in, hm_pos]
    rcases absorb_bad_in_cluster hL hD_loopless hsub (fun v => (hdiff v).2) hVc_disj hV0_disj i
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
    refine ⟨P'', hP0P.trans (hPP'.trans hP'P''), hP''sub, hP''on, hP''off, hP''acyc, hP''bal, ?_, ?_⟩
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
      rcases Finset.mem_insert.mp hj with rfl | hjI'
      · refine ⟨fun a ha => hmono_out hP'P'' (hP''off a (Finset.disjoint_right.mp (hV0_disj j) (Finset.filter_subset _ _ ha))).1 (hP'badOut a ha),
          hP''badIn⟩
      · refine ⟨fun a ha => hmono_out (hPP'.trans hP'P'') (hP''off a (Finset.disjoint_right.mp (hV0_disj j) (Finset.filter_subset _ _ ha))).1 ((hPbad j hjI').1 a ha),
          fun b hb => hmono_in (hPP'.trans hP'P'') (hP''off b (Finset.disjoint_right.mp (hV0_disj (cycSucc hL j)) (Finset.filter_subset _ _ hb))).2 ((hPbad j hjI').2 b hb)⟩

/-! ### Helper: lower-superregularity of `(A, B) ⊆ (Vc i, Vc (cycSucc hL i))` in `D_avail` -/

lemma lowerSuperreg_of_blowup_subset {L m m' : ℕ} (hL : 0 < L) {α ν τ ε d η β : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hβ_half : β ≤ 1 / 2)
    {D D_avail : Finset (V × V)} (hsub : D_avail ⊆ D)
    (hdiff : ∀ v : V, (dOut (D \ D_avail) v : ℝ) ≤ η * (m : ℝ) ∧
      (dIn (D \ D_avail) v : ℝ) ≤ η * (m : ℝ))
    {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)}
    (hsetup : IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R)
    (i : Fin L) {A' B' : Finset V}
    (hA'sub : A' ⊆ Vc i) (hB'sub : B' ⊆ Vc (cycSucc hL i))
    (hA'card : A'.card = m') (hB'card : B'.card = m')
    (hm'_le : m' ≤ m) (hm'_diff : ((m - m' : ℕ) : ℝ) ≤ β * (m : ℝ))
    {ε_low : ℝ} (hε_low0 : 0 < ε_low)
    (hε_low1 : 2 * ε ≤ ε_low) (hε_low2 : 4 * η ≤ ε_low * ε_low)
    (hε_low3 : 2 * (ε + η + β) ≤ ε_low) :
    IsLowerSuperregular ε_low d D_avail A' B' := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hsetup.1
  have hVc_card := hsetup.2.1
  have hR_reg := hsetup.2.2.2.2.2.2.2.2.2.1 _ (hsetup.2.2.2.2.2.2.2.2.2.2.1 i)
  have hminOut := hsetup.2.2.2.2.2.2.2.2.2.2.2.1 i
  have hminIn := hsetup.2.2.2.2.2.2.2.2.2.2.2.2 i
  have hm'_ge_half : (1 / 2 : ℝ) * (m : ℝ) ≤ (m' : ℝ) := by
    have hsubR : ((m - m' : ℕ) : ℝ) = (m : ℝ) - (m' : ℝ) := Nat.cast_sub hm'_le
    nlinarith only [hm'_diff, hsubR, hβ_half, hm_pos]
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro X Y hX hY hXsz hYsz
    rw [hA'card] at hXsz; rw [hB'card] at hYsz
    have hX_pos : (0 : ℝ) < (X.card : ℝ) := by nlinarith only [hXsz, hε_low0, hm'_pos]
    have hY_pos : (0 : ℝ) < (Y.card : ℝ) := by nlinarith only [hYsz, hε_low0, hm'_pos]
    have hX_ge_ε : ε * ((Vc i).card : ℝ) ≤ (X.card : ℝ) := by
      rw [hVc_card]; nlinarith only [hXsz, hm'_ge_half, hε_low1, hε_low0, hm_pos]
    have hY_ge_ε : ε * ((Vc (cycSucc hL i)).card : ℝ) ≤ (Y.card : ℝ) := by
      rw [hVc_card]; nlinarith only [hYsz, hm'_ge_half, hε_low1, hε_low0, hm_pos]
    have h1 := (abs_le.mp (hR_reg.1 X Y (hX.trans hA'sub) (hY.trans hB'sub) hX_ge_ε hY_ge_ε)).2
    have hD_dens : d - ε ≤ pairDensity D X Y := by linarith [hR_reg.2]
    have hsdiff : pairArcCard D X Y ≤ pairArcCard D_avail X Y + pairArcCard (D \ D_avail) X Y := by
      have hsubU : D.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) ⊆
          D_avail.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) ∪ (D \ D_avail).filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) := by
        intro e he; rcases Finset.mem_filter.mp he with ⟨heD, hXY⟩
        by_cases hAv : e ∈ D_avail
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAv, hXY⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heD, hAv⟩, hXY⟩)
      exact (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
    have hR_le : (pairArcCard (D \ D_avail) X Y : ℝ) ≤ (X.card : ℝ) * (η * (m : ℝ)) := by
      rw [pairArcCard_eq_sum_out, Nat.cast_sum]
      calc ∑ x ∈ X, (pairArcCard (D \ D_avail) {x} Y : ℝ)
          ≤ ∑ x ∈ X, (dOut (D \ D_avail) x : ℝ) := by
            apply Finset.sum_le_sum; intro x _
            exact_mod_cast (Finset.card_le_card (fun e he => by
              rcases Finset.mem_filter.mp he with ⟨heR, hx, _⟩
              exact Finset.mem_filter.mpr ⟨heR, Finset.mem_singleton.mp hx⟩) :
              pairArcCard (D \ D_avail) {x} Y ≤ dOut (D \ D_avail) x)
        _ ≤ ∑ _x ∈ X, η * (m : ℝ) := Finset.sum_le_sum (fun x _ => (hdiff x).1)
        _ = (X.card : ℝ) * (η * (m : ℝ)) := by simp
    have hXY_pos : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) := mul_pos hX_pos hY_pos
    have hD_arc : (d - ε) * ((X.card : ℝ) * (Y.card : ℝ)) ≤ (pairArcCard D X Y : ℝ) := by
      unfold pairDensity at hD_dens; rwa [le_div_iff₀ hXY_pos] at hD_dens
    have hsR : (pairArcCard D X Y : ℝ) ≤ (pairArcCard D_avail X Y : ℝ) + (pairArcCard (D \ D_avail) X Y : ℝ) := by
      exact_mod_cast hsdiff
    unfold pairDensity; rw [le_div_iff₀ hXY_pos]
    have hY_half : (ε_low / 2) * (m : ℝ) ≤ (Y.card : ℝ) := by nlinarith only [hYsz, hm'_ge_half, hε_low0]
    have hη_bound : η * (m : ℝ) ≤ (ε_low / 2) * (Y.card : ℝ) := by
      have h1 : η * (m : ℝ) ≤ (ε_low / 2) * ((ε_low / 2) * (m : ℝ)) := by nlinarith only [hε_low2, hm_pos]
      nlinarith only [h1, hY_half, hε_low0]
    have hR_le2 : (pairArcCard (D \ D_avail) X Y : ℝ) ≤ (ε_low / 2) * ((X.card : ℝ) * (Y.card : ℝ)) := by
      nlinarith only [hR_le, hη_bound, hX_pos]
    nlinarith only [hD_arc, hsR, hR_le2, hε_low1, hXY_pos]
  · intro a ha
    rw [hB'card]
    have hle2 : pairArcCard D {a} (Vc (cycSucc hL i)) ≤
        pairArcCard D_avail {a} B' + dOut (D \ D_avail) a + (Vc (cycSucc hL i) \ B').card := by
      have hsubU : D.filter (fun e => e.1 ∈ ({a} : Finset V) ∧ e.2 ∈ Vc (cycSucc hL i)) ⊆
          D_avail.filter (fun e => e.1 ∈ ({a} : Finset V) ∧ e.2 ∈ B') ∪
          (D \ D_avail).filter (fun e => e.1 = a) ∪
          (Vc (cycSucc hL i) \ B').image (fun b => (a, b)) := by
        intro e he; rcases Finset.mem_filter.mp he with ⟨heD, he1, he2⟩
        have hea : e.1 = a := Finset.mem_singleton.mp he1
        by_cases heB' : e.2 ∈ B'
        · by_cases heAv : e ∈ D_avail
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heAv, he1, heB'⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heD, heAv⟩, hea⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨e.2, Finset.mem_sdiff.mpr ⟨he2, heB'⟩, Prod.ext hea.symm rfl⟩)
      calc pairArcCard D {a} (Vc (cycSucc hL i))
          ≤ (D_avail.filter (fun e => e.1 ∈ ({a} : Finset V) ∧ e.2 ∈ B') ∪
              (D \ D_avail).filter (fun e => e.1 = a)).card + ((Vc (cycSucc hL i) \ B').image (fun b => (a, b))).card :=
            (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
        _ ≤ pairArcCard D_avail {a} B' + dOut (D \ D_avail) a + (Vc (cycSucc hL i) \ B').card := by
            gcongr; · exact Finset.card_union_le _ _
            · exact Finset.card_image_le
    have hBdiff : (Vc (cycSucc hL i) \ B').card = m - m' := by
      rw [Finset.card_sdiff hB'sub, hVc_card, hB'card]
    rw [hBdiff] at hle2
    have hle2R : (pairArcCard D {a} (Vc (cycSucc hL i)) : ℝ) ≤
        (pairArcCard D_avail {a} B' : ℝ) + (dOut (D \ D_avail) a : ℝ) + ((m - m' : ℕ) : ℝ) := by
      exact_mod_cast hle2
    have h1 := hminOut a (hA'sub ha)
    have h2 := (hdiff a).1
    have hm'_leR : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'_le
    have hnonneg0 : (0 : ℝ) ≤ (pairArcCard D_avail {a} B' : ℝ) := Nat.cast_nonneg _
    have hnonneg1 : (0 : ℝ) ≤ (dOut (D \ D_avail) a : ℝ) := Nat.cast_nonneg _
    have hnonneg2 : (0 : ℝ) ≤ ((m - m' : ℕ) : ℝ) := Nat.cast_nonneg _
    by_cases hde : d - ε_low ≤ 0
    · nlinarith only [hde, hm'_pos, hnonneg0]
    · nlinarith only [hle2R, h1, h2, hm'_diff, hm'_leR, hε_low3, hε, hm_pos, hnonneg1, hnonneg2, hde]
  · intro b hb
    rw [hA'card]
    have hle2 : pairArcCard D (Vc i) {b} ≤
        pairArcCard D_avail A' {b} + dIn (D \ D_avail) b + (Vc i \ A').card := by
      have hsubU : D.filter (fun e => e.1 ∈ Vc i ∧ e.2 ∈ ({b} : Finset V)) ⊆
          D_avail.filter (fun e => e.1 ∈ A' ∧ e.2 ∈ ({b} : Finset V)) ∪
          (D \ D_avail).filter (fun e => e.2 = b) ∪
          (Vc i \ A').image (fun a => (a, b)) := by
        intro e he; rcases Finset.mem_filter.mp he with ⟨heD, he1, he2⟩
        have heb : e.2 = b := Finset.mem_singleton.mp he2
        by_cases heA' : e.1 ∈ A'
        · by_cases heAv : e ∈ D_avail
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heAv, heA', he2⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heD, heAv⟩, heb⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨e.1, Finset.mem_sdiff.mpr ⟨he1, heA'⟩, Prod.ext rfl heb.symm⟩)
      calc pairArcCard D (Vc i) {b}
          ≤ (D_avail.filter (fun e => e.1 ∈ A' ∧ e.2 ∈ ({b} : Finset V)) ∪
              (D \ D_avail).filter (fun e => e.2 = b)).card + ((Vc i \ A').image (fun a => (a, b))).card :=
            (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
        _ ≤ pairArcCard D_avail A' {b} + dIn (D \ D_avail) b + (Vc i \ A').card := by
            gcongr; · exact Finset.card_union_le _ _
            · exact Finset.card_image_le
    have hAdiff : (Vc i \ A').card = m - m' := by
      rw [Finset.card_sdiff hA'sub, hVc_card, hA'card]
    rw [hAdiff] at hle2
    have hle2R : (pairArcCard D (Vc i) {b} : ℝ) ≤
        (pairArcCard D_avail A' {b} : ℝ) + (dIn (D \ D_avail) b : ℝ) + ((m - m' : ℕ) : ℝ) := by
      exact_mod_cast hle2
    have h1 := hminIn b (hB'sub hb)
    have h2 := (hdiff b).2
    have hm'_leR : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'_le
    have hnonneg0 : (0 : ℝ) ≤ (pairArcCard D_avail A' {b} : ℝ) := Nat.cast_nonneg _
    have hnonneg1 : (0 : ℝ) ≤ (dIn (D \ D_avail) b : ℝ) := Nat.cast_nonneg _
    have hnonneg2 : (0 : ℝ) ≤ ((m - m' : ℕ) : ℝ) := Nat.cast_nonneg _
    by_cases hde : d - ε_low ≤ 0
    · nlinarith only [hde, hm'_pos, hnonneg0]
    · nlinarith only [hle2R, h1, h2, hm'_diff, hm'_leR, hε_low3, hε, hm_pos, hnonneg1, hnonneg2, hde]

/-! ### Complete 1-factor layer outside `Ik` -/

/-- Builds a layer `Lk ⊆ D_avail` covering `V0` (degree 1) and every cluster pair
`(Vc i, Vc (cycSucc hL i))` with `i ∉ Ik` (degree 1), while leaving `Vc i` out-degree 0
and `Vc (cycSucc hL i)` in-degree 0 for all `i ∈ Ik`. -/
theorem complete_1factor_layer {L m : ℕ} (hL : 0 < L)
    {α ν τ ε d η γ : ℝ} (hα : 0 < α) (hν : 0 < ν) (hτ : 0 < τ) (hε : 0 < ε) (hd : 0 < d) (hd1 : d < 1)
    (hγ_pos : 0 < γ) (hγ_le_α : γ ≤ α) (hγ_le_d : γ ≤ d)
    (hτα : τ ≤ α / 8) (hντ : ν ≤ τ)
    (hε_small : ε ≤ ν * γ / (1024 * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ)))
    (hε_half : ε ≤ 1 / 2)
    (hε_d : ε ≤ d / 100) (hη_d : η ≤ d * d / 1000) (hη_d16 : η ≤ d / 100) (hγ_d : γ ≤ d / 4)
    {D D_avail : Finset (V × V)} (hsub : D_avail ⊆ D)
    {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)}
    (hsetup : IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R)
    (hD_deg : ∀ v : V, (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) ≤ (dOut D_avail v : ℝ) ∧
      (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) ≤ (dIn D_avail v : ℝ))
    (hdiff : ∀ v : V, (dOut (D \ D_avail) v : ℝ) ≤ η * (m : ℝ) ∧
      (dIn (D \ D_avail) v : ℝ) ≤ η * (m : ℝ))
    (hm : (64 : ℝ) / γ ≤ (m : ℝ))
    (Ik : Finset (Fin L)) (hIk : (Ik.card : ℝ) ≤ (ν / 3) * (L : ℝ)) :
    ∃ Lk : Finset (V × V),
      Lk ⊆ D_avail ∧
      (∀ v ∈ V0, dOut Lk v = 1 ∧ dIn Lk v = 1) ∧
      (∀ i ∈ Ik, (∀ u ∈ Vc i, dOut Lk u = 0) ∧ (∀ w ∈ Vc (cycSucc hL i), dIn Lk w = 0)) ∧
      (∀ i ∉ Ik, (∀ u ∈ Vc i, dOut Lk u = 1) ∧ (∀ w ∈ Vc (cycSucc hL i), dIn Lk w = 1)) := by
  classical
  have hVc_card := hsetup.2.1
  have hVc_disj := hsetup.2.2.1
  have hV0_disj := hsetup.2.2.2.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hsetup.1
  rcases build_v0_skeleton hL hα hν hτ hε hd hγ_pos hγ_le_α hγ_le_d hτα hντ hε_small hε_half
      hsub hsetup hD_deg (fun v => (hdiff v).1.trans (by nlinarith only [hη_d16, hd, hm_pos])) hm Ik hIk
      ∅ (Finset.disjoint_empty_left _) (fun i => by simp; positivity) with
    ⟨S, hS_sub, hS_on, hS_off, _, hS_avoidIk, hS_bal, hS_cap, _, _, _, _⟩
  let A : Fin L → Finset V := fun i => (Vc i).filter (fun u => dOut S u = 0)
  let B : Fin L → Finset V := fun i => (Vc (cycSucc hL i)).filter (fun w => dIn S w = 0)
  have hA_card : ∀ i : Fin L, (A i).card = m - ((Vc i).filter (fun u => dOut S u = 1)).card := by
    intro i
    have hpart : (Vc i).card = (A i).card + ((Vc i).filter (fun u => dOut S u = 1)).card := by
      have hdisj : Disjoint (A i) ((Vc i).filter (fun u => dOut S u = 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hunion : A i ∪ (Vc i).filter (fun u => dOut S u = 1) = Vc i := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, A]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hx
          have hle := (hS_off x (Finset.disjoint_right.mp (hV0_disj i) hx)).1
          by_cases h0 : dOut S x = 0
          · exact Or.inl ⟨hx, h0⟩
          · exact Or.inr ⟨hx, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hVc_card i] at hpart; omega
  have hB_card : ∀ i : Fin L, (B i).card = (A i).card := by
    intro i
    have hpart : (Vc (cycSucc hL i)).card =
        (B i).card + ((Vc (cycSucc hL i)).filter (fun w => dIn S w = 1)).card := by
      have hdisj : Disjoint (B i) ((Vc (cycSucc hL i)).filter (fun w => dIn S w = 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hunion : B i ∪ (Vc (cycSucc hL i)).filter (fun w => dIn S w = 1) = Vc (cycSucc hL i) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, B]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hx
          have hle := (hS_off x (Finset.disjoint_right.mp (hV0_disj (cycSucc hL i)) hx)).2
          by_cases h0 : dIn S x = 0
          · exact Or.inl ⟨hx, h0⟩
          · exact Or.inr ⟨hx, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hVc_card, ← hS_bal i] at hpart; rw [hA_card i]; omega
  have hmatch_ex : ∀ i : Fin L,
      ∃ M : Finset (V × V), M ⊆ D_avail ∧
        (∀ e ∈ M, e.1 ∈ A i ∧ e.2 ∈ B i) ∧
        (∀ a ∈ A i, dOut M a = 1) ∧ (∀ a ∉ A i, dOut M a = 0) ∧
        (∀ b ∈ B i, dIn M b = 1) ∧ (∀ b ∉ B i, dIn M b = 0) := by
    intro i
    set m' := (A i).card
    have hm'_le : m' ≤ m := by rw [← hVc_card i]; exact Finset.card_le_card (Finset.filter_subset _ _)
    have hm'_diff : ((m - m' : ℕ) : ℝ) ≤ (γ / 16) * (m : ℝ) := by
      have hsub_eq : m - m' = ((Vc i).filter (fun u => dOut S u = 1)).card := by
        have h1 := hA_card i
        have h2 : ((Vc i).filter (fun u => dOut S u = 1)).card ≤ m := by
          rw [← hVc_card i]; exact Finset.card_le_card (Finset.filter_subset _ _)
        omega
      rw [hsub_eq]; exact hS_cap i
    have hlow : IsLowerSuperregular (d / 10) d D_avail (A i) (B i) :=
      lowerSuperreg_of_blowup_subset hL hε hd (by linarith) hsub hdiff hsetup i
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) rfl (hB_card i) hm'_le hm'_diff
        (by positivity) (by linarith) (by nlinarith only [hη_d]) (by linarith)
    have hm'_pos : 1 ≤ m' := by
      have h1 : (1 / 2 : ℝ) * (m : ℝ) ≤ (m' : ℝ) := by
        have hsubR : ((m - m' : ℕ) : ℝ) = (m : ℝ) - (m' : ℝ) := Nat.cast_sub hm'_le
        nlinarith only [hm'_diff, hsubR, hγ_d, hd1, hm_pos]
      have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsetup.1
      have : (0 : ℝ) < (m' : ℝ) := by linarith
      exact_mod_cast this
    rcases exists_perfectMatching_of_lowerSuperregular (by positivity) hd (by linarith) hm'_pos
        rfl (hB_card i) hlow with ⟨e, he⟩
    let M : Finset (V × V) := Finset.univ.image (fun x : {a // a ∈ A i} => (x.1, (e x).1))
    refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩; exact he x
    · intro p hp; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩; exact ⟨x.2, (e x).2⟩
    · intro a ha
      have heq : M.filter (fun p => p.1 = a) = {(a, (e ⟨a, ha⟩).1)} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_singleton, M, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨x, rfl⟩, hxa⟩; simp only at hxa; subst hxa; rfl
        · rintro rfl; exact ⟨⟨⟨a, ha⟩, rfl⟩, rfl⟩
      unfold dOut; rw [heq, Finset.card_singleton]
    · intro a ha
      rw [dOut, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hpa; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      exact ha (hpa ▸ x.2)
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
    · intro b hb
      rw [dIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hpb; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      exact hb (hpb ▸ (e x).2)
  let M : Fin L → Finset (V × V) := fun i => Classical.choose (hmatch_ex i)
  have hM : ∀ i : Fin L, M i ⊆ D_avail ∧ (∀ e ∈ M i, e.1 ∈ A i ∧ e.2 ∈ B i) ∧
      (∀ a ∈ A i, dOut (M i) a = 1) ∧ (∀ a ∉ A i, dOut (M i) a = 0) ∧
      (∀ b ∈ B i, dIn (M i) b = 1) ∧ (∀ b ∉ B i, dIn (M i) b = 0) :=
    fun i => Classical.choose_spec (hmatch_ex i)
  let M_all : Finset (V × V) := (Finset.univ \ Ik).biUnion M
  have hM_disj : ∀ i j : Fin L, i ≠ j → Disjoint (M i) (M j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro e hi hj
    exact Finset.disjoint_left.mp (hVc_disj i j hij)
      (Finset.filter_subset _ _ ((hM i).2.1 e hi).1)
      (Finset.filter_subset _ _ ((hM j).2.1 e hj).1)
  have hSM_disj : Disjoint S M_all := by
    rw [Finset.disjoint_left]; intro e hS hMa
    rcases Finset.mem_biUnion.mp hMa with ⟨i, _, heMi⟩
    have h0 := (Finset.mem_filter.mp ((hM i).2.1 e heMi).1).2
    have hpos : 0 < dOut S e.1 := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨hS, rfl⟩⟩
    omega
  let Lk := S ∪ M_all
  have hdOut_Lk : ∀ v : V, dOut Lk v = dOut S v + ∑ i ∈ Finset.univ \ Ik, dOut (M i) v := by
    intro v
    have h1 : dOut Lk v = dOut S v + dOut M_all v := by
      unfold dOut; rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hSM_disj)]
    have h2 : dOut M_all v = ∑ i ∈ Finset.univ \ Ik, dOut (M i) v := by
      unfold dOut M_all; rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro i _ j _ hij
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hM_disj i j hij)
    rw [h1, h2]
  have hdIn_Lk : ∀ v : V, dIn Lk v = dIn S v + ∑ i ∈ Finset.univ \ Ik, dIn (M i) v := by
    intro v
    have h1 : dIn Lk v = dIn S v + dIn M_all v := by
      unfold dIn; rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hSM_disj)]
    have h2 : dIn M_all v = ∑ i ∈ Finset.univ \ Ik, dIn (M i) v := by
      unfold dIn M_all; rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro i _ j _ hij
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hM_disj i j hij)
    rw [h1, h2]
  refine ⟨Lk, Finset.union_subset hS_sub (Finset.biUnion_subset.mpr fun i _ => (hM i).1), ?_, ?_, ?_⟩
  · intro v hv
    have hsumO : ∑ i ∈ Finset.univ \ Ik, dOut (M i) v = 0 :=
      Finset.sum_eq_zero fun i _ => (hM i).2.2.2.1 v (fun h => Finset.disjoint_left.mp (hV0_disj i) hv (Finset.filter_subset _ _ h))
    have hsumI : ∑ i ∈ Finset.univ \ Ik, dIn (M i) v = 0 :=
      Finset.sum_eq_zero fun i _ => (hM i).2.2.2.2.2 v (fun h => Finset.disjoint_left.mp (hV0_disj (cycSucc hL i)) hv (Finset.filter_subset _ _ h))
    rw [hdOut_Lk v, hdIn_Lk v, hsumO, hsumI]; simpa using hS_on v hv
  · intro i hi
    constructor
    · intro u hu
      have hsumO : ∑ j ∈ Finset.univ \ Ik, dOut (M j) u = 0 := by
        refine Finset.sum_eq_zero fun j hj => (hM j).2.2.2.1 u (fun huA => ?_)
        have hji : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
        exact Finset.disjoint_left.mp (hVc_disj j i hji) (Finset.filter_subset _ _ huA) hu
      rw [hdOut_Lk u, hsumO, add_zero]; exact (hS_avoidIk i hi).1 u hu
    · intro w hw
      have hsumI : ∑ j ∈ Finset.univ \ Ik, dIn (M j) w = 0 := by
        refine Finset.sum_eq_zero fun j hj => (hM j).2.2.2.2.2 w (fun hwB => ?_)
        have hji : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
        exact Finset.disjoint_left.mp (hVc_disj _ _ (fun h => hji (cycSucc_injective hL h)))
          (Finset.filter_subset _ _ hwB) hw
      rw [hdIn_Lk w, hsumI, add_zero]; exact (hS_avoidIk i hi).2 w hw
  · intro i hi
    have hi_mem : i ∈ Finset.univ \ Ik := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    constructor
    · intro u hu
      rw [hdOut_Lk u, Finset.sum_eq_single i]
      · by_cases h0 : dOut S u = 0
        · rw [h0, (hM i).2.2.1 u (Finset.mem_filter.mpr ⟨hu, h0⟩)]
        · have hle := (hS_off u (Finset.disjoint_right.mp (hV0_disj i) hu)).1
          rw [(hM i).2.2.2.1 u (fun h => h0 (Finset.mem_filter.mp h).2)]; omega
      · intro j _ hji
        exact (hM j).2.2.2.1 u (fun h => Finset.disjoint_left.mp (hVc_disj j i hji) (Finset.filter_subset _ _ h) hu)
      · intro h; exact absurd hi_mem h
    · intro w hw
      rw [hdIn_Lk w, Finset.sum_eq_single i]
      · by_cases h0 : dIn S w = 0
        · rw [h0, (hM i).2.2.2.2.1 w (Finset.mem_filter.mpr ⟨hw, h0⟩)]
        · have hle := (hS_off w (Finset.disjoint_right.mp (hV0_disj (cycSucc hL i)) hw)).2
          rw [(hM i).2.2.2.2.2 w (fun h => h0 (Finset.mem_filter.mp h).2)]; omega
      · intro j _ hji
        exact (hM j).2.2.2.2.2 w (fun h => Finset.disjoint_left.mp (hVc_disj _ _ (fun h' => hji (cycSucc_injective hL h'))) (Finset.filter_subset _ _ h) hw)
      · intro h; exact absurd hi_mem h

/-! ### Main theorem: closing any acyclic balanced prefix into a directed Hamilton cycle -/

/-- The uniform regularity parameter `ε_out` for `superreg_merge` (depends ONLY on `d`). -/
noncomputable def mergeEps (d : ℝ) : ℝ := (d ^ 10) / (2 * 10 ^ 6)

/-- The cluster-size threshold `m0` from `superreg_merge` for `(mergeEps d, d)` (depends ONLY on `d`). -/
noncomputable def mergeM0 {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) : ℕ :=
  Classical.choose (ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.Main.superreg_merge (mergeEps d) d
    (by unfold mergeEps; positivity)
    (by unfold mergeEps; have : d ^ 10 ≤ 1 := pow_le_one₀ hd0.le hd1.le; linarith)
    hd0 hd1
    (by
      unfold mergeEps
      have h0 : (0 : ℝ) ≤ d ^ 10 := by positivity
      have h1 : (10 : ℝ) ^ 6 * (d ^ 10 / (2 * 10 ^ 6)) = d ^ 10 / 2 := by ring
      linarith))

/-- Closes any acyclic, balanced prefix `E_pre ⊆ D_avail` (supported on `UsedV`, disjoint
from `V0`, using at most `(γ / 8) m` vertices per cluster) into a directed Hamilton cycle
`C ⊆ D_avail` with `E_pre ⊆ C`. -/
theorem close_prefix_to_hamilton_cycle {L m : ℕ} (hL : 0 < L)
    {α ν τ ε d η γ : ℝ} (hα : 0 < α) (hν : 0 < ν) (hτ : 0 < τ) (hε : 0 < ε) (hd : 0 < d) (hd1 : d < 1)
    (hγ_pos : 0 < γ) (hγ_le_α : γ ≤ α) (hγ_le_d : γ ≤ d)
    (hτα : τ ≤ α / 8) (hντ : ν ≤ τ)
    (hε_small : ε ≤ ν * γ / (1024 * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ)))
    (hε_half : ε ≤ 1 / 2)
    (hε_out : ε ≤ mergeEps d / 128)
    (hγ_out : γ ≤ mergeEps d / 8)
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
    (hm_merge : 2 * mergeM0 hd hd1 ≤ m)
    (UsedV : Finset V) (hUsedV_disj : Disjoint UsedV V0)
    (hUsedV_cap : ∀ i : Fin L, ((UsedV ∩ Vc i).card : ℝ) ≤ (γ / 8) * (m : ℝ))
    (E_pre : Finset (V × V)) (hE_sub : E_pre ⊆ D_avail)
    (hE_supp : ∀ e ∈ E_pre, e.1 ∈ UsedV ∧ e.2 ∈ UsedV)
    (hE_deg : ∀ v : V, dOut E_pre v ≤ 1 ∧ dIn E_pre v ≤ 1)
    (hE_acyc : NoClosedCycle E_pre)
    (hE_bal : ∀ i : Fin L,
      ((Vc i).filter (fun u => dOut E_pre u = 1)).card =
        ((Vc (cycSucc hL i)).filter (fun w => dIn E_pre w = 1)).card) :
    ∃ C : Finset (V × V), IsDirHamiltonCycle D_avail C ∧ E_pre ⊆ C := by
  classical
  set ε_out := mergeEps d
  have hε_out0 : 0 < ε_out := by unfold ε_out mergeEps; positivity
  have hε_out1 : ε_out < 1 := by
    unfold ε_out mergeEps; have : d ^ 10 ≤ 1 := pow_le_one₀ hd.le hd1.le; linarith
  have hε_out_le_d : ε_out ≤ d / 100 := by
    unfold ε_out mergeEps
    have hpow : d ^ 10 ≤ d := by
      calc d ^ 10 = d * d ^ 9 := by ring
        _ ≤ d * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hd.le hd1.le) hd.le
        _ = d := mul_one d
    linarith
  have hVc_card := hsetup.2.1
  have hVc_disj := hsetup.2.2.1
  have hV0_disj := hsetup.2.2.2.1
  have hcover := hsetup.2.2.2.2.2.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hsetup.1
  rcases build_v0_skeleton hL hα hν hτ hε hd hγ_pos hγ_le_α hγ_le_d hτα hντ hε_small hε_half
      hsub hsetup hD_deg (fun v => (hdiff v).1.trans (by nlinarith only [hη_d, hm_pos])) hm ∅ (by simp; positivity)
      UsedV hUsedV_disj hUsedV_cap with
    ⟨S, hS_sub, hS_on, hS_off, hS_avoidU, _, hS_bal, hS_cap, _, _, hS_no_ht, hS_no_v0v0⟩
  have hES_vdisj : ∀ e1 ∈ E_pre, ∀ e2 ∈ S,
      e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2 := by
    intro e1 h1 e2 h2
    have hu1 := hE_supp e1 h1
    have hu2 := hS_avoidU e2 h2
    exact ⟨fun h => hu2.1 (h ▸ hu1.1), fun h => hu2.2 (h ▸ hu1.1),
      fun h => hu2.1 (h ▸ hu1.2), fun h => hu2.2 (h ▸ hu1.2)⟩
  have hES_disj : Disjoint E_pre S := by
    rw [Finset.disjoint_left]; intro e h1 h2; exact (hES_vdisj e h1 e h2).1 rfl
  let P0 := E_pre ∪ S
  have hdOut_P0 : ∀ v : V, dOut P0 v = dOut E_pre v + dOut S v := by
    intro v; unfold dOut P0
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hES_disj)]
  have hdIn_P0 : ∀ v : V, dIn P0 v = dIn E_pre v + dIn S v := by
    intro v; unfold dIn P0
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hES_disj)]
  have hE_v0 : ∀ v ∈ V0, dOut E_pre v = 0 ∧ dIn E_pre v = 0 := by
    intro v hv; constructor
    · rw [dOut, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he h1; exact Finset.disjoint_left.mp hUsedV_disj (h1 ▸ (hE_supp e he).1) hv
    · rw [dIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he h2; exact Finset.disjoint_left.mp hUsedV_disj (h2 ▸ (hE_supp e he).2) hv
  have hP0_on : ∀ v ∈ V0, dOut P0 v = 1 ∧ dIn P0 v = 1 := by
    intro v hv; rw [hdOut_P0, hdIn_P0, (hE_v0 v hv).1, (hE_v0 v hv).2]; simpa using hS_on v hv
  have hP0_off : ∀ v ∉ V0, dOut P0 v ≤ 1 ∧ dIn P0 v ≤ 1 := by
    intro v hv
    rw [hdOut_P0, hdIn_P0]
    constructor
    · by_cases hU : v ∈ UsedV
      · have hS0 : dOut S v = 0 := by
          rw [dOut, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he h1; exact (hS_avoidU e he).1 (h1 ▸ hU)
        rw [hS0, add_zero]; exact (hE_deg v).1
      · have hE0 : dOut E_pre v = 0 := by
          rw [dOut, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he h1; exact hU (h1 ▸ (hE_supp e he).1)
        rw [hE0, zero_add]; exact (hS_off v hv).1
    · by_cases hU : v ∈ UsedV
      · have hS0 : dIn S v = 0 := by
          rw [dIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he h2; exact (hS_avoidU e he).2 (h2 ▸ hU)
        rw [hS0, add_zero]; exact (hE_deg v).2
      · have hE0 : dIn E_pre v = 0 := by
          rw [dIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he h2; exact hU (h2 ▸ (hE_supp e he).2)
        rw [hE0, zero_add]; exact (hS_off v hv).2
  have hP0_acyc : NoClosedCycle P0 :=
    noClosedCycle_union_vertexDisjoint hE_acyc (noClosedCycle_of_v0_skeleton hS_on hS_off hS_no_ht hS_no_v0v0) hES_vdisj
  have hP0_out_split : ∀ i : Fin L,
      ((Vc i).filter (fun u => dOut P0 u = 1)).card =
        ((Vc i).filter (fun u => dOut E_pre u = 1)).card + ((Vc i).filter (fun u => dOut S u = 1)).card := by
    intro i
    have hdisj : Disjoint ((Vc i).filter (fun u => dOut E_pre u = 1)) ((Vc i).filter (fun u => dOut S u = 1)) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      rcases Finset.card_pos.mp (by rw [(Finset.mem_filter.mp h1).2]; omega : 0 < dOut E_pre u) with ⟨e1, he1⟩
      rcases Finset.card_pos.mp (by rw [(Finset.mem_filter.mp h2).2]; omega : 0 < dOut S u) with ⟨e2, he2⟩
      exact (hES_vdisj e1 (Finset.mem_filter.mp he1).1 e2 (Finset.mem_filter.mp he2).1).1
        ((Finset.mem_filter.mp he1).2.trans (Finset.mem_filter.mp he2).2.symm)
    have hunion : (Vc i).filter (fun u => dOut P0 u = 1) =
        (Vc i).filter (fun u => dOut E_pre u = 1) ∪ (Vc i).filter (fun u => dOut S u = 1) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_union, hdOut_P0 u]
      constructor
      · rintro ⟨hu, h1⟩
        have hle1 := (hE_deg u).1; have hle2 := (hS_off u (Finset.disjoint_right.mp (hV0_disj i) hu)).1
        by_cases hE1 : dOut E_pre u = 1
        · exact Or.inl ⟨hu, hE1⟩
        · exact Or.inr ⟨hu, by omega⟩
      · rintro (⟨hu, h1⟩ | ⟨hu, h1⟩)
        · have hS0 : dOut S u = 0 := by
            by_contra hne
            have hS1 : dOut S u = 1 := by have := (hS_off u (Finset.disjoint_right.mp (hV0_disj i) hu)).1; omega
            exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨hu, h1⟩) (Finset.mem_filter.mpr ⟨hu, hS1⟩)
          exact ⟨hu, by omega⟩
        · have hE0 : dOut E_pre u = 0 := by
            by_contra hne
            have hE1 : dOut E_pre u = 1 := by have := (hE_deg u).1; omega
            exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨hu, hE1⟩) (Finset.mem_filter.mpr ⟨hu, h1⟩)
          exact ⟨hu, by omega⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hP0_in_split : ∀ i : Fin L,
      ((Vc (cycSucc hL i)).filter (fun w => dIn P0 w = 1)).card =
        ((Vc (cycSucc hL i)).filter (fun w => dIn E_pre w = 1)).card +
        ((Vc (cycSucc hL i)).filter (fun w => dIn S w = 1)).card := by
    intro i
    have hdisj : Disjoint ((Vc (cycSucc hL i)).filter (fun w => dIn E_pre w = 1))
        ((Vc (cycSucc hL i)).filter (fun w => dIn S w = 1)) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      rcases Finset.card_pos.mp (by rw [(Finset.mem_filter.mp h1).2]; omega : 0 < dIn E_pre w) with ⟨e1, he1⟩
      rcases Finset.card_pos.mp (by rw [(Finset.mem_filter.mp h2).2]; omega : 0 < dIn S w) with ⟨e2, he2⟩
      exact (hES_vdisj e1 (Finset.mem_filter.mp he1).1 e2 (Finset.mem_filter.mp he2).1).2.2.2
        ((Finset.mem_filter.mp he1).2.trans (Finset.mem_filter.mp he2).2.symm)
    have hunion : (Vc (cycSucc hL i)).filter (fun w => dIn P0 w = 1) =
        (Vc (cycSucc hL i)).filter (fun w => dIn E_pre w = 1) ∪
        (Vc (cycSucc hL i)).filter (fun w => dIn S w = 1) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_union, hdIn_P0 w]
      constructor
      · rintro ⟨hw, h1⟩
        have hle1 := (hE_deg w).2; have hle2 := (hS_off w (Finset.disjoint_right.mp (hV0_disj _) hw)).2
        by_cases hE1 : dIn E_pre w = 1
        · exact Or.inl ⟨hw, hE1⟩
        · exact Or.inr ⟨hw, by omega⟩
      · rintro (⟨hw, h1⟩ | ⟨hw, h1⟩)
        · have hS0 : dIn S w = 0 := by
            by_contra hne
            have hS1 : dIn S w = 1 := by have := (hS_off w (Finset.disjoint_right.mp (hV0_disj _) hw)).2; omega
            exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨hw, h1⟩) (Finset.mem_filter.mpr ⟨hw, hS1⟩)
          exact ⟨hw, by omega⟩
        · have hE0 : dIn E_pre w = 0 := by
            by_contra hne
            have hE1 : dIn E_pre w = 1 := by have := (hE_deg w).2; omega
            exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨hw, hE1⟩) (Finset.mem_filter.mpr ⟨hw, h1⟩)
          exact ⟨hw, by omega⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hP0_bal : ∀ i : Fin L,
      ((Vc i).filter (fun u => dOut P0 u = 1)).card =
        ((Vc (cycSucc hL i)).filter (fun w => dIn P0 w = 1)).card := by
    intro i; rw [hP0_out_split i, hP0_in_split i, hE_bal i, hS_bal i]
  have hP0_cap : ∀ i : Fin L,
      (((Vc i).filter (fun u => dOut P0 u = 1)).card : ℝ) ≤ (3 * γ / 16) * (m : ℝ) := by
    intro i
    have hE_le : ((Vc i).filter (fun u => dOut E_pre u = 1)).card ≤ (UsedV ∩ Vc i).card := by
      apply Finset.card_le_card; intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huV, h1⟩
      rcases Finset.card_pos.mp (by rw [h1]; omega : 0 < dOut E_pre u) with ⟨e, he⟩
      rcases Finset.mem_filter.mp he with ⟨heE, he1⟩
      exact Finset.mem_inter.mpr ⟨he1 ▸ (hE_supp e heE).1, huV⟩
    have hE_leR : (((Vc i).filter (fun u => dOut E_pre u = 1)).card : ℝ) ≤ (γ / 8) * (m : ℝ) :=
      le_trans (by exact_mod_cast hE_le) (hUsedV_cap i)
    have hsplitR : (((Vc i).filter (fun u => dOut P0 u = 1)).card : ℝ) =
        (((Vc i).filter (fun u => dOut E_pre u = 1)).card : ℝ) +
        (((Vc i).filter (fun u => dOut S u = 1)).card : ℝ) := by exact_mod_cast hP0_out_split i
    linarith [hS_cap i]
  have hslack_abs : 2 * (3 * γ / 16) + 13 * ε + η < d := by
    linarith only [hγ_out, hε_out, hη_d, hε_out_le_d, hd]
  rcases absorb_bad_vertices hL hε (by linarith) hD_loopless hsub hdiff hsetup hslack_abs
      (Finset.union_subset hE_sub hS_sub) hP0_on hP0_off hP0_acyc hP0_bal hP0_cap with
    ⟨P1, hP0P1, hP1_sub, hP1_on, hP1_off, hP1_acyc, hP1_bal, hP1_cap, hP1_goodOut, hP1_goodIn⟩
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
  let G_sub : Finset (V × V) :=
    Finset.univ.biUnion (fun i : Fin L => D_avail.filter (fun e => e.1 ∈ A i ∧ e.2 ∈ B i))
  let G : Finset (V × V) := P1 ∪ G_sub
  have hG_sub_Av : G_sub ⊆ D_avail :=
    Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _)
  have hG_Av : G ⊆ D_avail := Finset.union_subset hP1_sub hG_sub_Av
  have hG_loopless : IsLooplessDigraph G := fun v hv => hD_loopless v (hsub (hG_Av hv))
  let d_pair : Fin L → ℝ := fun i => pairDensity D (Vc i) (Vc (cycSucc hL i))
  have hd_pair_bounds : ∀ i : Fin L, d ≤ d_pair i ∧ d_pair i ≤ 1 := by
    intro i
    refine ⟨(hsetup.2.2.2.2.2.2.2.2.2.1 _ (hsetup.2.2.2.2.2.2.2.2.2.2.1 i)).2, ?_⟩
    unfold d_pair pairDensity
    rw [div_le_one (by rw [hVc_card, hVc_card]; positivity)]
    have hcard_le : pairArcCard D (Vc i) (Vc (cycSucc hL i)) ≤ (Vc i).card * (Vc (cycSucc hL i)).card := by
      rw [← Finset.card_product]
      exact Finset.card_le_card (fun e he => by
        rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩
        exact Finset.mem_product.mpr ⟨h1, h2⟩)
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
    have hcoef : 3 * γ / 16 + 4 * ε ≤ ε_out / 16 := by linarith only [hγ_out, hε_out, hε_out0]
    nlinarith only [hcap, hcoef, hm_pos]
  have hA_ge_half : ∀ i : Fin L, (1 / 2 : ℝ) * (m : ℝ) ≤ ((A i).card : ℝ) := by
    intro i
    have hm'_le : (A i).card ≤ m := by rw [← hVc_card i]; exact Finset.card_le_card (Finset.filter_subset _ _)
    have hsubR : ((m - (A i).card : ℕ) : ℝ) = (m : ℝ) - ((A i).card : ℝ) := Nat.cast_sub hm'_le
    have hdiff_i := hA_diff i
    nlinarith only [hdiff_i, hsubR, hε_out1, hm_pos]
  have hA_ge_m0 : ∀ i : Fin L, mergeM0 hd hd1 ≤ (A i).card := by
    intro i
    have h1 := hA_ge_half i
    have h2 : (2 * mergeM0 hd hd1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_merge
    have : (mergeM0 hd hd1 : ℝ) ≤ ((A i).card : ℝ) := by linarith
    exact_mod_cast this
  have hG_superreg : ∀ i : Fin L, IsSuperregular ε_out (d_pair i) G_sub (A i) (B i) := by
    intro i
    have hm'_le : (A i).card ≤ m := by rw [← hVc_card i]; exact Finset.card_le_card (Finset.filter_subset _ _)
    refine isSuperregular_sdiff_subset hε hε_out0 hε_out1 (by linarith) le_rfl hη_out
      (le_trans hd.le (hd_pair_bounds i).1) (hd_pair_bounds i).2
      hsetup.1 hm'_le (hA_diff i) hsub hdiff (hVc_card i) (hVc_card _) rfl (hB_card i)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) ?_
      (hsetup.2.2.2.2.2.2.2.2.2.1 _ (hsetup.2.2.2.2.2.2.2.2.2.2.1 i)).1 rfl
      (fun a ha => hP1_goodOut i a (Finset.filter_subset _ _ ha) (Finset.mem_filter.mp ha).2)
      (fun b hb => hP1_goodIn i b (Finset.filter_subset _ _ hb) (Finset.mem_filter.mp hb).2)
    intro u hu v hv
    simp only [G_sub, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨_, hAv, _, _⟩; exact hAv
    · intro hAv; exact ⟨i, hAv, hu, hv⟩
  have hM_ex : ∀ i : Fin L,
      ∃ M : Finset (V × V), M ⊆ G_sub ∧
        (∀ e ∈ M, e.1 ∈ A i ∧ e.2 ∈ B i) ∧
        IsPerfectMatchingBetween M (A i) (B i) ∧
        (∀ a ∈ A i, dOut M a = 1) ∧ (∀ a ∉ A i, dOut M a = 0) ∧
        (∀ b ∈ B i, dIn M b = 1) ∧ (∀ b ∉ B i, dIn M b = 0) := by
    intro i
    have hlow := isLowerSuperregular_of_isSuperregular hε_out0 hε_out1.le (hG_superreg i)
    have hm'_pos : 1 ≤ (A i).card := by
      have : (0 : ℝ) < ((A i).card : ℝ) := by linarith [hA_ge_half i]
      exact_mod_cast this
    rcases exists_perfectMatching_of_lowerSuperregular (by positivity)
        (lt_of_lt_of_le hd (hd_pair_bounds i).1) (by linarith [(hd_pair_bounds i).1, hε_out_le_d])
        hm'_pos rfl (hB_card i) hlow with ⟨e, he⟩
    let M : Finset (V × V) := Finset.univ.image (fun x : {a // a ∈ A i} => (x.1, (e x).1))
    refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩; exact he x
    · intro p hp; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩; exact ⟨x.2, (e x).2⟩
    · constructor
      · intro a ha
        refine ⟨(e ⟨a, ha⟩).1, ⟨(e ⟨a, ha⟩).2, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩⟩, ?_⟩
        rintro b ⟨_, hbM⟩
        rcases Finset.mem_image.mp hbM with ⟨x, _, hx⟩
        have hxa : x = ⟨a, ha⟩ := Subtype.ext ((Prod.mk.injEq ..).mp hx).1
        subst hxa; exact ((Prod.mk.injEq ..).mp hx).2.symm
      · intro b hb
        refine ⟨(e.symm ⟨b, hb⟩).1, ⟨(e.symm ⟨b, hb⟩).2,
            Finset.mem_image.mpr ⟨e.symm ⟨b, hb⟩, Finset.mem_univ _, by simp⟩⟩, ?_⟩
        rintro a ⟨_, haM⟩
        rcases Finset.mem_image.mp haM with ⟨x, _, hx⟩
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
    · intro a ha
      rw [dOut, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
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
    · intro b hb
      rw [dIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hpb; rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩; exact hb (hpb ▸ (e x).2)
  let M : Fin L → Finset (V × V) := fun i => Classical.choose (hM_ex i)
  have hM : ∀ i : Fin L, M i ⊆ G_sub ∧ (∀ e ∈ M i, e.1 ∈ A i ∧ e.2 ∈ B i) ∧
      IsPerfectMatchingBetween (M i) (A i) (B i) ∧
      (∀ a ∈ A i, dOut (M i) a = 1) ∧ (∀ a ∉ A i, dOut (M i) a = 0) ∧
      (∀ b ∈ B i, dIn (M i) b = 1) ∧ (∀ b ∉ B i, dIn (M i) b = 0) :=
    fun i => Classical.choose_spec (hM_ex i)
  let M_all := Finset.univ.biUnion M
  let F := P1 ∪ M_all
  have hF_sub_G : F ⊆ G :=
    Finset.union_subset Finset.subset_union_left
      ((Finset.biUnion_subset.mpr fun i _ => (hM i).1).trans Finset.subset_union_right)
  have hM_disj : ∀ i j : Fin L, i ≠ j → Disjoint (M i) (M j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro e hi hj
    exact Finset.disjoint_left.mp (hVc_disj i j hij)
      (Finset.filter_subset _ _ ((hM i).2.1 e hi).1)
      (Finset.filter_subset _ _ ((hM j).2.1 e hj).1)
  have hP1M_disj : Disjoint P1 M_all := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_biUnion.mp h2 with ⟨i, _, heMi⟩
    have h0 := (Finset.mem_filter.mp ((hM i).2.1 e heMi).1).2
    have hpos : 0 < dOut P1 e.1 := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨h1, rfl⟩⟩
    omega
  have hdOut_F : ∀ v : V, dOut F v = dOut P1 v + ∑ i : Fin L, dOut (M i) v := by
    intro v
    have h1 : dOut F v = dOut P1 v + dOut M_all v := by
      unfold dOut F; rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hP1M_disj)]
    have h2 : dOut M_all v = ∑ i : Fin L, dOut (M i) v := by
      unfold dOut M_all; rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro i _ j _ hij
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hM_disj i j hij)
    rw [h1, h2]
  have hdIn_F : ∀ v : V, dIn F v = dIn P1 v + ∑ i : Fin L, dIn (M i) v := by
    intro v
    have h1 : dIn F v = dIn P1 v + dIn M_all v := by
      unfold dIn F; rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hP1M_disj)]
    have h2 : dIn M_all v = ∑ i : Fin L, dIn (M i) v := by
      unfold dIn M_all; rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro i _ j _ hij
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hM_disj i j hij)
    rw [h1, h2]
  have hF_1fac : IsOneFactor F := by
    refine ⟨?_, fun v hv => hG_loopless v (hF_sub_G hv)⟩
    intro v
    rcases hcover v with hv0 | ⟨i, hvi⟩
    · have hsumO : ∑ j : Fin L, dOut (M j) v = 0 :=
        Finset.sum_eq_zero fun j _ => (hM j).2.2.2.2.1 v (fun h => Finset.disjoint_left.mp (hV0_disj j) hv0 (Finset.filter_subset _ _ h))
      have hsumI : ∑ j : Fin L, dIn (M j) v = 0 :=
        Finset.sum_eq_zero fun j _ => (hM j).2.2.2.2.2.2 v (fun h => Finset.disjoint_left.mp (hV0_disj _) hv0 (Finset.filter_subset _ _ h))
      rw [hdOut_F, hdIn_F, hsumO, hsumI]; simpa using hP1_on v hv0
    · constructor
      · rw [hdOut_F, Finset.sum_eq_single i]
        · by_cases h0 : dOut P1 v = 0
          · rw [h0, (hM i).2.2.2.1 v (Finset.mem_filter.mpr ⟨hvi, h0⟩)]
          · have hle := (hP1_off v (Finset.disjoint_right.mp (hV0_disj i) hvi)).1
            rw [(hM i).2.2.2.2.1 v (fun h => h0 (Finset.mem_filter.mp h).2)]; omega
        · intro j _ hji
          exact (hM j).2.2.2.2.1 v (fun h => Finset.disjoint_left.mp (hVc_disj j i hji) (Finset.filter_subset _ _ h) hvi)
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [hdIn_F, Finset.sum_eq_single (cycPred hL i)]
        · have hvi' : v ∈ Vc (cycSucc hL (cycPred hL i)) := by rwa [cycSucc_cycPred hL i]
          by_cases h0 : dIn P1 v = 0
          · rw [h0, (hM (cycPred hL i)).2.2.2.2.2.1 v (Finset.mem_filter.mpr ⟨hvi', h0⟩)]
          · have hle := (hP1_off v (Finset.disjoint_right.mp (hV0_disj i) hvi)).2
            rw [(hM (cycPred hL i)).2.2.2.2.2.2 v (fun h => h0 (Finset.mem_filter.mp h).2)]; omega
        · intro j _ hji
          refine (hM j).2.2.2.2.2.2 v (fun h => ?_)
          have hneq : cycSucc hL j ≠ i := fun hEq => hji (by rw [← hEq, cycPred_cycSucc hL j])
          exact Finset.disjoint_left.mp (hVc_disj _ _ hneq) (Finset.filter_subset _ _ h) hvi
        · intro h; exact absurd (Finset.mem_univ _) h
  have hF_pm : ∀ i : Fin L, IsPerfectMatchingBetween F (A i) (B i) := by
    intro i
    have hF_eq : ∀ a ∈ A i, ∀ b ∈ B i, (a, b) ∈ F ↔ (a, b) ∈ M i := by
      intro a ha b hb
      constructor
      · intro habF
        rcases Finset.mem_union.mp habF with hP | hMa
        · exfalso
          have h0 := (Finset.mem_filter.mp ha).2
          have hpos : 0 < dOut P1 a := Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨hP, rfl⟩⟩
          omega
        · rcases Finset.mem_biUnion.mp hMa with ⟨j, _, hj⟩
          have hji : j = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (hVc_disj j i hne)
              (Finset.filter_subset _ _ ((hM j).2.1 (a, b) hj).1) (Finset.filter_subset _ _ ha)
          rwa [← hji]
      · intro hMi; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hMi⟩)
    constructor
    · intro a ha
      rcases (hM i).2.2.1.1 a ha with ⟨b, ⟨hbB, habM⟩, huniq⟩
      exact ⟨b, ⟨hbB, (hF_eq a ha b hbB).mpr habM⟩, fun b' ⟨hb'B, hab'F⟩ => huniq b' ⟨hb'B, (hF_eq a ha b' hb'B).mp hab'F⟩⟩
    · intro b hb
      rcases (hM i).2.2.1.2 b hb with ⟨a, ⟨haA, habM⟩, huniq⟩
      exact ⟨a, ⟨haA, (hF_eq a haA b hb).mpr habM⟩, fun a' ⟨ha'A, ha'bF⟩ => huniq a' ⟨ha'A, (hF_eq a' ha'A b hb).mp ha'bF⟩⟩
  have hF_conn : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
      (∀ u v : V, (u, v) ∈ F → (u ∈ U ↔ v ∈ U)) →
      ∃ i : Fin L, (A i ∩ U).Nonempty ∧ (A i \ U).Nonempty := by
    intro U hU_ne hU_top hU_inv
    by_contra hno; push_neg at hno
    have hdich : ∀ i : Fin L, A i ⊆ U ∨ Disjoint (A i) U := by
      intro i
      by_cases h1 : (A i ∩ U).Nonempty
      · left; intro x hx
        by_contra hxU
        exact hno i h1 ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxU⟩⟩
      · right; rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.mp h1
    have hhit : ∀ W : Finset V, W.Nonempty → (∀ u v : V, (u, v) ∈ F → (u ∈ W ↔ v ∈ W)) →
        ∃ i : Fin L, (A i ∩ W).Nonempty := by
      intro W hW_ne hW_inv
      by_contra hnoW; push_neg at hnoW
      refine hP1_acyc W hW_ne fun u hu => ?_
      have h1 : 0 < dOut F u := by rw [(hF_1fac.1 u).1]; omega
      rcases Finset.card_pos.mp h1 with ⟨e, he⟩
      rcases Finset.mem_filter.mp he with ⟨heF, rfl⟩
      have hvW : e.2 ∈ W := (hW_inv e.1 e.2 heF).mp hu
      rcases Finset.mem_union.mp heF with hP | hMa
      · exact ⟨e.2, hvW, hP⟩
      · exfalso
        rcases Finset.mem_biUnion.mp hMa with ⟨i, _, hi⟩
        exact hnoW i ⟨e.1, Finset.mem_inter.mpr ⟨((hM i).2.1 e hi).1, hu⟩⟩
    rcases hhit U hU_ne hU_inv with ⟨i1, hi1_ne⟩
    have hi1_sub : A i1 ⊆ U := by
      rcases hdich i1 with h | h
      · exact h
      · exfalso; rw [Finset.disjoint_iff_inter_eq_empty] at h
        exact Finset.not_nonempty_iff_eq_empty.mpr h hi1_ne
    have hUc_ne : (Finset.univ \ U).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hU_top (Finset.Subset.antisymm (Finset.subset_univ _) h)
    have hUc_inv : ∀ u v : V, (u, v) ∈ F → (u ∈ Finset.univ \ U ↔ v ∈ Finset.univ \ U) := by
      intro u v huv; simp [hU_inv u v huv]
    rcases hhit (Finset.univ \ U) hUc_ne hUc_inv with ⟨i2, x2, hx2⟩
    rcases Finset.mem_inter.mp hx2 with ⟨hx2A, hx2Uc⟩
    have hx2_notU : x2 ∉ U := (Finset.mem_sdiff.mp hx2Uc).2
    have hstep_succ : ∀ i : Fin L, A i ⊆ U → A (cycSucc hL i) ⊆ U := by
      intro i hiU
      have hBiU : B i ⊆ U := by
        intro b hb
        rcases (hF_pm i).2 b hb with ⟨a, ⟨haA, habF⟩, _⟩
        exact (hU_inv a b habF).mp (hiU haA)
      have hBA_ne : (B i ∩ A (cycSucc hL i)).Nonempty := by
        apply Finset.card_pos.mp
        have hsum : (B i).card + (A (cycSucc hL i)).card =
            (B i ∪ A (cycSucc hL i)).card + (B i ∩ A (cycSucc hL i)).card :=
          (Finset.card_union_add_card_inter _ _).symm
        have hunion_le : (B i ∪ A (cycSucc hL i)).card ≤ m := by
          rw [← hVc_card (cycSucc hL i)]
          exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hB_gt : (m : ℝ) / 2 < ((B i).card : ℝ) := by
          rw [hB_card i]
          have hm'_le : (A i).card ≤ m := by rw [← hVc_card i]; exact Finset.card_le_card (Finset.filter_subset _ _)
          have hsubR : ((m - (A i).card : ℕ) : ℝ) = (m : ℝ) - ((A i).card : ℝ) := Nat.cast_sub hm'_le
          have hdi := hA_diff i
          nlinarith only [hdi, hsubR, hε_out1, hm_pos]
        have hA_gt : (m : ℝ) / 2 < ((A (cycSucc hL i)).card : ℝ) := by
          have hm'_le : (A (cycSucc hL i)).card ≤ m := by
            rw [← hVc_card (cycSucc hL i)]; exact Finset.card_le_card (Finset.filter_subset _ _)
          have hsubR : ((m - (A (cycSucc hL i)).card : ℕ) : ℝ) = (m : ℝ) - ((A (cycSucc hL i)).card : ℝ) :=
            Nat.cast_sub hm'_le
          have hdi := hA_diff (cycSucc hL i)
          nlinarith only [hdi, hsubR, hε_out1, hm_pos]
        have hsumR : ((B i).card : ℝ) + ((A (cycSucc hL i)).card : ℝ) =
            ((B i ∪ A (cycSucc hL i)).card : ℝ) + ((B i ∩ A (cycSucc hL i)).card : ℝ) := by exact_mod_cast hsum
        have hunionR : ((B i ∪ A (cycSucc hL i)).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hunion_le
        have hposR : (0 : ℝ) < ((B i ∩ A (cycSucc hL i)).card : ℝ) := by linarith
        exact_mod_cast hposR
      rcases hBA_ne with ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hxB, hxA⟩
      rcases hdich (cycSucc hL i) with h | h
      · exact h
      · exfalso; exact Finset.disjoint_left.mp h hxA (hBiU hxB)
    have hiter : ∀ k : ℕ, A ⟨(i1.1 + k) % L, Nat.mod_lt _ hL⟩ ⊆ U := by
      intro k
      induction k with
      | zero => simpa [Nat.mod_eq_of_lt i1.2] using hi1_sub
      | succ k ih =>
        have heq : (⟨(i1.1 + (k + 1)) % L, Nat.mod_lt _ hL⟩ : Fin L) =
            cycSucc hL ⟨(i1.1 + k) % L, Nat.mod_lt _ hL⟩ := by
          apply Fin.ext; simp only [cycSucc, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
        rw [heq]; exact hstep_succ _ ih
    have hi2_sub : A i2 ⊆ U := by
      have hk : (i1.1 + (L + i2.1 - i1.1)) % L = i2.1 := by
        have : i1.1 + (L + i2.1 - i1.1) = L + i2.1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt i2.2]
      have h := hiter (L + i2.1 - i1.1)
      simpa [Fin.ext_iff, hk] using h
    exact hx2_notU (hi2_sub hx2A)
  rcases (Classical.choose_spec
    (ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.Main.superreg_merge ε_out d
      hε_out0 hε_out1 hd hd1 (by
        unfold ε_out mergeEps
        have h0 : (0 : ℝ) ≤ d ^ 10 := by positivity
        have h1 : (10 : ℝ) ^ 6 * (d ^ 10 / (2 * 10 ^ 6)) = d ^ 10 / 2 := by ring
        linarith))).2 hcardV G G_sub F hG_loopless Finset.subset_union_right hF_sub_G hF_1fac
      L A B d_pair
      (fun i j hij => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hVc_disj i j hij))
      (fun i j hij => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hVc_disj _ _ (fun h => hij (cycSucc_injective hL h))))
      (fun i => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hVc_disj _ _ (by
          intro hEq
          have hR := hsetup.2.2.2.2.2.2.1
          exact hR (i, cycSucc hL i) (hsetup.2.2.2.2.2.2.2.2.2.2.1 i) hEq)))
      (fun i => ⟨hA_ge_m0 i, (hB_card i).symm⟩)
      hd_pair_bounds hG_superreg hF_pm hF_conn with ⟨C, hC⟩
  have hP1_sub_C : P1 ⊆ C := by
    intro e heP1
    have hC_sub_G : C ⊆ G := hC.2.1
    rcases hC.2.2 with ⟨σ, hCeq⟩
    have hn_pos : 0 < Fintype.card V := by omega
    let idx := σ.symm e.1
    let e' : V × V := dirCycleEdge hn_pos σ idx
    have he'C : e' ∈ C := by rw [hCeq]; exact Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩
    have he'1 : e'.1 = e.1 := Equiv.apply_symm_apply σ e.1
    have he'P1 : e' ∈ P1 := by
      rcases Finset.mem_union.mp (hC_sub_G he'C) with h | hGsub
      · exact h
      · exfalso
        rcases Finset.mem_biUnion.mp hGsub with ⟨i, _, hi⟩
        have h0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2.1).2
        have hpos : 0 < dOut P1 e.1 := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heP1, rfl⟩⟩
        rw [← he'1] at hpos; omega
    have hdOut_le : dOut P1 e.1 ≤ 1 := by
      by_cases hv : e.1 ∈ V0
      · exact le_of_eq (hP1_on e.1 hv).1
      · exact (hP1_off e.1 hv).1
    have heq : e = e' := Finset.card_le_one.mp hdOut_le _
      (Finset.mem_filter.mpr ⟨heP1, rfl⟩) _ (Finset.mem_filter.mpr ⟨he'P1, he'1⟩)
    rwa [heq]
  exact ⟨C, ⟨hC.1, hC.2.1.trans hG_Av, hC.2.2⟩, (Finset.subset_union_left.trans hP0P1).trans hP1_sub_C⟩

end Core

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.HamiltonClose
