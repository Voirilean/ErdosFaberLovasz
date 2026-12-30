import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardCycleAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.LowerSuperreg
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.Antipodal
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.SwitchAlgebra
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.ReducedWalk
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.HamiltonClose

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Lockstep Two-Path Switching Triples (`EFL_CORE_HARD_CYCLE_ONE`)

Builds self-contained switching triples `(C_sw, C_par0, C_par1)` of arc-disjoint
directed Hamilton cycles in `D_avail` supporting antipodal `C_4`-slot merging
with built-in `K_{3,3} + C_4` parity repair.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.PathSwitch

open scoped BigOperators
open Finset
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Impl.Thm39MergeL45.SuperregMerge
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.Antipodal
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.SwitchAlgebra
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.ReducedWalk
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.HamiltonClose

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Shift cluster index `i : Fin L` forward by `k` steps on `C_L`. -/
def cycShift {L : ℕ} (hL : 0 < L) (i : Fin L) (k : ℕ) : Fin L :=
  ⟨(i.1 + k) % L, Nat.mod_lt _ hL⟩

lemma cycShift_zero {L : ℕ} (hL : 0 < L) (i : Fin L) :
    cycShift hL i 0 = i := by
  apply Fin.ext; simp [cycShift, Nat.mod_eq_of_lt i.2]

lemma cycShift_succ {L : ℕ} (hL : 0 < L) (i : Fin L) (k : ℕ) :
    cycShift hL i (k + 1) = cycSucc hL (cycShift hL i k) := by
  apply Fin.ext; simp only [cycShift, cycSucc, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

lemma cycShift_one {L : ℕ} (hL : 0 < L) (i : Fin L) :
    cycShift hL i 1 = cycSucc hL i := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, cycShift_succ, cycShift_zero]

lemma cycShift_add {L : ℕ} (hL : 0 < L) (i : Fin L) (k1 k2 : ℕ) :
    cycShift hL (cycShift hL i k1) k2 = cycShift hL i (k1 + k2) := by
  apply Fin.ext; simp only [cycShift, Nat.mod_add_mod, Nat.add_assoc]

lemma cycShift_L {L : ℕ} (hL : 0 < L) (i : Fin L) :
    cycShift hL i L = i := by
  apply Fin.ext; simp [cycShift, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

/-- Edge set of a directed vertex list `v_0, v_1, ..., v_k`. -/
def pathEdges (p : List V) : Finset (V × V) :=
  (p.zip p.tail).toFinset

lemma pathEdges_nil : pathEdges ([] : List V) = ∅ := by simp [pathEdges]

lemma pathEdges_singleton (v : V) : pathEdges [v] = ∅ := by simp [pathEdges]

lemma pathEdges_cons_cons (u v : V) (tl : List V) :
    pathEdges (u :: v :: tl) = insert (u, v) (pathEdges (v :: tl)) := by
  simp [pathEdges]

lemma mem_pathEdges_iff (p : List V) (a b : V) :
    (a, b) ∈ pathEdges p ↔
      ∃ (k : ℕ) (hk : k + 1 < p.length), p[k] = a ∧ p[k + 1] = b := by
  induction p with
  | nil => simp [pathEdges]
  | cons x xs ih =>
    cases xs with
    | nil => simp [pathEdges]
    | cons y ys =>
      rw [pathEdges_cons_cons, Finset.mem_insert, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨k, hk, h1, h2⟩)
        · exact ⟨0, by simp, rfl, rfl⟩
        · exact ⟨k + 1, by simpa using Nat.succ_lt_succ hk, h1, h2⟩
      · rintro ⟨k, hk, h1, h2⟩
        cases k with
        | zero => left; exact ⟨h1.symm, h2.symm⟩
        | succ k =>
          right
          exact ⟨k, by simpa using Nat.lt_of_succ_lt_succ hk, h1, h2⟩

lemma pathEdges_subset_mem {p : List V} {a b : V} (h : (a, b) ∈ pathEdges p) :
    a ∈ p ∧ b ∈ p := by
  rcases (mem_pathEdges_iff p a b).mp h with ⟨k, hk, rfl, rfl⟩
  exact ⟨List.getElem_mem (by omega), List.getElem_mem hk⟩

lemma pathEdges_dOut_dIn_le_one {p : List V} (hnd : p.Nodup) :
    ∀ v : V, dOut (pathEdges p) v ≤ 1 ∧ dIn (pathEdges p) v ≤ 1 := by
  intro v
  constructor
  · unfold dOut
    apply Finset.card_le_one.mpr
    intro e1 he1 e2 he2
    rcases Finset.mem_filter.mp he1 with ⟨he1', he1_1⟩
    rcases Finset.mem_filter.mp he2 with ⟨he2', he2_1⟩
    rcases (mem_pathEdges_iff p e1.1 e1.2).mp he1' with ⟨k1, hk1, h1a, h1b⟩
    rcases (mem_pathEdges_iff p e2.1 e2.2).mp he2' with ⟨k2, hk2, h2a, h2b⟩
    have hk_eq : k1 = k2 :=
      (List.Nodup.getElem_inj_iff hnd).mp (h1a.trans ((he1_1.trans he2_1.symm).trans h2a.symm))
    subst hk_eq
    exact Prod.ext (he1_1.trans he2_1.symm) (h1b.symm.trans h2b)
  · unfold dIn
    apply Finset.card_le_one.mpr
    intro e1 he1 e2 he2
    rcases Finset.mem_filter.mp he1 with ⟨he1', he1_2⟩
    rcases Finset.mem_filter.mp he2 with ⟨he2', he2_2⟩
    rcases (mem_pathEdges_iff p e1.1 e1.2).mp he1' with ⟨k1, hk1, h1a, h1b⟩
    rcases (mem_pathEdges_iff p e2.1 e2.2).mp he2' with ⟨k2, hk2, h2a, h2b⟩
    have hk_eq : k1 + 1 = k2 + 1 :=
      (List.Nodup.getElem_inj_iff hnd).mp (h1b.trans ((he1_2.trans he2_2.symm).trans h2b.symm))
    have hk12 : k1 = k2 := by omega
    subst hk12
    exact Prod.ext (h1a.symm.trans h2a) (he1_2.trans he2_2.symm)

lemma noClosedCycle_pathEdges {p : List V} (hnd : p.Nodup) :
    NoClosedCycle (pathEdges p) := by
  intro U hU_ne hU_closed
  have hU_sub : ∀ u ∈ U, u ∈ p := by
    intro u hu
    rcases hU_closed u hu with ⟨v, _, huv⟩
    exact (pathEdges_subset_mem huv).1
  let idxs : Finset ℕ := (Finset.range p.length).filter (fun k =>
    ∃ hk : k < p.length, p[k] ∈ U)
  have hidxs_ne : idxs.Nonempty := by
    rcases hU_ne with ⟨u, hu⟩
    rcases List.mem_iff_getElem.mp (hU_sub u hu) with ⟨k, hk, rfl⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hk, hu⟩⟩
  let km := idxs.max' hidxs_ne
  have hkm_mem : km ∈ idxs := Finset.max'_mem idxs hidxs_ne
  rcases (Finset.mem_filter.mp hkm_mem).2 with ⟨hkm_lt, hkm_U⟩
  rcases hU_closed p[km] hkm_U with ⟨v, hvU, huv⟩
  rcases (mem_pathEdges_iff p p[km] v).mp huv with ⟨k, hk, hka, hkb⟩
  have hk_eq : k = km := (List.Nodup.getElem_inj_iff hnd).mp hka
  subst hk_eq
  have hsucc_mem : km + 1 ∈ idxs := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hk, ?_⟩
    rwa [hkb]
  have hle : km + 1 ≤ km := Finset.le_max' idxs (km + 1) hsucc_mem
  omega

/-- A cyclic path `p` with `p[t] ∈ Vc (cycShift hL j0 t)` hits each cluster `Vc j` at most
`p.length / L + 1` times. -/
lemma cluster_count_of_cyclic_path {L : ℕ} (hL : 0 < L)
    {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (j0 : Fin L) (p : List V)
    (hp_cl : ∀ (t : ℕ) (ht : t < p.length), p[t] ∈ Vc (cycShift hL j0 t))
    (j : Fin L) :
    (p.toFinset ∩ Vc j).card ≤ p.length / L + 1 := by
  let S : Finset ℕ := (Finset.range p.length).filter (fun t => cycShift hL j0 t = j)
  have hsub : p.toFinset ∩ Vc j ⊆ S.biUnion (fun t => if ht : t < p.length then {p[t]'ht} else ∅) := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxp, hxj⟩
    rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hxp) with ⟨t, ht, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨t, ?_, by simp [ht]⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hVc_disj _ _ hne) (hp_cl t ht) hxj
  have hcard1 : (p.toFinset ∩ Vc j).card ≤ S.card := by
    calc (p.toFinset ∩ Vc j).card
      ≤ (S.biUnion (fun t => if ht : t < p.length then {p[t]'ht} else ∅)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ t ∈ S, (if ht : t < p.length then ({p[t]'ht} : Finset V) else ∅).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ S, 1 := Finset.sum_le_sum fun t _ => by split_ifs <;> simp
      _ = S.card := by simp
  have hS_le : S.card ≤ p.length / L + 1 := by
    have hinj : Set.InjOn (fun t => t / L) (S : Set ℕ) := by
      intro t1 ht1 t2 ht2 hdiv
      have h1 := (Finset.mem_filter.mp ht1).2
      have h2 := (Finset.mem_filter.mp ht2).2
      have hmod1 : (j0.1 + t1) % L = (j0.1 + t2) % L := congrArg Fin.val (h1.trans h2.symm)
      have hmod : t1 % L = t2 % L := by
        have ha : (j0.1 % L + t1 % L) % L = (j0.1 % L + t2 % L) % L := by
          simpa [Nat.add_mod] using hmod1
        have hlt1 : t1 % L < L := Nat.mod_lt _ hL
        have hlt2 : t2 % L < L := Nat.mod_lt _ hL
        have hlt0 : j0.1 % L < L := Nat.mod_lt _ hL
        have hmod_sub : ∀ x : ℕ, x < 2 * L → L ≤ x → x % L = x - L := fun x hx hge => by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        by_cases c1 : j0.1 % L + t1 % L < L <;> by_cases c2 : j0.1 % L + t2 % L < L
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at ha; omega
        · rw [Nat.mod_eq_of_lt c1, hmod_sub (j0.1 % L + t2 % L) (by omega) (by omega)] at ha; omega
        · rw [hmod_sub (j0.1 % L + t1 % L) (by omega) (by omega), Nat.mod_eq_of_lt c2] at ha; omega
        · rw [hmod_sub (j0.1 % L + t1 % L) (by omega) (by omega),
              hmod_sub (j0.1 % L + t2 % L) (by omega) (by omega)] at ha; omega
      have hd1 := Nat.div_add_mod t1 L
      have hd2 := Nat.div_add_mod t2 L
      dsimp only at hdiv
      rw [← hd1, ← hd2, hdiv, hmod]
    have himg : S.image (fun t => t / L) ⊆ Finset.range (p.length / L + 1) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
      have hlt : t < p.length := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hlt)))
    calc S.card = (S.image (fun t => t / L)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (p.length / L + 1)).card := Finset.card_le_card himg
      _ = p.length / L + 1 := Finset.card_range _
  exact hcard1.trans hS_le

/-- Balance condition for any `E_pre` whose arcs all go from `Vc i` to `Vc (cycSucc hL i)`. -/
lemma cyclic_balance_of_cluster_arcs {L : ℕ} (hL : 0 < L)
    {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    {E : Finset (V × V)}
    (hE_deg : ∀ v : V, dOut E v ≤ 1 ∧ dIn E v ≤ 1)
    (hE_cyc : ∀ e ∈ E, ∃ i : Fin L, e.1 ∈ Vc i ∧ e.2 ∈ Vc (cycSucc hL i)) :
    ∀ i : Fin L,
      ((Vc i).filter (fun v => dOut E v = 1)).card =
        ((Vc (cycSucc hL i)).filter (fun v => dIn E v = 1)).card := by
  intro i
  set Ei := E.filter (fun e => e.1 ∈ Vc i)
  have h1 : ((Vc i).filter (fun v => dOut E v = 1)).card = Ei.card := by
    symm
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, he1⟩
      refine Finset.mem_filter.mpr ⟨he1, ?_⟩
      have hpos : 0 < dOut E e.1 := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, rfl⟩⟩
      have hle := (hE_deg e.1).1
      dsimp only; omega
    · intro e1 he1 e2 he2 hEq
      have hle := (hE_deg e1.1).1
      exact Finset.card_le_one.mp hle
        e1 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he1).1, rfl⟩)
        e2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he2).1, hEq.symm⟩)
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvVc, hdv⟩
      rcases Finset.card_pos.mp (by omega : 0 < dOut E v) with ⟨e, he⟩
      rcases Finset.mem_filter.mp he with ⟨heE, rfl⟩
      exact ⟨e, Finset.mem_filter.mpr ⟨heE, hvVc⟩, rfl⟩
  have h2 : ((Vc (cycSucc hL i)).filter (fun v => dIn E v = 1)).card = Ei.card := by
    symm
    refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, he1⟩
      rcases hE_cyc e heE with ⟨j, hj1, hj2⟩
      have hij : j = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hVc_disj j i hne) hj1 he1
      subst hij
      refine Finset.mem_filter.mpr ⟨hj2, ?_⟩
      have hpos : 0 < dIn E e.2 := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, rfl⟩⟩
      have hle := (hE_deg e.2).2
      dsimp only; omega
    · intro e1 he1 e2 he2 hEq
      have hle := (hE_deg e1.2).2
      exact Finset.card_le_one.mp hle
        e1 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he1).1, rfl⟩)
        e2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he2).1, hEq.symm⟩)
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvVc, hdv⟩
      rcases Finset.card_pos.mp (by omega : 0 < dIn E v) with ⟨e, he⟩
      rcases Finset.mem_filter.mp he with ⟨heE, rfl⟩
      rcases hE_cyc e heE with ⟨j, hj1, hj2⟩
      have hij : cycSucc hL j = cycSucc hL i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hVc_disj _ _ hne) hj2 hvVc
      have hji : j = i := cycSucc_injective hL hij
      subst hji
      exact ⟨e, Finset.mem_filter.mpr ⟨heE, hj1⟩, rfl⟩
  rw [h1, h2]

/-! ### 1. Deterministic `ε`-regularity path connectors along `C_L` -/

/-- Lower-superregularity of `(Vc i, Vc (cycSucc hL i))` in `D_avail`. -/
lemma pair_lowerSuperreg_avail {L m : ℕ} (hL : 0 < L)
    {α ν τ ε d η : ℝ} (hε : 0 < ε) (hε6 : 6 * ε ≤ 1) (hm : 1 ≤ m)
    (hη : η ≤ ε * ε)
    {D D_avail : Finset (V × V)} (hsub : D_avail ⊆ D)
    {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)}
    (hsetup : IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R)
    (hdiff : ∀ v : V, (dOut (D \ D_avail) v : ℝ) ≤ η * (m : ℝ) ∧
      (dIn (D \ D_avail) v : ℝ) ≤ η * (m : ℝ))
    (i : Fin L) :
    IsLowerSuperregular (6 * ε) d D_avail (Vc i) (Vc (cycSucc hL i)) := by
  have hreg_pair := hsetup.2.2.2.2.2.2.2.2.2.1 (i, cycSucc hL i) (hsetup.2.2.2.2.2.2.2.2.2.2.1 i)
  have hmin_out := hsetup.2.2.2.2.2.2.2.2.2.2.2.1 i
  have hmin_in := hsetup.2.2.2.2.2.2.2.2.2.2.2.2 i
  have hVc_card : ∀ j : Fin L, (Vc j).card = m := hsetup.2.1
  have hA : (Vc i).card = m := hVc_card i
  have hB : (Vc (cycSucc hL i)).card = m := hVc_card (cycSucc hL i)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hε_le1 : ε ≤ 1 := by linarith
  have hε_sq : ε * ε ≤ ε := by nlinarith only [hε, hε_le1]
  have hpair_sdiff : ∀ (X Y : Finset V),
      pairArcCard D X Y ≤ pairArcCard D_avail X Y + pairArcCard (D \ D_avail) X Y := by
    intro X Y; unfold pairArcCard
    have hsubU : (D.filter (fun p => p.1 ∈ X ∧ p.2 ∈ Y)) ⊆
        (D_avail.filter (fun p => p.1 ∈ X ∧ p.2 ∈ Y)) ∪
        ((D \ D_avail).filter (fun p => p.1 ∈ X ∧ p.2 ∈ Y)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpD, hpXY⟩
      by_cases hpA : p ∈ D_avail
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpA, hpXY⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hpD, hpA⟩, hpXY⟩)
    exact (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
  have hrem_le : ∀ (X Y : Finset V),
      (pairArcCard (D \ D_avail) X Y : ℝ) ≤ (X.card : ℝ) * (η * (m : ℝ)) := by
    intro X Y
    have hcard : pairArcCard (D \ D_avail) X Y ≤ ∑ x ∈ X, dOut (D \ D_avail) x := by
      unfold pairArcCard dOut
      have hsubU : (D \ D_avail).filter (fun p => p.1 ∈ X ∧ p.2 ∈ Y) ⊆
          X.biUnion (fun x => (D \ D_avail).filter (fun p => p.1 = x)) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpR, hpX, _⟩
        exact Finset.mem_biUnion.mpr ⟨p.1, hpX, Finset.mem_filter.mpr ⟨hpR, rfl⟩⟩
      exact (Finset.card_le_card hsubU).trans Finset.card_biUnion_le
    calc (pairArcCard (D \ D_avail) X Y : ℝ)
      ≤ ∑ x ∈ X, (dOut (D \ D_avail) x : ℝ) := by exact_mod_cast hcard
      _ ≤ ∑ _x ∈ X, (η * (m : ℝ)) := Finset.sum_le_sum fun x _ => (hdiff x).1
      _ = (X.card : ℝ) * (η * (m : ℝ)) := by simp
  refine ⟨?_, ?_, ?_⟩
  · intro X Y hXA hYB hX hY
    have hX' : ε * ((Vc i).card : ℝ) ≤ (X.card : ℝ) := by
      rw [hA] at hX ⊢; nlinarith only [hX, hε, hm_pos]
    have hY' : ε * ((Vc (cycSucc hL i)).card : ℝ) ≤ (Y.card : ℝ) := by
      rw [hB] at hY ⊢; nlinarith only [hY, hε, hm_pos]
    have hdensD : d - ε ≤ pairDensity D X Y := by
      have h1 := (abs_le.mp (hreg_pair.1 X Y hXA hYB hX' hY')).2
      linarith [hreg_pair.2]
    have hXpos : (0 : ℝ) < (X.card : ℝ) := by rw [hA] at hX; nlinarith only [hX, hε, hm_pos]
    have hYpos : (0 : ℝ) < (Y.card : ℝ) := by rw [hB] at hY; nlinarith only [hY, hε, hm_pos]
    have hden_pos : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) := mul_pos hXpos hYpos
    have hpairD : (d - ε) * ((X.card : ℝ) * (Y.card : ℝ)) ≤ (pairArcCard D X Y : ℝ) := by
      unfold pairDensity at hdensD
      rwa [le_div_iff₀ hden_pos] at hdensD
    have hsubR : (pairArcCard D X Y : ℝ) ≤
        (pairArcCard D_avail X Y : ℝ) + (pairArcCard (D \ D_avail) X Y : ℝ) := by
      exact_mod_cast hpair_sdiff X Y
    have hrem : (pairArcCard (D \ D_avail) X Y : ℝ) ≤ ε * ((X.card : ℝ) * (Y.card : ℝ)) := by
      have h1 := hrem_le X Y
      have h2 : η * (m : ℝ) ≤ ε * (Y.card : ℝ) := by
        rw [hB] at hY
        nlinarith only [hη, hY, hε, hm_pos]
      nlinarith only [h1, h2, hXpos]
    unfold pairDensity
    rw [le_div_iff₀ hden_pos]
    nlinarith only [hpairD, hsubR, hrem, hε, hden_pos]
  · intro a ha
    have h1 := hmin_out a ha
    have h2 : (pairArcCard D {a} (Vc (cycSucc hL i)) : ℝ) ≤
        (pairArcCard D_avail {a} (Vc (cycSucc hL i)) : ℝ) + (pairArcCard (D \ D_avail) {a} (Vc (cycSucc hL i)) : ℝ) := by
      exact_mod_cast hpair_sdiff {a} (Vc (cycSucc hL i))
    have h3 := hrem_le {a} (Vc (cycSucc hL i))
    simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h3
    rw [hB]
    nlinarith only [h1, h2, h3, hη, hε_sq, hε, hm_pos]
  · intro b hb
    have h1 := hmin_in b hb
    have h2 : (pairArcCard D (Vc i) {b} : ℝ) ≤
        (pairArcCard D_avail (Vc i) {b} : ℝ) + (pairArcCard (D \ D_avail) (Vc i) {b} : ℝ) := by
      exact_mod_cast hpair_sdiff (Vc i) {b}
    have h3 : (pairArcCard (D \ D_avail) (Vc i) {b} : ℝ) ≤ η * (m : ℝ) := by
      have hle : pairArcCard (D \ D_avail) (Vc i) {b} ≤ dIn (D \ D_avail) b := by
        unfold pairArcCard dIn
        exact Finset.card_le_card fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_singleton] at hp ⊢
          exact ⟨hp.1, hp.2.2⟩
      exact le_trans (by exact_mod_cast hle) (hdiff b).2
    rw [hA]
    nlinarith only [h1, h2, h3, hη, hε_sq, hε, hm_pos]

/-- Deterministic 3-step `ε`-regularity connector `u → x1 → x2 → target` avoiding `Used`. -/
lemma exists_three_step_path {L m : ℕ} (hL : 0 < L)
    {α ν τ ε d η : ℝ} (hε : 0 < ε) (hd : 0 < d) (hd1 : d < 1) (hεd : 24 * ε ≤ d) (hε6 : 6 * ε ≤ 1)
    (hη : η ≤ ε * ε) (hm : 8 / d ≤ (m : ℝ))
    {D D_avail : Finset (V × V)} (hsub : D_avail ⊆ D)
    {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)}
    (hsetup : IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R)
    (hdiff : ∀ v : V, (dOut (D \ D_avail) v : ℝ) ≤ η * (m : ℝ) ∧
      (dIn (D \ D_avail) v : ℝ) ≤ η * (m : ℝ))
    (Used : Finset V) (hUsed : ∀ j : Fin L, ((Used ∩ Vc j).card : ℝ) ≤ (d / 4) * (m : ℝ))
    (i : Fin L) (u target : V)
    (hu : u ∈ Vc i) (htarget : target ∈ Vc (cycShift hL i 3)) :
    ∃ x1 x2 : V,
      x1 ∈ Vc (cycShift hL i 1) ∧ x1 ∉ Used ∧
      x2 ∈ Vc (cycShift hL i 2) ∧ x2 ∉ Used ∧
      (u, x1) ∈ D_avail ∧ (x1, x2) ∈ D_avail ∧ (x2, target) ∈ D_avail := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by have : 0 < 8 / d := (by positivity); linarith
  have hm1 : 1 ≤ m := by
    have : (8 : ℝ) ≤ 8 / d := by rw [le_div_iff₀ hd]; nlinarith
    exact_mod_cast (show (1 : ℝ) ≤ (m : ℝ) by linarith)
  have hVc_card := hsetup.2.1
  set i1 := cycShift hL i 1
  set i2 := cycShift hL i 2
  set i3 := cycShift hL i 3
  have hi1_eq : i1 = cycSucc hL i := cycShift_one hL i
  have hi2_eq : i2 = cycSucc hL i1 := by
    simp only [i1, i2, show (2 : ℕ) = 1 + 1 from rfl, cycShift_succ]
  have hi3_eq : i3 = cycSucc hL i2 := by
    simp only [i2, i3, show (3 : ℕ) = 2 + 1 from rfl, cycShift_succ]
  have hreg01 := pair_lowerSuperreg_avail hL hε hε6 hm1 hη hsub hsetup hdiff i
  have hreg12 := pair_lowerSuperreg_avail hL hε hε6 hm1 hη hsub hsetup hdiff i1
  have hreg23 := pair_lowerSuperreg_avail hL hε hε6 hm1 hη hsub hsetup hdiff i2
  rw [← hi1_eq] at hreg01
  rw [← hi2_eq] at hreg12
  rw [← hi3_eq] at hreg23
  set X := (Vc i1 \ Used).filter (fun x => (u, x) ∈ D_avail)
  set Y := (Vc i2 \ Used).filter (fun y => (y, target) ∈ D_avail)
  have hX_ge : (d / 2) * (m : ℝ) ≤ (X.card : ℝ) := by
    have hdeg := hreg01.2.1 u hu
    rw [hVc_card i1, pairArcCard_singleton_left] at hdeg
    have hsub_u : (Vc i1).filter (fun x => (u, x) ∈ D_avail) ⊆ X ∪ (Used ∩ Vc i1) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx1, hux⟩
      by_cases hxU : x ∈ Used
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxU, hx1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx1, hxU⟩, hux⟩)
    have hcard_le : ((Vc i1).filter (fun x => (u, x) ∈ D_avail)).card ≤
        X.card + (Used ∩ Vc i1).card :=
      (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    have hcard_r : (((Vc i1).filter (fun x => (u, x) ∈ D_avail)).card : ℝ) ≤
        (X.card : ℝ) + ((Used ∩ Vc i1).card : ℝ) := by exact_mod_cast hcard_le
    have hU1 := hUsed i1
    nlinarith only [hdeg, hcard_r, hU1, hεd, hm_pos]
  have hY_ge : (d / 2) * (m : ℝ) ≤ (Y.card : ℝ) := by
    have hdeg := hreg23.2.2 target htarget
    rw [hVc_card i2, pairArcCard_singleton_right] at hdeg
    have hsub_t : (Vc i2).filter (fun y => (y, target) ∈ D_avail) ⊆ Y ∪ (Used ∩ Vc i2) := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hy2, hyt⟩
      by_cases hyU : y ∈ Used
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hyU, hy2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy2, hyU⟩, hyt⟩)
    have hcard_le : ((Vc i2).filter (fun y => (y, target) ∈ D_avail)).card ≤
        Y.card + (Used ∩ Vc i2).card :=
      (Finset.card_le_card hsub_t).trans (Finset.card_union_le _ _)
    have hcard_r : (((Vc i2).filter (fun y => (y, target) ∈ D_avail)).card : ℝ) ≤
        (Y.card : ℝ) + ((Used ∩ Vc i2).card : ℝ) := by exact_mod_cast hcard_le
    have hU2 := hUsed i2
    nlinarith only [hdeg, hcard_r, hU2, hεd, hm_pos]
  have hX_pos : 0 < X.card := by
    have h1 : (0 : ℝ) < (X.card : ℝ) := by nlinarith only [hX_ge, hd, hm_pos]
    exact_mod_cast h1
  have hY_pos : 0 < Y.card := by
    have h1 : (0 : ℝ) < (Y.card : ℝ) := by nlinarith only [hY_ge, hd, hm_pos]
    exact_mod_cast h1
  rcases exists_arc_of_lowerSuperregular hreg12 (by linarith)
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      (by rw [hVc_card i1]; nlinarith only [hX_ge, hεd, hm_pos])
      (by rw [hVc_card i2]; nlinarith only [hY_ge, hεd, hm_pos])
      hX_pos hY_pos with ⟨x1, hx1, x2, hx2, hx12⟩
  rcases Finset.mem_filter.mp hx1 with ⟨hx1s, hux1⟩
  rcases Finset.mem_sdiff.mp hx1s with ⟨hx1V, hx1U⟩
  rcases Finset.mem_filter.mp hx2 with ⟨hx2s, hx2t⟩
  rcases Finset.mem_sdiff.mp hx2s with ⟨hx2V, hx2U⟩
  exact ⟨x1, x2, hx1V, hx1U, hx2V, hx2U, hux1, hx12, hx2t⟩

/-- Deterministic `k`-step connector (`3 ≤ k ≤ L`) along `C_L` from `u ∈ Vc i` to
`target ∈ Vc (cycShift hL i k)` with internal vertices avoiding `Used`.
Because `k ≤ L`, all `k - 1` internal vertices lie in distinct clusters, so `Used`
only needs `((Used ∩ Vc j).card : ℝ) ≤ (d / 4) * (m : ℝ)` with ZERO `k`-dependence! -/
lemma exists_k_step_mid {L m : ℕ} (hL : 0 < L)
    {α ν τ ε d η : ℝ} (hε : 0 < ε) (hd : 0 < d) (hd1 : d < 1) (hεd : 24 * ε ≤ d) (hε6 : 6 * ε ≤ 1)
    (hη : η ≤ ε * ε) (hm : 8 / d ≤ (m : ℝ))
    {D D_avail : Finset (V × V)} (hsub : D_avail ⊆ D)
    {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)}
    (hsetup : IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R)
    (hdiff : ∀ v : V, (dOut (D \ D_avail) v : ℝ) ≤ η * (m : ℝ) ∧
      (dIn (D \ D_avail) v : ℝ) ≤ η * (m : ℝ))
    (k : ℕ) (hk : 3 ≤ k) (hkL : k ≤ L) :
    ∀ (Used : Finset V) (i : Fin L) (u target : V),
      (∀ j : Fin L, ((Used ∩ Vc j).card : ℝ) ≤ (d / 4) * (m : ℝ)) →
      u ∈ Vc i → target ∈ Vc (cycShift hL i k) →
      ∃ mid : List V,
        mid.length = k - 1 ∧
        mid.Nodup ∧
        (∀ x ∈ mid, x ∉ Used) ∧
        (∀ (t : ℕ) (ht : t < mid.length), mid[t] ∈ Vc (cycShift hL i (t + 1))) ∧
        (∀ e ∈ pathEdges ([u] ++ mid ++ [target]), e ∈ D_avail) := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro Used i u target hUsed hu htarget
    by_cases hk3 : k + 1 = 3
    · have hk2 : k = 2 := by omega
      subst hk2
      rcases exists_three_step_path hL hε hd hd1 hεd hε6 hη hm hsub hsetup hdiff
          Used hUsed i u target hu htarget with
        ⟨x1, x2, hx1V, hx1U, hx2V, hx2U, hux1, hx12, hx2t⟩
      have hne12 : x1 ≠ x2 := by
        intro hEq
        have hdisj := hsetup.2.2.1 (cycShift hL i 1) (cycShift hL i 2) (by
          intro h
          have hR := hsetup.2.2.2.2.2.2.1
          have h12 : cycShift hL i 2 = cycSucc hL (cycShift hL i 1) := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, cycShift_succ]
          exact hR (cycShift hL i 1, cycShift hL i 2)
            (h12 ▸ hsetup.2.2.2.2.2.2.2.2.2.2.1 (cycShift hL i 1)) h)
        exact Finset.disjoint_left.mp hdisj hx1V (hEq ▸ hx2V)
      refine ⟨[x1, x2], rfl, by simp [hne12], ?_, ?_, ?_⟩
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro t ht
        match t with
        | 0 => exact hx1V
        | 1 => exact hx2V
      · intro e he
        simp only [List.cons_append, List.nil_append, pathEdges_cons_cons, pathEdges_singleton,
          Finset.mem_insert, Finset.not_mem_empty, or_false] at he
        rcases he with rfl | rfl | rfl <;> assumption
    · have hk3' : 3 ≤ k := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by have : 0 < 8 / d := (by positivity); linarith
      have hm1 : 1 ≤ m := by
        have : (8 : ℝ) ≤ 8 / d := by rw [le_div_iff₀ hd]; nlinarith
        exact_mod_cast (show (1 : ℝ) ≤ (m : ℝ) by linarith)
      have hreg01 := pair_lowerSuperreg_avail hL hε hε6 hm1 hη hsub hsetup hdiff i
      set i1 := cycShift hL i 1
      have hi1_eq : i1 = cycSucc hL i := cycShift_one hL i
      rw [← hi1_eq] at hreg01
      set X := (Vc i1 \ Used).filter (fun x => (u, x) ∈ D_avail)
      have hX_pos : 0 < X.card := by
        have hdeg := hreg01.2.1 u hu
        rw [hsetup.2.1 i1, pairArcCard_singleton_left] at hdeg
        have hsub_u : (Vc i1).filter (fun x => (u, x) ∈ D_avail) ⊆ X ∪ (Used ∩ Vc i1) := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hx1, hux⟩
          by_cases hxU : x ∈ Used
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxU, hx1⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx1, hxU⟩, hux⟩)
        have hcard_le : ((Vc i1).filter (fun x => (u, x) ∈ D_avail)).card ≤
            X.card + (Used ∩ Vc i1).card :=
          (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
        have hcard_r : (((Vc i1).filter (fun x => (u, x) ∈ D_avail)).card : ℝ) ≤
            (X.card : ℝ) + ((Used ∩ Vc i1).card : ℝ) := by exact_mod_cast hcard_le
        have hU1 := hUsed i1
        have hpos_r : (0 : ℝ) < (X.card : ℝ) := by nlinarith only [hdeg, hcard_r, hU1, hεd, hm_pos, hd]
        exact_mod_cast hpos_r
      rcases Finset.card_pos.mp hX_pos with ⟨x1, hx1⟩
      rcases Finset.mem_filter.mp hx1 with ⟨hx1s, hux1⟩
      rcases Finset.mem_sdiff.mp hx1s with ⟨hx1V, hx1U⟩
      have htarget' : target ∈ Vc (cycShift hL i1 k) := by
        rw [cycShift_add, show 1 + k = k + 1 by omega]; exact htarget
      -- Recurse with the SAME `Used` (since `mid'` only visits clusters `i + 2, ..., i + k`,
      -- all distinct from `i1 = i + 1` because `k + 1 ≤ L`!)
      rcases ih hk3' (by omega) Used i1 x1 target hUsed hx1V htarget' with
        ⟨mid', hlen', hnd', hnotU', hcl', hedg'⟩
      have hx1_not_mid' : x1 ∉ mid' := by
        intro hmem
        rcases List.mem_iff_getElem.mp hmem with ⟨t, ht, ht_eq⟩
        have hcl_t := hcl' t ht
        rw [cycShift_add, ht_eq] at hcl_t
        have hne_cl : cycShift hL i 1 ≠ cycShift hL i (1 + (t + 1)) := by
          intro hEq
          have hv : (i.1 + 1) % L = (i.1 + (1 + (t + 1))) % L := congrArg Fin.val hEq
          have ht_lt : t + 1 < L := by omega
          have h1 : ((i.1 + 1) % L + (t + 1)) % L = (i.1 + 1) % L := by
            rw [Nat.mod_add_mod, show i.1 + 1 + (t + 1) = i.1 + (1 + (t + 1)) by omega, hv]
          have hlt0 : (i.1 + 1) % L < L := Nat.mod_lt _ hL
          by_cases hsum : (i.1 + 1) % L + (t + 1) < L
          · rw [Nat.mod_eq_of_lt hsum] at h1; omega
          · have hge : (i.1 + 1) % L + (t + 1) - L < L := by omega
            have hm : ((i.1 + 1) % L + (t + 1)) % L = (i.1 + 1) % L + (t + 1) - L := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hge]
            rw [hm] at h1; omega
        exact Finset.disjoint_left.mp (hsetup.2.2.1 _ _ hne_cl) hx1V hcl_t
      refine ⟨x1 :: mid', by simp [hlen']; omega, List.nodup_cons.mpr ⟨hx1_not_mid', hnd'⟩, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hx1U
        · exact hnotU' x hx'
      · intro t ht
        cases t with
        | zero => simpa using hx1V
        | succ t =>
          have ht' : t < mid'.length := by simp at ht; omega
          have h1 := hcl' t ht'
          rw [cycShift_add] at h1
          have heq : 1 + (t + 1) = t + 1 + 1 := by omega
          simpa [heq] using h1
      · intro e he
        simp only [List.cons_append, List.nil_append, pathEdges_cons_cons, Finset.mem_insert] at he
        rcases he with rfl | he'
        · exact hux1
        · exact hedg' e (by simpa using he')

/-! ### 2. Deterministic `K_{3,3} ⊔ C_4` gadget in `D_avail` -/

/-- Finds a `K_{3,3}` (`a0, a1, a2 ∈ Vc j`, `b0, b1, b2 ∈ Vc (cycSucc hL j)`) and a
vertex-disjoint `C_4` (`c0, c1 ∈ Vc j`, `d0, d1 ∈ Vc (cycSucc hL j)`) inside `D_avail`
avoiding `Used`. -/
lemma exists_k33_c4_gadget {L m : ℕ} (hL : 0 < L)
    {α ν τ ε d η : ℝ} (hε : 0 < ε) (hd : 0 < d) (hd1 : d < 1) (hε6 : 6 * ε ≤ 1)
    (hε_cube : 24 * ε ≤ d * d * d / 8)
    (hη : η ≤ ε * ε) (hm : 64 / (d * d * d) ≤ (m : ℝ))
    {D D_avail : Finset (V × V)} (hsub : D_avail ⊆ D)
    {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)}
    (hsetup : IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R)
    (hdiff : ∀ v : V, (dOut (D \ D_avail) v : ℝ) ≤ η * (m : ℝ) ∧
      (dIn (D \ D_avail) v : ℝ) ≤ η * (m : ℝ))
    (Used : Finset V) (hUsed : ∀ j : Fin L, ((Used ∩ Vc j).card : ℝ) ≤ (d / 8) * (m : ℝ))
    (j : Fin L) :
    ∃ (a0 a1 a2 c0 c1 b0 b1 b2 d0 d1 : V),
      ({a0, a1, a2, c0, c1} : Finset V) ⊆ Vc j \ Used ∧
      ({b0, b1, b2, d0, d1} : Finset V) ⊆ Vc (cycSucc hL j) \ Used ∧
      ([a0, a1, a2, c0, c1] : List V).Nodup ∧
      ([b0, b1, b2, d0, d1] : List V).Nodup ∧
      (∀ a ∈ ({a0, a1, a2} : Finset V), ∀ b ∈ ({b0, b1, b2} : Finset V), (a, b) ∈ D_avail) ∧
      (∀ c ∈ ({c0, c1} : Finset V), ∀ b ∈ ({d0, d1} : Finset V), (c, b) ∈ D_avail) := by
  have hd3_pos : 0 < d * d * d := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by have : 0 < 64 / (d * d * d) := (by positivity); linarith
  have hm_ge_64 : (64 : ℝ) ≤ (d * d * d) * (m : ℝ) := by
    have := (div_le_iff₀ hd3_pos).mp hm; linarith
  have hm1 : 1 ≤ m := by
    have : d * d * d ≤ 1 := by nlinarith only [hd, hd1]
    exact_mod_cast (show (1 : ℝ) ≤ (m : ℝ) by nlinarith only [hm_ge_64, this, hm_pos])
  have hε_le_d4 : 6 * ε ≤ d / 4 := by
    have : d * d * d ≤ d := by nlinarith only [hd, hd1]
    linarith
  have hε_le_d2_4 : 6 * ε ≤ d * d / 8 := by
    have : d * d * d ≤ d * d := by nlinarith only [hd, hd1]
    linarith
  have hreg := pair_lowerSuperreg_avail hL hε hε6 hm1 hη hsub hsetup hdiff j
  set A := Vc j
  set B := Vc (cycSucc hL j)
  have hA : A.card = m := hsetup.2.1 j
  have hB : B.card = m := hsetup.2.1 (cycSucc hL j)
  set X0 := A \ Used
  set Y0 := B \ Used
  have hX0_ge : (m : ℝ) / 2 ≤ (X0.card : ℝ) := by
    have h1 : A.card ≤ X0.card + (Used ∩ A).card := by
      have hsubA : A ⊆ X0 ∪ (Used ∩ A) := by
        intro x hx; by_cases hxU : x ∈ Used
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxU, hx⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxU⟩)
      exact (Finset.card_le_card hsubA).trans (Finset.card_union_le _ _)
    have h1r : (m : ℝ) ≤ (X0.card : ℝ) + ((Used ∩ A).card : ℝ) := by rw [← hA]; exact_mod_cast h1
    have hU := hUsed j
    nlinarith only [h1r, hU, hd1, hm_pos]
  have hY0_ge_comp : ((B \ Y0).card : ℝ) ≤ (d / 8) * (m : ℝ) := by
    have hsubBY : B \ Y0 ⊆ Used ∩ B := by
      intro y hy; simp only [Y0, Finset.mem_sdiff, not_and, not_not, Finset.mem_inter] at hy ⊢
      exact ⟨hy.2 hy.1, hy.1⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsubBY) (hUsed (cycSucc hL j))
  have hpick : ∀ (X : Finset V) (Y : Finset V),
      X ⊆ A → Y ⊆ B → 6 * ε * (m : ℝ) < (X.card : ℝ) → 6 * ε * (m : ℝ) ≤ (Y.card : ℝ) →
      ∃ x ∈ X, (d / 2) * (Y.card : ℝ) ≤ ((Y.filter (fun y => (x, y) ∈ D_avail)).card : ℝ) := by
    intro X Y hXA hYB hXgt hYge
    have hYpos_r : (0 : ℝ) < (Y.card : ℝ) := by nlinarith only [hYge, hε, hm_pos]
    have hYpos : 0 < Y.card := by exact_mod_cast hYpos_r
    have hbad := regular_bad_out_card_lt_lower (by linarith : 0 < 6 * ε) hreg hXA hYB
      (by rw [hA]; omega) hYpos (by rw [hB]; exact hYge)
    rw [hA] at hbad
    set Bad := X.filter (fun x => ((Y.filter (fun y => (x, y) ∈ D_avail)).card : ℝ) <
      (d - 6 * ε) * (Y.card : ℝ))
    have hgood_pos : 0 < (X \ Bad).card := by
      have hcard : Bad.card < X.card := by
        have : (Bad.card : ℝ) < (X.card : ℝ) := lt_trans hbad hXgt
        exact_mod_cast this
      have := Finset.card_sdiff (show Bad ⊆ X from Finset.filter_subset _ X)
      omega
    rcases Finset.card_pos.mp hgood_pos with ⟨x, hx⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hxX, hxNotBad⟩
    refine ⟨x, hxX, ?_⟩
    have hge : (d - 6 * ε) * (Y.card : ℝ) ≤ ((Y.filter (fun y => (x, y) ∈ D_avail)).card : ℝ) := by
      by_contra hlt; push_neg at hlt
      exact hxNotBad (Finset.mem_filter.mpr ⟨hxX, hlt⟩)
    nlinarith only [hge, hε_le_d4, hYpos_r]
  have hX0_pos : 0 < X0.card := by
    have : (0 : ℝ) < (X0.card : ℝ) := by linarith
    exact_mod_cast this
  rcases Finset.card_pos.mp hX0_pos with ⟨a0, ha0⟩
  set Y1 := Y0.filter (fun y => (a0, y) ∈ D_avail)
  have hY1_ge : (d / 2) * (m : ℝ) ≤ (Y1.card : ℝ) := by
    have hdeg := hreg.2.1 a0 (Finset.mem_sdiff.mp ha0).1
    rw [hB, pairArcCard_singleton_left] at hdeg
    have hsub1 : B.filter (fun y => (a0, y) ∈ D_avail) ⊆ Y1 ∪ (B \ Y0) := by
      intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyB, hay⟩
      by_cases hy0 : y ∈ Y0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy0, hay⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyB, hy0⟩)
    have hle : (B.filter (fun y => (a0, y) ∈ D_avail)).card ≤ Y1.card + (B \ Y0).card :=
      (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
    have hler : ((B.filter (fun y => (a0, y) ∈ D_avail)).card : ℝ) ≤ (Y1.card : ℝ) + ((B \ Y0).card : ℝ) := by
      exact_mod_cast hle
    nlinarith only [hdeg, hler, hY0_ge_comp, hε_le_d4, hm_pos]
  have hX1_gt : 6 * ε * (m : ℝ) < ((X0.erase a0).card : ℝ) := by
    have hc : (X0.erase a0).card + 1 = X0.card := Finset.card_erase_add_one ha0
    have hcr : ((X0.erase a0).card : ℝ) + 1 = (X0.card : ℝ) := by exact_mod_cast hc
    have hm_big : (8 : ℝ) ≤ (m : ℝ) := by
      have : d * d * d ≤ 1 := by nlinarith only [hd, hd1]
      nlinarith only [hm_ge_64, this, hm_pos]
    nlinarith only [hX0_ge, hcr, hε_le_d4, hd1, hm_big]
  rcases hpick (X0.erase a0) Y1
      ((Finset.erase_subset _ _).trans Finset.sdiff_subset)
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      hX1_gt (by nlinarith only [hY1_ge, hε_le_d4, hm_pos]) with ⟨a1, ha1, hY2_ge⟩
  set Y2 := Y1.filter (fun y => (a1, y) ∈ D_avail)
  have hY2_ge' : (d * d / 4) * (m : ℝ) ≤ (Y2.card : ℝ) := by nlinarith only [hY2_ge, hY1_ge, hd]
  have hX2_gt : 6 * ε * (m : ℝ) < (((X0.erase a0).erase a1).card : ℝ) := by
    have hc1 : (X0.erase a0).card + 1 = X0.card := Finset.card_erase_add_one ha0
    have hc2 : ((X0.erase a0).erase a1).card + 1 = (X0.erase a0).card := Finset.card_erase_add_one ha1
    have hcr : (((X0.erase a0).erase a1).card : ℝ) + 2 = (X0.card : ℝ) := by
      have : ((X0.erase a0).erase a1).card + 2 = X0.card := by omega
      exact_mod_cast this
    have hm_big : (8 : ℝ) ≤ (m : ℝ) := by
      have : d * d * d ≤ 1 := by nlinarith only [hd, hd1]
      nlinarith only [hm_ge_64, this, hm_pos]
    nlinarith only [hX0_ge, hcr, hε_le_d4, hd1, hm_big]
  rcases hpick ((X0.erase a0).erase a1) Y2
      ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans Finset.sdiff_subset))
      ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset))
      hX2_gt (by nlinarith only [hY2_ge', hε_le_d2_4, hm_pos]) with ⟨a2, ha2, hY3_ge⟩
  set Y3 := Y2.filter (fun y => (a2, y) ∈ D_avail)
  have hY3_ge3 : 3 ≤ Y3.card := by
    have h1 : (d * d * d / 8) * (m : ℝ) ≤ (Y3.card : ℝ) := by nlinarith only [hY3_ge, hY2_ge', hd]
    have h2 : (3 : ℝ) ≤ (Y3.card : ℝ) := by linarith
    exact_mod_cast h2
  rcases Finset.card_pos.mp (by omega : 0 < Y3.card) with ⟨b0, hb0⟩
  rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb0]; omega : 0 < (Y3.erase b0).card) with ⟨b1, hb1⟩
  rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb1, Finset.card_erase_of_mem hb0]; omega :
    0 < ((Y3.erase b0).erase b1).card) with ⟨b2, hb2⟩
  set Xc := X0 \ {a0, a1, a2}
  set Yc := Y0 \ {b0, b1, b2}
  have hXc_ge : (m : ℝ) / 2 - 3 ≤ (Xc.card : ℝ) := by
    have h1 : X0.card ≤ Xc.card + 3 := by
      have hsubX : X0 ⊆ Xc ∪ {a0, a1, a2} := by
        intro x hx; by_cases hx' : x ∈ ({a0, a1, a2} : Finset V)
        · exact Finset.mem_union_right _ hx'
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
      have h3 : ({a0, a1, a2} : Finset V).card ≤ 3 := by
        calc ({a0, a1, a2} : Finset V).card ≤ ({a1, a2} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({a2} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
      exact (Finset.card_le_card hsubX).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left h3 _))
    have h1r : (X0.card : ℝ) ≤ (Xc.card : ℝ) + 3 := by exact_mod_cast h1
    linarith
  have hXc_pos : 0 < Xc.card := by
    have hm_big : (64 : ℝ) ≤ (m : ℝ) := by
      have : d * d * d ≤ 1 := by nlinarith only [hd, hd1]
      nlinarith only [hm_ge_64, this, hm_pos]
    have : (0 : ℝ) < (Xc.card : ℝ) := by linarith
    exact_mod_cast this
  rcases Finset.card_pos.mp hXc_pos with ⟨c0, hc0⟩
  set Yc1 := Yc.filter (fun y => (c0, y) ∈ D_avail)
  have hYc1_ge : (d / 2) * (m : ℝ) ≤ (Yc1.card : ℝ) := by
    have hdeg := hreg.2.1 c0 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hc0).1).1
    rw [hB, pairArcCard_singleton_left] at hdeg
    have hsub1 : B.filter (fun y => (c0, y) ∈ D_avail) ⊆ Yc1 ∪ (B \ Y0) ∪ {b0, b1, b2} := by
      intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyB, hcy⟩
      by_cases hyb : y ∈ ({b0, b1, b2} : Finset V)
      · exact Finset.mem_union_right _ hyb
      · apply Finset.mem_union_left
        by_cases hy0 : y ∈ Y0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy0, hyb⟩, hcy⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyB, hy0⟩)
    have h3 : ({b0, b1, b2} : Finset V).card ≤ 3 := by
      calc ({b0, b1, b2} : Finset V).card ≤ ({b1, b2} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({b2} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    have hle : (B.filter (fun y => (c0, y) ∈ D_avail)).card ≤ Yc1.card + (B \ Y0).card + 3 :=
      (Finset.card_le_card hsub1).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_union_le _ _) h3))
    have hler : ((B.filter (fun y => (c0, y) ∈ D_avail)).card : ℝ) ≤
        (Yc1.card : ℝ) + ((B \ Y0).card : ℝ) + 3 := by exact_mod_cast hle
    have hdm : (64 : ℝ) ≤ d * (m : ℝ) := by
      have : d * d * d ≤ d := by nlinarith only [hd, hd1]
      nlinarith only [hm_ge_64, this, hm_pos]
    nlinarith only [hdeg, hler, hY0_ge_comp, hε_le_d4, hm_pos, hdm]
  have hXc1_gt : 6 * ε * (m : ℝ) < ((Xc.erase c0).card : ℝ) := by
    have hc : (Xc.erase c0).card + 1 = Xc.card := Finset.card_erase_add_one hc0
    have hcr : ((Xc.erase c0).card : ℝ) + 1 = (Xc.card : ℝ) := by exact_mod_cast hc
    have hm_big : (64 : ℝ) ≤ (m : ℝ) := by
      have : d * d * d ≤ 1 := by nlinarith only [hd, hd1]
      nlinarith only [hm_ge_64, this, hm_pos]
    nlinarith only [hXc_ge, hcr, hε_le_d4, hd1, hm_big]
  rcases hpick (Xc.erase c0) Yc1
      ((Finset.erase_subset _ _).trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
      ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
      hXc1_gt (by nlinarith only [hYc1_ge, hε_le_d4, hm_pos]) with ⟨c1, hc1, hYc2_ge⟩
  set Yc2 := Yc1.filter (fun y => (c1, y) ∈ D_avail)
  have hYc2_ge2 : 2 ≤ Yc2.card := by
    have h1 : (d * d / 4) * (m : ℝ) ≤ (Yc2.card : ℝ) := by nlinarith only [hYc2_ge, hYc1_ge, hd]
    have h2 : (64 : ℝ) ≤ d * d * (m : ℝ) := by
      have : d * d * d ≤ d * d := by nlinarith only [hd, hd1]
      nlinarith only [hm_ge_64, this, hm_pos]
    have h3 : (2 : ℝ) ≤ (Yc2.card : ℝ) := by linarith
    exact_mod_cast h3
  rcases Finset.card_pos.mp (by omega : 0 < Yc2.card) with ⟨d0, hd0⟩
  rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hd0]; omega : 0 < (Yc2.erase d0).card) with ⟨d1, hd1_mem⟩
  have ha1_ne0 : a1 ≠ a0 := (Finset.mem_erase.mp ha1).1
  have ha1_X0 : a1 ∈ X0 := (Finset.mem_erase.mp ha1).2
  have ha2_ne1 : a2 ≠ a1 := (Finset.mem_erase.mp ha2).1
  have ha2_ne0 : a2 ≠ a0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha2).2).1
  have ha2_X0 : a2 ∈ X0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha2).2).2
  have hc0_X0 : c0 ∈ X0 := (Finset.mem_sdiff.mp hc0).1
  have hc0_notA : c0 ∉ ({a0, a1, a2} : Finset V) := (Finset.mem_sdiff.mp hc0).2
  have hc1_ne0 : c1 ≠ c0 := (Finset.mem_erase.mp hc1).1
  have hc1_X0 : c1 ∈ X0 := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hc1).2).1
  have hc1_notA : c1 ∉ ({a0, a1, a2} : Finset V) := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hc1).2).2
  have hb1_ne0 : b1 ≠ b0 := (Finset.mem_erase.mp hb1).1
  have hb1_Y3 : b1 ∈ Y3 := (Finset.mem_erase.mp hb1).2
  have hb2_ne1 : b2 ≠ b1 := (Finset.mem_erase.mp hb2).1
  have hb2_ne0 : b2 ≠ b0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb2).2).1
  have hb2_Y3 : b2 ∈ Y3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb2).2).2
  have hd1_ne0 : d1 ≠ d0 := (Finset.mem_erase.mp hd1_mem).1
  have hd1_Yc2 : d1 ∈ Yc2 := (Finset.mem_erase.mp hd1_mem).2
  have hY3_sub : ∀ y ∈ Y3, y ∈ Y0 ∧ (a0, y) ∈ D_avail ∧ (a1, y) ∈ D_avail ∧ (a2, y) ∈ D_avail := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hy2, h2⟩
    rcases Finset.mem_filter.mp hy2 with ⟨hy1, h1⟩
    rcases Finset.mem_filter.mp hy1 with ⟨hy0, h0⟩
    exact ⟨hy0, h0, h1, h2⟩
  have hYc2_sub : ∀ y ∈ Yc2, y ∈ Y0 ∧ y ∉ ({b0, b1, b2} : Finset V) ∧ (c0, y) ∈ D_avail ∧ (c1, y) ∈ D_avail := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hy1, h1⟩
    rcases Finset.mem_filter.mp hy1 with ⟨hyc, h0⟩
    rcases Finset.mem_sdiff.mp hyc with ⟨hy0, hnb⟩
    exact ⟨hy0, hnb, h0, h1⟩
  refine ⟨a0, a1, a2, c0, c1, b0, b1, b2, d0, d1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact (hY3_sub _ hb0).1
    · exact (hY3_sub _ hb1_Y3).1
    · exact (hY3_sub _ hb2_Y3).1
    · exact (hYc2_sub _ hd0).1
    · exact (hYc2_sub _ hd1_Yc2).1
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc0_notA hc1_notA
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    exact ⟨⟨ha1_ne0.symm, ha2_ne0.symm, Ne.symm hc0_notA.1, Ne.symm hc1_notA.1⟩,
      ⟨ha2_ne1.symm, Ne.symm hc0_notA.2.1, Ne.symm hc1_notA.2.1⟩,
      ⟨Ne.symm hc0_notA.2.2, Ne.symm hc1_notA.2.2⟩, ⟨hc1_ne0.symm, not_false⟩⟩
  · have hd0_notB := (hYc2_sub d0 hd0).2.1
    have hd1_notB := (hYc2_sub d1 hd1_Yc2).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd0_notB hd1_notB
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    exact ⟨⟨hb1_ne0.symm, hb2_ne0.symm, Ne.symm hd0_notB.1, Ne.symm hd1_notB.1⟩,
      ⟨hb2_ne1.symm, Ne.symm hd0_notB.2.1, Ne.symm hd1_notB.2.1⟩,
      ⟨Ne.symm hd0_notB.2.2, Ne.symm hd1_notB.2.2⟩, ⟨hd1_ne0.symm, not_false⟩⟩
  · intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases hb with rfl | rfl | rfl
    · rcases ha with rfl | rfl | rfl
      · exact (hY3_sub _ hb0).2.1
      · exact (hY3_sub _ hb0).2.2.1
      · exact (hY3_sub _ hb0).2.2.2
    · rcases ha with rfl | rfl | rfl
      · exact (hY3_sub _ hb1_Y3).2.1
      · exact (hY3_sub _ hb1_Y3).2.2.1
      · exact (hY3_sub _ hb1_Y3).2.2.2
    · rcases ha with rfl | rfl | rfl
      · exact (hY3_sub _ hb2_Y3).2.1
      · exact (hY3_sub _ hb2_Y3).2.2.1
      · exact (hY3_sub _ hb2_Y3).2.2.2
  · intro c hc b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hb
    rcases hb with rfl | rfl
    · rcases hc with rfl | rfl
      · exact (hYc2_sub _ hd0).2.2.1
      · exact (hYc2_sub _ hd0).2.2.2
    · rcases hc with rfl | rfl
      · exact (hYc2_sub _ hd1_Yc2).2.2.1
      · exact (hYc2_sub _ hd1_Yc2).2.2.2

/-! ### 3. Lockstep two-path antipodal index extraction -/

lemma lockstep_antipodal_indices {D C : Finset (V × V)}
    (hC : IsDirHamiltonCycle D C)
    (p1 p2 : List V) (hnd1 : p1.Nodup) (hnd2 : p2.Nodup)
    (hdisj : ∀ x ∈ p1, x ∉ p2)
    (hlen_eq : p1.length = p2.length) (hlen_ge : 2 ≤ p1.length)
    (hp1_sub : pathEdges p1 ⊆ C) (hp2_sub : pathEdges p2 ⊆ C) :
    ∃ (hn : 0 < Fintype.card V) (q : ℕ) (h2q : 2 * q ≤ Fintype.card V)
      (f : Fin (Fintype.card V) ≃ V) (hq_ge : p1.length ≤ q),
      C = permGraph (f.permCongr (stdCycle (Fintype.card V) hn)) ∧
      ((∀ (t : ℕ) (ht : t < p1.length),
          f ⟨t, by omega⟩ = p1[t] ∧ f ⟨t + q, by omega⟩ = p2[t]'(by omega)) ∨
       (∀ (t : ℕ) (ht : t < p1.length),
          f ⟨t, by omega⟩ = p2[t]'(by omega) ∧ f ⟨t + q, by omega⟩ = p1[t])) := by
  set n := Fintype.card V with hn_def
  have hn : 0 < n := by have := hC.1; omega
  rcases hC.2.2 with ⟨g, hCg⟩
  have hg_mem : ∀ a b : V, (a, b) ∈ C ↔ g ⟨((g.symm a).1 + 1) % n, Nat.mod_lt _ hn⟩ = b := by
    intro a b
    rw [hCg, Finset.mem_image]
    constructor
    · rintro ⟨i, _, hi⟩
      unfold dirCycleEdge at hi
      rcases Prod.mk.inj hi with ⟨rfl, rfl⟩
      simp [hn_def, Equiv.symm_apply_apply]
    · intro h
      refine ⟨g.symm a, Finset.mem_univ _, ?_⟩
      unfold dirCycleEdge
      exact Prod.ext (Equiv.apply_symm_apply g a) h
  have hpath_g : ∀ (p : List V) (hp_sub : pathEdges p ⊆ C) (hp_pos : 0 < p.length)
      (t : ℕ) (ht : t < p.length),
      g ⟨((g.symm (p[0]'hp_pos)).1 + t) % n, Nat.mod_lt _ hn⟩ = p[t]'ht := by
    intro p hp_sub hp_pos t
    induction t with
    | zero =>
      intro _
      have hlt : (g.symm (p[0]'hp_pos)).1 < n := (g.symm _).2
      simp [Nat.mod_eq_of_lt hlt, Equiv.apply_symm_apply]
    | succ t ih =>
      intro ht
      have ht0 : t < p.length := by omega
      have hedge : (p[t]'ht0, p[t + 1]'ht) ∈ pathEdges p :=
        (mem_pathEdges_iff p _ _).mpr ⟨t, ht, rfl, rfl⟩
      have hC_e := (hg_mem _ _).mp (hp_sub hedge)
      rw [← ih ht0, Equiv.symm_apply_apply] at hC_e
      simpa only [Nat.mod_add_mod, Nat.add_assoc] using hC_e
  have hp1_pos : 0 < p1.length := by omega
  have hp2_pos : 0 < p2.length := by omega
  set i1 := (g.symm (p1[0]'hp1_pos)).1
  set i2 := (g.symm (p2[0]'hp2_pos)).1
  set d12 := (i2 + n - i1) % n
  have hi1_lt : i1 < n := (g.symm _).2
  have hi2_lt : i2 < n := (g.symm _).2
  have hd12_lt : d12 < n := Nat.mod_lt _ hn
  have hd12_ge : p1.length ≤ d12 := by
    by_contra hlt; push_neg at hlt
    have h1 := hpath_g p1 hp1_sub hp1_pos d12 hlt
    have hmod : (i1 + d12) % n = i2 := by
      have : (i1 + ((i2 + n - i1) % n)) % n = (i1 + (i2 + n - i1)) % n := Nat.add_mod_mod _ _ _
      rw [this, show i1 + (i2 + n - i1) = i2 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi2_lt]
    have h2 : g ⟨(i1 + d12) % n, Nat.mod_lt _ hn⟩ = p2[0]'hp2_pos := by
      have : (⟨(i1 + d12) % n, Nat.mod_lt _ hn⟩ : Fin n) = g.symm (p2[0]'hp2_pos) :=
        Fin.ext hmod
      rw [this, Equiv.apply_symm_apply]
    exact hdisj (p1[d12]'hlt) (List.getElem_mem hlt) (by rw [← h1, h2]; exact List.getElem_mem hp2_pos)
  have hd21_ge : p1.length ≤ n - d12 := by
    by_contra hlt; push_neg at hlt
    have hlt2 : n - d12 < p2.length := by omega
    have h1 := hpath_g p2 hp2_sub hp2_pos (n - d12) hlt2
    have hmod : (i2 + (n - d12)) % n = i1 := by
      have h1' : (i1 + d12) % n = i2 := by
        have : (i1 + ((i2 + n - i1) % n)) % n = (i1 + (i2 + n - i1)) % n := Nat.add_mod_mod _ _ _
        rw [this, show i1 + (i2 + n - i1) = i2 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi2_lt]
      have h2' : (i2 + (n - d12)) % n = ((i1 + d12) + (n - d12)) % n := by
        rw [← h1', Nat.mod_add_mod]
      rw [h2', show i1 + d12 + (n - d12) = i1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi1_lt]
    have h2 : g ⟨(i2 + (n - d12)) % n, Nat.mod_lt _ hn⟩ = p1[0]'hp1_pos := by
      have : (⟨(i2 + (n - d12)) % n, Nat.mod_lt _ hn⟩ : Fin n) = g.symm (p1[0]'hp1_pos) :=
        Fin.ext hmod
      rw [this, Equiv.apply_symm_apply]
    exact hdisj (p1[0]'hp1_pos) (List.getElem_mem hp1_pos) (by rw [← h2, h1]; exact List.getElem_mem hlt2)
  have hshift : ∀ s : ℕ, ∃ f : Fin n ≃ V,
      (∀ k : Fin n, f k = g ⟨(s + k.1) % n, Nat.mod_lt _ hn⟩) ∧
      C = permGraph (f.permCongr (stdCycle n hn)) := by
    intro s
    let sh : Fin n ≃ Fin n :=
      { toFun := fun k => ⟨(s + k.1) % n, Nat.mod_lt _ hn⟩
        invFun := fun k => ⟨(k.1 + n - s % n) % n, Nat.mod_lt _ hn⟩
        left_inv := fun k => by
          apply Fin.ext
          dsimp only
          have hs : s % n < n := Nat.mod_lt _ hn
          have h1 : (s + k.1) % n = (s % n + k.1) % n := by rw [Nat.mod_add_mod]
          rw [h1]
          by_cases hlt : s % n + k.1 < n
          · rw [Nat.mod_eq_of_lt hlt, show s % n + k.1 + n - s % n = k.1 + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
          · have hge : s % n + k.1 - n < n := by omega
            have hmod : (s % n + k.1) % n = s % n + k.1 - n := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hge]
            rw [hmod, show s % n + k.1 - n + n - s % n = k.1 by omega, Nat.mod_eq_of_lt k.2]
        right_inv := fun k => by
          apply Fin.ext
          dsimp only
          have hs : s % n < n := Nat.mod_lt _ hn
          have hs_le : s % n ≤ s := Nat.mod_le s n
          rw [Nat.add_mod_mod, show s + (k.1 + n - s % n) = (s - s % n) + k.1 + n by omega]
          have hdvd : n ∣ (s - s % n) := by
            have := Nat.div_add_mod s n
            exact ⟨s / n, by omega⟩
          rcases hdvd with ⟨q, hq⟩
          rw [hq, show n * q + k.1 + n = k.1 + n * (q + 1) by ring, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt k.2] }
    let f : Fin n ≃ V := sh.trans g
    refine ⟨f, fun k => rfl, ?_⟩
    ext ⟨a, b⟩
    rw [mem_permGraph, hg_mem]
    have hstep : ∀ k : Fin n, f (stdCycle n hn k) = g ⟨((g.symm (f k)).1 + 1) % n, Nat.mod_lt _ hn⟩ := by
      intro k
      simp only [f, sh, Equiv.trans_apply, stdCycle, Equiv.coe_fn_mk]
      have hgg : g.symm (g ⟨(s + k.1) % n, Nat.mod_lt _ hn⟩) = ⟨(s + k.1) % n, Nat.mod_lt _ hn⟩ :=
        Equiv.symm_apply_apply g _
      congr 1; apply Fin.ext
      dsimp only; rw [hgg]; dsimp only
      simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
    constructor
    · intro hab
      have := hstep (f.symm a)
      rw [Equiv.apply_symm_apply] at this
      rw [Equiv.permCongr_apply, this, hab]
    · intro h
      have := hstep (f.symm a)
      rw [Equiv.apply_symm_apply] at this
      rw [Equiv.permCongr_apply] at h
      exact this.symm.trans h
  by_cases hle : 2 * d12 ≤ n
  · rcases hshift i1 with ⟨f, hf_eq, hf_C⟩
    refine ⟨hn, d12, hle, f, hd12_ge, hf_C, Or.inl ?_⟩
    intro t ht
    constructor
    · rw [hf_eq]; exact hpath_g p1 hp1_sub hp1_pos t ht
    · rw [hf_eq]
      have hmod : (i1 + (t + d12)) % n = (i2 + t) % n := by
        have h1' : (i1 + d12) % n = i2 := by
          have : (i1 + ((i2 + n - i1) % n)) % n = (i1 + (i2 + n - i1)) % n := Nat.add_mod_mod _ _ _
          rw [this, show i1 + (i2 + n - i1) = i2 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi2_lt]
        rw [show i1 + (t + d12) = (i1 + d12) + t by omega, ← Nat.mod_add_mod, h1']
      have hfin : (⟨(i1 + (t + d12)) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          ⟨(i2 + t) % n, Nat.mod_lt _ hn⟩ := Fin.ext hmod
      rw [hfin]
      exact hpath_g p2 hp2_sub hp2_pos t (by omega)
  · rcases hshift i2 with ⟨f, hf_eq, hf_C⟩
    refine ⟨hn, n - d12, by omega, f, hd21_ge, hf_C, Or.inr ?_⟩
    intro t ht
    constructor
    · rw [hf_eq]; exact hpath_g p2 hp2_sub hp2_pos t (by omega)
    · rw [hf_eq]
      have hmod : (i2 + (t + (n - d12))) % n = (i1 + t) % n := by
        have h1' : (i1 + d12) % n = i2 := by
          have : (i1 + ((i2 + n - i1) % n)) % n = (i1 + (i2 + n - i1)) % n := Nat.add_mod_mod _ _ _
          rw [this, show i1 + (i2 + n - i1) = i2 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi2_lt]
        have h2' : (i2 + (n - d12)) % n = i1 := by
          rw [← h1', Nat.mod_add_mod, show i1 + d12 + (n - d12) = i1 + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi1_lt]
        rw [show i2 + (t + (n - d12)) = (i2 + (n - d12)) + t by omega, ← Nat.mod_add_mod, h2']
      have hfin : (⟨(i2 + (t + (n - d12))) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          ⟨(i1 + t) % n, Nat.mod_lt _ hn⟩ := Fin.ext hmod
      rw [hfin]
      exact hpath_g p1 hp1_sub hp1_pos t ht

/-! ### 4. Lockstep Slot Threading with `O(B)` Per-Cluster Budget -/

/-- A single `C_4`-slot between clusters `cl` and `cycSucc hL cl`:
`σ` carries `(a, b)` and `(a', b')`, while `H_sw` carries `(a, b')` and `(a', b)`. -/
structure C4Slot (V : Type) (L : ℕ) where
  cl : Fin L
  a : V
  a' : V
  b : V
  b' : V

/-- The 4 vertices of a `C_4`-slot. -/
def C4Slot.verts {L : ℕ} (s : C4Slot V L) : Finset V :=
  {s.a, s.a', s.b, s.b'}

/-- Cyclic forward distance in `[1, L]` from `i` to `j` on `C_L`. -/
def cycDistPos {L : ℕ} (hL : 0 < L) (i j : Fin L) : ℕ :=
  if i = j then L else (j.1 + L - i.1) % L

lemma cycShift_cycDistPos {L : ℕ} (hL : 0 < L) (i j : Fin L) :
    cycShift hL i (cycDistPos hL i j) = j := by
  unfold cycDistPos
  split_ifs with h
  · subst h; exact cycShift_L hL i
  · apply Fin.ext
    simp only [cycShift, Nat.add_mod_mod]
    have hi : i.1 < L := i.2
    have hj : j.1 < L := j.2
    rw [show i.1 + (j.1 + L - i.1) = j.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Total cyclic step length of a slot sequence starting from `j0`. -/
def totalSlotSpan {L : ℕ} (hL : 0 < L) (j0 : Fin L) : List (C4Slot V L) → ℕ
  | [] => 2
  | s :: ss => cycDistPos hL j0 s.cl + totalSlotSpan hL s.cl ss

lemma mem_foldr_verts {L : ℕ} (ls : List (C4Slot V L)) (x : V) :
    x ∈ ls.foldr (fun s acc => s.verts ∪ acc) ∅ ↔ ∃ s ∈ ls, x ∈ s.verts := by
  induction ls with
  | nil => simp
  | cons s ss ih => simp [ih]

lemma totalSlotSpan_append_one {L : ℕ} (hL : 0 < L) (j0 : Fin L) (ls : List (C4Slot V L))
    (s : C4Slot V L) :
    totalSlotSpan hL j0 (ls ++ [s]) =
      totalSlotSpan hL j0 ls + cycDistPos hL (ls.getLast?.map C4Slot.cl |>.getD j0) s.cl := by
  induction ls generalizing j0 with
  | nil => simp [totalSlotSpan]; omega
  | cons x xs ih =>
    simp only [List.cons_append, totalSlotSpan]
    rw [ih x.cl]
    cases xs with
    | nil => simp; omega
    | cons y ys =>
      have hgl : (y :: ys).getLast? = some ((y :: ys).getLast (List.cons_ne_nil y ys)) :=
        List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil y ys)
      have hgl2 : (x :: y :: ys).getLast? = some ((y :: ys).getLast (List.cons_ne_nil y ys)) := by
        rw [List.getLast?_cons_cons, hgl]
      rw [hgl, hgl2]; simp; omega

private lemma append_mid_pair_mem_Vc {V : Type*} {L : ℕ} {hL : 0 < L}
    {Vc : Fin L → Finset V} {j0 : Fin L} {p mid : List V} {x y : V}
    {prev_cl target_cl : Fin L} {k : ℕ}
    (hp_cl : ∀ (t : ℕ) (ht : t < p.length), p[t] ∈ Vc (cycShift hL j0 t))
    (hlast_cl : cycShift hL j0 (p.length - 1) = cycSucc hL prev_cl)
    (hshift_eq : cycShift hL (cycSucc hL prev_cl) k = target_cl)
    (hlen_p : 1 ≤ p.length)
    (hlen_m : mid.length = k - 1)
    (hk_ge : 1 ≤ k)
    (hcl_m : ∀ (u : ℕ) (hu : u < mid.length), mid[u] ∈ Vc (cycShift hL (cycSucc hL prev_cl) (u + 1)))
    (hx : x ∈ Vc target_cl)
    (hy : y ∈ Vc (cycSucc hL target_cl)) :
    ∀ (t : ℕ) (ht : t < (p ++ mid ++ [x, y]).length),
      (p ++ mid ++ [x, y])[t] ∈ Vc (cycShift hL j0 t) := by
  intro t ht
  have hlpm : (p ++ mid).length = p.length + mid.length := List.length_append p mid
  have hltot : (p ++ mid ++ [x, y]).length = p.length + mid.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  by_cases h1 : t < p.length
  · rw [List.getElem_append_left (by omega : t < (p ++ mid).length),
        List.getElem_append_left h1]
    exact hp_cl t h1
  · by_cases h2 : t < p.length + mid.length
    · rw [List.getElem_append_left (by omega : t < (p ++ mid).length),
          List.getElem_append_right (by omega : p.length ≤ t)]
      have hm_cl := hcl_m (t - p.length) (by omega)
      rw [← hlast_cl, cycShift_add, show p.length - 1 + (t - p.length + 1) = t by omega] at hm_cl
      exact hm_cl
    · by_cases h3 : t = p.length + mid.length
      · subst h3
        rw [List.getElem_append_right (by omega : (p ++ mid).length ≤ p.length + mid.length)]
        have h0 : p.length + mid.length - (p ++ mid).length = 0 := by omega
        simp only [h0, List.getElem_cons_zero]
        have hcl_eq : cycShift hL j0 (p.length + mid.length) = target_cl := by
          rw [← hshift_eq, ← hlast_cl, cycShift_add,
              show p.length - 1 + k = p.length + mid.length by omega]
        rwa [hcl_eq]
      · have h4 : t = p.length + mid.length + 1 := by omega
        subst h4
        rw [List.getElem_append_right (by omega : (p ++ mid).length ≤ p.length + mid.length + 1)]
        have h1' : p.length + mid.length + 1 - (p ++ mid).length = 1 := by omega
        simp only [h1', List.getElem_cons_succ, List.getElem_cons_zero]
        have hcl_eq : cycShift hL j0 (p.length + mid.length + 1) = cycSucc hL target_cl := by
          rw [cycShift_succ, ← hshift_eq, ← hlast_cl, cycShift_add,
              show p.length - 1 + k = p.length + mid.length by omega]
        rwa [hcl_eq]

private lemma pathEdges_append_mid_pair {V : Type} [Fintype V] [DecidableEq V]
    (q mid : List V) (a b : V) (hq : 0 < q.length) :
    pathEdges (q ++ mid ++ [a, b]) ⊆
      pathEdges q ∪ pathEdges ([q[q.length - 1]'(by omega)] ++ mid ++ [a]) ∪ {(a, b)} := by
  intro e he
  rcases (mem_pathEdges_iff _ e.1 e.2).mp he with ⟨idx, hidx, h1, h2⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hidx
  have hlqm : (q ++ mid).length = q.length + mid.length := List.length_append q mid
  by_cases hlt1 : idx + 1 < q.length
  · apply Finset.mem_union_left; apply Finset.mem_union_left
    rw [mem_pathEdges_iff]
    refine ⟨idx, hlt1, ?_, ?_⟩
    · rw [← h1, List.getElem_append_left (by omega : idx < (q ++ mid).length),
          List.getElem_append_left (by omega)]
    · rw [← h2, List.getElem_append_left (by omega : idx + 1 < (q ++ mid).length),
          List.getElem_append_left hlt1]
  · by_cases hlt2 : idx + 1 < q.length + mid.length + 1
    · apply Finset.mem_union_left; apply Finset.mem_union_right
      rw [mem_pathEdges_iff]
      refine ⟨idx - (q.length - 1), by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_, ?_⟩
      · rw [← h1]
        by_cases hq_end : idx = q.length - 1
        · subst hq_end
          simp only [Nat.sub_self, List.cons_append, List.nil_append, List.getElem_cons_zero]
          rw [List.getElem_append_left (by omega : q.length - 1 < (q ++ mid).length),
              List.getElem_append_left (by omega)]
        · have hgt : q.length ≤ idx := by omega
          rw [List.getElem_append_left (by omega : idx < (q ++ mid).length),
              List.getElem_append_right hgt]
          have heq : idx - (q.length - 1) = (idx - q.length) + 1 := by omega
          have hsub_len : (([q[q.length - 1]'(by omega)] ++ mid) : List V).length = 1 + mid.length := by
            simp only [List.length_append, List.length_cons, List.length_nil]
          rw [List.getElem_append_left (by omega : idx - (q.length - 1) < ([q[q.length - 1]'(by omega)] ++ mid).length)]
          simp only [List.cons_append, List.nil_append, heq, List.getElem_cons_succ]
      · rw [← h2]
        have hsub_len : (([q[q.length - 1]'(by omega)] ++ mid) : List V).length = 1 + mid.length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
        by_cases hm_end : idx + 1 < q.length + mid.length
        · rw [List.getElem_append_left (by omega : idx + 1 < (q ++ mid).length),
              List.getElem_append_right (by omega : q.length ≤ idx + 1)]
          rw [List.getElem_append_left (by omega : idx - (q.length - 1) + 1 < ([q[q.length - 1]'(by omega)] ++ mid).length)]
          have heq : idx - (q.length - 1) + 1 = (idx + 1 - q.length) + 1 := by omega
          simp only [List.cons_append, List.nil_append, heq, List.getElem_cons_succ]
        · rw [List.getElem_append_right (by omega : (q ++ mid).length ≤ idx + 1)]
          rw [List.getElem_append_right (by omega : ([q[q.length - 1]'(by omega)] ++ mid).length ≤ idx - (q.length - 1) + 1)]
          have h0 : idx + 1 - (q ++ mid).length = 0 := by omega
          have h0' : idx - (q.length - 1) + 1 - ([q[q.length - 1]'(by omega)] ++ mid).length = 0 := by omega
          simp only [h0, h0', List.getElem_cons_zero]
    · apply Finset.mem_union_right
      have h1' : e.1 = a := by
        rw [← h1, List.getElem_append_right (by omega : (q ++ mid).length ≤ idx)]
        have h0 : idx - (q ++ mid).length = 0 := by omega
        simp only [h0, List.getElem_cons_zero]
      have h2' : e.2 = b := by
        rw [← h2, List.getElem_append_right (by omega : (q ++ mid).length ≤ idx + 1)]
        have h1'' : idx + 1 - (q ++ mid).length = 1 := by omega
        simp only [h1'', List.getElem_cons_succ, List.getElem_cons_zero]
      rw [Finset.mem_singleton]; exact Prod.ext h1' h2'

set_option maxHeartbeats 1600000 in
/-- Threads two vertex-disjoint lockstep paths `p1, p2` starting at `(a1, b1)` and `(a2, b2)`
(in `j0 -> cycSucc hL j0`) through `slots`, with per-cluster vertex usage bounded solely by
`O(totalSlotSpan / L + slots_per_cluster)` (independent of `L`!). -/
lemma build_lockstep_slot_paths {L m : ℕ} (hL : 0 < L)
    {α ν τ ε d η : ℝ} (hε : 0 < ε) (hd : 0 < d) (hd1 : d < 1) (hεd : 24 * ε ≤ d) (hε6 : 6 * ε ≤ 1)
    (hη : η ≤ ε * ε) (hm : 8 / d ≤ (m : ℝ))
    {D D_avail : Finset (V × V)} (hsub : D_avail ⊆ D)
    {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)}
    (hsetup : IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R)
    (hdiff : ∀ v : V, (dOut (D \ D_avail) v : ℝ) ≤ η * (m : ℝ) ∧
      (dIn (D \ D_avail) v : ℝ) ≤ η * (m : ℝ))
    (j0 : Fin L) (a1 a2 b1 b2 : V)
    (ha1 : a1 ∈ Vc j0) (ha2 : a2 ∈ Vc j0)
    (hb1 : b1 ∈ Vc (cycSucc hL j0)) (hb2 : b2 ∈ Vc (cycSucc hL j0))
    (hne_a : a1 ≠ a2) (hne_b : b1 ≠ b2)
    (hab1 : (a1, b1) ∈ D_avail) (hab2 : (a2, b2) ∈ D_avail)
    (ExtraAvoid : Finset V)
    (hExtra_disj : Disjoint ExtraAvoid {a1, a2, b1, b2})
    (slots : List (C4Slot V L))
    (hslots_cl : ∀ s ∈ slots,
      s.a ∈ Vc s.cl ∧ s.a' ∈ Vc s.cl ∧
      s.b ∈ Vc (cycSucc hL s.cl) ∧ s.b' ∈ Vc (cycSucc hL s.cl) ∧
      s.a ≠ s.a' ∧ s.b ≠ s.b' ∧
      (s.a', s.b) ∈ D_avail ∧ (s.a, s.b') ∈ D_avail)
    (hslots_disj_start : ∀ s ∈ slots, Disjoint s.verts {a1, a2, b1, b2})
    (hslots_disj_extra : ∀ s ∈ slots, Disjoint s.verts ExtraAvoid)
    (hslots_pw_disj : slots.Pairwise (fun s1 s2 => Disjoint s1.verts s2.verts))
    (hslots_gaps : ∀ (idx : ℕ) (hidx : idx < slots.length),
      let prev_cl := if h0 : idx = 0 then j0 else (slots[idx - 1]'(by omega)).cl
      4 ≤ cycDistPos hL prev_cl (slots[idx]'hidx).cl)
    (B_slot B_round : ℕ)
    (hASV_bd : ∀ j : Fin L, ((slots.foldr (fun s acc => s.verts ∪ acc) ∅) ∩ Vc j).card ≤ B_slot)
    (hspan_bd : totalSlotSpan hL j0 slots ≤ B_round * L + 2)
    (hbudget : ∀ j : Fin L,
      ((ExtraAvoid ∩ Vc j).card : ℝ) + (B_slot + 2 * B_round + 5 : ℝ) ≤ (d / 4) * (m : ℝ)) :
    ∃ (p1 p2 : List V) (pos : Fin slots.length → ℕ)
      (hlen_eq : p1.length = p2.length) (hlen_ge : 2 ≤ p1.length),
      p1.Nodup ∧ p2.Nodup ∧
      (∀ x ∈ p1, x ∉ p2) ∧
      (∀ x ∈ p1, x ∉ ExtraAvoid) ∧
      (∀ x ∈ p2, x ∉ ExtraAvoid) ∧
      (∃ h0 : 0 < p1.length, ∃ h1 : 1 < p1.length,
        p1[0]'h0 = a1 ∧ p1[1]'h1 = b1 ∧
        p2[0]'(by omega) = a2 ∧ p2[1]'(by omega) = b2) ∧
      (∀ idx : Fin slots.length,
        ∃ hlt : pos idx + 1 < p1.length,
        2 ≤ pos idx ∧
        p1[pos idx]'(by omega) = (slots[idx.1]'idx.2).a' ∧
        p1[pos idx + 1]'hlt = (slots[idx.1]'idx.2).b ∧
        p2[pos idx]'(by omega) = (slots[idx.1]'idx.2).a ∧
        p2[pos idx + 1]'(by omega) = (slots[idx.1]'idx.2).b') ∧
      (∀ e ∈ pathEdges p1 ∪ pathEdges p2,
        e ∈ D_avail ∧ ∃ i : Fin L, e.1 ∈ Vc i ∧ e.2 ∈ Vc (cycSucc hL i)) ∧
      (∀ x ∈ p1, x ∉ V0) ∧ (∀ x ∈ p2, x ∉ V0) ∧
      (∀ j : Fin L, ((p1.toFinset ∪ p2.toFinset) ∩ Vc j).card ≤ 2 * B_round + 4) := by
  have hVc_disj := hsetup.2.2.1
  have hV0_disj := hsetup.2.2.2.1
  have hsucc_ne : ∀ i : Fin L, cycSucc hL i ≠ i := fun i hEq =>
    hsetup.2.2.2.2.2.2.1 (i, cycSucc hL i) (hsetup.2.2.2.2.2.2.2.2.2.2.1 i) hEq.symm
  let AllSlotVerts : Finset V := slots.foldr (fun s acc => s.verts ∪ acc) ∅
  have hmem_ASV : ∀ x : V, x ∈ AllSlotVerts ↔ ∃ s ∈ slots, x ∈ s.verts :=
    mem_foldr_verts slots
  have hspan_mono : ∀ (r : ℕ) (hr : r ≤ slots.length),
      totalSlotSpan hL j0 (slots.take r) ≤ totalSlotSpan hL j0 slots := by
    intro r hr
    have hge : ∀ (ls1 ls2 : List (C4Slot V L)) (c0 : Fin L),
        totalSlotSpan hL c0 ls1 ≤ totalSlotSpan hL c0 (ls1 ++ ls2) := by
      intro ls1 ls2
      induction ls1 with
      | nil =>
        intro c0; simp only [List.nil_append, totalSlotSpan]
        induction ls2 generalizing c0 with
        | nil => simp [totalSlotSpan]
        | cons x xs ih2 => simp only [totalSlotSpan]; have := ih2 x.cl; omega
      | cons x xs ih =>
        intro c0; simp only [List.cons_append, totalSlotSpan]
        exact Nat.add_le_add_left (ih x.cl) _
    have hsplit : slots = slots.take r ++ slots.drop r := (List.take_append_drop r slots).symm
    conv_rhs => rw [hsplit]
    exact hge (slots.take r) (slots.drop r) j0
  -- Build prefix of length `r ≤ slots.length`
  have hprefix : ∀ r : ℕ, (hr : r ≤ slots.length) →
      ∃ (p1 p2 : List V) (pos : Fin r → ℕ)
        (hlen_eq : p1.length = p2.length) (hlen_ge : 2 ≤ p1.length),
        p1.Nodup ∧ p2.Nodup ∧
        (∀ x ∈ p1, x ∉ p2) ∧
        (∀ x ∈ p1, x ∉ ExtraAvoid) ∧
        (∀ x ∈ p2, x ∉ ExtraAvoid) ∧
        (∀ (k : ℕ) (hk : k < slots.length), r ≤ k →
          ∀ x ∈ (slots[k]'hk).verts, x ∉ p1 ∧ x ∉ p2) ∧
        p1.length = totalSlotSpan hL j0 (slots.take r) ∧
        (∀ (t : ℕ) (ht : t < p1.length), p1[t] ∈ Vc (cycShift hL j0 t)) ∧
        (∀ (t : ℕ) (ht : t < p2.length), p2[t] ∈ Vc (cycShift hL j0 t)) ∧
        (let last_cl := if h0 : r = 0 then j0 else (slots[r - 1]'(by omega)).cl
         cycShift hL j0 (p1.length - 1) = cycSucc hL last_cl) ∧
        (∃ h0 : 0 < p1.length, ∃ h1 : 1 < p1.length,
          p1[0]'h0 = a1 ∧ p1[1]'h1 = b1 ∧
          p2[0]'(by omega) = a2 ∧ p2[1]'(by omega) = b2) ∧
        (∀ idx : Fin r,
          ∃ hlt : pos idx + 1 < p1.length,
          2 ≤ pos idx ∧
          p1[pos idx]'(by omega) = (slots[idx.1]'(by omega)).a' ∧
          p1[pos idx + 1]'hlt = (slots[idx.1]'(by omega)).b ∧
          p2[pos idx]'(by omega) = (slots[idx.1]'(by omega)).a ∧
          p2[pos idx + 1]'(by omega) = (slots[idx.1]'(by omega)).b') ∧
        (∀ e ∈ pathEdges p1 ∪ pathEdges p2,
          e ∈ D_avail ∧ ∃ i : Fin L, e.1 ∈ Vc i ∧ e.2 ∈ Vc (cycSucc hL i)) ∧
        (∀ x ∈ p1, x ∉ V0) ∧ (∀ x ∈ p2, x ∉ V0) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hab_ne1 : a1 ≠ b1 := fun h =>
        Finset.disjoint_left.mp (hVc_disj _ _ (hsucc_ne j0)) hb1 (h ▸ ha1)
      have hab_ne2 : a2 ≠ b2 := fun h =>
        Finset.disjoint_left.mp (hVc_disj _ _ (hsucc_ne j0)) hb2 (h ▸ ha2)
      have ha1_ne_b2 : a1 ≠ b2 := fun h =>
        Finset.disjoint_left.mp (hVc_disj _ _ (hsucc_ne j0)) hb2 (h ▸ ha1)
      have hb1_ne_a2 : b1 ≠ a2 := fun h =>
        Finset.disjoint_left.mp (hVc_disj _ _ (hsucc_ne j0)) hb1 (h.symm ▸ ha2)
      refine ⟨[a1, b1], [a2, b2], fun idx => Fin.elim0 idx, rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_,
        rfl, ?_, ?_, ?_, ?_, fun idx => Fin.elim0 idx, ?_, ?_, ?_⟩
      · simp [hab_ne1]
      · simp [hab_ne2]
      · intro x hx1 hx2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact hne_a h
        · exact ha1_ne_b2 h
        · exact hb1_ne_a2 h
        · exact hne_b h
      · intro x hx hE
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Finset.disjoint_left.mp hExtra_disj hE (by simp)
        · exact Finset.disjoint_left.mp hExtra_disj hE (by simp)
      · intro x hx hE
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Finset.disjoint_left.mp hExtra_disj hE (by simp)
        · exact Finset.disjoint_left.mp hExtra_disj hE (by simp)
      · intro k hk _ x hx
        have hd := hslots_disj_start (slots[k]'hk) (List.getElem_mem hk)
        constructor <;> intro hm <;>
          (simp only [List.mem_cons, List.not_mem_nil, or_false] at hm;
           rcases hm with rfl | rfl <;> exact Finset.disjoint_left.mp hd hx (by simp))
      · intro t ht
        match t with
        | 0 => simpa [cycShift_zero] using ha1
        | 1 => simpa [cycShift_one] using hb1
      · intro t ht
        match t with
        | 0 => simpa [cycShift_zero] using ha2
        | 1 => simpa [cycShift_one] using hb2
      · simpa using cycShift_one hL j0
      · exact ⟨by simp, by simp, rfl, rfl, rfl, rfl⟩
      · intro e he
        simp only [pathEdges_cons_cons, pathEdges_singleton, Finset.mem_union,
          Finset.mem_insert, Finset.not_mem_empty, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨hab1, j0, ha1, hb1⟩
        · exact ⟨hab2, j0, ha2, hb2⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact fun h => Finset.disjoint_left.mp (hV0_disj j0) h ha1
        · exact fun h => Finset.disjoint_left.mp (hV0_disj (cycSucc hL j0)) h hb1
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact fun h => Finset.disjoint_left.mp (hV0_disj j0) h ha2
        · exact fun h => Finset.disjoint_left.mp (hV0_disj (cycSucc hL j0)) h hb2
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨p1, p2, pos, hlen_eq, hlen_ge, hnd1, hnd2, hp12, hp1E, hp2E, hfut,
        hlen_span, hp1_cl, hp2_cl, hlast_cl, hstart, hpos, hedg, hp1V0, hp2V0⟩
      set s := slots[r]'(by omega)
      have hs_mem : s ∈ slots := List.getElem_mem (by omega)
      rcases hslots_cl s hs_mem with ⟨hsa, hsa', hsb, hsb', hs_nea, hs_neb, hs_e1, hs_e2⟩
      let prev_cl : Fin L := if h0 : r = 0 then j0 else (slots[r - 1]'(by omega)).cl
      have hgap4 : 4 ≤ cycDistPos hL prev_cl s.cl := hslots_gaps r (by omega)
      set k := cycDistPos hL prev_cl s.cl - 1
      have hk3 : 3 ≤ k := by omega
      have hkL : k ≤ L := by
        unfold k cycDistPos
        split_ifs
        · omega
        · have := Nat.mod_lt (s.cl.1 + L - prev_cl.1) hL; omega
      have hshift_eq : cycShift hL (cycSucc hL prev_cl) k = s.cl := by
        have h1 : cycShift hL prev_cl (1 + k) = s.cl := by
          rw [show 1 + k = cycDistPos hL prev_cl s.cl by omega]
          exact cycShift_cycDistPos hL prev_cl s.cl
        rw [← cycShift_add, cycShift_one] at h1
        exact h1
      set u1 := p1[p1.length - 1]'(by omega)
      set u2 := p2[p2.length - 1]'(by omega)
      have hu1 : u1 ∈ Vc (cycSucc hL prev_cl) := by
        have := hp1_cl (p1.length - 1) (by omega)
        rwa [hlast_cl] at this
      have hu2 : u2 ∈ Vc (cycSucc hL prev_cl) := by
        have h1 := hp2_cl (p1.length - 1) (by omega)
        rw [hlast_cl] at h1
        have hidx_eq : u2 = p2[p1.length - 1]'(by omega) := by
          dsimp only [u2]; congr 1; omega
        rwa [hidx_eq]
      have hL_ge4 : 4 ≤ L := by
        have hle_L : cycDistPos hL prev_cl s.cl ≤ L := by
          unfold cycDistPos
          split_ifs
          · exact le_rfl
          · exact le_of_lt (Nat.mod_lt _ hL)
        omega
      have hp1_div_sharp : p1.length / L ≤ B_round := by
        have hle : p1.length ≤ B_round * L + 2 :=
          hlen_span ▸ (hspan_mono r (by omega)).trans hspan_bd
        have h1 : p1.length / L ≤ (B_round * L + 2) / L := Nat.div_le_div_right hle
        have h2 : (B_round * L + 2) / L = B_round := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt (by omega), zero_add]
        omega
      set Used1 : Finset V := ExtraAvoid ∪ AllSlotVerts ∪ p1.toFinset ∪ p2.toFinset
      have hUsed1_bd : ∀ j : Fin L, ((Used1 ∩ Vc j).card : ℝ) ≤ (d / 4) * (m : ℝ) := by
        intro j
        have hsubU : Used1 ∩ Vc j ⊆
            (ExtraAvoid ∩ Vc j) ∪ (AllSlotVerts ∩ Vc j) ∪ (p1.toFinset ∩ Vc j) ∪ (p2.toFinset ∩ Vc j) := by
          intro x hx; simp only [Used1, Finset.mem_inter, Finset.mem_union] at hx ⊢
          rcases hx.1 with ((h1 | h2) | h3) | h4
          · left; left; left; exact ⟨h1, hx.2⟩
          · left; left; right; exact ⟨h2, hx.2⟩
          · left; right; exact ⟨h3, hx.2⟩
          · right; exact ⟨h4, hx.2⟩
        have hcp1 : (p1.toFinset ∩ Vc j).card ≤ B_round + 1 :=
          (cluster_count_of_cyclic_path hL hVc_disj j0 p1 hp1_cl j).trans (by omega)
        have hcp2 : (p2.toFinset ∩ Vc j).card ≤ B_round + 1 := by
          have := cluster_count_of_cyclic_path hL hVc_disj j0 p2 hp2_cl j
          rw [← hlen_eq] at this; omega
        have hcard : (Used1 ∩ Vc j).card ≤ (ExtraAvoid ∩ Vc j).card + B_slot + 2 * B_round + 2 := by
          have h1 := Finset.card_le_card hsubU
          have h2 := Finset.card_union_le ((ExtraAvoid ∩ Vc j) ∪ (AllSlotVerts ∩ Vc j) ∪ (p1.toFinset ∩ Vc j)) (p2.toFinset ∩ Vc j)
          have h3 := Finset.card_union_le ((ExtraAvoid ∩ Vc j) ∪ (AllSlotVerts ∩ Vc j)) (p1.toFinset ∩ Vc j)
          have h4 := Finset.card_union_le (ExtraAvoid ∩ Vc j) (AllSlotVerts ∩ Vc j)
          have h5 : (AllSlotVerts ∩ Vc j).card ≤ B_slot := hASV_bd j
          omega
        have hcard_r : ((Used1 ∩ Vc j).card : ℝ) ≤
            ((ExtraAvoid ∩ Vc j).card : ℝ) + ((B_slot : ℝ) + 2 * (B_round : ℝ) + 2) := by
          have : (Used1 ∩ Vc j).card ≤ (ExtraAvoid ∩ Vc j).card + (B_slot + 2 * B_round + 2) := by omega
          exact_mod_cast this
        linarith [hbudget j]
      rcases exists_k_step_mid hL hε hd hd1 hεd hε6 hη hm hsub hsetup hdiff k hk3 hkL
          Used1 (cycSucc hL prev_cl) u1 s.a' hUsed1_bd hu1 (hshift_eq.symm ▸ hsa') with
        ⟨mid1, hlen_m1, hnd_m1, hnotU_m1, hcl_m1, hedg_m1⟩
      set Used2 : Finset V := Used1 ∪ mid1.toFinset
      have hUsed2_bd : ∀ j : Fin L, ((Used2 ∩ Vc j).card : ℝ) ≤ (d / 4) * (m : ℝ) := by
        intro j
        have hm1_cl_le : (mid1.toFinset ∩ Vc j).card ≤ 1 := by
          have hm1_cy := cluster_count_of_cyclic_path hL hVc_disj (cycSucc hL (cycSucc hL prev_cl)) mid1
            (fun t ht => by
              have := hcl_m1 t ht
              rw [show t + 1 = 1 + t by omega, ← cycShift_add, cycShift_one] at this
              exact this) j
          have hdiv0 : mid1.length / L = 0 := Nat.div_eq_of_lt (by omega)
          omega
        have hsub2 : Used2 ∩ Vc j ⊆ (Used1 ∩ Vc j) ∪ (mid1.toFinset ∩ Vc j) := by
          intro x hx; simp only [Used2, Finset.mem_inter, Finset.mem_union] at hx ⊢
          rcases hx.1 with h1 | h2
          · left; exact ⟨h1, hx.2⟩
          · right; exact ⟨h2, hx.2⟩
        have hcp1 : (p1.toFinset ∩ Vc j).card ≤ B_round + 1 :=
          (cluster_count_of_cyclic_path hL hVc_disj j0 p1 hp1_cl j).trans (by omega)
        have hcp2 : (p2.toFinset ∩ Vc j).card ≤ B_round + 1 := by
          have := cluster_count_of_cyclic_path hL hVc_disj j0 p2 hp2_cl j
          rw [← hlen_eq] at this; omega
        have hsubU : Used1 ∩ Vc j ⊆
            (ExtraAvoid ∩ Vc j) ∪ (AllSlotVerts ∩ Vc j) ∪ (p1.toFinset ∩ Vc j) ∪ (p2.toFinset ∩ Vc j) := by
          intro x hx; simp only [Used1, Finset.mem_inter, Finset.mem_union] at hx ⊢
          rcases hx.1 with ((h1 | h2) | h3) | h4
          · left; left; left; exact ⟨h1, hx.2⟩
          · left; left; right; exact ⟨h2, hx.2⟩
          · left; right; exact ⟨h3, hx.2⟩
          · right; exact ⟨h4, hx.2⟩
        have hcard : (Used2 ∩ Vc j).card ≤ (ExtraAvoid ∩ Vc j).card + B_slot + 2 * B_round + 3 := by
          have h0 := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
          have h1 := Finset.card_le_card hsubU
          have h2 := Finset.card_union_le ((ExtraAvoid ∩ Vc j) ∪ (AllSlotVerts ∩ Vc j) ∪ (p1.toFinset ∩ Vc j)) (p2.toFinset ∩ Vc j)
          have h3 := Finset.card_union_le ((ExtraAvoid ∩ Vc j) ∪ (AllSlotVerts ∩ Vc j)) (p1.toFinset ∩ Vc j)
          have h4 := Finset.card_union_le (ExtraAvoid ∩ Vc j) (AllSlotVerts ∩ Vc j)
          have h5 : (AllSlotVerts ∩ Vc j).card ≤ B_slot := hASV_bd j
          omega
        have hcard_r : ((Used2 ∩ Vc j).card : ℝ) ≤
            ((ExtraAvoid ∩ Vc j).card : ℝ) + ((B_slot : ℝ) + 2 * (B_round : ℝ) + 3) := by
          have : (Used2 ∩ Vc j).card ≤ (ExtraAvoid ∩ Vc j).card + (B_slot + 2 * B_round + 3) := by omega
          exact_mod_cast this
        linarith [hbudget j]
      rcases exists_k_step_mid hL hε hd hd1 hεd hε6 hη hm hsub hsetup hdiff k hk3 hkL
          Used2 (cycSucc hL prev_cl) u2 s.a hUsed2_bd hu2 (hshift_eq.symm ▸ hsa) with
        ⟨mid2, hlen_m2, hnd_m2, hnotU_m2, hcl_m2, hedg_m2⟩
      let p1' := p1 ++ mid1 ++ [s.a', s.b]
      let p2' := p2 ++ mid2 ++ [s.a, s.b']
      let pos' : Fin (r + 1) → ℕ := fun idx =>
        if h : idx.1 < r then pos ⟨idx.1, h⟩ else p1.length + mid1.length
      have hs_not_p : ∀ x ∈ s.verts, x ∉ p1 ∧ x ∉ p2 := hfut r (by omega) le_rfl
      have hs_in_ASV : ∀ x ∈ s.verts, x ∈ AllSlotVerts := fun x hx =>
        (hmem_ASV x).mpr ⟨s, hs_mem, hx⟩
      have hm1_not_p1 : ∀ x ∈ mid1, x ∉ p1 := fun x hx h =>
        hnotU_m1 x hx (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr h)))
      have hm1_not_p2 : ∀ x ∈ mid1, x ∉ p2 := fun x hx h =>
        hnotU_m1 x hx (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
      have hm1_not_E : ∀ x ∈ mid1, x ∉ ExtraAvoid := fun x hx h =>
        hnotU_m1 x hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hm1_not_ASV : ∀ x ∈ mid1, x ∉ AllSlotVerts := fun x hx h =>
        hnotU_m1 x hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hm2_not_p1 : ∀ x ∈ mid2, x ∉ p1 := fun x hx h =>
        hnotU_m2 x hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr h))))
      have hm2_not_p2 : ∀ x ∈ mid2, x ∉ p2 := fun x hx h =>
        hnotU_m2 x hx (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr h)))
      have hm2_not_E : ∀ x ∈ mid2, x ∉ ExtraAvoid := fun x hx h =>
        hnotU_m2 x hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
      have hm2_not_ASV : ∀ x ∈ mid2, x ∉ AllSlotVerts := fun x hx h =>
        hnotU_m2 x hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
      have hm2_not_m1 : ∀ x ∈ mid2, x ∉ mid1 := fun x hx h =>
        hnotU_m2 x hx (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
      have hsa'_ne_sb : s.a' ≠ s.b := fun h =>
        Finset.disjoint_left.mp (hVc_disj _ _ (hsucc_ne s.cl)) hsb (h ▸ hsa')
      have hsa_ne_sb' : s.a ≠ s.b' := fun h =>
        Finset.disjoint_left.mp (hVc_disj _ _ (hsucc_ne s.cl)) hsb' (h ▸ hsa)
      have hsa'_ne_sb' : s.a' ≠ s.b' := fun h =>
        Finset.disjoint_left.mp (hVc_disj _ _ (hsucc_ne s.cl)) hsb' (h ▸ hsa')
      have hsb_ne_sa : s.b ≠ s.a := fun h =>
        Finset.disjoint_left.mp (hVc_disj _ _ (hsucc_ne s.cl)) hsb (h.symm ▸ hsa)
      have hlen1' : p1'.length = p1.length + mid1.length + 2 := by simp [p1']; omega
      have hlen2' : p2'.length = p2.length + mid2.length + 2 := by simp [p2']; omega
      have hlen_eq' : p1'.length = p2'.length := by omega
      have htake_succ : slots.take (r + 1) = slots.take r ++ [s] := by
        rw [List.take_succ, List.getElem?_eq_getElem (by omega)]; simp [s]
      have hlast_take : ((slots.take r).getLast?.map C4Slot.cl).getD j0 = prev_cl := by
        by_cases hr0 : r = 0
        · subst hr0; simp [prev_cl]
        · have hne : slots.take r ≠ [] := by
            intro h; have := congrArg List.length h
            rw [List.length_take, Nat.min_eq_left (by omega : r ≤ slots.length), List.length_nil] at this
            omega
          have hgl : (slots.take r).getLast? = some ((slots.take r).getLast hne) :=
            List.getLast?_eq_getLast_of_ne_nil hne
          rw [hgl]
          simp only [Option.map_some', Option.getD_some, List.getLast_eq_getElem,
            List.length_take, Nat.min_eq_left (by omega : r ≤ slots.length),
            List.getElem_take, prev_cl, hr0, ↓reduceDIte]
      have hlen_span' : p1'.length = totalSlotSpan hL j0 (slots.take (r + 1)) := by
        rw [htake_succ, totalSlotSpan_append_one, hlast_take, ← hlen_span]
        dsimp only [p1']; simp only [List.length_append, List.length_cons, List.length_nil]
        rw [hlen_m1]; dsimp only [k]; omega
      have hlast_cl' : cycShift hL j0 (p1.length - 1) = cycSucc hL prev_cl := hlast_cl
      have hp1'_cl : ∀ (t : ℕ) (ht : t < p1'.length), p1'[t] ∈ Vc (cycShift hL j0 t) :=
        append_mid_pair_mem_Vc hp1_cl hlast_cl' hshift_eq (by omega) hlen_m1 (by omega)
          hcl_m1 hsa' hsb
      have hp2'_cl : ∀ (t : ℕ) (ht : t < p2'.length), p2'[t] ∈ Vc (cycShift hL j0 t) :=
        append_mid_pair_mem_Vc hp2_cl (by rw [← hlen_eq]; exact hlast_cl') hshift_eq (by omega)
          hlen_m2 (by omega) hcl_m2 hsa hsb'
      have hnd1' : p1'.Nodup := by
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd1, hnd_m1, ?_⟩, ?_, ?_⟩
        · intro x hx1 hy1; exact hm1_not_p1 x hy1 hx1
        · simp [hsa'_ne_sb]
        · intro x hx hy
          have hsx : x ∈ s.verts := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl <;> simp [C4Slot.verts]
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact (hs_not_p x hsx).1 hx1
          · exact hm1_not_ASV x hx2 (hs_in_ASV x hsx)
      have hnd2' : p2'.Nodup := by
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd2, hnd_m2, ?_⟩, ?_, ?_⟩
        · intro x hx1 hy1; exact hm2_not_p2 x hy1 hx1
        · simp [hsa_ne_sb']
        · intro x hx hy
          have hsx : x ∈ s.verts := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl <;> simp [C4Slot.verts]
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact (hs_not_p x hsx).2 hx1
          · exact hm2_not_ASV x hx2 (hs_in_ASV x hsx)
      have hp12' : ∀ x ∈ p1', x ∉ p2' := by
        intro x hx1 hx2
        simp only [p1', p2', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with (h1 | h1) | (h1 | h1)
        · rcases hx2 with (h2 | h2) | (h2 | h2)
          · exact hp12 x h1 h2
          · exact hm2_not_p1 x h2 h1
          · subst h2; exact (hs_not_p s.a (by simp [C4Slot.verts])).1 h1
          · subst h2; exact (hs_not_p s.b' (by simp [C4Slot.verts])).1 h1
        · rcases hx2 with (h2 | h2) | (h2 | h2)
          · exact hm1_not_p2 x h1 h2
          · exact hm2_not_m1 x h2 h1
          · subst h2; exact hm1_not_ASV s.a h1 (hs_in_ASV s.a (by simp [C4Slot.verts]))
          · subst h2; exact hm1_not_ASV s.b' h1 (hs_in_ASV s.b' (by simp [C4Slot.verts]))
        · subst h1
          rcases hx2 with (h2 | h2) | (h2 | h2)
          · exact (hs_not_p s.a' (by simp [C4Slot.verts])).2 h2
          · exact hm2_not_ASV s.a' h2 (hs_in_ASV s.a' (by simp [C4Slot.verts]))
          · exact hs_nea h2.symm
          · exact hsa'_ne_sb' h2
        · subst h1
          rcases hx2 with (h2 | h2) | (h2 | h2)
          · exact (hs_not_p s.b (by simp [C4Slot.verts])).2 h2
          · exact hm2_not_ASV s.b h2 (hs_in_ASV s.b (by simp [C4Slot.verts]))
          · exact hsb_ne_sa h2
          · exact hs_neb h2
      have hpath_append : ∀ (q mid : List V) (a b : V) (hq : 0 < q.length),
          pathEdges (q ++ mid ++ [a, b]) ⊆
            pathEdges q ∪ pathEdges ([q[q.length - 1]'(by omega)] ++ mid ++ [a]) ∪ {(a, b)} :=
        pathEdges_append_mid_pair
      refine ⟨p1', p2', pos', hlen_eq', by omega, hnd1', hnd2', hp12', ?_, ?_, ?_, hlen_span',
        hp1'_cl, hp2'_cl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [p1', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (h | h) | (rfl | rfl)
        · exact hp1E x h
        · exact hm1_not_E x h
        · exact fun hE => Finset.disjoint_left.mp (hslots_disj_extra s hs_mem) (by simp [C4Slot.verts]) hE
        · exact fun hE => Finset.disjoint_left.mp (hslots_disj_extra s hs_mem) (by simp [C4Slot.verts]) hE
      · intro x hx
        simp only [p2', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (h | h) | (rfl | rfl)
        · exact hp2E x h
        · exact hm2_not_E x h
        · exact fun hE => Finset.disjoint_left.mp (hslots_disj_extra s hs_mem) (by simp [C4Slot.verts]) hE
        · exact fun hE => Finset.disjoint_left.mp (hslots_disj_extra s hs_mem) (by simp [C4Slot.verts]) hE
      · intro j hj hrj x hx
        have hx_ASV : x ∈ AllSlotVerts := (hmem_ASV x).mpr ⟨slots[j]'hj, List.getElem_mem hj, hx⟩
        have hdisj_sj : Disjoint s.verts (slots[j]'hj).verts :=
          (List.pairwise_iff_getElem.mp hslots_pw_disj) r j (by omega) hj (by omega)
        have hx_not_s : x ∉ s.verts := fun h => Finset.disjoint_left.mp hdisj_sj h hx
        constructor
        · intro h1
          simp only [p1', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with (h | h) | (rfl | rfl)
          · exact (hfut j hj (by omega) x hx).1 h
          · exact hm1_not_ASV x h hx_ASV
          · exact hx_not_s (by simp [C4Slot.verts])
          · exact hx_not_s (by simp [C4Slot.verts])
        · intro h2
          simp only [p2', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with (h | h) | (rfl | rfl)
          · exact (hfut j hj (by omega) x hx).2 h
          · exact hm2_not_ASV x h hx_ASV
          · exact hx_not_s (by simp [C4Slot.verts])
          · exact hx_not_s (by simp [C4Slot.verts])
      · dsimp only
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
        rw [show p1'.length - 1 = p1.length + mid1.length + 1 by omega,
            cycShift_succ, ← hshift_eq, ← hlast_cl, cycShift_add,
            show p1.length - 1 + k = p1.length + mid1.length by omega]
      · rcases hstart with ⟨h0, h1, ha1', hb1', ha2', hb2'⟩
        refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
        · dsimp only [p1']; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h0]; exact ha1'
        · dsimp only [p1']; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]; exact hb1'
        · dsimp only [p2']; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]; exact ha2'
        · dsimp only [p2']; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]; exact hb2'
      · intro idx
        dsimp only [pos']
        split_ifs with hidx
        · rcases hpos ⟨idx.1, hidx⟩ with ⟨hlt1, hge2, hp1a, hp1b, hp2a, hp2b⟩
          refine ⟨by omega, hge2, ?_, ?_, ?_, ?_⟩
          · dsimp only [p1']; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]; exact hp1a
          · dsimp only [p1']; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlt1]; exact hp1b
          · dsimp only [p2']; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]; exact hp2a
          · dsimp only [p2']; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]; exact hp2b
        · have hidx_eq : idx.1 = r := by omega
          refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
          · dsimp only [p1']; rw [List.getElem_append_right (by simp)]
            have h0 : p1.length + mid1.length - (p1 ++ mid1).length = 0 := by simp
            simp [h0, s, hidx_eq]
          · dsimp only [p1']; rw [List.getElem_append_right (by simp)]
            have h1 : p1.length + mid1.length + 1 - (p1 ++ mid1).length = 1 := by simp
            simp [h1, s, hidx_eq]
          · dsimp only [p2']; rw [List.getElem_append_right (by simp; omega)]
            have h0' : p1.length + mid1.length - (p2.length + mid2.length) = 0 := by omega
            simp [h0', s, hidx_eq]
          · dsimp only [p2']; rw [List.getElem_append_right (by simp; omega)]
            have h1' : p1.length + mid1.length + 1 - (p2.length + mid2.length) = 1 := by omega
            simp [h1', s, hidx_eq]
      · intro e he
        rcases Finset.mem_union.mp he with he1 | he2
        · refine ⟨?_, ?_⟩
          · have hsub1 := hpath_append p1 mid1 s.a' s.b (by omega) he1
            rcases Finset.mem_union.mp hsub1 with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · exact (hedg e (Finset.mem_union_left _ h1)).1
              · exact hedg_m1 e h2
            · rw [Finset.mem_singleton] at h3; subst h3; exact hs_e1
          · rcases (mem_pathEdges_iff p1' e.1 e.2).mp he1 with ⟨idx, hidx, h1, h2⟩
            exact ⟨cycShift hL j0 idx, h1 ▸ hp1'_cl idx (by omega),
              by rw [← cycShift_succ]; exact h2 ▸ hp1'_cl (idx + 1) hidx⟩
        · refine ⟨?_, ?_⟩
          · have hsub2 := hpath_append p2 mid2 s.a s.b' (by omega) he2
            rcases Finset.mem_union.mp hsub2 with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · exact (hedg e (Finset.mem_union_right _ h1)).1
              · exact hedg_m2 e h2
            · rw [Finset.mem_singleton] at h3; subst h3; exact hs_e2
          · rcases (mem_pathEdges_iff p2' e.1 e.2).mp he2 with ⟨idx, hidx, h1, h2⟩
            exact ⟨cycShift hL j0 idx, h1 ▸ hp2'_cl idx (by omega),
              by rw [← cycShift_succ]; exact h2 ▸ hp2'_cl (idx + 1) hidx⟩
      · intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
        exact fun hV0 => Finset.disjoint_left.mp (hV0_disj _) hV0 (hp1'_cl t ht)
      · intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
        exact fun hV0 => Finset.disjoint_left.mp (hV0_disj _) hV0 (hp2'_cl t ht)
  rcases hprefix slots.length le_rfl with ⟨p1, p2, pos, hlen_eq, hlen_ge, hnd1, hnd2, hp12, hp1E, hp2E, _,
    hlen_span, hp1_cl, hp2_cl, _, hstart, hpos, hedg, hp1V0, hp2V0⟩
  rw [List.take_length] at hlen_span
  refine ⟨p1, p2, pos, hlen_eq, hlen_ge, hnd1, hnd2, hp12, hp1E, hp2E, hstart, hpos,
    hedg, hp1V0, hp2V0, ?_⟩
  intro j
  have hdiv1 : p1.length / L ≤ B_round + 1 := by
    have h1 : p1.length / L ≤ (B_round * L + 2) / L := Nat.div_le_div_right (hlen_span ▸ hspan_bd)
    have h2 : (B_round * L + 2) / L ≤ B_round + 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred hL]
      have hcomm : L * (B_round + 1) = B_round * L + L := by ring
      have hL2 : 2 ≤ L := by
        have hne : cycSucc hL j0 ≠ j0 := hsucc_ne j0
        by_contra hlt
        have hL1' : L = 1 := by omega
        exact hne (Fin.ext (by omega))
      rw [hcomm]; omega
    omega
  have hcp1 : (p1.toFinset ∩ Vc j).card ≤ B_round + 2 :=
    (cluster_count_of_cyclic_path hL hVc_disj j0 p1 hp1_cl j).trans (by omega)
  have hcp2 : (p2.toFinset ∩ Vc j).card ≤ B_round + 2 :=
    (cluster_count_of_cyclic_path hL hVc_disj j0 p2 hp2_cl j).trans (by rw [← hlen_eq]; omega)
  have hsubU : (p1.toFinset ∪ p2.toFinset) ∩ Vc j ⊆ (p1.toFinset ∩ Vc j) ∪ (p2.toFinset ∩ Vc j) := by
    intro x hx; simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢
    rcases hx.1 with h1 | h2
    · left; exact ⟨h1, hx.2⟩
    · right; exact ⟨h2, hx.2⟩
  exact (Finset.card_le_card hsubU).trans ((Finset.card_union_le _ _).trans (by omega))

/-! ### 5. Self-Contained Parity-Repaired Switching Triple `(C_sw, C_par0, C_par1)` -/

/-- Helper: closing `pathEdges p1 ∪ pathEdges p2 ∪ {(a0, b0)}` into a directed Hamilton cycle
via `HamiltonClose.close_prefix_to_hamilton_cycle`. -/
private lemma close_two_paths_plus_edge {L m : ℕ} (hL : 0 < L)
    {α ν τ ε d η γ : ℝ} (hα : 0 < α) (hν : 0 < ν) (hτ : 0 < τ) (hε : 0 < ε) (hd : 0 < d) (hd1 : d < 1)
    (hγ_pos : 0 < γ) (hγ_le_α : γ ≤ α) (hγ_le_d : γ ≤ d)
    (hτα : τ ≤ α / 8) (hντ : ν ≤ τ)
    (hε_small : ε ≤ ν * γ / (1024 * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ)))
    (hε_half : ε ≤ 1 / 2)
    (hε_out : ε ≤ mergeEps d / 128) (hγ_out : γ ≤ mergeEps d / 8)
    (hη_out : η ≤ (mergeEps d) * (mergeEps d) / 16) (hη_d : η ≤ d / 16)
    (hcardV : 3 ≤ Fintype.card V)
    {D D_avail : Finset (V × V)} (hD_loopless : IsLooplessDigraph D) (hsub : D_avail ⊆ D)
    {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)}
    (hsetup : IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R)
    (hD_deg : ∀ v : V, (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) ≤ (dOut D_avail v : ℝ) ∧
      (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) ≤ (dIn D_avail v : ℝ))
    (hdiff : ∀ v : V, (dOut (D \ D_avail) v : ℝ) ≤ η * (m : ℝ) ∧
      (dIn (D \ D_avail) v : ℝ) ≤ η * (m : ℝ))
    (hm : 64 / γ ≤ (m : ℝ)) (hm_merge : 2 * mergeM0 hd hd1 ≤ m)
    (p1 p2 : List V) (a0 b0 : V) (j0 : Fin L)
    (hnd1 : p1.Nodup) (hnd2 : p2.Nodup)
    (hp12 : ∀ x ∈ p1, x ∉ p2)
    (ha0_cl : a0 ∈ Vc j0) (hb0_cl : b0 ∈ Vc (cycSucc hL j0))
    (hab0_av : (a0, b0) ∈ D_avail)
    (ha0_not : a0 ∉ p1 ∧ a0 ∉ p2) (hb0_not : b0 ∉ p1 ∧ b0 ∉ p2)
    (hedg : ∀ e ∈ pathEdges p1 ∪ pathEdges p2,
      e ∈ D_avail ∧ ∃ i : Fin L, e.1 ∈ Vc i ∧ e.2 ∈ Vc (cycSucc hL i))
    (hp1V0 : ∀ x ∈ p1, x ∉ V0) (hp2V0 : ∀ x ∈ p2, x ∉ V0)
    (hcap : ∀ j : Fin L, (((p1.toFinset ∪ p2.toFinset ∪ {a0, b0}) ∩ Vc j).card : ℝ) ≤ (γ / 8) * (m : ℝ)) :
    ∃ C : Finset (V × V), IsDirHamiltonCycle D_avail C ∧
      pathEdges p1 ⊆ C ∧ pathEdges p2 ⊆ C ∧ (a0, b0) ∈ C := by
  have hVc_disj := hsetup.2.2.1
  have hV0_disj := hsetup.2.2.2.1
  have hsucc_ne : ∀ i : Fin L, cycSucc hL i ≠ i := fun i hEq =>
    hsetup.2.2.2.2.2.2.1 (i, cycSucc hL i) (hsetup.2.2.2.2.2.2.2.2.2.2.1 i) hEq.symm
  have ha0_ne_b0 : a0 ≠ b0 := fun h =>
    Finset.disjoint_left.mp (hVc_disj _ _ (hsucc_ne j0)) hb0_cl (h ▸ ha0_cl)
  set UsedV : Finset V := p1.toFinset ∪ p2.toFinset ∪ {a0, b0}
  set E12 : Finset (V × V) := pathEdges p1 ∪ pathEdges p2
  set E_pre : Finset (V × V) := E12 ∪ {(a0, b0)}
  have hUsedV_disj : Disjoint UsedV V0 := by
    rw [Finset.disjoint_left]
    intro x hx hxV0
    simp only [UsedV, Finset.mem_union, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (h1 | h2) | (rfl | rfl)
    · exact hp1V0 x h1 hxV0
    · exact hp2V0 x h2 hxV0
    · exact Finset.disjoint_left.mp (hV0_disj j0) hxV0 ha0_cl
    · exact Finset.disjoint_left.mp (hV0_disj (cycSucc hL j0)) hxV0 hb0_cl
  have hE_sub : E_pre ⊆ D_avail := by
    intro e he
    rcases Finset.mem_union.mp he with h12 | h0
    · exact (hedg e h12).1
    · rw [Finset.mem_singleton] at h0; subst h0; exact hab0_av
  have hE_supp : ∀ e ∈ E_pre, e.1 ∈ UsedV ∧ e.2 ∈ UsedV := by
    intro e he
    rcases Finset.mem_union.mp he with h12 | h0
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases pathEdges_subset_mem h1 with ⟨ha, hb⟩
        exact ⟨by simp [UsedV, ha], by simp [UsedV, hb]⟩
      · rcases pathEdges_subset_mem h2 with ⟨ha, hb⟩
        exact ⟨by simp [UsedV, ha], by simp [UsedV, hb]⟩
    · rw [Finset.mem_singleton] at h0; subst h0
      exact ⟨by simp [UsedV], by simp [UsedV]⟩
  have hE_cyc : ∀ e ∈ E_pre, ∃ i : Fin L, e.1 ∈ Vc i ∧ e.2 ∈ Vc (cycSucc hL i) := by
    intro e he
    rcases Finset.mem_union.mp he with h12 | h0
    · exact (hedg e h12).2
    · rw [Finset.mem_singleton] at h0; subst h0; exact ⟨j0, ha0_cl, hb0_cl⟩
  have hE12_deg : ∀ v : V, dOut E12 v ≤ 1 ∧ dIn E12 v ≤ 1 := by
    intro v
    by_cases hv1 : v ∈ p1
    · have hv2 : v ∉ p2 := hp12 v hv1
      have hd2_out : dOut (pathEdges p2) v = 0 := by
        unfold dOut; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he h1; exact hv2 (h1 ▸ (pathEdges_subset_mem he).1)
      have hd2_in : dIn (pathEdges p2) v = 0 := by
        unfold dIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he h2; exact hv2 (h2 ▸ (pathEdges_subset_mem he).2)
      have hout : dOut E12 v ≤ dOut (pathEdges p1) v + dOut (pathEdges p2) v := by
        unfold E12 dOut; rw [Finset.filter_union]; exact Finset.card_union_le _ _
      have hin : dIn E12 v ≤ dIn (pathEdges p1) v + dIn (pathEdges p2) v := by
        unfold E12 dIn; rw [Finset.filter_union]; exact Finset.card_union_le _ _
      have h1 := pathEdges_dOut_dIn_le_one hnd1 v
      omega
    · have hd1_out : dOut (pathEdges p1) v = 0 := by
        unfold dOut; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he h1; exact hv1 (h1 ▸ (pathEdges_subset_mem he).1)
      have hd1_in : dIn (pathEdges p1) v = 0 := by
        unfold dIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he h2; exact hv1 (h2 ▸ (pathEdges_subset_mem he).2)
      have hout : dOut E12 v ≤ dOut (pathEdges p1) v + dOut (pathEdges p2) v := by
        unfold E12 dOut; rw [Finset.filter_union]; exact Finset.card_union_le _ _
      have hin : dIn E12 v ≤ dIn (pathEdges p1) v + dIn (pathEdges p2) v := by
        unfold E12 dIn; rw [Finset.filter_union]; exact Finset.card_union_le _ _
      have h2 := pathEdges_dOut_dIn_le_one hnd2 v
      omega
  have hE_deg : ∀ v : V, dOut E_pre v ≤ 1 ∧ dIn E_pre v ≤ 1 := by
    intro v
    have h0_deg : dOut ({(a0, b0)} : Finset (V × V)) v ≤ 1 ∧ dIn ({(a0, b0)} : Finset (V × V)) v ≤ 1 := by
      unfold dOut dIn
      exact ⟨(Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp),
             (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)⟩
    have hout : dOut E_pre v ≤ dOut E12 v + dOut ({(a0, b0)} : Finset (V × V)) v := by
      unfold E_pre dOut; rw [Finset.filter_union]; exact Finset.card_union_le _ _
    have hin : dIn E_pre v ≤ dIn E12 v + dIn ({(a0, b0)} : Finset (V × V)) v := by
      unfold E_pre dIn; rw [Finset.filter_union]; exact Finset.card_union_le _ _
    by_cases hv : v = a0 ∨ v = b0
    · have hE12_zero : dOut E12 v = 0 ∧ dIn E12 v = 0 := by
        have hnot1 : v ∉ p1 := by rcases hv with rfl | rfl; exact ha0_not.1; exact hb0_not.1
        have hnot2 : v ∉ p2 := by rcases hv with rfl | rfl; exact ha0_not.2; exact hb0_not.2
        constructor
        · unfold dOut; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he h1
          rcases Finset.mem_union.mp he with he1 | he2
          · exact hnot1 (h1 ▸ (pathEdges_subset_mem he1).1)
          · exact hnot2 (h1 ▸ (pathEdges_subset_mem he2).1)
        · unfold dIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he h2
          rcases Finset.mem_union.mp he with he1 | he2
          · exact hnot1 (h2 ▸ (pathEdges_subset_mem he1).2)
          · exact hnot2 (h2 ▸ (pathEdges_subset_mem he2).2)
      omega
    · push_neg at hv
      have h0_zero : dOut ({(a0, b0)} : Finset (V × V)) v = 0 ∧ dIn ({(a0, b0)} : Finset (V × V)) v = 0 := by
        unfold dOut dIn
        exact ⟨by rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e he; simp at he; subst he; exact hv.1.symm,
               by rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e he; simp at he; subst he; exact hv.2.symm⟩
      have h12 := hE12_deg v
      omega
  have hE12_acyc : NoClosedCycle E12 := by
    apply noClosedCycle_union_vertexDisjoint (noClosedCycle_pathEdges hnd1) (noClosedCycle_pathEdges hnd2)
    intro e1 he1 e2 he2
    rcases pathEdges_subset_mem he1 with ⟨h1a, h1b⟩
    rcases pathEdges_subset_mem he2 with ⟨h2a, h2b⟩
    exact ⟨fun h => hp12 e1.1 h1a (h ▸ h2a), fun h => hp12 e1.1 h1a (h ▸ h2b),
           fun h => hp12 e1.2 h1b (h ▸ h2a), fun h => hp12 e1.2 h1b (h ▸ h2b)⟩
  have h0_acyc : NoClosedCycle ({(a0, b0)} : Finset (V × V)) := by
    have h := noClosedCycle_pathEdges (show ([a0, b0] : List V).Nodup by simp [ha0_ne_b0])
    simpa [pathEdges_cons_cons, pathEdges_singleton] using h
  have hE_acyc : NoClosedCycle E_pre := by
    apply noClosedCycle_union_vertexDisjoint hE12_acyc h0_acyc
    intro e1 he1 e2 he2
    rw [Finset.mem_singleton] at he2; subst he2
    have hmem : (e1.1 ∈ p1 ∨ e1.1 ∈ p2) ∧ (e1.2 ∈ p1 ∨ e1.2 ∈ p2) := by
      rcases Finset.mem_union.mp he1 with h1 | h2
      · rcases pathEdges_subset_mem h1 with ⟨ha, hb⟩; exact ⟨Or.inl ha, Or.inl hb⟩
      · rcases pathEdges_subset_mem h2 with ⟨ha, hb⟩; exact ⟨Or.inr ha, Or.inr hb⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; dsimp only at h; rcases hmem.1 with h1 | h2; exact ha0_not.1 (h ▸ h1); exact ha0_not.2 (h ▸ h2)
    · intro h; dsimp only at h; rcases hmem.1 with h1 | h2; exact hb0_not.1 (h ▸ h1); exact hb0_not.2 (h ▸ h2)
    · intro h; dsimp only at h; rcases hmem.2 with h1 | h2; exact ha0_not.1 (h ▸ h1); exact ha0_not.2 (h ▸ h2)
    · intro h; dsimp only at h; rcases hmem.2 with h1 | h2; exact hb0_not.1 (h ▸ h1); exact hb0_not.2 (h ▸ h2)
  have hE_bal := cyclic_balance_of_cluster_arcs hL hVc_disj hE_deg hE_cyc
  rcases close_prefix_to_hamilton_cycle hL hα hν hτ hε hd hd1 hγ_pos hγ_le_α hγ_le_d
      hτα hντ hε_small hε_half hε_out hγ_out hη_out hη_d hcardV hD_loopless hsub
      hsetup hD_deg hdiff hm hm_merge UsedV hUsedV_disj hcap E_pre hE_sub hE_supp hE_deg hE_acyc hE_bal with
    ⟨C, hC, hE_sub_C⟩
  exact ⟨C, hC,
    (Finset.subset_union_left.trans Finset.subset_union_left).trans hE_sub_C,
    (Finset.subset_union_right.trans Finset.subset_union_left).trans hE_sub_C,
    hE_sub_C (Finset.mem_union_right _ (Finset.mem_singleton_self _))⟩

set_option maxHeartbeats 800000 in
/-- Pure permutation-algebra step for `build_switch_triple`: given three pairwise arc-disjoint
directed Hamilton cycles `(C_sw, C_par0, C_par1)` with antipodal representations and the
`K_{3,3} + C_4` parity arcs, absorbs any disjoint 1-factor `σ` containing all slot arcs. -/
private lemma switch_triple_absorb_aux {L : ℕ} (hL : 0 < L)
    (hcardV : 3 ≤ Fintype.card V) (hn : 0 < Fintype.card V)
    (slots : List (C4Slot V L))
    (C_sw C_par0 C_par1 : Finset (V × V))
    (hdisj_sw_0 : Disjoint C_sw C_par0)
    (hdisj_sw_1 : Disjoint C_sw C_par1)
    (hdisj_0_1 : Disjoint C_par0 C_par1)
    (hC_par0_cyc : IsDirHamiltonCycle C_par0 C_par0)
    (hC_par1_cyc : IsDirHamiltonCycle C_par1 C_par1)
    (p1_sw p2_sw : List V)
    (hlen_sw2 : p2_sw.length = p1_sw.length)
    (q_sw q_0 q_1 : ℕ)
    (h2q_sw : 2 * q_sw ≤ Fintype.card V)
    (h2q_0 : 2 * q_0 ≤ Fintype.card V)
    (h2q_1 : 2 * q_1 ≤ Fintype.card V)
    (f_sw f_0 f_1 : Fin (Fintype.card V) ≃ V)
    (hq_sw_ge : p1_sw.length ≤ q_sw)
    (hq_0_ge : L + 2 ≤ q_0)
    (hq_1_ge : L + 2 ≤ q_1)
    (hC_sw_eq : C_sw = permGraph (f_sw.permCongr (stdCycle (Fintype.card V) hn)))
    (hC_0_eq : C_par0 = permGraph (f_0.permCongr (stdCycle (Fintype.card V) hn)))
    (hC_1_eq : C_par1 = permGraph (f_1.permCongr (stdCycle (Fintype.card V) hn)))
    (hsw_orient :
      (∀ j (hj : j < p1_sw.length),
        f_sw ⟨j, by omega⟩ = p1_sw[j]'hj ∧
        f_sw ⟨j + q_sw, by omega⟩ = p2_sw[j]'(by omega)) ∨
      (∀ j (hj : j < p1_sw.length),
        f_sw ⟨j, by omega⟩ = p2_sw[j]'(by omega) ∧
        f_sw ⟨j + q_sw, by omega⟩ = p1_sw[j]'hj))
    (pos_sw : Fin slots.length → ℕ)
    (hpos_lt : ∀ k : Fin slots.length, pos_sw k + 1 < p1_sw.length)
    (hpos_ge : ∀ k : Fin slots.length, 2 ≤ pos_sw k)
    (hpos_eq : ∀ k : Fin slots.length,
      p1_sw[pos_sw k]'(by have := hpos_lt k; omega) = (slots[k.1]'k.2).a' ∧
      p1_sw[pos_sw k + 1]'(hpos_lt k) = (slots[k.1]'k.2).b ∧
      p2_sw[pos_sw k]'(by have := hpos_lt k; omega) = (slots[k.1]'k.2).a ∧
      p2_sw[pos_sw k + 1]'(by have := hpos_lt k; omega) = (slots[k.1]'k.2).b')
    (a0 a1 a2 b0 b1 b2 c0' c1' d0' d1' : V)
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2)
    (hd0'_b1 : d0' ≠ b1) (hd0'_b2 : d0' ≠ b2)
    (hd1'_b1 : d1' ≠ b1) (hd1'_b2 : d1' ≠ b2)
    (ha_not_slots : ∀ x ∈ ({a0, a1, a2} : Finset V), ∀ s ∈ slots, x ∉ s.verts)
    (hab0_sw : (a0, b0) ∈ C_sw) (ha1b1_sw : (a1, b1) ∈ C_sw) (ha2b2_sw : (a2, b2) ∈ C_sw)
    (ha0b1_0 : (a0, b1) ∈ C_par0) (ha1b2_0 : (a1, b2) ∈ C_par0) (ha2b0_0 : (a2, b0) ∈ C_par0)
    (hc0d1_0 : (c0', d1') ∈ C_par0) (hc1d0_0 : (c1', d0') ∈ C_par0)
    (ha2b1_1 : (a2, b1) ∈ C_par1) (ha0b2_1 : (a0, b2) ∈ C_par1) (ha1b0_1 : (a1, b0) ∈ C_par1)
    (hc0d0_1 : (c0', d0') ∈ C_par1) (hc1d1_1 : (c1', d1') ∈ C_par1)
    (hp1_sw_len2 : 1 < p1_sw.length)
    (hp1_sw_1 : p1_sw[1]'hp1_sw_len2 = b1)
    (hp2_sw_1 : p2_sw[1]'(by omega) = b2)
    (h0_b : (f_0 ⟨1, by omega⟩ = b1 ∧ f_0 ⟨1 + q_0, by omega⟩ = b2) ∨
            (f_0 ⟨1, by omega⟩ = b2 ∧ f_0 ⟨1 + q_0, by omega⟩ = b1))
    (h0_d : (f_0 ⟨L + 1, by omega⟩ = d0' ∧ f_0 ⟨L + 1 + q_0, by omega⟩ = d1') ∨
            (f_0 ⟨L + 1, by omega⟩ = d1' ∧ f_0 ⟨L + 1 + q_0, by omega⟩ = d0'))
    (h1_b : (f_1 ⟨1, by omega⟩ = b1 ∧ f_1 ⟨1 + q_1, by omega⟩ = b2) ∨
            (f_1 ⟨1, by omega⟩ = b2 ∧ f_1 ⟨1 + q_1, by omega⟩ = b1))
    (h1_d : (f_1 ⟨L + 1, by omega⟩ = d0' ∧ f_1 ⟨L + 1 + q_1, by omega⟩ = d1') ∨
            (f_1 ⟨L + 1, by omega⟩ = d1' ∧ f_1 ⟨L + 1 + q_1, by omega⟩ = d0')) :
    ∀ σ : Equiv.Perm V,
      Disjoint (permGraph σ) (C_sw ∪ C_par0 ∪ C_par1) →
      (∀ s ∈ slots, σ s.a = s.b ∧ σ s.a' = s.b') →
      ∃ σ' : Equiv.Perm V, ∃ H0 H1 H2 : Finset (V × V),
        Disjoint (permGraph σ') H0 ∧ Disjoint (permGraph σ') H1 ∧ Disjoint (permGraph σ') H2 ∧
        Disjoint H0 H1 ∧ Disjoint H0 H2 ∧ Disjoint H1 H2 ∧
        permGraph σ' ∪ H0 ∪ H1 ∪ H2 = permGraph σ ∪ C_sw ∪ C_par0 ∪ C_par1 ∧
        IsDirHamiltonCycle (permGraph σ ∪ C_sw ∪ C_par0 ∪ C_par1) H0 ∧
        IsDirHamiltonCycle (permGraph σ ∪ C_sw ∪ C_par0 ∪ C_par1) H1 ∧
        IsDirHamiltonCycle (permGraph σ ∪ C_sw ∪ C_par0 ∪ C_par1) H2 ∧
        (∀ s ∈ slots, σ'.SameCycle s.b s.b') ∧
        (∀ u v : V, σ.SameCycle u v → σ'.SameCycle u v) ∧
        (∀ x : V, (∀ s ∈ slots, x ≠ s.a ∧ x ≠ s.a') → σ' x = σ x) := by
  intro σ hσ_disj hσ_slots
  let τ_sw : Equiv.Perm V := f_sw.permCongr (stdCycle (Fintype.card V) hn)
  let τ_0 : Equiv.Perm V := f_0.permCongr (stdCycle (Fintype.card V) hn)
  let τ_1 : Equiv.Perm V := f_1.permCongr (stdCycle (Fintype.card V) hn)
  have hσ_disj_sw : Disjoint (permGraph σ) (permGraph τ_sw) := by
    rw [← hC_sw_eq]
    exact Disjoint.mono_right (Finset.subset_union_left.trans Finset.subset_union_left) hσ_disj
  have hσ_disj_0 : Disjoint (permGraph σ) (permGraph τ_0) := by
    rw [← hC_0_eq]
    exact Disjoint.mono_right (Finset.subset_union_right.trans Finset.subset_union_left) hσ_disj
  have hσ_disj_1 : Disjoint (permGraph σ) (permGraph τ_1) := by
    rw [← hC_1_eq]
    exact Disjoint.mono_right Finset.subset_union_right hσ_disj
  let idxOf : Fin slots.length → Fin q_sw := fun k => ⟨pos_sw k + 1, by
    have := hpos_lt k; omega⟩
  let I_sw : Finset (Fin q_sw) := Finset.univ.image idxOf
  have hstd_symm : ∀ (t : ℕ) (ht : t + 1 < Fintype.card V),
      (stdCycle (Fintype.card V) hn).symm ⟨t + 1, ht⟩ = ⟨t, by omega⟩ := by
    intro t ht
    apply (stdCycle (Fintype.card V) hn).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext; simp [stdCycle, Nat.mod_eq_of_lt ht]
  have hslots_antip : ∀ i ∈ I_sw,
      σ (f_sw ((stdCycle (Fintype.card V) hn).symm ⟨i.1 + q_sw, by omega⟩)) = f_sw ⟨i.1, by omega⟩ ∧
      σ (f_sw ((stdCycle (Fintype.card V) hn).symm ⟨i.1, by omega⟩)) = f_sw ⟨i.1 + q_sw, by omega⟩ := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
    have hlt := hpos_lt k
    have hk := hpos_eq k
    have hslot_k := hσ_slots (slots[k.1]'k.2) (List.getElem_mem k.2)
    have hsym1 : (stdCycle (Fintype.card V) hn).symm ⟨pos_sw k + 1, by omega⟩ = ⟨pos_sw k, by omega⟩ :=
      hstd_symm (pos_sw k) (by omega)
    have hsym2 : (stdCycle (Fintype.card V) hn).symm ⟨pos_sw k + 1 + q_sw, by omega⟩ = ⟨pos_sw k + q_sw, by omega⟩ := by
      have heq : pos_sw k + 1 + q_sw = (pos_sw k + q_sw) + 1 := by omega
      simpa [heq] using hstd_symm (pos_sw k + q_sw) (by omega)
    dsimp only [idxOf]
    rw [hsym1, hsym2]
    rcases hsw_orient with hor | hor
    · have h1 := hor (pos_sw k) (by omega)
      have h2 := hor (pos_sw k + 1) hlt
      exact ⟨(congrArg σ (h1.2.trans hk.2.2.1)).trans (hslot_k.1.trans (h2.1.trans hk.2.1).symm),
             (congrArg σ (h1.1.trans hk.1)).trans (hslot_k.2.trans (h2.2.trans hk.2.2.2).symm)⟩
    · have h1 := hor (pos_sw k) (by omega)
      have h2 := hor (pos_sw k + 1) hlt
      exact ⟨(congrArg σ (h1.2.trans hk.1)).trans (hslot_k.2.trans (h2.1.trans hk.2.2.2).symm),
             (congrArg σ (h1.1.trans hk.2.2.1)).trans (hslot_k.1.trans (h2.2.trans hk.2.1).symm)⟩
  rcases greedy_antipodal_c4_merge hn h2q_sw f_sw σ I_sw hσ_disj_sw hslots_antip with
    ⟨S, hSI, hdisj_S, hunion_S, hmerge_S, hpres_S, hfix_S⟩
  let π_S := f_sw.permCongr (antiInv h2q_sw S)
  let σ' := π_S * σ
  let τ_sw' := π_S * τ_sw
  have hσ'_merge : ∀ s ∈ slots, σ'.SameCycle s.b s.b' := by
    intro s hs
    rcases List.mem_iff_getElem.mp hs with ⟨k, hk, rfl⟩
    have hm := hmerge_S (idxOf ⟨k, hk⟩) (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
    have hlt := hpos_lt ⟨k, hk⟩
    have hpk := hpos_eq ⟨k, hk⟩
    dsimp only [idxOf] at hm
    rcases hsw_orient with hor | hor
    · have h2 := hor (pos_sw ⟨k, hk⟩ + 1) hlt
      have hb1 : f_sw ⟨pos_sw ⟨k, hk⟩ + 1, by omega⟩ = (slots[k]'hk).b := h2.1.trans hpk.2.1
      have hb2 : f_sw ⟨pos_sw ⟨k, hk⟩ + 1 + q_sw, by omega⟩ = (slots[k]'hk).b' := h2.2.trans hpk.2.2.2
      rwa [hb1, hb2] at hm
    · have h2 := hor (pos_sw ⟨k, hk⟩ + 1) hlt
      have hb1 : f_sw ⟨pos_sw ⟨k, hk⟩ + 1, by omega⟩ = (slots[k]'hk).b' := h2.1.trans hpk.2.2.2
      have hb2 : f_sw ⟨pos_sw ⟨k, hk⟩ + 1 + q_sw, by omega⟩ = (slots[k]'hk).b := h2.2.trans hpk.2.1
      rw [hb1, hb2] at hm
      exact hm.symm
  have hσ'_fix : ∀ x : V, (∀ s ∈ slots, x ≠ s.a ∧ x ≠ s.a') → σ' x = σ x := by
    intro x hx
    apply (hfix_S x ?_).1
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
    have hlt := hpos_lt k
    have hk := hpos_eq k
    have hxk := hx (slots[k.1]'k.2) (List.getElem_mem k.2)
    have hsym1 : (stdCycle (Fintype.card V) hn).symm ⟨pos_sw k + 1, by omega⟩ = ⟨pos_sw k, by omega⟩ :=
      hstd_symm (pos_sw k) (by omega)
    have hsym2 : (stdCycle (Fintype.card V) hn).symm ⟨pos_sw k + 1 + q_sw, by omega⟩ = ⟨pos_sw k + q_sw, by omega⟩ := by
      have heq : pos_sw k + 1 + q_sw = (pos_sw k + q_sw) + 1 := by omega
      simpa [heq] using hstd_symm (pos_sw k + q_sw) (by omega)
    dsimp only [idxOf]
    rw [hsym1, hsym2]
    rcases hsw_orient with hor | hor
    · have h1 := hor (pos_sw k) (by omega)
      have ha1 : f_sw ⟨pos_sw k, by omega⟩ = (slots[k.1]'k.2).a' := h1.1.trans hk.1
      have ha2 : f_sw ⟨pos_sw k + q_sw, by omega⟩ = (slots[k.1]'k.2).a := h1.2.trans hk.2.2.1
      rw [ha1, ha2]; exact ⟨hxk.2, hxk.1⟩
    · have h1 := hor (pos_sw k) (by omega)
      have ha1 : f_sw ⟨pos_sw k, by omega⟩ = (slots[k.1]'k.2).a := h1.1.trans hk.2.2.1
      have ha2 : f_sw ⟨pos_sw k + q_sw, by omega⟩ = (slots[k.1]'k.2).a' := h1.2.trans hk.1
      rw [ha1, ha2]; exact ⟨hxk.1, hxk.2⟩
  have hdisj_σ'_0 : Disjoint (permGraph σ') (permGraph τ_0) := by
    have hsubU : permGraph σ' ⊆ permGraph σ ∪ permGraph τ_sw := by
      rw [← hunion_S]; exact Finset.subset_union_left
    exact Disjoint.mono_left hsubU (Finset.disjoint_union_left.mpr ⟨hσ_disj_0, by rwa [← hC_sw_eq, ← hC_0_eq]⟩)
  have hdisj_σ'_1 : Disjoint (permGraph σ') (permGraph τ_1) := by
    have hsubU : permGraph σ' ⊆ permGraph σ ∪ permGraph τ_sw := by
      rw [← hunion_S]; exact Finset.subset_union_left
    exact Disjoint.mono_left hsubU (Finset.disjoint_union_left.mpr ⟨hσ_disj_1, by rwa [← hC_sw_eq, ← hC_1_eq]⟩)
  have hdisj_sw'_0 : Disjoint (permGraph τ_sw') (permGraph τ_0) := by
    have hsubU : permGraph τ_sw' ⊆ permGraph σ ∪ permGraph τ_sw := by
      rw [← hunion_S]; exact Finset.subset_union_right
    exact Disjoint.mono_left hsubU (Finset.disjoint_union_left.mpr ⟨hσ_disj_0, by rwa [← hC_sw_eq, ← hC_0_eq]⟩)
  have hdisj_sw'_1 : Disjoint (permGraph τ_sw') (permGraph τ_1) := by
    have hsubU : permGraph τ_sw' ⊆ permGraph σ ∪ permGraph τ_sw := by
      rw [← hunion_S]; exact Finset.subset_union_right
    exact Disjoint.mono_left hsubU (Finset.disjoint_union_left.mpr ⟨hσ_disj_1, by rwa [← hC_sw_eq, ← hC_1_eq]⟩)
  have hdisj_0_1' : Disjoint (permGraph τ_0) (permGraph τ_1) := by rwa [← hC_0_eq, ← hC_1_eq]
  let U_all := permGraph σ ∪ C_sw ∪ C_par0 ∪ C_par1
  have hpermCongr_mul : ∀ (f : Fin (Fintype.card V) ≃ V) (π1 π2 : Equiv.Perm (Fin (Fintype.card V))),
      f.permCongr (π1 * π2) = f.permCongr π1 * f.permCongr π2 := by
    intro f π1 π2; ext x; simp [Equiv.permCongr_apply]
  have hpermCongr_swap : ∀ (f : Fin (Fintype.card V) ≃ V) (x y : Fin (Fintype.card V)),
      f.permCongr (Equiv.swap x y) = Equiv.swap (f x) (f y) := by
    intro f x y; ext z; simp only [Equiv.permCongr_apply]
    by_cases h1 : z = f x
    · subst h1; simp [Equiv.swap_apply_left]
    · by_cases h2 : z = f y
      · subst h2; simp [Equiv.swap_apply_right]
      · have hx : f.symm z ≠ x := fun h => h1 (by rw [← h, Equiv.apply_symm_apply])
        have hy : f.symm z ≠ y := fun h => h2 (by rw [← h, Equiv.apply_symm_apply])
        rw [Equiv.swap_apply_of_ne_of_ne hx hy, Equiv.apply_symm_apply,
            Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hunion_even : permGraph σ' ∪ permGraph τ_sw' ∪ C_par0 ∪ C_par1 = U_all := by
    dsimp only [U_all, σ', τ_sw', τ_sw, π_S]
    rw [hunion_S, ← hC_sw_eq]
  by_cases hSeven : Even S.card
  · refine ⟨σ', permGraph τ_sw', C_par0, C_par1,
      hdisj_S, by rwa [← hC_0_eq] at hdisj_σ'_0, by rwa [← hC_1_eq] at hdisj_σ'_1,
      by rwa [← hC_0_eq] at hdisj_sw'_0, by rwa [← hC_1_eq] at hdisj_sw'_1, hdisj_0_1,
      hunion_even, ?_, ?_, ?_, hσ'_merge, hpres_S, hσ'_fix⟩
    · apply isDirHamiltonCycle_of_sameCycle τ_sw' hcardV
      · change permGraph τ_sw' ⊆ U_all
        rw [← hunion_even]
        exact Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      · have hEq : τ_sw' = f_sw.permCongr (antiInv h2q_sw S * stdCycle (Fintype.card V) hn) := by
          dsimp only [τ_sw', τ_sw, π_S]
          rw [hpermCongr_mul]
        rw [hEq]
        exact antipodal_permCongr_sameCycle hn h2q_sw f_sw S hSeven
    · exact ⟨hcardV, Finset.subset_union_right.trans Finset.subset_union_left, hC_par0_cyc.2.2⟩
    · exact ⟨hcardV, Finset.subset_union_right, hC_par1_cyc.2.2⟩
  · have hτ_sw_a0 : τ_sw a0 = b0 := (mem_permGraph τ_sw a0 b0).mp (hC_sw_eq ▸ hab0_sw)
    have hτ_sw_a1 : τ_sw a1 = b1 := (mem_permGraph τ_sw a1 b1).mp (hC_sw_eq ▸ ha1b1_sw)
    have hτ_sw_a2 : τ_sw a2 = b2 := (mem_permGraph τ_sw a2 b2).mp (hC_sw_eq ▸ ha2b2_sw)
    have hnot_I_k33 : ∀ x ∈ ({a0, a1, a2} : Finset V),
        ∀ i ∈ I_sw, x ≠ f_sw ((stdCycle (Fintype.card V) hn).symm ⟨i.1, by omega⟩) ∧
          x ≠ f_sw ((stdCycle (Fintype.card V) hn).symm ⟨i.1 + q_sw, by omega⟩) := by
      intro x hx i hi
      rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
      have hlt := hpos_lt k
      have hk := hpos_eq k
      have hsym1 : (stdCycle (Fintype.card V) hn).symm ⟨pos_sw k + 1, by omega⟩ = ⟨pos_sw k, by omega⟩ :=
        hstd_symm (pos_sw k) (by omega)
      have hsym2 : (stdCycle (Fintype.card V) hn).symm ⟨pos_sw k + 1 + q_sw, by omega⟩ = ⟨pos_sw k + q_sw, by omega⟩ := by
        have heq : pos_sw k + 1 + q_sw = (pos_sw k + q_sw) + 1 := by omega
        simpa [heq] using hstd_symm (pos_sw k + q_sw) (by omega)
      dsimp only [idxOf]
      rw [hsym1, hsym2]
      have hx_not_s : x ≠ (slots[k.1]'k.2).a' ∧ x ≠ (slots[k.1]'k.2).a := by
        have hns := ha_not_slots x hx (slots[k.1]'k.2) (List.getElem_mem k.2)
        exact ⟨fun h => hns (by simp [C4Slot.verts, h]), fun h => hns (by simp [C4Slot.verts, h])⟩
      rcases hsw_orient with hor | hor
      · have h1 := hor (pos_sw k) (by omega)
        have ha1 : f_sw ⟨pos_sw k, by omega⟩ = (slots[k.1]'k.2).a' := h1.1.trans hk.1
        have ha2 : f_sw ⟨pos_sw k + q_sw, by omega⟩ = (slots[k.1]'k.2).a := h1.2.trans hk.2.2.1
        rw [ha1, ha2]; exact hx_not_s
      · have h1 := hor (pos_sw k) (by omega)
        have ha1 : f_sw ⟨pos_sw k, by omega⟩ = (slots[k.1]'k.2).a := h1.1.trans hk.2.2.1
        have ha2 : f_sw ⟨pos_sw k + q_sw, by omega⟩ = (slots[k.1]'k.2).a' := h1.2.trans hk.1
        rw [ha1, ha2]; exact ⟨hx_not_s.2, hx_not_s.1⟩
    have hτ_sw'_a0 : τ_sw' a0 = b0 := by
      rw [(hfix_S a0 (hnot_I_k33 a0 (by simp))).2]; exact hτ_sw_a0
    have hτ_sw'_a1 : τ_sw' a1 = b1 := by
      rw [(hfix_S a1 (hnot_I_k33 a1 (by simp))).2]; exact hτ_sw_a1
    have hτ_sw'_a2 : τ_sw' a2 = b2 := by
      rw [(hfix_S a2 (hnot_I_k33 a2 (by simp))).2]; exact hτ_sw_a2
    have hτ0_a0 : τ_0 a0 = b1 := (mem_permGraph τ_0 a0 b1).mp (hC_0_eq ▸ ha0b1_0)
    have hτ0_a1 : τ_0 a1 = b2 := (mem_permGraph τ_0 a1 b2).mp (hC_0_eq ▸ ha1b2_0)
    have hτ0_a2 : τ_0 a2 = b0 := (mem_permGraph τ_0 a2 b0).mp (hC_0_eq ▸ ha2b0_0)
    have hτ1_a0 : τ_1 a0 = b2 := (mem_permGraph τ_1 a0 b2).mp (hC_1_eq ▸ ha0b2_1)
    have hτ1_a1 : τ_1 a1 = b0 := (mem_permGraph τ_1 a1 b0).mp (hC_1_eq ▸ ha1b0_1)
    have hτ1_a2 : τ_1 a2 = b1 := (mem_permGraph τ_1 a2 b1).mp (hC_1_eq ▸ ha2b1_1)
    rcases k33_swap_left τ_sw' τ_0 τ_1 a0 a1 a2 b0 b1 b2
        hdisj_sw'_0 hdisj_sw'_1 hdisj_0_1' hb01 hb02
        ⟨hτ_sw'_a0, hτ_sw'_a1, hτ_sw'_a2⟩
        ⟨hτ0_a0, hτ0_a1, hτ0_a2⟩
        ⟨hτ1_a0, hτ1_a1, hτ1_a2⟩ with ⟨hk_01, hk_02, hk_12, hk_union⟩
    let τ_sw'' := Equiv.swap b1 b2 * τ_sw'
    let τ_0' := Equiv.swap b1 b2 * τ_0
    let τ_1' := Equiv.swap b1 b2 * τ_1
    have hτ0'_c0 : τ_0' c0' = d1' := by
      have h1 : τ_0 c0' = d1' := (mem_permGraph τ_0 c0' d1').mp (hC_0_eq ▸ hc0d1_0)
      dsimp only [τ_0']
      rw [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_of_ne_of_ne hd1'_b1 hd1'_b2]
    have hτ0'_c1 : τ_0' c1' = d0' := by
      have h1 : τ_0 c1' = d0' := (mem_permGraph τ_0 c1' d0').mp (hC_0_eq ▸ hc1d0_0)
      dsimp only [τ_0']
      rw [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_of_ne_of_ne hd0'_b1 hd0'_b2]
    have hτ1'_c0 : τ_1' c0' = d0' := by
      have h1 : τ_1 c0' = d0' := (mem_permGraph τ_1 c0' d0').mp (hC_1_eq ▸ hc0d0_1)
      dsimp only [τ_1']
      rw [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_of_ne_of_ne hd0'_b1 hd0'_b2]
    have hτ1'_c1 : τ_1' c1' = d1' := by
      have h1 : τ_1 c1' = d1' := (mem_permGraph τ_1 c1' d1').mp (hC_1_eq ▸ hc1d1_1)
      dsimp only [τ_1']
      rw [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_of_ne_of_ne hd1'_b1 hd1'_b2]
    rcases c4_swap_left τ_0' τ_1' c0' c1' d1' d0' hk_12 hτ0'_c0 hτ0'_c1 hτ1'_c0 hτ1'_c1 with
      ⟨hc4_disj, hc4_union, _⟩
    let τ_0'' := Equiv.swap d1' d0' * τ_0'
    let τ_1'' := Equiv.swap d1' d0' * τ_1'
    have h3_union : permGraph τ_sw'' ∪ permGraph τ_0'' ∪ permGraph τ_1'' =
        permGraph τ_sw' ∪ permGraph τ_0 ∪ permGraph τ_1 := by
      rw [Finset.union_assoc, hc4_union, ← Finset.union_assoc, hk_union]
    have hall_union : permGraph σ' ∪ permGraph τ_sw'' ∪ permGraph τ_0'' ∪ permGraph τ_1'' = U_all := by
      have h1 : permGraph σ' ∪ permGraph τ_sw'' ∪ permGraph τ_0'' ∪ permGraph τ_1'' =
          permGraph σ' ∪ (permGraph τ_sw'' ∪ permGraph τ_0'' ∪ permGraph τ_1'') := by
        simp [Finset.union_assoc]
      rw [h1, h3_union]
      have h2 : permGraph σ' ∪ (permGraph τ_sw' ∪ permGraph τ_0 ∪ permGraph τ_1) =
          permGraph σ' ∪ permGraph τ_sw' ∪ C_par0 ∪ C_par1 := by
        rw [← hC_0_eq, ← hC_1_eq]; simp [Finset.union_assoc]
      rw [h2, hunion_even]
    have hdisj_σ'_all3 : Disjoint (permGraph σ') (permGraph τ_sw'' ∪ permGraph τ_0'' ∪ permGraph τ_1'') := by
      rw [h3_union]
      exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdisj_S, hdisj_σ'_0⟩, hdisj_σ'_1⟩
    have hdisj_sw''_01 : Disjoint (permGraph τ_sw'') (permGraph τ_0'' ∪ permGraph τ_1'') := by
      rw [hc4_union]
      exact Finset.disjoint_union_right.mpr ⟨hk_01, hk_02⟩
    have hHC_sw'' : IsDirHamiltonCycle U_all (permGraph τ_sw'') := by
      apply isDirHamiltonCycle_of_sameCycle τ_sw'' hcardV
      · rw [← hall_union]
        exact Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      · let p_k33 : Fin q_sw := ⟨1, by omega⟩
        have hp_not_S : p_k33 ∉ S := by
          intro hpS
          rcases Finset.mem_image.mp (hSI hpS) with ⟨k, _, hkEq⟩
          have hv : pos_sw k + 1 = 1 := congrArg Fin.val hkEq
          have hge2 := hpos_ge k
          omega
        have hswap_eq : Equiv.swap b1 b2 = Equiv.swap (f_sw ⟨p_k33.1, by omega⟩) (f_sw ⟨p_k33.1 + q_sw, by omega⟩) := by
          rcases hsw_orient with hor | hor
          · have h := hor 1 hp1_sw_len2; rw [h.1, h.2, hp1_sw_1, hp2_sw_1]
          · have h := hor 1 hp1_sw_len2; rw [h.1, h.2, hp1_sw_1, hp2_sw_1, Equiv.swap_comm]
        have hτ_eq : τ_sw'' = f_sw.permCongr (antiInv h2q_sw (insert p_k33 S) * stdCycle (Fintype.card V) hn) := by
          dsimp only [τ_sw'', τ_sw', τ_sw, π_S]
          rw [antiInv_insert h2q_sw hp_not_S, mul_assoc, hpermCongr_mul, hpermCongr_swap,
              hpermCongr_mul, hswap_eq]
        have hEven_ins : Even (insert p_k33 S).card := by
          rw [Finset.card_insert_of_not_mem hp_not_S]
          rcases Nat.even_or_odd S.card with h | ⟨k, hk⟩
          · exact False.elim (hSeven h)
          · exact ⟨k + 1, by omega⟩
        rw [hτ_eq]
        exact antipodal_permCongr_sameCycle hn h2q_sw f_sw (insert p_k33 S) hEven_ins
    have hHC_par : ∀ (q_p : ℕ) (h2q_p : 2 * q_p ≤ Fintype.card V) (f_p : Fin (Fintype.card V) ≃ V) (hq_ge : L + 2 ≤ q_p),
        ((f_p ⟨1, by omega⟩ = b1 ∧ f_p ⟨1 + q_p, by omega⟩ = b2) ∨
         (f_p ⟨1, by omega⟩ = b2 ∧ f_p ⟨1 + q_p, by omega⟩ = b1)) →
        ((f_p ⟨L + 1, by omega⟩ = d0' ∧ f_p ⟨L + 1 + q_p, by omega⟩ = d1') ∨
         (f_p ⟨L + 1, by omega⟩ = d1' ∧ f_p ⟨L + 1 + q_p, by omega⟩ = d0')) →
        ∀ x y : V, (Equiv.swap d1' d0' * (Equiv.swap b1 b2 * f_p.permCongr (stdCycle (Fintype.card V) hn))).SameCycle x y := by
      intro q_p h2q_p f_p hq_ge hb_or hd_or
      let i1 : Fin q_p := ⟨1, by omega⟩
      let i2 : Fin q_p := ⟨L + 1, by omega⟩
      have hi12 : i2 ≠ i1 := by intro h; have hv := congrArg Fin.val h; dsimp only [i1, i2] at hv; omega
      have hswap1 : Equiv.swap b1 b2 = Equiv.swap (f_p ⟨i1.1, by omega⟩) (f_p ⟨i1.1 + q_p, by omega⟩) := by
        rcases hb_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, Equiv.swap_comm]
      have hswap2 : Equiv.swap d1' d0' = Equiv.swap (f_p ⟨i2.1, by omega⟩) (f_p ⟨i2.1 + q_p, by omega⟩) := by
        rcases hd_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, Equiv.swap_comm]
        · rw [h1, h2]
      have hEq : Equiv.swap d1' d0' * (Equiv.swap b1 b2 * f_p.permCongr (stdCycle (Fintype.card V) hn)) =
          f_p.permCongr (antiInv h2q_p ({i2, i1} : Finset (Fin q_p)) * stdCycle (Fintype.card V) hn) := by
        have hnot1 : i2 ∉ ({i1} : Finset (Fin q_p)) := by simp [hi12]
        have hnot0 : i1 ∉ (∅ : Finset (Fin q_p)) := Finset.not_mem_empty _
        have hs1 : ({i2, i1} : Finset (Fin q_p)) = insert i2 ({i1} : Finset (Fin q_p)) := rfl
        have hs2 : ({i1} : Finset (Fin q_p)) = insert i1 (∅ : Finset (Fin q_p)) := rfl
        rw [hs1, antiInv_insert h2q_p hnot1, hs2, antiInv_insert h2q_p hnot0, antiInv_empty h2q_p,
            mul_one, mul_assoc, hpermCongr_mul, hpermCongr_swap, hpermCongr_mul,
            hpermCongr_swap, hswap1, hswap2]
      have hEven2 : Even ({i2, i1} : Finset (Fin q_p)).card := by
        rw [Finset.card_pair hi12]; exact ⟨1, rfl⟩
      rw [hEq]
      exact antipodal_permCongr_sameCycle hn h2q_p f_p {i2, i1} hEven2
    have hHC_0'' : IsDirHamiltonCycle U_all (permGraph τ_0'') := by
      apply isDirHamiltonCycle_of_sameCycle τ_0'' hcardV
      · rw [← hall_union]; exact Finset.subset_union_right.trans Finset.subset_union_left
      · exact hHC_par q_0 h2q_0 f_0 hq_0_ge h0_b h0_d
    have hHC_1'' : IsDirHamiltonCycle U_all (permGraph τ_1'') := by
      apply isDirHamiltonCycle_of_sameCycle τ_1'' hcardV
      · rw [← hall_union]; exact Finset.subset_union_right
      · exact hHC_par q_1 h2q_1 f_1 hq_1_ge h1_b h1_d
    refine ⟨σ', permGraph τ_sw'', permGraph τ_0'', permGraph τ_1'',
      Disjoint.mono_right (Finset.subset_union_left.trans Finset.subset_union_left) hdisj_σ'_all3,
      Disjoint.mono_right (Finset.subset_union_right.trans Finset.subset_union_left) hdisj_σ'_all3,
      Disjoint.mono_right Finset.subset_union_right hdisj_σ'_all3,
      Disjoint.mono_right Finset.subset_union_left hdisj_sw''_01,
      Disjoint.mono_right Finset.subset_union_right hdisj_sw''_01,
      hc4_disj, hall_union, hHC_sw'', hHC_0'', hHC_1'', hσ'_merge, hpres_S, hσ'_fix⟩

set_option maxHeartbeats 2000000 in
/-- Builds a self-contained switching triple `(C_sw, C_par0, C_par1)` of pairwise arc-disjoint
directed Hamilton cycles in `D_avail`, with full `C_4`-slot merging + `K_{3,3} + C_4` parity repair. -/
theorem build_switch_triple {L m : ℕ} (hL : 0 < L) (hL7 : 7 ≤ L)
    {α ν τ ε d η γ : ℝ} (hα : 0 < α) (hν : 0 < ν) (hτ : 0 < τ) (hε : 0 < ε) (hd : 0 < d) (hd1 : d < 1)
    (hγ_pos : 0 < γ) (hγ_le_α : γ ≤ α) (hγ_le_d : γ ≤ d)
    (hτα : τ ≤ α / 8) (hντ : ν ≤ τ)
    (hε_small : ε ≤ ν * γ / (1024 * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ)))
    (hε_half : ε ≤ 1 / 2)
    (hε_cube : 24 * ε ≤ d * d * d / 8)
    (hε_out : ε ≤ mergeEps d / 128) (hγ_out : γ ≤ mergeEps d / 8)
    (hη_eps : η + 2 / (m : ℝ) ≤ ε * ε)
    (hη_out : η + 2 / (m : ℝ) ≤ (mergeEps d) * (mergeEps d) / 16)
    (hη_d : η + 2 / (m : ℝ) ≤ d / 16)
    (hcardV : 3 ≤ Fintype.card V)
    {D D_avail : Finset (V × V)} (hD_loopless : IsLooplessDigraph D) (hsub : D_avail ⊆ D)
    {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)}
    (hsetup : IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R)
    (hD_deg : ∀ v : V, (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) + 2 ≤ (dOut D_avail v : ℝ) ∧
      (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) + 2 ≤ (dIn D_avail v : ℝ))
    (hdiff : ∀ v : V, (dOut (D \ D_avail) v : ℝ) ≤ η * (m : ℝ) ∧
      (dIn (D \ D_avail) v : ℝ) ≤ η * (m : ℝ))
    (hm : 64 / γ ≤ (m : ℝ)) (hm_d3 : 64 / (d * d * d) ≤ (m : ℝ))
    (hm_merge : 2 * mergeM0 hd hd1 ≤ m)
    (j0 : Fin L) (slots : List (C4Slot V L))
    (hslots_cl : ∀ s ∈ slots,
      s.a ∈ Vc s.cl ∧ s.a' ∈ Vc s.cl ∧
      s.b ∈ Vc (cycSucc hL s.cl) ∧ s.b' ∈ Vc (cycSucc hL s.cl) ∧
      s.a ≠ s.a' ∧ s.b ≠ s.b' ∧
      (s.a', s.b) ∈ D_avail ∧ (s.a, s.b') ∈ D_avail)
    (hslots_pw_disj : slots.Pairwise (fun s1 s2 => Disjoint s1.verts s2.verts))
    (hslots_gaps : ∀ (idx : ℕ) (hidx : idx < slots.length),
      let prev_cl := if h0 : idx = 0 then j0 else (slots[idx - 1]'(by omega)).cl
      4 ≤ cycDistPos hL prev_cl (slots[idx]'hidx).cl)
    (B_slot B_round : ℕ)
    (hASV_bd : ∀ j : Fin L, ((slots.foldr (fun s acc => s.verts ∪ acc) ∅) ∩ Vc j).card ≤ B_slot)
    (hspan_bd : totalSlotSpan hL j0 slots ≤ B_round * L + 2)
    (hB_cap : (B_slot + 2 * B_round + 12 : ℝ) ≤ (γ / 8) * (m : ℝ)) :
    ∃ (C_sw C_par0 C_par1 : Finset (V × V)),
      C_sw ⊆ D_avail ∧ C_par0 ⊆ D_avail ∧ C_par1 ⊆ D_avail ∧
      Disjoint C_sw C_par0 ∧ Disjoint C_sw C_par1 ∧ Disjoint C_par0 C_par1 ∧
      IsDirHamiltonCycle D_avail C_sw ∧
      IsDirHamiltonCycle D_avail C_par0 ∧
      IsDirHamiltonCycle D_avail C_par1 ∧
      ∀ σ : Equiv.Perm V,
        Disjoint (permGraph σ) (C_sw ∪ C_par0 ∪ C_par1) →
        (∀ s ∈ slots, σ s.a = s.b ∧ σ s.a' = s.b') →
        ∃ (σ' : Equiv.Perm V) (H0 H1 H2 : Finset (V × V)),
          Disjoint (permGraph σ') H0 ∧ Disjoint (permGraph σ') H1 ∧ Disjoint (permGraph σ') H2 ∧
          Disjoint H0 H1 ∧ Disjoint H0 H2 ∧ Disjoint H1 H2 ∧
          permGraph σ' ∪ H0 ∪ H1 ∪ H2 = permGraph σ ∪ C_sw ∪ C_par0 ∪ C_par1 ∧
          IsDirHamiltonCycle (permGraph σ ∪ C_sw ∪ C_par0 ∪ C_par1) H0 ∧
          IsDirHamiltonCycle (permGraph σ ∪ C_sw ∪ C_par0 ∪ C_par1) H1 ∧
          IsDirHamiltonCycle (permGraph σ ∪ C_sw ∪ C_par0 ∪ C_par1) H2 ∧
          (∀ s ∈ slots, σ'.SameCycle s.b s.b') ∧
          (∀ u v : V, σ.SameCycle u v → σ'.SameCycle u v) ∧
          (∀ x : V, (∀ s ∈ slots, x ≠ s.a ∧ x ≠ s.a') → σ' x = σ x) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by have : 0 < 64 / γ := (by positivity); linarith
  have hεd : 24 * ε ≤ d := by
    have : d * d * d / 8 ≤ d := by nlinarith only [hd, hd1]
    linarith
  have hε6 : 6 * ε ≤ 1 := by linarith
  have hm_d8 : 8 / d ≤ (m : ℝ) := by
    have : 8 / d ≤ 64 / γ := by
      rw [div_le_div_iff₀ hd hγ_pos]; nlinarith only [hγ_le_d, hd, hγ_pos]
    linarith
  have hη_le_eff : η ≤ η + 2 / (m : ℝ) := by have : 0 ≤ 2 / (m : ℝ) := (by positivity); linarith
  let AllSlotVerts : Finset V := slots.foldr (fun s acc => s.verts ∪ acc) ∅
  have hmem_ASV : ∀ x : V, x ∈ AllSlotVerts ↔ ∃ s ∈ slots, x ∈ s.verts :=
    mem_foldr_verts slots
  have hASV_d8 : ∀ j : Fin L, ((AllSlotVerts ∩ Vc j).card : ℝ) ≤ (d / 8) * (m : ℝ) := by
    intro j
    have h1 : ((AllSlotVerts ∩ Vc j).card : ℝ) ≤ (B_slot : ℝ) := by exact_mod_cast hASV_bd j
    nlinarith only [h1, hB_cap, hγ_le_d, hm_pos]
  -- 1. Find `K_{3,3} ⊔ C_4` gadget in `D_avail` at `j0 -> cycSucc hL j0` avoiding `AllSlotVerts`
  rcases exists_k33_c4_gadget hL hε hd hd1 hε6 hε_cube (hη_le_eff.trans hη_eps) hm_d3
      hsub hsetup hdiff AllSlotVerts hASV_d8 j0 with
    ⟨a0, a1, a2, c0, c1, b0, b1, b2, d0, d1, hA_sub, hB_sub, hA_nd, hB_nd, hK33, hC4⟩
  have hVc_disj := hsetup.2.2.1
  have hV0_disj := hsetup.2.2.2.1
  have hsucc_ne : ∀ i : Fin L, cycSucc hL i ≠ i := fun i hEq =>
    hsetup.2.2.2.2.2.2.1 (i, cycSucc hL i) (hsetup.2.2.2.2.2.2.2.2.2.2.1 i) hEq.symm
  -- Unpack gadget memberships and distinctness
  have ha0V : a0 ∈ Vc j0 := (Finset.mem_sdiff.mp (hA_sub (by simp))).1
  have ha1V : a1 ∈ Vc j0 := (Finset.mem_sdiff.mp (hA_sub (by simp))).1
  have ha2V : a2 ∈ Vc j0 := (Finset.mem_sdiff.mp (hA_sub (by simp))).1
  have hc0V : c0 ∈ Vc j0 := (Finset.mem_sdiff.mp (hA_sub (by simp))).1
  have hc1V : c1 ∈ Vc j0 := (Finset.mem_sdiff.mp (hA_sub (by simp))).1
  have hb0V : b0 ∈ Vc (cycSucc hL j0) := (Finset.mem_sdiff.mp (hB_sub (by simp))).1
  have hb1V : b1 ∈ Vc (cycSucc hL j0) := (Finset.mem_sdiff.mp (hB_sub (by simp))).1
  have hb2V : b2 ∈ Vc (cycSucc hL j0) := (Finset.mem_sdiff.mp (hB_sub (by simp))).1
  have hd0V : d0 ∈ Vc (cycSucc hL j0) := (Finset.mem_sdiff.mp (hB_sub (by simp))).1
  have hd1V : d1 ∈ Vc (cycSucc hL j0) := (Finset.mem_sdiff.mp (hB_sub (by simp))).1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hA_nd hB_nd
  have ha01 : a0 ≠ a1 := hA_nd.1.1
  have ha02 : a0 ≠ a2 := hA_nd.1.2.1
  have ha12 : a1 ≠ a2 := hA_nd.2.1.1
  have hc01 : c0 ≠ c1 := hA_nd.2.2.2.1
  have hb01 : b0 ≠ b1 := hB_nd.1.1
  have hb02 : b0 ≠ b2 := hB_nd.1.2.1
  have hb12 : b1 ≠ b2 := hB_nd.2.1.1
  have hd01 : d0 ≠ d1 := hB_nd.2.2.2.1
  -- 2. Build `C_sw` containing `Path 1` (`a1 -> b1 -> ...`), `Path 2` (`a2 -> b2 -> ...`), and `(a0, b0)`
  set Extra_sw : Finset V := {a0, b0, c0, c1, d0, d1}
  have hExtra_sw_disj : Disjoint Extra_sw {a1, a2, b1, b2} := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Extra_sw, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    have hAB : ∀ u ∈ Vc j0, ∀ v ∈ Vc (cycSucc hL j0), u ≠ v := fun u hu v hv hEq =>
      Finset.disjoint_left.mp (hVc_disj _ _ (hsucc_ne j0)) hv (hEq ▸ hu)
    rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hx2 with h | h | h | h
    · exact ha01 h
    · exact ha02 h
    · exact hAB _ ha0V _ hb1V h
    · exact hAB _ ha0V _ hb2V h
    · exact (hAB _ ha1V _ hb0V).symm h
    · exact (hAB _ ha2V _ hb0V).symm h
    · exact hb01 h
    · exact hb02 h
    · exact hA_nd.2.1.2.1 h.symm
    · exact hA_nd.2.2.1.1 h.symm
    · exact hAB _ hc0V _ hb1V h
    · exact hAB _ hc0V _ hb2V h
    · exact hA_nd.2.1.2.2 h.symm
    · exact hA_nd.2.2.1.2 h.symm
    · exact hAB _ hc1V _ hb1V h
    · exact hAB _ hc1V _ hb2V h
    · exact (hAB _ ha1V _ hd0V).symm h
    · exact (hAB _ ha2V _ hd0V).symm h
    · exact hB_nd.2.1.2.1 h.symm
    · exact hB_nd.2.2.1.1 h.symm
    · exact (hAB _ ha1V _ hd1V).symm h
    · exact (hAB _ ha2V _ hd1V).symm h
    · exact hB_nd.2.1.2.2 h.symm
    · exact hB_nd.2.2.1.2 h.symm
  have hslots_disj_start : ∀ s ∈ slots, Disjoint s.verts {a1, a2, b1, b2} := by
    intro s hs; rw [Finset.disjoint_left]; intro x hxs hx4
    have hxASV : x ∈ AllSlotVerts := (hmem_ASV x).mpr ⟨s, hs, hxs⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
    rcases hx4 with rfl | rfl | rfl | rfl
    · exact (Finset.mem_sdiff.mp (hA_sub (by simp))).2 hxASV
    · exact (Finset.mem_sdiff.mp (hA_sub (by simp))).2 hxASV
    · exact (Finset.mem_sdiff.mp (hB_sub (by simp))).2 hxASV
    · exact (Finset.mem_sdiff.mp (hB_sub (by simp))).2 hxASV
  have hslots_disj_extra : ∀ s ∈ slots, Disjoint s.verts Extra_sw := by
    intro s hs; rw [Finset.disjoint_left]; intro x hxs hxE
    have hxASV : x ∈ AllSlotVerts := (hmem_ASV x).mpr ⟨s, hs, hxs⟩
    simp only [Extra_sw, Finset.mem_insert, Finset.mem_singleton] at hxE
    rcases hxE with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Finset.mem_sdiff.mp (hA_sub (by simp))).2 hxASV
    · exact (Finset.mem_sdiff.mp (hB_sub (by simp))).2 hxASV
    · exact (Finset.mem_sdiff.mp (hA_sub (by simp))).2 hxASV
    · exact (Finset.mem_sdiff.mp (hA_sub (by simp))).2 hxASV
    · exact (Finset.mem_sdiff.mp (hB_sub (by simp))).2 hxASV
    · exact (Finset.mem_sdiff.mp (hB_sub (by simp))).2 hxASV
  have hExtra_sw_card : ∀ j : Fin L, (Extra_sw ∩ Vc j).card ≤ 6 := fun j =>
    (Finset.card_le_card Finset.inter_subset_left).trans (by
      unfold Extra_sw
      calc ({a0, b0, c0, c1, d0, d1} : Finset V).card
        ≤ ({b0, c0, c1, d0, d1} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({c0, c1, d0, d1} : Finset V).card + 2 := by have := Finset.card_insert_le b0 {c0, c1, d0, d1}; omega
        _ ≤ ({c1, d0, d1} : Finset V).card + 3 := by have := Finset.card_insert_le c0 {c1, d0, d1}; omega
        _ ≤ ({d0, d1} : Finset V).card + 4 := by have := Finset.card_insert_le c1 {d0, d1}; omega
        _ ≤ ({d1} : Finset V).card + 5 := by have := Finset.card_insert_le d0 {d1}; omega
        _ = 6 := by simp)
  rcases build_lockstep_slot_paths hL hε hd hd1 hεd hε6 (hη_le_eff.trans hη_eps) hm_d8
      hsub hsetup hdiff j0 a1 a2 b1 b2 ha1V ha2V hb1V hb2V ha12 hb12
      (hK33 a1 (by simp) b1 (by simp)) (hK33 a2 (by simp) b2 (by simp))
      Extra_sw hExtra_sw_disj slots hslots_cl hslots_disj_start hslots_disj_extra
      hslots_pw_disj hslots_gaps B_slot B_round hASV_bd hspan_bd
      (fun j => by
        have h1 : ((Extra_sw ∩ Vc j).card : ℝ) ≤ 6 := by exact_mod_cast hExtra_sw_card j
        nlinarith only [h1, hB_cap, hγ_le_d, hm_pos]) with
    ⟨p1_sw, p2_sw, pos_sw, hlen_sw, hlen_sw2, hnd1_sw, hnd2_sw, hp12_sw, hp1E_sw, hp2E_sw,
     hstart_sw, hpos_sw, hedg_sw, hp1V0_sw, hp2V0_sw, hcap_sw⟩
  rcases close_two_paths_plus_edge hL hα hν hτ hε hd hd1 hγ_pos hγ_le_α hγ_le_d
      hτα hντ hε_small hε_half hε_out hγ_out (hη_le_eff.trans hη_out) (hη_le_eff.trans hη_d)
      hcardV hD_loopless hsub hsetup
      (fun v => ⟨by linarith [(hD_deg v).1], by linarith [(hD_deg v).2]⟩)
      hdiff hm hm_merge p1_sw p2_sw a0 b0 j0 hnd1_sw hnd2_sw hp12_sw ha0V hb0V
      (hK33 a0 (by simp) b0 (by simp))
      ⟨fun h => hp1E_sw a0 h (by simp [Extra_sw]), fun h => hp2E_sw a0 h (by simp [Extra_sw])⟩
      ⟨fun h => hp1E_sw b0 h (by simp [Extra_sw]), fun h => hp2E_sw b0 h (by simp [Extra_sw])⟩
      hedg_sw hp1V0_sw hp2V0_sw
      (fun j => by
        have hsubU : (p1_sw.toFinset ∪ p2_sw.toFinset ∪ {a0, b0}) ∩ Vc j ⊆
            ((p1_sw.toFinset ∪ p2_sw.toFinset) ∩ Vc j) ∪ {a0, b0} := by
          intro x hx; simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢
          rcases hx.1 with h1 | h2
          · left; exact ⟨h1, hx.2⟩
          · right; exact h2
        have hc : ((p1_sw.toFinset ∪ p2_sw.toFinset ∪ {a0, b0}) ∩ Vc j).card ≤ 2 * B_round + 6 := by
          have h1 := (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
          have h2 := hcap_sw j
          have h3 : ({a0, b0} : Finset V).card ≤ 2 :=
            (Finset.card_insert_le _ _).trans (by simp)
          omega
        have hcr : (((p1_sw.toFinset ∪ p2_sw.toFinset ∪ {a0, b0}) ∩ Vc j).card : ℝ) ≤ (2 * B_round + 6 : ℝ) := by
          exact_mod_cast hc
        linarith) with ⟨C_sw, hC_sw, hp1_sub_sw, hp2_sub_sw, hab0_sw⟩
  -- Helper: removing a 1-regular cycle `C` from `D_avail` increases `dOut`/`dIn` of `D \ D_avail` by at most 1
  have hdiff_sdiff_hc : ∀ (Av C : Finset (V × V)) (η0 : ℝ),
      Av ⊆ D → IsDirHamiltonCycle Av C →
      (∀ v : V, (dOut (D \ Av) v : ℝ) ≤ η0 * (m : ℝ) ∧ (dIn (D \ Av) v : ℝ) ≤ η0 * (m : ℝ)) →
      ∀ v : V, (dOut (D \ (Av \ C)) v : ℝ) ≤ (η0 + 1 / (m : ℝ)) * (m : ℝ) ∧
        (dIn (D \ (Av \ C)) v : ℝ) ≤ (η0 + 1 / (m : ℝ)) * (m : ℝ) := by
    intro Av C η0 hAv_sub hC hdiff0 v
    have hC1 : dOut C v = 1 ∧ dIn C v = 1 := by
      rcases hC.2.2 with ⟨g, hCg⟩
      have hn : 0 < Fintype.card V := by have := hC.1; omega
      have hCeq : C = permGraph (g.permCongr (stdCycle (Fintype.card V) hn)) := by
        ext ⟨x, y⟩; rw [hCg, mem_permGraph, Finset.mem_image]
        constructor
        · rintro ⟨i, _, hi⟩; unfold dirCycleEdge at hi; rcases Prod.mk.inj hi with ⟨rfl, rfl⟩
          simp [Equiv.permCongr_apply, stdCycle]
        · intro h; refine ⟨g.symm x, Finset.mem_univ _, ?_⟩
          unfold dirCycleEdge; refine Prod.ext (Equiv.apply_symm_apply g x) ?_
          simpa [Equiv.permCongr_apply, stdCycle] using h
      rw [hCeq]; exact ⟨permGraph_dOut _ v, permGraph_dIn _ v⟩
    have hsubD : D \ (Av \ C) ⊆ (D \ Av) ∪ C := by
      intro e he; simp only [Finset.mem_sdiff, Finset.mem_union] at he ⊢
      by_cases hAv : e ∈ Av
      · right; by_contra hnot; exact he.2 ⟨hAv, hnot⟩
      · left; exact ⟨he.1, hAv⟩
    have hout : dOut (D \ (Av \ C)) v ≤ dOut (D \ Av) v + 1 := by
      unfold dOut
      calc ((D \ (Av \ C)).filter (fun e => e.1 = v)).card
        ≤ (((D \ Av) ∪ C).filter (fun e => e.1 = v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hsubD)
        _ ≤ ((D \ Av).filter (fun e => e.1 = v)).card + (C.filter (fun e => e.1 = v)).card := by
          rw [Finset.filter_union]; exact Finset.card_union_le _ _
        _ = dOut (D \ Av) v + 1 := by rw [← hC1.1]; rfl
    have hin : dIn (D \ (Av \ C)) v ≤ dIn (D \ Av) v + 1 := by
      unfold dIn
      calc ((D \ (Av \ C)).filter (fun e => e.2 = v)).card
        ≤ (((D \ Av) ∪ C).filter (fun e => e.2 = v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hsubD)
        _ ≤ ((D \ Av).filter (fun e => e.2 = v)).card + (C.filter (fun e => e.2 = v)).card := by
          rw [Finset.filter_union]; exact Finset.card_union_le _ _
        _ = dIn (D \ Av) v + 1 := by rw [← hC1.2]; rfl
    have hmul : (η0 + 1 / (m : ℝ)) * (m : ℝ) = η0 * (m : ℝ) + 1 := by
      field_simp [ne_of_gt hm_pos]
    rw [hmul]
    exact ⟨by have : (dOut (D \ (Av \ C)) v : ℝ) ≤ (dOut (D \ Av) v : ℝ) + 1 := by exact_mod_cast hout
              linarith [(hdiff0 v).1],
           by have : (dIn (D \ (Av \ C)) v : ℝ) ≤ (dIn (D \ Av) v : ℝ) + 1 := by exact_mod_cast hin
              linarith [(hdiff0 v).2]⟩
  have hdeg_sdiff_hc : ∀ (Av C : Finset (V × V)) (b : ℝ),
      IsDirHamiltonCycle Av C →
      (∀ v : V, b + 1 ≤ (dOut Av v : ℝ) ∧ b + 1 ≤ (dIn Av v : ℝ)) →
      ∀ v : V, b ≤ (dOut (Av \ C) v : ℝ) ∧ b ≤ (dIn (Av \ C) v : ℝ) := by
    intro Av C b hC hdeg0 v
    have hC1 : dOut C v = 1 ∧ dIn C v = 1 := by
      rcases hC.2.2 with ⟨g, hCg⟩
      have hn : 0 < Fintype.card V := by have := hC.1; omega
      have hCeq : C = permGraph (g.permCongr (stdCycle (Fintype.card V) hn)) := by
        ext ⟨x, y⟩; rw [hCg, mem_permGraph, Finset.mem_image]
        constructor
        · rintro ⟨i, _, hi⟩; unfold dirCycleEdge at hi; rcases Prod.mk.inj hi with ⟨rfl, rfl⟩
          simp [Equiv.permCongr_apply, stdCycle]
        · intro h; refine ⟨g.symm x, Finset.mem_univ _, ?_⟩
          unfold dirCycleEdge; refine Prod.ext (Equiv.apply_symm_apply g x) ?_
          simpa [Equiv.permCongr_apply, stdCycle] using h
      rw [hCeq]; exact ⟨permGraph_dOut _ v, permGraph_dIn _ v⟩
    have hout : dOut Av v ≤ dOut (Av \ C) v + 1 := by
      unfold dOut
      have hsubA : Av ⊆ (Av \ C) ∪ C := by intro e he; by_cases h : e ∈ C <;> simp [he, h]
      calc (Av.filter (fun e => e.1 = v)).card
        ≤ (((Av \ C) ∪ C).filter (fun e => e.1 = v)).card := Finset.card_le_card (Finset.filter_subset_filter _ hsubA)
        _ ≤ ((Av \ C).filter (fun e => e.1 = v)).card + (C.filter (fun e => e.1 = v)).card := by
          rw [Finset.filter_union]; exact Finset.card_union_le _ _
        _ = dOut (Av \ C) v + 1 := by rw [← hC1.1]; rfl
    have hin : dIn Av v ≤ dIn (Av \ C) v + 1 := by
      unfold dIn
      have hsubA : Av ⊆ (Av \ C) ∪ C := by intro e he; by_cases h : e ∈ C <;> simp [he, h]
      calc (Av.filter (fun e => e.2 = v)).card
        ≤ (((Av \ C) ∪ C).filter (fun e => e.2 = v)).card := Finset.card_le_card (Finset.filter_subset_filter _ hsubA)
        _ ≤ ((Av \ C).filter (fun e => e.2 = v)).card + (C.filter (fun e => e.2 = v)).card := by
          rw [Finset.filter_union]; exact Finset.card_union_le _ _
        _ = dIn (Av \ C) v + 1 := by rw [← hC1.2]; rfl
    exact ⟨by have : (dOut Av v : ℝ) ≤ (dOut (Av \ C) v : ℝ) + 1 := by exact_mod_cast hout
              linarith [(hdeg0 v).1],
           by have : (dIn Av v : ℝ) ≤ (dIn (Av \ C) v : ℝ) + 1 := by exact_mod_cast hin
              linarith [(hdeg0 v).2]⟩
  -- Helper: check `C_sw` doesn't contain any of the remaining 6 `K_{3,3}` arcs or 4 `C_4` arcs!
  -- Wait: `C_sw` has `dOut C_sw a = 1` and `dIn C_sw b = 1`, and `(a0, b0), (a1, b1), (a2, b2) ∈ C_sw`!
  -- So NONE of `(a0, b1), (a1, b2), (a2, b0), (a0, b2), (a1, b0), (a2, b1)` can be in `C_sw`!!
  -- WAIT: what about the 4 `C_4` arcs `(c0, d1), (c1, d0), (c0, d0), (c1, d1)`? Could `C_sw` have used one of them?
  -- AHA!! GREAT CATCH!! `C_sw` might accidentally use `(c0, d1)` when closing via `close_prefix_to_hamilton_cycle`!
  -- FIX: Just exclude the 4 arcs `{(c0, d0), (c0, d1), (c1, d0), (c1, d1)}` (only `≤ 2` out-degree at `c0, c1` and `≤ 2` in-degree at `d0, d1`)?
  -- Even simpler: pick the `C_4` gadget AFTER `C_sw` is built, inside `D_avail \ C_sw`!!
  -- Let's do THAT! Pick `K_{3,3}` first (or just pick a FRESH `C_4` inside `D_avail \ C_sw` avoiding `{a0, a1, a2, b0, b1, b2}`)!
  set D1 := D_avail \ C_sw
  have hD1_sub : D1 ⊆ D := Finset.sdiff_subset.trans hsub
  have hdiff1 := hdiff_sdiff_hc D_avail C_sw η hsub hC_sw hdiff
  have hdeg1 := hdeg_sdiff_hc D_avail C_sw ((3 / 4 : ℝ) * α * (Fintype.card V : ℝ) + 1) hC_sw
    (fun v => ⟨by linarith [(hD_deg v).1], by linarith [(hD_deg v).2]⟩)
  have hη1_le : η + 1 / (m : ℝ) ≤ η + 2 / (m : ℝ) := by
    have hm1 : 1 / (m : ℝ) ≤ 2 / (m : ℝ) := by
      rw [div_le_div_iff₀ hm_pos hm_pos]; linarith
    linarith
  -- Pick a fresh `C_4` `(c0', c1', d0', d1')` in `D1 = D_avail \ C_sw` avoiding `{a0, a1, a2, b0, b1, b2}`!
  set K33Verts : Finset V := {a0, a1, a2, b0, b1, b2}
  have hK33V_bd : ∀ j : Fin L, ((K33Verts ∩ Vc j).card : ℝ) ≤ (d / 8) * (m : ℝ) := by
    intro j
    have hc : (K33Verts ∩ Vc j).card ≤ 6 := (Finset.card_le_card Finset.inter_subset_left).trans (by
      unfold K33Verts
      calc ({a0, a1, a2, b0, b1, b2} : Finset V).card
        ≤ ({a1, a2, b0, b1, b2} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({a2, b0, b1, b2} : Finset V).card + 2 := by have := Finset.card_insert_le a1 {a2, b0, b1, b2}; omega
        _ ≤ ({b0, b1, b2} : Finset V).card + 3 := by have := Finset.card_insert_le a2 {b0, b1, b2}; omega
        _ ≤ ({b1, b2} : Finset V).card + 4 := by have := Finset.card_insert_le b0 {b1, b2}; omega
        _ ≤ ({b2} : Finset V).card + 5 := by have := Finset.card_insert_le b1 {b2}; omega
        _ = 6 := by simp)
    have hcr : ((K33Verts ∩ Vc j).card : ℝ) ≤ 6 := by exact_mod_cast hc
    have hdm : (64 : ℝ) ≤ d * (m : ℝ) := by
      have h1 : 64 / d ≤ (m : ℝ) := by
        have : 64 / d ≤ 64 / γ := by rw [div_le_div_iff₀ hd hγ_pos]; nlinarith only [hγ_le_d, hd, hγ_pos]
        linarith
      rw [div_le_iff₀ hd] at h1; linarith
    linarith
  rcases exists_k33_c4_gadget hL hε hd hd1 hε6 hε_cube (hη1_le.trans hη_eps) hm_d3
      hD1_sub hsetup hdiff1 K33Verts hK33V_bd j0 with
    ⟨_, _, _, c0', c1', _, _, _, d0', d1', hA'_sub, hB'_sub, hA'_nd, hB'_nd, _, hC4'⟩
  -- Unpack `c0', c1', d0', d1'`
  have hc0'V : c0' ∈ Vc j0 := (Finset.mem_sdiff.mp (hA'_sub (by simp))).1
  have hc1'V : c1' ∈ Vc j0 := (Finset.mem_sdiff.mp (hA'_sub (by simp))).1
  have hd0'V : d0' ∈ Vc (cycSucc hL j0) := (Finset.mem_sdiff.mp (hB'_sub (by simp))).1
  have hd1'V : d1' ∈ Vc (cycSucc hL j0) := (Finset.mem_sdiff.mp (hB'_sub (by simp))).1
  have hc0'_notK : c0' ∉ K33Verts := (Finset.mem_sdiff.mp (hA'_sub (by simp))).2
  have hc1'_notK : c1' ∉ K33Verts := (Finset.mem_sdiff.mp (hA'_sub (by simp))).2
  have hd0'_notK : d0' ∉ K33Verts := (Finset.mem_sdiff.mp (hB'_sub (by simp))).2
  have hd1'_notK : d1' ∉ K33Verts := (Finset.mem_sdiff.mp (hB'_sub (by simp))).2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hA'_nd hB'_nd
  have hc01' : c0' ≠ c1' := hA'_nd.2.2.2.1
  have hd01' : d0' ≠ d1' := hB'_nd.2.2.2.1
  -- Show the 6 non-diagonal `K_{3,3}` arcs are all in `D1 = D_avail \ C_sw`
  have hC_sw_dOut : ∀ v : V, dOut C_sw v = 1 := by
    intro v; rcases hC_sw.2.2 with ⟨g, hCg⟩
    have hn : 0 < Fintype.card V := by have := hC_sw.1; omega
    have hCeq : C_sw = permGraph (g.permCongr (stdCycle (Fintype.card V) hn)) := by
      ext ⟨x, y⟩; rw [hCg, mem_permGraph, Finset.mem_image]
      constructor
      · rintro ⟨i, _, hi⟩; unfold dirCycleEdge at hi; rcases Prod.mk.inj hi with ⟨rfl, rfl⟩
        simp [Equiv.permCongr_apply, stdCycle]
      · intro h; refine ⟨g.symm x, Finset.mem_univ _, ?_⟩
        unfold dirCycleEdge; refine Prod.ext (Equiv.apply_symm_apply g x) ?_
        simpa [Equiv.permCongr_apply, stdCycle] using h
    rw [hCeq]; exact permGraph_dOut _ v
  have ha1b1_sw : (a1, b1) ∈ C_sw := by
    rcases hstart_sw with ⟨h0, h1, ha1', hb1', _, _⟩
    exact hp1_sub_sw ((mem_pathEdges_iff p1_sw a1 b1).mpr ⟨0, h1, ha1', hb1'⟩)
  have ha2b2_sw : (a2, b2) ∈ C_sw := by
    rcases hstart_sw with ⟨h0, h1, _, _, ha2', hb2'⟩
    exact hp2_sub_sw ((mem_pathEdges_iff p2_sw a2 b2).mpr ⟨0, by omega, ha2', hb2'⟩)
  have hnot_C_sw : ∀ a b b' : V, (a, b) ∈ C_sw → b ≠ b' → (a, b') ∉ C_sw := by
    intro a b b' hab hne hab'
    have h1 := Finset.card_le_one.mp (le_of_eq (hC_sw_dOut a))
      (a, b) (Finset.mem_filter.mpr ⟨hab, rfl⟩)
      (a, b') (Finset.mem_filter.mpr ⟨hab', rfl⟩)
    exact hne (congrArg Prod.snd h1)
  have ha0b1_D1 : (a0, b1) ∈ D1 := Finset.mem_sdiff.mpr ⟨hK33 a0 (by simp) b1 (by simp), hnot_C_sw a0 b0 b1 hab0_sw hb01⟩
  have ha1b2_D1 : (a1, b2) ∈ D1 := Finset.mem_sdiff.mpr ⟨hK33 a1 (by simp) b2 (by simp), hnot_C_sw a1 b1 b2 ha1b1_sw hb12⟩
  have ha2b0_D1 : (a2, b0) ∈ D1 := Finset.mem_sdiff.mpr ⟨hK33 a2 (by simp) b0 (by simp), hnot_C_sw a2 b2 b0 ha2b2_sw hb02.symm⟩
  have ha0b2_D1 : (a0, b2) ∈ D1 := Finset.mem_sdiff.mpr ⟨hK33 a0 (by simp) b2 (by simp), hnot_C_sw a0 b0 b2 hab0_sw hb02⟩
  have ha1b0_D1 : (a1, b0) ∈ D1 := Finset.mem_sdiff.mpr ⟨hK33 a1 (by simp) b0 (by simp), hnot_C_sw a1 b1 b0 ha1b1_sw hb01.symm⟩
  have ha2b1_D1 : (a2, b1) ∈ D1 := Finset.mem_sdiff.mpr ⟨hK33 a2 (by simp) b1 (by simp), hnot_C_sw a2 b2 b1 ha2b2_sw hb12.symm⟩
  -- 3. Build `C_par0` in `D1 = D_avail \ C_sw`:
  --    `Path 1`: `a0 -> b1 -> (L - 1 steps) -> c1' -> d0'`
  --    `Path 2`: `a1 -> b2 -> (L - 1 steps) -> c0' -> d1'`
  --    plus isolated edge `(a2, b0)`.
  set All10 : Finset V := {a0, a1, a2, b0, b1, b2, c0', c1', d0', d1'}
  have hAll10_card : ∀ j : Fin L, (All10 ∩ Vc j).card ≤ 10 := fun j =>
    (Finset.card_le_card Finset.inter_subset_left).trans (by
      unfold All10
      have h1 : ∀ (x : V) (s : Finset V), (insert x s).card ≤ s.card + 1 := Finset.card_insert_le
      have := h1 a0 {a1, a2, b0, b1, b2, c0', c1', d0', d1'}
      have := h1 a1 {a2, b0, b1, b2, c0', c1', d0', d1'}
      have := h1 a2 {b0, b1, b2, c0', c1', d0', d1'}
      have := h1 b0 {b1, b2, c0', c1', d0', d1'}
      have := h1 b1 {b2, c0', c1', d0', d1'}
      have := h1 b2 {c0', c1', d0', d1'}
      have := h1 c0' {c1', d0', d1'}
      have := h1 c1' {d0', d1'}
      have := h1 d0' {d1'}
      have : ({d1'} : Finset V).card = 1 := Finset.card_singleton _
      omega)
  -- Helper to build a parity cycle `C_par` from two start edges `(u1, v1), (u2, v2)`,
  -- two end edges `(w1, z1), (w2, z2)`, and isolated edge `(u0, v0)` in `Av`.
  have hbuild_par : ∀ (Av : Finset (V × V)) (η0 : ℝ),
      Av ⊆ D → η0 ≤ η + 2 / (m : ℝ) →
      (∀ v : V, (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) ≤ (dOut Av v : ℝ) ∧
        (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) ≤ (dIn Av v : ℝ)) →
      (∀ v : V, (dOut (D \ Av) v : ℝ) ≤ η0 * (m : ℝ) ∧ (dIn (D \ Av) v : ℝ) ≤ η0 * (m : ℝ)) →
      ∀ (u0 u1 u2 w1 w2 v0 v1 v2 z1 z2 : V),
        ({u0, u1, u2, w1, w2} : Finset V) ⊆ Vc j0 →
        ({v0, v1, v2, z1, z2} : Finset V) ⊆ Vc (cycSucc hL j0) →
        ([u0, u1, u2, w1, w2] : List V).Nodup →
        ([v0, v1, v2, z1, z2] : List V).Nodup →
        (u0, v0) ∈ Av → (u1, v1) ∈ Av → (u2, v2) ∈ Av → (w1, z1) ∈ Av → (w2, z2) ∈ Av →
        ∃ (C : Finset (V × V)) (p1 p2 : List V),
          IsDirHamiltonCycle Av C ∧
          p1.Nodup ∧ p2.Nodup ∧ (∀ x ∈ p1, x ∉ p2) ∧
          ∃ (hpl1 : p1.length = L + 2) (hpl2 : p2.length = L + 2),
          pathEdges p1 ⊆ C ∧ pathEdges p2 ⊆ C ∧ (u0, v0) ∈ C ∧
          p1[0]'(by omega) = u1 ∧ p1[1]'(by omega) = v1 ∧
          p1[L]'(by omega) = w1 ∧ p1[L + 1]'(by omega) = z1 ∧
          p2[0]'(by omega) = u2 ∧ p2[1]'(by omega) = v2 ∧
          p2[L]'(by omega) = w2 ∧ p2[L + 1]'(by omega) = z2 := by
    intro Av η0 hAv_sub hη0_le hAv_deg hAv_diff u0 u1 u2 w1 w2 v0 v1 v2 z1 z2
      hU_cl hV_cl hU_nd hV_nd he0 he1 he2 hw1 hw2
    set ParVerts : Finset V := {u0, u1, u2, w1, w2, v0, v1, v2, z1, z2}
    have hPV_card : ∀ j : Fin L, (ParVerts ∩ Vc j).card ≤ 10 := fun j =>
      (Finset.card_le_card Finset.inter_subset_left).trans (by
        unfold ParVerts
        have h1 : ∀ (x : V) (s : Finset V), (insert x s).card ≤ s.card + 1 := Finset.card_insert_le
        have := h1 u0 {u1, u2, w1, w2, v0, v1, v2, z1, z2}
        have := h1 u1 {u2, w1, w2, v0, v1, v2, z1, z2}
        have := h1 u2 {w1, w2, v0, v1, v2, z1, z2}
        have := h1 w1 {w2, v0, v1, v2, z1, z2}
        have := h1 w2 {v0, v1, v2, z1, z2}
        have := h1 v0 {v1, v2, z1, z2}
        have := h1 v1 {v2, z1, z2}
        have := h1 v2 {z1, z2}
        have := h1 z1 {z2}
        have : ({z2} : Finset V).card = 1 := Finset.card_singleton _
        omega)
    have hdm_ge : (64 : ℝ) ≤ d * (m : ℝ) := by
      have h1 : 64 / d ≤ (m : ℝ) := by
        have : 64 / d ≤ 64 / γ := by rw [div_le_div_iff₀ hd hγ_pos]; nlinarith only [hγ_le_d, hd, hγ_pos]
        linarith
      rw [div_le_iff₀ hd] at h1; linarith
    have hshift_L1 : cycShift hL (cycSucc hL j0) (L - 1) = j0 := by
      rw [← cycShift_one, cycShift_add, show 1 + (L - 1) = L by omega, cycShift_L]
    rcases exists_k_step_mid hL hε hd hd1 hεd hε6 (hη0_le.trans hη_eps) hm_d8
        hAv_sub hsetup hAv_diff (L - 1) (by omega) (by omega)
        ParVerts (cycSucc hL j0) v1 w1
        (fun j => by
          have hc : ((ParVerts ∩ Vc j).card : ℝ) ≤ 10 := by exact_mod_cast hPV_card j
          linarith only [hc, hdm_ge])
        (hV_cl (by simp)) (hshift_L1.symm ▸ hU_cl (by simp)) with
      ⟨m1, hm1_len, hm1_nd, hm1_notP, hm1_cl, hm1_edg⟩
    have hm1_cl_le : ∀ j : Fin L, (m1.toFinset ∩ Vc j).card ≤ 1 := fun j => by
      have hdiv_zero : m1.length / L = 0 := Nat.div_eq_of_lt (by omega)
      have hcl_le := cluster_count_of_cyclic_path hL hVc_disj (cycSucc hL (cycSucc hL j0)) m1
        (fun t ht => by
          have := hm1_cl t ht
          rw [show t + 1 = 1 + t by omega, ← cycShift_add, cycShift_one] at this; exact this) j
      omega
    rcases exists_k_step_mid hL hε hd hd1 hεd hε6 (hη0_le.trans hη_eps) hm_d8
        hAv_sub hsetup hAv_diff (L - 1) (by omega) (by omega)
        (ParVerts ∪ m1.toFinset) (cycSucc hL j0) v2 w2
        (fun j => by
          have hsub' : (ParVerts ∪ m1.toFinset) ∩ Vc j ⊆ (ParVerts ∩ Vc j) ∪ (m1.toFinset ∩ Vc j) := by
            intro x hx; simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢
            rcases hx.1 with h1 | h2; exact Or.inl ⟨h1, hx.2⟩; exact Or.inr ⟨h2, hx.2⟩
          have hc : ((ParVerts ∪ m1.toFinset) ∩ Vc j).card ≤ 11 :=
            (Finset.card_le_card hsub').trans ((Finset.card_union_le _ _).trans (by have := hPV_card j; have := hm1_cl_le j; omega))
          have hcr : (((ParVerts ∪ m1.toFinset) ∩ Vc j).card : ℝ) ≤ 11 := by exact_mod_cast hc
          linarith)
        (hV_cl (by simp)) (hshift_L1.symm ▸ hU_cl (by simp)) with
      ⟨m2, hm2_len, hm2_nd, hm2_notP, hm2_cl, hm2_edg⟩
    have hm2_cl_le : ∀ j : Fin L, (m2.toFinset ∩ Vc j).card ≤ 1 := fun j => by
      have h := cluster_count_of_cyclic_path hL hVc_disj (cycSucc hL (cycSucc hL j0)) m2
        (fun t ht => by
          have := hm2_cl t ht
          rw [show t + 1 = 1 + t by omega, ← cycShift_add, cycShift_one] at this; exact this) j
      have : m2.length / L = 0 := Nat.div_eq_of_lt (by omega)
      omega
    let p1 : List V := [u1, v1] ++ m1 ++ [w1, z1]
    let p2 : List V := [u2, v2] ++ m2 ++ [w2, z2]
    have hp1_len : p1.length = L + 2 := by simp [p1, hm1_len]; omega
    have hp2_len : p2.length = L + 2 := by simp [p2, hm2_len]; omega
    have hAB : ∀ u ∈ Vc j0, ∀ v ∈ Vc (cycSucc hL j0), u ≠ v := fun u hu v hv hEq =>
      Finset.disjoint_left.mp (hVc_disj _ _ (hsucc_ne j0)) hv (hEq ▸ hu)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hU_nd hV_nd
    have hp1_nd : p1.Nodup := by
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, hm1_nd, ?_⟩, ?_, ?_⟩
      · simp [hAB u1 (hU_cl (by simp)) v1 (hV_cl (by simp))]
      · intro x hx hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact hm1_notP _ hy (by simp [ParVerts])
      · simp [hAB w1 (hU_cl (by simp)) z1 (hV_cl (by simp))]
      · intro x hx hy
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hy with hy1 | hy2
        · rcases hx with (hx1 | hx2) | hx3
          · exact hU_nd.2.1.2.1 (hx1.symm.trans hy1)
          · exact (hAB w1 (hU_cl (by simp)) v1 (hV_cl (by simp))).symm (hx2.symm.trans hy1)
          · rw [hy1] at hx3; exact hm1_notP _ hx3 (by simp [ParVerts])
        · rcases hx with (hx1 | hx2) | hx3
          · exact hAB u1 (hU_cl (by simp)) z1 (hV_cl (by simp)) (hx1.symm.trans hy2)
          · exact hV_nd.2.1.2.1 (hx2.symm.trans hy2)
          · rw [hy2] at hx3; exact hm1_notP _ hx3 (by simp [ParVerts])
    have hp2_nd : p2.Nodup := by
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, hm2_nd, ?_⟩, ?_, ?_⟩
      · simp [hAB u2 (hU_cl (by simp)) v2 (hV_cl (by simp))]
      · intro x hx hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact hm2_notP _ hy (Finset.mem_union_left _ (by simp [ParVerts]))
      · simp [hAB w2 (hU_cl (by simp)) z2 (hV_cl (by simp))]
      · intro x hx hy
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hy with hy1 | hy2
        · rcases hx with (hx1 | hx2) | hx3
          · exact hU_nd.2.2.1.2 (hx1.symm.trans hy1)
          · exact (hAB w2 (hU_cl (by simp)) v2 (hV_cl (by simp))).symm (hx2.symm.trans hy1)
          · rw [hy1] at hx3; exact hm2_notP _ hx3 (Finset.mem_union_left _ (by simp [ParVerts]))
        · rcases hx with (hx1 | hx2) | hx3
          · exact hAB u2 (hU_cl (by simp)) z2 (hV_cl (by simp)) (hx1.symm.trans hy2)
          · exact hV_nd.2.2.1.2 (hx2.symm.trans hy2)
          · rw [hy2] at hx3; exact hm2_notP _ hx3 (Finset.mem_union_left _ (by simp [ParVerts]))
    have hp12 : ∀ x ∈ p1, x ∉ p2 := by
      intro x hx1 hx2
      simp only [p1, p2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with ((h1 | h1) | hm1) | (h1 | h1)
      · rw [h1] at hx2; rcases hx2 with ((h | h) | hm2) | (h | h)
        · exact hU_nd.2.1.1 h
        · exact hAB u1 (hU_cl (by simp)) v2 (hV_cl (by simp)) h
        · exact hm2_notP u1 hm2 (Finset.mem_union_left _ (by simp [ParVerts]))
        · exact hU_nd.2.1.2.2 h
        · exact hAB u1 (hU_cl (by simp)) z2 (hV_cl (by simp)) h
      · rw [h1] at hx2; rcases hx2 with ((h | h) | hm2) | (h | h)
        · exact (hAB u2 (hU_cl (by simp)) v1 (hV_cl (by simp))).symm h
        · exact hV_nd.2.1.1 h
        · exact hm2_notP v1 hm2 (Finset.mem_union_left _ (by simp [ParVerts]))
        · exact (hAB w2 (hU_cl (by simp)) v1 (hV_cl (by simp))).symm h
        · exact hV_nd.2.1.2.2 h
      · rcases hx2 with ((h2 | h2) | hm2) | (h2 | h2)
        · rw [h2] at hm1; exact hm1_notP u2 hm1 (by simp [ParVerts])
        · rw [h2] at hm1; exact hm1_notP v2 hm1 (by simp [ParVerts])
        · exact hm2_notP x hm2 (Finset.mem_union_right _ (List.mem_toFinset.mpr hm1))
        · rw [h2] at hm1; exact hm1_notP w2 hm1 (by simp [ParVerts])
        · rw [h2] at hm1; exact hm1_notP z2 hm1 (by simp [ParVerts])
      · rw [h1] at hx2; rcases hx2 with ((h | h) | hm2) | (h | h)
        · exact hU_nd.2.2.1.1 h.symm
        · exact hAB w1 (hU_cl (by simp)) v2 (hV_cl (by simp)) h
        · exact hm2_notP w1 hm2 (Finset.mem_union_left _ (by simp [ParVerts]))
        · exact hU_nd.2.2.2.1 h
        · exact hAB w1 (hU_cl (by simp)) z2 (hV_cl (by simp)) h
      · rw [h1] at hx2; rcases hx2 with ((h | h) | hm2) | (h | h)
        · exact (hAB u2 (hU_cl (by simp)) z1 (hV_cl (by simp))).symm h
        · exact hV_nd.2.2.1.1 h.symm
        · exact hm2_notP z1 hm2 (Finset.mem_union_left _ (by simp [ParVerts]))
        · exact (hAB w2 (hU_cl (by simp)) z1 (hV_cl (by simp))).symm h
        · exact hV_nd.2.2.2.1 h
    have hp1_cl : ∀ (t : ℕ) (ht : t < p1.length), p1[t] ∈ Vc (cycShift hL j0 t) := by
      intro t ht
      by_cases h0 : t = 0
      · subst h0; simpa [p1, cycShift_zero] using hU_cl (by simp)
      · by_cases h1 : t = 1
        · subst h1; simpa [p1, cycShift_one] using hV_cl (by simp)
        · by_cases h2 : t < 2 + m1.length
          · have : p1[t] = m1[t - 2]'(by omega) := by
              dsimp only [p1]
              rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega : ([u1, v1] : List V).length ≤ t)]
              simp only [List.length_cons, List.length_nil]
            rw [this]
            have := hm1_cl (t - 2) (by omega)
            rw [← cycShift_one, cycShift_add, show 1 + (t - 2 + 1) = t by omega] at this
            exact this
          · by_cases h3 : t = L
            · have : p1[t] = w1 := by
                dsimp only [p1]
                rw [List.getElem_append_right (by simp; omega)]
                have hsub : t - (m1.length + 1 + 1) = 0 := by omega
                simp [hsub]
              rw [this, h3, cycShift_L]; exact hU_cl (by simp)
            · have h4 : t = L + 1 := by omega
              have : p1[t] = z1 := by
                dsimp only [p1]
                rw [List.getElem_append_right (by simp; omega)]
                have hsub : t - (m1.length + 1 + 1) = 1 := by omega
                simp [hsub]
              rw [this, h4, cycShift_succ, cycShift_L]; exact hV_cl (by simp)
    have hp2_cl : ∀ (t : ℕ) (ht : t < p2.length), p2[t] ∈ Vc (cycShift hL j0 t) := by
      intro t ht
      by_cases h0 : t = 0
      · subst h0; simpa [p2, cycShift_zero] using hU_cl (by simp)
      · by_cases h1 : t = 1
        · subst h1; simpa [p2, cycShift_one] using hV_cl (by simp)
        · by_cases h2 : t < 2 + m2.length
          · have : p2[t] = m2[t - 2]'(by omega) := by
              dsimp only [p2]
              rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega : ([u2, v2] : List V).length ≤ t)]
              simp only [List.length_cons, List.length_nil]
            rw [this]
            have := hm2_cl (t - 2) (by omega)
            rw [← cycShift_one, cycShift_add, show 1 + (t - 2 + 1) = t by omega] at this
            exact this
          · by_cases h3 : t = L
            · have : p2[t] = w2 := by
                dsimp only [p2]
                rw [List.getElem_append_right (by simp; omega)]
                have hsub : t - (m2.length + 1 + 1) = 0 := by omega
                simp [hsub]
              rw [this, h3, cycShift_L]; exact hU_cl (by simp)
            · have h4 : t = L + 1 := by omega
              have : p2[t] = z2 := by
                dsimp only [p2]
                rw [List.getElem_append_right (by simp; omega)]
                have hsub : t - (m2.length + 1 + 1) = 1 := by omega
                simp [hsub]
              rw [this, h4, cycShift_succ, cycShift_L]; exact hV_cl (by simp)
    have hedg_par : ∀ e ∈ pathEdges p1 ∪ pathEdges p2,
        e ∈ Av ∧ ∃ i : Fin L, e.1 ∈ Vc i ∧ e.2 ∈ Vc (cycSucc hL i) := by
      rintro ⟨e1, e2⟩ he
      rcases Finset.mem_union.mp he with hmem1 | hmem2
      · rcases (mem_pathEdges_iff p1 e1 e2).mp hmem1 with ⟨idx, hidx, rfl, rfl⟩
        refine ⟨?_, cycShift hL j0 idx, hp1_cl idx (by omega), by rw [← cycShift_succ]; exact hp1_cl (idx + 1) hidx⟩
        by_cases h0 : idx = 0
        · subst h0; simpa [p1] using he1
        · by_cases h1 : idx = L
          · have ha : p1[idx]'(by omega) = w1 := by
              dsimp only [p1]
              rw [List.getElem_append_right (by simp; omega)]
              have hsub : idx - (m1.length + 1 + 1) = 0 := by omega
              simp [hsub]
            have hb : p1[idx + 1]'hidx = z1 := by
              dsimp only [p1]
              rw [List.getElem_append_right (by simp; omega)]
              have hsub : idx + 1 - (m1.length + 1 + 1) = 1 := by omega
              simp [hsub]
            rw [ha, hb]; exact hw1
          · apply hm1_edg
            rw [mem_pathEdges_iff]
            refine ⟨idx - 1, by simp; omega, ?_, ?_⟩
            · by_cases hi1 : idx = 1
              · subst hi1; simp [p1]
              · have hlhs : ([v1] ++ m1 ++ [w1])[idx - 1]'(by simp; omega) = m1[idx - 2]'(by omega) := by
                  rw [List.getElem_append_left (by simp; omega),
                      List.getElem_append_right (by simp; omega : ([v1] : List V).length ≤ idx - 1)]
                  simp [show idx - 1 - 1 = idx - 2 by omega]
                have hrhs : p1[idx]'(by omega) = m1[idx - 2]'(by omega) := by
                  dsimp only [p1]
                  rw [List.getElem_append_left (by simp; omega),
                      List.getElem_append_right (by simp; omega : ([u1, v1] : List V).length ≤ idx)]
                  simp
                rw [hlhs, hrhs]
            · by_cases hi2 : idx + 1 < 2 + m1.length
              · have hlhs : ([v1] ++ m1 ++ [w1])[idx - 1 + 1]'(by simp; omega) = m1[idx - 1]'(by omega) := by
                  rw [List.getElem_append_left (by simp; omega),
                      List.getElem_append_right (by simp : ([v1] : List V).length ≤ idx - 1 + 1)]
                  simp [show idx - 1 + 1 - 1 = idx - 1 by omega]
                have hrhs : p1[idx + 1]'hidx = m1[idx - 1]'(by omega) := by
                  dsimp only [p1]
                  rw [List.getElem_append_left (by simp; omega),
                      List.getElem_append_right (by simp; omega : ([u1, v1] : List V).length ≤ idx + 1)]
                  simp [show idx + 1 - 2 = idx - 1 by omega]
                rw [hlhs, hrhs]
              · have hlhs : ([v1] ++ m1 ++ [w1])[idx - 1 + 1]'(by simp; omega) = w1 := by
                  rw [List.getElem_append_right (by simp; omega)]
                  have hsub : idx - 1 + 1 - (m1.length + 1) = 0 := by omega
                  simp [hsub]
                have hrhs : p1[idx + 1]'hidx = w1 := by
                  dsimp only [p1]
                  rw [List.getElem_append_right (by simp; omega)]
                  have hsub : idx + 1 - (m1.length + 1 + 1) = 0 := by omega
                  simp [hsub]
                rw [hlhs, hrhs]
      · rcases (mem_pathEdges_iff p2 e1 e2).mp hmem2 with ⟨idx, hidx, rfl, rfl⟩
        refine ⟨?_, cycShift hL j0 idx, hp2_cl idx (by omega), by rw [← cycShift_succ]; exact hp2_cl (idx + 1) hidx⟩
        by_cases h0 : idx = 0
        · subst h0; simpa [p2] using he2
        · by_cases h1 : idx = L
          · have ha : p2[idx]'(by omega) = w2 := by
              dsimp only [p2]
              rw [List.getElem_append_right (by simp; omega)]
              have hsub : idx - (m2.length + 1 + 1) = 0 := by omega
              simp [hsub]
            have hb : p2[idx + 1]'hidx = z2 := by
              dsimp only [p2]
              rw [List.getElem_append_right (by simp; omega)]
              have hsub : idx + 1 - (m2.length + 1 + 1) = 1 := by omega
              simp [hsub]
            rw [ha, hb]; exact hw2
          · apply hm2_edg
            rw [mem_pathEdges_iff]
            refine ⟨idx - 1, by simp; omega, ?_, ?_⟩
            · by_cases hi1 : idx = 1
              · subst hi1; simp [p2]
              · have hlhs : ([v2] ++ m2 ++ [w2])[idx - 1]'(by simp; omega) = m2[idx - 2]'(by omega) := by
                  rw [List.getElem_append_left (by simp; omega),
                      List.getElem_append_right (by simp; omega : ([v2] : List V).length ≤ idx - 1)]
                  simp [show idx - 1 - 1 = idx - 2 by omega]
                have hrhs : p2[idx]'(by omega) = m2[idx - 2]'(by omega) := by
                  dsimp only [p2]
                  rw [List.getElem_append_left (by simp; omega),
                      List.getElem_append_right (by simp; omega : ([u2, v2] : List V).length ≤ idx)]
                  simp
                rw [hlhs, hrhs]
            · by_cases hi2 : idx + 1 < 2 + m2.length
              · have hlhs : ([v2] ++ m2 ++ [w2])[idx - 1 + 1]'(by simp; omega) = m2[idx - 1]'(by omega) := by
                  rw [List.getElem_append_left (by simp; omega),
                      List.getElem_append_right (by simp : ([v2] : List V).length ≤ idx - 1 + 1)]
                  simp [show idx - 1 + 1 - 1 = idx - 1 by omega]
                have hrhs : p2[idx + 1]'hidx = m2[idx - 1]'(by omega) := by
                  dsimp only [p2]
                  rw [List.getElem_append_left (by simp; omega),
                      List.getElem_append_right (by simp; omega : ([u2, v2] : List V).length ≤ idx + 1)]
                  simp [show idx + 1 - 2 = idx - 1 by omega]
                rw [hlhs, hrhs]
              · have hlhs : ([v2] ++ m2 ++ [w2])[idx - 1 + 1]'(by simp; omega) = w2 := by
                  rw [List.getElem_append_right (by simp; omega)]
                  have hsub : idx - 1 + 1 - (m2.length + 1) = 0 := by omega
                  simp [hsub]
                have hrhs : p2[idx + 1]'hidx = w2 := by
                  dsimp only [p2]
                  rw [List.getElem_append_right (by simp; omega)]
                  have hsub : idx + 1 - (m2.length + 1 + 1) = 0 := by omega
                  simp [hsub]
                rw [hlhs, hrhs]
    have hu0_not : u0 ∉ p1 ∧ u0 ∉ p2 := by
      constructor <;> intro h <;>
        (simp only [p1, p2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h;
         rcases h with ((h | h) | hm) | (h | h))
      · exact hU_nd.1.1 h
      · exact hAB u0 (hU_cl (by simp)) v1 (hV_cl (by simp)) h
      · exact hm1_notP u0 hm (by simp [ParVerts])
      · exact hU_nd.1.2.2.1 h
      · exact hAB u0 (hU_cl (by simp)) z1 (hV_cl (by simp)) h
      · exact hU_nd.1.2.1 h
      · exact hAB u0 (hU_cl (by simp)) v2 (hV_cl (by simp)) h
      · exact hm2_notP u0 hm (Finset.mem_union_left _ (by simp [ParVerts]))
      · exact hU_nd.1.2.2.2 h
      · exact hAB u0 (hU_cl (by simp)) z2 (hV_cl (by simp)) h
    have hv0_not : v0 ∉ p1 ∧ v0 ∉ p2 := by
      constructor <;> intro h <;>
        (simp only [p1, p2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h;
         rcases h with ((h | h) | hm) | (h | h))
      · exact (hAB u1 (hU_cl (by simp)) v0 (hV_cl (by simp))).symm h
      · exact hV_nd.1.1 h
      · exact hm1_notP v0 hm (by simp [ParVerts])
      · exact (hAB w1 (hU_cl (by simp)) v0 (hV_cl (by simp))).symm h
      · exact hV_nd.1.2.2.1 h
      · exact (hAB u2 (hU_cl (by simp)) v0 (hV_cl (by simp))).symm h
      · exact hV_nd.1.2.1 h
      · exact hm2_notP v0 hm (Finset.mem_union_left _ (by simp [ParVerts]))
      · exact (hAB w2 (hU_cl (by simp)) v0 (hV_cl (by simp))).symm h
      · exact hV_nd.1.2.2.2 h
    rcases close_two_paths_plus_edge hL hα hν hτ hε hd hd1 hγ_pos hγ_le_α hγ_le_d
        hτα hντ hε_small hε_half hε_out hγ_out (hη0_le.trans hη_out) (hη0_le.trans hη_d)
        hcardV hD_loopless hAv_sub hsetup hAv_deg hAv_diff hm hm_merge
        p1 p2 u0 v0 j0 hp1_nd hp2_nd hp12 (hU_cl (by simp)) (hV_cl (by simp)) he0
        hu0_not hv0_not hedg_par
        (fun x hx => by rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩; exact fun hV0 => Finset.disjoint_left.mp (hV0_disj _) hV0 (hp1_cl t ht))
        (fun x hx => by rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩; exact fun hV0 => Finset.disjoint_left.mp (hV0_disj _) hV0 (hp2_cl t ht))
        (fun j => by
          have hc1 : (p1.toFinset ∩ Vc j).card ≤ 2 := by
            have := cluster_count_of_cyclic_path hL hVc_disj j0 p1 hp1_cl j
            have hdiv : p1.length / L = 1 := by
              rw [hp1_len]; have : L + 2 = 2 + 1 * L := by omega
              rw [this, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt (by omega)]
            omega
          have hc2 : (p2.toFinset ∩ Vc j).card ≤ 2 := by
            have := cluster_count_of_cyclic_path hL hVc_disj j0 p2 hp2_cl j
            have hdiv : p2.length / L = 1 := by
              rw [hp2_len]; have : L + 2 = 2 + 1 * L := by omega
              rw [this, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt (by omega)]
            omega
          have hsubU : (p1.toFinset ∪ p2.toFinset ∪ {u0, v0}) ∩ Vc j ⊆
              (p1.toFinset ∩ Vc j) ∪ (p2.toFinset ∩ Vc j) ∪ {u0, v0} := by
            intro x hx; simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢
            rcases hx.1 with (h1 | h2) | h3
            · left; left; exact ⟨h1, hx.2⟩
            · left; right; exact ⟨h2, hx.2⟩
            · right; exact h3
          have hc : ((p1.toFinset ∪ p2.toFinset ∪ {u0, v0}) ∩ Vc j).card ≤ 6 := by
            have h1 := (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
            have h2 := Finset.card_union_le (p1.toFinset ∩ Vc j) (p2.toFinset ∩ Vc j)
            have h3 : ({u0, v0} : Finset V).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
            omega
          have hcr : (((p1.toFinset ∪ p2.toFinset ∪ {u0, v0}) ∩ Vc j).card : ℝ) ≤ 6 := by exact_mod_cast hc
          have hγm : (64 : ℝ) ≤ γ * (m : ℝ) := by rw [div_le_iff₀ hγ_pos] at hm; linarith only [hm]
          linarith) with ⟨C, hC, hp1C, hp2C, he0C⟩
    refine ⟨C, p1, p2, hC, hp1_nd, hp2_nd, hp12, hp1_len, hp2_len, hp1C, hp2C, he0C,
      rfl, rfl, ?_, ?_, rfl, rfl, ?_, ?_⟩
    · dsimp only [p1]
      rw [List.getElem_append_right (by simp; omega)]
      have hsub : L - ([u1, v1] ++ m1).length = 0 := by simp; omega
      simp only [hsub]; rfl
    · dsimp only [p1]
      rw [List.getElem_append_right (by simp; omega)]
      have hsub : L + 1 - ([u1, v1] ++ m1).length = 1 := by simp; omega
      simp only [hsub]; rfl
    · dsimp only [p2]
      rw [List.getElem_append_right (by simp; omega)]
      have hsub : L - ([u2, v2] ++ m2).length = 0 := by simp; omega
      simp only [hsub]; rfl
    · dsimp only [p2]
      rw [List.getElem_append_right (by simp; omega)]
      have hsub : L + 1 - ([u2, v2] ++ m2).length = 1 := by simp; omega
      simp only [hsub]; rfl
  -- Build `C_par0` in `D1`: `(a2, b0)`, `a0 -> b1 -> ... -> c1' -> d0'`, `a1 -> b2 -> ... -> c0' -> d1'`
  simp only [K33Verts, Finset.mem_insert, Finset.mem_singleton, not_or] at hc0'_notK hc1'_notK hd0'_notK hd1'_notK
  have hU_nd0 : ([a2, a0, a1, c1', c0'] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨ha02.symm, ha12.symm, Ne.symm hc1'_notK.2.2.1, Ne.symm hc0'_notK.2.2.1⟩,
      ⟨ha01, Ne.symm hc1'_notK.1, Ne.symm hc0'_notK.1⟩,
      ⟨Ne.symm hc1'_notK.2.1, Ne.symm hc0'_notK.2.1⟩, hc01'.symm⟩
  have hV_nd0 : ([b0, b1, b2, d0', d1'] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hb01, hb02, Ne.symm hd0'_notK.2.2.2.1, Ne.symm hd1'_notK.2.2.2.1⟩,
      ⟨hb12, Ne.symm hd0'_notK.2.2.2.2.1, Ne.symm hd1'_notK.2.2.2.2.1⟩,
      ⟨Ne.symm hd0'_notK.2.2.2.2.2, Ne.symm hd1'_notK.2.2.2.2.2⟩, hd01'⟩
  rcases hbuild_par D1 (η + 1 / (m : ℝ)) hD1_sub hη1_le
      (fun v => ⟨by linarith [(hdeg1 v).1], by linarith [(hdeg1 v).2]⟩) hdiff1
      a2 a0 a1 c1' c0' b0 b1 b2 d0' d1'
      (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (fun y hy => by simp at hy; rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption)
      hU_nd0 hV_nd0 ha2b0_D1 ha0b1_D1 ha1b2_D1 (hC4' c1' (by simp) d0' (by simp)) (hC4' c0' (by simp) d1' (by simp)) with
    ⟨C_par0, p1_0, p2_0, hC_par0, hnd1_0, hnd2_0, hp12_0, hlen1_0, hlen2_0, hp1_0C, hp2_0C, ha2b0_0,
     hp10_0, hp10_1, hp10_L, hp10_L1, hp20_0, hp20_1, hp20_L, hp20_L1⟩
  -- 4. Build `C_par1` in `D2 = D1 \ C_par0`: `(a1, b0)`, `a2 -> b1 -> ... -> c0' -> d0'`, `a0 -> b2 -> ... -> c1' -> d1'`
  set D2 := D1 \ C_par0
  have hD2_sub : D2 ⊆ D := Finset.sdiff_subset.trans hD1_sub
  have hdiff2 : ∀ v : V, (dOut (D \ D2) v : ℝ) ≤ (η + 2 / (m : ℝ)) * (m : ℝ) ∧
      (dIn (D \ D2) v : ℝ) ≤ (η + 2 / (m : ℝ)) * (m : ℝ) := by
    intro v
    have h := hdiff_sdiff_hc D1 C_par0 (η + 1 / (m : ℝ)) hD1_sub hC_par0 hdiff1 v
    have heq : η + 1 / (m : ℝ) + 1 / (m : ℝ) = η + 2 / (m : ℝ) := by ring
    rwa [heq] at h
  have hdeg2 := hdeg_sdiff_hc D1 C_par0 ((3 / 4 : ℝ) * α * (Fintype.card V : ℝ)) hC_par0 hdeg1
  have hC_par0_dOut : ∀ v : V, dOut C_par0 v = 1 := by
    intro v; rcases hC_par0.2.2 with ⟨g, hCg⟩
    have hn : 0 < Fintype.card V := by have := hC_par0.1; omega
    have hCeq : C_par0 = permGraph (g.permCongr (stdCycle (Fintype.card V) hn)) := by
      ext ⟨x, y⟩; rw [hCg, mem_permGraph, Finset.mem_image]
      constructor
      · rintro ⟨i, _, hi⟩; unfold dirCycleEdge at hi; rcases Prod.mk.inj hi with ⟨rfl, rfl⟩
        simp [Equiv.permCongr_apply, stdCycle]
      · intro h; refine ⟨g.symm x, Finset.mem_univ _, ?_⟩
        unfold dirCycleEdge; refine Prod.ext (Equiv.apply_symm_apply g x) ?_
        simpa [Equiv.permCongr_apply, stdCycle] using h
    rw [hCeq]; exact permGraph_dOut _ v
  have hnot_C_par0 : ∀ a b b' : V, (a, b) ∈ C_par0 → b ≠ b' → (a, b') ∉ C_par0 := by
    intro a b b' hab hne hab'
    have h1 := Finset.card_le_one.mp (le_of_eq (hC_par0_dOut a))
      (a, b) (Finset.mem_filter.mpr ⟨hab, rfl⟩)
      (a, b') (Finset.mem_filter.mpr ⟨hab', rfl⟩)
    exact hne (congrArg Prod.snd h1)
  have ha0b1_0 : (a0, b1) ∈ C_par0 := hp1_0C ((mem_pathEdges_iff p1_0 a0 b1).mpr ⟨0, by omega, hp10_0, hp10_1⟩)
  have ha1b2_0 : (a1, b2) ∈ C_par0 := hp2_0C ((mem_pathEdges_iff p2_0 a1 b2).mpr ⟨0, by omega, hp20_0, hp20_1⟩)
  have hc1d0_0 : (c1', d0') ∈ C_par0 := hp1_0C ((mem_pathEdges_iff p1_0 c1' d0').mpr ⟨L, by omega, hp10_L, hp10_L1⟩)
  have hc0d1_0 : (c0', d1') ∈ C_par0 := hp2_0C ((mem_pathEdges_iff p2_0 c0' d1').mpr ⟨L, by omega, hp20_L, hp20_L1⟩)
  have ha1b0_D2 : (a1, b0) ∈ D2 := Finset.mem_sdiff.mpr ⟨ha1b0_D1, hnot_C_par0 a1 b2 b0 ha1b2_0 hb02.symm⟩
  have ha2b1_D2 : (a2, b1) ∈ D2 := Finset.mem_sdiff.mpr ⟨ha2b1_D1, hnot_C_par0 a2 b0 b1 ha2b0_0 hb01⟩
  have ha0b2_D2 : (a0, b2) ∈ D2 := Finset.mem_sdiff.mpr ⟨ha0b2_D1, hnot_C_par0 a0 b1 b2 ha0b1_0 hb12⟩
  have hc0d0_D2 : (c0', d0') ∈ D2 := Finset.mem_sdiff.mpr ⟨hC4' c0' (by simp) d0' (by simp), hnot_C_par0 c0' d1' d0' hc0d1_0 hd01'.symm⟩
  have hc1d1_D2 : (c1', d1') ∈ D2 := Finset.mem_sdiff.mpr ⟨hC4' c1' (by simp) d1' (by simp), hnot_C_par0 c1' d0' d1' hc1d0_0 hd01'⟩
  have hU_nd1 : ([a1, a2, a0, c0', c1'] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨ha12, ha01.symm, Ne.symm hc0'_notK.2.1, Ne.symm hc1'_notK.2.1⟩,
      ⟨ha02.symm, Ne.symm hc0'_notK.2.2.1, Ne.symm hc1'_notK.2.2.1⟩,
      ⟨Ne.symm hc0'_notK.1, Ne.symm hc1'_notK.1⟩, hc01'⟩
  rcases hbuild_par D2 (η + 2 / (m : ℝ)) hD2_sub le_rfl hdeg2 hdiff2
      a1 a2 a0 c0' c1' b0 b1 b2 d0' d1'
      (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (fun y hy => by simp at hy; rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption)
      hU_nd1 hV_nd0 ha1b0_D2 ha2b1_D2 ha0b2_D2 hc0d0_D2 hc1d1_D2 with
    ⟨C_par1, p1_1, p2_1, hC_par1, hnd1_1, hnd2_1, hp12_1, hlen1_1, hlen2_1, hp1_1C, hp2_1C, ha1b0_1,
     hp11_0, hp11_1, hp11_L, hp11_L1, hp21_0, hp21_1, hp21_L, hp21_L1⟩
  -- 5. Package pairwise disjointness and containment in `D_avail`
  have hC_sw_sub : C_sw ⊆ D_avail := hC_sw.2.1
  have hC_par0_sub : C_par0 ⊆ D_avail := hC_par0.2.1.trans Finset.sdiff_subset
  have hC_par1_sub : C_par1 ⊆ D_avail := hC_par1.2.1.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
  have hdisj_sw_0 : Disjoint C_sw C_par0 := by
    rw [Finset.disjoint_left]; intro e he1 he2
    exact (Finset.mem_sdiff.mp (hC_par0.2.1 he2)).2 he1
  have hdisj_sw_1 : Disjoint C_sw C_par1 := by
    rw [Finset.disjoint_left]; intro e he1 he2
    exact (Finset.mem_sdiff.mp (Finset.sdiff_subset (hC_par1.2.1 he2))).2 he1
  have hdisj_0_1 : Disjoint C_par0 C_par1 := by
    rw [Finset.disjoint_left]; intro e he1 he2
    exact (Finset.mem_sdiff.mp (hC_par1.2.1 he2)).2 he1
  have hC_par0_av : IsDirHamiltonCycle D_avail C_par0 := ⟨hC_par0.1, hC_par0_sub, hC_par0.2.2⟩
  have hC_par1_av : IsDirHamiltonCycle D_avail C_par1 := ⟨hC_par1.1, hC_par1_sub, hC_par1.2.2⟩
  -- 6. Extract antipodal representations of `C_sw`, `C_par0`, `C_par1`
  rcases lockstep_antipodal_indices hC_sw p1_sw p2_sw hnd1_sw hnd2_sw hp12_sw hlen_sw hlen_sw2
      hp1_sub_sw hp2_sub_sw with ⟨hn, q_sw, h2q_sw, f_sw, hq_sw_ge, hC_sw_eq, hsw_orient⟩
  rcases lockstep_antipodal_indices hC_par0_av p1_0 p2_0 hnd1_0 hnd2_0 hp12_0 (by omega) (by omega)
      hp1_0C hp2_0C with ⟨_, q_0, h2q_0, f_0, hq_0_ge, hC_0_eq, h0_orient⟩
  rcases lockstep_antipodal_indices hC_par1_av p1_1 p2_1 hnd1_1 hnd2_1 hp12_1 (by omega) (by omega)
      hp1_1C hp2_1C with ⟨_, q_1, h2q_1, f_1, hq_1_ge, hC_1_eq, h1_orient⟩
  refine ⟨C_sw, C_par0, C_par1, hC_sw_sub, hC_par0_sub, hC_par1_sub,
    hdisj_sw_0, hdisj_sw_1, hdisj_0_1, hC_sw, hC_par0_av, hC_par1_av, ?_⟩
  -- 7. Delegate absorption + parity repair to `switch_triple_absorb_aux`
  have ha2b1_1 : (a2, b1) ∈ C_par1 := hp1_1C ((mem_pathEdges_iff p1_1 a2 b1).mpr ⟨0, by omega, hp11_0, hp11_1⟩)
  have ha0b2_1 : (a0, b2) ∈ C_par1 := hp2_1C ((mem_pathEdges_iff p2_1 a0 b2).mpr ⟨0, by omega, hp21_0, hp21_1⟩)
  have hc0d0_1 : (c0', d0') ∈ C_par1 := hp1_1C ((mem_pathEdges_iff p1_1 c0' d0').mpr ⟨L, by omega, hp11_L, hp11_L1⟩)
  have hc1d1_1 : (c1', d1') ∈ C_par1 := hp2_1C ((mem_pathEdges_iff p2_1 c1' d1').mpr ⟨L, by omega, hp21_L, hp21_L1⟩)
  have ha_not_slots : ∀ x ∈ ({a0, a1, a2} : Finset V), ∀ s ∈ slots, x ∉ s.verts := by
    intro x hx s hs hmem
    have hnot : x ∉ AllSlotVerts := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (Finset.mem_sdiff.mp (hA_sub (by simp))).2
      · exact (Finset.mem_sdiff.mp (hA_sub (by simp))).2
      · exact (Finset.mem_sdiff.mp (hA_sub (by simp))).2
    exact hnot ((hmem_ASV x).mpr ⟨s, hs, hmem⟩)
  have h0_b : (f_0 ⟨1, by omega⟩ = b1 ∧ f_0 ⟨1 + q_0, by omega⟩ = b2) ∨
      (f_0 ⟨1, by omega⟩ = b2 ∧ f_0 ⟨1 + q_0, by omega⟩ = b1) := by
    rcases h0_orient with hor | hor
    · left; have h := hor 1 (by omega); rwa [hp10_1, hp20_1] at h
    · right; have h := hor 1 (by omega); rwa [hp20_1, hp10_1] at h
  have h0_d : (f_0 ⟨L + 1, by omega⟩ = d0' ∧ f_0 ⟨L + 1 + q_0, by omega⟩ = d1') ∨
      (f_0 ⟨L + 1, by omega⟩ = d1' ∧ f_0 ⟨L + 1 + q_0, by omega⟩ = d0') := by
    rcases h0_orient with hor | hor
    · left; have h := hor (L + 1) (by omega); rwa [hp10_L1, hp20_L1] at h
    · right; have h := hor (L + 1) (by omega); rwa [hp20_L1, hp10_L1] at h
  have h1_b : (f_1 ⟨1, by omega⟩ = b1 ∧ f_1 ⟨1 + q_1, by omega⟩ = b2) ∨
      (f_1 ⟨1, by omega⟩ = b2 ∧ f_1 ⟨1 + q_1, by omega⟩ = b1) := by
    rcases h1_orient with hor | hor
    · left; have h := hor 1 (by omega); rwa [hp11_1, hp21_1] at h
    · right; have h := hor 1 (by omega); rwa [hp21_1, hp11_1] at h
  have h1_d : (f_1 ⟨L + 1, by omega⟩ = d0' ∧ f_1 ⟨L + 1 + q_1, by omega⟩ = d1') ∨
      (f_1 ⟨L + 1, by omega⟩ = d1' ∧ f_1 ⟨L + 1 + q_1, by omega⟩ = d0') := by
    rcases h1_orient with hor | hor
    · left; have h := hor (L + 1) (by omega); rwa [hp11_L1, hp21_L1] at h
    · right; have h := hor (L + 1) (by omega); rwa [hp21_L1, hp11_L1] at h
  exact switch_triple_absorb_aux hL hcardV hn slots C_sw C_par0 C_par1
    hdisj_sw_0 hdisj_sw_1 hdisj_0_1
    ⟨hC_par0_av.1, Subset.rfl, hC_par0_av.2.2⟩
    ⟨hC_par1_av.1, Subset.rfl, hC_par1_av.2.2⟩
    p1_sw p2_sw hlen_sw.symm q_sw q_0 q_1 h2q_sw h2q_0 h2q_1 f_sw f_0 f_1
    hq_sw_ge (by omega) (by omega) hC_sw_eq hC_0_eq hC_1_eq
    hsw_orient
    pos_sw (fun k => (hpos_sw k).1) (fun k => (hpos_sw k).2.1)
    (fun k => ⟨(hpos_sw k).2.2.1, (hpos_sw k).2.2.2.1, (hpos_sw k).2.2.2.2.1, (hpos_sw k).2.2.2.2.2⟩)
    a0 a1 a2 b0 b1 b2 c0' c1' d0' d1'
    hb01 hb02 hd0'_notK.2.2.2.2.1 hd0'_notK.2.2.2.2.2 hd1'_notK.2.2.2.2.1 hd1'_notK.2.2.2.2.2
    ha_not_slots hab0_sw ha1b1_sw ha2b2_sw
    ha0b1_0 ha1b2_0 ha2b0_0 hc0d1_0 hc1d0_0
    ha2b1_1 ha0b2_1 ha1b0_1 hc0d0_1 hc1d1_1
    hstart_sw.2.1 hstart_sw.2.2.2.1 hstart_sw.2.2.2.2.2
    h0_b h0_d h1_b h1_d

end Helpers

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.PathSwitch
