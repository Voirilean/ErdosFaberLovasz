import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux

/-!
# 1-factor cycle-merging utilities for Section 5.11 (Osthus--Staden)

Basic graph-theoretic lemmas on 1-factors, their cycle closures `cycleSub`,
replacing a cycle-closed sub-1-factor by a directed Hamilton cycle on its
support, and recognizing a strongly connected 1-factor as a directed Hamilton
cycle.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Merge

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux

section OneFactor

variable {V : Type} [Fintype V] [DecidableEq V]

lemma existsUnique_out_of_dOut_eq_one {F : Finset (V × V)} {v : V} (h : dOut F v = 1) :
    ∃! w : V, (v, w) ∈ F := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have hmem : a ∈ F.filter (fun p => p.1 = v) := by rw [ha]; simp
  rw [Finset.mem_filter] at hmem
  refine ⟨a.2, ?_, ?_⟩
  · simpa [← hmem.2] using hmem.1
  · intro w hw
    have hw' : (v, w) ∈ F.filter (fun p => p.1 = v) := Finset.mem_filter.mpr ⟨hw, rfl⟩
    rw [ha, Finset.mem_singleton] at hw'
    exact congrArg Prod.snd hw'

lemma existsUnique_in_of_dIn_eq_one {F : Finset (V × V)} {v : V} (h : dIn F v = 1) :
    ∃! u : V, (u, v) ∈ F := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have hmem : a ∈ F.filter (fun p => p.2 = v) := by rw [ha]; simp
  rw [Finset.mem_filter] at hmem
  refine ⟨a.1, ?_, ?_⟩
  · simpa [← hmem.2] using hmem.1
  · intro u hu
    have hu' : (u, v) ∈ F.filter (fun p => p.2 = v) := Finset.mem_filter.mpr ⟨hu, rfl⟩
    rw [ha, Finset.mem_singleton] at hu'
    exact congrArg Prod.fst hu'

/-- Underlying permutation of a 1-factor `F` on `V`. -/
noncomputable def ofPerm {F : Finset (V × V)} (hF : IsOneFactor F) : Equiv.Perm V := by
  classical
  refine
    { toFun := fun v => (existsUnique_out_of_dOut_eq_one (hF.1 v).1).choose
      invFun := fun v => (existsUnique_in_of_dIn_eq_one (hF.1 v).2).choose
      left_inv := fun v => ?_
      right_inv := fun v => ?_ }
  · have h1 := (existsUnique_out_of_dOut_eq_one (hF.1 v).1).choose_spec.1
    exact ((existsUnique_in_of_dIn_eq_one (hF.1 _).2).choose_spec.2 v h1).symm
  · have h1 := (existsUnique_in_of_dIn_eq_one (hF.1 v).2).choose_spec.1
    exact ((existsUnique_out_of_dOut_eq_one (hF.1 _).1).choose_spec.2 v h1).symm

lemma mem_of_ofPerm_eq {F : Finset (V × V)} (hF : IsOneFactor F) {u v : V} :
    (u, v) ∈ F ↔ ofPerm hF u = v := by
  constructor
  · intro h
    exact ((existsUnique_out_of_dOut_eq_one (hF.1 u).1).choose_spec.2 v h).symm
  · rintro rfl
    exact (existsUnique_out_of_dOut_eq_one (hF.1 u).1).choose_spec.1

/-- Reachability along directed arcs of `F`. -/
def ofReach (F : Finset (V × V)) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y => (x, y) ∈ F) u v

lemma ofReach_refl (F : Finset (V × V)) (u : V) : ofReach F u u :=
  Relation.ReflTransGen.refl

lemma ofReach_step {F : Finset (V × V)} {u v : V} (h : (u, v) ∈ F) : ofReach F u v :=
  Relation.ReflTransGen.single h

lemma ofReach_trans {F : Finset (V × V)} {u v w : V}
    (h1 : ofReach F u v) (h2 : ofReach F v w) : ofReach F u w :=
  Relation.ReflTransGen.trans h1 h2

lemma ofReach_iff_pow {F : Finset (V × V)} (hF : IsOneFactor F) (u v : V) :
    ofReach F u v ↔ ∃ n : ℕ, ((ofPerm hF) ^ n) u = v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨n, rfl⟩
      refine ⟨n + 1, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, ← (mem_of_ofPerm_eq hF).mp hstep]
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact ofReach_refl F u
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ofReach_trans ih (ofReach_step ((mem_of_ofPerm_eq hF).mpr rfl))

lemma ofReach_symm {F : Finset (V × V)} (hF : IsOneFactor F) {u v : V}
    (h : ofReach F u v) : ofReach F v u := by
  rw [ofReach_iff_pow hF] at h ⊢
  rcases h with ⟨n, rfl⟩
  have hord : 0 < orderOf (ofPerm hF) := orderOf_pos (ofPerm hF)
  let q := n / orderOf (ofPerm hF) + 1
  have hle : n ≤ q * orderOf (ofPerm hF) := by
    simpa [q, mul_comm] using le_of_lt (Nat.lt_mul_div_succ n hord)
  refine ⟨q * orderOf (ofPerm hF) - n, ?_⟩
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle,
    pow_mul', pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]

/-- The cycle-closed sub-1-factor of `F` consisting of all cycles touching `S`. -/
noncomputable def cycleSub (F : Finset (V × V)) (S : Finset V) : Finset (V × V) := by
  classical
  exact F.filter (fun a => ∃ u ∈ S, ofReach F a.1 u)

lemma cycleSub_subset (F : Finset (V × V)) (S : Finset V) : cycleSub F S ⊆ F := by
  classical
  exact Finset.filter_subset _ _

lemma mem_cycleSub_iff {F : Finset (V × V)} {S : Finset V} {a : V × V} :
    a ∈ cycleSub F S ↔ a ∈ F ∧ ∃ u ∈ S, ofReach F a.1 u := by
  classical
  simp [cycleSub]

lemma mem_incidentVerts_cycleSub {F : Finset (V × V)} (hF : IsOneFactor F) (S : Finset V) (v : V) :
    v ∈ incidentVerts (cycleSub F S) ↔ ∃ u ∈ S, ofReach F v u := by
  classical
  simp only [incidentVerts, Finset.mem_filter, Finset.mem_univ, true_and, mem_cycleSub_iff]
  constructor
  · rintro (⟨w, ⟨_, h⟩⟩ | ⟨w, ⟨hw, u, hu, hwu⟩⟩)
    · exact h
    · exact ⟨u, hu, ofReach_trans (ofReach_symm hF (ofReach_step hw)) hwu⟩
  · intro h
    left
    exact ⟨ofPerm hF v, (mem_of_ofPerm_eq hF).mpr rfl, h⟩

lemma isOneFactorOnSupport_cycleSub {F : Finset (V × V)} (hF : IsOneFactor F) (S : Finset V) :
    IsOneFactorOnSupport (cycleSub F S) := by
  constructor
  · intro a ha
    exact hF.2 a (cycleSub_subset F S ha)
  · intro v hv
    have hv' : ∃ u ∈ S, ofReach F v u := (mem_incidentVerts_cycleSub hF S v).mp hv
    constructor
    · have heq : (cycleSub F S).filter (fun a => a.1 = v) = F.filter (fun a => a.1 = v) := by
        ext a
        simp only [Finset.mem_filter, mem_cycleSub_iff]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨ha, rfl⟩
        · rintro ⟨ha, rfl⟩; exact ⟨⟨ha, hv'⟩, rfl⟩
      rw [dOut, heq]
      exact (hF.1 v).1
    · have heq : (cycleSub F S).filter (fun a => a.2 = v) = F.filter (fun a => a.2 = v) := by
        ext a
        simp only [Finset.mem_filter, mem_cycleSub_iff]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨ha, rfl⟩
        · rintro ⟨ha, rfl⟩
          rcases hv' with ⟨u, hu, hvu⟩
          exact ⟨⟨ha, u, hu, ofReach_trans (ofReach_step ha) hvu⟩, rfl⟩
      rw [dIn, heq]
      exact (hF.1 v).2

lemma ofReach_cycleSub_of_ofReach {F : Finset (V × V)} (hF : IsOneFactor F) (S : Finset V)
    {v w : V} (hv : ∃ u ∈ S, ofReach F v u) (hvw : ofReach F v w) :
    ofReach (cycleSub F S) v w := by
  induction hvw with
  | refl => exact ofReach_refl _ _
  | tail h1 hstep ih =>
    rcases hv with ⟨u, hu, hvu⟩
    have h1' : ∃ u ∈ S, ofReach F _ u := ⟨u, hu, ofReach_trans (ofReach_symm hF h1) hvu⟩
    exact ofReach_trans ih (ofReach_step (mem_cycleSub_iff.mpr ⟨hstep, h1'⟩))

lemma dirHamiltonCycleOn_props {D C : Finset (V × V)} {U : Finset V}
    (hC : IsDirHamiltonCycleOn D C U) :
    (∀ a ∈ C, a.1 ∈ U ∧ a.2 ∈ U ∧ a.1 ≠ a.2) ∧
    (∀ v ∈ U, dOut C v = 1 ∧ dIn C v = 1) ∧
    (∀ u ∈ U, ∀ v ∈ U, ofReach C u v) := by
  rcases hC with ⟨hU3, _, f, hfinj, hfimg, hCeq⟩
  have hUpos : 0 < U.card := by omega
  have hmemU : ∀ i : Fin U.card, f i ∈ U := fun i => by
    rw [← hfimg]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hstep : ∀ i : Fin U.card,
      (f i, f ⟨(i.1 + 1) % U.card, Nat.mod_lt _ hUpos⟩) ∈ C := fun i => by
    rw [hCeq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rw [hCeq, Finset.mem_image] at ha
    rcases ha with ⟨i, _, rfl⟩
    refine ⟨hmemU i, hmemU _, ?_⟩
    intro heq
    have hi := hfinj heq
    have hval : i.1 = (i.1 + 1) % U.card := congrArg Fin.val hi
    have hlt : i.1 < U.card := i.2
    by_cases hlast : i.1 + 1 < U.card
    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
    · have : i.1 + 1 = U.card := by omega
      rw [this, Nat.mod_self] at hval; omega
  · intro v hv
    rw [← hfimg, Finset.mem_image] at hv
    rcases hv with ⟨i, _, rfl⟩
    constructor
    · rw [dOut, Finset.card_eq_one]
      refine ⟨(f i, f ⟨(i.1 + 1) % U.card, Nat.mod_lt _ hUpos⟩), ?_⟩
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, ha1⟩
        rw [hCeq, Finset.mem_image] at ha
        rcases ha with ⟨j, _, rfl⟩
        have hji : j = i := hfinj ha1
        subst hji; rfl
      · rintro rfl; exact ⟨hstep i, rfl⟩
    · let prev : Fin U.card := ⟨(i.1 + U.card - 1) % U.card, Nat.mod_lt _ hUpos⟩
      have hprev_succ : (prev.1 + 1) % U.card = i.1 := by
        dsimp only [prev]
        have hi := i.2
        by_cases h0 : i.1 = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : U.card - 1 < U.card)]
          have : U.card - 1 + 1 = U.card := by omega
          rw [this, Nat.mod_self]
        · have h1 : i.1 + U.card - 1 = U.card + (i.1 - 1) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.1 - 1 < U.card)]
          have h2 : i.1 - 1 + 1 = i.1 := by omega
          rw [h2, Nat.mod_eq_of_lt hi]
      rw [dIn, Finset.card_eq_one]
      refine ⟨(f prev, f i), ?_⟩
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, ha2⟩
        rw [hCeq, Finset.mem_image] at ha
        rcases ha with ⟨j, _, rfl⟩
        have hj : (⟨(j.1 + 1) % U.card, Nat.mod_lt _ hUpos⟩ : Fin U.card) = i := hfinj ha2
        have hjval : (j.1 + 1) % U.card = i.1 := congrArg Fin.val hj
        have hjeq : j = prev := by
          ext; dsimp only [prev]
          have hjlt := j.2
          by_cases hlast : j.1 + 1 < U.card
          · rw [Nat.mod_eq_of_lt hlast] at hjval
            have h1 : i.1 + U.card - 1 = U.card + j.1 := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hjlt]
          · have hj1 : j.1 + 1 = U.card := by omega
            rw [hj1, Nat.mod_self] at hjval
            rw [← hjval, zero_add, Nat.mod_eq_of_lt (by omega : U.card - 1 < U.card)]
            omega
        subst hjeq
        exact Prod.ext rfl (by rw [hj])
      · rintro rfl
        have hp := hstep prev
        have heq : (⟨(prev.1 + 1) % U.card, Nat.mod_lt _ hUpos⟩ : Fin U.card) = i :=
          Fin.ext hprev_succ
        rw [heq] at hp
        exact ⟨hp, rfl⟩
  · intro u hu v hv
    rw [← hfimg, Finset.mem_image] at hu hv
    rcases hu with ⟨i, _, rfl⟩
    rcases hv with ⟨j, _, rfl⟩
    have hwalk : ∀ d : ℕ, ofReach C (f i) (f ⟨(i.1 + d) % U.card, Nat.mod_lt _ hUpos⟩) := by
      intro d
      induction d with
      | zero =>
        have : (⟨(i.1 + 0) % U.card, Nat.mod_lt _ hUpos⟩ : Fin U.card) = i := by
          ext; simp [Nat.mod_eq_of_lt i.2]
        rw [this]; exact ofReach_refl C _
      | succ d ih =>
        have hmod : ((i.1 + d) % U.card + 1) % U.card = (i.1 + (d + 1)) % U.card := by
          rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hs := hstep ⟨(i.1 + d) % U.card, Nat.mod_lt _ hUpos⟩
        have hfin : (⟨((i.1 + d) % U.card + 1) % U.card, Nat.mod_lt _ hUpos⟩ : Fin U.card) =
            ⟨(i.1 + (d + 1)) % U.card, Nat.mod_lt _ hUpos⟩ := Fin.ext hmod
        rw [hfin] at hs
        exact ofReach_trans ih (ofReach_step hs)
    let d := (j.1 + U.card - i.1) % U.card
    have hd : (i.1 + d) % U.card = j.1 := by
      dsimp only [d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hi := i.2; have hj := j.2
      have : i.1 + (j.1 + U.card - i.1) = U.card + j.1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
    have hfin : (⟨(i.1 + d) % U.card, Nat.mod_lt _ hUpos⟩ : Fin U.card) = j := Fin.ext hd
    simpa only [hfin] using hwalk d

/-- Replacing `F_sub = cycleSub F S` by a Hamilton cycle `C` on `incidentVerts F_sub`
yields a 1-factor `F' = (F \ F_sub) ∪ C` whose cycles coarsen those of `F` and merge
all of `incidentVerts F_sub` into a single cycle. -/
lemma replace_cycleSub_props {F G C : Finset (V × V)} (hF : IsOneFactor F) (S : Finset V)
    (hC : IsDirHamiltonCycleOn (cycleSub F S ∪ G) C (incidentVerts (cycleSub F S))) :
    let F_sub := cycleSub F S
    let F' := (F \ F_sub) ∪ C
    IsOneFactor F' ∧
    (∀ u v : V, ofReach F u v → ofReach F' u v) ∧
    (∀ u ∈ incidentVerts F_sub, ∀ v ∈ incidentVerts F_sub, ofReach F' u v) ∧
    (∀ a ∈ F, (∀ a' ∈ C, a'.1 = a.1 → a' ∈ F_sub) → a ∈ F') := by
  classical
  dsimp only
  set F_sub := cycleSub F S
  set U := incidentVerts F_sub
  set F' := (F \ F_sub) ∪ C
  obtain ⟨hC_vert, hC_deg, hC_reach⟩ := dirHamiltonCycleOn_props hC
  have hFsub_deg := (isOneFactorOnSupport_cycleSub hF S).2
  have hdisj : Disjoint (F \ F_sub) C := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have haU : a.1 ∈ U := (hC_vert a ha2).1
    have haF : a ∈ F := (Finset.mem_sdiff.mp ha1).1
    have haSub : a ∈ F_sub := mem_cycleSub_iff.mpr ⟨haF, (mem_incidentVerts_cycleSub hF S a.1).mp haU⟩
    exact (Finset.mem_sdiff.mp ha1).2 haSub
  have h1fac : IsOneFactor F' := by
    constructor
    · intro v
      by_cases hv : v ∈ U
      · have hzeroOut : ((F \ F_sub).filter (fun a => a.1 = v)) = ∅ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.not_mem_empty, iff_false]
          rintro ⟨⟨haF, haNot⟩, rfl⟩
          exact haNot (mem_cycleSub_iff.mpr ⟨haF, (mem_incidentVerts_cycleSub hF S a.1).mp hv⟩)
        have hzeroIn : ((F \ F_sub).filter (fun a => a.2 = v)) = ∅ := by
          ext a; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.not_mem_empty, iff_false]
          rintro ⟨⟨haF, haNot⟩, rfl⟩
          rcases (mem_incidentVerts_cycleSub hF S a.2).mp hv with ⟨u, hu, hvu⟩
          exact haNot (mem_cycleSub_iff.mpr ⟨haF, u, hu, ofReach_trans (ofReach_step haF) hvu⟩)
        constructor
        · rw [dOut, Finset.filter_union, hzeroOut, Finset.empty_union]; exact (hC_deg v hv).1
        · rw [dIn, Finset.filter_union, hzeroIn, Finset.empty_union]; exact (hC_deg v hv).2
      · have hzeroOut : (C.filter (fun a => a.1 = v)) = ∅ := by
          ext a; simp only [Finset.mem_filter, Finset.not_mem_empty, iff_false]
          rintro ⟨haC, rfl⟩; exact hv (hC_vert a haC).1
        have hzeroIn : (C.filter (fun a => a.2 = v)) = ∅ := by
          ext a; simp only [Finset.mem_filter, Finset.not_mem_empty, iff_false]
          rintro ⟨haC, rfl⟩; exact hv (hC_vert a haC).2.1
        have hEqOut : (F \ F_sub).filter (fun a => a.1 = v) = F.filter (fun a => a.1 = v) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨ha, rfl⟩
          · rintro ⟨ha, rfl⟩
            refine ⟨⟨ha, fun hsub => hv ?_⟩, rfl⟩
            exact (mem_incidentVerts_cycleSub hF S a.1).mpr (mem_cycleSub_iff.mp hsub).2
        have hEqIn : (F \ F_sub).filter (fun a => a.2 = v) = F.filter (fun a => a.2 = v) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨ha, rfl⟩
          · rintro ⟨ha, rfl⟩
            refine ⟨⟨ha, fun hsub => hv ?_⟩, rfl⟩
            rcases (mem_cycleSub_iff.mp hsub).2 with ⟨u, hu, hau⟩
            exact (mem_incidentVerts_cycleSub hF S a.2).mpr
              ⟨u, hu, ofReach_trans (ofReach_symm hF (ofReach_step ha)) hau⟩
        constructor
        · rw [dOut, Finset.filter_union, hzeroOut, Finset.union_empty, hEqOut]; exact (hF.1 v).1
        · rw [dIn, Finset.filter_union, hzeroIn, Finset.union_empty, hEqIn]; exact (hF.1 v).2
    · intro a ha
      rcases Finset.mem_union.mp ha with ha1 | ha2
      · exact hF.2 a (Finset.mem_sdiff.mp ha1).1
      · exact (hC_vert a ha2).2.2
  have hreach_C : ∀ u v : V, ofReach C u v → ofReach F' u v := fun u v h =>
    Relation.ReflTransGen.mono (fun _ _ hab => Finset.mem_union_right _ hab) h
  refine ⟨h1fac, ?_, ?_, ?_⟩
  · intro u v huv
    induction huv with
    | refl => exact ofReach_refl F' _
    | @tail b c _ hbc ih =>
      refine ofReach_trans ih ?_
      by_cases hbU : b ∈ U
      · have hcU : c ∈ U := by
          rcases (mem_incidentVerts_cycleSub hF S b).mp hbU with ⟨w, hw, hbw⟩
          exact (mem_incidentVerts_cycleSub hF S c).mpr
            ⟨w, hw, ofReach_trans (ofReach_symm hF (ofReach_step hbc)) hbw⟩
        exact hreach_C b c (hC_reach b hbU c hcU)
      · have hnotSub : (b, c) ∉ F_sub := fun h =>
          hbU ((mem_incidentVerts_cycleSub hF S b).mpr (mem_cycleSub_iff.mp h).2)
        exact ofReach_step (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hbc, hnotSub⟩))
  · intro u hu v hv
    exact hreach_C u v (hC_reach u hu v hv)
  · intro a ha hpres
    by_cases haSub : a ∈ F_sub
    · have haU : a.1 ∈ U := (mem_incidentVerts_cycleSub hF S a.1).mpr (mem_cycleSub_iff.mp haSub).2
      obtain ⟨w, hwC, _⟩ := existsUnique_out_of_dOut_eq_one (hC_deg a.1 haU).1
      have hwSub : (a.1, w) ∈ F_sub := hpres (a.1, w) hwC rfl
      have huniq := existsUnique_out_of_dOut_eq_one (hFsub_deg a.1 haU).1
      have heq : a.2 = w := (huniq.unique haSub hwSub)
      have hpair : a = (a.1, w) := Prod.ext rfl heq
      rw [hpair]
      exact Finset.mem_union_right _ hwC
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, haSub⟩)

/-- A 1-factor on `V` (`|V| ≥ 3`) in which every vertex can reach every other vertex
is a directed Hamilton cycle. -/
lemma isDirHamiltonCycle_of_oneFactor_connected {D F : Finset (V × V)}
    (hF : IsOneFactor F) (hsub : F ⊆ D) (hcard : 3 ≤ Fintype.card V)
    (hconn : ∀ u v : V, ofReach F u v) :
    IsDirHamiltonCycle D F := by
  have hpos : 0 < Fintype.card V := by omega
  have hne : Nonempty V := Fintype.card_pos_iff.mp hpos
  let v0 : V := Classical.arbitrary V
  let π : Equiv.Perm V := ofPerm hF
  let n : ℕ := Fintype.card V
  let g : Fin n → V := fun i => (π ^ i.1) v0
  have hsurj : Function.Surjective g := by
    intro v
    obtain ⟨k, hk⟩ := (ofReach_iff_pow hF v0 v).mp (hconn v0 v)
    -- Take the least `k` with `(π ^ k) v0 = v`; it must be `< n`.
    let P : ℕ → Prop := fun m => (π ^ m) v0 = v
    classical
    have hex : ∃ m, P m := ⟨k, hk⟩
    let m := Nat.find hex
    have hm : (π ^ m) v0 = v := Nat.find_spec hex
    have hmlt : m < n := by
      by_contra hge
      push_neg at hge
      have hnotinj : ¬ Function.Injective (fun j : Fin (m + 1) => (π ^ j.1) v0) := by
        intro hinj
        have := Fintype.card_le_of_injective _ hinj
        simp only [Fintype.card_fin] at this
        omega
      rw [Function.Injective] at hnotinj
      push_neg at hnotinj
      rcases hnotinj with ⟨a, b, hab, hne_ab⟩
      wlog hlt : a.1 < b.1 generalizing a b
      · exact this b a hab.symm hne_ab.symm (by omega)
      have hstep_cancel : (π ^ (b.1 - a.1)) v0 = v0 := by
        have h1 : (π ^ a.1) ((π ^ (b.1 - a.1)) v0) = (π ^ a.1) v0 := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
          exact hab.symm
        exact (π ^ a.1).injective h1
      let d := b.1 - a.1
      have hdpos : 0 < d := by omega
      have hdle : d ≤ m := by omega
      have hsmaller : (π ^ (m - d)) v0 = v := by
        calc (π ^ (m - d)) v0 = (π ^ (m - d)) ((π ^ d) v0) := by rw [hstep_cancel]
          _ = (π ^ (m - d + d)) v0 := by rw [← Equiv.Perm.mul_apply, ← pow_add]
          _ = (π ^ m) v0 := by rw [Nat.sub_add_cancel hdle]
          _ = v := hm
      exact Nat.find_min hex (by omega : m - d < m) hsmaller
    exact ⟨⟨m, hmlt⟩, hm⟩
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, by simp [n]⟩
  let f : Fin n ≃ V := Equiv.ofBijective g hbij
  have hwrap : (π ^ n) v0 = v0 := by
    have ⟨i, hi⟩ := hsurj ((π ^ n) v0)
    by_cases hi0 : i.1 = 0
    · rw [← hi]; dsimp only [g]; rw [hi0]; rfl
    · exfalso
      have h1 : (π ^ i.1) ((π ^ (n - i.1)) v0) = (π ^ i.1) v0 := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt i.2)]
        exact hi.symm
      have h2 : (π ^ (n - i.1)) v0 = v0 := (π ^ i.1).injective h1
      have h3 : g ⟨n - i.1, by omega⟩ = g ⟨0, hpos⟩ := h2
      have h4 := hbij.1 h3
      have h5 : n - i.1 = 0 := congrArg Fin.val h4
      omega
  refine ⟨hcard, hsub, f, ?_⟩
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, dirCycleEdge]
  constructor
  · intro ha
    obtain ⟨i, hi⟩ := f.surjective a.1
    refine ⟨i, Prod.ext hi ?_⟩
    have ha2 : π a.1 = a.2 := (mem_of_ofPerm_eq hF).mp ha
    rw [← ha2, ← hi]
    change (π ^ ((i.1 + 1) % n)) v0 = π ((π ^ i.1) v0)
    by_cases hlast : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlast, pow_succ', Equiv.Perm.mul_apply]
    · have hi1 : i.1 + 1 = n := by omega
      rw [hi1, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply,
        ← pow_succ', hi1, hwrap]
  · rintro ⟨i, rfl⟩
    rw [mem_of_ofPerm_eq hF]
    change π ((π ^ i.1) v0) = (π ^ ((i.1 + 1) % n)) v0
    by_cases hlast : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlast, pow_succ', Equiv.Perm.mul_apply]
    · have hi1 : i.1 + 1 = n := by omega
      rw [hi1, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply,
        ← pow_succ', hi1, hwrap]

end OneFactor

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Merge
