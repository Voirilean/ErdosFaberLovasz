import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham.PathForest

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux

section CycleGlue

variable {V : Type} [Fintype V] [DecidableEq V]

-- If M is built from a single cycle cycPerm hn f on A via g : A ≃ B extending
-- pathStart Q on S_bad = {a ∈ A | pathStart Q a ∈ B}, and S_bad is a proper subset of A,
-- then Q ∪ M remains acyclic.
lemma noClosedCycle_union_cyclic_matching {Q : Finset (V × V)}
    (hAcyc : NoClosedCycle Q) (hDeg : ∀ v, dOut Q v ≤ 1 ∧ dIn Q v ≤ 1)
    {A B : Finset V} (hOutA : ∀ a ∈ A, dOut Q a = 0) (hInB : ∀ b ∈ B, dIn Q b = 0)
    (hApos : 0 < A.card) (f : Fin A.card ≃ {a // a ∈ A}) (g : {a // a ∈ A} ≃ {b // b ∈ B})
    (hg_ext : ∀ a : {a // a ∈ A}, pathStart Q a.1 ∈ B → (g a).1 = pathStart Q a.1)
    (hnot_all_bad : ∃ a : {a // a ∈ A}, pathStart Q a.1 ∉ B) :
    NoClosedCycle (Q ∪ Finset.univ.image (fun a : {a // a ∈ A} =>
      (a.1, (g (cycPerm hApos f a)).1))) := by
  set M := Finset.univ.image (fun a : {a // a ∈ A} => (a.1, (g (cycPerm hApos f a)).1))
  intro W hWne hWout
  set WA : Finset {a // a ∈ A} := Finset.univ.filter (fun a => a.1 ∈ W)
  have hWA_ne : WA.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hAcyc W hWne ?_
    intro u hu
    rcases hWout u hu with ⟨w, hw, huw⟩
    rcases Finset.mem_union.mp huw with hQ | hM
    · exact ⟨w, hw, hQ⟩
    · rcases Finset.mem_image.mp hM with ⟨a, _, haeq⟩
      have hau : a.1 = u := congrArg Prod.fst haeq
      have : a ∈ WA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau ▸ hu⟩
      rw [hemp] at this
      exact absurd this (Finset.not_mem_empty _)
  have hstep : ∀ a ∈ WA, cycPerm hApos f a ∈ WA ∧ pathStart Q (cycPerm hApos f a).1 ∈ B := by
    intro a ha
    have haW : a.1 ∈ W := (Finset.mem_filter.mp ha).2
    rcases hWout a.1 haW with ⟨w, hw, haw⟩
    have hawM : (a.1, w) ∈ M := by
      rcases Finset.mem_union.mp haw with hQ | hM
      · have h0 := hOutA a.1 a.2
        have hpos : 0 < dOut Q a.1 := Finset.card_pos.mpr ⟨(a.1, w), Finset.mem_filter.mpr ⟨hQ, rfl⟩⟩
        omega
      · exact hM
    rcases Finset.mem_image.mp hawM with ⟨a', _, hpeq⟩
    have haa' : a' = a := Subtype.ext (congrArg Prod.fst hpeq)
    rw [haa'] at hpeq
    have hw_eq : w = (g (cycPerm hApos f a)).1 := (congrArg Prod.snd hpeq).symm
    subst hw_eq
    set b := g (cycPerm hApos f a)
    have hwalk : ∀ k : ℕ, (succStep Q)^[k] b.1 ∈ W := by
      intro k
      induction k with
      | zero => exact hw
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        by_cases h0 : dOut Q ((succStep Q)^[k] b.1) = 0
        · rw [succStep_eq_self_of_dOut_zero h0]; exact ih
        · rcases hWout _ ih with ⟨z, hzW, hzk⟩
          rcases Finset.mem_union.mp hzk with hQ | hM
          · rw [succStep_unique (fun x => (hDeg x).1) hQ]; exact hzW
          · rcases Finset.mem_image.mp hM with ⟨x, _, hxeq⟩
            have h0' := hOutA x.1 x.2
            have hxeq1 : x.1 = (succStep Q)^[k] b.1 := congrArg Prod.fst hxeq
            rw [hxeq1] at h0'
            exact absurd h0' h0
    have hendW : pathEnd Q b.1 ∈ W := hwalk (Fintype.card V)
    have hend0 : dOut Q (pathEnd Q b.1) = 0 := dOut_pathEnd_eq_zero hAcyc b.1
    rcases hWout _ hendW with ⟨z, _, hzk⟩
    rcases Finset.mem_union.mp hzk with hQ | hM
    · have hpos : 0 < dOut Q (pathEnd Q b.1) :=
        Finset.card_pos.mpr ⟨(pathEnd Q b.1, z), Finset.mem_filter.mpr ⟨hQ, rfl⟩⟩
      omega
    · rcases Finset.mem_image.mp hM with ⟨c, _, hceq⟩
      have hce : c.1 = pathEnd Q b.1 := congrArg Prod.fst hceq
      have hps : pathStart Q c.1 = b.1 := by
        rw [hce, pathStart_pathEnd hAcyc (fun x => (hDeg x).2),
          pathStart_eq_self_of_dIn_zero (hInB b.1 b.2)]
      have hpsB : pathStart Q c.1 ∈ B := hps ▸ b.2
      have hgc : g c = b := Subtype.ext (by rw [hg_ext c hpsB, hps])
      have hc_eq : c = cycPerm hApos f a := g.injective hgc
      subst hc_eq
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce ▸ hendW⟩, hpsB⟩
  have hWA_univ : WA = Finset.univ :=
    cycPerm_invariant_univ hApos f hWA_ne (fun a ha => (hstep a ha).1)
  rcases hnot_all_bad with ⟨a0, ha0⟩
  have hpre : (cycPerm hApos f).symm a0 ∈ WA := by rw [hWA_univ]; exact Finset.mem_univ _
  have hbad := (hstep _ hpre).2
  rw [Equiv.apply_symm_apply] at hbad
  exact ha0 hbad

-- Degree lemmas for a bijection-induced matching M.
lemma dOut_bijection_matching {A B : Finset V} (h : {a // a ∈ A} ≃ {b // b ∈ B}) (v : V) :
    dOut (Finset.univ.image (fun a : {a // a ∈ A} => (a.1, (h a).1))) v =
      if v ∈ A then 1 else 0 := by
  set M := Finset.univ.image (fun a : {a // a ∈ A} => (a.1, (h a).1))
  split_ifs with hv
  · unfold dOut
    rw [Finset.card_eq_one]
    refine ⟨(v, (h ⟨v, hv⟩).1), ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton, M, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, hfst⟩
      have ha : a = ⟨v, hv⟩ := Subtype.ext hfst
      subst ha; rfl
    · rintro rfl
      exact ⟨⟨⟨v, hv⟩, rfl⟩, rfl⟩
  · unfold dOut
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p hp rfl
    rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
    exact hv a.2

lemma dIn_bijection_matching {A B : Finset V} (h : {a // a ∈ A} ≃ {b // b ∈ B}) (v : V) :
    dIn (Finset.univ.image (fun a : {a // a ∈ A} => (a.1, (h a).1))) v =
      if v ∈ B then 1 else 0 := by
  set M := Finset.univ.image (fun a : {a // a ∈ A} => (a.1, (h a).1))
  split_ifs with hv
  · unfold dIn
    rw [Finset.card_eq_one]
    set a0 := h.symm ⟨v, hv⟩
    refine ⟨(a0.1, v), ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton, M, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, hsnd⟩
      have hha : h a = ⟨v, hv⟩ := Subtype.ext hsnd
      have ha : a = a0 := by dsimp only [a0]; rw [← hha, Equiv.symm_apply_apply]
      subst ha
      exact Prod.ext rfl hsnd
    · rintro rfl
      refine ⟨⟨a0, ?_⟩, rfl⟩
      dsimp only [a0]
      simp
  · unfold dIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p hp rfl
    rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
    exact hv (h a).2

-- When A = {v | dOut Q v = 0}, B = {v | dIn Q v = 0}, g is pathStart Q, and f enumerates A,
-- adding the cyclic matching M turns Q into a single directed Hamilton cycle.
lemma isDirHamiltonCycle_union_cyclic_matching {Q : Finset (V × V)}
    (hn3 : 3 ≤ Fintype.card V)
    (hAcyc : NoClosedCycle Q) (hDeg : ∀ v, dOut Q v ≤ 1 ∧ dIn Q v ≤ 1)
    {A B : Finset V}
    (hA_iff : ∀ v : V, v ∈ A ↔ dOut Q v = 0)
    (hB_iff : ∀ v : V, v ∈ B ↔ dIn Q v = 0)
    (hApos : 0 < A.card) (f : Fin A.card ≃ {a // a ∈ A}) (g : {a // a ∈ A} ≃ {b // b ∈ B})
    (hg_eq : ∀ a : {a // a ∈ A}, (g a).1 = pathStart Q a.1) :
    IsDirHamiltonCycle
      (Q ∪ Finset.univ.image (fun a : {a // a ∈ A} => (a.1, (g (cycPerm hApos f a)).1)))
      (Q ∪ Finset.univ.image (fun a : {a // a ∈ A} => (a.1, (g (cycPerm hApos f a)).1))) := by
  set h := (cycPerm hApos f).trans g
  set M := Finset.univ.image (fun a : {a // a ∈ A} => (a.1, (h a).1))
  set C := Q ∪ M
  have hdisj : Disjoint Q M := by
    rw [Finset.disjoint_left]
    intro p hpQ hpM
    rcases Finset.mem_image.mp hpM with ⟨a, _, haeq⟩
    have h0 := (hA_iff a.1).mp a.2
    have hpos : 0 < dOut Q a.1 :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpQ, (congrArg Prod.fst haeq).symm⟩⟩
    omega
  have hC_out : ∀ v : V, dOut C v = 1 := by
    intro v
    have hsplit : dOut C v = dOut Q v + dOut M v := by
      unfold dOut; rw [Finset.filter_union, Finset.card_union_of_disjoint]
      exact hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hsplit, dOut_bijection_matching h v]
    by_cases hv : v ∈ A
    · have hQ0 := (hA_iff v).mp hv; simp [hv, hQ0]
    · have hQ1 : dOut Q v = 1 := by have := (hDeg v).1; have := (hA_iff v).not.mp hv; omega
      simp [hv, hQ1]
  have hC_in : ∀ v : V, dIn C v = 1 := by
    intro v
    have hsplit : dIn C v = dIn Q v + dIn M v := by
      unfold dIn; rw [Finset.filter_union, Finset.card_union_of_disjoint]
      exact hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hsplit, dIn_bijection_matching h v]
    by_cases hv : v ∈ B
    · have hQ0 := (hB_iff v).mp hv; simp [hv, hQ0]
    · have hQ1 : dIn Q v = 1 := by have := (hDeg v).2; have := (hB_iff v).not.mp hv; omega
      simp [hv, hQ1]
  set nextC : V → V := succStep C
  have hnext_mem : ∀ v : V, (v, nextC v) ∈ C :=
    fun v => mem_of_dOut_ne_zero (by rw [hC_out v]; omega)
  have hnext_eq : ∀ u w : V, (u, w) ∈ C → nextC u = w :=
    fun u w huw => succStep_unique (fun x => le_of_eq (hC_out x)) huw
  have hnext_inj : Function.Injective nextC := by
    intro u1 u2 heq
    have h1 : (u1, nextC u1) ∈ C.filter (fun a => a.2 = nextC u1) :=
      Finset.mem_filter.mpr ⟨hnext_mem u1, rfl⟩
    have h2 : (u2, nextC u2) ∈ C.filter (fun a => a.2 = nextC u1) :=
      Finset.mem_filter.mpr ⟨hnext_mem u2, heq.symm⟩
    have hcard : (C.filter (fun a => a.2 = nextC u1)).card ≤ 1 := le_of_eq (hC_in (nextC u1))
    exact congrArg Prod.fst (Finset.card_le_one.mp hcard _ h1 _ h2)
  have htrans : ∀ W : Finset V, W.Nonempty → (∀ v ∈ W, nextC v ∈ W) → W = Finset.univ := by
    intro W hWne hWinv
    have hWiff : ∀ v : V, v ∈ W ↔ nextC v ∈ W := by
      intro v
      constructor
      · exact hWinv v
      · intro hnv
        have himg : W.image nextC = W := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact hWinv x hx
          · rw [Finset.card_image_of_injective _ hnext_inj]
        rw [← himg] at hnv
        rcases Finset.mem_image.mp hnv with ⟨x, hx, hxeq⟩
        rwa [hnext_inj hxeq] at hx
    have hQ_reach : ∀ k : ℕ, ∀ v : V, ((succStep Q)^[k] v ∈ W ↔ v ∈ W) := by
      intro k
      induction k with
      | zero => intro v; rfl
      | succ k ih =>
        intro v
        rw [Function.iterate_succ_apply]
        by_cases h0 : dOut Q v = 0
        · rw [succStep_eq_self_of_dOut_zero h0, ih v]
        · have hmem : (v, succStep Q v) ∈ C := Finset.mem_union_left M (mem_of_dOut_ne_zero h0)
          rw [ih (succStep Q v), ← hnext_eq v (succStep Q v) hmem, ← hWiff v]
    have hEndW : ∀ v : V, pathEnd Q v ∈ W ↔ v ∈ W := fun v => hQ_reach (Fintype.card V) v
    set WA : Finset {a // a ∈ A} := Finset.univ.filter (fun a => a.1 ∈ W)
    have hWA_ne : WA.Nonempty := by
      rcases hWne with ⟨v0, hv0⟩
      have hendA : pathEnd Q v0 ∈ A := (hA_iff _).mpr (dOut_pathEnd_eq_zero hAcyc v0)
      exact ⟨⟨pathEnd Q v0, hendA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hEndW v0).mpr hv0⟩⟩
    have hWA_inv : ∀ a ∈ WA, cycPerm hApos f a ∈ WA := by
      intro a ha
      have haW : a.1 ∈ W := (Finset.mem_filter.mp ha).2
      have hMmem : (a.1, (g (cycPerm hApos f a)).1) ∈ C :=
        Finset.mem_union_right Q (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
      have hnextW : (g (cycPerm hApos f a)).1 ∈ W := by
        rw [← hnext_eq _ _ hMmem]; exact hWinv a.1 haW
      rw [hg_eq] at hnextW
      have hpe : pathEnd Q (pathStart Q (cycPerm hApos f a).1) = (cycPerm hApos f a).1 := by
        rw [pathEnd_pathStart hAcyc (fun x => (hDeg x).1),
          pathEnd_eq_self_of_dOut_zero ((hA_iff _).mp (cycPerm hApos f a).2)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe ▸ (hEndW _).mpr hnextW⟩
    have hWA_univ : WA = Finset.univ := cycPerm_invariant_univ hApos f hWA_ne hWA_inv
    ext v
    simp only [Finset.mem_univ, iff_true]
    rw [← hEndW v]
    have hendA : pathEnd Q v ∈ A := (hA_iff _).mpr (dOut_pathEnd_eq_zero hAcyc v)
    have : (⟨pathEnd Q v, hendA⟩ : {a // a ∈ A}) ∈ WA := by rw [hWA_univ]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp this).2
  have hv0_ex : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v0 : V := Classical.arbitrary V
  set N := Fintype.card V
  have hNpos : 0 < N := by omega
  let orb : Fin N → V := fun i => nextC^[i.1] v0
  have horb_lt_contra : ∀ i j : Fin N, i.1 < j.1 → orb i = orb j → False := by
    intro i j hlt hij
    set W : Finset V := (Finset.Ico i.1 j.1).image (fun k => nextC^[k] v0)
    have hWne : W.Nonempty := ⟨nextC^[i.1] v0,
      Finset.mem_image.mpr ⟨i.1, Finset.mem_Ico.mpr ⟨le_refl _, hlt⟩, rfl⟩⟩
    have hWinv : ∀ v ∈ W, nextC v ∈ W := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
      rcases Finset.mem_Ico.mp hk with ⟨hki, hkj⟩
      rw [← Function.iterate_succ_apply' nextC]
      by_cases hk1 : k + 1 = j.1
      · have hsucc : k.succ = j.1 := hk1
        have hij' : nextC^[i.1] v0 = nextC^[j.1] v0 := hij
        rw [hsucc, ← hij']
        exact Finset.mem_image.mpr ⟨i.1, Finset.mem_Ico.mpr ⟨le_refl _, hlt⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
    have hWuniv := htrans W hWne hWinv
    have hcard : N ≤ j.1 - i.1 := by
      have h1 : W.card = N := by rw [hWuniv, Finset.card_univ]
      have h2 : W.card ≤ (Finset.Ico i.1 j.1).card := Finset.card_image_le
      rw [Nat.card_Ico] at h2
      omega
    have hjlt : j.1 < N := j.2
    omega
  have horb_inj : Function.Injective orb := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact horb_lt_contra i j hlt hij
    · exact horb_lt_contra j i hlt hij.symm
  let e : Fin N ≃ V := Equiv.ofBijective orb ((Fintype.bijective_iff_injective_and_card orb).mpr
    ⟨horb_inj, by simp [N]⟩)
  have hnext_N : nextC^[N] v0 = v0 := by
    rcases e.surjective (nextC^[N] v0) with ⟨k, hk⟩
    have hk' : nextC^[k.1] v0 = nextC^[N] v0 := hk
    by_cases hk0 : k.1 = 0
    · simpa [hk0] using hk'.symm
    · exfalso
      have hlt : k.1 < N := k.2
      have h0eq : nextC^[N - k.1] v0 = v0 := by
        have hcomp : nextC^[k.1] (nextC^[N - k.1] v0) = nextC^[k.1] v0 := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt), ← hk']
        exact (hnext_inj.iterate k.1) hcomp
      have hcontra := horb_inj (a₁ := ⟨N - k.1, by omega⟩) (a₂ := ⟨0, hNpos⟩)
        (by simpa [orb] using h0eq)
      have : N - k.1 = 0 := congrArg Fin.val hcontra
      omega
  have hnext_e : ∀ i : Fin N, e ⟨(i.1 + 1) % N, Nat.mod_lt _ hNpos⟩ = nextC (e i) := by
    intro i
    change nextC^[(i.1 + 1) % N] v0 = nextC (nextC^[i.1] v0)
    by_cases hlast : i.1 + 1 = N
    · rw [hlast, Nat.mod_self, Function.iterate_zero_apply, ← Function.iterate_succ_apply' nextC]
      have hsucc : i.1.succ = N := hlast
      rw [hsucc, hnext_N]
    · have hlt : i.1 + 1 < N := by have := i.2; omega
      rw [Nat.mod_eq_of_lt hlt, ← Function.iterate_succ_apply' nextC]
  refine ⟨hn3, Finset.Subset.refl _, e, ?_⟩
  ext ⟨u, w⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, dirCycleEdge]
  constructor
  · intro huw
    refine ⟨e.symm u, ?_⟩
    have heu : e (e.symm u) = u := e.apply_symm_apply u
    have hstep := hnext_e (e.symm u)
    rw [heu] at hstep
    rw [heu, hstep, hnext_eq u w huw]
  · rintro ⟨i, hi⟩
    have hu : u = e i := (congrArg Prod.fst hi).symm
    have hw : w = e ⟨(i.1 + 1) % N, Nat.mod_lt _ hNpos⟩ := (congrArg Prod.snd hi).symm
    subst hu hw
    rw [hnext_e i]
    exact hnext_mem (e i)

end CycleGlue

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham
