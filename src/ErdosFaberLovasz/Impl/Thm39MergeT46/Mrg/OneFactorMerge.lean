import Mathlib
import ErdosFaberLovasz.Specs.Thm39MergeT46Aux
import ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.SuperregHam

/-!
# Iterative merging of a connected 1-factor via superregular pairs

This module reduces `SuperregMergeStatement` to `SuperregHam.exists_hamilton_cycle_of_edge_and_deg`.
For each superregular pair `(A i, B i)` on which the current 1-factor `f : V ≃ V` restricts to a
perfect matching, we form the auxiliary digraph on `A i` shifted by the inverse of the first-return
map `f_A : A i ≃ A i`, extract a directed Hamilton cycle `τ` on `A i`, and replace `f` by
`f ∘ (f_A⁻¹ ∘ τ)` on `A i`. This merges all cycles of `f` meeting `A i` into a single cycle without
altering `f` outside `A i`, and makes every `f'`-invariant subset also `f`-invariant.
-/

namespace ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.OneFactorMerge

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39MergeT46Aux
open ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.SuperregHam

section PermBasics

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The arc set of a permutation `f : V ≃ V`. -/
def arcSet (f : V ≃ V) : Finset (V × V) :=
  Finset.univ.image (fun v : V => (v, f v))

lemma mem_arcSet (f : V ≃ V) (u v : V) : (u, v) ∈ arcSet f ↔ f u = v := by
  simp [arcSet]

/-- `U` is invariant under the permutation `f`. -/
def IsInvariant (f : V ≃ V) (U : Finset V) : Prop :=
  ∀ v : V, v ∈ U ↔ f v ∈ U

omit [Fintype V] [DecidableEq V] in
lemma isInvariant_iterate {f : V ≃ V} {U : Finset V} (hU : IsInvariant f U) :
    ∀ (k : ℕ) (v : V), v ∈ U ↔ (f^[k]) v ∈ U
  | 0, _ => Iff.rfl
  | k + 1, v => by
    rw [Function.iterate_succ_apply', ← hU ((f^[k]) v)]
    exact isInvariant_iterate hU k v

lemma isInvariant_iff_arcSet (f : V ≃ V) (U : Finset V) :
    IsInvariant f U ↔ (∀ u v : V, (u, v) ∈ arcSet f → (u ∈ U ↔ v ∈ U)) := by
  constructor
  · intro hU u v huv
    rw [mem_arcSet] at huv
    subst huv
    exact hU u
  · intro h v
    exact h v (f v) ((mem_arcSet f v (f v)).mpr rfl)

/-- Every 1-factor `F` is the arc set of a unique permutation `f : V ≃ V`. -/
lemma equiv_of_isOneFactor {F : Finset (V × V)} (hF : IsOneFactor F) :
    ∃ f : V ≃ V, arcSet f = F := by
  have hout : ∀ v : V, ∃! w : V, (v, w) ∈ F := by
    intro v
    have hcard : (F.filter (fun a => a.1 = v)).card = 1 := (hF.1 v).1
    obtain ⟨⟨u, w⟩, hmem⟩ := Finset.card_eq_one.mp hcard
    have huw : (u, w) ∈ F.filter (fun a => a.1 = v) := by rw [hmem]; exact Finset.mem_singleton_self _
    have hu : u = v := (Finset.mem_filter.mp huw).2
    subst hu
    refine ⟨w, (Finset.mem_filter.mp huw).1, ?_⟩
    intro w' hw'
    have hmem' : (u, w') ∈ F.filter (fun a => a.1 = u) := Finset.mem_filter.mpr ⟨hw', rfl⟩
    rw [hmem, Finset.mem_singleton] at hmem'
    exact (Prod.mk.inj hmem').2
  have hin : ∀ w : V, ∃! v : V, (v, w) ∈ F := by
    intro w
    have hcard : (F.filter (fun a => a.2 = w)).card = 1 := (hF.1 w).2
    obtain ⟨⟨u, w'⟩, hmem⟩ := Finset.card_eq_one.mp hcard
    have huw : (u, w') ∈ F.filter (fun a => a.2 = w) := by rw [hmem]; exact Finset.mem_singleton_self _
    have hw' : w' = w := (Finset.mem_filter.mp huw).2
    subst hw'
    refine ⟨u, (Finset.mem_filter.mp huw).1, ?_⟩
    intro u' hu'
    have hmem' : (u', w') ∈ F.filter (fun a => a.2 = w') := Finset.mem_filter.mpr ⟨hu', rfl⟩
    rw [hmem, Finset.mem_singleton] at hmem'
    exact (Prod.mk.inj hmem').1
  let g : V → V := fun v => Classical.choose (hout v)
  have hg_mem : ∀ v : V, (v, g v) ∈ F := fun v => (Classical.choose_spec (hout v)).1
  have hg_inj : Function.Injective g := by
    intro u v huv
    obtain ⟨z, _, hz⟩ := hin (g u)
    have hu := hz u (hg_mem u)
    have hv := hz v (by simpa [huv] using hg_mem v)
    exact hu.trans hv.symm
  have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_inj
  refine ⟨Equiv.ofBijective g hg_bij, ?_⟩
  ext ⟨u, v⟩
  rw [mem_arcSet]
  change g u = v ↔ (u, v) ∈ F
  constructor
  · intro h; subst h; exact hg_mem u
  · intro huv
    exact ((Classical.choose_spec (hout u)).2 v huv).symm

omit [DecidableEq V] in
/-- Every element has a positive return time under a permutation of a finite type. -/
lemma exists_pos_iterate_eq (f : V ≃ V) (v : V) : ∃ k : ℕ, 0 < k ∧ (f^[k]) v = v := by
  have hnotinj : ¬ Function.Injective (fun i : Fin (Fintype.card V + 1) => (f^[i.1]) v) := by
    intro hinj
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  rw [Function.Injective] at hnotinj
  push_neg at hnotinj
  obtain ⟨i, j, hij, hne⟩ := hnotinj
  have hval_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · refine ⟨j.1 - i.1, by omega, ?_⟩
    have hsplit : (f^[i.1]) ((f^[j.1 - i.1]) v) = (f^[i.1]) v := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
      exact hij.symm
    exact (f.injective.iterate i.1) hsplit
  · refine ⟨i.1 - j.1, by omega, ?_⟩
    have hsplit : (f^[j.1]) ((f^[i.1 - j.1]) v) = (f^[j.1]) v := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hgt)]
      exact hij
    exact (f.injective.iterate j.1) hsplit

/-- First return time of `a ∈ A` to `A` under `f`. -/
noncomputable def retTime (f : V ≃ V) (A : Finset V) (a : {x : V // x ∈ A}) : ℕ :=
  Nat.find (show ∃ k : ℕ, 0 < k ∧ (f^[k]) a.1 ∈ A by
    obtain ⟨k, hk, heq⟩ := exists_pos_iterate_eq f a.1
    exact ⟨k, hk, by simp [heq, a.2]⟩)

lemma retTime_pos (f : V ≃ V) (A : Finset V) (a : {x : V // x ∈ A}) :
    0 < retTime f A a :=
  (Nat.find_spec (show ∃ k : ℕ, 0 < k ∧ (f^[k]) a.1 ∈ A by
    obtain ⟨k, hk, heq⟩ := exists_pos_iterate_eq f a.1
    exact ⟨k, hk, by simp [heq, a.2]⟩)).1

lemma retTime_mem (f : V ≃ V) (A : Finset V) (a : {x : V // x ∈ A}) :
    (f^[retTime f A a]) a.1 ∈ A :=
  (Nat.find_spec (show ∃ k : ℕ, 0 < k ∧ (f^[k]) a.1 ∈ A by
    obtain ⟨k, hk, heq⟩ := exists_pos_iterate_eq f a.1
    exact ⟨k, hk, by simp [heq, a.2]⟩)).2

lemma retTime_min (f : V ≃ V) (A : Finset V) (a : {x : V // x ∈ A})
    {j : ℕ} (hj0 : 0 < j) (hjl : j < retTime f A a) :
    (f^[j]) a.1 ∉ A := by
  intro hmem
  exact Nat.find_min (show ∃ k : ℕ, 0 < k ∧ (f^[k]) a.1 ∈ A by
    obtain ⟨k, hk, heq⟩ := exists_pos_iterate_eq f a.1
    exact ⟨k, hk, by simp [heq, a.2]⟩) hjl ⟨hj0, hmem⟩

/-- The first-return bijection `f_A : A ≃ A`. -/
noncomputable def firstReturn (f : V ≃ V) (A : Finset V) :
    {x : V // x ∈ A} ≃ {x : V // x ∈ A} := by
  let g : {x : V // x ∈ A} → {x : V // x ∈ A} :=
    fun a => ⟨(f^[retTime f A a]) a.1, retTime_mem f A a⟩
  have hinj : Function.Injective g := by
    intro a b hab
    have heq : (f^[retTime f A a]) a.1 = (f^[retTime f A b]) b.1 := congrArg Subtype.val hab
    have ha0 : 0 < retTime f A a := retTime_pos f A a
    have hb0 : 0 < retTime f A b := retTime_pos f A b
    rcases lt_trichotomy (retTime f A a) (retTime f A b) with hlt | hteq | hgt
    · have hsub : (f^[retTime f A a]) a.1 = (f^[retTime f A a]) ((f^[retTime f A b - retTime f A a]) b.1) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
        exact heq
      have ha_eq : a.1 = (f^[retTime f A b - retTime f A a]) b.1 := (f.injective.iterate _) hsub
      exact absurd (ha_eq ▸ a.2) (retTime_min f A b (by omega) (by omega))
    · rw [hteq] at heq
      exact Subtype.ext ((f.injective.iterate _) heq)
    · have hsub : (f^[retTime f A b]) ((f^[retTime f A a - retTime f A b]) a.1) = (f^[retTime f A b]) b.1 := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hgt)]
        exact heq
      have hb_eq : (f^[retTime f A a - retTime f A b]) a.1 = b.1 := (f.injective.iterate _) hsub
      exact absurd (hb_eq.symm ▸ b.2) (retTime_min f A a (by omega) (by omega))
  exact Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj)

/-- Extend a permutation `σ` on `A` by the identity outside `A`. -/
def extendEquiv (A : Finset V) (σ : {x : V // x ∈ A} ≃ {x : V // x ∈ A}) : V ≃ V where
  toFun v := if hv : v ∈ A then (σ ⟨v, hv⟩).1 else v
  invFun v := if hv : v ∈ A then (σ.symm ⟨v, hv⟩).1 else v
  left_inv v := by
    by_cases hv : v ∈ A
    · simp only [dif_pos hv, dif_pos (σ ⟨v, hv⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    · simp only [dif_neg hv]
  right_inv v := by
    by_cases hv : v ∈ A
    · simp only [dif_pos hv, dif_pos (σ.symm ⟨v, hv⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp only [dif_neg hv]

/-- If `f' = f ∘ extendEquiv A σ`, then starting at `a ∈ A` and iterating `f'` for
`retTime f A (σ a)` steps lands at `firstReturn f A (σ a)`. -/
lemma iterate_compose_extendEquiv (f : V ≃ V) (A : Finset V)
    (σ : {x : V // x ∈ A} ≃ {x : V // x ∈ A}) (a : {x : V // x ∈ A}) :
    let f' := (extendEquiv A σ).trans f
    (f'^[retTime f A (σ a)]) a.1 = (firstReturn f A (σ a)).1 := by
  intro f'
  have hstep : ∀ j : ℕ, 1 ≤ j → j ≤ retTime f A (σ a) →
      (f'^[j]) a.1 = (f^[j]) (σ a).1 := by
    intro j hj1 hjl
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0
        simp [f', extendEquiv, a.2]
      · have hprev := ih (by omega) (by omega)
        have hnotA : (f^[j]) (σ a).1 ∉ A := retTime_min f A (σ a) (by omega) (by omega)
        rw [Function.iterate_succ_apply', hprev, Function.iterate_succ_apply']
        simp only [f', Equiv.trans_apply, extendEquiv, Equiv.coe_fn_mk, dif_neg hnotA]
  exact hstep (retTime f A (σ a)) (retTime_pos f A (σ a)) le_rfl

/-- A permutation `f` of `V` with `3 ≤ |V|` and no non-empty proper invariant subset yields a
directed Hamilton cycle `arcSet f ⊆ G`. -/
lemma isDirHamiltonCycle_of_no_proper_invariant {G : Finset (V × V)}
    (hn : 3 ≤ Fintype.card V) (f : V ≃ V) (hsub : arcSet f ⊆ G)
    (hconn : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → ¬ IsInvariant f U) :
    IsDirHamiltonCycle G (arcSet f) := by
  have hpos : 0 < Fintype.card V := by omega
  have hneV : Nonempty V := Fintype.card_pos_iff.mp hpos
  obtain ⟨v0⟩ := hneV
  let g : Fin (Fintype.card V) → V := fun i => (f^[i.1]) v0
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hval_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    -- Obtain k with 0 < k < |V| and f^[k] v0 = v0
    have hexk : ∃ k : ℕ, 0 < k ∧ k < Fintype.card V ∧ (f^[k]) v0 = v0 := by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · refine ⟨j.1 - i.1, by omega, by omega, ?_⟩
        have h1 : (f^[i.1]) ((f^[j.1 - i.1]) v0) = (f^[i.1]) v0 := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
          exact hij.symm
        exact (f.injective.iterate i.1) h1
      · refine ⟨i.1 - j.1, by omega, by omega, ?_⟩
        have h1 : (f^[j.1]) ((f^[i.1 - j.1]) v0) = (f^[j.1]) v0 := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hgt)]
          exact hij
        exact (f.injective.iterate j.1) h1
    obtain ⟨k, hk0, hkl, hfk⟩ := hexk
    let U : Finset V := (Finset.range k).image (fun t => (f^[t]) v0)
    have hUne : U.Nonempty := ⟨v0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk0, rfl⟩⟩
    have hUproper : U ≠ Finset.univ := by
      intro heq
      have hcard : U.card ≤ k := Finset.card_image_le.trans (by simp)
      rw [heq, Finset.card_univ] at hcard
      omega
    have hUinv : IsInvariant f U := by
      have hfwd : ∀ v ∈ U, f v ∈ U := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
        have ht' : t < k := Finset.mem_range.mp ht
        rw [← Function.iterate_succ_apply' f, Nat.succ_eq_add_one]
        by_cases hlast : t + 1 < k
        · exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr hlast, rfl⟩
        · have : t + 1 = k := by omega
          rw [this, hfk]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk0, rfl⟩
      have himg : U.image f = U := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
          exact hfwd v hv
        · rw [Finset.card_image_of_injective U f.injective]
      intro v
      constructor
      · exact hfwd v
      · intro hfv
        rw [← himg] at hfv
        rcases Finset.mem_image.mp hfv with ⟨u, hu, huf⟩
        have : u = v := f.injective huf
        rwa [← this]
    exact hconn U hUne hUproper hUinv
  have hbij : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp⟩
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective g hbij
  have hwrap : (f^[Fintype.card V]) v0 = v0 := by
    -- f^[|V|] v0 = e i for some i; if i > 0 then f^[|V| - 1] v0 = f^[i - 1] v0 contradicting hinj
    obtain ⟨i, hi⟩ := hbij.2 ((f^[Fintype.card V]) v0)
    by_cases hi0 : i.1 = 0
    · simpa [g, hi0] using hi.symm
    · have h1 : f ((f^[Fintype.card V - 1]) v0) = f ((f^[i.1 - 1]) v0) := by
        rw [← Function.iterate_succ_apply' f, ← Function.iterate_succ_apply' f,
          Nat.succ_eq_add_one, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
        exact hi.symm
      have h2 : g ⟨Fintype.card V - 1, by omega⟩ = g ⟨i.1 - 1, by omega⟩ := f.injective h1
      have h3 := congrArg Fin.val (hinj h2)
      simp at h3
      omega
  refine ⟨hn, hsub, e, ?_⟩
  ext ⟨u, v⟩
  rw [mem_arcSet]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, dirCycleEdge]
  constructor
  · intro huv
    refine ⟨e.symm u, ?_⟩
    have hstep : f (e (e.symm u)) = e ⟨((e.symm u).1 + 1) % Fintype.card V, Nat.mod_lt _ hpos⟩ := by
      set i := e.symm u
      change f ((f^[i.1]) v0) = (f^[((i.1 + 1) % Fintype.card V)]) v0
      rw [← Function.iterate_succ_apply' f, Nat.succ_eq_add_one]
      by_cases hlt : i.1 + 1 < Fintype.card V
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : i.1 + 1 = Fintype.card V := by omega
        rw [heq, Nat.mod_self]
        exact hwrap
    simp only [Equiv.apply_symm_apply] at hstep ⊢
    exact Prod.ext rfl (hstep.symm.trans huv)
  · rintro ⟨i, hi⟩
    have h1 : e i = u := (Prod.mk.inj hi).1
    have h2 : e ⟨(i.1 + 1) % Fintype.card V, Nat.mod_lt _ hpos⟩ = v := (Prod.mk.inj hi).2
    rw [← h1, ← h2]
    change f ((f^[i.1]) v0) = (f^[((i.1 + 1) % Fintype.card V)]) v0
    rw [← Function.iterate_succ_apply' f, Nat.succ_eq_add_one]
    by_cases hlt : i.1 + 1 < Fintype.card V
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : i.1 + 1 = Fintype.card V := by omega
      rw [heq, Nat.mod_self]
      exact hwrap

end PermBasics

section CycleEquiv

/-- Convert a Hamilton cycle list `C : List (Fin m)` (`C.length = m`) into a single-cycle
permutation `τ : Fin m ≃ Fin m` with arcs in `H`. -/
lemma perm_of_hamilton_list {m : ℕ} {H : Finset (Fin m × Fin m)}
    {C : List (Fin m)} (hC : IsDirCycle H C) (hClen : C.length = m) :
    ∃ τ : Fin m ≃ Fin m,
      (∀ x : Fin m, (x, τ x) ∈ H) ∧
      (∀ x y : Fin m, ∃ r : ℕ, (τ^[r]) x = y) := by
  have hm : 0 < m := by have := hC.2.1; omega
  let e : Fin m ≃ Fin m := by
    let g : Fin m → Fin m := fun i => C[i.1]'(by omega)
    have hinj : Function.Injective g := by
      intro i j hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hC.1).mp hij)
    exact Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj)
  let rot : Fin m ≃ Fin m :=
    { toFun := fun i => ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩
      invFun := fun i => ⟨(i.1 + m - 1) % m, Nat.mod_lt _ hm⟩
      left_inv := fun ⟨i, hi⟩ => by
        apply Fin.ext
        by_cases h : i + 1 < m
        · simp [Nat.mod_eq_of_lt h, show i + 1 + m - 1 = i + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have : i + 1 = m := by omega
          simp [this, Nat.mod_self]
          omega
      right_inv := fun ⟨i, hi⟩ => by
        apply Fin.ext
        by_cases h : i = 0
        · subst h; simp [show m - 1 + 1 = m by omega, Nat.mod_self]
        · have h1 : (i + m - 1) % m = i - 1 := by
            have : i + m - 1 = m + (i - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          simp [h1, show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi] }
  let τ : Fin m ≃ Fin m := (e.symm.trans rot).trans e
  have hτ_iter : ∀ (r : ℕ) (i : Fin m), (rot^[r]) i = ⟨(i.1 + r) % m, Nat.mod_lt _ hm⟩ := by
    intro r
    induction r with
    | zero => intro i; exact Fin.ext (by simp [Nat.mod_eq_of_lt i.2])
    | succ r ih =>
      intro i
      rw [Function.iterate_succ_apply', ih i]
      apply Fin.ext
      change ((i.1 + r) % m + 1) % m = (i.1 + (r + 1)) % m
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hτ_conj : ∀ (r : ℕ) (x : Fin m), (τ^[r]) x = e ((rot^[r]) (e.symm x)) := by
    intro r
    induction r with
    | zero => intro x; simp
    | succ r ih =>
      intro x
      rw [Function.iterate_succ_apply', ih x, Function.iterate_succ_apply']
      simp [τ]
  refine ⟨τ, ?_, ?_⟩
  · intro x
    set i := e.symm x
    have hx : x = e i := (Equiv.apply_symm_apply e x).symm
    have hτx : τ x = e (rot i) := by simp [τ, i]
    rw [hτx, hx]
    have harc := hC.2.2 ⟨i.1, by omega⟩
    simpa [e, rot, hClen] using harc
  · intro x y
    let i := e.symm x
    let j := e.symm y
    refine ⟨(j.1 + m - i.1) % m, ?_⟩
    rw [hτ_conj, hτ_iter]
    have hmod : (i.1 + (j.1 + m - i.1) % m) % m = j.1 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : i.1 + (j.1 + m - i.1) = m + j.1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
    have : (⟨(i.1 + (j.1 + m - i.1) % m) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := Fin.ext hmod
    rw [this]
    exact Equiv.apply_symm_apply e y

end CycleEquiv

section MergeOnePair

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Merging step for a single `(ε, d')`-superregular pair `(A, B)` on which `f` restricts to a
perfect matching. -/
lemma merge_one_pair {ε d d' : ℝ}
    (hε0 : 0 < ε) (_hε1 : ε < 1) (hd0 : 0 < d) (hd1 : d < 1)
    (hεd : 10 ^ 6 * ε ≤ d ^ 10)
    (hd'lo : d ≤ d') (_hd'hi : d' ≤ 1)
    {G G_sub : Finset (V × V)} (hGsub : G_sub ⊆ G)
    (f : V ≃ V) (hfG : arcSet f ⊆ G)
    (A B : Finset V) (_hAB_disj : Disjoint A B)
    (hm_eq : A.card = B.card)
    (hm_lb : Nat.ceil (4 / (d * ε)) + Nat.ceil (200 / d) + 20 ≤ A.card)
    (hSR : IsSuperregular ε d' G_sub A B)
    (hPM : IsPerfectMatchingBetween (arcSet f) A B) :
    ∃ f' : V ≃ V,
      arcSet f' ⊆ G ∧
      (∀ v : V, v ∉ A → f' v = f v) ∧
      (∀ U : Finset V, IsInvariant f' U → (A ⊆ U ∨ Disjoint A U) ∧ IsInvariant f U) := by
  set m := A.card with hm_def
  have hm_pos : 0 < m := by omega
  have hBcard : B.card = m := hm_eq.symm
  have hd_le_1 : d ≤ 1 := le_of_lt hd1
  have hε_le_d : 10 ^ 6 * ε ≤ d := by
    have hd10 : d ^ 10 ≤ d := by
      have : d ^ 10 = d * d ^ 9 := by ring
      rw [this]
      exact mul_le_of_le_one_right (le_of_lt hd0) (pow_le_one₀ (le_of_lt hd0) hd_le_1)
    exact hεd.trans hd10
  -- Bijection e : Fin m ≃ A
  have hcardA : Fintype.card {x : V // x ∈ A} = m := Fintype.card_coe A
  let e : Fin m ≃ {x : V // x ∈ A} := (Fintype.equivFinOfCardEq hcardA).symm
  -- First-return bijection fA : A ≃ A
  let fA : {x : V // x ∈ A} ≃ {x : V // x ∈ A} := firstReturn f A
  -- Map from A to B given by f
  have hfAB : ∀ a : {x : V // x ∈ A}, f a.1 ∈ B := by
    intro a
    obtain ⟨b, ⟨hbB, hab⟩, _⟩ := hPM.1 a.1 a.2
    rw [mem_arcSet] at hab
    rwa [hab]
  -- Bijection φ : Fin m ≃ B given by i ↦ f (fA.symm (e i))
  let φfun : Fin m → {y : V // y ∈ B} := fun i => ⟨f (fA.symm (e i)).1, hfAB (fA.symm (e i))⟩
  have hφ_inj : Function.Injective φfun := by
    intro i j hij
    have h1 : f (fA.symm (e i)).1 = f (fA.symm (e j)).1 := congrArg Subtype.val hij
    have h2 : (fA.symm (e i)).1 = (fA.symm (e j)).1 := f.injective h1
    exact e.injective (fA.symm.injective (Subtype.ext h2))
  have hφ_bij : Function.Bijective φfun := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hφ_inj, by rw [Fintype.card_fin, Fintype.card_coe, hBcard]⟩
  let φ : Fin m ≃ {y : V // y ∈ B} := Equiv.ofBijective φfun hφ_bij
  -- Auxiliary loopless digraph H on Fin m
  let H : Finset (Fin m × Fin m) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ ((e p.1).1, (φ p.2).1) ∈ G_sub)
  -- Threshold k = max 1 ⌈ε m⌉
  let k : ℕ := max 1 (Nat.ceil (ε * (m : ℝ)))
  have hk1 : 1 ≤ k := le_max_left _ _
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hεm_le_k : ε * (m : ℝ) ≤ (k : ℝ) := by
    calc ε * (m : ℝ) ≤ (Nat.ceil (ε * (m : ℝ)) : ℝ) := Nat.le_ceil _
      _ ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 (Nat.ceil (ε * (m : ℝ)))
  have hk_le : (k : ℝ) ≤ ε * (m : ℝ) + 1 := by
    by_cases h1 : 1 ≤ Nat.ceil (ε * (m : ℝ))
    · have : k = Nat.ceil (ε * (m : ℝ)) := max_eq_right h1
      rw [this]
      exact le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hε0) (Nat.cast_nonneg m)))
    · have : k = 1 := max_eq_left (by omega)
      rw [this]
      have : 0 ≤ ε * (m : ℝ) := mul_nonneg (le_of_lt hε0) (Nat.cast_nonneg m)
      push_cast
      linarith
  have hm_ge_4dε : 4 / (d * ε) ≤ (m : ℝ) := by
    have h1 : (Nat.ceil (4 / (d * ε)) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show Nat.ceil (4 / (d * ε)) ≤ m by omega)
    exact (Nat.le_ceil _).trans h1
  have hm_ge_200d : 200 / d ≤ (m : ℝ) := by
    have h1 : (Nat.ceil (200 / d) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show Nat.ceil (200 / d) ≤ m by omega)
    exact (Nat.le_ceil _).trans h1
  have hdm_ge_200 : 200 ≤ d * (m : ℝ) := by
    have := (div_le_iff₀ hd0).mp hm_ge_200d
    linarith
  have hdεm_ge_4 : 4 ≤ d * ε * (m : ℝ) := by
    have hdε0 : 0 < d * ε := mul_pos hd0 hε0
    have := (div_le_iff₀ hdε0).mp hm_ge_4dε
    linarith
  -- Property 1: edge between any X, Y of size ≥ k
  have hEdge : ∀ X Y : Finset (Fin m), k ≤ X.card → k ≤ Y.card → ∃ u ∈ X, ∃ v ∈ Y, (u, v) ∈ H := by
    intro X Y hX hY
    let X' : Finset V := X.image (fun i => (e i).1)
    let Y' : Finset V := Y.image (fun j => (φ j).1)
    have hX'_sub : X' ⊆ A := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (e i).2
    have hY'_sub : Y' ⊆ B := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩; exact (φ j).2
    have hX'_card : X'.card = X.card :=
      Finset.card_image_of_injective X (fun a b h => e.injective (Subtype.ext h))
    have hY'_card : Y'.card = Y.card :=
      Finset.card_image_of_injective Y (fun a b h => φ.injective (Subtype.ext h))
    have hX'_ge : ε * (A.card : ℝ) ≤ (X'.card : ℝ) := by
      rw [hX'_card, ← hm_def]
      exact hεm_le_k.trans (by exact_mod_cast hX)
    have hY'_ge : ε * (B.card : ℝ) ≤ (Y'.card : ℝ) := by
      rw [hY'_card, hBcard]
      exact hεm_le_k.trans (by exact_mod_cast hY)
    have hreg := hSR.1.1 X' Y' hX'_sub hY'_sub hX'_ge hY'_ge
    have hdens_AB := hSR.1.2
    have hdens_XY : d' - 2 * ε ≤ pairDensity G_sub X' Y' := by
      rw [abs_le] at hreg hdens_AB
      linarith
    have hX_pos : (0 : ℝ) < (X.card : ℝ) := by
      have : 1 ≤ X.card := le_trans hk1 hX
      exact Nat.cast_pos.mpr (by omega)
    have hY_pos : (0 : ℝ) < (Y.card : ℝ) := by
      have : 1 ≤ Y.card := le_trans hk1 hY
      exact Nat.cast_pos.mpr (by omega)
    have harcs_lb : (d' - 2 * ε) * ((X.card : ℝ) * (Y.card : ℝ)) ≤ (pairArcCard G_sub X' Y' : ℝ) := by
      unfold pairDensity at hdens_XY
      rw [hX'_card, hY'_card] at hdens_XY
      exact (le_div_iff₀ (mul_pos hX_pos hY_pos)).mp hdens_XY
    -- Count pairs (u, v) ∈ X ×ˢ Y with ((e u).1, (φ v).1) ∈ G_sub
    let P_all := (X ×ˢ Y).filter (fun p => ((e p.1).1, (φ p.2).1) ∈ G_sub)
    let P_diag := X.image (fun u => (u, u))
    have hcard_eq : P_all.card = pairArcCard G_sub X' Y' := by
      unfold pairArcCard
      have hbij_arcs : (P_all.image (fun p => ((e p.1).1, (φ p.2).1))) =
          G_sub.filter (fun a => a.1 ∈ X' ∧ a.2 ∈ Y') := by
        ext ⟨a, b⟩
        simp only [P_all, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq,
          X', Y']
        constructor
        · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hmem⟩, rfl, rfl⟩
          exact ⟨hmem, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
        · rintro ⟨hmem, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
          exact ⟨(u, v), ⟨⟨hu, hv⟩, hmem⟩, rfl, rfl⟩
      rw [← hbij_arcs, Finset.card_image_of_injective]
      intro ⟨u1, v1⟩ ⟨u2, v2⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (e.injective (Subtype.ext h.1)) (φ.injective (Subtype.ext h.2))
    have hY_ge_εm : ε * (m : ℝ) ≤ (Y.card : ℝ) := hεm_le_k.trans (by exact_mod_cast hY)
    have hstrict : (X.card : ℝ) < (P_all.card : ℝ) := by
      rw [hcard_eq]
      have h1 : d / 2 ≤ d' - 2 * ε := by linarith
      have h2 : 2 ≤ (d / 2) * (Y.card : ℝ) := by
        have : (d / 2) * (ε * (m : ℝ)) ≤ (d / 2) * (Y.card : ℝ) :=
          mul_le_mul_of_nonneg_left hY_ge_εm (by linarith)
        linarith
      have h3 : 2 * (X.card : ℝ) ≤ (d' - 2 * ε) * ((X.card : ℝ) * (Y.card : ℝ)) := by
        calc 2 * (X.card : ℝ)
            ≤ ((d / 2) * (Y.card : ℝ)) * (X.card : ℝ) :=
              mul_le_mul_of_nonneg_right h2 (le_of_lt hX_pos)
          _ = (d / 2) * ((X.card : ℝ) * (Y.card : ℝ)) := by ring
          _ ≤ (d' - 2 * ε) * ((X.card : ℝ) * (Y.card : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg (le_of_lt hX_pos) (le_of_lt hY_pos))
      linarith
    have hP_gt : P_diag.card < P_all.card := by
      have hdiag : P_diag.card ≤ X.card := Finset.card_image_le
      have hlt_nat : X.card < P_all.card := by exact_mod_cast hstrict
      omega
    have hne_sdiff : (P_all \ P_diag).Nonempty := by
      apply Finset.card_pos.mp
      have h1 := Finset.le_card_sdiff P_diag P_all
      omega
    obtain ⟨⟨u, v⟩, huv_sdiff⟩ := hne_sdiff
    obtain ⟨huv_all, huv_nondiag⟩ := Finset.mem_sdiff.mp huv_sdiff
    simp only [P_all, Finset.mem_filter, Finset.mem_product] at huv_all
    have huv_ne : u ≠ v := by
      intro heq
      subst heq
      exact huv_nondiag (Finset.mem_image.mpr ⟨u, huv_all.1.1, rfl⟩)
    exact ⟨u, huv_all.1.1, v, huv_all.1.2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv_ne, huv_all.2⟩⟩
  -- Property 2: minimum out-degree and in-degree ≥ 10 * k + 6
  have hdeg_bound : (10 * k + 6 : ℝ) ≤ (d' - ε) * (m : ℝ) - 1 := by
    have : (10 * k + 6 : ℝ) ≤ 10 * (ε * (m : ℝ) + 1) + 6 := by linarith
    have : 11 * ε * (m : ℝ) ≤ (d / 2) * (m : ℝ) := by
      have : 11 * ε ≤ d / 2 := by linarith
      exact mul_le_mul_of_nonneg_right this (le_of_lt hm_real_pos)
    have hdm : d * (m : ℝ) ≤ d' * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hd'lo (le_of_lt hm_real_pos)
    linarith
  have hOut : ∀ u : Fin m, 10 * k + 6 ≤ (Finset.univ.filter (fun v => (u, v) ∈ H)).card := by
    intro u
    have hdegG := hSR.2.1 (e u).1 (e u).2
    rw [abs_le, hBcard] at hdegG
    -- pairArcCard G_sub {(e u).1} B equals card of {v : Fin m | ((e u).1, (φ v).1) ∈ G_sub}
    let S_all := Finset.univ.filter (fun v : Fin m => ((e u).1, (φ v).1) ∈ G_sub)
    have hS_eq : S_all.card = pairArcCard G_sub {(e u).1} B := by
      unfold pairArcCard
      have himg : S_all.image (fun v => ((e u).1, (φ v).1)) =
          G_sub.filter (fun a => a.1 ∈ ({(e u).1} : Finset V) ∧ a.2 ∈ B) := by
        ext ⟨a, b⟩
        simp only [S_all, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨v, hv, rfl, rfl⟩
          exact ⟨hv, rfl, (φ v).2⟩
        · rintro ⟨hmem, rfl, hbB⟩
          refine ⟨φ.symm ⟨b, hbB⟩, ?_, rfl, ?_⟩
          · simpa using hmem
          · simp
      rw [← himg, Finset.card_image_of_injective]
      intro v1 v2 h
      exact φ.injective (Subtype.ext (Prod.mk.inj h).2)
    have hsub : S_all ⊆ insert u (Finset.univ.filter (fun v => (u, v) ∈ H)) := by
      intro v hv
      by_cases hvu : v = u
      · subst hvu; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        simp only [S_all, H, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨Ne.symm hvu, hv⟩
    have hle : S_all.card ≤ (Finset.univ.filter (fun v => (u, v) ∈ H)).card + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hreal : (10 * k + 6 : ℝ) ≤ ((Finset.univ.filter (fun v => (u, v) ∈ H)).card : ℝ) := by
      have h1 : (S_all.card : ℝ) ≤ ((Finset.univ.filter (fun v => (u, v) ∈ H)).card : ℝ) + 1 := by
        exact_mod_cast hle
      rw [hS_eq] at h1
      linarith
    exact_mod_cast hreal
  have hIn : ∀ v : Fin m, 10 * k + 6 ≤ (Finset.univ.filter (fun u => (u, v) ∈ H)).card := by
    intro v
    have hdegG := hSR.2.2 (φ v).1 (φ v).2
    rw [abs_le, ← hm_def] at hdegG
    let S_all := Finset.univ.filter (fun u : Fin m => ((e u).1, (φ v).1) ∈ G_sub)
    have hS_eq : S_all.card = pairArcCard G_sub A {(φ v).1} := by
      unfold pairArcCard
      have himg : S_all.image (fun u => ((e u).1, (φ v).1)) =
          G_sub.filter (fun a => a.1 ∈ A ∧ a.2 ∈ ({(φ v).1} : Finset V)) := by
        ext ⟨a, b⟩
        simp only [S_all, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨u, hu, rfl, rfl⟩
          exact ⟨hu, (e u).2, rfl⟩
        · rintro ⟨hmem, haA, rfl⟩
          refine ⟨e.symm ⟨a, haA⟩, ?_, ?_, rfl⟩
          · simpa using hmem
          · simp
      rw [← himg, Finset.card_image_of_injective]
      intro u1 u2 h
      exact e.injective (Subtype.ext (Prod.mk.inj h).1)
    have hsub : S_all ⊆ insert v (Finset.univ.filter (fun u => (u, v) ∈ H)) := by
      intro u hu
      by_cases huv : u = v
      · subst huv; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        simp only [S_all, H, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact ⟨huv, hu⟩
    have hle : S_all.card ≤ (Finset.univ.filter (fun u => (u, v) ∈ H)).card + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hreal : (10 * k + 6 : ℝ) ≤ ((Finset.univ.filter (fun u => (u, v) ∈ H)).card : ℝ) := by
      have h1 : (S_all.card : ℝ) ≤ ((Finset.univ.filter (fun u => (u, v) ∈ H)).card : ℝ) + 1 := by
        exact_mod_cast hle
      rw [hS_eq] at h1
      linarith
    exact_mod_cast hreal
  have hm_ge_4k : 4 * k + 2 ≤ m := by
    have hreal : (4 * k + 2 : ℝ) ≤ (m : ℝ) := by
      have : 4 * ε * (m : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ) := by
        have : 4 * ε ≤ 1 / 2 := by linarith
        exact mul_le_mul_of_nonneg_right this (le_of_lt hm_real_pos)
      have hm20 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 20 ≤ m by omega)
      linarith
    exact_mod_cast hreal
  -- Extract a directed Hamilton cycle of H
  obtain ⟨C, hC, hClen⟩ :=
    exists_hamilton_cycle_of_edge_and_deg H k hk1 hm_ge_4k hEdge hOut hIn
  obtain ⟨τ_fin, hτ_arc, hτ_trans⟩ := perm_of_hamilton_list hC hClen
  -- Conjugate τ_fin to A and define σ = fA⁻¹ ∘ τ, f' = f ∘ extendEquiv A σ
  let τ : {x : V // x ∈ A} ≃ {x : V // x ∈ A} := (e.symm.trans τ_fin).trans e
  let σ : {x : V // x ∈ A} ≃ {x : V // x ∈ A} := τ.trans fA.symm
  let f' : V ≃ V := (extendEquiv A σ).trans f
  refine ⟨f', ?_, ?_, ?_⟩
  · -- arcSet f' ⊆ G
    intro ⟨u, v⟩ huv
    rw [mem_arcSet] at huv
    subst huv
    by_cases huA : u ∈ A
    · have hfu : f' u = (φ (τ_fin (e.symm ⟨u, huA⟩))).1 := by
        simp [f', extendEquiv, huA, σ, τ, φ, φfun, fA]
      rw [hfu]
      have harc := hτ_arc (e.symm ⟨u, huA⟩)
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at harc
      exact hGsub harc.2
    · have hfu : f' u = f u := by simp [f', extendEquiv, huA]
      rw [hfu]
      exact hfG ((mem_arcSet f u (f u)).mpr rfl)
  · -- f' agrees with f outside A
    intro v hv
    simp [f', extendEquiv, hv]
  · -- Invariant subsets of f'
    intro U hU
    -- First show for all a ∈ A, a ∈ U ↔ (τ a).1 ∈ U
    have hU_τ : ∀ a : {x : V // x ∈ A}, a.1 ∈ U ↔ (τ a).1 ∈ U := by
      intro a
      have hret := iterate_compose_extendEquiv f A σ a
      have hfa : (firstReturn f A (σ a)).1 = (τ a).1 := by
        simp [σ, fA]
      rw [hfa] at hret
      rw [← hret]
      exact isInvariant_iterate hU (retTime f A (σ a)) a.1
    have hU_τ_iter : ∀ (r : ℕ) (a : {x : V // x ∈ A}), a.1 ∈ U ↔ ((τ^[r]) a).1 ∈ U := by
      intro r
      induction r with
      | zero => intro a; rfl
      | succ r ih =>
        intro a
        rw [Function.iterate_succ_apply', ← hU_τ ((τ^[r]) a)]
        exact ih a
    have hU_A_const : ∀ a b : {x : V // x ∈ A}, a.1 ∈ U ↔ b.1 ∈ U := by
      intro a b
      obtain ⟨r, hr⟩ := hτ_trans (e.symm a) (e.symm b)
      have hτr : (τ^[r]) a = b := by
        have hconj : ∀ (t : ℕ) (x : {x : V // x ∈ A}), (τ^[t]) x = e ((τ_fin^[t]) (e.symm x)) := by
          intro t
          induction t with
          | zero => intro x; simp
          | succ t ih =>
            intro x
            rw [Function.iterate_succ_apply', ih x, Function.iterate_succ_apply']
            simp [τ]
        rw [hconj r a, hr, Equiv.apply_symm_apply]
      rw [← hτr]
      exact hU_τ_iter r a
    have hA_split : A ⊆ U ∨ Disjoint A U := by
      by_cases hex : ∃ a ∈ A, a ∈ U
      · obtain ⟨a, haA, haU⟩ := hex
        left
        intro b hbA
        exact (hU_A_const ⟨a, haA⟩ ⟨b, hbA⟩).mp haU
      · right
        rw [Finset.disjoint_left]
        intro a haA haU
        exact hex ⟨a, haA, haU⟩
    refine ⟨hA_split, ?_⟩
    -- Prove IsInvariant f U
    intro v
    by_cases hvA : v ∈ A
    · let a : {x : V // x ∈ A} := ⟨v, hvA⟩
      have hσinv : f' (σ.symm a).1 = f v := by
        simp [f', extendEquiv, (σ.symm a).2, a]
      rw [← hσinv, ← hU (σ.symm a).1]
      exact hU_A_const a (σ.symm a)
    · have hfv : f' v = f v := by simp [f', extendEquiv, hvA]
      rw [← hfv]
      exact hU v

end MergeOnePair

section IterativeMerge

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Full proof of `SuperregMergeStatement`. -/
theorem superreg_merge_proof : SuperregMergeStatement := by
  intro ε d hε0 hε1 hd0 hd1 hεd
  let m0 : ℕ := max 3 (Nat.ceil (4 / (d * ε)) + Nat.ceil (200 / d) + 20)
  refine ⟨m0, le_max_left _ _, ?_⟩
  intro V _ _ hVcard G G_sub F _hGloopless hGsub hFG hFone L A B d_pair
    hA_disj _hB_disj hAB_disj hm_bounds hd_bounds hSR hPM hconn
  obtain ⟨f0, hf0⟩ := equiv_of_isOneFactor hFone
  have hf0G : arcSet f0 ⊆ G := hf0.symm ▸ hFG
  -- Induct on k ≤ L: merge pairs 0, 1, ..., k - 1
  have hind : ∀ k : ℕ, k ≤ L →
      ∃ fk : V ≃ V,
        arcSet fk ⊆ G ∧
        (∀ j : Fin L, k ≤ j.1 → ∀ v ∈ A j, fk v = f0 v) ∧
        (∀ U : Finset V, IsInvariant fk U →
          IsInvariant f0 U ∧ ∀ j : Fin L, j.1 < k → (A j ⊆ U ∨ Disjoint (A j) U)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨f0, hf0G, fun _ _ _ _ => rfl, fun U hU => ⟨hU, fun j hj => by omega⟩⟩
    | succ k ih =>
      intro hkL
      obtain ⟨fk, hfkG, hfk_agree, hfk_inv⟩ := ih (by omega)
      let ik : Fin L := ⟨k, hkL⟩
      -- Show IsPerfectMatchingBetween (arcSet fk) (A ik) (B ik)
      have hPMk : IsPerfectMatchingBetween (arcSet fk) (A ik) (B ik) := by
        have hagree_ik : ∀ v ∈ A ik, fk v = f0 v := hfk_agree ik le_rfl
        have hPM0 : IsPerfectMatchingBetween (arcSet f0) (A ik) (B ik) := hf0.symm ▸ hPM ik
        constructor
        · intro a ha
          obtain ⟨b, ⟨hbB, hab⟩, huniq⟩ := hPM0.1 a ha
          rw [mem_arcSet] at hab
          refine ⟨b, ⟨hbB, (mem_arcSet fk a b).mpr ((hagree_ik a ha).trans hab)⟩, ?_⟩
          intro b' ⟨hb'B, hab'⟩
          rw [mem_arcSet, hagree_ik a ha] at hab'
          exact huniq b' ⟨hb'B, (mem_arcSet f0 a b').mpr hab'⟩
        · intro b hb
          obtain ⟨a, ⟨haA, hab⟩, huniq⟩ := hPM0.2 b hb
          rw [mem_arcSet] at hab
          refine ⟨a, ⟨haA, (mem_arcSet fk a b).mpr ((hagree_ik a haA).trans hab)⟩, ?_⟩
          intro a' ⟨ha'A, hab'⟩
          rw [mem_arcSet, hagree_ik a' ha'A] at hab'
          exact huniq a' ⟨ha'A, (mem_arcSet f0 a' b).mpr hab'⟩
      have hm_lb : Nat.ceil (4 / (d * ε)) + Nat.ceil (200 / d) + 20 ≤ (A ik).card :=
        le_trans (le_max_right _ _) (hm_bounds ik).1
      obtain ⟨f', hf'G, hf'_out, hf'_inv⟩ :=
        merge_one_pair hε0 hε1 hd0 hd1 hεd (hd_bounds ik).1 (hd_bounds ik).2
          hGsub fk hfkG (A ik) (B ik) (hAB_disj ik) (hm_bounds ik).2 hm_lb (hSR ik) hPMk
      refine ⟨f', hf'G, ?_, ?_⟩
      · intro j hj v hv
        have hjne : j ≠ ik := fun h => by have := congrArg Fin.val h; simp [ik] at this; omega
        have hv_not : v ∉ A ik := Finset.disjoint_left.mp (hA_disj j ik hjne) hv
        exact (hf'_out v hv_not).trans (hfk_agree j (by omega) v hv)
      · intro U hU
        obtain ⟨hAk_split, hUfk⟩ := hf'_inv U hU
        obtain ⟨hUf0, hprev⟩ := hfk_inv U hUfk
        refine ⟨hUf0, fun j hj => ?_⟩
        by_cases hjk : j.1 < k
        · exact hprev j hjk
        · have heq : j = ik := by apply Fin.ext; change j.1 = k; omega
          rwa [heq]
  obtain ⟨fL, hfLG, _, hfL_inv⟩ := hind L le_rfl
  refine ⟨arcSet fL, isDirHamiltonCycle_of_no_proper_invariant hVcard fL hfLG ?_⟩
  intro U hUne hUproper hUfL
  obtain ⟨hUf0, hAsplit⟩ := hfL_inv U hUfL
  have hUF : ∀ u v : V, (u, v) ∈ F → (u ∈ U ↔ v ∈ U) := by
    rw [← hf0]
    exact (isInvariant_iff_arcSet f0 U).mp hUf0
  obtain ⟨i, hAiU, hAiDiff⟩ := hconn U hUne hUproper hUF
  rcases hAsplit i i.2 with hsub | hdisj
  · obtain ⟨x, hx⟩ := hAiDiff
    rw [Finset.mem_sdiff] at hx
    exact hx.2 (hsub hx.1)
  · obtain ⟨x, hx⟩ := hAiU
    rw [Finset.mem_inter] at hx
    exact Finset.disjoint_left.mp hdisj hx.1 hx.2

end IterativeMerge

end ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.OneFactorMerge
