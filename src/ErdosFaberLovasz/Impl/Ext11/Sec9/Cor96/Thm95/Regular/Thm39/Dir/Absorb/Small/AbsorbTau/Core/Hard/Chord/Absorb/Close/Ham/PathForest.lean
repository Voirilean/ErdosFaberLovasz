import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux

section PathForest

variable {V : Type} [Fintype V] [DecidableEq V]

-- One backward step along Q, staying fixed at sources (dIn Q v = 0).
noncomputable def predStep (Q : Finset (V × V)) (v : V) : V := by
  classical
  exact if h : ∃ u : V, (u, v) ∈ Q then Classical.choose h else v

-- One forward step along Q, staying fixed at sinks (dOut Q v = 0).
noncomputable def succStep (Q : Finset (V × V)) (v : V) : V := by
  classical
  exact if h : ∃ w : V, (v, w) ∈ Q then Classical.choose h else v

lemma mem_of_dIn_ne_zero {Q : Finset (V × V)} {v : V} (h : dIn Q v ≠ 0) :
    (predStep Q v, v) ∈ Q := by
  classical
  have hex : ∃ u : V, (u, v) ∈ Q := by
    unfold dIn at h
    rcases Finset.card_pos.mp (Nat.pos_of_ne_zero h) with ⟨⟨u, w⟩, hmem⟩
    rcases Finset.mem_filter.mp hmem with ⟨hQ, rfl⟩
    exact ⟨u, hQ⟩
  unfold predStep
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma predStep_eq_self_of_dIn_zero {Q : Finset (V × V)} {v : V} (h : dIn Q v = 0) :
    predStep Q v = v := by
  classical
  have hnex : ¬ ∃ u : V, (u, v) ∈ Q := by
    rintro ⟨u, hu⟩
    have hpos : 0 < dIn Q v := Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
    omega
  unfold predStep
  rw [dif_neg hnex]

lemma mem_of_dOut_ne_zero {Q : Finset (V × V)} {v : V} (h : dOut Q v ≠ 0) :
    (v, succStep Q v) ∈ Q := by
  classical
  have hex : ∃ w : V, (v, w) ∈ Q := by
    unfold dOut at h
    rcases Finset.card_pos.mp (Nat.pos_of_ne_zero h) with ⟨⟨u, w⟩, hmem⟩
    rcases Finset.mem_filter.mp hmem with ⟨hQ, rfl⟩
    exact ⟨w, hQ⟩
  unfold succStep
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma succStep_eq_self_of_dOut_zero {Q : Finset (V × V)} {v : V} (h : dOut Q v = 0) :
    succStep Q v = v := by
  classical
  have hnex : ¬ ∃ w : V, (v, w) ∈ Q := by
    rintro ⟨w, hw⟩
    have hpos : 0 < dOut Q v := Finset.card_pos.mpr ⟨(v, w), Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
    omega
  unfold succStep
  rw [dif_neg hnex]

lemma predStep_unique {Q : Finset (V × V)} (hIn : ∀ x, dIn Q x ≤ 1)
    {u v : V} (huv : (u, v) ∈ Q) : predStep Q v = u := by
  have hpos : dIn Q v ≠ 0 :=
    Nat.pos_iff_ne_zero.mp (Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨huv, rfl⟩⟩)
  have hmem := mem_of_dIn_ne_zero hpos
  have hcard : (Q.filter (fun a => a.2 = v)).card ≤ 1 := hIn v
  have h1 : (predStep Q v, v) ∈ Q.filter (fun a => a.2 = v) := Finset.mem_filter.mpr ⟨hmem, rfl⟩
  have h2 : (u, v) ∈ Q.filter (fun a => a.2 = v) := Finset.mem_filter.mpr ⟨huv, rfl⟩
  exact congrArg Prod.fst (Finset.card_le_one.mp hcard _ h1 _ h2)

lemma succStep_unique {Q : Finset (V × V)} (hOut : ∀ x, dOut Q x ≤ 1)
    {u v : V} (huv : (u, v) ∈ Q) : succStep Q u = v := by
  have hpos : dOut Q u ≠ 0 :=
    Nat.pos_iff_ne_zero.mp (Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨huv, rfl⟩⟩)
  have hmem := mem_of_dOut_ne_zero hpos
  have hcard : (Q.filter (fun a => a.1 = u)).card ≤ 1 := hOut u
  have h1 : (u, succStep Q u) ∈ Q.filter (fun a => a.1 = u) := Finset.mem_filter.mpr ⟨hmem, rfl⟩
  have h2 : (u, v) ∈ Q.filter (fun a => a.1 = u) := Finset.mem_filter.mpr ⟨huv, rfl⟩
  exact congrArg Prod.snd (Finset.card_le_one.mp hcard _ h1 _ h2)

-- The unique source (dIn Q = 0) of the path of Q containing v.
noncomputable def pathStart (Q : Finset (V × V)) (v : V) : V :=
  (predStep Q)^[Fintype.card V] v

-- The unique sink (dOut Q = 0) of the path of Q containing v.
noncomputable def pathEnd (Q : Finset (V × V)) (v : V) : V :=
  (succStep Q)^[Fintype.card V] v

lemma iterate_fixed_of_fixed {α : Type*} (f : α → α) {x : α} (hx : f x = x) :
    ∀ k : ℕ, f^[k] x = x
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, hx, iterate_fixed_of_fixed f hx k]

lemma dIn_pathStart_eq_zero {Q : Finset (V × V)} (hAcyc : NoClosedCycle Q) (v : V) :
    dIn Q (pathStart Q v) = 0 := by
  by_contra hne
  set N := Fintype.card V
  have hall : ∀ k ≤ N, dIn Q ((predStep Q)^[k] v) ≠ 0 := by
    intro k hk hk0
    have hfix : (predStep Q)^[N - k] ((predStep Q)^[k] v) = (predStep Q)^[k] v :=
      iterate_fixed_of_fixed (predStep Q) (predStep_eq_self_of_dIn_zero hk0) (N - k)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk] at hfix
    exact hne (by simpa [pathStart, N, hfix] using hk0)
  have hnotinj : ¬ Function.Injective (fun k : Fin (N + 1) => (predStep Q)^[k.1] v) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp [N] at hle
  rw [Function.Injective] at hnotinj
  push_neg at hnotinj
  obtain ⟨k1, k2, heq, hne_k⟩ := hnotinj
  wlog hlt : k1.1 < k2.1 generalizing k1 k2
  · exact this k2 k1 heq.symm hne_k.symm (by omega)
  set W : Finset V := (Finset.Ico k1.1 k2.1).image (fun k => (predStep Q)^[k] v)
  have hW_ne : W.Nonempty := ⟨(predStep Q)^[k1.1] v,
    Finset.mem_image.mpr ⟨k1.1, Finset.mem_Ico.mpr ⟨le_refl _, hlt⟩, rfl⟩⟩
  refine hAcyc W hW_ne ?_
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨k, hkIco, rfl⟩
  rcases Finset.mem_Ico.mp hkIco with ⟨hk1, hk2⟩
  by_cases hka : k = k1.1
  · subst hka
    refine ⟨(predStep Q)^[k2.1 - 1] v,
      Finset.mem_image.mpr ⟨k2.1 - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩, ?_⟩
    rw [heq]
    have hstep := mem_of_dIn_ne_zero (hall (k2.1 - 1) (by omega))
    have hsucc : (k2.1 - 1).succ = k2.1 := by omega
    rwa [← Function.iterate_succ_apply' (predStep Q), hsucc] at hstep
  · refine ⟨(predStep Q)^[k - 1] v,
      Finset.mem_image.mpr ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩, ?_⟩
    have hstep := mem_of_dIn_ne_zero (hall (k - 1) (by omega))
    have hsucc : (k - 1).succ = k := by omega
    rwa [← Function.iterate_succ_apply' (predStep Q), hsucc] at hstep

lemma dOut_pathEnd_eq_zero {Q : Finset (V × V)} (hAcyc : NoClosedCycle Q) (v : V) :
    dOut Q (pathEnd Q v) = 0 := by
  by_contra hne
  set N := Fintype.card V
  have hall : ∀ k ≤ N, dOut Q ((succStep Q)^[k] v) ≠ 0 := by
    intro k hk hk0
    have hfix : (succStep Q)^[N - k] ((succStep Q)^[k] v) = (succStep Q)^[k] v :=
      iterate_fixed_of_fixed (succStep Q) (succStep_eq_self_of_dOut_zero hk0) (N - k)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk] at hfix
    exact hne (by simpa [pathEnd, N, hfix] using hk0)
  have hnotinj : ¬ Function.Injective (fun k : Fin (N + 1) => (succStep Q)^[k.1] v) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp [N] at hle
  rw [Function.Injective] at hnotinj
  push_neg at hnotinj
  obtain ⟨k1, k2, heq, hne_k⟩ := hnotinj
  wlog hlt : k1.1 < k2.1 generalizing k1 k2
  · exact this k2 k1 heq.symm hne_k.symm (by omega)
  set W : Finset V := (Finset.Ico k1.1 k2.1).image (fun k => (succStep Q)^[k] v)
  have hW_ne : W.Nonempty := ⟨(succStep Q)^[k1.1] v,
    Finset.mem_image.mpr ⟨k1.1, Finset.mem_Ico.mpr ⟨le_refl _, hlt⟩, rfl⟩⟩
  refine hAcyc W hW_ne ?_
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨k, hkIco, rfl⟩
  rcases Finset.mem_Ico.mp hkIco with ⟨hk1, hk2⟩
  have hstep := mem_of_dOut_ne_zero (hall k (by omega))
  rw [← Function.iterate_succ_apply' (succStep Q)] at hstep
  by_cases hkb : k + 1 = k2.1
  · refine ⟨(succStep Q)^[k1.1] v,
      Finset.mem_image.mpr ⟨k1.1, Finset.mem_Ico.mpr ⟨le_refl _, hlt⟩, rfl⟩, ?_⟩
    have hsucc : k.succ = k2.1 := hkb
    rwa [hsucc, ← heq] at hstep
  · refine ⟨(succStep Q)^[k + 1] v,
      Finset.mem_image.mpr ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩, hstep⟩

lemma pathStart_of_mem {Q : Finset (V × V)} (hAcyc : NoClosedCycle Q)
    (hIn : ∀ x, dIn Q x ≤ 1) {u v : V} (huv : (u, v) ∈ Q) :
    pathStart Q u = pathStart Q v := by
  unfold pathStart
  have hp : predStep Q v = u := predStep_unique hIn huv
  have h0 : dIn Q ((predStep Q)^[Fintype.card V] v) = 0 := dIn_pathStart_eq_zero hAcyc v
  have h1 : predStep Q ((predStep Q)^[Fintype.card V] v) = (predStep Q)^[Fintype.card V] v :=
    predStep_eq_self_of_dIn_zero h0
  rw [← hp, ← Function.iterate_succ_apply (predStep Q), Function.iterate_succ_apply', h1]

lemma pathEnd_of_mem {Q : Finset (V × V)} (hAcyc : NoClosedCycle Q)
    (hOut : ∀ x, dOut Q x ≤ 1) {u v : V} (huv : (u, v) ∈ Q) :
    pathEnd Q u = pathEnd Q v := by
  unfold pathEnd
  have hs : succStep Q u = v := succStep_unique hOut huv
  have h0 : dOut Q ((succStep Q)^[Fintype.card V] u) = 0 := dOut_pathEnd_eq_zero hAcyc u
  have h1 : succStep Q ((succStep Q)^[Fintype.card V] u) = (succStep Q)^[Fintype.card V] u :=
    succStep_eq_self_of_dOut_zero h0
  rw [← hs, ← Function.iterate_succ_apply (succStep Q), Function.iterate_succ_apply', h1]

lemma pathEnd_pathStart {Q : Finset (V × V)} (hAcyc : NoClosedCycle Q)
    (hOut : ∀ x, dOut Q x ≤ 1) (v : V) :
    pathEnd Q (pathStart Q v) = pathEnd Q v := by
  suffices h : ∀ k : ℕ, pathEnd Q ((predStep Q)^[k] v) = pathEnd Q v from h (Fintype.card V)
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h0 : dIn Q ((predStep Q)^[k] v) = 0
    · rw [predStep_eq_self_of_dIn_zero h0, ih]
    · rw [pathEnd_of_mem hAcyc hOut (mem_of_dIn_ne_zero h0), ih]

lemma pathStart_pathEnd {Q : Finset (V × V)} (hAcyc : NoClosedCycle Q)
    (hIn : ∀ x, dIn Q x ≤ 1) (v : V) :
    pathStart Q (pathEnd Q v) = pathStart Q v := by
  suffices h : ∀ k : ℕ, pathStart Q ((succStep Q)^[k] v) = pathStart Q v from h (Fintype.card V)
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h0 : dOut Q ((succStep Q)^[k] v) = 0
    · rw [succStep_eq_self_of_dOut_zero h0, ih]
    · rw [← pathStart_of_mem hAcyc hIn (mem_of_dOut_ne_zero h0), ih]

lemma pathEnd_eq_self_of_dOut_zero {Q : Finset (V × V)} {v : V} (h : dOut Q v = 0) :
    pathEnd Q v = v :=
  iterate_fixed_of_fixed (succStep Q) (succStep_eq_self_of_dOut_zero h) (Fintype.card V)

lemma pathStart_eq_self_of_dIn_zero {Q : Finset (V × V)} {v : V} (h : dIn Q v = 0) :
    pathStart Q v = v :=
  iterate_fixed_of_fixed (predStep Q) (predStep_eq_self_of_dIn_zero h) (Fintype.card V)

lemma pathStart_inj_on_sinks {Q : Finset (V × V)} (hAcyc : NoClosedCycle Q)
    (hOut : ∀ x, dOut Q x ≤ 1) {u v : V} (hu : dOut Q u = 0) (hv : dOut Q v = 0)
    (heq : pathStart Q u = pathStart Q v) : u = v := by
  have h1 := pathEnd_pathStart hAcyc hOut u
  have h2 := pathEnd_pathStart hAcyc hOut v
  rw [pathEnd_eq_self_of_dOut_zero hu] at h1
  rw [pathEnd_eq_self_of_dOut_zero hv] at h2
  rw [← h1, heq, h2]

-- A cyclic permutation on Fin n (for 0 < n) induced by f : Fin n ≃ α.
def cycPerm {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n ≃ α) : α ≃ α where
  toFun x := f ⟨((f.symm x).1 + 1) % n, Nat.mod_lt _ hn⟩
  invFun x := f ⟨((f.symm x).1 + n - 1) % n, Nat.mod_lt _ hn⟩
  left_inv x := by
    simp only [Equiv.symm_apply_apply]
    have hx : (f.symm x).1 < n := (f.symm x).2
    have hmod : (((f.symm x).1 + 1) % n + n - 1) % n = (f.symm x).1 := by
      by_cases hlast : (f.symm x).1 + 1 = n
      · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hm : ((f.symm x).1 + 1) % n = (f.symm x).1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm]
        have hsum : (f.symm x).1 + 1 + n - 1 = (f.symm x).1 + n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    have hfin : (⟨(((f.symm x).1 + 1) % n + n - 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = f.symm x :=
      Fin.ext hmod
    rw [hfin, Equiv.apply_symm_apply]
  right_inv x := by
    simp only [Equiv.symm_apply_apply]
    have hx : (f.symm x).1 < n := (f.symm x).2
    have hmod : (((f.symm x).1 + n - 1) % n + 1) % n = (f.symm x).1 := by
      by_cases hzero : (f.symm x).1 = 0
      · rw [hzero, Nat.zero_add]
        have hm : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm]
        have hsum : n - 1 + 1 = n := by omega
        rw [hsum, Nat.mod_self]
      · have h1 : (f.symm x).1 + n - 1 = ((f.symm x).1 - 1) + n := by omega
        rw [h1, Nat.add_mod_right]
        have hm : ((f.symm x).1 - 1) % n = (f.symm x).1 - 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm]
        have h2 : (f.symm x).1 - 1 + 1 = (f.symm x).1 := by omega
        rw [h2, Nat.mod_eq_of_lt hx]
    have hfin : (⟨(((f.symm x).1 + n - 1) % n + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = f.symm x :=
      Fin.ext hmod
    rw [hfin, Equiv.apply_symm_apply]

lemma cycPerm_apply {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n ≃ α) (i : Fin n) :
    cycPerm hn f (f i) = f ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ := by
  simp only [cycPerm, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

lemma cycPerm_invariant_univ {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 0 < n) (f : Fin n ≃ α)
    {S : Finset α} (hSne : S.Nonempty) (hSinv : ∀ x ∈ S, cycPerm hn f x ∈ S) :
    S = Finset.univ := by
  rcases hSne with ⟨x0, hx0⟩
  set i0 := f.symm x0
  have hstep : ∀ k : ℕ, f ⟨(i0.1 + k) % n, Nat.mod_lt _ hn⟩ ∈ S := by
    intro k
    induction k with
    | zero =>
      have : (⟨(i0.1 + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = i0 := by
        ext; simp [Nat.mod_eq_of_lt i0.2]
      rw [this]
      simpa [i0] using hx0
    | succ k ih =>
      have h1 := hSinv _ ih
      rw [cycPerm_apply] at h1
      have hmod : ((i0.1 + k) % n + 1) % n = (i0.1 + (k + 1)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hfin : (⟨((i0.1 + k) % n + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          ⟨(i0.1 + (k + 1)) % n, Nat.mod_lt _ hn⟩ := Fin.ext hmod
      rwa [hfin] at h1
  ext x
  simp only [Finset.mem_univ, iff_true]
  set j := f.symm x
  set k := (j.1 + n - i0.1) % n
  have h2 := hstep k
  have hk : (i0.1 + k) % n = j.1 := by
    have hi : i0.1 < n := i0.2
    have hj : j.1 < n := j.2
    dsimp only [k]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : i0.1 + (j.1 + n - i0.1) = j.1 + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hfin : (⟨(i0.1 + k) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hk
  rw [hfin] at h2
  simpa [j] using h2

end PathForest

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham
