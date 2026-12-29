import Mathlib

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Tillson

set_option maxHeartbeats 800000 in
/-- Every Tuscan square of order `h ≥ 1` has every vertex `v : Fin h` as the start of some path
and as the end of some path. -/
lemma tuscan_exists_start_end {h : ℕ} (hh : 1 ≤ h)
    (p : Fin h → Equiv.Perm (Fin h))
    (hcov : ∀ x y : Fin h, x ≠ y →
      ∃ i : Fin h, ∃ k : ℕ, ∃ hk : k + 1 < h,
        p i ⟨k, by omega⟩ = x ∧ p i ⟨k + 1, hk⟩ = y) :
    (∀ v : Fin h, ∃ i : Fin h, p i ⟨0, by omega⟩ = v) ∧
    (∀ v : Fin h, ∃ i : Fin h, p i ⟨h - 1, by omega⟩ = v) := by
  let S : Finset (Fin h × Fin h) := Finset.univ.filter (fun q => q.1 ≠ q.2)
  let f : Fin h × Fin (h - 1) → Fin h × Fin h := fun ik =>
    (p ik.1 ⟨ik.2.1, by omega⟩, p ik.1 ⟨ik.2.1 + 1, by have := ik.2.2; omega⟩)
  have hf_mem : ∀ ik : Fin h × Fin (h - 1), f ik ∈ S := by
    intro ik
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, f]
    intro heq
    have hinj := (p ik.1).injective heq
    have := congrArg Fin.val hinj
    dsimp only at this
    omega
  have hf_surj : ∀ q ∈ S, ∃ ik : Fin h × Fin (h - 1), f ik = q := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hcov q.1 q.2 hq with ⟨i, k, hk, hx, hy⟩
    refine ⟨(i, ⟨k, by omega⟩), ?_⟩
    exact Prod.ext hx hy
  have hcard_S : S.card = h * (h - 1) := by
    have hdiag : (Finset.univ.filter (fun q : Fin h × Fin h => q.1 = q.2)).card = h := by
      have hbi : Finset.univ.filter (fun q : Fin h × Fin h => q.1 = q.2) =
          Finset.univ.image (fun x : Fin h => (x, x)) := by
        ext ⟨a, b⟩
        simp [eq_comm]
      rw [hbi, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1)]
      simp
    have htot : S.card + (Finset.univ.filter (fun q : Fin h × Fin h => q.1 = q.2)).card =
        (Finset.univ : Finset (Fin h × Fin h)).card := by
      have hcomp : Finset.univ.filter (fun q : Fin h × Fin h => ¬ q.1 ≠ q.2) =
          Finset.univ.filter (fun q : Fin h × Fin h => q.1 = q.2) := by
        ext q; simp
      rw [← hcomp]
      exact Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ)
        (p := fun q : Fin h × Fin h => q.1 ≠ q.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
    rw [hdiag] at htot
    have hmul : h * (h - 1) + h = h * h := by
      cases h with
      | zero => omega
      | succ h' =>
        rw [Nat.add_sub_cancel]
        ring
    omega
  have hcard_dom : (Finset.univ : Finset (Fin h × Fin (h - 1))).card = h * (h - 1) := by
    simp
  have hf_inj : Function.Injective f := by
    have himg : Finset.univ.image f = S := by
      ext q
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ik, rfl⟩; exact hf_mem ik
      · intro hq; exact hf_surj q hq
    have hcard_eq : (Finset.univ.image f).card = (Finset.univ : Finset (Fin h × Fin (h - 1))).card := by
      rw [himg, hcard_S, hcard_dom]
    have hinjOn := Finset.card_image_iff.mp hcard_eq
    intro a b hab
    exact hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hab
  constructor
  · intro v
    by_contra hnone
    push_neg at hnone
    have hpos : ∀ i : Fin h, 0 < ((p i).symm v).1 := by
      intro i
      by_contra h0
      have h0' : ((p i).symm v).1 = 0 := by omega
      have hmk : (p i).symm v = ⟨0, by omega⟩ := Fin.ext h0'
      have := (p i).apply_symm_apply v
      rw [hmk] at this
      exact hnone i this
    let g : Fin h → Fin h := fun i => p i ⟨((p i).symm v).1 - 1, by have := ((p i).symm v).2; omega⟩
    have hg_ne : ∀ i : Fin h, g i ≠ v := by
      intro i heq
      have hmk := (p i).injective (heq.trans ((p i).apply_symm_apply v).symm)
      have hval := congrArg Fin.val hmk
      have := hpos i
      dsimp only at hval; omega
    have hg_inj : Function.Injective g := by
      intro i1 i2 heq
      have hf1 : f (i1, ⟨((p i1).symm v).1 - 1, by have := ((p i1).symm v).2; have := hpos i1; omega⟩) = (g i1, v) := by
        dsimp only [f]
        refine Prod.ext rfl ?_
        have hmk : (⟨((p i1).symm v).1 - 1 + 1, by have := ((p i1).symm v).2; have := hpos i1; omega⟩ : Fin h) = (p i1).symm v :=
          Fin.ext (by have := hpos i1; dsimp only; omega)
        rw [hmk, (p i1).apply_symm_apply]
      have hf2 : f (i2, ⟨((p i2).symm v).1 - 1, by have := ((p i2).symm v).2; have := hpos i2; omega⟩) = (g i2, v) := by
        dsimp only [f]
        refine Prod.ext rfl ?_
        have hmk : (⟨((p i2).symm v).1 - 1 + 1, by have := ((p i2).symm v).2; have := hpos i2; omega⟩ : Fin h) = (p i2).symm v :=
          Fin.ext (by have := hpos i2; dsimp only; omega)
        rw [hmk, (p i2).apply_symm_apply]
      have hfeq := hf_inj (hf1.trans ((congrArg (·, v) heq).trans hf2.symm))
      exact (Prod.mk.inj hfeq).1
    have hsub : Finset.univ.image g ⊆ Finset.univ.erase v := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨hg_ne i, Finset.mem_univ _⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin] at hcard
    omega
  · intro v
    by_contra hnone
    push_neg at hnone
    have hlt_last : ∀ i : Fin h, ((p i).symm v).1 + 1 < h := by
      intro i
      have h2 := ((p i).symm v).2
      by_contra hlast
      have hl' : ((p i).symm v).1 = h - 1 := by omega
      have hmk : (p i).symm v = ⟨h - 1, by omega⟩ := Fin.ext hl'
      have := (p i).apply_symm_apply v
      rw [hmk] at this
      exact hnone i this
    let g : Fin h → Fin h := fun i => p i ⟨((p i).symm v).1 + 1, hlt_last i⟩
    have hg_ne : ∀ i : Fin h, g i ≠ v := by
      intro i heq
      have hmk := (p i).injective (heq.trans ((p i).apply_symm_apply v).symm)
      have hval := congrArg Fin.val hmk
      dsimp only at hval; omega
    have hg_inj : Function.Injective g := by
      intro i1 i2 heq
      have hf1 : f (i1, ⟨((p i1).symm v).1, by have := hlt_last i1; omega⟩) = (v, g i1) := by
        dsimp only [f]
        refine Prod.ext ?_ rfl
        have hmk : (⟨((p i1).symm v).1, by have := ((p i1).symm v).2; omega⟩ : Fin h) = (p i1).symm v :=
          Fin.ext rfl
        rw [hmk, (p i1).apply_symm_apply]
      have hf2 : f (i2, ⟨((p i2).symm v).1, by have := hlt_last i2; omega⟩) = (v, g i2) := by
        dsimp only [f]
        refine Prod.ext ?_ rfl
        have hmk : (⟨((p i2).symm v).1, by have := ((p i2).symm v).2; omega⟩ : Fin h) = (p i2).symm v :=
          Fin.ext rfl
        rw [hmk, (p i2).apply_symm_apply]
      have hfeq := hf_inj (hf1.trans ((congrArg (v, ·) heq).trans hf2.symm))
      exact (Prod.mk.inj hfeq).1
    have hsub : Finset.univ.image g ⊆ Finset.univ.erase v := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨hg_ne i, Finset.mem_univ _⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin] at hcard
    omega

/-- Forward map for cutting a Hamiltonian cycle `c` on `Fin (n + 1)` at vertex `n`. -/
private def cutCycleToFun {n : ℕ} (c : Equiv.Perm (Fin (n + 1))) (k : Fin n) : Fin n :=
  let l := (c.symm ⟨n, Nat.lt_succ_self n⟩).1
  let idx : Fin (n + 1) := ⟨(l + 1 + k.1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  ⟨(c idx).1, by
    have hne : c idx ≠ ⟨n, Nat.lt_succ_self n⟩ := by
      intro heq
      have hinj := c.injective (heq.trans (c.apply_symm_apply ⟨n, Nat.lt_succ_self n⟩).symm)
      have hval : (l + 1 + k.1) % (n + 1) = l := congrArg Fin.val hinj
      have hl : l < n + 1 := (c.symm ⟨n, Nat.lt_succ_self n⟩).2
      have hk : k.1 < n := k.2
      by_cases hlt : l + 1 + k.1 < n + 1
      · have hm := Nat.mod_eq_of_lt hlt; omega
      · have hm : (l + 1 + k.1) % (n + 1) = l + 1 + k.1 - (n + 1) := by
          have hsum : l + 1 + k.1 = (l + 1 + k.1 - (n + 1)) + (n + 1) := by omega
          conv_lhs => rw [hsum]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    have hlt := (c idx).2
    have hne_val : (c idx).1 ≠ n := fun h => hne (Fin.ext h)
    omega⟩

/-- Inverse map for cutting a Hamiltonian cycle `c` on `Fin (n + 1)` at vertex `n`. -/
private def cutCycleInvFun {n : ℕ} (c : Equiv.Perm (Fin (n + 1))) (v : Fin n) : Fin n :=
  let l := (c.symm ⟨n, Nat.lt_succ_self n⟩).1
  let j := (c.symm v.castSucc).1
  ⟨(j + n - l) % (n + 1), by
    have hjne : j ≠ l := by
      intro h
      have : c.symm v.castSucc = c.symm ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h
      have := congrArg Fin.val (c.symm.injective this)
      simp only [Fin.coe_castSucc] at this
      have := v.2
      omega
    have hl : l < n + 1 := (c.symm ⟨n, Nat.lt_succ_self n⟩).2
    have hj : j < n + 1 := (c.symm v.castSucc).2
    by_cases hgt : l < j
    · have hm : (j + n - l) % (n + 1) = j - l - 1 := by
        rw [show j + n - l = (j - l - 1) + (n + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hm : (j + n - l) % (n + 1) = j + n - l := Nat.mod_eq_of_lt (by omega)
      omega⟩

/-- Cut a Hamiltonian cycle `c : Equiv.Perm (Fin (n + 1))` at vertex `n` to obtain a Hamiltonian
path on `Fin n`. -/
def cutCyclePerm {n : ℕ} (c : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) where
  toFun := cutCycleToFun c
  invFun := cutCycleInvFun c
  left_inv k := by
    ext
    dsimp only [cutCycleInvFun, cutCycleToFun]
    set l := (c.symm ⟨n, Nat.lt_succ_self n⟩).1
    have hl : l < n + 1 := (c.symm ⟨n, Nat.lt_succ_self n⟩).2
    have hk : k.1 < n := k.2
    let idx : Fin (n + 1) := ⟨(l + 1 + k.1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
    have hmk : (cutCycleToFun c k).castSucc = c idx := Fin.ext rfl
    have hsym : (c.symm (cutCycleToFun c k).castSucc).1 = (l + 1 + k.1) % (n + 1) := by
      rw [hmk, c.symm_apply_apply]
    change ((c.symm (cutCycleToFun c k).castSucc).1 + n - l) % (n + 1) = k.1
    rw [hsym]
    by_cases hlt : l + 1 + k.1 < n + 1
    · rw [Nat.mod_eq_of_lt hlt]
      rw [show l + 1 + k.1 + n - l = k.1 + (n + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hm : (l + 1 + k.1) % (n + 1) = l + 1 + k.1 - (n + 1) := by
        have hsum : l + 1 + k.1 = (l + 1 + k.1 - (n + 1)) + (n + 1) := by omega
        conv_lhs => rw [hsum]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm, show l + 1 + k.1 - (n + 1) + n - l = k.1 by omega, Nat.mod_eq_of_lt (by omega)]
  right_inv v := by
    ext
    dsimp only [cutCycleToFun, cutCycleInvFun]
    set l := (c.symm ⟨n, Nat.lt_succ_self n⟩).1
    set j := (c.symm v.castSucc).1
    have hl : l < n + 1 := (c.symm ⟨n, Nat.lt_succ_self n⟩).2
    have hj : j < n + 1 := (c.symm v.castSucc).2
    have hjne : j ≠ l := by
      intro h
      have : c.symm v.castSucc = c.symm ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h
      have := congrArg Fin.val (c.symm.injective this)
      simp only [Fin.coe_castSucc] at this
      have := v.2
      omega
    have hidx : (l + 1 + (j + n - l) % (n + 1)) % (n + 1) = j := by
      by_cases hgt : l < j
      · have hm : (j + n - l) % (n + 1) = j - l - 1 := by
          rw [show j + n - l = (j - l - 1) + (n + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm, show l + 1 + (j - l - 1) = j by omega, Nat.mod_eq_of_lt hj]
      · have hm : (j + n - l) % (n + 1) = j + n - l := Nat.mod_eq_of_lt (by omega)
        rw [hm, show l + 1 + (j + n - l) = j + (n + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hmk : (⟨(l + 1 + (j + n - l) % (n + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
        c.symm v.castSucc := Fin.ext hidx
    rw [hmk, c.apply_symm_apply]
    rfl

set_option maxHeartbeats 600000 in
/-- Any directed edge `(x, y)` with `x, y < n` that occurs consecutively in cycle `c`
occurs consecutively in `cutCyclePerm c`. -/
lemma cutCyclePerm_preserves_edge {n : ℕ} (c : Equiv.Perm (Fin (n + 1)))
    (x y : Fin n) (j : Fin (n + 1))
    (hx : c j = ⟨x.1, by omega⟩)
    (hy : c ⟨(j.1 + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ = ⟨y.1, by omega⟩) :
    ∃ k : ℕ, ∃ hk : k + 1 < n,
      cutCyclePerm c ⟨k, by omega⟩ = x ∧ cutCyclePerm c ⟨k + 1, hk⟩ = y := by
  set l := (c.symm ⟨n, by omega⟩).1
  have hl : l < n + 1 := (c.symm ⟨n, by omega⟩).2
  have hj : j.1 < n + 1 := j.2
  have hjne : j.1 ≠ l := by
    intro h
    have : j = c.symm ⟨n, by omega⟩ := Fin.ext h
    rw [this, c.apply_symm_apply] at hx
    have := congrArg Fin.val hx; dsimp only at this; have := x.2; omega
  have hj1ne : (j.1 + 1) % (n + 1) ≠ l := by
    intro h
    have : (⟨(j.1 + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ : Fin (n + 1)) = c.symm ⟨n, by omega⟩ :=
      Fin.ext h
    rw [this, c.apply_symm_apply] at hy
    have := congrArg Fin.val hy; dsimp only at this; have := y.2; omega
  set k : ℕ := (j.1 + n - l) % (n + 1)
  have hk_lt : k + 1 < n := by
    by_cases hgt : l < j.1
    · have hm : k = j.1 - l - 1 := by
        dsimp only [k]
        rw [show j.1 + n - l = (j.1 - l - 1) + (n + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      by_contra hbad
      have : j.1 = n ∧ l = 0 := by omega
      have : (j.1 + 1) % (n + 1) = 0 := by
        rw [show j.1 + 1 = n + 1 by omega, Nat.mod_self]
      omega
    · have hm : k = j.1 + n - l := Nat.mod_eq_of_lt (by omega)
      by_contra hbad
      have : j.1 + 1 = l := by omega
      have : (j.1 + 1) % (n + 1) = l := by rw [this, Nat.mod_eq_of_lt hl]
      exact hj1ne this
  refine ⟨k, hk_lt, ?_, ?_⟩
  · ext
    dsimp only [cutCyclePerm, Equiv.coe_fn_mk, cutCycleToFun]
    have hidx : (l + 1 + k) % (n + 1) = j.1 := by
      by_cases hgt : l < j.1
      · have hm : k = j.1 - l - 1 := by
          dsimp only [k]
          rw [show j.1 + n - l = (j.1 - l - 1) + (n + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm, show l + 1 + (j.1 - l - 1) = j.1 by omega, Nat.mod_eq_of_lt hj]
      · have hm : k = j.1 + n - l := Nat.mod_eq_of_lt (by omega)
        rw [hm, show l + 1 + (j.1 + n - l) = j.1 + (n + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hmk : (⟨(l + 1 + k) % (n + 1), Nat.mod_lt _ (by omega)⟩ : Fin (n + 1)) = j := Fin.ext hidx
    rw [hmk, hx]
  · ext
    dsimp only [cutCyclePerm, Equiv.coe_fn_mk, cutCycleToFun]
    have hidx : (l + 1 + (k + 1)) % (n + 1) = (j.1 + 1) % (n + 1) := by
      by_cases hgt : l < j.1
      · have hm : k = j.1 - l - 1 := by
          dsimp only [k]
          rw [show j.1 + n - l = (j.1 - l - 1) + (n + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm, show l + 1 + (j.1 - l - 1 + 1) = j.1 + 1 by omega]
      · have hm : k = j.1 + n - l := Nat.mod_eq_of_lt (by omega)
        rw [hm, show l + 1 + (j.1 + n - l + 1) = (j.1 + 1) + (n + 1) by omega, Nat.add_mod_right]
    have hmk : (⟨(l + 1 + (k + 1)) % (n + 1), Nat.mod_lt _ (by omega)⟩ : Fin (n + 1)) =
        ⟨(j.1 + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ := Fin.ext hidx
    rw [hmk, hy]

/-- First `h` cycles in Tillson's doubling construction: traverse `p i` forward on `A = [0..h-1]`
and backward on `B = [h..2h-1]`. -/
def liftCycleFirst {h : ℕ} (p : Fin h → Equiv.Perm (Fin h)) (i : Fin h) : Equiv.Perm (Fin (2 * h)) where
  toFun j :=
    if hj : j.1 < h then ⟨(p i ⟨j.1, hj⟩).1, by have := (p i ⟨j.1, hj⟩).2; omega⟩
    else ⟨(p i ⟨2 * h - 1 - j.1, by omega⟩).1 + h, by have := (p i ⟨2 * h - 1 - j.1, by omega⟩).2; omega⟩
  invFun v :=
    if hv : v.1 < h then ⟨((p i).symm ⟨v.1, hv⟩).1, by have := ((p i).symm ⟨v.1, hv⟩).2; omega⟩
    else ⟨2 * h - 1 - ((p i).symm ⟨v.1 - h, by omega⟩).1, by have := ((p i).symm ⟨v.1 - h, by omega⟩).2; omega⟩
  left_inv j := by
    rcases j with ⟨j, hj⟩
    ext
    by_cases hlt : j < h
    · have h1 : (p i ⟨j, hlt⟩).1 < h := (p i ⟨j, hlt⟩).2
      simp only [hlt, h1, ↓reduceDIte]
      have hmk : (⟨(p i ⟨j, hlt⟩).1, h1⟩ : Fin h) = p i ⟨j, hlt⟩ := Fin.ext rfl
      rw [hmk, (p i).symm_apply_apply]
    · have h1 : ¬ ((p i ⟨2 * h - 1 - j, by omega⟩).1 + h < h) := by omega
      simp only [hlt, h1, ↓reduceDIte]
      have hmk : (⟨(p i ⟨2 * h - 1 - j, by omega⟩).1 + h - h, by omega⟩ : Fin h) =
          p i ⟨2 * h - 1 - j, by omega⟩ := by ext; dsimp only; omega
      rw [hmk, (p i).symm_apply_apply]
      dsimp only
      omega
  right_inv v := by
    rcases v with ⟨v, hv⟩
    ext
    by_cases hlt : v < h
    · have h1 : ((p i).symm ⟨v, hlt⟩).1 < h := ((p i).symm ⟨v, hlt⟩).2
      simp only [hlt, h1, ↓reduceDIte]
      have hmk : (⟨((p i).symm ⟨v, hlt⟩).1, h1⟩ : Fin h) = (p i).symm ⟨v, hlt⟩ := Fin.ext rfl
      rw [hmk, (p i).apply_symm_apply]
    · have h1 : ¬ (2 * h - 1 - ((p i).symm ⟨v - h, by omega⟩).1 < h) := by
        have := ((p i).symm ⟨v - h, by omega⟩).2; omega
      simp only [hlt, h1, ↓reduceDIte]
      have hmk : (⟨2 * h - 1 - (2 * h - 1 - ((p i).symm ⟨v - h, by omega⟩).1), by omega⟩ : Fin h) =
          (p i).symm ⟨v - h, by omega⟩ := by
        ext; dsimp only; have := ((p i).symm ⟨v - h, by omega⟩).2; omega
      rw [hmk, (p i).apply_symm_apply]
      dsimp only
      omega

/-- Base bipartite cycle on `Fin (2 * (2 * q + 1))` for `q ≥ 1` (`h = 2 * q + 1`). -/
def bipBaseFun (q : ℕ) (j : Fin (2 * (2 * q + 1))) : Fin (2 * (2 * q + 1)) :=
  if h1 : j.1 < 2 * q then
    if h2 : j.1 % 2 = 0 then ⟨j.1 / 2, by omega⟩
    else ⟨2 * q + 1 + (2 * q - 1 - (j.1 - 1) / 2), by omega⟩
  else if h3 : j.1 = 2 * q then ⟨2 * q, by omega⟩
  else if h4 : j.1 < 4 * q + 1 then
    if h5 : (j.1 - (2 * q + 1)) % 2 = 0 then ⟨2 * q + 1 + (j.1 - (2 * q + 1)) / 2, by omega⟩
    else ⟨2 * q - 1 - (j.1 - (2 * q + 1) - 1) / 2, by omega⟩
  else ⟨4 * q + 1, by omega⟩

/-- Explicit inverse of `bipBaseFun q`. -/
def bipBaseInv (q : ℕ) (v : Fin (2 * (2 * q + 1))) : Fin (2 * (2 * q + 1)) :=
  if h1 : v.1 < q then ⟨2 * v.1, by omega⟩
  else if h2 : v.1 < 2 * q then ⟨2 * q + 1 + 2 * (2 * q - 1 - v.1) + 1, by omega⟩
  else if h3 : v.1 = 2 * q then ⟨2 * q, by omega⟩
  else if h4 : v.1 < 3 * q + 1 then ⟨2 * q + 1 + 2 * (v.1 - (2 * q + 1)), by omega⟩
  else if h5 : v.1 < 4 * q + 1 then ⟨2 * (4 * q - v.1) + 1, by omega⟩
  else ⟨4 * q + 1, by omega⟩

/-- `bipBaseFun q` as a permutation of `Fin (2 * (2 * q + 1))`. -/
def bipBasePerm (q : ℕ) (hq : 1 ≤ q) : Equiv.Perm (Fin (2 * (2 * q + 1))) where
  toFun := bipBaseFun q
  invFun := bipBaseInv q
  left_inv j := by
    rcases j with ⟨j, hj⟩
    ext
    by_cases h1 : j < 2 * q
    · by_cases h2 : j % 2 = 0
      · have hf : bipBaseFun q ⟨j, hj⟩ = ⟨j / 2, by omega⟩ := by simp [bipBaseFun, h1, h2]
        rw [hf]
        have ha : j / 2 < q := by omega
        simp [bipBaseInv, ha]; omega
      · let w := 2 * q + 1 + (2 * q - 1 - (j - 1) / 2)
        have hf : bipBaseFun q ⟨j, hj⟩ = ⟨w, by omega⟩ := by
          simp [bipBaseFun, h1, h2, w]
        rw [hf]
        have ha : ¬ (w < q) := by omega
        have hb : ¬ (w < 2 * q) := by omega
        have hc : ¬ (w = 2 * q) := by omega
        have hd : ¬ (w < 3 * q + 1) := by omega
        have he : w < 4 * q + 1 := by omega
        simp only [bipBaseInv, ha, hb, hc, hd, he, ↓reduceDIte]
        dsimp only [w]; omega
    · by_cases h3 : j = 2 * q
      · have hf : bipBaseFun q ⟨j, hj⟩ = ⟨2 * q, by omega⟩ := by simp [bipBaseFun, h1, h3]
        rw [hf]
        have ha : ¬ (2 * q < q) := by omega
        have hb : ¬ (2 * q < 2 * q) := by omega
        simp [bipBaseInv, ha, hb, h3]
      · by_cases h4 : j < 4 * q + 1
        · by_cases h5 : (j - (2 * q + 1)) % 2 = 0
          · let w := 2 * q + 1 + (j - (2 * q + 1)) / 2
            have hf : bipBaseFun q ⟨j, hj⟩ = ⟨w, by omega⟩ := by
              simp [bipBaseFun, h1, h3, h4, h5, w]
            rw [hf]
            have ha : ¬ (w < q) := by omega
            have hb : ¬ (w < 2 * q) := by omega
            have hc : ¬ (w = 2 * q) := by omega
            have hd : w < 3 * q + 1 := by omega
            simp only [bipBaseInv, ha, hb, hc, hd, ↓reduceDIte]
            dsimp only [w]; omega
          · let w := 2 * q - 1 - (j - (2 * q + 1) - 1) / 2
            have hf : bipBaseFun q ⟨j, hj⟩ = ⟨w, by omega⟩ := by
              simp [bipBaseFun, h1, h3, h4, h5, w]
            rw [hf]
            have ha : ¬ (w < q) := by omega
            have hb : w < 2 * q := by omega
            simp only [bipBaseInv, ha, hb, ↓reduceDIte]
            dsimp only [w]; omega
        · have hf : bipBaseFun q ⟨j, hj⟩ = ⟨4 * q + 1, by omega⟩ := by simp [bipBaseFun, h1, h3, h4]
          rw [hf]
          have ha : ¬ (4 * q + 1 < q) := by omega
          have hb : ¬ (4 * q + 1 < 2 * q) := by omega
          have hc : ¬ (4 * q + 1 = 2 * q) := by omega
          have hd : ¬ (4 * q + 1 < 3 * q + 1) := by omega
          have he : ¬ (4 * q + 1 < 4 * q + 1) := by omega
          simp [bipBaseInv, ha, hb, hc, hd, he]; omega
  right_inv v := by
    rcases v with ⟨v, hv⟩
    ext
    by_cases h1 : v < q
    · have hg : bipBaseInv q ⟨v, hv⟩ = ⟨2 * v, by omega⟩ := by simp [bipBaseInv, h1]
      rw [hg]
      have ha : 2 * v < 2 * q := by omega
      have hb : (2 * v) % 2 = 0 := by omega
      simp [bipBaseFun, ha, hb]
    · by_cases h2 : v < 2 * q
      · let w := 2 * q + 1 + 2 * (2 * q - 1 - v) + 1
        have hg : bipBaseInv q ⟨v, hv⟩ = ⟨w, by omega⟩ := by
          simp [bipBaseInv, h1, h2, w]
        rw [hg]
        have ha : ¬ (w < 2 * q) := by omega
        have hb : ¬ (w = 2 * q) := by omega
        have hc : w < 4 * q + 1 := by omega
        have hd : ¬ ((w - (2 * q + 1)) % 2 = 0) := by omega
        simp only [bipBaseFun, ha, hb, hc, hd, ↓reduceDIte]
        dsimp only [w]; omega
      · by_cases h3 : v = 2 * q
        · have hg : bipBaseInv q ⟨v, hv⟩ = ⟨2 * q, by omega⟩ := by
            have h1' : ¬ (2 * q < q) := by omega
            have h2' : ¬ (2 * q < 2 * q) := by omega
            simp [bipBaseInv, h3, h1', h2']
          rw [hg]
          have ha : ¬ (2 * q < 2 * q) := by omega
          simp [bipBaseFun, ha, h3]
        · by_cases h4 : v < 3 * q + 1
          · let w := 2 * q + 1 + 2 * (v - (2 * q + 1))
            have hg : bipBaseInv q ⟨v, hv⟩ = ⟨w, by omega⟩ := by
              simp [bipBaseInv, h1, h2, h3, h4, w]
            rw [hg]
            have ha : ¬ (w < 2 * q) := by omega
            have hb : ¬ (w = 2 * q) := by omega
            have hc : w < 4 * q + 1 := by omega
            have hd : (w - (2 * q + 1)) % 2 = 0 := by omega
            simp only [bipBaseFun, ha, hb, hc, hd, ↓reduceDIte]
            dsimp only [w]; omega
          · by_cases h5 : v < 4 * q + 1
            · let w := 2 * (4 * q - v) + 1
              have hg : bipBaseInv q ⟨v, hv⟩ = ⟨w, by omega⟩ := by
                simp [bipBaseInv, h1, h2, h3, h4, h5, w]
              rw [hg]
              have ha : w < 2 * q := by omega
              have hb : ¬ (w % 2 = 0) := by omega
              simp only [bipBaseFun, ha, hb, ↓reduceDIte]
              dsimp only [w]; omega
            · have hg : bipBaseInv q ⟨v, hv⟩ = ⟨4 * q + 1, by omega⟩ := by
                simp [bipBaseInv, h1, h2, h3, h4, h5]
              rw [hg]
              have ha : ¬ (4 * q + 1 < 2 * q) := by omega
              have hb : ¬ (4 * q + 1 = 2 * q) := by omega
              have hc : ¬ (4 * q + 1 < 4 * q + 1) := by omega
              simp [bipBaseFun, ha, hb, hc]; omega

/-- Shift permutation on `Fin (2 * (2 * q + 1))` fixing `2 * q` and `4 * q + 1`, shifting
`[0..2q-1]` and `[2q+1..4q]` cyclically by `r : Fin (2 * q)`. -/
def bipShiftPerm (q : ℕ) (hq : 1 ≤ q) (r : Fin (2 * q)) : Equiv.Perm (Fin (2 * (2 * q + 1))) where
  toFun v :=
    if h1 : v.1 < 2 * q then ⟨(v.1 + r.1) % (2 * q), by have := Nat.mod_lt (v.1 + r.1) (show 0 < 2 * q by omega); omega⟩
    else if h2 : v.1 = 2 * q then ⟨2 * q, by omega⟩
    else if h3 : v.1 < 4 * q + 1 then ⟨2 * q + 1 + (v.1 - (2 * q + 1) + r.1) % (2 * q), by have := Nat.mod_lt (v.1 - (2 * q + 1) + r.1) (show 0 < 2 * q by omega); omega⟩
    else ⟨4 * q + 1, by omega⟩
  invFun v :=
    if h1 : v.1 < 2 * q then ⟨(v.1 + (2 * q - r.1)) % (2 * q), by have := Nat.mod_lt (v.1 + (2 * q - r.1)) (show 0 < 2 * q by omega); omega⟩
    else if h2 : v.1 = 2 * q then ⟨2 * q, by omega⟩
    else if h3 : v.1 < 4 * q + 1 then ⟨2 * q + 1 + (v.1 - (2 * q + 1) + (2 * q - r.1)) % (2 * q), by have := Nat.mod_lt (v.1 - (2 * q + 1) + (2 * q - r.1)) (show 0 < 2 * q by omega); omega⟩
    else ⟨4 * q + 1, by omega⟩
  left_inv v := by
    rcases v with ⟨v, hv⟩
    ext
    have hr := r.2
    by_cases h1 : v < 2 * q
    · have hm : (v + r.1) % (2 * q) < 2 * q := Nat.mod_lt _ (by omega)
      simp only [h1, hm, ↓reduceDIte]
      rw [Nat.mod_add_mod, show v + r.1 + (2 * q - r.1) = v + 2 * q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    · by_cases h2 : v = 2 * q
      · simp [h1, h2]
      · by_cases h3 : v < 4 * q + 1
        · have hm : (v - (2 * q + 1) + r.1) % (2 * q) < 2 * q := Nat.mod_lt _ (by omega)
          have ha : ¬ (2 * q + 1 + (v - (2 * q + 1) + r.1) % (2 * q) < 2 * q) := by omega
          have hb : ¬ (2 * q + 1 + (v - (2 * q + 1) + r.1) % (2 * q) = 2 * q) := by omega
          have hc : 2 * q + 1 + (v - (2 * q + 1) + r.1) % (2 * q) < 4 * q + 1 := by omega
          simp only [h1, h2, h3, ha, hb, hc, ↓reduceDIte]
          rw [show 2 * q + 1 + (v - (2 * q + 1) + r.1) % (2 * q) - (2 * q + 1) = (v - (2 * q + 1) + r.1) % (2 * q) by omega,
              Nat.mod_add_mod, show v - (2 * q + 1) + r.1 + (2 * q - r.1) = (v - (2 * q + 1)) + 2 * q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have ha : ¬ (4 * q + 1 < 2 * q) := by omega
          have hb : ¬ (4 * q + 1 = 2 * q) := by omega
          have hc : ¬ (4 * q + 1 < 4 * q + 1) := by omega
          simp [h1, h2, h3, ha, hb, hc]; omega
  right_inv v := by
    rcases v with ⟨v, hv⟩
    ext
    have hr := r.2
    by_cases h1 : v < 2 * q
    · have hm : (v + (2 * q - r.1)) % (2 * q) < 2 * q := Nat.mod_lt _ (by omega)
      simp only [h1, hm, ↓reduceDIte]
      rw [Nat.mod_add_mod, show v + (2 * q - r.1) + r.1 = v + 2 * q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    · by_cases h2 : v = 2 * q
      · simp [h1, h2]
      · by_cases h3 : v < 4 * q + 1
        · have hm : (v - (2 * q + 1) + (2 * q - r.1)) % (2 * q) < 2 * q := Nat.mod_lt _ (by omega)
          have ha : ¬ (2 * q + 1 + (v - (2 * q + 1) + (2 * q - r.1)) % (2 * q) < 2 * q) := by omega
          have hb : ¬ (2 * q + 1 + (v - (2 * q + 1) + (2 * q - r.1)) % (2 * q) = 2 * q) := by omega
          have hc : 2 * q + 1 + (v - (2 * q + 1) + (2 * q - r.1)) % (2 * q) < 4 * q + 1 := by omega
          simp only [h1, h2, h3, ha, hb, hc, ↓reduceDIte]
          rw [show 2 * q + 1 + (v - (2 * q + 1) + (2 * q - r.1)) % (2 * q) - (2 * q + 1) = (v - (2 * q + 1) + (2 * q - r.1)) % (2 * q) by omega,
              Nat.mod_add_mod, show v - (2 * q + 1) + (2 * q - r.1) + r.1 = (v - (2 * q + 1)) + 2 * q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have ha : ¬ (4 * q + 1 < 2 * q) := by omega
          have hb : ¬ (4 * q + 1 = 2 * q) := by omega
          have hc : ¬ (4 * q + 1 < 4 * q + 1) := by omega
          simp [h1, h2, h3, ha, hb, hc]; omega

/-- The `r`-th bipartite Hamiltonian cycle (`r : Fin (2 * q)`) in Tillson's doubling step. -/
def liftCycleBip (q : ℕ) (hq : 1 ≤ q) (r : Fin (2 * q)) : Equiv.Perm (Fin (2 * (2 * q + 1))) :=
  (bipBasePerm q hq).trans (bipShiftPerm q hq r)

/-- Every cross-half non-matching directed edge `(u, v + h)` (`u, v < h, u ≠ v`) with `v < 2 * q`
or `(u + h, v)` (`u, v < h, u ≠ v`) with `u < 2 * q` is covered by some `liftCycleBip q hq r`. -/
lemma liftCycleBip_cover_AB (q : ℕ) (hq : 1 ≤ q) (u v : ℕ)
    (hu : u < 2 * q + 1) (hv : v < 2 * q) (hne : u ≠ v) :
    ∃ r : Fin (2 * q), ∃ j : Fin (2 * (2 * q + 1)),
      liftCycleBip q hq r j = ⟨u, by omega⟩ ∧
      liftCycleBip q hq r ⟨(j.1 + 1) % (2 * (2 * q + 1)), Nat.mod_lt _ (by omega)⟩ =
        ⟨2 * q + 1 + v, by omega⟩ := by
  by_cases hu_last : u = 2 * q
  · refine ⟨⟨v, hv⟩, ⟨2 * q, by omega⟩, ?_, ?_⟩
    · ext
      have hf : bipBaseFun q ⟨2 * q, by omega⟩ = ⟨2 * q, by omega⟩ := by simp [bipBaseFun]
      change (bipShiftPerm q hq ⟨v, hv⟩ (bipBaseFun q ⟨2 * q, by omega⟩)).1 = u
      rw [hf]; simp [bipShiftPerm, hu_last]
    · ext
      have hmod : (2 * q + 1) % (2 * (2 * q + 1)) = 2 * q + 1 := Nat.mod_eq_of_lt (by omega)
      have hf : bipBaseFun q ⟨(2 * q + 1) % (2 * (2 * q + 1)), Nat.mod_lt _ (by omega)⟩ =
          ⟨2 * q + 1, by omega⟩ := by
        ext; simp only [bipBaseFun, hmod]
        have ha : ¬ (2 * q + 1 < 2 * q) := by omega
        have hb : ¬ (2 * q + 1 = 2 * q) := by omega
        have hc : 2 * q + 1 < 4 * q + 1 := by omega
        simp [ha, hb, hc]
      change (bipShiftPerm q hq ⟨v, hv⟩ (bipBaseFun q ⟨(2 * q + 1) % (2 * (2 * q + 1)), _⟩)).1 = 2 * q + 1 + v
      rw [hf]; simp only [bipShiftPerm, Equiv.coe_fn_mk]
      have ha : ¬ (2 * q + 1 < 2 * q) := by omega
      have hb : ¬ (2 * q + 1 = 2 * q) := by omega
      have hc : 2 * q + 1 < 4 * q + 1 := by omega
      simp [ha, hb, hc, Nat.mod_eq_of_lt hv]
  · have hu' : u < 2 * q := by omega
    let m := 2 * q
    let d : ℕ := (v + m - u) % m
    have hd_lt : d < m := Nat.mod_lt _ (by omega)
    have hd_pos : 0 < d := by
      dsimp only [d, m]
      by_contra h0
      have h0' : (v + 2 * q - u) % (2 * q) = 0 := by omega
      have hdvd : 2 * q ∣ v + 2 * q - u := Nat.dvd_of_mod_eq_zero h0'
      rcases hdvd with ⟨t, ht⟩
      rcases t with _ | _ | t
      · omega
      · omega
      · have : 2 * q * 2 ≤ 2 * q * (t + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
    have huv_d : (u + d) % m = v := by
      dsimp only [d, m]
      rw [Nat.add_mod_mod, show u + (v + 2 * q - u) = v + 2 * q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    by_cases hodd : d % 2 = 1
    · let t : ℕ := d / 2
      let j : ℕ := 2 * q - 2 - 2 * t
      have hj_lt : j < 2 * q := by dsimp only [j, t]; omega
      have hj_ev : j % 2 = 0 := by dsimp only [j, t]; omega
      have hj1_lt : j + 1 < 2 * q := by dsimp only [j, t]; omega
      have hj1_odd : ¬ ((j + 1) % 2 = 0) := by dsimp only [j, t]; omega
      let w0 : ℕ := j / 2
      let w1 : ℕ := 2 * q - 1 - j / 2
      have hw0_lt : w0 < 2 * q := by dsimp only [w0, j, t]; omega
      have hw1_lt : w1 < 2 * q := by dsimp only [w1, j, t]; omega
      have hw_diff : (w0 + d) % m = w1 := by
        have hsum : w0 + d = w1 := by dsimp only [w0, w1, j, t]; omega
        rw [hsum, Nat.mod_eq_of_lt (by dsimp only [m]; exact hw1_lt)]
      let r : Fin (2 * q) := ⟨(u + 2 * q - w0) % (2 * q), Nat.mod_lt _ (by omega)⟩
      refine ⟨r, ⟨j, by omega⟩, ?_, ?_⟩
      · ext
        have hf : bipBaseFun q ⟨j, by omega⟩ = ⟨w0, by omega⟩ := by
          ext; simp [bipBaseFun, hj_lt, hj_ev, w0]
        change (bipShiftPerm q hq r (bipBaseFun q ⟨j, by omega⟩)).1 = u
        rw [hf]; simp only [bipShiftPerm, Equiv.coe_fn_mk, hw0_lt, ↓reduceDIte]
        dsimp only [r]
        rw [Nat.add_mod_mod, show w0 + (u + 2 * q - w0) = u + 2 * q by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hu']
      · ext
        have hmod : (j + 1) % (2 * (2 * q + 1)) = j + 1 := Nat.mod_eq_of_lt (by omega)
        have hf : bipBaseFun q ⟨(j + 1) % (2 * (2 * q + 1)), Nat.mod_lt _ (by omega)⟩ =
            ⟨2 * q + 1 + w1, by omega⟩ := by
          ext; simp only [bipBaseFun, hmod, hj1_lt, hj1_odd, ↓reduceDIte, w1]
          have : (j + 1 - 1) / 2 = j / 2 := by omega
          rw [this]
        change (bipShiftPerm q hq r (bipBaseFun q ⟨(j + 1) % (2 * (2 * q + 1)), _⟩)).1 = 2 * q + 1 + v
        rw [hf]; simp only [bipShiftPerm, Equiv.coe_fn_mk]
        have ha : ¬ (2 * q + 1 + w1 < 2 * q) := by omega
        have hb : ¬ (2 * q + 1 + w1 = 2 * q) := by omega
        have hc : 2 * q + 1 + w1 < 4 * q + 1 := by omega
        simp only [ha, hb, hc, ↓reduceDIte]
        rw [show 2 * q + 1 + w1 - (2 * q + 1) = w1 by omega]
        congr 1
        have hu_eq : (w0 + r.1) % m = u := by
          dsimp only [r, m]
          rw [Nat.add_mod_mod, show w0 + (u + 2 * q - w0) = u + 2 * q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hu']
        calc (w1 + r.1) % m
            = ((w0 + d) % m + r.1) % m := by rw [hw_diff]
          _ = (w0 + d + r.1) % m := by rw [Nat.mod_add_mod]
          _ = ((w0 + r.1) + d) % m := by congr 1; omega
          _ = ((w0 + r.1) % m + d) % m := by rw [Nat.mod_add_mod]
          _ = (u + d) % m := by rw [hu_eq]
          _ = v := huv_d
    · let t : ℕ := d / 2
      have ht_pos : 1 ≤ t := by dsimp only [t]; omega
      let j : ℕ := 2 * q + 1 + (2 * t - 1)
      have hj_ge : ¬ (j < 2 * q) := by dsimp only [j, t]; omega
      have hj_ne : ¬ (j = 2 * q) := by dsimp only [j, t]; omega
      have hj_lt : j < 4 * q + 1 := by dsimp only [j, t, m] at *; omega
      have hj_odd : ¬ ((j - (2 * q + 1)) % 2 = 0) := by dsimp only [j, t]; omega
      have hj1_ge : ¬ (j + 1 < 2 * q) := by dsimp only [j, t]; omega
      have hj1_ne : ¬ (j + 1 = 2 * q) := by dsimp only [j, t]; omega
      have hj1_lt : j + 1 < 4 * q + 1 := by dsimp only [j, t, m] at *; omega
      have hj1_ev : (j + 1 - (2 * q + 1)) % 2 = 0 := by dsimp only [j, t]; omega
      let w0 : ℕ := 2 * q - t
      let w1 : ℕ := t
      have hw0_lt : w0 < 2 * q := by dsimp only [w0, t, m] at *; omega
      have hw1_lt : w1 < 2 * q := by dsimp only [w1, t, m] at *; omega
      have hw_diff : (w0 + d) % m = w1 := by
        have hsum : w0 + d = w1 + 2 * q := by dsimp only [w0, w1, t, m] at *; omega
        dsimp only [m]
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hw1_lt]
      let r : Fin (2 * q) := ⟨(u + 2 * q - w0) % (2 * q), Nat.mod_lt _ (by omega)⟩
      refine ⟨r, ⟨j, by omega⟩, ?_, ?_⟩
      · ext
        have hf : bipBaseFun q ⟨j, by omega⟩ = ⟨w0, by omega⟩ := by
          ext; simp only [bipBaseFun, hj_ge, hj_ne, hj_lt, hj_odd, ↓reduceDIte, w0]
          dsimp only [j, t]; omega
        change (bipShiftPerm q hq r (bipBaseFun q ⟨j, by omega⟩)).1 = u
        rw [hf]; simp only [bipShiftPerm, Equiv.coe_fn_mk, hw0_lt, ↓reduceDIte]
        dsimp only [r]
        rw [Nat.add_mod_mod, show w0 + (u + 2 * q - w0) = u + 2 * q by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hu']
      · ext
        have hmod : (j + 1) % (2 * (2 * q + 1)) = j + 1 := Nat.mod_eq_of_lt (by omega)
        have hf : bipBaseFun q ⟨(j + 1) % (2 * (2 * q + 1)), Nat.mod_lt _ (by omega)⟩ =
            ⟨2 * q + 1 + w1, by omega⟩ := by
          ext; simp only [bipBaseFun, hmod, hj1_ge, hj1_ne, hj1_lt, hj1_ev, ↓reduceDIte, w1]
          dsimp only [j, t]; omega
        change (bipShiftPerm q hq r (bipBaseFun q ⟨(j + 1) % (2 * (2 * q + 1)), _⟩)).1 = 2 * q + 1 + v
        rw [hf]; simp only [bipShiftPerm, Equiv.coe_fn_mk]
        have ha : ¬ (2 * q + 1 + w1 < 2 * q) := by omega
        have hb : ¬ (2 * q + 1 + w1 = 2 * q) := by omega
        have hc : 2 * q + 1 + w1 < 4 * q + 1 := by omega
        simp only [ha, hb, hc, ↓reduceDIte]
        rw [show 2 * q + 1 + w1 - (2 * q + 1) = w1 by omega]
        congr 1
        have hu_eq : (w0 + r.1) % m = u := by
          dsimp only [r, m]
          rw [Nat.add_mod_mod, show w0 + (u + 2 * q - w0) = u + 2 * q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hu']
        calc (w1 + r.1) % m
            = ((w0 + d) % m + r.1) % m := by rw [hw_diff]
          _ = (w0 + d + r.1) % m := by rw [Nat.mod_add_mod]
          _ = ((w0 + r.1) + d) % m := by congr 1; omega
          _ = ((w0 + r.1) % m + d) % m := by rw [Nat.mod_add_mod]
          _ = (u + d) % m := by rw [hu_eq]
          _ = v := huv_d

/-- Symmetric version: every `B → A` non-matching edge `(2q + 1 + u, v)` (`u < 2q`, `v < 2q + 1`, `u ≠ v`)
is covered by some `liftCycleBip q hq r`. -/
lemma liftCycleBip_cover_BA (q : ℕ) (hq : 1 ≤ q) (u v : ℕ)
    (hu : u < 2 * q) (hv : v < 2 * q + 1) (hne : u ≠ v) :
    ∃ r : Fin (2 * q), ∃ j : Fin (2 * (2 * q + 1)),
      liftCycleBip q hq r j = ⟨2 * q + 1 + u, by omega⟩ ∧
      liftCycleBip q hq r ⟨(j.1 + 1) % (2 * (2 * q + 1)), Nat.mod_lt _ (by omega)⟩ =
        ⟨v, by omega⟩ := by
  by_cases hv_last : v = 2 * q
  · let r : Fin (2 * q) := ⟨(u + 2 * q - q) % (2 * q), Nat.mod_lt _ (by omega)⟩
    refine ⟨r, ⟨2 * q - 1, by omega⟩, ?_, ?_⟩
    · ext
      have hf : bipBaseFun q ⟨2 * q - 1, by omega⟩ = ⟨2 * q + 1 + q, by omega⟩ := by
        ext; simp only [bipBaseFun]
        have h1 : 2 * q - 1 < 2 * q := by omega
        have h2 : ¬ ((2 * q - 1) % 2 = 0) := by omega
        simp [h1, h2]; omega
      change (bipShiftPerm q hq r (bipBaseFun q ⟨2 * q - 1, by omega⟩)).1 = 2 * q + 1 + u
      rw [hf]; simp only [bipShiftPerm, Equiv.coe_fn_mk]
      have ha : ¬ (2 * q + 1 + q < 2 * q) := by omega
      have hb : ¬ (2 * q + 1 + q = 2 * q) := by omega
      have hc : 2 * q + 1 + q < 4 * q + 1 := by omega
      simp only [ha, hb, hc, ↓reduceDIte]
      rw [show 2 * q + 1 + q - (2 * q + 1) = q by omega]
      congr 1
      dsimp only [r]
      rw [Nat.add_mod_mod, show q + (u + 2 * q - q) = u + 2 * q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hu]
    · ext
      have hmod : (2 * q - 1 + 1) % (2 * (2 * q + 1)) = 2 * q := by
        rw [show 2 * q - 1 + 1 = 2 * q by omega, Nat.mod_eq_of_lt (by omega)]
      have hf : bipBaseFun q ⟨(2 * q - 1 + 1) % (2 * (2 * q + 1)), Nat.mod_lt _ (by omega)⟩ =
          ⟨2 * q, by omega⟩ := by
        ext; simp [bipBaseFun, hmod]
      change (bipShiftPerm q hq r (bipBaseFun q ⟨(2 * q - 1 + 1) % (2 * (2 * q + 1)), _⟩)).1 = v
      rw [hf]; simp [bipShiftPerm, hv_last]
  · have hv' : v < 2 * q := by omega
    let m := 2 * q
    let d : ℕ := (v + m - u) % m
    have hd_lt : d < m := Nat.mod_lt _ (by omega)
    have hd_pos : 0 < d := by
      dsimp only [d, m]
      by_contra h0
      have h0' : (v + 2 * q - u) % (2 * q) = 0 := by omega
      have hdvd : 2 * q ∣ v + 2 * q - u := Nat.dvd_of_mod_eq_zero h0'
      rcases hdvd with ⟨t, ht⟩
      rcases t with _ | _ | t
      · omega
      · omega
      · have : 2 * q * 2 ≤ 2 * q * (t + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
    have huv_d : (u + d) % m = v := by
      dsimp only [d, m]
      rw [Nat.add_mod_mod, show u + (v + 2 * q - u) = v + 2 * q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hv']
    by_cases hodd : d % 2 = 1
    · let t : ℕ := d / 2
      let j : ℕ := 2 * q + 1 + (2 * q - 2 - 2 * t)
      have hj_ge : ¬ (j < 2 * q) := by dsimp only [j, t]; omega
      have hj_ne : ¬ (j = 2 * q) := by dsimp only [j, t]; omega
      have hj_lt : j < 4 * q + 1 := by dsimp only [j, t]; omega
      have hj_ev : (j - (2 * q + 1)) % 2 = 0 := by dsimp only [j, t]; omega
      have hj1_ge : ¬ (j + 1 < 2 * q) := by dsimp only [j, t]; omega
      have hj1_ne : ¬ (j + 1 = 2 * q) := by dsimp only [j, t]; omega
      have hj1_lt : j + 1 < 4 * q + 1 := by dsimp only [j, t]; omega
      have hj1_odd : ¬ ((j + 1 - (2 * q + 1)) % 2 = 0) := by dsimp only [j, t]; omega
      let w0 : ℕ := q - 1 - t
      let w1 : ℕ := q + t
      have hw0_lt : w0 < 2 * q := by dsimp only [w0, t]; omega
      have hw1_lt : w1 < 2 * q := by dsimp only [w1, t]; omega
      have hw_diff : (w0 + d) % m = w1 := by
        have hsum : w0 + d = w1 := by dsimp only [w0, w1, t]; omega
        rw [hsum, Nat.mod_eq_of_lt (by dsimp only [m]; exact hw1_lt)]
      let r : Fin (2 * q) := ⟨(u + 2 * q - w0) % (2 * q), Nat.mod_lt _ (by omega)⟩
      refine ⟨r, ⟨j, by omega⟩, ?_, ?_⟩
      · ext
        have hf : bipBaseFun q ⟨j, by omega⟩ = ⟨2 * q + 1 + w0, by omega⟩ := by
          ext; simp only [bipBaseFun, hj_ge, hj_ne, hj_lt, hj_ev, ↓reduceDIte, w0]
          dsimp only [j, t]; omega
        change (bipShiftPerm q hq r (bipBaseFun q ⟨j, by omega⟩)).1 = 2 * q + 1 + u
        rw [hf]; simp only [bipShiftPerm, Equiv.coe_fn_mk]
        have ha : ¬ (2 * q + 1 + w0 < 2 * q) := by omega
        have hb : ¬ (2 * q + 1 + w0 = 2 * q) := by omega
        have hc : 2 * q + 1 + w0 < 4 * q + 1 := by omega
        simp only [ha, hb, hc, ↓reduceDIte]
        rw [show 2 * q + 1 + w0 - (2 * q + 1) = w0 by omega]
        congr 1
        dsimp only [r]
        rw [Nat.add_mod_mod, show w0 + (u + 2 * q - w0) = u + 2 * q by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hu]
      · ext
        have hmod : (j + 1) % (2 * (2 * q + 1)) = j + 1 := Nat.mod_eq_of_lt (by omega)
        have hf : bipBaseFun q ⟨(j + 1) % (2 * (2 * q + 1)), Nat.mod_lt _ (by omega)⟩ =
            ⟨w1, by omega⟩ := by
          ext; simp only [bipBaseFun, hmod, hj1_ge, hj1_ne, hj1_lt, hj1_odd, ↓reduceDIte, w1]
          dsimp only [j, t]; omega
        change (bipShiftPerm q hq r (bipBaseFun q ⟨(j + 1) % (2 * (2 * q + 1)), _⟩)).1 = v
        rw [hf]; simp only [bipShiftPerm, Equiv.coe_fn_mk, hw1_lt, ↓reduceDIte]
        have hu_eq : (w0 + r.1) % m = u := by
          dsimp only [r, m]
          rw [Nat.add_mod_mod, show w0 + (u + 2 * q - w0) = u + 2 * q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hu]
        calc (w1 + r.1) % m
            = ((w0 + d) % m + r.1) % m := by rw [hw_diff]
          _ = (w0 + d + r.1) % m := by rw [Nat.mod_add_mod]
          _ = ((w0 + r.1) + d) % m := by congr 1; omega
          _ = ((w0 + r.1) % m + d) % m := by rw [Nat.mod_add_mod]
          _ = (u + d) % m := by rw [hu_eq]
          _ = v := huv_d
    · let t : ℕ := d / 2
      have ht_pos : 1 ≤ t := by dsimp only [t]; omega
      let j : ℕ := 2 * t - 1
      have hj_lt : j < 2 * q := by dsimp only [j, t, m] at *; omega
      have hj_odd : ¬ (j % 2 = 0) := by dsimp only [j, t]; omega
      have hj1_lt : j + 1 < 2 * q := by dsimp only [j, t, m] at *; omega
      have hj1_ev : (j + 1) % 2 = 0 := by dsimp only [j, t]; omega
      let w0 : ℕ := 2 * q - t
      let w1 : ℕ := t
      have hw0_lt : w0 < 2 * q := by dsimp only [w0, t, m] at *; omega
      have hw1_lt : w1 < 2 * q := by dsimp only [w1, t, m] at *; omega
      have hw_diff : (w0 + d) % m = w1 := by
        have hsum : w0 + d = w1 + 2 * q := by dsimp only [w0, w1, t, m] at *; omega
        dsimp only [m]
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hw1_lt]
      let r : Fin (2 * q) := ⟨(u + 2 * q - w0) % (2 * q), Nat.mod_lt _ (by omega)⟩
      refine ⟨r, ⟨j, by omega⟩, ?_, ?_⟩
      · ext
        have hf : bipBaseFun q ⟨j, by omega⟩ = ⟨2 * q + 1 + w0, by omega⟩ := by
          ext; simp only [bipBaseFun, hj_lt, hj_odd, ↓reduceDIte, w0]
          dsimp only [j, t]; omega
        change (bipShiftPerm q hq r (bipBaseFun q ⟨j, by omega⟩)).1 = 2 * q + 1 + u
        rw [hf]; simp only [bipShiftPerm, Equiv.coe_fn_mk]
        have ha : ¬ (2 * q + 1 + w0 < 2 * q) := by omega
        have hb : ¬ (2 * q + 1 + w0 = 2 * q) := by omega
        have hc : 2 * q + 1 + w0 < 4 * q + 1 := by omega
        simp only [ha, hb, hc, ↓reduceDIte]
        rw [show 2 * q + 1 + w0 - (2 * q + 1) = w0 by omega]
        congr 1
        dsimp only [r]
        rw [Nat.add_mod_mod, show w0 + (u + 2 * q - w0) = u + 2 * q by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hu]
      · ext
        have hmod : (j + 1) % (2 * (2 * q + 1)) = j + 1 := Nat.mod_eq_of_lt (by omega)
        have hf : bipBaseFun q ⟨(j + 1) % (2 * (2 * q + 1)), Nat.mod_lt _ (by omega)⟩ =
            ⟨w1, by omega⟩ := by
          ext; simp only [bipBaseFun, hmod, hj1_lt, hj1_ev, ↓reduceDIte, w1]
          dsimp only [j, t]; omega
        change (bipShiftPerm q hq r (bipBaseFun q ⟨(j + 1) % (2 * (2 * q + 1)), _⟩)).1 = v
        rw [hf]; simp only [bipShiftPerm, Equiv.coe_fn_mk, hw1_lt, ↓reduceDIte]
        have hu_eq : (w0 + r.1) % m = u := by
          dsimp only [r, m]
          rw [Nat.add_mod_mod, show w0 + (u + 2 * q - w0) = u + 2 * q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hu]
        calc (w1 + r.1) % m
            = ((w0 + d) % m + r.1) % m := by rw [hw_diff]
          _ = (w0 + d + r.1) % m := by rw [Nat.mod_add_mod]
          _ = ((w0 + r.1) + d) % m := by congr 1; omega
          _ = ((w0 + r.1) % m + d) % m := by rw [Nat.mod_add_mod]
          _ = (u + d) % m := by rw [hu_eq]
          _ = v := huv_d

/-- Tillson's doubling theorem: given a Tuscan square of odd order `h = 2 * q + 1` (`q ≥ 1`),
construct a Tuscan square of order `2 * h - 1 = 4 * q + 1`. -/
theorem tillson_decomp_double (q : ℕ) (hq : 1 ≤ q)
    (hp : ∃ p : Fin (2 * q + 1) → Equiv.Perm (Fin (2 * q + 1)),
      ∀ x y : Fin (2 * q + 1), x ≠ y →
        ∃ i : Fin (2 * q + 1), ∃ k : ℕ, ∃ hk : k + 1 < 2 * q + 1,
          p i ⟨k, by omega⟩ = x ∧ p i ⟨k + 1, hk⟩ = y) :
    ∃ p' : Fin (4 * q + 1) → Equiv.Perm (Fin (4 * q + 1)),
      ∀ x y : Fin (4 * q + 1), x ≠ y →
        ∃ i : Fin (4 * q + 1), ∃ k : ℕ, ∃ hk : k + 1 < 4 * q + 1,
          p' i ⟨k, by omega⟩ = x ∧ p' i ⟨k + 1, hk⟩ = y := by
  rcases hp with ⟨p, hcov⟩
  have hse := tuscan_exists_start_end (by omega) p hcov
  let h := 2 * q + 1
  let heq_dim : (4 * q + 1) + 1 = 2 * (2 * q + 1) := by omega
  let e := finCongr heq_dim
  let cyc : Fin (4 * q + 1) → Equiv.Perm (Fin ((4 * q + 1) + 1)) := fun i =>
    if hi : i.1 < 2 * q + 1 then
      e.trans ((liftCycleFirst p ⟨i.1, hi⟩).trans e.symm)
    else
      e.trans ((liftCycleBip q hq ⟨i.1 - (2 * q + 1), by have := i.2; omega⟩).trans e.symm)
  refine ⟨fun i => cutCyclePerm (cyc i), fun x y hxy => ?_⟩
  have hne : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
  have hx := x.2; have hy := y.2
  -- It suffices to find a cycle i and position j covering (x, y)
  suffices hcyc : ∃ i : Fin (4 * q + 1), ∃ j : Fin ((4 * q + 1) + 1),
      cyc i j = ⟨x.1, by omega⟩ ∧
      cyc i ⟨(j.1 + 1) % ((4 * q + 1) + 1), Nat.mod_lt _ (by omega)⟩ = ⟨y.1, by omega⟩ by
    rcases hcyc with ⟨i, j, hjx, hjy⟩
    rcases cutCyclePerm_preserves_edge (cyc i) x y j hjx hjy with ⟨k, hk, hkx, hky⟩
    exact ⟨i, k, hk, hkx, hky⟩
  have hcyc_first : ∀ (i : Fin (2 * q + 1)) (j : Fin ((4 * q + 1) + 1)),
      (cyc ⟨i.1, by have := i.2; omega⟩ j).1 = (liftCycleFirst p i (e j)).1 := by
    intro i j
    have hi_lt : i.1 < 2 * q + 1 := i.2
    simp only [cyc, hi_lt, ↓reduceDIte, Equiv.trans_apply, e, finCongr_symm, finCongr_apply, Fin.coe_cast]
  have hcyc_bip : ∀ (r : Fin (2 * q)) (j : Fin ((4 * q + 1) + 1)),
      (cyc ⟨2 * q + 1 + r.1, by have := r.2; omega⟩ j).1 = (liftCycleBip q hq r (e j)).1 := by
    intro r j
    have hi_ge : ¬ (2 * q + 1 + r.1 < 2 * q + 1) := by omega
    have hsub : (⟨2 * q + 1 + r.1 - (2 * q + 1), by have := r.2; omega⟩ : Fin (2 * q)) = r := by
      ext; dsimp only; omega
    simp only [cyc, hi_ge, ↓reduceDIte, Equiv.trans_apply, hsub, e, finCongr_symm, finCongr_apply, Fin.coe_cast]
  by_cases hxA : x.1 < 2 * q + 1
  · by_cases hyA : y.1 < 2 * q + 1
    · -- Both in A
      have hxyA : (⟨x.1, hxA⟩ : Fin (2 * q + 1)) ≠ ⟨y.1, hyA⟩ := by
        intro h; exact hne (by simpa using congrArg Fin.val h)
      rcases hcov ⟨x.1, hxA⟩ ⟨y.1, hyA⟩ hxyA with ⟨i, k, hk, hkx, hky⟩
      refine ⟨⟨i.1, by have := i.2; omega⟩, ⟨k, by omega⟩, ?_, ?_⟩
      · ext
        rw [hcyc_first]
        simp only [liftCycleFirst, Equiv.coe_fn_mk, e, finCongr_apply, Fin.coe_cast,
          (show k < 2 * q + 1 by omega), ↓reduceDIte]
        exact congrArg Fin.val hkx
      · ext
        rw [hcyc_first]
        have hmod : (k + 1) % ((4 * q + 1) + 1) = k + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [liftCycleFirst, Equiv.coe_fn_mk, e, finCongr_apply, Fin.coe_cast, hmod, hk, ↓reduceDIte]
        exact congrArg Fin.val hky
    · -- x in A, y in B (so y - h < 2 * q)
      let v := y.1 - (2 * q + 1)
      have hv : v < 2 * q := by dsimp only [v]; omega
      by_cases hmatch : x.1 = v
      · -- Matching edge (x, x + h): use liftCycleFirst with p i (h - 1) = x
        rcases hse.2 ⟨x.1, hxA⟩ with ⟨i, hi_end⟩
        refine ⟨⟨i.1, by have := i.2; omega⟩, ⟨2 * q, by omega⟩, ?_, ?_⟩
        · ext
          rw [hcyc_first]
          simp only [liftCycleFirst, Equiv.coe_fn_mk, e, finCongr_apply, Fin.coe_cast,
            (show 2 * q < 2 * q + 1 by omega), ↓reduceDIte]
          exact congrArg Fin.val hi_end
        · ext
          rw [hcyc_first]
          have hmod : (2 * q + 1) % ((4 * q + 1) + 1) = 2 * q + 1 := Nat.mod_eq_of_lt (by omega)
          have hge : ¬ (2 * q + 1 < 2 * q + 1) := by omega
          simp only [liftCycleFirst, Equiv.coe_fn_mk, e, finCongr_apply, Fin.coe_cast, hmod, hge, ↓reduceDIte]
          have hmk : (⟨2 * (2 * q + 1) - 1 - (2 * q + 1), by omega⟩ : Fin (2 * q + 1)) = ⟨2 * q + 1 - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hmk, hi_end]
          dsimp only [v] at hmatch ⊢; omega
      · -- Non-matching A -> B edge: use liftCycleBip_cover_AB
        rcases liftCycleBip_cover_AB q hq x.1 v hxA hv hmatch with ⟨r, j, hjx, hjy⟩
        refine ⟨⟨2 * q + 1 + r.1, by have := r.2; omega⟩, ⟨j.1, by have := j.2; omega⟩, ?_, ?_⟩
        · ext
          rw [hcyc_bip]
          have hcast : e ⟨j.1, by have := j.2; omega⟩ = j := by ext; simp [e]
          rw [hcast, hjx]
        · ext
          rw [hcyc_bip]
          have hcast : e ⟨(j.1 + 1) % ((4 * q + 1) + 1), Nat.mod_lt _ (by omega)⟩ =
              ⟨(j.1 + 1) % (2 * (2 * q + 1)), Nat.mod_lt _ (by omega)⟩ := by
            ext; simp [e, heq_dim]
          rw [hcast, hjy]
          dsimp only [v]; omega
  · by_cases hyA : y.1 < 2 * q + 1
    · -- x in B (u = x - h < 2 * q), y in A
      let u := x.1 - (2 * q + 1)
      have hu : u < 2 * q := by dsimp only [u]; omega
      by_cases hmatch : u = y.1
      · -- Matching edge (y + h, y): use liftCycleFirst with p i 0 = y
        rcases hse.1 ⟨y.1, hyA⟩ with ⟨i, hi_start⟩
        refine ⟨⟨i.1, by have := i.2; omega⟩, ⟨4 * q + 1, by omega⟩, ?_, ?_⟩
        · ext
          rw [hcyc_first]
          have hge : ¬ (4 * q + 1 < 2 * q + 1) := by omega
          simp only [liftCycleFirst, Equiv.coe_fn_mk, e, finCongr_apply, Fin.coe_cast, hge, ↓reduceDIte]
          have hsub : 2 * (2 * q + 1) - 1 - (4 * q + 1) = 0 := by omega
          have hmk : (⟨2 * (2 * q + 1) - 1 - (4 * q + 1), by omega⟩ : Fin (2 * q + 1)) = ⟨0, by omega⟩ :=
            Fin.ext hsub
          rw [hmk, hi_start]
          dsimp only [u] at hmatch ⊢; omega
        · ext
          rw [hcyc_first]
          have hmod : (4 * q + 1 + 1) % ((4 * q + 1) + 1) = 0 := Nat.mod_self _
          simp only [liftCycleFirst, Equiv.coe_fn_mk, e, finCongr_apply, Fin.coe_cast, hmod,
            (show 0 < 2 * q + 1 by omega), ↓reduceDIte]
          exact congrArg Fin.val hi_start
      · -- Non-matching B -> A edge: use liftCycleBip_cover_BA
        rcases liftCycleBip_cover_BA q hq u y.1 hu hyA hmatch with ⟨r, j, hjx, hjy⟩
        refine ⟨⟨2 * q + 1 + r.1, by have := r.2; omega⟩, ⟨j.1, by have := j.2; omega⟩, ?_, ?_⟩
        · ext
          rw [hcyc_bip]
          have hcast : e ⟨j.1, by have := j.2; omega⟩ = j := by ext; simp [e]
          rw [hcast, hjx]
          dsimp only [u]; omega
        · ext
          rw [hcyc_bip]
          have hcast : e ⟨(j.1 + 1) % ((4 * q + 1) + 1), Nat.mod_lt _ (by omega)⟩ =
              ⟨(j.1 + 1) % (2 * (2 * q + 1)), Nat.mod_lt _ (by omega)⟩ := by
            ext; simp [e, heq_dim]
          rw [hcast, hjy]
    · -- Both in B: use reversed edge (y - h, x - h) in p i
      let u := x.1 - (2 * q + 1)
      let v := y.1 - (2 * q + 1)
      have hu : u < 2 * q + 1 := by dsimp only [u]; omega
      have hv : v < 2 * q + 1 := by dsimp only [v]; omega
      have hvu : (⟨v, hv⟩ : Fin (2 * q + 1)) ≠ ⟨u, hu⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only [u, v] at this; omega
      rcases hcov ⟨v, hv⟩ ⟨u, hu⟩ hvu with ⟨i, k, hk, hkv, hku⟩
      let j : ℕ := 2 * (2 * q + 1) - 1 - (k + 1)
      refine ⟨⟨i.1, by have := i.2; omega⟩, ⟨j, by dsimp only [j]; omega⟩, ?_, ?_⟩
      · ext
        rw [hcyc_first]
        have hge : ¬ (j < 2 * q + 1) := by dsimp only [j]; omega
        simp only [liftCycleFirst, Equiv.coe_fn_mk, e, finCongr_apply, Fin.coe_cast, hge, ↓reduceDIte]
        have hsub : 2 * (2 * q + 1) - 1 - j = k + 1 := by dsimp only [j]; omega
        have hmk : (⟨2 * (2 * q + 1) - 1 - j, by omega⟩ : Fin (2 * q + 1)) = ⟨k + 1, hk⟩ := Fin.ext hsub
        rw [hmk, hku]; dsimp only [u]; omega
      · ext
        rw [hcyc_first]
        have hmod : (j + 1) % ((4 * q + 1) + 1) = j + 1 := Nat.mod_eq_of_lt (by dsimp only [j]; omega)
        have hge : ¬ (j + 1 < 2 * q + 1) := by dsimp only [j]; omega
        simp only [liftCycleFirst, Equiv.coe_fn_mk, e, finCongr_apply, Fin.coe_cast, hmod, hge, ↓reduceDIte]
        have hsub : 2 * (2 * q + 1) - 1 - (j + 1) = k := by dsimp only [j]; omega
        have hmk : (⟨2 * (2 * q + 1) - 1 - (j + 1), by omega⟩ : Fin (2 * q + 1)) = ⟨k, by omega⟩ := Fin.ext hsub
        rw [hmk, hkv]; dsimp only [v]; omega

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Tillson
