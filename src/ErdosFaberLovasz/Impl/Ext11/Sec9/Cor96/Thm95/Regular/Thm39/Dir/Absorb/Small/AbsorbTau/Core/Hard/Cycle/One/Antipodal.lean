import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Antipodal Chord Parity Lemma (`EFL_CORE_HARD_CYCLE_ONE`)

On the standard `m`-cycle `stdCycle m hm` (`k ↦ k + 1 mod m`), composing on the left
with an even number of pairwise disjoint antipodal chord transpositions
`swap i (i + q)` (where `i ∈ S ⊆ Fin q` and `2 * q ≤ m`) preserves being a single
`m`-cycle!
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.Antipodal

/-- Standard cyclic shift `k ↦ (k + 1) mod m` on `Fin m`. -/
def stdCycle (m : ℕ) (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun k := ⟨(k.1 + 1) % m, Nat.mod_lt _ hm⟩
  invFun k := ⟨(k.1 + m - 1) % m, Nat.mod_lt _ hm⟩
  left_inv k := by
    apply Fin.ext; dsimp only
    have hk := k.2
    by_cases h : k.1 + 1 < m
    · rw [Nat.mod_eq_of_lt h, show k.1 + 1 + m - 1 = k.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have heq : k.1 + 1 = m := by omega
      rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      omega
  right_inv k := by
    apply Fin.ext; dsimp only
    have hk := k.2
    by_cases h : k.1 = 0
    · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
          show m - 1 + 1 = m by omega, Nat.mod_self]
    · rw [show k.1 + m - 1 = (k.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : k.1 - 1 < m),
          show k.1 - 1 + 1 = k.1 by omega, Nat.mod_eq_of_lt hk]

/-- Raw evaluation function of the antipodal involution on `Fin m`. -/
private def antiFun {m q : ℕ} (h2q : 2 * q ≤ m) (S : Finset (Fin q)) (x : Fin m) : Fin m :=
  if h1 : x.1 < q then
    if (⟨x.1, h1⟩ : Fin q) ∈ S then ⟨x.1 + q, by omega⟩ else x
  else if h2 : x.1 < 2 * q then
    if (⟨x.1 - q, by omega⟩ : Fin q) ∈ S then ⟨x.1 - q, by omega⟩ else x
  else x

private lemma antiFun_invol {m q : ℕ} (h2q : 2 * q ≤ m) (S : Finset (Fin q)) (x : Fin m) :
    antiFun h2q S (antiFun h2q S x) = x := by
  unfold antiFun
  by_cases h1 : x.1 < q
  · simp only [h1, ↓reduceDIte]
    by_cases hS : (⟨x.1, h1⟩ : Fin q) ∈ S
    · simp only [hS, ↓reduceIte]
      have hnot : ¬ (x.1 + q < q) := by omega
      have hlt2 : x.1 + q < 2 * q := by omega
      simp only [hnot, hlt2, ↓reduceDIte]
      have hsub : (⟨x.1 + q - q, by omega⟩ : Fin q) = ⟨x.1, h1⟩ := by
        apply Fin.ext; dsimp only; omega
      simp only [hsub, hS, ↓reduceIte]
      apply Fin.ext; dsimp only; omega
    · simp only [hS, ↓reduceIte, h1, ↓reduceDIte]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : x.1 < 2 * q
    · simp only [h2, ↓reduceDIte]
      by_cases hS : (⟨x.1 - q, by omega⟩ : Fin q) ∈ S
      · simp only [hS, ↓reduceIte]
        have hlt1 : x.1 - q < q := by omega
        simp only [hlt1, ↓reduceDIte]
        apply Fin.ext; dsimp only; omega
      · simp only [hS, ↓reduceIte, h1, h2, ↓reduceDIte]
    · simp only [h2, ↓reduceDIte, h1, ↓reduceDIte]

/-- Antipodal involution swapping `i` and `i + q` for each `i ∈ S ⊆ Fin q`. -/
def antiInv {m q : ℕ} (h2q : 2 * q ≤ m) (S : Finset (Fin q)) : Equiv.Perm (Fin m) where
  toFun := antiFun h2q S
  invFun := antiFun h2q S
  left_inv := antiFun_invol h2q S
  right_inv := antiFun_invol h2q S

lemma antiInv_apply_lt {m q : ℕ} (h2q : 2 * q ≤ m) (S : Finset (Fin q))
    {x : Fin m} (h1 : x.1 < q) :
    antiInv h2q S x = if (⟨x.1, h1⟩ : Fin q) ∈ S then ⟨x.1 + q, by omega⟩ else x := by
  change antiFun h2q S x = _
  simp only [antiFun, h1, ↓reduceDIte]

lemma antiInv_apply_mid {m q : ℕ} (h2q : 2 * q ≤ m) (S : Finset (Fin q))
    {x : Fin m} (h1 : ¬ x.1 < q) (h2 : x.1 < 2 * q) :
    antiInv h2q S x = if (⟨x.1 - q, by omega⟩ : Fin q) ∈ S then ⟨x.1 - q, by omega⟩ else x := by
  change antiFun h2q S x = _
  simp only [antiFun, h1, h2, ↓reduceDIte]

lemma antiInv_apply_ge {m q : ℕ} (h2q : 2 * q ≤ m) (S : Finset (Fin q))
    {x : Fin m} (h2 : 2 * q ≤ x.1) :
    antiInv h2q S x = x := by
  change antiFun h2q S x = _
  have h1 : ¬ x.1 < q := by omega
  have h2' : ¬ x.1 < 2 * q := by omega
  simp only [antiFun, h1, h2', ↓reduceDIte]

lemma antiInv_empty {m q : ℕ} (h2q : 2 * q ≤ m) :
    antiInv h2q ∅ = 1 := by
  ext x
  by_cases h1 : x.1 < q
  · simp [antiInv_apply_lt h2q ∅ h1]
  · by_cases h2 : x.1 < 2 * q
    · simp [antiInv_apply_mid h2q ∅ h1 h2]
    · rw [antiInv_apply_ge h2q ∅ (by omega)]; rfl

lemma antiInv_insert {m q : ℕ} (h2q : 2 * q ≤ m) {S : Finset (Fin q)} {i : Fin q} (hi : i ∉ S) :
    antiInv h2q (insert i S) =
      Equiv.swap (⟨i.1, by omega⟩ : Fin m) ⟨i.1 + q, by omega⟩ * antiInv h2q S := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  have hi_lt : i.1 < q := i.2
  by_cases h1 : x.1 < q
  · rw [antiInv_apply_lt h2q (insert i S) h1, antiInv_apply_lt h2q S h1]
    by_cases hxi : (⟨x.1, h1⟩ : Fin q) = i
    · have hval : x.1 = i.1 := congrArg Fin.val hxi
      have hnotS : (⟨x.1, h1⟩ : Fin q) ∉ S := hxi ▸ hi
      have hmem : (⟨x.1, h1⟩ : Fin q) ∈ insert i S := hxi ▸ Finset.mem_insert_self i S
      have hx_eq : x = ⟨i.1, by omega⟩ := Fin.ext hval
      have hmem' : (⟨i.1, hi_lt⟩ : Fin q) ∈ insert i S := Finset.mem_insert_self i S
      have hnotS' : (⟨i.1, hi_lt⟩ : Fin q) ∉ S := hi
      simp only [hx_eq, hmem', hnotS', ↓reduceIte, Equiv.swap_apply_left]
    · have hval : x.1 ≠ i.1 := fun h => hxi (Fin.ext h)
      have hne1 : x ≠ ⟨i.1, by omega⟩ := fun h => hval (congrArg Fin.val h)
      have hne2 : x ≠ ⟨i.1 + q, by omega⟩ := fun h => by
        have hv : x.1 = i.1 + q := congrArg Fin.val h; omega
      have hmem : (⟨x.1, h1⟩ : Fin q) ∈ insert i S ↔ (⟨x.1, h1⟩ : Fin q) ∈ S := by
        simp [hxi]
      by_cases hS : (⟨x.1, h1⟩ : Fin q) ∈ S
      · have hne1' : (⟨x.1 + q, by omega⟩ : Fin m) ≠ ⟨i.1, by omega⟩ := fun h => by
          have hv : x.1 + q = i.1 := congrArg Fin.val h; omega
        have hne2' : (⟨x.1 + q, by omega⟩ : Fin m) ≠ ⟨i.1 + q, by omega⟩ := fun h => by
          have hv : x.1 + q = i.1 + q := congrArg Fin.val h; omega
        simp [hS, hmem.mpr hS, Equiv.swap_apply_of_ne_of_ne hne1' hne2']
      · simp [hS, mt hmem.mp hS, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · by_cases h2 : x.1 < 2 * q
    · rw [antiInv_apply_mid h2q (insert i S) h1 h2, antiInv_apply_mid h2q S h1 h2]
      by_cases hxi : (⟨x.1 - q, by omega⟩ : Fin q) = i
      · have hval : x.1 - q = i.1 := congrArg Fin.val hxi
        have hnotS : (⟨x.1 - q, by omega⟩ : Fin q) ∉ S := fun hm => hi (hxi ▸ hm)
        have hmem : (⟨x.1 - q, by omega⟩ : Fin q) ∈ insert i S := by
          rw [hxi]; exact Finset.mem_insert_self i S
        have hx_eq : x = ⟨i.1 + q, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hsub_i : (⟨i.1 + q - q, by omega⟩ : Fin q) = i := Fin.ext (by dsimp only; omega)
        simp only [hx_eq, hsub_i, Finset.mem_insert_self, hi, ↓reduceIte, Equiv.swap_apply_right]
        omega
      · have hval : x.1 - q ≠ i.1 := fun h => hxi (Fin.ext h)
        have hne1 : x ≠ ⟨i.1, by omega⟩ := fun h => by
          have hv : x.1 = i.1 := congrArg Fin.val h; omega
        have hne2 : x ≠ ⟨i.1 + q, by omega⟩ := fun h => by
          have hv : x.1 = i.1 + q := congrArg Fin.val h; omega
        have hmem : (⟨x.1 - q, by omega⟩ : Fin q) ∈ insert i S ↔ (⟨x.1 - q, by omega⟩ : Fin q) ∈ S := by
          simp [hxi]
        by_cases hS : (⟨x.1 - q, by omega⟩ : Fin q) ∈ S
        · have hne1' : (⟨x.1 - q, by omega⟩ : Fin m) ≠ ⟨i.1, by omega⟩ := fun h => by
            have hv : x.1 - q = i.1 := congrArg Fin.val h; omega
          have hne2' : (⟨x.1 - q, by omega⟩ : Fin m) ≠ ⟨i.1 + q, by omega⟩ := fun h => by
            have hv : x.1 - q = i.1 + q := congrArg Fin.val h; omega
          simp [hS, hmem.mpr hS, Equiv.swap_apply_of_ne_of_ne hne1' hne2']
        · simp [hS, mt hmem.mp hS, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · rw [antiInv_apply_ge h2q (insert i S) (by omega), antiInv_apply_ge h2q S (by omega)]
      have hne1 : x ≠ ⟨i.1, by omega⟩ := fun h => by
        have hv : x.1 = i.1 := congrArg Fin.val h; omega
      have hne2 : x ≠ ⟨i.1 + q, by omega⟩ := fun h => by
        have hv : x.1 = i.1 + q := congrArg Fin.val h; omega
      simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Direct orbit characterization of `P = antiInv h2q S * stdCycle m hm`:
starting at `0`, every vertex `k : Fin m` is visited by a single walk traversing
each half-circle interval with parity-alternating jumps across `S`. -/
theorem antipodal_chord_sameCycle {m q : ℕ} (hm : 0 < m) (h2q : 2 * q ≤ m)
    (S : Finset (Fin q)) (hSeven : Even S.card) :
    ∀ x y : Fin m, (antiInv h2q S * stdCycle m hm).SameCycle x y := by
  set P := antiInv h2q S * stdCycle m hm
  have hstep : ∀ (a : ℕ) (ha : a + 1 < m),
      P ⟨a, by omega⟩ = antiInv h2q S ⟨a + 1, ha⟩ := by
    intro a ha
    simp only [P, Equiv.Perm.mul_apply, stdCycle, Equiv.coe_fn_mk, Nat.mod_eq_of_lt ha]
  have hwrap : P ⟨m - 1, by omega⟩ = antiInv h2q S ⟨0, hm⟩ := by
    simp only [P, Equiv.Perm.mul_apply, stdCycle, Equiv.coe_fn_mk]
    have heq : (m - 1 + 1) % m = 0 := by rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    simp only [heq]
  -- Handle `q = 0` separately (then `S = ∅`, `P = stdCycle m hm`)
  by_cases hq0 : q = 0
  · subst hq0
    have hSe : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hSe
    have hP : P = stdCycle m hm := by
      simp only [P, antiInv_empty h2q, one_mul]
    rw [hP]
    have hpow0 : ∀ k : ℕ, (hk : k < m) → ((stdCycle m hm) ^ k) ⟨0, hm⟩ = ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
        apply Fin.ext; simp [stdCycle, Nat.mod_eq_of_lt hk]
    intro x y
    have hx : (stdCycle m hm).SameCycle ⟨0, hm⟩ x :=
      ⟨x.1, by simpa only [zpow_natCast] using hpow0 x.1 x.2⟩
    have hy : (stdCycle m hm).SameCycle ⟨0, hm⟩ y :=
      ⟨y.1, by simpa only [zpow_natCast] using hpow0 y.1 y.2⟩
    exact hx.symm.trans hy
  have hq : 0 < q := Nat.pos_of_ne_zero hq0
  -- Count of `i ∈ S` with `i.1 ≤ j`
  let cnt (j : ℕ) : ℕ := (S.filter (fun i => i.1 ≤ j)).card
  have hcnt_zero : cnt 0 = if (⟨0, hq⟩ : Fin q) ∈ S then 1 else 0 := by
    unfold cnt
    split_ifs with hS
    · have hset : S.filter (fun i => i.1 ≤ 0) = {⟨0, hq⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨_, hi⟩; omega
        · intro hi; exact ⟨(Fin.ext hi : i = ⟨0, hq⟩) ▸ hS, by omega⟩
      rw [hset, Finset.card_singleton]
    · have hset : S.filter (fun i => i.1 ≤ 0) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.not_mem_empty, iff_false, not_and]
        intro hiS hi; exact hS ((Fin.ext (by dsimp only; omega) : (⟨0, hq⟩ : Fin q) = i) ▸ hiS)
      rw [hset, Finset.card_empty]
  have hcnt_step : ∀ (j : ℕ) (hj : j + 1 < q),
      cnt (j + 1) = cnt j + (if (⟨j + 1, hj⟩ : Fin q) ∈ S then 1 else 0) := by
    intro j hj
    unfold cnt
    split_ifs with hS
    · have hset : S.filter (fun i => i.1 ≤ j + 1) = insert ⟨j + 1, hj⟩ (S.filter (fun i => i.1 ≤ j)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hiS, hle⟩
          by_cases he : i.1 = j + 1
          · left; exact he
          · right; exact ⟨hiS, by omega⟩
        · rintro (he | ⟨hiS, hle⟩)
          · exact ⟨(Fin.ext he : i = ⟨j + 1, hj⟩) ▸ hS, by omega⟩
          · exact ⟨hiS, by omega⟩
      have hnot : (⟨j + 1, hj⟩ : Fin q) ∉ S.filter (fun i => i.1 ≤ j) := by simp
      rw [hset, Finset.card_insert_of_not_mem hnot]
    · have hset : S.filter (fun i => i.1 ≤ j + 1) = S.filter (fun i => i.1 ≤ j) := by
        ext i; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hiS, hle⟩
          refine ⟨hiS, ?_⟩
          by_contra hgt
          have he : i = ⟨j + 1, hj⟩ := Fin.ext (by dsimp only; omega)
          exact hS (he ▸ hiS)
        · rintro ⟨hiS, hle⟩; exact ⟨hiS, by omega⟩
      rw [hset, add_zero]
  have hcnt_last : cnt (q - 1) = S.card := by
    unfold cnt; congr 1; ext i
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _; have := i.2; omega
  -- State on strand `p % 2 ∈ {0, 1}` at index `j < q`
  let node (p j : ℕ) (hj : j < q) : Fin m :=
    if p % 2 = 0 then ⟨j, by omega⟩ else ⟨j + q, by omega⟩
  have hnode_step : ∀ (j : ℕ) (hj : j + 1 < q) (p : ℕ),
      P (node p j (by omega)) = node (p + if (⟨j + 1, hj⟩ : Fin q) ∈ S then 1 else 0) (j + 1) hj := by
    intro j hj p
    by_cases hp : p % 2 = 0
    · simp only [node, hp, ↓reduceIte]
      rw [hstep j (by omega), antiInv_apply_lt h2q S hj]
      by_cases hS : (⟨j + 1, hj⟩ : Fin q) ∈ S
      · have hp1 : (p + 1) % 2 ≠ 0 := by omega
        simp [hS, hp1]
      · simp [hS, hp]
    · simp only [node, hp, ↓reduceIte]
      rw [hstep (j + q) (by omega), antiInv_apply_mid h2q S (by dsimp only; omega) (by dsimp only; omega)]
      have hsub_eq : (⟨j + q + 1 - q, by omega⟩ : Fin q) = ⟨j + 1, hj⟩ := by
        apply Fin.ext; dsimp only; omega
      simp only [hsub_eq]
      by_cases hS : (⟨j + 1, hj⟩ : Fin q) ∈ S
      · have hp1 : (p + 1) % 2 = 0 := by omega
        simp only [hS, ↓reduceIte, hp1]
        apply Fin.ext; dsimp only; omega
      · simp only [hS, ↓reduceIte, hp, add_zero]
        apply Fin.ext; dsimp only; omega
  have hreach_strand : ∀ (j : ℕ) (hj : j < q) (p : ℕ),
      P.SameCycle (node (p + cnt 0) 0 hq) (node (p + cnt j) j hj) := by
    intro j
    induction j with
    | zero => intro _ _; exact Equiv.Perm.SameCycle.refl _ _
    | succ j ih =>
      intro hj p
      refine (ih (by omega) p).trans ⟨1, ?_⟩
      simp only [zpow_one, hnode_step j hj (p + cnt j), hcnt_step j hj, add_assoc]
  have htail_walk : ∀ (k : ℕ) (hk : 2 * q + k ≤ m),
      P.SameCycle ⟨2 * q - 1, by omega⟩ ⟨2 * q - 1 + k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Equiv.Perm.SameCycle.refl _ _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans ⟨1, ?_⟩
      simp only [zpow_one]
      rw [hstep (2 * q - 1 + k) (by omega), antiInv_apply_ge h2q S (by dsimp only; omega)]
      apply Fin.ext; dsimp only; omega
  have h0_to_strand : P.SameCycle ⟨m - 1, by omega⟩ (node (cnt 0) 0 hq) := by
    refine ⟨1, ?_⟩
    simp only [zpow_one, hwrap, antiInv_apply_lt h2q S (show (⟨0, hm⟩ : Fin m).1 < q from hq), hcnt_zero, node]
    by_cases hS0 : (⟨0, hq⟩ : Fin q) ∈ S
    · simp only [hS0, ↓reduceIte, show (1 : ℕ) % 2 ≠ 0 by omega]
    · simp only [hS0, ↓reduceIte, show (0 : ℕ) % 2 = 0 by omega]
  have h0_end_to_1 : P.SameCycle (node 0 (q - 1) (by omega)) (node (1 + cnt 0) 0 hq) := by
    refine ⟨1, ?_⟩
    simp only [zpow_one, node, show (0 : ℕ) % 2 = 0 by omega, ↓reduceIte]
    rw [hstep (q - 1) (by omega),
        antiInv_apply_mid h2q S (by dsimp only; omega) (by dsimp only; omega)]
    have hsub0 : (⟨q - 1 + 1 - q, by omega⟩ : Fin q) = ⟨0, hq⟩ := by
      apply Fin.ext; dsimp only; omega
    simp only [hsub0, hcnt_zero]
    by_cases hS0 : (⟨0, hq⟩ : Fin q) ∈ S
    · simp only [hS0, ↓reduceIte, show (1 + 1) % 2 = 0 by omega]
      apply Fin.ext; dsimp only; omega
    · simp only [hS0, ↓reduceIte, show (1 + 0) % 2 ≠ 0 by omega]
      apply Fin.ext; dsimp only; omega
  have hpar_eq : ∀ p j hj, node (p + S.card) j hj = node p j hj := by
    intro p j hj
    rcases hSeven with ⟨t, ht⟩
    have hm2 : (p + S.card) % 2 = p % 2 := by rw [ht]; omega
    simp only [node, hm2]
  have hall_from_base : ∀ x : Fin m, P.SameCycle (node (cnt 0) 0 hq) x := by
    have h0_end : P.SameCycle (node (cnt 0) 0 hq) (node 0 (q - 1) (by omega)) := by
      have h := hreach_strand (q - 1) (by omega) 0
      simp only [zero_add, hcnt_last] at h
      have heq_end : node S.card (q - 1) (by omega) = node 0 (q - 1) (by omega) := by
        simpa only [zero_add] using hpar_eq 0 (q - 1) (by omega)
      rw [heq_end] at h; exact h
    have h1_start : P.SameCycle (node (cnt 0) 0 hq) (node (1 + cnt 0) 0 hq) :=
      h0_end.trans h0_end_to_1
    have hbase : ∀ (j : ℕ) (hj : j < q) (p : ℕ),
        P.SameCycle (node (cnt 0) 0 hq) (node p j hj) := by
      intro j hj p
      by_cases hpar : (p + cnt j) % 2 = 0
      · have h := hreach_strand j hj 0
        have h0eq : node (0 + cnt 0) 0 hq = node (cnt 0) 0 hq := by simp
        have hpeq : node (0 + cnt j) j hj = node p j hj := by
          simp only [node, zero_add, show cnt j % 2 = p % 2 by omega]
        rw [h0eq, hpeq] at h; exact h
      · have h := h1_start.trans (hreach_strand j hj 1)
        have hpeq : node (1 + cnt j) j hj = node p j hj := by
          simp only [node, show (1 + cnt j) % 2 = p % 2 by omega]
        rw [hpeq] at h; exact h
    intro x
    by_cases h1 : x.1 < q
    · simpa [node] using hbase x.1 h1 0
    · by_cases h2 : x.1 < 2 * q
      · have hx : x = node 1 (x.1 - q) (by omega) := by
          simp only [node, show (1 : ℕ) % 2 ≠ 0 by omega, ↓reduceIte]
          apply Fin.ext; dsimp only; omega
        rw [hx]; exact hbase (x.1 - q) (by omega) 1
      · have htail_start : P.SameCycle (node (cnt 0) 0 hq) ⟨2 * q - 1, by omega⟩ := by
          have heq : node 1 (q - 1) (by omega) = ⟨2 * q - 1, by omega⟩ := by
            simp only [node, show (1 : ℕ) % 2 ≠ 0 by omega, ↓reduceIte]
            apply Fin.ext; dsimp only; omega
          rw [← heq]; exact hbase (q - 1) (by omega) 1
        have ht := htail_walk (x.1 - (2 * q - 1)) (by omega)
        have hxeq : (⟨2 * q - 1 + (x.1 - (2 * q - 1)), by omega⟩ : Fin m) = x := by
          apply Fin.ext; dsimp only; omega
        rw [← hxeq]; exact htail_start.trans ht
  intro x y
  exact (hall_from_base x).symm.trans (hall_from_base y)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.Antipodal
