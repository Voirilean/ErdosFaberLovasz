import Mathlib

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Tillson

/-- Rotation permutation `r ↦ (r + p) % n` on `Fin n`. -/
def rotPerm (n : ℕ) (p : ℕ) : Equiv.Perm (Fin n) where
  toFun r := ⟨(r.1 + p) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 r))⟩
  invFun r := ⟨(r.1 + (n - p % n)) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 r))⟩
  left_inv r := by
    ext
    dsimp only
    have hr := r.2
    have hn : 0 < n := by omega
    have hp : p % n < n := Nat.mod_lt p hn
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod]
    have h1 : r.1 + p + (n - p % n) = r.1 + (p - p % n) + n := by
      have : p % n ≤ p := Nat.mod_le p n
      omega
    have hdiv : n ∣ p - p % n := by
      refine ⟨p / n, ?_⟩
      have := Nat.div_add_mod p n
      omega
    rcases hdiv with ⟨q, hq⟩
    rw [Nat.add_mod_mod, h1, hq]
    have h2 : r.1 + n * q + n = r.1 + n * (q + 1) := by ring
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  right_inv r := by
    ext
    dsimp only
    have hr := r.2
    have hn : 0 < n := by omega
    have hp : p % n < n := Nat.mod_lt p hn
    rw [Nat.mod_add_mod]
    have h1 : r.1 + (n - p % n) + p = r.1 + (p - p % n) + n := by
      have : p % n ≤ p := Nat.mod_le p n
      omega
    have hdiv : n ∣ p - p % n := by
      refine ⟨p / n, ?_⟩
      have := Nat.div_add_mod p n
      omega
    rcases hdiv with ⟨q, hq⟩
    rw [h1, hq]
    have h2 : r.1 + n * q + n = r.1 + n * (q + 1) := by ring
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- Base zig-zag cycle on `Fin (4 * k + 3)` with `0 ↦ 4k + 2` (`∞`). -/
def zigZag4k3 (k : ℕ) (j : Fin (4 * k + 3)) : Fin (4 * k + 3) :=
  if h0 : j.1 = 0 then ⟨4 * k + 2, by omega⟩
  else if heven : j.1 % 2 = 0 then ⟨j.1 / 2, by omega⟩
  else if h1 : j.1 = 1 then ⟨0, by omega⟩
  else ⟨4 * k + 2 - (j.1 - 1) / 2, by omega⟩

/-- Explicit inverse of `zigZag4k3 k`. -/
def zigZag4k3Inv (k : ℕ) (v : Fin (4 * k + 3)) : Fin (4 * k + 3) :=
  if hinf : v.1 = 4 * k + 2 then ⟨0, by omega⟩
  else if h0 : v.1 = 0 then ⟨1, by omega⟩
  else if hle : v.1 ≤ 2 * k + 1 then ⟨2 * v.1, by omega⟩
  else ⟨2 * (4 * k + 2 - v.1) + 1, by omega⟩

/-- `zigZag4k3 k` as a permutation of `Fin (4 * k + 3)`. -/
def zigZag4k3Perm (k : ℕ) : Equiv.Perm (Fin (4 * k + 3)) where
  toFun := zigZag4k3 k
  invFun := zigZag4k3Inv k
  left_inv j := by
    rcases j with ⟨j, hj⟩
    ext
    simp only [zigZag4k3, zigZag4k3Inv]
    by_cases h0 : j = 0
    · simp [h0]
    · by_cases heven : j % 2 = 0
      · have h1 : j / 2 ≠ 4 * k + 2 := by omega
        have h2 : j / 2 ≠ 0 := by omega
        have h3 : j / 2 ≤ 2 * k + 1 := by omega
        simp [h0, heven, h1, h2, h3]
        omega
      · by_cases h1 : j = 1
        · simp [h0, heven, h1]
        · have ha : 4 * k + 2 - (j - 1) / 2 ≠ 4 * k + 2 := by omega
          have hb : 4 * k + 2 - (j - 1) / 2 ≠ 0 := by omega
          have hc : ¬ 4 * k + 2 - (j - 1) / 2 ≤ 2 * k + 1 := by omega
          simp [h0, heven, h1, ha, hb, hc]
          omega
  right_inv v := by
    rcases v with ⟨v, hv⟩
    ext
    simp only [zigZag4k3, zigZag4k3Inv]
    by_cases hinf : v = 4 * k + 2
    · simp [hinf]
    · by_cases h0 : v = 0
      · simp [hinf, h0]
      · by_cases hle : v ≤ 2 * k + 1
        · have ha : 2 * v ≠ 0 := by omega
          have hb : (2 * v) % 2 = 0 := by omega
          simp [hinf, h0, hle, ha, hb]
        · have ha : 2 * (4 * k + 2 - v) + 1 ≠ 0 := by omega
          have hb : ¬ (2 * (4 * k + 2 - v) + 1) % 2 = 0 := by omega
          have hc : 2 * (4 * k + 2 - v) + 1 ≠ 1 := by omega
          simp [hinf, h0, hle, ha, hb, hc]
          omega

/-- Cyclic shift on `{0, ..., 4k+1}` fixing `4k+2`. -/
def shiftFin4k3 (k : ℕ) (i : Fin (4 * k + 2)) : Equiv.Perm (Fin (4 * k + 3)) where
  toFun v :=
    if hv : v.1 = 4 * k + 2 then ⟨4 * k + 2, by omega⟩
    else ⟨(v.1 + i.1) % (4 * k + 2), by have := Nat.mod_lt (v.1 + i.1) (show 0 < 4 * k + 2 by omega); omega⟩
  invFun v :=
    if hv : v.1 = 4 * k + 2 then ⟨4 * k + 2, by omega⟩
    else ⟨(v.1 + (4 * k + 2 - i.1)) % (4 * k + 2), by have := Nat.mod_lt (v.1 + (4 * k + 2 - i.1)) (show 0 < 4 * k + 2 by omega); omega⟩
  left_inv v := by
    rcases v with ⟨v, hv⟩
    ext
    by_cases hinf : v = 4 * k + 2
    · simp [hinf]
    · have hm : (v + i.1) % (4 * k + 2) < 4 * k + 2 := Nat.mod_lt _ (by omega)
      have hne : (v + i.1) % (4 * k + 2) ≠ 4 * k + 2 := by omega
      simp only [hinf, hne, ↓reduceDIte]
      rw [Nat.mod_add_mod]
      have hsum : v + i.1 + (4 * k + 2 - i.1) = v + (4 * k + 2) := by have := i.2; omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  right_inv v := by
    rcases v with ⟨v, hv⟩
    ext
    by_cases hinf : v = 4 * k + 2
    · simp [hinf]
    · have hm : (v + (4 * k + 2 - i.1)) % (4 * k + 2) < 4 * k + 2 := Nat.mod_lt _ (by omega)
      have hne : (v + (4 * k + 2 - i.1)) % (4 * k + 2) ≠ 4 * k + 2 := by omega
      simp only [hinf, hne, ↓reduceDIte]
      rw [Nat.mod_add_mod]
      have hsum : v + (4 * k + 2 - i.1) + i.1 = v + (4 * k + 2) := by have := i.2; omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Cut position `p(i)` for cycle `i` in Tillson's `4k + 3` construction. -/
def cutPos4k3 (k : ℕ) (i : Fin (4 * k + 2)) : ℕ :=
  if i.1 = 0 then 1
  else if i.1 = k + 1 then 4 * k + 2
  else if i.1 = 2 * k + 2 then 3
  else if i.1 = 3 * k + 2 then 4 * k
  else 2 * k

/-- The `i`-th Hamiltonian path (`i < 4k + 2`) in Tillson's `4k + 3` construction. -/
def path4k3 (k : ℕ) (i : Fin (4 * k + 2)) : Equiv.Perm (Fin (4 * k + 3)) :=
  (rotPerm (4 * k + 3) (cutPos4k3 k i)).trans ((zigZag4k3Perm k).trans (shiftFin4k3 k i))

/-- 4-segment splice permutation `[0..a] ++ [c+1..m-1] ++ [b+1..c] ++ [a+1..b]` on `Fin m`. -/
def splicePerm (m a b c : ℕ) (hab : a < b) (hbc : b < c) (hcm : c + 1 < m) : Equiv.Perm (Fin m) where
  toFun r :=
    if h1 : r.1 ≤ a then ⟨r.1, by omega⟩
    else if h2 : r.1 ≤ a + (m - 1 - c) then ⟨c + (r.1 - a), by omega⟩
    else if h3 : r.1 ≤ a + (m - 1 - c) + (c - b) then ⟨b + (r.1 - a - (m - 1 - c)), by omega⟩
    else ⟨a + (r.1 - a - (m - 1 - c) - (c - b)), by omega⟩
  invFun x :=
    if h1 : x.1 ≤ a then ⟨x.1, by omega⟩
    else if h2 : x.1 ≤ b then ⟨a + (m - 1 - c) + (c - b) + (x.1 - a), by omega⟩
    else if h3 : x.1 ≤ c then ⟨a + (m - 1 - c) + (x.1 - b), by omega⟩
    else ⟨a + (x.1 - c), by omega⟩
  left_inv r := by
    rcases r with ⟨r, hr⟩
    ext
    dsimp only
    by_cases h1 : r ≤ a
    · simp [h1]
    · by_cases h2 : r ≤ a + (m - 1 - c)
      · have ha : ¬ c + (r - a) ≤ a := by omega
        have hb : ¬ c + (r - a) ≤ b := by omega
        have hc : ¬ c + (r - a) ≤ c := by omega
        simp [h1, h2, ha, hb, hc]; omega
      · by_cases h3 : r ≤ a + (m - 1 - c) + (c - b)
        · have ha : ¬ b + (r - a - (m - 1 - c)) ≤ a := by omega
          have hb : ¬ b + (r - a - (m - 1 - c)) ≤ b := by omega
          have hc : b + (r - a - (m - 1 - c)) ≤ c := by omega
          simp [h1, h2, h3, ha, hb, hc]; omega
        · have ha : ¬ a + (r - a - (m - 1 - c) - (c - b)) ≤ a := by omega
          have hb : a + (r - a - (m - 1 - c) - (c - b)) ≤ b := by omega
          simp [h1, h2, h3, ha, hb]; omega
  right_inv x := by
    rcases x with ⟨x, hx⟩
    ext
    dsimp only
    by_cases h1 : x ≤ a
    · simp [h1]
    · by_cases h2 : x ≤ b
      · have ha : ¬ a + (m - 1 - c) + (c - b) + (x - a) ≤ a := by omega
        have hb : ¬ a + (m - 1 - c) + (c - b) + (x - a) ≤ a + (m - 1 - c) := by omega
        have hc : ¬ a + (m - 1 - c) + (c - b) + (x - a) ≤ a + (m - 1 - c) + (c - b) := by omega
        simp [h1, h2, ha, hb, hc]; omega
      · by_cases h3 : x ≤ c
        · have ha : ¬ a + (m - 1 - c) + (x - b) ≤ a := by omega
          have hb : ¬ a + (m - 1 - c) + (x - b) ≤ a + (m - 1 - c) := by omega
          have hc : a + (m - 1 - c) + (x - b) ≤ a + (m - 1 - c) + (c - b) := by omega
          simp [h1, h2, h3, ha, hb, hc]; omega
        · have ha : ¬ a + (x - c) ≤ a := by omega
          have hb : a + (x - c) ≤ a + (m - 1 - c) := by omega
          simp [h1, h2, h3, ha, hb]; omega

/-- `2k - 1` is coprime to `4k + 2` for `k ≥ 1`. -/
lemma coprime_step_4k2 (k : ℕ) (hk : 1 ≤ k) : Nat.Coprime (2 * k - 1) (4 * k + 2) := by
  have h1 : 4 * k + 2 = 2 * (2 * k - 1) + 4 := by omega
  rw [Nat.coprime_comm, h1, Nat.coprime_mul_right_add_left]
  have hodd : Nat.Coprime (2 * k - 1) 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  rw [Nat.coprime_comm]
  have : (4 : ℕ) = 2 * 2 := rfl
  rw [this]
  exact hodd.mul_right hodd

/-- Multiplication by `2k - 1` modulo `4k + 2` as a permutation of `Fin (4 * k + 2)`. -/
noncomputable def mulStepPerm (k : ℕ) (hk : 1 ≤ k) : Equiv.Perm (Fin (4 * k + 2)) :=
  Equiv.ofBijective
    (fun r : Fin (4 * k + 2) => ⟨(r.1 * (2 * k - 1)) % (4 * k + 2), Nat.mod_lt _ (by omega)⟩)
    (Finite.injective_iff_bijective.mp fun r1 r2 h => by
      have hval : (r1.1 * (2 * k - 1)) % (4 * k + 2) = (r2.1 * (2 * k - 1)) % (4 * k + 2) :=
        congrArg Fin.val h
      have hcop := coprime_step_4k2 k hk
      ext
      wlog hle : r1.1 ≤ r2.1 generalizing r1 r2
      · exact (this r2 r1 h.symm hval.symm (by omega)).symm
      have hdvd : 4 * k + 2 ∣ (r2.1 - r1.1) * (2 * k - 1) := by
        rw [Nat.sub_mul]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right _ hle)).mp hval
      have hdvd2 : 4 * k + 2 ∣ r2.1 - r1.1 :=
        (Nat.coprime_comm.mp hcop).dvd_of_dvd_mul_right hdvd
      rcases hdvd2 with ⟨t, ht⟩
      have hr1 := r1.2; have hr2 := r2.2
      rcases t with _ | t
      · omega
      · have : (4 * k + 2) * 1 ≤ (4 * k + 2) * (t + 1) := Nat.mul_le_mul_left _ (by omega)
        omega)

/-- Splice cut indices `(a, b, c)` depending on `(k - 1) % 4`. -/
def spliceA (k : ℕ) : ℕ :=
  let t := (k - 1) / 4
  match (k - 1) % 4 with
  | 0 => 2 * t
  | 1 => 6 * t + 3
  | 2 => 6 * t + 4
  | _ => 2 * t + 1

def spliceC (k : ℕ) : ℕ :=
  let t := (k - 1) / 4
  match (k - 1) % 4 with
  | 0 => 14 * t + 4
  | 1 => 10 * t + 5
  | 2 => 10 * t + 8
  | _ => 14 * t + 15

lemma splice_bounds (k : ℕ) (hk : 1 ≤ k) :
    spliceA k < 2 * k ∧ 2 * k < spliceC k ∧ spliceC k + 1 < 4 * k + 2 := by
  dsimp only [spliceA, spliceC]
  have hrem : (k - 1) % 4 = 0 ∨ (k - 1) % 4 = 1 ∨ (k - 1) % 4 = 2 ∨ (k - 1) % 4 = 3 := by omega
  rcases hrem with h | h | h | h <;> rw [h] <;> dsimp only <;> omega

/-- Prepend `4k + 2` (`∞`) at position `0` to a permutation of `Fin (4 * k + 2)`. -/
def prependInf (m : ℕ) (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun r :=
    if h0 : r.1 = 0 then ⟨m, by omega⟩
    else ⟨(σ ⟨r.1 - 1, by omega⟩).1, by have := (σ ⟨r.1 - 1, by omega⟩).2; omega⟩
  invFun v :=
    if hinf : v.1 = m then ⟨0, by omega⟩
    else ⟨(σ.symm ⟨v.1, by omega⟩).1 + 1, by have := (σ.symm ⟨v.1, by omega⟩).2; omega⟩
  left_inv r := by
    rcases r with ⟨r, hr⟩
    ext
    by_cases h0 : r = 0
    · simp [h0]
    · have hne : (σ ⟨r - 1, by omega⟩).1 ≠ m := by have := (σ ⟨r - 1, by omega⟩).2; omega
      simp only [h0, hne, ↓reduceDIte]
      have hinv : σ.symm ⟨(σ ⟨r - 1, by omega⟩).1, by have := (σ ⟨r - 1, by omega⟩).2; omega⟩ = ⟨r - 1, by omega⟩ := by
        convert σ.symm_apply_apply ⟨r - 1, by omega⟩
      rw [hinv]
      dsimp only
      omega
  right_inv v := by
    rcases v with ⟨v, hv⟩
    ext
    by_cases hinf : v = m
    · simp [hinf]
    · have hne : (σ.symm ⟨v, by omega⟩).1 + 1 ≠ 0 := by omega
      simp only [hinf, hne, ↓reduceDIte]
      have happ : σ ⟨(σ.symm ⟨v, by omega⟩).1 + 1 - 1, by have := (σ.symm ⟨v, by omega⟩).2; omega⟩ = ⟨v, by omega⟩ := by
        convert σ.apply_symm_apply ⟨v, by omega⟩
      rw [happ]

/-- The final `(4k + 2)`-th Hamiltonian path in Tillson's `4k + 3` construction. -/
noncomputable def path4k3Last (k : ℕ) (hk : 1 ≤ k) : Equiv.Perm (Fin (4 * k + 3)) :=
  let hb := splice_bounds k hk
  prependInf (4 * k + 2)
    ((splicePerm (4 * k + 2) (spliceA k) (2 * k) (spliceC k) hb.1 hb.2.1 hb.2.2).trans
      (mulStepPerm k hk))

/-- Key modular arithmetic identities for the 4 cut points under `r ↦ (r * (2k - 1)) % (4k + 2)`. -/
lemma mulStep_cut_b (k : ℕ) (hk : 1 ≤ k) :
    (2 * k * (2 * k - 1)) % (4 * k + 2) = 2 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h : 2 * (k' + 1) * (2 * (k' + 1) - 1) = 2 + (4 * (k' + 1) + 2) * k' := by
    have : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
    rw [this]; ring
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma mulStep_cut_end (k : ℕ) (hk : 1 ≤ k) :
    ((4 * k + 1) * (2 * k - 1)) % (4 * k + 2) = 2 * k + 3 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h : (4 * (k' + 1) + 1) * (2 * (k' + 1) - 1) = (2 * (k' + 1) + 3) + (4 * (k' + 1) + 2) * (2 * k') := by
    have : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
    rw [this]; ring
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma mulStep_cut_ac (k : ℕ) (hk : 1 ≤ k) :
    ((spliceA k * (2 * k - 1)) % (4 * k + 2) = (3 * k + 3) % (4 * k + 2) ∧
     (spliceC k * (2 * k - 1)) % (4 * k + 2) = k + 3) ∨
    ((spliceA k * (2 * k - 1)) % (4 * k + 2) = k + 3 ∧
     (spliceC k * (2 * k - 1)) % (4 * k + 2) = (3 * k + 3) % (4 * k + 2)) := by
  let t := (k - 1) / 4
  have hrem : (k - 1) % 4 = 0 ∨ (k - 1) % 4 = 1 ∨ (k - 1) % 4 = 2 ∨ (k - 1) % 4 = 3 := by omega
  rcases hrem with hr | hr | hr | hr
  · left
    have hk_eq : k = 4 * t + 1 := by omega
    have ha : spliceA k = 2 * t := by dsimp only [spliceA]; rw [hr]
    have hc : spliceC k = 14 * t + 4 := by dsimp only [spliceC]; rw [hr]
    rw [ha, hc, hk_eq]
    have hs : 2 * (4 * t + 1) - 1 = 8 * t + 1 := by omega
    rw [hs]
    constructor
    · rcases t with _ | t
      · decide
      · have h1 : 2 * (t + 1) * (8 * (t + 1) + 1) =
            (3 * (4 * (t + 1) + 1) + 3) + (4 * (4 * (t + 1) + 1) + 2) * t := by ring
        rw [h1, Nat.add_mul_mod_self_left]
    · have h2 : (14 * t + 4) * (8 * t + 1) =
          (4 * t + 1 + 3) + (4 * (4 * t + 1) + 2) * (7 * t) := by ring
      rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · left
    have hk_eq : k = 4 * t + 2 := by omega
    have ha : spliceA k = 6 * t + 3 := by dsimp only [spliceA]; rw [hr]
    have hc : spliceC k = 10 * t + 5 := by dsimp only [spliceC]; rw [hr]
    rw [ha, hc, hk_eq]
    have hs : 2 * (4 * t + 2) - 1 = 8 * t + 3 := by omega
    rw [hs]
    constructor
    · have h1 : (6 * t + 3) * (8 * t + 3) =
          (3 * (4 * t + 2) + 3) + (4 * (4 * t + 2) + 2) * (3 * t) := by ring
      rw [h1, Nat.add_mul_mod_self_left]
    · have h2 : (10 * t + 5) * (8 * t + 3) =
          (4 * t + 2 + 3) + (4 * (4 * t + 2) + 2) * (5 * t + 1) := by ring
      rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · right
    have hk_eq : k = 4 * t + 3 := by omega
    have ha : spliceA k = 6 * t + 4 := by dsimp only [spliceA]; rw [hr]
    have hc : spliceC k = 10 * t + 8 := by dsimp only [spliceC]; rw [hr]
    rw [ha, hc, hk_eq]
    have hs : 2 * (4 * t + 3) - 1 = 8 * t + 5 := by omega
    rw [hs]
    constructor
    · have h1 : (6 * t + 4) * (8 * t + 5) =
          (4 * t + 3 + 3) + (4 * (4 * t + 3) + 2) * (3 * t + 1) := by ring
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have h2 : (10 * t + 8) * (8 * t + 5) =
          (3 * (4 * t + 3) + 3) + (4 * (4 * t + 3) + 2) * (5 * t + 2) := by ring
      rw [h2, Nat.add_mul_mod_self_left]
  · right
    have hk_eq : k = 4 * t + 4 := by omega
    have ha : spliceA k = 2 * t + 1 := by dsimp only [spliceA]; rw [hr]
    have hc : spliceC k = 14 * t + 15 := by dsimp only [spliceC]; rw [hr]
    rw [ha, hc, hk_eq]
    have hs : 2 * (4 * t + 4) - 1 = 8 * t + 7 := by omega
    rw [hs]
    constructor
    · have h1 : (2 * t + 1) * (8 * t + 7) =
          (4 * t + 4 + 3) + (4 * (4 * t + 4) + 2) * t := by ring
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have h2 : (14 * t + 15) * (8 * t + 7) =
          (3 * (4 * t + 4) + 3) + (4 * (4 * t + 4) + 2) * (7 * t + 5) := by ring
      rw [h2, Nat.add_mul_mod_self_left]

/-- Full cycle `cyc4k3 k i` before cutting at `cutPos4k3 k i`. -/
def cyc4k3 (k : ℕ) (i : Fin (4 * k + 2)) : Equiv.Perm (Fin (4 * k + 3)) :=
  (zigZag4k3Perm k).trans (shiftFin4k3 k i)

/-- Every directed edge `(x, y)` (`x ≠ y`) in `Fin (4 * k + 3)` occurs consecutively
in some full cycle `cyc4k3 k i`. -/
lemma exists_cyc4k3_edge (k : ℕ) (hk : 1 ≤ k) (x y : Fin (4 * k + 3)) (hxy : x ≠ y) :
    ∃ i : Fin (4 * k + 2), ∃ j : Fin (4 * k + 3),
      cyc4k3 k i j = x ∧
      cyc4k3 k i ⟨(j.1 + 1) % (4 * k + 3), Nat.mod_lt _ (by omega)⟩ = y := by
  have hne : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
  by_cases hxinf : x.1 = 4 * k + 2
  · have hy : y.1 < 4 * k + 2 := by have := y.2; omega
    refine ⟨⟨y.1, hy⟩, ⟨0, by omega⟩, ?_, ?_⟩
    · ext; simp [cyc4k3, zigZag4k3Perm, zigZag4k3, shiftFin4k3, hxinf]
    · ext
      have h1 : (0 + 1) % (4 * k + 3) = 1 := Nat.mod_eq_of_lt (by omega)
      simp [cyc4k3, zigZag4k3Perm, zigZag4k3, shiftFin4k3, h1, Nat.mod_eq_of_lt hy]
  · by_cases hyinf : y.1 = 4 * k + 2
    · have hx : x.1 < 4 * k + 2 := by have := x.2; omega
      let i : Fin (4 * k + 2) := ⟨(x.1 + 2 * k + 1) % (4 * k + 2), Nat.mod_lt _ (by omega)⟩
      refine ⟨i, ⟨4 * k + 2, by omega⟩, ?_, ?_⟩
      · ext
        have h0 : ¬ (4 * k + 2 = 0) := by omega
        have hev : (4 * k + 2) % 2 = 0 := by omega
        have hdiv : (4 * k + 2) / 2 = 2 * k + 1 := by omega
        have hne2 : 2 * k + 1 ≠ 4 * k + 2 := by omega
        simp only [cyc4k3, Equiv.trans_apply, zigZag4k3Perm, Equiv.coe_fn_mk, zigZag4k3,
          h0, hev, ↓reduceDIte, hdiv, shiftFin4k3, hne2]
        dsimp only [i]
        rw [Nat.add_mod_mod]
        have hsum : 2 * k + 1 + (x.1 + 2 * k + 1) = x.1 + (4 * k + 2) := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      · ext
        have h0 : (4 * k + 2 + 1) % (4 * k + 3) = 0 := by
          rw [show 4 * k + 2 + 1 = 4 * k + 3 by omega, Nat.mod_self]
        simp [cyc4k3, zigZag4k3Perm, zigZag4k3, shiftFin4k3, h0, hyinf]
    · have hx : x.1 < 4 * k + 2 := by have := x.2; omega
      have hy : y.1 < 4 * k + 2 := by have := y.2; omega
      let m := 4 * k + 2
      let d : ℕ := (y.1 + m - x.1) % m
      have hd_lt : d < m := Nat.mod_lt _ (by omega)
      have hd_pos : 0 < d := by
        dsimp only [d, m]
        by_contra h0
        have h0' : (y.1 + (4 * k + 2) - x.1) % (4 * k + 2) = 0 := by omega
        have hdvd : 4 * k + 2 ∣ y.1 + (4 * k + 2) - x.1 := Nat.dvd_of_mod_eq_zero h0'
        rcases hdvd with ⟨t, ht⟩
        rcases t with _ | _ | t
        · omega
        · omega
        · have : (4 * k + 2) * 2 ≤ (4 * k + 2) * (t + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
      have hxy_d : (x.1 + d) % m = y.1 := by
        dsimp only [d, m]
        rw [Nat.add_mod_mod]
        have hsum : x.1 + (y.1 + (4 * k + 2) - x.1) = y.1 + (4 * k + 2) := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
      by_cases hodd : d % 2 = 1
      · let t : ℕ := d / 2
        let j : ℕ := 2 * t + 1
        have hj : j + 1 < 4 * k + 3 := by dsimp only [j, t]; omega
        let w0 : Fin (4 * k + 3) := zigZag4k3 k ⟨j, by omega⟩
        let w1 : Fin (4 * k + 3) := zigZag4k3 k ⟨j + 1, hj⟩
        have hw0_lt : w0.1 < m := by
          dsimp only [w0, zigZag4k3, j, t, m]
          split_ifs <;> dsimp only at * <;> omega
        have hw1_lt : w1.1 < m := by
          dsimp only [w1, zigZag4k3, j, t, m]
          split_ifs <;> dsimp only at * <;> omega
        have hw1_val : w1.1 = t + 1 := by
          dsimp only [w1, zigZag4k3, j]
          have h0 : ¬ (2 * t + 1 + 1 = 0) := by omega
          have hev : (2 * t + 1 + 1) % 2 = 0 := by omega
          simp only [h0, hev, ↓reduceDIte]
          omega
        have hw0_diff : (w0.1 + d) % m = w1.1 := by
          rw [hw1_val]
          dsimp only [w0, zigZag4k3, j, m]
          have h0 : ¬ (2 * t + 1 = 0) := by omega
          have hev : ¬ ((2 * t + 1) % 2 = 0) := by omega
          simp only [h0, hev, ↓reduceDIte]
          by_cases h1 : 2 * t + 1 = 1
          · simp only [h1, ↓reduceDIte]
            have ht0 : t = 0 := by omega
            have hd1 : d = 1 := by dsimp only [t] at ht0; omega
            rw [Nat.zero_add, hd1, ht0, Nat.mod_eq_of_lt (by omega)]
          · simp only [h1, ↓reduceDIte]
            have hdiv : (2 * t + 1 - 1) / 2 = t := by omega
            rw [hdiv]
            have hsum : 4 * k + 2 - t + d = (t + 1) + (4 * k + 2) := by dsimp only [t]; omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by dsimp only [t]; omega)]
        let i : Fin (4 * k + 2) := ⟨(x.1 + m - w0.1) % m, Nat.mod_lt _ (by omega)⟩
        refine ⟨i, ⟨j, by omega⟩, ?_, ?_⟩
        · ext
          change (shiftFin4k3 k i w0).1 = x.1
          have hw0_ne : w0.1 ≠ 4 * k + 2 := by dsimp only [m] at hw0_lt; omega
          simp only [shiftFin4k3, Equiv.coe_fn_mk, hw0_ne, ↓reduceDIte]
          dsimp only [i, m]
          rw [Nat.add_mod_mod]
          have hsum : w0.1 + (x.1 + (4 * k + 2) - w0.1) = x.1 + (4 * k + 2) := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        · ext
          have hmod : (j + 1) % (4 * k + 3) = j + 1 := Nat.mod_eq_of_lt hj
          have hw1_eq : zigZag4k3 k ⟨(j + 1) % (4 * k + 3), Nat.mod_lt _ (by omega)⟩ = w1 := by
            congr 1; ext; exact hmod
          change (shiftFin4k3 k i (zigZag4k3 k ⟨(j + 1) % (4 * k + 3), _⟩)).1 = y.1
          rw [hw1_eq]
          have hw1_ne : w1.1 ≠ 4 * k + 2 := by dsimp only [m] at hw1_lt; omega
          simp only [shiftFin4k3, Equiv.coe_fn_mk, hw1_ne, ↓reduceDIte]
          have hx_eq : (w0.1 + i.1) % m = x.1 := by
            dsimp only [i, m]
            rw [Nat.add_mod_mod]
            have hsum : w0.1 + (x.1 + (4 * k + 2) - w0.1) = x.1 + (4 * k + 2) := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
          calc (w1.1 + i.1) % m
              = ((w0.1 + d) % m + i.1) % m := by rw [hw0_diff]
            _ = (w0.1 + d + i.1) % m := by rw [Nat.mod_add_mod]
            _ = ((w0.1 + i.1) + d) % m := by congr 1; omega
            _ = ((w0.1 + i.1) % m + d) % m := by rw [Nat.mod_add_mod]
            _ = (x.1 + d) % m := by rw [hx_eq]
            _ = y.1 := hxy_d
      · let t : ℕ := d / 2
        let j : ℕ := 2 * (2 * k + 1 - t)
        have hj : j + 1 < 4 * k + 3 := by dsimp only [j, t, m] at *; omega
        let w0 : Fin (4 * k + 3) := zigZag4k3 k ⟨j, by omega⟩
        let w1 : Fin (4 * k + 3) := zigZag4k3 k ⟨j + 1, hj⟩
        have hw0_val : w0.1 = 2 * k + 1 - t := by
          dsimp only [w0, zigZag4k3, j]
          have h0 : ¬ (2 * (2 * k + 1 - t) = 0) := by dsimp only [t, m] at *; omega
          have hev : (2 * (2 * k + 1 - t)) % 2 = 0 := by omega
          simp only [h0, hev, ↓reduceDIte]
          omega
        have hw1_val : w1.1 = 2 * k + 1 + t := by
          dsimp only [w1, zigZag4k3, j]
          have h0 : ¬ (2 * (2 * k + 1 - t) + 1 = 0) := by omega
          have hev : ¬ ((2 * (2 * k + 1 - t) + 1) % 2 = 0) := by omega
          have h1 : ¬ (2 * (2 * k + 1 - t) + 1 = 1) := by dsimp only [t, m] at *; omega
          simp only [h0, hev, h1, ↓reduceDIte]
          have hdiv : (2 * (2 * k + 1 - t) + 1 - 1) / 2 = 2 * k + 1 - t := by omega
          rw [hdiv]
          dsimp only [t, m] at *; omega
        have hw0_diff : (w0.1 + d) % m = w1.1 := by
          rw [hw0_val, hw1_val]
          have hsum : 2 * k + 1 - t + d = 2 * k + 1 + t := by dsimp only [t, m] at *; omega
          rw [hsum, Nat.mod_eq_of_lt (by dsimp only [t, m] at *; omega)]
        let i : Fin (4 * k + 2) := ⟨(x.1 + m - w0.1) % m, Nat.mod_lt _ (by omega)⟩
        refine ⟨i, ⟨j, by omega⟩, ?_, ?_⟩
        · ext
          change (shiftFin4k3 k i w0).1 = x.1
          have hw0_ne : w0.1 ≠ 4 * k + 2 := by rw [hw0_val]; omega
          simp only [shiftFin4k3, Equiv.coe_fn_mk, hw0_ne, ↓reduceDIte]
          dsimp only [i, m]
          rw [Nat.add_mod_mod]
          have hsum : w0.1 + (x.1 + (4 * k + 2) - w0.1) = x.1 + (4 * k + 2) := by
            rw [hw0_val]; omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        · ext
          have hmod : (j + 1) % (4 * k + 3) = j + 1 := Nat.mod_eq_of_lt hj
          have hw1_eq : zigZag4k3 k ⟨(j + 1) % (4 * k + 3), Nat.mod_lt _ (by omega)⟩ = w1 := by
            congr 1; ext; exact hmod
          change (shiftFin4k3 k i (zigZag4k3 k ⟨(j + 1) % (4 * k + 3), _⟩)).1 = y.1
          rw [hw1_eq]
          have hw1_ne : w1.1 ≠ 4 * k + 2 := by rw [hw1_val]; dsimp only [t, m] at *; omega
          simp only [shiftFin4k3, Equiv.coe_fn_mk, hw1_ne, ↓reduceDIte]
          have hx_eq : (w0.1 + i.1) % m = x.1 := by
            dsimp only [i, m]
            rw [Nat.add_mod_mod]
            have hsum : w0.1 + (x.1 + (4 * k + 2) - w0.1) = x.1 + (4 * k + 2) := by
              rw [hw0_val]; omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
          calc (w1.1 + i.1) % m
              = ((w0.1 + d) % m + i.1) % m := by rw [hw0_diff]
            _ = (w0.1 + d + i.1) % m := by rw [Nat.mod_add_mod]
            _ = ((w0.1 + i.1) + d) % m := by congr 1; omega
            _ = ((w0.1 + i.1) % m + d) % m := by rw [Nat.mod_add_mod]
            _ = (x.1 + d) % m := by rw [hx_eq]
            _ = y.1 := hxy_d

/-- Helper: value of `mulStepPerm k hk`. -/
lemma mulStepPerm_val (k : ℕ) (hk : 1 ≤ k) (v : Fin (4 * k + 2)) :
    (mulStepPerm k hk v).1 = (v.1 * (2 * k - 1)) % (4 * k + 2) := rfl

/-- Helper: stepping by `+ 1` in `mulStepPerm k hk` adds `2 * k - 1` modulo `4 * k + 2`. -/
lemma mulStepPerm_succ (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (hr : r + 1 < 4 * k + 2) :
    (mulStepPerm k hk ⟨r + 1, hr⟩).1 =
      ((mulStepPerm k hk ⟨r, by omega⟩).1 + (2 * k - 1)) % (4 * k + 2) := by
  change ((r + 1) * (2 * k - 1)) % (4 * k + 2) =
    ((r * (2 * k - 1)) % (4 * k + 2) + (2 * k - 1)) % (4 * k + 2)
  rw [Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]

/-- Helper: evaluating `splicePerm` at the end of segment 3 (`a + (m - 1 - c) + (c - b)`) gives `c`. -/
private lemma splicePerm_at_seg3_end (m a b c : ℕ) (ha_lt_b : a < b) (hb_lt_c : b < c) (hc_lt_m : c + 1 < m)
    (r : ℕ) (hr_eq : r = a + (m - 1 - c) + (c - b)) :
    (splicePerm m a b c ha_lt_b hb_lt_c hc_lt_m ⟨r, by omega⟩).1 = c := by
  subst hr_eq
  simp only [splicePerm, Equiv.coe_fn_mk]
  have h1 : ¬ (a + (m - 1 - c) + (c - b) ≤ a) := by omega
  have h2 : ¬ (a + (m - 1 - c) + (c - b) ≤ a + (m - 1 - c)) := by omega
  have h3 : a + (m - 1 - c) + (c - b) ≤ a + (m - 1 - c) + (c - b) := le_rfl
  simp [h1, h2, h3]; omega

/-- Helper: evaluating `splicePerm` right after segment 3 gives `a + 1`. -/
private lemma splicePerm_after_seg3 (m a b c : ℕ) (ha_lt_b : a < b) (hb_lt_c : b < c) (hc_lt_m : c + 1 < m)
    (r : ℕ) (hr_eq : r = a + (m - 1 - c) + (c - b)) :
    splicePerm m a b c ha_lt_b hb_lt_c hc_lt_m ⟨r + 1, by omega⟩ = ⟨a + 1, by omega⟩ := by
  subst hr_eq
  ext; simp only [splicePerm, Equiv.coe_fn_mk]
  have h1 : ¬ (a + (m - 1 - c) + (c - b) + 1 ≤ a) := by omega
  have h2 : ¬ (a + (m - 1 - c) + (c - b) + 1 ≤ a + (m - 1 - c)) := by omega
  have h3 : ¬ (a + (m - 1 - c) + (c - b) + 1 ≤ a + (m - 1 - c) + (c - b)) := by omega
  simp [h1, h2, h3]; omega

/-- Helper: for any `u : Fin m` with `u ∉ {a, b, c, m - 1}`, `splicePerm` places `u` and `u + 1`
consecutively. -/
private lemma splicePerm_noncut_step (m a b c : ℕ) (ha_lt_b : a < b) (hb_lt_c : b < c) (hc_lt_m : c + 1 < m)
    (u : Fin m) (hua : u.1 ≠ a) (hub : u.1 ≠ b) (huc : u.1 ≠ c) (hum : u.1 ≠ m - 1) :
    ∃ r : Fin m, ∃ hr : r.1 + 1 < m,
      splicePerm m a b c ha_lt_b hb_lt_c hc_lt_m r = u ∧
      splicePerm m a b c ha_lt_b hb_lt_c hc_lt_m ⟨r.1 + 1, hr⟩ = ⟨u.1 + 1, by have := u.2; omega⟩ := by
  have hu_lt := u.2
  by_cases h1 : u.1 ≤ a
  · refine ⟨⟨u.1, hu_lt⟩, by dsimp only; omega, ?_, ?_⟩
    · ext; simp [splicePerm, h1]
    · ext; have h1' : u.1 + 1 ≤ a := by omega
      simp only [splicePerm, Equiv.coe_fn_mk, h1', ↓reduceDIte]
  · by_cases h2 : u.1 ≤ b
    · let r := a + (m - 1 - c) + (c - b) + (u.1 - a)
      refine ⟨⟨r, by dsimp only [r]; omega⟩, by dsimp only [r]; omega, ?_, ?_⟩
      · ext; simp only [splicePerm, Equiv.coe_fn_mk, r]
        have ha : ¬ (a + (m - 1 - c) + (c - b) + (u.1 - a) ≤ a) := by omega
        have hb : ¬ (a + (m - 1 - c) + (c - b) + (u.1 - a) ≤ a + (m - 1 - c)) := by omega
        have hc : ¬ (a + (m - 1 - c) + (c - b) + (u.1 - a) ≤ a + (m - 1 - c) + (c - b)) := by omega
        simp [ha, hb, hc]; omega
      · ext; simp only [splicePerm, Equiv.coe_fn_mk, r]
        have ha : ¬ (a + (m - 1 - c) + (c - b) + (u.1 - a) + 1 ≤ a) := by omega
        have hb : ¬ (a + (m - 1 - c) + (c - b) + (u.1 - a) + 1 ≤ a + (m - 1 - c)) := by omega
        have hc : ¬ (a + (m - 1 - c) + (c - b) + (u.1 - a) + 1 ≤ a + (m - 1 - c) + (c - b)) := by omega
        simp [ha, hb, hc]; omega
    · by_cases h3 : u.1 ≤ c
      · let r := a + (m - 1 - c) + (u.1 - b)
        refine ⟨⟨r, by dsimp only [r]; omega⟩, by dsimp only [r]; omega, ?_, ?_⟩
        · ext; simp only [splicePerm, Equiv.coe_fn_mk, r]
          have ha : ¬ (a + (m - 1 - c) + (u.1 - b) ≤ a) := by omega
          have hb : ¬ (a + (m - 1 - c) + (u.1 - b) ≤ a + (m - 1 - c)) := by omega
          have hc : a + (m - 1 - c) + (u.1 - b) ≤ a + (m - 1 - c) + (c - b) := by omega
          simp [ha, hb, hc]; omega
        · ext; simp only [splicePerm, Equiv.coe_fn_mk, r]
          have ha : ¬ (a + (m - 1 - c) + (u.1 - b) + 1 ≤ a) := by omega
          have hb : ¬ (a + (m - 1 - c) + (u.1 - b) + 1 ≤ a + (m - 1 - c)) := by omega
          have hc : a + (m - 1 - c) + (u.1 - b) + 1 ≤ a + (m - 1 - c) + (c - b) := by omega
          simp [ha, hb, hc]; omega
      · let r := a + (u.1 - c)
        refine ⟨⟨r, by dsimp only [r]; omega⟩, by dsimp only [r]; omega, ?_, ?_⟩
        · ext; simp only [splicePerm, Equiv.coe_fn_mk, r]
          have ha : ¬ (a + (u.1 - c) ≤ a) := by omega
          have hb : a + (u.1 - c) ≤ a + (m - 1 - c) := by omega
          simp [ha, hb]; omega
        · ext; simp only [splicePerm, Equiv.coe_fn_mk, r]
          have ha : ¬ (a + (u.1 - c) + 1 ≤ a) := by omega
          have hb : a + (u.1 - c) + 1 ≤ a + (m - 1 - c) := by omega
          simp [ha, hb]; omega

/-- Helper: evaluating `path4k3Last` at a nonzero index `r + 1` (`r < 4 * k + 2`). -/
lemma path4k3Last_succ (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (hr : r < 4 * k + 2) :
    (path4k3Last k hk ⟨r + 1, by omega⟩).1 =
      (mulStepPerm k hk
        (splicePerm (4 * k + 2) (spliceA k) (2 * k) (spliceC k)
          (splice_bounds k hk).1 (splice_bounds k hk).2.1 (splice_bounds k hk).2.2
          ⟨r, hr⟩)).1 := by
  simp [path4k3Last, prependInf]

private lemma cut_edge_i0 (k : ℕ) (hk : 1 ≤ k) (i : Fin (4 * k + 2)) (j : Fin (4 * k + 3))
    (hcut : (j.1 + 1) % (4 * k + 3) = cutPos4k3 k i)
    (hj_eq : j.1 + 1 = cutPos4k3 k i) (hi0 : i.1 = 0) :
    ∃ r : ℕ, ∃ hr : r + 1 < 4 * k + 3,
      path4k3Last k hk ⟨r, by omega⟩ = cyc4k3 k i j ∧
      path4k3Last k hk ⟨r + 1, hr⟩ = cyc4k3 k i ⟨(j.1 + 1) % (4 * k + 3), Nat.mod_lt _ (by omega)⟩ := by
  let m := 4 * k + 2
  let a := spliceA k
  let b := 2 * k
  let c := spliceC k
  have hb := splice_bounds k hk
  have ha_lt_b : a < b := hb.1
  have hb_lt_c : b < c := hb.2.1
  have hc_lt_m : c + 1 < m := hb.2.2
  have hp : cutPos4k3 k i = 1 := by simp [cutPos4k3, hi0]
  have hj0 : j.1 = 0 := by omega
  refine ⟨0, by omega, ?_, ?_⟩
  · ext
    have hj_mk : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj_mk]
    simp [path4k3Last, prependInf, cyc4k3, zigZag4k3Perm, zigZag4k3, shiftFin4k3]
  · ext
    rw [path4k3Last_succ k hk 0 (by omega)]
    have hsp : (splicePerm m a b c ha_lt_b hb_lt_c hc_lt_m ⟨0, by omega⟩).1 = 0 := by
      simp [splicePerm]
    have hmul : (mulStepPerm k hk (splicePerm m a b c ha_lt_b hb_lt_c hc_lt_m ⟨0, by omega⟩)).1 = 0 := by
      change ((splicePerm m a b c ha_lt_b hb_lt_c hc_lt_m ⟨0, by omega⟩).1 * (2 * k - 1)) % m = 0
      rw [hsp]; simp
    rw [hmul]
    have h1 : (j.1 + 1) % (4 * k + 3) = 1 := by omega
    simp [cyc4k3, zigZag4k3Perm, zigZag4k3, shiftFin4k3, h1, hi0]

set_option maxHeartbeats 600000 in
private lemma cut_edge_i1 (k : ℕ) (hk : 1 ≤ k) (i : Fin (4 * k + 2)) (j : Fin (4 * k + 3))
    (hcut : (j.1 + 1) % (4 * k + 3) = cutPos4k3 k i)
    (hj_eq : j.1 + 1 = cutPos4k3 k i) (hi0 : i.1 ≠ 0) (hi1 : i.1 = k + 1) :
    ∃ r : ℕ, ∃ hr : r + 1 < 4 * k + 3,
      path4k3Last k hk ⟨r, by omega⟩ = cyc4k3 k i j ∧
      path4k3Last k hk ⟨r + 1, hr⟩ = cyc4k3 k i ⟨(j.1 + 1) % (4 * k + 3), Nat.mod_lt _ (by omega)⟩ := by
  let m := 4 * k + 2
  let a := spliceA k
  let b := 2 * k
  let c := spliceC k
  have hb := splice_bounds k hk
  have ha_lt_b : a < b := hb.1
  have hb_lt_c : b < c := hb.2.1
  have hc_lt_m : c + 1 < m := hb.2.2
  have hp : cutPos4k3 k i = 4 * k + 2 := by simp [cutPos4k3, hi0, hi1]
  have hj1 : j.1 = 4 * k + 1 := by omega
  have hx_val : (cyc4k3 k i j).1 = (3 * k + 3) % m := by
    have h0 : ¬ (j.1 = 0) := by omega
    have hev : ¬ (j.1 % 2 = 0) := by omega
    have h1 : ¬ (j.1 = 1) := by omega
    have hdiv : (j.1 - 1) / 2 = 2 * k := by omega
    have hne : 4 * k + 2 - 2 * k ≠ 4 * k + 2 := by omega
    simp only [cyc4k3, Equiv.trans_apply, zigZag4k3Perm, Equiv.coe_fn_mk, zigZag4k3,
      h0, hev, h1, ↓reduceDIte, hdiv, shiftFin4k3, hne, hi1, m]
    congr 1; omega
  have hy_val : (cyc4k3 k i ⟨(j.1 + 1) % (4 * k + 3), Nat.mod_lt _ (by omega)⟩).1 = 3 * k + 2 := by
    have hmod : (j.1 + 1) % (4 * k + 3) = 4 * k + 2 := by omega
    have h0 : ¬ ((j.1 + 1) % (4 * k + 3) = 0) := by omega
    have hev : ((j.1 + 1) % (4 * k + 3)) % 2 = 0 := by omega
    have hdiv : ((j.1 + 1) % (4 * k + 3)) / 2 = 2 * k + 1 := by omega
    have hne : 2 * k + 1 ≠ 4 * k + 2 := by omega
    simp only [cyc4k3, Equiv.trans_apply, zigZag4k3Perm, Equiv.coe_fn_mk, zigZag4k3,
      h0, hev, ↓reduceDIte, hdiv, shiftFin4k3, hne, hi1]
    rw [show 2 * k + 1 + (k + 1) = 3 * k + 2 by omega, Nat.mod_eq_of_lt (by omega)]
  rcases mulStep_cut_ac k hk with ⟨hac1, hac2⟩ | ⟨hac1, hac2⟩
  · refine ⟨a + 1, by omega, ?_, ?_⟩
    · ext
      rw [path4k3Last_succ k hk a (by omega), hx_val]
      have hsp : (splicePerm m a b c ha_lt_b hb_lt_c hc_lt_m ⟨a, by omega⟩).1 = a := by
        simp [splicePerm]
      change ((splicePerm m a b c ha_lt_b hb_lt_c hc_lt_m ⟨a, by omega⟩).1 * (2 * k - 1)) % m = _
      rw [hsp]; exact hac1
    · ext
      rw [path4k3Last_succ k hk (a + 1) (by omega), hy_val]
      have hsp : splicePerm m a b c ha_lt_b hb_lt_c hc_lt_m ⟨a + 1, by omega⟩ = ⟨c + 1, by omega⟩ := by
        ext; simp only [splicePerm, Equiv.coe_fn_mk]
        have h1 : ¬ (a + 1 ≤ a) := by omega
        have h2 : a + 1 ≤ a + (m - 1 - c) := by omega
        simp [h1, h2]
      rw [hsp, mulStepPerm_succ k hk c (by omega)]
      change ((c * (2 * k - 1)) % m + (2 * k - 1)) % m = 3 * k + 2
      rw [hac2, show k + 3 + (2 * k - 1) = 3 * k + 2 by omega, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, r = a + (m - 1 - c) + (c - b) := ⟨_, rfl⟩
    have hr_lt : r + 1 < m := by omega
    refine ⟨r + 1, by omega, ?_, ?_⟩
    · ext
      rw [path4k3Last_succ k hk r (by omega), hx_val, mulStepPerm_val]
      rw [splicePerm_at_seg3_end m a b c ha_lt_b hb_lt_c hc_lt_m r hr_eq]
      exact hac2
    · ext
      rw [path4k3Last_succ k hk (r + 1) hr_lt, hy_val]
      rw [splicePerm_after_seg3 m a b c ha_lt_b hb_lt_c hc_lt_m r hr_eq, mulStepPerm_succ k hk a (by omega)]
      change ((a * (2 * k - 1)) % m + (2 * k - 1)) % m = 3 * k + 2
      rw [hac1, show k + 3 + (2 * k - 1) = 3 * k + 2 by omega, Nat.mod_eq_of_lt (by omega)]

private lemma cut_edge_i2 (k : ℕ) (hk : 1 ≤ k) (i : Fin (4 * k + 2)) (j : Fin (4 * k + 3))
    (hcut : (j.1 + 1) % (4 * k + 3) = cutPos4k3 k i)
    (hj_eq : j.1 + 1 = cutPos4k3 k i) (hi0 : i.1 ≠ 0) (hi1 : i.1 ≠ k + 1) (hi2 : i.1 = 2 * k + 2) :
    ∃ r : ℕ, ∃ hr : r + 1 < 4 * k + 3,
      path4k3Last k hk ⟨r, by omega⟩ = cyc4k3 k i j ∧
      path4k3Last k hk ⟨r + 1, hr⟩ = cyc4k3 k i ⟨(j.1 + 1) % (4 * k + 3), Nat.mod_lt _ (by omega)⟩ := by
  let m := 4 * k + 2
  let a := spliceA k
  let b := 2 * k
  let c := spliceC k
  have hb := splice_bounds k hk
  have ha_lt_b : a < b := hb.1
  have hb_lt_c : b < c := hb.2.1
  have hc_lt_m : c + 1 < m := hb.2.2
  have hp : cutPos4k3 k i = 3 := by dsimp only [cutPos4k3]; split_ifs <;> omega
  have hj2 : j.1 = 2 := by omega
  have hx_val : (cyc4k3 k i j).1 = 2 * k + 3 := by
    have h0 : ¬ (j.1 = 0) := by omega
    have hev : j.1 % 2 = 0 := by omega
    have hdiv : j.1 / 2 = 1 := by omega
    have hne : 1 ≠ 4 * k + 2 := by omega
    simp only [cyc4k3, Equiv.trans_apply, zigZag4k3Perm, Equiv.coe_fn_mk, zigZag4k3,
      h0, hev, ↓reduceDIte, hdiv, shiftFin4k3, hne, hi2]
    rw [show 1 + (2 * k + 2) = 2 * k + 3 by omega, Nat.mod_eq_of_lt (by omega)]
  have hy_val : (cyc4k3 k i ⟨(j.1 + 1) % (4 * k + 3), Nat.mod_lt _ (by omega)⟩).1 = 2 * k + 1 := by
    have hmod : (j.1 + 1) % (4 * k + 3) = 3 := by omega
    have h0 : ¬ ((j.1 + 1) % (4 * k + 3) = 0) := by omega
    have hev : ¬ (((j.1 + 1) % (4 * k + 3)) % 2 = 0) := by omega
    have h1 : ¬ ((j.1 + 1) % (4 * k + 3) = 1) := by omega
    have hdiv : ((j.1 + 1) % (4 * k + 3) - 1) / 2 = 1 := by omega
    have hne : 4 * k + 2 - 1 ≠ 4 * k + 2 := by omega
    simp only [cyc4k3, Equiv.trans_apply, zigZag4k3Perm, Equiv.coe_fn_mk, zigZag4k3,
      h0, hev, h1, ↓reduceDIte, hdiv, shiftFin4k3, hne, hi2]
    have hsum : 4 * k + 2 - 1 + (2 * k + 2) = (2 * k + 1) + (4 * k + 2) := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let r := a + (m - 1 - c)
  refine ⟨r + 1, by dsimp only [r]; omega, ?_, ?_⟩
  · ext
    rw [path4k3Last_succ k hk r (by dsimp only [r]; omega), hx_val]
    have hsp : (splicePerm m a b c ha_lt_b hb_lt_c hc_lt_m ⟨r, by dsimp only [r]; omega⟩).1 = 4 * k + 1 := by
      simp only [splicePerm, Equiv.coe_fn_mk, r]
      have h1 : ¬ (a + (m - 1 - c) ≤ a) := by omega
      have h2 : a + (m - 1 - c) ≤ a + (m - 1 - c) := le_rfl
      simp [h1, h2]; omega
    change ((splicePerm m a b c ha_lt_b hb_lt_c hc_lt_m ⟨r, by dsimp only [r]; omega⟩).1 * (2 * k - 1)) % m = _
    rw [hsp]; exact mulStep_cut_end k hk
  · ext
    rw [path4k3Last_succ k hk (r + 1) (by dsimp only [r]; omega), hy_val]
    have hsp : splicePerm m a b c ha_lt_b hb_lt_c hc_lt_m ⟨r + 1, by dsimp only [r]; omega⟩ = ⟨b + 1, by omega⟩ := by
      ext; simp only [splicePerm, Equiv.coe_fn_mk, r]
      have h1 : ¬ (a + (m - 1 - c) + 1 ≤ a) := by omega
      have h2 : ¬ (a + (m - 1 - c) + 1 ≤ a + (m - 1 - c)) := by omega
      have h3 : a + (m - 1 - c) + 1 ≤ a + (m - 1 - c) + (c - b) := by omega
      simp [h1, h2, h3]; omega
    rw [hsp, mulStepPerm_succ k hk b (by omega)]
    change ((2 * k * (2 * k - 1)) % m + (2 * k - 1)) % m = 2 * k + 1
    rw [mulStep_cut_b k hk, show 2 + (2 * k - 1) = 2 * k + 1 by omega, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 600000 in
private lemma cut_edge_i3 (k : ℕ) (hk : 1 ≤ k) (i : Fin (4 * k + 2)) (j : Fin (4 * k + 3))
    (hcut : (j.1 + 1) % (4 * k + 3) = cutPos4k3 k i)
    (hj_eq : j.1 + 1 = cutPos4k3 k i) (hi0 : i.1 ≠ 0) (hi1 : i.1 ≠ k + 1)
    (hi2 : i.1 ≠ 2 * k + 2) (hi3 : i.1 = 3 * k + 2) :
    ∃ r : ℕ, ∃ hr : r + 1 < 4 * k + 3,
      path4k3Last k hk ⟨r, by omega⟩ = cyc4k3 k i j ∧
      path4k3Last k hk ⟨r + 1, hr⟩ = cyc4k3 k i ⟨(j.1 + 1) % (4 * k + 3), Nat.mod_lt _ (by omega)⟩ := by
  let m := 4 * k + 2
  let a := spliceA k
  let b := 2 * k
  let c := spliceC k
  have hb := splice_bounds k hk
  have ha_lt_b : a < b := hb.1
  have hb_lt_c : b < c := hb.2.1
  have hc_lt_m : c + 1 < m := hb.2.2
  have hp : cutPos4k3 k i = 4 * k := by dsimp only [cutPos4k3]; split_ifs <;> omega
  have hj3 : j.1 = 4 * k - 1 := by omega
  have hx_val : (cyc4k3 k i j).1 = k + 3 := by
    have h0 : ¬ (j.1 = 0) := by omega
    have hev : ¬ (j.1 % 2 = 0) := by omega
    have h1 : ¬ (j.1 = 1) := by omega
    have hdiv : (j.1 - 1) / 2 = 2 * k - 1 := by omega
    have hne : 4 * k + 2 - (2 * k - 1) ≠ 4 * k + 2 := by omega
    simp only [cyc4k3, Equiv.trans_apply, zigZag4k3Perm, Equiv.coe_fn_mk, zigZag4k3,
      h0, hev, h1, ↓reduceDIte, hdiv, shiftFin4k3, hne, hi3]
    have hsum : 4 * k + 2 - (2 * k - 1) + (3 * k + 2) = (k + 3) + (4 * k + 2) := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hy_val : (cyc4k3 k i ⟨(j.1 + 1) % (4 * k + 3), Nat.mod_lt _ (by omega)⟩).1 = k := by
    have hmod : (j.1 + 1) % (4 * k + 3) = 4 * k := by omega
    have h0 : ¬ ((j.1 + 1) % (4 * k + 3) = 0) := by omega
    have hev : ((j.1 + 1) % (4 * k + 3)) % 2 = 0 := by omega
    have hdiv : ((j.1 + 1) % (4 * k + 3)) / 2 = 2 * k := by omega
    have hne : 2 * k ≠ 4 * k + 2 := by omega
    simp only [cyc4k3, Equiv.trans_apply, zigZag4k3Perm, Equiv.coe_fn_mk, zigZag4k3,
      h0, hev, ↓reduceDIte, hdiv, shiftFin4k3, hne, hi3]
    have hsum : 2 * k + (3 * k + 2) = k + (4 * k + 2) := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rcases mulStep_cut_ac k hk with ⟨hac1, hac2⟩ | ⟨hac1, hac2⟩
  · obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, r = a + (m - 1 - c) + (c - b) := ⟨_, rfl⟩
    have hr_lt : r + 1 < m := by omega
    have hr_m : r < 4 * k + 2 := Nat.lt_of_succ_lt hr_lt
    refine ⟨r + 1, Nat.add_lt_add_right hr_lt 1, ?_, ?_⟩
    · ext
      refine (path4k3Last_succ k hk r hr_m).trans ?_
      rw [mulStepPerm_val, splicePerm_at_seg3_end m a b c ha_lt_b hb_lt_c hc_lt_m r hr_eq]
      exact hac2.trans hx_val.symm
    · ext
      refine (path4k3Last_succ k hk (r + 1) hr_lt).trans ?_
      rw [splicePerm_after_seg3 m a b c ha_lt_b hb_lt_c hc_lt_m r hr_eq,
        mulStepPerm_succ k hk a (Nat.lt_of_le_of_lt ha_lt_b (Nat.lt_trans hb_lt_c (Nat.lt_of_succ_lt hc_lt_m))),
        mulStepPerm_val, hac1, Nat.mod_add_mod]
      have hsum : 3 * k + 3 + (2 * k - 1) = k + (4 * k + 2) := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact hy_val.symm
  · have ha_m : a < 4 * k + 2 := Nat.lt_trans ha_lt_b (Nat.lt_trans hb_lt_c (Nat.lt_of_succ_lt hc_lt_m))
    have ha1_m : a + 1 < 4 * k + 2 := by omega
    refine ⟨a + 1, Nat.add_lt_add_right ha1_m 1, ?_, ?_⟩
    · ext
      refine (path4k3Last_succ k hk a ha_m).trans ?_
      rw [mulStepPerm_val]
      have hsp : (splicePerm m a b c ha_lt_b hb_lt_c hc_lt_m ⟨a, ha_m⟩).1 = a := by
        simp [splicePerm]
      rw [hsp]
      exact hac1.trans hx_val.symm
    · ext
      refine (path4k3Last_succ k hk (a + 1) ha1_m).trans ?_
      have hsp : splicePerm m a b c ha_lt_b hb_lt_c hc_lt_m ⟨a + 1, ha1_m⟩ = ⟨c + 1, hc_lt_m⟩ := by
        ext; simp only [splicePerm, Equiv.coe_fn_mk]
        have h1 : ¬ (a + 1 ≤ a) := by omega
        have h2 : a + 1 ≤ a + (m - 1 - c) := by omega
        simp [h1, h2]
      rw [hsp, mulStepPerm_succ k hk c hc_lt_m, mulStepPerm_val, hac2, Nat.mod_add_mod]
      have hsum : 3 * k + 3 + (2 * k - 1) = k + (4 * k + 2) := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact hy_val.symm

set_option maxHeartbeats 600000 in
private lemma cut_edge_default (k : ℕ) (hk : 1 ≤ k) (i : Fin (4 * k + 2)) (j : Fin (4 * k + 3))
    (hcut : (j.1 + 1) % (4 * k + 3) = cutPos4k3 k i)
    (hj_eq : j.1 + 1 = cutPos4k3 k i) (hi0 : i.1 ≠ 0) (hi1 : i.1 ≠ k + 1)
    (hi2 : i.1 ≠ 2 * k + 2) (hi3 : i.1 ≠ 3 * k + 2) :
    ∃ r : ℕ, ∃ hr : r + 1 < 4 * k + 3,
      path4k3Last k hk ⟨r, by omega⟩ = cyc4k3 k i j ∧
      path4k3Last k hk ⟨r + 1, hr⟩ = cyc4k3 k i ⟨(j.1 + 1) % (4 * k + 3), Nat.mod_lt _ (by omega)⟩ := by
  let m := 4 * k + 2
  let a := spliceA k
  let b := 2 * k
  let c := spliceC k
  have hb := splice_bounds k hk
  have ha_lt_b : a < b := hb.1
  have hb_lt_c : b < c := hb.2.1
  have hc_lt_m : c + 1 < m := hb.2.2
  have hp : cutPos4k3 k i = 2 * k := by dsimp only [cutPos4k3]; split_ifs <;> omega
  have hj_def : j.1 = 2 * k - 1 := by omega
  have hx_val : (cyc4k3 k i j).1 = (3 * k + 3 + i.1) % m := by
    have h0 : ¬ (j.1 = 0) := by omega
    have hev : ¬ (j.1 % 2 = 0) := by omega
    by_cases h1 : j.1 = 1
    · have hk1 : k = 1 := by omega
      simp only [cyc4k3, Equiv.trans_apply, zigZag4k3Perm, Equiv.coe_fn_mk, zigZag4k3,
        h0, hev, h1, ↓reduceDIte, shiftFin4k3]
      have hne : (0 : ℕ) ≠ 4 * k + 2 := by omega
      simp only [hne, ↓reduceDIte, Nat.zero_add, m]
      subst hk1
      rw [show 3 * 1 + 3 + i.1 = i.1 + (4 * 1 + 2) by omega, Nat.add_mod_right]
      simp
    · have hdiv : (j.1 - 1) / 2 = k - 1 := by omega
      have hne : 4 * k + 2 - (k - 1) ≠ 4 * k + 2 := by omega
      simp only [cyc4k3, Equiv.trans_apply, zigZag4k3Perm, Equiv.coe_fn_mk, zigZag4k3,
        h0, hev, h1, ↓reduceDIte, hdiv, shiftFin4k3, hne, m]
      congr 1; omega
  have hy_val : (cyc4k3 k i ⟨(j.1 + 1) % (4 * k + 3), Nat.mod_lt _ (by omega)⟩).1 = (k + i.1) % m := by
    have hmod : (j.1 + 1) % (4 * k + 3) = 2 * k := by omega
    have h0 : ¬ ((j.1 + 1) % (4 * k + 3) = 0) := by omega
    have hev : ((j.1 + 1) % (4 * k + 3)) % 2 = 0 := by omega
    have hdiv : ((j.1 + 1) % (4 * k + 3)) / 2 = k := by omega
    have hne : k ≠ 4 * k + 2 := by omega
    simp only [cyc4k3, Equiv.trans_apply, zigZag4k3Perm, Equiv.coe_fn_mk, zigZag4k3,
      h0, hev, ↓reduceDIte, hdiv, shiftFin4k3, hne, m]
  let xFin : Fin m := ⟨(3 * k + 3 + i.1) % m, Nat.mod_lt _ (by omega)⟩
  let u : Fin m := (mulStepPerm k hk).symm xFin
  have hu_eq : (mulStepPerm k hk u).1 = xFin.1 := congrArg Fin.val ((mulStepPerm k hk).apply_symm_apply xFin)
  have hx_ne0 : xFin.1 ≠ (3 * k + 3) % m := by
    intro h
    have hi_lt := i.2
    have h1 : (3 * k + 3 + i.1) % m = (3 * k + 3) % m := h
    have h2 : i.1 = 0 := by
      by_cases hle : 3 * k + 3 + i.1 < m
      · rw [Nat.mod_eq_of_lt hle, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · have hlt2 : 3 * k + 3 + i.1 - m < m := by omega
        rw [show 3 * k + 3 + i.1 = (3 * k + 3 + i.1 - m) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at h1
        by_cases hle2 : 3 * k + 3 < m
        · rw [Nat.mod_eq_of_lt hle2] at h1; omega
        · have hk1 : k = 1 := by omega
          subst hk1
          dsimp only [m] at h1
          simp at h1
          omega
    exact hi0 h2
  have hx_ne1 : xFin.1 ≠ 2 := by
    intro h
    have hi_lt := i.2
    have h1 : (3 * k + 3 + i.1) % m = 2 := h
    have h2 : i.1 = k + 1 := by
      by_cases hle : 3 * k + 3 + i.1 < m
      · rw [Nat.mod_eq_of_lt hle] at h1; omega
      · have hlt2 : 3 * k + 3 + i.1 - m < m := by omega
        rw [show 3 * k + 3 + i.1 = (3 * k + 3 + i.1 - m) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at h1; omega
    exact hi1 h2
  have hx_ne2 : xFin.1 ≠ k + 3 := by
    intro h
    have hi_lt := i.2
    have h1 : (3 * k + 3 + i.1) % m = k + 3 := h
    have h2 : i.1 = 2 * k + 2 := by
      by_cases hle : 3 * k + 3 + i.1 < m
      · rw [Nat.mod_eq_of_lt hle] at h1; omega
      · have hlt2 : 3 * k + 3 + i.1 - m < m := by omega
        rw [show 3 * k + 3 + i.1 = (3 * k + 3 + i.1 - m) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at h1; omega
    exact hi2 h2
  have hx_ne3 : xFin.1 ≠ 2 * k + 3 := by
    intro h
    have hi_lt := i.2
    have h1 : (3 * k + 3 + i.1) % m = 2 * k + 3 := h
    have h2 : i.1 = 3 * k + 2 := by
      by_cases hle : 3 * k + 3 + i.1 < m
      · rw [Nat.mod_eq_of_lt hle] at h1; omega
      · have hlt2 : 3 * k + 3 + i.1 - m < m := by omega
        rw [show 3 * k + 3 + i.1 = (3 * k + 3 + i.1 - m) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at h1; omega
    exact hi3 h2
  have hu_ne_b : u.1 ≠ b := by
    intro h; rw [← hu_eq] at hx_ne1
    have : (mulStepPerm k hk u).1 = (2 * k * (2 * k - 1)) % m := by
      change (u.1 * (2 * k - 1)) % m = _; rw [h]
    rw [this, mulStep_cut_b k hk] at hx_ne1; exact hx_ne1 rfl
  have hu_ne_end : u.1 ≠ m - 1 := by
    intro h; rw [← hu_eq] at hx_ne3
    have : (mulStepPerm k hk u).1 = ((4 * k + 1) * (2 * k - 1)) % m := by
      change (u.1 * (2 * k - 1)) % m = _; rw [h]; rfl
    rw [this, mulStep_cut_end k hk] at hx_ne3; exact hx_ne3 rfl
  have hu_ne_a : u.1 ≠ a := by
    intro h; rw [← hu_eq] at hx_ne0 hx_ne2
    have : (mulStepPerm k hk u).1 = (a * (2 * k - 1)) % m := by
      change (u.1 * (2 * k - 1)) % m = _; rw [h]
    rcases mulStep_cut_ac k hk with ⟨hac1, _⟩ | ⟨hac1, _⟩
    · rw [this, hac1] at hx_ne0; exact hx_ne0 rfl
    · rw [this, hac1] at hx_ne2; exact hx_ne2 rfl
  have hu_ne_c : u.1 ≠ c := by
    intro h; rw [← hu_eq] at hx_ne0 hx_ne2
    have : (mulStepPerm k hk u).1 = (c * (2 * k - 1)) % m := by
      change (u.1 * (2 * k - 1)) % m = _; rw [h]
    rcases mulStep_cut_ac k hk with ⟨_, hac2⟩ | ⟨_, hac2⟩
    · rw [this, hac2] at hx_ne2; exact hx_ne2 rfl
    · rw [this, hac2] at hx_ne0; exact hx_ne0 rfl
  rcases splicePerm_noncut_step m a b c ha_lt_b hb_lt_c hc_lt_m u hu_ne_a hu_ne_b hu_ne_c hu_ne_end with
    ⟨rFin, hr_lt, hsp_r, hsp_r1⟩
  refine ⟨rFin.1 + 1, by omega, ?_, ?_⟩
  · ext
    rw [path4k3Last_succ k hk rFin.1 rFin.2, hx_val]
    have hsp_r' : splicePerm m a b c ha_lt_b hb_lt_c hc_lt_m ⟨rFin.1, rFin.2⟩ = u := hsp_r
    rw [hsp_r', hu_eq]
  · ext
    rw [path4k3Last_succ k hk (rFin.1 + 1) hr_lt, hy_val]
    rw [hsp_r1, mulStepPerm_succ k hk u.1 (by have := u.2; omega)]
    have hu_eq' : (mulStepPerm k hk ⟨u.1, u.2⟩).1 = xFin.1 := hu_eq
    rw [hu_eq']
    dsimp only [xFin, m]
    rw [Nat.mod_add_mod]
    have hsum : 3 * k + 3 + i.1 + (2 * k - 1) = (k + i.1) + (4 * k + 2) := by omega
    rw [hsum, Nat.add_mod_right]

/-- Every cut edge `(cyc4k3 k i j, cyc4k3 k i ((j + 1) % n))` with `(j + 1) % n = cutPos4k3 k i`
appears consecutively in `path4k3Last k hk`. -/
lemma cut_edge_in_last (k : ℕ) (hk : 1 ≤ k) (i : Fin (4 * k + 2)) (j : Fin (4 * k + 3))
    (hcut : (j.1 + 1) % (4 * k + 3) = cutPos4k3 k i) :
    ∃ r : ℕ, ∃ hr : r + 1 < 4 * k + 3,
      path4k3Last k hk ⟨r, by omega⟩ = cyc4k3 k i j ∧
      path4k3Last k hk ⟨r + 1, hr⟩ = cyc4k3 k i ⟨(j.1 + 1) % (4 * k + 3), Nat.mod_lt _ (by omega)⟩ := by
  have hj_eq : j.1 + 1 = cutPos4k3 k i := by
    have hjlt := j.2
    by_cases hwrap : j.1 + 1 = 4 * k + 3
    · rw [hwrap, Nat.mod_self] at hcut
      dsimp only [cutPos4k3] at hcut; split_ifs at hcut <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hcut; exact hcut
  by_cases hi0 : i.1 = 0
  · exact cut_edge_i0 k hk i j hcut hj_eq hi0
  · by_cases hi1 : i.1 = k + 1
    · exact cut_edge_i1 k hk i j hcut hj_eq hi0 hi1
    · by_cases hi2 : i.1 = 2 * k + 2
      · exact cut_edge_i2 k hk i j hcut hj_eq hi0 hi1 hi2
      · by_cases hi3 : i.1 = 3 * k + 2
        · exact cut_edge_i3 k hk i j hcut hj_eq hi0 hi1 hi2 hi3
        · exact cut_edge_default k hk i j hcut hj_eq hi0 hi1 hi2 hi3

/-- Order `4k + 3` (`k ≥ 1`) case of `TillsonDecompStatement`. -/
theorem tillson_decomp_4k3 (k : ℕ) (hk : 1 ≤ k) :
    ∃ p : Fin (4 * k + 3) → Equiv.Perm (Fin (4 * k + 3)),
      ∀ x y : Fin (4 * k + 3), x ≠ y →
        ∃ i : Fin (4 * k + 3), ∃ r : ℕ, ∃ hr : r + 1 < 4 * k + 3,
          p i ⟨r, by omega⟩ = x ∧ p i ⟨r + 1, hr⟩ = y := by
  let p : Fin (4 * k + 3) → Equiv.Perm (Fin (4 * k + 3)) := fun idx =>
    if h : idx.1 < 4 * k + 2 then path4k3 k ⟨idx.1, h⟩
    else path4k3Last k hk
  refine ⟨p, fun x y hxy => ?_⟩
  rcases exists_cyc4k3_edge k hk x y hxy with ⟨i, j, hx, hy⟩
  by_cases hcut : (j.1 + 1) % (4 * k + 3) = cutPos4k3 k i
  · rcases cut_edge_in_last k hk i j hcut with ⟨r, hr, hrx, hry⟩
    refine ⟨⟨4 * k + 2, by omega⟩, r, hr, ?_, ?_⟩
    · simp [p, hrx, hx]
    · simp [p, hry, hy]
  · let cp := cutPos4k3 k i
    have hcp_lt : cp < 4 * k + 3 := by dsimp only [cp, cutPos4k3]; split_ifs <;> omega
    let r : ℕ := (j.1 + (4 * k + 3) - cp) % (4 * k + 3)
    have hr_lt : r + 1 < 4 * k + 3 := by
      have hjlt := j.2
      dsimp only [r]
      by_cases hge : cp ≤ j.1
      · have h1 : (j.1 + (4 * k + 3) - cp) % (4 * k + 3) = j.1 - cp := by
          rw [show j.1 + (4 * k + 3) - cp = (j.1 - cp) + (4 * k + 3) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        by_contra hbad
        have hcp_pos : 0 < cp := by dsimp only [cp, cutPos4k3]; split_ifs <;> omega
        omega
      · have h1 : (j.1 + (4 * k + 3) - cp) % (4 * k + 3) = j.1 + (4 * k + 3) - cp :=
          Nat.mod_eq_of_lt (by omega)
        rw [h1]
        by_contra hbad
        have : j.1 + 1 = cp := by omega
        have : (j.1 + 1) % (4 * k + 3) = cp := by rw [this, Nat.mod_eq_of_lt hcp_lt]
        exact hcut this
    refine ⟨⟨i.1, by have := i.2; omega⟩, r, hr_lt, ?_, ?_⟩
    · have hi_lt : i.1 < 4 * k + 2 := i.2
      simp only [p, hi_lt, ↓reduceDIte, path4k3, Equiv.trans_apply]
      change cyc4k3 k i (rotPerm (4 * k + 3) cp ⟨r, by omega⟩) = x
      rw [← hx]
      congr 1
      ext
      dsimp only [rotPerm, Equiv.coe_fn_mk, r]
      rw [Nat.mod_add_mod]
      have hsum : j.1 + (4 * k + 3) - cp + cp = j.1 + (4 * k + 3) := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    · have hi_lt : i.1 < 4 * k + 2 := i.2
      simp only [p, hi_lt, ↓reduceDIte, path4k3, Equiv.trans_apply]
      change cyc4k3 k i (rotPerm (4 * k + 3) cp ⟨r + 1, hr_lt⟩) = y
      rw [← hy]
      congr 1
      ext
      dsimp only [rotPerm, Equiv.coe_fn_mk, r]
      have h1 : (j.1 + (4 * k + 3) - cp) % (4 * k + 3) + 1 + cp =
          (j.1 + (4 * k + 3) - cp) % (4 * k + 3) + (1 + cp) := by omega
      rw [h1, Nat.mod_add_mod]
      have hsum : j.1 + (4 * k + 3) - cp + (1 + cp) = (j.1 + 1) + (4 * k + 3) := by omega
      rw [hsum, Nat.add_mod_right]

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Tillson
