import Mathlib

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Tillson

/-- Walecki zig-zag Hamiltonian path on `Fin (2 * q)`. -/
def waleckiFun (q : ℕ) (k : Fin (2 * q)) : Fin (2 * q) :=
  if h0 : k.1 = 0 then ⟨0, by omega⟩
  else if hodd : k.1 % 2 = 1 then ⟨k.1 / 2 + 1, by omega⟩
  else ⟨2 * q - k.1 / 2, by omega⟩

/-- Explicit inverse of `waleckiFun q`. -/
def waleckiInv (q : ℕ) (v : Fin (2 * q)) : Fin (2 * q) :=
  if h0 : v.1 = 0 then ⟨0, by omega⟩
  else if hle : v.1 ≤ q then ⟨2 * (v.1 - 1) + 1, by omega⟩
  else ⟨2 * (2 * q - v.1), by omega⟩

/-- `waleckiFun q` as a permutation of `Fin (2 * q)`. -/
def waleckiPerm (q : ℕ) : Equiv.Perm (Fin (2 * q)) where
  toFun := waleckiFun q
  invFun := waleckiInv q
  left_inv k := by
    rcases k with ⟨k, hk⟩
    ext
    simp only [waleckiFun, waleckiInv]
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases hodd : k % 2 = 1
      · have h1 : k / 2 + 1 ≠ 0 := by omega
        have h2 : k / 2 + 1 ≤ q := by omega
        simp [h0, hodd, h1, h2]
        omega
      · have h1 : 2 * q - k / 2 ≠ 0 := by omega
        have h2 : ¬ 2 * q - k / 2 ≤ q := by omega
        simp [h0, hodd, h1, h2]
        omega
  right_inv v := by
    rcases v with ⟨v, hv⟩
    ext
    simp only [waleckiFun, waleckiInv]
    by_cases h0 : v = 0
    · simp [h0]
    · by_cases hle : v ≤ q
      · have h1 : 2 * (v - 1) + 1 ≠ 0 := by omega
        have h2 : (2 * (v - 1) + 1) % 2 = 1 := by omega
        simp [h0, hle, h1, h2]
        omega
      · have h1 : 2 * (2 * q - v) ≠ 0 := by omega
        have h2 : ¬ (2 * (2 * q - v)) % 2 = 1 := by omega
        simp [h0, hle, h1, h2]
        omega

/-- Cyclic shift permutation `v ↦ (v + i) mod n` on `Fin n`. -/
def shiftPerm (n : ℕ) (i : Fin n) : Equiv.Perm (Fin n) where
  toFun v := ⟨(v.1 + i.1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩
  invFun v := ⟨(v.1 + (n - i.1)) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩
  left_inv v := by
    ext
    dsimp only
    have hi : i.1 < n := i.2
    have hv : v.1 < n := v.2
    rw [Nat.mod_add_mod]
    have h2 : v.1 + i.1 + (n - i.1) = v.1 + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
  right_inv v := by
    ext
    dsimp only
    have hi : i.1 < n := i.2
    have hv : v.1 < n := v.2
    rw [Nat.mod_add_mod]
    have h2 : v.1 + (n - i.1) + i.1 = v.1 + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

/-- Even-order case of Tillson's decomposition: for any `q ≥ 1`, `K_{2q}^*` decomposes into
`2q` directed Hamiltonian paths (cyclic shifts of the Walecki zig-zag path). -/
theorem tillson_decomp_two_mul (q : ℕ) (hq : 1 ≤ q) :
    ∃ p : Fin (2 * q) → Equiv.Perm (Fin (2 * q)),
      ∀ x y : Fin (2 * q), x ≠ y →
        ∃ i : Fin (2 * q), ∃ k : ℕ, ∃ hk : k + 1 < 2 * q,
          p i ⟨k, by omega⟩ = x ∧ p i ⟨k + 1, hk⟩ = y := by
  refine ⟨fun i => (waleckiPerm q).trans (shiftPerm (2 * q) i), ?_⟩
  intro x y hxy
  have hne : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
  let d : ℕ := (y.1 + 2 * q - x.1) % (2 * q)
  have hd_lt : d < 2 * q := Nat.mod_lt _ (by omega)
  have hd_pos : 0 < d := by
    dsimp only [d]
    have hx := x.2; have hy := y.2
    by_contra h0
    have h0' : (y.1 + 2 * q - x.1) % (2 * q) = 0 := by omega
    have hdvd : 2 * q ∣ y.1 + 2 * q - x.1 := Nat.dvd_of_mod_eq_zero h0'
    rcases hdvd with ⟨t, ht⟩
    rcases t with _ | _ | t
    · omega
    · omega
    · have : 2 * q * 2 ≤ 2 * q * (t + 1 + 1) := Nat.mul_le_mul_left (2 * q) (by omega)
      omega
  have hxy_d : (x.1 + d) % (2 * q) = y.1 := by
    dsimp only [d]
    have hx := x.2; have hy := y.2
    rw [Nat.add_mod_mod]
    have hsum : x.1 + (y.1 + 2 * q - x.1) = y.1 + 2 * q := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  by_cases hodd : d % 2 = 1
  · let j : ℕ := d / 2
    have hj : j < q := by omega
    let k : ℕ := 2 * j
    have hk : k + 1 < 2 * q := by omega
    let w0 : Fin (2 * q) := waleckiFun q ⟨k, by omega⟩
    let w1 : Fin (2 * q) := waleckiFun q ⟨k + 1, hk⟩
    let i : Fin (2 * q) := ⟨(x.1 + 2 * q - w0.1) % (2 * q), Nat.mod_lt _ (by omega)⟩
    refine ⟨i, k, hk, ?_, ?_⟩
    · ext
      change (w0.1 + i.1) % (2 * q) = x.1
      dsimp only [i]
      have hx := x.2; have hw0 := w0.2
      rw [Nat.add_mod_mod]
      have hsum : w0.1 + (x.1 + 2 * q - w0.1) = x.1 + 2 * q := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · ext
      change (w1.1 + i.1) % (2 * q) = y.1
      have hw1_val : w1.1 = j + 1 := by
        dsimp only [w1, waleckiFun, k]
        split_ifs <;> simp only [Fin.val_mk] at * <;> omega
      have hw0_diff : (w0.1 + d) % (2 * q) = w1.1 := by
        rw [hw1_val]
        dsimp only [w0, waleckiFun, k]
        split_ifs with h0 h1 <;> simp only [Fin.val_mk] at *
        · have : j = 0 := by omega
          have : d = 1 := by omega
          rw [Nat.zero_add, this, Nat.mod_eq_of_lt (by omega)]
          omega
        · omega
        · have hsub : 2 * q - (2 * j) / 2 + d = (j + 1) + 2 * q := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      calc (w1.1 + i.1) % (2 * q)
          = ((w0.1 + d) % (2 * q) + i.1) % (2 * q) := by rw [hw0_diff]
        _ = (w0.1 + d + i.1) % (2 * q) := by rw [Nat.mod_add_mod]
        _ = ((w0.1 + i.1) + d) % (2 * q) := by congr 1; omega
        _ = ((w0.1 + i.1) % (2 * q) + d) % (2 * q) := by rw [Nat.mod_add_mod]
        _ = (x.1 + d) % (2 * q) := by
            have hx_eq : (w0.1 + i.1) % (2 * q) = x.1 := by
              dsimp only [i]
              have hx := x.2; have hw0 := w0.2
              rw [Nat.add_mod_mod]
              have hsum : w0.1 + (x.1 + 2 * q - w0.1) = x.1 + 2 * q := by omega
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
            rw [hx_eq]
        _ = y.1 := hxy_d
  · let j : ℕ := q - d / 2 - 1
    have hj : j + 1 < q := by omega
    let k : ℕ := 2 * j + 1
    have hk : k + 1 < 2 * q := by omega
    let w0 : Fin (2 * q) := waleckiFun q ⟨k, by omega⟩
    let w1 : Fin (2 * q) := waleckiFun q ⟨k + 1, hk⟩
    let i : Fin (2 * q) := ⟨(x.1 + 2 * q - w0.1) % (2 * q), Nat.mod_lt _ (by omega)⟩
    refine ⟨i, k, hk, ?_, ?_⟩
    · ext
      change (w0.1 + i.1) % (2 * q) = x.1
      dsimp only [i]
      have hx := x.2; have hw0 := w0.2
      rw [Nat.add_mod_mod]
      have hsum : w0.1 + (x.1 + 2 * q - w0.1) = x.1 + 2 * q := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · ext
      change (w1.1 + i.1) % (2 * q) = y.1
      have hw0_val : w0.1 = j + 1 := by
        dsimp only [w0, waleckiFun, k]
        split_ifs <;> simp only [Fin.val_mk] at * <;> omega
      have hw1_val : w1.1 = 2 * q - (j + 1) := by
        dsimp only [w1, waleckiFun, k]
        have h0 : ¬ (2 * j + 1 + 1 = 0) := by omega
        have hodd2 : ¬ ((2 * j + 1 + 1) % 2 = 1) := by omega
        simp only [h0, hodd2, ↓reduceDIte]
        have hdiv : (2 * j + 1 + 1) / 2 = j + 1 := by omega
        rw [hdiv]
      have hw0_diff : (w0.1 + d) % (2 * q) = w1.1 := by
        rw [hw0_val, hw1_val]
        have hj1 : j + 1 = q - d / 2 := by dsimp only [j]; omega
        have hsum : j + 1 + d = 2 * q - (j + 1) := by omega
        rw [hsum, Nat.mod_eq_of_lt (by omega)]
      calc (w1.1 + i.1) % (2 * q)
          = ((w0.1 + d) % (2 * q) + i.1) % (2 * q) := by rw [hw0_diff]
        _ = (w0.1 + d + i.1) % (2 * q) := by rw [Nat.mod_add_mod]
        _ = ((w0.1 + i.1) + d) % (2 * q) := by congr 1; omega
        _ = ((w0.1 + i.1) % (2 * q) + d) % (2 * q) := by rw [Nat.mod_add_mod]
        _ = (x.1 + d) % (2 * q) := by
            have hx_eq : (w0.1 + i.1) % (2 * q) = x.1 := by
              dsimp only [i]
              have hx := x.2; have hw0 := w0.2
              rw [Nat.add_mod_mod]
              have hsum : w0.1 + (x.1 + 2 * q - w0.1) = x.1 + 2 * q := by omega
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
            rw [hx_eq]
        _ = y.1 := hxy_d

/-- Even `m ≥ 8` case of `TillsonDecompStatement`. -/
theorem tillson_decomp_even (m : ℕ) (hm : 8 ≤ m) (heven : Even m) :
    ∃ p : Fin m → Equiv.Perm (Fin m),
      ∀ x y : Fin m, x ≠ y →
        ∃ i : Fin m, ∃ k : ℕ, ∃ hk : k + 1 < m,
          p i ⟨k, by omega⟩ = x ∧ p i ⟨k + 1, hk⟩ = y := by
  rcases heven with ⟨q, hq_eq⟩
  have h2q : m = 2 * q := by omega
  subst h2q
  exact tillson_decomp_two_mul q (by omega)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Tillson
