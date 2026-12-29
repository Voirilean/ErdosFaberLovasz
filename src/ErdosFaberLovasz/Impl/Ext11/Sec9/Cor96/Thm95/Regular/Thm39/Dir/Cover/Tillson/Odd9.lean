import Mathlib

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Tillson

/-- Explicit 9×9 Tuscan square rows as a function `Fin 9 → Fin 9 → Fin 9`. -/
def tuscan9Row : Fin 9 → Fin 9 → Fin 9
  | ⟨0, _⟩ => ![0, 1, 7, 2, 6, 3, 5, 4, 8]
  | ⟨1, _⟩ => ![3, 7, 4, 6, 5, 8, 1, 2, 0]
  | ⟨2, _⟩ => ![1, 4, 0, 5, 7, 6, 8, 2, 3]
  | ⟨3, _⟩ => ![6, 0, 7, 8, 3, 4, 2, 5, 1]
  | ⟨4, _⟩ => ![2, 7, 1, 0, 8, 4, 5, 3, 6]
  | ⟨5, _⟩ => ![7, 3, 0, 2, 1, 8, 5, 6, 4]
  | ⟨6, _⟩ => ![5, 0, 4, 1, 3, 2, 8, 6, 7]
  | ⟨7, _⟩ => ![4, 3, 8, 7, 0, 6, 1, 5, 2]
  | ⟨8, _⟩ => ![8, 0, 3, 1, 6, 2, 4, 7, 5]

/-- Explicit inverse of each row of `tuscan9Row`. -/
def tuscan9Inv : Fin 9 → Fin 9 → Fin 9
  | ⟨0, _⟩ => ![0, 1, 3, 5, 7, 6, 4, 2, 8]
  | ⟨1, _⟩ => ![8, 6, 7, 0, 2, 4, 3, 1, 5]
  | ⟨2, _⟩ => ![2, 0, 7, 8, 1, 3, 5, 4, 6]
  | ⟨3, _⟩ => ![1, 8, 6, 4, 5, 7, 0, 2, 3]
  | ⟨4, _⟩ => ![3, 2, 0, 7, 5, 6, 8, 1, 4]
  | ⟨5, _⟩ => ![2, 4, 3, 1, 8, 6, 7, 0, 5]
  | ⟨6, _⟩ => ![1, 3, 5, 4, 2, 0, 7, 8, 6]
  | ⟨7, _⟩ => ![4, 6, 8, 1, 0, 7, 5, 3, 2]
  | ⟨8, _⟩ => ![1, 3, 5, 2, 6, 8, 4, 7, 0]

private lemma tuscan9_left_inv : ∀ i k : Fin 9, tuscan9Inv i (tuscan9Row i k) = k := by
  decide

private lemma tuscan9_right_inv : ∀ i v : Fin 9, tuscan9Row i (tuscan9Inv i v) = v := by
  decide

/-- Each row of the 9×9 Tuscan square as a permutation of `Fin 9`. -/
def tuscan9Perm (i : Fin 9) : Equiv.Perm (Fin 9) where
  toFun := tuscan9Row i
  invFun := tuscan9Inv i
  left_inv := tuscan9_left_inv i
  right_inv := tuscan9_right_inv i

private lemma tuscan9_cover :
    ∀ x y : Fin 9, x ≠ y →
      ∃ i : Fin 9, ∃ k : Fin 8,
        tuscan9Row i ⟨k.1, by omega⟩ = x ∧ tuscan9Row i ⟨k.1 + 1, by omega⟩ = y := by
  decide

/-- Order-9 case of `TillsonDecompStatement`. -/
theorem tillson_decomp_nine :
    ∃ p : Fin 9 → Equiv.Perm (Fin 9),
      ∀ x y : Fin 9, x ≠ y →
        ∃ i : Fin 9, ∃ k : ℕ, ∃ hk : k + 1 < 9,
          p i ⟨k, by omega⟩ = x ∧ p i ⟨k + 1, hk⟩ = y := by
  refine ⟨tuscan9Perm, fun x y hxy => ?_⟩
  rcases tuscan9_cover x y hxy with ⟨i, k, hx, hy⟩
  exact ⟨i, k.1, by omega, hx, hy⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Tillson
