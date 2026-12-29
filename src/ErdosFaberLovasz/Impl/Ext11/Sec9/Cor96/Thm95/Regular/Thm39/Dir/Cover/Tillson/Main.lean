import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirCoverAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Tillson.Even
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Tillson.Odd9
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Tillson.OddMod4Eq3
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Tillson.OddDoubling

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Tillson

/-- Helper: transport a Tuscan square decomposition across equal orders `m₁ = m₂`. -/
private lemma tillson_cast {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (hp : ∃ p : Fin m₁ → Equiv.Perm (Fin m₁),
      ∀ x y : Fin m₁, x ≠ y →
        ∃ i : Fin m₁, ∃ k : ℕ, ∃ hk : k + 1 < m₁,
          p i ⟨k, by omega⟩ = x ∧ p i ⟨k + 1, hk⟩ = y) :
    ∃ p : Fin m₂ → Equiv.Perm (Fin m₂),
      ∀ x y : Fin m₂, x ≠ y →
        ∃ i : Fin m₂, ∃ k : ℕ, ∃ hk : k + 1 < m₂,
          p i ⟨k, by omega⟩ = x ∧ p i ⟨k + 1, hk⟩ = y := by
  subst h; exact hp

/-- Every odd `m ≥ 7` admits a Tuscan square (Hamiltonian path decomposition of the complete
directed graph on `m` vertices). -/
theorem tillson_decomp_odd (m : ℕ) (hm : 7 ≤ m) (hodd : Odd m) :
    ∃ p : Fin m → Equiv.Perm (Fin m),
      ∀ x y : Fin m, x ≠ y →
        ∃ i : Fin m, ∃ k : ℕ, ∃ hk : k + 1 < m,
          p i ⟨k, by omega⟩ = x ∧ p i ⟨k + 1, hk⟩ = y := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h9 : m = 9
    · exact tillson_cast h9.symm tillson_decomp_nine
    · by_cases hmod3 : m % 4 = 3
      · let k := (m - 3) / 4
        have hk : 1 ≤ k := by dsimp only [k]; omega
        have heq : 4 * k + 3 = m := by dsimp only [k]; omega
        exact tillson_cast heq (tillson_decomp_4k3 k hk)
      · have hm13 : 13 ≤ m := by
          rcases hodd with ⟨t, rfl⟩
          omega
        let q := (m - 1) / 4
        have hq : 3 ≤ q := by dsimp only [q]; omega
        have heq : 4 * q + 1 = m := by
          rcases hodd with ⟨t, rfl⟩
          dsimp only [q]; omega
        have hlt : 2 * q + 1 < m := by omega
        have hge7 : 7 ≤ 2 * q + 1 := by omega
        have hodd_sub : Odd (2 * q + 1) := ⟨q, rfl⟩
        have hsub := ih (2 * q + 1) hlt hge7 hodd_sub
        exact tillson_cast heq (tillson_decomp_double q (by omega) hsub)

/-- Tillson's decomposition theorem (1980): for every `m ≥ 8`, the complete directed graph on
`Fin m` decomposes into `m` directed Hamiltonian paths. -/
theorem tillson_decomp :
    ErdosFaberLovasz.Specs.Thm39DirCoverAux.TillsonDecompStatement := by
  intro m hm
  rcases Nat.even_or_odd m with heven | hodd
  · exact tillson_decomp_even m hm heven
  · exact tillson_decomp_odd m (by omega) hodd

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Tillson
