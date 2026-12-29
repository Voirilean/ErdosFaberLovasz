import ErdosFaberLovasz.Specs.Kahn46
import ErdosFaberLovasz.Specs.Kahn46Aux
import ErdosFaberLovasz.Impl.Thm61.Kahn46LargeDegree
import ErdosFaberLovasz.Impl.Thm61.Kahn46Greedy

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46List

open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Kahn46
open ErdosFaberLovasz.Specs.Kahn46Aux

theorem kahn46_list : KahnListColouring := by
  intro alpha halpha r hr
  obtain ⟨d0, hd0, hlarge⟩ := ErdosFaberLovasz.Impl.Thm61.Kahn46LargeDegree.kahn46_large alpha halpha r hr
  let D0 : ℕ := r * d0 + 1
  refine ⟨D0, ?_, ?_⟩
  · dsimp [D0]
    omega
  · intro D hD V instF instD H hlin hsize hdegree lists hlists
    let d : ℕ := maxDegree H
    by_cases hlargeD : d0 ≤ d
    · have hdD : d ≤ D := hdegree
      have hlistsd : ∀ e, (1 + alpha) * (d : ℝ) ≤ ((lists e).card : ℝ) := by
        intro e
        have hmul : (1 + alpha) * (d : ℝ) ≤ (1 + alpha) * (D : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hdD) (by linarith)
        exact le_trans hmul (hlists e)
      exact hlarge d hlargeD H hlin hsize rfl lists hlistsd
    · have hsmall : maxDegree H ≤ d0 := by
        dsimp [d]
        omega
      have hlistsStrong :
          ∀ e, ((r * d0 + 1 : ℕ) : ℝ) ≤ ((lists e).card : ℝ) := by
        intro e
        have hbaseNat : r * d0 + 1 ≤ D := by
          simpa [D0] using hD
        have hbaseReal : ((r * d0 + 1 : ℕ) : ℝ) ≤ (D : ℝ) := by
          exact_mod_cast hbaseNat
        have hDnonneg : (0 : ℝ) ≤ (D : ℝ) := by positivity
        calc
          ((r * d0 + 1 : ℕ) : ℝ) ≤ (D : ℝ) := hbaseReal
          _ ≤ (1 + alpha) * (D : ℝ) := by
            nlinarith [mul_nonneg (le_of_lt halpha) hDnonneg]
          _ ≤ ((lists e).card : ℝ) := hlists e
      exact ErdosFaberLovasz.Impl.Thm61.Kahn46Greedy.kahn46_greedy
        r hr d0 H hlin hsize hsmall lists hlistsStrong

end ErdosFaberLovasz.Impl.Thm61.Kahn46List
