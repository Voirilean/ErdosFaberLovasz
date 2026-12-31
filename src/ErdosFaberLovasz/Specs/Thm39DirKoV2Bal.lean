import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39DirKoV2

/-!
# Split interface for `BalCertExistenceV2Statement` (Sections 5.1--5.8)

Separates Section 5.1 parameter selection (`BalParamV2Statement`) from the
Sections 5.1--5.8 balanced slice construction (`BalBuildV2Statement`) under
the strengthened paper-faithful parameter regime `GoodS5ParamsV2Bal`.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoV2Bal

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoV2

/-- Paper-faithful Section 5.1 parameter regime for Sections 5.1--5.8:
strengthens `GoodS5ParamsV2` with
1. `τ ≤ α / 600` and reduced-digraph compatibility (`4 * νR ≤ ν`, `3 * τ ≤ τR`, `αR ≤ α / 2`),
2. slice-counting compatibility `(1 - η / 2) * β₁ ≤ (1 - α_42) * (β₂ - eps12 epsBal)`,
3. exceptional-set smallness `P.γ ≤ η * α * ν / 100000` and
   `1000 * P.γ ≤ P.α'_42 * (P.β₂ - eps12 P.epsBal)`,
4. global smallness of all slice/reservoir parameters relative to `η * α * ν`. -/
def GoodS5ParamsV2Bal (α τ ν η : ℝ) (P : S5Params) : Prop :=
  GoodS5ParamsV2 α τ ν η P ∧
  τ ≤ α / 600 ∧
  4 * P.νR ≤ ν ∧
  3 * τ ≤ P.τR ∧
  P.αR ≤ α / 2 ∧
  (1 - η / 2) * P.β₁ ≤ (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) ∧
  P.γ ≤ η * α * ν / 100000 ∧
  1000 * P.γ ≤ P.α'_42 * (P.β₂ - eps12 P.epsBal) ∧
  P.β₁ + P.β₂ + P.dH3 + P.epsBal + P.epsS + P.dH2 + P.εH2 + P.α'_42 + P.α_42
    ≤ η * α * ν / 1000

/-- **Section 5.1 (V2)**: existence of `τ ∈ (0,1)` and `P : S5Params` satisfying
`GoodS5ParamsV2Bal α τ ν η P`. -/
def BalParamV2Statement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∃ P : S5Params, GoodS5ParamsV2Bal α τ ν η P

/-- **Sections 5.1--5.8 (V2)**: construction of `BalCert V D r η P m_min` for a
fixed parameter tuple `P` satisfying `GoodS5ParamsV2Bal α τ ν η P`. -/
def BalBuildV2Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV2Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ D : Finset (V × V), IsLooplessDigraph D →
      IsRobustOutExpander ν τ D →
    ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
      IsDigraphRegular D r →
      Nonempty (BalCert V D r η P m_min)

end ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
