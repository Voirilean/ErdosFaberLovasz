import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39DirKoV2
import ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
import ErdosFaberLovasz.Specs.Thm39DirKoV2BalBuild
import ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedSplit

/-!
# Strengthened V3 split interface for `BalCertExistenceV2Statement` (Sections 5.1--5.8)

Strengthens `GoodS5ParamsV2Bal` to `GoodS5ParamsV3Bal` by adding the higher-order
`ν`-smallness bounds (`P.β₁ ≪ ν^4`, `10000 * P.β₁ ≤ P.dH2 * ν^3`,
`η * α^2 * ν^2 / 1000000 ≤ P.dH2`, and `1000 * P.γ ≤ balDeltaRed α τ ν η P`)
required by Osthus--Staden Section 5.1 and Lemma 4.1, and splits
`BalCertExistenceV2Statement` into three flat children reusing the already-verified
mainline Sections 5.6--5.7 theorem `attach_red_v2`:
1. `BalParamV3Statement` (`V3_BAL_PARAM`): Section 5.1 parameter selection.
2. `PrepV3Statement` (`V3_BAL_PREP`): Sections 5.1--5.5 `PrepCertV2` construction.
3. `BalanceV3Statement` (`V3_BAL_BALANCE`): Sections 5.8--5.9 `RedCertV2 → BalCert`.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoV3Bal

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoV2
open ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalBuild
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedSplit

/-- Strengthened paper-faithful Section 5.1 parameter regime for Sections 5.1--5.8:
adds higher-order `ν`-smallness of `P.β₁` and slice parameters (fixing the
`(X, Y, Z)` robust out-expander counterexample and ensuring Lemma 4.1 density
slack), `P.dH2` lower bound matching `balDH2`, and `P.γ` smallness relative to
`balDeltaRed`. -/
def GoodS5ParamsV3Bal (α τ ν η : ℝ) (P : S5Params) : Prop :=
  GoodS5ParamsV2Bal α τ ν η P ∧
  P.β₁ + P.β₂ + P.dH3 + P.epsBal + P.epsS + P.α'_42 + P.α_42
    ≤ η * α ^ 2 * ν ^ 4 / 100000 ∧
  10000 * P.β₁ ≤ P.dH2 * ν ^ 3 ∧
  η * α ^ 2 * ν ^ 2 / 1000000 ≤ P.dH2 ∧
  1000 * P.γ ≤ balDeltaRed α τ ν η P

/-- **Child 1 (Section 5.1, V3)**: existence of `τ ∈ (0, 1)` and `P : S5Params`
satisfying `GoodS5ParamsV3Bal α τ ν η P`. -/
def BalParamV3Statement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∃ P : S5Params, GoodS5ParamsV3Bal α τ ν η P

/-- **Child 2 (Sections 5.1--5.5, V3)**: construct `PrepCertV2` for fixed
`GoodS5ParamsV3Bal α τ ν η P`. -/
def PrepV3Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV3Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ D : Finset (V × V), IsLooplessDigraph D →
      IsRobustOutExpander ν τ D →
    ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
      IsDigraphRegular D r →
      Nonempty (PrepCertV2 V D α τ ν η r P m_min)

/-- **Child 3 (Sections 5.8--5.9, V3)**: balance any `RedCertV2` into `BalCert`
under `GoodS5ParamsV3Bal α τ ν η P`. -/
def BalanceV3Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV3Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
      IsLooplessDigraph D →
      RedCertV2 V D α τ ν η r P m_min →
      Nonempty (BalCert V D r η P m_min)

end ErdosFaberLovasz.Specs.Thm39DirKoV3Bal
