import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux

/-!
# Paper-faithful Section 5 split interface for Osthus--Staden (V2)

Defines `GoodS5ParamsV2`, replacing the previously refuted `10 * P.β₂ ≤ P.β₁`
constraint with the paper-faithful condition `8 ≤ P.α_42 * (P.p : ℝ)`, together
with the two clean Section 5 stage propositions:
- `BalCertExistenceV2Statement` (Sections 5.1--5.8)
- `SliceMergeV2Statement` (Sections 5.9--5.11)
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoV2

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux

/-- Paper-faithful Section 5.1 parameter validity:
1. `ValidS5Params α τ' ν η P`,
2. nonlinear Lemma 4.2 smallness `100 * eps12 P.epsBal ≤ P.α_42 * (P.β₂ - eps12 P.epsBal)`,
3. prime-size deletion budget `8 ≤ P.α_42 * (P.p : ℝ)` (which yields
   `(1 - α_42) * p ≤ (1 - α_42 / 2) * (p - 4)`, allowing `β₂ ≈ β₁` and
   `κ / (p - 4) + 1 ≤ β₁ * m / p` for large `m`). -/
def GoodS5ParamsV2 (α τ' ν η : ℝ) (P : S5Params) : Prop :=
  ValidS5Params α τ' ν η P ∧
  100 * eps12 P.epsBal ≤ P.α_42 * (P.β₂ - eps12 P.epsBal) ∧
  8 ≤ P.α_42 * (P.p : ℝ)

/-- **Sections 5.1--5.8 of Osthus--Staden (V2)**: existence of a balanced slice
certificate `BalCert V D r η P m_min` for a parameter tuple `P` satisfying
`GoodS5ParamsV2 α τ ν η P`. -/
def BalCertExistenceV2Statement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∃ P : S5Params, GoodS5ParamsV2 α τ ν η P ∧
  ∀ m_min : ℕ,
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
    IsDigraphRegular D r →
    Nonempty (BalCert V D r η P m_min)

/-- **Sections 5.9--5.11 of Osthus--Staden (V2)**: from `GoodS5ParamsV2` and a
balanced slice certificate `BalCert V D r η P m_min` with sufficiently large
`m_min`, produce at least `(1 - η) r` pairwise edge-disjoint directed Hamilton
cycles of `D`. -/
def SliceMergeV2Statement : Prop :=
  ∀ (α τ' ν η : ℝ) (P : S5Params),
    GoodS5ParamsV2 α τ' ν η P →
    ∃ m0 : ℕ,
    ∀ (m_min : ℕ), m0 ≤ m_min →
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (D : Finset (V × V)) (r : ℕ),
      IsLooplessDigraph D →
      BalCert V D r η P m_min →
      ∃ k : ℕ, (1 - η) * (r : ℝ) ≤ (k : ℝ) ∧ k ≤ r ∧
        ∃ C : Fin k → Finset (V × V),
          (∀ i, IsDirHamiltonCycle D (C i)) ∧
          (∀ i j, i ≠ j → Disjoint (C i) (C j))

end ErdosFaberLovasz.Specs.Thm39DirKoV2
