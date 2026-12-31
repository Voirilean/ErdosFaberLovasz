import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39DirKoTrueS5Stages

/-!
# Balanced certificate existence interface for Osthus--Staden Sections 5.1--5.8

Defines `BalCertExistenceStatement`: the existential Sections 5.1--5.8
construction producing a `BalCert` for a parameter tuple `P : S5Params`
satisfying `GoodS5ParamsTrue α τ ν η P`.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoBalSplit

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoTrueS5Stages

/-- **Sections 5.1--5.8 of Osthus--Staden**: for every `α ∈ (0,1)` there is
`τ ∈ (0,1)` such that for every `0 < ν ≤ τ` and `η ∈ (0,1)` there is a valid
parameter tuple `P : S5Params` satisfying `GoodS5ParamsTrue α τ ν η P` so that
every sufficiently large loopless `r`-regular robust `(ν, τ)`-outexpander
digraph `D` with `r ≥ α n` admits a balanced slice certificate
`BalCert V D r η P m_min`. -/
def BalCertExistenceStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∃ P : S5Params, GoodS5ParamsTrue α τ ν η P ∧
  ∀ m_min : ℕ,
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
    IsDigraphRegular D r →
    Nonempty (BalCert V D r η P m_min)

end ErdosFaberLovasz.Specs.Thm39DirKoBalSplit
