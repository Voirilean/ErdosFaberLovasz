import Mathlib
import ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncondSetupSplit

/-!
# Split interface for `PREP_REFINE_UNCOND_CORE`

Decomposes the analytic bounded multi-setup core of Sections 5.1--5.2 of
Osthus--Staden into two flat parallel proof subcards:

* `AnalyticCoreStatement`: diregularity partition, reduced high-density
  outexpander, cleaned `ε_0`-regular subdigraph with pair-density lower bound
  `capShift + β₁`, support degrees at least 3, and the bounded cluster count
  `C * k ≤ M_cl`;
* `RyserCapacityStatement`: the Ore--Ryser capacity inequality `hcap_or` on
  the capacity multigraph `capCap` associated with any analytic core.
-/

namespace ErdosFaberLovasz.Specs.SecFiveFinPrepRefineCoreSplit

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
open ErdosFaberLovasz.Specs.SecFiveFinPrepPack
open ErdosFaberLovasz.Specs.SecFiveFinPrepMultSplit
open ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncondSetupSplit

/-- The analytic half of a bounded Section 5.1 `PrepMultiCore`: all data of
`PrepMultiCore` except the Ore--Ryser inequality, together with the
strengthened pair-density bound `capShift + β₁` on the reduced pairs, the
support degree requirements, and the bounded cluster count `C * k ≤ M_cl`. -/
structure PrepCoreAnalytic (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (r : ℕ) (P : S5Params) (L_req M_req C : ℕ) (ε_0 : ℝ) where
  k : ℕ
  hk3 : 3 ≤ k
  hk_min : L_req ≤ k
  M_cl : ℕ
  hM_pos : 0 < M_cl
  hM_min : M_req ≤ M_cl
  cl0 : Fin k → Finset V
  hcl0_card : ∀ j : Fin k, (cl0 j).card = M_cl
  hcl0_disj : ∀ j j' : Fin k, j ≠ j' → Disjoint (cl0 j) (cl0 j')
  hcover_large : (98 / 100 : ℝ) * (Fintype.card V : ℝ) ≤ ((k * M_cl : ℕ) : ℝ)
  R_red : Finset (Fin k × Fin k)
  hRred_loop : IsLooplessDigraph R_red
  hRred_exp : IsRobustOutExpander P.νR P.τR R_red
  hRred_deg : ∀ j : Fin k,
    P.αR * (k : ℝ) ≤ (dOut R_red j : ℝ) ∧ P.αR * (k : ℝ) ≤ (dIn R_red j : ℝ)
  G' : Finset (V × V)
  hG'_sub : G' ⊆ D
  hG'_reg : ∀ j j' : Fin k, (j, j') ∈ R_red → IsEpsRegular ε_0 G' (cl0 j) (cl0 j')
  hdens : ∀ j j' : Fin k, (j, j') ∈ R_red →
    2 * resRho0 P + 2 * resRho1 P + P.dH2 + ε_0 ≤ pairDensity G' (cl0 j) (cl0 j')
  hdens_plus : ∀ j j' : Fin k, (j, j') ∈ R_red →
    2 * resRho0 P + 2 * resRho1 P + P.dH2 + ε_0 + P.β₁ ≤
      pairDensity G' (cl0 j) (cl0 j')
  hbounded : C * k ≤ M_cl
  hsupp_out : ∀ j : Fin k,
    3 ≤ (Finset.univ.filter (fun j' : Fin k => (j, j') ∈ R_red)).card
  hsupp_in : ∀ j : Fin k,
    3 ≤ (Finset.univ.filter (fun j' : Fin k => (j', j) ∈ R_red)).card

/-- Ore--Ryser / Gale--Ryser capacity inequality for an analytic core. -/
def RyserCapacity {V : Type} [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (r : ℕ) (P : S5Params) (L_req M_req C : ℕ) (ε_0 : ℝ)
    (a : PrepCoreAnalytic V D r P L_req M_req C ε_0) : Prop :=
  ∀ X Y : Finset (Fin a.k), X.card + Y.card > a.k →
    ((80 / 100 : ℝ) * ((r : ℝ) / (Fintype.card V : ℝ)) * (a.k : ℝ) /
        ((102 / 100 : ℝ) * P.β₁)) *
      ((X.card + Y.card - a.k : ℕ) : ℝ) ≤
      ((∑ x ∈ X, ∑ y ∈ Y, capCap P ε_0 a.G' (a.cl0 x) (a.cl0 y) : ℕ) : ℝ)

/-- **Child 1 (analytic core)**: from a good parameter tuple and an admissible
large regular robust outexpander, construct the diregularity partition, the
reduced high-density outexpander, the cleaned `ε_0`-regular subdigraph with
pair-density capacity `capShift + β₁`, the support degree bounds, and the
bounded cluster count `C * k ≤ M_cl`. -/
def AnalyticCoreStatement : Prop :=
  ∀ (α τ' ν η : ℝ) (P : S5Params), GoodS5Params α τ' ν η P →
  ∀ (L_req M_req C : ℕ) (ε_0 : ℝ), 0 < ε_0 → ε_0 ≤ P.β₁ / 100 → 1 ≤ C →
  ∃ n0 : ℕ, 3 ≤ n0 ∧
  ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D → IsRobustOutExpander ν τ' D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
  Nonempty (PrepCoreAnalytic V D r P L_req M_req C ε_0)

/-- **Child 2 (Ore--Ryser capacity condition)**: every analytic core satisfies
the Ore--Ryser capacity inequality on the capacity multigraph `capCap`. -/
def RyserCapacityStatement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (r : ℕ) (P : S5Params) (L_req M_req C : ℕ) (ε_0 : ℝ)
    (a : PrepCoreAnalytic V D r P L_req M_req C ε_0),
    RyserCapacity D r P L_req M_req C ε_0 a

end ErdosFaberLovasz.Specs.SecFiveFinPrepRefineCoreSplit
