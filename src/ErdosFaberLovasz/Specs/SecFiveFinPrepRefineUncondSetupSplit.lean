import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
import ErdosFaberLovasz.Specs.SecFiveFinPrepPack
import ErdosFaberLovasz.Specs.SecFiveFinPrepMultSplit
import ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncondSplit

/-!
# Split interface for `PREP_REFINE_UNCOND_SETUP` (Sections 5.1--5.2 of Osthus--Staden)

This file isolates the two flat parallel proof subcards for
`PREP_REFINE_UNCOND_SETUP`:

* `BoundedPrepCoreStatement`: the analytic half of Sections 5.1--5.2 --
  the diregularity partition (Lemma 3.3), the reduced high-density digraph
  `R_red` (Lemma 3.5), the degree bounds (Lemma 3.4), the cleaned `ε_0`-regular
  subdigraph `G'` with pair-density capacity, and the Ore--Ryser capacity
  condition, together with the bounded cluster count `C * k ≤ M_cl` that is
  needed by the Sections 5.2--5.3 refinement stage (`k ≤ m` in Lemmas
  3.11--3.12);

* `CoreToPermCyclesStatement`: the combinatorial half of Section 5.1 --
  from such a core (with the non-degeneracy conditions `3 ≤` out- and in-support
  degree of `R_red` and capacity `≥ 1` on every edge of `R_red`) produce `T`
  two-cycle-free 1-factor permutations `σ t` in `R_red` respecting the pair
  capacities, with `T ≥ (80/100) (r/n) k / ((102/100) β₁)`.

The parent card's reduction combines these two children with the mainline
Section 5.2 carving theorem `prep_carve_from_multi` (Lemma 3.7) to obtain a
`PrepPackedSetup` with `C * S.k ≤ S.M_cl`.
-/

namespace ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncondSetupSplit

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

/-- A Section 5.1 `PrepMultiCore` enriched with the bounded cluster count
`C * k ≤ M_cl` and the non-degeneracy conditions required by the combinatorial
permutation-extraction stage. -/
structure BoundedPrepCore (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (r : ℕ) (P : S5Params) (L_req M_req C : ℕ) (ε_0 : ℝ) where
  core : PrepMultiCore V D r P L_req M_req ε_0
  hbounded : C * core.k ≤ core.M_cl
  hsupp_out : ∀ j : Fin core.k,
    3 ≤ (Finset.univ.filter (fun j' : Fin core.k => (j, j') ∈ core.R_red)).card
  hsupp_in : ∀ j : Fin core.k,
    3 ≤ (Finset.univ.filter (fun j' : Fin core.k => (j', j) ∈ core.R_red)).card
  hcap_ge_one : ∀ j j' : Fin core.k, (j, j') ∈ core.R_red →
    1 ≤ capCap P ε_0 core.G' (core.cl0 j) (core.cl0 j')

/-- **Child 1 (analytic core of Sections 5.1--5.2)**: for every good parameter
tuple and every requested `L_req`, `M_req`, `C` and `ε_0 ∈ (0, P.β₁ / 100]`,
every sufficiently large loopless `r`-regular robust `(ν, τ')`-outexpander `D`
with `r ≥ α n` admits a `BoundedPrepCore` with `C * k ≤ M_cl`. -/
def BoundedPrepCoreStatement : Prop :=
  ∀ (α τ' ν η : ℝ) (P : S5Params), GoodS5Params α τ' ν η P →
  ∀ (L_req M_req C : ℕ) (ε_0 : ℝ), 0 < ε_0 → ε_0 ≤ P.β₁ / 100 → 1 ≤ C →
  ∃ n0 : ℕ, 3 ≤ n0 ∧
  ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D → IsRobustOutExpander ν τ' D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
  Nonempty (BoundedPrepCore V D r P L_req M_req C ε_0)

/-- **Child 2 (combinatorial half of Section 5.1)**: from a `BoundedPrepCore`,
produce `T` two-cycle-free 1-factor permutations `σ t` of `Fin k` whose arcs
all lie in `R_red`, whose pair usage satisfies the pair-density capacity
`2 resRho0 P + 2 resRho1 P + P.dH2 + #{t : σ t j = j'} * P.β₁ + ε_0 ≤
pairDensity G' (cl0 j) (cl0 j')`, and with
`T ≥ (80/100) * (r/n) * k / ((102/100) * P.β₁)`. -/
def CoreToPermCyclesStatement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ)
    (P : S5Params) (L_req M_req C : ℕ) (ε_0 : ℝ),
    ∀ core : BoundedPrepCore V D r P L_req M_req C ε_0,
    ∃ (T : ℕ) (σ : Fin T → Equiv.Perm (Fin core.core.k)),
      (∀ t : Fin T, ∀ j : Fin core.core.k, (j, σ t j) ∈ core.core.R_red) ∧
      (∀ t : Fin T, ∀ j : Fin core.core.k, 3 ≤ (permOrbit (σ t) j).card) ∧
      (∀ j j' : Fin core.core.k, (j, j') ∈ core.core.R_red →
        2 * resRho0 P + 2 * resRho1 P + P.dH2 +
          ((Finset.univ.filter (fun t : Fin T => σ t j = j')).card : ℝ) * P.β₁ + ε_0 ≤
          pairDensity core.core.G' (core.core.cl0 j) (core.core.cl0 j')) ∧
      (80 / 100 : ℝ) * ((r : ℝ) / (Fintype.card V : ℝ)) * (core.core.k : ℝ) /
        ((102 / 100 : ℝ) * P.β₁) ≤ (T : ℝ)

/-- **Child 3 (Section 5.2 carving at the exact requested parameters)**: given
any good parameter tuple `P`, requested `L_req`, `M_req`, `C ≥ 1` and
`ε_req > 0`, there exist `ε_0 ∈ (0, P.β₁ / 100]` and `M_0 ≥ 3` such that every
`PrepMultiSetup` with parameters `L_req`, `max M_req M_0`, `ε_0` and bounded
cluster count `C * k ≤ M_cl` carves, via Lemma 3.7 of Osthus--Staden, into a
`PrepPackedSetup` with the requested parameters `L_req`, `M_req`, `ε_req` and
preserving the bound `C * k ≤ M_cl`. -/
def BoundedPrepPackedSetupStatement : Prop :=
  ∀ (α τ' ν η : ℝ) (P : S5Params), GoodS5Params α τ' ν η P →
  ∀ (L_req M_req C : ℕ) (ε_req : ℝ), 0 < ε_req → 1 ≤ C →
  ∃ (ε_0 : ℝ) (M_0 : ℕ), 0 < ε_0 ∧ ε_0 ≤ P.β₁ / 100 ∧ 3 ≤ M_0 ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
    ∀ multi : PrepMultiSetup V D r P L_req (max M_req M_0) ε_0,
      C * multi.k ≤ multi.M_cl →
      ∃ S : PrepPackedSetup V D r P L_req M_req ε_req, C * S.k ≤ S.M_cl

end ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncondSetupSplit
