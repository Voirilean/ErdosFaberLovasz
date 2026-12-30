import Mathlib
import ErdosFaberLovasz.Specs.SecFiveFinPrepPack

/-!
# Split interface for `PrepMultiSetupStatement` (Section 5.1 of Osthus--Staden)

This file isolates the two parallel proof subcards for
`EXT11_S9_C96_T95_REG_T39_DIR_APPROX_ASM_FIN_PREP_BUILD_MULT`:

* `PrepMultiCoreStatement`: the analytic half of Section 5.1 -- the diregularity
  partition `cl0` into `k >= max 3 L_req` clusters of common size `M_cl >= M_req`
  covering at least `98/100` of `V`, the reduced high-density digraph `R_red`
  (a robust `(P.νR, P.τR)`-outexpander of minimum semidegree at least
  `P.αR * k`), the cleaned subdigraph `G' ⊆ D` which is `ε_0`-regular on the
  pairs of `R_red` with pair density at least `2 resRho0 P + 2 resRho1 P +
  P.dH2 + ε_0`, together with the Ore--Ryser / Gale--Ryser capacity condition
  on the pair-capacity multigraph `capCap` which is necessary and sufficient
  for the existence of a spanning `T`-regular sub-multidigraph.

* `PrepMultiPermStatement`: the combinatorial half of Section 5.1 -- given such
  a core and the capacity condition, produce `T` two-cycle-free 1-factor
  permutations `σ t` of `Fin k` whose arcs all lie in `R_red`, whose cycles all
  have length at least `3`, and which use every pair `(j, j') ∈ R_red` at most
  `capCap P ε_0 G' (cl0 j) (cl0 j')` times, with
  `T ≥ (80/100) * (r/n) * k / ((102/100) * P.β₁)`.

The capacity
`capCap P ε_0 G' A B = ⌊(pairDensity G' A B - (2 resRho0 P + 2 resRho1 P +
P.dH2 + ε_0)) / P.β₁⌋`
is chosen exactly so that a pair used at most that many times satisfies the
pair-density capacity `hcap` of `PrepMultiSetup`.
-/

namespace ErdosFaberLovasz.Specs.SecFiveFinPrepMultSplit

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
open ErdosFaberLovasz.Specs.SecFiveFinPrepPack

/-- Total density offset required on every pair of the reduced digraph. -/
noncomputable def capShift (P : S5Params) (ε_0 : ℝ) : ℝ :=
  2 * resRho0 P + 2 * resRho1 P + P.dH2 + ε_0

/-- Multiplicity of the pair `(A, B)` available to the 1-factor permutations. -/
noncomputable def capCap {V : Type} [Fintype V] [DecidableEq V] (P : S5Params) (ε_0 : ℝ)
    (G' : Finset (V × V)) (A B : Finset V) : ℕ :=
  Nat.floor ((pairDensity G' A B - capShift P ε_0) / P.β₁)

/-- Data of the Section 5.1 skeleton: the regularity partition, the reduced
robust outexpander, the cleaned `ε_0`-regular subdigraph, the pair-density
capacity on the pairs of `R_red`, and the capacity (Ore--Ryser) condition
for a spanning regular sub-multidigraph of the capacity multigraph. -/
structure PrepMultiCore (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (r : ℕ) (P : S5Params) (L_req M_req : ℕ) (ε_0 : ℝ) where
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
  hcap_or : ∀ (X Y : Finset (Fin k)), X.card + Y.card > k →
    ((80 / 100 : ℝ) * ((r : ℝ) / (Fintype.card V : ℝ)) * (k : ℝ) /
        ((102 / 100 : ℝ) * P.β₁)) *
      ((X.card + Y.card - k : ℕ) : ℝ) ≤
      ((∑ x ∈ X, ∑ y ∈ Y, capCap P ε_0 G' (cl0 x) (cl0 y) : ℕ) : ℝ)

/-- Child 1 (analytic half of Section 5.1): the regularity partition, the
reduced robust outexpander `R_red`, the cleaned `ε_0`-regular subdigraph `G'`
with the pair-density capacity, and the Ore--Ryser capacity condition. -/
def PrepMultiCoreStatement : Prop :=
  ∀ (α τ' ν η : ℝ) (P : S5Params), GoodS5Params α τ' ν η P →
  ∀ (L_req M_req : ℕ) (ε_0 : ℝ), 0 < ε_0 → ε_0 ≤ P.β₁ / 100 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧
  ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D → IsRobustOutExpander ν τ' D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
  Nonempty (PrepMultiCore V D r P L_req M_req ε_0)

/-- Child 2 (combinatorial half of Section 5.1): from a Section 5.1 core,
produce `T` two-cycle-free 1-factor permutations in `R_red` respecting the
pair capacities, with the counting bound `hT_ge`. -/
def PrepMultiPermStatement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ)
    (P : S5Params) (L_req M_req : ℕ) (ε_0 : ℝ)
    (core : PrepMultiCore V D r P L_req M_req ε_0),
    ∃ (T : ℕ) (σ : Fin T → Equiv.Perm (Fin core.k)),
      (∀ (t : Fin T) (j : Fin core.k), (j, σ t j) ∈ core.R_red) ∧
      (∀ (t : Fin T) (j : Fin core.k), 3 ≤ (permOrbit (σ t) j).card) ∧
      (∀ j j' : Fin core.k, (j, j') ∈ core.R_red →
        2 * resRho0 P + 2 * resRho1 P + P.dH2 +
          ((Finset.univ.filter (fun t : Fin T => σ t j = j')).card : ℝ) * P.β₁ + ε_0 ≤
          pairDensity core.G' (core.cl0 j) (core.cl0 j')) ∧
      (80 / 100 : ℝ) * ((r : ℝ) / (Fintype.card V : ℝ)) * (core.k : ℝ) /
        ((102 / 100 : ℝ) * P.β₁) ≤ (T : ℝ)

end ErdosFaberLovasz.Specs.SecFiveFinPrepMultSplit
