import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild

/-!
# Split interface for `PrepPackedSetupStatement` (Sections 5.1--5.2 of Osthus--Staden)

This file isolates the two parallel proof subcards for
`EXT11_S9_C96_T95_REG_T39_DIR_APPROX_ASM_FIN_PREP_BUILD_PACK`:

* `PrepMultiSetupStatement`: regularity partition `cl0`, reduced robust
  outexpander `R_red`, cleaned subdigraph `G' ⊆ D` that is `ε_0`-regular on
  every pair of `R_red`, and `T` 2-cycle-free permutations `σ` in `R_red` with
  pair-density capacity for the five reservoir digraphs plus `T` copies of
  density `β₁` and discretization margin `ε_0`;
* `PrepCarveFromMultiStatement`: Lemma 3.7 carving of the five reservoir
  digraphs `H0p, H0m, H1p, H1m, H2` and `T` edge-disjoint `(ε_reg, β₁)`-regular
  1-factors `G_fac` from a `PrepMultiSetup`.
-/

namespace ErdosFaberLovasz.Specs.SecFiveFinPrepPack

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

/-- Output of the regularity partition, reduced expander, and 2-cycle-free
1-factorization stage (before Lemma 3.7 carving). -/
structure PrepMultiSetup (V : Type) [Fintype V] [DecidableEq V]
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
  T : ℕ
  σ : Fin T → Equiv.Perm (Fin k)
  hσ_R : ∀ t : Fin T, ∀ j : Fin k, (j, σ t j) ∈ R_red
  hσ_cyc : ∀ t : Fin T, ∀ j : Fin k, 3 ≤ (permOrbit (σ t) j).card
  hcap : ∀ j j' : Fin k, (j, j') ∈ R_red →
    2 * resRho0 P + 2 * resRho1 P + P.dH2 +
      ((Finset.univ.filter (fun t : Fin T => σ t j = j')).card : ℝ) * P.β₁ + ε_0 ≤
      pairDensity G' (cl0 j) (cl0 j')
  hT_ge : (80 / 100 : ℝ) * ((r : ℝ) / (Fintype.card V : ℝ)) * (k : ℝ) / ((102 / 100 : ℝ) * P.β₁) ≤ (T : ℝ)

/-- Child 1: regularity partition, reduced expander, and 2-cycle-free 1-factors
with capacity for the five reservoir digraphs. -/
def PrepMultiSetupStatement : Prop :=
  ∀ (α τ' ν η : ℝ) (P : S5Params), GoodS5Params α τ' ν η P →
  ∀ (L_req M_req : ℕ) (ε_0 : ℝ), 0 < ε_0 → ε_0 ≤ P.β₁ / 100 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧
  ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D → IsRobustOutExpander ν τ' D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
  Nonempty (PrepMultiSetup V D r P L_req M_req ε_0)

/-- Child 2: Lemma 3.7 carving of the five reservoir digraphs and `T` regular
1-factors from a `PrepMultiSetup`. -/
def PrepCarveFromMultiStatement : Prop :=
  ∀ (α τ' ν η : ℝ) (P : S5Params), GoodS5Params α τ' ν η P →
  ∀ ε_req : ℝ, 0 < ε_req →
  ∃ (ε_0 : ℝ) (M_0 : ℕ), 0 < ε_0 ∧ ε_0 ≤ P.β₁ / 100 ∧ 3 ≤ M_0 ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r L_req M_req : ℕ),
    M_0 ≤ M_req →
    PrepMultiSetup V D r P L_req M_req ε_0 →
    Nonempty (PrepPackedSetup V D r P L_req M_req ε_req)

end ErdosFaberLovasz.Specs.SecFiveFinPrepPack
