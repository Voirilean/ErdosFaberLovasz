import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep

/-!
# Split interface for `BuildStageStatement` (Sections 5.1--5.3 of Osthus--Staden)

This file isolates the two parallel proof subcards for
`EXT11_S9_C96_T95_REG_T39_DIR_APPROX_ASM_FIN_PREP_BUILD`:

* `PrepPackedSetupStatement` (Sections 5.1--5.2): regularity partition, reduced
  robust outexpander `R_red`, five pairwise-disjoint regular reservoir digraphs
  `H0p, H0m, H1p, H1m, H2`, and `T` edge-disjoint `(ε_reg, β₁)`-regular
  1-factors `G_fac` along `R_red`-cycles `σ`;
* `BlockSliceExtractionStatement` (Section 5.3): subcluster refinement into
  `q` blocks of even size `m = 2 ⌊M_cl / (2 q)⌋` producing `q^2 T` pairwise
  edge-disjoint `FullPrepSlice` instances on which the reservoir digraphs are
  superregular.
-/

namespace ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep

/-- Regularity error parameter `ε_R` of the thin reservoir digraphs. -/
noncomputable def resEpsR (P : S5Params) : ℝ := (P.β₂ - eps12 P.epsBal) / 100

/-- Density parameter `ρ_0` of `H_0^+` and `H_0^-`. -/
noncomputable def resRho0 (P : S5Params) : ℝ := 3 * (P.β₂ - eps12 P.epsBal)

/-- Density parameter `ρ_1` of `H_1^+` and `H_1^-`. -/
noncomputable def resRho1 (P : S5Params) : ℝ := 3 * (P.β₂ - eps12 P.epsBal)

/-- Output of the packed regularity, reservoir, and 1-factor stage (Sections 5.1--5.2). -/
structure PrepPackedSetup (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (r : ℕ) (P : S5Params) (L_req M_req : ℕ) (ε_req : ℝ) where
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
  H0p : Finset (V × V)
  H0m : Finset (V × V)
  H1p : Finset (V × V)
  H1m : Finset (V × V)
  H2 : Finset (V × V)
  hHsub : H0p ⊆ D ∧ H0m ⊆ D ∧ H1p ⊆ D ∧ H1m ⊆ D ∧ H2 ⊆ D
  hHsep : (Disjoint H0p H0m) ∧ (Disjoint H0p H1p) ∧ (Disjoint H0p H1m) ∧
    (Disjoint H0p H2) ∧ (Disjoint H0m H1p) ∧ (Disjoint H0m H1m) ∧
    (Disjoint H0m H2) ∧ (Disjoint H1p H1m) ∧ (Disjoint H1p H2) ∧ (Disjoint H1m H2)
  ε_reg : ℝ
  hε_pos : 0 < ε_reg
  hε_le : ε_reg ≤ ε_req
  hH0p_reg : ∀ j j' : Fin k, (j, j') ∈ R_red →
    IsEpsDRegular ε_reg (resRho0 P) H0p (cl0 j) (cl0 j')
  hH0m_reg : ∀ j j' : Fin k, (j, j') ∈ R_red →
    IsEpsDRegular ε_reg (resRho0 P) H0m (cl0 j) (cl0 j')
  hH1p_reg : ∀ j j' : Fin k, (j, j') ∈ R_red →
    IsEpsDRegular ε_reg (resRho1 P) H1p (cl0 j) (cl0 j')
  hH1m_reg : ∀ j j' : Fin k, (j, j') ∈ R_red →
    IsEpsDRegular ε_reg (resRho1 P) H1m (cl0 j) (cl0 j')
  hH2_reg : ∀ j j' : Fin k, (j, j') ∈ R_red →
    IsEpsDRegular ε_reg P.dH2 H2 (cl0 j) (cl0 j')
  T : ℕ
  σ : Fin T → Equiv.Perm (Fin k)
  hσ_R : ∀ t : Fin T, ∀ j : Fin k, (j, σ t j) ∈ R_red
  hσ_cyc : ∀ t : Fin T, ∀ j : Fin k, 3 ≤ (permOrbit (σ t) j).card
  G_fac : Fin T → Finset (V × V)
  hGfac_sub : ∀ t : Fin T, G_fac t ⊆ D
  hGfac_disj_res : ∀ t : Fin T, Disjoint (G_fac t) (H0p ∪ H0m ∪ H1p ∪ H1m ∪ H2)
  hGfac_disj : ∀ t t' : Fin T, t ≠ t' → Disjoint (G_fac t) (G_fac t')
  hGfac_reg : ∀ t : Fin T, ∀ j : Fin k,
    IsEpsDRegular ε_reg P.β₁ (G_fac t) (cl0 j) (cl0 (σ t j))
  hT_ge : (80 / 100 : ℝ) * ((r : ℝ) / (Fintype.card V : ℝ)) * (k : ℝ) / ((102 / 100 : ℝ) * P.β₁) ≤ (T : ℝ)

/-- Child 1: packed regularity partition, reservoir digraphs, and regular 1-factors. -/
def PrepPackedSetupStatement : Prop :=
  ∀ (α τ' ν η : ℝ) (P : S5Params), GoodS5Params α τ' ν η P →
  ∀ (L_req M_req : ℕ) (ε_req : ℝ), 0 < ε_req →
  ∃ n0 : ℕ, 3 ≤ n0 ∧
  ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D → IsRobustOutExpander ν τ' D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
  Nonempty (PrepPackedSetup V D r P L_req M_req ε_req)

/-- Child 2: block refinement and slice extraction with reservoir superregularity. -/
def BlockSliceExtractionStatement : Prop :=
  ∀ (α τ' ν η : ℝ) (P : S5Params), GoodS5Params α τ' ν η P →
  ∀ (L_min q : ℕ), 1 ≤ q → (q : ℝ) ≤ 95 / (100 * (1 - P.γ)) →
  ∃ (ε_req : ℝ) (M_req : ℕ), 0 < ε_req ∧ 3 ≤ M_req ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r L_req : ℕ),
    L_min ≤ L_req →
    ∀ (S : PrepPackedSetup V D r P L_req M_req ε_req),
    let m := 2 * (S.M_cl / (2 * q))
    ∃ slices : Fin (q * q * S.T) → FullPrepSlice V D m L_min P,
      (∀ i j : Fin (q * q * S.T), i ≠ j → Disjoint (slices i).G (slices j).G) ∧
      (∀ i : Fin (q * q * S.T),
        Disjoint (slices i).G (S.H0p ∪ S.H0m ∪ S.H1p ∪ S.H1m ∪ S.H2)) ∧
      (∀ (i : Fin (q * q * S.T)) (j : Fin (slices i).k) (t t' : Fin 2),
        IsSuperregular (resEpsR P) (resRho0 P) S.H0p
          ((slices i).cl2 j t) ((slices i).cl2 ((slices i).σ j) t')) ∧
      (∀ (i : Fin (q * q * S.T)) (j : Fin (slices i).k) (t t' : Fin 2),
        IsSuperregular (resEpsR P) (resRho0 P) S.H0m
          ((slices i).cl2 j t) ((slices i).cl2 ((slices i).σ j) t')) ∧
      (∀ (i : Fin (q * q * S.T)) (j : Fin (slices i).k),
        IsSuperregular (resEpsR P) (resRho1 P) S.H1p
          ((slices i).cl j) ((slices i).cl ((slices i).σ j))) ∧
      (∀ (i : Fin (q * q * S.T)) (j : Fin (slices i).k),
        IsSuperregular (resEpsR P) (resRho1 P) S.H1m
          ((slices i).cl j) ((slices i).cl ((slices i).σ j))) ∧
      (∀ (i : Fin (q * q * S.T)) (j j' : Fin (slices i).k),
        (j, j') ∈ (slices i).R_red → ∀ t t' : Fin 2,
          IsEpsDRegular P.εH2 P.dH2 S.H2
            ((slices i).cl2 j t) ((slices i).cl2 j' t'))

end ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
