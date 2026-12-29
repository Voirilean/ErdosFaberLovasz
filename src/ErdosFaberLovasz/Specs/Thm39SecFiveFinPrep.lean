import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux

/-!
# Sections 5.1--5.3 of Osthus--Staden: split interface for `FullPrepStageStatement`

This file provides the intermediate interface used to split the card
`EXT11_S9_C96_T95_REG_T39_DIR_APPROX_ASM_FIN_PREP` (the quantitative
Sections 5.1--5.3 construction of D. Osthus and K. Staden,
*Approximate Hamilton decompositions of robustly expanding regular digraphs*,
arXiv:1206.2810) into flat parallel cards:

* `ParamStage`: selection of the Section 5.1 constants `τ` and of the parameter
  tuple `P : S5Params` satisfying the quantitative conditions `GoodS5Params`
  (validity plus the counting compatibility between `r_p κ` and the slice
  density `β₁`, and smallness of the slice densities relative to `α` and `ν`);
* `BuildStageStatement`: the Sections 5.1--5.3 construction producing the
  slice core `PrepCore` together with a reservoir `PrepReservoir` of five
  pairwise disjoint thin auxiliary digraphs that are superregular on the
  cluster pairs of every slice;
* `AuxStage`: the final packaging step turning a slice core and a reservoir
  into a full `FullPrepCert` (deriving the degree bounds `(H1)` and the
  useful-vertex condition `(H0)` from superregularity).
-/

namespace ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux

/-- Quantitative conditions on the Section 5.1 parameter tuple `P`.

Besides `ValidS5Params` we require:

* `(1 - η)(β₁ - ε_bal)(1 - γ) ≤ ½ (1 - α₄₂)(β₂ - ε^{1/12})`: the counting
  compatibility between the number of slices `r_p` and the total number of
  arcs of `D`, since every slice uses at least
  `(β₁ - ε_bal) m (1 - γ) n` arcs of `D` and `r_p κ ≥ (1 - η) r` with
  `κ ≈ (1 - α₄₂)(β₂ - ε^{1/12}) m`;
* the parameter relations tying `R_red` to the reduced graph of Lemma 3.5:
  `4 ν_R ≤ ν`, `3 τ' ≤ τ_R`, `α_R ≤ α / 2`;
* smallness of the slice densities and errors relative to `α ν`, so that the
  regularity-lemma pieces of density `β₁` fit inside the pairs of the reduced
  digraph. -/
def GoodS5Params (α τ' ν η : ℝ) (P : S5Params) : Prop :=
  ValidS5Params α τ' ν η P ∧
  (1 - η) * (P.β₁ - P.epsBal) * (1 - P.γ) ≤
    (1 / 2) * ((1 - P.α_42) * (P.β₂ - eps12 P.epsBal)) ∧
  P.νR * 4 ≤ ν ∧
  3 * τ' ≤ P.τR ∧
  P.αR ≤ α / 2 ∧
  P.β₁ + P.β₂ + P.dH3 + P.epsBal + P.epsS + P.dH2 + P.εH2 + P.α'_42 + P.α_42
    ≤ α * ν / 1000 ∧
  1 - P.γ ≤ 1 / 10 ∧
  P.β₁ ≤ 1 / 100

/-- **Parameter selection stage** (Section 5.1 constants): for every `α ∈ (0,1)`
one can choose `τ ∈ (0,1)` with `τ ≤ α / 600`, and for all `0 < τ' ≤ τ`,
`0 < ν ≤ τ'` and `0 < η < 1` a parameter tuple `P : S5Params` satisfying
`GoodS5Params α τ' ν η P`. -/
def ParamStage : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ τ ≤ α / 600 ∧
  ∀ τ' : ℝ, 0 < τ' → τ' ≤ τ →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ' →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∃ P : S5Params, GoodS5Params α τ' ν η P

/-- Core data of a `FullPrepCert`: the parameters `r_p`, `κ`, `m`, the family of
pairwise edge-disjoint slices with their `p`-clusters, `2p`-subclusters,
cluster 1-factor `σ`, exceptional set, superregular pairs and reduced robust
outexpander `R_red`, and the numerical constraints `(17)`, `(18)`, `(20)`. -/
structure PrepCore (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (r : ℕ) (η : ℝ) (P : S5Params) (L_min m_min : ℕ) where
  rp : ℕ
  hrp : 0 < rp
  kap : ℕ
  hkap : 0 < kap
  m : ℕ
  hm0 : 3 ≤ m
  hm_min : m_min ≤ m
  hm_even : 2 ∣ m
  hcount : (1 - η) * (r : ℝ) ≤ ((rp * kap : ℕ) : ℝ)
  hcountle : rp * kap ≤ r
  hkap_approx : |(kap : ℝ) - (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) * (m : ℝ)| ≤ 1
  slices : Fin rp → FullPrepSlice V D m L_min P
  hdisjSlices : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).G (slices j).G

/-- Reservoir of the five thin auxiliary digraphs `H₀⁺, H₀⁻, H₁⁺, H₁⁻, H₂` of
Section 5.2, along with the regularity parameters `ρ₀, ρ₁, ε_R`:
`H₀^\pm` are `(ε_R, ρ₀)`-superregular and `H₁^\pm` are `(ε_R, ρ₁)`-superregular
on the cluster pairs of every slice, `H₂` is `(ε_{H2}, d_{H2})`-regular on the
pairs of the reduced digraphs `R_red`, and `κ ≤ (ρ₀ - ε_R) m / 2`. -/
structure PrepReservoir {V : Type} [Fintype V] [DecidableEq V]
    {D : Finset (V × V)} {r : ℕ} {η : ℝ} {P : S5Params} {L_min m_min : ℕ}
    (core : PrepCore V D r η P L_min m_min) where
  H0p : Finset (V × V)
  H0m : Finset (V × V)
  H1p : Finset (V × V)
  H1m : Finset (V × V)
  H2 : Finset (V × V)
  ρ0 : ℝ
  ρ1 : ℝ
  εR : ℝ
  hεR0 : 0 < εR
  hρ0 : εR < ρ0
  hρ1 : εR < ρ1
  hHsub : H0p ⊆ D ∧ H0m ⊆ D ∧ H1p ⊆ D ∧ H1m ⊆ D ∧ H2 ⊆ D
  hHslices : ∀ i : Fin core.rp,
    Disjoint (core.slices i).G (H0p ∪ H0m ∪ H1p ∪ H1m ∪ H2)
  hHsep : (Disjoint H0p H0m) ∧ (Disjoint H0p H1p) ∧ (Disjoint H0p H1m) ∧
    (Disjoint H0p H2) ∧ (Disjoint H0m H1p) ∧ (Disjoint H0m H1m) ∧
    (Disjoint H0m H2) ∧ (Disjoint H1p H1m) ∧ (Disjoint H1p H2) ∧ (Disjoint H1m H2)
  hH0psup : ∀ (i : Fin core.rp) (j : Fin (core.slices i).k) (t t' : Fin 2),
    IsSuperregular εR ρ0 H0p ((core.slices i).cl2 j t)
      ((core.slices i).cl2 ((core.slices i).σ j) t')
  hH0msup : ∀ (i : Fin core.rp) (j : Fin (core.slices i).k) (t t' : Fin 2),
    IsSuperregular εR ρ0 H0m ((core.slices i).cl2 j t)
      ((core.slices i).cl2 ((core.slices i).σ j) t')
  hH1psup : ∀ (i : Fin core.rp) (j : Fin (core.slices i).k),
    IsSuperregular εR ρ1 H1p ((core.slices i).cl j)
      ((core.slices i).cl ((core.slices i).σ j))
  hH1msup : ∀ (i : Fin core.rp) (j : Fin (core.slices i).k),
    IsSuperregular εR ρ1 H1m ((core.slices i).cl j)
      ((core.slices i).cl ((core.slices i).σ j))
  hH2reg : ∀ (i : Fin core.rp) (j j' : Fin (core.slices i).k),
    (j, j') ∈ (core.slices i).R_red → ∀ t t' : Fin 2,
      IsEpsDRegular P.εH2 P.dH2 H2 ((core.slices i).cl2 j t)
        ((core.slices i).cl2 j' t')
  hkap_le : (core.kap : ℝ) ≤ (ρ0 - εR) * ((core.m : ℝ) / 2)

/-- **Sections 5.1--5.3 construction stage**: given a good parameter tuple `P`,
for all `L_min, m_min` and all sufficiently large admissible `D` there exist a
slice core `PrepCore` and a reservoir `PrepReservoir`. -/
def BuildStage (α τ' ν η : ℝ) (P : S5Params) : Prop :=
  ∀ L_min m_min : ℕ, ∃ n0 : ℕ, 3 ≤ n0 ∧
  ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D → IsRobustOutExpander ν τ' D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
  ∃ core : PrepCore V D r η P L_min m_min, Nonempty (PrepReservoir core)

/-- **Sections 5.1--5.3 construction statement** for all good parameter tuples. -/
def BuildStageStatement : Prop :=
  ∀ (α τ' ν η : ℝ) (P : S5Params), GoodS5Params α τ' ν η P →
    BuildStage α τ' ν η P

/-- **Final packaging stage**: from a slice core and a reservoir of thin
auxiliary digraphs, build a full `FullPrepCert` (the superregularity of the
reservoir yields the degree bounds `(H1)` with `c₁ = (ρ₁ - ε_R) m > 0` and the
useful-vertex condition `(H0)` with `U = cl2 j t`). -/
def AuxStage : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ) (η : ℝ)
    (P : S5Params) (L_min m_min : ℕ) (core : PrepCore V D r η P L_min m_min),
    Nonempty (PrepReservoir core) → Nonempty (FullPrepCert V D r η P L_min m_min)

end ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
