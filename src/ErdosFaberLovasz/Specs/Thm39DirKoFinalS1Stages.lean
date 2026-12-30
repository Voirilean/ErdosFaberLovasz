import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
import ErdosFaberLovasz.Specs.Thm39DirKoFinalConstructStages

/-!
# Split interface for `BalancedChainFix` (Sections 5.1--5.9 of Osthus--Staden)

This file isolates the two parallel proof subcards for
`EXT11_S9_C96_T95_REG_T39_DIR_ABSORB_LARGE_KO_APPROX_CONSTRUCT_S1`:

* `PrepBuildStage` (Sections 5.1--5.3): under the four corrected kits, every
  good parameter tuple `P` (chosen by `ParamStage`) yields `PrepCore` and a
  reservoir `PrepReservoir` of the five thin auxiliary digraphs of Section 5.2,
  i.e. `BuildStageStatement` of `ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep`;
* `RedBalStageFixed` (Sections 5.4--5.9): from a `FullPrepCert` and the
  regularity and robust expansion of the input digraph `D`, the red-cluster
  design (Section 5.4)--(5.7) and the balancing sequences via Lemmas 4.1 and
  3.9 (Sections 5.8--5.9) produce a balanced certificate
  `BalCert V D r η P m_min`.

The packaging of `PrepCore` and `PrepReservoir` into `FullPrepCert` is the
already proved `AuxStage` of `ErdosFaberLovasz.Impl...Fin.Prep.Aux.Main`, and
the choice of `τ` and of `P` is the already proved `ParamStage` of
`ErdosFaberLovasz.Impl...Fin.Prep.Param.Main`; both are reused in the parent
reduction.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoFinalS1Stages

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep

/-- **Sections 5.1--5.3 of Osthus--Staden with the corrected kits**:
for every good parameter tuple `P`, every prescribed cluster-size lower bound
`m_min` and cluster-count lower bound `L_min`, all sufficiently large
admissible input digraphs `D` carry a slice core `PrepCore` and a reservoir
`PrepReservoir` of the five thin auxiliary digraphs `H₀⁺, H₀⁻, H₁⁺, H₁⁻, H₂`
of Section 5.2, superregular on the cluster pairs of every slice. -/
def PrepBuildStage : Prop :=
  RegularityKitFixed → FlowKitFix → MergeKit → AuxKitFix →
  ∀ (α τ' ν η : ℝ) (P : S5Params), GoodS5Params α τ' ν η P →
    BuildStage α τ' ν η P

/-- **Sections 5.4--5.9 of Osthus--Staden with the corrected kits**: for every
good parameter tuple `P` there are thresholds `L0, m0` such that for all
`L_min ≥ L0`, `m_min ≥ m0`, every loopless `r`-regular robust
`(ν, τ')`-outexpander `D` on `n` vertices with `r ≥ α n` carrying a full
preparation certificate `FullPrepCert` (with cluster count at least `L_min`
and cluster size at least `m_min`) carries a balanced certificate
`BalCert V D r η P m_min`: the red clusters and bridge vertices of
Sections 5.4--5.7 and the balancing sequences of Sections 5.8--5.9 built from
Lemma 4.1 and Lemma 3.9. -/
def RedBalStageFixed : Prop :=
  RegularityKitFixed → FlowKitFix → MergeKit → AuxKitFix →
  ∀ (α τ' ν η : ℝ) (P : S5Params),
    0 < α → α < 1 → 0 < τ' → τ' < 1 → 0 < ν → ν ≤ τ' → 0 < η → η < 1 →
    GoodS5Params α τ' ν η P →
    ∃ L0 m0 : ℕ,
    ∀ (L_min m_min : ℕ), L0 ≤ L_min → m0 ≤ m_min →
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (D : Finset (V × V)) (r n : ℕ),
      Fintype.card V = n →
      IsLooplessDigraph D →
      IsRobustOutExpander ν τ' D →
      α * (n : ℝ) ≤ (r : ℝ) →
      IsDigraphRegular D r →
      FullPrepCert V D r η P L_min m_min →
      Nonempty (BalCert V D r η P m_min)

end ErdosFaberLovasz.Specs.Thm39DirKoFinalS1Stages
