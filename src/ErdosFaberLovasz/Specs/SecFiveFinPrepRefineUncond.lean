import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
import ErdosFaberLovasz.Specs.SecFiveFinPrepPack
import ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSlice
import ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages

/-!
# Unconditional Sections 5.2--5.3 refinement stage for `PrepSliceStageUncond`

This file isolates the refinement-and-unwinding stage (Sections 5.2--5.3 of
D. Osthus and K. Staden, arXiv:1206.2810) in the kit-free form needed by
`ErdosFaberLovasz.Specs.SecFiveFinPrepSliceStage.PrepSliceStageUncond`.

`PrepSliceRefineStageUncond` is the unconditional counterpart of
`ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages.PrepSliceRefineStage`:
from a packed Section 5.1--5.2 setup `S : PrepPackedSetup V D r P L_req M_req
ε_req` with actual regularity error `S.ε_reg ≤ prepPackedEps P`, produce a
genuine slice family `PrepSliceFamily V D r η P L_min m_min` (a family of `N`
pairwise edge-disjoint slices with even cluster size `m ≥ max 3 m_min`, a
counting budget `kap ≤ η r` with `N * kap ≥ (1 - η) r`, and the five thin
reservoir digraphs of Section 5.2 superregular on the cluster / `2p`-cluster
pairs of every slice).  Together with the already-proved packaging theorem
`PrepSliceAssembleStage` (which trims the family to `rp = ⌈(1 - η) r / kap⌉`
slices and assembles `PrepCore` and `PrepReservoir`) it yields
`PrepSliceStageUncond`.
-/

namespace ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncond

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
open ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSlice

/-- **Sections 5.2--5.3 of Osthus--Staden (kit-free refinement stage)**:
from a packed setup `S` with `S.ε_reg ≤ prepPackedEps P`, the cyclic
superregular extraction (Lemma 3.8), uniform refinement (Lemma 3.11),
close-refinement transfer (Lemma 3.12), deletion stability (Proposition 3.6)
and cycle unwinding (Lemma 4.4) produce a slice family
`PrepSliceFamily V D r η P L_min m_min` with counting budget
`N * kap ≥ (1 - η) r`, `kap ≤ η r`. -/
def PrepSliceRefineStageUncond : Prop :=
  ∀ (α τ' ν η : ℝ) (P : S5Params), GoodS5Params α τ' ν η P →
  ∀ (L_min m_min : ℕ), ∃ M0 : ℕ, 3 ≤ M0 ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r L_req M_req : ℕ)
    (ε_req : ℝ),
    IsLooplessDigraph D → IsRobustOutExpander ν τ' D →
    α * (Fintype.card V : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
    L_min ≤ L_req → m_min ≤ M_req → M0 ≤ M_req →
    ∀ (S : PrepPackedSetup V D r P L_req M_req ε_req),
      S.ε_reg ≤ prepPackedEps P →
      Nonempty (ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages.PrepSliceFamily
        V D r η P L_min m_min)

end ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncond
