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

/-!
# Unconditional Sections 5.2--5.3 stage for `BuildStageStatement`

This file isolates the second parallel proof subcard of
`EXT11_S9_C96_T95_REG_T39_DIR_APPROX_ASM_FIN_PREP_BUILD` (the Sections 5.1--5.3
construction of D. Osthus and K. Staden, *Approximate Hamilton decompositions of
robustly expanding regular digraphs*, arXiv:1206.2810):

`PrepSliceStageUncond` is the *unconditional* (kit-free) form of
`ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSlice.PrepSliceStage`: from an
arbitrary packed Section 5.1--5.2 setup `S : PrepPackedSetup V D r P L_req M_req
ε_req` whose actual regularity error satisfies `S.ε_reg ≤ prepPackedEps P`, the
uniform refinement (Lemma 3.11), the cyclic superregular extraction (Lemma 3.8)
and the cycle unwinding (Lemma 4.4) of Section 5.3 produce a genuine slice core
`PrepCore V D r η P L_min m_min` together with a reservoir `PrepReservoir core`
of the five thin auxiliary digraphs of Section 5.2, superregular on the cluster
pairs of every slice.

The interface deliberately does **not** expose the refuted
`BlockSliceExtractionStatement` of `ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild`:
coarse `(ε_reg, d)`-regularity on the clusters of a packed setup does not imply
superregularity of arbitrary subcluster pairs (deleting all out-arcs of one
vertex preserves regularity but destroys the point-degree bounds).  The needed
transfer is instead produced *inside* this stage using the uniform refinement
kits (Lemma 3.11) and the cyclic superregular extraction (Lemma 3.8), which is
exactly the mechanism of Section 5.3 of the paper; the exceptional set of each
produced slice is allowed to absorb all vertices whose degrees deviate.
-/

namespace ErdosFaberLovasz.Specs.SecFiveFinPrepSliceStage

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

/-- **Sections 5.2--5.3 of Osthus--Staden (unconditional)**: from a packed
Section 5.1--5.2 setup `S : PrepPackedSetup V D r P L_req M_req ε_req` whose
actual regularity error satisfies `S.ε_reg ≤ prepPackedEps P`, the uniform
refinement (Lemma 3.11), the cyclic superregular extraction (Lemma 3.8) and the
cycle unwinding (Lemma 4.4) produce a genuine slice core
`PrepCore V D r η P L_min m_min` together with a reservoir `PrepReservoir core`
for every `L_req ≥ L_min` and `M_req ≥ max M0 m_min`, with a uniform threshold
`M0` depending only on `α, τ', ν, η, P, L_min, m_min`.

The hypotheses `IsLooplessDigraph D`, `IsRobustOutExpander ν τ' D`,
`IsDigraphRegular D r` and `α |V| ≤ r` are inherited from the main stage so that
the counting `(1 - η) r ≤ r_p κ ≤ r` of `PrepCore` can be carried out. -/
def PrepSliceStageUncond : Prop :=
  ∀ (α τ' ν η : ℝ) (P : S5Params), GoodS5Params α τ' ν η P →
  ∀ (L_min m_min : ℕ), ∃ M0 : ℕ, 3 ≤ M0 ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r L_req M_req : ℕ)
    (ε_req : ℝ),
    IsLooplessDigraph D → IsRobustOutExpander ν τ' D →
    α * (Fintype.card V : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
    L_min ≤ L_req → m_min ≤ M_req → M0 ≤ M_req →
    ∀ (S : PrepPackedSetup V D r P L_req M_req ε_req),
      S.ε_reg ≤ prepPackedEps P →
      ∃ core : PrepCore V D r η P L_min m_min, Nonempty (PrepReservoir core)

end ErdosFaberLovasz.Specs.SecFiveFinPrepSliceStage
