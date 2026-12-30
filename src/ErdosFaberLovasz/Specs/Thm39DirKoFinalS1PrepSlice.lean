import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
import ErdosFaberLovasz.Specs.SecFiveFinPrepPack

/-!
# Split interface for `PrepBuildStage` (Sections 5.1--5.3 of Osthus--Staden)

This file records the two flat parallel subcards for
`EXT11_S9_C96_T95_REG_T39_DIR_ABSORB_LARGE_KO_APPROX_S1_PREP` (the Sections
5.1--5.3 construction of D. Osthus and K. Staden, *Approximate Hamilton
decompositions of robustly expanding regular digraphs*, arXiv:1206.2810):

* `PrepMultiFromKits` (Section 5.1): from the four corrected kits
  `RegularityKitFixed`, `FlowKitFix`, `MergeKit`, `AuxKitFix`, derive the
  packed regularity skeleton `PrepMultiSetupStatement` of
  `ErdosFaberLovasz.Specs.SecFiveFinPrepPack`: diregularity partition
  (Lemma 3.3), reduced robust outexpander (`R_red`, Lemma 3.5), degree bounds
  (Lemma 3.4 fixed), and `T` 2-cycle-free permutations with density capacity
  (Lemma 4.1 and Proposition 4.3 fixed);

* `PrepSliceStage` (Sections 5.2--5.3, after the Lemma 3.7 carving already
  proved in mainline by `prep_carve_from_multi`): from a packed setup
  `PrepPackedSetup` whose actual regularity error is at most `prepPackedEps P`,
  the corrected Lemmas 3.8, 3.11, 3.12 and 4.4 refine the clusters into even
  subclusters (uniformly, so that superregularity transfers to the
  subclusters), unwind the cyclic 1-factors and produce a genuine slice core
  `PrepCore` together with a reservoir `PrepReservoir`.

The interface deliberately does **not** expose the refuted
`BlockSliceExtractionStatement` of `Thm39SecFiveFinPrepBuild`: coarse
`(ε_reg, d)`-regularity on the clusters of `PrepPackedSetup` does not imply
superregularity of arbitrary subcluster pairs (deleting all out-arcs of one
vertex preserves regularity but destroys point-degree bounds).  The needed
transfer is instead produced *inside* `PrepSliceStage` using the uniform
refinement kits (Lemmas 3.11 and 3.12) and the cyclic superregular extraction
(Lemma 3.8 fixed), which is exactly the mechanism of Section 5.3 of the paper.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSlice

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
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
open ErdosFaberLovasz.Specs.SecFiveFinPrepPack

/-- Maximum admissible actual regularity error `ε_reg` of a `PrepPackedSetup`
for which the Section 5.3 refinement and unwinding stage is invoked.  It is
chosen as `min (epsBal) (min (β₂ - ε^{1/12}) (dH2)) / 1000000`, a fixed
positive constant of the parameter tuple `P`, so that the Lemma 3.7 carving
loss, the Lemma 3.8 fixed and Lemma 3.11 fixed error transfers and the point
degree bounds all fit below the tolerances `epsBal`, `β₂ - ε^{1/12}` and
`dH2`. -/
noncomputable def prepPackedEps (P : S5Params) : ℝ :=
  min P.epsBal (min (P.β₂ - eps12 P.epsBal) P.dH2) / 1000000

/-- `prepPackedEps P` is positive for every good Section 5.1 parameter tuple. -/
theorem prepPackedEps_pos {α τ' ν η : ℝ} {P : S5Params}
    (hP : GoodS5Params α τ' ν η P) : 0 < prepPackedEps P := by
  have hval : ValidS5Params α τ' ν η P := hP.1
  have h1 : 0 < P.epsBal := by unfold ValidS5Params at hval; tauto
  have h2 : 0 < P.β₂ - eps12 P.epsBal := by unfold ValidS5Params at hval; tauto
  have h3 : 0 < P.dH2 := by unfold ValidS5Params at hval; tauto
  unfold prepPackedEps
  exact div_pos (lt_min h1 (lt_min h2 h3)) (by norm_num)

/-- **Section 5.1 of Osthus--Staden with the corrected kits**: the packed
regularity skeleton `PrepMultiSetupStatement` follows from the four corrected
kits. -/
def PrepMultiFromKits : Prop :=
  RegularityKitFixed → FlowKitFix → MergeKit → AuxKitFix → PrepMultiSetupStatement

/-- **Sections 5.2--5.3 of Osthus--Staden with the corrected kits**: from a
packed Section 5.1--5.2 setup `S : PrepPackedSetup V D r P L_req M_req ε_req`
whose actual regularity error satisfies `S.ε_reg ≤ prepPackedEps P`, the
corrected refinement and unwinding kits produce a genuine slice core
`PrepCore V D r η P L_min m_min` together with a reservoir
`PrepReservoir core`, for every `L_req ≥ L_min` and `M_req ≥ max M0 m_min`
with a uniform threshold `M0` depending only on `α, τ', ν, η, P, L_min, m_min`.
The hypotheses `IsLooplessDigraph D`, `IsRobustOutExpander ν τ' D`,
`IsDigraphRegular D r` and `α n ≤ r` are inherited from the main stage so that
the counting `(1 - η) r ≤ r_p κ ≤ r` can be carried out. -/
def PrepSliceStage : Prop :=
  RegularityKitFixed → FlowKitFix → MergeKit → AuxKitFix →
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

end ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSlice
