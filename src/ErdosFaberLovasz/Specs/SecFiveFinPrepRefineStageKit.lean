import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoTrueAux
import ErdosFaberLovasz.Specs.Thm39DirKoTrueRefineKit

/-!
# Shared refinement toolkit for the unconditional Sections 5.2--5.3 stage

This file records the immutable toolkit shared by the two flat direct children of
`EXT11_S9_C96_T95_REG_T39_DIR_APPROX_ASM_FIN_PREP_BUILD_REFINE_S1`:

* `PrepRefineKit.uniform_core`: the true-form probabilistic core of Lemma 3.11 of
  D. Osthus and K. Staden, *Approximate Hamilton decompositions of robustly
  expanding regular digraphs* (arXiv:1206.2810), stating the existence of an
  `ε`-uniform `ℓ`-refinement with pair-density preservation for a finite family of
  digraphs (from `prob_tools`, i.e. Chernoff bounds plus Theorem 3.2
  derandomisation);
* `PrepRefineKit.close_refinement`: the true form of Lemma 3.12 of Osthus--Staden,
  i.e. the `ε'`-uniform `ℓ`-refinement of an `ε₂`-close partition `R` which is
  `ε'`-close to the refined partition `P'`, under the paper's regime conditions
  `100 * ℓ * ε₁ ≤ 1` and `100 * ℓ * ε₂ ≤ 1`.

These are the exact refinement inputs used by the Section 5.3 assembly and
replace the earlier refuted interfaces `Lemma311Statement` and
`Lemma312FixedStatement`.  They are stated in the existing mainline
specification modules `ErdosFaberLovasz.Specs.Thm39DirKoTrueRefineKit` and
`ErdosFaberLovasz.Specs.Thm39DirKoTrueAux`.
-/

namespace ErdosFaberLovasz.Specs.SecFiveFinPrepRefineStageKit

open ErdosFaberLovasz.Specs.Thm39DirKoTrueAux
open ErdosFaberLovasz.Specs.Thm39DirKoTrueRefineKit

/-- Shared true-form refinement toolkit (Lemma 3.11 probabilistic core and
Lemma 3.12 close-refinement) for the unconditional Sections 5.2--5.3 stage. -/
structure PrepRefineKit : Prop where
  uniform_core : UniformRefinementCore
  close_refinement : Lemma312TrueStatement

end ErdosFaberLovasz.Specs.SecFiveFinPrepRefineStageKit
