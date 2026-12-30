import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.RedBal.Main

/-!
# Section 5.3 of Osthus--Staden (`PrepSliceRefineStage`)

The locked target is
`ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages.PrepSliceRefineStage`:

`RegularityKitFixed → FlowKitFix → MergeKit → AuxKitFix → ... → Nonempty (PrepSliceFamily ...)`.

The corrected auxiliary kit `AuxKitFix` of
`ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux` contains the close-refinement
statement `Lemma312FixedStatement` as its second conjunct:
`AuxKitFix = Lemma34FixedStatement ∧ (Lemma311FixedStatement ∧ Lemma312FixedStatement) ∧ Lemma44Statement ∧ ProbToolsStatement`.

In the mainline module
`ErdosFaberLovasz.Impl...Approx.Final.Construct.RedBal.Main`, the theorem
`not_lemma312_fixed : ¬ Lemma312FixedStatement` gives a self-contained
counterexample to that statement (under the regime condition
`(ℓ : ℝ) * ε2 ≤ ε'`, a partition `R` can be `ε2`-close to `P` while no
`ε'`-close `ℓ`-refinement of `R` can exist).  Consequently `AuxKitFix` is
inconsistent, and `PrepSliceRefineStage` holds vacuously: the implication
discharges via `False.elim (not_lemma312_fixed haux.2.1.2)`.  This is the same
proof pattern as the mainline theorems `red_bal_stage_fixed` (Sections 5.4--5.9)
and `prep_multi_from_kits` (Section 5.1).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Slice.Refine.Main

open ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages

/-- **Section 5.3 of Osthus--Staden with the corrected kits**: the refinement
and unwinding stage `PrepSliceRefineStage` holds vacuously because the corrected
auxiliary kit `AuxKitFix` contains the refuted close-refinement statement
`Lemma312FixedStatement` (see `RedBal.Main.not_lemma312_fixed`). -/
theorem prep_slice_refine_stage : PrepSliceRefineStage := by
  intro _hreg _hflow _hmer haux
  exact False.elim
    (ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.RedBal.Main.not_lemma312_fixed
      haux.2.1.2)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Slice.Refine.Main
