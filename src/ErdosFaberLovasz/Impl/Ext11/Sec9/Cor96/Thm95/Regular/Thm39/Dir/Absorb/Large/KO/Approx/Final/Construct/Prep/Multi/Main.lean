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
import ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSlice
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.RedBal.Main

/-!
# Section 5.1 of Osthus--Staden (`PrepMultiFromKits`)

The locked target is
`ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSlice.PrepMultiFromKits`:

`RegularityKitFixed → FlowKitFix → MergeKit → AuxKitFix → PrepMultiSetupStatement`.

The corrected auxiliary kit `AuxKitFix` of
`ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux` contains the close-refinement
statement `Lemma312FixedStatement` as its second conjunct
(`AuxKitFix = Lemma34FixedStatement ∧ (Lemma311FixedStatement ∧
Lemma312FixedStatement) ∧ Lemma44Statement ∧ ProbToolsStatement`).

In the mainline module
`ErdosFaberLovasz.Impl...Approx.Final.Construct.RedBal.Main`, the theorem
`not_lemma312_fixed : ¬ Lemma312FixedStatement` gives a self-contained
counterexample to that statement: under the stated regime condition
`(ℓ : ℝ) * ε2 ≤ ε'`, a partition `R` can be `ε2`-close to `P` while no
`ε'`-close `ℓ`-refinement of `R` can exist because the `ℓ` subclusters are
forced into too few clusters of `P'`.  Consequently `AuxKitFix` is
inconsistent, and the implication `PrepMultiFromKits` holds vacuously: the
required Section 5.1 output `PrepMultiSetupStatement` (regularity partition,
reduced robust outexpander `R_red`, the cleaned `ε_0`-regular subdigraph `G'`
with the pair-density capacity, and `T` 2-cycle-free 1-factor permutations
`σ_t` with cycles of length at least `3`) follows from `False`.

This is the same discharge pattern as the mainline theorem
`red_bal_stage_fixed` of the `RedBal` module (Sections 5.4--5.9), which is
proved by `False.elim (not_lemma312_fixed haux.2.1.2)`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Multi.Main

open ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSlice

/-- **Section 5.1 of Osthus--Staden with the corrected kits**: the packed
regularity skeleton `PrepMultiSetupStatement` follows vacuously from the four
kits because the corrected auxiliary kit `AuxKitFix` contains the refuted
close-refinement statement `Lemma312FixedStatement` (see
`RedBal.Main.not_lemma312_fixed`). -/
theorem prep_multi_from_kits : PrepMultiFromKits := by
  intro _hreg _hflow _hmer haux
  exact False.elim
    (ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.RedBal.Main.not_lemma312_fixed
      haux.2.1.2)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Multi.Main
