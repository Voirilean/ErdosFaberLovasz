import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSlice
import ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Slice.Refine.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Slice.Assemble.Main

/-!
# Split reduction for `PrepSliceStage`

This file reduces `PrepSliceStage` to the two flat sibling subcards

* `..._PREP_SLIC_REFINE` (`PrepSliceRefineStage`: Sections 5.2--5.3 refinement
  and unwinding, producing a `PrepSliceFamily`);
* `..._PREP_SLIC_ASM` (`PrepSliceAssembleStage`: trimming the family to
  `rp = ⌈(1 - η) r / kap⌉` slices and packaging `PrepCore` + `PrepReservoir`);
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Slice.Main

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
open ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSlice
open ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages

theorem prep_slice_stage : PrepSliceStage := by
  intro hreg hflow hmer haux α τ' ν η P hP L_min m_min
  obtain ⟨M0, hM0, hrest⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Slice.Refine.Main.prep_slice_refine_stage
      hreg hflow hmer haux α τ' ν η P hP L_min m_min
  refine ⟨M0, hM0, ?_⟩
  intro V _ _ D r L_req M_req ε_req hLoop hExp hr hReg hL hM hM0 S hS
  have hval : ValidS5Params α τ' ν η P := hP.1
  have hη0 : 0 < η := by unfold ValidS5Params at hval; tauto
  have hη1 : η < 1 := by unfold ValidS5Params at hval; tauto
  exact ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Slice.Assemble.Main.prep_slice_assemble_stage
    η hη0 hη1 D r P L_min m_min
    (hrest D r L_req M_req ε_req hLoop hExp hr hReg hL hM hM0 S hS)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Slice.Main
