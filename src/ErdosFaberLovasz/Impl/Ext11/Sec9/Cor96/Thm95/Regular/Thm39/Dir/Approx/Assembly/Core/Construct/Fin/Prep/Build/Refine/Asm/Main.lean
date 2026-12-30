import ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Slice.Assemble.Main

/-!
# Sections 5.2--5.3 (Osthus--Staden): counting trim and `PrepCore` / `PrepReservoir` assembly

Delegates `ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages.PrepSliceAssembleStage`
to the verified mainline theorem
`ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Slice.Assemble.Main.prep_slice_assemble_stage`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Asm.Main

open ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages

/-- **Section 5.3 counting and packaging stage** (`PrepSliceAssembleStage`):
from a `PrepSliceFamily` with counting budget `N * kap ≥ (1 - η) r` and
`kap ≤ η r`, trim to `rp = ⌈(1 - η) r / kap⌉ ≤ N` slices satisfying
`(1 - η) r ≤ rp * kap ≤ r` and package the five reservoir digraphs into a
`PrepReservoir` for the resulting `PrepCore`. -/
theorem prep_slice_assemble_stage : PrepSliceAssembleStage :=
  ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Slice.Assemble.Main.prep_slice_assemble_stage

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Asm.Main
