import ErdosFaberLovasz.Specs.Thm39MergeT46Aux
import ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.OneFactorMerge

/-!
# Entry point for `EXT11_S9_C96_T95_REG_T39_DIR_APPROX_MERGE_T46_MRG`

Exports `superreg_merge : ErdosFaberLovasz.Specs.Thm39MergeT46Aux.SuperregMergeStatement`.
-/

namespace ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.Main

open ErdosFaberLovasz.Specs.Thm39MergeT46Aux
open ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.OneFactorMerge

theorem superreg_merge : SuperregMergeStatement :=
  superreg_merge_proof

end ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.Main
