import ErdosFaberLovasz.Specs.Thm39MergeT46Aux
import ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Main

/-!
# Bridge to ConnectedFactorStatement (KOT Hamilton cycle 1-factor)

Re-exports `ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Main.connected_factor` as
`connected_factor : ErdosFaberLovasz.Specs.Thm39MergeT46Aux.ConnectedFactorStatement`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Ham.Small.Fac.Main

open ErdosFaberLovasz.Specs.Thm39MergeT46Aux

theorem connected_factor : ConnectedFactorStatement :=
  ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Main.connected_factor

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Ham.Small.Fac.Main
