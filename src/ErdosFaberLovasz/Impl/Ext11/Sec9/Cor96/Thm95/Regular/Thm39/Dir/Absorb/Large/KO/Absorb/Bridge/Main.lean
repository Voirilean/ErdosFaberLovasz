import ErdosFaberLovasz.Specs.Thm39AbsorbKOAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.Bridge.Approx.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Main

/-!
# Bridge bundling `SmallDegreeRobustAbsorberStatement`, `ApproxKOStatement`, and `CoverEdgesStatement`

Combines `small_and_approx` (which rewires the canceled duplicate `DIR_APPROX`
dependency to the active non-ancestor card `DIR_ABSORB_LARGE_KO_APPROX`) with the
already-completed mainline theorem `cover_edges`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.Bridge

theorem ko_ingredients_bundle :
    ErdosFaberLovasz.Specs.Thm39AbsorbKOAux.KOIngredientsBundle :=
  ⟨ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.Bridge.Approx.small_and_approx.1,
   ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.Bridge.Approx.small_and_approx.2,
   ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.cover_edges⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.Bridge
