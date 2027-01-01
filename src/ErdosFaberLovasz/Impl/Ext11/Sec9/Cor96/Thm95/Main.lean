import ErdosFaberLovasz.Specs.Cor96Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Hakimi.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.EvenRed.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Main

/-- Theorem 9.5 (Glock–Kühn–Osthus optimal edge-colouring of even-order lower-regular graphs). -/
theorem thm95 : ErdosFaberLovasz.Specs.Cor96Aux.Theorem95Statement :=
  ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.EvenRed.Main.thm95_of_even_components
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Main.regular_optimal_coloring
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven.Main.spanning_linear_forest_even
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Hakimi.Main.hakimi

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Main
