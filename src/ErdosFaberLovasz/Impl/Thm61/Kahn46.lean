import ErdosFaberLovasz.Specs.Thm61Tools
import ErdosFaberLovasz.Specs.Kahn46
import ErdosFaberLovasz.Impl.Thm61.Kahn46List
import ErdosFaberLovasz.Impl.Thm61.Kahn46Bridge

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46

theorem kahn46 : ErdosFaberLovasz.Specs.Thm61Tools.KahnThm46 :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46Bridge.kahn46_bridge
    ErdosFaberLovasz.Impl.Thm61.Kahn46List.kahn46_list

end ErdosFaberLovasz.Impl.Thm61.Kahn46
