import ErdosFaberLovasz.Specs.Kahn46
import ErdosFaberLovasz.Impl.Thm61.Kahn46Bridge

theorem verify_kahn46_bridge
    (h : ErdosFaberLovasz.Specs.Kahn46.KahnListColouring) :
    ErdosFaberLovasz.Specs.Thm61Tools.KahnThm46 :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46Bridge.kahn46_bridge h
