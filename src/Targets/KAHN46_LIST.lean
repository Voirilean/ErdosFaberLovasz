import ErdosFaberLovasz.Specs.Kahn46
import ErdosFaberLovasz.Impl.Thm61.Kahn46List

theorem verify_kahn46_list :
    ErdosFaberLovasz.Specs.Kahn46.KahnListColouring :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46List.kahn46_list
