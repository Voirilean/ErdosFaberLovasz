import ErdosFaberLovasz.Specs.Kahn46Aux
import ErdosFaberLovasz.Impl.Thm61.Kahn46Greedy

theorem verify_kahn46_greedy :
    ErdosFaberLovasz.Specs.Kahn46Aux.Kahn46Greedy :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46Greedy.kahn46_greedy
