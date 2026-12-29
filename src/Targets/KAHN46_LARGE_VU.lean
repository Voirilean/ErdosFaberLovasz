import ErdosFaberLovasz.Specs.Kahn46LargeAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuGraph

theorem verify_kahn46_large_vu :
    ErdosFaberLovasz.Specs.Kahn46LargeAux.Kahn46VuGraph :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46VuGraph.kahn46_vu_graph
