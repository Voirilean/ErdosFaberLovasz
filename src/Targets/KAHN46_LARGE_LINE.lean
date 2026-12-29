import ErdosFaberLovasz.Specs.Kahn46LargeAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46LineGraph

theorem verify_kahn46_large_line :
    ErdosFaberLovasz.Specs.Kahn46LargeAux.Kahn46LineGraphBounds :=
  ErdosFaberLovasz.Impl.Thm61.Kahn46LineGraph.kahn46_line_graph_bounds
