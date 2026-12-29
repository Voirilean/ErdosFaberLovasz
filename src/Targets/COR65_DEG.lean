import ErdosFaberLovasz.Specs.Cor65Aux
import ErdosFaberLovasz.Impl.Thm61.Cor65Degree

theorem verify_cor65_deg :
    ErdosFaberLovasz.Specs.Cor65Aux.LineGraphDegreeBound :=
  ErdosFaberLovasz.Impl.Thm61.Cor65Degree.lineGraph_degree_bound
