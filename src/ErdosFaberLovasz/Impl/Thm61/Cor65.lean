import ErdosFaberLovasz.Specs.Thm61Tools
import ErdosFaberLovasz.Specs.Cor65Aux
import ErdosFaberLovasz.Impl.Thm61.Cor65Degree
import ErdosFaberLovasz.Impl.Thm61.Cor65Common
import ErdosFaberLovasz.Impl.Thm61.Cor65Assembly

namespace ErdosFaberLovasz.Impl.Thm61.Cor65

open ErdosFaberLovasz.Specs.Thm61Tools

theorem cor65 : MolloyReedThm64 → Cor65Statement :=
  ErdosFaberLovasz.Impl.Thm61.Cor65Assembly.cor65_assembly
    ErdosFaberLovasz.Impl.Thm61.Cor65Degree.lineGraph_degree_bound
    ErdosFaberLovasz.Impl.Thm61.Cor65Common.lineGraph_common_nbr_bound

end ErdosFaberLovasz.Impl.Thm61.Cor65
