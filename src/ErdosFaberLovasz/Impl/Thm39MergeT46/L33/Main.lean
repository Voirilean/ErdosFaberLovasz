import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.DiregularityAux
import ErdosFaberLovasz.Impl.Thm39MergeT46.L33Std.Main
import ErdosFaberLovasz.Impl.Thm39MergeT46.L33Deg.Main

namespace ErdosFaberLovasz.Impl.Thm39MergeT46.L33.Main

theorem lemma33 : ErdosFaberLovasz.Specs.Thm39DirApproxAux.Lemma33Statement :=
  ErdosFaberLovasz.Impl.Thm39MergeT46.L33Deg.Main.degree_form_of_standard
    ErdosFaberLovasz.Impl.Thm39MergeT46.L33Std.Main.standard_diregularity

end ErdosFaberLovasz.Impl.Thm39MergeT46.L33.Main
