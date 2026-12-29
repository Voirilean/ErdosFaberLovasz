import ErdosFaberLovasz.Specs.Thm61Fixed
import ErdosFaberLovasz.Impl.Thm61Fixed.Lem51Aux.Match
import ErdosFaberLovasz.Impl.Thm61Fixed.Lem51Aux.Prop55
import ErdosFaberLovasz.Impl.Thm61Fixed.Lem51Aux.Assembly

namespace ErdosFaberLovasz.Impl.Thm61Fixed.Lem51

/-- Lemma 5.1 (corrected), assembled from Observation 5.2 / Propositions 5.3--5.5
and the main Section 5 argument. -/
theorem lem51 : ErdosFaberLovasz.Specs.Thm61Fixed.Lemma51Fixed :=
  ErdosFaberLovasz.Impl.Thm61Fixed.Lem51Aux.Assembly.lem51_assembly
    ErdosFaberLovasz.Impl.Thm61Fixed.Lem51Aux.Match.match_bundle.1
    ErdosFaberLovasz.Impl.Thm61Fixed.Lem51Aux.Match.match_bundle.2.1
    ErdosFaberLovasz.Impl.Thm61Fixed.Lem51Aux.Match.match_bundle.2.2
    ErdosFaberLovasz.Impl.Thm61Fixed.Lem51Aux.Prop55.prop55

end ErdosFaberLovasz.Impl.Thm61Fixed.Lem51
