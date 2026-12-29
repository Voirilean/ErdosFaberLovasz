import ErdosFaberLovasz.Specs.Molloy64Tools
import ErdosFaberLovasz.Impl.Thm61.Molloy64.Expect

theorem verify_molloy64_expect :
    ErdosFaberLovasz.Specs.Molloy64Tools.ExpectLowerBoundStatement :=
  ErdosFaberLovasz.Impl.Thm61.Molloy64.Expect.expectLowerBound
