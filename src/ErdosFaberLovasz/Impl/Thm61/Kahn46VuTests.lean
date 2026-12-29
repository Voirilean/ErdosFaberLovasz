import ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux
import ErdosFaberLovasz.Specs.Kahn46VuTestsAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuTestsOverlap
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuTestsPacking

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46VuTests

open ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux
open ErdosFaberLovasz.Specs.Kahn46VuTestsAux

theorem tests_and_omissions : TestsAndOmissionsTheorem := by
  intro V I _ _ _ _ G _ D r K ω ρ δ d s η h hh hD hs hω hrω hρ hρδ hδ hδ4 hdeg hcodeg hbudget
  have hoverlap : CooccurrenceSizeProp d s :=
    ErdosFaberLovasz.Impl.Thm61.Kahn46VuTestsOverlap.cooccurrence_size
      V I G D r K ω ρ δ d s hD hω hrω hρ hρδ hδ hδ4 hdeg hcodeg
  exact ErdosFaberLovasz.Impl.Thm61.Kahn46VuTestsPacking.tests_and_omissions_from_overlap
    V I G D r K ω ρ δ d s η h hh hD hs hdeg hoverlap hbudget

end ErdosFaberLovasz.Impl.Thm61.Kahn46VuTests
