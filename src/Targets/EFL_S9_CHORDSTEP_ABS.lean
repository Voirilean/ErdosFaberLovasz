import ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
import ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Step.Abs.Main

theorem verify_efl_s9_chordstep_abs :
    ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux.ChordAbsorberStatement → ErdosFaberLovasz.Specs.Thm39AbsorbChordAux.ChordCoreStatement :=
  ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Step.Abs.chord_absorb
