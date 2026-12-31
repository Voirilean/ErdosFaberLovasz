import ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Balance.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Exc.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord

open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux

/-- Direct zero-sorry reduction of `BlowupHardChordStatement` to the three flat
Section 9 sub-cards `EFL_HC_S9_BAL`, `EFL_HC_S9_EXC`, and `EFL_HC_S9_ABSORB`. -/
theorem hard_chord : BlowupHardChordStatement :=
  Absorb.hard_chord_of_bal_exc Balance.chord_balance Exc.v0_biregular_exceptional

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord
