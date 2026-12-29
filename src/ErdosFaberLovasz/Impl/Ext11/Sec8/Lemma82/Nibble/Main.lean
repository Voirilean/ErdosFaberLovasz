import ErdosFaberLovasz.Specs.Sec8Aux
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepMain

/-!
# Section 8.1: Lemma 8.1 (Nibble Lemma, `EXT11_S8_L82_NIB`)

Entry point exporting `nibble_lemma : NibbleLemmaStatement`, proved by combining
the deterministic multi-round Rödl Nibble reduction (`Iter.nibble_from_step`) with
the single-step probabilistic existence theorem (`StepMain.nibble_step`).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Main

open ErdosFaberLovasz.Specs.Sec8Aux
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter
open ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.StepMain

theorem nibble_lemma : NibbleLemmaStatement :=
  nibble_from_step nibble_step

end ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Main
