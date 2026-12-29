import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec8Aux
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Partition
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Main
import ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Reduction

namespace ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82

open ErdosFaberLovasz.Specs.Ext11Framework

theorem lemma82 (h7 : Sec7Bundle) : Lemma82Statement :=
  Reduction.lemma82_of_ingredients h7 Partition.hypergraph_partition Nibble.Main.nibble_lemma

end ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82
