import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Thm61Tools
import ErdosFaberLovasz.Specs.Thm61Fixed
import ErdosFaberLovasz.Impl.Thm61.Kahn46
import ErdosFaberLovasz.Impl.Thm61.Molloy64
import ErdosFaberLovasz.Impl.Thm61.Prop63
import ErdosFaberLovasz.Impl.Thm61.Lem62
import ErdosFaberLovasz.Impl.Thm61.Cor65
import ErdosFaberLovasz.Impl.Thm61Fixed.Lem51
import ErdosFaberLovasz.Impl.Thm61Fixed.Prop68
import ErdosFaberLovasz.Impl.Thm61Fixed.Prop69
import ErdosFaberLovasz.Impl.Thm61Fixed.Prop610
import ErdosFaberLovasz.Impl.Thm61Fixed.Asm61

/-!
# Theorem 6.1 of Kang--Kelly--Kühn--Methuku--Osthus

This module assembles `Chain P61` (Theorem 6.1, Section 6 of arXiv:2101.04698v3) from the
auxiliary results of Sections 4--6: Kahn's Theorem 4.6, the Molloy--Reed Theorem 6.4,
Lemma 5.1, the Reordering Lemma 6.2 (with Proposition 6.3), Corollary 6.5, and
Propositions 6.8, 6.9 and 6.10.  Lemma 5.1 and Proposition 6.8 are used through the
corrected statements `Lemma51Fixed` and `Prop68Fixed` of
`ErdosFaberLovasz.Specs.Thm61Fixed`, since the corresponding statements of
`ErdosFaberLovasz.Specs.Thm61Tools` are false (they are refutable in the kernel).
-/

namespace ErdosFaberLovasz.Impl.Thm61

/-- Theorem 6.1 of Kang--Kelly--Kühn--Methuku--Osthus under the full parameter hierarchy
(2.1): every `n`-vertex linear hypergraph all of whose edges have size greater than `r1`
has a proper edge-colouring with `n` colours which is of Type A or of Type B. -/
theorem thm61 :
    ErdosFaberLovasz.Specs.PaperFramework.Chain ErdosFaberLovasz.Specs.PaperFramework.P61 :=
  ErdosFaberLovasz.Impl.Thm61Fixed.Asm61.asm61
    ErdosFaberLovasz.Impl.Thm61Fixed.Lem51.lem51
    (ErdosFaberLovasz.Impl.Thm61.Lem62.lem62 ErdosFaberLovasz.Impl.Thm61.Prop63.prop63)
    (ErdosFaberLovasz.Impl.Thm61.Cor65.cor65
      ErdosFaberLovasz.Impl.Thm61.Molloy64.molloy64)
    ErdosFaberLovasz.Impl.Thm61Fixed.Prop68.prop68
    (ErdosFaberLovasz.Impl.Thm61Fixed.Prop69.prop69
      ErdosFaberLovasz.Impl.Thm61Fixed.Prop68.prop68)
    (ErdosFaberLovasz.Impl.Thm61Fixed.Prop610.prop610
      ErdosFaberLovasz.Impl.Thm61.Kahn46.kahn46
      ErdosFaberLovasz.Impl.Thm61Fixed.Prop68.prop68)

end ErdosFaberLovasz.Impl.Thm61
