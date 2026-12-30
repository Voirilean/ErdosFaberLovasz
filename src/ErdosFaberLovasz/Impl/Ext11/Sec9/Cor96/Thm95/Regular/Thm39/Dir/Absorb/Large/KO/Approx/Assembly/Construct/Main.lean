import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoAsmS5
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Prep.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Red.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Slice.Main

/-!
# Sections 5.1--5.10 of Osthus--Staden with the *fixed* kits: the assembly

This module assembles `ErdosFaberLovasz.Specs.Thm39DirKoAsmS5.KoConstructStatement`
from the three flat stage cards of Section 5 of D. Osthus and K. Staden,
*Approximate Hamilton decompositions of robustly expanding regular digraphs*
(arXiv:1206.2810), phrased through the staged interfaces of
`ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage`:

* `Prep.Main.stage_prep` (Sections 5.1--5.3): `S5Chain PrepStage`, the
  diregularity partition, the reduced multidigraph `R(β)`, the `r̃`
  1-factors and the slices `G_i` with their `p`-clusters;
* `Red.Main.stage_red` (Sections 5.4--5.7):
  `S5Chain (fun n α τ ν η => PrepStage n α τ ν η → RedStage n α τ ν η)`, the
  red clusters, the bridge vertices and the incorporation of the exceptional
  sets;
* `Slice.Main.stage_slice` (Sections 5.8--5.10):
  `S5Chain (fun n α τ ν η => RedStage n α τ ν η → ReadyStage n α τ ν η)`, the
  balancing sequences, the `κ`-regular spanning subdigraphs `G_i^*` with
  their 1-factor decompositions and the reserved digraphs `H_{3,i}`.

The three chains are glued by the composition lemma `s5Chain_imp` of
`ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage` (applied twice), which
yields `S5Chain ReadyStage`; instantiating the resulting downward-closed
`τ`-chain at `τ' = τ` gives exactly the quantifier chain
`α → τ → ν → η → n₀ → n` of `KoConstructStatement`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Main

open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage

/-- **Sections 5.1--5.10 of Osthus--Staden with the fixed kits**: the
assembly of `KoConstructStatement` from the three stage cards. -/
theorem ko_construct :
    ErdosFaberLovasz.Specs.Thm39DirKoAsmS5.KoConstructStatement := by
  intro hreg hflow hmer hl34 hl31 hl44 hprob
  have hA := ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Prep.Main.stage_prep hreg hflow hmer hl34 hl31 hl44 hprob
  have hB := ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Red.Main.stage_red hreg hflow hmer hl34 hl31 hl44 hprob
  have hC := ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Slice.Main.stage_slice hreg hflow hmer hl34 hl31 hl44 hprob
  have h := s5Chain_imp (s5Chain_imp hA hB) hC
  intro α hα0 hα1
  obtain ⟨τ, hτ0, hτ1, hrest⟩ := h α hα0 hα1
  refine ⟨τ, hτ0, hτ1, ?_⟩
  intro ν hν0 hντ η hη0 hη1
  obtain ⟨n0, hn0, hf⟩ := hrest τ hτ0 (le_refl τ) ν hν0 hντ η hη0 hη1
  exact ⟨n0, hn0, fun n hn => hf n hn⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Main
