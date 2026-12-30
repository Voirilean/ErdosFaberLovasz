import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Balanced
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Slice.Balanced.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Slice.Step.Main
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Balanced

/-!
# Sections 5.8--5.10 of Osthus--Staden: reduction to the Sections 5.1--5.9 and 5.10 children

This module is the reduction file of the split of the card
`..._ABSORB_LARGE_KO_APPROX_ASM_READY_S3` into the two flat direct children

* `..._READY_S3A`, proving `BalancedChain` (Sections 5.1--5.9: the balanced
  certificates `BalancedCert`), and
* `..._READY_S3B`, proving `SliceChain` (Section 5.10: the `kappa`-regular
  slices `G_i^*`, their 1-factor decompositions and the reserved digraphs
  `H_{3,i}`).

Given a `BalancedCert P D r eta` with cluster size at least `m0(P)` from the
first child and the Section 5.10 step of the second child we obtain
`Nonempty (ReadyCert D r eta)`, hence `S5Chain (RedStage -> ReadyStage)`.
The `RedStage` hypothesis is not used: the balanced certificate is constructed
directly from `D` and the kits by the first child.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Slice.Main

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Balanced

theorem stage_slice
    (hreg : RegularityKitFixed) (hflow : FlowKitFixed) (hmer : MergeKit)
    (hl34 : Lemma34Statement) (hl31 : Lemma311Statement ∧ Lemma312Statement)
    (hl44 : Lemma44Statement) (hprob : ProbToolsStatement) :
    S5Chain (fun n alpha tau nu eta => RedStage n alpha tau nu eta → ReadyStage n alpha tau nu eta) := by
  intro α hα0 hα1
  obtain ⟨τ₁, hτ₁0, hτ₁1, hA⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Slice.Balanced.Main.stage_balanced hreg hflow hmer hl34 hl31 hl44 hprob α hα0 hα1
  obtain ⟨τ₂, hτ₂0, hτ₂1, hB⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Slice.Step.Main.slice_step hreg hflow hmer hl34 hl31 hl44 hprob α hα0 hα1
  refine ⟨min τ₁ τ₂, lt_min hτ₁0 hτ₂0, lt_of_le_of_lt (min_le_left _ _) hτ₁1, ?_⟩
  intro τ' hτ'0 hτ'le ν hν0 hντ η hη0 hη1
  have hτ'1 : τ' ≤ τ₁ := le_trans hτ'le (min_le_left _ _)
  have hτ'2 : τ' ≤ τ₂ := le_trans hτ'le (min_le_right _ _)
  obtain ⟨P, hP, m0, hm0, hstep⟩ := hB τ' hτ'0 hτ'2 ν hν0 hντ η hη0 hη1
  obtain ⟨n0, hn03, hA'⟩ := hA τ' hτ'0 hτ'1 ν hν0 hντ η hη0 hη1 P hP m0
  refine ⟨n0, hn03, ?_⟩
  intro n hn
  intro _hRed V hV hVdec hcard D hloop hrob r hr hregD
  obtain ⟨c, hc⟩ := hA' n hn hcard D hloop hrob r hr hregD
  exact hstep D r hloop c hc

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Slice.Main
