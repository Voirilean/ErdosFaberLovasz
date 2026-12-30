import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
import ErdosFaberLovasz.Specs.Thm39DirKoFinalConstructStages
import ErdosFaberLovasz.Specs.Thm39DirKoFinalS1Stages
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.RedBal.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Param.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Aux.Main

/-!
# Sections 5.1--5.9 of Osthus--Staden with the corrected kits: assembly

This module proves `ErdosFaberLovasz.Specs.Thm39DirKoFinalConstructStages.BalancedChainFix`
from the two flat child cards of the split of
`EXT11_S9_C96_T95_REG_T39_DIR_ABSORB_LARGE_KO_APPROX_CONSTRUCT_S1`:

* `...Construct.Prep.Main.prep_build_stage` (Sections 5.1--5.3): the slice core
  and the reservoir of the five thin auxiliary digraphs;
* `...Construct.RedBal.Main.red_bal_stage_fixed` (Sections 5.4--5.9): the red
  clusters, bridge vertices and balancing sequences producing `BalCert`.

The parameter tuple `P` is selected by the already proved `ParamStage` of
`...Fin.Prep.Param.Main.param_stage`, and the packaging of a `PrepCore` and a
`PrepReservoir` into a `FullPrepCert` is the already proved `AuxStage` of
`...Fin.Prep.Aux.Main.aux_stage`. The monotonicity of `BalCert` in its last
parameter `m_min` (`hm_min`) is used to transport the balanced certificate
from `max m_min m0` down to `m_min`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Balanced.Main

open ErdosFaberLovasz.Specs.Thm39DirKoFinalS1Stages
open ErdosFaberLovasz.Specs.Thm39DirKoFinalConstructStages
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep

/-- **Sections 5.1--5.9 of Osthus--Staden with the corrected kits**: the
balanced certificate `BalCert` exists for every admissible input digraph. -/
theorem balanced_chain_fix :
    ErdosFaberLovasz.Specs.Thm39DirKoFinalConstructStages.BalancedChainFix := by
  intro hreg hflow hmer haux
  intro α hα0 hα1
  obtain ⟨τ, hτ0, hτ1, _hτle, hrest⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Param.Main.param_stage α hα0 hα1
  refine ⟨τ, hτ0, hτ1, ?_⟩
  intro τ' hτ'0 hτ'le ν hν0 hντ η hη0 hη1
  obtain ⟨P, hP⟩ := hrest τ' hτ'0 hτ'le ν hν0 hντ η hη0 hη1
  refine ⟨P, hP, ?_⟩
  intro L_min m_min
  have hτ'1 : τ' < 1 := lt_of_le_of_lt hτ'le hτ1
  obtain ⟨L0, m0, hred'⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.RedBal.Main.red_bal_stage_fixed hreg hflow hmer haux α τ' ν η P
      hα0 hα1 hτ'0 hτ'1 hν0 hντ hη0 hη1 hP
  let L_min' := max L_min L0
  let m_min' := max m_min m0
  obtain ⟨n0, hn0, hbuild⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Main.prep_build_stage hreg hflow hmer haux α τ' ν η P hP L_min' m_min'
  refine ⟨n0, hn0, ?_⟩
  intro n hn V _fintype _dec hcard D hloop hrob r hr hregD
  obtain ⟨core, hres⟩ := hbuild n hn (V := V) hcard D hloop hrob r hr hregD
  obtain ⟨full⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Aux.Main.aux_stage (V := V) (D := D) (r := r) (η := η) (P := P)
      (L_min := L_min') (m_min := m_min') core hres
  have hbal := hred' L_min' m_min' (le_max_right L_min L0) (le_max_right m_min m0)
    (V := V) D r n hcard hloop hrob hr hregD full
  obtain ⟨c⟩ := hbal
  exact ⟨{ c with hm_min := le_trans (le_max_left m_min m0) c.hm_min }⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Balanced.Main
