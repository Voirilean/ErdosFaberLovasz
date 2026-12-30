import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
import ErdosFaberLovasz.Specs.SecFiveFinPrepPack
import ErdosFaberLovasz.Specs.Thm39DirKoFinalS1Stages
import ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSlice
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Pack.Carve.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Multi.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Slice.Main

/-!
# Sections 5.1--5.3 of Osthus--Staden (corrected kits): assembly of `PrepBuildStage`

Reduction from the two flat children
* `PrepMultiFromKits` (Section 5.1 regularity skeleton, `PrepMultiSetupStatement`),
* `PrepSliceStage` (Sections 5.2--5.3 refinement/unwinding/slice extraction),
and the mainline Section 5.2 carving theorem `prep_carve_from_multi`
(`PrepCarveFromMultiStatement`) to `ErdosFaberLovasz.Specs.Thm39DirKoFinalS1Stages.PrepBuildStage`.

For a good parameter tuple `P`, `L_min`, `m_min` we invoke the slice stage to get
its cluster-size threshold `M0`, choose `ε_req = prepPackedEps P`, obtain from
`prep_carve_from_multi` the carving parameters `(ε_0, M_carve)`, choose
`L_req = L_min` and `M_req = max (max M0 M_carve) m_min`, and invoke the Section
5.1 stage `PrepMultiFromKits`.  For every sufficiently large admissible `D` this
yields a `PrepMultiSetup`, which `prep_carve_from_multi` turns into a
`PrepPackedSetup` with regularity error `≤ prepPackedEps P`; `PrepSliceStage`
then produces the slice core `PrepCore` and the reservoir `PrepReservoir`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
open ErdosFaberLovasz.Specs.SecFiveFinPrepPack
open ErdosFaberLovasz.Specs.Thm39DirKoFinalS1Stages
open ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSlice

theorem prep_build_stage : PrepBuildStage := by
  intro hreg hflow hmer haux α τ' ν η P hP L_min m_min
  -- Section 5.3 stage: extract its cluster-size threshold `M0`.
  obtain ⟨M0, _hM0_ge3, hslice⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Slice.Main.prep_slice_stage
      hreg hflow hmer haux α τ' ν η P hP L_min m_min
  -- Section 5.2 carving parameters for the requested regularity error.
  let ε_req : ℝ := prepPackedEps P
  have hεreq_pos : 0 < ε_req := prepPackedEps_pos hP
  obtain ⟨ε_0, M_carve, hε0_pos, hε0_le, _hMcarve_ge3, hcarve⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Pack.Carve.Main.prep_carve_from_multi
      α τ' ν η P hP ε_req hεreq_pos
  let L_req : ℕ := L_min
  let M_req : ℕ := max (max M0 M_carve) m_min
  have hM0_le : M0 ≤ M_req :=
    le_trans (le_max_left M0 M_carve) (le_max_left (max M0 M_carve) m_min)
  have hMcarve_le : M_carve ≤ M_req :=
    le_trans (le_max_right M0 M_carve) (le_max_left (max M0 M_carve) m_min)
  have hmm_le : m_min ≤ M_req := le_max_right (max M0 M_carve) m_min
  -- Section 5.1 stage.
  obtain ⟨n0, hn0_ge3, hmulti⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Multi.Main.prep_multi_from_kits
      hreg hflow hmer haux α τ' ν η P hP L_req M_req ε_0 hε0_pos hε0_le
  refine ⟨n0, hn0_ge3, ?_⟩
  intro n hn V _ _ hcard D hloop hrob r hr hregD
  obtain ⟨S0⟩ := hmulti n hn hcard D hloop hrob r hr hregD
  obtain ⟨S⟩ := hcarve D r L_req M_req hMcarve_le S0
  have hr' : α * (Fintype.card V : ℝ) ≤ (r : ℝ) := by
    rw [hcard]; exact hr
  exact hslice D r L_req M_req ε_req
    hloop hrob hr' hregD le_rfl hmm_le hM0_le S S.hε_le

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Main
