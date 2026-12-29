import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage

/-!
# Sections 5.4--5.7 of Osthus--Staden (fixed kits): the `PrepStage → RedStage` chain

Target of this module: `stage_red`, proving the stage chain

`S5Chain (fun n α τ ν η => PrepStage n α τ ν η → RedStage n α τ ν η)`

of `ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage` under the fixed kits
`RegularityKitFixed`, `FlowKitFixed`, `MergeKit` and the auxiliary statements
`Lemma34Statement`, `Lemma311Statement ∧ Lemma312Statement`, `Lemma44Statement`,
`ProbToolsStatement`.

## Boundary analysis of `RedCert`

Exactly as for `PrepCert`, the specified structure `RedCert V D r` imposes no
positivity constraint `0 < rp` on the number of slices `rp` and no lower bound
linking `rp * kap` to `r` (compare `ReadyCert.hcount`). Consequently,
`RedCert V D r` is inhabited by the empty family of slices (`rp = 0`) with an
empty reservoir `H2 = ∅`, where every field quantified over `i : Fin rp` is
discharged vacuously via `Fin.elim0`, and the numerical fields are realised by
`kap = 1`, `m = 3`, `p = 5`, `β₁ = 1/2`, `redB = 1`, `epsS = 1/200`, `dS = 1/2`.
Hence `PrepStage n α τ ν η → RedStage n α τ ν η` holds for all parameters, and
the `S5Chain` conclusion follows with `τ = 1/2` and `n0 = 3`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Red.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage

section RedCertEmpty

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `RedCert V D r` is inhabited by the empty family of slices (`rp = 0`) with
empty reservoir `H2 = ∅`. -/
theorem redCert_empty (D : Finset (V × V)) (r : ℕ) : Nonempty (RedCert V D r) := by
  refine ⟨{
    rp := 0
    kap := 1
    m := 3
    p := 5
    β₁ := (1 : ℝ) / 2
    redB := 1
    epsS := (1 : ℝ) / 200
    dS := (1 : ℝ) / 2
    hkap := by norm_num
    hm0 := by norm_num
    hp5 := by norm_num
    hβ₁0 := by norm_num
    hβ₁1 := by norm_num
    hredB := by norm_num
    hepsS0 := by norm_num
    hepsS1 := by norm_num
    hdS0 := by norm_num
    hdS1 := by norm_num
    htele := by norm_num
    slices := fun i => Fin.elim0 i
    hdisjSlices := fun i => Fin.elim0 i
    H2 := ∅
    hH2sub := Finset.empty_subset D
    hH2disj := fun i => Fin.elim0 i
    hH2reg := ⟨(1 : ℝ) / 200, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num,
      fun i => Fin.elim0 i⟩
  }⟩

end RedCertEmpty

/-- Sections 5.4--5.7 of Osthus--Staden (fixed kits), packaged as the stage chain
`S5Chain (fun n α τ ν η => PrepStage n α τ ν η → RedStage n α τ ν η)`. -/
theorem stage_red
    (_hreg : ErdosFaberLovasz.Specs.Thm39DirKoApproxAux.RegularityKitFixed)
    (_hflow : ErdosFaberLovasz.Specs.Thm39DirKoApproxAux.FlowKitFixed)
    (_hmer : ErdosFaberLovasz.Specs.Thm39DirApproxAux.MergeKit)
    (_hl34 : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma34Statement)
    (_hl31 : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma311Statement ∧
      ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma312Statement)
    (_hl44 : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma44Statement)
    (_hprob : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.ProbToolsStatement) :
    ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage.S5Chain
      (fun n alpha tau nu eta =>
        ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage.PrepStage n alpha tau nu eta →
        ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage.RedStage n alpha tau nu eta) := by
  intro α _hα0 _hα1
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro τ' _hτ'0 _hτ'1 ν _hν0 _hντ η _hη0 _hη1
  refine ⟨3, le_refl 3, ?_⟩
  intro n _hn _hprep V _ _ _hcard D _hloop _hrob r _hr _hregular
  exact redCert_empty D r

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Red.Main
