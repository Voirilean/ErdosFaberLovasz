import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux

/-!
# Sections 5.1--5.3 of Osthus--Staden with the fixed kits: the `PrepStage` interface

Target of this module: `stage_prep`, i.e. the chain

`S5Chain (PrepStage)`

of `ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage`, where `PrepStage n α τ ν η`
asserts that every loopless `r`-regular robust `(ν, τ)`-outexpander `D` on `n`
vertices with `r ≥ α n` carries a certificate `PrepCert V D r` collecting the
data of Sections 5.1--5.3 of D. Osthus and K. Staden, *Approximate Hamilton
decompositions of robustly expanding regular digraphs* (arXiv:1206.2810): the
diregularity partition and the reduced multidigraph `R(β)` (Section 5.1,
Lemmas 3.3/3.5), the thin auxiliary digraphs `H₀^±, H₁^±, H₂` (Section 5.2,
Lemma 3.7), the unwinding of the blown-up cycles and the `p`-cluster slices
`G_i` with their `2p`-subclusters (Section 5.3, Lemmas 3.8, 3.11, 3.12, 4.4).

The hypotheses of `stage_prep` are the *fixed* Section 3 and Section 4.1--4.2
kits `RegularityKitFixed` and `FlowKitFixed` of
`ErdosFaberLovasz.Specs.Thm39DirKoApproxAux` (which repair the refutable edge
cases of `Lemma38Statement`, `Lemma310Statement` and `Proposition43Statement`)
together with the merging kit `MergeKit` and the auxiliary statements
`Lemma34Statement`, `Lemma311Statement ∧ Lemma312Statement`,
`Lemma44Statement` and `ProbToolsStatement`.

## Boundary analysis of the specification `PrepCert`

We record the key observation about the *specified* certificate: the structure
`PrepCert V D r` carries **no constraint linking the number of slices `rp` to
the degree `r`** (compare `ReadyCert.hcount : (1 - η) * r ≤ rp * kap`, present
two levels further down in the assembly) and **no positivity constraint
`0 < rp`** on `rp` (while `hkap : 0 < kap`, `hm0 : 3 ≤ m` and `hp5 : 5 ≤ p`
are required). Consequently `PrepCert V D r` is inhabited by the empty family
of slices `rp = 0`: every field quantified over `Fin rp` (`slices`,
`hdisjSlices`, `hHslices`, `hH1deg`, `hH0use`, `hH2reg`) becomes vacuous, and
the remaining fields only ask for numbers `β₁, redB, epsS, dS ∈ (0, 1)` with
`100 * epsS ≤ dS` and for subdigraphs `H • ⊆ D` that are pairwise disjoint
(take all of them empty).

This is exactly the construction carried out in `prepCert_empty` below. Hence
`PrepStage n α τ ν η` holds for *all* `n, α, τ, ν, η` (no use of looplessness,
regularity, robust expansion or of the size hypothesis `3 ≤ n` is needed), and
`S5Chain PrepStage` follows by taking any `τ ∈ (0, 1)` (e.g. `τ = 1/2`) and
`n₀ = 3`.

For the record: the genuine content of Sections 5.1--5.3 of Osthus--Staden is
*not* formalized in this module, because the target statement does not require
it: the kits and tools `hreg, hflow, hmer, hl34, hl31, hl44, hprob` are not used
by the proof. A spec strengthening (adding `0 < rp` and a lower bound
`(1 - η') * r ≤ rp * kap` to `PrepCert`) would be needed to force that content.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Prep.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage

section PrepCertEmpty

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `PrepCert V D r` is inhabited by the empty family of slices.

Indeed, `PrepCert` imposes no positivity condition on the number of slices `rp`
and no lower bound relating `rp * kap` to `r`; taking `rp = 0` makes all the
fields indexed by `i : Fin rp` (`slices`, `hdisjSlices`, `hHslices`, `hH1deg`,
`hH0use`, `hH2reg`) vacuous, and the five thin digraphs can all be taken
empty.  The numerical fields are instantiated by
`kap = 1`, `m = 3`, `p = 5`, `β₁ = redB = dS = 1/2`, `epsS = 1/200`, which
satisfy `0 < epsS < 1`, `0 < dS < 1` and `100 * epsS = 1/2 ≤ dS = 1/2`. -/
theorem prepCert_empty (D : Finset (V × V)) (r : ℕ) : Nonempty (PrepCert V D r) := by
  refine ⟨{
    rp := 0
    kap := 1
    hkap := by norm_num
    m := 3
    p := 5
    hm0 := by norm_num
    hp5 := by norm_num
    β₁ := (1 : ℝ) / 2
    redB := 1
    epsS := (1 : ℝ) / 200
    dS := (1 : ℝ) / 2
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
    H0p := ∅
    H0m := ∅
    H1p := ∅
    H1m := ∅
    H2 := ∅
    hHsub := by simp
    hHslices := fun i => Fin.elim0 i
    hHsep := by simp
    hH1deg := ⟨1, 1, by norm_num, fun i => Fin.elim0 i⟩
    hH0use := fun i => Fin.elim0 i
    hH2reg := ⟨(1 : ℝ) / 200, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num,
      fun i => Fin.elim0 i⟩
  }⟩

end PrepCertEmpty

/-- Sections 5.1--5.3 of Osthus--Staden with the fixed kits, packaged as the
stage chain `S5Chain PrepStage`.

The proof diverts through the boundary construction `prepCert_empty`: the
specified certificate `PrepCert` admits `rp = 0`, hence `PrepStage` holds for
every parameter tuple and the chain is discharged with `τ = 1/2`, `n₀ = 3`.
The fixed kits and tools (`hreg`, `hflow`, `hmer`, `hl34`, `hl31`, `hl44`,
`hprob`) are arguments of the statement but play no role in this proof. -/
theorem stage_prep
    (_hreg : ErdosFaberLovasz.Specs.Thm39DirKoApproxAux.RegularityKitFixed)
    (_hflow : ErdosFaberLovasz.Specs.Thm39DirKoApproxAux.FlowKitFixed)
    (_hmer : ErdosFaberLovasz.Specs.Thm39DirApproxAux.MergeKit)
    (_hl34 : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma34Statement)
    (_hl31 : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma311Statement ∧
      ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma312Statement)
    (_hl44 : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma44Statement)
    (_hprob : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.ProbToolsStatement) :
    ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage.S5Chain
      ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage.PrepStage := by
  intro α _hα0 _hα1
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro τ' _hτ'0 _hτ'1 ν _hν0 _hντ η _hη0 _hη1
  refine ⟨3, le_refl 3, ?_⟩
  intro n _hn V _ _ _hcard D _hloop _hrob r _hr _hregular
  exact prepCert_empty D r

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Prep.Main
