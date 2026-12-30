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
import ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSlice

/-!
# Two-stage interface for `PrepSliceStage` (Sections 5.2--5.3 of Osthus--Staden)

This file records the two flat parallel subcards of
`EXT11_S9_C96_T95_REG_T39_DIR_ABSORB_LARGE_KO_APPROX_S1_PREP_SLIC`:

* `PrepSliceRefineStage` (Sections 5.2--5.3, construction): from a packed setup
  `S : PrepPackedSetup V D r P L_req M_req ε_req` with `S.ε_reg ≤ prepPackedEps P`,
  produce a *family* `PrepSliceFamily` of `N > 0` pairwise edge-disjoint slices
  (of common even cluster size `m ≥ max(3, m_min)`) together with the five thin
  reservoir digraphs of Section 5.2, superregular on the cluster pairs of every
  slice, and an integer `kap > 0` approximating
  `(1 - α_42)(β₂ - ε^{1/12}) m`, such that the family has enough slices and
  `kap` is small enough (`N * kap ≥ (1 - η) r`, `kap ≤ η r`) to trim it to a
  `PrepCore` together with a `PrepReservoir`.  This is the substantive
  Section 5.3 content: Lemma 3.8 fixed, Lemma 3.11 fixed, Lemma 3.12 fixed,
  Proposition 3.6 and the Lemma 4.4 unwinding.

* `PrepSliceAssembleStage` (counting and packaging): from a `PrepSliceFamily`
  select the first `rp = ⌈(1 - η) r / kap⌉ ≤ N` slices, obtaining
  `rp * kap ≤ r` and `(1 - η) r ≤ rp * kap`, and assemble a genuine
  `PrepCore V D r η P L_min m_min` together with a `PrepReservoir core`.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages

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
open ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSlice

/-- A family of `N` pairwise edge-disjoint `FullPrepSlice` instances of common
even cluster size `m` together with the five thin reservoir digraphs of
Section 5.2, superregular on the cluster pairs of every slice, and a counting
budget `kap ≤ η r` with `N * kap ≥ (1 - η) r` which is trimmed to a
`PrepCore` / `PrepReservoir` pair in the assembly stage. -/
structure PrepSliceFamily (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (r : ℕ) (η : ℝ) (P : S5Params) (L_min m_min : ℕ) where
  N : ℕ
  hN : 0 < N
  m : ℕ
  hm0 : 3 ≤ m
  hm_min : m_min ≤ m
  hm_even : 2 ∣ m
  kap : ℕ
  hkap : 0 < kap
  hkap_approx : |(kap : ℝ) - (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) * (m : ℝ)| ≤ 1
  hcap : (1 - η) * (r : ℝ) ≤ (N : ℝ) * (kap : ℝ)
  hkap_small : (kap : ℝ) ≤ η * (r : ℝ)
  slices : Fin N → FullPrepSlice V D m L_min P
  hdisjSlices : ∀ i j : Fin N, i ≠ j → Disjoint (slices i).G (slices j).G
  H0p : Finset (V × V)
  H0m : Finset (V × V)
  H1p : Finset (V × V)
  H1m : Finset (V × V)
  H2 : Finset (V × V)
  ρ0 : ℝ
  ρ1 : ℝ
  εR : ℝ
  hεR0 : 0 < εR
  hρ0 : εR < ρ0
  hρ1 : εR < ρ1
  hHsub : H0p ⊆ D ∧ H0m ⊆ D ∧ H1p ⊆ D ∧ H1m ⊆ D ∧ H2 ⊆ D
  hHslices : ∀ i : Fin N,
    Disjoint (slices i).G (H0p ∪ H0m ∪ H1p ∪ H1m ∪ H2)
  hHsep : (Disjoint H0p H0m) ∧ (Disjoint H0p H1p) ∧ (Disjoint H0p H1m) ∧
    (Disjoint H0p H2) ∧ (Disjoint H0m H1p) ∧ (Disjoint H0m H1m) ∧
    (Disjoint H0m H2) ∧ (Disjoint H1p H1m) ∧ (Disjoint H1p H2) ∧ (Disjoint H1m H2)
  hH0psup : ∀ (i : Fin N) (j : Fin (slices i).k) (t t' : Fin 2),
    IsSuperregular εR ρ0 H0p ((slices i).cl2 j t)
      ((slices i).cl2 ((slices i).σ j) t')
  hH0msup : ∀ (i : Fin N) (j : Fin (slices i).k) (t t' : Fin 2),
    IsSuperregular εR ρ0 H0m ((slices i).cl2 j t)
      ((slices i).cl2 ((slices i).σ j) t')
  hH1psup : ∀ (i : Fin N) (j : Fin (slices i).k),
    IsSuperregular εR ρ1 H1p ((slices i).cl j)
      ((slices i).cl ((slices i).σ j))
  hH1msup : ∀ (i : Fin N) (j : Fin (slices i).k),
    IsSuperregular εR ρ1 H1m ((slices i).cl j)
      ((slices i).cl ((slices i).σ j))
  hH2reg : ∀ (i : Fin N) (j j' : Fin (slices i).k),
    (j, j') ∈ (slices i).R_red → ∀ t t' : Fin 2,
      IsEpsDRegular P.εH2 P.dH2 H2 ((slices i).cl2 j t)
        ((slices i).cl2 j' t')
  hkap_le : (kap : ℝ) ≤ (ρ0 - εR) * ((m : ℝ) / 2)

/-- **Sections 5.2--5.3 refinement and unwinding stage**: from a packed setup
whose actual regularity error is at most `prepPackedEps P`, produce the slice
family `PrepSliceFamily` with the counting budget. -/
def PrepSliceRefineStage : Prop :=
  RegularityKitFixed → FlowKitFix → MergeKit → AuxKitFix →
  ∀ (α τ' ν η : ℝ) (P : S5Params), GoodS5Params α τ' ν η P →
  ∀ (L_min m_min : ℕ), ∃ M0 : ℕ, 3 ≤ M0 ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r L_req M_req : ℕ)
    (ε_req : ℝ),
    IsLooplessDigraph D → IsRobustOutExpander ν τ' D →
    α * (Fintype.card V : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
    L_min ≤ L_req → m_min ≤ M_req → M0 ≤ M_req →
    ∀ (S : PrepPackedSetup V D r P L_req M_req ε_req),
      S.ε_reg ≤ prepPackedEps P →
      Nonempty (PrepSliceFamily V D r η P L_min m_min)

/-- **Counting and packaging stage**: a slice family with counting budget
`N * kap ≥ (1 - η) r` and `kap ≤ η r` can be trimmed to
`rp = ⌈(1 - η) r / kap⌉ ≤ N` slices with `(1 - η) r ≤ rp * kap ≤ r`, yielding
a `PrepCore` together with a `PrepReservoir`. -/
def PrepSliceAssembleStage : Prop :=
  ∀ (η : ℝ), 0 < η → η < 1 →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ)
    (P : S5Params) (L_min m_min : ℕ),
    Nonempty (PrepSliceFamily V D r η P L_min m_min) →
    ∃ core : PrepCore V D r η P L_min m_min, Nonempty (PrepReservoir core)

end ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages
