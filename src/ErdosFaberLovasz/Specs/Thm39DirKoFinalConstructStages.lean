import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep

/-!
# Staged interfaces for the corrected Sections 5.1--5.10 construction

This file records the two stage statements into which the card
`EXT11_S9_C96_T95_REG_T39_DIR_ABSORB_LARGE_KO_APPROX_CONSTRUCT` (the
Sections 5.1--5.10 construction of D. Osthus and K. Staden,
*Approximate Hamilton decompositions of robustly expanding regular digraphs*,
arXiv:1206.2810, with the corrected kits `RegularityKitFixed`, `FlowKitFix`,
`MergeKit`, `AuxKitFix`) is split.

* `BalancedChainFix` (Sections 5.1--5.9): the diregularity partition and
  reduced multidigraphs (Lemmas 3.3--3.5, with Lemma 3.4 in its corrected
  form), the thin auxiliary digraphs `H_0^\pm, H_1^\pm, H_2` (Lemma 3.7), the
  unwinding and `p`-cluster slices (Lemmas 3.8, 3.11, 3.12 in their corrected
  forms, Lemma 4.4), the red clusters and bridge vertices (Sections 5.4--5.7),
  and the balancing sequences via Lemma 4.1 and Lemma 3.9 (Sections 5.8--5.9),
  producing the quantitative balanced certificate `BalCert` of
  `ErdosFaberLovasz.Specs.Thm39SecFiveFinAux` for a good parameter tuple
  `P : S5Params` chosen together with `tau`.

* `SliceStageFix` (Sections 5.9--5.10): for every good parameter tuple `P` and
  every balanced certificate `BalCert` with cluster size at least `m_0(P)`,
  the corrected Lemma 4.2 and Proposition 4.3 produce the `kappa`-regular
  spanning subdigraphs `G_i^*` with their `kappa` 1-factor decompositions, and
  Lemma 3.7 and Proposition 3.6(ii) produce the reserved digraphs `H_{3,i}`
  with the stability property of Claim 5.7, yielding a ready certificate
  `ReadyCert D r eta` of `ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5`.

Both stages take the four corrected kits as hypotheses (uniformly, so that
they can be instantiated along the same parameter chain `alpha -> tau -> nu ->
eta -> n0 -> n` and composed in `.../Final/Construct/Main.lean`).
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoFinalConstructStages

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

/-- **Sections 5.1--5.9 of Osthus--Staden with the corrected kits**: for every
`alpha` there is `tau` such that for all `0 < tau' <= tau`, `0 < nu <= tau'`
and `0 < eta < 1` one can choose a good parameter tuple `P` (the Section 5.1
constant hierarchy satisfying `GoodS5Params`, including the counting
compatibility between `r_p kappa` and the slice density `beta_1`), so that
every loopless `r`-regular robust `(nu, tau')`-outexpander `D` on `n >= n0`
vertices with `r >= alpha n` carries a balanced certificate
`BalCert V D r eta P m_min` for every prescribed cluster-size lower bound
`m_min` and every prescribed lower bound `L_min` on the number of clusters. -/
def BalancedChainFix : Prop :=
  RegularityKitFixed → FlowKitFix → MergeKit → AuxKitFix →
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ τ' : ℝ, 0 < τ' → τ' ≤ τ →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ' →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∃ P : S5Params, GoodS5Params α τ' ν η P ∧
  ∀ L_min m_min : ℕ,
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D → IsRobustOutExpander ν τ' D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
  Nonempty (BalCert V D r η P m_min)

/-- **Sections 5.9--5.10 of Osthus--Staden with the corrected kits**: for every
good parameter tuple `P`, there is a threshold `m0` such that every balanced
certificate `BalCert V D r eta P m_min` with cluster size at least `m0` yields
a ready certificate `ReadyCert D r eta`: the corrected Lemma 4.2 and
Proposition 4.3 split off the `kappa`-regular spanning subdigraphs `G_i^*`
with their `kappa` 1-factor decompositions, and Lemma 3.7 and
Proposition 3.6(ii) give the reserved digraphs `H_{3,i}` together with the
stability property of Claim 5.7. -/
def SliceStageFix : Prop :=
  RegularityKitFixed → FlowKitFix → MergeKit → AuxKitFix →
  ∀ (α τ' ν η : ℝ) (P : S5Params),
    0 < α → α < 1 → 0 < τ' → τ' < 1 → 0 < ν → ν ≤ τ' → 0 < η → η < 1 →
    GoodS5Params α τ' ν η P →
  ∃ m0 : ℕ,
  ∀ (m_min : ℕ), m0 ≤ m_min →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
    IsLooplessDigraph D →
    BalCert V D r η P m_min →
    Nonempty (ReadyCert D r η)

end ErdosFaberLovasz.Specs.Thm39DirKoFinalConstructStages
