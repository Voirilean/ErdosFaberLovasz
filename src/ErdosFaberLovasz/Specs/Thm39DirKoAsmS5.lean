import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux

/-!
# Section 5 interface for the *fixed* kits of Osthus--Staden

This file isolates the two halves of Section 5 of D. Osthus and K. Staden,
*Approximate Hamilton decompositions of robustly expanding regular digraphs*
(arXiv:1206.2810), phrased with the **fixed** kits of
`ErdosFaberLovasz.Specs.Thm39DirKoApproxAux`, i.e. with the corrected
`Lemma38FixedStatement`, `Lemma310FixedStatement` and
`Proposition43FixedStatement` taking the place of the refutable original
statements of `ErdosFaberLovasz.Specs.Thm39DirApproxAux`.

* `KoConstructStatement` (Sections 5.1--5.10): from the fixed regularity and
  flow kits, the merging kit and the remaining tools of Sections 3--4
  (Lemma 3.4, Lemmas 3.11--3.12, Lemma 4.4 and the finite Chernoff bounds of
  Proposition 3.1/Theorem 3.2), every loopless `r`-regular robust `(ν, τ)`-
  outexpander `D` on `n ≥ n₀` vertices with `r ≥ α n` carries a
  `ReadyCert D r η`: `r_p` pairwise edge-disjoint slices `G_i^* ⊆ D`, each
  `κ`-regular and decomposed into `κ` 1-factors, together with the reserved
  sparse digraphs `H_{3,i}` and the red-cluster conditions
  (Red0')--(Red7'), (B2''), so that `r_p κ ≥ (1 - η) r`.

* `KoMergeStatement` (Section 5.11): applying the general merging lemma
  (Lemma 4.5 of Osthus--Staden) repeatedly to the black cluster pairs of each
  slice turns each of the `r_p κ` 1-factors of the slices into a directed
  Hamilton cycle of `D`, and these Hamilton cycles are pairwise edge-disjoint.

The composition lemma `ko_assembly_of_stages` glues the two halves and yields
`KoApproxAssemblyStatement`, i.e. `ApproxKOStatement` (Theorem 1.1 of
Osthus--Staden, which is quoted as Theorem 1.3 of Kühn--Osthus,
arXiv:1202.6219).
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoAsmS5

/-- **Sections 5.1--5.10 of Osthus--Staden, with the fixed kits**: for every
`α ∈ (0,1)` there is `τ ∈ (0,1)` such that for all `0 < ν ≤ τ` and `η ∈ (0,1)`
there is `n₀` so that every loopless `r`-regular robust `(ν, τ)`-outexpander
`D` on `n ≥ n₀` vertices with `r ≥ α n` admits a `ReadyCert D r η` (the output
of Sections 5.1--5.10: the diregularity partition and the reduced
multidigraph, the `r̃` 1-factors, the thin auxiliary digraphs, the unwindings,
the slices `G_i`, the red clusters and bridge vertices, the balancing
sequences, the `κ`-regular spanning subdigraphs `G_i^*` with their 1-factor
decompositions, and the reserved digraphs `H_{3,i}`). -/
def KoConstructStatement : Prop :=
  ErdosFaberLovasz.Specs.Thm39DirKoApproxAux.RegularityKitFixed →
  ErdosFaberLovasz.Specs.Thm39DirKoApproxAux.FlowKitFixed →
  ErdosFaberLovasz.Specs.Thm39DirApproxAux.MergeKit →
  ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma34Statement →
  (ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma311Statement ∧
    ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma312Statement) →
  ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma44Statement →
  ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.ProbToolsStatement →
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V),
    ErdosFaberLovasz.Specs.Thm39Orientation.IsLooplessDigraph D →
    ErdosFaberLovasz.Specs.Thm39Orientation.IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
    ErdosFaberLovasz.Specs.Thm39Orientation.IsDigraphRegular D r →
  Nonempty (ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5.ReadyCert D r η)

/-- **Section 5.11 of Osthus--Staden, with the fixed kits**: from a
`ReadyCert D r η` (the output of Sections 5.1--5.10) and the general merging
lemma (Lemma 4.5 of Osthus--Staden) one obtains at least `(1 - η) r`
edge-disjoint directed Hamilton cycles of `D`, by merging the `r_p κ`
1-factors of the slices through the superregular black cluster pairs of the
reserved digraphs `H_{3,i}`. -/
def KoMergeStatement : Prop :=
  ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma45GeneralStatement →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
    ErdosFaberLovasz.Specs.Thm39Orientation.IsLooplessDigraph D →
    ∀ c : ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5.ReadyCert D r η,
    ∃ k : ℕ, (1 - η) * (r : ℝ) ≤ (k : ℝ) ∧ k ≤ r ∧
      ∃ C : Fin k → Finset (V × V),
        (∀ i, ErdosFaberLovasz.Specs.Thm39Orientation.IsDirHamiltonCycle D (C i)) ∧
        (∀ i j, i ≠ j → Disjoint (C i) (C j))

/-- Composition of the two halves of Section 5 of Osthus--Staden: the
construction of Sections 5.1--5.10 followed by the merging of Section 5.11
gives `KoApproxAssemblyStatement`, i.e. the approximate Hamilton decomposition
theorem `ApproxKOStatement`. -/
theorem ko_assembly_of_stages
    (hl34 : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma34Statement)
    (hl311 : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma311Statement ∧
      ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma312Statement)
    (hl44 : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma44Statement)
    (hprob : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.ProbToolsStatement)
    (hl45 : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma45GeneralStatement)
    (hcon : KoConstructStatement) (hmer : KoMergeStatement) :
    ErdosFaberLovasz.Specs.Thm39DirKoApproxAux.KoApproxAssemblyStatement := by
  intro hreg hflow hkit α hα0 hα1
  obtain ⟨τ, hτ0, hτ1, hstep⟩ :=
    hcon hreg hflow hkit hl34 hl311 hl44 hprob α hα0 hα1
  refine ⟨τ, hτ0, hτ1, ?_⟩
  intro ν hν0 hντ η hη0 hη1
  obtain ⟨n0, hn03, hc⟩ := hstep ν hν0 hντ η hη0 hη1
  refine ⟨n0, hn03, ?_⟩
  intro n hn0 V instF instDec hcard D hloop hexp r hr hregD
  obtain ⟨c⟩ := @hc n hn0 V instF instDec hcard D hloop hexp r hr hregD
  exact @hmer hl45 η hη0 hη1 V instF instDec D r hloop c

end ErdosFaberLovasz.Specs.Thm39DirKoAsmS5
