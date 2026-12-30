import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
import ErdosFaberLovasz.Specs.Thm39DirKoTrueAux

/-!
# Flat stage interfaces for Section 5 of Osthus-Staden (true toolkit)

Defines the four independent stage propositions (`PrepBuildStageTrue`,
`RedBalStageTrue`, `SliceStageTrue`, `MergeStageTrue`) used to split `S5ASM`.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoTrueS5Stages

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
open ErdosFaberLovasz.Specs.Thm39DirKoTrueAux

/-- Section 4.1-4.2 flow and 1-factorization kit with the true Lemma 4.2. -/
abbrev FlowKitTrue : Prop :=
  Lemma41Statement ∧ Lemma42TrueStatement ∧ Proposition43FixedStatement

/-- Auxiliary toolkit with Lemma 3.4 (fixed), Lemmas 3.11-3.12 (true),
Lemma 4.4, probability tools, and Lemma 4.5 (fixed). -/
abbrev AuxKitTrue : Prop :=
  Lemma34FixedStatement ∧
  (Lemma311TrueStatement ∧ Lemma312TrueStatement) ∧
  Lemma44Statement ∧
  ProbToolsStatement ∧
  Lemma45GeneralFixedStatement

/-- Strengthened Section 5.1 parameter validity including the nonlinear
Lemma 4.2 smallness condition `100 * eps12 P.epsBal ≤ P.α_42 * (P.β₂ - eps12 P.epsBal)`
and `10 * P.β₂ ≤ P.β₁`. -/
def GoodS5ParamsTrue (α τ' ν η : ℝ) (P : S5Params) : Prop :=
  GoodS5Params α τ' ν η P ∧
  100 * eps12 P.epsBal ≤ P.α_42 * (P.β₂ - eps12 P.epsBal) ∧
  10 * P.β₂ ≤ P.β₁

/-- Enriched ready certificate carrying cluster-size lower bound, parameter
alignment with `P`, `kap` approximation, and pairwise disjointness of the
reserved digraphs `H3 i`. -/
structure ReadyCertTrue (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (r : ℕ) (η : ℝ) (P : S5Params) (m_min : ℕ) where
  base : ReadyCert D r η
  hm_min : m_min ≤ base.m
  hp_eq : base.p = P.p
  hβ₁_eq : base.β₁ = P.β₁
  hepsS_eq : base.epsS = P.epsS
  hdS_eq : base.dS = P.dH3
  hkap_approx : |(base.kap : ℝ) - (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) * (base.m : ℝ)| ≤ 1
  hH3disjSelf : ∀ i j : Fin base.rp, i ≠ j → Disjoint (base.H3 i) (base.H3 j)

/-- Stage 1 (Sections 5.1-5.3): build slice core and five-digraph reservoir. -/
def PrepBuildStageTrue : Prop :=
  RegularityKitFixed → FlowKitTrue → MergeKit → AuxKitTrue →
  ∀ (α τ' ν η : ℝ) (P : S5Params), GoodS5ParamsTrue α τ' ν η P →
    BuildStage α τ' ν η P

/-- Stage 2 (Sections 5.4-5.9): red clusters, bridges, and balancing sequences. -/
def RedBalStageTrue : Prop :=
  RegularityKitFixed → FlowKitTrue → MergeKit → AuxKitTrue →
  ∀ (α τ' ν η : ℝ) (P : S5Params),
    0 < α → α < 1 → 0 < τ' → τ' < 1 → 0 < ν → ν ≤ τ' → 0 < η → η < 1 →
    GoodS5ParamsTrue α τ' ν η P →
    ∃ L0 m0 : ℕ,
    ∀ (L_min m_min : ℕ), L0 ≤ L_min → m0 ≤ m_min →
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (D : Finset (V × V)) (r n : ℕ),
      Fintype.card V = n →
      IsLooplessDigraph D →
      IsRobustOutExpander ν τ' D →
      α * (n : ℝ) ≤ (r : ℝ) →
      IsDigraphRegular D r →
      FullPrepCert V D r η P L_min m_min →
      Nonempty (BalCert V D r η P m_min)

/-- Stage 3 (Sections 5.9-5.10): extract regular 1-factor slices and stable H3. -/
def SliceStageTrue : Prop :=
  RegularityKitFixed → FlowKitTrue → MergeKit → AuxKitTrue →
  ∀ (α τ' ν η : ℝ) (P : S5Params),
    0 < α → α < 1 → 0 < τ' → τ' < 1 → 0 < ν → ν ≤ τ' → 0 < η → η < 1 →
    GoodS5ParamsTrue α τ' ν η P →
    ∃ m0 : ℕ,
    ∀ (m_min : ℕ), m0 ≤ m_min →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
      IsLooplessDigraph D →
      BalCert V D r η P m_min →
      Nonempty (ReadyCertTrue V D r η P m_min)

/-- Stage 4 (Section 5.11): merge 1-factors in ReadyCertTrue into Hamilton cycles. -/
def MergeStageTrue : Prop :=
  RegularityKitFixed → FlowKitTrue → MergeKit → AuxKitTrue →
  ∀ (α τ' ν η : ℝ) (P : S5Params),
    0 < α → α < 1 → 0 < τ' → τ' < 1 → 0 < ν → ν ≤ τ' → 0 < η → η < 1 →
    GoodS5ParamsTrue α τ' ν η P →
    ∃ m0 : ℕ,
    ∀ (m_min : ℕ), m0 ≤ m_min →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r n : ℕ),
      Fintype.card V = n →
      IsLooplessDigraph D →
      IsRobustOutExpander ν τ' D →
      α * (n : ℝ) ≤ (r : ℝ) →
      IsDigraphRegular D r →
      ReadyCertTrue V D r η P m_min →
      ∃ k : ℕ, (1 - η) * (r : ℝ) ≤ (k : ℝ) ∧ k ≤ r ∧
        ∃ C : Fin k → Finset (V × V),
          (∀ i, IsDirHamiltonCycle D (C i)) ∧
          (∀ i j, i ≠ j → Disjoint (C i) (C j))

end ErdosFaberLovasz.Specs.Thm39DirKoTrueS5Stages
