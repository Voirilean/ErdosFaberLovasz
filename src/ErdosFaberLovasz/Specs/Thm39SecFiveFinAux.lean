import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage

/-!
# Quantitative staged interfaces for Sections 5.1--5.10 of Osthus--Staden
-/

namespace ErdosFaberLovasz.Specs.Thm39SecFiveFinAux

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage

/-- Fixed constant hierarchy chosen in Section 5.1 before `n0`. -/
structure S5Params where
  p : ℕ
  γ : ℝ
  β₁ : ℝ
  dH3 : ℝ
  β₂ : ℝ
  epsBal : ℝ
  epsS : ℝ
  α'_42 : ℝ
  α_42 : ℝ
  εH2 : ℝ
  dH2 : ℝ
  αR : ℝ
  νR : ℝ
  τR : ℝ

/-- Validity conditions on `S5Params`. -/
def ValidS5Params (α τ' ν η : ℝ) (P : S5Params) : Prop :=
  0 < α ∧ α < 1 ∧ 0 < τ' ∧ τ' < 1 ∧ 0 < ν ∧ ν ≤ τ' ∧ 0 < η ∧ η < 1 ∧
  5 ≤ P.p ∧ Nat.Prime P.p ∧
  0 < P.γ ∧ P.γ < 1 ∧
  0 < P.β₁ ∧ P.β₁ < 1 ∧
  0 < P.dH3 ∧ P.dH3 < 1 ∧
  0 < P.β₂ ∧ P.β₂ < 1 ∧
  P.dH3 + P.β₂ ≤ P.β₁ ∧
  0 < P.epsBal ∧ P.epsBal < 1 ∧
  100 * eps12 P.epsBal ≤ P.dH3 ∧
  100 * eps12 P.epsBal ≤ P.β₂ ∧
  eps12 P.epsBal ≤ P.β₁ / (P.p : ℝ) ∧
  P.β₁ / (P.p : ℝ) ≤ P.dH3 ∧
  P.epsS = 2 * Real.sqrt (P.β₁ / (P.p : ℝ)) ∧
  0 < P.epsS ∧ P.epsS < 1 ∧
  100 * P.epsS ≤ P.dH3 ∧
  0 < P.β₂ - eps12 P.epsBal ∧ P.β₂ - eps12 P.epsBal < 1 ∧
  0 < P.α'_42 ∧ P.α'_42 < 1 ∧
  0 < P.α_42 ∧ P.α_42 ≤ 1 / 2 ∧
  100 * eps12 P.epsBal ≤ P.β₂ - eps12 P.epsBal ∧
  100 * (P.β₂ - eps12 P.epsBal) ≤ P.α'_42 ∧
  100 * P.α'_42 ≤ P.α_42 ∧
  0 < P.εH2 ∧ P.εH2 < 1 ∧
  0 < P.dH2 ∧ P.dH2 < 1 ∧
  100 * P.εH2 ≤ P.dH2 ∧
  0 < P.αR ∧ P.αR < 1 ∧
  0 < P.νR ∧ P.νR ≤ P.τR ∧ 100 * P.τR ≤ P.αR

section Prep

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Quantitative slice data at the end of Section 5.3. -/
structure FullPrepSlice (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (m L_min : ℕ) (P : S5Params) where
  k : ℕ
  hk3 : 3 ≤ k
  hk_min : L_min ≤ k
  cl : Fin k → Finset V
  σ : Equiv.Perm (Fin k)
  hσ : ∀ j : Fin k, σ j ≠ j
  hcyc : ∀ j : Fin k, 3 ≤ (permOrbit σ j).card
  hcard : ∀ j : Fin k, (cl j).card = m
  hdisj : ∀ j j' : Fin k, j ≠ j' → Disjoint (cl j) (cl j')
  exc : Finset V
  hcover : ∀ v : V, v ∈ exc ↔ ∀ j : Fin k, v ∉ cl j
  hexc_small : (exc.card : ℝ) ≤ P.γ * (Fintype.card V : ℝ)
  G : Finset (V × V)
  hGsub : G ⊆ D
  hNonred : ∀ a ∈ G, ∃ j : Fin k, a.1 ∈ cl j ∧ a.2 ∈ cl (σ j)
  hSup : ∀ j : Fin k, IsSuperregular P.epsBal P.β₁ G (cl j) (cl (σ j))
  cl2 : Fin k → Fin 2 → Finset V
  hcl2card : ∀ (j : Fin k) (t : Fin 2), (cl2 j t).card = m / 2
  hcl2disj : ∀ j : Fin k, Disjoint (cl2 j 0) (cl2 j 1)
  hcl2cover : ∀ j : Fin k, cl2 j 0 ∪ cl2 j 1 = cl j
  R_red : Finset (Fin k × Fin k)
  hRred_loop : IsLooplessDigraph R_red
  hRred_exp : IsRobustOutExpander P.νR P.τR R_red
  hRred_deg : ∀ j : Fin k,
    P.αR * (k : ℝ) ≤ (dOut R_red j : ℝ) ∧ P.αR * (k : ℝ) ≤ (dIn R_red j : ℝ)

/-- Genuine quantitative certificate at the end of Sections 5.1--5.3. -/
structure FullPrepCert (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (r : ℕ) (η : ℝ) (P : S5Params) (L_min m_min : ℕ) where
  rp : ℕ
  hrp : 0 < rp
  kap : ℕ
  hkap : 0 < kap
  m : ℕ
  hm0 : 3 ≤ m
  hm_min : m_min ≤ m
  hm_even : 2 ∣ m
  hcount : (1 - η) * (r : ℝ) ≤ ((rp * kap : ℕ) : ℝ)
  hcountle : rp * kap ≤ r
  hkap_approx : |(kap : ℝ) - (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) * (m : ℝ)| ≤ 1
  slices : Fin rp → FullPrepSlice V D m L_min P
  hdisjSlices : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).G (slices j).G
  H0p : Finset (V × V)
  H0m : Finset (V × V)
  H1p : Finset (V × V)
  H1m : Finset (V × V)
  H2 : Finset (V × V)
  hHsub : H0p ⊆ D ∧ H0m ⊆ D ∧ H1p ⊆ D ∧ H1m ⊆ D ∧ H2 ⊆ D
  hHslices : ∀ i : Fin rp, Disjoint (slices i).G (H0p ∪ H0m ∪ H1p ∪ H1m ∪ H2)
  hHsep : (Disjoint H0p H0m) ∧ (Disjoint H0p H1p) ∧ (Disjoint H0p H1m) ∧
    (Disjoint H0p H2) ∧ (Disjoint H0m H1p) ∧ (Disjoint H0m H1m) ∧
    (Disjoint H0m H2) ∧ (Disjoint H1p H1m) ∧ (Disjoint H1p H2) ∧ (Disjoint H1m H2)
  hH1deg : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧
    ∀ i : Fin rp, ∀ x : V, x ∉ (slices i).exc →
      c₁ ≤ (dOut H1p x : ℝ) ∧ (dOut H1p x : ℝ) ≤ c₂ ∧
      c₁ ≤ (dIn H1m x : ℝ) ∧ (dIn H1m x : ℝ) ≤ c₂
  hH0use : ∀ i : Fin rp, ∀ j : Fin (slices i).k, ∀ t t' t'' : Fin 2,
    ∃ U : Finset V, U ⊆ (slices i).cl2 j t ∧
      ((slices i).cl2 j t).card ≤ 2 * U.card ∧
      ∀ x ∈ U,
        kap ≤ outTo H0p x ((slices i).cl2 ((slices i).σ j) t') ∧
        kap ≤ inFrom H0m x ((slices i).cl2 ((slices i).σ.symm j) t'')
  hH2reg : ∀ i : Fin rp, ∀ j j' : Fin (slices i).k, (j, j') ∈ (slices i).R_red →
    ∀ t t' : Fin 2,
      IsEpsDRegular P.εH2 P.dH2 H2 ((slices i).cl2 j t) ((slices i).cl2 j' t')

end Prep

section Bal

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Slice data at the end of Section 5.8. -/
structure BalSlice (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (kap m : ℕ) (P : S5Params) where
  k : ℕ
  hk3 : 3 ≤ k
  cl : Fin k → Finset V
  σ : Equiv.Perm (Fin k)
  hσ : ∀ j : Fin k, σ j ≠ j
  hcard : ∀ j : Fin k, (cl j).card = m
  hdisj : ∀ j j' : Fin k, j ≠ j' → Disjoint (cl j) (cl j')
  hcyc : ∀ j : Fin k, 3 ≤ (permOrbit σ j).card
  exc : Finset V
  hcover : ∀ v : V, v ∈ exc ↔ ∀ j : Fin k, v ∉ cl j
  G : Finset (V × V)
  hGsub : G ⊆ D
  R : Finset (V × V)
  hRsub : R ⊆ G
  hExcIndep : ∀ a ∈ G, a.1 ∈ exc → a.2 ∉ exc
  hNonred : ∀ a ∈ G, a ∉ R → ∃ j : Fin k, a.1 ∈ cl j ∧ a.2 ∈ cl (σ j)
  hExcOut : ∀ x ∈ exc, (R.filter (fun a => a.1 = x)).card = kap
  hExcIn : ∀ x ∈ exc, (R.filter (fun a => a.2 = x)).card = kap
  hDegOut : ∀ y : V, y ∉ exc →
    ((R.filter (fun a => a.1 = y)).card : ℝ) ≤ P.α'_42 * (P.β₂ - eps12 P.epsBal) * (m : ℝ)
  hDegIn : ∀ y : V, y ∉ exc →
    ((R.filter (fun a => a.2 = y)).card : ℝ) ≤ P.α'_42 * (P.β₂ - eps12 P.epsBal) * (m : ℝ)
  hRed6 : Disjoint (redOutClusters cl R) (redInClusters cl R)
  hRed5out : ∀ j : Fin k, j ∈ redOutClusters cl R →
    σ j ∈ redInClusters cl R ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ P.p - 3 →
        ((σ.symm ^ t) j) ∉ redOutClusters cl R ∪ redInClusters cl R
  hRed5in : ∀ j : Fin k, j ∈ redInClusters cl R →
    σ.symm j ∈ redOutClusters cl R ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ P.p - 3 →
        ((σ ^ t) j) ∉ redOutClusters cl R ∪ redInClusters cl R
  hRed4 : ∀ j : Fin k,
    (j ∈ redOutClusters cl R ∨ j ∈ redInClusters cl R) →
      ∃ W : Finset V, W ⊆ cl j ∧ (W.card : ℝ) ≤ (m : ℝ) / 2 ∧
        (∀ a ∈ R, a.1 ∈ cl j → a.1 ∈ W) ∧
        (∀ a ∈ R, a.2 ∈ cl j → a.2 ∈ W)
  hRed0 : ∃ (ℓ : ℕ) (hℓ : 0 < ℓ) (c : Fin ℓ → Fin k) (x : Fin ℓ → V),
    Function.Injective x ∧ (∀ j, x j ∈ exc) ∧
    (∀ i : Fin k, ∃ j : Fin ℓ, i ∈ permOrbit σ (c j)) ∧
    (∀ j : Fin ℓ,
      outTo R (x j) ((permOrbit σ (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion cl) = kap ∧
      inFrom R (x j) ((permOrbit σ (c j)).biUnion cl) = kap)
  hBal : ∀ j : Fin k,
    (R.filter (fun a => a.1 ∈ cl j)).card = (R.filter (fun a => a.2 ∈ cl (σ j))).card
  hSup : ∀ j : Fin k,
    IsSuperregular P.epsBal P.β₁ (pairPart (G \ R) (cl j) (cl (σ j))) (cl j) (cl (σ j))

/-- Quantitative certificate at the end of Section 5.8. -/
structure BalCert (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (r : ℕ) (η : ℝ) (P : S5Params) (m_min : ℕ) where
  rp : ℕ
  hrp : 0 < rp
  kap : ℕ
  hkap : 0 < kap
  m : ℕ
  hm0 : 3 ≤ m
  hm_min : m_min ≤ m
  hcount : (1 - η) * (r : ℝ) ≤ ((rp * kap : ℕ) : ℝ)
  hcountle : rp * kap ≤ r
  hkap_approx : |(kap : ℝ) - (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) * (m : ℝ)| ≤ 1
  slices : Fin rp → BalSlice V D kap m P
  hdisjSlices : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).G (slices j).G

end Bal

def FullPrepStageStatement : Prop :=
  RegularityKit → FlowKit → MergeKit →
  Lemma34Statement → (Lemma311Statement ∧ Lemma312Statement) →
  Lemma44Statement → ProbToolsStatement →
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ τ' : ℝ, 0 < τ' → τ' ≤ τ →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ' →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∃ P : S5Params, ValidS5Params α τ' ν η P ∧
  ∀ L_min m_min : ℕ,
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D → IsRobustOutExpander ν τ' D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
  Nonempty (FullPrepCert V D r η P L_min m_min)

def RedBalStageStatement : Prop :=
  RegularityKit → FlowKit → MergeKit →
  ProbToolsStatement →
  ∀ (α τ' ν η : ℝ) (P : S5Params),
    0 < α → α < 1 → 0 < τ' → τ' < 1 → 0 < ν → ν ≤ τ' → 0 < η → η < 1 →
    ValidS5Params α τ' ν η P →
  ∃ L0 m0 : ℕ,
  ∀ (L_min m_min : ℕ), L0 ≤ L_min → m0 ≤ m_min →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
    IsLooplessDigraph D →
    FullPrepCert V D r η P L_min m_min →
    Nonempty (BalCert V D r η P m_min)

def SliceReadyStageStatement : Prop :=
  RegularityKit → FlowKit →
  ∀ (α τ' ν η : ℝ) (P : S5Params),
    0 < α → α < 1 → 0 < τ' → τ' < 1 → 0 < ν → ν ≤ τ' → 0 < η → η < 1 →
    ValidS5Params α τ' ν η P →
  ∃ m0 : ℕ,
  ∀ (m_min : ℕ), m0 ≤ m_min →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
    IsLooplessDigraph D →
    BalCert V D r η P m_min →
    Nonempty (ReadyCert D r η)

end ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
