import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39DirKoV2
import ErdosFaberLovasz.Specs.Thm39DirKoV2Bal

/-!
# Split interface for `BalBuildV2Statement` (Sections 5.1--5.7 vs. 5.8--5.9)

Separates:
1. `RedCertV2Statement` (Sections 5.1--5.7): regularity partition, superregular
   slices `G0`, red edge sets `R_red` covering exceptional vertices with bounded
   cluster imbalance, and the dense balancing reservoir `H2` on the robust
   out-expander `R*` over `Tout ∪ Tin`.
2. `BalanceV2Statement` (Sections 5.8--5.9): integral balancing flow on `R*` and
   sequential K\"onig matching peeling in `H2` to turn `RedCertV2` into `BalCert`.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoV2BalBuild

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoV2
open ErdosFaberLovasz.Specs.Thm39DirKoV2Bal

/-- Expansion parameter `ν*` for the balancing reduced digraph `R*`. -/
noncomputable def balNuStar (ν : ℝ) : ℝ := (ν / 4) ^ 3

/-- Threshold parameter `τ*` for the balancing reduced digraph `R*`. -/
noncomputable def balTauStar (τ : ℝ) : ℝ := 6 * τ

/-- Minimum-degree parameter `α*` for the balancing reduced digraph `R*`. -/
noncomputable def balAlphaStar (α : ℝ) : ℝ := α / 2

/-- Density lower bound `d_{H2}` on `H2` pairs along `R*`. -/
noncomputable def balDH2 (α ν η : ℝ) (P : S5Params) : ℝ :=
  min P.dH2 (η * α ^ 2 * ν ^ 2 / 1000000)

/-- Upper bound `δ_red` on per-cluster red-edge imbalance (relative to `m^2`). -/
noncomputable def balDeltaRed (α τ ν η : ℝ) (P : S5Params) : ℝ :=
  P.α'_42 * (P.β₂ - eps12 P.epsBal) * (1 - P.α_42) *
    balDH2 α ν η P * balNuStar ν * balTauStar τ / (10000 * (P.p : ℝ))

/-- Cluster-pair map from a balancing edge `(u, v) ∈ R*` to the physical
cluster pair `(cl u', cl v')` (Osthus--Staden eq. (38)):
edges starting in `Tout` leave `cl u` (adjusting out-count of `cl u`),
edges starting in `Tin` leave `cl (σ⁻¹ u)` (adjusting out-count of `cl (σ⁻¹ u)`
which is paired with `in` of `cl u`), and symmetrically for `v`. -/
def balEdge {k : ℕ} (σ : Equiv.Perm (Fin k)) (Tin : Finset (Fin k))
    (u v : Fin k) : Fin k × Fin k :=
  (if u ∈ Tin then σ.symm u else u, if v ∈ Tin then v else σ v)

/-- Per-slice data at the end of Section 5.7, immediately before Section 5.8 balancing. -/
structure RedSliceV2 (V : Type) [Fintype V] [DecidableEq V]
    (D H2 : Finset (V × V)) (K_base : ℕ) (base : Fin K_base → Finset V)
    (α τ ν η : ℝ) (kap m : ℕ) (P : S5Params) where
  k : ℕ
  hk3 : 3 ≤ k
  hk_small : (k : ℝ) ≤ (P.α'_42 / 64) * (P.β₂ - eps12 P.epsBal) * balDH2 α ν η P * (m : ℝ)
  cl : Fin k → Finset V
  σ : Equiv.Perm (Fin k)
  hσ : ∀ j : Fin k, σ j ≠ j
  hcard : ∀ j : Fin k, (cl j).card = m
  hdisj : ∀ j j' : Fin k, j ≠ j' → Disjoint (cl j) (cl j')
  hcyc : ∀ j : Fin k, 3 ≤ (permOrbit σ j).card
  exc : Finset V
  hcover : ∀ v : V, v ∈ exc ↔ ∀ j : Fin k, v ∉ cl j
  G0 : Finset (V × V)
  hG0sub : G0 ⊆ D
  hG0Nonred : ∀ a ∈ G0, ∃ j : Fin k, a.1 ∈ cl j ∧ a.2 ∈ cl (σ j)
  hG0Sup : ∀ j : Fin k, IsSuperregular P.epsBal P.β₁ (pairPart G0 (cl j) (cl (σ j))) (cl j) (cl (σ j))
  R_red : Finset (V × V)
  hRredSub : R_red ⊆ D
  hDisjG0R : Disjoint G0 R_red
  hDisjRredH2 : Disjoint R_red H2
  hExcIndep : ∀ a ∈ R_red, a.1 ∈ exc → a.2 ∉ exc
  hExcOut : ∀ x ∈ exc, (R_red.filter (fun a => a.1 = x)).card = kap
  hExcIn : ∀ x ∈ exc, (R_red.filter (fun a => a.2 = x)).card = kap
  hRed0 : ∃ (ℓ : ℕ) (hℓ : 0 < ℓ) (c : Fin ℓ → Fin k) (x : Fin ℓ → V),
    Function.Injective x ∧ (∀ j, x j ∈ exc) ∧
    (∀ i : Fin k, ∃ j : Fin ℓ, i ∈ permOrbit σ (c j)) ∧
    (∀ j : Fin ℓ,
      outTo R_red (x j) ((permOrbit σ (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion cl) = kap ∧
      inFrom R_red (x j) ((permOrbit σ (c j)).biUnion cl) = kap)
  Tout : Finset (Fin k)
  Tin : Finset (Fin k)
  hTout_nonempty : Tout.Nonempty
  hTin_eq : Tin = Tout.image σ
  hSpacing : ∀ u ∈ Tout, ∀ t : ℕ, 1 ≤ t → t ≤ P.p - 1 → (σ ^ t) u ∉ Tout
  hTall_ratio : (Fintype.card V : ℝ) ≤ 8 * (P.p : ℝ) * ((Tout ∪ Tin).card : ℝ) * (m : ℝ)
  baseIdx : Fin k ↪ Fin K_base
  W : Fin k → Finset V
  hWsub : ∀ j : Fin k, W j ⊆ cl j
  hWbase : ∀ j : Fin k, W j ⊆ base (baseIdx j)
  hWcard : ∀ j : Fin k, (W j).card = m / 2
  hRred_out_supp : ∀ a ∈ R_red, a.1 ∉ exc → ∃ j ∈ Tout, a.1 ∈ W j
  hRred_in_supp : ∀ a ∈ R_red, a.2 ∉ exc → ∃ j ∈ Tin, a.2 ∈ W j
  hRred_degOut : ∀ y : V, y ∉ exc →
    ((R_red.filter (fun a => a.1 = y)).card : ℝ) ≤
      (P.α'_42 / 2) * (P.β₂ - eps12 P.epsBal) * (m : ℝ)
  hRred_degIn : ∀ y : V, y ∉ exc →
    ((R_red.filter (fun a => a.2 = y)).card : ℝ) ≤
      (P.α'_42 / 2) * (P.β₂ - eps12 P.epsBal) * (m : ℝ)
  hRred_imbal : ∀ j ∈ Tout,
    (|((R_red.filter (fun a => a.1 ∈ cl j)).card : ℝ) -
      ((R_red.filter (fun a => a.2 ∈ cl (σ j))).card : ℝ)|) ≤
      balDeltaRed α τ ν η P * (m : ℝ) ^ 2
  R_star : Finset (Fin k × Fin k)
  hRstar_sub : ∀ e ∈ R_star, e.1 ∈ Tout ∪ Tin ∧ e.2 ∈ Tout ∪ Tin
  hRstar_loop : IsLooplessDigraph R_star
  hRstar_deg : ∀ u ∈ Tout ∪ Tin,
    balAlphaStar α * ((Tout ∪ Tin).card : ℝ) ≤ (dOut R_star u : ℝ) ∧
    balAlphaStar α * ((Tout ∪ Tin).card : ℝ) ≤ (dIn R_star u : ℝ)
  hRstar_exp : ∀ S : Finset (Fin k), S ⊆ Tout ∪ Tin →
    balTauStar τ * ((Tout ∪ Tin).card : ℝ) ≤ (S.card : ℝ) →
    (S.card : ℝ) ≤ (1 - balTauStar τ) * ((Tout ∪ Tin).card : ℝ) →
    (S.card : ℝ) + balNuStar ν * ((Tout ∪ Tin).card : ℝ) ≤
      (((Tout ∪ Tin).filter (fun v =>
        balNuStar ν * ((Tout ∪ Tin).card : ℝ) ≤
          ((S.filter (fun u => (u, v) ∈ R_star)).card : ℝ))).card : ℝ)
  hH2_dense : ∀ e ∈ R_star,
    let p := balEdge σ Tin e.1 e.2
    balDH2 α ν η P * ((m / 2 : ℕ) : ℝ) ^ 2 ≤
      ((pairPart H2 (W p.1) (W p.2)).card : ℝ)

/-- Global pre-balancing certificate at the end of Section 5.7. -/
structure RedCertV2 (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (α τ ν η : ℝ) (r : ℕ) (P : S5Params) (m_min : ℕ) where
  rp : ℕ
  hrp : 0 < rp
  kap : ℕ
  hkap : 0 < kap
  m : ℕ
  hm0 : 16 ≤ m
  hm_min : m_min ≤ m
  hm_even : 2 ∣ m
  hcount : (1 - η) * (r : ℝ) ≤ ((rp * kap : ℕ) : ℝ)
  hcountle : rp * kap ≤ r
  hkap_approx : |(kap : ℝ) - (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) * (m : ℝ)| ≤ 1
  hkap_lb : 2 ≤ (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) * (m : ℝ)
  hrp_small : 16 * ((rp + 1 : ℕ) : ℝ) ≤ balDH2 α ν η P * ((m / 2 : ℕ) : ℝ)
  K_base : ℕ
  base : Fin K_base → Finset V
  hbase_disj : ∀ a b : Fin K_base, a ≠ b → Disjoint (base a) (base b)
  H2 : Finset (V × V)
  hH2sub : H2 ⊆ D
  slices : Fin rp → RedSliceV2 V D H2 K_base base α τ ν η kap m P
  hdisjG0 : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).G0 (slices j).G0
  hdisjG0R : ∀ i j : Fin rp, Disjoint (slices i).G0 (slices j).R_red
  hdisjR : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).R_red (slices j).R_red
  hdisjG0H2 : ∀ i : Fin rp, Disjoint (slices i).G0 H2

/-- **Child 1 (Sections 5.1--5.7)**: construct `RedCertV2` for fixed `GoodS5ParamsV2Bal`. -/
def RedCertV2Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV2Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ D : Finset (V × V), IsLooplessDigraph D →
      IsRobustOutExpander ν τ D →
    ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
      IsDigraphRegular D r →
      Nonempty (RedCertV2 V D α τ ν η r P m_min)

/-- **Child 2 (Sections 5.8--5.9)**: balance any `RedCertV2` into `BalCert`. -/
def BalanceV2Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV2Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
      IsLooplessDigraph D →
      RedCertV2 V D α τ ν η r P m_min →
      Nonempty (BalCert V D r η P m_min)

end ErdosFaberLovasz.Specs.Thm39DirKoV2BalBuild
