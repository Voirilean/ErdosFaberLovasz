import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39DirKoV2
import ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
import ErdosFaberLovasz.Specs.Thm39DirKoV2BalBuild

/-!
# Split interface for `RedCertV2Statement` (Sections 5.1--5.5 vs. 5.6--5.7)

Separates:
1. `PrepV2RedStatement` (Sections 5.1--5.5): regularity partition, superregular
   slices `G0`, balancing reservoir `H2` on `R_star`, bridge witnesses `(ℓ, c, x)`,
   and pairwise disjoint candidate red-edge pools `(PoolOut, PoolIn)` with
   bipartite degree capacity bounds `kap * dMax ≤ dMin * D_bound`.
2. `AttachRedV2Statement` (Sections 5.6--5.7): bipartite `(kap, D_bound)`-factor
   extraction turning any `PrepCertV2` into `RedCertV2`.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedSplit

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoV2
open ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalBuild

/-- Per-slice pre-red data together with bridge witnesses and candidate
red-edge pools `(PoolOut, PoolIn)` satisfying bipartite capacity bounds. -/
structure PrepSliceV2 (V : Type) [Fintype V] [DecidableEq V]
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
  ℓ : ℕ
  hℓ : 0 < ℓ
  c : Fin ℓ → Fin k
  x : Fin ℓ → V
  hx_inj : Function.Injective x
  hx_exc : ∀ j : Fin ℓ, x j ∈ exc
  hcov_orb : ∀ i : Fin k, ∃ j : Fin ℓ, i ∈ permOrbit σ (c j)
  PoolOut : Finset (V × V)
  PoolIn : Finset (V × V)
  hPoolOut_sub : PoolOut ⊆ D
  hPoolIn_sub : PoolIn ⊆ D
  hPoolOut_shape : ∀ a ∈ PoolOut, a.1 ∈ exc ∧ ∃ j ∈ Tin, a.2 ∈ W j
  hPoolIn_shape : ∀ a ∈ PoolIn, a.2 ∈ exc ∧ ∃ j ∈ Tout, a.1 ∈ W j
  hPoolOut_bridge : ∀ j : Fin ℓ, ∀ a ∈ PoolOut, a.1 = x j →
    a.2 ∈ (permOrbit σ (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion cl
  hPoolIn_bridge : ∀ j : Fin ℓ, ∀ a ∈ PoolIn, a.2 = x j →
    a.1 ∈ (permOrbit σ (c j)).biUnion cl
  dMinOut : ℕ
  dMaxOut : ℕ
  dMinIn : ℕ
  dMaxIn : ℕ
  hdMinOut : kap ≤ dMinOut
  hdMinIn : kap ≤ dMinIn
  hPoolOut_degOut : ∀ v ∈ exc, dMinOut ≤ (PoolOut.filter (fun a => a.1 = v)).card
  hPoolOut_degIn : ∀ y : V, y ∉ exc → (PoolOut.filter (fun a => a.2 = y)).card ≤ dMaxOut
  hPoolIn_degIn : ∀ v ∈ exc, dMinIn ≤ (PoolIn.filter (fun a => a.2 = v)).card
  hPoolIn_degOut : ∀ y : V, y ∉ exc → (PoolIn.filter (fun a => a.1 = y)).card ≤ dMaxIn
  hCapOut : ∃ D_out : ℕ,
    (D_out : ℝ) ≤ min ((P.α'_42 / 2) * (P.β₂ - eps12 P.epsBal) * (m : ℝ))
      (2 * balDeltaRed α τ ν η P * (m : ℝ)) ∧
    kap * dMaxOut ≤ dMinOut * D_out
  hCapIn : ∃ D_in : ℕ,
    (D_in : ℝ) ≤ min ((P.α'_42 / 2) * (P.β₂ - eps12 P.epsBal) * (m : ℝ))
      (2 * balDeltaRed α τ ν η P * (m : ℝ)) ∧
    kap * dMaxIn ≤ dMinIn * D_in

/-- Global pre-red certificate at the end of Section 5.5. -/
structure PrepCertV2 (V : Type) [Fintype V] [DecidableEq V]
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
  slices : Fin rp → PrepSliceV2 V D H2 K_base base α τ ν η kap m P
  hdisjG0 : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).G0 (slices j).G0
  hdisjG0H2 : ∀ i : Fin rp, Disjoint (slices i).G0 H2
  hdisjPoolG0 : ∀ i j : Fin rp,
    Disjoint (slices i).G0 ((slices j).PoolOut ∪ (slices j).PoolIn)
  hdisjPoolH2 : ∀ i : Fin rp,
    Disjoint ((slices i).PoolOut ∪ (slices i).PoolIn) H2
  hdisjPool : ∀ i j : Fin rp, i ≠ j →
    Disjoint ((slices i).PoolOut ∪ (slices i).PoolIn)
      ((slices j).PoolOut ∪ (slices j).PoolIn)

/-- **Child 1 (Sections 5.1--5.5)**: construct `PrepCertV2` for fixed `GoodS5ParamsV2Bal`. -/
def PrepV2RedStatement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV2Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ D : Finset (V × V), IsLooplessDigraph D →
      IsRobustOutExpander ν τ D →
    ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
      IsDigraphRegular D r →
      Nonempty (PrepCertV2 V D α τ ν η r P m_min)

/-- **Child 2 (Sections 5.6--5.7)**: extract bounded-degree, bounded-imbalance
red arc sets from any `PrepCertV2`, yielding `RedCertV2`. -/
def AttachRedV2Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV2Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
      IsLooplessDigraph D →
      PrepCertV2 V D α τ ν η r P m_min →
      Nonempty (RedCertV2 V D α τ ν η r P m_min)

end ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedSplit
