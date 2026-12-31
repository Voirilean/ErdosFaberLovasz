import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39DirKoV2
import ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
import ErdosFaberLovasz.Specs.Thm39DirKoV2BalBuild
import ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedSplit

namespace ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedPrepSplit

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoV2
open ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalBuild
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedSplit

def liftPerm {L p : ℕ} (σ0 : Equiv.Perm (Fin L)) : Equiv.Perm (Fin (L * p)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr σ0 (finRotate p)).trans finProdFinEquiv)

def sliceTout (L p : ℕ) (rShift : Fin p) : Finset (Fin (L * p)) :=
  Finset.univ.image (fun c : Fin L => finProdFinEquiv (c, rShift))

def sliceTin (L p : ℕ) (rShift : Fin p) : Finset (Fin (L * p)) :=
  Finset.univ.image (fun c : Fin L => finProdFinEquiv (c, finRotate p rShift))

structure RegPrepSliceV2 (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (L : ℕ) (P : S5Params)
    (base : Fin (L * P.p) → Finset V) (R0 : Finset (Fin L × Fin L))
    (α τ ν η : ℝ) (kap m : ℕ) where
  hk_small : ((L * P.p : ℕ) : ℝ) ≤
    (P.α'_42 / 64) * (P.β₂ - eps12 P.epsBal) * balDH2 α ν η P * (m : ℝ)
  cl : Fin (L * P.p) → Finset V
  hcl_base : ∀ j : Fin (L * P.p), cl j ⊆ base j
  hcard : ∀ j : Fin (L * P.p), (cl j).card = m
  exc : Finset V
  hcover : ∀ v : V, v ∈ exc ↔ ∀ j : Fin (L * P.p), v ∉ cl j
  hexc_small : (exc.card : ℝ) ≤ (Fintype.card V : ℝ) / 2
  σ0 : Equiv.Perm (Fin L)
  hσ0 : ∀ c : Fin L, (c, σ0 c) ∈ R0
  rShift : Fin P.p
  G0 : Finset (V × V)
  hG0sub : G0 ⊆ D
  hG0Nonred : ∀ a ∈ G0, ∃ j : Fin (L * P.p), a.1 ∈ cl j ∧ a.2 ∈ cl (liftPerm σ0 j)
  hG0Sup : ∀ j : Fin (L * P.p),
    IsSuperregular P.epsBal P.β₁ (pairPart G0 (cl j) (cl (liftPerm σ0 j)))
      (cl j) (cl (liftPerm σ0 j))
  W : Fin (L * P.p) → Finset V
  hWsub : ∀ j : Fin (L * P.p), W j ⊆ cl j
  hWcard : ∀ j : Fin (L * P.p), (W j).card = m / 2
  ℓ : ℕ
  hℓ : 0 < ℓ
  c : Fin ℓ → Fin (L * P.p)
  x : Fin ℓ → V
  hx_inj : Function.Injective x
  hx_exc : ∀ j : Fin ℓ, x j ∈ exc
  hcov_orb : ∀ i : Fin (L * P.p), ∃ j : Fin ℓ, i ∈ permOrbit (liftPerm σ0) (c j)
  Hred : Finset (V × V)
  hHred_sub : Hred ⊆ D
  dMinOut : ℕ
  dMaxOut : ℕ
  dMinIn : ℕ
  dMaxIn : ℕ
  hdMinOut : kap ≤ dMinOut
  hdMinIn : kap ≤ dMinIn
  hHred_degOut : ∀ v ∈ exc, (∀ j : Fin ℓ, v ≠ x j) →
    dMinOut ≤ (Hred.filter (fun a => a.1 = v ∧ a.2 ∈ (sliceTin L P.p rShift).biUnion W)).card
  hHred_degOut_bridge : ∀ j : Fin ℓ,
    dMinOut ≤ (Hred.filter (fun a => a.1 = x j ∧
      a.2 ∈ (sliceTin L P.p rShift ∩
        permOrbit (liftPerm σ0) (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion W)).card
  hHred_degIn : ∀ v ∈ exc, (∀ j : Fin ℓ, v ≠ x j) →
    dMinIn ≤ (Hred.filter (fun a => a.2 = v ∧ a.1 ∈ (sliceTout L P.p rShift).biUnion W)).card
  hHred_degIn_bridge : ∀ j : Fin ℓ,
    dMinIn ≤ (Hred.filter (fun a => a.2 = x j ∧
      a.1 ∈ (sliceTout L P.p rShift ∩
        permOrbit (liftPerm σ0) (c j)).biUnion W)).card
  hHred_maxOut : ∀ y : V, y ∉ exc →
    (Hred.filter (fun a => a.1 ∈ exc ∧ a.2 = y)).card ≤ dMaxOut
  hHred_maxIn : ∀ y : V, y ∉ exc →
    (Hred.filter (fun a => a.2 ∈ exc ∧ a.1 = y)).card ≤ dMaxIn
  hCapOut : ∃ D_out : ℕ,
    (D_out : ℝ) ≤ min ((P.α'_42 / 2) * (P.β₂ - eps12 P.epsBal) * (m : ℝ))
      (2 * balDeltaRed α τ ν η P * (m : ℝ)) ∧
    kap * dMaxOut ≤ dMinOut * D_out
  hCapIn : ∃ D_in : ℕ,
    (D_in : ℝ) ≤ min ((P.α'_42 / 2) * (P.β₂ - eps12 P.epsBal) * (m : ℝ))
      (2 * balDeltaRed α τ ν η P * (m : ℝ)) ∧
    kap * dMaxIn ≤ dMinIn * D_in

structure RegPrepCertV2 (V : Type) [Fintype V] [DecidableEq V]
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
  L : ℕ
  hL3 : 3 ≤ L
  hL_lb : (16 : ℝ) ≤ (ν / 4) * (L : ℝ)
  base : Fin (L * P.p) → Finset V
  hbase_disj : ∀ a b : Fin (L * P.p), a ≠ b → Disjoint (base a) (base b)
  R0 : Finset (Fin L × Fin L)
  hR0_loop : IsLooplessDigraph R0
  hR0_deg : ∀ u : Fin L,
    (3 * α / 4) * (L : ℝ) ≤ (dOut R0 u : ℝ) ∧
    (3 * α / 4) * (L : ℝ) ≤ (dIn R0 u : ℝ)
  hR0_exp : IsRobustOutExpander (ν / 4) (3 * τ) R0
  H2 : Finset (V × V)
  hH2sub : H2 ⊆ D
  hH2_base : ∀ e ∈ R0, ∀ a b : Fin P.p,
    ∀ A ⊆ base (finProdFinEquiv (e.1, a)), ∀ B ⊆ base (finProdFinEquiv (e.2, b)),
    A.card = m / 2 → B.card = m / 2 →
    balDH2 α ν η P * ((m / 2 : ℕ) : ℝ) ^ 2 ≤ ((pairPart H2 A B).card : ℝ)
  slices : Fin rp → RegPrepSliceV2 V D L P base R0 α τ ν η kap m
  hdisjG0 : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).G0 (slices j).G0
  hdisjG0H2 : ∀ i : Fin rp, Disjoint (slices i).G0 H2
  hdisjHredG0 : ∀ i j : Fin rp, Disjoint (slices i).G0 (slices j).Hred
  hdisjHredH2 : ∀ i : Fin rp, Disjoint (slices i).Hred H2
  hdisjHred : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).Hred (slices j).Hred

def RegPrepV2Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV2Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ D : Finset (V × V), IsLooplessDigraph D →
      IsRobustOutExpander ν τ D →
    ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
      IsDigraphRegular D r →
      Nonempty (RegPrepCertV2 V D α τ ν η r P m_min)

def AsmPrepV2Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV2Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
      IsLooplessDigraph D →
      RegPrepCertV2 V D α τ ν η r P m_min →
      Nonempty (PrepCertV2 V D α τ ν η r P m_min)

end ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedPrepSplit
