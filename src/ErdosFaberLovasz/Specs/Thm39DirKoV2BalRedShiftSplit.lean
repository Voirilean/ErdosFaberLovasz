import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedPrepSplit

/-!
# Shifted flat 2-way split contract for `V2_BBUILD_RED_S13` (`PrepV2RedStatement`)

Fixes both obstructions from the refuted `RegPrepV2Statement` / `RegPoolV2Statement` split:
1. Per-slice base-layer permutation `pPerm : Equiv.Perm (Fin P.p)` (via `sliceBasePerm`)
   so slices use all `P.p - 1` nonzero shifts modulo prime `P.p` rather than a single
   `finRotate P.p` layer pair.
2. Two disjoint half-cluster families `baseW 0, baseW 1` of size `m / 2` with per-slice
   choice `wHalf : Fin 2` so `D_rem` spreads across all `2 * P.p` `(color, half)` buckets
   with per-bucket degree lower bound `dMinRem` and capacity bound
   `4 * (exc.card * kap) ≤ dMinRem * D_cap`.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedShiftSplit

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
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedPrepSplit

/-- Relabel the `Fin P.p` coordinate of `Fin (L * P.p)` by `pPerm`. -/
def sliceBasePerm {L p : ℕ} (pPerm : Equiv.Perm (Fin p)) : Equiv.Perm (Fin (L * p)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin L)) pPerm).trans finProdFinEquiv)

lemma sliceBasePerm_apply_pair {L p : ℕ} (pPerm : Equiv.Perm (Fin p))
    (c : Fin L) (a : Fin p) :
    sliceBasePerm pPerm (finProdFinEquiv (c, a)) = finProdFinEquiv (c, pPerm a) := by
  simp [sliceBasePerm]

/-- Shifted intermediate certificate at the end of Osthus--Staden Section 5.2. -/
structure RegPartShiftCertV2 (V : Type) [Fintype V] [DecidableEq V]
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
  hk_small : ((L * P.p : ℕ) : ℝ) ≤
    (P.α'_42 / 64) * (P.β₂ - eps12 P.epsBal) * balDH2 α ν η P * (m : ℝ)
  base : Fin (L * P.p) → Finset V
  hbase_disj : ∀ a b : Fin (L * P.p), a ≠ b → Disjoint (base a) (base b)
  hbase_card : ∀ j : Fin (L * P.p), (base j).card = m
  baseW : Fin 2 → Fin (L * P.p) → Finset V
  hbaseW_sub : ∀ b : Fin 2, ∀ j : Fin (L * P.p), baseW b j ⊆ base j
  hbaseW_disj : ∀ j : Fin (L * P.p), Disjoint (baseW 0 j) (baseW 1 j)
  hbaseW_card : ∀ b : Fin 2, ∀ j : Fin (L * P.p), (baseW b j).card = m / 2
  exc : Finset V
  hcover : ∀ v : V, v ∈ exc ↔ ∀ j : Fin (L * P.p), v ∉ base j
  hexc_nonempty : exc.Nonempty
  hexc_small : (exc.card : ℝ) ≤ (Fintype.card V : ℝ) / 2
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
  σ0 : Fin rp → Equiv.Perm (Fin L)
  hσ0 : ∀ i : Fin rp, ∀ c : Fin L, (c, σ0 i c) ∈ R0
  hσ0_single : ∀ i : Fin rp, ∀ c : Fin (L * P.p), permOrbit (liftPerm (σ0 i)) c = Finset.univ
  pPerm : Fin rp → Equiv.Perm (Fin P.p)
  rShift : Fin rp → Fin P.p
  wHalf : Fin rp → Fin 2
  G0 : Fin rp → Finset (V × V)
  hG0sub : ∀ i : Fin rp, G0 i ⊆ D
  hG0Nonred : ∀ i : Fin rp, ∀ a ∈ G0 i,
    ∃ j : Fin (L * P.p),
      a.1 ∈ base (sliceBasePerm (pPerm i) j) ∧
      a.2 ∈ base (sliceBasePerm (pPerm i) (liftPerm (σ0 i) j))
  hG0Sup : ∀ i : Fin rp, ∀ j : Fin (L * P.p),
    IsSuperregular P.epsBal P.β₁
      (pairPart (G0 i) (base (sliceBasePerm (pPerm i) j))
        (base (sliceBasePerm (pPerm i) (liftPerm (σ0 i) j))))
      (base (sliceBasePerm (pPerm i) j))
      (base (sliceBasePerm (pPerm i) (liftPerm (σ0 i) j)))
  hdisjG0 : ∀ i j : Fin rp, i ≠ j → Disjoint (G0 i) (G0 j)
  hdisjG0H2 : ∀ i : Fin rp, Disjoint (G0 i) H2
  D_rem : Finset (V × V)
  hD_rem_sub : D_rem ⊆ D
  hD_rem_disjG0 : ∀ i : Fin rp, Disjoint (G0 i) D_rem
  hD_rem_disjH2 : Disjoint D_rem H2
  dMinRem : ℕ
  D_cap : ℕ
  hD_cap_pos : 1 ≤ D_cap
  hD_cap_le : (D_cap : ℝ) ≤
    min ((P.α'_42 / 2) * (P.β₂ - eps12 P.epsBal) * (m : ℝ))
      (2 * balDeltaRed α τ ν η P * (m : ℝ))
  hexc_cap : 4 * (exc.card * kap) ≤ dMinRem * D_cap
  hcnt_out_le : ∀ (a : Fin P.p) (b : Fin 2),
    (Finset.univ.filter (fun i : Fin rp =>
      pPerm i (finRotate P.p (rShift i)) = a ∧ wHalf i = b)).card * kap ≤ dMinRem
  hcnt_in_le : ∀ (a : Fin P.p) (b : Fin 2),
    (Finset.univ.filter (fun i : Fin rp =>
      pPerm i (rShift i) = a ∧ wHalf i = b)).card * kap ≤ dMinRem
  hD_rem_out_color : ∀ v ∈ exc, ∀ (a : Fin P.p) (b : Fin 2),
    dMinRem ≤ (D_rem.filter (fun e => e.1 = v ∧
      e.2 ∈ (Finset.univ.image (fun c : Fin L => finProdFinEquiv (c, a))).biUnion (baseW b))).card
  hD_rem_in_color : ∀ v ∈ exc, ∀ (a : Fin P.p) (b : Fin 2),
    dMinRem ≤ (D_rem.filter (fun e => e.2 = v ∧
      e.1 ∈ (Finset.univ.image (fun c : Fin L => finProdFinEquiv (c, a))).biUnion (baseW b))).card

/-- Shifted per-slice certificate at the end of Osthus--Staden Section 5.3. -/
structure RegPrepShiftSliceV2 (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (L : ℕ) (P : S5Params)
    (base : Fin (L * P.p) → Finset V) (R0 : Finset (Fin L × Fin L))
    (α τ ν η : ℝ) (kap m : ℕ) where
  hk_small : ((L * P.p : ℕ) : ℝ) ≤
    (P.α'_42 / 64) * (P.β₂ - eps12 P.epsBal) * balDH2 α ν η P * (m : ℝ)
  pPerm : Equiv.Perm (Fin P.p)
  cl : Fin (L * P.p) → Finset V
  hcl_base : ∀ j : Fin (L * P.p), cl j ⊆ base (sliceBasePerm pPerm j)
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

/-- Shifted global certificate at the end of Osthus--Staden Section 5.3. -/
structure RegPrepShiftCertV2 (V : Type) [Fintype V] [DecidableEq V]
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
  slices : Fin rp → RegPrepShiftSliceV2 V D L P base R0 α τ ν η kap m
  hdisjG0 : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).G0 (slices j).G0
  hdisjG0H2 : ∀ i : Fin rp, Disjoint (slices i).G0 H2
  hdisjHredG0 : ∀ i j : Fin rp, Disjoint (slices i).G0 (slices j).Hred
  hdisjHredH2 : ∀ i : Fin rp, Disjoint (slices i).Hred H2
  hdisjHred : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).Hred (slices j).Hred

/-- **Child 1 (`V2_BBUILD_RED_S13_SH_PART`)**: Sections 5.1--5.2. -/
def RegPartShiftV2Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV2Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ D : Finset (V × V), IsLooplessDigraph D →
      IsRobustOutExpander ν τ D →
    ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
      IsDigraphRegular D r →
      Nonempty (RegPartShiftCertV2 V D α τ ν η r P m_min)

/-- **Child 2 (`V2_BBUILD_RED_S13_SH_POOL`)**: Section 5.3. -/
def RegPoolShiftV2Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV2Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
      IsLooplessDigraph D →
      RegPartShiftCertV2 V D α τ ν η r P m_min →
      Nonempty (RegPrepShiftCertV2 V D α τ ν η r P m_min)

end ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedShiftSplit
