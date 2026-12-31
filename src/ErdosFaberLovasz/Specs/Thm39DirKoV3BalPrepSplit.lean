import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoV3Bal
import ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedShiftSplit

/-!
# Trimmed shifted flat 2-way split contract for `V3_BAL_PREP` (`PrepV3Statement`)

Splits `PrepV3Statement` (Osthus--Staden Sections 5.1--5.5 under `GoodS5ParamsV3Bal`)
into two independent flat `PROOF` children, while Sections 5.4--5.5 (`RegPrepShiftCertV2 → PrepCertV2`)
are proved directly in the parent reduction reusing mainline `Asm.RStar`:

1. `V3_BAL_PREP_PART` (`RegPartTrimV3Statement`): Sections 5.1--5.2 regularity partition,
   per-slice Lemma 3.8 trimmed clusters `(cl, exc, W)` inside `base (sliceBasePerm pPerm ·)`,
   arbitrary 1-factors `σ0` in `R0` (dropping the unprovable single-orbit requirement),
   per-slice bridge witnesses `(ℓ, c, x, Hbridge)`, and disjoint remaining red pools
   `D_rem_out` and `D_rem_in` with equitable `(color, half)` bucket counts and Chernoff slack.
2. `V3_BAL_PREP_POOL` (`RegPoolTrimV3Statement`): Section 5.3 probabilistic partition of
   `D_rem_out` and `D_rem_in` by `(color, half)` buckets via Chernoff bounds, merged with
   `Hbridge` to yield `RegPrepShiftCertV2` with `dMinOut = dMinIn = kap` and
   `dMaxOut = dMaxIn = D_cap`.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepSplit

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
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedShiftSplit
open ErdosFaberLovasz.Specs.Thm39DirKoV3Bal

/-- Per-slice trimmed regularity, superregularity, and bridge data produced by
`V3_BAL_PREP_PART` at the end of Osthus--Staden Section 5.2. -/
structure RegPartTrimSliceV3 (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (L : ℕ) (P : S5Params)
    (base : Fin (L * P.p) → Finset V) (baseW : Fin 2 → Fin (L * P.p) → Finset V)
    (R0 : Finset (Fin L × Fin L)) (kap m D_cap : ℕ) where
  pPerm : Equiv.Perm (Fin P.p)
  rShift : Fin P.p
  wHalf : Fin 2
  cl : Fin (L * P.p) → Finset V
  hcl_base : ∀ j : Fin (L * P.p), cl j ⊆ base (sliceBasePerm pPerm j)
  hcard : ∀ j : Fin (L * P.p), (cl j).card = m
  exc : Finset V
  hcover : ∀ v : V, v ∈ exc ↔ ∀ j : Fin (L * P.p), v ∉ cl j
  hexc_small : (exc.card : ℝ) ≤ (Fintype.card V : ℝ) / 2
  σ0 : Equiv.Perm (Fin L)
  hσ0 : ∀ c : Fin L, (c, σ0 c) ∈ R0
  G0 : Finset (V × V)
  hG0sub : G0 ⊆ D
  hG0Nonred : ∀ a ∈ G0, ∃ j : Fin (L * P.p), a.1 ∈ cl j ∧ a.2 ∈ cl (liftPerm σ0 j)
  hG0Sup : ∀ j : Fin (L * P.p),
    IsSuperregular P.epsBal P.β₁ (pairPart G0 (cl j) (cl (liftPerm σ0 j)))
      (cl j) (cl (liftPerm σ0 j))
  W : Fin (L * P.p) → Finset V
  hWsub : ∀ j : Fin (L * P.p), W j ⊆ cl j
  hWbaseW : ∀ j : Fin (L * P.p), W j ⊆ baseW wHalf (sliceBasePerm pPerm j)
  hWcard : ∀ j : Fin (L * P.p), (W j).card = m / 2
  ℓ : ℕ
  hℓ : 0 < ℓ
  hℓ_cap : 4 * ℓ ≤ D_cap
  c : Fin ℓ → Fin (L * P.p)
  x : Fin ℓ → V
  hx_inj : Function.Injective x
  hx_exc : ∀ j : Fin ℓ, x j ∈ exc
  hcov_orb : ∀ i : Fin (L * P.p), ∃ j : Fin ℓ, i ∈ permOrbit (liftPerm σ0) (c j)
  Hbridge : Finset (V × V)
  hHbridge_sub : Hbridge ⊆ D
  hHbridge_degOut : ∀ j : Fin ℓ,
    kap ≤ (Hbridge.filter (fun a => a.1 = x j ∧
      a.2 ∈ (sliceTin L P.p rShift ∩
        permOrbit (liftPerm σ0) (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion W)).card
  hHbridge_degIn : ∀ j : Fin ℓ,
    kap ≤ (Hbridge.filter (fun a => a.2 = x j ∧
      a.1 ∈ (sliceTout L P.p rShift ∩
        permOrbit (liftPerm σ0) (c j)).biUnion W)).card
  hHbridge_maxOut : ∀ y : V, y ∉ exc →
    (Hbridge.filter (fun a => a.1 ∈ exc ∧ a.2 = y)).card ≤ ℓ
  hHbridge_maxIn : ∀ y : V, y ∉ exc →
    (Hbridge.filter (fun a => a.2 ∈ exc ∧ a.1 = y)).card ≤ ℓ

/-- Global intermediate certificate at the end of Osthus--Staden Section 5.2 under
`GoodS5ParamsV3Bal`, feeding `V3_BAL_PREP_POOL`. -/
structure RegPartTrimCertV3 (V : Type) [Fintype V] [DecidableEq V]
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
  baseW : Fin 2 → Fin (L * P.p) → Finset V
  hbaseW_sub : ∀ b : Fin 2, ∀ j : Fin (L * P.p), baseW b j ⊆ base j
  hbaseW_disj : ∀ j : Fin (L * P.p), Disjoint (baseW 0 j) (baseW 1 j)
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
  dMinRem : ℕ
  D_cap : ℕ
  hD_cap_pos : 8 ≤ D_cap
  hD_cap_le : (D_cap : ℝ) ≤
    min ((P.α'_42 / 2) * (P.β₂ - eps12 P.epsBal) * (m : ℝ))
      (2 * balDeltaRed α τ ν η P * (m : ℝ))
  slices : Fin rp → RegPartTrimSliceV3 V D L P base baseW R0 kap m D_cap
  hdisjG0 : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).G0 (slices j).G0
  hdisjG0H2 : ∀ i : Fin rp, Disjoint (slices i).G0 H2
  hdisjHbridge : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).Hbridge (slices j).Hbridge
  hdisjHbridgeG0 : ∀ i j : Fin rp, Disjoint (slices i).G0 (slices j).Hbridge
  hdisjHbridgeH2 : ∀ i : Fin rp, Disjoint (slices i).Hbridge H2
  D_rem_out : Finset (V × V)
  D_rem_in : Finset (V × V)
  hD_rem_out_sub : D_rem_out ⊆ D
  hD_rem_in_sub : D_rem_in ⊆ D
  hD_rem_disj : Disjoint D_rem_out D_rem_in
  hD_rem_out_disjG0 : ∀ i : Fin rp, Disjoint (slices i).G0 D_rem_out
  hD_rem_in_disjG0 : ∀ i : Fin rp, Disjoint (slices i).G0 D_rem_in
  hD_rem_out_disjH2 : Disjoint D_rem_out H2
  hD_rem_in_disjH2 : Disjoint D_rem_in H2
  hD_rem_out_disjHbridge : ∀ i : Fin rp, Disjoint (slices i).Hbridge D_rem_out
  hD_rem_in_disjHbridge : ∀ i : Fin rp, Disjoint (slices i).Hbridge D_rem_in
  hcnt_out_le : ∀ (a : Fin P.p) (b : Fin 2),
    (((Finset.univ.filter (fun i : Fin rp =>
      (slices i).pPerm (finRotate P.p (slices i).rShift) = a ∧
      (slices i).wHalf = b)).card * kap : ℕ) : ℝ) ≤
      (1 - η / 8) * (dMinRem : ℝ)
  hcnt_in_le : ∀ (a : Fin P.p) (b : Fin 2),
    (((Finset.univ.filter (fun i : Fin rp =>
      (slices i).pPerm (slices i).rShift = a ∧
      (slices i).wHalf = b)).card * kap : ℕ) : ℝ) ≤
      (1 - η / 8) * (dMinRem : ℝ)
  hexc_cap_out : ∀ i : Fin rp,
    8 * (slices i).exc.card ≤
      (Finset.univ.filter (fun j : Fin rp =>
        (slices j).pPerm (finRotate P.p (slices j).rShift) =
          (slices i).pPerm (finRotate P.p (slices i).rShift) ∧
        (slices j).wHalf = (slices i).wHalf)).card * D_cap
  hexc_cap_in : ∀ i : Fin rp,
    8 * (slices i).exc.card ≤
      (Finset.univ.filter (fun j : Fin rp =>
        (slices j).pPerm (slices j).rShift = (slices i).pPerm (slices i).rShift ∧
        (slices j).wHalf = (slices i).wHalf)).card * D_cap
  hD_rem_out_slice : ∀ i : Fin rp, ∀ v ∈ (slices i).exc,
    (∀ j : Fin (slices i).ℓ, v ≠ (slices i).x j) →
    dMinRem ≤ (D_rem_out.filter (fun e => e.1 = v ∧
      e.2 ∈ (sliceTin L P.p (slices i).rShift).biUnion (slices i).W)).card
  hD_rem_in_slice : ∀ i : Fin rp, ∀ v ∈ (slices i).exc,
    (∀ j : Fin (slices i).ℓ, v ≠ (slices i).x j) →
    dMinRem ≤ (D_rem_in.filter (fun e => e.2 = v ∧
      e.1 ∈ (sliceTout L P.p (slices i).rShift).biUnion (slices i).W)).card
  hchernoff_kap : ((8 * rp * Fintype.card V : ℕ) : ℝ) <
    Real.exp ((η / 16) ^ 2 * (kap : ℝ) / 2)
  hchernoff_cap : ((8 * rp * Fintype.card V : ℕ) : ℝ) <
    Real.exp ((D_cap : ℝ) / 64)

/-- **Child 1 (`V3_BAL_PREP_PART`)**: Osthus--Staden Sections 5.1--5.2 trimmed shifted
partition and bridge reserve under `GoodS5ParamsV3Bal`. -/
def RegPartTrimV3Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV3Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ D : Finset (V × V), IsLooplessDigraph D →
      IsRobustOutExpander ν τ D →
    ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
      IsDigraphRegular D r →
      Nonempty (RegPartTrimCertV3 V D α τ ν η r P m_min)

/-- **Child 2 (`V3_BAL_PREP_POOL`)**: Osthus--Staden Section 5.3 probabilistic partition
of `D_rem_out` and `D_rem_in` across `(color, half)` buckets into `RegPrepShiftCertV2`. -/
def RegPoolTrimV3Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV3Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
      IsLooplessDigraph D →
      RegPartTrimCertV3 V D α τ ν η r P m_min →
      Nonempty (RegPrepShiftCertV2 V D α τ ν η r P m_min)

end ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepSplit
