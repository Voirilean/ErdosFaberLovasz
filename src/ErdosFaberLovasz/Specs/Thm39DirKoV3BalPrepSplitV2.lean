import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoV3Bal
import ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedShiftSplit

/-!
# Split-exc0 / Hlocal flat 2-way split contract for `V3_BAL_PREP` (`PrepV3Statement`)
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepSplitV2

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

structure RegPartTrimSliceV3V2 (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (L : ℕ) (P : S5Params)
    (base : Fin (L * P.p) → Finset V) (baseW : Fin 2 → Fin (L * P.p) → Finset V)
    (exc0 : Finset V) (R0 : Finset (Fin L × Fin L)) (kap m D_cap : ℕ) where
  pPerm : Equiv.Perm (Fin P.p)
  rShift : Fin P.p
  wHalf : Fin 2
  cl : Fin (L * P.p) → Finset V
  hcl_base : ∀ j : Fin (L * P.p), cl j ⊆ base (sliceBasePerm pPerm j)
  hcard : ∀ j : Fin (L * P.p), (cl j).card = m
  exc : Finset V
  hcover : ∀ v : V, v ∈ exc ↔ ∀ j : Fin (L * P.p), v ∉ cl j
  hexc0_sub : exc0 ⊆ exc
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
  c : Fin ℓ → Fin (L * P.p)
  x : Fin ℓ → V
  hx_inj : Function.Injective x
  hx_exc : ∀ j : Fin ℓ, x j ∈ exc
  hcov_orb : ∀ i : Fin (L * P.p), ∃ j : Fin ℓ, i ∈ permOrbit (liftPerm σ0) (c j)
  Hlocal : Finset (V × V)
  hHlocal_sub : Hlocal ⊆ D
  hHlocal_degOut_bridge : ∀ j : Fin ℓ,
    kap ≤ (Hlocal.filter (fun a => a.1 = x j ∧
      a.2 ∈ (sliceTin L P.p rShift ∩
        permOrbit (liftPerm σ0) (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion W)).card
  hHlocal_degIn_bridge : ∀ j : Fin ℓ,
    kap ≤ (Hlocal.filter (fun a => a.2 = x j ∧
      a.1 ∈ (sliceTout L P.p rShift ∩
        permOrbit (liftPerm σ0) (c j)).biUnion W)).card
  hHlocal_degOut_trim : ∀ v ∈ exc, v ∉ exc0 → (∀ j : Fin ℓ, v ≠ x j) →
    kap ≤ (Hlocal.filter (fun a => a.1 = v ∧
      a.2 ∈ (sliceTin L P.p rShift).biUnion W)).card
  hHlocal_degIn_trim : ∀ v ∈ exc, v ∉ exc0 → (∀ j : Fin ℓ, v ≠ x j) →
    kap ≤ (Hlocal.filter (fun a => a.2 = v ∧
      a.1 ∈ (sliceTout L P.p rShift).biUnion W)).card
  hHlocal_maxOut : ∀ y : V, y ∉ exc →
    (Hlocal.filter (fun a => a.1 ∈ exc ∧ a.2 = y)).card ≤ D_cap / 2
  hHlocal_maxIn : ∀ y : V, y ∉ exc →
    (Hlocal.filter (fun a => a.2 ∈ exc ∧ a.1 = y)).card ≤ D_cap / 2

structure RegPartTrimCertV3V2 (V : Type) [Fintype V] [DecidableEq V]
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
  exc0 : Finset V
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
  slices : Fin rp → RegPartTrimSliceV3V2 V D L P base baseW exc0 R0 kap m D_cap
  hdisjG0 : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).G0 (slices j).G0
  hdisjG0H2 : ∀ i : Fin rp, Disjoint (slices i).G0 H2
  hdisjHlocal : ∀ i j : Fin rp, i ≠ j → Disjoint (slices i).Hlocal (slices j).Hlocal
  hdisjHlocalG0 : ∀ i j : Fin rp, Disjoint (slices i).G0 (slices j).Hlocal
  hdisjHlocalH2 : ∀ i : Fin rp, Disjoint (slices i).Hlocal H2
  D_rem_out : Finset (V × V)
  D_rem_in : Finset (V × V)
  hD_rem_out_sub : D_rem_out ⊆ D
  hD_rem_in_sub : D_rem_in ⊆ D
  hD_rem_disj : Disjoint D_rem_out D_rem_in
  hD_rem_out_disjG0 : ∀ i : Fin rp, Disjoint (slices i).G0 D_rem_out
  hD_rem_in_disjG0 : ∀ i : Fin rp, Disjoint (slices i).G0 D_rem_in
  hD_rem_out_disjH2 : Disjoint D_rem_out H2
  hD_rem_in_disjH2 : Disjoint D_rem_in H2
  hD_rem_out_disjHlocal : ∀ i : Fin rp, Disjoint (slices i).Hlocal D_rem_out
  hD_rem_in_disjHlocal : ∀ i : Fin rp, Disjoint (slices i).Hlocal D_rem_in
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
  hexc0_cap_out : ∀ i : Fin rp,
    8 * exc0.card ≤
      (Finset.univ.filter (fun j : Fin rp =>
        (slices j).pPerm (finRotate P.p (slices j).rShift) =
          (slices i).pPerm (finRotate P.p (slices i).rShift) ∧
        (slices j).wHalf = (slices i).wHalf)).card * D_cap
  hexc0_cap_in : ∀ i : Fin rp,
    8 * exc0.card ≤
      (Finset.univ.filter (fun j : Fin rp =>
        (slices j).pPerm (slices j).rShift = (slices i).pPerm (slices i).rShift ∧
        (slices j).wHalf = (slices i).wHalf)).card * D_cap
  hD_rem_out_slice : ∀ i : Fin rp, ∀ v ∈ exc0,
    (∀ j : Fin (slices i).ℓ, v ≠ (slices i).x j) →
    dMinRem ≤ (D_rem_out.filter (fun e => e.1 = v ∧
      e.2 ∈ (sliceTin L P.p (slices i).rShift).biUnion (slices i).W)).card
  hD_rem_in_slice : ∀ i : Fin rp, ∀ v ∈ exc0,
    (∀ j : Fin (slices i).ℓ, v ≠ (slices i).x j) →
    dMinRem ≤ (D_rem_in.filter (fun e => e.2 = v ∧
      e.1 ∈ (sliceTout L P.p (slices i).rShift).biUnion (slices i).W)).card
  hchernoff_kap : ((8 * rp * Fintype.card V : ℕ) : ℝ) <
    Real.exp ((η / 16) ^ 2 * (kap : ℝ) / 2)
  hchernoff_cap : ((8 * rp * Fintype.card V : ℕ) : ℝ) <
    Real.exp ((D_cap : ℝ) / 64)

def RegPartTrimV3V2Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV3Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ D : Finset (V × V), IsLooplessDigraph D →
      IsRobustOutExpander ν τ D →
    ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
      IsDigraphRegular D r →
      Nonempty (RegPartTrimCertV3V2 V D α τ ν η r P m_min)

def RegPoolTrimV3V2Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV3Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
      IsLooplessDigraph D →
      RegPartTrimCertV3V2 V D α τ ν η r P m_min →
      Nonempty (RegPrepShiftCertV2 V D α τ ν η r P m_min)

end ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepSplitV2
