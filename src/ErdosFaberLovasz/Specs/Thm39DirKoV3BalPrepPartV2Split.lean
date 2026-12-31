import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepSplitV2

/-!
# Flat 2-way split contract for `V3_BAL_PREP_PART_V2` (`RegPartTrimV3V2Statement`)

Separates:
1. `RegBaseV3V2Statement` (`V3_BAL_PREP_PART_V2_BASE`): pre-regularity split (`D_main`,
   `H_trim`), Lemma 3.3 + Lemma 3.5 reduced robust out-expander `R0`, Lemma 4.1 + Prop 4.3 +
   Lemma 3.7 extraction of `H2`, `H_bridge`, and `rp` edge-disjoint regular 1-factors
   `G_fac`, Lemma 3.11 uniform refinement into `base` and `baseW` halves, and equitable
   `(pPerm, rShift, wHalf)` bucket counts.
2. `RegTrimLocalV3V2Statement` (`V3_BAL_PREP_PART_V2_TRIM`): equal-half bad-vertex trimming
   (`s_half` per half-cluster), Markov `exc0` and disjoint `D_rem_out` / `D_rem_in`,
   spanning closed-walk bridges in `H_bridge`, and greedy `Hlocal` assignment from `H_trim`.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepPartV2Split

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
open ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepSplitV2

/-- Intermediate pre-trimming regularity certificate for `V3_BAL_PREP_PART_V2`. -/
structure RegBaseCertV3V2 (V : Type) [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (α τ ν η : ℝ) (r : ℕ) (P : S5Params) (m_min : ℕ) where
  rp : ℕ
  hrp : 0 < rp
  kap : ℕ
  hkap : 0 < kap
  M_base : ℕ
  hM_even : 2 ∣ M_base
  s_half : ℕ
  hs_half_pos : 1 ≤ s_half
  hm_pos : 16 ≤ M_base - 2 * s_half
  hm_min : m_min ≤ M_base - 2 * s_half
  hcount : (1 - η) * (r : ℝ) ≤ ((rp * kap : ℕ) : ℝ)
  hcountle : rp * kap ≤ r
  hkap_approx : |(kap : ℝ) - (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) * ((M_base - 2 * s_half : ℕ) : ℝ)| ≤ 1
  hkap_lb : 2 ≤ (1 - P.α_42) * (P.β₂ - eps12 P.epsBal) * ((M_base - 2 * s_half : ℕ) : ℝ)
  hrp_small : 16 * ((rp + 1 : ℕ) : ℝ) ≤ balDH2 α ν η P * (((M_base - 2 * s_half) / 2 : ℕ) : ℝ)
  L : ℕ
  hL3 : 3 ≤ L
  hL_lb : (16 : ℝ) ≤ (ν / 4) * (L : ℝ)
  hk_small : ((L * P.p : ℕ) : ℝ) ≤
    (P.α'_42 / 64) * (P.β₂ - eps12 P.epsBal) * balDH2 α ν η P * ((M_base - 2 * s_half : ℕ) : ℝ)
  ε_slice : ℝ
  hε_slice_pos : 0 < ε_slice
  hε_slice_le1 : ε_slice ≤ 1
  δ_markov : ℝ
  hδ_markov_pos : 0 < δ_markov
  hδ_markov_le1 : δ_markov ≤ 1
  hs_half_lb :
    (8 * ε_slice / δ_markov + 6 * ε_slice) * (M_base : ℝ) + ((rp * (L * L) : ℕ) : ℝ) + 4 ≤ (s_half : ℝ)
  hsuper_eps : 2 * ε_slice + 4 * (s_half : ℝ) / (M_base : ℝ) ≤ P.epsBal
  base : Fin (L * P.p) → Finset V
  hbase_disj : ∀ a b : Fin (L * P.p), a ≠ b → Disjoint (base a) (base b)
  hbase_card : ∀ j : Fin (L * P.p), (base j).card = M_base
  baseW : Fin 2 → Fin (L * P.p) → Finset V
  hbaseW_sub : ∀ b : Fin 2, ∀ j : Fin (L * P.p), baseW b j ⊆ base j
  hbaseW_disj : ∀ j : Fin (L * P.p), Disjoint (baseW 0 j) (baseW 1 j)
  hbaseW_card : ∀ b : Fin 2, ∀ j : Fin (L * P.p), (baseW b j).card = M_base / 2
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
    A.card = (M_base - 2 * s_half) / 2 → B.card = (M_base - 2 * s_half) / 2 →
    balDH2 α ν η P * (((M_base - 2 * s_half) / 2 : ℕ) : ℝ) ^ 2 ≤ ((pairPart H2 A B).card : ℝ)
  H_bridge : Finset (V × V)
  hHbridge_sub : H_bridge ⊆ D
  d_bridge : ℝ
  hd_bridge_pos : 0 < d_bridge
  hHbridge_reg : ∀ e ∈ R0, ∀ a b : Fin P.p,
    IsEpsDRegular ε_slice d_bridge H_bridge
      (base (finProdFinEquiv (e.1, a))) (base (finProdFinEquiv (e.2, b)))
  hHbridge_kap : (kap : ℝ) ≤ (d_bridge - 2 * ε_slice) * (((M_base - 2 * s_half) / 2 : ℕ) : ℝ)
  H_trim : Finset (V × V)
  hHtrim_sub : H_trim ⊆ D
  d_trim : ℕ
  hHtrim_out : ∀ v : V, ∀ (a : Fin P.p) (b : Fin 2),
    d_trim ≤ (H_trim.filter (fun e => e.1 = v ∧
      ∃ c : Fin L, e.2 ∈ baseW b (finProdFinEquiv (c, a)))).card
  hHtrim_in : ∀ v : V, ∀ (a : Fin P.p) (b : Fin 2),
    d_trim ≤ (H_trim.filter (fun e => e.2 = v ∧
      ∃ c : Fin L, e.1 ∈ baseW b (finProdFinEquiv (c, a)))).card
  d_full : ℕ
  hD_full_out : ∀ v : V, ∀ (a : Fin P.p) (b : Fin 2),
    d_full ≤ (D.filter (fun e => e.1 = v ∧
      ∃ c : Fin L, e.2 ∈ baseW b (finProdFinEquiv (c, a)))).card
  hD_full_in : ∀ v : V, ∀ (a : Fin P.p) (b : Fin 2),
    d_full ≤ (D.filter (fun e => e.2 = v ∧
      ∃ c : Fin L, e.1 ∈ baseW b (finProdFinEquiv (c, a)))).card
  dMinRem : ℕ
  hdMinRem_le : dMinRem + L * s_half ≤ d_full
  D_cap : ℕ
  hD_cap_pos : 8 ≤ D_cap
  hD_cap_le : (D_cap : ℝ) ≤
    min ((P.α'_42 / 2) * (P.β₂ - eps12 P.epsBal) * ((M_base - 2 * s_half : ℕ) : ℝ))
      (2 * balDeltaRed α τ ν η P * ((M_base - 2 * s_half : ℕ) : ℝ))
  hL_bridge_cap : 4 * (L * L) ≤ D_cap
  hHtrim_slack :
    L * s_half + Nat.floor (δ_markov * (rp : ℝ)) * kap +
      (L * P.p * (2 * s_half) * kap) / (D_cap / 4) + kap ≤ d_trim
  pPerm : Fin rp → Equiv.Perm (Fin P.p)
  rShift : Fin rp → Fin P.p
  wHalf : Fin rp → Fin 2
  σ0 : Fin rp → Equiv.Perm (Fin L)
  hσ0 : ∀ i : Fin rp, ∀ c : Fin L, (c, σ0 i c) ∈ R0
  G_fac : Fin rp → Finset (V × V)
  hGfac_sub : ∀ i : Fin rp, G_fac i ⊆ D
  hGfac_disj : ∀ i j : Fin rp, i ≠ j → Disjoint (G_fac i) (G_fac j)
  hGfac_disj_H2 : ∀ i : Fin rp, Disjoint (G_fac i) H2
  hGfac_disj_Hbridge : ∀ i : Fin rp, Disjoint (G_fac i) H_bridge
  hGfac_disj_Htrim : ∀ i : Fin rp, Disjoint (G_fac i) H_trim
  hH2_disj_Hbridge : Disjoint H2 H_bridge
  hH2_disj_Htrim : Disjoint H2 H_trim
  hHbridge_disj_Htrim : Disjoint H_bridge H_trim
  hGfac_reg : ∀ i : Fin rp, ∀ j : Fin (L * P.p),
    IsEpsDRegular ε_slice P.β₁ (G_fac i)
      (base (sliceBasePerm (pPerm i) j))
      (base (sliceBasePerm (pPerm i) (liftPerm (σ0 i) j)))
  hexc_small_base :
    (((Finset.univ.filter (fun v : V => ∀ j : Fin (L * P.p), v ∉ base j)).card +
      L * P.p * (2 * s_half) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) / 2
  hcnt_out_le : ∀ (a : Fin P.p) (b : Fin 2),
    (((Finset.univ.filter (fun i : Fin rp =>
      pPerm i (finRotate P.p (rShift i)) = a ∧ wHalf i = b)).card * kap : ℕ) : ℝ) ≤
      (1 - η / 8) * (dMinRem : ℝ)
  hcnt_in_le : ∀ (a : Fin P.p) (b : Fin 2),
    (((Finset.univ.filter (fun i : Fin rp =>
      pPerm i (rShift i) = a ∧ wHalf i = b)).card * kap : ℕ) : ℝ) ≤
      (1 - η / 8) * (dMinRem : ℝ)
  hexc0_cap_out_base : ∀ i : Fin rp,
    8 * ((Finset.univ.filter (fun v : V => ∀ j : Fin (L * P.p), v ∉ base j)).card +
      L * P.p * (2 * s_half)) ≤
      (Finset.univ.filter (fun j : Fin rp =>
        pPerm j (finRotate P.p (rShift j)) = pPerm i (finRotate P.p (rShift i)) ∧
        wHalf j = wHalf i)).card * D_cap
  hexc0_cap_in_base : ∀ i : Fin rp,
    8 * ((Finset.univ.filter (fun v : V => ∀ j : Fin (L * P.p), v ∉ base j)).card +
      L * P.p * (2 * s_half)) ≤
      (Finset.univ.filter (fun j : Fin rp =>
        pPerm j (rShift j) = pPerm i (rShift i) ∧
        wHalf j = wHalf i)).card * D_cap
  hchernoff_kap : ((8 * rp * Fintype.card V : ℕ) : ℝ) <
    Real.exp ((η / 16) ^ 2 * (kap : ℝ) / 2)
  hchernoff_cap : ((8 * rp * Fintype.card V : ℕ) : ℝ) <
    Real.exp ((D_cap : ℝ) / 64)

/-- Child 1 (`V3_BAL_PREP_PART_V2_BASE`): regularity partition, `R0`, `H2`, `H_trim`,
`H_bridge`, and `rp` edge-disjoint regular 1-factors. -/
def RegBaseV3V2Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV3Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ D : Finset (V × V), IsLooplessDigraph D →
      IsRobustOutExpander ν τ D →
    ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
      IsDigraphRegular D r →
      Nonempty (RegBaseCertV3V2 V D α τ ν η r P m_min)

/-- Child 2 (`V3_BAL_PREP_PART_V2_TRIM`): equal-half trimming, Markov `exc0`,
spanning closed-walk bridges, and greedy `Hlocal`. -/
def RegTrimLocalV3V2Statement : Prop :=
  ∀ (α τ ν η : ℝ) (P : S5Params),
    GoodS5ParamsV3Bal α τ ν η P →
    ∀ m_min : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
      IsLooplessDigraph D →
      RegBaseCertV3V2 V D α τ ν η r P m_min →
      Nonempty (RegPartTrimCertV3V2 V D α τ ν η r P m_min)

end ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepPartV2Split
