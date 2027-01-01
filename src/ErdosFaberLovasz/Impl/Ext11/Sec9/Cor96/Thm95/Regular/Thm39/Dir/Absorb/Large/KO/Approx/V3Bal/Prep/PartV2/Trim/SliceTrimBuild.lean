import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepPartV2Split
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.ParamBounds
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.TrimSuperreg
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.GreedyLocal
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.WalkBridge

/-!
# Slice Trimming, Markov `exc0`, Spanning Bridges, and `G0` (`V3_BAL_PREP_PART_V2_TRIM`)

Given `cert : RegBaseCertV3V2 V D α τ ν η r P m_min`, builds:
- `T`, `B_max`, `s_fix`, `P_fix`, `U`, `exc0`
- First-pass equitable half-clusters `W i j ⊆ U (wHalf i) k`
- Spanning closed walk `w : Fin ℓ → Fin L` and globally distinct bridges `x : Fin rp → Fin ℓ → V`
- Second-pass equitable opposite half-clusters `W_opp i j`, full clusters `cl i j`, `exc i`,
  superregular `G0 i`, and pairwise-disjoint `Hbridge_slice i`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.SliceTrimBuild

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoV2
open ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedPrepSplit
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedShiftSplit
open ErdosFaberLovasz.Specs.Thm39DirKoV3Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepSplitV2
open ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepPartV2Split
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.ParamBounds
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.TrimSuperreg
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.GreedyLocal
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.WalkBridge

/-- Opposite half index in `Fin 2`. -/
def oppHalf (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

lemma oppHalf_ne (b : Fin 2) : oppHalf b ≠ b := by
  fin_cases b <;> decide

lemma oppHalf_invol (b : Fin 2) : oppHalf (oppHalf b) = b := by
  fin_cases b <;> decide

lemma fin2_eq_or_opp (b b' : Fin 2) : b' = b ∨ b' = oppHalf b := by
  fin_cases b <;> fin_cases b' <;> decide

/-- Bad vertices in `cert.base k` for slice `i` (union of all 4 degree-deviation bad sets
against forward and backward `G_fac i` neighbors). -/
noncomputable def badAtBase {V : Type} [Fintype V] [DecidableEq V]
    {D : Finset (V × V)} {α τ ν η : ℝ} {r : ℕ} {P : S5Params} {m_min : ℕ}
    (cert : RegBaseCertV3V2 V D α τ ν η r P m_min)
    (i : Fin cert.rp) (k : Fin (cert.L * P.p)) : Finset V := by
  classical
  let j := (sliceBasePerm (cert.pPerm i)).symm k
  let kFwd := sliceBasePerm (cert.pPerm i) (liftPerm (cert.σ0 i) j)
  let kBwd := sliceBasePerm (cert.pPerm i) ((liftPerm (cert.σ0 i)).symm j)
  let A := cert.base k
  let BFwd := cert.base kFwd
  let BBwd := cert.base kBwd
  exact
    A.filter (fun a => (pairArcCard (cert.G_fac i) {a} BFwd : ℝ) <
      (P.β₁ - 2 * cert.ε_slice) * (BFwd.card : ℝ)) ∪
    A.filter (fun a => (P.β₁ + 2 * cert.ε_slice) * (BFwd.card : ℝ) <
      (pairArcCard (cert.G_fac i) {a} BFwd : ℝ)) ∪
    A.filter (fun b => (pairArcCard (cert.G_fac i) BBwd {b} : ℝ) <
      (P.β₁ - 2 * cert.ε_slice) * (BBwd.card : ℝ)) ∪
    A.filter (fun b => (P.β₁ + 2 * cert.ε_slice) * (BBwd.card : ℝ) <
      (pairArcCard (cert.G_fac i) BBwd {b} : ℝ))

lemma badAtBase_sub {V : Type} [Fintype V] [DecidableEq V]
    {D : Finset (V × V)} {α τ ν η : ℝ} {r : ℕ} {P : S5Params} {m_min : ℕ}
    (cert : RegBaseCertV3V2 V D α τ ν η r P m_min)
    (i : Fin cert.rp) (k : Fin (cert.L * P.p)) :
    badAtBase cert i k ⊆ cert.base k := by
  classical
  unfold badAtBase
  intro v hv
  simp only [Finset.mem_union, Finset.mem_filter] at hv
  rcases hv with (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h

lemma badAtBase_card_lt {V : Type} [Fintype V] [DecidableEq V]
    {D : Finset (V × V)} {α τ ν η : ℝ} {r : ℕ} {P : S5Params} {m_min : ℕ}
    (cert : RegBaseCertV3V2 V D α τ ν η r P m_min)
    (i : Fin cert.rp) (k : Fin (cert.L * P.p)) :
    ((badAtBase cert i k).card : ℝ) < 4 * cert.ε_slice * (cert.M_base : ℝ) := by
  classical
  let j := (sliceBasePerm (cert.pPerm i)).symm k
  have hkj : sliceBasePerm (cert.pPerm i) j = k := Equiv.apply_symm_apply _ _
  have hMpos : 0 < cert.M_base := by have := cert.hm_pos; omega
  have hregFwd : IsEpsDRegular cert.ε_slice P.β₁ (cert.G_fac i)
      (cert.base k) (cert.base (sliceBasePerm (cert.pPerm i) (liftPerm (cert.σ0 i) j))) := by
    simpa [hkj] using cert.hGfac_reg i j
  have hregBwd : IsEpsDRegular cert.ε_slice P.β₁ (cert.G_fac i)
      (cert.base (sliceBasePerm (cert.pPerm i) ((liftPerm (cert.σ0 i)).symm j)))
      (cert.base k) := by
    have h := cert.hGfac_reg i ((liftPerm (cert.σ0 i)).symm j)
    simpa [Equiv.apply_symm_apply, hkj] using h
  have hAcard : (cert.base k).card = cert.M_base := cert.hbase_card k
  have hFcard : (cert.base (sliceBasePerm (cert.pPerm i) (liftPerm (cert.σ0 i) j))).card =
      cert.M_base := cert.hbase_card _
  have hBcard : (cert.base (sliceBasePerm (cert.pPerm i) ((liftPerm (cert.σ0 i)).symm j))).card =
      cert.M_base := cert.hbase_card _
  have h1 := badOutLow_card_lt cert.hε_slice_pos cert.hε_slice_le1
    (by omega : 0 < (cert.base k).card)
    (by omega : 0 < (cert.base (sliceBasePerm (cert.pPerm i) (liftPerm (cert.σ0 i) j))).card)
    (Finset.Subset.refl _) (by nlinarith [cert.hε_slice_le1]) hregFwd
  have h2 := badOutHigh_card_lt cert.hε_slice_pos cert.hε_slice_le1
    (by omega : 0 < (cert.base k).card)
    (by omega : 0 < (cert.base (sliceBasePerm (cert.pPerm i) (liftPerm (cert.σ0 i) j))).card)
    hregFwd
  have h3 := badInLow_card_lt cert.hε_slice_pos cert.hε_slice_le1
    (by omega : 0 < (cert.base (sliceBasePerm (cert.pPerm i) ((liftPerm (cert.σ0 i)).symm j))).card)
    (by omega : 0 < (cert.base k).card)
    (Finset.Subset.refl _) (by nlinarith [cert.hε_slice_le1]) hregBwd
  have h4 := badInHigh_card_lt cert.hε_slice_pos cert.hε_slice_le1
    (by omega : 0 < (cert.base (sliceBasePerm (cert.pPerm i) ((liftPerm (cert.σ0 i)).symm j))).card)
    (by omega : 0 < (cert.base k).card)
    hregBwd
  rw [hAcard] at h1 h2 h3 h4
  have hu : (badAtBase cert i k).card ≤
      ((cert.base k).filter (fun a => (pairArcCard (cert.G_fac i) {a}
        (cert.base (sliceBasePerm (cert.pPerm i) (liftPerm (cert.σ0 i) j))) : ℝ) <
        (P.β₁ - 2 * cert.ε_slice) * ((cert.base (sliceBasePerm (cert.pPerm i)
          (liftPerm (cert.σ0 i) j))).card : ℝ))).card +
      ((cert.base k).filter (fun a => (P.β₁ + 2 * cert.ε_slice) *
        ((cert.base (sliceBasePerm (cert.pPerm i) (liftPerm (cert.σ0 i) j))).card : ℝ) <
        (pairArcCard (cert.G_fac i) {a}
          (cert.base (sliceBasePerm (cert.pPerm i) (liftPerm (cert.σ0 i) j))) : ℝ))).card +
      ((cert.base k).filter (fun b => (pairArcCard (cert.G_fac i)
        (cert.base (sliceBasePerm (cert.pPerm i) ((liftPerm (cert.σ0 i)).symm j))) {b} : ℝ) <
        (P.β₁ - 2 * cert.ε_slice) * ((cert.base (sliceBasePerm (cert.pPerm i)
          ((liftPerm (cert.σ0 i)).symm j))).card : ℝ))).card +
      ((cert.base k).filter (fun b => (P.β₁ + 2 * cert.ε_slice) *
        ((cert.base (sliceBasePerm (cert.pPerm i) ((liftPerm (cert.σ0 i)).symm j))).card : ℝ) <
        (pairArcCard (cert.G_fac i)
          (cert.base (sliceBasePerm (cert.pPerm i) ((liftPerm (cert.σ0 i)).symm j))) {b} : ℝ))).card := by
    unfold badAtBase
    calc _ ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ (_ + _) + _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ ((_ + _) + _) + _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have huR := (Nat.cast_le (α := ℝ)).mpr hu
  push_cast at huR
  linarith

/-- Package of trimmed clusters, `exc0`, spanning bridges, `G0`, and `Hbridge_slice`. -/
structure TrimData {V : Type} [Fintype V] [DecidableEq V]
    {D : Finset (V × V)} {α τ ν η : ℝ} {r : ℕ} {P : S5Params} {m_min : ℕ}
    (cert : RegBaseCertV3V2 V D α τ ν η r P m_min) where
  T : ℕ
  hT_def : T = Nat.floor (cert.δ_markov * (cert.rp : ℝ))
  B_max : ℕ
  hB_max_le : B_max ≤ cert.s_half
  hB_max_def : B_max = if T ≤ 1 then cert.L * cert.L
    else Nat.floor (4 * cert.ε_slice * (cert.M_base : ℝ)) + cert.L * cert.L
  U : Fin 2 → Fin (cert.L * P.p) → Finset V
  hU_sub : ∀ b k, U b k ⊆ cert.baseW b k
  hU_card : ∀ b k, (U b k).card = (cert.M_base - 2 * cert.s_half) / 2 + B_max
  exc0 : Finset V
  hexc0_disj_U : ∀ b k, Disjoint exc0 (U b k)
  hexc0_card : exc0.card ≤
    (Finset.univ.filter (fun v : V => ∀ j : Fin (cert.L * P.p), v ∉ cert.base j)).card +
      cert.L * P.p * (2 * cert.s_half)
  W : Fin cert.rp → Fin (cert.L * P.p) → Finset V
  hW_sub_U : ∀ i j, W i j ⊆ U (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j)
  hW_card : ∀ i j, (W i j).card = (cert.M_base - 2 * cert.s_half) / 2
  W_opp : Fin cert.rp → Fin (cert.L * P.p) → Finset V
  hWopp_sub_U : ∀ i j, W_opp i j ⊆ U (oppHalf (cert.wHalf i)) (sliceBasePerm (cert.pPerm i) j)
  hWopp_card : ∀ i j, (W_opp i j).card = (cert.M_base - 2 * cert.s_half) / 2
  cl : Fin cert.rp → Fin (cert.L * P.p) → Finset V
  hcl_def : ∀ i j, cl i j = W i j ∪ W_opp i j
  hcl_card : ∀ i j, (cl i j).card = cert.M_base - 2 * cert.s_half
  exc : Fin cert.rp → Finset V
  hexc_def : ∀ i v, v ∈ exc i ↔ ∀ j, v ∉ cl i j
  hexc0_sub : ∀ i, exc0 ⊆ exc i
  hexc_small : ∀ i, ((exc i).card : ℝ) ≤ (Fintype.card V : ℝ) / 2
  G0 : Fin cert.rp → Finset (V × V)
  hG0_sub_Gfac : ∀ i, G0 i ⊆ cert.G_fac i
  hG0_nonred : ∀ i, ∀ a ∈ G0 i, ∃ j, a.1 ∈ cl i j ∧ a.2 ∈ cl i (liftPerm (cert.σ0 i) j)
  hG0_sup : ∀ i j, IsSuperregular P.epsBal P.β₁
    (pairPart (G0 i) (cl i j) (cl i (liftPerm (cert.σ0 i) j)))
    (cl i j) (cl i (liftPerm (cert.σ0 i) j))
  hG0_disj_exc0 : ∀ i, ∀ a ∈ G0 i, a.1 ∉ exc0 ∧ a.2 ∉ exc0
  ℓ : ℕ
  hℓ : 0 < ℓ
  hℓ_le : ℓ ≤ cert.L * cert.L
  c : Fin cert.rp → Fin ℓ → Fin (cert.L * P.p)
  x : Fin cert.rp → Fin ℓ → V
  hx_inj_glob : ∀ i₁ i₂ t₁ t₂, x i₁ t₁ = x i₂ t₂ → i₁ = i₂ ∧ t₁ = t₂
  hx_exc : ∀ i t, x i t ∈ exc i
  hx_not_exc0 : ∀ i t, x i t ∉ exc0
  hcov_orb : ∀ i idx, ∃ t : Fin ℓ, idx ∈ permOrbit (liftPerm (cert.σ0 i)) (c i t)
  Hbridge_slice : Fin cert.rp → Finset (V × V)
  hHbr_sub : ∀ i, Hbridge_slice i ⊆ cert.H_bridge
  hHbr_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (Hbridge_slice i₁) (Hbridge_slice i₂)
  hHbr_not_exc0 : ∀ i, ∀ a ∈ Hbridge_slice i, a.1 ∉ exc0 ∧ a.2 ∉ exc0
  hHbr_degOut : ∀ i t, cert.kap ≤ ((Hbridge_slice i).filter (fun a => a.1 = x i t ∧
    a.2 ∈ (sliceTin cert.L P.p (cert.rShift i) ∩
      permOrbit (liftPerm (cert.σ0 i)) (c i ⟨(t.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion (W i))).card
  hHbr_degIn : ∀ i t, cert.kap ≤ ((Hbridge_slice i).filter (fun a => a.2 = x i t ∧
    a.1 ∈ (sliceTout cert.L P.p (cert.rShift i) ∩
      permOrbit (liftPerm (cert.σ0 i)) (c i t)).biUnion (W i))).card
  hHbr_maxOut : ∀ i y, y ∉ exc i →
    ((Hbridge_slice i).filter (fun a => a.1 ∈ exc i ∧ a.2 = y)).card ≤ cert.D_cap / 4
  hHbr_maxIn : ∀ i y, y ∉ exc i →
    ((Hbridge_slice i).filter (fun a => a.2 ∈ exc i ∧ a.1 = y)).card ≤ cert.D_cap / 4
  trim_nb : Fin cert.rp → Finset V
  htrim_nb_def : ∀ i, trim_nb i = (exc i \ exc0).filter (fun v => ∀ t : Fin ℓ, v ≠ x i t)
  htrim_nb_card : ∀ i, (trim_nb i).card ≤ cert.L * P.p * (2 * B_max)
  T_self : ℕ
  hT_self_le : T_self ≤ (if T ≤ 1 then 1 else
    Nat.floor ((cert.δ_markov / 2) * (cert.rp : ℝ)) +
      ((cert.rp * B_max) / ((cert.M_base - 2 * cert.s_half) / 2) + 1))
  htrim_nb_freq : ∀ v : V, (Finset.univ.filter (fun i : Fin cert.rp => v ∈ trim_nb i)).card ≤ T_self

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.SliceTrimBuild
