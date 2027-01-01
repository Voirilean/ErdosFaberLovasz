import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.SliceTrimBuild

/-!
# Pass 1: Markov `exc0`, `U`, and First-Half Equitable Clusters `W` (`V3_BAL_PREP_PART_V2_TRIM`)

Constructs `P_fix`, `U`, `exc0`, `PadW`, and `W i j ⊆ U (wHalf i) k` with all exact
cardinality, disjointness, and Markov/padding frequency bounds.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.TrimExcBuild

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
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.SliceTrimBuild

structure Pass1Data {V : Type} [Fintype V] [DecidableEq V]
    {D : Finset (V × V)} {α τ ν η : ℝ} {r : ℕ} {P : S5Params} {m_min : ℕ}
    (cert : RegBaseCertV3V2 V D α τ ν η r P m_min) where
  T : ℕ
  hT_def : T = Nat.floor (cert.δ_markov * (cert.rp : ℝ))
  B_max : ℕ
  hB_max_le : B_max ≤ cert.s_half
  hB_max_def : B_max = if T ≤ 1 then cert.L * cert.L
    else Nat.floor (4 * cert.ε_slice * (cert.M_base : ℝ)) + cert.L * cert.L
  P_fix : Fin 2 → Fin (cert.L * P.p) → Finset V
  hPfix_sub : ∀ b k, P_fix b k ⊆ cert.baseW b k
  hPfix_card : ∀ b k, (P_fix b k).card = cert.s_half - B_max
  U : Fin 2 → Fin (cert.L * P.p) → Finset V
  hU_def : ∀ b k, U b k = cert.baseW b k \ P_fix b k
  hU_card : ∀ b k, (U b k).card = (cert.M_base - 2 * cert.s_half) / 2 + B_max
  hU_bad_le : ∀ b k i, (U b k ∩ badAtBase cert i k).card ≤
    if T ≤ 1 then 0 else Nat.floor (4 * cert.ε_slice * (cert.M_base : ℝ))
  hU_bad_freq : ∀ b k, ∀ v ∈ U b k,
    (Finset.univ.filter (fun i : Fin cert.rp => v ∈ badAtBase cert i k)).card ≤
      if T ≤ 1 then 0 else Nat.floor ((cert.δ_markov / 2) * (cert.rp : ℝ))
  exc0 : Finset V
  hexc0_def : exc0 = Finset.univ.filter (fun v : V => ∀ j : Fin (cert.L * P.p), v ∉ cert.base j) ∪
    Finset.univ.biUnion (fun k : Fin (cert.L * P.p) => P_fix 0 k ∪ P_fix 1 k)
  hexc0_disj_U : ∀ b k, Disjoint exc0 (U b k)
  hexc0_card : exc0.card ≤
    (Finset.univ.filter (fun v : V => ∀ j : Fin (cert.L * P.p), v ∉ cert.base j)).card +
      cert.L * P.p * (2 * cert.s_half)
  PadW : Fin 2 → Fin (cert.L * P.p) → Fin cert.rp → Finset V
  hPadW_inact : ∀ b k i, cert.wHalf i ≠ b → PadW b k i = ∅
  hPadW_sub : ∀ b k i, PadW b k i ⊆ U b k \ badAtBase cert i k
  hPadW_card : ∀ b k i, cert.wHalf i = b →
    (U b k ∩ badAtBase cert i k).card + (PadW b k i).card = B_max
  hPadW_load : ∀ b k, ∀ v ∈ U b k,
    (Finset.univ.filter (fun i : Fin cert.rp => v ∈ PadW b k i)).card ≤
      (cert.rp * B_max) / ((cert.M_base - 2 * cert.s_half) / 2) + 1
  W : Fin cert.rp → Fin (cert.L * P.p) → Finset V
  hW_def : ∀ i j, W i j = U (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j) \
    (badAtBase cert i (sliceBasePerm (cert.pPerm i) j) ∪
      PadW (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j) i)
  hW_sub_U : ∀ i j, W i j ⊆ U (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j)
  hW_card : ∀ i j, (W i j).card = (cert.M_base - 2 * cert.s_half) / 2

lemma build_pass1 {V : Type} [Fintype V] [DecidableEq V]
    {D : Finset (V × V)} {α τ ν η : ℝ} {r : ℕ} {P : S5Params} {m_min : ℕ}
    (_hP : GoodS5ParamsV3Bal α τ ν η P)
    (cert : RegBaseCertV3V2 V D α τ ν η r P m_min) :
    Nonempty (Pass1Data cert) := by
  classical
  let T : ℕ := Nat.floor (cert.δ_markov * (cert.rp : ℝ))
  let B_max : ℕ := if T ≤ 1 then cert.L * cert.L
    else Nat.floor (4 * cert.ε_slice * (cert.M_base : ℝ)) + cert.L * cert.L
  have hB_max_le : B_max ≤ cert.s_half := by
    have hlb := cert.hs_half_lb
    have hε := cert.hε_slice_pos
    have hδ := cert.hδ_markov_pos
    have hM : (0 : ℝ) ≤ (cert.M_base : ℝ) := Nat.cast_nonneg _
    have hL2 : ((cert.L * cert.L : ℕ) : ℝ) ≤ ((cert.rp * (cert.L * cert.L) : ℕ) : ℝ) := by
      have : cert.L * cert.L ≤ cert.rp * (cert.L * cert.L) :=
        Nat.le_mul_of_pos_left _ cert.hrp
      exact_mod_cast this
    by_cases hT : T ≤ 1
    · simp only [B_max, hT, ↓reduceIte]
      have : ((cert.L * cert.L : ℕ) : ℝ) ≤ (cert.s_half : ℝ) := by
        have h1 : 0 ≤ (8 * cert.ε_slice / cert.δ_markov + 6 * cert.ε_slice) * (cert.M_base : ℝ) := by
          positivity
        linarith
      exact_mod_cast this
    · simp only [B_max, hT, ↓reduceIte]
      have hfl : (Nat.floor (4 * cert.ε_slice * (cert.M_base : ℝ)) : ℝ) ≤
          4 * cert.ε_slice * (cert.M_base : ℝ) := Nat.floor_le (by positivity)
      have h1 : 0 ≤ (8 * cert.ε_slice / cert.δ_markov) * (cert.M_base : ℝ) := by positivity
      have hR : ((Nat.floor (4 * cert.ε_slice * (cert.M_base : ℝ)) + cert.L * cert.L : ℕ) : ℝ) ≤
          (cert.s_half : ℝ) := by
        rw [Nat.cast_add]; linarith
      exact_mod_cast hR
  let s_fix : ℕ := cert.s_half - B_max
  let exc_markov : Fin 2 → Fin (cert.L * P.p) → Finset V := fun b k =>
    if T ≤ 1 then
      (cert.baseW b k).filter (fun v => ∃ i : Fin cert.rp, v ∈ badAtBase cert i k)
    else
      (cert.baseW b k).filter (fun v =>
        Nat.floor ((cert.δ_markov / 2) * (cert.rp : ℝ)) <
          (Finset.univ.filter (fun i : Fin cert.rp => v ∈ badAtBase cert i k)).card)
  have hexc_markov_le : ∀ b k, (exc_markov b k).card ≤ s_fix := by
    intro b k
    have hε := cert.hε_slice_pos
    have hδ := cert.hδ_markov_pos
    have hM : (0 : ℝ) ≤ (cert.M_base : ℝ) := Nat.cast_nonneg _
    have hlb := cert.hs_half_lb
    have hL2 : (cert.L : ℝ) * (cert.L : ℝ) ≤ ((cert.rp * (cert.L * cert.L) : ℕ) : ℝ) := by
      have h : ((cert.L * cert.L : ℕ) : ℝ) ≤ ((cert.rp * (cert.L * cert.L) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left (cert.L * cert.L) cert.hrp
      simpa [Nat.cast_mul] using h
    by_cases hT : T ≤ 1
    · simp only [exc_markov, hT, ↓reduceIte]
      have hsub : (cert.baseW b k).filter (fun v => ∃ i : Fin cert.rp, v ∈ badAtBase cert i k) ⊆
          Finset.univ.biUnion (fun i : Fin cert.rp => badAtBase cert i k) := by
        intro v hv
        rcases (Finset.mem_filter.mp hv).2 with ⟨i, hi⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
      have hcard_le : ((cert.baseW b k).filter
          (fun v => ∃ i : Fin cert.rp, v ∈ badAtBase cert i k)).card ≤
          ∑ i : Fin cert.rp, (badAtBase cert i k).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hcardR : (((cert.baseW b k).filter
          (fun v => ∃ i : Fin cert.rp, v ∈ badAtBase cert i k)).card : ℝ) ≤
          (cert.rp : ℝ) * (4 * cert.ε_slice * (cert.M_base : ℝ)) := by
        calc _ ≤ (∑ i : Fin cert.rp, (badAtBase cert i k).card : ℝ) := by exact_mod_cast hcard_le
          _ = ∑ i : Fin cert.rp, ((badAtBase cert i k).card : ℝ) := by push_cast; rfl
          _ ≤ ∑ _i : Fin cert.rp, (4 * cert.ε_slice * (cert.M_base : ℝ)) :=
              Finset.sum_le_sum (fun i _ => (badAtBase_card_lt cert i k).le)
          _ = (cert.rp : ℝ) * (4 * cert.ε_slice * (cert.M_base : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hrp_le : (cert.rp : ℝ) ≤ 2 / cert.δ_markov := by
        have hfl : cert.δ_markov * (cert.rp : ℝ) < (T : ℝ) + 1 := Nat.lt_floor_add_one _
        have hT1 : (T : ℝ) ≤ 1 := by exact_mod_cast hT
        rw [le_div_iff₀ hδ]; linarith
      have hbound : (cert.rp : ℝ) * (4 * cert.ε_slice * (cert.M_base : ℝ)) ≤
          (8 * cert.ε_slice / cert.δ_markov) * (cert.M_base : ℝ) := by
        have hnn : 0 ≤ 4 * cert.ε_slice * (cert.M_base : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hrp_le hnn
        have heq : 2 / cert.δ_markov * (4 * cert.ε_slice * (cert.M_base : ℝ)) =
            (8 * cert.ε_slice / cert.δ_markov) * (cert.M_base : ℝ) := by ring
        linarith
      have hB_eq : B_max = cert.L * cert.L := by simp [B_max, hT]
      have hR : (((cert.baseW b k).filter
          (fun v => ∃ i : Fin cert.rp, v ∈ badAtBase cert i k)).card + B_max : ℝ) ≤
          (cert.s_half : ℝ) := by
        rw [hB_eq]; push_cast
        have : 0 ≤ 6 * cert.ε_slice * (cert.M_base : ℝ) := by positivity
        linarith
      have hN : ((cert.baseW b k).filter
          (fun v => ∃ i : Fin cert.rp, v ∈ badAtBase cert i k)).card + B_max ≤ cert.s_half := by
        exact_mod_cast hR
      omega
    · simp only [exc_markov, hT, ↓reduceIte]
      have hmkv := markov_bad_card_le (by linarith : 0 < cert.δ_markov / 2)
        (by positivity : 0 ≤ 4 * cert.ε_slice * (cert.M_base : ℝ))
        (cert.baseW b k) (fun i => badAtBase cert i k)
        (fun i => by
          have h1 : (cert.baseW b k ∩ badAtBase cert i k).card ≤ (badAtBase cert i k).card :=
            Finset.card_le_card Finset.inter_subset_right
          have h1R : ((cert.baseW b k ∩ badAtBase cert i k).card : ℝ) ≤
              ((badAtBase cert i k).card : ℝ) := by exact_mod_cast h1
          exact h1R.trans (badAtBase_card_lt cert i k).le)
      have hdiv_eq : 4 * cert.ε_slice * (cert.M_base : ℝ) / (cert.δ_markov / 2) =
          (8 * cert.ε_slice / cert.δ_markov) * (cert.M_base : ℝ) := by field_simp; ring
      rw [hdiv_eq] at hmkv
      have hB_eq : B_max = Nat.floor (4 * cert.ε_slice * (cert.M_base : ℝ)) + cert.L * cert.L := by
        simp [B_max, hT]
      have hfl : (Nat.floor (4 * cert.ε_slice * (cert.M_base : ℝ)) : ℝ) ≤
          4 * cert.ε_slice * (cert.M_base : ℝ) := Nat.floor_le (by positivity)
      have hR : (((cert.baseW b k).filter (fun v =>
          Nat.floor ((cert.δ_markov / 2) * (cert.rp : ℝ)) <
            (Finset.univ.filter (fun i : Fin cert.rp => v ∈ badAtBase cert i k)).card)).card +
          B_max : ℝ) ≤ (cert.s_half : ℝ) := by
        rw [hB_eq]; push_cast; linarith
      have hN : ((cert.baseW b k).filter (fun v =>
          Nat.floor ((cert.δ_markov / 2) * (cert.rp : ℝ)) <
            (Finset.univ.filter (fun i : Fin cert.rp => v ∈ badAtBase cert i k)).card)).card +
          B_max ≤ cert.s_half := by exact_mod_cast hR
      omega
  have hPfix_ex : ∀ b k, ∃ R : Finset V,
      exc_markov b k ⊆ R ∧ R ⊆ cert.baseW b k ∧ R.card = s_fix := by
    intro b k
    have hsub : exc_markov b k ⊆ cert.baseW b k := by
      dsimp only [exc_markov]; split_ifs <;> exact Finset.filter_subset _ _
    have hs_le : s_fix ≤ (cert.baseW b k).card := by
      rw [cert.hbaseW_card]
      have := cert.hm_pos
      omega
    exact exists_subset_of_card_le hsub (hexc_markov_le b k) hs_le
  choose P_fix hPfix_sup hPfix_sub hPfix_card using hPfix_ex
  let U : Fin 2 → Fin (cert.L * P.p) → Finset V := fun b k => cert.baseW b k \ P_fix b k
  have hU_card : ∀ b k, (U b k).card = (cert.M_base - 2 * cert.s_half) / 2 + B_max := by
    intro b k
    rw [Finset.card_sdiff (hPfix_sub b k), cert.hbaseW_card, hPfix_card]
    have h2 := cert.hM_even
    have := cert.hm_pos
    omega
  have hU_bad_le : ∀ b k i, (U b k ∩ badAtBase cert i k).card ≤
      if T ≤ 1 then 0 else Nat.floor (4 * cert.ε_slice * (cert.M_base : ℝ)) := by
    intro b k i
    by_cases hT : T ≤ 1
    · simp only [hT, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero]
      rw [Finset.eq_empty_iff_forall_not_mem]
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvU, hvBad⟩
      rcases Finset.mem_sdiff.mp hvU with ⟨hvW, hvNotP⟩
      have hvM : v ∈ exc_markov b k := by
        simp only [exc_markov, hT, ↓reduceIte, Finset.mem_filter]
        exact ⟨hvW, i, hvBad⟩
      exact hvNotP (hPfix_sup b k hvM)
    · simp only [hT, ↓reduceIte]
      have h1 : (U b k ∩ badAtBase cert i k).card ≤ (badAtBase cert i k).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hlt := badAtBase_card_lt cert i k
      exact Nat.le_floor (by
        have : ((U b k ∩ badAtBase cert i k).card : ℝ) ≤ ((badAtBase cert i k).card : ℝ) := by
          exact_mod_cast h1
        linarith)
  have hU_bad_freq : ∀ b k, ∀ v ∈ U b k,
      (Finset.univ.filter (fun i : Fin cert.rp => v ∈ badAtBase cert i k)).card ≤
        if T ≤ 1 then 0 else Nat.floor ((cert.δ_markov / 2) * (cert.rp : ℝ)) := by
    intro b k v hvU
    rcases Finset.mem_sdiff.mp hvU with ⟨hvW, hvNotP⟩
    by_cases hT : T ≤ 1
    · simp only [hT, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero]
      rw [Finset.eq_empty_iff_forall_not_mem]
      intro i hi
      have hvBad : v ∈ badAtBase cert i k := (Finset.mem_filter.mp hi).2
      exact hvNotP (hPfix_sup b k (by
        simp only [exc_markov, hT, ↓reduceIte, Finset.mem_filter]; exact ⟨hvW, i, hvBad⟩))
    · simp only [hT, ↓reduceIte]
      by_contra hgt; push_neg at hgt
      exact hvNotP (hPfix_sup b k (by
        simp only [exc_markov, hT, ↓reduceIte, Finset.mem_filter]; exact ⟨hvW, hgt⟩))
  let exc_init : Finset V :=
    Finset.univ.filter (fun v : V => ∀ j : Fin (cert.L * P.p), v ∉ cert.base j)
  let exc0 : Finset V :=
    exc_init ∪ Finset.univ.biUnion (fun k : Fin (cert.L * P.p) => P_fix 0 k ∪ P_fix 1 k)
  have hexc0_disj_U : ∀ b k, Disjoint exc0 (U b k) := by
    intro b k
    rw [Finset.disjoint_left]
    intro v hvE hvU
    rcases Finset.mem_sdiff.mp hvU with ⟨hvW, hvNotP⟩
    have hvBase : v ∈ cert.base k := cert.hbaseW_sub b k hvW
    rcases Finset.mem_union.mp hvE with hvInit | hvBiU
    · exact (Finset.mem_filter.mp hvInit).2 k hvBase
    · rcases Finset.mem_biUnion.mp hvBiU with ⟨k', _, hvP'⟩
      have hk_eq : k' = k := by
        by_contra hne
        have hvBase' : v ∈ cert.base k' := by
          rcases Finset.mem_union.mp hvP' with h0 | h1
          · exact cert.hbaseW_sub 0 k' (hPfix_sub 0 k' h0)
          · exact cert.hbaseW_sub 1 k' (hPfix_sub 1 k' h1)
        exact Finset.disjoint_left.mp (cert.hbase_disj k' k hne) hvBase' hvBase
      subst hk_eq
      rcases Finset.mem_union.mp hvP' with h0 | h1
      · fin_cases b
        · exact hvNotP h0
        · exact Finset.disjoint_left.mp (cert.hbaseW_disj k') (hPfix_sub 0 k' h0) hvW
      · fin_cases b
        · exact Finset.disjoint_left.mp (cert.hbaseW_disj k') hvW (hPfix_sub 1 k' h1)
        · exact hvNotP h1
  have hexc0_card : exc0.card ≤ exc_init.card + cert.L * P.p * (2 * cert.s_half) := by
    calc exc0.card
        ≤ exc_init.card +
            (Finset.univ.biUnion (fun k : Fin (cert.L * P.p) => P_fix 0 k ∪ P_fix 1 k)).card :=
          Finset.card_union_le _ _
      _ ≤ exc_init.card + ∑ k : Fin (cert.L * P.p), (P_fix 0 k ∪ P_fix 1 k).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ exc_init.card + ∑ _k : Fin (cert.L * P.p), (2 * cert.s_half) := by
          refine Nat.add_le_add_left (Finset.sum_le_sum (fun k _ => ?_)) _
          calc (P_fix 0 k ∪ P_fix 1 k).card
              ≤ (P_fix 0 k).card + (P_fix 1 k).card := Finset.card_union_le _ _
            _ = s_fix + s_fix := by rw [hPfix_card 0 k, hPfix_card 1 k]
            _ ≤ 2 * cert.s_half := by omega
      _ = exc_init.card + cert.L * P.p * (2 * cert.s_half) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Pass 1 of `equitable_padding_fin` for each `(b, k)`
  have hPadW_ex : ∀ b k, ∃ Q : Fin cert.rp → Finset V,
      (∀ i, cert.wHalf i ≠ b → Q i = ∅) ∧
      (∀ i, Q i ⊆ U b k \ badAtBase cert i k) ∧
      (∀ i, cert.wHalf i = b → (U b k ∩ badAtBase cert i k).card + (Q i).card = B_max) ∧
      (∀ v ∈ U b k, (Finset.univ.filter (fun i : Fin cert.rp => v ∈ Q i)).card ≤
        (cert.rp * B_max) / ((cert.M_base - 2 * cert.s_half) / 2) + 1) := by
    intro b k
    have hm_pos : 0 < (cert.M_base - 2 * cert.s_half) / 2 := by have := cert.hm_pos; omega
    obtain ⟨Q, h1, h2, h3, h4⟩ := equitable_padding_fin (rp := cert.rp) (B_max := B_max)
      hm_pos (U b k) (fun i => badAtBase cert i k) (fun i => cert.wHalf i = b) (fun _ => 0)
      (fun _ _ => Nat.zero_le _)
      (by
        simp only [Finset.sum_const_zero, zero_add]
        have hle : (Finset.univ.filter (fun i : Fin cert.rp => cert.wHalf i = b)).card ≤ cert.rp := by
          calc _ ≤ (Finset.univ : Finset (Fin cert.rp)).card := Finset.card_le_univ _
            _ = cert.rp := by simp
        exact Nat.mul_le_mul_right B_max hle)
      (fun i _ => by
        have hle := hU_bad_le b k i
        dsimp only [B_max]
        split_ifs at hle ⊢ <;> omega)
      (by rw [hU_card b k]; omega)
    refine ⟨Q, h1, h2, h3, fun v hv => by simpa using h4 v hv⟩
  choose PadW hPadW_inact hPadW_sub hPadW_card hPadW_load using hPadW_ex
  let W : Fin cert.rp → Fin (cert.L * P.p) → Finset V := fun i j =>
    U (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j) \
      (badAtBase cert i (sliceBasePerm (cert.pPerm i) j) ∪
        PadW (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j) i)
  have hW_card : ∀ i j, (W i j).card = (cert.M_base - 2 * cert.s_half) / 2 := by
    intro i j
    set b := cert.wHalf i
    set k := sliceBasePerm (cert.pPerm i) j
    have hdisj : Disjoint (U b k ∩ badAtBase cert i k) (PadW b k i) := by
      rw [Finset.disjoint_right]
      intro v hvP hvIB
      exact (Finset.mem_sdiff.mp (hPadW_sub b k i hvP)).2 (Finset.mem_inter.mp hvIB).2
    have hsub_u : (U b k ∩ badAtBase cert i k) ∪ PadW b k i ⊆ U b k :=
      Finset.union_subset Finset.inter_subset_left
        ((hPadW_sub b k i).trans Finset.sdiff_subset)
    have hW_eq : W i j = U b k \ ((U b k ∩ badAtBase cert i k) ∪ PadW b k i) := by
      ext v; simp only [W, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
    rw [hW_eq, Finset.card_sdiff hsub_u, Finset.card_union_of_disjoint hdisj,
      hPadW_card b k i rfl, hU_card b k]
    omega
  exact ⟨{
    T := T
    hT_def := rfl
    B_max := B_max
    hB_max_le := hB_max_le
    hB_max_def := rfl
    P_fix := P_fix
    hPfix_sub := hPfix_sub
    hPfix_card := hPfix_card
    U := U
    hU_def := fun _ _ => rfl
    hU_card := hU_card
    hU_bad_le := hU_bad_le
    hU_bad_freq := hU_bad_freq
    exc0 := exc0
    hexc0_def := rfl
    hexc0_disj_U := hexc0_disj_U
    hexc0_card := hexc0_card
    PadW := PadW
    hPadW_inact := hPadW_inact
    hPadW_sub := hPadW_sub
    hPadW_card := hPadW_card
    hPadW_load := hPadW_load
    W := W
    hW_def := fun _ _ => rfl
    hW_sub_U := fun _ _ => Finset.sdiff_subset
    hW_card := hW_card
  }⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.TrimExcBuild
