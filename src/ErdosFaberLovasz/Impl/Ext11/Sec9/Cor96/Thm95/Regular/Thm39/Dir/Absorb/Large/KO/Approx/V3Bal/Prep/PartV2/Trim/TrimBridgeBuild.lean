import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.TrimExcBuild

/-!
# Pass 2: Spanning Bridges, Opposite Half-Clusters, `G0`, and `Hbridge_slice`

Completes `TrimData cert` from `Pass1Data cert`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.TrimBridgeBuild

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
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.SliceTrimBuild
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.TrimExcBuild

lemma build_trim_data {V : Type} [Fintype V] [DecidableEq V]
    {D : Finset (V × V)} {α τ ν η : ℝ} {r : ℕ} {P : S5Params} {m_min : ℕ}
    (hP : GoodS5ParamsV3Bal α τ ν η P)
    (cert : RegBaseCertV3V2 V D α τ ν η r P m_min) :
    Nonempty (TrimData cert) := by
  classical
  obtain ⟨p1⟩ := build_pass1 hP cert
  obtain ⟨ℓ, hℓ, w, hℓ_le, hw_step, hw_surj⟩ :=
    exists_spanning_closed_walk cert.R0 cert.hL3 (tau_lt_deg hP) cert.hL_lb
      cert.hR0_deg cert.hR0_exp
  have hp5 : 5 ≤ P.p := p_ge_five hP
  have hM_pos : 0 < cert.M_base := by have := cert.hm_pos; omega
  have hm_half_pos : 0 < (cert.M_base - 2 * cert.s_half) / 2 := by have := cert.hm_pos; omega
  let c : Fin cert.rp → Fin ℓ → Fin (cert.L * P.p) := fun i t =>
    finProdFinEquiv ((cert.σ0 i).symm (w t), cert.rShift i)
  let k_br : Fin cert.rp → Fin ℓ → Fin (cert.L * P.p) := fun i t =>
    sliceBasePerm (cert.pPerm i) (finProdFinEquiv (w t, cert.rShift i))
  let j_out : Fin cert.rp → Fin ℓ → Fin (cert.L * P.p) := fun i t =>
    finProdFinEquiv (w ⟨(t.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩, finRotate P.p (cert.rShift i))
  let j_in : Fin cert.rp → Fin ℓ → Fin (cert.L * P.p) := c
  let brBadOut : Fin cert.rp → Fin ℓ → Finset V := fun i t =>
    (cert.base (k_br i t)).filter (fun a =>
      (pairArcCard cert.H_bridge {a} (p1.W i (j_out i t)) : ℝ) <
        (cert.d_bridge - 2 * cert.ε_slice) * ((p1.W i (j_out i t)).card : ℝ))
  let brBadIn : Fin cert.rp → Fin ℓ → Finset V := fun i t =>
    (cert.base (k_br i t)).filter (fun b =>
      (pairArcCard cert.H_bridge (p1.W i (j_in i t)) {b} : ℝ) <
        (cert.d_bridge - 2 * cert.ε_slice) * ((p1.W i (j_in i t)).card : ℝ))
  have hεM_le_W : ∀ i j, cert.ε_slice * (cert.M_base : ℝ) ≤ ((p1.W i j).card : ℝ) := by
    intro i j
    rw [p1.hW_card i j]
    have h4 := four_eps_M_le_s_half cert
    have h4000 := s_half_le_M_div_4000 hP cert
    have hdiv := m_div_2_ge_M_div_4 hP cert
    have h4000R : (4000 * cert.s_half : ℝ) ≤ (cert.M_base : ℝ) := by exact_mod_cast h4000
    have hdivR : ((cert.M_base / 4 : ℕ) : ℝ) ≤ (((cert.M_base - 2 * cert.s_half) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    have hM4 : (cert.M_base : ℝ) / 4 - 1 ≤ ((cert.M_base / 4 : ℕ) : ℝ) := by
      have : cert.M_base ≤ 4 * (cert.M_base / 4) + 3 := by omega
      have hR : (cert.M_base : ℝ) ≤ 4 * ((cert.M_base / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast this
      linarith
    have hM16 : (16 : ℝ) ≤ (cert.M_base : ℝ) := by
      have := cert.hm_pos; exact_mod_cast (show 16 ≤ cert.M_base by omega)
    nlinarith [cert.hε_slice_pos]
  have hbrBadOut_lt : ∀ i t, ((brBadOut i t).card : ℝ) < cert.ε_slice * (cert.M_base : ℝ) := by
    intro i t
    have hreg := cert.hHbridge_reg (w t, w ⟨(t.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩) (hw_step t)
      (cert.pPerm i (cert.rShift i)) (cert.pPerm i (finRotate P.p (cert.rShift i)))
    have hk1 : finProdFinEquiv (w t, cert.pPerm i (cert.rShift i)) = k_br i t := by
      simp [k_br, sliceBasePerm]
    have hk2 : finProdFinEquiv (w ⟨(t.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩,
        cert.pPerm i (finRotate P.p (cert.rShift i))) =
        sliceBasePerm (cert.pPerm i) (j_out i t) := by
      simp [j_out, sliceBasePerm]
    rw [hk1, hk2] at hreg
    have hWsub : p1.W i (j_out i t) ⊆ cert.base (sliceBasePerm (cert.pPerm i) (j_out i t)) := by
      have hUsub : p1.U (cert.wHalf i) (sliceBasePerm (cert.pPerm i) (j_out i t)) ⊆
          cert.baseW (cert.wHalf i) (sliceBasePerm (cert.pPerm i) (j_out i t)) := by
        rw [p1.hU_def]; exact Finset.sdiff_subset
      exact (p1.hW_sub_U i (j_out i t)).trans (hUsub.trans (cert.hbaseW_sub _ _))
    have hlt := badOutLow_card_lt cert.hε_slice_pos cert.hε_slice_le1
      (by rw [cert.hbase_card]; exact hM_pos)
      (by rw [p1.hW_card]; exact hm_half_pos)
      hWsub (by rw [cert.hbase_card]; exact hεM_le_W i (j_out i t)) hreg
    rwa [cert.hbase_card] at hlt
  have hbrBadIn_lt : ∀ i t, ((brBadIn i t).card : ℝ) < cert.ε_slice * (cert.M_base : ℝ) := by
    intro i t
    have hstep_in : ((cert.σ0 i).symm (w t), w t) ∈ cert.R0 := by
      simpa [Equiv.apply_symm_apply] using cert.hσ0 i ((cert.σ0 i).symm (w t))
    have hreg := cert.hHbridge_reg ((cert.σ0 i).symm (w t), w t) hstep_in
      (cert.pPerm i (cert.rShift i)) (cert.pPerm i (cert.rShift i))
    have hk1 : finProdFinEquiv ((cert.σ0 i).symm (w t), cert.pPerm i (cert.rShift i)) =
        sliceBasePerm (cert.pPerm i) (j_in i t) := by
      simp [j_in, c, sliceBasePerm]
    have hk2 : finProdFinEquiv (w t, cert.pPerm i (cert.rShift i)) = k_br i t := by
      simp [k_br, sliceBasePerm]
    rw [hk1, hk2] at hreg
    have hWsub : p1.W i (j_in i t) ⊆ cert.base (sliceBasePerm (cert.pPerm i) (j_in i t)) := by
      have hUsub : p1.U (cert.wHalf i) (sliceBasePerm (cert.pPerm i) (j_in i t)) ⊆
          cert.baseW (cert.wHalf i) (sliceBasePerm (cert.pPerm i) (j_in i t)) := by
        rw [p1.hU_def]; exact Finset.sdiff_subset
      exact (p1.hW_sub_U i (j_in i t)).trans (hUsub.trans (cert.hbaseW_sub _ _))
    have hlt := badInLow_card_lt cert.hε_slice_pos cert.hε_slice_le1
      (by rw [p1.hW_card]; exact hm_half_pos)
      (by rw [cert.hbase_card]; exact hM_pos)
      hWsub (by rw [cert.hbase_card]; exact hεM_le_W i (j_in i t)) hreg
    rwa [cert.hbase_card] at hlt
  let Cand : Fin (cert.rp * ℓ) → Finset V := fun q =>
    let p := finProdFinEquiv.symm q
    (p1.U (oppHalf (cert.wHalf p.1)) (k_br p.1 p.2) \ badAtBase cert p.1 (k_br p.1 p.2)) \
      (brBadOut p.1 p.2 ∪ brBadIn p.1 p.2)
  have hCand_ge : ∀ q : Fin (cert.rp * ℓ), cert.rp * ℓ ≤ (Cand q).card := by
    intro q
    set p := finProdFinEquiv.symm q
    set b := oppHalf (cert.wHalf p.1)
    set k := k_br p.1 p.2
    have hU_minus_bad : (cert.M_base - 2 * cert.s_half) / 2 ≤
        (p1.U b k \ badAtBase cert p.1 k).card := by
      have h1 : (p1.U b k \ badAtBase cert p.1 k).card =
          (p1.U b k).card - (p1.U b k ∩ badAtBase cert p.1 k).card := by
        have := Finset.card_sdiff_add_card_inter (p1.U b k) (badAtBase cert p.1 k)
        omega
      rw [h1, p1.hU_card b k]
      have hle := p1.hU_bad_le b k p.1
      have hB := p1.hB_max_def
      split_ifs at hle hB <;> omega
    have hbad_sum : (brBadOut p.1 p.2 ∪ brBadIn p.1 p.2).card ≤ cert.s_half := by
      have h1 : ((brBadOut p.1 p.2 ∪ brBadIn p.1 p.2).card : ℝ) ≤
          ((brBadOut p.1 p.2).card : ℝ) + ((brBadIn p.1 p.2).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      have h2 := hbrBadOut_lt p.1 p.2
      have h3 := hbrBadIn_lt p.1 p.2
      have h4 := four_eps_M_le_s_half cert
      have hR : ((brBadOut p.1 p.2 ∪ brBadIn p.1 p.2).card : ℝ) ≤ (cert.s_half : ℝ) := by
        linarith [cert.hε_slice_pos]
      exact_mod_cast hR
    have hrpℓ_le : cert.rp * ℓ ≤ cert.s_half := by
      have h1 : cert.rp * ℓ ≤ cert.rp * (cert.L * cert.L) := Nat.mul_le_mul_left _ hℓ_le
      have h2 : ((cert.rp * (cert.L * cert.L) : ℕ) : ℝ) ≤ (cert.s_half : ℝ) := by
        have hlb := cert.hs_half_lb
        have hnn : 0 ≤ (8 * cert.ε_slice / cert.δ_markov + 6 * cert.ε_slice) * (cert.M_base : ℝ) := by
          have := cert.hε_slice_pos; have := cert.hδ_markov_pos; positivity
        linarith
      have h2N : cert.rp * (cert.L * cert.L) ≤ cert.s_half := by exact_mod_cast h2
      omega
    have h4000 := s_half_le_M_div_4000 hP cert
    have hCand_lb := Finset.le_card_sdiff (brBadOut p.1 p.2 ∪ brBadIn p.1 p.2)
      (p1.U b k \ badAtBase cert p.1 k)
    change cert.rp * ℓ ≤ ((p1.U b k \ badAtBase cert p.1 k) \
      (brBadOut p.1 p.2 ∪ brBadIn p.1 p.2)).card
    omega
  obtain ⟨x_flat, hx_mem, hx_inj⟩ := exists_inj_choice_fin Cand hCand_ge
  let x : Fin cert.rp → Fin ℓ → V := fun i t => x_flat (finProdFinEquiv (i, t))
  have hx_cand : ∀ i t, x i t ∈
      (p1.U (oppHalf (cert.wHalf i)) (k_br i t) \ badAtBase cert i (k_br i t)) \
        (brBadOut i t ∪ brBadIn i t) := by
    intro i t
    have h := hx_mem (finProdFinEquiv (i, t))
    dsimp only [Cand] at h
    rw [Equiv.symm_apply_apply] at h
    exact h
  have hx_inj_glob : ∀ i₁ i₂ t₁ t₂, x i₁ t₁ = x i₂ t₂ → i₁ = i₂ ∧ t₁ = t₂ := by
    intro i₁ i₂ t₁ t₂ h
    have h1 := hx_inj h
    have h2 := finProdFinEquiv.injective h1
    exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  -- Pass 2: equitable padding on opposite half avoiding `badAtBase ∪ BrSet`
  let BrSet : Fin cert.rp → Fin 2 → Fin (cert.L * P.p) → Finset V := fun i b k =>
    (Finset.univ.filter (fun t : Fin ℓ => oppHalf (cert.wHalf i) = b ∧ k_br i t = k)).image (x i)
  have hBrSet_card : ∀ i b k, (BrSet i b k).card ≤ cert.L * cert.L := by
    intro i b k
    calc (BrSet i b k).card
        ≤ (Finset.univ.filter (fun t : Fin ℓ => oppHalf (cert.wHalf i) = b ∧ k_br i t = k)).card :=
          Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_le_univ _
      _ = ℓ := by simp
      _ ≤ cert.L * cert.L := hℓ_le
  have hPadOpp_ex : ∀ b k, ∃ Q : Fin cert.rp → Finset V,
      (∀ i, oppHalf (cert.wHalf i) ≠ b → Q i = ∅) ∧
      (∀ i, Q i ⊆ p1.U b k \ (badAtBase cert i k ∪ BrSet i b k)) ∧
      (∀ i, oppHalf (cert.wHalf i) = b →
        (p1.U b k ∩ (badAtBase cert i k ∪ BrSet i b k)).card + (Q i).card = p1.B_max) ∧
      (∀ v ∈ p1.U b k,
        (Finset.univ.filter (fun i : Fin cert.rp => v ∈ p1.PadW b k i)).card +
        (Finset.univ.filter (fun i : Fin cert.rp => v ∈ Q i)).card ≤
          (cert.rp * p1.B_max) / ((cert.M_base - 2 * cert.s_half) / 2) + 1) := by
    intro b k
    apply equitable_padding_fin hm_half_pos (p1.U b k)
      (fun i => badAtBase cert i k ∪ BrSet i b k)
      (fun i => oppHalf (cert.wHalf i) = b)
      (fun v => (Finset.univ.filter (fun i : Fin cert.rp => v ∈ p1.PadW b k i)).card)
      (p1.hPadW_load b k)
    · have hsum_pad : ∑ v ∈ p1.U b k,
          (Finset.univ.filter (fun i : Fin cert.rp => v ∈ p1.PadW b k i)).card ≤
          (Finset.univ.filter (fun i : Fin cert.rp => cert.wHalf i = b)).card * p1.B_max := by
        have hswap : ∑ v ∈ p1.U b k,
            (Finset.univ.filter (fun i : Fin cert.rp => v ∈ p1.PadW b k i)).card =
            ∑ i : Fin cert.rp, (p1.PadW b k i).card := by
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hsub : p1.PadW b k i ⊆ p1.U b k := (p1.hPadW_sub b k i).trans Finset.sdiff_subset
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
        rw [hswap]
        calc ∑ i : Fin cert.rp, (p1.PadW b k i).card
            = ∑ i ∈ Finset.univ.filter (fun i : Fin cert.rp => cert.wHalf i = b),
                (p1.PadW b k i).card := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => ?_)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              rw [p1.hPadW_inact b k i hi, Finset.card_empty]
          _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin cert.rp => cert.wHalf i = b), p1.B_max :=
              Finset.sum_le_sum (fun i hi => by
                have := p1.hPadW_card b k i (Finset.mem_filter.mp hi).2; omega)
          _ = (Finset.univ.filter (fun i : Fin cert.rp => cert.wHalf i = b)).card * p1.B_max := by
              rw [Finset.sum_const, smul_eq_mul]
      have hpart : (Finset.univ.filter (fun i : Fin cert.rp => cert.wHalf i = b)).card +
          (Finset.univ.filter (fun i : Fin cert.rp => oppHalf (cert.wHalf i) = b)).card = cert.rp := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun i : Fin cert.rp => cert.wHalf i = b))
            (Finset.univ.filter (fun i : Fin cert.rp => oppHalf (cert.wHalf i) = b)) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          rw [e1] at e2; exact oppHalf_ne b e2
        have hunion : Finset.univ.filter (fun i : Fin cert.rp => cert.wHalf i = b) ∪
            Finset.univ.filter (fun i : Fin cert.rp => oppHalf (cert.wHalf i) = b) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rcases fin2_eq_or_opp b (cert.wHalf i) with h | h
          · exact Or.inl h
          · exact Or.inr (by rw [h, oppHalf_invol])
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      calc _ ≤ (Finset.univ.filter (fun i : Fin cert.rp => cert.wHalf i = b)).card * p1.B_max +
            (Finset.univ.filter (fun i : Fin cert.rp => oppHalf (cert.wHalf i) = b)).card * p1.B_max :=
          Nat.add_le_add_right hsum_pad _
        _ = ((Finset.univ.filter (fun i : Fin cert.rp => cert.wHalf i = b)).card +
            (Finset.univ.filter (fun i : Fin cert.rp => oppHalf (cert.wHalf i) = b)).card) * p1.B_max := by
          ring
        _ = cert.rp * p1.B_max := by rw [hpart]
    · intro i _
      calc (p1.U b k ∩ (badAtBase cert i k ∪ BrSet i b k)).card
          ≤ (p1.U b k ∩ badAtBase cert i k).card + (BrSet i b k).card := by
            have hsub : p1.U b k ∩ (badAtBase cert i k ∪ BrSet i b k) ⊆
                (p1.U b k ∩ badAtBase cert i k) ∪ BrSet i b k := by
              intro v hv
              rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
              rcases Finset.mem_union.mp h2 with h2 | h2
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, h2⟩)
              · exact Finset.mem_union_right _ h2
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        _ ≤ p1.B_max := by
            have h1 := p1.hU_bad_le b k i
            have h2 := hBrSet_card i b k
            have hB := p1.hB_max_def
            split_ifs at h1 hB <;> omega
    · rw [p1.hU_card b k]; omega
  choose PadOpp hPadOpp_inact hPadOpp_sub hPadOpp_card hPadOpp_load using hPadOpp_ex
  let W_opp : Fin cert.rp → Fin (cert.L * P.p) → Finset V := fun i j =>
    let b := oppHalf (cert.wHalf i)
    let k := sliceBasePerm (cert.pPerm i) j
    p1.U b k \ (badAtBase cert i k ∪ BrSet i b k ∪ PadOpp b k i)
  have hWopp_card : ∀ i j, (W_opp i j).card = (cert.M_base - 2 * cert.s_half) / 2 := by
    intro i j
    set b := oppHalf (cert.wHalf i)
    set k := sliceBasePerm (cert.pPerm i) j
    have hdisj : Disjoint (p1.U b k ∩ (badAtBase cert i k ∪ BrSet i b k)) (PadOpp b k i) := by
      rw [Finset.disjoint_right]
      intro v hvP hvIB
      exact (Finset.mem_sdiff.mp (hPadOpp_sub b k i hvP)).2 (Finset.mem_inter.mp hvIB).2
    have hsub_u : (p1.U b k ∩ (badAtBase cert i k ∪ BrSet i b k)) ∪ PadOpp b k i ⊆ p1.U b k :=
      Finset.union_subset Finset.inter_subset_left
        ((hPadOpp_sub b k i).trans Finset.sdiff_subset)
    have hEq : W_opp i j = p1.U b k \ ((p1.U b k ∩ (badAtBase cert i k ∪ BrSet i b k)) ∪ PadOpp b k i) := by
      ext v; simp only [W_opp, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
    rw [hEq, Finset.card_sdiff hsub_u, Finset.card_union_of_disjoint hdisj,
      hPadOpp_card b k i rfl, p1.hU_card b k]
    omega
  let cl : Fin cert.rp → Fin (cert.L * P.p) → Finset V := fun i j => p1.W i j ∪ W_opp i j
  have hcl_disj_halves : ∀ i j, Disjoint (p1.W i j) (W_opp i j) := by
    intro i j
    have h1 : p1.W i j ⊆ cert.baseW (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j) :=
      (p1.hW_sub_U i j).trans (by rw [p1.hU_def]; exact Finset.sdiff_subset)
    have h2 : W_opp i j ⊆ cert.baseW (oppHalf (cert.wHalf i)) (sliceBasePerm (cert.pPerm i) j) :=
      Finset.sdiff_subset.trans (by rw [p1.hU_def]; exact Finset.sdiff_subset)
    have hd : Disjoint (cert.baseW (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j))
        (cert.baseW (oppHalf (cert.wHalf i)) (sliceBasePerm (cert.pPerm i) j)) := by
      generalize hbi : cert.wHalf i = bi
      fin_cases bi
      · simpa [oppHalf] using cert.hbaseW_disj (sliceBasePerm (cert.pPerm i) j)
      · simpa [oppHalf] using (cert.hbaseW_disj (sliceBasePerm (cert.pPerm i) j)).symm
    exact hd.mono h1 h2
  have hcl_card : ∀ i j, (cl i j).card = cert.M_base - 2 * cert.s_half := by
    intro i j
    rw [Finset.card_union_of_disjoint (hcl_disj_halves i j), p1.hW_card i j, hWopp_card i j]
    have := cert.hM_even; have := cert.hm_pos; omega
  have hcl_sub_base : ∀ i j, cl i j ⊆ cert.base (sliceBasePerm (cert.pPerm i) j) := by
    intro i j
    have hUsub : ∀ b k, p1.U b k ⊆ cert.baseW b k := fun b k => by
      rw [p1.hU_def]; exact Finset.sdiff_subset
    refine Finset.union_subset ?_ ?_
    · exact (p1.hW_sub_U i j).trans ((hUsub _ _).trans (cert.hbaseW_sub _ _))
    · exact Finset.sdiff_subset.trans ((hUsub _ _).trans (cert.hbaseW_sub _ _))
  have hcl_disj_bad : ∀ i j, Disjoint (cl i j) (badAtBase cert i (sliceBasePerm (cert.pPerm i) j)) := by
    intro i j
    rw [Finset.disjoint_left]
    intro v hvCl hvBad
    rcases Finset.mem_union.mp hvCl with hvW | hvO
    · rw [p1.hW_def] at hvW
      exact (Finset.mem_sdiff.mp hvW).2 (Finset.mem_union_left _ hvBad)
    · exact (Finset.mem_sdiff.mp hvO).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hvBad))
  have hcl_disj_exc0 : ∀ i j, Disjoint p1.exc0 (cl i j) := by
    intro i j
    exact Finset.disjoint_union_right.mpr
      ⟨(p1.hexc0_disj_U _ _).mono_right (p1.hW_sub_U i j),
       (p1.hexc0_disj_U _ _).mono_right Finset.sdiff_subset⟩
  let exc : Fin cert.rp → Finset V := fun i =>
    Finset.univ.filter (fun v => ∀ j : Fin (cert.L * P.p), v ∉ cl i j)
  have hexc0_sub : ∀ i, p1.exc0 ⊆ exc i := by
    intro i v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hvj => ?_⟩
    exact Finset.disjoint_left.mp (hcl_disj_exc0 i j) hv hvj
  have hexc_small : ∀ i, ((exc i).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
    intro i
    have hdisj_cl : ∀ j₁ j₂ : Fin (cert.L * P.p), j₁ ≠ j₂ → Disjoint (cl i j₁) (cl i j₂) := by
      intro j₁ j₂ hne
      exact (cert.hbase_disj _ _ (fun h => hne ((sliceBasePerm (cert.pPerm i)).injective h))).mono
        (hcl_sub_base i j₁) (hcl_sub_base i j₂)
    have hcard_cl : (Finset.univ.biUnion (cl i)).card =
        cert.L * P.p * (cert.M_base - 2 * cert.s_half) := by
      rw [Finset.card_biUnion (fun a _ b _ h => hdisj_cl a b h)]
      simp only [hcl_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcard_base : (Finset.univ.biUnion cert.base).card = cert.L * P.p * cert.M_base := by
      rw [Finset.card_biUnion (fun a _ b _ h => cert.hbase_disj a b h)]
      simp only [cert.hbase_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hexc_card : (exc i).card = Fintype.card V - (Finset.univ.biUnion (cl i)).card := by
      have hcomp : exc i = Finset.univ \ Finset.univ.biUnion (cl i) := by
        ext v; simp [exc]
      rw [hcomp, Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ]
    have hexc_init_card :
        (Finset.univ.filter (fun v : V => ∀ j : Fin (cert.L * P.p), v ∉ cert.base j)).card =
          Fintype.card V - (Finset.univ.biUnion cert.base).card := by
      have hcomp : Finset.univ.filter (fun v : V => ∀ j : Fin (cert.L * P.p), v ∉ cert.base j) =
          Finset.univ \ Finset.univ.biUnion cert.base := by
        ext v; simp
      rw [hcomp, Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ]
    have hbase_le : (Finset.univ.biUnion cert.base).card ≤ Fintype.card V := Finset.card_le_univ _
    have hcl_le : (Finset.univ.biUnion (cl i)).card ≤ Fintype.card V := Finset.card_le_univ _
    have h2s_le : 2 * cert.s_half ≤ cert.M_base := by have := cert.hm_pos; omega
    have hEq_nat : (exc i).card =
        (Finset.univ.filter (fun v : V => ∀ j : Fin (cert.L * P.p), v ∉ cert.base j)).card +
          cert.L * P.p * (2 * cert.s_half) := by
      rw [hexc_card, hexc_init_card, hcard_cl, hcard_base]
      have hmul : cert.L * P.p * (cert.M_base - 2 * cert.s_half) + cert.L * P.p * (2 * cert.s_half) =
          cert.L * P.p * cert.M_base := by
        rw [← Nat.mul_add, Nat.sub_add_cancel h2s_le]
      omega
    rw [hEq_nat]
    exact cert.hexc_small_base
  -- `G0 i` and superregularity
  let G0 : Fin cert.rp → Finset (V × V) := fun i =>
    Finset.univ.biUnion (fun j : Fin (cert.L * P.p) =>
      pairPart (cert.G_fac i) (cl i j) (cl i (liftPerm (cert.σ0 i) j)))
  have hG0_sub_Gfac : ∀ i, G0 i ⊆ cert.G_fac i := by
    intro i a ha
    rcases Finset.mem_biUnion.mp ha with ⟨j, _, haj⟩
    exact (Finset.mem_filter.mp haj).1
  have hG0_nonred : ∀ i, ∀ a ∈ G0 i, ∃ j, a.1 ∈ cl i j ∧ a.2 ∈ cl i (liftPerm (cert.σ0 i) j) := by
    intro i a ha
    rcases Finset.mem_biUnion.mp ha with ⟨j, _, haj⟩
    exact ⟨j, (Finset.mem_filter.mp haj).2⟩
  have hG0_disj_exc0 : ∀ i, ∀ a ∈ G0 i, a.1 ∉ p1.exc0 ∧ a.2 ∉ p1.exc0 := by
    intro i a ha
    rcases hG0_nonred i a ha with ⟨j, h1, h2⟩
    exact ⟨fun h => Finset.disjoint_left.mp (hcl_disj_exc0 i j) h h1,
      fun h => Finset.disjoint_left.mp (hcl_disj_exc0 i _) h h2⟩
  have hG0_sup : ∀ i j, IsSuperregular P.epsBal P.β₁
      (pairPart (G0 i) (cl i j) (cl i (liftPerm (cert.σ0 i) j)))
      (cl i j) (cl i (liftPerm (cert.σ0 i) j)) := by
    intro i j
    have hpp_eq : pairPart (G0 i) (cl i j) (cl i (liftPerm (cert.σ0 i) j)) =
        (cert.G_fac i).filter (fun a => a.1 ∈ cl i j ∧ a.2 ∈ cl i (liftPerm (cert.σ0 i) j)) := by
      ext a
      simp only [pairPart, G0, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j', haG, _, _⟩, h1, h2⟩
        exact ⟨haG, h1, h2⟩
      · rintro ⟨haG, h1, h2⟩
        exact ⟨⟨j, haG, h1, h2⟩, h1, h2⟩
    rw [hpp_eq]
    have hβ := beta1_bounds hP
    have heps1 : P.epsBal < 1 := by have := epsBal_le hP; linarith
    refine isSuperregular_of_trimmed cert.hε_slice_pos heps1 hβ.1.le hβ.2.le
      (by have := cert.hm_pos; omega) cert.hsuper_eps
      (cert.hbase_card _) (cert.hbase_card _)
      (hcl_sub_base i j) (hcl_sub_base i (liftPerm (cert.σ0 i) j))
      (hcl_card i j) (hcl_card i (liftPerm (cert.σ0 i) j))
      (cert.hGfac_reg i j) ?_ ?_
    · intro a ha
      have hnotBad : a ∉ badAtBase cert i (sliceBasePerm (cert.pPerm i) j) :=
        Finset.disjoint_left.mp (hcl_disj_bad i j) ha
      have habase : a ∈ cert.base (sliceBasePerm (cert.pPerm i) j) := hcl_sub_base i j ha
      have hBcard : (cert.base (sliceBasePerm (cert.pPerm i) (liftPerm (cert.σ0 i) j))).card =
          cert.M_base := cert.hbase_card _
      unfold badAtBase at hnotBad
      simp only [Equiv.symm_apply_apply, Finset.mem_union, Finset.mem_filter, habase, true_and,
        not_or, not_lt] at hnotBad
      rw [hBcard] at hnotBad
      exact ⟨hnotBad.1.1.1, hnotBad.1.1.2⟩
    · intro b hb
      have hnotBad : b ∉ badAtBase cert i (sliceBasePerm (cert.pPerm i) (liftPerm (cert.σ0 i) j)) :=
        Finset.disjoint_left.mp (hcl_disj_bad i (liftPerm (cert.σ0 i) j)) hb
      have hbbase : b ∈ cert.base (sliceBasePerm (cert.pPerm i) (liftPerm (cert.σ0 i) j)) :=
        hcl_sub_base i (liftPerm (cert.σ0 i) j) hb
      have hAcard : (cert.base (sliceBasePerm (cert.pPerm i) j)).card = cert.M_base :=
        cert.hbase_card _
      unfold badAtBase at hnotBad
      simp only [Equiv.symm_apply_apply, Finset.mem_union, Finset.mem_filter, hbbase, true_and,
        not_or, not_lt] at hnotBad
      rw [hAcard] at hnotBad
      exact ⟨hnotBad.1.2, hnotBad.2⟩
  -- Bridge properties
  have hx_exc : ∀ i t, x i t ∈ exc i := by
    intro i t
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hvj => ?_⟩
    have hxU : x i t ∈ p1.U (oppHalf (cert.wHalf i)) (k_br i t) :=
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hx_cand i t)).1).1
    have hxBase : x i t ∈ cert.base (k_br i t) :=
      cert.hbaseW_sub _ _ (by rw [p1.hU_def] at hxU; exact (Finset.mem_sdiff.mp hxU).1)
    have hk_eq : sliceBasePerm (cert.pPerm i) j = k_br i t := by
      by_contra hne
      exact Finset.disjoint_left.mp (cert.hbase_disj _ _ hne) (hcl_sub_base i j hvj) hxBase
    rcases Finset.mem_union.mp hvj with hvW | hvO
    · have hvW' : x i t ∈ cert.baseW (cert.wHalf i) (k_br i t) := by
        rw [← hk_eq]
        have hUsub : p1.U (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j) ⊆
            cert.baseW (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j) := by
          rw [p1.hU_def]; exact Finset.sdiff_subset
        exact hUsub (p1.hW_sub_U i j hvW)
      have hxW' : x i t ∈ cert.baseW (oppHalf (cert.wHalf i)) (k_br i t) := by
        rw [p1.hU_def] at hxU; exact (Finset.mem_sdiff.mp hxU).1
      generalize hbi : cert.wHalf i = bi at hvW' hxW'
      fin_cases bi
      · simp [oppHalf] at hxW'
        exact Finset.disjoint_left.mp (cert.hbaseW_disj (k_br i t)) hvW' hxW'
      · simp [oppHalf] at hxW'
        exact Finset.disjoint_left.mp (cert.hbaseW_disj (k_br i t)) hxW' hvW'
    · have hbr_mem : x i t ∈ BrSet i (oppHalf (cert.wHalf i)) (k_br i t) :=
        Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩
      dsimp only [W_opp] at hvO
      rw [hk_eq] at hvO
      exact (Finset.mem_sdiff.mp hvO).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hbr_mem))
  have hx_not_exc0 : ∀ i t, x i t ∉ p1.exc0 := by
    intro i t hx0
    have hxU : x i t ∈ p1.U (oppHalf (cert.wHalf i)) (k_br i t) :=
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hx_cand i t)).1).1
    exact Finset.disjoint_left.mp (p1.hexc0_disj_U _ _) hx0 hxU
  have hcov_orb : ∀ i idx, ∃ t : Fin ℓ, idx ∈ permOrbit (liftPerm (cert.σ0 i)) (c i t) := by
    intro i idx
    obtain ⟨q, hq⟩ := finRotate_iterate_surj (by omega : 0 < P.p) (cert.rShift i)
      (finProdFinEquiv.symm idx).2
    obtain ⟨t, ht⟩ := hw_surj ((cert.σ0 i) (((cert.σ0 i)⁻¹ ^ q) (finProdFinEquiv.symm idx).1))
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, ?_⟩⟩
    dsimp only [c]
    rw [liftPerm_pow_apply, hq, ht, Equiv.symm_apply_apply]
    have hinv : ((cert.σ0 i) ^ q) (((cert.σ0 i)⁻¹ ^ q) (finProdFinEquiv.symm idx).1) =
        (finProdFinEquiv.symm idx).1 := by
      rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [hinv, Prod.mk.eta, Equiv.apply_symm_apply]
  -- `Hbridge_slice`
  let Hbridge_slice : Fin cert.rp → Finset (V × V) := fun i =>
    Finset.univ.biUnion (fun t : Fin ℓ =>
      cert.H_bridge.filter (fun a => a.1 = x i t ∧ a.2 ∈ p1.W i (j_out i t)) ∪
      cert.H_bridge.filter (fun a => a.2 = x i t ∧ a.1 ∈ p1.W i (j_in i t)))
  have hHbr_sub : ∀ i, Hbridge_slice i ⊆ cert.H_bridge := by
    intro i a ha
    rcases Finset.mem_biUnion.mp ha with ⟨t, _, hat⟩
    rcases Finset.mem_union.mp hat with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · exact (Finset.mem_filter.mp h2).1
  have hHbr_not_exc0 : ∀ i, ∀ a ∈ Hbridge_slice i, a.1 ∉ p1.exc0 ∧ a.2 ∉ p1.exc0 := by
    intro i a ha
    rcases Finset.mem_biUnion.mp ha with ⟨t, _, hat⟩
    rcases Finset.mem_union.mp hat with h1 | h2
    · rcases Finset.mem_filter.mp h1 with ⟨_, ha1, ha2⟩
      rw [ha1]
      exact ⟨hx_not_exc0 i t, fun h =>
        Finset.disjoint_left.mp (p1.hexc0_disj_U _ _) h (p1.hW_sub_U i _ ha2)⟩
    · rcases Finset.mem_filter.mp h2 with ⟨_, ha2, ha1⟩
      rw [ha2]
      exact ⟨fun h => Finset.disjoint_left.mp (p1.hexc0_disj_U _ _) h (p1.hW_sub_U i _ ha1),
        hx_not_exc0 i t⟩
  have hHbr_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (Hbridge_slice i₁) (Hbridge_slice i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_biUnion.mp ha1 with ⟨t₁, _, h1⟩
    rcases Finset.mem_biUnion.mp ha2 with ⟨t₂, _, h2⟩
    have hbase_uniq : ∀ (k₁ k₂ : Fin (cert.L * P.p)) (v : V),
        v ∈ cert.base k₁ → v ∈ cert.base k₂ → k₁ = k₂ := by
      intro k₁ k₂ v hv1 hv2
      by_contra hk
      exact Finset.disjoint_left.mp (cert.hbase_disj k₁ k₂ hk) hv1 hv2
    have hout_in_absurd : ∀ (ia ib : Fin cert.rp) (ta tb : Fin ℓ),
        a.1 = x ia ta → a.2 ∈ p1.W ia (j_out ia ta) →
        a.2 = x ib tb → a.1 ∈ p1.W ib (j_in ib tb) → False := by
      intro ia ib ta tb h1x h2W h2x h1W
      have ha1_a : a.1 ∈ cert.base (k_br ia ta) := by
        rw [h1x]
        have hxU := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hx_cand ia ta)).1).1
        rw [p1.hU_def] at hxU
        exact cert.hbaseW_sub _ _ (Finset.mem_sdiff.mp hxU).1
      have ha2_a : a.2 ∈ cert.base (sliceBasePerm (cert.pPerm ia) (j_out ia ta)) :=
        hcl_sub_base ia _ (Finset.mem_union_left _ h2W)
      have ha1_b : a.1 ∈ cert.base (sliceBasePerm (cert.pPerm ib) (j_in ib tb)) :=
        hcl_sub_base ib _ (Finset.mem_union_left _ h1W)
      have ha2_b : a.2 ∈ cert.base (k_br ib tb) := by
        rw [h2x]
        have hxU := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hx_cand ib tb)).1).1
        rw [p1.hU_def] at hxU
        exact cert.hbaseW_sub _ _ (Finset.mem_sdiff.mp hxU).1
      have eq1 := congrArg (fun k => (finProdFinEquiv.symm k).2) (hbase_uniq _ _ a.1 ha1_a ha1_b)
      have eq2 := congrArg (fun k => (finProdFinEquiv.symm k).2) (hbase_uniq _ _ a.2 ha2_a ha2_b)
      simp only [k_br, j_out, j_in, c, sliceBasePerm, Equiv.trans_apply, Equiv.prodCongr_apply,
        Equiv.refl_apply, Equiv.symm_apply_apply, Prod.map_apply] at eq1 eq2
      have hrot : cert.pPerm ia (finRotate P.p (cert.rShift ia)) = cert.pPerm ia (cert.rShift ia) :=
        eq2.trans eq1.symm
      exact finRotate_ne_self (by omega) (cert.rShift ia) ((cert.pPerm ia).injective hrot)
    rcases Finset.mem_union.mp h1 with h1o | h1i <;> rcases Finset.mem_union.mp h2 with h2o | h2i
    · exact hne (hx_inj_glob i₁ i₂ t₁ t₂ ((Finset.mem_filter.mp h1o).2.1.symm.trans
        (Finset.mem_filter.mp h2o).2.1)).1
    · exact hout_in_absurd i₁ i₂ t₁ t₂ (Finset.mem_filter.mp h1o).2.1 (Finset.mem_filter.mp h1o).2.2
        (Finset.mem_filter.mp h2i).2.1 (Finset.mem_filter.mp h2i).2.2
    · exact hout_in_absurd i₂ i₁ t₂ t₁ (Finset.mem_filter.mp h2o).2.1 (Finset.mem_filter.mp h2o).2.2
        (Finset.mem_filter.mp h1i).2.1 (Finset.mem_filter.mp h1i).2.2
    · exact hne (hx_inj_glob i₁ i₂ t₁ t₂ ((Finset.mem_filter.mp h1i).2.1.symm.trans
        (Finset.mem_filter.mp h2i).2.1)).1
  have hHbr_degOut : ∀ i t, cert.kap ≤ ((Hbridge_slice i).filter (fun a => a.1 = x i t ∧
      a.2 ∈ (sliceTin cert.L P.p (cert.rShift i) ∩
        permOrbit (liftPerm (cert.σ0 i)) (c i ⟨(t.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion (p1.W i))).card := by
    intro i t
    have hj_mem : j_out i t ∈ sliceTin cert.L P.p (cert.rShift i) ∩
        permOrbit (liftPerm (cert.σ0 i)) (c i ⟨(t.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩) := by
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨w ⟨(t.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩, Finset.mem_univ _, rfl⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, ?_⟩
        simp [c, j_out, liftPerm]
    have hsub : cert.H_bridge.filter (fun a => a.1 ∈ ({x i t} : Finset V) ∧ a.2 ∈ p1.W i (j_out i t)) ⊆
        (Hbridge_slice i).filter (fun a => a.1 = x i t ∧
          a.2 ∈ (sliceTin cert.L P.p (cert.rShift i) ∩
            permOrbit (liftPerm (cert.σ0 i)) (c i ⟨(t.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion (p1.W i)) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haB, ha1, ha2⟩
      rw [Finset.mem_singleton] at ha1
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haB, ha1, ha2⟩)⟩, ha1,
        Finset.mem_biUnion.mpr ⟨j_out i t, hj_mem, ha2⟩⟩
    have hnotBad : x i t ∉ brBadOut i t := fun h =>
      (Finset.mem_sdiff.mp (hx_cand i t)).2 (Finset.mem_union_left _ h)
    have hxBase : x i t ∈ cert.base (k_br i t) := by
      have hxU := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hx_cand i t)).1).1
      rw [p1.hU_def] at hxU; exact cert.hbaseW_sub _ _ (Finset.mem_sdiff.mp hxU).1
    simp only [brBadOut, Finset.mem_filter, hxBase, true_and, not_lt] at hnotBad
    rw [p1.hW_card] at hnotBad
    have hkap_le : (cert.kap : ℝ) ≤ (pairArcCard cert.H_bridge {x i t} (p1.W i (j_out i t)) : ℝ) :=
      cert.hHbridge_kap.trans hnotBad
    have hkapN : cert.kap ≤ pairArcCard cert.H_bridge {x i t} (p1.W i (j_out i t)) := by
      exact_mod_cast hkap_le
    exact hkapN.trans (Finset.card_le_card hsub)
  have hHbr_degIn : ∀ i t, cert.kap ≤ ((Hbridge_slice i).filter (fun a => a.2 = x i t ∧
      a.1 ∈ (sliceTout cert.L P.p (cert.rShift i) ∩
        permOrbit (liftPerm (cert.σ0 i)) (c i t)).biUnion (p1.W i))).card := by
    intro i t
    have hj_mem : j_in i t ∈ sliceTout cert.L P.p (cert.rShift i) ∩
        permOrbit (liftPerm (cert.σ0 i)) (c i t) := by
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨(cert.σ0 i).symm (w t), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp [j_in]⟩
    have hsub : cert.H_bridge.filter (fun a => a.1 ∈ p1.W i (j_in i t) ∧ a.2 ∈ ({x i t} : Finset V)) ⊆
        (Hbridge_slice i).filter (fun a => a.2 = x i t ∧
          a.1 ∈ (sliceTout cert.L P.p (cert.rShift i) ∩
            permOrbit (liftPerm (cert.σ0 i)) (c i t)).biUnion (p1.W i)) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haB, ha1, ha2⟩
      rw [Finset.mem_singleton] at ha2
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haB, ha2, ha1⟩)⟩, ha2,
        Finset.mem_biUnion.mpr ⟨j_in i t, hj_mem, ha1⟩⟩
    have hnotBad : x i t ∉ brBadIn i t := fun h =>
      (Finset.mem_sdiff.mp (hx_cand i t)).2 (Finset.mem_union_right _ h)
    have hxBase : x i t ∈ cert.base (k_br i t) := by
      have hxU := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hx_cand i t)).1).1
      rw [p1.hU_def] at hxU; exact cert.hbaseW_sub _ _ (Finset.mem_sdiff.mp hxU).1
    simp only [brBadIn, Finset.mem_filter, hxBase, true_and, not_lt] at hnotBad
    rw [p1.hW_card] at hnotBad
    have hkap_le : (cert.kap : ℝ) ≤ (pairArcCard cert.H_bridge (p1.W i (j_in i t)) {x i t} : ℝ) :=
      cert.hHbridge_kap.trans hnotBad
    have hkapN : cert.kap ≤ pairArcCard cert.H_bridge (p1.W i (j_in i t)) {x i t} := by
      exact_mod_cast hkap_le
    exact hkapN.trans (Finset.card_le_card hsub)
  have hHbr_maxOut : ∀ i y, y ∉ exc i →
      ((Hbridge_slice i).filter (fun a => a.1 ∈ exc i ∧ a.2 = y)).card ≤ cert.D_cap / 4 := by
    intro i y hy
    have hsub : (Hbridge_slice i).filter (fun a => a.1 ∈ exc i ∧ a.2 = y) ⊆
        (Finset.univ : Finset (Fin ℓ)).image (fun t => (x i t, y)) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haH, _, ha2⟩
      rcases Finset.mem_biUnion.mp haH with ⟨t, _, hat⟩
      rcases Finset.mem_union.mp hat with h1 | h2
      · rcases Finset.mem_filter.mp h1 with ⟨_, ha1, _⟩
        exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, Prod.ext ha1.symm ha2.symm⟩
      · exfalso
        have : y = x i t := ha2.symm.trans (Finset.mem_filter.mp h2).2.1
        rw [this] at hy; exact hy (hx_exc i t)
    calc _ ≤ ((Finset.univ : Finset (Fin ℓ)).image (fun t => (x i t, y))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_image_le
      _ = ℓ := by simp
      _ ≤ cert.L * cert.L := hℓ_le
      _ ≤ cert.D_cap / 4 := by have := cert.hL_bridge_cap; omega
  have hHbr_maxIn : ∀ i y, y ∉ exc i →
      ((Hbridge_slice i).filter (fun a => a.2 ∈ exc i ∧ a.1 = y)).card ≤ cert.D_cap / 4 := by
    intro i y hy
    have hsub : (Hbridge_slice i).filter (fun a => a.2 ∈ exc i ∧ a.1 = y) ⊆
        (Finset.univ : Finset (Fin ℓ)).image (fun t => (y, x i t)) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haH, _, ha1⟩
      rcases Finset.mem_biUnion.mp haH with ⟨t, _, hat⟩
      rcases Finset.mem_union.mp hat with h1 | h2
      · exfalso
        have : y = x i t := ha1.symm.trans (Finset.mem_filter.mp h1).2.1
        rw [this] at hy; exact hy (hx_exc i t)
      · rcases Finset.mem_filter.mp h2 with ⟨_, ha2, _⟩
        exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, Prod.ext ha1.symm ha2.symm⟩
    calc _ ≤ ((Finset.univ : Finset (Fin ℓ)).image (fun t => (y, x i t))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_image_le
      _ = ℓ := by simp
      _ ≤ cert.L * cert.L := hℓ_le
      _ ≤ cert.D_cap / 4 := by have := cert.hL_bridge_cap; omega
  -- `trim_nb` card and frequency
  let trim_nb : Fin cert.rp → Finset V := fun i =>
    (exc i \ p1.exc0).filter (fun v => ∀ t : Fin ℓ, v ≠ x i t)
  have htrim_sub_U : ∀ i, trim_nb i ⊆
      Finset.univ.biUnion (fun j : Fin (cert.L * P.p) =>
        (p1.U (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j) \ p1.W i j) ∪
        (p1.U (oppHalf (cert.wHalf i)) (sliceBasePerm (cert.pPerm i) j) \ W_opp i j)) := by
    intro i v hv
    have hvExc : v ∈ exc i := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
    have hvNot0 : v ∉ p1.exc0 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
    have hvBase : ∃ k : Fin (cert.L * P.p), v ∈ cert.base k := by
      by_contra hnone; push_neg at hnone
      apply hvNot0; rw [p1.hexc0_def]
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩)
    rcases hvBase with ⟨k, hvk⟩
    have hvHalves : v ∈ cert.baseW 0 k ∨ v ∈ cert.baseW 1 k := by
      have hunion : cert.baseW 0 k ∪ cert.baseW 1 k = cert.base k := by
        refine Finset.eq_of_subset_of_card_le
          (Finset.union_subset (cert.hbaseW_sub 0 k) (cert.hbaseW_sub 1 k)) ?_
        rw [Finset.card_union_of_disjoint (cert.hbaseW_disj k),
          cert.hbaseW_card 0 k, cert.hbaseW_card 1 k, cert.hbase_card k]
        have := cert.hM_even; omega
      rw [← hunion] at hvk
      exact Finset.mem_union.mp hvk
    let j := (sliceBasePerm (cert.pPerm i)).symm k
    have hkj : sliceBasePerm (cert.pPerm i) j = k := Equiv.apply_symm_apply _ _
    have hvNotCl : v ∉ cl i j := (Finset.mem_filter.mp hvExc).2 j
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
    have hvU : ∃ b : Fin 2, v ∈ p1.U b k := by
      rcases hvHalves with h0 | h1
      · refine ⟨0, ?_⟩; rw [p1.hU_def]
        exact Finset.mem_sdiff.mpr ⟨h0, fun hp => hvNot0 (by
          rw [p1.hexc0_def]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
            Finset.mem_union_left _ hp⟩))⟩
      · refine ⟨1, ?_⟩; rw [p1.hU_def]
        exact Finset.mem_sdiff.mpr ⟨h1, fun hp => hvNot0 (by
          rw [p1.hexc0_def]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
            Finset.mem_union_right _ hp⟩))⟩
    rcases hvU with ⟨b, hvb⟩
    rcases fin2_eq_or_opp (cert.wHalf i) b with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨by rwa [hkj],
        fun h => hvNotCl (Finset.mem_union_left _ h)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨by rwa [hkj],
        fun h => hvNotCl (Finset.mem_union_right _ h)⟩)
  have htrim_nb_card : ∀ i, (trim_nb i).card ≤ cert.L * P.p * (2 * p1.B_max) := by
    intro i
    calc (trim_nb i).card
        ≤ ∑ j : Fin (cert.L * P.p),
            ((p1.U (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j) \ p1.W i j) ∪
             (p1.U (oppHalf (cert.wHalf i)) (sliceBasePerm (cert.pPerm i) j) \ W_opp i j)).card :=
          (Finset.card_le_card (htrim_sub_U i)).trans Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin (cert.L * P.p), (2 * p1.B_max) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have h1 : (p1.U (cert.wHalf i) (sliceBasePerm (cert.pPerm i) j) \ p1.W i j).card = p1.B_max := by
            rw [Finset.card_sdiff (p1.hW_sub_U i j), p1.hU_card, p1.hW_card]; omega
          have h2 : (p1.U (oppHalf (cert.wHalf i)) (sliceBasePerm (cert.pPerm i) j) \ W_opp i j).card = p1.B_max := by
            rw [Finset.card_sdiff Finset.sdiff_subset, p1.hU_card, hWopp_card]; omega
          calc _ ≤ _ + _ := Finset.card_union_le _ _
            _ = 2 * p1.B_max := by omega
      _ = cert.L * P.p * (2 * p1.B_max) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let T_self : ℕ := if p1.T ≤ 1 then 1 else
    Nat.floor ((cert.δ_markov / 2) * (cert.rp : ℝ)) +
      ((cert.rp * p1.B_max) / ((cert.M_base - 2 * cert.s_half) / 2) + 1)
  have htrim_nb_freq : ∀ v : V, (Finset.univ.filter (fun i : Fin cert.rp => v ∈ trim_nb i)).card ≤ T_self := by
    intro v
    by_cases hv : ∃ i, v ∈ trim_nb i
    · rcases hv with ⟨i0, hi0⟩
      rcases Finset.mem_biUnion.mp (htrim_sub_U i0 hi0) with ⟨j0, _, hj0⟩
      have hU_ex : ∃ (b : Fin 2) (k : Fin (cert.L * P.p)), v ∈ p1.U b k := by
        rcases Finset.mem_union.mp hj0 with h1 | h2
        · exact ⟨cert.wHalf i0, sliceBasePerm (cert.pPerm i0) j0, (Finset.mem_sdiff.mp h1).1⟩
        · exact ⟨oppHalf (cert.wHalf i0), sliceBasePerm (cert.pPerm i0) j0, (Finset.mem_sdiff.mp h2).1⟩
      rcases hU_ex with ⟨b, k, hvbk⟩
      have hsub_freq : Finset.univ.filter (fun i : Fin cert.rp => v ∈ trim_nb i) ⊆
          Finset.univ.filter (fun i : Fin cert.rp => v ∈ badAtBase cert i k) ∪
          Finset.univ.filter (fun i : Fin cert.rp => v ∈ p1.PadW b k i) ∪
          Finset.univ.filter (fun i : Fin cert.rp => v ∈ PadOpp b k i) := by
        intro i hi
        have hvi : v ∈ trim_nb i := (Finset.mem_filter.mp hi).2
        have hvNotx : ∀ t : Fin ℓ, v ≠ x i t := (Finset.mem_filter.mp hvi).2
        have hvExc : v ∈ exc i := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvi).1).1
        let j := (sliceBasePerm (cert.pPerm i)).symm k
        have hkj : sliceBasePerm (cert.pPerm i) j = k := Equiv.apply_symm_apply _ _
        have hvNotCl : v ∉ cl i j := (Finset.mem_filter.mp hvExc).2 j
        rcases fin2_eq_or_opp (cert.wHalf i) b with hb_eq | hb_eq
        · have hvNotW : v ∉ p1.W i j := fun h => hvNotCl (Finset.mem_union_left _ h)
          rw [p1.hW_def, hkj, ← hb_eq] at hvNotW
          simp only [Finset.mem_sdiff, hvbk, true_and, not_not, Finset.mem_union] at hvNotW
          rcases hvNotW with hbad | hpad
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpad⟩))
        · have hvNotO : v ∉ W_opp i j := fun h => hvNotCl (Finset.mem_union_right _ h)
          dsimp only [W_opp] at hvNotO
          rw [hkj, ← hb_eq] at hvNotO
          simp only [Finset.mem_sdiff, hvbk, true_and, not_not, Finset.mem_union] at hvNotO
          rcases hvNotO with (hbad | hbr) | hpad
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩))
          · exfalso
            rcases Finset.mem_image.mp hbr with ⟨t, _, hxt⟩
            exact hvNotx t hxt.symm
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpad⟩)
      have hpad_sum := hPadOpp_load b k v hvbk
      have hbad_f := p1.hU_bad_freq b k v hvbk
      have hcard_le : (Finset.univ.filter (fun i : Fin cert.rp => v ∈ trim_nb i)).card ≤
          (Finset.univ.filter (fun i : Fin cert.rp => v ∈ badAtBase cert i k)).card +
          ((Finset.univ.filter (fun i : Fin cert.rp => v ∈ p1.PadW b k i)).card +
           (Finset.univ.filter (fun i : Fin cert.rp => v ∈ PadOpp b k i)).card) := by
        calc _ ≤ _ := Finset.card_le_card hsub_freq
          _ ≤ (Finset.univ.filter (fun i : Fin cert.rp => v ∈ badAtBase cert i k) ∪
                Finset.univ.filter (fun i : Fin cert.rp => v ∈ p1.PadW b k i)).card +
              (Finset.univ.filter (fun i : Fin cert.rp => v ∈ PadOpp b k i)).card :=
            Finset.card_union_le _ _
          _ ≤ _ := by
            have := Finset.card_union_le
              (Finset.univ.filter (fun i : Fin cert.rp => v ∈ badAtBase cert i k))
              (Finset.univ.filter (fun i : Fin cert.rp => v ∈ p1.PadW b k i))
            omega
      by_cases hT : p1.T ≤ 1
      · simp only [T_self, hT, ↓reduceIte]
        simp only [hT, ↓reduceIte] at hbad_f
        have hB_eq : p1.B_max = cert.L * cert.L := by simp [p1.hB_max_def, hT]
        have hdiv0 : (cert.rp * p1.B_max) / ((cert.M_base - 2 * cert.s_half) / 2) = 0 := by
          apply Nat.div_eq_of_lt
          rw [hB_eq]
          have hrpL : cert.rp * (cert.L * cert.L) ≤ cert.s_half := by
            have hlb := cert.hs_half_lb
            have hnn : 0 ≤ (8 * cert.ε_slice / cert.δ_markov + 6 * cert.ε_slice) * (cert.M_base : ℝ) := by
              have := cert.hε_slice_pos; have := cert.hδ_markov_pos; positivity
            exact_mod_cast (show ((cert.rp * (cert.L * cert.L) : ℕ) : ℝ) ≤ (cert.s_half : ℝ) by linarith)
          have h4000 := s_half_le_M_div_4000 hP cert
          omega
        omega
      · simp only [T_self, hT, ↓reduceIte]
        simp only [hT, ↓reduceIte] at hbad_f
        omega
    · push_neg at hv
      have hemp : Finset.univ.filter (fun i : Fin cert.rp => v ∈ trim_nb i) = ∅ := by
        ext i; simp [hv i]
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  exact ⟨{
    T := p1.T
    hT_def := p1.hT_def
    B_max := p1.B_max
    hB_max_le := p1.hB_max_le
    hB_max_def := p1.hB_max_def
    U := p1.U
    hU_sub := fun b k => by rw [p1.hU_def]; exact Finset.sdiff_subset
    hU_card := p1.hU_card
    exc0 := p1.exc0
    hexc0_disj_U := p1.hexc0_disj_U
    hexc0_card := p1.hexc0_card
    W := p1.W
    hW_sub_U := p1.hW_sub_U
    hW_card := p1.hW_card
    W_opp := W_opp
    hWopp_sub_U := fun _ _ => Finset.sdiff_subset
    hWopp_card := hWopp_card
    cl := cl
    hcl_def := fun _ _ => rfl
    hcl_card := hcl_card
    exc := exc
    hexc_def := fun i v => by simp [exc]
    hexc0_sub := hexc0_sub
    hexc_small := hexc_small
    G0 := G0
    hG0_sub_Gfac := hG0_sub_Gfac
    hG0_nonred := hG0_nonred
    hG0_sup := hG0_sup
    hG0_disj_exc0 := hG0_disj_exc0
    ℓ := ℓ
    hℓ := hℓ
    hℓ_le := hℓ_le
    c := c
    x := x
    hx_inj_glob := hx_inj_glob
    hx_exc := hx_exc
    hx_not_exc0 := hx_not_exc0
    hcov_orb := hcov_orb
    Hbridge_slice := Hbridge_slice
    hHbr_sub := hHbr_sub
    hHbr_disj := hHbr_disj
    hHbr_not_exc0 := hHbr_not_exc0
    hHbr_degOut := hHbr_degOut
    hHbr_degIn := hHbr_degIn
    hHbr_maxOut := hHbr_maxOut
    hHbr_maxIn := hHbr_maxIn
    trim_nb := trim_nb
    htrim_nb_def := fun _ => rfl
    htrim_nb_card := htrim_nb_card
    T_self := T_self
    hT_self_le := le_rfl
    htrim_nb_freq := htrim_nb_freq
  }⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.TrimBridgeBuild
