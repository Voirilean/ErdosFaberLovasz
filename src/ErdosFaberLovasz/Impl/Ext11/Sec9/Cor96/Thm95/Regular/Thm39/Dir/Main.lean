import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cycles
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Main

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Main

section MainProof

set_option maxHeartbeats 1000000 in
theorem directed_ko_of_children
    (hApprox : ApproxKOStatement) (hCover : CoverEdgesStatement)
    (hAbsorb : RobustAbsorberStatement) :
    DirectedKOStatement := by
  classical
  intro α hα0 hα1
  obtain ⟨τA, hτA0, hτA1, hApproxA⟩ := hApprox (α / 2) (by linarith) (by linarith)
  obtain ⟨τB, hτB0, hτB1, hAbsorbB⟩ := hAbsorb α hα0 hα1
  let τ : ℝ := min (min τA τB) (α / 4)
  have hτ0 : 0 < τ := by
    dsimp [τ]
    exact lt_min (lt_min hτA0 hτB0) (by linarith)
  have hτ1 : τ < 1 := by
    dsimp [τ]
    have h1 : min τA τB < 1 := lt_of_le_of_lt (min_le_left _ _) hτA1
    exact lt_of_le_of_lt (min_le_left _ _) h1
  have hτA : τ ≤ τA := le_trans (min_le_left _ _) (min_le_left _ _)
  have hτB : τ ≤ τB := le_trans (min_le_left _ _) (min_le_right _ _)
  have hτα : τ ≤ α / 4 := min_le_right _ _
  refine ⟨τ, hτ0, hτ1, ?_⟩
  intro ν hν0 hντ
  have hντA : ν ≤ τA := le_trans hντ hτA
  have hντB : ν ≤ τB := le_trans hντ hτB
  have hνα : ν ≤ α / 4 := le_trans hντ hτα
  let δ0 : ℝ := min (α / 32) (ν / 32)
  have hδ0pos : 0 < δ0 := lt_min (by linarith) (by linarith)
  have hδ0lt1 : δ0 < 1 := by
    have : α / 32 < 1 := by linarith
    exact lt_of_le_of_lt (min_le_left _ _) this
  have hδ0α : δ0 ≤ α / 32 := min_le_left _ _
  have hδ0ν : δ0 ≤ ν / 32 := min_le_right _ _
  have hη0pos : 0 < δ0 / 4 := by linarith
  have hη0lt1 : δ0 / 4 < 1 := by linarith
  obtain ⟨n0A, hn0A3, hAbsN⟩ := hAbsorbB ν hν0 hντB δ0 hδ0pos hδ0lt1
  obtain ⟨n0C, hn0C3, hCoverN⟩ :=
    hCover (α / 2) δ0 (ν / 2) τ (by linarith) (by linarith)
      hδ0pos hδ0lt1 (by linarith) (by linarith) hτ1
      (by linarith [hδ0α]) (by linarith [hδ0ν]) (by linarith [hτα])
  obtain ⟨n0P, hn0P3, hApproxN⟩ :=
    hApproxA (ν / 4) (by linarith) (by linarith) (δ0 / 4) hη0pos hη0lt1
  obtain ⟨N1, hN1⟩ := exists_nat_gt (4 / δ0)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (3 / α)
  let n0 : ℕ := max (max (max 3 n0A) (max n0C n0P)) (max N1 N2)
  refine ⟨n0, ?_, ?_⟩
  · dsimp [n0]; omega
  intro n hn
  have hnA : n0A ≤ n := by dsimp [n0] at hn; omega
  have hnC : n0C ≤ n := by dsimp [n0] at hn; omega
  have hnP : n0P ≤ n := by dsimp [n0] at hn; omega
  have hN1le : N1 ≤ n := by dsimp [n0] at hn; omega
  have hN2le : N2 ≤ n := by dsimp [n0] at hn; omega
  have hn3 : 3 ≤ n := by dsimp [n0] at hn; omega
  intro V _ _ hcard D hloop hrob r hαr hreg
  have hcardR : (Fintype.card V : ℝ) = (n : ℝ) := by exact_mod_cast hcard
  have hcardpos : 0 < Fintype.card V := by omega
  obtain ⟨v0⟩ := Fintype.card_pos_iff.mp hcardpos
  have hrnat : r ≤ n := by
    have h := dOut_le_card D v0
    rw [hcard, (hreg v0).1] at h
    exact h
  have hrn : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrnat
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hδ0n4 : 4 < δ0 * (n : ℝ) := by
    have hN1n : (4 / δ0 : ℝ) < (n : ℝ) :=
      lt_of_lt_of_le hN1 (by exact_mod_cast hN1le)
    have h := (div_lt_iff₀ hδ0pos).mp hN1n
    rwa [mul_comm] at h
  have hαn3 : 3 < α * (n : ℝ) := by
    have hN2n : (3 / α : ℝ) < (n : ℝ) :=
      lt_of_lt_of_le hN2 (by exact_mod_cast hN2le)
    have h := (div_lt_iff₀ hα0).mp hN2n
    rwa [mul_comm] at h
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by linarith [hαr, hαn3]
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := by linarith
  let k : ℕ := Nat.floor (δ0 / 4 * (r : ℝ)) + 1
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hk_ge : δ0 / 4 * (r : ℝ) ≤ (k : ℝ) := by
    have h := Nat.lt_floor_add_one (δ0 / 4 * (r : ℝ))
    dsimp [k]
    push_cast
    linarith
  have hk_le : (k : ℝ) ≤ δ0 / 4 * (r : ℝ) + 1 := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ δ0 / 4 * (r : ℝ) by positivity)
    dsimp [k]
    push_cast
    linarith
  have hk_abs : (k : ℝ) ≤ δ0 * (n : ℝ) := by
    have h1 : δ0 / 4 * (r : ℝ) ≤ δ0 / 4 * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hrn (by linarith [hδ0pos])
    linarith [hk_le, h1, hδ0n4]
  have hrobB : IsRobustOutExpander ν τB D :=
    isRobustOutExpander_mono_tau ν τ τB D hrob hτB hτB1 hντB
  obtain ⟨A, ra, V0, hAD, hAreg, hra_le, hV0_le, hAbsH⟩ :=
    hAbsN n hnA hcard D hloop hrobB r hαr hreg k hk1 hk_abs
  let B : Finset (V × V) := D \ A
  have hBsubD : B ⊆ D := Finset.sdiff_subset
  have hBreg : IsDigraphRegular B (r - ra) := isDigraphRegular_sdiff D A hAD hreg hAreg
  have hra_le_r_nat : ra ≤ r := by
    have h1 := dOut_mono hAD v0
    have h2 := (hAreg v0).1
    have h3 := (hreg v0).1
    omega
  have hra_le_r : (ra : ℝ) ≤ (r : ℝ) := by exact_mod_cast hra_le_r_nat
  have hBrob : IsRobustOutExpander (ν / 2) τ B := by
    have hsmall : (ra : ℝ) ≤ (ν / 2) * (Fintype.card V : ℝ) := by
      rw [hcardR]
      have h1 : δ0 * (n : ℝ) ≤ (ν / 32) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hδ0ν hn_nonneg
      have h2 : (ν / 32) * (n : ℝ) ≤ (ν / 2) * (n : ℝ) := by
        have : ν / 32 ≤ ν / 2 := by linarith [hν0]
        exact mul_le_mul_of_nonneg_right this hn_nonneg
      linarith [hra_le, h1, h2]
    exact isRobustOutExpander_sdiff D A hAD ν τ hrob hν0 ra hAreg hsmall
  have hBloop : IsLooplessDigraph B := fun a ha => hloop a (hBsubD ha)
  have hBsem : ∀ v : V, (α / 2) * (n : ℝ) ≤ (dOut B v : ℝ) ∧
      (α / 2) * (n : ℝ) ≤ (dIn B v : ℝ) := by
    have hra_α : (ra : ℝ) ≤ α * (n : ℝ) / 32 := by
      have h := mul_le_mul_of_nonneg_right hδ0α hn_nonneg
      have h2 : (α / 32) * (n : ℝ) = α * (n : ℝ) / 32 := by ring
      linarith
    have hαn_nonneg : 0 ≤ α * (n : ℝ) := mul_nonneg hα0.le hn_nonneg
    have hαterm : (α / 2) * (n : ℝ) = α * (n : ℝ) / 2 := by ring
    intro v
    have hd := hBreg v
    have hcast : ((r - ra : ℕ) : ℝ) = (r : ℝ) - (ra : ℝ) := Nat.cast_sub hra_le_r_nat
    constructor
    · rw [hd.1, hcast, hαterm]
      linarith [hαr, hra_α, hαn_nonneg]
    · rw [hd.2, hcast, hαterm]
      linarith [hαr, hra_α, hαn_nonneg]
  obtain ⟨t, ht_le, Ccov, hCcov_cyc, hCcov_disj, hCcov_cov⟩ :=
    hCoverN n hnC hcard B hBloop hBrob hBsem V0 hV0_le
  let Ucov : Finset (V × V) := (Finset.univ : Finset (Fin t)).biUnion Ccov
  have hUcov_reg : IsDigraphRegular Ucov t :=
    isDigraphRegular_biUnion_cycles Ccov hCcov_cyc hCcov_disj
  have hUcov_subB : Ucov ⊆ B := by
    intro a ha
    rw [Finset.mem_biUnion] at ha
    obtain ⟨i, -, hi⟩ := ha
    rcases hCcov_cyc i with ⟨-, hsub, -⟩
    exact hsub hi
  have hUcov_subD : Ucov ⊆ D := fun a ha => hBsubD (hUcov_subB ha)
  let Ds : Finset (V × V) := B \ Ucov
  have hDs_subB : Ds ⊆ B := Finset.sdiff_subset
  have hDs_subD : Ds ⊆ D := fun a ha => hBsubD (hDs_subB ha)
  have hDs_reg : IsDigraphRegular Ds (r - ra - t) :=
    isDigraphRegular_sdiff B Ucov hUcov_subB hBreg hUcov_reg
  have ht_le_r4_nat : t ≤ r - ra := by
    have h1 := dOut_mono hUcov_subB v0
    have h2 := (hUcov_reg v0).1
    have h3 := (hBreg v0).1
    omega
  have hDs_rob : IsRobustOutExpander (ν / 4) τ Ds := by
    have hsmall : (t : ℝ) ≤ ((ν / 2) / 2) * (Fintype.card V : ℝ) := by
      rw [hcardR]
      have h1 : (t : ℝ) ≤ (ν / 32) * (n : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hδ0ν hn_nonneg
        linarith [ht_le, h]
      have h2 : (ν / 32) * (n : ℝ) ≤ ((ν / 2) / 2) * (n : ℝ) := by
        have : ν / 32 ≤ (ν / 2) / 2 := by linarith [hν0]
        exact mul_le_mul_of_nonneg_right this hn_nonneg
      linarith [h1, h2]
    have h := isRobustOutExpander_sdiff B Ucov hUcov_subB (ν / 2) τ hBrob
      (by linarith) t hUcov_reg hsmall
    have hνeq : (ν / 2) / 2 = ν / 4 := by ring
    rw [hνeq] at h
    dsimp [Ds]
    exact h
  have hDs_robA : IsRobustOutExpander (ν / 4) τA Ds :=
    isRobustOutExpander_mono_tau (ν / 4) τ τA Ds hDs_rob hτA hτA1
      (by linarith [hν0, hντA])
  have hDs_loop : IsLooplessDigraph Ds := fun a ha => hloop a (hDs_subD ha)
  have hDs_ge : (α / 2) * (n : ℝ) ≤ ((r - ra - t : ℕ) : ℝ) := by
    have hc1 : (((r - ra) - t : ℕ) : ℝ) = ((r - ra : ℕ) : ℝ) - (t : ℝ) :=
      Nat.cast_sub ht_le_r4_nat
    have hc2 : ((r - ra : ℕ) : ℝ) = (r : ℝ) - (ra : ℝ) := Nat.cast_sub hra_le_r_nat
    have hcast : ((r - ra - t : ℕ) : ℝ) = (r : ℝ) - (ra : ℝ) - (t : ℝ) := by
      rw [hc1, hc2]
    have hra_α : (ra : ℝ) ≤ α * (n : ℝ) / 32 := by
      have h := mul_le_mul_of_nonneg_right hδ0α hn_nonneg
      have h2 : (α / 32) * (n : ℝ) = α * (n : ℝ) / 32 := by ring
      linarith
    have ht_α : (t : ℝ) ≤ α * (n : ℝ) / 32 := by
      have h := mul_le_mul_of_nonneg_right hδ0α hn_nonneg
      have h2 : (α / 32) * (n : ℝ) = α * (n : ℝ) / 32 := by ring
      linarith [ht_le, h]
    have hαterm : (α / 2) * (n : ℝ) = α * (n : ℝ) / 2 := by ring
    have hαn_nonneg : 0 ≤ α * (n : ℝ) := mul_nonneg hα0.le hn_nonneg
    rw [hcast, hαterm]
    linarith [hαr, hra_α, ht_α, hαn_nonneg]
  obtain ⟨k', hk'_ge, hk'_le, Capp, hCapp_cyc, hCapp_disj⟩ :=
    hApproxN n hnP hcard Ds hDs_loop hDs_robA (r - ra - t) hDs_ge hDs_reg
  let rsh : ℕ := r - ra - t
  let m : ℕ := rsh - k
  have hk_le_rsh : k ≤ rsh := by
    have hcast : (rsh : ℝ) = (r : ℝ) - (ra : ℝ) - (t : ℝ) := by
      dsimp [rsh]
      have hc1 : (((r - ra) - t : ℕ) : ℝ) = ((r - ra : ℕ) : ℝ) - (t : ℝ) :=
        Nat.cast_sub ht_le_r4_nat
      have hc2 : ((r - ra : ℕ) : ℝ) = (r : ℝ) - (ra : ℝ) := Nat.cast_sub hra_le_r_nat
      rw [hc1, hc2]
    have hk_le_half : (k : ℝ) ≤ (r : ℝ) / 2 := by
      have hδsmall : δ0 / 4 ≤ 1 / 128 := by linarith [hδ0α, hα1]
      have h1 : δ0 / 4 * (r : ℝ) ≤ (1 / 128) * (r : ℝ) :=
        mul_le_mul_of_nonneg_right hδsmall hr_nonneg
      linarith [hk_le, h1, hr3]
    have hsh_half : (r : ℝ) / 2 ≤ (rsh : ℝ) := by
      rw [hcast]
      have hra_α : (ra : ℝ) ≤ α * (n : ℝ) / 32 := by
        have h := mul_le_mul_of_nonneg_right hδ0α hn_nonneg
        have h2 : (α / 32) * (n : ℝ) = α * (n : ℝ) / 32 := by ring
        linarith
      have ht_α : (t : ℝ) ≤ α * (n : ℝ) / 32 := by
        have h := mul_le_mul_of_nonneg_right hδ0α hn_nonneg
        have h2 : (α / 32) * (n : ℝ) = α * (n : ℝ) / 32 := by ring
        linarith [ht_le, h]
      have hαn_nonneg : 0 ≤ α * (n : ℝ) := mul_nonneg hα0.le hn_nonneg
      linarith [hαr, hra_α, ht_α, hαn_nonneg, hr_nonneg]
    have hreal : (k : ℝ) ≤ (rsh : ℝ) := le_trans hk_le_half hsh_half
    exact_mod_cast hreal
  have hm_le_k' : m ≤ k' := by
    have hcast_m : (m : ℝ) = (rsh : ℝ) - (k : ℝ) := by
      dsimp [m]
      exact Nat.cast_sub hk_le_rsh
    have hrsh_le_r : (rsh : ℝ) ≤ (r : ℝ) := by
      have hnat : rsh ≤ r := by dsimp [rsh]; omega
      exact_mod_cast hnat
    have hη_nonneg : (0 : ℝ) ≤ δ0 / 4 := by linarith
    have h1 : (rsh : ℝ) - (k : ℝ) ≤ (rsh : ℝ) - δ0 / 4 * (r : ℝ) := by linarith [hk_ge]
    have h2 : (rsh : ℝ) - δ0 / 4 * (r : ℝ) ≤ (rsh : ℝ) - δ0 / 4 * (rsh : ℝ) := by
      have hmul : δ0 / 4 * (rsh : ℝ) ≤ δ0 / 4 * (r : ℝ) :=
        mul_le_mul_of_nonneg_left hrsh_le_r hη_nonneg
      linarith
    have h3 : (rsh : ℝ) - δ0 / 4 * (rsh : ℝ) = (1 - δ0 / 4) * (rsh : ℝ) := by ring
    have h4 : (1 - δ0 / 4) * (rsh : ℝ) ≤ (k' : ℝ) := by simpa using hk'_ge
    have hreal : (m : ℝ) ≤ (k' : ℝ) := by linarith
    exact_mod_cast hreal
  have hrsh_sub_m : rsh - m = k := by
    dsimp [m]; omega
  let Csel : Fin m → Finset (V × V) := fun i => Capp (finCastLEFun hm_le_k' i)
  have hCsel_cyc : ∀ i, IsDirHamiltonCycle Ds (Csel i) := fun i => hCapp_cyc _
  have hCsel_disj : ∀ i j, i ≠ j → Disjoint (Csel i) (Csel j) := by
    intro i j hij
    exact hCapp_disj _ _ (by intro h; apply hij; exact finCastLEFun_injective hm_le_k' h)
  let Usel : Finset (V × V) := (Finset.univ : Finset (Fin m)).biUnion Csel
  have hUsel_reg : IsDigraphRegular Usel m :=
    isDigraphRegular_biUnion_cycles Csel hCsel_cyc hCsel_disj
  have hUsel_subDs : Usel ⊆ Ds := by
    intro a ha
    rw [Finset.mem_biUnion] at ha
    obtain ⟨i, -, hi⟩ := ha
    rcases hCsel_cyc i with ⟨-, hsub, -⟩
    exact hsub hi
  let H : Finset (V × V) := Ds \ Usel
  have hH_subDs : H ⊆ Ds := Finset.sdiff_subset
  have hH_subD : H ⊆ D := fun a ha => hDs_subD (hH_subDs ha)
  have hH_reg : IsDigraphRegular H k := by
    have h := isDigraphRegular_sdiff Ds Usel hUsel_subDs hDs_reg hUsel_reg
    dsimp [H]
    rw [← hrsh_sub_m]
    exact h
  have hH_disj_A : Disjoint H A := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro a ha
    rw [Finset.mem_inter] at ha
    have haB : a ∈ D \ A := hDs_subB (hH_subDs ha.1)
    exact (Finset.mem_sdiff.mp haB).2 ha.2
  have hH_noV0 : ∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H := by
    intro u v hu hv hHuv
    have hBuv : (u, v) ∈ B := hDs_subB (hH_subDs hHuv)
    obtain ⟨i, hi⟩ := hCcov_cov u v hu hv hBuv
    have hmemUcov : (u, v) ∈ Ucov := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
    have hDsuv : (u, v) ∈ B \ Ucov := hH_subDs hHuv
    exact (Finset.mem_sdiff.mp hDsuv).2 hmemUcov
  have hAH_decomp : HasDirHamiltonDecomposition (A ∪ H) (ra + k) :=
    hAbsH H hH_subD hH_disj_A hH_reg hH_noV0
  have hUcov_decomp : HasDirHamiltonDecomposition Ucov t :=
    hasDirHamiltonDecomposition_of_biUnion_cycles Ccov hCcov_cyc hCcov_disj
  have hUsel_decomp : HasDirHamiltonDecomposition Usel m :=
    hasDirHamiltonDecomposition_of_biUnion_cycles Csel hCsel_cyc hCsel_disj
  have hDisj_AH_Usel : Disjoint (A ∪ H) Usel := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro a ha
    rw [Finset.mem_inter, Finset.mem_union] at ha
    rcases ha.1 with hA | hH
    · have haB : a ∈ D \ A := hDs_subB (hUsel_subDs ha.2)
      exact (Finset.mem_sdiff.mp haB).2 hA
    · have hH' : a ∈ Ds \ Usel := hH
      exact (Finset.mem_sdiff.mp hH').2 ha.2
  have hDisj_prev_Ucov : Disjoint ((A ∪ H) ∪ Usel) Ucov := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro a ha
    rw [Finset.mem_inter, Finset.mem_union] at ha
    rcases ha.1 with hAH | hUsel
    · rw [Finset.mem_union] at hAH
      rcases hAH with hA | hH
      · have haB : a ∈ D \ A := hUcov_subB ha.2
        exact (Finset.mem_sdiff.mp haB).2 hA
      · have haDs : a ∈ B \ Ucov := hH_subDs hH
        exact (Finset.mem_sdiff.mp haDs).2 ha.2
    · have haDs : a ∈ B \ Ucov := hUsel_subDs hUsel
      exact (Finset.mem_sdiff.mp haDs).2 ha.2
  have h1 : HasDirHamiltonDecomposition ((A ∪ H) ∪ Usel) ((ra + k) + m) :=
    hasDirHamiltonDecomposition_union (D1 := A ∪ H) (D2 := Usel)
      (r1 := ra + k) (r2 := m) hDisj_AH_Usel hAH_decomp hUsel_decomp
  have h2 : HasDirHamiltonDecomposition (((A ∪ H) ∪ Usel) ∪ Ucov) (((ra + k) + m) + t) :=
    hasDirHamiltonDecomposition_union (D1 := (A ∪ H) ∪ Usel) (D2 := Ucov)
      (r1 := (ra + k) + m) (r2 := t)
      hDisj_prev_Ucov h1 hUcov_decomp
  have hB_eq : B = Ucov ∪ Ds := (Finset.union_sdiff_of_subset hUcov_subB).symm
  have hDs_eq : Ds = Usel ∪ H := (Finset.union_sdiff_of_subset hUsel_subDs).symm
  have hD_eq : D = A ∪ B := (Finset.union_sdiff_of_subset hAD).symm
  have hfinal_eq : ((A ∪ H) ∪ Usel) ∪ Ucov = D := by
    rw [hD_eq, hB_eq, hDs_eq]
    ac_rfl
  have hcount : ((ra + k) + m) + t = r := by
    dsimp [rsh, m] at *
    omega
  rw [hcount] at h2
  rwa [hfinal_eq] at h2

end MainProof

theorem directed_ko : DirectedKOStatement :=
  directed_ko_of_children
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.approx_ko
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.cover_edges
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.robust_absorber

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Main
