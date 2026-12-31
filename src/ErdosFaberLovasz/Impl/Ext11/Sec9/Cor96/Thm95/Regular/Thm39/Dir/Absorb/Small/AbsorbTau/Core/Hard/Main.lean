import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreSplitAux
import ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreSplitAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux

private lemma dOut_union_disjoint {V : Type} [Fintype V] [DecidableEq V]
    {A B : Finset (V × V)} (hAB : Disjoint A B) (v : V) :
    dOut (A ∪ B) v = dOut A v + dOut B v := by
  unfold dOut
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hAB

private lemma dIn_union_disjoint {V : Type} [Fintype V] [DecidableEq V]
    {A B : Finset (V × V)} (hAB : Disjoint A B) (v : V) :
    dIn (A ∪ B) v = dIn A v + dIn B v := by
  unfold dIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hAB

private lemma isDirHamiltonCycle_mono {V : Type} [Fintype V] [DecidableEq V]
    {G1 G2 C : Finset (V × V)} (hsub : G1 ⊆ G2) (hC : IsDirHamiltonCycle G1 C) :
    IsDirHamiltonCycle G2 C := by
  rcases hC with ⟨hn, hCsub, f, hf⟩
  exact ⟨hn, Finset.Subset.trans hCsub hsub, f, hf⟩

private lemma hasDirHamiltonDecomposition_union {V : Type} [Fintype V] [DecidableEq V]
    {G1 G2 : Finset (V × V)} {r1 r2 : ℕ}
    (hdisj : Disjoint G1 G2)
    (h1 : HasDirHamiltonDecomposition G1 r1)
    (h2 : HasDirHamiltonDecomposition G2 r2) :
    HasDirHamiltonDecomposition (G1 ∪ G2) (r1 + r2) := by
  rcases h1 with ⟨C1, hC1_cyc, hC1_disj, hC1_union⟩
  rcases h2 with ⟨C2, hC2_cyc, hC2_disj, hC2_union⟩
  let C : Fin (r1 + r2) → Finset (V × V) := fun i =>
    if h : i.1 < r1 then C1 ⟨i.1, h⟩ else C2 ⟨i.1 - r1, by omega⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i
    dsimp only [C]
    split_ifs with h
    · exact isDirHamiltonCycle_mono Finset.subset_union_left (hC1_cyc ⟨i.1, h⟩)
    · exact isDirHamiltonCycle_mono Finset.subset_union_right (hC2_cyc ⟨i.1 - r1, by omega⟩)
  · intro i j hij
    dsimp only [C]
    by_cases hi : i.1 < r1 <;> by_cases hj : j.1 < r1
    · rw [dif_pos hi, dif_pos hj]
      refine hC1_disj ⟨i.1, hi⟩ ⟨j.1, hj⟩ ?_
      intro heq
      have hval : i.1 = j.1 := congrArg (Fin.val : Fin r1 → ℕ) heq
      exact hij (Fin.ext hval)
    · rw [dif_pos hi, dif_neg hj]
      have hCi : C1 ⟨i.1, hi⟩ ⊆ G1 := (hC1_cyc ⟨i.1, hi⟩).2.1
      have hCj : C2 ⟨j.1 - r1, by omega⟩ ⊆ G2 := (hC2_cyc ⟨j.1 - r1, by omega⟩).2.1
      exact Disjoint.mono hCi hCj hdisj
    · rw [dif_neg hi, dif_pos hj]
      have hCi : C2 ⟨i.1 - r1, by omega⟩ ⊆ G2 := (hC2_cyc ⟨i.1 - r1, by omega⟩).2.1
      have hCj : C1 ⟨j.1, hj⟩ ⊆ G1 := (hC1_cyc ⟨j.1, hj⟩).2.1
      exact Disjoint.mono hCi hCj hdisj.symm
    · rw [dif_neg hi, dif_neg hj]
      refine hC2_disj ⟨i.1 - r1, by omega⟩ ⟨j.1 - r1, by omega⟩ ?_
      intro heq
      have hval : i.1 - r1 = j.1 - r1 := congrArg (Fin.val : Fin r2 → ℕ) heq
      exact hij (Fin.ext (by omega))
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      dsimp only [C] at hi
      split_ifs at hi with h
      · exact Or.inl ((hC1_cyc ⟨i.1, h⟩).2.1 hi)
      · exact Or.inr ((hC2_cyc ⟨i.1 - r1, by omega⟩).2.1 hi)
    · rintro (hx | hx)
      · rw [← hC1_union] at hx
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨i1, hi1⟩
        refine ⟨⟨i1.1, by omega⟩, ?_⟩
        dsimp only [C]
        rw [dif_pos i1.2]
        exact hi1
      · rw [← hC2_union] at hx
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨i2, hi2⟩
        refine ⟨⟨r1 + i2.1, by omega⟩, ?_⟩
        dsimp only [C]
        have hnot : ¬ (r1 + i2.1 < r1) := by omega
        rw [dif_neg hnot]
        have hidx : (⟨r1 + i2.1 - r1, by omega⟩ : Fin r2) = i2 := by
          apply Fin.ext
          dsimp only
          omega
        rwa [hidx]

theorem blowup_absorber_core_hard : BlowupAbsorberCoreHardStatement := by
  intro α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ0 hδ1 d hd0 hd1
  obtain ⟨L0_c, hL0_c7, ε0_c, hε0_c0, hε0_c1, hε0_cδ, hChord⟩ :=
    Chord.hard_chord α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ0 hδ1 d hd0 hd1
  obtain ⟨L0_y, hL0_y7, ε0_y, hε0_y0, hε0_y1, hε0_yδ, hCycle⟩ :=
    Cycle.hard_cycle α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ0 hδ1 d hd0 hd1
  refine ⟨max L0_c L0_y, le_trans hL0_c7 (le_max_left _ _),
    min ε0_c ε0_y, lt_min hε0_c0 hε0_y0, lt_of_le_of_lt (min_le_left _ _) hε0_c1,
    le_trans (min_le_left _ _) hε0_cδ, ?_⟩
  intro L1 hL1
  obtain ⟨η, hη0, hηδ, n0_y, hn0_y3, hCycleL1⟩ :=
    hCycle L1 (le_trans (le_max_right _ _) hL1)
  obtain ⟨γ, hγ0, hγδ, n0_c, hn0_c3, hChordL1⟩ :=
    hChord L1 (le_trans (le_max_left _ _) hL1) η hη0 hηδ
  refine ⟨γ, hγ0, hγδ, max n0_c n0_y, le_trans hn0_c3 (le_max_left _ _), ?_⟩
  intro n hn V _ _ hcard D hDloop hDexp r hrα hDreg ε hε0 hεle
    V0 L m Vc R hL0 hLL1 hSetup h4Lm hrHard
  have hεc : ε ≤ ε0_c := le_trans hεle (min_le_left _ _)
  have hεy : ε ≤ ε0_y := le_trans hεle (min_le_right _ _)
  have hL0c : L0_c ≤ L := le_trans (le_max_left _ _) hL0
  have hL0y : L0_y ≤ L := le_trans (le_max_right _ _) hL0
  obtain ⟨CA, rCA, d1, hCA_sub, hd1_pos, hd1_le, hrCA_le, hCA_bireg, hCA_abs⟩ :=
    hChordL1 n (le_trans (le_max_left _ _) hn) hcard D hDloop hDexp r hrα hDreg
      ε hε0 hεc V0 L m Vc R hL0c hLL1 hSetup h4Lm hrHard
  obtain ⟨PCA, rPCA, hPCA_sub, hPCA_disj, hPCA_bireg, hdeg_le, hPCA_abs⟩ :=
    hCycleL1 n (le_trans (le_max_right _ _) hn) hcard D hDloop hDexp r hrα hDreg
      ε hε0 hεy V0 L m Vc R hL0y hLL1 hSetup h4Lm hrHard
      CA rCA d1 hCA_sub hd1_pos hd1_le hrCA_le hCA_bireg
  refine ⟨CA ∪ PCA, rCA + rPCA, Finset.union_subset hCA_sub hPCA_sub, ?_, ?_, ?_⟩
  · intro v
    have hdisjCA : Disjoint CA PCA := hPCA_disj.symm
    rw [dOut_union_disjoint hdisjCA v, dIn_union_disjoint hdisjCA v]
    by_cases hv : v ∈ V0
    · have h1 := hCA_bireg.2 v hv
      have h2 := hPCA_bireg.2 v hv
      omega
    · have h1 := hCA_bireg.1 v hv
      have h2 := hPCA_bireg.1 v hv
      omega
  · push_cast
    linarith
  · intro k hk1 hkγ H hH_sub hH_disj hH_reg hH_noV0
    have hH_disj_CA : Disjoint H CA := (Finset.disjoint_union_right.mp hH_disj).1
    have hH_disj_PCA : Disjoint H PCA := (Finset.disjoint_union_right.mp hH_disj).2
    obtain ⟨H1, hH1_sub, hH1_cyc, hDecomp1⟩ :=
      hCA_abs k hk1 hkγ H hH_sub hH_disj_CA hH_reg hH_noV0
    have hDecomp2 : HasDirHamiltonDecomposition (PCA ∪ H1) (rPCA + d1) :=
      hPCA_abs H1 hH1_sub hH1_cyc
    have hdisj_parts : Disjoint ((CA \ H1) ∪ H) (PCA ∪ H1) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨Disjoint.mono_left Finset.sdiff_subset hPCA_disj.symm,
              disjoint_sdiff_self_left⟩,
             ⟨hH_disj_PCA, Disjoint.mono_right hH1_sub hH_disj_CA⟩⟩
    have hunion : ((CA \ H1) ∪ H) ∪ (PCA ∪ H1) = (CA ∪ PCA) ∪ H := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ((⟨hx, _⟩ | hx) | (hx | hx))
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl (hH1_sub hx))
      · rintro ((hx | hx) | hx)
        · by_cases hx1 : x ∈ H1
          · exact Or.inr (Or.inr hx1)
          · exact Or.inl (Or.inl ⟨hx, hx1⟩)
        · exact Or.inr (Or.inl hx)
        · exact Or.inl (Or.inr hx)
    have hdeg_eq : (rCA - d1 + k) + (rPCA + d1) = rCA + rPCA + k := by omega
    rw [← hunion, ← hdeg_eq]
    exact hasDirHamiltonDecomposition_union hdisj_parts hDecomp1 hDecomp2

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard
