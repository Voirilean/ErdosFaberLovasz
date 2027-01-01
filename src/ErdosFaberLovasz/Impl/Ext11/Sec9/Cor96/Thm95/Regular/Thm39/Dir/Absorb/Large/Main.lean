import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39AbsorbAux
import ErdosFaberLovasz.Specs.Thm39AbsorbLargeAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.Sub.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large

open Finset
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbLargeAux

private lemma isRobustOutExpander_mono_sub {V : Type} [Fintype V] [DecidableEq V]
    {ν τ : ℝ} {A B : Finset (V × V)} (hAB : A ⊆ B)
    (hA : IsRobustOutExpander ν τ A) : IsRobustOutExpander ν τ B := by
  refine ⟨hA.1, hA.2.1, fun S hlo hhi => ?_⟩
  have hsub : robustOutNbrs ν A S ⊆ robustOutNbrs ν B S := by
    classical
    intro x hx
    simp only [robustOutNbrs, mem_filter, mem_univ, true_and] at hx ⊢
    refine le_trans hx (Nat.cast_le.mpr (card_le_card ?_))
    intro u hu
    simp only [mem_inter, inNbrs, mem_filter, mem_univ, true_and] at hu ⊢
    exact ⟨hAB hu.1, hu.2⟩
  exact le_trans (hA.2.2 S hlo hhi) (Nat.cast_le.mpr (card_le_card hsub))

private lemma isRobustOutExpander_mono_tau {V : Type} [Fintype V] [DecidableEq V]
    {ν τ τ' : ℝ} {D : Finset (V × V)}
    (hD : IsRobustOutExpander ν τ D) (hτ : τ ≤ τ') (hτ'1 : τ' < 1) :
    IsRobustOutExpander ν τ' D := by
  refine ⟨le_trans hD.1 hτ, hτ'1, fun S hlo hhi => ?_⟩
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hlo' : τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hτ hn) hlo
  have hhi' : (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) :=
    le_trans hhi (mul_le_mul_of_nonneg_right (by linarith) hn)
  exact hD.2.2 S hlo' hhi'

private lemma isDigraphRegular_union {V : Type} [Fintype V] [DecidableEq V]
    {A H : Finset (V × V)} {ra k : ℕ}
    (hdisj : Disjoint H A) (hA : IsDigraphRegular A ra) (hH : IsDigraphRegular H k) :
    IsDigraphRegular (A ∪ H) (ra + k) := by
  intro v
  have hdisj' : Disjoint A H := hdisj.symm
  constructor
  · unfold dOut
    rw [filter_union, card_union_of_disjoint (hdisj'.mono (filter_subset _ _) (filter_subset _ _))]
    exact congrArg₂ (· + ·) (hA v).1 (hH v).1
  · unfold dIn
    rw [filter_union, card_union_of_disjoint (hdisj'.mono (filter_subset _ _) (filter_subset _ _))]
    exact congrArg₂ (· + ·) (hA v).2 (hH v).2

private lemma isLooplessDigraph_union {V : Type} [Fintype V] [DecidableEq V]
    {D A H : Finset (V × V)} (hAD : A ⊆ D) (hHD : H ⊆ D) (hD : IsLooplessDigraph D) :
    IsLooplessDigraph (A ∪ H) := by
  intro a ha
  rcases mem_union.mp ha with h | h
  · exact hD a (hAD h)
  · exact hD a (hHD h)

theorem large_robust_absorber : LargeDegreeRobustAbsorberStatement := by
  intro α hα0 hα1
  refine ⟨α / 2, by linarith, by linarith, ?_⟩
  intro ν hν0 hντ δ0 hδ0 hδ1 γ _hγ0 _hγδ
  obtain ⟨τKO, hτKO_0, hτKO_1, hKO⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.directed_ko
      (δ0 / 2) (by linarith) (by linarith)
  set τ' : ℝ := min (α / 2) τKO
  have hτ'_0 : 0 < τ' := lt_min (by linarith) hτKO_0
  have hτ'_le : τ' ≤ α / 2 := min_le_left _ _
  obtain ⟨ν', hν'_0, hν'_le, n0sub, hn0sub_3, hsub⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.Sub.reg_expander_subdigraph
      α hα0 hα1 ν (α / 2) hν0 hντ le_rfl δ0 hδ0 hδ1 τ' hτ'_0 hτ'_le
  obtain ⟨n0KO, _hn0KO_3, hKOn⟩ := hKO ν' hν'_0 (le_trans hν'_le (min_le_right _ _))
  refine ⟨max n0sub n0KO, le_trans hn0sub_3 (le_max_left _ _), ?_⟩
  intro n hn V _ _ hcard D hloop hD r hr hreg k hk1 _hkγ _hkδ
  by_cases hrle : (r : ℝ) ≤ δ0 * (n : ℝ)
  · refine ⟨D, r, ∅, Subset.rfl, hreg, hrle, by simp; positivity, ?_⟩
    intro H hHD hdisj hHreg _
    have hHempty : H = ∅ := by
      ext a
      simp only [not_mem_empty, iff_false]
      intro ha
      exact Finset.disjoint_left.mp hdisj ha (hHD ha)
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hne
    have h0 : dOut H v = 0 := by simp [dOut, hHempty]
    have hk0 : dOut H v = k := (hHreg v).1
    omega
  · push_neg at hrle
    obtain ⟨A, ra, hAD, hAreg, hra_lo, hra_hi, hAexp⟩ :=
      hsub n (le_trans (le_max_left _ _) hn) hcard D hloop hD r hr hrle hreg
    refine ⟨A, ra, ∅, hAD, hAreg, hra_hi, by simp; positivity, ?_⟩
    intro H hHD hdisj hHreg _
    have hAH_loop : IsLooplessDigraph (A ∪ H) := isLooplessDigraph_union hAD hHD hloop
    have hAH_exp : IsRobustOutExpander ν' τKO (A ∪ H) :=
      isRobustOutExpander_mono_tau
        (isRobustOutExpander_mono_sub subset_union_left hAexp)
        (min_le_right _ _) hτKO_1
    have hAH_reg : IsDigraphRegular (A ∪ H) (ra + k) :=
      isDigraphRegular_union hdisj hAreg hHreg
    have hAH_deg : (δ0 / 2) * (n : ℝ) ≤ ((ra + k : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hKOn n (le_trans (le_max_right _ _) hn) hcard (A ∪ H) hAH_loop hAH_exp
      (ra + k) hAH_deg hAH_reg

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large
