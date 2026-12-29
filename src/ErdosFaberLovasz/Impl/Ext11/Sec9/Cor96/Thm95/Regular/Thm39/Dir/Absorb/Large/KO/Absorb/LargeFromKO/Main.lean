import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39AbsorbAux
import ErdosFaberLovasz.Specs.Thm39AbsorbLargeAux
import ErdosFaberLovasz.Specs.Thm39AbsorbKOAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.Sub.Main

/-!
# Linear-degree robust absorber from `DirectedKOStatement`

Proves `LargeFromKOStatement : DirectedKOStatement → LargeDegreeRobustAbsorberStatement`
using the already-completed `RegExpanderSubdigraphStatement`
(`EXT11_S9_C96_T95_REG_T39_DIR_ABSORB_LARGE_SUB`).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.LargeFromKO

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbLargeAux
open ErdosFaberLovasz.Specs.Thm39AbsorbKOAux

private lemma isRobustOutExpander_mono_subset_tau {V : Type} [Fintype V] [DecidableEq V]
    {ν τ τ' : ℝ} {A B : Finset (V × V)}
    (hA : IsRobustOutExpander ν τ A) (hAB : A ⊆ B) (hτ : τ ≤ τ') (hτ' : τ' < 1) :
    IsRobustOutExpander ν τ' B := by
  refine ⟨le_trans hA.1 hτ, hτ', fun S hlo hhi => ?_⟩
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hS : (S.card : ℝ) + ν * (Fintype.card V : ℝ) ≤ ((robustOutNbrs ν A S).card : ℝ) :=
    hA.2.2 S
      (le_trans (mul_le_mul_of_nonneg_right hτ hn) hlo)
      (le_trans hhi (mul_le_mul_of_nonneg_right (by linarith) hn))
  have hsub : robustOutNbrs ν A S ⊆ robustOutNbrs ν B S := by
    intro x hx
    simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hin : inNbrs A x ∩ S ⊆ inNbrs B x ∩ S := by
      intro u hu
      simp only [Finset.mem_inter, inNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨hAB hu.1, hu.2⟩
    exact le_trans hx (by exact_mod_cast Finset.card_le_card hin)
  exact le_trans hS (by exact_mod_cast Finset.card_le_card hsub)

private lemma isDigraphRegular_union {V : Type} [Fintype V] [DecidableEq V]
    {A H : Finset (V × V)} {ra k : ℕ}
    (hdisj : Disjoint A H) (hA : IsDigraphRegular A ra) (hH : IsDigraphRegular H k) :
    IsDigraphRegular (A ∪ H) (ra + k) := by
  intro v
  constructor
  · unfold dOut
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
    exact congrArg₂ (· + ·) (hA v).1 (hH v).1
  · unfold dIn
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
    exact congrArg₂ (· + ·) (hA v).2 (hH v).2

theorem large_from_ko : LargeFromKOStatement := by
  intro hKO α hα0 hα1
  let τ : ℝ := α / 2
  have hτ0 : 0 < τ := by dsimp only [τ]; linarith
  have hτ1 : τ < 1 := by dsimp only [τ]; linarith
  refine ⟨τ, hτ0, hτ1, ?_⟩
  intro ν hν0 hντ δ0 hδ00 hδ01 γ _hγ0 _hγδ0
  let δ' : ℝ := min δ0 (α / 2)
  have hδ'0 : 0 < δ' := lt_min hδ00 (by linarith)
  have hδ'1 : δ' < 1 := lt_of_le_of_lt (min_le_left _ _) hδ01
  have hδ'_le_δ0 : δ' ≤ δ0 := min_le_left _ _
  have hδ'_le_half : δ' ≤ α / 2 := min_le_right _ _
  have hα'0 : 0 < δ' / 2 := by linarith
  have hα'1 : δ' / 2 < 1 := by linarith
  obtain ⟨τ_ko, hτko0, hτko1, hKO_τ⟩ := hKO (δ' / 2) hα'0 hα'1
  let τ' : ℝ := min τ τ_ko
  have hτ'0 : 0 < τ' := lt_min hτ0 hτko0
  have hτ'_le_τ : τ' ≤ τ := min_le_left _ _
  have hτ'_le_ko : τ' ≤ τ_ko := min_le_right _ _
  obtain ⟨ν', hν'0, hν'τ', n0_sub, hn0sub3, hsub_n⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.Sub.reg_expander_subdigraph
      α hα0 hα1 ν τ hν0 hντ le_rfl δ' hδ'0 hδ'1 τ' hτ'0 hτ'_le_τ
  obtain ⟨n0_ko, hn0ko3, hko_n⟩ := hKO_τ ν' hν'0 (le_trans hν'τ' hτ'_le_ko)
  refine ⟨max n0_sub n0_ko, le_trans hn0sub3 (le_max_left _ _), ?_⟩
  intro n hn V _ _ hcard D hloop hexp r hr hreg k _hk1 _hkγ _hkδ0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 3 ≤ n := le_trans (le_trans hn0sub3 (le_max_left _ _)) hn
    exact_mod_cast (by omega : 0 < n)
  have hδ'_lt_r : δ' * (n : ℝ) < (r : ℝ) := by
    have h1 : δ' * (n : ℝ) ≤ (α / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hδ'_le_half (le_of_lt hn_pos)
    have h2 : (α / 2) * (n : ℝ) < α * (n : ℝ) := by nlinarith
    linarith
  obtain ⟨A, ra, hAD, hAreg, hra_lo, hra_hi, hAexp⟩ :=
    hsub_n n (le_trans (le_max_left _ _) hn) hcard D hloop hexp r hr hδ'_lt_r hreg
  refine ⟨A, ra, ∅, hAD, hAreg, ?_, ?_, ?_⟩
  · exact le_trans hra_hi (mul_le_mul_of_nonneg_right hδ'_le_δ0 (le_of_lt hn_pos))
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · intro H hHD hdisjHA hHreg _hV0
    have hAH_loop : IsLooplessDigraph (A ∪ H) := fun a ha => by
      rcases Finset.mem_union.mp ha with haA | haH
      · exact hloop a (hAD haA)
      · exact hloop a (hHD haH)
    have hAH_exp : IsRobustOutExpander ν' τ_ko (A ∪ H) :=
      isRobustOutExpander_mono_subset_tau hAexp Finset.subset_union_left hτ'_le_ko hτko1
    have hAH_reg : IsDigraphRegular (A ∪ H) (ra + k) :=
      isDigraphRegular_union hdisjHA.symm hAreg hHreg
    have hdeg_lo : (δ' / 2) * (n : ℝ) ≤ ((ra + k : ℕ) : ℝ) := by
      push_cast
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    exact hko_n n (le_trans (le_max_right _ _) hn) hcard (A ∪ H) hAH_loop hAH_exp
      (ra + k) hdeg_lo hAH_reg

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.LargeFromKO
