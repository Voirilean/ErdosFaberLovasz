import Mathlib
import ErdosFaberLovasz.Specs.SecFiveFinPrepRefineCoreSplit
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.Main
import ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.RightShift

/-!
# Helper lemmas for the Sections 5.1--5.2 analytic core (`AsmAnalytic`)

Elementary monotonicity lemmas for `ε`-regularity and robust outexpansion,
cluster disjointness for `EqualPartition`, and the identification of `dOut` /
`dIn` of a digraph on `Fin k` with the corresponding support filter cardinal.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmAnalytic.Helpers

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `ε`-regularity is monotone in the error parameter `ε`. -/
lemma isEpsRegular_mono {ε ε' : ℝ} (h : ε ≤ ε') {D : Finset (V × V)} {A B : Finset V}
    (hreg : IsEpsRegular ε D A B) : IsEpsRegular ε' D A B := by
  intro X Y hXA hYB hXsz hYsz
  have hX' : ε * (A.card : ℝ) ≤ (X.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) hXsz
  have hY' : ε * (B.card : ℝ) ≤ (Y.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) hYsz
  exact le_trans (hreg X Y hXA hYB hX' hY') h

/-- Robust outexpansion is monotone: decreasing the expansion parameter `ν` and
increasing the robustness parameter `τ` (while staying below `1`) preserves the
expander property. -/
lemma isRobustOutExpander_mono {ν ν' τ τ' : ℝ} {G : Finset (V × V)}
    (hν : ν' ≤ ν) (hτ : τ ≤ τ') (hτ'1 : τ' < 1)
    (h : IsRobustOutExpander ν τ G) : IsRobustOutExpander ν' τ' G := by
  rcases h with ⟨hντ, _, hS⟩
  have hν'τ' : ν' ≤ τ' := le_trans hν (le_trans hντ hτ)
  refine ⟨hν'τ', hτ'1, ?_⟩
  intro S hS1 hS2
  have hS1' : τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg _)) hS1
  have hS2' : (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) := by
    have hle : 1 - τ' ≤ 1 - τ := by linarith
    exact le_trans hS2 (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
  have hres := hS S hS1' hS2'
  have hsub : robustOutNbrs ν G S ⊆ robustOutNbrs ν' G S := by
    intro x hx
    simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact le_trans (mul_le_mul_of_nonneg_right hν (Nat.cast_nonneg _)) hx
  have hcard : (robustOutNbrs ν G S).card ≤ (robustOutNbrs ν' G S).card :=
    Finset.card_le_card hsub
  have hcardR : ((robustOutNbrs ν G S).card : ℝ) ≤ ((robustOutNbrs ν' G S).card : ℝ) := by
    exact_mod_cast hcard
  have hle : ν' * (Fintype.card V : ℝ) ≤ ν * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right hν (Nat.cast_nonneg _)
  linarith

/-- The clusters of an `EqualPartition` are pairwise disjoint. -/
lemma cl_disjoint {L m : ℕ} (P : EqualPartition V L m) :
    ∀ i j : Fin L, i ≠ j → Disjoint (P.cl i) (P.cl j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro v hvi hvj
  simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
  exact hij (Option.some.inj (hvi.symm.trans hvj))

/-- The out-degree of `j` in a digraph on `Fin k` is the cardinality of its
out-support filter. -/
lemma dOut_eq_filter {k : ℕ} (R : Finset (Fin k × Fin k)) (j : Fin k) :
    dOut R j = (Finset.univ.filter (fun j' : Fin k => (j, j') ∈ R)).card := by
  unfold dOut
  refine Finset.card_bij (fun a _ => a.2) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← ha.2]
    exact ha.1
  · intro a1 ha1 a2 ha2 heq
    rw [Finset.mem_filter] at ha1 ha2
    exact Prod.ext (ha1.2.trans ha2.2.symm) heq
  · intro j' hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨(j, j'), by simp [hj], rfl⟩

/-- The in-degree of `j` in a digraph on `Fin k` is the cardinality of its
in-support filter. -/
lemma dIn_eq_filter {k : ℕ} (R : Finset (Fin k × Fin k)) (j : Fin k) :
    dIn R j = (Finset.univ.filter (fun j' : Fin k => (j', j) ∈ R)).card := by
  unfold dIn
  refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← ha.2]
    exact ha.1
  · intro a1 ha1 a2 ha2 heq
    rw [Finset.mem_filter] at ha1 ha2
    exact Prod.ext heq (ha1.2.trans ha2.2.symm)
  · intro j' hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨(j', j), by simp [hj], rfl⟩

end Helpers

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmAnalytic.Helpers
