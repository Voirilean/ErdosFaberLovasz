import Mathlib
import ErdosFaberLovasz.Specs.Cor96Aux
import ErdosFaberLovasz.Specs.Thm95Aux
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Hakimi's Multigraphic Degree-Sequence Theorem (`EXT11_S9_C96_T95_HAK`)

Proves `ErdosFaberLovasz.Specs.Thm95Aux.HakimiStatement` by induction on half the
degree sum `k` (where `∑ v, d v = 2 * k` and `∀ v, d v ≤ k`), pairing a maximum-degree
vertex `w` with a maximum-degree vertex `u ≠ w` at each step.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Hakimi.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Thm95Aux

private lemma multiDeg_zero {V : Type} [DecidableEq V] (v : V) :
    multiDeg (0 : Multiset (Finset V)) v = 0 := by
  simp [multiDeg]

private lemma multiDeg_cons {V : Type} [DecidableEq V]
    (e : Finset V) (A : Multiset (Finset V)) (v : V) :
    multiDeg (e ::ₘ A) v = (if v ∈ e then 1 else 0) + multiDeg A v := by
  unfold multiDeg
  by_cases hv : v ∈ e
  · rw [Multiset.filter_cons_of_pos A hv]
    simp [hv, Nat.add_comm]
  · rw [Multiset.filter_cons_of_neg A hv]
    simp [hv]

private lemma hakimi_aux {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (k : ℕ) (d : V → ℕ),
      ∑ v : V, d v = 2 * k →
      (∀ v : V, d v ≤ k) →
      ∃ A : Multiset (Finset V), (∀ e ∈ A, e.card = 2) ∧
        ∀ v : V, multiDeg A v = d v
  | 0, d, hsum, _ => by
      refine ⟨0, by simp, fun v => ?_⟩
      rw [multiDeg_zero]
      have hzero : ∀ x : V, d x = 0 := by
        simpa using hsum
      exact (hzero v).symm
  | k + 1, d, hsum, hle => by
      have huniv_ne : (Finset.univ : Finset V).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.sum_empty] at hsum
        omega
      obtain ⟨w, _, hw_max⟩ := Finset.exists_max_image Finset.univ d huniv_ne
      have hw_pos : 0 < d w := by
        by_contra h
        have hdw0 : d w = 0 := by omega
        have hall0 : ∀ x ∈ (Finset.univ : Finset V), d x = 0 := fun x hx => by
          have := hw_max x hx
          omega
        rw [Finset.sum_eq_zero hall0] at hsum
        omega
      have herase_ne : (Finset.univ.erase w).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hsplit := Finset.add_sum_erase Finset.univ d (Finset.mem_univ w)
        rw [h, Finset.sum_empty, add_zero] at hsplit
        have hdw := hle w
        omega
      obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image (Finset.univ.erase w) d herase_ne
      have huw : u ≠ w := (Finset.mem_erase.mp hu_mem).1
      have hwu : w ≠ u := huw.symm
      have hu_pos : 0 < d u := by
        by_contra h
        have hdu0 : d u = 0 := by omega
        have hall0 : ∀ x ∈ Finset.univ.erase w, d x = 0 := fun x hx => by
          have := hu_max x hx
          omega
        have hsplit := Finset.add_sum_erase Finset.univ d (Finset.mem_univ w)
        rw [Finset.sum_eq_zero hall0, add_zero] at hsplit
        have hdw := hle w
        omega
      let d' : V → ℕ := fun v => if v = w ∨ v = u then d v - 1 else d v
      have hsum' : ∑ v : V, d' v = 2 * k := by
        have hsplit1 : ∑ v : V, d' v = d' w + ∑ v ∈ Finset.univ.erase w, d' v :=
          (Finset.add_sum_erase Finset.univ d' (Finset.mem_univ w)).symm
        have hsplit2 : ∑ v ∈ Finset.univ.erase w, d' v =
            d' u + ∑ v ∈ (Finset.univ.erase w).erase u, d' v :=
          (Finset.add_sum_erase (Finset.univ.erase w) d' hu_mem).symm
        have horig1 : ∑ v : V, d v = d w + ∑ v ∈ Finset.univ.erase w, d v :=
          (Finset.add_sum_erase Finset.univ d (Finset.mem_univ w)).symm
        have horig2 : ∑ v ∈ Finset.univ.erase w, d v =
            d u + ∑ v ∈ (Finset.univ.erase w).erase u, d v :=
          (Finset.add_sum_erase (Finset.univ.erase w) d hu_mem).symm
        have hrest : ∑ v ∈ (Finset.univ.erase w).erase u, d' v =
            ∑ v ∈ (Finset.univ.erase w).erase u, d v := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
          have hvw : v ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          simp [d', hvw, hvu]
        have hdw' : d' w = d w - 1 := by simp [d']
        have hdu' : d' u = d u - 1 := by simp [d']
        omega
      have hle' : ∀ v : V, d' v ≤ k := by
        intro v
        by_cases hvw : v = w
        · subst hvw
          simp only [d', true_or, ↓reduceIte]
          have := hle v
          omega
        · by_cases hvu : v = u
          · subst hvu
            simp only [d', or_true, ↓reduceIte]
            have := hle v
            omega
          · simp only [d', hvw, hvu, or_self, ↓reduceIte]
            by_contra hgt
            have hdv_ge : k + 1 ≤ d v := by omega
            have hdw_ge : k + 1 ≤ d w := le_trans hdv_ge (hw_max v (Finset.mem_univ v))
            have hdu_ge : k + 1 ≤ d u :=
              le_trans hdv_ge (hu_max v (Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ v⟩))
            have hsub : ({w, u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
            have hsum_le : ∑ x ∈ ({w, u, v} : Finset V), d x ≤ ∑ x : V, d x :=
              Finset.sum_le_sum_of_subset hsub
            have htriple : ∑ x ∈ ({w, u, v} : Finset V), d x = d w + d u + d v := by
              rw [Finset.sum_insert, Finset.sum_pair (Ne.symm hvu)]
              · ring
              · simp [hwu, Ne.symm hvw]
            omega
      obtain ⟨A', hA'_card, hA'_deg⟩ := hakimi_aux k d' hsum' hle'
      refine ⟨({w, u} : Finset V) ::ₘ A', ?_, ?_⟩
      · intro e he
        rcases Multiset.mem_cons.mp he with rfl | he'
        · exact Finset.card_pair hwu
        · exact hA'_card e he'
      · intro v
        rw [multiDeg_cons, hA'_deg v]
        by_cases hvw : v = w
        · subst hvw
          simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte, d']
          omega
        · by_cases hvu : v = u
          · subst hvu
            simp only [Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte, d']
            omega
          · simp [hvw, hvu, d']

/-- Hakimi's theorem for finite loopless multigraphs. -/
theorem hakimi : HakimiStatement := by
  intro V _ _ d hEven ⟨w, hmax, hle⟩
  rcases hEven with ⟨k, hk⟩
  have hsum : ∑ v : V, d v = 2 * k := by omega
  have hbound : ∀ v : V, d v ≤ k := by
    intro v
    have hsplit : d w + ∑ x ∈ Finset.univ.erase w, d x = ∑ x : V, d x :=
      Finset.add_sum_erase Finset.univ d (Finset.mem_univ w)
    have hdv : d v ≤ d w := hmax v
    omega
  exact hakimi_aux k d hsum hbound

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Hakimi.Main
