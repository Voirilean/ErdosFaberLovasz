import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirCoverThm62Aux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Thm62.Tau

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirCoverThm62Aux

private lemma sum_dOut_eq_sum_inNbrs_inter {V : Type} [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (S : Finset V) :
    ∑ u ∈ S, dOut D u = ∑ v : V, (inNbrs D v ∩ S).card := by
  have hL : ∑ u ∈ S, dOut D u = (D.filter (fun a => a.1 ∈ S)).card := by
    unfold dOut
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨u, huS, hD, hxu⟩ => ⟨hD, hxu ▸ huS⟩, fun ⟨hD, hxS⟩ => ⟨x, hxS, hD, rfl⟩⟩
    · intro u _ v _ huv
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Finset.mem_filter] at ha1 ha2
      exact huv (ha1.2.symm.trans ha2.2)
  have hR : ∑ v : V, (inNbrs D v ∩ S).card = (D.filter (fun a => a.1 ∈ S)).card := by
    have hterm : ∀ v : V, (inNbrs D v ∩ S).card = (D.filter (fun a => a.1 ∈ S ∧ a.2 = v)).card := by
      intro v
      refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_inter, inNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [Finset.mem_filter, and_true]
        exact ⟨hu.1, hu.2⟩
      · intro u₁ _ u₂ _ h
        exact (Prod.mk.inj h).1
      · intro ⟨x, y⟩ hxy
        simp only [Finset.mem_filter] at hxy
        refine ⟨x, ?_, Prod.ext rfl hxy.2.2.symm⟩
        simp only [Finset.mem_inter, inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hxy.2.2 ▸ hxy.1, hxy.2.1⟩
    simp_rw [hterm]
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨v, hD, hxS, _⟩ => ⟨hD, hxS⟩, fun ⟨hD, hxS⟩ => ⟨y, hD, hxS, rfl⟩⟩
    · intro v₁ _ v₂ _ hv
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Finset.mem_filter] at ha1 ha2
      exact hv (ha1.2.2.symm.trans ha2.2.2)
  exact hL.trans hR.symm

private lemma card_inNbrs_eq_dIn {V : Type} [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (v : V) :
    (inNbrs D v).card = dIn D v := by
  unfold inNbrs dIn
  refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hu ⊢
    exact hu
  · intro u₁ _ u₂ _ h
    exact (Prod.mk.inj h).1
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter] at hxy
    refine ⟨x, ?_, Prod.ext rfl hxy.2.symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hxy.2 ▸ hxy.1

theorem lower_tau : LowerTauStatement := by
  intro α ν τ hα0 hα1 hν0 hντ hτ1 hτα
  set ν' : ℝ := min ν (α ^ 2 / 1000)
  set τ' : ℝ := α / 100
  have hν'0 : 0 < ν' := lt_min hν0 (by positivity)
  have hν'_le_ν : ν' ≤ ν := min_le_left _ _
  have hν'_le_sq : ν' ≤ α ^ 2 / 1000 := min_le_right _ _
  have hα_sq_le : α ^ 2 ≤ α := by nlinarith
  have hν'_le_τ' : ν' ≤ τ' := by
    have : α ^ 2 / 1000 ≤ α / 100 := by linarith
    exact le_trans hν'_le_sq this
  have hτ'α : 100 * τ' ≤ α := by
    simp only [τ']
    linarith
  have hτ'1 : τ' < 1 := by
    simp only [τ']
    linarith
  refine ⟨ν', τ', hν'0, hν'_le_τ', hτ'α, ?_⟩
  intro n hn V _ _ hcard D _ hexp hdeg
  refine ⟨hν'_le_τ', hτ'1, ?_⟩
  intro S hS_lo hS_hi
  rw [hcard] at hS_lo hS_hi ⊢
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (by omega : 0 < n)
  set R : Finset V := robustOutNbrs ν' D S
  by_cases hmid : τ * (n : ℝ) ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ (1 - τ) * (n : ℝ)
  · -- Case 1: τn ≤ |S| ≤ (1 - τ)n — inherit expansion directly from (ν, τ)
    have h1 := hexp.2.2 S (by rw [hcard]; exact hmid.1) (by rw [hcard]; exact hmid.2)
    rw [hcard] at h1
    have hsub : robustOutNbrs ν D S ⊆ R := by
      intro x hx
      simp only [R, robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hcard] at hx ⊢
      have : ν' * (n : ℝ) ≤ ν * (n : ℝ) := mul_le_mul_of_nonneg_right hν'_le_ν (le_of_lt hn_pos)
      linarith
    have hcard_le : ((robustOutNbrs ν D S).card : ℝ) ≤ (R.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have : ν' * (n : ℝ) ≤ ν * (n : ℝ) := mul_le_mul_of_nonneg_right hν'_le_ν (le_of_lt hn_pos)
    linarith
  · push_neg at hmid
    by_cases hsmall : (S.card : ℝ) < τ * (n : ℝ)
    · -- Case 2: τ'n ≤ |S| < τn — double-count arcs leaving S
      have hsum_lo : (S.card : ℝ) * (α * (n : ℝ)) ≤ ∑ u ∈ S, (dOut D u : ℝ) := by
        calc
          (S.card : ℝ) * (α * (n : ℝ)) = ∑ _u ∈ S, (α * (n : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ S, (dOut D u : ℝ) := Finset.sum_le_sum (fun u _ => (hdeg u).1)
      have hdouble : ∑ u ∈ S, (dOut D u : ℝ) = ∑ v : V, ((inNbrs D v ∩ S).card : ℝ) := by
        exact_mod_cast sum_dOut_eq_sum_inNbrs_inter D S
      have hsplit : ∑ v : V, ((inNbrs D v ∩ S).card : ℝ) =
          (∑ v ∈ R, ((inNbrs D v ∩ S).card : ℝ)) +
          (∑ v ∈ Finset.univ \ R, ((inNbrs D v ∩ S).card : ℝ)) := by
        have hdisj : Disjoint R (Finset.univ \ R) := Finset.disjoint_sdiff
        have hunion : R ∪ (Finset.univ \ R) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ R)
        rw [← Finset.sum_union hdisj, hunion]
      have hR_bound : ∑ v ∈ R, ((inNbrs D v ∩ S).card : ℝ) ≤ (R.card : ℝ) * (S.card : ℝ) := by
        calc
          ∑ v ∈ R, ((inNbrs D v ∩ S).card : ℝ) ≤ ∑ _v ∈ R, (S.card : ℝ) := by
            refine Finset.sum_le_sum (fun v _ => ?_)
            exact_mod_cast Finset.card_le_card Finset.inter_subset_right
          _ = (R.card : ℝ) * (S.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      have hNR_bound : ∑ v ∈ Finset.univ \ R, ((inNbrs D v ∩ S).card : ℝ) ≤ (n : ℝ) * (ν' * (n : ℝ)) := by
        calc
          ∑ v ∈ Finset.univ \ R, ((inNbrs D v ∩ S).card : ℝ)
              ≤ ∑ _v ∈ Finset.univ \ R, (ν' * (n : ℝ)) := by
                refine Finset.sum_le_sum (fun v hv => ?_)
                have hv' : v ∉ R := (Finset.mem_sdiff.mp hv).2
                simp only [R, robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv'
                rw [hcard] at hv'
                exact le_of_lt hv'
          _ = ((Finset.univ \ R).card : ℝ) * (ν' * (n : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (ν' * (n : ℝ)) := by
                have hle : ((Finset.univ \ R).card : ℝ) ≤ (n : ℝ) := by
                  rw [← hcard]
                  exact_mod_cast Finset.card_le_card (Finset.subset_univ _)
                have hnn : 0 ≤ ν' * (n : ℝ) := by positivity
                exact mul_le_mul_of_nonneg_right hle hnn
      have hkey : (S.card : ℝ) * (α * (n : ℝ)) ≤ (R.card : ℝ) * (S.card : ℝ) + (n : ℝ) * (ν' * (n : ℝ)) := by
        linarith
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
        have hτ'n : 0 < τ' * (n : ℝ) := by
          simp only [τ']
          positivity
        linarith
      have hν'_le_α : ν' ≤ α / 1000 := by linarith
      have hν'_mul_n : (n : ℝ) * (ν' * (n : ℝ)) ≤ (α / 10) * (S.card : ℝ) * (n : ℝ) := by
        have h1 : ν' ≤ (α / 10) * τ' := by
          simp only [τ']
          have hring : α ^ 2 / 1000 = (α / 10) * (α / 100) := by ring
          linarith
        have h2 : ν' * (n : ℝ) ≤ (α / 10) * (τ' * (n : ℝ)) := by
          calc
            ν' * (n : ℝ) ≤ ((α / 10) * τ') * (n : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt hn_pos)
            _ = (α / 10) * (τ' * (n : ℝ)) := by ring
        have h3 : (α / 10) * (τ' * (n : ℝ)) ≤ (α / 10) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_left hS_lo (by linarith)
        have h4 : ν' * (n : ℝ) ≤ (α / 10) * (S.card : ℝ) := le_trans h2 h3
        calc
          (n : ℝ) * (ν' * (n : ℝ)) ≤ (n : ℝ) * ((α / 10) * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_left h4 (le_of_lt hn_pos)
          _ = (α / 10) * (S.card : ℝ) * (n : ℝ) := by ring
      have hS_ub : (S.card : ℝ) + ν' * (n : ℝ) ≤ (3 / 4 + 1 / 1000) * (α * (n : ℝ)) := by
        have hτn : τ * (n : ℝ) ≤ (3 * α / 4) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hτα (le_of_lt hn_pos)
        have hνn : ν' * (n : ℝ) ≤ (α / 1000) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hν'_le_α (le_of_lt hn_pos)
        linarith
      have hS_mul : ((S.card : ℝ) + ν' * (n : ℝ)) * (S.card : ℝ) ≤
          ((3 / 4 + 1 / 1000) * (α * (n : ℝ))) * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_right hS_ub (le_of_lt hS_pos)
      have hprod_le : ((S.card : ℝ) + ν' * (n : ℝ)) * (S.card : ℝ) ≤ (R.card : ℝ) * (S.card : ℝ) := by
        have hαSn : 0 ≤ (S.card : ℝ) * (α * (n : ℝ)) := by positivity
        linarith
      exact le_of_mul_le_mul_right hprod_le hS_pos
    · -- Case 3: (1 - τ)n < |S| ≤ (1 - τ')n — every vertex is in R
      have hbig : (1 - τ) * (n : ℝ) < (S.card : ℝ) := hmid (not_lt.mp hsmall)
      have hR_univ : R = Finset.univ := by
        ext v
        simp only [Finset.mem_univ, iff_true]
        by_contra hv
        simp only [R, robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv
        rw [hcard] at hv
        have hsub : inNbrs D v ⊆ (inNbrs D v ∩ S) ∪ (Finset.univ \ S) := by
          intro u hu
          by_cases huS : u ∈ S
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huS⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS⟩)
        have hcard_in : (inNbrs D v).card ≤ (inNbrs D v ∩ S).card + (Finset.univ \ S).card :=
          le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have hcompl : (Finset.univ \ S).card + S.card = n := by
          rw [Finset.card_sdiff (Finset.subset_univ S), Finset.card_univ, hcard]
          exact Nat.sub_add_cancel (by rw [← hcard]; exact Finset.card_le_univ S)
        have hdIn : α * (n : ℝ) ≤ ((inNbrs D v).card : ℝ) := by
          rw [card_inNbrs_eq_dIn]
          exact (hdeg v).2
        have hcard_in_r : ((inNbrs D v).card : ℝ) ≤ ((inNbrs D v ∩ S).card : ℝ) + ((Finset.univ \ S).card : ℝ) := by
          exact_mod_cast hcard_in
        have hcompl_r : ((Finset.univ \ S).card : ℝ) + (S.card : ℝ) = (n : ℝ) := by
          exact_mod_cast hcompl
        have hν'_le_α : ν' ≤ α / 1000 := by linarith
        have hτn : τ * (n : ℝ) ≤ (3 * α / 4) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hτα (le_of_lt hn_pos)
        have hνn : ν' * (n : ℝ) ≤ (α / 1000) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hν'_le_α (le_of_lt hn_pos)
        have hαn_pos : 0 < α * (n : ℝ) := mul_pos hα0 hn_pos
        linarith
      have hR_card : (R.card : ℝ) = (n : ℝ) := by
        rw [hR_univ, Finset.card_univ, hcard]
      rw [hR_card]
      have hντ'n : ν' * (n : ℝ) ≤ τ' * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hν'_le_τ' (le_of_lt hn_pos)
      linarith

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Thm62.Tau
