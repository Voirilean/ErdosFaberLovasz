import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupHamAux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Ham.Lower

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupHamAux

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
  intro α τ ν hα0 hα1 hτ0 hτhalf hν0 hντ h2τα τ₁ hτ₁0 hτ₁τ
  set ν₁ : ℝ := min (min ν τ₁) (α * τ₁ / 4)
  have hν₁0 : 0 < ν₁ := lt_min (lt_min hν0 hτ₁0) (by positivity)
  have hν₁_le_ν : ν₁ ≤ ν := le_trans (min_le_left _ _) (min_le_left _ _)
  have hν₁_le_τ₁ : ν₁ ≤ τ₁ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hν₁_le_prod : ν₁ ≤ α * τ₁ / 4 := min_le_right _ _
  have hτ₁_lt_half : τ₁ < 1 / 2 := lt_of_le_of_lt hτ₁τ hτhalf
  have hτ₁_lt_one : τ₁ < 1 := by linarith
  have hν₁_le_α8 : ν₁ ≤ α / 8 := by
    have : α * τ₁ / 4 ≤ α / 8 := by nlinarith
    exact le_trans hν₁_le_prod this
  refine ⟨ν₁, hν₁0, hν₁_le_ν, hν₁_le_τ₁, ?_⟩
  intro L D _ hexp hdeg
  refine ⟨hν₁_le_τ₁, hτ₁_lt_one, ?_⟩
  intro S hS_lo hS_hi
  rw [Fintype.card_fin] at hS_lo hS_hi ⊢
  by_cases hL0 : L = 0
  · subst hL0
    have hS0 : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS0
    simp
  · have hL_pos : (0 : ℝ) < (L : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hL0
    set RN : Finset (Fin L) := robustOutNbrs ν₁ D S
    by_cases hmid : τ * (L : ℝ) ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ (1 - τ) * (L : ℝ)
    · -- Case 1: τL ≤ |S| ≤ (1 - τ)L — inherit expansion directly from (ν, τ)
      have h1 := hexp.2.2 S (by rw [Fintype.card_fin]; exact hmid.1)
        (by rw [Fintype.card_fin]; exact hmid.2)
      rw [Fintype.card_fin] at h1
      have hsub : robustOutNbrs ν D S ⊆ RN := by
        intro x hx
        simp only [RN, robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [Fintype.card_fin] at hx ⊢
        have : ν₁ * (L : ℝ) ≤ ν * (L : ℝ) := mul_le_mul_of_nonneg_right hν₁_le_ν (le_of_lt hL_pos)
        linarith
      have hcard_le : ((robustOutNbrs ν D S).card : ℝ) ≤ (RN.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have : ν₁ * (L : ℝ) ≤ ν * (L : ℝ) := mul_le_mul_of_nonneg_right hν₁_le_ν (le_of_lt hL_pos)
      linarith
    · push_neg at hmid
      by_cases hsmall : (S.card : ℝ) < τ * (L : ℝ)
      · -- Case 2: τ₁L ≤ |S| < τL — double-count arcs leaving S
        have hsum_lo : (S.card : ℝ) * (α * (L : ℝ)) ≤ ∑ u ∈ S, (dOut D u : ℝ) := by
          calc
            (S.card : ℝ) * (α * (L : ℝ)) = ∑ _u ∈ S, (α * (L : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ u ∈ S, (dOut D u : ℝ) := Finset.sum_le_sum (fun u _ => (hdeg u).1)
        have hdouble : ∑ u ∈ S, (dOut D u : ℝ) = ∑ v : Fin L, ((inNbrs D v ∩ S).card : ℝ) := by
          exact_mod_cast sum_dOut_eq_sum_inNbrs_inter D S
        have hsplit : ∑ v : Fin L, ((inNbrs D v ∩ S).card : ℝ) =
            (∑ v ∈ RN, ((inNbrs D v ∩ S).card : ℝ)) +
            (∑ v ∈ Finset.univ \ RN, ((inNbrs D v ∩ S).card : ℝ)) := by
          have hdisj : Disjoint RN (Finset.univ \ RN) := Finset.disjoint_sdiff
          have hunion : RN ∪ (Finset.univ \ RN) = Finset.univ :=
            Finset.union_sdiff_of_subset (Finset.subset_univ RN)
          rw [← Finset.sum_union hdisj, hunion]
        have hR_bound : ∑ v ∈ RN, ((inNbrs D v ∩ S).card : ℝ) ≤ (RN.card : ℝ) * (S.card : ℝ) := by
          calc
            ∑ v ∈ RN, ((inNbrs D v ∩ S).card : ℝ) ≤ ∑ _v ∈ RN, (S.card : ℝ) := by
              refine Finset.sum_le_sum (fun v _ => ?_)
              exact_mod_cast Finset.card_le_card Finset.inter_subset_right
            _ = (RN.card : ℝ) * (S.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        have hNR_bound : ∑ v ∈ Finset.univ \ RN, ((inNbrs D v ∩ S).card : ℝ) ≤
            (L : ℝ) * (ν₁ * (L : ℝ)) := by
          calc
            ∑ v ∈ Finset.univ \ RN, ((inNbrs D v ∩ S).card : ℝ)
                ≤ ∑ _v ∈ Finset.univ \ RN, (ν₁ * (L : ℝ)) := by
                  refine Finset.sum_le_sum (fun v hv => ?_)
                  have hv' : v ∉ RN := (Finset.mem_sdiff.mp hv).2
                  simp only [RN, robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
                    not_le] at hv'
                  rw [Fintype.card_fin] at hv'
                  exact le_of_lt hv'
            _ = ((Finset.univ \ RN).card : ℝ) * (ν₁ * (L : ℝ)) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (L : ℝ) * (ν₁ * (L : ℝ)) := by
                  have hle : ((Finset.univ \ RN).card : ℝ) ≤ (L : ℝ) := by
                    have hnat : (Finset.univ \ RN).card ≤ L := by
                      simpa using Finset.card_le_univ (Finset.univ \ RN)
                    exact_mod_cast hnat
                  have hnn : 0 ≤ ν₁ * (L : ℝ) := by positivity
                  exact mul_le_mul_of_nonneg_right hle hnn
        have hkey : (S.card : ℝ) * (α * (L : ℝ)) ≤
            (RN.card : ℝ) * (S.card : ℝ) + (L : ℝ) * (ν₁ * (L : ℝ)) := by
          linarith
        have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
          have hτ₁L : 0 < τ₁ * (L : ℝ) := mul_pos hτ₁0 hL_pos
          linarith
        have hν₁_mul_L : (L : ℝ) * (ν₁ * (L : ℝ)) ≤ (α / 4) * (S.card : ℝ) * (L : ℝ) := by
          have h2 : ν₁ * (L : ℝ) ≤ (α / 4) * (τ₁ * (L : ℝ)) := by
            calc
              ν₁ * (L : ℝ) ≤ (α * τ₁ / 4) * (L : ℝ) :=
                mul_le_mul_of_nonneg_right hν₁_le_prod (le_of_lt hL_pos)
              _ = (α / 4) * (τ₁ * (L : ℝ)) := by ring
          have h3 : (α / 4) * (τ₁ * (L : ℝ)) ≤ (α / 4) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_left hS_lo (by linarith)
          have h4 : ν₁ * (L : ℝ) ≤ (α / 4) * (S.card : ℝ) := le_trans h2 h3
          calc
            (L : ℝ) * (ν₁ * (L : ℝ)) ≤ (L : ℝ) * ((α / 4) * (S.card : ℝ)) :=
              mul_le_mul_of_nonneg_left h4 (le_of_lt hL_pos)
            _ = (α / 4) * (S.card : ℝ) * (L : ℝ) := by ring
        have hS_ub : (S.card : ℝ) + ν₁ * (L : ℝ) ≤ (5 / 8) * (α * (L : ℝ)) := by
          have hτL : τ * (L : ℝ) ≤ (α / 2) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hL_pos)
          have hνL : ν₁ * (L : ℝ) ≤ (α / 8) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right hν₁_le_α8 (le_of_lt hL_pos)
          linarith
        have hS_mul : ((S.card : ℝ) + ν₁ * (L : ℝ)) * (S.card : ℝ) ≤
            ((5 / 8) * (α * (L : ℝ))) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right hS_ub (le_of_lt hS_pos)
        have hprod_le : ((S.card : ℝ) + ν₁ * (L : ℝ)) * (S.card : ℝ) ≤
            (RN.card : ℝ) * (S.card : ℝ) := by
          have hαSL : 0 ≤ (S.card : ℝ) * (α * (L : ℝ)) := by positivity
          linarith
        exact le_of_mul_le_mul_right hprod_le hS_pos
      · -- Case 3: (1 - τ)L < |S| ≤ (1 - τ₁)L — every vertex is in RN
        have hbig : (1 - τ) * (L : ℝ) < (S.card : ℝ) := hmid (not_lt.mp hsmall)
        have hR_univ : RN = Finset.univ := by
          ext v
          simp only [Finset.mem_univ, iff_true]
          by_contra hv
          simp only [RN, robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv
          rw [Fintype.card_fin] at hv
          have hsub : inNbrs D v ⊆ (inNbrs D v ∩ S) ∪ (Finset.univ \ S) := by
            intro u hu
            by_cases huS : u ∈ S
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huS⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS⟩)
          have hcard_in : (inNbrs D v).card ≤ (inNbrs D v ∩ S).card + (Finset.univ \ S).card :=
            le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          have hcompl : (Finset.univ \ S).card + S.card = L := by
            rw [Finset.card_sdiff (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
            exact Nat.sub_add_cancel (by simpa using Finset.card_le_univ S)
          have hdIn : α * (L : ℝ) ≤ ((inNbrs D v).card : ℝ) := by
            rw [card_inNbrs_eq_dIn]
            exact (hdeg v).2
          have hcard_in_r : ((inNbrs D v).card : ℝ) ≤
              ((inNbrs D v ∩ S).card : ℝ) + ((Finset.univ \ S).card : ℝ) := by
            exact_mod_cast hcard_in
          have hcompl_r : ((Finset.univ \ S).card : ℝ) + (S.card : ℝ) = (L : ℝ) := by
            exact_mod_cast hcompl
          have hτL : τ * (L : ℝ) ≤ (α / 2) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hL_pos)
          have hνL : ν₁ * (L : ℝ) ≤ (α / 8) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right hν₁_le_α8 (le_of_lt hL_pos)
          have hαL_pos : 0 < α * (L : ℝ) := mul_pos hα0 hL_pos
          linarith
        have hR_card : (RN.card : ℝ) = (L : ℝ) := by
          rw [hR_univ, Finset.card_univ, Fintype.card_fin]
        rw [hR_card]
        have hντ₁L : ν₁ * (L : ℝ) ≤ τ₁ * (L : ℝ) :=
          mul_le_mul_of_nonneg_right hν₁_le_τ₁ (le_of_lt hL_pos)
        linarith

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Ham.Lower
