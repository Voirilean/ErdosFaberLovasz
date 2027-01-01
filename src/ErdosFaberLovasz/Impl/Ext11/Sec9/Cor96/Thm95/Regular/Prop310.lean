import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Prop310

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework

/-- The `ν`-robust neighbourhood `RN_{ν, G}(S)` of `S` in `G` (Glock--Kühn--Osthus, Section 3.3). -/
noncomputable def robustNbrs {V : Type} [Fintype V] [DecidableEq V]
    (ν : ℝ) (G : Finset (Finset V)) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ν * (Fintype.card V : ℝ) ≤ ((nbrs G x ∩ S).card : ℝ))

/-- `G` is a robust `(ν, τ)`-expander (Glock--Kühn--Osthus, Section 3.3). -/
def IsRobustExpander {V : Type} [Fintype V] [DecidableEq V]
    (ν τ : ℝ) (G : Finset (Finset V)) : Prop :=
  ν ≤ τ ∧ τ < 1 ∧
  ∀ S : Finset V,
    τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) →
    (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
    (S.card : ℝ) + ν * (Fintype.card V : ℝ) ≤ ((robustNbrs ν G S).card : ℝ)

private lemma crossEdges_card_le_sum_nbrs {V : Type} [Fintype V] [DecidableEq V]
    {G : Finset (Finset V)} (hG2 : ∀ e ∈ G, e.card = 2)
    {A B : Finset V} (hdisj : Disjoint A B) :
    (crossEdges G A B).card ≤ ∑ a ∈ A, (nbrs G a ∩ B).card := by
  have hsub : crossEdges G A B ⊆
      A.biUnion (fun a => (nbrs G a ∩ B).image (fun b => ({a, b} : Finset V))) := by
    intro e he
    simp only [crossEdges, Finset.mem_filter] at he
    rcases he.2.1 with ⟨a, ha⟩
    rcases he.2.2 with ⟨b, hb⟩
    rw [Finset.mem_inter] at ha hb
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha.2 (h ▸ hb.2)
    have heq : e = {a, b} := by
      have hpair : ({a, b} : Finset V) ⊆ e := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha.1
        · exact hb.1
      have hcard : ({a, b} : Finset V).card = e.card := by
        rw [Finset.card_pair hab, hG2 e he.1]
      exact (Finset.eq_of_subset_of_card_le hpair (le_of_eq hcard.symm)).symm
    refine Finset.mem_biUnion.mpr ⟨a, ha.2, Finset.mem_image.mpr ⟨b, ?_, heq.symm⟩⟩
    refine Finset.mem_inter.mpr ⟨?_, hb.2⟩
    simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hab.symm, heq ▸ he.1⟩
  calc (crossEdges G A B).card
      ≤ (A.biUnion (fun a => (nbrs G a ∩ B).image (fun b => ({a, b} : Finset V)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ a ∈ A, ((nbrs G a ∩ B).image (fun b => ({a, b} : Finset V))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ a ∈ A, (nbrs G a ∩ B).card :=
        Finset.sum_le_sum (fun a _ => Finset.card_image_le)

/-- Proposition 3.10 of Glock--Kühn--Osthus (arXiv:1503.00494, p. 8):
every sufficiently large lower-`(p, ε)`-regular graph is a robust `(ε, τ)`-expander. -/
theorem prop_3_10 :
    ∀ p τ : ℝ, 0 < p → p < 1 → 0 < τ → τ < 1 →
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ τ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ c0 →
    ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) →
      IsLowerRegular p ε G →
      IsRobustExpander ε τ G := by
  intro p τ hp0 hp1 hτ0 hτ1
  set c0 : ℝ := min (τ / 8) (min (p / 4) (p * τ / 16))
  have hc0_pos : 0 < c0 := by positivity
  have hc0_le_τ : c0 ≤ τ := le_trans (min_le_left _ _) (by linarith)
  refine ⟨c0, hc0_pos, hc0_le_τ, ?_⟩
  intro ε hε0 hεc0
  have hετ8 : ε ≤ τ / 8 := le_trans hεc0 (min_le_left _ _)
  have hεp4 : ε ≤ p / 4 := le_trans hεc0 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεpτ : ε ≤ p * τ / 16 := le_trans hεc0 (le_trans (min_le_right _ _) (min_le_right _ _))
  set n0 : ℕ := max (Nat.ceil (8 / ε)) 8
  refine ⟨n0, by omega, ?_⟩
  intro n hn V _ _ hnV G hG2 hLR
  have hn_8ε : (8 : ℝ) / ε ≤ (n : ℝ) := by
    have h1 : Nat.ceil (8 / ε) ≤ n := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have h8ε : (8 : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε0).mp hn_8ε
  have hεn : (8 : ℝ) ≤ ε * (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 8 ≤ n by omega)
    linarith
  refine ⟨by linarith, hτ1, ?_⟩
  intro S hS1 hS2
  rw [hnV] at hS1 hS2 ⊢
  by_contra hlt
  push_neg at hlt
  set R : Finset V := robustNbrs ε G S
  set U : Finset V := Finset.univ \ R
  have hR_le : R.card ≤ n := by
    have := Finset.card_le_univ R
    rwa [hnV] at this
  have hU_card : U.card = n - R.card := by
    rw [Finset.card_sdiff (Finset.subset_univ R), Finset.card_univ, hnV]
  have hU_real : (U.card : ℝ) = (n : ℝ) - (R.card : ℝ) := by
    rw [hU_card, Nat.cast_sub hR_le]
  have hU_ge : (7 / 8 : ℝ) * τ * (n : ℝ) ≤ (U.card : ℝ) := by
    rw [hU_real]
    nlinarith
  have hU_not_R : ∀ u ∈ U, ((nbrs G u ∩ S).card : ℝ) < ε * (n : ℝ) := by
    intro u hu
    have huR : u ∉ R := (Finset.mem_sdiff.mp hu).2
    simp only [R, robustNbrs, Finset.mem_filter, Finset.mem_univ, true_and, hnV, not_le] at huR
    exact huR
  set U₁ : Finset V := U \ S
  set U₂ : Finset V := U ∩ S
  have hU_split : U₁.card + U₂.card = U.card := Finset.card_sdiff_add_card_inter U S
  have hU_split_real : (U₁.card : ℝ) + (U₂.card : ℝ) = (U.card : ℝ) := by exact_mod_cast hU_split
  by_cases hcase : (U.card : ℝ) / 2 ≤ (U₁.card : ℝ)
  · have hU₁_ge : (7 / 16 : ℝ) * τ * (n : ℝ) ≤ (U₁.card : ℝ) := by
      linarith only [hcase, hU_ge]
    have hU₁_ε : ε * (Fintype.card V : ℝ) ≤ (U₁.card : ℝ) := by
      rw [hnV]; nlinarith only [hU₁_ge, hετ8, hn_pos]
    have hS_ε : ε * (Fintype.card V : ℝ) ≤ (S.card : ℝ) := by
      rw [hnV]; nlinarith only [hS1, hετ8, hn_pos]
    have hdisj : Disjoint U₁ S := disjoint_sdiff_self_left
    have hcross_ge := hLR U₁ S hdisj hU₁_ε hS_ε
    have hcross_le_nat := crossEdges_card_le_sum_nbrs hG2 hdisj
    have hsum_le : (∑ u ∈ U₁, ((nbrs G u ∩ S).card : ℝ)) ≤ (U₁.card : ℝ) * (ε * (n : ℝ)) := by
      calc (∑ u ∈ U₁, ((nbrs G u ∩ S).card : ℝ))
          ≤ ∑ _u ∈ U₁, (ε * (n : ℝ)) :=
            Finset.sum_le_sum (fun u hu => le_of_lt (hU_not_R u (Finset.mem_sdiff.mp hu).1))
        _ = (U₁.card : ℝ) * (ε * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcross_le : ((crossEdges G U₁ S).card : ℝ) ≤ (U₁.card : ℝ) * (ε * (n : ℝ)) := by
      have h1 : ((crossEdges G U₁ S).card : ℝ) ≤ ∑ u ∈ U₁, ((nbrs G u ∩ S).card : ℝ) := by
        exact_mod_cast hcross_le_nat
      linarith only [h1, hsum_le]
    have hU₁_pos : (0 : ℝ) < (U₁.card : ℝ) := by nlinarith only [hU₁_ge, hτ0, hn_pos]
    have hlow : (3 / 4 : ℝ) * p * (U₁.card : ℝ) * (τ * (n : ℝ)) ≤
        (p - ε) * (U₁.card : ℝ) * (S.card : ℝ) := by
      have h1 : (3 / 4 : ℝ) * p * (U₁.card : ℝ) ≤ (p - ε) * (U₁.card : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hεp4]) (le_of_lt hU₁_pos)
      exact mul_le_mul h1 hS1 (by positivity)
        (mul_nonneg (by linarith only [hεp4, hp0]) (le_of_lt hU₁_pos))
    have hcontra : (3 / 4 : ℝ) * p * (U₁.card : ℝ) * (τ * (n : ℝ)) ≤
        (U₁.card : ℝ) * (ε * (n : ℝ)) := by linarith only [hlow, hcross_ge, hcross_le]
    have hU₁n_pos : (0 : ℝ) < (U₁.card : ℝ) * (n : ℝ) := mul_pos hU₁_pos hn_pos
    have hcontra' : (U₁.card : ℝ) * (n : ℝ) * ((3 / 4 : ℝ) * p * τ) ≤
        (U₁.card : ℝ) * (n : ℝ) * ε := by linarith only [hcontra]
    have hle := le_of_mul_le_mul_left hcontra' hU₁n_pos
    nlinarith only [hle, hεpτ, hp0, hτ0]
  · have hU₂_ge : (7 / 16 : ℝ) * τ * (n : ℝ) ≤ (U₂.card : ℝ) := by
      linarith only [hcase, hU_split_real, hU_ge]
    set m : ℕ := U₂.card / 2
    have hm_le : m ≤ U₂.card := Nat.div_le_self _ _
    have hm_real_ge : ((U₂.card : ℝ) - 1) / 2 ≤ (m : ℝ) := by
      have h2m : U₂.card ≤ 2 * m + 1 := by omega
      have h2m' : (U₂.card : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast h2m
      linarith only [h2m']
    have hm_ge : (3 / 16 : ℝ) * τ * (n : ℝ) ≤ (m : ℝ) := by
      have h1τ : (1 : ℝ) ≤ (1 / 16 : ℝ) * τ * (n : ℝ) := by nlinarith only [hεn, hετ8, hn_pos]
      linarith only [hm_real_ge, hU₂_ge, h1τ]
    rcases Finset.exists_subset_card_eq hm_le with ⟨A, hAU₂, hAcard⟩
    set B : Finset V := U₂ \ A
    have hdisj : Disjoint A B := disjoint_sdiff_self_right
    have hBcard : B.card = U₂.card - m := by
      rw [Finset.card_sdiff hAU₂, hAcard]
    have hB_ge_m : m ≤ B.card := by rw [hBcard]; omega
    have hA_ge : (3 / 16 : ℝ) * τ * (n : ℝ) ≤ (A.card : ℝ) := by rw [hAcard]; exact hm_ge
    have hB_ge : (3 / 16 : ℝ) * τ * (n : ℝ) ≤ (B.card : ℝ) := by
      have h1 : (m : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_ge_m
      linarith only [h1, hm_ge]
    have hA_ε : ε * (Fintype.card V : ℝ) ≤ (A.card : ℝ) := by
      rw [hnV]; nlinarith only [hA_ge, hετ8, hn_pos]
    have hB_ε : ε * (Fintype.card V : ℝ) ≤ (B.card : ℝ) := by
      rw [hnV]; nlinarith only [hB_ge, hετ8, hn_pos]
    have hcross_ge := hLR A B hdisj hA_ε hB_ε
    have hcross_le_nat := crossEdges_card_le_sum_nbrs hG2 hdisj
    have hBS : B ⊆ S := fun b hb => (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1).2
    have hsum_le : (∑ a ∈ A, ((nbrs G a ∩ B).card : ℝ)) ≤ (A.card : ℝ) * (ε * (n : ℝ)) := by
      calc (∑ a ∈ A, ((nbrs G a ∩ B).card : ℝ))
          ≤ ∑ a ∈ A, ((nbrs G a ∩ S).card : ℝ) :=
            Finset.sum_le_sum (fun a _ => by
              exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left hBS))
        _ ≤ ∑ _a ∈ A, (ε * (n : ℝ)) :=
            Finset.sum_le_sum (fun a ha =>
              le_of_lt (hU_not_R a (Finset.mem_inter.mp (hAU₂ ha)).1))
        _ = (A.card : ℝ) * (ε * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcross_le : ((crossEdges G A B).card : ℝ) ≤ (A.card : ℝ) * (ε * (n : ℝ)) := by
      have h1 : ((crossEdges G A B).card : ℝ) ≤ ∑ a ∈ A, ((nbrs G a ∩ B).card : ℝ) := by
        exact_mod_cast hcross_le_nat
      linarith only [h1, hsum_le]
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := by nlinarith only [hA_ge, hτ0, hn_pos]
    have hlow : (3 / 4 : ℝ) * p * (A.card : ℝ) * ((3 / 16 : ℝ) * τ * (n : ℝ)) ≤
        (p - ε) * (A.card : ℝ) * (B.card : ℝ) := by
      have h1 : (3 / 4 : ℝ) * p * (A.card : ℝ) ≤ (p - ε) * (A.card : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hεp4]) (le_of_lt hA_pos)
      exact mul_le_mul h1 hB_ge (by positivity)
        (mul_nonneg (by linarith only [hεp4, hp0]) (le_of_lt hA_pos))
    have hcontra : (3 / 4 : ℝ) * p * (A.card : ℝ) * ((3 / 16 : ℝ) * τ * (n : ℝ)) ≤
        (A.card : ℝ) * (ε * (n : ℝ)) := by linarith only [hlow, hcross_ge, hcross_le]
    have hAn_pos : (0 : ℝ) < (A.card : ℝ) * (n : ℝ) := mul_pos hA_pos hn_pos
    have hcontra' : (A.card : ℝ) * (n : ℝ) * ((9 / 64 : ℝ) * p * τ) ≤
        (A.card : ℝ) * (n : ℝ) * ε := by linarith only [hcontra]
    have hle := le_of_mul_le_mul_left hcontra' hAn_pos
    nlinarith only [hle, hεpτ, hp0, hτ0]

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Prop310
