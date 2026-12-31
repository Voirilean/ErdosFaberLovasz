import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice.PairSample
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice.Complete

/-!
# Single-pair pure cyclic slice construction (`Close/Slice/Pair`)

Combines `exists_good_slice_sample` (`PairSample.lean`) with `exists_bipartite_completion`
(`Complete.lean`) to produce a complementing pure cyclic slice `Bc_i` for one cluster pair.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

section Pair

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma card_filter_sdiff_ge (E Si : Finset (V × V)) (hSi : Si ⊆ E)
    (P : V × V → Prop) [DecidablePred P] :
    (E.filter P).card = ((E \ Si).filter P).card + (Si.filter P).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨heE, hP⟩
      by_cases h : e ∈ Si
      · exact Or.inr ⟨h, hP⟩
      · exact Or.inl ⟨⟨heE, h⟩, hP⟩
    · rintro (⟨⟨heE, _⟩, hP⟩ | ⟨heS, hP⟩)
      · exact ⟨heE, hP⟩
      · exact ⟨hSi heS, hP⟩
  · rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1

lemma exists_good_cyclic_slice_pair
    (A B : Finset V) (m : ℕ) (hm : 0 < m) (hA : A.card = m) (hB : B.card = m)
    (D Bnc : Finset (V × V)) (rE rCA : ℕ)
    (ρ d τ0 : ℝ) (hρ0 : 0 < ρ) (hd0 : 0 < d) (hd1 : d < 1) (hρd : ρ ≤ d / 8)
    (hτ0 : 0 < τ0)
    (hsum : ∑ u ∈ A, (rCA - dOut Bnc u) = ∑ w ∈ B, (rCA - dIn Bnc w))
    (ha_lo : ∀ u ∈ A, (15 / 16 : ℝ) * ρ * (m : ℝ) ≤ ((rCA - dOut Bnc u : ℕ) : ℝ))
    (ha_hi : ∀ u ∈ A, ((rCA - dOut Bnc u : ℕ) : ℝ) ≤ ρ * (m : ℝ))
    (hb_lo : ∀ w ∈ B, (15 / 16 : ℝ) * ρ * (m : ℝ) ≤ ((rCA - dIn Bnc w : ℕ) : ℝ))
    (hb_hi : ∀ w ∈ B, ((rCA - dIn Bnc w : ℕ) : ℝ) ≤ ρ * (m : ℝ))
    (hdeg_avail_out : ∀ u ∈ A,
      (31 / 32 : ℝ) * d * (m : ℝ) ≤ (((D \ Bnc).filter (fun e => e.1 = u ∧ e.2 ∈ B)).card : ℝ))
    (hdeg_avail_in : ∀ w ∈ B,
      (31 / 32 : ℝ) * d * (m : ℝ) ≤ (((D \ Bnc).filter (fun e => e.1 ∈ A ∧ e.2 = w)).card : ℝ))
    (hcross_avail_large : ∀ S T : Finset V, S ⊆ A → T ⊆ B →
      (3 / 32 : ℝ) * d * (m : ℝ) ≤ (S.card : ℝ) →
      (3 / 32 : ℝ) * d * (m : ℝ) ≤ (T.card : ℝ) →
      (15 / 16 : ℝ) * d * (S.card : ℝ) * (T.card : ℝ) ≤
        (((D \ Bnc).filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ))
    (P_avoid_out : Fin rE → V → Finset V) (P_avoid_in : Fin rE → V → Finset V)
    (hPav_out_sub : ∀ j u, P_avoid_out j u ⊆ B) (hPav_in_sub : ∀ j w, P_avoid_in j w ⊆ A)
    (hPav_out_card : ∀ j u, u ∈ A →
      (3 / 8 : ℝ) * d * (m : ℝ) ≤ (((P_avoid_out j u).filter (fun w => (u, w) ∈ D \ Bnc)).card : ℝ))
    (hPav_in_card : ∀ j w, w ∈ B →
      (3 / 8 : ℝ) * d * (m : ℝ) ≤ (((P_avoid_in j w).filter (fun u => (u, w) ∈ D \ Bnc)).card : ℝ))
    (hgood_avail : ∀ X Y : Finset V, X ⊆ A → Y ⊆ B →
      (τ0 / 2) * (m : ℝ) ≤ (X.card : ℝ) → (τ0 / 2) * (m : ℝ) ≤ (Y.card : ℝ) →
      d / 16 < pairDensity D X Y →
      (15 / 16 : ℝ) * (pairArcCard D X Y : ℝ) ≤
        (((D \ Bnc).filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ))
    (hprob_out : 2 * (m : ℝ) * Real.exp (-(3 / 128 : ℝ) * ρ ^ 2 * (m : ℝ)) < 1 / 4)
    (hprob_av : 2 * (rE : ℝ) * (m : ℝ) * Real.exp (-(1 / 96 : ℝ) * ρ * d * (m : ℝ)) < 1 / 4)
    (hprob_good : (4 : ℝ) ^ m *
      Real.exp (-(1 / 192 : ℝ) * ρ * (d / 16) * (τ0 / 2) ^ 2 * (m : ℝ) ^ 2) < 1 / 4)
    (hprob_large : (4 : ℝ) ^ m *
      Real.exp (-(3 / 128 : ℝ) * ρ ^ 2 * ((3 / 32 : ℝ) * d) ^ 2 * (m : ℝ) ^ 2) < 1 / 4) :
    ∃ Bc : Finset (V × V),
      Bc ⊆ (D \ Bnc).filter (fun e => e.1 ∈ A ∧ e.2 ∈ B) ∧
      (∀ u ∈ A, (Bc.filter (fun e => e.1 = u)).card = rCA - dOut Bnc u) ∧
      (∀ w ∈ B, (Bc.filter (fun e => e.2 = w)).card = rCA - dIn Bnc w) ∧
      (∀ j : Fin rE, ∀ u ∈ A,
        (ρ * d / 8) * (m : ℝ) ≤ (((P_avoid_out j u).filter (fun w => (u, w) ∈ Bc)).card : ℝ)) ∧
      (∀ j : Fin rE, ∀ w ∈ B,
        (ρ * d / 8) * (m : ℝ) ≤ (((P_avoid_in j w).filter (fun u => (u, w) ∈ Bc)).card : ℝ)) ∧
      (∀ X Y : Finset V, X ⊆ A → Y ⊆ B →
        (τ0 / 2) * (m : ℝ) ≤ (X.card : ℝ) → (τ0 / 2) * (m : ℝ) ≤ (Y.card : ℝ) →
        d / 16 < pairDensity D X Y →
        (ρ / 4) * (pairArcCard D X Y : ℝ) ≤
          ((Bc.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ)) := by
  classical
  set E : Finset (V × V) := (D \ Bnc).filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)
  obtain ⟨Si, hSi_sub, hSi_out, hSi_in, hSi_large, hSi_av_out, hSi_av_in, hSi_good⟩ :=
    exists_good_slice_sample A B m hA hB D Bnc rE ρ d τ0 hρ0 hd0 hρd hd1 hτ0
      P_avoid_out P_avoid_in hPav_out_sub hPav_in_sub hPav_out_card hPav_in_card
      hgood_avail hprob_out hprob_av hprob_good hprob_large
  let G : Finset (V × V) := E \ Si
  let a' : V → ℕ := fun u => rCA - dOut Bnc u - (Si.filter (fun e => e.1 = u)).card
  let b' : V → ℕ := fun w => rCA - dIn Bnc w - (Si.filter (fun e => e.2 = w)).card
  have hsum_Si_out : ∑ u ∈ A, (Si.filter (fun e => e.1 = u)).card = Si.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, he, _⟩ => he, fun he => ⟨e.1, (Finset.mem_filter.mp (hSi_sub he)).2.1, he, rfl⟩⟩
    · intro _ _ _ _ hne; rw [Finset.disjoint_left]; intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum_Si_in : ∑ w ∈ B, (Si.filter (fun e => e.2 = w)).card = Si.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, he, _⟩ => he, fun he => ⟨e.2, (Finset.mem_filter.mp (hSi_sub he)).2.2, he, rfl⟩⟩
    · intro _ _ _ _ hne; rw [Finset.disjoint_left]; intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hle_a : ∀ u ∈ A, (Si.filter (fun e => e.1 = u)).card ≤ rCA - dOut Bnc u := fun u hu => by
    exact_mod_cast (by linarith [hSi_out u hu, ha_lo u hu] :
      ((Si.filter (fun e => e.1 = u)).card : ℝ) ≤ ((rCA - dOut Bnc u : ℕ) : ℝ))
  have hle_b : ∀ w ∈ B, (Si.filter (fun e => e.2 = w)).card ≤ rCA - dIn Bnc w := fun w hw => by
    exact_mod_cast (by linarith [hSi_in w hw, hb_lo w hw] :
      ((Si.filter (fun e => e.2 = w)).card : ℝ) ≤ ((rCA - dIn Bnc w : ℕ) : ℝ))
  have hsum' : ∑ u ∈ A, a' u = ∑ w ∈ B, b' w := by
    have h1 : (∑ u ∈ A, a' u) + ∑ u ∈ A, (Si.filter (fun e => e.1 = u)).card =
        ∑ u ∈ A, (rCA - dOut Bnc u) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u hu => Nat.sub_add_cancel (hle_a u hu)
    have h2 : (∑ w ∈ B, b' w) + ∑ w ∈ B, (Si.filter (fun e => e.2 = w)).card =
        ∑ w ∈ B, (rCA - dIn Bnc w) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w hw => Nat.sub_add_cancel (hle_b w hw)
    rw [hsum_Si_out] at h1; rw [hsum_Si_in] at h2; omega
  obtain ⟨F, hF_sub, hF_out, hF_in⟩ :=
    exists_bipartite_completion A B m hm hA hB G
      (fun _ he => Finset.mem_product.mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2)
      a' b' ρ d hρ0 hd0 hρd hsum'
      (fun u hu => by
        have h1 : (a' u : ℝ) = ((rCA - dOut Bnc u : ℕ) : ℝ) - ((Si.filter (fun e => e.1 = u)).card : ℝ) := by
          exact_mod_cast Nat.cast_sub (hle_a u hu)
        linarith [ha_lo u hu, hSi_out u hu])
      (fun u hu => by
        have : (a' u : ℝ) ≤ ((rCA - dOut Bnc u : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
        linarith [ha_hi u hu])
      (fun w hw => by
        have h1 : (b' w : ℝ) = ((rCA - dIn Bnc w : ℕ) : ℝ) - ((Si.filter (fun e => e.2 = w)).card : ℝ) := by
          exact_mod_cast Nat.cast_sub (hle_b w hw)
        linarith [hb_lo w hw, hSi_in w hw])
      (fun w hw => by
        have : (b' w : ℝ) ≤ ((rCA - dIn Bnc w : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
        linarith [hb_hi w hw])
      (fun u hu => by
        have hpartR : ((E.filter (fun e => e.1 = u)).card : ℝ) =
            ((G.filter (fun e => e.1 = u)).card : ℝ) + ((Si.filter (fun e => e.1 = u)).card : ℝ) := by
          exact_mod_cast card_filter_sdiff_ge E Si hSi_sub (fun e => e.1 = u)
        have hEeq : E.filter (fun e => e.1 = u) = (D \ Bnc).filter (fun e => e.1 = u ∧ e.2 ∈ B) := by
          ext e; simp only [E, Finset.mem_filter]
          exact ⟨fun ⟨⟨hD, _, hB'⟩, h1⟩ => ⟨hD, h1, hB'⟩, fun ⟨hD, h1, hB'⟩ => ⟨⟨hD, h1 ▸ hu, hB'⟩, h1⟩⟩
        rw [hEeq] at hpartR
        linarith [hdeg_avail_out u hu, hSi_out u hu, mul_le_mul_of_nonneg_right hρd (Nat.cast_nonneg m)])
      (fun w hw => by
        have hpartR : ((E.filter (fun e => e.2 = w)).card : ℝ) =
            ((G.filter (fun e => e.2 = w)).card : ℝ) + ((Si.filter (fun e => e.2 = w)).card : ℝ) := by
          exact_mod_cast card_filter_sdiff_ge E Si hSi_sub (fun e => e.2 = w)
        have hEeq : E.filter (fun e => e.2 = w) = (D \ Bnc).filter (fun e => e.1 ∈ A ∧ e.2 = w) := by
          ext e; simp only [E, Finset.mem_filter]
          exact ⟨fun ⟨⟨hD, hA', _⟩, h2⟩ => ⟨hD, hA', h2⟩, fun ⟨hD, hA', h2⟩ => ⟨⟨hD, hA', h2 ▸ hw⟩, h2⟩⟩
        rw [hEeq] at hpartR
        linarith [hdeg_avail_in w hw, hSi_in w hw, mul_le_mul_of_nonneg_right hρd (Nat.cast_nonneg m)])
      (fun S T hSA hTB hSc hTc => by
        have hpartR : ((E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) =
            ((G.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) +
            ((Si.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by
          exact_mod_cast card_filter_sdiff_ge E Si hSi_sub (fun e => e.1 ∈ S ∧ e.2 ∈ T)
        have hEeq : E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T) =
            (D \ Bnc).filter (fun e => e.1 ∈ S ∧ e.2 ∈ T) := by
          ext e; simp only [E, Finset.mem_filter]
          exact ⟨fun ⟨⟨hD, _⟩, h1, h2⟩ => ⟨hD, h1, h2⟩, fun ⟨hD, h1, h2⟩ => ⟨⟨hD, hSA h1, hTB h2⟩, h1, h2⟩⟩
        rw [hEeq] at hpartR
        nlinarith [hcross_avail_large S T hSA hTB hSc hTc, hSi_large S T hSA hTB hSc hTc])
  have hdisj : Disjoint Si F := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp (hF_sub h2)).2 h1
  refine ⟨Si ∪ F, Finset.union_subset hSi_sub (hF_sub.trans Finset.sdiff_subset), ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hF_out u hu]
    exact Nat.add_sub_cancel' (hle_a u hu)
  · intro w hw
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hF_in w hw]
    exact Nat.add_sub_cancel' (hle_b w hw)
  · intro j u hu
    exact (hSi_av_out j u hu).trans (by exact_mod_cast (Finset.card_le_card
      (fun _ hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
        Finset.mem_union_left _ (Finset.mem_filter.mp hw).2⟩)))
  · intro j w hw
    exact (hSi_av_in j w hw).trans (by exact_mod_cast (Finset.card_le_card
      (fun _ hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
        Finset.mem_union_left _ (Finset.mem_filter.mp hu).2⟩)))
  · intro X Y hXsub hYsub hXc hYc hdens
    exact (hSi_good X Y hXsub hYsub hXc hYc hdens).trans (by exact_mod_cast (Finset.card_le_card
      (fun _ he => Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_filter.mp he).1,
        (Finset.mem_filter.mp he).2⟩)))

end Pair

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice
