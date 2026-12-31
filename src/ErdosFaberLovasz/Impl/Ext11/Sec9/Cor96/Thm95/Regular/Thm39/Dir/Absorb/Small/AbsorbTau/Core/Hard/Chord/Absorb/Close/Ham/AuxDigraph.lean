import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham.AuxDigraphBase

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux

section AuxDigraph

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma auxDigraph_pairArcCard_D_ge
    {m : ℕ} {d η ε : ℝ} (hd : 0 < d) (hd1 : d < 1) (hη : 0 < η) (hε_le : ε ≤ d / 32)
    {D : Finset (V × V)} {Vi Vj A B SV YV : Finset V}
    (hVi : Vi.card = m) (hVj : Vj.card = m)
    (hAVi : A ⊆ Vi) (hBVj : B ⊆ Vj)
    (hSV_sub : SV ⊆ A) (hYV_sub : YV ⊆ B)
    (hAB : A.card = B.card)
    (hD_reg : IsEpsRegular ε D Vi Vj ∧ d ≤ pairDensity D Vi Vj)
    (hD_out : ∀ u ∈ A, (d / 4) * (m : ℝ) ≤ ((B.filter (fun w => (u, w) ∈ D)).card : ℝ))
    (hD_in : ∀ w ∈ B, (d / 4) * (m : ℝ) ≤ ((A.filter (fun u => (u, w) ∈ D)).card : ℝ))
    (hm_pos : (0 : ℝ) < (m : ℝ))
    (hSV_pos : (0 : ℝ) < (SV.card : ℝ)) (hYV_pos : (0 : ℝ) < (YV.card : ℝ))
    (hR_lt : ((B.card - YV.card : ℕ) : ℝ) < (SV.card : ℝ) + hamNuT46 d η * (A.card : ℝ)) :
    (3 * d / 16) * (SV.card : ℝ) * (YV.card : ℝ) ≤ (pairArcCard D SV YV : ℝ) := by
  obtain ⟨hρ0, _, hρ1⟩ := closeRhoCA_pos_lt hd hd1 hη
  have hA_le_m : (A.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.card_le_card hAVi).trans_eq hVi
  have hSV_le_A : SV.card ≤ A.card := Finset.card_le_card hSV_sub
  have hYV_le_B : YV.card ≤ B.card := Finset.card_le_card hYV_sub
  have hSV_le_m : (SV.card : ℝ) ≤ (m : ℝ) := le_trans (by exact_mod_cast hSV_le_A) hA_le_m
  have hYV_le_m : (YV.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.card_le_card (hYV_sub.trans hBVj)).trans_eq hVj
  by_cases hR_sm : ((B.card - YV.card : ℕ) : ℝ) ≤ (d / 16) * (m : ℝ)
  · rw [pairArcCard_eq_sum_out, Nat.cast_sum]
    have hterm : ∀ u ∈ SV, (3 * d / 16) * (YV.card : ℝ) ≤ ((YV.filter (fun w => (u, w) ∈ D)).card : ℝ) := by
      intro u hu
      have h1 := hD_out u (hSV_sub hu)
      have hdiff : (B \ YV).card = B.card - YV.card := Finset.card_sdiff hYV_sub
      have hsub_f : B.filter (fun w => (u, w) ∈ D) ⊆ YV.filter (fun w => (u, w) ∈ D) ∪ (B \ YV) := fun w hw => by
        rcases Finset.mem_filter.mp hw with ⟨hwB, hwD⟩
        by_cases hwY : w ∈ YV
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwY, hwD⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwB, hwY⟩)
      have hcler : ((B.filter (fun w => (u, w) ∈ D)).card : ℝ) ≤
          ((YV.filter (fun w => (u, w) ∈ D)).card : ℝ) + ((B.card - YV.card : ℕ) : ℝ) := by
        rw [← hdiff]; exact_mod_cast (Finset.card_le_card hsub_f).trans (Finset.card_union_le _ _)
      have hmul : (3 * d / 16) * (YV.card : ℝ) ≤ (3 * d / 16) * (m : ℝ) := mul_le_mul_of_nonneg_left hYV_le_m (by positivity)
      linarith
    calc (3 * d / 16) * (SV.card : ℝ) * (YV.card : ℝ) = ∑ _u ∈ SV, (3 * d / 16) * (YV.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ u ∈ SV, ((YV.filter (fun w => (u, w) ∈ D)).card : ℝ) := Finset.sum_le_sum hterm
  · by_cases hSc_sm : ((A.card - SV.card : ℕ) : ℝ) ≤ (d / 16) * (m : ℝ)
    · rw [pairArcCard_eq_sum_in, Nat.cast_sum]
      have hterm : ∀ w ∈ YV, (3 * d / 16) * (SV.card : ℝ) ≤ ((SV.filter (fun u => (u, w) ∈ D)).card : ℝ) := by
        intro w hw
        have h1 := hD_in w (hYV_sub hw)
        have hdiff : (A \ SV).card = A.card - SV.card := Finset.card_sdiff hSV_sub
        have hsub_f : A.filter (fun u => (u, w) ∈ D) ⊆ SV.filter (fun u => (u, w) ∈ D) ∪ (A \ SV) := fun u hu => by
          rcases Finset.mem_filter.mp hu with ⟨huA, huD⟩
          by_cases huS : u ∈ SV
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huS, huD⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huA, huS⟩)
        have hcle : ((A.filter (fun u => (u, w) ∈ D)).card : ℝ) ≤
            ((SV.filter (fun u => (u, w) ∈ D)).card : ℝ) + ((A.card - SV.card : ℕ) : ℝ) := by
          rw [← hdiff]; exact_mod_cast (Finset.card_le_card hsub_f).trans (Finset.card_union_le _ _)
        have hmul : (3 * d / 16) * (SV.card : ℝ) ≤ (3 * d / 16) * (m : ℝ) := mul_le_mul_of_nonneg_left hSV_le_m (by positivity)
        linarith
      calc (3 * d / 16) * (SV.card : ℝ) * (YV.card : ℝ) = ∑ _w ∈ YV, (3 * d / 16) * (SV.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ w ∈ YV, ((SV.filter (fun u => (u, w) ∈ D)).card : ℝ) := Finset.sum_le_sum hterm
    · push_neg at hR_sm hSc_sm
      have hν0 : 0 < hamNuT46 d η := (hamParams_valid hd hd1 hη).2.2.1
      have hν_d : hamNuT46 d η ≤ d / 32 := by
        have h1 : closeTau0 d η ≤ d / 32 := by unfold closeTau0 closeAlpha0; nlinarith
        linarith [hamNuT46_lt_tau hd hd1 hη]
      have hνm : hamNuT46 d η * (A.card : ℝ) ≤ (d / 32) * (m : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hA_le_m (le_of_lt hν0)) (mul_le_mul_of_nonneg_right hν_d (le_of_lt hm_pos))
      have hεm : ε * (m : ℝ) ≤ (d / 32) * (m : ℝ) := mul_le_mul_of_nonneg_right hε_le (le_of_lt hm_pos)
      have hSV_big : ε * (Vi.card : ℝ) ≤ (SV.card : ℝ) := by rw [hVi]; linarith
      have hYV_big : ε * (Vj.card : ℝ) ≤ (YV.card : ℝ) := by
        rw [hVj]
        have hsubA : ((A.card - SV.card : ℕ) : ℝ) = (A.card : ℝ) - (SV.card : ℝ) := Nat.cast_sub hSV_le_A
        have hsubB : ((B.card - YV.card : ℕ) : ℝ) = (A.card : ℝ) - (YV.card : ℝ) := by rw [Nat.cast_sub hYV_le_B, hAB]
        linarith
      have hreg1 := hD_reg.1 SV YV (hSV_sub.trans hAVi) (hYV_sub.trans hBVj) hSV_big hYV_big
      have hdens_ge : 3 * d / 16 ≤ pairDensity D SV YV := by have h1 := (abs_le.mp hreg1).2; linarith [hD_reg.2]
      unfold pairDensity at hdens_ge
      have hmul := (le_div_iff₀ (mul_pos hSV_pos hYV_pos)).mp hdens_ge
      linarith

private lemma auxDigraph_isRobustOutExpander
    {m : ℕ} {d η ε : ℝ} (hd : 0 < d) (hd1 : d < 1) (hη : 0 < η) (hε_le : ε ≤ d / 32)
    {D Bc U : Finset (V × V)} {Vi Vj A B : Finset V}
    (hVi : Vi.card = m) (hVj : Vj.card = m) (hAVi : A ⊆ Vi) (hBVj : B ⊆ Vj)
    (hD_reg : IsEpsRegular ε D Vi Vj ∧ d ≤ pairDensity D Vi Vj)
    (hBc_good : ∀ X Y : Finset V, X ⊆ Vi → Y ⊆ Vj →
      (closeTau0 d η / 2) * (m : ℝ) ≤ (X.card : ℝ) →
      (closeTau0 d η / 2) * (m : ℝ) ≤ (Y.card : ℝ) →
      ((closeRhoCA d η / 4) * pairDensity D X Y - closeRhoCA d η * d / 32) *
          (X.card : ℝ) * (Y.card : ℝ) ≤ (pairArcCard Bc X Y : ℝ))
    (hD_out : ∀ u ∈ A, (d / 4) * (m : ℝ) ≤ ((B.filter (fun w => (u, w) ∈ D)).card : ℝ))
    (hD_in : ∀ w ∈ B, (d / 4) * (m : ℝ) ≤ ((A.filter (fun u => (u, w) ∈ D)).card : ℝ))
    (hU_deg : ∀ v : V,
      (dOut U v : ℝ) ≤ (closeRhoCA d η * d * closeAlpha0 d η / 32768) * (m : ℝ) ∧
      (dIn U v : ℝ) ≤ (closeRhoCA d η * d * closeAlpha0 d η / 32768) * (m : ℝ))
    (hm_large : (1 : ℝ) ≤ (closeRhoCA d η * d * closeAlpha0 d η / 1024) * (m : ℝ))
    (g : {a // a ∈ A} ≃ {b // b ∈ B}) (hApos : 0 < A.card)
    (hdeg_m : ∀ v : {a // a ∈ A},
      closeAlpha0 d η * (m : ℝ) ≤ (dOut (auxDigraph Bc U A B g) v : ℝ) ∧
      closeAlpha0 d η * (m : ℝ) ≤ (dIn (auxDigraph Bc U A B g) v : ℝ)) :
    IsRobustOutExpander (hamNuT46 d η) (closeTau0 d η) (auxDigraph Bc U A B g) := by
  obtain ⟨hρ0, _, hρ1⟩ := closeRhoCA_pos_lt hd hd1 hη
  obtain ⟨hα0, hα1, hν0, hντ, h100⟩ := hamParams_valid hd hd1 hη
  have hτ0 : 0 < closeTau0 d η := by unfold closeTau0; positivity
  set G := auxDigraph Bc U A B g
  set m' := Fintype.card {a // a ∈ A}
  have hm'_eq : m' = A.card := Fintype.card_coe A
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by rw [hm'_eq]; exact_mod_cast hApos
  have hm'_le : (m' : ℝ) ≤ (m : ℝ) := by
    rw [hm'_eq]; exact_mod_cast (Finset.card_le_card hAVi).trans_eq hVi
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hm'_pos hm'_le
  have hAB : A.card = B.card := by
    rw [← Fintype.card_coe A, ← Fintype.card_coe B]; exact Fintype.card_congr g
  refine ⟨hντ, by linarith, ?_⟩
  intro S hS_lo hS_hi
  by_contra hlt
  push_neg at hlt
  set R := robustOutNbrs (hamNuT46 d η) G S
  set YA := Finset.univ \ R
  have hR_le : R.card ≤ m' := by simpa [m'] using Finset.card_le_univ R
  have hR_YA : R.card + YA.card = m' := by
    have h := Finset.card_sdiff (Finset.subset_univ R)
    rw [Finset.card_univ] at h; change YA.card = m' - R.card at h; omega
  have hR_YA_r : (R.card : ℝ) + (YA.card : ℝ) = (m' : ℝ) := by exact_mod_cast hR_YA
  have hYA_sum : ((∑ v ∈ YA, (inNbrs G v ∩ S).card : ℕ) : ℝ) ≤
      (YA.card : ℝ) * (hamNuT46 d η * (m' : ℝ)) := by
    rw [Nat.cast_sum]
    calc ∑ v ∈ YA, ((inNbrs G v ∩ S).card : ℝ)
        ≤ ∑ _v ∈ YA, (hamNuT46 d η * (m' : ℝ)) := Finset.sum_le_sum (fun v hv => by
            have hvR : v ∉ R := (Finset.mem_sdiff.mp hv).2
            simp only [R, robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvR
            exact le_of_lt hvR)
      _ = (YA.card : ℝ) * (hamNuT46 d η * (m' : ℝ)) := by simp
  by_cases hS_small : (S.card : ℝ) < (closeTau0 d η / 2) * (m : ℝ)
  · have hlow : (S.card : ℝ) * (closeAlpha0 d η * (m : ℝ)) ≤ ((∑ u ∈ S, dOut G u : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      calc (S.card : ℝ) * (closeAlpha0 d η * (m : ℝ))
          = ∑ _u ∈ S, (closeAlpha0 d η * (m : ℝ)) := by simp
        _ ≤ ∑ u ∈ S, (dOut G u : ℝ) := Finset.sum_le_sum (fun u _ => (hdeg_m u).1)
    have hup : ((∑ v : {a // a ∈ A}, (inNbrs G v ∩ S).card : ℕ) : ℝ) ≤
        (R.card : ℝ) * (S.card : ℝ) + (m' : ℝ) * (hamNuT46 d η * (m' : ℝ)) := by
      have hunion : R ∪ YA = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ R)
      rw [Nat.cast_sum, ← hunion, Finset.sum_union (Finset.disjoint_sdiff (s := R) (t := Finset.univ))]
      have hR_sum : ∑ v ∈ R, ((inNbrs G v ∩ S).card : ℝ) ≤ (R.card : ℝ) * (S.card : ℝ) := by
        calc ∑ v ∈ R, ((inNbrs G v ∩ S).card : ℝ)
            ≤ ∑ _v ∈ R, (S.card : ℝ) := Finset.sum_le_sum (fun _ _ => by
                exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
          _ = (R.card : ℝ) * (S.card : ℝ) := by simp
      have hYA_le : (YA.card : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (by omega : YA.card ≤ m')
      have hmul : (YA.card : ℝ) * (hamNuT46 d η * (m' : ℝ)) ≤
          (m' : ℝ) * (hamNuT46 d η * (m' : ℝ)) := mul_le_mul_of_nonneg_right hYA_le (by positivity)
      rw [Nat.cast_sum] at hYA_sum; linarith
    rw [← sum_dOut_eq_sum_inNbrs_inter G S] at hup
    exact aux_case1_contra hρ0 hd hd1 hρ1 rfl rfl rfl hm'_pos hm'_le hS_lo hS_small hlt (le_trans hlow hup)
  · push_neg at hS_small
    have hν_lt_τ := hamNuT46_lt_tau hd hd1 hη
    have hYA_pos : 0 < YA.card := by
      have hR_lt' : (R.card : ℝ) < (m' : ℝ) := by
        have := mul_lt_mul_of_pos_right hν_lt_τ hm'_pos; linarith
      have : R.card < m' := by exact_mod_cast hR_lt'
      omega
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp hYA_pos
    have hv0_in : ((inNbrs G v0 ∩ S).card : ℝ) < hamNuT46 d η * (m' : ℝ) := by
      have hv0R : v0 ∉ R := (Finset.mem_sdiff.mp hv0).2
      simp only [R, robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv0R
      exact hv0R
    have hm'_sub_S : closeAlpha0 d η * (m : ℝ) - hamNuT46 d η * (m' : ℝ) ≤
        (m' : ℝ) - (S.card : ℝ) := by
      have hsub : inNbrs G v0 \ S ⊆ Finset.univ \ S :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
      have hcard1 : (inNbrs G v0).card - (inNbrs G v0 ∩ S).card ≤ m' - S.card := by
        have hs1 := Finset.card_sdiff_add_card_inter (inNbrs G v0) S
        have hs2 := Finset.card_sdiff (Finset.subset_univ S); rw [Finset.card_univ] at hs2
        have hle := Finset.card_le_card hsub; omega
      have hcard1r : (dIn G v0 : ℝ) - ((inNbrs G v0 ∩ S).card : ℝ) ≤ (m' : ℝ) - (S.card : ℝ) := by
        have hle1 : (inNbrs G v0 ∩ S).card ≤ (inNbrs G v0).card :=
          Finset.card_le_card Finset.inter_subset_left
        have hle2 : S.card ≤ m' := by simpa [m'] using Finset.card_le_univ S
        rw [← card_inNbrs_eq_dIn G v0]
        have hcast : (((inNbrs G v0).card - (inNbrs G v0 ∩ S).card : ℕ) : ℝ) ≤
            ((m' - S.card : ℕ) : ℝ) := by exact_mod_cast hcard1
        rwa [Nat.cast_sub hle1, Nat.cast_sub hle2] at hcast
      linarith [(hdeg_m v0).2]
    have hYA_ge_α : (closeAlpha0 d η / 2) * (m : ℝ) ≤ (YA.card : ℝ) := by
      have hν_α : 2 * hamNuT46 d η ≤ closeAlpha0 d η / 2 := by
        have : closeTau0 d η ≤ closeAlpha0 d η / 4 := by unfold closeTau0; linarith
        linarith
      have hmul : 2 * hamNuT46 d η * (m' : ℝ) ≤ (closeAlpha0 d η / 2) * (m : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hm'_le (by positivity))
          (mul_le_mul_of_nonneg_right hν_α (le_of_lt hm_pos))
      linarith
    have hYA_ge_τ : (closeTau0 d η / 2) * (m : ℝ) ≤ (YA.card : ℝ) := by
      have hτα : closeTau0 d η / 2 ≤ closeAlpha0 d η / 2 := by unfold closeTau0; linarith
      exact le_trans (mul_le_mul_of_nonneg_right hτα (le_of_lt hm_pos)) hYA_ge_α
    set SV : Finset V := S.image Subtype.val
    set YV : Finset V := YA.image (fun v => (g v).1)
    have hSV_card : SV.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hYV_card : YV.card = YA.card :=
      Finset.card_image_of_injective _ (fun _ _ h => g.injective (Subtype.ext h))
    have hSV_sub_A : SV ⊆ A := fun _ hx => by
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2
    have hYV_sub_B : YV ⊆ B := fun _ hy => by
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩; exact (g v).2
    have hSV_pos : (0 : ℝ) < (SV.card : ℝ) := by
      rw [hSV_card]; exact lt_of_lt_of_le (by positivity) hS_small
    have hYV_pos : (0 : ℝ) < (YV.card : ℝ) := by rw [hYV_card]; exact_mod_cast hYA_pos
    have hBYV_eq : B.card - YV.card = R.card := by rw [← hAB, ← hm'_eq, hYV_card]; omega
    have hD_dens : (3 * d / 16) * (SV.card : ℝ) * (YV.card : ℝ) ≤ (pairArcCard D SV YV : ℝ) :=
      auxDigraph_pairArcCard_D_ge hd hd1 hη hε_le hVi hVj hAVi hBVj hSV_sub_A hYV_sub_B hAB
        hD_reg hD_out hD_in hm_pos hSV_pos hYV_pos
        (by rw [hBYV_eq, hSV_card, ← hm'_eq]; exact hlt)
    have hBc_lb : (closeRhoCA d η * d / 64) * (S.card : ℝ) * (YA.card : ℝ) ≤
        (pairArcCard Bc SV YV : ℝ) := by
      have hgood := hBc_good SV YV (hSV_sub_A.trans hAVi) (hYV_sub_B.trans hBVj)
        (by rw [hSV_card]; exact hS_small) (by rw [hYV_card]; exact hYA_ge_τ)
      have hpd : 3 * d / 16 ≤ pairDensity D SV YV := by
        unfold pairDensity; rw [le_div_iff₀ (mul_pos hSV_pos hYV_pos)]; linarith
      have hcoef : closeRhoCA d η * d / 64 ≤
          (closeRhoCA d η / 4) * pairDensity D SV YV - closeRhoCA d η * d / 32 := by
        have := mul_le_mul_of_nonneg_left hpd (by positivity : (0 : ℝ) ≤ closeRhoCA d η / 4)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef (le_of_lt (mul_pos hSV_pos hYV_pos))
      rw [hSV_card, hYV_card] at hgood hmul; linarith
    have hBc_ub : (pairArcCard Bc SV YV : ℝ) ≤
        ((∑ v ∈ YA, (inNbrs G v ∩ S).card : ℕ) : ℝ) +
          (S.card : ℝ) * ((closeRhoCA d η * d * closeAlpha0 d η / 32768) * (m : ℝ)) +
          (S.card : ℝ) := by
      have hnatr : (pairArcCard Bc SV YV : ℝ) ≤
          ((∑ v ∈ YA, (inNbrs G v ∩ S).card : ℕ) : ℝ) +
            ((∑ u ∈ SV, dOut U u : ℕ) : ℝ) + (S.card : ℝ) := by
        exact_mod_cast pairArcCard_Bc_le_aux Bc U A B g S YA
      have hUsum : ((∑ u ∈ SV, dOut U u : ℕ) : ℝ) ≤
          (S.card : ℝ) * ((closeRhoCA d η * d * closeAlpha0 d η / 32768) * (m : ℝ)) := by
        rw [Nat.cast_sum]
        calc ∑ u ∈ SV, (dOut U u : ℝ)
            ≤ ∑ _u ∈ SV, ((closeRhoCA d η * d * closeAlpha0 d η / 32768) * (m : ℝ)) :=
              Finset.sum_le_sum (fun u _ => (hU_deg u).1)
          _ = (S.card : ℝ) * ((closeRhoCA d η * d * closeAlpha0 d η / 32768) * (m : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, hSV_card]
      linarith
    exact aux_case2_contra hρ0 hd hd1 hρ1 rfl rfl rfl hm_pos hm'_le hS_small hYA_ge_α
      hm_large hYA_sum (le_trans hBc_lb hBc_ub)

-- Main auxiliary digraph theorem: produces a cyclic ordering f on A such that
-- every edge (a, g (cycPerm f a)) lies in Bc \ U.
theorem exists_cyclic_matching_of_good_slice
    {m : ℕ} {d η ε : ℝ} (hd : 0 < d) (hd1 : d < 1) (hη : 0 < η) (hε_le : ε ≤ d / 32)
    {D Bc U : Finset (V × V)} {Vi Vj A B : Finset V}
    (hVi : Vi.card = m) (hVj : Vj.card = m) (hAVi : A ⊆ Vi) (hBVj : B ⊆ Vj)
    (hD_reg : IsEpsRegular ε D Vi Vj ∧ d ≤ pairDensity D Vi Vj)
    (hBc_good : ∀ X Y : Finset V, X ⊆ Vi → Y ⊆ Vj →
      (closeTau0 d η / 2) * (m : ℝ) ≤ (X.card : ℝ) →
      (closeTau0 d η / 2) * (m : ℝ) ≤ (Y.card : ℝ) →
      ((closeRhoCA d η / 4) * pairDensity D X Y - closeRhoCA d η * d / 32) *
          (X.card : ℝ) * (Y.card : ℝ) ≤ (pairArcCard Bc X Y : ℝ))
    (hBc_out : ∀ u ∈ A, (closeRhoCA d η * d / 16) * (m : ℝ) ≤
      ((B.filter (fun w => (u, w) ∈ Bc)).card : ℝ))
    (hBc_in : ∀ w ∈ B, (closeRhoCA d η * d / 16) * (m : ℝ) ≤
      ((A.filter (fun u => (u, w) ∈ Bc)).card : ℝ))
    (hD_out : ∀ u ∈ A, (d / 4) * (m : ℝ) ≤ ((B.filter (fun w => (u, w) ∈ D)).card : ℝ))
    (hD_in : ∀ w ∈ B, (d / 4) * (m : ℝ) ≤ ((A.filter (fun u => (u, w) ∈ D)).card : ℝ))
    (hU_deg : ∀ v : V,
      (dOut U v : ℝ) ≤ (closeRhoCA d η * d * closeAlpha0 d η / 32768) * (m : ℝ) ∧
      (dIn U v : ℝ) ≤ (closeRhoCA d η * d * closeAlpha0 d η / 32768) * (m : ℝ))
    (hm_large : (1 : ℝ) ≤ (closeRhoCA d η * d * closeAlpha0 d η / 1024) * (m : ℝ))
    (g : {a // a ∈ A} ≃ {b // b ∈ B}) {n0 : ℕ}
    (hT46 : ∀ {W : Type} [Fintype W] [DecidableEq W], n0 ≤ Fintype.card W →
      ∀ G : Finset (W × W), IsLooplessDigraph G →
        IsRobustOutExpander (hamNuT46 d η) (closeTau0 d η) G →
        (∀ v : W, closeAlpha0 d η * (Fintype.card W : ℝ) ≤ (dOut G v : ℝ) ∧
          closeAlpha0 d η * (Fintype.card W : ℝ) ≤ (dIn G v : ℝ)) →
        ∃ C : Finset (W × W), IsDirHamiltonCycle G C)
    (hA_n0 : n0 ≤ A.card) (hApos : 0 < A.card) :
    ∃ f : Fin A.card ≃ {a // a ∈ A},
      ∀ a : {a // a ∈ A}, (a.1, (g (cycPerm hApos f a)).1) ∈ Bc \ U := by
  obtain ⟨hρ0, _, hρ1⟩ := closeRhoCA_pos_lt hd hd1 hη
  obtain ⟨hα0, _, _, _, _⟩ := hamParams_valid hd hd1 hη
  set G := auxDigraph Bc U A B g
  set m' := Fintype.card {a // a ∈ A}
  have hm'_eq : m' = A.card := Fintype.card_coe A
  have hm'_le : (m' : ℝ) ≤ (m : ℝ) := by
    rw [hm'_eq]; exact_mod_cast (Finset.card_le_card hAVi).trans_eq hVi
  have h1_le_α : (1 : ℝ) ≤ (closeAlpha0 d η / 2) * (m : ℝ) := by
    have hαm_nn : 0 ≤ closeAlpha0 d η * (m : ℝ) := by positivity
    have hcoef : closeRhoCA d η * d / 1024 ≤ 1 / 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hcoef hαm_nn; linarith
  have hU_le_α : (closeRhoCA d η * d * closeAlpha0 d η / 32768) * (m : ℝ) ≤
      (closeAlpha0 d η / 2) * (m : ℝ) := by
    have hαm_nn : 0 ≤ closeAlpha0 d η * (m : ℝ) := by positivity
    have hcoef : closeRhoCA d η * d / 32768 ≤ 1 / 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hcoef hαm_nn; linarith
  have hdeg_m : ∀ v : {a // a ∈ A},
      closeAlpha0 d η * (m : ℝ) ≤ (dOut G v : ℝ) ∧ closeAlpha0 d η * (m : ℝ) ≤ (dIn G v : ℝ) := by
    intro v
    have h2α : closeRhoCA d η * d / 16 = 2 * closeAlpha0 d η := by unfold closeAlpha0; ring
    constructor
    · have h1r : ((B.filter (fun w => (v.1, w) ∈ Bc)).card : ℝ) ≤
          (dOut G v : ℝ) + (dOut U v.1 : ℝ) + 1 := by
        exact_mod_cast auxDigraph_dOut_ge Bc U A B g v
      have h2 := hBc_out v.1 v.2; rw [h2α] at h2; linarith [(hU_deg v.1).1]
    · have h1r : ((A.filter (fun u => (u, (g v).1) ∈ Bc)).card : ℝ) ≤
          (dIn G v : ℝ) + (dIn U (g v).1 : ℝ) + 1 := by
        exact_mod_cast auxDigraph_dIn_ge Bc U A B g v
      have h2 := hBc_in (g v).1 (g v).2; rw [h2α] at h2; linarith [(hU_deg (g v).1).2]
  have hdeg : ∀ v : {a // a ∈ A},
      closeAlpha0 d η * (m' : ℝ) ≤ (dOut G v : ℝ) ∧
      closeAlpha0 d η * (m' : ℝ) ≤ (dIn G v : ℝ) := fun v =>
    ⟨le_trans (mul_le_mul_of_nonneg_left hm'_le (le_of_lt hα0)) (hdeg_m v).1,
     le_trans (mul_le_mul_of_nonneg_left hm'_le (le_of_lt hα0)) (hdeg_m v).2⟩
  have hexp := auxDigraph_isRobustOutExpander hd hd1 hη hε_le hVi hVj hAVi hBVj hD_reg
    hBc_good hD_out hD_in hU_deg hm_large g hApos hdeg_m
  obtain ⟨C, _, hCsub, f0, hCeq⟩ :=
    hT46 (by rw [Fintype.card_coe A]; exact hA_n0) G (auxDigraph_loopless Bc U A B g) hexp hdeg
  let f : Fin A.card ≃ {a // a ∈ A} := (Fin.castOrderIso hm'_eq.symm).toEquiv.trans f0
  refine ⟨f, fun a => ?_⟩
  set i : Fin A.card := f.symm a
  have hfi : f i = a := f.apply_symm_apply a
  let i0 : Fin m' := ⟨i.1, by rw [hm'_eq]; exact i.2⟩
  have hmemG : dirCycleEdge (by omega : 0 < m') f0 i0 ∈ G :=
    hCsub (by rw [hCeq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i0))
  have hsrc : f0 i0 = a := by have : f i = f0 i0 := rfl; rw [← this, hfi]
  have hdst : f0 ⟨(i0.1 + 1) % m', Nat.mod_lt _ (by omega)⟩ = cycPerm hApos f a := by
    rw [← hfi, cycPerm_apply]
    change f0 ⟨(i.1 + 1) % m', _⟩ = f0 ⟨(i.1 + 1) % A.card, _⟩
    congr 1; ext; simp [hm'_eq]
  have hp := (Finset.mem_filter.mp hmemG).2.2
  simp only [dirCycleEdge] at hp; rw [hsrc, hdst] at hp; exact hp

end AuxDigraph

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham
