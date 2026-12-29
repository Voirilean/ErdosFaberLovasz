import Mathlib
import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11Cases
import ErdosFaberLovasz.Specs.Sec11A1
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Helpers
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Steps4To7

/-!
# Section 11 (Case A2), Steps 8–10: Residual Graph Lower-Regularity, Degree Bounds, and Final Colouring

Starting from `A2PreFinal p n` (Steps 4–7), this file executes:
* Step 8 (F2): Proves `IsLowerRegular (p.ρ1 / 4) (p.ε1 ^ (1/3)) Rfinal` via `Helpers.isLowerRegular_Rfinal`
  and the degree-deficit bound `Δ - finsetDeg Rfinal v ≤ 22 * p.ε1 * n` for all `v : V`.
* Step 9: Proves `finsetDeg Rfinal v ≤ Δ` for all `v : V` (where `Δ := Cfinal.card`) and injects
  the set of maximum-degree vertices `{v | finsetDeg Rfinal v = Δ}` into `Cprev \ Cdiff`, yielding
  `Δ ≤ #{v | finsetDeg Rfinal v < Δ}`.
* Step 10: Applies `h9.cor96` to obtain `HasProperEdgeColoring Rfinal Δ` and glues it with
  `Mprev` on `Cprev` to obtain `HasProperEdgeColoring H n`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Steps8To10

open scoped BigOperators Classical
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Sec11Cases
open ErdosFaberLovasz.Specs.Sec11A1
open ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Helpers
open ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Steps4To7

section Helpers

private lemma finsetDeg_partition_eq {V : Type} [DecidableEq V] {n : ℕ}
    {H Rfinal : Finset (Finset V)} {Cprev : Finset (Fin n)}
    {Mprev : Fin n → Finset (Finset V)}
    (hmatch : ∀ c ∈ Cprev, IsMatching (Mprev c))
    (hM_sub : ∀ c ∈ Cprev, Mprev c ⊆ H)
    (hM_disj : ∀ c1 ∈ Cprev, ∀ c2 ∈ Cprev, c1 ≠ c2 → Disjoint (Mprev c1) (Mprev c2))
    (hR_sub : Rfinal ⊆ H)
    (hR_disj : ∀ c ∈ Cprev, Disjoint (Mprev c) Rfinal)
    (hcover : ∀ e ∈ H, e ∈ Rfinal ∨ ∃ c ∈ Cprev, e ∈ Mprev c)
    (w : V) :
    finsetDeg H w = finsetDeg Rfinal w + (Cprev.filter (fun c => w ∈ vertsOf (Mprev c))).card := by
  have hunion : H.filter (fun e => w ∈ e) =
      Rfinal.filter (fun e => w ∈ e) ∪
      Cprev.biUnion (fun c => (Mprev c).filter (fun e => w ∈ e)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨heH, hwe⟩
      rcases hcover e heH with heR | ⟨c, hc, heM⟩
      · exact Or.inl ⟨heR, hwe⟩
      · exact Or.inr ⟨c, hc, heM, hwe⟩
    · rintro (⟨heR, hwe⟩ | ⟨c, hc, heM, hwe⟩)
      · exact ⟨hR_sub heR, hwe⟩
      · exact ⟨hM_sub c hc heM, hwe⟩
  have hdisj_UR : Disjoint (Rfinal.filter (fun e => w ∈ e))
      (Cprev.biUnion (fun c => (Mprev c).filter (fun e => w ∈ e))) := by
    rw [Finset.disjoint_left]
    intro e heR heU
    rw [Finset.mem_biUnion] at heU
    rcases heU with ⟨c, hc, heM⟩
    exact Finset.disjoint_left.mp (hR_disj c hc) (Finset.mem_filter.mp heM).1 (Finset.mem_filter.mp heR).1
  have hpw : (Cprev : Set (Fin n)).PairwiseDisjoint (fun c => (Mprev c).filter (fun e => w ∈ e)) := by
    intro c1 hc1 c2 hc2 hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hM_disj c1 hc1 c2 hc2 hne)
  have hcard_bi : (Cprev.biUnion (fun c => (Mprev c).filter (fun e => w ∈ e))).card =
      (Cprev.filter (fun c => w ∈ vertsOf (Mprev c))).card := by
    rw [Finset.card_biUnion hpw, Finset.card_filter]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    by_cases hw : w ∈ vertsOf (Mprev c)
    · rw [if_pos hw]
      unfold vertsOf at hw
      rw [Finset.mem_biUnion] at hw
      rcases hw with ⟨e0, he0M, hwe0⟩
      have heq : (Mprev c).filter (fun e => w ∈ e) = {e0} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨heM, hwe⟩
          by_contra hne
          exact Finset.disjoint_left.mp (hmatch c hc e heM e0 he0M hne) hwe hwe0
        · rintro rfl; exact ⟨he0M, hwe0⟩
      rw [heq, Finset.card_singleton]
    · rw [if_neg hw]
      have hemp : (Mprev c).filter (fun e => w ∈ e) = ∅ := by
        rw [Finset.eq_empty_iff_forall_not_mem]
        intro e he
        rw [Finset.mem_filter] at he
        exact hw (Finset.mem_biUnion.mpr ⟨e, he.1, he.2⟩)
      rw [hemp, Finset.card_empty]
  unfold finsetDeg
  rw [hunion, Finset.card_union_of_disjoint hdisj_UR, hcard_bi]

private lemma glue_coloring {V : Type} [DecidableEq V] {n : ℕ}
    {H Rfinal : Finset (Finset V)} {Cprev Cfinal : Finset (Fin n)}
    {Mprev : Fin n → Finset (Finset V)}
    (hdisj_CF : Disjoint Cprev Cfinal)
    (hmatch : ∀ c ∈ Cprev, IsMatching (Mprev c))
    (hcover : ∀ e ∈ H, e ∈ Rfinal ∨ ∃ c ∈ Cprev, e ∈ Mprev c)
    (hcol_R : HasProperEdgeColoring Rfinal Cfinal.card) :
    HasProperEdgeColoring H n := by
  rcases hcol_R with ⟨φR, hpropR⟩
  let eF := Cfinal.equivFin
  have hex : ∀ e : {e // e ∈ H}, e.1 ∉ Rfinal → ∃ c ∈ Cprev, e.1 ∈ Mprev c := fun e hnot =>
    (hcover e.1 e.2).resolve_left hnot
  let φ : {e // e ∈ H} → Fin n := fun e =>
    if heR : e.1 ∈ Rfinal then (eF.symm (φR ⟨e.1, heR⟩)).1
    else Classical.choose (hex e heR)
  refine ⟨φ, ?_⟩
  intro e1 e2 hne hinter hcol
  dsimp only [φ] at hcol
  by_cases h1 : e1.1 ∈ Rfinal <;> by_cases h2 : e2.1 ∈ Rfinal
  · rw [dif_pos h1, dif_pos h2] at hcol
    have hφeq : φR ⟨e1.1, h1⟩ = φR ⟨e2.1, h2⟩ := eF.symm.injective (Subtype.ext hcol)
    have hneR : (⟨e1.1, h1⟩ : {e // e ∈ Rfinal}) ≠ ⟨e2.1, h2⟩ := fun h =>
      hne (Subtype.ext (congrArg (fun x : {e // e ∈ Rfinal} => x.1) h))
    exact hpropR ⟨e1.1, h1⟩ ⟨e2.1, h2⟩ hneR hinter hφeq
  · rw [dif_pos h1, dif_neg h2] at hcol
    have hcF : (eF.symm (φR ⟨e1.1, h1⟩)).1 ∈ Cfinal := (eF.symm (φR ⟨e1.1, h1⟩)).2
    have hcP : Classical.choose (hex e2 h2) ∈ Cprev := (Classical.choose_spec (hex e2 h2)).1
    rw [← hcol] at hcP
    exact Finset.disjoint_left.mp hdisj_CF hcP hcF
  · rw [dif_neg h1, dif_pos h2] at hcol
    have hcP : Classical.choose (hex e1 h1) ∈ Cprev := (Classical.choose_spec (hex e1 h1)).1
    have hcF : (eF.symm (φR ⟨e2.1, h2⟩)).1 ∈ Cfinal := (eF.symm (φR ⟨e2.1, h2⟩)).2
    rw [hcol] at hcP
    exact Finset.disjoint_left.mp hdisj_CF hcP hcF
  · rw [dif_neg h1, dif_neg h2] at hcol
    set c := Classical.choose (hex e1 h1)
    have hc1 : c ∈ Cprev ∧ e1.1 ∈ Mprev c := Classical.choose_spec (hex e1 h1)
    have hc2 : e2.1 ∈ Mprev c := by rw [hcol]; exact (Classical.choose_spec (hex e2 h2)).2
    have hneV : e1.1 ≠ e2.1 := fun h => hne (Subtype.ext h)
    have hdisj := hmatch c hc1.1 e1.1 hc1.2 e2.1 hc2 hneV
    exact hinter (Finset.disjoint_iff_inter_eq_empty.mp hdisj)

end Helpers

/-- Pointwise execution of Steps 8–10 with opaque `p : EFLParams`. -/
private lemma steps8to10_pointwise {V : Type} [Fintype V] [DecidableEq V]
    (p : EFLParams) (n : ℕ) (hcard : Fintype.card V = n)
    (H : Finset (Finset V)) (φ : {e // e ∈ a1S0 p H} → Fin n)
    (hlin : IsLinearHypergraph H) (hge2 : ∀ e ∈ H, 2 ≤ e.card)
    (hTypeA : TypeA p n (a1S0 p H) φ) (hFull : IsFull p.ρ1 p.ε1 H)
    (hPre : A2PreFinal p n)
    (hρ1 : 0 < p.ρ1) (hρ1_q : p.ρ1 ≤ 1 / 4)
    (hε1 : 0 < p.ε1) (hε1_q : p.ε1 ≤ 1 / 4)
    (hε1_23 : 21 * p.ε1 ^ ((2 : ℝ) / 3) ≤ 1 / 4)
    (hγ1 : 0 < p.γ1) (hsqrtγ1_ρ1ε1 : 15 * Real.sqrt p.γ1 ≤ p.ρ1 * p.ε1 / 4)
    (hsqrtγ1_ρ1ε1_13 : 15 * Real.sqrt p.γ1 ≤ (p.ρ1 / 16) * p.ε1 ^ ((1 : ℝ) / 3))
    (hξ : 0 < p.ξ) (hξ_ρ1ε1 : p.ξ ≤ p.ρ1 * p.ε1 / 4) (hξ_ε1_13 : p.ξ ≤ p.ε1 ^ ((1 : ℝ) / 3))
    (hn10 : 10 ≤ n)
    (hcor96_n : ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) →
      IsLowerRegular (p.ρ1 / 4) (p.ε1 ^ ((1 : ℝ) / 3)) G →
      ∀ Δ : ℕ, (∀ v : V, finsetDeg G v ≤ Δ) →
        (∀ v : V, (Δ : ℝ) - (finsetDeg G v : ℝ) ≤ (22 * p.ε1) * (n : ℝ)) →
        Δ ≤ (Finset.univ.filter (fun v => finsetDeg G v < Δ)).card →
        HasProperEdgeColoring G Δ) :
    HasProperEdgeColoring H n := by
  rcases hPre hcard H φ hlin hge2 hTypeA hFull with hcol |
    ⟨Cprev, Cdiff, Cfinal, Mprev, Rfinal, Rres, Rabs, Rreg,
     hCdiff_sub, hCdiff_card, hdisj_CF, hunion_CF, hprev_lo, hprev_hi,
     hMprev_match, hMprev_sub, hMprev_disj, hRfinal_sub, hRres_eq, hMprev_disjR, hcover_H,
     hRabs_abs, hRabs_low, hRreg, hRres_used,
     hdiff_cov, hcov_ge3, hcov_lt3, hcov_c⟩
  · exact hcol
  let U := a1U p n H
  let Δ := Cfinal.card
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcard_CF : Cprev.card + Δ = n := by
    have h1 := Finset.card_union_of_disjoint hdisj_CF
    rw [hunion_CF, Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hΔ_lo : (p.ρ1 - 15 * Real.sqrt p.γ1) * (n : ℝ) ≤ (Δ : ℝ) := by
    have hcast : (Cprev.card : ℝ) + (Δ : ℝ) = (n : ℝ) := by exact_mod_cast hcard_CF
    linarith
  have hΔ_hi : (Δ : ℝ) ≤ p.ρ1 * (n : ℝ) := by
    have hcast : (Cprev.card : ℝ) + (Δ : ℝ) = (n : ℝ) := by exact_mod_cast hcard_CF
    linarith
  have hRabs_sub_G : Rabs ⊆ graphPart H := by
    intro e he
    have := hRabs_abs.1 he
    unfold incidentSubgraph multiGraphPart at this
    have h1 := (Finset.mem_filter.mp this).1
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at h1
    exact Finset.mem_filter.mpr ⟨h1.1, h1.2⟩
  have hRreg_sub_G : Rreg ⊆ graphPart H := Finset.Subset.trans hRreg.1 Finset.sdiff_subset
  have hRres_sub_G : Rres ⊆ graphPart H := by
    rw [hRres_eq]; exact Finset.union_subset hRabs_sub_G hRreg_sub_G
  have hRfinal_sub_G : Rfinal ⊆ graphPart H := Finset.Subset.trans hRfinal_sub hRres_sub_G
  have hRfinal_sub_H : Rfinal ⊆ H := Finset.Subset.trans hRfinal_sub_G (Finset.filter_subset _ _)
  have hRfinal_card2 : ∀ e ∈ Rfinal, e.card = 2 := fun e he => (Finset.mem_filter.mp (hRfinal_sub_G he)).2
  -- Step 8a: IsLowerRegular (p.ρ1 / 4) (p.ε1 ^ (1/3)) Rfinal via Helpers.isLowerRegular_Rfinal
  have hRfinal_low : IsLowerRegular (p.ρ1 / 4) (p.ε1 ^ ((1 : ℝ) / 3)) Rfinal := by
    have hη_pos : (0 : ℝ) < p.ε1 ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε1 _
    have hdiv_le : (15 * Real.sqrt p.γ1 * (n : ℝ)) / (p.ε1 ^ ((1 : ℝ) / 3) * (n : ℝ)) ≤ p.ρ1 / 16 := by
      rw [div_le_iff₀ (mul_pos hη_pos hnR_pos)]
      nlinarith only [hsqrtγ1_ρ1ε1_13, hnR_pos]
    have hξ_le_ρ16 : p.ξ ≤ p.ρ1 / 16 := by nlinarith only [hξ_ρ1ε1, hε1_q, hρ1]
    have hρ_gap : (p.ρ1 / 2) * (1 - 21 * p.ε1 ^ ((2 : ℝ) / 3)) - p.ξ -
        (15 * Real.sqrt p.γ1 * (n : ℝ)) / (p.ε1 ^ ((1 : ℝ) / 3) * (n : ℝ)) ≥
        p.ρ1 / 4 - p.ε1 ^ ((1 : ℝ) / 3) := by
      nlinarith only [hρ1, hε1_23, hξ_le_ρ16, hdiv_le, hη_pos]
    have hΔ_Rabs : ∀ v : V, (finsetDeg (Rabs \ Rfinal) v : ℝ) ≤ 15 * Real.sqrt p.γ1 * (n : ℝ) := by
      intro v
      have hsub : Rabs \ Rfinal ⊆ Rres \ Rfinal := by
        refine Finset.sdiff_subset_sdiff ?_ (Finset.Subset.refl _)
        rw [hRres_eq]; exact Finset.subset_union_left
      have hle : finsetDeg (Rabs \ Rfinal) v ≤ finsetDeg (Rres \ Rfinal) v :=
        Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      exact le_trans (by exact_mod_cast hle) (hRres_used v)
    have hU_large : (1 - 10 * p.ε1) * (n : ℝ) ≤ ((highDegVerts (graphPart H) p.ε1 n).card : ℝ) := by
      simpa [IsFull, hcard] using hFull.1
    exact isLowerRegular_Rfinal hcard hnR_pos hρ1 hε1 (by linarith) hξ_ε1_13 hρ_gap hRabs_low hΔ_Rabs hU_large
  -- Step 8b: Degree deficit Δ - finsetDeg Rfinal v ≤ 22 * p.ε1 * n for all v : V
  have hdeficit : ∀ v : V, (Δ : ℝ) - (finsetDeg Rfinal v : ℝ) ≤ (22 * p.ε1) * (n : ℝ) := by
    intro v
    have hdeg_split : finsetDeg Rres v = finsetDeg Rfinal v + finsetDeg (Rres \ Rfinal) v := by
      unfold finsetDeg
      have hu : Rres.filter (fun e => v ∈ e) =
          Rfinal.filter (fun e => v ∈ e) ∪ (Rres \ Rfinal).filter (fun e => v ∈ e) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨heR, hve⟩
          by_cases h : e ∈ Rfinal
          · exact Or.inl ⟨h, hve⟩
          · exact Or.inr ⟨⟨heR, h⟩, hve⟩
        · rintro (⟨h, hve⟩ | ⟨⟨heR, _⟩, hve⟩)
          · exact ⟨hRfinal_sub h, hve⟩
          · exact ⟨heR, hve⟩
      have hd : Disjoint (Rfinal.filter (fun e => v ∈ e)) ((Rres \ Rfinal).filter (fun e => v ∈ e)) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.disjoint_sdiff
      rw [hu, Finset.card_union_of_disjoint hd]
    have hdeg_Rfinal_ge : (finsetDeg Rres v : ℝ) - 15 * Real.sqrt p.γ1 * (n : ℝ) ≤ (finsetDeg Rfinal v : ℝ) := by
      have hcast : (finsetDeg Rres v : ℝ) = (finsetDeg Rfinal v : ℝ) + (finsetDeg (Rres \ Rfinal) v : ℝ) := by
        exact_mod_cast hdeg_split
      linarith [hRres_used v]
    have h15_le : 15 * Real.sqrt p.γ1 ≤ p.ε1 := by nlinarith only [hsqrtγ1_ρ1ε1, hρ1_q, hε1]
    have hξ_le : p.ξ ≤ p.ε1 := by nlinarith only [hξ_ρ1ε1, hρ1_q, hε1]
    have h3 : 15 * Real.sqrt p.γ1 * (n : ℝ) ≤ p.ε1 * (n : ℝ) := mul_le_mul_of_nonneg_right h15_le hnR_pos.le
    have h4 : p.ξ * (n : ℝ) ≤ p.ε1 * (n : ℝ) := mul_le_mul_of_nonneg_right hξ_le hnR_pos.le
    have hεn : 0 ≤ p.ε1 * (n : ℝ) := mul_nonneg hε1.le hnR_pos.le
    by_cases hvU : v ∈ U
    · have hregU := hRreg.2.1 v (by simpa [U, a1U, hcard] using hvU)
      rw [← hRres_eq, hcard, abs_le] at hregU
      have hGdeg : (1 - p.ε1) * (n : ℝ) ≤ (finsetDeg (graphPart H) v : ℝ) := by
        have := (Finset.mem_filter.mp hvU).2
        linarith
      have h1 : p.ρ1 * ((1 - p.ε1) * (n : ℝ)) ≤ p.ρ1 * (finsetDeg (graphPart H) v : ℝ) :=
        mul_le_mul_of_nonneg_left hGdeg hρ1.le
      have h2 : p.ρ1 * p.ε1 * (n : ℝ) ≤ p.ε1 * (n : ℝ) := by
        nlinarith only [hρ1_q, hεn]
      linarith only [hΔ_hi, hdeg_Rfinal_ge, hregU.1, h1, h2, h3, h4, hεn]
    · have hregNotU := (hRreg.2.2 v (by simpa [U, a1U, hcard] using hvU)).1
      rw [← hRres_eq, hcard, max_le_iff] at hregNotU
      linarith only [hΔ_hi, hdeg_Rfinal_ge, hregNotU.2, h3, hεn]
  -- Step 9: Degree upper bound finsetDeg Rfinal v ≤ Δ and max-degree vertex count
  have hdeg_id : ∀ w : V,
      finsetDeg Rfinal w + (n - finsetDeg H w) =
        Δ + (Cprev.filter (fun c => w ∉ vertsOf (Mprev c))).card := by
    intro w
    have hpart := finsetDeg_partition_eq hMprev_match hMprev_sub hMprev_disj hRfinal_sub_H hMprev_disjR hcover_H w
    have hHle : finsetDeg H w ≤ n := by
      have := finsetDeg_le_card_sub_one hlin hge2 w
      omega
    have hfilt : (Cprev.filter (fun c => w ∈ vertsOf (Mprev c))).card +
        (Cprev.filter (fun c => w ∉ vertsOf (Mprev c))).card = Cprev.card :=
      Finset.filter_card_add_filter_neg_card_eq_card (s := Cprev) (p := fun c => w ∈ vertsOf (Mprev c))
    omega
  have huncov_split : ∀ w : V,
      (Cprev.filter (fun c => w ∉ vertsOf (Mprev c))).card =
        ((Cprev \ Cdiff).filter (fun c => w ∉ vertsOf (Mprev c))).card +
        (Cdiff.filter (fun c => w ∉ vertsOf (Mprev c))).card := by
    intro w
    have hu : Cprev = (Cprev \ Cdiff) ∪ Cdiff := (Finset.sdiff_union_of_subset hCdiff_sub).symm
    have hd : Disjoint ((Cprev \ Cdiff).filter (fun c => w ∉ vertsOf (Mprev c)))
        (Cdiff.filter (fun c => w ∉ vertsOf (Mprev c))) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.sdiff_disjoint
    conv_lhs => rw [hu, Finset.filter_union]
    exact Finset.card_union_of_disjoint hd
  have hdeg_le_and_bad : ∀ w : V,
      finsetDeg Rfinal w ≤ Δ ∧
      (finsetDeg Rfinal w = Δ →
        w ∈ U ∧ n - 3 ≤ finsetDeg H w ∧ ∃ c ∈ Cprev \ Cdiff, w ∉ vertsOf (Mprev c)) := by
    intro w
    by_cases hwU : w ∈ U
    · have hH_le : finsetDeg H w ≤ n - 1 := by rw [← hcard]; exact finsetDeg_le_card_sub_one hlin hge2 w
      have hid := hdeg_id w
      have hsp := huncov_split w
      have hdiff_le1 : (Cdiff.filter (fun c => w ∉ vertsOf (Mprev c))).card ≤ 1 :=
        le_trans (Finset.card_filter_le _ _) hCdiff_card
      by_cases h1 : finsetDeg H w = n - 1
      · have hdiff0 : (Cdiff.filter (fun c => w ∉ vertsOf (Mprev c))).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro c hc
          push_neg
          exact hdiff_cov c hc (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1⟩)
        have hrem1 : ((Cprev \ Cdiff).filter (fun c => w ∉ vertsOf (Mprev c))).card ≤ 1 :=
          hcov_ge3 w hwU (by omega)
        refine ⟨by omega, fun heq => ?_⟩
        have hpos : 0 < ((Cprev \ Cdiff).filter (fun c => w ∉ vertsOf (Mprev c))).card := by omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter] at hc
        exact ⟨hwU, by omega, c, hc.1, hc.2⟩
      · by_cases h2 : finsetDeg H w = n - 2
        · have hrem1 : ((Cprev \ Cdiff).filter (fun c => w ∉ vertsOf (Mprev c))).card ≤ 1 :=
            hcov_ge3 w hwU (by omega)
          refine ⟨by omega, fun heq => ?_⟩
          have hpos : 0 < ((Cprev \ Cdiff).filter (fun c => w ∉ vertsOf (Mprev c))).card := by omega
          obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
          rw [Finset.mem_filter] at hc
          exact ⟨hwU, by omega, c, hc.1, hc.2⟩
        · by_cases h3 : finsetDeg H w = n - 3
          · have hrem1 : ((Cprev \ Cdiff).filter (fun c => w ∉ vertsOf (Mprev c))).card ≤ 1 :=
              hcov_ge3 w hwU (by omega)
            exact ⟨by omega, fun heq => by omega⟩
          · have hlt3 : finsetDeg H w < n - 3 := by omega
            have hrem := hcov_lt3 w hwU hlt3
            exact ⟨by omega, fun heq => by omega⟩
    · -- w ∉ U: strict bound finsetDeg Rfinal w < Δ
      have hreg_hi := (hRreg.2.2 w (by simpa [U, a1U, hcard] using hwU)).2
      rw [← hRres_eq, hcard] at hreg_hi
      have hle_res : (finsetDeg Rfinal w : ℝ) ≤ (finsetDeg Rres w : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hRfinal_sub)
      have hlt_R : (finsetDeg Rfinal w : ℝ) < (Δ : ℝ) := by
        have h1 : 15 * Real.sqrt p.γ1 * (n : ℝ) ≤ (p.ρ1 * p.ε1 / 4) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrtγ1_ρ1ε1 hnR_pos.le
        have h2 : p.ξ * (n : ℝ) ≤ (p.ρ1 * p.ε1 / 4) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hξ_ρ1ε1 hnR_pos.le
        have h3 : 0 < p.ρ1 * p.ε1 * (n : ℝ) := mul_pos (mul_pos hρ1 hε1) hnR_pos
        linarith only [hle_res, hreg_hi, hΔ_lo, h1, h2, h3]
      have hlt : finsetDeg Rfinal w < Δ := by exact_mod_cast hlt_R
      exact ⟨le_of_lt hlt, fun heq => absurd heq (ne_of_lt hlt)⟩
  have hdeg_le : ∀ v : V, finsetDeg Rfinal v ≤ Δ := fun v => (hdeg_le_and_bad v).1
  have hlt_card : Δ ≤ (Finset.univ.filter (fun v => finsetDeg Rfinal v < Δ)).card := by
    let Bad := Finset.univ.filter (fun v : V => finsetDeg Rfinal v = Δ)
    have hBad_le : Bad.card ≤ (Cprev \ Cdiff).card := by
      by_cases hne : (Cprev \ Cdiff).Nonempty
      · obtain ⟨c0, hc0⟩ := hne
        have hex : ∀ v ∈ Bad, ∃ c ∈ Cprev \ Cdiff, v ∉ vertsOf (Mprev c) := fun v hv =>
          ((hdeg_le_and_bad v).2 (Finset.mem_filter.mp hv).2).2.2
        refine Finset.card_le_card_of_injOn
          (fun v => if hv : v ∈ Bad then Classical.choose (hex v hv) else c0)
          (fun v hv => by
            dsimp only
            rw [dif_pos hv]
            exact (Classical.choose_spec (hex v hv)).1) ?_
        intro v1 hv1 v2 hv2 heq
        dsimp only at heq
        rw [Finset.mem_coe] at hv1 hv2
        rw [dif_pos hv1, dif_pos hv2] at heq
        set c := Classical.choose (hex v1 hv1)
        have hc_in : c ∈ Cprev \ Cdiff := (Classical.choose_spec (hex v1 hv1)).1
        have hv1_p := (hdeg_le_and_bad v1).2 (Finset.mem_filter.mp hv1).2
        have hv2_p := (hdeg_le_and_bad v2).2 (Finset.mem_filter.mp hv2).2
        have h1_mem : v1 ∈ U.filter (fun w => n - 3 ≤ finsetDeg H w ∧ w ∉ vertsOf (Mprev c)) :=
          Finset.mem_filter.mpr ⟨hv1_p.1, hv1_p.2.1, (Classical.choose_spec (hex v1 hv1)).2⟩
        have h2_mem : v2 ∈ U.filter (fun w => n - 3 ≤ finsetDeg H w ∧ w ∉ vertsOf (Mprev c)) :=
          Finset.mem_filter.mpr ⟨hv2_p.1, hv2_p.2.1, by rw [heq]; exact (Classical.choose_spec (hex v2 hv2)).2⟩
        exact Finset.card_le_one.mp (hcov_c c hc_in) v1 h1_mem v2 h2_mem
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hBad_emp : Bad = ∅ := by
          rw [Finset.eq_empty_iff_forall_not_mem]
          intro v hv
          rcases ((hdeg_le_and_bad v).2 (Finset.mem_filter.mp hv).2).2.2 with ⟨c, hc, _⟩
          rw [hne] at hc; exact Finset.not_mem_empty c hc
        simp [hBad_emp]
    have hBad_le_Cprev : Bad.card ≤ Cprev.card :=
      le_trans hBad_le (Finset.card_le_card Finset.sdiff_subset)
    have hcomp : (Finset.univ.filter (fun v : V => finsetDeg Rfinal v < Δ)).card + Bad.card = n := by
      have heq : Finset.univ.filter (fun v : V => ¬ finsetDeg Rfinal v < Δ) = Bad := by
        ext v; simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hdeg_le v
        omega
      rw [← heq]
      simpa [hcard] using Finset.filter_card_add_filter_neg_card_eq_card
        (s := (Finset.univ : Finset V)) (p := fun v => finsetDeg Rfinal v < Δ)
    omega
  -- Step 10: Apply Corollary 9.6 and glue with Mprev
  have hcol_R : HasProperEdgeColoring Rfinal Δ :=
    hcor96_n Rfinal hRfinal_card2 hRfinal_low Δ hdeg_le hdeficit hlt_card
  exact glue_coloring hdisj_CF hMprev_match hcover_H hcol_R

/-- Chain-level Steps 8–10: `A2PreFinal p n → P11TypeA2 p n`. -/
theorem chain_steps8to10
    (h9 : Sec9Bundle) :
    Chain (fun p n => A2PreFinal p n → P11TypeA2 p n) := by
  intro ε2 hε2 hε2_1
  refine ⟨1, by norm_num, by norm_num, fun ρ2 hρ2 hρ2_1 => ?_⟩
  refine ⟨1, by norm_num, by norm_num, fun γ2 hγ2 hγ2_1 => ?_⟩
  refine ⟨1, by norm_num, by norm_num, fun δ hδ hδ_1 => ?_⟩
  refine ⟨1, by norm_num, by norm_num, fun σ hσ hσ_1 => ?_⟩
  refine ⟨1 / 4, by norm_num, by norm_num, fun ρ1 hρ1 hρ1_q => ?_⟩
  obtain ⟨c96, hc96_pos, hc96_le1, hcor96⟩ := h9.cor96 (ρ1 / 4) (by linarith) (by linarith)
  let ε1_cap : ℝ := min (min (c96 ^ 3) (c96 / 22)) (1 / (84 : ℝ) ^ 3)
  have hε1_cap_pos : 0 < ε1_cap := by
    refine lt_min (lt_min (pow_pos hc96_pos 3) (by positivity)) (by positivity)
  have hε1_cap_le1 : ε1_cap ≤ 1 := by
    exact le_trans (min_le_right _ _) (by norm_num)
  refine ⟨ε1_cap, hε1_cap_pos, hε1_cap_le1, fun ε1 hε1 hε1_cap => ?_⟩
  have hε1_q : ε1 ≤ 1 / 4 := le_trans hε1_cap (le_trans (min_le_right _ _) (by norm_num))
  have hε1_13_pos : 0 < ε1 ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε1 _
  have hε1_13_le_c96 : ε1 ^ ((1 : ℝ) / 3) ≤ c96 := by
    have hle : ε1 ≤ c96 ^ 3 := le_trans hε1_cap (le_trans (min_le_left _ _) (min_le_left _ _))
    have hcube : (ε1 ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) ≤ c96 ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε1.le]
      norm_num
      exact hle
    by_contra hgt
    push_neg at hgt
    have := pow_lt_pow_left₀ hgt hc96_pos.le (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have h22ε1_le_c96 : 22 * ε1 ≤ c96 := by
    have hle : ε1 ≤ c96 / 22 := le_trans hε1_cap (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith
  have hε1_23 : 21 * ε1 ^ ((2 : ℝ) / 3) ≤ 1 / 4 := by
    have hle : ε1 ≤ 1 / (84 : ℝ) ^ 3 := le_trans hε1_cap (min_le_right _ _)
    have h13_le : ε1 ^ ((1 : ℝ) / 3) ≤ 1 / 84 := by
      have hcube : (ε1 ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) ≤ (1 / (84 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε1.le]
        norm_num
        linarith
      by_contra hgt
      push_neg at hgt
      have := pow_lt_pow_left₀ hgt (by positivity : (0 : ℝ) ≤ 1 / 84) (by norm_num : (3 : ℕ) ≠ 0)
      linarith
    have h23_eq : ε1 ^ ((2 : ℝ) / 3) = (ε1 ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε1.le]; norm_num
    rw [h23_eq]
    nlinarith only [h13_le, hε1_13_pos]
  obtain ⟨n96, hn96_pos, hcor96_ε⟩ :=
    hcor96 (ε1 ^ ((1 : ℝ) / 3)) hε1_13_pos hε1_13_le_c96 (22 * ε1) (by linarith) h22ε1_le_c96
  let γ1_cap : ℝ := min 1 ((min (ρ1 * ε1 / 60) (ρ1 * ε1 ^ ((1 : ℝ) / 3) / 240)) ^ 2)
  have hγ1_cap_pos : 0 < γ1_cap := by
    refine lt_min zero_lt_one (sq_pos_of_pos (lt_min (by positivity) (by positivity)))
  refine ⟨γ1_cap, hγ1_cap_pos, min_le_left _ _, fun γ1 hγ1 hγ1_cap => ?_⟩
  have hsqrtγ1_bound : Real.sqrt γ1 ≤ min (ρ1 * ε1 / 60) (ρ1 * ε1 ^ ((1 : ℝ) / 3) / 240) := by
    have hsq : γ1 ≤ (min (ρ1 * ε1 / 60) (ρ1 * ε1 ^ ((1 : ℝ) / 3) / 240)) ^ 2 :=
      le_trans hγ1_cap (min_le_right _ _)
    have hnn : 0 ≤ min (ρ1 * ε1 / 60) (ρ1 * ε1 ^ ((1 : ℝ) / 3) / 240) :=
      le_min (by positivity) (by positivity)
    calc Real.sqrt γ1 ≤ Real.sqrt ((min (ρ1 * ε1 / 60) (ρ1 * ε1 ^ ((1 : ℝ) / 3) / 240)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = min (ρ1 * ε1 / 60) (ρ1 * ε1 ^ ((1 : ℝ) / 3) / 240) := Real.sqrt_sq hnn
  have hsqrtγ1_ρ1ε1 : 15 * Real.sqrt γ1 ≤ ρ1 * ε1 / 4 := by
    have := le_trans hsqrtγ1_bound (min_le_left _ _)
    linarith
  have hsqrtγ1_ρ1ε1_13 : 15 * Real.sqrt γ1 ≤ (ρ1 / 16) * ε1 ^ ((1 : ℝ) / 3) := by
    have := le_trans hsqrtγ1_bound (min_le_right _ _)
    linarith
  refine ⟨1, by norm_num, by norm_num, fun κ hκ hκ_1 => ?_⟩
  refine ⟨1, by norm_num, by norm_num, fun β hβ hβ_1 => ?_⟩
  refine ⟨1, le_rfl, fun r1 hr1 => ?_⟩
  let ξ_cap : ℝ := min 1 (min (ρ1 * ε1 / 4) (ε1 ^ ((1 : ℝ) / 3)))
  have hξ_cap_pos : 0 < ξ_cap := lt_min zero_lt_one (lt_min (by positivity) hε1_13_pos)
  refine ⟨ξ_cap, hξ_cap_pos, min_le_left _ _, fun ξ hξ hξ_cap => ?_⟩
  have hξ_ρ1ε1 : ξ ≤ ρ1 * ε1 / 4 := le_trans hξ_cap (le_trans (min_le_right _ _) (min_le_left _ _))
  have hξ_ε1_13 : ξ ≤ ε1 ^ ((1 : ℝ) / 3) := le_trans hξ_cap (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨1, le_rfl, fun r0 hr0 => ?_⟩
  refine ⟨max 10 n96, le_trans (by omega) (le_max_left _ _), fun n hn => ?_⟩
  intro hPre V _ _ hcard H hlin hge2 φ hTypeA hFull
  exact steps8to10_pointwise ⟨r0, r1, ξ, β, κ, γ1, ε1, ρ1, σ, δ, γ2, ρ2, ε2⟩ n hcard H φ
    hlin hge2 hTypeA hFull hPre
    hρ1 hρ1_q hε1 hε1_q hε1_23 hγ1 hsqrtγ1_ρ1ε1 hsqrtγ1_ρ1ε1_13 hξ hξ_ρ1ε1 hξ_ε1_13
    (le_trans (le_max_left _ _) hn)
    (hcor96_ε n (le_trans (le_max_right _ _) hn) hcard)

end ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Steps8To10
