import Mathlib
import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11Cases
import ErdosFaberLovasz.Specs.Sec11A1

/-!
# Section 11 (Case A1, Step 10): Vizing colouring of the residual graph and final gluing

Given `A1Final p n` (a decomposition of `H` into `k ≤ n` edge-disjoint matchings and a
residual graph `R ⊆ graphPart H` with `Δ(R) ≤ n - k - 1`), this file applies Vizing's
theorem (`h9.vizing`) to colour `R` with `n - k` colours and glues the resulting
colouring with the `k` matchings to obtain a proper `n`-edge-colouring of `H`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Step10

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Sec11Cases
open ErdosFaberLovasz.Specs.Sec11A1
open scoped Classical

private theorem step10_pointwise
    (h9 : Sec9Bundle) (p : EFLParams) (n : ℕ) :
    A1Final p n → P11TypeA1 p n := by
  intro hfinal V _ _ hcard H hlin hge2 φ hTypeA hNotFull
  obtain ⟨k, R, M, hk_le, hR_sub, hM_match, _hM_sub, _hM_disj, _hMR_disj, hcover, hR_deg⟩ :=
    hfinal hcard H φ hlin hge2 hTypeA hNotFull
  have hR_card2 : ∀ e ∈ R, e.card = 2 := by
    intro e he
    have hmem := hR_sub he
    unfold graphPart at hmem
    exact (Finset.mem_filter.mp hmem).2
  by_cases hkn : k = n
  · have hR_empty : R = ∅ := by
      rw [Finset.eq_empty_iff_forall_not_mem]
      intro e he
      have hc2 : e.card = 2 := hR_card2 e he
      have hne : e.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨w, hw⟩
      have hdeg0 : finsetDeg R w ≤ 0 := by
        have h := hR_deg w
        omega
      have hdeg1 : 1 ≤ finsetDeg R w := by
        unfold finsetDeg
        exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hw⟩⟩
      omega
    have hex : ∀ e : {e // e ∈ H}, ∃ i : Fin k, e.1 ∈ M i := by
      intro e
      rcases hcover e.1 e.2 with heR | hi
      · rw [hR_empty] at heR
        exact absurd heR (Finset.not_mem_empty _)
      · exact hi
    refine ⟨fun e => ⟨(Classical.choose (hex e)).val, by
      have hi := (Classical.choose (hex e)).isLt
      omega⟩, ?_⟩
    intro e f hne hinter heq
    have hval : (Classical.choose (hex e)).val = (Classical.choose (hex f)).val := by
      simpa using congrArg Fin.val heq
    have hi_eq : Classical.choose (hex e) = Classical.choose (hex f) := Fin.ext hval
    have heM : e.1 ∈ M (Classical.choose (hex e)) := Classical.choose_spec (hex e)
    have hfM : f.1 ∈ M (Classical.choose (hex e)) := by
      rw [hi_eq]
      exact Classical.choose_spec (hex f)
    have hne1 : e.1 ≠ f.1 := fun h => hne (Subtype.ext h)
    have hdisj : Disjoint e.1 f.1 := hM_match (Classical.choose (hex e)) e.1 heM f.1 hfM hne1
    exact hinter (Finset.disjoint_iff_inter_eq_empty.mp hdisj)
  · have hk_lt : k < n := lt_of_le_of_ne hk_le hkn
    obtain ⟨cR, hcR_prop⟩ := h9.vizing R hR_card2 (n - k - 1) hR_deg
    have hex_notR : ∀ e : {e // e ∈ H}, e.1 ∉ R → ∃ i : Fin k, e.1 ∈ M i := by
      intro e henotR
      rcases hcover e.1 e.2 with heR | hi
      · exact absurd heR henotR
      · exact hi
    let color : {e : Finset V // e ∈ H} → Fin n := fun e =>
      if heR : e.1 ∈ R then
        ⟨k + (cR ⟨e.1, heR⟩).val, by
          have hc := (cR ⟨e.1, heR⟩).isLt
          omega⟩
      else
        ⟨(Classical.choose (hex_notR e heR)).val, by
          have hi := (Classical.choose (hex_notR e heR)).isLt
          omega⟩
    refine ⟨color, ?_⟩
    intro e f hne hinter heq
    have hne1 : e.1 ≠ f.1 := fun h => hne (Subtype.ext h)
    dsimp only [color] at heq
    by_cases heR : e.1 ∈ R <;> by_cases hfR : f.1 ∈ R
    · rw [dif_pos heR, dif_pos hfR] at heq
      have hval : k + (cR ⟨e.1, heR⟩).val = k + (cR ⟨f.1, hfR⟩).val := by
        simpa using congrArg Fin.val heq
      have hc_eq : cR ⟨e.1, heR⟩ = cR ⟨f.1, hfR⟩ := Fin.ext (by omega)
      have hneR : (⟨e.1, heR⟩ : {x // x ∈ R}) ≠ ⟨f.1, hfR⟩ := fun h =>
        hne1 (congrArg (Subtype.val : {x // x ∈ R} → Finset V) h)
      exact hcR_prop ⟨e.1, heR⟩ ⟨f.1, hfR⟩ hneR hinter hc_eq
    · rw [dif_pos heR, dif_neg hfR] at heq
      have hval : k + (cR ⟨e.1, heR⟩).val = (Classical.choose (hex_notR f hfR)).val := by
        simpa using congrArg Fin.val heq
      have hi := (Classical.choose (hex_notR f hfR)).isLt
      omega
    · rw [dif_neg heR, dif_pos hfR] at heq
      have hval : (Classical.choose (hex_notR e heR)).val = k + (cR ⟨f.1, hfR⟩).val := by
        simpa using congrArg Fin.val heq
      have hi := (Classical.choose (hex_notR e heR)).isLt
      omega
    · rw [dif_neg heR, dif_neg hfR] at heq
      have hval : (Classical.choose (hex_notR e heR)).val =
          (Classical.choose (hex_notR f hfR)).val := by
        simpa using congrArg Fin.val heq
      have hi_eq : Classical.choose (hex_notR e heR) = Classical.choose (hex_notR f hfR) :=
        Fin.ext hval
      have heM : e.1 ∈ M (Classical.choose (hex_notR e heR)) :=
        Classical.choose_spec (hex_notR e heR)
      have hfM : f.1 ∈ M (Classical.choose (hex_notR e heR)) := by
        rw [hi_eq]
        exact Classical.choose_spec (hex_notR f hfR)
      have hdisj : Disjoint e.1 f.1 :=
        hM_match (Classical.choose (hex_notR e heR)) e.1 heM f.1 hfM hne1
      exact hinter (Finset.disjoint_iff_inter_eq_empty.mp hdisj)

theorem chain_step10 (h9 : Sec9Bundle) :
    Chain (fun p n => A1Final p n → P11TypeA1 p n) := by
  intro ε2 _ _
  refine ⟨1, zero_lt_one, le_rfl, fun ρ2 _ _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun γ2 _ _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun δ _ _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun σ _ _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun ρ1 _ _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun ε1 _ _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun γ1 _ _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun κ _ _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun β _ _ => ?_⟩
  refine ⟨1, le_rfl, fun r1 _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun ξ _ _ => ?_⟩
  refine ⟨1, le_rfl, fun r0 _ => ?_⟩
  refine ⟨1, le_rfl, fun n _ => ?_⟩
  exact step10_pointwise h9 _ n

end ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Step10
