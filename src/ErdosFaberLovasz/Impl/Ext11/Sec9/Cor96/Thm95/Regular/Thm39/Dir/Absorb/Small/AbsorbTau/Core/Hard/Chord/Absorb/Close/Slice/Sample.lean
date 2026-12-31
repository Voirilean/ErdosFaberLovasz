import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice.Prob

/-!
# Union-bound subset sampling for `Close/Slice`

Provides a single reusable lemma `exists_good_bern_subset`: given a finite ground set `E`,
probability `p ∈ (0, 1)`, and finite families `U` (upper-tail sets) and `L` (lower-tail
sets) of subsets of `E` whose Chernoff failure probabilities sum to `< 1`, there exists
`F ⊆ E` simultaneously satisfying all upper bounds `(F ∩ S).card ≤ (3/2) * p * S.card` and
all lower bounds `(2/3) * p * S.card ≤ (F ∩ S).card`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice

open scoped BigOperators

section Sample

variable {α : Type*} [DecidableEq α]

/-- Sub-finset of `E` selected by an indicator `ω : E → Bool`. -/
def bernSet (E : Finset α) (ω : E → Bool) : Finset α :=
  E.filter (fun x => ∃ h : x ∈ E, ω ⟨x, h⟩ = true)

lemma bernSet_subset (E : Finset α) (ω : E → Bool) : bernSet E ω ⊆ E :=
  Finset.filter_subset _ _

lemma card_bernSet_inter (E S : Finset α) (ω : E → Bool) :
    (bernSet E ω ∩ S).card = bernSubCard E S ω := by
  unfold bernSet bernSubCard
  congr 1
  ext x
  simp only [Finset.mem_inter, Finset.mem_filter]
  constructor
  · rintro ⟨⟨_, hxE, htrue⟩, hxS⟩; exact ⟨hxS, hxE, htrue⟩
  · rintro ⟨hxS, hxE, htrue⟩; exact ⟨⟨hxE, hxE, htrue⟩, hxS⟩

lemma sum_bernProb_filter_biUnion_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Finset α) {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (B : ι → Finset (E → Bool)) :
    (∑ ω ∈ I.biUnion B, bernProb p E ω) ≤
      ∑ i ∈ I, ∑ ω ∈ B i, bernProb p E ω := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : (∑ ω ∈ B a ∪ s.biUnion B, bernProb p E ω) ≤
        (∑ ω ∈ B a, bernProb p E ω) + ∑ ω ∈ s.biUnion B, bernProb p E ω := by
      have h := Finset.sum_union_inter (s₁ := B a) (s₂ := s.biUnion B) (f := bernProb p E)
      have hinter : 0 ≤ ∑ ω ∈ B a ∩ s.biUnion B, bernProb p E ω :=
        Finset.sum_nonneg fun ω _ => bernProb_nonneg hp0 hp1 E ω
      linarith
    linarith

/-- Simultaneous upper/lower Chernoff union-bound lemma on a finite set `E`. -/
lemma exists_good_bern_subset {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (E : Finset α) (U L : Finset (Finset α))
    (hU_sub : ∀ S ∈ U, S ⊆ E) (hL_sub : ∀ S ∈ L, S ⊆ E)
    (hprob : (∑ S ∈ U, Real.exp (-(p * (S.card : ℝ)) / 16)) +
        (∑ S ∈ L, Real.exp (-(p * (S.card : ℝ)) / 18)) < 1) :
    ∃ F : Finset α, F ⊆ E ∧
      (∀ S ∈ U, ((F ∩ S).card : ℝ) ≤ (3 / 2 : ℝ) * (p * (S.card : ℝ))) ∧
      (∀ S ∈ L, (2 / 3 : ℝ) * (p * (S.card : ℝ)) ≤ ((F ∩ S).card : ℝ)) := by
  let badU : Finset α → Finset (E → Bool) := fun S =>
    Finset.univ.filter (fun ω : E → Bool =>
      (3 / 2 : ℝ) * (p * (S.card : ℝ)) < (bernSubCard E S ω : ℝ))
  let badL : Finset α → Finset (E → Bool) := fun S =>
    Finset.univ.filter (fun ω : E → Bool =>
      (bernSubCard E S ω : ℝ) < (2 / 3 : ℝ) * (p * (S.card : ℝ)))
  let bad : Finset (E → Bool) := U.biUnion badU ∪ L.biUnion badL
  have hbad_lt : (∑ ω ∈ bad, bernProb p E ω) < 1 := by
    have hunion : (∑ ω ∈ bad, bernProb p E ω) ≤
        (∑ ω ∈ U.biUnion badU, bernProb p E ω) + (∑ ω ∈ L.biUnion badL, bernProb p E ω) := by
      have h := Finset.sum_union_inter (s₁ := U.biUnion badU) (s₂ := L.biUnion badL)
        (f := bernProb p E)
      have hinter : 0 ≤ ∑ ω ∈ U.biUnion badU ∩ L.biUnion badL, bernProb p E ω :=
        Finset.sum_nonneg fun ω _ => bernProb_nonneg hp0.le hp1.le E ω
      linarith
    have hU_le : (∑ ω ∈ U.biUnion badU, bernProb p E ω) ≤
        ∑ S ∈ U, Real.exp (-(p * (S.card : ℝ)) / 16) := by
      refine (sum_bernProb_filter_biUnion_le hp0.le hp1.le E U badU).trans ?_
      refine Finset.sum_le_sum fun S hS => ?_
      exact chernoff_upper_subset hp0 hp1 (hU_sub S hS)
    have hL_le : (∑ ω ∈ L.biUnion badL, bernProb p E ω) ≤
        ∑ S ∈ L, Real.exp (-(p * (S.card : ℝ)) / 18) := by
      refine (sum_bernProb_filter_biUnion_le hp0.le hp1.le E L badL).trans ?_
      refine Finset.sum_le_sum fun S hS => ?_
      exact chernoff_lower_subset hp0 hp1 (hL_sub S hS)
    linarith
  have hne : (Finset.univ \ bad).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsub : (Finset.univ : Finset (E → Bool)) ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have heq : bad = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) hsub
    rw [heq, sum_bernProb] at hbad_lt
    linarith
  obtain ⟨ω, hω⟩ := hne
  have hnot : ω ∉ bad := (Finset.mem_sdiff.mp hω).2
  refine ⟨bernSet E ω, bernSet_subset E ω, ?_, ?_⟩
  · intro S hS
    rw [card_bernSet_inter]
    by_contra hgt
    push_neg at hgt
    apply hnot
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩)
  · intro S hS
    rw [card_bernSet_inter]
    by_contra hlt
    push_neg at hlt
    apply hnot
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)

/-- Elementary exponential bound: if `C > 0` and `Real.log C < x`, then `C * exp (-x) < 1`. -/
lemma mul_exp_neg_lt_one {C x : ℝ} (hC : 0 < C) (hx : Real.log C < x) :
    C * Real.exp (-x) < 1 := by
  have h1 : Real.exp (-x) < Real.exp (-Real.log C) := Real.exp_lt_exp.mpr (by linarith)
  have h2 : C * Real.exp (-x) < C * Real.exp (-Real.log C) := mul_lt_mul_of_pos_left h1 hC
  have h3 : C * Real.exp (-Real.log C) = 1 := by
    rw [Real.exp_neg, Real.exp_log hC, mul_inv_cancel₀ hC.ne']
  linarith

end Sample

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice
