import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.PairAux

/-!
# Regularity and superregularity transfer lemmas under uniform refinements

Proves the four elementary transfer lemmas used in Section 5.3 slice extraction:
1. `isEpsDRegular_of_subclusters`: slicing `(ε_reg, d)`-regularity to large subclusters;
2. `isSuperregular_of_uniformRef`: transferring trimmed degree bounds across `IsUniformRef`;
3. `isSuperregular_union_halves`: combining two disjoint `cl2` halves into a `cl` block;
4. `isSuperregular_of_pairArcCard_eq`: invariance of `IsSuperregular` under restricting `H`
   to arcs between `A` and `B`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.Transfer

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.PairAux

variable {V : Type} [Fintype V] [DecidableEq V]

lemma isEpsDRegular_of_subclusters {ε_reg ε_out d : ℝ} {H : Finset (V × V)}
    {A B U W : Finset V}
    (hreg : IsEpsDRegular ε_reg d H A B)
    (hU : U ⊆ A) (hW : W ⊆ B)
    (hε2 : 2 * ε_reg ≤ ε_out)
    (hUc : ε_reg * (A.card : ℝ) ≤ (U.card : ℝ))
    (hWc : ε_reg * (B.card : ℝ) ≤ (W.card : ℝ))
    (hUe : ε_reg * (A.card : ℝ) ≤ ε_out * (U.card : ℝ))
    (hWe : ε_reg * (B.card : ℝ) ≤ ε_out * (W.card : ℝ)) :
    IsEpsDRegular ε_out d H U W := by
  have hUW : |pairDensity H A B - pairDensity H U W| ≤ ε_reg :=
    hreg.1 U W hU hW hUc hWc
  refine ⟨?_, ?_⟩
  · intro X Y hX hY hXc hYc
    have hXY : |pairDensity H A B - pairDensity H X Y| ≤ ε_reg :=
      hreg.1 X Y (hX.trans hU) (hY.trans hW) (le_trans hUe hXc) (le_trans hWe hYc)
    have htri : |pairDensity H U W - pairDensity H X Y| ≤
        |pairDensity H A B - pairDensity H U W| + |pairDensity H A B - pairDensity H X Y| := by
      have h1 := abs_sub_le (pairDensity H U W) (pairDensity H A B) (pairDensity H X Y)
      rw [abs_sub_comm (pairDensity H U W) (pairDensity H A B)] at h1
      exact h1
    linarith
  · have htri : |pairDensity H U W - d| ≤
        |pairDensity H A B - pairDensity H U W| + |pairDensity H A B - d| := by
      have h1 := abs_sub_le (pairDensity H U W) (pairDensity H A B) d
      rw [abs_sub_comm (pairDensity H U W) (pairDensity H A B)] at h1
      exact h1
    linarith [hreg.2]

lemma isSuperregular_of_uniformRef {ε_u ε_req ε_out d : ℝ} {ℓ k M_trim : ℕ}
    {H : Finset (V × V)}
    {P_trim : EqualPartition V k M_trim}
    {P' : EqualPartition V (k * ℓ) (M_trim / ℓ)}
    {j j' : Fin k} {i' w' : Fin (k * ℓ)}
    (hreg : IsEpsDRegular ε_out d H (P'.cl i') (P'.cl w'))
    (huref : IsUniformRef H ε_u ℓ P_trim P')
    (hi' : P'.cl i' ⊆ P_trim.cl j) (hw' : P'.cl w' ⊆ P_trim.cl j')
    (hℓpos : 0 < ℓ) (hdvd : ℓ ∣ M_trim)
    (hεu0 : 0 < ε_u) (hεsum : ε_u + 25 * ε_req ≤ ε_out) (hεud : ε_u ≤ d - 25 * ε_req)
    (hout : ∀ a ∈ P_trim.cl j,
      |(outCardInto H a (P_trim.cl j') : ℝ) - d * (M_trim : ℝ)| ≤ 25 * ε_req * (M_trim : ℝ))
    (hin : ∀ b ∈ P_trim.cl j',
      |(inCardInto H b (P_trim.cl j) : ℝ) - d * (M_trim : ℝ)| ≤ 25 * ε_req * (M_trim : ℝ)) :
    IsSuperregular ε_out d H (P'.cl i') (P'.cl w') := by
  have hℓpos_r : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓpos
  have hdiv_r : ((M_trim / ℓ : ℕ) : ℝ) = (M_trim : ℝ) / (ℓ : ℝ) := by
    rcases hdvd with ⟨q0, rfl⟩
    rw [Nat.mul_div_cancel_left _ hℓpos, Nat.cast_mul, mul_div_cancel_left₀ _ (ne_of_gt hℓpos_r)]
  have hcl_P' : ∀ x, (P'.cl x).card = M_trim / ℓ := fun x => P'.hcard x
  have hcl_Pt : ∀ x, (P_trim.cl x).card = M_trim := fun x => P_trim.hcard x
  have hcard_w' : ((P'.cl w').card : ℝ) = (M_trim : ℝ) / (ℓ : ℝ) := by
    rw [hcl_P' w', hdiv_r]
  have hcard_i' : ((P'.cl i').card : ℝ) = (M_trim : ℝ) / (ℓ : ℝ) := by
    rw [hcl_P' i', hdiv_r]
  refine ⟨hreg, ?_, ?_⟩
  · intro a ha
    rw [← outCardInto_eq_pairArcCard_singleton, hcard_w']
    have ha' : a ∈ P_trim.cl j := hi' ha
    have hdeg := hout a ha'
    have hge : ε_u * ((P_trim.cl j').card : ℝ) ≤ (outCardInto H a (P_trim.cl j') : ℝ) := by
      rw [hcl_Pt j']
      have h1 := (abs_sub_le_iff.mp hdeg).2
      have hMnn : (0 : ℝ) ≤ (M_trim : ℝ) := by positivity
      nlinarith
    have hub := (huref a j' w' hw').1 hge
    have hleM : (outCardInto H a (P_trim.cl j') : ℝ) ≤ (M_trim : ℝ) := by
      have h1 : pairArcCard H {a} (P_trim.cl j') ≤ M_trim := by
        simpa [hcl_Pt j'] using pairArcCard_le_right H a (P_trim.cl j')
      rw [outCardInto_eq_pairArcCard_singleton]
      exact_mod_cast h1
    have hub' : |(outCardInto H a (P'.cl w') : ℝ) - (outCardInto H a (P_trim.cl j') : ℝ) / (ℓ : ℝ)| ≤
        ε_u * ((M_trim : ℝ) / (ℓ : ℝ)) := by
      have h1 : (outCardInto H a (P_trim.cl j') : ℝ) / (ℓ : ℝ) ≤ (M_trim : ℝ) / (ℓ : ℝ) :=
        div_le_div_of_nonneg_right hleM (le_of_lt hℓpos_r)
      exact le_trans hub (mul_le_mul_of_nonneg_left h1 (le_of_lt hεu0))
    have hdeg_div : |(outCardInto H a (P_trim.cl j') : ℝ) / (ℓ : ℝ) - d * ((M_trim : ℝ) / (ℓ : ℝ))| ≤
        25 * ε_req * ((M_trim : ℝ) / (ℓ : ℝ)) := by
      have heq : (outCardInto H a (P_trim.cl j') : ℝ) / (ℓ : ℝ) - d * ((M_trim : ℝ) / (ℓ : ℝ)) =
          ((outCardInto H a (P_trim.cl j') : ℝ) - d * (M_trim : ℝ)) / (ℓ : ℝ) := by ring
      rw [heq, abs_div, abs_of_pos hℓpos_r]
      have h1 := div_le_div_of_nonneg_right hdeg (le_of_lt hℓpos_r)
      linarith [show 25 * ε_req * (M_trim : ℝ) / (ℓ : ℝ) = 25 * ε_req * ((M_trim : ℝ) / (ℓ : ℝ)) by ring]
    have htri := abs_sub_le (outCardInto H a (P'.cl w') : ℝ)
      ((outCardInto H a (P_trim.cl j') : ℝ) / (ℓ : ℝ)) (d * ((M_trim : ℝ) / (ℓ : ℝ)))
    have hMℓ : (0 : ℝ) ≤ (M_trim : ℝ) / (ℓ : ℝ) := by positivity
    nlinarith
  · intro b hb
    rw [← inCardInto_eq_pairArcCard_singleton, hcard_i']
    have hb' : b ∈ P_trim.cl j' := hw' hb
    have hdeg := hin b hb'
    have hge : ε_u * ((P_trim.cl j).card : ℝ) ≤ (inCardInto H b (P_trim.cl j) : ℝ) := by
      rw [hcl_Pt j]
      have h1 := (abs_sub_le_iff.mp hdeg).2
      have hMnn : (0 : ℝ) ≤ (M_trim : ℝ) := by positivity
      nlinarith
    have hub := (huref b j i' hi').2 hge
    have hleM : (inCardInto H b (P_trim.cl j) : ℝ) ≤ (M_trim : ℝ) := by
      have h1 : pairArcCard H (P_trim.cl j) {b} ≤ M_trim := by
        simpa [hcl_Pt j] using pairArcCard_le_left H (P_trim.cl j) b
      rw [inCardInto_eq_pairArcCard_singleton]
      exact_mod_cast h1
    have hub' : |(inCardInto H b (P'.cl i') : ℝ) - (inCardInto H b (P_trim.cl j) : ℝ) / (ℓ : ℝ)| ≤
        ε_u * ((M_trim : ℝ) / (ℓ : ℝ)) := by
      have h1 : (inCardInto H b (P_trim.cl j) : ℝ) / (ℓ : ℝ) ≤ (M_trim : ℝ) / (ℓ : ℝ) :=
        div_le_div_of_nonneg_right hleM (le_of_lt hℓpos_r)
      exact le_trans hub (mul_le_mul_of_nonneg_left h1 (le_of_lt hεu0))
    have hdeg_div : |(inCardInto H b (P_trim.cl j) : ℝ) / (ℓ : ℝ) - d * ((M_trim : ℝ) / (ℓ : ℝ))| ≤
        25 * ε_req * ((M_trim : ℝ) / (ℓ : ℝ)) := by
      have heq : (inCardInto H b (P_trim.cl j) : ℝ) / (ℓ : ℝ) - d * ((M_trim : ℝ) / (ℓ : ℝ)) =
          ((inCardInto H b (P_trim.cl j) : ℝ) - d * (M_trim : ℝ)) / (ℓ : ℝ) := by ring
      rw [heq, abs_div, abs_of_pos hℓpos_r]
      have h1 := div_le_div_of_nonneg_right hdeg (le_of_lt hℓpos_r)
      linarith [show 25 * ε_req * (M_trim : ℝ) / (ℓ : ℝ) = 25 * ε_req * ((M_trim : ℝ) / (ℓ : ℝ)) by ring]
    have htri := abs_sub_le (inCardInto H b (P'.cl i') : ℝ)
      ((inCardInto H b (P_trim.cl j) : ℝ) / (ℓ : ℝ)) (d * ((M_trim : ℝ) / (ℓ : ℝ)))
    have hMℓ : (0 : ℝ) ≤ (M_trim : ℝ) / (ℓ : ℝ) := by positivity
    nlinarith

lemma isSuperregular_union_halves {ε d : ℝ} {H : Finset (V × V)} {U0 U1 W0 W1 : Finset V}
    (hUdisj : Disjoint U0 U1) (hWdisj : Disjoint W0 W1)
    (hreg : IsEpsDRegular ε d H (U0 ∪ U1) (W0 ∪ W1))
    (h00 : IsSuperregular ε d H U0 W0) (h01 : IsSuperregular ε d H U0 W1)
    (h10 : IsSuperregular ε d H U1 W0) (h11 : IsSuperregular ε d H U1 W1) :
    IsSuperregular ε d H (U0 ∪ U1) (W0 ∪ W1) := by
  refine ⟨hreg, ?_, ?_⟩
  · intro a ha
    rw [pairArcCard_union_right H {a} hWdisj, Finset.card_union_of_disjoint hWdisj,
      Nat.cast_add, Nat.cast_add]
    have ⟨hW0, hW1⟩ :
        |(pairArcCard H {a} W0 : ℝ) - d * (W0.card : ℝ)| ≤ ε * (W0.card : ℝ) ∧
        |(pairArcCard H {a} W1 : ℝ) - d * (W1.card : ℝ)| ≤ ε * (W1.card : ℝ) := by
      rcases Finset.mem_union.mp ha with ha0 | ha1
      · exact ⟨h00.2.1 a ha0, h01.2.1 a ha0⟩
      · exact ⟨h10.2.1 a ha1, h11.2.1 a ha1⟩
    have heq : ((pairArcCard H {a} W0 : ℝ) + (pairArcCard H {a} W1 : ℝ)) -
        d * ((W0.card : ℝ) + (W1.card : ℝ)) =
        ((pairArcCard H {a} W0 : ℝ) - d * (W0.card : ℝ)) +
        ((pairArcCard H {a} W1 : ℝ) - d * (W1.card : ℝ)) := by ring
    rw [heq]
    calc
      |((pairArcCard H {a} W0 : ℝ) - d * (W0.card : ℝ)) +
          ((pairArcCard H {a} W1 : ℝ) - d * (W1.card : ℝ))|
          ≤ |(pairArcCard H {a} W0 : ℝ) - d * (W0.card : ℝ)| +
            |(pairArcCard H {a} W1 : ℝ) - d * (W1.card : ℝ)| := abs_add_le _ _
      _ ≤ ε * (W0.card : ℝ) + ε * (W1.card : ℝ) := add_le_add hW0 hW1
      _ = ε * ((W0.card : ℝ) + (W1.card : ℝ)) := by ring
  · intro b hb
    rw [pairArcCard_union_left H hUdisj {b}, Finset.card_union_of_disjoint hUdisj,
      Nat.cast_add, Nat.cast_add]
    have ⟨hU0, hU1⟩ :
        |(pairArcCard H U0 {b} : ℝ) - d * (U0.card : ℝ)| ≤ ε * (U0.card : ℝ) ∧
        |(pairArcCard H U1 {b} : ℝ) - d * (U1.card : ℝ)| ≤ ε * (U1.card : ℝ) := by
      rcases Finset.mem_union.mp hb with hb0 | hb1
      · exact ⟨h00.2.2 b hb0, h10.2.2 b hb0⟩
      · exact ⟨h01.2.2 b hb1, h11.2.2 b hb1⟩
    have heq : ((pairArcCard H U0 {b} : ℝ) + (pairArcCard H U1 {b} : ℝ)) -
        d * ((U0.card : ℝ) + (U1.card : ℝ)) =
        ((pairArcCard H U0 {b} : ℝ) - d * (U0.card : ℝ)) +
        ((pairArcCard H U1 {b} : ℝ) - d * (U1.card : ℝ)) := by ring
    rw [heq]
    calc
      |((pairArcCard H U0 {b} : ℝ) - d * (U0.card : ℝ)) +
          ((pairArcCard H U1 {b} : ℝ) - d * (U1.card : ℝ))|
          ≤ |(pairArcCard H U0 {b} : ℝ) - d * (U0.card : ℝ)| +
            |(pairArcCard H U1 {b} : ℝ) - d * (U1.card : ℝ)| := abs_add_le _ _
      _ ≤ ε * (U0.card : ℝ) + ε * (U1.card : ℝ) := add_le_add hU0 hU1
      _ = ε * ((U0.card : ℝ) + (U1.card : ℝ)) := by ring

lemma isSuperregular_of_pairArcCard_eq {ε d : ℝ} {H H' : Finset (V × V)} {A B : Finset V}
    (heq : ∀ X Y : Finset V, X ⊆ A → Y ⊆ B → pairArcCard H' X Y = pairArcCard H X Y)
    (h : IsSuperregular ε d H A B) : IsSuperregular ε d H' A B := by
  have hdens : ∀ X Y : Finset V, X ⊆ A → Y ⊆ B → pairDensity H' X Y = pairDensity H X Y := by
    intro X Y hX hY; simp [pairDensity, heq X Y hX hY]
  refine ⟨⟨fun X Y hX hY hXc hYc => ?_, ?_⟩, ?_, ?_⟩
  · rw [hdens A B Finset.Subset.rfl Finset.Subset.rfl, hdens X Y hX hY]
    exact h.1.1 X Y hX hY hXc hYc
  · rw [hdens A B Finset.Subset.rfl Finset.Subset.rfl]
    exact h.1.2
  · intro a ha
    rw [heq {a} B (Finset.singleton_subset_iff.mpr ha) Finset.Subset.rfl]
    exact h.2.1 a ha
  · intro b hb
    rw [heq A {b} Finset.Subset.rfl (Finset.singleton_subset_iff.mpr hb)]
    exact h.2.2 b hb

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.Transfer
