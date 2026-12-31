import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Prob.Main

/-!
# Single-step balanced subset extraction for Lemma 3.11

Uses `DerandStatement` (Theorem 3.2 of Osthus--Staden, already proved on mainline)
to extract from a cluster `C` of size `r * q` (`r ≥ 2`) a subset `S' ⊆ C` of
exact size `q` whose intersection with every large member `F a` of a finite
family stays close to `|C ∩ F a| / r`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.BalSplit.L311.SingleSplit

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux

/-- Adjust `S ⊆ C` to a subset `S' ⊆ C` of exact cardinality `q ≤ C.card` while
moving at most `|S.card - q|` vertices (so for any `A`, `|S' ∩ A|` shifts by at
most `|S.card - q|`). -/
lemma exists_exact_card_near {V : Type*} [DecidableEq V]
    {C S : Finset V} {q : ℕ} (hSC : S ⊆ C) (hq : q ≤ C.card) :
    ∃ S' : Finset V, S' ⊆ C ∧ S'.card = q ∧
      ∀ A : Finset V,
        |((S' ∩ A).card : ℝ) - ((S ∩ A).card : ℝ)| ≤
          |(S.card : ℝ) - (q : ℝ)| := by
  by_cases hle : q ≤ S.card
  · obtain ⟨S', hS'S, hS'card⟩ := Finset.exists_subset_card_eq hle
    refine ⟨S', hS'S.trans hSC, hS'card, ?_⟩
    intro A
    have hsub : S' ∩ A ⊆ S ∩ A := Finset.inter_subset_inter_right hS'S
    have hcard_le : (S' ∩ A).card ≤ (S ∩ A).card := Finset.card_le_card hsub
    have hdiff_sub : (S ∩ A) \ (S' ∩ A) ⊆ S \ S' := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
      exact ⟨hx.1.1, fun hxS' => hx.2 ⟨hxS', hx.1.2⟩⟩
    have hdiff_card : (S ∩ A).card - (S' ∩ A).card ≤ S.card - S'.card := by
      rw [← Finset.card_sdiff hsub, ← Finset.card_sdiff hS'S]
      exact Finset.card_le_card hdiff_sub
    have hreal : ((S ∩ A).card : ℝ) - ((S' ∩ A).card : ℝ) ≤ (S.card : ℝ) - (q : ℝ) := by
      rw [← hS'card]
      have h1 : (((S ∩ A).card - (S' ∩ A).card : ℕ) : ℝ) ≤ ((S.card - S'.card : ℕ) : ℝ) := by
        exact_mod_cast hdiff_card
      rw [Nat.cast_sub hcard_le, Nat.cast_sub (hS'card ▸ hle)] at h1
      exact h1
    have hnonneg : 0 ≤ (S.card : ℝ) - (q : ℝ) := by
      have : (q : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hle
      linarith
    have hnonpos : ((S' ∩ A).card : ℝ) - ((S ∩ A).card : ℝ) ≤ 0 := by
      have : ((S' ∩ A).card : ℝ) ≤ ((S ∩ A).card : ℝ) := by exact_mod_cast hcard_le
      linarith
    rw [abs_of_nonpos hnonpos, abs_of_nonneg hnonneg]
    linarith
  · have hlt : S.card < q := Nat.lt_of_not_ge hle
    have hrem : q - S.card ≤ (C \ S).card := by
      rw [Finset.card_sdiff hSC]
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
    have hdisj : Disjoint S T := Finset.disjoint_of_subset_right hTsub Finset.sdiff_disjoint.symm
    refine ⟨S ∪ T, Finset.union_subset hSC (hTsub.trans Finset.sdiff_subset), ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
    · intro A
      have hsub : S ∩ A ⊆ (S ∪ T) ∩ A := Finset.inter_subset_inter_right Finset.subset_union_left
      have hcard_le : (S ∩ A).card ≤ ((S ∪ T) ∩ A).card := Finset.card_le_card hsub
      have hdiff_sub : ((S ∪ T) ∩ A) \ (S ∩ A) ⊆ T := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at hx
        rcases hx.1.1 with hxS | hxT
        · exact False.elim (hx.2 ⟨hxS, hx.1.2⟩)
        · exact hxT
      have hdiff_card : ((S ∪ T) ∩ A).card - (S ∩ A).card ≤ T.card := by
        rw [← Finset.card_sdiff hsub]
        exact Finset.card_le_card hdiff_sub
      have hreal : (((S ∪ T) ∩ A).card : ℝ) - ((S ∩ A).card : ℝ) ≤ (q : ℝ) - (S.card : ℝ) := by
        have h1 : ((((S ∪ T) ∩ A).card - (S ∩ A).card : ℕ) : ℝ) ≤ (T.card : ℝ) := by
          exact_mod_cast hdiff_card
        rw [Nat.cast_sub hcard_le, hTcard, Nat.cast_sub (le_of_lt hlt)] at h1
        exact h1
      have hnonneg : 0 ≤ (((S ∪ T) ∩ A).card : ℝ) - ((S ∩ A).card : ℝ) := by
        have : ((S ∩ A).card : ℝ) ≤ (((S ∪ T) ∩ A).card : ℝ) := by exact_mod_cast hcard_le
        linarith
      have hnonpos : (S.card : ℝ) - (q : ℝ) ≤ 0 := by
        have : (S.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_of_lt hlt)
        linarith
      rw [abs_of_nonneg hnonneg, abs_of_nonpos hnonpos]
      linarith

/-- Single-step extraction: from `C` of size `r * q` (`r ≥ 2`, `q ≥ 1`),
extract `S' ⊆ C` of exact size `q` approximating `|C ∩ F a| / r` for every
`a : Fin M` with `|C ∩ F a| ≥ (η / 2) * |C|`. -/
theorem exists_balanced_slice {V : Type*} [DecidableEq V]
    {C : Finset V} {r q M : ℕ} {F : Fin M → Finset V} {η δ : ℝ}
    (hr : 2 ≤ r) (hq : 1 ≤ q) (hCcard : C.card = r * q)
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hprob : ((2 * M + 2 : ℕ) : ℝ) * Real.exp (-(δ ^ 2 / 3) * ((η / 2) * (q : ℝ))) ≤ 1 / 2) :
    ∃ S' : Finset V, S' ⊆ C ∧ S'.card = q ∧
      ∀ a : Fin M,
        (η / 2) * (C.card : ℝ) ≤ ((C ∩ F a).card : ℝ) →
        |((S' ∩ F a).card : ℝ) - ((C ∩ F a).card : ℝ) / (r : ℝ)| ≤
          δ * (((C ∩ F a).card : ℝ) / (r : ℝ)) + δ * (q : ℝ) := by
  classical
  let e : Fin C.card ≃ {v : V // v ∈ C} := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  -- Index `2 * M + 2` events: `0, 1` for `C` (upper/lower),
  -- `2 + 2*a, 2 + 2*a + 1` for `F a` (upper/lower) when large, else `C`.
  let isLarge : Fin M → Prop := fun a => (η / 2) * (C.card : ℝ) ≤ ((C ∩ F a).card : ℝ)
  let targetSet : Fin (2 * M + 2) → Finset V := fun i =>
    if h0 : i.1 < 2 then C
    else
      let a : Fin M := ⟨(i.1 - 2) / 2, by omega⟩
      if isLarge a then C ∩ F a else C
  let dir : Fin (2 * M + 2) → Bool := fun i => decide (i.1 % 2 = 0)
  let w : Fin (2 * M + 2) → Fin C.card → Bool := fun i j => decide ((e j).1 ∈ targetSet i)
  let p : ℝ := 1 / (r : ℝ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one hr_pos]; exact_mod_cast (by omega : 1 ≤ r)
  have hfilter_card : ∀ i : Fin (2 * M + 2),
      (Finset.univ.filter (fun j : Fin C.card => w i j = true)).card = (targetSet i).card := by
    intro i
    have hsub : targetSet i ⊆ C := by
      dsimp only [targetSet]
      split_ifs
      · exact Finset.Subset.refl _
      · exact Finset.inter_subset_left
      · exact Finset.Subset.refl _
    refine Finset.card_bij (fun j _ => (e j).1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w, decide_eq_true_eq] at hj
      exact hj
    · intro j₁ _ j₂ _ heq
      exact e.injective (Subtype.ext heq)
    · intro v hv
      refine ⟨e.symm ⟨v, hsub hv⟩, ?_, by simp⟩
      simp [w, hv]
  have htarget_large : ∀ i : Fin (2 * M + 2),
      (η / 2) * (q : ℝ) ≤ p * ((targetSet i).card : ℝ) := by
    intro i
    have hC_ge : (η / 2) * (C.card : ℝ) ≤ ((targetSet i).card : ℝ) := by
      dsimp only [targetSet]
      split_ifs with h0 hL
      · have hCnonneg : (0 : ℝ) ≤ (C.card : ℝ) := Nat.cast_nonneg _
        nlinarith
      · exact hL
      · have hCnonneg : (0 : ℝ) ≤ (C.card : ℝ) := Nat.cast_nonneg _
        nlinarith
    have hCeq : (C.card : ℝ) = (r : ℝ) * (q : ℝ) := by exact_mod_cast hCcard
    have hmul : p * ((η / 2) * (C.card : ℝ)) ≤ p * ((targetSet i).card : ℝ) :=
      mul_le_mul_of_nonneg_left hC_ge hp0
    have hsimp : p * ((η / 2) * (C.card : ℝ)) = (η / 2) * (q : ℝ) := by
      rw [hCeq]; dsimp only [p]; field_simp [ne_of_gt hr_pos]; ring
    linarith
  have hsum_le :
      (∑ i : Fin (2 * M + 2),
        Real.exp (-(δ ^ 2 / 3) *
          (p * ((Finset.univ.filter (fun j : Fin C.card => w i j = true)).card : ℝ)))) ≤ 1 / 2 := by
    have hterm : ∀ i : Fin (2 * M + 2),
        Real.exp (-(δ ^ 2 / 3) *
          (p * ((Finset.univ.filter (fun j : Fin C.card => w i j = true)).card : ℝ))) ≤
        Real.exp (-(δ ^ 2 / 3) * ((η / 2) * (q : ℝ))) := by
      intro i
      rw [hfilter_card i]
      apply Real.exp_le_exp.mpr
      have h1 : 0 ≤ δ ^ 2 / 3 := by positivity
      have h2 := htarget_large i
      nlinarith
    calc ∑ i : Fin (2 * M + 2),
          Real.exp (-(δ ^ 2 / 3) *
            (p * ((Finset.univ.filter (fun j : Fin C.card => w i j = true)).card : ℝ)))
        ≤ ∑ _i : Fin (2 * M + 2), Real.exp (-(δ ^ 2 / 3) * ((η / 2) * (q : ℝ))) :=
          Finset.sum_le_sum (fun i _ => hterm i)
      _ = ((2 * M + 2 : ℕ) : ℝ) * Real.exp (-(δ ^ 2 / 3) * ((η / 2) * (q : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 / 2 := hprob
  have hderand :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Prob.Main.prob_tools.2
  obtain ⟨x, hx⟩ := hderand C.card (2 * M + 2) p (fun _ => δ) dir w hp0 hp1
    (fun _ => ⟨hδ0, hδ1⟩) hsum_le
  let S : Finset V := (Finset.univ.filter (fun j : Fin C.card => x j = true)).image (fun j => (e j).1)
  have hSC : S ⊆ C := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    exact (e j).2
  have hphi_eq : ∀ i : Fin (2 * M + 2),
      (Finset.univ.filter (fun j : Fin C.card => w i j = true ∧ x j = true)).card =
        (S ∩ targetSet i).card := by
    intro i
    refine Finset.card_bij (fun j _ => (e j).1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w, decide_eq_true_eq] at hj
      refine Finset.mem_inter.mpr ⟨?_, hj.1⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, rfl⟩
    · intro j₁ _ j₂ _ heq
      exact e.injective (Subtype.ext heq)
    · intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvS, hvT⟩
      rcases Finset.mem_image.mp hvS with ⟨j, hj, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨j, by simp [w, hvT, hj], rfl⟩
  have hS_card_bound : |(S.card : ℝ) - (q : ℝ)| ≤ δ * (q : ℝ) := by
    have h0 := hx ⟨0, by omega⟩
    have h1 := hx ⟨1, by omega⟩
    have hdir0 : dir ⟨0, by omega⟩ = true := by simp [dir]
    have hdir1 : dir ⟨1, by omega⟩ = false := by simp [dir]
    have hW0 : p * ((Finset.univ.filter (fun j : Fin C.card => w ⟨0, by omega⟩ j = true)).card : ℝ) = (q : ℝ) := by
      rw [hfilter_card ⟨0, by omega⟩]
      have : targetSet ⟨0, by omega⟩ = C := by simp [targetSet]
      rw [this, show (C.card : ℝ) = (r : ℝ) * (q : ℝ) by exact_mod_cast hCcard]
      dsimp only [p]; field_simp [ne_of_gt hr_pos]
    have hW1 : p * ((Finset.univ.filter (fun j : Fin C.card => w ⟨1, by omega⟩ j = true)).card : ℝ) = (q : ℝ) := by
      rw [hfilter_card ⟨1, by omega⟩]
      have : targetSet ⟨1, by omega⟩ = C := by simp [targetSet]
      rw [this, show (C.card : ℝ) = (r : ℝ) * (q : ℝ) by exact_mod_cast hCcard]
      dsimp only [p]; field_simp [ne_of_gt hr_pos]
    have hφ0 : ((Finset.univ.filter (fun j : Fin C.card => w ⟨0, by omega⟩ j = true ∧ x j = true)).card : ℝ) = (S.card : ℝ) := by
      rw [hphi_eq ⟨0, by omega⟩]
      have : targetSet ⟨0, by omega⟩ = C := by simp [targetSet]
      rw [this, Finset.inter_eq_left.mpr hSC]
    have hφ1 : ((Finset.univ.filter (fun j : Fin C.card => w ⟨1, by omega⟩ j = true ∧ x j = true)).card : ℝ) = (S.card : ℝ) := by
      rw [hphi_eq ⟨1, by omega⟩]
      have : targetSet ⟨1, by omega⟩ = C := by simp [targetSet]
      rw [this, Finset.inter_eq_left.mpr hSC]
    simp only [hdir0, hdir1, hW0, hW1, hφ0, hφ1, Bool.false_eq_true, Bool.true_eq_false, false_and,
      or_false, true_and, false_or] at h0 h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hq_le_C : q ≤ C.card := by
    rw [hCcard]; exact Nat.le_mul_of_pos_left q (by omega)
  obtain ⟨S', hS'C, hS'card, hS'near⟩ := exists_exact_card_near hSC hq_le_C
  refine ⟨S', hS'C, hS'card, ?_⟩
  intro a hLa
  let i0 : Fin (2 * M + 2) := ⟨2 + 2 * a.1, by omega⟩
  let i1 : Fin (2 * M + 2) := ⟨2 + 2 * a.1 + 1, by omega⟩
  have hti0 : targetSet i0 = C ∩ F a := by
    have hnot : ¬ (i0.1 < 2) := by dsimp only [i0]; omega
    have haeq : (⟨(i0.1 - 2) / 2, by omega⟩ : Fin M) = a := by ext; dsimp only [i0]; omega
    dsimp only [targetSet]
    rw [dif_neg hnot]
    simp only [haeq, isLarge, if_pos hLa]
  have hti1 : targetSet i1 = C ∩ F a := by
    have hnot : ¬ (i1.1 < 2) := by dsimp only [i1]; omega
    have haeq : (⟨(i1.1 - 2) / 2, by omega⟩ : Fin M) = a := by ext; dsimp only [i1]; omega
    dsimp only [targetSet]
    rw [dif_neg hnot]
    simp only [haeq, isLarge, if_pos hLa]
  have hdir0 : dir i0 = true := by
    dsimp only [dir, i0]; simp
  have hdir1 : dir i1 = false := by
    dsimp only [dir, i1]; simp; omega
  have h0 := hx i0
  have h1 := hx i1
  have hW0 : p * ((Finset.univ.filter (fun j : Fin C.card => w i0 j = true)).card : ℝ) =
      ((C ∩ F a).card : ℝ) / (r : ℝ) := by
    rw [hfilter_card i0, hti0]; dsimp only [p]; ring
  have hW1 : p * ((Finset.univ.filter (fun j : Fin C.card => w i1 j = true)).card : ℝ) =
      ((C ∩ F a).card : ℝ) / (r : ℝ) := by
    rw [hfilter_card i1, hti1]; dsimp only [p]; ring
  have hφ0 : ((Finset.univ.filter (fun j : Fin C.card => w i0 j = true ∧ x j = true)).card : ℝ) =
      ((S ∩ F a).card : ℝ) := by
    rw [hphi_eq i0, hti0, ← Finset.inter_assoc, Finset.inter_eq_left.mpr hSC]
  have hφ1 : ((Finset.univ.filter (fun j : Fin C.card => w i1 j = true ∧ x j = true)).card : ℝ) =
      ((S ∩ F a).card : ℝ) := by
    rw [hphi_eq i1, hti1, ← Finset.inter_assoc, Finset.inter_eq_left.mpr hSC]
  simp only [hdir0, hdir1, hW0, hW1, hφ0, hφ1, Bool.false_eq_true, Bool.true_eq_false, false_and,
    or_false, true_and, false_or] at h0 h1
  have hS_approx : |((S ∩ F a).card : ℝ) - ((C ∩ F a).card : ℝ) / (r : ℝ)| ≤
      δ * (((C ∩ F a).card : ℝ) / (r : ℝ)) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hnear := hS'near (F a)
  have htri :
      |((S' ∩ F a).card : ℝ) - ((C ∩ F a).card : ℝ) / (r : ℝ)| ≤
        |((S' ∩ F a).card : ℝ) - ((S ∩ F a).card : ℝ)| +
        |((S ∩ F a).card : ℝ) - ((C ∩ F a).card : ℝ) / (r : ℝ)| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (((S' ∩ F a).card : ℝ) - ((S ∩ F a).card : ℝ))
        (((S ∩ F a).card : ℝ) - ((C ∩ F a).card : ℝ) / (r : ℝ))
  linarith

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.BalSplit.L311.SingleSplit
