import ErdosFaberLovasz.Specs.Kahn46VuTestsAux

/-!
# Row estimates and co-occurrence size bound for Vu's decomposition tests

Proves `ErdosFaberLovasz.Specs.Kahn46VuTestsAux.CooccurrenceSizeTheorem`.
-/

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46VuTestsOverlap

open Finset
open ErdosFaberLovasz.Specs.Kahn46VuAux.Vu
open ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux
open ErdosFaberLovasz.Specs.Kahn46VuTestsAux

section Helpers

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D r K : ℕ} {ω ρ δ : ℝ}

private lemma highUnion_subset_piece (d : Classes G D r K ω ρ δ I) (i : I) (A : Finset V) :
    highUnion d i A ⊆ d.piece i := by
  classical
  intro z hz
  simp only [highUnion, mem_biUnion, mem_filter, id_eq] at hz
  rcases hz with ⟨B, ⟨hB, _⟩, hzB⟩
  exact (d.partition i).le hB hzB

private lemma highUnion_inter_card_le (d : Classes G D r K ω ρ δ I)
    (hω : 0 ≤ ω) {x : V} {i j : I} (hj : j < i)
    (hxi : x ∈ d.piece i) (hxj : x ∈ d.piece j) :
    ((highUnion d i (d.part i x) ∩ highUnion d j (d.part j x)).card : ℝ) ≤ ω * D := by
  classical
  by_cases hbig : ω * D < ((d.piece i ∩ d.piece j).card : ℝ)
  · have hempty : highUnion d i (d.part i x) ∩ highUnion d j (d.part j x) = ∅ := by
      ext z
      simp only [mem_inter, not_mem_empty, iff_false, not_and]
      intro hzi hzj
      have hA_mem : d.part i x ∈ (d.partition i).parts := (d.partition i).part_mem hxi
      have hxA : x ∈ d.part i x := (d.partition i).mem_part hxi
      have hA_sub : d.part i x ⊆ d.piece j := by
        rcases d.refines i (d.part i x) hA_mem j hj hbig with hsub | hdisj
        · exact hsub
        · exfalso
          exact Finset.disjoint_left.mp hdisj hxA hxj
      simp only [highUnion, mem_biUnion, mem_filter, id_eq] at hzi
      rcases hzi with ⟨B, ⟨hB_mem, hB_high⟩, hzB⟩
      have hnot_both : ¬ (d.part i x ⊆ d.piece j ∧ B ⊆ d.piece j) :=
        hB_high.1.1 j hj hbig
      have hB_not_sub : ¬ (B ⊆ d.piece j) := fun hB_sub => hnot_both ⟨hA_sub, hB_sub⟩
      have hB_disj : Disjoint B (d.piece j) := by
        rcases d.refines i B hB_mem j hj hbig with hsub | hdisj
        · exact absurd hsub hB_not_sub
        · exact hdisj
      have hz_pj : z ∈ d.piece j := highUnion_subset_piece d j (d.part j x) hzj
      exact Finset.disjoint_left.mp hB_disj hzB hz_pj
    rw [hempty, card_empty, Nat.cast_zero]
    exact mul_nonneg hω (Nat.cast_nonneg D)
  · push_neg at hbig
    have hsub : highUnion d i (d.part i x) ∩ highUnion d j (d.part j x) ⊆ d.piece i ∩ d.piece j := by
      intro z hz
      rw [mem_inter] at hz ⊢
      exact ⟨highUnion_subset_piece d i _ hz.1, highUnion_subset_piece d j _ hz.2⟩
    exact le_trans (Nat.cast_le.mpr (card_le_card hsub)) hbig

omit [Fintype V] [Fintype I] in
private lemma sum_card_le_biUnion_add_pairs (F : Finset I) (H : I → Finset V) :
    (∑ i ∈ F, (H i).card) ≤
      (F.biUnion H).card + ∑ i ∈ F, ∑ j ∈ F.filter (fun j => j < i), (H i ∩ H j).card := by
  classical
  have h1 : ∑ i ∈ F, (H i).card =
      ∑ z ∈ F.biUnion H, (F.filter (fun i => z ∈ H i)).card := by
    have hstep : ∀ i ∈ F, (H i).card = ∑ z ∈ F.biUnion H, if z ∈ H i then 1 else 0 := by
      intro i hi
      rw [← card_filter]
      congr 1
      ext z
      simp only [mem_filter, mem_biUnion]
      exact ⟨fun hz => ⟨⟨i, hi, hz⟩, hz⟩, fun h => h.2⟩
    rw [sum_congr rfl hstep, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [card_filter]
  have h2 : ∑ i ∈ F, ∑ j ∈ F.filter (fun j => j < i), (H i ∩ H j).card =
      ∑ z ∈ F.biUnion H, ∑ i ∈ F, ∑ j ∈ F.filter (fun j => j < i),
        if z ∈ H i ∧ z ∈ H j then 1 else 0 := by
    have hstep : ∀ i ∈ F, ∀ j ∈ F.filter (fun j => j < i),
        (H i ∩ H j).card = ∑ z ∈ F.biUnion H, if z ∈ H i ∧ z ∈ H j then 1 else 0 := by
      intro i hi j _
      rw [← card_filter]
      congr 1
      ext z
      simp only [mem_inter, mem_filter, mem_biUnion]
      exact ⟨fun hz => ⟨⟨i, hi, hz.1⟩, hz⟩, fun h => h.2⟩
    calc ∑ i ∈ F, ∑ j ∈ F.filter (fun j => j < i), (H i ∩ H j).card
        = ∑ i ∈ F, ∑ j ∈ F.filter (fun j => j < i),
            ∑ z ∈ F.biUnion H, if z ∈ H i ∧ z ∈ H j then 1 else 0 := by
          refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => hstep i hi j hj
      _ = ∑ i ∈ F, ∑ z ∈ F.biUnion H, ∑ j ∈ F.filter (fun j => j < i),
            if z ∈ H i ∧ z ∈ H j then 1 else 0 := by
          refine sum_congr rfl fun i _ => sum_comm
      _ = ∑ z ∈ F.biUnion H, ∑ i ∈ F, ∑ j ∈ F.filter (fun j => j < i),
            if z ∈ H i ∧ z ∈ H j then 1 else 0 := sum_comm
  rw [h1, h2, card_eq_sum_ones, ← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  set S := F.filter (fun i => z ∈ H i) with hS
  have hSne : S.Nonempty := by
    rw [mem_biUnion] at hz
    rcases hz with ⟨i, hi, hzi⟩
    exact ⟨i, mem_filter.mpr ⟨hi, hzi⟩⟩
  set m := S.min' hSne with hm
  have hmS : m ∈ S := min'_mem S hSne
  have hmF : m ∈ F := (mem_filter.mp hmS).1
  have hzm : z ∈ H m := (mem_filter.mp hmS).2
  have hcard : S.card = 1 + (S.erase m).card := by
    have := card_erase_add_one hmS
    omega
  rw [hcard]
  refine Nat.add_le_add_left ?_ 1
  calc (S.erase m).card
      = ∑ _i ∈ S.erase m, 1 := by simp
    _ ≤ ∑ i ∈ S.erase m, ∑ j ∈ F.filter (fun j => j < i),
          if z ∈ H i ∧ z ∈ H j then 1 else 0 := by
        refine sum_le_sum fun i hi => ?_
        have hiS : i ∈ S := mem_of_mem_erase hi
        have hne : i ≠ m := ne_of_mem_erase hi
        have hle : m ≤ i := min'_le S i hiS
        have hlt : m < i := lt_of_le_of_ne hle (Ne.symm hne)
        have hm_filt : m ∈ F.filter (fun j => j < i) := mem_filter.mpr ⟨hmF, hlt⟩
        have hzi : z ∈ H i := (mem_filter.mp hiS).2
        have hterm : (if z ∈ H i ∧ z ∈ H m then 1 else 0) = 1 := by simp [hzi, hzm]
        exact le_trans (le_of_eq hterm.symm)
          (single_le_sum (f := fun j => if z ∈ H i ∧ z ∈ H j then 1 else 0)
            (fun _ _ => Nat.zero_le _) hm_filt)
    _ ≤ ∑ i ∈ F, ∑ j ∈ F.filter (fun j => j < i),
          if z ∈ H i ∧ z ∈ H j then 1 else 0 := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro i hi
        exact (mem_filter.mp (mem_of_mem_erase hi)).1

private lemma highUnion_sdiff_card_le (d : Classes G D r K ω ρ δ I)
    {v : V} {i : I} (hv : v ∈ d.good i) :
    ((highUnion d i (d.part i v) \ G.neighborFinset v).card : ℝ) ≤
      δ * ((highUnion d i (d.part i v)).card : ℝ) + 8 * √ρ * D := by
  classical
  set A := d.part i v
  set S := (d.partition i).parts.filter fun B => d.high i A B
  have hdisj : Set.PairwiseDisjoint (S : Set (Finset V)) id := by
    intro B₁ hB₁ B₂ hB₂ hne
    exact (d.partition i).disjoint (mem_filter.mp hB₁).1 (mem_filter.mp hB₂).1 hne
  have hdisj_sdiff : Set.PairwiseDisjoint (S : Set (Finset V)) (fun B => B \ G.neighborFinset v) := by
    intro B₁ hB₁ B₂ hB₂ hne
    exact (hdisj hB₁ hB₂ hne).mono sdiff_subset sdiff_subset
  have hH_card : ((highUnion d i A).card : ℝ) = ∑ B ∈ S, (B.card : ℝ) := by
    have : (highUnion d i A).card = ∑ B ∈ S, B.card := card_biUnion hdisj
    rw [this, Nat.cast_sum]
  have hsdiff_eq : highUnion d i A \ G.neighborFinset v = S.biUnion (fun B => B \ G.neighborFinset v) := by
    ext z
    simp only [highUnion, S, mem_biUnion, mem_sdiff, mem_filter, id_eq]
    constructor
    · rintro ⟨⟨B, hB, hzB⟩, hzn⟩
      exact ⟨B, hB, hzB, hzn⟩
    · rintro ⟨B, hB, hzB, hzn⟩
      exact ⟨⟨B, hB, hzB⟩, hzn⟩
  have hsdiff_card : ((highUnion d i A \ G.neighborFinset v).card : ℝ) =
      ∑ B ∈ S, ((B \ G.neighborFinset v).card : ℝ) := by
    rw [hsdiff_eq, card_biUnion hdisj_sdiff, Nat.cast_sum]
  have hterm : ∀ B ∈ S, ((B \ G.neighborFinset v).card : ℝ) ≤
      δ * (B.card : ℝ) + |((G.neighborFinset v ∩ B).card : ℝ) - crossDensity G A B * (B.card : ℝ)| := by
    intro B hB
    have hhigh : d.high i A B := (mem_filter.mp hB).2
    have hdens : 1 - δ ≤ crossDensity G A B := hhigh.2
    have hB_nonneg : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
    have hmul : (1 - δ) * (B.card : ℝ) ≤ crossDensity G A B * (B.card : ℝ) :=
      mul_le_mul_of_nonneg_right hdens hB_nonneg
    have hsplit : (B \ G.neighborFinset v).card + (G.neighborFinset v ∩ B).card = B.card := by
      rw [inter_comm]
      exact card_sdiff_add_card_inter B (G.neighborFinset v)
    have hsplitR : ((B \ G.neighborFinset v).card : ℝ) + ((G.neighborFinset v ∩ B).card : ℝ) = (B.card : ℝ) := by
      exact_mod_cast hsplit
    have habs : crossDensity G A B * (B.card : ℝ) - ((G.neighborFinset v ∩ B).card : ℝ) ≤
        |((G.neighborFinset v ∩ B).card : ℝ) - crossDensity G A B * (B.card : ℝ)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  have hS_sub : S ⊆ regularPartners G (d.partition i) ρ A := by
    intro B hB
    rw [mem_filter] at hB
    simp only [regularPartners, mem_filter]
    exact ⟨hB.1, hB.2.1.2⟩
  have hrow_le : ∑ B ∈ S, |((G.neighborFinset v ∩ B).card : ℝ) - crossDensity G A B * (B.card : ℝ)| ≤
      regularRowError G (d.partition i) ρ A v := by
    unfold regularRowError
    exact sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => abs_nonneg _
  have hgood : regularRowError G (d.partition i) ρ A v ≤ 4 * √ρ * ((d.piece i).card : ℝ) := by
    unfold Classes.good goodVertices at hv
    exact (mem_filter.mp hv).2
  have hsize : ((d.piece i).card : ℝ) ≤ 2 * (D : ℝ) := by
    exact_mod_cast d.size i
  have hsqrt_nonneg : 0 ≤ √ρ := Real.sqrt_nonneg ρ
  have hgoodD : regularRowError G (d.partition i) ρ A v ≤ 8 * √ρ * (D : ℝ) := by
    nlinarith
  rw [hsdiff_card, hH_card, mul_sum]
  calc ∑ B ∈ S, ((B \ G.neighborFinset v).card : ℝ)
      ≤ ∑ B ∈ S, (δ * (B.card : ℝ) +
          |((G.neighborFinset v ∩ B).card : ℝ) - crossDensity G A B * (B.card : ℝ)|) :=
        sum_le_sum hterm
    _ = (∑ B ∈ S, δ * (B.card : ℝ)) +
          ∑ B ∈ S, |((G.neighborFinset v ∩ B).card : ℝ) - crossDensity G A B * (B.card : ℝ)| :=
        sum_add_distrib
    _ ≤ (∑ B ∈ S, δ * (B.card : ℝ)) + 8 * √ρ * (D : ℝ) :=
        add_le_add_left (le_trans hrow_le hgoodD) _

private lemma biUnion_sdiff_card_le (d : Classes G D r K ω ρ δ I)
    (hω : 0 ≤ ω) (hrω : (r : ℝ)^2 * ω ≤ 1) (hρδ : 8 * r * √ρ ≤ δ)
    (hδ : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4) (hdeg : ∀ v, G.degree v ≤ D)
    {v : V} {F : Finset I} (hvF : ∀ i ∈ F, v ∈ d.good i) :
    (((F.biUnion fun i => highUnion d i (d.part i v)) \ G.neighborFinset v).card : ℝ) ≤
      4 * δ * D := by
  classical
  set H : I → Finset V := fun i => highUnion d i (d.part i v)
  set U : Finset V := F.biUnion H
  have hF_sub : F ⊆ univ.filter (fun i => v ∈ d.piece i) := by
    intro i hi
    rw [mem_filter]
    refine ⟨mem_univ i, ?_⟩
    have hv := hvF i hi
    unfold Classes.good goodVertices at hv
    exact (mem_filter.mp hv).1
  have hF_card : F.card ≤ r := le_trans (card_le_card hF_sub) (d.multiplicity v)
  have hF_cardR : (F.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hF_card
  have hpairs : (∑ i ∈ F, ∑ j ∈ F.filter (fun j => j < i), ((H i ∩ H j).card : ℝ)) ≤ (D : ℝ) := by
    have h1 : ∀ i ∈ F, ∑ j ∈ F.filter (fun j => j < i), ((H i ∩ H j).card : ℝ) ≤
        ∑ _j ∈ F, (ω * (D : ℝ)) := by
      intro i hi
      calc ∑ j ∈ F.filter (fun j => j < i), ((H i ∩ H j).card : ℝ)
          ≤ ∑ _j ∈ F.filter (fun j => j < i), (ω * (D : ℝ)) := by
            refine sum_le_sum fun j hj => ?_
            have hjF : j ∈ F := (mem_filter.mp hj).1
            have hlt : j < i := (mem_filter.mp hj).2
            have hvi : v ∈ d.piece i := (mem_filter.mp (hF_sub hi)).2
            have hvj : v ∈ d.piece j := (mem_filter.mp (hF_sub hjF)).2
            exact highUnion_inter_card_le d hω hlt hvi hvj
        _ ≤ ∑ _j ∈ F, (ω * (D : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ F)
              (fun _ _ _ => mul_nonneg hω (Nat.cast_nonneg D))
    calc ∑ i ∈ F, ∑ j ∈ F.filter (fun j => j < i), ((H i ∩ H j).card : ℝ)
        ≤ ∑ _i ∈ F, ∑ _j ∈ F, (ω * (D : ℝ)) := sum_le_sum h1
      _ = (F.card : ℝ) ^ 2 * ω * (D : ℝ) := by
          simp only [sum_const, nsmul_eq_mul]
          ring
      _ ≤ (r : ℝ) ^ 2 * ω * (D : ℝ) := by
          have hsq : (F.card : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) F.card]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hω) (Nat.cast_nonneg D)
      _ ≤ 1 * (D : ℝ) := mul_le_mul_of_nonneg_right hrω (Nat.cast_nonneg D)
      _ = (D : ℝ) := one_mul _
  have hsum_H : (∑ i ∈ F, ((H i).card : ℝ)) ≤ (U.card : ℝ) + (D : ℝ) := by
    have hnat := sum_card_le_biUnion_add_pairs F H
    have hreal : (∑ i ∈ F, ((H i).card : ℝ)) ≤
        (U.card : ℝ) + ∑ i ∈ F, ∑ j ∈ F.filter (fun j => j < i), ((H i ∩ H j).card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hsdiff_sub : U \ G.neighborFinset v ⊆ F.biUnion (fun i => H i \ G.neighborFinset v) := by
    intro z hz
    rw [mem_sdiff, mem_biUnion] at hz
    rcases hz with ⟨⟨i, hi, hzi⟩, hzn⟩
    exact mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hzi, hzn⟩⟩
  have hsdiff_le_sum : ((U \ G.neighborFinset v).card : ℝ) ≤
      ∑ i ∈ F, ((H i \ G.neighborFinset v).card : ℝ) := by
    have hnat : (U \ G.neighborFinset v).card ≤ ∑ i ∈ F, (H i \ G.neighborFinset v).card :=
      le_trans (card_le_card hsdiff_sub) card_biUnion_le
    exact_mod_cast hnat
  have hsqrt_nonneg : 0 ≤ √ρ := Real.sqrt_nonneg ρ
  have hsdiff_bound : ((U \ G.neighborFinset v).card : ℝ) ≤ δ * (U.card : ℝ) + 2 * δ * (D : ℝ) := by
    calc ((U \ G.neighborFinset v).card : ℝ)
        ≤ ∑ i ∈ F, ((H i \ G.neighborFinset v).card : ℝ) := hsdiff_le_sum
      _ ≤ ∑ i ∈ F, (δ * ((H i).card : ℝ) + 8 * √ρ * (D : ℝ)) :=
          sum_le_sum fun i hi => highUnion_sdiff_card_le d (hvF i hi)
      _ = δ * (∑ i ∈ F, ((H i).card : ℝ)) + (F.card : ℝ) * (8 * √ρ * (D : ℝ)) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      _ ≤ δ * ((U.card : ℝ) + (D : ℝ)) + (r : ℝ) * (8 * √ρ * (D : ℝ)) := by
          have h1 : δ * (∑ i ∈ F, ((H i).card : ℝ)) ≤ δ * ((U.card : ℝ) + (D : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_H hδ
          have h2 : (F.card : ℝ) * (8 * √ρ * (D : ℝ)) ≤ (r : ℝ) * (8 * √ρ * (D : ℝ)) :=
            mul_le_mul_of_nonneg_right hF_cardR (by positivity)
          linarith
      _ ≤ δ * ((U.card : ℝ) + (D : ℝ)) + δ * (D : ℝ) := by
          have h2 : (r : ℝ) * (8 * √ρ * (D : ℝ)) = (8 * (r : ℝ) * √ρ) * (D : ℝ) := by ring
          rw [h2]
          have h3 : (8 * (r : ℝ) * √ρ) * (D : ℝ) ≤ δ * (D : ℝ) :=
            mul_le_mul_of_nonneg_right hρδ (Nat.cast_nonneg D)
          linarith
      _ = δ * (U.card : ℝ) + 2 * δ * (D : ℝ) := by ring
  have hU_sub : U ⊆ G.neighborFinset v ∪ (U \ G.neighborFinset v) := by
    intro z hz
    by_cases hzn : z ∈ G.neighborFinset v
    · exact mem_union_left _ hzn
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hz, hzn⟩)
  have hU_card : (U.card : ℝ) ≤ (D : ℝ) + ((U \ G.neighborFinset v).card : ℝ) := by
    have hnat : U.card ≤ (G.neighborFinset v).card + (U \ G.neighborFinset v).card :=
      le_trans (card_le_card hU_sub) (card_union_le _ _)
    have hdeg_v : (G.neighborFinset v).card ≤ D := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg v
    have hnat' : U.card ≤ D + (U \ G.neighborFinset v).card := by omega
    exact_mod_cast hnat'
  have hU_le_2D : (U.card : ℝ) ≤ 2 * (D : ℝ) := by
    have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    nlinarith
  nlinarith

private lemma codegree_le_maxCodegree {x x' : V} (hne : x ≠ x') :
    (G.neighborFinset x ∩ G.neighborFinset x').card ≤ maxCodegree G := by
  classical
  have heq : (G.neighborFinset x ∩ G.neighborFinset x').card =
      Fintype.card (G.commonNeighbors x x') := by
    rw [← Set.toFinset_card]
    congr 1
    ext z
    simp [SimpleGraph.commonNeighbors, SimpleGraph.mem_neighborFinset]
  rw [heq]
  unfold maxCodegree
  refine le_trans ?_ (le_sup (f := fun u : V =>
    (@Finset.erase V (fun a b => Classical.propDecidable (a = b)) Finset.univ u).sup
      fun y => Fintype.card (G.commonNeighbors u y)) (mem_univ x))
  have hx' : x' ∈ @Finset.erase V (fun a b => Classical.propDecidable (a = b)) Finset.univ x :=
    (@Finset.mem_erase V (fun a b => Classical.propDecidable (a = b)) x' x Finset.univ).mpr
      ⟨hne.symm, mem_univ x'⟩
  exact le_sup (f := fun y => Fintype.card (G.commonNeighbors x y)) hx'

end Helpers

theorem cooccurrence_size : CooccurrenceSizeTheorem := by
  intro V I _ _ _ _ G _ D r K ω ρ δ d s _hD hω hrω _hρ hρδ hδ hδ4 hdeg hcodeg
  intro x x' hne F hF
  classical
  set U : Finset V := F.biUnion fun i => highUnion d i (d.part i x)
  have hU_eq : U = F.biUnion fun i => highUnion d i (d.part i x') := by
    refine biUnion_congr rfl fun i hi => ?_
    rw [(hF i hi).2.2]
  have hx_err : ((U \ G.neighborFinset x).card : ℝ) ≤ 4 * δ * D :=
    biUnion_sdiff_card_le d hω hrω hρδ hδ hδ4 hdeg (fun i hi => (hF i hi).1)
  have hx'_err : ((U \ G.neighborFinset x').card : ℝ) ≤ 4 * δ * D := by
    rw [hU_eq]
    exact biUnion_sdiff_card_le d hω hrω hρδ hδ hδ4 hdeg (fun i hi => (hF i hi).2.1)
  have hU_cover : U ⊆ (G.neighborFinset x ∩ G.neighborFinset x') ∪
      (U \ G.neighborFinset x) ∪ (U \ G.neighborFinset x') := by
    intro z hz
    by_cases h1 : z ∈ G.neighborFinset x
    · by_cases h2 : z ∈ G.neighborFinset x'
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h1, h2⟩))
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hz, h2⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hz, h1⟩))
  have hU_card : (U.card : ℝ) ≤
      ((G.neighborFinset x ∩ G.neighborFinset x').card : ℝ) +
      ((U \ G.neighborFinset x).card : ℝ) + ((U \ G.neighborFinset x').card : ℝ) := by
    have h1 := card_le_card hU_cover
    have h2 := card_union_le ((G.neighborFinset x ∩ G.neighborFinset x') ∪ (U \ G.neighborFinset x))
      (U \ G.neighborFinset x')
    have h3 := card_union_le (G.neighborFinset x ∩ G.neighborFinset x') (U \ G.neighborFinset x)
    have hnat : U.card ≤ (G.neighborFinset x ∩ G.neighborFinset x').card +
        (U \ G.neighborFinset x).card + (U \ G.neighborFinset x').card := by omega
    exact_mod_cast hnat
  have hco : ((G.neighborFinset x ∩ G.neighborFinset x').card : ℝ) ≤ (maxCodegree G : ℝ) := by
    exact_mod_cast codegree_le_maxCodegree hne
  linarith

end ErdosFaberLovasz.Impl.Thm61.Kahn46VuTestsOverlap
