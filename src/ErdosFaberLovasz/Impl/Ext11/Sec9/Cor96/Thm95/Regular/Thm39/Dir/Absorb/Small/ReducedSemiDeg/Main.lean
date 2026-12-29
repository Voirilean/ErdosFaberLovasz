import Mathlib
import ErdosFaberLovasz.Specs.Thm39RegPartAux

/-!
# Minimum semidegree of the reduced digraph (Kühn–Osthus Lemma 5.1, first half)

Proves `ErdosFaberLovasz.Specs.Thm39RegPartAux.ReducedSemiDegStatement`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.ReducedSemiDeg.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39RegPartAux

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma cl_card {L m : ℕ} (P : EqualPartition V L m) (i : Fin L) :
    (P.cl i).card = m := P.hcard i

private lemma card_mul_le_card_univ {L m : ℕ} (P : EqualPartition V L m) :
    L * m ≤ Fintype.card V := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L))) P.cl := by
    intro i _ j _ hij
    change Disjoint (P.cl i) (P.cl j)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (Option.some.inj (hvi.symm.trans hvj))
  have hbi : (Finset.univ.biUnion P.cl).card = L * m := by
    rw [Finset.card_biUnion hdisj]
    simp [cl_card]
  calc
    L * m = (Finset.univ.biUnion P.cl).card := hbi.symm
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card V := Finset.card_univ

private lemma dOut_eq_filter_card {L : ℕ} (R : Finset (Fin L × Fin L)) (i : Fin L) :
    dOut R i = (Finset.univ.filter (fun j : Fin L => (i, j) ∈ R)).card := by
  unfold dOut
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases p with ⟨a, b⟩
    dsimp only at hp ⊢
    rw [← hp.2]
    exact hp.1
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨hj, rfl⟩, rfl⟩

private lemma dIn_eq_filter_card {L : ℕ} (R : Finset (Fin L × Fin L)) (i : Fin L) :
    dIn R i = (Finset.univ.filter (fun j : Fin L => (j, i) ∈ R)).card := by
  unfold dIn
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases p with ⟨a, b⟩
    dsimp only at hp ⊢
    rw [← hp.2]
    exact hp.1
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨(j, i), Finset.mem_filter.mpr ⟨hj, rfl⟩, rfl⟩

private lemma mem_cl_of_not_mem_exc {L m : ℕ} (P : EqualPartition V L m) {v : V}
    (hv : v ∉ P.exc) : ∃ j : Fin L, v ∈ P.cl j := by
  simp only [EqualPartition.exc, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  cases hcol : P.color v with
  | none => exact False.elim (hv hcol)
  | some j =>
    refine ⟨j, ?_⟩
    simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and, hcol]

end Helpers

theorem reduced_semideg : ReducedSemiDegStatement := by
  intro V _ _ D G' α d ε r L m P hα _ _ hm hreg hr hdε hclean i
  rcases hclean with ⟨hexc, _hsub, hdeg, hnointra, hregpair⟩
  set R : Finset (Fin L × Fin L) := reducedDigraph ε d P D
  have hcl_nonempty : (P.cl i).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 := cl_card P i
    rw [hemp, Finset.card_empty] at h0
    omega
  obtain ⟨x, hx⟩ := hcl_nonempty
  have hLm_le : (L : ℝ) * (m : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast card_mul_le_card_univ P
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hV_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  constructor
  · -- Out-degree bound for `i` in `R`
    let A : Finset (V × V) := G'.filter (fun a => a.1 = x)
    let A_exc : Finset (V × V) := A.filter (fun a => a.2 ∈ P.exc)
    let A_cl : Finset (V × V) := A.filter (fun a => a.2 ∉ P.exc)
    let T : Finset (Fin L) := Finset.univ.filter (fun j : Fin L => (i, j) ∈ R)
    have hA_split : A_exc.card + A_cl.card = A.card :=
      Finset.filter_card_add_filter_neg_card_eq_card (s := A) (p := fun a => a.2 ∈ P.exc)
    have hA_exc_le : A_exc.card ≤ P.exc.card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro a ha
        exact (Finset.mem_filter.mp ha).2
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 : a₁.1 = x := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).2
        have h2 : a₂.1 = x := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).2
        exact Prod.ext (h1.trans h2.symm) heq
    have hA_cl_le : A_cl.card ≤ T.card * m := by
      have hsub_bi : A_cl ⊆ T.biUnion (fun j => (P.cl j).image (fun y => (x, y))) := by
        intro a ha
        have haA : a ∈ A := (Finset.mem_filter.mp ha).1
        have ha_not_exc : a.2 ∉ P.exc := (Finset.mem_filter.mp ha).2
        have haG' : a ∈ G' := (Finset.mem_filter.mp haA).1
        have ha1 : a.1 = x := (Finset.mem_filter.mp haA).2
        obtain ⟨j, hj⟩ := mem_cl_of_not_mem_exc P ha_not_exc
        have hij : i ≠ j := by
          intro hEq
          subst hEq
          exact hnointra i a haG' (ha1 ▸ hx) hj
        have hp := hregpair i j hij a haG' (ha1 ▸ hx) hj
        have hijR : (i, j) ∈ R := by
          simp only [R, reducedDigraph, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hij, hp.1, hp.2⟩
        rw [Finset.mem_biUnion]
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hijR⟩, ?_⟩
        rw [Finset.mem_image]
        exact ⟨a.2, hj, Prod.ext ha1.symm rfl⟩
      calc
        A_cl.card ≤ (T.biUnion (fun j => (P.cl j).image (fun y => (x, y)))).card :=
          Finset.card_le_card hsub_bi
        _ ≤ ∑ j ∈ T, ((P.cl j).image (fun y => (x, y))).card := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ T, (P.cl j).card := Finset.sum_le_sum (fun j _ => Finset.card_image_le)
        _ = ∑ _j ∈ T, m := Finset.sum_congr rfl (fun j _ => cl_card P j)
        _ = T.card * m := by simp
    have hdeg_out := (hdeg x).1
    have hD_out : dOut D x = r := (hreg x).1
    have hA_eq : A.card = dOut G' x := rfl
    have hT_eq : T.card = dOut R i := (dOut_eq_filter_card R i).symm
    have hA_split_R : (A_exc.card : ℝ) + (A_cl.card : ℝ) = (dOut G' x : ℝ) := by
      exact_mod_cast (hA_split.trans hA_eq)
    have hA_exc_R : (A_exc.card : ℝ) ≤ (P.exc.card : ℝ) := by exact_mod_cast hA_exc_le
    have hA_cl_R : (A_cl.card : ℝ) ≤ (dOut R i : ℝ) * (m : ℝ) := by
      rw [← hT_eq]
      exact_mod_cast hA_cl_le
    rw [hD_out] at hdeg_out
    have hmul : (α / 2) * (L : ℝ) * (m : ℝ) ≤ (dOut R i : ℝ) * (m : ℝ) := by
      nlinarith
    nlinarith
  · -- In-degree bound for `i` in `R`
    let A : Finset (V × V) := G'.filter (fun a => a.2 = x)
    let A_exc : Finset (V × V) := A.filter (fun a => a.1 ∈ P.exc)
    let A_cl : Finset (V × V) := A.filter (fun a => a.1 ∉ P.exc)
    let T : Finset (Fin L) := Finset.univ.filter (fun j : Fin L => (j, i) ∈ R)
    have hA_split : A_exc.card + A_cl.card = A.card :=
      Finset.filter_card_add_filter_neg_card_eq_card (s := A) (p := fun a => a.1 ∈ P.exc)
    have hA_exc_le : A_exc.card ≤ P.exc.card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro a ha
        exact (Finset.mem_filter.mp ha).2
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 : a₁.2 = x := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).2
        have h2 : a₂.2 = x := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).2
        exact Prod.ext heq (h1.trans h2.symm)
    have hA_cl_le : A_cl.card ≤ T.card * m := by
      have hsub_bi : A_cl ⊆ T.biUnion (fun j => (P.cl j).image (fun y => (y, x))) := by
        intro a ha
        have haA : a ∈ A := (Finset.mem_filter.mp ha).1
        have ha_not_exc : a.1 ∉ P.exc := (Finset.mem_filter.mp ha).2
        have haG' : a ∈ G' := (Finset.mem_filter.mp haA).1
        have ha2 : a.2 = x := (Finset.mem_filter.mp haA).2
        obtain ⟨j, hj⟩ := mem_cl_of_not_mem_exc P ha_not_exc
        have hji : j ≠ i := by
          intro hEq
          subst hEq
          exact hnointra j a haG' hj (ha2 ▸ hx)
        have hp := hregpair j i hji a haG' hj (ha2 ▸ hx)
        have hjiR : (j, i) ∈ R := by
          simp only [R, reducedDigraph, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hji, hp.1, hp.2⟩
        rw [Finset.mem_biUnion]
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjiR⟩, ?_⟩
        rw [Finset.mem_image]
        exact ⟨a.1, hj, Prod.ext rfl ha2.symm⟩
      calc
        A_cl.card ≤ (T.biUnion (fun j => (P.cl j).image (fun y => (y, x)))).card :=
          Finset.card_le_card hsub_bi
        _ ≤ ∑ j ∈ T, ((P.cl j).image (fun y => (y, x))).card := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ T, (P.cl j).card := Finset.sum_le_sum (fun j _ => Finset.card_image_le)
        _ = ∑ _j ∈ T, m := Finset.sum_congr rfl (fun j _ => cl_card P j)
        _ = T.card * m := by simp
    have hdeg_in := (hdeg x).2
    have hD_in : dIn D x = r := (hreg x).2
    have hA_eq : A.card = dIn G' x := rfl
    have hT_eq : T.card = dIn R i := (dIn_eq_filter_card R i).symm
    have hA_split_R : (A_exc.card : ℝ) + (A_cl.card : ℝ) = (dIn G' x : ℝ) := by
      exact_mod_cast (hA_split.trans hA_eq)
    have hA_exc_R : (A_exc.card : ℝ) ≤ (P.exc.card : ℝ) := by exact_mod_cast hA_exc_le
    have hA_cl_R : (A_cl.card : ℝ) ≤ (dIn R i : ℝ) * (m : ℝ) := by
      rw [← hT_eq]
      exact_mod_cast hA_cl_le
    rw [hD_in] at hdeg_in
    have hmul : (α / 2) * (L : ℝ) * (m : ℝ) ≤ (dIn R i : ℝ) * (m : ℝ) := by
      nlinarith
    nlinarith

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.ReducedSemiDeg.Main
