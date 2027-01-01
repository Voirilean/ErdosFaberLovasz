import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.EvenRed.Helpers

/-!
# Greedy decomposition of a loopless multigraph into bounded-size matchings
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.EvenRed

open scoped BigOperators
open ErdosFaberLovasz.Specs.Ext11Framework

lemma decompose_multigraph_into_matchings {V : Type} [Fintype V] [DecidableEq V]
    (A : Multiset (Finset V)) (hA2 : ∀ e ∈ A, e.card = 2)
    (D m t : ℕ) (hm : 1 ≤ m)
    (hdeg : ∀ v : V, multiDeg A v ≤ D)
    (ht : 2 * D + A.card / m + 1 ≤ t) :
    ∃ M : Fin t → Finset (Finset V),
      (∀ i, ∀ e ∈ M i, e.card = 2) ∧
      (∀ i, IsMatching (M i)) ∧
      (∀ i, (M i).card ≤ m) ∧
      (∑ i : Fin t, (M i).val) = A := by
  induction A using Multiset.induction_on with
  | empty =>
      refine ⟨fun _ => ∅, by simp, fun _ e he => absurd he (Finset.not_mem_empty _),
        by simp, by simp⟩
  | cons e A ih =>
      have he2 : e.card = 2 := hA2 e (Multiset.mem_cons_self e A)
      have hA2' : ∀ f ∈ A, f.card = 2 := fun f hf => hA2 f (Multiset.mem_cons_of_mem hf)
      have hdeg' : ∀ v : V, multiDeg A v ≤ D := by
        intro v
        have hle : multiDeg A v ≤ multiDeg (e ::ₘ A) v := by
          unfold multiDeg
          by_cases hv : v ∈ e
          · rw [Multiset.filter_cons_of_pos A hv]; simp
          · rw [Multiset.filter_cons_of_neg A hv]
        exact le_trans hle (hdeg v)
      have ht' : 2 * D + A.card / m + 1 ≤ t := by
        have hdiv : A.card / m ≤ (e ::ₘ A).card / m :=
          Nat.div_le_div_right (by rw [Multiset.card_cons]; omega)
        omega
      obtain ⟨M, hM2, hMmatch, hMcard, hMsum⟩ := ih hA2' hdeg' ht'
      rcases Finset.card_eq_two.mp he2 with ⟨u, v, huv, rfl⟩
      let Bu : Finset (Fin t) := Finset.univ.filter (fun i => u ∈ vertsOf (M i))
      let Bv : Finset (Fin t) := Finset.univ.filter (fun i => v ∈ vertsOf (M i))
      let Bfull : Finset (Fin t) := Finset.univ.filter (fun i => m ≤ (M i).card)
      have hBu : Bu.card ≤ D := by
        have h1 : Bu.card ≤ ∑ i : Fin t, multiDeg (M i).val u := by
          calc Bu.card = ∑ _i ∈ Bu, 1 := by simp
            _ ≤ ∑ i ∈ Bu, multiDeg (M i).val u := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hu : u ∈ vertsOf (M i) := (Finset.mem_filter.mp hi).2
                rw [multiDeg_val_eq_finsetDeg, finsetDeg_matching_eq_ite (hMmatch i) u]
                simp [hu]
            _ ≤ ∑ i : Fin t, multiDeg (M i).val u := Finset.sum_le_sum_of_subset (Finset.subset_univ Bu)
        rw [← multiDeg_sum, hMsum] at h1
        exact le_trans h1 (hdeg' u)
      have hBv : Bv.card ≤ D := by
        have h1 : Bv.card ≤ ∑ i : Fin t, multiDeg (M i).val v := by
          calc Bv.card = ∑ _i ∈ Bv, 1 := by simp
            _ ≤ ∑ i ∈ Bv, multiDeg (M i).val v := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hv : v ∈ vertsOf (M i) := (Finset.mem_filter.mp hi).2
                rw [multiDeg_val_eq_finsetDeg, finsetDeg_matching_eq_ite (hMmatch i) v]
                simp [hv]
            _ ≤ ∑ i : Fin t, multiDeg (M i).val v := Finset.sum_le_sum_of_subset (Finset.subset_univ Bv)
        rw [← multiDeg_sum, hMsum] at h1
        exact le_trans h1 (hdeg' v)
      have hBfull : Bfull.card ≤ A.card / m := by
        have hmul : m * Bfull.card ≤ A.card := by
          calc m * Bfull.card = ∑ _i ∈ Bfull, m := by simp [Nat.mul_comm]
            _ ≤ ∑ i ∈ Bfull, (M i).card := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
            _ ≤ ∑ i : Fin t, (M i).card := Finset.sum_le_sum_of_subset (Finset.subset_univ Bfull)
            _ = (∑ i : Fin t, (M i).val).card := by simp [Multiset.card_sum]
            _ = A.card := by rw [hMsum]
        exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by simpa [Nat.mul_comm] using hmul)
      have hbad_lt : (Bu ∪ Bv ∪ Bfull).card < (Finset.univ : Finset (Fin t)).card := by
        have hunion : (Bu ∪ Bv ∪ Bfull).card ≤ Bu.card + Bv.card + Bfull.card :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have hcard_univ : (Finset.univ : Finset (Fin t)).card = t := by simp
        omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff (Finset.subset_univ _)]; omega :
        0 < ((Finset.univ : Finset (Fin t)) \ (Bu ∪ Bv ∪ Bfull)).card)
      have hi₀_not : i₀ ∉ Bu ∪ Bv ∪ Bfull := (Finset.mem_sdiff.mp hi₀).2
      have hu_not : u ∉ vertsOf (M i₀) := fun hu =>
        hi₀_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)))
      have hv_not : v ∉ vertsOf (M i₀) := fun hv =>
        hi₀_not (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)))
      have hlt_m : (M i₀).card < m := by
        by_contra hge
        exact hi₀_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
      have he_not_mem : ({u, v} : Finset V) ∉ M i₀ := fun hmem =>
        hu_not (Finset.mem_biUnion.mpr ⟨{u, v}, hmem, by simp⟩)
      let M' : Fin t → Finset (Finset V) := Function.update M i₀ (insert ({u, v} : Finset V) (M i₀))
      refine ⟨M', ?_, ?_, ?_, ?_⟩
      · intro i f hf
        by_cases hi : i = i₀
        · subst hi; simp only [M', Function.update_self, Finset.mem_insert] at hf
          rcases hf with rfl | hf'
          · exact Finset.card_pair huv
          · exact hM2 i f hf'
        · simp only [M', Function.update_of_ne hi] at hf; exact hM2 i f hf
      · intro i
        by_cases hi : i = i₀
        · subst hi; simp only [M', Function.update_self]
          intro f hf g hg hfg
          rcases Finset.mem_insert.mp hf with rfl | hf' <;>
          rcases Finset.mem_insert.mp hg with rfl | hg'
          · exact absurd rfl hfg
          · rw [Finset.disjoint_left]; intro x hx hxg
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hu_not (Finset.mem_biUnion.mpr ⟨g, hg', hxg⟩)
            · rw [Finset.mem_singleton] at hx'; subst hx'
              exact hv_not (Finset.mem_biUnion.mpr ⟨g, hg', hxg⟩)
          · rw [Finset.disjoint_right]; intro x hx hxf
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hu_not (Finset.mem_biUnion.mpr ⟨f, hf', hxf⟩)
            · rw [Finset.mem_singleton] at hx'; subst hx'
              exact hv_not (Finset.mem_biUnion.mpr ⟨f, hf', hxf⟩)
          · exact hMmatch i f hf' g hg' hfg
        · simp only [M', Function.update_of_ne hi]; exact hMmatch i
      · intro i
        by_cases hi : i = i₀
        · subst hi; simp only [M', Function.update_self, Finset.card_insert_of_not_mem he_not_mem]; omega
        · simp only [M', Function.update_of_ne hi]; exact hMcard i
      · have hsplit1 : ∑ i : Fin t, (M' i).val =
            (M' i₀).val + ∑ i ∈ Finset.univ.erase i₀, (M' i).val :=
          (Finset.add_sum_erase Finset.univ (fun i => (M' i).val) (Finset.mem_univ i₀)).symm
        have hsplit2 : ∑ i : Fin t, (M i).val =
            (M i₀).val + ∑ i ∈ Finset.univ.erase i₀, (M i).val :=
          (Finset.add_sum_erase Finset.univ (fun i => (M i).val) (Finset.mem_univ i₀)).symm
        have hrest : ∑ i ∈ Finset.univ.erase i₀, (M' i).val =
            ∑ i ∈ Finset.univ.erase i₀, (M i).val :=
          Finset.sum_congr rfl fun i hi => by simp [M', Function.update_of_ne (Finset.mem_erase.mp hi).1]
        have hupd : (M' i₀).val = ({u, v} : Finset V) ::ₘ (M i₀).val := by
          simp only [M', Function.update_self]; exact Finset.insert_val_of_not_mem he_not_mem
        rw [hsplit1, hupd, hrest, Multiset.cons_add, ← hsplit2, hMsum]

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.EvenRed
