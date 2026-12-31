import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux

/-!
# König–Hall 1-factorization of regular digraphs (KO §9)

Helper module for `EFL_HC_S9_BAL`: decomposes any `k`-regular (`1 ≤ k`) digraph `H`
with no arcs inside `V0` into `k` pairwise arc-disjoint 1-regular subdigraphs.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Balance

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation

variable {V : Type} [Fintype V] [DecidableEq V]

def outNbrs (H : Finset (V × V)) (u : V) : Finset V :=
  Finset.univ.filter (fun v => (u, v) ∈ H)

lemma card_filter_fst_mem (H : Finset (V × V)) (S : Finset V) :
    (H.filter (fun a => a.1 ∈ S)).card = ∑ u ∈ S, dOut H u := by
  have hEq : H.filter (fun a => a.1 ∈ S) = S.biUnion (fun u => H.filter (fun a => a.1 = u)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hH, hu⟩ => ⟨a.1, hu, hH, rfl⟩, fun ⟨u, hu, hH, hEq⟩ => ⟨hH, hEq ▸ hu⟩⟩
  rw [hEq, Finset.card_biUnion]
  · rfl
  · intro u₁ _ u₂ _ hne
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [Finset.mem_filter] at ha₁ ha₂
    exact hne (ha₁.2.symm.trans ha₂.2)

lemma card_filter_snd_mem (H : Finset (V × V)) (T : Finset V) :
    (H.filter (fun a => a.2 ∈ T)).card = ∑ v ∈ T, dIn H v := by
  have hEq : H.filter (fun a => a.2 ∈ T) = T.biUnion (fun v => H.filter (fun a => a.2 = v)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hH, hv⟩ => ⟨a.2, hv, hH, rfl⟩, fun ⟨v, hv, hH, hEq⟩ => ⟨hH, hEq ▸ hv⟩⟩
  rw [hEq, Finset.card_biUnion]
  · rfl
  · intro v₁ _ v₂ _ hne
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [Finset.mem_filter] at ha₁ ha₂
    exact hne (ha₁.2.symm.trans ha₂.2)

lemma exists_one_factor (H : Finset (V × V)) (k : ℕ) (hk : 1 ≤ k)
    (hreg : IsDigraphRegular H k) :
    ∃ M : Finset (V × V), M ⊆ H ∧ IsDigraphRegular M 1 ∧ IsDigraphRegular (H \ M) (k - 1) := by
  have hHall : ∀ S : Finset V, S.card ≤ (S.biUnion (outNbrs H)).card := by
    intro S
    set T := S.biUnion (outNbrs H)
    have h1 : S.card * k = (H.filter (fun a => a.1 ∈ S)).card := by
      rw [card_filter_fst_mem, Finset.sum_congr rfl (fun u _ => (hreg u).1),
        Finset.sum_const, smul_eq_mul]
    have h2 : (H.filter (fun a => a.1 ∈ S)).card ≤ (H.filter (fun a => a.2 ∈ T)).card := by
      refine Finset.card_le_card (fun a ha => ?_)
      simp only [Finset.mem_filter] at ha ⊢
      refine ⟨ha.1, Finset.mem_biUnion.2 ⟨a.1, ha.2, ?_⟩⟩
      simp only [outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ha.1
    have h3 : (H.filter (fun a => a.2 ∈ T)).card = T.card * k := by
      rw [card_filter_snd_mem, Finset.sum_congr rfl (fun v _ => (hreg v).2),
        Finset.sum_const, smul_eq_mul]
    exact Nat.le_of_mul_le_mul_right (by omega : S.card * k ≤ T.card * k) (by omega : 0 < k)
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (outNbrs H)).1 hHall
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  let M : Finset (V × V) := Finset.univ.image (fun u => (u, f u))
  have hM_sub : M ⊆ H := by
    intro a ha
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 ha
    have hu := hf_mem u
    simp only [outNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact hu
  have hM_reg : IsDigraphRegular M 1 := by
    intro v
    constructor
    · have hfilt : M.filter (fun a => a.1 = v) = {(v, f v)} := by
        ext a
        simp only [M, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨u, rfl⟩, rfl⟩; rfl
        · rintro rfl; exact ⟨⟨v, rfl⟩, rfl⟩
      rw [dOut, hfilt, Finset.card_singleton]
    · obtain ⟨u, hu⟩ := hf_bij.2 v
      have hfilt : M.filter (fun a => a.2 = v) = {(u, v)} := by
        ext a
        simp only [M, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨w, rfl⟩, hfw⟩
          have hw : w = u := hf_inj (hfw.trans hu.symm)
          subst hw; exact Prod.ext rfl hu
        · rintro rfl
          exact ⟨⟨u, Prod.ext rfl hu⟩, rfl⟩
      rw [dIn, hfilt, Finset.card_singleton]
  have hDiff_reg : IsDigraphRegular (H \ M) (k - 1) := by
    intro v
    constructor
    · have hfilt : (H \ M).filter (fun a => a.1 = v) =
          H.filter (fun a => a.1 = v) \ M.filter (fun a => a.1 = v) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
      have hsub : M.filter (fun a => a.1 = v) ⊆ H.filter (fun a => a.1 = v) :=
        Finset.filter_subset_filter _ hM_sub
      rw [dOut, hfilt, Finset.card_sdiff hsub]
      exact congrArg₂ (· - ·) (hreg v).1 (hM_reg v).1
    · have hfilt : (H \ M).filter (fun a => a.2 = v) =
          H.filter (fun a => a.2 = v) \ M.filter (fun a => a.2 = v) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
      have hsub : M.filter (fun a => a.2 = v) ⊆ H.filter (fun a => a.2 = v) :=
        Finset.filter_subset_filter _ hM_sub
      rw [dIn, hfilt, Finset.card_sdiff hsub]
      exact congrArg₂ (· - ·) (hreg v).2 (hM_reg v).2
  exact ⟨M, hM_sub, hM_reg, hDiff_reg⟩

lemma one_factorize_aux (V0 : Finset V) :
    ∀ (k : ℕ) (H : Finset (V × V)),
      1 ≤ k →
      IsDigraphRegular H k →
      (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) →
      ∃ F : Fin k → Finset (V × V),
        (∀ i j : Fin k, i ≠ j → Disjoint (F i) (F j)) ∧
        Finset.univ.biUnion F = H ∧
        (∀ i : Fin k, IsDigraphRegular (F i) 1 ∧
          (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ F i)) := by
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ k ih =>
    intro H _ hreg hnoV0
    cases k with
    | zero =>
      refine ⟨fun _ => H, ?_, ?_, ?_⟩
      · intro i j hne; exact (hne (Fin.ext (by omega))).elim
      · ext a; simp
      · intro _; exact ⟨hreg, hnoV0⟩
    | succ k' =>
      obtain ⟨M, hM_sub, hM_reg, hDiff_reg⟩ := exists_one_factor H (k' + 2) (by omega) hreg
      have hDiff_noV0 : ∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H \ M :=
        fun u v hu hv hmem => hnoV0 u v hu hv (Finset.mem_sdiff.1 hmem).1
      obtain ⟨F', hF'_disj, hF'_union, hF'_prop⟩ := ih (H \ M) (by omega) hDiff_reg hDiff_noV0
      let F : Fin (k' + 2) → Finset (V × V) := Fin.cases M F'
      refine ⟨F, ?_, ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · intro hne; exact (hne rfl).elim
        · intro j' _
          have hsub : F' j' ⊆ H \ M := by
            rw [← hF'_union]
            exact Finset.subset_biUnion_of_mem F' (Finset.mem_univ j')
          exact Disjoint.mono_right hsub disjoint_sdiff_self_right
        · intro i' _
          have hsub : F' i' ⊆ H \ M := by
            rw [← hF'_union]
            exact Finset.subset_biUnion_of_mem F' (Finset.mem_univ i')
          exact Disjoint.mono_left hsub disjoint_sdiff_self_left
        · intro j' i' hne
          exact hF'_disj i' j' (fun h => hne (congrArg Fin.succ h))
      · ext a
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        rw [Fin.exists_fin_succ]
        simp only [F, Fin.cases_zero, Fin.cases_succ]
        have hmem_F' : (∃ j : Fin (k' + 1), a ∈ F' j) ↔ a ∈ H \ M := by
          rw [← hF'_union]
          simp
        rw [hmem_F', Finset.mem_sdiff]
        constructor
        · rintro (haM | ⟨haH, _⟩)
          · exact hM_sub haM
          · exact haH
        · intro haH
          by_cases haM : a ∈ M
          · exact Or.inl haM
          · exact Or.inr ⟨haH, haM⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact ⟨hM_reg, fun u v hu hv hmem => hnoV0 u v hu hv (hM_sub hmem)⟩
        · intro i'; exact hF'_prop i'

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Balance
