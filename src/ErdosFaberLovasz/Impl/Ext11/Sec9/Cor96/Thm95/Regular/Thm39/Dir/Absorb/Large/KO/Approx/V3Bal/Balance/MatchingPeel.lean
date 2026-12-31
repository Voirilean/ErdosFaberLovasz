import Mathlib

/-!
# Greedy Matching Peeling in Dense Bipartite Digraphs

Given a bipartite edge set `E ⊆ A × B` with `|A| = |B| = n`, any inclusion-maximal
matching `M ⊆ E` satisfies `|E| ≤ |M| * (2 * n)`. Repeatedly peeling matchings
extracts `q` edges with maximum out- and in-degree at most `q / s + 1` whenever
`q + s * (2 * n) ≤ |E|`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Balance.MatchingPeel

open scoped BigOperators

section Peeling

variable {V : Type*} [DecidableEq V]

/-- A matching: every vertex has out-degree at most `1` and in-degree at most `1`. -/
def IsMatching (M : Finset (V × V)) : Prop :=
  (∀ x : V, (M.filter (fun a => a.1 = x)).card ≤ 1) ∧
  (∀ y : V, (M.filter (fun a => a.2 = y)).card ≤ 1)

private lemma isMatching_empty : IsMatching (∅ : Finset (V × V)) := by
  exact ⟨fun _ => by simp, fun _ => by simp⟩

private lemma isMatching_subset {M' M : Finset (V × V)} (hsub : M' ⊆ M) (hM : IsMatching M) :
    IsMatching M' := by
  refine ⟨fun x => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hM.1 x),
          fun y => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hM.2 y)⟩

private lemma isMatching_insert {M : Finset (V × V)} {e : V × V}
    (hM : IsMatching M)
    (h1 : ∀ a ∈ M, a.1 ≠ e.1)
    (h2 : ∀ a ∈ M, a.2 ≠ e.2) :
    IsMatching (insert e M) := by
  have heM : e ∉ M := fun h => h1 e h rfl
  constructor
  · intro x
    by_cases hx : e.1 = x
    · have hfilt : (insert e M).filter (fun a => a.1 = x) = {e} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | haM, hax⟩
          · rfl
          · exact (h1 a haM (hax.trans hx.symm)).elim
        · rintro rfl; exact ⟨Or.inl rfl, hx⟩
      rw [hfilt]; simp
    · have hfilt : (insert e M).filter (fun a => a.1 = x) = M.filter (fun a => a.1 = x) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | haM, hax⟩
          · exact (hx hax).elim
          · exact ⟨haM, hax⟩
        · rintro ⟨haM, hax⟩; exact ⟨Or.inr haM, hax⟩
      rw [hfilt]; exact hM.1 x
  · intro y
    by_cases hy : e.2 = y
    · have hfilt : (insert e M).filter (fun a => a.2 = y) = {e} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | haM, hay⟩
          · rfl
          · exact (h2 a haM (hay.trans hy.symm)).elim
        · rintro rfl; exact ⟨Or.inl rfl, hy⟩
      rw [hfilt]; simp
    · have hfilt : (insert e M).filter (fun a => a.2 = y) = M.filter (fun a => a.2 = y) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | haM, hay⟩
          · exact (hy hay).elim
          · exact ⟨haM, hay⟩
        · rintro ⟨haM, hay⟩; exact ⟨Or.inr haM, hay⟩
      rw [hfilt]; exact hM.2 y

/-- Every bipartite edge set `E ⊆ A × B` (`|A| = |B| = n`) contains a matching `M ⊆ E`
with `E.card ≤ M.card * (2 * n)`. -/
theorem exists_large_matching {A B : Finset V} {n : ℕ}
    (hA : A.card = n) (hB : B.card = n)
    (E : Finset (V × V)) (hE : ∀ a ∈ E, a.1 ∈ A ∧ a.2 ∈ B) :
    ∃ M : Finset (V × V), M ⊆ E ∧ IsMatching M ∧ E.card ≤ M.card * (2 * n) := by
  classical
  let matchings : Finset (Finset (V × V)) := E.powerset.filter IsMatching
  have hne : matchings.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset E, isMatching_empty⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image matchings Finset.card hne
  have hM_sub : M ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hM_mem).1
  have hM_is : IsMatching M := (Finset.mem_filter.mp hM_mem).2
  -- Every e ∈ E shares an endpoint with some a ∈ M
  have hcov : E ⊆ M.biUnion (fun a => E.filter (fun e => e.1 = a.1 ∨ e.2 = a.2)) := by
    intro e he
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and] at hnot
    have h1 : ∀ a ∈ M, a.1 ≠ e.1 := fun a ha h => hnot a ha he (Or.inl h.symm)
    have h2 : ∀ a ∈ M, a.2 ≠ e.2 := fun a ha h => hnot a ha he (Or.inr h.symm)
    have heM : e ∉ M := fun h => h1 e h rfl
    have hins_mem : insert e M ∈ matchings := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset he hM_sub), ?_⟩
      exact isMatching_insert hM_is h1 h2
    have hle := hM_max (insert e M) hins_mem
    rw [Finset.card_insert_of_not_mem heM] at hle
    omega
  -- Each a ∈ M covers at most 2 * n edges of E
  have hdeg_le : ∀ a ∈ M, (E.filter (fun e => e.1 = a.1 ∨ e.2 = a.2)).card ≤ 2 * n := by
    intro a _
    have hsub1 : E.filter (fun e => e.1 = a.1) ⊆ ({a.1} : Finset V) ×ˢ B := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, he1⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr he1, (hE e heE).2⟩
    have hsub2 : E.filter (fun e => e.2 = a.2) ⊆ A ×ˢ ({a.2} : Finset V) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, he2⟩
      exact Finset.mem_product.mpr ⟨(hE e heE).1, Finset.mem_singleton.mpr he2⟩
    have h1 : (E.filter (fun e => e.1 = a.1)).card ≤ n := by
      calc (E.filter (fun e => e.1 = a.1)).card
          ≤ (({a.1} : Finset V) ×ˢ B).card := Finset.card_le_card hsub1
        _ = 1 * B.card := by simp [Finset.card_product]
        _ = n := by simp [hB]
    have h2 : (E.filter (fun e => e.2 = a.2)).card ≤ n := by
      calc (E.filter (fun e => e.2 = a.2)).card
          ≤ (A ×ˢ ({a.2} : Finset V)).card := Finset.card_le_card hsub2
        _ = A.card * 1 := by simp [Finset.card_product]
        _ = n := by simp [hA]
    have hunion : E.filter (fun e => e.1 = a.1 ∨ e.2 = a.2) =
        E.filter (fun e => e.1 = a.1) ∪ E.filter (fun e => e.2 = a.2) := by
      ext e; simp [and_or_left]
    rw [hunion]
    have := Finset.card_union_le (E.filter (fun e => e.1 = a.1)) (E.filter (fun e => e.2 = a.2))
    omega
  refine ⟨M, hM_sub, hM_is, ?_⟩
  calc E.card
      ≤ (M.biUnion (fun a => E.filter (fun e => e.1 = a.1 ∨ e.2 = a.2))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ a ∈ M, (E.filter (fun e => e.1 = a.1 ∨ e.2 = a.2)).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ M, (2 * n) := Finset.sum_le_sum hdeg_le
    _ = M.card * (2 * n) := by simp

/-- Repeatedly peel matchings from `E ⊆ A × B` (`|A| = |B| = n`) to extract exactly `q` edges
with max out-degree and max in-degree at most `q / s + 1`, whenever `q + s * (2 * n) ≤ E.card`. -/
theorem peel_bounded_degree {A B : Finset V} {n : ℕ}
    (hA : A.card = n) (hB : B.card = n) (hn : 0 < n)
    (s : ℕ) (hs : 0 < s) :
    ∀ (q : ℕ) (E : Finset (V × V)),
      (∀ a ∈ E, a.1 ∈ A ∧ a.2 ∈ B) →
      q + s * (2 * n) ≤ E.card →
      ∃ F : Finset (V × V),
        F ⊆ E ∧ F.card = q ∧
        (∀ x : V, (F.filter (fun a => a.1 = x)).card ≤ q / s + 1) ∧
        (∀ y : V, (F.filter (fun a => a.2 = y)).card ≤ q / s + 1) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro E hE hcard
    by_cases hq0 : q = 0
    · subst hq0
      exact ⟨∅, Finset.empty_subset E, rfl, fun _ => by simp, fun _ => by simp⟩
    obtain ⟨M, hM_sub, hM_is, hM_card⟩ := exists_large_matching hA hB E hE
    have hM_ge_s : s ≤ M.card := by
      have h1 : s * (2 * n) ≤ M.card * (2 * n) := le_trans (by omega) hM_card
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
    by_cases hq_le : q ≤ M.card
    · obtain ⟨F, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq hq_le
      have hF_is : IsMatching F := isMatching_subset hF_sub hM_is
      refine ⟨F, Finset.Subset.trans hF_sub hM_sub, hF_card, ?_, ?_⟩
      · intro x; exact le_trans (hF_is.1 x) (Nat.le_add_left 1 _)
      · intro y; exact le_trans (hF_is.2 y) (Nat.le_add_left 1 _)
    · push_neg at hq_le
      have hq'_lt : q - M.card < q := Nat.sub_lt (Nat.pos_of_ne_zero hq0) (lt_of_lt_of_le hs hM_ge_s)
      have hE'_sub : ∀ a ∈ E \ M, a.1 ∈ A ∧ a.2 ∈ B := fun a ha => hE a (Finset.mem_sdiff.mp ha).1
      have hE'_card : (q - M.card) + s * (2 * n) ≤ (E \ M).card := by
        rw [Finset.card_sdiff hM_sub]
        omega
      obtain ⟨F', hF'_sub, hF'_card, hF'_out, hF'_in⟩ := ih (q - M.card) hq'_lt (E \ M) hE'_sub hE'_card
      have hdisj : Disjoint M F' :=
        Finset.disjoint_of_subset_right hF'_sub Finset.disjoint_sdiff
      have hdiv_step : (q - M.card) / s + 1 ≤ q / s := by
        have hle1 : q - M.card ≤ q - s := Nat.sub_le_sub_left hM_ge_s q
        have hle2 : (q - M.card) / s ≤ (q - s) / s := Nat.div_le_div_right hle1
        have hsub : (q - s) / s + 1 = q / s := by
          have hs_le_q : s ≤ q := le_of_lt (lt_of_le_of_lt hM_ge_s hq_le)
          have hq_eq : q = (q - s) + s := (Nat.sub_add_cancel hs_le_q).symm
          conv_rhs => rw [hq_eq]
          rw [Nat.add_div_right _ hs]
        omega
      refine ⟨M ∪ F', Finset.union_subset hM_sub (Finset.Subset.trans hF'_sub Finset.sdiff_subset), ?_, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hF'_card]
        omega
      · intro x
        rw [Finset.filter_union, Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter hdisj)]
        have h1 := hM_is.1 x
        have h2 := hF'_out x
        omega
      · intro y
        rw [Finset.filter_union, Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter hdisj)]
        have h1 := hM_is.2 y
        have h2 := hF'_in y
        omega

end Peeling

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Balance.MatchingPeel
