import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.PerfectMatching

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework

private lemma card_nbrs_eq_finsetDeg {V : Type} [Fintype V] [DecidableEq V]
    {G : Finset (Finset V)} (hG2 : ∀ e ∈ G, e.card = 2) (v : V) :
    (nbrs G v).card = finsetDeg G v := by
  unfold finsetDeg
  refine Finset.card_bij (fun u _ => ({v, u} : Finset V)) ?_ ?_ ?_
  · intro u hu
    simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Finset.mem_filter.mpr ⟨hu.2, Finset.mem_insert_self v _⟩
  · intro u₁ hu₁ u₂ hu₂ hEq
    dsimp only at hEq
    simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    have hmem : u₁ ∈ ({v, u₂} : Finset V) := by rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left hu₁.1
  · intro e he
    simp only [Finset.mem_filter] at he
    have hcard : (e.erase v).card = 1 := by
      rw [Finset.card_erase_of_mem he.2, hG2 e he.1]
    rcases Finset.card_eq_one.mp hcard with ⟨u, hu⟩
    have hu_erase : u ∈ e.erase v := by rw [hu]; exact Finset.mem_singleton_self u
    have huv : u ≠ v := (Finset.mem_erase.mp hu_erase).1
    have hu_mem : u ∈ e := (Finset.mem_erase.mp hu_erase).2
    have heq : ({v, u} : Finset V) = e := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact he.2
        · exact hu_mem
      · intro hx
        by_cases hxv : x = v
        · exact Or.inl hxv
        · right
          have : x ∈ e.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
          rw [hu, Finset.mem_singleton] at this
          exact this
    refine ⟨u, ?_, heq⟩
    simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨huv, heq.symm ▸ he.1⟩

private lemma exists_unique_partner {V : Type} [DecidableEq V]
    {M : Finset (Finset V)} (hM2 : ∀ e ∈ M, e.card = 2) (hM : IsMatching M)
    {v : V} (hv : v ∈ vertsOf M) :
    ∃ w : V, w ≠ v ∧ ({v, w} : Finset V) ∈ M ∧
      ∀ w' : V, ({v, w'} : Finset V) ∈ M → w' = w := by
  rcases Finset.mem_biUnion.mp hv with ⟨e, heM, hve⟩
  simp only [id_eq] at hve
  have hcard : (e.erase v).card = 1 := by
    rw [Finset.card_erase_of_mem hve, hM2 e heM]
  rcases Finset.card_eq_one.mp hcard with ⟨w, hw⟩
  have hw_erase : w ∈ e.erase v := by rw [hw]; exact Finset.mem_singleton_self w
  have hwv : w ≠ v := (Finset.mem_erase.mp hw_erase).1
  have hw_mem : w ∈ e := (Finset.mem_erase.mp hw_erase).2
  have heq : ({v, w} : Finset V) = e := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact hve
      · exact hw_mem
    · intro hx
      by_cases hxv : x = v
      · exact Or.inl hxv
      · right
        have : x ∈ e.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
        rw [hw, Finset.mem_singleton] at this
        exact this
  refine ⟨w, hwv, heq.symm ▸ heM, ?_⟩
  intro w' hw'
  have hEq : ({v, w'} : Finset V) = {v, w} := by
    by_contra hne
    have hdisj := hM _ hw' _ (heq.symm ▸ heM) hne
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v _) (Finset.mem_insert_self v _)
  have hcard' : ({v, w'} : Finset V).card = 2 := hM2 _ hw'
  have hw'v : w' ≠ v := by
    intro h; subst h; simp at hcard'
  have hmem : w' ∈ ({v, w} : Finset V) := by rw [← hEq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem.resolve_left hw'v

private lemma card_vertsOf_matching {V : Type} [DecidableEq V]
    {M : Finset (Finset V)} (hM2 : ∀ e ∈ M, e.card = 2) (hM : IsMatching M) :
    (vertsOf M).card = 2 * M.card := by
  unfold vertsOf
  have hbi : (M.biUnion id).card = ∑ e ∈ M, (id e).card :=
    Finset.card_biUnion (fun e he f hf hne => hM e he f hf hne)
  rw [hbi]
  calc ∑ e ∈ M, (id e).card = ∑ _e ∈ M, 2 := Finset.sum_congr rfl (fun e he => hM2 e he)
    _ = M.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 * M.card := Nat.mul_comm _ _

private lemma finsetDeg_eq_one_of_perfect_matching {V : Type} [Fintype V] [DecidableEq V]
    {M : Finset (Finset V)} (hM2 : ∀ e ∈ M, e.card = 2) (hM : IsMatching M)
    (hcov : vertsOf M = Finset.univ) (v : V) :
    finsetDeg M v = 1 := by
  have hv : v ∈ vertsOf M := by rw [hcov]; exact Finset.mem_univ v
  rcases exists_unique_partner hM2 hM hv with ⟨w, _, hvwM, _⟩
  unfold finsetDeg
  have hfilt : M.filter (fun e => v ∈ e) = {{v, w}} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨heM, hve⟩
      by_contra hne
      have hdisj := hM e heM {v, w} hvwM hne
      exact Finset.disjoint_left.mp hdisj hve (Finset.mem_insert_self v _)
    · rintro rfl
      exact ⟨hvwM, Finset.mem_insert_self v _⟩
  rw [hfilt, Finset.card_singleton]

private lemma card_crossEdges_inter_matching_le {V : Type} [DecidableEq V]
    {G M : Finset (Finset V)} (hM : IsMatching M) (A' B' : Finset V) :
    (crossEdges G A' B' ∩ M).card ≤ A'.card := by
  classical
  by_cases hne : (crossEdges G A' B' ∩ M).Nonempty
  · have hmem : ∀ e : {e // e ∈ crossEdges G A' B' ∩ M}, ∃ a ∈ A', a ∈ e.1 := by
      intro e
      have he := (Finset.mem_inter.mp e.2).1
      simp only [crossEdges, Finset.mem_filter] at he
      rcases he.2.1 with ⟨a, ha⟩
      rw [Finset.mem_inter] at ha
      exact ⟨a, ha.2, ha.1⟩
    rcases hne with ⟨e0, he0⟩
    let dflt : V := Classical.choose (hmem ⟨e0, he0⟩)
    refine Finset.card_le_card_of_injOn
      (fun e => if h : e ∈ crossEdges G A' B' ∩ M then Classical.choose (hmem ⟨e, h⟩) else dflt)
      ?_ ?_
    · intro e he
      simp only [dif_pos he]
      exact (Classical.choose_spec (hmem ⟨e, he⟩)).1
    · intro e₁ he₁ e₂ he₂ hEq
      rw [Finset.mem_coe] at he₁ he₂
      have hEq' : Classical.choose (hmem ⟨e₁, he₁⟩) = Classical.choose (hmem ⟨e₂, he₂⟩) := by
        simpa only [dif_pos he₁, dif_pos he₂] using hEq
      have ha₁ := (Classical.choose_spec (hmem ⟨e₁, he₁⟩)).2
      have ha₂ := (Classical.choose_spec (hmem ⟨e₂, he₂⟩)).2
      by_contra hne'
      have hdisj := hM e₁ (Finset.mem_inter.mp he₁).2 e₂ (Finset.mem_inter.mp he₂).2 hne'
      exact Finset.disjoint_left.mp hdisj ha₁ (hEq' ▸ ha₂)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Every sufficiently large even-order lower-`(p, ε)`-regular graph with linear minimum
degree contains a perfect matching. -/
theorem perfect_matching_lower_regular :
    ∀ p α : ℝ, 0 < p → p < 1 → 0 < α → α < 1 →
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ c0 →
    ∃ n0 : ℕ, 4 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n → Even n →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) →
      IsLowerRegular p ε G →
      (∀ v : V, α * (n : ℝ) ≤ (finsetDeg G v : ℝ)) →
      ∃ M : Finset (Finset V), M ⊆ G ∧ IsMatching M ∧ ∀ v : V, finsetDeg M v = 1 := by
  classical
  intro p α hp0 hp1 hα0 hα1
  set c0 : ℝ := min (p / 2) (α / 8)
  have hc0_pos : 0 < c0 := by positivity
  have hc0_le1 : c0 ≤ 1 := le_trans (min_le_left _ _) (by linarith)
  refine ⟨c0, hc0_pos, hc0_le1, ?_⟩
  intro ε hε0 hεc0
  have hεp2 : ε ≤ p / 2 := le_trans hεc0 (min_le_left _ _)
  have hεα8 : ε ≤ α / 8 := le_trans hεc0 (min_le_right _ _)
  set n0 : ℕ := max (Nat.ceil (32 / (p * α))) (max (Nat.ceil (8 / α)) 4)
  refine ⟨n0, by omega, ?_⟩
  intro n hn heven V _ _ hnV G hG2 hLR hdeg
  have hn_32 : (32 : ℝ) / (p * α) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (32 / (p * α)) ≤ n := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hn_8α : (8 : ℝ) / α ≤ (n : ℝ) := by
    have h1 : Nat.ceil (8 / α) ≤ n := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have h32 : (32 : ℝ) ≤ (n : ℝ) * (p * α) := (div_le_iff₀ (mul_pos hp0 hα0)).mp hn_32
  have h8α : (8 : ℝ) ≤ (n : ℝ) * α := (div_le_iff₀ hα0).mp hn_8α
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
    linarith
  let Matchings : Finset (Finset (Finset V)) := G.powerset.filter IsMatching
  have hempty : (∅ : Finset (Finset V)) ∈ Matchings := by
    simp [Matchings, IsMatching]
  rcases Finset.exists_max_image Matchings Finset.card ⟨∅, hempty⟩ with ⟨M, hMM, hMmax⟩
  have hMG : M ⊆ G := Finset.mem_powerset.mp (Finset.mem_filter.mp hMM).1
  have hMmatch : IsMatching M := (Finset.mem_filter.mp hMM).2
  have hM2 : ∀ e ∈ M, e.card = 2 := fun e he => hG2 e (hMG he)
  suffices hcov : vertsOf M = Finset.univ by
    exact ⟨M, hMG, hMmatch, finsetDeg_eq_one_of_perfect_matching hM2 hMmatch hcov⟩
  by_contra hne_cov
  have huncov_card : (Finset.univ \ vertsOf M).card = n - 2 * M.card := by
    rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, hnV,
      card_vertsOf_matching hM2 hMmatch]
  have huncov_ne : (Finset.univ \ vertsOf M).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hne_cov (Finset.eq_univ_iff_forall.mpr (fun x => hsub (Finset.mem_univ x)))
  have huncov_pos : 0 < (Finset.univ \ vertsOf M).card := Finset.card_pos.mpr huncov_ne
  have huncov_gt1 : 1 < (Finset.univ \ vertsOf M).card := by
    rcases heven with ⟨k, hk⟩
    omega
  rcases Finset.one_lt_card.mp huncov_gt1 with ⟨u, hu, v, hv, huv⟩
  have huM : u ∉ vertsOf M := (Finset.mem_sdiff.mp hu).2
  have hvM : v ∉ vertsOf M := (Finset.mem_sdiff.mp hv).2
  have hnbr_sub : ∀ z : V, z ∉ vertsOf M → nbrs G z ⊆ vertsOf M := by
    intro z hz w hw
    by_contra hwM
    simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    let M' : Finset (Finset V) := insert {z, w} M
    have hnotmem : ({z, w} : Finset V) ∉ M := by
      intro hmem
      exact hz (Finset.mem_biUnion.mpr ⟨{z, w}, hmem, Finset.mem_insert_self z _⟩)
    have hM'G : M' ⊆ G := Finset.insert_subset_iff.mpr ⟨hw.2, hMG⟩
    have hM'match : IsMatching M' := by
      intro e₁ he₁ e₂ he₂ hne
      simp only [M', Finset.mem_insert] at he₁ he₂
      rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
      · exact absurd rfl hne
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with rfl | rfl
        · exact hz (Finset.mem_biUnion.mpr ⟨e₂, he₂, hx2⟩)
        · exact hwM (Finset.mem_biUnion.mpr ⟨e₂, he₂, hx2⟩)
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
        rcases hx2 with rfl | rfl
        · exact hz (Finset.mem_biUnion.mpr ⟨e₁, he₁, hx1⟩)
        · exact hwM (Finset.mem_biUnion.mpr ⟨e₁, he₁, hx1⟩)
      · exact hMmatch e₁ he₁ e₂ he₂ hne
    have hM'in : M' ∈ Matchings := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'G, hM'match⟩
    have hle := hMmax M' hM'in
    rw [Finset.card_insert_of_not_mem hnotmem] at hle
    omega
  let partner : V → V := fun x =>
    if h : x ∈ vertsOf M then Classical.choose (exists_unique_partner hM2 hMmatch h) else x
  have hpartner_mem : ∀ x ∈ vertsOf M, ({x, partner x} : Finset V) ∈ M := by
    intro x hx
    simp only [partner, dif_pos hx]
    exact (Classical.choose_spec (exists_unique_partner hM2 hMmatch hx)).2.1
  have hpartner_ne : ∀ x ∈ vertsOf M, partner x ≠ x := by
    intro x hx
    simp only [partner, dif_pos hx]
    exact (Classical.choose_spec (exists_unique_partner hM2 hMmatch hx)).1
  have hpartner_in : ∀ x ∈ vertsOf M, partner x ∈ vertsOf M := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨{x, partner x}, hpartner_mem x hx, by simp⟩
  have hpartner_inv : ∀ x ∈ vertsOf M, partner (partner x) = x := by
    intro x hx
    have hpx := hpartner_in x hx
    have hpair : ({partner x, x} : Finset V) ∈ M := by
      rw [Finset.pair_comm]; exact hpartner_mem x hx
    have huniq := (Classical.choose_spec (exists_unique_partner hM2 hMmatch hpx)).2.2 x hpair
    simpa only [partner, dif_pos hpx] using huniq.symm
  have hpartner_inj : Set.InjOn partner (vertsOf M : Set V) := by
    intro x hx y hy hEq
    have h1 := hpartner_inv x hx
    have h2 := hpartner_inv y hy
    rw [hEq] at h1
    exact h1.symm.trans h2
  set A : Finset V := (nbrs G u).image partner
  set B : Finset V := (nbrs G v).image partner
  have hAcard : A.card = finsetDeg G u := by
    rw [Finset.card_image_of_injOn (hpartner_inj.mono (hnbr_sub u huM)),
      card_nbrs_eq_finsetDeg hG2 u]
  have hBcard : B.card = finsetDeg G v := by
    rw [Finset.card_image_of_injOn (hpartner_inj.mono (hnbr_sub v hvM)),
      card_nbrs_eq_finsetDeg hG2 v]
  have hA_ge : α * (n : ℝ) ≤ (A.card : ℝ) := by rw [hAcard]; exact hdeg u
  have hB_ge : α * (n : ℝ) ≤ (B.card : ℝ) := by rw [hBcard]; exact hdeg v
  have hdisj_sets : ∃ A' B' : Finset V, A' ⊆ A ∧ B' ⊆ B ∧ Disjoint A' B' ∧
      (α / 8) * (n : ℝ) ≤ (A'.card : ℝ) ∧ (α / 8) * (n : ℝ) ≤ (B'.card : ℝ) := by
    by_cases hI : (α / 2) * (n : ℝ) ≤ ((A ∩ B).card : ℝ)
    · set m := (A ∩ B).card / 2
      have hm_le : m ≤ (A ∩ B).card := Nat.div_le_self _ _
      rcases Finset.exists_subset_card_eq hm_le with ⟨A', hA'sub, hA'card⟩
      set B' := (A ∩ B) \ A'
      have hB'card : B'.card = (A ∩ B).card - m := by rw [Finset.card_sdiff hA'sub, hA'card]
      have hm_ge : (α / 8) * (n : ℝ) ≤ (m : ℝ) := by
        have h2m : (A ∩ B).card ≤ 2 * m + 1 := by omega
        have h2m' : ((A ∩ B).card : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast h2m
        linarith
      refine ⟨A', B', hA'sub.trans Finset.inter_subset_left,
        Finset.sdiff_subset.trans Finset.inter_subset_right, disjoint_sdiff_self_right,
        by rw [hA'card]; exact hm_ge, ?_⟩
      have hBm : m ≤ B'.card := by rw [hB'card]; omega
      have hBm' : (m : ℝ) ≤ (B'.card : ℝ) := by exact_mod_cast hBm
      linarith
    · push_neg at hI
      refine ⟨A \ B, B \ A, Finset.sdiff_subset, Finset.sdiff_subset, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
      · have h1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
        have h1' : ((A \ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) := by exact_mod_cast h1
        linarith
      · have h1 : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
        have h1' : ((B \ A).card : ℝ) + ((A ∩ B).card : ℝ) = (B.card : ℝ) := by
          rw [Finset.inter_comm] at h1; exact_mod_cast h1
        linarith
  rcases hdisj_sets with ⟨A', B', hA'A, hB'B, hA'B'disj, hA'ge, hB'ge⟩
  have hA'ε : ε * (Fintype.card V : ℝ) ≤ (A'.card : ℝ) := by
    rw [hnV]
    have hn0' : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [hεα8, hA'ge, hn0']
  have hB'ε : ε * (Fintype.card V : ℝ) ≤ (B'.card : ℝ) := by
    rw [hnV]
    have hn0' : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [hεα8, hB'ge, hn0']
  have hcross_ge := hLR A' B' hA'B'disj hA'ε hB'ε
  have hA'pos : (0 : ℝ) < (A'.card : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    nlinarith only [hα0, hn_pos, hA'ge]
  have hcross_gt : (A'.card : ℝ) < ((crossEdges G A' B').card : ℝ) := by
    have hpe : (p / 2) * (A'.card : ℝ) ≤ (p - ε) * (A'.card : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hεp2]) (le_of_lt hA'pos)
    have hmul : (p / 2) * (A'.card : ℝ) * ((α / 8) * (n : ℝ)) ≤
        (p - ε) * (A'.card : ℝ) * (B'.card : ℝ) := by
      have hαn : 0 ≤ (α / 8) * (n : ℝ) := by positivity
      have hpe_nn : 0 ≤ (p - ε) * (A'.card : ℝ) :=
        mul_nonneg (by linarith only [hp0, hεp2]) (le_of_lt hA'pos)
      exact mul_le_mul hpe hB'ge hαn hpe_nn
    have hpa_pos : 0 < p * α := mul_pos hp0 hα0
    have hnpα : (32 : ℝ) ≤ (n : ℝ) * (p * α) := by
      have := (div_le_iff₀ hpa_pos).mp hn_32
      linarith only [this]
    have h2A : 2 * (A'.card : ℝ) ≤ (p / 2) * (A'.card : ℝ) * ((α / 8) * (n : ℝ)) := by
      have h1 : (2 : ℝ) * (A'.card : ℝ) ≤ ((n : ℝ) * (p * α) / 16) * (A'.card : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hnpα]) (le_of_lt hA'pos)
      have h2 : ((n : ℝ) * (p * α) / 16) * (A'.card : ℝ) =
          (p / 2) * (A'.card : ℝ) * ((α / 8) * (n : ℝ)) := by ring
      linarith only [h1, h2]
    linarith only [hcross_ge, hmul, h2A, hA'pos]
  have hcross_gt_nat : A'.card < (crossEdges G A' B').card := by exact_mod_cast hcross_gt
  have hinter_le : (crossEdges G A' B' ∩ M).card ≤ A'.card :=
    card_crossEdges_inter_matching_le hMmatch A' B'
  have hdiff_ne : (crossEdges G A' B' \ M).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_sdiff_add_card_inter (crossEdges G A' B') M
    omega
  rcases hdiff_ne with ⟨e, he⟩
  rcases Finset.mem_sdiff.mp he with ⟨heCross, heNotM⟩
  simp only [crossEdges, Finset.mem_filter] at heCross
  rcases heCross.2.1 with ⟨x, hx⟩
  rcases heCross.2.2 with ⟨y, hy⟩
  rw [Finset.mem_inter] at hx hy
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hA'B'disj hx.2 (h ▸ hy.2)
  have he_eq : e = {x, y} := by
    have hsub : ({x, y} : Finset V) ⊆ e := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx.1
      · exact hy.1
    have hcard : ({x, y} : Finset V).card = e.card := by
      rw [Finset.card_pair hxy, hG2 e heCross.1]
    exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm
  have hxyG : ({x, y} : Finset V) ∈ G := he_eq ▸ heCross.1
  have hxyNotM : ({x, y} : Finset V) ∉ M := he_eq ▸ heNotM
  rcases Finset.mem_image.mp (hA'A hx.2) with ⟨a, ha_nbr, hpa⟩
  rcases Finset.mem_image.mp (hB'B hy.2) with ⟨b, hb_nbr, hpb⟩
  have haM : a ∈ vertsOf M := hnbr_sub u huM ha_nbr
  have hbM : b ∈ vertsOf M := hnbr_sub v hvM hb_nbr
  have haxM : ({a, x} : Finset V) ∈ M := hpa ▸ hpartner_mem a haM
  have hbyM : ({b, y} : Finset V) ∈ M := hpb ▸ hpartner_mem b hbM
  have hax_ne : a ≠ x := (hpa ▸ hpartner_ne a haM).symm
  have hby_ne : b ≠ y := (hpb ▸ hpartner_ne b hbM).symm
  have hxM : x ∈ vertsOf M := hpa ▸ hpartner_in a haM
  have hyM : y ∈ vertsOf M := hpb ▸ hpartner_in b hbM
  have hab : a ≠ b := fun h => hxy (by rw [← hpa, ← hpb, h])
  have hay : a ≠ y := by
    intro h; subst h
    exact hxyNotM (by rw [Finset.pair_comm]; exact haxM)
  have hbx : b ≠ x := by
    intro h; subst h
    exact hxyNotM hbyM
  have hax_ne_by : ({a, x} : Finset V) ≠ {b, y} := by
    intro h
    have : a ∈ ({b, y} : Finset V) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact hab rfl
    · exact hay rfl
  have huaG : ({u, a} : Finset V) ∈ G := (Finset.mem_filter.mp ha_nbr).2.2
  have hbvG : ({b, v} : Finset V) ∈ G := by
    rw [Finset.pair_comm]; exact (Finset.mem_filter.mp hb_nbr).2.2
  set M0 : Finset (Finset V) := (M.erase {a, x}).erase {b, y}
  have hM0_sub : M0 ⊆ M := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hM0_disj6 : ∀ f ∈ M0, ∀ z ∈ ({u, a, x, y, b, v} : Finset V), z ∉ f := by
    intro f hf z hz hzf
    have hfM : f ∈ M := hM0_sub hf
    have hf_ne_ax : f ≠ {a, x} := (Finset.mem_erase.mp (Finset.mem_erase.mp hf).2).1
    have hf_ne_by : f ≠ {b, y} := (Finset.mem_erase.mp hf).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hzu | hza | hzx | hzy | hzb | hzv
    · rw [hzu] at hzf; exact huM (Finset.mem_biUnion.mpr ⟨f, hfM, hzf⟩)
    · rw [hza] at hzf
      exact Finset.disjoint_left.mp (hMmatch f hfM {a, x} haxM hf_ne_ax) hzf
        (Finset.mem_insert_self a _)
    · rw [hzx] at hzf
      exact Finset.disjoint_left.mp (hMmatch f hfM {a, x} haxM hf_ne_ax) hzf
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
    · rw [hzy] at hzf
      exact Finset.disjoint_left.mp (hMmatch f hfM {b, y} hbyM hf_ne_by) hzf
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    · rw [hzb] at hzf
      exact Finset.disjoint_left.mp (hMmatch f hfM {b, y} hbyM hf_ne_by) hzf
        (Finset.mem_insert_self b _)
    · rw [hzv] at hzf; exact hvM (Finset.mem_biUnion.mpr ⟨f, hfM, hzf⟩)
  have hu_ne_a : u ≠ a := fun h => huM (h ▸ haM)
  have hu_ne_x : u ≠ x := fun h => huM (h ▸ hxM)
  have hu_ne_y : u ≠ y := fun h => huM (h ▸ hyM)
  have hu_ne_b : u ≠ b := fun h => huM (h ▸ hbM)
  have hv_ne_a : v ≠ a := fun h => hvM (h ▸ haM)
  have hv_ne_x : v ≠ x := fun h => hvM (h ▸ hxM)
  have hv_ne_y : v ≠ y := fun h => hvM (h ▸ hyM)
  have hv_ne_b : v ≠ b := fun h => hvM (h ▸ hbM)
  let M' : Finset (Finset V) := insert {u, a} (insert {x, y} (insert {b, v} M0))
  have hM'G : M' ⊆ G := by
    intro f hf
    simp only [M', Finset.mem_insert] at hf
    rcases hf with rfl | rfl | rfl | hf
    · exact huaG
    · exact hxyG
    · exact hbvG
    · exact hMG (hM0_sub hf)
  have hd_ua_xy : Disjoint ({u, a} : Finset V) {x, y} := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> contradiction
  have hd_ua_bv : Disjoint ({u, a} : Finset V) {b, v} := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> contradiction
  have hd_xy_bv : Disjoint ({x, y} : Finset V) {b, v} := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> contradiction
  have hd_M0 : ∀ e1 : Finset V, e1 ⊆ ({u, a, x, y, b, v} : Finset V) →
      ∀ f ∈ M0, Disjoint e1 f := by
    intro e1 he1 f hf
    rw [Finset.disjoint_left]
    intro z hz1 hzf
    exact hM0_disj6 f hf z (he1 hz1) hzf
  have hsub_ua : ({u, a} : Finset V) ⊆ {u, a, x, y, b, v} := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hsub_xy : ({x, y} : Finset V) ⊆ {u, a, x, y, b, v} := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have hsub_bv : ({b, v} : Finset V) ⊆ {u, a, x, y, b, v} := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hM'match : IsMatching M' := by
    intro e₁ he₁ e₂ he₂ hne
    simp only [M', Finset.mem_insert] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl | he₁ <;> rcases he₂ with rfl | rfl | rfl | he₂
    · exact absurd rfl hne
    · exact hd_ua_xy
    · exact hd_ua_bv
    · exact hd_M0 _ hsub_ua _ he₂
    · exact hd_ua_xy.symm
    · exact absurd rfl hne
    · exact hd_xy_bv
    · exact hd_M0 _ hsub_xy _ he₂
    · exact hd_ua_bv.symm
    · exact hd_xy_bv.symm
    · exact absurd rfl hne
    · exact hd_M0 _ hsub_bv _ he₂
    · exact (hd_M0 _ hsub_ua _ he₁).symm
    · exact (hd_M0 _ hsub_xy _ he₁).symm
    · exact (hd_M0 _ hsub_bv _ he₁).symm
    · exact hMmatch e₁ (hM0_sub he₁) e₂ (hM0_sub he₂) hne
  have hM0_card : M0.card + 2 = M.card := by
    have h1 : ({b, y} : Finset V) ∈ M.erase {a, x} :=
      Finset.mem_erase.mpr ⟨hax_ne_by.symm, hbyM⟩
    have hc1 : M0.card = (M.erase {a, x}).card - 1 := Finset.card_erase_of_mem h1
    have hc2 : (M.erase {a, x}).card = M.card - 1 := Finset.card_erase_of_mem haxM
    have hpos1 : 1 ≤ (M.erase {a, x}).card := Finset.card_pos.mpr ⟨{b, y}, h1⟩
    have hpos2 : 1 ≤ M.card := Finset.card_pos.mpr ⟨{a, x}, haxM⟩
    omega
  have hbv_not : ({b, v} : Finset V) ∉ M0 := fun h =>
    hM0_disj6 _ h v (hsub_bv (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hxy_not : ({x, y} : Finset V) ∉ insert {b, v} M0 := by
    simp only [Finset.mem_insert, not_or]
    refine ⟨fun h => Finset.disjoint_left.mp hd_xy_bv (Finset.mem_insert_self x _)
        (h ▸ Finset.mem_insert_self x _),
      fun h => hM0_disj6 _ h x (hsub_xy (Finset.mem_insert_self x _))
        (Finset.mem_insert_self x _)⟩
  have hua_not : ({u, a} : Finset V) ∉ insert {x, y} (insert {b, v} M0) := by
    simp only [Finset.mem_insert, not_or]
    refine ⟨fun h => Finset.disjoint_left.mp hd_ua_xy (Finset.mem_insert_self u _)
        (h ▸ Finset.mem_insert_self u _),
      fun h => Finset.disjoint_left.mp hd_ua_bv (Finset.mem_insert_self u _)
        (h ▸ Finset.mem_insert_self u _),
      fun h => hM0_disj6 _ h u (hsub_ua (Finset.mem_insert_self u _))
        (Finset.mem_insert_self u _)⟩
  have hM'_card : M'.card = M.card + 1 := by
    simp only [M']
    rw [Finset.card_insert_of_not_mem hua_not, Finset.card_insert_of_not_mem hxy_not,
      Finset.card_insert_of_not_mem hbv_not]
    omega
  have hM'in : M' ∈ Matchings := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'G, hM'match⟩
  have hle := hMmax M' hM'in
  omega

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.PerfectMatching
