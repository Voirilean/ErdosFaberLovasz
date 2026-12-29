import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11Cases

namespace ErdosFaberLovasz.Impl.Ext11.Sec11.TypeB.Prelims

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework

section BasicHypergraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Covering all edges of `H` by `n` matchings yields a proper `n`-edge-colouring. -/
theorem coloring_of_matching_cover (H : Finset (Finset V)) (n : ℕ)
    (M : Fin n → Finset (Finset V))
    (hmatch : ∀ c : Fin n, IsMatching (M c))
    (hcov : ∀ e ∈ H, ∃ c : Fin n, e ∈ M c) :
    HasProperEdgeColoring H n := by
  classical
  refine ⟨fun e => Classical.choose (hcov e.1 e.2), ?_⟩
  intro e f hef hne hcol
  dsimp only at hcol
  have heM : e.1 ∈ M (Classical.choose (hcov e.1 e.2)) :=
    Classical.choose_spec (hcov e.1 e.2)
  have hfM : f.1 ∈ M (Classical.choose (hcov e.1 e.2)) := by
    rw [hcol]
    exact Classical.choose_spec (hcov f.1 f.2)
  have hdisj : Disjoint e.1 f.1 :=
    hmatch _ e.1 heM f.1 hfM (fun h => hef (Subtype.ext h))
  exact hne (Finset.disjoint_iff_inter_eq_empty.mp hdisj)

/-- In a linear hypergraph with all edges of size ≥ 2, every vertex has degree ≤ |V| - 1. -/
theorem finsetDeg_le_card_sub_one (H : Finset (Finset V))
    (hlin : IsLinearHypergraph H) (hge : ∀ e ∈ H, 2 ≤ e.card) (w : V) :
    finsetDeg H w ≤ Fintype.card V - 1 := by
  classical
  let E := H.filter (fun e => w ∈ e)
  have hex : ∀ e ∈ E, ∃ u ∈ e, u ≠ w := by
    intro e he
    have heH : e ∈ H := (Finset.mem_filter.mp he).1
    have hcard : 2 ≤ e.card := hge e heH
    have hne : (e.erase w).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_filter.mp he).2]
      omega
    rcases hne with ⟨u, hu⟩
    exact ⟨u, Finset.mem_of_mem_erase hu, Finset.ne_of_mem_erase hu⟩
  let pick : {e // e ∈ E} → {u : V // u ≠ w} := fun e =>
    ⟨Classical.choose (hex e.1 e.2), (Classical.choose_spec (hex e.1 e.2)).2⟩
  have hinj : Function.Injective pick := by
    intro e1 e2 heq
    by_contra hne
    have hu : Classical.choose (hex e1.1 e1.2) = Classical.choose (hex e2.1 e2.2) :=
      congrArg Subtype.val heq
    have h1 : Classical.choose (hex e1.1 e1.2) ∈ e1.1 := (Classical.choose_spec (hex e1.1 e1.2)).1
    have h2 : Classical.choose (hex e1.1 e1.2) ∈ e2.1 := by
      rw [hu]; exact (Classical.choose_spec (hex e2.1 e2.2)).1
    have hne_w : Classical.choose (hex e1.1 e1.2) ≠ w := (Classical.choose_spec (hex e1.1 e1.2)).2
    have hw1 : w ∈ e1.1 := (Finset.mem_filter.mp e1.2).2
    have hw2 : w ∈ e2.1 := (Finset.mem_filter.mp e2.2).2
    have hsub : ({w, Classical.choose (hex e1.1 e1.2)} : Finset V) ⊆ e1.1 ∩ e2.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hw1, hw2⟩
      · exact Finset.mem_inter.mpr ⟨h1, h2⟩
    have h2le : 2 ≤ (e1.1 ∩ e2.1).card := by
      calc 2 = ({w, Classical.choose (hex e1.1 e1.2)} : Finset V).card := by
            rw [Finset.card_pair hne_w.symm]
        _ ≤ (e1.1 ∩ e2.1).card := Finset.card_le_card hsub
    have hle1 := hlin (Finset.mem_filter.mp e1.2).1 (Finset.mem_filter.mp e2.2).1
      (fun h => hne (Subtype.ext h))
    omega
  have hcard_le := Fintype.card_le_of_injective pick hinj
  rw [Fintype.card_coe] at hcard_le
  have hcard_ne : Fintype.card {u : V // u ≠ w} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl]
    have h1 : Fintype.card {x : V // x = w} = 1 := Fintype.card_unique
    omega
  simpa [finsetDeg, E, hcard_ne] using hcard_le

/-- Adding singleton edges to a simple linear hypergraph preserves linearity of the multi-hypergraph. -/
theorem isLinearMultiHypergraph_regularised (H : Finset (Finset V))
    (hlin : IsLinearHypergraph H) :
    IsLinearMultiHypergraph (regularisedHypergraph H) := by
  classical
  constructor
  · intro e he h2
    simp only [regularisedHypergraph, Multiset.count_add, Multiset.count_sum']
    have hzero : ∀ w : V, Multiset.count e (Multiset.replicate (Fintype.card V - 3 - finsetDeg H w) ({w} : Finset V)) = 0 := by
      intro w
      rw [Multiset.count_replicate]
      split_ifs with h
      · subst h; simp at h2
      · rfl
    simp only [hzero, Finset.sum_const_zero, add_zero]
    rw [Multiset.count_eq_one_of_mem H.nodup]
    simp only [regularisedHypergraph, Multiset.mem_add, Multiset.mem_sum,
      Multiset.mem_replicate] at he
    rcases he with heH | ⟨w, _, _, rfl⟩
    · exact heH
    · simp at h2
  · intro e he f hf hef
    simp only [regularisedHypergraph, Multiset.mem_add, Multiset.mem_sum,
      Multiset.mem_replicate] at he hf
    rcases he with heH | ⟨w, _, _, rfl⟩
    · rcases hf with hfH | ⟨u, _, _, rfl⟩
      · exact hlin heH hfH hef
      · calc (e ∩ {u}).card ≤ ({u} : Finset V).card := Finset.card_le_card Finset.inter_subset_right
          _ = 1 := Finset.card_singleton u
    · calc ({w} ∩ f).card ≤ ({w} : Finset V).card := Finset.card_le_card Finset.inter_subset_left
        _ = 1 := Finset.card_singleton w

/-- The 2-graph part of `regularisedHypergraph H` equals `graphPart H`. -/
theorem multiGraphPart_regularised (H : Finset (Finset V)) :
    multiGraphPart (regularisedHypergraph H) = graphPart H := by
  classical
  ext e
  simp only [multiGraphPart, graphPart, regularisedHypergraph, Multiset.mem_toFinset,
    Multiset.mem_filter, Multiset.mem_add, Multiset.mem_sum, Multiset.mem_replicate,
    Finset.mem_filter]
  constructor
  · rintro ⟨he | ⟨w, _, _, rfl⟩, h2⟩
    · exact ⟨he, h2⟩
    · simp at h2
  · rintro ⟨he, h2⟩
    exact ⟨Or.inl he, h2⟩

omit [Fintype V] in
/-- Degree of a vertex in a simple hypergraph equals its multi-degree. -/
theorem multiDeg_val (H : Finset (Finset V)) (w : V) :
    multiDeg H.val w = finsetDeg H w := rfl

omit [Fintype V] in
/-- Multi-degree is additive over multiset addition. -/
theorem multiDeg_add (M₁ M₂ : Multiset (Finset V)) (w : V) :
    multiDeg (M₁ + M₂) w = multiDeg M₁ w + multiDeg M₂ w := by
  simp [multiDeg, Multiset.filter_add]

omit [Fintype V] in
/-- Multi-degree is additive over finite sums of multisets. -/
theorem multiDeg_sum {ι : Type} (s : Finset ι) (f : ι → Multiset (Finset V)) (w : V) :
    multiDeg (∑ i ∈ s, f i) w = ∑ i ∈ s, multiDeg (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multiDeg]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, multiDeg_add, ih]

omit [Fintype V] in
/-- Multi-degree of a replicate of a singleton edge. -/
theorem multiDeg_replicate_singleton (k : ℕ) (v w : V) :
    multiDeg (Multiset.replicate k ({v} : Finset V)) w = if w = v then k else 0 := by
  induction k with
  | zero => simp [multiDeg]
  | succ k ih =>
    rw [Multiset.replicate_succ, show ({v} : Finset V) ::ₘ Multiset.replicate k ({v} : Finset V) =
      ({({v} : Finset V)} : Multiset (Finset V)) + Multiset.replicate k ({v} : Finset V) by rfl,
      multiDeg_add, ih]
    by_cases h : w = v
    · subst h; simp [multiDeg, Multiset.filter_singleton, add_comm]
    · simp [multiDeg, Multiset.filter_singleton, h]

/-- Multi-degree of a sum of singleton replicates `∑ v, replicate (s v) {v}` at `w` is `s w`. -/
theorem multiDeg_singletons (s : V → ℕ) (w : V) :
    multiDeg (∑ v : V, Multiset.replicate (s v) ({v} : Finset V)) w = s w := by
  rw [multiDeg_sum]
  rw [Finset.sum_eq_single w]
  · simp [multiDeg_replicate_singleton]
  · intro v _ hvw
    simp [multiDeg_replicate_singleton, hvw.symm]
  · intro hw; exact absurd (Finset.mem_univ w) hw

/-- Claim 1 (1.2) vertex version: in a linear hypergraph, each vertex is in at most `n / r0` edges of size `> r0`. -/
theorem deg_large_le (H : Finset (Finset V)) (hlin : IsLinearHypergraph H)
    (r0 : ℕ) (hr0 : 1 ≤ r0) (w : V) :
    r0 * (H.filter (fun f => r0 < f.card ∧ w ∈ f)).card ≤ Fintype.card V - 1 := by
  classical
  let L := H.filter (fun f => r0 < f.card ∧ w ∈ f)
  have hdisj : (L : Set (Finset V)).PairwiseDisjoint (fun f => f.erase w) := by
    intro e he f hf hef
    rw [Function.onFun, Finset.disjoint_left]
    intro u hue huf
    have hue' : u ∈ e := Finset.mem_of_mem_erase hue
    have huf' : u ∈ f := Finset.mem_of_mem_erase huf
    have huw : u ≠ w := Finset.ne_of_mem_erase hue
    have hw1 : w ∈ e := (Finset.mem_filter.mp he).2.2
    have hw2 : w ∈ f := (Finset.mem_filter.mp hf).2.2
    have hsub : ({w, u} : Finset V) ⊆ e ∩ f := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hw1, hw2⟩
      · exact Finset.mem_inter.mpr ⟨hue', huf'⟩
    have h2 : 2 ≤ (e ∩ f).card := by
      calc 2 = ({w, u} : Finset V).card := (Finset.card_pair huw.symm).symm
        _ ≤ (e ∩ f).card := Finset.card_le_card hsub
    have h1 := hlin (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 hef
    omega
  have hcard_union : (L.biUnion (fun f => f.erase w)).card = ∑ f ∈ L, (f.erase w).card :=
    Finset.card_biUnion hdisj
  have hle_univ : (L.biUnion (fun f => f.erase w)).card ≤ Fintype.card V - 1 := by
    have hsub : L.biUnion (fun f => f.erase w) ⊆ Finset.univ.erase w := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨f, _, huf⟩
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase huf, Finset.mem_univ u⟩
    calc (L.biUnion (fun f => f.erase w)).card
        ≤ (Finset.univ.erase w).card := Finset.card_le_card hsub
      _ = Fintype.card V - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
  have hsum_ge : r0 * L.card ≤ ∑ f ∈ L, (f.erase w).card := by
    calc r0 * L.card = ∑ _f ∈ L, r0 := by simp [mul_comm]
      _ ≤ ∑ f ∈ L, (f.erase w).card := by
          apply Finset.sum_le_sum
          intro f hf
          have h1 := (Finset.mem_filter.mp hf).2.1
          have h2 := (Finset.mem_filter.mp hf).2.2
          rw [Finset.card_erase_of_mem h2]
          omega
  change r0 * L.card ≤ Fintype.card V - 1
  omega

/-- Claim 1 (1.2): for `e` with `|e| ≤ r1`, at most `r1 * n / r0` edges of size `> r0` intersect `e`. -/
theorem claim1_2 (H : Finset (Finset V)) (hlin : IsLinearHypergraph H)
    (r0 r1 : ℕ) (hr0 : 1 ≤ r0) (e : Finset V) (he : e.card ≤ r1) :
    ((H.filter (fun f => r0 < f.card ∧ (e ∩ f).Nonempty)).card : ℝ) ≤
      (r1 : ℝ) * (Fintype.card V : ℝ) / (r0 : ℝ) := by
  classical
  have hsub : H.filter (fun f => r0 < f.card ∧ (e ∩ f).Nonempty) ⊆
      e.biUnion (fun w => H.filter (fun f => r0 < f.card ∧ w ∈ f)) := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfH, hfr0, ⟨w, hw⟩⟩
    exact Finset.mem_biUnion.mpr ⟨w, (Finset.mem_inter.mp hw).1,
      Finset.mem_filter.mpr ⟨hfH, hfr0, (Finset.mem_inter.mp hw).2⟩⟩
  have hnat : r0 * (H.filter (fun f => r0 < f.card ∧ (e ∩ f).Nonempty)).card ≤
      r1 * Fintype.card V := by
    calc r0 * (H.filter (fun f => r0 < f.card ∧ (e ∩ f).Nonempty)).card
        ≤ r0 * (e.biUnion (fun w => H.filter (fun f => r0 < f.card ∧ w ∈ f))).card :=
          Nat.mul_le_mul_left r0 (Finset.card_le_card hsub)
      _ ≤ r0 * ∑ w ∈ e, (H.filter (fun f => r0 < f.card ∧ w ∈ f)).card :=
          Nat.mul_le_mul_left r0 Finset.card_biUnion_le
      _ = ∑ w ∈ e, r0 * (H.filter (fun f => r0 < f.card ∧ w ∈ f)).card := by
          rw [Finset.mul_sum]
      _ ≤ ∑ _w ∈ e, Fintype.card V := by
          apply Finset.sum_le_sum
          intro w _
          exact le_trans (deg_large_le H hlin r0 hr0 w) (Nat.sub_le _ _)
      _ = e.card * Fintype.card V := by simp
      _ ≤ r1 * Fintype.card V := Nat.mul_le_mul_right _ he
  have hr0_pos : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast (show 0 < r0 by omega)
  rw [le_div_iff₀ hr0_pos, mul_comm]
  exact_mod_cast hnat

/-- Total number of pairs covered by a linear hypergraph is at most `n.choose 2`. -/
theorem sum_choose_two_le (H : Finset (Finset V)) (hlin : IsLinearHypergraph H) :
    ∑ e ∈ H, e.card.choose 2 ≤ (Fintype.card V).choose 2 := by
  classical
  have hdisj : (H : Set (Finset V)).PairwiseDisjoint (fun e => e.powersetCard 2) := by
    intro e he f hf hef
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpe hpf
    have hpe' := Finset.mem_powersetCard.mp hpe
    have hpf' := Finset.mem_powersetCard.mp hpf
    have hsub : p ⊆ e ∩ f := Finset.subset_inter hpe'.1 hpf'.1
    have h2 : 2 ≤ (e ∩ f).card := by
      rw [← hpe'.2]; exact Finset.card_le_card hsub
    have h1 := hlin he hf hef
    omega
  calc ∑ e ∈ H, e.card.choose 2
      = ∑ e ∈ H, (e.powersetCard 2).card := by
          apply Finset.sum_congr rfl; intro e _; rw [Finset.card_powersetCard]
    _ = (H.biUnion (fun e => e.powersetCard 2)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ.powersetCard 2 : Finset (Finset V)).card := by
          apply Finset.card_le_card
          intro p hp
          rcases Finset.mem_biUnion.mp hp with ⟨e, _, hpe⟩
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hpe).2⟩
    _ = (Fintype.card V).choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ]

/-- Claim 1 (1.3a): under `TypeB`, `|U| ≤ 2 δ n` (assuming `ε2 ≤ 1/2`, `2 ≤ n`, and `r1 ≥ 2`). -/
theorem claim1_3_U (p : EFLParams) (n : ℕ) (hcard : Fintype.card V = n)
    (H : Finset (Finset V)) (hlin : IsLinearHypergraph H)
    (φ : {e // e ∈ H.filter (fun e => p.r1 < e.card)} → Fin n)
    (hTB : TypeB p n (H.filter (fun e => p.r1 < e.card)) φ)
    (hε2 : p.ε2 ≤ 1 / 2) (hr1 : 2 ≤ p.r1) (hn : 2 ≤ n) :
    ((highDegVerts (graphPart H) p.ε2 n).card : ℝ) ≤ 2 * p.δ * (n : ℝ) := by
  classical
  rcases hTB with ⟨_, ⟨W, hWsub, _, hWvol⟩, _⟩
  let G := graphPart H
  let U := highDegVerts G p.ε2 n
  have hdisjGW : Disjoint G W := by
    rw [Finset.disjoint_left]
    intro e heG heW
    have h2 : e.card = 2 := (Finset.mem_filter.mp heG).2
    have hgt : p.r1 < e.card := (Finset.mem_filter.mp (hWsub heW)).2
    omega
  have hsubH : G ∪ W ⊆ H := Finset.union_subset (Finset.filter_subset _ _)
    (fun e he => (Finset.mem_filter.mp (hWsub he)).1)
  have hsum_le : ∑ e ∈ G, e.card.choose 2 + ∑ e ∈ W, e.card.choose 2 ≤ n.choose 2 := by
    rw [← Finset.sum_union hdisjGW, ← hcard]
    exact le_trans (Finset.sum_le_sum_of_subset hsubH) (sum_choose_two_le H hlin)
  have hG_choose : ∑ e ∈ G, e.card.choose 2 = G.card := by
    calc ∑ e ∈ G, e.card.choose 2 = ∑ _e ∈ G, 1 := by
          apply Finset.sum_congr rfl; intro e he
          rw [(Finset.mem_filter.mp he).2]; rfl
      _ = G.card := by simp
  have hchoose_pos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by
    have : 0 < n.choose 2 := Nat.choose_pos hn
    exact_mod_cast this
  have hG_le : (G.card : ℝ) ≤ p.δ * ((n.choose 2 : ℕ) : ℝ) := by
    have hW_ge : (1 - p.δ) * ((n.choose 2 : ℕ) : ℝ) ≤ ∑ e ∈ W, ((e.card.choose 2 : ℕ) : ℝ) := by
      unfold volume at hWvol
      rwa [le_div_iff₀ hchoose_pos] at hWvol
    have hsum_real : (G.card : ℝ) + ∑ e ∈ W, ((e.card.choose 2 : ℕ) : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by
      rw [← hG_choose]
      exact_mod_cast hsum_le
    linarith
  have hshake : ∑ w ∈ U, finsetDeg G w ≤ 2 * G.card := by
    calc ∑ w ∈ U, finsetDeg G w
        ≤ ∑ w : V, finsetDeg G w := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = ∑ e ∈ G, e.card := by
          simp only [finsetDeg, Finset.card_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro e _
          simp
      _ = 2 * G.card := by
          calc ∑ e ∈ G, e.card = ∑ _e ∈ G, 2 := by
                apply Finset.sum_congr rfl; intro e he; exact (Finset.mem_filter.mp he).2
            _ = 2 * G.card := by simp [mul_comm]
  have hU_lb : (U.card : ℝ) * ((1 - p.ε2) * (n : ℝ)) ≤ ∑ w ∈ U, (finsetDeg G w : ℝ) := by
    calc (U.card : ℝ) * ((1 - p.ε2) * (n : ℝ))
        = ∑ _w ∈ U, (1 - p.ε2) * (n : ℝ) := by simp
      _ ≤ ∑ w ∈ U, (finsetDeg G w : ℝ) := by
          apply Finset.sum_le_sum
          intro w hw
          exact (Finset.mem_filter.mp hw).2
  have hchoose_eq : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) * (n : ℝ) / 2 := by
    have h2 : 2 * n.choose 2 ≤ n * n := by
      rw [Nat.choose_two_right]
      have hmul : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      have heven : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      omega
    have h2r : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h2
    linarith
  have hshake_r : (∑ w ∈ U, (finsetDeg G w : ℝ)) ≤ 2 * (G.card : ℝ) := by exact_mod_cast hshake
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : (U.card : ℝ) * ((1 / 2) * (n : ℝ)) ≤ (U.card : ℝ) * ((1 - p.ε2) * (n : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    nlinarith
  have hδ0 : 0 ≤ p.δ := by
    by_contra hlt
    push_neg at hlt
    have : (G.card : ℝ) < 0 := lt_of_le_of_lt hG_le (mul_neg_of_neg_of_pos hlt hchoose_pos)
    linarith [Nat.cast_nonneg (α := ℝ) G.card]
  have hG2 : 2 * (G.card : ℝ) ≤ p.δ * (n : ℝ) * (n : ℝ) := by nlinarith
  have h2 : (U.card : ℝ) * ((1 / 2) * (n : ℝ)) ≤ p.δ * (n : ℝ) * (n : ℝ) := by linarith
  nlinarith

/-- Bound on the number of huge edges: `|{e ∈ H | βn/4 ≤ e.card}| ≤ 64 / β^2` for `β n ≥ 8`. -/
theorem huge_edges_card_le (H : Finset (Finset V)) (hlin : IsLinearHypergraph H)
    (n : ℕ) (hcard : Fintype.card V = n) (β : ℝ) (hβ : 0 < β) (hβn : 8 ≤ β * (n : ℝ)) :
    ((H.filter (fun e => β * (n : ℝ) / 4 ≤ (e.card : ℝ))).card : ℝ) ≤ 64 / β ^ 2 := by
  classical
  let Hhuge := H.filter (fun e => β * (n : ℝ) / 4 ≤ (e.card : ℝ))
  have hsum : ∑ e ∈ Hhuge, e.card.choose 2 ≤ n.choose 2 := by
    rw [← hcard]
    exact le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) (sum_choose_two_le H hlin)
  have hsum_r : ∑ e ∈ Hhuge, ((e.card.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have h2 : 2 * n.choose 2 ≤ n * n := by
      rw [Nat.choose_two_right]
      have hmul : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      have heven : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      omega
    have h1 : (∑ e ∈ Hhuge, ((e.card.choose 2 : ℕ) : ℝ)) ≤ ((n.choose 2 : ℕ) : ℝ) := by
      exact_mod_cast hsum
    have h2r : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h2
    nlinarith
  have hterm : ∀ e ∈ Hhuge, (β * (n : ℝ)) ^ 2 / 64 ≤ ((e.card.choose 2 : ℕ) : ℝ) := by
    intro e he
    have hec : β * (n : ℝ) / 4 ≤ (e.card : ℝ) := (Finset.mem_filter.mp he).2
    have hge2 : 2 ≤ e.card := by
      have : (2 : ℝ) ≤ (e.card : ℝ) := by linarith
      exact_mod_cast this
    have hch : 2 * e.card.choose 2 = e.card * (e.card - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self e.card).two_dvd
    have hchr : (2 : ℝ) * ((e.card.choose 2 : ℕ) : ℝ) = (e.card : ℝ) * ((e.card : ℝ) - 1) := by
      have hcast : ((e.card - 1 : ℕ) : ℝ) = (e.card : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [← hcast]; exact_mod_cast hch
    have hhalf : (e.card : ℝ) / 2 ≤ (e.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (e.card : ℝ) := by exact_mod_cast hge2
      linarith
    nlinarith
  have hlb : (Hhuge.card : ℝ) * ((β * (n : ℝ)) ^ 2 / 64) ≤ ∑ e ∈ Hhuge, ((e.card.choose 2 : ℕ) : ℝ) := by
    calc (Hhuge.card : ℝ) * ((β * (n : ℝ)) ^ 2 / 64)
        = ∑ _e ∈ Hhuge, (β * (n : ℝ)) ^ 2 / 64 := by simp
      _ ≤ ∑ e ∈ Hhuge, ((e.card.choose 2 : ℕ) : ℝ) := Finset.sum_le_sum hterm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hβ2_pos : (0 : ℝ) < β ^ 2 := sq_pos_of_pos hβ
  rw [le_div_iff₀ hβ2_pos]
  nlinarith [sq_pos_of_pos hn_pos]

/-- Observation 7.4: removing a low-degree subgraph from an absorber increases typicality error by at most `Δ` and preserves upper regularity. -/
theorem absorber_sub_deg (ρ γ ξ ε : ℝ) (H : Multiset (Finset V))
    (Fam : Finset (Finset V)) (R R' : Finset (Finset V)) (Δ : ℝ)
    (habs : IsAbsorber ρ γ ξ ε H Fam R)
    (hsub : R' ⊆ R)
    (hΔ : ∀ v : V, ((finsetDeg (R \ R') v : ℕ) : ℝ) ≤ Δ * (Fintype.card V : ℝ)) :
    IsAbsorber ρ (γ + Δ) ξ ε H Fam R' := by
  classical
  rcases habs with ⟨hRG', htyp, hup⟩
  refine ⟨Finset.Subset.trans hsub hRG', ?_, ?_⟩
  · intro X hX v
    have ⟨ht1, ht2⟩ := htyp X hX v
    have hnbr_sub : nbrs R' v ⊆ nbrs R v := by
      intro u hu
      simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨hu.1, hsub hu.2⟩
    have hdiff_le : ((nbrs R v \ nbrs R' v).card : ℝ) ≤ Δ * (Fintype.card V : ℝ) := by
      have hcard_le : (nbrs R v \ nbrs R' v).card ≤ finsetDeg (R \ R') v := by
        let f : V → Finset V := fun u => {v, u}
        have hinj : Set.InjOn f ↑(nbrs R v \ nbrs R' v) := by
          intro u1 hu1 u2 hu2 heq
          have hu1' : u1 ∈ nbrs R v \ nbrs R' v := Finset.mem_coe.mp hu1
          have hne1 : u1 ≠ v := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu1').1).2.1
          have hmem : u1 ∈ ({v, u2} : Finset V) := by
            change ({v, u1} : Finset V) = {v, u2} at heq
            rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          exact hmem.resolve_left hne1
        calc (nbrs R v \ nbrs R' v).card
            = ((nbrs R v \ nbrs R' v).image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((R \ R').filter (fun e => v ∈ e)).card := by
              apply Finset.card_le_card
              intro e he
              rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
              rcases Finset.mem_sdiff.mp hu with ⟨huR, huR'⟩
              have huR2 := (Finset.mem_filter.mp huR).2
              have huR'2 : ({v, u} : Finset V) ∉ R' := by
                intro hmem
                exact huR' (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huR2.1, hmem⟩)
              exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huR2.2, huR'2⟩, Finset.mem_insert_self v {u}⟩
      exact le_trans (Nat.cast_le.mpr hcard_le) (hΔ v)
    constructor
    · have hle1 : (nbrs R' v ∩ X).card ≤ (nbrs R v ∩ X).card :=
        Finset.card_le_card (Finset.inter_subset_inter_right hnbr_sub)
      have hle2 : (nbrs R v ∩ X).card ≤ (nbrs R' v ∩ X).card + (nbrs R v \ nbrs R' v).card := by
        calc (nbrs R v ∩ X).card
            ≤ ((nbrs R' v ∩ X) ∪ (nbrs R v \ nbrs R' v)).card := by
              apply Finset.card_le_card
              intro u hu
              rcases Finset.mem_inter.mp hu with ⟨huR, huX⟩
              by_cases huR' : u ∈ nbrs R' v
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huR', huX⟩)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huR, huR'⟩)
          _ ≤ (nbrs R' v ∩ X).card + (nbrs R v \ nbrs R' v).card := Finset.card_union_le _ _
      have hle1r : ((nbrs R' v ∩ X).card : ℝ) ≤ ((nbrs R v ∩ X).card : ℝ) := by exact_mod_cast hle1
      have hle2r : ((nbrs R v ∩ X).card : ℝ) ≤ ((nbrs R' v ∩ X).card : ℝ) + ((nbrs R v \ nbrs R' v).card : ℝ) := by
        exact_mod_cast hle2
      rw [abs_le] at ht1 ⊢
      constructor <;> linarith
    · have hle1 : (nbrs R' v \ X).card ≤ (nbrs R v \ X).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff hnbr_sub Finset.Subset.rfl)
      have hle2 : (nbrs R v \ X).card ≤ (nbrs R' v \ X).card + (nbrs R v \ nbrs R' v).card := by
        calc (nbrs R v \ X).card
            ≤ ((nbrs R' v \ X) ∪ (nbrs R v \ nbrs R' v)).card := by
              apply Finset.card_le_card
              intro u hu
              rcases Finset.mem_sdiff.mp hu with ⟨huR, huX⟩
              by_cases huR' : u ∈ nbrs R' v
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huR', huX⟩)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huR, huR'⟩)
          _ ≤ (nbrs R' v \ X).card + (nbrs R v \ nbrs R' v).card := Finset.card_union_le _ _
      have hle1r : ((nbrs R' v \ X).card : ℝ) ≤ ((nbrs R v \ X).card : ℝ) := by exact_mod_cast hle1
      have hle2r : ((nbrs R v \ X).card : ℝ) ≤ ((nbrs R' v \ X).card : ℝ) + ((nbrs R v \ nbrs R' v).card : ℝ) := by
        exact_mod_cast hle2
      rw [abs_le] at ht2 ⊢
      constructor <;> linarith
  · intro S T hST hS hT
    have hle : ((crossEdges (incidentSubgraph (multiGraphPart H) (highDegVerts (multiGraphPart H) ε (Fintype.card V))) S T ∩ R').card : ℝ) ≤
        ((crossEdges (incidentSubgraph (multiGraphPart H) (highDegVerts (multiGraphPart H) ε (Fintype.card V))) S T ∩ R).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left hsub)
    exact le_trans hle (hup S T hST hS hT)

/-- Monotonicity of `IsAbsorber` in `γ` and `Fam`. -/
theorem absorber_mono (ρ γ γ' ξ ε : ℝ) (H : Multiset (Finset V))
    (Fam Fam' : Finset (Finset V)) (R : Finset (Finset V))
    (habs : IsAbsorber ρ γ ξ ε H Fam R)
    (hγ : γ ≤ γ') (hFam : Fam' ⊆ Fam) :
    IsAbsorber ρ γ' ξ ε H Fam' R := by
  rcases habs with ⟨hsub, htyp, hup⟩
  refine ⟨hsub, ?_, hup⟩
  intro X hX v
  have ⟨h1, h2⟩ := htyp X (hFam hX) v
  have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  exact ⟨le_trans h1 (mul_le_mul_of_nonneg_right hγ hn),
         le_trans h2 (mul_le_mul_of_nonneg_right hγ hn)⟩

end BasicHypergraph

end ErdosFaberLovasz.Impl.Ext11.Sec11.TypeB.Prelims
