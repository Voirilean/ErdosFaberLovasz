import Mathlib
import ErdosFaberLovasz.Specs.Kahn46LargeAux

/-!
# Line-graph degree and codegree bounds for linear hypergraphs

This module proves
`ErdosFaberLovasz.Specs.Kahn46LargeAux.Kahn46LineGraphBounds`:
for a finite linear hypergraph `H` with all edges of size at most `r` and
maximum vertex degree `d`, the line graph `hyperLineGraph H` has maximum degree
at most `r * d`, and any two distinct vertices have at most `d + r ^ 2` common
neighbours.
-/

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46LineGraph

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Kahn46LargeAux
open scoped BigOperators

section Basic

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma vertexDegree_le_maxDegree {H : Finset (Finset V)} {d : ℕ}
    (hd : maxDegree H = d) (v : V) : vertexDegree H v ≤ d := by
  rw [← hd]
  exact Finset.le_sup (f := fun u : V => vertexDegree H u) (Finset.mem_univ v)

/-- In the line graph, the degree of an edge `e` is at most `r * d`: every
neighbour of `e` contains a vertex of `e`, and each vertex of `e` lies in at
most `d` edges of `H`. -/
private lemma lineGraph_degree_le {H : Finset (Finset V)} {r d : ℕ}
    (hcard : ∀ e ∈ H, e.card ≤ r) (hd : maxDegree H = d)
    (e : {e // e ∈ H}) :
    (hyperLineGraph H).degree e ≤ r * d := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let N : Finset {f // f ∈ H} := (hyperLineGraph H).neighborFinset e
  have hsub : N.image Subtype.val ⊆
      e.1.biUnion (fun v => H.filter (fun f => v ∈ f)) := by
    intro f hf
    rw [Finset.mem_image] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    rw [SimpleGraph.mem_neighborFinset] at hg
    rw [hyperLineGraph_adj] at hg
    obtain ⟨v, hv⟩ := hg.2
    rw [Finset.mem_inter] at hv
    rw [Finset.mem_biUnion]
    exact ⟨v, hv.1, Finset.mem_filter.mpr ⟨g.2, hv.2⟩⟩
  calc N.card
      = (N.image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (e.1.biUnion (fun v => H.filter (fun f => v ∈ f))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ e.1, (H.filter (fun f => v ∈ f)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ e.1, d := by
        exact Finset.sum_le_sum (fun v _ => vertexDegree_le_maxDegree hd v)
    _ = e.1.card * d := by simp
    _ ≤ r * d := Nat.mul_le_mul_right d (hcard e.1 e.2)

/-- Two distinct edges `x, y` have at most `d + r ^ 2` common neighbours in
the line graph: a common neighbour either contains the unique vertex of
`x ∩ y` (at most `d` such edges), or is determined by one vertex of `x` and
one vertex of `y` (at most `r ^ 2` vertex pairs, and at most one edge per pair
by linearity). -/
private lemma lineGraph_codegree_le {H : Finset (Finset V)} {r d : ℕ}
    (hlin : IsLinearHypergraph H) (hcard : ∀ e ∈ H, e.card ≤ r)
    (hd : maxDegree H = d) (x y : {e // e ∈ H}) (hxy : x ≠ y) :
    (Fintype.card ((hyperLineGraph H).commonNeighbors x y) : ℝ) ≤
      (d : ℝ) + (r : ℝ) ^ 2 := by
  classical
  let C : Finset {e // e ∈ H} := ((hyperLineGraph H).commonNeighbors x y).toFinset
  have hCcard : Fintype.card ((hyperLineGraph H).commonNeighbors x y) = C.card :=
    (Set.toFinset_card (s := (hyperLineGraph H).commonNeighbors x y)).symm
  have hCmem : ∀ z : {z // z ∈ C},
      (hyperLineGraph H).Adj x z.1 ∧ (hyperLineGraph H).Adj y z.1 := by
    intro z
    have hz : z.1 ∈ (hyperLineGraph H).commonNeighbors x y :=
      (Set.mem_toFinset).mp z.2
    exact (SimpleGraph.mem_commonNeighbors (hyperLineGraph H)
      (u := z.1) (v := x) (w := y)).mp hz
  let ax : {z // z ∈ C} → V := fun z =>
    (hyperLineGraph_adj.mp (hCmem z).1).2.choose
  have hax_mem : ∀ z : {z // z ∈ C}, ax z ∈ x.1 ∩ z.1.1 := fun z =>
    (hyperLineGraph_adj.mp (hCmem z).1).2.choose_spec
  let bx : {z // z ∈ C} → V := fun z =>
    (hyperLineGraph_adj.mp (hCmem z).2).2.choose
  have hbx_mem : ∀ z : {z // z ∈ C}, bx z ∈ y.1 ∩ z.1.1 := fun z =>
    (hyperLineGraph_adj.mp (hCmem z).2).2.choose_spec
  let A : Finset {z // z ∈ C} :=
    Finset.univ.filter (fun z => ax z = bx z)
  let B : Finset {z // z ∈ C} :=
    Finset.univ.filter (fun z => ax z ≠ bx z)
  have hpart : A.card + B.card = Fintype.card {z // z ∈ C} := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro z hzA hzB
      rw [Finset.mem_filter] at hzA hzB
      exact hzB.2 hzA.2
    have hunion : A ∪ B = (Finset.univ : Finset {z // z ∈ C}) := by
      ext z
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h : ax z = bx z
      · exact Or.inl h
      · exact Or.inr h
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hCsplit : A.card + B.card = C.card := by
    rw [hpart, Fintype.card_coe]
  -- Bound the part `B` where the chosen vertices of `x` and `y` differ.
  have hBcard : B.card ≤ r * r := by
    have hinj : Set.InjOn (fun z : {z // z ∈ C} => (ax z, bx z))
        (B : Set {z // z ∈ C}) := by
      intro z hz w hw hzw
      change z ∈ B at hz
      have hzB : ax z ≠ bx z := (Finset.mem_filter.mp hz).2
      have h_ax : ax z = ax w := congrArg Prod.fst hzw
      have h_bx : bx z = bx w := congrArg Prod.snd hzw
      apply Subtype.ext
      apply Subtype.ext
      by_contra hne
      have hlin_le : (z.1.1 ∩ w.1.1).card ≤ 1 := hlin z.1.2 w.1.2 hne
      have haz_z : ax z ∈ z.1.1 := (Finset.mem_inter.mp (hax_mem z)).2
      have haz_w : ax z ∈ w.1.1 := by
        rw [h_ax]
        exact (Finset.mem_inter.mp (hax_mem w)).2
      have hbz_z : bx z ∈ z.1.1 := (Finset.mem_inter.mp (hbx_mem z)).2
      have hbz_w : bx z ∈ w.1.1 := by
        rw [h_bx]
        exact (Finset.mem_inter.mp (hbx_mem w)).2
      have hsub_pair : ({ax z, bx z} : Finset V) ⊆ z.1.1 ∩ w.1.1 := by
        intro t ht
        rw [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨haz_z, haz_w⟩
        · exact Finset.mem_inter.mpr ⟨hbz_z, hbz_w⟩
      have hpair_card : ({ax z, bx z} : Finset V).card = 2 :=
        Finset.card_pair hzB
      have h2 : 2 ≤ (z.1.1 ∩ w.1.1).card := by
        rw [← hpair_card]
        exact Finset.card_le_card hsub_pair
      omega
    have hsub_prod : B.image (fun z : {z // z ∈ C} => (ax z, bx z)) ⊆
        x.1 ×ˢ y.1 := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨z, _hz, rfl⟩ := hp
      rw [Finset.mem_product]
      exact ⟨(Finset.mem_inter.mp (hax_mem z)).1,
        (Finset.mem_inter.mp (hbx_mem z)).1⟩
    calc B.card
        = (B.image (fun z : {z // z ∈ C} => (ax z, bx z))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (x.1 ×ˢ y.1).card := Finset.card_le_card hsub_prod
      _ = x.1.card * y.1.card := Finset.card_product _ _
      _ ≤ r * r := Nat.mul_le_mul (hcard x.1 x.2) (hcard y.1 y.2)
  -- Bound the part `A` where the chosen vertices coincide.
  have hAcard : A.card ≤ d := by
    by_cases hinter : (x.1 ∩ y.1).Nonempty
    · have hxy_ne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      have hcard_le_one : (x.1 ∩ y.1).card ≤ 1 := hlin x.2 y.2 hxy_ne
      have hcard_one : (x.1 ∩ y.1).card = 1 := by
        have : 0 < (x.1 ∩ y.1).card := Finset.card_pos.mpr hinter
        omega
      obtain ⟨v0, hv0⟩ := Finset.card_eq_one.mp hcard_one
      have hsubA : A.image (fun z : {z // z ∈ C} => z.1.1) ⊆
          H.filter (fun f => v0 ∈ f) := by
        intro f hf
        rw [Finset.mem_image] at hf
        obtain ⟨z, hz, rfl⟩ := hf
        have hzA : ax z = bx z := (Finset.mem_filter.mp hz).2
        have hax_x : ax z ∈ x.1 := (Finset.mem_inter.mp (hax_mem z)).1
        have hbx_y : bx z ∈ y.1 := (Finset.mem_inter.mp (hbx_mem z)).1
        have hmem : ax z ∈ x.1 ∩ y.1 :=
          Finset.mem_inter.mpr ⟨hax_x, by rw [hzA]; exact hbx_y⟩
        have hval : ax z = v0 := by
          have : ax z ∈ ({v0} : Finset V) := by simpa [hv0] using hmem
          exact Finset.mem_singleton.mp this
        have hv0_z : v0 ∈ z.1.1 := by
          have h := (Finset.mem_inter.mp (hax_mem z)).2
          rwa [hval] at h
        exact Finset.mem_filter.mpr ⟨z.1.2, hv0_z⟩
      have hinj_A : Function.Injective (fun z : {z // z ∈ C} => z.1.1) := by
        intro z w h
        exact Subtype.ext (Subtype.ext h)
      calc A.card
          = (A.image (fun z : {z // z ∈ C} => z.1.1)).card :=
            (Finset.card_image_of_injective _ hinj_A).symm
        _ ≤ (H.filter (fun f => v0 ∈ f)).card := Finset.card_le_card hsubA
        _ = vertexDegree H v0 := rfl
        _ ≤ d := vertexDegree_le_maxDegree hd v0
    · have hempty : x.1 ∩ y.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hinter
      have hAempty : A = ∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro z hz
        have hzA : ax z = bx z := (Finset.mem_filter.mp hz).2
        have hax_x : ax z ∈ x.1 := (Finset.mem_inter.mp (hax_mem z)).1
        have hbx_y : bx z ∈ y.1 := (Finset.mem_inter.mp (hbx_mem z)).1
        have hmem : ax z ∈ x.1 ∩ y.1 :=
          Finset.mem_inter.mpr ⟨hax_x, by rw [hzA]; exact hbx_y⟩
        rw [hempty] at hmem
        exact Finset.not_mem_empty _ hmem
      rw [hAempty]
      simp
  have hCcard_le : C.card ≤ d + r * r := by
    calc C.card = A.card + B.card := hCsplit.symm
      _ ≤ d + r * r := Nat.add_le_add hAcard hBcard
  have hnat : Fintype.card ((hyperLineGraph H).commonNeighbors x y) ≤ d + r * r := by
    rw [hCcard]
    exact hCcard_le
  have hreal : (Fintype.card ((hyperLineGraph H).commonNeighbors x y) : ℝ) ≤
      (d : ℝ) + (r : ℝ) * (r : ℝ) := by
    exact_mod_cast hnat
  have hr2 : (r : ℝ) * (r : ℝ) = (r : ℝ) ^ 2 := by ring
  linarith

end Basic

/-- Proof of `Kahn46LineGraphBounds`. -/
theorem kahn46_line_graph_bounds : Kahn46LineGraphBounds := by
  intro V _ _ H hlin r hcard d hd
  refine ⟨?_, ?_⟩
  · intro e
    exact lineGraph_degree_le hcard hd e
  · intro x y hxy
    exact lineGraph_codegree_le hlin hcard hd x y hxy

end ErdosFaberLovasz.Impl.Thm61.Kahn46LineGraph
