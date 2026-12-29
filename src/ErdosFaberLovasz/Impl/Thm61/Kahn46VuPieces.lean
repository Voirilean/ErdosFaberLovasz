import ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux

/-!
# Lemma 4.1: extracting the family of dense pieces

This file proves `ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux.DensePiecesTheorem`, the
dense piece extraction (Lemma 4.1) used by the revised proof of Proposition 3.1 in
Bradshaw--Methuku, *A proof of Vu's conjecture*.  It is the statement
`Vu.Revised.extracting_dense_pieces` of `Vu/RevisedPieces.lean` in
`methuku-git-hub/vu-list-coloring` (commit `8a54f935dfd47a17174ca3002a8373bd3ff49cc5`),
together with the auxiliary recursion `build_piece_family` of the same file, the core
extraction `exists_dense_core` and the induced mass `internalMass` of `Vu/DensePieces.lean`,
and the uncovered-graph bookkeeping of `Vu/PieceFamily.lean`.

For a graph `G` of maximum degree at most `D` and an error `lam > 0`, put `q = lam / 8`.  We
produce a family `F` of *pieces* such that

* every piece `P ∈ F` is nonempty, has `q * D ≤ |P| ≤ 2 * D` vertices, and each of its
  vertices has at least `q * D` neighbours inside `P`;
* the incidence budget `q * D * |F_x| ≤ deg (x)` holds for every vertex `x`, where
  `F_x = {P ∈ F | x ∈ P}`; in particular `|F_x| ≤ ⌈1/q⌉`;
* every rectangle `X × Y` with `|X|, |Y| ≤ D` carries at most `lam * D ^ 2` ordered edges that
  lie in no single piece.

## Proof

The construction is a well-founded recursion on the subgraph order.  If already every rectangle
carries at most `lam * D ^ 2` ordered edges, we take `F = ∅`.  Otherwise some rectangle
`X × Y` carries more, and the set `U = X ∪ Y`, of size at most `2 * D`, satisfies
`2 * (q * D) * |U| < internalMass G U`, where `internalMass G U` is twice the number of edges
induced by `U`.  Iterative deletion of the vertices having fewer than `q * D` neighbours inside
the current set yields a nonempty subset `P ⊆ U` all of whose vertices have at least `q * D`
neighbours in `P` (`exists_dense_core`).  We then recurse on the graph `uncoveredGraph G {P}`
of the edges that no member of `{P}` covers; it is a *strict* subgraph of `G`, because `P`
contains at least one edge, and adding `P` to the family obtained from the recursion gives the
claim: the size bounds are inherited from `U`, the incidence budget is the identity
`deg_J (x) + |N_G (x) ∩ P| = deg_G (x)` of `neighbor_card_after_removal`, and the rectangle
bound is inherited from the recursion through
`uncoveredGraph G (insert P F) = uncoveredGraph (uncoveredGraph G {P}) F`.
-/

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46VuPieces

open Finset
open ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux

/-! ### Bookkeeping for the uncovered graph -/

/-- Adjacency in the uncovered graph, unfolded. -/
private lemma uncoveredGraph_adj {V : Type*} (G : SimpleGraph V) (F : Finset (Finset V))
    (x y : V) :
    (uncoveredGraph G F).Adj x y ↔ (G.Adj x y ∧ ∀ P ∈ F, x ∈ P → y ∉ P) := Iff.rfl

/-- One extraction step: the edges of `P` are covered first. -/
private lemma uncovered_insert {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (P : Finset V) (F : Finset (Finset V)) :
    uncoveredGraph G (insert P F) = uncoveredGraph (uncoveredGraph G {P}) F := by
  ext x y
  simp only [uncoveredGraph, mem_insert, mem_singleton, forall_eq, or_imp, forall_and]
  tauto

/-- A subgraph has smaller degrees. -/
private lemma degree_subgraph {V : Type*} [Fintype V] [DecidableEq V] {J G : SimpleGraph V}
    (h : J ≤ G) (x : V) (instJ : Fintype ↥(J.neighborSet x))
    (instG : Fintype ↥(G.neighborSet x)) :
    @SimpleGraph.degree V J x instJ ≤ @SimpleGraph.degree V G x instG := by
  rw [← @SimpleGraph.card_neighborFinset_eq_degree V J x instJ,
    ← @SimpleGraph.card_neighborFinset_eq_degree V G x instG]
  refine Finset.card_le_card fun z hz => ?_
  refine (@SimpleGraph.mem_neighborFinset V G x instG z).mpr ?_
  exact h ((@SimpleGraph.mem_neighborFinset V J x instJ z).mp hz)

/-- `SimpleGraph.degree` does not depend on the `Fintype` instance on the neighbour set. -/
private lemma degree_inst {V : Type*} {G : SimpleGraph V} (x : V)
    (instA instB : Fintype ↥(G.neighborSet x)) :
    @SimpleGraph.degree V G x instA = @SimpleGraph.degree V G x instB := by
  have h : @SimpleGraph.neighborFinset V G x instA
      = @SimpleGraph.neighborFinset V G x instB := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset]
  rw [← @SimpleGraph.card_neighborFinset_eq_degree V G x instA,
    ← @SimpleGraph.card_neighborFinset_eq_degree V G x instB, h]

/-- Degree bounds transfer across `Fintype` instances on the neighbour set. -/
private lemma degree_le_transfer {V : Type*} {G : SimpleGraph V} (x : V)
    (instA instB : Fintype ↥(G.neighborSet x)) {D : ℕ}
    (h : @SimpleGraph.degree V G x instB ≤ D) :
    @SimpleGraph.degree V G x instA ≤ D := by
  rw [degree_inst x instA instB]
  exact h

/-- Splitting a finset by a predicate. -/
private lemma card_filter_add_card_filter_not' {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] [∀ x, Decidable (¬ p x)] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdis : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    simp only [Finset.disjoint_left, mem_filter]
    intro a ha hb
    exact hb.2 ha.2
  have hun : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext a
    by_cases h : p a <;> simp [h]
  rw [← card_union_of_disjoint hdis, hun]

/-- The degree budget removed by a single piece: the neighbours of `x` inside `P` are exactly
the `G`-neighbours of `x` that the uncovered graph loses. -/
private lemma neighbor_card_after_removal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (x : V) (hx : x ∈ P)
    [DecidableRel (uncoveredGraph G {P}).Adj] :
    ((uncoveredGraph G {P}).neighborFinset x).card + (P.filter (G.Adj x)).card
      = (G.neighborFinset x).card := by
  have hout : (uncoveredGraph G {P}).neighborFinset x
      = (G.neighborFinset x).filter (fun y => y ∉ P) := by
    ext y
    have h1 : y ∈ (uncoveredGraph G {P}).neighborFinset x ↔ (G.Adj x y ∧ y ∉ P) := by
      rw [SimpleGraph.mem_neighborFinset, uncoveredGraph_adj]
      constructor
      · rintro ⟨hadj, himp⟩
        exact ⟨hadj, himp P (Finset.mem_singleton_self P) hx⟩
      · rintro ⟨hadj, hyp⟩
        refine ⟨hadj, fun Q hQ _ => ?_⟩
        have hQ' : Q = P := Finset.mem_singleton.mp hQ
        rw [hQ']
        exact hyp
    rw [h1, mem_filter, SimpleGraph.mem_neighborFinset]
  have hin : P.filter (G.Adj x) = (G.neighborFinset x).filter (fun y => y ∈ P) := by
    ext y
    rw [mem_filter, mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [hout, hin, add_comm]
  exact card_filter_add_card_filter_not' _ _

/-! ### Induced edge mass and dense cores -/

/-- Twice the number of edges induced by `S`, counted as ordered incidences. -/
private noncomputable def internalMass {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℝ := ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then (1 : ℝ) else 0

/-- A row of the mass matrix is the internal degree. -/
private lemma row_mass {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (S : Finset V) :
    (∑ y ∈ S, if G.Adj x y then (1 : ℝ) else 0) = ((S.filter (G.Adj x)).card : ℝ) := by
  simp

/-- Removing one vertex subtracts exactly twice its internal degree. -/
private lemma internalMass_erase {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (x : V) (hx : x ∈ S) :
    internalMass G (S.erase x) + 2 * ((S.filter (G.Adj x)).card : ℝ) = internalMass G S := by
  have row (u : V) : (∑ v ∈ S.erase x, if G.Adj u v then (1 : ℝ) else 0)
      + (if G.Adj u x then (1 : ℝ) else 0) = ∑ v ∈ S, if G.Adj u v then (1 : ℝ) else 0 :=
    sum_erase_add _ _ hx
  have col : (∑ v ∈ S.erase x, if G.Adj v x then (1 : ℝ) else 0)
      = ∑ v ∈ S, if G.Adj x v then (1 : ℝ) else 0 := by
    have h1 : (∑ v ∈ S.erase x, if G.Adj v x then (1 : ℝ) else 0)
        = ∑ v ∈ S.erase x, if G.Adj x v then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : G.Adj v x
      · rw [if_pos hv, if_pos ((G.adj_comm v x).mp hv)]
      · rw [if_neg hv, if_neg fun h => hv ((G.adj_comm v x).mpr h)]
    rw [h1, ← row x]
    simp
  have h := sum_erase_add S (fun u => ∑ v ∈ S, if G.Adj u v then (1 : ℝ) else 0) hx
  have ht := Finset.sum_congr (s₁ := S.erase x) rfl (fun u _ => row u)
  rw [sum_add_distrib, col] at ht
  have hr : (∑ v ∈ S, if G.Adj x v then (1 : ℝ) else 0)
      = ((S.filter (G.Adj x)).card : ℝ) := row_mass G x S
  change (∑ u ∈ S.erase x, ∑ v ∈ S.erase x, if G.Adj u v then (1 : ℝ) else 0)
      + 2 * ((S.filter (G.Adj x)).card : ℝ)
      = ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (1 : ℝ) else 0
  rw [← hr]
  linarith only [ht, h]

/-- Iterative low-degree deletion: any finite set whose induced edge count exceeds `q` times
its size contains a nonempty `q`-core. -/
private theorem exists_dense_core {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℝ) (U : Finset V) (h : 2 * q * U.card < internalMass G U) :
    ∃ P ⊆ U, P.Nonempty ∧ ∀ x ∈ P, q ≤ ((P.filter (G.Adj x)).card : ℝ) := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases good : ∀ x ∈ U, q ≤ ((U.filter (G.Adj x)).card : ℝ)
    · by_cases hne : U.Nonempty
      · exact ⟨U, Subset.rfl, hne, good⟩
      · exfalso
        rw [Finset.not_nonempty_iff_eq_empty.mp hne] at h
        simp [internalMass] at h
    · push_neg at good
      obtain ⟨x, hx, hd⟩ := good
      have hmass := internalMass_erase G U x hx
      have hcard : ((U.erase x).card : ℝ) + 1 = (U.card : ℝ) := by
        exact_mod_cast card_erase_add_one hx
      have hsplit : 2 * q * (((U.erase x).card : ℝ) + 1)
          = 2 * q * ((U.erase x).card : ℝ) + 2 * q := by ring
      rw [← hcard, hsplit] at h
      have hless : 2 * q * ((U.erase x).card : ℝ) < internalMass G (U.erase x) := by
        linarith only [h, hmass, hd]
      obtain ⟨P, hP, hp, hr⟩ := ih _ (erase_ssubset hx) hless
      exact ⟨P, hP.trans (erase_subset x U), hp, hr⟩

/-! ### The recursion -/

/-- The well-founded recursion producing the piece family. -/
private theorem build_piece_family {V : Type*} [Fintype V] [DecidableEq V]
    (D : ℕ) (hD : 0 < D) (lam : ℝ) (hlam : 0 < lam) (G : SimpleGraph V) :
    (∀ (x : V) (inst : Fintype ↥(G.neighborSet x)),
      @SimpleGraph.degree V G x inst ≤ D) →
      ∃ F, PieceFamily G D (lam/8) (lam*D^2) F := by
  classical
  have hq : 0 < lam / 8 := div_pos hlam (by norm_num : (0:ℝ) < 8)
  have hlq : 0 ≤ lam / 8 := hq.le
  have hlm : 0 ≤ (lam/8) * (D : ℝ) := mul_nonneg hlq (Nat.cast_nonneg D)
  induction G using WellFoundedLT.induction with
  | ind G ih =>
    intro hdeg
    by_cases stop : ∀ X Y : Finset V, X.card ≤ D → Y.card ≤ D →
        (∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then (1:ℝ) else 0) ≤ lam*D^2
    · have hEq : ∀ x y : V, (if (uncoveredGraph G ∅).Adj x y then (1 : ℝ) else 0)
          = (if G.Adj x y then (1 : ℝ) else 0) := by
        intro x y
        have h : (uncoveredGraph G ∅).Adj x y ↔ G.Adj x y := by
          rw [uncoveredGraph_adj]
          constructor
          · intro hx
            exact hx.1
          · intro hx
            exact ⟨hx, fun Q hQ _ => absurd hQ (by simp)⟩
        by_cases hc : (uncoveredGraph G ∅).Adj x y
        · rw [if_pos hc, if_pos (h.mp hc)]
        · rw [if_neg hc, if_neg (fun h' => hc (h.mpr h'))]
      refine ⟨∅, by simp, by simp, ?_⟩
      intro X Y hX' hY'
      calc (∑ x ∈ X, ∑ y ∈ Y, if (uncoveredGraph G ∅).Adj x y then (1:ℝ) else 0)
          = ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then (1:ℝ) else 0 :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hEq x y
        _ ≤ lam * D^2 := stop X Y hX' hY'
    · push_neg at stop
      obtain ⟨X, Y, hX, hY, hmass⟩ := stop
      have hU : (X ∪ Y).card ≤ 2*D := (card_union_le X Y).trans (by omega)
      have hm : (∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then (1:ℝ) else 0)
          ≤ internalMass G (X ∪ Y) := by
        calc (∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then (1:ℝ) else 0)
            ≤ ∑ x ∈ X, ∑ y ∈ X ∪ Y, if G.Adj x y then (1:ℝ) else 0 := by
              refine Finset.sum_le_sum fun x _ => ?_
              exact sum_le_sum_of_subset_of_nonneg subset_union_right
                (fun y _ _ => by split <;> norm_num)
          _ ≤ ∑ x ∈ X ∪ Y, ∑ y ∈ X ∪ Y, if G.Adj x y then (1:ℝ) else 0 :=
            sum_le_sum_of_subset_of_nonneg subset_union_left
              (fun x _ _ => Finset.sum_nonneg fun y _ => by split <;> norm_num)
      have key : 2 * ((lam/8) * D) * ((X ∪ Y).card : ℝ) ≤ lam * D^2 := by
        have h1 : 2 * ((lam/8) * D) * ((X ∪ Y).card : ℝ) ≤ 2 * ((lam/8) * D) * (2 * D) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hU)
            (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hlm)
        have h2 : 2 * ((lam/8) * D) * (2 * D) = (lam/2) * D^2 := by ring
        have h3 : (lam/2) * D^2 ≤ lam * D^2 := by
          have hnn : 0 ≤ lam * (D:ℝ)^2 := mul_nonneg hlam.le (sq_nonneg (D:ℝ))
          have hsplit : (lam/2) * (D:ℝ)^2 = (lam * (D:ℝ)^2) / 2 := by ring
          rw [hsplit]
          linarith
        rw [h2] at h1
        exact h1.trans h3
      have hc : 2 * ((lam/8) * D) * ((X ∪ Y).card : ℝ) < internalMass G (X ∪ Y) :=
        key.trans_lt (hmass.trans_le hm)
      obtain ⟨P, hPU, hp, hcore⟩ := exists_dense_core G ((lam/8) * D) (X ∪ Y) hc
      have hle : uncoveredGraph G {P} ≤ G := fun _ _ h => h.1
      obtain ⟨u, hu⟩ := hp
      have hpos : 0 < (lam/8) * (D : ℝ) := mul_pos hq (Nat.cast_pos.mpr hD)
      have hmany : 0 < (P.filter (G.Adj u)).card := by
        exact_mod_cast hpos.trans_le (hcore u hu)
      obtain ⟨z, hz⟩ := card_pos.mp hmany
      have hjlt : uncoveredGraph G {P} < G := by
        show uncoveredGraph G {P} ≤ G ∧ ¬ G ≤ uncoveredGraph G {P}
        refine ⟨hle, fun h => ?_⟩
        have hAdj : (uncoveredGraph G {P}).Adj u z := h (mem_filter.mp hz).2
        exact (uncoveredGraph_adj G {P} u z).mp hAdj |>.2 P (mem_singleton_self P) hu
          (mem_filter.mp hz).1
      have hdegJ : ∀ (x : V) (instJ : Fintype ↥((uncoveredGraph G {P}).neighborSet x)),
          @SimpleGraph.degree V (uncoveredGraph G {P}) x instJ ≤ D := by
        intro x instJ
        exact (degree_subgraph hle x instJ inferInstance).trans (hdeg x inferInstance)
      obtain ⟨F, hF, hbudget, hnorm⟩ :=
        ih (uncoveredGraph G {P}) hjlt hdegJ
      have hb : ∀ x : V, (lam/8) * D * ((F.filter fun S => x ∈ S).card : ℝ)
          ≤ ((uncoveredGraph G {P}).neighborFinset x).card := by
        intro x
        have hb' := hbudget x
        rw [← SimpleGraph.card_neighborFinset_eq_degree (uncoveredGraph G {P}) x] at hb'
        exact hb'
      refine ⟨insert P F, ?_, ?_, ?_⟩
      · intro S hS
        rcases mem_insert.mp hS with rfl | hSF
        · refine ⟨⟨u, hu⟩, ?_, (card_le_card hPU).trans hU, hcore⟩
          exact (hcore u hu).trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
        · obtain ⟨hs, hlo, hhi, hmin⟩ := hF S hSF
          refine ⟨hs, hlo, hhi, ?_⟩
          intro y hy
          refine (hmin y hy).trans (Nat.cast_le.mpr (card_le_card ?_))
          intro z hz
          exact mem_filter.mpr ⟨(mem_filter.mp hz).1, hle (mem_filter.mp hz).2⟩
      · intro x
        by_cases hx : x ∈ P
        · have hfil : (insert P F).filter (fun S => x ∈ S)
              = insert P (F.filter fun S => x ∈ S) := by
            rw [filter_insert, if_pos hx]
          have hcard : (((insert P F).filter fun S => x ∈ S).card : ℝ)
              ≤ ((F.filter fun S => x ∈ S).card : ℝ) + 1 := by
            rw [hfil]
            exact_mod_cast card_insert_le P (F.filter fun S => x ∈ S)
          have hmul : (lam/8) * D * (((insert P F).filter fun S => x ∈ S).card : ℝ)
              ≤ (lam/8) * D * (((F.filter fun S => x ∈ S).card : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hcard hlm
          have hsplit : (lam/8) * D * (((F.filter fun S => x ∈ S).card : ℝ) + 1)
              = (lam/8) * D * ((F.filter fun S => x ∈ S).card : ℝ) + (lam/8) * D := by ring
          rw [hsplit] at hmul
          have hsum : (((uncoveredGraph G {P}).neighborFinset x).card : ℝ)
              + ((P.filter (G.Adj x)).card : ℝ) = ((G.neighborFinset x).card : ℝ) := by
            have hrem := neighbor_card_after_removal G P x hx
            exact_mod_cast hrem
          have hdegR : ((G.neighborFinset x).card : ℝ) = ((G.degree x : ℕ) : ℝ) := by
            rw [SimpleGraph.card_neighborFinset_eq_degree G x]
          calc (lam/8) * D * (((insert P F).filter fun S => x ∈ S).card : ℝ)
              ≤ (lam/8) * D * ((F.filter fun S => x ∈ S).card : ℝ) + (lam/8) * D := hmul
            _ ≤ ((uncoveredGraph G {P}).neighborFinset x).card
                  + ((P.filter (G.Adj x)).card : ℝ) := add_le_add (hb x) (hcore x hx)
            _ = ((G.neighborFinset x).card : ℝ) := hsum
            _ = ((G.degree x : ℕ) : ℝ) := hdegR
        · have hfil : (insert P F).filter (fun S => x ∈ S)
              = F.filter fun S => x ∈ S := by
            rw [filter_insert, if_neg hx]
          have hdegR : ((G.neighborFinset x).card : ℝ) = ((G.degree x : ℕ) : ℝ) := by
            rw [SimpleGraph.card_neighborFinset_eq_degree G x]
          have hsub : ((uncoveredGraph G {P}).neighborFinset x).card
              ≤ ((G.neighborFinset x).card) := by
            have hsub' : (uncoveredGraph G {P}).degree x ≤ G.degree x :=
              degree_subgraph hle x _ _
            rw [← SimpleGraph.card_neighborFinset_eq_degree (uncoveredGraph G {P}) x,
              ← SimpleGraph.card_neighborFinset_eq_degree G x] at hsub'
            exact hsub'
          calc (lam/8) * D * (((insert P F).filter fun S => x ∈ S).card : ℝ)
              = (lam/8) * D * ((F.filter fun S => x ∈ S).card : ℝ) := by rw [hfil]
            _ ≤ ((uncoveredGraph G {P}).neighborFinset x).card := hb x
            _ ≤ ((G.neighborFinset x).card : ℝ) := by exact_mod_cast hsub
            _ = ((G.degree x : ℕ) : ℝ) := hdegR
      · intro X' Y' hX' hY'
        have hEq : ∀ x y : V, (if (uncoveredGraph G (insert P F)).Adj x y then (1 : ℝ) else 0)
            = (if (uncoveredGraph (uncoveredGraph G {P}) F).Adj x y then (1 : ℝ) else 0) := by
          intro x y
          have h : (uncoveredGraph G (insert P F)).Adj x y
              ↔ (uncoveredGraph (uncoveredGraph G {P}) F).Adj x y := by
            rw [uncovered_insert G P F]
          by_cases hc : (uncoveredGraph G (insert P F)).Adj x y
          · rw [if_pos hc, if_pos (h.mp hc)]
          · rw [if_neg hc, if_neg (fun h' => hc (h.mpr h'))]
        calc (∑ x ∈ X', ∑ y ∈ Y', if (uncoveredGraph G (insert P F)).Adj x y then (1:ℝ) else 0)
            = ∑ x ∈ X', ∑ y ∈ Y',
                if (uncoveredGraph (uncoveredGraph G {P}) F).Adj x y then (1:ℝ) else 0 :=
              Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hEq x y
          _ ≤ lam * D^2 := hnorm X' Y' hX' hY'

/-- Lemma 4.1: extracting the dense piece family. -/
theorem extracting_dense_pieces :
    ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux.DensePiecesTheorem := by
  classical
  intro V instFV instDE G instDR D hdeg lam hlam
  dsimp only
  have hd : ∀ (x : V) (inst : Fintype ↥(G.neighborSet x)),
      @SimpleGraph.degree V G x inst ≤ D :=
    fun x inst => degree_le_transfer x inst _ (hdeg x)
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have hno (x y : V) : ¬ G.Adj x y := by
      intro hadj
      have hmem : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hadj
      have hpos : 0 < (G.neighborFinset x).card := card_pos.mpr ⟨y, hmem⟩
      have hdegx : (G.neighborFinset x).card ≤ 0 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree G x]
        exact hd x _
      exact (not_lt_of_ge hdegx) hpos
    have hEq : ∀ x y : V, (if (uncoveredGraph G ∅).Adj x y then (1 : ℝ) else 0)
        = (if G.Adj x y then (1 : ℝ) else 0) := by
      intro x y
      have h : ¬ (uncoveredGraph G ∅).Adj x y := by
        rw [uncoveredGraph_adj]
        rintro ⟨h1, _⟩
        exact hno x y h1
      rw [if_neg h, if_neg (hno x y)]
    refine ⟨∅, ⟨by simp, by simp, ?_⟩, by simp⟩
    intro X Y _ _
    have hzero : (∑ x ∈ X, ∑ y ∈ Y, if (uncoveredGraph G ∅).Adj x y then (1:ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      rw [hEq x y, if_neg (hno x y)]
    rw [hzero]
    simp
  · obtain ⟨F, hF⟩ := build_piece_family D hD lam hlam G hd
    refine ⟨F, hF, ?_⟩
    intro x
    have hq : 0 < lam / 8 := div_pos hlam (by norm_num : (0:ℝ) < 8)
    have hp : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
    have hb := (hF.2.1 x).trans (Nat.cast_le.mpr (hd x _))
    have hsplit : ((lam/8) * ((F.filter fun P => x ∈ P).card : ℝ)) * (D : ℝ)
        = (lam/8) * (D : ℝ) * ((F.filter fun P => x ∈ P).card : ℝ) := by ring
    have h2 : ((lam/8) * ((F.filter fun P => x ∈ P).card : ℝ)) * (D : ℝ) ≤ 1 * (D : ℝ) := by
      rw [hsplit, one_mul]
      exact hb
    have h1 : (lam/8) * ((F.filter fun P => x ∈ P).card : ℝ) ≤ 1 :=
      (mul_le_mul_iff_of_pos_right hp).mp h2
    have ha : ((F.filter fun P => x ∈ P).card : ℝ) ≤ 1 / (lam / 8) := by
      apply (le_div_iff₀ hq).mpr
      rw [mul_comm]
      exact h1
    exact Nat.cast_le.mp (ha.trans (Nat.le_ceil _))

end ErdosFaberLovasz.Impl.Thm61.Kahn46VuPieces
