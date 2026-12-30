import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux

/-!
# Lemma 3.4 of Osthus–Staden (corrected): degree bounds for reduced digraphs

We prove `ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux.Lemma34FixedStatement`
by double counting the arcs of the pure digraph `G'` out of (and, by arc reversal,
into) each cluster `P.cl i` of the equal partition `P`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.L34.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private def rev (D : Finset (V × V)) : Finset (V × V) :=
  D.image Prod.swap

private lemma rev_subset_rev {G' G : Finset (V × V)} (h : G' ⊆ G) : rev G' ⊆ rev G :=
  Finset.image_subset_image h

private lemma dOut_rev (D : Finset (V × V)) (v : V) :
    dOut (rev D) v = dIn D v := by
  unfold dOut dIn rev
  rw [Finset.filter_image, Finset.card_image_of_injective _ Prod.swap_injective]
  rfl

private lemma pairArcCard_rev (D : Finset (V × V)) (A B : Finset V) :
    pairArcCard (rev D) A B = pairArcCard D B A := by
  unfold pairArcCard rev
  rw [Finset.filter_image, Finset.card_image_of_injective _ Prod.swap_injective]
  congr 1
  ext a
  simp [and_comm]

private lemma pairDensity_rev (D : Finset (V × V)) (A B : Finset V) :
    pairDensity (rev D) A B = pairDensity D B A := by
  unfold pairDensity
  rw [pairArcCard_rev, mul_comm]

private lemma isEpsRegular_rev (ε : ℝ) (D : Finset (V × V)) (A B : Finset V) :
    IsEpsRegular ε (rev D) A B ↔ IsEpsRegular ε D B A := by
  constructor
  · intro h X Y hXB hYA hX hY
    have := h Y X hYA hXB hY hX
    rwa [pairDensity_rev, pairDensity_rev] at this
  · intro h X Y hXA hYB hX hY
    rw [pairDensity_rev, pairDensity_rev]
    exact h Y X hYB hXA hY hX

private lemma dOut_reducedHighGraph_rev (ε d' : ℝ) {L m : ℕ}
    (P : EqualPartition V L m) (G' : Finset (V × V)) (i : Fin L) :
    dOut (reducedHighGraph ε d' P (rev G')) i = dIn (reducedHighGraph ε d' P G') i := by
  classical
  unfold dOut dIn reducedHighGraph
  refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨⟨hne, hreg, hdens⟩, rfl⟩
    refine ⟨⟨hne.symm, (isEpsRegular_rev _ _ _ _).mp hreg, ?_⟩, rfl⟩
    rwa [pairDensity_rev] at hdens
  · intro p1 _ p2 _ hEq
    exact Prod.swap_injective hEq
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨⟨hne, hreg, hdens⟩, hp2⟩
    refine ⟨p.swap, ?_, Prod.swap_swap p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
    refine ⟨⟨hne.symm, (isEpsRegular_rev _ _ _ _).mpr hreg, ?_⟩, hp2⟩
    rwa [pairDensity_rev]

private lemma mdOut_reducedMultiOf_rev (ε β δ : ℝ) {L m : ℕ}
    (P : EqualPartition V L m) (G' : Finset (V × V)) (i : Fin L) :
    mdOut (reducedMultiOf ε β δ P (rev G')) i = mdIn (reducedMultiOf ε β δ P G') i := by
  classical
  unfold mdOut mdIn reducedMultiOf
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [pairDensity_rev, isEpsRegular_rev, ne_comm]

private lemma pairArcCard_le_mul (D : Finset (V × V)) (A B : Finset V) :
    pairArcCard D A B ≤ A.card * B.card := by
  unfold pairArcCard
  have hsub : D.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B) ⊆ A ×ˢ B := by
    intro a ha
    rw [Finset.mem_filter] at ha
    exact Finset.mem_product.mpr ha.2
  calc (D.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B)).card
      ≤ (A ×ˢ B).card := Finset.card_le_card hsub
    _ = A.card * B.card := Finset.card_product A B

private lemma pairDensity_nonneg (D : Finset (V × V)) (A B : Finset V) :
    0 ≤ pairDensity D A B := by
  unfold pairDensity
  positivity

private lemma pairDensity_le_one (D : Finset (V × V)) (A B : Finset V) :
    pairDensity D A B ≤ 1 := by
  unfold pairDensity
  by_cases h0 : (A.card : ℝ) * (B.card : ℝ) = 0
  · rw [h0, div_zero]; norm_num
  · have hpos : 0 < (A.card : ℝ) * (B.card : ℝ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [div_le_one hpos]
    exact_mod_cast pairArcCard_le_mul D A B

private lemma card_eq_exc_add_clusters {L m : ℕ} (P : EqualPartition V L m) :
    Fintype.card V = P.exc.card + L * m := by
  have huniv : (Finset.univ : Finset V) =
      P.exc ∪ (Finset.univ : Finset (Fin L)).biUnion P.cl := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion,
      EqualPartition.exc, EqualPartition.cl, Finset.mem_filter, true_and, true_iff]
    cases h : P.color v with
    | none => left; rfl
    | some j => right; exact ⟨j, rfl⟩
  have hdisj_exc : Disjoint P.exc ((Finset.univ : Finset (Fin L)).biUnion P.cl) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [EqualPartition.exc, Finset.mem_filter, Finset.mem_univ, true_and] at hv1
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
      EqualPartition.cl, Finset.mem_filter] at hv2
    rcases hv2 with ⟨j, hj⟩
    rw [hv1] at hj
    exact Option.noConfusion hj
  have hdisj_cl : ((Finset.univ : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint P.cl := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    rw [hvi] at hvj
    exact hij (Option.some.inj hvj)
  calc Fintype.card V
      = (Finset.univ : Finset V).card := rfl
    _ = (P.exc ∪ (Finset.univ : Finset (Fin L)).biUnion P.cl).card := by rw [huniv]
    _ = P.exc.card + ((Finset.univ : Finset (Fin L)).biUnion P.cl).card :=
        Finset.card_union_of_disjoint hdisj_exc
    _ = P.exc.card + ∑ j : Fin L, (P.cl j).card := by
        rw [Finset.card_biUnion hdisj_cl]
    _ = P.exc.card + L * m := by
        have : ∑ j : Fin L, (P.cl j).card = L * m := by
          simp [EqualPartition.cl, P.hcard]
        rw [this]

private lemma sum_dOut_cl {L m : ℕ} (P : EqualPartition V L m) (G' : Finset (V × V))
    (i : Fin L)
    (hno_intra : ∀ a ∈ G', a.1 ∈ P.cl i → a.2 ∈ P.cl i → False) :
    ∑ v ∈ P.cl i, dOut G' v =
      pairArcCard G' (P.cl i) P.exc +
        ∑ j ∈ Finset.univ.erase i, pairArcCard G' (P.cl i) (P.cl j) := by
  have hLHS : ∑ v ∈ P.cl i, dOut G' v = (G'.filter (fun a => a.1 ∈ P.cl i)).card := by
    have heq : G'.filter (fun a => a.1 ∈ P.cl i) =
        (P.cl i).biUnion (fun v => G'.filter (fun a => a.1 = v)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro ⟨ha, h1⟩; exact ⟨a.1, h1, ha, rfl⟩
      · rintro ⟨v, hv, ha, rfl⟩; exact ⟨ha, hv⟩
    have hdisj : ((P.cl i) : Set V).PairwiseDisjoint (fun v => G'.filter (fun a => a.1 = v)) := by
      intro u _ w _ huw
      rw [Function.onFun, Finset.disjoint_left]
      intro a hau haw
      simp only [Finset.mem_filter] at hau haw
      exact huw (hau.2.symm.trans haw.2)
    rw [heq, Finset.card_biUnion hdisj]
    rfl
  rw [hLHS]
  let S := G'.filter (fun a => a.1 ∈ P.cl i)
  let Sexc := G'.filter (fun a => a.1 ∈ P.cl i ∧ a.2 ∈ P.exc)
  let Scl : Fin L → Finset (V × V) := fun j => G'.filter (fun a => a.1 ∈ P.cl i ∧ a.2 ∈ P.cl j)
  have hpart : S = Sexc ∪ (Finset.univ.erase i).biUnion Scl := by
    ext a
    simp only [S, Sexc, Scl, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_univ, and_true, EqualPartition.exc, EqualPartition.cl, true_and]
    constructor
    · rintro ⟨ha, h1⟩
      cases h2 : P.color a.2 with
      | none => left; exact ⟨ha, h1, rfl⟩
      | some j =>
        right
        have hji : j ≠ i := by
          intro hEq
          subst hEq
          exact hno_intra a ha (by simpa [EqualPartition.cl] using h1) (by simpa [EqualPartition.cl] using h2)
        exact ⟨j, hji, ha, h1, rfl⟩
    · rintro (⟨ha, h1, _⟩ | ⟨_, _, ha, h1, _⟩)
      · exact ⟨ha, h1⟩
      · exact ⟨ha, h1⟩
  have hdisj1 : Disjoint Sexc ((Finset.univ.erase i).biUnion Scl) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Sexc, EqualPartition.exc, Finset.mem_filter, Finset.mem_univ, true_and] at ha1
    simp only [Scl, EqualPartition.cl, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
      and_true, Finset.mem_filter, true_and] at ha2
    rcases ha2 with ⟨j, _, _, _, hj⟩
    rw [ha1.2.2] at hj
    exact Option.noConfusion hj
  have hdisj2 : ((Finset.univ.erase i : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint Scl := by
    intro j1 _ j2 _ hj12
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Scl, EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
    rw [ha1.2.2] at ha2
    exact hj12 (Option.some.inj ha2.2.2)
  change S.card = _
  rw [hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_biUnion hdisj2]
  rfl

private lemma dOut_reducedHighGraph_eq (ε d' : ℝ) {L m : ℕ}
    (P : EqualPartition V L m) (G' : Finset (V × V)) (i : Fin L)
    (hreg : ∀ j : Fin L, i ≠ j → IsEpsRegular ε G' (P.cl i) (P.cl j)) :
    dOut (reducedHighGraph ε d' P G') i =
      ((Finset.univ.erase i).filter (fun j => d' ≤ pairDensity G' (P.cl i) (P.cl j))).card := by
  classical
  unfold dOut reducedHighGraph
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true] at hp ⊢
    rcases hp with ⟨⟨hne, _, hdens⟩, rfl⟩
    exact ⟨hne.symm, hdens⟩
  · intro p1 hp1 p2 hp2 hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact Prod.ext (hp1.2.trans hp2.2.symm) hEq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj
    refine ⟨(i, j), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact ⟨hj.1.symm, hreg j hj.1.symm, hj.2⟩

private lemma mdOut_reducedMultiOf_eq (ε β δ : ℝ) {L m : ℕ}
    (P : EqualPartition V L m) (G' : Finset (V × V)) (i : Fin L)
    (hreg : ∀ j : Fin L, i ≠ j → IsEpsRegular ε G' (P.cl i) (P.cl j)) :
    mdOut (reducedMultiOf ε β δ P G') i =
      ∑ j ∈ (Finset.univ.erase i).filter (fun j => δ ≤ pairDensity G' (P.cl i) (P.cl j)),
        Nat.floor (pairDensity G' (P.cl i) (P.cl j) / β) := by
  classical
  unfold mdOut reducedMultiOf
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  constructor
  · rintro ⟨hne, _, hdens⟩
    exact ⟨hne.symm, hdens⟩
  · rintro ⟨hne, hdens⟩
    exact ⟨hne.symm, hreg j hne.symm, hdens⟩

private lemma out_bounds
    (ε β d d' c1 c2 : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hβ0 : 0 < β)
    (hd0 : 0 < d) (hdd' : d ≤ d')
    (hβd : β ≤ d) (hd'c1 : d' ≤ c1 / 4) (hc20 : 0 ≤ c2) (hc2ε : c2 + 2 * ε ≤ 1)
    (hβ2εd : β + 2 * ε ≤ d) (hd2ε2d' : d + 2 * ε ≤ 2 * d')
    (n : ℕ) (hn3 : 3 ≤ n)
    (hcardV : Fintype.card V = n)
    (L m : ℕ) (P : EqualPartition V L m) (G G' : Finset (V × V))
    (hL1 : 1 ≤ L)
    (hexc : (P.exc.card : ℝ) ≤ ε * (n : ℝ))
    (hsub : G' ⊆ G)
    (hmin : ∀ v : V, c1 * (n : ℝ) ≤ (dOut G v : ℝ))
    (hmax : ∀ v : V, (dOut G v : ℝ) ≤ c2 * (n : ℝ))
    (hloss : ∀ v : V, (dOut G v : ℝ) - (d + ε) * (n : ℝ) < (dOut G' v : ℝ))
    (hno_intra : ∀ i : Fin L, ∀ a ∈ G', a.1 ∈ P.cl i → a.2 ∈ P.cl i → False)
    (hreg : ∀ i j : Fin L, i ≠ j →
      IsEpsRegular ε G' (P.cl i) (P.cl j) ∧
        (pairDensity G' (P.cl i) (P.cl j) = 0 ∨
          d ≤ pairDensity G' (P.cl i) (P.cl j))) :
    (∀ i : Fin L, (c1 - 3 * d') * (L : ℝ) ≤ (dOut (reducedHighGraph ε d' P G') i : ℝ)) ∧
    (∀ i : Fin L, (c1 - 4 * d') * ((L : ℝ) / β) ≤ (mdOut (reducedMultiOf ε β d' P G') i : ℝ)) ∧
    (∀ i : Fin L, (mdOut (reducedMultiOf ε β d' P G') i : ℝ) ≤ (c2 + 2 * ε) * ((L : ℝ) / β)) ∧
    (∀ i : Fin L, (c1 - 4 * d) * ((L : ℝ) / β) ≤ (mdOut (reducedMultiOf ε β d P G') i : ℝ)) ∧
    (∀ i : Fin L, (mdOut (reducedMultiOf ε β d P G') i : ℝ) ≤ (c2 + 2 * ε) * ((L : ℝ) / β)) := by
  classical
  have hpart_nat : n = P.exc.card + L * m := by
    rw [← hcardV]; exact card_eq_exc_add_clusters P
  have hpart_real : (n : ℝ) = (P.exc.card : ℝ) + (L : ℝ) * (m : ℝ) := by
    exact_mod_cast hpart_nat
  have hLm_le : (L : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have : (0 : ℝ) ≤ (P.exc.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hLm_ge : (1 - ε) * (n : ℝ) ≤ (L : ℝ) * (m : ℝ) := by
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have hLm_pos : (0 : ℝ) < (L : ℝ) * (m : ℝ) := by
      have : 0 < (1 - ε) * (n : ℝ) := mul_pos (by linarith) hn_pos
      linarith
    exact pos_of_mul_pos_right hLm_pos (le_of_lt hL_pos)
  have hm2_pos : (0 : ℝ) < (m : ℝ) * (m : ℝ) := mul_pos hm_pos hm_pos
  -- Weighted out-degree bounds for each cluster i
  have hW_bounds : ∀ i : Fin L,
      (c1 - d - 2 * ε) * (L : ℝ) ≤
        ∑ j ∈ Finset.univ.erase i, pairDensity G' (P.cl i) (P.cl j) ∧
      ∑ j ∈ Finset.univ.erase i, pairDensity G' (P.cl i) (P.cl j) ≤
        (c2 + 2 * ε) * (L : ℝ) := by
    intro i
    have hcli : (P.cl i).card = m := P.hcard i
    have hsum_eq :
        (∑ v ∈ P.cl i, (dOut G' v : ℝ)) =
          (pairArcCard G' (P.cl i) P.exc : ℝ) +
            ∑ j ∈ Finset.univ.erase i, (pairArcCard G' (P.cl i) (P.cl j) : ℝ) := by
      exact_mod_cast sum_dOut_cl P G' i (hno_intra i)
    have hW_eq :
        ∑ j ∈ Finset.univ.erase i, pairDensity G' (P.cl i) (P.cl j) =
          (∑ j ∈ Finset.univ.erase i, (pairArcCard G' (P.cl i) (P.cl j) : ℝ)) /
            ((m : ℝ) * (m : ℝ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro j _
      unfold pairDensity
      have hj : (P.cl j).card = m := P.hcard j
      rw [hcli, hj]
    rw [hW_eq]
    constructor
    · -- Lower bound
      have hdeg_lb : ∀ v ∈ P.cl i, (c1 - d - ε) * (n : ℝ) ≤ (dOut G' v : ℝ) := by
        intro v _
        have h1 := hmin v
        have h2 := hloss v
        linarith
      have hsum_lb : (m : ℝ) * ((c1 - d - ε) * (n : ℝ)) ≤ ∑ v ∈ P.cl i, (dOut G' v : ℝ) := by
        calc (m : ℝ) * ((c1 - d - ε) * (n : ℝ))
            = ∑ _v ∈ P.cl i, (c1 - d - ε) * (n : ℝ) := by
              rw [Finset.sum_const, hcli, nsmul_eq_mul]
          _ ≤ ∑ v ∈ P.cl i, (dOut G' v : ℝ) := Finset.sum_le_sum hdeg_lb
      have hexc_ub : (pairArcCard G' (P.cl i) P.exc : ℝ) ≤ (m : ℝ) * (ε * (n : ℝ)) := by
        have h1 : (pairArcCard G' (P.cl i) P.exc : ℝ) ≤ ((P.cl i).card : ℝ) * (P.exc.card : ℝ) := by
          exact_mod_cast pairArcCard_le_mul G' (P.cl i) P.exc
        rw [hcli] at h1
        have h2 : (m : ℝ) * (P.exc.card : ℝ) ≤ (m : ℝ) * (ε * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hexc (le_of_lt hm_pos)
        linarith
      have hcross_lb :
          (c1 - d - 2 * ε) * ((m : ℝ) * (n : ℝ)) ≤
            ∑ j ∈ Finset.univ.erase i, (pairArcCard G' (P.cl i) (P.cl j) : ℝ) := by
        linarith
      have hc1_pos : 0 ≤ c1 - d - 2 * ε := by linarith
      have hLm_mul :
          (c1 - d - 2 * ε) * (L : ℝ) * ((m : ℝ) * (m : ℝ)) ≤
            (c1 - d - 2 * ε) * ((m : ℝ) * (n : ℝ)) := by
        have h1 : (L : ℝ) * (m : ℝ) * (m : ℝ) ≤ (n : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hLm_le (le_of_lt hm_pos)
        have h2 := mul_le_mul_of_nonneg_left h1 hc1_pos
        linarith
      rw [le_div_iff₀ hm2_pos]
      linarith
    · -- Upper bound
      have hdeg_ub : ∀ v ∈ P.cl i, (dOut G' v : ℝ) ≤ c2 * (n : ℝ) := by
        intro v _
        have hle : dOut G' v ≤ dOut G v :=
          Finset.card_le_card (Finset.filter_subset_filter _ hsub)
        have hleR : (dOut G' v : ℝ) ≤ (dOut G v : ℝ) := by exact_mod_cast hle
        exact le_trans hleR (hmax v)
      have hsum_ub : ∑ v ∈ P.cl i, (dOut G' v : ℝ) ≤ (m : ℝ) * (c2 * (n : ℝ)) := by
        calc ∑ v ∈ P.cl i, (dOut G' v : ℝ)
            ≤ ∑ _v ∈ P.cl i, c2 * (n : ℝ) := Finset.sum_le_sum hdeg_ub
          _ = (m : ℝ) * (c2 * (n : ℝ)) := by
              rw [Finset.sum_const, hcli, nsmul_eq_mul]
      have hexc_nn : (0 : ℝ) ≤ (pairArcCard G' (P.cl i) P.exc : ℝ) := Nat.cast_nonneg _
      have hcross_ub :
          ∑ j ∈ Finset.univ.erase i, (pairArcCard G' (P.cl i) (P.cl j) : ℝ) ≤
            (m : ℝ) * (c2 * (n : ℝ)) := by
        linarith
      have hcoeff : c2 ≤ (c2 + 2 * ε) * (1 - ε) := by
        have : 0 ≤ ε * (2 - c2 - 2 * ε) := mul_nonneg (le_of_lt hε0) (by linarith)
        linarith
      have hstep : c2 * (n : ℝ) ≤ (c2 + 2 * ε) * ((L : ℝ) * (m : ℝ)) := by
        calc c2 * (n : ℝ)
            ≤ ((c2 + 2 * ε) * (1 - ε)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hcoeff (le_of_lt hn_pos)
          _ = (c2 + 2 * ε) * ((1 - ε) * (n : ℝ)) := by ring
          _ ≤ (c2 + 2 * ε) * ((L : ℝ) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hLm_ge (by linarith)
      rw [div_le_iff₀ hm2_pos]
      have hstep2 := mul_le_mul_of_nonneg_left hstep (le_of_lt hm_pos)
      linarith
  -- Now deduce all 5 bounds
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) reducedHighGraph out-degree lower bound
    intro i
    rw [dOut_reducedHighGraph_eq ε d' P G' i (fun j hij => (hreg i j hij).1)]
    let E := Finset.univ.erase i
    let Shigh := E.filter (fun j => d' ≤ pairDensity G' (P.cl i) (P.cl j))
    let Slow := E.filter (fun j => ¬ (d' ≤ pairDensity G' (P.cl i) (P.cl j)))
    have hsplit :
        ∑ j ∈ E, pairDensity G' (P.cl i) (P.cl j) =
          (∑ j ∈ Shigh, pairDensity G' (P.cl i) (P.cl j)) +
          (∑ j ∈ Slow, pairDensity G' (P.cl i) (P.cl j)) :=
      (Finset.sum_filter_add_sum_filter_not E (fun j => d' ≤ pairDensity G' (P.cl i) (P.cl j)) _).symm
    have hhigh_ub : ∑ j ∈ Shigh, pairDensity G' (P.cl i) (P.cl j) ≤ (Shigh.card : ℝ) := by
      calc ∑ j ∈ Shigh, pairDensity G' (P.cl i) (P.cl j)
          ≤ ∑ _j ∈ Shigh, (1 : ℝ) :=
            Finset.sum_le_sum (fun j _ => pairDensity_le_one G' (P.cl i) (P.cl j))
        _ = (Shigh.card : ℝ) := by simp
    have hlow_ub : ∑ j ∈ Slow, pairDensity G' (P.cl i) (P.cl j) ≤ d' * (L : ℝ) := by
      have h1 : ∑ j ∈ Slow, pairDensity G' (P.cl i) (P.cl j) ≤ (Slow.card : ℝ) * d' := by
        calc ∑ j ∈ Slow, pairDensity G' (P.cl i) (P.cl j)
            ≤ ∑ _j ∈ Slow, d' := Finset.sum_le_sum (fun j hj => by
              have := (Finset.mem_filter.mp hj).2; linarith)
          _ = (Slow.card : ℝ) * d' := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : Slow.card ≤ L := by
        calc Slow.card ≤ E.card := Finset.card_filter_le _ _
          _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.erase_subset _ _)
          _ = L := by simp
      have hcardR : (Slow.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcard
      have h2 : (Slow.card : ℝ) * d' ≤ (L : ℝ) * d' :=
        mul_le_mul_of_nonneg_right hcardR (by linarith)
      linarith
    have hW_lb := (hW_bounds i).1
    have hcoeff : (c1 - 3 * d') * (L : ℝ) ≤ (c1 - d - 2 * ε - d') * (L : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hL_pos)
    linarith
  · -- (2) reducedMultiOf d' out-degree lower bound
    intro i
    rw [mdOut_reducedMultiOf_eq ε β d' P G' i (fun j hij => (hreg i j hij).1)]
    let E := Finset.univ.erase i
    let Shigh := E.filter (fun j => d' ≤ pairDensity G' (P.cl i) (P.cl j))
    let Slow := E.filter (fun j => ¬ (d' ≤ pairDensity G' (P.cl i) (P.cl j)))
    have hsplit :
        ∑ j ∈ E, pairDensity G' (P.cl i) (P.cl j) =
          (∑ j ∈ Shigh, pairDensity G' (P.cl i) (P.cl j)) +
          (∑ j ∈ Slow, pairDensity G' (P.cl i) (P.cl j)) :=
      (Finset.sum_filter_add_sum_filter_not E (fun j => d' ≤ pairDensity G' (P.cl i) (P.cl j)) _).symm
    have hlow_ub : ∑ j ∈ Slow, pairDensity G' (P.cl i) (P.cl j) ≤ d' * (L : ℝ) := by
      have h1 : ∑ j ∈ Slow, pairDensity G' (P.cl i) (P.cl j) ≤ (Slow.card : ℝ) * d' := by
        calc ∑ j ∈ Slow, pairDensity G' (P.cl i) (P.cl j)
            ≤ ∑ _j ∈ Slow, d' := Finset.sum_le_sum (fun j hj => by
              have := (Finset.mem_filter.mp hj).2; linarith)
          _ = (Slow.card : ℝ) * d' := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : Slow.card ≤ L := by
        calc Slow.card ≤ E.card := Finset.card_filter_le _ _
          _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.erase_subset _ _)
          _ = L := by simp
      have hcardR : (Slow.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcard
      have h2 : (Slow.card : ℝ) * d' ≤ (L : ℝ) * d' :=
        mul_le_mul_of_nonneg_right hcardR (by linarith)
      linarith
    have hfloor_lb :
        (∑ j ∈ Shigh, pairDensity G' (P.cl i) (P.cl j)) / β - (Shigh.card : ℝ) ≤
          ((∑ j ∈ Shigh, Nat.floor (pairDensity G' (P.cl i) (P.cl j) / β) : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.sum_div]
      have hsub_eq :
          (∑ j ∈ Shigh, pairDensity G' (P.cl i) (P.cl j) / β) - (Shigh.card : ℝ) =
            ∑ j ∈ Shigh, (pairDensity G' (P.cl i) (P.cl j) / β - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsub_eq]
      refine Finset.sum_le_sum ?_
      intro j _
      have := Nat.lt_floor_add_one (pairDensity G' (P.cl i) (P.cl j) / β)
      linarith
    have hcard_high : (Shigh.card : ℝ) ≤ (L : ℝ) := by
      have : Shigh.card ≤ L := by
        calc Shigh.card ≤ E.card := Finset.card_filter_le _ _
          _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.erase_subset _ _)
          _ = L := by simp
      exact_mod_cast this
    have hW_lb := (hW_bounds i).1
    have hShigh_lb : (c1 - 3 * d') * (L : ℝ) ≤ ∑ j ∈ Shigh, pairDensity G' (P.cl i) (P.cl j) := by
      have hcoeff : (c1 - 3 * d') * (L : ℝ) ≤ (c1 - d - 2 * ε - d') * (L : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hL_pos)
      linarith
    have hdiv_lb :
        (c1 - 3 * d') * ((L : ℝ) / β) ≤ (∑ j ∈ Shigh, pairDensity G' (P.cl i) (P.cl j)) / β := by
      have := div_le_div_of_nonneg_right hShigh_lb (le_of_lt hβ0)
      linarith [mul_div_assoc (c1 - 3 * d') (L : ℝ) β]
    have hL_eq : (L : ℝ) = β * ((L : ℝ) / β) := by field_simp
    have hβ_le : β * ((L : ℝ) / β) ≤ d' * ((L : ℝ) / β) :=
      mul_le_mul_of_nonneg_right (le_trans hβd hdd') (div_nonneg (le_of_lt hL_pos) (le_of_lt hβ0))
    linarith
  · -- (3) reducedMultiOf d' out-degree upper bound
    intro i
    rw [mdOut_reducedMultiOf_eq ε β d' P G' i (fun j hij => (hreg i j hij).1)]
    let E := Finset.univ.erase i
    let Shigh := E.filter (fun j => d' ≤ pairDensity G' (P.cl i) (P.cl j))
    have hfloor_ub :
        ((∑ j ∈ Shigh, Nat.floor (pairDensity G' (P.cl i) (P.cl j) / β) : ℕ) : ℝ) ≤
          (∑ j ∈ Shigh, pairDensity G' (P.cl i) (P.cl j)) / β := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum ?_
      intro j _
      exact Nat.floor_le (div_nonneg (pairDensity_nonneg G' (P.cl i) (P.cl j)) (le_of_lt hβ0))
    have hsum_le :
        ∑ j ∈ Shigh, pairDensity G' (P.cl i) (P.cl j) ≤
          ∑ j ∈ E, pairDensity G' (P.cl i) (P.cl j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => pairDensity_nonneg G' (P.cl i) (P.cl j))
    have hW_ub := (hW_bounds i).2
    have hdiv_ub := div_le_div_of_nonneg_right (le_trans hsum_le hW_ub) (le_of_lt hβ0)
    linarith [mul_div_assoc (c2 + 2 * ε) (L : ℝ) β]
  · -- (4) reducedMultiOf d out-degree lower bound
    intro i
    rw [mdOut_reducedMultiOf_eq ε β d P G' i (fun j hij => (hreg i j hij).1)]
    let E := Finset.univ.erase i
    let Sd := E.filter (fun j => d ≤ pairDensity G' (P.cl i) (P.cl j))
    let S0 := E.filter (fun j => ¬ (d ≤ pairDensity G' (P.cl i) (P.cl j)))
    have hsplit :
        ∑ j ∈ E, pairDensity G' (P.cl i) (P.cl j) =
          (∑ j ∈ Sd, pairDensity G' (P.cl i) (P.cl j)) +
          (∑ j ∈ S0, pairDensity G' (P.cl i) (P.cl j)) :=
      (Finset.sum_filter_add_sum_filter_not E (fun j => d ≤ pairDensity G' (P.cl i) (P.cl j)) _).symm
    have hS0_zero : ∑ j ∈ S0, pairDensity G' (P.cl i) (P.cl j) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj
      rw [Finset.mem_filter] at hj
      have hne : i ≠ j := (Finset.mem_erase.mp hj.1).1.symm
      rcases (hreg i j hne).2 with h0 | hd_le
      · exact h0
      · exact (hj.2 hd_le).elim
    have hfloor_lb :
        (∑ j ∈ Sd, pairDensity G' (P.cl i) (P.cl j)) / β - (Sd.card : ℝ) ≤
          ((∑ j ∈ Sd, Nat.floor (pairDensity G' (P.cl i) (P.cl j) / β) : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.sum_div]
      have hsub_eq :
          (∑ j ∈ Sd, pairDensity G' (P.cl i) (P.cl j) / β) - (Sd.card : ℝ) =
            ∑ j ∈ Sd, (pairDensity G' (P.cl i) (P.cl j) / β - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsub_eq]
      refine Finset.sum_le_sum ?_
      intro j _
      have := Nat.lt_floor_add_one (pairDensity G' (P.cl i) (P.cl j) / β)
      linarith
    have hcard_d : (Sd.card : ℝ) ≤ (L : ℝ) := by
      have : Sd.card ≤ L := by
        calc Sd.card ≤ E.card := Finset.card_filter_le _ _
          _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.erase_subset _ _)
          _ = L := by simp
      exact_mod_cast this
    have hW_lb := (hW_bounds i).1
    have hSd_lb : (c1 - d - 2 * ε) * (L : ℝ) ≤ ∑ j ∈ Sd, pairDensity G' (P.cl i) (P.cl j) := by
      linarith
    have hdiv_lb :
        (c1 - d - 2 * ε) * ((L : ℝ) / β) ≤ (∑ j ∈ Sd, pairDensity G' (P.cl i) (P.cl j)) / β := by
      have := div_le_div_of_nonneg_right hSd_lb (le_of_lt hβ0)
      linarith [mul_div_assoc (c1 - d - 2 * ε) (L : ℝ) β]
    have hL_eq : (L : ℝ) = β * ((L : ℝ) / β) := by field_simp
    have hcoeff : (c1 - 4 * d) * ((L : ℝ) / β) ≤ (c1 - d - 2 * ε - β) * ((L : ℝ) / β) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (le_of_lt hL_pos) (le_of_lt hβ0))
    linarith
  · -- (5) reducedMultiOf d out-degree upper bound
    intro i
    rw [mdOut_reducedMultiOf_eq ε β d P G' i (fun j hij => (hreg i j hij).1)]
    let E := Finset.univ.erase i
    let Sd := E.filter (fun j => d ≤ pairDensity G' (P.cl i) (P.cl j))
    have hfloor_ub :
        ((∑ j ∈ Sd, Nat.floor (pairDensity G' (P.cl i) (P.cl j) / β) : ℕ) : ℝ) ≤
          (∑ j ∈ Sd, pairDensity G' (P.cl i) (P.cl j)) / β := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum ?_
      intro j _
      exact Nat.floor_le (div_nonneg (pairDensity_nonneg G' (P.cl i) (P.cl j)) (le_of_lt hβ0))
    have hsum_le :
        ∑ j ∈ Sd, pairDensity G' (P.cl i) (P.cl j) ≤
          ∑ j ∈ E, pairDensity G' (P.cl i) (P.cl j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => pairDensity_nonneg G' (P.cl i) (P.cl j))
    have hW_ub := (hW_bounds i).2
    have hdiv_ub := div_le_div_of_nonneg_right (le_trans hsum_le hW_ub) (le_of_lt hβ0)
    linarith [mul_div_assoc (c2 + 2 * ε) (L : ℝ) β]

end Helpers

/-- **Lemma 3.4 of Osthus–Staden (corrected)**: degree bounds for the reduced
digraph `R'` and reduced multidigraphs `R'(β)` and `R(β)`. -/
theorem lemma34_fixed : Lemma34FixedStatement := by
  intro ε β d d' c1 c2
    hε0 hε1 hβ0 _hβ1 hd0 hdd' _hd'1 hc10 hc1c2 _hc21
    _hεβ hβd hd'c1 hc2ε _h100εβ hβ2εd hd2ε2d'
  have hc20 : 0 ≤ c2 := le_trans (le_of_lt hc10) hc1c2
  refine ⟨1, 3, le_rfl, le_rfl, ?_⟩
  intro M' hM' n hn3 V _ _ hcardV L m P G G' hL hexc hsub hmin hmax hloss hno_intra hreg
  have hL1 : 1 ≤ L := le_trans hM' hL
  have hOut := out_bounds ε β d d' c1 c2
    hε0 hε1 hβ0 hd0 hdd' hβd hd'c1 hc20 hc2ε hβ2εd hd2ε2d'
    n hn3 hcardV L m P G G' hL1 hexc hsub
    (fun v => (hmin v).1) (fun v => (hmax v).1) (fun v => (hloss v).1)
    hno_intra hreg
  have hIn := out_bounds ε β d d' c1 c2
    hε0 hε1 hβ0 hd0 hdd' hβd hd'c1 hc20 hc2ε hβ2εd hd2ε2d'
    n hn3 hcardV L m P (rev G) (rev G') hL1 hexc (rev_subset_rev hsub)
    (fun v => by rw [dOut_rev]; exact (hmin v).2)
    (fun v => by rw [dOut_rev]; exact (hmax v).2)
    (fun v => by rw [dOut_rev, dOut_rev]; exact (hloss v).2)
    (fun i a ha h1 h2 => by
      rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
      exact hno_intra i b hb h2 h1)
    (fun i j hij => by
      have h := hreg j i hij.symm
      rw [isEpsRegular_rev, pairDensity_rev]
      exact h)
  rcases hOut with ⟨ho1, ho2, ho3, ho4, ho5⟩
  rcases hIn with ⟨hi1, hi2, hi3, hi4, hi5⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨ho1 i, by simpa [dOut_reducedHighGraph_rev] using hi1 i⟩
  · intro i
    exact ⟨ho2 i, by simpa [mdOut_reducedMultiOf_rev] using hi2 i⟩
  · intro i
    exact ⟨ho3 i, by simpa [mdOut_reducedMultiOf_rev] using hi3 i⟩
  · intro i
    exact ⟨ho4 i, by simpa [mdOut_reducedMultiOf_rev] using hi4 i⟩
  · intro i
    exact ⟨ho5 i, by simpa [mdOut_reducedMultiOf_rev] using hi5 i⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.L34.Main
