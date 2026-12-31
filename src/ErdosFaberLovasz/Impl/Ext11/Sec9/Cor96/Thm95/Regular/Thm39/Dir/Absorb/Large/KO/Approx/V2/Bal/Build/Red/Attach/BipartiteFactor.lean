import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L33.Flow

/-!
# Bipartite `(kap, D_bound)`-factor extraction

Given a bipartite digraph `G ⊆ A × B` with minimum left out-degree `dMin ≥ kap > 0`,
maximum right in-degree `dMax`, and capacity ratio `kap * dMax ≤ dMin * D_bound`,
we extract a subgraph `H ⊆ G` with exact left out-degree `kap` on `A` and
right in-degree at most `D_bound` on `B`.

The proof pads the left side with `slack = D_bound * |B| - kap * |A|` unit-demand
dummy vertices connected to all of `B`, verifies the Gale–Ore cut condition, and
invokes `exists_bipartite_degree_subgraph` from `Orient.L33.Flow`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Attach

open scoped BigOperators
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L33

private lemma cut_of_deg_ratio
    {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Nonempty X] [Nonempty Y]
    (E : Finset (X × Y)) (kap dMin dMax D_bound : ℕ)
    (hkap_pos : 0 < kap) (hdMin : kap ≤ dMin)
    (hdegL : ∀ x : X, dMin ≤ bdegL E x)
    (hdegR : ∀ y : Y, bdegR E y ≤ dMax)
    (hcap : kap * dMax ≤ dMin * D_bound)
    (S : Finset X) (T : Finset Y) :
    kap * S.card + D_bound * T.card ≤ D_bound * Fintype.card Y + crossCount E S T := by
  classical
  set Tc : Finset Y := Finset.univ \ T with hTc
  have hT_add : T.card + Tc.card = Fintype.card Y := by
    rw [hTc, Finset.card_sdiff (Finset.subset_univ T), Finset.card_univ]
    have hle : T.card ≤ Fintype.card Y := Finset.card_le_univ T
    omega
  have hLsum : dMin * S.card ≤ (E.filter (fun p => p.1 ∈ S)).card := by
    rw [← sum_bdegL_eq]
    calc dMin * S.card = ∑ _x ∈ S, dMin := by simp [mul_comm]
      _ ≤ ∑ x ∈ S, bdegL E x := Finset.sum_le_sum fun x _ => hdegL x
  have hsplit : (E.filter (fun p => p.1 ∈ S)).card = crossCount E S T + crossCount E S Tc := by
    unfold crossCount
    have hunion : E.filter (fun p => p.1 ∈ S) =
        E.filter (fun p => p.1 ∈ S ∧ p.2 ∈ T) ∪ E.filter (fun p => p.1 ∈ S ∧ p.2 ∈ Tc) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, hTc, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      tauto
    rw [hunion, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, hTc, Finset.mem_sdiff] at hp1 hp2
    exact hp2.2.2.2 hp1.2.2
  have hRsum : crossCount E S Tc ≤ dMax * Tc.card := by
    have hsub : E.filter (fun p => p.1 ∈ S ∧ p.2 ∈ Tc) ⊆ E.filter (fun p => p.2 ∈ Tc) := by
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.2⟩
    calc crossCount E S Tc
        ≤ (E.filter (fun p => p.2 ∈ Tc)).card := Finset.card_le_card hsub
      _ = ∑ y ∈ Tc, bdegR E y := (sum_bdegR_eq E Tc).symm
      _ ≤ ∑ _y ∈ Tc, dMax := Finset.sum_le_sum fun y _ => hdegR y
      _ = dMax * Tc.card := by simp [mul_comm]
  have hcore : dMin * S.card ≤ crossCount E S T + dMax * Tc.card := by omega
  have hmul : dMin * (kap * S.card) ≤ dMin * (crossCount E S T + D_bound * Tc.card) := by
    calc dMin * (kap * S.card)
        = kap * (dMin * S.card) := by ring
      _ ≤ kap * (crossCount E S T + dMax * Tc.card) := Nat.mul_le_mul_left kap hcore
      _ = kap * crossCount E S T + (kap * dMax) * Tc.card := by ring
      _ ≤ dMin * crossCount E S T + (dMin * D_bound) * Tc.card :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hdMin) (Nat.mul_le_mul_right _ hcap)
      _ = dMin * (crossCount E S T + D_bound * Tc.card) := by ring
  have hdMin_pos : 0 < dMin := lt_of_lt_of_le hkap_pos hdMin
  have hstep : kap * S.card ≤ crossCount E S T + D_bound * Tc.card :=
    Nat.le_of_mul_le_mul_left hmul hdMin_pos
  have hD_split : D_bound * Fintype.card Y = D_bound * T.card + D_bound * Tc.card := by
    rw [← hT_add, mul_add]
  omega

/-- Bipartite `(kap, D_bound)`-factor extraction on vertex sets `A, B`. -/
theorem exists_bipartite_kap_factor
    {V : Type} [Fintype V] [DecidableEq V]
    (A B : Finset V) (G : Finset (V × V))
    (hG : ∀ e ∈ G, e.1 ∈ A ∧ e.2 ∈ B)
    (kap dMin dMax D_bound : ℕ)
    (hkap_pos : 0 < kap) (hdMin : kap ≤ dMin)
    (hdegL : ∀ x ∈ A, dMin ≤ (G.filter (fun e => e.1 = x)).card)
    (hdegR : ∀ y ∈ B, (G.filter (fun e => e.2 = y)).card ≤ dMax)
    (hcap : kap * dMax ≤ dMin * D_bound) :
    ∃ H : Finset (V × V), H ⊆ G ∧
      (∀ x ∈ A, (H.filter (fun e => e.1 = x)).card = kap) ∧
      (∀ y ∈ B, (H.filter (fun e => e.2 = y)).card ≤ D_bound) := by
  classical
  by_cases hA_empty : A = ∅
  · refine ⟨∅, Finset.empty_subset G, ?_, ?_⟩
    · intro x hx; rw [hA_empty] at hx; exact absurd hx (Finset.not_mem_empty x)
    · intro y _; simp
  have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA_empty
  have hB_ne : B.Nonempty := by
    obtain ⟨x0, hx0⟩ := hA_ne
    have hpos : 0 < (G.filter (fun e => e.1 = x0)).card :=
      lt_of_lt_of_le hkap_pos (le_trans hdMin (hdegL x0 hx0))
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    exact ⟨e.2, (hG e (Finset.mem_filter.mp he).1).2⟩
  let X := {x : V // x ∈ A}
  let Y := {y : V // y ∈ B}
  haveI : Nonempty X := ⟨⟨hA_ne.choose, hA_ne.choose_spec⟩⟩
  haveI : Nonempty Y := ⟨⟨hB_ne.choose, hB_ne.choose_spec⟩⟩
  let E : Finset (X × Y) := Finset.univ.filter (fun p => (p.1.1, p.2.1) ∈ G)
  have hbdegL_eq : ∀ x : X, bdegL E x = (G.filter (fun e => e.1 = x.1)).card := by
    intro x
    unfold bdegL
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · intro p hp
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, congrArg Subtype.val hp.2⟩
    · intro p1 _ p2 _ heq
      exact Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (Subtype.ext (Prod.mk.inj heq).2)
    · intro e he
      rcases e with ⟨u, v⟩
      simp only [Finset.mem_filter] at he
      rcases he with ⟨heG, rfl⟩
      refine ⟨(x, ⟨v, (hG (x.1, v) heG).2⟩), ?_, rfl⟩
      simp [E, heG]
  have hbdegR_eq : ∀ y : Y, bdegR E y = (G.filter (fun e => e.2 = y.1)).card := by
    intro y
    unfold bdegR
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · intro p hp
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, congrArg Subtype.val hp.2⟩
    · intro p1 _ p2 _ heq
      exact Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (Subtype.ext (Prod.mk.inj heq).2)
    · intro e he
      rcases e with ⟨u, v⟩
      simp only [Finset.mem_filter] at he
      rcases he with ⟨heG, rfl⟩
      refine ⟨(⟨u, (hG (u, y.1) heG).1⟩, y), ?_, rfl⟩
      simp [E, heG]
  have hcutE : ∀ S : Finset X, ∀ T : Finset Y,
      kap * S.card + D_bound * T.card ≤ D_bound * Fintype.card Y + crossCount E S T :=
    cut_of_deg_ratio E kap dMin dMax D_bound hkap_pos hdMin
      (fun x => by rw [hbdegL_eq]; exact hdegL x.1 x.2)
      (fun y => by rw [hbdegR_eq]; exact hdegR y.1 y.2)
      hcap
  have hkap_le_total : kap * Fintype.card X ≤ D_bound * Fintype.card Y := by
    have h0 := hcutE Finset.univ ∅
    have hcc : crossCount E Finset.univ ∅ = 0 := by simp [crossCount]
    simpa [hcc] using h0
  let slack : ℕ := D_bound * Fintype.card Y - kap * Fintype.card X
  let X' := X ⊕ Fin slack
  haveI : Nonempty X' := ⟨Sum.inl (Classical.arbitrary X)⟩
  let E' : Finset (X' × Y) :=
    Finset.univ.filter (fun p => match p.1 with | Sum.inl x => (x, p.2) ∈ E | Sum.inr _ => True)
  let a' : X' → ℕ := fun x' => match x' with | Sum.inl _ => kap | Sum.inr _ => 1
  let b' : Y → ℕ := fun _ => D_bound
  have hsum : ∑ x' : X', a' x' = ∑ y : Y, b' y := by
    rw [Fintype.sum_sum_type]
    simp only [a', b', Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin]
    have h1 : Fintype.card X * kap = kap * Fintype.card X := mul_comm _ _
    have h2 : Fintype.card Y * D_bound = D_bound * Fintype.card Y := mul_comm _ _
    omega
  have hcut' : ∀ S' : Finset X', ∀ T : Finset Y,
      (∑ x' ∈ S', a' x') + (∑ y ∈ T, b' y) ≤ (∑ x' : X', a' x') + crossCount E' S' T := by
    intro S' T
    let S1 : Finset X := Finset.univ.filter (fun x => Sum.inl x ∈ S')
    let S2 : Finset (Fin slack) := Finset.univ.filter (fun t => Sum.inr t ∈ S')
    let embL : X ↪ X' := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
    let embR : Fin slack ↪ X' := ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩
    have hS'_eq : S' = S1.map embL ∪ S2.map embR := by
      ext z
      cases z with
      | inl x => simp [X', S1, embL, embR]
      | inr t => simp [X', S2, embL, embR]
    have hdisj_S : Disjoint (S1.map embL) (S2.map embR) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      rcases Finset.mem_map.mp h1 with ⟨x, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨t, _, ht⟩
      exact Sum.noConfusion ht
    have hS'_sum : ∑ x' ∈ S', a' x' = kap * S1.card + S2.card := by
      rw [hS'_eq, Finset.sum_union hdisj_S, Finset.sum_map, Finset.sum_map]
      simp [a', embL, embR, mul_comm]
    let mapL : X × Y ↪ X' × Y :=
      ⟨fun p => (Sum.inl p.1, p.2), fun p1 p2 h =>
        Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩
    let mapR : Fin slack × Y ↪ X' × Y :=
      ⟨fun p => (Sum.inr p.1, p.2), fun p1 p2 h =>
        Prod.ext (Sum.inr.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩
    have hcc' : crossCount E' S' T = crossCount E S1 T + S2.card * T.card := by
      unfold crossCount
      have hEq : E'.filter (fun p => p.1 ∈ S' ∧ p.2 ∈ T) =
          (E.filter (fun p => p.1 ∈ S1 ∧ p.2 ∈ T)).map mapL ∪ (S2 ×ˢ T).map mapR := by
        ext ⟨z, y⟩
        cases z with
        | inl x => simp [X', E', S1, mapL, mapR]
        | inr t => simp [X', E', S2, mapL, mapR]
      have hdisjE : Disjoint ((E.filter (fun p => p.1 ∈ S1 ∧ p.2 ∈ T)).map mapL)
          ((S2 ×ˢ T).map mapR) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        rcases Finset.mem_map.mp h1 with ⟨q1, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨q2, _, hq⟩
        exact Sum.noConfusion (Prod.mk.inj hq).1
      rw [hEq, Finset.card_union_of_disjoint hdisjE, Finset.card_map, Finset.card_map,
        Finset.card_product]
    rw [hS'_sum, hsum, hcc']
    have hbT : ∑ y ∈ T, b' y = D_bound * T.card := by simp [b', mul_comm]
    have hbU : ∑ y : Y, b' y = D_bound * Fintype.card Y := by simp [b', mul_comm]
    rw [hbT, hbU]
    by_cases hT : T = ∅
    · subst hT
      have hS1_le : S1.card ≤ Fintype.card X := Finset.card_le_univ S1
      have hS2_le : S2.card ≤ slack := by
        have := Finset.card_le_univ S2; simpa [Fintype.card_fin] using this
      have h1 : kap * S1.card ≤ kap * Fintype.card X := Nat.mul_le_mul_left kap hS1_le
      simp only [Finset.card_empty, mul_zero, add_zero]
      omega
    · have hT_pos : 1 ≤ T.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
      have hS2_le : S2.card ≤ S2.card * T.card := Nat.le_mul_of_pos_right S2.card hT_pos
      have hcut1 := hcutE S1 T
      omega
  obtain ⟨F', hF'_sub, hF'_L, hF'_R⟩ := exists_bipartite_degree_subgraph E' a' b' hsum hcut'
  let H : Finset (V × V) :=
    G.filter (fun e => ∃ (hx : e.1 ∈ A) (hy : e.2 ∈ B), (Sum.inl ⟨e.1, hx⟩, ⟨e.2, hy⟩) ∈ F')
  refine ⟨H, Finset.filter_subset _ G, ?_, ?_⟩
  · intro x hx
    have hEq : (H.filter (fun e => e.1 = x)).card = bdegL F' (Sum.inl ⟨x, hx⟩) := by
      unfold bdegL
      refine Finset.card_bij
        (fun e he => (Sum.inl ⟨x, hx⟩, ⟨e.2, (hG e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2⟩))
        ?_ ?_ ?_
      · intro e he
        rcases e with ⟨u, v⟩
        simp only [H, Finset.mem_filter] at he ⊢
        rcases he with ⟨⟨_, hx', hy', hmem⟩, rfl⟩
        exact ⟨hmem, trivial⟩
      · intro e1 he1 e2 he2 heq
        simp only [Finset.mem_filter] at he1 he2
        exact Prod.ext (he1.2.trans he2.2.symm) (congrArg Subtype.val (Prod.mk.inj heq).2)
      · intro p hp
        rcases p with ⟨z, y⟩
        simp only [Finset.mem_filter] at hp
        rcases hp with ⟨hpF, rfl⟩
        have hpE' : (Sum.inl ⟨x, hx⟩, y) ∈ E' := hF'_sub hpF
        simp only [E', E, Finset.mem_filter, Finset.mem_univ, true_and] at hpE'
        refine ⟨(x, y.1), ?_, rfl⟩
        simp only [H, Finset.mem_filter]
        exact ⟨⟨hpE', hx, y.2, hpF⟩, trivial⟩
    rw [hEq, hF'_L (Sum.inl ⟨x, hx⟩)]
  · intro y hy
    have hle : (H.filter (fun e => e.2 = y)).card ≤ bdegR F' ⟨y, hy⟩ := by
      unfold bdegR
      refine Finset.card_le_card_of_injOn
        (fun e => if h : e.1 ∈ A then (Sum.inl ⟨e.1, h⟩, ⟨y, hy⟩)
                  else (Sum.inl (Classical.arbitrary X), ⟨y, hy⟩)) ?_ ?_
      · intro e he
        rcases e with ⟨u, v⟩
        simp only [Finset.mem_coe, H, Finset.mem_filter] at he ⊢
        rcases he with ⟨⟨_, hx', hy', hmem⟩, rfl⟩
        rw [dif_pos hx']
        exact ⟨hmem, rfl⟩
      · intro e1 he1 e2 he2 heq
        simp only [Finset.mem_coe, H, Finset.mem_filter] at he1 he2
        rcases he1 with ⟨⟨_, hx1, _, _⟩, he12⟩
        rcases he2 with ⟨⟨_, hx2, _, _⟩, he22⟩
        dsimp only at heq
        rw [dif_pos hx1, dif_pos hx2] at heq
        have h1 : e1.1 = e2.1 := congrArg Subtype.val (Sum.inl.inj (Prod.mk.inj heq).1)
        exact Prod.ext h1 (he12.trans he22.symm)
    rw [hF'_R ⟨y, hy⟩] at hle
    exact hle

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Attach
