import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb.CycleBreak
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb.MidRoute

/-!
# Lemma 8.3 (Part 2): Sequential cluster balancing of all layers using 24 mid-styles in `BrPE`

For each layer `Q j`, routes its cluster imbalance via `route_imbalance_pg`, embeds the
resulting arcs as a pairwise arc-disjoint family of matchings `M_br j ⊆ BrPE` inside 24
mid-styles disjoint from `Q j`, leaving at least 21 styles completely isolated in `Q j ∪ M_br j`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc

section MidStyleBalance

private lemma sum_clusterOut_eq {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}
    {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hV_cov : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i)
    (Q : Finset (V × V)) (hV0 : ∀ v ∈ V0, dOut Q v = 1) :
    ∑ c : Fin L, clusterOut Vc Q c + V0.card = Q.card := by
  have hdisj : ∀ c1 c2 : Fin L, c1 ≠ c2 →
      Disjoint (Q.filter (fun a => a.1 ∈ Vc c1)) (Q.filter (fun a => a.1 ∈ Vc c2)) := by
    intro c1 c2 hne; rw [Finset.disjoint_left]; intro a h1 h2
    exact Finset.disjoint_left.mp (hVc_disj c1 c2 hne) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hV0_card : (Q.filter (fun a => a.1 ∈ V0)).card = V0.card := by
    rw [card_eq_sum_dOut _ V0 (fun a ha => (Finset.mem_filter.mp ha).2)]
    have hpt : ∀ x ∈ V0, dOut (Q.filter (fun a => a.1 ∈ V0)) x = 1 := fun x hx => by
      have hf : (Q.filter (fun a => a.1 ∈ V0)).filter (fun a => a.1 = x) = Q.filter (fun a => a.1 = x) := by
        ext a; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hx⟩, h.2⟩⟩
      unfold dOut; rw [hf]; exact hV0 x hx
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one]
  have hunion : Finset.univ.biUnion (fun c : Fin L => Q.filter (fun a => a.1 ∈ Vc c)) ∪
      Q.filter (fun a => a.1 ∈ V0) = Q := by
    ext a; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro (⟨_, ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    · intro ha; rcases hV_cov a.1 with h0 | ⟨c, hc⟩
      · exact Or.inr ⟨ha, h0⟩
      · exact Or.inl ⟨c, ha, hc⟩
  have hdisj0 : Disjoint (Finset.univ.biUnion (fun c : Fin L => Q.filter (fun a => a.1 ∈ Vc c)))
      (Q.filter (fun a => a.1 ∈ V0)) := by
    rw [Finset.disjoint_left]; intro a h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨c, _, hc⟩
    exact Finset.disjoint_left.mp (hV0_disj c) (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp hc).2
  have hcard : (Finset.univ.biUnion (fun c : Fin L => Q.filter (fun a => a.1 ∈ Vc c))).card =
      ∑ c : Fin L, clusterOut Vc Q c := by
    rw [Finset.card_biUnion (fun c1 _ c2 _ hne => hdisj c1 c2 hne)]; rfl
  rw [← hcard, ← hV0_card, ← Finset.card_union_of_disjoint hdisj0, hunion]

private lemma sum_clusterIn_eq {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}
    {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hV_cov : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i)
    (Q : Finset (V × V)) (hV0 : ∀ v ∈ V0, dIn Q v = 1) :
    ∑ c : Fin L, clusterIn Vc Q c + V0.card = Q.card := by
  have hdisj : ∀ c1 c2 : Fin L, c1 ≠ c2 →
      Disjoint (Q.filter (fun a => a.2 ∈ Vc c1)) (Q.filter (fun a => a.2 ∈ Vc c2)) := by
    intro c1 c2 hne; rw [Finset.disjoint_left]; intro a h1 h2
    exact Finset.disjoint_left.mp (hVc_disj c1 c2 hne) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hV0_card : (Q.filter (fun a => a.2 ∈ V0)).card = V0.card := by
    rw [card_eq_sum_dIn _ V0 (fun a ha => (Finset.mem_filter.mp ha).2)]
    have hpt : ∀ x ∈ V0, dIn (Q.filter (fun a => a.2 ∈ V0)) x = 1 := fun x hx => by
      have hf : (Q.filter (fun a => a.2 ∈ V0)).filter (fun a => a.2 = x) = Q.filter (fun a => a.2 = x) := by
        ext a; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hx⟩, h.2⟩⟩
      unfold dIn; rw [hf]; exact hV0 x hx
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one]
  have hunion : Finset.univ.biUnion (fun c : Fin L => Q.filter (fun a => a.2 ∈ Vc c)) ∪
      Q.filter (fun a => a.2 ∈ V0) = Q := by
    ext a; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro (⟨_, ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    · intro ha; rcases hV_cov a.2 with h0 | ⟨c, hc⟩
      · exact Or.inr ⟨ha, h0⟩
      · exact Or.inl ⟨c, ha, hc⟩
  have hdisj0 : Disjoint (Finset.univ.biUnion (fun c : Fin L => Q.filter (fun a => a.2 ∈ Vc c)))
      (Q.filter (fun a => a.2 ∈ V0)) := by
    rw [Finset.disjoint_left]; intro a h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨c, _, hc⟩
    exact Finset.disjoint_left.mp (hV0_disj c) (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp hc).2
  have hcard : (Finset.univ.biUnion (fun c : Fin L => Q.filter (fun a => a.2 ∈ Vc c))).card =
      ∑ c : Fin L, clusterIn Vc Q c := by
    rw [Finset.card_biUnion (fun c1 _ c2 _ hne => hdisj c1 c2 hne)]; rfl
  rw [← hcard, ← hV0_card, ← Finset.card_union_of_disjoint hdisj0, hunion]

private lemma sum_cycSucc {L : ℕ} (hL : 0 < L) {β : Type*} [AddCommMonoid β] (f : Fin L → β) :
    ∑ c : Fin L, f (cycSucc hL c) = ∑ c : Fin L, f c :=
  Fintype.sum_equiv
    { toFun := cycSucc hL, invFun := cycPred hL,
      left_inv := cycPred_cycSucc hL, right_inv := cycSucc_cycPred hL }
    (fun c => f (cycSucc hL c)) f (fun _ => rfl)

/-- Balance a single layer `Q` using a matching `M ⊆ BrPE \ U_br` supported on 24 mid-styles,
leaving at least 21 styles completely isolated in `Q ∪ M`. -/
theorem balance_single_layer {V : Type} [Fintype V] [DecidableEq V] {L m sPE N_tot : ℕ}
    (hL : 0 < L) (hm : 200 ≤ m) (hsPE : 0 < sPE)
    {ν dR d : ℝ} (hν : 0 < ν) (hdR : 0 < dR) (hd : 0 < d)
    {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hV_cov : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i)
    (sty : StylePartition (m := m) (K := 50) Vc)
    {R : Finset (Fin L × Fin L)} (hR_loop : IsLooplessDigraph R)
    (hcs : ∀ a b : Fin L, ∀ W : Finset (Fin L), (W.card : ℝ) ≤ (ν / 8) * (L : ℝ) →
      ∃ (t : ℕ) (v : Fin (t + 1) → Fin L),
        IsChordSequence hL R a b t v ∧ (t : ℝ) ≤ 6 / ν ∧
        (∀ j : Fin (t + 1), 1 ≤ j.1 → j.1 < t → v j ∉ W ∧ cycPred hL (v j) ∉ W))
    {BrPE U_br Q : Finset (V × V)}
    (hBr_dense : ∀ p ∈ R, ∀ X Y : Finset V, X ⊆ Vc p.1 → Y ⊆ Vc p.2 →
      (m : ℝ) / 5 ≤ (X.card : ℝ) → (m : ℝ) / 5 ≤ (Y.card : ℝ) →
      (dR * d / 4) * (X.card : ℝ) * (Y.card : ℝ) ≤ (pairArcCard BrPE X Y : ℝ))
    (hU_out : ∀ v : V, dOut U_br v ≤ N_tot)
    (hN_lt : (N_tot : ℝ) < (dR * d / 20) * (m : ℝ))
    (hsPE_bound : (16800 : ℝ) / (ν * (sPE : ℝ)) ≤ ν / 8)
    (hm_mid : 12 / ν + 33 ≤ (15 / 100 : ℝ) * (m : ℝ))
    (hQ_disj_Br : Disjoint Q BrPE)
    (hQ_acyc : NoClosedCycle Q)
    (hQ_V0 : ∀ v ∈ V0, dOut Q v = 1 ∧ dIn Q v = 1)
    (hQ_deg : ∀ v ∉ V0, dOut Q v ≤ 1 ∧ dIn Q v ≤ 1)
    (hQ_card : (Q.card : ℝ) ≤ 7 * (L : ℝ) * (m : ℝ) / (sPE : ℝ))
    (J : Finset (Fin 50)) (hJ_card : J.card ≤ 3)
    (hQ_sty : ∀ a ∈ Q,
      (a.1 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.1 ∈ sty.style c b) ∧
      (a.2 ∉ V0 → ∃ c : Fin L, ∃ b ∈ J, a.2 ∈ sty.style c b)) :
    ∃ (M : Finset (V × V)) (J_free : Finset (Fin 50)),
      M ⊆ BrPE \ U_br ∧
      Disjoint Q M ∧
      (∀ v : V, dOut M v + dIn M v ≤ 1) ∧
      NoClosedCycle (Q ∪ M) ∧
      (∀ v ∈ V0, dOut (Q ∪ M) v = 1 ∧ dIn (Q ∪ M) v = 1) ∧
      (∀ v ∉ V0, dOut (Q ∪ M) v ≤ 1 ∧ dIn (Q ∪ M) v ≤ 1) ∧
      (∀ c : Fin L, clusterOut Vc (Q ∪ M) c = clusterIn Vc (Q ∪ M) (cycSucc hL c)) ∧
      21 ≤ J_free.card ∧
      (∀ c : Fin L, ∀ b ∈ J_free, ∀ w ∈ sty.style c b, dOut (Q ∪ M) w = 0 ∧ dIn (Q ∪ M) w = 0) := by
  classical
  -- Choose 24 mid-styles J_mid disjoint from J, leaving ≥ 23 ≥ 21 free styles J_free.
  have hcomp_card : 24 ≤ (Finset.univ \ J).card := by
    rw [Finset.card_sdiff (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨J_mid, hJmid_sub, hJmid_card⟩ := Finset.exists_subset_card_eq hcomp_card
  let J_free : Finset (Fin 50) := (Finset.univ \ J) \ J_mid
  have hJfree_card : 21 ≤ J_free.card := by
    rw [Finset.card_sdiff hJmid_sub, hJmid_card, Finset.card_sdiff (Finset.subset_univ J),
      Finset.card_univ, Fintype.card_fin]; omega
  -- Define demand b0 and route it via route_imbalance_pg.
  let b0 : Fin L → ℤ := fun c =>
    (clusterIn Vc Q (cycSucc hL c) : ℤ) - (clusterOut Vc Q c : ℤ)
  have hb0_sum : ∑ c : Fin L, b0 c = 0 := by
    simp only [b0, Finset.sum_sub_distrib]
    have h1 := sum_clusterOut_eq hVc_disj hV0_disj hV_cov Q (fun v hv => (hQ_V0 v hv).1)
    have h2 := sum_clusterIn_eq hVc_disj hV0_disj hV_cov Q (fun v hv => (hQ_V0 v hv).2)
    have h3 : ∑ c : Fin L, (clusterIn Vc Q (cycSucc hL c) : ℤ) = ∑ c : Fin L, (clusterIn Vc Q c : ℤ) :=
      sum_cycSucc hL (fun c => (clusterIn Vc Q c : ℤ))
    have h4 : ∑ c : Fin L, clusterIn Vc Q c = ∑ c : Fin L, clusterOut Vc Q c := by omega
    rw [h3]
    have h4z : (∑ c : Fin L, (clusterIn Vc Q c : ℤ)) = ∑ c : Fin L, (clusterOut Vc Q c : ℤ) := by
      exact_mod_cast h4
    linarith
  have hb0_pos_sum : ((∑ c : Fin L, (b0 c).toNat : ℕ) : ℝ) ≤ 7 * (L : ℝ) * (m : ℝ) / (sPE : ℝ) := by
    have hle : ∑ c : Fin L, (b0 c).toNat ≤ Q.card := by
      calc ∑ c : Fin L, (b0 c).toNat
          ≤ ∑ c : Fin L, clusterIn Vc Q (cycSucc hL c) :=
            Finset.sum_le_sum (fun c _ => by dsimp only [b0]; omega)
        _ = ∑ c : Fin L, clusterIn Vc Q c := sum_cycSucc hL (clusterIn Vc Q)
        _ ≤ Q.card := by have := sum_clusterIn_eq hVc_disj hV0_disj hV_cov Q (fun v hv => (hQ_V0 v hv).2); omega
    exact le_trans (by exact_mod_cast hle) hQ_card
  obtain ⟨edges, hR_edges, hbal_edges, hdeg_edges⟩ :=
    route_imbalance_pg hL hm hsPE hν hcs b0 hb0_sum hb0_pos_sum hsPE_bound
  -- Bound clusterOut/clusterIn of Q by 3 * (m / 50 + 1).
  have hQ_out_le : ∀ c : Fin L, clusterOut Vc Q c ≤ 3 * (m / 50 + 1) := fun c => by
    have hsub : Q.filter (fun a => a.1 ∈ Vc c) ⊆
        (J.biUnion (sty.style c)).biUnion (fun v => Q.filter (fun a => a.1 = v)) := fun a ha => by
      rcases Finset.mem_filter.mp ha with ⟨haQ, ha1⟩
      have ha1_notV0 : a.1 ∉ V0 := fun h0 => Finset.disjoint_left.mp (hV0_disj c) h0 ha1
      obtain ⟨c', b, hbJ, ha1_sty⟩ := (hQ_sty a haQ).1 ha1_notV0
      have hcc : c' = c := by
        by_contra hne
        exact Finset.disjoint_left.mp (hVc_disj c' c hne) (sty.subset c' b ha1_sty) ha1
      subst hcc
      exact Finset.mem_biUnion.mpr ⟨a.1, Finset.mem_biUnion.mpr ⟨b, hbJ, ha1_sty⟩, Finset.mem_filter.mpr ⟨haQ, rfl⟩⟩
    calc clusterOut Vc Q c
        ≤ ((J.biUnion (sty.style c)).biUnion (fun v => Q.filter (fun a => a.1 = v))).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ J.biUnion (sty.style c), dOut Q v := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ J.biUnion (sty.style c), 1 := Finset.sum_le_sum (fun v hv => by
          rcases Finset.mem_biUnion.mp hv with ⟨b, _, hvb⟩
          have hv_notV0 : v ∉ V0 := fun h0 => Finset.disjoint_left.mp (hV0_disj c) h0 (sty.subset c b hvb)
          exact (hQ_deg v hv_notV0).1)
      _ = (J.biUnion (sty.style c)).card := by simp
      _ ≤ ∑ b ∈ J, (sty.style c b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ J, (m / 50 + 1) := Finset.sum_le_sum (fun b _ => by rcases sty.size c b with h | h <;> omega)
      _ = J.card * (m / 50 + 1) := by simp
      _ ≤ 3 * (m / 50 + 1) := Nat.mul_le_mul_right _ hJ_card
  have hQ_in_le : ∀ c : Fin L, clusterIn Vc Q c ≤ 3 * (m / 50 + 1) := fun c => by
    have hsub : Q.filter (fun a => a.2 ∈ Vc c) ⊆
        (J.biUnion (sty.style c)).biUnion (fun v => Q.filter (fun a => a.2 = v)) := fun a ha => by
      rcases Finset.mem_filter.mp ha with ⟨haQ, ha2⟩
      have ha2_notV0 : a.2 ∉ V0 := fun h0 => Finset.disjoint_left.mp (hV0_disj c) h0 ha2
      obtain ⟨c', b, hbJ, ha2_sty⟩ := (hQ_sty a haQ).2 ha2_notV0
      have hcc : c' = c := by
        by_contra hne
        exact Finset.disjoint_left.mp (hVc_disj c' c hne) (sty.subset c' b ha2_sty) ha2
      subst hcc
      exact Finset.mem_biUnion.mpr ⟨a.2, Finset.mem_biUnion.mpr ⟨b, hbJ, ha2_sty⟩, Finset.mem_filter.mpr ⟨haQ, rfl⟩⟩
    calc clusterIn Vc Q c
        ≤ ((J.biUnion (sty.style c)).biUnion (fun v => Q.filter (fun a => a.2 = v))).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ J.biUnion (sty.style c), dIn Q v := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ J.biUnion (sty.style c), 1 := Finset.sum_le_sum (fun v hv => by
          rcases Finset.mem_biUnion.mp hv with ⟨b, _, hvb⟩
          have hv_notV0 : v ∉ V0 := fun h0 => Finset.disjoint_left.mp (hV0_disj c) h0 (sty.subset c b hvb)
          exact (hQ_deg v hv_notV0).2)
      _ = (J.biUnion (sty.style c)).card := by simp
      _ ≤ ∑ b ∈ J, (sty.style c b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ J, (m / 50 + 1) := Finset.sum_le_sum (fun b _ => by rcases sty.size c b with h | h <;> omega)
      _ = J.card * (m / 50 + 1) := by simp
      _ ≤ 3 * (m / 50 + 1) := Nat.mul_le_mul_right _ hJ_card
  have hcap : ∀ c : Fin L,
      ((edges.countP (fun p => decide (p.1 = c)) +
        edges.countP (fun p => decide (p.2 = c)) : ℕ) : ℝ) + (m : ℝ) / 5 ≤
      ((J_mid.biUnion (sty.style c)).card : ℝ) := fun c => by
    have hMid_ge : (48 / 100 : ℝ) * (m : ℝ) - 24 ≤ ((J_mid.biUnion (sty.style c)).card : ℝ) := by
      have hcard : (J_mid.biUnion (sty.style c)).card = ∑ b ∈ J_mid, (sty.style c b).card :=
        Finset.card_biUnion (fun b1 _ b2 _ hne => sty.disj c b1 b2 hne)
      have hge_nat : 24 * (m / 50) ≤ (J_mid.biUnion (sty.style c)).card := by
        rw [hcard]
        calc 24 * (m / 50) = ∑ _b ∈ J_mid, (m / 50) := by rw [Finset.sum_const, hJmid_card, smul_eq_mul]
          _ ≤ ∑ b ∈ J_mid, (sty.style c b).card :=
            Finset.sum_le_sum (fun b _ => by rcases sty.size c b with h | h <;> omega)
      have hdiv : (m : ℝ) - 49 ≤ 50 * ((m / 50 : ℕ) : ℝ) := by
        have h1 : m ≤ 50 * (m / 50) + 49 := by omega
        have h1r : (m : ℝ) ≤ 50 * ((m / 50 : ℕ) : ℝ) + 49 := by exact_mod_cast h1
        linarith
      have hge_r : 24 * ((m / 50 : ℕ) : ℝ) ≤ ((J_mid.biUnion (sty.style c)).card : ℝ) := by exact_mod_cast hge_nat
      linarith
    have hdeg_r : ((edges.countP (fun p => decide (p.1 = c)) +
        edges.countP (fun p => decide (p.2 = c)) : ℕ) : ℝ) ≤
        (Nat.floor ((m : ℝ) / 100) : ℝ) + (Nat.ceil (12 / ν) : ℝ) +
        ((b0 c).toNat : ℝ) + ((-b0 (cycPred hL c)).toNat : ℝ) := by exact_mod_cast hdeg_edges c
    have hfl : (Nat.floor ((m : ℝ) / 100) : ℝ) ≤ (m : ℝ) / 100 := Nat.floor_le (by positivity)
    have hcl : (Nat.ceil (12 / ν) : ℝ) ≤ 12 / ν + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hdiv50 : ((m / 50 : ℕ) : ℝ) ≤ (m : ℝ) / 50 := by
      have h1 : (m / 50) * 50 ≤ m := Nat.div_mul_le_self m 50
      have h2 : ((m / 50 : ℕ) : ℝ) * 50 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
    have hb1 : ((b0 c).toNat : ℝ) ≤ (6 / 100 : ℝ) * (m : ℝ) + 3 := by
      have h1 : (b0 c).toNat ≤ 3 * (m / 50 + 1) := by
        have := hQ_in_le (cycSucc hL c); dsimp only [b0]; omega
      have h2 : ((b0 c).toNat : ℝ) ≤ 3 * (((m / 50 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have hb2 : ((-b0 (cycPred hL c)).toNat : ℝ) ≤ (6 / 100 : ℝ) * (m : ℝ) + 3 := by
      have h1 : (-b0 (cycPred hL c)).toNat ≤ 3 * (m / 50 + 1) := by
        have := hQ_out_le (cycPred hL c); dsimp only [b0]; omega
      have h2 : ((-b0 (cycPred hL c)).toNat : ℝ) ≤ 3 * (((m / 50 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      linarith
    linarith
  obtain ⟨M, hM_sub, hM_deg, hM_sty, hM_out, hM_in⟩ :=
    embed_mid_matching (by omega : 0 < m) hdR hd hVc_disj sty hR_loop hBr_dense hU_out hN_lt
      J_mid edges hR_edges hcap
  have hQ_disj_M : Disjoint Q M := hQ_disj_Br.mono_right (hM_sub.trans Finset.sdiff_subset)
  have hM_noV0 : ∀ v ∈ V0, dOut M v = 0 ∧ dIn M v = 0 := fun v hv => by
    constructor
    · rw [dOut_eq_zero_iff]; intro w hvw
      obtain ⟨c, b, _, hmem⟩ := (hM_sty (v, w) hvw).1
      exact Finset.disjoint_left.mp (hV0_disj c) hv (sty.subset c b hmem)
    · rw [dIn_eq_zero_iff]; intro u huv
      obtain ⟨c, b, _, hmem⟩ := (hM_sty (u, v) huv).2
      exact Finset.disjoint_left.mp (hV0_disj c) hv (sty.subset c b hmem)
  have hQ_zero_of_notJ : ∀ (c : Fin L) (b : Fin 50), b ∉ J → ∀ v ∈ sty.style c b,
      dOut Q v = 0 ∧ dIn Q v = 0 := fun c b hbJ v hv => by
    have hv_notV0 : v ∉ V0 := fun h0 => Finset.disjoint_left.mp (hV0_disj c) h0 (sty.subset c b hv)
    constructor
    · rw [dOut_eq_zero_iff]; intro w hvw
      obtain ⟨c', b', hb'J, hmem⟩ := (hQ_sty (v, w) hvw).1 hv_notV0
      have heq := (vStyle_eq_of_mem hVc_disj sty hv).symm.trans (vStyle_eq_of_mem hVc_disj sty hmem)
      exact hbJ (heq ▸ hb'J)
    · rw [dIn_eq_zero_iff]; intro u huv
      obtain ⟨c', b', hb'J, hmem⟩ := (hQ_sty (u, v) huv).2 hv_notV0
      have heq := (vStyle_eq_of_mem hVc_disj sty hv).symm.trans (vStyle_eq_of_mem hVc_disj sty hmem)
      exact hbJ (heq ▸ hb'J)
  have hM_zero_of_notMid : ∀ (c : Fin L) (b : Fin 50), b ∉ J_mid → ∀ v ∈ sty.style c b,
      dOut M v = 0 ∧ dIn M v = 0 := fun c b hbM v hv => by
    constructor
    · rw [dOut_eq_zero_iff]; intro w hvw
      obtain ⟨c', b', hb'M, hmem⟩ := (hM_sty (v, w) hvw).1
      have heq := (vStyle_eq_of_mem hVc_disj sty hv).symm.trans (vStyle_eq_of_mem hVc_disj sty hmem)
      exact hbM (heq ▸ hb'M)
    · rw [dIn_eq_zero_iff]; intro u huv
      obtain ⟨c', b', hb'M, hmem⟩ := (hM_sty (u, v) huv).2
      have heq := (vStyle_eq_of_mem hVc_disj sty hv).symm.trans (vStyle_eq_of_mem hVc_disj sty hmem)
      exact hbM (heq ▸ hb'M)
  refine ⟨M, J_free, hM_sub, hQ_disj_M, hM_deg, ?_, ?_, ?_, ?_, hJfree_card, ?_⟩
  · -- NoClosedCycle (Q ∪ M): every arc a ∈ M has dOut (Q ∪ M) a.2 = 0.
    refine noClosedCycle_union_of_dead_ends hQ_acyc (fun a ha => Or.inl ?_)
    obtain ⟨c, b, hbM, ha2⟩ := (hM_sty a ha).2
    have hb_notJ : b ∉ J := (Finset.mem_sdiff.mp (hJmid_sub hbM)).2
    have hQ0 := (hQ_zero_of_notJ c b hb_notJ a.2 ha2).1
    have hMin : 1 ≤ dIn M a.2 := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
    have hM0 : dOut M a.2 = 0 := by have := hM_deg a.2; omega
    rw [dOut_union_disj hQ_disj_M a.2, hQ0, hM0]
  · intro v hv
    rw [dOut_union_disj hQ_disj_M v, dIn_union_disj hQ_disj_M v,
      (hM_noV0 v hv).1, (hM_noV0 v hv).2, add_zero, add_zero]
    exact hQ_V0 v hv
  · intro v hv
    rw [dOut_union_disj hQ_disj_M v, dIn_union_disj hQ_disj_M v]
    obtain ⟨c, hc⟩ := mem_style_vStyle hV_cov sty hv
    by_cases hbm : vStyle sty v ∈ J_mid
    · have hb_notJ : vStyle sty v ∉ J := (Finset.mem_sdiff.mp (hJmid_sub hbm)).2
      have hQ0 := hQ_zero_of_notJ c (vStyle sty v) hb_notJ v hc
      have hMd := hM_deg v; omega
    · have hM0 := hM_zero_of_notMid c (vStyle sty v) hbm v hc
      have hQd := hQ_deg v hv; omega
  · intro c
    have hout : clusterOut Vc (Q ∪ M) c = clusterOut Vc Q c + clusterOut Vc M c := by
      unfold clusterOut; rw [Finset.filter_union, Finset.card_union_of_disjoint]
      exact hQ_disj_M.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hin : clusterIn Vc (Q ∪ M) (cycSucc hL c) =
        clusterIn Vc Q (cycSucc hL c) + clusterIn Vc M (cycSucc hL c) := by
      unfold clusterIn; rw [Finset.filter_union, Finset.card_union_of_disjoint]
      exact hQ_disj_M.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hout, hin, hM_out c, hM_in (cycSucc hL c)]
    have hbc := hbal_edges c
    dsimp only [b0] at hbc; omega
  · intro c b hb w hw
    have hb_notMid : b ∉ J_mid := (Finset.mem_sdiff.mp hb).2
    have hb_notJ : b ∉ J := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2
    have hQ0 := hQ_zero_of_notJ c b hb_notJ w hw
    have hM0 := hM_zero_of_notMid c b hb_notMid w hw
    rw [dOut_union_disj hQ_disj_M w, dIn_union_disj hQ_disj_M w, hQ0.1, hQ0.2, hM0.1, hM0.2]
    exact ⟨rfl, rfl⟩

end MidStyleBalance

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb
