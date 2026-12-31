import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc.RegularEmbed
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc.BalRoute

/-!
# Greedy construction of the `rE` cluster-balancing layers `Q` and `Bq`

For each exceptional layer `E j`, routes its cluster imbalance `b_j` via `route_cluster_imbalance`
and greedily embeds `Q j ⊆ D \ (Be ∪ ⋃_{j' < j} Q j')` via `embed_edge_list_matching`, avoiding
vertices used in `E j` and vertices with prefix degree `≥ (j + 1) / 5 + 2`, and proving
`hEQ_avoid_D_out`, `hEQ_avoid_D_in`, and the per-pair bound `pairArcCard Bq (Vc a) (Vc b) ≤ (d / 16) * m^2`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux

section BalLayers

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma fullException_cluster_sums {L : ℕ} {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hV_cover : ∀ v : V, v ∈ V0 ∨ ∃ c : Fin L, v ∈ Vc c)
    {M : Finset (V × V)} (hM : FullException V0 M) :
    (∑ c : Fin L, clusterOut Vc M c = V0.card) ∧
    (∑ c : Fin L, clusterIn Vc M c = V0.card) := by
  classical
  have hcov : (Finset.univ : Finset (Fin L)).biUnion Vc = Finset.univ.filter (fun v : V => v ∉ V0) := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨c, hc⟩ hv0; exact Finset.disjoint_left.1 (hV0_disj c) hv0 hc
    · intro hv; rcases hV_cover v with hv0 | ⟨c, hc⟩
      · exact absurd hv0 hv
      · exact ⟨c, hc⟩
  constructor
  · have h1 : (Finset.univ : Finset (Fin L)).biUnion (fun c => M.filter (fun a => a.1 ∈ Vc c)) =
        V0.biUnion (fun x => M.filter (fun a => a.2 = x)) := by
      ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨c, ha, h1⟩
        have h1not : a.1 ∉ V0 := fun h => Finset.disjoint_left.1 (hV0_disj c) h h1
        have h2 : a.2 ∈ V0 := (hM.incident a ha).resolve_left h1not
        exact ⟨a.2, h2, ha, rfl⟩
      · rintro ⟨x, hx, ha, rfl⟩
        have h1not : a.1 ∉ V0 := fun h => hM.cross a ha ⟨h, hx⟩
        rcases hV_cover a.1 with h0 | ⟨c, hc⟩
        · exact absurd h0 h1not
        · exact ⟨c, ha, hc⟩
    have hL1 : ∑ c : Fin L, clusterOut Vc M c =
        ((Finset.univ : Finset (Fin L)).biUnion (fun c => M.filter (fun a => a.1 ∈ Vc c))).card := by
      rw [Finset.card_biUnion]
      · rfl
      · intro i _ j _ hij; rw [Finset.disjoint_left]; intro a ha hb
        exact Finset.disjoint_left.1 (hVc_disj i j hij) (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
    have hR1 : (V0.biUnion (fun x => M.filter (fun a => a.2 = x))).card = V0.card := by
      rw [Finset.card_biUnion]
      · calc ∑ x ∈ V0, (M.filter (fun a => a.2 = x)).card = ∑ _x ∈ V0, 1 :=
              Finset.sum_congr rfl fun x hx => hM.in_one x hx
          _ = V0.card := by simp
      · intro x _ y _ hxy; rw [Finset.disjoint_left]; intro a ha hb
        exact hxy ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
    rw [hL1, h1, hR1]
  · have h2 : (Finset.univ : Finset (Fin L)).biUnion (fun c => M.filter (fun a => a.2 ∈ Vc c)) =
        V0.biUnion (fun x => M.filter (fun a => a.1 = x)) := by
      ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨c, ha, h2⟩
        have h2not : a.2 ∉ V0 := fun h => Finset.disjoint_left.1 (hV0_disj c) h h2
        have h1 : a.1 ∈ V0 := (hM.incident a ha).resolve_right h2not
        exact ⟨a.1, h1, ha, rfl⟩
      · rintro ⟨x, hx, ha, rfl⟩
        have h2not : a.2 ∉ V0 := fun h => hM.cross a ha ⟨hx, h⟩
        rcases hV_cover a.2 with h0 | ⟨c, hc⟩
        · exact absurd h0 h2not
        · exact ⟨c, ha, hc⟩
    have hL2 : ∑ c : Fin L, clusterIn Vc M c =
        ((Finset.univ : Finset (Fin L)).biUnion (fun c => M.filter (fun a => a.2 ∈ Vc c))).card := by
      rw [Finset.card_biUnion]
      · rfl
      · intro i _ j _ hij; rw [Finset.disjoint_left]; intro a ha hb
        exact Finset.disjoint_left.1 (hVc_disj i j hij) (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
    have hR2 : (V0.biUnion (fun x => M.filter (fun a => a.1 = x))).card = V0.card := by
      rw [Finset.card_biUnion]
      · calc ∑ x ∈ V0, (M.filter (fun a => a.1 = x)).card = ∑ _x ∈ V0, 1 :=
              Finset.sum_congr rfl fun x hx => hM.out_one x hx
          _ = V0.card := by simp
      · intro x _ y _ hxy; rw [Finset.disjoint_left]; intro a ha hb
        exact hxy ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
    rw [hL2, h2, hR2]

private lemma sum_cluster_deg_eq_clusterOut_add_clusterIn {L : ℕ}
    (Vc : Fin L → Finset V) (B : Finset (V × V)) (c : Fin L) :
    ∑ v ∈ Vc c, (dOut B v + dIn B v) = clusterOut Vc B c + clusterIn Vc B c := by
  classical
  have h1 : clusterOut Vc B c = ∑ v ∈ Vc c, dOut B v := by
    unfold clusterOut
    have hbi : B.filter (fun a => a.1 ∈ Vc c) = (Vc c).biUnion (fun v => B.filter (fun a => a.1 = v)) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨ha, hv⟩ => ⟨a.1, hv, ha, rfl⟩, fun ⟨v, hv, ha, h⟩ => ⟨ha, h ▸ hv⟩⟩
    rw [hbi, Finset.card_biUnion]
    · rfl
    · intro u _ w _ huw; rw [Finset.disjoint_left]; intro a ha hb
      exact huw ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  have h2 : clusterIn Vc B c = ∑ v ∈ Vc c, dIn B v := by
    unfold clusterIn
    have hbi : B.filter (fun a => a.2 ∈ Vc c) = (Vc c).biUnion (fun v => B.filter (fun a => a.2 = v)) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨ha, hv⟩ => ⟨a.2, hv, ha, rfl⟩, fun ⟨v, hv, ha, h⟩ => ⟨ha, h ▸ hv⟩⟩
    rw [hbi, Finset.card_biUnion]
    · rfl
    · intro u _ w _ huw; rw [Finset.disjoint_left]; intro a ha hb
      exact huw ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  rw [Finset.sum_add_distrib, h1, h2]

set_option maxHeartbeats 600000 in
/-- Construct the `rE` cluster-balancing layers `Q` and their union `Bq ⊆ D \ Be`. -/
theorem build_bal_layers {L m rE : ℕ} (hL : 0 < L) {ε d ν : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) (hν : 0 < ν) (hε_d : ε ≤ d / 16) (hm : 0 < m)
    (D Be : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (R : Finset (Fin L × Fin L))
    (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hV_cover : ∀ v : V, v ∈ V0 ∨ ∃ c : Fin L, v ∈ Vc c)
    (hR_loopless : IsLooplessDigraph R)
    (hR_reg : ∀ p ∈ R, IsEpsRegular ε D (Vc p.1) (Vc p.2) ∧ d ≤ pairDensity D (Vc p.1) (Vc p.2))
    (hD_cyc_out : ∀ i : Fin L, ∀ a ∈ Vc i, (d - ε) * (m : ℝ) ≤ (pairArcCard D {a} (Vc (cycSucc hL i)) : ℝ))
    (hD_cyc_in : ∀ i : Fin L, ∀ b ∈ Vc (cycSucc hL i), (d - ε) * (m : ℝ) ≤ (pairArcCard D (Vc i) {b} : ℝ))
    (hcs : ∀ a b : Fin L, ∀ W : Finset (Fin L), (W.card : ℝ) ≤ (ν / 8) * (L : ℝ) →
      ∃ (t : ℕ) (v : Fin (t + 1) → Fin L),
        IsChordSequence hL R a b t v ∧ (t : ℝ) ≤ 6 / ν ∧
        (∀ j : Fin (t + 1), 1 ≤ j.1 → j.1 < t → v j ∉ W ∧ cycPred hL (v j) ∉ W))
    (E : Fin rE → Finset (V × V))
    (hBe_eq : Be = Finset.univ.biUnion E)
    (hE_full : ∀ j : Fin rE, FullException V0 (E j))
    (hE_acyc : ∀ j : Fin rE, ∀ v : V, v ∉ V0 → dOut (E j) v + dIn (E j) v ≤ 1)
    (hE_c : ∀ j : Fin rE, ∀ c : Fin L,
      (clusterOut Vc (E j) c + clusterIn Vc (E j) c : ℝ) ≤ (d / 200) * (m : ℝ) + 1)
    (hrE_le_m : rE ≤ m)
    (hV0_le : (V0.card : ℝ) ≤ 2 * ε * (L : ℝ) * (m : ℝ))
    (hMw_ge : (d / 400) * (m : ℝ) ≤ (Nat.floor ((d / 200) * (m : ℝ)) : ℝ))
    (hε_route : 76800 * ε ≤ d * ν ^ 2)
    (hstep_m : (12 / ν : ℝ) + 1 ≤ (d / 200) * (m : ℝ))
    (hm_big : (1000 / d : ℝ) ≤ (m : ℝ)) :
    ∃ (Bq : Finset (V × V)) (Q : Fin rE → Finset (V × V)),
      Bq ⊆ D ∧
      Disjoint Be Bq ∧
      (∀ a ∈ Bq, a.1 ∉ V0 ∧ a.2 ∉ V0) ∧
      (∀ j1 j2 : Fin rE, j1 ≠ j2 → Disjoint (Q j1) (Q j2)) ∧
      Bq = Finset.univ.biUnion Q ∧
      (∀ j : Fin rE, ∀ v : V, dOut (Q j) v + dIn (Q j) v ≤ 1) ∧
      (∀ j : Fin rE, ∀ v : V, v ∉ V0 → dOut (E j ∪ Q j) v + dIn (E j ∪ Q j) v ≤ 1) ∧
      (∀ (j : Fin rE) (c : Fin L),
        clusterOut Vc (E j ∪ Q j) c = clusterIn Vc (E j ∪ Q j) (cycSucc hL c)) ∧
      (∀ (s : ℕ), s ≤ rE → ∀ v : V, v ∉ V0 →
        dOut ((Finset.univ.filter (fun j : Fin rE => j.1 < s)).biUnion Q) v +
        dIn ((Finset.univ.filter (fun j : Fin rE => j.1 < s)).biUnion Q) v ≤ s / 5 + 2) ∧
      (∀ p ∈ R, (pairArcCard Bq (Vc p.1) (Vc p.2) : ℝ) ≤ (d / 16) * (m : ℝ) ^ 2) ∧
      (∀ (j : Fin rE) (i : Fin L) (u : V), u ∈ Vc i →
        (d / 2) * (m : ℝ) ≤
          (((Vc (cycSucc hL i)).filter (fun w =>
            (u, w) ∈ D ∧ dOut (E j ∪ Q j) w = 0 ∧ dIn (E j ∪ Q j) w = 0)).card : ℝ)) ∧
      (∀ (j : Fin rE) (i : Fin L) (w : V), w ∈ Vc (cycSucc hL i) →
        (d / 2) * (m : ℝ) ≤
          (((Vc i).filter (fun u =>
            (u, w) ∈ D ∧ dOut (E j ∪ Q j) u = 0 ∧ dIn (E j ∪ Q j) u = 0)).card : ℝ)) := by
  classical
  have hε_d2 : ε ≤ d / 2 := by linarith
  have hε_half : ε ≤ 1 / 2 := by linarith
  have hdm_ge : (1000 : ℝ) ≤ d * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm_big (le_of_lt hd0)
    rwa [mul_div_cancel₀ _ (ne_of_gt hd0)] at this
  have hBe_V0 : ∀ a ∈ Be, a.1 ∈ V0 ∨ a.2 ∈ V0 := by
    intro a ha; rw [hBe_eq, Finset.mem_biUnion] at ha
    obtain ⟨j, _, haj⟩ := ha
    exact (hE_full j).incident a haj
  -- Step 1: Inductive construction of `Q` for prefixes `s ≤ rE`.
  have hpref : ∀ (s : ℕ) (hs : s ≤ rE),
      ∃ Q : Fin s → Finset (V × V),
        (∀ j : Fin s, Q j ⊆ D) ∧
        (∀ j : Fin s, Disjoint Be (Q j)) ∧
        (∀ j : Fin s, ∀ a ∈ Q j, a.1 ∉ V0 ∧ a.2 ∉ V0) ∧
        (∀ j1 j2 : Fin s, j1 ≠ j2 → Disjoint (Q j1) (Q j2)) ∧
        (∀ j : Fin s, ∀ v : V, dOut (Q j) v + dIn (Q j) v ≤ 1) ∧
        (∀ j : Fin s, ∀ v : V, v ∉ V0 →
          dOut (E ⟨j.1, lt_of_lt_of_le j.2 hs⟩ ∪ Q j) v + dIn (E ⟨j.1, lt_of_lt_of_le j.2 hs⟩ ∪ Q j) v ≤ 1) ∧
        (∀ (j : Fin s) (c : Fin L),
          clusterOut Vc (E ⟨j.1, lt_of_lt_of_le j.2 hs⟩ ∪ Q j) c =
          clusterIn Vc (E ⟨j.1, lt_of_lt_of_le j.2 hs⟩ ∪ Q j) (cycSucc hL c)) ∧
        (∀ (j : Fin s) (c : Fin L),
          (clusterOut Vc (Q j) c + clusterIn Vc (Q j) c : ℝ) ≤ (d / 50) * (m : ℝ) + 2) ∧
        (∀ s' : ℕ, s' ≤ s → ∀ v : V, v ∉ V0 →
          dOut ((Finset.univ.filter (fun j : Fin s => j.1 < s')).biUnion Q) v +
          dIn ((Finset.univ.filter (fun j : Fin s => j.1 < s')).biUnion Q) v ≤ s' / 5 + 2) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun s' _ v _ => by simp [dOut, dIn]⟩
    | succ s ih =>
      intro hs_le
      obtain ⟨Q, hQD, hQBe, hQnoV0, hQdisj, hQdeg, hEQv, hEQbal, hQc, hQpre⟩ := ih (by omega)
      let j0 : Fin rE := ⟨s, by omega⟩
      let PrevQ : Finset (V × V) := Finset.univ.biUnion Q
      -- Route cluster imbalance of `E j0`.
      let b0 : Fin L → ℤ := fun c =>
        (clusterIn Vc (E j0) (cycSucc hL c) : ℤ) - (clusterOut Vc (E j0) c : ℤ)
      have hb0_sum : ∑ c : Fin L, b0 c = 0 := by
        have hsums := fullException_cluster_sums hVc_disj hV0_disj hV_cover (hE_full j0)
        have hcyc : ∑ c : Fin L, clusterIn Vc (E j0) (cycSucc hL c) = ∑ c : Fin L, clusterIn Vc (E j0) c := by
          refine Fintype.sum_bijective (cycSucc hL) ⟨fun a b h => cycSucc_inj hL h,
            fun b => ⟨cycPred hL b, cycSucc_cycPred hL b⟩⟩ _ _ (fun _ => rfl)
        simp only [b0, Finset.sum_sub_distrib]
        have h1 : (∑ c : Fin L, (clusterIn Vc (E j0) (cycSucc hL c) : ℤ)) = (V0.card : ℤ) := by
          exact_mod_cast hcyc.trans hsums.2
        have h2 : (∑ c : Fin L, (clusterOut Vc (E j0) c : ℤ)) = (V0.card : ℤ) := by
          exact_mod_cast hsums.1
        omega
      have hb0_pos : (∑ c : Fin L, (b0 c).toNat : ℝ) ≤ 2 * ε * (L : ℝ) * (m : ℝ) := by
        have hsums := fullException_cluster_sums hVc_disj hV0_disj hV_cover (hE_full j0)
        have hcyc : ∑ c : Fin L, clusterIn Vc (E j0) (cycSucc hL c) = ∑ c : Fin L, clusterIn Vc (E j0) c := by
          refine Fintype.sum_bijective (cycSucc hL) ⟨fun a b h => cycSucc_inj hL h,
            fun b => ⟨cycPred hL b, cycSucc_cycPred hL b⟩⟩ _ _ (fun _ => rfl)
        have hle : ∑ c : Fin L, (b0 c).toNat ≤ V0.card := by
          calc ∑ c : Fin L, (b0 c).toNat
              ≤ ∑ c : Fin L, clusterIn Vc (E j0) (cycSucc hL c) :=
                Finset.sum_le_sum fun c _ => by dsimp only [b0]; omega
            _ = V0.card := hcyc.trans hsums.2
        exact le_trans (by exact_mod_cast hle) hV0_le
      have hb0_abs : ∀ c : Fin L, ((b0 c).natAbs : ℝ) ≤ (d / 200) * (m : ℝ) + 1 := by
        intro c
        have h1 := hE_c j0 c
        have h2 := hE_c j0 (cycSucc hL c)
        have hnat : (b0 c).natAbs ≤ max (clusterIn Vc (E j0) (cycSucc hL c)) (clusterOut Vc (E j0) c) := by
          dsimp only [b0]; omega
        rcases le_total (clusterIn Vc (E j0) (cycSucc hL c)) (clusterOut Vc (E j0) c) with hle | hle
        · have hle' : (b0 c).natAbs ≤ clusterOut Vc (E j0) c := by omega
          have hcast : ((b0 c).natAbs : ℝ) ≤ (clusterOut Vc (E j0) c : ℝ) := by exact_mod_cast hle'
          have : (0 : ℝ) ≤ (clusterIn Vc (E j0) c : ℝ) := by positivity
          linarith
        · have hle' : (b0 c).natAbs ≤ clusterIn Vc (E j0) (cycSucc hL c) := by omega
          have hcast : ((b0 c).natAbs : ℝ) ≤ (clusterIn Vc (E j0) (cycSucc hL c) : ℝ) := by exact_mod_cast hle'
          have : (0 : ℝ) ≤ (clusterOut Vc (E j0) (cycSucc hL c) : ℝ) := by positivity
          linarith
      obtain ⟨edges, hedges_R, hedges_bal, hedges_deg⟩ :=
        route_cluster_imbalance hL R ν d ε hν hd0 hcs b0 hb0_sum hb0_pos hb0_abs
          hMw_ge hε_route hstep_m hm
      -- Forbidden arcs `BadA = Be ∪ PrevQ` and forbidden vertices `ForbV = TouchE ∪ BadPrev`.
      let BadA : Finset (V × V) := Be ∪ PrevQ
      have hPrevQ_c : ∀ c : Fin L,
          (clusterOut Vc PrevQ c + clusterIn Vc PrevQ c : ℝ) ≤ (s : ℝ) * ((d / 50) * (m : ℝ) + 2) := by
        intro c
        have hout : clusterOut Vc PrevQ c ≤ ∑ j : Fin s, clusterOut Vc (Q j) c := by
          unfold clusterOut PrevQ
          rw [Finset.filter_biUnion]
          exact Finset.card_biUnion_le
        have hin : clusterIn Vc PrevQ c ≤ ∑ j : Fin s, clusterIn Vc (Q j) c := by
          unfold clusterIn PrevQ
          rw [Finset.filter_biUnion]
          exact Finset.card_biUnion_le
        have hsum : (clusterOut Vc PrevQ c + clusterIn Vc PrevQ c : ℝ) ≤
            ∑ j : Fin s, (clusterOut Vc (Q j) c + clusterIn Vc (Q j) c : ℝ) := by
          have hnat : clusterOut Vc PrevQ c + clusterIn Vc PrevQ c ≤
              ∑ j : Fin s, (clusterOut Vc (Q j) c + clusterIn Vc (Q j) c) := by
            rw [Finset.sum_add_distrib]; omega
          exact_mod_cast hnat
        calc (clusterOut Vc PrevQ c + clusterIn Vc PrevQ c : ℝ)
            ≤ ∑ j : Fin s, (clusterOut Vc (Q j) c + clusterIn Vc (Q j) c : ℝ) := hsum
          _ ≤ ∑ _j : Fin s, ((d / 50) * (m : ℝ) + 2) := Finset.sum_le_sum fun j _ => hQc j c
          _ = (s : ℝ) * ((d / 50) * (m : ℝ) + 2) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hBad_pair : ∀ p ∈ R, (pairArcCard BadA (Vc p.1) (Vc p.2) : ℝ) < (d / 8) * (m : ℝ) ^ 2 := by
        intro p hp
        have hBe0 : pairArcCard Be (Vc p.1) (Vc p.2) = 0 := by
          unfold pairArcCard; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
          intro a ha ⟨h1, h2⟩
          rcases hBe_V0 a ha with h0 | h0
          · exact Finset.disjoint_left.1 (hV0_disj p.1) h0 h1
          · exact Finset.disjoint_left.1 (hV0_disj p.2) h0 h2
        have hPQ_le : pairArcCard PrevQ (Vc p.1) (Vc p.2) ≤ clusterOut Vc PrevQ p.1 :=
          Finset.card_le_card fun a ha => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2.1⟩
        have hunion_le : pairArcCard BadA (Vc p.1) (Vc p.2) ≤ clusterOut Vc PrevQ p.1 := by
          have h1 : pairArcCard BadA (Vc p.1) (Vc p.2) ≤
              pairArcCard Be (Vc p.1) (Vc p.2) + pairArcCard PrevQ (Vc p.1) (Vc p.2) := by
            unfold pairArcCard BadA; rw [Finset.filter_union]; exact Finset.card_union_le _ _
          omega
        have hle_r : (pairArcCard BadA (Vc p.1) (Vc p.2) : ℝ) ≤ (s : ℝ) * ((d / 50) * (m : ℝ) + 2) := by
          have h1 : (pairArcCard BadA (Vc p.1) (Vc p.2) : ℝ) ≤ (clusterOut Vc PrevQ p.1 : ℝ) := by
            exact_mod_cast hunion_le
          have h2 : (0 : ℝ) ≤ (clusterIn Vc PrevQ p.1 : ℝ) := by positivity
          linarith [hPrevQ_c p.1]
        have hs_m : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show s ≤ m by omega)
        have hsm : (s : ℝ) * ((d / 50) * (m : ℝ) + 2) ≤ (m : ℝ) * ((d / 50) * (m : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right hs_m (by positivity)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        nlinarith
      let TouchE : Finset V := Finset.univ.filter (fun v : V => 0 < dOut (E j0) v + dIn (E j0) v)
      let BadPrev : Finset V := Finset.univ.filter (fun v : V => (s + 1) / 5 + 2 ≤ dOut PrevQ v + dIn PrevQ v)
      let ForbV : Finset V := TouchE ∪ BadPrev
      have hroom : ∀ c : Fin L,
          (((Vc c).filter (fun v => v ∈ ForbV)).card +
            edges.countP (fun p => decide (p.1 = c)) +
            edges.countP (fun p => decide (p.2 = c)) : ℝ) ≤ (m : ℝ) / 2 := by
        intro c
        have hT_card : (((Vc c).filter (fun v => v ∈ TouchE)).card : ℝ) ≤ (d / 200) * (m : ℝ) + 1 := by
          have hsum : ((Vc c).filter (fun v => v ∈ TouchE)).card ≤
              clusterOut Vc (E j0) c + clusterIn Vc (E j0) c := by
            rw [← sum_cluster_deg_eq_clusterOut_add_clusterIn Vc (E j0) c]
            calc ((Vc c).filter (fun v => v ∈ TouchE)).card
                = ∑ _v ∈ (Vc c).filter (fun v => v ∈ TouchE), 1 := by simp
              _ ≤ ∑ v ∈ (Vc c).filter (fun v => v ∈ TouchE), (dOut (E j0) v + dIn (E j0) v) :=
                  Finset.sum_le_sum fun v hv => (Finset.mem_filter.1 (Finset.mem_filter.1 hv).2).2
              _ ≤ ∑ v ∈ Vc c, (dOut (E j0) v + dIn (E j0) v) :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          exact le_trans (by exact_mod_cast hsum) (hE_c j0 c)
        have hB_card : (((Vc c).filter (fun v => v ∈ BadPrev)).card : ℝ) ≤ (d / 10) * (m : ℝ) + 10 := by
          cases hs0 : s with
          | zero =>
            have hPrev0 : PrevQ = ∅ := by
              ext a; simp only [PrevQ, Finset.mem_biUnion, Finset.mem_univ, true_and,
                Finset.not_mem_empty, iff_false]
              rintro ⟨j, _⟩; exact Nat.not_lt_zero j.1 (hs0 ▸ j.2)
            have hEmpty : (Vc c).filter (fun v => v ∈ BadPrev) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro v _ hvB
              simp only [BadPrev, Finset.mem_filter, Finset.mem_univ, true_and, hPrev0, dOut, dIn,
                Finset.filter_empty, Finset.card_empty] at hvB
              omega
            rw [hEmpty, Finset.card_empty]; simp; positivity
          | succ s' =>
            have hs_pos : (0 : ℝ) < (s : ℝ) := by rw [hs0]; positivity
            have hthresh : (s : ℝ) / 5 ≤ (((s + 1) / 5 + 2 : ℕ) : ℝ) := by
              have hnat : s ≤ 5 * ((s + 1) / 5 + 2) := by omega
              have hcast : (s : ℝ) ≤ 5 * (((s + 1) / 5 + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
              linarith
            have hmarkov : ((Vc c).filter (fun v => v ∈ BadPrev)).card * ((s + 1) / 5 + 2) ≤
                clusterOut Vc PrevQ c + clusterIn Vc PrevQ c := by
              rw [← sum_cluster_deg_eq_clusterOut_add_clusterIn Vc PrevQ c]
              calc ((Vc c).filter (fun v => v ∈ BadPrev)).card * ((s + 1) / 5 + 2)
                  = ∑ _v ∈ (Vc c).filter (fun v => v ∈ BadPrev), ((s + 1) / 5 + 2) := by
                      rw [Finset.sum_const, smul_eq_mul]
                _ ≤ ∑ v ∈ (Vc c).filter (fun v => v ∈ BadPrev), (dOut PrevQ v + dIn PrevQ v) :=
                    Finset.sum_le_sum fun v hv => (Finset.mem_filter.1 (Finset.mem_filter.1 hv).2).2
                _ ≤ ∑ v ∈ Vc c, (dOut PrevQ v + dIn PrevQ v) :=
                    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            have h1 : (((Vc c).filter (fun v => v ∈ BadPrev)).card : ℝ) * ((s : ℝ) / 5) ≤
                ((d / 10) * (m : ℝ) + 10) * ((s : ℝ) / 5) := by
              calc (((Vc c).filter (fun v => v ∈ BadPrev)).card : ℝ) * ((s : ℝ) / 5)
                  ≤ (((Vc c).filter (fun v => v ∈ BadPrev)).card : ℝ) * (((s + 1) / 5 + 2 : ℕ) : ℝ) :=
                    mul_le_mul_of_nonneg_left hthresh (by positivity)
                _ ≤ (clusterOut Vc PrevQ c + clusterIn Vc PrevQ c : ℝ) := by exact_mod_cast hmarkov
                _ ≤ (s : ℝ) * ((d / 50) * (m : ℝ) + 2) := hPrevQ_c c
                _ = ((d / 10) * (m : ℝ) + 10) * ((s : ℝ) / 5) := by ring
            exact le_of_mul_le_mul_right h1 (by positivity)
        have hF_le : ((Vc c).filter (fun v => v ∈ ForbV)).card ≤
            ((Vc c).filter (fun v => v ∈ TouchE)).card + ((Vc c).filter (fun v => v ∈ BadPrev)).card := by
          have hsub : (Vc c).filter (fun v => v ∈ ForbV) ⊆
              (Vc c).filter (fun v => v ∈ TouchE) ∪ (Vc c).filter (fun v => v ∈ BadPrev) := by
            intro v hv; rw [Finset.mem_filter] at hv
            rcases Finset.mem_union.1 hv.2 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hv.1, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hv.1, h2⟩)
          exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have hF_r : (((Vc c).filter (fun v => v ∈ ForbV)).card : ℝ) ≤
            (((Vc c).filter (fun v => v ∈ TouchE)).card : ℝ) + (((Vc c).filter (fun v => v ∈ BadPrev)).card : ℝ) := by
          exact_mod_cast hF_le
        have hed := hedges_deg c
        have hm_ge1000 : (1000 : ℝ) ≤ (m : ℝ) := by
          clear * - hd0 hd1 hdm_ge hm; nlinarith
        clear * - hd0 hd1 hm_ge1000 hT_card hB_card hF_r hed
        have hd_m : d * (m : ℝ) ≤ (m : ℝ) := by nlinarith
        linarith
      obtain ⟨M, hMD, hMBad, hMnoV0, hMnoF, hMdeg, _, hMout, hMin⟩ :=
        embed_edge_list_matching hd0 hε_d2 hε_half hm D BadA V0 Vc R
          hVc_card hVc_disj hV0_disj hR_loopless hR_reg hBad_pair ForbV edges hedges_R hroom
      have hM_Be : Disjoint Be M := (Finset.disjoint_union_right.1 hMBad).1.symm
      have hM_Prev : Disjoint M PrevQ := (Finset.disjoint_union_right.1 hMBad).2
      have hM_Ej0 : Disjoint (E j0) M :=
        Finset.disjoint_of_subset_left (by rw [hBe_eq]; exact Finset.subset_biUnion_of_mem E (Finset.mem_univ j0)) hM_Be
      -- Define extended `Q' : Fin (s + 1) → Finset (V × V)`.
      let Q' : Fin (s + 1) → Finset (V × V) := fun j =>
        if h : j.1 < s then Q ⟨j.1, h⟩ else M
      refine ⟨Q', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; dsimp only [Q']; split_ifs with h
        · exact hQD ⟨j.1, h⟩
        · exact hMD
      · intro j; dsimp only [Q']; split_ifs with h
        · exact hQBe ⟨j.1, h⟩
        · exact hM_Be
      · intro j a ha; dsimp only [Q'] at ha; split_ifs at ha with h
        · exact hQnoV0 ⟨j.1, h⟩ a ha
        · exact hMnoV0 a ha
      · intro j1 j2 hne; dsimp only [Q']
        by_cases h1 : j1.1 < s <;> by_cases h2 : j2.1 < s <;> simp only [h1, h2, ↓reduceDIte]
        · exact hQdisj ⟨j1.1, h1⟩ ⟨j2.1, h2⟩ (fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq)))
        · exact (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem Q (Finset.mem_univ (⟨j1.1, h1⟩ : Fin s))) hM_Prev).symm
        · exact Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem Q (Finset.mem_univ (⟨j2.1, h2⟩ : Fin s))) hM_Prev
        · exfalso; exact hne (Fin.ext (by have := j1.2; have := j2.2; omega))
      · intro j v; dsimp only [Q']; split_ifs with h
        · exact hQdeg ⟨j.1, h⟩ v
        · exact hMdeg v
      · intro j v hv; dsimp only [Q']; split_ifs with h
        · exact hEQv ⟨j.1, h⟩ v hv
        · have hj_eq : (⟨j.1, lt_of_lt_of_le j.2 hs_le⟩ : Fin rE) = j0 :=
            Fin.ext (by change j.1 = s; have := j.2; omega)
          rw [hj_eq]
          have hout : dOut (E j0 ∪ M) v = dOut (E j0) v + dOut M v := by
            unfold dOut; rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hM_Ej0)]
          have hin : dIn (E j0 ∪ M) v = dIn (E j0) v + dIn M v := by
            unfold dIn; rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hM_Ej0)]
          rw [hout, hin]
          by_cases hM0 : dOut M v + dIn M v = 0
          · have := hE_acyc j0 v hv; omega
          · have hv_notT : v ∉ TouchE := by
              have hv_notF : v ∉ ForbV := by
                by_cases ho : 0 < dOut M v
                · obtain ⟨a, ha⟩ := Finset.card_pos.1 ho; rw [Finset.mem_filter] at ha
                  exact ha.2 ▸ (hMnoF a ha.1).1
                · have hi : 0 < dIn M v := by omega
                  obtain ⟨a, ha⟩ := Finset.card_pos.1 hi; rw [Finset.mem_filter] at ha
                  exact ha.2 ▸ (hMnoF a ha.1).2
              exact fun hT => hv_notF (Finset.mem_union_left _ hT)
            have hE0 : dOut (E j0) v + dIn (E j0) v = 0 := by
              by_contra hpos; exact hv_notT (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
            have := hMdeg v; omega
      · intro j c; dsimp only [Q']; split_ifs with h
        · exact hEQbal ⟨j.1, h⟩ c
        · have hj_eq : (⟨j.1, lt_of_lt_of_le j.2 hs_le⟩ : Fin rE) = j0 :=
            Fin.ext (by change j.1 = s; have := j.2; omega)
          rw [hj_eq]
          have hout : clusterOut Vc (E j0 ∪ M) c = clusterOut Vc (E j0) c + clusterOut Vc M c := by
            unfold clusterOut; rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hM_Ej0)]
          have hin : clusterIn Vc (E j0 ∪ M) (cycSucc hL c) =
              clusterIn Vc (E j0) (cycSucc hL c) + clusterIn Vc M (cycSucc hL c) := by
            unfold clusterIn; rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hM_Ej0)]
          rw [hout, hin, hMout c, hMin (cycSucc hL c)]
          have hb := hedges_bal c
          dsimp only [b0] at hb
          omega
      · intro j c; dsimp only [Q']; split_ifs with h
        · exact hQc ⟨j.1, h⟩ c
        · rw [hMout c, hMin c]; exact hedges_deg c
      · intro s' hs' v hv
        by_cases hlt : s' ≤ s
        · have hbi : (Finset.univ.filter (fun j : Fin (s + 1) => j.1 < s')).biUnion Q' =
              (Finset.univ.filter (fun j : Fin s => j.1 < s')).biUnion Q := by
            ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Q']
            constructor
            · rintro ⟨j, hj, ha⟩
              have hj' : j.1 < s := by omega
              simp only [hj', ↓reduceDIte] at ha
              exact ⟨⟨j.1, hj'⟩, hj, ha⟩
            · rintro ⟨j, hj, ha⟩
              exact ⟨⟨j.1, by omega⟩, hj, by simp [j.2, ha]⟩
          rw [hbi]; exact hQpre s' hlt v hv
        · have hs'_eq : s' = s + 1 := by omega
          subst hs'_eq
          have hbi : (Finset.univ.filter (fun j : Fin (s + 1) => j.1 < s + 1)).biUnion Q' = M ∪ PrevQ := by
            ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union, PrevQ, Q']
            constructor
            · rintro ⟨j, _, ha⟩
              by_cases h : j.1 < s
              · simp only [h, ↓reduceDIte] at ha; exact Or.inr ⟨⟨j.1, h⟩, ha⟩
              · simp only [h, ↓reduceDIte] at ha; exact Or.inl ha
            · rintro (ha | ⟨j, ha⟩)
              · exact ⟨⟨s, by omega⟩, by omega, by simp [ha]⟩
              · exact ⟨⟨j.1, by omega⟩, by have := j.2; omega, by simp [j.2, ha]⟩
          rw [hbi]
          have hout : dOut (M ∪ PrevQ) v = dOut M v + dOut PrevQ v := by
            unfold dOut; rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hM_Prev)]
          have hin : dIn (M ∪ PrevQ) v = dIn M v + dIn PrevQ v := by
            unfold dIn; rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hM_Prev)]
          rw [hout, hin]
          by_cases hM0 : dOut M v + dIn M v = 0
          · have hPeq : PrevQ = (Finset.univ.filter (fun j : Fin s => j.1 < s)).biUnion Q := by
              ext a; simp [PrevQ, Fin.is_lt]
            have := hQpre s le_rfl v hv
            rw [← hPeq] at this; omega
          · have hv_notB : v ∉ BadPrev := by
              have hv_notF : v ∉ ForbV := by
                by_cases ho : 0 < dOut M v
                · obtain ⟨a, ha⟩ := Finset.card_pos.1 ho; rw [Finset.mem_filter] at ha
                  exact ha.2 ▸ (hMnoF a ha.1).1
                · have hi : 0 < dIn M v := by omega
                  obtain ⟨a, ha⟩ := Finset.card_pos.1 hi; rw [Finset.mem_filter] at ha
                  exact ha.2 ▸ (hMnoF a ha.1).2
              exact fun hB => hv_notF (Finset.mem_union_right _ hB)
            have hltP : dOut PrevQ v + dIn PrevQ v < (s + 1) / 5 + 2 := by
              by_contra hge; push_neg at hge
              exact hv_notB (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
            have := hMdeg v; omega
  obtain ⟨Q, hQD, hQBe, hQnoV0, hQdisj, hQdeg, hEQv, hEQbal, hQc, hQpre⟩ := hpref rE le_rfl
  let Bq : Finset (V × V) := Finset.univ.biUnion Q
  refine ⟨Bq, Q, ?_, ?_, ?_, hQdisj, rfl, hQdeg, hEQv, hEQbal, hQpre, ?_, ?_, ?_⟩
  · rw [Finset.biUnion_subset]; intro j _; exact hQD j
  · rw [Finset.disjoint_biUnion_right]; intro j _; exact hQBe j
  · intro a ha; rw [Finset.mem_biUnion] at ha; obtain ⟨j, _, haj⟩ := ha; exact hQnoV0 j a haj
  · -- `pairArcCard Bq (Vc p.1) (Vc p.2) ≤ (d / 16) * m^2`
    intro p _
    have hle1 : pairArcCard Bq (Vc p.1) (Vc p.2) ≤ clusterOut Vc Bq p.1 :=
      Finset.card_le_card fun a ha => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2.1⟩
    have hle2 : clusterOut Vc Bq p.1 ≤ ∑ j : Fin rE, clusterOut Vc (Q j) p.1 := by
      unfold clusterOut Bq; rw [Finset.filter_biUnion]; exact Finset.card_biUnion_le
    have hle3 : (∑ j : Fin rE, clusterOut Vc (Q j) p.1 : ℝ) ≤ (rE : ℝ) * ((d / 50) * (m : ℝ) + 2) := by
      have h1 : (∑ j : Fin rE, (clusterOut Vc (Q j) p.1 : ℝ)) ≤ ∑ _j : Fin rE, ((d / 50) * (m : ℝ) + 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hq := hQc j p.1
        have hi : (0 : ℝ) ≤ (clusterIn Vc (Q j) p.1 : ℝ) := by positivity
        linarith
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      simpa using h1
    have hle_r : (pairArcCard Bq (Vc p.1) (Vc p.2) : ℝ) ≤ (rE : ℝ) * ((d / 50) * (m : ℝ) + 2) :=
      le_trans (by exact_mod_cast le_trans hle1 hle2) hle3
    have hrE_m : (rE : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrE_le_m
    have hrm : (rE : ℝ) * ((d / 50) * (m : ℝ) + 2) ≤ (m : ℝ) * ((d / 50) * (m : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right hrE_m (by positivity)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    clear * - hle_r hrm hdm_ge hm_pos; nlinarith
  · -- `hEQ_avoid_D_out`
    intro j i u hu
    have hD := hD_cyc_out i u hu
    let S_D := (Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ D)
    let S_good := (Vc (cycSucc hL i)).filter (fun w =>
      (u, w) ∈ D ∧ dOut (E j ∪ Q j) w = 0 ∧ dIn (E j ∪ Q j) w = 0)
    let S_touch := (Vc (cycSucc hL i)).filter (fun w => 0 < dOut (E j ∪ Q j) w + dIn (E j ∪ Q j) w)
    have hSD_eq : S_D.card = pairArcCard D {u} (Vc (cycSucc hL i)) := by
      unfold pairArcCard S_D
      refine Finset.card_bij (fun w _ => (u, w)) ?_ ?_ ?_
      · intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.2, Finset.mem_singleton_self u, hw.1⟩
      · intro w1 _ w2 _ h; exact (Prod.mk.inj h).2
      · intro a ha; rw [Finset.mem_filter] at ha
        have ha1 : a.1 = u := Finset.mem_singleton.1 ha.2.1
        exact ⟨a.2, Finset.mem_filter.2 ⟨ha.2.2, ha1 ▸ ha.1⟩, Prod.ext ha1.symm rfl⟩
    have hsub : S_D ⊆ S_good ∪ S_touch := by
      intro w hw; rw [Finset.mem_filter] at hw
      by_cases h0 : dOut (E j ∪ Q j) w + dIn (E j ∪ Q j) w = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hw.1, hw.2, by omega, by omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw.1, by omega⟩)
    have htouch_le : (S_touch.card : ℝ) ≤ (d / 40) * (m : ℝ) + 3 := by
      have hdisj_EQ : Disjoint (E j) (Q j) :=
        Finset.disjoint_of_subset_left (by rw [hBe_eq]; exact Finset.subset_biUnion_of_mem E (Finset.mem_univ j)) (hQBe j)
      have h1 : S_touch.card ≤ clusterOut Vc (E j ∪ Q j) (cycSucc hL i) + clusterIn Vc (E j ∪ Q j) (cycSucc hL i) := by
        rw [← sum_cluster_deg_eq_clusterOut_add_clusterIn Vc (E j ∪ Q j) (cycSucc hL i)]
        calc S_touch.card = ∑ _w ∈ S_touch, 1 := by simp
          _ ≤ ∑ w ∈ S_touch, (dOut (E j ∪ Q j) w + dIn (E j ∪ Q j) w) :=
              Finset.sum_le_sum fun w hw => (Finset.mem_filter.1 hw).2
          _ ≤ ∑ w ∈ Vc (cycSucc hL i), (dOut (E j ∪ Q j) w + dIn (E j ∪ Q j) w) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have h2 : clusterOut Vc (E j ∪ Q j) (cycSucc hL i) + clusterIn Vc (E j ∪ Q j) (cycSucc hL i) =
          (clusterOut Vc (E j) (cycSucc hL i) + clusterIn Vc (E j) (cycSucc hL i)) +
          (clusterOut Vc (Q j) (cycSucc hL i) + clusterIn Vc (Q j) (cycSucc hL i)) := by
        unfold clusterOut clusterIn
        rw [Finset.filter_union, Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_EQ),
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_EQ)]; omega
      have hcast : (S_touch.card : ℝ) ≤
          (clusterOut Vc (E j) (cycSucc hL i) + clusterIn Vc (E j) (cycSucc hL i) : ℝ) +
          (clusterOut Vc (Q j) (cycSucc hL i) + clusterIn Vc (Q j) (cycSucc hL i) : ℝ) := by
        exact_mod_cast (h2 ▸ h1)
      linarith [hE_c j (cycSucc hL i), hQc j (cycSucc hL i)]
    have hcard_le : S_D.card ≤ S_good.card + S_touch.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcard_r : (S_D.card : ℝ) ≤ (S_good.card : ℝ) + (S_touch.card : ℝ) := by exact_mod_cast hcard_le
    rw [hSD_eq] at hcard_r
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hεm : ε * (m : ℝ) ≤ (d / 16) * (m : ℝ) := mul_le_mul_of_nonneg_right hε_d (le_of_lt hm_pos)
    linarith
  · -- `hEQ_avoid_D_in`
    intro j i w hw
    have hD := hD_cyc_in i w hw
    let S_D := (Vc i).filter (fun u => (u, w) ∈ D)
    let S_good := (Vc i).filter (fun u =>
      (u, w) ∈ D ∧ dOut (E j ∪ Q j) u = 0 ∧ dIn (E j ∪ Q j) u = 0)
    let S_touch := (Vc i).filter (fun u => 0 < dOut (E j ∪ Q j) u + dIn (E j ∪ Q j) u)
    have hSD_eq : S_D.card = pairArcCard D (Vc i) {w} := by
      unfold pairArcCard S_D
      refine Finset.card_bij (fun u _ => (u, w)) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢; exact ⟨hu.2, hu.1, Finset.mem_singleton_self w⟩
      · intro u1 _ u2 _ h; exact (Prod.mk.inj h).1
      · intro a ha; rw [Finset.mem_filter] at ha
        have ha2 : a.2 = w := Finset.mem_singleton.1 ha.2.2
        exact ⟨a.1, Finset.mem_filter.2 ⟨ha.2.1, ha2 ▸ ha.1⟩, Prod.ext rfl ha2.symm⟩
    have hsub : S_D ⊆ S_good ∪ S_touch := by
      intro u hu; rw [Finset.mem_filter] at hu
      by_cases h0 : dOut (E j ∪ Q j) u + dIn (E j ∪ Q j) u = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu.1, hu.2, by omega, by omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu.1, by omega⟩)
    have htouch_le : (S_touch.card : ℝ) ≤ (d / 40) * (m : ℝ) + 3 := by
      have hdisj_EQ : Disjoint (E j) (Q j) :=
        Finset.disjoint_of_subset_left (by rw [hBe_eq]; exact Finset.subset_biUnion_of_mem E (Finset.mem_univ j)) (hQBe j)
      have h1 : S_touch.card ≤ clusterOut Vc (E j ∪ Q j) i + clusterIn Vc (E j ∪ Q j) i := by
        rw [← sum_cluster_deg_eq_clusterOut_add_clusterIn Vc (E j ∪ Q j) i]
        calc S_touch.card = ∑ _u ∈ S_touch, 1 := by simp
          _ ≤ ∑ u ∈ S_touch, (dOut (E j ∪ Q j) u + dIn (E j ∪ Q j) u) :=
              Finset.sum_le_sum fun u hu => (Finset.mem_filter.1 hu).2
          _ ≤ ∑ u ∈ Vc i, (dOut (E j ∪ Q j) u + dIn (E j ∪ Q j) u) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have h2 : clusterOut Vc (E j ∪ Q j) i + clusterIn Vc (E j ∪ Q j) i =
          (clusterOut Vc (E j) i + clusterIn Vc (E j) i) +
          (clusterOut Vc (Q j) i + clusterIn Vc (Q j) i) := by
        unfold clusterOut clusterIn
        rw [Finset.filter_union, Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_EQ),
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_EQ)]; omega
      have hcast : (S_touch.card : ℝ) ≤
          (clusterOut Vc (E j) i + clusterIn Vc (E j) i : ℝ) +
          (clusterOut Vc (Q j) i + clusterIn Vc (Q j) i : ℝ) := by
        exact_mod_cast (h2 ▸ h1)
      linarith [hE_c j i, hQc j i]
    have hcard_le : S_D.card ≤ S_good.card + S_touch.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcard_r : (S_D.card : ℝ) ≤ (S_good.card : ℝ) + (S_touch.card : ℝ) := by exact_mod_cast hcard_le
    rw [hSD_eq] at hcard_r
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hεm : ε * (m : ℝ) ≤ (d / 16) * (m : ℝ) := mul_le_mul_of_nonneg_right hε_d (le_of_lt hm_pos)
    linarith

end BalLayers

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc
