import Mathlib
import ErdosFaberLovasz.Specs.Thm61Tools
import ErdosFaberLovasz.Specs.Molloy64Tools
import ErdosFaberLovasz.Impl.Thm61.Molloy64.PeelExt
import ErdosFaberLovasz.Impl.Thm61.Molloy64.Expect
import ErdosFaberLovasz.Impl.Thm61.Molloy64.Talagrand
import ErdosFaberLovasz.Impl.Thm61.Molloy64.LLL

open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Molloy64Tools
open scoped BigOperators

namespace ErdosFaberLovasz.Impl.Thm61.Molloy64

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma cast_choose_two (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.choose n 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hR : (2 : ℝ) * ((Nat.choose n 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 : ((2 * Nat.choose n 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn] at h1
    simpa using h1
  linarith

private lemma nonEdgeCountInNB_ge_sub (G : SimpleGraph V) (v : V) :
    (((graphDeg G v).choose 2 : ℕ) : ℝ) - ((graphNeighbourEdges V G v : ℕ) : ℝ) ≤
      (nonEdgeCountInNB G v : ℝ) := by
  classical
  have hcard : (G.neighborFinset v).card = graphDeg G v := by
    unfold graphDeg
    convert SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := v)
  unfold nonEdgeCountInNB
  have hcast : ((G.neighborFinset v).card.choose 2) = (graphDeg G v).choose 2 := by
    rw [hcard]
  rw [hcast]
  by_cases hle : graphNeighbourEdges V G v ≤ (graphDeg G v).choose 2
  · rw [Nat.cast_sub hle]
  · have hlt : (((graphDeg G v).choose 2 : ℕ) : ℝ) < (graphNeighbourEdges V G v : ℝ) := by
      exact_mod_cast lt_of_not_ge hle
    have h0 : (0 : ℝ) ≤ ((((graphDeg G v).choose 2 - graphNeighbourEdges V G v : ℕ) : ℝ)) :=
      Nat.cast_nonneg _
    linarith

private lemma Dset_subset_Aset (G : SimpleGraph V) (k : ℕ) (σ : V → Fin k) (v : V) :
    Dset G k σ v ⊆ Aset G k σ v := by
  classical
  exact Finset.filter_subset _ _

private lemma Acount_sub_Dcount_le_repeated (G : SimpleGraph V) (k : ℕ) (σ : V → Fin k) (v : V) :
    Acount G k σ v - Dcount G k σ v ≤ repeatedRetainedColours G k σ v := by
  classical
  have hsub : Dset G k σ v ⊆ Aset G k σ v := Dset_subset_Aset G k σ v
  rw [Acount, Dcount, ← Finset.card_sdiff hsub]
  unfold repeatedRetainedColours
  apply Finset.card_le_card
  intro c hc
  rw [Finset.mem_sdiff] at hc
  rcases hc with ⟨hcA, hcD⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ c, ?_⟩
  unfold Aset at hcA
  rw [Finset.mem_filter] at hcA
  rcases hcA with ⟨_, u, hu, w, hw, hne, hnadj, hσu, hσw⟩
  have hret : ∀ x ∈ G.neighborFinset v, σ x = c → x ∈ retainedNeighbours G k σ v := by
    intro x hx hσx
    unfold retainedNeighbours
    rw [Finset.mem_filter]
    refine ⟨hx, ?_⟩
    intro z hz hσz
    apply hcD
    unfold Dset
    rw [Finset.mem_filter]
    refine ⟨?_, x, hx, hσx, z, hz, hσz.trans hσx⟩
    unfold Aset
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ c, u, hu, w, hw, hne, hnadj, hσu, hσw⟩
  have hu' : u ∈ (retainedNeighbours G k σ v).filter (fun x => σ x = c) := by
    rw [Finset.mem_filter]
    exact ⟨hret u hu hσu, hσu⟩
  have hw' : w ∈ (retainedNeighbours G k σ v).filter (fun x => σ x = c) := by
    rw [Finset.mem_filter]
    exact ⟨hret w hw hσw, hσw⟩
  have hpair : ({u, w} : Finset V) ⊆ (retainedNeighbours G k σ v).filter (fun x => σ x = c) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hu'
    · exact hw'
  calc 2 = ({u, w} : Finset V).card := (Finset.card_pair hne).symm
    _ ≤ ((retainedNeighbours G k σ v).filter (fun x => σ x = c)).card := Finset.card_le_card hpair

private lemma Acount_oneLipschitz (G : SimpleGraph V) (k : ℕ) (v : V) :
    IsOneLipschitz (fun σ => Acount G k σ v) := by
  classical
  intro σ x c
  unfold Acount
  have hsub : Aset G k σ v \ {σ x} ⊆ Aset G k (Function.update σ x c) v := by
    intro col hcol
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hcol
    rcases hcol with ⟨hA, hne_col⟩
    unfold Aset at hA ⊢
    rw [Finset.mem_filter] at hA ⊢
    rcases hA with ⟨_, u, hu, w, hw, huw, hnadj, hσu, hσw⟩
    refine ⟨Finset.mem_univ col, u, hu, w, hw, huw, hnadj, ?_, ?_⟩
    · have hux : u ≠ x := fun h => hne_col (by rw [← h, hσu])
      rw [Function.update_of_ne hux, hσu]
    · have hwx : w ≠ x := fun h => hne_col (by rw [← h, hσw])
      rw [Function.update_of_ne hwx, hσw]
  have h1 : (Aset G k σ v).card ≤ (Aset G k σ v \ {σ x}).card + 1 := by
    have := Finset.card_sdiff_add_card_inter (Aset G k σ v) ({σ x} : Finset (Fin k))
    have hle : (Aset G k σ v ∩ {σ x}).card ≤ 1 := by
      calc (Aset G k σ v ∩ {σ x}).card ≤ ({σ x} : Finset (Fin k)).card :=
            Finset.card_le_card Finset.inter_subset_right
        _ = 1 := Finset.card_singleton _
    omega
  exact le_trans h1 (Nat.add_le_add_right (Finset.card_le_card hsub) 1)

private lemma Dcount_oneLipschitz (G : SimpleGraph V) (k : ℕ) (v : V) :
    IsOneLipschitz (fun σ => Dcount G k σ v) := by
  classical
  intro σ x c
  unfold Dcount
  have hsub : Dset G k σ v \ {σ x} ⊆ Dset G k (Function.update σ x c) v := by
    intro col hcol
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hcol
    rcases hcol with ⟨hD, hne_col⟩
    unfold Dset at hD ⊢
    rw [Finset.mem_filter] at hD ⊢
    rcases hD with ⟨hA, u', hu', hσu', z, hz, hσz⟩
    unfold Aset at hA ⊢
    rw [Finset.mem_filter] at hA ⊢
    rcases hA with ⟨_, u, hu, w, hw, huw, hnadj, hσu, hσw⟩
    refine ⟨⟨Finset.mem_univ col, u, hu, w, hw, huw, hnadj, ?_, ?_⟩, u', hu', ?_, z, hz, ?_⟩
    · have hux : u ≠ x := fun h => hne_col (by rw [← h, hσu])
      rw [Function.update_of_ne hux, hσu]
    · have hwx : w ≠ x := fun h => hne_col (by rw [← h, hσw])
      rw [Function.update_of_ne hwx, hσw]
    · have hu'x : u' ≠ x := fun h => hne_col (by rw [← h, hσu'])
      rw [Function.update_of_ne hu'x, hσu']
    · have hzx : z ≠ x := fun h => hne_col (by rw [← h, hσz])
      rw [Function.update_of_ne hzx, hσz]
  have h1 : (Dset G k σ v).card ≤ (Dset G k σ v \ {σ x}).card + 1 := by
    have := Finset.card_sdiff_add_card_inter (Dset G k σ v) ({σ x} : Finset (Fin k))
    have hle : (Dset G k σ v ∩ {σ x}).card ≤ 1 := by
      calc (Dset G k σ v ∩ {σ x}).card ≤ ({σ x} : Finset (Fin k)).card :=
            Finset.card_le_card Finset.inter_subset_right
        _ = 1 := Finset.card_singleton _
    omega
  exact le_trans h1 (Nat.add_le_add_right (Finset.card_le_card hsub) 1)

private lemma Acount_certifiable (G : SimpleGraph V) (k : ℕ) (v : V) :
    IsRCertifiable 2 (fun σ => Acount G k σ v) := by
  classical
  intro σ s hs
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hs
  have hex : ∀ c ∈ T, ∃ p : V × V, p.1 ∈ G.neighborFinset v ∧ p.2 ∈ G.neighborFinset v ∧
      p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ σ p.1 = c ∧ σ p.2 = c := by
    intro c hc
    have hA := hTsub hc
    unfold Aset at hA
    rw [Finset.mem_filter] at hA
    rcases hA with ⟨_, u, hu, w, hw, huw, hnadj, hσu, hσw⟩
    exact ⟨(u, w), hu, hw, huw, hnadj, hσu, hσw⟩
  choose f hf using hex
  let S : Finset V := T.attach.biUnion (fun c => {(f c.1 c.2).1, (f c.1 c.2).2})
  refine ⟨S, ?_, ?_⟩
  · calc S.card ≤ ∑ c ∈ T.attach, ({(f c.1 c.2).1, (f c.1 c.2).2} : Finset V).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ T.attach, 2 := Finset.sum_le_sum (fun _ _ => Finset.card_le_two)
      _ = 2 * T.card := by simp [mul_comm]
      _ = 2 * s := by rw [hTcard]
  · intro σ' hσ'
    rw [← hTcard]
    apply Finset.card_le_card
    intro c hc
    obtain ⟨hu, hw, huw, hnadj, hσu, hσw⟩ := hf c hc
    have h1 : (f c hc).1 ∈ S := Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, by simp⟩
    have h2 : (f c hc).2 ∈ S := Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, by simp⟩
    unfold Aset
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ c, (f c hc).1, hu, (f c hc).2, hw, huw, hnadj,
      (hσ' _ h1).trans hσu, (hσ' _ h2).trans hσw⟩

private lemma Dcount_certifiable (G : SimpleGraph V) (k : ℕ) (v : V) :
    IsRCertifiable 4 (fun σ => Dcount G k σ v) := by
  classical
  intro σ s hs
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hs
  have hex : ∀ c ∈ T, ∃ q : (V × V) × (V × V),
      q.1.1 ∈ G.neighborFinset v ∧ q.1.2 ∈ G.neighborFinset v ∧
      q.1.1 ≠ q.1.2 ∧ ¬ G.Adj q.1.1 q.1.2 ∧ σ q.1.1 = c ∧ σ q.1.2 = c ∧
      q.2.1 ∈ G.neighborFinset v ∧ σ q.2.1 = c ∧
      q.2.2 ∈ G.neighborFinset q.2.1 ∧ σ q.2.2 = c := by
    intro c hc
    have hD := hTsub hc
    unfold Dset at hD
    rw [Finset.mem_filter] at hD
    rcases hD with ⟨hA, u', hu', hσu', z, hz, hσz⟩
    unfold Aset at hA
    rw [Finset.mem_filter] at hA
    rcases hA with ⟨_, u, hu, w, hw, huw, hnadj, hσu, hσw⟩
    exact ⟨((u, w), (u', z)), hu, hw, huw, hnadj, hσu, hσw, hu', hσu', hz, hσz⟩
  choose f hf using hex
  let S : Finset V := T.attach.biUnion (fun c =>
    {(f c.1 c.2).1.1, (f c.1 c.2).1.2, (f c.1 c.2).2.1, (f c.1 c.2).2.2})
  refine ⟨S, ?_, ?_⟩
  · calc S.card ≤ ∑ c ∈ T.attach,
          ({(f c.1 c.2).1.1, (f c.1 c.2).1.2, (f c.1 c.2).2.1, (f c.1 c.2).2.2} : Finset V).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ T.attach, 4 := by
          refine Finset.sum_le_sum (fun c _ => ?_)
          have h1 := Finset.card_insert_le (f c.1 c.2).1.1
            {(f c.1 c.2).1.2, (f c.1 c.2).2.1, (f c.1 c.2).2.2}
          have h2 := Finset.card_insert_le (f c.1 c.2).1.2
            {(f c.1 c.2).2.1, (f c.1 c.2).2.2}
          have h3 := Finset.card_insert_le (f c.1 c.2).2.1 {(f c.1 c.2).2.2}
          have h4 : ({(f c.1 c.2).2.2} : Finset V).card = 1 := Finset.card_singleton _
          omega
      _ = 4 * T.card := by simp [mul_comm]
      _ = 4 * s := by rw [hTcard]
  · intro σ' hσ'
    rw [← hTcard]
    apply Finset.card_le_card
    intro c hc
    obtain ⟨hu, hw, huw, hnadj, hσu, hσw, hu', hσu', hz, hσz⟩ := hf c hc
    have h1 : (f c hc).1.1 ∈ S := Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, by simp⟩
    have h2 : (f c hc).1.2 ∈ S := Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, by simp⟩
    have h3 : (f c hc).2.1 ∈ S := Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, by simp⟩
    have h4 : (f c hc).2.2 ∈ S := Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, by simp⟩
    unfold Dset Aset
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ c, (f c hc).1.1, hu, (f c hc).1.2, hw, huw, hnadj,
      (hσ' _ h1).trans hσu, (hσ' _ h2).trans hσw⟩,
      (f c hc).2.1, hu', (hσ' _ h3).trans hσu', (f c hc).2.2, hz, (hσ' _ h4).trans hσz⟩

private lemma mean_le_const {k : ℕ} (hk : 1 ≤ k) (f : (V → Fin k) → ℕ) (B : ℕ)
    (hB : ∀ σ, f σ ≤ B) : mean f ≤ (B : ℝ) := by
  unfold mean
  have hpos : (0 : ℝ) < (Fintype.card (V → Fin k) : ℝ) := by
    have : 0 < Fintype.card (V → Fin k) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    exact_mod_cast this
  rw [div_le_iff₀ hpos]
  calc ∑ σ : V → Fin k, (f σ : ℝ)
      ≤ ∑ _σ : V → Fin k, (B : ℝ) := Finset.sum_le_sum (fun σ _ => by exact_mod_cast hB σ)
    _ = (B : ℝ) * (Fintype.card (V → Fin k) : ℝ) := by simp [mul_comm]

private lemma prob_mono {k : ℕ} {P Q : (V → Fin k) → Prop} (h : ∀ σ, P σ → Q σ) :
    prob P ≤ prob Q := by
  classical
  unfold prob
  gcongr
  intro σ hσ
  exact h σ hσ

private lemma prob_or_le {k : ℕ} (P Q : (V → Fin k) → Prop) :
    prob (fun σ => P σ ∨ Q σ) ≤ prob P + prob Q := by
  classical
  unfold prob
  rw [← add_div]
  have hden : (0 : ℝ) ≤ (Fintype.card (V → Fin k) : ℝ) := Nat.cast_nonneg _
  refine div_le_div_of_nonneg_right ?_ hden
  have hsub : Finset.univ.filter (fun σ => P σ ∨ Q σ) ⊆
      Finset.univ.filter P ∪ Finset.univ.filter Q := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hσ.2 with hp | hq
    · exact Or.inl ⟨hσ.1, hp⟩
    · exact Or.inr ⟨hσ.1, hq⟩
  have hcard : (Finset.univ.filter (fun σ => P σ ∨ Q σ)).card ≤
      (Finset.univ.filter P).card + (Finset.univ.filter Q).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hR : (((Finset.univ.filter (fun σ => P σ ∨ Q σ)).card : ℕ) : ℝ) ≤
      (((Finset.univ.filter P).card : ℕ) : ℝ) + (((Finset.univ.filter Q).card : ℕ) : ℝ) := by
    exact_mod_cast hcard
  convert hR

/-- Closed 2-ball around `v` in `G`. -/
noncomputable def ball2 (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact insert v (G.neighborFinset v ∪ (G.neighborFinset v).biUnion (fun u => G.neighborFinset u))

private lemma ball2_card_le (G : SimpleGraph V) (Δ : ℕ) (hΔ : graphMaxDegree V G ≤ Δ) (v : V) :
    (ball2 G v).card ≤ 1 + Δ + Δ * Δ := by
  classical
  have hdeg : ∀ u : V, (G.neighborFinset u).card ≤ Δ := by
    intro u
    have h1 : G.degree u ≤ graphMaxDegree V G := by
      unfold graphMaxDegree
      exact Finset.le_sup (f := fun x => G.degree x) (Finset.mem_univ u)
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
    exact le_trans h1 hΔ
  unfold ball2
  have h1 := Finset.card_insert_le v (G.neighborFinset v ∪ (G.neighborFinset v).biUnion (fun u => G.neighborFinset u))
  have h2 := Finset.card_union_le (G.neighborFinset v) ((G.neighborFinset v).biUnion (fun u => G.neighborFinset u))
  have h3 : ((G.neighborFinset v).biUnion (fun u => G.neighborFinset u)).card ≤ Δ * Δ := by
    calc ((G.neighborFinset v).biUnion (fun u => G.neighborFinset u)).card
        ≤ ∑ u ∈ G.neighborFinset v, (G.neighborFinset u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ G.neighborFinset v, Δ := Finset.sum_le_sum (fun u _ => hdeg u)
      _ = (G.neighborFinset v).card * Δ := by simp
      _ ≤ Δ * Δ := Nat.mul_le_mul_right Δ (hdeg v)
  have hv := hdeg v
  omega

private lemma mem_ball2_symm (G : SimpleGraph V) {v w : V} (h : w ∈ ball2 G v) :
    v ∈ ball2 G w := by
  classical
  unfold ball2 at h ⊢
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
    SimpleGraph.mem_neighborFinset] at h ⊢
  rcases h with rfl | hvw | ⟨u, hvu, huw⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hvw.symm)
  · exact Or.inr (Or.inr ⟨u, huw.symm, hvu.symm⟩)

private lemma ball2_overlap_card_le (G : SimpleGraph V) (Δ : ℕ) (hΔ : graphMaxDegree V G ≤ Δ) (v : V) :
    (Finset.univ.filter (fun w : V => w ≠ v ∧ ¬ Disjoint (ball2 G v) (ball2 G w))).card ≤
      (1 + Δ + Δ * Δ) * (1 + Δ + Δ * Δ) := by
  classical
  have hsub : Finset.univ.filter (fun w : V => w ≠ v ∧ ¬ Disjoint (ball2 G v) (ball2 G w)) ⊆
      (ball2 G v).biUnion (fun x => ball2 G x) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.not_disjoint_iff] at hw
    rcases hw.2.2 with ⟨x, hxv, hxw⟩
    exact Finset.mem_biUnion.mpr ⟨x, hxv, mem_ball2_symm G hxw⟩
  calc (Finset.univ.filter (fun w : V => w ≠ v ∧ ¬ Disjoint (ball2 G v) (ball2 G w))).card
      ≤ ((ball2 G v).biUnion (fun x => ball2 G x)).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ ball2 G v, (ball2 G x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ ball2 G v, (1 + Δ + Δ * Δ) := Finset.sum_le_sum (fun x _ => ball2_card_le G Δ hΔ x)
    _ = (ball2 G v).card * (1 + Δ + Δ * Δ) := by simp
    _ ≤ (1 + Δ + Δ * Δ) * (1 + Δ + Δ * Δ) := Nat.mul_le_mul_right _ (ball2_card_le G Δ hΔ v)

private lemma Acount_depends_on_ball2 (G : SimpleGraph V) (k : ℕ) (v : V) (σ τ : V → Fin k)
    (h : ∀ x ∈ ball2 G v, σ x = τ x) : Acount G k σ v = Acount G k τ v := by
  classical
  have hnb : ∀ u ∈ G.neighborFinset v, σ u = τ u := fun u hu =>
    h u (by unfold ball2; simp [hu])
  unfold Acount Aset
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, w, hw, huw, hnadj, hσu, hσw⟩
    exact ⟨u, hu, w, hw, huw, hnadj, (hnb u hu).symm.trans hσu, (hnb w hw).symm.trans hσw⟩
  · rintro ⟨u, hu, w, hw, huw, hnadj, hτu, hτw⟩
    exact ⟨u, hu, w, hw, huw, hnadj, (hnb u hu).trans hτu, (hnb w hw).trans hτw⟩

private lemma Dcount_depends_on_ball2 (G : SimpleGraph V) (k : ℕ) (v : V) (σ τ : V → Fin k)
    (h : ∀ x ∈ ball2 G v, σ x = τ x) : Dcount G k σ v = Dcount G k τ v := by
  classical
  have hnb : ∀ u ∈ G.neighborFinset v, σ u = τ u := fun u hu =>
    h u (by unfold ball2; simp [hu])
  have hnb2 : ∀ u ∈ G.neighborFinset v, ∀ z ∈ G.neighborFinset u, σ z = τ z := fun u hu z hz =>
    h z (by unfold ball2; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]; exact Or.inr (Or.inr ⟨u, hu, hz⟩))
  unfold Dcount Dset Aset
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨u, hu, w, hw, huw, hnadj, hσu, hσw⟩, u', hu', hσu', z, hz, hσz⟩
    exact ⟨⟨u, hu, w, hw, huw, hnadj, (hnb u hu).symm.trans hσu, (hnb w hw).symm.trans hσw⟩,
      u', hu', (hnb u' hu').symm.trans hσu', z, hz, (hnb2 u' hu' z hz).symm.trans hσz⟩
  · rintro ⟨⟨u, hu, w, hw, huw, hnadj, hτu, hτw⟩, u', hu', hτu', z, hz, hτz⟩
    exact ⟨⟨u, hu, w, hw, huw, hnadj, (hnb u hu).trans hτu, (hnb w hw).trans hτw⟩,
      u', hu', (hnb u' hu').trans hτu', z, hz, (hnb2 u' hu' z hz).trans hτz⟩

end Helpers

/-- Analytic lemma: `(1 - 1/k)^(3Δ) ≥ (3/4) * exp(-4)` for `k = 3Δ/4` and sufficiently large `Δ`. -/
private lemma one_sub_inv_pow_ge :
    ∃ D1 : ℕ, 8 ≤ D1 ∧ ∀ Δ : ℕ, D1 ≤ Δ →
      (3 / 4 : ℝ) * Real.exp (-4) ≤ (1 - 1 / ((3 * Δ / 4 : ℕ) : ℝ)) ^ (3 * Δ) := by
  refine ⟨1000, by norm_num, fun Δ hΔ => ?_⟩
  set k : ℕ := 3 * Δ / 4
  have hk_ge : 750 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1mk_pos : (0 : ℝ) < 1 - 1 / (k : ℝ) := by
    have : (1 : ℝ) / (k : ℝ) < 1 := by rw [div_lt_one hk_pos]; exact_mod_cast (by omega : 1 < k)
    linarith
  have hstep : Real.exp (-(1 / ((k : ℝ) - 1))) ≤ 1 - 1 / (k : ℝ) := by
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      linarith
    have hadd := Real.add_one_le_exp (1 / ((k : ℝ) - 1))
    have hinv : 1 / (1 - 1 / (k : ℝ)) = 1 + 1 / ((k : ℝ) - 1) := by
      field_simp
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) h1mk_pos]
    rw [← one_div, hinv]
    linarith
  have hpow : Real.exp (-(3 * (Δ : ℝ) / ((k : ℝ) - 1))) ≤ (1 - 1 / (k : ℝ)) ^ (3 * Δ) := by
    calc Real.exp (-(3 * (Δ : ℝ) / ((k : ℝ) - 1)))
        = Real.exp ((3 * Δ : ℕ) * (-(1 / ((k : ℝ) - 1)))) := by push_cast; ring_nf
      _ = (Real.exp (-(1 / ((k : ℝ) - 1)))) ^ (3 * Δ) := by rw [Real.exp_nat_mul]
      _ ≤ (1 - 1 / (k : ℝ)) ^ (3 * Δ) := by
          gcongr
  refine le_trans ?_ hpow
  have hk_lb : (3 * (Δ : ℝ) - 3) / 4 ≤ (k : ℝ) := by
    have : 3 * Δ ≤ 4 * k + 3 := by omega
    have : (3 * (Δ : ℝ)) ≤ 4 * (k : ℝ) + 3 := by exact_mod_cast this
    linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  have hfrac : 3 * (Δ : ℝ) / ((k : ℝ) - 1) ≤ 4 + 1 / 10 := by
    rw [div_le_iff₀ hk1_pos]
    have hΔR : (1000 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    nlinarith
  have hexp10 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 10 : ℝ))
    linarith
  calc (3 / 4 : ℝ) * Real.exp (-4)
      ≤ Real.exp (-(1 / 10 : ℝ)) * Real.exp (-4) := by gcongr
    _ = Real.exp (-(4 + 1 / 10 : ℝ)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(3 * (Δ : ℝ) / ((k : ℝ) - 1))) := by gcongr

/-- Pure real-algebraic bound comparing `m(m-1)` to `(1 - 0.02 ζ) Δ(Δ-1)`. -/
private lemma choose_m_lb {ζ Δ m e6 : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1)
    (he6 : 400 < e6) (hΔ : 1000 ≤ Δ)
    (hαΔ : 100 ≤ (ζ / (2 * e6)) * Δ)
    (hm_ge : (1 - ζ / e6) * Δ - 1 ≤ m) :
    (1 - 2 / 100 * ζ) * (Δ * (Δ - 1)) ≤ m * (m - 1) := by
  have he6_pos : 0 < e6 := by linarith
  have hζΔ_ge : 200 * e6 ≤ ζ * Δ := by
    have h1 : 100 * (2 * e6) ≤ ((ζ / (2 * e6)) * Δ) * (2 * e6) := by nlinarith
    have h2 : ((ζ / (2 * e6)) * Δ) * (2 * e6) = ζ * Δ := by field_simp
    linarith
  have h1 : ζ / e6 ≤ ζ / 400 := by gcongr
  have hm_lb2 : (1 - ζ / 200) * Δ ≤ m := by nlinarith
  have h1_le : (1 : ℝ) ≤ (ζ / 200) * (Δ - 1) := by nlinarith
  have hm1' : (1 - ζ / 100) * (Δ - 1) ≤ m - 1 := by nlinarith
  have hprod : ((1 - ζ / 200) * Δ) * ((1 - ζ / 100) * (Δ - 1)) ≤ m * (m - 1) := by
    exact mul_le_mul hm_lb2 hm1' (by nlinarith) (by nlinarith)
  have hcoeff : (1 - 2 / 100 * ζ) ≤ (1 - ζ / 200) * (1 - ζ / 100) := by nlinarith
  have hDpos : 0 ≤ Δ * (Δ - 1) := by nlinarith
  calc (1 - 2 / 100 * ζ) * (Δ * (Δ - 1))
      ≤ ((1 - ζ / 200) * (1 - ζ / 100)) * (Δ * (Δ - 1)) := by gcongr
    _ = ((1 - ζ / 200) * Δ) * ((1 - ζ / 100) * (Δ - 1)) := by ring
    _ ≤ m * (m - 1) := hprod

/-- Pure real-algebraic helper for the Talagrand threshold condition. -/
private lemma talagrand_t_cond {r mf Δ α : ℝ} (hr : r ≤ 4) (hΔ : 1000 ≤ Δ)
    (hmf0 : 0 ≤ mf) (hmf : mf ≤ Δ) (hα : 0 < α) (hΔ_α2 : 10000 / α ^ 2 ≤ Δ) :
    30 * (Real.sqrt (r * mf) + r) ≤ α * Δ := by
  have hrmf : r * mf ≤ 4 * Δ := by nlinarith
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt : Real.sqrt (r * mf) ≤ 2 * Real.sqrt Δ := by
    calc Real.sqrt (r * mf) ≤ Real.sqrt (4 * Δ) := Real.sqrt_le_sqrt hrmf
      _ = 2 * Real.sqrt Δ := by rw [Real.sqrt_mul (by norm_num), hsqrt4]
  have hsq : 100 * Real.sqrt Δ ≤ α * Δ := by
    have h1 : 10000 ≤ α ^ 2 * Δ := by
      rw [div_le_iff₀ (by positivity)] at hΔ_α2
      linarith
    have h2 : (100 * Real.sqrt Δ) ^ 2 ≤ (α * Δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    nlinarith [sq_nonneg (α * Δ - 100 * Real.sqrt Δ), Real.sqrt_nonneg Δ]
  have h120 : (120 : ℝ) ≤ 40 * Real.sqrt Δ := by
    have h3 : (3 : ℝ) ≤ Real.sqrt Δ := by
      rw [← hsqrt9]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  linarith

/-- Pure real-algebraic helper bounding the Talagrand exponent by `-c * Δ`. -/
private lemma exp_tail_le {r mf Δ α : ℝ} (hr0 : 0 < r) (hr4 : r ≤ 4) (hΔ0 : 0 < Δ)
    (hmf0 : 0 ≤ mf) (hmf : mf ≤ Δ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    4 * Real.exp (-(α * Δ) ^ 2 / (32 * r * (mf + α * Δ))) ≤
      4 * Real.exp (-(α ^ 2 / 256) * Δ) := by
  gcongr
  have ht_le_Δ : α * Δ ≤ Δ := by nlinarith
  have hden : 32 * r * (mf + α * Δ) ≤ 256 * Δ := by nlinarith
  have hpos1 : 0 < 32 * r * (mf + α * Δ) := by positivity
  have hdiv : (α * Δ) ^ 2 / (256 * Δ) ≤ (α * Δ) ^ 2 / (32 * r * (mf + α * Δ)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hpos1 hden
  have hEq : (α ^ 2 / 256) * Δ = (α * Δ) ^ 2 / (256 * Δ) := by
    have hΔne : Δ ≠ 0 := ne_of_gt hΔ0
    field_simp
    ring
  rw [neg_div, neg_mul]
  linarith

set_option maxHeartbeats 800000 in
/-- Main reduction: the 4 sub-cards imply `MolloyReedThm64`. -/
theorem molloy64_reduction
    (hPeel : PeelAndExtStatement)
    (hExpect : ExpectLowerBoundStatement)
    (hTal : TalagrandStatement)
    (hLLL : SymmetricLLLStatement) :
    MolloyReedThm64 := by
  intro ζ hζ_pos hζ_le1
  obtain ⟨D1, hD1_ge8, hD1⟩ := one_sub_inv_pow_ge
  have he6_gt : (400 : ℝ) < Real.exp 6 := by
    have h1 : (2.718 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have h6 : (2.718 : ℝ) ^ 6 ≤ Real.exp 6 := by
      have : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      exact pow_le_pow_left₀ (by norm_num) h1 6
    norm_num at h6
    linarith
  have he4_lt : Real.exp 4 < (55 : ℝ) := by
    have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have h4 : Real.exp 4 < (2.7182818286 : ℝ) ^ 4 := by
      have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      exact pow_lt_pow_left₀ h1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    norm_num at h4
    linarith
  set α : ℝ := ζ / (2 * Real.exp 6)
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 800 := by
    dsimp only [α]
    rw [div_le_iff₀ (by positivity)]
    linarith
  set c : ℝ := α ^ 2 / 256
  have hc_pos : 0 < c := by positivity
  have hD2_ex : ∃ D2 : ℕ, ∀ Δ : ℕ, D2 ≤ Δ →
      Real.exp 1 * (8 * Real.exp (-c * (Δ : ℝ))) *
        ((((1 + Δ + Δ * Δ) * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1) ≤ 1 := by
    refine ⟨max 2 (Nat.ceil (28800 / c ^ 5) + 1), fun Δ hΔ => ?_⟩
    have hΔ2 : 2 ≤ Δ := le_trans (le_max_left _ _) hΔ
    have hΔR : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ2
    have hΔ_big : 28800 / c ^ 5 ≤ (Δ : ℝ) := by
      have h1 : Nat.ceil (28800 / c ^ 5) ≤ Δ := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hΔ)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hpoly : ((((1 + Δ + Δ * Δ) * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1) ≤ 10 * (Δ : ℝ) ^ 4 := by
      push_cast
      nlinarith [sq_nonneg ((Δ : ℝ) - 2)]
    have he1 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have hexp_lb : (c * (Δ : ℝ)) ^ 5 / 120 ≤ Real.exp (c * (Δ : ℝ)) := by
      have h := Real.sum_le_exp_of_nonneg (show 0 ≤ c * (Δ : ℝ) by positivity) 6
      have hterm : (c * (Δ : ℝ)) ^ 5 / (Nat.factorial 5 : ℝ) ≤
          ∑ i ∈ Finset.range 6, (c * (Δ : ℝ)) ^ i / (Nat.factorial i : ℝ) :=
        Finset.single_le_sum (f := fun i => (c * (Δ : ℝ)) ^ i / (Nat.factorial i : ℝ))
          (fun i _ => by positivity) (by simp)
      have h5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
      rw [h5] at hterm
      exact le_trans hterm h
    have hprod_le : 240 * (Δ : ℝ) ^ 4 ≤ (c * (Δ : ℝ)) ^ 5 / 120 := by
      have hc5 : 0 < c ^ 5 := by positivity
      have hmul : 28800 ≤ c ^ 5 * (Δ : ℝ) := by
        rw [div_le_iff₀ hc5] at hΔ_big
        linarith
      have hΔ4 : 0 ≤ (Δ : ℝ) ^ 4 := by positivity
      calc 240 * (Δ : ℝ) ^ 4
          = (28800 * (Δ : ℝ) ^ 4) / 120 := by ring
        _ ≤ ((c ^ 5 * (Δ : ℝ)) * (Δ : ℝ) ^ 4) / 120 := by gcongr
        _ = (c * (Δ : ℝ)) ^ 5 / 120 := by ring
    have hexp_pos : 0 < Real.exp (c * (Δ : ℝ)) := Real.exp_pos _
    have hmul1 : Real.exp 1 * (8 * Real.exp (-c * (Δ : ℝ))) *
        ((((1 + Δ + Δ * Δ) * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1)
        ≤ 240 * (Δ : ℝ) ^ 4 * Real.exp (-c * (Δ : ℝ)) := by
      calc Real.exp 1 * (8 * Real.exp (-c * (Δ : ℝ))) *
            ((((1 + Δ + Δ * Δ) * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1)
          ≤ 3 * (8 * Real.exp (-c * (Δ : ℝ))) * (10 * (Δ : ℝ) ^ 4) := by
            gcongr
        _ = 240 * (Δ : ℝ) ^ 4 * Real.exp (-c * (Δ : ℝ)) := by ring
    refine le_trans hmul1 ?_
    rw [neg_mul, Real.exp_neg]
    rw [mul_inv_le_iff₀ hexp_pos, one_mul]
    exact le_trans hprod_le hexp_lb
  obtain ⟨D2, hD2⟩ := hD2_ex
  set D3 : ℕ := Nat.ceil (10000 / α ^ 2) + 1000
  set Δ0 : ℕ := max (max D1 D2) D3
  refine ⟨Δ0, by omega, fun Δ hΔ => ?_⟩
  intro V _ _ G hmax hnb
  have hΔ_D1 : D1 ≤ Δ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hΔ
  have hΔ_D2 : D2 ≤ Δ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hΔ
  have hΔ_D3 : D3 ≤ Δ := le_trans (le_max_right _ _) hΔ
  have hΔ_1000 : 1000 ≤ Δ := by omega
  have hΔ_R : (1000 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_1000
  have hΔ_α2 : 10000 / α ^ 2 ≤ (Δ : ℝ) := by
    have : Nat.ceil (10000 / α ^ 2) ≤ Δ := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  have hαΔ : 100 ≤ α * (Δ : ℝ) := by
    have hmul : 10000 ≤ α ^ 2 * (Δ : ℝ) := by
      rw [div_le_iff₀ (by positivity)] at hΔ_α2
      linarith
    have hsq : (100 : ℝ) ^ 2 ≤ (α * (Δ : ℝ)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (α * (Δ : ℝ) - 100)]
  set m : ℕ := Nat.floor ((1 - ζ / Real.exp 6) * (Δ : ℝ))
  have hm_le : (m : ℝ) ≤ (1 - ζ / Real.exp 6) * (Δ : ℝ) :=
    Nat.floor_le (by
      have : ζ / Real.exp 6 < 1 := by rw [div_lt_one (Real.exp_pos 6)]; linarith
      nlinarith)
  have hm_ge : (1 - ζ / Real.exp 6) * (Δ : ℝ) - 1 ≤ (m : ℝ) := by
    have := Nat.lt_floor_add_one ((1 - ζ / Real.exp 6) * (Δ : ℝ))
    linarith
  refine ⟨m, hm_le, ?_⟩
  refine hPeel.1 G m (fun S hSdeg => ?_)
  set W := {v : V // v ∈ S}
  set H : SimpleGraph W := G.induce (S : Set V)
  have hHmax : graphMaxDegree W H ≤ Δ := le_trans (hPeel.2.1 G S).1 hmax
  have hHnb : ∀ w : W, ((graphNeighbourEdges W H w : ℕ) : ℝ) ≤
      (1 - ζ) * ((Nat.choose Δ 2 : ℕ) : ℝ) := fun w =>
    le_trans (by exact_mod_cast (hPeel.2.1 G S).2 w) (hnb w.1)
  set k : ℕ := 3 * Δ / 4
  have hk_ge1 : 1 ≤ k := by omega
  have hk_le_m : k ≤ m := by
    have hkR : (k : ℝ) ≤ 3 / 4 * (Δ : ℝ) := by
      have : 4 * k ≤ 3 * Δ := by omega
      have : 4 * (k : ℝ) ≤ 3 * (Δ : ℝ) := by exact_mod_cast this
      linarith
    have hζe6 : ζ / Real.exp 6 ≤ 1 / 400 := by
      rw [div_le_iff₀ (Real.exp_pos 6)]
      linarith
    have : (k : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast this
  refine hPeel.2.2 H m k Δ hk_le_m hHmax ?_
  let E : W → (W → Fin k) → Prop := fun w σ =>
    ((Acount H k σ w : ℝ) - (Dcount H k σ w : ℝ)) < ((Δ - m + 1 : ℕ) : ℝ)
  suffices hgood : ∃ σ : W → Fin k, ∀ w : W, ¬ E w σ by
    rcases hgood with ⟨σ, hσ⟩
    refine ⟨σ, fun w => ?_⟩
    have hnot := hσ w
    dsimp only [E] at hnot
    push_neg at hnot
    have hle : ((Δ - m + 1 : ℕ) : ℝ) ≤ ((Acount H k σ w - Dcount H k σ w : ℕ) : ℝ) := by
      have hDA : Dcount H k σ w ≤ Acount H k σ w := Finset.card_le_card (Dset_subset_Aset H k σ w)
      rw [Nat.cast_sub hDA]
      exact hnot
    have hnat : Δ - m + 1 ≤ Acount H k σ w - Dcount H k σ w := by exact_mod_cast hle
    exact le_trans hnat (Acount_sub_Dcount_le_repeated H k σ w)
  refine hLLL hk_ge1 (ball2 H) E (8 * Real.exp (-c * (Δ : ℝ)))
    ((1 + Δ + Δ * Δ) * (1 + Δ + Δ * Δ)) (by positivity) ?_ ?_ ?_ (hD2 Δ hΔ_D2)
  · intro w σ τ hEq
    dsimp only [E]
    rw [Acount_depends_on_ball2 H k w σ τ hEq, Dcount_depends_on_ball2 H k w σ τ hEq]
  · intro w
    set t : ℝ := α * (Δ : ℝ)
    have ht_pos : 0 < t := by positivity
    have hchoose_Δ : ((Nat.choose Δ 2 : ℕ) : ℝ) = (Δ : ℝ) * ((Δ : ℝ) - 1) / 2 :=
      cast_choose_two Δ (by omega)
    have hnonedge : (98 / 100 : ℝ) * ζ * ((Nat.choose Δ 2 : ℕ) : ℝ) ≤
        (nonEdgeCountInNB H w : ℝ) := by
      have hchoose_ge : ((Nat.choose m 2 : ℕ) : ℝ) ≤
          (((graphDeg H w).choose 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_le_choose 2 (hSdeg w)
      have hsub_ge := nonEdgeCountInNB_ge_sub H w
      have hm_ge2 : 2 ≤ m := by
        have hζe6 : ζ / Real.exp 6 ≤ 1 / 400 := by
          rw [div_le_iff₀ (Real.exp_pos 6)]; linarith
        have h1 : (399 / 400 : ℝ) * 1000 ≤ (1 - ζ / Real.exp 6) * (Δ : ℝ) :=
          mul_le_mul (by linarith) hΔ_R (by norm_num) (by linarith)
        have : (2 : ℝ) ≤ (m : ℝ) := by linarith
        exact_mod_cast this
      have hchoose_m : ((Nat.choose m 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 :=
        cast_choose_two m (by omega)
      have hmm : (1 - 2 / 100 * ζ) * ((Δ : ℝ) * ((Δ : ℝ) - 1)) ≤ (m : ℝ) * ((m : ℝ) - 1) :=
        choose_m_lb hζ_pos hζ_le1 he6_gt hΔ_R hαΔ hm_ge
      have hdiff := hHnb w
      rw [hchoose_Δ] at hdiff ⊢
      rw [hchoose_m] at hchoose_ge
      linarith
    have hexp_mean : 3 * (ζ / Real.exp 6) * (Δ : ℝ) ≤
        mean (fun σ => Acount H k σ w) - mean (fun σ => Dcount H k σ w) := by
      have h1 := hExpect H k Δ hk_ge1 hHmax w
      have h2 := hD1 Δ hΔ_D1
      have hk_le : (k : ℝ) ≤ 3 / 4 * (Δ : ℝ) := by
        have : 4 * k ≤ 3 * Δ := by omega
        have : 4 * (k : ℝ) ≤ 3 * (Δ : ℝ) := by exact_mod_cast this
        linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hdiv_ge : (98 / 100 : ℝ) * ζ * ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2) / (3 / 4 * (Δ : ℝ)) ≤
          (nonEdgeCountInNB H w : ℝ) / (k : ℝ) := by
        calc (98 / 100 : ℝ) * ζ * ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2) / (3 / 4 * (Δ : ℝ))
            ≤ (98 / 100 : ℝ) * ζ * ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2) / (k : ℝ) := by
              gcongr
              have : 0 ≤ (Δ : ℝ) * ((Δ : ℝ) - 1) / 2 := by nlinarith
              nlinarith
          _ = (98 / 100 : ℝ) * ζ * ((Nat.choose Δ 2 : ℕ) : ℝ) / (k : ℝ) := by rw [hchoose_Δ]
          _ ≤ (nonEdgeCountInNB H w : ℝ) / (k : ℝ) := by gcongr
      have hsimp : (98 / 100 : ℝ) * ζ * ((Δ : ℝ) * ((Δ : ℝ) - 1) / 2) / (3 / 4 * (Δ : ℝ)) =
          (98 / 150 : ℝ) * ζ * ((Δ : ℝ) - 1) := by
        field_simp
        ring
      rw [hsimp] at hdiv_ge
      have hprod : (98 / 150 : ℝ) * ζ * ((Δ : ℝ) - 1) * ((3 / 4 : ℝ) * Real.exp (-4)) ≤
          ((nonEdgeCountInNB H w : ℝ) / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ (3 * Δ) := by
        gcongr
      refine le_trans ?_ (le_trans hprod h1)
      have hΔ999 : (999 / 1000 : ℝ) * (Δ : ℝ) ≤ (Δ : ℝ) - 1 := by linarith
      have hexp4_pos : 0 < Real.exp 4 := Real.exp_pos 4
      have hexp6_pos : 0 < Real.exp 6 := Real.exp_pos 6
      have h3e6 : 3 / Real.exp 6 ≤ 3 / 400 := by gcongr
      have h49e4 : (49 / 100 : ℝ) * (999 / 1000 : ℝ) / 55 ≤
          (49 / 100 : ℝ) * (999 / 1000 : ℝ) * Real.exp (-4) := by
        rw [Real.exp_neg, ← div_eq_mul_inv]
        gcongr
      have hnum : (3 / 400 : ℝ) ≤ (49 / 100 : ℝ) * (999 / 1000 : ℝ) / 55 := by norm_num
      have hcoeff : 3 / Real.exp 6 ≤ (49 / 100 : ℝ) * (999 / 1000 : ℝ) * Real.exp (-4) :=
        le_trans h3e6 (le_trans hnum h49e4)
      have hfinal : 3 * (ζ / Real.exp 6) * (Δ : ℝ) = (3 / Real.exp 6) * (ζ * (Δ : ℝ)) := by ring
      rw [hfinal]
      calc (3 / Real.exp 6) * (ζ * (Δ : ℝ))
          ≤ ((49 / 100 : ℝ) * (999 / 1000 : ℝ) * Real.exp (-4)) * (ζ * (Δ : ℝ)) := by
            gcongr
        _ = (98 / 150 : ℝ) * ζ * ((999 / 1000 : ℝ) * (Δ : ℝ)) * ((3 / 4 : ℝ) * Real.exp (-4)) := by ring
        _ ≤ (98 / 150 : ℝ) * ζ * ((Δ : ℝ) - 1) * ((3 / 4 : ℝ) * Real.exp (-4)) := by
            gcongr
    have hm_le_Δ : m ≤ Δ := by
      have : (m : ℝ) ≤ (Δ : ℝ) := by
        have : 0 ≤ ζ / Real.exp 6 := by positivity
        nlinarith
      exact_mod_cast this
    have hgap : ((Δ - m + 1 : ℕ) : ℝ) ≤
        mean (fun σ => Acount H k σ w) - mean (fun σ => Dcount H k σ w) - 2 * t := by
      have hcast : ((Δ - m + 1 : ℕ) : ℝ) = (Δ : ℝ) - (m : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hm_le_Δ, Nat.cast_one]
      rw [hcast]
      have h2t : 2 * t = (ζ / Real.exp 6) * (Δ : ℝ) := by
        dsimp only [t, α]
        ring
      have h2_le : (2 : ℝ) ≤ (ζ / Real.exp 6) * (Δ : ℝ) := by
        have : 100 ≤ α * (Δ : ℝ) := hαΔ
        linarith
      linarith
    have hE_imp : ∀ σ, E w σ →
        t ≤ |(Acount H k σ w : ℝ) - mean (fun σ => Acount H k σ w)| ∨
        t ≤ |(Dcount H k σ w : ℝ) - mean (fun σ => Dcount H k σ w)| := by
      intro σ hE
      dsimp only [E] at hE
      by_contra hnot
      push_neg at hnot
      rcases hnot with ⟨hA_lt, hD_lt⟩
      rw [abs_lt] at hA_lt hD_lt
      linarith
    have hprob_le : prob (E w) ≤
        prob (fun σ => t ≤ |(Acount H k σ w : ℝ) - mean (fun σ => Acount H k σ w)|) +
        prob (fun σ => t ≤ |(Dcount H k σ w : ℝ) - mean (fun σ => Dcount H k σ w)|) :=
      le_trans (prob_mono hE_imp) (prob_or_le _ _)
    have hA_mean_le : mean (fun σ => Acount H k σ w) ≤ (Δ : ℝ) := by
      refine le_trans (mean_le_const hk_ge1 _ k (fun σ => by
        unfold Acount
        calc (Aset H k σ w).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
          _ = k := Fintype.card_fin k)) ?_
      exact_mod_cast (by omega : k ≤ Δ)
    have hD_mean_le : mean (fun σ => Dcount H k σ w) ≤ (Δ : ℝ) := by
      refine le_trans (mean_le_const hk_ge1 _ k (fun σ => by
        unfold Dcount
        calc (Dset H k σ w).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
          _ = k := Fintype.card_fin k)) ?_
      exact_mod_cast (by omega : k ≤ Δ)
    have ht_cond : ∀ (r : ℕ) (f : (W → Fin k) → ℕ), r ≤ 4 → mean f ≤ (Δ : ℝ) →
        30 * (Real.sqrt ((r : ℝ) * mean f) + (r : ℝ)) ≤ t := by
      intro r f hr hmf
      have hmf0 : 0 ≤ mean f := by
        unfold mean
        exact div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      exact talagrand_t_cond (by exact_mod_cast hr) hΔ_R hmf0 hmf hα_pos hΔ_α2
    have hTalA := hTal hk_ge1 (by norm_num : 1 ≤ 2) (fun σ => Acount H k σ w)
      (Acount_oneLipschitz H k w) (Acount_certifiable H k w) t (ht_cond 2 _ (by norm_num) hA_mean_le)
    have hTalD := hTal hk_ge1 (by norm_num : 1 ≤ 4) (fun σ => Dcount H k σ w)
      (Dcount_oneLipschitz H k w) (Dcount_certifiable H k w) t (ht_cond 4 _ (by norm_num) hD_mean_le)
    have hA_mean0 : 0 ≤ mean (fun σ => Acount H k σ w) := by
      unfold mean
      exact div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hD_mean0 : 0 ≤ mean (fun σ => Dcount H k σ w) := by
      unfold mean
      exact div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hboundA : 4 * Real.exp (-t ^ 2 / (32 * (2 : ℝ) * (mean (fun σ => Acount H k σ w) + t))) ≤
        4 * Real.exp (-c * (Δ : ℝ)) := by
      simpa [t, c, neg_mul] using
        exp_tail_le (r := 2) (by norm_num) (by norm_num) (by positivity) hA_mean0 hA_mean_le
          hα_pos (by linarith)
    have hboundD : 4 * Real.exp (-t ^ 2 / (32 * (4 : ℝ) * (mean (fun σ => Dcount H k σ w) + t))) ≤
        4 * Real.exp (-c * (Δ : ℝ)) := by
      simpa [t, c, neg_mul] using
        exp_tail_le (r := 4) (by norm_num) (by norm_num) (by positivity) hD_mean0 hD_mean_le
          hα_pos (by linarith)
    have hTalA' : prob (fun σ => t ≤ |(Acount H k σ w : ℝ) - mean (fun σ => Acount H k σ w)|) ≤
        4 * Real.exp (-c * (Δ : ℝ)) := le_trans (by simpa using hTalA) hboundA
    have hTalD' : prob (fun σ => t ≤ |(Dcount H k σ w : ℝ) - mean (fun σ => Dcount H k σ w)|) ≤
        4 * Real.exp (-c * (Δ : ℝ)) := le_trans (by simpa using hTalD) hboundD
    linarith
  · intro w
    exact ball2_overlap_card_le H Δ hHmax w

theorem molloy64 : ErdosFaberLovasz.Specs.Thm61Tools.MolloyReedThm64 :=
  molloy64_reduction
    ErdosFaberLovasz.Impl.Thm61.Molloy64.PeelExt.peelAndExt
    ErdosFaberLovasz.Impl.Thm61.Molloy64.Expect.expectLowerBound
    ErdosFaberLovasz.Impl.Thm61.Molloy64.Talagrand.talagrand
    ErdosFaberLovasz.Impl.Thm61.Molloy64.LLL.symmetricLLL

end ErdosFaberLovasz.Impl.Thm61.Molloy64
