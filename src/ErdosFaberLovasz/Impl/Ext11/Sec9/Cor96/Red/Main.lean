import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Cor96Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Vizing.Main

/-!
# Section 9.2: Corollary 9.6 reduction from Theorem 9.5 via Proposition 9.4 (9.4.2)

Proves `Corollary96Statement` from `Theorem95Statement` (Glock--Kühn--Osthus [22])
following Kang--Kelly--Kühn--Methuku--Osthus (arXiv:2101.04698v3, Section 9.2, pp. 33--34),
using Vizing's theorem (`ErdosFaberLovasz.Impl.Ext11.Sec9.Vizing.Main.vizing`) when
`Δ(G) < Δ`, and the odd/even vertex-addition reduction with Proposition 9.4 (9.4.2)
when `n` is odd.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Red.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Cor96Aux

section Helpers

/-- Cross-edges between `V1` and `V2` are at most the sum of degrees of vertices in `V1`. -/
private lemma card_crossEdges_le_sum_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : Finset (Finset V)) (V1 V2 : Finset V) :
    (crossEdges G V1 V2).card ≤ ∑ v ∈ V1, finsetDeg G v := by
  have hsub : crossEdges G V1 V2 ⊆ V1.biUnion (fun v => G.filter (fun e => v ∈ e)) := by
    intro e he
    have he' := Finset.mem_filter.mp he
    rcases he'.2.1 with ⟨v, hv⟩
    have hv' := Finset.mem_inter.mp hv
    exact Finset.mem_biUnion.mpr ⟨v, hv'.2, Finset.mem_filter.mpr ⟨he'.1, hv'.1⟩⟩
  calc
    (crossEdges G V1 V2).card
        ≤ (V1.biUnion (fun v => G.filter (fun e => v ∈ e))).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ V1, (G.filter (fun e => v ∈ e)).card := Finset.card_biUnion_le
    _ = ∑ v ∈ V1, finsetDeg G v := rfl

/-- Lower `(p, ε)`-regularity gives a lower bound `Δ ≥ (p - 3 ε) n` on any upper bound `Δ`
for vertex degrees. -/
private lemma max_deg_lower_bound {V : Type} [Fintype V] [DecidableEq V]
    {n Δ : ℕ} {p ε : ℝ}
    (hp1 : p < 1) (hε0 : 0 < ε) (hεp : ε ≤ p / 10)
    (hnε : 1 ≤ ε * (n : ℝ))
    (hnV : Fintype.card V = n)
    (G : Finset (Finset V)) (hreg : IsLowerRegular p ε G)
    (hdeg : ∀ v : V, finsetDeg G v ≤ Δ) :
    (p - 3 * ε) * (n : ℝ) ≤ (Δ : ℝ) := by
  let k : ℕ := Nat.ceil (ε * (n : ℝ))
  have hk_ge : ε * (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < ε * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk_le2 : (k : ℝ) ≤ 2 * ε * (n : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hε_10 : ε ≤ 1 / 10 := by linarith
  have hk_le_n : k ≤ n := by
    have h1 : (k : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast h1
  have hcard_univ : (Finset.univ : Finset V).card = n := by simpa using hnV
  rcases Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := k)
      (by rw [hcard_univ]; exact hk_le_n) with
    ⟨V1, _, hV1_card⟩
  let V2 : Finset V := Finset.univ \ V1
  have hdisj : Disjoint V1 V2 := disjoint_sdiff_self_right
  have hV2_card : V2.card = n - k := by
    rw [Finset.card_sdiff (Finset.subset_univ V1), hcard_univ, hV1_card]
  have hV1_ge : ε * (Fintype.card V : ℝ) ≤ (V1.card : ℝ) := by
    rw [hnV, hV1_card]; exact hk_ge
  have hV2_real : (V2.card : ℝ) = (n : ℝ) - (k : ℝ) := by
    rw [hV2_card, Nat.cast_sub hk_le_n]
  have hV2_ge_1m : (1 - 2 * ε) * (n : ℝ) ≤ (V2.card : ℝ) := by
    rw [hV2_real]; linarith
  have hV2_ge : ε * (Fintype.card V : ℝ) ≤ (V2.card : ℝ) := by
    rw [hnV]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hcross_lb : (p - ε) * (V1.card : ℝ) * (V2.card : ℝ) ≤ ((crossEdges G V1 V2).card : ℝ) :=
    hreg V1 V2 hdisj hV1_ge hV2_ge
  have hcross_ub : ((crossEdges G V1 V2).card : ℝ) ≤ (V1.card : ℝ) * (Δ : ℝ) := by
    have h1 : (crossEdges G V1 V2).card ≤ V1.card * Δ := by
      calc
        (crossEdges G V1 V2).card ≤ ∑ v ∈ V1, finsetDeg G v := card_crossEdges_le_sum_deg G V1 V2
        _ ≤ ∑ _v ∈ V1, Δ := Finset.sum_le_sum (fun v _ => hdeg v)
        _ = V1.card * Δ := by simp
    exact_mod_cast h1
  have hstep1 : (p - ε) * (V2.card : ℝ) ≤ (Δ : ℝ) := by
    have hV1_pos : (0 : ℝ) < (V1.card : ℝ) := by rw [hV1_card]; exact hk_pos
    have hmul : (V1.card : ℝ) * ((p - ε) * (V2.card : ℝ)) ≤ (V1.card : ℝ) * (Δ : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left hmul hV1_pos
  have hpε_pos : 0 < p - ε := by linarith
  have hstep2 : (p - ε) * ((1 - 2 * ε) * (n : ℝ)) ≤ (p - ε) * (V2.card : ℝ) :=
    mul_le_mul_of_nonneg_left hV2_ge_1m hpε_pos.le
  have hstep3 : (p - 3 * ε) * (n : ℝ) ≤ (p - ε) * ((1 - 2 * ε) * (n : ℝ)) := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hcoef : p - 3 * ε ≤ (p - ε) * (1 - 2 * ε) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hn_nn
    linarith
  linarith

/-- Lift a graph `G` on `V` to `Option V` by adding a new vertex `none` adjacent to `T ⊆ V`. -/
private def addStarVertex {V : Type} [DecidableEq V]
    (G : Finset (Finset V)) (T : Finset V) : Finset (Finset (Option V)) :=
  G.image (fun e => e.image Option.some) ∪ T.image (fun v => ({none, some v} : Finset (Option V)))

private lemma addStarVertex_disjoint {V : Type} [DecidableEq V]
    (G : Finset (Finset V)) (T : Finset V) :
    Disjoint (G.image (fun e => e.image Option.some))
      (T.image (fun v => ({none, some v} : Finset (Option V)))) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rcases Finset.mem_image.mp he1 with ⟨e0, _, rfl⟩
  rcases Finset.mem_image.mp he2 with ⟨v, _, hEq⟩
  have hmem : (none : Option V) ∈ e0.image Option.some := by
    rw [← hEq]; simp
  rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
  exact Option.noConfusion hu

private lemma addStarVertex_card_two {V : Type} [DecidableEq V]
    (G : Finset (Finset V)) (hG : ∀ e ∈ G, e.card = 2) (T : Finset V) :
    ∀ e ∈ addStarVertex G T, e.card = 2 := by
  intro e he
  rcases Finset.mem_union.mp he with he1 | he2
  · rcases Finset.mem_image.mp he1 with ⟨e0, he0, rfl⟩
    rw [Finset.card_image_of_injective _ (Option.some_injective V)]
    exact hG e0 he0
  · rcases Finset.mem_image.mp he2 with ⟨v, _, rfl⟩
    exact Finset.card_pair (by simp)

private lemma addStarVertex_deg_none {V : Type} [Fintype V] [DecidableEq V]
    (G : Finset (Finset V)) (T : Finset V) :
    finsetDeg (addStarVertex G T) none = T.card := by
  unfold finsetDeg addStarVertex
  rw [Finset.filter_union]
  have h1 : (G.image (fun e => e.image Option.some)).filter (fun e => (none : Option V) ∈ e) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e he hmem
    rcases Finset.mem_image.mp he with ⟨e0, _, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
    exact Option.noConfusion hu
  have h2 : (T.image (fun v => ({none, some v} : Finset (Option V)))).filter
      (fun e => (none : Option V) ∈ e) = T.image (fun v => ({none, some v} : Finset (Option V))) := by
    rw [Finset.filter_eq_self]
    intro e he
    rcases Finset.mem_image.mp he with ⟨v, _, rfl⟩
    simp
  rw [h1, h2, Finset.empty_union]
  refine Finset.card_image_of_injective T (fun u v huv => ?_)
  have hu : (some u : Option V) ∈ ({none, some v} : Finset (Option V)) := by
    rw [← huv]; simp
  simpa using hu

private lemma addStarVertex_deg_some {V : Type} [Fintype V] [DecidableEq V]
    (G : Finset (Finset V)) (T : Finset V) (v : V) :
    finsetDeg (addStarVertex G T) (some v) = finsetDeg G v + (if v ∈ T then 1 else 0) := by
  unfold finsetDeg addStarVertex
  rw [Finset.filter_union]
  have hdisj : Disjoint
      ((G.image (fun e => e.image Option.some)).filter (fun e => some v ∈ e))
      ((T.image (fun u => ({none, some u} : Finset (Option V)))).filter (fun e => some v ∈ e)) :=
    Finset.disjoint_filter_filter (addStarVertex_disjoint G T)
  rw [Finset.card_union_of_disjoint hdisj]
  have h1 : ((G.image (fun e => e.image Option.some)).filter (fun e => some v ∈ e)).card =
      (G.filter (fun e => v ∈ e)).card := by
    have heq : (G.image (fun e => e.image Option.some)).filter (fun e => some v ∈ e) =
        (G.filter (fun e => v ∈ e)).image (fun e => e.image Option.some) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨e0, he0, rfl⟩, hmem⟩
        rcases Finset.mem_image.mp hmem with ⟨u, hu, huv⟩
        cases huv
        exact ⟨e0, ⟨he0, hu⟩, rfl⟩
      · rintro ⟨e0, ⟨he0, hv0⟩, rfl⟩
        exact ⟨⟨e0, he0, rfl⟩, Finset.mem_image_of_mem Option.some hv0⟩
    rw [heq]
    refine Finset.card_image_of_injective _ (fun e1 e2 hEq => ?_)
    ext u
    have hiff : (some u : Option V) ∈ e1.image Option.some ↔ (some u : Option V) ∈ e2.image Option.some := by
      rw [hEq]
    simpa [Finset.mem_image] using hiff
  have h2 : ((T.image (fun u => ({none, some u} : Finset (Option V)))).filter
      (fun e => some v ∈ e)).card = if v ∈ T then 1 else 0 := by
    by_cases hvT : v ∈ T
    · rw [if_pos hvT]
      have heq : (T.image (fun u => ({none, some u} : Finset (Option V)))).filter
          (fun e => some v ∈ e) = {({none, some v} : Finset (Option V))} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨u, _, rfl⟩, hmem⟩
          have : u = v := by
            have h' : (some v : Option V) = none ∨ (some v : Option V) = some u := by
              simpa using hmem
            rcases h' with h0 | h1
            · exact Option.noConfusion h0
            · exact (Option.some.inj h1).symm
          rw [this]
        · rintro rfl
          exact ⟨⟨v, hvT, rfl⟩, by simp⟩
      rw [heq, Finset.card_singleton]
    · rw [if_neg hvT]
      have heq : (T.image (fun u => ({none, some u} : Finset (Option V)))).filter
          (fun e => some v ∈ e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he hmem
        rcases Finset.mem_image.mp he with ⟨u, huT, rfl⟩
        have h' : (some v : Option V) = none ∨ (some v : Option V) = some u := by
          simpa using hmem
        rcases h' with h0 | h1
        · exact Option.noConfusion h0
        · exact hvT (Option.some.inj h1 ▸ huT)
      rw [heq, Finset.card_empty]
  rw [h1, h2]

/-- Proposition 9.4 (9.4.2) specialised to adding one vertex (`α = 1/2`):
if `G` is lower `(p, ε)`-regular on `n` vertices with `ε n ≥ 1` and `ε ≤ p / 10`,
then `addStarVertex G T` on `Option V` is lower `(p / 4, 2 * ε)`-regular. -/
private lemma addStarVertex_lowerRegular {V : Type} [Fintype V] [DecidableEq V]
    {n : ℕ} {p ε : ℝ}
    (hε0 : 0 < ε) (hεp : ε ≤ p / 10) (hnε : 1 ≤ ε * (n : ℝ))
    (hnV : Fintype.card V = n)
    (G : Finset (Finset V)) (hreg : IsLowerRegular p ε G) (T : Finset V) :
    IsLowerRegular (p / 4) (2 * ε) (addStarVertex G T) := by
  intro A B hdisj hA hB
  have hcard_opt : Fintype.card (Option V) = n + 1 := by rw [Fintype.card_option, hnV]
  rw [hcard_opt] at hA hB
  let A' : Finset V := Finset.univ.filter (fun v => some v ∈ A)
  let B' : Finset V := Finset.univ.filter (fun v => some v ∈ B)
  have hdisj' : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hvA).2 (Finset.mem_filter.mp hvB).2
  have hcard_sub : ∀ (X : Finset (Option V)),
      (X.card : ℝ) - 1 ≤ ((Finset.univ.filter (fun v : V => some v ∈ X)).card : ℝ) := by
    intro X
    have hsub : X ⊆ (Finset.univ.filter (fun v : V => some v ∈ X)).image Option.some ∪ {none} := by
      intro x hx
      cases x with
      | none => simp
      | some v =>
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem Option.some
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hx⟩))
    have hc : X.card ≤ (Finset.univ.filter (fun v : V => some v ∈ X)).card + 1 := by
      calc
        X.card ≤ ((Finset.univ.filter (fun v : V => some v ∈ X)).image Option.some ∪ {none}).card :=
          Finset.card_le_card hsub
        _ ≤ ((Finset.univ.filter (fun v : V => some v ∈ X)).image Option.some).card + ({none} : Finset (Option V)).card :=
          Finset.card_union_le _ _
        _ = (Finset.univ.filter (fun v : V => some v ∈ X)).card + 1 := by
          rw [Finset.card_image_of_injective _ (Option.some_injective V), Finset.card_singleton]
    have hcR : (X.card : ℝ) ≤ ((Finset.univ.filter (fun v : V => some v ∈ X)).card : ℝ) + 1 := by
      exact_mod_cast hc
    linarith
  have hA_ge2 : (2 : ℝ) ≤ (A.card : ℝ) := by
    have h1 : (2 * ε) * (n : ℝ) ≤ (2 * ε) * ((n + 1 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      nlinarith
    linarith
  have hB_ge2 : (2 : ℝ) ≤ (B.card : ℝ) := by
    have h1 : (2 * ε) * (n : ℝ) ≤ (2 * ε) * ((n + 1 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      nlinarith
    linarith
  have hA'_ge_ε : ε * (Fintype.card V : ℝ) ≤ (A'.card : ℝ) := by
    rw [hnV]
    have h1 := hcard_sub A
    have h2 : (2 * ε) * (n : ℝ) ≤ (2 * ε) * ((n + 1 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      nlinarith
    linarith
  have hB'_ge_ε : ε * (Fintype.card V : ℝ) ≤ (B'.card : ℝ) := by
    rw [hnV]
    have h1 := hcard_sub B
    have h2 : (2 * ε) * (n : ℝ) ≤ (2 * ε) * ((n + 1 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      nlinarith
    linarith
  have hA'_half : (A.card : ℝ) / 2 ≤ (A'.card : ℝ) := by linarith [hcard_sub A]
  have hB'_half : (B.card : ℝ) / 2 ≤ (B'.card : ℝ) := by linarith [hcard_sub B]
  -- Embed crossEdges G A' B' injectively into crossEdges (addStarVertex G T) A B
  have hcross_le : (crossEdges G A' B').card ≤ (crossEdges (addStarVertex G T) A B).card := by
    have hsub : (crossEdges G A' B').image (fun e => e.image Option.some) ⊆
        crossEdges (addStarVertex G T) A B := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
      have he0' := Finset.mem_filter.mp he0
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he0'.1), ?_, ?_⟩
      · rcases he0'.2.1 with ⟨a, ha⟩
        have ha' := Finset.mem_inter.mp ha
        exact ⟨some a, Finset.mem_inter.mpr
          ⟨Finset.mem_image_of_mem Option.some ha'.1, (Finset.mem_filter.mp ha'.2).2⟩⟩
      · rcases he0'.2.2 with ⟨b, hb⟩
        have hb' := Finset.mem_inter.mp hb
        exact ⟨some b, Finset.mem_inter.mpr
          ⟨Finset.mem_image_of_mem Option.some hb'.1, (Finset.mem_filter.mp hb'.2).2⟩⟩
    have hinj : Function.Injective (fun e : Finset V => e.image Option.some) := by
      intro e1 e2 hEq
      ext u
      have hiff : (some u : Option V) ∈ e1.image Option.some ↔ (some u : Option V) ∈ e2.image Option.some := by
        dsimp only at hEq; rw [hEq]
      simpa [Finset.mem_image] using hiff
    calc
      (crossEdges G A' B').card
          = ((crossEdges G A' B').image (fun e => e.image Option.some)).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (crossEdges (addStarVertex G T) A B).card := Finset.card_le_card hsub
  have hcross_leR : ((crossEdges G A' B').card : ℝ) ≤ ((crossEdges (addStarVertex G T) A B).card : ℝ) := by
    exact_mod_cast hcross_le
  have hregG := hreg A' B' hdisj' hA'_ge_ε hB'_ge_ε
  have hpε_nn : 0 ≤ p - ε := by linarith
  have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hB_nn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
  have hprod : ((A.card : ℝ) / 2) * ((B.card : ℝ) / 2) ≤ (A'.card : ℝ) * (B'.card : ℝ) :=
    mul_le_mul hA'_half hB'_half (by linarith) (Nat.cast_nonneg _)
  have hmul : (p - ε) * (((A.card : ℝ) / 2) * ((B.card : ℝ) / 2)) ≤
      (p - ε) * ((A'.card : ℝ) * (B'.card : ℝ)) :=
    mul_le_mul_of_nonneg_left hprod hpε_nn
  have hcoef : (p / 4 - 2 * ε) * ((A.card : ℝ) * (B.card : ℝ)) ≤
      (p - ε) * (((A.card : ℝ) / 2) * ((B.card : ℝ) / 2)) := by
    have hAB_nn : 0 ≤ (A.card : ℝ) * (B.card : ℝ) := mul_nonneg hA_nn hB_nn
    have h1 : (p - ε) * (((A.card : ℝ) / 2) * ((B.card : ℝ) / 2)) =
        ((p - ε) / 4) * ((A.card : ℝ) * (B.card : ℝ)) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith) hAB_nn
  linarith

/-- Restrict a proper edge-colouring of `addStarVertex G T` back to `G`. -/
private lemma coloring_of_addStarVertex {V : Type} [DecidableEq V]
    (G : Finset (Finset V)) (T : Finset V) (k : ℕ)
    (hcol : HasProperEdgeColoring (addStarVertex G T) k) :
    HasProperEdgeColoring G k := by
  rcases hcol with ⟨φ, hφ⟩
  refine ⟨fun e => φ ⟨e.1.image Option.some,
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ e.2)⟩, ?_⟩
  intro e f hef hinter
  apply hφ
  · intro hEq
    apply hef
    apply Subtype.ext
    have hEq' : e.1.image Option.some = f.1.image Option.some := congrArg Subtype.val hEq
    ext u
    have hiff : (some u : Option V) ∈ e.1.image Option.some ↔ (some u : Option V) ∈ f.1.image Option.some := by
      rw [hEq']
    simpa [Finset.mem_image] using hiff
  · rcases Finset.nonempty_iff_ne_empty.mpr hinter with ⟨u, hu⟩
    have hu' := Finset.mem_inter.mp hu
    exact Finset.nonempty_iff_ne_empty.mp ⟨some u, Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem Option.some hu'.1, Finset.mem_image_of_mem Option.some hu'.2⟩⟩

end Helpers

set_option maxHeartbeats 800000 in
/-- Corollary 9.6 of Kang--Kelly--Kühn--Methuku--Osthus (Section 9.2, pp. 33--34),
reduced from Theorem 9.5 (`Theorem95Statement`) via Proposition 9.4 (9.4.2) and Vizing's theorem. -/
theorem cor96_of_thm95 (h95 : Theorem95Statement) : Corollary96Statement := by
  intro p hp0 hp1
  rcases h95 p hp0 hp1 with ⟨c1, hc1_0, _, h95_even⟩
  rcases h95 (p / 4) (by linarith) (by linarith) with ⟨c2, hc2_0, _, h95_odd⟩
  let c0 : ℝ := min (min c1 (c2 / 3)) (p / 10)
  have hc0_0 : 0 < c0 := lt_min (lt_min hc1_0 (by linarith)) (by linarith)
  have hc0_1 : c0 ≤ 1 := le_trans (min_le_right _ _) (by linarith)
  refine ⟨c0, hc0_0, hc0_1, fun ε hε0 hε_le η hη0 hη_le => ?_⟩
  have hε_c1 : ε ≤ c1 := le_trans hε_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hη_c1 : η ≤ c1 := le_trans hη_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have h2ε_c2 : 2 * ε ≤ c2 := by
    have : ε ≤ c2 / 3 := le_trans hε_le (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith
  have h3η_c2 : 3 * η ≤ c2 := by
    have : η ≤ c2 / 3 := le_trans hη_le (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith
  have hε_p : ε ≤ p / 10 := le_trans hε_le (min_le_right _ _)
  have hη_p : η ≤ p / 10 := le_trans hη_le (min_le_right _ _)
  rcases h95_even ε hε0 hε_c1 η hη0 hη_c1 with ⟨n0_even, hn0_even_1, h95_e⟩
  rcases h95_odd (2 * ε) (by linarith) h2ε_c2 (3 * η) (by linarith) h3η_c2 with
    ⟨n0_odd, _, h95_o⟩
  let n0 : ℕ := max (max n0_even n0_odd) (max (Nat.ceil (2 / ε) + 1) (Nat.ceil (2 / η) + 1))
  refine ⟨n0, le_trans hn0_even_1 (le_trans (le_max_left _ _) (le_max_left _ _)), fun n hn_le => ?_⟩
  have hn_even_ge : n0_even ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_le
  have hn_odd_ge : n0_odd ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_le
  have hn_ε_ge : Nat.ceil (2 / ε) + 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_le
  have hn_η_ge : Nat.ceil (2 / η) + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_le
  have hn_pos : 1 ≤ n := le_trans hn0_even_1 hn_even_ge
  have hnε : 1 ≤ ε * (n : ℝ) := by
    have h1 : 2 / ε ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (2 / ε) ≤ n))
    have h2 : 2 ≤ (n : ℝ) * ε := (div_le_iff₀ hε0).mp h1
    linarith
  have hnη : 1 ≤ η * (n : ℝ) := by
    have h1 : 2 / η ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (2 / η) ≤ n))
    have h2 : 2 ≤ (n : ℝ) * η := (div_le_iff₀ hη0).mp h1
    linarith
  intro V _ _ hnV G hG hreg Δ hdeg_le hdeg_diff hS_card
  have hV_nonempty : (Finset.univ : Finset V).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : Fintype.card V = 0 := by rw [← Finset.card_univ, hemp, Finset.card_empty]
    omega
  -- Case 0: Δ(G) < Δ -> apply Vizing's theorem directly
  by_cases hΔ_att : ∃ v : V, finsetDeg G v = Δ
  · -- Δ(G) = Δ
    have hΔ_lb : (p - 3 * ε) * (n : ℝ) ≤ (Δ : ℝ) :=
      max_deg_lower_bound hp1 hε0 hε_p hnε hnV G hreg hdeg_le
    let S : Finset V := Finset.univ.filter (fun v => finsetDeg G v < Δ)
    by_cases hn_even : Even n
    · -- Even n: apply Theorem 9.5 directly to G
      let δ : ℕ := Finset.univ.inf' hV_nonempty (fun v => finsetDeg G v)
      have hδ_le : ∀ v : V, δ ≤ finsetDeg G v := fun v => Finset.inf'_le _ (Finset.mem_univ v)
      have hδ_att : ∃ w : V, finsetDeg G w = δ := by
        rcases Finset.exists_mem_eq_inf' hV_nonempty (fun v => finsetDeg G v) with ⟨w, _, hw⟩
        exact ⟨w, hw.symm⟩
      rcases hδ_att with ⟨w0, hw0⟩
      have hΔδ_le : δ ≤ Δ := hw0 ▸ hdeg_le w0
      have hΔδ_diff : (Δ : ℝ) - (δ : ℝ) ≤ η * (n : ℝ) := by
        rw [← hw0]; exact hdeg_diff w0
      have hdef_sum : 2 * (Δ - δ) ≤ ∑ v : V, (Δ - finsetDeg G v) := by
        have h1 : 2 * (Δ - δ) ≤ Δ := by
          have hR : ((2 * (Δ - δ) : ℕ) : ℝ) ≤ (Δ : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hΔδ_le]
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith
          exact_mod_cast hR
        have h2 : S.card ≤ ∑ v : V, (Δ - finsetDeg G v) := by
          calc
            S.card = ∑ _v ∈ S, 1 := by simp
            _ ≤ ∑ v ∈ S, (Δ - finsetDeg G v) := Finset.sum_le_sum (fun v hv => by
                have := (Finset.mem_filter.mp hv).2; omega)
            _ ≤ ∑ v ∈ (Finset.univ : Finset V), (Δ - finsetDeg G v) :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ S)
        exact le_trans h1 (le_trans hS_card h2)
      exact h95_e n hn_even_ge hn_even hnV G hG hreg Δ δ
        (fun v => ⟨hδ_le v, hdeg_le v⟩) hΔ_att ⟨w0, hw0⟩ hΔδ_diff hdef_sum
    · -- Odd n: add a new vertex adjacent to t = ⌊Δ - 2 η n⌋ vertices of degree < Δ
      have hn1_even : Even (n + 1) := by
        rcases Nat.not_even_iff_odd.mp hn_even with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      have hn1_ge : n0_odd ≤ n + 1 := le_trans hn_odd_ge (Nat.le_succ n)
      have hΔ_2η_nn : 0 ≤ (Δ : ℝ) - 2 * η * (n : ℝ) := by
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      let t : ℕ := Nat.floor ((Δ : ℝ) - 2 * η * (n : ℝ))
      have ht_le_real : (t : ℝ) ≤ (Δ : ℝ) - 2 * η * (n : ℝ) := Nat.floor_le hΔ_2η_nn
      have ht_gt_real : (Δ : ℝ) - 2 * η * (n : ℝ) - 1 < (t : ℝ) := Nat.sub_one_lt_floor _
      have ht_le_Δ : t ≤ Δ := by
        have hR : (t : ℝ) ≤ (Δ : ℝ) := by
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        exact_mod_cast hR
      rcases Finset.exists_subset_card_eq (le_trans ht_le_Δ hS_card) with ⟨T, hTS, hT_card⟩
      let Gstar := addStarVertex G T
      have hcard_opt : Fintype.card (Option V) = n + 1 := by rw [Fintype.card_option, hnV]
      have hGstar_two : ∀ e ∈ Gstar, e.card = 2 := addStarVertex_card_two G hG T
      have hGstar_reg : IsLowerRegular (p / 4) (2 * ε) Gstar :=
        addStarVertex_lowerRegular hε0 hε_p hnε hnV G hreg T
      have hGstar_deg_bounds : ∀ x : Option V, t ≤ finsetDeg Gstar x ∧ finsetDeg Gstar x ≤ Δ := by
        intro x
        cases x with
        | none =>
          rw [addStarVertex_deg_none, hT_card]
          exact ⟨le_rfl, ht_le_Δ⟩
        | some v =>
          rw [addStarVertex_deg_some]
          constructor
          · have h1 : (t : ℝ) ≤ (finsetDeg G v : ℝ) := by
              have hd := hdeg_diff v
              have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              nlinarith
            have h2 : t ≤ finsetDeg G v := by exact_mod_cast h1
            omega
          · by_cases hvT : v ∈ T
            · rw [if_pos hvT]
              have hvS : finsetDeg G v < Δ := (Finset.mem_filter.mp (hTS hvT)).2
              omega
            · rw [if_neg hvT, add_zero]
              exact hdeg_le v
      have hGstar_Δ_att : ∃ x : Option V, finsetDeg Gstar x = Δ := by
        rcases hΔ_att with ⟨v0, hv0⟩
        refine ⟨some v0, ?_⟩
        rw [addStarVertex_deg_some]
        have hv0_notT : v0 ∉ T := fun hT => by
          have := (Finset.mem_filter.mp (hTS hT)).2
          omega
        rw [if_neg hv0_notT, add_zero, hv0]
      have hGstar_t_att : ∃ w : Option V, finsetDeg Gstar w = t := by
        exact ⟨none, by rw [addStarVertex_deg_none, hT_card]⟩
      have hGstar_diff : (Δ : ℝ) - (t : ℝ) ≤ (3 * η) * ((n + 1 : ℕ) : ℝ) := by
        have hn1R : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast rfl
        rw [hn1R]
        nlinarith
      have hGstar_def : 2 * (Δ - t) ≤ ∑ x : Option V, (Δ - finsetDeg Gstar x) := by
        rw [Fintype.sum_option, addStarVertex_deg_none, hT_card]
        have hST : Δ - t ≤ (S \ T).card := by
          rw [Finset.card_sdiff hTS, hT_card]
          omega
        have hsum_ge : (S \ T).card ≤ ∑ v : V, (Δ - finsetDeg Gstar (some v)) := by
          calc
            (S \ T).card = ∑ _v ∈ S \ T, 1 := by simp
            _ ≤ ∑ v ∈ S \ T, (Δ - finsetDeg Gstar (some v)) := by
              refine Finset.sum_le_sum (fun v hv => ?_)
              have ⟨hvS, hvNotT⟩ := Finset.mem_sdiff.mp hv
              rw [addStarVertex_deg_some, if_neg hvNotT, add_zero]
              have := (Finset.mem_filter.mp hvS).2
              omega
            _ ≤ ∑ v ∈ (Finset.univ : Finset V), (Δ - finsetDeg Gstar (some v)) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        omega
      have hcol_star : HasProperEdgeColoring Gstar Δ :=
        h95_o (n + 1) hn1_ge hn1_even hcard_opt Gstar hGstar_two hGstar_reg
          Δ t hGstar_deg_bounds hGstar_Δ_att hGstar_t_att hGstar_diff hGstar_def
      exact coloring_of_addStarVertex G T Δ hcol_star
  · -- Case 0: every vertex has degree strictly less than Δ -> apply Vizing's theorem
    push_neg at hΔ_att
    have hdeg_lt : ∀ v : V, finsetDeg G v < Δ := fun v => lt_of_le_of_ne (hdeg_le v) (hΔ_att v)
    rcases hV_nonempty with ⟨v0, _⟩
    have hΔ_pos : 1 ≤ Δ := by have := hdeg_lt v0; omega
    have hviz : HasProperEdgeColoring G ((Δ - 1) + 1) :=
      ErdosFaberLovasz.Impl.Ext11.Sec9.Vizing.Main.vizing G hG (Δ - 1) (fun v => by
        have := hdeg_lt v; omega)
    have hΔ_eq : (Δ - 1) + 1 = Δ := Nat.sub_add_cancel hΔ_pos
    simpa [hΔ_eq] using hviz

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Red.Main
