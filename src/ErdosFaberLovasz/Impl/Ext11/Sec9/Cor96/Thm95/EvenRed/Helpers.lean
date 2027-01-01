import Mathlib
import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Basic helpers for the Theorem 9.5 even-order regularisation reduction
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.EvenRed

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework

lemma sum_finsetDeg_eq_two_mul_card {V : Type} [Fintype V] [DecidableEq V]
    (G : Finset (Finset V)) (hG2 : ∀ e ∈ G, e.card = 2) :
    ∑ v : V, finsetDeg G v = 2 * G.card := by
  have h1 : ∀ v : V, finsetDeg G v = ∑ e ∈ G, if v ∈ e then 1 else 0 := fun v => by simp [finsetDeg]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ e ∈ G, (∑ v : V, if v ∈ e then (1 : ℕ) else 0) = 2 := by
    intro e he
    have hfilt : (Finset.univ.filter (fun v : V => v ∈ e)) = e := by ext v; simp
    calc (∑ v : V, if v ∈ e then (1 : ℕ) else 0)
        = (Finset.univ.filter (fun v : V => v ∈ e)).card := by simp
      _ = e.card := by rw [hfilt]
      _ = 2 := hG2 e he
  rw [Finset.sum_congr rfl h2]
  simp [Nat.mul_comm]

lemma sum_multiDeg_eq_two_mul_card {V : Type} [Fintype V] [DecidableEq V]
    (A : Multiset (Finset V)) (hA2 : ∀ e ∈ A, e.card = 2) :
    ∑ v : V, multiDeg A v = 2 * A.card := by
  induction A using Multiset.induction_on with
  | empty => simp [multiDeg]
  | cons e A ih =>
      have he2 : e.card = 2 := hA2 e (Multiset.mem_cons_self e A)
      have hA2' : ∀ f ∈ A, f.card = 2 := fun f hf => hA2 f (Multiset.mem_cons_of_mem hf)
      have hstep : ∀ v : V, multiDeg (e ::ₘ A) v = (if v ∈ e then 1 else 0) + multiDeg A v := by
        intro v; unfold multiDeg
        by_cases hv : v ∈ e
        · rw [Multiset.filter_cons_of_pos A hv]; simp [hv, Nat.add_comm]
        · rw [Multiset.filter_cons_of_neg A hv]; simp [hv]
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, ih hA2']
      have hesum : (∑ v : V, if v ∈ e then (1 : ℕ) else 0) = 2 := by
        have hfilt : (Finset.univ.filter (fun v : V => v ∈ e)) = e := by ext v; simp
        calc (∑ v : V, if v ∈ e then (1 : ℕ) else 0)
            = (Finset.univ.filter (fun v : V => v ∈ e)).card := by simp
          _ = e.card := by rw [hfilt]
          _ = 2 := he2
      rw [hesum, Multiset.card_cons]; omega

lemma multiDeg_add {V : Type} [DecidableEq V]
    (A B : Multiset (Finset V)) (v : V) :
    multiDeg (A + B) v = multiDeg A v + multiDeg B v := by
  simp [multiDeg, Multiset.filter_add]

lemma multiDeg_sum {V ι : Type} [DecidableEq V]
    (s : Finset ι) (f : ι → Multiset (Finset V)) (v : V) :
    multiDeg (∑ i ∈ s, f i) v = ∑ i ∈ s, multiDeg (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multiDeg]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, multiDeg_add, ih, Finset.sum_insert ha]

lemma multiDeg_val_eq_finsetDeg {V : Type} [DecidableEq V]
    (S : Finset (Finset V)) (v : V) : multiDeg S.val v = finsetDeg S v := rfl

lemma finsetDeg_sdiff_add {V : Type} [DecidableEq V]
    {G F : Finset (Finset V)} (hFG : F ⊆ G) (v : V) :
    finsetDeg (G \ F) v + finsetDeg F v = finsetDeg G v := by
  unfold finsetDeg
  have hdisj : Disjoint ((G \ F).filter (fun e => v ∈ e)) (F.filter (fun e => v ∈ e)) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) disjoint_sdiff_self_left
  have hunion :
      (G \ F).filter (fun e => v ∈ e) ∪ F.filter (fun e => v ∈ e) =
        G.filter (fun e => v ∈ e) := by
    rw [← Finset.filter_union, Finset.sdiff_union_of_subset hFG]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma finsetDeg_matching_eq_ite {V : Type} [DecidableEq V]
    {M : Finset (Finset V)} (hM : IsMatching M) (v : V) :
    finsetDeg M v = if v ∈ vertsOf M then 1 else 0 := by
  unfold finsetDeg
  by_cases hv : v ∈ vertsOf M
  · simp only [hv, ↓reduceIte]
    rcases Finset.mem_biUnion.mp hv with ⟨e, heM, hve⟩
    have hfilt : M.filter (fun f => v ∈ f) = {e} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hfM, hvf⟩
        by_contra hne
        exact Finset.disjoint_left.mp (hM f hfM e heM hne) hvf hve
      · rintro rfl; exact ⟨heM, hve⟩
    rw [hfilt, Finset.card_singleton]
  · simp only [hv, ↓reduceIte]
    apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro e heM hve
    exact hv (Finset.mem_biUnion.mpr ⟨e, heM, hve⟩)

lemma hasProperEdgeColoring_empty {V : Type} [DecidableEq V] (k : ℕ) :
    HasProperEdgeColoring (∅ : Finset (Finset V)) k :=
  ⟨fun e => absurd e.2 (Finset.not_mem_empty _), fun e => absurd e.2 (Finset.not_mem_empty _)⟩

lemma hasProperEdgeColoring_union {V : Type} [DecidableEq V]
    {E₁ E₂ : Finset (Finset V)} {k₁ k₂ : ℕ}
    (h1 : HasProperEdgeColoring E₁ k₁) (h2 : HasProperEdgeColoring E₂ k₂) :
    HasProperEdgeColoring (E₁ ∪ E₂) (k₁ + k₂) := by
  rcases h1 with ⟨c₁, hc₁⟩
  rcases h2 with ⟨c₂, hc₂⟩
  refine ⟨fun e =>
    if h : e.1 ∈ E₁ then
      ⟨(c₁ ⟨e.1, h⟩).val, Nat.lt_of_lt_of_le (c₁ ⟨e.1, h⟩).isLt (Nat.le_add_right k₁ k₂)⟩
    else
      ⟨k₁ + (c₂ ⟨e.1, (Finset.mem_union.mp e.2).resolve_left h⟩).val,
        Nat.add_lt_add_left (c₂ ⟨e.1, (Finset.mem_union.mp e.2).resolve_left h⟩).isLt k₁⟩,
    ?_⟩
  intro e f hef hinter
  by_cases he : e.1 ∈ E₁ <;> by_cases hf : f.1 ∈ E₁
  · simp only [he, hf, ↓reduceDIte]
    intro heq; injection heq with hval
    exact hc₁ ⟨e.1, he⟩ ⟨f.1, hf⟩ (by intro h; injection h with h1; exact hef (Subtype.ext h1)) hinter (Fin.ext hval)
  · simp only [he, hf, ↓reduceDIte]; intro heq; injection heq with hval
    have := (c₁ ⟨e.1, he⟩).isLt; omega
  · simp only [he, hf, ↓reduceDIte]; intro heq; injection heq with hval
    have := (c₁ ⟨f.1, hf⟩).isLt; omega
  · simp only [he, hf, ↓reduceDIte]; intro heq; injection heq with hval
    have he2 : e.1 ∈ E₂ := (Finset.mem_union.mp e.2).resolve_left he
    have hf2 : f.1 ∈ E₂ := (Finset.mem_union.mp f.2).resolve_left hf
    exact hc₂ ⟨e.1, he2⟩ ⟨f.1, hf2⟩ (by intro h; injection h with h1; exact hef (Subtype.ext h1))
      hinter (Fin.ext (Nat.add_left_cancel hval))

lemma card_crossEdges_le_sum_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : Finset (Finset V)) (V1 V2 : Finset V) :
    (crossEdges G V1 V2).card ≤ ∑ v ∈ V1, finsetDeg G v := by
  have hsub : crossEdges G V1 V2 ⊆ V1.biUnion (fun v => G.filter (fun e => v ∈ e)) := by
    intro e he
    have he' := Finset.mem_filter.mp he
    rcases he'.2.1 with ⟨v, hv⟩
    have hv' := Finset.mem_inter.mp hv
    exact Finset.mem_biUnion.mpr ⟨v, hv'.2, Finset.mem_filter.mpr ⟨he'.1, hv'.1⟩⟩
  calc (crossEdges G V1 V2).card
      ≤ (V1.biUnion (fun v => G.filter (fun e => v ∈ e))).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ V1, (G.filter (fun e => v ∈ e)).card := Finset.card_biUnion_le
    _ = ∑ v ∈ V1, finsetDeg G v := rfl

lemma max_deg_lower_bound {V : Type} [Fintype V] [DecidableEq V]
    {n Δ : ℕ} {p ε : ℝ}
    (hp1 : p < 1) (hε0 : 0 < ε) (hεp : ε ≤ p / 10)
    (hnε : 1 ≤ ε * (n : ℝ)) (hnV : Fintype.card V = n)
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
      (by rw [hcard_univ]; exact hk_le_n) with ⟨V1, _, hV1_card⟩
  let V2 : Finset V := Finset.univ \ V1
  have hdisj : Disjoint V1 V2 := disjoint_sdiff_self_right
  have hV2_card : V2.card = n - k := by
    rw [Finset.card_sdiff (Finset.subset_univ V1), hcard_univ, hV1_card]
  have hV1_ge : ε * (Fintype.card V : ℝ) ≤ (V1.card : ℝ) := by rw [hnV, hV1_card]; exact hk_ge
  have hV2_real : (V2.card : ℝ) = (n : ℝ) - (k : ℝ) := by rw [hV2_card, Nat.cast_sub hk_le_n]
  have hV2_ge_1m : (1 - 2 * ε) * (n : ℝ) ≤ (V2.card : ℝ) := by rw [hV2_real]; linarith
  have hV2_ge : ε * (Fintype.card V : ℝ) ≤ (V2.card : ℝ) := by
    rw [hnV]; have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
  have hcross_lb : (p - ε) * (V1.card : ℝ) * (V2.card : ℝ) ≤ ((crossEdges G V1 V2).card : ℝ) :=
    hreg V1 V2 hdisj hV1_ge hV2_ge
  have hcross_ub : ((crossEdges G V1 V2).card : ℝ) ≤ (V1.card : ℝ) * (Δ : ℝ) := by
    have h1 : (crossEdges G V1 V2).card ≤ V1.card * Δ := by
      calc (crossEdges G V1 V2).card ≤ ∑ v ∈ V1, finsetDeg G v := card_crossEdges_le_sum_deg G V1 V2
        _ ≤ ∑ _v ∈ V1, Δ := Finset.sum_le_sum (fun v _ => hdeg v)
        _ = V1.card * Δ := by simp
    exact_mod_cast h1
  have hstep1 : (p - ε) * (V2.card : ℝ) ≤ (Δ : ℝ) := by
    have hV1_pos : (0 : ℝ) < (V1.card : ℝ) := by rw [hV1_card]; exact hk_pos
    exact le_of_mul_le_mul_left (by linarith : (V1.card : ℝ) * ((p - ε) * (V2.card : ℝ)) ≤ (V1.card : ℝ) * (Δ : ℝ)) hV1_pos
  have hpε_pos : 0 < p - ε := by linarith
  have hstep2 : (p - ε) * ((1 - 2 * ε) * (n : ℝ)) ≤ (p - ε) * (V2.card : ℝ) :=
    mul_le_mul_of_nonneg_left hV2_ge_1m hpε_pos.le
  have hstep3 : (p - 3 * ε) * (n : ℝ) ≤ (p - ε) * ((1 - 2 * ε) * (n : ℝ)) := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hcoef : p - 3 * ε ≤ (p - ε) * (1 - 2 * ε) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hn_nn
    linarith
  linarith

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.EvenRed
