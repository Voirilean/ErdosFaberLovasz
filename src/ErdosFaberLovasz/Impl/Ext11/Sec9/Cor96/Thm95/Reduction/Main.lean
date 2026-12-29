import Mathlib
import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Cor96Aux
import ErdosFaberLovasz.Specs.Thm95Aux

/-!
# Theorem 9.5 Reduction (`EXT11_S9_C96_T95_RED`)

Proves `ErdosFaberLovasz.Specs.Cor96Aux.Theorem95Statement` from:
* `RegularOptimalColoringStatement` (regular case),
* `SpanningLinearForestStatement` (spanning linear forests with prescribed leaves), and
* `HakimiStatement` (Hakimi's multigraphic degree-sequence theorem),
following Glock--Kühn--Osthus (arXiv:1503.00494, Theorem 1.6, pp. 15--16).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Reduction.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Cor96Aux
open ErdosFaberLovasz.Specs.Thm95Aux

section BasicHelpers

/-- Handshaking lemma for simple 2-graphs. -/
private lemma sum_finsetDeg_eq_two_mul_card {V : Type} [Fintype V] [DecidableEq V]
    (G : Finset (Finset V)) (hG2 : ∀ e ∈ G, e.card = 2) :
    ∑ v : V, finsetDeg G v = 2 * G.card := by
  have h1 : ∀ v : V, finsetDeg G v = ∑ e ∈ G, if v ∈ e then 1 else 0 := by
    intro v
    simp [finsetDeg]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ e ∈ G, (∑ v : V, if v ∈ e then (1 : ℕ) else 0) = 2 := by
    intro e he
    have hfilt : (Finset.univ.filter (fun v : V => v ∈ e)) = e := by
      ext v; simp
    calc
      (∑ v : V, if v ∈ e then (1 : ℕ) else 0)
          = (Finset.univ.filter (fun v : V => v ∈ e)).card := by simp
      _ = e.card := by rw [hfilt]
      _ = 2 := hG2 e he
  rw [Finset.sum_congr rfl h2]
  simp [Nat.mul_comm]

/-- Handshaking lemma for loopless multigraphs. -/
private lemma sum_multiDeg_eq_two_mul_card {V : Type} [Fintype V] [DecidableEq V]
    (A : Multiset (Finset V)) (hA2 : ∀ e ∈ A, e.card = 2) :
    ∑ v : V, multiDeg A v = 2 * A.card := by
  induction A using Multiset.induction_on with
  | empty =>
      simp [multiDeg]
  | cons e A ih =>
      have he2 : e.card = 2 := hA2 e (Multiset.mem_cons_self e A)
      have hA2' : ∀ f ∈ A, f.card = 2 := fun f hf => hA2 f (Multiset.mem_cons_of_mem hf)
      have hstep : ∀ v : V, multiDeg (e ::ₘ A) v = (if v ∈ e then 1 else 0) + multiDeg A v := by
        intro v
        unfold multiDeg
        by_cases hv : v ∈ e
        · rw [Multiset.filter_cons_of_pos A hv]; simp [hv, Nat.add_comm]
        · rw [Multiset.filter_cons_of_neg A hv]; simp [hv]
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, ih hA2']
      have hesum : (∑ v : V, if v ∈ e then (1 : ℕ) else 0) = 2 := by
        have hfilt : (Finset.univ.filter (fun v : V => v ∈ e)) = e := by ext v; simp
        calc
          (∑ v : V, if v ∈ e then (1 : ℕ) else 0)
              = (Finset.univ.filter (fun v : V => v ∈ e)).card := by simp
          _ = e.card := by rw [hfilt]
          _ = 2 := he2
      rw [hesum, Multiset.card_cons]
      omega

private lemma multiDeg_add {V : Type} [DecidableEq V]
    (A B : Multiset (Finset V)) (v : V) :
    multiDeg (A + B) v = multiDeg A v + multiDeg B v := by
  simp [multiDeg, Multiset.filter_add]

private lemma multiDeg_sum {V ι : Type} [DecidableEq V]
    (s : Finset ι) (f : ι → Multiset (Finset V)) (v : V) :
    multiDeg (∑ i ∈ s, f i) v = ∑ i ∈ s, multiDeg (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multiDeg]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, multiDeg_add, ih, Finset.sum_insert ha]

private lemma multiDeg_val_eq_finsetDeg {V : Type} [DecidableEq V]
    (S : Finset (Finset V)) (v : V) :
    multiDeg S.val v = finsetDeg S v := rfl

private lemma finsetDeg_sdiff_add {V : Type} [DecidableEq V]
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

private lemma finsetDeg_matching_eq_ite {V : Type} [DecidableEq V]
    {M : Finset (Finset V)} (hM : IsMatching M) (v : V) :
    finsetDeg M v = if v ∈ vertsOf M then 1 else 0 := by
  unfold finsetDeg
  by_cases hv : v ∈ vertsOf M
  · simp only [hv, ↓reduceIte]
    rcases Finset.mem_biUnion.mp hv with ⟨e, heM, hve⟩
    have hfilt : M.filter (fun f => v ∈ f) = {e} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hfM, hvf⟩
        by_contra hne
        exact Finset.disjoint_left.mp (hM f hfM e heM hne) hvf hve
      · rintro rfl
        exact ⟨heM, hve⟩
    rw [hfilt, Finset.card_singleton]
  · simp only [hv, ↓reduceIte]
    apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro e heM hve
    exact hv (Finset.mem_biUnion.mpr ⟨e, heM, hve⟩)

private lemma hasProperEdgeColoring_empty {V : Type} [DecidableEq V] (k : ℕ) :
    HasProperEdgeColoring (∅ : Finset (Finset V)) k := by
  refine ⟨fun e => absurd e.2 (Finset.not_mem_empty _), fun e => absurd e.2 (Finset.not_mem_empty _)⟩

private lemma hasProperEdgeColoring_union {V : Type} [DecidableEq V]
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
    intro heq
    injection heq with hval
    have hc_eq : c₁ ⟨e.1, he⟩ = c₁ ⟨f.1, hf⟩ := Fin.ext hval
    have hne : (⟨e.1, he⟩ : {x // x ∈ E₁}) ≠ ⟨f.1, hf⟩ := by
      intro hsub
      injection hsub with h1
      exact hef (Subtype.ext h1)
    exact hc₁ ⟨e.1, he⟩ ⟨f.1, hf⟩ hne hinter hc_eq
  · simp only [he, hf, ↓reduceDIte]
    intro heq
    injection heq with hval
    have hlt := (c₁ ⟨e.1, he⟩).isLt
    omega
  · simp only [he, hf, ↓reduceDIte]
    intro heq
    injection heq with hval
    have hlt := (c₁ ⟨f.1, hf⟩).isLt
    omega
  · simp only [he, hf, ↓reduceDIte]
    intro heq
    injection heq with hval
    have he2 : e.1 ∈ E₂ := (Finset.mem_union.mp e.2).resolve_left he
    have hf2 : f.1 ∈ E₂ := (Finset.mem_union.mp f.2).resolve_left hf
    have hc_eq : c₂ ⟨e.1, he2⟩ = c₂ ⟨f.1, hf2⟩ := Fin.ext (Nat.add_left_cancel hval)
    have hne : (⟨e.1, he2⟩ : {x // x ∈ E₂}) ≠ ⟨f.1, hf2⟩ := by
      intro hsub
      injection hsub with h1
      exact hef (Subtype.ext h1)
    exact hc₂ ⟨e.1, he2⟩ ⟨f.1, hf2⟩ hne hinter hc_eq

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

end BasicHelpers

section GreedyMatchingDecomposition

/-- Greedily decompose a loopless multigraph `A` of maximum degree `≤ D` into `t`
matchings each of size at most `m`, whenever `2 * D + A.card / m + 1 ≤ t`. -/
private lemma decompose_multigraph_into_matchings {V : Type} [Fintype V] [DecidableEq V]
    (A : Multiset (Finset V)) (hA2 : ∀ e ∈ A, e.card = 2)
    (D m t : ℕ) (hm : 1 ≤ m)
    (hdeg : ∀ v : V, multiDeg A v ≤ D)
    (ht : 2 * D + A.card / m + 1 ≤ t) :
    ∃ M : Fin t → Finset (Finset V),
      (∀ i, ∀ e ∈ M i, e.card = 2) ∧
      (∀ i, IsMatching (M i)) ∧
      (∀ i, (M i).card ≤ m) ∧
      (∑ i : Fin t, (M i).val) = A := by
  induction A using Multiset.induction_on with
  | empty =>
      refine ⟨fun _ => ∅, by simp, fun _ e he => absurd he (Finset.not_mem_empty _),
        by simp, by simp⟩
  | cons e A ih =>
      have he2 : e.card = 2 := hA2 e (Multiset.mem_cons_self e A)
      have hA2' : ∀ f ∈ A, f.card = 2 := fun f hf => hA2 f (Multiset.mem_cons_of_mem hf)
      have hdeg' : ∀ v : V, multiDeg A v ≤ D := by
        intro v
        have hle : multiDeg A v ≤ multiDeg (e ::ₘ A) v := by
          unfold multiDeg
          by_cases hv : v ∈ e
          · rw [Multiset.filter_cons_of_pos A hv]; simp
          · rw [Multiset.filter_cons_of_neg A hv]
        exact le_trans hle (hdeg v)
      have ht' : 2 * D + A.card / m + 1 ≤ t := by
        have hdiv : A.card / m ≤ (e ::ₘ A).card / m :=
          Nat.div_le_div_right (by rw [Multiset.card_cons]; omega)
        omega
      obtain ⟨M, hM2, hMmatch, hMcard, hMsum⟩ := ih hA2' hdeg' ht'
      rcases Finset.card_eq_two.mp he2 with ⟨u, v, huv, rfl⟩
      let Bu : Finset (Fin t) := Finset.univ.filter (fun i => u ∈ vertsOf (M i))
      let Bv : Finset (Fin t) := Finset.univ.filter (fun i => v ∈ vertsOf (M i))
      let Bfull : Finset (Fin t) := Finset.univ.filter (fun i => m ≤ (M i).card)
      have hBu : Bu.card ≤ D := by
        have h1 : Bu.card ≤ ∑ i : Fin t, multiDeg (M i).val u := by
          calc
            Bu.card = ∑ _i ∈ Bu, 1 := by simp
            _ ≤ ∑ i ∈ Bu, multiDeg (M i).val u := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hu : u ∈ vertsOf (M i) := (Finset.mem_filter.mp hi).2
              rw [multiDeg_val_eq_finsetDeg, finsetDeg_matching_eq_ite (hMmatch i) u]
              simp [hu]
            _ ≤ ∑ i : Fin t, multiDeg (M i).val u :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ Bu)
        rw [← multiDeg_sum, hMsum] at h1
        exact le_trans h1 (hdeg' u)
      have hBv : Bv.card ≤ D := by
        have h1 : Bv.card ≤ ∑ i : Fin t, multiDeg (M i).val v := by
          calc
            Bv.card = ∑ _i ∈ Bv, 1 := by simp
            _ ≤ ∑ i ∈ Bv, multiDeg (M i).val v := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hv : v ∈ vertsOf (M i) := (Finset.mem_filter.mp hi).2
              rw [multiDeg_val_eq_finsetDeg, finsetDeg_matching_eq_ite (hMmatch i) v]
              simp [hv]
            _ ≤ ∑ i : Fin t, multiDeg (M i).val v :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ Bv)
        rw [← multiDeg_sum, hMsum] at h1
        exact le_trans h1 (hdeg' v)
      have hBfull : Bfull.card ≤ A.card / m := by
        have hmul : m * Bfull.card ≤ A.card := by
          calc
            m * Bfull.card = ∑ _i ∈ Bfull, m := by simp [Nat.mul_comm]
            _ ≤ ∑ i ∈ Bfull, (M i).card :=
              Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
            _ ≤ ∑ i : Fin t, (M i).card :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ Bfull)
            _ = (∑ i : Fin t, (M i).val).card := by
              simp [Multiset.card_sum]
            _ = A.card := by rw [hMsum]
        exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by simpa [Nat.mul_comm] using hmul)
      have hbad_lt : (Bu ∪ Bv ∪ Bfull).card < (Finset.univ : Finset (Fin t)).card := by
        have hunion : (Bu ∪ Bv ∪ Bfull).card ≤ Bu.card + Bv.card + Bfull.card := by
          calc
            (Bu ∪ Bv ∪ Bfull).card ≤ (Bu ∪ Bv).card + Bfull.card := Finset.card_union_le _ _
            _ ≤ Bu.card + Bv.card + Bfull.card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
        have hcard_univ : (Finset.univ : Finset (Fin t)).card = t := by simp
        omega
      have hdiff_ne : ((Finset.univ : Finset (Fin t)) \ (Bu ∪ Bv ∪ Bfull)).Nonempty :=
        Finset.card_pos.mp (by
          rw [Finset.card_sdiff (Finset.subset_univ _)]
          omega)
      obtain ⟨i₀, hi₀⟩ := hdiff_ne
      have hi₀_not : i₀ ∉ Bu ∪ Bv ∪ Bfull := (Finset.mem_sdiff.mp hi₀).2
      have hu_not : u ∉ vertsOf (M i₀) := by
        intro hu
        exact hi₀_not (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)))
      have hv_not : v ∉ vertsOf (M i₀) := by
        intro hv
        exact hi₀_not (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)))
      have hlt_m : (M i₀).card < m := by
        by_contra hge
        have hle : m ≤ (M i₀).card := by omega
        exact hi₀_not (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
      have he_not_mem : ({u, v} : Finset V) ∉ M i₀ := by
        intro hmem
        exact hu_not (Finset.mem_biUnion.mpr ⟨{u, v}, hmem, by simp⟩)
      let M' : Fin t → Finset (Finset V) := Function.update M i₀ (insert ({u, v} : Finset V) (M i₀))
      refine ⟨M', ?_, ?_, ?_, ?_⟩
      · intro i f hf
        by_cases hi : i = i₀
        · subst hi
          simp only [M', Function.update_self, Finset.mem_insert] at hf
          rcases hf with rfl | hf'
          · exact Finset.card_pair huv
          · exact hM2 i f hf'
        · simp only [M', Function.update_of_ne hi] at hf
          exact hM2 i f hf
      · intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [M', Function.update_self]
          intro f hf g hg hfg
          rcases Finset.mem_insert.mp hf with rfl | hf' <;>
          rcases Finset.mem_insert.mp hg with rfl | hg'
          · exact absurd rfl hfg
          · rw [Finset.disjoint_left]
            intro x hx hxg
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hu_not (Finset.mem_biUnion.mpr ⟨g, hg', hxg⟩)
            · rw [Finset.mem_singleton] at hx'
              subst hx'
              exact hv_not (Finset.mem_biUnion.mpr ⟨g, hg', hxg⟩)
          · rw [Finset.disjoint_right]
            intro x hx hxf
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hu_not (Finset.mem_biUnion.mpr ⟨f, hf', hxf⟩)
            · rw [Finset.mem_singleton] at hx'
              subst hx'
              exact hv_not (Finset.mem_biUnion.mpr ⟨f, hf', hxf⟩)
          · exact hMmatch i f hf' g hg' hfg
        · simp only [M', Function.update_of_ne hi]
          exact hMmatch i
      · intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [M', Function.update_self, Finset.card_insert_of_not_mem he_not_mem]
          omega
        · simp only [M', Function.update_of_ne hi]
          exact hMcard i
      · have hsplit1 : ∑ i : Fin t, (M' i).val =
            (M' i₀).val + ∑ i ∈ Finset.univ.erase i₀, (M' i).val :=
          (Finset.add_sum_erase Finset.univ (fun i => (M' i).val) (Finset.mem_univ i₀)).symm
        have hsplit2 : ∑ i : Fin t, (M i).val =
            (M i₀).val + ∑ i ∈ Finset.univ.erase i₀, (M i).val :=
          (Finset.add_sum_erase Finset.univ (fun i => (M i).val) (Finset.mem_univ i₀)).symm
        have hrest : ∑ i ∈ Finset.univ.erase i₀, (M' i).val =
            ∑ i ∈ Finset.univ.erase i₀, (M i).val := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp [M', Function.update_of_ne hne]
        have hupd : (M' i₀).val = ({u, v} : Finset V) ::ₘ (M i₀).val := by
          simp only [M', Function.update_self]
          exact Finset.insert_val_of_not_mem he_not_mem
        rw [hsplit1, hupd, hrest, Multiset.cons_add, ← hsplit2, hMsum]

end GreedyMatchingDecomposition

/-- Main reduction: Theorem 9.5 from the regular case, spanning linear forests, and Hakimi. -/
theorem thm95_of_components
    (hReg : RegularOptimalColoringStatement)
    (hLink : SpanningLinearForestStatement)
    (hHakimi : HakimiStatement) :
    Theorem95Statement := by
  intro p hp0 hp1
  have hp2_pos : 0 < p / 2 := by linarith
  have hp2_lt1 : p / 2 < 1 := by linarith
  have hα_pos : 0 < p / 4 := by linarith
  have hα_lt1 : p / 4 < 1 := by linarith
  obtain ⟨c_reg, hc_reg_pos, hc_reg_le1, hReg_body⟩ := hReg (p / 2) hp2_pos hp2_lt1
  obtain ⟨c_link, hc_link_pos, hc_link_le1, hLink_body⟩ :=
    hLink (p / 2) (p / 4) hp2_pos hp2_lt1 hα_pos hα_lt1
  let ε' : ℝ := min (min c_reg c_link) (p / 8)
  have hε'_pos : 0 < ε' := by
    dsimp only [ε']
    exact lt_min (lt_min hc_reg_pos hc_link_pos) (by linarith)
  have hε'_le_reg : ε' ≤ c_reg := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε'_le_link : ε' ≤ c_link := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε'_le_p8 : ε' ≤ p / 8 := min_le_right _ _
  have hε'_le1 : ε' ≤ 1 := le_trans hε'_le_reg hc_reg_le1
  obtain ⟨n_reg, hn_reg_ge1, hReg_n⟩ := hReg_body ε' hε'_pos hε'_le_reg
  obtain ⟨n_link, hn_link_ge1, hLink_n⟩ := hLink_body ε' hε'_pos hε'_le_link
  let c0 : ℝ := min (min ε' (p / 10)) (p * p * ε' / 176)
  have hc0_pos : 0 < c0 := by
    dsimp only [c0]
    exact lt_min (lt_min hε'_pos (by linarith)) (by positivity)
  have hc0_le1 : c0 ≤ 1 := le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) hε'_le1
  refine ⟨c0, hc0_pos, hc0_le1, ?_⟩
  intro ε hε0 hεc0 ν hν0 hνc0
  have hε_le_ε' : ε ≤ ε' := le_trans hεc0 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_le_p10 : ε ≤ p / 10 := le_trans hεc0 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_le_p8 : ε ≤ p / 8 := by linarith
  have hν_le_p10 : ν ≤ p / 10 := le_trans hνc0 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hν_le_quad : ν ≤ p * p * ε' / 176 := le_trans hνc0 (min_le_right _ _)
  let n0 : ℕ :=
    max (max n_reg n_link)
      (max (Nat.ceil (1 / ε)) (max (Nat.ceil (40 / p)) (Nat.ceil (16 / (p * ε')))))
  have hn0_ge1 : 1 ≤ n0 := le_trans hn_reg_ge1 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨n0, hn0_ge1, ?_⟩
  intro n hn hnEven V _ _ hnV G hG2 hGreg Δ δ hdeg_bounds ⟨vΔ, hvΔ⟩ ⟨wδ, hwδ⟩ hgap hdef_cond
  have hn_reg_le : n_reg ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_link_le : n_link ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnε : 1 ≤ ε * (n : ℝ) := by
    have h1 : (1 / ε : ℝ) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    exact (div_le_iff₀ hε0).mp h1 |>.trans_eq (mul_comm _ _)
  have hn_p40 : 40 ≤ p * (n : ℝ) := by
    have h1 : (40 / p : ℝ) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _)
        (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn)
    have h2 := (div_le_iff₀ hp0).mp h1
    linarith
  have hn_pε'16 : 16 ≤ p * ε' * (n : ℝ) := by
    have hpε'_pos : 0 < p * ε' := mul_pos hp0 hε'_pos
    have h1 : (16 / (p * ε') : ℝ) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _)
        (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn)
    have h2 := (div_le_iff₀ hpε'_pos).mp h1
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 1 ≤ n := le_trans hn0_ge1 hn
    exact_mod_cast h1
  -- Step 1: Build the deficit multigraph A via Hakimi's theorem.
  let d : V → ℕ := fun v => Δ - finsetDeg G v
  have hd_sum_add : (∑ v : V, d v) + ∑ v : V, finsetDeg G v = n * Δ := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ v : V, d v + finsetDeg G v = Δ := fun v => Nat.sub_add_cancel (hdeg_bounds v).2
    simp_rw [hpt]
    simp [hnV]
  have hd_even : Even (∑ v : V, d v) := by
    rcases hnEven with ⟨q, hq⟩
    have hGsum := sum_finsetDeg_eq_two_mul_card G hG2
    have hmul : n * Δ = 2 * (q * Δ) := by rw [hq]; ring
    refine ⟨q * Δ - G.card, ?_⟩
    omega
  have hd_max : ∃ w : V, (∀ v : V, d v ≤ d w) ∧ d w ≤ ∑ v ∈ Finset.univ.erase w, d v := by
    refine ⟨wδ, ?_, ?_⟩
    · intro v
      have h1 := (hdeg_bounds v).1
      dsimp only [d]
      omega
    · have hsplit : d wδ + ∑ v ∈ Finset.univ.erase wδ, d v = ∑ v : V, d v :=
        Finset.add_sum_erase Finset.univ d (Finset.mem_univ wδ)
      have hdw : d wδ = Δ - δ := by simp [d, hwδ]
      have hdef' : 2 * (Δ - δ) ≤ ∑ v : V, d v := hdef_cond
      omega
  obtain ⟨A, hA2, hAdeg⟩ := hHakimi d hd_even hd_max
  -- Step 2: Greedily decompose A into t small matchings M_i of size ≤ m ≤ (p/4)*n/5.
  let m : ℕ := Nat.floor ((p / 4) * (n : ℝ) / 5)
  have hm_ge_real : (p / 4) * (n : ℝ) / 10 ≤ (m : ℝ) := by
    have hsub : (p / 4) * (n : ℝ) / 5 - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hm_le_real : (m : ℝ) ≤ (p / 4) * (n : ℝ) / 5 :=
    Nat.floor_le (by positivity)
  have hm_ge1 : 1 ≤ m := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast h1
  let D : ℕ := Δ - δ
  have hD_deg : ∀ v : V, multiDeg A v ≤ D := by
    intro v
    rw [hAdeg v]
    have h1 := (hdeg_bounds v).1
    dsimp only [d, D]
    omega
  let t : ℕ := 2 * D + A.card / m + 1
  obtain ⟨M, hM2, hMmatch, hMcard, hMsum⟩ :=
    decompose_multigraph_into_matchings A hA2 D m t hm_ge1 hD_deg (le_refl t)
  -- Upper bound on t in terms of ν and n.
  have hAcard_le : 2 * A.card ≤ n * D := by
    rw [← sum_multiDeg_eq_two_mul_card A hA2]
    calc
      ∑ v : V, multiDeg A v ≤ ∑ _v : V, D := Finset.sum_le_sum (fun v _ => hD_deg v)
      _ = n * D := by simp [hnV]
  have hD_real : (D : ℝ) ≤ ν * (n : ℝ) := by
    have hδΔ : δ ≤ Δ := by
      have := hdeg_bounds wδ
      omega
    have hcast : (D : ℝ) = (Δ : ℝ) - (δ : ℝ) := Nat.cast_sub hδΔ
    linarith
  have hAdiv_real : ((A.card / m : ℕ) : ℝ) ≤ (20 / p) * ν * (n : ℝ) := by
    have h1 : ((A.card / m : ℕ) : ℝ) * (m : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self A.card m
    have h2 : (A.card : ℝ) ≤ (n : ℝ) * (D : ℝ) / 2 := by
      have hcast : (2 : ℝ) * (A.card : ℝ) ≤ (n : ℝ) * (D : ℝ) := by exact_mod_cast hAcard_le
      linarith
    have h3 : (A.card : ℝ) ≤ ν * (n : ℝ) * (n : ℝ) / 2 := by
      have hnd : (n : ℝ) * (D : ℝ) ≤ (n : ℝ) * (ν * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hD_real hn_pos.le
      linarith
    have h4 : ((A.card / m : ℕ) : ℝ) * (p * (n : ℝ) / 40) ≤ ν * (n : ℝ) * (n : ℝ) / 2 := by
      have hm_lb : p * (n : ℝ) / 40 ≤ (m : ℝ) := by linarith
      calc
        ((A.card / m : ℕ) : ℝ) * (p * (n : ℝ) / 40)
            ≤ ((A.card / m : ℕ) : ℝ) * (m : ℝ) :=
              mul_le_mul_of_nonneg_left hm_lb (Nat.cast_nonneg _)
        _ ≤ (A.card : ℝ) := h1
        _ ≤ ν * (n : ℝ) * (n : ℝ) / 2 := h3
    have hpn_pos : 0 < p * (n : ℝ) / 40 := by positivity
    have h5 : ((A.card / m : ℕ) : ℝ) ≤ (ν * (n : ℝ) * (n : ℝ) / 2) / (p * (n : ℝ) / 40) :=
      (le_div_iff₀ hpn_pos).mpr h4
    have h6 : (ν * (n : ℝ) * (n : ℝ) / 2) / (p * (n : ℝ) / 40) = (20 / p) * ν * (n : ℝ) := by
      field_simp [hp0.ne', hn_pos.ne']
      ring
    linarith
  have ht_real : (t : ℝ) ≤ (2 + 20 / p) * ν * (n : ℝ) + 1 := by
    have ht_cast : (t : ℝ) = 2 * (D : ℝ) + ((A.card / m : ℕ) : ℝ) + 1 := by
      dsimp only [t]
      push_cast
      ring
    linarith
  have h2t_coef : 2 * (2 + 20 / p) * ν ≤ (p / 4) * ε' := by
    have h1 : 2 + 20 / p ≤ 22 / p := by
      have h2p : (2 : ℝ) ≤ 2 / p := (le_div_iff₀ hp0).mpr (by linarith only [hp1])
      have hsum : 2 / p + 20 / p = 22 / p := by ring
      linarith only [h2p, hsum]
    have hstep1 : 2 * (2 + 20 / p) * ν ≤ (44 / p) * ν := by
      have hmul := mul_le_mul_of_nonneg_right h1 hν0.le
      have hring : 2 * (22 / p * ν) = (44 / p) * ν := by ring
      linarith only [hmul, hring]
    have hstep2 : (44 / p) * ν ≤ (44 / p) * (p * p * ε' / 176) :=
      mul_le_mul_of_nonneg_left hν_le_quad (by positivity)
    have h3 : (44 / p) * (p * p * ε' / 176) = (p / 4) * ε' := by
      field_simp [hp0.ne']
      ring
    linarith only [hstep1, hstep2, h3]
  have h2t_le_pε' : (2 * (t : ℝ)) ≤ (3 * p / 8) * ε' * (n : ℝ) := by
    have h1 : 2 * (2 + 20 / p) * ν * (n : ℝ) ≤ (p / 4) * ε' * (n : ℝ) :=
      mul_le_mul_of_nonneg_right h2t_coef hn_pos.le
    have h2 : (2 : ℝ) ≤ (p / 8) * ε' * (n : ℝ) := by linarith only [hn_pε'16]
    linarith only [ht_real, h1, h2]
  have h2t_le_p4 : (2 * (t : ℝ)) ≤ (p / 4) * (n : ℝ) + (p / 10) * (n : ℝ) := by
    have hcoef : (p / 4) * ε' ≤ p / 4 := by
      have := mul_le_mul_of_nonneg_left hε'_le1 (by linarith only [hp0] : (0 : ℝ) ≤ p / 4)
      linarith only [this]
    have h1 : 2 * (2 + 20 / p) * ν * (n : ℝ) ≤ (p / 4) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_trans h2t_coef hcoef) hn_pos.le
    have h2 : (2 : ℝ) ≤ (p / 10) * (n : ℝ) := by linarith only [hn_p40]
    linarith only [ht_real, h1, h2]
  -- Lower bound on every vertex degree in G.
  have hΔ_lb : (p - 3 * ε) * (n : ℝ) ≤ (Δ : ℝ) :=
    max_deg_lower_bound hp1 hε0 hε_le_p10 hnε hnV G hGreg (fun v => (hdeg_bounds v).2)
  have hδ_lb : (p - 3 * ε - ν) * (n : ℝ) ≤ (δ : ℝ) := by linarith only [hΔ_lb, hgap]
  -- Helper: any subgraph G' ⊆ G with degree drop ≤ 2 * t stays lower (p/2, ε')-regular
  -- and has minimum degree ≥ (p/4) * n.
  have hsub_props : ∀ G' : Finset (Finset V), G' ⊆ G →
      (∀ v : V, finsetDeg G v ≤ finsetDeg G' v + 2 * t) →
      IsLowerRegular (p / 2) ε' G' ∧
        (∀ v : V, (p / 4) * (n : ℝ) ≤ (finsetDeg G' v : ℝ)) := by
    intro G' hG'G hdrop
    constructor
    · intro S T hdisj hS hT
      have hS_ε : ε * (Fintype.card V : ℝ) ≤ (S.card : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hε_le_ε' (Nat.cast_nonneg _)) hS
      have hT_ε : ε * (Fintype.card V : ℝ) ≤ (T.card : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hε_le_ε' (Nat.cast_nonneg _)) hT
      have hG_lb : (p - ε) * (S.card : ℝ) * (T.card : ℝ) ≤ ((crossEdges G S T).card : ℝ) :=
        hGreg S T hdisj hS_ε hT_ε
      have hsub_cross : crossEdges G S T ⊆ crossEdges G' S T ∪ crossEdges (G \ G') S T := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heG, hST⟩
        by_cases he' : e ∈ G'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he', hST⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heG, he'⟩, hST⟩)
      have hcard_split : (crossEdges G S T).card ≤
          (crossEdges G' S T).card + (crossEdges (G \ G') S T).card :=
        le_trans (Finset.card_le_card hsub_cross) (Finset.card_union_le _ _)
      have hdiff_ub : (crossEdges (G \ G') S T).card ≤ S.card * (2 * t) := by
        calc
          (crossEdges (G \ G') S T).card
              ≤ ∑ v ∈ S, finsetDeg (G \ G') v := card_crossEdges_le_sum_deg (G \ G') S T
          _ ≤ ∑ _v ∈ S, (2 * t) := by
              refine Finset.sum_le_sum fun v _ => ?_
              have hadd := finsetDeg_sdiff_add hG'G v
              have hd := hdrop v
              omega
          _ = S.card * (2 * t) := by simp
      have hdiff_real : ((crossEdges (G \ G') S T).card : ℝ) ≤
          (3 * p / 8) * (S.card : ℝ) * (T.card : ℝ) := by
        have hcast : ((crossEdges (G \ G') S T).card : ℝ) ≤ (S.card : ℝ) * (2 * (t : ℝ)) := by
          exact_mod_cast hdiff_ub
        have hT_ge : ε' * (n : ℝ) ≤ (T.card : ℝ) := by rw [← hnV]; exact hT
        have h2t_T : (2 * (t : ℝ)) ≤ (3 * p / 8) * (T.card : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hT_ge (by linarith only [hp0] : (0 : ℝ) ≤ 3 * p / 8)
          linarith only [h2t_le_pε', hmul]
        have hmul2 := mul_le_mul_of_nonneg_left h2t_T (Nat.cast_nonneg S.card)
        linarith only [hcast, hmul2]
      have hsplit_real : ((crossEdges G S T).card : ℝ) ≤
          ((crossEdges G' S T).card : ℝ) + ((crossEdges (G \ G') S T).card : ℝ) := by
        exact_mod_cast hcard_split
      have hST_nn : (0 : ℝ) ≤ (S.card : ℝ) * (T.card : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hcoef : (p / 2 - ε') * ((S.card : ℝ) * (T.card : ℝ)) ≤
          (p - ε - 3 * p / 8) * ((S.card : ℝ) * (T.card : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hε'_pos, hε_le_p8]) hST_nn
      linarith only [hG_lb, hsplit_real, hdiff_real, hcoef]
    · intro v
      have hdv : (δ : ℝ) ≤ (finsetDeg G v : ℝ) := by exact_mod_cast (hdeg_bounds v).1
      have hdrop_r : (finsetDeg G v : ℝ) ≤ (finsetDeg G' v : ℝ) + 2 * (t : ℝ) := by
        exact_mod_cast hdrop v
      have hcoef_deg : (p / 4 + p / 4 + p / 10) * (n : ℝ) ≤ (p - 3 * ε - ν) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hε_le_p10, hν_le_p10]) hn_pos.le
      linarith only [hδ_lb, hdv, hdrop_r, h2t_le_p4, hcoef_deg]
  -- Step 3: Iteratively extract k ≤ t spanning linear forests via hLink.
  have hiter : ∀ k : ℕ, k ≤ t →
      ∃ Gk : Finset (Finset V),
        Gk ⊆ G ∧
        HasProperEdgeColoring (G \ Gk) (2 * k) ∧
        (∀ v : V, finsetDeg Gk v + 2 * k =
          finsetDeg G v + (Finset.univ.filter (fun i : Fin t => i.val < k ∧ v ∈ vertsOf (M i))).card) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨G, Finset.Subset.refl G, ?_, ?_⟩
        · rw [Finset.sdiff_self]
          exact hasProperEdgeColoring_empty 0
        · intro v
          simp
    | succ k ih =>
        intro hk1
        have hkt : k < t := hk1
        obtain ⟨Gk, hGkG, hcolk, hdegk⟩ := ih (Nat.le_of_succ_le hk1)
        have hdropk : ∀ v : V, finsetDeg G v ≤ finsetDeg Gk v + 2 * t := by
          intro v
          have h1 := hdegk v
          omega
        obtain ⟨hGk_reg, hGk_deg⟩ := hsub_props Gk hGkG hdropk
        have hGk2 : ∀ e ∈ Gk, e.card = 2 := fun e he => hG2 e (hGkG he)
        let idx : Fin t := ⟨k, hkt⟩
        have hMidx_card : ((M idx).card : ℝ) ≤ (p / 4) * (n : ℝ) / 5 :=
          le_trans (by exact_mod_cast hMcard idx) hm_le_real
        obtain ⟨F, hFGk, hFcol, hFdeg⟩ :=
          hLink_n n hn_link_le hnV Gk hGk2 hGk_reg hGk_deg (M idx) (hM2 idx) (hMmatch idx) hMidx_card
        refine ⟨Gk \ F, Finset.Subset.trans Finset.sdiff_subset hGkG, ?_, ?_⟩
        · have hunion : G \ (Gk \ F) = (G \ Gk) ∪ F := by
            ext e
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨heG, hnot⟩
              by_cases heGk : e ∈ Gk
              · right
                by_contra heF
                exact hnot ⟨heGk, heF⟩
              · left
                exact ⟨heG, heGk⟩
            · rintro (⟨heG, heGk⟩ | heF)
              · exact ⟨heG, fun h => heGk h.1⟩
              · exact ⟨hGkG (hFGk heF), fun h => h.2 heF⟩
          rw [hunion]
          have hmul : 2 * (k + 1) = 2 * k + 2 := by ring
          rw [hmul]
          exact hasProperEdgeColoring_union hcolk hFcol
        · intro v
          have hadd := finsetDeg_sdiff_add hFGk v
          have hFv := hFdeg v
          have hprev := hdegk v
          have hfilt_eq :
              (Finset.univ.filter (fun i : Fin t => i.val < k + 1 ∧ v ∈ vertsOf (M i))).card =
                (Finset.univ.filter (fun i : Fin t => i.val < k ∧ v ∈ vertsOf (M i))).card +
                  if v ∈ vertsOf (M idx) then 1 else 0 := by
            by_cases hv : v ∈ vertsOf (M idx)
            · simp only [hv, ↓reduceIte]
              have hset :
                  Finset.univ.filter (fun i : Fin t => i.val < k + 1 ∧ v ∈ vertsOf (M i)) =
                    insert idx (Finset.univ.filter (fun i : Fin t => i.val < k ∧ v ∈ vertsOf (M i))) := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨hilt, hvi⟩
                  by_cases heq : i.val = k
                  · left; exact Fin.ext heq
                  · right; exact ⟨by omega, hvi⟩
                · rintro (rfl | ⟨hilt, hvi⟩)
                  · exact ⟨Nat.lt_succ_self k, hv⟩
                  · exact ⟨Nat.lt_succ_of_lt hilt, hvi⟩
              have hnotmem :
                  idx ∉ Finset.univ.filter (fun i : Fin t => i.val < k ∧ v ∈ vertsOf (M i)) := by
                simp [idx]
              rw [hset, Finset.card_insert_of_not_mem hnotmem]
            · simp only [hv, ↓reduceIte, add_zero]
              congr 1
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hilt, hvi⟩
                have hne : i.val ≠ k := by
                  intro heq
                  have : i = idx := Fin.ext heq
                  subst this
                  exact hv hvi
                exact ⟨by omega, hvi⟩
              · rintro ⟨hilt, hvi⟩
                exact ⟨Nat.lt_succ_of_lt hilt, hvi⟩
          rw [hfilt_eq]
          by_cases hv : v ∈ vertsOf (M idx) <;> simp only [hv, ↓reduceIte] at hFv ⊢ <;> omega
  -- Step 4: At k = t, G_t is (Δ - 2 * t)-regular; colour G_t via hReg and recombine.
  obtain ⟨Gt, hGtG, hcol_rem, hdeg_t⟩ := hiter t (le_refl t)
  have hdrop_t : ∀ v : V, finsetDeg G v ≤ finsetDeg Gt v + 2 * t := by
    intro v
    have h1 := hdeg_t v
    omega
  obtain ⟨hGt_reg, _⟩ := hsub_props Gt hGtG hdrop_t
  have hGt2 : ∀ e ∈ Gt, e.card = 2 := fun e he => hG2 e (hGtG he)
  have hsum_verts : ∀ v : V,
      (Finset.univ.filter (fun i : Fin t => i.val < t ∧ v ∈ vertsOf (M i))).card =
        Δ - finsetDeg G v := by
    intro v
    have h1 :
        (Finset.univ.filter (fun i : Fin t => i.val < t ∧ v ∈ vertsOf (M i))).card =
          ∑ i : Fin t, multiDeg (M i).val v := by
      have hfilt :
          Finset.univ.filter (fun i : Fin t => i.val < t ∧ v ∈ vertsOf (M i)) =
            Finset.univ.filter (fun i : Fin t => v ∈ vertsOf (M i)) := by
        ext i; simp [i.isLt]
      rw [hfilt]
      have hpt : ∀ i : Fin t, multiDeg (M i).val v = if v ∈ vertsOf (M i) then 1 else 0 := by
        intro i
        rw [multiDeg_val_eq_finsetDeg, finsetDeg_matching_eq_ite (hMmatch i) v]
      simp_rw [hpt]
      simp
    rw [h1, ← multiDeg_sum, hMsum, hAdeg v]
  have hGt_deg_add : ∀ v : V, finsetDeg Gt v + 2 * t = Δ := by
    intro v
    have h1 := hdeg_t v
    rw [hsum_verts v] at h1
    have hle := (hdeg_bounds v).2
    omega
  have h2t_le_Δ : 2 * t ≤ Δ := by
    have h1 := hGt_deg_add vΔ
    omega
  have hGt_regular : ∀ v : V, finsetDeg Gt v = Δ - 2 * t := by
    intro v
    have h1 := hGt_deg_add v
    omega
  have hcol_Gt : HasProperEdgeColoring Gt (Δ - 2 * t) :=
    hReg_n n hn_reg_le hnEven hnV Gt hGt2 hGt_reg (Δ - 2 * t) hGt_regular
  have hG_eq : G = Gt ∪ (G \ Gt) := (Finset.union_sdiff_of_subset hGtG).symm
  have hcol_sum : HasProperEdgeColoring (Gt ∪ (G \ Gt)) ((Δ - 2 * t) + 2 * t) :=
    hasProperEdgeColoring_union hcol_Gt hcol_rem
  rw [Nat.sub_add_cancel h2t_le_Δ, ← hG_eq] at hcol_sum
  exact hcol_sum

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Reduction.Main
