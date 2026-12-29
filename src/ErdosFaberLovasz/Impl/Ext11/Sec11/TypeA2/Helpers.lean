import Mathlib
import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11Cases
import ErdosFaberLovasz.Specs.Sec11A1

/-!
# Section 11 (Case A2): Combinatorial & Regularity Helpers

Provides the elementary lemmas used across Steps 1–10 of Section 11 (Case A2):
- Claim 1 ((1.1), (1.2), (1.4)) and the huge-edge count bound
- Properties of `regularisedHypergraph` (linearity, `multiGraphPart`, `multiDeg`)
- Observation 7.4 (absorber stability under bounded-degree edge removal and parameter relaxation)
- Lower-regularity stability under bounded-degree edge removal and restriction to `U` (Step 8, F2)
- Composition of `NearlyPerfectCoverage` and `PerfectCoverage` (Step 9)
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Helpers

open scoped BigOperators Classical
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Sec11A1

section BasicLinearity

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma pairwiseDisjoint_erase_of_linear {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    (w : V) :
    ((H.filter (fun e => w ∈ e)) : Set (Finset V)).PairwiseDisjoint (fun e => e.erase w) := by
  intro e he f hf hne
  rw [Finset.mem_coe, Finset.mem_filter] at he hf
  rw [Function.onFun, Finset.disjoint_left]
  intro x hxe hxf
  have hxw : x ≠ w := (Finset.mem_erase.mp hxe).1
  have hxe' : x ∈ e := (Finset.mem_erase.mp hxe).2
  have hxf' : x ∈ f := (Finset.mem_erase.mp hxf).2
  have hsub : ({w, x} : Finset V) ⊆ e ∩ f := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_inter.mpr ⟨he.2, hf.2⟩
    · rw [Finset.mem_singleton.mp hy]
      exact Finset.mem_inter.mpr ⟨hxe', hxf'⟩
  have h2 : 2 ≤ (e ∩ f).card := by
    calc 2 = ({w, x} : Finset V).card := (Finset.card_pair hxw.symm).symm
      _ ≤ (e ∩ f).card := Finset.card_le_card hsub
  have h1 := hlin he.1 hf.1 hne
  omega

lemma sum_card_sub_one_le {H : Finset (Finset V)} (hlin : IsLinearHypergraph H) (w : V) :
    ∑ e ∈ H.filter (fun e => w ∈ e), (e.card - 1) ≤ Fintype.card V - 1 := by
  have hpd := pairwiseDisjoint_erase_of_linear hlin w
  have hcard :
      ((H.filter (fun e => w ∈ e)).biUnion (fun e => e.erase w)).card =
        ∑ e ∈ H.filter (fun e => w ∈ e), (e.erase w).card :=
    Finset.card_biUnion hpd
  have hsub : (H.filter (fun e => w ∈ e)).biUnion (fun e => e.erase w) ⊆ Finset.univ.erase w := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, _, hxe⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxe).1, Finset.mem_univ x⟩
  have hle : ((H.filter (fun e => w ∈ e)).biUnion (fun e => e.erase w)).card ≤
      (Finset.univ.erase w).card := Finset.card_le_card hsub
  have heq : ∑ e ∈ H.filter (fun e => w ∈ e), (e.erase w).card =
      ∑ e ∈ H.filter (fun e => w ∈ e), (e.card - 1) := by
    apply Finset.sum_congr rfl
    intro e he
    exact Finset.card_erase_of_mem (Finset.mem_filter.mp he).2
  rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ] at hle
  omega

lemma finsetDeg_le_card_sub_one {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    (hge2 : ∀ e ∈ H, 2 ≤ e.card) (w : V) :
    finsetDeg H w ≤ Fintype.card V - 1 := by
  have h1 : finsetDeg H w ≤ ∑ e ∈ H.filter (fun e => w ∈ e), (e.card - 1) := by
    unfold finsetDeg
    calc (H.filter (fun e => w ∈ e)).card
        = ∑ _e ∈ H.filter (fun e => w ∈ e), 1 := by simp
      _ ≤ ∑ e ∈ H.filter (fun e => w ∈ e), (e.card - 1) := by
          apply Finset.sum_le_sum
          intro e he
          have := hge2 e (Finset.mem_filter.mp he).1
          omega
  exact le_trans h1 (sum_card_sub_one_le hlin w)

lemma claim1_1 {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    {ε : ℝ} {n : ℕ} (hcard : Fintype.card V = n) (h2le : (2 : ℝ) ≤ ε * (n : ℝ))
    {e : Finset V} (he : e ∈ H) (hU : (e ∩ highDegVerts (graphPart H) ε n).Nonempty) :
    (e.card : ℝ) ≤ ε * (n : ℝ) := by
  by_cases he2 : e.card ≤ 2
  · have : (e.card : ℝ) ≤ 2 := by exact_mod_cast he2
    linarith
  · rcases hU with ⟨w, hw⟩
    rw [Finset.mem_inter] at hw
    have hwe : w ∈ e := hw.1
    have hwU : (1 - ε) * (n : ℝ) ≤ (finsetDeg (graphPart H) w : ℝ) := by
      unfold highDegVerts at hw
      exact (Finset.mem_filter.mp hw.2).2
    have hsum := sum_card_sub_one_le hlin w
    have hdisj : Disjoint ((graphPart H).filter (fun f => w ∈ f)) ({e} : Finset (Finset V)) := by
      rw [Finset.disjoint_singleton_right, Finset.mem_filter]
      rintro ⟨hfG, _⟩
      unfold graphPart at hfG
      have := (Finset.mem_filter.mp hfG).2
      omega
    have hsub : ((graphPart H).filter (fun f => w ∈ f)) ∪ {e} ⊆ H.filter (fun f => w ∈ f) := by
      intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · rw [Finset.mem_filter] at hf ⊢
        exact ⟨(Finset.mem_filter.mp hf.1).1, hf.2⟩
      · rw [Finset.mem_singleton.mp hf, Finset.mem_filter]
        exact ⟨he, hwe⟩
    have hsum2 : finsetDeg (graphPart H) w + (e.card - 1) ≤ Fintype.card V - 1 := by
      calc finsetDeg (graphPart H) w + (e.card - 1)
          = (∑ f ∈ (graphPart H).filter (fun f => w ∈ f), (f.card - 1)) + (e.card - 1) := by
              congr 1
              unfold finsetDeg
              calc ((graphPart H).filter (fun f => w ∈ f)).card
                  = ∑ _f ∈ (graphPart H).filter (fun f => w ∈ f), 1 := by simp
                _ = ∑ f ∈ (graphPart H).filter (fun f => w ∈ f), (f.card - 1) := by
                    apply Finset.sum_congr rfl
                    intro f hf
                    have hfc := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
                    omega
        _ = ∑ f ∈ ((graphPart H).filter (fun f => w ∈ f)) ∪ {e}, (f.card - 1) := by
              rw [Finset.sum_union hdisj, Finset.sum_singleton]
        _ ≤ ∑ f ∈ H.filter (fun f => w ∈ f), (f.card - 1) :=
              Finset.sum_le_sum_of_subset hsub
        _ ≤ Fintype.card V - 1 := hsum
    have hsum2' : finsetDeg (graphPart H) w + e.card ≤ n := by omega
    have hcast : (finsetDeg (graphPart H) w : ℝ) + (e.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hsum2'
    linarith

lemma card_large_incident_le {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    {r0 n : ℕ} (hcard : Fintype.card V = n) (hr0 : 1 ≤ r0) (w : V) :
    ((H.filter (fun f => r0 < f.card ∧ w ∈ f)).card : ℝ) ≤ (n : ℝ) / (r0 : ℝ) := by
  have h1 : (H.filter (fun f => r0 < f.card ∧ w ∈ f)).card * r0 ≤ n := by
    calc (H.filter (fun f => r0 < f.card ∧ w ∈ f)).card * r0
        = ∑ _f ∈ H.filter (fun f => r0 < f.card ∧ w ∈ f), r0 := by simp
      _ ≤ ∑ f ∈ H.filter (fun f => r0 < f.card ∧ w ∈ f), (f.card - 1) := by
          apply Finset.sum_le_sum
          intro f hf
          have := (Finset.mem_filter.mp hf).2.1
          omega
      _ ≤ ∑ f ∈ H.filter (fun f => w ∈ f), (f.card - 1) := by
          apply Finset.sum_le_sum_of_subset
          intro f hf
          rw [Finset.mem_filter] at hf ⊢
          exact ⟨hf.1, hf.2.2⟩
      _ ≤ Fintype.card V - 1 := sum_card_sub_one_le hlin w
      _ ≤ n := by omega
  have hr0_pos : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast hr0
  rw [le_div_iff₀ hr0_pos]
  exact_mod_cast h1

lemma claim1_2 {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    {r0 r1 n : ℕ} (hcard : Fintype.card V = n) (hr0 : 1 ≤ r0)
    {e : Finset V} (he_card : e.card ≤ r1) :
    ((H.filter (fun f => r0 < f.card ∧ (e ∩ f).Nonempty)).card : ℝ) ≤
      2 * (r1 : ℝ) * (n : ℝ) / (r0 : ℝ) := by
  have hsub : H.filter (fun f => r0 < f.card ∧ (e ∩ f).Nonempty) ⊆
      e.biUnion (fun w => H.filter (fun f => r0 < f.card ∧ w ∈ f)) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rcases hf.2.2 with ⟨w, hw⟩
    rw [Finset.mem_inter] at hw
    exact Finset.mem_biUnion.mpr ⟨w, hw.1, Finset.mem_filter.mpr ⟨hf.1, hf.2.1, hw.2⟩⟩
  have hle1 : (H.filter (fun f => r0 < f.card ∧ (e ∩ f).Nonempty)).card ≤
      ∑ w ∈ e, (H.filter (fun f => r0 < f.card ∧ w ∈ f)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hle2 : ((H.filter (fun f => r0 < f.card ∧ (e ∩ f).Nonempty)).card : ℝ) ≤
      ∑ w ∈ e, ((H.filter (fun f => r0 < f.card ∧ w ∈ f)).card : ℝ) := by
    exact_mod_cast hle1
  have hle3 : ∑ w ∈ e, ((H.filter (fun f => r0 < f.card ∧ w ∈ f)).card : ℝ) ≤
      (e.card : ℝ) * ((n : ℝ) / (r0 : ℝ)) := by
    calc ∑ w ∈ e, ((H.filter (fun f => r0 < f.card ∧ w ∈ f)).card : ℝ)
        ≤ ∑ _w ∈ e, ((n : ℝ) / (r0 : ℝ)) :=
          Finset.sum_le_sum (fun w _ => card_large_incident_le hlin hcard hr0 w)
      _ = (e.card : ℝ) * ((n : ℝ) / (r0 : ℝ)) := by simp
  have he_le : (e.card : ℝ) ≤ (r1 : ℝ) := by exact_mod_cast he_card
  have hnonneg : (0 : ℝ) ≤ (n : ℝ) / (r0 : ℝ) := by positivity
  calc ((H.filter (fun f => r0 < f.card ∧ (e ∩ f).Nonempty)).card : ℝ)
      ≤ (e.card : ℝ) * ((n : ℝ) / (r0 : ℝ)) := le_trans hle2 hle3
    _ ≤ (r1 : ℝ) * ((n : ℝ) / (r0 : ℝ)) := mul_le_mul_of_nonneg_right he_le hnonneg
    _ ≤ 2 * (r1 : ℝ) * (n : ℝ) / (r0 : ℝ) := by
        rw [mul_div_assoc]
        have : (0 : ℝ) ≤ (r1 : ℝ) * ((n : ℝ) / (r0 : ℝ)) := by positivity
        linarith

lemma claim1_4_unique {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    {ε : ℝ} {e1 e2 : Finset V} (he1 : e1 ∈ H) (he2 : e2 ∈ H)
    (hd1 : IsDifficult ε H {e1}) (hd2 : IsDifficult ε H {e2}) :
    e1 = e2 := by
  by_contra hne
  let U := highDegVerts (graphPart H) ε (Fintype.card V)
  let W := Finset.univ \ U
  have hW2 : 2 ≤ W.card := hd1.1
  have hv1 : vertsOf ({e1} : Finset (Finset V)) = e1 := by simp [vertsOf]
  have hv2 : vertsOf ({e2} : Finset (Finset V)) = e2 := by simp [vertsOf]
  have h1 : (3 : ℝ) / 4 * (W.card : ℝ) ≤ ((e1 ∩ W).card : ℝ) := by
    simpa [U, W, hv1] using hd1.2
  have h2 : (3 : ℝ) / 4 * (W.card : ℝ) ≤ ((e2 ∩ W).card : ℝ) := by
    simpa [U, W, hv2] using hd2.2
  have hunion : ((e1 ∩ W) ∪ (e2 ∩ W)).card ≤ W.card := by
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx <;> exact (Finset.mem_inter.mp hx).2
  have hinter_eq : (e1 ∩ W) ∩ (e2 ∩ W) = (e1 ∩ e2) ∩ W := by
    ext x; simp [and_assoc, and_left_comm]
  have hinter_le : ((e1 ∩ W) ∩ (e2 ∩ W)).card ≤ (e1 ∩ e2).card := by
    rw [hinter_eq]
    exact Finset.card_le_card Finset.inter_subset_left
  have hlin12 : (e1 ∩ e2).card ≤ 1 := hlin he1 he2 hne
  have hadd := Finset.card_union_add_card_inter (e1 ∩ W) (e2 ∩ W)
  have haddR : ((e1 ∩ W).card : ℝ) + ((e2 ∩ W).card : ℝ) ≤ (W.card : ℝ) + 1 := by
    have : (e1 ∩ W).card + (e2 ∩ W).card ≤ W.card + 1 := by omega
    exact_mod_cast this
  by_cases hW2eq : W.card = 2
  · have hc1 : 2 ≤ (e1 ∩ W).card := by
      have h1' : (3 : ℝ) / 2 ≤ ((e1 ∩ W).card : ℝ) := by rw [hW2eq] at h1; norm_num at h1; linarith
      by_contra hlt; push_neg at hlt
      have : ((e1 ∩ W).card : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hlt
      linarith
    have hc2 : 2 ≤ (e2 ∩ W).card := by
      have h2' : (3 : ℝ) / 2 ≤ ((e2 ∩ W).card : ℝ) := by rw [hW2eq] at h2; norm_num at h2; linarith
      by_contra hlt; push_neg at hlt
      have : ((e2 ∩ W).card : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hlt
      linarith
    omega
  · have hW3 : (3 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast (show 3 ≤ W.card by omega)
    linarith

lemma card_huge_edges_le_sq {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    {β : ℝ} {n : ℕ} (hcard : Fintype.card V = n) (hβ : 0 < β) (hβn : 8 ≤ β * (n : ℝ)) :
    ((H.filter (fun e => β * (n : ℝ) / 4 ≤ (e.card : ℝ))).card : ℝ) ≤ 32 / β ^ 2 := by
  let Hhuge := H.filter (fun e => β * (n : ℝ) / 4 ≤ (e.card : ℝ))
  have hdisj : (Hhuge : Set (Finset V)).PairwiseDisjoint (fun e => e.powersetCard 2) := by
    intro e he f hf hne
    rw [Finset.mem_coe, Finset.mem_filter] at he hf
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpe hpf
    rw [Finset.mem_powersetCard] at hpe hpf
    have hsub : p ⊆ e ∩ f := Finset.subset_inter hpe.1 hpf.1
    have h2 : 2 ≤ (e ∩ f).card := hpe.2 ▸ Finset.card_le_card hsub
    have h1 := hlin he.1 hf.1 hne
    omega
  have hsum_choose : ∑ e ∈ Hhuge, e.card.choose 2 ≤ n.choose 2 := by
    calc ∑ e ∈ Hhuge, e.card.choose 2
        = ∑ e ∈ Hhuge, (e.powersetCard 2).card := by
            apply Finset.sum_congr rfl; intro e _; rw [Finset.card_powersetCard]
      _ = (Hhuge.biUnion (fun e => e.powersetCard 2)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ ((Finset.univ : Finset V).powersetCard 2).card := by
            apply Finset.card_le_card
            intro p hp
            rcases Finset.mem_biUnion.mp hp with ⟨e, _, hpe⟩
            rw [Finset.mem_powersetCard] at hpe ⊢
            exact ⟨Finset.subset_univ _, hpe.2⟩
      _ = n.choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ, hcard]
  have hsum_mul : ∑ e ∈ Hhuge, e.card * (e.card - 1) ≤ n * (n - 1) := by
    have h2 : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := fun m => by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have := Nat.mul_le_mul_left 2 hsum_choose
    rw [Finset.mul_sum] at this
    simp_rw [h2] at this
    exact this
  have hn1 : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    rw [this] at hβn; simp at hβn; linarith
  have hsumR : ∑ e ∈ Hhuge, ((e.card : ℝ) * ((e.card : ℝ) - 1)) ≤ (n : ℝ) ^ 2 := by
    have h1 : ∀ e ∈ Hhuge, ((e.card * (e.card - 1) : ℕ) : ℝ) = (e.card : ℝ) * ((e.card : ℝ) - 1) := by
      intro e he
      have hc : 2 ≤ e.card := by
        have h := (Finset.mem_filter.mp he).2
        have : (2 : ℝ) ≤ (e.card : ℝ) := by linarith
        exact_mod_cast this
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ e.card), Nat.cast_one]
    calc ∑ e ∈ Hhuge, (e.card : ℝ) * ((e.card : ℝ) - 1)
        = ∑ e ∈ Hhuge, ((e.card * (e.card - 1) : ℕ) : ℝ) := by
            apply Finset.sum_congr rfl; intro e he; exact (h1 e he).symm
      _ = ((∑ e ∈ Hhuge, e.card * (e.card - 1) : ℕ) : ℝ) := by rw [Nat.cast_sum]
      _ ≤ ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_mul
      _ = (n : ℝ) * ((n : ℝ) - 1) := by rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
      _ ≤ (n : ℝ) ^ 2 := by nlinarith
  have hterm : ∀ e ∈ Hhuge, (β ^ 2 * (n : ℝ) ^ 2) / 32 ≤ (e.card : ℝ) * ((e.card : ℝ) - 1) := by
    intro e he
    have hc : β * (n : ℝ) / 4 ≤ (e.card : ℝ) := (Finset.mem_filter.mp he).2
    have hc1 : β * (n : ℝ) / 8 ≤ (e.card : ℝ) - 1 := by linarith
    have hpos1 : (0 : ℝ) ≤ β * (n : ℝ) / 4 := by linarith
    have hpos2 : (0 : ℝ) ≤ β * (n : ℝ) / 8 := by linarith
    nlinarith
  have hlow : (Hhuge.card : ℝ) * ((β ^ 2 * (n : ℝ) ^ 2) / 32) ≤ (n : ℝ) ^ 2 := by
    calc (Hhuge.card : ℝ) * ((β ^ 2 * (n : ℝ) ^ 2) / 32)
        = ∑ _e ∈ Hhuge, ((β ^ 2 * (n : ℝ) ^ 2) / 32) := by simp
      _ ≤ ∑ e ∈ Hhuge, (e.card : ℝ) * ((e.card : ℝ) - 1) := Finset.sum_le_sum hterm
      _ ≤ (n : ℝ) ^ 2 := hsumR
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hβ2_pos : (0 : ℝ) < β ^ 2 := sq_pos_of_pos hβ
  rw [le_div_iff₀ hβ2_pos]
  nlinarith [sq_pos_of_pos hn_pos]

end BasicLinearity

section Regularised

variable {V : Type} [Fintype V] [DecidableEq V]

lemma mem_regularisedHypergraph {H : Finset (Finset V)} {e : Finset V} :
    e ∈ regularisedHypergraph H ↔
      e ∈ H ∨ (∃ w : V, e = {w} ∧ 0 < Fintype.card V - 3 - finsetDeg H w) := by
  unfold regularisedHypergraph
  rw [Multiset.mem_add, Finset.mem_val, Multiset.mem_sum]
  constructor
  · rintro (he | ⟨w, _, hw⟩)
    · exact Or.inl he
    · rw [Multiset.mem_replicate] at hw
      exact Or.inr ⟨w, hw.2, Nat.pos_of_ne_zero hw.1⟩
  · rintro (he | ⟨w, rfl, hpos⟩)
    · exact Or.inl he
    · exact Or.inr ⟨w, Finset.mem_univ w, Multiset.mem_replicate.mpr ⟨Nat.ne_of_gt hpos, rfl⟩⟩

lemma isLinearMultiHypergraph_regularised {H : Finset (Finset V)} (hlin : IsLinearHypergraph H) :
    IsLinearMultiHypergraph (regularisedHypergraph H) := by
  constructor
  · intro e _ he2
    unfold regularisedHypergraph
    rw [Multiset.count_add, Multiset.count_sum']
    have hsum0 : ∑ w : V, (Multiset.replicate (Fintype.card V - 3 - finsetDeg H w) ({w} : Finset V)).count e = 0 := by
      apply Finset.sum_eq_zero
      intro w _
      rw [Multiset.count_replicate]
      split_ifs with h
      · subst h; simp at he2
      · rfl
    rw [hsum0, add_zero]
    exact Multiset.nodup_iff_count_le_one.mp H.nodup e
  · intro e he f hf hne
    rw [mem_regularisedHypergraph] at he hf
    rcases he with he | ⟨w, rfl, _⟩
    · rcases hf with hf | ⟨u, rfl, _⟩
      · exact hlin he hf hne
      · exact le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
    · exact le_trans (Finset.card_le_card Finset.inter_subset_left) (by simp)

lemma multiGraphPart_regularised {H : Finset (Finset V)} :
    multiGraphPart (regularisedHypergraph H) = graphPart H := by
  ext e
  unfold multiGraphPart graphPart
  rw [Multiset.mem_toFinset, Multiset.mem_filter, Finset.mem_filter, mem_regularisedHypergraph]
  constructor
  · rintro ⟨he | ⟨w, rfl, _⟩, hc⟩
    · exact ⟨he, hc⟩
    · simp at hc
  · rintro ⟨he, hc⟩
    exact ⟨Or.inl he, hc⟩

omit [Fintype V] in
lemma multiGraphPart_val (H : Finset (Finset V)) :
    multiGraphPart H.val = graphPart H := by
  ext e
  simp [multiGraphPart, graphPart]

lemma multiset_filter_sum_card {ι α : Type*} (s : Finset ι) (f : ι → Multiset α) (p : α → Prop)
    [DecidablePred p] :
    (Multiset.filter p (∑ i ∈ s, f i)).card = ∑ i ∈ s, (Multiset.filter p (f i)).card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Multiset.filter_add, Multiset.card_add, ih]

lemma multiDeg_regularised {H : Finset (Finset V)} (w : V) :
    multiDeg (regularisedHypergraph H) w = finsetDeg H w + (Fintype.card V - 3 - finsetDeg H w) := by
  unfold multiDeg regularisedHypergraph finsetDeg
  rw [Multiset.filter_add, Multiset.card_add]
  congr 1
  rw [multiset_filter_sum_card]
  rw [Finset.sum_eq_single w]
  · rw [Multiset.filter_eq_self.mpr (fun e he => by rw [(Multiset.mem_replicate.mp he).2]; exact Finset.mem_singleton_self w), Multiset.card_replicate]
  · intro u _ huw
    rw [Multiset.filter_eq_nil.mpr (fun e he => by rw [(Multiset.mem_replicate.mp he).2]; simp [Ne.symm huw]), Multiset.card_zero]
  · intro hw; exact absurd (Finset.mem_univ w) hw

end Regularised

section AbsorberStability

variable {V : Type} [Fintype V] [DecidableEq V]

lemma card_nbrs_eq_finsetDeg {R : Finset (Finset V)} (hR : ∀ e ∈ R, e.card = 2) (v : V) :
    (nbrs R v).card = finsetDeg R v := by
  unfold nbrs finsetDeg
  refine Finset.card_bij (fun u _ => ({v, u} : Finset V)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.2.2, Finset.mem_insert_self v {u}⟩
  · intro u1 hu1 u2 hu2 heq
    dsimp only at heq
    rw [Finset.mem_filter] at hu1 hu2
    have hmem : u1 ∈ ({v, u2} : Finset V) := by
      rw [← heq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u1)
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact absurd h1 hu1.2.1
    · exact Finset.mem_singleton.mp h2
  · intro e he
    rw [Finset.mem_filter] at he
    have hc2 : e.card = 2 := hR e he.1
    have hc1 : (e.erase v).card = 1 := by
      rw [Finset.card_erase_of_mem he.2, hc2]
    rcases Finset.card_eq_one.mp hc1 with ⟨u, hu⟩
    have huv : u ≠ v := by
      have hmem : u ∈ e.erase v := hu ▸ Finset.mem_singleton_self u
      exact (Finset.mem_erase.mp hmem).1
    have heeq : ({v, u} : Finset V) = e := by
      rw [← Finset.insert_erase he.2, hu]
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv, heeq.symm ▸ he.1⟩, heeq⟩

lemma nbrs_sdiff_subset {R R' : Finset (Finset V)} (v : V) :
    nbrs R v \ nbrs R' v ⊆ nbrs (R \ R') v := by
  intro u hu
  rw [Finset.mem_sdiff, nbrs, nbrs, Finset.mem_filter, Finset.mem_filter] at hu
  rw [nbrs, Finset.mem_filter]
  refine ⟨Finset.mem_univ u, hu.1.2.1, Finset.mem_sdiff.mpr ⟨hu.1.2.2, ?_⟩⟩
  intro hmem
  exact hu.2 ⟨Finset.mem_univ u, hu.1.2.1, hmem⟩

lemma nbrs_mono {R' R : Finset (Finset V)} (hsub : R' ⊆ R) (v : V) :
    nbrs R' v ⊆ nbrs R v := by
  intro u hu
  rw [nbrs, Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, hu.2.1, hsub hu.2.2⟩

lemma isAbsorber_sdiff_of_deg_le {ρ γ γ' ξ ε : ℝ} {H : Multiset (Finset V)}
    {Fam : Finset (Finset V)} {R R' : Finset (Finset V)}
    (habs : IsAbsorber ρ γ ξ ε H Fam R) (hsub : R' ⊆ R)
    {Δ : ℝ} (hΔ : ∀ v : V, (finsetDeg (R \ R') v : ℝ) ≤ Δ)
    (hγ' : γ * (Fintype.card V : ℝ) + Δ ≤ γ' * (Fintype.card V : ℝ)) :
    IsAbsorber ρ γ' ξ ε H Fam R' := by
  rcases habs with ⟨hRG', htyp, hup⟩
  have hR_card2 : ∀ e ∈ R, e.card = 2 := by
    intro e he
    have := hRG' he
    unfold incidentSubgraph multiGraphPart at this
    exact (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp this).1)).2
  have hdiff_card2 : ∀ e ∈ R \ R', e.card = 2 := fun e he => hR_card2 e (Finset.mem_sdiff.mp he).1
  refine ⟨Finset.Subset.trans hsub hRG', ?_, ?_⟩
  · intro X hX v
    rcases htyp X hX v with ⟨h1, h2⟩
    have hnbr_sub : nbrs R' v ⊆ nbrs R v := nbrs_mono hsub v
    have hdiff_le : ((nbrs R v \ nbrs R' v).card : ℝ) ≤ Δ := by
      have hle1 : (nbrs R v \ nbrs R' v).card ≤ (nbrs (R \ R') v).card :=
        Finset.card_le_card (nbrs_sdiff_subset v)
      rw [card_nbrs_eq_finsetDeg hdiff_card2 v] at hle1
      exact le_trans (by exact_mod_cast hle1) (hΔ v)
    constructor
    · have hsub1 : nbrs R' v ∩ X ⊆ nbrs R v ∩ X := Finset.inter_subset_inter_right hnbr_sub
      have hsd1 : (nbrs R v ∩ X) \ (nbrs R' v ∩ X) ⊆ nbrs R v \ nbrs R' v := by
        intro u hu
        rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_inter] at hu
        exact Finset.mem_sdiff.mpr ⟨hu.1.1, fun h => hu.2 ⟨h, hu.1.2⟩⟩
      have hcard_eq : (nbrs R v ∩ X).card = (nbrs R' v ∩ X).card + ((nbrs R v ∩ X) \ (nbrs R' v ∩ X)).card := by
        have := Finset.card_le_card hsub1
        rw [Finset.card_sdiff hsub1]; omega
      have hdiff1 : ((nbrs R v ∩ X).card : ℝ) - ((nbrs R' v ∩ X).card : ℝ) ≤ Δ := by
        have hle : ((nbrs R v ∩ X) \ (nbrs R' v ∩ X)).card ≤ (nbrs R v \ nbrs R' v).card :=
          Finset.card_le_card hsd1
        have hleR : (((nbrs R v ∩ X) \ (nbrs R' v ∩ X)).card : ℝ) ≤ Δ :=
          le_trans (by exact_mod_cast hle) hdiff_le
        have hcast : ((nbrs R v ∩ X).card : ℝ) = ((nbrs R' v ∩ X).card : ℝ) + (((nbrs R v ∩ X) \ (nbrs R' v ∩ X)).card : ℝ) := by
          exact_mod_cast hcard_eq
        linarith
      have hnonneg : ((nbrs R' v ∩ X).card : ℝ) ≤ ((nbrs R v ∩ X).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub1
      rw [abs_le] at h1 ⊢
      constructor <;> linarith
    · have hsub2 : nbrs R' v \ X ⊆ nbrs R v \ X := Finset.sdiff_subset_sdiff hnbr_sub (Finset.Subset.refl _)
      have hsd2 : (nbrs R v \ X) \ (nbrs R' v \ X) ⊆ nbrs R v \ nbrs R' v := by
        intro u hu
        rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff] at hu
        exact Finset.mem_sdiff.mpr ⟨hu.1.1, fun h => hu.2 ⟨h, hu.1.2⟩⟩
      have hcard_eq : (nbrs R v \ X).card = (nbrs R' v \ X).card + ((nbrs R v \ X) \ (nbrs R' v \ X)).card := by
        have := Finset.card_le_card hsub2
        rw [Finset.card_sdiff hsub2]; omega
      have hdiff2 : ((nbrs R v \ X).card : ℝ) - ((nbrs R' v \ X).card : ℝ) ≤ Δ := by
        have hle : ((nbrs R v \ X) \ (nbrs R' v \ X)).card ≤ (nbrs R v \ nbrs R' v).card :=
          Finset.card_le_card hsd2
        have hleR : (((nbrs R v \ X) \ (nbrs R' v \ X)).card : ℝ) ≤ Δ :=
          le_trans (by exact_mod_cast hle) hdiff_le
        have hcast : ((nbrs R v \ X).card : ℝ) = ((nbrs R' v \ X).card : ℝ) + (((nbrs R v \ X) \ (nbrs R' v \ X)).card : ℝ) := by
          exact_mod_cast hcard_eq
        linarith
      have hnonneg : ((nbrs R' v \ X).card : ℝ) ≤ ((nbrs R v \ X).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub2
      rw [abs_le] at h2 ⊢
      constructor <;> linarith
  · intro S T hdisj hS hT
    have hle : (crossEdges (incidentSubgraph (multiGraphPart H) (highDegVerts (multiGraphPart H) ε (Fintype.card V))) S T ∩ R').card ≤
        (crossEdges (incidentSubgraph (multiGraphPart H) (highDegVerts (multiGraphPart H) ε (Fintype.card V))) S T ∩ R).card :=
      Finset.card_le_card (Finset.inter_subset_inter_left hsub)
    exact le_trans (by exact_mod_cast hle) (hup S T hdisj hS hT)

lemma isAbsorber_mono_fam {ρ γ ξ ε : ℝ} {H : Multiset (Finset V)}
    {Fam Fam' : Finset (Finset V)} {R : Finset (Finset V)}
    (habs : IsAbsorber ρ γ ξ ε H Fam R) (hsub : Fam' ⊆ Fam) :
    IsAbsorber ρ γ ξ ε H Fam' R :=
  ⟨habs.1, fun X hX v => habs.2.1 X (hsub hX) v, habs.2.2⟩

lemma isAbsorber_of_eq_graphPart {ρ γ ξ ε : ℝ} {H1 H2 : Multiset (Finset V)}
    {Fam : Finset (Finset V)} {R : Finset (Finset V)}
    (heq : multiGraphPart H1 = multiGraphPart H2)
    (habs : IsAbsorber ρ γ ξ ε H1 Fam R) :
    IsAbsorber ρ γ ξ ε H2 Fam R := by
  unfold IsAbsorber at habs ⊢
  rw [← heq]
  exact habs

end AbsorberStability

section LowerRegularity

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma card_crossEdges_le_sum_deg {E : Finset (Finset V)}
    (S T : Finset V) :
    (crossEdges E S T).card ≤ ∑ v ∈ S, finsetDeg E v := by
  have hsub : crossEdges E S T ⊆ S.biUnion (fun v => E.filter (fun e => v ∈ e)) := by
    intro e he
    rw [crossEdges, Finset.mem_filter] at he
    rcases he.2.1 with ⟨v, hv⟩
    rw [Finset.mem_inter] at hv
    exact Finset.mem_biUnion.mpr ⟨v, hv.2, Finset.mem_filter.mpr ⟨he.1, hv.1⟩⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le

lemma card_crossEdges_G'_ge {H : Finset (Finset V)} {ε : ℝ} {n : ℕ}
    (hcard : Fintype.card V = n)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : A ⊆ highDegVerts (graphPart H) ε n) :
    ((A.card : ℝ) * ((B.card : ℝ) - ε * (n : ℝ))) ≤
      ((crossEdges (incidentSubgraph (graphPart H) (highDegVerts (graphPart H) ε n)) A B).card : ℝ) := by
  let G := graphPart H
  let U := highDegVerts G ε n
  let G' := incidentSubgraph G U
  have hinj : (A.sigma (fun a => B ∩ nbrs G a)).card ≤ (crossEdges G' A B).card := by
    refine Finset.card_le_card_of_injOn (fun p => ({p.1, p.2} : Finset V)) ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_inter, nbrs, Finset.mem_filter] at hp
      dsimp only
      rw [crossEdges, Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨hp.2.2.2.2, ⟨p.1, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hA hp.1⟩⟩⟩,
        ⟨p.1, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hp.1⟩⟩,
        ⟨p.2, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hp.2.1⟩⟩⟩
    · intro p1 hp1 p2 hp2 heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_inter] at hp1 hp2
      have h1 : p1.1 ∈ ({p2.1, p2.2} : Finset V) := by rw [← heq]; exact Finset.mem_insert_self _ _
      have ha : p1.1 = p2.1 := by
        rcases Finset.mem_insert.mp h1 with h | h
        · exact h
        · rw [Finset.mem_singleton.mp h] at hp1
          exact absurd hp1.1 (Finset.disjoint_right.mp hdisj hp2.2.1)
      have h2 : p1.2 ∈ ({p2.1, p2.2} : Finset V) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hb : p1.2 = p2.2 := by
        rcases Finset.mem_insert.mp h2 with h | h
        · rw [h] at hp1
          exact absurd hp2.1 (Finset.disjoint_right.mp hdisj hp1.2.1)
        · exact Finset.mem_singleton.mp h
      exact Sigma.ext ha (heq_of_eq hb)
  have hG_card2 : ∀ e ∈ G, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  have hsum : (A.sigma (fun a => B ∩ nbrs G a)).card = ∑ a ∈ A, (B ∩ nbrs G a).card :=
    Finset.card_sigma _ _
  have hbound : ∀ a ∈ A, (B.card : ℝ) - ε * (n : ℝ) ≤ ((B ∩ nbrs G a).card : ℝ) := by
    intro a ha
    have haU : (1 - ε) * (n : ℝ) ≤ (finsetDeg G a : ℝ) := (Finset.mem_filter.mp (hA ha)).2
    have hnbr : (nbrs G a).card = finsetDeg G a := card_nbrs_eq_finsetDeg hG_card2 a
    have hunion : (B ∪ nbrs G a).card ≤ n := by
      rw [← hcard]; exact Finset.card_le_univ _
    have hadd := Finset.card_union_add_card_inter B (nbrs G a)
    have hcast : (B.card : ℝ) + ((nbrs G a).card : ℝ) ≤ (n : ℝ) + ((B ∩ nbrs G a).card : ℝ) := by
      have : B.card + (nbrs G a).card ≤ n + (B ∩ nbrs G a).card := by omega
      exact_mod_cast this
    rw [hnbr] at hcast
    linarith
  calc (A.card : ℝ) * ((B.card : ℝ) - ε * (n : ℝ))
      = ∑ _a ∈ A, ((B.card : ℝ) - ε * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ A, ((B ∩ nbrs G a).card : ℝ) := Finset.sum_le_sum hbound
    _ = ((∑ a ∈ A, (B ∩ nbrs G a).card : ℕ) : ℝ) := by rw [Nat.cast_sum]
    _ = ((A.sigma (fun a => B ∩ nbrs G a)).card : ℝ) := by rw [hsum]
    _ ≤ ((crossEdges G' A B).card : ℝ) := by exact_mod_cast hinj

lemma isLowerRegular_Rfinal {H : Finset (Finset V)} {ρ ε ξ Δ : ℝ} {n : ℕ}
    (hcard : Fintype.card V = n) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hρ : 0 < ρ) (hε : 0 < ε) (hε_small : 21 * ε ^ ((2 : ℝ) / 3) ≤ 1)
    (hξ_le : ξ ≤ ε ^ ((1 : ℝ) / 3))
    (hρ_gap : (ρ / 2) * (1 - 21 * ε ^ ((2 : ℝ) / 3)) - ξ - Δ / (ε ^ ((1 : ℝ) / 3) * (n : ℝ)) ≥
      ρ / 4 - ε ^ ((1 : ℝ) / 3))
    {Rabs Rfinal : Finset (Finset V)}
    (hlow : IsLowerRegularIn (ρ / 2) ξ (incidentSubgraph (graphPart H) (highDegVerts (graphPart H) ε n)) Rabs)
    (hΔ : ∀ v : V, (finsetDeg (Rabs \ Rfinal) v : ℝ) ≤ Δ)
    (hU_large : (1 - 10 * ε) * (n : ℝ) ≤ ((highDegVerts (graphPart H) ε n).card : ℝ)) :
    IsLowerRegular (ρ / 4) (ε ^ ((1 : ℝ) / 3)) Rfinal := by
  let G := graphPart H
  let U := highDegVerts G ε n
  let G' := incidentSubgraph G U
  set η : ℝ := ε ^ ((1 : ℝ) / 3)
  set η2 : ℝ := ε ^ ((2 : ℝ) / 3)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hε _
  have hη2_pos : 0 < η2 := Real.rpow_pos_of_pos hε _
  have hε_eq : ε = η2 * η := by
    change ε = ε ^ ((2 : ℝ) / 3) * ε ^ ((1 : ℝ) / 3)
    rw [← Real.rpow_add hε]
    norm_num
  intro S T hdisj hS hT
  rw [hcard] at hS hT
  let A := S ∩ U
  let B := T ∩ U
  have hVU_le : ((Finset.univ \ U).card : ℝ) ≤ 10 * ε * (n : ℝ) := by
    have hadd : U.card + (Finset.univ \ U).card = n := by
      rw [Finset.card_sdiff (Finset.subset_univ U), Finset.card_univ, hcard]
      have : U.card ≤ n := by rw [← hcard]; exact Finset.card_le_univ U
      omega
    have hcast : (U.card : ℝ) + ((Finset.univ \ U).card : ℝ) = (n : ℝ) := by exact_mod_cast hadd
    linarith
  have hSA_le : ((S \ U).card : ℝ) ≤ 10 * ε * (n : ℝ) := by
    have hsub : S \ U ⊆ Finset.univ \ U := Finset.sdiff_subset_sdiff (Finset.subset_univ S) (Finset.Subset.refl _)
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hVU_le
  have hTB_le : ((T \ U).card : ℝ) ≤ 10 * ε * (n : ℝ) := by
    have hsub : T \ U ⊆ Finset.univ \ U := Finset.sdiff_subset_sdiff (Finset.subset_univ T) (Finset.Subset.refl _)
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hVU_le
  have hA_card : (S.card : ℝ) - 10 * ε * (n : ℝ) ≤ (A.card : ℝ) := by
    have h := Finset.card_sdiff_add_card_inter S U
    have hcast : ((S \ U).card : ℝ) + (A.card : ℝ) = (S.card : ℝ) := by exact_mod_cast h
    linarith
  have hB_card : (T.card : ℝ) - 10 * ε * (n : ℝ) ≤ (B.card : ℝ) := by
    have h := Finset.card_sdiff_add_card_inter T U
    have hcast : ((T \ U).card : ℝ) + (B.card : ℝ) = (T.card : ℝ) := by exact_mod_cast h
    linarith
  have hA_ratio : (1 - 10 * η2) * (S.card : ℝ) ≤ (A.card : ℝ) := by
    have h1 : 10 * ε * (n : ℝ) = 10 * η2 * (η * (n : ℝ)) := by rw [hε_eq]; ring
    have h2 : 10 * η2 * (η * (n : ℝ)) ≤ 10 * η2 * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    linarith
  have hB_ratio : (1 - 11 * η2) * (T.card : ℝ) ≤ (B.card : ℝ) - ε * (n : ℝ) := by
    have h1 : 11 * ε * (n : ℝ) = 11 * η2 * (η * (n : ℝ)) := by rw [hε_eq]; ring
    have h2 : 11 * η2 * (η * (n : ℝ)) ≤ 11 * η2 * (T.card : ℝ) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    linarith
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (mul_pos hη_pos hn_pos) hS
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le (mul_pos hη_pos hn_pos) hT
  have hdisjAB : Disjoint A B := Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj
  have hG'_AB : (A.card : ℝ) * ((B.card : ℝ) - ε * (n : ℝ)) ≤ ((crossEdges G' A B).card : ℝ) :=
    card_crossEdges_G'_ge hcard hdisjAB Finset.inter_subset_right
  have hG'_sub : crossEdges G' A B ⊆ crossEdges G' S T := by
    intro e he
    rw [crossEdges, Finset.mem_filter] at he ⊢
    exact ⟨he.1, he.2.1.mono (Finset.inter_subset_inter_left Finset.inter_subset_left),
      he.2.2.mono (Finset.inter_subset_inter_left Finset.inter_subset_left)⟩
  have hG'_ST : (1 - 21 * η2) * (S.card : ℝ) * (T.card : ℝ) ≤ ((crossEdges G' S T).card : ℝ) := by
    have h1 : 0 ≤ (1 - 10 * η2) * (S.card : ℝ) := mul_nonneg (by linarith) hS_pos.le
    have h2 : 0 ≤ (1 - 11 * η2) * (T.card : ℝ) := mul_nonneg (by linarith) hT_pos.le
    have hprod : (1 - 10 * η2) * (S.card : ℝ) * ((1 - 11 * η2) * (T.card : ℝ)) ≤
        (A.card : ℝ) * ((B.card : ℝ) - ε * (n : ℝ)) :=
      mul_le_mul hA_ratio hB_ratio h2 (le_trans h1 hA_ratio)
    have hprod2 : (1 - 21 * η2) * (S.card : ℝ) * (T.card : ℝ) ≤
        (1 - 10 * η2) * (S.card : ℝ) * ((1 - 11 * η2) * (T.card : ℝ)) := by
      have hfactor : 1 - 21 * η2 ≤ (1 - 10 * η2) * (1 - 11 * η2) := by
        nlinarith only [sq_nonneg η2]
      have hST_nn : 0 ≤ (S.card : ℝ) * (T.card : ℝ) := mul_nonneg hS_pos.le hT_pos.le
      calc (1 - 21 * η2) * (S.card : ℝ) * (T.card : ℝ)
          = (1 - 21 * η2) * ((S.card : ℝ) * (T.card : ℝ)) := by ring
        _ ≤ ((1 - 10 * η2) * (1 - 11 * η2)) * ((S.card : ℝ) * (T.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hfactor hST_nn
        _ = (1 - 10 * η2) * (S.card : ℝ) * ((1 - 11 * η2) * (T.card : ℝ)) := by ring
    exact le_trans (le_trans hprod2 hprod) (le_trans hG'_AB (by exact_mod_cast Finset.card_le_card hG'_sub))
  have hS_ξ : ξ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) := by
    rw [hcard]; exact le_trans (mul_le_mul_of_nonneg_right hξ_le hn_pos.le) hS
  have hT_ξ : ξ * (Fintype.card V : ℝ) ≤ (T.card : ℝ) := by
    rw [hcard]; exact le_trans (mul_le_mul_of_nonneg_right hξ_le hn_pos.le) hT
  have hRabs_ST : (ρ / 2) * ((crossEdges G' S T).card : ℝ) - ξ * (S.card : ℝ) * (T.card : ℝ) ≤
      ((crossEdges G' S T ∩ Rabs).card : ℝ) :=
    hlow S T hdisj hS_ξ hT_ξ
  have hcover : crossEdges G' S T ∩ Rabs ⊆ crossEdges Rfinal S T ∪ crossEdges (Rabs \ Rfinal) S T := by
    intro e he
    rw [Finset.mem_inter, crossEdges, Finset.mem_filter] at he
    by_cases hrf : e ∈ Rfinal
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrf, he.1.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he.2, hrf⟩, he.1.2⟩)
  have hdiff_bound : ((crossEdges (Rabs \ Rfinal) S T).card : ℝ) ≤
      (Δ / (η * (n : ℝ))) * (S.card : ℝ) * (T.card : ℝ) := by
    have h1 : (crossEdges (Rabs \ Rfinal) S T).card ≤ ∑ v ∈ S, finsetDeg (Rabs \ Rfinal) v :=
      card_crossEdges_le_sum_deg S T
    have h2 : ((crossEdges (Rabs \ Rfinal) S T).card : ℝ) ≤ (S.card : ℝ) * Δ := by
      calc ((crossEdges (Rabs \ Rfinal) S T).card : ℝ)
          ≤ ∑ v ∈ S, (finsetDeg (Rabs \ Rfinal) v : ℝ) := by exact_mod_cast h1
        _ ≤ ∑ _v ∈ S, Δ := Finset.sum_le_sum (fun v _ => hΔ v)
        _ = (S.card : ℝ) * Δ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hηn_pos : 0 < η * (n : ℝ) := mul_pos hη_pos hn_pos
    have h3 : (S.card : ℝ) * Δ = (Δ / (η * (n : ℝ))) * (S.card : ℝ) * (η * (n : ℝ)) := by
      field_simp [hηn_pos.ne']; ring
    have hΔ_nonneg : 0 ≤ Δ := by
      obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by
        have : (0 : ℝ) < (Fintype.card V : ℝ) := by rw [hcard]; exact hn_pos
        exact_mod_cast this)
      exact le_trans (Nat.cast_nonneg _) (hΔ v)
    have h4 : (Δ / (η * (n : ℝ))) * (S.card : ℝ) * (η * (n : ℝ)) ≤
        (Δ / (η * (n : ℝ))) * (S.card : ℝ) * (T.card : ℝ) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    linarith
  have hcard_union : ((crossEdges G' S T ∩ Rabs).card : ℝ) ≤
      ((crossEdges Rfinal S T).card : ℝ) + ((crossEdges (Rabs \ Rfinal) S T).card : ℝ) := by
    have h1 := le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)
    exact_mod_cast h1
  have hST_nn : 0 ≤ (S.card : ℝ) * (T.card : ℝ) := mul_nonneg hS_pos.le hT_pos.le
  have hstep1 : ((ρ / 2) * (1 - 21 * η2) - ξ) * ((S.card : ℝ) * (T.card : ℝ)) ≤
      ((crossEdges G' S T ∩ Rabs).card : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hG'_ST (show 0 ≤ ρ / 2 by linarith)
    linarith
  have hstep2 : ((ρ / 4) - η) * ((S.card : ℝ) * (T.card : ℝ)) ≤
      ((ρ / 2) * (1 - 21 * η2) - ξ - Δ / (η * (n : ℝ))) * ((S.card : ℝ) * (T.card : ℝ)) :=
    mul_le_mul_of_nonneg_right hρ_gap hST_nn
  linarith

end LowerRegularity

section Coverage

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma perfectCoverage_imp_nearly {ι : Type} [Fintype ι]
    {U S : Finset V} {N : ι → Finset (Finset V)}
    (hp : PerfectCoverage U N) : NearlyPerfectCoverage U S N := by
  constructor
  · intro u hu
    have hempty : Finset.univ.filter (fun i => u ∉ vertsOf (N i)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _; push_neg; exact hp i hu
    simp [hempty]
  · intro i
    have hempty : U \ vertsOf (N i) = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (hp i)
    simp [hempty]

omit [Fintype V] in
lemma nearlyPerfectCoverage_sum {ι1 ι2 : Type} [Fintype ι1] [Fintype ι2]
    {U S1 S2 : Finset V}
    {N1 : ι1 → Finset (Finset V)} {N2 : ι2 → Finset (Finset V)}
    (h1 : NearlyPerfectCoverage U S1 N1)
    (h2 : NearlyPerfectCoverage U S2 N2)
    (hS2_sub : S2 ⊆ S1)
    (hS2_cov : ∀ u ∈ S2, ∀ i : ι1, u ∈ vertsOf (N1 i)) :
    NearlyPerfectCoverage U S1 (Sum.elim N1 N2) := by
  constructor
  · intro u hu
    have hcard_eq : (Finset.univ.filter (fun x : ι1 ⊕ ι2 => u ∉ vertsOf (Sum.elim N1 N2 x))).card =
        (Finset.univ.filter (fun i : ι1 => u ∉ vertsOf (N1 i))).card +
        (Finset.univ.filter (fun j : ι2 => u ∉ vertsOf (N2 j))).card := by
      simp only [Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [hcard_eq]
    by_cases huS2 : u ∈ S2
    · have hzero : (Finset.univ.filter (fun i : ι1 => u ∉ vertsOf (N1 i))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; push_neg; exact hS2_cov u huS2 i
      rw [hzero, zero_add]
      exact h2.1 u hu
    · have hzero : (Finset.univ.filter (fun j : ι2 => u ∉ vertsOf (N2 j))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; push_neg
        by_contra hnot
        have : u ∈ U \ vertsOf (N2 j) := Finset.mem_sdiff.mpr ⟨hu, hnot⟩
        exact huS2 ((h2.2 j).2 this)
      rw [hzero, add_zero]
      exact h1.1 u hu
  · intro x
    cases x with
    | inl i => exact h1.2 i
    | inr j => exact ⟨(h2.2 j).1, Finset.Subset.trans (h2.2 j).2 hS2_sub⟩

omit [Fintype V] in
lemma perfectCoverage_sum {ι1 ι2 : Type} [Fintype ι1] [Fintype ι2]
    {U : Finset V} {N1 : ι1 → Finset (Finset V)} {N2 : ι2 → Finset (Finset V)}
    (h1 : PerfectCoverage U N1) (h2 : PerfectCoverage U N2) :
    PerfectCoverage U (Sum.elim N1 N2) := by
  intro x
  cases x with
  | inl i => exact h1 i
  | inr j => exact h2 j

end Coverage

end ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Helpers
