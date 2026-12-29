import Mathlib
import ErdosFaberLovasz.Specs.Cor65Aux

/-!
# Corollary 6.5 Auxiliary: Line-Graph Degree Bound

Proves `ErdosFaberLovasz.Specs.Cor65Aux.LineGraphDegreeBound`:
for a linear hypergraph `H` on `n` vertices where every edge has size in `[r, (1 + α) r]`
(`r ≥ 2`, `α > 0`, `r ≤ n`), every vertex `e` of the line graph `L(H)` has degree at most
`(1 + α) r (n - r) / (r - 1)`.
-/

namespace ErdosFaberLovasz.Impl.Thm61.Cor65Degree

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Cor65Aux

/-- Line-graph degree bound for nearly uniform linear hypergraphs (used in Corollary 6.5). -/
theorem lineGraph_degree_bound : LineGraphDegreeBound := by
  intro α n r hα hr hrn V _ _ hcard H hlin hsz e
  classical
  have hr_le_card : ∀ f ∈ H, r ≤ f.card := fun f hf => by
    exact_mod_cast (hsz f hf).1
  let Fv : V → Finset (Finset V) := fun v => (H.erase e.1).filter (fun f => v ∈ f)
  have hdeg_le_sum : lineGraphDegree H e ≤ ∑ v ∈ e.1, (Fv v).card := by
    have hdeg_eq : lineGraphDegree H e = ((hyperLineGraph H).neighborFinset e).card := by
      unfold lineGraphDegree
      rw [SimpleGraph.degree]
    rw [hdeg_eq]
    have hinj : Set.InjOn (Subtype.val : {f // f ∈ H} → Finset V)
        ((hyperLineGraph H).neighborFinset e) := fun _ _ _ _ h => Subtype.ext h
    have hmaps : ∀ f ∈ (hyperLineGraph H).neighborFinset e,
        f.1 ∈ e.1.biUnion Fv := by
      intro f hf
      have hadj : (hyperLineGraph H).Adj e f := (SimpleGraph.mem_neighborFinset _ _ _).mp hf
      have hne : f.1 ≠ e.1 := fun heq => hadj.1 (Subtype.ext heq.symm)
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hadj.2
      obtain ⟨hve, hvf⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_biUnion.mpr
        ⟨v, hve, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, f.2⟩, hvf⟩⟩
    calc
      ((hyperLineGraph H).neighborFinset e).card
          ≤ (e.1.biUnion Fv).card := Finset.card_le_card_of_injOn Subtype.val hmaps hinj
      _ ≤ ∑ v ∈ e.1, (Fv v).card := Finset.card_biUnion_le
  have hFv_bound : ∀ v ∈ e.1, (r - 1) * (Fv v).card ≤ n - r := by
    intro v hve
    have hdisj : Set.PairwiseDisjoint (Fv v : Set (Finset V)) (fun f => f.erase v) := by
      intro f₁ hf₁ f₂ hf₂ hne
      change Disjoint (f₁.erase v) (f₂.erase v)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have hf₁' := Finset.mem_filter.mp hf₁
      have hf₂' := Finset.mem_filter.mp hf₂
      have hpair_sub : ({v, w} : Finset V) ⊆ f₁ ∩ f₂ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hf₁'.2, hf₂'.2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hw₁).2, (Finset.mem_erase.mp hw₂).2⟩
      have hvw : v ≠ w := (Finset.mem_erase.mp hw₁).1.symm
      have h2 : 2 ≤ (f₁ ∩ f₂).card := by
        calc 2 = ({v, w} : Finset V).card := (Finset.card_pair hvw).symm
        _ ≤ (f₁ ∩ f₂).card := Finset.card_le_card hpair_sub
      have h1 : (f₁ ∩ f₂).card ≤ 1 :=
        hlin (Finset.mem_erase.mp hf₁'.1).2 (Finset.mem_erase.mp hf₂'.1).2 hne
      omega
    have hsub : (Fv v).biUnion (fun f => f.erase v) ⊆ Finset.univ \ e.1 := by
      intro w hw
      obtain ⟨f, hf, hwf⟩ := Finset.mem_biUnion.mp hw
      have hf' := Finset.mem_filter.mp hf
      have hf_erase := Finset.mem_erase.mp hf'.1
      have hwf' := Finset.mem_erase.mp hwf
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
      intro hwe
      have hpair_sub : ({v, w} : Finset V) ⊆ e.1 ∩ f := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hve, hf'.2⟩
        · exact Finset.mem_inter.mpr ⟨hwe, hwf'.2⟩
      have h2 : 2 ≤ (e.1 ∩ f).card := by
        calc 2 = ({v, w} : Finset V).card := (Finset.card_pair hwf'.1.symm).symm
        _ ≤ (e.1 ∩ f).card := Finset.card_le_card hpair_sub
      have h1 : (e.1 ∩ f).card ≤ 1 := hlin e.2 hf_erase.2 hf_erase.1.symm
      omega
    have hsum_le : (r - 1) * (Fv v).card ≤ ∑ f ∈ Fv v, (f.erase v).card := by
      calc
        (r - 1) * (Fv v).card = ∑ _f ∈ Fv v, (r - 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ f ∈ Fv v, (f.erase v).card := by
          refine Finset.sum_le_sum fun f hf => ?_
          have hf' := Finset.mem_filter.mp hf
          have hfr : r ≤ f.card := hr_le_card f (Finset.mem_erase.mp hf'.1).2
          rw [Finset.card_erase_of_mem hf'.2]
          exact Nat.sub_le_sub_right hfr 1
    have hcard_sdiff : (Finset.univ \ e.1).card ≤ n - r := by
      rw [Finset.card_sdiff (Finset.subset_univ e.1), Finset.card_univ, hcard]
      exact Nat.sub_le_sub_left (hr_le_card e.1 e.2) n
    calc
      (r - 1) * (Fv v).card
          ≤ ∑ f ∈ Fv v, (f.erase v).card := hsum_le
      _ = ((Fv v).biUnion (fun f => f.erase v)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ \ e.1).card := Finset.card_le_card hsub
      _ ≤ n - r := hcard_sdiff
  have hmul_nat : (r - 1) * lineGraphDegree H e ≤ e.1.card * (n - r) := by
    calc
      (r - 1) * lineGraphDegree H e
          ≤ (r - 1) * ∑ v ∈ e.1, (Fv v).card := Nat.mul_le_mul_left _ hdeg_le_sum
      _ = ∑ v ∈ e.1, (r - 1) * (Fv v).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _v ∈ e.1, (n - r) := Finset.sum_le_sum hFv_bound
      _ = e.1.card * (n - r) := by rw [Finset.sum_const, smul_eq_mul]
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hmul_real : ((r : ℝ) - 1) * (lineGraphDegree H e : ℝ) ≤
      (e.1.card : ℝ) * ((n : ℝ) - (r : ℝ)) := by
    have h1 : (((r - 1) * lineGraphDegree H e : ℕ) : ℝ) ≤ ((e.1.card * (n - r) : ℕ) : ℝ) := by
      exact_mod_cast hmul_nat
    push_cast [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub hrn] at h1
    exact h1
  have hnr_nonneg : (0 : ℝ) ≤ (n : ℝ) - (r : ℝ) := by
    have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
    linarith
  have hstep : ((r : ℝ) - 1) * (lineGraphDegree H e : ℝ) ≤
      (1 + α) * (r : ℝ) * ((n : ℝ) - (r : ℝ)) :=
    hmul_real.trans (mul_le_mul_of_nonneg_right (hsz e.1 e.2).2 hnr_nonneg)
  rw [le_div_iff₀ hr1_pos]
  linarith

end ErdosFaberLovasz.Impl.Thm61.Cor65Degree
