import Mathlib
import ErdosFaberLovasz.Specs.Thm61Tools

/-!
# Proposition 6.3: Double-counting bounds for neighbour size classes

This file proves `ErdosFaberLovasz.Specs.Thm61Tools.Prop63Statement`
(Proposition 6.3 of Kang--Kelly--Kühn--Methuku--Osthus, arXiv:2101.04698).
-/

namespace ErdosFaberLovasz.Impl.Thm61.Prop63

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Thm61Tools
open scoped BigOperators

private lemma double_counting_bound
    {V : Type} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    {e : Finset V} (he : e ∈ H)
    {F : Finset (Finset V)} (hF : F ⊆ edgeNB H e) :
    ∑ f ∈ F, ((f.card : ℝ) - 1) ≤ (e.card : ℝ) * (Fintype.card V : ℝ) := by
  let pairs : Finset V → Finset (V × V) := fun f => (e ∩ f) ×ˢ (f \ e)
  have hmem : ∀ f ∈ F, f ∈ H ∧ f ≠ e ∧ (e ∩ f) ≠ ∅ := by
    intro f hf
    have hnb := hF hf
    simp only [edgeNB, Finset.mem_filter] at hnb
    exact ⟨hnb.1, hnb.2.1, hnb.2.2⟩
  have hinter_card : ∀ f ∈ F, (e ∩ f).card = 1 := by
    intro f hf
    rcases hmem f hf with ⟨hfH, hne, hne_empty⟩
    have hle : (e ∩ f).card ≤ 1 := hlin he hfH hne.symm
    have hpos : 0 < (e ∩ f).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne_empty)
    omega
  have hpair_card : ∀ f ∈ F, (pairs f).card = f.card - 1 := by
    intro f hf
    have h1 : (e ∩ f).card = 1 := hinter_card f hf
    have h2 : (f \ e).card + (f ∩ e).card = f.card := Finset.card_sdiff_add_card_inter f e
    have hcomm : (f ∩ e).card = 1 := by
      rw [Finset.inter_comm]
      exact h1
    simp only [pairs, Finset.card_product, h1, one_mul]
    omega
  have hdisj : Set.PairwiseDisjoint (F : Set (Finset V)) pairs := by
    intro f1 hf1 f2 hf2 hne
    change Disjoint (pairs f1) (pairs f2)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [pairs, Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff] at hp1 hp2
    have hvw : p.1 ≠ p.2 := fun h => hp1.2.2 (h ▸ hp1.1.1)
    have hsub : ({p.1, p.2} : Finset V) ⊆ f1 ∩ f2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hp1.1.2, hp2.1.2⟩
      · exact Finset.mem_inter.mpr ⟨hp1.2.1, hp2.2.1⟩
    have hcard2 : 2 ≤ (f1 ∩ f2).card := by
      calc 2 = ({p.1, p.2} : Finset V).card := (Finset.card_pair hvw).symm
        _ ≤ (f1 ∩ f2).card := Finset.card_le_card hsub
    have hle1 : (f1 ∩ f2).card ≤ 1 := hlin (hmem f1 hf1).1 (hmem f2 hf2).1 hne
    omega
  have hsub_univ : F.biUnion pairs ⊆ e ×ˢ (Finset.univ : Finset V) := by
    intro p hp
    simp only [Finset.mem_biUnion] at hp
    rcases hp with ⟨f, _, hpf⟩
    simp only [pairs, Finset.mem_product, Finset.mem_inter] at hpf
    exact Finset.mem_product.mpr ⟨hpf.1.1, Finset.mem_univ p.2⟩
  have hnat : ∑ f ∈ F, (f.card - 1) ≤ e.card * Fintype.card V := by
    calc ∑ f ∈ F, (f.card - 1)
        = ∑ f ∈ F, (pairs f).card := Finset.sum_congr rfl (fun f hf => (hpair_card f hf).symm)
      _ = (F.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (e ×ˢ (Finset.univ : Finset V)).card := Finset.card_le_card hsub_univ
      _ = e.card * Fintype.card V := by simp [Finset.card_product]
  have hge1 : ∀ f ∈ F, 1 ≤ f.card := by
    intro f hf
    have h1 := hinter_card f hf
    have hle : (e ∩ f).card ≤ f.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hcast : ∑ f ∈ F, ((f.card : ℝ) - 1) = ((∑ f ∈ F, (f.card - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro f hf
    rw [Nat.cast_sub (hge1 f hf), Nat.cast_one]
  rw [hcast]
  exact_mod_cast hnat

theorem prop63 : Prop63Statement := by
  intro α1 α2 τ hα1 hα2 hτ V _ _ H hlin _ e he F1 F2 hF1_nb hF1_sz hF2_nb hF2_sz hr
  set r : ℝ := (e.card : ℝ)
  set n : ℝ := (Fintype.card V : ℝ)
  set m1 : ℝ := (F1.card : ℝ)
  set m2 : ℝ := (F2.card : ℝ)
  have h1α2_pos : 0 < 1 + α2 := by linarith
  have hden_pos : 0 < r - 1 - α2 := by linarith
  have hr_nonneg : 0 ≤ r := Nat.cast_nonneg _
  have hdisj12 : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    have h1 := hF1_sz f hf1
    have h2 := (hF2_sz f hf2).1
    linarith
  have hsub : F1 ∪ F2 ⊆ edgeNB H e := Finset.union_subset hF1_nb hF2_nb
  have hdc : ∑ f ∈ F1 ∪ F2, ((f.card : ℝ) - 1) ≤ r * n :=
    double_counting_bound hlin he hsub
  rw [Finset.sum_union hdisj12] at hdc
  have hsum1 : m1 * ((1 + α1) * r - 1) ≤ ∑ f ∈ F1, ((f.card : ℝ) - 1) := by
    calc m1 * ((1 + α1) * r - 1)
        = ∑ _f ∈ F1, ((1 + α1) * r - 1) := by simp [m1]; ring
      _ ≤ ∑ f ∈ F1, ((f.card : ℝ) - 1) := by
          apply Finset.sum_le_sum
          intro f hf
          linarith [hF1_sz f hf]
  have hsum2 : m2 * (r / (1 + α2) - 1) ≤ ∑ f ∈ F2, ((f.card : ℝ) - 1) := by
    calc m2 * (r / (1 + α2) - 1)
        = ∑ _f ∈ F2, (r / (1 + α2) - 1) := by simp [m2]; ring
      _ ≤ ∑ f ∈ F2, ((f.card : ℝ) - 1) := by
          apply Finset.sum_le_sum
          intro f hf
          linarith [(hF2_sz f hf).2]
  set S : ℝ := (1 + α1) * m1 + m2 / (1 + α2)
  have hS_bound : r * S - (m1 + m2) ≤ r * n := by
    have heq : r * S - (m1 + m2) = m1 * ((1 + α1) * r - 1) + m2 * (r / (1 + α2) - 1) := by
      simp only [S]
      field_simp [h1α2_pos.ne']
      ring
    rw [heq]
    linarith
  have hm_le_S : m1 + m2 ≤ (1 + α2) * S := by
    have hm1_nn : 0 ≤ m1 := Nat.cast_nonneg _
    have hprod : 1 ≤ (1 + α2) * (1 + α1) := by nlinarith
    have h1 : m1 ≤ (1 + α2) * ((1 + α1) * m1) := by
      calc m1 = 1 * m1 := (one_mul _).symm
        _ ≤ ((1 + α2) * (1 + α1)) * m1 := mul_le_mul_of_nonneg_right hprod hm1_nn
        _ = (1 + α2) * ((1 + α1) * m1) := by ring
    have h2 : m2 = (1 + α2) * (m2 / (1 + α2)) := by
      field_simp [h1α2_pos.ne']
    have hS_exp : (1 + α2) * S = (1 + α2) * ((1 + α1) * m1) + (1 + α2) * (m2 / (1 + α2)) := by
      simp only [S]; ring
    rw [hS_exp]
    linarith
  have hS_mul : (r - 1 - α2) * S ≤ r * n := by nlinarith
  have hS_le : S ≤ r * n / (r - 1 - α2) := (le_div_iff₀ hden_pos).mpr (by linarith)
  have hpart1 : S ≤ n + (1 + α2) * n / (r - 1 - α2) := by
    have heq : r * n / (r - 1 - α2) = n + (1 + α2) * n / (r - 1 - α2) := by
      field_simp [hden_pos.ne']
      ring
    linarith
  refine ⟨hpart1, ?_⟩
  intro hm_ge hα1_pos
  have hm1_nn : 0 ≤ m1 := Nat.cast_nonneg _
  have hm2_div_le : m2 / (1 + α2) ≤ S := by
    simp only [S]
    nlinarith
  have hm2_div_bound : m2 / (1 + α2) ≤ r * n / (r - 1 - α2) := le_trans hm2_div_le hS_le
  have hident : α1 * m1 = S - (m1 + m2) + α2 * (m2 / (1 + α2)) := by
    simp only [S]
    field_simp [h1α2_pos.ne']
    ring
  have hα1m1_le : α1 * m1 ≤
      (τ + (1 + α2) * (1 + α2 * r) / (r - 1 - α2)) * n := by
    have h1 : α2 * (m2 / (1 + α2)) ≤ α2 * (r * n / (r - 1 - α2)) :=
      mul_le_mul_of_nonneg_left hm2_div_bound hα2
    have h2 : α1 * m1 ≤ (n + (1 + α2) * n / (r - 1 - α2)) - (1 - τ) * n +
        α2 * (r * n / (r - 1 - α2)) := by linarith
    have hn_nn : 0 ≤ n := Nat.cast_nonneg _
    have hdiff : (τ + (1 + α2) * (1 + α2 * r) / (r - 1 - α2)) * n -
        ((n + (1 + α2) * n / (r - 1 - α2)) - (1 - τ) * n +
          α2 * (r * n / (r - 1 - α2))) = α2 ^ 2 * r * n / (r - 1 - α2) := by
      field_simp [hden_pos.ne']
      ring
    have hdiff_nn : 0 ≤ α2 ^ 2 * r * n / (r - 1 - α2) := by positivity
    linarith
  exact (le_div_iff₀ hα1_pos).mpr (by linarith)

end ErdosFaberLovasz.Impl.Thm61.Prop63
