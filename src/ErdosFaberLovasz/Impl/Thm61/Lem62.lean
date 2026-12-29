import Mathlib
import ErdosFaberLovasz.Specs.Thm61Tools

/-!
# Lemma 6.2 (Reordering Lemma) from Proposition 6.3

This module formalizes the proof of Lemma 6.2 of Kang, Kelly, Kühn, Methuku, and Osthus
(arXiv:2101.04698, Section 6.1, pp. 14–16), assuming Proposition 6.3 (`Prop63Statement`).
-/

namespace ErdosFaberLovasz.Impl.Thm61.Lem62

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Thm61Tools
open scoped BigOperators

section RealHelpers

private lemma fourthRoot_pos {τ : ℝ} (hτ : 0 < τ) : 0 < fourthRoot τ := by
  unfold fourthRoot
  exact Real.rpow_pos_of_pos hτ _

private lemma fourthRoot_lt_one {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) : fourthRoot τ < 1 := by
  unfold fourthRoot
  exact Real.rpow_lt_one hτ0.le hτ1 (by norm_num)

private lemma fourthRoot_sq {τ : ℝ} (hτ : 0 ≤ τ) : (fourthRoot τ) ^ 2 = Real.sqrt τ := by
  unfold fourthRoot
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ]
  norm_num

private lemma sqrt_lt_fourthRoot {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Real.sqrt τ < fourthRoot τ := by
  rw [← fourthRoot_sq hτ0.le]
  have h1 : 0 < fourthRoot τ := fourthRoot_pos hτ0
  have h2 : fourthRoot τ < 1 := fourthRoot_lt_one hτ0 hτ1
  nlinarith

private lemma tau_lt_sqrt {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) : τ < Real.sqrt τ := by
  have h1 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ0
  have h2 : Real.sqrt τ < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hsq : (Real.sqrt τ) ^ 2 = τ := Real.sq_sqrt hτ0.le
  nlinarith

end RealHelpers

section OrderHelpers

variable {V : Type} [DecidableEq V]

private lemma exists_max_of_isLinearOrderOn
    {H S : Finset (Finset V)} {r : Finset V → Finset V → Prop}
    (hr : IsLinearOrderOn H r) (hS : S ⊆ H) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ f ∈ S, f = m ∨ r f m := by
  induction S using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have hsH : s ⊆ H := fun x hx => hS (Finset.mem_insert_of_mem hx)
      have haH : a ∈ H := hS (Finset.mem_insert_self a s)
      obtain ⟨m, hm, hmax⟩ := ih hsH hs
      have hmH : m ∈ H := hsH hm
      have ham : a ≠ m := fun h => ha (h ▸ hm)
      rcases hr.2.2 a haH m hmH ham with h_am | h_ma
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun f hf => ?_⟩
        rcases Finset.mem_insert.mp hf with rfl | hfs
        · exact Or.inr h_am
        · exact hmax f hfs
      · refine ⟨a, Finset.mem_insert_self a s, fun f hf => ?_⟩
        rcases Finset.mem_insert.mp hf with rfl | hfs
        · exact Or.inl rfl
        · rcases hmax f hfs with rfl | hfm
          · exact Or.inr h_ma
          · exact Or.inr (hr.2.1 f (hsH hfs) m hmH a haH hfm h_ma)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_insert_self a ∅, fun f hf => Or.inl (Finset.mem_singleton.mp hf)⟩

private lemma exists_decreasing_card_order (H : Finset (Finset V)) :
    ∃ r : Finset V → Finset V → Prop,
      IsLinearOrderOn H r ∧ ∀ e ∈ H, ∀ f ∈ H, r f e → e.card ≤ f.card := by
  classical
  let eFin := H.equivFin
  let idx : Finset V → ℕ := fun e => if h : e ∈ H then (eFin ⟨e, h⟩).val else 0
  let r : Finset V → Finset V → Prop :=
    fun f e => e.card < f.card ∨ (e.card = f.card ∧ idx f < idx e)
  refine ⟨r, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e _ h
    rcases h with h1 | ⟨_, h2⟩ <;> omega
  · intro e _ f _ g _ hef hfg
    rcases hef with h1 | ⟨h1, h2⟩ <;> rcases hfg with h3 | ⟨h3, h4⟩
    · left; omega
    · left; omega
    · left; omega
    · right; exact ⟨by omega, by omega⟩
  · intro e he f hf hne
    by_cases hcard : e.card = f.card
    · have hidx : idx e ≠ idx f := by
        simp only [idx, dif_pos he, dif_pos hf]
        intro heq
        have h1 : (⟨e, he⟩ : {x // x ∈ H}) = ⟨f, hf⟩ :=
          eFin.injective (Fin.ext heq)
        exact hne (congrArg Subtype.val h1)
      rcases lt_or_gt_of_ne hidx with hlt | hgt
      · left; right; exact ⟨hcard.symm, hlt⟩
      · right; right; exact ⟨hcard, hgt⟩
    · rcases lt_or_gt_of_ne hcard with hlt | hgt
      · right; left; exact hlt
      · left; left; exact hgt
  · intro e _ f _ hfe
    rcases hfe with h1 | ⟨h1, _⟩ <;> omega

private def moveAfter (r : Finset V → Finset V → Prop) (eStar e a b : Finset V) : Prop :=
  if a = e then
    if b = e then False else r eStar b
  else
    if b = e then (a = eStar ∨ r a eStar) else r a b

private lemma moveAfter_isLinearOrderOn
    {H : Finset (Finset V)} {r : Finset V → Finset V → Prop}
    {eStar e : Finset V}
    (hr : IsLinearOrderOn H r) (heStar : eStar ∈ H) :
    IsLinearOrderOn H (moveAfter r eStar e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    unfold moveAfter
    by_cases h : a = e
    · simp [h]
    · simp [h, hr.1 a ha]
  · intro a ha b hb c hc hab hbc
    unfold moveAfter at hab hbc ⊢
    by_cases hae : a = e <;> by_cases hbe : b = e <;> by_cases hce : c = e
    · simp [hae, hbe] at hab
    · simp [hae, hbe] at hab
    · simp [hae, hbe, hce] at hab hbc ⊢
      rcases hbc with hbes | hbe'
      · rw [hbes] at hab
        exact hr.1 eStar heStar hab
      · exact hr.1 eStar heStar (hr.2.1 eStar heStar b hb eStar heStar hab hbe')
    · simp [hae, hbe, hce] at hab hbc ⊢
      exact hr.2.1 eStar heStar b hb c hc hab hbc
    · simp [hbe, hce] at hbc
    · simp [hae, hbe, hce] at hab hbc ⊢
      rcases hab with haes | hae'
      · rw [haes]
        exact hbc
      · exact hr.2.1 a ha eStar heStar c hc hae' hbc
    · simp [hae, hbe, hce] at hab hbc ⊢
      rcases hbc with hbes | hbe'
      · rw [hbes] at hab
        exact Or.inr hab
      · exact Or.inr (hr.2.1 a ha b hb eStar heStar hab hbe')
    · simp [hae, hbe, hce] at hab hbc ⊢
      exact hr.2.1 a ha b hb c hc hab hbc
  · intro a ha b hb hne
    unfold moveAfter
    by_cases hae : a = e
    · have hbe : b ≠ e := fun h => hne (hae.trans h.symm)
      simp only [hae, hbe, ↓reduceIte]
      by_cases hbes : b = eStar
      · right; left; exact hbes
      · rcases hr.2.2 eStar heStar b hb (Ne.symm hbes) with h1 | h2
        · left; exact h1
        · right; right; exact h2
    · by_cases hbe : b = e
      · simp only [hae, hbe, ↓reduceIte]
        by_cases haes : a = eStar
        · left; left; exact haes
        · rcases hr.2.2 a ha eStar heStar haes with h1 | h2
          · left; right; exact h1
          · right; exact h2
      · simp only [hae, hbe, ↓reduceIte]
        exact hr.2.2 a ha b hb hne

private lemma edgeNB_symm {H : Finset (Finset V)} {e f : Finset V}
    (he : e ∈ H) (hf : f ∈ H) :
    f ∈ edgeNB H e ↔ e ∈ edgeNB H f := by
  simp only [edgeNB, Finset.mem_filter, he, hf, true_and, Finset.inter_comm]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2⟩

end OrderHelpers

section CombinatorialHelpers

private lemma card_N1_le {V : Type} [Fintype V] [DecidableEq V]
    {H N1 : Finset (Finset V)} {v0 : V} {s : ℕ}
    (hlin : IsLinearHypergraph H) (hN1 : N1 ⊆ H)
    (hv0 : ∀ f ∈ N1, v0 ∈ f) (hcard : ∀ f ∈ N1, s ≤ f.card) :
    N1.card * (s - 1) ≤ Fintype.card V := by
  have hdisj : Set.PairwiseDisjoint (N1 : Set (Finset V)) (fun f => f.erase v0) := by
    intro f hf g hg hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxf hxg
    have hxv : x ≠ v0 := (Finset.mem_erase.mp hxf).1
    have hxf' : x ∈ f := (Finset.mem_erase.mp hxf).2
    have hxg' : x ∈ g := (Finset.mem_erase.mp hxg).2
    have hsub : ({v0, x} : Finset V) ⊆ f ∩ g := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hv0 f hf, hv0 g hg⟩
      · exact Finset.mem_inter.mpr ⟨hxf', hxg'⟩
    have h2 : 2 ≤ (f ∩ g).card := by
      calc 2 = ({v0, x} : Finset V).card := (Finset.card_pair hxv.symm).symm
        _ ≤ (f ∩ g).card := Finset.card_le_card hsub
    have h1 : (f ∩ g).card ≤ 1 := hlin (hN1 hf) (hN1 hg) hne
    omega
  have hle : (N1.biUnion (fun f => f.erase v0)).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  rw [Finset.card_biUnion hdisj] at hle
  have hsum : N1.card * (s - 1) ≤ ∑ f ∈ N1, (f.erase v0).card := by
    calc N1.card * (s - 1) = ∑ _f ∈ N1, (s - 1) := by simp
      _ ≤ ∑ f ∈ N1, (f.erase v0).card := by
        apply Finset.sum_le_sum
        intro f hf
        rw [Finset.card_erase_of_mem (hv0 f hf)]
        exact Nat.sub_le_sub_right (hcard f hf) 1
  exact le_trans hsum hle

private lemma card_pairs_le {V : Type} [DecidableEq V]
    {H F : Finset (Finset V)} {A B : Finset V}
    (hlin : IsLinearHypergraph H) (hF : F ⊆ H) (hAB : Disjoint A B)
    (hmeet : ∀ f ∈ F, (f ∩ A).Nonempty ∧ (f ∩ B).Nonempty) :
    F.card ≤ A.card * B.card := by
  classical
  let pick : {f // f ∈ F} → V × V := fun f =>
    ((hmeet f.1 f.2).1.choose, (hmeet f.1 f.2).2.choose)
  have hmem : ∀ f : {f // f ∈ F}, pick f ∈ A ×ˢ B := fun f => by
    rw [Finset.mem_product]
    exact ⟨(Finset.mem_inter.mp (hmeet f.1 f.2).1.choose_spec).2,
           (Finset.mem_inter.mp (hmeet f.1 f.2).2.choose_spec).2⟩
  have hinj : Function.Injective pick := by
    intro f g hfg
    by_contra hne
    have hne1 : f.1 ≠ g.1 := fun h => hne (Subtype.ext h)
    set u := (hmeet f.1 f.2).1.choose
    set w := (hmeet f.1 f.2).2.choose
    have huA : u ∈ A := (Finset.mem_inter.mp (hmeet f.1 f.2).1.choose_spec).2
    have hwB : w ∈ B := (Finset.mem_inter.mp (hmeet f.1 f.2).2.choose_spec).2
    have huw : u ≠ w := fun h => Finset.disjoint_left.mp hAB huA (h ▸ hwB)
    have huf : u ∈ f.1 := (Finset.mem_inter.mp (hmeet f.1 f.2).1.choose_spec).1
    have hwf : w ∈ f.1 := (Finset.mem_inter.mp (hmeet f.1 f.2).2.choose_spec).1
    have hug : u ∈ g.1 := by
      have h1 : u = (hmeet g.1 g.2).1.choose := congrArg Prod.fst hfg
      rw [h1]
      exact (Finset.mem_inter.mp (hmeet g.1 g.2).1.choose_spec).1
    have hwg : w ∈ g.1 := by
      have h2 : w = (hmeet g.1 g.2).2.choose := congrArg Prod.snd hfg
      rw [h2]
      exact (Finset.mem_inter.mp (hmeet g.1 g.2).2.choose_spec).1
    have hsub : ({u, w} : Finset V) ⊆ f.1 ∩ g.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨huf, hug⟩
      · exact Finset.mem_inter.mpr ⟨hwf, hwg⟩
    have h2 : 2 ≤ (f.1 ∩ g.1).card := by
      calc 2 = ({u, w} : Finset V).card := (Finset.card_pair huw).symm
        _ ≤ (f.1 ∩ g.1).card := Finset.card_le_card hsub
    have h1 : (f.1 ∩ g.1).card ≤ 1 := hlin (hF f.2) (hF g.2) hne1
    omega
  have hle : Fintype.card {f // f ∈ F} ≤ (A ×ˢ B).card := by
    calc Fintype.card {f // f ∈ F}
        = (Finset.univ.image pick).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ (A ×ˢ B).card := Finset.card_le_card (by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨f, _, rfl⟩
          exact hmem f)
  simpa [Fintype.card_coe, Finset.card_product] using hle

private lemma double_count_edgeNB {V : Type} [DecidableEq V]
    {H X W' : Finset (Finset V)} (hX : X ⊆ H) (hW' : W' ⊆ H) :
    ∑ e ∈ X, (edgeNB H e ∩ W').card = ∑ f ∈ W', (edgeNB H f ∩ X).card := by
  classical
  have hlhs : ∑ e ∈ X, (edgeNB H e ∩ W').card =
      ∑ e ∈ X, ∑ f ∈ W', if f ∈ edgeNB H e then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
  have hrhs : ∑ f ∈ W', (edgeNB H f ∩ X).card =
      ∑ f ∈ W', ∑ e ∈ X, if e ∈ edgeNB H f then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
  rw [hlhs, hrhs, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro e he
  by_cases h : f ∈ edgeNB H e
  · have h' : e ∈ edgeNB H f := (edgeNB_symm (hX he) (hW' hf)).mp h
    simp [h, h']
  · have h' : e ∉ edgeNB H f := fun hc => h ((edgeNB_symm (hX he) (hW' hf)).mpr hc)
    simp [h, h']

end CombinatorialHelpers

open Classical in
set_option maxHeartbeats 600000 in
/-- Core volume lower bound (W2) for the set `W` around the minimal edge `eStar`. -/
private lemma volume_W_ge
    (h63 : Prop63Statement)
    {τ K : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hK1 : 1 ≤ K)
    (hpos : 0 < 1 - τ - 7 * fourthRoot τ / K)
    {r1 : ℕ}
    (hr1_2 : (2 : ℝ) < (r1 : ℝ))
    (hr1_tau : 1 + 1 / τ < (r1 : ℝ))
    (hr1_2C1 : 2 * (1 + K * Real.sqrt τ) + 1 < (r1 : ℝ))
    (hr1_Cdiv : 2 * (1 + K * Real.sqrt τ) / (K ^ 2 * Real.sqrt τ) < (r1 : ℝ))
    (hr1_2K : 1 + 2 * K / fourthRoot τ < (r1 : ℝ))
    {V : Type} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    (hcardH : ∀ e ∈ H, r1 ≤ e.card)
    {r : Finset V → Finset V → Prop} {eStar : Finset V}
    (heStar : eStar ∈ H)
    (hO2 : ∀ e ∈ H, ∀ f ∈ H, (f = e ∨ r f e) → (e = eStar ∨ r e eStar) → e.card ≤ f.card)
    (hdPre_eStar : (1 - τ) * (Fintype.card V : ℝ) < (dPre H r eStar : ℝ))
    (h63_nb : ∀ e ∈ (edgeNB H eStar).filter (fun f => r f eStar),
      (1 - τ) * (Fintype.card V : ℝ) <
      ((edgeNB H e ∩ H.filter (fun f => f = eStar ∨ r f eStar)).card : ℝ)) :
    (1 - τ - 7 * fourthRoot τ / K) ^ 2 / (1 + 3 * fourthRoot τ * K ^ 4) ≤
      volume (Fintype.card V)
        ((H.filter (fun f => f = eStar ∨ r f eStar)).filter
          (fun f => (f.card : ℝ) ≤ (1 + 3 * fourthRoot τ * K ^ 4) * (eStar.card : ℝ))) := by
  classical
  set n : ℕ := Fintype.card V
  set s : ℕ := eStar.card
  set t4 : ℝ := fourthRoot τ
  set A : ℝ := 1 - τ - 7 * t4 / K
  set B : ℝ := 1 + 3 * t4 * K ^ 4
  set C : ℝ := 1 + K * Real.sqrt τ
  set Hle : Finset (Finset V) := H.filter (fun f => f = eStar ∨ r f eStar)
  set N_pre : Finset (Finset V) := (edgeNB H eStar).filter (fun f => r f eStar)
  set W : Finset (Finset V) := Hle.filter (fun f => (f.card : ℝ) ≤ B * (s : ℝ))
  have ht4_pos : 0 < t4 := fourthRoot_pos hτ0
  have ht4_lt1 : t4 < 1 := fourthRoot_lt_one hτ0 hτ1
  have hsqrt_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ0
  have hsqrt_lt_t4 : Real.sqrt τ < t4 := sqrt_lt_fourthRoot hτ0 hτ1
  have hτ_lt_sqrt : τ < Real.sqrt τ := tau_lt_sqrt hτ0 hτ1
  have hK_pos : 0 < K := by linarith
  have hC_pos : 0 < C := by positivity
  have hB_pos : 0 < B := by positivity
  have hr1_ge_2 : 2 ≤ r1 := by exact_mod_cast hr1_2.le
  have hs_ge_r1 : r1 ≤ s := hcardH eStar heStar
  have hs_ge_2 : 2 ≤ s := le_trans hr1_ge_2 hs_ge_r1
  have hs_le_n : s ≤ n := Finset.card_le_univ eStar
  have hn_ge_2 : 2 ≤ n := le_trans hs_ge_2 hs_le_n
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs_sub1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge_2
    linarith
  have hs_ge_r1R : (r1 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs_ge_r1
  have hHle_ge_s : ∀ f ∈ Hle, s ≤ f.card := by
    intro f hf
    rw [Finset.mem_filter] at hf
    exact hO2 eStar heStar f hf.1 hf.2 (Or.inl rfl)
  have hW_sub_Hle : W ⊆ Hle := Finset.filter_subset _ _
  have hW_sub_H : W ⊆ H := fun f hf => (Finset.mem_filter.mp (hW_sub_Hle hf)).1
  have hC_le_B : C ≤ B := by
    have hK4 : K ≤ K ^ 4 := by
      have h1 : K ^ 1 ≤ K ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
      simpa using h1
    have h1 : K * Real.sqrt τ ≤ K ^ 4 * t4 :=
      mul_le_mul hK4 hsqrt_lt_t4.le hsqrt_pos.le (by positivity)
    have hCdef : C = 1 + K * Real.sqrt τ := rfl
    have hBdef : B = 1 + 3 * t4 * K ^ 4 := rfl
    have hK4t4_nn : 0 ≤ K ^ 4 * t4 := by positivity
    linarith
  have hN_pre_card : (dPre H r eStar : ℝ) = (N_pre.card : ℝ) := by
    unfold dPre
    congr 1
  -- Step 1: Define X and bound |N_pre \ X| via Prop 6.3(ii)
  set X : Finset (Finset V) := N_pre.filter (fun e => (e.card : ℝ) < C * (s : ℝ))
  have hX_sub_Npre : X ⊆ N_pre := Finset.filter_subset _ _
  have hX_sub_Hle : X ⊆ Hle := by
    intro e he
    have h1 := Finset.mem_filter.mp (hX_sub_Npre he)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1.1).1, Or.inr h1.2⟩
  have hX_sub_H : X ⊆ H := fun e he => (Finset.mem_filter.mp (hX_sub_Hle he)).1
  have hX_sub_W : X ⊆ W := by
    intro e he
    rw [Finset.mem_filter]
    refine ⟨hX_sub_Hle he, ?_⟩
    have h1 : (e.card : ℝ) < C * (s : ℝ) := (Finset.mem_filter.mp he).2
    nlinarith only [h1, hC_le_B, hs_pos]
  have hNpre_sdiff_le : ((N_pre \ X).card : ℝ) ≤ 2 * Real.sqrt τ / K * (n : ℝ) := by
    have h63_1 := h63 (K * Real.sqrt τ) 0 τ (by positivity) le_rfl hτ0.le
      H hlin
      (fun f hf => by
        have : (2 : ℝ) ≤ (f.card : ℝ) := by exact_mod_cast (le_trans hr1_ge_2 (hcardH f hf))
        linarith)
      eStar heStar (N_pre \ X) X
      (fun f hf => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).1)
      (fun f hf => by
        have hf1 : f ∈ N_pre := (Finset.mem_sdiff.mp hf).1
        have hf2 : f ∉ X := (Finset.mem_sdiff.mp hf).2
        simp only [X, Finset.mem_filter, hf1, true_and, not_lt] at hf2
        exact hf2)
      (fun f hf => (Finset.mem_filter.mp (hX_sub_Npre hf)).1)
      (fun f hf => by
        refine ⟨(Finset.mem_filter.mp hf).2, ?_⟩
        simp only [add_zero, div_one]
        exact Nat.cast_le.mpr (hHle_ge_s f (hX_sub_Hle hf)))
      (by
        have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge_2
        linarith)
    have hsum_card : ((N_pre \ X).card : ℝ) + (X.card : ℝ) = (N_pre.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hX_sub_Npre
    have hbound := h63_1.2 (by linarith [hN_pre_card, hdPre_eStar]) (by positivity)
    have hinv_le_tau : 1 / ((s : ℝ) - 1) ≤ τ := by
      rw [div_le_iff₀ hs_sub1_pos]
      have : 1 / τ < (s : ℝ) - 1 := by linarith
      have := (div_lt_iff₀ hτ0).mp this
      linarith
    have hnum : τ + (1 + 0) * (1 + 0 * (s : ℝ)) / ((s : ℝ) - 1 - 0) ≤ 2 * τ := by
      have hsimp : (1 + 0) * (1 + 0 * (s : ℝ)) / ((s : ℝ) - 1 - 0) = 1 / ((s : ℝ) - 1) := by ring
      rw [hsimp]; linarith
    have hstep : (τ + (1 + 0) * (1 + 0 * (s : ℝ)) / ((s : ℝ) - 1 - 0)) * (n : ℝ) /
        (K * Real.sqrt τ) ≤ 2 * τ * (n : ℝ) / (K * Real.sqrt τ) := by
      gcongr
    have hrew : 2 * τ * (n : ℝ) / (K * Real.sqrt τ) = 2 * Real.sqrt τ / K * (n : ℝ) := by
      have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ0.le
      calc 2 * τ * (n : ℝ) / (K * Real.sqrt τ)
          = 2 * (Real.sqrt τ * Real.sqrt τ) * (n : ℝ) / (K * Real.sqrt τ) := by rw [hsq]
        _ = 2 * Real.sqrt τ / K * (n : ℝ) := by
            rw [div_eq_iff (mul_ne_zero hK_pos.ne' hsqrt_pos.ne')]
            have : 2 * Real.sqrt τ / K * (n : ℝ) * (K * Real.sqrt τ) =
                2 * Real.sqrt τ * (n : ℝ) * (K / K) * Real.sqrt τ := by ring
            rw [this, div_self hK_pos.ne']; ring
    linarith
  have hX_ge : (1 - τ - 2 * Real.sqrt τ / K) * (n : ℝ) ≤ (X.card : ℝ) := by
    have hsum_card : ((N_pre \ X).card : ℝ) + (X.card : ℝ) = (N_pre.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hX_sub_Npre
    linarith [hN_pre_card, hdPre_eStar, hNpre_sdiff_le]
  -- Step 2: Equation (6.5) via Prop 6.3(ii)
  have h65 : ∀ e ∈ X, (((edgeNB H e ∩ Hle) \ W).card : ℝ) ≤ 6 * t4 / K * (n : ℝ) := by
    intro e heX
    have heH : e ∈ H := hX_sub_H heX
    have he_ge_r1 : (r1 : ℝ) ≤ (e.card : ℝ) := Nat.cast_le.mpr (hcardH e heH)
    have he_lt_Cs : (e.card : ℝ) < C * (s : ℝ) := (Finset.mem_filter.mp heX).2
    have hC_lt_all : ∀ f ∈ H, C < (f.card : ℝ) := by
      intro f hf
      have hf_ge : (r1 : ℝ) ≤ (f.card : ℝ) := Nat.cast_le.mpr (hcardH f hf)
      have hCdef : C = 1 + K * Real.sqrt τ := rfl
      linarith
    set α1 : ℝ := K ^ 3 * t4
    set α2 : ℝ := K * Real.sqrt τ
    set F1 : Finset (Finset V) :=
      (edgeNB H e ∩ Hle).filter (fun f => (1 + α1) * (e.card : ℝ) ≤ (f.card : ℝ))
    set F2 : Finset (Finset V) :=
      (edgeNB H e ∩ Hle).filter (fun f => (f.card : ℝ) < (1 + α1) * (e.card : ℝ))
    have h63_2 := h63 α1 α2 τ (by positivity) (by positivity) hτ0.le
      H hlin
      (fun f hf => (hC_lt_all f hf).le)
      e heH F1 F2
      (fun f hf => (Finset.mem_inter.mp (Finset.mem_filter.mp hf).1).1)
      (fun f hf => (Finset.mem_filter.mp hf).2)
      (fun f hf => (Finset.mem_inter.mp (Finset.mem_filter.mp hf).1).1)
      (fun f hf => by
        refine ⟨(Finset.mem_filter.mp hf).2, ?_⟩
        have hf_ge_s : (s : ℝ) ≤ (f.card : ℝ) :=
          Nat.cast_le.mpr (hHle_ge_s f (Finset.mem_inter.mp (Finset.mem_filter.mp hf).1).2)
        rw [div_le_iff₀ hC_pos]
        nlinarith only [he_lt_Cs, hf_ge_s, hC_pos])
      (hC_lt_all e heH)
    have hF1F2_card : (F1.card : ℝ) + (F2.card : ℝ) = ((edgeNB H e ∩ Hle).card : ℝ) := by
      have hdisj : Disjoint F1 F2 := by
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        have h1 := (Finset.mem_filter.mp hf1).2
        have h2 := (Finset.mem_filter.mp hf2).2
        linarith
      have hunion : F1 ∪ F2 = edgeNB H e ∩ Hle := by
        ext f
        simp only [F1, F2, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hle : (1 + α1) * (e.card : ℝ) ≤ (f.card : ℝ)
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, lt_of_not_ge hle⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
      push_cast; rfl
    have hF1_le := h63_2.2 (by linarith [hF1F2_card, h63_nb e (hX_sub_Npre heX)]) (by positivity)
    have hsub_F1 : (edgeNB H e ∩ Hle) \ W ⊆ F1 := by
      intro f hf
      have hf_int : f ∈ edgeNB H e ∩ Hle := (Finset.mem_sdiff.mp hf).1
      have hf_notW : f ∉ W := (Finset.mem_sdiff.mp hf).2
      have hf_Hle : f ∈ Hle := (Finset.mem_inter.mp hf_int).2
      have hf_gt_Bs : B * (s : ℝ) < (f.card : ℝ) := by
        simp only [W, Finset.mem_filter, hf_Hle, true_and, not_le] at hf_notW
        exact hf_notW
      rw [Finset.mem_filter]
      refine ⟨hf_int, ?_⟩
      have hprod_le : (1 + α1) * C ≤ B := by
        have hK34 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
        have hK14 : K ≤ K ^ 4 := by
          have := pow_le_pow_right₀ hK1 (show 1 ≤ 4 by norm_num)
          simpa using this
        have ht4_1 : t4 * Real.sqrt τ ≤ t4 := by
          have : Real.sqrt τ ≤ 1 := by linarith
          nlinarith only [ht4_pos, this]
        have h1 : α1 ≤ K ^ 4 * t4 := mul_le_mul_of_nonneg_right hK34 ht4_pos.le
        have h2 : α2 ≤ K ^ 4 * t4 := mul_le_mul hK14 hsqrt_lt_t4.le hsqrt_pos.le (by positivity)
        have h3 : α1 * α2 ≤ K ^ 4 * t4 := by
          have : α1 * α2 = K ^ 4 * (t4 * Real.sqrt τ) := by dsimp only [α1, α2]; ring
          rw [this]
          exact mul_le_mul_of_nonneg_left ht4_1 (by positivity)
        have hexp : (1 + α1) * C = 1 + α1 + α2 + α1 * α2 := by dsimp only [C, α2]; ring
        have hBdef : B = 1 + 3 * t4 * K ^ 4 := rfl
        linarith
      have h1a : 0 < 1 + α1 := by positivity
      have h1 : (1 + α1) * (e.card : ℝ) ≤ (1 + α1) * (C * (s : ℝ)) :=
        mul_le_mul_of_nonneg_left he_lt_Cs.le h1a.le
      have h2 : (1 + α1) * (C * (s : ℝ)) ≤ B * (s : ℝ) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hprod_le hs_pos.le
      linarith
    have hcard_le_F1 : (((edgeNB H e ∩ Hle) \ W).card : ℝ) ≤ (F1.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_F1)
    have hden_ge : (e.card : ℝ) / 2 ≤ (e.card : ℝ) - 1 - α2 := by
      have hCdef : C = 1 + α2 := rfl
      linarith
    have he_pos : (0 : ℝ) < (e.card : ℝ) := by linarith
    have hfrac_le : (1 + α2) * (1 + α2 * (e.card : ℝ)) / ((e.card : ℝ) - 1 - α2) ≤
        2 * C / (e.card : ℝ) + 2 * α2 * C := by
      have hnum_nn : 0 ≤ (1 + α2) * (1 + α2 * (e.card : ℝ)) := by positivity
      have h1 : (1 + α2) * (1 + α2 * (e.card : ℝ)) / ((e.card : ℝ) - 1 - α2) ≤
          (1 + α2) * (1 + α2 * (e.card : ℝ)) / ((e.card : ℝ) / 2) :=
        div_le_div_of_nonneg_left hnum_nn (by linarith) hden_ge
      have h2 : (1 + α2) * (1 + α2 * (e.card : ℝ)) / ((e.card : ℝ) / 2) =
          2 * C / (e.card : ℝ) + 2 * α2 * C := by
        have he2_ne : (e.card : ℝ) / 2 ≠ 0 := by linarith
        rw [div_eq_iff he2_ne]
        have hcancel : 2 * C / (e.card : ℝ) * ((e.card : ℝ) / 2) = C := by
          rw [div_mul_div_comm, mul_comm (2 * C) (e.card : ℝ),
            mul_div_mul_left _ _ he_pos.ne']
          ring
        rw [add_mul (2 * C / (e.card : ℝ)), hcancel]
        dsimp only [C]
        ring
      linarith
    have hterm1 : 2 * C / (e.card : ℝ) ≤ K ^ 2 * Real.sqrt τ := by
      rw [div_le_iff₀ he_pos]
      have h1 : 2 * C / (K ^ 2 * Real.sqrt τ) < (e.card : ℝ) := by
        have hCdef : C = 1 + K * Real.sqrt τ := rfl
        linarith
      have := (div_lt_iff₀ (show (0 : ℝ) < K ^ 2 * Real.sqrt τ by positivity)).mp h1
      linarith
    have hK_le_K2 : K ≤ K ^ 2 := by nlinarith only [hK1]
    have hterm2 : 2 * α2 * C ≤ 4 * K ^ 2 * Real.sqrt τ := by
      have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ0.le
      have h1 : 2 * α2 * C = 2 * K * Real.sqrt τ + 2 * K ^ 2 * τ := by
        dsimp only [α2, C]
        calc 2 * (K * Real.sqrt τ) * (1 + K * Real.sqrt τ)
            = 2 * K * Real.sqrt τ + 2 * K ^ 2 * (Real.sqrt τ * Real.sqrt τ) := by ring
          _ = 2 * K * Real.sqrt τ + 2 * K ^ 2 * τ := by rw [hsq]
      have h2 : 2 * K * Real.sqrt τ ≤ 2 * K ^ 2 * Real.sqrt τ := by
        nlinarith only [hK_le_K2, hsqrt_pos]
      have h3 : 2 * K ^ 2 * τ ≤ 2 * K ^ 2 * Real.sqrt τ :=
        mul_le_mul_of_nonneg_left hτ_lt_sqrt.le (by positivity)
      linarith
    have hterm0 : τ ≤ K ^ 2 * Real.sqrt τ := by
      have h1K2 : 1 ≤ K ^ 2 := by nlinarith only [hK1]
      nlinarith only [hτ_lt_sqrt, h1K2, hsqrt_pos]
    have hnum_le : τ + (1 + α2) * (1 + α2 * (e.card : ℝ)) / ((e.card : ℝ) - 1 - α2) ≤
        6 * K ^ 2 * Real.sqrt τ := by
      calc τ + (1 + α2) * (1 + α2 * (e.card : ℝ)) / ((e.card : ℝ) - 1 - α2)
          ≤ K ^ 2 * Real.sqrt τ + (2 * C / (e.card : ℝ) + 2 * α2 * C) :=
            add_le_add hterm0 hfrac_le
        _ ≤ K ^ 2 * Real.sqrt τ + (K ^ 2 * Real.sqrt τ + 4 * K ^ 2 * Real.sqrt τ) :=
            add_le_add_left (add_le_add hterm1 hterm2) _
        _ = 6 * K ^ 2 * Real.sqrt τ := by ring
    have hstep2 : (τ + (1 + α2) * (1 + α2 * (e.card : ℝ)) / ((e.card : ℝ) - 1 - α2)) *
        (n : ℝ) / α1 ≤ 6 * K ^ 2 * Real.sqrt τ * (n : ℝ) / α1 := by
      have : 0 < α1 := by positivity
      gcongr
    have hrew2 : 6 * K ^ 2 * Real.sqrt τ * (n : ℝ) / α1 = 6 * t4 / K * (n : ℝ) := by
      have hsq4 : t4 ^ 2 = Real.sqrt τ := fourthRoot_sq hτ0.le
      have hα1_ne : α1 ≠ 0 := ne_of_gt (by positivity)
      rw [div_eq_iff hα1_ne]
      calc 6 * K ^ 2 * Real.sqrt τ * (n : ℝ)
          = 6 * K ^ 2 * t4 ^ 2 * (n : ℝ) := by rw [hsq4]
        _ = 6 * t4 * (n : ℝ) * (K ^ 3 * t4 / K) := by
            have : K ^ 3 * t4 / K = K ^ 2 * t4 := by
              rw [div_eq_iff hK_pos.ne']; ring
            rw [this]; ring
        _ = 6 * t4 / K * (n : ℝ) * α1 := by dsimp only [α1]; ring
    linarith
  -- Step 3: Define W' = (W \ edgeNB H eStar).erase eStar and prove (6.6)
  set W' : Finset (Finset V) := (W \ edgeNB H eStar).erase eStar
  have hW'_sub_W : W' ⊆ W := fun f hf => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hf)).1
  have hW'_sub_H : W' ⊆ H := fun f hf => hW_sub_H (hW'_sub_W hf)
  have hW'_disj_eStar : ∀ f ∈ W', Disjoint f eStar := by
    intro f hf
    have hne : f ≠ eStar := Finset.ne_of_mem_erase hf
    have hnotnb : f ∉ edgeNB H eStar := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hf)).2
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne_int
    have : f ∈ edgeNB H eStar := by
      rw [edgeNB, Finset.mem_filter]
      refine ⟨hW'_sub_H hf, hne, ?_⟩
      rw [Finset.inter_comm]
      exact hne_int
    exact hnotnb this
  have hW'_disj_X : Disjoint W' X := by
    rw [Finset.disjoint_left]
    intro f hfW' hfX
    have h1 : f ∉ edgeNB H eStar := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hfW')).2
    have h2 : f ∈ edgeNB H eStar := (Finset.mem_filter.mp (hX_sub_Npre hfX)).1
    exact h1 h2
  have h66 : ∀ e ∈ X, A * (n : ℝ) - C * (s : ℝ) ^ 2 ≤ ((edgeNB H e ∩ W').card : ℝ) := by
    intro e heX
    have heNpre : e ∈ N_pre := hX_sub_Npre heX
    have he_nb_es : e ∈ edgeNB H eStar := (Finset.mem_filter.mp heNpre).1
    have heH : e ∈ H := (Finset.mem_filter.mp he_nb_es).1
    have he_ne_es : e ≠ eStar := (Finset.mem_filter.mp he_nb_es).2.1
    have he_inter_ne : (eStar ∩ e).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp he_nb_es).2.2
    obtain ⟨v0, hv0_mem⟩ := he_inter_ne
    have hv0_es : v0 ∈ eStar := (Finset.mem_inter.mp hv0_mem).1
    have hv0_e : v0 ∈ e := (Finset.mem_inter.mp hv0_mem).2
    set Nint := edgeNB H e ∩ N_pre
    set N1 := Nint.filter (fun f => v0 ∈ f)
    set N2 := Nint.filter (fun f => v0 ∉ f)
    have hNint_card : Nint.card = N1.card + N2.card := by
      have hdisj12 : Disjoint N1 N2 := by
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        exact (Finset.mem_filter.mp hf2).2 (Finset.mem_filter.mp hf1).2
      have hun12 : N1 ∪ N2 = Nint := by
        ext f
        simp only [N1, N2, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hv : v0 ∈ f
          · exact Or.inl ⟨h, hv⟩
          · exact Or.inr ⟨h, hv⟩
      rw [← hun12, Finset.card_union_of_disjoint hdisj12]
    have hN1_le : (N1.card : ℝ) ≤ (n : ℝ) / ((s : ℝ) - 1) := by
      have hnat := card_N1_le (N1 := N1) (v0 := v0) (s := s) hlin
        (fun f hf => (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hf).1).1).1)
        (fun f hf => (Finset.mem_filter.mp hf).2)
        (fun f hf => by
          have hf_Npre : f ∈ N_pre := (Finset.mem_inter.mp (Finset.mem_filter.mp hf).1).2
          have hf_Hle : f ∈ Hle := by
            rw [Finset.mem_filter] at hf_Npre ⊢
            exact ⟨(Finset.mem_filter.mp hf_Npre.1).1, Or.inr hf_Npre.2⟩
          exact hHle_ge_s f hf_Hle)
      have hreal : (N1.card : ℝ) * ((s : ℝ) - 1) ≤ (n : ℝ) := by
        have hcast : ((N1.card * (s - 1) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnat
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at hcast
        exact hcast
      exact (le_div_iff₀ hs_sub1_pos).mpr hreal
    have hN2_le : (N2.card : ℝ) ≤ C * (s : ℝ) ^ 2 := by
      have hdisj_er : Disjoint (e.erase v0) (eStar.erase v0) := by
        rw [Finset.disjoint_left]
        intro x hxe hxes
        have hxv : x ≠ v0 := (Finset.mem_erase.mp hxe).1
        have hsub : ({v0, x} : Finset V) ⊆ eStar ∩ e := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hv0_es, hv0_e⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hxes).2, (Finset.mem_erase.mp hxe).2⟩
        have h2 : 2 ≤ (eStar ∩ e).card := by
          calc 2 = ({v0, x} : Finset V).card := (Finset.card_pair hxv.symm).symm
            _ ≤ (eStar ∩ e).card := Finset.card_le_card hsub
        have h1 : (eStar ∩ e).card ≤ 1 := hlin heStar heH he_ne_es.symm
        omega
      have hnat := card_pairs_le (F := N2) hlin
        (fun f hf => (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hf).1).1).1)
        hdisj_er
        (fun f hf => by
          have hf_int : f ∈ Nint := (Finset.mem_filter.mp hf).1
          have hv0_not : v0 ∉ f := (Finset.mem_filter.mp hf).2
          have hf_e : (e ∩ f).Nonempty :=
            Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp (Finset.mem_inter.mp hf_int).1).2.2
          have hf_es : (eStar ∩ f).Nonempty :=
            Finset.nonempty_iff_ne_empty.mpr
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hf_int).2).1).2.2
          obtain ⟨u, hu⟩ := hf_e
          obtain ⟨w, hw⟩ := hf_es
          refine ⟨⟨u, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).2,
            Finset.mem_erase.mpr ⟨fun h => hv0_not (h ▸ (Finset.mem_inter.mp hu).2),
              (Finset.mem_inter.mp hu).1⟩⟩⟩,
            ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).2,
            Finset.mem_erase.mpr ⟨fun h => hv0_not (h ▸ (Finset.mem_inter.mp hw).2),
              (Finset.mem_inter.mp hw).1⟩⟩⟩⟩)
      have hnat2 : N2.card ≤ e.card * s :=
        le_trans hnat (Nat.mul_le_mul (Finset.card_erase_le) (Finset.card_erase_le))
      have hreal : (N2.card : ℝ) ≤ (e.card : ℝ) * (s : ℝ) := by exact_mod_cast hnat2
      have he_lt_Cs : (e.card : ℝ) < C * (s : ℝ) := (Finset.mem_filter.mp heX).2
      nlinarith only [hreal, he_lt_Cs, hs_pos]
    have hcover : edgeNB H e ∩ Hle ⊆
        ((edgeNB H e ∩ Hle) \ W) ∪ Nint ∪ (edgeNB H e ∩ W') ∪ {eStar} := by
      intro f hf
      by_cases hfW : f ∈ W
      · by_cases hfeStar : f = eStar
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hfeStar)
        · by_cases hfnb : f ∈ edgeNB H eStar
          · have hfHle : f ∈ Hle := (Finset.mem_inter.mp hf).2
            have hrf : r f eStar := (Finset.mem_filter.mp hfHle).2.resolve_left hfeStar
            have hfNint : f ∈ Nint :=
              Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hf).1, Finset.mem_filter.mpr ⟨hfnb, hrf⟩⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hfNint))
          · have hfW' : f ∈ W' :=
              Finset.mem_erase.mpr ⟨hfeStar, Finset.mem_sdiff.mpr ⟨hfW, hfnb⟩⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hf).1, hfW'⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hf, hfW⟩)))
    have hcard_cov : (edgeNB H e ∩ Hle).card ≤
        ((edgeNB H e ∩ Hle) \ W).card + Nint.card + (edgeNB H e ∩ W').card + 1 := by
      calc (edgeNB H e ∩ Hle).card
          ≤ (((edgeNB H e ∩ Hle) \ W) ∪ Nint ∪ (edgeNB H e ∩ W') ∪ {eStar}).card :=
            Finset.card_le_card hcover
        _ ≤ (((edgeNB H e ∩ Hle) \ W) ∪ Nint ∪ (edgeNB H e ∩ W')).card + ({eStar} : Finset _).card :=
            Finset.card_union_le _ _
        _ ≤ (((edgeNB H e ∩ Hle) \ W) ∪ Nint).card + (edgeNB H e ∩ W').card + 1 := by
            simp only [Finset.card_singleton]
            linarith [Finset.card_union_le (((edgeNB H e ∩ Hle) \ W) ∪ Nint) (edgeNB H e ∩ W')]
        _ ≤ ((edgeNB H e ∩ Hle) \ W).card + Nint.card + (edgeNB H e ∩ W').card + 1 := by
            linarith [Finset.card_union_le ((edgeNB H e ∩ Hle) \ W) Nint]
    have hcard_cov_R : ((edgeNB H e ∩ Hle).card : ℝ) ≤
        (((edgeNB H e ∩ Hle) \ W).card : ℝ) + (N1.card : ℝ) + (N2.card : ℝ) +
        ((edgeNB H e ∩ W').card : ℝ) + 1 := by
      have : ((edgeNB H e ∩ Hle).card : ℝ) ≤
          (((edgeNB H e ∩ Hle) \ W).card : ℝ) + (Nint.card : ℝ) +
          ((edgeNB H e ∩ W').card : ℝ) + 1 := by exact_mod_cast hcard_cov
      have hNint_R : (Nint.card : ℝ) = (N1.card : ℝ) + (N2.card : ℝ) := by
        exact_mod_cast hNint_card
      linarith
    have h1_le : (1 : ℝ) ≤ (n : ℝ) / ((s : ℝ) - 1) := by
      rw [le_div_iff₀ hs_sub1_pos]
      have : (s : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hs_le_n
      linarith
    have h2_le_t4 : 2 * (n : ℝ) / ((s : ℝ) - 1) ≤ t4 / K * (n : ℝ) := by
      have hstep : 2 / ((s : ℝ) - 1) ≤ t4 / K := by
        rw [div_le_div_iff₀ hs_sub1_pos hK_pos]
        have : 2 * K / t4 < (s : ℝ) - 1 := by linarith
        have := (div_lt_iff₀ ht4_pos).mp this
        linarith
      have : 2 * (n : ℝ) / ((s : ℝ) - 1) = (2 / ((s : ℝ) - 1)) * (n : ℝ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hstep hn_pos.le
    have h63e : (1 - τ) * (n : ℝ) < ((edgeNB H e ∩ Hle).card : ℝ) := by
      have htmp := h63_nb e heNpre
      convert htmp using 2
    have h65e := h65 e heX
    have hN1_1 : (N1.card : ℝ) + 1 ≤ t4 / K * (n : ℝ) := by
      calc (N1.card : ℝ) + 1
          ≤ (n : ℝ) / ((s : ℝ) - 1) + (n : ℝ) / ((s : ℝ) - 1) := add_le_add hN1_le h1_le
        _ = 2 * (n : ℝ) / ((s : ℝ) - 1) := by ring
        _ ≤ t4 / K * (n : ℝ) := h2_le_t4
    have hA_eq : A * (n : ℝ) = (1 - τ) * (n : ℝ) - 6 * t4 / K * (n : ℝ) - t4 / K * (n : ℝ) := by
      dsimp only [A]; ring
    have hsum_ub : ((edgeNB H e ∩ Hle).card : ℝ) ≤
        6 * t4 / K * (n : ℝ) + t4 / K * (n : ℝ) + C * (s : ℝ) ^ 2 +
        ((edgeNB H e ∩ W').card : ℝ) := by
      calc ((edgeNB H e ∩ Hle).card : ℝ)
          ≤ (((edgeNB H e ∩ Hle) \ W).card : ℝ) + ((N1.card : ℝ) + 1) + (N2.card : ℝ) +
            ((edgeNB H e ∩ W').card : ℝ) := by linarith only [hcard_cov_R]
        _ ≤ 6 * t4 / K * (n : ℝ) + t4 / K * (n : ℝ) + C * (s : ℝ) ^ 2 +
            ((edgeNB H e ∩ W').card : ℝ) :=
          add_le_add_right (add_le_add (add_le_add h65e hN1_1) hN2_le) _
    have hstrict : (1 - τ) * (n : ℝ) <
        6 * t4 / K * (n : ℝ) + t4 / K * (n : ℝ) + C * (s : ℝ) ^ 2 +
        ((edgeNB H e ∩ W').card : ℝ) := lt_of_lt_of_le h63e hsum_ub
    rw [hA_eq]
    linarith only [hstrict]
  -- Step 4: Equation (6.8)
  have h68 : ∀ f ∈ W', ((edgeNB H f ∩ X).card : ℝ) ≤ B * (s : ℝ) ^ 2 := by
    intro f hfW'
    have hfW : f ∈ W := hW'_sub_W hfW'
    have hnat := card_pairs_le (F := edgeNB H f ∩ X) hlin
      (fun e he => hX_sub_H (Finset.mem_inter.mp he).2)
      (hW'_disj_eStar f hfW')
      (fun e he => by
        have he_nbf : e ∈ edgeNB H f := (Finset.mem_inter.mp he).1
        have heX : e ∈ X := (Finset.mem_inter.mp he).2
        have he_nbes : e ∈ edgeNB H eStar := (Finset.mem_filter.mp (hX_sub_Npre heX)).1
        have h1 : (e ∩ f).Nonempty := by
          rw [Finset.inter_comm]
          exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp he_nbf).2.2
        have h2 : (e ∩ eStar).Nonempty := by
          rw [Finset.inter_comm]
          exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp he_nbes).2.2
        exact ⟨h1, h2⟩)
    have hreal : ((edgeNB H f ∩ X).card : ℝ) ≤ (f.card : ℝ) * (s : ℝ) := by exact_mod_cast hnat
    have hf_le : (f.card : ℝ) ≤ B * (s : ℝ) := (Finset.mem_filter.mp hfW).2
    nlinarith only [hreal, hf_le, hs_pos]
  -- Step 5: Double counting between X and W'
  have hdc : ∑ e ∈ X, ((edgeNB H e ∩ W').card : ℝ) = ∑ f ∈ W', ((edgeNB H f ∩ X).card : ℝ) := by
    exact_mod_cast double_count_edgeNB hX_sub_H hW'_sub_H
  have hlhs_ge : (X.card : ℝ) * (A * (n : ℝ) - C * (s : ℝ) ^ 2) ≤
      ∑ e ∈ X, ((edgeNB H e ∩ W').card : ℝ) := by
    calc (X.card : ℝ) * (A * (n : ℝ) - C * (s : ℝ) ^ 2)
        = ∑ _e ∈ X, (A * (n : ℝ) - C * (s : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ X, ((edgeNB H e ∩ W').card : ℝ) := Finset.sum_le_sum h66
  have hrhs_le : ∑ f ∈ W', ((edgeNB H f ∩ X).card : ℝ) ≤ (W'.card : ℝ) * (B * (s : ℝ) ^ 2) := by
    calc ∑ f ∈ W', ((edgeNB H f ∩ X).card : ℝ)
        ≤ ∑ _f ∈ W', (B * (s : ℝ) ^ 2) := Finset.sum_le_sum h68
      _ = (W'.card : ℝ) * (B * (s : ℝ) ^ 2) := by simp
  have hW'_ineq : (X.card : ℝ) * (A * (n : ℝ) - C * (s : ℝ) ^ 2) ≤
      (W'.card : ℝ) * (B * (s : ℝ) ^ 2) := by linarith
  have hW_ge_add : (W'.card : ℝ) + (X.card : ℝ) ≤ (W.card : ℝ) := by
    have hsub : W' ∪ X ⊆ W := Finset.union_subset hW'_sub_W hX_sub_W
    have hnat : W'.card + X.card ≤ W.card := by
      rw [← Finset.card_union_of_disjoint hW'_disj_X]
      exact Finset.card_le_card hsub
    exact_mod_cast hnat
  have hW_ge : (X.card : ℝ) * A * (n : ℝ) / (B * (s : ℝ) ^ 2) ≤ (W.card : ℝ) := by
    have hBs2_pos : 0 < B * (s : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hBs2_pos]
    have h1 : 0 ≤ (X.card : ℝ) * (B - C) * (s : ℝ) ^ 2 := by
      have : 0 ≤ B - C := by linarith
      positivity
    nlinarith only [hW'_ineq, hW_ge_add, h1, hBs2_pos]
  -- Step 6: Lower bound volume n W
  unfold volume
  have hn_choose_pos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by
    have : 0 < n.choose 2 := Nat.choose_pos hn_ge_2
    exact_mod_cast this
  have hn_choose_le : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have h2R : 2 * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hcast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at hcast
      simpa using hcast
    nlinarith only [h2R, hn_pos]
  have hs_choose_eq : ((s.choose 2 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) / 2 := by
    have h2 : 2 * s.choose 2 = s * (s - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
    have h2R : 2 * ((s.choose 2 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
      have hcast : ((2 * s.choose 2 : ℕ) : ℝ) = ((s * (s - 1) : ℕ) : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s)] at hcast
      simpa using hcast
    linarith
  have hsum_W_ge : (W.card : ℝ) * ((s.choose 2 : ℕ) : ℝ) ≤
      ∑ e ∈ W, ((e.card.choose 2 : ℕ) : ℝ) := by
    calc (W.card : ℝ) * ((s.choose 2 : ℕ) : ℝ)
        = ∑ _e ∈ W, ((s.choose 2 : ℕ) : ℝ) := by simp
      _ ≤ ∑ e ∈ W, ((e.card.choose 2 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro e he
        exact Nat.cast_le.mpr (Nat.choose_le_choose 2 (hHle_ge_s e (hW_sub_Hle he)))
  have hvol_ge1 : (W.card : ℝ) * ((s : ℝ) * ((s : ℝ) - 1)) / (n : ℝ) ^ 2 ≤
      (∑ e ∈ W, ((e.card.choose 2 : ℕ) : ℝ)) / ((n.choose 2 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hn_choose_pos]
    have h1 : (W.card : ℝ) * ((s : ℝ) * ((s : ℝ) - 1) / 2) ≤
        ∑ e ∈ W, ((e.card.choose 2 : ℕ) : ℝ) := by rwa [← hs_choose_eq]
    have hnn : (0 : ℝ) ≤ (W.card : ℝ) * ((s : ℝ) * ((s : ℝ) - 1)) := by positivity
    nlinarith only [hn_choose_le, h1, hnn, show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity]
  have hA_pos : 0 < A := hpos
  have hfactor : A ≤ (1 - τ - 2 * Real.sqrt τ / K) * (1 - 1 / (s : ℝ)) := by
    have h1_s : 1 / (s : ℝ) ≤ t4 / K := by
      rw [div_le_div_iff₀ hs_pos hK_pos]
      have : 2 * K / t4 < (s : ℝ) := by linarith
      have hmul := (div_lt_iff₀ ht4_pos).mp this
      nlinarith only [hmul, hK_pos]
    have hXcoeff_le1 : 1 - τ - 2 * Real.sqrt τ / K ≤ 1 := by
      have : 0 < τ + 2 * Real.sqrt τ / K := by positivity
      linarith
    have hprod : (1 - τ - 2 * Real.sqrt τ / K) * (1 - 1 / (s : ℝ)) =
        (1 - τ - 2 * Real.sqrt τ / K) - (1 - τ - 2 * Real.sqrt τ / K) * (1 / (s : ℝ)) := by ring
    rw [hprod]
    have hsub1 : (1 - τ - 2 * Real.sqrt τ / K) * (1 / (s : ℝ)) ≤ t4 / K := by
      calc (1 - τ - 2 * Real.sqrt τ / K) * (1 / (s : ℝ))
          ≤ 1 * (1 / (s : ℝ)) := mul_le_mul_of_nonneg_right hXcoeff_le1 (by positivity)
        _ = 1 / (s : ℝ) := one_mul _
        _ ≤ t4 / K := h1_s
    have hdiff : 2 * Real.sqrt τ / K + t4 / K ≤ 7 * t4 / K := by
      rw [← add_div, div_le_div_iff_of_pos_right hK_pos]
      linarith
    have hAdef : A = 1 - τ - 7 * t4 / K := rfl
    linarith
  have hvol_ge2 : A ^ 2 / B ≤ (W.card : ℝ) * ((s : ℝ) * ((s : ℝ) - 1)) / (n : ℝ) ^ 2 := by
    have hBs2_nn : 0 ≤ B * (s : ℝ) ^ 2 := mul_nonneg hB_pos.le (sq_nonneg _)
    have hstep1 : (1 - τ - 2 * Real.sqrt τ / K) * (n : ℝ) * A * (n : ℝ) / (B * (s : ℝ) ^ 2) ≤
        (W.card : ℝ) := by
      have hnum : (1 - τ - 2 * Real.sqrt τ / K) * (n : ℝ) * A * (n : ℝ) ≤ (X.card : ℝ) * A * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX_ge hA_pos.le) hn_pos.le
      exact le_trans (div_le_div_of_nonneg_right hnum hBs2_nn) hW_ge
    have hstep2 : ((1 - τ - 2 * Real.sqrt τ / K) * (1 - 1 / (s : ℝ))) * A / B ≤
        (W.card : ℝ) * ((s : ℝ) * ((s : ℝ) - 1)) / (n : ℝ) ^ 2 := by
      have hlhs_eq : ((1 - τ - 2 * Real.sqrt τ / K) * (1 - 1 / (s : ℝ))) * A / B =
          ((1 - τ - 2 * Real.sqrt τ / K) * (n : ℝ) * A * (n : ℝ) / (B * (s : ℝ) ^ 2)) *
          ((s : ℝ) * ((s : ℝ) - 1)) / (n : ℝ) ^ 2 := by
        have hs1 : (1 - 1 / (s : ℝ)) = ((s : ℝ) - 1) / (s : ℝ) := by
          rw [sub_div, div_self hs_pos.ne']
        have hBs2_ne : B * (s : ℝ) ^ 2 ≠ 0 := mul_ne_zero hB_pos.ne' (pow_ne_zero 2 hs_pos.ne')
        have hn2_ne : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_pos.ne'
        rw [hs1, eq_div_iff hn2_ne]
        calc (1 - τ - 2 * Real.sqrt τ / K) * (((s : ℝ) - 1) / (s : ℝ)) * A / B * (n : ℝ) ^ 2
            = (1 - τ - 2 * Real.sqrt τ / K) * (n : ℝ) * A * (n : ℝ) * ((s : ℝ) * ((s : ℝ) - 1)) /
              (B * (s : ℝ) ^ 2) := by
              rw [eq_div_iff hBs2_ne]
              have : ((s : ℝ) - 1) / (s : ℝ) * (s : ℝ) ^ 2 = ((s : ℝ) - 1) * (s : ℝ) := by
                rw [div_mul_eq_mul_div, show ((s : ℝ) - 1) * (s : ℝ) ^ 2 = ((s : ℝ) - 1) * (s : ℝ) * (s : ℝ) by ring,
                  mul_div_cancel_right₀ _ hs_pos.ne']
              have h1 : (1 - τ - 2 * Real.sqrt τ / K) * (((s : ℝ) - 1) / (s : ℝ)) * A / B * (n : ℝ) ^ 2 *
                  (B * (s : ℝ) ^ 2) =
                  (1 - τ - 2 * Real.sqrt τ / K) * A * (n : ℝ) ^ 2 * (B / B) *
                  (((s : ℝ) - 1) / (s : ℝ) * (s : ℝ) ^ 2) := by ring
              rw [h1, div_self hB_pos.ne', this]; ring
          _ = (1 - τ - 2 * Real.sqrt τ / K) * (n : ℝ) * A * (n : ℝ) / (B * (s : ℝ) ^ 2) *
              ((s : ℝ) * ((s : ℝ) - 1)) := by ring
      rw [hlhs_eq]
      have hss_nn : 0 ≤ (s : ℝ) * ((s : ℝ) - 1) := mul_nonneg hs_pos.le hs_sub1_pos.le
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hstep1 hss_nn) (sq_nonneg _)
    have hstep3 : A ^ 2 / B ≤ ((1 - τ - 2 * Real.sqrt τ / K) * (1 - 1 / (s : ℝ))) * A / B := by
      rw [sq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor hA_pos.le) hB_pos.le
    exact le_trans hstep3 hstep2
  exact le_trans hvol_ge2 hvol_ge1

/-- **Lemma 6.2 (Reordering lemma)** of Kang--Kelly--Kühn--Methuku--Osthus,
derived from Proposition 6.3 (`Prop63Statement`). -/
theorem lem62 : Prop63Statement → Lemma62Statement := by
  intro h63 τ K hτ0 hτ1 hK1 hpos
  classical
  set t4 : ℝ := fourthRoot τ
  have ht4_pos : 0 < t4 := fourthRoot_pos hτ0
  have hK_pos : 0 < K := by linarith
  let B0 : ℝ := max 2 (max (1 + 1 / τ) (max (2 * (1 + K * Real.sqrt τ) + 1)
    (max (2 * (1 + K * Real.sqrt τ) / (K ^ 2 * Real.sqrt τ)) (1 + 2 * K / t4))))
  let r10 : ℕ := Nat.ceil B0 + 1
  refine ⟨r10, by omega, ?_⟩
  intro r1 hr1 V _ _ H hlin hcardH
  by_cases hHne : H.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hHne
    subst hHne
    refine ⟨fun _ _ => False, ⟨by simp, by simp, by simp⟩, Or.inl (by simp)⟩
  set n : ℕ := Fintype.card V
  have hr1_gt_B0 : B0 < (r1 : ℝ) := by
    have hceil : B0 ≤ (Nat.ceil B0 : ℝ) := Nat.le_ceil B0
    have h1 : (r10 : ℝ) ≤ (r1 : ℝ) := Nat.cast_le.mpr hr1
    have h2 : (Nat.ceil B0 : ℝ) + 1 = (r10 : ℝ) := by push_cast [r10]; rfl
    linarith
  have hr1_bounds : (2 : ℝ) < (r1 : ℝ) ∧ 1 + 1 / τ < (r1 : ℝ) ∧
      2 * (1 + K * Real.sqrt τ) + 1 < (r1 : ℝ) ∧
      2 * (1 + K * Real.sqrt τ) / (K ^ 2 * Real.sqrt τ) < (r1 : ℝ) ∧
      1 + 2 * K / t4 < (r1 : ℝ) := by
    simpa only [B0, max_lt_iff] using hr1_gt_B0
  obtain ⟨hr1_2, hr1_tau, hr1_2C1, hr1_Cdiv, hr1_2K⟩ := hr1_bounds
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    obtain ⟨e0, he0⟩ := hHne
    have h2 : 2 ≤ r1 := by exact_mod_cast hr1_2.le
    have : 2 ≤ n := le_trans h2 (le_trans (hcardH e0 he0) (Finset.card_le_univ e0))
    exact_mod_cast (by omega : 0 < n)
  let Valid (r : Finset V → Finset V → Prop) (eStar : Finset V) : Prop :=
    IsLinearOrderOn H r ∧ eStar ∈ H ∧
    (∀ f ∈ H, r eStar f → f ≠ eStar → (dPre H r f : ℝ) ≤ (1 - τ) * (n : ℝ)) ∧
    (∀ e ∈ H, ∀ f ∈ H, (f = e ∨ r f e) → (e = eStar ∨ r e eStar) → e.card ≤ f.card)
  let Hle (r : Finset V → Finset V → Prop) (eStar : Finset V) : Finset (Finset V) :=
    H.filter (fun f => f = eStar ∨ r f eStar)
  have hex_valid : ∃ k : ℕ, ∃ r eStar, Valid r eStar ∧ (Hle r eStar).card = k := by
    obtain ⟨r0, hr0, hdec⟩ := exists_decreasing_card_order H
    obtain ⟨e0, he0, hmax⟩ := exists_max_of_isLinearOrderOn hr0 (Finset.Subset.refl H) hHne
    refine ⟨(Hle r0 e0).card, r0, e0, ⟨hr0, he0, ?_, ?_⟩, rfl⟩
    · intro f hf h0f hne
      rcases hmax f hf with rfl | hf0
      · exact absurd rfl hne
      · exact absurd (hr0.2.1 e0 he0 f hf e0 he0 h0f hf0) (hr0.1 e0 he0)
    · intro e he f hf hfe _
      rcases hfe with rfl | hfe'
      · exact le_rfl
      · exact hdec e he f hf hfe'
  set kmin := Nat.find hex_valid
  obtain ⟨r, eStar, ⟨hr, heStar, hO1, hO2⟩, hkmin0⟩ := Nat.find_spec hex_valid
  have hkmin : (Hle r eStar).card = kmin := hkmin0
  have hmin : ∀ r' eStar', Valid r' eStar' → kmin ≤ (Hle r' eStar').card := by
    intro r' eStar' hv
    exact Nat.find_min' hex_valid ⟨r', eStar', hv, rfl⟩
  have heStar_in_Hle : eStar ∈ Hle r eStar := by
    simp [Hle, heStar]
  have hkmin_pos : 1 ≤ kmin := by
    rw [← hkmin]
    exact Finset.card_pos.mpr ⟨eStar, heStar_in_Hle⟩
  -- Case 1: kmin = 1 => (6.2:a)
  by_cases hk1 : kmin = 1
  · refine ⟨r, hr, Or.inl ?_⟩
    intro f hf
    by_cases hfe : f = eStar
    · rw [hfe]
      have h0 : dPre H r eStar = 0 := by
        unfold dPre
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_not_mem]
        intro g hg
        rw [Finset.mem_filter] at hg
        have hgH : g ∈ H := (Finset.mem_filter.mp hg.1).1
        have hgne : g ≠ eStar := (Finset.mem_filter.mp hg.1).2.1
        have hgHle : g ∈ Hle r eStar := Finset.mem_filter.mpr ⟨hgH, Or.inr hg.2⟩
        have h2 : 2 ≤ (Hle r eStar).card := by
          calc 2 = ({g, eStar} : Finset (Finset V)).card := (Finset.card_pair hgne).symm
            _ ≤ (Hle r eStar).card := Finset.card_le_card (by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption)
        omega
      rw [h0]
      simp only [Nat.cast_zero]
      have : (0 : ℝ) < 1 - τ := by linarith
      nlinarith
    · rcases hr.2.2 f hf eStar heStar hfe with hfe' | hef'
      · have hfHle : f ∈ Hle r eStar := Finset.mem_filter.mpr ⟨hf, Or.inr hfe'⟩
        have h2 : 2 ≤ (Hle r eStar).card := by
          calc 2 = ({f, eStar} : Finset (Finset V)).card := (Finset.card_pair hfe).symm
            _ ≤ (Hle r eStar).card := Finset.card_le_card (by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption)
        omega
      · exact hO1 f hf hef' hfe
  -- Case 2: kmin ≥ 2 => (6.2:b)
  have hdPre_eStar : (1 - τ) * (n : ℝ) < (dPre H r eStar : ℝ) := by
    by_contra hle_d
    push_neg at hle_d
    have herase_ne : ((Hle r eStar).erase eStar).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem heStar_in_Hle, hkmin]
      omega
    have herase_sub : (Hle r eStar).erase eStar ⊆ H := fun x hx =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
    obtain ⟨ePrev, hePrev_mem, hePrev_max⟩ :=
      exists_max_of_isLinearOrderOn hr herase_sub herase_ne
    have hePrev_H : ePrev ∈ H := herase_sub hePrev_mem
    have hePrev_ne : ePrev ≠ eStar := Finset.ne_of_mem_erase hePrev_mem
    have hePrev_lt : r ePrev eStar :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hePrev_mem)).2.resolve_left hePrev_ne
    have hv_prev : Valid r ePrev := by
      refine ⟨hr, hePrev_H, ?_, ?_⟩
      · intro f hf hpf hne
        by_cases hfe : f = eStar
        · rw [hfe]; exact hle_d
        · rcases hr.2.2 eStar heStar f hf (Ne.symm hfe) with hef | hfe'
          · exact hO1 f hf hef hfe
          · have hf_er : f ∈ (Hle r eStar).erase eStar :=
              Finset.mem_erase.mpr ⟨hfe, Finset.mem_filter.mpr ⟨hf, Or.inr hfe'⟩⟩
            rcases hePrev_max f hf_er with rfl | hfp
            · exact absurd rfl hne
            · exact absurd (hr.2.1 ePrev hePrev_H f hf ePrev hePrev_H hpf hfp) (hr.1 ePrev hePrev_H)
      · intro e he f hf hfe hep
        apply hO2 e he f hf hfe
        rcases hep with rfl | hep'
        · exact Or.inr hePrev_lt
        · exact Or.inr (hr.2.1 e he ePrev hePrev_H eStar heStar hep' hePrev_lt)
    have hsub_lt : (Hle r ePrev).card < kmin := by
      rw [← hkmin]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro f hf
        rw [Finset.mem_filter] at hf ⊢
        refine ⟨hf.1, ?_⟩
        rcases hf.2 with rfl | hfp
        · exact Or.inr hePrev_lt
        · exact Or.inr (hr.2.1 f hf.1 ePrev hePrev_H eStar heStar hfp hePrev_lt)
      · intro heq
        have : eStar ∈ Hle r ePrev := heq ▸ heStar_in_Hle
        rw [Finset.mem_filter] at this
        rcases this.2 with h1 | h2
        · exact hePrev_ne h1.symm
        · exact hr.1 eStar heStar (hr.2.1 eStar heStar ePrev hePrev_H eStar heStar h2 hePrev_lt)
    have := hmin r ePrev hv_prev
    omega
  have h63_nb : ∀ e ∈ (edgeNB H eStar).filter (fun f => r f eStar),
      (1 - τ) * (n : ℝ) < ((edgeNB H e ∩ Hle r eStar).card : ℝ) := by
    intro e he
    by_contra hle_nb
    push_neg at hle_nb
    have he_nb : e ∈ edgeNB H eStar := (Finset.mem_filter.mp he).1
    have hre : r e eStar := (Finset.mem_filter.mp he).2
    have heH : e ∈ H := (Finset.mem_filter.mp he_nb).1
    have hene : e ≠ eStar := (Finset.mem_filter.mp he_nb).2.1
    let r' := moveAfter r eStar e
    have hr' : IsLinearOrderOn H r' := moveAfter_isLinearOrderOn hr heStar
    have hHle' : Hle r' eStar = (Hle r eStar).erase e := by
      ext f
      simp only [Hle, Finset.mem_filter, Finset.mem_erase, r', moveAfter]
      by_cases hfe : f = e
      · rw [hfe]
        simp [hene, hr.1 eStar heStar]
      · simp [hfe, hene.symm]
    have hv' : Valid r' eStar := by
      refine ⟨hr', heStar, ?_, ?_⟩
      · intro f hf hsf hne
        by_cases hfe : f = e
        · rw [hfe]
          have hd : dPre H r' e = (edgeNB H e ∩ Hle r eStar).card := by
            unfold dPre
            congr 1
            ext g
            simp only [Finset.mem_filter, Finset.mem_inter, Hle, r', moveAfter]
            constructor
            · rintro ⟨hg1, hg2⟩
              have hgne : g ≠ e := (Finset.mem_filter.mp hg1).2.1
              have hgH : g ∈ H := (Finset.mem_filter.mp hg1).1
              simp only [hgne, ↓reduceIte] at hg2
              exact ⟨hg1, hgH, hg2⟩
            · rintro ⟨hg1, _, hg2⟩
              have hgne : g ≠ e := (Finset.mem_filter.mp hg1).2.1
              exact ⟨hg1, by simp [hgne, hg2]⟩
          rw [hd]
          exact hle_nb
        · have hsf_r : r eStar f := by
            simpa [r', moveAfter, hene.symm, hfe] using hsf
          have hd : dPre H r' f = dPre H r f := by
            unfold dPre
            congr 1
            ext g
            simp only [Finset.mem_filter, r', moveAfter]
            by_cases hge : g = e
            · rw [hge]
              simp only [hfe, ↓reduceIte]
              constructor
              · rintro ⟨hg1, _⟩
                exact ⟨hg1, hr.2.1 e heH eStar heStar f hf hre hsf_r⟩
              · rintro ⟨hg1, _⟩
                exact ⟨hg1, hsf_r⟩
            · simp [hge, hfe]
          rw [hd]
          exact hO1 f hf hsf_r hne
      · intro a ha b hb hba hae
        have ha_mem : a ∈ (Hle r eStar).erase e := by
          rw [← hHle']
          exact Finset.mem_filter.mpr ⟨ha, hae⟩
        have hane : a ≠ e := Finset.ne_of_mem_erase ha_mem
        have hae_r : a = eStar ∨ r a eStar := by
          simpa [r', moveAfter, hane, hene.symm] using hae
        have hbne : b ≠ e := by
          intro hbe
          rw [hbe] at hba
          rcases hba with h1 | h2
          · exact hane h1.symm
          · simp only [r', moveAfter, hane, ↓reduceIte] at h2
            rcases hae_r with haes | h3
            · rw [haes] at h2
              exact hr.1 eStar heStar h2
            · exact hr.1 eStar heStar (hr.2.1 eStar heStar a ha eStar heStar h2 h3)
        have hba_r : b = a ∨ r b a := by
          simpa [r', moveAfter, hbne, hane] using hba
        exact hO2 a ha b hb hba_r hae_r
    have he_in_Hle : e ∈ Hle r eStar := Finset.mem_filter.mpr ⟨heH, Or.inr hre⟩
    have hlt_card : (Hle r' eStar).card < kmin := by
      rw [hHle', Finset.card_erase_of_mem he_in_Hle, hkmin]
      omega
    have := hmin r' eStar hv'
    omega
  set B : ℝ := 1 + 3 * t4 * K ^ 4
  have hB_gt1 : 1 < B := by
    have : 0 < 3 * t4 * K ^ 4 := by positivity
    have hBdef : B = 1 + 3 * t4 * K ^ 4 := rfl
    linarith
  set W : Finset (Finset V) := (Hle r eStar).filter (fun f => (f.card : ℝ) ≤ B * (eStar.card : ℝ))
  have hW_sub_Hle : W ⊆ Hle r eStar := Finset.filter_subset _ _
  have hW_sub_H : W ⊆ H := fun f hf => (Finset.mem_filter.mp (hW_sub_Hle hf)).1
  have heStar_in_W : eStar ∈ W := by
    rw [Finset.mem_filter]
    refine ⟨heStar_in_Hle, ?_⟩
    have : (0 : ℝ) ≤ (eStar.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨r, hr, Or.inr ⟨W, hW_sub_H, ⟨eStar, heStar_in_W⟩, ?_, ?_, eStar, heStar_in_W, ?_, hO1, hO2⟩⟩
  · intro e he f hf
    have he_le : (e.card : ℝ) ≤ B * (eStar.card : ℝ) := (Finset.mem_filter.mp he).2
    have hf_ge : (eStar.card : ℝ) ≤ (f.card : ℝ) := by
      have hf_Hle := Finset.mem_filter.mp (hW_sub_Hle hf)
      exact Nat.cast_le.mpr (hO2 eStar heStar f hf_Hle.1 hf_Hle.2 (Or.inl rfl))
    nlinarith
  · exact volume_W_ge h63 hτ0 hτ1 hK1 hpos hr1_2 hr1_tau hr1_2C1 hr1_Cdiv hr1_2K
      hlin hcardH heStar hO2 hdPre_eStar h63_nb
  · intro f hf
    exact (Finset.mem_filter.mp (hW_sub_Hle hf)).2

end ErdosFaberLovasz.Impl.Thm61.Lem62
