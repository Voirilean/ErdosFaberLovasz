import Mathlib
import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Thm61Tools

/-!
# Assembly of Theorem 6.1

This module proves Theorem 6.1 (`Chain P61`) from Lemma 5.1, the Reordering Lemma 6.2,
Corollary 6.5, and Propositions 6.8, 6.9, and 6.10, following Section 6.3 (pp. 18--21) of
Kang--Kelly--Kühn--Methuku--Osthus.
-/

namespace ErdosFaberLovasz.Impl.Thm61.Asm61

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Thm61Tools
open scoped BigOperators

section BasicRealHelpers

lemma fourthRoot_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ fourthRoot a :=
  Real.rpow_nonneg ha _

lemma fourthRoot_pow_four {a : ℝ} (ha : 0 ≤ a) : (fourthRoot a) ^ 4 = a := by
  unfold fourthRoot
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

lemma fourthRoot_le_of_le_pow_four {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b ^ 4) :
    fourthRoot a ≤ b := by
  have h1 : (fourthRoot a) ^ 4 ≤ b ^ 4 := by
    rw [fourthRoot_pow_four ha]
    exact h
  exact le_of_pow_le_pow_left₀ (by norm_num) hb h1

lemma fourthRoot_le_one {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : fourthRoot a ≤ 1 :=
  fourthRoot_le_of_le_pow_four ha zero_le_one (by simpa using ha1)

end BasicRealHelpers

section VolumeHelpers

lemma nat_cast_sub_ge (a b : ℕ) : (a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · have hle : a ≤ b := le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]
    have hR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hle
    linarith

lemma isLinearHypergraph_subset {V : Type} [DecidableEq V] {H A : Finset (Finset V)}
    (hH : IsLinearHypergraph H) (hA : A ⊆ H) : IsLinearHypergraph A :=
  fun _ _ he hf hne => hH (hA he) (hA hf) hne

lemma volume_mono {V : Type} {A B : Finset (Finset V)} (n : ℕ) (hAB : A ⊆ B) :
    volume n A ≤ volume n B := by
  unfold volume
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum_of_subset_of_nonneg hAB
  intro _ _ _
  exact Nat.cast_nonneg _

lemma volume_union_of_disjoint {V : Type} [DecidableEq V] {A B : Finset (Finset V)} (n : ℕ)
    (hAB : Disjoint A B) :
    volume n (A ∪ B) = volume n A + volume n B := by
  unfold volume
  rw [Finset.sum_union hAB, add_div]

lemma sum_choose_two_le {V : Type} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}
    (hH : IsLinearHypergraph H) :
    ∑ e ∈ H, e.card.choose 2 ≤ (Fintype.card V).choose 2 := by
  have hdisj : Set.PairwiseDisjoint (H : Set (Finset V)) (fun e => e.powersetCard 2) := by
    intro e he f hf hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpe hpf
    rw [Finset.mem_powersetCard] at hpe hpf
    have hsub : p ⊆ e ∩ f := Finset.subset_inter hpe.1 hpf.1
    have hcard : 2 ≤ (e ∩ f).card := by
      rw [← hpe.2]
      exact Finset.card_le_card hsub
    have hlin := hH he hf hne
    omega
  calc
    ∑ e ∈ H, e.card.choose 2
      = ∑ e ∈ H, (e.powersetCard 2).card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.card_powersetCard]
    _ = (H.biUnion (fun e => e.powersetCard 2)).card := by
          rw [Finset.card_biUnion hdisj]
    _ ≤ ((Finset.univ : Finset V).powersetCard 2).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_biUnion] at hp
          rcases hp with ⟨e, _, hpe⟩
          rw [Finset.mem_powersetCard] at hpe ⊢
          exact ⟨Finset.subset_univ _, hpe.2⟩
    _ = (Fintype.card V).choose 2 := by
          rw [Finset.card_powersetCard, Finset.card_univ]

lemma volume_le_one {V : Type} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {n : ℕ}
    (hnV : Fintype.card V = n) (hn : 2 ≤ n) (hH : IsLinearHypergraph H) :
    volume n H ≤ 1 := by
  unfold volume
  have hpos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  rw [div_le_one hpos]
  have hsum := sum_choose_two_le hH
  rw [hnV] at hsum
  exact_mod_cast hsum

lemma volume_add_le_one_of_disjoint {V : Type} [Fintype V] [DecidableEq V]
    {H A B : Finset (Finset V)} {n : ℕ}
    (hnV : Fintype.card V = n) (hn : 2 ≤ n) (hH : IsLinearHypergraph H)
    (hA : A ⊆ H) (hB : B ⊆ H) (hAB : Disjoint A B) :
    volume n A + volume n B ≤ 1 := by
  rw [← volume_union_of_disjoint n hAB]
  exact volume_le_one hnV hn (isLinearHypergraph_subset hH (Finset.union_subset hA hB))

lemma volume_ge_of_min_size {V : Type} {A : Finset (Finset V)} {n r : ℕ}
    (hmin : ∀ e ∈ A, r ≤ e.card) :
    ((A.card : ℝ) * ((r.choose 2 : ℕ) : ℝ)) / ((n.choose 2 : ℕ) : ℝ) ≤ volume n A := by
  unfold volume
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    (A.card : ℝ) * ((r.choose 2 : ℕ) : ℝ)
      = ∑ _e ∈ A, ((r.choose 2 : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ A, ((e.card.choose 2 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro e he
        exact_mod_cast Nat.choose_le_choose 2 (hmin e he)

lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  have h : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
  exact Nat.mul_div_cancel' h

lemma two_mul_choose_two_real {m : ℕ} (hm : 1 ≤ m) :
    2 * ((m.choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  have hc : 2 * m.choose 2 = m * (m - 1) := two_mul_choose_two m
  have hcR : ((2 * m.choose 2 : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast [hm] at hcR
  exact hcR

lemma huge_card_bound {V : Type} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {n : ℕ} {β : ℝ}
    (hnV : Fintype.card V = n) (hβ : 0 < β) (hn : 8 / β ≤ (n : ℝ))
    (hH : IsLinearHypergraph H) :
    ((H.filter (fun e => β * (n : ℝ) / 4 ≤ (e.card : ℝ))).card : ℝ) ≤ 32 / β ^ 2 := by
  set Hh := H.filter (fun e => β * (n : ℝ) / 4 ≤ (e.card : ℝ))
  have hsum : ∑ e ∈ Hh, e.card.choose 2 ≤ n.choose 2 := by
    rw [← hnV]
    exact sum_choose_two_le (isLinearHypergraph_subset hH (Finset.filter_subset _ _))
  have hsumR : ∑ e ∈ Hh, (2 * (e.card.choose 2 : ℝ)) ≤ (n : ℝ) ^ 2 := by
    have h1 : (∑ e ∈ Hh, (2 * e.card.choose 2) : ℕ) ≤ 2 * n.choose 2 := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left 2 hsum
    have h2 : 2 * n.choose 2 ≤ n * n := by
      rw [two_mul_choose_two]
      exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have h3 : (∑ e ∈ Hh, (2 * e.card.choose 2) : ℕ) ≤ n * n := le_trans h1 h2
    have h3R : ((∑ e ∈ Hh, (2 * e.card.choose 2) : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
      exact_mod_cast h3
    simpa [Nat.cast_sum, Nat.cast_mul, sq] using h3R
  have hterm : ∀ e ∈ Hh, β ^ 2 * (n : ℝ) ^ 2 / 32 ≤ 2 * (e.card.choose 2 : ℝ) := by
    intro e he
    have hge : β * (n : ℝ) / 4 ≤ (e.card : ℝ) := (Finset.mem_filter.mp he).2
    have hbn : 2 ≤ β * (n : ℝ) / 4 := by
      have : 8 ≤ (n : ℝ) * β := (div_le_iff₀ hβ).mp hn
      linarith
    have he2 : (2 : ℝ) ≤ (e.card : ℝ) := le_trans hbn hge
    have he1 : 1 ≤ e.card := by
      have : (1 : ℝ) ≤ (e.card : ℝ) := by linarith
      exact_mod_cast this
    rw [two_mul_choose_two_real he1]
    have hsub : β * (n : ℝ) / 8 ≤ (e.card : ℝ) - 1 := by linarith
    have hmul : (β * (n : ℝ) / 4) * (β * (n : ℝ) / 8) ≤ (e.card : ℝ) * ((e.card : ℝ) - 1) := by
      nlinarith
    linarith
  have hlower : (Hh.card : ℝ) * (β ^ 2 * (n : ℝ) ^ 2 / 32) ≤ (n : ℝ) ^ 2 := by
    calc
      (Hh.card : ℝ) * (β ^ 2 * (n : ℝ) ^ 2 / 32)
        = ∑ _e ∈ Hh, (β ^ 2 * (n : ℝ) ^ 2 / 32) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ Hh, (2 * (e.card.choose 2 : ℝ)) := Finset.sum_le_sum hterm
      _ ≤ (n : ℝ) ^ 2 := hsumR
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) hβ) hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hβ2_pos : (0 : ℝ) < β ^ 2 := sq_pos_of_pos hβ
  rw [le_div_iff₀ hβ2_pos]
  nlinarith

end VolumeHelpers

section OrderHelpers

lemma isLinearOrderOn_subset {V : Type} {H A : Finset (Finset V)} {r : Finset V → Finset V → Prop}
    (hr : IsLinearOrderOn H r) (hA : A ⊆ H) : IsLinearOrderOn A r :=
  ⟨fun e he => hr.1 e (hA he),
   fun e he f hf g hg => hr.2.1 e (hA he) f (hA hf) g (hA hg),
   fun e he f hf hne => hr.2.2 e (hA he) f (hA hf) hne⟩

lemma exists_linearOrderOn {V : Type} (H : Finset (Finset V)) :
    ∃ r : Finset V → Finset V → Prop, IsLinearOrderOn H r := by
  classical
  let e : {x // x ∈ H} ≃ Fin H.card := H.equivFin
  refine ⟨fun x y => ∃ (hx : x ∈ H) (hy : y ∈ H), (e ⟨x, hx⟩).val < (e ⟨y, hy⟩).val, ?_, ?_, ?_⟩
  · intro x _ ⟨_, _, hlt⟩
    exact lt_irrefl _ hlt
  · intro x _ y _ z _ ⟨hx, hy, h1⟩ ⟨_, hz, h2⟩
    exact ⟨hx, hz, lt_trans h1 h2⟩
  · intro x hx y hy hne
    have hne' : e ⟨x, hx⟩ ≠ e ⟨y, hy⟩ := by
      intro h
      have := e.injective h
      exact hne (congrArg Subtype.val this)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hgt
    · exact Or.inl ⟨hx, hy, hlt⟩
    · exact Or.inr ⟨hy, hx, hgt⟩

lemma exists_min_in_linearOrder {V : Type} [DecidableEq V] {H W : Finset (Finset V)}
    {r : Finset V → Finset V → Prop}
    (hr : IsLinearOrderOn H r) (hW : W ⊆ H) (hne : W.Nonempty) :
    ∃ fStar ∈ W, ∀ e ∈ W, e = fStar ∨ r fStar e := by
  induction W using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have hsH : s ⊆ H := Finset.Subset.trans (Finset.subset_insert a s) hW
      rcases ih hsH hs with ⟨m, hm, hmin⟩
      have haH : a ∈ H := hW (Finset.mem_insert_self a s)
      have hmH : m ∈ H := hsH hm
      have hne_am : a ≠ m := fun h => ha (h ▸ hm)
      rcases hr.2.2 a haH m hmH hne_am with ham | hma
      · refine ⟨a, Finset.mem_insert_self a s, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | hes
        · exact Or.inl rfl
        · rcases hmin e hes with rfl | hme
          · exact Or.inr ham
          · exact Or.inr (hr.2.1 a haH m hmH e (hsH hes) ham hme)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with rfl | hes
        · exact Or.inr hma
        · exact hmin e hes
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      refine ⟨a, Finset.mem_singleton_self a, fun e he => ?_⟩
      exact Or.inl (Finset.mem_singleton.mp he)

def orderConcat {V : Type} (A : Finset (Finset V)) (rA rB : Finset V → Finset V → Prop)
    (e f : Finset V) : Prop :=
  (e ∈ A ∧ f ∈ A ∧ rA e f) ∨ (e ∈ A ∧ f ∉ A) ∨ (e ∉ A ∧ f ∉ A ∧ rB e f)

lemma isLinearOrderOn_concat {V : Type} [DecidableEq V] {A B : Finset (Finset V)}
    {rA rB : Finset V → Finset V → Prop}
    (hrA : IsLinearOrderOn A rA) (hrB : IsLinearOrderOn B rB) :
    IsLinearOrderOn (A ∪ B) (orderConcat A rA rB) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he h
    rcases h with ⟨heA, _, h1⟩ | ⟨heA, hneA⟩ | ⟨hneA, _, h2⟩
    · exact hrA.1 e heA h1
    · exact hneA heA
    · have heB : e ∈ B := (Finset.mem_union.mp he).resolve_left hneA
      exact hrB.1 e heB h2
  · intro e he f hf g hg hef hfg
    rcases hef with ⟨heA, hfA, h1⟩ | ⟨heA, hfnA⟩ | ⟨henA, hfnA, h1⟩
    · rcases hfg with ⟨_, hgA, h2⟩ | ⟨_, hgnA⟩ | ⟨hfnA, _, _⟩
      · exact Or.inl ⟨heA, hgA, hrA.2.1 e heA f hfA g hgA h1 h2⟩
      · exact Or.inr (Or.inl ⟨heA, hgnA⟩)
      · exact absurd hfA hfnA
    · rcases hfg with ⟨hfA, _, _⟩ | ⟨hfA, _⟩ | ⟨_, hgnA, _⟩
      · exact absurd hfA hfnA
      · exact absurd hfA hfnA
      · exact Or.inr (Or.inl ⟨heA, hgnA⟩)
    · rcases hfg with ⟨hfA, _, _⟩ | ⟨hfA, _⟩ | ⟨_, hgnA, h2⟩
      · exact absurd hfA hfnA
      · exact absurd hfA hfnA
      · have heB : e ∈ B := (Finset.mem_union.mp he).resolve_left henA
        have hfB : f ∈ B := (Finset.mem_union.mp hf).resolve_left hfnA
        have hgB : g ∈ B := (Finset.mem_union.mp hg).resolve_left hgnA
        exact Or.inr (Or.inr ⟨henA, hgnA, hrB.2.1 e heB f hfB g hgB h1 h2⟩)
  · intro e he f hf hne
    by_cases heA : e ∈ A <;> by_cases hfA : f ∈ A
    · rcases hrA.2.2 e heA f hfA hne with h | h
      · exact Or.inl (Or.inl ⟨heA, hfA, h⟩)
      · exact Or.inr (Or.inl ⟨hfA, heA, h⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨heA, hfA⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hfA, heA⟩))
    · have heB : e ∈ B := (Finset.mem_union.mp he).resolve_left heA
      have hfB : f ∈ B := (Finset.mem_union.mp hf).resolve_left hfA
      rcases hrB.2.2 e heB f hfB hne with h | h
      · exact Or.inl (Or.inr (Or.inr ⟨heA, hfA, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hfA, heA, h⟩))

lemma dPre_concat_left {V : Type} [DecidableEq V] {A B : Finset (Finset V)}
    {rA rB : Finset V → Finset V → Prop} {e : Finset V} (heA : e ∈ A) :
    dPre (A ∪ B) (orderConcat A rA rB) e = dPre A rA e := by
  classical
  unfold dPre edgeNB
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_union, orderConcat]
  constructor
  · rintro ⟨⟨_, hne, hint⟩, ⟨hfA, _, hlt⟩ | ⟨_, henA⟩ | ⟨_, henA, _⟩⟩
    · exact ⟨⟨hfA, hne, hint⟩, hlt⟩
    · exact absurd heA henA
    · exact absurd heA henA
  · rintro ⟨⟨hfA, hne, hint⟩, hlt⟩
    exact ⟨⟨Or.inl hfA, hne, hint⟩, Or.inl ⟨hfA, heA, hlt⟩⟩

lemma dPre_concat_right {V : Type} [DecidableEq V] {A B : Finset (Finset V)}
    {rA rB : Finset V → Finset V → Prop}
    (hAB : Disjoint A B) {e : Finset V} (heB : e ∈ B) :
    dPre (A ∪ B) (orderConcat A rA rB) e = (edgeNB A e).card + dPre B rB e := by
  classical
  have henA : e ∉ A := Finset.disjoint_right.mp hAB heB
  unfold dPre edgeNB
  have hdisj : Disjoint (A.filter (fun f => f ≠ e ∧ e ∩ f ≠ ∅))
      ((B.filter (fun f => f ≠ e ∧ e ∩ f ≠ ∅)).filter (fun f => rB f e)) := by
    rw [Finset.disjoint_left]
    intro f hfA hfB
    exact Finset.disjoint_left.mp hAB (Finset.mem_filter.mp hfA).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hfB).1).1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_union, orderConcat]
  constructor
  · rintro ⟨⟨hfA | hfB, hne, hint⟩, ⟨_, heA, _⟩ | ⟨hfA', _⟩ | ⟨hfnA, _, hlt⟩⟩
    · exact absurd heA henA
    · exact Or.inl ⟨hfA', hne, hint⟩
    · exact absurd hfA hfnA
    · exact absurd heA henA
    · exact Or.inl ⟨hfA', hne, hint⟩
    · exact Or.inr ⟨⟨hfB, hne, hint⟩, hlt⟩
  · rintro (⟨hfA, hne, hint⟩ | ⟨⟨hfB, hne, hint⟩, hlt⟩)
    · exact ⟨⟨Or.inl hfA, hne, hint⟩, Or.inr (Or.inl ⟨hfA, henA⟩)⟩
    · have hfnA : f ∉ A := Finset.disjoint_right.mp hAB hfB
      exact ⟨⟨Or.inr hfB, hne, hint⟩, Or.inr (Or.inr ⟨hfnA, henA, hlt⟩)⟩

lemma dPre_subset {V : Type} [DecidableEq V] {A H : Finset (Finset V)}
    {r : Finset V → Finset V → Prop} (hAH : A ⊆ H) (e : Finset V) :
    dPre A r e ≤ dPre H r e := by
  classical
  unfold dPre edgeNB
  apply Finset.card_le_card
  intro f hf
  simp only [Finset.mem_filter] at hf ⊢
  exact ⟨⟨hAH hf.1.1, hf.1.2⟩, hf.2⟩

lemma dPre_le_card {V : Type} [DecidableEq V] (H : Finset (Finset V))
    (r : Finset V → Finset V → Prop) (e : Finset V) :
    dPre H r e ≤ H.card := by
  classical
  unfold dPre edgeNB
  exact le_trans (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)

lemma edgeNB_le_card {V : Type} [DecidableEq V] (H : Finset (Finset V)) (e : Finset V) :
    (edgeNB H e).card ≤ H.card := by
  unfold edgeNB
  exact Finset.card_filter_le _ _

lemma edgeNB_subset {V : Type} [DecidableEq V] {A H : Finset (Finset V)} (hAH : A ⊆ H)
    (e : Finset V) : edgeNB A e ⊆ edgeNB H e := by
  intro f hf
  simp only [edgeNB, Finset.mem_filter] at hf ⊢
  exact ⟨hAH hf.1, hf.2⟩

lemma edgeNB_union {V : Type} [DecidableEq V] (A B : Finset (Finset V)) (e : Finset V) :
    edgeNB (A ∪ B) e = edgeNB A e ∪ edgeNB B e := by
  ext f
  simp only [edgeNB, Finset.mem_filter, Finset.mem_union]
  tauto

lemma dPre_split_preceding {V : Type} [DecidableEq V] {H A B : Finset (Finset V)}
    {r : Finset V → Finset V → Prop} (hH : H = A ∪ B) (hAB : Disjoint A B)
    (hprec : ∀ a ∈ A, ∀ b ∈ B, r a b) {e : Finset V} (heB : e ∈ B) :
    (edgeNB A e).card + dPre B r e = dPre H r e := by
  classical
  unfold dPre
  have hdisj : Disjoint (edgeNB A e) ((edgeNB B e).filter (fun f => r f e)) := by
    rw [Finset.disjoint_left]
    intro f hfA hfB
    exact Finset.disjoint_left.mp hAB (Finset.mem_filter.mp hfA).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hfB).1).1
  rw [← Finset.card_union_of_disjoint hdisj, hH]
  congr 1
  ext f
  simp only [edgeNB, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hfA, hne, hint⟩ | ⟨⟨hfB, hne, hint⟩, hlt⟩)
    · exact ⟨⟨Or.inl hfA, hne, hint⟩, hprec f hfA e heB⟩
    · exact ⟨⟨Or.inr hfB, hne, hint⟩, hlt⟩
  · rintro ⟨⟨hfA | hfB, hne, hint⟩, hlt⟩
    · exact Or.inl ⟨hfA, hne, hint⟩
    · exact Or.inr ⟨⟨hfB, hne, hint⟩, hlt⟩

end OrderHelpers

section ColouringHelpers

lemma chromaticIndex_le_of_colourIndexAtMost {V : Type} [DecidableEq V] {S : Finset (Finset V)}
    {x : ℝ} (h : ColourIndexAtMost S x) : (chromaticIndex S : ℝ) ≤ x := by
  rcases h with ⟨m, hmx, φ, hφ⟩
  have hm : chromaticIndex S ≤ m := Nat.sInf_le ⟨φ, hφ⟩
  exact le_trans (Nat.cast_le.mpr hm) hmx

def castColouring {V : Type} {S : Finset (Finset V)} {m : ℕ} (φ : {e // e ∈ S} → ℕ)
    (hbound : ∀ e, φ e < m) (e : {e // e ∈ S}) : Fin m :=
  ⟨φ e, hbound e⟩

lemma isProperColouring_cast {V : Type} [DecidableEq V] {S : Finset (Finset V)} {m : ℕ}
    {φ : {e // e ∈ S} → ℕ} (hbound : ∀ e, φ e < m) (hprop : IsProperColouringGen S φ) :
    IsProperColouring S (castColouring φ hbound) := by
  intro e f hne hint hEq
  exact hprop e f hne hint (congrArg Fin.val hEq)

lemma classCard_cast {V : Type} {S : Finset (Finset V)} {m : ℕ} {φ : {e // e ∈ S} → ℕ}
    (hbound : ∀ e, φ e < m) (c : Fin m) :
    classCard S (castColouring φ hbound) c = classCardGen S φ c.val := by
  unfold classCard classCardGen castColouring
  congr 1
  ext e
  simp [Fin.ext_iff]

lemma cover_cast {V : Type} [DecidableEq V] {S : Finset (Finset V)} {m : ℕ} {φ : {e // e ∈ S} → ℕ}
    (hbound : ∀ e, φ e < m) (c : Fin m) :
    cover S (castColouring φ hbound) c = coverGen S φ c.val := by
  unfold cover coverGen castColouring
  congr 1
  ext e
  simp [Fin.ext_iff]

lemma isAlphaBounded_cast {V : Type} [DecidableEq V] {S : Finset (Finset V)} {m n : ℕ} {α : ℝ}
    {φ : {e // e ∈ S} → ℕ} (hbound : ∀ e, φ e < m) (hab : IsAlphaBoundedGen α n S φ) :
    IsAlphaBounded α n S (castColouring φ hbound) := by
  intro c
  rw [classCard_cast, cover_cast]
  exact hab c.val

lemma cover_card_le_of_alphaBounded {V : Type} [DecidableEq V] {S : Finset (Finset V)}
    {m n : ℕ} {α M : ℝ} {φ : {e // e ∈ S} → Fin m} (hab : IsAlphaBounded α n S φ)
    (hM : ∀ e ∈ S, (e.card : ℝ) ≤ M) (hM0 : 0 ≤ M) (c : Fin m) :
    ((cover S φ c).card : ℝ) ≤ max M (α * (n : ℝ)) := by
  rcases hab c with hcard | hcov
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · have hempty : Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c) = ∅ :=
        Finset.card_eq_zero.mp h0
      have hcov0 : cover S φ c = ∅ := by
        unfold cover
        rw [hempty, Finset.biUnion_empty]
      rw [hcov0, Finset.card_empty, Nat.cast_zero]
      exact le_trans hM0 (le_max_left _ _)
    · rcases Finset.card_eq_one.mp h1 with ⟨e, he⟩
      have hcov1 : cover S φ c = e.1 := by
        unfold cover
        rw [he, Finset.singleton_biUnion]
      rw [hcov1]
      exact le_trans (hM e.1 e.2) (le_max_left _ _)
  · exact le_trans hcov (le_max_right _ _)

lemma cover_card_le_of_no_huge {V : Type} [DecidableEq V] {S : Finset (Finset V)}
    {m n : ℕ} {α M : ℝ} {φ : {e // e ∈ S} → Fin m} (hab : IsAlphaBounded α n S φ)
    (hM0 : 0 ≤ M) {c : Fin m}
    (hM : ∀ e : {e // e ∈ S}, φ e = c → (e.1.card : ℝ) ≤ M) :
    ((cover S φ c).card : ℝ) ≤ max M (α * (n : ℝ)) := by
  rcases hab c with hcard | hcov
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · have hempty : Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c) = ∅ :=
        Finset.card_eq_zero.mp h0
      have hcov0 : cover S φ c = ∅ := by
        unfold cover
        rw [hempty, Finset.biUnion_empty]
      rw [hcov0, Finset.card_empty, Nat.cast_zero]
      exact le_trans hM0 (le_max_left _ _)
    · rcases Finset.card_eq_one.mp h1 with ⟨e, he⟩
      have hφe : φ e = c := by
        have hmem : e ∈ Finset.univ.filter (fun x : {x // x ∈ S} => φ x = c) := by
          rw [he]; exact Finset.mem_singleton_self e
        exact (Finset.mem_filter.mp hmem).2
      have hcov1 : cover S φ c = e.1 := by
        unfold cover
        rw [he, Finset.singleton_biUnion]
      rw [hcov1]
      exact le_trans (hM e hφe) (le_max_left _ _)
  · exact le_trans hcov (le_max_right _ _)

lemma classCard_eq_one_of_alphaBounded_large {V : Type} [DecidableEq V] {S : Finset (Finset V)}
    {m n : ℕ} {α L : ℝ} {φ : {e // e ∈ S} → Fin m} (hab : IsAlphaBounded α n S φ)
    (hαL : α * (n : ℝ) < L) {c : Fin m} {e : {e // e ∈ S}} (hφe : φ e = c)
    (heL : L ≤ (e.1.card : ℝ)) :
    classCard S φ c = 1 := by
  have hge1 : 1 ≤ classCard S φ c := by
    unfold classCard
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφe⟩⟩
  have hcov_ge : (e.1.card : ℝ) ≤ ((cover S φ c).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.subset_biUnion_of_mem (fun x : {x // x ∈ S} => x.1)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφe⟩))
  rcases hab c with hle1 | hcov_le
  · omega
  · exfalso
    linarith

lemma classCard_eq_zero_of_not_mem_used {V : Type} {S : Finset (Finset V)} {m : ℕ}
    {φ : {e // e ∈ S} → Fin m} {c : Fin m} (hc : ∀ e : {e // e ∈ S}, φ e ≠ c) :
    classCard S φ c = 0 := by
  unfold classCard
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _
  exact hc e

lemma cover_eq_empty_of_not_used {V : Type} [DecidableEq V] {S : Finset (Finset V)} {m : ℕ}
    {φ : {e // e ∈ S} → Fin m} {c : Fin m} (hc : ∀ e : {e // e ∈ S}, φ e ≠ c) :
    cover S φ c = ∅ := by
  unfold cover
  have h : Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e _
    exact hc e
  rw [h, Finset.biUnion_empty]

def combineColourings {V : Type} [DecidableEq V] {A B : Finset (Finset V)} {m : ℕ}
    (φA : {e // e ∈ A} → Fin m) (φB : {e // e ∈ B} → Fin m)
    (e : {e // e ∈ A ∪ B}) : Fin m :=
  if hA : e.1 ∈ A then φA ⟨e.1, hA⟩
  else φB ⟨e.1, (Finset.mem_union.mp e.2).resolve_left hA⟩

lemma isProperColouring_combine {V : Type} [DecidableEq V] {A B : Finset (Finset V)} {m : ℕ}
    {φA : {e // e ∈ A} → Fin m} {φB : {e // e ∈ B} → Fin m}
    (hA : IsProperColouring A φA) (hB : IsProperColouring B φB)
    (hcross : ∀ (e : {e // e ∈ B}) (f : {f // f ∈ A}), (e.1 ∩ f.1) ≠ ∅ → φB e ≠ φA f) :
    IsProperColouring (A ∪ B) (combineColourings φA φB) := by
  intro e f hne hint
  by_cases heA : e.1 ∈ A <;> by_cases hfA : f.1 ∈ A
  · simp only [combineColourings, heA, hfA, ↓reduceDIte]
    exact hA ⟨e.1, heA⟩ ⟨f.1, hfA⟩ (fun h => hne (Subtype.ext (by simpa using congrArg Subtype.val h))) hint
  · simp only [combineColourings, heA, hfA, ↓reduceDIte]
    have hfB : f.1 ∈ B := (Finset.mem_union.mp f.2).resolve_left hfA
    have hint' : f.1 ∩ e.1 ≠ ∅ := by rwa [Finset.inter_comm]
    exact (hcross ⟨f.1, hfB⟩ ⟨e.1, heA⟩ hint').symm
  · simp only [combineColourings, heA, hfA, ↓reduceDIte]
    have heB : e.1 ∈ B := (Finset.mem_union.mp e.2).resolve_left heA
    exact hcross ⟨e.1, heB⟩ ⟨f.1, hfA⟩ hint
  · simp only [combineColourings, heA, hfA, ↓reduceDIte]
    have heB : e.1 ∈ B := (Finset.mem_union.mp e.2).resolve_left heA
    have hfB : f.1 ∈ B := (Finset.mem_union.mp f.2).resolve_left hfA
    exact hB ⟨e.1, heB⟩ ⟨f.1, hfB⟩ (fun h => hne (Subtype.ext (by simpa using congrArg Subtype.val h))) hint

lemma cover_combine {V : Type} [DecidableEq V] {A B : Finset (Finset V)} {m : ℕ}
    (hAB : Disjoint A B)
    (φA : {e // e ∈ A} → Fin m) (φB : {e // e ∈ B} → Fin m) (c : Fin m) :
    cover (A ∪ B) (combineColourings φA φB) c = cover A φA c ∪ cover B φB c := by
  ext v
  simp only [cover, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨e, he⟩, hφ, hv⟩
    by_cases heA : e ∈ A
    · simp only [combineColourings, heA, ↓reduceDIte] at hφ
      exact Or.inl ⟨⟨e, heA⟩, hφ, hv⟩
    · simp only [combineColourings, heA, ↓reduceDIte] at hφ
      have heB : e ∈ B := (Finset.mem_union.mp he).resolve_left heA
      exact Or.inr ⟨⟨e, heB⟩, hφ, hv⟩
  · rintro (⟨⟨e, heA⟩, hφ, hv⟩ | ⟨⟨e, heB⟩, hφ, hv⟩)
    · refine ⟨⟨e, Finset.mem_union_left B heA⟩, ?_, hv⟩
      simpa [combineColourings, heA] using hφ
    · have henA : e ∉ A := Finset.disjoint_right.mp hAB heB
      refine ⟨⟨e, Finset.mem_union_right A heB⟩, ?_, hv⟩
      simpa [combineColourings, henA] using hφ

lemma classCard_combine {V : Type} [DecidableEq V] {A B : Finset (Finset V)} {m : ℕ}
    (hAB : Disjoint A B)
    (φA : {e // e ∈ A} → Fin m) (φB : {e // e ∈ B} → Fin m) (c : Fin m) :
    classCard (A ∪ B) (combineColourings φA φB) c = classCard A φA c + classCard B φB c := by
  unfold classCard
  have h1 : (Finset.univ.filter (fun e : {e // e ∈ A ∪ B} => combineColourings φA φB e = c)).card =
      ((A ∪ B).filter (fun e => ∃ h : e ∈ A ∪ B, combineColourings φA φB ⟨e, h⟩ = c)).card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨e.2, e.2, he.2⟩
    · intro e1 _ e2 _ h
      exact Subtype.ext h
    · intro e he
      rw [Finset.mem_filter] at he
      rcases he with ⟨heU, _, hφ⟩
      exact ⟨⟨e, heU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩, rfl⟩
  have h2 : (Finset.univ.filter (fun e : {e // e ∈ A} => φA e = c)).card =
      (A.filter (fun e => ∃ h : e ∈ A, φA ⟨e, h⟩ = c)).card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨e.2, e.2, he.2⟩
    · intro e1 _ e2 _ h
      exact Subtype.ext h
    · intro e he
      rw [Finset.mem_filter] at he
      rcases he with ⟨heA, _, hφ⟩
      exact ⟨⟨e, heA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩, rfl⟩
  have h3 : (Finset.univ.filter (fun e : {e // e ∈ B} => φB e = c)).card =
      (B.filter (fun e => ∃ h : e ∈ B, φB ⟨e, h⟩ = c)).card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨e.2, e.2, he.2⟩
    · intro e1 _ e2 _ h
      exact Subtype.ext h
    · intro e he
      rw [Finset.mem_filter] at he
      rcases he with ⟨heB, _, hφ⟩
      exact ⟨⟨e, heB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩, rfl⟩
  rw [h1, h2, h3]
  have hd : Disjoint (A.filter (fun e => ∃ h : e ∈ A, φA ⟨e, h⟩ = c))
      (B.filter (fun e => ∃ h : e ∈ B, φB ⟨e, h⟩ = c)) :=
    Finset.disjoint_filter_filter hAB
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext e
  constructor
  · intro he
    rw [Finset.mem_filter] at he
    rcases he with ⟨heU, _, hφ⟩
    rw [Finset.mem_union]
    rcases Finset.mem_union.mp heU with heA | heB
    · simp only [combineColourings, heA, ↓reduceDIte] at hφ
      exact Or.inl (Finset.mem_filter.mpr ⟨heA, heA, hφ⟩)
    · have henA : e ∉ A := Finset.disjoint_right.mp hAB heB
      simp only [combineColourings, henA, ↓reduceDIte] at hφ
      exact Or.inr (Finset.mem_filter.mpr ⟨heB, heB, hφ⟩)
  · intro he
    rw [Finset.mem_union] at he
    rw [Finset.mem_filter]
    rcases he with hA | hB
    · rcases Finset.mem_filter.mp hA with ⟨heA, _, hφ⟩
      refine ⟨Finset.mem_union_left B heA, Finset.mem_union_left B heA, ?_⟩
      simpa [combineColourings, heA] using hφ
    · rcases Finset.mem_filter.mp hB with ⟨heB, _, hφ⟩
      have henA : e ∉ A := Finset.disjoint_right.mp hAB heB
      refine ⟨Finset.mem_union_right A heB, Finset.mem_union_right A heB, ?_⟩
      simpa [combineColourings, henA] using hφ

lemma coloursUsed_combine {V : Type} [DecidableEq V] {A B : Finset (Finset V)} {m : ℕ}
    (hAB : Disjoint A B)
    (φA : {e // e ∈ A} → Fin m) (φB : {e // e ∈ B} → Fin m) :
    coloursUsed (A ∪ B) (combineColourings φA φB) = coloursUsed A φA ∪ coloursUsed B φB := by
  ext c
  simp only [coloursUsed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨e, he⟩, hφ⟩
    by_cases heA : e ∈ A
    · simp only [combineColourings, heA, ↓reduceDIte] at hφ
      exact Or.inl ⟨⟨e, heA⟩, hφ⟩
    · simp only [combineColourings, heA, ↓reduceDIte] at hφ
      have heB : e ∈ B := (Finset.mem_union.mp he).resolve_left heA
      exact Or.inr ⟨⟨e, heB⟩, hφ⟩
  · rintro (⟨⟨e, heA⟩, hφ⟩ | ⟨⟨e, heB⟩, hφ⟩)
    · refine ⟨⟨e, Finset.mem_union_left B heA⟩, ?_⟩
      simpa [combineColourings, heA] using hφ
    · have henA : e ∉ A := Finset.disjoint_right.mp hAB heB
      refine ⟨⟨e, Finset.mem_union_right A heB⟩, ?_⟩
      simpa [combineColourings, henA] using hφ

lemma hasHugeInClass_combine_iff {V : Type} [DecidableEq V] {p : EFLParams} {n m : ℕ}
    {A B : Finset (Finset V)} (hAB : Disjoint A B)
    (φA : {e // e ∈ A} → Fin m) (φB : {e // e ∈ B} → Fin m) (c : Fin m) :
    HasHugeInClass p n (A ∪ B) (combineColourings φA φB) c ↔
      HasHugeInClass p n A φA c ∨ HasHugeInClass p n B φB c := by
  unfold HasHugeInClass
  constructor
  · rintro ⟨⟨e, heU⟩, hφ, hhuge⟩
    by_cases heA : e ∈ A
    · simp only [combineColourings, heA, ↓reduceDIte] at hφ
      exact Or.inl ⟨⟨e, heA⟩, hφ, hhuge⟩
    · simp only [combineColourings, heA, ↓reduceDIte] at hφ
      have heB : e ∈ B := (Finset.mem_union.mp heU).resolve_left heA
      exact Or.inr ⟨⟨e, heB⟩, hφ, hhuge⟩
  · rintro (⟨⟨e, heA⟩, hφ, hhuge⟩ | ⟨⟨e, heB⟩, hφ, hhuge⟩)
    · refine ⟨⟨e, Finset.mem_union_left B heA⟩, ?_, hhuge⟩
      simpa [combineColourings, heA] using hφ
    · have henA : e ∉ A := Finset.disjoint_right.mp hAB heB
      refine ⟨⟨e, Finset.mem_union_right A heB⟩, ?_, hhuge⟩
      simpa [combineColourings, henA] using hφ

lemma cover_card_le_of_classCard_le_two {V : Type} [DecidableEq V] {S : Finset (Finset V)}
    {m : ℕ} {M : ℝ} {φ : {e // e ∈ S} → Fin m} {c : Fin m}
    (hcard : classCard S φ c ≤ 2) (hM0 : 0 ≤ M)
    (hM : ∀ e : {e // e ∈ S}, φ e = c → (e.1.card : ℝ) ≤ M) :
    ((cover S φ c).card : ℝ) ≤ 2 * M := by
  unfold cover
  have h1 : ((Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c)).biUnion (fun e => e.1)).card ≤
      ∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c), e.1.card :=
    Finset.card_biUnion_le
  have h1R : (((Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c)).biUnion (fun e => e.1)).card : ℝ) ≤
      ∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c), (e.1.card : ℝ) := by
    exact_mod_cast h1
  have h2 : ∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c), (e.1.card : ℝ) ≤
      ((Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c)).card : ℝ) * M := by
    calc
      ∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c), (e.1.card : ℝ)
        ≤ ∑ _e ∈ Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c), M := by
            apply Finset.sum_le_sum
            intro e he
            exact hM e (Finset.mem_filter.mp he).2
      _ = ((Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c)).card : ℝ) * M := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : ((Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c)).card : ℝ) ≤ 2 := by
    exact_mod_cast hcard
  nlinarith

end ColouringHelpers

section Cor65Grid

lemma cor65_uniform_grid (h65 : Cor65Statement) (δ : ℝ) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ α0 : ℝ, 0 < α0 ∧
    ∃ n0 r0 : ℕ, 1 ≤ n0 ∧ 1 ≤ r0 ∧
    ∀ n : ℕ, n0 ≤ n →
    ∀ r : ℕ, r0 ≤ r →
    ∀ α : ℝ, 0 < α → α ≤ α0 →
    ∀ {V : Type} [Fintype V] [DecidableEq V],
      Fintype.card V = n →
      ∀ H : Finset (Finset V), IsLinearHypergraph H →
      (∀ e ∈ H, (r : ℝ) ≤ (e.card : ℝ) ∧ (e.card : ℝ) ≤ (1 + α) * (r : ℝ)) →
      (r : ℝ) < (1 - δ) * Real.sqrt (n : ℝ) →
      ColourIndexAtMost H ((1 - 3 * (1 - (r : ℝ) / Real.sqrt (n : ℝ)) / 2000) * (n : ℝ)) := by
  let M : ℕ := Nat.ceil (4 / δ)
  let gridVal : ℕ → ℝ := fun k => min (1 - δ / 2) ((k : ℝ) * (δ / 4))
  let S : Finset ℕ := Finset.Icc 4 (M + 1)
  have hgrid_mem : ∀ k ∈ S, 0 < gridVal k ∧ gridVal k < 1 := by
    intro k hk
    have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    constructor
    · apply lt_min
      · linarith
      · nlinarith
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hgrid_uniform : ∀ T : Finset ℕ, T ⊆ S →
      ∃ α0 : ℝ, 0 < α0 ∧
      ∃ n0 r0 : ℕ, 1 ≤ n0 ∧ 1 ≤ r0 ∧
      ∀ k ∈ T, ∀ α : ℝ, 0 < α → α ≤ α0 →
      ∀ n : ℕ, n0 ≤ n → ∀ r : ℕ, r0 ≤ r →
      ∀ {V : Type} [Fintype V] [DecidableEq V],
        Fintype.card V = n →
        ∀ H : Finset (Finset V), IsLinearHypergraph H →
        (∀ e ∈ H, (r : ℝ) ≤ (e.card : ℝ) ∧ (e.card : ℝ) ≤ (1 + α) * (r : ℝ)) →
        (r : ℝ) ≤ (1 - gridVal k) * Real.sqrt (n : ℝ) →
        ColourIndexAtMost H ((1 - gridVal k / 500) * (n : ℝ)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨1, zero_lt_one, 1, 1, le_rfl, le_rfl, fun _ hk => by simp at hk⟩
    | @insert a s ha ih =>
      intro hsub
      have haS : a ∈ S := hsub (Finset.mem_insert_self a s)
      have hsS : s ⊆ S := Finset.Subset.trans (Finset.subset_insert a s) hsub
      rcases ih hsS with ⟨αs, hαs0, ns, rs, hns1, hrs1, hs_ok⟩
      rcases hgrid_mem a haS with ⟨hza0, hza1⟩
      rcases h65 (gridVal a) hza0 hza1 with ⟨αa, hαa0, ha_ok⟩
      let α0 := min αs αa
      have hα0 : 0 < α0 := lt_min hαs0 hαa0
      rcases ha_ok α0 hα0 (min_le_right _ _) with ⟨na, ra, hna1, hra1, ha_final⟩
      refine ⟨α0, hα0, max ns na, max rs ra, le_trans hns1 (le_max_left _ _),
        le_trans hrs1 (le_max_left _ _), ?_⟩
      intro k hk α hαpos hαle n hn r hr V _ _ hnV H hH hrange hrbnd
      rcases Finset.mem_insert.mp hk with rfl | hks
      · have hrange' : ∀ e ∈ H, (r : ℝ) ≤ (e.card : ℝ) ∧ (e.card : ℝ) ≤ (1 + α0) * (r : ℝ) := by
          intro e he
          exact ⟨(hrange e he).1, le_trans (hrange e he).2 (by nlinarith)⟩
        exact ha_final n (le_trans (le_max_right _ _) hn) r (le_trans (le_max_right _ _) hr)
          hnV H hH hrange' hrbnd
      · exact hs_ok k hks α hαpos (le_trans hαle (min_le_left _ _))
          n (le_trans (le_max_left _ _) hn) r (le_trans (le_max_left _ _) hr)
          hnV H hH hrange hrbnd
  rcases hgrid_uniform S (Finset.Subset.refl S) with ⟨α0, hα0, n0, r0, hn0, hr0, hS⟩
  refine ⟨α0, hα0, n0, r0, hn0, hr0, ?_⟩
  intro n hn r hr α hαpos hαle V _ _ hnV H hH hrange hrbnd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans hn0 hn
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  obtain ⟨ζ, hζ_def⟩ : ∃ ζ : ℝ, ζ = 1 - (r : ℝ) / Real.sqrt (n : ℝ) := ⟨_, rfl⟩
  rw [← hζ_def]
  have hζ_gt : δ < ζ := by
    have hdiv : (r : ℝ) / Real.sqrt (n : ℝ) < 1 - δ := (div_lt_iff₀ hsq_pos).mpr hrbnd
    linarith
  have hζ_pos : 0 < ζ := lt_trans hδ0 hζ_gt
  have hζ_le1 : ζ ≤ 1 := by
    have hnonneg : 0 ≤ (r : ℝ) / Real.sqrt (n : ℝ) := div_nonneg (Nat.cast_nonneg r) hsq_pos.le
    linarith
  have hpick : ∃ k ∈ S, gridVal k ≤ ζ ∧ 3 * ζ / 4 ≤ gridVal k := by
    by_cases hhi : 1 - δ / 2 ≤ ζ
    · refine ⟨M + 1, Finset.mem_Icc.mpr ⟨?_, le_rfl⟩, ?_, ?_⟩
      · have h4M : 4 ≤ M := by
          have : (4 : ℝ) < 4 / δ := by
            rw [lt_div_iff₀ hδ0]
            linarith
          have : (4 : ℝ) ≤ (M : ℝ) := le_trans this.le (Nat.le_ceil _)
          exact_mod_cast this
        omega
      · exact le_trans (min_le_left _ _) hhi
      · have hM1 : 1 - δ / 2 ≤ ((M + 1 : ℕ) : ℝ) * (δ / 4) := by
          have hceil : 4 / δ ≤ (M : ℝ) := Nat.le_ceil _
          have hmul : 1 ≤ (M : ℝ) * (δ / 4) := by
            have := (div_le_iff₀ hδ0).mp hceil
            linarith
          push_cast
          linarith
        have hval : gridVal (M + 1) = 1 - δ / 2 := min_eq_left hM1
        rw [hval]
        linarith
    · push_neg at hhi
      let k : ℕ := Nat.floor (4 * ζ / δ)
      have hk_ge4 : 4 ≤ k := by
        apply Nat.le_floor
        rw [le_div_iff₀ hδ0]
        push_cast
        linarith
      have h4ζ_nn : 0 ≤ 4 * ζ / δ := div_nonneg (by linarith) hδ0.le
      have hk_le : k ≤ M + 1 := by
        have hkR : (k : ℝ) ≤ 4 * ζ / δ := Nat.floor_le h4ζ_nn
        have hleM : 4 * ζ / δ ≤ (M : ℝ) := by
          calc
            4 * ζ / δ ≤ 4 * 1 / δ := by
              apply div_le_div_of_nonneg_right _ hδ0.le
              linarith
            _ = 4 / δ := by ring
            _ ≤ (M : ℝ) := Nat.le_ceil _
        have : (k : ℝ) ≤ (M : ℝ) := le_trans hkR hleM
        have hkM : k ≤ M := by exact_mod_cast this
        omega
      refine ⟨k, Finset.mem_Icc.mpr ⟨hk_ge4, hk_le⟩, ?_, ?_⟩
      · have hkR : (k : ℝ) ≤ 4 * ζ / δ := Nat.floor_le h4ζ_nn
        have hmul : (k : ℝ) * (δ / 4) ≤ ζ := by
          have h1 : (k : ℝ) * δ ≤ 4 * ζ := (le_div_iff₀ hδ0).mp hkR
          linarith
        exact le_trans (min_le_right _ _) hmul
      · have hk_gt : 4 * ζ / δ - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
        have hmul : ζ - δ / 4 < (k : ℝ) * (δ / 4) := by
          have h1 : (4 * ζ / δ - 1) * (δ / 4) < (k : ℝ) * (δ / 4) :=
            mul_lt_mul_of_pos_right hk_gt (by linarith)
          have h2 : (4 * ζ / δ - 1) * (δ / 4) = ζ - δ / 4 := by
            field_simp [hδ0.ne']
            ring
          linarith
        apply le_min
        · linarith
        · linarith
  rcases hpick with ⟨k, hkS, hgk_le, hgk_ge⟩
  have hr_le : (r : ℝ) ≤ (1 - gridVal k) * Real.sqrt (n : ℝ) := by
    have h2 : (r : ℝ) / Real.sqrt (n : ℝ) ≤ 1 - gridVal k := by linarith [hζ_def]
    exact (div_le_iff₀ hsq_pos).mp h2
  rcases hS k hkS α hαpos hαle n hn r hr hnV H hH hrange hr_le with ⟨m, hm, φ, hφ⟩
  refine ⟨m, ?_, φ, hφ⟩
  have hcmp : (1 - gridVal k / 500) * (n : ℝ) ≤ (1 - 3 * ζ / 2000) * (n : ℝ) := by
    apply mul_le_mul_of_nonneg_right _ hn_pos.le
    linarith
  exact le_trans hm hcmp

end Cor65Grid

section CaseHelpers

open Classical

lemma typeA_of_eq {V : Type} [DecidableEq V] {p : EFLParams} {n : ℕ}
    {A B : Finset (Finset V)} (hEq : A = B)
    (h : ∃ φ : {e // e ∈ B} → Fin n, TypeA p n B φ) :
    ∃ φ : {e // e ∈ A} → Fin n, TypeA p n A φ := by
  subst hEq; exact h

lemma typeB_of_eq {V : Type} [DecidableEq V] {p : EFLParams} {n : ℕ}
    {A B : Finset (Finset V)} (hEq : A = B)
    (h : ∃ φ : {e // e ∈ B} → Fin n, TypeB p n B φ) :
    ∃ φ : {e // e ∈ A} → Fin n, TypeB p n A φ := by
  subst hEq; exact h

lemma fin_filter_lt_card {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun c : Fin n => c.val < k)).card = k := by
  have hbij : (Finset.univ.filter (fun c : Fin n => c.val < k)).card = (Finset.range k).card := by
    refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
    · intro c1 _ c2 _ h
      exact Fin.ext h
    · intro x hx
      have hxk : x < k := Finset.mem_range.mp hx
      exact ⟨⟨x, lt_of_lt_of_le hxk hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk⟩, rfl⟩
  rw [hbij, Finset.card_range]

lemma fin_filter_mem_card {n : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x < n) :
    (Finset.univ.filter (fun c : Fin n => c.val ∈ S)).card = S.card := by
  refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
  · intro c hc
    exact (Finset.mem_filter.mp hc).2
  · intro c1 _ c2 _ h
    exact Fin.ext h
  · intro x hx
    exact ⟨⟨x, hS x hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

/-- Case 1 (and Case 2 when `r3 > √n / (1 - 4σ)`): given a linear ordering of `H` in which every
edge has `dPre H r e ≤ (1 - 2σ) n`, combine Proposition 6.10 on `Hmed` and Proposition 6.9 on
`Hlarge` to obtain a Type A colouring of `H`. -/
lemma case1_typeA {V : Type} [Fintype V] [DecidableEq V]
    {p : EFLParams} {n : ℕ}
    {H : Finset (Finset V)} (hH : IsLinearHypergraph H)
    (_hσ0 : 0 < p.σ) (hσ4 : p.σ ≤ 1 / 4)
    (hγ1_0 : 0 < p.γ1) (hγ1_σ : p.γ1 ≤ p.σ / 4)
    (hβ0 : 0 < p.β)
    (hr0_n : (p.r0 : ℝ) ≤ p.γ1 * (n : ℝ))
    (hr0_huge : (p.r0 : ℝ) < p.β * (n : ℝ) / 4)
    (hn_margin : 4 ≤ p.σ * (n : ℝ))
    {mmed : ℕ} (hmmed : (mmed : ℝ) ≤ p.γ1 * (n : ℝ))
    {φmed : {e // e ∈ H.filter (fun e => e.card ≤ p.r0)} → Fin mmed}
    (hφmed_prop : IsProperColouring (H.filter (fun e => e.card ≤ p.r0)) φmed)
    (hφmed_ab : IsAlphaBounded p.γ1 n (H.filter (fun e => e.card ≤ p.r0)) φmed)
    (h69_c1 : ∀ (H' : Finset (Finset V)), IsLinearHypergraph H' →
      (∀ e ∈ H', p.r0 ≤ e.card) →
      ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn H' rho →
      ∀ lists : {e // e ∈ H'} → Finset ℕ,
        (∀ e : {e // e ∈ H'}, (dPre H' rho e.1 : ℝ) + (p.σ / 2) * (n : ℝ) ≤ ((lists e).card : ℝ)) →
        ∃ φ : {e // e ∈ H'} → ℕ,
          IsProperColouringGen H' φ ∧ IsAlphaBoundedGen (p.β / 5) n H' φ ∧
          ∀ e : {e // e ∈ H'}, φ e ∈ lists e)
    (r : Finset V → Finset V → Prop) (hr : IsLinearOrderOn H r)
    (hdpre : ∀ e ∈ H, (dPre H r e : ℝ) ≤ (1 - 2 * p.σ) * (n : ℝ)) :
    ∃ φ : {e // e ∈ H} → Fin n, TypeA p n H φ := by
  let Hmed := H.filter (fun e => e.card ≤ p.r0)
  let Hlarge := H.filter (fun e => p.r0 < e.card)
  have hpart : H = Hmed ∪ Hlarge := by
    ext e
    simp only [Hmed, Hlarge, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      by_cases hle : e.card ≤ p.r0
      · exact Or.inl ⟨he, hle⟩
      · exact Or.inr ⟨he, by omega⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hdisj : Disjoint Hmed Hlarge := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hHlarge_sub : Hlarge ⊆ H := Finset.filter_subset _ _
  have hHlarge_lin : IsLinearHypergraph Hlarge := isLinearHypergraph_subset hH hHlarge_sub
  have hHlarge_size : ∀ e ∈ Hlarge, p.r0 ≤ e.card := fun e he => le_of_lt (Finset.mem_filter.mp he).2
  have hHlarge_ord : IsLinearOrderOn Hlarge r := isLinearOrderOn_subset hr hHlarge_sub
  let mlarge : ℕ := Nat.ceil ((1 - 3 * p.σ / 2) * (n : ℝ))
  have hmlarge_ge : (1 - 3 * p.σ / 2) * (n : ℝ) ≤ (mlarge : ℝ) := Nat.le_ceil _
  have hmlarge_lt : (mlarge : ℝ) < (1 - 3 * p.σ / 2) * (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by nlinarith)
  have htot_le : ((mmed + mlarge : ℕ) : ℝ) ≤ (1 - p.σ) * (n : ℝ) := by
    push_cast
    nlinarith
  have htot_le_n : mmed + mlarge ≤ n := by
    have : ((mmed + mlarge : ℕ) : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  let Clarge : Finset ℕ := Finset.Ico mmed (mmed + mlarge)
  have hClarge_card : Clarge.card = mlarge := by simp [Clarge]
  have hlists : ∀ e : {e // e ∈ Hlarge},
      (dPre Hlarge r e.1 : ℝ) + (p.σ / 2) * (n : ℝ) ≤ (Clarge.card : ℝ) := by
    intro e
    have hd1 : (dPre Hlarge r e.1 : ℝ) ≤ (dPre H r e.1 : ℝ) :=
      Nat.cast_le.mpr (dPre_subset hHlarge_sub e.1)
    have hd2 := hdpre e.1 (hHlarge_sub e.2)
    rw [hClarge_card]
    linarith
  rcases h69_c1 Hlarge hHlarge_lin hHlarge_size r hHlarge_ord (fun _ => Clarge) hlists with
    ⟨φL_nat, hφL_prop, hφL_ab, hφL_mem⟩
  have hφL_lt : ∀ e : {e // e ∈ Hlarge}, φL_nat e < n := fun e =>
    lt_of_lt_of_le (Finset.mem_Ico.mp (hφL_mem e)).2 htot_le_n
  have hφL_ge : ∀ e : {e // e ∈ Hlarge}, mmed ≤ φL_nat e := fun e =>
    (Finset.mem_Ico.mp (hφL_mem e)).1
  let φL : {e // e ∈ Hlarge} → Fin n := castColouring φL_nat hφL_lt
  let φM : {e // e ∈ Hmed} → Fin n := fun e =>
    ⟨(φmed e).val, lt_of_lt_of_le (φmed e).isLt (le_trans (Nat.le_add_right _ _) htot_le_n)⟩
  have hφM_prop : IsProperColouring Hmed φM := by
    intro e f hne hint hEq
    exact hφmed_prop e f hne hint (Fin.ext (by simpa [φM] using congrArg Fin.val hEq))
  have hφL_prop' : IsProperColouring Hlarge φL := isProperColouring_cast hφL_lt hφL_prop
  have hφL_ab' : IsAlphaBounded (p.β / 5) n Hlarge φL := isAlphaBounded_cast hφL_lt hφL_ab
  have hcross : ∀ (e : {e // e ∈ Hlarge}) (f : {f // f ∈ Hmed}), e.1 ∩ f.1 ≠ ∅ → φL e ≠ φM f := by
    intro e f _ hEq
    have hval : φL_nat e = (φmed f).val := congrArg Fin.val hEq
    have h1 := hφL_ge e
    have h2 := (φmed f).isLt
    omega
  let φ_union : {e // e ∈ Hmed ∪ Hlarge} → Fin n := combineColourings φM φL
  apply typeA_of_eq hpart
  refine ⟨φ_union, isProperColouring_combine hφM_prop hφL_prop' hcross, ?_, ?_⟩
  · -- coloursUsed ≤ (1 - σ) n
    have hsub : coloursUsed (Hmed ∪ Hlarge) φ_union ⊆
        Finset.univ.filter (fun c : Fin n => c.val < mmed + mlarge) := by
      intro c hc
      rw [coloursUsed_combine hdisj] at hc
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hc with hM | hL
      · rcases Finset.mem_image.mp hM with ⟨e, _, rfl⟩
        exact lt_of_lt_of_le (φmed e).isLt (Nat.le_add_right _ _)
      · rcases Finset.mem_image.mp hL with ⟨e, _, rfl⟩
        exact (Finset.mem_Ico.mp (hφL_mem e)).2
    have hcard : (coloursUsed (Hmed ∪ Hlarge) φ_union).card ≤ mmed + mlarge := by
      calc
        (coloursUsed (Hmed ∪ Hlarge) φ_union).card
          ≤ (Finset.univ.filter (fun c : Fin n => c.val < mmed + mlarge)).card :=
              Finset.card_le_card hsub
        _ = mmed + mlarge := fin_filter_lt_card htot_le_n
    exact le_trans (Nat.cast_le.mpr hcard) htot_le
  · -- Cmed witness
    let Cmed : Finset (Fin n) := Finset.univ.filter (fun c : Fin n => c.val < mmed)
    have hCmed_card : Cmed.card = mmed :=
      fin_filter_lt_card (le_trans (Nat.le_add_right _ _) htot_le_n)
    refine ⟨Cmed, by rw [hCmed_card]; exact hmmed, ?_, ?_, ?_, ?_⟩
    · -- IsMed → φ e ∈ Cmed
      intro e hmed
      have heM : e.1 ∈ Hmed := Finset.mem_filter.mpr ⟨hpart.symm ▸ e.2, hmed.2⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [φ_union, combineColourings, heM, ↓reduceDIte, φM]
      exact (φmed ⟨e.1, heM⟩).isLt
    · -- c ∈ Cmed → cover ≤ γ1 n
      intro c hc
      have hclt : c.val < mmed := (Finset.mem_filter.mp hc).2
      rw [cover_combine hdisj]
      have hLempty : cover Hlarge φL c = ∅ :=
        cover_eq_empty_of_not_used (fun e hEq => by
          have hval : φL_nat e = c.val := congrArg Fin.val hEq
          have := hφL_ge e
          omega)
      rw [hLempty, Finset.union_empty]
      let c' : Fin mmed := ⟨c.val, hclt⟩
      have hcov_eq : cover Hmed φM c = cover Hmed φmed c' := by
        unfold cover
        congr 1
        ext e
        simp [φM, c', Fin.ext_iff]
      rw [hcov_eq]
      have hcov_le := cover_card_le_of_alphaBounded hφmed_ab
        (fun e he => by exact_mod_cast (Finset.mem_filter.mp he).2) (Nat.cast_nonneg _) c'
      exact le_trans hcov_le (max_le hr0_n le_rfl)
    · -- c ∉ Cmed, ¬ HasHugeInClass → cover ≤ β n
      intro c hc hnhuge
      have hcge : mmed ≤ c.val := by
        have : ¬ c.val < mmed := fun h => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      rw [cover_combine hdisj]
      have hMempty : cover Hmed φM c = ∅ :=
        cover_eq_empty_of_not_used (fun e hEq => by
          have hval : (φmed e).val = c.val := congrArg Fin.val hEq
          have := (φmed e).isLt
          omega)
      rw [hMempty, Finset.empty_union]
      have hnhugeL : ¬ HasHugeInClass p n Hlarge φL c := fun h =>
        hnhuge ((hasHugeInClass_combine_iff hdisj φM φL c).mpr (Or.inr h))
      have hle := cover_card_le_of_no_huge hφL_ab' (by positivity) (c := c) (M := p.β * (n : ℝ) / 4)
        (fun e hφe => by
          by_contra hgt
          push_neg at hgt
          exact hnhugeL ⟨e, hφe, hgt.le⟩)
      exact le_trans hle (max_le (by nlinarith only [hβ0, hn_pos]) (by nlinarith only [hβ0, hn_pos]))
    · -- HasHugeInClass → classCard = 1
      intro c hhuge
      rcases (hasHugeInClass_combine_iff hdisj φM φL c).mp hhuge with hM | hL
      · exfalso
        rcases hM with ⟨e, _, he_huge⟩
        have he_le : (e.1.card : ℝ) ≤ (p.r0 : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp e.2).2
        unfold IsHuge at he_huge
        linarith
      · rcases hL with ⟨e, hφe, he_huge⟩
        have hcge : mmed ≤ c.val := by
          have := hφL_ge e
          have hval : φL_nat e = c.val := congrArg Fin.val hφe
          omega
        rw [classCard_combine hdisj]
        have hM0 : classCard Hmed φM c = 0 :=
          classCard_eq_zero_of_not_mem_used (fun f hEq => by
            have hval : (φmed f).val = c.val := congrArg Fin.val hEq
            have := (φmed f).isLt
            omega)
        have hL1 : classCard Hlarge φL c = 1 :=
          classCard_eq_one_of_alphaBounded_large hφL_ab'
            (by nlinarith only [hβ0, hn_pos]) hφe he_huge
        omega

set_option maxHeartbeats 1200000 in
/-- Case 2.1: `r3 < (1 - δ) √n`, constructing a Type A colouring of `H`. -/
lemma case21_typeA {V : Type} [Fintype V] [DecidableEq V]
    {p : EFLParams} {n r3 : ℕ} (hnV : Fintype.card V = n) (hn2 : 2 ≤ n)
    {H W2 H3 Hgood2 Hgood1 : Finset (Finset V)} (hH : IsLinearHypergraph H)
    (hσ0 : 0 < p.σ) (hσ4 : p.σ ≤ 1 / 4)
    (hδ0 : 0 < p.δ) (hδ_small : p.δ ≤ 1 / 10000000) (hσ_δ : 2 * p.σ ≤ p.δ / 2000)
    (hγ1_0 : 0 < p.γ1) (hγ1_σ : p.γ1 ≤ p.σ / 4)
    (hβ0 : 0 < p.β)
    (hr0_n : (p.r0 : ℝ) ≤ p.γ1 * (n : ℝ))
    (hr0_huge : (p.r0 : ℝ) < p.β * (n : ℝ) / 4)
    (hr0_prop68 : 2 / ((p.β / 5) ^ 2 * (p.r0 : ℝ)) ≤ p.δ / 2000)
    (hr0_ge1 : 1 ≤ p.r0)
    (hn_margin : 42000 ≤ p.σ * (n : ℝ))
    (hHhuge_card : ((H.filter (fun e => IsHuge p n e)).card : ℝ) ≤ p.σ * (n : ℝ) / 8)
    (hHhuge_sub_H3 : H.filter (fun e => IsHuge p n e) ⊆ H3)
    (hW2_sub : W2 ⊆ H) (hH3_sub : H3 ⊆ H) (hHg2_sub : Hgood2 ⊆ H) (hHg1_sub : Hgood1 ⊆ H)
    (hdisj_W2_H3 : Disjoint W2 H3)
    (hdisj_L2_G : Disjoint (W2 ∪ H3) (Hgood2 ∪ Hgood1))
    (hdisj_G2_G1 : Disjoint Hgood2 Hgood1)
    (hpart_all : H = (W2 ∪ H3) ∪ (Hgood2 ∪ Hgood1))
    (hvol_W2 : 1 - p.δ ^ 3 ≤ volume n W2)
    (hr3_ge2 : 2 ≤ r3) (hr3_lt : (r3 : ℝ) < (1 - p.δ) * Real.sqrt (n : ℝ))
    (hW2_min : ∀ e ∈ W2, r3 ≤ e.card)
    (hH3_min : ∀ e ∈ H3, r3 ≤ e.card)
    (hW2_col : ColourIndexAtMost (W2.filter (fun e => p.r0 < e.card))
      ((1 - 3 * (1 - (r3 : ℝ) / Real.sqrt (n : ℝ)) / 2000) * (n : ℝ)))
    (h68 : Prop68Statement)
    (r3ord : Finset V → Finset V → Prop) (hr3ord : IsLinearOrderOn H3 r3ord)
    (hdpre_H3 : ∀ e ∈ H3, (dPre H3 r3ord e : ℝ) ≤ (n : ℝ) / 2000)
    (rG : Finset V → Finset V → Prop) (hrG : IsLinearOrderOn (Hgood2 ∪ Hgood1) rG)
    (hdpre_G : ∀ e ∈ Hgood2 ∪ Hgood1,
      ((edgeNB (W2 ∪ H3) e).card : ℝ) + (dPre (Hgood2 ∪ Hgood1) rG e : ℝ) ≤
        (1 - 2 * p.σ) * (n : ℝ))
    {mmed : ℕ} (hmmed : (mmed : ℝ) ≤ p.γ1 * (n : ℝ))
    {φmed : {e // e ∈ H.filter (fun e => e.card ≤ p.r0)} → Fin mmed}
    (hφmed_prop : IsProperColouring (H.filter (fun e => e.card ≤ p.r0)) φmed)
    (hφmed_ab : IsAlphaBounded p.γ1 n (H.filter (fun e => e.card ≤ p.r0)) φmed)
    (h69_c2 : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
      (∀ e ∈ S, p.r0 ≤ e.card) →
      ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn S rho →
      ∀ lists : {e // e ∈ S} → Finset ℕ,
        (∀ e : {e // e ∈ S}, (dPre S rho e.1 : ℝ) + (1 / 7000 : ℝ) * (n : ℝ) ≤ ((lists e).card : ℝ)) →
        ∃ φ : {e // e ∈ S} → ℕ,
          IsProperColouringGen S φ ∧ IsAlphaBoundedGen (p.β / 5) n S φ ∧
          ∀ e : {e // e ∈ S}, φ e ∈ lists e)
    (h69_c3 : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
      (∀ e ∈ S, p.r0 ≤ e.card) →
      ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn S rho →
      ∀ lists : {e // e ∈ S} → Finset ℕ,
        (∀ e : {e // e ∈ S}, (dPre S rho e.1 : ℝ) + (p.σ / 4) * (n : ℝ) ≤ ((lists e).card : ℝ)) →
        ∃ φ : {e // e ∈ S} → ℕ,
          IsProperColouringGen S φ ∧ IsAlphaBoundedGen (p.β / 5) n S φ ∧
          ∀ e : {e // e ∈ S}, φ e ∈ lists e) :
    ∃ φ : {e // e ∈ H} → Fin n, TypeA p n H φ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn2
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  obtain ⟨ζ, hζ_def⟩ : ∃ ζ : ℝ, ζ = 1 - (r3 : ℝ) / Real.sqrt (n : ℝ) := ⟨_, rfl⟩
  rw [← hζ_def] at hW2_col
  have hζ_gt : p.δ < ζ := by
    have hdiv : (r3 : ℝ) / Real.sqrt (n : ℝ) < 1 - p.δ := (div_lt_iff₀ hsq_pos).mpr hr3_lt
    linarith
  let Hmed := H.filter (fun e => e.card ≤ p.r0)
  let Hlarge := H.filter (fun e => p.r0 < e.card)
  let W2L := W2.filter (fun e => p.r0 < e.card)
  let H3L := H3.filter (fun e => p.r0 < e.card)
  let HGL := (Hgood2 ∪ Hgood1).filter (fun e => p.r0 < e.card)
  have hW2L_sub_H : W2L ⊆ H := Finset.Subset.trans (Finset.filter_subset _ _) hW2_sub
  have hH3L_sub_H : H3L ⊆ H := Finset.Subset.trans (Finset.filter_subset _ _) hH3_sub
  have hHGL_sub_H : HGL ⊆ H := Finset.Subset.trans (Finset.filter_subset _ _)
    (Finset.union_subset hHg2_sub hHg1_sub)
  have hdisj_W2L_H3L : Disjoint W2L H3L := Finset.disjoint_filter_filter hdisj_W2_H3
  have hdisj_L2L_GL : Disjoint (W2L ∪ H3L) HGL := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 : e ∈ W2 ∪ H3 := by
      rcases Finset.mem_union.mp he1 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mp h).1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mp h).1
    exact Finset.disjoint_left.mp hdisj_L2_G h1 (Finset.mem_filter.mp he2).1
  have hHlarge_eq : Hlarge = (W2L ∪ H3L) ∪ HGL := by
    ext e
    constructor
    · intro he
      rcases Finset.mem_filter.mp he with ⟨heH, hgt⟩
      rw [hpart_all] at heH
      rcases Finset.mem_union.mp heH with hL | hG
      · rcases Finset.mem_union.mp hL with hW | h3
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hW, hgt⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h3, hgt⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG, hgt⟩)
    · intro he
      rcases Finset.mem_union.mp he with hL | hG
      · rcases Finset.mem_union.mp hL with hW | h3
        · rcases Finset.mem_filter.mp hW with ⟨hW1, hgt⟩
          exact Finset.mem_filter.mpr ⟨hW2_sub hW1, hgt⟩
        · rcases Finset.mem_filter.mp h3 with ⟨h31, hgt⟩
          exact Finset.mem_filter.mpr ⟨hH3_sub h31, hgt⟩
      · rcases Finset.mem_filter.mp hG with ⟨hG1, hgt⟩
        exact Finset.mem_filter.mpr ⟨(Finset.union_subset hHg2_sub hHg1_sub) hG1, hgt⟩
  have hpart_H : H = Hmed ∪ ((W2L ∪ H3L) ∪ HGL) := by
    rw [← hHlarge_eq]
    ext e
    simp only [Hmed, Hlarge, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      by_cases hle : e.card ≤ p.r0
      · exact Or.inl ⟨he, hle⟩
      · exact Or.inr ⟨he, by omega⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hdisj_M_L : Disjoint Hmed ((W2L ∪ H3L) ∪ HGL) := by
    rw [← hHlarge_eq, Finset.disjoint_left]
    intro e h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  -- Claim 1: Colour W2L with m1' ≤ (1 - ζ/1000) n colours, (β/5)-bounded
  have hW2L_lin : IsLinearHypergraph W2L := isLinearHypergraph_subset hH hW2L_sub_H
  have hW2L_r0 : ∀ e ∈ W2L, p.r0 + 1 ≤ e.card := fun e he => (Finset.mem_filter.mp he).2
  rcases (h68 (p.β / 5) (by positivity) W2L hW2L_lin p.r0 hr0_ge1 hW2L_r0).2 with
    ⟨m1', hm1'_le, φ1', hφ1'_prop, hφ1'_ab⟩
  rw [hnV] at hm1'_le hφ1'_ab
  have hχ_W2L : (chromaticIndex W2L : ℝ) ≤ (1 - 3 * ζ / 2000) * (n : ℝ) :=
    chromaticIndex_le_of_colourIndexAtMost hW2_col
  have hm1'_bound : (m1' : ℝ) ≤ (1 - ζ / 1000) * (n : ℝ) := by
    have hterm : 2 * (n : ℝ) / ((p.β / 5) ^ 2 * (p.r0 : ℝ)) ≤ (p.δ / 2000) * (n : ℝ) := by
      have : 2 * (n : ℝ) / ((p.β / 5) ^ 2 * (p.r0 : ℝ)) =
          (2 / ((p.β / 5) ^ 2 * (p.r0 : ℝ))) * (n : ℝ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hr0_prop68 hn_pos.le
    nlinarith
  -- Claim 2: Colour H3L with m2' ≤ (ζ/1000 - 2σ) n colours, (β/5)-bounded
  have hclaim2 : ∃ m2' : ℕ, (m2' : ℝ) ≤ (ζ / 1000 - 2 * p.σ) * (n : ℝ) ∧
      ∃ φ2' : {e // e ∈ H3L} → Fin m2', IsProperColouring H3L φ2' ∧
        IsAlphaBounded (p.β / 5) n H3L φ2' := by
    by_cases hk : (H3L.card : ℝ) ≤ (ζ / 1000 - 2 * p.σ) * (n : ℝ)
    · refine ⟨H3L.card, hk, H3L.equivFin, ?_, ?_⟩
      · intro e f hne _ hEq
        exact hne (H3L.equivFin.injective hEq)
      · intro c
        left
        unfold classCard
        have hsub : Finset.univ.filter (fun e : {e // e ∈ H3L} => H3L.equivFin e = c) ⊆
            {H3L.equivFin.symm c} := by
          intro e he
          rw [Finset.mem_singleton]
          have h1 : H3L.equivFin e = c := (Finset.mem_filter.mp he).2
          have := congrArg H3L.equivFin.symm h1
          simpa using this
        exact le_trans (Finset.card_le_card hsub) (by simp)
    · push_neg at hk
      have hvol_H3 : volume n H3 ≤ p.δ ^ 3 := by
        have hsum := volume_add_le_one_of_disjoint hnV hn2 hH hW2_sub hH3_sub hdisj_W2_H3
        linarith
      have hvol_H3L : volume n H3L ≤ p.δ ^ 3 :=
        le_trans (volume_mono n (Finset.filter_subset _ _)) hvol_H3
      have hH3L_min : ∀ e ∈ H3L, r3 ≤ e.card := fun e he => hH3_min e (Finset.mem_filter.mp he).1
      have hvol_ge := volume_ge_of_min_size (n := n) hH3L_min
      have hch_n_pos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos hn2
      have hprod_le : (H3L.card : ℝ) * ((r3.choose 2 : ℕ) : ℝ) ≤
          p.δ ^ 3 * ((n.choose 2 : ℕ) : ℝ) :=
        (div_le_iff₀ hch_n_pos).mp (le_trans hvol_ge hvol_H3L)
      have hr3_1 : 1 ≤ r3 := le_trans (by norm_num) hr3_ge2
      have hn_1 : 1 ≤ n := le_trans (by norm_num) hn2
      have h2prod : (H3L.card : ℝ) * ((r3 : ℝ) * ((r3 : ℝ) - 1)) ≤
          p.δ ^ 3 * ((n : ℝ) * ((n : ℝ) - 1)) := by
        have h1 : 2 * ((H3L.card : ℝ) * ((r3.choose 2 : ℕ) : ℝ)) ≤
            2 * (p.δ ^ 3 * ((n.choose 2 : ℕ) : ℝ)) := by linarith only [hprod_le]
        calc
          (H3L.card : ℝ) * ((r3 : ℝ) * ((r3 : ℝ) - 1))
            = (H3L.card : ℝ) * (2 * ((r3.choose 2 : ℕ) : ℝ)) := by rw [two_mul_choose_two_real hr3_1]
          _ = 2 * ((H3L.card : ℝ) * ((r3.choose 2 : ℕ) : ℝ)) := by ring
          _ ≤ 2 * (p.δ ^ 3 * ((n.choose 2 : ℕ) : ℝ)) := h1
          _ = p.δ ^ 3 * (2 * ((n.choose 2 : ℕ) : ℝ)) := by ring
          _ = p.δ ^ 3 * ((n : ℝ) * ((n : ℝ) - 1)) := by rw [two_mul_choose_two_real hn_1]
      have hr3_half : (r3 : ℝ) / 2 ≤ (r3 : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (r3 : ℝ) := by exact_mod_cast hr3_ge2
        linarith
      have hk_gt : 2 * p.δ ^ 2 * (n : ℝ) < (H3L.card : ℝ) := by
        have h1 : p.δ / 2000 < ζ / 1000 - 2 * p.σ := by linarith only [hζ_gt, hσ_δ]
        have h2 : 2 * p.δ ^ 2 ≤ p.δ / 2000 := by nlinarith only [hδ0, hδ_small]
        nlinarith only [hk, h1, h2, hn_pos]
      have hr3_sq : (r3 : ℝ) ^ 2 ≤ p.δ * (n : ℝ) := by
        have h1 : (2 * p.δ ^ 2 * (n : ℝ)) * ((r3 : ℝ) * ((r3 : ℝ) / 2)) ≤
            (H3L.card : ℝ) * ((r3 : ℝ) * ((r3 : ℝ) - 1)) := by
          have hr3_nn : (0 : ℝ) ≤ (r3 : ℝ) := Nat.cast_nonneg r3
          have hsub_le : (r3 : ℝ) * ((r3 : ℝ) / 2) ≤ (r3 : ℝ) * ((r3 : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hr3_half hr3_nn
          have hmul1 : (2 * p.δ ^ 2 * (n : ℝ)) * ((r3 : ℝ) * ((r3 : ℝ) / 2)) ≤
              (H3L.card : ℝ) * ((r3 : ℝ) * ((r3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hk_gt.le (by positivity)
          have hmul2 : (H3L.card : ℝ) * ((r3 : ℝ) * ((r3 : ℝ) / 2)) ≤
              (H3L.card : ℝ) * ((r3 : ℝ) * ((r3 : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg _)
          exact le_trans hmul1 hmul2
        have h2 : p.δ ^ 3 * ((n : ℝ) * ((n : ℝ) - 1)) ≤ p.δ ^ 3 * (n : ℝ) ^ 2 := by
          have hδ3_nn : 0 ≤ p.δ ^ 3 := pow_nonneg hδ0.le 3
          nlinarith only [hδ3_nn, hn_pos]
        have h3 : p.δ ^ 2 * (n : ℝ) * (r3 : ℝ) ^ 2 ≤ p.δ ^ 3 * (n : ℝ) ^ 2 := by
          linarith only [h1, h2prod, h2]
        have hpos : 0 < p.δ ^ 2 * (n : ℝ) := mul_pos (sq_pos_of_pos hδ0) hn_pos
        nlinarith only [h3, hpos]
      have hsq_δ : Real.sqrt p.δ ≤ 1 / 3000 := by
        rw [Real.sqrt_le_iff]
        constructor
        · norm_num
        · linarith
      have hr3_le_sq : (r3 : ℝ) ≤ Real.sqrt p.δ * Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_mul hδ0.le]
        have := Real.sqrt_le_sqrt hr3_sq
        rwa [Real.sqrt_sq (Nat.cast_nonneg r3)] at this
      have hζ_large : 1000 / 1001 < ζ := by
        have hdiv : (r3 : ℝ) / Real.sqrt (n : ℝ) ≤ Real.sqrt p.δ :=
          (div_le_iff₀ hsq_pos).mpr hr3_le_sq
        linarith [hζ_def]
      let m2' : ℕ := Nat.floor ((n : ℝ) / 1500)
      have hm2'_le : (m2' : ℝ) ≤ (n : ℝ) / 1500 := Nat.floor_le (by positivity)
      have hm2'_gt : (n : ℝ) / 1500 - 1 < (m2' : ℝ) := Nat.sub_one_lt_floor _
      have hm2'_target : (m2' : ℝ) ≤ (ζ / 1000 - 2 * p.σ) * (n : ℝ) := by
        have : (1 : ℝ) / 1500 ≤ ζ / 1000 - 2 * p.σ := by linarith only [hζ_large, hσ_δ, hδ_small]
        nlinarith only [hm2'_le, this, hn_pos]
      have hH3L_lin : IsLinearHypergraph H3L := isLinearHypergraph_subset hH hH3L_sub_H
      have hH3L_r0 : ∀ e ∈ H3L, p.r0 ≤ e.card := fun e he => le_of_lt (Finset.mem_filter.mp he).2
      have hH3L_ord : IsLinearOrderOn H3L r3ord :=
        isLinearOrderOn_subset hr3ord (Finset.filter_subset _ _)
      have hlists2 : ∀ e : {e // e ∈ H3L},
          (dPre H3L r3ord e.1 : ℝ) + (1 / 7000 : ℝ) * (n : ℝ) ≤ ((Finset.range m2').card : ℝ) := by
        intro e
        rw [Finset.card_range]
        have hd1 : (dPre H3L r3ord e.1 : ℝ) ≤ (dPre H3 r3ord e.1 : ℝ) :=
          Nat.cast_le.mpr (dPre_subset (Finset.filter_subset _ _) e.1)
        have hd2 := hdpre_H3 e.1 (Finset.mem_filter.mp e.2).1
        have hn_42k : (42000 : ℝ) ≤ (n : ℝ) := by nlinarith
        linarith
      rcases h69_c2 H3L hH3L_lin hH3L_r0 r3ord hH3L_ord (fun _ => Finset.range m2') hlists2 with
        ⟨φ2_nat, hφ2_prop, hφ2_ab, hφ2_mem⟩
      have hφ2_lt : ∀ e : {e // e ∈ H3L}, φ2_nat e < m2' := fun e =>
        Finset.mem_range.mp (hφ2_mem e)
      exact ⟨m2', hm2'_target, castColouring φ2_nat hφ2_lt,
        isProperColouring_cast hφ2_lt hφ2_prop, isAlphaBounded_cast hφ2_lt hφ2_ab⟩
  rcases hclaim2 with ⟨m2', hm2'_bound, φ2', hφ2'_prop, hφ2'_ab⟩
  -- Combine φ1' (on W2L) and φ2' (on H3L) into [mmed, mmed + m1' + m2')
  let mavail : ℕ := Nat.floor ((1 - 3 * p.σ / 2) * (n : ℝ))
  have hmavail_le : (mavail : ℝ) ≤ (1 - 3 * p.σ / 2) * (n : ℝ) :=
    Nat.floor_le (by nlinarith)
  have hmavail_gt : (1 - 3 * p.σ / 2) * (n : ℝ) - 1 < (mavail : ℝ) :=
    Nat.sub_one_lt_floor _
  have hm12_le_avail : m1' + m2' ≤ mavail := by
    have h1 : ((m1' + m2' : ℕ) : ℝ) ≤ (1 - 2 * p.σ) * (n : ℝ) := by
      push_cast; linarith
    have h2 : ((m1' + m2' : ℕ) : ℝ) < (mavail : ℝ) := by nlinarith
    exact_mod_cast h2.le
  have htot_le : ((mmed + mavail : ℕ) : ℝ) ≤ (1 - p.σ) * (n : ℝ) := by
    push_cast; nlinarith
  have htot_le_n : mmed + mavail ≤ n := by
    have : ((mmed + mavail : ℕ) : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  let φW2 : {e // e ∈ W2L} → Fin n := fun e =>
    ⟨mmed + (φ1' e).val, by have := (φ1' e).isLt; omega⟩
  let φH3 : {e // e ∈ H3L} → Fin n := fun e =>
    ⟨mmed + m1' + (φ2' e).val, by have := (φ2' e).isLt; omega⟩
  have hφW2_prop : IsProperColouring W2L φW2 := fun e f hne hint hEq =>
    hφ1'_prop e f hne hint (Fin.ext (by have := congrArg Fin.val hEq; dsimp [φW2] at this; omega))
  have hφH3_prop : IsProperColouring H3L φH3 := fun e f hne hint hEq =>
    hφ2'_prop e f hne hint (Fin.ext (by have := congrArg Fin.val hEq; dsimp [φH3] at this; omega))
  have hcross_12 : ∀ (e : {e // e ∈ H3L}) (f : {f // f ∈ W2L}), e.1 ∩ f.1 ≠ ∅ → φH3 e ≠ φW2 f := by
    intro e f _ hEq
    have hval := congrArg Fin.val hEq
    dsimp [φH3, φW2] at hval
    have := (φ1' f).isLt
    omega
  let φL2 : {e // e ∈ W2L ∪ H3L} → Fin n := combineColourings φW2 φH3
  have hφL2_prop : IsProperColouring (W2L ∪ H3L) φL2 :=
    isProperColouring_combine hφW2_prop hφH3_prop hcross_12
  -- Claim 3: Colour HGL using C_good = Ico mmed (mmed + mavail) \ Chuge_nat
  let Hhuge := H.filter (fun e => IsHuge p n e)
  have hHhuge_sub_H3L : Hhuge ⊆ H3L := by
    intro e he
    refine Finset.mem_filter.mpr ⟨hHhuge_sub_H3 he, ?_⟩
    have hh : p.β * (n : ℝ) / 4 ≤ (e.card : ℝ) := (Finset.mem_filter.mp he).2
    have hlt : (p.r0 : ℝ) < (e.card : ℝ) := lt_of_lt_of_le hr0_huge hh
    exact_mod_cast hlt
  let Chuge_nat : Finset ℕ := Hhuge.attach.image (fun e =>
    (φH3 ⟨e.1, hHhuge_sub_H3L e.2⟩).val)
  have hChuge_card : (Chuge_nat.card : ℝ) ≤ p.σ * (n : ℝ) / 8 := by
    have h1 : Chuge_nat.card ≤ Hhuge.card := by
      calc
        Chuge_nat.card ≤ Hhuge.attach.card := Finset.card_image_le
        _ = Hhuge.card := Finset.card_attach
    exact le_trans (Nat.cast_le.mpr h1) hHhuge_card
  let C_good : Finset ℕ := Finset.Ico mmed (mmed + mavail) \ Chuge_nat
  have hCgood_card : (1 - 7 * p.σ / 4) * (n : ℝ) ≤ (C_good.card : ℝ) := by
    have h1 : (Finset.Ico mmed (mmed + mavail)).card - Chuge_nat.card ≤ C_good.card :=
      Finset.le_card_sdiff _ _
    have h2 : ((Finset.Ico mmed (mmed + mavail)).card : ℝ) - (Chuge_nat.card : ℝ) ≤
        (C_good.card : ℝ) := by
      have h1R : (((Finset.Ico mmed (mmed + mavail)).card - Chuge_nat.card : ℕ) : ℝ) ≤
          (C_good.card : ℝ) := Nat.cast_le.mpr h1
      exact le_trans (nat_cast_sub_ge _ _) h1R
    have hico : (Finset.Ico mmed (mmed + mavail)).card = mavail := by simp
    rw [hico] at h2
    nlinarith
  let lists3 : {e // e ∈ HGL} → Finset ℕ := fun e =>
    C_good \ ((edgeNB (W2L ∪ H3L) e.1).attach.image (fun f =>
      (φL2 ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).val))
  have hHGL_lin : IsLinearHypergraph HGL := isLinearHypergraph_subset hH hHGL_sub_H
  have hHGL_r0 : ∀ e ∈ HGL, p.r0 ≤ e.card := fun e he => le_of_lt (Finset.mem_filter.mp he).2
  have hHGL_ord : IsLinearOrderOn HGL rG :=
    isLinearOrderOn_subset hrG (Finset.filter_subset _ _)
  have hlists3 : ∀ e : {e // e ∈ HGL},
      (dPre HGL rG e.1 : ℝ) + (p.σ / 4) * (n : ℝ) ≤ ((lists3 e).card : ℝ) := by
    intro e
    have hnb_sub : edgeNB (W2L ∪ H3L) e.1 ⊆ edgeNB (W2 ∪ H3) e.1 :=
      edgeNB_subset (Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _)) e.1
    have himg_le : (((edgeNB (W2L ∪ H3L) e.1).attach.image (fun f =>
        (φL2 ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).val)).card : ℝ) ≤
        ((edgeNB (W2 ∪ H3) e.1).card : ℝ) := by
      have h1 : ((edgeNB (W2L ∪ H3L) e.1).attach.image (fun f =>
          (φL2 ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).val)).card ≤ (edgeNB (W2 ∪ H3) e.1).card :=
        le_trans Finset.card_image_le (by rw [Finset.card_attach]; exact Finset.card_le_card hnb_sub)
      exact_mod_cast h1
    have hsdiff : (C_good.card : ℝ) -
        (((edgeNB (W2L ∪ H3L) e.1).attach.image (fun f =>
          (φL2 ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).val)).card : ℝ) ≤ ((lists3 e).card : ℝ) := by
      have h1 := Finset.le_card_sdiff
        ((edgeNB (W2L ∪ H3L) e.1).attach.image (fun f =>
          (φL2 ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).val)) C_good
      exact le_trans (nat_cast_sub_ge _ _) (Nat.cast_le.mpr h1)
    have hd1 : (dPre HGL rG e.1 : ℝ) ≤ (dPre (Hgood2 ∪ Hgood1) rG e.1 : ℝ) :=
      Nat.cast_le.mpr (dPre_subset (Finset.filter_subset _ _) e.1)
    have hd2 := hdpre_G e.1 (Finset.mem_filter.mp e.2).1
    linarith
  rcases h69_c3 HGL hHGL_lin hHGL_r0 rG hHGL_ord lists3 hlists3 with
    ⟨φG_nat, hφG_prop, hφG_ab, hφG_mem⟩
  have hφG_lt : ∀ e : {e // e ∈ HGL}, φG_nat e < n := fun e => by
    have h1 := Finset.mem_sdiff.mp (hφG_mem e)
    have h2 := Finset.mem_sdiff.mp h1.1
    exact lt_of_lt_of_le (Finset.mem_Ico.mp h2.1).2 htot_le_n
  have hφG_ge : ∀ e : {e // e ∈ HGL}, mmed ≤ φG_nat e := fun e => by
    have h1 := Finset.mem_sdiff.mp (hφG_mem e)
    have h2 := Finset.mem_sdiff.mp h1.1
    exact (Finset.mem_Ico.mp h2.1).1
  have hφG_lt_tot : ∀ e : {e // e ∈ HGL}, φG_nat e < mmed + mavail := fun e => by
    have h1 := Finset.mem_sdiff.mp (hφG_mem e)
    have h2 := Finset.mem_sdiff.mp h1.1
    exact (Finset.mem_Ico.mp h2.1).2
  have hφG_not_huge : ∀ e : {e // e ∈ HGL}, φG_nat e ∉ Chuge_nat := fun e => by
    have h1 := Finset.mem_sdiff.mp (hφG_mem e)
    exact (Finset.mem_sdiff.mp h1.1).2
  let φG : {e // e ∈ HGL} → Fin n := castColouring φG_nat hφG_lt
  have hφG_prop' : IsProperColouring HGL φG := isProperColouring_cast hφG_lt hφG_prop
  have hφG_ab' : IsAlphaBounded (p.β / 5) n HGL φG := isAlphaBounded_cast hφG_lt hφG_ab
  have hcross_L2_G : ∀ (e : {e // e ∈ HGL}) (f : {f // f ∈ W2L ∪ H3L}),
      e.1 ∩ f.1 ≠ ∅ → φG e ≠ φL2 f := by
    intro e f hint hEq
    have hne : f.1 ≠ e.1 := fun h =>
      Finset.disjoint_left.mp hdisj_L2L_GL f.2 (h ▸ e.2)
    have hmem_nb : f.1 ∈ edgeNB (W2L ∪ H3L) e.1 :=
      Finset.mem_filter.mpr ⟨f.2, hne, hint⟩
    have hmem_img : (φL2 f).val ∈ (edgeNB (W2L ∪ H3L) e.1).attach.image (fun x =>
        (φL2 ⟨x.1, (Finset.mem_filter.mp x.2).1⟩).val) :=
      Finset.mem_image.mpr ⟨⟨f.1, hmem_nb⟩, Finset.mem_attach _ _, rfl⟩
    have hnot : φG_nat e ∉ (edgeNB (W2L ∪ H3L) e.1).attach.image (fun x =>
        (φL2 ⟨x.1, (Finset.mem_filter.mp x.2).1⟩).val) :=
      (Finset.mem_sdiff.mp (hφG_mem e)).2
    have hval : φG_nat e = (φL2 f).val := congrArg Fin.val hEq
    exact hnot (hval ▸ hmem_img)
  let φL : {e // e ∈ (W2L ∪ H3L) ∪ HGL} → Fin n := combineColourings φL2 φG
  have hφL_prop : IsProperColouring ((W2L ∪ H3L) ∪ HGL) φL :=
    isProperColouring_combine hφL2_prop hφG_prop' hcross_L2_G
  let φM : {e // e ∈ Hmed} → Fin n := fun e =>
    ⟨(φmed e).val, lt_of_lt_of_le (φmed e).isLt (le_trans (Nat.le_add_right _ _) htot_le_n)⟩
  have hφM_prop : IsProperColouring Hmed φM := fun e f hne hint hEq =>
    hφmed_prop e f hne hint (Fin.ext (congrArg (Fin.val : Fin n → ℕ) hEq))
  have hφL_ge : ∀ e : {e // e ∈ (W2L ∪ H3L) ∪ HGL}, mmed ≤ (φL e).val := by
    intro e
    by_cases h1 : e.1 ∈ W2L ∪ H3L
    · simp only [φL, combineColourings, h1, ↓reduceDIte]
      by_cases h2 : e.1 ∈ W2L
      · simp only [φL2, combineColourings, h2, ↓reduceDIte, φW2]; omega
      · simp only [φL2, combineColourings, h2, ↓reduceDIte, φH3]; omega
    · simp only [φL, combineColourings, h1, ↓reduceDIte, φG, castColouring]
      exact hφG_ge _
  have hφL_lt_tot : ∀ e : {e // e ∈ (W2L ∪ H3L) ∪ HGL}, (φL e).val < mmed + mavail := by
    intro e
    by_cases h1 : e.1 ∈ W2L ∪ H3L
    · simp only [φL, combineColourings, h1, ↓reduceDIte]
      by_cases h2 : e.1 ∈ W2L
      · simp only [φL2, combineColourings, h2, ↓reduceDIte, φW2]
        have := (φ1' ⟨e.1, h2⟩).isLt; omega
      · simp only [φL2, combineColourings, h2, ↓reduceDIte, φH3]
        have := (φ2' ⟨e.1, (Finset.mem_union.mp h1).resolve_left h2⟩).isLt; omega
    · simp only [φL, combineColourings, h1, ↓reduceDIte, φG, castColouring]
      exact hφG_lt_tot _
  have hcross_M_L : ∀ (e : {e // e ∈ (W2L ∪ H3L) ∪ HGL}) (f : {f // f ∈ Hmed}),
      e.1 ∩ f.1 ≠ ∅ → φL e ≠ φM f := by
    intro e f _ hEq
    have hval := congrArg Fin.val hEq
    have h1 := hφL_ge e
    have h2 := (φmed f).isLt
    dsimp [φM] at hval
    omega
  let φ_all : {e // e ∈ Hmed ∪ ((W2L ∪ H3L) ∪ HGL)} → Fin n := combineColourings φM φL
  -- Transfer via hpart_H
  have hTypeA_union : TypeA p n (Hmed ∪ ((W2L ∪ H3L) ∪ HGL)) φ_all := by
    refine ⟨isProperColouring_combine hφM_prop hφL_prop hcross_M_L, ?_, ?_⟩
    · -- coloursUsed ≤ (1 - σ) n
      have hsub : coloursUsed (Hmed ∪ ((W2L ∪ H3L) ∪ HGL)) φ_all ⊆
          Finset.univ.filter (fun c : Fin n => c.val < mmed + mavail) := by
        intro c hc
        rw [coloursUsed_combine hdisj_M_L] at hc
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp hc with hM | hL
        · rcases Finset.mem_image.mp hM with ⟨e, _, rfl⟩
          exact lt_of_lt_of_le (φmed e).isLt (Nat.le_add_right _ _)
        · rcases Finset.mem_image.mp hL with ⟨e, _, rfl⟩
          exact hφL_lt_tot e
      have hcard : (coloursUsed (Hmed ∪ ((W2L ∪ H3L) ∪ HGL)) φ_all).card ≤ mmed + mavail :=
        le_trans (Finset.card_le_card hsub) (fin_filter_lt_card htot_le_n).le
      exact le_trans (Nat.cast_le.mpr hcard) htot_le
    · let Cmed : Finset (Fin n) := Finset.univ.filter (fun c : Fin n => c.val < mmed)
      have hCmed_card : Cmed.card = mmed :=
        fin_filter_lt_card (le_trans (Nat.le_add_right _ _) htot_le_n)
      refine ⟨Cmed, show (Cmed.card : ℝ) ≤ p.γ1 * (n : ℝ) from by rw [hCmed_card]; exact hmmed,
        ?_, ?_, ?_, ?_⟩
      · intro e hmed
        have heM : e.1 ∈ Hmed := Finset.mem_filter.mpr ⟨hpart_H.symm ▸ e.2, hmed.2⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [φ_all, combineColourings, heM, ↓reduceDIte, φM]
        exact (φmed ⟨e.1, heM⟩).isLt
      · intro c hc
        have hclt : c.val < mmed := (Finset.mem_filter.mp hc).2
        rw [cover_combine hdisj_M_L]
        have hLempty : cover ((W2L ∪ H3L) ∪ HGL) φL c = ∅ :=
          cover_eq_empty_of_not_used (fun e hEq => by
            have := congrArg Fin.val hEq
            have := hφL_ge e
            omega)
        rw [hLempty, Finset.union_empty]
        let c' : Fin mmed := ⟨c.val, hclt⟩
        have hcov_eq : cover Hmed φM c = cover Hmed φmed c' := by
          unfold cover; congr 1; ext e; simp [φM, c', Fin.ext_iff]
        rw [hcov_eq]
        exact le_trans (cover_card_le_of_alphaBounded hφmed_ab
          (fun e he => by exact_mod_cast (Finset.mem_filter.mp he).2) (Nat.cast_nonneg _) c')
          (max_le hr0_n le_rfl)
      · intro c hc hnhuge
        have hcge : mmed ≤ c.val := by
          have : ¬ c.val < mmed := fun h => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          omega
        rw [cover_combine hdisj_M_L, cover_combine hdisj_L2L_GL, cover_combine hdisj_W2L_H3L]
        have hMempty : cover Hmed φM c = ∅ :=
          cover_eq_empty_of_not_used (fun e hEq => by
            have := congrArg Fin.val hEq; dsimp [φM] at this; have := (φmed e).isLt; omega)
        rw [hMempty, Finset.empty_union]
        have hnhuge_W2 : ¬ HasHugeInClass p n W2L φW2 c := fun h =>
          hnhuge ((hasHugeInClass_combine_iff hdisj_M_L _ _ c).mpr
            (Or.inr ((hasHugeInClass_combine_iff hdisj_L2L_GL _ _ c).mpr
              (Or.inl ((hasHugeInClass_combine_iff hdisj_W2L_H3L _ _ c).mpr (Or.inl h))))))
        have hnhuge_H3 : ¬ HasHugeInClass p n H3L φH3 c := fun h =>
          hnhuge ((hasHugeInClass_combine_iff hdisj_M_L _ _ c).mpr
            (Or.inr ((hasHugeInClass_combine_iff hdisj_L2L_GL _ _ c).mpr
              (Or.inl ((hasHugeInClass_combine_iff hdisj_W2L_H3L _ _ c).mpr (Or.inr h))))))
        have hnhuge_G : ¬ HasHugeInClass p n HGL φG c := fun h =>
          hnhuge ((hasHugeInClass_combine_iff hdisj_M_L _ _ c).mpr
            (Or.inr ((hasHugeInClass_combine_iff hdisj_L2L_GL _ _ c).mpr (Or.inr h))))
        have hcov_G : ((cover HGL φG c).card : ℝ) ≤ p.β * (n : ℝ) / 4 := by
          have h := cover_card_le_of_no_huge hφG_ab' (by positivity) (c := c) (M := p.β * (n : ℝ) / 4)
            (fun e hφe => by by_contra hgt; push_neg at hgt; exact hnhuge_G ⟨e, hφe, hgt.le⟩)
          exact le_trans h (max_le le_rfl (by nlinarith only [hβ0, hn_pos]))
        have hcov_L2 : ((cover W2L φW2 c ∪ cover H3L φH3 c).card : ℝ) ≤ p.β * (n : ℝ) / 4 := by
          by_cases hlt : c.val < mmed + m1'
          · have hH3e : cover H3L φH3 c = ∅ :=
              cover_eq_empty_of_not_used (fun e hEq => by
                have := congrArg Fin.val hEq; dsimp [φH3] at this; omega)
            rw [hH3e, Finset.union_empty]
            let c1 : Fin m1' := ⟨c.val - mmed, by omega⟩
            have hcov_eq : cover W2L φW2 c = cover W2L φ1' c1 := by
              unfold cover; congr 1; ext e
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, φW2, c1, Fin.ext_iff]
              omega
            rw [hcov_eq]
            have h := cover_card_le_of_no_huge hφ1'_ab (by positivity) (c := c1) (M := p.β * (n : ℝ) / 4)
              (fun e hφe => by
                by_contra hgt; push_neg at hgt
                refine hnhuge_W2 ⟨e, ?_, hgt.le⟩
                apply Fin.ext; dsimp [φW2]; have := congrArg Fin.val hφe; dsimp [c1] at this; omega)
            exact le_trans h (max_le le_rfl (by nlinarith only [hβ0, hn_pos]))
          · have hW2e : cover W2L φW2 c = ∅ :=
              cover_eq_empty_of_not_used (fun e hEq => by
                have := congrArg Fin.val hEq; dsimp [φW2] at this; have := (φ1' e).isLt; omega)
            rw [hW2e, Finset.empty_union]
            by_cases hlt2 : c.val < mmed + m1' + m2'
            · let c2 : Fin m2' := ⟨c.val - (mmed + m1'), by omega⟩
              have hcov_eq : cover H3L φH3 c = cover H3L φ2' c2 := by
                unfold cover; congr 1; ext e
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, φH3, c2, Fin.ext_iff]
                omega
              rw [hcov_eq]
              have h := cover_card_le_of_no_huge hφ2'_ab (by positivity) (c := c2) (M := p.β * (n : ℝ) / 4)
                (fun e hφe => by
                  by_contra hgt; push_neg at hgt
                  refine hnhuge_H3 ⟨e, ?_, hgt.le⟩
                  apply Fin.ext; dsimp [φH3]; have := congrArg Fin.val hφe; dsimp [c2] at this; omega)
              exact le_trans h (max_le le_rfl (by nlinarith only [hβ0, hn_pos]))
            · have hH3e : cover H3L φH3 c = ∅ :=
                cover_eq_empty_of_not_used (fun e hEq => by
                  have := congrArg Fin.val hEq; dsimp [φH3] at this; have := (φ2' e).isLt; omega)
              rw [hH3e, Finset.card_empty, Nat.cast_zero]
              positivity
        have hunion_le : (((cover W2L φW2 c ∪ cover H3L φH3 c) ∪ cover HGL φG c).card : ℝ) ≤
            ((cover W2L φW2 c ∪ cover H3L φH3 c).card : ℝ) + ((cover HGL φG c).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
        linarith
      · intro c hhuge
        -- Every huge edge is in H3L, so c.val ∈ Chuge_nat
        rcases hhuge with ⟨e, hφe, he_huge⟩
        have he_Hhuge : e.1 ∈ Hhuge := Finset.mem_filter.mpr ⟨hpart_H.symm ▸ e.2, he_huge⟩
        have he_H3L : e.1 ∈ H3L := hHhuge_sub_H3L he_Hhuge
        have he_notM : e.1 ∉ Hmed := Finset.disjoint_right.mp hdisj_M_L
          (Finset.mem_union_left _ (Finset.mem_union_right _ he_H3L))
        have he_notW2 : e.1 ∉ W2L := Finset.disjoint_right.mp hdisj_W2L_H3L he_H3L
        have hφe_H3 : φH3 ⟨e.1, he_H3L⟩ = c := by
          have he_L2 : e.1 ∈ W2L ∪ H3L := Finset.mem_union_right _ he_H3L
          simpa [φ_all, φL, φL2, combineColourings, he_notM, he_L2, he_notW2] using hφe
        have hc_huge : c.val ∈ Chuge_nat := by
          refine Finset.mem_image.mpr ⟨⟨e.1, he_Hhuge⟩, Finset.mem_attach _ _, ?_⟩
          exact congrArg Fin.val hφe_H3
        have hc_ge_m1 : mmed + m1' ≤ c.val := by
          have := congrArg Fin.val hφe_H3; dsimp [φH3] at this; omega
        have hc_lt_m2 : c.val < mmed + m1' + m2' := by
          have := congrArg Fin.val hφe_H3; dsimp [φH3] at this
          have := (φ2' ⟨e.1, he_H3L⟩).isLt; omega
        rw [classCard_combine hdisj_M_L, classCard_combine hdisj_L2L_GL,
            classCard_combine hdisj_W2L_H3L]
        have hM0 : classCard Hmed φM c = 0 :=
          classCard_eq_zero_of_not_mem_used (fun f hEq => by
            have := congrArg Fin.val hEq; dsimp [φM] at this; have := (φmed f).isLt; omega)
        have hW20 : classCard W2L φW2 c = 0 :=
          classCard_eq_zero_of_not_mem_used (fun f hEq => by
            have := congrArg Fin.val hEq; dsimp [φW2] at this; have := (φ1' f).isLt; omega)
        have hG0 : classCard HGL φG c = 0 :=
          classCard_eq_zero_of_not_mem_used (fun f hEq => by
            have := congrArg Fin.val hEq; dsimp [φG, castColouring] at this
            exact hφG_not_huge f (this ▸ hc_huge))
        let c2 : Fin m2' := ⟨c.val - (mmed + m1'), by omega⟩
        have hH3_eq : classCard H3L φH3 c = classCard H3L φ2' c2 := by
          unfold classCard; congr 1; ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, φH3, c2, Fin.ext_iff]
          omega
        have hφ2'_e : φ2' ⟨e.1, he_H3L⟩ = c2 := by
          apply Fin.ext; have := congrArg Fin.val hφe_H3; dsimp [φH3, c2] at this ⊢; omega
        have hH3_1 : classCard H3L φ2' c2 = 1 :=
          classCard_eq_one_of_alphaBounded_large hφ2'_ab (by nlinarith) hφ2'_e he_huge
        omega
  exact typeA_of_eq hpart_H ⟨φ_all, hTypeA_union⟩

set_option maxHeartbeats 1200000 in
/-- Case 2.2: `(1 - δ) √n ≤ r3 ≤ √n / (1 - 4σ)`, constructing a Type B colouring of `H`. -/
lemma case22_typeB {V : Type} [Fintype V] [DecidableEq V]
    {p : EFLParams} {n r2 r3 : ℕ} (hnV : Fintype.card V = n) (hn2 : 2 ≤ n)
    {H W1 W2 Hleft1 Hleft2 Hgood2 Hgood1 : Finset (Finset V)} (hH : IsLinearHypergraph H)
    (hγ2_0 : 0 < p.γ2) (hγ2_le : p.γ2 ≤ 1 / 100)
    (hδ0 : 0 < p.δ) (hδ_small : p.δ ≤ 1 / 10000000) (hδ_γ2 : p.δ < p.γ2 ^ 20)
    (hσ0 : 0 < p.σ) (hσ4 : p.σ ≤ 1 / 4)
    (hγ1_0 : 0 < p.γ1) (hγ1_γ2 : p.γ1 ≤ p.γ2 / 4)
    (hβ0 : 0 < p.β) (hβ_γ1 : p.β ≤ p.γ1 / 4)
    (hr0_huge : (p.r0 : ℝ) < p.β * (n : ℝ) / 4)
    (hn_δ : (4 / p.δ) ^ 2 ≤ (n : ℝ))
    (hn_γ2 : 6 / p.γ2 ≤ (n : ℝ))
    (hn_r0_r2 : 2 * (p.r0 : ℝ) / p.γ2 ^ 10 ≤ (1 - p.δ) * Real.sqrt (n : ℝ))
    (hHhuge_card : ((H.filter (fun e => IsHuge p n e)).card : ℝ) ≤ p.σ * (n : ℝ) / 8)
    (hHhuge_sub_L2 : H.filter (fun e => IsHuge p n e) ⊆ Hleft2)
    (hW1_sub : W1 ⊆ H) (hW2_sub : W2 ⊆ Hleft2) (hL1_sub : Hleft1 ⊆ H)
    (hL2_sub : Hleft2 ⊆ H) (hG2_sub : Hgood2 ⊆ Hleft1) (hG1_sub : Hgood1 ⊆ H)
    (hdisj_L2_G2 : Disjoint Hleft2 Hgood2)
    (hdisj_L2G2_G1 : Disjoint (Hleft2 ∪ Hgood2) Hgood1)
    (hpart_H : H = (Hleft2 ∪ Hgood2) ∪ Hgood1)
    (hW1_vol : p.γ2 ^ 20 ≤ volume n W1)
    (hW1_max : ∀ e ∈ W1, (e.card : ℝ) ≤ (r2 : ℝ) / p.γ2 ^ 10)
    (hW2_vol : 1 - p.δ ^ 3 ≤ volume n W2)
    (hW2_ext : ∀ e ∈ W2, IsFPPExtremal p n e ∧ (e.card : ℝ) < (1 + p.δ) * Real.sqrt (n : ℝ))
    (hL1_min : ∀ e ∈ Hleft1, r2 ≤ e.card)
    (hL2_min : ∀ e ∈ Hleft2, r3 ≤ e.card)
    (hr3_ge : (1 - p.δ) * Real.sqrt (n : ℝ) ≤ (r3 : ℝ))
    (h51_inst : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
      (∀ e ∈ S, (1 - p.δ) * Real.sqrt (n : ℝ) ≤ (e.card : ℝ)) →
      ∃ φ : {e // e ∈ S} → Fin n, IsProperColouring S φ ∧ ∀ c : Fin n, classCard S φ c ≤ 2)
    (r2ord : Finset V → Finset V → Prop) (hr2ord : IsLinearOrderOn Hgood2 r2ord)
    (hdpre_G2 : ∀ e ∈ Hgood2,
      ((edgeNB Hleft2 e).card : ℝ) + (dPre Hgood2 r2ord e : ℝ) ≤ (1 - 2 * p.σ) * (n : ℝ))
    (r1ord : Finset V → Finset V → Prop) (hr1ord : IsLinearOrderOn Hgood1 r1ord)
    (hdpre_G1 : ∀ e ∈ Hgood1,
      ((edgeNB (Hleft2 ∪ Hgood2) e).card : ℝ) + (dPre Hgood1 r1ord e : ℝ) ≤ (p.γ2 / 2) * (n : ℝ))
    (hG1_min : ∀ e ∈ Hgood1, p.r1 ≤ e.card)
    (h69_c4 : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
      (∀ e ∈ S, p.r0 ≤ e.card) →
      ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn S rho →
      ∀ lists : {e // e ∈ S} → Finset ℕ,
        (∀ e : {e // e ∈ S}, (dPre S rho e.1 : ℝ) + p.σ * (n : ℝ) ≤ ((lists e).card : ℝ)) →
        ∃ φ : {e // e ∈ S} → ℕ,
          IsProperColouringGen S φ ∧ IsAlphaBoundedGen (p.β / 5) n S φ ∧
          ∀ e : {e // e ∈ S}, φ e ∈ lists e)
    (h69_c5 : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
      (∀ e ∈ S, p.r1 ≤ e.card) →
      ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn S rho →
      ∀ lists : {e // e ∈ S} → Finset ℕ,
        (∀ e : {e // e ∈ S}, (dPre S rho e.1 : ℝ) + (p.γ2 / 3) * (n : ℝ) ≤ ((lists e).card : ℝ)) →
        ∃ φ : {e // e ∈ S} → ℕ,
          IsProperColouringGen S φ ∧ IsAlphaBoundedGen (p.γ1 / 2) n S φ ∧
          ∀ e : {e // e ∈ S}, φ e ∈ lists e) :
    ∃ φ : {e // e ∈ H} → Fin n, TypeB p n H φ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn2
  have hn_1 : 1 ≤ n := le_trans (by norm_num) hn2
  -- Step 1: Every edge in H has size < δ n / 2
  have hall_small : ∀ e ∈ H, (e.card : ℝ) < p.δ * (n : ℝ) / 2 := by
    intro e he
    by_contra hge
    push_neg at hge
    have he_notW2 : e ∉ W2 := by
      intro heW2
      have hlt := (hW2_ext e heW2).2
      have hsq_ge : 4 / p.δ ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by positivity) hn_pos.le]
        exact hn_δ
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hprod : 4 ≤ p.δ * Real.sqrt (n : ℝ) := by
        have := (div_le_iff₀ hδ0).mp hsq_ge
        linarith
      have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hcmp : (1 + p.δ) * Real.sqrt (n : ℝ) < p.δ * (n : ℝ) / 2 := by
        have h1 : 2 * (1 + p.δ) < p.δ * Real.sqrt (n : ℝ) := by linarith
        have h2 : 2 * (1 + p.δ) * Real.sqrt (n : ℝ) < (p.δ * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
          mul_lt_mul_of_pos_right h1 hsq_pos
        nlinarith
      linarith
    have hdisj_e : Disjoint W2 {e} := Finset.disjoint_singleton_right.mpr he_notW2
    have hvol_sum := volume_add_le_one_of_disjoint hnV hn2 hH
      (Finset.Subset.trans hW2_sub hL2_sub) (Finset.singleton_subset_iff.mpr he) hdisj_e
    have hvol_e : volume n {e} ≤ p.δ ^ 3 := by linarith
    have he2 : (2 : ℝ) ≤ (e.card : ℝ) := by
      have h4_le : 4 / p.δ ≤ (4 / p.δ) ^ 2 := by
        have : (1 : ℝ) ≤ 4 / p.δ := by
          rw [le_div_iff₀ hδ0]; linarith
        nlinarith
      have : 4 ≤ (n : ℝ) * p.δ := (div_le_iff₀ hδ0).mp (le_trans h4_le hn_δ)
      linarith
    have he1 : 1 ≤ e.card := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (e.card : ℝ))
    have hch_n_pos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hn2
    have hvol_eq : volume n {e} = ((e.card.choose 2 : ℕ) : ℝ) / ((n.choose 2 : ℕ) : ℝ) := by
      simp [volume]
    rw [hvol_eq, div_le_iff₀ hch_n_pos] at hvol_e
    have h2e : (e.card : ℝ) * ((e.card : ℝ) - 1) ≤ p.δ ^ 3 * ((n : ℝ) * ((n : ℝ) - 1)) := by
      have h1 : 2 * ((e.card.choose 2 : ℕ) : ℝ) ≤ 2 * (p.δ ^ 3 * ((n.choose 2 : ℕ) : ℝ)) := by
        linarith only [hvol_e]
      calc
        (e.card : ℝ) * ((e.card : ℝ) - 1)
          = 2 * ((e.card.choose 2 : ℕ) : ℝ) := (two_mul_choose_two_real he1).symm
        _ ≤ 2 * (p.δ ^ 3 * ((n.choose 2 : ℕ) : ℝ)) := h1
        _ = p.δ ^ 3 * (2 * ((n.choose 2 : ℕ) : ℝ)) := by ring
        _ = p.δ ^ 3 * ((n : ℝ) * ((n : ℝ) - 1)) := by rw [two_mul_choose_two_real hn_1]
    have hsub : p.δ * (n : ℝ) / 4 ≤ (e.card : ℝ) - 1 := by linarith only [hge, he2]
    have hlow : (p.δ * (n : ℝ) / 2) * (p.δ * (n : ℝ) / 4) ≤ (e.card : ℝ) * ((e.card : ℝ) - 1) := by
      have hnn1 : 0 ≤ p.δ * (n : ℝ) / 2 := by positivity
      have hnn2 : 0 ≤ p.δ * (n : ℝ) / 4 := by positivity
      exact mul_le_mul hge hsub hnn2 (le_trans hnn1 hge)
    have hhi : p.δ ^ 3 * ((n : ℝ) * ((n : ℝ) - 1)) ≤ p.δ ^ 3 * (n : ℝ) ^ 2 := by
      have hδ3_nn : 0 ≤ p.δ ^ 3 := pow_nonneg hδ0.le 3
      nlinarith only [hδ3_nn, hn_pos]
    have hcmp2 : p.δ ^ 2 * (n : ℝ) ^ 2 / 8 ≤ p.δ ^ 3 * (n : ℝ) ^ 2 := by
      linarith only [hlow, h2e, hhi]
    have hpos : 0 < p.δ ^ 2 * (n : ℝ) ^ 2 := mul_pos (sq_pos_of_pos hδ0) (sq_pos_of_pos hn_pos)
    nlinarith only [hcmp2, hpos, hδ_small]
  -- Step 2: W1 ∩ W2 ≠ ∅ gives r2 ≥ 2 r0, so Hgood2 edges have size ≥ r0 and Hmed ⊆ Hgood1
  have hr2_ge : 2 * p.r0 ≤ r2 := by
    have hnot_disj : ¬ Disjoint W1 W2 := by
      intro hd
      have hsum := volume_add_le_one_of_disjoint hnV hn2 hH hW1_sub
        (Finset.Subset.trans hW2_sub hL2_sub) hd
      have hδ2_le : p.δ ^ 2 ≤ p.δ := by nlinarith only [hδ0, hδ_small]
      have hδ3_lt : p.δ ^ 3 < p.δ := by nlinarith only [hδ0, hδ_small, hδ2_le]
      have : 1 < p.γ2 ^ 20 + (1 - p.δ ^ 3) := by linarith only [hδ3_lt, hδ_γ2]
      linarith only [hsum, hW1_vol, hW2_vol, this]
    rw [Finset.not_disjoint_iff] at hnot_disj
    rcases hnot_disj with ⟨e, heW1, heW2⟩
    have h1 := hW1_max e heW1
    have h2 : (r3 : ℝ) ≤ (e.card : ℝ) := by exact_mod_cast hL2_min e (hW2_sub heW2)
    have h3 : (1 - p.δ) * Real.sqrt (n : ℝ) ≤ (r2 : ℝ) / p.γ2 ^ 10 := le_trans hr3_ge (le_trans h2 h1)
    have h4 : 2 * (p.r0 : ℝ) / p.γ2 ^ 10 ≤ (r2 : ℝ) / p.γ2 ^ 10 := le_trans hn_r0_r2 h3
    have hγ2_pos : 0 < p.γ2 ^ 10 := by positivity
    have h5 : 2 * (p.r0 : ℝ) ≤ (r2 : ℝ) := by
      have := (div_le_div_iff_of_pos_right hγ2_pos).mp h4
      exact this
    exact_mod_cast h5
  -- Step 3: Apply Lemma 5.1 to Hleft2
  have hL2_lin : IsLinearHypergraph Hleft2 := isLinearHypergraph_subset hH hL2_sub
  have hL2_size : ∀ e ∈ Hleft2, (1 - p.δ) * Real.sqrt (n : ℝ) ≤ (e.card : ℝ) := fun e he =>
    le_trans hr3_ge (by exact_mod_cast hL2_min e he)
  rcases h51_inst Hleft2 hL2_lin hL2_size with ⟨φ1, hφ1_prop, hφ1_c2⟩
  -- Step 4: Define Chuge_nat, C_nonhuge, Cmed_nat
  let Hhuge := H.filter (fun e => IsHuge p n e)
  let Chuge_nat : Finset ℕ := Hhuge.attach.image (fun e => (φ1 ⟨e.1, hHhuge_sub_L2 e.2⟩).val)
  have hChuge_card : (Chuge_nat.card : ℝ) ≤ p.σ * (n : ℝ) / 8 := by
    have h1 : Chuge_nat.card ≤ Hhuge.card :=
      le_trans Finset.card_image_le (by rw [Finset.card_attach])
    exact le_trans (Nat.cast_le.mpr h1) hHhuge_card
  let C_nonhuge : Finset ℕ := Finset.range n \ Chuge_nat
  have hCnonhuge_card : (1 - p.σ) * (n : ℝ) ≤ (C_nonhuge.card : ℝ) := by
    have h1 := Finset.le_card_sdiff Chuge_nat (Finset.range n)
    have h2 : ((Finset.range n).card : ℝ) - (Chuge_nat.card : ℝ) ≤ (C_nonhuge.card : ℝ) :=
      le_trans (nat_cast_sub_ge _ _) (Nat.cast_le.mpr h1)
    rw [Finset.card_range] at h2
    linarith
  let mmed_nat : ℕ := Nat.floor (p.γ2 * (n : ℝ))
  have hmmed_le_Cnh : mmed_nat ≤ C_nonhuge.card := by
    have h1 : (mmed_nat : ℝ) ≤ p.γ2 * (n : ℝ) := Nat.floor_le (by positivity)
    have h2 : (mmed_nat : ℝ) ≤ (C_nonhuge.card : ℝ) := by nlinarith
    exact_mod_cast h2
  rcases Finset.exists_subset_card_eq hmmed_le_Cnh with ⟨Cmed_nat, hCmed_sub, hCmed_card⟩
  -- Step 5: Claim 4 on Hgood2
  have hG2_sub_H : Hgood2 ⊆ H := Finset.Subset.trans hG2_sub hL1_sub
  have hG2_lin : IsLinearHypergraph Hgood2 := isLinearHypergraph_subset hH hG2_sub_H
  have hG2_r0 : ∀ e ∈ Hgood2, p.r0 ≤ e.card := fun e he => by
    have := hL1_min e (hG2_sub he); omega
  let lists4 : {e // e ∈ Hgood2} → Finset ℕ := fun e =>
    C_nonhuge \ ((edgeNB Hleft2 e.1).attach.image (fun f =>
      (φ1 ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).val))
  have hlists4 : ∀ e : {e // e ∈ Hgood2},
      (dPre Hgood2 r2ord e.1 : ℝ) + p.σ * (n : ℝ) ≤ ((lists4 e).card : ℝ) := by
    intro e
    have himg : (((edgeNB Hleft2 e.1).attach.image (fun f =>
        (φ1 ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).val)).card : ℝ) ≤ ((edgeNB Hleft2 e.1).card : ℝ) := by
      exact_mod_cast le_trans Finset.card_image_le (by rw [Finset.card_attach])
    have hsdiff : (C_nonhuge.card : ℝ) -
        (((edgeNB Hleft2 e.1).attach.image (fun f =>
          (φ1 ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).val)).card : ℝ) ≤ ((lists4 e).card : ℝ) :=
      le_trans (nat_cast_sub_ge _ _) (Nat.cast_le.mpr (Finset.le_card_sdiff _ _))
    have hd := hdpre_G2 e.1 e.2
    linarith
  rcases h69_c4 Hgood2 hG2_lin hG2_r0 r2ord hr2ord lists4 hlists4 with
    ⟨φ2_nat, hφ2_prop, hφ2_ab, hφ2_mem⟩
  have hφ2_lt : ∀ e : {e // e ∈ Hgood2}, φ2_nat e < n := fun e =>
    Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hφ2_mem e)).1).1
  have hφ2_not_huge : ∀ e : {e // e ∈ Hgood2}, φ2_nat e ∉ Chuge_nat := fun e =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hφ2_mem e)).1).2
  let φ2 : {e // e ∈ Hgood2} → Fin n := castColouring φ2_nat hφ2_lt
  have hφ2_prop' : IsProperColouring Hgood2 φ2 := isProperColouring_cast hφ2_lt hφ2_prop
  have hφ2_ab' : IsAlphaBounded (p.β / 5) n Hgood2 φ2 := isAlphaBounded_cast hφ2_lt hφ2_ab
  have hcross_12 : ∀ (e : {e // e ∈ Hgood2}) (f : {f // f ∈ Hleft2}),
      e.1 ∩ f.1 ≠ ∅ → φ2 e ≠ φ1 f := by
    intro e f hint hEq
    have hne : f.1 ≠ e.1 := fun h => Finset.disjoint_left.mp hdisj_L2_G2 f.2 (h ▸ e.2)
    have hmem_nb : f.1 ∈ edgeNB Hleft2 e.1 := Finset.mem_filter.mpr ⟨f.2, hne, hint⟩
    have hmem_img : (φ1 f).val ∈ (edgeNB Hleft2 e.1).attach.image (fun x =>
        (φ1 ⟨x.1, (Finset.mem_filter.mp x.2).1⟩).val) :=
      Finset.mem_image.mpr ⟨⟨f.1, hmem_nb⟩, Finset.mem_attach _ _, rfl⟩
    have hnot := (Finset.mem_sdiff.mp (hφ2_mem e)).2
    have hval : φ2_nat e = (φ1 f).val := congrArg Fin.val hEq
    exact hnot (hval ▸ hmem_img)
  let φ12 : {e // e ∈ Hleft2 ∪ Hgood2} → Fin n := combineColourings φ1 φ2
  have hφ12_prop : IsProperColouring (Hleft2 ∪ Hgood2) φ12 :=
    isProperColouring_combine hφ1_prop hφ2_prop' hcross_12
  -- Step 6: Claim 5 on Hgood1
  have hG1_lin : IsLinearHypergraph Hgood1 := isLinearHypergraph_subset hH hG1_sub
  let lists5 : {e // e ∈ Hgood1} → Finset ℕ := fun e =>
    Cmed_nat \ ((edgeNB (Hleft2 ∪ Hgood2) e.1).attach.image (fun f =>
      (φ12 ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).val))
  have hlists5 : ∀ e : {e // e ∈ Hgood1},
      (dPre Hgood1 r1ord e.1 : ℝ) + (p.γ2 / 3) * (n : ℝ) ≤ ((lists5 e).card : ℝ) := by
    intro e
    have himg : (((edgeNB (Hleft2 ∪ Hgood2) e.1).attach.image (fun f =>
        (φ12 ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).val)).card : ℝ) ≤
        ((edgeNB (Hleft2 ∪ Hgood2) e.1).card : ℝ) := by
      exact_mod_cast le_trans Finset.card_image_le (by rw [Finset.card_attach])
    have hsdiff : (Cmed_nat.card : ℝ) -
        (((edgeNB (Hleft2 ∪ Hgood2) e.1).attach.image (fun f =>
          (φ12 ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).val)).card : ℝ) ≤ ((lists5 e).card : ℝ) :=
      le_trans (nat_cast_sub_ge _ _) (Nat.cast_le.mpr (Finset.le_card_sdiff _ _))
    have hm_gt : p.γ2 * (n : ℝ) - 1 < (Cmed_nat.card : ℝ) := by
      rw [hCmed_card]; exact Nat.sub_one_lt_floor _
    have h1_le : 1 ≤ (p.γ2 / 6) * (n : ℝ) := by
      have := (div_le_iff₀ hγ2_0).mp hn_γ2
      linarith
    have hd := hdpre_G1 e.1 e.2
    linarith
  rcases h69_c5 Hgood1 hG1_lin hG1_min r1ord hr1ord lists5 hlists5 with
    ⟨φ3_nat, hφ3_prop, hφ3_ab, hφ3_mem⟩
  have hφ3_mem_Cmed : ∀ e : {e // e ∈ Hgood1}, φ3_nat e ∈ Cmed_nat := fun e =>
    (Finset.mem_sdiff.mp (hφ3_mem e)).1
  have hφ3_lt : ∀ e : {e // e ∈ Hgood1}, φ3_nat e < n := fun e =>
    Finset.mem_range.mp (Finset.mem_sdiff.mp (hCmed_sub (hφ3_mem_Cmed e))).1
  have hφ3_not_huge : ∀ e : {e // e ∈ Hgood1}, φ3_nat e ∉ Chuge_nat := fun e =>
    (Finset.mem_sdiff.mp (hCmed_sub (hφ3_mem_Cmed e))).2
  let φ3 : {e // e ∈ Hgood1} → Fin n := castColouring φ3_nat hφ3_lt
  have hφ3_prop' : IsProperColouring Hgood1 φ3 := isProperColouring_cast hφ3_lt hφ3_prop
  have hφ3_ab' : IsAlphaBounded (p.γ1 / 2) n Hgood1 φ3 := isAlphaBounded_cast hφ3_lt hφ3_ab
  have hcross_12_3 : ∀ (e : {e // e ∈ Hgood1}) (f : {f // f ∈ Hleft2 ∪ Hgood2}),
      e.1 ∩ f.1 ≠ ∅ → φ3 e ≠ φ12 f := by
    intro e f hint hEq
    have hne : f.1 ≠ e.1 := fun h => Finset.disjoint_left.mp hdisj_L2G2_G1 f.2 (h ▸ e.2)
    have hmem_nb : f.1 ∈ edgeNB (Hleft2 ∪ Hgood2) e.1 := Finset.mem_filter.mpr ⟨f.2, hne, hint⟩
    have hmem_img : (φ12 f).val ∈ (edgeNB (Hleft2 ∪ Hgood2) e.1).attach.image (fun x =>
        (φ12 ⟨x.1, (Finset.mem_filter.mp x.2).1⟩).val) :=
      Finset.mem_image.mpr ⟨⟨f.1, hmem_nb⟩, Finset.mem_attach _ _, rfl⟩
    have hnot := (Finset.mem_sdiff.mp (hφ3_mem e)).2
    have hval : φ3_nat e = (φ12 f).val := congrArg Fin.val hEq
    exact hnot (hval ▸ hmem_img)
  let φ_all : {e // e ∈ (Hleft2 ∪ Hgood2) ∪ Hgood1} → Fin n := combineColourings φ12 φ3
  -- Note: neither Hgood2 nor Hgood1 contains any huge edge (since Hhuge ⊆ Hleft2)
  have hG2_no_huge : ∀ e ∈ Hgood2, ¬ IsHuge p n e := fun e he hh =>
    Finset.disjoint_left.mp hdisj_L2_G2 (hHhuge_sub_L2 (Finset.mem_filter.mpr ⟨hG2_sub_H he, hh⟩)) he
  have hG1_no_huge : ∀ e ∈ Hgood1, ¬ IsHuge p n e := fun e he hh =>
    Finset.disjoint_left.mp hdisj_L2G2_G1
      (Finset.mem_union_left _ (hHhuge_sub_L2 (Finset.mem_filter.mpr ⟨hG1_sub he, hh⟩))) he
  have hTypeB_union : TypeB p n ((Hleft2 ∪ Hgood2) ∪ Hgood1) φ_all := by
    refine ⟨isProperColouring_combine hφ12_prop hφ3_prop' hcross_12_3, ?_, ?_⟩
    · refine ⟨W2, Finset.Subset.trans hW2_sub
        (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left),
        fun e he => (hW2_ext e he).1, ?_⟩
      have hδ2 : p.δ ^ 2 ≤ p.δ := by nlinarith only [hδ0, hδ_small]
      have hδ3 : p.δ ^ 3 ≤ p.δ := by nlinarith only [hδ0, hδ_small, hδ2]
      linarith only [hW2_vol, hδ3]
    · let Cmed : Finset (Fin n) := Finset.univ.filter (fun c : Fin n => c.val ∈ Cmed_nat)
      have hCmed_lt : ∀ x ∈ Cmed_nat, x < n := fun x hx =>
        Finset.mem_range.mp (Finset.mem_sdiff.mp (hCmed_sub hx)).1
      have hCmed_fin_card : Cmed.card = Cmed_nat.card := fin_filter_mem_card hCmed_lt
      refine ⟨Cmed, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hCmed_fin_card, hCmed_card]
        exact Nat.floor_le (by positivity)
      · -- IsMed → φ e ∈ Cmed (since Hmed ⊆ Hgood1)
        intro e hmed
        have he_notL2 : e.1 ∉ Hleft2 := by
          intro heL2
          have hge : (1 - p.δ) * Real.sqrt (n : ℝ) ≤ (e.1.card : ℝ) := hL2_size e.1 heL2
          have hle : (e.1.card : ℝ) ≤ (p.r0 : ℝ) := by exact_mod_cast hmed.2
          have h2r0 : 2 * (p.r0 : ℝ) ≤ (1 - p.δ) * Real.sqrt (n : ℝ) := by
            have hγ1 : p.γ2 ^ 10 ≤ 1 := pow_le_one₀ hγ2_0.le (by linarith)
            have hγpos : 0 < p.γ2 ^ 10 := by positivity
            have : 2 * (p.r0 : ℝ) ≤ 2 * (p.r0 : ℝ) / p.γ2 ^ 10 := by
              rw [le_div_iff₀ hγpos]; nlinarith
            linarith
          have : (p.r0 : ℝ) = 0 := by linarith
          -- Wait: if p.r0 = 0 then hmed.2 says e.card ≤ 0, contradicting r1 < e.card!
          have hr1_lt : p.r1 < e.1.card := hmed.1
          have hr0_le : e.1.card ≤ p.r0 := hmed.2
          have : (0 : ℝ) < (p.r0 : ℝ) := by exact_mod_cast (by omega : 0 < p.r0)
          linarith
        have he_notG2 : e.1 ∉ Hgood2 := by
          intro heG2
          have hge : r2 ≤ e.1.card := hL1_min e.1 (hG2_sub heG2)
          have hr1_lt : p.r1 < e.1.card := hmed.1
          have hr0_le : e.1.card ≤ p.r0 := hmed.2
          omega
        have he_notL2G2 : e.1 ∉ Hleft2 ∪ Hgood2 := by
          simp [he_notL2, he_notG2]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [φ_all, combineColourings, he_notL2G2, ↓reduceDIte, φ3, castColouring]
        exact hφ3_mem_Cmed _
      · -- c ∈ Cmed → cover ≤ γ1 n
        intro c hc
        have hc_not_huge : c.val ∉ Chuge_nat :=
          (Finset.mem_sdiff.mp (hCmed_sub (Finset.mem_filter.mp hc).2)).2
        rw [cover_combine hdisj_L2G2_G1, cover_combine hdisj_L2_G2]
        have hcov1 : ((cover Hleft2 φ1 c).card : ℝ) ≤ p.β * (n : ℝ) / 2 := by
          have h := cover_card_le_of_classCard_le_two (hφ1_c2 c) (by positivity)
            (M := p.β * (n : ℝ) / 4) (fun e hφe => by
              by_contra hgt; push_neg at hgt
              have he_hh : e.1 ∈ Hhuge := Finset.mem_filter.mpr ⟨hL2_sub e.2, hgt.le⟩
              have : c.val ∈ Chuge_nat := Finset.mem_image.mpr
                ⟨⟨e.1, he_hh⟩, Finset.mem_attach _ _, congrArg Fin.val hφe⟩
              exact hc_not_huge this)
          linarith
        have hcov2 : ((cover Hgood2 φ2 c).card : ℝ) ≤ p.β * (n : ℝ) / 4 := by
          have h := cover_card_le_of_no_huge hφ2_ab' (by positivity) (c := c) (M := p.β * (n : ℝ) / 4)
            (fun e _ => le_of_lt (lt_of_not_ge (hG2_no_huge e.1 e.2)))
          exact le_trans h (max_le le_rfl (by nlinarith only [hβ0, hn_pos]))
        have hcov3 : ((cover Hgood1 φ3 c).card : ℝ) ≤ p.γ1 * (n : ℝ) / 2 := by
          have h := cover_card_le_of_no_huge hφ3_ab' (by positivity) (c := c) (M := p.β * (n : ℝ) / 4)
            (fun e _ => le_of_lt (lt_of_not_ge (hG1_no_huge e.1 e.2)))
          exact le_trans h (max_le (by nlinarith only [hβ_γ1, hγ1_0, hn_pos]) (by linarith only))
        have hu1 : (((cover Hleft2 φ1 c ∪ cover Hgood2 φ2 c) ∪ cover Hgood1 φ3 c).card : ℝ) ≤
            ((cover Hleft2 φ1 c ∪ cover Hgood2 φ2 c).card : ℝ) + ((cover Hgood1 φ3 c).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
        have hu2 : ((cover Hleft2 φ1 c ∪ cover Hgood2 φ2 c).card : ℝ) ≤
            ((cover Hleft2 φ1 c).card : ℝ) + ((cover Hgood2 φ2 c).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
        nlinarith only [hcov1, hcov2, hcov3, hu1, hu2, hβ_γ1, hn_pos]
      · -- c ∉ Cmed, ¬ HasHugeInClass → cover ≤ β n
        intro c hc hnhuge
        rw [cover_combine hdisj_L2G2_G1, cover_combine hdisj_L2_G2]
        have h3empty : cover Hgood1 φ3 c = ∅ :=
          cover_eq_empty_of_not_used (fun e hEq => by
            have hmem := hφ3_mem_Cmed e
            have hval : φ3_nat e = c.val := congrArg Fin.val hEq
            exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval ▸ hmem⟩))
        rw [h3empty, Finset.union_empty]
        have hnhuge1 : ¬ HasHugeInClass p n Hleft2 φ1 c := fun h =>
          hnhuge ((hasHugeInClass_combine_iff hdisj_L2G2_G1 _ _ c).mpr
            (Or.inl ((hasHugeInClass_combine_iff hdisj_L2_G2 _ _ c).mpr (Or.inl h))))
        have hcov1 : ((cover Hleft2 φ1 c).card : ℝ) ≤ p.β * (n : ℝ) / 2 := by
          have h := cover_card_le_of_classCard_le_two (hφ1_c2 c) (by positivity)
            (M := p.β * (n : ℝ) / 4) (fun e hφe => by
              by_contra hgt; push_neg at hgt; exact hnhuge1 ⟨e, hφe, hgt.le⟩)
          linarith
        have hcov2 : ((cover Hgood2 φ2 c).card : ℝ) ≤ p.β * (n : ℝ) / 4 := by
          have h := cover_card_le_of_no_huge hφ2_ab' (by positivity) (c := c) (M := p.β * (n : ℝ) / 4)
            (fun e _ => le_of_lt (lt_of_not_ge (hG2_no_huge e.1 e.2)))
          exact le_trans h (max_le le_rfl (by nlinarith))
        have hu : ((cover Hleft2 φ1 c ∪ cover Hgood2 φ2 c).card : ℝ) ≤
            ((cover Hleft2 φ1 c).card : ℝ) + ((cover Hgood2 φ2 c).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
        linarith
      · -- HasHugeInClass → cover ≤ δ n
        intro c hhuge
        rcases hhuge with ⟨e, hφe, he_huge⟩
        have he_hh : e.1 ∈ Hhuge := Finset.mem_filter.mpr ⟨hpart_H.symm ▸ e.2, he_huge⟩
        have he_L2 : e.1 ∈ Hleft2 := hHhuge_sub_L2 he_hh
        have hφ1_e : φ1 ⟨e.1, he_L2⟩ = c := by
          have he_L2G2 : e.1 ∈ Hleft2 ∪ Hgood2 := Finset.mem_union_left _ he_L2
          simpa [φ_all, φ12, combineColourings, he_L2G2, he_L2] using hφe
        have hc_huge : c.val ∈ Chuge_nat := Finset.mem_image.mpr
          ⟨⟨e.1, he_hh⟩, Finset.mem_attach _ _, congrArg Fin.val hφ1_e⟩
        rw [cover_combine hdisj_L2G2_G1, cover_combine hdisj_L2_G2]
        have h2empty : cover Hgood2 φ2 c = ∅ :=
          cover_eq_empty_of_not_used (fun f hEq => by
            have hval : φ2_nat f = c.val := congrArg Fin.val hEq
            exact hφ2_not_huge f (hval ▸ hc_huge))
        have h3empty : cover Hgood1 φ3 c = ∅ :=
          cover_eq_empty_of_not_used (fun f hEq => by
            have hval : φ3_nat f = c.val := congrArg Fin.val hEq
            exact hφ3_not_huge f (hval ▸ hc_huge))
        rw [h2empty, h3empty, Finset.union_empty, Finset.union_empty]
        have h := cover_card_le_of_classCard_le_two (hφ1_c2 c) (by positivity)
          (M := p.δ * (n : ℝ) / 2) (fun f _ => (hall_small f.1 (hL2_sub f.2)).le)
        linarith
  exact typeB_of_eq hpart_H ⟨φ_all, hTypeB_union⟩

end CaseHelpers

section MainTheorem

open Classical

set_option maxHeartbeats 4000000 in
/-- Theorem 6.1 assembled from Lemma 5.1, Lemma 6.2, Corollary 6.5, and Propositions 6.8--6.10. -/
theorem asm61 : Asm61Statement := by
  intro h51 h62 h65 h68 h69 h610
  intro ε2 hε2_0 hε2_1
  refine ⟨1, zero_lt_one, le_rfl, fun ρ2 hρ2_0 hρ2_1 => ?_⟩
  refine ⟨1 / 100, by norm_num, by norm_num, fun γ2 hγ2_0 hγ2_100 => ?_⟩
  have hγ2_1 : γ2 ≤ 1 := by linarith
  -- Application 1 parameters for Lemma 6.2
  let τ1 : ℝ := 1 - γ2 / 3
  let K1 : ℝ := 1 / γ2 ^ 2
  have hτ1_0 : 0 < τ1 := by dsimp [τ1]; linarith
  have hτ1_1 : τ1 < 1 := by dsimp [τ1]; linarith
  have hK1_1 : 1 ≤ K1 := by
    dsimp [K1]
    rw [le_div_iff₀ (sq_pos_of_pos hγ2_0)]
    nlinarith
  have hfr_τ1 : fourthRoot τ1 ≤ 1 := fourthRoot_le_one hτ1_0.le hτ1_1.le
  have hτ1_cond : γ2 / 4 ≤ 1 - τ1 - 7 * fourthRoot τ1 / K1 := by
    have hdiv : 7 * fourthRoot τ1 / K1 = 7 * fourthRoot τ1 * γ2 ^ 2 := by
      dsimp [K1]; field_simp [hγ2_0.ne']
    have h7 : 7 * fourthRoot τ1 * γ2 ^ 2 ≤ 7 * γ2 ^ 2 := by nlinarith
    have h7' : 7 * γ2 ^ 2 ≤ γ2 / 12 := by nlinarith
    dsimp [τ1] at *
    linarith
  have hτ1_pos : 0 < 1 - τ1 - 7 * fourthRoot τ1 / K1 := lt_of_lt_of_le (by linarith) hτ1_cond
  -- (W11) and (W12) algebraic bounds
  have hW11_factor : 1 + 3 * fourthRoot τ1 * K1 ^ 4 ≤ 1 / γ2 ^ 10 := by
    have hK4 : K1 ^ 4 = 1 / γ2 ^ 8 := by dsimp [K1]; ring
    rw [hK4, le_div_iff₀ (pow_pos hγ2_0 10)]
    have h1 : (1 + 3 * fourthRoot τ1 * (1 / γ2 ^ 8)) * γ2 ^ 10 =
        γ2 ^ 10 + 3 * fourthRoot τ1 * γ2 ^ 2 := by field_simp [hγ2_0.ne']; ring
    rw [h1]
    have hγ10 : γ2 ^ 10 ≤ γ2 ^ 2 := by
      have : γ2 ^ 8 ≤ 1 := pow_le_one₀ hγ2_0.le hγ2_1
      nlinarith [sq_pos_of_pos hγ2_0]
    nlinarith
  have hW12_bound : γ2 ^ 20 ≤
      (1 - τ1 - 7 * fourthRoot τ1 / K1) ^ 2 / (1 + 3 * fourthRoot τ1 * K1 ^ 4) := by
    have hden_pos : 0 < 1 + 3 * fourthRoot τ1 * K1 ^ 4 := by
      have := fourthRoot_nonneg hτ1_0.le
      positivity
    rw [le_div_iff₀ hden_pos]
    have hnum : (γ2 / 4) ^ 2 ≤ (1 - τ1 - 7 * fourthRoot τ1 / K1) ^ 2 := by nlinarith
    have hprod : γ2 ^ 20 * (1 + 3 * fourthRoot τ1 * K1 ^ 4) ≤ γ2 ^ 20 * (1 / γ2 ^ 10) :=
      mul_le_mul_of_nonneg_left hW11_factor (by positivity)
    have hsimp : γ2 ^ 20 * (1 / γ2 ^ 10) = γ2 ^ 10 := by field_simp [hγ2_0.ne']; ring
    have hγ8 : γ2 ^ 8 ≤ 1 / 16 := by
      have h1 : γ2 ^ 2 ≤ 1 / 10000 := by nlinarith
      have h2 : γ2 ^ 4 ≤ (1 / 10000 : ℝ) ^ 2 := by nlinarith
      calc
        γ2 ^ 8 = (γ2 ^ 4) ^ 2 := by ring
        _ ≤ ((1 / 10000 : ℝ) ^ 2) ^ 2 := by nlinarith [pow_nonneg hγ2_0.le 4]
        _ ≤ 1 / 16 := by norm_num
    have h10 : γ2 ^ 10 ≤ (γ2 / 4) ^ 2 := by
      have : γ2 ^ 10 = γ2 ^ 8 * γ2 ^ 2 := by ring
      rw [this]
      nlinarith [sq_pos_of_pos hγ2_0]
    linarith
  -- Choose δ0
  let δ0 : ℝ := min (γ2 ^ 20 / 2) (1 / 10000000000000)
  have hδ0_pos : 0 < δ0 := lt_min (div_pos (pow_pos hγ2_0 20) zero_lt_two) (by norm_num)
  have hδ0_le1 : δ0 ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  refine ⟨δ0, hδ0_pos, hδ0_le1, fun δ hδ_0 hδ_le => ?_⟩
  have hδ_γ2 : δ < γ2 ^ 20 := by
    have h1 : δ ≤ γ2 ^ 20 / 2 := le_trans hδ_le (min_le_left _ _)
    have h2 : 0 < γ2 ^ 20 := pow_pos hγ2_0 20
    linarith only [h1, h2]
  have hδ_13 : δ ≤ 1 / 10000000000000 := le_trans hδ_le (min_le_right _ _)
  have hδ_small : δ ≤ 1 / 10000000 := by linarith only [hδ_13]
  have hδ_4 : δ ≤ 1 / 4 := by linarith only [hδ_small]
  have hδ_1 : δ < 1 := by linarith only [hδ_small]
  -- Uniform Corollary 6.5 grid and Lemma 5.1 threshold
  rcases cor65_uniform_grid h65 δ hδ_0 hδ_4 with ⟨α0_grid, hα0_grid, n0_grid, r0_grid, hn0_grid, hr0_grid, hgrid⟩
  rcases h51 δ hδ_0 hδ_1 with ⟨n0_51, hn0_51, h51_δ⟩
  -- Choose σ0
  let σ0 : ℝ := min (min (δ ^ 12 / 1000000) ((min α0_grid 1 / 4) ^ 4)) (1 / 1000000)
  have hσ0_pos : 0 < σ0 := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hσ0_le1 : σ0 ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  refine ⟨σ0, hσ0_pos, hσ0_le1, fun σ hσ_0 hσ_le => ?_⟩
  have hσ_1m : σ ≤ 1 / 1000000 := le_trans hσ_le (min_le_right _ _)
  have hσ_4 : σ ≤ 1 / 4 := by linarith
  have hσ_δ12 : σ ≤ δ ^ 12 / 1000000 :=
    le_trans hσ_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hσ_grid : σ ≤ (min α0_grid 1 / 4) ^ 4 :=
    le_trans hσ_le (le_trans (min_le_left _ _) (min_le_right _ _))
  -- Bounds on x = fourthRoot σ and Application 2 parameters (τ2 = 3σ, K2 = 1)
  let x : ℝ := fourthRoot σ
  have hx_nn : 0 ≤ x := fourthRoot_nonneg hσ_0.le
  have hx_pos : 0 < x := by
    by_contra h
    push_neg at h
    have hx0 : x = 0 := le_antisymm h hx_nn
    have : σ = 0 := by rw [← fourthRoot_pow_four hσ_0.le, show fourthRoot σ = x from rfl, hx0]; norm_num
    linarith
  have hx_δ3 : x ≤ δ ^ 3 / 30 := by
    apply fourthRoot_le_of_le_pow_four hσ_0.le (by positivity)
    have : (δ ^ 3 / 30) ^ 4 = δ ^ 12 / 810000 := by ring
    rw [this]
    have : 0 ≤ δ ^ 12 := by positivity
    linarith
  have hx_grid : 4 * x ≤ α0_grid := by
    have h1 : x ≤ min α0_grid 1 / 4 :=
      fourthRoot_le_of_le_pow_four hσ_0.le (by positivity) hσ_grid
    have h2 : min α0_grid 1 ≤ α0_grid := min_le_left _ _
    linarith
  have hx_3σ : 3 * σ ≤ x := by
    have h1 : x ^ 4 = σ := fourthRoot_pow_four hσ_0.le
    have h2 : x ≤ 1 / 30 := by
      apply fourthRoot_le_of_le_pow_four hσ_0.le (by norm_num)
      linarith only [hσ_1m]
    have hx2 : x ^ 2 ≤ x := by nlinarith only [hx_nn, h2]
    have h3 : 3 * x ^ 3 ≤ 1 := by nlinarith only [hx_nn, h2, hx2]
    nlinarith only [h1, h3, hx_nn]
  have h3fr : 3 * fourthRoot (3 * σ) ≤ 4 * x := by
    apply le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity)
    calc
      (3 * fourthRoot (3 * σ)) ^ 4 = 81 * (fourthRoot (3 * σ)) ^ 4 := by ring
      _ = 81 * (3 * σ) := by rw [fourthRoot_pow_four (by linarith only [hσ_0])]
      _ ≤ 256 * σ := by linarith only [hσ_0]
      _ = 256 * x ^ 4 := by rw [fourthRoot_pow_four hσ_0.le]
      _ = (4 * x) ^ 4 := by ring
  have h7fr : 7 * fourthRoot (3 * σ) ≤ 10 * x := by
    apply le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity)
    calc
      (7 * fourthRoot (3 * σ)) ^ 4 = 2401 * (fourthRoot (3 * σ)) ^ 4 := by ring
      _ = 2401 * (3 * σ) := by rw [fourthRoot_pow_four (by linarith only [hσ_0])]
      _ ≤ 10000 * σ := by linarith only [hσ_0]
      _ = 10000 * x ^ 4 := by rw [fourthRoot_pow_four hσ_0.le]
      _ = (10 * x) ^ 4 := by ring
  have hδ2_le : δ ^ 2 ≤ δ := by nlinarith only [hδ_0, hδ_small]
  have hδ3_le : δ ^ 3 ≤ δ := by nlinarith only [hδ_0, hδ_small, hδ2_le]
  have hτ2_cond : 1 - 11 * x ≤ 1 - 3 * σ - 7 * fourthRoot (3 * σ) / 1 := by
    rw [div_one]; linarith only [hx_3σ, h7fr]
  have hτ2_pos : 0 < 1 - 3 * σ - 7 * fourthRoot (3 * σ) / 1 := by
    linarith only [hτ2_cond, hx_δ3, hδ3_le, hδ_small]
  have hW22_bound : 1 - δ ^ 3 ≤
      (1 - 3 * σ - 7 * fourthRoot (3 * σ) / 1) ^ 2 / (1 + 3 * fourthRoot (3 * σ) * 1 ^ 4) := by
    have hden_pos : 0 < 1 + 3 * fourthRoot (3 * σ) * 1 ^ 4 := by
      have := fourthRoot_nonneg (show 0 ≤ 3 * σ by linarith only [hσ_0])
      positivity
    rw [le_div_iff₀ hden_pos]
    have h1 : 1 + 3 * fourthRoot (3 * σ) * 1 ^ 4 ≤ 1 + 4 * x := by linarith only [h3fr]
    have h2 : (1 - 26 * x) * (1 + 4 * x) ≤ (1 - 11 * x) ^ 2 := by nlinarith only [hx_nn]
    have h3 : (1 - 11 * x) ^ 2 ≤ (1 - 3 * σ - 7 * fourthRoot (3 * σ) / 1) ^ 2 := by
      have hnn : 0 ≤ 1 - 11 * x := by linarith only [hx_δ3, hδ3_le, hδ_small]
      nlinarith only [hτ2_cond, hnn]
    have h4 : 1 - δ ^ 3 ≤ 1 - 26 * x := by linarith only [hx_δ3, hx_nn]
    have h5 : (1 - δ ^ 3) * (1 + 3 * fourthRoot (3 * σ) * 1 ^ 4) ≤ (1 - 26 * x) * (1 + 4 * x) := by
      have hnn : 0 ≤ 1 - δ ^ 3 := by linarith only [hδ3_le, hδ_small]
      nlinarith only [h1, h4, hnn, hden_pos]
    linarith only [h5, h2, h3]
  have hσ_δ : 2 * σ ≤ δ / 2000 := by
    have h12 : δ ^ 12 ≤ δ := by
      calc δ ^ 12 = δ * δ ^ 11 := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hδ_0.le hδ_1.le) hδ_0.le
      _ = δ := mul_one δ
    linarith only [hσ_δ12, h12, hδ_0]
  -- Choose ρ10, ε10, γ10, κ0, β0
  refine ⟨1, zero_lt_one, le_rfl, fun ρ1 _ _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun ε1 _ _ => ?_⟩
  let γ10 : ℝ := min (σ / 4) (γ2 / 4)
  refine ⟨γ10, lt_min (by linarith only [hσ_0]) (by linarith only [hγ2_0]),
    le_trans (min_le_left _ _) (by linarith only [hσ_4]),
    fun γ1 hγ1_0 hγ1_le => ?_⟩
  have hγ1_σ : γ1 ≤ σ / 4 := le_trans hγ1_le (min_le_left _ _)
  have hγ1_γ2 : γ1 ≤ γ2 / 4 := le_trans hγ1_le (min_le_right _ _)
  have hγ1_1 : γ1 < 1 := by linarith only [hγ1_σ, hσ_4]
  refine ⟨1, zero_lt_one, le_rfl, fun κ _ _ => ?_⟩
  let β0 : ℝ := min (γ1 / 4) (1 / 4)
  refine ⟨β0, lt_min (by linarith only [hγ1_0]) (by norm_num), le_trans (min_le_right _ _) (by norm_num),
    fun β hβ_0 hβ_le => ?_⟩
  have hβ_γ1 : β ≤ γ1 / 4 := le_trans hβ_le (min_le_left _ _)
  have hβ_4 : β ≤ 1 / 4 := le_trans hβ_le (min_le_right _ _)
  -- Application 3 parameters for Lemma 6.2: τ3 = 1 - 1/2000, K3 = 2000^2
  let τ3 : ℝ := 1 - 1 / 2000
  let K3 : ℝ := 2000 ^ 2
  have hfr_τ3 : fourthRoot τ3 ≤ 1 := fourthRoot_le_one (by dsimp [τ3]; norm_num) (by dsimp [τ3]; norm_num)
  have hfr_τ3' : fourthRoot (1 - 1 / 2000) ≤ 1 := hfr_τ3
  have hτ3_pos : 0 < 1 - τ3 - 7 * fourthRoot τ3 / K3 := by
    dsimp [τ3, K3]; linarith only [hfr_τ3']
  have hW3_vol : δ ^ 3 <
      (1 - τ3 - 7 * fourthRoot τ3 / K3) ^ 2 / (1 + 3 * fourthRoot τ3 * K3 ^ 4) := by
    have hden_pos : 0 < 1 + 3 * fourthRoot τ3 * K3 ^ 4 := by
      have := fourthRoot_nonneg (show 0 ≤ τ3 by dsimp [τ3]; norm_num)
      positivity
    rw [lt_div_iff₀ hden_pos]
    have hnum : (1 / 4000 : ℝ) ≤ 1 - τ3 - 7 * fourthRoot τ3 / K3 := by
      dsimp [τ3, K3]; linarith only [hfr_τ3']
    have hden_le : 1 + 3 * fourthRoot τ3 * K3 ^ 4 ≤ 4 * (2000 : ℝ) ^ 8 := by
      dsimp [K3]; linarith only [hfr_τ3]
    have hδ3_ub : δ ^ 3 ≤ (1 / 10000000000000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hδ_0.le hδ_13 3
    have hprod : δ ^ 3 * (1 + 3 * fourthRoot τ3 * K3 ^ 4) ≤
        (1 / 10000000000000 : ℝ) ^ 3 * (4 * (2000 : ℝ) ^ 8) :=
      mul_le_mul hδ3_ub hden_le hden_pos.le (by positivity)
    have hnum2 : (1 / 4000 : ℝ) ^ 2 ≤ (1 - τ3 - 7 * fourthRoot τ3 / K3) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hnum 2
    have hconst : (1 / 10000000000000 : ℝ) ^ 3 * (4 * (2000 : ℝ) ^ 8) < (1 / 4000 : ℝ) ^ 2 := by norm_num
    linarith only [hprod, hconst, hnum2]
  -- Collect r10 thresholds
  rcases h62 τ1 K1 hτ1_0 hτ1_1 hK1_1 hτ1_pos with ⟨r10_1, hr10_1, h62_1⟩
  rcases h62 (3 * σ) 1 (by linarith) (by linarith) le_rfl hτ2_pos with ⟨r10_2, hr10_2, h62_2⟩
  rcases h62 τ3 K3 (by dsimp [τ3]; norm_num) (by dsimp [τ3]; norm_num)
    (by dsimp [K3]; norm_num) hτ3_pos with ⟨r10_3, hr10_3, h62_3⟩
  rcases h610 γ1 hγ1_0 hγ1_1 with ⟨r10_610, hr10_610, h610_γ1⟩
  rcases h69 (γ2 / 3) (γ1 / 2) (by linarith) (by linarith) (by linarith) (by linarith) with
    ⟨r0_c5, n0_c5, hr0_c5, hn0_c5, h69_5⟩
  let r10 : ℕ := max (max (max r10_1 r10_2) (max r10_3 r10_610)) (max r0_c5 2)
  refine ⟨r10, le_trans (by norm_num : 1 ≤ 2) (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun r1 hr1_le => ?_⟩
  have hr1_1 : r10_1 ≤ r1 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hr1_le
  have hr1_2 : r10_2 ≤ r1 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hr1_le
  have hr1_3 : r10_3 ≤ r1 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hr1_le
  have hr1_610 : r10_610 ≤ r1 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hr1_le
  have hr1_c5 : r0_c5 ≤ r1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr1_le
  have hr1_ge2 : 2 ≤ r1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr1_le
  refine ⟨1, zero_lt_one, le_rfl, fun ξ _ _ => ?_⟩
  -- Collect r00 thresholds
  rcases h610_γ1 r1 hr1_610 with ⟨r00_610, hr00_610, h610_r1⟩
  rcases h69 (σ / 2) (β / 5) (by linarith only [hσ_0]) (by linarith only [hσ_4])
    (by linarith only [hβ_0]) (by linarith only [hβ_4]) with
    ⟨r0_c1, n0_c1, hr0_c1, hn0_c1, h69_1⟩
  rcases h69 (1 / 7000) (β / 5) (by norm_num) (by norm_num)
    (by linarith only [hβ_0]) (by linarith only [hβ_4]) with
    ⟨r0_c2, n0_c2, hr0_c2, hn0_c2, h69_2⟩
  rcases h69 (σ / 4) (β / 5) (by linarith only [hσ_0]) (by linarith only [hσ_4])
    (by linarith only [hβ_0]) (by linarith only [hβ_4]) with
    ⟨r0_c3, n0_c3, hr0_c3, hn0_c3, h69_3⟩
  rcases h69 σ (β / 5) hσ_0 (by linarith only [hσ_4])
    (by linarith only [hβ_0]) (by linarith only [hβ_4]) with
    ⟨r0_c4, n0_c4, hr0_c4, hn0_c4, h69_4⟩
  let r0_prop68 : ℕ := Nat.ceil (100000 / (β ^ 2 * δ)) + 1
  let r00 : ℕ := max (max (max r00_610 (2 * r0_grid)) (max r0_c1 r0_c2))
    (max (max r0_c3 r0_c4) (max (r1 + 1) r0_prop68))
  refine ⟨r00, le_trans (by omega : 1 ≤ r1 + 1)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
    fun r0 hr0_le => ?_⟩
  have hr0_610 : r00_610 ≤ r0 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hr0_le
  have hr0_gr : 2 * r0_grid ≤ r0 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hr0_le
  have hr0_1 : r0_c1 ≤ r0 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hr0_le
  have hr0_2 : r0_c2 ≤ r0 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hr0_le
  have hr0_3 : r0_c3 ≤ r0 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hr0_le
  have hr0_4 : r0_c4 ≤ r0 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hr0_le
  have hr0_gt_r1 : r1 + 1 ≤ r0 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hr0_le
  have hr0_p68 : r0_prop68 ≤ r0 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hr0_le
  have hr0_ge1 : 1 ≤ r0 := by omega
  have hr0_prop68_ineq : 2 / ((β / 5) ^ 2 * (r0 : ℝ)) ≤ δ / 2000 := by
    have h1 : 100000 / (β ^ 2 * δ) ≤ (r0 : ℝ) := by
      have hc : 100000 / (β ^ 2 * δ) ≤ (Nat.ceil (100000 / (β ^ 2 * δ)) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (100000 / (β ^ 2 * δ)) : ℝ) ≤ (r0 : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (100000 / (β ^ 2 * δ)) ≤ r0)
      exact le_trans hc hle
    have hpos : 0 < β ^ 2 * δ := by positivity
    have h2 : 100000 ≤ (r0 : ℝ) * (β ^ 2 * δ) := (div_le_iff₀ hpos).mp h1
    have hden_pos : 0 < (β / 5) ^ 2 * (r0 : ℝ) := by
      have hr0_pos : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast (by omega : 0 < r0)
      positivity
    rw [div_le_iff₀ hden_pos]
    have hring : δ / 2000 * ((β / 5) ^ 2 * (r0 : ℝ)) = (r0 : ℝ) * (β ^ 2 * δ) / 50000 := by ring
    linarith only [hring, h2]
  -- Collect n0 thresholds
  rcases h610_r1 r0 hr0_610 with ⟨n0_610, hn0_610, h610_r0⟩
  let n0_alg1 : ℕ := max (Nat.ceil (256 / (β ^ 2 * σ)) + 1)
    (Nat.ceil ((4 * (r0 : ℝ) + 4) / (β * γ1)) + 1)
  let n0_alg2 : ℕ := max (Nat.ceil (42000 / (σ * δ * γ2)) + 1)
    (Nat.ceil ((4 / δ) ^ 2) + 1)
  let n0_alg3 : ℕ := max (Nat.ceil ((2 * (r0 : ℝ) / ((1 - δ) * γ2 ^ 10)) ^ 2) + 1)
    (Nat.ceil ((4 / σ) ^ 2) + 1)
  let n0_tools1 : ℕ := max (max n0_610 n0_51) (max n0_grid n0_c1)
  let n0_tools2 : ℕ := max (max n0_c2 n0_c3) (max n0_c4 n0_c5)
  let n0 : ℕ := max (max n0_tools1 n0_tools2) (max (max n0_alg1 n0_alg2) (max n0_alg3 2))
  refine ⟨n0, le_trans (by norm_num : 1 ≤ 2)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
    fun n hn_le => ?_⟩
  let p : EFLParams := ⟨r0, r1, ξ, β, κ, γ1, ε1, ρ1, σ, δ, γ2, ρ2, ε2⟩
  intro V _ _ hnV H hH hH_size
  have hn_610 : n0_610 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hn_le
  have hn_51 : n0_51 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hn_le
  have hn_grid : n0_grid ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hn_le
  have hn_c1 : n0_c1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hn_le
  have hn_c2 : n0_c2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hn_le
  have hn_c3 : n0_c3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hn_le
  have hn_c4 : n0_c4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hn_le
  have hn_c5 : n0_c5 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hn_le
  have hn_a1 : n0_alg1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn_le
  have hn_a2 : n0_alg2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn_le
  have hn_a3 : n0_alg3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_le
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Derive algebraic consequences of n ≥ n0
  have hn_βσ : 256 / (β ^ 2 * σ) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (256 / (β ^ 2 * σ)) ≤ n := le_trans (by omega) (le_trans (le_max_left _ _) hn_a1)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hn_8β : 8 / β ≤ (n : ℝ) := by
    have : 8 / β ≤ 256 / (β ^ 2 * σ) := by
      rw [div_le_div_iff₀ hβ_0 (by positivity)]
      have hβσ : β * σ ≤ 1 := by nlinarith only [hβ_0, hβ_4, hσ_0, hσ_4]
      nlinarith only [hβ_0, hβσ]
    exact le_trans this hn_βσ
  have hn_r0_βγ : (4 * (r0 : ℝ) + 4) / (β * γ1) ≤ (n : ℝ) := by
    have h1 : Nat.ceil ((4 * (r0 : ℝ) + 4) / (β * γ1)) ≤ n :=
      le_trans (by omega) (le_trans (le_max_right _ _) hn_a1)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hr0_n : (r0 : ℝ) ≤ γ1 * (n : ℝ) := by
    have h1 : 4 * (r0 : ℝ) + 4 ≤ (n : ℝ) * (β * γ1) := (div_le_iff₀ (by positivity)).mp hn_r0_βγ
    have h2 : (n : ℝ) * (β * γ1) ≤ (n : ℝ) * γ1 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hβ_4, hγ1_0]) hn_pos.le
    linarith only [h1, h2]
  have hr0_huge : (r0 : ℝ) < β * (n : ℝ) / 4 := by
    have h1 : 4 * (r0 : ℝ) + 4 ≤ (n : ℝ) * (β * γ1) := (div_le_iff₀ (by positivity)).mp hn_r0_βγ
    have h2 : (n : ℝ) * (β * γ1) ≤ (n : ℝ) * β :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hβ_0, hγ1_1]) hn_pos.le
    linarith only [h1, h2]
  have hn_42k_all : 42000 / (σ * δ * γ2) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (42000 / (σ * δ * γ2)) ≤ n :=
      le_trans (by omega) (le_trans (le_max_left _ _) hn_a2)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hn_margin : 42000 ≤ σ * (n : ℝ) := by
    have h1 : 42000 ≤ (n : ℝ) * (σ * δ * γ2) := (div_le_iff₀ (by positivity)).mp hn_42k_all
    have h2 : δ * γ2 ≤ 1 := by nlinarith only [hδ_0, hδ_1, hγ2_0, hγ2_1]
    have h3 : (n : ℝ) * (σ * δ * γ2) = (σ * (n : ℝ)) * (δ * γ2) := by ring
    have h4 : (σ * (n : ℝ)) * (δ * γ2) ≤ σ * (n : ℝ) :=
      mul_le_of_le_one_right (mul_nonneg hσ_0.le hn_pos.le) h2
    linarith only [h1, h3, h4]
  have hn_γ2 : 6 / γ2 ≤ (n : ℝ) := by
    have h1 : 42000 ≤ (n : ℝ) * (σ * δ * γ2) := (div_le_iff₀ (by positivity)).mp hn_42k_all
    rw [div_le_iff₀ hγ2_0]
    have h2 : σ * δ ≤ 1 := by nlinarith only [hσ_0, hσ_4, hδ_0, hδ_1]
    have h3 : (n : ℝ) * (σ * δ * γ2) = ((n : ℝ) * γ2) * (σ * δ) := by ring
    have h4 : ((n : ℝ) * γ2) * (σ * δ) ≤ (n : ℝ) * γ2 :=
      mul_le_of_le_one_right (mul_nonneg hn_pos.le hγ2_0.le) h2
    linarith only [h1, h3, h4]
  have hn_δ : (4 / δ) ^ 2 ≤ (n : ℝ) := by
    have h1 : Nat.ceil ((4 / δ) ^ 2) ≤ n :=
      le_trans (by omega) (le_trans (le_max_right _ _) hn_a2)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hn_r0_r2 : 2 * (r0 : ℝ) / γ2 ^ 10 ≤ (1 - δ) * Real.sqrt (n : ℝ) := by
    have h1 : Nat.ceil ((2 * (r0 : ℝ) / ((1 - δ) * γ2 ^ 10)) ^ 2) ≤ n :=
      le_trans (by omega) (le_trans (le_max_left _ _) hn_a3)
    have h2 : (2 * (r0 : ℝ) / ((1 - δ) * γ2 ^ 10)) ^ 2 ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h1δ_pos : 0 < 1 - δ := by linarith only [hδ_1]
    have h3 : 2 * (r0 : ℝ) / ((1 - δ) * γ2 ^ 10) ≤ Real.sqrt (n : ℝ) :=
      (Real.le_sqrt (by positivity) hn_pos.le).mpr h2
    have h4 : 2 * (r0 : ℝ) / γ2 ^ 10 = (2 * (r0 : ℝ) / ((1 - δ) * γ2 ^ 10)) * (1 - δ) := by
      have h1δ : (1 - δ) ≠ 0 := by linarith only [hδ_1]
      field_simp [h1δ, (pow_pos hγ2_0 10).ne']
      ring
    rw [h4]
    nlinarith only [h3, h1δ_pos]
  have hn_sq_σ : 4 / σ ≤ Real.sqrt (n : ℝ) := by
    have h1 : Nat.ceil ((4 / σ) ^ 2) ≤ n :=
      le_trans (by omega) (le_trans (le_max_right _ _) hn_a3)
    have h2 : (4 / σ) ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    exact (Real.le_sqrt (by positivity) hn_pos.le).mpr h2
  -- Huge edge set and its cardinality bound
  set Hhuge := H.filter (fun e => IsHuge p n e)
  have hHhuge_card : (Hhuge.card : ℝ) ≤ σ * (n : ℝ) / 8 := by
    have hb := huge_card_bound hnV hβ_0 hn_8β hH
    have h1 : 256 ≤ (n : ℝ) * (β ^ 2 * σ) := (div_le_iff₀ (by positivity)).mp hn_βσ
    have h2 : 32 / β ^ 2 ≤ σ * (n : ℝ) / 8 := by
      rw [div_le_iff₀ (sq_pos_of_pos hβ_0)]
      have hring : σ * (n : ℝ) / 8 * β ^ 2 = (n : ℝ) * (β ^ 2 * σ) / 8 := by ring
      linarith only [hring, h1]
    exact le_trans hb h2
  have hHhuge_card_γ2 : (Hhuge.card : ℝ) ≤ (γ2 / 6) * (n : ℝ) := by
    have hγ2_20 : γ2 ^ 20 ≤ γ2 := by
      calc γ2 ^ 20 = γ2 * γ2 ^ 19 := by ring
      _ ≤ γ2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hγ2_0.le hγ2_1) hγ2_0.le
      _ = γ2 := mul_one γ2
    have hσ_le_γ2 : σ ≤ γ2 := by linarith only [hσ_δ, hδ_γ2, hγ2_20, hδ_0]
    nlinarith only [hHhuge_card, hσ_le_γ2, hn_pos]
  -- Medium edges and Proposition 6.10 colouring
  set Hmed := H.filter (fun e => e.card ≤ r0)
  have hHmed_lin : IsLinearHypergraph Hmed := isLinearHypergraph_subset hH (Finset.filter_subset _ _)
  have hHmed_size : ∀ e ∈ Hmed, r1 ≤ e.card ∧ e.card ≤ r0 := fun e he =>
    ⟨le_of_lt (hH_size e (Finset.mem_filter.mp he).1), (Finset.mem_filter.mp he).2⟩
  rcases h610_r0 n hn_610 hnV Hmed hHmed_lin hHmed_size with
    ⟨mmed, hmmed, φmed, hφmed_prop, hφmed_ab⟩
  -- Specialise Proposition 6.9 instances to the current V, n, r0, r1
  have h69_c1_inst : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
      (∀ e ∈ S, r0 ≤ e.card) →
      ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn S rho →
      ∀ lists : {e // e ∈ S} → Finset ℕ,
        (∀ e : {e // e ∈ S}, (dPre S rho e.1 : ℝ) + (σ / 2) * (n : ℝ) ≤ ((lists e).card : ℝ)) →
        ∃ φ : {e // e ∈ S} → ℕ,
          IsProperColouringGen S φ ∧ IsAlphaBoundedGen (β / 5) n S φ ∧
          ∀ e : {e // e ∈ S}, φ e ∈ lists e :=
    fun S hS hSz rho hrho lists hl => h69_1 n hn_c1 r0 hr0_1 hnV S hS hSz rho hrho lists hl
  -- First application of Lemma 6.2 to H' = H \ Hhuge
  set H' := H \ Hhuge
  have hH'_sub : H' ⊆ H := Finset.sdiff_subset
  have hH'_lin : IsLinearHypergraph H' := isLinearHypergraph_subset hH hH'_sub
  have hH'_size : ∀ e ∈ H', r1 ≤ e.card := fun e he => le_of_lt (hH_size e (hH'_sub he))
  have hdisj_Hh_H' : Disjoint Hhuge H' := disjoint_sdiff_self_right
  have hpart_H_Hh_H' : H = Hhuge ∪ H' := by
    ext e; simp only [H', Hhuge, Finset.mem_union, Finset.mem_sdiff]
    by_cases h : e ∈ H.filter (fun e => IsHuge p n e)
    · exact ⟨fun _ => Or.inl h, fun _ => (Finset.mem_filter.mp h).1⟩
    · simp [h]
  rcases h62_1 r1 hr1_1 H' hH'_lin hH'_size with ⟨ord1, hord1, hcase1_62⟩
  rcases hcase1_62 with h62_1a | ⟨W1, hW1_sub', hW1_ne, hW1_ratio, hW1_vol', eStar1, heStar1_W1,
      heStar1_last, hO1_1, hO2_1⟩
  · -- Subcase A: ord1 satisfies (6.2:a) -> Case 1 directly!
    rcases exists_linearOrderOn Hhuge with ⟨ordH, hordH⟩
    let ordAll := orderConcat Hhuge ordH ord1
    have hordAll : IsLinearOrderOn H ordAll := by
      rw [hpart_H_Hh_H']; exact isLinearOrderOn_concat hordH hord1
    have hdpre_all : ∀ e ∈ H, (dPre H ordAll e : ℝ) ≤ (1 - 2 * σ) * (n : ℝ) := by
      intro e he
      rw [hpart_H_Hh_H']
      by_cases heH : e ∈ Hhuge
      · rw [dPre_concat_left heH]
        have h1 : (dPre Hhuge ordH e : ℝ) ≤ (Hhuge.card : ℝ) :=
          Nat.cast_le.mpr (dPre_le_card Hhuge ordH e)
        nlinarith only [h1, hHhuge_card, hσ_4, hn_pos]
      · have he' : e ∈ H' := (Finset.mem_union.mp (hpart_H_Hh_H' ▸ he)).resolve_left heH
        rw [dPre_concat_right hdisj_Hh_H' he']
        push_cast
        have h1 : ((edgeNB Hhuge e).card : ℝ) ≤ (Hhuge.card : ℝ) :=
          Nat.cast_le.mpr (edgeNB_le_card Hhuge e)
        have h2 := h62_1a e he'
        rw [hnV] at h2
        dsimp [τ1] at h2
        nlinarith only [h1, h2, hHhuge_card_γ2, hγ2_100, hσ_4, hn_pos]
    rcases case1_typeA (p := p) hH hσ_0 hσ_4 hγ1_0 hγ1_σ hβ_0 hr0_n hr0_huge (by linarith only [hn_margin])
      hmmed hφmed_prop hφmed_ab h69_c1_inst ordAll hordAll hdpre_all with ⟨φ, hφA⟩
    exact ⟨φ, Or.inl hφA⟩
  · -- Subcase B: ord1 satisfies (6.2:b)
    rw [hnV] at hW1_vol' hO1_1
    classical
    let Hgood1 := H'.filter (fun e => ord1 eStar1 e ∧ e ≠ eStar1)
    let Hleft1 := H' \ Hgood1
    let r2 : ℕ := eStar1.card
    have hHg1_sub' : Hgood1 ⊆ H' := Finset.filter_subset _ _
    have hHl1_sub' : Hleft1 ⊆ H' := Finset.sdiff_subset
    have hdisj_L1_G1 : Disjoint Hleft1 Hgood1 := disjoint_sdiff_self_left
    have hpart_H'_L1_G1 : H' = Hleft1 ∪ Hgood1 := by
      ext e; simp only [Hleft1, Finset.mem_union, Finset.mem_sdiff]
      by_cases h : e ∈ Hgood1
      · exact ⟨fun _ => Or.inr h, fun _ => hHg1_sub' h⟩
      · simp [h]
    have hL1_prec_G1 : ∀ a ∈ Hleft1, ∀ b ∈ Hgood1, ord1 a b := by
      intro a ha b hb
      have ha' : a ∈ H' := hHl1_sub' ha
      have ha_not : a ∉ Hgood1 := (Finset.mem_sdiff.mp ha).2
      have hb' : b ∈ H' := hHg1_sub' hb
      have hb_gt : ord1 eStar1 b ∧ b ≠ eStar1 := (Finset.mem_filter.mp hb).2
      by_cases hae : a = eStar1
      · exact hae ▸ hb_gt.1
      · rcases hord1.2.2 a ha' eStar1 (hW1_sub' heStar1_W1) hae with ha_lt | he_lt
        · exact hord1.2.1 a ha' eStar1 (hW1_sub' heStar1_W1) b hb' ha_lt hb_gt.1
        · exact absurd (Finset.mem_filter.mpr ⟨ha', he_lt, hae⟩) ha_not
    have hL1_min : ∀ e ∈ Hleft1, r2 ≤ e.card := by
      intro e he
      have he' : e ∈ H' := hHl1_sub' he
      have he_not : e ∉ Hgood1 := (Finset.mem_sdiff.mp he).2
      by_cases hee : e = eStar1
      · simp [r2, hee]
      · rcases hord1.2.2 e he' eStar1 (hW1_sub' heStar1_W1) hee with hlt | hgt
        · exact hO2_1 eStar1 (hW1_sub' heStar1_W1) e he' (Or.inr hlt) (Or.inl rfl)
        · exact absurd (Finset.mem_filter.mpr ⟨he', hgt, hee⟩) he_not
    -- Second application of Lemma 6.2 to Hleft1 with τ = 3σ, K = 1
    have hL1_sub_H : Hleft1 ⊆ H := Finset.Subset.trans hHl1_sub' hH'_sub
    have hL1_lin : IsLinearHypergraph Hleft1 := isLinearHypergraph_subset hH hL1_sub_H
    have hL1_r1 : ∀ e ∈ Hleft1, r1 ≤ e.card := fun e he => le_of_lt (hH_size e (hL1_sub_H he))
    rcases h62_2 r1 hr1_2 Hleft1 hL1_lin hL1_r1 with ⟨ord2, hord2, hcase2_62⟩
    rcases hcase2_62 with h62_2a | ⟨W2_raw, hW2r_sub, hW2r_ne, hW2r_ratio, hW2r_vol, eStar2,
        heStar2_W2r, heStar2_last, hO1_2, hO2_2⟩
    · -- Case 1: ord2 satisfies (6.2:a)
      rcases exists_linearOrderOn Hhuge with ⟨ordH, hordH⟩
      have hdisj_Hh_L1 : Disjoint Hhuge Hleft1 :=
        Finset.disjoint_of_subset_right hHl1_sub' hdisj_Hh_H'
      have hdisj_HhL1_G1 : Disjoint (Hhuge ∪ Hleft1) Hgood1 :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_of_subset_right hHg1_sub' hdisj_Hh_H', hdisj_L1_G1⟩
      have hpart_all : H = (Hhuge ∪ Hleft1) ∪ Hgood1 := by
        rw [hpart_H_Hh_H', hpart_H'_L1_G1, Finset.union_assoc]
      let ordHL1 := orderConcat Hhuge ordH ord2
      have hordHL1 : IsLinearOrderOn (Hhuge ∪ Hleft1) ordHL1 :=
        isLinearOrderOn_concat hordH hord2
      let ordG1 : IsLinearOrderOn Hgood1 ord1 := isLinearOrderOn_subset hord1 hHg1_sub'
      let ordAll := orderConcat (Hhuge ∪ Hleft1) ordHL1 ord1
      have hordAll : IsLinearOrderOn H ordAll := by
        rw [hpart_all]; exact isLinearOrderOn_concat hordHL1 ordG1
      have hdpre_all : ∀ e ∈ H, (dPre H ordAll e : ℝ) ≤ (1 - 2 * σ) * (n : ℝ) := by
        intro e he
        rw [hpart_all]
        by_cases heHL : e ∈ Hhuge ∪ Hleft1
        · rw [dPre_concat_left heHL]
          by_cases heH : e ∈ Hhuge
          · rw [dPre_concat_left heH]
            have h1 : (dPre Hhuge ordH e : ℝ) ≤ (Hhuge.card : ℝ) :=
              Nat.cast_le.mpr (dPre_le_card Hhuge ordH e)
            nlinarith only [h1, hHhuge_card, hσ_4, hn_pos]
          · have heL1 : e ∈ Hleft1 := (Finset.mem_union.mp heHL).resolve_left heH
            rw [dPre_concat_right hdisj_Hh_L1 heL1]
            push_cast
            have h1 : ((edgeNB Hhuge e).card : ℝ) ≤ (Hhuge.card : ℝ) :=
              Nat.cast_le.mpr (edgeNB_le_card Hhuge e)
            have h2 := h62_2a e heL1
            rw [hnV] at h2
            nlinarith only [h1, h2, hHhuge_card, hσ_0, hn_pos]
        · have heG1 : e ∈ Hgood1 := (Finset.mem_union.mp (hpart_all ▸ he)).resolve_left heHL
          rw [dPre_concat_right hdisj_HhL1_G1 heG1]
          rw [edgeNB_union]
          have hu : ((edgeNB Hhuge e ∪ edgeNB Hleft1 e).card : ℝ) ≤
              ((edgeNB Hhuge e).card : ℝ) + ((edgeNB Hleft1 e).card : ℝ) := by
            exact_mod_cast Finset.card_union_le _ _
          have h1 : ((edgeNB Hhuge e).card : ℝ) ≤ (Hhuge.card : ℝ) :=
            Nat.cast_le.mpr (edgeNB_le_card Hhuge e)
          have hsplit := dPre_split_preceding hpart_H'_L1_G1 hdisj_L1_G1 hL1_prec_G1 heG1
          have hsplitR : ((edgeNB Hleft1 e).card : ℝ) + (dPre Hgood1 ord1 e : ℝ) =
              (dPre H' ord1 e : ℝ) := by exact_mod_cast hsplit
          have hG1_bnd := hO1_1 e (hHg1_sub' heG1) (Finset.mem_filter.mp heG1).2.1
            (Finset.mem_filter.mp heG1).2.2
          dsimp [τ1] at hG1_bnd
          push_cast
          nlinarith only [hu, h1, hsplitR, hG1_bnd, hHhuge_card_γ2, hγ2_100, hσ_4, hn_pos]
      rcases case1_typeA (p := p) hH hσ_0 hσ_4 hγ1_0 hγ1_σ hβ_0 hr0_n hr0_huge (by linarith only [hn_margin])
        hmmed hφmed_prop hφmed_ab h69_c1_inst ordAll hordAll hdpre_all with ⟨φ, hφA⟩
      exact ⟨φ, Or.inl hφA⟩
    · -- Case 2: Both ord1 and ord2 satisfy (6.2:b)
      rw [hnV] at hW2r_vol hO1_2
      let Hgood2 := Hleft1.filter (fun e => ord2 eStar2 e ∧ e ≠ eStar2)
      let Hleft2_nonhuge := Hleft1 \ Hgood2
      let Hleft2 := Hleft2_nonhuge ∪ Hhuge
      let r3 : ℕ := eStar2.card
      have hHg2_sub_L1 : Hgood2 ⊆ Hleft1 := Finset.filter_subset _ _
      have hHl2nh_sub_L1 : Hleft2_nonhuge ⊆ Hleft1 := Finset.sdiff_subset
      have hdisj_L2nh_G2 : Disjoint Hleft2_nonhuge Hgood2 := disjoint_sdiff_self_left
      have hpart_L1 : Hleft1 = Hleft2_nonhuge ∪ Hgood2 := by
        ext e; simp only [Hleft2_nonhuge, Finset.mem_union, Finset.mem_sdiff]
        by_cases h : e ∈ Hgood2
        · exact ⟨fun _ => Or.inr h, fun _ => hHg2_sub_L1 h⟩
        · simp [h]
      have hdisj_L2nh_Hh : Disjoint Hleft2_nonhuge Hhuge :=
        Finset.disjoint_of_subset_left (Finset.Subset.trans hHl2nh_sub_L1 hHl1_sub') hdisj_Hh_H'.symm
      have hdisj_L2_G2 : Disjoint Hleft2 Hgood2 :=
        Finset.disjoint_union_left.mpr
          ⟨hdisj_L2nh_G2, Finset.disjoint_of_subset_right
            (Finset.Subset.trans hHg2_sub_L1 hHl1_sub') hdisj_Hh_H'⟩
      have hdisj_L2G2_G1 : Disjoint (Hleft2 ∪ Hgood2) Hgood1 := by
        refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.disjoint_of_subset_left hHl2nh_sub_L1 hdisj_L1_G1
        · exact Finset.disjoint_of_subset_right hHg1_sub' hdisj_Hh_H'
        · exact Finset.disjoint_of_subset_left hHg2_sub_L1 hdisj_L1_G1
      have hpart_H_3 : H = (Hleft2 ∪ Hgood2) ∪ Hgood1 := by
        rw [hpart_H_Hh_H', hpart_H'_L1_G1, hpart_L1]
        ext e; simp only [Hleft2, Finset.mem_union]; tauto
      have hL2nh_prec_G2 : ∀ a ∈ Hleft2_nonhuge, ∀ b ∈ Hgood2, ord2 a b := by
        intro a ha b hb
        have ha1 : a ∈ Hleft1 := hHl2nh_sub_L1 ha
        have ha_not : a ∉ Hgood2 := (Finset.mem_sdiff.mp ha).2
        have hb1 : b ∈ Hleft1 := hHg2_sub_L1 hb
        have hb_gt : ord2 eStar2 b ∧ b ≠ eStar2 := (Finset.mem_filter.mp hb).2
        by_cases hae : a = eStar2
        · exact hae ▸ hb_gt.1
        · rcases hord2.2.2 a ha1 eStar2 (hW2r_sub heStar2_W2r) hae with ha_lt | he_lt
          · exact hord2.2.1 a ha1 eStar2 (hW2r_sub heStar2_W2r) b hb1 ha_lt hb_gt.1
          · exact absurd (Finset.mem_filter.mpr ⟨ha1, he_lt, hae⟩) ha_not
      have hL2nh_min : ∀ e ∈ Hleft2_nonhuge, r3 ≤ e.card := by
        intro e he
        have he1 : e ∈ Hleft1 := hHl2nh_sub_L1 he
        have he_not : e ∉ Hgood2 := (Finset.mem_sdiff.mp he).2
        by_cases hee : e = eStar2
        · simp [r3, hee]
        · rcases hord2.2.2 e he1 eStar2 (hW2r_sub heStar2_W2r) hee with hlt | hgt
          · exact hO2_2 eStar2 (hW2r_sub heStar2_W2r) e he1 (Or.inr hlt) (Or.inl rfl)
          · exact absurd (Finset.mem_filter.mpr ⟨he1, hgt, hee⟩) he_not
      have hr3_ge2 : 2 ≤ r3 := le_trans hr1_ge2 (hL1_r1 eStar2 (hW2r_sub heStar2_W2r))
      -- Enlarge W2_raw to the interval W2 = [fStar, eStar2] in ord2
      rcases exists_min_in_linearOrder hord2 hW2r_sub hW2r_ne with ⟨fStar, hfStar_W2r, hfStar_min⟩
      let W2 := Hleft1.filter (fun e => (e = fStar ∨ ord2 fStar e) ∧ (e = eStar2 ∨ ord2 e eStar2))
      let H3_nonhuge := Hleft2_nonhuge \ W2
      let H3 := H3_nonhuge ∪ Hhuge
      have hW2r_sub_W2 : W2_raw ⊆ W2 := fun e he =>
        Finset.mem_filter.mpr ⟨hW2r_sub he, hfStar_min e he, heStar2_last e he⟩
      have hW2_sub_L2nh : W2 ⊆ Hleft2_nonhuge := by
        intro e he
        have he1 : e ∈ Hleft1 := (Finset.mem_filter.mp he).1
        have he_le : e = eStar2 ∨ ord2 e eStar2 := (Finset.mem_filter.mp he).2.2
        refine Finset.mem_sdiff.mpr ⟨he1, fun heG2 => ?_⟩
        have he_gt := (Finset.mem_filter.mp heG2).2
        rcases he_le with rfl | hlt
        · exact he_gt.2 rfl
        · exact hord2.1 e he1 (hord2.2.1 e he1 eStar2 (hW2r_sub heStar2_W2r) e he1 hlt he_gt.1)
      have hW2_sub_L2 : W2 ⊆ Hleft2 := Finset.Subset.trans hW2_sub_L2nh Finset.subset_union_left
      have hH3_sub_L2 : H3 ⊆ Hleft2 := Finset.union_subset_union_left Finset.sdiff_subset
      have hL2_sub_H : Hleft2 ⊆ H := Finset.union_subset
        (Finset.Subset.trans hHl2nh_sub_L1 hL1_sub_H) (Finset.filter_subset _ _)
      have hW2_sub_H : W2 ⊆ H := Finset.Subset.trans hW2_sub_L2 hL2_sub_H
      have hH3_sub_H : H3 ⊆ H := Finset.Subset.trans hH3_sub_L2 hL2_sub_H
      have hdisj_W2_H3 : Disjoint W2 H3 := by
        refine Finset.disjoint_union_right.mpr ⟨disjoint_sdiff_self_right, ?_⟩
        exact Finset.disjoint_of_subset_left hW2_sub_L2nh hdisj_L2nh_Hh
      have hpart_L2 : Hleft2 = W2 ∪ H3 := by
        ext e; simp only [Hleft2, H3, H3_nonhuge, Finset.mem_union, Finset.mem_sdiff]
        by_cases h : e ∈ W2
        · exact ⟨fun _ => Or.inl h, fun _ => Or.inl (hW2_sub_L2nh h)⟩
        · simp [h]
      have hW2_vol : 1 - δ ^ 3 ≤ volume n W2 :=
        le_trans hW22_bound (le_trans hW2r_vol (volume_mono n hW2r_sub_W2))
      have hW2_range : ∀ e ∈ W2, (r3 : ℝ) ≤ (e.card : ℝ) ∧ (e.card : ℝ) ≤ (1 + 4 * x) * (r3 : ℝ) := by
        intro e he
        have he1 : e ∈ Hleft1 := (Finset.mem_filter.mp he).1
        have ⟨hge_f, hle_e⟩ := (Finset.mem_filter.mp he).2
        have hmin_e : r3 ≤ e.card := hL2nh_min e (hW2_sub_L2nh he)
        have hmax_e : e.card ≤ fStar.card := hO2_2 e he1 fStar (hW2r_sub hfStar_W2r) (hge_f.imp Eq.symm id) hle_e
        have hf_ratio := hW2r_ratio fStar hfStar_W2r eStar2 heStar2_W2r
        refine ⟨by exact_mod_cast hmin_e, ?_⟩
        have h1 : (e.card : ℝ) ≤ (fStar.card : ℝ) := by exact_mod_cast hmax_e
        have h2 : (1 + 3 * fourthRoot (3 * σ) * 1 ^ 4) * (r3 : ℝ) ≤ (1 + 4 * x) * (r3 : ℝ) := by
          have hr3_nn : (0 : ℝ) ≤ (r3 : ℝ) := Nat.cast_nonneg r3
          nlinarith only [h3fr, hr3_nn]
        exact le_trans h1 (le_trans hf_ratio h2)
      -- Check if r3 > √n / (1 - 4σ) (violation of (6.12)) -> reduce to Case 1!
      by_cases h612 : (r3 : ℝ) ≤ Real.sqrt (n : ℝ) / (1 - 4 * σ)
      · -- (6.12) holds! Note Hhuge edges have size ≥ β n / 4 ≥ √n / (1 - 4σ) ≥ r3!
        have hHhuge_ge_r3 : ∀ e ∈ Hhuge, r3 ≤ e.card := by
          intro e he
          have hh : β * (n : ℝ) / 4 ≤ (e.card : ℝ) := (Finset.mem_filter.mp he).2
          have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
          have hβsq : 8 / β ≤ Real.sqrt (n : ℝ) := by
            have h1 : (8 / β) ^ 2 ≤ (n : ℝ) := by
              -- 64 / β^2 ≤ 256 / (β^2 * σ) ≤ n
              have : (8 / β) ^ 2 ≤ 256 / (β ^ 2 * σ) := by
                have h64 : (8 / β) ^ 2 = 64 / β ^ 2 := by ring
                rw [h64, div_le_div_iff₀ (sq_pos_of_pos hβ_0) (by positivity)]
                have hβ2_pos : 0 < β ^ 2 := sq_pos_of_pos hβ_0
                nlinarith only [hσ_4, hβ2_pos]
              exact le_trans this hn_βσ
            exact (Real.le_sqrt (by positivity) hn_pos.le).mpr h1
          have hr3_le_βn : (r3 : ℝ) ≤ β * (n : ℝ) / 4 := by
            have h1 : 8 ≤ β * Real.sqrt (n : ℝ) := by
              have hdiv := (div_le_iff₀ hβ_0).mp hβsq; linarith only [hdiv]
            have h2 : Real.sqrt (n : ℝ) / (1 - 4 * σ) ≤ 2 * Real.sqrt (n : ℝ) := by
              rw [div_le_iff₀ (by linarith only [hσ_1m])]; nlinarith only [hσ_1m, hsq_pos]
            have h3 : 2 * Real.sqrt (n : ℝ) ≤ β * (n : ℝ) / 4 := by
              have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
                Real.mul_self_sqrt hn_pos.le
              have hmul := mul_le_mul_of_nonneg_right h1 hsq_pos.le
              have hassoc : β * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = β * (n : ℝ) := by
                rw [mul_assoc, hsq_n]
              linarith only [hmul, hassoc]
            linarith only [h612, h2, h3]
          have : (r3 : ℝ) ≤ (e.card : ℝ) := le_trans hr3_le_βn hh
          exact_mod_cast this
        have hL2_min : ∀ e ∈ Hleft2, r3 ≤ e.card := by
          intro e he
          rcases Finset.mem_union.mp he with h1 | h2
          · exact hL2nh_min e h1
          · exact hHhuge_ge_r3 e h2
        -- Third application of Lemma 6.2 to H3 -> must satisfy (6.2:a)!
        have hH3_lin : IsLinearHypergraph H3 := isLinearHypergraph_subset hH hH3_sub_H
        have hH3_r1 : ∀ e ∈ H3, r1 ≤ e.card := fun e he => le_of_lt (hH_size e (hH3_sub_H he))
        rcases h62_3 r1 hr1_3 H3 hH3_lin hH3_r1 with ⟨ord3, hord3, hcase3_62⟩
        have hdpre_H3 : ∀ e ∈ H3, (dPre H3 ord3 e : ℝ) ≤ (n : ℝ) / 2000 := by
          rcases hcase3_62 with h3a | ⟨W3, hW3_sub, _, _, hW3_v, _⟩
          · intro e he
            have h3e := h3a e he
            rw [hnV] at h3e
            dsimp [τ3] at h3e
            linarith only [h3e]
          · exfalso
            rw [hnV] at hW3_v
            have hdisj_W2_W3 : Disjoint W2 W3 := Finset.disjoint_of_subset_right hW3_sub hdisj_W2_H3
            have hsum := volume_add_le_one_of_disjoint hnV hn2 hH hW2_sub_H
              (Finset.Subset.trans hW3_sub hH3_sub_H) hdisj_W2_W3
            linarith only [hsum, hW2_vol, hW3_v, hW3_vol]
        -- Common dPre bounds for Hgood2 and Hgood1
        have hdpre_G2 : ∀ e ∈ Hgood2,
            ((edgeNB Hleft2 e).card : ℝ) + (dPre Hgood2 ord2 e : ℝ) ≤ (1 - 2 * σ) * (n : ℝ) := by
          intro e he
          have hu : ((edgeNB Hleft2 e).card : ℝ) ≤
              ((edgeNB Hleft2_nonhuge e).card : ℝ) + ((edgeNB Hhuge e).card : ℝ) := by
            rw [show Hleft2 = Hleft2_nonhuge ∪ Hhuge from rfl, edgeNB_union]
            exact_mod_cast Finset.card_union_le _ _
          have h1 : ((edgeNB Hhuge e).card : ℝ) ≤ (Hhuge.card : ℝ) :=
            Nat.cast_le.mpr (edgeNB_le_card Hhuge e)
          have hsplit := dPre_split_preceding hpart_L1 hdisj_L2nh_G2 hL2nh_prec_G2 he
          have hsplitR : ((edgeNB Hleft2_nonhuge e).card : ℝ) + (dPre Hgood2 ord2 e : ℝ) =
              (dPre Hleft1 ord2 e : ℝ) := by exact_mod_cast hsplit
          have hG2_bnd := hO1_2 e (hHg2_sub_L1 he) (Finset.mem_filter.mp he).2.1
            (Finset.mem_filter.mp he).2.2
          nlinarith only [hu, h1, hsplitR, hG2_bnd, hHhuge_card, hσ_0, hn_pos]
        have hdpre_G1 : ∀ e ∈ Hgood1,
            ((edgeNB (Hleft2 ∪ Hgood2) e).card : ℝ) + (dPre Hgood1 ord1 e : ℝ) ≤ (γ2 / 2) * (n : ℝ) := by
          intro e he
          have heq : Hleft2 ∪ Hgood2 = Hleft1 ∪ Hhuge := by
            rw [hpart_L1]; exact Finset.union_right_comm Hleft2_nonhuge Hhuge Hgood2
          rw [heq, edgeNB_union]
          have hu : ((edgeNB Hleft1 e ∪ edgeNB Hhuge e).card : ℝ) ≤
              ((edgeNB Hleft1 e).card : ℝ) + ((edgeNB Hhuge e).card : ℝ) := by
            exact_mod_cast Finset.card_union_le _ _
          have h1 : ((edgeNB Hhuge e).card : ℝ) ≤ (Hhuge.card : ℝ) :=
            Nat.cast_le.mpr (edgeNB_le_card Hhuge e)
          have hsplit := dPre_split_preceding hpart_H'_L1_G1 hdisj_L1_G1 hL1_prec_G1 he
          have hsplitR : ((edgeNB Hleft1 e).card : ℝ) + (dPre Hgood1 ord1 e : ℝ) =
              (dPre H' ord1 e : ℝ) := by exact_mod_cast hsplit
          have hG1_bnd := hO1_1 e (hHg1_sub' he) (Finset.mem_filter.mp he).2.1
            (Finset.mem_filter.mp he).2.2
          dsimp [τ1] at hG1_bnd
          linarith only [hu, h1, hsplitR, hG1_bnd, hHhuge_card_γ2]
        -- Split into Case 2.1 (r3 < (1 - δ) √n) and Case 2.2 (r3 ≥ (1 - δ) √n)
        by_cases hr3_lt : (r3 : ℝ) < (1 - δ) * Real.sqrt (n : ℝ)
        · -- Case 2.1
          have hdisj_G2_G1 : Disjoint Hgood2 Hgood1 :=
            Finset.disjoint_of_subset_left hHg2_sub_L1 hdisj_L1_G1
          have hdisj_L2_G : Disjoint (W2 ∪ H3) (Hgood2 ∪ Hgood1) := by
            rw [← hpart_L2]
            exact Finset.disjoint_union_right.mpr
              ⟨hdisj_L2_G2, Finset.disjoint_of_subset_left Finset.subset_union_left hdisj_L2G2_G1⟩
          have hpart_21 : H = (W2 ∪ H3) ∪ (Hgood2 ∪ Hgood1) := by
            rw [hpart_H_3, hpart_L2, Finset.union_assoc]
          have hHhuge_sub_H3 : Hhuge ⊆ H3 := Finset.subset_union_right
          -- Apply uniform Cor 6.5 grid to W2L = W2.filter (r0 < e.card)
          have hW2_col : ColourIndexAtMost (W2.filter (fun e => r0 < e.card))
              ((1 - 3 * (1 - (r3 : ℝ) / Real.sqrt (n : ℝ)) / 2000) * (n : ℝ)) := by
            by_cases hr3_gr : r0_grid ≤ r3
            · exact hgrid n hn_grid r3 hr3_gr (4 * x) (by positivity) hx_grid hnV
                (W2.filter (fun e => r0 < e.card))
                (isLinearHypergraph_subset hH (Finset.Subset.trans (Finset.filter_subset _ _) hW2_sub_H))
                (fun e he => hW2_range e (Finset.mem_filter.mp he).1) hr3_lt
            · have hW2L_empty : W2.filter (fun e => r0 < e.card) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro e he
                push_neg
                have hle := (hW2_range e he).2
                have hx1 : 4 * x ≤ 1 := by
                  have hfr := fourthRoot_le_of_le_pow_four hσ_0.le (by positivity) hσ_grid
                  have hm : min α0_grid 1 ≤ 1 := min_le_right _ _
                  linarith only [hfr, hm]
                have hr3_lt_g : (r3 : ℝ) < (r0_grid : ℝ) := by exact_mod_cast (by omega : r3 < r0_grid)
                have h2g : 2 * (r0_grid : ℝ) ≤ (r0 : ℝ) := by
                  exact_mod_cast (by omega : 2 * r0_grid ≤ r0)
                have hr3_nn : (0 : ℝ) ≤ (r3 : ℝ) := Nat.cast_nonneg r3
                have : (e.card : ℝ) < (r0 : ℝ) := by nlinarith only [hle, hx1, hr3_lt_g, h2g, hr3_nn]
                exact_mod_cast this.le
              rw [hW2L_empty]
              refine ⟨0, ?_, ⟨(fun e => (Finset.not_mem_empty _ e.2).elim),
                (fun e => (Finset.not_mem_empty _ e.2).elim)⟩⟩
              have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
              have hle1 : 1 - (r3 : ℝ) / Real.sqrt (n : ℝ) ≤ 1 := by
                have hdiv : 0 ≤ (r3 : ℝ) / Real.sqrt (n : ℝ) := div_nonneg (Nat.cast_nonneg _) hsq_pos.le
                linarith only [hdiv]
              nlinarith only [hle1, hn_pos]
          let rG := orderConcat Hgood2 ord2 ord1
          have hrG : IsLinearOrderOn (Hgood2 ∪ Hgood1) rG :=
            isLinearOrderOn_concat (isLinearOrderOn_subset hord2 hHg2_sub_L1)
              (isLinearOrderOn_subset hord1 hHg1_sub')
          have hdpre_G : ∀ e ∈ Hgood2 ∪ Hgood1,
              ((edgeNB (W2 ∪ H3) e).card : ℝ) + (dPre (Hgood2 ∪ Hgood1) rG e : ℝ) ≤
                (1 - 2 * σ) * (n : ℝ) := by
            intro e he
            rw [← hpart_L2]
            by_cases he2 : e ∈ Hgood2
            · rw [dPre_concat_left he2]
              exact hdpre_G2 e he2
            · have he1 : e ∈ Hgood1 := (Finset.mem_union.mp he).resolve_left he2
              rw [dPre_concat_right hdisj_G2_G1 he1]
              have hdisj_nb : Disjoint (edgeNB Hleft2 e) (edgeNB Hgood2 e) :=
                Finset.disjoint_filter_filter hdisj_L2_G2
              have hsum_nb : (edgeNB Hleft2 e).card + (edgeNB Hgood2 e).card =
                  (edgeNB (Hleft2 ∪ Hgood2) e).card := by
                rw [edgeNB_union Hleft2 Hgood2 e, Finset.card_union_of_disjoint hdisj_nb]
              have hsum_nbR : ((edgeNB Hleft2 e).card : ℝ) + ((edgeNB Hgood2 e).card : ℝ) =
                  ((edgeNB (Hleft2 ∪ Hgood2) e).card : ℝ) := by exact_mod_cast hsum_nb
              have h1 := hdpre_G1 e he1
              push_cast
              nlinarith only [hsum_nbR, h1, hγ2_100, hσ_4, hn_pos]
          have h69_c2_inst : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
              (∀ e ∈ S, r0 ≤ e.card) →
              ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn S rho →
              ∀ lists : {e // e ∈ S} → Finset ℕ,
                (∀ e : {e // e ∈ S}, (dPre S rho e.1 : ℝ) + (1 / 7000 : ℝ) * (n : ℝ) ≤ ((lists e).card : ℝ)) →
                ∃ φ : {e // e ∈ S} → ℕ,
                  IsProperColouringGen S φ ∧ IsAlphaBoundedGen (β / 5) n S φ ∧
                  ∀ e : {e // e ∈ S}, φ e ∈ lists e :=
            fun S hS hSz rho hrho lists hl => h69_2 n hn_c2 r0 hr0_2 hnV S hS hSz rho hrho lists hl
          have h69_c3_inst : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
              (∀ e ∈ S, r0 ≤ e.card) →
              ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn S rho →
              ∀ lists : {e // e ∈ S} → Finset ℕ,
                (∀ e : {e // e ∈ S}, (dPre S rho e.1 : ℝ) + (σ / 4) * (n : ℝ) ≤ ((lists e).card : ℝ)) →
                ∃ φ : {e // e ∈ S} → ℕ,
                  IsProperColouringGen S φ ∧ IsAlphaBoundedGen (β / 5) n S φ ∧
                  ∀ e : {e // e ∈ S}, φ e ∈ lists e :=
            fun S hS hSz rho hrho lists hl => h69_3 n hn_c3 r0 hr0_3 hnV S hS hSz rho hrho lists hl
          rcases case21_typeA (p := p) hnV hn2 hH hσ_0 hσ_4 hδ_0 hδ_small hσ_δ hγ1_0 hγ1_σ hβ_0
            hr0_n hr0_huge hr0_prop68_ineq hr0_ge1 hn_margin hHhuge_card hHhuge_sub_H3
            hW2_sub_H hH3_sub_H (Finset.Subset.trans hHg2_sub_L1 hL1_sub_H)
            (Finset.Subset.trans hHg1_sub' hH'_sub)
            hdisj_W2_H3 hdisj_L2_G hdisj_G2_G1 hpart_21 hW2_vol hr3_ge2 hr3_lt
            (fun e he => hL2_min e (hW2_sub_L2 he))
            (fun e he => hL2_min e (hH3_sub_L2 he))
            hW2_col h68 ord3 hord3 hdpre_H3 rG hrG hdpre_G
            hmmed hφmed_prop hφmed_ab h69_c2_inst h69_c3_inst with ⟨φ, hφA⟩
          exact ⟨φ, Or.inl hφA⟩
        · -- Case 2.2: (1 - δ) √n ≤ r3 ≤ √n / (1 - 4σ)
          push_neg at hr3_lt
          have hW1_vol_final : γ2 ^ 20 ≤ volume n W1 := le_trans hW12_bound hW1_vol'
          have hW1_max : ∀ e ∈ W1, (e.card : ℝ) ≤ (r2 : ℝ) / γ2 ^ 10 := by
            intro e he
            have h1 := hW1_ratio e he eStar1 heStar1_W1
            have h2 : (1 + 3 * fourthRoot τ1 * K1 ^ 4) * (r2 : ℝ) ≤ (1 / γ2 ^ 10) * (r2 : ℝ) :=
              mul_le_mul_of_nonneg_right hW11_factor (Nat.cast_nonneg r2)
            have h3 : (1 / γ2 ^ 10) * (r2 : ℝ) = (r2 : ℝ) / γ2 ^ 10 := by ring
            linarith only [h1, h2, h3]
          have hW2_ext : ∀ e ∈ W2, IsFPPExtremal p n e ∧ (e.card : ℝ) < (1 + δ) * Real.sqrt (n : ℝ) := by
            intro e he
            have ⟨hlo, hhi⟩ := hW2_range e he
            have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
            have hstrict : (1 + 4 * x) / (1 - 4 * σ) < 1 + δ := by
              rw [div_lt_iff₀ (by linarith only [hσ_1m])]
              have hx_δ : x ≤ δ / 30 := by linarith only [hx_δ3, hδ3_le]
              have h4σ : 4 * σ ≤ 4 * x / 3 := by linarith only [hx_3σ]
              nlinarith only [hx_δ, h4σ, hδ_0, hδ_1, hσ_0, hσ_1m, hx_pos]
            have hupper : (e.card : ℝ) < (1 + δ) * Real.sqrt (n : ℝ) := by
              have h1 : (1 + 4 * x) * (r3 : ℝ) ≤ (1 + 4 * x) * (Real.sqrt (n : ℝ) / (1 - 4 * σ)) :=
                mul_le_mul_of_nonneg_left h612 (by positivity)
              have h2 : (1 + 4 * x) * (Real.sqrt (n : ℝ) / (1 - 4 * σ)) =
                  ((1 + 4 * x) / (1 - 4 * σ)) * Real.sqrt (n : ℝ) := by ring
              have h3 : ((1 + 4 * x) / (1 - 4 * σ)) * Real.sqrt (n : ℝ) < (1 + δ) * Real.sqrt (n : ℝ) :=
                mul_lt_mul_of_pos_right hstrict hsq_pos
              linarith only [hhi, h1, h2, h3]
            exact ⟨⟨le_trans hr3_lt hlo, hupper.le⟩, hupper⟩
          have h51_inst : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
              (∀ e ∈ S, (1 - δ) * Real.sqrt (n : ℝ) ≤ (e.card : ℝ)) →
              ∃ φ : {e // e ∈ S} → Fin n, IsProperColouring S φ ∧ ∀ c : Fin n, classCard S φ c ≤ 2 :=
            fun S hS hSz => h51_δ n hn_51 hnV S hS hSz
          have h69_c4_inst : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
              (∀ e ∈ S, r0 ≤ e.card) →
              ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn S rho →
              ∀ lists : {e // e ∈ S} → Finset ℕ,
                (∀ e : {e // e ∈ S}, (dPre S rho e.1 : ℝ) + σ * (n : ℝ) ≤ ((lists e).card : ℝ)) →
                ∃ φ : {e // e ∈ S} → ℕ,
                  IsProperColouringGen S φ ∧ IsAlphaBoundedGen (β / 5) n S φ ∧
                  ∀ e : {e // e ∈ S}, φ e ∈ lists e :=
            fun S hS hSz rho hrho lists hl => h69_4 n hn_c4 r0 hr0_4 hnV S hS hSz rho hrho lists hl
          have h69_c5_inst : ∀ (S : Finset (Finset V)), IsLinearHypergraph S →
              (∀ e ∈ S, r1 ≤ e.card) →
              ∀ rho : Finset V → Finset V → Prop, IsLinearOrderOn S rho →
              ∀ lists : {e // e ∈ S} → Finset ℕ,
                (∀ e : {e // e ∈ S}, (dPre S rho e.1 : ℝ) + (γ2 / 3) * (n : ℝ) ≤ ((lists e).card : ℝ)) →
                ∃ φ : {e // e ∈ S} → ℕ,
                  IsProperColouringGen S φ ∧ IsAlphaBoundedGen (γ1 / 2) n S φ ∧
                  ∀ e : {e // e ∈ S}, φ e ∈ lists e :=
            fun S hS hSz rho hrho lists hl => h69_5 n hn_c5 r1 hr1_c5 hnV S hS hSz rho hrho lists hl
          rcases case22_typeB (p := p) hnV hn2 hH hγ2_0 hγ2_100 hδ_0 hδ_small hδ_γ2 hσ_0 hσ_4
            hγ1_0 hγ1_γ2 hβ_0 hβ_γ1 hr0_huge hn_δ hn_γ2 hn_r0_r2 hHhuge_card
            Finset.subset_union_right (Finset.Subset.trans hW1_sub' hH'_sub) hW2_sub_L2
            hL1_sub_H hL2_sub_H hHg2_sub_L1 (Finset.Subset.trans hHg1_sub' hH'_sub)
            hdisj_L2_G2 hdisj_L2G2_G1 hpart_H_3 hW1_vol_final hW1_max hW2_vol hW2_ext
            hL1_min hL2_min hr3_lt h51_inst ord2 (isLinearOrderOn_subset hord2 hHg2_sub_L1) hdpre_G2
            ord1 (isLinearOrderOn_subset hord1 hHg1_sub') hdpre_G1
            (fun e he => le_of_lt (hH_size e (hH'_sub (hHg1_sub' he))))
            h69_c4_inst h69_c5_inst with ⟨φ, hφB⟩
          exact ⟨φ, Or.inr hφB⟩
      · -- (6.12) fails: r3 > √n / (1 - 4σ) -> e(Hleft2_nonhuge) ≤ (1 - 3σ) n -> Case 1!
        push_neg at h612
        have hL2nh_card : (Hleft2_nonhuge.card : ℝ) ≤ (1 - 3 * σ) * (n : ℝ) := by
          have hvol_le : volume n Hleft2_nonhuge ≤ 1 :=
            volume_le_one hnV hn2 (isLinearHypergraph_subset hH
              (Finset.Subset.trans hHl2nh_sub_L1 hL1_sub_H))
          have hvol_ge := volume_ge_of_min_size (n := n) hL2nh_min
          have hch_pos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hn2
          have hprod : (Hleft2_nonhuge.card : ℝ) * ((r3.choose 2 : ℕ) : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by
            simpa [one_mul] using (div_le_iff₀ hch_pos).mp (le_trans hvol_ge hvol_le)
          have hr3_1 : 1 ≤ r3 := le_trans (by norm_num) hr3_ge2
          have hn_1 : 1 ≤ n := le_trans (by norm_num) hn2
          have h2prod : (Hleft2_nonhuge.card : ℝ) * ((r3 : ℝ) * ((r3 : ℝ) - 1)) ≤
              (n : ℝ) * ((n : ℝ) - 1) := by
            have h1 : 2 * ((Hleft2_nonhuge.card : ℝ) * ((r3.choose 2 : ℕ) : ℝ)) ≤
                2 * ((n.choose 2 : ℕ) : ℝ) := by linarith only [hprod]
            rw [mul_left_comm, two_mul_choose_two_real hr3_1, two_mul_choose_two_real hn_1] at h1
            exact h1
          have hr3_ge_σ : 4 / σ ≤ (r3 : ℝ) := by
            have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) / (1 - 4 * σ) := by
              rw [le_div_iff₀ (by linarith only [hσ_1m])]
              have hsq_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
              nlinarith only [hσ_0, hsq_nn]
            linarith only [hn_sq_σ, h1, h612]
          have hr3_sub : (1 - σ / 2) * (r3 : ℝ) ≤ (r3 : ℝ) - 1 := by
            have hmul : 4 ≤ (r3 : ℝ) * σ := (div_le_iff₀ hσ_0).mp hr3_ge_σ
            linarith only [hmul]
          have hdenom : (1 - σ / 2) * ((n : ℝ) / (1 - 4 * σ) ^ 2) ≤ (r3 : ℝ) * ((r3 : ℝ) - 1) := by
            have h1 : (Real.sqrt (n : ℝ) / (1 - 4 * σ)) ^ 2 ≤ (r3 : ℝ) ^ 2 := by
              have hnn : 0 ≤ Real.sqrt (n : ℝ) / (1 - 4 * σ) := by
                exact div_nonneg (Real.sqrt_nonneg _) (by linarith only [hσ_1m])
              nlinarith only [h612, hnn]
            have h2 : (Real.sqrt (n : ℝ) / (1 - 4 * σ)) ^ 2 = (n : ℝ) / (1 - 4 * σ) ^ 2 := by
              rw [div_pow, Real.sq_sqrt hn_pos.le]
            rw [h2] at h1
            have h3 : (1 - σ / 2) * (r3 : ℝ) ^ 2 ≤ (r3 : ℝ) * ((r3 : ℝ) - 1) := by
              have hr3_nn : 0 ≤ (r3 : ℝ) := Nat.cast_nonneg r3
              nlinarith only [hr3_sub, hr3_nn]
            have h1σ : 0 ≤ 1 - σ / 2 := by linarith only [hσ_4]
            nlinarith only [h1, h3, h1σ]
          have hratio : (1 - 4 * σ) ^ 2 ≤ (1 - 3 * σ) * (1 - σ / 2) := by
            nlinarith only [hσ_0, hσ_1m]
          have hlow : (Hleft2_nonhuge.card : ℝ) * ((1 - σ / 2) * ((n : ℝ) / (1 - 4 * σ) ^ 2)) ≤
              (n : ℝ) ^ 2 := by
            have h1 : (Hleft2_nonhuge.card : ℝ) * ((1 - σ / 2) * ((n : ℝ) / (1 - 4 * σ) ^ 2)) ≤
                (Hleft2_nonhuge.card : ℝ) * ((r3 : ℝ) * ((r3 : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hdenom (Nat.cast_nonneg _)
            nlinarith only [h1, h2prod, hn_pos]
          have hpos_den : 0 < (1 - 4 * σ) ^ 2 := sq_pos_of_pos (by linarith only [hσ_1m])
          have hmul := mul_le_mul_of_nonneg_right hlow hpos_den.le
          have hsimp : (Hleft2_nonhuge.card : ℝ) * ((1 - σ / 2) * ((n : ℝ) / (1 - 4 * σ) ^ 2)) *
              (1 - 4 * σ) ^ 2 = (Hleft2_nonhuge.card : ℝ) * (1 - σ / 2) * (n : ℝ) := by
            field_simp [hpos_den.ne']; ring
          rw [hsimp] at hmul
          have hmul2 : (Hleft2_nonhuge.card : ℝ) * ((1 - σ / 2) * (n : ℝ)) ≤
              ((1 - 3 * σ) * (n : ℝ)) * ((1 - σ / 2) * (n : ℝ)) := by
            have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
            have hstep : (n : ℝ) ^ 2 * (1 - 4 * σ) ^ 2 ≤ (n : ℝ) ^ 2 * ((1 - 3 * σ) * (1 - σ / 2)) :=
              mul_le_mul_of_nonneg_left hratio hn2_nn
            have hring1 : (Hleft2_nonhuge.card : ℝ) * ((1 - σ / 2) * (n : ℝ)) =
                (Hleft2_nonhuge.card : ℝ) * (1 - σ / 2) * (n : ℝ) := by ring
            have hring2 : ((1 - 3 * σ) * (n : ℝ)) * ((1 - σ / 2) * (n : ℝ)) =
                (n : ℝ) ^ 2 * ((1 - 3 * σ) * (1 - σ / 2)) := by ring
            linarith only [hmul, hstep, hring1, hring2]
          have hpos_f : 0 < (1 - σ / 2) * (n : ℝ) := mul_pos (by linarith only [hσ_4]) hn_pos
          exact le_of_mul_le_mul_right hmul2 hpos_f
        -- Build linear ordering on H with every dPre ≤ (1 - 2σ) n
        rcases exists_linearOrderOn Hhuge with ⟨ordH, hordH⟩
        have hdisj_Hh_L1 : Disjoint Hhuge Hleft1 :=
          Finset.disjoint_of_subset_right hHl1_sub' hdisj_Hh_H'
        have hdisj_HhL1_G1 : Disjoint (Hhuge ∪ Hleft1) Hgood1 :=
          Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_of_subset_right hHg1_sub' hdisj_Hh_H', hdisj_L1_G1⟩
        have hpart_all : H = (Hhuge ∪ Hleft1) ∪ Hgood1 := by
          rw [hpart_H_Hh_H', hpart_H'_L1_G1, Finset.union_assoc]
        let ordHL1 := orderConcat Hhuge ordH ord2
        have hordHL1 : IsLinearOrderOn (Hhuge ∪ Hleft1) ordHL1 :=
          isLinearOrderOn_concat hordH hord2
        let ordAll := orderConcat (Hhuge ∪ Hleft1) ordHL1 ord1
        have hordAll : IsLinearOrderOn H ordAll := by
          rw [hpart_all]; exact isLinearOrderOn_concat hordHL1 (isLinearOrderOn_subset hord1 hHg1_sub')
        have hdpre_all : ∀ e ∈ H, (dPre H ordAll e : ℝ) ≤ (1 - 2 * σ) * (n : ℝ) := by
          intro e he
          rw [hpart_all]
          by_cases heHL : e ∈ Hhuge ∪ Hleft1
          · rw [dPre_concat_left heHL]
            by_cases heH : e ∈ Hhuge
            · rw [dPre_concat_left heH]
              have h1 : (dPre Hhuge ordH e : ℝ) ≤ (Hhuge.card : ℝ) :=
                Nat.cast_le.mpr (dPre_le_card Hhuge ordH e)
              nlinarith only [h1, hHhuge_card, hσ_4, hn_pos]
            · have heL1 : e ∈ Hleft1 := (Finset.mem_union.mp heHL).resolve_left heH
              rw [dPre_concat_right hdisj_Hh_L1 heL1]
              push_cast
              have h1 : ((edgeNB Hhuge e).card : ℝ) ≤ (Hhuge.card : ℝ) :=
                Nat.cast_le.mpr (edgeNB_le_card Hhuge e)
              have h2 : (dPre Hleft1 ord2 e : ℝ) ≤ (1 - 3 * σ) * (n : ℝ) := by
                by_cases heG2 : e ∈ Hgood2
                · exact hO1_2 e heL1 (Finset.mem_filter.mp heG2).2.1 (Finset.mem_filter.mp heG2).2.2
                · have heL2nh : e ∈ Hleft2_nonhuge := Finset.mem_sdiff.mpr ⟨heL1, heG2⟩
                  -- Every predecessor of e in ord2 is in Hleft2_nonhuge!
                  have hsub : (edgeNB Hleft1 e).filter (fun f => ord2 f e) ⊆ Hleft2_nonhuge := by
                    intro f hf
                    have hf1 : f ∈ Hleft1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
                    have hlt : ord2 f e := (Finset.mem_filter.mp hf).2
                    refine Finset.mem_sdiff.mpr ⟨hf1, fun hfG2 => ?_⟩
                    have hgt := hL2nh_prec_G2 e heL2nh f hfG2
                    exact hord2.1 f hf1 (hord2.2.1 f hf1 e heL1 f hf1 hlt hgt)
                  have hc : dPre Hleft1 ord2 e ≤ Hleft2_nonhuge.card := by
                    unfold dPre; exact Finset.card_le_card hsub
                  exact le_trans (Nat.cast_le.mpr hc) hL2nh_card
              nlinarith only [h1, h2, hHhuge_card, hσ_0, hn_pos]
          · have heG1 : e ∈ Hgood1 := (Finset.mem_union.mp (hpart_all ▸ he)).resolve_left heHL
            rw [dPre_concat_right hdisj_HhL1_G1 heG1, edgeNB_union]
            have hu : ((edgeNB Hhuge e ∪ edgeNB Hleft1 e).card : ℝ) ≤
                ((edgeNB Hhuge e).card : ℝ) + ((edgeNB Hleft1 e).card : ℝ) := by
              exact_mod_cast Finset.card_union_le _ _
            have h1 : ((edgeNB Hhuge e).card : ℝ) ≤ (Hhuge.card : ℝ) :=
              Nat.cast_le.mpr (edgeNB_le_card Hhuge e)
            have hsplit := dPre_split_preceding hpart_H'_L1_G1 hdisj_L1_G1 hL1_prec_G1 heG1
            have hsplitR : ((edgeNB Hleft1 e).card : ℝ) + (dPre Hgood1 ord1 e : ℝ) =
                (dPre H' ord1 e : ℝ) := by exact_mod_cast hsplit
            have hG1_bnd := hO1_1 e (hHg1_sub' heG1) (Finset.mem_filter.mp heG1).2.1
              (Finset.mem_filter.mp heG1).2.2
            dsimp [τ1] at hG1_bnd
            push_cast
            nlinarith only [hu, h1, hsplitR, hG1_bnd, hHhuge_card_γ2, hγ2_100, hσ_4, hn_pos]
        rcases case1_typeA (p := p) hH hσ_0 hσ_4 hγ1_0 hγ1_σ hβ_0 hr0_n hr0_huge (by linarith only [hn_margin])
          hmmed hφmed_prop hφmed_ab h69_c1_inst ordAll hordAll hdpre_all with ⟨φ, hφA⟩
        exact ⟨φ, Or.inl hφA⟩

end MainTheorem

end ErdosFaberLovasz.Impl.Thm61.Asm61

