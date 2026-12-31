import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.Pool.Chernoff

/-!
# Generic Per-Bucket Probabilistic Partition for `V3_BAL_PREP_POOL`

Applies uniform `Fin K` coloring Chernoff bounds from `Chernoff.lean` to partition
a single edge bucket `B` across a slice subset `S` while simultaneously preserving
lower-tail degree bounds (`≥ kap`) and upper-tail load bounds (`≤ D_cap / 2`).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.Pool.Bucket

open scoped BigOperators
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.Pool.Chernoff

section GenericBucket

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma card_lift_sub {α : Type*} [DecidableEq α] (B A : Finset α) (hA : A ⊆ B) :
    (Finset.univ.filter (fun x : {e // e ∈ B} => x.1 ∈ A)).card = A.card := by
  have heq : (Finset.univ.filter (fun x : {e // e ∈ B} => x.1 ∈ A)).map
      ⟨Subtype.val, Subtype.val_injective⟩ = A := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
    · intro he; exact ⟨⟨e, hA he⟩, he, rfl⟩
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, heq]

private lemma card_color_inter {α : Type*} [DecidableEq α] {K : ℕ}
    (B A : Finset α) (_hA : A ⊆ B) (ω : {e // e ∈ B} → Fin K) (c : Fin K) :
    ((B.attach.filter (fun x => ω x = c)).map ⟨Subtype.val, Subtype.val_injective⟩ ∩ A).card =
      ((Finset.univ.filter (fun x : {e // e ∈ B} => x.1 ∈ A)).filter (fun x => ω x = c)).card := by
  have heq : ((Finset.univ.filter (fun x : {e // e ∈ B} => x.1 ∈ A)).filter
      (fun x => ω x = c)).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (B.attach.filter (fun x => ω x = c)).map ⟨Subtype.val, Subtype.val_injective⟩ ∩ A := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter, Finset.mem_attach, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨x, hxB⟩, ⟨hxA, hω⟩, rfl⟩
      exact ⟨⟨⟨x, hxB⟩, hω, rfl⟩, hxA⟩
    · rintro ⟨⟨⟨x, hxB⟩, hω, rfl⟩, hxA⟩
      exact ⟨⟨x, hxB⟩, ⟨hxA, hω⟩, rfl⟩
  rw [← heq, Finset.card_map]

private lemma badLow_prob_le {K : ℕ} (hKpos : 0 < K)
    (B A : Finset (V × V)) (hAsub : A ⊆ B) (c : Fin K)
    (kap dMinRem denom : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (hden_pos : (0 : ℝ) < (denom : ℝ))
    (hlow_card : dMinRem ≤ A.card)
    (hcnt : ((K * kap : ℕ) : ℝ) ≤ (1 - η / 8) * (dMinRem : ℝ))
    (hchernoff_kap : (denom : ℝ) < Real.exp ((η / 16) ^ 2 * (kap : ℝ) / 2)) :
    unifProb (fun ω : {e : V × V // e ∈ B} → Fin K =>
      ((Finset.univ.filter (fun x : {e : V × V // e ∈ B} => x.1 ∈ A)).filter
        (fun x => ω x = c)).card < kap) ≤ 1 / (denom : ℝ) := by
  classical
  set liftA := Finset.univ.filter (fun x : {e : V × V // e ∈ B} => x.1 ∈ A)
  have hAcard : liftA.card = A.card := card_lift_sub B A hAsub
  have hd_le : (dMinRem : ℝ) ≤ (liftA.card : ℝ) := by
    rw [hAcard]; exact_mod_cast hlow_card
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  set μ : ℝ := (liftA.card : ℝ) / (K : ℝ)
  have h18_pos : 0 < 1 - η / 8 := by linarith
  have hcnt' : (K : ℝ) * (kap : ℝ) ≤ (1 - η / 8) * (liftA.card : ℝ) := by
    have h1 : (K : ℝ) * (kap : ℝ) ≤ (1 - η / 8) * (dMinRem : ℝ) := by
      simpa [Nat.cast_mul] using hcnt
    exact h1.trans (mul_le_mul_of_nonneg_left hd_le (le_of_lt h18_pos))
  have hkap_le_18 : (kap : ℝ) ≤ (1 - η / 8) * μ := by
    have h2 : (kap : ℝ) ≤ (1 - η / 8) * (liftA.card : ℝ) / (K : ℝ) :=
      (le_div_iff₀' hKr).mpr hcnt'
    simpa [μ, mul_div_assoc] using h2
  have hμ_nn : 0 ≤ μ := by positivity
  have hkap_le_16 : (kap : ℝ) ≤ (1 - η / 16) * μ := by nlinarith
  have hkap_le_μ : (kap : ℝ) ≤ μ := by nlinarith
  have hmono : unifProb (fun ω : {e : V × V // e ∈ B} → Fin K =>
        (liftA.filter (fun x => ω x = c)).card < kap) ≤
      unifProb (fun ω : {e : V × V // e ∈ B} → Fin K =>
        ((liftA.filter (fun x => ω x = c)).card : ℝ) ≤ (kap : ℝ)) :=
    unifProb_mono (fun _ hlt => by exact_mod_cast le_of_lt hlt)
  have hch := unifProb_chernoff_lower hKpos liftA c (a := (kap : ℝ)) (δ := η / 16)
    (by linarith) hkap_le_16
  have hexp_le : Real.exp (-((η / 16) ^ 2 * μ / 2)) ≤
      Real.exp (-((η / 16) ^ 2 * (kap : ℝ) / 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (η / 16) ^ 2 := sq_nonneg _
    nlinarith
  have hinv : Real.exp (-((η / 16) ^ 2 * (kap : ℝ) / 2)) ≤ 1 / (denom : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact le_of_lt (inv_strictAnti₀ hden_pos hchernoff_kap)
  exact (hmono.trans hch).trans (hexp_le.trans hinv)

private lemma badHigh_prob_le {K : ℕ} (hKpos : 0 < K)
    (B A : Finset (V × V)) (hAsub : A ⊆ B) (c : Fin K)
    (D_cap denom : ℕ) (hden_pos : (0 : ℝ) < (denom : ℝ))
    (hhigh_card : 8 * A.card ≤ K * D_cap)
    (hchernoff_cap : (denom : ℝ) < Real.exp ((D_cap : ℝ) / 64)) :
    unifProb (fun ω : {e : V × V // e ∈ B} → Fin K =>
      D_cap / 2 < ((Finset.univ.filter (fun x : {e : V × V // e ∈ B} => x.1 ∈ A)).filter
        (fun x => ω x = c)).card) ≤ 1 / (denom : ℝ) := by
  classical
  set liftA := Finset.univ.filter (fun x : {e : V × V // e ∈ B} => x.1 ∈ A)
  have hUcard : liftA.card = A.card := card_lift_sub B A hAsub
  have hμ : 8 * (liftA.card : ℝ) ≤ (K : ℝ) * (D_cap : ℝ) := by
    rw [hUcard]; exact_mod_cast hhigh_card
  have hmono : unifProb (fun ω : {e : V × V // e ∈ B} → Fin K =>
        D_cap / 2 < (liftA.filter (fun x => ω x = c)).card) ≤
      unifProb (fun ω : {e : V × V // e ∈ B} → Fin K =>
        (D_cap : ℝ) / 2 ≤ ((liftA.filter (fun x => ω x = c)).card : ℝ)) := by
    refine unifProb_mono (fun ω hgt => ?_)
    have hnat : D_cap ≤ 2 * (liftA.filter (fun x => ω x = c)).card := by omega
    have hr : (D_cap : ℝ) ≤ 2 * ((liftA.filter (fun x => ω x = c)).card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hch := unifProb_chernoff_upper hKpos liftA c hμ
  have hexp_le : Real.exp (-(D_cap : ℝ) / 4) ≤ Real.exp (-((D_cap : ℝ) / 64)) := by
    refine Real.exp_le_exp.mpr ?_
    have hDnn : (0 : ℝ) ≤ (D_cap : ℝ) := Nat.cast_nonneg _
    linarith
  have hinv : Real.exp (-((D_cap : ℝ) / 64)) ≤ 1 / (denom : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact le_of_lt (inv_strictAnti₀ hden_pos hchernoff_cap)
  exact (hmono.trans hch).trans (hexp_le.trans hinv)

/-- Generic probabilistic partition of a single edge bucket `B` across a subset `S` of slices. -/
lemma exists_bucket_partition {rp : ℕ}
    (B : Finset (V × V)) (S : Finset (Fin rp))
    (kap dMinRem D_cap : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (targetLow : Fin rp → V → Finset (V × V))
    (isGoodLow : Fin rp → V → Prop)
    (targetHigh : Fin rp → V → Finset (V × V))
    (isGoodHigh : Fin rp → V → Prop)
    (hsubLow : ∀ i ∈ S, ∀ v, targetLow i v ⊆ B)
    (hsubHigh : ∀ i ∈ S, ∀ y, targetHigh i y ⊆ B)
    (hlow_card : ∀ i ∈ S, ∀ v, isGoodLow i v → dMinRem ≤ (targetLow i v).card)
    (hhigh_card : ∀ i ∈ S, ∀ y, isGoodHigh i y → 8 * (targetHigh i y).card ≤ S.card * D_cap)
    (hcnt : ((S.card * kap : ℕ) : ℝ) ≤ (1 - η / 8) * (dMinRem : ℝ))
    (hchernoff_kap : ((8 * rp * Fintype.card V : ℕ) : ℝ) <
      Real.exp ((η / 16) ^ 2 * (kap : ℝ) / 2))
    (hchernoff_cap : ((8 * rp * Fintype.card V : ℕ) : ℝ) <
      Real.exp ((D_cap : ℝ) / 64)) :
    ∃ H : Fin rp → Finset (V × V),
      (∀ i, H i ⊆ B) ∧
      (∀ i j, i ≠ j → Disjoint (H i) (H j)) ∧
      (∀ i ∈ S, ∀ v, isGoodLow i v → kap ≤ (H i ∩ targetLow i v).card) ∧
      (∀ i ∈ S, ∀ y, isGoodHigh i y → (H i ∩ targetHigh i y).card ≤ D_cap / 2) := by
  classical
  by_cases hK : S.card = 0
  · refine ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _, ?_, ?_⟩
    · intro i hi; exfalso; exact Finset.card_ne_zero.mpr ⟨i, hi⟩ hK
    · intro i hi; exfalso; exact Finset.card_ne_zero.mpr ⟨i, hi⟩ hK
  have hKpos : 0 < S.card := Nat.pos_of_ne_zero hK
  by_cases hV : Fintype.card V = 0
  · have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    refine ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _, ?_, ?_⟩
    · intro _ _ v; exact hEmpty.elim v
    · intro _ _ y; exact hEmpty.elim y
  have hVpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hV
  have hrp_le : S.card ≤ rp := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hrp_pos : 0 < rp := lt_of_lt_of_le hKpos hrp_le
  set K : ℕ := S.card
  obtain ⟨eS⟩ : Nonempty ({i : Fin rp // i ∈ S} ≃ Fin K) :=
    ⟨Fintype.equivFinOfCardEq (by simp [K])⟩
  let α := {e : V × V // e ∈ B}
  let liftA : Finset (V × V) → Finset α := fun A => Finset.univ.filter (fun x : α => x.1 ∈ A)
  let BadLow : Fin rp → V → (α → Fin K) → Prop := fun i v ω =>
    ∃ hi : i ∈ S, isGoodLow i v ∧
      ((liftA (targetLow i v)).filter (fun x => ω x = eS ⟨i, hi⟩)).card < kap
  let BadHigh : Fin rp → V → (α → Fin K) → Prop := fun i y ω =>
    ∃ hi : i ∈ S, isGoodHigh i y ∧
      D_cap / 2 < ((liftA (targetHigh i y)).filter (fun x => ω x = eS ⟨i, hi⟩)).card
  have hden_pos : (0 : ℝ) < ((8 * rp * Fintype.card V : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by norm_num : 0 < 8) hrp_pos) hVpos)
  have hlow_prob : ∀ p ∈ S ×ˢ (Finset.univ : Finset V),
      unifProb (BadLow p.1 p.2) ≤ 1 / ((8 * rp * Fintype.card V : ℕ) : ℝ) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hi, _⟩
    by_cases hg : isGoodLow p.1 p.2
    · refine (unifProb_mono (fun ω hω => ?_)).trans
        (badLow_prob_le hKpos B (targetLow p.1 p.2) (hsubLow p.1 hi p.2) (eS ⟨p.1, hi⟩)
          kap dMinRem (8 * rp * Fintype.card V) η hη0 hη1 hden_pos
          (hlow_card p.1 hi p.2 hg) hcnt hchernoff_kap)
      rcases hω with ⟨hi', _, hlt⟩
      rwa [Subsingleton.elim hi' hi] at hlt
    · rw [unifProb_eq_zero (fun _ ⟨_, hg', _⟩ => hg hg')]; positivity
  have hhigh_prob : ∀ p ∈ S ×ˢ (Finset.univ : Finset V),
      unifProb (BadHigh p.1 p.2) ≤ 1 / ((8 * rp * Fintype.card V : ℕ) : ℝ) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hi, _⟩
    by_cases hg : isGoodHigh p.1 p.2
    · refine (unifProb_mono (fun ω hω => ?_)).trans
        (badHigh_prob_le hKpos B (targetHigh p.1 p.2) (hsubHigh p.1 hi p.2) (eS ⟨p.1, hi⟩)
          D_cap (8 * rp * Fintype.card V) hden_pos
          (hhigh_card p.1 hi p.2 hg) hchernoff_cap)
      rcases hω with ⟨hi', _, hgt⟩
      rwa [Subsingleton.elim hi' hi] at hgt
    · rw [unifProb_eq_zero (fun _ ⟨_, hg', _⟩ => hg hg')]; positivity
  have hsum_const_le : ∑ _p ∈ S ×ˢ (Finset.univ : Finset V),
      (1 / ((8 * rp * Fintype.card V : ℕ) : ℝ)) ≤ 1 / 8 := by
    rw [Finset.sum_const, Finset.card_product, Finset.card_univ, nsmul_eq_mul, mul_one_div]
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 8)]
    have hK_le_rp : (K : ℝ) ≤ (rp : ℝ) := by exact_mod_cast hrp_le
    have hV_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith
  set P_all : (α → Fin K) → Prop := fun ω =>
    (∃ p ∈ S ×ˢ (Finset.univ : Finset V), BadLow p.1 p.2 ω) ∨
    (∃ p ∈ S ×ˢ (Finset.univ : Finset V), BadHigh p.1 p.2 ω)
  have hlt_one : unifProb P_all < 1 := by
    have h1 := unifProb_union_le
      (fun ω => ∃ p ∈ S ×ˢ (Finset.univ : Finset V), BadLow p.1 p.2 ω)
      (fun ω => ∃ p ∈ S ×ˢ (Finset.univ : Finset V), BadHigh p.1 p.2 ω)
    have h2 := unifProb_biUnion_le (S ×ˢ (Finset.univ : Finset V)) (fun p => BadLow p.1 p.2)
    have h3 := unifProb_biUnion_le (S ×ˢ (Finset.univ : Finset V)) (fun p => BadHigh p.1 p.2)
    have hsum1 : ∑ p ∈ S ×ˢ (Finset.univ : Finset V), unifProb (BadLow p.1 p.2) ≤ 1 / 8 :=
      (Finset.sum_le_sum hlow_prob).trans hsum_const_le
    have hsum2 : ∑ p ∈ S ×ˢ (Finset.univ : Finset V), unifProb (BadHigh p.1 p.2) ≤ 1 / 8 :=
      (Finset.sum_le_sum hhigh_prob).trans hsum_const_le
    calc unifProb P_all
        ≤ unifProb (fun ω => ∃ p ∈ S ×ˢ (Finset.univ : Finset V), BadLow p.1 p.2 ω) +
            unifProb (fun ω => ∃ p ∈ S ×ˢ (Finset.univ : Finset V), BadHigh p.1 p.2 ω) := h1
      _ ≤ (∑ p ∈ S ×ˢ (Finset.univ : Finset V), unifProb (BadLow p.1 p.2)) +
            (∑ p ∈ S ×ˢ (Finset.univ : Finset V), unifProb (BadHigh p.1 p.2)) :=
            add_le_add h2 h3
      _ ≤ 1 / 8 + 1 / 8 := add_le_add hsum1 hsum2
      _ < 1 := by norm_num
  rcases exists_not_of_unifProb_lt_one hKpos P_all hlt_one with ⟨ω, hω⟩
  refine ⟨fun i => if hi : i ∈ S then
      (B.attach.filter (fun x => ω x = eS ⟨i, hi⟩)).map ⟨Subtype.val, Subtype.val_injective⟩
    else ∅, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with hi
    · intro e he
      rcases Finset.mem_map.mp he with ⟨⟨x, hxB⟩, _, rfl⟩
      exact hxB
    · exact Finset.empty_subset _
  · intro i j hij
    dsimp only
    split_ifs with hi hj
    · refine Finset.disjoint_left.mpr (fun e hei hej => ?_)
      rcases Finset.mem_map.mp hei with ⟨⟨x, hxB⟩, hx1, rfl⟩
      rcases Finset.mem_map.mp hej with ⟨⟨y, hyB⟩, hy1, hxy⟩
      dsimp only [Function.Embedding.coeFn_mk] at hxy
      have hsub : (⟨y, hyB⟩ : {e // e ∈ B}) = ⟨x, hxB⟩ := Subtype.ext hxy
      have heq1 : ω ⟨x, hxB⟩ = eS ⟨i, hi⟩ := (Finset.mem_filter.mp hx1).2
      have heq2 : ω ⟨x, hxB⟩ = eS ⟨j, hj⟩ := hsub ▸ (Finset.mem_filter.mp hy1).2
      have : (⟨i, hi⟩ : {t // t ∈ S}) = ⟨j, hj⟩ := eS.injective (heq1.symm.trans heq2)
      exact hij (congrArg Subtype.val this)
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  · intro i hi v hg
    dsimp only
    rw [dif_pos hi, card_color_inter B (targetLow i v) (hsubLow i hi v) ω (eS ⟨i, hi⟩)]
    by_contra hlt
    push_neg at hlt
    exact hω (Or.inl ⟨(i, v), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, ⟨hi, hg, hlt⟩⟩)
  · intro i hi y hg
    dsimp only
    rw [dif_pos hi, card_color_inter B (targetHigh i y) (hsubHigh i hi y) ω (eS ⟨i, hi⟩)]
    by_contra hgt
    push_neg at hgt
    exact hω (Or.inr ⟨(i, y), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, ⟨hi, hg, hgt⟩⟩)

end GenericBucket

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.Pool.Bucket
