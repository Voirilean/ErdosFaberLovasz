import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Prop310

/-!
# Contracted digraph robust outexpansion and semidegree bounds
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven

open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Prop310

/-- Digraph obtained by contracting `a` and `b` in `H` into `a` on `{x : W // x ≠ b}`:
`a` keeps out-neighbours `N_H(a) \ {b}` and gets in-neighbours `N_H(b) \ {a}`. -/
def contractedDigraph {W : Type} [Fintype W] [DecidableEq W]
    (H : Finset (Finset W)) (a b : W) :
    Finset ({x : W // x ≠ b} × {x : W // x ≠ b}) :=
  (Finset.univ.product Finset.univ).filter (fun p =>
    p.1 ≠ p.2 ∧
    if p.2.1 = a then ({p.1.1, b} : Finset W) ∈ H
    else ({p.1.1, p.2.1} : Finset W) ∈ H)

lemma contractedDigraph_loopless {W : Type} [Fintype W] [DecidableEq W]
    (H : Finset (Finset W)) (a b : W) :
    IsLooplessDigraph (contractedDigraph H a b) :=
  fun _ hp => (Finset.mem_filter.mp hp).2.1

lemma mem_contractedDigraph {W : Type} [Fintype W] [DecidableEq W]
    {H : Finset (Finset W)} {a b : W} {p : {x : W // x ≠ b} × {x : W // x ≠ b}} :
    p ∈ contractedDigraph H a b ↔
      p.1 ≠ p.2 ∧ (if p.2.1 = a then ({p.1.1, b} : Finset W) ∈ H
                   else ({p.1.1, p.2.1} : Finset W) ∈ H) := by
  simp [contractedDigraph]

private def toSub {W : Type} [DecidableEq W] {a b : W} (hab : a ≠ b) (x : W) :
    {y : W // y ≠ b} :=
  if h : x ≠ b then ⟨x, h⟩ else ⟨a, hab⟩

private lemma toSub_of_ne {W : Type} [DecidableEq W] {a b : W} (hab : a ≠ b)
    {x : W} (hx : x ≠ b) : toSub hab x = ⟨x, hx⟩ :=
  dif_pos hx

private lemma card_erase_two_ge {α : Type} [DecidableEq α] (s : Finset α) (a b : α) :
    s.card - 2 ≤ ((s.erase a).erase b).card := by
  have h1 : s.card - 1 ≤ (s.erase a).card := by
    by_cases ha : a ∈ s
    · rw [Finset.card_erase_of_mem ha]
    · rw [Finset.erase_eq_of_not_mem ha]; omega
  have h2 : (s.erase a).card - 1 ≤ ((s.erase a).erase b).card := by
    by_cases hb : b ∈ s.erase a
    · rw [Finset.card_erase_of_mem hb]
    · rw [Finset.erase_eq_of_not_mem hb]; omega
  omega

lemma contractedDigraph_robustOutExpander {W : Type} [Fintype W] [DecidableEq W]
    {ε τ : ℝ} (hε0 : 0 < ε) (hτ0 : 0 < τ) (hτ1 : τ < 1) (h2ετ : 2 * ε ≤ τ)
    {H : Finset (Finset W)} {a b : W} (hab : a ≠ b)
    (hRE : IsRobustExpander (5 * ε) (τ / 2) H)
    (hW_tau : (2 : ℝ) ≤ τ * (Fintype.card W : ℝ))
    (hW_eps : (2 : ℝ) ≤ 3 * ε * (Fintype.card W : ℝ)) :
    IsRobustOutExpander (2 * ε) τ (contractedDigraph H a b) := by
  let D := contractedDigraph H a b
  have hcard_sub : Fintype.card {x : W // x ≠ b} + 1 = Fintype.card W := by
    have h1 : Fintype.card {x : W // x ≠ b} = (Finset.univ.erase b).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
    have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨b⟩
    omega
  have hcard_real : (Fintype.card {x : W // x ≠ b} : ℝ) = (Fintype.card W : ℝ) - 1 := by
    have : ((Fintype.card {x : W // x ≠ b} : ℕ) : ℝ) + 1 = (Fintype.card W : ℝ) := by exact_mod_cast hcard_sub
    linarith
  refine ⟨h2ετ, hτ1, ?_⟩
  intro S' hS'1 hS'2
  let S : Finset W := S'.image Subtype.val
  have hS_card : S.card = S'.card := Finset.card_image_of_injective S' Subtype.val_injective
  have hS_lb : (τ / 2) * (Fintype.card W : ℝ) ≤ (S.card : ℝ) := by
    rw [hS_card]; rw [hcard_real] at hS'1; nlinarith only [hS'1, hW_tau, hτ0, hτ1]
  have hS_ub : (S.card : ℝ) ≤ (1 - τ / 2) * (Fintype.card W : ℝ) := by
    rw [hS_card]; rw [hcard_real] at hS'2; nlinarith only [hS'2, hτ0, hτ1]
  have hRN := hRE.2.2 S hS_lb hS_ub
  let Good : Finset W := ((robustNbrs (5 * ε) H S).erase a).erase b
  have hGood_card : (robustNbrs (5 * ε) H S).card ≤ Good.card + 2 := by
    have h := card_erase_two_ge (robustNbrs (5 * ε) H S) a b
    dsimp only [Good]; omega
  have hGood_le : Good.card ≤ (robustOutNbrs (2 * ε) D S').card := by
    refine Finset.card_le_card_of_injOn (toSub hab) ?_ ?_
    · intro x hx
      have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
      have hx' := Finset.mem_erase.mp (Finset.mem_erase.mp hx).2
      have hxa : x ≠ a := hx'.1
      have hxRN : x ∈ robustNbrs (5 * ε) H S := hx'.2
      rw [toSub_of_ne hab hxb]
      simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [robustNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hxRN
      have hdeg_eq : (nbrs H x ∩ S).card ≤ (inNbrs D ⟨x, hxb⟩ ∩ S').card := by
        refine Finset.card_le_card_of_injOn (toSub hab) ?_ ?_
        · intro u hu
          have huN := (Finset.mem_inter.mp hu).1
          rcases Finset.mem_image.mp (Finset.mem_inter.mp hu).2 with ⟨u', hu'S', rfl⟩
          rw [toSub_of_ne hab u'.2]
          refine Finset.mem_inter.mpr ⟨?_, hu'S'⟩
          simp only [inNbrs, D, Finset.mem_filter, Finset.mem_univ, true_and,
            mem_contractedDigraph, hxa, ↓reduceIte]
          simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at huN
          exact ⟨fun h => huN.1 (congrArg Subtype.val h), by simpa [Finset.pair_comm] using huN.2⟩
        · intro u₁ hu₁ u₂ hu₂ heq
          rcases Finset.mem_image.mp (Finset.mem_inter.mp hu₁).2 with ⟨u₁', _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_inter.mp hu₂).2 with ⟨u₂', _, rfl⟩
          rw [toSub_of_ne hab u₁'.2, toSub_of_ne hab u₂'.2] at heq
          exact congrArg Subtype.val heq
      have hdeg_real : ((nbrs H x ∩ S).card : ℝ) ≤ ((inNbrs D ⟨x, hxb⟩ ∩ S').card : ℝ) := by exact_mod_cast hdeg_eq
      rw [hcard_real]; nlinarith only [hxRN, hdeg_real, hε0]
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁b : x₁ ≠ b := (Finset.mem_erase.mp hx₁).1
      have hx₂b : x₂ ≠ b := (Finset.mem_erase.mp hx₂).1
      rw [toSub_of_ne hab hx₁b, toSub_of_ne hab hx₂b] at heq
      exact congrArg Subtype.val heq
  have h1 : ((robustNbrs (5 * ε) H S).card : ℝ) ≤ (Good.card : ℝ) + 2 := by exact_mod_cast hGood_card
  have h2 : (Good.card : ℝ) ≤ ((robustOutNbrs (2 * ε) D S').card : ℝ) := by exact_mod_cast hGood_le
  rw [hS_card] at hRN; rw [hcard_real]; nlinarith only [hRN, h1, h2, hW_eps, hε0]

lemma contractedDigraph_semideg {W : Type} [Fintype W] [DecidableEq W]
    {H : Finset (Finset W)} {a b : W} (hab : a ≠ b)
    {d : ℕ} (hdeg : ∀ w : W, d ≤ (nbrs H w).card) (v : {x : W // x ≠ b}) :
    d - 2 ≤ dOut (contractedDigraph H a b) v ∧ d - 2 ≤ dIn (contractedDigraph H a b) v := by
  let D := contractedDigraph H a b
  constructor
  · have hsub : (((nbrs H v.1).erase a).erase b).card ≤ dOut D v := by
      unfold dOut
      refine Finset.card_le_card_of_injOn (fun u => (v, toSub hab u)) ?_ ?_
      · intro u hu
        dsimp only
        have hub : u ≠ b := (Finset.mem_erase.mp hu).1
        have hu' := Finset.mem_erase.mp (Finset.mem_erase.mp hu).2
        have hua : u ≠ a := hu'.1
        have huN := (Finset.mem_filter.mp hu'.2).2
        rw [toSub_of_ne hab hub]
        refine Finset.mem_filter.mpr ⟨?_, rfl⟩
        simp only [D, mem_contractedDigraph, hua, ↓reduceIte]
        exact ⟨fun h => huN.1 (congrArg Subtype.val h).symm, huN.2⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        dsimp only at heq
        have h1 : u₁ ≠ b := (Finset.mem_erase.mp hu₁).1
        have h2 : u₂ ≠ b := (Finset.mem_erase.mp hu₂).1
        rw [toSub_of_ne hab h1, toSub_of_ne hab h2] at heq
        exact congrArg Subtype.val (Prod.mk.inj heq).2
    have := card_erase_two_ge (nbrs H v.1) a b; have := hdeg v.1; dsimp only [D] at hsub; omega
  · by_cases hva : v.1 = a
    · have hsub : (((nbrs H b).erase a).erase b).card ≤ dIn D v := by
        unfold dIn
        refine Finset.card_le_card_of_injOn (fun u => (toSub hab u, v)) ?_ ?_
        · intro u hu
          dsimp only
          have hub : u ≠ b := (Finset.mem_erase.mp hu).1
          have hu' := Finset.mem_erase.mp (Finset.mem_erase.mp hu).2
          have hua : u ≠ a := hu'.1
          have huN := (Finset.mem_filter.mp hu'.2).2
          rw [toSub_of_ne hab hub]
          refine Finset.mem_filter.mpr ⟨?_, rfl⟩
          simp only [D, mem_contractedDigraph, hva, ↓reduceIte]
          exact ⟨fun h => hua (by rw [← hva]; exact congrArg Subtype.val h),
            by simpa [Finset.pair_comm] using huN.2⟩
        · intro u₁ hu₁ u₂ hu₂ heq
          dsimp only at heq
          have h1 : u₁ ≠ b := (Finset.mem_erase.mp hu₁).1
          have h2 : u₂ ≠ b := (Finset.mem_erase.mp hu₂).1
          rw [toSub_of_ne hab h1, toSub_of_ne hab h2] at heq
          exact congrArg Subtype.val (Prod.mk.inj heq).1
      have := card_erase_two_ge (nbrs H b) a b; have := hdeg b; dsimp only [D] at hsub; omega
    · have hsub : (((nbrs H v.1).erase a).erase b).card ≤ dIn D v := by
        unfold dIn
        refine Finset.card_le_card_of_injOn (fun u => (toSub hab u, v)) ?_ ?_
        · intro u hu
          dsimp only
          have hub : u ≠ b := (Finset.mem_erase.mp hu).1
          have hu' := Finset.mem_erase.mp (Finset.mem_erase.mp hu).2
          have hua : u ≠ a := hu'.1
          have huN := (Finset.mem_filter.mp hu'.2).2
          rw [toSub_of_ne hab hub]
          refine Finset.mem_filter.mpr ⟨?_, rfl⟩
          simp only [D, mem_contractedDigraph, hva, ↓reduceIte]
          exact ⟨fun h => huN.1 (congrArg Subtype.val h), by simpa [Finset.pair_comm] using huN.2⟩
        · intro u₁ hu₁ u₂ hu₂ heq
          dsimp only at heq
          have h1 : u₁ ≠ b := (Finset.mem_erase.mp hu₁).1
          have h2 : u₂ ≠ b := (Finset.mem_erase.mp hu₂).1
          rw [toSub_of_ne hab h1, toSub_of_ne hab h2] at heq
          exact congrArg Subtype.val (Prod.mk.inj heq).1
      have := card_erase_two_ge (nbrs H v.1) a b; have := hdeg v.1; dsimp only [D] at hsub; omega

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven
