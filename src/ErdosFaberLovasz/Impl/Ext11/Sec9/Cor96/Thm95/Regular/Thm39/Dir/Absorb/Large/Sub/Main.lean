import Mathlib
import ErdosFaberLovasz.Specs.Thm39Aux
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39OrientAux
import ErdosFaberLovasz.Specs.Thm39AbsorbLargeAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L32.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L34.Main

/-!
# Regular robust outexpander subdigraph extraction (`RegExpanderSubdigraphStatement`)

Given an `r`-regular robust `(ν, τ)`-outexpander `D` with `r ≥ α n`, `τ ≤ α / 2`,
`δ0 n < r`, and `0 < τ' ≤ τ`, we extract a spanning `ra`-regular subdigraph `A ⊆ D`
with `(δ0 / 2) n ≤ ra ≤ δ0 n` that is a robust `(ν', τ')`-outexpander.

Proof structure:
1. **Lowering `τ` to `τ₁ = min τ' (α / 4)`**: regularity `r ≥ α n` implies `D` is
   already a robust `(ν₁, τ₁)`-outexpander with `ν₁ = min ν (τ₁ * α / 4)`.
2. **Lemma 3.3 (prescribed balanced degree sequence)**: proved via finite augmenting-path
   induction (max-flow min-cut for bipartite degree-constrained subgraphs) and a 3-case
   cut verification on robust outexpanders.
3. **Sparse regular robust outexpander `A_small ⊆ D`**: invoke `Orient.L34.Main.lemma34`
   with `Orient.L32.Main.lemma32` and our local `Lemma33Statement` at
   `ξ = min (δ0 / 4) (3 * ν₁^2 / 64)` to get an `s`-regular robust `(ν', τ₁)`-outexpander
   `A_small ⊆ D` with `s = ⌊ξ n⌋`.
4. **Hall's 1-factor augmentation**: `D \ A_small` is `(r - s)`-regular; by repeated
   1-factor extraction via Hall's Marriage Theorem, choose an `(ra - s)`-regular
   subdigraph `B ⊆ D \ A_small` for `ra = ⌊(3 / 4) * δ0 * n⌋`. Then `A = A_small ∪ B`
   is `ra`-regular, `(δ0 / 2) n ≤ ra ≤ δ0 n`, and inherits robust `(ν', τ')`-outexpansion
   from `A_small`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.Sub

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Aux
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39OrientAux
open ErdosFaberLovasz.Specs.Thm39AbsorbLargeAux

section BasicDigraphHelpers

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma dOut_union_of_disjoint {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    dOut (A ∪ B) v = dOut A v + dOut B v := by
  unfold dOut
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

omit [Fintype V] in
private lemma dIn_union_of_disjoint {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    dIn (A ∪ B) v = dIn A v + dIn B v := by
  unfold dIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

omit [Fintype V] in
private lemma dOut_sdiff_of_subset {A B : Finset (V × V)} (h : A ⊆ B) (v : V) :
    dOut (B \ A) v = dOut B v - dOut A v := by
  have hunion : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset h
  have hdisj : Disjoint A (B \ A) := Finset.disjoint_sdiff
  have heq := dOut_union_of_disjoint hdisj v
  rw [hunion] at heq
  omega

omit [Fintype V] in
private lemma dIn_sdiff_of_subset {A B : Finset (V × V)} (h : A ⊆ B) (v : V) :
    dIn (B \ A) v = dIn B v - dIn A v := by
  have hunion : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset h
  have hdisj : Disjoint A (B \ A) := Finset.disjoint_sdiff
  have heq := dIn_union_of_disjoint hdisj v
  rw [hunion] at heq
  omega

private lemma sum_dOut_eq_card (D : Finset (V × V)) : ∑ v : V, dOut D v = D.card := by
  unfold dOut
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private lemma sum_dIn_eq_card (D : Finset (V × V)) : ∑ v : V, dIn D v = D.card := by
  unfold dIn
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

omit [Fintype V] in
private lemma dOut_insert_of_not_mem {G : Finset (V × V)} {a : V × V} (ha : a ∉ G) (w : V) :
    dOut (insert a G) w = dOut G w + if a.1 = w then 1 else 0 := by
  unfold dOut
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_not_mem]
    simp [ha]
  · simp

omit [Fintype V] in
private lemma dIn_insert_of_not_mem {G : Finset (V × V)} {a : V × V} (ha : a ∉ G) (w : V) :
    dIn (insert a G) w = dIn G w + if a.2 = w then 1 else 0 := by
  unfold dIn
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_not_mem]
    simp [ha]
  · simp

omit [Fintype V] in
private lemma dOut_erase_of_mem {G : Finset (V × V)} {a : V × V} (ha : a ∈ G) (w : V) :
    dOut (G.erase a) w + (if a.1 = w then 1 else 0) = dOut G w := by
  have hins : insert a (G.erase a) = G := Finset.insert_erase ha
  have hnot : a ∉ G.erase a := Finset.not_mem_erase a G
  have h := dOut_insert_of_not_mem hnot w
  rw [hins] at h
  omega

omit [Fintype V] in
private lemma dIn_erase_of_mem {G : Finset (V × V)} {a : V × V} (ha : a ∈ G) (w : V) :
    dIn (G.erase a) w + (if a.2 = w then 1 else 0) = dIn G w := by
  have hins : insert a (G.erase a) = G := Finset.insert_erase ha
  have hnot : a ∉ G.erase a := Finset.not_mem_erase a G
  have h := dIn_insert_of_not_mem hnot w
  rw [hins] at h
  omega

private lemma isRobustOutExpander_mono {ν₁ ν₂ τ₁ τ₂ : ℝ} {D₁ D₂ : Finset (V × V)}
    (hsub : D₁ ⊆ D₂) (hν : ν₁ ≤ ν₂) (hτ : τ₁ ≤ τ₂) (hτ₂ : τ₂ < 1)
    (hexp : IsRobustOutExpander ν₂ τ₁ D₁) :
    IsRobustOutExpander ν₁ τ₂ D₂ := by
  rcases hexp with ⟨hν₂τ₁, _, hS⟩
  refine ⟨le_trans (le_trans hν hν₂τ₁) hτ, hτ₂, fun S hSlo hShi => ?_⟩
  have hN0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hSlo1 : τ₁ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hτ hN0) hSlo
  have hShi1 : (S.card : ℝ) ≤ (1 - τ₁) * (Fintype.card V : ℝ) :=
    le_trans hShi (mul_le_mul_of_nonneg_right (by linarith) hN0)
  have hsub_nbr : robustOutNbrs ν₂ D₁ S ⊆ robustOutNbrs ν₁ D₂ S := by
    intro x hx
    simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hin : inNbrs D₁ x ∩ S ⊆ inNbrs D₂ x ∩ S := by
      intro u hu
      simp only [inNbrs, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨hsub hu.1, hu.2⟩
    have hcard_le : ((inNbrs D₁ x ∩ S).card : ℝ) ≤ ((inNbrs D₂ x ∩ S).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hin
    exact le_trans (mul_le_mul_of_nonneg_right hν hN0) (le_trans hx hcard_le)
  have hcard : ((robustOutNbrs ν₂ D₁ S).card : ℝ) ≤ ((robustOutNbrs ν₁ D₂ S).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_nbr
  have hmul : ν₁ * (Fintype.card V : ℝ) ≤ ν₂ * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right hν hN0
  linarith [hS S hSlo1 hShi1]

private lemma card_inNbrs_eq_dIn (D : Finset (V × V)) (x : V) :
    (inNbrs D x).card = dIn D x := by
  unfold inNbrs dIn
  refine Finset.card_bij (fun u _ => (u, x)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hu ⊢
    exact hu
  · intro u₁ _ u₂ _ h
    exact (Prod.mk.inj h).1
  · intro a ha
    simp only [Finset.mem_filter] at ha
    refine ⟨a.1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← ha.2]; exact ha.1
    · exact Prod.ext rfl ha.2.symm

private lemma sum_inNbrs_inter_eq_sum_dOut (D : Finset (V × V)) (S : Finset V) :
    ∑ x : V, (inNbrs D x ∩ S).card = ∑ u ∈ S, dOut D u := by
  calc ∑ x : V, (inNbrs D x ∩ S).card
      = ∑ x : V, ∑ u ∈ S, if (u, x) ∈ D then 1 else 0 := by
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext u; simp [inNbrs, and_comm]
    _ = ∑ u ∈ S, ∑ x : V, if (u, x) ∈ D then 1 else 0 := Finset.sum_comm
    _ = ∑ u ∈ S, dOut D u := by
          apply Finset.sum_congr rfl; intro u _
          unfold dOut
          rw [← Finset.card_filter]
          refine Finset.card_bij (fun x _ => (u, x)) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hx ⊢
            exact hx
          · intro x₁ _ x₂ _ h
            exact (Prod.mk.inj h).2
          · intro a ha
            simp only [Finset.mem_filter] at ha
            refine ⟨a.2, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← ha.2]; exact ha.1
            · exact Prod.ext ha.2.symm rfl

end BasicDigraphHelpers

section LowerTau

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A regular robust `(ν, τ)`-outexpander `D` of degree `r ≥ α n` (with `τ ≤ α / 2`)
is automatically a robust `(ν₁, τ₁)`-outexpander for any `0 < τ₁ ≤ τ` with
`ν₁ = min ν (τ₁ * α / 4)`. -/
private lemma lower_tau_of_regular {α ν τ τ₁ : ℝ} {r : ℕ} {D : Finset (V × V)}
    (hα_pos : 0 < α) (hα_lt : α < 1)
    (hν_pos : 0 < ν) (hν_le : ν ≤ τ) (hτ_le : τ ≤ α / 2)
    (hτ₁_pos : 0 < τ₁) (hτ₁_le : τ₁ ≤ τ)
    (hr_ge : α * (Fintype.card V : ℝ) ≤ (r : ℝ))
    (hreg : IsDigraphRegular D r)
    (hexp : IsRobustOutExpander ν τ D) :
    IsRobustOutExpander (min ν (τ₁ * α / 4)) τ₁ D := by
  set ν₁ : ℝ := min ν (τ₁ * α / 4)
  set N : ℝ := (Fintype.card V : ℝ)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hν₁_le_ν : ν₁ ≤ ν := min_le_left _ _
  have hν₁_le_prod : ν₁ ≤ τ₁ * α / 4 := min_le_right _ _
  have hν₁_le_τ₁ : ν₁ ≤ τ₁ := by
    have : τ₁ * α / 4 ≤ τ₁ := by nlinarith
    exact le_trans hν₁_le_prod this
  have hν₁_le_α4 : ν₁ ≤ α / 4 := by
    have hτ₁_lt1 : τ₁ < 1 := by linarith
    have : τ₁ * α / 4 ≤ α / 4 := by nlinarith
    exact le_trans hν₁_le_prod this
  have hτ₁_lt1 : τ₁ < 1 := by linarith
  refine ⟨hν₁_le_τ₁, hτ₁_lt1, fun S hSlo hShi => ?_⟩
  by_cases hmid : τ * N ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ (1 - τ) * N
  · have hmono := isRobustOutExpander_mono (Finset.Subset.refl D) hν₁_le_ν le_rfl
      (by linarith : τ < 1) hexp
    exact hmono.2.2 S hmid.1 hmid.2
  · by_cases hsmall : (S.card : ℝ) < τ * N
    · -- Double count arcs out of `S`:
      -- `r * |S| = ∑_x |inNbrs D x ∩ S| ≤ |RN| * |S| + N * (ν₁ * N)`.
      have hsum_eq : ∑ x : V, (inNbrs D x ∩ S).card = S.card * r := by
        rw [sum_inNbrs_inter_eq_sum_dOut]
        have : ∀ u ∈ S, dOut D u = r := fun u _ => (hreg u).1
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
      have hsum_ge : α * N * (S.card : ℝ) ≤ ∑ x : V, ((inNbrs D x ∩ S).card : ℝ) := by
        have hcast : (∑ x : V, ((inNbrs D x ∩ S).card : ℝ)) = (S.card : ℝ) * (r : ℝ) := by
          exact_mod_cast hsum_eq
        rw [hcast]
        nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
      set RN := robustOutNbrs ν₁ D S
      have hsplit : ∑ x : V, ((inNbrs D x ∩ S).card : ℝ) =
          (∑ x ∈ RN, ((inNbrs D x ∩ S).card : ℝ)) +
          (∑ x ∈ RNᶜ, ((inNbrs D x ∩ S).card : ℝ)) :=
        (Finset.sum_add_sum_compl RN _).symm
      have hpart1 : ∑ x ∈ RN, ((inNbrs D x ∩ S).card : ℝ) ≤ (RN.card : ℝ) * (S.card : ℝ) := by
        calc ∑ x ∈ RN, ((inNbrs D x ∩ S).card : ℝ)
            ≤ ∑ _x ∈ RN, (S.card : ℝ) := by
              apply Finset.sum_le_sum; intro x _
              exact_mod_cast Finset.card_le_card Finset.inter_subset_right
          _ = (RN.card : ℝ) * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hpart2 : ∑ x ∈ RNᶜ, ((inNbrs D x ∩ S).card : ℝ) ≤ N * (ν₁ * N) := by
        calc ∑ x ∈ RNᶜ, ((inNbrs D x ∩ S).card : ℝ)
            ≤ ∑ _x ∈ RNᶜ, (ν₁ * N) := by
              apply Finset.sum_le_sum; intro x hx
              simp only [RN, Finset.mem_compl, robustOutNbrs, Finset.mem_filter,
                Finset.mem_univ, true_and, not_le] at hx
              exact le_of_lt hx
          _ = (RNᶜ.card : ℝ) * (ν₁ * N) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ N * (ν₁ * N) := by
              have hle : (RNᶜ.card : ℝ) ≤ N := by
                dsimp [N]; exact_mod_cast (Finset.card_le_univ RNᶜ)
              have hν₁0 : 0 ≤ ν₁ * N := by
                have : 0 ≤ ν₁ := le_min hν_pos.le (by positivity)
                exact mul_nonneg this hN0
              exact mul_le_mul_of_nonneg_right hle hν₁0
      have hcomb : α * N * (S.card : ℝ) ≤ (RN.card : ℝ) * (S.card : ℝ) + ν₁ * N * N := by
        linarith
      change (S.card : ℝ) + ν₁ * N ≤ (RN.card : ℝ)
      by_cases hS0 : (S.card : ℝ) = 0
      · have hN_eq : N = 0 := by
          have : τ₁ * N ≤ 0 := by linarith
          nlinarith only [hτ₁_pos, hN0, this]
        have hRN0 : (0 : ℝ) ≤ (RN.card : ℝ) := Nat.cast_nonneg _
        rw [hS0, hN_eq]; linarith
      · have hSpos : 0 < (S.card : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hS0)
        have hν₁N : ν₁ * N * N ≤ (α / 4) * N * (S.card : ℝ) := by
          have h1 : ν₁ * N ≤ (α / 4) * (τ₁ * N) := by
            calc ν₁ * N ≤ ((α / 4) * τ₁) * N :=
                  mul_le_mul_of_nonneg_right (by linarith only [hν₁_le_prod]) hN0
              _ = (α / 4) * (τ₁ * N) := by ring
          have h2 : (α / 4) * (τ₁ * N) ≤ (α / 4) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_left hSlo (by linarith only [hα_pos])
          have h3 : ν₁ * N ≤ (α / 4) * (S.card : ℝ) := le_trans h1 h2
          calc ν₁ * N * N = (ν₁ * N) * N := rfl
            _ ≤ ((α / 4) * (S.card : ℝ)) * N := mul_le_mul_of_nonneg_right h3 hN0
            _ = (α / 4) * N * (S.card : ℝ) := by ring
        have hRN_mul : (3 * α / 4) * N * (S.card : ℝ) ≤ (RN.card : ℝ) * (S.card : ℝ) := by
          linarith only [hcomb, hν₁N]
        have hRN_ge : (3 * α / 4) * N ≤ (RN.card : ℝ) :=
          le_of_mul_le_mul_right hRN_mul hSpos
        have hstep : τ * N + ν₁ * N ≤ (3 * α / 4) * N := by
          have : τ + ν₁ ≤ 3 * α / 4 := by linarith only [hτ_le, hν₁_le_α4]
          calc τ * N + ν₁ * N = (τ + ν₁) * N := by ring
            _ ≤ (3 * α / 4) * N := mul_le_mul_of_nonneg_right this hN0
        linarith only [hsmall, hstep, hRN_ge]
    · -- Large case: `(1 - τ) * N < |S| ≤ (1 - τ₁) * N`.
      -- Every vertex `x` has `≥ r - (N - |S|) ≥ α N - τ N ≥ (α / 2) N ≥ ν₁ N` in-neighbours in `S`.
      have hlarge : (1 - τ) * N < (S.card : ℝ) := by
        push_neg at hmid
        exact hmid (not_lt.mp hsmall)
      have hall : robustOutNbrs ν₁ D S = Finset.univ := by
        ext x
        simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hsub_union : inNbrs D x ⊆ (inNbrs D x ∩ S) ∪ Sᶜ := by
          intro u hu
          by_cases huS : u ∈ S
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huS⟩)
          · exact Finset.mem_union_right _ (Finset.mem_compl.mpr huS)
        have hcard_le : (inNbrs D x).card ≤ (inNbrs D x ∩ S).card + Sᶜ.card :=
          le_trans (Finset.card_le_card hsub_union) (Finset.card_union_le _ _)
        have hin_eq : (inNbrs D x).card = r := by rw [card_inNbrs_eq_dIn, (hreg x).2]
        have hcompl : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
        have hcast1 : (r : ℝ) ≤ ((inNbrs D x ∩ S).card : ℝ) + (Sᶜ.card : ℝ) := by
          rw [← hin_eq]; exact_mod_cast hcard_le
        have hcast2 : (S.card : ℝ) + (Sᶜ.card : ℝ) = N := by dsimp [N]; exact_mod_cast hcompl
        nlinarith
      rw [hall, Finset.card_univ]
      change (S.card : ℝ) + ν₁ * N ≤ N
      nlinarith

end LowerTau

section LocalLemma33

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `ReachL D G s k u`: left vertex `u` is reachable from `s` in `k` alternating steps
`inl → (D \ G) → inr → G → inl`. -/
private def ReachL (D G : Finset (V × V)) (s : V) : ℕ → V → Prop
  | 0, u => u = s
  | k + 1, u => ∃ u' v : V, ReachL D G s k u' ∧ (u', v) ∈ D \ G ∧ (u, v) ∈ G

/-- `ReachR D G s k v`: right vertex `v` is reachable from `s` in `k` alternating steps
plus one forward edge in `D \ G`. -/
private def ReachR (D G : Finset (V × V)) (s : V) (k : ℕ) (v : V) : Prop :=
  ∃ u : V, ReachL D G s k u ∧ (u, v) ∈ D \ G

omit [Fintype V] in
private lemma reachL_swap {D G : Finset (V × V)} {s u v t : V} {m : ℕ}
    (hno : ∀ i ≤ m, ¬ ReachR D G s i t)
    (hut : (u, t) ∈ D \ G)
    {j : ℕ} (hj : j ≤ m) {w : V} (h : ReachL D G s j w) :
    ReachL D (insert (u, t) (G.erase (u, v))) s j w := by
  induction j generalizing w with
  | zero => exact h
  | succ i ih =>
    rcases h with ⟨w', y, hw', hfwd, hback⟩
    refine ⟨w', y, ih (by omega) hw', ?_, ?_⟩
    · simp only [Finset.mem_sdiff] at hfwd ⊢
      refine ⟨hfwd.1, ?_⟩
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_erase] at hmem
      rcases hmem with heq | ⟨_, hG⟩
      · have hy : y = t := (Prod.mk.inj heq).2
        subst hy
        exact hno i (by omega) ⟨w', hw', Finset.mem_sdiff.mpr hfwd⟩
      · exact hfwd.2 hG
    · simp only [Finset.mem_insert, Finset.mem_erase]
      right
      refine ⟨?_, hback⟩
      intro heq
      have hw : w = u := (Prod.mk.inj heq).1
      subst hw
      exact hno (i + 1) (by omega) ⟨w, ⟨w', y, hw', hfwd, hback⟩, hut⟩

omit [Fintype V] in
private lemma augment_of_reachR (D : Finset (V × V)) (nplus nminus : V → ℕ) :
    ∀ k : ℕ, ∀ (G : Finset (V × V)),
      G ⊆ D → (∀ v, dOut G v ≤ nplus v) → (∀ v, dIn G v ≤ nminus v) →
      ∀ s : V, dOut G s < nplus s →
      ∀ t : V, ReachR D G s k t → dIn G t < nminus t →
      ∃ G' : Finset (V × V), G' ⊆ D ∧ (∀ v, dOut G' v ≤ nplus v) ∧
        (∀ v, dIn G' v ≤ nminus v) ∧ G'.card = G.card + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G hsub hout hin s hs t ht_reach ht_lt
    cases k with
    | zero =>
      rcases ht_reach with ⟨u, hu, hfwd⟩
      change u = s at hu
      subst hu
      simp only [Finset.mem_sdiff] at hfwd
      refine ⟨insert (u, t) G, Finset.insert_subset hfwd.1 hsub, ?_, ?_, ?_⟩
      · intro w
        rw [dOut_insert_of_not_mem hfwd.2 w]
        simp only
        split_ifs with h
        · subst h; omega
        · exact hout w
      · intro w
        rw [dIn_insert_of_not_mem hfwd.2 w]
        simp only
        split_ifs with h
        · subst h; omega
        · exact hin w
      · exact Finset.card_insert_of_not_mem hfwd.2
    | succ m =>
      by_cases hearlier : ∃ i ≤ m, ReachR D G s i t
      · rcases hearlier with ⟨i, hi, hri⟩
        exact ih i (by omega) G hsub hout hin s hs t hri ht_lt
      · push_neg at hearlier
        rcases ht_reach with ⟨u, hu_reach, hut⟩
        rcases hu_reach with ⟨u', v, hu'_reach, hu'v, huv⟩
        have hvt : v ≠ t := by
          intro heq
          subst heq
          exact hearlier m le_rfl ⟨u', hu'_reach, hu'v⟩
        have hut_D : (u, t) ∈ D := (Finset.mem_sdiff.mp hut).1
        have hut_notG : (u, t) ∉ G := (Finset.mem_sdiff.mp hut).2
        set G₁ : Finset (V × V) := insert (u, t) (G.erase (u, v))
        have hut_not_erase : (u, t) ∉ G.erase (u, v) :=
          fun h => hut_notG (Finset.mem_of_mem_erase h)
        have hG₁_sub : G₁ ⊆ D :=
          Finset.insert_subset hut_D (Finset.Subset.trans (Finset.erase_subset _ _) hsub)
        have hG₁_card : G₁.card = G.card := by
          rw [Finset.card_insert_of_not_mem hut_not_erase, Finset.card_erase_of_mem huv]
          have hpos : 0 < G.card := Finset.card_pos.mpr ⟨(u, v), huv⟩
          omega
        have hG₁_out : ∀ w, dOut G₁ w = dOut G w := by
          intro w
          rw [dOut_insert_of_not_mem hut_not_erase w]
          have her := dOut_erase_of_mem huv w
          simp only at her ⊢
          omega
        have hG₁_in : ∀ w, dIn G₁ w ≤ nminus w := by
          intro w
          rw [dIn_insert_of_not_mem hut_not_erase w]
          have her := dIn_erase_of_mem huv w
          simp only at her ⊢
          by_cases hwt : t = w
          · subst hwt
            have hne : v ≠ t := hvt
            simp only [if_true, if_neg hne] at her ⊢
            omega
          · have hne : t ≠ w := hwt
            simp only [if_neg hne] at her ⊢
            have := hin w
            omega
        have hG₁_in_v : dIn G₁ v < nminus v := by
          rw [dIn_insert_of_not_mem hut_not_erase v]
          have her := dIn_erase_of_mem huv v
          simp only [if_true, if_neg (Ne.symm hvt)] at her ⊢
          have := hin v
          omega
        have hu'v_G₁ : (u', v) ∈ D \ G₁ := by
          simp only [Finset.mem_sdiff] at hu'v ⊢
          refine ⟨hu'v.1, ?_⟩
          intro hmem
          simp only [G₁, Finset.mem_insert, Finset.mem_erase] at hmem
          rcases hmem with heq | ⟨_, hG⟩
          · exact hvt (Prod.mk.inj heq).2
          · exact hu'v.2 hG
        have hreach_v : ReachR D G₁ s m v :=
          ⟨u', reachL_swap hearlier hut le_rfl hu'_reach, hu'v_G₁⟩
        have hG₁_out_le : ∀ w, dOut G₁ w ≤ nplus w := fun w => by rw [hG₁_out]; exact hout w
        have hG₁_out_s : dOut G₁ s < nplus s := by rw [hG₁_out]; exact hs
        obtain ⟨G', hG'_sub, hG'_out, hG'_in, hG'_card⟩ :=
          ih m (by omega) G₁ hG₁_sub hG₁_out_le hG₁_in s hG₁_out_s v hreach_v hG₁_in_v
        exact ⟨G', hG'_sub, hG'_out, hG'_in, by omega⟩

/-- Finite bipartite degree-constrained subgraph theorem (max-flow min-cut). -/
private theorem exists_subdigraph_with_degrees
    (D : Finset (V × V)) (nplus nminus : V → ℕ)
    (hsum : ∑ v : V, nplus v = ∑ v : V, nminus v)
    (hcut : ∀ X Y : Finset V,
      ∑ u ∈ X, nplus u ≤
        (D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card + ∑ v ∈ Yᶜ, nminus v) :
    ∃ G : Finset (V × V), G ⊆ D ∧
      (∀ v, dOut G v = nplus v) ∧ (∀ v, dIn G v = nminus v) := by
  classical
  let Feas : Finset (Finset (V × V)) :=
    D.powerset.filter (fun G => (∀ v, dOut G v ≤ nplus v) ∧ (∀ v, dIn G v ≤ nminus v))
  have hempty : ∅ ∈ Feas := by
    simp only [Feas, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
    exact ⟨fun v => by simp [dOut], fun v => by simp [dIn]⟩
  obtain ⟨G, hG_mem, hG_max⟩ := Finset.exists_max_image Feas Finset.card ⟨∅, hempty⟩
  simp only [Feas, Finset.mem_filter, Finset.mem_powerset] at hG_mem
  rcases hG_mem with ⟨hG_sub, hG_out, hG_in⟩
  have hcard_le : G.card ≤ ∑ v : V, nplus v := by
    rw [← sum_dOut_eq_card G]
    exact Finset.sum_le_sum (fun v _ => hG_out v)
  by_cases hcard_eq : G.card = ∑ v : V, nplus v
  · refine ⟨G, hG_sub, ?_, ?_⟩
    · have hsum_out : ∑ v : V, dOut G v = ∑ v : V, nplus v := by
        rw [sum_dOut_eq_card, hcard_eq]
      intro v
      exact (Finset.sum_eq_sum_iff_of_le (fun w _ => hG_out w)).mp hsum_out v (Finset.mem_univ v)
    · have hsum_in : ∑ v : V, dIn G v = ∑ v : V, nminus v := by
        rw [sum_dIn_eq_card, hcard_eq, hsum]
      intro v
      exact (Finset.sum_eq_sum_iff_of_le (fun w _ => hG_in w)).mp hsum_in v (Finset.mem_univ v)
  · exfalso
    have hlt_sum : ∑ v : V, dOut G v < ∑ v : V, nplus v := by
      rw [sum_dOut_eq_card]; omega
    have hex_s : ∃ s : V, dOut G s < nplus s := by
      by_contra h
      push_neg at h
      have hge : ∑ v : V, nplus v ≤ ∑ v : V, dOut G v := Finset.sum_le_sum (fun v _ => h v)
      omega
    rcases hex_s with ⟨s, hs⟩
    have hall_tight : ∀ k t, ReachR D G s k t → dIn G t = nminus t := by
      intro k t hrt
      by_contra hne
      have hlt : dIn G t < nminus t := lt_of_le_of_ne (hG_in t) hne
      obtain ⟨G', hG'_sub, hG'_out, hG'_in, hG'_card⟩ :=
        augment_of_reachR D nplus nminus k G hG_sub hG_out hG_in s hs t hrt hlt
      have hG'_mem : G' ∈ Feas := by
        simp only [Feas, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hG'_sub, hG'_out, hG'_in⟩
      have := hG_max G' hG'_mem
      omega
    let X : Finset V := Finset.univ.filter (fun u => ∃ k, ReachL D G s k u)
    let W : Finset V := Finset.univ.filter (fun v => ∃ k, ReachR D G s k v)
    let Y : Finset V := Wᶜ
    have hsX : s ∈ X := by
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨0, rfl⟩
    -- Every arc in `D` from `X` to `Y` must belong to `G`.
    have hXY_eq : D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y) =
        G.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y) := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨haD, haX, haY⟩
        refine ⟨?_, haX, haY⟩
        by_contra haG
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at haX
        rcases haX with ⟨k, hk⟩
        have hW : a.2 ∈ W := by
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨k, a.1, hk, Finset.mem_sdiff.mpr ⟨haD, haG⟩⟩
        simp only [Y, Finset.mem_compl] at haY
        exact haY hW
      · rintro ⟨haG, haX, haY⟩
        exact ⟨hG_sub haG, haX, haY⟩
    -- Every arc in `G` ending in `W` must start in `X`.
    have hXW_eq : G.filter (fun a => a.1 ∈ X ∧ a.2 ∈ W) = G.filter (fun a => a.2 ∈ W) := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨haG, _, haW⟩; exact ⟨haG, haW⟩
      · rintro ⟨haG, haW⟩
        refine ⟨haG, ?_, haW⟩
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at haW
        rcases haW with ⟨k, u', hu', hfwd⟩
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨k + 1, u', a.2, hu', hfwd, haG⟩
    -- Partition `G.filter (a.1 ∈ X)` by `a.2 ∈ Y` vs `a.2 ∈ W`.
    have hpart : (G.filter (fun a => a.1 ∈ X)).card =
        (G.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card +
        (G.filter (fun a => a.1 ∈ X ∧ a.2 ∈ W)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext a
        simp only [Finset.mem_filter, Finset.mem_union, Y, Finset.mem_compl]
        tauto
      · rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [Finset.mem_filter, Y, Finset.mem_compl] at ha1 ha2
        exact ha1.2.2 ha2.2.2
    have hsumX_out : ∑ u ∈ X, dOut G u = (G.filter (fun a => a.1 ∈ X)).card := by
      unfold dOut
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a.1 ∈ X <;> simp [h]
    have hsumW_in : ∑ v ∈ W, dIn G v = (G.filter (fun a => a.2 ∈ W)).card := by
      unfold dIn
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a.2 ∈ W <;> simp [h]
    have hsumW_eq : ∑ v ∈ Yᶜ, nminus v = ∑ v ∈ W, dIn G v := by
      have hYc : Yᶜ = W := compl_compl W
      rw [hYc]
      apply Finset.sum_congr rfl
      intro v hv
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨k, hrt⟩
      exact (hall_tight k v hrt).symm
    have hstrict : ∑ u ∈ X, dOut G u < ∑ u ∈ X, nplus u :=
      Finset.sum_lt_sum (fun u _ => hG_out u) ⟨s, hsX, hs⟩
    have hcut_XY := hcut X Y
    rw [hXY_eq, hsumW_eq, hsumW_in, ← hXW_eq, ← hpart, ← hsumX_out] at hcut_XY
    omega

/-- Local proof of `Lemma33Statement` via `exists_subdigraph_with_degrees` and a 3-case
cut verification. -/
private theorem local_lemma33 : Lemma33Statement := by
  intro α τ ν ε ξ hα_pos hα_lt hτ_pos hτ_lt hν_pos hν_le h2τ hε_pos hε_le h8ε hξ_pos hξ_le
  refine ⟨3, le_rfl, ?_⟩
  intro n hn V _ _ hcardV D _ hexp hdeg nplus nminus hnp hnm hsum
  apply exists_subdigraph_with_degrees D nplus nminus hsum
  intro X Y
  set W : Finset V := Yᶜ
  set N : ℝ := (n : ℝ)
  have hN_pos : 0 < N := by
    have : (0 : ℕ) < n := by omega
    dsimp [N]; exact_mod_cast this
  have hN_eq : (Fintype.card V : ℝ) = N := by dsimp [N]; exact_mod_cast hcardV
  have hν_lt1 : ν < 1 := lt_of_le_of_lt hν_le hτ_lt
  have hε_lt_fifth : ε ≤ 1 / 5 := by linarith
  have hξ_small : (1 + ε) * ξ ≤ α / 4 := by
    have hν2_le : ν ^ 2 ≤ (α / 2) ^ 2 := by
      have : ν ≤ α / 2 := by linarith
      nlinarith
    have hα2 : α ^ 2 ≤ α := by nlinarith
    nlinarith
  -- Cast the desired inequality to `ℝ`.
  suffices hreal :
      (∑ u ∈ X, (nplus u : ℝ)) ≤
        ((D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card : ℝ) + (∑ v ∈ W, (nminus v : ℝ)) by
    exact_mod_cast hreal
  have hX_upper : ∑ u ∈ X, (nplus u : ℝ) ≤ (1 + ε) * (ξ * N) * (X.card : ℝ) := by
    calc ∑ u ∈ X, (nplus u : ℝ)
        ≤ ∑ _u ∈ X, (1 + ε) * (ξ * N) := Finset.sum_le_sum (fun u _ => (hnp u).2)
      _ = (X.card : ℝ) * ((1 + ε) * (ξ * N)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (1 + ε) * (ξ * N) * (X.card : ℝ) := by ring
  have hW_lower : (1 - ε) * (ξ * N) * (W.card : ℝ) ≤ ∑ v ∈ W, (nminus v : ℝ) := by
    calc (1 - ε) * (ξ * N) * (W.card : ℝ)
        = (W.card : ℝ) * ((1 - ε) * (ξ * N)) := by ring
      _ = ∑ _v ∈ W, (1 - ε) * (ξ * N) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ W, (nminus v : ℝ) := Finset.sum_le_sum (fun v _ => (hnm v).1)
  have hcard_nonneg : (0 : ℝ) ≤ ((D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card : ℝ) :=
    Nat.cast_nonneg _
  have hW_nonneg : (0 : ℝ) ≤ ∑ v ∈ W, (nminus v : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  -- Helper lower bound: `e_D(X, Y) ≥ |X| * (α N - |W|)`.
  have hXY_ge_X : (X.card : ℝ) * (α * N - (W.card : ℝ)) ≤
      ((D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card : ℝ) := by
    have hsum_eq : (D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card =
        ∑ u ∈ X, (D.filter (fun a => a.1 = u ∧ a.2 ∈ Y)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h1 : a.1 ∈ X <;> by_cases h2 : a.2 ∈ Y <;> simp [h1, h2]
    have hcast : ((D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card : ℝ) =
        ∑ u ∈ X, ((D.filter (fun a => a.1 = u ∧ a.2 ∈ Y)).card : ℝ) := by
      exact_mod_cast hsum_eq
    rw [hcast]
    calc (X.card : ℝ) * (α * N - (W.card : ℝ))
        = ∑ _u ∈ X, (α * N - (W.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ X, ((D.filter (fun a => a.1 = u ∧ a.2 ∈ Y)).card : ℝ) := by
          apply Finset.sum_le_sum
          intro u _
          have hpart : dOut D u =
              (D.filter (fun a => a.1 = u ∧ a.2 ∈ Y)).card +
              (D.filter (fun a => a.1 = u ∧ a.2 ∈ W)).card := by
            unfold dOut
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_union, W, Finset.mem_compl]
              tauto
            · rw [Finset.disjoint_left]
              intro a h1 h2
              simp only [Finset.mem_filter, W, Finset.mem_compl] at h1 h2
              exact h2.2.2 h1.2.2
          have hW_bound : (D.filter (fun a => a.1 = u ∧ a.2 ∈ W)).card ≤ W.card := by
            have hinj : Set.InjOn Prod.snd
                (D.filter (fun a => a.1 = u ∧ a.2 ∈ W) : Set (V × V)) := by
              intro a ha b hb hab
              simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
              exact Prod.ext (ha.2.1.trans hb.2.1.symm) hab
            calc (D.filter (fun a => a.1 = u ∧ a.2 ∈ W)).card
                = ((D.filter (fun a => a.1 = u ∧ a.2 ∈ W)).image Prod.snd).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ W.card := by
                  apply Finset.card_le_card
                  intro v hv
                  simp only [Finset.mem_image, Finset.mem_filter] at hv
                  rcases hv with ⟨a, ⟨_, _, haW⟩, rfl⟩
                  exact haW
          have hcast_part : (dOut D u : ℝ) =
              ((D.filter (fun a => a.1 = u ∧ a.2 ∈ Y)).card : ℝ) +
              ((D.filter (fun a => a.1 = u ∧ a.2 ∈ W)).card : ℝ) := by exact_mod_cast hpart
          have hcast_W : ((D.filter (fun a => a.1 = u ∧ a.2 ∈ W)).card : ℝ) ≤ (W.card : ℝ) := by
            exact_mod_cast hW_bound
          linarith [(hdeg u).1]
  -- Case split on `|X|`.
  by_cases hX_small : (X.card : ℝ) < τ * N
  · by_cases hW_small : (W.card : ℝ) ≤ (3 * α / 4) * N
    · have hNX : 0 ≤ N * (X.card : ℝ) := mul_nonneg hN_pos.le (Nat.cast_nonneg _)
      have h1 : (α / 4) * N * (X.card : ℝ) ≤ (X.card : ℝ) * (α * N - (W.card : ℝ)) := by
        nlinarith only [hW_small, Nat.cast_nonneg (α := ℝ) X.card]
      have h2 : (1 + ε) * (ξ * N) * (X.card : ℝ) ≤ (α / 4) * N * (X.card : ℝ) := by
        calc (1 + ε) * (ξ * N) * (X.card : ℝ) = ((1 + ε) * ξ) * (N * (X.card : ℝ)) := by ring
          _ ≤ (α / 4) * (N * (X.card : ℝ)) := mul_le_mul_of_nonneg_right hξ_small hNX
          _ = (α / 4) * N * (X.card : ℝ) := by ring
      linarith only [hX_upper, hXY_ge_X, hW_nonneg, h1, h2]
    · push_neg at hW_small
      have h1 : (1 + ε) * (X.card : ℝ) ≤ (1 - ε) * (W.card : ℝ) := by
        have hX_le : (X.card : ℝ) ≤ (α / 2) * N := by nlinarith only [hX_small, h2τ, hN_pos]
        nlinarith only [hX_le, hW_small, hε_pos, hε_lt_fifth, hα_pos, hN_pos]
      have h2 : (1 + ε) * (ξ * N) * (X.card : ℝ) ≤ (1 - ε) * (ξ * N) * (W.card : ℝ) := by
        have hξN : 0 ≤ ξ * N := mul_nonneg hξ_pos.le hN_pos.le
        calc (1 + ε) * (ξ * N) * (X.card : ℝ) = (ξ * N) * ((1 + ε) * (X.card : ℝ)) := by ring
          _ ≤ (ξ * N) * ((1 - ε) * (W.card : ℝ)) := mul_le_mul_of_nonneg_left h1 hξN
          _ = (1 - ε) * (ξ * N) * (W.card : ℝ) := by ring
      linarith only [hX_upper, hW_lower, hcard_nonneg, h2]
  · push_neg at hX_small
    by_cases hX_large : (1 - τ) * N < (X.card : ℝ)
    · -- Flip via `∑ nplus = ∑ nminus`: enough to show `∑_{v ∈ Y} nminus v ≤ e_D(X, Y)`.
      have hflip : (∑ u ∈ X, (nplus u : ℝ)) - (∑ v ∈ W, (nminus v : ℝ)) =
          (∑ v ∈ Y, (nminus v : ℝ)) - (∑ u ∈ Xᶜ, (nplus u : ℝ)) := by
        have h1 : (∑ u ∈ X, (nplus u : ℝ)) + (∑ u ∈ Xᶜ, (nplus u : ℝ)) =
            ∑ u : V, (nplus u : ℝ) := Finset.sum_add_sum_compl X _
        have h2 : (∑ v ∈ Y, (nminus v : ℝ)) + (∑ v ∈ W, (nminus v : ℝ)) =
            ∑ v : V, (nminus v : ℝ) := Finset.sum_add_sum_compl Y _
        have h3 : (∑ u : V, (nplus u : ℝ)) = ∑ v : V, (nminus v : ℝ) := by exact_mod_cast hsum
        linarith only [h1, h2, h3]
      have hXc_card : (Xᶜ.card : ℝ) < τ * N := by
        have hcompl : X.card + Xᶜ.card = n := by rw [Finset.card_add_card_compl, hcardV]
        have hcast : (X.card : ℝ) + (Xᶜ.card : ℝ) = N := by dsimp [N]; exact_mod_cast hcompl
        linarith only [hcast, hX_large]
      have hXY_ge_Y : (Y.card : ℝ) * (α * N - (Xᶜ.card : ℝ)) ≤
          ((D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card : ℝ) := by
        have hsum_eq : (D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card =
            ∑ v ∈ Y, (D.filter (fun a => a.1 ∈ X ∧ a.2 = v)).card := by
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          by_cases h1 : a.1 ∈ X <;> by_cases h2 : a.2 ∈ Y <;> simp [h1, h2]
        have hcast : ((D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card : ℝ) =
            ∑ v ∈ Y, ((D.filter (fun a => a.1 ∈ X ∧ a.2 = v)).card : ℝ) := by
          exact_mod_cast hsum_eq
        rw [hcast]
        calc (Y.card : ℝ) * (α * N - (Xᶜ.card : ℝ))
            = ∑ _v ∈ Y, (α * N - (Xᶜ.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ Y, ((D.filter (fun a => a.1 ∈ X ∧ a.2 = v)).card : ℝ) := by
              apply Finset.sum_le_sum
              intro v _
              have hpart : dIn D v =
                  (D.filter (fun a => a.1 ∈ X ∧ a.2 = v)).card +
                  (D.filter (fun a => a.1 ∈ Xᶜ ∧ a.2 = v)).card := by
                unfold dIn
                rw [← Finset.card_union_of_disjoint]
                · congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_compl]
                  tauto
                · rw [Finset.disjoint_left]
                  intro a h1 h2
                  simp only [Finset.mem_filter, Finset.mem_compl] at h1 h2
                  exact h2.2.1 h1.2.1
              have hXc_bound : (D.filter (fun a => a.1 ∈ Xᶜ ∧ a.2 = v)).card ≤ Xᶜ.card := by
                have hinj : Set.InjOn Prod.fst
                    (D.filter (fun a => a.1 ∈ Xᶜ ∧ a.2 = v) : Set (V × V)) := by
                  intro a ha b hb hab
                  simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
                  exact Prod.ext hab (ha.2.2.trans hb.2.2.symm)
                calc (D.filter (fun a => a.1 ∈ Xᶜ ∧ a.2 = v)).card
                    = ((D.filter (fun a => a.1 ∈ Xᶜ ∧ a.2 = v)).image Prod.fst).card :=
                      (Finset.card_image_of_injOn hinj).symm
                  _ ≤ Xᶜ.card := by
                      apply Finset.card_le_card
                      intro u hu
                      simp only [Finset.mem_image, Finset.mem_filter] at hu
                      rcases hu with ⟨a, ⟨_, haXc, _⟩, rfl⟩
                      exact haXc
              have hcast_part : (dIn D v : ℝ) =
                  ((D.filter (fun a => a.1 ∈ X ∧ a.2 = v)).card : ℝ) +
                  ((D.filter (fun a => a.1 ∈ Xᶜ ∧ a.2 = v)).card : ℝ) := by exact_mod_cast hpart
              have hcast_Xc : ((D.filter (fun a => a.1 ∈ Xᶜ ∧ a.2 = v)).card : ℝ) ≤
                  (Xᶜ.card : ℝ) := by exact_mod_cast hXc_bound
              linarith [(hdeg v).2]
      have hY_upper : ∑ v ∈ Y, (nminus v : ℝ) ≤ (1 + ε) * (ξ * N) * (Y.card : ℝ) := by
        calc ∑ v ∈ Y, (nminus v : ℝ)
            ≤ ∑ _v ∈ Y, (1 + ε) * (ξ * N) := Finset.sum_le_sum (fun v _ => (hnm v).2)
          _ = (Y.card : ℝ) * ((1 + ε) * (ξ * N)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (1 + ε) * (ξ * N) * (Y.card : ℝ) := by ring
      have hXc_nonneg : (0 : ℝ) ≤ ∑ u ∈ Xᶜ, (nplus u : ℝ) :=
        Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      have hNY : 0 ≤ N * (Y.card : ℝ) := mul_nonneg hN_pos.le (Nat.cast_nonneg _)
      have hXc_le : (Xᶜ.card : ℝ) ≤ (α / 2) * N := by nlinarith only [hXc_card, h2τ, hN_pos]
      have h1 : (α / 2) * N * (Y.card : ℝ) ≤ (Y.card : ℝ) * (α * N - (Xᶜ.card : ℝ)) := by
        nlinarith only [hXc_le, Nat.cast_nonneg (α := ℝ) Y.card]
      have h2 : (1 + ε) * (ξ * N) * (Y.card : ℝ) ≤ (α / 2) * N * (Y.card : ℝ) := by
        calc (1 + ε) * (ξ * N) * (Y.card : ℝ) = ((1 + ε) * ξ) * (N * (Y.card : ℝ)) := by ring
          _ ≤ (α / 4) * (N * (Y.card : ℝ)) := mul_le_mul_of_nonneg_right hξ_small hNY
          _ ≤ (α / 2) * (N * (Y.card : ℝ)) := mul_le_mul_of_nonneg_right (by linarith only [hα_pos]) hNY
          _ = (α / 2) * N * (Y.card : ℝ) := by ring
      linarith only [hflip, hY_upper, hXY_ge_Y, hXc_nonneg, h1, h2]
    · -- Middle case: `τ N ≤ |X| ≤ (1 - τ) N`.
      push_neg at hX_large
      have hexpX : (X.card : ℝ) + ν * N ≤ ((robustOutNbrs ν D X).card : ℝ) := by
        have h := hexp.2.2 X (by rw [hN_eq]; exact hX_small) (by rw [hN_eq]; exact hX_large)
        rwa [hN_eq] at h
      by_cases hW_ge : (X.card : ℝ) + (ν / 2) * N ≤ (W.card : ℝ)
      · have hX_leN : (X.card : ℝ) ≤ N := by
          rw [← hN_eq]; exact_mod_cast Finset.card_le_univ X
        have hW_leN : (W.card : ℝ) ≤ N := by
          rw [← hN_eq]; exact_mod_cast Finset.card_le_univ W
        have hdiff : (1 + ε) * (X.card : ℝ) ≤ (1 - ε) * (W.card : ℝ) := by
          have hε_sum : ε * ((X.card : ℝ) + (W.card : ℝ)) ≤ (2 * ε) * N := by
            nlinarith only [hε_pos, hX_leN, hW_leN]
          have h2ε_N : (2 * ε) * N ≤ (ν / 2) * N :=
            mul_le_mul_of_nonneg_right (by linarith only [h8ε, hε_pos]) hN_pos.le
          linarith only [hW_ge, hε_sum, h2ε_N]
        have hξN : 0 ≤ ξ * N := mul_nonneg hξ_pos.le hN_pos.le
        have hmul : (1 + ε) * (ξ * N) * (X.card : ℝ) ≤ (1 - ε) * (ξ * N) * (W.card : ℝ) := by
          calc (1 + ε) * (ξ * N) * (X.card : ℝ) = (ξ * N) * ((1 + ε) * (X.card : ℝ)) := by ring
            _ ≤ (ξ * N) * ((1 - ε) * (W.card : ℝ)) := mul_le_mul_of_nonneg_left hdiff hξN
            _ = (1 - ε) * (ξ * N) * (W.card : ℝ) := by ring
        linarith only [hX_upper, hW_lower, hcard_nonneg, hmul]
      · push_neg at hW_ge
        set Z : Finset V := robustOutNbrs ν D X ∩ Y
        have hZ_card : (ν / 2) * N ≤ (Z.card : ℝ) := by
          have hsub : robustOutNbrs ν D X ⊆ Z ∪ W := by
            intro v hv
            by_cases hvY : v ∈ Y
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvY⟩)
            · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hvY)
          have hle : (robustOutNbrs ν D X).card ≤ Z.card + W.card :=
            le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          have hcast : ((robustOutNbrs ν D X).card : ℝ) ≤ (Z.card : ℝ) + (W.card : ℝ) := by
            exact_mod_cast hle
          linarith
        have hXY_ge_Z : (Z.card : ℝ) * (ν * N) ≤
            ((D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card : ℝ) := by
          have hsub_arcs : ∑ v ∈ Z, (inNbrs D v ∩ X).card ≤
              (D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card := by
            have heq : ∑ v ∈ Z, (inNbrs D v ∩ X).card =
                (D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Z)).card := by
              calc ∑ v ∈ Z, (inNbrs D v ∩ X).card
                  = ∑ v ∈ Z, (D.filter (fun a => a.1 ∈ X ∧ a.2 = v)).card := by
                      apply Finset.sum_congr rfl; intro v _
                      refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
                      · intro u hu
                        simp only [Finset.mem_inter, inNbrs, Finset.mem_filter,
                          Finset.mem_univ, true_and, and_true] at hu ⊢
                        exact ⟨hu.1, hu.2⟩
                      · intro u₁ _ u₂ _ h; exact (Prod.mk.inj h).1
                      · intro a ha
                        simp only [Finset.mem_filter] at ha
                        refine ⟨a.1, ?_, Prod.ext rfl ha.2.2.symm⟩
                        simp only [Finset.mem_inter, inNbrs, Finset.mem_filter,
                          Finset.mem_univ, true_and]
                        rw [← ha.2.2]; exact ⟨ha.1, ha.2.1⟩
                _ = (D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Z)).card := by
                      simp_rw [Finset.card_filter]
                      rw [Finset.sum_comm]
                      apply Finset.sum_congr rfl
                      intro a _
                      by_cases h1 : a.1 ∈ X <;> by_cases h2 : a.2 ∈ Z <;> simp [h1, h2]
            rw [heq]
            apply Finset.card_le_card
            intro a ha
            simp only [Finset.mem_filter] at ha ⊢
            exact ⟨ha.1, ha.2.1, (Finset.mem_inter.mp ha.2.2).2⟩
          have hcast_arcs : (∑ v ∈ Z, ((inNbrs D v ∩ X).card : ℝ)) ≤
              ((D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card : ℝ) := by
            exact_mod_cast hsub_arcs
          have hZ_sum : (Z.card : ℝ) * (ν * N) ≤ ∑ v ∈ Z, ((inNbrs D v ∩ X).card : ℝ) := by
            calc (Z.card : ℝ) * (ν * N)
                = ∑ _v ∈ Z, (ν * N) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ v ∈ Z, ((inNbrs D v ∩ X).card : ℝ) := by
                  apply Finset.sum_le_sum; intro v hv
                  have hvRN := (Finset.mem_inter.mp hv).1
                  simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hvRN
                  rwa [hN_eq] at hvRN
          exact le_trans hZ_sum hcast_arcs
        have hX_leN : (X.card : ℝ) ≤ N := by
          rw [← hN_eq]; exact_mod_cast Finset.card_le_univ X
        have h32 : (1 + ε) * ξ ≤ ν ^ 2 / 2 := by nlinarith only [hε_le, hξ_pos, hξ_le]
        have h1 : (1 + ε) * (ξ * N) * (X.card : ℝ) ≤ (ν ^ 2 / 2) * N * N := by
          have hNN : 0 ≤ N * N := mul_nonneg hN_pos.le hN_pos.le
          have hXN : (X.card : ℝ) * N ≤ N * N := mul_le_mul_of_nonneg_right hX_leN hN_pos.le
          calc (1 + ε) * (ξ * N) * (X.card : ℝ) = ((1 + ε) * ξ) * ((X.card : ℝ) * N) := by ring
            _ ≤ ((1 + ε) * ξ) * (N * N) := mul_le_mul_of_nonneg_left hXN (by positivity)
            _ ≤ (ν ^ 2 / 2) * (N * N) := mul_le_mul_of_nonneg_right h32 hNN
            _ = (ν ^ 2 / 2) * N * N := by ring
        have h2 : (ν ^ 2 / 2) * N * N ≤ (Z.card : ℝ) * (ν * N) := by
          have hνN : 0 ≤ ν * N := mul_nonneg hν_pos.le hN_pos.le
          calc (ν ^ 2 / 2) * N * N = ((ν / 2) * N) * (ν * N) := by ring
            _ ≤ (Z.card : ℝ) * (ν * N) := mul_le_mul_of_nonneg_right hZ_card hνN
        linarith only [hX_upper, hXY_ge_Z, hW_nonneg, h1, h2]

end LocalLemma33

section HallFactorExtraction

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every `k`-regular digraph with `1 ≤ k` contains a 1-factor (via Hall's Marriage Theorem). -/
private lemma exists_one_factor_of_regular {H : Finset (V × V)} {k : ℕ}
    (hk : 1 ≤ k) (hreg : IsDigraphRegular H k) :
    ∃ F : Finset (V × V), F ⊆ H ∧ IsDigraphRegular F 1 := by
  let t : V → Finset V := fun u => Finset.univ.filter (fun v => (u, v) ∈ H)
  have ht_card : ∀ u : V, (t u).card = k := by
    intro u
    have heq : (t u).card = dOut H u := by
      unfold dOut
      refine Finset.card_bij (fun v _ => (u, v)) ?_ ?_ ?_
      · intro v hv
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hv ⊢
        exact hv
      · intro v₁ _ v₂ _ h; exact (Prod.mk.inj h).2
      · intro a ha
        simp only [Finset.mem_filter] at ha
        refine ⟨a.2, ?_, Prod.ext ha.2.symm rfl⟩
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← ha.2]; exact ha.1
    rw [heq, (hreg u).1]
  have hhall : ∀ s : Finset V, s.card ≤ (s.biUnion t).card := by
    intro s
    have h1 : s.card * k = ∑ u ∈ s, (t u).card := by
      rw [Finset.sum_congr rfl (fun u _ => ht_card u), Finset.sum_const, smul_eq_mul]
    have h2 : ∑ u ∈ s, (t u).card ≤ (s.biUnion t).card * k := by
      calc ∑ u ∈ s, (t u).card
          = ∑ u ∈ s, ∑ v ∈ s.biUnion t, if v ∈ t u then 1 else 0 := by
              apply Finset.sum_congr rfl; intro u hu
              rw [← Finset.card_filter]
              congr 1; ext v
              simp only [Finset.mem_filter, Finset.mem_biUnion]
              exact ⟨fun hv => ⟨⟨u, hu, hv⟩, hv⟩, fun h => h.2⟩
        _ = ∑ v ∈ s.biUnion t, ∑ u ∈ s, if v ∈ t u then 1 else 0 := Finset.sum_comm
        _ ≤ ∑ _v ∈ s.biUnion t, k := by
              apply Finset.sum_le_sum; intro v _
              rw [← Finset.card_filter]
              calc (s.filter (fun u => v ∈ t u)).card
                  ≤ (inNbrs H v).card := by
                      apply Finset.card_le_card
                      intro u hu
                      simp only [Finset.mem_filter, t, Finset.mem_univ, true_and, inNbrs] at hu ⊢
                      exact hu.2
                _ = k := by rw [card_inNbrs_eq_dIn, (hreg v).2]
        _ = (s.biUnion t).card * k := by rw [Finset.sum_const, smul_eq_mul]
    exact Nat.le_of_mul_le_mul_right (h1 ▸ h2) (by omega : 0 < k)
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  have hfbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
  let F : Finset (V × V) := Finset.univ.image (fun u => (u, f u))
  refine ⟨F, ?_, ?_⟩
  · intro a ha
    simp only [F, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨u, rfl⟩
    have h := hfmem u
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h
  · intro v
    constructor
    · unfold dOut
      have heq : F.filter (fun a => a.1 = v) = {(v, f v)} := by
        ext a
        simp only [F, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨u, rfl⟩, rfl⟩; rfl
        · rintro rfl; exact ⟨⟨v, rfl⟩, rfl⟩
      rw [heq, Finset.card_singleton]
    · unfold dIn
      obtain ⟨u0, hu0⟩ := hfbij.2 v
      have heq : F.filter (fun a => a.2 = v) = {(u0, v)} := by
        ext a
        simp only [F, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨u, rfl⟩, huv⟩
          have : u = u0 := hfinj (huv.trans hu0.symm)
          subst this; exact Prod.ext rfl huv
        · rintro rfl
          exact ⟨⟨u0, Prod.ext rfl hu0⟩, rfl⟩
      rw [heq, Finset.card_singleton]

/-- Every `k`-regular digraph contains an `m`-regular subdigraph for every `m ≤ k`. -/
private lemma exists_regular_subdigraph {H : Finset (V × V)} :
    ∀ m k : ℕ, m ≤ k → IsDigraphRegular H k →
    ∃ B : Finset (V × V), B ⊆ H ∧ IsDigraphRegular B m := by
  intro m
  induction m generalizing H with
  | zero =>
    intro k _ _
    refine ⟨∅, Finset.empty_subset H, fun v => ⟨by simp [dOut], by simp [dIn]⟩⟩
  | succ m ih =>
    intro k hmk hreg
    obtain ⟨F, hFsub, hFreg⟩ := exists_one_factor_of_regular (by omega : 1 ≤ k) hreg
    have hrem_reg : IsDigraphRegular (H \ F) (k - 1) := by
      intro v
      rw [dOut_sdiff_of_subset hFsub v, dIn_sdiff_of_subset hFsub v,
        (hreg v).1, (hreg v).2, (hFreg v).1, (hFreg v).2]
      exact ⟨rfl, rfl⟩
    obtain ⟨B, hBsub, hBreg⟩ := ih (k - 1) (by omega) hrem_reg
    have hdisj : Disjoint F B :=
      Finset.disjoint_of_subset_right hBsub Finset.disjoint_sdiff
    refine ⟨F ∪ B, Finset.union_subset hFsub (Finset.Subset.trans hBsub Finset.sdiff_subset), ?_⟩
    intro v
    rw [dOut_union_of_disjoint hdisj v, dIn_union_of_disjoint hdisj v,
      (hFreg v).1, (hFreg v).2, (hBreg v).1, (hBreg v).2]
    omega

end HallFactorExtraction

/-- Proof of `RegExpanderSubdigraphStatement`. -/
theorem reg_expander_subdigraph : RegExpanderSubdigraphStatement := by
  intro α hα_pos hα_lt ν τ hν_pos hν_le hτ_le δ0 hδ0_pos hδ0_lt τ' hτ'_pos hτ'_le
  let τ₁ : ℝ := min τ' (α / 4)
  have hτ₁_pos : 0 < τ₁ := lt_min hτ'_pos (by linarith)
  have hτ₁_le_τ' : τ₁ ≤ τ' := min_le_left _ _
  have hτ₁_le_τ : τ₁ ≤ τ := le_trans hτ₁_le_τ' hτ'_le
  have h4τ₁ : 4 * τ₁ ≤ α := by
    have : τ₁ ≤ α / 4 := min_le_right _ _
    linarith
  have hτ₁_lt1 : τ₁ < 1 := by linarith
  let ν₁ : ℝ := min ν (τ₁ * α / 4)
  have hν₁_pos : 0 < ν₁ := lt_min hν_pos (by positivity)
  have hν₁_le_τ₁ : ν₁ ≤ τ₁ := by
    have : ν₁ ≤ τ₁ * α / 4 := min_le_right _ _
    nlinarith
  let ξ : ℝ := min (δ0 / 4) (3 * ν₁ ^ 2 / 64)
  have hξ_pos : 0 < ξ := lt_min (by linarith) (by positivity)
  have hξ_le_δ0 : ξ ≤ δ0 / 4 := min_le_left _ _
  have hξ_le_ν₁ : ξ ≤ 3 * ν₁ ^ 2 / 64 := min_le_right _ _
  let ν' : ℝ := min (ξ ^ 2 * ν₁ / 1000) τ₁
  have hν'_pos : 0 < ν' := lt_min (by positivity) hτ₁_pos
  have hν'_le_τ₁ : ν' ≤ τ₁ := min_le_right _ _
  have hν'_le_τ' : ν' ≤ τ' := le_trans hν'_le_τ₁ hτ₁_le_τ'
  have hν'_le_L34 : ν' ≤ ξ ^ 2 * ν₁ / 1000 := min_le_left _ _
  have h34 : Lemma34Statement :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L34.Main.lemma34
      ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L32.Main.lemma32
      local_lemma33
  obtain ⟨n1, hn1_ge, hL34⟩ :=
    h34 α τ₁ ν₁ ξ ν' hα_pos hα_lt hτ₁_pos hτ₁_lt1 hν₁_pos hν₁_le_τ₁ h4τ₁
      hξ_pos hξ_le_ν₁ hν'_pos hν'_le_L34
  let n0 : ℕ := max n1 (Nat.ceil (4 / δ0) + 1)
  refine ⟨ν', hν'_pos, hν'_le_τ', n0, by omega, ?_⟩
  intro n hn V _ _ hcardV D hloopless hexp r hr_α hr_δ0 hreg
  have hn1 : n1 ≤ n := le_trans (le_max_left _ _) hn
  have hN_ge : 4 / δ0 ≤ (n : ℝ) := by
    have h1 : Nat.ceil (4 / δ0) ≤ n := by
      have h2 := le_trans (le_max_right n1 _) hn
      omega
    exact le_trans (Nat.le_ceil (4 / δ0)) (by exact_mod_cast h1)
  have hδ0_n : 4 ≤ δ0 * (n : ℝ) := by
    have := (div_le_iff₀ hδ0_pos).mp hN_ge
    linarith
  have hexp₁ : IsRobustOutExpander ν₁ τ₁ D := by
    have hr_card : α * (Fintype.card V : ℝ) ≤ (r : ℝ) := by rwa [hcardV]
    exact lower_tau_of_regular hα_pos hα_lt hν_pos hν_le hτ_le hτ₁_pos hτ₁_le_τ hr_card hreg hexp
  have hdeg : ∀ v : V, α * (n : ℝ) ≤ (dOut D v : ℝ) ∧ α * (n : ℝ) ≤ (dIn D v : ℝ) := by
    intro v
    rw [(hreg v).1, (hreg v).2]
    exact ⟨hr_α, hr_α⟩
  obtain ⟨A_small, hAs_sub, hAs_approx, hAs_exp⟩ :=
    hL34 n hn1 hcardV D hloopless hexp₁ hdeg
  rcases hAs_approx with ⟨s, hAs_reg, hs_le, _⟩
  let ra : ℕ := Nat.floor ((3 / 4) * δ0 * (n : ℝ))
  have hra_le : (ra : ℝ) ≤ (3 / 4) * δ0 * (n : ℝ) := Nat.floor_le (by positivity)
  have hra_gt : (3 / 4) * δ0 * (n : ℝ) < (ra : ℝ) + 1 := Nat.lt_floor_add_one _
  have hra_lo : (δ0 / 2) * (n : ℝ) ≤ (ra : ℝ) := by linarith
  have hra_hi : (ra : ℝ) ≤ δ0 * (n : ℝ) := by linarith
  have hs_le_ra : s ≤ ra := by
    have h1 : (s : ℝ) ≤ (δ0 / 4) * (n : ℝ) := by
      have hN0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : (s : ℝ) ≤ (ra : ℝ) := by linarith
    exact_mod_cast h2
  have hra_le_r : ra ≤ r := by
    have h1 : (ra : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast h1
  have hrem_reg : IsDigraphRegular (D \ A_small) (r - s) := by
    intro v
    rw [dOut_sdiff_of_subset hAs_sub v, dIn_sdiff_of_subset hAs_sub v,
      (hreg v).1, (hreg v).2, (hAs_reg v).1, (hAs_reg v).2]
    exact ⟨rfl, rfl⟩
  obtain ⟨B, hB_sub, hB_reg⟩ :=
    exists_regular_subdigraph (ra - s) (r - s) (by omega) hrem_reg
  have hdisj : Disjoint A_small B :=
    Finset.disjoint_of_subset_right hB_sub Finset.disjoint_sdiff
  let A : Finset (V × V) := A_small ∪ B
  refine ⟨A, ra, Finset.union_subset hAs_sub (Finset.Subset.trans hB_sub Finset.sdiff_subset),
    ?_, hra_lo, hra_hi, ?_⟩
  · intro v
    rw [dOut_union_of_disjoint hdisj v, dIn_union_of_disjoint hdisj v,
      (hAs_reg v).1, (hAs_reg v).2, (hB_reg v).1, (hB_reg v).2]
    omega
  · exact isRobustOutExpander_mono Finset.subset_union_left le_rfl hτ₁_le_τ'
      (by linarith : τ' < 1) hAs_exp

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.Sub
