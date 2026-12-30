import Mathlib
import ErdosFaberLovasz.Specs.L42TCutAux
import ErdosFaberLovasz.Impl.Thm39MergeL45.SuperregMerge

/-!
# Cut condition for Lemma 4.2 (true form)

We prove `ErdosFaberLovasz.Specs.L42CutAux.Lemma42CutStatement`, the max-flow /
min-cut feasibility condition used for the prescribed-degree subgraph lemma
`Lemma 4.2` of Osthus–Staden (arXiv:1206.2810), in the form of Lemma 16 of
Kühn–Osthus–Treglown (arXiv:0908.3411).

The formalization follows the network cut verification of Lemma 16 there:
the cut capacity inequality rearranges to
`Deficit ≤ e_D(S,T)` with
`Deficit = ∑_{a∈S}(κ - m⁺a) + ∑_{b∈T}(κ - m⁻b) - ∑_{a∈A}(κ - m⁺a)`,
and we split on whether `|S|, |T|` are at least `ε n`:
* when both are large, ε-regularity gives `e_D(S,T) ≥ (β-ε)|S||T|` and an
  elementary quadratic estimate controls the deficit;
* when one side is small, we compare with the vertex-degree lower bound
  `e_D(S,B) ≥ β|S|n` (or `e_D(A,T) ≥ β|T|n`) and use the algebraic bound
  `M - p_S - q_T ≤ α'β n · min(n-|S|, n-|T|)`.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.L42TCUT

open scoped BigOperators
open ErdosFaberLovasz.Specs.L42TCutAux
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-! ## Elementary `pairArcCard` lemmas -/

section PairArcCard

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma pairArcCard_le_mul (D : Finset (V × V)) (A B : Finset V) :
    pairArcCard D A B ≤ A.card * B.card := by
  classical
  unfold pairArcCard
  calc (D.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B)).card
      ≤ (A ×ˢ B).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨hp.2.1, hp.2.2⟩
    _ = A.card * B.card := Finset.card_product A B

private lemma pairArcCard_eq_add_sdiff (D : Finset (V × V)) (S B T : Finset V) (hT : T ⊆ B) :
    pairArcCard D S B = pairArcCard D S T + pairArcCard D S (B \ T) := by
  classical
  unfold pairArcCard
  have h1 : (D.filter (fun a => a.1 ∈ S ∧ a.2 ∈ B)) =
      (D.filter (fun a => a.1 ∈ S ∧ a.2 ∈ T)) ∪
      (D.filter (fun a => a.1 ∈ S ∧ a.2 ∈ B \ T)) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hpD, hpS, hpB⟩
      by_cases h : p.2 ∈ T
      · exact Or.inl ⟨hpD, hpS, h⟩
      · exact Or.inr ⟨hpD, hpS, hpB, h⟩
    · rintro (⟨hpD, hpS, hpT⟩ | ⟨hpD, hpS, hpB, hpT⟩)
      · exact ⟨hpD, hpS, hT hpT⟩
      · exact ⟨hpD, hpS, hpB⟩
  have hdisj : Disjoint (D.filter (fun a => a.1 ∈ S ∧ a.2 ∈ T))
      (D.filter (fun a => a.1 ∈ S ∧ a.2 ∈ B \ T)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hp1 hp2
    exact hp2.2.2.2 hp1.2.2
  rw [h1, Finset.card_union_of_disjoint hdisj]

private lemma pairArcCard_eq_sum_left (D : Finset (V × V)) (X Y : Finset V) :
    pairArcCard D X Y = ∑ x ∈ X, pairArcCard D {x} Y := by
  classical
  rw [pairArcCard]
  have h : (D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y))
      = X.biUnion (fun x => D.filter (fun a => a.1 = x ∧ a.2 ∈ Y)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hpD, hpX, hpY⟩
      exact ⟨p.1, hpX, hpD, rfl, hpY⟩
    · rintro ⟨x, hx, hpD, hpx, hpY⟩
      exact ⟨hpD, hpx ▸ hx, hpY⟩
  rw [h, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x hx
    unfold pairArcCard
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
  · intro x hx y hy hxy
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    exact hxy (hp1.2.1.symm.trans hp2.2.1)

private lemma pairArcCard_eq_add_sdiff_left (D : Finset (V × V)) (A S T : Finset V) (hS : S ⊆ A) :
    pairArcCard D A T = pairArcCard D S T + pairArcCard D (A \ S) T := by
  rw [pairArcCard_eq_sum_left D A T, pairArcCard_eq_sum_left D S T,
    pairArcCard_eq_sum_left D (A \ S) T]
  have h := Finset.sum_sdiff hS (f := fun a => pairArcCard D {a} T)
  linarith

private lemma pairArcCard_eq_sum_right (D : Finset (V × V)) (X Y : Finset V) :
    pairArcCard D X Y = ∑ y ∈ Y, pairArcCard D X {y} := by
  classical
  rw [pairArcCard]
  have h : (D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y))
      = Y.biUnion (fun y => D.filter (fun a => a.2 = y ∧ a.1 ∈ X)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hpD, hpX, hpY⟩
      exact ⟨p.2, hpY, hpD, rfl, hpX⟩
    · rintro ⟨y, hy, hpD, hpy, hpX⟩
      exact ⟨hpD, hpX, hpy ▸ hy⟩
  rw [h, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro y hy
    unfold pairArcCard
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hpD, hpy, hpX⟩; exact ⟨hpD, hpX, hpy⟩
    · rintro ⟨hpD, hpX, hpy⟩; exact ⟨hpD, hpy, hpX⟩
  · intro y hy z hz hyz
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    exact hyz (hp1.2.1.symm.trans hp2.2.1)

private lemma outdeg_ge_of_superregular {ε β : ℝ}
    {D : Finset (V × V)} {A B : Finset V}
    (hsup : IsSuperregular ε (β + ε) D A B) :
    ∀ a ∈ A, β * (B.card : ℝ) ≤ (pairArcCard D {a} B : ℝ) := by
  intro a ha
  have h := (abs_le.mp (hsup.2.1 a ha)).1
  have h' : (β + ε) * (B.card : ℝ) - ε * (B.card : ℝ) ≤ (pairArcCard D {a} B : ℝ) := by linarith
  have h2 : (β + ε) * (B.card : ℝ) - ε * (B.card : ℝ) = β * (B.card : ℝ) := by ring
  linarith

private lemma indeg_ge_of_superregular {ε β : ℝ}
    {D : Finset (V × V)} {A B : Finset V}
    (hsup : IsSuperregular ε (β + ε) D A B) :
    ∀ b ∈ B, β * (A.card : ℝ) ≤ (pairArcCard D A {b} : ℝ) := by
  intro b hb
  have h := (abs_le.mp (hsup.2.2 b hb)).1
  have h' : (β + ε) * (A.card : ℝ) - ε * (A.card : ℝ) ≤ (pairArcCard D A {b} : ℝ) := by linarith
  have h2 : (β + ε) * (A.card : ℝ) - ε * (A.card : ℝ) = β * (A.card : ℝ) := by ring
  linarith

private lemma pairArcCard_ge_beta_of_superregular {ε β : ℝ}
    {D : Finset (V × V)} {A B X Y : Finset V}
    (hsup : IsSuperregular ε (β + ε) D A B)
    (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hX : ε * (A.card : ℝ) ≤ (X.card : ℝ))
    (hY : ε * (B.card : ℝ) ≤ (Y.card : ℝ))
    (hXpos : 0 < X.card) (hYpos : 0 < Y.card) :
    (β - ε) * (X.card : ℝ) * (Y.card : ℝ) ≤ (pairArcCard D X Y : ℝ) := by
  have hreg := hsup.1
  have h := ErdosFaberLovasz.Impl.Thm39MergeL45.SuperregMerge.pairArcCard_ge_of_regular
    (d := β + ε) hreg hXA hYB hX hY hXpos hYpos
  have hring : (β + ε) - 2 * ε = β - ε := by ring
  rw [hring] at h
  exact h

end PairArcCard

/-! ## Real analysis auxiliary lemmas -/

private lemma s_mul_AβN_le {A β ε N s : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (hN : 0 ≤ N)
    (hεβ : ε ≤ β / 100) (hs : s ≤ ε * N) :
    s * A * β * N ≤ A * β ^ 2 * N ^ 2 / 100 := by
  have h1 : s * A * β * N ≤ (ε * N) * A * β * N := by gcongr
  have h2 : (ε * N) * A * β * N = A * β * N ^ 2 * ε := by ring
  have h3 : A * β * N ^ 2 * ε ≤ A * β * N ^ 2 * (β / 100) := by gcongr
  have h4 : A * β * N ^ 2 * (β / 100) = A * β ^ 2 * N ^ 2 / 100 := by ring
  linarith

private lemma core_nonneg {A α' β ε N s : ℝ}
    (hA : 0 < A) (hAα' : A / 2 ≤ A - α')
    (hβ : 0 < β) (hN : 0 < N) (hNA : 3 ≤ β * N * A)
    (hεβ : 100 * ε ≤ β) (hs : s ≤ ε * N) :
    0 ≤ (A - α') * (β * N) ^ 2 - β * N - s * A * β * N - s := by
  have hβN : 0 < β * N := by positivity
  have hεβ' : ε ≤ β / 100 := by linarith
  have hsN : s ≤ β * N / 100 := by
    have hN0 : 0 ≤ N := le_of_lt hN
    calc s ≤ ε * N := hs
      _ ≤ (β / 100) * N := by gcongr
      _ = β * N / 100 := by ring
  have hbound := s_mul_AβN_le (le_of_lt hA) hβ (le_of_lt hN) hεβ' hs
  have hbound2 : s * A * β * N ≤ A * (β * N) ^ 2 / 100 := by
    have he : A * β ^ 2 * N ^ 2 = A * (β * N) ^ 2 := by ring
    rwa [he] at hbound
  have h3 : 3 * (β * N) ≤ A * (β * N) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hNA (le_of_lt hβN)
    have h2' : (β * N) * (β * N * A) = A * (β * N) ^ 2 := by ring
    have h3' : (β * N) * 3 = 3 * (β * N) := by ring
    linarith
  have hA2 : (A / 2) * (β * N) ^ 2 ≤ (A - α') * (β * N) ^ 2 := by
    have hsq : 0 ≤ (β * N) ^ 2 := sq_nonneg _
    nlinarith
  have hstep : (A - α') * (β * N) ^ 2 - s * A * β * N - s - β * N
      ≥ (A / 2) * (β * N) ^ 2 - A * (β * N) ^ 2 / 100 - β * N / 100 - β * N := by
    linarith [hA2, hbound2, hsN]
  have hcalc : (A / 2) * (β * N) ^ 2 - A * (β * N) ^ 2 / 100 - β * N / 100 - β * N
      = A * (β * N) ^ 2 * (49 / 100) - (β * N) * (101 / 100) := by ring
  have hfinal : (49 / 100) * (3 * (β * N)) ≤ A * (β * N) ^ 2 * (49 / 100) := by
    have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 49/100)
    linarith
  have hpos : (0:ℝ) < β * N := hβN
  linarith [hstep, hcalc, hfinal, h3, hpos]

private lemma small_side_qN {α α' β ε N s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα'0 : 0 < α')
    (h2 : 2 * α' ≤ 1 - α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hεβ : 100 * ε ≤ β) (hN : 0 < N)
    (hs0 : 0 ≤ s) (hs : s < ε * N)
    (hNA : 3 ≤ β * N * (1 - α)) :
    (s - N) * ((1 - α) * β * N) + |s - N| + α' * β * N * N
      ≤ max 0 (s * β * N - s * N) := by
  have hA0 : 0 < 1 - α := by linarith
  have hAα' : (1 - α) / 2 ≤ 1 - α - α' := by linarith
  have hβNpos : 0 < β * N := by positivity
  have hε1 : ε < 1 := by linarith
  have hsN : s < N := by nlinarith [hs, hε1, hN]
  have hmax : max (0:ℝ) (s * β * N - s * N) = 0 := by
    apply max_eq_left
    have hd : s * β * N - s * N = s * ((β - 1) * N) := by ring
    rw [hd]
    exact mul_nonpos_of_nonneg_of_nonpos hs0 (by nlinarith [hβ1, hN])
  rw [hmax]
  have habs : |s - N| = N - s := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [habs]
  have hrew : (s - N) * ((1 - α) * β * N) + (N - s) + α' * β * N * N
      = s * ((1 - α) * β * N - 1) + N * (1 - (1 - α) * β * N)
        + α' * β * N * N := by ring
  rw [hrew]
  have hNA' : 3 ≤ (1 - α) * β * N := by nlinarith [hNA]
  have hεβ' : ε ≤ β / 100 := by linarith
  have hb := s_mul_AβN_le (A := 1 - α) (le_of_lt hA0) hβ0 (le_of_lt hN) hεβ' (le_of_lt hs)
  have hAβNpos : 0 < (1 - α) * β * N := by positivity
  have hscoef : s * ((1 - α) * β * N - 1) ≤ (1 - α) * β ^ 2 * N ^ 2 / 100 := by
    have hle1 : s * ((1 - α) * β * N - 1) ≤ s * ((1 - α) * β * N) := by
      nlinarith [hs0, hAβNpos]
    have hb' : s * ((1 - α) * β * N) ≤ (1 - α) * β ^ 2 * N ^ 2 / 100 := by linarith [hb]
    calc s * ((1 - α) * β * N - 1) ≤ s * ((1 - α) * β * N) := hle1
      _ ≤ (1 - α) * β ^ 2 * N ^ 2 / 100 := hb'
  have hbig3 : (3 / 2) * N ≤ (1 - α - α') * β * N * N := by
    have h1 : (1 - α - α') * β * N ≥ ((1 - α) / 2) * (β * N) := by
      nlinarith [hAα', hβNpos]
    have h2' : ((1 - α) / 2) * (β * N) ≥ 3 / 2 := by nlinarith [hNA']
    have h3 : N * (3 / 2) ≤ N * ((1 - α - α') * β * N) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hN)
    have h4 : (1 - α - α') * β * N * N = N * ((1 - α - α') * β * N) := by ring
    rw [h4]
    linarith
  have hstep1 : (1 - α) * β ^ 2 * N ^ 2 / 100
      ≤ (1 / 50) * ((1 - α - α') * β * N * N) := by
    have h1 : (1 - α) * β ^ 2 * N ^ 2 ≤ (1 - α) * β * N ^ 2 := by
      have hβ2 : β ^ 2 ≤ β := by nlinarith [hβ0, hβ1]
      have hp : (0:ℝ) ≤ (1 - α) * N ^ 2 := by positivity
      have hm := mul_le_mul_of_nonneg_left hβ2 hp
      nlinarith [hm]
    have h2' : (1 - α) * β * N ^ 2 ≤ 2 * ((1 - α - α') * β * N * N) := by
      have hA : 1 - α ≤ 2 * (1 - α - α') := by linarith [hAα']
      have hpos : (0:ℝ) ≤ β * N * N := by positivity
      have hm := mul_le_mul_of_nonneg_right hA hpos
      nlinarith [hm]
    linarith
  have hfinal : (1 / 50) * ((1 - α - α') * β * N * N) ≤ (1 / 2) * ((1 - α - α') * β * N * N) := by
    have : 0 ≤ (1 - α - α') * β * N * N := by linarith [hbig3, hN]
    linarith
  linarith [hscoef, hbig3, hstep1, hfinal]

private lemma small_side_qle {α α' β ε N s q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα'0 : 0 < α')
    (h2 : 2 * α' ≤ 1 - α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hεβ : 100 * ε ≤ β) (hN : 0 < N)
    (hs0 : 0 ≤ s) (hs : s < ε * N)
    (hq0 : 0 ≤ q) (hqβ : q ≤ β * N)
    (hNA : 3 ≤ β * N * (1 - α)) (hNα : 1 ≤ α * β * N) :
    (s - q) * ((1 - α) * β * N) + |s - q| + α' * β * N * q
      ≤ max 0 (s * β * N - s * q) := by
  have hA0 : 0 < 1 - α := by linarith
  have hAα' : (1 - α) / 2 ≤ 1 - α - α' := by linarith
  have hβNpos : 0 < β * N := by positivity
  have hE : max (0:ℝ) (s * β * N - s * q) = s * β * N - s * q := by
    apply max_eq_right
    have hd : s * β * N - s * q = s * (β * N - q) := by ring
    rw [hd]
    exact mul_nonneg hs0 (by linarith)
  rw [hE]
  have habs : |s - q| ≤ s + q := by
    rw [abs_le]; constructor <;> linarith
  suffices h : (s - q) * ((1 - α) * β * N) + (s + q) + α' * β * N * q
      ≤ s * β * N - s * q by linarith
  have hdiff : s * β * N - s * q
      - ((s - q) * ((1 - α) * β * N) + (s + q) + α' * β * N * q)
      = s * (α * β * N - 1) + q * (β * N * (1 - α - α') - s - 1) := by ring
  have hcombine : 0 ≤ s * (α * β * N - 1) + q * (β * N * (1 - α - α') - s - 1) := by
    have hcore := core_nonneg (A := 1 - α) (α' := α') (β := β) (ε := ε) (N := N) (s := s)
      hA0 hAα' hβ0 hN hNA hεβ (le_of_lt hs)
    have hf1 : 0 ≤ s * (α * β * N - 1) + β * N * (β * N * (1 - α - α') - s - 1) := by
      have hexp : s * (α * β * N - 1) + β * N * (β * N * (1 - α - α') - s - 1)
          = (1 - α - α') * (β * N) ^ 2 - β * N - s * (1 - α) * β * N - s := by ring
      rw [hexp]; exact hcore
    have hf0 : 0 ≤ s * (α * β * N - 1) := mul_nonneg hs0 (by linarith)
    by_cases hsign : 0 ≤ β * N * (1 - α - α') - s - 1
    · have hqC : 0 ≤ q * (β * N * (1 - α - α') - s - 1) := mul_nonneg hq0 hsign
      linarith
    · have hneg : β * N * (1 - α - α') - s - 1 < 0 := lt_of_not_ge hsign
      have hprod : 0 ≤ (q - β * N) * (β * N * (1 - α - α') - s - 1) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (le_of_lt hneg)
      linarith [hf1, hprod]
  linarith [hdiff, hcombine]

private lemma small_side_qgt {α α' β ε N s q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα'0 : 0 < α')
    (h2 : 2 * α' ≤ 1 - α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hεβ : 100 * ε ≤ β) (hN : 0 < N)
    (hs0 : 0 ≤ s) (hs : s < ε * N)
    (hqβ : β * N < q)
    (hNA : 3 ≤ β * N * (1 - α)) :
    (s - q) * ((1 - α) * β * N) + |s - q| + α' * β * N * q
      ≤ max 0 (s * β * N - s * q) := by
  have hA0 : 0 < 1 - α := by linarith
  have hAα' : (1 - α) / 2 ≤ 1 - α - α' := by linarith
  have hβNpos : 0 < β * N := by positivity
  have hεβ' : ε ≤ β / 100 := by linarith
  have hεN : s < β * N / 100 := by
    have h1 : ε * N ≤ (β / 100) * N := by gcongr
    have h2' : (β / 100) * N = β * N / 100 := by ring
    linarith
  have hsβN : s < β * N := by nlinarith [hεN, hβNpos]
  have hmax : max (0:ℝ) (s * β * N - s * q) = 0 := by
    apply max_eq_left
    nlinarith [hs0, hqβ]
  rw [hmax]
  have hsq : s < q := lt_trans hsβN hqβ
  have habs : |s - q| = q - s := by
    rw [abs_of_neg (by linarith)]
    ring
  rw [habs]
  have hcoef : β * N * (1 - α - α') ≥ 1 := by
    have h1 : (1 - α - α') * (β * N) ≥ ((1 - α) / 2) * (β * N) := by
      nlinarith [hAα', hβNpos]
    have hNA' : 3 ≤ (1 - α) * (β * N) := by nlinarith [hNA]
    have h2' : ((1 - α) / 2) * (β * N) ≥ 3 / 2 := by nlinarith [hNA']
    have h3 : β * N * (1 - α - α') = (1 - α - α') * (β * N) := by ring
    rw [h3]
    linarith
  have hc : 1 - β * N * (1 - α - α') ≤ 0 := by linarith
  have hqle : q * (1 - β * N * (1 - α - α'))
      ≤ β * N * (1 - β * N * (1 - α - α')) := by
    have hprod : (q - β * N) * (1 - β * N * (1 - α - α')) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  have hLHSle : (s - q) * ((1 - α) * β * N) + (q - s) + α' * β * N * q
      ≤ s * ((1 - α) * β * N) + β * N * (1 - β * N * (1 - α - α')) := by
    have h1 : (s - q) * ((1 - α) * β * N) + (q - s) + α' * β * N * q
        = s * ((1 - α) * β * N - 1) + q * (1 - β * N * (1 - α - α')) := by ring
    rw [h1]
    have hs' : s * ((1 - α) * β * N - 1) ≤ s * ((1 - α) * β * N) := by
      have hAβNpos : 0 < (1 - α) * β * N := by positivity
      nlinarith [hs0, hAβNpos]
    linarith [hqle, hs']
  have hfinal : s * ((1 - α) * β * N) + β * N * (1 - β * N * (1 - α - α')) < 0 := by
    have hsAβN_le : s * ((1 - α) * β * N) ≤ (1 - α) * β ^ 2 * N ^ 2 / 100 := by
      have hb := s_mul_AβN_le (A := 1 - α) (le_of_lt hA0) hβ0 (le_of_lt hN) hεβ' (le_of_lt hs)
      have hb' : s * ((1 - α) * β * N) ≤ (1 - α) * β ^ 2 * N ^ 2 / 100 := by linarith [hb]
      exact hb'
    have hX : 0 < β * N := hβNpos
    have h3X : 3 * (β * N) ≤ (1 - α) * (β * N) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hNA (le_of_lt hX)
      have h2' : (β * N) * (β * N * (1 - α)) = (1 - α) * (β * N) ^ 2 := by ring
      have h3' : (β * N) * 3 = 3 * (β * N) := by ring
      linarith
    have hsub : (1 - α) * β ^ 2 * N ^ 2 / 100
        ≤ (1 / 50) * ((1 - α - α') * (β * N) ^ 2) := by
      have h1 : (1 - α) * β ^ 2 * N ^ 2 = (1 - α) * (β * N) ^ 2 := by ring
      rw [h1]
      have hA : (1 - α) ≤ 2 * (1 - α - α') := by linarith [hAα']
      have hpos : (0:ℝ) ≤ (β * N) ^ 2 := sq_nonneg _
      have hm := mul_le_mul_of_nonneg_right hA hpos
      have hsq : (1 - α) * (β * N) ^ 2 / 100 ≤ ((1 - α - α') * (β * N) ^ 2) / 50 := by
        nlinarith [hm, hpos]
      linarith
    have hsub2 : (1 - α - α') * (β * N) ^ 2 ≥ (3 / 2) * (β * N) := by
      have h1 : (1 - α - α') * (β * N) ^ 2 ≥ ((1 - α) / 2) * (β * N) ^ 2 := by
        have hsq : 0 ≤ (β * N) ^ 2 := sq_nonneg _
        nlinarith [hAα']
      linarith
    have hexp : s * ((1 - α) * β * N) + β * N * (1 - β * N * (1 - α - α'))
        = s * (1 - α) * β * N + β * N - (1 - α - α') * (β * N) ^ 2 := by ring
    have hsAβN_le' : s * (1 - α) * β * N ≤ (1 - α) * β ^ 2 * N ^ 2 / 100 := by linarith [hsAβN_le]
    have hhalf : (1 / 50) * ((1 - α - α') * (β * N) ^ 2) ≤ (1 / 2) * ((1 - α - α') * (β * N) ^ 2) := by
      have : 0 ≤ (1 - α - α') * (β * N) ^ 2 := by linarith [hsub2, hX]
      linarith
    nlinarith [hsAβN_le', hsAβN_le, hsub, hsub2, hexp, hhalf, hX]
  linarith [hLHSle, hfinal]

private lemma small_side_bound {α α' β ε N s q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα'0 : 0 < α')
    (h2 : 2 * α' ≤ 1 - α) (h100α' : 100 * α' ≤ α)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hε0 : 0 < ε) (hεβ : 100 * ε ≤ β)
    (hεαβ : 100 * ε ≤ α * β) (hN : 0 < N)
    (hs0 : 0 ≤ s) (hs : s < ε * N)
    (hq0 : 0 ≤ q) (hqN : q ≤ N)
    (hNA : 3 ≤ β * N * (1 - α)) (hNα : 1 ≤ α * β * N) :
    (s - q) * ((1 - α) * β * N) + |s - q| + α' * β * N * q
      ≤ max 0 (s * β * N - s * q) := by
  by_cases hqeq : q = N
  · rw [hqeq]
    exact small_side_qN hα0 hα1 hα'0 h2 hβ0 hβ1 hε0 hεβ hN hs0 hs hNA
  · have hqlt : q < N := lt_of_le_of_ne hqN hqeq
    by_cases hqβ : q ≤ β * N
    · exact small_side_qle hα0 hα1 hα'0 h2 hβ0 hβ1 hε0 hεβ hN hs0 hs hq0 hqβ hNA hNα
    · exact small_side_qgt hα0 hα1 hα'0 h2 hβ0 hβ1 hε0 hεβ hN hs0 hs (lt_of_not_ge hqβ) hNA

private lemma F_bound_le {α α' x u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hα'0 : 0 < α')
    (h2 : 2 * α' ≤ 1 - α) (h100 : 100 * α' ≤ α)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hxu : x ≤ u) :
    (1 - α) * (x + u - 1) + α' * min (1 - x) (1 - u) ≤ (1 - α / 2) * x * u := by
  have hmin : min (1 - x) (1 - u) = 1 - u := min_eq_right (by linarith)
  rw [hmin]
  set A := 1 - α with hA
  have hA0 : 0 < A := by linarith
  have hA1 : A < 1 := by linarith
  have hc : 0 < A - α' := by linarith
  have hΔ : (2 * A - α') ^ 2 - 4 * (1 - α / 2) * (A - α') ≤ 0 := by
    have h1 : α' ^ 2 ≤ α * A / 200 := by
      have : α' ≤ A / 2 := by linarith
      have : α' ≤ α / 100 := by linarith
      nlinarith [hα'0, hA0]
    have h2' : α * A ≤ 2 * α * (A - α') := by nlinarith
    nlinarith
  set k := u * (1 - α / 2) - A with hk
  have hkey : (1 - α / 2) * x * u - (A * (x + u - 1) + α' * (1 - u))
      = x * k + (A - α') * (1 - u) := by rw [hk]; ring
  suffices hgoal : 0 ≤ x * k + (A - α') * (1 - u) by
    rw [← hkey] at hgoal; linarith
  by_cases hk0 : 0 ≤ k
  · have h1 : 0 ≤ x * k := mul_nonneg hx0 hk0
    have h2' : 0 ≤ (A - α') * (1 - u) := mul_nonneg (le_of_lt hc) (by linarith)
    linarith
  · push_neg at hk0
    have hxk : u * k ≤ x * k := by
      have hle : (u - x) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hk0)
      nlinarith
    have hq : 0 ≤ (1 - α / 2) * u ^ 2 - (2 * A - α') * u + (A - α') := by
      have ha : 0 < 1 - α / 2 := by linarith
      have hsq : 0 ≤ (2 * (1 - α / 2) * u - (2 * A - α')) ^ 2 := sq_nonneg _
      have : 4 * (1 - α / 2) * ((1 - α / 2) * u ^ 2 - (2 * A - α') * u + (A - α'))
          = (2 * (1 - α / 2) * u - (2 * A - α')) ^ 2 - ((2 * A - α') ^ 2 - 4 * (1 - α / 2) * (A - α')) := by ring
      have : 0 ≤ 4 * (1 - α / 2) * ((1 - α / 2) * u ^ 2 - (2 * A - α') * u + (A - α')) := by
        rw [this]; linarith
      nlinarith
    have heq : u * k + (A - α') * (1 - u)
        = (1 - α / 2) * u ^ 2 - (2 * A - α') * u + (A - α') := by rw [hk]; ring
    have h2' : 0 ≤ u * k + (A - α') * (1 - u) := by rw [heq]; exact hq
    nlinarith

private lemma F_bound {α α' x u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hα'0 : 0 < α')
    (h2 : 2 * α' ≤ 1 - α) (h100 : 100 * α' ≤ α)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - α) * (x + u - 1) + α' * min (1 - x) (1 - u) ≤ (1 - α / 2) * x * u := by
  rcases le_total x u with h | h
  · exact F_bound_le hα0 hα1 hα'0 h2 h100 hx0 hx1 hu0 hu1 h
  · have h' := F_bound_le hα0 hα1 hα'0 h2 h100 hu0 hu1 hx0 hx1 h
    have hmin : min (1 - x) (1 - u) = min (1 - u) (1 - x) := min_comm _ _
    rw [hmin]
    nlinarith [h']


private lemma F_bound_scaled {α α' β N s t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα'0 : 0 < α')
    (h2 : 2 * α' ≤ 1 - α) (h100 : 100 * α' ≤ α) (hβ0 : 0 < β) (hN : 0 < N)
    (hs0 : 0 ≤ s) (hs : s ≤ N) (ht0 : 0 ≤ t) (ht : t ≤ N) :
    (s + t - N) * ((1 - α) * β * N)
      + (α' * β * N) * min (N - s) (N - t)
      ≤ β * (1 - α / 2) * s * t := by
  have hx0 : 0 ≤ s / N := by positivity
  have hx1 : s / N ≤ 1 := by rw [div_le_one hN]; exact hs
  have hu0 : 0 ≤ t / N := by positivity
  have hu1 : t / N ≤ 1 := by rw [div_le_one hN]; exact ht
  have hF := F_bound hα0 hα1 hα'0 h2 h100 hx0 hx1 hu0 hu1
  have hmin : min (1 - s / N) (1 - t / N) = min (N - s) (N - t) / N := by
    have h1 : 1 - s / N = (N - s) / N := by field_simp
    have h2' : 1 - t / N = (N - t) / N := by field_simp
    rw [h1, h2', min_div_div_right (le_of_lt hN)]
  rw [hmin] at hF
  have hmult := mul_le_mul_of_nonneg_left hF (by positivity : (0:ℝ) ≤ β * (N * N))
  have hleft : β * (N * N) * ((1 - α) * (s / N + t / N - 1)
        + α' * (min (N - s) (N - t) / N))
      = (s + t - N) * ((1 - α) * β * N) + (α' * β * N) * min (N - s) (N - t) := by
    field_simp
    ring
  have hright : β * (N * N) * ((1 - α / 2) * (s / N) * (t / N))
      = β * (1 - α / 2) * s * t := by
    field_simp
    ring
  rwa [hleft, hright] at hmult


private lemma cut_small_side {α α' β ε N s t q D e : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα'0 : 0 < α')
    (h2 : 2 * α' ≤ 1 - α) (h100 : 100 * α' ≤ α)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hε0 : 0 < ε) (h100εβ : 100 * ε ≤ β)
    (h100εαβ : 100 * ε ≤ α * β) (hN : 0 < N)
    (hs0 : 0 ≤ s) (hs : s < ε * N) (ht0 : 0 ≤ t) (htN : t ≤ N)
    (hq0 : 0 ≤ q) (hqN : q ≤ N) (hqt : q = N - t)
    (hNA : 3 ≤ β * N * (1 - α)) (hNα : 1 ≤ α * β * N)
    (hstar : D ≤ (s + t - N) * ((1 - α) * β * N) + |s + t - N|
        + (α' * β * N) * min (N - s) (N - t))
    (he : max 0 (s * β * N - s * q) ≤ e) :
    D ≤ e := by
  have hsqt : s + t - N = s - q := by rw [hqt]; ring
  have hmin : min (N - s) (N - t) = min (N - s) q := by rw [hqt]
  rw [hsqt, hmin] at hstar
  have hminle : (α' * β * N) * min (N - s) q ≤ (α' * β * N) * q := by
    apply mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have hsmall := small_side_bound hα0 hα1 hα'0 h2 h100 hβ0 hβ1 hε0 h100εβ h100εαβ hN
    hs0 hs hq0 hqN hNA hNα
  linarith [hstar, hminle, hsmall, he]

private lemma cut_large_side {α α' β ε N s t D e : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα'0 : 0 < α')
    (h2 : 2 * α' ≤ 1 - α) (h100 : 100 * α' ≤ α)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hε0 : 0 < ε)
    (h100εαβ : 100 * ε ≤ α * β) (hN : 0 < N)
    (hs0 : 0 ≤ s) (hsN : s ≤ N) (ht0 : 0 ≤ t) (htN : t ≤ N)
    (hsε : ε * N ≤ s) (htε : ε * N ≤ t)
    (hAβεN : 4 ≤ α * β * ε ^ 2 * N)
    (hstar : D ≤ (s + t - N) * ((1 - α) * β * N) + |s + t - N|
        + (α' * β * N) * min (N - s) (N - t))
    (he : (β - ε) * s * t ≤ e) :
    D ≤ e := by
  have hF := F_bound_scaled (α := α) (α' := α') (β := β) (N := N) (s := s) (t := t)
    hα0 hα1 hα'0 h2 h100 hβ0 hN hs0 hsN ht0 htN
  have hdeficit : D ≤ β * (1 - α / 2) * s * t + |s + t - N| := by
    linarith [hstar, hF]
  have habs : |s + t - N| ≤ N := by
    rw [abs_le]; constructor <;> linarith
  have hst : ε ^ 2 * N ^ 2 ≤ s * t := by
    have hpos : 0 ≤ ε * N := by positivity
    have hm := mul_le_mul hsε htε hpos (le_trans hpos hsε)
    nlinarith [hm]
  have hNle : N ≤ (α * β / 4) * (s * t) := by
    have h4 : 4 * N ≤ α * β * ε ^ 2 * N ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hAβεN (le_of_lt hN)
      nlinarith
    have h5 : (α * β / 4) * (ε ^ 2 * N ^ 2) = α * β * ε ^ 2 * N ^ 2 / 4 := by ring
    have h6 : N ≤ (α * β / 4) * (ε ^ 2 * N ^ 2) := by rw [h5]; linarith
    have hpos : 0 ≤ α * β / 4 := by positivity
    have hm := mul_le_mul_of_nonneg_left hst hpos
    linarith
  have hcoef : α * β / 4 ≤ α * β / 2 - ε := by nlinarith [h100εαβ]
  have hmainA : β * (1 - α / 2) * s * t + N ≤ (β - ε) * s * t := by
    have hst0 : 0 ≤ s * t := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcoef hst0
    have hid : (β - ε) * s * t - β * (1 - α / 2) * s * t
        = (α * β / 2 - ε) * (s * t) := by ring
    nlinarith [hmul, hNle, hid]
  linarith [hdeficit, habs, hmainA, he]

theorem cut_statement : Lemma42CutStatement := by
  intro ε β α' α hε0 hε1 hβ0 hβ1 hα'0 hα'1 hα0 hα1
    h100εβ h100βα' h100α'α h2α' h100εαβ
  obtain ⟨k, hk⟩ := exists_nat_ge
    (4 / (α * β * ε ^ 2) + 3 / ((1 - α) * β) + 1 / (α * β) + 3)
  refine ⟨max k 3, le_max_right _ _, ?_⟩
  intro n hn
  have hk_le : k ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hkR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
  have hNge : 4 / (α * β * ε ^ 2) + 3 / ((1 - α) * β) + 1 / (α * β) + 3 ≤ (n : ℝ) :=
    le_trans hk hkR
  have hApos : 0 < 1 - α := by linarith
  have hABpos : 0 < (1 - α) * β := by positivity
  have hαβpos : 0 < α * β := by positivity
  have hαβε2pos : 0 < α * β * ε ^ 2 := by positivity
  have hC1 : 4 / (α * β * ε ^ 2) ≤ (n : ℝ) := by
    have h1 : (0:ℝ) ≤ 3 / ((1 - α) * β) := div_nonneg (by norm_num) (le_of_lt hABpos)
    have h2 : (0:ℝ) ≤ 1 / (α * β) := div_nonneg (by norm_num) (le_of_lt hαβpos)
    linarith
  have hC2 : 3 / ((1 - α) * β) ≤ (n : ℝ) := by
    have h1 : (0:ℝ) ≤ 4 / (α * β * ε ^ 2) := div_nonneg (by norm_num) (le_of_lt hαβε2pos)
    have h2 : (0:ℝ) ≤ 1 / (α * β) := div_nonneg (by norm_num) (le_of_lt hαβpos)
    linarith
  have hC3 : 1 / (α * β) ≤ (n : ℝ) := by
    have h1 : (0:ℝ) ≤ 4 / (α * β * ε ^ 2) := div_nonneg (by norm_num) (le_of_lt hαβε2pos)
    have h2 : (0:ℝ) ≤ 3 / ((1 - α) * β) := div_nonneg (by norm_num) (le_of_lt hABpos)
    linarith
  have hNα : 1 ≤ α * β * (n : ℝ) := by
    have h := (div_le_iff₀ hαβpos).mp hC3
    nlinarith
  have hNA : 3 ≤ β * (n : ℝ) * (1 - α) := by
    have h := (div_le_iff₀ hABpos).mp hC2
    nlinarith
  have hAβεN : 4 ≤ α * β * ε ^ 2 * (n : ℝ) := by
    have h := (div_le_iff₀ hαβε2pos).mp hC1
    nlinarith
  intro V _ _ A B D hAcard hBcard hDisj hDarc hSup κ hκ mplus mminus hmplus hmminus hsum
  have hκ_lo : (1 - α) * β * (n : ℝ) - 1 ≤ (κ : ℝ) := by
    have h := (abs_le.mp hκ).1; linarith
  have hκ_hi : (κ : ℝ) ≤ (1 - α) * β * (n : ℝ) + 1 := by
    have h := (abs_le.mp hκ).2; linarith
  have hmplus_le : ∀ a : A, mplus a ≤ κ := by
    intro a
    have h1 : (mplus a : ℝ) ≤ α' * β * (n : ℝ) := hmplus a
    have hα'le : α' ≤ (1 - α) / 2 := by linarith [h2α']
    have hβn : 0 ≤ β * (n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hα'le hβn
    have h2' : (mplus a : ℝ) ≤ ((1 - α) / 2) * β * (n : ℝ) := by nlinarith [h1, hmul]
    have h3 : ((1 - α) / 2) * β * (n : ℝ) ≤ (1 - α) * β * (n : ℝ) - 1 := by nlinarith [hNA]
    have h5 : (mplus a : ℝ) ≤ (κ : ℝ) := by linarith
    exact_mod_cast h5
  have hmminus_le : ∀ b : B, mminus b ≤ κ := by
    intro b
    have h1 : (mminus b : ℝ) ≤ α' * β * (n : ℝ) := hmminus b
    have hα'le : α' ≤ (1 - α) / 2 := by linarith [h2α']
    have hβn : 0 ≤ β * (n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hα'le hβn
    have h2' : (mminus b : ℝ) ≤ ((1 - α) / 2) * β * (n : ℝ) := by nlinarith [h1, hmul]
    have h3 : ((1 - α) / 2) * β * (n : ℝ) ≤ (1 - α) * β * (n : ℝ) - 1 := by nlinarith [hNA]
    have h5 : (mminus b : ℝ) ≤ (κ : ℝ) := by linarith
    exact_mod_cast h5
  refine ⟨hmplus_le, hmminus_le, ?_⟩
  intro S hSA T hTB
  have hNpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let mp : V → ℝ := fun x => if h : x ∈ A then (mplus ⟨x, h⟩ : ℝ) else 0
  let mm : V → ℝ := fun y => if h : y ∈ B then (mminus ⟨y, h⟩ : ℝ) else 0
  have mp_pos : ∀ x (hx : x ∈ A), mp x = (mplus ⟨x, hx⟩ : ℝ) := by
    intro x hx; simp only [mp, dif_pos hx]
  have mp_zero : ∀ x, x ∉ A → mp x = 0 := by
    intro x hx; simp only [mp, dif_neg hx]
  have mm_pos : ∀ y (hy : y ∈ B), mm y = (mminus ⟨y, hy⟩ : ℝ) := by
    intro y hy; simp only [mm, dif_pos hy]
  have mm_zero : ∀ y, y ∉ B → mm y = 0 := by
    intro y hy; simp only [mm, dif_neg hy]
  set CS : ℝ := ((∑ x ∈ S, (degPlusExt A mplus κ x : ℕ)) : ℝ) with hCSdef
  set DT : ℝ := ((∑ y ∈ T, (degMinusExt B mminus κ y : ℕ)) : ℝ) with hDTdef
  set CA : ℝ := ((∑ x : V, (degPlusExt A mplus κ x : ℕ)) : ℝ) with hCAdef
  set e : ℝ := ((pairArcCard D S T : ℕ) : ℝ) with hedef
  have hdegp : ∀ x ∈ A, ((degPlusExt A mplus κ x : ℕ) : ℝ) = (κ : ℝ) - mp x := by
    intro x hx
    have hval : degPlusExt A mplus κ x = κ - mplus ⟨x, hx⟩ := by
      simp [degPlusExt, hx]
    rw [hval, Nat.cast_sub (hmplus_le ⟨x, hx⟩)]
    simp [mp, hx]
  have hdegm : ∀ y ∈ B, ((degMinusExt B mminus κ y : ℕ) : ℝ) = (κ : ℝ) - mm y := by
    intro y hy
    have hval : degMinusExt B mminus κ y = κ - mminus ⟨y, hy⟩ := by
      simp [degMinusExt, hy]
    rw [hval, Nat.cast_sub (hmminus_le ⟨y, hy⟩)]
    simp [mm, hy]
  have hCSraw : ((∑ x ∈ S, (degPlusExt A mplus κ x : ℕ)) : ℝ)
      = (S.card : ℝ) * (κ : ℝ) - ∑ x ∈ S, mp x := by
    have hterm : ∀ x ∈ S, ((degPlusExt A mplus κ x : ℕ) : ℝ) = (κ : ℝ) - mp x :=
      fun x hx => hdegp x (hSA hx)
    calc ((∑ x ∈ S, (degPlusExt A mplus κ x : ℕ)) : ℝ)
        = ∑ x ∈ S, ((degPlusExt A mplus κ x : ℕ) : ℝ) := by push_cast; rfl
      _ = ∑ x ∈ S, ((κ : ℝ) - mp x) := Finset.sum_congr rfl hterm
      _ = (S.card : ℝ) * (κ : ℝ) - ∑ x ∈ S, mp x := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hDTraw : ((∑ y ∈ T, (degMinusExt B mminus κ y : ℕ)) : ℝ)
      = (T.card : ℝ) * (κ : ℝ) - ∑ y ∈ T, mm y := by
    have hterm : ∀ y ∈ T, ((degMinusExt B mminus κ y : ℕ) : ℝ) = (κ : ℝ) - mm y :=
      fun y hy => hdegm y (hTB hy)
    calc ((∑ y ∈ T, (degMinusExt B mminus κ y : ℕ)) : ℝ)
        = ∑ y ∈ T, ((degMinusExt B mminus κ y : ℕ) : ℝ) := by push_cast; rfl
      _ = ∑ y ∈ T, ((κ : ℝ) - mm y) := Finset.sum_congr rfl hterm
      _ = (T.card : ℝ) * (κ : ℝ) - ∑ y ∈ T, mm y := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hCAraw : ((∑ x : V, (degPlusExt A mplus κ x : ℕ)) : ℝ)
      = (n : ℝ) * (κ : ℝ) - ∑ x : V, mp x := by
    calc ((∑ x : V, (degPlusExt A mplus κ x : ℕ)) : ℝ)
        = ∑ x : V, ((degPlusExt A mplus κ x : ℕ) : ℝ) := by push_cast; rfl
      _ = ∑ x ∈ A, ((κ : ℝ) - mp x) := by
          rw [← Finset.sum_subset (Finset.subset_univ A)
            (fun x _ hx => by simp [degPlusExt, hx])]
          exact Finset.sum_congr rfl hdegp
      _ = (A.card : ℝ) * (κ : ℝ) - ∑ x ∈ A, mp x := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (n : ℝ) * (κ : ℝ) - ∑ x : V, mp x := by
          rw [hAcard]
          congr 1
          exact Finset.sum_subset (Finset.subset_univ A)
            (fun x _ hx => mp_zero x hx)
  have hMpV : ∑ x : V, mp x = ∑ a : A, (mplus a : ℝ) := by
    have h1 : ∑ x : V, mp x = ∑ x ∈ A, mp x :=
      (Finset.sum_subset (Finset.subset_univ A) (fun x _ hx => mp_zero x hx)).symm
    rw [h1, ← Finset.sum_attach A mp]
    apply Finset.sum_congr rfl
    intro a ha
    simp [mp, a.2]
  have hMmV : ∑ y : V, mm y = ∑ b : B, (mminus b : ℝ) := by
    have h1 : ∑ y : V, mm y = ∑ y ∈ B, mm y :=
      (Finset.sum_subset (Finset.subset_univ B) (fun y _ hy => mm_zero y hy)).symm
    rw [h1, ← Finset.sum_attach B mm]
    apply Finset.sum_congr rfl
    intro b hb
    simp [mm, b.2]
  have hM_eq : ∑ x : V, mp x = ∑ y : V, mm y := by
    rw [hMpV, hMmV]
    exact_mod_cast hsum
  have hmp_nonneg : ∀ x, 0 ≤ mp x := by
    intro x
    by_cases h : x ∈ A
    · rw [mp_pos x h]; positivity
    · rw [mp_zero x h]
  have hmm_nonneg : ∀ y, 0 ≤ mm y := by
    intro y
    by_cases h : y ∈ B
    · rw [mm_pos y h]; positivity
    · rw [mm_zero y h]
  have hsplitA : ∑ x : V, mp x - ∑ x ∈ S, mp x = ∑ x ∈ A \ S, mp x := by
    have h1 : ∑ x : V, mp x = ∑ x ∈ A, mp x :=
      (Finset.sum_subset (Finset.subset_univ A) (fun x _ hx => mp_zero x hx)).symm
    rw [h1]
    have h2 := Finset.sum_sdiff hSA (f := mp)
    linarith
  have hsplitB : ∑ y : V, mm y - ∑ y ∈ T, mm y = ∑ y ∈ B \ T, mm y := by
    have h1 : ∑ y : V, mm y = ∑ y ∈ B, mm y :=
      (Finset.sum_subset (Finset.subset_univ B) (fun y _ hy => mm_zero y hy)).symm
    rw [h1]
    have h2 := Finset.sum_sdiff hTB (f := mm)
    linarith
  have hpow : ∑ x : V, mp x - ∑ x ∈ S, mp x
      ≤ ((n : ℝ) - (S.card : ℝ)) * (α' * β * (n : ℝ)) := by
    rw [hsplitA]
    have hterm : ∀ x ∈ A \ S, mp x ≤ α' * β * (n : ℝ) := by
      intro x hx
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
      have h1 : (mplus ⟨x, hxA⟩ : ℝ) ≤ α' * β * (n : ℝ) := hmplus ⟨x, hxA⟩
      have hxval : mp x = (mplus ⟨x, hxA⟩ : ℝ) := mp_pos x hxA
      rw [hxval]; exact h1
    calc ∑ x ∈ A \ S, mp x ≤ ∑ x ∈ A \ S, (α' * β * (n : ℝ)) := Finset.sum_le_sum hterm
      _ = ((A \ S).card : ℝ) * (α' * β * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((n : ℝ) - (S.card : ℝ)) * (α' * β * (n : ℝ)) := by
          have hle : S.card ≤ n := by rw [← hAcard]; exact Finset.card_le_card hSA
          have hcard : ((A \ S).card : ℝ) = (n : ℝ) - (S.card : ℝ) := by
            rw [Finset.card_sdiff hSA, hAcard]
            exact Nat.cast_sub hle
          rw [hcard]
  have hqmt : ∑ y : V, mm y - ∑ y ∈ T, mm y
      ≤ ((n : ℝ) - (T.card : ℝ)) * (α' * β * (n : ℝ)) := by
    rw [hsplitB]
    have hterm : ∀ y ∈ B \ T, mm y ≤ α' * β * (n : ℝ) := by
      intro y hy
      have hyB : y ∈ B := (Finset.mem_sdiff.mp hy).1
      have h1 : (mminus ⟨y, hyB⟩ : ℝ) ≤ α' * β * (n : ℝ) := hmminus ⟨y, hyB⟩
      have hyval : mm y = (mminus ⟨y, hyB⟩ : ℝ) := mm_pos y hyB
      rw [hyval]; exact h1
    calc ∑ y ∈ B \ T, mm y ≤ ∑ y ∈ B \ T, (α' * β * (n : ℝ)) := Finset.sum_le_sum hterm
      _ = ((B \ T).card : ℝ) * (α' * β * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((n : ℝ) - (T.card : ℝ)) * (α' * β * (n : ℝ)) := by
          have hle : T.card ≤ n := by rw [← hBcard]; exact Finset.card_le_card hTB
          have hcard : ((B \ T).card : ℝ) = (n : ℝ) - (T.card : ℝ) := by
            rw [Finset.card_sdiff hTB, hBcard]
            exact Nat.cast_sub hle
          rw [hcard]
  have hMb1 : ∑ x : V, mp x - ∑ x ∈ S, mp x - ∑ y ∈ T, mm y
      ≤ (α' * β * (n : ℝ)) * ((n : ℝ) - (S.card : ℝ)) := by
    have hnonneg : 0 ≤ ∑ y ∈ T, mm y := Finset.sum_nonneg (fun y _ => hmm_nonneg y)
    have h1 := hpow
    nlinarith [h1, hnonneg]
  have hMb2 : ∑ x : V, mp x - ∑ x ∈ S, mp x - ∑ y ∈ T, mm y
      ≤ (α' * β * (n : ℝ)) * ((n : ℝ) - (T.card : ℝ)) := by
    have hnonneg : 0 ≤ ∑ x ∈ S, mp x := Finset.sum_nonneg (fun x _ => hmp_nonneg x)
    have h1 : ∑ x : V, mp x - ∑ x ∈ S, mp x - ∑ y ∈ T, mm y
        = (∑ y : V, mm y - ∑ y ∈ T, mm y) - ∑ x ∈ S, mp x := by
      rw [hM_eq]; ring
    have h2 := hqmt
    have h3 : (α' * β * (n : ℝ)) * ((n : ℝ) - (T.card : ℝ))
        = ((n : ℝ) - (T.card : ℝ)) * (α' * β * (n : ℝ)) := by ring
    linarith [h1, h2, h3, hnonneg]
  have hMle : ∑ x : V, mp x - ∑ x ∈ S, mp x - ∑ y ∈ T, mm y
      ≤ (α' * β * (n : ℝ)) * min ((n : ℝ) - (S.card : ℝ)) ((n : ℝ) - (T.card : ℝ)) := by
    have hcnonneg : 0 ≤ α' * β * (n : ℝ) := by positivity
    have hmin : (α' * β * (n : ℝ)) * min ((n : ℝ) - (S.card : ℝ)) ((n : ℝ) - (T.card : ℝ))
        = min ((α' * β * (n : ℝ)) * ((n : ℝ) - (S.card : ℝ)))
            ((α' * β * (n : ℝ)) * ((n : ℝ) - (T.card : ℝ))) := by
      rw [mul_min_of_nonneg _ _ hcnonneg]
    rw [hmin]
    exact le_min hMb1 hMb2
  have hκup : ∀ c : ℝ, c * (κ : ℝ) ≤ c * ((1 - α) * β * (n : ℝ)) + |c| := by
    intro c
    rcases le_total 0 c with hc | hc
    · have hhi : (κ : ℝ) ≤ (1 - α) * β * (n : ℝ) + 1 := hκ_hi
      have hmul := mul_le_mul_of_nonneg_left hhi hc
      rw [abs_of_nonneg hc]
      linarith
    · have hlo : (1 - α) * β * (n : ℝ) - 1 ≤ (κ : ℝ) := hκ_lo
      have hmul := mul_le_mul_of_nonpos_left hlo hc
      rw [abs_of_nonpos hc]
      linarith
  have hstar : CS + DT - CA
      ≤ ((S.card : ℝ) + (T.card : ℝ) - (n : ℝ)) * ((1 - α) * β * (n : ℝ))
        + |(S.card : ℝ) + (T.card : ℝ) - (n : ℝ)|
        + (α' * β * (n : ℝ)) * min ((n : ℝ) - (S.card : ℝ)) ((n : ℝ) - (T.card : ℝ)) := by
    rw [hCSdef, hDTdef, hCAdef]
    rw [hCSraw, hDTraw, hCAraw]
    have hc := hκup ((S.card : ℝ) + (T.card : ℝ) - (n : ℝ))
    linarith [hMle, hc]
  clear h100βα' hα'1 hκ_lo hκ_hi hmplus_le hmminus_le mp mm
    hdegp hdegm hCSraw hDTraw hCAraw hMpV hMmV hM_eq hmp_nonneg hmm_nonneg
    hsplitA hsplitB hpow hqmt hMb1 hMb2 hMle hκup mp_pos mp_zero mm_pos mm_zero
    hC1 hC2 hC3 hk hk_le hkR hNge hABpos hαβpos hαβε2pos hApos hn3 hDisj hDarc
  have hSle : (S.card : ℝ) ≤ (n : ℝ) := by
    have : S.card ≤ n := by rw [← hAcard]; exact Finset.card_le_card hSA
    exact_mod_cast this
  have hTle : (T.card : ℝ) ≤ (n : ℝ) := by
    have : T.card ≤ n := by rw [← hBcard]; exact Finset.card_le_card hTB
    exact_mod_cast this
  have hdef_e : CS + DT - CA ≤ e := by
    by_cases hsε : (S.card : ℝ) < ε * (n : ℝ)
    · -- small S
      have hqcard : ((n - T.card : ℕ) : ℝ) = (n : ℝ) - (T.card : ℝ) := by
        have hle : T.card ≤ n := by rw [← hBcard]; exact Finset.card_le_card hTB
        exact Nat.cast_sub hle
      have hqN' : ((n - T.card : ℕ) : ℝ) ≤ (n : ℝ) := by rw [hqcard]; linarith
      have hq0' : 0 ≤ ((n - T.card : ℕ) : ℝ) := by positivity
      have he_ge : max 0 ((S.card : ℝ) * β * (n : ℝ) - (S.card : ℝ) * ((n - T.card : ℕ) : ℝ)) ≤ e := by
        rw [hedef]
        apply max_le
        · positivity
        · have hBsub := pairArcCard_eq_add_sdiff D S B T hTB
          have hBsubR : ((pairArcCard D S B : ℕ) : ℝ)
              = ((pairArcCard D S T : ℕ) : ℝ) + ((pairArcCard D S (B \ T) : ℕ) : ℝ) := by
            exact_mod_cast hBsub
          have hSBge : (S.card : ℝ) * β * (n : ℝ) ≤ ((pairArcCard D S B : ℕ) : ℝ) := by
            rw [pairArcCard_eq_sum_left]
            rw [Nat.cast_sum]
            have hterm : ∀ x ∈ S, β * (n : ℝ) ≤ ((pairArcCard D {x} B : ℕ) : ℝ) := by
              intro x hx
              have h := outdeg_ge_of_superregular (hsup := hSup) x (hSA hx)
              rwa [hBcard] at h
            calc (S.card : ℝ) * β * (n : ℝ) = ∑ x ∈ S, (β * (n : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ ∑ x ∈ S, ((pairArcCard D {x} B : ℕ) : ℝ) := Finset.sum_le_sum hterm
          have hBTle : ((pairArcCard D S (B \ T) : ℕ) : ℝ)
              ≤ (S.card : ℝ) * ((n - T.card : ℕ) : ℝ) := by
            have h := pairArcCard_le_mul D S (B \ T)
            have h2 : (S.card * (B \ T).card : ℕ) = S.card * (n - T.card) := by
              congr 1
              rw [Finset.card_sdiff hTB, hBcard]
            have hle : pairArcCard D S (B \ T) ≤ S.card * (n - T.card) := by
              rw [← h2]; exact h
            have hleR : ((pairArcCard D S (B \ T) : ℕ) : ℝ) ≤ ((S.card * (n - T.card) : ℕ) : ℝ) := by
              exact_mod_cast hle
            push_cast at hleR
            exact hleR
          have hdiff : ((pairArcCard D S T : ℕ) : ℝ)
              = ((pairArcCard D S B : ℕ) : ℝ) - ((pairArcCard D S (B \ T) : ℕ) : ℝ) := by
            linarith [hBsubR]
          linarith [hSBge, hBTle, hdiff]
      exact cut_small_side hα0 hα1 hα'0 h2α' h100α'α hβ0 hβ1 hε0 h100εβ h100εαβ hNpos
        (by positivity) hsε (by positivity) hTle hq0' hqN' hqcard hNA hNα hstar he_ge
    · have hsεle : ε * (n : ℝ) ≤ (S.card : ℝ) := le_of_not_gt hsε
      by_cases htε : (T.card : ℝ) < ε * (n : ℝ)
      · -- small T
        have hpcard : ((n - S.card : ℕ) : ℝ) = (n : ℝ) - (S.card : ℝ) := by
          have hle : S.card ≤ n := by rw [← hAcard]; exact Finset.card_le_card hSA
          exact Nat.cast_sub hle
        have hpN' : ((n - S.card : ℕ) : ℝ) ≤ (n : ℝ) := by rw [hpcard]; linarith
        have hp0' : 0 ≤ ((n - S.card : ℕ) : ℝ) := by positivity
        have he_ge : max 0 ((T.card : ℝ) * β * (n : ℝ) - (T.card : ℝ) * ((n - S.card : ℕ) : ℝ)) ≤ e := by
          rw [hedef]
          apply max_le
          · positivity
          · have hAsub := pairArcCard_eq_add_sdiff_left D A S T hSA
            have hAsubR : ((pairArcCard D A T : ℕ) : ℝ)
                = ((pairArcCard D S T : ℕ) : ℝ) + ((pairArcCard D (A \ S) T : ℕ) : ℝ) := by
              exact_mod_cast hAsub
            have hATge : (T.card : ℝ) * β * (n : ℝ) ≤ ((pairArcCard D A T : ℕ) : ℝ) := by
              rw [pairArcCard_eq_sum_right]
              rw [Nat.cast_sum]
              have hterm : ∀ y ∈ T, β * (n : ℝ) ≤ ((pairArcCard D A {y} : ℕ) : ℝ) := by
                intro y hy
                have h := indeg_ge_of_superregular (hsup := hSup) y (hTB hy)
                rwa [hAcard] at h
              calc (T.card : ℝ) * β * (n : ℝ) = ∑ y ∈ T, (β * (n : ℝ)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]; ring
                _ ≤ ∑ y ∈ T, ((pairArcCard D A {y} : ℕ) : ℝ) := Finset.sum_le_sum hterm
            have hASle : ((pairArcCard D (A \ S) T : ℕ) : ℝ)
                ≤ ((n - S.card : ℕ) : ℝ) * (T.card : ℝ) := by
              have h := pairArcCard_le_mul D (A \ S) T
              have h2 : ((A \ S).card * T.card : ℕ) = (n - S.card) * T.card := by
                congr 1
                rw [Finset.card_sdiff hSA, hAcard]
              have hle : pairArcCard D (A \ S) T ≤ (n - S.card) * T.card := by
                rw [← h2]; exact h
              have hleR : ((pairArcCard D (A \ S) T : ℕ) : ℝ) ≤ (((n - S.card) * T.card : ℕ) : ℝ) := by
                exact_mod_cast hle
              push_cast at hleR
              linarith
            have hdiff : ((pairArcCard D S T : ℕ) : ℝ)
                = ((pairArcCard D A T : ℕ) : ℝ) - ((pairArcCard D (A \ S) T : ℕ) : ℝ) := by
              linarith [hAsubR]
            linarith [hATge, hASle, hdiff]
        -- use cut_small_side with roles of S and T swapped; hstar is symmetric
        have hstar' : CS + DT - CA
            ≤ ((T.card : ℝ) + (S.card : ℝ) - (n : ℝ)) * ((1 - α) * β * (n : ℝ))
              + |(T.card : ℝ) + (S.card : ℝ) - (n : ℝ)|
              + (α' * β * (n : ℝ)) * min ((n : ℝ) - (T.card : ℝ)) ((n : ℝ) - (S.card : ℝ)) := by
          have hs1 : (T.card : ℝ) + (S.card : ℝ) - (n : ℝ)
              = (S.card : ℝ) + (T.card : ℝ) - (n : ℝ) := by ring
          have hs3 : min ((n : ℝ) - (T.card : ℝ)) ((n : ℝ) - (S.card : ℝ))
              = min ((n : ℝ) - (S.card : ℝ)) ((n : ℝ) - (T.card : ℝ)) := min_comm _ _
          rw [hs1, hs3]
          exact hstar
        exact cut_small_side hα0 hα1 hα'0 h2α' h100α'α hβ0 hβ1 hε0 h100εβ h100εαβ hNpos
          (by positivity) htε (by positivity) hSle hp0' hpN' hpcard hNA hNα hstar' he_ge
      · have htεle : ε * (n : ℝ) ≤ (T.card : ℝ) := le_of_not_gt htε
        have he_ge : (β - ε) * (S.card : ℝ) * (T.card : ℝ) ≤ e := by
          rw [hedef]
          have hXN : ε * (A.card : ℝ) ≤ (S.card : ℝ) := by rw [hAcard]; exact hsεle
          have hYN : ε * (B.card : ℝ) ≤ (T.card : ℝ) := by rw [hBcard]; exact htεle
          have hXpos : 0 < S.card := by
            have hposR : (0:ℝ) < (S.card : ℝ) := by nlinarith [hsεle, hNpos, hε0]
            exact_mod_cast hposR
          have hYpos : 0 < T.card := by
            have hposR : (0:ℝ) < (T.card : ℝ) := by nlinarith [htεle, hNpos, hε0]
            exact_mod_cast hposR
          exact pairArcCard_ge_beta_of_superregular (hsup := hSup) hSA hTB hXN hYN hXpos hYpos
        exact cut_large_side hα0 hα1 hα'0 h2α' h100α'α hβ0 hβ1 hε0 h100εαβ hNpos
          (by positivity) hSle (by positivity) hTle hsεle htεle hAβεN hstar he_ge
  have hreal : CS + DT ≤ CA + e := by linarith [hdef_e]
  rw [hCSdef, hDTdef, hCAdef, hedef] at hreal
  exact_mod_cast hreal

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.L42TCUT
