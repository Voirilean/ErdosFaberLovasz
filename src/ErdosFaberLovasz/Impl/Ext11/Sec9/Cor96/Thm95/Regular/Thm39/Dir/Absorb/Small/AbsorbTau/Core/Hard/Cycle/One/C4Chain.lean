import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardCycleAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.LowerSuperreg
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.PathSwitch

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `C_4`-Prepared Matching Chain (`EFL_CORE_HARD_CYCLE_ONE`)

Given `T = 2 * N_half + 2` consecutive cluster pairs starting at `j_exit`, builds a
chain of perfect matchings `M_0, ..., M_{T-1}` in `D_avail` together with a
transport map `φ : ℕ → Fin m → V` (bijective from `Fin m` onto `Vc (cycShift hL j_exit r)`
for each `r ≤ T`) such that every path-edge chunk `chunkPairs m q N_half r` is realized
as a vertex-disjoint list of valid `C_4`-slots in `M_r`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.C4Chain

open scoped BigOperators Classical
open Finset
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Impl.Thm39MergeL45.SuperregMerge
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.PathSwitch

section Chunking

/-- Builds up to `q` consecutive pairs `(2*t + off, 2*t + off + 1)` with `t ∈ [base, base + q)`
and `2*t + off + 1 < m`. -/
def pairRange (m off base q : ℕ) : List (Fin m × Fin m) :=
  (List.range q).filterMap fun s =>
    let t := base + s
    if h : 2 * t + off + 1 < m then
      some (⟨2 * t + off, by omega⟩, ⟨2 * t + off + 1, h⟩)
    else none

lemma pairRange_length_le (m off base q : ℕ) :
    (pairRange m off base q).length ≤ q := by
  unfold pairRange
  calc ((List.range q).filterMap _).length ≤ (List.range q).length := List.length_filterMap_le _ _
    _ = q := List.length_range q

lemma mem_pairRange_iff {m off base q : ℕ} {p : Fin m × Fin m} :
    p ∈ pairRange m off base q ↔
      ∃ s < q, p.1.1 = 2 * (base + s) + off ∧ p.2.1 = 2 * (base + s) + off + 1 := by
  unfold pairRange
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, hsome⟩
    rw [List.mem_range] at hs
    dsimp only at hsome
    by_cases h : 2 * (base + s) + off + 1 < m
    · rw [dif_pos h] at hsome
      have hp := Option.some.inj hsome
      subst hp
      exact ⟨s, hs, rfl, rfl⟩
    · rw [dif_neg h] at hsome; cases hsome
  · rintro ⟨s, hs, h1, h2⟩
    refine ⟨s, List.mem_range.mpr hs, ?_⟩
    dsimp only
    have hlt : 2 * (base + s) + off + 1 < m := by rw [← h2]; exact p.2.2
    rw [dif_pos hlt]
    exact congrArg some (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))

lemma pairRange_ne {m off base q : ℕ} {p : Fin m × Fin m}
    (hp : p ∈ pairRange m off base q) : p.1 ≠ p.2 := by
  rcases mem_pairRange_iff.mp hp with ⟨s, _, h1, h2⟩
  intro h; have := congrArg Fin.val h; omega

lemma pairRange_pairwise_disj (m off base q : ℕ) :
    (pairRange m off base q).Pairwise (fun p1 p2 =>
      p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2) := by
  unfold pairRange
  refine List.Pairwise.filterMap _ (fun {s1 s2} hlt p1 hp1 p2 hp2 => ?_) (List.pairwise_lt_range q)
  rw [Option.mem_def] at hp1 hp2
  dsimp only at hp1 hp2
  by_cases h1 : 2 * (base + s1) + off + 1 < m
  · rw [dif_pos h1] at hp1
    by_cases h2 : 2 * (base + s2) + off + 1 < m
    · rw [dif_pos h2] at hp2
      have heq1 := Option.some.inj hp1
      have heq2 := Option.some.inj hp2
      subst heq1; subst heq2
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega
    · rw [dif_neg h2] at hp2; cases hp2
  · rw [dif_neg h1] at hp1; cases hp1

/-- Partition of the `m - 1` path edges on `Fin m` into `2 * N_half + 2` chunks,
with empty guard chunks at `r = 0` and `r = N_half + 1` so adjacent chunks are
completely vertex-disjoint. -/
def chunkPairs (m q N_half : ℕ) (r : Fin (2 * N_half + 2)) : List (Fin m × Fin m) :=
  if r.1 = 0 then []
  else if r.1 ≤ N_half then pairRange m 0 ((r.1 - 1) * q) q
  else if r.1 = N_half + 1 then []
  else pairRange m 1 ((r.1 - (N_half + 2)) * q) q

lemma chunkPairs_zero (m q N_half : ℕ) :
    chunkPairs m q N_half ⟨0, by omega⟩ = [] := by
  simp [chunkPairs]

lemma chunkPairs_length_le (m q N_half : ℕ) (r : Fin (2 * N_half + 2)) :
    (chunkPairs m q N_half r).length ≤ q := by
  unfold chunkPairs
  split_ifs <;> simp [pairRange_length_le]

lemma chunkPairs_ne (m q N_half : ℕ) (r : Fin (2 * N_half + 2))
    {p : Fin m × Fin m} (hp : p ∈ chunkPairs m q N_half r) : p.1 ≠ p.2 := by
  unfold chunkPairs at hp
  split_ifs at hp
  · cases hp
  · exact pairRange_ne hp
  · cases hp
  · exact pairRange_ne hp

lemma chunkPairs_pairwise_disj (m q N_half : ℕ) (r : Fin (2 * N_half + 2)) :
    (chunkPairs m q N_half r).Pairwise (fun p1 p2 =>
      p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2) := by
  unfold chunkPairs
  split_ifs
  · exact List.Pairwise.nil
  · exact pairRange_pairwise_disj _ _ _ _
  · exact List.Pairwise.nil
  · exact pairRange_pairwise_disj _ _ _ _

lemma chunkPairs_adj_disj (m q N_half : ℕ) (r : Fin (2 * N_half + 2))
    (hr : r.1 + 1 < 2 * N_half + 2) :
    ∀ p1 ∈ chunkPairs m q N_half r,
    ∀ p2 ∈ chunkPairs m q N_half ⟨r.1 + 1, hr⟩,
      p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2 := by
  intro p1 hp1 p2 hp2
  unfold chunkPairs at hp1 hp2
  dsimp only at hp2
  by_cases h0 : r.1 = 0
  · rw [if_pos h0] at hp1; cases hp1
  · by_cases h1 : r.1 ≤ N_half
    · rw [if_neg h0, if_pos h1] at hp1
      by_cases hlast : r.1 = N_half
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hp2; cases hp2
      · rw [if_neg (by omega), if_pos (by omega)] at hp2
        rcases mem_pairRange_iff.mp hp1 with ⟨s1, hs1, ha1, hb1⟩
        rcases mem_pairRange_iff.mp hp2 with ⟨s2, hs2, ha2, hb2⟩
        have hsub : r.1 + 1 - 1 = r.1 := by omega
        rw [hsub] at ha2 hb2
        have hmul : (r.1 - 1) * q + q = r.1 * q := by
          have : r.1 - 1 + 1 = r.1 := by omega
          calc (r.1 - 1) * q + q = (r.1 - 1 + 1) * q := by ring
            _ = r.1 * q := by rw [this]
        have hlt : (r.1 - 1) * q + s1 < r.1 * q + s2 := by omega
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;> omega
    · by_cases h2 : r.1 = N_half + 1
      · rw [if_neg h0, if_neg h1, if_pos h2] at hp1; cases hp1
      · rw [if_neg h0, if_neg h1, if_neg h2] at hp1
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hp2
        rcases mem_pairRange_iff.mp hp1 with ⟨s1, hs1, ha1, hb1⟩
        rcases mem_pairRange_iff.mp hp2 with ⟨s2, hs2, ha2, hb2⟩
        have hsub : r.1 + 1 - (N_half + 2) = (r.1 - (N_half + 2)) + 1 := by omega
        rw [hsub, add_mul, one_mul] at ha2 hb2
        have hlt : (r.1 - (N_half + 2)) * q + s1 < (r.1 - (N_half + 2)) * q + q + s2 := by omega
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;> omega

lemma chunkPairs_covers_step {m q N_half : ℕ} (hq : 1 ≤ q) (hm_le : m ≤ N_half * q)
    (i : ℕ) (hi : i + 1 < m) :
    ∃ r : Fin (2 * N_half + 2), (⟨i, by omega⟩, ⟨i + 1, hi⟩) ∈ chunkPairs m q N_half r := by
  by_cases hev : i % 2 = 0
  · set t := i / 2
    have ht2 : 2 * t = i := by omega
    have ht_lt : t < q * N_half := by rw [mul_comm]; omega
    obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, t / q = d := ⟨t / q, rfl⟩
    have hdiv : d < N_half := hd_eq ▸ Nat.div_lt_of_lt_mul ht_lt
    refine ⟨⟨d + 1, by omega⟩, ?_⟩
    unfold chunkPairs; dsimp only
    have hne0 : d + 1 ≠ 0 := by omega
    have hleN : d + 1 ≤ N_half := by omega
    rw [if_neg hne0, if_pos hleN]
    rw [mem_pairRange_iff]
    refine ⟨t % q, Nat.mod_lt t (by omega), ?_, ?_⟩
    · simp only [Nat.add_sub_cancel, Nat.add_zero]
      have := Nat.div_add_mod t q
      have hcomm : d * q + t % q = t := by rw [← hd_eq]; linarith
      omega
    · simp only [Nat.add_sub_cancel, Nat.add_zero]
      have := Nat.div_add_mod t q
      have hcomm : d * q + t % q = t := by rw [← hd_eq]; linarith
      omega
  · set t := i / 2
    have ht2 : 2 * t + 1 = i := by omega
    have ht_lt : t < q * N_half := by rw [mul_comm]; omega
    obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, t / q = d := ⟨t / q, rfl⟩
    have hdiv : d < N_half := hd_eq ▸ Nat.div_lt_of_lt_mul ht_lt
    refine ⟨⟨N_half + 2 + d, by omega⟩, ?_⟩
    unfold chunkPairs; dsimp only
    have hne0 : N_half + 2 + d ≠ 0 := by omega
    have hgtN : ¬ (N_half + 2 + d ≤ N_half) := by omega
    have hneN1 : N_half + 2 + d ≠ N_half + 1 := by omega
    rw [if_neg hne0, if_neg hgtN, if_neg hneN1]
    rw [mem_pairRange_iff]
    refine ⟨t % q, Nat.mod_lt t (by omega), ?_, ?_⟩
    · simp only [Nat.add_sub_cancel_left]
      have := Nat.div_add_mod t q
      have hcomm : d * q + t % q = t := by rw [← hd_eq]; linarith
      omega
    · simp only [Nat.add_sub_cancel_left]
      have := Nat.div_add_mod t q
      have hcomm : d * q + t % q = t := by rw [← hd_eq]; linarith
      omega

end Chunking

section MatchingChain

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `x, y` have at least `(d - ε_low)² |B|` common out-neighbors in `B` within `D_avail`. -/
def HasCommonOut (D_avail : Finset (V × V)) (B : Finset V) (d ε_low : ℝ) (x y : V) : Prop :=
  (d - ε_low) ^ 2 * (B.card : ℝ) ≤
    ((B.filter (fun b => (x, b) ∈ D_avail ∧ (y, b) ∈ D_avail)).card : ℝ)

lemma bad_commonOut_card_lt {ε_low d : ℝ} (hε : 0 < ε_low) (hd : 0 < d) (hεd : 2 * ε_low ≤ d)
    {G : Finset (V × V)} {A B : Finset V}
    (hreg : IsLowerSuperregular ε_low d G A B) (hApos : 0 < A.card) (hBpos : 0 < B.card)
    (x : V) (hx : x ∈ A) :
    ((A.filter (fun y => ¬ HasCommonOut G B d ε_low x y)).card : ℝ) < ε_low * (A.card : ℝ) := by
  let Y : Finset V := B.filter (fun b => (x, b) ∈ G)
  have hY_card : (d - ε_low) * (B.card : ℝ) ≤ (Y.card : ℝ) := by
    have h1 := hreg.2.1 x hx
    rwa [pairArcCard_singleton_left] at h1
  have hY_ge : ε_low * (B.card : ℝ) ≤ (Y.card : ℝ) := by
    have hBp : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hBpos
    nlinarith only [hY_card, hεd, hBp]
  have hY_pos : 0 < Y.card := by
    have hBp : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hBpos
    have : (0 : ℝ) < (Y.card : ℝ) := by nlinarith only [hY_ge, hε, hBp]
    exact_mod_cast this
  have hbad := regular_bad_out_card_lt_lower hε hreg (Finset.Subset.refl A)
    (Finset.filter_subset _ _) hApos hY_pos hY_ge
  have hsub : A.filter (fun y => ¬ HasCommonOut G B d ε_low x y) ⊆
      A.filter (fun y => ((Y.filter (fun b => (y, b) ∈ G)).card : ℝ) < (d - ε_low) * (Y.card : ℝ)) := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyA, hnot⟩
    refine Finset.mem_filter.mpr ⟨hyA, ?_⟩
    have hfilt : Y.filter (fun b => (y, b) ∈ G) = B.filter (fun b => (x, b) ∈ G ∧ (y, b) ∈ G) := by
      ext b; simp only [Y, Finset.mem_filter, and_assoc]
    rw [hfilt]
    unfold HasCommonOut at hnot; push_neg at hnot
    have hdε : 0 ≤ d - ε_low := by linarith
    have hmul : (d - ε_low) ^ 2 * (B.card : ℝ) ≤ (d - ε_low) * (Y.card : ℝ) := by
      calc (d - ε_low) ^ 2 * (B.card : ℝ) = (d - ε_low) * ((d - ε_low) * (B.card : ℝ)) := by ring
        _ ≤ (d - ε_low) * (Y.card : ℝ) := mul_le_mul_of_nonneg_left hY_card hdε
    linarith
  have hle : ((A.filter (fun y => ¬ HasCommonOut G B d ε_low x y)).card : ℝ) ≤
      ((A.filter (fun y => ((Y.filter (fun b => (y, b) ∈ G)).card : ℝ) <
        (d - ε_low) * (Y.card : ℝ))).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  exact lt_of_le_of_lt hle hbad

/-- Restricting a lower-superregular pair `(A, B)` to large subsets `(A', B')` with
`|A \ A'|, |B \ B'| ≤ (d / 4) m` preserves lower superregularity with `(2 * ε_low, d / 2)`. -/
lemma lowerSuperreg_sub_subset {ε_low d : ℝ} {m : ℕ}
    (hε : 0 < ε_low) (hd : 0 < d) (hd1 : d < 1) (hεd : 8 * ε_low ≤ d) (hm : 1 ≤ m)
    {G : Finset (V × V)} {A B A' B' : Finset V}
    (hA : A.card = m) (hB : B.card = m)
    (hA'sub : A' ⊆ A) (hB'sub : B' ⊆ B)
    (hA'card : ((m - A'.card : ℕ) : ℝ) ≤ (d / 4) * (m : ℝ))
    (hB'card : ((m - B'.card : ℕ) : ℝ) ≤ (d / 4) * (m : ℝ))
    (hreg : IsLowerSuperregular ε_low d G A B) :
    IsLowerSuperregular (2 * ε_low) (d / 2) G A' B' := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hA'le : A'.card ≤ m := by rw [← hA]; exact Finset.card_le_card hA'sub
  have hB'le : B'.card ≤ m := by rw [← hB]; exact Finset.card_le_card hB'sub
  have hA'ge : (1 / 2 : ℝ) * (m : ℝ) ≤ (A'.card : ℝ) := by
    have hsub : ((m - A'.card : ℕ) : ℝ) = (m : ℝ) - (A'.card : ℝ) := Nat.cast_sub hA'le
    nlinarith only [hA'card, hsub, hd1, hm_pos]
  have hB'ge : (1 / 2 : ℝ) * (m : ℝ) ≤ (B'.card : ℝ) := by
    have hsub : ((m - B'.card : ℕ) : ℝ) = (m : ℝ) - (B'.card : ℝ) := Nat.cast_sub hB'le
    nlinarith only [hB'card, hsub, hd1, hm_pos]
  refine ⟨?_, ?_, ?_⟩
  · intro X Y hXA' hYB' hX hY
    have hX' : ε_low * (A.card : ℝ) ≤ (X.card : ℝ) := by rw [hA]; nlinarith only [hX, hA'ge, hε]
    have hY' : ε_low * (B.card : ℝ) ≤ (Y.card : ℝ) := by rw [hB]; nlinarith only [hY, hB'ge, hε]
    have h1 := hreg.1 X Y (hXA'.trans hA'sub) (hYB'.trans hB'sub) hX' hY'
    linarith
  · intro a ha
    have h1 := hreg.2.1 a (hA'sub ha)
    rw [hB, pairArcCard_singleton_left] at h1
    rw [pairArcCard_singleton_left]
    have hsub : B.filter (fun b => (a, b) ∈ G) ⊆ B'.filter (fun b => (a, b) ∈ G) ∪ (B \ B') := by
      intro b hb; rcases Finset.mem_filter.mp hb with ⟨hbB, hab⟩
      by_cases hb' : b ∈ B'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb', hab⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hbB, hb'⟩)
    have hle : (B.filter (fun b => (a, b) ∈ G)).card ≤
        (B'.filter (fun b => (a, b) ∈ G)).card + (m - B'.card) := by
      have hcard : (B \ B').card = m - B'.card := by rw [Finset.card_sdiff hB'sub, hB]
      rw [← hcard]; exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hleR : ((B.filter (fun b => (a, b) ∈ G)).card : ℝ) ≤
        ((B'.filter (fun b => (a, b) ∈ G)).card : ℝ) + ((m - B'.card : ℕ) : ℝ) := by exact_mod_cast hle
    have hB'leR : (B'.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hB'le
    nlinarith only [h1, hleR, hB'card, hB'leR, hε, hεd, hm_pos]
  · intro b hb
    have h1 := hreg.2.2 b (hB'sub hb)
    rw [hA, pairArcCard_singleton_right] at h1
    rw [pairArcCard_singleton_right]
    have hsub : A.filter (fun a => (a, b) ∈ G) ⊆ A'.filter (fun a => (a, b) ∈ G) ∪ (A \ A') := by
      intro a ha; rcases Finset.mem_filter.mp ha with ⟨haA, hab⟩
      by_cases ha' : a ∈ A'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha', hab⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨haA, ha'⟩)
    have hle : (A.filter (fun a => (a, b) ∈ G)).card ≤
        (A'.filter (fun a => (a, b) ∈ G)).card + (m - A'.card) := by
      have hcard : (A \ A').card = m - A'.card := by rw [Finset.card_sdiff hA'sub, hA]
      rw [← hcard]; exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hleR : ((A.filter (fun a => (a, b) ∈ G)).card : ℝ) ≤
        ((A'.filter (fun a => (a, b) ∈ G)).card : ℝ) + ((m - A'.card : ℕ) : ℝ) := by exact_mod_cast hle
    have hA'leR : (A'.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hA'le
    nlinarith only [h1, hleR, hA'card, hA'leR, hε, hεd, hm_pos]

/-- Single-step `C_4`-prepared matching: builds a bijection `M : A ≃ B` in `D_avail`
realizing `curPairs` as `C_4`-slots of `M` and preparing `nextPairs` to have large
common out-neighborhoods in `C`. -/
theorem build_c4_prep_matching {ε_low d : ℝ} {m q : ℕ}
    (hε : 0 < ε_low) (hd : 0 < d) (hd1 : d < 1)
    (hεd : 40 * ε_low ≤ d) (hm_pos : 1 ≤ m)
    (hq_bd : (4 * q : ℝ) ≤ (d * d / 4) * (m : ℝ))
    (hm_d2 : 16 / (d * d) ≤ (m : ℝ))
    {D_avail : Finset (V × V)} {A B C : Finset V}
    (hA : A.card = m) (hB : B.card = m) (hC : C.card = m)
    (hregAB : IsLowerSuperregular ε_low d D_avail A B)
    (hregBC : IsLowerSuperregular ε_low d D_avail B C)
    (curPairs nextPairs : List (V × V))
    (hcur_len : curPairs.length ≤ q) (hnext_len : nextPairs.length ≤ q)
    (hcur_mem : ∀ p ∈ curPairs, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2 ∧ HasCommonOut D_avail B d ε_low p.1 p.2)
    (hnext_mem : ∀ p ∈ nextPairs, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2)
    (hcur_pw : curPairs.Pairwise (fun p1 p2 => p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2))
    (hnext_pw : nextPairs.Pairwise (fun p1 p2 => p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2))
    (hcur_next_disj : ∀ p1 ∈ curPairs, ∀ p2 ∈ nextPairs,
      p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2) :
    ∃ M : {a // a ∈ A} ≃ {b // b ∈ B},
      (∀ a : {a // a ∈ A}, (a.1, (M a).1) ∈ D_avail) ∧
      (∀ (p : V × V) (hp : p ∈ curPairs),
        (p.1, (M ⟨p.2, (hcur_mem p hp).2.1⟩).1) ∈ D_avail ∧
        (p.2, (M ⟨p.1, (hcur_mem p hp).1⟩).1) ∈ D_avail) ∧
      (∀ (p : V × V) (hp : p ∈ nextPairs),
        HasCommonOut D_avail C d ε_low
          (M ⟨p.1, (hnext_mem p hp).1⟩).1 (M ⟨p.2, (hnext_mem p hp).2.1⟩).1) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hdd_pos : 0 < d * d := by positivity
  have h2_le_d2m : (2 : ℝ) ≤ (d * d / 8) * (m : ℝ) := by
    have h1 : 16 ≤ (m : ℝ) * (d * d) := (div_le_iff₀ hdd_pos).mp hm_d2
    linarith
  have hd2_le_d : d * d ≤ d := by nlinarith only [hd, hd1]
  -- Step 1: greedily assign `curPairs` to pairwise distinct common out-neighbors in `B`
  have hstep1 : ∀ (ls : List (V × V)),
      ls.length ≤ q →
      (∀ p ∈ ls, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2 ∧ HasCommonOut D_avail B d ε_low p.1 p.2) →
      ls.Pairwise (fun p1 p2 => p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2) →
      ∃ (dom : Finset V) (ran : Finset V) (f : V → V),
        dom ⊆ A ∧ ran ⊆ B ∧ dom.card = 2 * ls.length ∧ ran.card = 2 * ls.length ∧
        (∀ x ∈ dom, f x ∈ ran ∧ (x, f x) ∈ D_avail) ∧
        (∀ x ∈ dom, ∀ y ∈ dom, f x = f y → x = y) ∧
        (∀ x, x ∈ dom ↔ ∃ p ∈ ls, x = p.1 ∨ x = p.2) ∧
        (∀ p ∈ ls, (p.1, f p.2) ∈ D_avail ∧ (p.2, f p.1) ∈ D_avail) := by
    intro ls
    induction ls with
    | nil =>
      intro _ _ _
      exact ⟨∅, ∅, id, Finset.empty_subset _, Finset.empty_subset _, rfl, rfl,
        fun _ h => absurd h (Finset.not_mem_empty _),
        fun _ h => absurd h (Finset.not_mem_empty _),
        by simp, fun _ h => by cases h⟩
    | cons p tl ih =>
      intro hlen hmem hpw
      rcases List.pairwise_cons.mp hpw with ⟨hp_tl, htl_pw⟩
      rcases ih (by simp at hlen; omega) (fun x hx => hmem x (List.mem_cons_of_mem p hx)) htl_pw with
        ⟨dom, ran, f, hdomA, hranB, hdomC, hranC, hf_mem, hf_inj, hdom_iff, htl_c4⟩
      have hp := hmem p (List.mem_cons_self p tl)
      have hp1_not : p.1 ∉ dom := by
        rw [hdom_iff]; rintro ⟨q', hq', h | h⟩
        · exact (hp_tl q' hq').1 h
        · exact (hp_tl q' hq').2.1 h
      have hp2_not : p.2 ∉ dom := by
        rw [hdom_iff]; rintro ⟨q', hq', h | h⟩
        · exact (hp_tl q' hq').2.2.1 h
        · exact (hp_tl q' hq').2.2.2 h
      let Cand : Finset V := (B.filter (fun b => (p.1, b) ∈ D_avail ∧ (p.2, b) ∈ D_avail)) \ ran
      have hCand_ge : (2 : ℝ) ≤ (Cand.card : ℝ) := by
        have hco := hp.2.2.2
        unfold HasCommonOut at hco; rw [hB] at hco
        have hdiff : (B.filter (fun b => (p.1, b) ∈ D_avail ∧ (p.2, b) ∈ D_avail)).card ≤
            Cand.card + ran.card := by
          have hsub : B.filter (fun b => (p.1, b) ∈ D_avail ∧ (p.2, b) ∈ D_avail) ⊆ Cand ∪ ran := by
            intro b hb; by_cases hr : b ∈ ran
            · exact Finset.mem_union_right _ hr
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb, hr⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hdiffR : ((B.filter (fun b => (p.1, b) ∈ D_avail ∧ (p.2, b) ∈ D_avail)).card : ℝ) ≤
            (Cand.card : ℝ) + (ran.card : ℝ) := by exact_mod_cast hdiff
        have hranR : (ran.card : ℝ) ≤ (2 * q : ℝ) := by
          have : ran.card ≤ 2 * q := by simp at hlen; omega
          exact_mod_cast this
        have hsq : (d * d / 2) * (m : ℝ) ≤ (d - ε_low) ^ 2 * (m : ℝ) := by
          have : d * d / 2 ≤ (d - ε_low) ^ 2 := by nlinarith only [hε, hd, hεd]
          exact mul_le_mul_of_nonneg_right this hmR.le
        nlinarith only [hco, hdiffR, hranR, hsq, hq_bd, h2_le_d2m]
      have hCand2 : 2 ≤ Cand.card := by exact_mod_cast hCand_ge
      rcases Finset.one_lt_card.mp (by omega : 1 < Cand.card) with ⟨b1, hb1, b2, hb2, hb12⟩
      rcases Finset.mem_sdiff.mp hb1 with ⟨hb1_f, hb1_not⟩
      rcases Finset.mem_filter.mp hb1_f with ⟨hb1B, hp1b1, hp2b1⟩
      rcases Finset.mem_sdiff.mp hb2 with ⟨hb2_f, hb2_not⟩
      rcases Finset.mem_filter.mp hb2_f with ⟨hb2B, hp1b2, hp2b2⟩
      let dom' := insert p.1 (insert p.2 dom)
      let ran' := insert b1 (insert b2 ran)
      let f' : V → V := fun x => if x = p.1 then b1 else if x = p.2 then b2 else f x
      refine ⟨dom', ran', f', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Finset.insert_subset hp.1 (Finset.insert_subset hp.2.1 hdomA)
      · exact Finset.insert_subset hb1B (Finset.insert_subset hb2B hranB)
      · rw [Finset.card_insert_of_not_mem (by simp [hp.2.2.1, hp1_not]),
            Finset.card_insert_of_not_mem hp2_not, hdomC]; simp; omega
      · rw [Finset.card_insert_of_not_mem (by simp [hb12, hb1_not]),
            Finset.card_insert_of_not_mem hb2_not, hranC]; simp; omega
      · intro x hx
        simp only [dom', Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · simp only [f', ↓reduceIte]; exact ⟨by simp [ran'], hp1b1⟩
        · simp only [f', if_neg hp.2.2.1.symm, ↓reduceIte]; exact ⟨by simp [ran'], hp2b2⟩
        · have hx1 : x ≠ p.1 := fun h => hp1_not (h ▸ hx)
          have hx2 : x ≠ p.2 := fun h => hp2_not (h ▸ hx)
          simp only [f', if_neg hx1, if_neg hx2]
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hf_mem x hx).1), (hf_mem x hx).2⟩
      · intro x hx y hy hxy
        simp only [dom', Finset.mem_insert] at hx hy
        rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
        · rfl
        · simp only [f', ↓reduceIte, if_neg hp.2.2.1.symm] at hxy; exact absurd hxy hb12
        · have hy1 : y ≠ p.1 := fun h => hp1_not (h ▸ hy)
          have hy2 : y ≠ p.2 := fun h => hp2_not (h ▸ hy)
          simp only [f', ↓reduceIte, if_neg hy1, if_neg hy2] at hxy
          exact absurd (hxy ▸ (hf_mem y hy).1) hb1_not
        · simp only [f', ↓reduceIte, if_neg hp.2.2.1.symm] at hxy; exact absurd hxy.symm hb12
        · rfl
        · have hy1 : y ≠ p.1 := fun h => hp1_not (h ▸ hy)
          have hy2 : y ≠ p.2 := fun h => hp2_not (h ▸ hy)
          simp only [f', if_neg hp.2.2.1.symm, ↓reduceIte, if_neg hy1, if_neg hy2] at hxy
          exact absurd (hxy ▸ (hf_mem y hy).1) hb2_not
        · have hx1 : x ≠ p.1 := fun h => hp1_not (h ▸ hx)
          have hx2 : x ≠ p.2 := fun h => hp2_not (h ▸ hx)
          simp only [f', ↓reduceIte, if_neg hx1, if_neg hx2] at hxy
          exact absurd (hxy.symm ▸ (hf_mem x hx).1) hb1_not
        · have hx1 : x ≠ p.1 := fun h => hp1_not (h ▸ hx)
          have hx2 : x ≠ p.2 := fun h => hp2_not (h ▸ hx)
          simp only [f', if_neg hp.2.2.1.symm, ↓reduceIte, if_neg hx1, if_neg hx2] at hxy
          exact absurd (hxy.symm ▸ (hf_mem x hx).1) hb2_not
        · have hx1 : x ≠ p.1 := fun h => hp1_not (h ▸ hx)
          have hx2 : x ≠ p.2 := fun h => hp2_not (h ▸ hx)
          have hy1 : y ≠ p.1 := fun h => hp1_not (h ▸ hy)
          have hy2 : y ≠ p.2 := fun h => hp2_not (h ▸ hy)
          simp only [f', if_neg hx1, if_neg hx2, if_neg hy1, if_neg hy2] at hxy
          exact hf_inj x hx y hy hxy
      · intro x; simp only [dom', Finset.mem_insert, List.mem_cons, hdom_iff]
        constructor
        · rintro (rfl | rfl | ⟨q', hq', h⟩)
          · exact ⟨p, Or.inl rfl, Or.inl rfl⟩
          · exact ⟨p, Or.inl rfl, Or.inr rfl⟩
          · exact ⟨q', Or.inr hq', h⟩
        · rintro ⟨q', rfl | hq', h | h⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨q', hq', Or.inl h⟩)
          · exact Or.inr (Or.inr ⟨q', hq', Or.inr h⟩)
      · intro q' hq'
        rcases List.mem_cons.mp hq' with rfl | hq'
        · simp only [f', ↓reduceIte, if_neg hp.2.2.1.symm]; exact ⟨hp1b2, hp2b1⟩
        · have hne := hp_tl q' hq'
          simp only [f', if_neg hne.1.symm, if_neg hne.2.1.symm, if_neg hne.2.2.1.symm,
            if_neg hne.2.2.2.symm]
          exact htl_c4 q' hq'
  rcases hstep1 curPairs hcur_len hcur_mem hcur_pw with
    ⟨dom1, ran1, f1, hdom1A, hran1B, hdom1C, hran1C, hf1_mem, hf1_inj, hdom1_iff, hcur_c4⟩
  -- Step 2: greedily assign `nextPairs` to pairwise distinct pairs `(b1, b2)` with `HasCommonOut` in `C`
  have hstep2 : ∀ (ls : List (V × V)),
      ls.length ≤ q →
      (∀ p ∈ ls, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2) →
      ls.Pairwise (fun p1 p2 => p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2) →
      (∀ p ∈ ls, p.1 ∉ dom1 ∧ p.2 ∉ dom1) →
      ∃ (dom : Finset V) (ran : Finset V) (f : V → V),
        dom1 ⊆ dom ∧ ran1 ⊆ ran ∧ dom ⊆ A ∧ ran ⊆ B ∧
        dom.card = dom1.card + 2 * ls.length ∧ ran.card = ran1.card + 2 * ls.length ∧
        (∀ x, x ∈ dom ↔ x ∈ dom1 ∨ ∃ p ∈ ls, x = p.1 ∨ x = p.2) ∧
        (∀ x ∈ dom1, f x = f1 x) ∧
        (∀ x ∈ dom, f x ∈ ran ∧ (x, f x) ∈ D_avail) ∧
        (∀ x ∈ dom, ∀ y ∈ dom, f x = f y → x = y) ∧
        (∀ p ∈ ls, HasCommonOut D_avail C d ε_low (f p.1) (f p.2)) := by
    intro ls
    induction ls with
    | nil =>
      intro _ _ _ _
      exact ⟨dom1, ran1, f1, Finset.Subset.refl _, Finset.Subset.refl _, hdom1A, hran1B,
        by simp, by simp, by simp, fun _ _ => rfl, hf1_mem, hf1_inj, fun _ h => by cases h⟩
    | cons p tl ih =>
      intro hlen hmem hpw hnot1
      rcases List.pairwise_cons.mp hpw with ⟨hp_tl, htl_pw⟩
      rcases ih (by simp at hlen; omega) (fun x hx => hmem x (List.mem_cons_of_mem p hx))
          htl_pw (fun x hx => hnot1 x (List.mem_cons_of_mem p hx)) with
        ⟨dom, ran, f, hdom1_sub, hran1_sub, hdomA, hranB, hdomC, hranC, hdom_iff,
          hf_eq1, hf_mem, hf_inj, htl_co⟩
      have hp := hmem p (List.mem_cons_self p tl)
      have hp_ne : p.1 ≠ p.2 := hp.2.2
      have hp_not1 := hnot1 p (List.mem_cons_self p tl)
      have hp1_not : p.1 ∉ dom := by
        rw [hdom_iff]; rintro (h | ⟨q', hq', h | h⟩)
        · exact hp_not1.1 h
        · exact (hp_tl q' hq').1 h
        · exact (hp_tl q' hq').2.1 h
      have hp2_not : p.2 ∉ dom := by
        rw [hdom_iff]; rintro (h | ⟨q', hq', h | h⟩)
        · exact hp_not1.2 h
        · exact (hp_tl q' hq').2.2.1 h
        · exact (hp_tl q' hq').2.2.2 h
      have hran_le : (ran.card : ℝ) ≤ (4 * q : ℝ) := by
        have : ran.card ≤ 4 * q := by simp at hlen; omega
        exact_mod_cast this
      let Cand1 : Finset V := (B.filter (fun b => (p.1, b) ∈ D_avail)) \ ran
      have hCand1_pos : 0 < Cand1.card := by
        have hdeg := hregAB.2.1 p.1 hp.1
        rw [hB, pairArcCard_singleton_left] at hdeg
        have hle : (B.filter (fun b => (p.1, b) ∈ D_avail)).card ≤ Cand1.card + ran.card := by
          have hsub : B.filter (fun b => (p.1, b) ∈ D_avail) ⊆ Cand1 ∪ ran := by
            intro b hb; by_cases hr : b ∈ ran
            · exact Finset.mem_union_right _ hr
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb, hr⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hleR : ((B.filter (fun b => (p.1, b) ∈ D_avail)).card : ℝ) ≤
            (Cand1.card : ℝ) + (ran.card : ℝ) := by exact_mod_cast hle
        have hposR : (0 : ℝ) < (Cand1.card : ℝ) := by
          nlinarith only [hdeg, hleR, hran_le, hq_bd, hd2_le_d, hε, hεd, hmR]
        exact_mod_cast hposR
      rcases Finset.card_pos.mp hCand1_pos with ⟨b1, hb1⟩
      rcases Finset.mem_sdiff.mp hb1 with ⟨hb1_f, hb1_not⟩
      rcases Finset.mem_filter.mp hb1_f with ⟨hb1B, hp1b1⟩
      let Bad : Finset V := B.filter (fun b => ¬ HasCommonOut D_avail C d ε_low b1 b)
      have hBad_lt : (Bad.card : ℝ) < ε_low * (m : ℝ) := by
        have h := bad_commonOut_card_lt hε hd (by linarith) hregBC
          (by rw [hB]; omega) (by rw [hC]; omega) b1 hb1B
        rwa [hB] at h
      let Cand2 : Finset V :=
        ((B.filter (fun b => (p.2, b) ∈ D_avail)) \ (insert b1 ran)) \ Bad
      have hCand2_pos : 0 < Cand2.card := by
        have hdeg := hregAB.2.1 p.2 hp.2.1
        rw [hB, pairArcCard_singleton_left] at hdeg
        have hsub : B.filter (fun b => (p.2, b) ∈ D_avail) ⊆ Cand2 ∪ insert b1 ran ∪ Bad := by
          intro b hb
          by_cases hbad : b ∈ Bad
          · exact Finset.mem_union_right _ hbad
          · by_cases hr : b ∈ insert b1 ran
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hb, hr⟩, hbad⟩))
        have hle : (B.filter (fun b => (p.2, b) ∈ D_avail)).card ≤
            Cand2.card + (ran.card + 1) + Bad.card := by
          calc (B.filter (fun b => (p.2, b) ∈ D_avail)).card
              ≤ (Cand2 ∪ insert b1 ran ∪ Bad).card := Finset.card_le_card hsub
            _ ≤ (Cand2 ∪ insert b1 ran).card + Bad.card := Finset.card_union_le _ _
            _ ≤ Cand2.card + (insert b1 ran).card + Bad.card := by
                gcongr; exact Finset.card_union_le _ _
            _ ≤ Cand2.card + (ran.card + 1) + Bad.card := by
                gcongr; exact Finset.card_insert_le _ _
        have hleR : ((B.filter (fun b => (p.2, b) ∈ D_avail)).card : ℝ) ≤
            (Cand2.card : ℝ) + ((ran.card : ℝ) + 1) + (Bad.card : ℝ) := by exact_mod_cast hle
        have hposR : (0 : ℝ) < (Cand2.card : ℝ) := by
          nlinarith only [hdeg, hleR, hran_le, hq_bd, hd2_le_d, hBad_lt, hε, hεd, hmR, h2_le_d2m]
        exact_mod_cast hposR
      rcases Finset.card_pos.mp hCand2_pos with ⟨b2, hb2⟩
      rcases Finset.mem_sdiff.mp hb2 with ⟨hb2_1, hb2_notBad⟩
      rcases Finset.mem_sdiff.mp hb2_1 with ⟨hb2_f, hb2_notRan1⟩
      rcases Finset.mem_filter.mp hb2_f with ⟨hb2B, hp2b2⟩
      have hb2_ne1 : b2 ≠ b1 := fun h => hb2_notRan1 (h ▸ Finset.mem_insert_self _ _)
      have hb2_not : b2 ∉ ran := fun h => hb2_notRan1 (Finset.mem_insert_of_mem h)
      have hb12_co : HasCommonOut D_avail C d ε_low b1 b2 := by
        by_contra hnot
        exact hb2_notBad (Finset.mem_filter.mpr ⟨hb2B, hnot⟩)
      let dom' := insert p.1 (insert p.2 dom)
      let ran' := insert b1 (insert b2 ran)
      let f' : V → V := fun x => if x = p.1 then b1 else if x = p.2 then b2 else f x
      refine ⟨dom', ran', f', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hdom1_sub.trans (Finset.subset_insert _ _ |>.trans (Finset.subset_insert _ _))
      · exact hran1_sub.trans (Finset.subset_insert _ _ |>.trans (Finset.subset_insert _ _))
      · exact Finset.insert_subset hp.1 (Finset.insert_subset hp.2.1 hdomA)
      · exact Finset.insert_subset hb1B (Finset.insert_subset hb2B hranB)
      · rw [Finset.card_insert_of_not_mem (by simp [hp_ne, hp1_not]),
            Finset.card_insert_of_not_mem hp2_not, hdomC]; simp; omega
      · rw [Finset.card_insert_of_not_mem (by simp [hb2_ne1.symm, hb1_not]),
            Finset.card_insert_of_not_mem hb2_not, hranC]; simp; omega
      · intro x; simp only [dom', Finset.mem_insert, List.mem_cons, hdom_iff]
        constructor
        · rintro (rfl | rfl | h | ⟨q', hq', h⟩)
          · exact Or.inr ⟨p, Or.inl rfl, Or.inl rfl⟩
          · exact Or.inr ⟨p, Or.inl rfl, Or.inr rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨q', Or.inr hq', h⟩
        · rintro (h | ⟨q', rfl | hq', h | h⟩)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr ⟨q', hq', Or.inl h⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨q', hq', Or.inr h⟩))
      · intro x hx
        have hx1 : x ≠ p.1 := fun h => hp_not1.1 (h ▸ hx)
        have hx2 : x ≠ p.2 := fun h => hp_not1.2 (h ▸ hx)
        simp only [f', if_neg hx1, if_neg hx2]; exact hf_eq1 x hx
      · intro x hx
        simp only [dom', Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · simp only [f', ↓reduceIte]; exact ⟨by simp [ran'], hp1b1⟩
        · simp only [f', if_neg hp_ne.symm, ↓reduceIte]; exact ⟨by simp [ran'], hp2b2⟩
        · have hx1 : x ≠ p.1 := fun h => hp1_not (h ▸ hx)
          have hx2 : x ≠ p.2 := fun h => hp2_not (h ▸ hx)
          simp only [f', if_neg hx1, if_neg hx2]
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hf_mem x hx).1), (hf_mem x hx).2⟩
      · intro x hx y hy hxy
        simp only [dom', Finset.mem_insert] at hx hy
        rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
        · rfl
        · simp only [f', ↓reduceIte, if_neg hp_ne.symm] at hxy; exact absurd hxy hb2_ne1.symm
        · have hy1 : y ≠ p.1 := fun h => hp1_not (h ▸ hy)
          have hy2 : y ≠ p.2 := fun h => hp2_not (h ▸ hy)
          simp only [f', ↓reduceIte, if_neg hy1, if_neg hy2] at hxy
          exact absurd (hxy ▸ (hf_mem y hy).1) hb1_not
        · simp only [f', ↓reduceIte, if_neg hp_ne.symm] at hxy; exact absurd hxy hb2_ne1
        · rfl
        · have hy1 : y ≠ p.1 := fun h => hp1_not (h ▸ hy)
          have hy2 : y ≠ p.2 := fun h => hp2_not (h ▸ hy)
          simp only [f', if_neg hp_ne.symm, ↓reduceIte, if_neg hy1, if_neg hy2] at hxy
          exact absurd (hxy ▸ (hf_mem y hy).1) hb2_not
        · have hx1 : x ≠ p.1 := fun h => hp1_not (h ▸ hx)
          have hx2 : x ≠ p.2 := fun h => hp2_not (h ▸ hx)
          simp only [f', ↓reduceIte, if_neg hx1, if_neg hx2] at hxy
          exact absurd (hxy.symm ▸ (hf_mem x hx).1) hb1_not
        · have hx1 : x ≠ p.1 := fun h => hp1_not (h ▸ hx)
          have hx2 : x ≠ p.2 := fun h => hp2_not (h ▸ hx)
          simp only [f', if_neg hp_ne.symm, ↓reduceIte, if_neg hx1, if_neg hx2] at hxy
          exact absurd (hxy.symm ▸ (hf_mem x hx).1) hb2_not
        · have hx1 : x ≠ p.1 := fun h => hp1_not (h ▸ hx)
          have hx2 : x ≠ p.2 := fun h => hp2_not (h ▸ hx)
          have hy1 : y ≠ p.1 := fun h => hp1_not (h ▸ hy)
          have hy2 : y ≠ p.2 := fun h => hp2_not (h ▸ hy)
          simp only [f', if_neg hx1, if_neg hx2, if_neg hy1, if_neg hy2] at hxy
          exact hf_inj x hx y hy hxy
      · intro q' hq'
        rcases List.mem_cons.mp hq' with rfl | hq'
        · simp only [f', ↓reduceIte, if_neg hp_ne.symm]; exact hb12_co
        · have hne := hp_tl q' hq'
          simp only [f', if_neg hne.1.symm, if_neg hne.2.1.symm, if_neg hne.2.2.1.symm,
            if_neg hne.2.2.2.symm]
          exact htl_co q' hq'
  have hnext_not1 : ∀ p ∈ nextPairs, p.1 ∉ dom1 ∧ p.2 ∉ dom1 := by
    intro p hp
    constructor <;> rw [hdom1_iff] <;> rintro ⟨q', hq', h | h⟩
    · exact (hcur_next_disj q' hq' p hp).1 h.symm
    · exact (hcur_next_disj q' hq' p hp).2.2.1 h.symm
    · exact (hcur_next_disj q' hq' p hp).2.1 h.symm
    · exact (hcur_next_disj q' hq' p hp).2.2.2 h.symm
  rcases hstep2 nextPairs hnext_len hnext_mem hnext_pw hnext_not1 with
    ⟨dom, ran, f, hdom1_sub, hran1_sub, hdomA, hranB, hdomC, hranC, hdom_iff,
      hf_eq1, hf_mem, hf_inj, hnext_co⟩
  -- Step 3: complete `(A \ dom, B \ ran)` to a perfect matching via Hall
  let A' := A \ dom
  let B' := B \ ran
  have hdom_le_4q : dom.card ≤ 4 * q := by omega
  have hran_eq_dom : ran.card = dom.card := by omega
  have hA'_card : A'.card = m - dom.card := by rw [Finset.card_sdiff hdomA, hA]
  have hB'_card : B'.card = m - dom.card := by rw [Finset.card_sdiff hranB, hB, hran_eq_dom]
  have hdom_le_m : dom.card ≤ m := by rw [← hA]; exact Finset.card_le_card hdomA
  have hsub_bd : ((m - A'.card : ℕ) : ℝ) ≤ (d / 4) * (m : ℝ) := by
    have heq : m - A'.card = dom.card := by omega
    rw [heq]
    have h1 : (dom.card : ℝ) ≤ (4 * q : ℝ) := by exact_mod_cast hdom_le_4q
    nlinarith only [h1, hq_bd, hd2_le_d, hmR]
  have hsub_bdB : ((m - B'.card : ℕ) : ℝ) ≤ (d / 4) * (m : ℝ) := by
    rwa [hB'_card, ← hA'_card]
  have hreg' : IsLowerSuperregular (2 * ε_low) (d / 2) D_avail A' B' :=
    lowerSuperreg_sub_subset hε hd hd1 (by linarith) hm_pos hA hB
      Finset.sdiff_subset Finset.sdiff_subset hsub_bd hsub_bdB hregAB
  have hA'_pos : 1 ≤ A'.card := by
    have h1 : ((m - A'.card : ℕ) : ℝ) ≤ (d / 4) * (m : ℝ) := hsub_bd
    have hA'le : A'.card ≤ m := by omega
    have hcast : ((m - A'.card : ℕ) : ℝ) = (m : ℝ) - (A'.card : ℝ) := Nat.cast_sub hA'le
    have hposR : (0 : ℝ) < (A'.card : ℝ) := by nlinarith only [h1, hcast, hd1, hmR]
    exact_mod_cast hposR
  rcases exists_perfectMatching_of_lowerSuperregular (by linarith) (by linarith) (by linarith)
      hA'_pos rfl (hB'_card.trans hA'_card.symm) hreg' with ⟨e', he'⟩
  let toFun : {a // a ∈ A} → {b // b ∈ B} := fun a =>
    if ha : a.1 ∈ dom then ⟨f a.1, hranB (hf_mem a.1 ha).1⟩
    else ⟨(e' ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩).1,
      Finset.sdiff_subset (e' ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩).2⟩
  have hinj : Function.Injective toFun := by
    intro x y hxy
    dsimp only [toFun] at hxy
    split_ifs at hxy with hx hy hy
    · exact Subtype.ext (hf_inj x.1 hx y.1 hy (congrArg Subtype.val hxy))
    · exfalso
      have h1 : f x.1 ∈ ran := (hf_mem x.1 hx).1
      have h2 := (Finset.mem_sdiff.mp (e' ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).2).2
      exact h2 (congrArg Subtype.val hxy ▸ h1)
    · exfalso
      have h1 : f y.1 ∈ ran := (hf_mem y.1 hy).1
      have h2 := (Finset.mem_sdiff.mp (e' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).2).2
      exact h2 ((congrArg Subtype.val hxy).symm ▸ h1)
    · have hval : (e' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).1 =
          (e' ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).1 := by
        simpa using congrArg Subtype.val hxy
      have hsub : e' ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩ =
          e' ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩ := Subtype.ext hval
      have hx'y' := e'.injective hsub
      exact Subtype.ext (by simpa using congrArg Subtype.val hx'y')
  have hbij : Function.Bijective toFun :=
    (Fintype.bijective_iff_injective_and_card toFun).mpr
      ⟨hinj, by simp only [Fintype.card_coe, hA, hB]⟩
  let M : {a // a ∈ A} ≃ {b // b ∈ B} := Equiv.ofBijective toFun hbij
  refine ⟨M, ?_, ?_, ?_⟩
  · intro a
    change (a.1, (toFun a).1) ∈ D_avail
    dsimp only [toFun]
    split_ifs with ha
    · exact (hf_mem a.1 ha).2
    · exact he' ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩
  · intro p hp
    have hp1_dom1 : p.1 ∈ dom1 := (hdom1_iff p.1).mpr ⟨p, hp, Or.inl rfl⟩
    have hp2_dom1 : p.2 ∈ dom1 := (hdom1_iff p.2).mpr ⟨p, hp, Or.inr rfl⟩
    have hM1 : (M ⟨p.1, (hcur_mem p hp).1⟩).1 = f1 p.1 := by
      change (toFun ⟨p.1, (hcur_mem p hp).1⟩).1 = f1 p.1
      dsimp only [toFun]; rw [dif_pos (hdom1_sub hp1_dom1)]; exact hf_eq1 p.1 hp1_dom1
    have hM2 : (M ⟨p.2, (hcur_mem p hp).2.1⟩).1 = f1 p.2 := by
      change (toFun ⟨p.2, (hcur_mem p hp).2.1⟩).1 = f1 p.2
      dsimp only [toFun]; rw [dif_pos (hdom1_sub hp2_dom1)]; exact hf_eq1 p.2 hp2_dom1
    rw [hM1, hM2]
    exact hcur_c4 p hp
  · intro p hp
    have hp1_dom : p.1 ∈ dom := (hdom_iff p.1).mpr (Or.inr ⟨p, hp, Or.inl rfl⟩)
    have hp2_dom : p.2 ∈ dom := (hdom_iff p.2).mpr (Or.inr ⟨p, hp, Or.inr rfl⟩)
    have hM1 : (M ⟨p.1, (hnext_mem p hp).1⟩).1 = f p.1 := by
      change (toFun ⟨p.1, (hnext_mem p hp).1⟩).1 = f p.1
      dsimp only [toFun]; rw [dif_pos hp1_dom]
    have hM2 : (M ⟨p.2, (hnext_mem p hp).2.1⟩).1 = f p.2 := by
      change (toFun ⟨p.2, (hnext_mem p hp).2.1⟩).1 = f p.2
      dsimp only [toFun]; rw [dif_pos hp2_dom]
    rw [hM1, hM2]
    exact hnext_co p hp

/-- Builds the full `T = 2 * N_half + 2` chain of `C_4`-prepared matchings starting at `j_exit`.
Represented via a non-dependent transport map `φ : ℕ → Fin m → V` to keep typechecking fast. -/
theorem build_c4_matching_chain {L m q N_half : ℕ} (hL : 0 < L)
    {ε_low d : ℝ} (hε : 0 < ε_low) (hd : 0 < d) (hd1 : d < 1)
    (hεd : 40 * ε_low ≤ d) (hm_pos : 1 ≤ m)
    (hq_bd : (4 * q : ℝ) ≤ (d * d / 4) * (m : ℝ))
    (hm_d2 : 16 / (d * d) ≤ (m : ℝ))
    {D_avail : Finset (V × V)} {Vc : Fin L → Finset V}
    (hVc_card : ∀ i : Fin L, (Vc i).card = m)
    (hreg_all : ∀ i : Fin L, IsLowerSuperregular ε_low d D_avail (Vc i) (Vc (cycSucc hL i)))
    (j_exit : Fin L) :
    ∃ (φ : ℕ → Fin m → V),
      (∀ r ≤ 2 * N_half + 2, ∀ i : Fin m, φ r i ∈ Vc (cycShift hL j_exit r)) ∧
      (∀ r ≤ 2 * N_half + 2, Function.Injective (φ r)) ∧
      (∀ r ≤ 2 * N_half + 2, ∀ v ∈ Vc (cycShift hL j_exit r), ∃ i : Fin m, φ r i = v) ∧
      (∀ r < 2 * N_half + 2, ∀ i : Fin m, (φ r i, φ (r + 1) i) ∈ D_avail) ∧
      (∀ (r : Fin (2 * N_half + 2)) (p : Fin m × Fin m), p ∈ chunkPairs m q N_half r →
        (φ r.1 p.1, φ (r.1 + 1) p.2) ∈ D_avail ∧
        (φ r.1 p.2, φ (r.1 + 1) p.1) ∈ D_avail) := by
  set T := 2 * N_half + 2 with hT_def
  let e0 : Fin m ≃ {v // v ∈ Vc (cycShift hL j_exit 0)} :=
    (Fintype.equivFinOfCardEq (by simp [hVc_card])).symm
  have hprefix : ∀ (k : ℕ) (hkT : k ≤ T),
      ∃ (φ : ℕ → Fin m → V),
        (∀ r ≤ k, ∀ i : Fin m, φ r i ∈ Vc (cycShift hL j_exit r)) ∧
        (∀ r ≤ k, Function.Injective (φ r)) ∧
        (∀ r ≤ k, ∀ v ∈ Vc (cycShift hL j_exit r), ∃ i : Fin m, φ r i = v) ∧
        (∀ r < k, ∀ i : Fin m, (φ r i, φ (r + 1) i) ∈ D_avail) ∧
        (∀ (r : ℕ) (hr : r < k) (p : Fin m × Fin m), p ∈ chunkPairs m q N_half ⟨r, by omega⟩ →
          (φ r p.1, φ (r + 1) p.2) ∈ D_avail ∧
          (φ r p.2, φ (r + 1) p.1) ∈ D_avail) ∧
        (∀ (hklt : k < T) (p : Fin m × Fin m), p ∈ chunkPairs m q N_half ⟨k, hklt⟩ →
          HasCommonOut D_avail (Vc (cycShift hL j_exit (k + 1))) d ε_low
            (φ k p.1) (φ k p.2)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ i => (e0 i).1, ?_, ?_, ?_, fun _ hr => by omega, fun _ hr => by omega,
        fun _ p hp => ?_⟩
      · intro r hr i; have hr0 : r = 0 := by omega
        rw [hr0]; exact (e0 i).2
      · intro _ _ i j h; exact e0.injective (Subtype.ext h)
      · intro r hr v hv; have hr0 : r = 0 := by omega
        rw [hr0] at hv
        exact ⟨e0.symm ⟨v, hv⟩, congrArg Subtype.val (e0.apply_symm_apply ⟨v, hv⟩)⟩
      · rw [chunkPairs_zero] at hp; cases hp
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨φ, hmem_φ, hinj_φ, hsurj_φ, hstep, hc4, hco⟩
      have hk_lt : k < T := by omega
      let curL : List (V × V) :=
        (chunkPairs m q N_half ⟨k, hk_lt⟩).map fun p => (φ k p.1, φ k p.2)
      let nextL : List (V × V) :=
        if hkn : k + 1 < T then
          (chunkPairs m q N_half ⟨k + 1, hkn⟩).map fun p => (φ k p.1, φ k p.2)
        else []
      have hcur_len : curL.length ≤ q := by
        simp only [curL, List.length_map]; exact chunkPairs_length_le m q N_half ⟨k, hk_lt⟩
      have hnext_len : nextL.length ≤ q := by
        dsimp only [nextL]; split_ifs with hkn
        · simp only [List.length_map]; exact chunkPairs_length_le m q N_half ⟨k + 1, hkn⟩
        · simp
      have hcur_mem : ∀ p ∈ curL,
          p.1 ∈ Vc (cycShift hL j_exit k) ∧ p.2 ∈ Vc (cycShift hL j_exit k) ∧
          p.1 ≠ p.2 ∧ HasCommonOut D_avail (Vc (cycShift hL j_exit (k + 1))) d ε_low p.1 p.2 := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨q', hq', rfl⟩
        exact ⟨hmem_φ k le_rfl q'.1, hmem_φ k le_rfl q'.2,
          fun h => chunkPairs_ne m q N_half ⟨k, hk_lt⟩ hq' (hinj_φ k le_rfl h),
          hco hk_lt q' hq'⟩
      have hnext_mem : ∀ p ∈ nextL,
          p.1 ∈ Vc (cycShift hL j_exit k) ∧ p.2 ∈ Vc (cycShift hL j_exit k) ∧ p.1 ≠ p.2 := by
        intro p hp
        dsimp only [nextL] at hp; split_ifs at hp with hkn
        · rcases List.mem_map.mp hp with ⟨q', hq', rfl⟩
          exact ⟨hmem_φ k le_rfl q'.1, hmem_φ k le_rfl q'.2,
            fun h => chunkPairs_ne m q N_half ⟨k + 1, hkn⟩ hq' (hinj_φ k le_rfl h)⟩
        · cases hp
      have hcur_pw : curL.Pairwise (fun p1 p2 => p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2) := by
        dsimp only [curL]; rw [List.pairwise_map]
        refine (chunkPairs_pairwise_disj m q N_half ⟨k, hk_lt⟩).imp ?_
        intro q1 q2 hq
        exact ⟨fun h => hq.1 (hinj_φ k le_rfl h), fun h => hq.2.1 (hinj_φ k le_rfl h),
          fun h => hq.2.2.1 (hinj_φ k le_rfl h), fun h => hq.2.2.2 (hinj_φ k le_rfl h)⟩
      have hnext_pw : nextL.Pairwise (fun p1 p2 => p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2) := by
        dsimp only [nextL]; split_ifs with hkn
        · rw [List.pairwise_map]
          refine (chunkPairs_pairwise_disj m q N_half ⟨k + 1, hkn⟩).imp ?_
          intro q1 q2 hq
          exact ⟨fun h => hq.1 (hinj_φ k le_rfl h), fun h => hq.2.1 (hinj_φ k le_rfl h),
            fun h => hq.2.2.1 (hinj_φ k le_rfl h), fun h => hq.2.2.2 (hinj_φ k le_rfl h)⟩
        · exact List.Pairwise.nil
      have hcur_next : ∀ p1 ∈ curL, ∀ p2 ∈ nextL,
          p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2 := by
        intro p1 hp1 p2 hp2
        rcases List.mem_map.mp hp1 with ⟨q1, hq1, rfl⟩
        dsimp only [nextL] at hp2; split_ifs at hp2 with hkn
        · rcases List.mem_map.mp hp2 with ⟨q2, hq2, rfl⟩
          have hdisj := chunkPairs_adj_disj m q N_half ⟨k, hk_lt⟩ hkn q1 hq1 q2 hq2
          exact ⟨fun h => hdisj.1 (hinj_φ k le_rfl h), fun h => hdisj.2.1 (hinj_φ k le_rfl h),
            fun h => hdisj.2.2.1 (hinj_φ k le_rfl h), fun h => hdisj.2.2.2 (hinj_φ k le_rfl h)⟩
        · cases hp2
      have hregAB : IsLowerSuperregular ε_low d D_avail
          (Vc (cycShift hL j_exit k)) (Vc (cycShift hL j_exit (k + 1))) := by
        rw [cycShift_succ hL j_exit k]; exact hreg_all _
      have hregBC : IsLowerSuperregular ε_low d D_avail
          (Vc (cycShift hL j_exit (k + 1))) (Vc (cycShift hL j_exit (k + 2))) := by
        rw [show k + 2 = (k + 1) + 1 from rfl, cycShift_succ hL j_exit (k + 1)]; exact hreg_all _
      rcases build_c4_prep_matching hε hd hd1 hεd hm_pos hq_bd hm_d2
          (hVc_card _) (hVc_card _) (hVc_card _) hregAB hregBC
          curL nextL hcur_len hnext_len hcur_mem hnext_mem hcur_pw hnext_pw hcur_next with
        ⟨M, hM_arc, hM_c4, hM_next⟩
      let φ' : ℕ → Fin m → V := fun r i =>
        if r = k + 1 then (M ⟨φ k i, hmem_φ k le_rfl i⟩).1 else φ r i
      refine ⟨φ', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r hr i
        dsimp only [φ']; split_ifs with h
        · subst h; exact (M ⟨φ k i, hmem_φ k le_rfl i⟩).2
        · exact hmem_φ r (by omega) i
      · intro r hr i j hij
        dsimp only [φ'] at hij; split_ifs at hij with h
        · have hsub : M ⟨φ k i, hmem_φ k le_rfl i⟩ = M ⟨φ k j, hmem_φ k le_rfl j⟩ := Subtype.ext hij
          exact hinj_φ k le_rfl (congrArg Subtype.val (M.injective hsub))
        · exact hinj_φ r (by omega) hij
      · intro r hr v hv
        by_cases h : r = k + 1
        · subst h
          let a := M.symm ⟨v, hv⟩
          rcases hsurj_φ k le_rfl a.1 a.2 with ⟨i, hi⟩
          refine ⟨i, ?_⟩
          simp only [φ', ↓reduceIte]
          have hsub : (⟨φ k i, hmem_φ k le_rfl i⟩ : {u // u ∈ Vc (cycShift hL j_exit k)}) = a :=
            Subtype.ext hi
          rw [hsub]; exact congrArg Subtype.val (M.apply_symm_apply ⟨v, hv⟩)
        · rcases hsurj_φ r (by omega) v hv with ⟨i, hi⟩
          exact ⟨i, by simp only [φ', if_neg h]; exact hi⟩
      · intro r hr i
        by_cases hrk : r < k
        · simp only [φ', if_neg (by omega : r ≠ k + 1), if_neg (by omega : r + 1 ≠ k + 1)]
          exact hstep r hrk i
        · have heq : r = k := by omega
          subst heq
          simp only [φ', if_neg (by omega : r ≠ r + 1), ↓reduceIte]
          exact hM_arc ⟨φ r i, hmem_φ r le_rfl i⟩
      · intro r hr p hp
        by_cases hrk : r < k
        · simp only [φ', if_neg (by omega : r ≠ k + 1), if_neg (by omega : r + 1 ≠ k + 1)]
          exact hc4 r hrk p hp
        · have heq : r = k := by omega
          subst heq
          simp only [φ', if_neg (by omega : r ≠ r + 1), ↓reduceIte]
          have hp_cur : (φ r p.1, φ r p.2) ∈ curL := List.mem_map.mpr ⟨p, hp, rfl⟩
          exact hM_c4 _ hp_cur
      · intro hkn p hp
        simp only [φ', ↓reduceIte]
        have hp_next : (φ k p.1, φ k p.2) ∈ nextL := by
          dsimp only [nextL]; rw [dif_pos hkn]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
        exact hM_next _ hp_next
  rcases hprefix T le_rfl with ⟨φ, h1, h2, h3, h4, h5, _⟩
  exact ⟨φ, h1, h2, h3, h4, fun r p hp => h5 r.1 r.2 p hp⟩

end MatchingChain

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.C4Chain
