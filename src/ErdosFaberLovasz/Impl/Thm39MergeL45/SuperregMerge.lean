import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Impl.Thm39MergeL45.PermCycles

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Superregularity helpers, Hall perfect matchings, and local cycle merging

Provides:
* `exists_perfectMatching_of_superregular`: every `(ε, d)`-superregular pair `(A, B)` of
  equal size `m ≥ 1` with `100 ε ≤ d` contains a perfect matching `M : A ≃ B`;
* `exists_local_merge`: given a permutation `σ : Equiv.Perm T`, a subset `A ⊆ T` of size `m`
  meeting at least two cycles of `σ`, and an `(ε, d)`-superregular auxiliary digraph `H` on
  `(A, A)` (with `100 ε ≤ d`, `ε m ≥ 5`), there exists either a 3-cycle `(a₁ a₂ a₃)` or a
  4-cycle `(a₁ a₂ a₃ a₄)` supported in `H` whose right-multiplication strictly reduces
  `numCycles σ`.
-/

namespace ErdosFaberLovasz.Impl.Thm39MergeL45.SuperregMerge

open scoped BigOperators
open Finset
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Impl.Thm39MergeL45.PermCycles

/-! ### Basic regularity counting helpers -/

section RegularityHelpers

variable {V : Type} [Fintype V] [DecidableEq V]

lemma pairArcCard_eq_sum_out (G : Finset (V × V)) (X Y : Finset V) :
    pairArcCard G X Y = ∑ x ∈ X, (Y.filter (fun y => (x, y) ∈ G)).card := by
  rw [pairArcCard, ← Finset.card_sigma]
  refine Finset.card_bij (fun a _ => ⟨a.1, a.2⟩) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter] at ha
    simp only [Finset.mem_sigma, Finset.mem_filter]
    exact ⟨ha.2.1, ha.2.2, ha.1⟩
  · intro a₁ _ a₂ _ h
    have h1 : a₁.1 = a₂.1 := congrArg Sigma.fst h
    have h2 : a₁.2 = a₂.2 := by
      have := congrArg Sigma.snd h
      simpa using this
    exact Prod.ext h1 h2
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_filter] at hp
    refine ⟨(p.1, p.2), ?_, rfl⟩
    simp only [Finset.mem_filter]
    exact ⟨hp.2.2, hp.1, hp.2.1⟩

lemma pairArcCard_eq_sum_in (G : Finset (V × V)) (X Y : Finset V) :
    pairArcCard G X Y = ∑ y ∈ Y, (X.filter (fun x => (x, y) ∈ G)).card := by
  rw [pairArcCard, ← Finset.card_sigma]
  refine Finset.card_bij (fun a _ => ⟨a.2, a.1⟩) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter] at ha
    simp only [Finset.mem_sigma, Finset.mem_filter]
    exact ⟨ha.2.2, ha.2.1, ha.1⟩
  · intro a₁ _ a₂ _ h
    have h2 : a₁.2 = a₂.2 := congrArg Sigma.fst h
    have h1 : a₁.1 = a₂.1 := by
      have := congrArg Sigma.snd h
      simpa using this
    exact Prod.ext h1 h2
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_filter] at hp
    refine ⟨(p.2, p.1), ?_, rfl⟩
    simp only [Finset.mem_filter]
    exact ⟨hp.2.2, hp.2.1, hp.1⟩

lemma pairArcCard_singleton_left (G : Finset (V × V)) (a : V) (Y : Finset V) :
    pairArcCard G {a} Y = (Y.filter (fun y => (a, y) ∈ G)).card := by
  rw [pairArcCard_eq_sum_out, Finset.sum_singleton]

lemma pairArcCard_singleton_right (G : Finset (V × V)) (X : Finset V) (b : V) :
    pairArcCard G X {b} = (X.filter (fun x => (x, b) ∈ G)).card := by
  rw [pairArcCard_eq_sum_in, Finset.sum_singleton]

lemma pairArcCard_ge_of_regular {ε d : ℝ} {G : Finset (V × V)} {A B X Y : Finset V}
    (hreg : IsEpsDRegular ε d G A B)
    (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hX : ε * (A.card : ℝ) ≤ (X.card : ℝ))
    (hY : ε * (B.card : ℝ) ≤ (Y.card : ℝ))
    (hXpos : 0 < X.card) (hYpos : 0 < Y.card) :
    (d - 2 * ε) * (X.card : ℝ) * (Y.card : ℝ) ≤ (pairArcCard G X Y : ℝ) := by
  have h1 := hreg.1 X Y hXA hYB hX hY
  have h2 := hreg.2
  have hdens : d - 2 * ε ≤ pairDensity G X Y := by
    have ha := (abs_le.mp h1).2
    have hb := (abs_le.mp h2).1
    linarith
  have hXY_pos : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) := by
    positivity
  rw [pairDensity, le_div_iff₀ hXY_pos] at hdens
  linarith

lemma exists_arc_of_regular {ε d : ℝ} {G : Finset (V × V)} {A B X Y : Finset V}
    (hreg : IsEpsDRegular ε d G A B) (hεd : 2 * ε < d)
    (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hX : ε * (A.card : ℝ) ≤ (X.card : ℝ))
    (hY : ε * (B.card : ℝ) ≤ (Y.card : ℝ))
    (hXpos : 0 < X.card) (hYpos : 0 < Y.card) :
    ∃ x ∈ X, ∃ y ∈ Y, (x, y) ∈ G := by
  have hge := pairArcCard_ge_of_regular hreg hXA hYB hX hY hXpos hYpos
  have hpos_real : (0 : ℝ) < (pairArcCard G X Y : ℝ) := by
    have h1 : (0 : ℝ) < (d - 2 * ε) := by linarith
    have h2 : (0 : ℝ) < (X.card : ℝ) := by positivity
    have h3 : (0 : ℝ) < (Y.card : ℝ) := by positivity
    have h4 : (0 : ℝ) < (d - 2 * ε) * (X.card : ℝ) * (Y.card : ℝ) := by positivity
    linarith
  have hpos : 0 < pairArcCard G X Y := by
    exact_mod_cast hpos_real
  rw [pairArcCard, Finset.card_pos] at hpos
  rcases hpos with ⟨⟨x, y⟩, hxy⟩
  simp only [Finset.mem_filter] at hxy
  exact ⟨x, hxy.2.1, y, hxy.2.2, hxy.1⟩

lemma regular_bad_out_card_lt {ε d : ℝ} (hε : 0 < ε) {G : Finset (V × V)} {A B X Y : Finset V}
    (hreg : IsEpsDRegular ε d G A B)
    (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hApos : 0 < A.card) (hYpos : 0 < Y.card)
    (hY : ε * (B.card : ℝ) ≤ (Y.card : ℝ)) :
    ((X.filter (fun x => ((Y.filter (fun y => (x, y) ∈ G)).card : ℝ) <
      (d - 2 * ε) * (Y.card : ℝ))).card : ℝ) < ε * (A.card : ℝ) := by
  set Z := X.filter (fun x => ((Y.filter (fun y => (x, y) ∈ G)).card : ℝ) <
    (d - 2 * ε) * (Y.card : ℝ))
  by_contra hge
  push_neg at hge
  have hZpos_real : (0 : ℝ) < (Z.card : ℝ) := by
    have h1 : (0 : ℝ) < ε * (A.card : ℝ) := by positivity
    linarith
  have hZpos : 0 < Z.card := by exact_mod_cast hZpos_real
  have hlower := pairArcCard_ge_of_regular hreg ((Finset.filter_subset _ _).trans hXA)
    hYB hge hY hZpos hYpos
  have hupper : (pairArcCard G Z Y : ℝ) < (Z.card : ℝ) * ((d - 2 * ε) * (Y.card : ℝ)) := by
    rw [pairArcCard_eq_sum_out, Nat.cast_sum]
    have hlt : ∑ x ∈ Z, ((Y.filter (fun y => (x, y) ∈ G)).card : ℝ) <
        ∑ _x ∈ Z, ((d - 2 * ε) * (Y.card : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hZpos) ?_
      intro x hx
      exact (Finset.mem_filter.mp hx).2
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  linarith

lemma regular_bad_in_card_lt {ε d : ℝ} (hε : 0 < ε) {G : Finset (V × V)} {A B X Y : Finset V}
    (hreg : IsEpsDRegular ε d G A B)
    (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hXpos : 0 < X.card) (hBpos : 0 < B.card)
    (hX : ε * (A.card : ℝ) ≤ (X.card : ℝ)) :
    ((Y.filter (fun y => ((X.filter (fun x => (x, y) ∈ G)).card : ℝ) <
      (d - 2 * ε) * (X.card : ℝ))).card : ℝ) < ε * (B.card : ℝ) := by
  set Z := Y.filter (fun y => ((X.filter (fun x => (x, y) ∈ G)).card : ℝ) <
    (d - 2 * ε) * (X.card : ℝ))
  by_contra hge
  push_neg at hge
  have hZpos_real : (0 : ℝ) < (Z.card : ℝ) := by
    have h1 : (0 : ℝ) < ε * (B.card : ℝ) := by positivity
    linarith
  have hZpos : 0 < Z.card := by exact_mod_cast hZpos_real
  have hlower := pairArcCard_ge_of_regular hreg hXA ((Finset.filter_subset _ _).trans hYB)
    hX hge hXpos hZpos
  have hupper : (pairArcCard G X Z : ℝ) < (Z.card : ℝ) * ((d - 2 * ε) * (X.card : ℝ)) := by
    rw [pairArcCard_eq_sum_in, Nat.cast_sum]
    have hlt : ∑ y ∈ Z, ((X.filter (fun x => (x, y) ∈ G)).card : ℝ) <
        ∑ _y ∈ Z, ((d - 2 * ε) * (X.card : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hZpos) ?_
      intro y hy
      exact (Finset.mem_filter.mp hy).2
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  linarith

/-! ### Hall's Marriage Theorem for superregular pairs -/

theorem exists_perfectMatching_of_superregular
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hεd : 100 * ε ≤ d)
    {m : ℕ} (hm : 1 ≤ m) {A B : Finset V} (hA : A.card = m) (hB : B.card = m)
    {G : Finset (V × V)} (hreg : IsSuperregular ε d G A B) :
    ∃ M : {a // a ∈ A} ≃ {b // b ∈ B}, ∀ a : {a // a ∈ A}, (a.1, (M a).1) ∈ G := by
  let t : {a // a ∈ A} → Finset {b // b ∈ B} :=
    fun a => Finset.univ.filter (fun b => (a.1, b.1) ∈ G)
  have ht_card : ∀ a : {a // a ∈ A}, (t a).card = pairArcCard G {a.1} B := by
    intro a
    rw [pairArcCard_singleton_left]
    refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
    · intro b hb
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact Finset.mem_filter.mpr ⟨b.2, hb⟩
    · intro b₁ _ b₂ _ h; exact Subtype.ext h
    · intro y hy
      simp only [Finset.mem_filter] at hy
      exact ⟨⟨y, hy.1⟩, by simp [t, hy.2], rfl⟩
  have hcardA : Fintype.card {a // a ∈ A} = m := by rw [Fintype.card_coe, hA]
  have hcardB : Fintype.card {b // b ∈ B} = m := by rw [Fintype.card_coe, hB]
  have hHall : ∀ s : Finset {a // a ∈ A}, s.card ≤ (s.biUnion t).card := by
    intro s
    set N := s.biUnion t
    by_cases hs0 : s.card = 0
    · omega
    · by_cases hsmall : (s.card : ℝ) ≤ (d - ε) * (m : ℝ)
      · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hs0) with ⟨a, ha⟩
        have hsub : t a ⊆ N := Finset.subset_biUnion_of_mem t ha
        have hdeg := (abs_le.mp (hreg.2.1 a.1 a.2)).1
        rw [hB, ← ht_card a] at hdeg
        have hle : (t a).card ≤ N.card := Finset.card_le_card hsub
        have hle_real : (s.card : ℝ) ≤ (N.card : ℝ) := by
          have : ((t a).card : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast hle
          linarith
        exact_mod_cast hle_real
      · push_neg at hsmall
        by_cases hmid : (s.card : ℝ) ≤ (1 - (d - ε)) * (m : ℝ)
        · by_contra hlt
          push_neg at hlt
          let S_V : Finset V := s.image Subtype.val
          let W_B : Finset {b // b ∈ B} := Finset.univ \ N
          let W_V : Finset V := W_B.image Subtype.val
          have hS_sub : S_V ⊆ A := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
            exact a.2
          have hW_sub : W_V ⊆ B := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
            exact b.2
          have hS_card : S_V.card = s.card :=
            Finset.card_image_of_injective s Subtype.val_injective
          have hW_card : W_V.card = m - N.card := by
            rw [Finset.card_image_of_injective W_B Subtype.val_injective,
                Finset.card_sdiff (Finset.subset_univ N), Finset.card_univ, hcardB]
          have hN_le_m : N.card ≤ m := by
            calc N.card ≤ (Finset.univ : Finset {b // b ∈ B}).card := Finset.card_le_univ N
              _ = m := by rw [Finset.card_univ, hcardB]
          have hW_real : (W_V.card : ℝ) = (m : ℝ) - (N.card : ℝ) := by
            rw [hW_card, Nat.cast_sub hN_le_m]
          have hS_ge : ε * (A.card : ℝ) ≤ (S_V.card : ℝ) := by
            rw [hA, hS_card]; nlinarith
          have hW_ge : ε * (B.card : ℝ) ≤ (W_V.card : ℝ) := by
            rw [hB, hW_real]
            have hN_lt_s : (N.card : ℝ) < (s.card : ℝ) := by exact_mod_cast hlt
            nlinarith
          have hS_pos : 0 < S_V.card := by rw [hS_card]; omega
          have hs_le_m : s.card ≤ m := by
            calc s.card ≤ (Finset.univ : Finset {a // a ∈ A}).card := Finset.card_le_univ s
              _ = m := by rw [Finset.card_univ, hcardA]
          have hW_pos : 0 < W_V.card := by rw [hW_card]; omega
          rcases exists_arc_of_regular hreg.1 (by linarith) hS_sub hW_sub hS_ge hW_ge
              hS_pos hW_pos with ⟨x, hxS, y, hyW, hxyG⟩
          rcases Finset.mem_image.mp hxS with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp hyW with ⟨b, hb, rfl⟩
          have hb_in : b ∈ N := Finset.mem_biUnion.mpr ⟨a, ha, by simp [t, hxyG]⟩
          exact (Finset.mem_sdiff.mp hb).2 hb_in
        · push_neg at hmid
          have hN_univ : N = Finset.univ := by
            ext b
            simp only [Finset.mem_univ, iff_true]
            let inB : Finset {a // a ∈ A} :=
              Finset.univ.filter (fun a => (a.1, b.1) ∈ G)
            have hinB_card : inB.card = pairArcCard G A {b.1} := by
              rw [pairArcCard_singleton_right]
              refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
              · intro a ha
                simp only [inB, Finset.mem_filter, Finset.mem_univ, true_and] at ha
                exact Finset.mem_filter.mpr ⟨a.2, ha⟩
              · intro a₁ _ a₂ _ h; exact Subtype.ext h
              · intro x hx
                simp only [Finset.mem_filter] at hx
                exact ⟨⟨x, hx.1⟩, by simp [inB, hx.2], rfl⟩
            have hdeg := (abs_le.mp (hreg.2.2 b.1 b.2)).1
            rw [hA, ← hinB_card] at hdeg
            have hnot_disj : ¬ Disjoint s inB := by
              intro hdisj
              have hu_le : (s ∪ inB).card ≤ m := by
                calc (s ∪ inB).card ≤ (Finset.univ : Finset {a // a ∈ A}).card :=
                      Finset.card_le_univ _
                  _ = m := by rw [Finset.card_univ, hcardA]
              rw [Finset.card_union_of_disjoint hdisj] at hu_le
              have hu_real : (s.card : ℝ) + (inB.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hu_le
              linarith
            rw [Finset.not_disjoint_iff] at hnot_disj
            rcases hnot_disj with ⟨a, has, hain⟩
            simp only [inB, Finset.mem_filter, Finset.mem_univ, true_and] at hain
            exact Finset.mem_biUnion.mpr ⟨a, has, by simp [t, hain]⟩
          rw [hN_univ, Finset.card_univ, hcardB]
          calc s.card ≤ (Finset.univ : Finset {a // a ∈ A}).card := Finset.card_le_univ s
            _ = m := by rw [Finset.card_univ, hcardA]
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall with
    ⟨f, hf_inj, hf_mem⟩
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [hcardA, hcardB]⟩
  refine ⟨Equiv.ofBijective f hf_bij, fun a => ?_⟩
  have h := hf_mem a
  simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h

end RegularityHelpers

/-! ### Greedy subfamily packing helper -/

section GreedyPacking

/-- If every element `x ∈ S` has weight `w x < B` and `∑ x ∈ S, w x ≥ B`, then some subset
`T ⊆ S` has total weight in `[B, 2 * B)`. -/
lemma exists_subset_sum_between {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℕ) (B : ℕ)
    (hB : 0 < B)
    (hsmall : ∀ x ∈ S, w x < B) (hbig : B ≤ ∑ x ∈ S, w x) :
    ∃ T ⊆ S, B ≤ ∑ x ∈ T, w x ∧ ∑ x ∈ T, w x < 2 * B := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty] at hbig
    omega
  | @insert x S' hx ih =>
    have hsmall' : ∀ y ∈ S', w y < B := fun y hy => hsmall y (Finset.mem_insert_of_mem hy)
    by_cases hge : B ≤ ∑ y ∈ S', w y
    · rcases ih hsmall' hge with ⟨T, hT, h1, h2⟩
      exact ⟨T, hT.trans (Finset.subset_insert x S'), h1, h2⟩
    · push_neg at hge
      have hx_lt : w x < B := hsmall x (Finset.mem_insert_self x S')
      rw [Finset.sum_insert hx] at hbig
      exact ⟨insert x S', Finset.Subset.refl _, by rw [Finset.sum_insert hx]; exact hbig,
        by rw [Finset.sum_insert hx]; omega⟩

end GreedyPacking

/-! ### Local Merging Lemma -/

section LocalMerge

variable {T : Type} [Fintype T] [DecidableEq T]

/-- Helper: given `a₁ ∈ A` and a cycle `C = cycleClass σ b ∩ A` not containing `a₁`, if `a₁`
has at least `5 k` out-neighbors and `5 k` in-neighbors in `C` (with `ε m ≤ k`), then there
exist `a₂, a₃, a₄ ∈ C` forming a 4-cycle `(a₁ a₂ a₃ a₄)` in `H` that strictly decreases
`numCycles σ`. -/
lemma exists_c4_merge_of_large_nbrs
    {ε d : ℝ} (hε : 0 < ε) (hεd : 100 * ε ≤ d)
    {m k : ℕ} (hk : 1 ≤ k) (hkm : ε * (m : ℝ) ≤ (k : ℝ))
    {A : Finset T} (hA : A.card = m)
    {H : Finset (T × T)} (hreg : IsEpsDRegular ε d H A A)
    (σ : Equiv.Perm T) {a₁ b : T} (ha₁ : a₁ ∈ A) (hb : b ∈ A)
    (hne : ¬ SameCycle σ a₁ b)
    (hX : 5 * k ≤ ((cycleClass σ b ∩ A).filter (fun v => (a₁, v) ∈ H)).card)
    (hY : 5 * k ≤ ((cycleClass σ b ∩ A).filter (fun v => (v, a₁) ∈ H)).card) :
    ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A,
      a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₂ ≠ a₃ ∧ a₂ ≠ a₄ ∧ a₃ ≠ a₄ ∧
      (a₁, a₂) ∈ H ∧ (a₂, a₃) ∈ H ∧ (a₃, a₄) ∈ H ∧ (a₄, a₁) ∈ H ∧
      numCycles (σ * c4 a₁ a₂ a₃ a₄) < numCycles σ := by
  set L := cycleLen σ b
  have hL_pos : 0 < L := cycleLen_pos σ b
  set C := cycleClass σ b ∩ A
  -- Indices in `Fin L` whose orbit vertex lies in `A`.
  let C_idx : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => (σ^[i.1]) b ∈ A)
  -- Order-preserving bijection `emb : Fin C_idx.card ↪o Fin L` onto `C_idx`.
  let emb : Fin C_idx.card ↪o Fin L := C_idx.orderEmbOfFin rfl
  let φ : Fin C_idx.card → T := fun j => (σ^[(emb j).1]) b
  have hφ_mem : ∀ j, φ j ∈ C := by
    intro j
    have hemb : emb j ∈ C_idx := Finset.orderEmbOfFin_mem C_idx rfl j
    simp only [C_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hemb
    exact Finset.mem_inter.mpr ⟨mem_cycleClass.mpr ⟨(emb j).1, rfl⟩, hemb⟩
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ h
    have heq : (emb j₁).1 = (emb j₂).1 :=
      iterate_inj_on_lt_cycleLen σ b (emb j₁).2 (emb j₂).2 h
    exact emb.injective (Fin.ext heq)
  have hφ_surj : ∀ v ∈ C, ∃ j : Fin C_idx.card, φ j = v := by
    intro v hv
    have hv_cyc : SameCycle σ b v := mem_cycleClass.mp (Finset.mem_inter.mp hv).1
    have hv_A : v ∈ A := (Finset.mem_inter.mp hv).2
    rcases hv_cyc with ⟨n, rfl⟩
    let i : Fin L := ⟨n % L, Nat.mod_lt n hL_pos⟩
    have hi_eq : (σ^[i.1]) b = (σ^[n]) b := (iterate_mod_cycleLen σ b n).symm
    have hi_mem : i ∈ C_idx := by
      simp only [C_idx, Finset.mem_filter, Finset.mem_univ, true_and, hi_eq]
      exact hv_A
    have hi_range : i ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact hi_mem
    rcases hi_range with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    change (σ^[(emb j).1]) b = (σ^[n]) b
    rw [hj]
    exact hi_eq
  -- Pull back `X` and `Y` to `Fin C_idx.card`.
  let X_idx : Finset (Fin C_idx.card) := Finset.univ.filter (fun j => (a₁, φ j) ∈ H)
  let Y_idx : Finset (Fin C_idx.card) := Finset.univ.filter (fun j => (φ j, a₁) ∈ H)
  have hX_idx_card : X_idx.card = (C.filter (fun v => (a₁, v) ∈ H)).card := by
    refine Finset.card_bij (fun j _ => φ j) ?_ ?_ ?_
    · intro j hj
      simp only [X_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_filter.mpr ⟨hφ_mem j, hj⟩
    · intro j₁ _ j₂ _ h; exact hφ_inj h
    · intro v hv
      simp only [Finset.mem_filter] at hv
      rcases hφ_surj v hv.1 with ⟨j, rfl⟩
      exact ⟨j, by simp [X_idx, hv.2], rfl⟩
  have hY_idx_card : Y_idx.card = (C.filter (fun v => (v, a₁) ∈ H)).card := by
    refine Finset.card_bij (fun j _ => φ j) ?_ ?_ ?_
    · intro j hj
      simp only [Y_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_filter.mpr ⟨hφ_mem j, hj⟩
    · intro j₁ _ j₂ _ h; exact hφ_inj h
    · intro v hv
      simp only [Finset.mem_filter] at hv
      rcases hφ_surj v hv.1 with ⟨j, rfl⟩
      exact ⟨j, by simp [Y_idx, hv.2], rfl⟩
  rcases exists_cyclic_triple_sets X_idx Y_idx hk (by omega) (by omega) with
    ⟨S_idx, M_idx, T_idx, hS_sub, hT_sub, hS_card, hM_card, hT_card, hord⟩
  -- Map `S_idx, M_idx, T_idx` to subsets `S, M, T ⊆ A`.
  let S : Finset T := S_idx.image φ
  let M : Finset T := M_idx.image φ
  let Tset : Finset T := T_idx.image φ
  have hS_A : S ⊆ A := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    exact (Finset.mem_inter.mp (hφ_mem j)).2
  have hM_A : M ⊆ A := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    exact (Finset.mem_inter.mp (hφ_mem j)).2
  have hT_A : Tset ⊆ A := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    exact (Finset.mem_inter.mp (hφ_mem j)).2
  have hS_eq : S.card = S_idx.card := Finset.card_image_of_injective S_idx hφ_inj
  have hM_eq : M.card = M_idx.card := Finset.card_image_of_injective M_idx hφ_inj
  have hT_eq : Tset.card = T_idx.card := Finset.card_image_of_injective T_idx hφ_inj
  have hm_pos : 0 < m := by
    have : 0 < A.card := Finset.card_pos.mpr ⟨a₁, ha₁⟩
    omega
  -- By `ε`-regularity, `< ε m` vertices in `M` fail to have an in-neighbor in `S`,
  -- and `< ε m` vertices in `M` fail to have an out-neighbor in `Tset`.
  let bad_in := M.filter (fun v => ((S.filter (fun u => (u, v) ∈ H)).card : ℝ) <
    (d - 2 * ε) * (S.card : ℝ))
  let bad_out := M.filter (fun v => ((Tset.filter (fun w => (v, w) ∈ H)).card : ℝ) <
    (d - 2 * ε) * (Tset.card : ℝ))
  have hbad_in_lt : (bad_in.card : ℝ) < ε * (m : ℝ) := by
    have hS_ge : ε * (A.card : ℝ) ≤ (S.card : ℝ) := by
      rw [hA, hS_eq]
      have : (k : ℝ) ≤ (S_idx.card : ℝ) := by exact_mod_cast hS_card
      linarith
    have h := regular_bad_in_card_lt hε hreg hS_A hM_A (by omega) (by omega) hS_ge
    rwa [hA] at h
  have hbad_out_lt : (bad_out.card : ℝ) < ε * (m : ℝ) := by
    have hT_ge : ε * (A.card : ℝ) ≤ (Tset.card : ℝ) := by
      rw [hA, hT_eq]
      have : (k : ℝ) ≤ (T_idx.card : ℝ) := by exact_mod_cast hT_card
      linarith
    have h := regular_bad_out_card_lt hε hreg hM_A hT_A (by omega) (by omega) hT_ge
    rwa [hA] at h
  have hgood_ne : (M \ (bad_in ∪ bad_out)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : M ⊆ bad_in ∪ bad_out := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : (M.card : ℝ) ≤ (bad_in.card : ℝ) + (bad_out.card : ℝ) := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le bad_in bad_out
      have h3 : M.card ≤ bad_in.card + bad_out.card := le_trans h1 h2
      exact_mod_cast h3
    have hM_ge : 2 * ε * (m : ℝ) ≤ (M.card : ℝ) := by
      rw [hM_eq]
      have : (2 * k : ℝ) ≤ (M_idx.card : ℝ) := by exact_mod_cast hM_card
      linarith
    linarith
  rcases hgood_ne with ⟨a₃, ha₃⟩
  have ha₃_M : a₃ ∈ M := (Finset.mem_sdiff.mp ha₃).1
  have ha₃_not_bad : a₃ ∉ bad_in ∪ bad_out := (Finset.mem_sdiff.mp ha₃).2
  have ha₃_not_in : a₃ ∉ bad_in := fun h => ha₃_not_bad (Finset.mem_union_left _ h)
  have ha₃_not_out : a₃ ∉ bad_out := fun h => ha₃_not_bad (Finset.mem_union_right _ h)
  have hS_pos : 0 < S.card := by omega
  have hT_pos : 0 < Tset.card := by omega
  have hin_pos : (S.filter (fun u => (u, a₃) ∈ H)).Nonempty := by
    apply Finset.card_pos.mp
    have hge : (d - 2 * ε) * (S.card : ℝ) ≤ ((S.filter (fun u => (u, a₃) ∈ H)).card : ℝ) := by
      by_contra hlt; push_neg at hlt
      exact ha₃_not_in (Finset.mem_filter.mpr ⟨ha₃_M, hlt⟩)
    have hpos : (0 : ℝ) < (d - 2 * ε) * (S.card : ℝ) :=
      mul_pos (by linarith) (Nat.cast_pos.mpr hS_pos)
    exact_mod_cast (lt_of_lt_of_le hpos hge)
  have hout_pos : (Tset.filter (fun w => (a₃, w) ∈ H)).Nonempty := by
    apply Finset.card_pos.mp
    have hge : (d - 2 * ε) * (Tset.card : ℝ) ≤ ((Tset.filter (fun w => (a₃, w) ∈ H)).card : ℝ) := by
      by_contra hlt; push_neg at hlt
      exact ha₃_not_out (Finset.mem_filter.mpr ⟨ha₃_M, hlt⟩)
    have hpos : (0 : ℝ) < (d - 2 * ε) * (Tset.card : ℝ) :=
      mul_pos (by linarith) (Nat.cast_pos.mpr hT_pos)
    exact_mod_cast (lt_of_lt_of_le hpos hge)
  rcases hin_pos with ⟨a₂, ha₂_f⟩
  rcases hout_pos with ⟨a₄, ha₄_f⟩
  have ha₂_S : a₂ ∈ S := (Finset.mem_filter.mp ha₂_f).1
  have h23_H : (a₂, a₃) ∈ H := (Finset.mem_filter.mp ha₂_f).2
  have ha₄_T : a₄ ∈ Tset := (Finset.mem_filter.mp ha₄_f).1
  have h34_H : (a₃, a₄) ∈ H := (Finset.mem_filter.mp ha₄_f).2
  rcases Finset.mem_image.mp ha₂_S with ⟨j₂, hj₂, rfl⟩
  rcases Finset.mem_image.mp ha₃_M with ⟨j₃, hj₃, rfl⟩
  rcases Finset.mem_image.mp ha₄_T with ⟨j₄, hj₄, rfl⟩
  have h12_H : (a₁, φ j₂) ∈ H := (Finset.mem_filter.mp (hS_sub hj₂)).2
  have h41_H : (φ j₄, a₁) ∈ H := (Finset.mem_filter.mp (hT_sub hj₄)).2
  have h12_cyc : ¬ SameCycle σ a₁ (φ j₂) := by
    intro h
    exact hne (sameCycle_trans h (sameCycle_symm ⟨(emb j₂).1, rfl⟩))
  -- Convert `InCyclicOrder j₂ j₃ j₄` to `InCyclicOrder (emb j₂) (emb j₃) (emb j₄)`
  -- and then to positive step lengths `d₁, d₂, d₃` around the cycle of `b`.
  have hj_ord : InCyclicOrder j₂ j₃ j₄ := hord j₂ hj₂ j₃ hj₃ j₄ hj₄
  set e₂ := emb j₂
  set e₃ := emb j₃
  set e₄ := emb j₄
  have he_ord : InCyclicOrder e₂ e₃ e₄ := by
    rcases hj_ord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨emb.strictMono h1, emb.strictMono h2⟩
    · right; left; exact ⟨emb.strictMono h1, emb.strictMono h2⟩
    · right; right; exact ⟨emb.strictMono h1, emb.strictMono h2⟩
  -- Helper: going from `(σ^[p]) b` to `(σ^[q]) b` takes `q - p` if `p < q`, or `L + q - p` if `q < p`.
  have hstep_lt : ∀ p q : Fin L, p.1 < q.1 →
      (σ^[q.1 - p.1]) ((σ^[p.1]) b) = (σ^[q.1]) b := by
    intro p q hpq
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hpq)]
  have hstep_wrap : ∀ p q : Fin L, q.1 < p.1 →
      (σ^[L - p.1 + q.1]) ((σ^[p.1]) b) = (σ^[q.1]) b := by
    intro p q hqp
    rw [← Function.iterate_add_apply]
    have heq : L - p.1 + q.1 + p.1 = q.1 + L := by omega
    rw [heq, Function.iterate_add_apply, iterate_cycleLen σ b]
  have hL_eq : cycleLen σ (φ j₂) = L := by
    have hiff : ∀ k : ℕ, (0 < k ∧ (σ^[k]) (φ j₂) = φ j₂) ↔ (0 < k ∧ (σ^[k]) b = b) := by
      intro k
      refine and_congr_right (fun _ => ?_)
      change (σ^[k]) ((σ^[e₂.1]) b) = (σ^[e₂.1]) b ↔ (σ^[k]) b = b
      rw [← Function.iterate_add_apply, Nat.add_comm k e₂.1, Function.iterate_add_apply]
      exact (σ.bijective.iterate e₂.1).1.eq_iff
    exact le_antisymm
      (Nat.find_min' (exists_pos_iterate_eq_self σ (φ j₂))
        ((hiff _).mpr (Nat.find_spec (exists_pos_iterate_eq_self σ b))))
      (Nat.find_min' (exists_pos_iterate_eq_self σ b)
        ((hiff _).mp (Nat.find_spec (exists_pos_iterate_eq_self σ (φ j₂)))))
  have hne12 : a₁ ≠ φ j₂ := fun h => h12_cyc (h ▸ sameCycle_refl σ a₁)
  have hne13 : a₁ ≠ φ j₃ := fun h =>
    hne (sameCycle_trans (h ▸ sameCycle_refl σ a₁) (sameCycle_symm ⟨e₃.1, rfl⟩))
  have hne14 : a₁ ≠ φ j₄ := fun h =>
    hne (sameCycle_trans (h ▸ sameCycle_refl σ a₁) (sameCycle_symm ⟨e₄.1, rfl⟩))
  have hne23 : φ j₂ ≠ φ j₃ := fun h => by
    have := hφ_inj h; rcases hj_ord with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ <;> omega
  have hne24 : φ j₂ ≠ φ j₄ := fun h => by
    have := hφ_inj h; rcases hj_ord with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  have hne34 : φ j₃ ≠ φ j₄ := fun h => by
    have := hφ_inj h; rcases hj_ord with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ <;> omega
  refine ⟨φ j₂, hS_A ha₂_S, φ j₃, hM_A ha₃_M, φ j₄, hT_A ha₄_T,
    hne12, hne13, hne14, hne23, hne24, hne34,
    h12_H, h23_H, h34_H, h41_H, ?_⟩
  rcases he_ord with ⟨h23, h34⟩ | ⟨h34, h42⟩ | ⟨h42, h23⟩
  · exact numCycles_mul_c4_lt h12_cyc
      (d₁ := e₃.1 - e₂.1) (d₂ := e₄.1 - e₃.1) (d₃ := L - e₄.1 + e₂.1)
      (by omega) (by omega) (by omega) (by omega)
      (hstep_lt e₂ e₃ h23) (hstep_lt e₃ e₄ h34) (hstep_wrap e₄ e₂ (lt_trans h23 h34))
  · exact numCycles_mul_c4_lt h12_cyc
      (d₁ := L - e₂.1 + e₃.1) (d₂ := e₄.1 - e₃.1) (d₃ := e₂.1 - e₄.1)
      (by omega) (by omega) (by omega) (by omega)
      (hstep_wrap e₂ e₃ (lt_trans h34 h42)) (hstep_lt e₃ e₄ h34) (hstep_lt e₄ e₂ h42)
  · exact numCycles_mul_c4_lt h12_cyc
      (d₁ := e₃.1 - e₂.1) (d₂ := L - e₃.1 + e₄.1) (d₃ := e₂.1 - e₄.1)
      (by omega) (by omega) (by omega) (by omega)
      (hstep_lt e₂ e₃ h23) (hstep_wrap e₃ e₄ (lt_trans h42 h23)) (hstep_lt e₄ e₂ h42)

set_option maxHeartbeats 800000 in
/-- **Local Merging Lemma**: given an `(ε, d)`-superregular auxiliary digraph `H` on `(A, A)`
with `|A| = m`, `100 ε ≤ d < 1`, `5 / ε ≤ m`, if `A` meets at least two cycles of `σ`, then
there exists either a 3-cycle or a 4-cycle supported in `H` whose right-multiplication strictly
decreases `numCycles σ`. -/
theorem exists_local_merge
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hd1 : d < 1) (hεd : 100 * ε ≤ d)
    {m : ℕ} (hm : (5 : ℝ) / ε ≤ (m : ℝ))
    {A : Finset T} (hA : A.card = m)
    {H : Finset (T × T)} (hreg : IsSuperregular ε d H A A)
    (σ : Equiv.Perm T)
    (hsplit : ∃ u ∈ A, ∃ v ∈ A, ¬ SameCycle σ u v) :
    (∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A,
      a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
      (a₁, a₂) ∈ H ∧ (a₂, a₃) ∈ H ∧ (a₃, a₁) ∈ H ∧
      numCycles (σ * c3 a₁ a₂ a₃) < numCycles σ) ∨
    (∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A,
      a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₂ ≠ a₃ ∧ a₂ ≠ a₄ ∧ a₃ ≠ a₄ ∧
      (a₁, a₂) ∈ H ∧ (a₂, a₃) ∈ H ∧ (a₃, a₄) ∈ H ∧ (a₄, a₁) ∈ H ∧
      numCycles (σ * c4 a₁ a₂ a₃ a₄) < numCycles σ) := by
  have hεm : (5 : ℝ) ≤ ε * (m : ℝ) := by
    have h := (div_le_iff₀ hε).mp hm
    linarith
  have hε_lt : ε < (1 : ℝ) / 100 := by linarith
  have hm500 : (500 : ℝ) < (m : ℝ) := by nlinarith
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  set k_thr := Nat.ceil (ε * (m : ℝ))
  have hk_ge : ε * (m : ℝ) ≤ (k_thr : ℝ) := Nat.le_ceil _
  have hk_pos : 1 ≤ k_thr := by
    have : (1 : ℝ) ≤ (k_thr : ℝ) := by linarith
    exact_mod_cast this
  have hk_lt : (k_thr : ℝ) < ε * (m : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
  have h5k_le : (5 * k_thr : ℝ) ≤ 6 * ε * (m : ℝ) := by linarith
  -- Case I: some cycle hits `A` in at least `(1 - d / 2) * m` vertices.
  by_cases hCase1 : ∃ b ∈ A, (1 - d / 2) * (m : ℝ) ≤ ((cycleClass σ b ∩ A).card : ℝ)
  · rcases hCase1 with ⟨b, hbA, hb_big⟩
    set C := cycleClass σ b ∩ A
    have hne_ex : ∃ a₁ ∈ A, ¬ SameCycle σ a₁ b := by
      rcases hsplit with ⟨u, huA, v, hvA, huv⟩
      by_cases hub : SameCycle σ u b
      · exact ⟨v, hvA, fun hvb => huv (sameCycle_trans hub (sameCycle_symm hvb))⟩
      · exact ⟨u, huA, hub⟩
    rcases hne_ex with ⟨a₁, ha₁A, ha₁_ne⟩
    have hAC_sub : C ⊆ A := Finset.inter_subset_right
    have hsdiff_card : ((A \ C).card : ℝ) ≤ (d / 2) * (m : ℝ) := by
      have h1 : (A \ C).card = m - C.card := by
        rw [Finset.card_sdiff hAC_sub, hA]
      have hle : C.card ≤ m := by rw [← hA]; exact Finset.card_le_card hAC_sub
      rw [h1, Nat.cast_sub hle]
      linarith
    have hout_C : 5 * k_thr ≤ (C.filter (fun v => (a₁, v) ∈ H)).card := by
      have hdeg := (abs_le.mp (hreg.2.1 a₁ ha₁A)).1
      rw [hA, pairArcCard_singleton_left] at hdeg
      have hcov : A.filter (fun v => (a₁, v) ∈ H) ⊆
          C.filter (fun v => (a₁, v) ∈ H) ∪ (A \ C) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hv ⊢
        by_cases hvC : v ∈ C
        · left; exact ⟨hvC, hv.2⟩
        · right; exact ⟨hv.1, hvC⟩
      have hle : ((A.filter (fun v => (a₁, v) ∈ H)).card : ℝ) ≤
          ((C.filter (fun v => (a₁, v) ∈ H)).card : ℝ) + ((A \ C).card : ℝ) := by
        have h1 := le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
        exact_mod_cast h1
      have hreal : (5 * k_thr : ℝ) ≤ ((C.filter (fun v => (a₁, v) ∈ H)).card : ℝ) := by
        nlinarith
      exact_mod_cast hreal
    have hin_C : 5 * k_thr ≤ (C.filter (fun v => (v, a₁) ∈ H)).card := by
      have hdeg := (abs_le.mp (hreg.2.2 a₁ ha₁A)).1
      rw [hA, pairArcCard_singleton_right] at hdeg
      have hcov : A.filter (fun v => (v, a₁) ∈ H) ⊆
          C.filter (fun v => (v, a₁) ∈ H) ∪ (A \ C) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hv ⊢
        by_cases hvC : v ∈ C
        · left; exact ⟨hvC, hv.2⟩
        · right; exact ⟨hv.1, hvC⟩
      have hle : ((A.filter (fun v => (v, a₁) ∈ H)).card : ℝ) ≤
          ((C.filter (fun v => (v, a₁) ∈ H)).card : ℝ) + ((A \ C).card : ℝ) := by
        have h1 := le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
        exact_mod_cast h1
      have hreal : (5 * k_thr : ℝ) ≤ ((C.filter (fun v => (v, a₁) ∈ H)).card : ℝ) := by
        nlinarith
      exact_mod_cast hreal
    rcases exists_c4_merge_of_large_nbrs hε hεd hk_pos hk_ge hA hreg.1 σ ha₁A hbA ha₁_ne
        hout_C hin_C with ⟨a₂, ha₂, a₃, ha₃, a₄, ha₄, hne12, hne13, hne14, hne23, hne24, hne34,
          h12, h23, h34, h41, hlt⟩
    exact Or.inr ⟨a₁, ha₁A, a₂, ha₂, a₃, ha₃, a₄, ha₄, hne12, hne13, hne14, hne23, hne24, hne34,
      h12, h23, h34, h41, hlt⟩
  · push_neg at hCase1
    -- Case II: some cycle hits `A` in `[m / 3, (1 - d / 2) * m)`.
    by_cases hCase2 : ∃ b ∈ A, (m : ℝ) / 3 ≤ ((cycleClass σ b ∩ A).card : ℝ)
    · rcases hCase2 with ⟨b, hbA, hb_mid⟩
      have hb_lt : ((cycleClass σ b ∩ A).card : ℝ) < (1 - d / 2) * (m : ℝ) := hCase1 b hbA
      set W := cycleClass σ b ∩ A
      set U := A \ W
      have hWA : W ⊆ A := Finset.inter_subset_right
      have hUA : U ⊆ A := Finset.sdiff_subset
      have hW_pos : 0 < W.card := by
        have : (0 : ℝ) < (W.card : ℝ) := by linarith
        exact_mod_cast this
      have hW_ge_eps : ε * (A.card : ℝ) ≤ (W.card : ℝ) := by rw [hA]; nlinarith
      have hU_card : (U.card : ℝ) = (m : ℝ) - (W.card : ℝ) := by
        have hle : W.card ≤ m := by rw [← hA]; exact Finset.card_le_card hWA
        rw [Finset.card_sdiff hWA, hA, Nat.cast_sub hle]
      have hU_gt : 2 * ε * (m : ℝ) < (U.card : ℝ) := by nlinarith
      let bad_out := U.filter (fun x => ((W.filter (fun y => (x, y) ∈ H)).card : ℝ) <
        (d - 2 * ε) * (W.card : ℝ))
      let bad_in := U.filter (fun x => ((W.filter (fun y => (y, x) ∈ H)).card : ℝ) <
        (d - 2 * ε) * (W.card : ℝ))
      have hbo : (bad_out.card : ℝ) < ε * (m : ℝ) := by
        have h := regular_bad_out_card_lt hε hreg.1 hUA hWA (by omega) hW_pos hW_ge_eps
        rwa [hA] at h
      have hbi : (bad_in.card : ℝ) < ε * (m : ℝ) := by
        have h := regular_bad_in_card_lt hε hreg.1 hWA hUA hW_pos (by omega) hW_ge_eps
        rwa [hA] at h
      have hgood_ne : (U \ (bad_out ∪ bad_in)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : U ⊆ bad_out ∪ bad_in := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle : (U.card : ℝ) ≤ (bad_out.card : ℝ) + (bad_in.card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        linarith
      rcases hgood_ne with ⟨a₁, ha₁⟩
      have ha₁U : a₁ ∈ U := (Finset.mem_sdiff.mp ha₁).1
      have ha₁A : a₁ ∈ A := hUA ha₁U
      have ha₁_not_W : a₁ ∉ W := (Finset.mem_sdiff.mp ha₁U).2
      have ha₁_ne : ¬ SameCycle σ a₁ b := fun h =>
        ha₁_not_W (Finset.mem_inter.mpr ⟨mem_cycleClass.mpr (sameCycle_symm h), ha₁A⟩)
      have ha₁_not_bo : a₁ ∉ bad_out :=
        fun h => (Finset.mem_sdiff.mp ha₁).2 (Finset.mem_union_left _ h)
      have ha₁_not_bi : a₁ ∉ bad_in :=
        fun h => (Finset.mem_sdiff.mp ha₁).2 (Finset.mem_union_right _ h)
      have hout_W : 5 * k_thr ≤ (W.filter (fun v => (a₁, v) ∈ H)).card := by
        have hge : (d - 2 * ε) * (W.card : ℝ) ≤ ((W.filter (fun v => (a₁, v) ∈ H)).card : ℝ) := by
          by_contra hlt; push_neg at hlt
          exact ha₁_not_bo (Finset.mem_filter.mpr ⟨ha₁U, hlt⟩)
        have hreal : (5 * k_thr : ℝ) ≤ ((W.filter (fun v => (a₁, v) ∈ H)).card : ℝ) := by
          nlinarith
        exact_mod_cast hreal
      have hin_W : 5 * k_thr ≤ (W.filter (fun v => (v, a₁) ∈ H)).card := by
        have hge : (d - 2 * ε) * (W.card : ℝ) ≤ ((W.filter (fun v => (v, a₁) ∈ H)).card : ℝ) := by
          by_contra hlt; push_neg at hlt
          exact ha₁_not_bi (Finset.mem_filter.mpr ⟨ha₁U, hlt⟩)
        have hreal : (5 * k_thr : ℝ) ≤ ((W.filter (fun v => (v, a₁) ∈ H)).card : ℝ) := by
          nlinarith
        exact_mod_cast hreal
      rcases exists_c4_merge_of_large_nbrs hε hεd hk_pos hk_ge hA hreg.1 σ ha₁A hbA ha₁_ne
          hout_W hin_W with ⟨a₂, ha₂, a₃, ha₃, a₄, ha₄, hne12, hne13, hne14, hne23, hne24, hne34,
            h12, h23, h34, h41, hlt⟩
      exact Or.inr ⟨a₁, ha₁A, a₂, ha₂, a₃, ha₃, a₄, ha₄, hne12, hne13, hne14, hne23, hne24, hne34,
        h12, h23, h34, h41, hlt⟩
    · push_neg at hCase2
      -- Case III: every cycle hits `A` in `< m / 3` vertices.
      let 𝒜 : Finset (Finset T) := A.image (fun x => cycleClass σ x ∩ A)
      have h𝒜_disj : (𝒜 : Set (Finset T)).PairwiseDisjoint id := by
        intro C₁ hC₁ C₂ hC₂ hne
        simp only [Finset.mem_coe, 𝒜, Finset.mem_image] at hC₁ hC₂
        rcases hC₁ with ⟨x₁, _, rfl⟩
        rcases hC₂ with ⟨x₂, _, rfl⟩
        have hnot : ¬ SameCycle σ x₁ x₂ := fun h => hne (by rw [cycleClass_eq_iff.mpr h])
        exact (cycleClass_disjoint_of_not_sameCycle hnot).mono
          Finset.inter_subset_left Finset.inter_subset_left
      have h𝒜_union : 𝒜.biUnion id = A := by
        ext x
        simp only [Finset.mem_biUnion, id_eq, 𝒜, Finset.mem_image]
        constructor
        · rintro ⟨C, ⟨_, _, rfl⟩, hx⟩; exact (Finset.mem_inter.mp hx).2
        · intro hx; exact ⟨cycleClass σ x ∩ A, ⟨x, hx, rfl⟩,
            Finset.mem_inter.mpr ⟨mem_cycleClass_self σ x, hx⟩⟩
      have h𝒜_sum : ∑ C ∈ 𝒜, C.card = m := by
        simpa [id] using (Finset.card_biUnion h𝒜_disj).symm.trans (by rw [h𝒜_union, hA])
      set B := m / 3 + 1
      have h𝒜_small : ∀ C ∈ 𝒜, C.card < B := by
        intro C hC
        rcases Finset.mem_image.mp hC with ⟨x, hxA, rfl⟩
        have hlt := hCase2 x hxA
        have hlt_nat : (cycleClass σ x ∩ A).card < m / 3 + 1 := by
          by_contra hge
          push_neg at hge
          have h1 : (m : ℝ) / 3 ≤ (m / 3 + 1 : ℕ) := by
            have : m < 3 * (m / 3 + 1) := by omega
            have : (m : ℝ) < 3 * ((m / 3 + 1 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have h2 : ((m / 3 + 1 : ℕ) : ℝ) ≤ ((cycleClass σ x ∩ A).card : ℝ) := by exact_mod_cast hge
          linarith
        exact hlt_nat
      have hB_le_m : B ≤ ∑ C ∈ 𝒜, C.card := by
        rw [h𝒜_sum]
        have : 500 < m := by exact_mod_cast hm500
        omega
      rcases exists_subset_sum_between 𝒜 Finset.card B (by omega) h𝒜_small hB_le_m with
        ⟨𝒰, h𝒰_sub, hU_ge, hU_lt⟩
      let 𝒲 := 𝒜 \ 𝒰
      let U := 𝒰.biUnion id
      let W := 𝒲.biUnion id
      have hU_card_eq : U.card = ∑ C ∈ 𝒰, C.card :=
        Finset.card_biUnion (h𝒜_disj.subset h𝒰_sub)
      have hW_card_eq : W.card = ∑ C ∈ 𝒲, C.card :=
        Finset.card_biUnion (h𝒜_disj.subset Finset.sdiff_subset)
      have hUW_disj : Disjoint U W := by
        rw [Finset.disjoint_biUnion_left]
        intro C₁ hC₁
        rw [Finset.disjoint_biUnion_right]
        intro C₂ hC₂
        exact h𝒜_disj (h𝒰_sub hC₁) (Finset.sdiff_subset hC₂)
          (fun h => (Finset.mem_sdiff.mp hC₂).2 (h ▸ hC₁))
      have hUW_union : U ∪ W = A := by
        rw [← h𝒜_union]
        ext x
        simp only [U, W, 𝒲, Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff, id_eq]
        constructor
        · rintro (⟨C, hC, hx⟩ | ⟨C, ⟨hC, _⟩, hx⟩)
          · exact ⟨C, h𝒰_sub hC, hx⟩
          · exact ⟨C, hC, hx⟩
        · rintro ⟨C, hC, hx⟩
          by_cases h : C ∈ 𝒰
          · exact Or.inl ⟨C, h, hx⟩
          · exact Or.inr ⟨C, ⟨hC, h⟩, hx⟩
      have hUA : U ⊆ A := hUW_union ▸ Finset.subset_union_left
      have hWA : W ⊆ A := hUW_union ▸ Finset.subset_union_right
      have hUW_sum : U.card + W.card = m := by
        rw [← Finset.card_union_of_disjoint hUW_disj, hUW_union, hA]
      have hm_nat : 500 < m := by exact_mod_cast hm500
      have hU_real_gt : 2 * ε * (m : ℝ) < (U.card : ℝ) := by
        have h1 : m / 3 + 1 ≤ U.card := by omega
        have h2 : (m : ℝ) / 3 ≤ (U.card : ℝ) := by
          have : m ≤ 3 * U.card := by omega
          have : (m : ℝ) ≤ 3 * (U.card : ℝ) := by exact_mod_cast this
          linarith
        nlinarith
      have hW_real_ge : (32 : ℝ) / 100 * (m : ℝ) ≤ (W.card : ℝ) := by
        have h1 : 32 * m ≤ 100 * W.card := by omega
        have h2 : (32 : ℝ) * (m : ℝ) ≤ 100 * (W.card : ℝ) := by exact_mod_cast h1
        linarith
      have hW_pos : 0 < W.card := by omega
      have hW_ge_eps : ε * (A.card : ℝ) ≤ (W.card : ℝ) := by rw [hA]; nlinarith
      -- Pick `a₁ ∈ U` with large out- and in-neighborhoods in `W`.
      let bad_out := U.filter (fun x => ((W.filter (fun y => (x, y) ∈ H)).card : ℝ) <
        (d - 2 * ε) * (W.card : ℝ))
      let bad_in := U.filter (fun x => ((W.filter (fun y => (y, x) ∈ H)).card : ℝ) <
        (d - 2 * ε) * (W.card : ℝ))
      have hbo : (bad_out.card : ℝ) < ε * (m : ℝ) := by
        have h := regular_bad_out_card_lt hε hreg.1 hUA hWA (by omega) hW_pos hW_ge_eps
        rwa [hA] at h
      have hbi : (bad_in.card : ℝ) < ε * (m : ℝ) := by
        have h := regular_bad_in_card_lt hε hreg.1 hWA hUA hW_pos (by omega) hW_ge_eps
        rwa [hA] at h
      have hgood_ne : (U \ (bad_out ∪ bad_in)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : U ⊆ bad_out ∪ bad_in := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle : (U.card : ℝ) ≤ (bad_out.card : ℝ) + (bad_in.card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        linarith
      rcases hgood_ne with ⟨a₁, ha₁⟩
      have ha₁U : a₁ ∈ U := (Finset.mem_sdiff.mp ha₁).1
      have ha₁A : a₁ ∈ A := hUA ha₁U
      have ha₁_not_bo : a₁ ∉ bad_out :=
        fun h => (Finset.mem_sdiff.mp ha₁).2 (Finset.mem_union_left _ h)
      have ha₁_not_bi : a₁ ∉ bad_in :=
        fun h => (Finset.mem_sdiff.mp ha₁).2 (Finset.mem_union_right _ h)
      set X := W.filter (fun y => (a₁, y) ∈ H)
      set Y := W.filter (fun y => (y, a₁) ∈ H)
      have hX_ge : 30 * ε * (m : ℝ) ≤ (X.card : ℝ) := by
        have hge : (d - 2 * ε) * (W.card : ℝ) ≤ (X.card : ℝ) := by
          by_contra hlt; push_neg at hlt
          exact ha₁_not_bo (Finset.mem_filter.mpr ⟨ha₁U, hlt⟩)
        nlinarith
      have hY_ge : 30 * ε * (m : ℝ) ≤ (Y.card : ℝ) := by
        have hge : (d - 2 * ε) * (W.card : ℝ) ≤ (Y.card : ℝ) := by
          by_contra hlt; push_neg at hlt
          exact ha₁_not_bi (Finset.mem_filter.mpr ⟨ha₁U, hlt⟩)
        nlinarith
      -- Subcase III.a: some cycle `C ∈ 𝒲` contains `≥ 5 k_thr` of both `X` and `Y`.
      by_cases hIIIa : ∃ C ∈ 𝒲, 5 * k_thr ≤ (C ∩ X).card ∧ 5 * k_thr ≤ (C ∩ Y).card
      · rcases hIIIa with ⟨C, hC𝒲, hCX, hCY⟩
        have hC𝒜 : C ∈ 𝒜 := Finset.sdiff_subset hC𝒲
        rcases Finset.mem_image.mp hC𝒜 with ⟨b, hbA, rfl⟩
        have hCW : cycleClass σ b ∩ A ⊆ W := Finset.subset_biUnion_of_mem id hC𝒲
        have ha₁_not_C : a₁ ∉ cycleClass σ b ∩ A :=
          fun h => Finset.disjoint_left.mp hUW_disj ha₁U (hCW h)
        have ha₁_ne : ¬ SameCycle σ a₁ b := fun h =>
          ha₁_not_C (Finset.mem_inter.mpr ⟨mem_cycleClass.mpr (sameCycle_symm h), ha₁A⟩)
        have hCX_eq : (cycleClass σ b ∩ A) ∩ X = (cycleClass σ b ∩ A).filter (fun v => (a₁, v) ∈ H) := by
          ext v; constructor <;> intro hv
          · rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨h1, (Finset.mem_filter.mp h2).2⟩
          · rcases Finset.mem_filter.mp hv with ⟨h1, h2⟩
            exact Finset.mem_inter.mpr ⟨h1, Finset.mem_filter.mpr ⟨hCW h1, h2⟩⟩
        have hCY_eq : (cycleClass σ b ∩ A) ∩ Y = (cycleClass σ b ∩ A).filter (fun v => (v, a₁) ∈ H) := by
          ext v; constructor <;> intro hv
          · rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨h1, (Finset.mem_filter.mp h2).2⟩
          · rcases Finset.mem_filter.mp hv with ⟨h1, h2⟩
            exact Finset.mem_inter.mpr ⟨h1, Finset.mem_filter.mpr ⟨hCW h1, h2⟩⟩
        rw [hCX_eq] at hCX; rw [hCY_eq] at hCY
        rcases exists_c4_merge_of_large_nbrs hε hεd hk_pos hk_ge hA hreg.1 σ ha₁A hbA ha₁_ne
            hCX hCY with ⟨a₂, ha₂, a₃, ha₃, a₄, ha₄, hne12, hne13, hne14, hne23, hne24, hne34,
              h12, h23, h34, h41, hlt⟩
        exact Or.inr ⟨a₁, ha₁A, a₂, ha₂, a₃, ha₃, a₄, ha₄, hne12, hne13, hne14, hne23, hne24, hne34,
          h12, h23, h34, h41, hlt⟩
      · -- Subcase III.b: find disjoint subfamilies `𝒫, 𝒬 ⊆ 𝒲` with `|X ∩ ⋃ 𝒫| ≥ ε m` and `|Y ∩ ⋃ 𝒬| ≥ ε m`.
        push_neg at hIIIa
        have hsum_inter : ∀ (𝒮 : Finset (Finset T)) (Z : Finset T), 𝒮 ⊆ 𝒲 →
            ((𝒮.biUnion id) ∩ Z).card = ∑ C ∈ 𝒮, (C ∩ Z).card := by
          intro 𝒮 Z h𝒮
          have heq : (𝒮.biUnion id) ∩ Z = 𝒮.biUnion (fun C => C ∩ Z) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
            exact ⟨fun ⟨⟨C, hC, hx⟩, hz⟩ => ⟨C, hC, hx, hz⟩,
                   fun ⟨C, hC, hx, hz⟩ => ⟨⟨C, hC, hx⟩, hz⟩⟩
          rw [heq]
          refine Finset.card_biUnion ?_
          intro C₁ hC₁ C₂ hC₂ hne
          exact (h𝒜_disj (Finset.sdiff_subset (h𝒮 hC₁)) (Finset.sdiff_subset (h𝒮 hC₂)) hne).mono
            Finset.inter_subset_left Finset.inter_subset_left
        have hsplit_PQ : ∃ famP famQ : Finset (Finset T), famP ⊆ 𝒲 ∧ famQ ⊆ 𝒲 ∧ Disjoint famP famQ ∧
            ε * (m : ℝ) ≤ (((famP.biUnion id) ∩ X).card : ℝ) ∧
            ε * (m : ℝ) ≤ (((famQ.biUnion id) ∩ Y).card : ℝ) := by
          let 𝒲₁ := 𝒲.filter (fun C => (C ∩ X).card < 5 * k_thr)
          let 𝒲₂ := 𝒲 \ 𝒲₁
          have h𝒲₁_sub : 𝒲₁ ⊆ 𝒲 := Finset.filter_subset _ _
          have h𝒲₂_sub : 𝒲₂ ⊆ 𝒲 := Finset.sdiff_subset
          have h𝒲_disj : Disjoint 𝒲₁ 𝒲₂ := Finset.disjoint_sdiff
          have hX_split : (((𝒲₁.biUnion id) ∩ X).card : ℝ) + (((𝒲₂.biUnion id) ∩ X).card : ℝ) = (X.card : ℝ) := by
            rw [hsum_inter 𝒲₁ X h𝒲₁_sub, hsum_inter 𝒲₂ X h𝒲₂_sub, ← Nat.cast_add,
                ← Finset.sum_union h𝒲_disj, Finset.union_sdiff_of_subset h𝒲₁_sub,
                ← hsum_inter 𝒲 X (Finset.Subset.refl _)]
            have hWX : W ∩ X = X := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
            rw [hWX]
          have hY_split : (((𝒲₁.biUnion id) ∩ Y).card : ℝ) + (((𝒲₂.biUnion id) ∩ Y).card : ℝ) = (Y.card : ℝ) := by
            rw [hsum_inter 𝒲₁ Y h𝒲₁_sub, hsum_inter 𝒲₂ Y h𝒲₂_sub, ← Nat.cast_add,
                ← Finset.sum_union h𝒲_disj, Finset.union_sdiff_of_subset h𝒲₁_sub,
                ← hsum_inter 𝒲 Y (Finset.Subset.refl _)]
            have hWY : W ∩ Y = Y := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
            rw [hWY]
          by_cases h1 : ε * (m : ℝ) ≤ (((𝒲₁.biUnion id) ∩ X).card : ℝ) ∧
                        ε * (m : ℝ) ≤ (((𝒲₂.biUnion id) ∩ Y).card : ℝ)
          · exact ⟨𝒲₁, 𝒲₂, h𝒲₁_sub, h𝒲₂_sub, h𝒲_disj, h1.1, h1.2⟩
          · by_cases h2 : ε * (m : ℝ) ≤ (((𝒲₂.biUnion id) ∩ X).card : ℝ) ∧
                          ε * (m : ℝ) ≤ (((𝒲₁.biUnion id) ∩ Y).card : ℝ)
            · exact ⟨𝒲₂, 𝒲₁, h𝒲₂_sub, h𝒲₁_sub, h𝒲_disj.symm, h2.1, h2.2⟩
            · by_cases hX1_lt : (((𝒲₁.biUnion id) ∩ X).card : ℝ) < ε * (m : ℝ)
              · have hX2_ge : 29 * ε * (m : ℝ) ≤ (((𝒲₂.biUnion id) ∩ X).card : ℝ) := by linarith
                have hY1_lt : (((𝒲₁.biUnion id) ∩ Y).card : ℝ) < ε * (m : ℝ) := by
                  by_contra hge; push_neg at hge; exact h2 ⟨by nlinarith, hge⟩
                have hY2_ge : 29 * ε * (m : ℝ) ≤ (((𝒲₂.biUnion id) ∩ Y).card : ℝ) := by linarith
                have hY2_small : ∀ C ∈ 𝒲₂, (C ∩ Y).card < 5 * k_thr := by
                  intro C hC
                  have hC𝒲 : C ∈ 𝒲 := h𝒲₂_sub hC
                  have hnot1 : ¬ (C ∩ X).card < 5 * k_thr := by
                    intro hlt
                    exact (Finset.mem_sdiff.mp hC).2 (Finset.mem_filter.mpr ⟨hC𝒲, hlt⟩)
                  exact hIIIa C hC𝒲 (by omega)
                have hY2_big : 5 * k_thr ≤ ∑ C ∈ 𝒲₂, (C ∩ Y).card := by
                  rw [← hsum_inter 𝒲₂ Y h𝒲₂_sub]
                  have : (5 * k_thr : ℝ) ≤ (((𝒲₂.biUnion id) ∩ Y).card : ℝ) := by linarith
                  exact_mod_cast this
                rcases exists_subset_sum_between 𝒲₂ (fun C => (C ∩ Y).card) (5 * k_thr) (by omega)
                    hY2_small hY2_big with ⟨famQ, hQ_sub, hQY_ge, hQY_lt⟩
                let famQ' := 𝒲₂ \ famQ
                have hQ'_sub : famQ' ⊆ 𝒲₂ := Finset.sdiff_subset
                have hQ_disj : Disjoint famQ famQ' := Finset.disjoint_sdiff
                have hQY1 : ε * (m : ℝ) ≤ (((famQ.biUnion id) ∩ Y).card : ℝ) := by
                  rw [hsum_inter famQ Y (hQ_sub.trans h𝒲₂_sub)]
                  have : (5 * k_thr : ℝ) ≤ ((∑ C ∈ famQ, (C ∩ Y).card : ℕ) : ℝ) := by exact_mod_cast hQY_ge
                  linarith
                have hQY2 : ε * (m : ℝ) ≤ (((famQ'.biUnion id) ∩ Y).card : ℝ) := by
                  have hsum_eq : ∑ C ∈ famQ, (C ∩ Y).card + ∑ C ∈ famQ', (C ∩ Y).card =
                      ∑ C ∈ 𝒲₂, (C ∩ Y).card := by
                    rw [← Finset.sum_union hQ_disj, Finset.union_sdiff_of_subset hQ_sub]
                  rw [hsum_inter famQ' Y (hQ'_sub.trans h𝒲₂_sub)]
                  have h1 : (((famQ.biUnion id) ∩ Y).card : ℝ) < 12 * ε * (m : ℝ) := by
                    rw [hsum_inter famQ Y (hQ_sub.trans h𝒲₂_sub)]
                    have : ((∑ C ∈ famQ, (C ∩ Y).card : ℕ) : ℝ) < (2 * (5 * k_thr) : ℝ) := by
                      exact_mod_cast hQY_lt
                    linarith
                  have h2 : (((famQ.biUnion id) ∩ Y).card : ℝ) + ((∑ C ∈ famQ', (C ∩ Y).card : ℕ) : ℝ) =
                      (((𝒲₂.biUnion id) ∩ Y).card : ℝ) := by
                    rw [hsum_inter famQ Y (hQ_sub.trans h𝒲₂_sub), hsum_inter 𝒲₂ Y h𝒲₂_sub]
                    exact_mod_cast hsum_eq
                  linarith
                have hQX_split : (((famQ.biUnion id) ∩ X).card : ℝ) + (((famQ'.biUnion id) ∩ X).card : ℝ) =
                    (((𝒲₂.biUnion id) ∩ X).card : ℝ) := by
                  rw [hsum_inter famQ X (hQ_sub.trans h𝒲₂_sub),
                      hsum_inter famQ' X (hQ'_sub.trans h𝒲₂_sub),
                      hsum_inter 𝒲₂ X h𝒲₂_sub, ← Nat.cast_add,
                      ← Finset.sum_union hQ_disj, Finset.union_sdiff_of_subset hQ_sub]
                by_cases hQX : ε * (m : ℝ) ≤ (((famQ.biUnion id) ∩ X).card : ℝ)
                · exact ⟨famQ, famQ', hQ_sub.trans h𝒲₂_sub, hQ'_sub.trans h𝒲₂_sub, hQ_disj, hQX, hQY2⟩
                · exact ⟨famQ', famQ, hQ'_sub.trans h𝒲₂_sub, hQ_sub.trans h𝒲₂_sub, hQ_disj.symm,
                    by linarith, hQY1⟩
              · push_neg at hX1_lt
                have hY2_lt : (((𝒲₂.biUnion id) ∩ Y).card : ℝ) < ε * (m : ℝ) := by
                  by_contra hge; push_neg at hge; exact h1 ⟨hX1_lt, hge⟩
                have hY1_ge : 29 * ε * (m : ℝ) ≤ (((𝒲₁.biUnion id) ∩ Y).card : ℝ) := by linarith
                have hX2_lt : (((𝒲₂.biUnion id) ∩ X).card : ℝ) < ε * (m : ℝ) := by
                  by_contra hge; push_neg at hge; exact h2 ⟨hge, by linarith⟩
                have hX1_ge : 29 * ε * (m : ℝ) ≤ (((𝒲₁.biUnion id) ∩ X).card : ℝ) := by linarith
                have hX1_small : ∀ C ∈ 𝒲₁, (C ∩ X).card < 5 * k_thr :=
                  fun C hC => (Finset.mem_filter.mp hC).2
                have hX1_big : 5 * k_thr ≤ ∑ C ∈ 𝒲₁, (C ∩ X).card := by
                  rw [← hsum_inter 𝒲₁ X h𝒲₁_sub]
                  have : (5 * k_thr : ℝ) ≤ (((𝒲₁.biUnion id) ∩ X).card : ℝ) := by linarith
                  exact_mod_cast this
                rcases exists_subset_sum_between 𝒲₁ (fun C => (C ∩ X).card) (5 * k_thr) (by omega)
                    hX1_small hX1_big with ⟨famP, hP_sub, hPX_ge, hPX_lt⟩
                let famP' := 𝒲₁ \ famP
                have hP'_sub : famP' ⊆ 𝒲₁ := Finset.sdiff_subset
                have hP_disj : Disjoint famP famP' := Finset.disjoint_sdiff
                have hPX1 : ε * (m : ℝ) ≤ (((famP.biUnion id) ∩ X).card : ℝ) := by
                  rw [hsum_inter famP X (hP_sub.trans h𝒲₁_sub)]
                  have : (5 * k_thr : ℝ) ≤ ((∑ C ∈ famP, (C ∩ X).card : ℕ) : ℝ) := by exact_mod_cast hPX_ge
                  linarith
                have hPX2 : ε * (m : ℝ) ≤ (((famP'.biUnion id) ∩ X).card : ℝ) := by
                  have hsum_eq : ∑ C ∈ famP, (C ∩ X).card + ∑ C ∈ famP', (C ∩ X).card =
                      ∑ C ∈ 𝒲₁, (C ∩ X).card := by
                    rw [← Finset.sum_union hP_disj, Finset.union_sdiff_of_subset hP_sub]
                  rw [hsum_inter famP' X (hP'_sub.trans h𝒲₁_sub)]
                  have h1 : (((famP.biUnion id) ∩ X).card : ℝ) < 12 * ε * (m : ℝ) := by
                    rw [hsum_inter famP X (hP_sub.trans h𝒲₁_sub)]
                    have : ((∑ C ∈ famP, (C ∩ X).card : ℕ) : ℝ) < (2 * (5 * k_thr) : ℝ) := by
                      exact_mod_cast hPX_lt
                    linarith
                  have h2 : (((famP.biUnion id) ∩ X).card : ℝ) + ((∑ C ∈ famP', (C ∩ X).card : ℕ) : ℝ) =
                      (((𝒲₁.biUnion id) ∩ X).card : ℝ) := by
                    rw [hsum_inter famP X (hP_sub.trans h𝒲₁_sub), hsum_inter 𝒲₁ X h𝒲₁_sub]
                    exact_mod_cast hsum_eq
                  linarith
                have hPY_split : (((famP.biUnion id) ∩ Y).card : ℝ) + (((famP'.biUnion id) ∩ Y).card : ℝ) =
                    (((𝒲₁.biUnion id) ∩ Y).card : ℝ) := by
                  rw [hsum_inter famP Y (hP_sub.trans h𝒲₁_sub),
                      hsum_inter famP' Y (hP'_sub.trans h𝒲₁_sub),
                      hsum_inter 𝒲₁ Y h𝒲₁_sub, ← Nat.cast_add,
                      ← Finset.sum_union hP_disj, Finset.union_sdiff_of_subset hP_sub]
                by_cases hPY : ε * (m : ℝ) ≤ (((famP.biUnion id) ∩ Y).card : ℝ)
                · exact ⟨famP', famP, hP'_sub.trans h𝒲₁_sub, hP_sub.trans h𝒲₁_sub, hP_disj.symm, hPX2, hPY⟩
                · exact ⟨famP, famP', hP_sub.trans h𝒲₁_sub, hP'_sub.trans h𝒲₁_sub, hP_disj,
                    hPX1, by linarith⟩
        rcases hsplit_PQ with ⟨famP, famQ, hP_sub, hQ_sub, hPQ_disj, hX'_ge, hY'_ge⟩
        set X' := (famP.biUnion id) ∩ X
        set Y' := (famQ.biUnion id) ∩ Y
        have hX'_A : X' ⊆ A := (Finset.inter_subset_right.trans (Finset.filter_subset _ _)).trans hWA
        have hY'_A : Y' ⊆ A := (Finset.inter_subset_right.trans (Finset.filter_subset _ _)).trans hWA
        have hX'_pos : 0 < X'.card := by
          have : (0 : ℝ) < (X'.card : ℝ) := by linarith
          exact_mod_cast this
        have hY'_pos : 0 < Y'.card := by
          have : (0 : ℝ) < (Y'.card : ℝ) := by linarith
          exact_mod_cast this
        rcases exists_arc_of_regular hreg.1 (by linarith) hX'_A hY'_A
            (by rw [hA]; exact hX'_ge) (by rw [hA]; exact hY'_ge) hX'_pos hY'_pos with
          ⟨a₂, ha₂X', a₃, ha₃Y', h23_H⟩
        have ha₂A : a₂ ∈ A := hX'_A ha₂X'
        have ha₃A : a₃ ∈ A := hY'_A ha₃Y'
        have h12_H : (a₁, a₂) ∈ H := (Finset.mem_filter.mp (Finset.mem_inter.mp ha₂X').2).2
        have h31_H : (a₃, a₁) ∈ H := (Finset.mem_filter.mp (Finset.mem_inter.mp ha₃Y').2).2
        have h12_cyc : ¬ SameCycle σ a₁ a₂ := by
          intro h
          have ha₂W : a₂ ∈ W := (Finset.mem_filter.mp (Finset.mem_inter.mp ha₂X').2).1
          rcases Finset.mem_biUnion.mp ha₁U with ⟨C₁, hC₁𝒰, ha₁C₁⟩
          rcases Finset.mem_image.mp (h𝒰_sub hC₁𝒰) with ⟨x₁, _, rfl⟩
          have ha₂C₁ : a₂ ∈ cycleClass σ x₁ ∩ A :=
            Finset.mem_inter.mpr ⟨mem_cycleClass.mpr
              (sameCycle_trans (mem_cycleClass.mp (Finset.mem_inter.mp ha₁C₁).1) h), ha₂A⟩
          have ha₂U : a₂ ∈ U := Finset.mem_biUnion.mpr ⟨cycleClass σ x₁ ∩ A, hC₁𝒰, ha₂C₁⟩
          exact Finset.disjoint_left.mp hUW_disj ha₂U ha₂W
        have h13_cyc : ¬ SameCycle σ a₁ a₃ := by
          intro h
          have ha₃W : a₃ ∈ W := (Finset.mem_filter.mp (Finset.mem_inter.mp ha₃Y').2).1
          rcases Finset.mem_biUnion.mp ha₁U with ⟨C₁, hC₁𝒰, ha₁C₁⟩
          rcases Finset.mem_image.mp (h𝒰_sub hC₁𝒰) with ⟨x₁, _, rfl⟩
          have ha₃C₁ : a₃ ∈ cycleClass σ x₁ ∩ A :=
            Finset.mem_inter.mpr ⟨mem_cycleClass.mpr
              (sameCycle_trans (mem_cycleClass.mp (Finset.mem_inter.mp ha₁C₁).1) h), ha₃A⟩
          have ha₃U : a₃ ∈ U := Finset.mem_biUnion.mpr ⟨cycleClass σ x₁ ∩ A, hC₁𝒰, ha₃C₁⟩
          exact Finset.disjoint_left.mp hUW_disj ha₃U ha₃W
        have h23_cyc : ¬ SameCycle σ a₂ a₃ := by
          intro h
          rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp ha₂X').1 with ⟨C₂, hC₂P, ha₂C₂⟩
          rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp ha₃Y').1 with ⟨C₃, hC₃Q, ha₃C₃⟩
          have hC_ne : C₂ ≠ C₃ := fun heq =>
            Finset.disjoint_left.mp hPQ_disj hC₂P (heq ▸ hC₃Q)
          rcases Finset.mem_image.mp (Finset.sdiff_subset (hP_sub hC₂P)) with ⟨x₂, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.sdiff_subset (hQ_sub hC₃Q)) with ⟨x₃, _, rfl⟩
          have hsame : SameCycle σ x₂ x₃ :=
            sameCycle_trans (mem_cycleClass.mp (Finset.mem_inter.mp ha₂C₂).1)
              (sameCycle_trans h (sameCycle_symm (mem_cycleClass.mp (Finset.mem_inter.mp ha₃C₃).1)))
          exact hC_ne (by rw [cycleClass_eq_iff.mpr hsame])
        exact Or.inl ⟨a₁, ha₁A, a₂, ha₂A, a₃, ha₃A,
          fun h => h12_cyc (h ▸ sameCycle_refl σ a₁),
          fun h => h13_cyc (h ▸ sameCycle_refl σ a₁),
          fun h => h23_cyc (h ▸ sameCycle_refl σ a₂),
          h12_H, h23_H, h31_H,
          numCycles_mul_c3_lt h12_cyc h13_cyc h23_cyc⟩

end LocalMerge

end ErdosFaberLovasz.Impl.Thm39MergeL45.SuperregMerge
