import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc.ExcSplit

/-!
# Greedy construction of the balanced exceptional core `Be` and its dyadic layers `E`

Builds `Be ⊆ D` with exact degree `rE = 2^t` on every `x ∈ V0`, `dOut + dIn ≤ rE / 16 + 1`
on every `v ∉ V0`, and `clusterOut + clusterIn ≤ (d / 200) * m * rE` on every cluster `c`,
then invokes `exists_dyadic_exc_split` to produce `E : Fin (2^t) → Finset (V × V)`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux

section ExcCore

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma sum_nonV0_deg_eq_card {V0 : Finset V} {B : Finset (V × V)}
    (hcross : ∀ a ∈ B, (a.1 ∈ V0 ∧ a.2 ∉ V0) ∨ (a.1 ∉ V0 ∧ a.2 ∈ V0)) :
    ∑ v ∈ Finset.univ.filter (fun v : V => v ∉ V0), (dOut B v + dIn B v) = B.card := by
  classical
  have hdisj : Disjoint (B.filter (fun a => a.1 ∉ V0)) (B.filter (fun a => a.2 ∉ V0)) := by
    rw [Finset.disjoint_left]; intro a h1 h2
    rcases hcross a (Finset.mem_filter.1 h1).1 with ⟨h, _⟩ | ⟨_, h⟩
    · exact (Finset.mem_filter.1 h1).2 h
    · exact (Finset.mem_filter.1 h2).2 h
  have hunion : B = B.filter (fun a => a.1 ∉ V0) ∪ B.filter (fun a => a.2 ∉ V0) := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ha; rcases hcross a ha with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr ⟨ha, h2⟩
      · exact Or.inl ⟨ha, h1⟩
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have h1 : (B.filter (fun a => a.1 ∉ V0)).card =
      ∑ v ∈ Finset.univ.filter (fun v : V => v ∉ V0), dOut B v := by
    have hbi : B.filter (fun a => a.1 ∉ V0) =
        (Finset.univ.filter (fun v : V => v ∉ V0)).biUnion (fun v => B.filter (fun a => a.1 = v)) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨ha, hv⟩ => ⟨a.1, hv, ha, rfl⟩, fun ⟨v, hv, ha, h⟩ => ⟨ha, h ▸ hv⟩⟩
    rw [hbi, Finset.card_biUnion]
    · rfl
    · intro u _ w _ huw; rw [Finset.disjoint_left]; intro a ha hb
      exact huw ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  have h2 : (B.filter (fun a => a.2 ∉ V0)).card =
      ∑ v ∈ Finset.univ.filter (fun v : V => v ∉ V0), dIn B v := by
    have hbi : B.filter (fun a => a.2 ∉ V0) =
        (Finset.univ.filter (fun v : V => v ∉ V0)).biUnion (fun v => B.filter (fun a => a.2 = v)) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨ha, hv⟩ => ⟨a.2, hv, ha, rfl⟩, fun ⟨v, hv, ha, h⟩ => ⟨ha, h ▸ hv⟩⟩
    rw [hbi, Finset.card_biUnion]
    · rfl
    · intro u _ w _ huw; rw [Finset.disjoint_left]; intro a ha hb
      exact huw ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  calc ∑ v ∈ Finset.univ.filter (fun v : V => v ∉ V0), (dOut B v + dIn B v)
      = (∑ v ∈ Finset.univ.filter (fun v : V => v ∉ V0), dOut B v) +
        (∑ v ∈ Finset.univ.filter (fun v : V => v ∉ V0), dIn B v) := Finset.sum_add_distrib
    _ = (B.filter (fun a => a.1 ∉ V0)).card + (B.filter (fun a => a.2 ∉ V0)).card := by rw [← h1, ← h2]
    _ = (B.filter (fun a => a.1 ∉ V0) ∪ B.filter (fun a => a.2 ∉ V0)).card :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ = B.card := by rw [← hunion]

private lemma sum_cluster_deg_eq_card {L : ℕ} {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hV_cover : ∀ v : V, v ∈ V0 ∨ ∃ c : Fin L, v ∈ Vc c)
    {B : Finset (V × V)}
    (hcross : ∀ a ∈ B, (a.1 ∈ V0 ∧ a.2 ∉ V0) ∨ (a.1 ∉ V0 ∧ a.2 ∈ V0)) :
    ∑ c : Fin L, (clusterOut Vc B c + clusterIn Vc B c) = B.card := by
  classical
  have h1 : ∀ c : Fin L, clusterOut Vc B c = ∑ v ∈ Vc c, dOut B v := by
    intro c; unfold clusterOut
    have hbi : B.filter (fun a => a.1 ∈ Vc c) = (Vc c).biUnion (fun v => B.filter (fun a => a.1 = v)) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨ha, hv⟩ => ⟨a.1, hv, ha, rfl⟩, fun ⟨v, hv, ha, h⟩ => ⟨ha, h ▸ hv⟩⟩
    rw [hbi, Finset.card_biUnion]
    · rfl
    · intro u _ w _ huw; rw [Finset.disjoint_left]; intro a ha hb
      exact huw ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  have h2 : ∀ c : Fin L, clusterIn Vc B c = ∑ v ∈ Vc c, dIn B v := by
    intro c; unfold clusterIn
    have hbi : B.filter (fun a => a.2 ∈ Vc c) = (Vc c).biUnion (fun v => B.filter (fun a => a.2 = v)) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨ha, hv⟩ => ⟨a.2, hv, ha, rfl⟩, fun ⟨v, hv, ha, h⟩ => ⟨ha, h ▸ hv⟩⟩
    rw [hbi, Finset.card_biUnion]
    · rfl
    · intro u _ w _ huw; rw [Finset.disjoint_left]; intro a ha hb
      exact huw ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  have hcov : (Finset.univ : Finset (Fin L)).biUnion Vc = Finset.univ.filter (fun v : V => v ∉ V0) := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨c, hc⟩ hv0; exact Finset.disjoint_left.1 (hV0_disj c) hv0 hc
    · intro hv; rcases hV_cover v with hv0 | ⟨c, hc⟩
      · exact absurd hv0 hv
      · exact ⟨c, hc⟩
  calc ∑ c : Fin L, (clusterOut Vc B c + clusterIn Vc B c)
      = ∑ c : Fin L, ∑ v ∈ Vc c, (dOut B v + dIn B v) := by
        refine Finset.sum_congr rfl fun c _ => by rw [h1 c, h2 c, Finset.sum_add_distrib]
    _ = ∑ v ∈ (Finset.univ : Finset (Fin L)).biUnion Vc, (dOut B v + dIn B v) := by
        rw [Finset.sum_biUnion (fun i _ j _ hij => hVc_disj i j hij)]
    _ = ∑ v ∈ Finset.univ.filter (fun v : V => v ∉ V0), (dOut B v + dIn B v) := by rw [hcov]
    _ = B.card := sum_nonV0_deg_eq_card hcross

/-- Greedy construction of a balanced `rE = 2^t`-regular exceptional core `Be ⊆ D`
and its `2^t` dyadic complete exceptional layers `E`. -/
theorem build_exc_core_and_layers {L m : ℕ}
    (D : Finset (V × V)) (r : ℕ) (hD_reg : IsDigraphRegular D r)
    (V0 : Finset V) (Vc : Fin L → Finset V)
    (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hV_cover : ∀ v : V, v ∈ V0 ∨ ∃ c : Fin L, v ∈ Vc c)
    (d δ0 : ℝ) (hd0 : 0 < d)
    (t : ℕ) (hrE_ge : 256 ≤ 2 ^ t)
    (hm_ge : (1000 / d : ℝ) ≤ (m : ℝ))
    (hV0_small : (33 + 800 / d) * (V0.card : ℝ) ≤ (δ0 / 4) * (Fintype.card V : ℝ))
    (hr_gt : (δ0 / 2) * (Fintype.card V : ℝ) < (r : ℝ))
    (hrE_le : ((2 ^ t : ℕ) : ℝ) ≤ (δ0 / 4) * (Fintype.card V : ℝ)) :
    ∃ (Be : Finset (V × V)) (E : Fin (2 ^ t) → Finset (V × V)),
      Be ⊆ D ∧
      (∀ j1 j2 : Fin (2 ^ t), j1 ≠ j2 → Disjoint (E j1) (E j2)) ∧
      Be = Finset.univ.biUnion E ∧
      (∀ j : Fin (2 ^ t), FullException V0 (E j)) ∧
      (∀ j : Fin (2 ^ t), ∀ v : V, v ∉ V0 → dOut (E j) v + dIn (E j) v ≤ 1) ∧
      (∀ (q b : ℕ), (b + 1) * 2 ^ q ≤ 2 ^ t → ∀ v : V, v ∉ V0 →
        dOut ((Finset.univ.filter (fun j : Fin (2 ^ t) =>
          b * 2 ^ q ≤ j.1 ∧ j.1 < (b + 1) * 2 ^ q)).biUnion E) v +
        dIn ((Finset.univ.filter (fun j : Fin (2 ^ t) =>
          b * 2 ^ q ≤ j.1 ∧ j.1 < (b + 1) * 2 ^ q)).biUnion E) v ≤ 2 ^ q / 8 + 2) ∧
      (∀ j : Fin (2 ^ t), ∀ c : Fin L,
        (clusterOut Vc (E j) c + clusterIn Vc (E j) c : ℝ) ≤ (d / 200) * (m : ℝ) + 1) := by
  classical
  set rE : ℕ := 2 ^ t
  set Mc : ℕ := Nat.floor ((d / 200) * (m : ℝ) * (rE : ℝ))
  have h5rE : (5 : ℝ) * (rE : ℝ) ≤ (d / 200) * (m : ℝ) * (rE : ℝ) := by
    have hm1 : (1000 : ℝ) ≤ d * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hm_ge (le_of_lt hd0)
      rwa [mul_div_cancel₀ _ (ne_of_gt hd0)] at this
    have hrE_pos : (0 : ℝ) ≤ (rE : ℝ) := by positivity
    nlinarith
  have h2rE_le : 2 * rE ≤ Mc := by
    have h1 : (d / 200) * (m : ℝ) * (rE : ℝ) - 1 < (Mc : ℝ) := Nat.sub_one_lt_floor _
    have hcast : ((2 * rE : ℕ) : ℝ) < (Mc : ℝ) := by
      push_cast; have hrE_ge_r : (256 : ℝ) ≤ (rE : ℝ) := by exact_mod_cast hrE_ge
      linarith
    exact_mod_cast le_of_lt hcast
  have hMc_ge : (d / 400) * (m : ℝ) * (rE : ℝ) ≤ ((Mc - 2 * rE : ℕ) : ℝ) := by
    have h1 : (d / 200) * (m : ℝ) * (rE : ℝ) - 1 < (Mc : ℝ) := Nat.sub_one_lt_floor _
    have hhalf : (d / 200) * (m : ℝ) * (rE : ℝ) = 2 * ((d / 400) * (m : ℝ) * (rE : ℝ)) := by ring
    rw [Nat.cast_sub h2rE_le]; push_cast
    have hrE_ge_r : (256 : ℝ) ≤ (rE : ℝ) := by exact_mod_cast hrE_ge
    linarith
  -- Step 1: Greedy induction on `S ⊆ V0`.
  have hgreedy : ∀ S : Finset V, S ⊆ V0 →
      ∃ B : Finset (V × V),
        B ⊆ D ∧
        (∀ a ∈ B, (a.1 ∈ S ∧ a.2 ∉ V0) ∨ (a.1 ∉ V0 ∧ a.2 ∈ S)) ∧
        (∀ x ∈ S, dOut B x = rE ∧ dIn B x = rE) ∧
        (∀ v : V, v ∉ V0 → dOut B v + dIn B v ≤ rE / 16 + 1) ∧
        (∀ c : Fin L, clusterOut Vc B c + clusterIn Vc B c ≤ Mc) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨∅, Finset.empty_subset _, by simp, by simp, fun _ _ => by simp [dOut, dIn],
        fun _ => by simp [clusterOut, clusterIn]⟩
    | @insert x S hxS ih =>
      intro hsub
      have hxV0 : x ∈ V0 := hsub (Finset.mem_insert_self x S)
      have hSsub : S ⊆ V0 := Finset.Subset.trans (Finset.subset_insert x S) hsub
      obtain ⟨B, hBD, hBcross, hBdeg, hBv, hBc⟩ := ih hSsub
      have hBcrossV0 : ∀ a ∈ B, (a.1 ∈ V0 ∧ a.2 ∉ V0) ∨ (a.1 ∉ V0 ∧ a.2 ∈ V0) := fun a ha => by
        rcases hBcross a ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hSsub h1, h2⟩
        · exact Or.inr ⟨h1, hSsub h2⟩
      have hBcard : B.card = 2 * rE * S.card := by
        have hdisj : Disjoint (B.filter (fun a => a.1 ∈ S)) (B.filter (fun a => a.2 ∈ S)) := by
          rw [Finset.disjoint_left]; intro a h1 h2
          rcases hBcross a (Finset.mem_filter.1 h1).1 with ⟨_, hnot⟩ | ⟨hnot, _⟩
          · exact hnot (hSsub (Finset.mem_filter.1 h2).2)
          · exact hnot (hSsub (Finset.mem_filter.1 h1).2)
        have hunion : B = B.filter (fun a => a.1 ∈ S) ∪ B.filter (fun a => a.2 ∈ S) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro ha; rcases hBcross a ha with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Or.inl ⟨ha, h1⟩
            · exact Or.inr ⟨ha, h2⟩
          · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
        have h1 : (B.filter (fun a => a.1 ∈ S)).card = ∑ y ∈ S, dOut B y := by
          have hbi : B.filter (fun a => a.1 ∈ S) = S.biUnion (fun y => B.filter (fun a => a.1 = y)) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
            exact ⟨fun ⟨ha, hy⟩ => ⟨a.1, hy, ha, rfl⟩, fun ⟨y, hy, ha, h⟩ => ⟨ha, h ▸ hy⟩⟩
          rw [hbi, Finset.card_biUnion]
          · rfl
          · intro u _ w _ huw; rw [Finset.disjoint_left]; intro a ha hb
            exact huw ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
        have h2 : (B.filter (fun a => a.2 ∈ S)).card = ∑ y ∈ S, dIn B y := by
          have hbi : B.filter (fun a => a.2 ∈ S) = S.biUnion (fun y => B.filter (fun a => a.2 = y)) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
            exact ⟨fun ⟨ha, hy⟩ => ⟨a.2, hy, ha, rfl⟩, fun ⟨y, hy, ha, h⟩ => ⟨ha, h ▸ hy⟩⟩
          rw [hbi, Finset.card_biUnion]
          · rfl
          · intro u _ w _ huw; rw [Finset.disjoint_left]; intro a ha hb
            exact huw ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
        calc B.card = (B.filter (fun a => a.1 ∈ S)).card + (B.filter (fun a => a.2 ∈ S)).card := by
              rw [← Finset.card_union_of_disjoint hdisj, ← hunion]
          _ = ∑ y ∈ S, (dOut B y + dIn B y) := by rw [h1, h2, Finset.sum_add_distrib]
          _ = ∑ _y ∈ S, (2 * rE) := Finset.sum_congr rfl fun y hy => by have := hBdeg y hy; omega
          _ = 2 * rE * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      -- Markov bounds on forbidden vertices and clusters
      let BadV : Finset V := Finset.univ.filter (fun v : V => v ∉ V0 ∧ rE / 16 ≤ dOut B v + dIn B v)
      let BadC : Finset (Fin L) := Finset.univ.filter (fun c : Fin L =>
        Mc - 2 * rE < clusterOut Vc B c + clusterIn Vc B c)
      let Forb : Finset V := V0 ∪ BadV ∪ BadC.biUnion Vc
      have hBadV_card : (BadV.card : ℝ) ≤ 32 * (V0.card : ℝ) := by
        have hsum_ge : BadV.card * (rE / 16) ≤ B.card := by
          calc BadV.card * (rE / 16)
              = ∑ _v ∈ BadV, (rE / 16) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ v ∈ BadV, (dOut B v + dIn B v) :=
                Finset.sum_le_sum fun v hv => (Finset.mem_filter.1 hv).2.2
            _ ≤ ∑ v ∈ Finset.univ.filter (fun v : V => v ∉ V0), (dOut B v + dIn B v) :=
                Finset.sum_le_sum_of_subset (fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2.1⟩)
            _ = B.card := sum_nonV0_deg_eq_card hBcrossV0
        have h16 : 16 * (rE / 16) = rE := by
          have : rE = 2 ^ t := rfl
          have ht4 : 4 ≤ t := by
            by_contra hlt; push_neg at hlt
            have : 2 ^ t ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hdvd : 16 ∣ rE := by
            rw [show (16 : ℕ) = 2 ^ 4 from by norm_num]; exact Nat.pow_dvd_pow 2 ht4
          exact Nat.mul_div_cancel' hdvd
        have hS_le : S.card ≤ V0.card := Finset.card_le_card hSsub
        have hnat : BadV.card * rE ≤ 32 * V0.card * rE := by
          calc BadV.card * rE = 16 * (BadV.card * (rE / 16)) := by rw [← mul_assoc, mul_comm 16, mul_assoc, h16]
            _ ≤ 16 * B.card := Nat.mul_le_mul_left 16 hsum_ge
            _ = 32 * S.card * rE := by rw [hBcard]; ring
            _ ≤ 32 * V0.card * rE := Nat.mul_le_mul_right rE (Nat.mul_le_mul_left 32 hS_le)
        have hnat' : BadV.card ≤ 32 * V0.card := Nat.le_of_mul_le_mul_right hnat (by omega)
        exact_mod_cast hnat'
      have hBadC_card : ((BadC.biUnion Vc).card : ℝ) ≤ (800 / d) * (V0.card : ℝ) := by
        have hbi_le : (BadC.biUnion Vc).card ≤ BadC.card * m := by
          calc (BadC.biUnion Vc).card ≤ ∑ c ∈ BadC, (Vc c).card := Finset.card_biUnion_le
            _ = ∑ _c ∈ BadC, m := Finset.sum_congr rfl fun c _ => hVc_card c
            _ = BadC.card * m := by rw [Finset.sum_const, smul_eq_mul]
        have hsum_ge : BadC.card * (Mc - 2 * rE) ≤ B.card := by
          calc BadC.card * (Mc - 2 * rE)
              = ∑ _c ∈ BadC, (Mc - 2 * rE) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ c ∈ BadC, (clusterOut Vc B c + clusterIn Vc B c) :=
                Finset.sum_le_sum fun c hc => le_of_lt (Finset.mem_filter.1 hc).2
            _ ≤ ∑ c : Fin L, (clusterOut Vc B c + clusterIn Vc B c) :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            _ = B.card := sum_cluster_deg_eq_card hVc_disj hV0_disj hV_cover hBcrossV0
        have hS_le : (S.card : ℝ) ≤ (V0.card : ℝ) := by exact_mod_cast Finset.card_le_card hSsub
        have hrE_pos : (0 : ℝ) < (rE : ℝ) := by positivity
        have h1 : (BadC.card : ℝ) * ((d / 400) * (m : ℝ) * (rE : ℝ)) ≤ 2 * (rE : ℝ) * (V0.card : ℝ) := by
          calc (BadC.card : ℝ) * ((d / 400) * (m : ℝ) * (rE : ℝ))
              ≤ (BadC.card : ℝ) * ((Mc - 2 * rE : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hMc_ge (by positivity)
            _ ≤ (B.card : ℝ) := by exact_mod_cast hsum_ge
            _ = 2 * (rE : ℝ) * (S.card : ℝ) := by rw [hBcard]; push_cast; ring
            _ ≤ 2 * (rE : ℝ) * (V0.card : ℝ) := by nlinarith
        have h2 : (BadC.card : ℝ) * (m : ℝ) ≤ (800 / d) * (V0.card : ℝ) := by
          have hmul : (d / 400) * ((BadC.card : ℝ) * (m : ℝ)) ≤ 2 * (V0.card : ℝ) := by
            have : ((d / 400) * ((BadC.card : ℝ) * (m : ℝ))) * (rE : ℝ) ≤ (2 * (V0.card : ℝ)) * (rE : ℝ) := by
              linarith
            exact le_of_mul_le_mul_right this hrE_pos
          have hd400 : 0 < d / 400 := by positivity
          calc (BadC.card : ℝ) * (m : ℝ)
              = (400 / d) * ((d / 400) * ((BadC.card : ℝ) * (m : ℝ))) := by field_simp; ring
            _ ≤ (400 / d) * (2 * (V0.card : ℝ)) := mul_le_mul_of_nonneg_left hmul (by positivity)
            _ = (800 / d) * (V0.card : ℝ) := by ring
        calc ((BadC.biUnion Vc).card : ℝ) ≤ (BadC.card : ℝ) * (m : ℝ) := by exact_mod_cast hbi_le
          _ ≤ (800 / d) * (V0.card : ℝ) := h2
      have hForb_card : (Forb.card : ℝ) ≤ (δ0 / 4) * (Fintype.card V : ℝ) := by
        have hle : Forb.card ≤ V0.card + BadV.card + (BadC.biUnion Vc).card :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have hle_r : (Forb.card : ℝ) ≤ (V0.card : ℝ) + (BadV.card : ℝ) + ((BadC.biUnion Vc).card : ℝ) := by
          exact_mod_cast hle
        linarith
      -- Available out-neighbors and in-neighbors of `x` outside `Forb`
      let AvOut : Finset V := Finset.univ.filter (fun v : V => (x, v) ∈ D ∧ v ∉ Forb)
      let AvIn : Finset V := Finset.univ.filter (fun v : V => (v, x) ∈ D ∧ v ∉ Forb)
      have hAvOut_ge : rE ≤ AvOut.card := by
        have htot : (Finset.univ.filter (fun v : V => (x, v) ∈ D)).card = r := by
          have hbij : (Finset.univ.filter (fun v : V => (x, v) ∈ D)).card = dOut D x := by
            unfold dOut
            refine Finset.card_bij (fun v _ => (x, v)) ?_ ?_ ?_
            · intro v hv; exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).2, rfl⟩
            · intro u _ v _ h; exact Prod.mk.inj h |>.2
            · intro a ha; refine ⟨a.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · rw [← (Finset.mem_filter.1 ha).2]; exact (Finset.mem_filter.1 ha).1
              · exact Prod.ext (Finset.mem_filter.1 ha).2.symm rfl
          rw [hbij]; exact (hD_reg x).1
        have hsub_u : Finset.univ.filter (fun v : V => (x, v) ∈ D) ⊆ AvOut ∪ Forb := by
          intro v hv; simp only [Finset.mem_union, AvOut, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hF : v ∈ Forb
          · exact Or.inr hF
          · exact Or.inl ⟨(Finset.mem_filter.1 hv).2, hF⟩
        have hcard_le : r ≤ AvOut.card + Forb.card := by
          rw [← htot]; exact le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
        have hcard_r : (r : ℝ) ≤ (AvOut.card : ℝ) + (Forb.card : ℝ) := by exact_mod_cast hcard_le
        have : (rE : ℝ) ≤ (AvOut.card : ℝ) := by linarith
        exact_mod_cast this
      have hAvIn_ge : rE ≤ AvIn.card := by
        have htot : (Finset.univ.filter (fun v : V => (v, x) ∈ D)).card = r := by
          have hbij : (Finset.univ.filter (fun v : V => (v, x) ∈ D)).card = dIn D x := by
            unfold dIn
            refine Finset.card_bij (fun v _ => (v, x)) ?_ ?_ ?_
            · intro v hv; exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).2, rfl⟩
            · intro u _ v _ h; exact Prod.mk.inj h |>.1
            · intro a ha; refine ⟨a.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · rw [← (Finset.mem_filter.1 ha).2]; exact (Finset.mem_filter.1 ha).1
              · exact Prod.ext rfl (Finset.mem_filter.1 ha).2.symm
          rw [hbij]; exact (hD_reg x).2
        have hsub_u : Finset.univ.filter (fun v : V => (v, x) ∈ D) ⊆ AvIn ∪ Forb := by
          intro v hv; simp only [Finset.mem_union, AvIn, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hF : v ∈ Forb
          · exact Or.inr hF
          · exact Or.inl ⟨(Finset.mem_filter.1 hv).2, hF⟩
        have hcard_le : r ≤ AvIn.card + Forb.card := by
          rw [← htot]; exact le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
        have hcard_r : (r : ℝ) ≤ (AvIn.card : ℝ) + (Forb.card : ℝ) := by exact_mod_cast hcard_le
        have : (rE : ℝ) ≤ (AvIn.card : ℝ) := by linarith
        exact_mod_cast this
      obtain ⟨Sout, hSout_sub, hSout_card⟩ := Finset.exists_subset_card_eq hAvOut_ge
      obtain ⟨Sin, hSin_sub, hSin_card⟩ := Finset.exists_subset_card_eq hAvIn_ge
      let Aout : Finset (V × V) := Sout.image (fun v => (x, v))
      let Ain : Finset (V × V) := Sin.image (fun v => (v, x))
      let B' : Finset (V × V) := B ∪ (Aout ∪ Ain)
      have hSout_notForb : ∀ v ∈ Sout, v ∉ Forb := fun v hv => (Finset.mem_filter.1 (hSout_sub hv)).2.2
      have hSin_notForb : ∀ v ∈ Sin, v ∉ Forb := fun v hv => (Finset.mem_filter.1 (hSin_sub hv)).2.2
      have hSout_notV0 : ∀ v ∈ Sout, v ∉ V0 := fun v hv h0 =>
        hSout_notForb v hv (Finset.mem_union_left _ (Finset.mem_union_left _ h0))
      have hSin_notV0 : ∀ v ∈ Sin, v ∉ V0 := fun v hv h0 =>
        hSin_notForb v hv (Finset.mem_union_left _ (Finset.mem_union_left _ h0))
      have hdisj_BA : Disjoint B (Aout ∪ Ain) := by
        rw [Finset.disjoint_left]; intro a haB haA
        rcases Finset.mem_union.1 haA with haO | haI
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 haO
          rcases hBcross (x, v) haB with ⟨hx', _⟩ | ⟨_, hv'⟩
          · exact hxS hx'
          · exact hSout_notV0 v hv (hSsub hv')
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 haI
          rcases hBcross (v, x) haB with ⟨hv', _⟩ | ⟨_, hx'⟩
          · exact hSin_notV0 v hv (hSsub hv')
          · exact hxS hx'
      have hdisj_OI : Disjoint Aout Ain := by
        rw [Finset.disjoint_left]; intro a haO haI
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 haO
        obtain ⟨w, hw, h⟩ := Finset.mem_image.1 haI
        have hwx : w = x := (Prod.mk.inj h).1
        exact hSin_notV0 w hw (hwx ▸ hxV0)
      refine ⟨B', ?_, ?_, ?_, ?_, ?_⟩
      · refine Finset.union_subset hBD (Finset.union_subset ?_ ?_)
        · intro a ha; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
          exact (Finset.mem_filter.1 (hSout_sub hv)).2.1
        · intro a ha; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
          exact (Finset.mem_filter.1 (hSin_sub hv)).2.1
      · intro a ha
        rcases Finset.mem_union.1 ha with haB | haA
        · rcases hBcross a haB with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Finset.mem_insert_of_mem h1, h2⟩
          · exact Or.inr ⟨h1, Finset.mem_insert_of_mem h2⟩
        · rcases Finset.mem_union.1 haA with haO | haI
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 haO
            exact Or.inl ⟨Finset.mem_insert_self x S, hSout_notV0 v hv⟩
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 haI
            exact Or.inr ⟨hSin_notV0 v hv, Finset.mem_insert_self x S⟩
      · intro y hy
        have hO_out : ∀ z : V, dOut Aout z = if z = x then rE else 0 := by
          intro z; unfold dOut
          by_cases hzx : z = x
          · subst hzx
            have hf : Aout.filter (fun a => a.1 = z) = Aout :=
              Finset.filter_true_of_mem fun a ha => by obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 ha; rfl
            rw [hf, if_pos rfl, Finset.card_image_of_injective _ (fun u v h => (Prod.mk.inj h).2), hSout_card]
          · rw [if_neg hzx, Finset.filter_eq_empty_iff.2, Finset.card_empty]
            intro a ha h1; obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 ha; exact hzx h1.symm
        have hI_in : ∀ z : V, dIn Ain z = if z = x then rE else 0 := by
          intro z; unfold dIn
          by_cases hzx : z = x
          · subst hzx
            have hf : Ain.filter (fun a => a.2 = z) = Ain :=
              Finset.filter_true_of_mem fun a ha => by obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 ha; rfl
            rw [hf, if_pos rfl, Finset.card_image_of_injective _ (fun u v h => (Prod.mk.inj h).1), hSin_card]
          · rw [if_neg hzx, Finset.filter_eq_empty_iff.2, Finset.card_empty]
            intro a ha h2; obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 ha; exact hzx h2.symm
        have hO_in : ∀ z ∈ V0, dIn Aout z = 0 := fun z hz => by
          unfold dIn; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
          intro a ha h2; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
          dsimp only at h2; exact hSout_notV0 v hv (h2 ▸ hz)
        have hI_out : ∀ z ∈ V0, dOut Ain z = 0 := fun z hz => by
          unfold dOut; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
          intro a ha h1; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
          dsimp only at h1; exact hSin_notV0 v hv (h1 ▸ hz)
        have hdOut_add : dOut B' y = dOut B y + dOut Aout y + dOut Ain y := by
          unfold dOut; rw [Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_BA),
            Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_OI)]; omega
        have hdIn_add : dIn B' y = dIn B y + dIn Aout y + dIn Ain y := by
          unfold dIn; rw [Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_BA),
            Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_OI)]; omega
        rcases Finset.mem_insert.1 hy with rfl | hyS
        · have hB_x0 : dOut B y = 0 ∧ dIn B y = 0 := by
            constructor
            · unfold dOut; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
              intro a ha h1; rcases hBcross a ha with ⟨h, _⟩ | ⟨h, _⟩
              · exact hxS (h1 ▸ h)
              · exact h (h1.symm ▸ hxV0)
            · unfold dIn; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
              intro a ha h2; rcases hBcross a ha with ⟨_, h⟩ | ⟨_, h⟩
              · exact h (h2.symm ▸ hxV0)
              · exact hxS (h2 ▸ h)
          rw [hdOut_add, hdIn_add, hB_x0.1, hB_x0.2, hO_out y, hI_in y, hO_in y hxV0, hI_out y hxV0]
          simp
        · have hne : y ≠ x := fun h => hxS (h ▸ hyS)
          rw [hdOut_add, hdIn_add, (hBdeg y hyS).1, (hBdeg y hyS).2,
              hO_out y, hI_in y, hO_in y (hSsub hyS), hI_out y (hSsub hyS)]
          simp [hne]
      · intro v hv
        have hdOut_add : dOut B' v = dOut B v + dOut Aout v + dOut Ain v := by
          unfold dOut; rw [Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_BA),
            Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_OI)]; omega
        have hdIn_add : dIn B' v = dIn B v + dIn Aout v + dIn Ain v := by
          unfold dIn; rw [Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_BA),
            Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_OI)]; omega
        have hAout_out : dOut Aout v = 0 := by
          unfold dOut; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
          intro a ha h1; obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 ha; exact hv (h1 ▸ hxV0)
        have hAin_in : dIn Ain v = 0 := by
          unfold dIn; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
          intro a ha h2; obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 ha; exact hv (h2 ▸ hxV0)
        have hAout_in : dIn Aout v = if v ∈ Sout then 1 else 0 := by
          unfold dIn
          by_cases hvS : v ∈ Sout
          · rw [if_pos hvS]
            have hf : Aout.filter (fun a => a.2 = v) = {(x, v)} := by
              ext a; simp only [Finset.mem_filter, Finset.mem_singleton, Aout, Finset.mem_image]
              constructor
              · rintro ⟨⟨w, _, rfl⟩, rfl⟩; rfl
              · rintro rfl; exact ⟨⟨v, hvS, rfl⟩, rfl⟩
            rw [hf, Finset.card_singleton]
          · rw [if_neg hvS, Finset.filter_eq_empty_iff.2, Finset.card_empty]
            intro a ha h2; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha; exact hvS (h2 ▸ hw)
        have hAin_out : dOut Ain v = if v ∈ Sin then 1 else 0 := by
          unfold dOut
          by_cases hvS : v ∈ Sin
          · rw [if_pos hvS]
            have hf : Ain.filter (fun a => a.1 = v) = {(v, x)} := by
              ext a; simp only [Finset.mem_filter, Finset.mem_singleton, Ain, Finset.mem_image]
              constructor
              · rintro ⟨⟨w, _, rfl⟩, rfl⟩; rfl
              · rintro rfl; exact ⟨⟨v, hvS, rfl⟩, rfl⟩
            rw [hf, Finset.card_singleton]
          · rw [if_neg hvS, Finset.filter_eq_empty_iff.2, Finset.card_empty]
            intro a ha h1; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha; exact hvS (h1 ▸ hw)
        rw [hdOut_add, hdIn_add, hAout_out, hAin_in, hAout_in, hAin_out]
        by_cases hmem : v ∈ Sout ∨ v ∈ Sin
        · have hnotBadV : v ∉ BadV := fun hBV => by
            have hF : v ∈ Forb := Finset.mem_union_left _ (Finset.mem_union_right _ hBV)
            rcases hmem with hvO | hvI
            · exact hSout_notForb v hvO hF
            · exact hSin_notForb v hvI hF
          have hlt : dOut B v + dIn B v < rE / 16 := by
            by_contra hge; push_neg at hge
            exact hnotBadV (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, hge⟩)
          split_ifs <;> omega
        · push_neg at hmem
          rw [if_neg hmem.2, if_neg hmem.1]
          have := hBv v hv; omega
      · intro c
        have hcOut_add : clusterOut Vc B' c = clusterOut Vc B c + clusterOut Vc Aout c + clusterOut Vc Ain c := by
          unfold clusterOut; rw [Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_BA),
            Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_OI)]; omega
        have hcIn_add : clusterIn Vc B' c = clusterIn Vc B c + clusterIn Vc Aout c + clusterIn Vc Ain c := by
          unfold clusterIn; rw [Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_BA),
            Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_OI)]; omega
        by_cases hcBad : c ∈ BadC
        · have h1 : clusterOut Vc Aout c = 0 := by
            unfold clusterOut; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
            intro a ha h1; obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 ha
            exact Finset.disjoint_left.1 (hV0_disj c) hxV0 h1
          have h2 : clusterIn Vc Ain c = 0 := by
            unfold clusterIn; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
            intro a ha h2; obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 ha
            exact Finset.disjoint_left.1 (hV0_disj c) hxV0 h2
          have h3 : clusterIn Vc Aout c = 0 := by
            unfold clusterIn; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
            intro a ha h2; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
            exact hSout_notForb w hw (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hcBad, h2⟩))
          have h4 : clusterOut Vc Ain c = 0 := by
            unfold clusterOut; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
            intro a ha h1; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
            exact hSin_notForb w hw (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, hcBad, h1⟩))
          rw [hcOut_add, hcIn_add, h1, h2, h3, h4]
          have := hBc c; omega
        · have hle : clusterOut Vc B c + clusterIn Vc B c ≤ Mc - 2 * rE := by
            by_contra hgt; push_neg at hgt
            exact hcBad (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩)
          have h1 : clusterOut Vc Aout c = 0 := by
            unfold clusterOut; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
            intro a ha h1; obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 ha
            exact Finset.disjoint_left.1 (hV0_disj c) hxV0 h1
          have h2 : clusterIn Vc Ain c = 0 := by
            unfold clusterIn; rw [Finset.filter_eq_empty_iff.2, Finset.card_empty]
            intro a ha h2; obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 ha
            exact Finset.disjoint_left.1 (hV0_disj c) hxV0 h2
          have h3 : clusterIn Vc Aout c ≤ rE := by
            unfold clusterIn
            calc (Aout.filter (fun a => a.2 ∈ Vc c)).card ≤ Aout.card := Finset.card_filter_le _ _
              _ ≤ Sout.card := Finset.card_image_le
              _ = rE := hSout_card
          have h4 : clusterOut Vc Ain c ≤ rE := by
            unfold clusterOut
            calc (Ain.filter (fun a => a.1 ∈ Vc c)).card ≤ Ain.card := Finset.card_filter_le _ _
              _ ≤ Sin.card := Finset.card_image_le
              _ = rE := hSin_card
          rw [hcOut_add, hcIn_add, h1, h2]; omega
  obtain ⟨Be, hBeD, hBecross, hBedeg, hBev, hBec⟩ := hgreedy V0 Finset.Subset.rfl
  -- Step 2: Apply `exists_dyadic_exc_split` with `C = (d / 200) * m`.
  have hv_bound : ∀ v : V, v ∉ V0 → dOut Be v + dIn Be v ≤ 2 ^ t / 8 + 2 ∧
      (t ≤ 1 → dOut Be v + dIn Be v ≤ 1) := by
    intro v hv
    refine ⟨by have := hBev v hv; omega, fun ht1 => by
      have : 2 ^ t ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) ht1
      omega⟩
  have hc_bound : ∀ c : Fin L,
      (clusterOut Vc Be c + clusterIn Vc Be c : ℝ) ≤ ((d / 200) * (m : ℝ)) * (2 ^ t : ℝ) + 1 := by
    intro c
    have h1 : (clusterOut Vc Be c + clusterIn Vc Be c : ℝ) ≤ (Mc : ℝ) := by exact_mod_cast hBec c
    have h2 : (Mc : ℝ) ≤ (d / 200) * (m : ℝ) * (rE : ℝ) := Nat.floor_le (by positivity)
    have hrE_cast : (rE : ℝ) = (2 ^ t : ℝ) := by simp [rE]
    rw [hrE_cast] at h2; linarith
  obtain ⟨E, hE_disj, hBe_eq, hE_full, hE_acyc, hE_dy, hE_c⟩ :=
    exists_dyadic_exc_split V0 Vc hVc_disj hV0_disj t ((d / 200) * (m : ℝ)) Be
      hBecross hBedeg hv_bound hc_bound
  exact ⟨Be, E, hBeD, hE_disj, hBe_eq, hE_full, hE_acyc, hE_dy, hE_c⟩

end ExcCore

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc
