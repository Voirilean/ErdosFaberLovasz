import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardCycleAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.LowerSuperreg
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.ReducedWalk
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.V0Skeleton

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Balanced `V0`-Skeleton Builder (`EFL_CORE_HARD_CYCLE_ONE`)

Constructs the balanced `V0`-skeleton `S ⊆ D_avail` avoiding a forbidden cluster
set `Ik` (`|Ik| ≤ (ν/3) L`) and a small forbidden vertex set `UsedV ⊆ V \ V0`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.V0SkeletonBuild

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.ReducedWalk
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.V0Skeleton

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

lemma dOut_insert_of_not_mem (S : Finset (V × V)) (a b x : V) (hnot : (a, b) ∉ S) :
    dOut (insert (a, b) S) x = dOut S x + if a = x then 1 else 0 := by
  unfold dOut
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_not_mem]
    intro hmem
    exact hnot (Finset.mem_filter.mp hmem).1
  · simp

lemma dIn_insert_of_not_mem (S : Finset (V × V)) (a b x : V) (hnot : (a, b) ∉ S) :
    dIn (insert (a, b) S) x = dIn S x + if b = x then 1 else 0 := by
  unfold dIn
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_not_mem]
    intro hmem
    exact hnot (Finset.mem_filter.mp hmem).1
  · simp

lemma not_mem_of_dOut_eq_zero (S : Finset (V × V)) (a b : V) (h0 : dOut S a = 0) :
    (a, b) ∉ S := by
  intro hmem
  have hpos : 0 < dOut S a :=
    Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
  omega

/-- Existence of a cluster `j ∉ Forb` with `≥ (α / 2) * m` out-neighbors of `v` in `D_avail`. -/
theorem exists_good_out_cluster {L m : ℕ} (hL : 0 < L)
    {α ν ε : ℝ} (hα : 0 < α) (hν : 0 < ν) (hε : 0 < ε)
    (hνα : ν ≤ α / 8) (hεα : ε ≤ α / 16)
    {D_avail : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_card : ∀ i, (Vc i).card = m)
    (hVc_disj : ∀ i j, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_card : (V0.card : ℝ) ≤ ε * (Fintype.card V : ℝ))
    (hcover : V0 ∪ Finset.univ.biUnion Vc = Finset.univ)
    (Forb : Finset (Fin L)) (hForb : (Forb.card : ℝ) ≤ (5 / 12 : ℝ) * ν * (L : ℝ))
    (v : V) (hdout : (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) ≤ (dOut D_avail v : ℝ)) :
    ∃ j : Fin L, j ∉ Forb ∧
      (α / 2) * (m : ℝ) ≤ (((Vc j).filter (fun w => (v, w) ∈ D_avail)).card : ℝ) := by
  classical
  set n := Fintype.card V
  have hLm_le_n : (L : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have hcard_u : (Finset.univ.biUnion Vc).card = L * m := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hVc_disj i j hij)]
      simp [hVc_card]
    have hle : (Finset.univ.biUnion Vc).card ≤ n := Finset.card_le_univ _
    exact_mod_cast (hcard_u ▸ hle)
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  set Good := (Finset.univ : Finset (Fin L)) \ Forb
  let OutV : Finset V := Finset.univ.filter (fun w => (v, w) ∈ D_avail)
  have hout_card : OutV.card = dOut D_avail v := by
    unfold dOut
    refine Finset.card_bij (fun w _ => (v, w)) ?_ ?_ ?_
    · intro w hw; simp only [OutV, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact Finset.mem_filter.mpr ⟨hw, rfl⟩
    · intro w1 _ w2 _ h; exact congrArg Prod.snd h
    · rintro ⟨a, b⟩ hp; simp only [Finset.mem_filter] at hp
      rcases hp with ⟨hpD, rfl⟩; exact ⟨b, by simp [OutV, hpD], rfl⟩
  have hsub : OutV ⊆ V0 ∪ Forb.biUnion Vc ∪
      Good.biUnion (fun j => (Vc j).filter (fun w => (v, w) ∈ D_avail)) := by
    intro w hw
    have hwD : (v, w) ∈ D_avail := (Finset.mem_filter.mp hw).2
    have hmem : w ∈ V0 ∪ Finset.univ.biUnion Vc := hcover.symm ▸ Finset.mem_univ w
    rcases Finset.mem_union.mp hmem with hV0 | hVc
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hV0)
    · rcases Finset.mem_biUnion.mp hVc with ⟨j, _, hwj⟩
      by_cases hjF : j ∈ Forb
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjF, hwj⟩))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjF⟩, Finset.mem_filter.mpr ⟨hwj, hwD⟩⟩)
  have hle1 : OutV.card ≤
      V0.card + (Forb.biUnion Vc).card +
        ∑ j ∈ Good, ((Vc j).filter (fun w => (v, w) ∈ D_avail)).card := by
    calc OutV.card
        ≤ (V0 ∪ Forb.biUnion Vc ∪
            Good.biUnion (fun j => (Vc j).filter (fun w => (v, w) ∈ D_avail))).card :=
          Finset.card_le_card hsub
      _ ≤ (V0 ∪ Forb.biUnion Vc).card +
            (Good.biUnion (fun j => (Vc j).filter (fun w => (v, w) ∈ D_avail))).card :=
          Finset.card_union_le _ _
      _ ≤ V0.card + (Forb.biUnion Vc).card +
            ∑ j ∈ Good, ((Vc j).filter (fun w => (v, w) ∈ D_avail)).card := by
          gcongr
          · exact Finset.card_union_le _ _
          · exact Finset.card_biUnion_le
  have hForb_u : (Forb.biUnion Vc).card = Forb.card * m := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hVc_disj i j hij)]
    simp [hVc_card]
  have hle1R : (dOut D_avail v : ℝ) ≤ (V0.card : ℝ) + (Forb.card : ℝ) * (m : ℝ) +
      ∑ j ∈ Good, (((Vc j).filter (fun w => (v, w) ∈ D_avail)).card : ℝ) := by
    rw [← hout_card]
    have h := (Nat.cast_le (α := ℝ)).mpr hle1
    push_cast [hForb_u] at h
    exact h
  have hForb_m : (Forb.card : ℝ) * (m : ℝ) ≤ (5 / 12 : ℝ) * ν * (n : ℝ) := by
    calc (Forb.card : ℝ) * (m : ℝ)
        ≤ ((5 / 12 : ℝ) * ν * (L : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_right hForb hm_nonneg
      _ = (5 / 12 : ℝ) * ν * ((L : ℝ) * (m : ℝ)) := by ring
      _ ≤ (5 / 12 : ℝ) * ν * (n : ℝ) := mul_le_mul_of_nonneg_left hLm_le_n (by positivity)
  have hsum_lb : (1 / 2 : ℝ) * α * (n : ℝ) <
      ∑ j ∈ Good, (((Vc j).filter (fun w => (v, w) ∈ D_avail)).card : ℝ) := by
    have hn_strict : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨v⟩)
    nlinarith
  by_contra hnone
  push_neg at hnone
  have hsum_ub : ∑ j ∈ Good, (((Vc j).filter (fun w => (v, w) ∈ D_avail)).card : ℝ) ≤
      (Good.card : ℝ) * ((α / 2) * (m : ℝ)) := by
    calc ∑ j ∈ Good, (((Vc j).filter (fun w => (v, w) ∈ D_avail)).card : ℝ)
        ≤ ∑ _j ∈ Good, ((α / 2) * (m : ℝ)) := by
          apply Finset.sum_le_sum
          intro j hj; exact le_of_lt (hnone j (Finset.mem_sdiff.mp hj).2)
      _ = (Good.card : ℝ) * ((α / 2) * (m : ℝ)) := by simp
  have hGood_le : (Good.card : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (Finset.card_le_univ Good).trans (by simp)
  have hub2 : (Good.card : ℝ) * ((α / 2) * (m : ℝ)) ≤ (1 / 2 : ℝ) * α * (n : ℝ) := by
    calc (Good.card : ℝ) * ((α / 2) * (m : ℝ))
        ≤ (L : ℝ) * ((α / 2) * (m : ℝ)) := mul_le_mul_of_nonneg_right hGood_le (by positivity)
      _ = (1 / 2 : ℝ) * α * ((L : ℝ) * (m : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * α * (n : ℝ) := mul_le_mul_of_nonneg_left hLm_le_n (by positivity)
  linarith

/-- Symmetric version for in-neighbors of `v`. -/
theorem exists_good_in_cluster {L m : ℕ} (hL : 0 < L)
    {α ν ε : ℝ} (hα : 0 < α) (hν : 0 < ν) (hε : 0 < ε)
    (hνα : ν ≤ α / 8) (hεα : ε ≤ α / 16)
    {D_avail : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_card : ∀ i, (Vc i).card = m)
    (hVc_disj : ∀ i j, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_card : (V0.card : ℝ) ≤ ε * (Fintype.card V : ℝ))
    (hcover : V0 ∪ Finset.univ.biUnion Vc = Finset.univ)
    (Forb : Finset (Fin L)) (hForb : (Forb.card : ℝ) ≤ (5 / 12 : ℝ) * ν * (L : ℝ))
    (v : V) (hdin : (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) ≤ (dIn D_avail v : ℝ)) :
    ∃ i : Fin L, i ∉ Forb ∧
      (α / 2) * (m : ℝ) ≤ (((Vc i).filter (fun u => (u, v) ∈ D_avail)).card : ℝ) := by
  let D_rev : Finset (V × V) := D_avail.image Prod.swap
  have hmem_rev : ∀ x y, (x, y) ∈ D_rev ↔ (y, x) ∈ D_avail := by
    intro x y
    simp only [D_rev, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, h, rfl, rfl⟩; exact h
    · intro h; exact ⟨y, x, h, rfl, rfl⟩
  have hdout_rev : dOut D_rev v = dIn D_avail v := by
    unfold dOut dIn
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp; simp only [Finset.mem_filter, hmem_rev] at hp ⊢; exact hp
    · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · rintro ⟨a, b⟩ hp; simp only [Finset.mem_filter] at hp
      refine ⟨(b, a), ?_, rfl⟩
      simp only [Finset.mem_filter, hmem_rev]; exact hp
  rcases exists_good_out_cluster hL hα hν hε hνα hεα hVc_card hVc_disj hV0_card hcover
      Forb hForb v (by rw [hdout_rev]; exact hdin) with ⟨i, hiF, hi_deg⟩
  refine ⟨i, hiF, ?_⟩
  have hfilt : (Vc i).filter (fun u => (u, v) ∈ D_avail) =
      (Vc i).filter (fun w => (v, w) ∈ D_rev) := by
    ext u; simp [hmem_rev]
  rwa [hfilt]

/-- Finding a balancing arc `(u, w) ∈ D_avail` between an `ε`-regular pair `(A, B)` of
density `≥ d` in `D`, avoiding `AvoidA` and `AvoidB`, with `dOut_{D_avail}(u, B) ≥ (d/2) m`. -/
theorem exists_reg_balancing_arc {m : ℕ} {ε d : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hεd : ε ≤ d / 16)
    {D D_avail : Finset (V × V)} (hsub : D_avail ⊆ D)
    {Δ : ℝ} (hΔ : Δ ≤ (d / 16) * (m : ℝ))
    (hdiff : ∀ x : V, ((dOut (D \ D_avail) x : ℝ) ≤ Δ))
    {A B : Finset V} (hA : A.card = m) (hB : B.card = m)
    (hreg : IsEpsRegular ε D A B) (hdens : d ≤ pairDensity D A B)
    (AvoidA AvoidB : Finset V)
    (hAvA : (AvoidA.card : ℝ) ≤ (3 / 8 : ℝ) * d * (m : ℝ))
    (hAvB : (AvoidB.card : ℝ) ≤ (3 / 8 : ℝ) * d * (m : ℝ))
    (hm : (16 : ℝ) / d ≤ (m : ℝ)) :
    ∃ u ∈ A \ AvoidA, ∃ w ∈ B \ AvoidB,
      (u, w) ∈ D_avail ∧
      (d / 2) * (m : ℝ) ≤ ((B.filter (fun w' => (u, w') ∈ D_avail)).card : ℝ) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (0 : ℝ) < 16 / d := by positivity
    linarith
  have hd_le1 : d ≤ 1 := by
    have hpd_le : pairDensity D A B ≤ 1 := by
      unfold pairDensity
      have hle : pairArcCard D A B ≤ A.card * B.card := by
        unfold pairArcCard
        calc (D.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)).card
            ≤ (A ×ˢ B).card := Finset.card_le_card (fun e he => by
              rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩
              exact Finset.mem_product.mpr ⟨h1, h2⟩)
          _ = A.card * B.card := Finset.card_product A B
      have hdenom : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by
        rw [hA, hB]; exact mul_pos hm_pos hm_pos
      rw [div_le_one hdenom]
      exact_mod_cast hle
    linarith
  let BadA := A.filter (fun u => ((B.filter (fun w => (u, w) ∈ D)).card : ℝ) < (d - ε) * (m : ℝ))
  have hBadA_lt : (BadA.card : ℝ) < ε * (m : ℝ) := by
    by_contra hge
    push_neg at hge
    have hBad_sub : BadA ⊆ A := Finset.filter_subset _ _
    have hB_ge : ε * (B.card : ℝ) ≤ (B.card : ℝ) := by
      rw [hB]; nlinarith
    have hA_ge : ε * (A.card : ℝ) ≤ (BadA.card : ℝ) := by rwa [hA]
    have hreg_app := hreg BadA B hBad_sub (Finset.Subset.refl B) hA_ge hB_ge
    have hdens_lt : pairDensity D BadA B < d - ε := by
      unfold pairDensity
      have hBad_pos : (0 : ℝ) < (BadA.card : ℝ) := lt_of_lt_of_le (mul_pos hε hm_pos) hge
      have hdenom_pos : (0 : ℝ) < (BadA.card : ℝ) * (B.card : ℝ) := by
        rw [hB]; exact mul_pos hBad_pos hm_pos
      rw [div_lt_iff₀ hdenom_pos]
      have hcard_eq : (pairArcCard D BadA B : ℝ) =
          ∑ u ∈ BadA, ((B.filter (fun w => (u, w) ∈ D)).card : ℝ) := by
        unfold pairArcCard
        have hnat : (D.filter (fun e => e.1 ∈ BadA ∧ e.2 ∈ B)).card =
            ∑ u ∈ BadA, (B.filter (fun w => (u, w) ∈ D)).card := by
          have hbij : (D.filter (fun e => e.1 ∈ BadA ∧ e.2 ∈ B)) =
              BadA.biUnion (fun u => (B.filter (fun w => (u, w) ∈ D)).image (fun w => (u, w))) := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
            constructor
            · rintro ⟨hD, ha, hb⟩; exact ⟨a, ha, b, ⟨hb, hD⟩, rfl, rfl⟩
            · rintro ⟨u, hu, w, ⟨hw, hD⟩, rfl, rfl⟩; exact ⟨hD, hu, hw⟩
          rw [hbij, Finset.card_biUnion]
          · apply Finset.sum_congr rfl
            intro u _
            rw [Finset.card_image_of_injective]
            intro w1 w2 h; exact (Prod.mk.injEq ..).mp h |>.2
          · intro u1 _ u2 _ hne
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            rcases Finset.mem_image.mp hp1 with ⟨w1, _, rfl⟩
            rcases Finset.mem_image.mp hp2 with ⟨w2, _, hEq⟩
            exact hne ((Prod.mk.injEq ..).mp hEq).1.symm
        exact_mod_cast hnat
      rw [hcard_eq, hB]
      have hsum_lt : ∑ u ∈ BadA, ((B.filter (fun w => (u, w) ∈ D)).card : ℝ) <
          ∑ _u ∈ BadA, ((d - ε) * (m : ℝ)) := by
        apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by exact_mod_cast hBad_pos))
        intro u hu; exact (Finset.mem_filter.mp hu).2
      simpa [mul_assoc, mul_left_comm, mul_comm] using hsum_lt
    have habs := abs_le.mp hreg_app
    linarith
  have hGoodA_nonempty : ((A \ AvoidA) \ BadA).Nonempty := by
    apply Finset.card_pos.mp
    have hcard_ge : (m : ℝ) - (AvoidA.card : ℝ) - (BadA.card : ℝ) ≤
        (((A \ AvoidA) \ BadA).card : ℝ) := by
      have h1 : A.card ≤ ((A \ AvoidA) \ BadA).card + AvoidA.card + BadA.card := by
        calc A.card ≤ (((A \ AvoidA) \ BadA) ∪ AvoidA ∪ BadA).card :=
              Finset.card_le_card (fun x hx => by
                by_cases h1 : x ∈ BadA
                · exact Finset.mem_union_right _ h1
                · by_cases h2 : x ∈ AvoidA
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, h2⟩, h1⟩)))
          _ ≤ (((A \ AvoidA) \ BadA) ∪ AvoidA).card + BadA.card := Finset.card_union_le _ _
          _ ≤ ((A \ AvoidA) \ BadA).card + AvoidA.card + BadA.card := by
              gcongr; exact Finset.card_union_le _ _
      have h1R : (A.card : ℝ) ≤ (((A \ AvoidA) \ BadA).card : ℝ) + (AvoidA.card : ℝ) + (BadA.card : ℝ) := by
        exact_mod_cast h1
      rw [hA] at h1R; linarith
    have hposR : (0 : ℝ) < (((A \ AvoidA) \ BadA).card : ℝ) := by nlinarith
    exact_mod_cast hposR
  rcases hGoodA_nonempty with ⟨u, hu⟩
  rcases Finset.mem_sdiff.mp hu with ⟨huAA, huNotBad⟩
  have huA : u ∈ A := (Finset.mem_sdiff.mp huAA).1
  have hu_degD : (d - ε) * (m : ℝ) ≤ ((B.filter (fun w => (u, w) ∈ D)).card : ℝ) := by
    by_contra hlt; push_neg at hlt
    exact huNotBad (Finset.mem_filter.mpr ⟨huA, hlt⟩)
  have hu_degAv : (d / 2) * (m : ℝ) ≤ ((B.filter (fun w => (u, w) ∈ D_avail)).card : ℝ) := by
    have hsplit : (B.filter (fun w => (u, w) ∈ D)).card ≤
        (B.filter (fun w => (u, w) ∈ D_avail)).card + dOut (D \ D_avail) u := by
      have hsub2 : B.filter (fun w => (u, w) ∈ D) ⊆
          B.filter (fun w => (u, w) ∈ D_avail) ∪ B.filter (fun w => (u, w) ∈ D \ D_avail) := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwB, hwD⟩
        by_cases hAv : (u, w) ∈ D_avail
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwB, hAv⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwB, Finset.mem_sdiff.mpr ⟨hwD, hAv⟩⟩)
      have hdiff_le : (B.filter (fun w => (u, w) ∈ D \ D_avail)).card ≤ dOut (D \ D_avail) u := by
        unfold dOut
        calc (B.filter (fun w => (u, w) ∈ D \ D_avail)).card
            = ((B.filter (fun w => (u, w) ∈ D \ D_avail)).image (fun w => (u, w))).card := by
              rw [Finset.card_image_of_injective]
              intro w1 w2 h; exact (Prod.mk.injEq ..).mp h |>.2
          _ ≤ ((D \ D_avail).filter (fun e => e.1 = u)).card := by
              apply Finset.card_le_card
              intro e he
              rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, rfl⟩
      calc (B.filter (fun w => (u, w) ∈ D)).card
          ≤ (B.filter (fun w => (u, w) ∈ D_avail) ∪ B.filter (fun w => (u, w) ∈ D \ D_avail)).card :=
            Finset.card_le_card hsub2
        _ ≤ (B.filter (fun w => (u, w) ∈ D_avail)).card +
              (B.filter (fun w => (u, w) ∈ D \ D_avail)).card := Finset.card_union_le _ _
        _ ≤ _ := by omega
    have hsplitR : ((B.filter (fun w => (u, w) ∈ D)).card : ℝ) ≤
        ((B.filter (fun w => (u, w) ∈ D_avail)).card : ℝ) + (dOut (D \ D_avail) u : ℝ) := by
      exact_mod_cast hsplit
    have hdu := hdiff u
    nlinarith
  have hGoodB_nonempty : ((B.filter (fun w' => (u, w') ∈ D_avail)) \ AvoidB).Nonempty := by
    apply Finset.card_pos.mp
    have h1 : (B.filter (fun w' => (u, w') ∈ D_avail)).card ≤
        ((B.filter (fun w' => (u, w') ∈ D_avail)) \ AvoidB).card + AvoidB.card := by
      calc (B.filter (fun w' => (u, w') ∈ D_avail)).card
          ≤ (((B.filter (fun w' => (u, w') ∈ D_avail)) \ AvoidB) ∪ AvoidB).card :=
            Finset.card_le_card (fun w hw => by
              by_cases h : w ∈ AvoidB
              · exact Finset.mem_union_right _ h
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, h⟩))
        _ ≤ _ := Finset.card_union_le _ _
    have h1R : ((B.filter (fun w' => (u, w') ∈ D_avail)).card : ℝ) ≤
        (((B.filter (fun w' => (u, w') ∈ D_avail)) \ AvoidB).card : ℝ) + (AvoidB.card : ℝ) := by
      exact_mod_cast h1
    have hposR : (0 : ℝ) < (((B.filter (fun w' => (u, w') ∈ D_avail)) \ AvoidB).card : ℝ) := by
      nlinarith
    exact_mod_cast hposR
  rcases hGoodB_nonempty with ⟨w, hw⟩
  rcases Finset.mem_sdiff.mp hw with ⟨hwF, hwNotAv⟩
  rcases Finset.mem_filter.mp hwF with ⟨hwB, huw⟩
  exact ⟨u, huAA, w, Finset.mem_sdiff.mpr ⟨hwB, hwNotAv⟩, huw, hu_degAv⟩

/-- Invariant carried across the induction over `T ⊆ V0`. -/
structure SkeletonInv {L : ℕ} (m : ℕ) (hL : 0 < L) (ν γ : ℝ) (B_cap : ℕ)
    (D_avail : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (Ik : Finset (Fin L)) (UsedV : Finset V) (T : Finset V) (S : Finset (V × V)) : Prop where
  sub : S ⊆ D_avail
  onT : ∀ v ∈ T, dOut S v = 1 ∧ dIn S v = 1
  offT : ∀ v ∈ V0 \ T, dOut S v = 0 ∧ dIn S v = 0
  offV0 : ∀ v ∉ V0, dOut S v ≤ 1 ∧ dIn S v ≤ 1
  avoidUsedV : ∀ e ∈ S, e.1 ∉ UsedV ∧ e.2 ∉ UsedV
  avoidIk : ∀ i ∈ Ik, (∀ u ∈ Vc i, dOut S u = 0) ∧ (∀ w ∈ Vc (cycSucc hL i), dIn S w = 0)
  bal : ∀ i : Fin L,
    ((Vc i).filter (fun u => dOut S u = 1)).card =
      ((Vc (cycSucc hL i)).filter (fun w => dIn S w = 1)).card
  cap : ∀ i : Fin L, ((Vc i).filter (fun u => dOut S u = 1)).card ≤ B_cap
  card_le : S.card ≤ T.card * (Nat.ceil (12 / ν) + 5)
  highDeg : ∀ e ∈ S, ∀ j : Fin L, e.2 ∈ Vc j →
    (γ / 2) * (m : ℝ) ≤ (((Vc j).filter (fun w => (e.1, w) ∈ D_avail)).card : ℝ)
  no_ht : ∀ v ∉ V0, ¬(dOut S v = 1 ∧ dIn S v = 1)
  no_v0_v0 : ∀ e ∈ S, ¬(e.1 ∈ V0 ∧ e.2 ∈ V0)

/-- Helper: adding a `Nodup` path of balancing arcs plus `(uv, v)` and `(v, wv)` preserves `SkeletonInv`. -/
private lemma card_filter_eq_one_add {A : Finset V} {fS fE fS' : V → ℕ}
    (hsum : ∀ x, fS' x = fS x + fE x)
    (hE_le1 : ∀ x, fE x ≤ 1 ∧ (fE x = 1 → fS x = 0)) :
    (A.filter (fun x => fS' x = 1)).card =
      (A.filter (fun x => fS x = 1)).card + (A.filter (fun x => fE x = 1)).card := by
  classical
  have hsplit : A.filter (fun x => fS' x = 1) =
      A.filter (fun x => fS x = 1) ∪ A.filter (fun x => fE x = 1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union, hsum x]
    constructor
    · rintro ⟨hxA, hd1⟩
      have hleE := (hE_le1 x).1
      by_cases hE1 : fE x = 1
      · exact Or.inr ⟨hxA, hE1⟩
      · exact Or.inl ⟨hxA, by omega⟩
    · rintro (⟨hxA, hS1⟩ | ⟨hxA, hE1⟩)
      · have hE0 : fE x = 0 := by
          by_contra hne
          have hE1 : fE x = 1 := by have := (hE_le1 x).1; omega
          have := (hE_le1 x).2 hE1; omega
        exact ⟨hxA, by omega⟩
      · have hS0 := (hE_le1 x).2 hE1; exact ⟨hxA, by omega⟩
  have hdisj : Disjoint (A.filter (fun x => fS x = 1)) (A.filter (fun x => fE x = 1)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have := (hE_le1 x).2 (Finset.mem_filter.mp h2).2
    have := (Finset.mem_filter.mp h1).2; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]

private lemma card_filter_dOut_E_new {L : ℕ}
    {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i, Disjoint V0 (Vc i))
    {v uv : V} (hvV0 : v ∈ V0) {iv : Fin L} (huv_Vc : uv ∈ Vc iv)
    {p : List (Fin L)} (hp_nd : p.Nodup) (hp_pos : 0 < p.length)
    (hp_last_eq : p[p.length - 1]'(by omega) = iv)
    (arcOf : Fin (p.length - 1) → V × V)
    (harc1 : ∀ idx : Fin (p.length - 1), (arcOf idx).1 ∈ Vc (p[idx.1]'(by omega)))
    (fE : V → ℕ)
    (hfE : ∀ x, fE x = (if x = uv then 1 else 0) + (if x = v then 1 else 0) +
      (if ∃ idx : Fin (p.length - 1), (arcOf idx).1 = x then 1 else 0))
    (hfE_le1 : ∀ x, fE x ≤ 1)
    (i : Fin L) :
    ((Vc i).filter (fun u => fE u = 1)).card = if i ∈ p then 1 else 0 := by
  classical
  have huv_notV0 : ∀ x ∈ Vc i, x ≠ v := fun x hx h =>
    Finset.disjoint_left.mp (hV0_disj i) (h ▸ hvV0) hx
  by_cases hmem : i ∈ p
  · rw [if_pos hmem]
    rcases List.mem_iff_getElem.mp hmem with ⟨idx_nat, hidx_lt, hidx_eq⟩
    by_cases hi_iv : i = iv
    · rw [hi_iv]
      have heq : (Vc iv).filter (fun u => fE u = 1) = {uv} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨huVc, hd1⟩
          rw [hfE u] at hd1
          have hu_ne_v : u ≠ v := fun h => Finset.disjoint_left.mp (hV0_disj iv) (h ▸ hvV0) huVc
          by_cases h1 : u = uv
          · exact h1
          · simp only [h1, hu_ne_v, ↓reduceIte, zero_add] at hd1
            have hex : ∃ idx : Fin (p.length - 1), (arcOf idx).1 = u := by
              by_contra hno; simp [hno] at hd1
            rcases hex with ⟨idx, rfl⟩
            have hcl : p[idx.1]'(by omega) = iv := by
              by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) (harc1 idx) huVc
            rw [← hp_last_eq] at hcl
            have := (List.Nodup.getElem_inj_iff hp_nd).mp hcl; omega
        · intro hu; rw [hu]
          refine ⟨huv_Vc, ?_⟩
          have hle := hfE_le1 uv; rw [hfE uv] at hle ⊢
          have : (if uv = uv then 1 else 0) = 1 := if_pos rfl; omega
      rw [heq]; simp
    · have hlt_k : idx_nat < p.length - 1 := by
        have hne_k : idx_nat ≠ p.length - 1 := by
          intro hEq; apply hi_iv; rw [← hp_last_eq, ← hidx_eq]; congr 1
        omega
      have heq : (Vc i).filter (fun u => fE u = 1) = {(arcOf ⟨idx_nat, hlt_k⟩).1} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨huVc, hd1⟩
          rw [hfE u] at hd1
          have hu_ne_uv : u ≠ uv := fun h => hi_iv (by
            by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) huVc (h ▸ huv_Vc))
          simp only [hu_ne_uv, huv_notV0 u huVc, ↓reduceIte, zero_add] at hd1
          have hex : ∃ idx : Fin (p.length - 1), (arcOf idx).1 = u := by
            by_contra hno; simp [hno] at hd1
          rcases hex with ⟨idx, rfl⟩
          have hcl : p[idx.1]'(by omega) = p[idx_nat]'hidx_lt := by
            rw [hidx_eq]
            by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) (harc1 idx) huVc
          have hidx_eq2 : idx.1 = idx_nat := (List.Nodup.getElem_inj_iff hp_nd).mp hcl
          exact congrArg (fun k => (arcOf k).1) (Fin.ext hidx_eq2)
        · rintro rfl
          have h1' := harc1 ⟨idx_nat, hlt_k⟩; rw [hidx_eq] at h1'
          refine ⟨h1', ?_⟩
          have hle := hfE_le1 (arcOf ⟨idx_nat, hlt_k⟩).1; rw [hfE] at hle ⊢
          have hex : ∃ idx : Fin (p.length - 1), (arcOf idx).1 = (arcOf ⟨idx_nat, hlt_k⟩).1 :=
            ⟨⟨idx_nat, hlt_k⟩, rfl⟩
          simp only [hex, ↓reduceIte] at hle ⊢; omega
      rw [heq]; simp
  · rw [if_neg hmem]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u huVc hd1
    rw [hfE u] at hd1
    have hu_ne_uv : u ≠ uv := by
      intro h; subst h
      have hcl : i = iv := by
        by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) huVc huv_Vc
      rw [hcl, ← hp_last_eq] at hmem; exact hmem (List.getElem_mem _)
    simp only [hu_ne_uv, huv_notV0 u huVc, ↓reduceIte, zero_add] at hd1
    have hex : ∃ idx : Fin (p.length - 1), (arcOf idx).1 = u := by
      by_contra hno; simp [hno] at hd1
    rcases hex with ⟨idx, rfl⟩
    have hcl : i = p[idx.1]'(by omega) := by
      by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) huVc (harc1 idx)
    rw [hcl] at hmem; exact hmem (List.getElem_mem _)

private lemma card_filter_dIn_E_new {L : ℕ} (hL : 0 < L)
    {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i, Disjoint V0 (Vc i))
    {v wv : V} (hvV0 : v ∈ V0) {jv : Fin L} (hwv_Vc : wv ∈ Vc (cycSucc hL jv))
    {p : List (Fin L)} (hp_nd : p.Nodup) (hp_pos : 0 < p.length)
    (hp_head_eq : p[0]'hp_pos = jv)
    (arcOf : Fin (p.length - 1) → V × V)
    (harc2 : ∀ idx : Fin (p.length - 1), (arcOf idx).2 ∈ Vc (cycSucc hL (p[idx.1 + 1]'(by omega))))
    (fE : V → ℕ)
    (hfE : ∀ x, fE x = (if x = v then 1 else 0) + (if x = wv then 1 else 0) +
      (if ∃ idx : Fin (p.length - 1), (arcOf idx).2 = x then 1 else 0))
    (hfE_le1 : ∀ x, fE x ≤ 1)
    (i : Fin L) :
    ((Vc (cycSucc hL i)).filter (fun w => fE w = 1)).card = if i ∈ p then 1 else 0 := by
  classical
  have hwv_notV0 : ∀ x ∈ Vc (cycSucc hL i), x ≠ v := fun x hx h =>
    Finset.disjoint_left.mp (hV0_disj (cycSucc hL i)) (h ▸ hvV0) hx
  by_cases hmem : i ∈ p
  · rw [if_pos hmem]
    rcases List.mem_iff_getElem.mp hmem with ⟨idx_nat, hidx_lt, hidx_eq⟩
    by_cases hi_jv : i = jv
    · rw [hi_jv]
      have heq : (Vc (cycSucc hL jv)).filter (fun w => fE w = 1) = {wv} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hwVc, hd1⟩
          rw [hfE w] at hd1
          have hw_ne_v : w ≠ v := fun h => Finset.disjoint_left.mp (hV0_disj (cycSucc hL jv)) (h ▸ hvV0) hwVc
          by_cases h1 : w = wv
          · exact h1
          · simp only [h1, hw_ne_v, ↓reduceIte, zero_add] at hd1
            have hex : ∃ idx : Fin (p.length - 1), (arcOf idx).2 = w := by
              by_contra hno; simp [hno] at hd1
            rcases hex with ⟨idx, rfl⟩
            have hcl : cycSucc hL (p[idx.1 + 1]'(by omega)) = cycSucc hL jv := by
              by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) (harc2 idx) hwVc
            have hcl' := cycSucc_injective hL hcl
            rw [← hp_head_eq] at hcl'
            have := (List.Nodup.getElem_inj_iff hp_nd).mp hcl'; omega
        · intro hw; rw [hw]
          refine ⟨hwv_Vc, ?_⟩
          have hle := hfE_le1 wv; rw [hfE wv] at hle ⊢
          have : (if wv = wv then 1 else 0) = 1 := if_pos rfl; omega
      rw [heq]; simp
    · have hpos_idx : 0 < idx_nat := by
        by_contra h0
        have hzero : idx_nat = 0 := by omega
        apply hi_jv; rw [← hp_head_eq, ← hidx_eq]; congr 1
      have heq : (Vc (cycSucc hL i)).filter (fun w => fE w = 1) =
          {(arcOf ⟨idx_nat - 1, by omega⟩).2} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hwVc, hd1⟩
          rw [hfE w] at hd1
          have hw_ne_wv : w ≠ wv := fun h => hi_jv (by
            have hcl : cycSucc hL i = cycSucc hL jv := by
              by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) hwVc (h ▸ hwv_Vc)
            exact cycSucc_injective hL hcl)
          simp only [hw_ne_wv, hwv_notV0 w hwVc, ↓reduceIte, zero_add] at hd1
          have hex : ∃ idx : Fin (p.length - 1), (arcOf idx).2 = w := by
            by_contra hno; simp [hno] at hd1
          rcases hex with ⟨idx, rfl⟩
          have hcl : cycSucc hL (p[idx.1 + 1]'(by omega)) = cycSucc hL i := by
            by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) (harc2 idx) hwVc
          have hcl' : p[idx.1 + 1]'(by omega) = p[idx_nat]'hidx_lt := by
            rw [hidx_eq]; exact cycSucc_injective hL hcl
          have hidx_eq2 : idx.1 + 1 = idx_nat := (List.Nodup.getElem_inj_iff hp_nd).mp hcl'
          exact congrArg (fun k => (arcOf k).2) (Fin.ext (by dsimp only; omega))
        · rintro rfl
          have h1' := harc2 ⟨idx_nat - 1, by omega⟩
          have heq_idx : p[idx_nat - 1 + 1]'(by omega) = i := by rw [← hidx_eq]; congr 1; omega
          rw [heq_idx] at h1'
          refine ⟨h1', ?_⟩
          have hle := hfE_le1 (arcOf ⟨idx_nat - 1, by omega⟩).2; rw [hfE] at hle ⊢
          have hex : ∃ idx : Fin (p.length - 1), (arcOf idx).2 = (arcOf ⟨idx_nat - 1, by omega⟩).2 :=
            ⟨⟨idx_nat - 1, by omega⟩, rfl⟩
          simp only [hex, ↓reduceIte] at hle ⊢; omega
      rw [heq]; simp
  · rw [if_neg hmem]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hwVc hd1
    rw [hfE w] at hd1
    have hw_ne_wv : w ≠ wv := by
      intro h; subst h
      have hcl : cycSucc hL i = cycSucc hL jv := by
        by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) hwVc hwv_Vc
      have hcl' := cycSucc_injective hL hcl
      rw [hcl', ← hp_head_eq] at hmem; exact hmem (List.getElem_mem _)
    simp only [hw_ne_wv, hwv_notV0 w hwVc, ↓reduceIte, zero_add] at hd1
    have hex : ∃ idx : Fin (p.length - 1), (arcOf idx).2 = w := by
      by_contra hno; simp [hno] at hd1
    rcases hex with ⟨idx, rfl⟩
    have hcl : cycSucc hL i = cycSucc hL (p[idx.1 + 1]'(by omega)) := by
      by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) hwVc (harc2 idx)
    rw [cycSucc_injective hL hcl] at hmem; exact hmem (List.getElem_mem _)

private lemma skeleton_add_vertex {L m : ℕ} (hL : 0 < L)
    {ν γ : ℝ} {B_cap : ℕ}
    {D_avail : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i, Disjoint V0 (Vc i))
    {Ik Over : Finset (Fin L)} {UsedV : Finset V}
    (hUsedV_disj : Disjoint UsedV V0)
    {T : Finset V} {S : Finset (V × V)}
    (hOver_def : ∀ i ∉ Over, ((Vc i).filter (fun u => dOut S u = 1)).card + 1 < B_cap)
    (hInv : SkeletonInv m hL ν γ B_cap D_avail V0 Vc Ik UsedV T S)
    (hTsub : T ⊆ V0)
    {v : V} (hvV0 : v ∈ V0) (hvT : v ∉ T)
    {iv jv : Fin L} {uv wv : V}
    (huv_Vc : uv ∈ Vc iv) (huv_D : (uv, v) ∈ D_avail) (huv_notUsedV : uv ∉ UsedV)
    (huv_dOut0 : dOut S uv = 0) (huv_dIn0 : dIn S uv = 0)
    (hwv_Vc : wv ∈ Vc (cycSucc hL jv)) (hwv_D : (v, wv) ∈ D_avail) (hwv_notUsedV : wv ∉ UsedV)
    (hwv_dIn0 : dIn S wv = 0) (hwv_dOut0 : dOut S wv = 0) (huv_ne_wv : uv ≠ wv)
    (hwv_deg : (γ / 2) * (m : ℝ) ≤ (((Vc (cycSucc hL jv)).filter (fun w => (v, w) ∈ D_avail)).card : ℝ))
    {p : List (Fin L)} (hp_nd : p.Nodup) (hp_head : p.head? = some jv) (hp_last : p.getLast? = some iv)
    (hp_len : p.length ≤ Nat.ceil (12 / ν) + 3)
    (hp_notIk : ∀ z ∈ p, z ∉ Ik) (hp_notOver : ∀ z ∈ p, z ∉ Over)
    (arcOf : Fin (p.length - 1) → V × V)
    (harc_spec : ∀ idx : Fin (p.length - 1),
      (arcOf idx).1 ∈ Vc (p[idx.1]'(by omega)) ∧
      (arcOf idx).2 ∈ Vc (cycSucc hL (p[idx.1 + 1]'(by omega))) ∧
      arcOf idx ∈ D_avail ∧
      (arcOf idx).1 ∉ UsedV ∧ (arcOf idx).2 ∉ UsedV ∧
      dOut S (arcOf idx).1 = 0 ∧ dIn S (arcOf idx).2 = 0 ∧
      (γ / 2) * (m : ℝ) ≤ (((Vc (cycSucc hL (p[idx.1 + 1]'(by omega)))).filter
        (fun w' => ((arcOf idx).1, w') ∈ D_avail)).card : ℝ))
    (harc_no_ht : (∀ idx : Fin (p.length - 1), dIn S (arcOf idx).1 = 0 ∧ dOut S (arcOf idx).2 = 0) ∧
      (∀ idx : Fin (p.length - 1), (arcOf idx).1 ≠ wv) ∧
      (∀ idx : Fin (p.length - 1), (arcOf idx).2 ≠ uv) ∧
      (∀ idx1 idx2 : Fin (p.length - 1), (arcOf idx1).1 ≠ (arcOf idx2).2)) :
    ∃ S' : Finset (V × V), SkeletonInv m hL ν γ B_cap D_avail V0 Vc Ik UsedV (insert v T) S' := by
  classical
  have hv_zero : dOut S v = 0 ∧ dIn S v = 0 := hInv.offT v (Finset.mem_sdiff.mpr ⟨hvV0, hvT⟩)
  have hp_pos : 0 < p.length := by
    cases p with
    | nil => simp at hp_head
    | cons _ _ => simp
  let k_len := p.length - 1
  have hp_head_eq : p[0]'hp_pos = jv := by
    cases p with
    | nil => simp at hp_head
    | cons a as => simpa using hp_head
  have hp_last_eq : p[k_len]'(by omega) = iv := by
    have hgl := hp_last
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hgl
    exact Option.some.inj hgl
  have htail_inj : Function.Injective (fun idx : Fin k_len => (arcOf idx).1) := by
    intro i1 i2 hEq
    dsimp only at hEq
    have h1 := (harc_spec i1).1
    have h2 := (harc_spec i2).1
    rw [hEq] at h1
    have hcl : p[i1.1]'(by omega) = p[i2.1]'(by omega) := by
      by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h1 h2
    exact Fin.ext ((List.Nodup.getElem_inj_iff hp_nd).mp hcl)
  have hhead_inj : Function.Injective (fun idx : Fin k_len => (arcOf idx).2) := by
    intro i1 i2 hEq
    dsimp only at hEq
    have h1 := (harc_spec i1).2.1
    have h2 := (harc_spec i2).2.1
    rw [hEq] at h1
    have hcl : cycSucc hL (p[i1.1 + 1]'(by omega)) = cycSucc hL (p[i2.1 + 1]'(by omega)) := by
      by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h1 h2
    have hidx_eq : i1.1 + 1 = i2.1 + 1 := (List.Nodup.getElem_inj_iff hp_nd).mp (cycSucc_injective hL hcl)
    exact Fin.ext (by omega)
  have htail_ne_uv : ∀ idx : Fin k_len, (arcOf idx).1 ≠ uv := by
    intro idx hEq
    have h1 := (harc_spec idx).1; rw [hEq] at h1
    have hcl : p[idx.1]'(by omega) = iv := by
      by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h1 huv_Vc
    rw [← hp_last_eq] at hcl
    have := (List.Nodup.getElem_inj_iff hp_nd).mp hcl; omega
  have hhead_ne_wv : ∀ idx : Fin k_len, (arcOf idx).2 ≠ wv := by
    intro idx hEq
    have h1 := (harc_spec idx).2.1; rw [hEq] at h1
    have hcl : cycSucc hL (p[idx.1 + 1]'(by omega)) = cycSucc hL jv := by
      by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) h1 hwv_Vc
    have hcl' := cycSucc_injective hL hcl
    rw [← hp_head_eq] at hcl'
    have := (List.Nodup.getElem_inj_iff hp_nd).mp hcl'; omega
  let B_arcs : Finset (V × V) := Finset.univ.image arcOf
  let E_new : Finset (V × V) := insert (uv, v) (insert (v, wv) B_arcs)
  let S' : Finset (V × V) := S ∪ E_new
  have huv_ne_v : uv ≠ v := fun h => Finset.disjoint_left.mp (hV0_disj iv) (h ▸ hvV0) huv_Vc
  have hwv_ne_v : wv ≠ v := fun h => Finset.disjoint_left.mp (hV0_disj (cycSucc hL jv)) (h ▸ hvV0) hwv_Vc
  have harc1_ne_v : ∀ idx : Fin k_len, (arcOf idx).1 ≠ v := fun idx h =>
    Finset.disjoint_left.mp (hV0_disj _) (h ▸ hvV0) (harc_spec idx).1
  have harc2_ne_v : ∀ idx : Fin k_len, (arcOf idx).2 ≠ v := fun idx h =>
    Finset.disjoint_left.mp (hV0_disj _) (h ▸ hvV0) (harc_spec idx).2.1
  have hE_new_dOut : ∀ x : V,
      dOut E_new x = (if x = uv then 1 else 0) + (if x = v then 1 else 0) +
        (if ∃ idx : Fin k_len, (arcOf idx).1 = x then 1 else 0) := by
    intro x
    have hB_dOut : dOut B_arcs x = if ∃ idx : Fin k_len, (arcOf idx).1 = x then 1 else 0 := by
      unfold dOut
      split_ifs with hex
      · rcases hex with ⟨idx0, hidx0⟩
        have heq : B_arcs.filter (fun e => e.1 = x) = {arcOf idx0} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton, B_arcs, Finset.mem_image,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨idx, rfl⟩, hx⟩; rw [htail_inj (hx.trans hidx0.symm)]
          · rintro rfl; exact ⟨⟨idx0, rfl⟩, hidx0⟩
        rw [heq]; simp
      · push_neg at hex
        have heq : B_arcs.filter (fun e => e.1 = x) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.not_mem_empty, iff_false, B_arcs,
            Finset.mem_image, Finset.mem_univ, true_and]
          rintro ⟨⟨idx, rfl⟩, hx⟩; exact hex idx hx
        rw [heq]; simp
    have hvw_notB : (v, wv) ∉ B_arcs := by
      intro h; rcases Finset.mem_image.mp h with ⟨idx, _, hEq⟩
      exact harc1_ne_v idx (congrArg Prod.fst hEq)
    have huv_not : (uv, v) ∉ insert (v, wv) B_arcs := by
      intro h
      rcases Finset.mem_insert.mp h with hEq | hB
      · exact huv_ne_v (congrArg Prod.fst hEq)
      · rcases Finset.mem_image.mp hB with ⟨idx, _, hEq⟩
        exact htail_ne_uv idx (congrArg Prod.fst hEq)
    dsimp only [E_new]
    rw [dOut_insert_of_not_mem _ _ _ x huv_not, dOut_insert_of_not_mem _ _ _ x hvw_notB, hB_dOut]
    have h1 : (uv = x) ↔ (x = uv) := eq_comm
    have h2 : (v = x) ↔ (x = v) := eq_comm
    simp only [h1, h2]; ring
  have hE_new_dIn : ∀ x : V,
      dIn E_new x = (if x = v then 1 else 0) + (if x = wv then 1 else 0) +
        (if ∃ idx : Fin k_len, (arcOf idx).2 = x then 1 else 0) := by
    intro x
    have hB_dIn : dIn B_arcs x = if ∃ idx : Fin k_len, (arcOf idx).2 = x then 1 else 0 := by
      unfold dIn
      split_ifs with hex
      · rcases hex with ⟨idx0, hidx0⟩
        have heq : B_arcs.filter (fun e => e.2 = x) = {arcOf idx0} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton, B_arcs, Finset.mem_image,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨idx, rfl⟩, hx⟩; rw [hhead_inj (hx.trans hidx0.symm)]
          · rintro rfl; exact ⟨⟨idx0, rfl⟩, hidx0⟩
        rw [heq]; simp
      · push_neg at hex
        have heq : B_arcs.filter (fun e => e.2 = x) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.not_mem_empty, iff_false, B_arcs,
            Finset.mem_image, Finset.mem_univ, true_and]
          rintro ⟨⟨idx, rfl⟩, hx⟩; exact hex idx hx
        rw [heq]; simp
    have hvw_notB : (v, wv) ∉ B_arcs := by
      intro h; rcases Finset.mem_image.mp h with ⟨idx, _, hEq⟩
      exact hhead_ne_wv idx (congrArg Prod.snd hEq)
    have huv_not : (uv, v) ∉ insert (v, wv) B_arcs := by
      intro h
      rcases Finset.mem_insert.mp h with hEq | hB
      · exact hwv_ne_v (congrArg Prod.snd hEq).symm
      · rcases Finset.mem_image.mp hB with ⟨idx, _, hEq⟩
        exact harc2_ne_v idx (congrArg Prod.snd hEq)
    dsimp only [E_new]
    rw [dIn_insert_of_not_mem _ _ _ x huv_not, dIn_insert_of_not_mem _ _ _ x hvw_notB, hB_dIn]
    have h1 : (v = x) ↔ (x = v) := eq_comm
    have h2 : (wv = x) ↔ (x = wv) := eq_comm
    simp only [h1, h2]; ring
  have hdisj_SE : Disjoint S E_new := by
    rw [Finset.disjoint_right]
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he1
    · exact not_mem_of_dOut_eq_zero S uv v huv_dOut0
    · rcases Finset.mem_insert.mp he1 with rfl | he2
      · exact not_mem_of_dOut_eq_zero S v wv hv_zero.1
      · rcases Finset.mem_image.mp he2 with ⟨idx, _, rfl⟩
        exact not_mem_of_dOut_eq_zero S (arcOf idx).1 (arcOf idx).2 (harc_spec idx).2.2.2.2.2.1
  have hS'_dOut : ∀ x, dOut S' x = dOut S x + dOut E_new x := by
    intro x; unfold dOut
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_SE)]
  have hS'_dIn : ∀ x, dIn S' x = dIn S x + dIn E_new x := by
    intro x; unfold dIn
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_SE)]
  have hE_dOut_le1 : ∀ x, dOut E_new x ≤ 1 ∧ (dOut E_new x = 1 → dOut S x = 0) := by
    intro x; rw [hE_new_dOut x]
    by_cases h1 : x = uv
    · rw [h1]
      have h3 : ¬∃ idx : Fin k_len, (arcOf idx).1 = uv := fun ⟨idx, h⟩ => htail_ne_uv idx h
      simp [huv_ne_v, h3, huv_dOut0]
    · by_cases h2 : x = v
      · rw [h2]
        have h3 : ¬∃ idx : Fin k_len, (arcOf idx).1 = v := fun ⟨idx, h⟩ => harc1_ne_v idx h
        simp [huv_ne_v.symm, h3, hv_zero.1]
      · by_cases h3 : ∃ idx : Fin k_len, (arcOf idx).1 = x
        · rcases h3 with ⟨idx, rfl⟩
          simp [h1, h2, (harc_spec idx).2.2.2.2.2.1]
        · simp [h1, h2, h3]
  have hE_dIn_le1 : ∀ x, dIn E_new x ≤ 1 ∧ (dIn E_new x = 1 → dIn S x = 0) := by
    intro x; rw [hE_new_dIn x]
    by_cases h1 : x = v
    · rw [h1]
      have h3 : ¬∃ idx : Fin k_len, (arcOf idx).2 = v := fun ⟨idx, h⟩ => harc2_ne_v idx h
      simp [hwv_ne_v.symm, h3, hv_zero.2]
    · by_cases h2 : x = wv
      · rw [h2]
        have h3 : ¬∃ idx : Fin k_len, (arcOf idx).2 = wv := fun ⟨idx, h⟩ => hhead_ne_wv idx h
        simp [hwv_ne_v, h3, hwv_dIn0]
      · by_cases h3 : ∃ idx : Fin k_len, (arcOf idx).2 = x
        · rcases h3 with ⟨idx, rfl⟩
          simp [h1, h2, (harc_spec idx).2.2.2.2.2.2.1]
        · simp [h1, h2, h3]
  -- Exact cluster tail/head count increments
  have hcl_out : ∀ i : Fin L,
      ((Vc i).filter (fun u => dOut S' u = 1)).card =
        ((Vc i).filter (fun u => dOut S u = 1)).card + if i ∈ p then 1 else 0 := by
    intro i
    rw [card_filter_eq_one_add hS'_dOut hE_dOut_le1,
      card_filter_dOut_E_new hVc_disj hV0_disj hvV0 huv_Vc hp_nd hp_pos hp_last_eq arcOf
        (fun idx => (harc_spec idx).1) (dOut E_new) hE_new_dOut (fun x => (hE_dOut_le1 x).1) i]
  have hcl_in : ∀ i : Fin L,
      ((Vc (cycSucc hL i)).filter (fun w => dIn S' w = 1)).card =
        ((Vc (cycSucc hL i)).filter (fun w => dIn S w = 1)).card + if i ∈ p then 1 else 0 := by
    intro i
    rw [card_filter_eq_one_add hS'_dIn hE_dIn_le1,
      card_filter_dIn_E_new hL hVc_disj hV0_disj hvV0 hwv_Vc hp_nd hp_pos hp_head_eq arcOf
        (fun idx => (harc_spec idx).2.1) (dIn E_new) hE_new_dIn (fun x => (hE_dIn_le1 x).1) i]
  refine ⟨S', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro e he
    rcases Finset.mem_union.mp he with hS | hE
    · exact hInv.sub hS
    · rcases Finset.mem_insert.mp hE with rfl | hE1
      · exact huv_D
      · rcases Finset.mem_insert.mp hE1 with rfl | hE2
        · exact hwv_D
        · rcases Finset.mem_image.mp hE2 with ⟨idx, _, rfl⟩
          exact (harc_spec idx).2.2.1
  · intro x hx
    rcases Finset.mem_insert.mp hx with hxv | hxT
    · rw [hxv, hS'_dOut v, hS'_dIn v, hv_zero.1, hv_zero.2]
      have h1 : dOut E_new v = 1 := by
        have hle := (hE_dOut_le1 v).1; rw [hE_new_dOut v] at hle ⊢
        have : (if v = v then 1 else 0) = 1 := if_pos rfl; omega
      have h2 : dIn E_new v = 1 := by
        have hle := (hE_dIn_le1 v).1; rw [hE_new_dIn v] at hle ⊢
        have : (if v = v then 1 else 0) = 1 := if_pos rfl; omega
      omega
    · have hxV0 : x ∈ V0 := hTsub hxT
      have hx_ne_v : x ≠ v := fun h => hvT (h ▸ hxT)
      have hx_ne_uv : x ≠ uv := fun h => Finset.disjoint_left.mp (hV0_disj iv) hxV0 (h ▸ huv_Vc)
      have hx_ne_wv : x ≠ wv := fun h => Finset.disjoint_left.mp (hV0_disj (cycSucc hL jv)) hxV0 (h ▸ hwv_Vc)
      have hx_not_a1 : ¬∃ idx : Fin k_len, (arcOf idx).1 = x := fun ⟨idx, h⟩ =>
        Finset.disjoint_left.mp (hV0_disj _) hxV0 (h ▸ (harc_spec idx).1)
      have hx_not_a2 : ¬∃ idx : Fin k_len, (arcOf idx).2 = x := fun ⟨idx, h⟩ =>
        Finset.disjoint_left.mp (hV0_disj _) hxV0 (h ▸ (harc_spec idx).2.1)
      rw [hS'_dOut x, hS'_dIn x, hE_new_dOut x, hE_new_dIn x]
      simp only [hx_ne_v, hx_ne_uv, hx_ne_wv, hx_not_a1, hx_not_a2, ↓reduceIte]
      simpa using hInv.onT x hxT
  · intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxV0, hxNot⟩
    have hx_ne_v : x ≠ v := fun h => hxNot (h ▸ Finset.mem_insert_self v T)
    have hx_notT : x ∉ T := fun h => hxNot (Finset.mem_insert_of_mem h)
    have hx_ne_uv : x ≠ uv := fun h => Finset.disjoint_left.mp (hV0_disj iv) hxV0 (h ▸ huv_Vc)
    have hx_ne_wv : x ≠ wv := fun h => Finset.disjoint_left.mp (hV0_disj (cycSucc hL jv)) hxV0 (h ▸ hwv_Vc)
    have hx_not_a1 : ¬∃ idx : Fin k_len, (arcOf idx).1 = x := fun ⟨idx, h⟩ =>
      Finset.disjoint_left.mp (hV0_disj _) hxV0 (h ▸ (harc_spec idx).1)
    have hx_not_a2 : ¬∃ idx : Fin k_len, (arcOf idx).2 = x := fun ⟨idx, h⟩ =>
      Finset.disjoint_left.mp (hV0_disj _) hxV0 (h ▸ (harc_spec idx).2.1)
    rw [hS'_dOut x, hS'_dIn x, hE_new_dOut x, hE_new_dIn x]
    simp only [hx_ne_v, hx_ne_uv, hx_ne_wv, hx_not_a1, hx_not_a2, ↓reduceIte]
    simpa using hInv.offT x (Finset.mem_sdiff.mpr ⟨hxV0, hx_notT⟩)
  · intro x hx
    rw [hS'_dOut x, hS'_dIn x]
    have := hInv.offV0 x hx; have := hE_dOut_le1 x; have := hE_dIn_le1 x
    constructor <;> omega
  · intro e he
    have hv_notUsedV : v ∉ UsedV := Finset.disjoint_right.mp hUsedV_disj hvV0
    rcases Finset.mem_union.mp he with hS | hE
    · exact hInv.avoidUsedV e hS
    · rcases Finset.mem_insert.mp hE with rfl | hE1
      · exact ⟨huv_notUsedV, hv_notUsedV⟩
      · rcases Finset.mem_insert.mp hE1 with rfl | hE2
        · exact ⟨hv_notUsedV, hwv_notUsedV⟩
        · rcases Finset.mem_image.mp hE2 with ⟨idx, _, rfl⟩
          exact ⟨(harc_spec idx).2.2.2.1, (harc_spec idx).2.2.2.2.1⟩
  · intro i hiIk
    have hi_not_p : i ∉ p := fun h => hp_notIk i h hiIk
    constructor
    · intro u huVc
      have hcount := hcl_out i; rw [if_neg hi_not_p, add_zero] at hcount
      have h0_card : ((Vc i).filter (fun u => dOut S u = 1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; have := (hInv.avoidIk i hiIk).1 x hx; omega
      rw [h0_card] at hcount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcount
      have hle : dOut S' u ≤ 1 := by
        rw [hS'_dOut u]; have := (hInv.avoidIk i hiIk).1 u huVc; have := (hE_dOut_le1 u).1; omega
      have hne1 := hcount huVc; omega
    · intro w hwVc
      have hcount := hcl_in i; rw [if_neg hi_not_p, add_zero] at hcount
      have h0_card : ((Vc (cycSucc hL i)).filter (fun w => dIn S w = 1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx; have := (hInv.avoidIk i hiIk).2 x hx; omega
      rw [h0_card] at hcount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcount
      have hle : dIn S' w ≤ 1 := by
        rw [hS'_dIn w]; have := (hInv.avoidIk i hiIk).2 w hwVc; have := (hE_dIn_le1 w).1; omega
      have hne1 := hcount hwVc; omega
  · intro i; rw [hcl_out i, hcl_in i, hInv.bal i]
  · intro i; rw [hcl_out i]
    by_cases hip : i ∈ p
    · rw [if_pos hip]; have := hOver_def i (hp_notOver i hip); omega
    · rw [if_neg hip, add_zero]; exact hInv.cap i
  · have hB_card : B_arcs.card ≤ k_len := (Finset.card_image_le).trans (by simp [k_len])
    have hE_card : E_new.card ≤ k_len + 2 := by
      dsimp only [E_new]
      calc (insert (uv, v) (insert (v, wv) B_arcs)).card
          ≤ (insert (v, wv) B_arcs).card + 1 := Finset.card_insert_le _ _
        _ ≤ B_arcs.card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ k_len + 2 := by omega
    rw [Finset.card_insert_of_not_mem hvT]
    have hS'_card : S'.card ≤ S.card + E_new.card := Finset.card_union_le S E_new
    have hinv_card := hInv.card_le
    have hk_le : k_len + 2 ≤ Nat.ceil (12 / ν) + 5 := by dsimp only [k_len]; omega
    calc S'.card ≤ S.card + E_new.card := hS'_card
      _ ≤ T.card * (Nat.ceil (12 / ν) + 5) + (Nat.ceil (12 / ν) + 5) := by omega
      _ = (T.card + 1) * (Nat.ceil (12 / ν) + 5) := by ring
  · intro e he j hej
    rcases Finset.mem_union.mp he with hS | hE
    · exact hInv.highDeg e hS j hej
    · rcases Finset.mem_insert.mp hE with rfl | hE1
      · exfalso; exact Finset.disjoint_left.mp (hV0_disj j) hvV0 hej
      · rcases Finset.mem_insert.mp hE1 with rfl | hE2
        · have hjeq : j = cycSucc hL jv := by
            by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) hej hwv_Vc
          rwa [hjeq]
        · rcases Finset.mem_image.mp hE2 with ⟨idx, _, rfl⟩
          have hjeq : j = cycSucc hL (p[idx.1 + 1]'(by omega)) := by
            by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) hej (harc_spec idx).2.1
          rw [hjeq]; exact (harc_spec idx).2.2.2.2.2.2.2
  · intro x hxV0 ⟨hdOut1, hdIn1⟩
    have hx_ne_v : x ≠ v := fun h => hxV0 (h ▸ hvV0)
    rw [hS'_dOut x] at hdOut1
    rw [hS'_dIn x] at hdIn1
    have hEout := hE_dOut_le1 x
    have hEin := hE_dIn_le1 x
    by_cases hEo : dOut E_new x = 1
    · have hSo : dOut S x = 0 := hEout.2 hEo
      have hEi : dIn E_new x = 0 := by
        rw [hE_new_dOut x] at hEo
        rw [hE_new_dIn x]
        by_cases h1 : x = uv
        · rw [h1]
          have hno : ¬∃ idx : Fin k_len, (arcOf idx).2 = uv := fun ⟨idx, h⟩ => harc_no_ht.2.2.1 idx h
          have huv_ne_v' : uv ≠ v := h1 ▸ hx_ne_v
          simp [huv_ne_v', huv_ne_wv, hno]
        · simp only [h1, hx_ne_v, ↓reduceIte, zero_add] at hEo
          have hex : ∃ idx : Fin k_len, (arcOf idx).1 = x := by by_contra hno; simp [hno] at hEo
          rcases hex with ⟨idx, rfl⟩
          have hne_wv : (arcOf idx).1 ≠ wv := harc_no_ht.2.1 idx
          have hno : ¬∃ idx2 : Fin k_len, (arcOf idx2).2 = (arcOf idx).1 :=
            fun ⟨idx2, h⟩ => harc_no_ht.2.2.2 idx idx2 h.symm
          simp [hx_ne_v, hne_wv, hno]
      have hSi : dIn S x = 0 := by
        rw [hE_new_dOut x] at hEo
        by_cases h1 : x = uv
        · subst h1; exact huv_dIn0
        · simp only [h1, hx_ne_v, ↓reduceIte, zero_add] at hEo
          have hex : ∃ idx : Fin k_len, (arcOf idx).1 = x := by by_contra hno; simp [hno] at hEo
          rcases hex with ⟨idx, rfl⟩
          exact (harc_no_ht.1 idx).1
      omega
    · have hSo : dOut S x = 1 := by omega
      by_cases hEi : dIn E_new x = 1
      · have hSo0 : dOut S x = 0 := by
          rw [hE_new_dIn x] at hEi
          by_cases h1 : x = wv
          · subst h1; exact hwv_dOut0
          · simp only [hx_ne_v, h1, ↓reduceIte, zero_add, add_zero] at hEi
            have hex : ∃ idx : Fin k_len, (arcOf idx).2 = x := by by_contra hno; simp [hno] at hEi
            rcases hex with ⟨idx, rfl⟩
            exact (harc_no_ht.1 idx).2
        omega
      · exact hInv.no_ht x hxV0 ⟨hSo, by omega⟩
  · intro e he ⟨h1, h2⟩
    rcases Finset.mem_union.mp he with hS | hE
    · exact hInv.no_v0_v0 e hS ⟨h1, h2⟩
    · rcases Finset.mem_insert.mp hE with rfl | hE1
      · exact Finset.disjoint_left.mp (hV0_disj iv) h1 huv_Vc
      · rcases Finset.mem_insert.mp hE1 with rfl | hE2
        · exact Finset.disjoint_left.mp (hV0_disj (cycSucc hL jv)) h2 hwv_Vc
        · rcases Finset.mem_image.mp hE2 with ⟨idx, _, rfl⟩
          exact Finset.disjoint_left.mp (hV0_disj (p[idx.1]'(by omega))) h1 (harc_spec idx).1

private lemma overloaded_card_le {L m : ℕ}
    {ν ε γ : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hγ_pos : 0 < γ)
    (hε_small : ε ≤ ν * γ / (1024 * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ)))
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hm : (64 : ℝ) / γ ≤ (m : ℝ))
    {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_card : (V0.card : ℝ) ≤ ε * (Fintype.card V : ℝ))
    (hLm_ge : (Fintype.card V : ℝ) ≤ 2 * (L : ℝ) * (m : ℝ))
    {B_cap : ℕ} (hB_ge : (γ / 16) * (m : ℝ) - 1 < (B_cap : ℝ)) (hB_ge4 : 4 ≤ B_cap)
    {S : Finset (V × V)}
    (hS_ub : (S.card : ℝ) ≤ (V0.card : ℝ) * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ)) :
    let Over : Finset (Fin L) :=
      Finset.univ.filter (fun i : Fin L => B_cap ≤ ((Vc i).filter (fun u => dOut S u = 1)).card + 1)
    (Over.card : ℝ) ≤ (ν / 12) * (L : ℝ) := by
  classical
  intro Over
  have hsum_ge : Over.card * (B_cap - 1) ≤
      ∑ i ∈ Over, ((Vc i).filter (fun u => dOut S u = 1)).card := by
    calc Over.card * (B_cap - 1) = ∑ _i ∈ Over, (B_cap - 1) := by simp
      _ ≤ ∑ i ∈ Over, ((Vc i).filter (fun u => dOut S u = 1)).card := by
          apply Finset.sum_le_sum; intro i hi
          have := (Finset.mem_filter.mp hi).2; omega
  have hsum_le_S : ∑ i ∈ Over, ((Vc i).filter (fun u => dOut S u = 1)).card ≤ S.card := by
    set U := Over.biUnion (fun i => (Vc i).filter (fun u => dOut S u = 1))
    have hbi_le : U.card ≤ S.card := by
      have hmap : ∀ u ∈ U, ∃ e ∈ S, e.1 = u := by
        intro u hu
        rcases Finset.mem_biUnion.mp hu with ⟨i, _, hui⟩
        have hd1 := (Finset.mem_filter.mp hui).2
        have hpos : 0 < (S.filter (fun e => e.1 = u)).card := by rw [← dOut]; omega
        rcases Finset.card_pos.mp hpos with ⟨e, he⟩
        exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
      let f : V → V × V := fun u => if h : u ∈ U then Classical.choose (hmap u h) else (u, u)
      calc U.card = (U.image f).card := by
            symm; apply Finset.card_image_of_injOn
            intro u1 hu1 u2 hu2 hEq
            have h1 : (f u1).1 = u1 := by dsimp only [f]; rw [dif_pos (Finset.mem_coe.mp hu1)]; exact (Classical.choose_spec (hmap u1 (Finset.mem_coe.mp hu1))).2
            have h2 : (f u2).1 = u2 := by dsimp only [f]; rw [dif_pos (Finset.mem_coe.mp hu2)]; exact (Classical.choose_spec (hmap u2 (Finset.mem_coe.mp hu2))).2
            rw [← h1, ← h2, hEq]
        _ ≤ S.card := by
            apply Finset.card_le_card; intro e he
            rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
            dsimp only [f]; rw [dif_pos hu]; exact (Classical.choose_spec (hmap u hu)).1
    rw [Finset.card_biUnion] at hbi_le
    · exact hbi_le
    · intro i _ j _ hij
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hVc_disj i j hij)
  have hchain : (Over.card : ℝ) * ((B_cap - 1 : ℕ) : ℝ) ≤
      (V0.card : ℝ) * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ) := by
    have h1 : ((Over.card * (B_cap - 1) : ℕ) : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast le_trans hsum_ge hsum_le_S
    push_cast at h1; linarith
  have hB1_ge : (γ / 32) * (m : ℝ) ≤ ((B_cap - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ B_cap), Nat.cast_one]
    have h2 : (2 : ℝ) ≤ (γ / 32) * (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ γ / 32)
      have hcalc : (γ / 32) * (64 / γ) = 2 := by field_simp; ring
      exact hcalc ▸ hmul
    linarith [hB_ge, h2]
  have hV0_ub : (V0.card : ℝ) ≤ 2 * ε * (L : ℝ) * (m : ℝ) :=
    calc (V0.card : ℝ) ≤ ε * (Fintype.card V : ℝ) := hV0_card
      _ ≤ ε * (2 * (L : ℝ) * (m : ℝ)) := mul_le_mul_of_nonneg_left hLm_ge hε.le
      _ = 2 * ε * (L : ℝ) * (m : ℝ) := by ring
  have hprod_ub : (V0.card : ℝ) * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ) ≤
      (ν / 12) * (L : ℝ) * ((γ / 32) * (m : ℝ)) := by
    have hε_bound : 2 * ε * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ) ≤ (ν / 12) * (γ / 32) := by
      have hmul := mul_le_mul_of_nonneg_right hε_small
        (by positivity : (0 : ℝ) ≤ 2 * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ))
      have hcancel : ν * γ / (1024 * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ)) *
          (2 * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ)) = ν * γ / 512 := by field_simp; ring
      have hcmp : ν * γ / 512 ≤ (ν / 12) * (γ / 32) := by nlinarith [mul_pos hν hγ_pos]
      linarith [hmul, hcancel, hcmp]
    calc (V0.card : ℝ) * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ)
        ≤ (2 * ε * (L : ℝ) * (m : ℝ)) * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hV0_ub (by positivity)
      _ = (2 * ε * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ)) * ((L : ℝ) * (m : ℝ)) := by ring
      _ ≤ ((ν / 12) * (γ / 32)) * ((L : ℝ) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hε_bound (by positivity)
      _ = (ν / 12) * (L : ℝ) * ((γ / 32) * (m : ℝ)) := by ring
  have hB1_pos : (0 : ℝ) < (γ / 32) * (m : ℝ) := by positivity
  have h1 : (Over.card : ℝ) * ((γ / 32) * (m : ℝ)) ≤ (Over.card : ℝ) * ((B_cap - 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hB1_ge (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_right (le_trans h1 (le_trans hchain hprod_ub)) hB1_pos

private lemma pick_v0_free_vertex {m : ℕ} {α γ : ℝ} (hγ_pos : 0 < γ) (hγ_le_α : γ ≤ α)
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hm : (64 : ℝ) / γ ≤ (m : ℝ))
    {A UsedV Extra : Finset V} {P : V → Prop} [DecidablePred P]
    {degOut degIn : V → ℕ}
    (hCand_deg : (α / 2) * (m : ℝ) ≤ ((A.filter P).card : ℝ))
    (hUsed_cap : ((UsedV ∩ A).card : ℝ) ≤ (γ / 8) * (m : ℝ))
    (hOut_cap : ((A.filter (fun x => degOut x = 1)).card : ℝ) ≤ (γ / 16) * (m : ℝ))
    (hIn_cap : ((A.filter (fun x => degIn x = 1)).card : ℝ) ≤ (γ / 16) * (m : ℝ))
    (hExtra_card : Extra.card ≤ 2)
    (hDeg_le1 : ∀ x ∈ A, degOut x ≤ 1 ∧ degIn x ≤ 1) :
    ∃ x ∈ A, P x ∧ x ∉ UsedV ∧ degOut x = 0 ∧ degIn x = 0 ∧ x ∉ Extra := by
  classical
  let Cand := A.filter P
  let Avoid := (UsedV ∩ A) ∪ (A.filter (fun x => degOut x = 1)) ∪
    (A.filter (fun x => degIn x = 1)) ∪ Extra
  have hAv_le : (Avoid.card : ℝ) ≤ (γ / 4) * (m : ℝ) + 2 := by
    have h1 : Avoid.card ≤ (UsedV ∩ A).card + (A.filter (fun x => degOut x = 1)).card +
        (A.filter (fun x => degIn x = 1)).card + Extra.card := by
      calc Avoid.card
          ≤ ((UsedV ∩ A) ∪ A.filter (fun x => degOut x = 1) ∪ A.filter (fun x => degIn x = 1)).card + Extra.card :=
            Finset.card_union_le _ _
        _ ≤ ((UsedV ∩ A) ∪ A.filter (fun x => degOut x = 1)).card + (A.filter (fun x => degIn x = 1)).card + Extra.card := by
            gcongr; exact Finset.card_union_le _ _
        _ ≤ (UsedV ∩ A).card + (A.filter (fun x => degOut x = 1)).card + (A.filter (fun x => degIn x = 1)).card + Extra.card := by
            gcongr; exact Finset.card_union_le _ _
    have h1R : (Avoid.card : ℝ) ≤ ((UsedV ∩ A).card : ℝ) +
        ((A.filter (fun x => degOut x = 1)).card : ℝ) +
        ((A.filter (fun x => degIn x = 1)).card : ℝ) + (Extra.card : ℝ) := by
      exact_mod_cast h1
    have hE2 : (Extra.card : ℝ) ≤ 2 := by exact_mod_cast hExtra_card
    linarith
  have hne : (Cand \ Avoid).Nonempty := by
    apply Finset.card_pos.mp
    have h1 : (Cand.card : ℝ) ≤ ((Cand \ Avoid).card : ℝ) + (Avoid.card : ℝ) := by
      exact_mod_cast (show Cand.card ≤ (Cand \ Avoid).card + Avoid.card from
        (Finset.card_le_card (fun x hx => by
          by_cases h : x ∈ Avoid
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))).trans
          (Finset.card_union_le _ _))
    have hγm_ge64 : (64 : ℝ) ≤ γ * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hm hγ_pos.le
      have hcalc : γ * (64 / γ) = 64 := by field_simp
      linarith
    have hγm_le_αm : γ * (m : ℝ) ≤ α * (m : ℝ) := mul_le_mul_of_nonneg_right hγ_le_α hm_pos.le
    have hposR : (0 : ℝ) < ((Cand \ Avoid).card : ℝ) := by linarith
    exact_mod_cast hposR
  rcases hne with ⟨x, hx⟩
  rcases Finset.mem_sdiff.mp hx with ⟨hxC, hxNA⟩
  rcases Finset.mem_filter.mp hxC with ⟨hxA, hxP⟩
  have hxNotUsedV : x ∉ UsedV := fun h =>
    hxNA (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hxA⟩))))
  have hxOut_ne1 : degOut x ≠ 1 := fun h =>
    hxNA (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxA, h⟩))))
  have hxIn_ne1 : degIn x ≠ 1 := fun h =>
    hxNA (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxA, h⟩)))
  have hxNotExtra : x ∉ Extra := fun h => hxNA (Finset.mem_union_right _ h)
  have hx_le := hDeg_le1 x hxA
  exact ⟨x, hxA, hxP, hxNotUsedV, by omega, by omega, hxNotExtra⟩

private lemma pick_bal_tail {m : ℕ} {ε d γ : ℝ} (hε : 0 < ε) (hd : 0 < d) (hγ_pos : 0 < γ)
    (hγ_le_d : γ ≤ d) (hεd : ε ≤ d / 16)
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hm : (64 : ℝ) / γ ≤ (m : ℝ))
    {D D_avail : Finset (V × V)} (hsub : D_avail ⊆ D)
    (hdiff : ∀ x : V, (dOut (D \ D_avail) x : ℝ) ≤ (d / 16) * (m : ℝ))
    {A B UsedV : Finset V} (hA : A.card = m) (hB : B.card = m)
    (hreg : IsEpsRegular ε D A B) (hdens : d ≤ pairDensity D A B)
    (wv : V) {S : Finset (V × V)}
    (hUsed_cap : ((UsedV ∩ A).card : ℝ) ≤ (γ / 8) * (m : ℝ))
    (hOut_cap : ((A.filter (fun u => dOut S u = 1)).card : ℝ) ≤ (γ / 16) * (m : ℝ))
    (hIn_cap : ((A.filter (fun u => dIn S u = 1)).card : ℝ) ≤ (γ / 16) * (m : ℝ))
    (hDeg_le1 : ∀ u ∈ A, dOut S u ≤ 1 ∧ dIn S u ≤ 1) :
    ∃ u ∈ A, u ∉ UsedV ∧ dOut S u = 0 ∧ dIn S u = 0 ∧ u ≠ wv ∧
      (d / 2) * (m : ℝ) ≤ ((B.filter (fun w => (u, w) ∈ D_avail)).card : ℝ) := by
  classical
  let AvoidA := (UsedV ∩ A) ∪ (A.filter (fun u => dOut S u = 1)) ∪
    (A.filter (fun u => dIn S u = 1)) ∪ {wv}
  have hγm_le_dm : γ * (m : ℝ) ≤ d * (m : ℝ) := mul_le_mul_of_nonneg_right hγ_le_d hm_pos.le
  have hdm_ge64 : (64 : ℝ) ≤ d * (m : ℝ) := by
    have h1 : (64 : ℝ) ≤ γ * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hm hγ_pos.le
      have hcalc : γ * (64 / γ) = 64 := by field_simp
      linarith
    linarith
  have hAvA : (AvoidA.card : ℝ) ≤ (3 / 8 : ℝ) * d * (m : ℝ) := by
    have h1 : AvoidA.card ≤ (UsedV ∩ A).card + (A.filter (fun u => dOut S u = 1)).card +
        (A.filter (fun u => dIn S u = 1)).card + 1 := by
      calc AvoidA.card
          ≤ ((UsedV ∩ A) ∪ A.filter (fun u => dOut S u = 1) ∪ A.filter (fun u => dIn S u = 1)).card + ({wv} : Finset V).card :=
            Finset.card_union_le _ _
        _ ≤ ((UsedV ∩ A) ∪ A.filter (fun u => dOut S u = 1)).card + (A.filter (fun u => dIn S u = 1)).card + 1 := by
            simp only [Finset.card_singleton]; gcongr; exact Finset.card_union_le _ _
        _ ≤ (UsedV ∩ A).card + (A.filter (fun u => dOut S u = 1)).card + (A.filter (fun u => dIn S u = 1)).card + 1 := by
            gcongr; exact Finset.card_union_le _ _
    have h1R : (AvoidA.card : ℝ) ≤ ((UsedV ∩ A).card : ℝ) +
        ((A.filter (fun u => dOut S u = 1)).card : ℝ) +
        ((A.filter (fun u => dIn S u = 1)).card : ℝ) + 1 := by
      exact_mod_cast h1
    linarith
  have hm_d : (16 : ℝ) / d ≤ (m : ℝ) := by
    have : (16 : ℝ) / d ≤ 64 / γ := by rw [div_le_div_iff₀ hd hγ_pos]; linarith
    linarith
  rcases exists_reg_balancing_arc hε hd hεd hsub le_rfl hdiff hA hB hreg hdens
      AvoidA ∅ hAvA (by simp; positivity) hm_d with ⟨u, hu, _, _, _, hu_deg⟩
  rcases Finset.mem_sdiff.mp hu with ⟨huA, huNA⟩
  have huNotUsed : u ∉ UsedV := fun h =>
    huNA (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, huA⟩))))
  have huOut_ne1 : dOut S u ≠ 1 := fun h =>
    huNA (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huA, h⟩))))
  have huIn_ne1 : dIn S u ≠ 1 := fun h =>
    huNA (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huA, h⟩)))
  have hu_ne_wv : u ≠ wv := fun h => huNA (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
  have hle := hDeg_le1 u huA
  exact ⟨u, huA, huNotUsed, by omega, by omega, hu_ne_wv, hu_deg⟩

private lemma pick_bal_arcs {L m : ℕ} (hL : 0 < L)
    {ε d ν γ : ℝ} (hε : 0 < ε) (hd : 0 < d) (hγ_pos : 0 < γ)
    (hγ_le_d : γ ≤ d) (hεd : ε ≤ d / 16)
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hm : (64 : ℝ) / γ ≤ (m : ℝ))
    {D D_avail : Finset (V × V)} (hsub : D_avail ⊆ D)
    (hdiff : ∀ x : V, (dOut (D \ D_avail) x : ℝ) ≤ (d / 16) * (m : ℝ))
    {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)}
    (hVc_card : ∀ i, (Vc i).card = m)
    (hVc_disj : ∀ i j, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i, Disjoint V0 (Vc i))
    (hR_reg : ∀ p ∈ R, IsEpsRegular ε D (Vc p.1) (Vc p.2) ∧ d ≤ pairDensity D (Vc p.1) (Vc p.2))
    {B_cap : ℕ} (hB_le : (B_cap : ℝ) ≤ (γ / 16) * (m : ℝ))
    {Ik : Finset (Fin L)} {UsedV T : Finset V} {S : Finset (V × V)}
    (hInv : SkeletonInv m hL ν γ B_cap D_avail V0 Vc Ik UsedV T S)
    (hUsedV_cap : ∀ i : Fin L, ((UsedV ∩ Vc i).card : ℝ) ≤ (γ / 8) * (m : ℝ))
    (hIn_cap_all : ∀ c : Fin L, (((Vc c).filter (fun w => dIn S w = 1)).card : ℝ) ≤ (γ / 16) * (m : ℝ))
    (uv wv : V)
    {p : List (Fin L)} (hp_nd : p.Nodup)
    (hp_step : ∀ (i : ℕ) (hi : i + 1 < p.length), (p[i]'(by omega), p[i + 1]'hi) ∈ shiftR hL R) :
    ∃ arcOf : Fin (p.length - 1) → V × V,
      (∀ idx : Fin (p.length - 1),
        (arcOf idx).1 ∈ Vc (p[idx.1]'(by omega)) ∧
        (arcOf idx).2 ∈ Vc (cycSucc hL (p[idx.1 + 1]'(by omega))) ∧
        arcOf idx ∈ D_avail ∧
        (arcOf idx).1 ∉ UsedV ∧ (arcOf idx).2 ∉ UsedV ∧
        dOut S (arcOf idx).1 = 0 ∧ dIn S (arcOf idx).2 = 0 ∧
        (γ / 2) * (m : ℝ) ≤ (((Vc (cycSucc hL (p[idx.1 + 1]'(by omega)))).filter
          (fun w' => ((arcOf idx).1, w') ∈ D_avail)).card : ℝ)) ∧
      ((∀ idx : Fin (p.length - 1), dIn S (arcOf idx).1 = 0 ∧ dOut S (arcOf idx).2 = 0) ∧
        (∀ idx : Fin (p.length - 1), (arcOf idx).1 ≠ wv) ∧
        (∀ idx : Fin (p.length - 1), (arcOf idx).2 ≠ uv) ∧
        (∀ idx1 idx2 : Fin (p.length - 1), (arcOf idx1).1 ≠ (arcOf idx2).2)) := by
  classical
  have hu_ex : ∀ idx : Fin (p.length - 1),
      ∃ u ∈ Vc (p[idx.1]'(by omega)), u ∉ UsedV ∧ dOut S u = 0 ∧ dIn S u = 0 ∧ u ≠ wv ∧
        (d / 2) * (m : ℝ) ≤ (((Vc (cycSucc hL (p[idx.1 + 1]'(by omega)))).filter
          (fun w => (u, w) ∈ D_avail)).card : ℝ) := by
    intro idx
    have hidx : idx.1 + 1 < p.length := by omega
    have habR : (p[idx.1]'(by omega), cycSucc hL (p[idx.1 + 1]'hidx)) ∈ R :=
      (mem_shiftR hL R _ _).mp (hp_step idx.1 hidx)
    have hreg_ab := hR_reg _ habR
    exact pick_bal_tail hε hd hγ_pos hγ_le_d hεd hm_pos hm hsub hdiff
      (hVc_card _) (hVc_card _) hreg_ab.1 hreg_ab.2 wv
      (hUsedV_cap _) (le_trans (Nat.cast_le.mpr (hInv.cap _)) hB_le) (hIn_cap_all _)
      (fun u hu => hInv.offV0 u (Finset.disjoint_right.mp (hV0_disj _) hu))
  let uOf : Fin (p.length - 1) → V := fun idx => Classical.choose (hu_ex idx)
  have huOf_spec : ∀ idx : Fin (p.length - 1),
      uOf idx ∈ Vc (p[idx.1]'(by omega)) ∧ uOf idx ∉ UsedV ∧
      dOut S (uOf idx) = 0 ∧ dIn S (uOf idx) = 0 ∧ uOf idx ≠ wv ∧
      (d / 2) * (m : ℝ) ≤ (((Vc (cycSucc hL (p[idx.1 + 1]'(by omega)))).filter
        (fun w => (uOf idx, w) ∈ D_avail)).card : ℝ) :=
    fun idx => Classical.choose_spec (hu_ex idx)
  let AllU : Finset V := Finset.univ.image uOf
  have hAllU_inter : ∀ c : Fin L, (AllU ∩ Vc c).card ≤ 1 := by
    intro c
    rw [Finset.card_le_one]
    intro x hx y hy
    rcases Finset.mem_inter.mp hx with ⟨hxU, hxVc⟩
    rcases Finset.mem_inter.mp hy with ⟨hyU, hyVc⟩
    rcases Finset.mem_image.mp hxU with ⟨i1, _, rfl⟩
    rcases Finset.mem_image.mp hyU with ⟨i2, _, rfl⟩
    have hc1 : p[i1.1]'(by omega) = c := by
      by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) (huOf_spec i1).1 hxVc
    have hc2 : p[i2.1]'(by omega) = c := by
      by_contra hne; exact Finset.disjoint_left.mp (hVc_disj _ _ hne) (huOf_spec i2).1 hyVc
    have hi12 : i1.1 = i2.1 := (List.Nodup.getElem_inj_iff hp_nd).mp (hc1.trans hc2.symm)
    exact congrArg uOf (Fin.ext hi12)
  have hw_ex : ∀ idx : Fin (p.length - 1),
      ∃ w ∈ Vc (cycSucc hL (p[idx.1 + 1]'(by omega))),
        (uOf idx, w) ∈ D_avail ∧ w ∉ UsedV ∧ dOut S w = 0 ∧ dIn S w = 0 ∧
        w ∉ insert uv (AllU ∩ Vc (cycSucc hL (p[idx.1 + 1]'(by omega)))) := by
    intro idx
    set c := cycSucc hL (p[idx.1 + 1]'(by omega))
    have hEx_le2 : (insert uv (AllU ∩ Vc c)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by have := hAllU_inter c; omega)
    exact pick_v0_free_vertex hγ_pos hγ_le_d hm_pos hm (huOf_spec idx).2.2.2.2.2
      (hUsedV_cap c) (le_trans (Nat.cast_le.mpr (hInv.cap c)) hB_le) (hIn_cap_all c)
      hEx_le2 (fun w hw => hInv.offV0 w (Finset.disjoint_right.mp (hV0_disj c) hw))
  let arcOf : Fin (p.length - 1) → V × V := fun idx => (uOf idx, Classical.choose (hw_ex idx))
  refine ⟨arcOf, ?_, ?_⟩
  · intro idx
    have hu := huOf_spec idx
    have hw := Classical.choose_spec (hw_ex idx)
    have hγm_le_dm : γ * (m : ℝ) ≤ d * (m : ℝ) := mul_le_mul_of_nonneg_right hγ_le_d hm_pos.le
    exact ⟨hu.1, hw.1, hw.2.1, hu.2.1, hw.2.2.1, hu.2.2.1, hw.2.2.2.2.1, by linarith [hu.2.2.2.2.2]⟩
  · refine ⟨fun idx => ⟨(huOf_spec idx).2.2.2.1, (Classical.choose_spec (hw_ex idx)).2.2.2.1⟩,
      fun idx => (huOf_spec idx).2.2.2.2.1, ?_, ?_⟩
    · intro idx hEq
      have hw := Classical.choose_spec (hw_ex idx)
      change Classical.choose (hw_ex idx) = uv at hEq
      exact hw.2.2.2.2.2 (hEq.symm ▸ Finset.mem_insert_self uv _)
    · intro idx1 idx2 hEq
      rcases Classical.choose_spec (hw_ex idx2) with ⟨hw2_Vc, _, _, _, _, hw2_not⟩
      change uOf idx1 = Classical.choose (hw_ex idx2) at hEq
      apply hw2_not
      apply Finset.mem_insert_of_mem
      exact Finset.mem_inter.mpr ⟨hEq ▸ Finset.mem_image.mpr ⟨idx1, Finset.mem_univ _, rfl⟩, hw2_Vc⟩

/-- Main theorem: constructs a balanced `V0`-skeleton `S ⊆ D_avail` avoiding `Ik` and `UsedV`. -/
theorem build_v0_skeleton {L m : ℕ} (hL : 0 < L)
    {α ν τ ε d γ : ℝ} (hα : 0 < α) (hν : 0 < ν) (hτ : 0 < τ) (hε : 0 < ε) (hd : 0 < d)
    (hγ_pos : 0 < γ) (hγ_le_α : γ ≤ α) (hγ_le_d : γ ≤ d)
    (hτα : τ ≤ α / 8) (hντ : ν ≤ τ)
    (hε_small : ε ≤ ν * γ / (1024 * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ)))
    (hε_half : ε ≤ 1 / 2)
    {D D_avail : Finset (V × V)} (hsub : D_avail ⊆ D)
    {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)}
    (hsetup : IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R)
    (hD_deg : ∀ v : V, (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) ≤ (dOut D_avail v : ℝ) ∧
      (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) ≤ (dIn D_avail v : ℝ))
    (hdiff : ∀ v : V, (dOut (D \ D_avail) v : ℝ) ≤ (d / 16) * (m : ℝ))
    (hm : (64 : ℝ) / γ ≤ (m : ℝ))
    (Ik : Finset (Fin L)) (hIk : (Ik.card : ℝ) ≤ (ν / 3) * (L : ℝ))
    (UsedV : Finset V) (hUsedV_disj : Disjoint UsedV V0)
    (hUsedV_cap : ∀ i : Fin L, ((UsedV ∩ Vc i).card : ℝ) ≤ (γ / 8) * (m : ℝ)) :
    ∃ S : Finset (V × V),
      S ⊆ D_avail ∧
      (∀ v ∈ V0, dOut S v = 1 ∧ dIn S v = 1) ∧
      (∀ v ∉ V0, dOut S v ≤ 1 ∧ dIn S v ≤ 1) ∧
      (∀ e ∈ S, e.1 ∉ UsedV ∧ e.2 ∉ UsedV) ∧
      (∀ i ∈ Ik, (∀ u ∈ Vc i, dOut S u = 0) ∧ (∀ w ∈ Vc (cycSucc hL i), dIn S w = 0)) ∧
      (∀ i : Fin L,
        ((Vc i).filter (fun u => dOut S u = 1)).card =
          ((Vc (cycSucc hL i)).filter (fun w => dIn S w = 1)).card) ∧
      (∀ i : Fin L,
        (((Vc i).filter (fun u => dOut S u = 1)).card : ℝ) ≤ (γ / 16) * (m : ℝ)) ∧
      S.card ≤ V0.card * (Nat.ceil (12 / ν) + 5) ∧
      (∀ e ∈ S, ∀ j : Fin L, e.2 ∈ Vc j →
        (γ / 2) * (m : ℝ) ≤ (((Vc j).filter (fun w => (e.1, w) ∈ D_avail)).card : ℝ)) ∧
      (∀ v ∉ V0, ¬(dOut S v = 1 ∧ dIn S v = 1)) ∧
      (∀ e ∈ S, ¬(e.1 ∈ V0 ∧ e.2 ∈ V0)) := by
  classical
  have hνα : ν ≤ α / 8 := le_trans hντ hτα
  have hVc_card := hsetup.2.1
  have hVc_disj := hsetup.2.2.1
  have hV0_disj := hsetup.2.2.2.1
  have hV0_card := hsetup.2.2.2.2.1
  have hcover_pt := hsetup.2.2.2.2.2.1
  have hR_exp := hsetup.2.2.2.2.2.2.2.1
  have hR_deg := hsetup.2.2.2.2.2.2.2.2.1
  have hR_reg := hsetup.2.2.2.2.2.2.2.2.2.1
  have hcover : V0 ∪ Finset.univ.biUnion Vc = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hcover_pt v
  have hplen_pos : (1 : ℝ) ≤ ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ Nat.ceil (12 / ν) + 5)
  have hν_le1 : ν ≤ 1 := by
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hdeg0 := (hR_deg ⟨0, hL⟩).1
    have hdout_le : (dOut R ⟨0, hL⟩ : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (by
        unfold dOut
        calc (R.filter (fun p => p.1 = ⟨0, hL⟩)).card
            ≤ ((Finset.univ : Finset (Fin L)).image (fun y => ((⟨0, hL⟩ : Fin L), y))).card := by
              apply Finset.card_le_card; intro p hp
              rcases Finset.mem_filter.mp hp with ⟨_, hp1⟩
              exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, Prod.ext hp1.symm rfl⟩
          _ ≤ L := by rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.injEq ..).mp h |>.2)]; simp)
    have hα_le2 : α ≤ 2 := by nlinarith
    linarith
  have hε_le_γ16 : ε ≤ γ / 16 := by
    have h1 : ν * γ / (1024 * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ)) ≤ γ / 16 := by
      have hden : (16 : ℝ) ≤ 1024 * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ) := by nlinarith
      have hnum : ν * γ ≤ γ := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_trans hε_small h1
  have hεα : ε ≤ α / 16 := le_trans hε_le_γ16 (by linarith)
  have hεd : ε ≤ d / 16 := le_trans hε_le_γ16 (by linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hsetup.1
  have hLm_ge : (Fintype.card V : ℝ) ≤ 2 * (L : ℝ) * (m : ℝ) := by
    have hle : Fintype.card V ≤ V0.card + (Finset.univ.biUnion Vc).card := by
      calc Fintype.card V = (Finset.univ : Finset V).card := rfl
        _ = (V0 ∪ Finset.univ.biUnion Vc).card := by rw [hcover]
        _ ≤ V0.card + (Finset.univ.biUnion Vc).card := Finset.card_union_le _ _
    have hbu : (Finset.univ.biUnion Vc).card = L * m := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hVc_disj i j hij)]
      simp [hVc_card]
    rw [hbu] at hle
    have hleR : (Fintype.card V : ℝ) ≤ (V0.card : ℝ) + (L : ℝ) * (m : ℝ) := by exact_mod_cast hle
    have hV0_half : (V0.card : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card V : ℝ) :=
      le_trans hV0_card (mul_le_mul_of_nonneg_right hε_half (Nat.cast_nonneg _))
    linarith
  set B_cap : ℕ := Nat.floor ((γ / 16) * (m : ℝ))
  have hB_le : (B_cap : ℝ) ≤ (γ / 16) * (m : ℝ) := Nat.floor_le (by positivity)
  have hB_ge : (γ / 16) * (m : ℝ) - 1 < (B_cap : ℝ) := Nat.sub_one_lt_floor _
  have hB_ge4 : 4 ≤ B_cap := by
    have : (4 : ℝ) ≤ (γ / 16) * (m : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ γ / 16)
      have hcalc : (γ / 16) * (64 / γ) = 4 := by field_simp; ring
      linarith
    exact Nat.le_floor this
  suffices hT : ∀ T : Finset V, T ⊆ V0 →
      ∃ S : Finset (V × V), SkeletonInv m hL ν γ B_cap D_avail V0 Vc Ik UsedV T S by
    rcases hT V0 (Finset.Subset.refl V0) with ⟨S, hInv⟩
    refine ⟨S, hInv.sub, hInv.onT, hInv.offV0, hInv.avoidUsedV, hInv.avoidIk, hInv.bal, ?_,
      hInv.card_le, hInv.highDeg, hInv.no_ht, hInv.no_v0_v0⟩
    intro i; exact le_trans (Nat.cast_le.mpr (hInv.cap i)) hB_le
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨∅, ⟨Finset.empty_subset _, by simp, by simp [dOut, dIn], by simp [dOut, dIn],
      by simp, by simp [dOut, dIn], by simp [dOut, dIn], by simp [dOut, dIn], by simp, by simp,
      by simp [dOut, dIn], by simp⟩⟩
  | @insert v T hvT ih =>
    intro hsubT
    have hvV0 : v ∈ V0 := hsubT (Finset.mem_insert_self v T)
    have hTsub : T ⊆ V0 := Finset.Subset.trans (Finset.subset_insert v T) hsubT
    rcases ih hTsub with ⟨S, hInv⟩
    have hIn_cap_all : ∀ c : Fin L,
        (((Vc c).filter (fun w => dIn S w = 1)).card : ℝ) ≤ (γ / 16) * (m : ℝ) := by
      intro c
      have hbal_eq : ((Vc c).filter (fun w => dIn S w = 1)).card =
          ((Vc (cycPred hL c)).filter (fun u => dOut S u = 1)).card := by
        have hsucc := cycSucc_cycPred hL c
        conv_lhs => rw [← hsucc]
        exact (hInv.bal (cycPred hL c)).symm
      rw [hbal_eq]; exact le_trans (Nat.cast_le.mpr (hInv.cap (cycPred hL c))) hB_le
    let Over : Finset (Fin L) :=
      Finset.univ.filter (fun i : Fin L => B_cap ≤ ((Vc i).filter (fun u => dOut S u = 1)).card + 1)
    have hOver_card : (Over.card : ℝ) ≤ (ν / 12) * (L : ℝ) :=
      overloaded_card_le hν hε hγ_pos hε_small hm_pos hm hVc_disj hV0_card hLm_ge hB_ge hB_ge4
        (by exact_mod_cast le_trans hInv.card_le (Nat.mul_le_mul_right _ (Finset.card_le_card hTsub)))
    let Forb : Finset (Fin L) := Ik ∪ Over
    have hForb_card : (Forb.card : ℝ) ≤ (5 / 12 : ℝ) * ν * (L : ℝ) := by
      have hle : (Forb.card : ℝ) ≤ (Ik.card : ℝ) + (Over.card : ℝ) := by
        exact_mod_cast Finset.card_union_le Ik Over
      linarith
    -- Pick incoming `uv ∈ Vc iv`
    rcases exists_good_in_cluster hL hα hν hε hνα hεα hVc_card hVc_disj hV0_card hcover
        Forb hForb_card v (hD_deg v).2 with ⟨iv, hiv_not_Forb, hiv_deg⟩
    rcases pick_v0_free_vertex hγ_pos hγ_le_α hm_pos hm hiv_deg (hUsedV_cap iv)
        (le_trans (Nat.cast_le.mpr (hInv.cap iv)) hB_le) (hIn_cap_all iv)
        (by simp : (∅ : Finset V).card ≤ 2)
        (fun u hu => hInv.offV0 u (Finset.disjoint_right.mp (hV0_disj iv) hu)) with
      ⟨uv, huv_Vc, huv_D, huv_notUsedV, huv_dOut0, huv_dIn0, _⟩
    -- Pick outgoing `wv ∈ Vc (cycSucc hL jv)` avoiding `uv`
    let Forb_out : Finset (Fin L) := Forb.image (cycSucc hL)
    have hForb_out_card : (Forb_out.card : ℝ) ≤ (5 / 12 : ℝ) * ν * (L : ℝ) :=
      le_trans (Nat.cast_le.mpr Finset.card_image_le) hForb_card
    rcases exists_good_out_cluster hL hα hν hε hνα hεα hVc_card hVc_disj hV0_card hcover
        Forb_out hForb_out_card v (hD_deg v).1 with ⟨jv_succ, hjvs_not_Forb_out, hjvs_deg⟩
    let jv : Fin L := cycPred hL jv_succ
    have hjv_succ_eq : cycSucc hL jv = jv_succ := cycSucc_cycPred hL jv_succ
    have hjv_not_Forb : jv ∉ Forb := fun hmem =>
      hjvs_not_Forb_out (Finset.mem_image.mpr ⟨jv, hmem, hjv_succ_eq⟩)
    rcases pick_v0_free_vertex hγ_pos hγ_le_α hm_pos hm hjvs_deg (hUsedV_cap jv_succ)
        (le_trans (Nat.cast_le.mpr (hInv.cap jv_succ)) hB_le) (hIn_cap_all jv_succ)
        (by simp : ({uv} : Finset V).card ≤ 2)
        (fun w hw => hInv.offV0 w (Finset.disjoint_right.mp (hV0_disj jv_succ) hw)) with
      ⟨wv, hwv_Vc, hwv_D, hwv_notUsedV, hwv_dOut0, hwv_dIn0, hwv_ne_uv⟩
    have huv_ne_wv : uv ≠ wv := fun h => hwv_ne_uv (Finset.mem_singleton.mpr h.symm)
    -- Find short `Nodup` path `p` in `shiftR hL R` from `jv` to `iv` avoiding `Forb`.
    rcases exists_short_avoiding_path_shiftR hL hα hν hτ hτα hντ R hR_exp hR_deg
        Forb hForb_card jv iv hjv_not_Forb hiv_not_Forb with
      ⟨p, hp_nd, hp_head, hp_last, hp_len, hp_notForb, hp_step⟩
    -- Pick balancing arcs along `p`
    rcases pick_bal_arcs hL hε hd hγ_pos hγ_le_d hεd hm_pos hm hsub hdiff
        hVc_card hVc_disj hV0_disj hR_reg hB_le hInv hUsedV_cap hIn_cap_all uv wv
        hp_nd hp_step with ⟨arcOf, harc_spec, harc_no_ht⟩
    have hOver_def : ∀ i ∉ Over, ((Vc i).filter (fun u => dOut S u = 1)).card + 1 < B_cap := by
      intro i hi
      by_contra hge
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hge⟩)
    exact skeleton_add_vertex hL hVc_disj hV0_disj hUsedV_disj hOver_def
      hInv hTsub hvV0 hvT huv_Vc huv_D huv_notUsedV huv_dOut0 huv_dIn0
      (hjv_succ_eq.symm ▸ hwv_Vc) hwv_D hwv_notUsedV hwv_dIn0 hwv_dOut0 huv_ne_wv
      (by rw [hjv_succ_eq]
          have hγm_le_αm : γ * (m : ℝ) ≤ α * (m : ℝ) := mul_le_mul_of_nonneg_right hγ_le_α hm_pos.le
          linarith [hjvs_deg, hγm_le_αm])
      hp_nd hp_head hp_last hp_len
      (fun z hz hIkz => hp_notForb z hz (Finset.mem_union_left _ hIkz))
      (fun z hz hOz => hp_notForb z hz (Finset.mem_union_right _ hOz))
      arcOf harc_spec harc_no_ht

end Helpers

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.V0SkeletonBuild
