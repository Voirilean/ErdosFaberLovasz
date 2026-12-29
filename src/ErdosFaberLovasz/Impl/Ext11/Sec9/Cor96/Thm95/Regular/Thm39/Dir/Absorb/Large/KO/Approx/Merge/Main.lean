import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39MergeT46Aux
import ErdosFaberLovasz.Specs.Thm39MergeT46FacAux
import ErdosFaberLovasz.Impl.Thm39MergeL45.Main
import ErdosFaberLovasz.Impl.Thm39MergeT46.L33.Main
import ErdosFaberLovasz.Impl.Thm39MergeT46.L35.Main
import ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.Main
import ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Red.Main
import ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Trim.Main
import ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Hall.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Merge.Walks
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Merge.PathAbsorb
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Merge.BuildPath
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Merge.SuperregSub

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Merge

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39MergeT46Aux
open ErdosFaberLovasz.Specs.Thm39MergeT46FacAux

section MainProof

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma equalPartition_cl_disjoint {L m : ℕ} (P : EqualPartition V L m)
    {i j : Fin L} (hij : i ≠ j) : Disjoint (P.cl i) (P.cl j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
  exact hij (Option.some.inj (hvi.symm.trans hvj))

private lemma equalPartition_card_eq {L m : ℕ} (P : EqualPartition V L m) :
    L * m + P.exc.card = Fintype.card V := by
  have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin L)) : Set (Fin L)) P.cl := by
    intro i _ j _ hij
    exact equalPartition_cl_disjoint P hij
  have hdisj_exc : Disjoint (Finset.univ.biUnion P.cl) P.exc := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_biUnion] at hv1
    obtain ⟨i, _, hvi⟩ := hv1
    simp only [EqualPartition.cl, EqualPartition.exc, Finset.mem_filter, Finset.mem_univ,
      true_and] at hvi hv2
    rw [hvi] at hv2
    exact Option.noConfusion hv2
  have hunion : Finset.univ.biUnion P.cl ∪ P.exc = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    cases hc : P.color v with
    | none => right; simp [EqualPartition.exc, hc]
    | some i => left; exact ⟨i, by simp [EqualPartition.cl, hc]⟩
  have hcard1 : (Finset.univ.biUnion P.cl).card = L * m := by
    rw [Finset.card_biUnion hpw]
    simp [EqualPartition.cl, P.hcard]
  have hcard2 := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj_exc, hcard1, Finset.card_univ] at hcard2
  exact hcard2

private lemma reducedHighGraph_loopless (ε d : ℝ) {L m : ℕ} (P : EqualPartition V L m)
    (G' : Finset (V × V)) : IsLooplessDigraph (reducedHighGraph ε d P G') := by
  intro p hp
  simp only [reducedHighGraph, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact hp.1

set_option maxHeartbeats 600000 in
private lemma reducedHighGraph_min_deg
    {α d ε : ℝ} {L m n : ℕ} {P : EqualPartition V L m} {G G' : Finset (V × V)}
    (hVcard : Fintype.card V = n)
    (hα0 : 0 < α) (hd0 : 0 < d) (hd_α : d ≤ α / 100) (hε0 : 0 < ε) (h100ε : 100 * ε ≤ d)
    (hm_pos : 0 < m) (hL_pos : 0 < L)
    (hGdeg : ∀ v : V, α * (n : ℝ) ≤ (dOut G v : ℝ) ∧ α * (n : ℝ) ≤ (dIn G v : ℝ))
    (hexc : (P.exc.card : ℝ) ≤ ε * (n : ℝ))
    (hG'deg : ∀ v : V,
      (dOut G v : ℝ) - (d + ε) * (n : ℝ) < (dOut G' v : ℝ) ∧
      (dIn G v : ℝ) - (d + ε) * (n : ℝ) < (dIn G' v : ℝ))
    (hG'no_in : ∀ i : Fin L, ∀ a ∈ G', a.1 ∈ P.cl i → a.2 ∈ P.cl i → False)
    (hG'reg : ∀ i j : Fin L, i ≠ j →
      IsEpsRegular ε G' (P.cl i) (P.cl j) ∧
      (pairDensity G' (P.cl i) (P.cl j) = 0 ∨ d ≤ pairDensity G' (P.cl i) (P.cl j))) :
    ∀ i : Fin L,
      (α / 2) * (L : ℝ) ≤ (dOut (reducedHighGraph ε d P G') i : ℝ) ∧
      (α / 2) * (L : ℝ) ≤ (dIn (reducedHighGraph ε d P G') i : ℝ) := by
  have hLm_le_n : (L : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have h1 := equalPartition_card_eq P
    rw [hVcard] at h1
    have h2 : L * m ≤ n := by omega
    exact_mod_cast h2
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hcl_card : ∀ j : Fin L, (P.cl j).card = m := fun j => P.hcard j
  have hpair_mem_R : ∀ i j : Fin L, i ≠ j → 0 < pairArcCard G' (P.cl i) (P.cl j) →
      (i, j) ∈ reducedHighGraph ε d P G' := by
    intro i j hij hpos
    simp only [reducedHighGraph, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨hreg, hdens⟩ := hG'reg i j hij
    refine ⟨hij, hreg, ?_⟩
    rcases hdens with h0 | hge
    · exfalso
      unfold pairDensity at h0
      have hnum : (0 : ℝ) < (pairArcCard G' (P.cl i) (P.cl j) : ℝ) := Nat.cast_pos.mpr hpos
      have hden : (0 : ℝ) < ((P.cl i).card : ℝ) * ((P.cl j).card : ℝ) := by
        rw [hcl_card i, hcl_card j]; positivity
      have hgt : 0 < (pairArcCard G' (P.cl i) (P.cl j) : ℝ) /
          (((P.cl i).card : ℝ) * ((P.cl j).card : ℝ)) := div_pos hnum hden
      linarith
    · exact hge
  have hpair_le : ∀ i j : Fin L, pairArcCard G' (P.cl i) (P.cl j) ≤ m * m := by
    intro i j
    unfold pairArcCard
    calc
      (G'.filter (fun a => a.1 ∈ P.cl i ∧ a.2 ∈ P.cl j)).card
        ≤ (P.cl i ×ˢ P.cl j).card := by
          refine Finset.card_le_card ?_
          intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢; exact hp.2
      _ = m * m := by rw [Finset.card_product, hcl_card i, hcl_card j]
  intro i
  constructor
  · -- Outdegree of i in R
    have hsum_lo : (m : ℝ) * ((α - d - ε) * (n : ℝ)) ≤ ∑ v ∈ P.cl i, (dOut G' v : ℝ) := by
      calc
        (m : ℝ) * ((α - d - ε) * (n : ℝ))
          = ∑ _v ∈ P.cl i, ((α - d - ε) * (n : ℝ)) := by simp [hcl_card i]
        _ ≤ ∑ v ∈ P.cl i, (dOut G' v : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro v _
            have h1 := (hGdeg v).1
            have h2 := (hG'deg v).1
            linarith
    have hsum_up_nat : ∑ v ∈ P.cl i, dOut G' v ≤
        m * P.exc.card + dOut (reducedHighGraph ε d P G') i * (m * m) := by
      have hbi : ∑ v ∈ P.cl i, dOut G' v = (G'.filter (fun a => a.1 ∈ P.cl i)).card := by
        have h1 : G'.filter (fun a => a.1 ∈ P.cl i) =
            (P.cl i).biUnion (fun v => G'.filter (fun a => a.1 = v)) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]; constructor
          · rintro ⟨ha1, ha2⟩; exact ⟨a.1, ha2, ha1, rfl⟩
          · rintro ⟨v, hv, ha1, rfl⟩; exact ⟨ha1, hv⟩
        rw [h1, Finset.card_biUnion]
        · rfl
        · intro u _ v _ huv
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          simp only [Finset.mem_filter] at ha1 ha2
          exact huv (ha1.2.symm.trans ha2.2)
      rw [hbi]
      let outR : Finset (Fin L) := Finset.univ.filter (fun j => (i, j) ∈ reducedHighGraph ε d P G')
      have houtR_card : outR.card = dOut (reducedHighGraph ε d P G') i := by
        unfold dOut
        refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
        · intro j hj; simp only [outR, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact ⟨hj, trivial⟩
        · intro _ _ _ _ h; exact congrArg Prod.snd h
        · intro p hp; simp only [Finset.mem_filter] at hp
          exact ⟨p.2, by simp [outR, ← hp.2, hp.1], Prod.ext hp.2.symm rfl⟩
      have hsub : G'.filter (fun a => a.1 ∈ P.cl i) ⊆
          (P.cl i ×ˢ P.exc) ∪ outR.biUnion (fun j => G'.filter (fun a => a.1 ∈ P.cl i ∧ a.2 ∈ P.cl j)) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product, Finset.mem_biUnion] at ha ⊢
        cases hc : P.color a.2 with
        | none => left; exact ⟨ha.2, by simp [EqualPartition.exc, hc]⟩
        | some j =>
          have ha2j : a.2 ∈ P.cl j := by simp [EqualPartition.cl, hc]
          have hij : i ≠ j := by
            intro h; subst h; exact hG'no_in i a ha.1 ha.2 ha2j
          have hpos : 0 < pairArcCard G' (P.cl i) (P.cl j) :=
            Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha.1, ha.2, ha2j⟩⟩
          right
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpair_mem_R i j hij hpos⟩,
            ha.1, ha.2, ha2j⟩
      calc
        (G'.filter (fun a => a.1 ∈ P.cl i)).card
          ≤ ((P.cl i ×ˢ P.exc) ∪ outR.biUnion (fun j => G'.filter (fun a => a.1 ∈ P.cl i ∧ a.2 ∈ P.cl j))).card :=
            Finset.card_le_card hsub
        _ ≤ (P.cl i ×ˢ P.exc).card +
            (outR.biUnion (fun j => G'.filter (fun a => a.1 ∈ P.cl i ∧ a.2 ∈ P.cl j))).card :=
            Finset.card_union_le _ _
        _ ≤ m * P.exc.card + ∑ j ∈ outR, pairArcCard G' (P.cl i) (P.cl j) := by
            rw [Finset.card_product, hcl_card i]
            exact Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ m * P.exc.card + ∑ _j ∈ outR, (m * m) := by
            exact Nat.add_le_add_left (Finset.sum_le_sum (fun j _ => hpair_le i j)) _
        _ = m * P.exc.card + dOut (reducedHighGraph ε d P G') i * (m * m) := by
            simp [houtR_card]
    have hsum_up : ∑ v ∈ P.cl i, (dOut G' v : ℝ) ≤
        (m : ℝ) * (P.exc.card : ℝ) + (dOut (reducedHighGraph ε d P G') i : ℝ) * ((m : ℝ) * (m : ℝ)) := by
      exact_mod_cast hsum_up_nat
    have hstep1 : (α - d - ε) * (n : ℝ) ≤
        (P.exc.card : ℝ) + (dOut (reducedHighGraph ε d P G') i : ℝ) * (m : ℝ) := by
      nlinarith
    have hstep2 : (α - d - 2 * ε) * (n : ℝ) ≤ (dOut (reducedHighGraph ε d P G') i : ℝ) * (m : ℝ) := by
      linarith
    have hstep3 : (α - d - 2 * ε) * (L : ℝ) * (m : ℝ) ≤
        (dOut (reducedHighGraph ε d P G') i : ℝ) * (m : ℝ) := by
      have h1 : 0 ≤ α - d - 2 * ε := by linarith
      nlinarith
    have hstep4 : (α - d - 2 * ε) * (L : ℝ) ≤ (dOut (reducedHighGraph ε d P G') i : ℝ) := by
      nlinarith
    nlinarith
  · -- Indegree of i in R
    have hsum_lo : (m : ℝ) * ((α - d - ε) * (n : ℝ)) ≤ ∑ v ∈ P.cl i, (dIn G' v : ℝ) := by
      calc
        (m : ℝ) * ((α - d - ε) * (n : ℝ))
          = ∑ _v ∈ P.cl i, ((α - d - ε) * (n : ℝ)) := by simp [hcl_card i]
        _ ≤ ∑ v ∈ P.cl i, (dIn G' v : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro v _
            have h1 := (hGdeg v).2
            have h2 := (hG'deg v).2
            linarith
    have hsum_up_nat : ∑ v ∈ P.cl i, dIn G' v ≤
        P.exc.card * m + dIn (reducedHighGraph ε d P G') i * (m * m) := by
      have hbi : ∑ v ∈ P.cl i, dIn G' v = (G'.filter (fun a => a.2 ∈ P.cl i)).card := by
        have h1 : G'.filter (fun a => a.2 ∈ P.cl i) =
            (P.cl i).biUnion (fun v => G'.filter (fun a => a.2 = v)) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]; constructor
          · rintro ⟨ha1, ha2⟩; exact ⟨a.2, ha2, ha1, rfl⟩
          · rintro ⟨v, hv, ha1, rfl⟩; exact ⟨ha1, hv⟩
        rw [h1, Finset.card_biUnion]
        · rfl
        · intro u _ v _ huv
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          simp only [Finset.mem_filter] at ha1 ha2
          exact huv (ha1.2.symm.trans ha2.2)
      rw [hbi]
      let inR : Finset (Fin L) := Finset.univ.filter (fun j => (j, i) ∈ reducedHighGraph ε d P G')
      have hinR_card : inR.card = dIn (reducedHighGraph ε d P G') i := by
        unfold dIn
        refine Finset.card_bij (fun j _ => (j, i)) ?_ ?_ ?_
        · intro j hj; simp only [inR, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact ⟨hj, trivial⟩
        · intro _ _ _ _ h; exact congrArg Prod.fst h
        · intro p hp; simp only [Finset.mem_filter] at hp
          exact ⟨p.1, by simp [inR, ← hp.2, hp.1], Prod.ext rfl hp.2.symm⟩
      have hsub : G'.filter (fun a => a.2 ∈ P.cl i) ⊆
          (P.exc ×ˢ P.cl i) ∪ inR.biUnion (fun j => G'.filter (fun a => a.1 ∈ P.cl j ∧ a.2 ∈ P.cl i)) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product, Finset.mem_biUnion] at ha ⊢
        cases hc : P.color a.1 with
        | none => left; exact ⟨by simp [EqualPartition.exc, hc], ha.2⟩
        | some j =>
          have ha1j : a.1 ∈ P.cl j := by simp [EqualPartition.cl, hc]
          have hji : j ≠ i := by
            intro h; subst h; exact hG'no_in j a ha.1 ha1j ha.2
          have hpos : 0 < pairArcCard G' (P.cl j) (P.cl i) :=
            Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha.1, ha1j, ha.2⟩⟩
          right
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpair_mem_R j i hji hpos⟩,
            ha.1, ha1j, ha.2⟩
      calc
        (G'.filter (fun a => a.2 ∈ P.cl i)).card
          ≤ ((P.exc ×ˢ P.cl i) ∪ inR.biUnion (fun j => G'.filter (fun a => a.1 ∈ P.cl j ∧ a.2 ∈ P.cl i))).card :=
            Finset.card_le_card hsub
        _ ≤ (P.exc ×ˢ P.cl i).card +
            (inR.biUnion (fun j => G'.filter (fun a => a.1 ∈ P.cl j ∧ a.2 ∈ P.cl i))).card :=
            Finset.card_union_le _ _
        _ ≤ P.exc.card * m + ∑ j ∈ inR, pairArcCard G' (P.cl j) (P.cl i) := by
            rw [Finset.card_product, hcl_card i]
            exact Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ P.exc.card * m + ∑ _j ∈ inR, (m * m) := by
            exact Nat.add_le_add_left (Finset.sum_le_sum (fun j _ => hpair_le j i)) _
        _ = P.exc.card * m + dIn (reducedHighGraph ε d P G') i * (m * m) := by
            simp [hinR_card]
    have hsum_up : ∑ v ∈ P.cl i, (dIn G' v : ℝ) ≤
        (P.exc.card : ℝ) * (m : ℝ) + (dIn (reducedHighGraph ε d P G') i : ℝ) * ((m : ℝ) * (m : ℝ)) := by
      exact_mod_cast hsum_up_nat
    have hstep1 : (α - d - ε) * (n : ℝ) ≤
        (P.exc.card : ℝ) + (dIn (reducedHighGraph ε d P G') i : ℝ) * (m : ℝ) := by
      nlinarith
    have hstep2 : (α - d - 2 * ε) * (n : ℝ) ≤ (dIn (reducedHighGraph ε d P G') i : ℝ) * (m : ℝ) := by
      linarith
    have hstep3 : (α - d - 2 * ε) * (L : ℝ) * (m : ℝ) ≤
        (dIn (reducedHighGraph ε d P G') i : ℝ) * (m : ℝ) := by
      have h1 : 0 ≤ α - d - 2 * ε := by linarith
      nlinarith
    have hstep4 : (α - d - 2 * ε) * (L : ℝ) ≤ (dIn (reducedHighGraph ε d P G') i : ℝ) := by
      nlinarith
    nlinarith

private lemma consecutivePairs_length_le {α : Type*} :
    ∀ l : List α, (consecutivePairs l).length ≤ l.length
  | [] => by simp [consecutivePairs]
  | [_] => by simp [consecutivePairs]
  | _ :: y :: t => by
    simp only [consecutivePairs, List.length_cons]
    have ih := consecutivePairs_length_le (y :: t)
    simp only [List.length_cons] at ih
    omega

set_option maxHeartbeats 1600000 in
/-- **Theorem 4.6 of Osthus–Staden** (Kühn–Osthus–Treglown): every sufficiently large
loopless robust `(ν, τ)`-outexpander with linear minimum semidegree `≥ α n` contains a
directed Hamilton cycle. -/
theorem theorem46_proof : Theorem46Statement := by
  intro α ν τ hα0 hα1 hν0 hντ h100τ
  have h12τ : 12 * τ ≤ 1 := by linarith
  have hν_le1 : ν ≤ 1 := by linarith
  -- Parameter selection
  let d : ℝ := min (α / 100) (ν / 20)
  have hd0 : 0 < d := lt_min (by linarith) (by linarith)
  have hd_α : d ≤ α / 100 := min_le_left _ _
  have hd_ν : d ≤ ν / 20 := min_le_right _ _
  have h20d : 20 * d ≤ ν := by linarith
  have hd_lt1 : d < 1 := by linarith
  have hd_le1 : d ≤ 1 := le_of_lt hd_lt1
  have hd_le_ν : d ≤ ν := by linarith
  let ε_out : ℝ := min (d ^ 10 / 10 ^ 6) (1 / 2)
  have hεout0 : 0 < ε_out := lt_min (by positivity) (by norm_num)
  have hεout1 : ε_out < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεout_d10 : 10 ^ 6 * ε_out ≤ d ^ 10 := by
    have h1 : ε_out ≤ d ^ 10 / 10 ^ 6 := min_le_left _ _
    linarith
  have hd10_le_d : d ^ 10 ≤ d := by
    calc
      d ^ 10 = d * d ^ 9 := by ring
      _ ≤ d * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hd0) hd_le1) (le_of_lt hd0)
      _ = d := mul_one d
  have hεout_d : ε_out ≤ d / 10 ^ 6 := by
    have h1 : ε_out ≤ d ^ 10 / 10 ^ 6 := min_le_left _ _
    linarith
  let ε : ℝ := min (ν ^ 2 * ε_out / 10 ^ 6) (min (ν ^ 2 / 200) (min (d / 1000) (1 / 2)))
  have hε0 : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (lt_min (by linarith) (by norm_num)))
  have hε_le_main : ε ≤ ν ^ 2 * ε_out / 10 ^ 6 := min_le_left _ _
  have hε_le_ν2 : ε ≤ ν ^ 2 / 200 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le_d1000 : ε ≤ d / 1000 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_le_half : ε ≤ 1 / 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hε1 : ε < 1 := by linarith
  have h200ε : 200 * ε ≤ ν ^ 2 := by linarith
  have h100ε : 100 * ε ≤ d := by linarith
  have hε_lt_d : ε < d := by linarith
  let η_use : ℝ := 20000 * ε / ν ^ 2
  have hη0 : 0 < η_use := by positivity
  have h4η_out : 4 * η_use ≤ (1 / 10) * ε_out := by
    have hν2_pos : 0 < ν ^ 2 := by positivity
    rw [show 4 * η_use = 80000 * ε / ν ^ 2 by ring]
    rw [div_le_iff₀ hν2_pos]
    nlinarith
  have h20ε_out_le : 20 * ε ≤ (1 / 10) * ε_out := by
    have hν2_le1 : ν ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h20ε_4η_out : 20 * ε + 4 * η_use ≤ ε_out := by linarith
  have h20ε_d8 : 20 * ε ≤ d / 8 := by linarith
  have h4η_d8 : 4 * η_use ≤ d / 8 := by linarith
  have hη4 : η_use ≤ 1 / 4 := by linarith
  -- Obtain thresholds from L35, L33, Mrg, Trim
  obtain ⟨M0, hM0, hL35⟩ :=
    ErdosFaberLovasz.Impl.Thm39MergeT46.L35.Main.lemma35 ε d d ν τ
      hε0 hε1 hd0 le_rfl hd_le_ν hντ h12τ h20d h200ε h100ε
  let M' : ℕ := max M0 2
  have hM'_ge1 : 1 ≤ M' := le_trans hM0 (le_max_left _ _)
  have hM'_ge2 : 2 ≤ M' := le_max_right _ _
  obtain ⟨M, n1, hn1, hM'M, hL33⟩ :=
    ErdosFaberLovasz.Impl.Thm39MergeT46.L33.Main.lemma33 ε hε0 hε1 M' hM'_ge1
  obtain ⟨n2, hn2, hL35_run⟩ := hL35 M' (le_max_left _ _)
  obtain ⟨m0, hm0, hMrg⟩ :=
    ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.Main.superreg_merge ε_out d
      hεout0 hεout1 hd0 hd_lt1 hεout_d10
  obtain ⟨m_trim, hm_trim, hTrim⟩ :=
    ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Trim.Main.superreg_trim ε d hε0 hε1 hd0 h100ε
  -- Choose `n0` large enough for all cluster-size and room bounds
  let K : ℕ := Nat.ceil (8 / ν) + 3
  let M_pos : ℝ := max (M : ℝ) 1
  have hM_pos : 0 < M_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_le_Mpos : (M : ℝ) ≤ M_pos := le_max_left _ _
  let B_m : ℝ := max ((m_trim : ℝ) + 1)
    (max (4 * (m0 : ℝ))
      (max (10 * ((2 * K * (M * K) + K + 4 : ℕ) : ℝ))
        (max (4 * ((2 * K * (M * K) : ℕ) : ℝ) / η_use)
          (max (16 / η_use) (4 * ((K : ℝ) + 4))))))
  have hBm_pos : 0 < B_m := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let n_budget : ℕ := Nat.ceil (max (4 * M_pos * B_m)
    (max (10 / α) (((2 * K * (M * K) : ℕ) : ℝ) / (10 * ε / ν)))) + 10
  let n0 : ℕ := max n1 (max n2 n_budget)
  refine ⟨n0, le_trans hn1 (le_max_left _ _), ?_⟩
  intro n hn V _ _ hVcard G hGloop hGexp hGdeg
  have hn1_le : n1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2_le : n2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnbud_le : n_budget ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 3 ≤ n := le_trans hn1 hn1_le
    exact_mod_cast (by omega : 0 < n)
  -- Step 1: Apply Lemma 3.3 and Lemma 3.5
  obtain ⟨L, m, P, G', hM'L, hLM, hPexc, hG'sub, hG'deg, hG'no_in, hG'reg⟩ :=
    hL33 n hn1_le hVcard G d (le_of_lt hd0) hd_le1
  have h2L : 2 ≤ L := le_trans hM'_ge2 hM'L
  have hL_pos : 0 < L := by omega
  have hRexp : IsRobustOutExpander (ν / 4) (3 * τ) (reducedHighGraph ε d P G') :=
    hL35_run n hn2_le hVcard L m P G' G hM'L hPexc hG'sub hG'deg hG'no_in hG'reg hGexp
  -- Lower bound on `m`
  have hLm_ge : (1 - ε) * (n : ℝ) ≤ (L : ℝ) * (m : ℝ) := by
    have h1 := equalPartition_card_eq P
    rw [hVcard] at h1
    have h1R : (L : ℝ) * (m : ℝ) + (P.exc.card : ℝ) = (n : ℝ) := by exact_mod_cast h1
    linarith
  have hm_ge_Bm : B_m ≤ (m : ℝ) := by
    have hnb : 4 * M_pos * B_m ≤ (n : ℝ) := by
      have h1 : 4 * M_pos * B_m ≤ (Nat.ceil (max (4 * M_pos * B_m)
          (max (10 / α) (((2 * K * (M * K) : ℕ) : ℝ) / (10 * ε / ν)))) : ℝ) :=
        le_trans (le_max_left _ _) (Nat.le_ceil _)
      have h2 : (Nat.ceil (max (4 * M_pos * B_m)
          (max (10 / α) (((2 * K * (M * K) : ℕ) : ℝ) / (10 * ε / ν)))) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil _ ≤ n)
      linarith
    have hL_le_Mpos : (L : ℝ) ≤ M_pos := le_trans (by exact_mod_cast hLM) hM_le_Mpos
    have hhalf_n : (1 / 2 : ℝ) * (n : ℝ) ≤ (L : ℝ) * (m : ℝ) := by
      nlinarith only [hLm_ge, hε_le_half, hn_pos]
    have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    nlinarith only [hnb, hL_le_Mpos, hhalf_n, hL_posR, hBm_pos]
  have hm_ge_trim : m_trim ≤ m := by
    have h1 : (m_trim : ℝ) + 1 ≤ (m : ℝ) := le_trans (le_max_left _ _) hm_ge_Bm
    have h2 : (m_trim : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast h2
  have hm_pos : 0 < m := lt_of_lt_of_le (by omega : 0 < m_trim) hm_ge_trim
  -- Step 2: Minimum semidegree of `R`, then 1-factor `σ` and short left-shifted walks
  have hRdeg := reducedHighGraph_min_deg hVcard hα0 hd0 hd_α hε0 h100ε hm_pos hL_pos
    hGdeg hPexc hG'deg hG'no_in hG'reg
  obtain ⟨σ, hσR, hshift⟩ :=
    ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Red.Main.reduced_factor_and_shift
      α ν τ hα0 hα1 hν0 hντ h100τ L h2L (reducedHighGraph ε d P G')
      (reducedHighGraph_loopless ε d P G') hRexp hRdeg
  have hσ_ne : ∀ i : Fin L, σ i ≠ i := by
    intro i h
    have hmem := hσR i
    simp only [reducedHighGraph, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem.1 h.symm
  have hσ_reg : ∀ i : Fin L,
      IsEpsRegular ε G' (P.cl i) (P.cl (σ i)) ∧ d ≤ pairDensity G' (P.cl i) (P.cl (σ i)) := by
    intro i
    have hmem := hσR i
    simp only [reducedHighGraph, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem.2
  -- Step 3: Superregular trimming along `σ`
  obtain ⟨m', V', d_pair, hm'_lo, hm'_hi, hV'sub, hV'card, hdp_rng, hV'sup⟩ :=
    hTrim G' L m P σ hm_ge_trim hσ_ne hσ_reg
  have hV'disj : ∀ i j : Fin L, i ≠ j → Disjoint (V' i) (V' j) := fun i j hij =>
    Disjoint.mono (hV'sub i) (hV'sub j) (equalPartition_cl_disjoint P hij)
  have hm'_ge_half : (1 / 2 : ℝ) * (m : ℝ) ≤ (m' : ℝ) := by
    have h5ε : 5 * ε ≤ 1 / 2 := by linarith only [hε_le_d1000, hd_lt1]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith only [hm'_lo, h5ε, hm_nn]
  have hm'_ge_half_Bm : (1 / 2 : ℝ) * B_m ≤ (m' : ℝ) := by linarith
  -- Step 4: Build connectivity edge list from left-shifted walks starting at `i0 := ⟨0, hL_pos⟩`
  let i0 : Fin L := ⟨0, hL_pos⟩
  have hwalk_ex : ∀ b : Fin L, ∃ w : List (Fin L),
      w.Nodup ∧ w.head? = some i0 ∧ w.getLast? = some b ∧
      w.length ≤ K ∧ w.Chain' (fun u v => (σ u, v) ∈ reducedHighGraph ε d P G') := by
    intro b
    obtain ⟨w, h1, h2, h3, h4, _, h5⟩ := hshift ∅ (by simp; positivity) i0 b
      (Finset.not_mem_empty _) (Finset.not_mem_empty _)
    exact ⟨w, h1, h2, h3, h4, h5⟩
  let walk : Fin L → List (Fin L) := fun b => Classical.choose (hwalk_ex b)
  have hwalk_spec : ∀ b : Fin L,
      (walk b).Nodup ∧ (walk b).head? = some i0 ∧ (walk b).getLast? = some b ∧
      (walk b).length ≤ K ∧ (walk b).Chain' (fun u v => (σ u, v) ∈ reducedHighGraph ε d P G') :=
    fun b => Classical.choose_spec (hwalk_ex b)
  let edges : List (Fin L × Fin L) :=
    (List.finRange L).flatMap (fun b => consecutivePairs (walk b))
  have hedges_R : ∀ p ∈ edges, (σ p.1, p.2) ∈ reducedHighGraph ε d P G' := by
    intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨b, _, hpb⟩ := hp
    exact consecutivePairs_chain' (hwalk_spec b).2.2.2.2 p hpb
  have hedges_len : edges.length ≤ M * K := by
    have h1 : edges.length ≤ (List.finRange L).length * K := by
      rw [List.length_flatMap]
      calc
        ((List.finRange L).map (fun b => (consecutivePairs (walk b)).length)).sum
          ≤ ((List.finRange L).map (fun _ => K)).sum := by
            have hle : ∀ l : List (Fin L),
                (l.map (fun b => (consecutivePairs (walk b)).length)).sum ≤
                (l.map (fun _ => K)).sum := by
              intro l; induction l with
              | nil => simp
              | cons b bs ih =>
                simp only [List.map_cons, List.sum_cons]
                have hb : (consecutivePairs (walk b)).length ≤ K :=
                  le_trans (consecutivePairs_length_le (walk b)) (hwalk_spec b).2.2.2.1
                omega
            exact hle (List.finRange L)
        _ = (List.finRange L).length * K := by simp
    rw [List.length_finRange] at h1
    exact le_trans h1 (Nat.mul_le_mul_right K hLM)
  have hG'loop : IsLooplessDigraph G' := fun a ha => hGloop a (hG'sub ha)
  -- Step 5: Loop 1 (add connectivity arcs)
  have hroom_all :
      ε * (m : ℝ) + ((2 * K * edges.length + K + 4 : ℕ) : ℝ) ≤ (m' : ℝ) := by
    have h1 : 2 * K * edges.length + K + 4 ≤ 2 * K * (M * K) + K + 4 := by
      have := Nat.mul_le_mul_left (2 * K) hedges_len; omega
    have h1R : ((2 * K * edges.length + K + 4 : ℕ) : ℝ) ≤
        ((2 * K * (M * K) + K + 4 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2 : 10 * ((2 * K * (M * K) + K + 4 : ℕ) : ℝ) ≤ B_m :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hε_small : ε * (m : ℝ) ≤ (1 / 4) * (m : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith only [hε_le_d1000, hd_lt1, hm_nn]
    linarith only [h1R, h2, hε_small, hm'_ge_half, hm_ge_Bm]
  have hcap_all : ((2 * K * edges.length : ℕ) : ℝ) ≤ η_use * (m' : ℝ) := by
    have h1 : 2 * K * edges.length ≤ 2 * K * (M * K) := Nat.mul_le_mul_left (2 * K) hedges_len
    have h1R : ((2 * K * edges.length : ℕ) : ℝ) ≤ ((2 * K * (M * K) : ℕ) : ℝ) := by exact_mod_cast h1
    have h2 : 4 * ((2 * K * (M * K) : ℕ) : ℝ) / η_use ≤ B_m :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h3 : 4 * ((2 * K * (M * K) : ℕ) : ℝ) ≤ B_m * η_use := (div_le_iff₀ hη0).mp h2
    nlinarith only [h1R, h3, hm'_ge_half_Bm, hη0]
  obtain ⟨st0, hst0_done, hst0_used, hst0_cap, hst0_conn⟩ :=
    add_conn_edges hα0 hν0 hντ h100τ hε0 hε_lt_d hη0 h2L hm_pos hG'sub hG'loop
      hV'sub hV'card hV'disj hRexp hRdeg edges hedges_R hroom_all hcap_all
  -- Step 6: Loop 2 (absorb all exceptional vertices `Exc := Finset.univ \ Finset.univ.biUnion V'`)
  let Exc : Finset V := Finset.univ \ Finset.univ.biUnion V'
  have hExc_card : (Exc.card : ℝ) ≤ 6 * ε * (n : ℝ) := by
    have hbi_card : (Finset.univ.biUnion V').card = L * m' := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hV'disj i j hij)]
      simp [hV'card]
    have hExc_nat : Exc.card + L * m' = n := by
      have h1 : Exc.card + (Finset.univ.biUnion V').card = (Finset.univ : Finset V).card := by
        rw [Finset.card_sdiff (Finset.subset_univ _)]
        have hle : (Finset.univ.biUnion V').card ≤ (Finset.univ : Finset V).card :=
          Finset.card_le_card (Finset.subset_univ _)
        omega
      rw [hbi_card, Finset.card_univ, hVcard] at h1
      exact h1
    have hExc_R : (Exc.card : ℝ) + (L : ℝ) * (m' : ℝ) = (n : ℝ) := by exact_mod_cast hExc_nat
    have hLm'_lo : (1 - 5 * ε) * ((1 - ε) * (n : ℝ)) ≤ (L : ℝ) * (m' : ℝ) := by
      have h1 : (L : ℝ) * ((1 - 5 * ε) * (m : ℝ)) ≤ (L : ℝ) * (m' : ℝ) :=
        mul_le_mul_of_nonneg_left hm'_lo (Nat.cast_nonneg L)
      have h2 : (1 - 5 * ε) * ((1 - ε) * (n : ℝ)) ≤ (1 - 5 * ε) * ((L : ℝ) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hLm_ge (by linarith)
      linarith
    have hε2_pos : 0 ≤ 5 * ε ^ 2 * (n : ℝ) := by positivity
    linarith
  have hLm'_ge_halfn : (1 / 2 : ℝ) * (n : ℝ) ≤ (L : ℝ) * (m' : ℝ) := by
    have h1 : (L : ℝ) * ((1 - 5 * ε) * (m : ℝ)) ≤ (L : ℝ) * (m' : ℝ) :=
      mul_le_mul_of_nonneg_left hm'_lo (Nat.cast_nonneg L)
    have h2 : (1 - 5 * ε) * ((1 - ε) * (n : ℝ)) ≤ (1 - 5 * ε) * ((L : ℝ) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hLm_ge (by linarith only [hε_le_d1000, hd_lt1])
    have h3 : (1 / 2 : ℝ) ≤ (1 - 5 * ε) * (1 - ε) := by
      nlinarith only [hε0, hε_le_d1000, hd_lt1]
    nlinarith only [h1, h2, h3, hn_pos]
  have hLm'_le_n : (L : ℝ) * (m' : ℝ) ≤ (n : ℝ) := by
    have h1 := equalPartition_card_eq P
    rw [hVcard] at h1
    have h2 : L * m' ≤ L * m := Nat.mul_le_mul_left L hm'_hi
    have h3 : L * m' ≤ n := by omega
    exact_mod_cast h3
  let U_max : ℝ := (ν / 16) * (L : ℝ) * ((η_use / 2) * (m' : ℝ))
  have hU_bad : U_max ≤ (ν / 16) * (L : ℝ) * ((η_use / 2) * (m' : ℝ)) := le_rfl
  have hU_deg : (Exc.card : ℝ) + U_max + 1 + ((ν / 8) * (L : ℝ)) * (m' : ℝ) <
      α * (Fintype.card V : ℝ) := by
    rw [hVcard]
    have h1_le : (1 : ℝ) ≤ (α / 10) * (n : ℝ) := by
      have hn_ge : 10 / α ≤ (n : ℝ) := by
        have ha : 10 / α ≤ (Nat.ceil (max (4 * M_pos * B_m)
            (max (10 / α) (((2 * K * (M * K) : ℕ) : ℝ) / (10 * ε / ν)))) : ℝ) :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_ceil _)
        have hb : (Nat.ceil (max (4 * M_pos * B_m)
            (max (10 / α) (((2 * K * (M * K) : ℕ) : ℝ) / (10 * ε / ν)))) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil _ ≤ n)
        linarith
      have := (div_le_iff₀ hα0).mp hn_ge
      linarith
    have hU_le : U_max ≤ (ν / 128) * (n : ℝ) := by
      have : U_max = (ν / 32) * η_use * ((L : ℝ) * (m' : ℝ)) := by ring
      rw [this]
      have hLm'_nn : (0 : ℝ) ≤ (L : ℝ) * (m' : ℝ) := by positivity
      calc (ν / 32) * η_use * ((L : ℝ) * (m' : ℝ))
          ≤ (ν / 32) * (1 / 4) * ((L : ℝ) * (m' : ℝ)) := by
            have h1 : (ν / 32) * η_use ≤ (ν / 32) * (1 / 4) :=
              mul_le_mul_of_nonneg_left hη4 (by linarith only [hν0])
            exact mul_le_mul_of_nonneg_right h1 hLm'_nn
        _ = (ν / 128) * ((L : ℝ) * (m' : ℝ)) := by ring
        _ ≤ (ν / 128) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hLm'_le_n (by linarith only [hν0])
    have hνLm : ((ν / 8) * (L : ℝ)) * (m' : ℝ) ≤ (ν / 8) * (n : ℝ) := by
      nlinarith only [hν0, hLm'_le_n]
    have h6εn : 6 * ε * (n : ℝ) ≤ (α / 10) * (n : ℝ) := by
      have h6ε : 6 * ε ≤ α / 10 := by linarith only [hε_le_d1000, hd_α, hα0]
      exact mul_le_mul_of_nonneg_right h6ε (le_of_lt hn_pos)
    have hν_α : ν * (n : ℝ) ≤ (α / 100) * (n : ℝ) := by
      nlinarith only [hντ, h100τ, hn_pos]
    linarith only [hExc_card, h6εn, hU_le, h1_le, hνLm, hν_α, hα0, hn_pos]
  have hm'_room : ε * (m : ℝ) + ((K : ℝ) + 4) ≤ (1 - η_use) * (m' : ℝ) := by
    have hK4 : 4 * ((K : ℝ) + 4) ≤ B_m :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hεm : ε * (m : ℝ) ≤ (1 / 4) * (m' : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith only [hε_le_d1000, hd_lt1, hm'_ge_half, hm_nn]
    have hm'_nn : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
    nlinarith only [hK4, hεm, hm'_ge_half_Bm, hη4, hm'_nn]
  have hstep_cap : (4 : ℝ) ≤ (η_use / 2) * (m' : ℝ) := by
    have h1 : 16 / η_use ≤ B_m :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
    have h2 : 16 ≤ B_m * η_use := (div_le_iff₀ hη0).mp h1
    nlinarith only [h2, hm'_ge_half_Bm, hη0]
  have hU_budget : ((st0.usedOut ∪ st0.usedIn).card : ℝ) + ((2 * K * Exc.card : ℕ) : ℝ) ≤ U_max := by
    have hK_ub : (K : ℝ) ≤ 12 / ν := by
      have hceil : (Nat.ceil (8 / ν) : ℝ) < 8 / ν + 1 := Nat.ceil_lt_add_one (by positivity)
      have h4_le : (4 : ℝ) ≤ 4 / ν := by
        rw [le_div_iff₀ hν0]; linarith only [hν_le1]
      have hKR : (K : ℝ) = (Nat.ceil (8 / ν) : ℝ) + 3 := by
        dsimp [K]; push_cast; ring
      have h12 : 8 / ν + 4 / ν = 12 / ν := by ring
      linarith only [hceil, h4_le, hKR, h12]
    have hExc_term : ((2 * K * Exc.card : ℕ) : ℝ) ≤ 144 * (ε / ν) * (n : ℝ) := by
      have hcast : ((2 * K * Exc.card : ℕ) : ℝ) = 2 * (K : ℝ) * (Exc.card : ℝ) := by push_cast; ring
      rw [hcast]
      have h1 : 2 * (K : ℝ) * (Exc.card : ℝ) ≤ 2 * (12 / ν) * (6 * ε * (n : ℝ)) := by
        have h2K : 2 * (K : ℝ) ≤ 2 * (12 / ν) := by linarith only [hK_ub]
        have h2K_nn : 0 ≤ 2 * (12 / ν) := by positivity
        have hExc_nn : (0 : ℝ) ≤ (Exc.card : ℝ) := Nat.cast_nonneg _
        nlinarith only [h2K, h2K_nn, hExc_card, hExc_nn]
      have h2 : 2 * (12 / ν) * (6 * ε * (n : ℝ)) = 144 * (ε / ν) * (n : ℝ) := by ring
      linarith only [h1, h2]
    have hst0_term : ((st0.usedOut ∪ st0.usedIn).card : ℝ) ≤ 10 * (ε / ν) * (n : ℝ) := by
      have h1 : (st0.usedOut ∪ st0.usedIn).card ≤ 2 * K * (M * K) :=
        le_trans hst0_used (Nat.mul_le_mul_left (2 * K) hedges_len)
      have h1R : ((st0.usedOut ∪ st0.usedIn).card : ℝ) ≤ ((2 * K * (M * K) : ℕ) : ℝ) := by
        exact_mod_cast h1
      have hden_pos : 0 < 10 * ε / ν := by positivity
      have hn_ge : ((2 * K * (M * K) : ℕ) : ℝ) / (10 * ε / ν) ≤ (n : ℝ) := by
        have ha : ((2 * K * (M * K) : ℕ) : ℝ) / (10 * ε / ν) ≤
            (Nat.ceil (max (4 * M_pos * B_m)
              (max (10 / α) (((2 * K * (M * K) : ℕ) : ℝ) / (10 * ε / ν)))) : ℝ) :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_ceil _)
        have hb : (Nat.ceil (max (4 * M_pos * B_m)
            (max (10 / α) (((2 * K * (M * K) : ℕ) : ℝ) / (10 * ε / ν)))) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil _ ≤ n)
        linarith only [ha, hb]
      have h2 := (div_le_iff₀ hden_pos).mp hn_ge
      have h3 : (n : ℝ) * (10 * ε / ν) = 10 * (ε / ν) * (n : ℝ) := by ring
      linarith only [h1R, h2, h3]
    have hU_lo : 312 * (ε / ν) * (n : ℝ) ≤ U_max := by
      have hU_eq : U_max = (625 : ℝ) * (ε / ν) * ((L : ℝ) * (m' : ℝ)) := by
        dsimp [U_max, η_use]
        field_simp [ne_of_gt hν0]
        ring
      rw [hU_eq]
      have hεv_nn : 0 ≤ ε / ν := by positivity
      nlinarith only [hLm'_ge_halfn, hεv_nn, hn_pos]
    have hεv_nn : 0 ≤ (ε / ν) * (n : ℝ) := by positivity
    linarith only [hst0_term, hExc_term, hU_lo, hεv_nn]
  have hGdeg' : ∀ v : V, α * (Fintype.card V : ℝ) ≤ (dOut G v : ℝ) ∧
      α * (Fintype.card V : ℝ) ≤ (dIn G v : ℝ) := by
    rw [hVcard]; exact hGdeg
  obtain ⟨st, hF_0_st, hO_0_st, hI_0_st, hst_done_eq, hst_cap⟩ :=
    absorb_exc_set hα0 hν0 hντ h100τ hε0 hε_lt_d hη0 hη4 h2L hm_pos hG'sub hG'loop hGdeg'
      hV'sub hV'card hV'disj hRexp hRdeg U_max hU_bad hU_deg
      (by dsimp [K] at hm'_room; push_cast at hm'_room ⊢; linarith only [hm'_room]) hstep_cap Exc st0
      (by rw [hst0_done]; simp [Exc]) hU_budget hst0_cap
  have hst_done : st.doneExc = Exc := by rw [hst_done_eq, hst0_done, Finset.empty_union]
  -- Step 7: Define balanced residual pairs `(A i, B i)` and apply Hall matching
  let A : Fin L → Finset V := fun i => V' i \ st.usedOut
  let B : Fin L → Finset V := fun i => V' (σ i) \ st.usedIn
  have hA_sub : ∀ i : Fin L, A i ⊆ V' i := fun i => Finset.sdiff_subset
  have hB_sub : ∀ i : Fin L, B i ⊆ V' (σ i) := fun i => Finset.sdiff_subset
  have hA_disj : ∀ i j : Fin L, i ≠ j → Disjoint (A i) (A j) := fun i j hij =>
    Disjoint.mono (hA_sub i) (hA_sub j) (hV'disj i j hij)
  have hB_disj : ∀ i j : Fin L, i ≠ j → Disjoint (B i) (B j) := fun i j hij =>
    Disjoint.mono (hB_sub i) (hB_sub j) (hV'disj (σ i) (σ j) (fun h => hij (σ.injective h)))
  have hAB_disj : ∀ i : Fin L, Disjoint (A i) (B i) := fun i =>
    Disjoint.mono (hA_sub i) (hB_sub i) (hV'disj i (σ i) (hσ_ne i).symm)
  have hA_del : ∀ i : Fin L, ((V' i \ A i).card : ℝ) ≤ η_use * (m' : ℝ) := by
    intro i
    have hsub : V' i \ A i ⊆ V' i ∩ (st.usedOut ∪ st.usedIn) := by
      intro v hv
      simp only [A, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at hv ⊢
      refine ⟨hv.1, Or.inl ?_⟩
      by_contra hnot; exact hv.2 ⟨hv.1, hnot⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hst_cap i)
  have hB_del : ∀ i : Fin L, ((V' (σ i) \ B i).card : ℝ) ≤ η_use * (m' : ℝ) := by
    intro i
    have hsub : V' (σ i) \ B i ⊆ V' (σ i) ∩ (st.usedOut ∪ st.usedIn) := by
      intro v hv
      simp only [B, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at hv ⊢
      refine ⟨hv.1, Or.inr ?_⟩
      by_contra hnot; exact hv.2 ⟨hv.1, hnot⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hst_cap (σ i))
  have hAB_card : ∀ i : Fin L, m0 ≤ (A i).card ∧ (A i).card = (B i).card := by
    intro i
    have h1 := card_sdiff_eq_sub_inter (V' i) st.usedOut
    have h2 := card_sdiff_eq_sub_inter (V' (σ i)) st.usedIn
    rw [hV'card i] at h1
    rw [hV'card (σ i)] at h2
    have hbal := st.hbal i
    have heq : (A i).card = (B i).card := by dsimp only [A, B]; omega
    have hge : m0 ≤ (A i).card := by
      have hsub_eq : (V' i).card = (A i).card + (V' i \ A i).card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (hA_sub i)]
      have hR : (m' : ℝ) = ((A i).card : ℝ) + ((V' i \ A i).card : ℝ) := by
        rw [← hV'card i]; exact_mod_cast hsub_eq
      have hdel := hA_del i
      have hm0_le : 4 * (m0 : ℝ) ≤ B_m := le_trans (le_max_left _ _) (le_max_right _ _)
      have hm0_nn : (0 : ℝ) ≤ (m0 : ℝ) := Nat.cast_nonneg m0
      have hm'_nn : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
      have hA_R : (m0 : ℝ) ≤ ((A i).card : ℝ) := by
        nlinarith only [hR, hdel, hm0_le, hm0_nn, hm'_ge_half_Bm, hη4, hm'_nn]
      exact_mod_cast hA_R
    exact ⟨hge, heq⟩
  have hAB_sup_all : ∀ i : Fin L,
      IsSuperregular ε_out (d_pair i) G' (A i) (B i) ∧
      IsEpsRegular (20 * ε) G' (A i) (B i) ∧
      d_pair i / 2 ≤ pairDensity G' (A i) (B i) ∧
      (∀ a ∈ A i, (d_pair i / 4) * ((B i).card : ℝ) ≤ (pairArcCard G' {a} (B i) : ℝ)) ∧
      (∀ b ∈ B i, (d_pair i / 4) * ((A i).card : ℝ) ≤ (pairArcCard G' (A i) {b} : ℝ)) := by
    intro i
    exact superreg_subset_inherit hε0 hη0 hη4 hd0 (hdp_rng i).1 (hdp_rng i).2
      h20ε_d8 h4η_d8 h20ε_4η_out (hV'card i) (hV'card (σ i))
      (hA_sub i) (hB_sub i) (hA_del i) (hB_del i) (hV'sup i)
  have hHall_ex : ∀ i : Fin L, ∃ M : Finset (V × V),
      M ⊆ G' ∧ (∀ p ∈ M, p.1 ∈ A i ∧ p.2 ∈ B i) ∧ IsPerfectMatchingBetween M (A i) (B i) := by
    intro i
    obtain ⟨_, hreg20, hdens, hdegA, hdegB⟩ := hAB_sup_all i
    have hdp0 : 0 < d_pair i := lt_of_lt_of_le hd0 (hdp_rng i).1
    have h8_20ε : 8 * (20 * ε) ≤ d_pair i := le_trans (by linarith) (hdp_rng i).1
    exact ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Hall.Main.regular_hall_matching
      (20 * ε) (d_pair i) G' (A i) (B i) (by positivity) hdp0 h8_20ε
      (hAB_disj i) (hAB_card i).2 hreg20 hdens hdegA hdegB
  let M : Fin L → Finset (V × V) := fun i => Classical.choose (hHall_ex i)
  have hM_spec : ∀ i : Fin L,
      M i ⊆ G' ∧ (∀ p ∈ M i, p.1 ∈ A i ∧ p.2 ∈ B i) ∧ IsPerfectMatchingBetween (M i) (A i) (B i) :=
    fun i => Classical.choose_spec (hHall_ex i)
  -- Step 8: Form the spanning 1-factor `F := st.F ∪ ⋃ i, M i`
  let F_match : Finset (V × V) := Finset.univ.biUnion M
  let F : Finset (V × V) := st.F ∪ F_match
  have hF_sub_G : F ⊆ G := by
    refine Finset.union_subset st.hFsub ?_
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨i, _, hpi⟩ := hp
    exact hG'sub ((hM_spec i).1 hpi)
  have hF_disj_match : Disjoint st.F F_match := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_biUnion] at hp2
    obtain ⟨i, _, hpi⟩ := hp2
    have hp1A : p.1 ∈ A i := ((hM_spec i).2.1 p hpi).1
    have hd0 : dOut st.F p.1 = 0 := by
      rw [st.hdOut p.1, hst_done]
      have h1 : p.1 ∉ Exc := fun h => (Finset.mem_sdiff.mp h).2
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA_sub i hp1A⟩)
      have h2 : p.1 ∉ st.usedOut := (Finset.mem_sdiff.mp hp1A).2
      simp [h1, h2]
    exact not_mem_of_dOut_eq_zero st.F p.1 p.2 hd0 hp1
  have hM_pw_disj : ∀ i j : Fin L, i ≠ j → Disjoint (M i) (M j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    exact Finset.disjoint_left.mp (hA_disj i j hij) ((hM_spec i).2.1 p hpi).1 ((hM_spec j).2.1 p hpj).1
  have hF_loop : IsLooplessDigraph F := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact st.hFloop p hp1
    · rw [Finset.mem_biUnion] at hp2
      obtain ⟨i, _, hpi⟩ := hp2
      exact hG'loop p ((hM_spec i).1 hpi)
  have hdOut_M : ∀ i : Fin L, ∀ v : V, dOut (M i) v = if v ∈ A i then 1 else 0 := by
    intro i v
    by_cases hv : v ∈ A i
    · simp only [hv, ↓reduceIte]
      obtain ⟨b, ⟨hbB, hvb⟩, huniq⟩ := (hM_spec i).2.2.1 v hv
      have hfilt : (M i).filter (fun a => a.1 = v) = {(v, b)} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hpM, hp1⟩
          have hp2B : p.2 ∈ B i := ((hM_spec i).2.1 p hpM).2
          have hpb : p.2 = b := huniq p.2 ⟨hp2B, hp1 ▸ hpM⟩
          exact Prod.ext hp1 hpb
        · rintro rfl; exact ⟨hvb, rfl⟩
      unfold dOut; rw [hfilt, Finset.card_singleton]
    · simp only [hv, ↓reduceIte]
      unfold dOut; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hpM hp1
      exact hv (hp1 ▸ ((hM_spec i).2.1 p hpM).1)
  have hdIn_M : ∀ i : Fin L, ∀ v : V, dIn (M i) v = if v ∈ B i then 1 else 0 := by
    intro i v
    by_cases hv : v ∈ B i
    · simp only [hv, ↓reduceIte]
      obtain ⟨a, ⟨haA, hav⟩, huniq⟩ := (hM_spec i).2.2.2 v hv
      have hfilt : (M i).filter (fun p => p.2 = v) = {(a, v)} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hpM, hp2⟩
          have hp1A : p.1 ∈ A i := ((hM_spec i).2.1 p hpM).1
          have hpa : p.1 = a := huniq p.1 ⟨hp1A, hp2 ▸ hpM⟩
          exact Prod.ext hpa hp2
        · rintro rfl; exact ⟨hav, rfl⟩
      unfold dIn; rw [hfilt, Finset.card_singleton]
    · simp only [hv, ↓reduceIte]
      unfold dIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hpM hp2
      exact hv (hp2 ▸ ((hM_spec i).2.1 p hpM).2)
  have hF_onefac : IsOneFactor F := by
    refine ⟨?_, hF_loop⟩
    intro v
    have hdOut_union : dOut F v = dOut st.F v + ∑ i : Fin L, dOut (M i) v := by
      unfold dOut
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hF_disj_match)]
      congr 1
      have h1 : F_match.filter (fun a => a.1 = v) =
          Finset.univ.biUnion (fun i => (M i).filter (fun a => a.1 = v)) := by
        ext a; simp [F_match]
      rw [h1, Finset.card_biUnion]
      intro i _ j _ hij
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hM_pw_disj i j hij)
    have hdIn_union : dIn F v = dIn st.F v + ∑ i : Fin L, dIn (M i) v := by
      unfold dIn
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hF_disj_match)]
      congr 1
      have h1 : F_match.filter (fun a => a.2 = v) =
          Finset.univ.biUnion (fun i => (M i).filter (fun a => a.2 = v)) := by
        ext a; simp [F_match]
      rw [h1, Finset.card_biUnion]
      intro i _ j _ hij
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hM_pw_disj i j hij)
    constructor
    · rw [hdOut_union, st.hdOut v, hst_done]
      by_cases hvCore : v ∈ Finset.univ.biUnion V'
      · obtain ⟨i0, _, hvi0⟩ := Finset.mem_biUnion.mp hvCore
        have hvNotExc : v ∉ Exc := fun h => (Finset.mem_sdiff.mp h).2 hvCore
        by_cases hvOut : v ∈ st.usedOut
        · have hvNotA : ∀ i : Fin L, v ∉ A i := fun i h => (Finset.mem_sdiff.mp h).2 hvOut
          simp [hvNotExc, hvOut, hdOut_M, hvNotA]
        · have hvA0 : v ∈ A i0 := Finset.mem_sdiff.mpr ⟨hvi0, hvOut⟩
          have hvNotOther : ∀ i : Fin L, i ≠ i0 → v ∉ A i := fun i hne h =>
            Finset.disjoint_left.mp (hA_disj i i0 hne) h hvA0
          have hsum : ∑ i : Fin L, dOut (M i) v = 1 := by
            rw [Finset.sum_eq_single i0]
            · simp [hdOut_M, hvA0]
            · intro i _ hne; simp [hdOut_M, hvNotOther i hne]
            · intro h; exact (h (Finset.mem_univ i0)).elim
          simp [hvNotExc, hvOut, hsum]
      · have hvExc : v ∈ Exc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvCore⟩
        have hvNotA : ∀ i : Fin L, v ∉ A i := fun i h =>
          hvCore (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA_sub i h⟩)
        simp [hvExc, hdOut_M, hvNotA]
    · rw [hdIn_union, st.hdIn v, hst_done]
      by_cases hvCore : v ∈ Finset.univ.biUnion V'
      · obtain ⟨j0, _, hvj0⟩ := Finset.mem_biUnion.mp hvCore
        let i0 := σ.symm j0
        have hvi0 : v ∈ V' (σ i0) := by simpa [i0] using hvj0
        have hvNotExc : v ∉ Exc := fun h => (Finset.mem_sdiff.mp h).2 hvCore
        by_cases hvIn : v ∈ st.usedIn
        · have hvNotB : ∀ i : Fin L, v ∉ B i := fun i h => (Finset.mem_sdiff.mp h).2 hvIn
          simp [hvNotExc, hvIn, hdIn_M, hvNotB]
        · have hvB0 : v ∈ B i0 := Finset.mem_sdiff.mpr ⟨hvi0, hvIn⟩
          have hvNotOther : ∀ i : Fin L, i ≠ i0 → v ∉ B i := fun i hne h =>
            Finset.disjoint_left.mp (hB_disj i i0 hne) h hvB0
          have hsum : ∑ i : Fin L, dIn (M i) v = 1 := by
            rw [Finset.sum_eq_single i0]
            · simp [hdIn_M, hvB0]
            · intro i _ hne; simp [hdIn_M, hvNotOther i hne]
            · intro h; exact (h (Finset.mem_univ i0)).elim
          simp [hvNotExc, hvIn, hsum]
      · have hvExc : v ∈ Exc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvCore⟩
        have hvNotB : ∀ i : Fin L, v ∉ B i := fun i h =>
          hvCore (Finset.mem_biUnion.mpr ⟨σ i, Finset.mem_univ (σ i), hB_sub i h⟩)
        simp [hvExc, hdIn_M, hvNotB]
  have hF_pm : ∀ i : Fin L, IsPerfectMatchingBetween F (A i) (B i) := by
    intro i
    have hmem_iff : ∀ a ∈ A i, ∀ b ∈ B i, (a, b) ∈ F ↔ (a, b) ∈ M i := by
      intro a ha b hb
      constructor
      · intro hF
        rcases Finset.mem_union.mp hF with hstF | hmatch
        · exfalso
          have hd0 : dOut st.F a = 0 := by
            rw [st.hdOut a, hst_done]
            have h1 : a ∉ Exc := fun h => (Finset.mem_sdiff.mp h).2
              (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA_sub i ha⟩)
            have h2 : a ∉ st.usedOut := (Finset.mem_sdiff.mp ha).2
            simp [h1, h2]
          exact not_mem_of_dOut_eq_zero st.F a b hd0 hstF
        · rw [Finset.mem_biUnion] at hmatch
          obtain ⟨j, _, hj⟩ := hmatch
          have hja : a ∈ A j := ((hM_spec j).2.1 (a, b) hj).1
          by_cases hji : j = i
          · subst hji; exact hj
          · exact (Finset.disjoint_left.mp (hA_disj j i hji) hja ha).elim
      · intro hMi
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hMi⟩)
    constructor
    · intro a ha
      obtain ⟨b, ⟨hb, hab⟩, huniq⟩ := (hM_spec i).2.2.1 a ha
      exact ⟨b, ⟨hb, (hmem_iff a ha b hb).mpr hab⟩, fun b' ⟨hb', hab'⟩ =>
        huniq b' ⟨hb', (hmem_iff a ha b' hb').mp hab'⟩⟩
    · intro b hb
      obtain ⟨a, ⟨ha, hab⟩, huniq⟩ := (hM_spec i).2.2.2 b hb
      exact ⟨a, ⟨ha, (hmem_iff a ha b hb).mpr hab⟩, fun a' ⟨ha', hab'⟩ =>
        huniq a' ⟨ha', (hmem_iff a' ha' b hb).mp hab'⟩⟩
  -- Step 9: Verify connectivity of `F` across `(A i, B i)`
  have hF_conn : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
      (∀ u v : V, (u, v) ∈ F → (u ∈ U ↔ v ∈ U)) →
      ∃ i : Fin L, (A i ∩ U).Nonempty ∧ (A i \ U).Nonempty := by
    intro U hUne hUuniv hUinv
    by_contra hno
    push_neg at hno
    let Q : Fin L → Prop := fun i => ∀ a ∈ A i, a ∈ U
    have hA_iff : ∀ i : Fin L, ∀ a ∈ A i, a ∈ U ↔ Q i := by
      intro i a ha
      constructor
      · intro haU a' ha'
        by_contra ha'U
        exact hno i ⟨a, Finset.mem_inter.mpr ⟨ha, haU⟩⟩ ⟨a', Finset.mem_sdiff.mpr ⟨ha', ha'U⟩⟩
      · intro hQi; exact hQi a ha
    have hB_iff : ∀ i : Fin L, ∀ b ∈ B i, b ∈ U ↔ Q i := by
      intro i b hb
      obtain ⟨a, ⟨ha, hab⟩, _⟩ := (hF_pm i).2 b hb
      exact (hUinv a b hab).symm.trans (hA_iff i a ha)
    have hQ_step : ∀ p ∈ edges, Q p.1 ↔ Q p.2 := by
      intro p hp
      obtain ⟨x, hxV, y, hyV, hxO, hyI, hxyF⟩ := hst0_conn p hp
      have hxO' : x ∈ st.usedOut := hO_0_st hxO
      have hyI' : y ∈ st.usedIn := hI_0_st hyI
      have hxyF' : (x, y) ∈ F := Finset.mem_union_left _ (hF_0_st hxyF)
      have hxB : x ∈ B p.1 :=
        Finset.mem_sdiff.mpr ⟨hxV, Finset.disjoint_left.mp st.hdisjUsed hxO'⟩
      have hyA : y ∈ A p.2 :=
        Finset.mem_sdiff.mpr ⟨hyV, Finset.disjoint_right.mp st.hdisjUsed hyI'⟩
      exact (hB_iff p.1 x hxB).symm.trans ((hUinv x y hxyF').trans (hA_iff p.2 y hyA))
    have hQ_all : ∀ b : Fin L, Q i0 ↔ Q b := by
      intro b
      refine prop_iff_of_consecutivePairs Q (hwalk_spec b).2.1 (hwalk_spec b).2.2.1 ?_
      intro p hp
      exact hQ_step p (List.mem_flatMap.mpr ⟨b, List.mem_finRange b, hp⟩)
    have hreach_iff : ∀ u v : V,
        Relation.ReflTransGen (fun x y => (x, y) ∈ st.F) u v → (u ∈ U ↔ v ∈ U) := by
      intro u v hrt
      induction hrt with
      | refl => rfl
      | tail _ hstep ih => exact ih.trans (hUinv _ _ (Finset.mem_union_left _ hstep))
    have hall_U : ∀ v : V, v ∈ U ↔ Q i0 := by
      intro v
      by_cases hv : v ∈ st.doneExc ∨ v ∈ st.usedOut
      · obtain ⟨t, htI, hrt⟩ := st.hreach v hv
        have htCore : t ∈ Finset.univ.biUnion V' := st.hInSub htI
        obtain ⟨j, _, htj⟩ := Finset.mem_biUnion.mp htCore
        have htA : t ∈ A j :=
          Finset.mem_sdiff.mpr ⟨htj, Finset.disjoint_right.mp st.hdisjUsed htI⟩
        exact (hreach_iff v t hrt).trans ((hA_iff j t htA).trans (hQ_all j).symm)
      · push_neg at hv
        have hvCore : v ∈ Finset.univ.biUnion V' := by
          by_contra hnot
          exact hv.1 (hst_done ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
        obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hvCore
        have hvA : v ∈ A j := Finset.mem_sdiff.mpr ⟨hvj, hv.2⟩
        exact (hA_iff j v hvA).trans (hQ_all j).symm
    by_cases hQi0 : Q i0
    · apply hUuniv
      ext v; simp [hall_U v, hQi0]
    · obtain ⟨v, hv⟩ := hUne
      exact hQi0 ((hall_U v).mp hv)
  -- Step 10: Apply `SuperregMergeStatement` to obtain a directed Hamilton cycle
  have hV3 : 3 ≤ Fintype.card V := by
    rw [hVcard]; exact le_trans hn1 hn1_le
  exact hMrg hV3 G G' F hGloop hG'sub hF_sub_G hF_onefac L A B d_pair
    hA_disj hB_disj hAB_disj hAB_card hdp_rng
    (fun i => (hAB_sup_all i).1) hF_pm hF_conn

end MainProof

/-- Proof of `MergeKit` (`Lemma45Statement ∧ Theorem46Statement`). -/
theorem merge_kit : MergeKit :=
  ⟨ErdosFaberLovasz.Impl.Thm39MergeL45.Main.lemma45, theorem46_proof⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Merge
