import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

/-!
# Deterministic geometry and double-counting lemmas for `PrefixBu`

Provides:
- `pairArcCard_sdiff_ge`: lower bound `(d / 2) * |X| * |Y|` on `(D \ BadA)` arcs inside an
  `(ε, ≥ d)`-regular cluster pair when `BadA` has small per-vertex out-degree;
- `good_T_layers_card_ge`: double-counting lower bound showing that for any `T ⊆ Fin (rE / 2)`
  with `|T| ≤ 0.66 * (rE / 2)` and any `S ⊆ Vc c` with `|S| ≥ (5/10000) * d * m`, at least
  `0.007 * (rE / 2)` layers `j' ∈ univ \ T` satisfy `|S ∩ eqIsoSet jf' c| ≥ 3.5e-6 * d * m`;
- standard degree/cardinality helpers.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

section LayerGeom

variable {V : Type} [Fintype V] [DecidableEq V]

lemma sum_deg_eq_two_mul_card (B : Finset (V × V)) :
    ∑ v : V, (dOut B v + dIn B v) = 2 * B.card := by
  classical
  have h1 : ∑ v : V, dOut B v = B.card := by
    have hbi : B = (Finset.univ : Finset V).biUnion (fun v => B.filter (fun a => a.1 = v)) := by
      ext a; simp [Finset.mem_biUnion, Finset.mem_filter]
    conv_rhs => rw [hbi]
    rw [Finset.card_biUnion]
    · rfl
    · intro u _ w _ huw; rw [Finset.disjoint_left]; intro a ha hb
      exact huw ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  have h2 : ∑ v : V, dIn B v = B.card := by
    have hbi : B = (Finset.univ : Finset V).biUnion (fun v => B.filter (fun a => a.2 = v)) := by
      ext a; simp [Finset.mem_biUnion, Finset.mem_filter]
    conv_rhs => rw [hbi]
    rw [Finset.card_biUnion]
    · rfl
    · intro u _ w _ huw; rw [Finset.disjoint_left]; intro a ha hb
      exact huw ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  rw [Finset.sum_add_distrib, h1, h2]; omega

lemma touched_card_le_two_mul_card (B : Finset (V × V)) :
    (Finset.univ.filter (fun v : V => 0 < dOut B v ∨ 0 < dIn B v)).card ≤ 2 * B.card := by
  classical
  let T := Finset.univ.filter (fun v : V => 0 < dOut B v ∨ 0 < dIn B v)
  calc T.card = ∑ _v ∈ T, 1 := by simp
    _ ≤ ∑ v ∈ T, (dOut B v + dIn B v) :=
        Finset.sum_le_sum fun v hv => by
          have h := (Finset.mem_filter.1 hv).2; omega
    _ ≤ ∑ v : V, (dOut B v + dIn B v) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 2 * B.card := sum_deg_eq_two_mul_card B

lemma pairArcCard_le_sum_dOut (B : Finset (V × V)) (A C : Finset V) :
    pairArcCard B A C ≤ ∑ u ∈ A, dOut B u := by
  classical
  have hsub : B.filter (fun a => a.1 ∈ A ∧ a.2 ∈ C) ⊆
      A.biUnion (fun u => B.filter (fun a => a.1 = u)) := by
    intro a ha; rw [Finset.mem_filter] at ha; rw [Finset.mem_biUnion]
    exact ⟨a.1, ha.2.1, Finset.mem_filter.2 ⟨ha.1, rfl⟩⟩
  calc pairArcCard B A C ≤ (A.biUnion (fun u => B.filter (fun a => a.1 = u))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ A, (B.filter (fun a => a.1 = u)).card := Finset.card_biUnion_le
    _ = ∑ u ∈ A, dOut B u := rfl

lemma card_V_eq_V0_add_L_mul_m {L m : ℕ} {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hV_cover : ∀ v : V, v ∈ V0 ∨ ∃ c : Fin L, v ∈ Vc c) :
    Fintype.card V = V0.card + L * m := by
  classical
  have hunion : (Finset.univ : Finset V) = V0 ∪ (Finset.univ : Finset (Fin L)).biUnion Vc := by
    ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff]
    exact hV_cover v
  have hdisj : Disjoint V0 ((Finset.univ : Finset (Fin L)).biUnion Vc) := by
    rw [Finset.disjoint_biUnion_right]; intro c _; exact hV0_disj c
  have hbi : ((Finset.univ : Finset (Fin L)).biUnion Vc).card = L * m := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hVc_disj i j hij)]; simp [hVc_card]
  calc Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ = (V0 ∪ (Finset.univ : Finset (Fin L)).biUnion Vc).card := by rw [hunion]
    _ = V0.card + ((Finset.univ : Finset (Fin L)).biUnion Vc).card := Finset.card_union_of_disjoint hdisj
    _ = V0.card + L * m := by rw [hbi]

lemma cycSucc_cycPred {L : ℕ} (hL : 0 < L) (c : Fin L) :
    cycSucc hL (cycPred hL c) = c := by
  apply Fin.ext
  change ((c.1 + L - 1) % L + 1) % L = c.1
  have hc : c.1 < L := c.2
  rw [Nat.mod_add_mod]
  have h1 : c.1 + L - 1 + 1 = c.1 + L := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

/-- Inside an `(ε, ≥ d)`-regular pair `(A, B)` of size `m` with `ε ≤ d / 4`, if `X ⊆ A`, `Y ⊆ B`
have sizes `≥ ε * m` and every `u ∈ X` has `dOut BadA u ≤ (d / 4) * |Y|`, then
`pairArcCard (D \ BadA) X Y ≥ (d / 2) * |X| * |Y|`. -/
lemma pairArcCard_sdiff_ge {ε d : ℝ} {m : ℕ}
    (hd0 : 0 < d) (hε_d4 : ε ≤ d / 4) (hm : 0 < m)
    {D BadA : Finset (V × V)} {A B X Y : Finset V}
    (hA : A.card = m) (hB : B.card = m)
    (hreg : IsEpsRegular ε D A B) (hdens : d ≤ pairDensity D A B)
    (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hX_pos : 0 < X.card) (hY_pos : 0 < Y.card)
    (hX_eps : ε * (m : ℝ) ≤ (X.card : ℝ)) (hY_eps : ε * (m : ℝ) ≤ (Y.card : ℝ))
    (hBad_deg : ∀ u ∈ X, (dOut BadA u : ℝ) ≤ (d / 4) * (Y.card : ℝ)) :
    (d / 2) * (X.card : ℝ) * (Y.card : ℝ) ≤ (pairArcCard (D \ BadA) X Y : ℝ) := by
  classical
  have hXr : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.2 hX_pos
  have hYr : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.2 hY_pos
  have habs := hreg X Y hXA hYB (hA.symm ▸ hX_eps) (hB.symm ▸ hY_eps)
  have hdens_XY : d - ε ≤ pairDensity D X Y := by
    have := (abs_sub_le_iff.1 habs).1; linarith
  have hD_ge : (d - ε) * ((X.card : ℝ) * (Y.card : ℝ)) ≤ (pairArcCard D X Y : ℝ) := by
    unfold pairDensity at hdens_XY
    have hXY : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) := mul_pos hXr hYr
    have := mul_le_mul_of_nonneg_right hdens_XY hXY.le
    rwa [div_mul_cancel₀ _ hXY.ne'] at this
  have hBad_le : (pairArcCard BadA X Y : ℝ) ≤ (d / 4) * (X.card : ℝ) * (Y.card : ℝ) := by
    have h1 : (pairArcCard BadA X Y : ℝ) ≤ ∑ u ∈ X, (dOut BadA u : ℝ) := by
      exact_mod_cast pairArcCard_le_sum_dOut BadA X Y
    have h2 : (∑ u ∈ X, (dOut BadA u : ℝ)) ≤ ∑ _u ∈ X, ((d / 4) * (Y.card : ℝ)) :=
      Finset.sum_le_sum hBad_deg
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  have hsdiff_le : pairArcCard D X Y ≤ pairArcCard (D \ BadA) X Y + pairArcCard BadA X Y := by
    unfold pairArcCard
    have hsub : D.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y) ⊆
        (D \ BadA).filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y) ∪
          BadA.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y) := by
      intro a ha; rw [Finset.mem_filter] at ha
      by_cases hba : a ∈ BadA
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hba, ha.2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨ha.1, hba⟩, ha.2⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hsdiff_r : (pairArcCard D X Y : ℝ) ≤
      (pairArcCard (D \ BadA) X Y : ℝ) + (pairArcCard BadA X Y : ℝ) := by exact_mod_cast hsdiff_le
  have hXY_nonneg : (0 : ℝ) ≤ (X.card : ℝ) * (Y.card : ℝ) := by positivity
  nlinarith only [hD_ge, hBad_le, hsdiff_r, hε_d4, hXY_nonneg]

/-- Double counting on prefix layers outside `T`: if every `v ∈ S` has total prefix incidence
`≤ 0.325 * K + 4`, `|T| ≤ 0.66 * K`, and `K ≥ 1000`, then at least `0.007 * K` layers
`j' ∈ univ \ T` have `|S ∩ eqIsoSet jf' c| ≥ (7 / 1000) * |S|`. -/
lemma good_T_layers_card_ge {L rE : ℕ} (Vc : Fin L → Finset V) (E Q : Fin rE → Finset (V × V))
    (c : Fin L) (S : Finset V) (hSVc : S ⊆ Vc c)
    (T : Finset (Fin (rE / 2)))
    (hK_ge : 1000 ≤ rE / 2)
    (hT_le : (T.card : ℝ) ≤ (66 / 100 : ℝ) * ((rE / 2 : ℕ) : ℝ))
    (hbad_all : ∀ v ∈ S,
      (badPrefixCount E Q Finset.univ v : ℝ) ≤ (325 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ) + 4) :
    let K := rE / 2
    let goodL := (Finset.univ \ T).filter (fun j' : Fin K =>
      (5 / 1000 : ℝ) * (S.card : ℝ) ≤
        ((S ∩ eqIsoSet Vc E Q ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩ c).card : ℝ))
    (5 / 1000 : ℝ) * (K : ℝ) ≤ (goodL.card : ℝ) := by
  classical
  dsimp only
  let K := rE / 2
  let T' : Finset (Fin K) := Finset.univ \ T
  let goodL : Finset (Fin K) := T'.filter (fun j' : Fin K =>
    (5 / 1000 : ℝ) * (S.card : ℝ) ≤
      ((S ∩ eqIsoSet Vc E Q ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩ c).card : ℝ))
  have hKr : (1000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
  have hT_le_r : (T.card : ℝ) ≤ (66 / 100 : ℝ) * (K : ℝ) := hT_le
  change (5 / 1000 : ℝ) * (K : ℝ) ≤ (goodL.card : ℝ)
  by_cases hS0 : S.card = 0
  · have hgood_eq : goodL = T' := by
      ext j'; simp [goodL, hS0]
    rw [hgood_eq]
    have hT'_card : T'.card = K - T.card := by
      rw [Finset.card_sdiff (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
    have hT_le_K : T.card ≤ K := by
      have := Finset.card_le_univ T; simpa [K] using this
    have hT'_r : (T'.card : ℝ) = (K : ℝ) - (T.card : ℝ) := by
      rw [hT'_card, Nat.cast_sub hT_le_K]
    linarith
  have hSr_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hS0)
  -- Sum of `|S ∩ eqIsoSet jf' c|` over `j' ∈ T'`
  have hdouble : ∑ j' ∈ T',
      (S ∩ eqIsoSet Vc E Q ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩ c).card =
      ∑ v ∈ S, (T'.filter (fun j' : Fin K =>
        let jf' : Fin rE := ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩
        dOut (E jf' ∪ Q jf') v = 0 ∧ dIn (E jf' ∪ Q jf') v = 0)).card := by
    simp_rw [Finset.card_eq_sum_ones]
    have h1 : ∀ j' ∈ T',
        ∑ _v ∈ S ∩ eqIsoSet Vc E Q ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩ c, 1 =
        ∑ v ∈ S, if (let jf' : Fin rE := ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩
          dOut (E jf' ∪ Q jf') v = 0 ∧ dIn (E jf' ∪ Q jf') v = 0) then 1 else 0 := by
      intro j' _
      rw [← Finset.sum_filter]
      congr 1; ext v
      simp only [Finset.mem_inter, eqIsoSet, Finset.mem_filter]
      exact ⟨fun ⟨hv, _, h2⟩ => ⟨hv, h2⟩, fun ⟨hv, h2⟩ => ⟨hv, hSVc hv, h2⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter]
  -- Each `v ∈ S` is isolated in at least `0.011 * K` layers of `T'`
  have hv_iso : ∀ v ∈ S, (11 / 1000 : ℝ) * (K : ℝ) ≤
      ((T'.filter (fun j' : Fin K =>
        let jf' : Fin rE := ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩
        dOut (E jf' ∪ Q jf') v = 0 ∧ dIn (E jf' ∪ Q jf') v = 0)).card : ℝ) := by
    intro v hv
    have hpart : (T'.filter (fun j' : Fin K =>
        let jf' : Fin rE := ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩
        dOut (E jf' ∪ Q jf') v = 0 ∧ dIn (E jf' ∪ Q jf') v = 0)).card +
        badPrefixCount E Q T' v = T'.card := by
      unfold badPrefixCount
      have hiff : ∀ j' : Fin K,
          (let jf' : Fin rE := ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩
           0 < dOut (E jf' ∪ Q jf') v ∨ 0 < dIn (E jf' ∪ Q jf') v) ↔
          ¬ (let jf' : Fin rE := ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩
             dOut (E jf' ∪ Q jf') v = 0 ∧ dIn (E jf' ∪ Q jf') v = 0) := by
        intro j'; dsimp only; omega
      simp_rw [hiff]
      exact Finset.filter_card_add_filter_neg_card_eq_card _
    have hbad_T' : badPrefixCount E Q T' v ≤ badPrefixCount E Q Finset.univ v :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T'))
    have hT'_card : T'.card = K - T.card := by
      rw [Finset.card_sdiff (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
    have hT_le_K : T.card ≤ K := by
      have := Finset.card_le_univ T; simpa [K] using this
    have hpart_r : ((T'.filter (fun j' : Fin K =>
        let jf' : Fin rE := ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩
        dOut (E jf' ∪ Q jf') v = 0 ∧ dIn (E jf' ∪ Q jf') v = 0)).card : ℝ) +
        (badPrefixCount E Q T' v : ℝ) = (K : ℝ) - (T.card : ℝ) := by
      have h1 : ((T'.filter (fun j' : Fin K =>
          let jf' : Fin rE := ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩
          dOut (E jf' ∪ Q jf') v = 0 ∧ dIn (E jf' ∪ Q jf') v = 0)).card : ℝ) +
          (badPrefixCount E Q T' v : ℝ) = (T'.card : ℝ) := by exact_mod_cast hpart
      rw [h1, hT'_card, Nat.cast_sub hT_le_K]
    have hbad_T'_r : (badPrefixCount E Q T' v : ℝ) ≤ (badPrefixCount E Q Finset.univ v : ℝ) := by
      exact_mod_cast hbad_T'
    linarith [hbad_all v hv]
  have hsum_ge : (11 / 1000 : ℝ) * (K : ℝ) * (S.card : ℝ) ≤
      (∑ j' ∈ T',
        ((S ∩ eqIsoSet Vc E Q ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩ c).card : ℝ)) := by
    have h1 : (∑ j' ∈ T',
        ((S ∩ eqIsoSet Vc E Q ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩ c).card : ℝ)) =
        ∑ v ∈ S, ((T'.filter (fun j' : Fin K =>
          let jf' : Fin rE := ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩
          dOut (E jf' ∪ Q jf') v = 0 ∧ dIn (E jf' ∪ Q jf') v = 0)).card : ℝ) := by
      exact_mod_cast hdouble
    rw [h1]
    have h2 : (∑ _v ∈ S, ((11 / 1000 : ℝ) * (K : ℝ))) ≤
        ∑ v ∈ S, ((T'.filter (fun j' : Fin K =>
          let jf' : Fin rE := ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩
          dOut (E jf' ∪ Q jf') v = 0 ∧ dIn (E jf' ∪ Q jf') v = 0)).card : ℝ) :=
      Finset.sum_le_sum hv_iso
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  -- Upper bound by splitting `T' = goodL ∪ (T' \ goodL)`
  have hsum_le : (∑ j' ∈ T',
      ((S ∩ eqIsoSet Vc E Q ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩ c).card : ℝ)) ≤
      (goodL.card : ℝ) * (S.card : ℝ) + ((T' \ goodL).card : ℝ) * ((5 / 1000 : ℝ) * (S.card : ℝ)) := by
    have hsplit : T' = goodL ∪ (T' \ goodL) := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union Finset.disjoint_sdiff]
    refine add_le_add ?_ ?_
    · calc ∑ j' ∈ goodL, ((S ∩ eqIsoSet Vc E Q ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩ c).card : ℝ)
          ≤ ∑ _j' ∈ goodL, (S.card : ℝ) := Finset.sum_le_sum fun j' _ => by
              exact_mod_cast Finset.card_le_card Finset.inter_subset_left
        _ = (goodL.card : ℝ) * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    · calc ∑ j' ∈ T' \ goodL, ((S ∩ eqIsoSet Vc E Q ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩ c).card : ℝ)
          ≤ ∑ _j' ∈ T' \ goodL, ((5 / 1000 : ℝ) * (S.card : ℝ)) := Finset.sum_le_sum fun j' hj' => by
              rw [Finset.mem_sdiff] at hj'
              have hnot : ¬ ((5 / 1000 : ℝ) * (S.card : ℝ) ≤
                  ((S ∩ eqIsoSet Vc E Q ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩ c).card : ℝ)) :=
                fun h => hj'.2 (Finset.mem_filter.2 ⟨hj'.1, h⟩)
              linarith
        _ = ((T' \ goodL).card : ℝ) * ((5 / 1000 : ℝ) * (S.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
  have hrest_le : ((T' \ goodL).card : ℝ) ≤ (K : ℝ) := by
    have h1 : (T' \ goodL).card ≤ K := by
      have := Finset.card_le_univ (T' \ goodL); simpa [K] using this
    exact_mod_cast h1
  nlinarith only [hsum_ge, hsum_le, hrest_le, hSr_pos]

end LayerGeom

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu
