import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec8Aux
import ErdosFaberLovasz.Impl.Ext11.Sec10.Prop103.Prob

/-!
# Random `K`-part degree-preserving hypergraph partition (Lemma 8.2, pp. 29–30)

Proves `ErdosFaberLovasz.Specs.Sec8Aux.HypergraphPartitionStatement` by assigning each
edge of the multi-hypergraph `H'` uniformly and independently to one of `K` parts and
applying the binomial two-sided tail bound (`Prop103.Prob.binom_two_sided`) with a
union bound over all `(j, w) ∈ Fin K × V`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Partition

open scoped BigOperators
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Sec8Aux
open ErdosFaberLovasz.Impl.Ext11.Sec10.Prop103.Prob

section Helpers

/-- Elementary cubic lower bound on `Real.exp x` for `x ≥ 0`. -/
private lemma cube_div_27_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 27 ≤ Real.exp x := by
  have h1 : x / 3 ≤ Real.exp (x / 3) := by
    have := Real.add_one_le_exp (x / 3)
    linarith
  have h3 : (x / 3) ^ 3 ≤ (Real.exp (x / 3)) ^ 3 :=
    pow_le_pow_left₀ (by linarith) h1 3
  have hexp : (Real.exp (x / 3)) ^ 3 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at h3
  linarith

/-- For fixed `S ⊆ I ⊆ Fin M` and `j : Fin K`, count assignments `ω : Fin M → Fin K`
whose preimage of `j` inside `I` equals `S`. -/
private lemma card_assign_eq_subset {M K : ℕ} (I S : Finset (Fin M)) (hSI : S ⊆ I) (j : Fin K) :
    (Finset.univ.filter (fun ω : Fin M → Fin K => I.filter (fun idx => ω idx = j) = S)).card =
      (K - 1) ^ (I.card - S.card) * K ^ (M - I.card) := by
  let P : Fin M → Finset (Fin K) := fun idx =>
    if idx ∈ S then {j}
    else if idx ∈ I then Finset.univ.erase j
    else Finset.univ
  have hfilt :
      Finset.univ.filter (fun ω : Fin M → Fin K => I.filter (fun idx => ω idx = j) = S) =
        Fintype.piFinset P := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, P]
    constructor
    · intro hEq idx
      by_cases hS : idx ∈ S
      · rw [if_pos hS, Finset.mem_singleton]
        have : idx ∈ I.filter (fun idx => ω idx = j) := hEq.symm ▸ hS
        exact (Finset.mem_filter.mp this).2
      · rw [if_neg hS]
        by_cases hI : idx ∈ I
        · rw [if_pos hI, Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro hω
          exact hS (hEq ▸ Finset.mem_filter.mpr ⟨hI, hω⟩)
        · rw [if_neg hI]
          exact Finset.mem_univ _
    · intro hP
      ext idx
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hI, hω⟩
        by_contra hS
        have hmem := hP idx
        rw [if_neg hS, if_pos hI, Finset.mem_erase] at hmem
        exact hmem.1 hω
      · intro hS
        refine ⟨hSI hS, ?_⟩
        have hmem := hP idx
        rw [if_pos hS, Finset.mem_singleton] at hmem
        exact hmem
  rw [hfilt, Fintype.card_piFinset]
  have hprod :
      ∏ idx : Fin M, (P idx).card =
        (∏ _idx ∈ S, (1 : ℕ)) *
          (∏ _idx ∈ I \ S, (K - 1)) *
          (∏ _idx ∈ Finset.univ \ I, K) := by
    have h1 : (Finset.univ : Finset (Fin M)) = I ∪ (Finset.univ \ I) :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ I)).symm
    have h2 : I = S ∪ (I \ S) := (Finset.union_sdiff_of_subset hSI).symm
    conv_lhs => rw [h1]
    rw [Finset.prod_union Finset.disjoint_sdiff]
    congr 1
    · have hIprod : ∏ idx ∈ I, (P idx).card =
          (∏ idx ∈ S, (P idx).card) * (∏ idx ∈ I \ S, (P idx).card) := by
        conv_lhs => rw [h2]
        exact Finset.prod_union Finset.disjoint_sdiff
      rw [hIprod]
      congr 1
      · refine Finset.prod_congr rfl fun idx hS => ?_
        simp [P, hS]
      · refine Finset.prod_congr rfl fun idx hIS => ?_
        have hI := (Finset.mem_sdiff.mp hIS).1
        have hS := (Finset.mem_sdiff.mp hIS).2
        simp [P, hS, hI]
    · refine Finset.prod_congr rfl fun idx hNI => ?_
      have hI := (Finset.mem_sdiff.mp hNI).2
      have hS : idx ∉ S := fun h => hI (hSI h)
      simp [P, hS, hI]
  rw [hprod, Finset.prod_const, Finset.prod_const, Finset.prod_const,
    one_pow, one_mul, Finset.card_sdiff hSI, Finset.card_sdiff (Finset.subset_univ I),
    Finset.card_univ, Fintype.card_fin]

/-- Exact binomial distribution of the number of indices in `I` assigned to part `j`. -/
private lemma card_assign_eq_card {M K : ℕ} (hK : 1 ≤ K) (I : Finset (Fin M)) (j : Fin K)
    (k : ℕ) (hk : k ≤ I.card) :
    ((Finset.univ.filter (fun ω : Fin M → Fin K =>
        (I.filter (fun idx => ω idx = j)).card = k)).card : ℝ) =
      (K : ℝ) ^ M * binomWeight (1 / (K : ℝ)) I.card k := by
  have hbi :
      Finset.univ.filter (fun ω : Fin M → Fin K => (I.filter (fun idx => ω idx = j)).card = k) =
        (I.powersetCard k).biUnion
          (fun S => Finset.univ.filter (fun ω : Fin M → Fin K =>
            I.filter (fun idx => ω idx = j) = S)) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard]
    constructor
    · intro hcard
      exact ⟨I.filter (fun idx => ω idx = j), ⟨Finset.filter_subset _ _, hcard⟩, rfl⟩
    · rintro ⟨S, ⟨_, hcard⟩, hEq⟩
      rw [hEq, hcard]
  have hdisj :
      (I.powersetCard k : Set (Finset (Fin M))).PairwiseDisjoint
        (fun S => Finset.univ.filter (fun ω : Fin M → Fin K =>
          I.filter (fun idx => ω idx = j) = S)) := by
    intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ω h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [hbi, Finset.card_biUnion hdisj]
  have hsum :
      ∑ S ∈ I.powersetCard k,
        (Finset.univ.filter (fun ω : Fin M → Fin K =>
          I.filter (fun idx => ω idx = j) = S)).card =
      I.card.choose k * ((K - 1) ^ (I.card - k) * K ^ (M - I.card)) := by
    calc ∑ S ∈ I.powersetCard k,
            (Finset.univ.filter (fun ω : Fin M → Fin K =>
              I.filter (fun idx => ω idx = j) = S)).card
        = ∑ _S ∈ I.powersetCard k, ((K - 1) ^ (I.card - k) * K ^ (M - I.card)) := by
            refine Finset.sum_congr rfl fun S hS => ?_
            have hS' := Finset.mem_powersetCard.mp hS
            rw [card_assign_eq_subset I S hS'.1 j, hS'.2]
      _ = I.card.choose k * ((K - 1) ^ (I.card - k) * K ^ (M - I.card)) := by
            rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  rw [hsum]
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hIM : I.card ≤ M := by
    have := Finset.card_le_univ I
    simpa [Fintype.card_fin] using this
  have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK, Nat.cast_one]
  have h1sub : (1 : ℝ) - 1 / (K : ℝ) = ((K : ℝ) - 1) / (K : ℝ) := by
    field_simp [hKpos.ne']
  unfold binomWeight
  push_cast
  rw [hK1, h1sub, one_div, inv_pow, div_pow]
  have hpowM : (K : ℝ) ^ M = (K : ℝ) ^ k * (K : ℝ) ^ (I.card - k) * (K : ℝ) ^ (M - I.card) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hpowM]
  field_simp [hKpos.ne']
  ring

/-- Part `j` of a list-represented multi-hypergraph `L` under assignment `ω`. -/
private def partOf {V : Type} {K : ℕ} (L : List (Finset V)) (ω : Fin L.length → Fin K)
    (j : Fin K) : Multiset (Finset V) :=
  ((Finset.univ.filter (fun idx : Fin L.length => ω idx = j)).val).map (fun idx => L.get idx)

private lemma multiset_sum_map {α β γ : Type*} [DecidableEq α] (s : Finset α)
    (g : α → Multiset β) (f : β → γ) :
    (∑ a ∈ s, (g a).map f) = (∑ a ∈ s, g a).map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

private lemma fin_univ_val (n : ℕ) :
    (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := by
  have h : (⟨(List.finRange n : Multiset (Fin n)), List.nodup_finRange n⟩ : Finset (Fin n)) =
      Finset.univ := by
    ext i
    simp
  exact congrArg Finset.val h.symm

private lemma univ_val_map_get {α : Type*} (L : List α) :
    ((Finset.univ : Finset (Fin L.length)).val).map (fun idx => L.get idx) = (L : Multiset α) := by
  rw [fin_univ_val, Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get]

private lemma sum_partOf {V : Type} {K : ℕ} (L : List (Finset V)) (ω : Fin L.length → Fin K) :
    (∑ j : Fin K, partOf L ω j) = (L : Multiset (Finset V)) := by
  unfold partOf
  rw [multiset_sum_map]
  have hsum_val :
      (∑ j : Fin K, (Finset.univ.filter (fun idx : Fin L.length => ω idx = j)).val) =
        (Finset.univ : Finset (Fin L.length)).val := by
    apply Multiset.ext.mpr
    intro idx
    rw [Multiset.count_sum']
    have hcnt : ∀ j : Fin K,
        Multiset.count idx (Finset.univ.filter (fun i : Fin L.length => ω i = j)).val =
          if ω idx = j then 1 else 0 := by
      intro j
      by_cases h : ω idx = j
      · rw [if_pos h, Multiset.nodup_iff_count_eq_one.mp (Finset.nodup _) idx
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]
      · rw [if_neg h, Multiset.count_eq_zero]
        intro hmem
        exact h (Finset.mem_filter.mp hmem).2
    rw [Finset.sum_congr rfl fun j _ => hcnt j, Finset.sum_ite_eq, if_pos (Finset.mem_univ _),
      Multiset.nodup_iff_count_eq_one.mp (Finset.univ : Finset (Fin L.length)).nodup idx
        (Finset.mem_univ idx)]
  rw [hsum_val, univ_val_map_get]

private lemma multiDeg_coe_list {V : Type} [DecidableEq V] (L : List (Finset V)) (w : V) :
    multiDeg (L : Multiset (Finset V)) w =
      (Finset.univ.filter (fun idx : Fin L.length => w ∈ L.get idx)).card := by
  unfold multiDeg
  rw [← univ_val_map_get L, Multiset.filter_map, Multiset.card_map]
  rfl

private lemma multiDeg_partOf {V : Type} [DecidableEq V] {K : ℕ}
    (L : List (Finset V)) (ω : Fin L.length → Fin K) (j : Fin K) (w : V) :
    multiDeg (partOf L ω j) w =
      ((Finset.univ.filter (fun idx : Fin L.length => w ∈ L.get idx)).filter
        (fun idx => ω idx = j)).card := by
  unfold multiDeg partOf
  rw [Multiset.filter_map, Multiset.card_map]
  change ((Finset.univ.filter (fun idx : Fin L.length => ω idx = j)).filter
    (fun idx => w ∈ L.get idx)).card = _
  congr 1
  ext idx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

end Helpers

/-- Main theorem: random `K`-part degree-preserving hypergraph partition. -/
theorem hypergraph_partition : HypergraphPartitionStatement := by
  intro β hβ K hK
  by_cases hK1 : K = 1
  · subst hK1
    refine ⟨1, le_refl 1, ?_⟩
    intro n _ V _ _ _ D _ _ H' hdeg
    refine ⟨fun _ => H', ?_, ?_⟩
    · simp
    · intro j w
      have hw := hdeg w
      have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      have hβD : 0 ≤ β * (D : ℝ) := by positivity
      simpa using hw.trans (by linarith)
  · have hK2 : 2 ≤ K := by omega
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    let p : ℝ := 1 / (K : ℝ)
    have hp0 : 0 < p := by positivity
    have hp1 : p < 1 := by
      rw [show p = 1 / (K : ℝ) from rfl, div_lt_one hKpos]
      exact_mod_cast (by omega : 1 < K)
    let c : ℝ := β ^ 2 / (4 * (1 + 2 * β) * (K : ℝ))
    have hc_pos : 0 < c := by positivity
    let n0 : ℕ := max 1 (Nat.ceil (54 * (K : ℝ) / c ^ 3) + 1)
    refine ⟨n0, le_max_left _ _, ?_⟩
    intro n hn V _ _ hcard D hD_lo _ H' hdeg
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans (le_max_left _ _) hn
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this)
    have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hD_lo
    let L : List (Finset V) := H'.toList
    have hL_eq : (L : Multiset (Finset V)) = H' := Multiset.coe_toList H'
    let M : ℕ := L.length
    let Bad : Fin K → V → Finset (Fin M → Fin K) := fun j w =>
      Finset.univ.filter (fun ω =>
        2 * β * ((D : ℝ) / (K : ℝ)) < |(multiDeg (partOf L ω j) w : ℝ) - (D : ℝ) / (K : ℝ)|)
    -- Bound the cardinality of each bad event `Bad j w`
    have hBad_card : ∀ (j : Fin K) (w : V),
        ((Bad j w).card : ℝ) ≤
          (K : ℝ) ^ M * (2 * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3))) := by
      intro j w
      let I : Finset (Fin M) := Finset.univ.filter (fun idx : Fin M => w ∈ L.get idx)
      let m : ℕ := I.card
      have hm_eq : m = multiDeg H' w := by
        rw [← hL_eq, multiDeg_coe_list]
      have hm_deg : |(m : ℝ) - (D : ℝ)| ≤ β * (D : ℝ) := by
        rw [hm_eq]; exact hdeg w
      let t : ℝ := β * ((D : ℝ) / (K : ℝ))
      have ht_nn : 0 ≤ t := by positivity
      have hBad_sub :
          Bad j w ⊆
            ((Finset.range (m + 1)).filter (fun k : ℕ => t < |(k : ℝ) - p * (m : ℝ)|)).biUnion
              (fun k => Finset.univ.filter (fun ω : Fin M → Fin K =>
                (I.filter (fun idx => ω idx = j)).card = k)) := by
        intro ω hω
        have hgt := (Finset.mem_filter.mp hω).2
        rw [multiDeg_partOf] at hgt
        set k : ℕ := (I.filter (fun idx => ω idx = j)).card
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨?_, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
        · have hpm : |p * (m : ℝ) - (D : ℝ) / (K : ℝ)| ≤ t := by
            have heq : p * (m : ℝ) - (D : ℝ) / (K : ℝ) = ((m : ℝ) - (D : ℝ)) / (K : ℝ) := by
              simp [p]; ring
            rw [heq, abs_div, abs_of_pos hKpos, div_le_iff₀ hKpos]
            have : t * (K : ℝ) = β * (D : ℝ) := by
              simp [t]; field_simp [hKpos.ne']
            linarith
          have htri :
              |(k : ℝ) - (D : ℝ) / (K : ℝ)| ≤
                |(k : ℝ) - p * (m : ℝ)| + |p * (m : ℝ) - (D : ℝ) / (K : ℝ)| := by
            simpa [sub_add_sub_cancel] using
              abs_add_le ((k : ℝ) - p * (m : ℝ)) (p * (m : ℝ) - (D : ℝ) / (K : ℝ))
          have h2t : 2 * β * ((D : ℝ) / (K : ℝ)) = 2 * t := by simp [t]; ring
          linarith
      have hcard_le :
          ((Bad j w).card : ℝ) ≤
            (K : ℝ) ^ M *
              ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => t < |(k : ℝ) - p * (m : ℝ)|),
                binomWeight p m k := by
        have h1 : (Bad j w).card ≤
            ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => t < |(k : ℝ) - p * (m : ℝ)|),
              (Finset.univ.filter (fun ω : Fin M → Fin K =>
                (I.filter (fun idx => ω idx = j)).card = k)).card :=
          (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
        have h1R : ((Bad j w).card : ℝ) ≤
            ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => t < |(k : ℝ) - p * (m : ℝ)|),
              ((Finset.univ.filter (fun ω : Fin M → Fin K =>
                (I.filter (fun idx => ω idx = j)).card = k)).card : ℝ) := by
          exact_mod_cast h1
        rw [Finset.mul_sum]
        refine h1R.trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_le : k ≤ I.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
        exact card_assign_eq_card hK I j k hk_le
      have htail := binom_two_sided p hp0 hp1 m t ht_nn
      have hexp_le :
          -t ^ 2 / (4 * (p * (m : ℝ) + t)) ≤ -c * (n : ℝ) ^ ((2 : ℝ) / 3) := by
        have hm_le : (m : ℝ) ≤ (1 + β) * (D : ℝ) := by
          have := (abs_le.mp hm_deg).2
          linarith
        have hden_le : p * (m : ℝ) + t ≤ (1 + 2 * β) * ((D : ℝ) / (K : ℝ)) := by
          have h1 : p * (m : ℝ) ≤ (1 + β) * ((D : ℝ) / (K : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hm_le hp0.le
            simp only [p] at this ⊢
            have heq : 1 / (K : ℝ) * ((1 + β) * (D : ℝ)) = (1 + β) * ((D : ℝ) / (K : ℝ)) := by ring
            linarith
          simp only [t]
          linarith
        have hden_pos : 0 < 4 * (p * (m : ℝ) + t) := by
          have hpm0 : 0 ≤ p * (m : ℝ) := by positivity
          have htpos : 0 < t := by positivity
          linarith
        have hden2_pos : 0 < 4 * ((1 + 2 * β) * ((D : ℝ) / (K : ℝ))) := by positivity
        have hfrac1 :
            t ^ 2 / (4 * ((1 + 2 * β) * ((D : ℝ) / (K : ℝ)))) ≤
              t ^ 2 / (4 * (p * (m : ℝ) + t)) :=
          div_le_div_of_nonneg_left (sq_nonneg t) hden_pos (by linarith)
        have hfrac2 :
            t ^ 2 / (4 * ((1 + 2 * β) * ((D : ℝ) / (K : ℝ)))) = c * (D : ℝ) := by
          simp only [t, c]
          field_simp [hKpos.ne', hD_pos.ne']
          ring
        have hcD : c * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ c * (D : ℝ) :=
          mul_le_mul_of_nonneg_left hD_lo hc_pos.le
        have hneg : -(t ^ 2 / (4 * (p * (m : ℝ) + t))) ≤ -(c * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
          linarith
        simpa [neg_div, neg_mul] using hneg
      have hKM_nn : (0 : ℝ) ≤ (K : ℝ) ^ M := by positivity
      calc ((Bad j w).card : ℝ)
          ≤ (K : ℝ) ^ M *
              ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => t < |(k : ℝ) - p * (m : ℝ)|),
                binomWeight p m k := hcard_le
        _ ≤ (K : ℝ) ^ M * (2 * Real.exp (-t ^ 2 / (4 * (p * (m : ℝ) + t)))) :=
            mul_le_mul_of_nonneg_left htail hKM_nn
        _ ≤ (K : ℝ) ^ M * (2 * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)) hKM_nn
    -- Union bound over all `(j, w) ∈ Fin K × V`
    let AllBad : Finset (Fin M → Fin K) :=
      (Finset.univ : Finset (Fin K × V)).biUnion (fun p => Bad p.1 p.2)
    have hAllBad_lt : ((AllBad.card : ℝ)) < (K : ℝ) ^ M := by
      have hcard_union :
          (AllBad.card : ℝ) ≤
            ∑ p : Fin K × V, ((Bad p.1 p.2).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hsum_bound :
          ∑ p : Fin K × V, ((Bad p.1 p.2).card : ℝ) ≤
            (K : ℝ) ^ M * (2 * (K : ℝ) * (n : ℝ) * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3))) := by
        calc ∑ p : Fin K × V, ((Bad p.1 p.2).card : ℝ)
            ≤ ∑ _p : Fin K × V,
                ((K : ℝ) ^ M * (2 * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)))) :=
              Finset.sum_le_sum fun p _ => hBad_card p.1 p.2
          _ = ((Finset.univ : Finset (Fin K × V)).card : ℝ) *
                ((K : ℝ) ^ M * (2 * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (K : ℝ) ^ M * (2 * (K : ℝ) * (n : ℝ) * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3))) := by
              rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hcard]
              push_cast
              ring
      have hsmall : 2 * (K : ℝ) * (n : ℝ) * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3)) < 1 := by
        set x : ℝ := c * (n : ℝ) ^ ((2 : ℝ) / 3)
        have hx_nn : 0 ≤ x := by positivity
        have hexp_ge : x ^ 3 / 27 ≤ Real.exp x := cube_div_27_le_exp hx_nn
        have hx3 : x ^ 3 = c ^ 3 * (n : ℝ) ^ 2 := by
          simp only [x, mul_pow]
          congr 1
          rw [← Real.rpow_natCast ((n : ℝ) ^ ((2 : ℝ) / 3)) 3,
            ← Real.rpow_mul hn_pos.le]
          norm_num
        rw [hx3] at hexp_ge
        have hexp_pos : 0 < Real.exp x := Real.exp_pos x
        have hinv : Real.exp (-x) ≤ 27 / (c ^ 3 * (n : ℝ) ^ 2) := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hexp_pos (by positivity)]
          linarith
        have hn_gt : 54 * (K : ℝ) / c ^ 3 < (n : ℝ) := by
          have h1 : Nat.ceil (54 * (K : ℝ) / c ^ 3) + 1 ≤ n :=
            le_trans (le_max_right _ _) hn
          have h2 : 54 * (K : ℝ) / c ^ 3 ≤ (Nat.ceil (54 * (K : ℝ) / c ^ 3) : ℝ) :=
            Nat.le_ceil _
          have h3 : (Nat.ceil (54 * (K : ℝ) / c ^ 3) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
          linarith
        have hprod_lt : 54 * (K : ℝ) < c ^ 3 * (n : ℝ) := by
          rw [div_lt_iff₀ (by positivity)] at hn_gt
          linarith
        have hmul_le :
            2 * (K : ℝ) * (n : ℝ) * Real.exp (-x) ≤
              2 * (K : ℝ) * (n : ℝ) * (27 / (c ^ 3 * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
        have hsimp :
            2 * (K : ℝ) * (n : ℝ) * (27 / (c ^ 3 * (n : ℝ) ^ 2)) =
              (54 * (K : ℝ)) / (c ^ 3 * (n : ℝ)) := by
          field_simp [hn_pos.ne', hc_pos.ne']
          ring
        have hlt1 : (54 * (K : ℝ)) / (c ^ 3 * (n : ℝ)) < 1 :=
          (div_lt_one (by positivity)).mpr hprod_lt
        have hnegx : -x = -c * (n : ℝ) ^ ((2 : ℝ) / 3) := by simp [x]
        rw [hnegx] at hmul_le
        linarith
      have hKM_pos : (0 : ℝ) < (K : ℝ) ^ M := by positivity
      have : (K : ℝ) ^ M * (2 * (K : ℝ) * (n : ℝ) * Real.exp (-c * (n : ℝ) ^ ((2 : ℝ) / 3))) <
          (K : ℝ) ^ M * 1 :=
        mul_lt_mul_of_pos_left hsmall hKM_pos
      linarith
    have hAllBad_ne : AllBad ≠ Finset.univ := by
      intro hEq
      have hcard_univ : (AllBad.card : ℝ) = (K : ℝ) ^ M := by
        rw [hEq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        push_cast
        rfl
      linarith
    obtain ⟨ω, hω_not_bad⟩ : ∃ ω : Fin M → Fin K, ω ∉ AllBad := by
      by_contra h
      push_neg at h
      exact hAllBad_ne (Finset.eq_univ_iff_forall.mpr h)
    refine ⟨partOf L ω, ?_, ?_⟩
    · rw [sum_partOf, hL_eq]
    · intro j w
      by_contra hgt
      push_neg at hgt
      exact hω_not_bad (Finset.mem_biUnion.mpr ⟨(j, w), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩)

end ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Partition
