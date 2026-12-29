import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Section 7.3: Lemma 7.12 (absorption for small or nondifficult matchings)

We prove `ErdosFaberLovasz.Specs.Ext11Framework.Lemma712Statement` by greedily
extending the `k ≤ γ n` matchings one by one using edges from `R`.
At each step `i`, the available reservoir `R_i = R \ ⋃_{j < i} M_j` loses at most
`i < k ≤ γ n` incident edges at every vertex.
* When `|U| ≤ 10 ε n`, `|W_i| = |(V \ U) \ V(N_i)| ≥ 0.22 n` is much larger than
  `|U_i| ≤ 0.1 n`, and Hall's marriage theorem matches all of `U_i` into `W_i`.
* When `|U| > 10 ε n`, `|U_i| ≥ 9 ε n`; after matching at most one vertex of `U_i`
  into `W_i` (if `|U| ≤ (1 - 10 ε) n` and `|U_i|` is odd) or designating one
  unused defect vertex `s_i ∈ S` (if `|U| > (1 - 10 ε) n` and `|U_i|` is odd),
  the remaining even subset `U_i' ⊆ U_i` admits a perfect matching in `R_i[U_i']`
  via a max-cut balanced bipartition and Hall's marriage theorem.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec7.Lemma712

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma mem_nbrs_iff (G : Finset (Finset V)) (u v : V) :
    v ∈ nbrs G u ↔ v ≠ u ∧ ({u, v} : Finset V) ∈ G := by
  simp [nbrs]

private lemma mem_nbrs_symm (G : Finset (Finset V)) {u v : V}
    (h : v ∈ nbrs G u) : u ∈ nbrs G v := by
  rw [mem_nbrs_iff] at h ⊢
  exact ⟨h.1.symm, by simpa [Finset.pair_comm] using h.2⟩

private lemma nbrs_sdiff_card (R used : Finset (Finset V)) (v : V) (X : Finset V) :
    (nbrs R v ∩ X).card ≤ (nbrs (R \ used) v ∩ X).card + (nbrs used v).card := by
  have hsub : nbrs R v ∩ X ⊆ (nbrs (R \ used) v ∩ X) ∪ nbrs used v := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hwR, hwX⟩
    rw [mem_nbrs_iff] at hwR
    by_cases hwu : ({v, w} : Finset V) ∈ used
    · exact Finset.mem_union_right _ (by rw [mem_nbrs_iff]; exact ⟨hwR.1, hwu⟩)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨by rw [mem_nbrs_iff]; exact ⟨hwR.1, Finset.mem_sdiff.mpr ⟨hwR.2, hwu⟩⟩, hwX⟩)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private lemma nbrs_matching_card_le_one {M : Finset (Finset V)} (hM : IsMatching M) (v : V) :
    (nbrs M v).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro u hu w hw
  rw [mem_nbrs_iff] at hu hw
  by_contra hne
  have heq_ne : ({v, u} : Finset V) ≠ ({v, w} : Finset V) := by
    intro h
    have : u ∈ ({v, w} : Finset V) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
    rcases Finset.mem_insert.mp this with rfl | h'
    · exact hu.1 rfl
    · exact hne (Finset.mem_singleton.mp h')
  have hdisj := hM {v, u} hu.2 {v, w} hw.2 heq_ne
  exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v {u}) (Finset.mem_insert_self v {w})

/-- Ordered adjacency count `∑ u ∈ S, |N_R(u) ∩ T|`. -/
private def adjCount (R : Finset (Finset V)) (S T : Finset V) : ℕ :=
  ∑ u ∈ S, (nbrs R u ∩ T).card

private lemma adjCount_symm (R : Finset (Finset V)) (S T : Finset V) :
    adjCount R S T = adjCount R T S := by
  unfold adjCount
  calc ∑ u ∈ S, (nbrs R u ∩ T).card
      = ∑ u ∈ S, ∑ v ∈ T, if v ∈ nbrs R u then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          congr 1; ext v; simp [Finset.mem_inter, and_comm]
    _ = ∑ v ∈ T, ∑ u ∈ S, if v ∈ nbrs R u then 1 else 0 := Finset.sum_comm
    _ = ∑ v ∈ T, ∑ u ∈ S, if u ∈ nbrs R v then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
          by_cases h : v ∈ nbrs R u
          · simp [h, mem_nbrs_symm R h]
          · have h' : u ∉ nbrs R v := fun hu => h (mem_nbrs_symm R hu)
            simp [h, h']
    _ = ∑ v ∈ T, (nbrs R v ∩ S).card := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          congr 1; ext u; simp [Finset.mem_inter, and_comm]

private lemma adjCount_union_right (R : Finset (Finset V)) (S T1 T2 : Finset V)
    (hdisj : Disjoint T1 T2) :
    adjCount R S (T1 ∪ T2) = adjCount R S T1 + adjCount R S T2 := by
  unfold adjCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.inter_union_distrib_left]
  exact Finset.card_union_of_disjoint
    (Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj))

private lemma adjCount_mono_R {R1 R2 : Finset (Finset V)} (h : R1 ⊆ R2) (S T : Finset V) :
    adjCount R1 S T ≤ adjCount R2 S T := by
  unfold adjCount
  refine Finset.sum_le_sum fun u _ => Finset.card_le_card ?_
  intro v hv
  rcases Finset.mem_inter.mp hv with ⟨hv1, hvT⟩
  rw [mem_nbrs_iff] at hv1
  exact Finset.mem_inter.mpr ⟨by rw [mem_nbrs_iff]; exact ⟨hv1.1, h hv1.2⟩, hvT⟩

private lemma adjCount_le_card_mul (R : Finset (Finset V)) (S T : Finset V) :
    adjCount R S T ≤ S.card * T.card := by
  unfold adjCount
  calc ∑ u ∈ S, (nbrs R u ∩ T).card
      ≤ ∑ _u ∈ S, T.card := Finset.sum_le_sum fun u _ => Finset.card_le_card Finset.inter_subset_right
    _ = S.card * T.card := by simp

private lemma adjCount_eq_crossEdges_card {G' R : Finset (Finset V)}
    (hRG' : R ⊆ G') (hcard2 : ∀ e ∈ R, e.card = 2)
    {S T : Finset V} (hdisj : Disjoint S T) :
    adjCount R S T = (crossEdges G' S T ∩ R).card := by
  unfold adjCount
  have hbi : (∑ u ∈ S, (nbrs R u ∩ T).card) =
      ((S ×ˢ T).filter (fun p => p.2 ∈ nbrs R p.1)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1; ext v; simp [Finset.mem_inter, and_comm]
  rw [hbi]
  refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset V)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpST, hpnbr⟩
    rcases Finset.mem_product.mp hpST with ⟨hu, hv⟩
    rw [mem_nbrs_iff] at hpnbr
    refine Finset.mem_inter.mpr ⟨?_, hpnbr.2⟩
    refine Finset.mem_filter.mpr ⟨hRG' hpnbr.2, ?_, ?_⟩
    · exact ⟨p.1, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hu⟩⟩
    · exact ⟨p.2, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hv⟩⟩
  · intro p1 hp1 p2 hp2 heq
    dsimp only at heq
    rcases Finset.mem_filter.mp hp1 with ⟨hp1ST, _⟩
    rcases Finset.mem_product.mp hp1ST with ⟨hu1, hv1⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hp2ST, _⟩
    rcases Finset.mem_product.mp hp2ST with ⟨hu2, hv2⟩
    have h1 : p1.1 ∈ ({p2.1, p2.2} : Finset V) := heq ▸ Finset.mem_insert_self _ _
    have h2 : p1.2 ∈ ({p2.1, p2.2} : Finset V) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hp11 : p1.1 = p2.1 := by
      rcases Finset.mem_insert.mp h1 with h | h
      · exact h
      · exfalso
        have h' := Finset.mem_singleton.mp h
        exact Finset.disjoint_left.mp hdisj hu1 (h' ▸ hv2)
    have hp12 : p1.2 = p2.2 := by
      rcases Finset.mem_insert.mp h2 with h | h
      · exfalso
        exact Finset.disjoint_left.mp hdisj (h ▸ hu2) hv1
      · exact Finset.mem_singleton.mp h
    exact Prod.ext hp11 hp12
  · intro e he
    rcases Finset.mem_inter.mp he with ⟨heC, heR⟩
    rcases Finset.mem_filter.mp heC with ⟨_, ⟨u, hu⟩, ⟨v, hv⟩⟩
    rcases Finset.mem_inter.mp hu with ⟨hue, huS⟩
    rcases Finset.mem_inter.mp hv with ⟨hve, hvT⟩
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj huS (h ▸ hvT)
    have hpair : ({u, v} : Finset V) = e := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hue
        · exact (Finset.mem_singleton.mp hx') ▸ hve
      · rw [hcard2 e heR, Finset.card_pair huv]
    refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huS, hvT⟩, ?_⟩, hpair⟩
    rw [mem_nbrs_iff]
    exact ⟨huv.symm, hpair.symm ▸ heR⟩

private lemma crossEdges_card_le (G' : Finset (Finset V))
    (hcard2 : ∀ e ∈ G', e.card = 2) {S T : Finset V} (hdisj : Disjoint S T) :
    (crossEdges G' S T).card ≤ S.card * T.card := by
  rw [← Finset.inter_self (crossEdges G' S T)]
  have hsub : crossEdges G' S T ⊆ G' := Finset.filter_subset _ _
  have heq : crossEdges G' S T ∩ G' = crossEdges G' S T := Finset.inter_eq_left.mpr hsub
  rw [Finset.inter_self, ← heq, ← adjCount_eq_crossEdges_card (Finset.Subset.refl _) hcard2 hdisj]
  exact adjCount_le_card_mul G' S T

private lemma adjCount_le_of_upperRegular {G' R : Finset (Finset V)} {ρ ξ : ℝ}
    (hRG' : R ⊆ G') (hcardG' : ∀ e ∈ G', e.card = 2)
    (hreg : IsUpperRegularIn ρ ξ G' R) (hρ : 0 ≤ ρ)
    {S T : Finset V} (hdisj : Disjoint S T)
    (hS : ξ * (Fintype.card V : ℝ) ≤ (S.card : ℝ))
    (hT : ξ * (Fintype.card V : ℝ) ≤ (T.card : ℝ)) :
    (adjCount R S T : ℝ) ≤ (ρ + ξ) * (S.card : ℝ) * (T.card : ℝ) := by
  have hcardR : ∀ e ∈ R, e.card = 2 := fun e he => hcardG' e (hRG' he)
  rw [adjCount_eq_crossEdges_card hRG' hcardR hdisj]
  have h1 := hreg S T hdisj hS hT
  have h2 : ((crossEdges G' S T).card : ℝ) ≤ (S.card : ℝ) * (T.card : ℝ) := by
    exact_mod_cast crossEdges_card_le G' hcardG' hdisj
  have h3 : ρ * ((crossEdges G' S T).card : ℝ) ≤ ρ * ((S.card : ℝ) * (T.card : ℝ)) :=
    mul_le_mul_of_nonneg_left h2 hρ
  linarith

/-- Double-counting bound: if every balanced cut of `A` has density at most `C`,
then `adjCount R A A ≤ C * |A|^2`. -/
private lemma adjCount_self_le_of_cuts (R : Finset (Finset V)) (A : Finset V) (C : ℝ) (hC : 0 ≤ C)
    (hA : 2 ≤ A.card)
    (hcut : ∀ S ∈ A.powersetCard (A.card / 2),
      (adjCount R S (A \ S) : ℝ) ≤ C * (S.card : ℝ) * ((A \ S).card : ℝ)) :
    (adjCount R A A : ℝ) ≤ C * (A.card : ℝ) * (A.card : ℝ) := by
  set m := A.card
  set k := m / 2
  have hk1 : 1 ≤ k := Nat.div_pos hA (by norm_num)
  have hkm : k < m := Nat.div_lt_self (by omega) (by norm_num)
  have hsum_eq : ∑ S ∈ A.powersetCard k, adjCount R S (A \ S) =
      Nat.choose (m - 2) (k - 1) * adjCount R A A := by
    have hrewrite : ∀ S ∈ A.powersetCard k,
        adjCount R S (A \ S) =
          ∑ u ∈ A, ∑ v ∈ nbrs R u ∩ A, if u ∈ S ∧ v ∉ S then 1 else 0 := by
      intro S hS
      have hSA : S ⊆ A := (Finset.mem_powersetCard.mp hS).1
      unfold adjCount
      calc ∑ u ∈ S, (nbrs R u ∩ (A \ S)).card
          = ∑ u ∈ A, if u ∈ S then (nbrs R u ∩ (A \ S)).card else 0 := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSA]
        _ = ∑ u ∈ A, ∑ v ∈ nbrs R u ∩ A, if u ∈ S ∧ v ∉ S then 1 else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hu : u ∈ S
              · simp only [hu, true_and, ↓reduceIte]
                rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
                congr 1; ext v; simp [Finset.mem_inter, Finset.mem_sdiff, and_assoc]
              · simp [hu]
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := A.powersetCard k)]
    unfold adjCount
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u huA => ?_
    have hinner : ∀ v ∈ nbrs R u ∩ A,
        (∑ S ∈ A.powersetCard k, if u ∈ S ∧ v ∉ S then (1 : ℕ) else 0) =
          Nat.choose (m - 2) (k - 1) := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvnbr, hvA⟩
      have huv : u ≠ v := (mem_nbrs_iff R u v).mp hvnbr |>.1.symm
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hbij : ((A.powersetCard k).filter (fun S => u ∈ S ∧ v ∉ S)).card =
          ((A.erase u |>.erase v).powersetCard (k - 1)).card := by
        refine Finset.card_bij (fun S _ => S.erase u) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSp, huS, hvS⟩
          rcases Finset.mem_powersetCard.mp hSp with ⟨hSA, hScard⟩
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro x hx
            rcases Finset.mem_erase.mp hx with ⟨hxu, hxS⟩
            exact Finset.mem_erase.mpr ⟨fun hxv => hvS (hxv ▸ hxS),
              Finset.mem_erase.mpr ⟨hxu, hSA hxS⟩⟩
          · rw [Finset.card_erase_of_mem huS, hScard]
        · intro S1 hS1 S2 hS2 heq
          dsimp only at heq
          have hu1 := (Finset.mem_filter.mp hS1).2.1
          have hu2 := (Finset.mem_filter.mp hS2).2.1
          rw [← Finset.insert_erase hu1, ← Finset.insert_erase hu2, heq]
        · intro T hT
          rcases Finset.mem_powersetCard.mp hT with ⟨hTA, hTcard⟩
          have huT : u ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hTA h)).2).1 rfl
          have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hTA h)).1 rfl
          refine ⟨insert u T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
            Finset.mem_insert_self _ _, ?_⟩, Finset.erase_insert huT⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · exact huA
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hTA hxT)).2).2
          · rw [Finset.card_insert_of_not_mem huT, hTcard]
            omega
          · intro h
            rcases Finset.mem_insert.mp h with hvu | hv'
            · exact huv hvu.symm
            · exact hvT hv'
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨huv.symm, hvA⟩), Finset.card_erase_of_mem huA]
      congr 1
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_le : (∑ S ∈ A.powersetCard k, (adjCount R S (A \ S) : ℝ)) ≤
      (Nat.choose m k : ℝ) * (C * (k : ℝ) * ((m - k : ℕ) : ℝ)) := by
    calc (∑ S ∈ A.powersetCard k, (adjCount R S (A \ S) : ℝ))
        ≤ ∑ _S ∈ A.powersetCard k, C * (k : ℝ) * ((m - k : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
            have hSA : S ⊆ A := (Finset.mem_powersetCard.mp hS).1
            have hdiff : (A \ S).card = m - k := by
              rw [Finset.card_sdiff hSA, hScard]
            have h1 := hcut S hS
            rw [hScard, hdiff] at h1
            exact h1
      _ = (Nat.choose m k : ℝ) * (C * (k : ℝ) * ((m - k : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  have hbinom_nat : Nat.choose m k * k * (m - k) = Nat.choose (m - 2) (k - 1) * m * (m - 1) := by
    have h1 : m * Nat.choose (m - 1) (k - 1) = k * Nat.choose m k := by
      have := Nat.succ_mul_choose_eq (m - 1) (k - 1)
      simp only [Nat.succ_eq_add_one] at this
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.sub_add_cancel hk1] at this
      linarith
    have h2 : (m - 1) * Nat.choose (m - 2) (k - 1) = (m - k) * Nat.choose (m - 1) (k - 1) := by
      have hsym1 : Nat.choose (m - 1) (k - 1) = Nat.choose (m - 1) (m - k) := by
        rw [← Nat.choose_symm (by omega : k - 1 ≤ m - 1)]
        congr 1; omega
      have hsym2 : Nat.choose (m - 2) (k - 1) = Nat.choose (m - 2) (m - k - 1) := by
        rw [← Nat.choose_symm (by omega : k - 1 ≤ m - 2)]
        congr 1; omega
      rw [hsym1, hsym2]
      have := Nat.succ_mul_choose_eq (m - 2) (m - k - 1)
      simp only [Nat.succ_eq_add_one] at this
      have hm2 : m - 2 + 1 = m - 1 := by omega
      rw [hm2, Nat.sub_add_cancel (by omega : 1 ≤ m - k)] at this
      linarith
    calc Nat.choose m k * k * (m - k)
        = (k * Nat.choose m k) * (m - k) := by ring
      _ = (m * Nat.choose (m - 1) (k - 1)) * (m - k) := by rw [← h1]
      _ = m * ((m - k) * Nat.choose (m - 1) (k - 1)) := by ring
      _ = m * ((m - 1) * Nat.choose (m - 2) (k - 1)) := by rw [← h2]
      _ = Nat.choose (m - 2) (k - 1) * m * (m - 1) := by ring
  have hpos_ch : (0 : ℝ) < (Nat.choose (m - 2) (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ m - 2)
  have hsum_real : (Nat.choose (m - 2) (k - 1) : ℝ) * (adjCount R A A : ℝ) ≤
      (Nat.choose m k : ℝ) * (C * (k : ℝ) * ((m - k : ℕ) : ℝ)) := by
    have hcast : (∑ S ∈ A.powersetCard k, (adjCount R S (A \ S) : ℝ)) =
        (Nat.choose (m - 2) (k - 1) : ℝ) * (adjCount R A A : ℝ) := by
      exact_mod_cast hsum_eq
    linarith
  have hbinom_real : (Nat.choose m k : ℝ) * (k : ℝ) * ((m - k : ℕ) : ℝ) =
      (Nat.choose (m - 2) (k - 1) : ℝ) * (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast hbinom_nat
  have hrhs_eq : (Nat.choose m k : ℝ) * (C * (k : ℝ) * ((m - k : ℕ) : ℝ)) =
      (Nat.choose (m - 2) (k - 1) : ℝ) * (C * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
    calc (Nat.choose m k : ℝ) * (C * (k : ℝ) * ((m - k : ℕ) : ℝ))
        = C * ((Nat.choose m k : ℝ) * (k : ℝ) * ((m - k : ℕ) : ℝ)) := by ring
      _ = C * ((Nat.choose (m - 2) (k - 1) : ℝ) * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
            rw [hbinom_real]
      _ = (Nat.choose (m - 2) (k - 1) : ℝ) * (C * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by ring
  have hdiv : (adjCount R A A : ℝ) ≤ C * (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
    have : (Nat.choose (m - 2) (k - 1) : ℝ) * (adjCount R A A : ℝ) ≤
        (Nat.choose (m - 2) (k - 1) : ℝ) * (C * (m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
      linarith
    exact le_of_mul_le_mul_left this hpos_ch
  have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
  have hCm : 0 ≤ C * (m : ℝ) := by positivity
  exact le_trans hdiv (mul_le_mul_of_nonneg_left hm1_le hCm)

/-- Turn Hall's condition on `R[A, B]` (with `Disjoint A B`) into a matching `M ⊆ R`
covering `A` with `vertsOf M ⊆ A ∪ B` (and `vertsOf M = A ∪ B` if `A.card = B.card`). -/
private lemma matching_of_hall (R : Finset (Finset V)) {A B : Finset V} (hdisj : Disjoint A B)
    (hhall : ∀ X ⊆ A, X.card ≤ (X.biUnion (fun a => nbrs R a ∩ B)).card) :
    ∃ M : Finset (Finset V), M ⊆ R ∧ IsMatching M ∧ A ⊆ vertsOf M ∧ vertsOf M ⊆ A ∪ B ∧
      (A.card = B.card → vertsOf M = A ∪ B) := by
  have hhall_sub : ∀ s : Finset {a // a ∈ A},
      s.card ≤ (s.biUnion (fun a : {a // a ∈ A} => nbrs R a.1 ∩ B)).card := by
    intro s
    let X : Finset V := s.image Subtype.val
    have hXA : X ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact a.2
    have hcardX : X.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hbiU : s.biUnion (fun a : {a // a ∈ A} => nbrs R a.1 ∩ B) =
        X.biUnion (fun a => nbrs R a ∩ B) := by
      ext y; simp [X]
    rw [← hcardX, hbiU]
    exact hhall X hXA
  obtain ⟨f, hinj, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun a : {a // a ∈ A} => nbrs R a.1 ∩ B)).mp hhall_sub
  let M : Finset (Finset V) := A.attach.image (fun a => ({a.1, f a} : Finset V))
  have hAM : A ⊆ vertsOf M := by
    intro a ha
    refine Finset.mem_biUnion.mpr ⟨{a, f ⟨a, ha⟩},
      Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach A ⟨a, ha⟩, rfl⟩,
      Finset.mem_insert_self _ _⟩
  have hMAB : vertsOf M ⊆ A ∪ B := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, heM, hxe⟩
    rcases Finset.mem_image.mp heM with ⟨a, _, rfl⟩
    rcases Finset.mem_insert.mp hxe with rfl | hxf
    · exact Finset.mem_union_left _ a.2
    · exact Finset.mem_union_right _ ((Finset.mem_singleton.mp hxf) ▸
        (Finset.mem_inter.mp (hmem a)).2)
  refine ⟨M, ?_, ?_, hAM, hMAB, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
    exact ((mem_nbrs_iff R a.1 (f a)).mp (Finset.mem_inter.mp (hmem a)).1).2
  · intro e1 he1 e2 he2 hne
    rcases Finset.mem_image.mp he1 with ⟨a1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨a2, _, rfl⟩
    have ha_ne : a1.1 ≠ a2.1 := fun h => hne (by
      have : a1 = a2 := Subtype.ext h
      rw [this])
    have hf_ne : f a1 ≠ f a2 := fun h => ha_ne (congrArg Subtype.val (hinj h))
    have hf1B : f a1 ∈ B := (Finset.mem_inter.mp (hmem a1)).2
    have hf2B : f a2 ∈ B := (Finset.mem_inter.mp (hmem a2)).2
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases Finset.mem_insert.mp hx1 with rfl | hx1'
    · rcases Finset.mem_insert.mp hx2 with h | hx2'
      · exact ha_ne h
      · exact Finset.disjoint_left.mp hdisj a1.2 ((Finset.mem_singleton.mp hx2') ▸ hf2B)
    · have hx1eq := Finset.mem_singleton.mp hx1'
      rcases Finset.mem_insert.mp hx2 with h | hx2'
      · exact Finset.disjoint_left.mp hdisj a2.2 ((hx1eq.symm.trans h) ▸ hf1B)
      · exact hf_ne (hx1eq.symm.trans (Finset.mem_singleton.mp hx2'))
  · intro hcardEq
    refine Finset.Subset.antisymm hMAB ?_
    refine Finset.union_subset hAM ?_
    have himg_sub : A.attach.image f ⊆ B := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨a, _, rfl⟩
      exact (Finset.mem_inter.mp (hmem a)).2
    have himg_eq : A.attach.image f = B := Finset.eq_of_subset_of_card_le himg_sub
      (by rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hcardEq])
    intro b hb
    rcases Finset.mem_image.mp (himg_eq ▸ hb) with ⟨a, _, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨{a.1, f a},
      Finset.mem_image.mpr ⟨a, Finset.mem_attach A a, rfl⟩,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

/-- Swap bound for a balanced max-cut bipartition `A ⊔ B = U'`. -/
private lemma maxcut_swap_bound (R : Finset (Finset V)) {U' A B : Finset V}
    (hAB_union : A ∪ B = U') (hAB_disj : Disjoint A B) (hcard : A.card = B.card)
    (hmax : ∀ A' ∈ U'.powersetCard A.card, adjCount R A' (U' \ A') ≤ adjCount R A B)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    (nbrs R a ∩ A).card + (nbrs R b ∩ B).card ≤
      (nbrs R a ∩ B).card + (nbrs R b ∩ A).card + 2 := by
  let A' := insert b (A.erase a)
  have hba : b ∉ A := Finset.disjoint_right.mp hAB_disj hb
  have hba' : b ∉ A.erase a := fun h => hba (Finset.mem_of_mem_erase h)
  have hA'U : A' ⊆ U' := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hAB_union ▸ Finset.mem_union_right _ hb
    · exact hAB_union ▸ Finset.mem_union_left _ (Finset.mem_of_mem_erase hx')
  have hA'card : A'.card = A.card := by
    rw [Finset.card_insert_of_not_mem hba', Finset.card_erase_of_mem ha]
    have := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  have hB'_eq : U' \ A' = insert a (B.erase b) := by
    ext x
    simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, ← hAB_union,
      Finset.mem_union]
    constructor
    · rintro ⟨hxA | hxB, hnot⟩
      · push_neg at hnot
        by_cases hxa : x = a
        · left; exact hxa
        · exfalso; exact hnot.2 hxa hxA
      · push_neg at hnot
        right; exact ⟨hnot.1, hxB⟩
    · rintro (rfl | ⟨hxb, hxB⟩)
      · refine ⟨Or.inl ha, ?_⟩
        push_neg
        exact ⟨fun h => hba (h ▸ ha), fun h _ => h rfl⟩
      · refine ⟨Or.inr hxB, ?_⟩
        push_neg
        exact ⟨hxb, fun _ hxA => Finset.disjoint_left.mp hAB_disj hxA hxB⟩
  have hab_ne : a ≠ b := fun h => hba (h ▸ ha)
  have hstep := hmax A' (Finset.mem_powersetCard.mpr ⟨hA'U, hA'card⟩)
  rw [hB'_eq] at hstep
  -- Compare `adjCount R A' B'` and `adjCount R A B` via indicator sums
  let B' := insert a (B.erase b)
  have hab_B : a ∉ B := Finset.disjoint_left.mp hAB_disj ha
  have hab_B' : a ∉ B.erase b := fun h => hab_B (Finset.mem_of_mem_erase h)
  have hA_split : A = insert a (A.erase a) := (Finset.insert_erase ha).symm
  have hB_split : B = insert b (B.erase b) := (Finset.insert_erase hb).symm
  have ha_er : a ∉ A.erase a := Finset.not_mem_erase a A
  have hb_er : b ∉ B.erase b := Finset.not_mem_erase b B
  have hAB_calc : adjCount R A B =
      (nbrs R a ∩ B).card + adjCount R (A.erase a) (B.erase b) + (nbrs R b ∩ A.erase a).card := by
    have hA1 : adjCount R A B = (nbrs R a ∩ B).card + adjCount R (A.erase a) B := by
      unfold adjCount
      conv_lhs => rw [hA_split]
      rw [Finset.sum_insert ha_er]
    have hB1 : B = (B.erase b) ∪ {b} := by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      by_cases hxb : x = b
      · subst hxb; simp [hb]
      · simp [hxb]
    have hrest : adjCount R (A.erase a) B =
        adjCount R (A.erase a) (B.erase b) + (nbrs R b ∩ A.erase a).card := by
      conv_lhs => rw [hB1]
      rw [adjCount_union_right R (A.erase a) (B.erase b) {b}
        (Finset.disjoint_singleton_right.mpr hb_er)]
      have h2 : adjCount R (A.erase a) {b} = (nbrs R b ∩ A.erase a).card := by
        rw [adjCount_symm]; unfold adjCount; simp
      rw [h2]
    omega
  have hA'B'_calc : adjCount R A' B' =
      (nbrs R b ∩ B').card + adjCount R (A.erase a) (B.erase b) + (nbrs R a ∩ A.erase a).card := by
    have hA1 : adjCount R A' B' = (nbrs R b ∩ B').card + adjCount R (A.erase a) B' := by
      unfold adjCount
      exact Finset.sum_insert hba'
    have hB'1 : B' = (B.erase b) ∪ {a} := by
      ext x; simp [B', or_comm]
    have hrest : adjCount R (A.erase a) B' =
        adjCount R (A.erase a) (B.erase b) + (nbrs R a ∩ A.erase a).card := by
      conv_lhs => rw [hB'1]
      rw [adjCount_union_right R (A.erase a) (B.erase b) {a}
        (Finset.disjoint_singleton_right.mpr hab_B')]
      have h2 : adjCount R (A.erase a) {a} = (nbrs R a ∩ A.erase a).card := by
        rw [adjCount_symm]; unfold adjCount; simp
      rw [h2]
    omega
  -- Relate the four boundary degrees
  have h_aA : (nbrs R a ∩ A.erase a).card = (nbrs R a ∩ A).card := by
    congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_erase, mem_nbrs_iff]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, h1.1, h3⟩
  have h_bA : (nbrs R b ∩ A.erase a).card ≤ (nbrs R b ∩ A).card :=
    Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset a A))
  have h_bB : (nbrs R b ∩ B).card ≤ (nbrs R b ∩ B').card + 1 := by
    have hsub : nbrs R b ∩ B ⊆ (nbrs R b ∩ B') ∪ {b} := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
      by_cases hxb : x = b
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hxb)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨h1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxb, h2⟩)⟩)
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (by simp))
  have hstep' : adjCount R A' B' ≤ adjCount R A B := hstep
  linarith [hAB_calc, hA'B'_calc, h_aA, h_bA, h_bB, hstep']

set_option maxHeartbeats 600000 in
/-- Perfect matching on an even set `U'` of size `2 m` in a graph `R` with high
minimum degree and upper regularity. -/
private lemma perfect_matching_even (R : Finset (Finset V)) (U' : Finset V)
    (m : ℕ) (ρ t0 : ℝ) (hρ : 0 < ρ) (hρ_le : ρ ≤ 1 / 100) (_ht0 : 0 ≤ t0)
    (hcard : U'.card = 2 * m) (hm_ge : 4 ≤ m)
    (ht0_le : t0 ≤ (1 / 2 : ℝ) * ρ * (m : ℝ))
    (hinv_m : (2 : ℝ) ≤ (1 / 100 : ℝ) * ρ * (m : ℝ))
    (hdeg : ∀ u ∈ U', (173 / 100 : ℝ) * ρ * (m : ℝ) ≤ ((nbrs R u ∩ U').card : ℝ))
    (hreg : ∀ S T : Finset V, S ⊆ U' → T ⊆ U' → Disjoint S T →
      t0 ≤ (S.card : ℝ) → t0 ≤ (T.card : ℝ) →
      (adjCount R S T : ℝ) ≤ (101 / 100 : ℝ) * ρ * (S.card : ℝ) * (T.card : ℝ)) :
    ∃ M : Finset (Finset V), M ⊆ R ∧ IsMatching M ∧ vertsOf M = U' := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  -- Pick a balanced bipartition A ⊔ B = U' maximizing adjCount R A B
  have hne_pow : (U'.powersetCard m).Nonempty := by
    have : m ≤ U'.card := by omega
    obtain ⟨A0, hA0, hA0c⟩ := Finset.exists_subset_card_eq this
    exact ⟨A0, Finset.mem_powersetCard.mpr ⟨hA0, hA0c⟩⟩
  obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_max_image (U'.powersetCard m)
    (fun X => adjCount R X (U' \ X)) hne_pow
  rcases Finset.mem_powersetCard.mp hAmem with ⟨hAU, hAcard⟩
  let B := U' \ A
  have hBU : B ⊆ U' := Finset.sdiff_subset
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
  have hAB_union : A ∪ B = U' := Finset.union_sdiff_of_subset hAU
  have hBcard : B.card = m := by rw [Finset.card_sdiff hAU, hcard, hAcard]; omega
  -- Upper bound on internal and cross counts
  have hm_half_ge : t0 ≤ ((m / 2 : ℕ) : ℝ) := by
    have h1 : (m : ℝ) / 2 - 1 ≤ ((m / 2 : ℕ) : ℝ) := by
      have : m ≤ 2 * (m / 2) + 1 := by omega
      have hreal : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have h2 : (1 / 2 : ℝ) * ρ * (m : ℝ) ≤ (1 / 200 : ℝ) * (m : ℝ) := by
      nlinarith only [hρ_le, hm_pos]
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith
  have hself_le : ∀ W : Finset V, W ⊆ U' → W.card = m →
      (adjCount R W W : ℝ) ≤ (101 / 100 : ℝ) * ρ * (m : ℝ) * (m : ℝ) := by
    intro W hWU hWcard
    have hcut : ∀ S ∈ W.powersetCard (W.card / 2),
        (adjCount R S (W \ S) : ℝ) ≤
          (101 / 100 : ℝ) * ρ * (S.card : ℝ) * ((W \ S).card : ℝ) := by
      intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨hSW, hSc⟩
      have hSdiff : (W \ S).card = m - m / 2 := by rw [Finset.card_sdiff hSW, hSc, hWcard]
      have hS_t0 : t0 ≤ (S.card : ℝ) := by rw [hSc, hWcard]; exact hm_half_ge
      have hT_t0 : t0 ≤ ((W \ S).card : ℝ) := by
        rw [hSdiff]
        have : m / 2 ≤ m - m / 2 := by omega
        exact le_trans hm_half_ge (by exact_mod_cast this)
      exact hreg S (W \ S) (Finset.Subset.trans hSW hWU) (Finset.Subset.trans Finset.sdiff_subset hWU)
        Finset.disjoint_sdiff hS_t0 hT_t0
    have := adjCount_self_le_of_cuts R W ((101 / 100 : ℝ) * ρ) (by positivity)
      (by omega) hcut
    simpa [hWcard] using this
  have hAA_le := hself_le A hAU hAcard
  have hBB_le := hself_le B hBU hBcard
  have hAB_le : (adjCount R A B : ℝ) ≤ (101 / 100 : ℝ) * ρ * (m : ℝ) * (m : ℝ) := by
    have h1 : t0 ≤ (A.card : ℝ) := by
      rw [hAcard]
      exact le_trans hm_half_ge (by exact_mod_cast Nat.div_le_self m 2)
    have h2 : t0 ≤ (B.card : ℝ) := by
      rw [hBcard]
      exact le_trans hm_half_ge (by exact_mod_cast Nat.div_le_self m 2)
    simpa [hAcard, hBcard] using hreg A B hAU hBU hAB_disj h1 h2
  -- Lower bound on sum of degrees in B and A
  have hsum_deg_B : (173 / 100 : ℝ) * ρ * (m : ℝ) * (m : ℝ) ≤
      (adjCount R B B : ℝ) + (adjCount R A B : ℝ) := by
    have h1 : adjCount R B U' = adjCount R B B + adjCount R A B := by
      rw [← hAB_union, adjCount_union_right R B A B hAB_disj, adjCount_symm R B A, add_comm]
    have h2 : (173 / 100 : ℝ) * ρ * (m : ℝ) * (m : ℝ) ≤ (adjCount R B U' : ℝ) := by
      unfold adjCount
      calc (173 / 100 : ℝ) * ρ * (m : ℝ) * (m : ℝ)
          = ∑ _u ∈ B, (173 / 100 : ℝ) * ρ * (m : ℝ) := by
              rw [Finset.sum_const, hBcard, nsmul_eq_mul]; ring
        _ ≤ ∑ u ∈ B, ((nbrs R u ∩ U').card : ℝ) :=
              Finset.sum_le_sum fun u hu => hdeg u (hBU hu)
        _ = ((∑ u ∈ B, (nbrs R u ∩ U').card : ℕ) : ℝ) := by push_cast; rfl
    have h1r : (adjCount R B U' : ℝ) = (adjCount R B B : ℝ) + (adjCount R A B : ℝ) := by
      exact_mod_cast h1
    linarith
  have hsum_deg_A : (173 / 100 : ℝ) * ρ * (m : ℝ) * (m : ℝ) ≤
      (adjCount R A A : ℝ) + (adjCount R A B : ℝ) := by
    have h1 : adjCount R A U' = adjCount R A A + adjCount R A B := by
      rw [← hAB_union, adjCount_union_right R A A B hAB_disj]
    have h2 : (173 / 100 : ℝ) * ρ * (m : ℝ) * (m : ℝ) ≤ (adjCount R A U' : ℝ) := by
      unfold adjCount
      calc (173 / 100 : ℝ) * ρ * (m : ℝ) * (m : ℝ)
          = ∑ _u ∈ A, (173 / 100 : ℝ) * ρ * (m : ℝ) := by
              rw [Finset.sum_const, hAcard, nsmul_eq_mul]; ring
        _ ≤ ∑ u ∈ A, ((nbrs R u ∩ U').card : ℝ) :=
              Finset.sum_le_sum fun u hu => hdeg u (hAU hu)
        _ = ((∑ u ∈ A, (nbrs R u ∩ U').card : ℕ) : ℝ) := by push_cast; rfl
    have h1r : (adjCount R A U' : ℝ) = (adjCount R A A : ℝ) + (adjCount R A B : ℝ) := by
      exact_mod_cast h1
    linarith
  -- Deduce per-vertex cross-degree lower bounds: d(a, B) ≥ 0.71 ρ m and d(b, A) ≥ 0.71 ρ m
  have hdeg_aB : ∀ a ∈ A, (71 / 100 : ℝ) * ρ * (m : ℝ) ≤ ((nbrs R a ∩ B).card : ℝ) := by
    intro a ha
    have hswap : ∀ b ∈ B,
        ((nbrs R a ∩ A).card : ℝ) + ((nbrs R b ∩ B).card : ℝ) ≤
          ((nbrs R a ∩ B).card : ℝ) + ((nbrs R b ∩ A).card : ℝ) + 2 := by
      intro b hb
      exact_mod_cast maxcut_swap_bound R hAB_union hAB_disj (by omega)
        (fun A' hA' => hAmax A' (by simpa [hAcard] using hA')) ha hb
    have hsum := Finset.sum_le_sum hswap
    simp only [Finset.sum_add_distrib, Finset.sum_const, hBcard, nsmul_eq_mul] at hsum
    have hBB_sum : (∑ b ∈ B, ((nbrs R b ∩ B).card : ℝ)) = (adjCount R B B : ℝ) := by
      unfold adjCount; push_cast; rfl
    have hBA_sum : (∑ b ∈ B, ((nbrs R b ∩ A).card : ℝ)) = (adjCount R A B : ℝ) := by
      rw [adjCount_symm]; unfold adjCount; push_cast; rfl
    rw [hBB_sum, hBA_sum] at hsum
    have hdiff_m : (m : ℝ) * (((nbrs R a ∩ A).card : ℝ) - ((nbrs R a ∩ B).card : ℝ)) ≤
        (30 / 100 : ℝ) * ρ * (m : ℝ) * (m : ℝ) := by
      have h1 : (adjCount R A B : ℝ) - (adjCount R B B : ℝ) ≤
          (29 / 100 : ℝ) * ρ * (m : ℝ) * (m : ℝ) := by linarith
      have h2 : (m : ℝ) * (2 : ℝ) ≤ (1 / 100 : ℝ) * ρ * (m : ℝ) * (m : ℝ) := by
        nlinarith only [hinv_m, hm_pos]
      linarith
    have hdiff : ((nbrs R a ∩ A).card : ℝ) - ((nbrs R a ∩ B).card : ℝ) ≤
        (30 / 100 : ℝ) * ρ * (m : ℝ) := by
      have : (m : ℝ) * (((nbrs R a ∩ A).card : ℝ) - ((nbrs R a ∩ B).card : ℝ)) ≤
          (m : ℝ) * ((30 / 100 : ℝ) * ρ * (m : ℝ)) := by linarith
      exact le_of_mul_le_mul_left this hm_pos
    have ha_tot : (173 / 100 : ℝ) * ρ * (m : ℝ) ≤
        ((nbrs R a ∩ A).card : ℝ) + ((nbrs R a ∩ B).card : ℝ) := by
      have h1 := hdeg a (hAU ha)
      have h2 : (nbrs R a ∩ U').card = (nbrs R a ∩ A).card + (nbrs R a ∩ B).card := by
        rw [← hAB_union, Finset.inter_union_distrib_left]
        exact Finset.card_union_of_disjoint
          (Finset.disjoint_of_subset_left Finset.inter_subset_right
            (Finset.disjoint_of_subset_right Finset.inter_subset_right hAB_disj))
      have h2r : ((nbrs R a ∩ U').card : ℝ) =
          ((nbrs R a ∩ A).card : ℝ) + ((nbrs R a ∩ B).card : ℝ) := by exact_mod_cast h2
      linarith
    linarith
  have hdeg_bA : ∀ b ∈ B, (71 / 100 : ℝ) * ρ * (m : ℝ) ≤ ((nbrs R b ∩ A).card : ℝ) := by
    intro b hb
    have hswap : ∀ a ∈ A,
        ((nbrs R a ∩ A).card : ℝ) + ((nbrs R b ∩ B).card : ℝ) ≤
          ((nbrs R a ∩ B).card : ℝ) + ((nbrs R b ∩ A).card : ℝ) + 2 := by
      intro a ha
      exact_mod_cast maxcut_swap_bound R hAB_union hAB_disj (by omega)
        (fun A' hA' => hAmax A' (by simpa [hAcard] using hA')) ha hb
    have hsum := Finset.sum_le_sum hswap
    simp only [Finset.sum_add_distrib, Finset.sum_const, hAcard, nsmul_eq_mul] at hsum
    have hAA_sum : (∑ a ∈ A, ((nbrs R a ∩ A).card : ℝ)) = (adjCount R A A : ℝ) := by
      unfold adjCount; push_cast; rfl
    have hAB_sum : (∑ a ∈ A, ((nbrs R a ∩ B).card : ℝ)) = (adjCount R A B : ℝ) := by
      unfold adjCount; push_cast; rfl
    rw [hAA_sum, hAB_sum] at hsum
    have hdiff_m : (m : ℝ) * (((nbrs R b ∩ B).card : ℝ) - ((nbrs R b ∩ A).card : ℝ)) ≤
        (30 / 100 : ℝ) * ρ * (m : ℝ) * (m : ℝ) := by
      have h1 : (adjCount R A B : ℝ) - (adjCount R A A : ℝ) ≤
          (29 / 100 : ℝ) * ρ * (m : ℝ) * (m : ℝ) := by linarith
      have h2 : (m : ℝ) * (2 : ℝ) ≤ (1 / 100 : ℝ) * ρ * (m : ℝ) * (m : ℝ) := by
        nlinarith only [hinv_m, hm_pos]
      linarith
    have hdiff : ((nbrs R b ∩ B).card : ℝ) - ((nbrs R b ∩ A).card : ℝ) ≤
        (30 / 100 : ℝ) * ρ * (m : ℝ) := by
      have : (m : ℝ) * (((nbrs R b ∩ B).card : ℝ) - ((nbrs R b ∩ A).card : ℝ)) ≤
          (m : ℝ) * ((30 / 100 : ℝ) * ρ * (m : ℝ)) := by linarith
      exact le_of_mul_le_mul_left this hm_pos
    have hb_tot : (173 / 100 : ℝ) * ρ * (m : ℝ) ≤
        ((nbrs R b ∩ A).card : ℝ) + ((nbrs R b ∩ B).card : ℝ) := by
      have h1 := hdeg b (hBU hb)
      have h2 : (nbrs R b ∩ U').card = (nbrs R b ∩ A).card + (nbrs R b ∩ B).card := by
        rw [← hAB_union, Finset.inter_union_distrib_left]
        exact Finset.card_union_of_disjoint
          (Finset.disjoint_of_subset_left Finset.inter_subset_right
            (Finset.disjoint_of_subset_right Finset.inter_subset_right hAB_disj))
      have h2r : ((nbrs R b ∩ U').card : ℝ) =
          ((nbrs R b ∩ A).card : ℝ) + ((nbrs R b ∩ B).card : ℝ) := by exact_mod_cast h2
      linarith
    linarith
  -- Verify Hall's condition on R[A, B]
  have hhall : ∀ X ⊆ A, X.card ≤ (X.biUnion (fun a => nbrs R a ∩ B)).card := by
    intro X hXA
    by_cases hXe : X = ∅
    · simp [hXe]
    obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hXe
    let NB := X.biUnion (fun a => nbrs R a ∩ B)
    have hNB_B : NB ⊆ B := by
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨a, _, hay⟩
      exact (Finset.mem_inter.mp hay).2
    by_contra hlt
    push_neg at hlt
    have hlt_real : (NB.card : ℝ) < (X.card : ℝ) := by exact_mod_cast hlt
    have hX_gt : (71 / 100 : ℝ) * ρ * (m : ℝ) < (X.card : ℝ) := by
      have h1 : (nbrs R x0 ∩ B).card ≤ NB.card :=
        Finset.card_le_card (Finset.subset_biUnion_of_mem (fun a => nbrs R a ∩ B) hx0)
      have h2 := hdeg_aB x0 (hXA hx0)
      have h1r : ((nbrs R x0 ∩ B).card : ℝ) ≤ (NB.card : ℝ) := by exact_mod_cast h1
      linarith
    let T := B \ NB
    have hT_card : (T.card : ℝ) = (m : ℝ) - (NB.card : ℝ) := by
      have h1 : T.card = B.card - NB.card := Finset.card_sdiff hNB_B
      have hle : NB.card ≤ B.card := Finset.card_le_card hNB_B
      rw [h1, Nat.cast_sub hle, hBcard]
    have hXT_zero : adjCount R X T = 0 := by
      unfold adjCount
      refine Finset.sum_eq_zero fun a ha => Finset.card_eq_zero.mpr ?_
      rw [Finset.eq_empty_iff_forall_not_mem]
      intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyR, hyT⟩
      rcases Finset.mem_sdiff.mp hyT with ⟨hyB, hyNB⟩
      exact hyNB (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_inter.mpr ⟨hyR, hyB⟩⟩)
    by_cases hX_half : (X.card : ℝ) ≤ (m : ℝ) / 2
    · -- Case: 0.71 ρ m < |X| ≤ m / 2
      have hX_t0 : t0 ≤ (X.card : ℝ) := by linarith
      have hXB_ge : (71 / 100 : ℝ) * ρ * (m : ℝ) * (X.card : ℝ) ≤ (adjCount R X B : ℝ) := by
        unfold adjCount
        calc (71 / 100 : ℝ) * ρ * (m : ℝ) * (X.card : ℝ)
            = ∑ _a ∈ X, (71 / 100 : ℝ) * ρ * (m : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ a ∈ X, ((nbrs R a ∩ B).card : ℝ) :=
                Finset.sum_le_sum fun a ha => hdeg_aB a (hXA ha)
          _ = ((∑ a ∈ X, (nbrs R a ∩ B).card : ℕ) : ℝ) := by push_cast; rfl
      have hXB_eq : adjCount R X B = adjCount R X NB := by
        have h1 : B = NB ∪ T := (Finset.union_sdiff_of_subset hNB_B).symm
        rw [h1, adjCount_union_right R X NB T Finset.disjoint_sdiff, hXT_zero, add_zero]
      have hXNB_le : (adjCount R X NB : ℝ) ≤ (505 / 1000 : ℝ) * ρ * (m : ℝ) * (X.card : ℝ) := by
        by_cases hNB_t0 : t0 ≤ (NB.card : ℝ)
        · have h1 := hreg X NB (Finset.Subset.trans hXA hAU) (Finset.Subset.trans hNB_B hBU)
            (Finset.disjoint_of_subset_left hXA (Finset.disjoint_of_subset_right hNB_B hAB_disj))
            hX_t0 hNB_t0
          have h2 : (101 / 100 : ℝ) * ρ * (X.card : ℝ) * (NB.card : ℝ) ≤
              (101 / 100 : ℝ) * ρ * (X.card : ℝ) * ((m : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_left (by linarith)
            positivity
          linarith
        · push_neg at hNB_t0
          have h1 : (adjCount R X NB : ℝ) ≤ (X.card : ℝ) * (NB.card : ℝ) := by
            exact_mod_cast adjCount_le_card_mul R X NB
          have h2 : (X.card : ℝ) * (NB.card : ℝ) ≤ (X.card : ℝ) * ((1 / 2 : ℝ) * ρ * (m : ℝ)) := by
            apply mul_le_mul_of_nonneg_left (by linarith)
            exact Nat.cast_nonneg _
          linarith
      have hX_pos : (0 : ℝ) < (X.card : ℝ) := by linarith
      have hρmX : (0 : ℝ) < ρ * (m : ℝ) * (X.card : ℝ) := by positivity
      have : (71 / 100 : ℝ) * ρ * (m : ℝ) * (X.card : ℝ) ≤
          (505 / 1000 : ℝ) * ρ * (m : ℝ) * (X.card : ℝ) := by
        rw [hXB_eq] at hXB_ge; linarith
      nlinarith only [this, hρmX]
    · push_neg at hX_half
      -- Case: |X| > m / 2
      have hT_gt_AX : ((A \ X).card : ℝ) < (T.card : ℝ) := by
        have hAX_card : ((A \ X).card : ℝ) = (m : ℝ) - (X.card : ℝ) := by
          rw [Finset.card_sdiff hXA, Nat.cast_sub (Finset.card_le_card hXA), hAcard]
        linarith
      have hT_nonempty : T.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hTe
        have : (T.card : ℝ) = 0 := by simp [hTe]
        have : (0 : ℝ) ≤ ((A \ X).card : ℝ) := Nat.cast_nonneg _
        linarith
      obtain ⟨t0v, ht0v⟩ := hT_nonempty
      have hAX_ge : (71 / 100 : ℝ) * ρ * (m : ℝ) ≤ ((A \ X).card : ℝ) := by
        have hsub : nbrs R t0v ∩ A ⊆ A \ X := by
          intro a ha
          rcases Finset.mem_inter.mp ha with ⟨haR, haA⟩
          refine Finset.mem_sdiff.mpr ⟨haA, fun haX => ?_⟩
          have htNB : t0v ∈ NB := Finset.mem_biUnion.mpr
            ⟨a, haX, Finset.mem_inter.mpr ⟨mem_nbrs_symm R haR, (Finset.mem_sdiff.mp ht0v).1⟩⟩
          exact (Finset.mem_sdiff.mp ht0v).2 htNB
        have h1 : ((nbrs R t0v ∩ A).card : ℝ) ≤ ((A \ X).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        exact le_trans (hdeg_bA t0v (Finset.mem_sdiff.mp ht0v).1) h1
      have hT_t0 : t0 ≤ (T.card : ℝ) := by linarith
      have hAX_lt_half : ((A \ X).card : ℝ) < (m : ℝ) / 2 := by
        have hAX_card : ((A \ X).card : ℝ) = (m : ℝ) - (X.card : ℝ) := by
          rw [Finset.card_sdiff hXA, Nat.cast_sub (Finset.card_le_card hXA), hAcard]
        linarith
      have hAT_ge : (71 / 100 : ℝ) * ρ * (m : ℝ) * (T.card : ℝ) ≤ (adjCount R A T : ℝ) := by
        rw [adjCount_symm]
        unfold adjCount
        calc (71 / 100 : ℝ) * ρ * (m : ℝ) * (T.card : ℝ)
            = ∑ _t ∈ T, (71 / 100 : ℝ) * ρ * (m : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ t ∈ T, ((nbrs R t ∩ A).card : ℝ) :=
                Finset.sum_le_sum fun t ht => hdeg_bA t (Finset.mem_sdiff.mp ht).1
          _ = ((∑ t ∈ T, (nbrs R t ∩ A).card : ℕ) : ℝ) := by push_cast; rfl
      have hAT_eq : adjCount R A T = adjCount R (A \ X) T := by
        rw [adjCount_symm R A T, adjCount_symm R (A \ X) T]
        have h1 : A = X ∪ (A \ X) := (Finset.union_sdiff_of_subset hXA).symm
        conv_lhs => rw [h1]
        rw [adjCount_union_right R T X (A \ X) Finset.disjoint_sdiff,
            adjCount_symm R T X, hXT_zero, zero_add]
      have hAXT_le : (adjCount R (A \ X) T : ℝ) ≤ (505 / 1000 : ℝ) * ρ * (m : ℝ) * (T.card : ℝ) := by
        by_cases hAX_t0 : t0 ≤ ((A \ X).card : ℝ)
        · have h1 := hreg (A \ X) T (Finset.Subset.trans Finset.sdiff_subset hAU)
            (Finset.Subset.trans Finset.sdiff_subset hBU)
            (Finset.disjoint_of_subset_left Finset.sdiff_subset
              (Finset.disjoint_of_subset_right Finset.sdiff_subset hAB_disj))
            hAX_t0 hT_t0
          have h2 : (101 / 100 : ℝ) * ρ * ((A \ X).card : ℝ) * (T.card : ℝ) ≤
              (101 / 100 : ℝ) * ρ * ((m : ℝ) / 2) * (T.card : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            apply mul_le_mul_of_nonneg_left (le_of_lt hAX_lt_half)
            positivity
          linarith
        · push_neg at hAX_t0
          have h1 : (adjCount R (A \ X) T : ℝ) ≤ ((A \ X).card : ℝ) * (T.card : ℝ) := by
            exact_mod_cast adjCount_le_card_mul R (A \ X) T
          have h2 : ((A \ X).card : ℝ) * (T.card : ℝ) ≤ ((1 / 2 : ℝ) * ρ * (m : ℝ)) * (T.card : ℝ) := by
            apply mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
          linarith
      have hT_pos : (0 : ℝ) < (T.card : ℝ) := by linarith
      have hρmT : (0 : ℝ) < ρ * (m : ℝ) * (T.card : ℝ) := by positivity
      have : (71 / 100 : ℝ) * ρ * (m : ℝ) * (T.card : ℝ) ≤
          (505 / 1000 : ℝ) * ρ * (m : ℝ) * (T.card : ℝ) := by
        rw [hAT_eq] at hAT_ge; linarith
      nlinarith only [this, hρmT]
  -- Convert Hall's matching into a perfect matching on U'
  obtain ⟨M, hMR, hMmatch, _, _, hMAB_eq⟩ := matching_of_hall R hAB_disj hhall
  exact ⟨M, hMR, hMmatch, hAB_union ▸ hMAB_eq (by omega)⟩

omit [Fintype V] in
private lemma multiGraphPart_val (H : Finset (Finset V)) :
    multiGraphPart H.val = graphPart H := by
  ext e
  simp [multiGraphPart, graphPart]

private lemma nbrs_card_eq_finsetDeg (G : Finset (Finset V))
    (hcard2 : ∀ e ∈ G, e.card = 2) (u : V) :
    (nbrs G u).card = finsetDeg G u := by
  unfold finsetDeg
  refine Finset.card_bij (fun w _ => ({u, w} : Finset V)) ?_ ?_ ?_
  · intro w hw
    rw [mem_nbrs_iff] at hw
    exact Finset.mem_filter.mpr ⟨hw.2, Finset.mem_insert_self u {w}⟩
  · intro w1 hw1 w2 hw2 heq
    dsimp only at heq
    rw [mem_nbrs_iff] at hw1 hw2
    have h1 : w1 ∈ ({u, w2} : Finset V) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w1)
    rcases Finset.mem_insert.mp h1 with h | h
    · exact (hw1.1 h).elim
    · exact Finset.mem_singleton.mp h
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, hue⟩
    have hc := hcard2 e heG
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    rcases Finset.mem_insert.mp hue with rfl | hb
    · refine ⟨b, ?_, rfl⟩
      rw [mem_nbrs_iff]
      exact ⟨hab.symm, heG⟩
    · rcases Finset.mem_singleton.mp hb with rfl
      refine ⟨a, ?_, Finset.pair_comm u a⟩
      rw [mem_nbrs_iff]
      exact ⟨hab, by simpa [Finset.pair_comm] using heG⟩

private lemma nbrs_incidentSubgraph_eq (G : Finset (Finset V)) (U : Finset V) {u : V} (hu : u ∈ U) :
    nbrs (incidentSubgraph G U) u = nbrs G u := by
  ext w
  simp only [mem_nbrs_iff, incidentSubgraph, Finset.mem_filter]
  constructor
  · rintro ⟨hne, hG, _⟩; exact ⟨hne, hG⟩
  · rintro ⟨hne, hG⟩
    exact ⟨hne, hG, ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u {w}, hu⟩⟩⟩

private lemma nbrs_G'_inter_ge (G : Finset (Finset V)) (hcard2 : ∀ e ∈ G, e.card = 2)
    (ε : ℝ) (n : ℕ) (hn : Fintype.card V = n) {u : V}
    (hu : u ∈ highDegVerts G ε n) (X : Finset V) :
    (X.card : ℝ) - ε * (n : ℝ) ≤
      ((nbrs (incidentSubgraph G (highDegVerts G ε n)) u ∩ X).card : ℝ) := by
  rw [nbrs_incidentSubgraph_eq G (highDegVerts G ε n) hu]
  have hdeg : (1 - ε) * (n : ℝ) ≤ ((nbrs G u).card : ℝ) := by
    rw [nbrs_card_eq_finsetDeg G hcard2 u]
    exact (Finset.mem_filter.mp hu).2
  have hX_split : X.card = (nbrs G u ∩ X).card + (X \ nbrs G u).card := by
    have h := Finset.card_sdiff_add_card_inter X (nbrs G u)
    rw [Finset.inter_comm] at h
    omega
  have hsdiff_le : (X \ nbrs G u).card ≤ n - (nbrs G u).card := by
    have hsub : X \ nbrs G u ⊆ Finset.univ \ nbrs G u :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ X) (Finset.Subset.refl _)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, hn] at hcard
    exact hcard
  have hle_n : (nbrs G u).card ≤ n := by
    calc (nbrs G u).card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by rw [Finset.card_univ, hn]
  have hX_real : (X.card : ℝ) = ((nbrs G u ∩ X).card : ℝ) + ((X \ nbrs G u).card : ℝ) := by
    exact_mod_cast hX_split
  have hsdiff_real : ((X \ nbrs G u).card : ℝ) ≤ (n : ℝ) - ((nbrs G u).card : ℝ) := by
    have h1 : ((X \ nbrs G u).card : ℝ) ≤ ((n - (nbrs G u).card : ℕ) : ℝ) := by
      exact_mod_cast hsdiff_le
    rw [Nat.cast_sub hle_n] at h1
    exact h1
  linarith

/-- Unified consequences of `IsAbsorbableBySmall` or `IsAbsorbableByTyp ∧ ¬IsDifficult`
for a matching `M` and reservoir `R`. -/
private lemma absorb_properties {ρ ε γ κ ξ : ℝ} {n : ℕ}
    (hρ : 0 < ρ) (hρ_le : ρ ≤ 1 / 100) (hε : 0 < ε) (hε_le : ε ≤ 1 / 100)
    (hγ : 0 < γ) (hγ_le : γ ≤ ρ * ε / 1000)
    (hξ_le : ξ ≤ ρ * ε / 1000) (hn : Fintype.card V = n)
    {H R M : Finset (Finset V)} {S : Finset V}
    (habs : IsAbsorbableBySmall ρ ε γ κ ξ H.val M R S ∨
      (IsAbsorbableByTyp ρ ε γ κ ξ H.val M R S ∧ ¬ IsDifficult ε H M)) :
    let G := graphPart H
    let U := highDegVerts G ε n
    let U_i := U \ vertsOf M
    let W_i := (Finset.univ \ U) \ vertsOf M
    Disjoint M R ∧
    ((vertsOf M ∩ U).card : ℝ) ≤ ε * (n : ℝ) ∧
    (∀ u ∈ U_i, ρ * ((U_i.card : ℝ) - ε * (n : ℝ)) - 11 * γ * (n : ℝ) ≤
      ((nbrs R u ∩ U_i).card : ℝ)) ∧
    (∀ u ∈ U_i, ρ * ((W_i.card : ℝ) - ε * (n : ℝ)) - 11 * γ * (n : ℝ) ≤
      ((nbrs R u ∩ W_i).card : ℝ)) ∧
    (∀ A B : Finset V, Disjoint A B →
      ξ * (n : ℝ) ≤ (A.card : ℝ) → ξ * (n : ℝ) ≤ (B.card : ℝ) →
      (adjCount R A B : ℝ) ≤ (101 / 100 : ℝ) * ρ * (A.card : ℝ) * (B.card : ℝ)) ∧
    (2 ≤ (Finset.univ \ U).card →
      (1 / 4 : ℝ) * ((Finset.univ \ U).card : ℝ) - γ * (n : ℝ) ≤ (W_i.card : ℝ)) := by
  intro G U U_i W_i
  have hcard2_G : ∀ e ∈ G, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  have hreg_of_abs : ∀ Fam, IsAbsorber ρ (10 * γ) ξ ε H.val Fam R →
      ∀ A B : Finset V, Disjoint A B →
        ξ * (n : ℝ) ≤ (A.card : ℝ) → ξ * (n : ℝ) ≤ (B.card : ℝ) →
        (adjCount R A B : ℝ) ≤ (101 / 100 : ℝ) * ρ * (A.card : ℝ) * (B.card : ℝ) := by
    intro Fam hAbs A B hdisj hA hB
    rcases hAbs with ⟨hRG', _, hUR⟩
    rw [multiGraphPart_val, hn] at hRG' hUR
    have hcard2_G' : ∀ e ∈ incidentSubgraph G U, e.card = 2 :=
      fun e he => hcard2_G e (Finset.mem_filter.mp he).1
    have hcard2_R : ∀ e ∈ R, e.card = 2 := fun e he => hcard2_G' e (hRG' he)
    have h1 := hUR A B hdisj (by simpa [hn] using hA) (by simpa [hn] using hB)
    have h2 : adjCount R A B = (crossEdges (incidentSubgraph G U) A B ∩ R).card :=
      adjCount_eq_crossEdges_card hRG' hcard2_R hdisj
    have h3 : (crossEdges (incidentSubgraph G U) A B).card ≤ A.card * B.card :=
      crossEdges_card_le (incidentSubgraph G U) hcard2_G' hdisj
    have h3r : ((crossEdges (incidentSubgraph G U) A B).card : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
      exact_mod_cast h3
    rw [← h2] at h1
    have hξρ : ξ ≤ (1 / 100 : ℝ) * ρ := by
      nlinarith only [hξ_le, hε_le, hρ]
    have hAB_nonneg : (0 : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by positivity
    nlinarith only [h1, h3r, hρ, hξρ, hAB_nonneg]
  rcases habs with hSmall | ⟨hTyp, hNotDiff⟩
  · -- Case Small
    rcases hSmall with ⟨⟨Fam, hUFam, _, hAbs⟩, ⟨_, hDisjMR⟩, hMcard⟩
    rw [multiGraphPart_val, hn] at hUFam
    rw [hn] at hMcard
    have hreg := hreg_of_abs Fam hAbs
    rcases hAbs with ⟨hRG', hTypR, _⟩
    rw [multiGraphPart_val, hn] at hRG' hTypR
    have hMU : ((vertsOf M ∩ U).card : ℝ) ≤ ε * (n : ℝ) := by
      have h1 : ((vertsOf M ∩ U).card : ℝ) ≤ ((vertsOf M).card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      have h2 : γ * (n : ℝ) ≤ ε * (n : ℝ) := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hγ_ε : γ ≤ ε := by nlinarith only [hγ_le, hρ_le, hε]
        exact mul_le_mul_of_nonneg_right hγ_ε hn0
      linarith
    refine ⟨hDisjMR, hMU, ?_, ?_, hreg, ?_⟩
    · intro u hu
      have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
      have h1 := (hTypR U hUFam u).1
      rw [hn] at h1
      have h1' : ρ * ((nbrs (incidentSubgraph G U) u ∩ U).card : ℝ) - 10 * γ * (n : ℝ) ≤
          ((nbrs R u ∩ U).card : ℝ) := by
        have := (abs_le.mp h1).1; linarith
      have h2 := nbrs_G'_inter_ge G hcard2_G ε n hn huU U
      have h3 : (nbrs R u ∩ U).card ≤ (nbrs R u ∩ U_i).card + (vertsOf M).card := by
        have hsub : nbrs R u ∩ U ⊆ (nbrs R u ∩ U_i) ∪ vertsOf M := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxR, hxU⟩
          by_cases hxM : x ∈ vertsOf M
          · exact Finset.mem_union_right _ hxM
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxR, Finset.mem_sdiff.mpr ⟨hxU, hxM⟩⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h3r : ((nbrs R u ∩ U).card : ℝ) ≤ ((nbrs R u ∩ U_i).card : ℝ) + ((vertsOf M).card : ℝ) := by
        exact_mod_cast h3
      have hUi_le : (U_i.card : ℝ) ≤ (U.card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      nlinarith only [h1', h2, h3r, hMcard, hUi_le, hρ]
    · intro u hu
      have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
      have h1 := (hTypR U hUFam u).2
      rw [hn] at h1
      have h1' : ρ * ((nbrs (incidentSubgraph G U) u \ U).card : ℝ) - 10 * γ * (n : ℝ) ≤
          ((nbrs R u \ U).card : ℝ) := by
        have := (abs_le.mp h1).1; linarith
      have hG'eq : nbrs (incidentSubgraph G U) u \ U =
          nbrs (incidentSubgraph G U) u ∩ (Finset.univ \ U) := by
        ext x; simp [Finset.mem_sdiff, Finset.mem_inter]
      rw [hG'eq] at h1'
      have h2 := nbrs_G'_inter_ge G hcard2_G ε n hn huU (Finset.univ \ U)
      have h3 : (nbrs R u \ U).card ≤ (nbrs R u ∩ W_i).card + (vertsOf M).card := by
        have hsub : nbrs R u \ U ⊆ (nbrs R u ∩ W_i) ∪ vertsOf M := by
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxR, hxU⟩
          by_cases hxM : x ∈ vertsOf M
          · exact Finset.mem_union_right _ hxM
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
              ⟨hxR, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩, hxM⟩⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h3r : ((nbrs R u \ U).card : ℝ) ≤ ((nbrs R u ∩ W_i).card : ℝ) + ((vertsOf M).card : ℝ) := by
        exact_mod_cast h3
      have hWi_le : (W_i.card : ℝ) ≤ ((Finset.univ \ U).card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      nlinarith only [h1', h2, h3r, hMcard, hWi_le, hρ]
    · intro _
      have h1 : (Finset.univ \ U).card ≤ W_i.card + (vertsOf M).card := by
        have hsub : Finset.univ \ U ⊆ W_i ∪ vertsOf M := by
          intro x hx
          by_cases hxM : x ∈ vertsOf M
          · exact Finset.mem_union_right _ hxM
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxM⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h1r : ((Finset.univ \ U).card : ℝ) ≤ (W_i.card : ℝ) + ((vertsOf M).card : ℝ) := by
        exact_mod_cast h1
      have hVU_nonneg : (0 : ℝ) ≤ ((Finset.univ \ U).card : ℝ) := Nat.cast_nonneg _
      linarith
  · -- Case Typ ∧ ¬Difficult
    rcases hTyp with ⟨⟨Fam, _, _, hUunM, hUsdiffM, hAbs⟩, ⟨_, hDisjMR⟩, hMU⟩
    rw [multiGraphPart_val, hn] at hUunM hUsdiffM hMU
    have hreg := hreg_of_abs Fam hAbs
    rcases hAbs with ⟨hRG', hTypR, _⟩
    rw [multiGraphPart_val, hn] at hRG' hTypR
    refine ⟨hDisjMR, hMU, ?_, ?_, hreg, ?_⟩
    · intro u hu
      have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
      have h1 := (hTypR U_i hUsdiffM u).1
      rw [hn] at h1
      have h1' : ρ * ((nbrs (incidentSubgraph G U) u ∩ U_i).card : ℝ) - 10 * γ * (n : ℝ) ≤
          ((nbrs R u ∩ U_i).card : ℝ) := by
        have := (abs_le.mp h1).1; linarith
      have h2 := nbrs_G'_inter_ge G hcard2_G ε n hn huU U_i
      have hγn : (0 : ℝ) ≤ γ * (n : ℝ) := by positivity
      nlinarith only [h1', h2, hρ, hγn]
    · intro u hu
      have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
      have h1 := (hTypR (U ∪ vertsOf M) hUunM u).2
      rw [hn] at h1
      have hReq : nbrs R u \ (U ∪ vertsOf M) = nbrs R u ∩ W_i := by
        ext x; simp [W_i, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
      have hG'eq : nbrs (incidentSubgraph G U) u \ (U ∪ vertsOf M) =
          nbrs (incidentSubgraph G U) u ∩ W_i := by
        ext x; simp [W_i, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
      rw [hReq, hG'eq] at h1
      have h1' : ρ * ((nbrs (incidentSubgraph G U) u ∩ W_i).card : ℝ) - 10 * γ * (n : ℝ) ≤
          ((nbrs R u ∩ W_i).card : ℝ) := by
        have := (abs_le.mp h1).1; linarith
      have h2 := nbrs_G'_inter_ge G hcard2_G ε n hn huU W_i
      have hγn : (0 : ℝ) ≤ γ * (n : ℝ) := by positivity
      nlinarith only [h1', h2, hρ, hγn]
    · intro hVU2
      unfold IsDifficult at hNotDiff
      rw [hn] at hNotDiff
      have hlt : ((vertsOf M ∩ (Finset.univ \ U)).card : ℝ) <
          (3 : ℝ) / 4 * ((Finset.univ \ U).card : ℝ) := by
        by_contra hge
        push_neg at hge
        exact hNotDiff ⟨hVU2, hge⟩
      have hsplit : (Finset.univ \ U).card =
          W_i.card + (vertsOf M ∩ (Finset.univ \ U)).card := by
        have h := Finset.card_sdiff_add_card_inter (Finset.univ \ U) (vertsOf M)
        rw [Finset.inter_comm] at h
        change W_i.card + (vertsOf M ∩ (Finset.univ \ U)).card = (Finset.univ \ U).card at h
        exact h.symm
      have hsplit_r : ((Finset.univ \ U).card : ℝ) =
          (W_i.card : ℝ) + ((vertsOf M ∩ (Finset.univ \ U)).card : ℝ) := by
        exact_mod_cast hsplit
      have hγn : (0 : ℝ) ≤ γ * (n : ℝ) := by positivity
      linarith

/-- Case 1 (`|U| ≤ 10 ε n`): match all of `U_i` into `W_i` using Hall's theorem. -/
private lemma small_U_matching (R_i : Finset (Finset V)) (U_i W_i : Finset V)
    (ρ ε ξ : ℝ) (n : ℕ) (hρ : 0 < ρ) (hε_le : ε ≤ 1 / 100) (hξ_le : ξ ≤ ρ * ε / 1000)
    (hn_pos : 0 < n) (hdisj : Disjoint U_i W_i)
    (hU_le : (U_i.card : ℝ) ≤ 10 * ε * (n : ℝ))
    (hdeg : ∀ u ∈ U_i, (19 / 100 : ℝ) * ρ * (n : ℝ) ≤ ((nbrs R_i u ∩ W_i).card : ℝ))
    (hreg : ∀ A B : Finset V, Disjoint A B →
      ξ * (n : ℝ) ≤ (A.card : ℝ) → ξ * (n : ℝ) ≤ (B.card : ℝ) →
      (adjCount R_i A B : ℝ) ≤ (101 / 100 : ℝ) * ρ * (A.card : ℝ) * (B.card : ℝ)) :
    ∃ M : Finset (Finset V), M ⊆ R_i ∧ IsMatching M ∧ U_i ⊆ vertsOf M ∧ vertsOf M ⊆ U_i ∪ W_i := by
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hhall : ∀ X ⊆ U_i, X.card ≤ (X.biUnion (fun u => nbrs R_i u ∩ W_i)).card := by
    intro X hXU
    by_cases hXe : X = ∅
    · simp [hXe]
    obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hXe
    let NB := X.biUnion (fun u => nbrs R_i u ∩ W_i)
    have hNB_W : NB ⊆ W_i := by
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨u, _, huy⟩
      exact (Finset.mem_inter.mp huy).2
    by_contra hlt
    push_neg at hlt
    have hlt_r : (NB.card : ℝ) < (X.card : ℝ) := by exact_mod_cast hlt
    have hNB_ge : (19 / 100 : ℝ) * ρ * (n : ℝ) ≤ (NB.card : ℝ) := by
      have h1 : (nbrs R_i x0 ∩ W_i).card ≤ NB.card :=
        Finset.card_le_card (Finset.subset_biUnion_of_mem (fun u => nbrs R_i u ∩ W_i) hx0)
      have h1r : ((nbrs R_i x0 ∩ W_i).card : ℝ) ≤ (NB.card : ℝ) := by exact_mod_cast h1
      exact le_trans (hdeg x0 (hXU hx0)) h1r
    have hξ_small : ξ * (n : ℝ) ≤ (19 / 100 : ℝ) * ρ * (n : ℝ) := by
      have hξρ : ξ ≤ (19 / 100 : ℝ) * ρ := by nlinarith only [hξ_le, hε_le, hρ]
      exact mul_le_mul_of_nonneg_right hξρ (le_of_lt hn_r)
    have hNB_ξ : ξ * (n : ℝ) ≤ (NB.card : ℝ) := le_trans hξ_small hNB_ge
    have hX_ξ : ξ * (n : ℝ) ≤ (X.card : ℝ) := le_trans hNB_ξ (le_of_lt hlt_r)
    have hXNB_ge : (19 / 100 : ℝ) * ρ * (n : ℝ) * (X.card : ℝ) ≤ (adjCount R_i X NB : ℝ) := by
      have heq : adjCount R_i X NB = adjCount R_i X W_i := by
        unfold adjCount
        refine Finset.sum_congr rfl fun u hu => ?_
        congr 1; ext w
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, hNB_W h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_inter.mpr ⟨h1, h2⟩⟩⟩
      rw [heq]; unfold adjCount
      calc (19 / 100 : ℝ) * ρ * (n : ℝ) * (X.card : ℝ)
          = ∑ _u ∈ X, (19 / 100 : ℝ) * ρ * (n : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ u ∈ X, ((nbrs R_i u ∩ W_i).card : ℝ) :=
              Finset.sum_le_sum fun u hu => hdeg u (hXU hu)
        _ = ((∑ u ∈ X, (nbrs R_i u ∩ W_i).card : ℕ) : ℝ) := by push_cast; rfl
    have hXNB_le : (adjCount R_i X NB : ℝ) ≤ (101 / 100 : ℝ) * ρ * (X.card : ℝ) * (NB.card : ℝ) :=
      hreg X NB (Finset.disjoint_of_subset_left hXU (Finset.disjoint_of_subset_right hNB_W hdisj))
        hX_ξ hNB_ξ
    have hX_le : (X.card : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) := by
      have h1 : (X.card : ℝ) ≤ (U_i.card : ℝ) := by exact_mod_cast Finset.card_le_card hXU
      nlinarith only [h1, hU_le, hε_le, hn_r]
    have hX_pos : (0 : ℝ) < (X.card : ℝ) := by
      have : 0 < X.card := Finset.card_pos.mpr ⟨x0, hx0⟩
      exact_mod_cast this
    have hρX_pos : (0 : ℝ) < ρ * (X.card : ℝ) := mul_pos hρ hX_pos
    have hnb_lb : (19 / 100 : ℝ) * (n : ℝ) ≤ (101 / 100 : ℝ) * (NB.card : ℝ) := by
      have : (ρ * (X.card : ℝ)) * ((19 / 100 : ℝ) * (n : ℝ)) ≤
          (ρ * (X.card : ℝ)) * ((101 / 100 : ℝ) * (NB.card : ℝ)) := by
        nlinarith only [hXNB_ge, hXNB_le]
      exact le_of_mul_le_mul_left this hρX_pos
    nlinarith only [hnb_lb, hlt_r, hX_le, hn_r]
  obtain ⟨M, hMR, hMmatch, hUM, hMUW, _⟩ := matching_of_hall R_i hdisj hhall
  exact ⟨M, hMR, hMmatch, hUM, hMUW⟩

omit [Fintype V] in
/-- Union of two vertex-disjoint matchings is a matching. -/
private lemma isMatching_union {M1 M2 : Finset (Finset V)}
    (h1 : IsMatching M1) (h2 : IsMatching M2)
    (hdisj : Disjoint (vertsOf M1) (vertsOf M2)) :
    IsMatching (M1 ∪ M2) := by
  intro e he f hf hne
  rcases Finset.mem_union.mp he with he1 | he2 <;>
  rcases Finset.mem_union.mp hf with hf1 | hf2
  · exact h1 e he1 f hf1 hne
  · exact Finset.disjoint_of_subset_left (Finset.subset_biUnion_of_mem id he1)
      (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem id hf2) hdisj)
  · exact (Finset.disjoint_of_subset_left (Finset.subset_biUnion_of_mem id hf1)
      (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem id he2) hdisj)).symm
  · exact h2 e he2 f hf2 hne

omit [Fintype V] in
private lemma vertsOf_union (M1 M2 : Finset (Finset V)) :
    vertsOf (M1 ∪ M2) = vertsOf M1 ∪ vertsOf M2 := by
  ext x
  simp only [vertsOf, Finset.mem_biUnion, Finset.mem_union, id_eq]
  constructor
  · rintro ⟨a, ha1 | ha2, hxa⟩
    · exact Or.inl ⟨a, ha1, hxa⟩
    · exact Or.inr ⟨a, ha2, hxa⟩
  · rintro (⟨a, ha1, hxa⟩ | ⟨a, ha2, hxa⟩)
    · exact ⟨a, Or.inl ha1, hxa⟩
    · exact ⟨a, Or.inr ha2, hxa⟩

set_option maxHeartbeats 600000 in
/-- Single-step extension of one matching `N_i` using available reservoir `R_i = R \ used`. -/
private lemma step_extend {ρ ε γ κ ξ : ℝ} {n : ℕ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) (hρ : 0 < ρ) (hρ_le : ρ ≤ 1 / 100)
    (hγ : 0 < γ) (hγ_le : γ ≤ ρ * ε / 1000) (hξ : 0 < ξ) (hξ_le : ξ ≤ ρ * ε / 1000)
    (hn : Fintype.card V = n) (hn_ge : 100 ≤ n) (hn_inv : (1000 : ℝ) ≤ ρ * ε * (n : ℝ))
    {H R used M_cur : Finset (Finset V)} {S D : Finset V}
    (hS_sub : S ⊆ highDegVerts (graphPart H) ε n)
    (hS_card : (1 - 10 * ε) * (n : ℝ) < ((highDegVerts (graphPart H) ε n).card : ℝ) →
      (γ + ε) * (n : ℝ) < (S.card : ℝ))
    (hD_card : (D.card : ℝ) ≤ γ * (n : ℝ))
    (hused_deg : ∀ v : V, ((nbrs used v).card : ℝ) ≤ γ * (n : ℝ))
    (habs : IsAbsorbableBySmall ρ ε γ κ ξ H.val M_cur R S ∨
      (IsAbsorbableByTyp ρ ε γ κ ξ H.val M_cur R S ∧ ¬ IsDifficult ε H M_cur)) :
    let U := highDegVerts (graphPart H) ε n
    ∃ (M_add : Finset (Finset V)) (d_opt : Option V),
      M_add ⊆ R \ used ∧
      IsMatching M_add ∧
      Disjoint (vertsOf M_cur) (vertsOf M_add) ∧
      (if (U.card : ℝ) ≤ (1 - 10 * ε) * (n : ℝ) then
        U ⊆ vertsOf M_cur ∪ vertsOf M_add ∧ d_opt = none
      else
        match d_opt with
        | none => U ⊆ vertsOf M_cur ∪ vertsOf M_add
        | some s => s ∈ S ∧ s ∉ D ∧ U \ (vertsOf M_cur ∪ vertsOf M_add) = {s}) := by
  intro U
  let U_i := U \ vertsOf M_cur
  let W_i := (Finset.univ \ U) \ vertsOf M_cur
  let R_i := R \ used
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hdisj_UW : Disjoint U_i W_i :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.disjoint_sdiff)
  have hprops := absorb_properties hρ hρ_le hε hε_le hγ hγ_le hξ_le hn habs
  rcases hprops with ⟨_, hMU, hdegU_R, hdegW_R, hreg_R, hWi_lb⟩
  -- Degree lower bounds in R_i = R \ used
  have hdegU_Ri : ∀ u ∈ U_i,
      ρ * ((U_i.card : ℝ) - ε * (n : ℝ)) - 12 * γ * (n : ℝ) ≤ ((nbrs R_i u ∩ U_i).card : ℝ) := by
    intro u hu
    have h1 := hdegU_R u hu
    have h2 : ((nbrs R u ∩ U_i).card : ℝ) ≤
        ((nbrs R_i u ∩ U_i).card : ℝ) + ((nbrs used u).card : ℝ) := by
      exact_mod_cast nbrs_sdiff_card R used u U_i
    have h3 := hused_deg u
    linarith
  have hdegW_Ri : ∀ u ∈ U_i,
      ρ * ((W_i.card : ℝ) - ε * (n : ℝ)) - 12 * γ * (n : ℝ) ≤ ((nbrs R_i u ∩ W_i).card : ℝ) := by
    intro u hu
    have h1 := hdegW_R u hu
    have h2 : ((nbrs R u ∩ W_i).card : ℝ) ≤
        ((nbrs R_i u ∩ W_i).card : ℝ) + ((nbrs used u).card : ℝ) := by
      exact_mod_cast nbrs_sdiff_card R used u W_i
    have h3 := hused_deg u
    linarith
  have hreg_Ri : ∀ A B : Finset V, Disjoint A B →
      ξ * (n : ℝ) ≤ (A.card : ℝ) → ξ * (n : ℝ) ≤ (B.card : ℝ) →
      (adjCount R_i A B : ℝ) ≤ (101 / 100 : ℝ) * ρ * (A.card : ℝ) * (B.card : ℝ) := by
    intro A B hd hA hB
    have hmono : (adjCount R_i A B : ℝ) ≤ (adjCount R A B : ℝ) := by
      exact_mod_cast adjCount_mono_R Finset.sdiff_subset A B
    exact le_trans hmono (hreg_R A B hd hA hB)
  have hdisj_verts_UW : ∀ M : Finset (Finset V), vertsOf M ⊆ U_i ∪ W_i →
      Disjoint (vertsOf M_cur) (vertsOf M) := by
    intro M hsub
    refine Finset.disjoint_right.mpr fun x hxM hxCur => ?_
    rcases Finset.mem_union.mp (hsub hxM) with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).2 hxCur
    · exact (Finset.mem_sdiff.mp h2).2 hxCur
  have hVU_card : ((Finset.univ \ U).card : ℝ) = (n : ℝ) - (U.card : ℝ) := by
    rw [Finset.card_sdiff (Finset.subset_univ U),
      Nat.cast_sub (Finset.card_le_card (Finset.subset_univ U)), Finset.card_univ, hn]
  by_cases hU_small : (U.card : ℝ) ≤ 10 * ε * (n : ℝ)
  · -- Case 1: |U| ≤ 10 ε n (automatically ≤ (1 - 10 ε) n since ε ≤ 1/100)
    have hU_le_1m : (U.card : ℝ) ≤ (1 - 10 * ε) * (n : ℝ) := by
      nlinarith only [hU_small, hε_le, hn_r]
    have hVU_ge_09 : (9 / 10 : ℝ) * (n : ℝ) ≤ ((Finset.univ \ U).card : ℝ) := by
      nlinarith only [hVU_card, hU_small, hε_le, hn_r]
    have hVU_ge2 : 2 ≤ (Finset.univ \ U).card := by
      have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      have : (2 : ℝ) ≤ ((Finset.univ \ U).card : ℝ) := by linarith
      exact_mod_cast this
    have hWi_ge : (22 / 100 : ℝ) * (n : ℝ) ≤ (W_i.card : ℝ) := by
      have h1 := hWi_lb hVU_ge2
      have hγ_small : γ * (n : ℝ) ≤ (1 / 1000 : ℝ) * (n : ℝ) := by
        have hγ_1000 : γ ≤ 1 / 1000 := by nlinarith only [hγ_le, hρ_le, hε_le, hρ, hε]
        nlinarith only [hγ_1000, hn_r]
      linarith
    have hdeg_019 : ∀ u ∈ U_i, (19 / 100 : ℝ) * ρ * (n : ℝ) ≤ ((nbrs R_i u ∩ W_i).card : ℝ) := by
      intro u hu
      have h1 := hdegW_Ri u hu
      have h2 : 12 * γ * (n : ℝ) ≤ (12 / 1000 : ℝ) * ρ * (n : ℝ) := by
        have : γ ≤ (1 / 1000 : ℝ) * ρ := by nlinarith only [hγ_le, hε_le, hρ]
        nlinarith only [this, hn_r]
      have h3 : (21 / 100 : ℝ) * (n : ℝ) ≤ (W_i.card : ℝ) - ε * (n : ℝ) := by
        nlinarith only [hWi_ge, hε_le, hn_r]
      nlinarith only [h1, h2, h3, hρ]
    have hUi_le : (U_i.card : ℝ) ≤ 10 * ε * (n : ℝ) :=
      le_trans (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) hU_small
    obtain ⟨M_add, hMR, hMmatch, hUi_sub, hM_sub⟩ :=
      small_U_matching R_i U_i W_i ρ ε ξ n hρ hε_le hξ_le hn_pos hdisj_UW hUi_le hdeg_019 hreg_Ri
    refine ⟨M_add, none, hMR, hMmatch, hdisj_verts_UW M_add hM_sub, ?_⟩
    rw [if_pos hU_le_1m]
    refine ⟨?_, rfl⟩
    intro u hu
    by_cases huM : u ∈ vertsOf M_cur
    · exact Finset.mem_union_left _ huM
    · exact Finset.mem_union_right _ (hUi_sub (Finset.mem_sdiff.mpr ⟨hu, huM⟩))
  · -- Case 2: |U| > 10 ε n
    push_neg at hU_small
    have hUi_ge_9 : 9 * ε * (n : ℝ) ≤ (U_i.card : ℝ) := by
      have hsplit : U.card = U_i.card + (vertsOf M_cur ∩ U).card := by
        have h := Finset.card_sdiff_add_card_inter U (vertsOf M_cur)
        rw [Finset.inter_comm] at h
        change U_i.card + (vertsOf M_cur ∩ U).card = U.card at h
        exact h.symm
      have hsplit_r : (U.card : ℝ) = (U_i.card : ℝ) + ((vertsOf M_cur ∩ U).card : ℝ) := by
        exact_mod_cast hsplit
      linarith
    -- Helper: given an even subset U' ⊆ U_i with |U_i \ U'| ≤ 1, get a perfect matching on U'
    have hmatch_even : ∀ U' : Finset V, U' ⊆ U_i → Even U'.card →
        U_i.card ≤ U'.card + 1 →
        ∃ M : Finset (Finset V), M ⊆ R_i ∧ IsMatching M ∧ vertsOf M = U' := by
      intro U' hU'sub hEven hU'card
      obtain ⟨m, hm_eq⟩ := hEven
      have h2m : U'.card = 2 * m := by omega
      have hU'r : (8 : ℝ) * ε * (n : ℝ) ≤ (U'.card : ℝ) := by
        have h1 : (U_i.card : ℝ) ≤ (U'.card : ℝ) + 1 := by exact_mod_cast hU'card
        have h2 : (1 : ℝ) ≤ ε * (n : ℝ) := by nlinarith only [hn_inv, hρ_le, hρ, hε, hn_r]
        linarith
      have hm_ge_4en : 4 * ε * (n : ℝ) ≤ (m : ℝ) := by
        have h2mr : (U'.card : ℝ) = 2 * (m : ℝ) := by exact_mod_cast h2m
        linarith
      have hρm_ge : (4000 : ℝ) ≤ ρ * (m : ℝ) := by nlinarith only [hm_ge_4en, hn_inv, hρ]
      have hm_ge_4 : 4 ≤ m := by
        have : (4 : ℝ) ≤ (m : ℝ) := by nlinarith only [hρm_ge, hρ_le, hρ]
        exact_mod_cast this
      have ht0_le : ξ * (n : ℝ) ≤ (1 / 2 : ℝ) * ρ * (m : ℝ) := by
        nlinarith only [hξ_le, hm_ge_4en, hρ, hε, hn_r]
      have hinv_m : (2 : ℝ) ≤ (1 / 100 : ℝ) * ρ * (m : ℝ) := by linarith
      have hdeg_even : ∀ u ∈ U', (173 / 100 : ℝ) * ρ * (m : ℝ) ≤ ((nbrs R_i u ∩ U').card : ℝ) := by
        intro u hu
        have h1 := hdegU_Ri u (hU'sub hu)
        have hdiff_card : (U_i \ U').card ≤ 1 := by
          rw [Finset.card_sdiff hU'sub]; omega
        have h2 : (nbrs R_i u ∩ U_i).card ≤ (nbrs R_i u ∩ U').card + 1 := by
          have hsub : nbrs R_i u ∩ U_i ⊆ (nbrs R_i u ∩ U') ∪ (U_i \ U') := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hxR, hxU⟩
            by_cases hxU' : x ∈ U'
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxR, hxU'⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxU, hxU'⟩)
          have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          omega
        have h2r : ((nbrs R_i u ∩ U_i).card : ℝ) ≤ ((nbrs R_i u ∩ U').card : ℝ) + 1 := by
          exact_mod_cast h2
        have hUi_ge_2m : 2 * (m : ℝ) ≤ (U_i.card : ℝ) := by
          have : U'.card ≤ U_i.card := Finset.card_le_card hU'sub
          have : (U'.card : ℝ) ≤ (U_i.card : ℝ) := by exact_mod_cast this
          have h2mr : (U'.card : ℝ) = 2 * (m : ℝ) := by exact_mod_cast h2m
          linarith
        have h12γ : 12 * γ * (n : ℝ) ≤ (12 / 4000 : ℝ) * ρ * (m : ℝ) := by
          have : γ * (n : ℝ) ≤ (1 / 1000 : ℝ) * (ρ * ε * (n : ℝ)) := by
            nlinarith only [hγ_le, hn_r]
          nlinarith only [this, hm_ge_4en, hρ]
        nlinarith only [h1, h2r, hUi_ge_2m, hm_ge_4en, h12γ, hρm_ge, hρ]
      exact perfect_matching_even R_i U' m ρ (ξ * (n : ℝ)) hρ hρ_le (by positivity)
        h2m hm_ge_4 ht0_le hinv_m hdeg_even (fun A B _ _ hd hA hB => hreg_Ri A B hd hA hB)
    by_cases hU_le_1m : (U.card : ℝ) ≤ (1 - 10 * ε) * (n : ℝ)
    · -- Subcase 2a: 10 ε n < |U| ≤ (1 - 10 ε) n
      by_cases hEven : Even U_i.card
      · obtain ⟨M_add, hMR, hMmatch, hMeq⟩ := hmatch_even U_i (Finset.Subset.refl _) hEven (by omega)
        refine ⟨M_add, none, hMR, hMmatch, hdisj_verts_UW M_add (hMeq ▸ Finset.subset_union_left), ?_⟩
        rw [if_pos hU_le_1m]
        refine ⟨?_, rfl⟩
        intro u hu
        by_cases huM : u ∈ vertsOf M_cur
        · exact Finset.mem_union_left _ huM
        · exact Finset.mem_union_right _ (hMeq ▸ Finset.mem_sdiff.mpr ⟨hu, huM⟩)
      · -- |U_i| is odd: match one vertex u0 ∈ U_i to w0 ∈ nbrs R_i u0 ∩ W_i
        have hUi_ne : U_i.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h; apply hEven; simp [h]
        obtain ⟨u0, hu0⟩ := hUi_ne
        have hVU_ge_10 : 10 * ε * (n : ℝ) ≤ ((Finset.univ \ U).card : ℝ) := by linarith
        have hVU_ge2 : 2 ≤ (Finset.univ \ U).card := by
          have : (2 : ℝ) ≤ 10 * ε * (n : ℝ) := by nlinarith only [hn_inv, hρ_le, hρ]
          exact_mod_cast (le_trans this hVU_ge_10)
        have hWi_ge : (24 / 10 : ℝ) * ε * (n : ℝ) ≤ (W_i.card : ℝ) := by
          have h1 := hWi_lb hVU_ge2
          have hγ_le_e : γ * (n : ℝ) ≤ (1 / 10 : ℝ) * ε * (n : ℝ) := by
            have : γ ≤ (1 / 10 : ℝ) * ε := by nlinarith only [hγ_le, hρ_le, hε]
            nlinarith only [this, hn_r]
          linarith
        have hdeg_pos : 0 < (nbrs R_i u0 ∩ W_i).card := by
          have h1 := hdegW_Ri u0 hu0
          have h12γ : 12 * γ * (n : ℝ) ≤ (12 / 1000 : ℝ) * ρ * ε * (n : ℝ) := by
            nlinarith only [hγ_le, hn_r]
          have hpos_r : (0 : ℝ) < ((nbrs R_i u0 ∩ W_i).card : ℝ) := by
            nlinarith only [h1, hWi_ge, h12γ, hn_inv, hρ]
          exact_mod_cast hpos_r
        obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hdeg_pos
        rcases Finset.mem_inter.mp hw0 with ⟨hw0R, hw0W⟩
        have hw0_edge : ({u0, w0} : Finset V) ∈ R_i := ((mem_nbrs_iff R_i u0 w0).mp hw0R).2
        let U' := U_i.erase u0
        have hU'_even : Even U'.card := by
          rw [Finset.card_erase_of_mem hu0]
          have hpos : 0 < U_i.card := Finset.card_pos.mpr ⟨u0, hu0⟩
          rw [Nat.even_iff] at hEven ⊢
          omega
        have hU'_card : U_i.card ≤ U'.card + 1 := by
          rw [Finset.card_erase_of_mem hu0]
          have hpos : 0 < U_i.card := Finset.card_pos.mpr ⟨u0, hu0⟩
          omega
        obtain ⟨M_even, hMevenR, hMevenM, hMevenEq⟩ :=
          hmatch_even U' (Finset.erase_subset u0 U_i) hU'_even hU'_card
        let M_add := insert ({u0, w0} : Finset V) M_even
        have hM_sub_Ri : M_add ⊆ R_i := Finset.insert_subset hw0_edge hMevenR
        have hdisj_e : Disjoint ({u0, w0} : Finset V) (vertsOf M_even) := by
          rw [hMevenEq]
          refine Finset.disjoint_left.mpr fun x hx hxU' => ?_
          rcases Finset.mem_insert.mp hx with rfl | hxw
          · exact (Finset.mem_erase.mp hxU').1 rfl
          · have : x = w0 := Finset.mem_singleton.mp hxw
            rw [this] at hxU'
            exact Finset.disjoint_left.mp hdisj_UW (Finset.mem_of_mem_erase hxU') hw0W
        have hM_match : IsMatching M_add := by
          have h1 : IsMatching ({({u0, w0} : Finset V)} : Finset (Finset V)) := by
            intro e he f hf hne
            rw [Finset.mem_singleton.mp he, Finset.mem_singleton.mp hf] at hne
            exact (hne rfl).elim
          have h2 : M_add = {({u0, w0} : Finset V)} ∪ M_even := by ext; simp [M_add]
          rw [h2]
          refine isMatching_union h1 hMevenM ?_
          simpa [vertsOf] using hdisj_e
        have hverts_add : vertsOf M_add = insert u0 (insert w0 U') := by
          ext x
          simp only [M_add, vertsOf, Finset.biUnion_insert, id_eq, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, ← hMevenEq]
          tauto
        have hverts_sub : vertsOf M_add ⊆ U_i ∪ W_i := by
          rw [hverts_add]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact Finset.mem_union_left _ hu0
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact Finset.mem_union_right _ hw0W
            · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hx2)
        refine ⟨M_add, none, hM_sub_Ri, hM_match, hdisj_verts_UW M_add hverts_sub, ?_⟩
        rw [if_pos hU_le_1m]
        refine ⟨?_, rfl⟩
        intro u hu
        by_cases huM : u ∈ vertsOf M_cur
        · exact Finset.mem_union_left _ huM
        · refine Finset.mem_union_right _ ?_
          rw [hverts_add]
          by_cases hu0eq : u = u0
          · subst hu0eq; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hu0eq, Finset.mem_sdiff.mpr ⟨hu, huM⟩⟩))
    · -- Subcase 2b: |U| > (1 - 10 ε) n
      have hU_gt : (1 - 10 * ε) * (n : ℝ) < (U.card : ℝ) := lt_of_not_ge hU_le_1m
      by_cases hEven : Even U_i.card
      · obtain ⟨M_add, hMR, hMmatch, hMeq⟩ := hmatch_even U_i (Finset.Subset.refl _) hEven (by omega)
        refine ⟨M_add, none, hMR, hMmatch, hdisj_verts_UW M_add (hMeq ▸ Finset.subset_union_left), ?_⟩
        rw [if_neg hU_le_1m]
        intro u hu
        by_cases huM : u ∈ vertsOf M_cur
        · exact Finset.mem_union_left _ huM
        · exact Finset.mem_union_right _ (hMeq ▸ Finset.mem_sdiff.mpr ⟨hu, huM⟩)
      · -- |U_i| is odd: pick one unused defect vertex s ∈ S \ (vertsOf M_cur ∪ D)
        have hS_gt := hS_card hU_gt
        have hS_avail_pos : 0 < (S \ (vertsOf M_cur ∪ D)).card := by
          have hsub : S ⊆ (S \ (vertsOf M_cur ∪ D)) ∪ ((vertsOf M_cur ∩ U) ∪ D) := by
            intro x hx
            by_cases hx1 : x ∈ vertsOf M_cur ∪ D
            · rcases Finset.mem_union.mp hx1 with hxM | hxD
              · exact Finset.mem_union_right _ (Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨hxM, hS_sub hx⟩))
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ hxD)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx1⟩)
          have hc := le_trans (Finset.card_le_card hsub)
            (le_trans (Finset.card_union_le _ _)
              (Nat.add_le_add_left (Finset.card_union_le _ _) _))
          have hcr : (S.card : ℝ) ≤
              ((S \ (vertsOf M_cur ∪ D)).card : ℝ) + (((vertsOf M_cur ∩ U).card : ℝ) + (D.card : ℝ)) := by
            exact_mod_cast hc
          have hpos_r : (0 : ℝ) < ((S \ (vertsOf M_cur ∪ D)).card : ℝ) := by linarith
          exact_mod_cast hpos_r
        obtain ⟨s0, hs0⟩ := Finset.card_pos.mp hS_avail_pos
        rcases Finset.mem_sdiff.mp hs0 with ⟨hs0S, hs0not⟩
        have hs0_notM : s0 ∉ vertsOf M_cur := fun h => hs0not (Finset.mem_union_left _ h)
        have hs0_notD : s0 ∉ D := fun h => hs0not (Finset.mem_union_right _ h)
        have hs0_Ui : s0 ∈ U_i := Finset.mem_sdiff.mpr ⟨hS_sub hs0S, hs0_notM⟩
        let U' := U_i.erase s0
        have hU'_even : Even U'.card := by
          rw [Finset.card_erase_of_mem hs0_Ui]
          have hpos : 0 < U_i.card := Finset.card_pos.mpr ⟨s0, hs0_Ui⟩
          rw [Nat.even_iff] at hEven ⊢
          omega
        have hU'_card : U_i.card ≤ U'.card + 1 := by
          rw [Finset.card_erase_of_mem hs0_Ui]
          have hpos : 0 < U_i.card := Finset.card_pos.mpr ⟨s0, hs0_Ui⟩
          omega
        obtain ⟨M_add, hMR, hMmatch, hMeq⟩ :=
          hmatch_even U' (Finset.erase_subset s0 U_i) hU'_even hU'_card
        have hverts_sub : vertsOf M_add ⊆ U_i ∪ W_i :=
          Finset.Subset.trans (hMeq ▸ Finset.erase_subset s0 U_i) Finset.subset_union_left
        refine ⟨M_add, some s0, hMR, hMmatch, hdisj_verts_UW M_add hverts_sub, ?_⟩
        rw [if_neg hU_le_1m]
        refine ⟨hs0S, hs0_notD, ?_⟩
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, hMeq, U', U_i, Finset.mem_erase,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hxU, hnot⟩
          push_neg at hnot
          rcases hnot with ⟨hxM, hxU'⟩
          by_contra hne
          exact hxM (hxU' hne hxU)
        · rintro rfl
          refine ⟨hS_sub hs0S, ?_⟩
          push_neg
          exact ⟨hs0_notM, fun h _ => (h rfl).elim⟩

end Helpers

/-- **Lemma 7.12** of Kang–Kelly–Kühn–Methuku–Osthus (2023): absorption for
`k ≤ γ n` edge-disjoint matchings that are each absorbable by smallness or by
typicality and nondifficult. -/
theorem lemma712 : Lemma712Statement := by
  refine ⟨1 / 100, by norm_num, by norm_num, ?_⟩
  intro ε hε hε_le ρ hρ hρ_le
  refine ⟨ρ * ε / 1000, by positivity, by nlinarith only [hρ_le, hε_le, hρ, hε], ?_⟩
  intro γ hγ hγ_le
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  intro κ hκ hκ_le
  refine ⟨ρ * ε / 1000, by positivity, by nlinarith only [hρ_le, hε_le, hρ, hε], ?_⟩
  intro ξ hξ hξ_le
  let n0 : ℕ := max 100 (Nat.ceil (1000 / (ρ * ε)) + 10)
  refine ⟨n0, by omega, ?_⟩
  intro n hn_ge V _ _ hn_card H _hH R hRG
  intro U S hS_sub hS_card k hk_le N hN_ed hN_abs
  have hn100 : 100 ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn_inv : (1000 : ℝ) ≤ ρ * ε * (n : ℝ) := by
    have h1 : Nat.ceil (1000 / (ρ * ε)) ≤ n :=
      le_trans (Nat.le_add_right _ 10) (le_trans (le_max_right _ _) hn_ge)
    have h2 : 1000 / (ρ * ε) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hρε : 0 < ρ * ε := mul_pos hρ hε
    linarith [(div_le_iff₀ hρε).mp h2]
  -- Greedy induction over t ≤ k
  have hrec : ∀ t : ℕ, ∀ (htk : t ≤ k),
      ∃ (M : Fin t → Finset (Finset V)) (d : Fin t → Option V),
        (∀ i : Fin t, M i ⊆ R) ∧
        (∀ i j : Fin t, i ≠ j → Disjoint (M i) (M j)) ∧
        (∀ i : Fin t, IsMatching (M i)) ∧
        (∀ i : Fin t, Disjoint (vertsOf (N ⟨i.1, lt_of_lt_of_le i.2 htk⟩)) (vertsOf (M i))) ∧
        (∀ i j : Fin t, ∀ s : V, d i = some s → d j = some s → i = j) ∧
        (∀ i : Fin t,
          if (U.card : ℝ) ≤ (1 - 10 * ε) * (n : ℝ) then
            U ⊆ vertsOf (N ⟨i.1, lt_of_lt_of_le i.2 htk⟩) ∪ vertsOf (M i) ∧ d i = none
          else
            match d i with
            | none => U ⊆ vertsOf (N ⟨i.1, lt_of_lt_of_le i.2 htk⟩) ∪ vertsOf (M i)
            | some s => s ∈ S ∧
                U \ (vertsOf (N ⟨i.1, lt_of_lt_of_le i.2 htk⟩) ∪ vertsOf (M i)) = {s}) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> exact Fin.elim0 i
    | succ t ih =>
      intro htk
      obtain ⟨M_prev, d_prev, hMR_prev, hMdisj_prev, hMmatch_prev, hVdisj_prev, hd_inj_prev, hcov_prev⟩ :=
        ih (Nat.le_of_succ_le htk)
      let used : Finset (Finset V) := Finset.univ.biUnion M_prev
      let D : Finset V := Finset.univ.biUnion (fun i : Fin t => (d_prev i).toFinset)
      have hD_card : (D.card : ℝ) ≤ γ * (n : ℝ) := by
        have h1 : D.card ≤ t := by
          calc D.card ≤ ∑ i : Fin t, (d_prev i).toFinset.card := Finset.card_biUnion_le
            _ ≤ ∑ _i : Fin t, 1 := Finset.sum_le_sum fun i _ => by
                cases d_prev i <;> simp
            _ = t := by simp
        have h1r : (D.card : ℝ) ≤ (t : ℝ) := by exact_mod_cast h1
        have htk_r : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_succ_le htk
        linarith
      have hused_deg : ∀ v : V, ((nbrs used v).card : ℝ) ≤ γ * (n : ℝ) := by
        intro v
        have hsub : nbrs used v ⊆ Finset.univ.biUnion (fun i : Fin t => nbrs (M_prev i) v) := by
          intro w hw
          rw [mem_nbrs_iff] at hw
          rcases Finset.mem_biUnion.mp hw.2 with ⟨i, _, hi⟩
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (mem_nbrs_iff _ _ _).mpr ⟨hw.1, hi⟩⟩
        have h1 : (nbrs used v).card ≤ t := by
          calc (nbrs used v).card
              ≤ (Finset.univ.biUnion (fun i : Fin t => nbrs (M_prev i) v)).card :=
                  Finset.card_le_card hsub
            _ ≤ ∑ i : Fin t, (nbrs (M_prev i) v).card := Finset.card_biUnion_le
            _ ≤ ∑ _i : Fin t, 1 := Finset.sum_le_sum fun i _ =>
                  nbrs_matching_card_le_one (hMmatch_prev i) v
            _ = t := by simp
        have h1r : ((nbrs used v).card : ℝ) ≤ (t : ℝ) := by exact_mod_cast h1
        have htk_r : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_succ_le htk
        linarith
      let idx : Fin k := ⟨t, htk⟩
      obtain ⟨M_add, d_opt, hMadd_R, hMadd_match, hMadd_Vdisj, hMadd_cov⟩ :=
        step_extend hε hε_le hρ hρ_le hγ hγ_le hξ hξ_le hn_card hn100 hn_inv
          hS_sub hS_card hD_card hused_deg (hN_abs idx)
      let M_new : Fin (t + 1) → Finset (Finset V) :=
        Fin.snoc M_prev M_add
      let d_new : Fin (t + 1) → Option V :=
        Fin.snoc d_prev d_opt
      refine ⟨M_new, d_new, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa [M_new] using Finset.Subset.trans hMadd_R Finset.sdiff_subset
        · intro j; simpa [M_new] using hMR_prev j
      · intro i j
        refine Fin.lastCases ?_ ?_ i
        · refine Fin.lastCases ?_ ?_ j
          · intro hij; exact (hij rfl).elim
          · intro j' _
            simp only [M_new, Fin.snoc_last, Fin.snoc_castSucc]
            refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
            exact (Finset.mem_sdiff.mp (hMadd_R he1)).2
              (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ j', he2⟩)
        · intro i'
          refine Fin.lastCases ?_ ?_ j
          · intro _
            simp only [M_new, Fin.snoc_last, Fin.snoc_castSucc]
            refine Finset.disjoint_right.mpr fun e he1 he2 => ?_
            exact (Finset.mem_sdiff.mp (hMadd_R he1)).2
              (Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ i', he2⟩)
          · intro j' hij
            simp only [M_new, Fin.snoc_castSucc]
            exact hMdisj_prev i' j' (fun h => hij (by rw [h]))
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa [M_new] using hMadd_match
        · intro j; simpa [M_new] using hMmatch_prev j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa [M_new, idx] using hMadd_Vdisj
        · intro j; simpa [M_new] using hVdisj_prev j
      · intro i j s
        refine Fin.lastCases ?_ ?_ i
        · refine Fin.lastCases ?_ ?_ j
          · intro _ _; rfl
          · intro j' hi hj
            simp only [d_new, Fin.snoc_last, Fin.snoc_castSucc] at hi hj
            exfalso
            by_cases hU_le : (U.card : ℝ) ≤ (1 - 10 * ε) * (n : ℝ)
            · rw [if_pos hU_le] at hMadd_cov
              rw [hMadd_cov.2] at hi; exact Option.noConfusion hi
            · rw [if_neg hU_le, hi] at hMadd_cov
              exact hMadd_cov.2.1 (Finset.mem_biUnion.mpr
                ⟨j', Finset.mem_univ j', by simp [hj]⟩)
        · intro i'
          refine Fin.lastCases ?_ ?_ j
          · intro hi hj
            simp only [d_new, Fin.snoc_last, Fin.snoc_castSucc] at hi hj
            exfalso
            by_cases hU_le : (U.card : ℝ) ≤ (1 - 10 * ε) * (n : ℝ)
            · rw [if_pos hU_le] at hMadd_cov
              rw [hMadd_cov.2] at hj; exact Option.noConfusion hj
            · rw [if_neg hU_le, hj] at hMadd_cov
              exact hMadd_cov.2.1 (Finset.mem_biUnion.mpr
                ⟨i', Finset.mem_univ i', by simp [hi]⟩)
          · intro j' hi hj
            simp only [d_new, Fin.snoc_castSucc] at hi hj
            rw [hd_inj_prev i' j' s hi hj]
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [M_new, d_new, Fin.snoc_last]
          by_cases hU_le : (U.card : ℝ) ≤ (1 - 10 * ε) * (n : ℝ)
          · rw [if_pos hU_le] at hMadd_cov ⊢
            exact hMadd_cov
          · rw [if_neg hU_le] at hMadd_cov ⊢
            cases hd : d_opt with
            | none => rw [hd] at hMadd_cov; exact hMadd_cov
            | some s =>
              rw [hd] at hMadd_cov
              exact ⟨hMadd_cov.1, hMadd_cov.2.2⟩
        · intro j
          simpa [M_new, d_new, Fin.snoc_castSucc] using hcov_prev j
  obtain ⟨M, d, hMR, hMdisj, hMmatch, hVdisj, hd_inj, hcov⟩ := hrec k (le_refl k)
  let N' : Fin k → Finset (Finset V) := fun i => N i ∪ M i
  have hDisj_NR : ∀ i : Fin k, Disjoint (N i) R := by
    intro i
    rcases hN_abs i with hS | ⟨hT, _⟩
    · exact hS.2.1.2
    · exact hT.2.1.2
  refine ⟨N', ?_, ?_, ?_⟩
  · -- IsEdgeDisjointMatchings H.val N'
    refine ⟨fun i => isMatching_union (hN_ed.1 i) (hMmatch i) (hVdisj i), ?_⟩
    rw [Multiset.le_iff_count]
    intro e
    have hcount_sum : (∑ i : Fin k, (N' i).val).count e =
        (∑ i : Fin k, (N i).val).count e + (∑ i : Fin k, (M i).val).count e := by
      have hdisj_NM : ∀ i : Fin k, Disjoint (N i) (M i) :=
        fun i => Finset.disjoint_of_subset_right (hMR i) (hDisj_NR i)
      have hval : ∀ i : Fin k, (N' i).val = (N i).val + (M i).val := by
        intro i
        change (N i ∪ M i).val = (N i).val + (M i).val
        rw [← Finset.disjUnion_eq_union (N i) (M i) (hdisj_NM i)]
        rfl
      simp_rw [hval, Finset.sum_add_distrib, Multiset.count_add]
    rw [hcount_sum]
    by_cases heR : e ∈ R
    · have hN_zero : (∑ i : Fin k, (N i).val).count e = 0 := by
        rw [Multiset.count_sum']
        refine Finset.sum_eq_zero fun i _ => Multiset.count_eq_zero.mpr ?_
        exact Finset.disjoint_right.mp (hDisj_NR i) heR
      have hM_le1 : (∑ i : Fin k, (M i).val).count e ≤ 1 := by
        rw [Multiset.count_sum']
        by_cases hex : ∃ i0 : Fin k, e ∈ M i0
        · obtain ⟨i0, hi0⟩ := hex
          rw [Finset.sum_eq_single i0]
          · exact Multiset.nodup_iff_count_le_one.mp (M i0).nodup e
          · intro j _ hji
            exact Multiset.count_eq_zero.mpr (Finset.disjoint_left.mp (hMdisj i0 j hji.symm) hi0)
          · intro h; exact (h (Finset.mem_univ i0)).elim
        · push_neg at hex
          rw [Finset.sum_eq_zero fun i _ => Multiset.count_eq_zero.mpr (hex i)]
          exact Nat.zero_le 1
      have heH : e ∈ H := (Finset.mem_filter.mp (hRG heR)).1
      have hH_ge1 : 1 ≤ H.val.count e := Multiset.count_pos.mpr heH
      omega
    · have hM_zero : (∑ i : Fin k, (M i).val).count e = 0 := by
        rw [Multiset.count_sum']
        refine Finset.sum_eq_zero fun i _ => Multiset.count_eq_zero.mpr ?_
        exact fun h => heR (hMR i h)
      have hN_le := Multiset.le_iff_count.mp hN_ed.2 e
      omega
  · -- ∀ i, N i ⊆ N' i ∧ N' i \ N i ⊆ R
    intro i
    refine ⟨Finset.subset_union_left, ?_⟩
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heU, heN⟩
    rcases Finset.mem_union.mp heU with h1 | h2
    · exact (heN h1).elim
    · exact hMR i h2
  · -- PerfectCoverage or NearlyPerfectCoverage
    by_cases hU_le : (U.card : ℝ) ≤ (1 - 10 * ε) * (n : ℝ)
    · rw [if_pos hU_le]
      intro i
      have hi := hcov i
      rw [if_pos hU_le] at hi
      simpa [N', vertsOf_union] using hi.1
    · rw [if_neg hU_le]
      refine ⟨?_, ?_⟩
      · intro u hu
        refine Finset.card_le_one.mpr ?_
        intro i hi j hj
        have hi' : u ∉ vertsOf (N i) ∪ vertsOf (M i) := by
          simpa [N', vertsOf_union] using (Finset.mem_filter.mp hi).2
        have hj' : u ∉ vertsOf (N j) ∪ vertsOf (M j) := by
          simpa [N', vertsOf_union] using (Finset.mem_filter.mp hj).2
        have hci := hcov i; rw [if_neg hU_le] at hci
        have hcj := hcov j; rw [if_neg hU_le] at hcj
        have hdi : d i = some u := by
          cases hdi' : d i with
          | none =>
            rw [hdi'] at hci
            exact (hi' (hci hu)).elim
          | some s =>
            rw [hdi'] at hci
            have : u ∈ ({s} : Finset V) := hci.2 ▸ Finset.mem_sdiff.mpr ⟨hu, hi'⟩
            rw [Finset.mem_singleton.mp this]
        have hdj : d j = some u := by
          cases hdj' : d j with
          | none =>
            rw [hdj'] at hcj
            exact (hj' (hcj hu)).elim
          | some s =>
            rw [hdj'] at hcj
            have : u ∈ ({s} : Finset V) := hcj.2 ▸ Finset.mem_sdiff.mpr ⟨hu, hj'⟩
            rw [Finset.mem_singleton.mp this]
        exact hd_inj i j u hdi hdj
      · intro i
        have hci := hcov i; rw [if_neg hU_le] at hci
        cases hdi : d i with
        | none =>
          rw [hdi] at hci
          have hempty : U \ vertsOf (N' i) = ∅ := by
            rw [Finset.sdiff_eq_empty_iff_subset]
            simpa [N', vertsOf_union] using hci
          simp [hempty]
        | some s =>
          rw [hdi] at hci
          have heq : U \ vertsOf (N' i) = {s} := by
            simpa [N', vertsOf_union] using hci.2
          rw [heq]
          exact ⟨by simp, Finset.singleton_subset_iff.mpr hci.1⟩

end ErdosFaberLovasz.Impl.Ext11.Sec7.Lemma712
