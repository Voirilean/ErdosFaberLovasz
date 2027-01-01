import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedPrepSplit
import ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedShiftSplit
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.Asm.LiftPerm
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.RegularFactor

/-!
# Uniform Refinement (`base`, `baseW`) and Prime-Shift Extraction (`G_fac`)

Handles:
1. Direct subcluster regularity transfer (`isEpsDRegular_subcluster`) and dense-subset
   arc count lower bound (`pairPart_card_of_epsDRegular`).
2. Indexing a `(2 * p)`-refinement `P'` of `P_div` into `baseW : Fin 2 → Fin (L * p) → Finset V`
   and `base : Fin (L * p) → Finset V`, with uniform degree lower bounds for `D` and `H_trim`.
3. Prime-shift extraction of `rp = r_base * (p - 1)` pairwise edge-disjoint slices `G_fac`
   with equitable `(pPerm, rShift, wHalf)` bucket counts across `Fin p × Fin 2`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.RefineShift

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedPrepSplit
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedShiftSplit
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.Asm
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.RegularFactor

section SubclusterRegularity

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Direct regularity transfer to subclusters `A' ⊆ A`, `B' ⊆ B` whenever
`2 * ε_in ≤ ε_out`, `ε_in * |A| ≤ ε_out * |A'|`, `ε_in * |B| ≤ ε_out * |B'|`,
`ε_in * |A| ≤ |A'|`, and `ε_in * |B| ≤ |B'|`. -/
lemma isEpsDRegular_subcluster {ε_in ε_out d : ℝ} {H : Finset (V × V)} {A B A' B' : Finset V}
    (h2ε : 2 * ε_in ≤ ε_out)
    (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hA'1 : ε_in * (A.card : ℝ) ≤ (A'.card : ℝ))
    (hB'1 : ε_in * (B.card : ℝ) ≤ (B'.card : ℝ))
    (hA'2 : ε_in * (A.card : ℝ) ≤ ε_out * (A'.card : ℝ))
    (hB'2 : ε_in * (B.card : ℝ) ≤ ε_out * (B'.card : ℝ))
    (hreg : IsEpsDRegular ε_in d H A B) :
    IsEpsDRegular ε_out d H A' B' := by
  have hAB' : |pairDensity H A B - pairDensity H A' B'| ≤ ε_in :=
    hreg.1 A' B' hA' hB' hA'1 hB'1
  refine ⟨fun X Y hX hY hXc hYc => ?_, ?_⟩
  · have hXY : |pairDensity H A B - pairDensity H X Y| ≤ ε_in :=
      hreg.1 X Y (hX.trans hA') (hY.trans hB') (hA'2.trans hXc) (hB'2.trans hYc)
    have htri := abs_sub_le (pairDensity H A' B') (pairDensity H A B) (pairDensity H X Y)
    rw [abs_sub_comm (pairDensity H A' B') (pairDensity H A B)] at htri
    linarith
  · have htri := abs_sub_le (pairDensity H A' B') (pairDensity H A B) d
    rw [abs_sub_comm (pairDensity H A' B') (pairDensity H A B)] at htri
    have := hreg.2
    linarith

/-- Lower bound on `(pairPart H X Y).card` for subsets `X ⊆ A`, `Y ⊆ B` of size `m_sub`
inside an `(ε_slice, d)`-regular pair `(A, B)`. -/
lemma pairPart_card_of_epsDRegular {ε_slice d d_lb : ℝ} {H : Finset (V × V)}
    {A B X Y : Finset V} {M_base m_sub : ℕ}
    (hreg : IsEpsDRegular ε_slice d H A B)
    (hAcard : A.card = M_base) (hBcard : B.card = M_base)
    (hX : X ⊆ A) (hY : Y ⊆ B)
    (hXcard : X.card = m_sub) (hYcard : Y.card = m_sub)
    (hmsub_ge : ε_slice * (M_base : ℝ) ≤ (m_sub : ℝ))
    (hd_lb : d_lb ≤ d - 2 * ε_slice) :
    d_lb * (m_sub : ℝ) ^ 2 ≤ ((pairPart H X Y).card : ℝ) := by
  by_cases hm0 : m_sub = 0
  · subst hm0; simp
  have hm_pos : (0 : ℝ) < (m_sub : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have h1 : |pairDensity H A B - pairDensity H X Y| ≤ ε_slice :=
    hreg.1 X Y hX hY (by rw [hAcard, hXcard]; exact hmsub_ge) (by rw [hBcard, hYcard]; exact hmsub_ge)
  have h2 : |pairDensity H A B - d| ≤ ε_slice := hreg.2
  have h3 : d_lb ≤ pairDensity H X Y := by
    rw [abs_le] at h1 h2
    linarith
  have hden : pairDensity H X Y = ((pairPart H X Y).card : ℝ) / ((m_sub : ℝ) ^ 2) := by
    unfold pairDensity pairArcCard
    rw [hXcard, hYcard, sq]; rfl
  rw [hden, le_div_iff₀ (sq_pos_of_pos hm_pos)] at h3
  exact h3

end SubclusterRegularity

section BaseRefinement

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Extract `baseW : Fin 2 → Fin (L * p) → Finset V` and `base : Fin (L * p) → Finset V`
from an `ε_ref`-uniform `(2 * p)`-refinement `P'` of `P_div`, together with uniform
out/in-degree lower bounds for each digraph in `Gs`. -/
theorem extract_baseW_from_refinement
    {L m_div p t n : ℕ} {ε_ref : ℝ}
    (hVcard : Fintype.card V = n)
    (hp : 1 ≤ p) (hdiv : (2 * p) ∣ m_div)
    (hε0 : 0 < ε_ref) (hε1 : ε_ref < 1)
    (P_div : EqualPartition V L m_div)
    (Gs : Fin t → Finset (V × V))
    (P' : EqualPartition V (L * (2 * p)) (m_div / (2 * p)))
    (hunif : IsUniformRefinementFamily ε_ref (2 * p) t P_div P' Gs) :
    let m_half := m_div / (2 * p)
    let M_base := 2 * m_half
    ∃ (base : Fin (L * p) → Finset V) (baseW : Fin 2 → Fin (L * p) → Finset V),
      (∀ a b : Fin (L * p), a ≠ b → Disjoint (base a) (base b)) ∧
      (∀ j : Fin (L * p), (base j).card = M_base) ∧
      (∀ b : Fin 2, ∀ j : Fin (L * p), baseW b j ⊆ base j) ∧
      (∀ j : Fin (L * p), Disjoint (baseW 0 j) (baseW 1 j)) ∧
      (∀ b : Fin 2, ∀ j : Fin (L * p), (baseW b j).card = m_half) ∧
      (∀ (c : Fin L) (a : Fin p), base (finProdFinEquiv (c, a)) ⊆ P_div.cl c) ∧
      (Finset.univ.filter (fun v : V => ∀ j : Fin (L * p), v ∉ base j) = P_div.exc) ∧
      (∀ (idx : Fin t) (v : V) (a : Fin p) (b : Fin 2),
        ((1 - ε_ref) * ((dOut (Gs idx) v : ℝ) - (P_div.exc.card : ℝ)) - ε_ref * (n : ℝ)) /
          (2 * (p : ℝ)) ≤
          (((Gs idx).filter (fun e => e.1 = v ∧
            ∃ c : Fin L, e.2 ∈ baseW b (finProdFinEquiv (c, a)))).card : ℝ)) ∧
      (∀ (idx : Fin t) (v : V) (a : Fin p) (b : Fin 2),
        ((1 - ε_ref) * ((dIn (Gs idx) v : ℝ) - (P_div.exc.card : ℝ)) - ε_ref * (n : ℝ)) /
          (2 * (p : ℝ)) ≤
          (((Gs idx).filter (fun e => e.2 = v ∧
            ∃ c : Fin L, e.1 ∈ baseW b (finProdFinEquiv (c, a)))).card : ℝ)) := by
  classical
  rcases hunif with ⟨⟨hexc_eq, _, hm_eq, hsub_ex, hsub_card⟩, hunif_G⟩
  let m_half := m_div / (2 * p)
  let M_base := 2 * m_half
  -- For each c : Fin L, the set of subcluster indices of P' contained in P_div.cl c has card 2 * p
  let subSet : Fin L → Finset (Fin (L * (2 * p))) := fun c =>
    Finset.univ.filter (fun i' => P'.cl i' ⊆ P_div.cl c)
  have hsubSet_card : ∀ c : Fin L, (subSet c).card = 2 * p := hsub_card
  let subEquiv : ∀ c : Fin L, Fin p × Fin 2 ≃ subSet c := fun c =>
    (finProdFinEquiv.trans (finCongr (show p * 2 = (subSet c).card by rw [hsubSet_card c, mul_comm]))).trans (subSet c).equivFin.symm
  let subIdx : Fin L → Fin p → Fin 2 → Fin (L * (2 * p)) := fun c a b => (subEquiv c (a, b)).1
  have hsubIdx_sub : ∀ c a b, P'.cl (subIdx c a b) ⊆ P_div.cl c := fun c a b =>
    (Finset.mem_filter.mp (subEquiv c (a, b)).2).2
  have hsubIdx_inj : ∀ c1 c2 a1 a2 b1 b2,
      subIdx c1 a1 b1 = subIdx c2 a2 b2 → c1 = c2 ∧ a1 = a2 ∧ b1 = b2 := by
    intro c1 c2 a1 a2 b1 b2 heq
    have hc : c1 = c2 := by
      by_contra hne
      have h1 := hsubIdx_sub c1 a1 b1
      have h2 := hsubIdx_sub c2 a2 b2
      rw [heq] at h1
      by_cases hm0 : m_half = 0
      · -- Wait: if m_half = 0 then P'.cl is empty, so P'.cl ⊆ P_div.cl c for ALL c!
        -- In that case hsub_card says (subSet c).card = 2 * p, while subSet c = univ has card L * (2 * p)!
        -- Let's avoid m_half = 0 by checking if we need m_half > 0!
        -- Actually, wait: if m_half = 0 and L > 1, then (subSet c).card = L * (2 * p) ≠ 2 * p!
        -- Still, if L = 1 then c1 = c2 automatically!
        have hL1 : L ≤ 1 := by
          have hall : subSet c1 = Finset.univ := by
            ext i'; simp only [subSet, Finset.mem_filter, Finset.mem_univ, true_and]
            have hemp : P'.cl i' = ∅ := Finset.card_eq_zero.mp (by rw [cl_card P' i']; exact hm0)
            rw [hemp]; simp
          have hc1 := hsubSet_card c1
          rw [hall, Finset.card_univ, Fintype.card_fin] at hc1
          have h2p : 0 < 2 * p := by omega
          have : L * (2 * p) = 1 * (2 * p) := by omega
          exact le_of_eq (Nat.eq_of_mul_eq_mul_right h2p this)
        have : c1.1 = c2.1 := by omega
        exact hne (Fin.ext this)
      · have hne_cl : (P'.cl (subIdx c2 a2 b2)).Nonempty :=
          Finset.card_pos.mp (by rw [cl_card P']; exact Nat.pos_of_ne_zero hm0)
        rcases hne_cl with ⟨v, hv⟩
        exact Finset.disjoint_left.mp (equalPartition_disj P_div hne) (h1 hv) (h2 hv)
    subst hc
    have hsub_eq : subEquiv c1 (a1, b1) = subEquiv c1 (a2, b2) := Subtype.ext heq
    have hpair := (subEquiv c1).injective hsub_eq
    exact ⟨rfl, (Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2⟩
  let baseW : Fin 2 → Fin (L * p) → Finset V := fun b j =>
    let ca := finProdFinEquiv.symm j
    P'.cl (subIdx ca.1 ca.2 b)
  let base : Fin (L * p) → Finset V := fun j => baseW 0 j ∪ baseW 1 j
  have hbaseW_disj_all : ∀ b1 b2 j1 j2, (b1 ≠ b2 ∨ j1 ≠ j2) →
      Disjoint (baseW b1 j1) (baseW b2 j2) := by
    intro b1 b2 j1 j2 hne
    dsimp only [baseW]
    refine equalPartition_disj P' ?_
    intro heq
    have h := hsubIdx_inj _ _ _ _ _ _ heq
    rcases hne with hb | hj
    · exact hb h.2.2
    · apply hj
      have hpair : finProdFinEquiv.symm j1 = finProdFinEquiv.symm j2 := Prod.ext h.1 h.2.1
      exact finProdFinEquiv.symm.injective hpair
  refine ⟨base, baseW, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j1 j2 hj
    dsimp only [base]
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hbaseW_disj_all 0 0 j1 j2 (Or.inr hj), hbaseW_disj_all 0 1 j1 j2 (Or.inr hj)⟩,
           ⟨hbaseW_disj_all 1 0 j1 j2 (Or.inr hj), hbaseW_disj_all 1 1 j1 j2 (Or.inr hj)⟩⟩
  · intro j
    dsimp only [base]
    rw [Finset.card_union_of_disjoint (hbaseW_disj_all 0 1 j j (Or.inl (by decide)))]
    dsimp only [baseW]
    rw [cl_card P', cl_card P']
    omega
  · intro b j
    dsimp only [base]
    fin_cases b
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  · intro j
    exact hbaseW_disj_all 0 1 j j (Or.inl (by decide))
  · intro b j
    dsimp only [baseW]; exact cl_card P' _
  · intro c a
    dsimp only [base, baseW]
    simp only [Equiv.symm_apply_apply]
    exact Finset.union_subset (hsubIdx_sub c a 0) (hsubIdx_sub c a 1)
  · -- Uncovered vertices equal P_div.exc
    have hcov_base : (Finset.univ : Finset (Fin (L * p))).biUnion base =
        (Finset.univ : Finset (Fin L)).biUnion P_div.cl := by
      have hsub_bi : (Finset.univ : Finset (Fin (L * p))).biUnion base ⊆
          (Finset.univ : Finset (Fin L)).biUnion P_div.cl := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
        let ca := finProdFinEquiv.symm j
        have hj_eq : j = finProdFinEquiv ca := (finProdFinEquiv.apply_symm_apply j).symm
        rw [hj_eq] at hvj
        refine Finset.mem_biUnion.mpr ⟨ca.1, Finset.mem_univ _, ?_⟩
        dsimp only [base, baseW] at hvj
        simp only [Equiv.symm_apply_apply] at hvj
        exact (Finset.union_subset (hsubIdx_sub ca.1 ca.2 0) (hsubIdx_sub ca.1 ca.2 1)) hvj
      refine Finset.eq_of_subset_of_card_le hsub_bi ?_
      have h1 : ((Finset.univ : Finset (Fin (L * p))).biUnion base).card = (L * p) * M_base := by
        rw [Finset.card_biUnion (fun j1 _ j2 _ hj => by
          dsimp only [base]
          rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨hbaseW_disj_all 0 0 j1 j2 (Or.inr hj), hbaseW_disj_all 0 1 j1 j2 (Or.inr hj)⟩,
                 ⟨hbaseW_disj_all 1 0 j1 j2 (Or.inr hj), hbaseW_disj_all 1 1 j1 j2 (Or.inr hj)⟩⟩)]
        calc ∑ j : Fin (L * p), (base j).card
            = ∑ _j : Fin (L * p), M_base := Finset.sum_congr rfl fun j _ => by
                dsimp only [base]
                rw [Finset.card_union_of_disjoint (hbaseW_disj_all 0 1 j j (Or.inl (by decide)))]
                dsimp only [baseW]; rw [cl_card P', cl_card P']; dsimp only [M_base]; omega
          _ = (L * p) * M_base := by simp
      have h2 : ((Finset.univ : Finset (Fin L)).biUnion P_div.cl).card = L * m_div := by
        rw [Finset.card_biUnion (fun c1 _ c2 _ hc => equalPartition_disj P_div hc)]
        calc ∑ c : Fin L, (P_div.cl c).card = ∑ _c : Fin L, m_div := Finset.sum_congr rfl fun c _ => cl_card P_div c
          _ = L * m_div := by simp
      rw [h1, h2]
      have hEq : (L * p) * M_base = L * m_div := by
        dsimp only [M_base, m_half]
        have hdm : 2 * p * (m_div / (2 * p)) = m_div := Nat.mul_div_cancel' hdiv
        calc (L * p) * (2 * (m_div / (2 * p))) = L * (2 * p * (m_div / (2 * p))) := by ring
          _ = L * m_div := by rw [hdm]
      omega
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, EqualPartition.exc]
    have hv_iff : (∀ j : Fin (L * p), v ∉ base j) ↔
        v ∉ (Finset.univ : Finset (Fin (L * p))).biUnion base := by
      simp [Finset.mem_biUnion]
    rw [hv_iff, hcov_base]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, EqualPartition.cl,
      Finset.mem_filter, not_exists]
    cases h : P_div.color v with
    | none => simp
    | some c => simp
  · -- Out-degree uniformity lower bound
    intro idx v a b
    have hdisj_c : ∀ c1 c2 : Fin L, c1 ≠ c2 →
        Disjoint ((Gs idx).filter (fun e => e.1 = v ∧ e.2 ∈ baseW b (finProdFinEquiv (c1, a))))
                 ((Gs idx).filter (fun e => e.1 = v ∧ e.2 ∈ baseW b (finProdFinEquiv (c2, a)))) := by
      intro c1 c2 hc
      rw [Finset.disjoint_left]
      intro e h1 h2
      have hne : finProdFinEquiv (c1, a) ≠ finProdFinEquiv (c2, a) := fun h =>
        hc (congrArg Prod.fst (finProdFinEquiv.injective h))
      exact Finset.disjoint_left.mp (hbaseW_disj_all b b _ _ (Or.inr hne))
        (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    have hbi_eq : (Gs idx).filter (fun e => e.1 = v ∧ ∃ c : Fin L, e.2 ∈ baseW b (finProdFinEquiv (c, a))) =
        (Finset.univ : Finset (Fin L)).biUnion
          (fun c => (Gs idx).filter (fun e => e.1 = v ∧ e.2 ∈ baseW b (finProdFinEquiv (c, a)))) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨he, h1, ⟨c, h2⟩⟩; exact ⟨c, he, h1, h2⟩
      · rintro ⟨c, he, h1, h2⟩; exact ⟨he, h1, ⟨c, h2⟩⟩
    rw [hbi_eq, Finset.card_biUnion (fun c1 _ c2 _ hc => hdisj_c c1 c2 hc)]
    push_cast
    have hterm : ∀ c : Fin L,
        ((1 - ε_ref) * (outCardInto (Gs idx) v (P_div.cl c) : ℝ) - ε_ref * (m_div : ℝ)) / (2 * (p : ℝ)) ≤
        (((Gs idx).filter (fun e => e.1 = v ∧ e.2 ∈ baseW b (finProdFinEquiv (c, a)))).card : ℝ) := by
      intro c
      have heq_w : baseW b (finProdFinEquiv (c, a)) = P'.cl (subIdx c a b) := by
        dsimp only [baseW]; simp
      rw [heq_w]
      change ((1 - ε_ref) * (outCardInto (Gs idx) v (P_div.cl c) : ℝ) - ε_ref * (m_div : ℝ)) / (2 * (p : ℝ)) ≤
        (outCardInto (Gs idx) v (P'.cl (subIdx c a b)) : ℝ)
      by_cases hbig : ε_ref * ((P_div.cl c).card : ℝ) ≤ (outCardInto (Gs idx) v (P_div.cl c) : ℝ)
      · have hu := (hunif_G idx v c (subIdx c a b) (hsubIdx_sub c a b)).1 hbig
        rw [abs_le] at hu
        have h2p_cast : ((2 * p : ℕ) : ℝ) = 2 * (p : ℝ) := by push_cast; ring
        rw [h2p_cast] at hu
        have h1 : (1 - ε_ref) * (outCardInto (Gs idx) v (P_div.cl c) : ℝ) / (2 * (p : ℝ)) ≤
            (outCardInto (Gs idx) v (P'.cl (subIdx c a b)) : ℝ) := by
          have : (outCardInto (Gs idx) v (P_div.cl c) : ℝ) / (2 * (p : ℝ)) -
              ε_ref * ((outCardInto (Gs idx) v (P_div.cl c) : ℝ) / (2 * (p : ℝ))) =
              (1 - ε_ref) * (outCardInto (Gs idx) v (P_div.cl c) : ℝ) / (2 * (p : ℝ)) := by ring
          linarith
        have hsub : ((1 - ε_ref) * (outCardInto (Gs idx) v (P_div.cl c) : ℝ) - ε_ref * (m_div : ℝ)) / (2 * (p : ℝ)) ≤
            (1 - ε_ref) * (outCardInto (Gs idx) v (P_div.cl c) : ℝ) / (2 * (p : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ ε_ref * (m_div : ℝ) := by positivity
          linarith
        linarith
      · push_neg at hbig
        rw [cl_card P_div c] at hbig
        have hnonpos : ((1 - ε_ref) * (outCardInto (Gs idx) v (P_div.cl c) : ℝ) - ε_ref * (m_div : ℝ)) / (2 * (p : ℝ)) ≤ 0 := by
          refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
          have : (1 - ε_ref) * (outCardInto (Gs idx) v (P_div.cl c) : ℝ) ≤ (outCardInto (Gs idx) v (P_div.cl c) : ℝ) := by
            have h0 : (0 : ℝ) ≤ (outCardInto (Gs idx) v (P_div.cl c) : ℝ) := by positivity
            nlinarith
          linarith
        have hnn : (0 : ℝ) ≤ (outCardInto (Gs idx) v (P'.cl (subIdx c a b)) : ℝ) := by positivity
        linarith
    have hsum_ge := Finset.sum_le_sum fun c (_ : c ∈ (Finset.univ : Finset (Fin L))) => hterm c
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_ge
    have hsum_out : (dOut (Gs idx) v : ℝ) - (P_div.exc.card : ℝ) ≤
        ∑ c : Fin L, (outCardInto (Gs idx) v (P_div.cl c) : ℝ) := by
      have htot : (outCardInto (Gs idx) v P_div.exc) +
          ∑ c : Fin L, outCardInto (Gs idx) v (P_div.cl c) = dOut (Gs idx) v := by
        have hbi : ((Finset.univ : Finset (Fin L)).biUnion
            (fun c => (Gs idx).filter (fun e => e.1 = v ∧ e.2 ∈ P_div.cl c))).card =
            ∑ c : Fin L, outCardInto (Gs idx) v (P_div.cl c) := by
          rw [Finset.card_biUnion]
          · rfl
          · intro c1 _ c2 _ hc
            rw [Finset.disjoint_left]
            intro e h1 h2
            exact Finset.disjoint_left.mp (equalPartition_disj P_div hc)
              (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
        rw [← hbi, outCardInto, ← Finset.card_union_of_disjoint]
        · congr 1; ext e
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
            true_and, EqualPartition.exc, EqualPartition.cl]
          constructor
          · rintro (⟨he, h1, _⟩ | ⟨c, he, h1, _⟩) <;> exact ⟨he, h1⟩
          · rintro ⟨he, h1⟩
            cases hc : P_div.color e.2 with
            | none => left; exact ⟨he, h1, rfl⟩
            | some c => right; exact ⟨c, he, h1, rfl⟩
        · rw [Finset.disjoint_left]
          intro e h1 h2
          rcases Finset.mem_biUnion.mp h2 with ⟨c, _, hc⟩
          have hn := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2.2).2
          have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).2.2).2
          rw [hn] at hs; exact Option.noConfusion hs
      have hexc_le : outCardInto (Gs idx) v P_div.exc ≤ P_div.exc.card := by
        unfold outCardInto
        calc ((Gs idx).filter (fun e => e.1 = v ∧ e.2 ∈ P_div.exc)).card
            = (((Gs idx).filter (fun e => e.1 = v ∧ e.2 ∈ P_div.exc)).image Prod.snd).card := by
              rw [Finset.card_image_of_injOn]
              intro e1 he1 e2 he2 h
              exact Prod.ext ((Finset.mem_filter.mp he1).2.1.trans (Finset.mem_filter.mp he2).2.1.symm) h
          _ ≤ P_div.exc.card := Finset.card_le_card fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
              exact (Finset.mem_filter.mp he).2.2
      have htotr : (outCardInto (Gs idx) v P_div.exc : ℝ) +
          ∑ c : Fin L, (outCardInto (Gs idx) v (P_div.cl c) : ℝ) = (dOut (Gs idx) v : ℝ) := by
        exact_mod_cast htot
      have hexc_ler : (outCardInto (Gs idx) v P_div.exc : ℝ) ≤ (P_div.exc.card : ℝ) := by
        exact_mod_cast hexc_le
      linarith
    have hLm_le_n : (L : ℝ) * (m_div : ℝ) ≤ (n : ℝ) := by
      have h1 := equalPartition_card_sum P_div
      have : L * m_div ≤ n := by omega
      exact_mod_cast this
    have hdiv_le : ((1 - ε_ref) * ((dOut (Gs idx) v : ℝ) - (P_div.exc.card : ℝ)) - ε_ref * (n : ℝ)) / (2 * (p : ℝ)) ≤
        ((1 - ε_ref) * (∑ c : Fin L, (outCardInto (Gs idx) v (P_div.cl c) : ℝ)) - (L : ℝ) * (ε_ref * (m_div : ℝ))) / (2 * (p : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 : (1 - ε_ref) * ((dOut (Gs idx) v : ℝ) - (P_div.exc.card : ℝ)) ≤
          (1 - ε_ref) * (∑ c : Fin L, (outCardInto (Gs idx) v (P_div.cl c) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_out (by linarith)
      have h2 : (L : ℝ) * (ε_ref * (m_div : ℝ)) ≤ ε_ref * (n : ℝ) := by nlinarith
      linarith
    exact hdiv_le.trans hsum_ge
  · -- In-degree uniformity lower bound (symmetric)
    intro idx v a b
    have hdisj_c : ∀ c1 c2 : Fin L, c1 ≠ c2 →
        Disjoint ((Gs idx).filter (fun e => e.2 = v ∧ e.1 ∈ baseW b (finProdFinEquiv (c1, a))))
                 ((Gs idx).filter (fun e => e.2 = v ∧ e.1 ∈ baseW b (finProdFinEquiv (c2, a)))) := by
      intro c1 c2 hc
      rw [Finset.disjoint_left]
      intro e h1 h2
      have hne : finProdFinEquiv (c1, a) ≠ finProdFinEquiv (c2, a) := fun h =>
        hc (congrArg Prod.fst (finProdFinEquiv.injective h))
      exact Finset.disjoint_left.mp (hbaseW_disj_all b b _ _ (Or.inr hne))
        (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    have hbi_eq : (Gs idx).filter (fun e => e.2 = v ∧ ∃ c : Fin L, e.1 ∈ baseW b (finProdFinEquiv (c, a))) =
        (Finset.univ : Finset (Fin L)).biUnion
          (fun c => (Gs idx).filter (fun e => e.2 = v ∧ e.1 ∈ baseW b (finProdFinEquiv (c, a)))) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨he, h1, ⟨c, h2⟩⟩; exact ⟨c, he, h1, h2⟩
      · rintro ⟨c, he, h1, h2⟩; exact ⟨he, h1, ⟨c, h2⟩⟩
    rw [hbi_eq, Finset.card_biUnion (fun c1 _ c2 _ hc => hdisj_c c1 c2 hc)]
    push_cast
    have hterm : ∀ c : Fin L,
        ((1 - ε_ref) * (inCardInto (Gs idx) v (P_div.cl c) : ℝ) - ε_ref * (m_div : ℝ)) / (2 * (p : ℝ)) ≤
        (((Gs idx).filter (fun e => e.2 = v ∧ e.1 ∈ baseW b (finProdFinEquiv (c, a)))).card : ℝ) := by
      intro c
      have heq_w : baseW b (finProdFinEquiv (c, a)) = P'.cl (subIdx c a b) := by
        dsimp only [baseW]; simp
      rw [heq_w]
      change ((1 - ε_ref) * (inCardInto (Gs idx) v (P_div.cl c) : ℝ) - ε_ref * (m_div : ℝ)) / (2 * (p : ℝ)) ≤
        (inCardInto (Gs idx) v (P'.cl (subIdx c a b)) : ℝ)
      by_cases hbig : ε_ref * ((P_div.cl c).card : ℝ) ≤ (inCardInto (Gs idx) v (P_div.cl c) : ℝ)
      · have hu := (hunif_G idx v c (subIdx c a b) (hsubIdx_sub c a b)).2 hbig
        rw [abs_le] at hu
        have h2p_cast : ((2 * p : ℕ) : ℝ) = 2 * (p : ℝ) := by push_cast; ring
        rw [h2p_cast] at hu
        have h1 : (1 - ε_ref) * (inCardInto (Gs idx) v (P_div.cl c) : ℝ) / (2 * (p : ℝ)) ≤
            (inCardInto (Gs idx) v (P'.cl (subIdx c a b)) : ℝ) := by
          have : (inCardInto (Gs idx) v (P_div.cl c) : ℝ) / (2 * (p : ℝ)) -
              ε_ref * ((inCardInto (Gs idx) v (P_div.cl c) : ℝ) / (2 * (p : ℝ))) =
              (1 - ε_ref) * (inCardInto (Gs idx) v (P_div.cl c) : ℝ) / (2 * (p : ℝ)) := by ring
          linarith
        have hsub : ((1 - ε_ref) * (inCardInto (Gs idx) v (P_div.cl c) : ℝ) - ε_ref * (m_div : ℝ)) / (2 * (p : ℝ)) ≤
            (1 - ε_ref) * (inCardInto (Gs idx) v (P_div.cl c) : ℝ) / (2 * (p : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ ε_ref * (m_div : ℝ) := by positivity
          linarith
        linarith
      · push_neg at hbig
        rw [cl_card P_div c] at hbig
        have hnonpos : ((1 - ε_ref) * (inCardInto (Gs idx) v (P_div.cl c) : ℝ) - ε_ref * (m_div : ℝ)) / (2 * (p : ℝ)) ≤ 0 := by
          refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
          have : (1 - ε_ref) * (inCardInto (Gs idx) v (P_div.cl c) : ℝ) ≤ (inCardInto (Gs idx) v (P_div.cl c) : ℝ) := by
            have h0 : (0 : ℝ) ≤ (inCardInto (Gs idx) v (P_div.cl c) : ℝ) := by positivity
            nlinarith
          linarith
        have hnn : (0 : ℝ) ≤ (inCardInto (Gs idx) v (P'.cl (subIdx c a b)) : ℝ) := by positivity
        linarith
    have hsum_ge := Finset.sum_le_sum fun c (_ : c ∈ (Finset.univ : Finset (Fin L))) => hterm c
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_ge
    have hsum_in : (dIn (Gs idx) v : ℝ) - (P_div.exc.card : ℝ) ≤
        ∑ c : Fin L, (inCardInto (Gs idx) v (P_div.cl c) : ℝ) := by
      have htot : (inCardInto (Gs idx) v P_div.exc) +
          ∑ c : Fin L, inCardInto (Gs idx) v (P_div.cl c) = dIn (Gs idx) v := by
        have hbi : ((Finset.univ : Finset (Fin L)).biUnion
            (fun c => (Gs idx).filter (fun e => e.2 = v ∧ e.1 ∈ P_div.cl c))).card =
            ∑ c : Fin L, inCardInto (Gs idx) v (P_div.cl c) := by
          rw [Finset.card_biUnion]
          · rfl
          · intro c1 _ c2 _ hc
            rw [Finset.disjoint_left]
            intro e h1 h2
            exact Finset.disjoint_left.mp (equalPartition_disj P_div hc)
              (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
        rw [← hbi, inCardInto, ← Finset.card_union_of_disjoint]
        · congr 1; ext e
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
            true_and, EqualPartition.exc, EqualPartition.cl]
          constructor
          · rintro (⟨he, h1, _⟩ | ⟨c, he, h1, _⟩) <;> exact ⟨he, h1⟩
          · rintro ⟨he, h1⟩
            cases hc : P_div.color e.1 with
            | none => left; exact ⟨he, h1, rfl⟩
            | some c => right; exact ⟨c, he, h1, rfl⟩
        · rw [Finset.disjoint_left]
          intro e h1 h2
          rcases Finset.mem_biUnion.mp h2 with ⟨c, _, hc⟩
          have hn := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2.2).2
          have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).2.2).2
          rw [hn] at hs; exact Option.noConfusion hs
      have hexc_le : inCardInto (Gs idx) v P_div.exc ≤ P_div.exc.card := by
        unfold inCardInto
        calc ((Gs idx).filter (fun e => e.2 = v ∧ e.1 ∈ P_div.exc)).card
            = (((Gs idx).filter (fun e => e.2 = v ∧ e.1 ∈ P_div.exc)).image Prod.fst).card := by
              rw [Finset.card_image_of_injOn]
              intro e1 he1 e2 he2 h
              exact Prod.ext h ((Finset.mem_filter.mp he1).2.1.trans (Finset.mem_filter.mp he2).2.1.symm)
          _ ≤ P_div.exc.card := Finset.card_le_card fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
              exact (Finset.mem_filter.mp he).2.2
      have htotr : (inCardInto (Gs idx) v P_div.exc : ℝ) +
          ∑ c : Fin L, (inCardInto (Gs idx) v (P_div.cl c) : ℝ) = (dIn (Gs idx) v : ℝ) := by
        exact_mod_cast htot
      have hexc_ler : (inCardInto (Gs idx) v P_div.exc : ℝ) ≤ (P_div.exc.card : ℝ) := by
        exact_mod_cast hexc_le
      linarith
    have hLm_le_n : (L : ℝ) * (m_div : ℝ) ≤ (n : ℝ) := by
      have h1 := equalPartition_card_sum P_div
      have : L * m_div ≤ n := by omega
      exact_mod_cast this
    have hdiv_le : ((1 - ε_ref) * ((dIn (Gs idx) v : ℝ) - (P_div.exc.card : ℝ)) - ε_ref * (n : ℝ)) / (2 * (p : ℝ)) ≤
        ((1 - ε_ref) * (∑ c : Fin L, (inCardInto (Gs idx) v (P_div.cl c) : ℝ)) - (L : ℝ) * (ε_ref * (m_div : ℝ))) / (2 * (p : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 : (1 - ε_ref) * ((dIn (Gs idx) v : ℝ) - (P_div.exc.card : ℝ)) ≤
          (1 - ε_ref) * (∑ c : Fin L, (inCardInto (Gs idx) v (P_div.cl c) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_in (by linarith)
      have h2 : (L : ℝ) * (ε_ref * (m_div : ℝ)) ≤ ε_ref * (n : ℝ) := by nlinarith
      linarith
    exact hdiv_le.trans hsum_ge

end BaseRefinement

section PrimeShift

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Multiplication by `s + 1` modulo prime `p` as a permutation of `Fin p`. -/
noncomputable def mulModPerm {p : ℕ} (hp : Nat.Prime p) (s : Fin (p - 1)) : Equiv.Perm (Fin p) := by
  have hp_pos : 0 < p := hp.pos
  have hf_inj : Function.Injective (fun a : Fin p => (⟨((s.1 + 1) * a.1) % p, Nat.mod_lt _ hp_pos⟩ : Fin p)) := by
    intro a1 a2 h
    have hmod : ((s.1 + 1) * a1.1) % p = ((s.1 + 1) * a2.1) % p := congrArg Fin.val h
    have hcop : Nat.Coprime (s.1 + 1) p := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).symm
      intro hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hcongr : a1.1 ≡ a2.1 [MOD p] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
    exact Fin.ext (by
      rw [Nat.ModEq, Nat.mod_eq_of_lt a1.2, Nat.mod_eq_of_lt a2.2] at hcongr
      exact hcongr)
  exact Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hf_inj)

lemma mulModPerm_val {p : ℕ} (hp : Nat.Prime p) (s : Fin (p - 1)) (a : Fin p) :
    (mulModPerm hp s a).1 = ((s.1 + 1) * a.1) % p := rfl

/-- Key shift-separation property: for fixed `a : Fin p`,
`mulModPerm hp s (finRotate p a) - mulModPerm hp s a ≡ s + 1 (mod p)`. -/
lemma mulModPerm_finRotate_diff {p : ℕ} (hp : Nat.Prime p) (s1 s2 : Fin (p - 1)) (a1 a2 : Fin p)
    (h1 : mulModPerm hp s1 a1 = mulModPerm hp s2 a2)
    (h2 : mulModPerm hp s1 (finRotate p a1) = mulModPerm hp s2 (finRotate p a2)) :
    s1 = s2 := by
  have hp_pos : 0 < p := hp.pos
  have hrot : ∀ (s : Fin (p - 1)) (a : Fin p),
      (mulModPerm hp s (finRotate p a)).1 = ((mulModPerm hp s a).1 + (s.1 + 1)) % p := by
    intro s a
    rw [mulModPerm_val, mulModPerm_val, finRotate_val hp.two_le]
    have h1' : (s.1 + 1) * ((a.1 + 1) % p) ≡ (s.1 + 1) * (a.1 + 1) [MOD p] :=
      Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
    have h2' : ((s.1 + 1) * a.1) % p + (s.1 + 1) ≡ (s.1 + 1) * a.1 + (s.1 + 1) [MOD p] :=
      Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
    have h3' : (s.1 + 1) * (a.1 + 1) = (s.1 + 1) * a.1 + (s.1 + 1) := by ring
    rw [h3'] at h1'
    exact h1'.trans h2'.symm
  have hv1 : (mulModPerm hp s1 a1).1 = (mulModPerm hp s2 a2).1 := congrArg Fin.val h1
  have hv2 : (mulModPerm hp s1 (finRotate p a1)).1 = (mulModPerm hp s2 (finRotate p a2)).1 :=
    congrArg Fin.val h2
  rw [hrot s1 a1, hrot s2 a2, hv1] at hv2
  have hmod : s1.1 + 1 ≡ s2.1 + 1 [MOD p] := Nat.ModEq.add_left_cancel' _ hv2
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  exact Fin.ext (by omega)

/-- Counting residue classes of `t : Fin r_base` modulo `2 * p`:
for any target `q : Fin (2 * p)`, the number of `t : Fin r_base` with `t.1 % (2 * p) = q.1`
lies in `[r_base / (2 * p), r_base / (2 * p) + 1]`. -/
lemma card_mod_eq_bounds (r_base M : ℕ) (hM : 0 < M) (q : Fin M) :
    r_base / M ≤ (Finset.univ.filter (fun t : Fin r_base => t.1 % M = q.1)).card ∧
    (Finset.univ.filter (fun t : Fin r_base => t.1 % M = q.1)).card ≤ r_base / M + 1 := by
  set S := Finset.univ.filter (fun t : Fin r_base => t.1 % M = q.1)
  have hdiv : r_base = (r_base / M) * M + r_base % M := by
    rw [mul_comm]; exact (Nat.div_add_mod r_base M).symm
  have hlo : r_base / M ≤ S.card := by
    let f : Fin (r_base / M) → Fin r_base := fun k =>
      ⟨k.1 * M + q.1, by
        have hk : k.1 + 1 ≤ r_base / M := k.2
        have hmul : k.1 * M + M ≤ (r_base / M) * M := by
          calc k.1 * M + M = (k.1 + 1) * M := by ring
            _ ≤ (r_base / M) * M := Nat.mul_le_mul_right M hk
        have hq : q.1 < M := q.2
        omega⟩
    have hf_inj : Function.Injective f := by
      intro k1 k2 h
      have hv : k1.1 * M + q.1 = k2.1 * M + q.1 := congrArg Fin.val h
      have hmul : k1.1 * M = k2.1 * M := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hM hmul)
    have hf_mem : ∀ k : Fin (r_base / M), f k ∈ S := by
      intro k
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, f]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q.2]
    calc r_base / M = (Finset.univ : Finset (Fin (r_base / M))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ S.card := Finset.card_le_card (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact hf_mem k)
  have hhi : S.card ≤ r_base / M + 1 := by
    let g : Fin r_base → Fin (r_base / M + 1) := fun t =>
      ⟨t.1 / M, by
        have : t.1 / M ≤ r_base / M := Nat.div_le_div_right (le_of_lt t.2)
        omega⟩
    have hg_inj : Set.InjOn g S := by
      intro t1 ht1 t2 ht2 h
      have hq1 : t1.1 % M = q.1 := (Finset.mem_filter.mp ht1).2
      have hq2 : t2.1 % M = q.1 := (Finset.mem_filter.mp ht2).2
      have hd : t1.1 / M = t2.1 / M := congrArg Fin.val h
      have e1 := Nat.div_add_mod t1.1 M
      have e2 := Nat.div_add_mod t2.1 M
      exact Fin.ext (by rw [← e1, ← e2, hd, hq1, hq2])
    calc S.card = (S.image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ (Finset.univ : Finset (Fin (r_base / M + 1))).card := Finset.card_le_card (Finset.subset_univ _)
      _ = r_base / M + 1 := by simp
  exact ⟨hlo, hhi⟩

/-- Prime-shift extraction of `rp = r_base * (p - 1)` edge-disjoint slices `G_fac`
from `r_base` base 1-factors `F_base` on `R0`, with equitable `(pPerm, rShift, wHalf)`
bucket counts across all `2 * p` pairs `(a, b) ∈ Fin p × Fin 2`. -/
theorem prime_shift_slices
    {L p r_base : ℕ} {ε_slice β₁ : ℝ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    {D H2 H_bridge H_trim : Finset (V × V)}
    {R0 : Finset (Fin L × Fin L)}
    {base : Fin (L * p) → Finset V}
    (hbase_disj : ∀ a b : Fin (L * p), a ≠ b → Disjoint (base a) (base b))
    {σ0_base : Fin r_base → Equiv.Perm (Fin L)}
    (hσ0_base : ∀ t : Fin r_base, ∀ c : Fin L, (c, σ0_base t c) ∈ R0)
    {F_base : Fin r_base → Finset (V × V)}
    (hF_sub : ∀ t, F_base t ⊆ D)
    (hF_disj : ∀ t1 t2, t1 ≠ t2 → Disjoint (F_base t1) (F_base t2))
    (hF_H2 : ∀ t, Disjoint (F_base t) H2)
    (hF_Hbr : ∀ t, Disjoint (F_base t) H_bridge)
    (hF_Htr : ∀ t, Disjoint (F_base t) H_trim)
    (hF_reg : ∀ t : Fin r_base, ∀ c : Fin L, ∀ a1 a2 : Fin p,
      IsEpsDRegular ε_slice β₁ (F_base t)
        (base (finProdFinEquiv (c, a1))) (base (finProdFinEquiv (σ0_base t c, a2)))) :
    let rp := r_base * (p - 1)
    ∃ (pPerm : Fin rp → Equiv.Perm (Fin p))
      (rShift : Fin rp → Fin p)
      (wHalf : Fin rp → Fin 2)
      (σ0 : Fin rp → Equiv.Perm (Fin L))
      (G_fac : Fin rp → Finset (V × V)),
      (∀ i : Fin rp, ∀ c : Fin L, (c, σ0 i c) ∈ R0) ∧
      (∀ i : Fin rp, G_fac i ⊆ D) ∧
      (∀ i j : Fin rp, i ≠ j → Disjoint (G_fac i) (G_fac j)) ∧
      (∀ i : Fin rp, Disjoint (G_fac i) H2) ∧
      (∀ i : Fin rp, Disjoint (G_fac i) H_bridge) ∧
      (∀ i : Fin rp, Disjoint (G_fac i) H_trim) ∧
      (∀ i : Fin rp, ∀ j : Fin (L * p),
        IsEpsDRegular ε_slice β₁ (G_fac i)
          (base (sliceBasePerm (pPerm i) j))
          (base (sliceBasePerm (pPerm i) (liftPerm (σ0 i) j)))) ∧
      (∀ (a : Fin p) (b : Fin 2),
        (r_base / (2 * p)) * (p - 1) ≤
          (Finset.univ.filter (fun i : Fin rp =>
            pPerm i (finRotate p (rShift i)) = a ∧ wHalf i = b)).card ∧
        (Finset.univ.filter (fun i : Fin rp =>
            pPerm i (finRotate p (rShift i)) = a ∧ wHalf i = b)).card ≤
          (r_base / (2 * p) + 1) * (p - 1)) ∧
      (∀ (a : Fin p) (b : Fin 2),
        (r_base / (2 * p)) * (p - 1) ≤
          (Finset.univ.filter (fun i : Fin rp =>
            pPerm i (rShift i) = a ∧ wHalf i = b)).card ∧
        (Finset.univ.filter (fun i : Fin rp =>
            pPerm i (rShift i) = a ∧ wHalf i = b)).card ≤
          (r_base / (2 * p) + 1) * (p - 1)) := by
  classical
  have hp_pos : 0 < p := hp.pos
  set rp := r_base * (p - 1)
  let tOf : Fin rp → Fin r_base := fun i => (finProdFinEquiv.symm i).1
  let sOf : Fin rp → Fin (p - 1) := fun i => (finProdFinEquiv.symm i).2
  let pPerm : Fin rp → Equiv.Perm (Fin p) := fun i => mulModPerm hp (sOf i)
  let rShift : Fin rp → Fin p := fun i =>
    (pPerm i).symm ⟨(tOf i).1 % p, Nat.mod_lt _ hp_pos⟩
  let wHalf : Fin rp → Fin 2 := fun i =>
    ⟨((tOf i).1 / p) % 2, Nat.mod_lt _ (by decide)⟩
  let σ0 : Fin rp → Equiv.Perm (Fin L) := fun i => σ0_base (tOf i)
  let G_fac : Fin rp → Finset (V × V) := fun i =>
    (Finset.univ : Finset (Fin (L * p))).biUnion (fun j =>
      pairPart (F_base (tOf i))
        (base (sliceBasePerm (pPerm i) j))
        (base (sliceBasePerm (pPerm i) (liftPerm (σ0 i) j))))
  have hGfac_sub_F : ∀ i : Fin rp, G_fac i ⊆ F_base (tOf i) := by
    intro i e he
    rcases Finset.mem_biUnion.mp he with ⟨j, _, hj⟩
    exact (Finset.mem_filter.mp hj).1
  refine ⟨pPerm, rShift, wHalf, σ0, G_fac, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i c; exact hσ0_base (tOf i) c
  · intro i; exact (hGfac_sub_F i).trans (hF_sub (tOf i))
  · intro i1 i2 hne
    by_cases ht : tOf i1 = tOf i2
    · have hs : sOf i1 ≠ sOf i2 := by
        intro hs_eq
        apply hne
        exact finProdFinEquiv.symm.injective (Prod.ext ht hs_eq)
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_biUnion.mp he1 with ⟨j1, _, hj1⟩
      rcases Finset.mem_biUnion.mp he2 with ⟨j2, _, hj2⟩
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2
      have heq1 : sliceBasePerm (pPerm i1) j1 = sliceBasePerm (pPerm i2) j2 := by
        by_contra hdiff
        exact Finset.disjoint_left.mp (hbase_disj _ _ hdiff) h1.1 h2.1
      have heq2 : sliceBasePerm (pPerm i1) (liftPerm (σ0 i1) j1) =
          sliceBasePerm (pPerm i2) (liftPerm (σ0 i2) j2) := by
        by_contra hdiff
        exact Finset.disjoint_left.mp (hbase_disj _ _ hdiff) h1.2 h2.2
      let ca1 := finProdFinEquiv.symm j1
      let ca2 := finProdFinEquiv.symm j2
      have hj1_eq : j1 = finProdFinEquiv ca1 := (finProdFinEquiv.apply_symm_apply j1).symm
      have hj2_eq : j2 = finProdFinEquiv ca2 := (finProdFinEquiv.apply_symm_apply j2).symm
      rw [hj1_eq, hj2_eq, sliceBasePerm_apply_pair, sliceBasePerm_apply_pair] at heq1
      have hp1 := Prod.mk.inj (finProdFinEquiv.injective heq1)
      rw [hj1_eq, hj2_eq, liftPerm_apply_pair, liftPerm_apply_pair,
        sliceBasePerm_apply_pair, sliceBasePerm_apply_pair] at heq2
      have hp2 := Prod.mk.inj (finProdFinEquiv.injective heq2)
      exact hs (mulModPerm_finRotate_diff hp (sOf i1) (sOf i2) ca1.2 ca2.2 hp1.2 hp2.2)
    · exact Disjoint.mono (hGfac_sub_F i1) (hGfac_sub_F i2) (hF_disj (tOf i1) (tOf i2) ht)
  · intro i; exact Disjoint.mono_left (hGfac_sub_F i) (hF_H2 (tOf i))
  · intro i; exact Disjoint.mono_left (hGfac_sub_F i) (hF_Hbr (tOf i))
  · intro i; exact Disjoint.mono_left (hGfac_sub_F i) (hF_Htr (tOf i))
  · intro i j
    let ca := finProdFinEquiv.symm j
    have hj_eq : j = finProdFinEquiv ca := (finProdFinEquiv.apply_symm_apply j).symm
    have hpd_eq : ∀ X Y : Finset V,
        X ⊆ base (sliceBasePerm (pPerm i) j) →
        Y ⊆ base (sliceBasePerm (pPerm i) (liftPerm (σ0 i) j)) →
        pairDensity (G_fac i) X Y = pairDensity (F_base (tOf i)) X Y := by
      intro X Y hX hY
      have hpp : pairPart (G_fac i) X Y = pairPart (F_base (tOf i)) X Y := by
        ext e
        simp only [pairPart, Finset.mem_filter]
        constructor
        · rintro ⟨he, h1, h2⟩; exact ⟨hGfac_sub_F i he, h1, h2⟩
        · rintro ⟨he, h1, h2⟩
          refine ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩, h1, h2⟩
          exact Finset.mem_filter.mpr ⟨he, hX h1, hY h2⟩
      unfold pairDensity pairArcCard
      exact congrArg (fun S => (S.card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))) hpp
    have hbase_reg : IsEpsDRegular ε_slice β₁ (F_base (tOf i))
        (base (sliceBasePerm (pPerm i) j))
        (base (sliceBasePerm (pPerm i) (liftPerm (σ0 i) j))) := by
      rw [hj_eq, liftPerm_apply_pair, sliceBasePerm_apply_pair, sliceBasePerm_apply_pair]
      exact hF_reg (tOf i) ca.1 (pPerm i ca.2) (pPerm i (finRotate p ca.2))
    refine ⟨fun X Y hX hY hXc hYc => ?_, ?_⟩
    · rw [hpd_eq _ _ Finset.Subset.rfl Finset.Subset.rfl, hpd_eq X Y hX hY]
      exact hbase_reg.1 X Y hX hY hXc hYc
    · rw [hpd_eq _ _ Finset.Subset.rfl Finset.Subset.rfl]; exact hbase_reg.2
  · -- Bucket count for (pPerm i (finRotate p (rShift i)), wHalf i) = (a, b)
    intro a b
    -- For each fixed s : Fin (p - 1), pPerm (t, s) (finRotate p (rShift (t, s))) = (t % p + (s + 1)) % p
    -- which equals a iff t % p = (a + p - (s + 1)) % p!
    -- Combined with (t / p) % 2 = b, this is equivalent to t % (2 * p) = q(s, a, b)!
    have hcard_eq :
        (Finset.univ.filter (fun i : Fin rp =>
          pPerm i (finRotate p (rShift i)) = a ∧ wHalf i = b)).card =
        ∑ s : Fin (p - 1),
          (Finset.univ.filter (fun t : Fin r_base =>
            mulModPerm hp s (finRotate p ((mulModPerm hp s).symm ⟨t.1 % p, Nat.mod_lt _ hp_pos⟩)) = a ∧
            (⟨(t.1 / p) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = b)).card := by
      have h1 : (Finset.univ.filter (fun i : Fin rp =>
            pPerm i (finRotate p (rShift i)) = a ∧ wHalf i = b)).card =
          (Finset.univ.filter (fun ts : Fin r_base × Fin (p - 1) =>
            mulModPerm hp ts.2 (finRotate p ((mulModPerm hp ts.2).symm ⟨ts.1.1 % p, Nat.mod_lt _ hp_pos⟩)) = a ∧
            (⟨(ts.1.1 / p) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = b)).card := by
        refine Finset.card_bij (fun i _ => finProdFinEquiv.symm i) (fun i hi => ?_)
          (fun _ _ _ _ h => finProdFinEquiv.symm.injective h) (fun ts hts => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
        · refine ⟨finProdFinEquiv ts, ?_, Equiv.symm_apply_apply _ _⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hts ⊢
          simp only [pPerm, rShift, wHalf, tOf, sOf, Equiv.symm_apply_apply]
          exact hts
      rw [h1]
      have hbi : Finset.univ.filter (fun ts : Fin r_base × Fin (p - 1) =>
            mulModPerm hp ts.2 (finRotate p ((mulModPerm hp ts.2).symm ⟨ts.1.1 % p, Nat.mod_lt _ hp_pos⟩)) = a ∧
            (⟨(ts.1.1 / p) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = b) =
          (Finset.univ : Finset (Fin (p - 1))).biUnion (fun s =>
            (Finset.univ.filter (fun t : Fin r_base =>
              mulModPerm hp s (finRotate p ((mulModPerm hp s).symm ⟨t.1 % p, Nat.mod_lt _ hp_pos⟩)) = a ∧
              (⟨(t.1 / p) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = b)).image (fun t => (t, s))) := by
        ext ⟨t, s⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · intro h; exact ⟨s, t, h, rfl⟩
        · rintro ⟨s', t', ht', hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ht'
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.card_image_of_injective _ (fun t1 t2 h => (Prod.mk.inj h).1)]
      · intro s1 _ s2 _ hs
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, h2⟩
        exact hs (Prod.mk.inj h2).2.symm
    rw [hcard_eq]
    have hper_s : ∀ s : Fin (p - 1),
        r_base / (2 * p) ≤
          (Finset.univ.filter (fun t : Fin r_base =>
            mulModPerm hp s (finRotate p ((mulModPerm hp s).symm ⟨t.1 % p, Nat.mod_lt _ hp_pos⟩)) = a ∧
            (⟨(t.1 / p) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = b)).card ∧
        (Finset.univ.filter (fun t : Fin r_base =>
            mulModPerm hp s (finRotate p ((mulModPerm hp s).symm ⟨t.1 % p, Nat.mod_lt _ hp_pos⟩)) = a ∧
            (⟨(t.1 / p) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = b)).card ≤
          r_base / (2 * p) + 1 := by
      intro s
      -- Let a' = mulModPerm hp s ((finRotate p).symm ((mulModPerm hp s).symm a))
      let a' : Fin p := mulModPerm hp s ((finRotate p).symm ((mulModPerm hp s).symm a))
      let q : Fin (2 * p) := ⟨b.1 * p + a'.1, by have := b.2; have := a'.2; nlinarith⟩
      have hfilt : Finset.univ.filter (fun t : Fin r_base =>
            mulModPerm hp s (finRotate p ((mulModPerm hp s).symm ⟨t.1 % p, Nat.mod_lt _ hp_pos⟩)) = a ∧
            (⟨(t.1 / p) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = b) =
          Finset.univ.filter (fun t : Fin r_base => t.1 % (2 * p) = q.1) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have ha_iff : mulModPerm hp s (finRotate p ((mulModPerm hp s).symm ⟨t.1 % p, Nat.mod_lt _ hp_pos⟩)) = a ↔
            t.1 % p = a'.1 := by
          constructor
          · intro h
            have h1 := congrArg (mulModPerm hp s).symm h
            rw [Equiv.symm_apply_apply] at h1
            have h2 := congrArg (finRotate p).symm h1
            rw [Equiv.symm_apply_apply] at h2
            have h3 := congrArg (mulModPerm hp s) h2
            rw [Equiv.apply_symm_apply] at h3
            exact congrArg Fin.val h3
          · intro h
            have h1 : (⟨t.1 % p, Nat.mod_lt _ hp_pos⟩ : Fin p) = a' := Fin.ext h
            rw [h1]
            dsimp only [a']
            rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have hb_iff : (⟨(t.1 / p) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = b ↔ (t.1 / p) % 2 = b.1 :=
          ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
        rw [ha_iff, hb_iff]
        have hmod2p : t.1 % (2 * p) = ((t.1 / p) % 2) * p + t.1 % p := by
          have h1 := Nat.div_add_mod t.1 p
          have h2 := Nat.div_add_mod (t.1 / p) 2
          have h3 : t.1 = (t.1 / p / 2) * (2 * p) + (((t.1 / p) % 2) * p + t.1 % p) := by
            nlinarith
          have hlt : ((t.1 / p) % 2) * p + t.1 % p < 2 * p := by
            have := Nat.mod_lt (t.1 / p) (by decide : 0 < 2)
            have := Nat.mod_lt t.1 hp_pos
            nlinarith
          conv_lhs => rw [h3]
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
        rw [hmod2p]
        dsimp only [q]
        constructor
        · rintro ⟨h1, h2⟩; rw [h1, h2]
        · intro h
          have hlt1 : t.1 % p < p := Nat.mod_lt _ hp_pos
          have hlt2 : a'.1 < p := a'.2
          have hltb1 : (t.1 / p) % 2 < 2 := Nat.mod_lt _ (by decide)
          have hltb2 : b.1 < 2 := b.2
          constructor
          · have hmod : (((t.1 / p) % 2) * p + t.1 % p) % p = (b.1 * p + a'.1) % p :=
              congrArg (· % p) h
            rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
              Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
            exact hmod
          · have hdiv : (((t.1 / p) % 2) * p + t.1 % p) / p = (b.1 * p + a'.1) / p :=
              congrArg (· / p) h
            rw [mul_comm ((t.1 / p) % 2) p, mul_comm b.1 p,
              Nat.mul_add_div hp_pos, Nat.mul_add_div hp_pos,
              Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2, add_zero, add_zero] at hdiv
            exact hdiv
      rw [hfilt]
      exact card_mod_eq_bounds r_base (2 * p) (by omega) q
    constructor
    · calc (r_base / (2 * p)) * (p - 1)
          = ∑ _s : Fin (p - 1), (r_base / (2 * p)) := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun s _ => (hper_s s).1
    · calc _ ≤ ∑ _s : Fin (p - 1), (r_base / (2 * p) + 1) := Finset.sum_le_sum fun s _ => (hper_s s).2
        _ = (r_base / (2 * p) + 1) * (p - 1) := by simp [mul_comm]
  · -- Bucket count for (pPerm i (rShift i), wHalf i) = (a, b)
    intro a b
    have hcard_eq :
        (Finset.univ.filter (fun i : Fin rp => pPerm i (rShift i) = a ∧ wHalf i = b)).card =
        (p - 1) * (Finset.univ.filter (fun t : Fin r_base =>
          t.1 % p = a.1 ∧ (t.1 / p) % 2 = b.1)).card := by
      have h1 : (Finset.univ.filter (fun i : Fin rp => pPerm i (rShift i) = a ∧ wHalf i = b)).card =
          (Finset.univ.filter (fun ts : Fin r_base × Fin (p - 1) =>
            ts.1.1 % p = a.1 ∧ (ts.1.1 / p) % 2 = b.1)).card := by
        refine Finset.card_bij (fun i _ => finProdFinEquiv.symm i) (fun i hi => ?_)
          (fun _ _ _ _ h => finProdFinEquiv.symm.injective h) (fun ts hts => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pPerm, rShift, wHalf,
            Equiv.apply_symm_apply] at hi ⊢
          exact ⟨congrArg Fin.val hi.1, congrArg Fin.val hi.2⟩
        · refine ⟨finProdFinEquiv ts, ?_, Equiv.symm_apply_apply _ _⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hts ⊢
          simp only [pPerm, rShift, wHalf, tOf, sOf, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
          exact ⟨Fin.ext hts.1, Fin.ext hts.2⟩
      rw [h1]
      have hprod : Finset.univ.filter (fun ts : Fin r_base × Fin (p - 1) =>
            ts.1.1 % p = a.1 ∧ (ts.1.1 / p) % 2 = b.1) =
          (Finset.univ.filter (fun t : Fin r_base => t.1 % p = a.1 ∧ (t.1 / p) % 2 = b.1)) ×ˢ
            (Finset.univ : Finset (Fin (p - 1))) := by
        ext ⟨t, s⟩; simp
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    rw [hcard_eq]
    let q : Fin (2 * p) := ⟨b.1 * p + a.1, by have := b.2; have := a.2; nlinarith⟩
    have hfilt : Finset.univ.filter (fun t : Fin r_base => t.1 % p = a.1 ∧ (t.1 / p) % 2 = b.1) =
        Finset.univ.filter (fun t : Fin r_base => t.1 % (2 * p) = q.1) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmod2p : t.1 % (2 * p) = ((t.1 / p) % 2) * p + t.1 % p := by
        have h1 := Nat.div_add_mod t.1 p
        have h2 := Nat.div_add_mod (t.1 / p) 2
        have h3 : t.1 = (t.1 / p / 2) * (2 * p) + (((t.1 / p) % 2) * p + t.1 % p) := by nlinarith
        have hlt : ((t.1 / p) % 2) * p + t.1 % p < 2 * p := by
          have := Nat.mod_lt (t.1 / p) (by decide : 0 < 2)
          have := Nat.mod_lt t.1 hp_pos
          nlinarith
        conv_lhs => rw [h3]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
      rw [hmod2p]; dsimp only [q]
      constructor
      · rintro ⟨h1, h2⟩; rw [h1, h2]
      · intro h
        have hlt1 : t.1 % p < p := Nat.mod_lt _ hp_pos
        have hlt2 : a.1 < p := a.2
        constructor
        · have hmod : (((t.1 / p) % 2) * p + t.1 % p) % p = (b.1 * p + a.1) % p :=
            congrArg (· % p) h
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
          exact hmod
        · have hdiv : (((t.1 / p) % 2) * p + t.1 % p) / p = (b.1 * p + a.1) / p :=
            congrArg (· / p) h
          rw [mul_comm ((t.1 / p) % 2) p, mul_comm b.1 p,
            Nat.mul_add_div hp_pos, Nat.mul_add_div hp_pos,
            Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2, add_zero, add_zero] at hdiv
          exact hdiv
    rw [hfilt]
    have hb := card_mod_eq_bounds r_base (2 * p) (by omega) q
    constructor
    · rw [mul_comm (r_base / (2 * p))]; exact Nat.mul_le_mul_left (p - 1) hb.1
    · rw [mul_comm (r_base / (2 * p) + 1)]; exact Nat.mul_le_mul_left (p - 1) hb.2

end PrimeShift

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.RefineShift
