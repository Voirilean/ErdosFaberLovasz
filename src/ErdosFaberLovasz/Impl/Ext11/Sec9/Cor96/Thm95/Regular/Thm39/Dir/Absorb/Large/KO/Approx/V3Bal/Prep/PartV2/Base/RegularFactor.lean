import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Flow.P43.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.SupplyDemand

/-!
# Reduced Digraph `R0`, Regular `r_base`-Factor Extraction, and Lemma 3.7 Splitting

Handles:
1. Trimming an `EqualPartition V L m_reg` to `P_div : EqualPartition V L m_div` with
   `d_div ∣ m_div`, preserving `2 * ε`-regularity and cluster-pair densities.
2. Minimum semidegree `(3 * α / 4) * L` and looplessness of `R0 = reducedHighGraph ε_35 d'_35 P_reg G'`.
3. Direct 3-case cut verification for `Q` on `R0` using the exact regular-digraph
   identity `e_D(A, B) = r * (|A| + |B| - n) + e_D(Aᶜ, Bᶜ)` and robust `(ν, τ)`-outexpansion
   of `D`, yielding an `r_base`-regular sub-multidigraph `Q* ≤ Q` and `r_base` 1-factors
   `σ0_base : Fin r_base → Equiv.Perm (Fin L)` in `R0` via `prop43_fixed`.
4. Uniform grid-discretized application of `Lemma 3.7` across all `(u, v) ∈ R0` to
   produce pairwise edge-disjoint `H2`, `H_bridge`, and `F_base : Fin r_base → Finset (V × V)`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.RegularFactor

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Flow.P43
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.SupplyDemand

section TrimPartition

variable {V : Type} [Fintype V] [DecidableEq V]

lemma cl_card {L m : ℕ} (P : EqualPartition V L m) (i : Fin L) :
    (P.cl i).card = m := P.hcard i

lemma equalPartition_disj {L m : ℕ} (P : EqualPartition V L m)
    {i j : Fin L} (hij : i ≠ j) : Disjoint (P.cl i) (P.cl j) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  have hc1 := (Finset.mem_filter.mp h1).2
  have hc2 := (Finset.mem_filter.mp h2).2
  exact hij (Option.some.inj (hc1.symm.trans hc2))

lemma equalPartition_card_sum {L m : ℕ} (P : EqualPartition V L m) :
    P.exc.card + L * m = Fintype.card V := by
  have h1 : P.exc ∪ (Finset.univ : Finset (Fin L)).biUnion P.cl = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      EqualPartition.exc, EqualPartition.cl, Finset.mem_filter, iff_true]
    cases h : P.color v with
    | none => left; rfl
    | some i => right; exact ⟨i, rfl⟩
  have hdisj : Disjoint P.exc ((Finset.univ : Finset (Fin L)).biUnion P.cl) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hnone := (Finset.mem_filter.mp hv1).2
    rcases Finset.mem_biUnion.mp hv2 with ⟨i, _, hi⟩
    have hsome := (Finset.mem_filter.mp hi).2
    rw [hnone] at hsome
    exact Option.noConfusion hsome
  have hcard_u : (Finset.univ : Finset V).card =
      P.exc.card + ((Finset.univ : Finset (Fin L)).biUnion P.cl).card := by
    rw [← h1, Finset.card_union_of_disjoint hdisj]
  have hbi : ((Finset.univ : Finset (Fin L)).biUnion P.cl).card = L * m := by
    rw [Finset.card_biUnion (fun i _ j _ hij => equalPartition_disj P hij)]
    calc ∑ i ∈ (Finset.univ : Finset (Fin L)), (P.cl i).card
        = ∑ _i ∈ (Finset.univ : Finset (Fin L)), m :=
          Finset.sum_congr rfl fun i _ => P.hcard i
      _ = L * m := by simp
  rw [Finset.card_univ] at hcard_u
  omega

/-- Trim `< d_div` vertices from each cluster of `P` into `exc` so the new cluster size
`m_div = (m_reg / d_div) * d_div` is divisible by `d_div`. -/
lemma trimEqualPartition {L m_reg : ℕ} (P : EqualPartition V L m_reg) (d_div : ℕ) :
    ∃ P_div : EqualPartition V L ((m_reg / d_div) * d_div),
      (∀ i : Fin L, P_div.cl i ⊆ P.cl i) ∧
      P_div.exc.card = P.exc.card + L * (m_reg % d_div) := by
  classical
  set m_div := (m_reg / d_div) * d_div
  have hm_le : m_div ≤ m_reg := Nat.div_mul_le_self m_reg d_div
  have hex : ∀ i : Fin L, ∃ S : Finset V, S ⊆ P.cl i ∧ S.card = m_div := fun i =>
    Finset.exists_subset_card_eq (by rw [cl_card P i]; exact hm_le)
  choose S hS_sub hS_card using hex
  let col : V → Option (Fin L) := fun v =>
    match P.color v with
    | none => none
    | some i => if v ∈ S i then some i else none
  have hcl_eq : ∀ i : Fin L, Finset.univ.filter (fun v => col v = some i) = S i := by
    intro i; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, col]
    constructor
    · intro h
      cases hc : P.color v with
      | none => rw [hc] at h; exact Option.noConfusion h
      | some j =>
        rw [hc] at h; dsimp only at h
        by_cases hv : v ∈ S j
        · rw [if_pos hv] at h
          have hji : j = i := Option.some.inj h
          subst hji; exact hv
        · rw [if_neg hv] at h; exact Option.noConfusion h
    · intro hv
      have hmem : v ∈ P.cl i := hS_sub i hv
      have hc : P.color v = some i := (Finset.mem_filter.mp hmem).2
      rw [hc]; dsimp only; rw [if_pos hv]
  let P_div : EqualPartition V L m_div := ⟨col, fun i => by rw [hcl_eq i, hS_card i]⟩
  refine ⟨P_div, fun i => by change Finset.univ.filter (fun v => col v = some i) ⊆ P.cl i; rw [hcl_eq i]; exact hS_sub i, ?_⟩
  have h1 := equalPartition_card_sum P
  have h2 := equalPartition_card_sum P_div
  have hmod : m_div + m_reg % d_div = m_reg := by
    dsimp only [m_div]
    rw [mul_comm]
    exact Nat.div_add_mod m_reg d_div
  have hLmul : L * m_div + L * (m_reg % d_div) = L * m_reg := by
    rw [← Nat.mul_add, hmod]
  omega

/-- Trimming an `ε`-regular pair `(A, B)` to subsets `(A', B')` of at least half the size
preserves density within `ε` and gives `(2 * ε)`-regularity. -/
lemma isEpsRegular_trim {ε : ℝ} {G' : Finset (V × V)} {A B A' B' : Finset V}
    (hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2)
    (hreg : IsEpsRegular ε G' A B)
    (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hA'card : (A.card : ℝ) / 2 ≤ (A'.card : ℝ))
    (hB'card : (B.card : ℝ) / 2 ≤ (B'.card : ℝ)) :
    |pairDensity G' A' B' - pairDensity G' A B| ≤ ε ∧
    IsEpsRegular (2 * ε) G' A' B' := by
  have hA'_ge : ε * (A.card : ℝ) ≤ (A'.card : ℝ) := by
    have : ε * (A.card : ℝ) ≤ (1 / 2) * (A.card : ℝ) := by gcongr
    linarith
  have hB'_ge : ε * (B.card : ℝ) ≤ (B'.card : ℝ) := by
    have : ε * (B.card : ℝ) ≤ (1 / 2) * (B.card : ℝ) := by gcongr
    linarith
  have hdens : |pairDensity G' A' B' - pairDensity G' A B| ≤ ε := by
    rw [abs_sub_comm]
    exact hreg A' B' hA' hB' hA'_ge hB'_ge
  refine ⟨hdens, fun X Y hX hY hXcard hYcard => ?_⟩
  have hXge : ε * (A.card : ℝ) ≤ (X.card : ℝ) := by nlinarith
  have hYge : ε * (B.card : ℝ) ≤ (Y.card : ℝ) := by nlinarith
  have hXY := hreg X Y (hX.trans hA') (hY.trans hB') hXge hYge
  have htri := abs_sub_le (pairDensity G' A' B') (pairDensity G' A B) (pairDensity G' X Y)
  linarith

lemma isEpsRegular_mono {ε1 ε2 : ℝ} {G' : Finset (V × V)} {A B : Finset V}
    (h12 : ε1 ≤ ε2) (hreg : IsEpsRegular ε1 G' A B) : IsEpsRegular ε2 G' A B := by
  intro X Y hX hY hXcard hYcard
  have hX1 : ε1 * (A.card : ℝ) ≤ (X.card : ℝ) := le_trans (by gcongr) hXcard
  have hY1 : ε1 * (B.card : ℝ) ≤ (Y.card : ℝ) := le_trans (by gcongr) hYcard
  exact (hreg X Y hX hY hX1 hY1).trans h12

end TrimPartition

section ReducedGraphAndCut

variable {V : Type} [Fintype V] [DecidableEq V]

lemma reducedHighGraph_loopless (ε d' : ℝ) {L m : ℕ} (P : EqualPartition V L m)
    (G' : Finset (V × V)) : IsLooplessDigraph (reducedHighGraph ε d' P G') := by
  intro u hu
  simp only [reducedHighGraph, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact hu.1

lemma pairArcCard_eq_pairPart_card (G : Finset (V × V)) (A B : Finset V) :
    pairArcCard G A B = (pairPart G A B).card := rfl

lemma pairPart_sum_out (G : Finset (V × V)) (A B : Finset V) :
    (pairPart G A B).card = ∑ x ∈ A, (G.filter (fun e => e.1 = x ∧ e.2 ∈ B)).card := by
  have h : pairPart G A B = A.biUnion (fun x => G.filter (fun e => e.1 = x ∧ e.2 ∈ B)) := by
    ext e
    simp only [pairPart, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨he, h1, h2⟩; exact ⟨e.1, h1, he, rfl, h2⟩
    · rintro ⟨x, hx, he, rfl, h2⟩; exact ⟨he, hx, h2⟩
  rw [h, Finset.card_biUnion]
  intro x _ y _ hxy
  rw [Finset.disjoint_left]
  intro e h1 h2
  exact hxy ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)

lemma pairPart_sum_in (G : Finset (V × V)) (A B : Finset V) :
    (pairPart G A B).card = ∑ y ∈ B, (G.filter (fun e => e.2 = y ∧ e.1 ∈ A)).card := by
  have h : pairPart G A B = B.biUnion (fun y => G.filter (fun e => e.2 = y ∧ e.1 ∈ A)) := by
    ext e
    simp only [pairPart, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨he, h1, h2⟩; exact ⟨e.2, h2, he, rfl, h1⟩
    · rintro ⟨y, hy, he, rfl, h1⟩; exact ⟨he, h1, hy⟩
  rw [h, Finset.card_biUnion]
  intro x _ y _ hxy
  rw [Finset.disjoint_left]
  intro e h1 h2
  exact hxy ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)

lemma pairPart_card_le_mul (G : Finset (V × V)) (A B : Finset V) :
    (pairPart G A B).card ≤ A.card * B.card := by
  have hsub : pairPart G A B ⊆ A ×ˢ B := by
    intro e he
    have := Finset.mem_filter.mp he
    exact Finset.mem_product.mpr this.2
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_product])

lemma pairPart_biUnion_eq_sum {L : ℕ} {cl : Fin L → Finset V}
    (hdisj : ∀ i j : Fin L, i ≠ j → Disjoint (cl i) (cl j))
    (G : Finset (V × V)) (S T : Finset (Fin L)) :
    (pairPart G (S.biUnion cl) (T.biUnion cl)).card =
      ∑ u ∈ S, ∑ v ∈ T, (pairPart G (cl u) (cl v)).card := by
  have h1 : pairPart G (S.biUnion cl) (T.biUnion cl) =
      S.biUnion (fun u => T.biUnion (fun v => pairPart G (cl u) (cl v))) := by
    ext e
    simp only [pairPart, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨he, ⟨u, hu, he1⟩, ⟨v, hv, he2⟩⟩
      exact ⟨u, hu, v, hv, he, he1, he2⟩
    · rintro ⟨u, hu, v, hv, he, he1, he2⟩
      exact ⟨he, ⟨u, hu, he1⟩, ⟨v, hv, he2⟩⟩
  rw [h1, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_biUnion]
    intro v1 _ v2 _ hv
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact Finset.disjoint_left.mp (hdisj v1 v2 hv)
      (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  · intro u1 _ u2 _ hu
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨_, _, he1⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨_, _, he2⟩
    exact Finset.disjoint_left.mp (hdisj u1 u2 hu)
      (Finset.mem_filter.mp he1).2.1 (Finset.mem_filter.mp he2).2.1

/-- Exact identity for an `r`-regular digraph `D` on `n` vertices:
`e_D(A, B) + r * n = r * |A| + r * |B| + e_D(Aᶜ, Bᶜ)`. -/
lemma regular_digraph_cut_identity {n r : ℕ} (hVcard : Fintype.card V = n)
    {D : Finset (V × V)} (hDreg : IsDigraphRegular D r) (A B : Finset V) :
    (pairPart D A B).card + r * n =
      r * A.card + r * B.card + (pairPart D Aᶜ Bᶜ).card := by
  have hrow : (pairPart D A B).card + (pairPart D A Bᶜ).card = r * A.card := by
    rw [pairPart_sum_out, pairPart_sum_out, ← Finset.sum_add_distrib]
    calc ∑ x ∈ A, ((D.filter (fun e => e.1 = x ∧ e.2 ∈ B)).card +
            (D.filter (fun e => e.1 = x ∧ e.2 ∈ Bᶜ)).card)
        = ∑ x ∈ A, dOut D x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext e
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl]
            by_cases h : e.2 ∈ B <;> simp [h]
          · rw [Finset.disjoint_left]
            intro e h1 h2
            exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.2) (Finset.mem_filter.mp h1).2.2
      _ = ∑ _x ∈ A, r := Finset.sum_congr rfl fun x _ => (hDreg x).1
      _ = r * A.card := by simp [mul_comm]
  have hcol : (pairPart D A Bᶜ).card + (pairPart D Aᶜ Bᶜ).card = r * Bᶜ.card := by
    rw [pairPart_sum_in, pairPart_sum_in, ← Finset.sum_add_distrib]
    calc ∑ y ∈ Bᶜ, ((D.filter (fun e => e.2 = y ∧ e.1 ∈ A)).card +
            (D.filter (fun e => e.2 = y ∧ e.1 ∈ Aᶜ)).card)
        = ∑ y ∈ Bᶜ, dIn D y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext e
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl]
            by_cases h : e.1 ∈ A <;> simp [h]
          · rw [Finset.disjoint_left]
            intro e h1 h2
            exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).2.2) (Finset.mem_filter.mp h1).2.2
      _ = ∑ _y ∈ Bᶜ, r := Finset.sum_congr rfl fun y _ => (hDreg y).2
      _ = r * Bᶜ.card := by simp [mul_comm]
  have hBc : B.card + Bᶜ.card = n := by
    rw [Finset.card_compl, hVcard]
    have : B.card ≤ n := by rw [← hVcard]; exact Finset.card_le_univ B
    omega
  have hrmul : r * B.card + r * Bᶜ.card = r * n := by
    rw [← Nat.mul_add, hBc]
  omega

set_option maxHeartbeats 400000 in
/-- Minimum semidegree `(3 * α / 4) * L` of `R0 = reducedHighGraph ε_35 d'_35 P_reg G'`. -/
lemma reducedHighGraph_min_deg {α ε_35 d_reg d'_35 : ℝ} {L m n : ℕ}
    (hVcard : Fintype.card V = n) (hL_pos : 0 < L) (hm_pos : 0 < m)
    (hα0 : 0 ≤ α) (hd'0 : 0 ≤ d'_35)
    {P : EqualPartition V L m} {D G' : Finset (V × V)}
    (hG'_sub : G' ⊆ D)
    (hexc : (P.exc.card : ℝ) ≤ ε_35 * (n : ℝ))
    (hdegD : ∀ v : V, α * (n : ℝ) ≤ (dOut D v : ℝ) ∧ α * (n : ℝ) ≤ (dIn D v : ℝ))
    (hdegG' : ∀ v : V,
      (dOut D v : ℝ) - (d_reg + ε_35) * (n : ℝ) < (dOut G' v : ℝ) ∧
      (dIn D v : ℝ) - (d_reg + ε_35) * (n : ℝ) < (dIn G' v : ℝ))
    (hno_int : ∀ i : Fin L, ∀ a ∈ G', a.1 ∈ P.cl i → a.2 ∈ P.cl i → False)
    (hreg : ∀ i j : Fin L, i ≠ j → IsEpsRegular ε_35 G' (P.cl i) (P.cl j))
    (hsmall : d_reg + d'_35 + 2 * ε_35 ≤ α / 4) :
    ∀ u : Fin L,
      (3 * α / 4) * (L : ℝ) ≤ (dOut (reducedHighGraph ε_35 d'_35 P G') u : ℝ) ∧
      (3 * α / 4) * (L : ℝ) ≤ (dIn (reducedHighGraph ε_35 d'_35 P G') u : ℝ) := by
  classical
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hLm_le_n : (L : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have h := equalPartition_card_sum P
    have : L * m ≤ n := by omega
    exact_mod_cast this
  intro u
  set R0 := reducedHighGraph ε_35 d'_35 P G'
  constructor
  · -- Out-degree bound
    have hsum_lb : (m : ℝ) * (α - d_reg - ε_35) * (n : ℝ) ≤
        ∑ v ∈ P.cl u, (dOut G' v : ℝ) := by
      calc (m : ℝ) * (α - d_reg - ε_35) * (n : ℝ)
          = ∑ _v ∈ P.cl u, ((α - d_reg - ε_35) * (n : ℝ)) := by
            rw [Finset.sum_const, cl_card P u, nsmul_eq_mul]; ring
        _ ≤ ∑ v ∈ P.cl u, (dOut G' v : ℝ) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have h1 := (hdegD v).1
            have h2 := (hdegG' v).1
            linarith
    have hsum_eq : ∑ v ∈ P.cl u, dOut G' v =
        (pairPart G' (P.cl u) P.exc).card +
        ∑ w : Fin L, (pairPart G' (P.cl u) (P.cl w)).card := by
      have hcov : P.exc ∪ (Finset.univ : Finset (Fin L)).biUnion P.cl = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          EqualPartition.exc, EqualPartition.cl, Finset.mem_filter, iff_true]
        cases h : P.color x with
        | none => left; rfl
        | some i => right; exact ⟨i, rfl⟩
      have hdisj : Disjoint P.exc ((Finset.univ : Finset (Fin L)).biUnion P.cl) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_biUnion.mp hx2 with ⟨i, _, hi⟩
        have h1 : P.color x = none := (Finset.mem_filter.mp hx1).2
        have h2 : P.color x = some i := (Finset.mem_filter.mp hi).2
        rw [h1] at h2
        exact Option.noConfusion h2
      have htot : (pairPart G' (P.cl u) Finset.univ).card = ∑ v ∈ P.cl u, dOut G' v := by
        rw [pairPart_sum_out]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp [dOut]
      rw [← htot, ← hcov]
      have hsplit : pairPart G' (P.cl u) (P.exc ∪ (Finset.univ : Finset (Fin L)).biUnion P.cl) =
          pairPart G' (P.cl u) P.exc ∪ pairPart G' (P.cl u) ((Finset.univ : Finset (Fin L)).biUnion P.cl) := by
        ext e; simp only [pairPart, Finset.mem_union, Finset.mem_filter]; tauto
      rw [hsplit, Finset.card_union_of_disjoint]
      · congr 1
        have hbi : pairPart G' (P.cl u) ((Finset.univ : Finset (Fin L)).biUnion P.cl) =
            (Finset.univ : Finset (Fin L)).biUnion (fun w => pairPart G' (P.cl u) (P.cl w)) := by
          ext e; simp only [pairPart, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨he, h1, ⟨w, h2⟩⟩; exact ⟨w, he, h1, h2⟩
          · rintro ⟨w, he, h1, h2⟩; exact ⟨he, h1, ⟨w, h2⟩⟩
        rw [hbi, Finset.card_biUnion]
        intro w1 _ w2 _ hw
        rw [Finset.disjoint_left]
        intro e he1 he2
        exact Finset.disjoint_left.mp (equalPartition_disj P hw)
          (Finset.mem_filter.mp he1).2.2 (Finset.mem_filter.mp he2).2.2
      · rw [Finset.disjoint_left]
        intro e he1 he2
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_filter.mp he1).2.2 (Finset.mem_filter.mp he2).2.2
    have hexc_ub : ((pairPart G' (P.cl u) P.exc).card : ℝ) ≤ (m : ℝ) * (ε_35 * (n : ℝ)) := by
      have h1 : (pairPart G' (P.cl u) P.exc).card ≤ (P.cl u).card * P.exc.card :=
        pairPart_card_le_mul G' (P.cl u) P.exc
      rw [cl_card P u] at h1
      have h1r : ((pairPart G' (P.cl u) P.exc).card : ℝ) ≤ (m : ℝ) * (P.exc.card : ℝ) := by
        exact_mod_cast h1
      exact h1r.trans (mul_le_mul_of_nonneg_left hexc (le_of_lt hm_r))
    have hcl_ub : ∀ w : Fin L, ((pairPart G' (P.cl u) (P.cl w)).card : ℝ) ≤
        (if (u, w) ∈ R0 then (1 : ℝ) else d'_35) * ((m : ℝ) * (m : ℝ)) := by
      intro w
      split_ifs with hmem
      · have h1 := pairPart_card_le_mul G' (P.cl u) (P.cl w)
        rw [cl_card P u, cl_card P w] at h1
        have h1r : ((pairPart G' (P.cl u) (P.cl w)).card : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
          exact_mod_cast h1
        linarith
      · by_cases huw : u = w
        · subst huw
          have hemp : pairPart G' (P.cl u) (P.cl u) = ∅ := by
            ext e; simp only [pairPart, Finset.mem_filter, Finset.not_mem_empty, iff_false]
            rintro ⟨he, h1, h2⟩; exact hno_int u e he h1 h2
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          positivity
        · have hlt : pairDensity G' (P.cl u) (P.cl w) < d'_35 := by
            by_contra hge; push_neg at hge
            exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw, hreg u w huw, hge⟩)
          have hden : pairDensity G' (P.cl u) (P.cl w) =
              ((pairPart G' (P.cl u) (P.cl w)).card : ℝ) / ((m : ℝ) * (m : ℝ)) := by
            unfold pairDensity pairArcCard
            rw [cl_card P u, cl_card P w]; rfl
          rw [hden, div_lt_iff₀ (mul_pos hm_r hm_r)] at hlt
          exact le_of_lt hlt
    have hsum_cl : ∑ w : Fin L, ((pairPart G' (P.cl u) (P.cl w)).card : ℝ) ≤
        ((dOut R0 u : ℝ) + d'_35 * (L : ℝ)) * ((m : ℝ) * (m : ℝ)) := by
      calc ∑ w : Fin L, ((pairPart G' (P.cl u) (P.cl w)).card : ℝ)
          ≤ ∑ w : Fin L, (if (u, w) ∈ R0 then (1 : ℝ) else d'_35) * ((m : ℝ) * (m : ℝ)) :=
            Finset.sum_le_sum fun w _ => hcl_ub w
        _ ≤ ∑ w : Fin L, ((if (u, w) ∈ R0 then (1 : ℝ) else 0) + d'_35) * ((m : ℝ) * (m : ℝ)) := by
            refine Finset.sum_le_sum fun w _ => ?_
            split_ifs
            · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ((∑ w : Fin L, if (u, w) ∈ R0 then (1 : ℝ) else 0) + d'_35 * (L : ℝ)) *
              ((m : ℝ) * (m : ℝ)) := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_comm (L : ℝ) d'_35]
        _ = ((dOut R0 u : ℝ) + d'_35 * (L : ℝ)) * ((m : ℝ) * (m : ℝ)) := by
            congr 2
            have hdout : dOut R0 u = (Finset.univ.filter (fun w : Fin L => (u, w) ∈ R0)).card := by
              unfold dOut
              refine Finset.card_bij (fun e _ => e.2) (fun e he => ?_) (fun e1 he1 e2 he2 h => ?_) (fun w hw => ?_)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                rw [← he.2]; exact he.1
              · simp only [Finset.mem_filter] at he1 he2
                exact Prod.ext (he1.2.trans he2.2.symm) h
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
                exact ⟨(u, w), Finset.mem_filter.mpr ⟨hw, rfl⟩, rfl⟩
            rw [hdout, Finset.card_filter]; simp
    have hsum_cast : (∑ v ∈ P.cl u, (dOut G' v : ℝ)) =
        ((pairPart G' (P.cl u) P.exc).card : ℝ) +
        ∑ w : Fin L, ((pairPart G' (P.cl u) (P.cl w)).card : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hsum_eq
      simpa using this
    have hcomb : (m : ℝ) * (α - d_reg - 2 * ε_35) * (n : ℝ) ≤
        ((dOut R0 u : ℝ) + d'_35 * (L : ℝ)) * ((m : ℝ) * (m : ℝ)) := by
      linarith
    have hcomb2 : (m : ℝ) * (α - d_reg - 2 * ε_35) * ((L : ℝ) * (m : ℝ)) ≤
        ((dOut R0 u : ℝ) + d'_35 * (L : ℝ)) * ((m : ℝ) * (m : ℝ)) := by
      have hα_pos : 0 ≤ α - d_reg - 2 * ε_35 := by linarith
      have : (m : ℝ) * (α - d_reg - 2 * ε_35) * ((L : ℝ) * (m : ℝ)) ≤
          (m : ℝ) * (α - d_reg - 2 * ε_35) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hLm_le_n (mul_nonneg (le_of_lt hm_r) hα_pos)
      linarith
    have hdiv : (α - d_reg - 2 * ε_35) * (L : ℝ) ≤ (dOut R0 u : ℝ) + d'_35 * (L : ℝ) := by
      have hmm : (0 : ℝ) < (m : ℝ) * (m : ℝ) := mul_pos hm_r hm_r
      nlinarith
    nlinarith
  · -- In-degree bound (symmetric)
    have hsum_lb : (m : ℝ) * (α - d_reg - ε_35) * (n : ℝ) ≤
        ∑ v ∈ P.cl u, (dIn G' v : ℝ) := by
      calc (m : ℝ) * (α - d_reg - ε_35) * (n : ℝ)
          = ∑ _v ∈ P.cl u, ((α - d_reg - ε_35) * (n : ℝ)) := by
            rw [Finset.sum_const, cl_card P u, nsmul_eq_mul]; ring
        _ ≤ ∑ v ∈ P.cl u, (dIn G' v : ℝ) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have h1 := (hdegD v).2
            have h2 := (hdegG' v).2
            linarith
    have hsum_eq : ∑ v ∈ P.cl u, dIn G' v =
        (pairPart G' P.exc (P.cl u)).card +
        ∑ w : Fin L, (pairPart G' (P.cl w) (P.cl u)).card := by
      have hcov : P.exc ∪ (Finset.univ : Finset (Fin L)).biUnion P.cl = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          EqualPartition.exc, EqualPartition.cl, Finset.mem_filter, iff_true]
        cases h : P.color x with
        | none => left; rfl
        | some i => right; exact ⟨i, rfl⟩
      have hdisj : Disjoint P.exc ((Finset.univ : Finset (Fin L)).biUnion P.cl) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_biUnion.mp hx2 with ⟨i, _, hi⟩
        have h1 : P.color x = none := (Finset.mem_filter.mp hx1).2
        have h2 : P.color x = some i := (Finset.mem_filter.mp hi).2
        rw [h1] at h2
        exact Option.noConfusion h2
      have htot : (pairPart G' Finset.univ (P.cl u)).card = ∑ v ∈ P.cl u, dIn G' v := by
        rw [pairPart_sum_in]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp [dIn]
      rw [← htot, ← hcov]
      have hsplit : pairPart G' (P.exc ∪ (Finset.univ : Finset (Fin L)).biUnion P.cl) (P.cl u) =
          pairPart G' P.exc (P.cl u) ∪ pairPart G' ((Finset.univ : Finset (Fin L)).biUnion P.cl) (P.cl u) := by
        ext e; simp only [pairPart, Finset.mem_union, Finset.mem_filter]; tauto
      rw [hsplit, Finset.card_union_of_disjoint]
      · congr 1
        have hbi : pairPart G' ((Finset.univ : Finset (Fin L)).biUnion P.cl) (P.cl u) =
            (Finset.univ : Finset (Fin L)).biUnion (fun w => pairPart G' (P.cl w) (P.cl u)) := by
          ext e; simp only [pairPart, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨he, ⟨w, h1⟩, h2⟩; exact ⟨w, he, h1, h2⟩
          · rintro ⟨w, he, h1, h2⟩; exact ⟨he, ⟨w, h1⟩, h2⟩
        rw [hbi, Finset.card_biUnion]
        intro w1 _ w2 _ hw
        rw [Finset.disjoint_left]
        intro e he1 he2
        exact Finset.disjoint_left.mp (equalPartition_disj P hw)
          (Finset.mem_filter.mp he1).2.1 (Finset.mem_filter.mp he2).2.1
      · rw [Finset.disjoint_left]
        intro e he1 he2
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_filter.mp he1).2.1 (Finset.mem_filter.mp he2).2.1
    have hexc_ub : ((pairPart G' P.exc (P.cl u)).card : ℝ) ≤ (m : ℝ) * (ε_35 * (n : ℝ)) := by
      have h1 : (pairPart G' P.exc (P.cl u)).card ≤ P.exc.card * (P.cl u).card :=
        pairPart_card_le_mul G' P.exc (P.cl u)
      rw [cl_card P u] at h1
      have h1r : ((pairPart G' P.exc (P.cl u)).card : ℝ) ≤ (P.exc.card : ℝ) * (m : ℝ) := by
        exact_mod_cast h1
      nlinarith
    have hcl_ub : ∀ w : Fin L, ((pairPart G' (P.cl w) (P.cl u)).card : ℝ) ≤
        (if (w, u) ∈ R0 then (1 : ℝ) else d'_35) * ((m : ℝ) * (m : ℝ)) := by
      intro w
      split_ifs with hmem
      · have h1 := pairPart_card_le_mul G' (P.cl w) (P.cl u)
        rw [cl_card P w, cl_card P u] at h1
        have h1r : ((pairPart G' (P.cl w) (P.cl u)).card : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
          exact_mod_cast h1
        linarith
      · by_cases hwu : w = u
        · subst hwu
          have hemp : pairPart G' (P.cl w) (P.cl w) = ∅ := by
            ext e; simp only [pairPart, Finset.mem_filter, Finset.not_mem_empty, iff_false]
            rintro ⟨he, h1, h2⟩; exact hno_int w e he h1 h2
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          positivity
        · have hlt : pairDensity G' (P.cl w) (P.cl u) < d'_35 := by
            by_contra hge; push_neg at hge
            exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, hreg w u hwu, hge⟩)
          have hden : pairDensity G' (P.cl w) (P.cl u) =
              ((pairPart G' (P.cl w) (P.cl u)).card : ℝ) / ((m : ℝ) * (m : ℝ)) := by
            unfold pairDensity pairArcCard
            rw [cl_card P w, cl_card P u]; rfl
          rw [hden, div_lt_iff₀ (mul_pos hm_r hm_r)] at hlt
          exact le_of_lt hlt
    have hsum_cl : ∑ w : Fin L, ((pairPart G' (P.cl w) (P.cl u)).card : ℝ) ≤
        ((dIn R0 u : ℝ) + d'_35 * (L : ℝ)) * ((m : ℝ) * (m : ℝ)) := by
      calc ∑ w : Fin L, ((pairPart G' (P.cl w) (P.cl u)).card : ℝ)
          ≤ ∑ w : Fin L, (if (w, u) ∈ R0 then (1 : ℝ) else d'_35) * ((m : ℝ) * (m : ℝ)) :=
            Finset.sum_le_sum fun w _ => hcl_ub w
        _ ≤ ∑ w : Fin L, ((if (w, u) ∈ R0 then (1 : ℝ) else 0) + d'_35) * ((m : ℝ) * (m : ℝ)) := by
            refine Finset.sum_le_sum fun w _ => ?_
            split_ifs
            · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ((∑ w : Fin L, if (w, u) ∈ R0 then (1 : ℝ) else 0) + d'_35 * (L : ℝ)) *
              ((m : ℝ) * (m : ℝ)) := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_comm (L : ℝ) d'_35]
        _ = ((dIn R0 u : ℝ) + d'_35 * (L : ℝ)) * ((m : ℝ) * (m : ℝ)) := by
            congr 2
            have hdin : dIn R0 u = (Finset.univ.filter (fun w : Fin L => (w, u) ∈ R0)).card := by
              unfold dIn
              refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun e1 he1 e2 he2 h => ?_) (fun w hw => ?_)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                rw [← he.2]; exact he.1
              · simp only [Finset.mem_filter] at he1 he2
                exact Prod.ext h (he1.2.trans he2.2.symm)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
                exact ⟨(w, u), Finset.mem_filter.mpr ⟨hw, rfl⟩, rfl⟩
            rw [hdin, Finset.card_filter]; simp
    have hsum_cast : (∑ v ∈ P.cl u, (dIn G' v : ℝ)) =
        ((pairPart G' P.exc (P.cl u)).card : ℝ) +
        ∑ w : Fin L, ((pairPart G' (P.cl w) (P.cl u)).card : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hsum_eq
      simpa using this
    have hcomb : (m : ℝ) * (α - d_reg - 2 * ε_35) * (n : ℝ) ≤
        ((dIn R0 u : ℝ) + d'_35 * (L : ℝ)) * ((m : ℝ) * (m : ℝ)) := by
      linarith
    have hcomb2 : (m : ℝ) * (α - d_reg - 2 * ε_35) * ((L : ℝ) * (m : ℝ)) ≤
        ((dIn R0 u : ℝ) + d'_35 * (L : ℝ)) * ((m : ℝ) * (m : ℝ)) := by
      have hα_pos : 0 ≤ α - d_reg - 2 * ε_35 := by linarith
      have : (m : ℝ) * (α - d_reg - 2 * ε_35) * ((L : ℝ) * (m : ℝ)) ≤
          (m : ℝ) * (α - d_reg - 2 * ε_35) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hLm_le_n (mul_nonneg (le_of_lt hm_r) hα_pos)
      linarith
    have hdiv : (α - d_reg - 2 * ε_35) * (L : ℝ) ≤ (dIn R0 u : ℝ) + d'_35 * (L : ℝ) := by
      have hmm : (0 : ℝ) < (m : ℝ) * (m : ℝ) := mul_pos hm_r hm_r
      nlinarith
    nlinarith

/-- Extract a permutation `σ` from a 1-factor `F0 : MultiDigraph (Fin L)`. -/
lemma perm_of_multiOneFactor {L : ℕ} {Q F0 : MultiDigraph (Fin L)}
    (hF0 : IsMultiOneFactor F0 Q) :
    ∃ σ : Equiv.Perm (Fin L), ∀ u v : Fin L, F0 u v = if σ u = v then 1 else 0 := by
  have hex_out : ∀ u : Fin L, ∃ v : Fin L, F0 u v = 1 := by
    intro u
    have h1 : ∑ v : Fin L, F0 u v = 1 := (hF0.2 u).1
    by_contra h
    push_neg at h
    have hne : ∀ v : Fin L, F0 u v = 0 := by
      intro v
      have hle : F0 u v ≤ 1 := by
        calc F0 u v ≤ ∑ w : Fin L, F0 u w :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
          _ = 1 := h1
      have hne1 := h v
      omega
    simp [hne] at h1
  choose f hf using hex_out
  have hzero : ∀ u v : Fin L, v ≠ f u → F0 u v = 0 := by
    intro u v hne
    have hsum : ∑ w : Fin L, F0 u w = 1 := (hF0.2 u).1
    have h2 := Finset.add_sum_erase Finset.univ (fun w => F0 u w) (Finset.mem_univ (f u))
    dsimp only at h2
    rw [hsum, hf u] at h2
    have hrem : ∑ w ∈ Finset.univ.erase (f u), F0 u w = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp hrem) v (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩)
  have hf_inj : Function.Injective f := by
    intro u1 u2 heq
    by_contra hne
    have hsum : ∑ u : Fin L, F0 u (f u1) = 1 := (hF0.2 (f u1)).2
    have h1 := Finset.add_sum_erase Finset.univ (fun u => F0 u (f u1)) (Finset.mem_univ u1)
    have hmem2 : u2 ∈ Finset.univ.erase u1 := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ u2⟩
    have h2 := Finset.add_sum_erase _ (fun u => F0 u (f u1)) hmem2
    dsimp only at h1 h2
    have hf1 : F0 u1 (f u1) = 1 := hf u1
    have hf2 : F0 u2 (f u1) = 1 := by rw [heq]; exact hf u2
    rw [hsum, hf1] at h1
    rw [hf2] at h2
    omega
  let σ : Equiv.Perm (Fin L) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, fun u v => ?_⟩
  change F0 u v = if f u = v then 1 else 0
  split_ifs with h
  · rw [← h]; exact hf u
  · exact hzero u v (Ne.symm h)

set_option maxHeartbeats 2400000 in
/-- Direct 3-case cut verification yielding `r_base` 1-factors `σ0_base` in `R0`
whose multiplicity on each `(u, v) ∈ R0` is at most `Q u v`. -/
theorem exists_regular_factors_on_R0
    {α τ ν η_cut ε_35 ε_reg d_reg d'_35 d_H2_use d_bridge β₁ : ℝ}
    {L m_reg m_div n r r_base : ℕ}
    (hVcard : Fintype.card V = n) (hL_pos : 0 < L) (hm_div_pos : 0 < m_div)
    (hm_reg_le : m_reg ≤ 2 * m_div)
    (hα0 : 0 < α) (hτ0 : 0 < τ) (hν0 : 0 < ν) (hντ : ν ≤ τ) (h3τ : 3 * τ ≤ α / 200)
    (hη_cut0 : 0 < η_cut) (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ ≤ 1)
    (hd'0 : 0 ≤ d'_35) (hd_reg0 : 0 ≤ d_reg) (hε35_0 : 0 ≤ ε_35) (hεreg_0 : 0 ≤ ε_reg)
    (hdH2_0 : 0 ≤ d_H2_use) (hdbr_0 : 0 ≤ d_bridge)
    {P_reg : EqualPartition V L m_reg} {P_div : EqualPartition V L m_div}
    (hPdiv_sub : ∀ i : Fin L, P_div.cl i ⊆ P_reg.cl i)
    (hPdiv_exc : (P_div.exc.card : ℝ) ≤ 2 * ε_reg * (n : ℝ))
    (h2ε_le_τ : 2 * ε_reg ≤ τ) (h2ε_half : 2 * ε_reg ≤ 1 / 2)
    {D G' : Finset (V × V)}
    (hDloop : IsLooplessDigraph D) (hDexp : IsRobustOutExpander ν τ D)
    (hr_lb : α * (n : ℝ) ≤ (r : ℝ)) (hDreg : IsDigraphRegular D r)
    (hG'_sub : G' ⊆ D)
    (hdegG' : ∀ v : V,
      (dOut D v : ℝ) - (d_reg + ε_35) * (n : ℝ) < (dOut G' v : ℝ) ∧
      (dIn D v : ℝ) - (d_reg + ε_35) * (n : ℝ) < (dIn G' v : ℝ))
    (hno_int : ∀ i : Fin L, ∀ a ∈ G', a.1 ∈ P_reg.cl i → a.2 ∈ P_reg.cl i → False)
    (hreg35 : ∀ i j : Fin L, i ≠ j → IsEpsRegular ε_35 G' (P_reg.cl i) (P_reg.cl j))
    (hδ_η : (d_reg + ε_35 + 4 * d'_35 + d_H2_use + d_bridge + β₁ + 5 * ε_reg) * 8 ≤ η_cut * ν)
    (hδ_ν2 : d_reg + ε_35 + 4 * d'_35 + d_H2_use + d_bridge + β₁ + 5 * ε_reg ≤ ν ^ 2 / 4)
    (hδ_α : d_reg + ε_35 + 4 * d'_35 + d_H2_use + d_bridge + β₁ + 5 * ε_reg ≤ η_cut)
    (hδ_α2 : d_reg + ε_35 + 4 * d'_35 + d_H2_use + d_bridge + β₁ + 5 * ε_reg ≤ α / 4)
    (hr_base_le : (r_base : ℝ) ≤ ((r : ℝ) / (n : ℝ) - η_cut) * (L : ℝ) / β₁) :
    let R0 := reducedHighGraph ε_35 d'_35 P_reg G'
    let Q : MultiDigraph (Fin L) := fun u v =>
      if (u, v) ∈ R0 then
        Nat.floor ((pairDensity G' (P_div.cl u) (P_div.cl v) - ε_reg - d_H2_use - d_bridge) / β₁)
      else 0
    ∃ σ0_base : Fin r_base → Equiv.Perm (Fin L),
      (∀ t : Fin r_base, ∀ c : Fin L, (c, σ0_base t c) ∈ R0) ∧
      (∀ u v : Fin L,
        (Finset.univ.filter (fun t : Fin r_base => σ0_base t u = v)).card ≤ Q u v) := by
  classical
  set R0 := reducedHighGraph ε_35 d'_35 P_reg G'
  let Q : MultiDigraph (Fin L) := fun u v =>
    if (u, v) ∈ R0 then
      Nat.floor ((pairDensity G' (P_div.cl u) (P_div.cl v) - ε_reg - d_H2_use - d_bridge) / β₁)
    else 0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 := equalPartition_card_sum P_div
    have h2 : 0 < L * m_div := Nat.mul_pos hL_pos hm_div_pos
    have : 0 < n := by omega
    exact_mod_cast this
  have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hm_r : (0 : ℝ) < (m_div : ℝ) := by exact_mod_cast hm_div_pos
  have hLm_le_n : (L : ℝ) * (m_div : ℝ) ≤ (n : ℝ) := by
    have h1 := equalPartition_card_sum P_div
    have : L * m_div ≤ n := by omega
    exact_mod_cast this
  have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by
    have hnonempty : Nonempty V := by
      have : 0 < Fintype.card V := by
        rw [hVcard]; exact_mod_cast hn_pos
      exact Fintype.card_pos_iff.mp this
    rcases hnonempty with ⟨v0⟩
    have h1 : dOut D v0 ≤ n := by
      rw [← hVcard]
      have : (D.filter (fun e => e.1 = v0)).card ≤ (Finset.univ : Finset V).card := by
        calc (D.filter (fun e => e.1 = v0)).card
            = ((D.filter (fun e => e.1 = v0)).image Prod.snd).card := by
              rw [Finset.card_image_of_injOn]
              intro e1 he1 e2 he2 h
              exact Prod.ext ((Finset.mem_filter.mp he1).2.trans (Finset.mem_filter.mp he2).2.symm) h
          _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
      simpa [dOut] using this
    rw [(hDreg v0).1] at h1
    exact_mod_cast h1
  set δ_tot : ℝ := d_reg + ε_35 + 4 * d'_35 + d_H2_use + d_bridge + β₁ + 5 * ε_reg
  -- Upper bound on individual Q u v: Q u v ≤ 1 / β₁
  have hQ_ub : ∀ u v : Fin L, (Q u v : ℝ) ≤ 1 / β₁ := by
    intro u v
    dsimp only [Q]
    split_ifs
    · have hpd1 : pairDensity G' (P_div.cl u) (P_div.cl v) ≤ 1 := by
        unfold pairDensity pairArcCard
        have hle := pairPart_card_le_mul G' (P_div.cl u) (P_div.cl v)
        have hler : ((pairPart G' (P_div.cl u) (P_div.cl v)).card : ℝ) ≤
            ((P_div.cl u).card : ℝ) * ((P_div.cl v).card : ℝ) := by exact_mod_cast hle
        rw [div_le_one (by rw [cl_card P_div u, cl_card P_div v]; exact mul_pos hm_r hm_r)]
        exact hler
      have harg : (pairDensity G' (P_div.cl u) (P_div.cl v) - ε_reg - d_H2_use - d_bridge) / β₁ ≤ 1 / β₁ := by
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hβ₁0)
      by_cases hneg : (pairDensity G' (P_div.cl u) (P_div.cl v) - ε_reg - d_H2_use - d_bridge) / β₁ < 0
      · rw [Nat.floor_of_nonpos (le_of_lt hneg), Nat.cast_zero]; positivity
      · push_neg at hneg
        exact (Nat.floor_le hneg).trans harg
    · rw [Nat.cast_zero]; positivity
  -- Lower bound relating ∑_{u ∈ S, v ∈ T} Q u v to e_{G'}(A, B)
  have hQ_sum_lb : ∀ S T : Finset (Fin L),
      ((pairPart G' (S.biUnion P_div.cl) (T.biUnion P_div.cl)).card : ℝ) -
        ((S.card : ℝ) * (T.card : ℝ)) * (4 * d'_35 + d_H2_use + d_bridge + β₁ + ε_reg) *
          ((m_div : ℝ) * (m_div : ℝ)) ≤
      β₁ * ((m_div : ℝ) * (m_div : ℝ)) * (∑ u ∈ S, ∑ v ∈ T, (Q u v : ℝ)) := by
    intro S T
    rw [pairPart_biUnion_eq_sum (fun i j h => equalPartition_disj P_div h)]
    push_cast
    rw [Finset.mul_sum]
    have hST : ((S.card : ℝ) * (T.card : ℝ)) * (4 * d'_35 + d_H2_use + d_bridge + β₁ + ε_reg) *
        ((m_div : ℝ) * (m_div : ℝ)) =
        ∑ _u ∈ S, ∑ _v ∈ T, (4 * d'_35 + d_H2_use + d_bridge + β₁ + ε_reg) *
          ((m_div : ℝ) * (m_div : ℝ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hST, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    dsimp only [Q]
    split_ifs with hmem
    · have hfl : (pairDensity G' (P_div.cl u) (P_div.cl v) - ε_reg - d_H2_use - d_bridge) / β₁ - 1 ≤
          (Nat.floor ((pairDensity G' (P_div.cl u) (P_div.cl v) - ε_reg - d_H2_use - d_bridge) / β₁) : ℝ) := by
        linarith [Nat.lt_floor_add_one ((pairDensity G' (P_div.cl u) (P_div.cl v) - ε_reg - d_H2_use - d_bridge) / β₁)]
      have hmul : pairDensity G' (P_div.cl u) (P_div.cl v) - ε_reg - d_H2_use - d_bridge - β₁ ≤
          β₁ * (Nat.floor ((pairDensity G' (P_div.cl u) (P_div.cl v) - ε_reg - d_H2_use - d_bridge) / β₁) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hfl (le_of_lt hβ₁0)
        have hEq : β₁ * ((pairDensity G' (P_div.cl u) (P_div.cl v) - ε_reg - d_H2_use - d_bridge) / β₁ - 1) =
            pairDensity G' (P_div.cl u) (P_div.cl v) - ε_reg - d_H2_use - d_bridge - β₁ := by
          field_simp [ne_of_gt hβ₁0]
        linarith
      have hpd : ((pairPart G' (P_div.cl u) (P_div.cl v)).card : ℝ) =
          pairDensity G' (P_div.cl u) (P_div.cl v) * ((m_div : ℝ) * (m_div : ℝ)) := by
        unfold pairDensity pairArcCard
        rw [cl_card P_div u, cl_card P_div v]
        field_simp [ne_of_gt hm_r]
        rfl
      rw [hpd]
      have hmm0 : (0 : ℝ) ≤ (m_div : ℝ) * (m_div : ℝ) := by positivity
      have hstep := mul_le_mul_of_nonneg_right hmul hmm0
      have hd4 : (0 : ℝ) ≤ 4 * d'_35 * ((m_div : ℝ) * (m_div : ℝ)) := by positivity
      linarith
    · rw [Nat.cast_zero, mul_zero]
      have hpair_le : ((pairPart G' (P_div.cl u) (P_div.cl v)).card : ℝ) ≤
          4 * d'_35 * ((m_div : ℝ) * (m_div : ℝ)) := by
        by_cases huv : u = v
        · subst huv
          have hemp : pairPart G' (P_div.cl u) (P_div.cl u) = ∅ := by
            ext e; simp only [pairPart, Finset.mem_filter, Finset.not_mem_empty, iff_false]
            rintro ⟨he, h1, h2⟩; exact hno_int u e he (hPdiv_sub u h1) (hPdiv_sub u h2)
          rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
        · have hlt : pairDensity G' (P_reg.cl u) (P_reg.cl v) < d'_35 := by
            by_contra hge; push_neg at hge
            exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hreg35 u v huv, hge⟩)
          have hsub : pairPart G' (P_div.cl u) (P_div.cl v) ⊆ pairPart G' (P_reg.cl u) (P_reg.cl v) := by
            intro e he
            have := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨this.1, hPdiv_sub u this.2.1, hPdiv_sub v this.2.2⟩
          have hcard_le : ((pairPart G' (P_div.cl u) (P_div.cl v)).card : ℝ) ≤
              ((pairPart G' (P_reg.cl u) (P_reg.cl v)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          have hm_reg_r : (m_reg : ℝ) ≤ 2 * (m_div : ℝ) := by exact_mod_cast hm_reg_le
          have hm_reg_pos : (0 : ℝ) < (m_reg : ℝ) := by
            have : 0 < m_reg := by
              have hle := Finset.card_le_card (hPdiv_sub u)
              rw [cl_card P_div u, cl_card P_reg u] at hle; omega
            exact_mod_cast this
          have hden : ((pairPart G' (P_reg.cl u) (P_reg.cl v)).card : ℝ) <
              d'_35 * ((m_reg : ℝ) * (m_reg : ℝ)) := by
            unfold pairDensity pairArcCard at hlt
            rw [cl_card P_reg u, cl_card P_reg v] at hlt
            exact (div_lt_iff₀ (mul_pos hm_reg_pos hm_reg_pos)).mp hlt
          have hsq : (m_reg : ℝ) * (m_reg : ℝ) ≤ 4 * ((m_div : ℝ) * (m_div : ℝ)) := by
            calc (m_reg : ℝ) * (m_reg : ℝ)
                ≤ (2 * (m_div : ℝ)) * (2 * (m_div : ℝ)) :=
                  mul_le_mul hm_reg_r hm_reg_r (by positivity) (by positivity)
              _ = 4 * ((m_div : ℝ) * (m_div : ℝ)) := by ring
          have hmul : d'_35 * ((m_reg : ℝ) * (m_reg : ℝ)) ≤
              d'_35 * (4 * ((m_div : ℝ) * (m_div : ℝ))) :=
            mul_le_mul_of_nonneg_left hsq hd'0
          linarith
      have hnonneg : (0 : ℝ) ≤ (d_H2_use + d_bridge + β₁ + ε_reg) * ((m_div : ℝ) * (m_div : ℝ)) := by
        positivity
      linarith
  -- Lower bound on e_{G'}(A, B) in terms of e_D(A, B)
  have hG'_D_out : ∀ A B : Finset V,
      ((pairPart D A B).card : ℝ) - (A.card : ℝ) * ((d_reg + ε_35) * (n : ℝ)) ≤
      ((pairPart G' A B).card : ℝ) := by
    intro A B
    rw [pairPart_sum_out D, pairPart_sum_out G']
    push_cast
    have hA : (A.card : ℝ) * ((d_reg + ε_35) * (n : ℝ)) =
        ∑ _x ∈ A, ((d_reg + ε_35) * (n : ℝ)) := by simp
    rw [hA, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : (D.filter (fun e => e.1 = x ∧ e.2 ∈ B)).card -
        (G'.filter (fun e => e.1 = x ∧ e.2 ∈ B)).card ≤ dOut D x - dOut G' x := by
      have hsub : D.filter (fun e => e.1 = x ∧ e.2 ∈ B) \ G'.filter (fun e => e.1 = x ∧ e.2 ∈ B) ⊆
          D.filter (fun e => e.1 = x) \ G'.filter (fun e => e.1 = x) := by
        intro e he
        rw [Finset.mem_sdiff] at he ⊢
        refine ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he.1).1, (Finset.mem_filter.mp he.1).2.1⟩, ?_⟩
        intro hg
        exact he.2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).1,
          (Finset.mem_filter.mp hg).2, (Finset.mem_filter.mp he.1).2.2⟩)
      have hle := Finset.card_le_card hsub
      have hs1 : G'.filter (fun e => e.1 = x ∧ e.2 ∈ B) ⊆ D.filter (fun e => e.1 = x ∧ e.2 ∈ B) :=
        Finset.filter_subset_filter _ hG'_sub
      have hs2 : G'.filter (fun e => e.1 = x) ⊆ D.filter (fun e => e.1 = x) :=
        Finset.filter_subset_filter _ hG'_sub
      rw [Finset.card_sdiff hs1, Finset.card_sdiff hs2] at hle
      exact hle
    have hle1 : (G'.filter (fun e => e.1 = x ∧ e.2 ∈ B)).card ≤
        (D.filter (fun e => e.1 = x ∧ e.2 ∈ B)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hG'_sub)
    have hle2 : dOut G' x ≤ dOut D x :=
      Finset.card_le_card (Finset.filter_subset_filter _ hG'_sub)
    have h1r : ((D.filter (fun e => e.1 = x ∧ e.2 ∈ B)).card : ℝ) -
        ((G'.filter (fun e => e.1 = x ∧ e.2 ∈ B)).card : ℝ) ≤
        (dOut D x : ℝ) - (dOut G' x : ℝ) := by
      have : (D.filter (fun e => e.1 = x ∧ e.2 ∈ B)).card + dOut G' x ≤
          dOut D x + (G'.filter (fun e => e.1 = x ∧ e.2 ∈ B)).card := by omega
      have hcast : ((D.filter (fun e => e.1 = x ∧ e.2 ∈ B)).card : ℝ) + (dOut G' x : ℝ) ≤
          (dOut D x : ℝ) + ((G'.filter (fun e => e.1 = x ∧ e.2 ∈ B)).card : ℝ) := by
        exact_mod_cast this
      linarith
    have hdeg := (hdegG' x).1
    linarith
  -- Per-vertex lower bound on mdOut Q u and mdIn Q u
  have hmdOut_lb : ∀ u : Fin L,
      ((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁ ≤ (mdOut Q u : ℝ) := by
    intro u
    have hq := hQ_sum_lb {u} Finset.univ
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul,
      Finset.card_univ, Fintype.card_fin, Finset.biUnion_singleton] at hq
    have hgd := hG'_D_out (P_div.cl u) (Finset.univ.biUnion P_div.cl)
    have hD_cl : (m_div : ℝ) * ((r : ℝ) - 2 * ε_reg * (n : ℝ)) ≤
        ((pairPart D (P_div.cl u) (Finset.univ.biUnion P_div.cl)).card : ℝ) := by
      rw [pairPart_sum_out]; push_cast
      have hcov : P_div.exc ∪ Finset.univ.biUnion P_div.cl = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          EqualPartition.exc, EqualPartition.cl, Finset.mem_filter, iff_true]
        cases h : P_div.color x with
        | none => left; rfl
        | some i => right; exact ⟨i, rfl⟩
      have hdisj : Disjoint P_div.exc (Finset.univ.biUnion P_div.cl) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_biUnion.mp hx2 with ⟨i, _, hi⟩
        have h1 : P_div.color x = none := (Finset.mem_filter.mp hx1).2
        have h2 : P_div.color x = some i := (Finset.mem_filter.mp hi).2
        rw [h1] at h2
        exact Option.noConfusion h2
      calc (m_div : ℝ) * ((r : ℝ) - 2 * ε_reg * (n : ℝ))
          = ∑ _x ∈ P_div.cl u, ((r : ℝ) - 2 * ε_reg * (n : ℝ)) := by
            rw [Finset.sum_const, cl_card P_div u, nsmul_eq_mul]
        _ ≤ ∑ x ∈ P_div.cl u, ((D.filter (fun e => e.1 = x ∧ e.2 ∈ Finset.univ.biUnion P_div.cl)).card : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have htot : (D.filter (fun e => e.1 = x ∧ e.2 ∈ P_div.exc)).card +
                (D.filter (fun e => e.1 = x ∧ e.2 ∈ Finset.univ.biUnion P_div.cl)).card = r := by
              rw [← Finset.card_union_of_disjoint]
              · have heq : D.filter (fun e => e.1 = x ∧ e.2 ∈ P_div.exc) ∪
                    D.filter (fun e => e.1 = x ∧ e.2 ∈ Finset.univ.biUnion P_div.cl) =
                    D.filter (fun e => e.1 = x) := by
                  ext e
                  simp only [Finset.mem_union, Finset.mem_filter]
                  have : e.2 ∈ P_div.exc ∨ e.2 ∈ Finset.univ.biUnion P_div.cl := by
                    rw [← Finset.mem_union, hcov]; exact Finset.mem_univ _
                  tauto
                rw [heq]; exact (hDreg x).1
              · rw [Finset.disjoint_left]
                intro e h1 h2
                exact Finset.disjoint_left.mp hdisj
                  (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
            have hexc_le : (D.filter (fun e => e.1 = x ∧ e.2 ∈ P_div.exc)).card ≤ P_div.exc.card := by
              calc (D.filter (fun e => e.1 = x ∧ e.2 ∈ P_div.exc)).card
                  = ((D.filter (fun e => e.1 = x ∧ e.2 ∈ P_div.exc)).image Prod.snd).card := by
                    rw [Finset.card_image_of_injOn]
                    intro e1 he1 e2 he2 h
                    exact Prod.ext ((Finset.mem_filter.mp he1).2.1.trans (Finset.mem_filter.mp he2).2.1.symm) h
                _ ≤ P_div.exc.card := Finset.card_le_card fun y hy => by
                    rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
                    exact (Finset.mem_filter.mp he).2.2
            have htotr : ((D.filter (fun e => e.1 = x ∧ e.2 ∈ P_div.exc)).card : ℝ) +
                ((D.filter (fun e => e.1 = x ∧ e.2 ∈ Finset.univ.biUnion P_div.cl)).card : ℝ) = (r : ℝ) := by
              exact_mod_cast htot
            have hexc_ler : ((D.filter (fun e => e.1 = x ∧ e.2 ∈ P_div.exc)).card : ℝ) ≤ (P_div.exc.card : ℝ) := by
              exact_mod_cast hexc_le
            linarith
    rw [cl_card P_div u] at hgd
    simp only [Finset.singleton_biUnion] at hq
    have hmd_eq : (mdOut Q u : ℝ) = ∑ v : Fin L, (Q u v : ℝ) := by simp [mdOut]
    rw [hmd_eq]
    have h1 : (m_div : ℝ) * ((r : ℝ) - (d_reg + ε_35 + 2 * ε_reg) * (n : ℝ)) -
        (L : ℝ) * (4 * d'_35 + d_H2_use + d_bridge + β₁ + ε_reg) * ((m_div : ℝ) * (m_div : ℝ)) ≤
        β₁ * ((m_div : ℝ) * (m_div : ℝ)) * (∑ v : Fin L, (Q u v : ℝ)) := by
      linarith
    have h2 : ((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) * ((m_div : ℝ) * (m_div : ℝ)) ≤
        β₁ * ((m_div : ℝ) * (m_div : ℝ)) * (∑ v : Fin L, (Q u v : ℝ)) := by
      have hterm1 : ((r : ℝ) / (n : ℝ) - (d_reg + ε_35 + 2 * ε_reg)) * ((L : ℝ) * (m_div : ℝ)) ≤
          ((r : ℝ) / (n : ℝ) - (d_reg + ε_35 + 2 * ε_reg)) * (n : ℝ) := by
        have hpos : 0 ≤ (r : ℝ) / (n : ℝ) - (d_reg + ε_35 + 2 * ε_reg) := by
          have : α ≤ (r : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hr_lb
          linarith
        exact mul_le_mul_of_nonneg_left hLm_le_n hpos
      have hmul_n : ((r : ℝ) / (n : ℝ) - (d_reg + ε_35 + 2 * ε_reg)) * (n : ℝ) =
          (r : ℝ) - (d_reg + ε_35 + 2 * ε_reg) * (n : ℝ) := by
        field_simp [ne_of_gt hn_pos]; ring
      rw [hmul_n] at hterm1
      have hterm1' : (m_div : ℝ) * (((r : ℝ) / (n : ℝ) - (d_reg + ε_35 + 2 * ε_reg)) *
          ((L : ℝ) * (m_div : ℝ))) ≤ (m_div : ℝ) * ((r : ℝ) - (d_reg + ε_35 + 2 * ε_reg) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hterm1 (le_of_lt hm_r)
      have hring : (m_div : ℝ) * (((r : ℝ) / (n : ℝ) - (d_reg + ε_35 + 2 * ε_reg)) *
            ((L : ℝ) * (m_div : ℝ))) -
          (L : ℝ) * (4 * d'_35 + d_H2_use + d_bridge + β₁ + ε_reg) * ((m_div : ℝ) * (m_div : ℝ)) =
          ((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) * ((m_div : ℝ) * (m_div : ℝ)) +
          2 * ε_reg * (L : ℝ) * ((m_div : ℝ) * (m_div : ℝ)) := by
        dsimp only [δ_tot]; ring
      have hpos_eps : 0 ≤ 2 * ε_reg * (L : ℝ) * ((m_div : ℝ) * (m_div : ℝ)) := by positivity
      linarith
    rw [div_le_iff₀ hβ₁0]
    have hmm : (0 : ℝ) < (m_div : ℝ) * (m_div : ℝ) := mul_pos hm_r hm_r
    nlinarith
  -- Symmetric cut check
  have hcut : ∀ S T : Finset (Fin L),
      Fintype.card (Fin L) < S.card + T.card →
      r_base * (S.card + T.card - Fintype.card (Fin L)) ≤ ∑ u ∈ S, ∑ v ∈ T, Q u v := by
    intro S T hgt
    rw [Fintype.card_fin] at hgt ⊢
    set k : ℕ := S.card + T.card - L
    have hk_pos : 0 < k := by omega
    have hk_r : (k : ℝ) = (S.card : ℝ) + (T.card : ℝ) - (L : ℝ) := by
      have h1 : k + L = S.card + T.card := Nat.sub_add_cancel (le_of_lt hgt)
      have h1r : (k : ℝ) + (L : ℝ) = (S.card : ℝ) + (T.card : ℝ) := by exact_mod_cast h1
      linarith
    suffices hR : (r_base : ℝ) * (k : ℝ) ≤ ∑ u ∈ S, ∑ v ∈ T, (Q u v : ℝ) by
      exact_mod_cast hR
    have hc_ge_α : α ≤ (r : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hr_lb
    -- Case 1: |S| ≤ 3 * τ * L
    by_cases hS_small : (S.card : ℝ) ≤ 3 * τ * (L : ℝ)
    · have hTc_eq : (Tᶜ.card : ℝ) = (S.card : ℝ) - (k : ℝ) := by
        have hTc : Tᶜ.card + T.card = L := by
          rw [Finset.card_compl, Fintype.card_fin]
          have : T.card ≤ L := by simpa using Finset.card_le_univ T
          omega
        have hTcr : (Tᶜ.card : ℝ) + (T.card : ℝ) = (L : ℝ) := by exact_mod_cast hTc
        linarith
      have hdecomp : ∑ u ∈ S, (mdOut Q u : ℝ) =
          (∑ u ∈ S, ∑ v ∈ T, (Q u v : ℝ)) + (∑ u ∈ S, ∑ v ∈ Tᶜ, (Q u v : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        have : (mdOut Q u : ℝ) = ∑ v : Fin L, (Q u v : ℝ) := by simp [mdOut]
        rw [this, ← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      have hSTc_ub : ∑ u ∈ S, ∑ v ∈ Tᶜ, (Q u v : ℝ) ≤ (S.card : ℝ) * (Tᶜ.card : ℝ) / β₁ := by
        calc ∑ u ∈ S, ∑ v ∈ Tᶜ, (Q u v : ℝ)
            ≤ ∑ _u ∈ S, ∑ _v ∈ Tᶜ, (1 / β₁) :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hQ_ub u v
          _ = (S.card : ℝ) * (Tᶜ.card : ℝ) / β₁ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hS_md : (S.card : ℝ) * (((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁) ≤
          ∑ u ∈ S, (mdOut Q u : ℝ) := by
        calc (S.card : ℝ) * (((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁)
            = ∑ _u ∈ S, (((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁) := by simp
          _ ≤ ∑ u ∈ S, (mdOut Q u : ℝ) := Finset.sum_le_sum fun u _ => hmdOut_lb u
      have hTc_nn : (0 : ℝ) ≤ (Tᶜ.card : ℝ) := by positivity
      have hS_lt_cL : (S.card : ℝ) ≤ ((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) := by
        have : 3 * τ ≤ (r : ℝ) / (n : ℝ) - δ_tot := by linarith
        nlinarith
      have hmain : (k : ℝ) * (((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁) ≤
          ∑ u ∈ S, ∑ v ∈ T, (Q u v : ℝ) := by
        have hdiff : (S.card : ℝ) * (((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁) -
            (S.card : ℝ) * (Tᶜ.card : ℝ) / β₁ =
            (k : ℝ) * (((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁) +
            (Tᶜ.card : ℝ) * ((((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) - (S.card : ℝ)) / β₁) := by
          rw [hTc_eq]; ring
        have hpos2 : 0 ≤ (Tᶜ.card : ℝ) * ((((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) - (S.card : ℝ)) / β₁) :=
          mul_nonneg hTc_nn (div_nonneg (by linarith) (le_of_lt hβ₁0))
        linarith
      have hr_le : (r_base : ℝ) ≤ ((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁ := by
        have h1 : ((r : ℝ) / (n : ℝ) - η_cut) * (L : ℝ) / β₁ ≤
            ((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁ := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hβ₁0)
          exact mul_le_mul_of_nonneg_right (sub_le_sub_left hδ_α ((r : ℝ) / (n : ℝ))) (le_of_lt hL_r)
        linarith only [hr_base_le, h1]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hr_le hk_nn
      linarith only [hmul, hmain]
    · -- Case 2 & 3: |S| > 3 * τ * L
      push_neg at hS_small
      set A : Finset V := S.biUnion P_div.cl
      set B : Finset V := T.biUnion P_div.cl
      have hAcard : A.card = S.card * m_div := by
        rw [Finset.card_biUnion (fun i _ j _ h => equalPartition_disj P_div h)]
        calc ∑ i ∈ S, (P_div.cl i).card = ∑ _i ∈ S, m_div := Finset.sum_congr rfl fun i _ => cl_card P_div i
          _ = S.card * m_div := by rw [Finset.sum_const, smul_eq_mul]
      have hBcard : B.card = T.card * m_div := by
        rw [Finset.card_biUnion (fun i _ j _ h => equalPartition_disj P_div h)]
        calc ∑ i ∈ T, (P_div.cl i).card = ∑ _i ∈ T, m_div := Finset.sum_congr rfl fun i _ => cl_card P_div i
          _ = T.card * m_div := by rw [Finset.sum_const, smul_eq_mul]
      have hcut_id := regular_digraph_cut_identity hVcard hDreg A B
      have hcut_idr : ((pairPart D A B).card : ℝ) + (r : ℝ) * (n : ℝ) =
          (r : ℝ) * (A.card : ℝ) + (r : ℝ) * (B.card : ℝ) + ((pairPart D Aᶜ Bᶜ).card : ℝ) := by
        exact_mod_cast hcut_id
      have hAB_n : (A.card : ℝ) + (B.card : ℝ) - (n : ℝ) =
          (k : ℝ) * (m_div : ℝ) - (P_div.exc.card : ℝ) := by
        have h1 := equalPartition_card_sum P_div
        have h1r : (P_div.exc.card : ℝ) + (L : ℝ) * (m_div : ℝ) = (n : ℝ) := by
          rw [← hVcard]; exact_mod_cast h1
        rw [hAcard, hBcard, hk_r]; push_cast; linarith only [h1r]
      have hD_lb : (r : ℝ) * ((k : ℝ) * (m_div : ℝ)) - (r : ℝ) * (P_div.exc.card : ℝ) +
          ((pairPart D Aᶜ Bᶜ).card : ℝ) ≤ ((pairPart D A B).card : ℝ) := by
        have hmul : (r : ℝ) * ((A.card : ℝ) + (B.card : ℝ) - (n : ℝ)) =
            (r : ℝ) * ((k : ℝ) * (m_div : ℝ) - (P_div.exc.card : ℝ)) := by rw [hAB_n]
        linarith only [hcut_idr, hmul]
      have hGD := hG'_D_out A B
      have hQST := hQ_sum_lb S T
      have hA_le_n : (A.card : ℝ) ≤ (n : ℝ) := by
        rw [← hVcard]; exact_mod_cast Finset.card_le_univ A
      have hST_le_L2 : (S.card : ℝ) * (T.card : ℝ) ≤ (L : ℝ) * (L : ℝ) := by
        have hS : S.card ≤ L := by simpa using Finset.card_le_univ S
        have hT : T.card ≤ L := by simpa using Finset.card_le_univ T
        have hSr : (S.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hS
        have hTr : (T.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hT
        exact mul_le_mul hSr hTr (by positivity) (le_of_lt hL_r)
      have hLm2_le_n2 : ((L : ℝ) * (L : ℝ)) * ((m_div : ℝ) * (m_div : ℝ)) ≤ (n : ℝ) * (n : ℝ) := by
        calc ((L : ℝ) * (L : ℝ)) * ((m_div : ℝ) * (m_div : ℝ))
            = ((L : ℝ) * (m_div : ℝ)) * ((L : ℝ) * (m_div : ℝ)) := by ring
          _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul hLm_le_n hLm_le_n (by positivity) (le_of_lt hn_pos)
      have hcomb_Q : (r : ℝ) * ((k : ℝ) * (m_div : ℝ)) + ((pairPart D Aᶜ Bᶜ).card : ℝ) -
          δ_tot * ((n : ℝ) * (n : ℝ)) ≤
          β₁ * ((m_div : ℝ) * (m_div : ℝ)) * (∑ u ∈ S, ∑ v ∈ T, (Q u v : ℝ)) := by
        have h1 : (r : ℝ) * (P_div.exc.card : ℝ) ≤ 2 * ε_reg * ((n : ℝ) * (n : ℝ)) := by
          calc (r : ℝ) * (P_div.exc.card : ℝ)
              ≤ (n : ℝ) * (2 * ε_reg * (n : ℝ)) :=
                mul_le_mul hr_le_n hPdiv_exc (by positivity) (le_of_lt hn_pos)
            _ = 2 * ε_reg * ((n : ℝ) * (n : ℝ)) := by ring
        have h2 : (A.card : ℝ) * ((d_reg + ε_35) * (n : ℝ)) ≤ (d_reg + ε_35) * ((n : ℝ) * (n : ℝ)) := by
          calc (A.card : ℝ) * ((d_reg + ε_35) * (n : ℝ))
              ≤ (n : ℝ) * ((d_reg + ε_35) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hA_le_n (mul_nonneg (by linarith only [hd_reg0, hε35_0]) (le_of_lt hn_pos))
            _ = (d_reg + ε_35) * ((n : ℝ) * (n : ℝ)) := by ring
        have h3 : ((S.card : ℝ) * (T.card : ℝ)) * (4 * d'_35 + d_H2_use + d_bridge + β₁ + ε_reg) *
            ((m_div : ℝ) * (m_div : ℝ)) ≤
            (4 * d'_35 + d_H2_use + d_bridge + β₁ + ε_reg) * ((n : ℝ) * (n : ℝ)) := by
          have hnn : 0 ≤ 4 * d'_35 + d_H2_use + d_bridge + β₁ + ε_reg := by
            linarith only [hd'0, hdH2_0, hdbr_0, hβ₁0, hεreg_0]
          have hSTm : ((S.card : ℝ) * (T.card : ℝ)) * ((m_div : ℝ) * (m_div : ℝ)) ≤ (n : ℝ) * (n : ℝ) :=
            (mul_le_mul_of_nonneg_right hST_le_L2 (by positivity)).trans hLm2_le_n2
          calc ((S.card : ℝ) * (T.card : ℝ)) * (4 * d'_35 + d_H2_use + d_bridge + β₁ + ε_reg) *
                ((m_div : ℝ) * (m_div : ℝ))
              = (4 * d'_35 + d_H2_use + d_bridge + β₁ + ε_reg) *
                  (((S.card : ℝ) * (T.card : ℝ)) * ((m_div : ℝ) * (m_div : ℝ))) := by ring
            _ ≤ (4 * d'_35 + d_H2_use + d_bridge + β₁ + ε_reg) * ((n : ℝ) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hSTm hnn
        have hpos_eps : 0 ≤ 2 * ε_reg * ((n : ℝ) * (n : ℝ)) := by positivity
        have hring : δ_tot * ((n : ℝ) * (n : ℝ)) =
            (d_reg + ε_35) * ((n : ℝ) * (n : ℝ)) +
            (4 * d'_35 + d_H2_use + d_bridge + β₁ + ε_reg) * ((n : ℝ) * (n : ℝ)) +
            2 * ε_reg * ((n : ℝ) * (n : ℝ)) + 2 * ε_reg * ((n : ℝ) * (n : ℝ)) := by
          dsimp only [δ_tot]; ring
        linarith only [hD_lb, hGD, hQST, h1, h2, h3, hpos_eps, hring]
      -- Check if k ≥ (ν / 4) * L OR |S| ≥ (1 - 3 * τ) * L
      by_cases hk_big : (ν / 4) * (L : ℝ) ≤ (k : ℝ)
      · -- Subcase A: k ≥ (ν / 4) * L (covers Case 2 when |S|, |T| ≥ (1 - 3τ) L as well!)
        have hAcBc_nn : (0 : ℝ) ≤ ((pairPart D Aᶜ Bᶜ).card : ℝ) := by positivity
        have hLm_ge_half : (n : ℝ) / 2 ≤ (L : ℝ) * (m_div : ℝ) := by
          have h1 := equalPartition_card_sum P_div
          have h1r : (P_div.exc.card : ℝ) + (L : ℝ) * (m_div : ℝ) = (n : ℝ) := by
            rw [← hVcard]; exact_mod_cast h1
          have h2 : 2 * ε_reg * (n : ℝ) ≤ (1 / 2) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right h2ε_half (le_of_lt hn_pos)
          linarith only [h1r, hPdiv_exc, h2]
        have hloss : δ_tot * ((n : ℝ) * (n : ℝ)) ≤
            η_cut * (n : ℝ) * ((k : ℝ) * (m_div : ℝ)) := by
          have hkn : (ν / 4) * ((n : ℝ) / 2) ≤ (k : ℝ) * (m_div : ℝ) := by
            have h1 : (ν / 4) * ((L : ℝ) * (m_div : ℝ)) ≤ (k : ℝ) * (m_div : ℝ) := by
              calc (ν / 4) * ((L : ℝ) * (m_div : ℝ)) = ((ν / 4) * (L : ℝ)) * (m_div : ℝ) := by ring
                _ ≤ (k : ℝ) * (m_div : ℝ) := mul_le_mul_of_nonneg_right hk_big (le_of_lt hm_r)
            have h2 : (ν / 4) * ((n : ℝ) / 2) ≤ (ν / 4) * ((L : ℝ) * (m_div : ℝ)) :=
              mul_le_mul_of_nonneg_left hLm_ge_half (by positivity)
            exact h2.trans h1
          calc δ_tot * ((n : ℝ) * (n : ℝ))
              = (δ_tot * 8) * (((n : ℝ) * (n : ℝ)) / 8) := by ring
            _ ≤ (η_cut * ν) * (((n : ℝ) * (n : ℝ)) / 8) :=
                mul_le_mul_of_nonneg_right hδ_η (by positivity)
            _ = η_cut * (n : ℝ) * ((ν / 4) * ((n : ℝ) / 2)) := by ring
            _ ≤ η_cut * (n : ℝ) * ((k : ℝ) * (m_div : ℝ)) :=
                mul_le_mul_of_nonneg_left hkn (by positivity)
        have hfinal : ((r : ℝ) - η_cut * (n : ℝ)) * ((k : ℝ) * (m_div : ℝ)) ≤
            β₁ * ((m_div : ℝ) * (m_div : ℝ)) * (∑ u ∈ S, ∑ v ∈ T, (Q u v : ℝ)) := by
          have hring : ((r : ℝ) - η_cut * (n : ℝ)) * ((k : ℝ) * (m_div : ℝ)) =
              (r : ℝ) * ((k : ℝ) * (m_div : ℝ)) - η_cut * (n : ℝ) * ((k : ℝ) * (m_div : ℝ)) := by ring
          linarith only [hcomb_Q, hAcBc_nn, hloss, hring]
        have hrm_ge : ((r : ℝ) / (n : ℝ) - η_cut) * (L : ℝ) * ((k : ℝ) * ((m_div : ℝ) * (m_div : ℝ))) ≤
            ((r : ℝ) - η_cut * (n : ℝ)) * ((k : ℝ) * (m_div : ℝ)) := by
          have hpos : 0 ≤ (r : ℝ) / (n : ℝ) - η_cut := by
            have : η_cut ≤ (r : ℝ) / (n : ℝ) := by
              by_contra hlt; push_neg at hlt
              have hneg : ((r : ℝ) / (n : ℝ) - η_cut) * (L : ℝ) / β₁ < 0 :=
                div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith only [hlt]) hL_r) hβ₁0
              have hrb0 : (0 : ℝ) ≤ (r_base : ℝ) := by positivity
              linarith only [hr_base_le, hneg, hrb0]
            exact sub_nonneg.mpr this
          have h1 : ((r : ℝ) / (n : ℝ) - η_cut) * ((L : ℝ) * (m_div : ℝ)) ≤
              ((r : ℝ) / (n : ℝ) - η_cut) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hLm_le_n hpos
          have hEq : ((r : ℝ) / (n : ℝ) - η_cut) * (n : ℝ) = (r : ℝ) - η_cut * (n : ℝ) := by
            field_simp [ne_of_gt hn_pos]; ring
          rw [hEq] at h1
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) * (m_div : ℝ) := by positivity
          have h2 := mul_le_mul_of_nonneg_right h1 hk_nn
          have hring : ((r : ℝ) / (n : ℝ) - η_cut) * (L : ℝ) * ((k : ℝ) * ((m_div : ℝ) * (m_div : ℝ))) =
              ((r : ℝ) / (n : ℝ) - η_cut) * ((L : ℝ) * (m_div : ℝ)) * ((k : ℝ) * (m_div : ℝ)) := by ring
          linarith only [h2, hring]
        have hfinal2 : (r_base : ℝ) * (k : ℝ) * (β₁ * ((m_div : ℝ) * (m_div : ℝ))) ≤
            β₁ * ((m_div : ℝ) * (m_div : ℝ)) * (∑ u ∈ S, ∑ v ∈ T, (Q u v : ℝ)) := by
          have hrb : (r_base : ℝ) * β₁ ≤ ((r : ℝ) / (n : ℝ) - η_cut) * (L : ℝ) :=
            (le_div_iff₀ hβ₁0).mp hr_base_le
          have hnn : (0 : ℝ) ≤ (k : ℝ) * ((m_div : ℝ) * (m_div : ℝ)) := by positivity
          have hmul := mul_le_mul_of_nonneg_right hrb hnn
          have hring : (r_base : ℝ) * (k : ℝ) * (β₁ * ((m_div : ℝ) * (m_div : ℝ))) =
              ((r_base : ℝ) * β₁) * ((k : ℝ) * ((m_div : ℝ) * (m_div : ℝ))) := by ring
          linarith only [hmul, hrm_ge, hfinal, hring]
        have hβmm : (0 : ℝ) < β₁ * ((m_div : ℝ) * (m_div : ℝ)) := mul_pos hβ₁0 (mul_pos hm_r hm_r)
        have hfinal3 : (β₁ * ((m_div : ℝ) * (m_div : ℝ))) * ((r_base : ℝ) * (k : ℝ)) ≤
            (β₁ * ((m_div : ℝ) * (m_div : ℝ))) * (∑ u ∈ S, ∑ v ∈ T, (Q u v : ℝ)) := by
          linarith only [hfinal2, show (β₁ * ((m_div : ℝ) * (m_div : ℝ))) * ((r_base : ℝ) * (k : ℝ)) =
            (r_base : ℝ) * (k : ℝ) * (β₁ * ((m_div : ℝ) * (m_div : ℝ))) by ring]
        exact le_of_mul_le_mul_left hfinal3 hβmm
      · -- Subcase B: k < (ν / 4) * L
        push_neg at hk_big
        by_cases hS_big : (1 - 3 * τ) * (L : ℝ) ≤ (S.card : ℝ)
        · have hT_le : (T.card : ℝ) ≤ (3 * τ + ν / 4) * (L : ℝ) := by linarith only [hk_r, hk_big, hS_big]
          -- Prove mdIn Q v lower bound inline using hQ_sum_lb on (univ, {v})
          have hmdIn_lb : ∀ v : Fin L,
              ((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁ ≤ (mdIn Q v : ℝ) := by
            intro v
            have hq := hQ_sum_lb Finset.univ {v}
            simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one,
              Finset.card_univ, Fintype.card_fin, Finset.singleton_biUnion] at hq
            have hgd_in : ((pairPart D (Finset.univ.biUnion P_div.cl) (P_div.cl v)).card : ℝ) -
                (m_div : ℝ) * ((d_reg + ε_35) * (n : ℝ)) ≤
                ((pairPart G' (Finset.univ.biUnion P_div.cl) (P_div.cl v)).card : ℝ) := by
              rw [pairPart_sum_in D, pairPart_sum_in G']
              push_cast
              have hB : (m_div : ℝ) * ((d_reg + ε_35) * (n : ℝ)) =
                  ∑ _y ∈ P_div.cl v, ((d_reg + ε_35) * (n : ℝ)) := by
                rw [Finset.sum_const, cl_card P_div v, nsmul_eq_mul]
              rw [hB, ← Finset.sum_sub_distrib]
              refine Finset.sum_le_sum fun y _ => ?_
              have hsub : D.filter (fun e => e.2 = y ∧ e.1 ∈ Finset.univ.biUnion P_div.cl) \
                  G'.filter (fun e => e.2 = y ∧ e.1 ∈ Finset.univ.biUnion P_div.cl) ⊆
                  D.filter (fun e => e.2 = y) \ G'.filter (fun e => e.2 = y) := by
                intro e he; rw [Finset.mem_sdiff] at he ⊢
                refine ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he.1).1, (Finset.mem_filter.mp he.1).2.1⟩, ?_⟩
                intro hg
                exact he.2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).1,
                  (Finset.mem_filter.mp hg).2, (Finset.mem_filter.mp he.1).2.2⟩)
              have hle := Finset.card_le_card hsub
              have hs1 : G'.filter (fun e => e.2 = y ∧ e.1 ∈ Finset.univ.biUnion P_div.cl) ⊆
                  D.filter (fun e => e.2 = y ∧ e.1 ∈ Finset.univ.biUnion P_div.cl) :=
                Finset.filter_subset_filter _ hG'_sub
              have hs2 : G'.filter (fun e => e.2 = y) ⊆ D.filter (fun e => e.2 = y) :=
                Finset.filter_subset_filter _ hG'_sub
              rw [Finset.card_sdiff hs1, Finset.card_sdiff hs2] at hle
              have hle1 := Finset.card_le_card hs1
              have hle2 := Finset.card_le_card hs2
              have h1r : ((D.filter (fun e => e.2 = y ∧ e.1 ∈ Finset.univ.biUnion P_div.cl)).card : ℝ) -
                  ((G'.filter (fun e => e.2 = y ∧ e.1 ∈ Finset.univ.biUnion P_div.cl)).card : ℝ) ≤
                  (dIn D y : ℝ) - (dIn G' y : ℝ) := by
                have : (D.filter (fun e => e.2 = y ∧ e.1 ∈ Finset.univ.biUnion P_div.cl)).card + dIn G' y ≤
                    dIn D y + (G'.filter (fun e => e.2 = y ∧ e.1 ∈ Finset.univ.biUnion P_div.cl)).card := by
                  unfold dIn at *; omega
                have hcast : ((D.filter (fun e => e.2 = y ∧ e.1 ∈ Finset.univ.biUnion P_div.cl)).card : ℝ) + (dIn G' y : ℝ) ≤
                    (dIn D y : ℝ) + ((G'.filter (fun e => e.2 = y ∧ e.1 ∈ Finset.univ.biUnion P_div.cl)).card : ℝ) := by
                  exact_mod_cast this
                linarith only [hcast]
              linarith only [h1r, (hdegG' y).2]
            have hD_cl_in : (m_div : ℝ) * ((r : ℝ) - 2 * ε_reg * (n : ℝ)) ≤
                ((pairPart D (Finset.univ.biUnion P_div.cl) (P_div.cl v)).card : ℝ) := by
              rw [pairPart_sum_in]; push_cast
              have hcov : P_div.exc ∪ Finset.univ.biUnion P_div.cl = Finset.univ := by
                ext x
                simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
                  EqualPartition.exc, EqualPartition.cl, Finset.mem_filter, iff_true]
                cases h : P_div.color x with
                | none => left; rfl
                | some i => right; exact ⟨i, rfl⟩
              have hdisj : Disjoint P_div.exc (Finset.univ.biUnion P_div.cl) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                rcases Finset.mem_biUnion.mp hx2 with ⟨i, _, hi⟩
                have h1 : P_div.color x = none := (Finset.mem_filter.mp hx1).2
                have h2 : P_div.color x = some i := (Finset.mem_filter.mp hi).2
                rw [h1] at h2
                exact Option.noConfusion h2
              calc (m_div : ℝ) * ((r : ℝ) - 2 * ε_reg * (n : ℝ))
                  = ∑ _y ∈ P_div.cl v, ((r : ℝ) - 2 * ε_reg * (n : ℝ)) := by
                    rw [Finset.sum_const, cl_card P_div v, nsmul_eq_mul]
                _ ≤ ∑ y ∈ P_div.cl v, ((D.filter (fun e => e.2 = y ∧ e.1 ∈ Finset.univ.biUnion P_div.cl)).card : ℝ) := by
                    refine Finset.sum_le_sum fun y _ => ?_
                    have htot : (D.filter (fun e => e.2 = y ∧ e.1 ∈ P_div.exc)).card +
                        (D.filter (fun e => e.2 = y ∧ e.1 ∈ Finset.univ.biUnion P_div.cl)).card = r := by
                      rw [← Finset.card_union_of_disjoint]
                      · have heq : D.filter (fun e => e.2 = y ∧ e.1 ∈ P_div.exc) ∪
                            D.filter (fun e => e.2 = y ∧ e.1 ∈ Finset.univ.biUnion P_div.cl) =
                            D.filter (fun e => e.2 = y) := by
                          ext e
                          simp only [Finset.mem_union, Finset.mem_filter]
                          have : e.1 ∈ P_div.exc ∨ e.1 ∈ Finset.univ.biUnion P_div.cl := by
                            rw [← Finset.mem_union, hcov]; exact Finset.mem_univ _
                          tauto
                        rw [heq]; exact (hDreg y).2
                      · rw [Finset.disjoint_left]
                        intro e h1 h2
                        exact Finset.disjoint_left.mp hdisj
                          (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
                    have hexc_le : (D.filter (fun e => e.2 = y ∧ e.1 ∈ P_div.exc)).card ≤ P_div.exc.card := by
                      calc (D.filter (fun e => e.2 = y ∧ e.1 ∈ P_div.exc)).card
                          = ((D.filter (fun e => e.2 = y ∧ e.1 ∈ P_div.exc)).image Prod.fst).card := by
                            rw [Finset.card_image_of_injOn]
                            intro e1 he1 e2 he2 h
                            exact Prod.ext h ((Finset.mem_filter.mp he1).2.1.trans (Finset.mem_filter.mp he2).2.1.symm)
                        _ ≤ P_div.exc.card := Finset.card_le_card fun x hx => by
                            rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
                            exact (Finset.mem_filter.mp he).2.2
                    have htotr : ((D.filter (fun e => e.2 = y ∧ e.1 ∈ P_div.exc)).card : ℝ) +
                        ((D.filter (fun e => e.2 = y ∧ e.1 ∈ Finset.univ.biUnion P_div.cl)).card : ℝ) = (r : ℝ) := by
                      exact_mod_cast htot
                    have hexc_ler : ((D.filter (fun e => e.2 = y ∧ e.1 ∈ P_div.exc)).card : ℝ) ≤ (P_div.exc.card : ℝ) := by
                      exact_mod_cast hexc_le
                    linarith only [htotr, hexc_ler, hPdiv_exc]
            have hmd_eq : (mdIn Q v : ℝ) = ∑ u : Fin L, (Q u v : ℝ) := by simp [mdIn]
            rw [hmd_eq]
            have h1 : (m_div : ℝ) * ((r : ℝ) - (d_reg + ε_35 + 2 * ε_reg) * (n : ℝ)) -
                (L : ℝ) * (4 * d'_35 + d_H2_use + d_bridge + β₁ + ε_reg) * ((m_div : ℝ) * (m_div : ℝ)) ≤
                β₁ * ((m_div : ℝ) * (m_div : ℝ)) * (∑ u : Fin L, (Q u v : ℝ)) := by
              have hring : (m_div : ℝ) * ((r : ℝ) - (d_reg + ε_35 + 2 * ε_reg) * (n : ℝ)) =
                  (m_div : ℝ) * ((r : ℝ) - 2 * ε_reg * (n : ℝ)) - (m_div : ℝ) * ((d_reg + ε_35) * (n : ℝ)) := by ring
              linarith only [hq, hgd_in, hD_cl_in, hring]
            have h2 : ((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) * ((m_div : ℝ) * (m_div : ℝ)) ≤
                β₁ * ((m_div : ℝ) * (m_div : ℝ)) * (∑ u : Fin L, (Q u v : ℝ)) := by
              have hterm1 : ((r : ℝ) / (n : ℝ) - (d_reg + ε_35 + 2 * ε_reg)) * ((L : ℝ) * (m_div : ℝ)) ≤
                  (r : ℝ) - (d_reg + ε_35 + 2 * ε_reg) * (n : ℝ) := by
                have hpos : 0 ≤ (r : ℝ) / (n : ℝ) - (d_reg + ε_35 + 2 * ε_reg) := by
                  have hδ_sub : d_reg + ε_35 + 2 * ε_reg ≤ δ_tot := by
                    dsimp only [δ_tot]; linarith only [hd'0, hdH2_0, hdbr_0, hβ₁0, hεreg_0]
                  have h1' : d_reg + ε_35 + 2 * ε_reg ≤ α / 4 := hδ_sub.trans hδ_α2
                  linarith only [hc_ge_α, h1', hα0]
                have h := mul_le_mul_of_nonneg_left hLm_le_n hpos
                have hEq : ((r : ℝ) / (n : ℝ) - (d_reg + ε_35 + 2 * ε_reg)) * (n : ℝ) =
                    (r : ℝ) - (d_reg + ε_35 + 2 * ε_reg) * (n : ℝ) := by
                  field_simp [ne_of_gt hn_pos]; ring
                linarith only [h, hEq]
              have hterm1' := mul_le_mul_of_nonneg_left hterm1 (le_of_lt hm_r)
              have hring : (m_div : ℝ) * (((r : ℝ) / (n : ℝ) - (d_reg + ε_35 + 2 * ε_reg)) *
                    ((L : ℝ) * (m_div : ℝ))) -
                  (L : ℝ) * (4 * d'_35 + d_H2_use + d_bridge + β₁ + ε_reg) * ((m_div : ℝ) * (m_div : ℝ)) =
                  ((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) * ((m_div : ℝ) * (m_div : ℝ)) +
                  2 * ε_reg * (L : ℝ) * ((m_div : ℝ) * (m_div : ℝ)) := by
                dsimp only [δ_tot]; ring
              have hpos_eps : 0 ≤ 2 * ε_reg * (L : ℝ) * ((m_div : ℝ) * (m_div : ℝ)) := by positivity
              linarith only [h1, hterm1', hring, hpos_eps]
            rw [div_le_iff₀ hβ₁0]
            have hmm : (0 : ℝ) < (m_div : ℝ) * (m_div : ℝ) := mul_pos hm_r hm_r
            have h3 : ((m_div : ℝ) * (m_div : ℝ)) * (((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ)) ≤
                ((m_div : ℝ) * (m_div : ℝ)) * ((∑ u : Fin L, (Q u v : ℝ)) * β₁) := by
              linarith only [h2,
                show ((m_div : ℝ) * (m_div : ℝ)) * (((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ)) =
                  ((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) * ((m_div : ℝ) * (m_div : ℝ)) by ring,
                show ((m_div : ℝ) * (m_div : ℝ)) * ((∑ u : Fin L, (Q u v : ℝ)) * β₁) =
                  β₁ * ((m_div : ℝ) * (m_div : ℝ)) * (∑ u : Fin L, (Q u v : ℝ)) by ring]
            exact le_of_mul_le_mul_left h3 hmm
          have hSc_eq : (Sᶜ.card : ℝ) = (T.card : ℝ) - (k : ℝ) := by
            have hSc : Sᶜ.card + S.card = L := by
              rw [Finset.card_compl, Fintype.card_fin]
              have : S.card ≤ L := by simpa using Finset.card_le_univ S
              omega
            have hScr : (Sᶜ.card : ℝ) + (S.card : ℝ) = (L : ℝ) := by exact_mod_cast hSc
            linarith only [hScr, hk_r]
          have hdecomp : ∑ v ∈ T, (mdIn Q v : ℝ) =
              (∑ u ∈ S, ∑ v ∈ T, (Q u v : ℝ)) + (∑ u ∈ Sᶜ, ∑ v ∈ T, (Q u v : ℝ)) := by
            rw [Finset.sum_comm (s := S), Finset.sum_comm (s := Sᶜ), ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            have : (mdIn Q v : ℝ) = ∑ u : Fin L, (Q u v : ℝ) := by simp [mdIn]
            rw [this, ← Finset.sum_union disjoint_compl_right, Finset.union_compl]
          have hScT_ub : ∑ u ∈ Sᶜ, ∑ v ∈ T, (Q u v : ℝ) ≤ (Sᶜ.card : ℝ) * (T.card : ℝ) / β₁ := by
            calc ∑ u ∈ Sᶜ, ∑ v ∈ T, (Q u v : ℝ)
                ≤ ∑ _u ∈ Sᶜ, ∑ _v ∈ T, (1 / β₁) :=
                  Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hQ_ub u v
              _ = (Sᶜ.card : ℝ) * (T.card : ℝ) / β₁ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
          have hT_md : (T.card : ℝ) * (((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁) ≤
              ∑ v ∈ T, (mdIn Q v : ℝ) := by
            calc (T.card : ℝ) * (((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁)
                = ∑ _v ∈ T, (((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁) := by simp
              _ ≤ ∑ v ∈ T, (mdIn Q v : ℝ) := Finset.sum_le_sum fun v _ => hmdIn_lb v
          have hSc_nn : (0 : ℝ) ≤ (Sᶜ.card : ℝ) := by positivity
          have hT_lt_cL : (T.card : ℝ) ≤ ((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) := by
            have h1 : 3 * τ + ν / 4 ≤ (r : ℝ) / (n : ℝ) - δ_tot := by
              linarith only [hντ, h3τ, hc_ge_α, hδ_α2, hα0]
            exact hT_le.trans (mul_le_mul_of_nonneg_right h1 (le_of_lt hL_r))
          have hmain : (k : ℝ) * (((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁) ≤
              ∑ u ∈ S, ∑ v ∈ T, (Q u v : ℝ) := by
            have hdiff : (T.card : ℝ) * (((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁) -
                (Sᶜ.card : ℝ) * (T.card : ℝ) / β₁ =
                (k : ℝ) * (((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁) +
                (Sᶜ.card : ℝ) * ((((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) - (T.card : ℝ)) / β₁) := by
              rw [hSc_eq]; ring
            have hpos2 : 0 ≤ (Sᶜ.card : ℝ) * ((((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) - (T.card : ℝ)) / β₁) :=
              mul_nonneg hSc_nn (div_nonneg (by linarith only [hT_lt_cL]) (le_of_lt hβ₁0))
            linarith only [hdecomp, hScT_ub, hT_md, hdiff, hpos2]
          have hr_le : (r_base : ℝ) ≤ ((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁ := by
            have h1 : ((r : ℝ) / (n : ℝ) - η_cut) * (L : ℝ) / β₁ ≤
                ((r : ℝ) / (n : ℝ) - δ_tot) * (L : ℝ) / β₁ := by
              refine div_le_div_of_nonneg_right ?_ (le_of_lt hβ₁0)
              exact mul_le_mul_of_nonneg_right (sub_le_sub_left hδ_α ((r : ℝ) / (n : ℝ))) (le_of_lt hL_r)
            linarith only [hr_base_le, h1]
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hr_le hk_nn
          linarith only [hmul, hmain]
        · -- Subcase B2: 3τ L < |S| < (1 - 3τ) L AND k < (ν / 4) L:
          -- Apply robust (ν, τ)-outexpansion of D to Aᶜ!
          push_neg at hS_big
          have hLm_ge_half : (n : ℝ) / 2 ≤ (L : ℝ) * (m_div : ℝ) := by
            have h2 := equalPartition_card_sum P_div
            have h2r : (P_div.exc.card : ℝ) + (L : ℝ) * (m_div : ℝ) = (n : ℝ) := by
              rw [← hVcard]; exact_mod_cast h2
            have h3 : 2 * ε_reg * (n : ℝ) ≤ (1 / 2) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right h2ε_half (le_of_lt hn_pos)
            linarith only [h2r, hPdiv_exc, h3]
          have hAc_lb : τ * (n : ℝ) ≤ (Aᶜ.card : ℝ) := by
            have h1 : A.card + Aᶜ.card = n := by
              rw [Finset.card_compl, hVcard]
              have : A.card ≤ n := by rw [← hVcard]; exact Finset.card_le_univ A
              omega
            have h1r : (A.card : ℝ) + (Aᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast h1
            have h2 := equalPartition_card_sum P_div
            have h2r : (P_div.exc.card : ℝ) + (L : ℝ) * (m_div : ℝ) = (n : ℝ) := by
              rw [← hVcard]; exact_mod_cast h2
            rw [hAcard] at h1r; push_cast at h1r
            have h3 : 3 * τ * ((L : ℝ) * (m_div : ℝ)) ≤ ((L : ℝ) - (S.card : ℝ)) * (m_div : ℝ) := by
              calc 3 * τ * ((L : ℝ) * (m_div : ℝ)) = (3 * τ * (L : ℝ)) * (m_div : ℝ) := by ring
                _ ≤ ((L : ℝ) - (S.card : ℝ)) * (m_div : ℝ) :=
                    mul_le_mul_of_nonneg_right (by linarith only [hS_big]) (le_of_lt hm_r)
            have h4 : 3 * τ * ((n : ℝ) / 2) ≤ 3 * τ * ((L : ℝ) * (m_div : ℝ)) :=
              mul_le_mul_of_nonneg_left hLm_ge_half (by positivity)
            have hexc_nn : (0 : ℝ) ≤ (P_div.exc.card : ℝ) := by positivity
            have hring : ((L : ℝ) - (S.card : ℝ)) * (m_div : ℝ) = (L : ℝ) * (m_div : ℝ) - (S.card : ℝ) * (m_div : ℝ) := by ring
            have hτn : 0 ≤ τ * (n : ℝ) := by positivity
            linarith only [h1r, h2r, h3, h4, hexc_nn, hring, hτn]
          have hAc_ub : (Aᶜ.card : ℝ) ≤ (1 - τ) * (n : ℝ) := by
            have h1 : A.card + Aᶜ.card = n := by
              rw [Finset.card_compl, hVcard]
              have : A.card ≤ n := by rw [← hVcard]; exact Finset.card_le_univ A
              omega
            have h1r : (A.card : ℝ) + (Aᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast h1
            rw [hAcard] at h1r; push_cast at h1r
            have h3 : 3 * τ * ((L : ℝ) * (m_div : ℝ)) ≤ (S.card : ℝ) * (m_div : ℝ) := by
              calc 3 * τ * ((L : ℝ) * (m_div : ℝ)) = (3 * τ * (L : ℝ)) * (m_div : ℝ) := by ring
                _ ≤ (S.card : ℝ) * (m_div : ℝ) :=
                    mul_le_mul_of_nonneg_right (le_of_lt hS_small) (le_of_lt hm_r)
            have h4 : 3 * τ * ((n : ℝ) / 2) ≤ 3 * τ * ((L : ℝ) * (m_div : ℝ)) :=
              mul_le_mul_of_nonneg_left hLm_ge_half (by positivity)
            have hτn : 0 ≤ τ * (n : ℝ) := by positivity
            linarith only [h1r, h3, h4, hτn]
          have hexp := hDexp.2.2 Aᶜ (by rw [hVcard]; exact hAc_lb) (by rw [hVcard]; exact hAc_ub)
          rw [hVcard] at hexp
          set RN := robustOutNbrs ν D Aᶜ
          have hRN_cap : (3 * ν / 4) * (n : ℝ) ≤ ((RN ∩ Bᶜ).card : ℝ) := by
            have hunion : (RN ∪ Bᶜ).card ≤ n := by
              rw [← hVcard]; exact Finset.card_le_univ _
            have hinc := Finset.card_union_add_card_inter RN Bᶜ
            have h1 : (A.card : ℝ) + (Aᶜ.card : ℝ) = (n : ℝ) := by
              have : A.card + Aᶜ.card = n := by
                rw [Finset.card_compl, hVcard]
                have : A.card ≤ n := by rw [← hVcard]; exact Finset.card_le_univ A
                omega
              exact_mod_cast this
            have h2 : (B.card : ℝ) + (Bᶜ.card : ℝ) = (n : ℝ) := by
              have : B.card + Bᶜ.card = n := by
                rw [Finset.card_compl, hVcard]
                have : B.card ≤ n := by rw [← hVcard]; exact Finset.card_le_univ B
                omega
              exact_mod_cast this
            have hincr : ((RN ∪ Bᶜ).card : ℝ) + ((RN ∩ Bᶜ).card : ℝ) =
                (RN.card : ℝ) + (Bᶜ.card : ℝ) := by exact_mod_cast hinc
            have hunionr : ((RN ∪ Bᶜ).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hunion
            have hkm : (k : ℝ) * (m_div : ℝ) ≤ (ν / 4) * (n : ℝ) := by
              calc (k : ℝ) * (m_div : ℝ)
                  ≤ ((ν / 4) * (L : ℝ)) * (m_div : ℝ) := mul_le_mul_of_nonneg_right (le_of_lt hk_big) (le_of_lt hm_r)
                _ = (ν / 4) * ((L : ℝ) * (m_div : ℝ)) := by ring
                _ ≤ (ν / 4) * (n : ℝ) := mul_le_mul_of_nonneg_left hLm_le_n (by positivity)
            have hexc_nn : (0 : ℝ) ≤ (P_div.exc.card : ℝ) := by positivity
            linarith only [hexp, h1, h2, hincr, hunionr, hAB_n, hkm, hexc_nn]
          have heAcBc : (3 * ν ^ 2 / 4) * ((n : ℝ) * (n : ℝ)) ≤ ((pairPart D Aᶜ Bᶜ).card : ℝ) := by
            rw [pairPart_sum_in]
            have hsub : RN ∩ Bᶜ ⊆ Bᶜ := Finset.inter_subset_right
            calc (3 * ν ^ 2 / 4) * ((n : ℝ) * (n : ℝ))
                = ((3 * ν / 4) * (n : ℝ)) * (ν * (n : ℝ)) := by ring
              _ ≤ ((RN ∩ Bᶜ).card : ℝ) * (ν * (n : ℝ)) :=
                  mul_le_mul_of_nonneg_right hRN_cap (by positivity)
              _ = ∑ _y ∈ RN ∩ Bᶜ, (ν * (n : ℝ)) := by simp
              _ ≤ ∑ y ∈ RN ∩ Bᶜ, ((D.filter (fun e => e.2 = y ∧ e.1 ∈ Aᶜ)).card : ℝ) := by
                  refine Finset.sum_le_sum fun y hy => ?_
                  have hyRN : y ∈ RN := (Finset.mem_inter.mp hy).1
                  simp only [RN, robustOutNbrs, Finset.mem_filter, Finset.mem_univ,
                    true_and, hVcard] at hyRN
                  have heq : (inNbrs D y ∩ Aᶜ).card =
                      (D.filter (fun e => e.2 = y ∧ e.1 ∈ Aᶜ)).card := by
                    refine Finset.card_bij (fun x _ => (x, y)) (fun x hx => ?_)
                      (fun x1 _ x2 _ h => (Prod.mk.inj h).1) (fun e he => ?_)
                    · simp only [Finset.mem_inter, inNbrs, Finset.mem_filter, Finset.mem_univ,
                        true_and] at hx
                      exact Finset.mem_filter.mpr ⟨hx.1, rfl, hx.2⟩
                    · simp only [Finset.mem_filter] at he
                      exact ⟨e.1, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
                        ⟨Finset.mem_univ _, by rw [← he.2.1]; exact he.1⟩, he.2.2⟩,
                        Prod.ext rfl he.2.1.symm⟩
                  rw [← heq]; exact hyRN
              _ ≤ ∑ y ∈ Bᶜ, ((D.filter (fun e => e.2 = y ∧ e.1 ∈ Aᶜ)).card : ℝ) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
              _ = ((∑ y ∈ Bᶜ, (D.filter (fun e => e.2 = y ∧ e.1 ∈ Aᶜ)).card : ℕ) : ℝ) := by
                  push_cast; rfl
          have hfinal : (r : ℝ) * ((k : ℝ) * (m_div : ℝ)) ≤
              β₁ * ((m_div : ℝ) * (m_div : ℝ)) * (∑ u ∈ S, ∑ v ∈ T, (Q u v : ℝ)) := by
            have hδn2 : δ_tot * ((n : ℝ) * (n : ℝ)) ≤ (3 * ν ^ 2 / 4) * ((n : ℝ) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith only [hδ_ν2, sq_nonneg ν]) (by positivity)
            calc (r : ℝ) * ((k : ℝ) * (m_div : ℝ))
                ≤ (r : ℝ) * ((k : ℝ) * (m_div : ℝ)) + (((pairPart D Aᶜ Bᶜ).card : ℝ) - δ_tot * ((n : ℝ) * (n : ℝ))) :=
                  le_add_of_nonneg_right (sub_nonneg.mpr (hδn2.trans heAcBc))
              _ = (r : ℝ) * ((k : ℝ) * (m_div : ℝ)) + ((pairPart D Aᶜ Bᶜ).card : ℝ) - δ_tot * ((n : ℝ) * (n : ℝ)) := by ring
              _ ≤ β₁ * ((m_div : ℝ) * (m_div : ℝ)) * (∑ u ∈ S, ∑ v ∈ T, (Q u v : ℝ)) := hcomb_Q
          have hrb : (r_base : ℝ) * β₁ ≤ ((r : ℝ) / (n : ℝ)) * (L : ℝ) := by
            have h1 := (le_div_iff₀ hβ₁0).mp hr_base_le
            have h2 : 0 ≤ η_cut * (L : ℝ) := by positivity
            linarith only [h1, h2]
          have hrm : ((r : ℝ) / (n : ℝ)) * (L : ℝ) * ((k : ℝ) * ((m_div : ℝ) * (m_div : ℝ))) ≤
              (r : ℝ) * ((k : ℝ) * (m_div : ℝ)) := by
            have h1 : ((r : ℝ) / (n : ℝ)) * ((L : ℝ) * (m_div : ℝ)) ≤ (r : ℝ) := by
              have h := mul_le_mul_of_nonneg_left hLm_le_n (div_nonneg (Nat.cast_nonneg r) (le_of_lt hn_pos))
              have hEq : (r : ℝ) / (n : ℝ) * (n : ℝ) = (r : ℝ) := by field_simp [ne_of_gt hn_pos]
              linarith only [h, hEq]
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) * (m_div : ℝ))
            have hring : ((r : ℝ) / (n : ℝ)) * (L : ℝ) * ((k : ℝ) * ((m_div : ℝ) * (m_div : ℝ))) =
                ((r : ℝ) / (n : ℝ)) * ((L : ℝ) * (m_div : ℝ)) * ((k : ℝ) * (m_div : ℝ)) := by ring
            linarith only [h2, hring]
          have hβmm : (0 : ℝ) < β₁ * ((m_div : ℝ) * (m_div : ℝ)) := mul_pos hβ₁0 (mul_pos hm_r hm_r)
          have hmul := mul_le_mul_of_nonneg_right hrb (by positivity : (0 : ℝ) ≤ (k : ℝ) * ((m_div : ℝ) * (m_div : ℝ)))
          have hfinal3 : (β₁ * ((m_div : ℝ) * (m_div : ℝ))) * ((r_base : ℝ) * (k : ℝ)) ≤
              (β₁ * ((m_div : ℝ) * (m_div : ℝ))) * (∑ u ∈ S, ∑ v ∈ T, (Q u v : ℝ)) := by
            have hring : (β₁ * ((m_div : ℝ) * (m_div : ℝ))) * ((r_base : ℝ) * (k : ℝ)) =
                ((r_base : ℝ) * β₁) * ((k : ℝ) * ((m_div : ℝ) * (m_div : ℝ))) := by ring
            linarith only [hmul, hrm, hfinal, hring]
          exact le_of_mul_le_mul_left hfinal3 hβmm
  -- Apply supply-demand theorem to get r_base-regular Q* ≤ Q
  obtain ⟨Q_star, hQ_star_sub, hQ_star_reg⟩ :=
    exists_regular_subMulti_of_cut Q r_base hcut
  -- Apply Proposition 4.3 (fixed) to decompose Q* into r_base 1-factors
  obtain ⟨F_m, hF_m_fac, hF_m_sum⟩ := prop43_fixed Q_star r_base hQ_star_reg
  have hex_perm : ∀ t : Fin r_base, ∃ σ : Equiv.Perm (Fin L),
      ∀ u v : Fin L, F_m t u v = if σ u = v then 1 else 0 :=
    fun t => perm_of_multiOneFactor (hF_m_fac t)
  choose σ0_base hσ0_base using hex_perm
  refine ⟨σ0_base, ?_, ?_⟩
  · intro t c
    have hpos : 0 < Q c (σ0_base t c) := by
      have h1 : F_m t c (σ0_base t c) = 1 := by simp [hσ0_base t]
      have h2 := (hF_m_fac t).1 c (σ0_base t c)
      have h3 := hQ_star_sub c (σ0_base t c)
      omega
    by_contra hnot
    dsimp only [Q] at hpos
    rw [if_neg hnot] at hpos
    exact Nat.lt_irrefl 0 hpos
  · intro u v
    have hsum : (Finset.univ.filter (fun t : Fin r_base => σ0_base t u = v)).card = Q_star u v := by
      rw [hF_m_sum u v, Finset.card_filter]
      refine Finset.sum_congr rfl fun t _ => (hσ0_base t u v).symm
    rw [hsum]
    exact hQ_star_sub u v

end ReducedGraphAndCut

section Lemma37Split

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Uniform grid-discretized threshold `m0_37` for applying `Lemma 3.7` to any pair
in `R0` with density in `[d'_35 - ε_reg, 1]` and multiplicity `k ≤ ⌊1 / β₁⌋`. -/
lemma exists_m0_lemma37_grid
    {ε_reg d'_35 d_H2_use d_bridge β₁ : ℝ}
    (hε0 : 0 < ε_reg) (h3ε1 : 3 * ε_reg < 1)
    (hdH2_0 : 0 < d_H2_use) (hdH2_1 : d_H2_use ≤ 1)
    (hdbr_0 : 0 < d_bridge) (hdbr_1 : d_bridge ≤ 1)
    (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ ≤ 1)
    (h100_H2 : 100 * eps12 (3 * ε_reg) ≤ d_H2_use)
    (h100_br : 100 * eps12 (3 * ε_reg) ≤ d_bridge)
    (h100_β₁ : 100 * eps12 (3 * ε_reg) ≤ β₁) :
    ∃ m0 : ℕ, 3 ≤ m0 ∧
    ∀ (d_val : ℝ) (k : ℕ),
      d_H2_use + d_bridge + (k : ℝ) * β₁ ≤ d_val - ε_reg →
      d_val ≤ 1 →
      ∀ (m : ℕ), m0 ≤ m →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (X Y : Finset V) (G : Finset (V × V)),
        X.card = m → Y.card = m → Disjoint X Y →
        (∀ a ∈ G, a.1 ∈ X ∧ a.2 ∈ Y) →
        IsEpsRegular (2 * ε_reg) G X Y →
        pairDensity G X Y = d_val →
        ∃ (H2_p Hbr_p : Finset (V × V)) (F_p : Fin k → Finset (V × V)),
          H2_p ⊆ G ∧ Hbr_p ⊆ G ∧ (∀ i, F_p i ⊆ G) ∧
          Disjoint H2_p Hbr_p ∧
          (∀ i, Disjoint (F_p i) H2_p) ∧
          (∀ i, Disjoint (F_p i) Hbr_p) ∧
          (∀ i j, i ≠ j → Disjoint (F_p i) (F_p j)) ∧
          IsEpsDRegular (eps12 (3 * ε_reg)) d_H2_use H2_p X Y ∧
          IsEpsDRegular (eps12 (3 * ε_reg)) d_bridge Hbr_p X Y ∧
          (∀ i, IsEpsDRegular (eps12 (3 * ε_reg)) β₁ (F_p i) X Y) := by
  have hL37 : Lemma37Statement := regularity_kit_fixed.2.2.2.1
  set Jmax : ℕ := Nat.ceil (1 / ε_reg) + 1
  set Kmax : ℕ := Nat.floor (1 / β₁) + 1
  let γfn : (k : ℕ) → Fin (k + 2) → ℝ := fun k idx =>
    if idx.1 = 0 then d_H2_use
    else if idx.1 = 1 then d_bridge
    else β₁
  have hex_pair : ∀ p : Fin Jmax × Fin Kmax, ∃ m0 : ℕ, 3 ≤ m0 ∧
      (0 < (p.1.1 : ℝ) * ε_reg ∧ (p.1.1 : ℝ) * ε_reg ≤ 1 ∧
       d_H2_use + d_bridge + (p.2.1 : ℝ) * β₁ ≤ (p.1.1 : ℝ) * ε_reg →
      ∀ m : ℕ, m0 ≤ m →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (X Y : Finset V) (G : Finset (V × V)),
        X.card = m → Y.card = m → Disjoint X Y →
        (∀ a ∈ G, a.1 ∈ X ∧ a.2 ∈ Y) →
        IsEpsDRegular (3 * ε_reg) ((p.1.1 : ℝ) * ε_reg) G X Y →
        ∃ J : Fin (p.2.1 + 2) → Finset (V × V),
          (∀ i, J i ⊆ G) ∧
          (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧
          (∀ i, IsEpsDRegular (eps12 (3 * ε_reg)) (γfn p.2.1 i) (J i) X Y)) := by
    rintro ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
    by_cases hcond : 0 < (j : ℝ) * ε_reg ∧ (j : ℝ) * ε_reg ≤ 1 ∧
        d_H2_use + d_bridge + (k : ℝ) * β₁ ≤ (j : ℝ) * ε_reg
    · have hsum_γ : ∑ i : Fin (k + 2), γfn k i = d_H2_use + d_bridge + (k : ℝ) * β₁ := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [γfn, Fin.val_zero, ↓reduceIte, Fin.val_succ, zero_add, one_ne_zero]
        have hrest : ∑ x : Fin k, (if x.1 + 1 + 1 = 0 then d_H2_use
            else if x.1 + 1 + 1 = 1 then d_bridge else β₁) = (k : ℝ) * β₁ := by
          have : ∀ x : Fin k, (if x.1 + 1 + 1 = 0 then d_H2_use
              else if x.1 + 1 + 1 = 1 then d_bridge else β₁) = β₁ := fun x => by
            rw [if_neg (by omega), if_neg (by omega)]
          simp [this]
        rw [hrest]; ring
      obtain ⟨m0, hm0_3, hm0⟩ := hL37 (3 * ε_reg) ((j : ℝ) * ε_reg)
        (by linarith) h3ε1 hcond.1 hcond.2.1 (k + 2) (by omega) (γfn k)
        (fun i => by dsimp only [γfn]; split_ifs <;> assumption)
        (by rw [hsum_γ]; exact hcond.2.2)
        (fun i => by dsimp only [γfn]; split_ifs <;> assumption)
        (fun i => by dsimp only [γfn]; split_ifs <;> assumption)
      refine ⟨m0, hm0_3, fun _ m hm V _ _ X Y G hX hY hdisj hG hreg => ?_⟩
      obtain ⟨J, hJsub, hJdisj, hJreg, _⟩ := (hm0 m hm X Y hX hY hdisj G hG).1 hreg
      exact ⟨J, hJsub, hJdisj, hJreg⟩
    · exact ⟨3, le_rfl, fun hc => (hcond hc).elim⟩
  choose m0_fn hm0_3 hm0_spec using hex_pair
  let M0 : ℕ := max 3 (Finset.univ.sup m0_fn)
  refine ⟨M0, le_max_left _ _, fun d_val k hsum_le hd1 m hm V _ _ X Y G hX hY hdisj hG hreg hdens => ?_⟩
  set j : ℕ := Nat.floor (d_val / ε_reg)
  have hd_pos : 0 < d_val := by
    have : 0 < d_H2_use + d_bridge + (k : ℝ) * β₁ := by positivity
    linarith
  have hj_lt : j < Jmax := by
    have h1 : (j : ℝ) ≤ d_val / ε_reg := Nat.floor_le (by positivity)
    have h2 : d_val / ε_reg ≤ 1 / ε_reg := div_le_div_of_nonneg_right hd1 (le_of_lt hε0)
    have h3 : (j : ℝ) ≤ (Nat.ceil (1 / ε_reg) : ℝ) := h1.trans (h2.trans (Nat.le_ceil _))
    have h4 : j ≤ Nat.ceil (1 / ε_reg) := by exact_mod_cast h3
    omega
  have hk_lt : k < Kmax := by
    have h1 : (k : ℝ) * β₁ ≤ 1 := by
      have : 0 ≤ d_H2_use + d_bridge := by positivity
      linarith
    have h2 : (k : ℝ) ≤ 1 / β₁ := (le_div_iff₀ hβ₁0).mpr h1
    have h3 : k ≤ Nat.floor (1 / β₁) := (Nat.le_floor_iff (by positivity)).mpr h2
    omega
  have hj_bounds : d_val - ε_reg < (j : ℝ) * ε_reg ∧ (j : ℝ) * ε_reg ≤ d_val := by
    have h1 : (j : ℝ) ≤ d_val / ε_reg := Nat.floor_le (by positivity)
    have h2 : d_val / ε_reg < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    constructor
    · have := (div_lt_iff₀ hε0).mp h2; linarith
    · exact (le_div_iff₀ hε0).mp h1
  have hcond : 0 < (j : ℝ) * ε_reg ∧ (j : ℝ) * ε_reg ≤ 1 ∧
      d_H2_use + d_bridge + (k : ℝ) * β₁ ≤ (j : ℝ) * ε_reg := by
    refine ⟨?_, hj_bounds.2.trans hd1, le_of_lt (lt_of_le_of_lt hsum_le hj_bounds.1)⟩
    have : 0 < d_H2_use + d_bridge + (k : ℝ) * β₁ := by positivity
    linarith
  have hm_ge : m0_fn (⟨j, hj_lt⟩, ⟨k, hk_lt⟩) ≤ m :=
    le_trans (le_trans (Finset.le_sup (Finset.mem_univ _)) (le_max_right 3 _)) hm
  have hreg3 : IsEpsDRegular (3 * ε_reg) ((j : ℝ) * ε_reg) G X Y := by
    refine ⟨isEpsRegular_mono (by linarith) hreg, ?_⟩
    rw [hdens, abs_le]
    constructor <;> linarith
  obtain ⟨J, hJsub, hJdisj, hJreg⟩ :=
    hm0_spec (⟨j, hj_lt⟩, ⟨k, hk_lt⟩) hcond m hm_ge X Y G hX hY hdisj hG hreg3
  let i0 : Fin (k + 2) := ⟨0, by omega⟩
  let i1 : Fin (k + 2) := ⟨1, by omega⟩
  let fi : Fin k → Fin (k + 2) := fun i => ⟨i.1 + 2, by omega⟩
  refine ⟨J i0, J i1, fun i => J (fi i),
    hJsub i0, hJsub i1, fun i => hJsub (fi i),
    hJdisj i0 i1 (by intro h; have := congrArg Fin.val h; simp [i0, i1] at this),
    fun i => hJdisj (fi i) i0 (by intro h; have := congrArg Fin.val h; simp [fi, i0] at this),
    fun i => hJdisj (fi i) i1 (by intro h; have := congrArg Fin.val h; simp [fi, i1] at this),
    fun i1' i2' hne => hJdisj (fi i1') (fi i2') (by intro h; apply hne; apply Fin.ext; have := congrArg Fin.val h; simp [fi] at this; omega),
    ?_, ?_, ?_⟩
  · simpa [γfn, i0] using hJreg i0
  · simpa [γfn, i1] using hJreg i1
  · intro i
    have hγ : γfn k (fi i) = β₁ := by dsimp only [γfn, fi]; rw [if_neg (by omega), if_neg (by omega)]
    rw [← hγ]; exact hJreg (fi i)

/-- Global union of Lemma 3.7 splittings across all `(u, v) ∈ R0`, assigning each
1-factor `t : Fin r_base` its own disjoint `(eps12 (3 * ε_reg), β₁)`-regular slice
`F_base t` along `{(c, σ0_base t c) | c : Fin L}`, plus global `H2` and `H_bridge`. -/
theorem split_R0_global
    {ε_reg d'_35 d_H2_use d_bridge β₁ : ℝ}
    (hε0 : 0 < ε_reg) (h3ε1 : 3 * ε_reg < 1)
    (hdH2_0 : 0 < d_H2_use) (hdH2_1 : d_H2_use ≤ 1)
    (hdbr_0 : 0 < d_bridge) (hdbr_1 : d_bridge ≤ 1)
    (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ ≤ 1)
    (h100_H2 : 100 * eps12 (3 * ε_reg) ≤ d_H2_use)
    (h100_br : 100 * eps12 (3 * ε_reg) ≤ d_bridge)
    (h100_β₁ : 100 * eps12 (3 * ε_reg) ≤ β₁) :
    ∃ m0 : ℕ, 3 ≤ m0 ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {L m_div r_base : ℕ},
      m0 ≤ m_div →
      ∀ (P_div : EqualPartition V L m_div) (G' : Finset (V × V))
        (R0 : Finset (Fin L × Fin L)) (σ0_base : Fin r_base → Equiv.Perm (Fin L)),
      IsLooplessDigraph R0 →
      (∀ e ∈ R0, IsEpsRegular (2 * ε_reg) G' (P_div.cl e.1) (P_div.cl e.2)) →
      (∀ t : Fin r_base, ∀ c : Fin L, (c, σ0_base t c) ∈ R0) →
      (∀ e ∈ R0,
        d_H2_use + d_bridge +
          ((Finset.univ.filter (fun t : Fin r_base => σ0_base t e.1 = e.2)).card : ℝ) * β₁ ≤
          pairDensity G' (P_div.cl e.1) (P_div.cl e.2) - ε_reg) →
      ∃ (H2 H_bridge : Finset (V × V)) (F_base : Fin r_base → Finset (V × V)),
        H2 ⊆ G' ∧ H_bridge ⊆ G' ∧ (∀ t, F_base t ⊆ G') ∧
        Disjoint H2 H_bridge ∧
        (∀ t, Disjoint (F_base t) H2) ∧
        (∀ t, Disjoint (F_base t) H_bridge) ∧
        (∀ t1 t2, t1 ≠ t2 → Disjoint (F_base t1) (F_base t2)) ∧
        (∀ e ∈ R0, IsEpsDRegular (eps12 (3 * ε_reg)) d_H2_use H2 (P_div.cl e.1) (P_div.cl e.2)) ∧
        (∀ e ∈ R0, IsEpsDRegular (eps12 (3 * ε_reg)) d_bridge H_bridge (P_div.cl e.1) (P_div.cl e.2)) ∧
        (∀ t : Fin r_base, ∀ c : Fin L,
          IsEpsDRegular (eps12 (3 * ε_reg)) β₁ (F_base t) (P_div.cl c) (P_div.cl (σ0_base t c))) ∧
        (∀ t : Fin r_base, ∀ a ∈ F_base t,
          ∃ c : Fin L, a.1 ∈ P_div.cl c ∧ a.2 ∈ P_div.cl (σ0_base t c)) := by
  classical
  obtain ⟨m0, hm0_3, hm0_spec⟩ := exists_m0_lemma37_grid (d'_35 := d'_35)
    hε0 h3ε1 hdH2_0 hdH2_1 hdbr_0 hdbr_1 hβ₁0 hβ₁1 h100_H2 h100_br h100_β₁
  refine ⟨m0, hm0_3, fun {V} _ _ {L m_div r_base} hm_ge P_div G' R0 σ0_base hR0_loop hR0_reg hσ0 hR0_dens => ?_⟩
  let Tset : Fin L × Fin L → Finset (Fin r_base) := fun e =>
    Finset.univ.filter (fun t : Fin r_base => σ0_base t e.1 = e.2)
  have hex_e : ∀ e : Fin L × Fin L,
      ∃ (H2_e Hbr_e : Finset (V × V)) (F_e : Fin r_base → Finset (V × V)),
        (∀ a ∈ H2_e, a ∈ pairPart G' (P_div.cl e.1) (P_div.cl e.2)) ∧
        (∀ a ∈ Hbr_e, a ∈ pairPart G' (P_div.cl e.1) (P_div.cl e.2)) ∧
        (∀ t, ∀ a ∈ F_e t, a ∈ pairPart G' (P_div.cl e.1) (P_div.cl e.2)) ∧
        (∀ t, t ∉ Tset e → F_e t = ∅) ∧
        Disjoint H2_e Hbr_e ∧
        (∀ t, Disjoint (F_e t) H2_e) ∧
        (∀ t, Disjoint (F_e t) Hbr_e) ∧
        (∀ t1 t2, t1 ≠ t2 → Disjoint (F_e t1) (F_e t2)) ∧
        (e ∈ R0 →
          IsEpsDRegular (eps12 (3 * ε_reg)) d_H2_use H2_e (P_div.cl e.1) (P_div.cl e.2) ∧
          IsEpsDRegular (eps12 (3 * ε_reg)) d_bridge Hbr_e (P_div.cl e.1) (P_div.cl e.2) ∧
          (∀ t ∈ Tset e, IsEpsDRegular (eps12 (3 * ε_reg)) β₁ (F_e t) (P_div.cl e.1) (P_div.cl e.2))) := by
    intro e
    by_cases he : e ∈ R0
    · have hne : e.1 ≠ e.2 := hR0_loop e he
      have hdisj : Disjoint (P_div.cl e.1) (P_div.cl e.2) := equalPartition_disj P_div hne
      set G_e := pairPart G' (P_div.cl e.1) (P_div.cl e.2)
      have hG_e_supp : ∀ a ∈ G_e, a.1 ∈ P_div.cl e.1 ∧ a.2 ∈ P_div.cl e.2 := fun a ha =>
        (Finset.mem_filter.mp ha).2
      have hpd_eq : ∀ X Y : Finset V, X ⊆ P_div.cl e.1 → Y ⊆ P_div.cl e.2 →
          pairDensity G_e X Y = pairDensity G' X Y := by
        intro X Y hX hY
        have hpp : pairPart G_e X Y = pairPart G' X Y := by
          ext a
          simp only [G_e, pairPart, Finset.mem_filter]
          constructor
          · rintro ⟨⟨ha, _, _⟩, h1, h2⟩; exact ⟨ha, h1, h2⟩
          · rintro ⟨ha, h1, h2⟩; exact ⟨⟨ha, hX h1, hY h2⟩, h1, h2⟩
        unfold pairDensity pairArcCard
        exact congrArg (fun S => (S.card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))) hpp
      have hreg_e : IsEpsRegular (2 * ε_reg) G_e (P_div.cl e.1) (P_div.cl e.2) := by
        intro X Y hX hY hXc hYc
        rw [hpd_eq _ _ Finset.Subset.rfl Finset.Subset.rfl, hpd_eq X Y hX hY]
        exact hR0_reg e he X Y hX hY hXc hYc
      have hdens1 : pairDensity G_e (P_div.cl e.1) (P_div.cl e.2) ≤ 1 := by
        unfold pairDensity pairArcCard
        have hm_pos : (0 : ℝ) < (m_div : ℝ) := by exact_mod_cast (by omega : 0 < m_div)
        rw [cl_card P_div e.1, cl_card P_div e.2, div_le_one (mul_pos hm_pos hm_pos)]
        have hle := pairPart_card_le_mul G_e (P_div.cl e.1) (P_div.cl e.2)
        rw [cl_card P_div e.1, cl_card P_div e.2] at hle
        exact_mod_cast hle
      have hsum_le : d_H2_use + d_bridge + ((Tset e).card : ℝ) * β₁ ≤
          pairDensity G_e (P_div.cl e.1) (P_div.cl e.2) - ε_reg := by
        rw [hpd_eq _ _ Finset.Subset.rfl Finset.Subset.rfl]
        exact hR0_dens e he
      obtain ⟨H2_p, Hbr_p, F_p, hH2_sub, hHbr_sub, hFp_sub, hH2_Hbr, hF_H2, hF_Hbr, hF_F,
        hH2_reg, hHbr_reg, hFp_reg⟩ :=
        hm0_spec (pairDensity G_e (P_div.cl e.1) (P_div.cl e.2)) (Tset e).card
          hsum_le hdens1 m_div hm_ge (P_div.cl e.1) (P_div.cl e.2) G_e
          (P_div.hcard e.1) (P_div.hcard e.2) hdisj hG_e_supp hreg_e rfl
      let eqv : (Tset e) ≃ Fin (Tset e).card := (Tset e).equivFin
      let F_e : Fin r_base → Finset (V × V) := fun t =>
        if ht : t ∈ Tset e then F_p (eqv ⟨t, ht⟩) else ∅
      refine ⟨H2_p, Hbr_p, F_e, fun a ha => hH2_sub ha, fun a ha => hHbr_sub ha,
        fun t a ha => ?_, fun t ht => by simp [F_e, ht], hH2_Hbr, ?_, ?_, ?_, ?_⟩
      · dsimp only [F_e] at ha; split_ifs at ha with ht
        · exact hFp_sub _ ha
        · simp at ha
      · intro t; dsimp only [F_e]; split_ifs with ht
        · exact hF_H2 _
        · exact Finset.disjoint_empty_left _
      · intro t; dsimp only [F_e]; split_ifs with ht
        · exact hF_Hbr _
        · exact Finset.disjoint_empty_left _
      · intro t1 t2 hne; dsimp only [F_e]; split_ifs with h1 h2
        · exact hF_F _ _ (fun h => hne (congrArg Subtype.val (eqv.injective h)))
        · exact Finset.disjoint_empty_right _
        · exact Finset.disjoint_empty_left _
        · exact Finset.disjoint_empty_left _
      · intro _
        refine ⟨hH2_reg, hHbr_reg, fun t ht => ?_⟩
        simp only [F_e, dif_pos ht]
        exact hFp_reg (eqv ⟨t, ht⟩)
    · refine ⟨∅, ∅, fun _ => ∅, by simp, by simp, by simp, fun _ _ => rfl,
        Finset.disjoint_empty_left _, fun _ => Finset.disjoint_empty_left _,
        fun _ => Finset.disjoint_empty_left _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun h => (he h).elim⟩
  choose H2_e Hbr_e F_e hH2_e_sub hHbr_e_sub hFe_sub hFe_zero hH2_Hbr_e hF_H2_e hF_Hbr_e hF_F_e hreg_e using hex_e
  let H2 : Finset (V × V) := R0.biUnion H2_e
  let H_bridge : Finset (V × V) := R0.biUnion Hbr_e
  let F_base : Fin r_base → Finset (V × V) := fun t => R0.biUnion (fun e => F_e e t)
  have hpair_disj : ∀ e1 e2 : Fin L × Fin L, e1 ≠ e2 →
      Disjoint (pairPart G' (P_div.cl e1.1) (P_div.cl e1.2))
               (pairPart G' (P_div.cl e2.1) (P_div.cl e2.2)) := by
    intro e1 e2 hne
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have h1 := (Finset.mem_filter.mp ha1).2
    have h2 := (Finset.mem_filter.mp ha2).2
    by_cases hf : e1.1 = e2.1
    · have hs : e1.2 ≠ e2.2 := fun hs => hne (Prod.ext hf hs)
      exact Finset.disjoint_left.mp (equalPartition_disj P_div hs) h1.2 h2.2
    · exact Finset.disjoint_left.mp (equalPartition_disj P_div hf) h1.1 h2.1
  have hpd_restrict : ∀ (H : Finset (V × V)) (e : Fin L × Fin L) (H_loc : Finset (V × V)),
      (∀ X Y : Finset V, X ⊆ P_div.cl e.1 → Y ⊆ P_div.cl e.2 →
        pairPart H X Y = pairPart H_loc X Y) →
      ∀ (ε d : ℝ), IsEpsDRegular ε d H_loc (P_div.cl e.1) (P_div.cl e.2) →
      IsEpsDRegular ε d H (P_div.cl e.1) (P_div.cl e.2) := by
    intro H e H_loc heq ε d hreg
    have hden : ∀ X Y : Finset V, X ⊆ P_div.cl e.1 → Y ⊆ P_div.cl e.2 →
        pairDensity H X Y = pairDensity H_loc X Y := fun X Y hX hY => by
      unfold pairDensity pairArcCard
      exact congrArg (fun S => (S.card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))) (heq X Y hX hY)
    refine ⟨fun X Y hX hY hXc hYc => ?_, ?_⟩
    · rw [hden _ _ Finset.Subset.rfl Finset.Subset.rfl, hden X Y hX hY]
      exact hreg.1 X Y hX hY hXc hYc
    · rw [hden _ _ Finset.Subset.rfl Finset.Subset.rfl]; exact hreg.2
  refine ⟨H2, H_bridge, F_base, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; rcases Finset.mem_biUnion.mp ha with ⟨e, _, hae⟩
    exact (Finset.mem_filter.mp (hH2_e_sub e a hae)).1
  · intro a ha; rcases Finset.mem_biUnion.mp ha with ⟨e, _, hae⟩
    exact (Finset.mem_filter.mp (hHbr_e_sub e a hae)).1
  · intro t a ha; rcases Finset.mem_biUnion.mp ha with ⟨e, _, hae⟩
    exact (Finset.mem_filter.mp (hFe_sub e t a hae)).1
  · rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_biUnion.mp ha1 with ⟨e1, _, he1⟩
    rcases Finset.mem_biUnion.mp ha2 with ⟨e2, _, he2⟩
    by_cases heq : e1 = e2
    · subst heq; exact Finset.disjoint_left.mp (hH2_Hbr_e e1) he1 he2
    · exact Finset.disjoint_left.mp (hpair_disj e1 e2 heq) (hH2_e_sub e1 a he1) (hHbr_e_sub e2 a he2)
  · intro t; rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_biUnion.mp ha1 with ⟨e1, _, he1⟩
    rcases Finset.mem_biUnion.mp ha2 with ⟨e2, _, he2⟩
    by_cases heq : e1 = e2
    · subst heq; exact Finset.disjoint_left.mp (hF_H2_e e1 t) he1 he2
    · exact Finset.disjoint_left.mp (hpair_disj e1 e2 heq) (hFe_sub e1 t a he1) (hH2_e_sub e2 a he2)
  · intro t; rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_biUnion.mp ha1 with ⟨e1, _, he1⟩
    rcases Finset.mem_biUnion.mp ha2 with ⟨e2, _, he2⟩
    by_cases heq : e1 = e2
    · subst heq; exact Finset.disjoint_left.mp (hF_Hbr_e e1 t) he1 he2
    · exact Finset.disjoint_left.mp (hpair_disj e1 e2 heq) (hFe_sub e1 t a he1) (hHbr_e_sub e2 a he2)
  · intro t1 t2 hne; rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_biUnion.mp ha1 with ⟨e1, _, he1⟩
    rcases Finset.mem_biUnion.mp ha2 with ⟨e2, _, he2⟩
    by_cases heq : e1 = e2
    · subst heq; exact Finset.disjoint_left.mp (hF_F_e e1 t1 t2 hne) he1 he2
    · exact Finset.disjoint_left.mp (hpair_disj e1 e2 heq) (hFe_sub e1 t1 a he1) (hFe_sub e2 t2 a he2)
  · intro e he
    refine hpd_restrict H2 e (H2_e e) (fun X Y hX hY => ?_) _ _ (hreg_e e he).1
    ext a; simp only [pairPart, H2, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨e', _, hae'⟩, h1, h2⟩
      have heq : e' = e := by
        by_contra hne
        have hp1 := hH2_e_sub e' a hae'
        have hp2 : a ∈ pairPart G' (P_div.cl e.1) (P_div.cl e.2) :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1).1, hX h1, hY h2⟩
        exact Finset.disjoint_left.mp (hpair_disj e' e hne) hp1 hp2
      subst heq; exact ⟨hae', h1, h2⟩
    · rintro ⟨hae, h1, h2⟩; exact ⟨⟨e, he, hae⟩, h1, h2⟩
  · intro e he
    refine hpd_restrict H_bridge e (Hbr_e e) (fun X Y hX hY => ?_) _ _ (hreg_e e he).2.1
    ext a; simp only [pairPart, H_bridge, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨e', _, hae'⟩, h1, h2⟩
      have heq : e' = e := by
        by_contra hne
        have hp1 := hHbr_e_sub e' a hae'
        have hp2 : a ∈ pairPart G' (P_div.cl e.1) (P_div.cl e.2) :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1).1, hX h1, hY h2⟩
        exact Finset.disjoint_left.mp (hpair_disj e' e hne) hp1 hp2
      subst heq; exact ⟨hae', h1, h2⟩
    · rintro ⟨hae, h1, h2⟩; exact ⟨⟨e, he, hae⟩, h1, h2⟩
  · intro t c
    set e := (c, σ0_base t c)
    have he : e ∈ R0 := hσ0 t c
    have ht : t ∈ Tset e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    refine hpd_restrict (F_base t) e (F_e e t) (fun X Y hX hY => ?_) _ _ ((hreg_e e he).2.2 t ht)
    ext a; simp only [pairPart, F_base, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨e', _, hae'⟩, h1, h2⟩
      have heq : e' = e := by
        by_contra hne
        have hp1 := hFe_sub e' t a hae'
        have hp2 : a ∈ pairPart G' (P_div.cl e.1) (P_div.cl e.2) :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1).1, hX h1, hY h2⟩
        exact Finset.disjoint_left.mp (hpair_disj e' e hne) hp1 hp2
      subst heq; exact ⟨hae', h1, h2⟩
    · rintro ⟨hae, h1, h2⟩; exact ⟨⟨e, he, hae⟩, h1, h2⟩
  · intro t a ha
    rcases Finset.mem_biUnion.mp ha with ⟨e, _, hae⟩
    have ht : t ∈ Tset e := by
      by_contra hnot
      rw [hFe_zero e t hnot] at hae; simp at hae
    have hσeq : σ0_base t e.1 = e.2 := (Finset.mem_filter.mp ht).2
    have hmem := (Finset.mem_filter.mp (hFe_sub e t a hae)).2
    exact ⟨e.1, hmem.1, by rw [hσeq]; exact hmem.2⟩

end Lemma37Split

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.RegularFactor
