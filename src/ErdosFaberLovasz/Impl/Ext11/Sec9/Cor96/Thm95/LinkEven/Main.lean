import Mathlib
import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirCoverAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Prop310
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.Thm62.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven.Basic
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven.Cycle
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven.ShortPaths
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven.ContractHam

/-!
# Even-order spanning linear forest with prescribed leaves (`SpanningLinearForestEvenStatement`)
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirCoverAux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Prop310
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.Thm62
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven

/-- Even-order version of `SpanningLinearForestStatement` (fixing the `M = ∅, Odd n` parity obstruction). -/
def SpanningLinearForestEvenStatement : Prop :=
  ∀ p α : ℝ, 0 < p → p < 1 → 0 < α → α < 1 →
  ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ c0 →
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n → Even n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) →
    IsLowerRegular p ε G →
    (∀ v : V, α * (n : ℝ) ≤ (finsetDeg G v : ℝ)) →
  ∀ M : Finset (Finset V), (∀ e ∈ M, e.card = 2) → IsMatching M →
    (M.card : ℝ) ≤ α * (n : ℝ) / 5 →
    ∃ F : Finset (Finset V), F ⊆ G ∧ HasProperEdgeColoring F 2 ∧
      ∀ v : V, finsetDeg F v = if v ∈ vertsOf M then 1 else 2

/-- Bidirected digraph of a simple 2-graph `G`. -/
private def bidirDigraph {V : Type} [Fintype V] [DecidableEq V] (G : Finset (Finset V)) :
    Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun a => a.1 ≠ a.2 ∧ ({a.1, a.2} : Finset V) ∈ G)

private lemma bidirDigraph_props {V : Type} [Fintype V] [DecidableEq V]
    {G : Finset (Finset V)} (hG2 : ∀ e ∈ G, e.card = 2) :
    IsLooplessDigraph (bidirDigraph G) ∧
    (∀ v : V, dOut (bidirDigraph G) v = finsetDeg G v) ∧
    (∀ v : V, dIn (bidirDigraph G) v = finsetDeg G v) ∧
    (∀ v : V, inNbrs (bidirDigraph G) v = nbrs G v) := by
  have hin : ∀ v : V, inNbrs (bidirDigraph G) v = nbrs G v := by
    intro v; ext u
    simp only [inNbrs, nbrs, bidirDigraph, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, hmem⟩ => ⟨hne, by simpa [Finset.pair_comm] using hmem⟩,
      fun ⟨hne, hmem⟩ => ⟨hne, by simpa [Finset.pair_comm] using hmem⟩⟩
  refine ⟨fun a ha => (Finset.mem_filter.mp ha).2.1, ?_, ?_, hin⟩
  · intro v
    rw [← nbrs_card_eq_finsetDeg hG2 v]
    unfold dOut nbrs bidirDigraph
    refine Finset.card_bij (fun a _ => a.2) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨ha.2 ▸ ha.1.1.symm, ha.2 ▸ ha.1.2⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := (Finset.mem_filter.mp ha₁).2
      have h2 := (Finset.mem_filter.mp ha₂).2
      exact Prod.ext (h1.trans h2.symm) heq
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨(v, u), by simp [hu.1.symm, hu.2], rfl⟩
  · intro v
    rw [← nbrs_card_eq_finsetDeg hG2 v, ← hin v]
    unfold dIn inNbrs
    refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      have := ha.2; subst this; exact ha.1
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := (Finset.mem_filter.mp ha₁).2
      have h2 := (Finset.mem_filter.mp ha₂).2
      exact Prod.ext heq (h1.trans h2.symm)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨(u, v), by simp [hu], rfl⟩

theorem spanning_linear_forest_even : SpanningLinearForestEvenStatement := by
  classical
  intro p α hp0 hp1 hα0 hα1
  let τ0 : ℝ := min (3 * α / 4) (1 / 2)
  have hτ0_pos : 0 < τ0 := lt_min (by linarith) (by norm_num)
  have hτ0_lt1 : τ0 < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hτ0_le : τ0 ≤ 3 * α / 4 := min_le_left _ _
  let α' : ℝ := α / 6
  have hα'_pos : 0 < α' := by dsimp only [α']; linarith
  have hα'_lt1 : α' < 1 := by dsimp only [α']; linarith
  let τ' : ℝ := min (3 * α' / 4) (1 / 2)
  have hτ'_pos : 0 < τ' := lt_min (by linarith) (by norm_num)
  have hτ'_lt1 : τ' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hτ'_le : τ' ≤ 3 * α' / 4 := min_le_left _ _
  obtain ⟨c1, hc1_pos, hc1_le_τ0, hP1⟩ := prop_3_10 p τ0 hp0 hp1 hτ0_pos hτ0_lt1
  obtain ⟨c2, hc2_pos, hc2_le_τ'2, hP2⟩ := prop_3_10 p (τ' / 2) hp0 hp1 (by linarith) (by linarith)
  let c0 : ℝ := min (min c1 (c2 / 5)) (min (α / 5) (p / 2))
  have hc0_pos : 0 < c0 := lt_min (lt_min hc1_pos (by linarith)) (lt_min (by linarith) (by linarith))
  have hc0_le1 : c0 ≤ 1 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
  refine ⟨c0, hc0_pos, hc0_le1, ?_⟩
  intro ε hε0 hεc0
  have hε_c1 : ε ≤ c1 := le_trans hεc0 (le_trans (min_le_left _ _) (min_le_left _ _))
  have h5ε_c2 : 5 * ε ≤ c2 := by
    have : ε ≤ c2 / 5 := le_trans hεc0 (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith
  have hε_α5 : ε ≤ α / 5 := le_trans hεc0 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_p : ε < p := by
    have : ε ≤ p / 2 := le_trans hεc0 (le_trans (min_le_right _ _) (min_le_right _ _))
    linarith
  have hε_τ0 : ε ≤ τ0 := le_trans hε_c1 hc1_le_τ0
  have h2ε_τ' : 2 * ε ≤ τ' := by linarith [le_trans h5ε_c2 hc2_le_τ'2]
  obtain ⟨n1, hn1_ge, hExp1⟩ := hP1 ε hε0 hε_c1
  obtain ⟨n2, hn2_ge, hExp2⟩ := hP2 (5 * ε) (by linarith) h5ε_c2
  obtain ⟨nH1, hnH1_ge, hHam1⟩ :=
    robust_outexpander_hamilton_cycle α ε τ0 hα0 hα1 hε0 hε_τ0 hτ0_lt1 hτ0_le
  obtain ⟨nH2, hnH2_ge, hHam2⟩ :=
    robust_outexpander_hamilton_cycle α' (2 * ε) τ' hα'_pos hα'_lt1 (by linarith) h2ε_τ' hτ'_lt1 hτ'_le
  let n0 : ℕ := max (max (max n1 nH1) 4)
    (max (5 * (max n2 (nH2 + 1))) (max (Nat.ceil (60 / α)) (max (Nat.ceil (10 / τ')) (Nat.ceil (10 / (3 * ε))))))
  refine ⟨n0, by omega, ?_⟩
  intro n hn hnEven V _ _ hnV G hG2 hLR hdeg M hM2 hMmatch hMcard
  have hn_pos : 0 < n := by omega
  by_cases hMempty : M = ∅
  · subst hMempty
    have hRE := hExp1 n (by omega) hnV G hG2 hLR
    obtain ⟨hloop, hdOut, hdIn, hin⟩ := bidirDigraph_props hG2
    have hROE : IsRobustOutExpander ε τ0 (bidirDigraph G) := by
      refine ⟨hRE.1, hRE.2.1, fun S hS1 hS2 => ?_⟩
      have h1 := hRE.2.2 S hS1 hS2
      have heq : robustOutNbrs ε (bidirDigraph G) S = robustNbrs ε G S := by
        ext x; simp only [robustOutNbrs, robustNbrs, Finset.mem_filter, Finset.mem_univ, true_and, hin]
      rwa [heq]
    have hsemideg : ∀ v : V, α * (n : ℝ) ≤ (dOut (bidirDigraph G) v : ℝ) ∧
        α * (n : ℝ) ≤ (dIn (bidirDigraph G) v : ℝ) := by
      intro v; rw [hdOut v, hdIn v]; exact ⟨hdeg v, hdeg v⟩
    obtain ⟨C, _, hCD, f, hCeq⟩ := hHam1 n (by omega) hnV (bidirDigraph G) hloop hROE hsemideg
    have hn4 : 4 ≤ Fintype.card V := by omega
    refine ⟨evenCycleEdges (by omega : 0 < Fintype.card V) f, ?_,
      evenCycleEdges_two_coloring hn4 (hnV.symm ▸ hnEven) f, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      have harc : dirCycleEdge (by omega : 0 < Fintype.card V) f i ∈ bidirDigraph G :=
        hCD (hCeq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      exact (Finset.mem_filter.mp harc).2.2
    · intro v
      rw [evenCycleEdges_deg (by omega : 3 ≤ Fintype.card V) f v]
      simp [vertsOf]
  · have hMne : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr hMempty
    rcases hMne with ⟨e_last, he_last⟩
    let M' : Finset (Finset V) := M.erase e_last
    have hM'sub : M' ⊆ M := Finset.erase_subset e_last M
    obtain ⟨I_tot, F_short, hIdisj, hIcard, hFG, hFsupp, hFcol, hFdeg⟩ :=
      extract_short_paths hnV hn_pos hG2 hLR hε_p hε0 hε_α5 hdeg hM'sub hM2 hMmatch hMcard
    rcases Finset.card_eq_two.mp (hM2 e_last he_last) with ⟨a, b, hab, rfl⟩
    let Used : Finset V := vertsOf M' ∪ I_tot
    let R : Finset V := Finset.univ \ Used
    have hab_disj_M' : Disjoint ({a, b} : Finset V) (vertsOf M') := by
      rw [Finset.disjoint_right]; intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨f, hfM', hvf⟩
      have hne : ({a, b} : Finset V) ≠ f := (Finset.mem_erase.mp hfM').1.symm
      exact Finset.disjoint_right.mp (hMmatch {a, b} he_last f (hM'sub hfM') hne) hvf
    have hab_disj_I : Disjoint ({a, b} : Finset V) I_tot :=
      Disjoint.mono_left (fun v hv => Finset.mem_biUnion.mpr ⟨{a, b}, he_last, hv⟩) hIdisj.symm
    have haR : a ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, by
      intro h; rcases Finset.mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp hab_disj_M' (by simp) h1
      · exact Finset.disjoint_left.mp hab_disj_I (by simp) h2⟩
    have hbR : b ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, by
      intro h; rcases Finset.mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp hab_disj_M' (by simp) h1
      · exact Finset.disjoint_left.mp hab_disj_I (by simp) h2⟩
    have hUsed_nat : Used.card ≤ 4 * M.card := by
      have h1 : (vertsOf M').card ≤ 2 * M'.card := by
        calc (vertsOf M').card ≤ ∑ f ∈ M', f.card := Finset.card_biUnion_le
          _ = ∑ _f ∈ M', 2 := Finset.sum_congr rfl (fun f hf => hM2 f (hM'sub hf))
          _ = 2 * M'.card := by simp [Nat.mul_comm]
      have h2 : M'.card ≤ M.card := Finset.card_le_card hM'sub
      have h3 : Used.card ≤ (vertsOf M').card + I_tot.card := Finset.card_union_le (vertsOf M') I_tot
      omega
    have hUsed_real : (Used.card : ℝ) ≤ (4 / 5 : ℝ) * α * (n : ℝ) := by
      have hcast : (Used.card : ℝ) ≤ 4 * (M.card : ℝ) := by exact_mod_cast hUsed_nat
      linarith
    have hR_card_eq : R.card + Used.card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Used)
      simpa [R, hnV] using this
    have hR_real : (n : ℝ) / 5 ≤ (R.card : ℝ) := by
      have hcast : (R.card : ℝ) + (Used.card : ℝ) = (n : ℝ) := by exact_mod_cast hR_card_eq
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith only [hcast, hUsed_real, hα1, hn_nn]
    have hR_ge_n2 : n2 ≤ R.card := by
      have h5 : 5 * n2 ≤ n := by omega
      have h5r : (5 : ℝ) * (n2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h5
      have : (n2 : ℝ) ≤ (R.card : ℝ) := by linarith
      exact_mod_cast this
    have hR_ge_nH2 : nH2 + 1 ≤ R.card := by
      have h5 : 5 * (nH2 + 1) ≤ n := by omega
      have h5r : (5 : ℝ) * ((nH2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h5
      have : ((nH2 + 1 : ℕ) : ℝ) ≤ (R.card : ℝ) := by linarith
      exact_mod_cast this
    have hGR_LR : IsLowerRegular p (5 * ε) (inducedGraph G R) :=
      inducedGraph_lowerRegular hε0 hG2 hLR (hnV.symm ▸ hR_real)
    have hGR_RE : IsRobustExpander (5 * ε) (τ' / 2) (inducedGraph G R) :=
      hExp2 R.card hR_ge_n2 (Fintype.card_coe R) (inducedGraph G R)
        (inducedGraph_card_two hG2 R) hGR_LR
    have hW_tau : (2 : ℝ) ≤ τ' * (Fintype.card {x : V // x ∈ R} : ℝ) := by
      rw [Fintype.card_coe]
      have h1 : (10 / τ' : ℝ) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil (10 / τ') ≤ n by omega))
      have h2 : (10 : ℝ) ≤ τ' * (n : ℝ) := by linarith [(div_le_iff₀ hτ'_pos).mp h1]
      nlinarith only [h2, hR_real, hτ'_pos]
    have hW_eps : (2 : ℝ) ≤ 3 * ε * (Fintype.card {x : V // x ∈ R} : ℝ) := by
      rw [Fintype.card_coe]
      have h1 : (10 / (3 * ε) : ℝ) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil (10 / (3 * ε)) ≤ n by omega))
      have h2 : (10 : ℝ) ≤ 3 * ε * (n : ℝ) := by linarith [(div_le_iff₀ (by linarith : 0 < 3 * ε)).mp h1]
      nlinarith only [h2, hR_real, hε0]
    let a' : {x : V // x ∈ R} := ⟨a, haR⟩
    let b' : {x : V // x ∈ R} := ⟨b, hbR⟩
    have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
    let D := contractedDigraph (inducedGraph G R) a' b'
    have hD_ROE : IsRobustOutExpander (2 * ε) τ' D :=
      contractedDigraph_robustOutExpander hε0 hτ'_pos hτ'_lt1 h2ε_τ' hab' hGR_RE hW_tau hW_eps
    have hGR_deg : ∀ w : {x : V // x ∈ R}, Nat.ceil ((α / 5) * (n : ℝ)) ≤ (nbrs (inducedGraph G R) w).card := by
      intro w
      have h1 : (nbrs G w.1).card ≤ (nbrs G w.1 ∩ R).card + Used.card := by
        have hsub : nbrs G w.1 ⊆ (nbrs G w.1 ∩ R) ∪ Used := by
          intro u hu; by_cases huU : u ∈ Used
          · exact Finset.mem_union_right _ huU
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huU⟩⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h2 : (nbrs G w.1 ∩ R).card ≤ (nbrs (inducedGraph G R) w).card := by
        refine Finset.card_le_card_of_injOn (fun u => if hu : u ∈ R then ⟨u, hu⟩ else w) ?_ ?_
        · intro u hu
          have huN := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2
          have huR := (Finset.mem_inter.mp hu).2
          simp only [huR, ↓reduceDIte, nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => huN.1 (congrArg Subtype.val h), mem_inducedGraph_pair.mpr huN.2⟩
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1R := (Finset.mem_inter.mp hu₁).2
          have h2R := (Finset.mem_inter.mp hu₂).2
          simp only [h1R, h2R, ↓reduceDIte] at heq
          exact congrArg Subtype.val heq
      rw [nbrs_card_eq_finsetDeg hG2 w.1] at h1
      have hcast : (finsetDeg G w.1 : ℝ) ≤ ((nbrs (inducedGraph G R) w).card : ℝ) + (Used.card : ℝ) := by
        exact_mod_cast le_trans h1 (Nat.add_le_add_right h2 Used.card)
      have hlb : (α / 5) * (n : ℝ) ≤ ((nbrs (inducedGraph G R) w).card : ℝ) := by
        linarith [hdeg w.1, hUsed_real, hcast]
      exact Nat.ceil_le.mpr hlb
    have hD_card : Fintype.card {x : {v : V // v ∈ R} // x ≠ b'} = R.card - 1 := by
      have h1 : Fintype.card {x : {v : V // v ∈ R} // x ≠ b'} = (Finset.univ.erase b').card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ b'), Finset.card_univ, Fintype.card_coe]
    have hD_semideg : ∀ v : {x : {v : V // v ∈ R} // x ≠ b'},
        α' * ((R.card - 1 : ℕ) : ℝ) ≤ (dOut D v : ℝ) ∧
        α' * ((R.card - 1 : ℕ) : ℝ) ≤ (dIn D v : ℝ) := by
      intro v
      obtain ⟨ho, hi⟩ := contractedDigraph_semideg hab' hGR_deg v
      have h60 : (60 / α : ℝ) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil (60 / α) ≤ n by omega))
      have h60' : (60 : ℝ) ≤ α * (n : ℝ) := by linarith [(div_le_iff₀ hα0).mp h60]
      have hR_le_n : ((R.card - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show R.card - 1 ≤ n by omega)
      have hceil : (α / 5) * (n : ℝ) ≤ (Nat.ceil ((α / 5) * (n : ℝ)) : ℝ) := Nat.le_ceil _
      have h2le : 2 ≤ Nat.ceil ((α / 5) * (n : ℝ)) := by
        have : (2 : ℝ) ≤ (Nat.ceil ((α / 5) * (n : ℝ)) : ℝ) := by linarith
        exact_mod_cast this
      have hoR : (Nat.ceil ((α / 5) * (n : ℝ)) : ℝ) - 2 ≤ (dOut D v : ℝ) := by
        have : ((Nat.ceil ((α / 5) * (n : ℝ)) - 2 : ℕ) : ℝ) ≤ (dOut D v : ℝ) := by exact_mod_cast ho
        rwa [Nat.cast_sub h2le] at this
      have hiR : (Nat.ceil ((α / 5) * (n : ℝ)) : ℝ) - 2 ≤ (dIn D v : ℝ) := by
        have : ((Nat.ceil ((α / 5) * (n : ℝ)) - 2 : ℕ) : ℝ) ≤ (dIn D v : ℝ) := by exact_mod_cast hi
        rwa [Nat.cast_sub h2le] at this
      dsimp only [α']
      constructor <;> nlinarith only [hoR, hiR, hceil, h60', hR_le_n, hα0]
    obtain ⟨C, hC⟩ := hHam2 (R.card - 1) (Nat.le_sub_of_add_le hR_ge_nH2) hD_card D
      (contractedDigraph_loopless _ _ _) hD_ROE hD_semideg
    obtain ⟨P, hPG, hPR, hPcol, hPdeg⟩ := hamilton_path_of_contracted_cycle haR hbR hab hC
    have hVdisj : ∀ e₁ ∈ F_short, ∀ e₂ ∈ P, Disjoint e₁ e₂ := by
      intro e₁ he₁ e₂ he₂
      exact Disjoint.mono (hFsupp e₁ he₁) (hPR e₂ he₂) disjoint_sdiff_self_right
    refine ⟨F_short ∪ P, Finset.union_subset hFG hPG,
      hasProperEdgeColoring_union_vertexDisjoint hVdisj hFcol hPcol, ?_⟩
    intro v
    rw [finsetDeg_union_of_vertexDisjoint hVdisj v, hFdeg v, hPdeg v]
    have hvertsM : v ∈ vertsOf M ↔ (v = a ∨ v = b) ∨ v ∈ vertsOf M' := by
      have hMeq : M = insert ({a, b} : Finset V) M' := (Finset.insert_erase he_last).symm
      conv_lhs => rw [hMeq]
      simp only [vertsOf, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨e, rfl | he, hv⟩
        · left; exact (Finset.mem_insert.mp hv).imp id Finset.mem_singleton.mp
        · right; exact ⟨e, he, hv⟩
      · rintro ((rfl | rfl) | ⟨e, he, hv⟩)
        · exact ⟨{v, b}, Or.inl rfl, by simp⟩
        · exact ⟨{a, v}, Or.inl rfl, by simp⟩
        · exact ⟨e, Or.inr he, hv⟩
    simp only [hvertsM]
    by_cases hvR : v ∈ R
    · have hvU : v ∉ Used := (Finset.mem_sdiff.mp hvR).2
      have hvM' : v ∉ vertsOf M' := fun h => hvU (Finset.mem_union_left _ h)
      have hvI : v ∉ I_tot := fun h => hvU (Finset.mem_union_right _ h)
      by_cases hvab : v = a ∨ v = b <;> simp [hvR, hvM', hvI, hvab]
    · have hvU : v ∈ Used := by
        by_contra h; exact hvR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩)
      have hvab : ¬(v = a ∨ v = b) := by
        rintro (rfl | rfl)
        · exact hvR haR
        · exact hvR hbR
      rcases Finset.mem_union.mp hvU with hvM' | hvI
      · simp [hvR, hvab, hvM']
      · by_cases hvM' : v ∈ vertsOf M' <;> simp [hvR, hvab, hvM', hvI]

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven.Main
