import Mathlib
import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven.Basic

/-!
# Greedy short paths (length 2 or 3) for non-final matching edges
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework

/-- Given `a ≠ b` and an available set `U` disjoint from `{a, b}` such that `a` and `b`
each have at least `ε n` neighbours in `U`, lower `(p, ε)`-regularity (with `ε < p`) gives
a path of length 2 (`a - x - b`) or length 3 (`a - x - y - b`) in `G` with internal vertices
in `U`. -/
lemma exists_short_path_in_avail {V : Type} [Fintype V] [DecidableEq V]
    {p ε : ℝ} {G : Finset (Finset V)} (hG2 : ∀ e ∈ G, e.card = 2)
    (hLR : IsLowerRegular p ε G) (hεp : ε < p) (hε0 : 0 < ε) (hn_pos : 0 < Fintype.card V)
    {a b : V} (hab : a ≠ b) {U : Finset V} (haU : a ∉ U) (hbU : b ∉ U)
    (ha_deg : ε * (Fintype.card V : ℝ) ≤ ((nbrs G a ∩ U).card : ℝ))
    (hb_deg : ε * (Fintype.card V : ℝ) ≤ ((nbrs G b ∩ U).card : ℝ)) :
    ∃ (I : Finset V) (P : Finset (Finset V)),
      I ⊆ U ∧ I.card ≤ 2 ∧ P ⊆ G ∧
      (∀ e ∈ P, e ⊆ ({a, b} : Finset V) ∪ I) ∧
      HasProperEdgeColoring P 2 ∧
      (∀ v : V, finsetDeg P v =
        if v = a ∨ v = b then 1
        else if v ∈ I then 2 else 0) := by
  let Na : Finset V := nbrs G a ∩ U
  let Nb : Finset V := nbrs G b ∩ U
  by_cases hcomm : (Na ∩ Nb).Nonempty
  · rcases hcomm with ⟨x, hx⟩
    have hxa : x ∈ Na := (Finset.mem_inter.mp hx).1
    have hxb : x ∈ Nb := (Finset.mem_inter.mp hx).2
    have hxU : x ∈ U := (Finset.mem_inter.mp hxa).2
    have hax_mem : ({a, x} : Finset V) ∈ G := (Finset.mem_filter.mp (Finset.mem_inter.mp hxa).1).2.2
    have hbx_mem : ({b, x} : Finset V) ∈ G := (Finset.mem_filter.mp (Finset.mem_inter.mp hxb).1).2.2
    have hxa_ne : x ≠ a := fun h => haU (h ▸ hxU)
    have hxb_ne : x ≠ b := fun h => hbU (h ▸ hxU)
    let g : Fin 3 → V := ![a, x, b]
    have hg : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
      · exact absurd hij hxa_ne.symm
      · exact absurd hij hab
      · exact absurd hij hxa_ne
      · exact absurd hij hxb_ne
      · exact absurd hij hab.symm
      · exact absurd hij hxb_ne.symm
    refine ⟨{x}, pathEdges g, Finset.singleton_subset_iff.mpr hxU, by simp, ?_, ?_,
      pathEdges_two_coloring hg, ?_⟩
    · apply pathEdges_subset
      intro i
      fin_cases i
      · simpa [g] using hax_mem
      · simpa [g, Finset.pair_comm] using hbx_mem
    · intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      fin_cases i <;> intro v hv <;> simp [g] at hv ⊢ <;> tauto
    · intro v
      rw [pathEdges_deg (by omega : 1 ≤ 2) hg v]
      have h0 : g 0 = a := rfl
      have h2 : g (Fin.last 2) = b := rfl
      rw [h0, h2]
      by_cases hvab : v = a ∨ v = b
      · have hex : ∃ j : Fin 3, g j = v := by
          rcases hvab with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨2, rfl⟩
        simp [hex, hvab]
      · simp only [hvab, ↓reduceIte]
        by_cases hvx : v = x
        · subst hvx
          have hex : ∃ j : Fin 3, g j = v := ⟨1, rfl⟩
          simp [hex]
        · have hno : ¬∃ j : Fin 3, g j = v := by
            rintro ⟨j, rfl⟩
            fin_cases j <;> simp [g] at hvab hvx
          simp [hno, hvx]
  · rw [Finset.not_nonempty_iff_eq_empty] at hcomm
    have hdisj : Disjoint Na Nb := Finset.disjoint_iff_inter_eq_empty.mpr hcomm
    have hcross := hLR Na Nb hdisj ha_deg hb_deg
    have hpos : (0 : ℝ) < (p - ε) * (Na.card : ℝ) * (Nb.card : ℝ) := by
      have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
      have hNa_pos : (0 : ℝ) < (Na.card : ℝ) := lt_of_lt_of_le (mul_pos hε0 hnR) ha_deg
      have hNb_pos : (0 : ℝ) < (Nb.card : ℝ) := lt_of_lt_of_le (mul_pos hε0 hnR) hb_deg
      exact mul_pos (mul_pos (sub_pos.mpr hεp) hNa_pos) hNb_pos
    have hcard_pos : 0 < (crossEdges G Na Nb).card := by
      have : (0 : ℝ) < ((crossEdges G Na Nb).card : ℝ) := lt_of_lt_of_le hpos hcross
      exact_mod_cast this
    rcases Finset.card_pos.mp hcard_pos with ⟨e, he⟩
    have he' := Finset.mem_filter.mp he
    rcases he'.2.1 with ⟨x, hx⟩
    rcases he'.2.2 with ⟨y, hy⟩
    have hxe : x ∈ e := (Finset.mem_inter.mp hx).1
    have hxNa : x ∈ Na := (Finset.mem_inter.mp hx).2
    have hye : y ∈ e := (Finset.mem_inter.mp hy).1
    have hyNb : y ∈ Nb := (Finset.mem_inter.mp hy).2
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdisj hxNa (h ▸ hyNb)
    have he_eq : e = {x, y} := by
      have hsub : ({x, y} : Finset V) ⊆ e := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hcard : ({x, y} : Finset V).card = e.card := by
        rw [Finset.card_pair hxy, hG2 e he'.1]
      exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm
    have hxy_mem : ({x, y} : Finset V) ∈ G := he_eq ▸ he'.1
    have hxU : x ∈ U := (Finset.mem_inter.mp hxNa).2
    have hyU : y ∈ U := (Finset.mem_inter.mp hyNb).2
    have hax_mem : ({a, x} : Finset V) ∈ G := (Finset.mem_filter.mp (Finset.mem_inter.mp hxNa).1).2.2
    have hby_mem : ({b, y} : Finset V) ∈ G := (Finset.mem_filter.mp (Finset.mem_inter.mp hyNb).1).2.2
    have hxa_ne : x ≠ a := fun h => haU (h ▸ hxU)
    have hxb_ne : x ≠ b := fun h => hbU (h ▸ hxU)
    have hya_ne : y ≠ a := fun h => haU (h ▸ hyU)
    have hyb_ne : y ≠ b := fun h => hbU (h ▸ hyU)
    let g : Fin 4 → V := ![a, x, y, b]
    have hg : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
      · exact absurd hij hxa_ne.symm
      · exact absurd hij hya_ne.symm
      · exact absurd hij hab
      · exact absurd hij hxa_ne
      · exact absurd hij hxy
      · exact absurd hij hxb_ne
      · exact absurd hij hya_ne
      · exact absurd hij hxy.symm
      · exact absurd hij hyb_ne
      · exact absurd hij hab.symm
      · exact absurd hij hxb_ne.symm
      · exact absurd hij hyb_ne.symm
    refine ⟨{x, y}, pathEdges g, ?_, by rw [Finset.card_pair hxy], ?_, ?_,
      pathEdges_two_coloring hg, ?_⟩
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · apply pathEdges_subset
      intro i
      fin_cases i
      · simpa [g] using hax_mem
      · simpa [g] using hxy_mem
      · simpa [g, Finset.pair_comm] using hby_mem
    · intro f hf
      rcases Finset.mem_image.mp hf with ⟨i, _, rfl⟩
      fin_cases i <;> intro v hv <;> simp [g] at hv ⊢ <;> tauto
    · intro v
      rw [pathEdges_deg (by omega : 1 ≤ 3) hg v]
      have h0 : g 0 = a := rfl
      have h3 : g (Fin.last 3) = b := rfl
      rw [h0, h3]
      by_cases hvab : v = a ∨ v = b
      · have hex : ∃ j : Fin 4, g j = v := by
          rcases hvab with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨3, rfl⟩
        simp [hex, hvab]
      · simp only [hvab, ↓reduceIte]
        by_cases hvxy : v = x ∨ v = y
        · have hex : ∃ j : Fin 4, g j = v := by
            rcases hvxy with rfl | rfl
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
          simp [hex, hvxy]
        · have hno : ¬∃ j : Fin 4, g j = v := by
            rintro ⟨j, rfl⟩
            fin_cases j <;> simp [g] at hvab hvxy
          simp [hno, hvxy]

/-- Greedily build vertex-disjoint short paths (length 2 or 3) for every pair in a submatching
`M' ⊆ M`, avoiding `vertsOf M` (except each pair's own endpoints). -/
lemma extract_short_paths {V : Type} [Fintype V] [DecidableEq V]
    {p α ε : ℝ} {n : ℕ} (hnV : Fintype.card V = n) (hn_pos : 0 < n)
    {G : Finset (Finset V)} (hG2 : ∀ e ∈ G, e.card = 2)
    (hLR : IsLowerRegular p ε G) (hεp : ε < p) (hε0 : 0 < ε) (hεα : ε ≤ α / 5)
    (hdeg : ∀ v : V, α * (n : ℝ) ≤ (finsetDeg G v : ℝ))
    {M M' : Finset (Finset V)} (hM'M : M' ⊆ M)
    (hM2 : ∀ e ∈ M, e.card = 2) (hMmatch : IsMatching M)
    (hMcard : (M.card : ℝ) ≤ α * (n : ℝ) / 5) :
    ∃ (I_tot : Finset V) (F_short : Finset (Finset V)),
      Disjoint I_tot (vertsOf M) ∧
      I_tot.card ≤ 2 * M'.card ∧
      F_short ⊆ G ∧
      (∀ e ∈ F_short, e ⊆ vertsOf M' ∪ I_tot) ∧
      HasProperEdgeColoring F_short 2 ∧
      (∀ v : V, finsetDeg F_short v =
        if v ∈ vertsOf M' then 1
        else if v ∈ I_tot then 2 else 0) := by
  classical
  induction M' using Finset.induction_on with
  | empty =>
      refine ⟨∅, ∅, Finset.disjoint_empty_left _, by simp, Finset.empty_subset _,
        by simp, ⟨fun e => absurd e.2 (Finset.not_mem_empty _),
          fun e => absurd e.2 (Finset.not_mem_empty _)⟩, ?_⟩
      intro v; simp [vertsOf, finsetDeg]
  | @insert e M' heM' ih =>
      have hsub' : M' ⊆ M := Finset.Subset.trans (Finset.subset_insert e M') hM'M
      have heM : e ∈ M := hM'M (Finset.mem_insert_self e M')
      obtain ⟨I_tot, F_short, hIdisj, hIcard, hFG, hFsupp, hFcol, hFdeg⟩ := ih hsub'
      rcases Finset.card_eq_two.mp (hM2 e heM) with ⟨a, b, hab, rfl⟩
      let Used : Finset V := vertsOf M ∪ I_tot
      let U : Finset V := Finset.univ \ Used
      have hvertsM_card : (vertsOf M).card ≤ 2 * M.card := by
        calc (vertsOf M).card = (M.biUnion id).card := rfl
          _ ≤ ∑ f ∈ M, f.card := Finset.card_biUnion_le
          _ = ∑ _f ∈ M, 2 := Finset.sum_congr rfl (fun f hf => hM2 f hf)
          _ = 2 * M.card := by simp [Nat.mul_comm]
      have hM'lt : M'.card < M.card := by
        have h1 : (insert ({a, b} : Finset V) M').card ≤ M.card := Finset.card_le_card hM'M
        rw [Finset.card_insert_of_not_mem heM'] at h1; omega
      have hUsed_card : (Used.card : ℝ) ≤ (4 / 5 : ℝ) * α * (n : ℝ) := by
        have hnat : Used.card ≤ 4 * M.card := by
          have h1 : Used.card ≤ (vertsOf M).card + I_tot.card := Finset.card_union_le _ _
          omega
        have hcast : (Used.card : ℝ) ≤ 4 * (M.card : ℝ) := by exact_mod_cast hnat
        linarith
      have hdeg_in_U : ∀ v : V, ε * (Fintype.card V : ℝ) ≤ ((nbrs G v ∩ U).card : ℝ) := by
        intro v
        have hsplit : (nbrs G v).card ≤ (nbrs G v ∩ U).card + Used.card := by
          have hsub : nbrs G v ⊆ (nbrs G v ∩ U) ∪ Used := by
            intro x hx
            by_cases hxu : x ∈ Used
            · exact Finset.mem_union_right _ hxu
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxu⟩⟩)
          exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        rw [nbrs_card_eq_finsetDeg hG2 v] at hsplit
        have hcast : (finsetDeg G v : ℝ) ≤ ((nbrs G v ∩ U).card : ℝ) + (Used.card : ℝ) := by
          exact_mod_cast hsplit
        have hv := hdeg v
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        rw [hnV]
        nlinarith only [hcast, hv, hUsed_card, hεα, hn_nn]
      have haU : a ∉ U := by
        simp only [U, Used, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨{a, b}, heM, by simp⟩)
      have hbU : b ∉ U := by
        simp only [U, Used, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨{a, b}, heM, by simp⟩)
      obtain ⟨I, P, hIU, hI2, hPG, hPsupp, hPcol, hPdeg⟩ :=
        exists_short_path_in_avail hG2 hLR hεp hε0 (hnV ▸ hn_pos) hab haU hbU
          (hdeg_in_U a) (hdeg_in_U b)
      have hI_disj_Used : Disjoint I Used :=
        Disjoint.mono_left hIU disjoint_sdiff_self_left
      have hI_disj_M : Disjoint I (vertsOf M) :=
        Disjoint.mono_right Finset.subset_union_left hI_disj_Used
      have hI_disj_Itot : Disjoint I I_tot :=
        Disjoint.mono_right Finset.subset_union_right hI_disj_Used
      have hab_disj_M' : Disjoint ({a, b} : Finset V) (vertsOf M') := by
        rw [Finset.disjoint_right]
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨f, hfM', hvf⟩
        have hne : ({a, b} : Finset V) ≠ f := fun h => heM' (h ▸ hfM')
        exact Finset.disjoint_right.mp (hMmatch {a, b} heM f (hsub' hfM') hne) hvf
      have hab_disj_Itot : Disjoint ({a, b} : Finset V) I_tot := by
        refine Disjoint.mono_left ?_ hIdisj.symm
        intro v hv; exact Finset.mem_biUnion.mpr ⟨{a, b}, heM, hv⟩
      have hVdisj : ∀ e₁ ∈ F_short, ∀ e₂ ∈ P, Disjoint e₁ e₂ := by
        intro e₁ he₁ e₂ he₂
        refine Disjoint.mono (hFsupp e₁ he₁) (hPsupp e₂ he₂) ?_
        rw [Finset.disjoint_union_right, Finset.disjoint_union_left, Finset.disjoint_union_left]
        exact ⟨⟨hab_disj_M'.symm, hab_disj_Itot.symm⟩,
          ⟨Disjoint.mono_left (Finset.biUnion_subset_biUnion_of_subset_left id hsub') hI_disj_M.symm,
           hI_disj_Itot.symm⟩⟩
      refine ⟨I_tot ∪ I, F_short ∪ P, Finset.disjoint_union_left.mpr ⟨hIdisj, hI_disj_M⟩, ?_,
        Finset.union_subset hFG hPG, ?_,
        hasProperEdgeColoring_union_vertexDisjoint hVdisj hFcol hPcol, ?_⟩
      · rw [Finset.card_insert_of_not_mem heM']
        have := Finset.card_union_le I_tot I; omega
      · intro f hf
        rcases Finset.mem_union.mp hf with hf1 | hf2
        · refine Finset.Subset.trans (hFsupp f hf1) ?_
          exact Finset.union_subset_union
            (Finset.biUnion_subset_biUnion_of_subset_left id (Finset.subset_insert _ _))
            Finset.subset_union_left
        · refine Finset.Subset.trans (hPsupp f hf2) ?_
          refine Finset.union_subset ?_ (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right)
          intro v hv
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨{a, b}, Finset.mem_insert_self _ _, hv⟩)
      · intro v
        rw [finsetDeg_union_of_vertexDisjoint hVdisj v, hFdeg v, hPdeg v]
        have hmem_ins : v ∈ vertsOf (insert ({a, b} : Finset V) M') ↔
            (v = a ∨ v = b) ∨ v ∈ vertsOf M' := by
          simp only [vertsOf, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨e, rfl | he, hv⟩
            · left; exact Finset.mem_insert.mp hv |>.imp id Finset.mem_singleton.mp
            · right; exact ⟨e, he, hv⟩
          · rintro ((rfl | rfl) | ⟨e, he, hv⟩)
            · exact ⟨{v, b}, Or.inl rfl, by simp⟩
            · exact ⟨{a, v}, Or.inl rfl, by simp⟩
            · exact ⟨e, Or.inr he, hv⟩
        simp only [hmem_ins, Finset.mem_union]
        by_cases hvab : v = a ∨ v = b
        · have hvM' : v ∉ vertsOf M' :=
            Finset.disjoint_left.mp hab_disj_M' (by simpa [Finset.mem_insert, Finset.mem_singleton] using hvab)
          have hvItot : v ∉ I_tot :=
            Finset.disjoint_left.mp hab_disj_Itot (by simpa [Finset.mem_insert, Finset.mem_singleton] using hvab)
          simp [hvab, hvM', hvItot]
        · by_cases hvM' : v ∈ vertsOf M'
          · have hvI : v ∉ I :=
              Finset.disjoint_right.mp hI_disj_M (Finset.biUnion_subset_biUnion_of_subset_left id hsub' hvM')
            simp [hvab, hvM', hvI]
          · by_cases hvItot : v ∈ I_tot
            · have hvI : v ∉ I := Finset.disjoint_right.mp hI_disj_Itot hvItot
              simp [hvab, hvM', hvItot, hvI]
            · by_cases hvI : v ∈ I <;> simp [hvab, hvM', hvItot, hvI]

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven
