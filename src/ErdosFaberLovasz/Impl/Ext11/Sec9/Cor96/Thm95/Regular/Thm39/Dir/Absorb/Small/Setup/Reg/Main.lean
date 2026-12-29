import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupAux
import ErdosFaberLovasz.Specs.Thm39RegPartAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.RegPart.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.ReducedSemiDeg.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.ReducedExpander.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Reg

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39RegPartAux

private lemma equalPartition_card_sum {V : Type} [Fintype V] [DecidableEq V] {L m : ℕ}
    (P : EqualPartition V L m) : P.exc.card + L * m = Fintype.card V := by
  have h1 : Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
  have hdisj : Disjoint P.exc (Finset.univ.biUnion (fun i : Fin L => P.cl i)) := by
    rw [Finset.disjoint_left]
    intro v hv hbu
    simp only [EqualPartition.exc, EqualPartition.cl, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion] at hv hbu
    rcases hbu with ⟨i, hi⟩
    rw [hv] at hi
    exact Option.noConfusion hi
  have hunion : P.exc ∪ Finset.univ.biUnion (fun i : Fin L => P.cl i) = Finset.univ := by
    ext v
    simp only [Finset.mem_union, EqualPartition.exc, EqualPartition.cl, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_biUnion, iff_true]
    cases h : P.color v with
    | none => left; rfl
    | some i => right; exact ⟨i, rfl⟩
  have hcl_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin L)) (fun i => P.cl i) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    rw [hvi] at hvj
    exact hij (Option.some.inj hvj)
  have hbu_card : (Finset.univ.biUnion (fun i : Fin L => P.cl i)).card = L * m := by
    rw [Finset.card_biUnion hcl_disj]
    have hcl_card : ∀ i : Fin L, (P.cl i).card = m := P.hcard
    simp [hcl_card]
  rw [h1, ← hunion, Finset.card_union_of_disjoint hdisj, hbu_card]

/-- Parent reduction: `ReducedRegPartStatement` from the three flat children. -/
theorem reduced_reg_part_from_children
    (hreg : RegPartDStatement) (hsemi : ReducedSemiDegStatement)
    (hexp : ReducedExpanderStatement) :
    ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupAux.ReducedRegPartStatement := by
  classical
  intro α hα0 hα1
  -- τ := α / 8
  refine ⟨α / 8, by linarith, le_refl _, ?_⟩
  intro ν hν0 hντ
  -- d := min (min (α/8) (ν/8)) (1/4)
  set d : ℝ := min (min (α / 8) (ν / 8)) (1 / 4) with hd_def
  have hd_le_α : d ≤ α / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hd_le_ν : d ≤ ν / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hd_le_q : d ≤ 1 / 4 := min_le_right _ _
  have hd_pos : 0 < d := by
    rw [hd_def]
    apply lt_min
    · apply lt_min <;> linarith
    · norm_num
  have hd_lt_half : d < 1 / 2 := by linarith
  refine ⟨d, hd_pos, hd_lt_half, ?_⟩
  intro ε hε0 hεlt
  intro L0 hL0
  have hε_lt_d4 : ε < d / 4 := hεlt
  have hε_le1 : ε < 1 := by linarith
  have hd_le1 : d ≤ 1 := by linarith
  have hd0 : 0 ≤ d := le_of_lt hd_pos
  have h2ε_lt : 2 * ε < d / 2 := by linarith
  have hd2ε_α : d + 2 * ε ≤ α / 2 := by linarith
  have hd2ε_ν : d + 2 * ε ≤ ν / 2 := by linarith
  have hdε_ν : d + ε ≤ ν / 2 := by linarith
  have hεν : ε ≤ ν / 2 := by linarith
  have hε_half : ε ≤ 1 / 2 := by linarith
  have hτlt : 2 * (α / 8) < 1 := by linarith
  -- apply the regularity child
  set M' : ℕ := max L0 1 with hM'_def
  have hM'1 : 1 ≤ M' := le_max_right _ _
  obtain ⟨M, n0, hn0_ge, hM'M, hregMain⟩ := hreg ε hε0 hε_le1 M' hM'1
  refine ⟨M, ?_, n0, hn0_ge, ?_⟩
  · exact le_trans (le_max_left _ _) hM'M
  · intro n hn V _ _ hcardV D hDloop hDe r hr hDreg
    obtain ⟨L, m, P, G', hM'L, hLM, hclean⟩ :=
      hregMain n hn hcardV D d hd0 hd_le1
    have hL0L : L0 ≤ L := le_trans (le_max_left _ _) hM'L
    have hL1 : L ≤ M := hLM
    have hLpos : 1 ≤ L := le_trans (by omega : 1 ≤ L0) hL0L
    obtain ⟨hexc_le, hG'sub, hdeg, hintra, hpair⟩ := hclean
    -- 0 < m
    have hsumP : P.exc.card + L * m = Fintype.card V := equalPartition_card_sum P
    have hn_ge3 : 3 ≤ n := le_trans hn0_ge hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hcardVn : Fintype.card V = n := hcardV
    have hexc_le_n : (P.exc.card : ℝ) ≤ ε * (n : ℝ) := by
      have h := hexc_le
      rwa [hcardVn] at h
    have hsumPn : P.exc.card + L * m = n := by rw [hsumP, hcardVn]
    have hmpos : 0 < m := by
      by_contra hcon
      have hm0 : m = 0 := by omega
      have hmul : L * m = 0 := by rw [hm0]; simp
      have hcard_exc : P.exc.card = n := by omega
      have hcast : (P.exc.card : ℝ) = (n : ℝ) := by exact_mod_cast hcard_exc
      have hle : (n : ℝ) ≤ ε * (n : ℝ) := by linarith only [hcast, hexc_le_n]
      have hlt : ε * (n : ℝ) < 1 * (n : ℝ) := by
        exact mul_lt_mul_of_pos_right hε_le1 hn_pos
      linarith
    -- distinctness / covering
    have hdisj_cl : ∀ i j : Fin L, i ≠ j → Disjoint (P.cl i) (P.cl j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro v hvi hvj
      simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
      rw [hvi] at hvj
      exact hij (Option.some.inj hvj)
    have hdisj_exc : ∀ i : Fin L, Disjoint P.exc (P.cl i) := by
      intro i
      rw [Finset.disjoint_left]
      intro v hv hvc
      simp only [EqualPartition.exc, EqualPartition.cl, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv hvc
      rw [hv] at hvc
      exact Option.noConfusion hvc
    have hcover : ∀ v : V, v ∈ P.exc ∨ ∃ i : Fin L, v ∈ P.cl i := by
      intro v
      cases h : P.color v with
      | none => left; simp [EqualPartition.exc, h]
      | some i => right; exact ⟨i, by simp [EqualPartition.cl, h]⟩
    -- the reduced digraph
    set R : Finset (Fin L × Fin L) := reducedDigraph ε d P D with hR_def
    have hR_loop : IsLooplessDigraph R := by
      intro a ha
      simp only [R, reducedDigraph, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ha.1
    have hR_pair : ∀ p ∈ R, IsEpsRegular ε D (P.cl p.1) (P.cl p.2) ∧
        d ≤ pairDensity D (P.cl p.1) (P.cl p.2) := by
      intro p hp
      simp only [R, reducedDigraph, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨hp.2.1, hp.2.2⟩
    have hr_ge : α * (Fintype.card V : ℝ) ≤ (r : ℝ) := by
      rw [hcardVn]; exact hr
    have hclean'' : IsCleanRegPartition D G' P d ε :=
      ⟨hexc_le, hG'sub, hdeg, hintra, hpair⟩
    have hSemi := hsemi D G' α d ε r L m P hα0 (le_of_lt hε0) hLpos hmpos hDreg hr_ge
      hd2ε_α hclean''
    have hExp := hexp D G' ν (α / 8) d ε L m P hν0 hντ hτlt (le_of_lt hε0) hε_half hεν hdε_ν
      hLpos hmpos hDe hclean''
    refine ⟨P.exc, L, m, P.cl, R, hL0L, hL1, hmpos, P.hcard, hdisj_cl, hdisj_exc, ?_, hcover,
      hR_loop, hExp, hSemi, hR_pair⟩
    · exact hexc_le_n

/-- `ReducedRegPartStatement` assembled from the three flat children. -/
theorem reduced_reg_part :
    ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupAux.ReducedRegPartStatement :=
  reduced_reg_part_from_children
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.RegPart.Main.reg_part_d
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.ReducedSemiDeg.Main.reduced_semideg
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.ReducedExpander.Main.reduced_expander

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Reg
