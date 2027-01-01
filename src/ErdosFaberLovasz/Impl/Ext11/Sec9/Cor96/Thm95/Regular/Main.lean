import ErdosFaberLovasz.Specs.Thm95Aux
import ErdosFaberLovasz.Specs.Thm39Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Prop310
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Reduction
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Main

open ErdosFaberLovasz.Specs.Thm95Aux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Reduction

private lemma robustNbrs_eq {V : Type} [Fintype V] [DecidableEq V]
    (ν : ℝ) (G : Finset (Finset V)) (S : Finset V) :
    ErdosFaberLovasz.Specs.Thm39Aux.robustNbrs ν G S =
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Prop310.robustNbrs ν G S := by
  ext x
  simp only [ErdosFaberLovasz.Specs.Thm39Aux.robustNbrs,
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Prop310.robustNbrs,
    Finset.mem_filter, Finset.mem_univ, true_and]

private lemma isRobustExpander_to_spec {V : Type} [Fintype V] [DecidableEq V]
    {ν τ : ℝ} {G : Finset (Finset V)}
    (h : ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Prop310.IsRobustExpander ν τ G) :
    ErdosFaberLovasz.Specs.Thm39Aux.IsRobustExpander ν τ G := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun S hS1 hS2 => ?_⟩
  rw [robustNbrs_eq]
  exact h3 S hS1 hS2

private lemma hasHamiltonDecomposition_of_spec {V : Type} [Fintype V] [DecidableEq V]
    {G : Finset (Finset V)} {r : ℕ}
    (h : ErdosFaberLovasz.Specs.Thm39Aux.HasHamiltonDecomposition G r) :
    HasHamiltonDecomposition G r := by
  rcases h with ⟨C, h1, h2, h3⟩
  exact ⟨C, h1, h2, h3⟩

theorem regular_optimal_coloring : RegularOptimalColoringStatement := by
  apply regular_optimal_coloring_of_thm39
  intro α hα0 hα1
  rcases ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Main.thm_3_9 α hα0 hα1 with
    ⟨τ, hτ0, hτ1, hT⟩
  refine ⟨τ, hτ0, hτ1, fun ν hν0 hντ => ?_⟩
  rcases hT ν hν0 hντ with ⟨n0, hn0, hT'⟩
  refine ⟨n0, hn0, fun n hn V _ _ hnV G hG2 hRE r hr hαr hreg => ?_⟩
  exact hasHamiltonDecomposition_of_spec
    (hT' n hn hnV G hG2 (isRobustExpander_to_spec hRE) r hr hαr hreg)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Main
