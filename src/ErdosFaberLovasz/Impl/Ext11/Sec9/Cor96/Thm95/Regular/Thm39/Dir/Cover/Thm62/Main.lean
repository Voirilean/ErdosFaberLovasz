import ErdosFaberLovasz.Specs.Thm39DirCoverAux
import ErdosFaberLovasz.Specs.Thm39DirCoverThm62Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Thm62.Tau.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Thm62.HC.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Thm62

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirCoverAux

theorem robust_outexpander_hamilton_cycle : RobustOutExpanderHamiltonCycleStatement := by
  intro α ν τ hα0 hα1 hν0 hντ hτ1 hτα
  obtain ⟨ν', τ', hν'0, hν'τ', hτ'α, hlower⟩ :=
    Tau.lower_tau α ν τ hα0 hα1 hν0 hντ hτ1 hτα
  obtain ⟨n0, hn0, hHC⟩ :=
    HC.theorem46_bridge α ν' τ' hα0 hα1 hν'0 hν'τ' hτ'α
  refine ⟨n0, hn0, fun n hn V _ _ hcard D hloop hexp hdeg => ?_⟩
  have hexp' : IsRobustOutExpander ν' τ' D :=
    hlower n (le_trans hn0 hn) hcard D hloop hexp hdeg
  exact hHC n hn hcard D hloop hexp' hdeg

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Thm62
