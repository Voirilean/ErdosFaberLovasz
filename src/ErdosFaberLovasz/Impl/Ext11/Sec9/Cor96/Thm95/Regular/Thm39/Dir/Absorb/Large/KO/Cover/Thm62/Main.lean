import ErdosFaberLovasz.Specs.Thm39DirCoverAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Thm62.Tau.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.Thm62.HC.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.Thm62

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirCoverAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

theorem robust_outexpander_hamilton_cycle : RobustOutExpanderHamiltonCycleStatement := by
  intro α ν τ hα0 hα1 hν0 hντ hτ1 hτα
  obtain ⟨ν', τ', hν'0, hν'τ', h100τ', hlower⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Thm62.Tau.lower_tau
      α ν τ hα0 hα1 hν0 hντ hτ1 hτα
  obtain ⟨n0, hn0, hhc⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.Thm62.HC.theorem46_bridge
      α ν' τ' hα0 hα1 hν'0 hν'τ' h100τ'
  refine ⟨n0, hn0, ?_⟩
  intro n hn V _ _ hcard D hloop hexp hdeg
  have h3 : 3 ≤ n := le_trans hn0 hn
  have hexp' : IsRobustOutExpander ν' τ' D :=
    hlower n h3 hcard D hloop hexp hdeg
  exact hhc n hn hcard D hloop hexp' hdeg

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.Thm62
