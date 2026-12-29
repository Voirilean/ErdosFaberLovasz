import Mathlib
import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11Cases
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Steps1To3
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Steps4To7
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Steps8To10

/-!
# Section 11 (Case A2): Main Assembly

Composes the three `Chain` stages for Case A2 (`TypeA` + `IsFull`):
1. `Steps1To3.chain_steps1to3`: Colour partition, Claim 1, and Type A2 reservoir construction
   (Proposition 10.3 + Lemma 10.4).
2. `Steps4To7.chain_steps4to7`: Difficult huge edge extension (Lemma 7.13), medium/huge absorption
   (Lemma 7.12), regularisation and main small-edge colouring (Lemma 10.6 + Lemma 8.2), and
   buffer covering (Lemma 8.3).
3. `Steps8To10.chain_steps8to10`: Residual lower-regularity, degree-deficit and max-degree bounds,
   Corollary 9.6 colouring, and gluing into `HasProperEdgeColoring H n`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Main

open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Sec11Cases
open ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Steps1To3
open ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Steps4To7
open ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Steps8To10

private lemma chain_mp {P Q : EFLParams → ℕ → Prop}
    (hP : Chain P) (hPQ : Chain (fun p n => P p n → Q p n)) :
    Chain Q := by
  intro ε2 hε2 hε2_1
  obtain ⟨ρ2_1, hρ2_1, hρ2_1_le, hP⟩ := hP ε2 hε2 hε2_1
  obtain ⟨ρ2_2, hρ2_2, hρ2_2_le, hPQ⟩ := hPQ ε2 hε2 hε2_1
  refine ⟨min ρ2_1 ρ2_2, lt_min hρ2_1 hρ2_2, le_trans (min_le_left _ _) hρ2_1_le, fun ρ2 hρ2 hρ2_le => ?_⟩
  obtain ⟨γ2_1, hγ2_1, hγ2_1_le, hP⟩ := hP ρ2 hρ2 (le_trans hρ2_le (min_le_left _ _))
  obtain ⟨γ2_2, hγ2_2, hγ2_2_le, hPQ⟩ := hPQ ρ2 hρ2 (le_trans hρ2_le (min_le_right _ _))
  refine ⟨min γ2_1 γ2_2, lt_min hγ2_1 hγ2_2, le_trans (min_le_left _ _) hγ2_1_le, fun γ2 hγ2 hγ2_le => ?_⟩
  obtain ⟨δ_1, hδ_1, hδ_1_le, hP⟩ := hP γ2 hγ2 (le_trans hγ2_le (min_le_left _ _))
  obtain ⟨δ_2, hδ_2, hδ_2_le, hPQ⟩ := hPQ γ2 hγ2 (le_trans hγ2_le (min_le_right _ _))
  refine ⟨min δ_1 δ_2, lt_min hδ_1 hδ_2, le_trans (min_le_left _ _) hδ_1_le, fun δ hδ hδ_le => ?_⟩
  obtain ⟨σ_1, hσ_1, hσ_1_le, hP⟩ := hP δ hδ (le_trans hδ_le (min_le_left _ _))
  obtain ⟨σ_2, hσ_2, hσ_2_le, hPQ⟩ := hPQ δ hδ (le_trans hδ_le (min_le_right _ _))
  refine ⟨min σ_1 σ_2, lt_min hσ_1 hσ_2, le_trans (min_le_left _ _) hσ_1_le, fun σ hσ hσ_le => ?_⟩
  obtain ⟨ρ1_1, hρ1_1, hρ1_1_le, hP⟩ := hP σ hσ (le_trans hσ_le (min_le_left _ _))
  obtain ⟨ρ1_2, hρ1_2, hρ1_2_le, hPQ⟩ := hPQ σ hσ (le_trans hσ_le (min_le_right _ _))
  refine ⟨min ρ1_1 ρ1_2, lt_min hρ1_1 hρ1_2, le_trans (min_le_left _ _) hρ1_1_le, fun ρ1 hρ1 hρ1_le => ?_⟩
  obtain ⟨ε1_1, hε1_1, hε1_1_le, hP⟩ := hP ρ1 hρ1 (le_trans hρ1_le (min_le_left _ _))
  obtain ⟨ε1_2, hε1_2, hε1_2_le, hPQ⟩ := hPQ ρ1 hρ1 (le_trans hρ1_le (min_le_right _ _))
  refine ⟨min ε1_1 ε1_2, lt_min hε1_1 hε1_2, le_trans (min_le_left _ _) hε1_1_le, fun ε1 hε1 hε1_le => ?_⟩
  obtain ⟨γ1_1, hγ1_1, hγ1_1_le, hP⟩ := hP ε1 hε1 (le_trans hε1_le (min_le_left _ _))
  obtain ⟨γ1_2, hγ1_2, hγ1_2_le, hPQ⟩ := hPQ ε1 hε1 (le_trans hε1_le (min_le_right _ _))
  refine ⟨min γ1_1 γ1_2, lt_min hγ1_1 hγ1_2, le_trans (min_le_left _ _) hγ1_1_le, fun γ1 hγ1 hγ1_le => ?_⟩
  obtain ⟨κ_1, hκ_1, hκ_1_le, hP⟩ := hP γ1 hγ1 (le_trans hγ1_le (min_le_left _ _))
  obtain ⟨κ_2, hκ_2, hκ_2_le, hPQ⟩ := hPQ γ1 hγ1 (le_trans hγ1_le (min_le_right _ _))
  refine ⟨min κ_1 κ_2, lt_min hκ_1 hκ_2, le_trans (min_le_left _ _) hκ_1_le, fun κ hκ hκ_le => ?_⟩
  obtain ⟨β_1, hβ_1, hβ_1_le, hP⟩ := hP κ hκ (le_trans hκ_le (min_le_left _ _))
  obtain ⟨β_2, hβ_2, hβ_2_le, hPQ⟩ := hPQ κ hκ (le_trans hκ_le (min_le_right _ _))
  refine ⟨min β_1 β_2, lt_min hβ_1 hβ_2, le_trans (min_le_left _ _) hβ_1_le, fun β hβ hβ_le => ?_⟩
  obtain ⟨r1_1, hr1_1, hP⟩ := hP β hβ (le_trans hβ_le (min_le_left _ _))
  obtain ⟨r1_2, hr1_2, hPQ⟩ := hPQ β hβ (le_trans hβ_le (min_le_right _ _))
  refine ⟨max r1_1 r1_2, le_trans hr1_1 (le_max_left _ _), fun r1 hr1 => ?_⟩
  obtain ⟨ξ_1, hξ_1, hξ_1_le, hP⟩ := hP r1 (le_trans (le_max_left _ _) hr1)
  obtain ⟨ξ_2, hξ_2, hξ_2_le, hPQ⟩ := hPQ r1 (le_trans (le_max_right _ _) hr1)
  refine ⟨min ξ_1 ξ_2, lt_min hξ_1 hξ_2, le_trans (min_le_left _ _) hξ_1_le, fun ξ hξ hξ_le => ?_⟩
  obtain ⟨r0_1, hr0_1, hP⟩ := hP ξ hξ (le_trans hξ_le (min_le_left _ _))
  obtain ⟨r0_2, hr0_2, hPQ⟩ := hPQ ξ hξ (le_trans hξ_le (min_le_right _ _))
  refine ⟨max r0_1 r0_2, le_trans hr0_1 (le_max_left _ _), fun r0 hr0 => ?_⟩
  obtain ⟨n0_1, hn0_1, hP⟩ := hP r0 (le_trans (le_max_left _ _) hr0)
  obtain ⟨n0_2, hn0_2, hPQ⟩ := hPQ r0 (le_trans (le_max_right _ _) hr0)
  refine ⟨max n0_1 n0_2, le_trans hn0_1 (le_max_left _ _), fun n hn => ?_⟩
  exact hPQ n (le_trans (le_max_right _ _) hn) (hP n (le_trans (le_max_left _ _) hn))

theorem sec11_a2
    (h7 : ErdosFaberLovasz.Specs.Ext11Framework.Sec7Bundle)
    (h8 : ErdosFaberLovasz.Specs.Ext11Framework.Sec8Bundle)
    (h9 : ErdosFaberLovasz.Specs.Ext11Framework.Sec9Bundle)
    (h10 : ErdosFaberLovasz.Specs.Ext11Framework.Sec10Bundle) :
    ErdosFaberLovasz.Specs.PaperFramework.Chain ErdosFaberLovasz.Specs.Sec11Cases.P11TypeA2 :=
  chain_mp (chain_mp (chain_steps1to3 h10) (chain_steps4to7 h7 h8 h10)) (chain_steps8to10 h9)

end ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Main
