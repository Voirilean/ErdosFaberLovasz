import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39MergeT46Aux
import ErdosFaberLovasz.Impl.Thm39MergeT46.L33.Main
import ErdosFaberLovasz.Impl.Thm39MergeT46.L35.Main
import ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Main
import ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.Main

namespace ErdosFaberLovasz.Impl.Thm39MergeT46.Main

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39MergeT46Aux

theorem theorem46 : Theorem46Statement := by
  intro α ν τ hα_pos hα_lt hν_pos hν_le h100τ
  set d : ℝ := min (α / 100) (ν / 20)
  have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
  have hd_le_α : d ≤ α / 100 := min_le_left _ _
  have hd_le_ν20 : d ≤ ν / 20 := min_le_right _ _
  have hd_lt1 : d < 1 := by linarith
  have hd_le1 : d ≤ 1 := le_of_lt hd_lt1
  have h20d : 20 * d ≤ ν := by linarith
  have hd_le_ν : d ≤ ν := by linarith
  have h12τ : 12 * τ ≤ 1 := by linarith
  set ε_out : ℝ := d ^ 10 / 10 ^ 6
  have hε_out_pos : 0 < ε_out := by positivity
  have hε_out_lt1 : ε_out < 1 := by
    have hd10 : d ^ 10 < 1 := pow_lt_one₀ (le_of_lt hd_pos) hd_lt1 (by norm_num)
    dsimp only [ε_out]
    linarith
  have hε_out_bound : 10 ^ 6 * ε_out ≤ d ^ 10 := by
    dsimp only [ε_out]
    linarith
  set ε : ℝ := min (ν ^ 2 / 200) (min (d / 100) (ν ^ 2 * ε_out ^ 2 / 10 ^ 6))
  have hε_pos : 0 < ε := by
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε_le_ν2 : ε ≤ ν ^ 2 / 200 := min_le_left _ _
  have hε_le_d100 : ε ≤ d / 100 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le_out : ε ≤ ν ^ 2 * ε_out ^ 2 / 10 ^ 6 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have h200ε : 200 * ε ≤ ν ^ 2 := by linarith
  have h100ε : 100 * ε ≤ d := by linarith
  have h1e6ε : 10 ^ 6 * ε ≤ ν ^ 2 * ε_out ^ 2 := by linarith
  have hε_lt1 : ε < 1 := by linarith
  obtain ⟨m0, hm0_ge, hmerge⟩ :=
    ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.Main.superreg_merge
      ε_out d hε_out_pos hε_out_lt1 hd_pos hd_lt1 hε_out_bound
  obtain ⟨M0, hM0_ge, h35_M⟩ :=
    ErdosFaberLovasz.Impl.Thm39MergeT46.L35.Main.lemma35
      ε d d ν τ hε_pos hε_lt1 hd_pos le_rfl hd_le_ν hν_le h12τ h20d h200ε h100ε
  obtain ⟨n0_35, hn0_35_ge, h35⟩ := h35_M M0 le_rfl
  obtain ⟨M, n0_33, hn0_33_ge, hM_ge, h33⟩ :=
    ErdosFaberLovasz.Impl.Thm39MergeT46.L33.Main.lemma33 ε hε_pos hε_lt1 M0 hM0_ge
  obtain ⟨n0_fac, hn0_fac_ge, hfac⟩ :=
    ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Main.connected_factor
      α ν τ d ε ε_out hα_pos hα_lt hν_pos hν_le h100τ
      hd_pos hd_le_α h20d hε_pos hε_lt1 h200ε h100ε
      hε_out_pos hε_out_lt1 h1e6ε M0 M m0 hM0_ge hM_ge hm0_ge
  refine ⟨max n0_33 (max n0_35 n0_fac), le_trans hn0_33_ge (le_max_left _ _), ?_⟩
  intro n hn V _ _ hcard G hloop hexp hdeg
  have hn33 : n0_33 ≤ n := le_trans (le_max_left _ _) hn
  have hn35 : n0_35 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnfac : n0_fac ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hcard3 : 3 ≤ Fintype.card V := by omega
  obtain ⟨L, m, P, G', hL_ge, hL_le, hexc, hG'_sub, hdeg', hno_int, hreg⟩ :=
    h33 n hn33 hcard G d (le_of_lt hd_pos) hd_le1
  have hR_exp : IsRobustOutExpander (ν / 4) (3 * τ) (reducedHighGraph ε d P G') :=
    h35 n hn35 hcard L m P G' G hL_ge hexc hG'_sub hdeg' hno_int hreg hexp
  obtain ⟨F, A, B, d_pair, hF_sub, hF_one, hA_disj, hB_disj, hAB_disj, hAB_card,
      hd_pair, hsuper, hpm, hconn⟩ :=
    hfac n hnfac hcard G G' L m P hloop hdeg hL_ge hL_le hexc hG'_sub hdeg' hno_int hreg hR_exp
  exact hmerge hcard3 G G' F hloop hG'_sub hF_sub hF_one L A B d_pair
    hA_disj hB_disj hAB_disj hAB_card hd_pair hsuper hpm hconn

end ErdosFaberLovasz.Impl.Thm39MergeT46.Main
