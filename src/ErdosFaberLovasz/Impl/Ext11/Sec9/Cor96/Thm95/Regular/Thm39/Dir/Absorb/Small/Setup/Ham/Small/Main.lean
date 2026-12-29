import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupHamAux
import ErdosFaberLovasz.Specs.Thm39MergeT46Aux
import ErdosFaberLovasz.Impl.Thm39MergeT46.L33.Main
import ErdosFaberLovasz.Impl.Thm39MergeT46.L35.Main
import ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Ham.Small.Fac.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Ham.Small

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39MergeT46Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallSetupHamAux

/-- The assembly of Osthus–Staden Theorem 4.6 (Kühn–Osthus–Treglown Theorem 16 in the
regime `100 τ ≤ α`) from the connected-1-factor extraction statement together with the
already proven diregularity lemma, reduced-digraph expansion lemma and superregular
merging lemma. -/
theorem thm46_of_fac (hfac : ConnectedFactorStatement) : Theorem46Statement := by
  intro α ν τ hα0 hα1 hν0 hντ hτα
  have h12τ : 12 * τ ≤ 1 := by linarith
  -- density threshold and degree loss
  set d : ℝ := min (α / 100) (ν / 20) with hd_def
  have hd0 : 0 < d := lt_min (by linarith) (by linarith)
  have hdα : d ≤ α / 100 := min_le_left _ _
  have hdν20 : d ≤ ν / 20 := min_le_right _ _
  have hdν : 20 * d ≤ ν := by linarith
  have hdleν : d ≤ ν := by linarith
  have hd1 : d < 1 := by linarith
  -- superregularity error for the merging step
  set εout : ℝ := d ^ 10 / 10 ^ 6 with hεout_def
  have hεout0 : 0 < εout := by rw [hεout_def]; positivity
  have hεout1 : εout < 1 := by
    rw [hεout_def, div_lt_one (by norm_num : (0:ℝ) < 10 ^ 6)]
    have h1 : d ^ 10 ≤ 1 := pow_le_one₀ (le_of_lt hd0) (le_of_lt hd1)
    linarith
  have hεout_le : 10 ^ 6 * εout ≤ d ^ 10 := by
    rw [hεout_def]
    field_simp
  -- regularity error
  set ε : ℝ := min (min (ν ^ 2 / 400) (d / 200)) (min (ν ^ 2 * εout ^ 2 / 10 ^ 6) (1 / 2))
    with hε_def
  have hε0 : 0 < ε := by
    rw [hε_def]
    exact lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (by norm_num))
  have hε1 : ε < 1 := by
    rw [hε_def]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε_le_ν2 : ε ≤ ν ^ 2 / 400 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le_d : ε ≤ d / 200 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_le_prod : ε ≤ ν ^ 2 * εout ^ 2 / 10 ^ 6 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have h200 : 200 * ε ≤ ν ^ 2 := by linarith
  have h100 : 100 * ε ≤ d := by linarith
  have h10e : 10 ^ 6 * ε ≤ ν ^ 2 * εout ^ 2 := by linarith
  -- the merging lemma supplies the cluster size threshold
  obtain ⟨m0SM, hm0SM, hSM⟩ :=
    ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.Main.superreg_merge εout d
      hεout0 hεout1 hd0 hd1 hεout_le
  -- Lemma 3.5 supplies the number-of-clusters threshold
  obtain ⟨M0_35, hM0_35, h35⟩ :=
    ErdosFaberLovasz.Impl.Thm39MergeT46.L35.Main.lemma35 ε d d ν τ
      hε0 hε1 hd0 le_rfl hdleν hντ h12τ hdν h200 h100
  set M' : ℕ := max 1 M0_35 with hM'_def
  have hM'1 : 1 ≤ M' := le_max_left _ _
  have hM'0 : M0_35 ≤ M' := le_max_right _ _
  obtain ⟨n0_35, hn0_35, h35n⟩ := h35 M' hM'0
  -- Lemma 3.3 (degree form of the diregularity lemma)
  obtain ⟨M33, n0_33, hn0_33, hM'33, h33n⟩ :=
    ErdosFaberLovasz.Impl.Thm39MergeT46.L33.Main.lemma33 ε hε0 hε1 M' hM'1
  -- the connected 1-factor extraction
  obtain ⟨n0_FAC, hn0_FAC, hFACn⟩ :=
    hfac α ν τ d ε εout hα0 hα1 hν0 hντ hτα hd0 hdα hdν hε0 hε1 h200 h100
      hεout0 hεout1 h10e M' M33 m0SM hM'1 hM'33 hm0SM
  refine ⟨max n0_33 (max n0_35 n0_FAC), le_trans hn0_33 (le_max_left _ _), ?_⟩
  intro n hn V _ _ hcard G hloop hexp hdeg
  have hn33 : n0_33 ≤ n := le_trans (le_max_left _ _) hn
  have hn35 : n0_35 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnFAC : n0_FAC ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨L, m, P, G', hM'L, hLM, hexc, hG'sub, hdeg', hnoIntra, hreg⟩ :=
    h33n n hn33 hcard G d (le_of_lt hd0) (le_of_lt hd1)
  have hexp' : IsRobustOutExpander (ν / 4) (3 * τ) (reducedHighGraph ε d P G') :=
    h35n n hn35 hcard L m P G' G hM'L hexc hG'sub hdeg' hnoIntra hreg hexp
  obtain ⟨F, A, B, d_pair, hFG, hF1, hAd, hBd, hAB, hcardAB, hdp, hsup, hpm, hconn⟩ :=
    hFACn n hnFAC hcard G G' L m P hloop hdeg hM'L hLM hexc hG'sub hdeg' hnoIntra hreg hexp'
  have h3V : 3 ≤ Fintype.card V := by
    rw [hcard]
    exact le_trans hn0_FAC hnFAC
  obtain ⟨C, hC⟩ := hSM h3V G G' F hloop hG'sub hFG hF1 L A B d_pair
    hAd hBd hAB hcardAB hdp hsup hpm hconn
  exact ⟨C, hC⟩

/-- The elementary bridge: the `100 τ ≤ α` form of the Kühn–Osthus–Treglown Hamilton cycle
theorem implies the small-`τ` regime form with the permutation (rotation) formulation. -/
theorem small_tau_ham_of_thm46 (h46 : Theorem46Statement) : SmallTauHamStatement := by
  intro α hα0 hα1
  refine ⟨min (α / 100) (1 / 4), lt_min (by linarith) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro τ hτ0 hτle ν hν0 hντ
  have h100 : 100 * τ ≤ α := by
    have h := le_trans hτle (min_le_left (α / 100) (1 / 4 : ℝ))
    linarith
  obtain ⟨n0, hn0, h46n⟩ := h46 α ν τ hα0 hα1 hν0 hντ h100
  refine ⟨max 7 n0, le_max_left _ _, ?_⟩
  intro L hL R hloop hexp hdeg
  have hn0L : n0 ≤ L := le_trans (le_max_right _ _) hL
  obtain ⟨C, hn3, hCsub, f, hCeq⟩ :=
    h46n L hn0L (Fintype.card_fin L) R hloop hexp hdeg
  have hcf : Fintype.card (Fin L) = L := Fintype.card_fin L
  let e : Fin L ≃ Fin (Fintype.card (Fin L)) :=
    { toFun := fun j => ⟨j.1, by have hj := j.2; omega⟩
      invFun := fun j => ⟨j.1, by have hj := j.2; omega⟩
      left_inv := fun j => Fin.ext rfl
      right_inv := fun j => Fin.ext rfl }
  refine ⟨e.trans f, ?_⟩
  intro i
  have hval : e (cycSucc (by omega : 0 < L) i) =
      ⟨((e i).1 + 1) % Fintype.card (Fin L), Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    show (i.1 + 1) % L = (i.1 + 1) % Fintype.card (Fin L)
    rw [Fintype.card_fin]
  have hmem : dirCycleEdge (by omega : 0 < Fintype.card (Fin L)) f (e i) ∈ R := by
    have h1 : dirCycleEdge (by omega : 0 < Fintype.card (Fin L)) f (e i) ∈
        Finset.univ.image (dirCycleEdge (by omega : 0 < Fintype.card (Fin L)) f) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [← hCeq] at h1
    exact hCsub h1
  have hmem' : (f (e i), f (e (cycSucc (by omega : 0 < L) i))) ∈ R := by
    have h2 : dirCycleEdge (by omega : 0 < Fintype.card (Fin L)) f (e i) =
        (f (e i), f (e (cycSucc (by omega : 0 < L) i))) := by
      unfold dirCycleEdge
      rw [hval]
    rwa [h2] at hmem
  exact hmem'

/-- The small-`τ` regime Hamilton cycle theorem (Kühn–Osthus–Treglown Theorem 16 /
Kühn–Osthus Theorem 6.2 / Osthus–Staden Theorem 4.6), obtained from the connected
1-factor extraction statement `ConnectedFactorStatement`. -/
theorem small_tau_ham : SmallTauHamStatement :=
  small_tau_ham_of_thm46
    (thm46_of_fac ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Ham.Small.Fac.Main.connected_factor)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.Setup.Ham.Small
