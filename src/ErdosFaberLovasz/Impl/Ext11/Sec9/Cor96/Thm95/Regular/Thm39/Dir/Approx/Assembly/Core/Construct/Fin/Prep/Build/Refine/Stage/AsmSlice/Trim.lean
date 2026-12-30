import Mathlib
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.PairAux

/-!
# Trimming regular cluster pairs to uniform size with two-sided degree control

Given a `PrepPackedSetup` and a 1-factor index `t : Fin S.T`, we remove from each cluster
`S.cl0 j` the vertices failing any of the 10 degree bounds for `G_fac t, H0p, H0m, H1p, H1m`
along `S.σ t`, then trim to a uniform size `M_trim = 2 * q * trimHalfSize S.M_cl ε_req q`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.Trim

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.PairAux

variable {V : Type} [Fintype V] [DecidableEq V]

lemma trimmed_out_bound {ε_reg ε_req d : ℝ} {H : Finset (V × V)} {B' B : Finset V}
    {M_cl M_trim : ℕ}
    (hB' : B' ⊆ B) (hBcard : B.card = M_cl) (hB'card : B'.card = M_trim)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hε0 : 0 ≤ ε_req) (hεle : ε_reg ≤ ε_req)
    (hMtrim_ge : (1 - 21 * ε_req) * (M_cl : ℝ) ≤ (M_trim : ℝ))
    (hMtrim_99 : (99 / 100 : ℝ) * (M_cl : ℝ) ≤ (M_trim : ℝ))
    {a : V} (ha : |(pairArcCard H {a} B : ℝ) - d * (M_cl : ℝ)| ≤ 2 * ε_reg * (M_cl : ℝ)) :
    |(outCardInto H a B' : ℝ) - d * (M_trim : ℝ)| ≤ 25 * ε_req * (M_trim : ℝ) := by
  rw [outCardInto_eq_pairArcCard_singleton]
  have hle1 : (pairArcCard H {a} B' : ℝ) ≤ (pairArcCard H {a} B : ℝ) := by
    exact_mod_cast pairArcCard_mono_right H {a} hB'
  have hdiff_card : ((B \ B').card : ℝ) = (M_cl : ℝ) - (M_trim : ℝ) := by
    rw [Finset.card_sdiff hB', hBcard, hB'card, Nat.cast_sub (by
      rw [← hB'card, ← hBcard]; exact Finset.card_le_card hB')]
  have hge1 : (pairArcCard H {a} B : ℝ) - ((M_cl : ℝ) - (M_trim : ℝ)) ≤
      (pairArcCard H {a} B' : ℝ) := by
    have h := pairArcCard_singleton_right_diff H a hB'
    have hr : (pairArcCard H {a} B : ℝ) ≤ (pairArcCard H {a} B' : ℝ) + ((B \ B').card : ℝ) := by
      exact_mod_cast h
    linarith
  have habs := abs_sub_le_iff.mp ha
  have hMcl_le : (M_cl : ℝ) - (M_trim : ℝ) ≤ 21 * ε_req * (M_cl : ℝ) := by linarith
  have hMcl_nonneg : (0 : ℝ) ≤ (M_cl : ℝ) := by positivity
  have hMdiff_nonneg : (0 : ℝ) ≤ (M_cl : ℝ) - (M_trim : ℝ) := by
    have : M_trim ≤ M_cl := by rw [← hB'card, ← hBcard]; exact Finset.card_le_card hB'
    have : (M_trim : ℝ) ≤ (M_cl : ℝ) := by exact_mod_cast this
    linarith
  rw [abs_sub_le_iff]
  constructor <;> nlinarith

lemma trimmed_in_bound {ε_reg ε_req d : ℝ} {H : Finset (V × V)} {A' A : Finset V}
    {M_cl M_trim : ℕ}
    (hA' : A' ⊆ A) (hAcard : A.card = M_cl) (hA'card : A'.card = M_trim)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hε0 : 0 ≤ ε_req) (hεle : ε_reg ≤ ε_req)
    (hMtrim_ge : (1 - 21 * ε_req) * (M_cl : ℝ) ≤ (M_trim : ℝ))
    (hMtrim_99 : (99 / 100 : ℝ) * (M_cl : ℝ) ≤ (M_trim : ℝ))
    {b : V} (hb : |(pairArcCard H A {b} : ℝ) - d * (M_cl : ℝ)| ≤ 2 * ε_reg * (M_cl : ℝ)) :
    |(inCardInto H b A' : ℝ) - d * (M_trim : ℝ)| ≤ 25 * ε_req * (M_trim : ℝ) := by
  rw [inCardInto_eq_pairArcCard_singleton]
  have hle1 : (pairArcCard H A' {b} : ℝ) ≤ (pairArcCard H A {b} : ℝ) := by
    exact_mod_cast pairArcCard_mono_left H hA' {b}
  have hdiff_card : ((A \ A').card : ℝ) = (M_cl : ℝ) - (M_trim : ℝ) := by
    rw [Finset.card_sdiff hA', hAcard, hA'card, Nat.cast_sub (by
      rw [← hA'card, ← hAcard]; exact Finset.card_le_card hA')]
  have hge1 : (pairArcCard H A {b} : ℝ) - ((M_cl : ℝ) - (M_trim : ℝ)) ≤
      (pairArcCard H A' {b} : ℝ) := by
    have h := pairArcCard_singleton_left_diff H hA' b
    have hr : (pairArcCard H A {b} : ℝ) ≤ (pairArcCard H A' {b} : ℝ) + ((A \ A').card : ℝ) := by
      exact_mod_cast h
    linarith
  have habs := abs_sub_le_iff.mp hb
  have hMcl_le : (M_cl : ℝ) - (M_trim : ℝ) ≤ 21 * ε_req * (M_cl : ℝ) := by linarith
  have hMcl_nonneg : (0 : ℝ) ≤ (M_cl : ℝ) := by positivity
  have hMdiff_nonneg : (0 : ℝ) ≤ (M_cl : ℝ) - (M_trim : ℝ) := by
    have : M_trim ≤ M_cl := by rw [← hA'card, ← hAcard]; exact Finset.card_le_card hA'
    have : (M_trim : ℝ) ≤ (M_cl : ℝ) := by exact_mod_cast this
    linarith
  rw [abs_sub_le_iff]
  constructor <;> nlinarith

/-- Uniform trimmed size `h` (half-block size) for a given `M_cl`, `ε_req`, `q`. -/
noncomputable def trimHalfSize (M_cl : ℕ) (ε_req : ℝ) (q : ℕ) : ℕ :=
  (M_cl - Nat.ceil (20 * ε_req * (M_cl : ℝ))) / (2 * q)

lemma trimHalfSize_bounds {M_cl q : ℕ} {ε_req : ℝ}
    (hq : 1 ≤ q) (hε0 : 0 < ε_req) (hε_small : 21 * ε_req ≤ 1 / 100)
    (hM_large : (1 + 2 * (q : ℝ)) ≤ ε_req * (M_cl : ℝ)) :
    let M_trim := 2 * q * trimHalfSize M_cl ε_req q
    (1 - 21 * ε_req) * (M_cl : ℝ) ≤ (M_trim : ℝ) ∧
    (99 / 100 : ℝ) * (M_cl : ℝ) ≤ (M_trim : ℝ) ∧
    M_trim ≤ M_cl - Nat.ceil (20 * ε_req * (M_cl : ℝ)) := by
  intro M_trim
  have h2q : 0 < 2 * q := by omega
  have hle_rem : M_trim ≤ M_cl - Nat.ceil (20 * ε_req * (M_cl : ℝ)) :=
    Nat.mul_div_le _ _
  have hge_rem : M_cl - Nat.ceil (20 * ε_req * (M_cl : ℝ)) < M_trim + 2 * q := by
    have hmod := Nat.div_add_mod (M_cl - Nat.ceil (20 * ε_req * (M_cl : ℝ))) (2 * q)
    have hlt := Nat.mod_lt (M_cl - Nat.ceil (20 * ε_req * (M_cl : ℝ))) h2q
    dsimp only [M_trim, trimHalfSize]
    omega
  have hceil_lt : (Nat.ceil (20 * ε_req * (M_cl : ℝ)) : ℝ) < 20 * ε_req * (M_cl : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hceil_le_M : Nat.ceil (20 * ε_req * (M_cl : ℝ)) ≤ M_cl := by
    have hMpos : (0 : ℝ) < (M_cl : ℝ) := by nlinarith
    have hlt : (Nat.ceil (20 * ε_req * (M_cl : ℝ)) : ℝ) < (M_cl : ℝ) := by nlinarith
    exact_mod_cast le_of_lt hlt
  have h1 : (1 - 21 * ε_req) * (M_cl : ℝ) ≤ (M_trim : ℝ) := by
    have hge_r : ((M_cl - Nat.ceil (20 * ε_req * (M_cl : ℝ)) : ℕ) : ℝ) <
        (M_trim : ℝ) + 2 * (q : ℝ) := by exact_mod_cast hge_rem
    rw [Nat.cast_sub hceil_le_M] at hge_r
    linarith
  have h2 : (99 / 100 : ℝ) * (M_cl : ℝ) ≤ (M_trim : ℝ) := by
    have hMnn : (0 : ℝ) ≤ (M_cl : ℝ) := by positivity
    nlinarith
  exact ⟨h1, h2, hle_rem⟩

/-- Trim each cluster `S.cl0 j` to a subset of uniform size `2 * q * trimHalfSize S.M_cl ε_req q`
so that all five digraphs `(G_fac t, H0p, H0m, H1p, H1m)` satisfy the `25 * ε_req` two-sided
degree bounds along `S.σ t`. -/
theorem trim_clusters_for_factor {D : Finset (V × V)} {r L_req M_req q : ℕ}
    {P : S5Params} {ε_req : ℝ}
    (S : PrepPackedSetup V D r P L_req M_req ε_req) (t : Fin S.T)
    (hq : 1 ≤ q) (hε0 : 0 < ε_req) (hε_small : 21 * ε_req ≤ 1 / 100)
    (hM_large : (1 + 2 * (q : ℝ)) ≤ ε_req * (S.M_cl : ℝ))
    (hd : 0 ≤ P.β₁ ∧ P.β₁ ≤ 1 ∧ 0 ≤ resRho0 P ∧ resRho0 P ≤ 1 ∧ 0 ≤ resRho1 P ∧ resRho1 P ≤ 1) :
    let M_trim := 2 * q * trimHalfSize S.M_cl ε_req q
    ∃ P_trim : EqualPartition V S.k M_trim,
      (∀ j : Fin S.k, P_trim.cl j ⊆ S.cl0 j) ∧
      (∀ j : Fin S.k, ∀ a ∈ P_trim.cl j,
        |(outCardInto (S.G_fac t) a (P_trim.cl (S.σ t j)) : ℝ) - P.β₁ * (M_trim : ℝ)| ≤ 25 * ε_req * (M_trim : ℝ) ∧
        |(outCardInto S.H0p a (P_trim.cl (S.σ t j)) : ℝ) - resRho0 P * (M_trim : ℝ)| ≤ 25 * ε_req * (M_trim : ℝ) ∧
        |(outCardInto S.H0m a (P_trim.cl (S.σ t j)) : ℝ) - resRho0 P * (M_trim : ℝ)| ≤ 25 * ε_req * (M_trim : ℝ) ∧
        |(outCardInto S.H1p a (P_trim.cl (S.σ t j)) : ℝ) - resRho1 P * (M_trim : ℝ)| ≤ 25 * ε_req * (M_trim : ℝ) ∧
        |(outCardInto S.H1m a (P_trim.cl (S.σ t j)) : ℝ) - resRho1 P * (M_trim : ℝ)| ≤ 25 * ε_req * (M_trim : ℝ)) ∧
      (∀ j : Fin S.k, ∀ b ∈ P_trim.cl (S.σ t j),
        |(inCardInto (S.G_fac t) b (P_trim.cl j) : ℝ) - P.β₁ * (M_trim : ℝ)| ≤ 25 * ε_req * (M_trim : ℝ) ∧
        |(inCardInto S.H0p b (P_trim.cl j) : ℝ) - resRho0 P * (M_trim : ℝ)| ≤ 25 * ε_req * (M_trim : ℝ) ∧
        |(inCardInto S.H0m b (P_trim.cl j) : ℝ) - resRho0 P * (M_trim : ℝ)| ≤ 25 * ε_req * (M_trim : ℝ) ∧
        |(inCardInto S.H1p b (P_trim.cl j) : ℝ) - resRho1 P * (M_trim : ℝ)| ≤ 25 * ε_req * (M_trim : ℝ) ∧
        |(inCardInto S.H1m b (P_trim.cl j) : ℝ) - resRho1 P * (M_trim : ℝ)| ≤ 25 * ε_req * (M_trim : ℝ)) := by
  classical
  intro M_trim
  have htb := trimHalfSize_bounds hq hε0 hε_small hM_large
  have hε1 : S.ε_reg ≤ 1 := by linarith [S.hε_le]
  let badOut (H : Finset (V × V)) (d : ℝ) (j : Fin S.k) : Finset V :=
    (S.cl0 j).filter (fun a => 2 * S.ε_reg * (S.M_cl : ℝ) <
      |(pairArcCard H {a} (S.cl0 (S.σ t j)) : ℝ) - d * (S.M_cl : ℝ)|)
  let badIn (H : Finset (V × V)) (d : ℝ) (j : Fin S.k) : Finset V :=
    (S.cl0 j).filter (fun b => 2 * S.ε_reg * (S.M_cl : ℝ) <
      |(pairArcCard H (S.cl0 ((S.σ t).symm j)) {b} : ℝ) - d * (S.M_cl : ℝ)|)
  let bad (j : Fin S.k) : Finset V :=
    badOut (S.G_fac t) P.β₁ j ∪ badOut S.H0p (resRho0 P) j ∪ badOut S.H0m (resRho0 P) j ∪
    badOut S.H1p (resRho1 P) j ∪ badOut S.H1m (resRho1 P) j ∪
    badIn (S.G_fac t) P.β₁ j ∪ badIn S.H0p (resRho0 P) j ∪ badIn S.H0m (resRho0 P) j ∪
    badIn S.H1p (resRho1 P) j ∪ badIn S.H1m (resRho1 P) j
  have hgood_exists : ∀ j : Fin S.k, ∃ A : Finset V, A ⊆ S.cl0 j \ bad j ∧ A.card = M_trim := by
    intro j
    apply Finset.exists_subset_card_eq
    have hbad_sub : bad j ⊆ S.cl0 j := by
      intro x hx
      simp only [bad, badOut, badIn, Finset.mem_union, Finset.mem_filter] at hx
      rcases hx with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> exact h.1
    rw [Finset.card_sdiff hbad_sub, S.hcl0_card j]
    have hMpos : 0 < (S.cl0 j).card := by rw [S.hcl0_card]; exact S.hM_pos
    have hOut_lt : ∀ H d, IsEpsDRegular S.ε_reg d H (S.cl0 j) (S.cl0 (S.σ t j)) →
        ((badOut H d j).card : ℝ) < 2 * ε_req * (S.M_cl : ℝ) := by
      intro H d hreg
      have h := card_bad_out_lt hreg S.hε_pos hε1 hMpos (by rw [S.hcl0_card]; exact S.hM_pos)
      rw [S.hcl0_card, S.hcl0_card] at h
      have hMnn : (0 : ℝ) ≤ (S.M_cl : ℝ) := by positivity
      nlinarith [S.hε_le]
    have hIn_lt : ∀ H d, IsEpsDRegular S.ε_reg d H (S.cl0 ((S.σ t).symm j)) (S.cl0 j) →
        ((badIn H d j).card : ℝ) < 2 * ε_req * (S.M_cl : ℝ) := by
      intro H d hreg
      have h := card_bad_in_lt hreg S.hε_pos hε1 (by rw [S.hcl0_card]; exact S.hM_pos) hMpos
      rw [S.hcl0_card, S.hcl0_card] at h
      have hMnn : (0 : ℝ) ≤ (S.M_cl : ℝ) := by positivity
      nlinarith [S.hε_le]
    have hσj := S.hσ_R t j
    have hσsymm : ((S.σ t).symm j, j) ∈ S.R_red := by simpa using S.hσ_R t ((S.σ t).symm j)
    have hG_in : IsEpsDRegular S.ε_reg P.β₁ (S.G_fac t) (S.cl0 ((S.σ t).symm j)) (S.cl0 j) := by
      simpa using S.hGfac_reg t ((S.σ t).symm j)
    have hbad_card : ((bad j).card : ℝ) < 20 * ε_req * (S.M_cl : ℝ) := by
      have h1 := hOut_lt _ _ (S.hGfac_reg t j)
      have h2 := hOut_lt _ _ (S.hH0p_reg _ _ hσj)
      have h3 := hOut_lt _ _ (S.hH0m_reg _ _ hσj)
      have h4 := hOut_lt _ _ (S.hH1p_reg _ _ hσj)
      have h5 := hOut_lt _ _ (S.hH1m_reg _ _ hσj)
      have h6 := hIn_lt _ _ hG_in
      have h7 := hIn_lt _ _ (S.hH0p_reg _ _ hσsymm)
      have h8 := hIn_lt _ _ (S.hH0m_reg _ _ hσsymm)
      have h9 := hIn_lt _ _ (S.hH1p_reg _ _ hσsymm)
      have h10 := hIn_lt _ _ (S.hH1m_reg _ _ hσsymm)
      have hcu : (bad j).card ≤
          (badOut (S.G_fac t) P.β₁ j).card + (badOut S.H0p (resRho0 P) j).card +
          (badOut S.H0m (resRho0 P) j).card + (badOut S.H1p (resRho1 P) j).card +
          (badOut S.H1m (resRho1 P) j).card + (badIn (S.G_fac t) P.β₁ j).card +
          (badIn S.H0p (resRho0 P) j).card + (badIn S.H0m (resRho0 P) j).card +
          (badIn S.H1p (resRho1 P) j).card + (badIn S.H1m (resRho1 P) j).card := by
        dsimp only [bad]
        repeat (first | refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right ?_ _) | exact le_rfl)
      have hcu_r : ((bad j).card : ℝ) ≤
          ((badOut (S.G_fac t) P.β₁ j).card : ℝ) + ((badOut S.H0p (resRho0 P) j).card : ℝ) +
          ((badOut S.H0m (resRho0 P) j).card : ℝ) + ((badOut S.H1p (resRho1 P) j).card : ℝ) +
          ((badOut S.H1m (resRho1 P) j).card : ℝ) + ((badIn (S.G_fac t) P.β₁ j).card : ℝ) +
          ((badIn S.H0p (resRho0 P) j).card : ℝ) + ((badIn S.H0m (resRho0 P) j).card : ℝ) +
          ((badIn S.H1p (resRho1 P) j).card : ℝ) + ((badIn S.H1m (resRho1 P) j).card : ℝ) := by
        exact_mod_cast hcu
      linarith
    have hbad_le_ceil : (bad j).card ≤ Nat.ceil (20 * ε_req * (S.M_cl : ℝ)) := by
      exact_mod_cast (le_of_lt hbad_card).trans (Nat.le_ceil _)
    omega
  choose A hAsub hAcard using hgood_exists
  have hAsub0 : ∀ j, A j ⊆ S.cl0 j := fun j => (hAsub j).trans Finset.sdiff_subset
  let col : V → Option (Fin S.k) := fun v =>
    if h : ∃ j : Fin S.k, v ∈ A j then some (Classical.choose h) else none
  have hcl_eq : ∀ j : Fin S.k, Finset.univ.filter (fun v => col v = some j) = A j := by
    intro j
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, col]
    constructor
    · intro hv
      by_cases hex : ∃ j', v ∈ A j'
      · rw [dif_pos hex] at hv
        have heq : Classical.choose hex = j := Option.some.inj hv
        rw [← heq]; exact Classical.choose_spec hex
      · rw [dif_neg hex] at hv; cases hv
    · intro hv
      have hex : ∃ j', v ∈ A j' := ⟨j, hv⟩
      rw [dif_pos hex]
      congr 1
      by_contra hne
      exact Finset.disjoint_left.mp (S.hcl0_disj _ _ hne)
        (hAsub0 _ (Classical.choose_spec hex)) (hAsub0 _ hv)
  let P_trim : EqualPartition V S.k M_trim :=
    { color := col, hcard := fun j => by rw [hcl_eq j, hAcard j] }
  have hPtrim_cl : ∀ j : Fin S.k, P_trim.cl j = A j := fun j => hcl_eq j
  refine ⟨P_trim, fun j => by rw [hPtrim_cl j]; exact hAsub0 j, ?_, ?_⟩
  · intro j a ha
    have ha' : a ∈ A j := by rwa [hPtrim_cl j] at ha
    have hanotbad : a ∉ bad j := (Finset.mem_sdiff.mp (hAsub j ha')).2
    have hcl_j' : P_trim.cl (S.σ t j) ⊆ S.cl0 (S.σ t j) := by
      rw [hPtrim_cl]; exact hAsub0 (S.σ t j)
    have hcard_j' : (P_trim.cl (S.σ t j)).card = M_trim := P_trim.hcard _
    have hnot : ∀ (H : Finset (V × V)) (d : ℝ), a ∉ badOut H d j →
        |(pairArcCard H {a} (S.cl0 (S.σ t j)) : ℝ) - d * (S.M_cl : ℝ)| ≤ 2 * S.ε_reg * (S.M_cl : ℝ) := by
      intro H d hnb
      simp only [badOut, Finset.mem_filter, not_and, not_lt] at hnb
      exact hnb (hAsub0 j ha')
    simp only [bad, Finset.mem_union, not_or] at hanotbad
    exact ⟨trimmed_out_bound hcl_j' (S.hcl0_card _) hcard_j' hd.1 hd.2.1 (le_of_lt hε0) S.hε_le htb.1 htb.2.1
        (hnot _ _ hanotbad.1.1.1.1.1.1.1.1.1),
      trimmed_out_bound hcl_j' (S.hcl0_card _) hcard_j' hd.2.2.1 hd.2.2.2.1 (le_of_lt hε0) S.hε_le htb.1 htb.2.1
        (hnot _ _ hanotbad.1.1.1.1.1.1.1.1.2),
      trimmed_out_bound hcl_j' (S.hcl0_card _) hcard_j' hd.2.2.1 hd.2.2.2.1 (le_of_lt hε0) S.hε_le htb.1 htb.2.1
        (hnot _ _ hanotbad.1.1.1.1.1.1.1.2),
      trimmed_out_bound hcl_j' (S.hcl0_card _) hcard_j' hd.2.2.2.2.1 hd.2.2.2.2.2 (le_of_lt hε0) S.hε_le htb.1 htb.2.1
        (hnot _ _ hanotbad.1.1.1.1.1.1.2),
      trimmed_out_bound hcl_j' (S.hcl0_card _) hcard_j' hd.2.2.2.2.1 hd.2.2.2.2.2 (le_of_lt hε0) S.hε_le htb.1 htb.2.1
        (hnot _ _ hanotbad.1.1.1.1.1.2)⟩
  · intro j b hb
    have hb' : b ∈ A (S.σ t j) := by rwa [hPtrim_cl] at hb
    have hbnotbad : b ∉ bad (S.σ t j) := (Finset.mem_sdiff.mp (hAsub (S.σ t j) hb')).2
    have hcl_j : P_trim.cl j ⊆ S.cl0 j := by rw [hPtrim_cl]; exact hAsub0 j
    have hcard_j : (P_trim.cl j).card = M_trim := P_trim.hcard _
    have hnot : ∀ (H : Finset (V × V)) (d : ℝ), b ∉ badIn H d (S.σ t j) →
        |(pairArcCard H (S.cl0 j) {b} : ℝ) - d * (S.M_cl : ℝ)| ≤ 2 * S.ε_reg * (S.M_cl : ℝ) := by
      intro H d hnb
      simp only [badIn, Finset.mem_filter, not_and, not_lt, Equiv.symm_apply_apply] at hnb
      exact hnb (hAsub0 (S.σ t j) hb')
    simp only [bad, Finset.mem_union, not_or] at hbnotbad
    exact ⟨trimmed_in_bound hcl_j (S.hcl0_card _) hcard_j hd.1 hd.2.1 (le_of_lt hε0) S.hε_le htb.1 htb.2.1
        (hnot _ _ hbnotbad.1.1.1.1.2),
      trimmed_in_bound hcl_j (S.hcl0_card _) hcard_j hd.2.2.1 hd.2.2.2.1 (le_of_lt hε0) S.hε_le htb.1 htb.2.1
        (hnot _ _ hbnotbad.1.1.1.2),
      trimmed_in_bound hcl_j (S.hcl0_card _) hcard_j hd.2.2.1 hd.2.2.2.1 (le_of_lt hε0) S.hε_le htb.1 htb.2.1
        (hnot _ _ hbnotbad.1.1.2),
      trimmed_in_bound hcl_j (S.hcl0_card _) hcard_j hd.2.2.2.2.1 hd.2.2.2.2.2 (le_of_lt hε0) S.hε_le htb.1 htb.2.1
        (hnot _ _ hbnotbad.1.2),
      trimmed_in_bound hcl_j (S.hcl0_card _) hcard_j hd.2.2.2.2.1 hd.2.2.2.2.2 (le_of_lt hε0) S.hε_le htb.1 htb.2.1
        (hnot _ _ hbnotbad.2)⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.Trim
