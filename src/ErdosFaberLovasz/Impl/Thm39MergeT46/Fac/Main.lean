import Mathlib
import ErdosFaberLovasz.Specs.Thm39MergeT46Aux
import ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Red.Main
import ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Trim.Main
import ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Hall.Main
import ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.RightShift
import ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.PotentialHelpers
import ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.PathAbsorb

/-!
# Connected 1-factor extraction (`ConnectedFactorStatement`)

Proves `ErdosFaberLovasz.Specs.Thm39MergeT46Aux.ConnectedFactorStatement` by combining:
1. `Fac.Red.Main.reduced_factor_and_shift`: extracts a 1-factor `σ` of the reduced digraph `R`.
2. `Fac.Trim.Main.superreg_trim`: trims `P.cl i` to equal-size `(10ε, d_pair i)`-superregular
   pairs `(V' i, V' (σ i))`.
3. `Fac.PathAbsorb.State.build_path_absorb_and_balance`: constructs the loopless path-absorbing
   and balancing subdigraph `F_path ⊆ G` and balanced cluster subsets `A i ⊆ V' i`,
   `B i ⊆ V' (σ i)` using short right-shifted walks `(u, σ v) ∈ R` and exponential potentials.
4. `Fac.Hall.Main.regular_hall_matching`: extracts a perfect matching `M_i ⊆ G'` on each
   `(A i, B i)` and sets `F := F_path ∪ ⋃_i M_i`.
-/

namespace ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39MergeT46Aux
open ErdosFaberLovasz.Specs.Thm39MergeT46FacAux
open ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Red.Main
open ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Trim.Main
open ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Hall.Main
open ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.RightShift
open ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.PathAbsorb

private lemma dOut_union_disjoint {V : Type} [DecidableEq V]
    {E1 E2 : Finset (V × V)} (hdisj : Disjoint E1 E2) (v : V) :
    dOut (E1 ∪ E2) v = dOut E1 v + dOut E2 v := by
  unfold dOut
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj

private lemma dIn_union_disjoint {V : Type} [DecidableEq V]
    {E1 E2 : Finset (V × V)} (hdisj : Disjoint E1 E2) (v : V) :
    dIn (E1 ∪ E2) v = dIn E1 v + dIn E2 v := by
  unfold dIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj

private lemma dOut_biUnion_disjoint {V ι : Type} [DecidableEq V] [DecidableEq ι]
    (s : Finset ι) (f : ι → Finset (V × V))
    (hdisj : Set.PairwiseDisjoint (s : Set ι) f) (v : V) :
    dOut (s.biUnion f) v = ∑ i ∈ s, dOut (f i) v := by
  unfold dOut
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  intro i hi j hj hij
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj hi hj hij)

private lemma dIn_biUnion_disjoint {V ι : Type} [DecidableEq V] [DecidableEq ι]
    (s : Finset ι) (f : ι → Finset (V × V))
    (hdisj : Set.PairwiseDisjoint (s : Set ι) f) (v : V) :
    dIn (s.biUnion f) v = ∑ i ∈ s, dIn (f i) v := by
  unfold dIn
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  intro i hi j hj hij
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj hi hj hij)

private lemma dOut_matching_eq {V : Type} [DecidableEq V]
    {M : Finset (V × V)} {A B : Finset V}
    (hsub : ∀ p ∈ M, p.1 ∈ A ∧ p.2 ∈ B)
    (hpm : IsPerfectMatchingBetween M A B) (v : V) :
    dOut M v = if v ∈ A then 1 else 0 := by
  unfold dOut
  by_cases hv : v ∈ A
  · rw [if_pos hv]
    obtain ⟨b, ⟨hbB, hvbM⟩, huniq⟩ := hpm.1 v hv
    have hfilt : M.filter (fun p => p.1 = v) = {(v, b)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hM, rfl⟩
        exact ⟨rfl, huniq y ⟨(hsub (x, y) hM).2, hM⟩⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨hvbM, rfl⟩
    rw [hfilt, Finset.card_singleton]
  · rw [if_neg hv]
    apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro p hp h1
    exact hv (h1 ▸ (hsub p hp).1)

private lemma dIn_matching_eq {V : Type} [DecidableEq V]
    {M : Finset (V × V)} {A B : Finset V}
    (hsub : ∀ p ∈ M, p.1 ∈ A ∧ p.2 ∈ B)
    (hpm : IsPerfectMatchingBetween M A B) (v : V) :
    dIn M v = if v ∈ B then 1 else 0 := by
  unfold dIn
  by_cases hv : v ∈ B
  · rw [if_pos hv]
    obtain ⟨a, ⟨haA, havM⟩, huniq⟩ := hpm.2 v hv
    have hfilt : M.filter (fun p => p.2 = v) = {(a, v)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hM, rfl⟩
        exact ⟨huniq x ⟨(hsub (x, y) hM).1, hM⟩, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨havM, rfl⟩
    rw [hfilt, Finset.card_singleton]
  · rw [if_neg hv]
    apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro p hp h2
    exact hv (h2 ▸ (hsub p hp).2)

set_option maxHeartbeats 1200000 in
/-- Main theorem proving `ConnectedFactorStatement`. -/
theorem connected_factor : ConnectedFactorStatement := by
  intro α ν τ d ε ε_out
    hα0 hα1 hν0 hντ h100τ
    hd0 hdα h20d
    hε0 hε1 h200ε h100ε
    hεout0 hεout1 h1e6
    M' M m0 hM'1 hM'M hm0
  obtain ⟨m_trim, hm_trim3, htrim⟩ := superreg_trim ε d hε0 hε1 hd0 h100ε
  -- Compute cluster-size threshold `m_req` covering trimming, quotas, connectivity, and potentials
  let m_req : ℕ := max (max m_trim (4 * m0))
    (max (max (Nat.ceil (α / (25 * ε))) (Nat.ceil (ν ^ 2 / (1000 * ε))))
      (max (max (Nat.ceil (8 * (M : ℝ) * ((Nat.ceil (8 / ν) + 5 : ℕ) : ℝ) * ν ^ 2 / (1000 * ε)))
                (Nat.ceil (4 * ((Nat.ceil (8 / ν) + 5 : ℕ) : ℝ) * ν / ε)))
           (Nat.ceil (200 / d ^ 2))))
  refine ⟨max 3 (2 * M * m_req), le_max_left _ _, ?_⟩
  intro n hn0 V _ _ hn G G' L m P hGloopless hdegG hM'L hLM hexc hG'sub hdegG' hnoIntra hreg hRexp
  have hMpos : 1 ≤ M := le_trans hM'1 hM'M
  have hLpos : 1 ≤ L := le_trans hM'1 hM'L
  have hε_le_half : ε ≤ 1 / 2 := by linarith [h100ε, hdα, hα1]
  -- Derive `m_req ≤ m` from `2 * M * m_req ≤ n`
  have hm_ge_req : m_req ≤ m := by
    have hpart : n = P.exc.card + L * m := by rw [← hn]; exact partition_card_eq P
    have hpartR : (n : ℝ) = (P.exc.card : ℝ) + (L : ℝ) * (m : ℝ) := by exact_mod_cast hpart
    have h1 : (n : ℝ) / 2 ≤ (L : ℝ) * (m : ℝ) := by
      have h1ε : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
      have := mul_le_mul_of_nonneg_right h1ε (Nat.cast_nonneg n)
      linarith [hexc]
    have h2 : (L : ℝ) * (m : ℝ) ≤ (M : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hLM) (Nat.cast_nonneg m)
    have h3 : (2 * M * m_req : ℝ) ≤ (n : ℝ) := by
      have : 2 * M * m_req ≤ n := le_trans (le_max_right _ _) hn0
      exact_mod_cast this
    have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hMpos)
    have hleR : (m_req : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast hleR
  have hm_trim : m_trim ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm_ge_req
  have hm_pos : 0 < m := by omega
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  -- Step 1: Reduced digraph `R` properties and 1-factor `σ`
  let R := reducedHighGraph ε d P G'
  have hRloop : IsLooplessDigraph R := reduced_isLoopless ε d P G'
  have hRdeg : ∀ i : Fin L, (α / 2) * (L : ℝ) ≤ (dOut R i : ℝ) ∧
      (α / 2) * (L : ℝ) ≤ (dIn R i : ℝ) :=
    reduced_min_semidegree hα0 hd0 hdα hε0 h100ε hn hm_pos G G' P hdegG hexc hdegG' hnoIntra hreg
  have hL2 : 2 ≤ L := reduced_card_ge_two hα0 hLpos R hRloop (fun i => (hRdeg i).1)
  obtain ⟨σ, hσ_mem, _⟩ :=
    reduced_factor_and_shift α ν τ hα0 hα1 hν0 hντ h100τ L hL2 R hRloop hRexp hRdeg
  have hσ_ne : ∀ i : Fin L, σ i ≠ i := fun i heq => by
    have hm := hσ_mem i
    rw [heq] at hm
    exact hRloop (i, i) hm rfl
  have hσ_reg_dens : ∀ i : Fin L,
      IsEpsRegular ε G' (P.cl i) (P.cl (σ i)) ∧ d ≤ pairDensity G' (P.cl i) (P.cl (σ i)) := by
    intro i
    have hm := hσ_mem i
    simp only [R, reducedHighGraph, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact ⟨hm.2.1, hm.2.2⟩
  -- Step 2: Superregular trimming along `σ`
  obtain ⟨m', V', d_pair, hm'_lo, hm'_hi, hV'_sub, hV'_card, hd_bounds, hSR⟩ :=
    htrim G' L m P σ hm_trim hσ_ne hσ_reg_dens
  have hm'_ge_half_m : (m : ℝ) / 2 ≤ (m' : ℝ) := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - 5 * ε := by linarith [h100ε, hdα, hα1]
    have := mul_le_mul_of_nonneg_right h1 (le_of_lt hmR_pos)
    linarith
  -- Verify all numeric thresholds for `Ctx`
  have hm'_m0 : 2 * m0 ≤ m' := by
    have h1 : 4 * m0 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm_ge_req
    have h1R : (4 * m0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    have h2R : (2 * m0 : ℝ) ≤ (m' : ℝ) := by linarith
    exact_mod_cast h2R
  have hm'_exc : 1 ≤ (50 * ε / α) * (m' : ℝ) := by
    have h1 : Nat.ceil (α / (25 * ε)) ≤ m :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hm_ge_req
    have h2 : α / (25 * ε) ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h3 : α / (50 * ε) ≤ (m' : ℝ) := by
      have : α / (25 * ε) / 2 = α / (50 * ε) := by ring
      linarith
    have hpos : 0 < 50 * ε / α := by positivity
    have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt hpos)
    have hring : (50 * ε / α) * (α / (50 * ε)) = 1 := by
      have hαne : α ≠ 0 := ne_of_gt hα0
      have hεne : ε ≠ 0 := ne_of_gt hε0
      field_simp
    linarith
  have hm'_bal : 1 ≤ (2000 * ε / ν ^ 2) * (m' : ℝ) := by
    have h1 : Nat.ceil (ν ^ 2 / (1000 * ε)) ≤ m :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hm_ge_req
    have h2 : ν ^ 2 / (1000 * ε) ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h3 : ν ^ 2 / (2000 * ε) ≤ (m' : ℝ) := by
      have : ν ^ 2 / (1000 * ε) / 2 = ν ^ 2 / (2000 * ε) := by ring
      linarith
    have hpos : 0 < 2000 * ε / ν ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt hpos)
    have hring : (2000 * ε / ν ^ 2) * (ν ^ 2 / (2000 * ε)) = 1 := by
      have hνne : ν ≠ 0 := ne_of_gt hν0
      have hεne : ε ≠ 0 := ne_of_gt hε0
      field_simp
    linarith
  have hm'_conn : (4 * L * (Nat.ceil (8 / ν) + 5) : ℝ) ≤ (1000 * ε / ν ^ 2) * (m' : ℝ) := by
    have h1 : Nat.ceil (8 * (M : ℝ) * ((Nat.ceil (8 / ν) + 5 : ℕ) : ℝ) * ν ^ 2 / (1000 * ε)) ≤ m :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hm_ge_req
    have h2 : 8 * (M : ℝ) * ((Nat.ceil (8 / ν) + 5 : ℕ) : ℝ) * ν ^ 2 / (1000 * ε) ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h3 : 4 * (M : ℝ) * ((Nat.ceil (8 / ν) + 5 : ℕ) : ℝ) * ν ^ 2 / (1000 * ε) ≤ (m' : ℝ) := by
      have : (8 * (M : ℝ) * ((Nat.ceil (8 / ν) + 5 : ℕ) : ℝ) * ν ^ 2 / (1000 * ε)) / 2 =
          4 * (M : ℝ) * ((Nat.ceil (8 / ν) + 5 : ℕ) : ℝ) * ν ^ 2 / (1000 * ε) := by ring
      linarith
    have hpos : 0 < 1000 * ε / ν ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt hpos)
    have hring : (1000 * ε / ν ^ 2) * (4 * (M : ℝ) * ((Nat.ceil (8 / ν) + 5 : ℕ) : ℝ) * ν ^ 2 / (1000 * ε)) =
        4 * (M : ℝ) * ((Nat.ceil (8 / ν) + 5 : ℕ) : ℝ) := by
      have hνne : ν ≠ 0 := ne_of_gt hν0
      have hεne : ε ≠ 0 := ne_of_gt hε0
      field_simp; ring
    have hLM_R : (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast hLM
    have hcast : (4 * L * (Nat.ceil (8 / ν) + 5) : ℝ) =
        4 * (L : ℝ) * ((Nat.ceil (8 / ν) + 5 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (8 / ν) + 5)]
  have hm'_conn_tot : (4 * (Nat.ceil (8 / ν) + 5) : ℝ) ≤ (ε / ν) * (m : ℝ) := by
    have h1 : Nat.ceil (4 * ((Nat.ceil (8 / ν) + 5 : ℕ) : ℝ) * ν / ε) ≤ m :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hm_ge_req
    have h2 : 4 * ((Nat.ceil (8 / ν) + 5 : ℕ) : ℝ) * ν / ε ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hpos : 0 < ε / ν := by positivity
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt hpos)
    have hring : (ε / ν) * (4 * ((Nat.ceil (8 / ν) + 5 : ℕ) : ℝ) * ν / ε) =
        4 * ((Nat.ceil (8 / ν) + 5 : ℕ) : ℝ) := by
      have hνne : ν ≠ 0 := ne_of_gt hν0
      have hεne : ε ≠ 0 := ne_of_gt hε0
      field_simp; ring
    have hcast : (4 * (Nat.ceil (8 / ν) + 5) : ℝ) = 4 * ((Nat.ceil (8 / ν) + 5 : ℕ) : ℝ) := by
      push_cast; ring
    linarith
  have hm'_pot : 100 / d ^ 2 ≤ (m' : ℝ) := by
    have h1 : Nat.ceil (200 / d ^ 2) ≤ m :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm_ge_req
    have h2 : 200 / d ^ 2 ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have : (200 / d ^ 2) / 2 = 100 / d ^ 2 := by ring
    linarith
  -- Step 3: Build `F_path`, `A`, `B` via `PathAbsorb`
  let C : Ctx V :=
    { α := α, ν := ν, τ := τ, d := d, ε := ε, ε_out := ε_out
      n := n, L := L, m := m, m' := m', m0 := m0
      G := G, G' := G', P := P, σ := σ, V' := V', d_pair := d_pair
      hα0 := hα0, hα1 := hα1, hν0 := hν0, hντ := hντ, h100τ := h100τ
      hd0 := hd0, hdα := hdα, h20d := h20d
      hε0 := hε0, hε1 := hε1, h200ε := h200ε, h100ε := h100ε
      hεout0 := hεout0, hεout1 := hεout1, h1e6 := h1e6
      hn := hn, hL2 := hL2, hm0 := hm0, hm'_m0 := hm'_m0
      hm'_exc := hm'_exc, hm'_bal := hm'_bal, hm'_conn := hm'_conn
      hm'_conn_tot := hm'_conn_tot, hm'_pot := hm'_pot
      hGloopless := hGloopless, hdegG := hdegG, hexc := hexc, hG'sub := hG'sub
      hRexp := hRexp, hRdeg := hRdeg, hσ_mem := hσ_mem
      hm'_lo := hm'_lo, hm'_hi := hm'_hi, hV'_sub := hV'_sub, hV'_card := hV'_card
      hd_bounds := hd_bounds, hSR := hSR }
  obtain ⟨F_path, A, B, hFpath_sub, hFpath_loop, hA_subV', hB_subV', hAB_card,
    hSR_AB, hreg_AB, hmindeg_AB, hdOut_Fpath, hdIn_Fpath, hconnect⟩ :=
    State.build_path_absorb_and_balance C (fun i => (hσ_reg_dens i).1)
  -- Cluster disjointness of A and B
  have hcl_disj : ∀ i j : Fin L, i ≠ j → Disjoint (P.cl i) (P.cl j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    rw [hvi] at hvj
    exact hij (Option.some.inj hvj)
  have hA_disj : ∀ i j : Fin L, i ≠ j → Disjoint (A i) (A j) := fun i j hij =>
    Disjoint.mono ((hA_subV' i).trans (hV'_sub i)) ((hA_subV' j).trans (hV'_sub j)) (hcl_disj i j hij)
  have hB_disj : ∀ i j : Fin L, i ≠ j → Disjoint (B i) (B j) := fun i j hij =>
    Disjoint.mono ((hB_subV' i).trans (hV'_sub (σ i))) ((hB_subV' j).trans (hV'_sub (σ j)))
      (hcl_disj (σ i) (σ j) (fun h => hij (σ.injective h)))
  have hAB_disj : ∀ i : Fin L, Disjoint (A i) (B i) := fun i =>
    Disjoint.mono ((hA_subV' i).trans (hV'_sub i)) ((hB_subV' i).trans (hV'_sub (σ i)))
      (hcl_disj i (σ i) (hσ_ne i).symm)
  -- Step 4: Extract Hall perfect matching `M_i ⊆ G'` on each `(A i, B i)`
  have hM_exists : ∀ i : Fin L, ∃ Mi : Finset (V × V),
      Mi ⊆ G' ∧ (∀ p ∈ Mi, p.1 ∈ A i ∧ p.2 ∈ B i) ∧ IsPerfectMatchingBetween Mi (A i) (B i) := by
    intro i
    have hp0 : 0 < d_pair i := lt_of_lt_of_le hd0 (hd_bounds i).1
    have h8 : 8 * (2 * ε) ≤ d_pair i := by linarith [hε0, h100ε, (hd_bounds i).1]
    exact regular_hall_matching (2 * ε) (d_pair i) G' (A i) (B i)
      (by linarith) hp0 h8 (hAB_disj i) (hAB_card i).2
      (hreg_AB i).1 (hreg_AB i).2 (hmindeg_AB i).1 (hmindeg_AB i).2
  choose M_i hM_subG' hM_AB hM_pm using hM_exists
  -- Step 5: Set `F := F_path ∪ ⋃_i M_i` and verify all conclusions of `ConnectedFactorStatement`
  let M_all : Finset (V × V) := (Finset.univ : Finset (Fin L)).biUnion M_i
  let F : Finset (V × V) := F_path ∪ M_all
  have hM_pair_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L)) : Set (Fin L)) M_i := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpi hpj
    exact Finset.disjoint_left.mp (hA_disj i j hij) (hM_AB i p hpi).1 (hM_AB j p hpj).1
  have hFM_disj : Disjoint F_path M_all := by
    rw [Finset.disjoint_left]
    intro p hpF hpM
    rcases Finset.mem_biUnion.mp hpM with ⟨i, _, hpi⟩
    have hp1A : p.1 ∈ A i := (hM_AB i p hpi).1
    have hd0_p : dOut F_path p.1 = 0 := by
      rw [hdOut_Fpath p.1, if_pos ⟨i, hp1A⟩]
    have hpos : 0 < dOut F_path p.1 :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpF, rfl⟩⟩
    omega
  have hF_sub : F ⊆ G := by
    refine Finset.union_subset hFpath_sub ?_
    rw [Finset.biUnion_subset]
    intro i _
    exact (hM_subG' i).trans hG'sub
  have hF_loop : IsLooplessDigraph F := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpF | hpM
    · exact hFpath_loop p hpF
    · rcases Finset.mem_biUnion.mp hpM with ⟨i, _, hpi⟩
      intro heq
      have h1 := (hM_AB i p hpi).1
      have h2 := (hM_AB i p hpi).2
      rw [heq] at h1
      exact Finset.disjoint_left.mp (hAB_disj i) h1 h2
  have hF_reg : IsDigraphRegular F 1 := by
    intro v
    constructor
    · rw [dOut_union_disjoint hFM_disj v, dOut_biUnion_disjoint Finset.univ M_i hM_pair_disj v]
      simp_rw [fun i => dOut_matching_eq (hM_AB i) (hM_pm i) v]
      by_cases hex : ∃ i : Fin L, v ∈ A i
      · rcases hex with ⟨i0, hi0⟩
        rw [hdOut_Fpath v, if_pos ⟨i0, hi0⟩, zero_add]
        rw [Finset.sum_eq_single i0]
        · rw [if_pos hi0]
        · intro j _ hji
          have hnot : v ∉ A j := fun hj => Finset.disjoint_left.mp (hA_disj i0 j hji.symm) hi0 hj
          rw [if_neg hnot]
        · intro h; exact absurd (Finset.mem_univ i0) h
      · rw [hdOut_Fpath v, if_neg hex]
        have hzero : ∑ i : Fin L, (if v ∈ A i then 1 else 0) = 0 :=
          Finset.sum_eq_zero (fun i _ => if_neg (fun hi => hex ⟨i, hi⟩))
        omega
    · rw [dIn_union_disjoint hFM_disj v, dIn_biUnion_disjoint Finset.univ M_i hM_pair_disj v]
      simp_rw [fun i => dIn_matching_eq (hM_AB i) (hM_pm i) v]
      by_cases hex : ∃ i : Fin L, v ∈ B i
      · rcases hex with ⟨i0, hi0⟩
        rw [hdIn_Fpath v, if_pos ⟨i0, hi0⟩, zero_add]
        rw [Finset.sum_eq_single i0]
        · rw [if_pos hi0]
        · intro j _ hji
          have hnot : v ∉ B j := fun hj => Finset.disjoint_left.mp (hB_disj i0 j hji.symm) hi0 hj
          rw [if_neg hnot]
        · intro h; exact absurd (Finset.mem_univ i0) h
      · rw [hdIn_Fpath v, if_neg hex]
        have hzero : ∑ i : Fin L, (if v ∈ B i then 1 else 0) = 0 :=
          Finset.sum_eq_zero (fun i _ => if_neg (fun hi => hex ⟨i, hi⟩))
        omega
  have hF_pm : ∀ i : Fin L, IsPerfectMatchingBetween F (A i) (B i) := by
    intro i
    constructor
    · intro a ha
      obtain ⟨b, ⟨hbB, habM⟩, huniq⟩ := (hM_pm i).1 a ha
      refine ⟨b, ⟨hbB, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, habM⟩)⟩, ?_⟩
      rintro b' ⟨hb'B, hab'F⟩
      rcases Finset.mem_union.mp hab'F with hab'P | hab'M
      · have hd0_a : dOut F_path a = 0 := by rw [hdOut_Fpath a, if_pos ⟨i, ha⟩]
        have hpos : 0 < dOut F_path a :=
          Finset.card_pos.mpr ⟨(a, b'), Finset.mem_filter.mpr ⟨hab'P, rfl⟩⟩
        omega
      · rcases Finset.mem_biUnion.mp hab'M with ⟨j, _, hab'Mj⟩
        have hji : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hA_disj j i hne) (hM_AB j (a, b') hab'Mj).1 ha
        subst hji
        exact huniq b' ⟨hb'B, hab'Mj⟩
    · intro b hb
      obtain ⟨a, ⟨haA, habM⟩, huniq⟩ := (hM_pm i).2 b hb
      refine ⟨a, ⟨haA, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, habM⟩)⟩, ?_⟩
      rintro a' ⟨ha'A, ha'bF⟩
      rcases Finset.mem_union.mp ha'bF with ha'bP | ha'bM
      · have hd0_b : dIn F_path b = 0 := by rw [hdIn_Fpath b, if_pos ⟨i, hb⟩]
        have hpos : 0 < dIn F_path b :=
          Finset.card_pos.mpr ⟨(a', b), Finset.mem_filter.mpr ⟨ha'bP, rfl⟩⟩
        omega
      · rcases Finset.mem_biUnion.mp ha'bM with ⟨j, _, ha'bMj⟩
        have hji : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hB_disj j i hne) (hM_AB j (a', b) ha'bMj).2 hb
        subst hji
        exact huniq a' ⟨ha'A, ha'bMj⟩
  have hF_conn : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
      (∀ u v : V, (u, v) ∈ F → (u ∈ U ↔ v ∈ U)) →
      ∃ i : Fin L, (A i ∩ U).Nonempty ∧ (A i \ U).Nonempty := by
    intro U hUne hUuniv hFinv
    by_contra hno_split
    push_neg at hno_split
    have hno_split' : ∀ i : Fin L, (A i ∩ U).Nonempty → (A i \ U).Nonempty → False := by
      intro i h1 h2
      have := hno_split i h1
      rw [Finset.not_nonempty_iff_eq_empty] at this
      exact h2.ne_empty this
    have hFpath_inv : ∀ u v : V, (u, v) ∈ F_path → (u ∈ U ↔ v ∈ U) :=
      fun u v huv => hFinv u v (Finset.mem_union_left _ huv)
    have hAB_iff : ∀ i : Fin L, ∀ a ∈ A i, ∀ b ∈ B i, a ∈ U ↔ b ∈ U := by
      intro i a ha b hb
      obtain ⟨a', ⟨ha'A, ha'bF⟩, _⟩ := (hF_pm i).2 b hb
      have ha_iff_a' : a ∈ U ↔ a' ∈ U := by
        constructor
        · intro haU
          by_contra ha'U
          exact hno_split' i ⟨a, Finset.mem_inter.mpr ⟨ha, haU⟩⟩
            ⟨a', Finset.mem_sdiff.mpr ⟨ha'A, ha'U⟩⟩
        · intro ha'U
          by_contra haU
          exact hno_split' i ⟨a', Finset.mem_inter.mpr ⟨ha'A, ha'U⟩⟩
            ⟨a, Finset.mem_sdiff.mpr ⟨ha, haU⟩⟩
      exact ha_iff_a'.trans (hFinv a' b ha'bF)
    exact hconnect U hUne hUuniv hFpath_inv hno_split' hAB_iff
  exact ⟨F, A, B, d_pair, hF_sub, ⟨hF_reg, hF_loop⟩, hA_disj, hB_disj, hAB_disj,
    hAB_card, hd_bounds, hSR_AB, hF_pm, hF_conn⟩

end ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.Main
