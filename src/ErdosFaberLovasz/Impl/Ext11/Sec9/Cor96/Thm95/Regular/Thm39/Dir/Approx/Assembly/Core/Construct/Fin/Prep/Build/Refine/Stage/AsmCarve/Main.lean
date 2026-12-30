import Mathlib
import ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncondSetupSplit
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.L37.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmCarve.Helpers

/-!
# Section 5.2 (Osthus--Staden, Lemma 3.7): bounded carving (`BoundedPrepPackedSetupStatement`)

Proves `ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncondSetupSplit.BoundedPrepPackedSetupStatement`:
from a `PrepMultiSetup V D r P L_req (max M_req M_0) ε_0` satisfying `C * multi.k ≤ multi.M_cl`,
Lemma 3.7 carves each pair of `multi.R_red` into five pairwise-disjoint regular reservoir
digraphs and `c_pair` regular 1-factors of density `P.β₁`, assembling a `PrepPackedSetup`
with `S.k = multi.k`, `S.M_cl = multi.M_cl`, `M_req ≤ S.M_cl`, and `C * S.k ≤ S.M_cl`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmCarve.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
open ErdosFaberLovasz.Specs.SecFiveFinPrepPack
open ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncondSetupSplit
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Regularity.L37
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmCarve.Helpers

set_option maxHeartbeats 800000 in
private theorem carve_grid_params {α τ' ν η : ℝ} {P : S5Params}
    (hGood : GoodS5Params α τ' ν η P) (ε_req : ℝ) (hε_req : 0 < ε_req) :
    ∃ (N_grid M_0 : ℕ), 2 ≤ N_grid ∧ 3 ≤ M_0 ∧
      (1 / (N_grid : ℝ) ≤ P.β₁ / 100) ∧
      (eps12 (1 / (N_grid : ℝ)) ≤ ε_req) ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r L_req M_req : ℕ),
        ∀ multi : PrepMultiSetup V D r P L_req (max M_req M_0) (1 / (N_grid : ℝ)),
          ∃ S : PrepPackedSetup V D r P L_req M_req ε_req,
            S.k = multi.k ∧ S.M_cl = multi.M_cl := by
  rcases valid_params_extract hGood with ⟨hβ₁0, _, hdH20, _, hdiff0, _, _⟩
  have hr0_pos : 0 < resRho0 P := by unfold resRho0; linarith
  have hr1_pos : 0 < resRho1 P := by unfold resRho1; linarith
  set γ_min : ℝ := min (resRho0 P) (min P.dH2 P.β₁)
  have hγ_min_pos : 0 < γ_min := lt_min hr0_pos (lt_min hdH20 hβ₁0)
  set δ : ℝ := min ε_req (min (γ_min / 100) (1 / 2))
  have hδ_pos : 0 < δ := lt_min hε_req (lt_min (by positivity) (by norm_num))
  have hδ_le_req : δ ≤ ε_req := min_le_left _ _
  have hδ_le_γ : δ ≤ γ_min / 100 := le_trans (min_le_right _ _) (min_le_left _ _)
  set bound : ℝ := min (δ ^ 12) (P.β₁ / 100)
  have hbound_pos : 0 < bound := lt_min (by positivity) (by positivity)
  set N_grid : ℕ := Nat.ceil (1 / bound) + 2
  have hN_ge2 : 2 ≤ N_grid := by omega
  have hN_pos : (0 : ℝ) < (N_grid : ℝ) := by positivity
  set ε_0 : ℝ := 1 / (N_grid : ℝ)
  have hε0_pos : 0 < ε_0 := by positivity
  have hε0_lt1 : ε_0 < 1 := by
    rw [show ε_0 = 1 / (N_grid : ℝ) from rfl, div_lt_one hN_pos]
    exact_mod_cast (show 1 < N_grid by omega)
  have hε0_le_bound : ε_0 ≤ bound := by
    have hceil : 1 / bound ≤ (Nat.ceil (1 / bound) : ℝ) := Nat.le_ceil _
    have hN_ge_inv : 1 / bound ≤ (N_grid : ℝ) := by
      have : (Nat.ceil (1 / bound) : ℝ) ≤ (N_grid : ℝ) := by
        exact_mod_cast (show Nat.ceil (1 / bound) ≤ N_grid by omega)
      linarith
    rw [show ε_0 = 1 / (N_grid : ℝ) from rfl, div_le_iff₀ hN_pos]
    have := mul_le_mul_of_nonneg_left hN_ge_inv (le_of_lt hbound_pos)
    rw [mul_div_cancel₀ _ (ne_of_gt hbound_pos)] at this
    linarith
  have hε0_le_β₁ : ε_0 ≤ P.β₁ / 100 := le_trans hε0_le_bound (min_le_right _ _)
  have hε0_le_δ12 : ε_0 ≤ δ ^ 12 := le_trans hε0_le_bound (min_le_left _ _)
  have heps12_le_δ : eps12 ε_0 ≤ δ :=
    eps12_le_of_le_pow (le_of_lt hε0_pos) (le_of_lt hδ_pos) hε0_le_δ12
  have heps12_le_req : eps12 ε_0 ≤ ε_req := le_trans heps12_le_δ hδ_le_req
  have h100_eps12 : ∀ c : ℕ, ∀ idx : Fin (5 + c), 100 * eps12 ε_0 ≤ carveGamma P c idx := by
    intro c idx
    have h1 : 100 * eps12 ε_0 ≤ γ_min := by linarith
    exact le_trans h1 (carveGamma_ge_min P c idx)
  have hgrid : ∀ q c : ℕ,
      ∃ m0 : ℕ, 3 ≤ m0 ∧
        (1 ≤ q → q ≤ N_grid →
          2 * resRho0 P + 2 * resRho1 P + P.dH2 + (c : ℝ) * P.β₁ ≤ (q : ℝ) / (N_grid : ℝ) →
          ∀ m : ℕ, m0 ≤ m →
          ∀ {V : Type} [Fintype V] [DecidableEq V],
          ∀ (X Y : Finset V), X.card = m → Y.card = m → Disjoint X Y →
          ∀ G : Finset (V × V), (∀ a ∈ G, a.1 ∈ X ∧ a.2 ∈ Y) →
          IsEpsDRegular ε_0 ((q : ℝ) / (N_grid : ℝ)) G X Y →
          ∃ J : Fin (5 + c) → Finset (V × V),
            (∀ idx, J idx ⊆ G) ∧
            (∀ idx₁ idx₂, idx₁ ≠ idx₂ → Disjoint (J idx₁) (J idx₂)) ∧
            (∀ idx, IsEpsDRegular (eps12 ε_0) (carveGamma P c idx) (J idx) X Y)) := by
    intro q c
    by_cases hcond :
        1 ≤ q ∧ q ≤ N_grid ∧
          2 * resRho0 P + 2 * resRho1 P + P.dH2 + (c : ℝ) * P.β₁ ≤ (q : ℝ) / (N_grid : ℝ)
    · rcases hcond with ⟨hq1, hqN, hsum⟩
      have hd0 : 0 < (q : ℝ) / (N_grid : ℝ) := by
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
        exact div_pos hqpos hN_pos
      have hd1 : (q : ℝ) / (N_grid : ℝ) ≤ 1 := by
        rw [div_le_one hN_pos]
        exact_mod_cast hqN
      have hsum' : (∑ idx : Fin (5 + c), carveGamma P c idx) ≤ (q : ℝ) / (N_grid : ℝ) := by
        rw [carveGamma_sum]
        exact hsum
      obtain ⟨m0, hm0_3, hm0_spec⟩ :=
        lemma37 ε_0 ((q : ℝ) / (N_grid : ℝ)) hε0_pos hε0_lt1 hd0 hd1
          (5 + c) (by omega) (carveGamma P c)
          (carveGamma_pos hGood c) hsum' (carveGamma_le_one hGood c) (h100_eps12 c)
      refine ⟨m0, hm0_3, fun _ _ _ m hm {V} _ _ X Y hX hY hXY G hG hreg => ?_⟩
      obtain ⟨J, hJsub, hJdisj, hJreg, _⟩ :=
        (hm0_spec m hm X Y hX hY hXY G hG).1 hreg
      exact ⟨J, hJsub, hJdisj, hJreg⟩
    · refine ⟨3, le_rfl, fun hq1 hqN hsum => False.elim (hcond ⟨hq1, hqN, hsum⟩)⟩
  classical
  let gridM0 : ℕ → ℕ → ℕ := fun q c => Classical.choose (hgrid q c)
  have hgridM0_spec := fun q c => Classical.choose_spec (hgrid q c)
  set C_max : ℕ := Nat.floor (1 / P.β₁)
  set gridSet : Finset (ℕ × ℕ) := Finset.Icc 1 N_grid ×ˢ Finset.range (C_max + 1)
  set M_0 : ℕ := max 3 (gridSet.sup (fun p => gridM0 p.1 p.2))
  refine ⟨N_grid, M_0, hN_ge2, le_max_left _ _, hε0_le_β₁, heps12_le_req, ?_⟩
  intro V _ _ D r L_req M_req S
  let F_pair : Fin S.k × Fin S.k → Finset (Fin S.T) :=
    fun p => Finset.univ.filter (fun t : Fin S.T => S.σ t p.1 = p.2)
  let c_pair : Fin S.k × Fin S.k → ℕ := fun p => (F_pair p).card
  have hcarve_pair : ∀ p : Fin S.k × Fin S.k, p ∈ S.R_red →
      ∃ J : Fin (5 + c_pair p) → Finset (V × V),
        (∀ idx, J idx ⊆ pairPart S.G' (S.cl0 p.1) (S.cl0 p.2)) ∧
        (∀ idx₁ idx₂, idx₁ ≠ idx₂ → Disjoint (J idx₁) (J idx₂)) ∧
        (∀ idx, IsEpsDRegular (eps12 ε_0) (carveGamma P (c_pair p) idx)
          (J idx) (S.cl0 p.1) (S.cl0 p.2)) := by
    intro p hp
    set d_act : ℝ := pairDensity S.G' (S.cl0 p.1) (S.cl0 p.2)
    have hd_act_le1 : d_act ≤ 1 := pairDensity_le_one S.G' (S.cl0 p.1) (S.cl0 p.2)
    have hcap_p :
        2 * resRho0 P + 2 * resRho1 P + P.dH2 + (c_pair p : ℝ) * P.β₁ + ε_0 ≤ d_act :=
      S.hcap p.1 p.2 hp
    have hc_le : c_pair p ≤ C_max := by
      have hmul : (c_pair p : ℝ) * P.β₁ ≤ 1 := by linarith
      have hdiv : (c_pair p : ℝ) ≤ 1 / P.β₁ := by
        rw [le_div_iff₀ hβ₁0]
        exact hmul
      exact Nat.le_floor hdiv
    set q : ℕ := Nat.floor (d_act * (N_grid : ℝ))
    have hd_act_ge_ε0 : ε_0 ≤ d_act := by
      have hc0 : (0 : ℝ) ≤ (c_pair p : ℝ) * P.β₁ := by positivity
      linarith
    have hq1 : 1 ≤ q := by
      apply Nat.le_floor
      simp only [Nat.cast_one]
      have h1 : (1 : ℝ) = ε_0 * (N_grid : ℝ) := by
        rw [show ε_0 = 1 / (N_grid : ℝ) from rfl, one_div_mul_cancel (ne_of_gt hN_pos)]
      rw [h1]
      exact mul_le_mul_of_nonneg_right hd_act_ge_ε0 (le_of_lt hN_pos)
    have hqN : q ≤ N_grid := by
      have hle : d_act * (N_grid : ℝ) ≤ (N_grid : ℝ) := by nlinarith
      have hfl : (q : ℝ) ≤ d_act * (N_grid : ℝ) := Nat.floor_le (by
        have := pairDensity_nonneg S.G' (S.cl0 p.1) (S.cl0 p.2)
        positivity)
      exact_mod_cast le_trans hfl hle
    have hq_div_le : (q : ℝ) / (N_grid : ℝ) ≤ d_act := by
      rw [div_le_iff₀ hN_pos]
      exact Nat.floor_le (by
        have := pairDensity_nonneg S.G' (S.cl0 p.1) (S.cl0 p.2)
        positivity)
    have hd_act_lt : d_act < (q : ℝ) / (N_grid : ℝ) + ε_0 := by
      have hlt : d_act * (N_grid : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiv := (div_lt_div_iff_of_pos_right hN_pos).mpr hlt
      rw [mul_div_cancel_right₀ _ (ne_of_gt hN_pos), add_div] at hdiv
      simpa [ε_0] using hdiv
    have hsum_le :
        2 * resRho0 P + 2 * resRho1 P + P.dH2 + (c_pair p : ℝ) * P.β₁ ≤
          (q : ℝ) / (N_grid : ℝ) := by
      linarith
    have hmem_grid : (q, c_pair p) ∈ gridSet := by
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      exact ⟨⟨hq1, hqN⟩, Nat.lt_succ_of_le hc_le⟩
    have hm_ge : gridM0 q (c_pair p) ≤ S.M_cl := by
      have h1 : gridM0 q (c_pair p) ≤ gridSet.sup (fun x => gridM0 x.1 x.2) :=
        Finset.le_sup (f := fun x : ℕ × ℕ => gridM0 x.1 x.2) hmem_grid
      exact le_trans h1 (le_trans (le_max_right _ _) (le_trans (le_max_right M_req M_0) S.hM_min))
    have hdisj : Disjoint (S.cl0 p.1) (S.cl0 p.2) :=
      S.hcl0_disj p.1 p.2 (S.hRred_loop p hp)
    have hsub_part : ∀ a ∈ pairPart S.G' (S.cl0 p.1) (S.cl0 p.2),
        a.1 ∈ S.cl0 p.1 ∧ a.2 ∈ S.cl0 p.2 := fun a ha => (Finset.mem_filter.mp ha).2
    have hreg_part :
        IsEpsDRegular ε_0 ((q : ℝ) / (N_grid : ℝ))
          (pairPart S.G' (S.cl0 p.1) (S.cl0 p.2)) (S.cl0 p.1) (S.cl0 p.2) := by
      refine ⟨isEpsRegular_congr (pairPart_eq_on S.G' (S.cl0 p.1) (S.cl0 p.2))
        (S.hG'_reg p.1 p.2 hp), ?_⟩
      rw [← pairDensity_eq_of_eq_on (Finset.Subset.refl _) (Finset.Subset.refl _)
        (pairPart_eq_on S.G' (S.cl0 p.1) (S.cl0 p.2))]
      rw [abs_le]
      constructor <;> linarith
    exact (hgridM0_spec q (c_pair p)).2 hq1 hqN hsum_le S.M_cl hm_ge
      (S.cl0 p.1) (S.cl0 p.2) (S.hcl0_card p.1) (S.hcl0_card p.2) hdisj
      (pairPart S.G' (S.cl0 p.1) (S.cl0 p.2)) hsub_part hreg_part
  let J : ∀ p : Fin S.k × Fin S.k, p ∈ S.R_red → Fin (5 + c_pair p) → Finset (V × V) :=
    fun p hp => Classical.choose (hcarve_pair p hp)
  have hJ_sub := fun p hp => (Classical.choose_spec (hcarve_pair p hp)).1
  have hJ_disj := fun p hp => (Classical.choose_spec (hcarve_pair p hp)).2.1
  have hJ_reg := fun p hp => (Classical.choose_spec (hcarve_pair p hp)).2.2
  have hJ_mem_cl : ∀ (p : Fin S.k × Fin S.k) (hp : p ∈ S.R_red) {idx : Fin (5 + c_pair p)}
      {a : V × V}, a ∈ J p hp idx → a.1 ∈ S.cl0 p.1 ∧ a.2 ∈ S.cl0 p.2 :=
    fun p hp idx a ha => (Finset.mem_filter.mp (hJ_sub p hp idx ha)).2
  have hJ_sub_D : ∀ (p : Fin S.k × Fin S.k) (hp : p ∈ S.R_red) {idx : Fin (5 + c_pair p)},
      J p hp idx ⊆ D :=
    fun p hp idx a ha => S.hG'_sub (Finset.mem_filter.mp (hJ_sub p hp idx ha)).1
  have hJ_pair_eq_of_mem : ∀ (p₁ p₂ : Fin S.k × Fin S.k)
      (hp₁ : p₁ ∈ S.R_red) (hp₂ : p₂ ∈ S.R_red)
      {idx₁ : Fin (5 + c_pair p₁)} {idx₂ : Fin (5 + c_pair p₂)} {a : V × V},
      a ∈ J p₁ hp₁ idx₁ → a ∈ J p₂ hp₂ idx₂ → p₁ = p₂ := by
    intro p₁ p₂ hp₁ hp₂ idx₁ idx₂ a ha₁ ha₂
    have h1 := hJ_mem_cl p₁ hp₁ ha₁
    have h2 := hJ_mem_cl p₂ hp₂ ha₂
    have hf : p₁.1 = p₂.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp (S.hcl0_disj p₁.1 p₂.1 hne) h1.1 h2.1
    have hs : p₁.2 = p₂.2 := by
      by_contra hne
      exact Finset.disjoint_left.mp (S.hcl0_disj p₁.2 p₂.2 hne) h1.2 h2.2
    exact Prod.ext hf hs
  let e_pair : ∀ p : Fin S.k × Fin S.k, F_pair p ≃ Fin (c_pair p) :=
    fun p => Fintype.equivFinOfCardEq (Fintype.card_coe (F_pair p))
  let resPiece : Fin 5 → Finset (V × V) := fun rIdx =>
    S.R_red.attach.biUnion (fun p => J p.1 p.2 ⟨rIdx.val, by omega⟩)
  let facIdx : ∀ (t : Fin S.T) (j : Fin S.k), Fin (5 + c_pair (j, S.σ t j)) :=
    fun t j =>
      ⟨5 + (e_pair (j, S.σ t j) ⟨t, by simp [F_pair]⟩).val, by
        have hlt := (e_pair (j, S.σ t j) ⟨t, by simp [F_pair]⟩).isLt
        omega⟩
  let G_fac : Fin S.T → Finset (V × V) := fun t =>
    Finset.univ.biUnion (fun j : Fin S.k => J (j, S.σ t j) (S.hσ_R t j) (facIdx t j))
  have hres_sub_D : ∀ rIdx : Fin 5, resPiece rIdx ⊆ D := by
    intro rIdx a ha
    rw [Finset.mem_biUnion] at ha
    rcases ha with ⟨p, _, hap⟩
    exact hJ_sub_D p.1 p.2 hap
  have hGfac_sub : ∀ t : Fin S.T, G_fac t ⊆ D := by
    intro t a ha
    rw [Finset.mem_biUnion] at ha
    rcases ha with ⟨j, _, haj⟩
    exact hJ_sub_D (j, S.σ t j) (S.hσ_R t j) haj
  have hres_disj : ∀ r₁ r₂ : Fin 5, r₁ ≠ r₂ → Disjoint (resPiece r₁) (resPiece r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Finset.mem_biUnion] at ha₁ ha₂
    rcases ha₁ with ⟨⟨p₁, hp₁⟩, _, h1⟩
    rcases ha₂ with ⟨⟨p₂, hp₂⟩, _, h2⟩
    have hp_eq : p₁ = p₂ := hJ_pair_eq_of_mem p₁ p₂ hp₁ hp₂ h1 h2
    subst hp_eq
    have hidx_ne : (⟨r₁.val, by omega⟩ : Fin (5 + c_pair p₁)) ≠ ⟨r₂.val, by omega⟩ := by
      intro h; apply hne; exact Fin.ext (by simpa using congrArg Fin.val h)
    exact Finset.disjoint_left.mp (hJ_disj p₁ hp₁ _ _ hidx_ne) h1 h2
  have hGfac_disj_resPiece : ∀ (t : Fin S.T) (rIdx : Fin 5), Disjoint (G_fac t) (resPiece rIdx) := by
    intro t rIdx
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Finset.mem_biUnion] at ha₁ ha₂
    rcases ha₁ with ⟨j, _, h1⟩
    rcases ha₂ with ⟨⟨p, hp⟩, _, h2⟩
    have hp_eq : (j, S.σ t j) = p := hJ_pair_eq_of_mem (j, S.σ t j) p (S.hσ_R t j) hp h1 h2
    subst hp_eq
    have hidx_ne : facIdx t j ≠ ⟨rIdx.val, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; simp [facIdx] at hv; omega
    exact Finset.disjoint_left.mp (hJ_disj (j, S.σ t j) hp _ _ hidx_ne) h1 h2
  have hGfac_disj : ∀ t₁ t₂ : Fin S.T, t₁ ≠ t₂ → Disjoint (G_fac t₁) (G_fac t₂) := by
    intro t₁ t₂ hne
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Finset.mem_biUnion] at ha₁ ha₂
    rcases ha₁ with ⟨j₁, _, h1⟩
    rcases ha₂ with ⟨j₂, _, h2⟩
    have hp_eq : (j₁, S.σ t₁ j₁) = (j₂, S.σ t₂ j₂) :=
      hJ_pair_eq_of_mem (j₁, S.σ t₁ j₁) (j₂, S.σ t₂ j₂) (S.hσ_R t₁ j₁) (S.hσ_R t₂ j₂) h1 h2
    have hj_eq : j₁ = j₂ := congrArg Prod.fst hp_eq
    subst hj_eq
    have hσ_eq : S.σ t₁ j₁ = S.σ t₂ j₁ := congrArg Prod.snd hp_eq
    have h2' : a ∈ J (j₁, S.σ t₁ j₁) (S.hσ_R t₁ j₁)
        ⟨5 + (e_pair (j₁, S.σ t₁ j₁) ⟨t₂, by simp [F_pair, hσ_eq.symm]⟩).val, by
          have hlt := (e_pair (j₁, S.σ t₁ j₁) ⟨t₂, by simp [F_pair, hσ_eq.symm]⟩).isLt
          omega⟩ := by
      have hcast : ∀ (j' : Fin S.k) (hjj : S.σ t₂ j₁ = j') (hp' : (j₁, j') ∈ S.R_red),
          a ∈ J (j₁, j') hp'
            ⟨5 + (e_pair (j₁, j') ⟨t₂, by simp [F_pair, hjj]⟩).val, by
              have hlt := (e_pair (j₁, j') ⟨t₂, by simp [F_pair, hjj]⟩).isLt
              omega⟩ →
          j' = S.σ t₁ j₁ →
          a ∈ J (j₁, S.σ t₁ j₁) (S.hσ_R t₁ j₁)
            ⟨5 + (e_pair (j₁, S.σ t₁ j₁) ⟨t₂, by simp [F_pair, hσ_eq.symm]⟩).val, by
              have hlt := (e_pair (j₁, S.σ t₁ j₁) ⟨t₂, by simp [F_pair, hσ_eq.symm]⟩).isLt
              omega⟩ := by
        rintro _ hjj hp' ha rfl; exact ha
      exact hcast (S.σ t₂ j₁) rfl (S.hσ_R t₂ j₁) h2 hσ_eq.symm
    have hidx_ne :
        facIdx t₁ j₁ ≠
          ⟨5 + (e_pair (j₁, S.σ t₁ j₁) ⟨t₂, by simp [F_pair, hσ_eq.symm]⟩).val, by
            have hlt := (e_pair (j₁, S.σ t₁ j₁) ⟨t₂, by simp [F_pair, hσ_eq.symm]⟩).isLt
            omega⟩ := by
      intro h
      have hv : (e_pair (j₁, S.σ t₁ j₁) ⟨t₁, by simp [F_pair]⟩).val =
          (e_pair (j₁, S.σ t₁ j₁) ⟨t₂, by simp [F_pair, hσ_eq.symm]⟩).val := by
        have := congrArg Fin.val h; simp [facIdx] at this; exact this
      have he_eq : e_pair (j₁, S.σ t₁ j₁) ⟨t₁, by simp [F_pair]⟩ =
          e_pair (j₁, S.σ t₁ j₁) ⟨t₂, by simp [F_pair, hσ_eq.symm]⟩ := Fin.ext hv
      exact hne (congrArg Subtype.val ((e_pair (j₁, S.σ t₁ j₁)).injective he_eq))
    exact Finset.disjoint_left.mp (hJ_disj (j₁, S.σ t₁ j₁) (S.hσ_R t₁ j₁) _ _ hidx_ne) h1 h2'
  have hres_reg : ∀ (rIdx : Fin 5) (j j' : Fin S.k) (hp : (j, j') ∈ S.R_red),
      IsEpsDRegular (eps12 ε_0) (carveGamma P (c_pair (j, j')) ⟨rIdx.val, by omega⟩)
        (resPiece rIdx) (S.cl0 j) (S.cl0 j') := by
    intro rIdx j j' hp
    apply isEpsDRegular_congr _ (hJ_reg (j, j') hp ⟨rIdx.val, by omega⟩)
    intro a ha1 ha2
    constructor
    · intro ha; exact Finset.mem_biUnion.mpr ⟨⟨(j, j'), hp⟩, Finset.mem_attach _ _, ha⟩
    · intro ha
      rw [Finset.mem_biUnion] at ha
      rcases ha with ⟨⟨p, hp'⟩, _, hap⟩
      have hcl := hJ_mem_cl p hp' hap
      have hf : p.1 = j := by
        by_contra hne; exact Finset.disjoint_left.mp (S.hcl0_disj p.1 j hne) hcl.1 ha1
      have hs : p.2 = j' := by
        by_contra hne; exact Finset.disjoint_left.mp (S.hcl0_disj p.2 j' hne) hcl.2 ha2
      have hp_eq : p = (j, j') := Prod.ext hf hs
      subst hp_eq; exact hap
  have hGfac_reg : ∀ (t : Fin S.T) (j : Fin S.k),
      IsEpsDRegular (eps12 ε_0) P.β₁ (G_fac t) (S.cl0 j) (S.cl0 (S.σ t j)) := by
    intro t j
    have hγ : carveGamma P (c_pair (j, S.σ t j)) (facIdx t j) = P.β₁ :=
      carveGamma_of_ge_five P (c_pair (j, S.σ t j)) (facIdx t j) (Nat.le_add_right 5 _)
    rw [← hγ]
    apply isEpsDRegular_congr _ (hJ_reg (j, S.σ t j) (S.hσ_R t j) (facIdx t j))
    intro a ha1 ha2
    constructor
    · intro ha; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ha⟩
    · intro ha
      rw [Finset.mem_biUnion] at ha
      rcases ha with ⟨j', _, haj'⟩
      have hcl := hJ_mem_cl (j', S.σ t j') (S.hσ_R t j') haj'
      have hj_eq : j' = j := by
        by_contra hne; exact Finset.disjoint_left.mp (S.hcl0_disj j' j hne) hcl.1 ha1
      subst hj_eq; exact haj'
  refine ⟨{
    k := S.k
    hk3 := S.hk3
    hk_min := S.hk_min
    M_cl := S.M_cl
    hM_pos := S.hM_pos
    hM_min := le_trans (le_max_left M_req M_0) S.hM_min
    cl0 := S.cl0
    hcl0_card := S.hcl0_card
    hcl0_disj := S.hcl0_disj
    hcover_large := S.hcover_large
    R_red := S.R_red
    hRred_loop := S.hRred_loop
    hRred_exp := S.hRred_exp
    hRred_deg := S.hRred_deg
    H0p := resPiece 0
    H0m := resPiece 1
    H1p := resPiece 2
    H1m := resPiece 3
    H2 := resPiece 4
    hHsub := ⟨hres_sub_D 0, hres_sub_D 1, hres_sub_D 2, hres_sub_D 3, hres_sub_D 4⟩
    hHsep := ⟨
      hres_disj 0 1 (by decide), hres_disj 0 2 (by decide), hres_disj 0 3 (by decide),
      hres_disj 0 4 (by decide), hres_disj 1 2 (by decide), hres_disj 1 3 (by decide),
      hres_disj 1 4 (by decide), hres_disj 2 3 (by decide), hres_disj 2 4 (by decide),
      hres_disj 3 4 (by decide)⟩
    ε_reg := eps12 ε_0
    hε_pos := eps12_pos hε0_pos
    hε_le := heps12_le_req
    hH0p_reg := fun j j' hp => by simpa [carveGamma] using hres_reg 0 j j' hp
    hH0m_reg := fun j j' hp => by simpa [carveGamma] using hres_reg 1 j j' hp
    hH1p_reg := fun j j' hp => by simpa [carveGamma] using hres_reg 2 j j' hp
    hH1m_reg := fun j j' hp => by simpa [carveGamma] using hres_reg 3 j j' hp
    hH2_reg := fun j j' hp => by simpa [carveGamma] using hres_reg 4 j j' hp
    T := S.T
    σ := S.σ
    hσ_R := S.hσ_R
    hσ_cyc := S.hσ_cyc
    G_fac := G_fac
    hGfac_sub := hGfac_sub
    hGfac_disj_res := fun t => by
      simp only [Finset.disjoint_union_right]
      exact ⟨⟨⟨⟨hGfac_disj_resPiece t 0, hGfac_disj_resPiece t 1⟩,
        hGfac_disj_resPiece t 2⟩, hGfac_disj_resPiece t 3⟩, hGfac_disj_resPiece t 4⟩
    hGfac_disj := hGfac_disj
    hGfac_reg := hGfac_reg
    hT_ge := S.hT_ge
  }, rfl, rfl⟩

/-- **Section 5.2 (Osthus--Staden, Lemma 3.7)**: bounded carving of a `PrepMultiSetup`
at parameters `(L_req, max M_req M_0, ε_0)` with `C * k ≤ M_cl` into a `PrepPackedSetup`
at the requested parameters `(L_req, M_req, ε_req)` preserving `C * S.k ≤ S.M_cl`. -/
theorem bounded_prep_packed_setup : BoundedPrepPackedSetupStatement := by
  intro α τ' ν η P hGood L_req M_req C ε_req hε_req _hC
  obtain ⟨N_grid, M_0, hN_ge2, hM0_3, hε0_le_β₁, _, hcarve⟩ :=
    carve_grid_params hGood ε_req hε_req
  have hN_pos : (0 : ℝ) < (N_grid : ℝ) := by positivity
  refine ⟨1 / (N_grid : ℝ), M_0, by positivity, hε0_le_β₁, hM0_3, ?_⟩
  intro V _ _ D r multi hbounded
  obtain ⟨S, hk_eq, hM_eq⟩ := hcarve D r L_req M_req multi
  refine ⟨S, ?_⟩
  rw [hk_eq, hM_eq]
  exact hbounded

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmCarve.Main
