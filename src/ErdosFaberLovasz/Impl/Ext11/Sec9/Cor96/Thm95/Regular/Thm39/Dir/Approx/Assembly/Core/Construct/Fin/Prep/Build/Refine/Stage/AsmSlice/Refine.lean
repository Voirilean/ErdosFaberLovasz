import Mathlib
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
import ErdosFaberLovasz.Specs.Thm39DirKoTrueRefineKit
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.CycleColor
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.PairAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.Trim
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.Transfer

/-!
# Uniform `2q`-refinement and per-factor slice extraction

Applies `UniformRefinementCore` to the trimmed equal partition `P_trim` with `ℓ = 2 * q`
and the 6 digraphs `(G_fac t, H0p, H0m, H1p, H1m, H2)`, pairs the `2 * q` subclusters of
each cluster into `q` blocks of size `m = 2 * h` with explicit halves `cl2`, transfers
regularity and superregularity, and uses `CycleColor.sliceColor` to extract `q^2` pairwise
edge-disjoint `FullPrepSlice` instances for each factor `t : Fin S.T`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.Refine

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
open ErdosFaberLovasz.Specs.Thm39DirKoTrueRefineKit
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.CycleColor
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.PairAux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.Trim
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.Transfer

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Extract `q * q` pairwise edge-disjoint `FullPrepSlice` instances from a single 1-factor
`t : Fin S.T` of `S`, with all five reservoir digraphs superregular/regular on every slice. -/
theorem extract_slices_for_factor {D : Finset (V × V)} {r L_min L_req M_req q : ℕ}
    {P : S5Params} {ε_req ε_u ε_target : ℝ}
    (S : PrepPackedSetup V D r P L_req M_req ε_req) (t : Fin S.T)
    (hLmin : L_min ≤ L_req)
    (hq : 1 ≤ q) (hq_ub : (q : ℝ) ≤ 95 / (100 * (1 - P.γ))) (hγ1 : P.γ < 1)
    (hε0 : 0 < ε_req) (hε_small : 21 * ε_req ≤ 1 / 100)
    (hM_large : (1 + 2 * (q : ℝ)) ≤ ε_req * (S.M_cl : ℝ))
    (hεu0 : 0 < ε_u) (hεt1 : ε_target ≤ 1)
    (hε_target_le : ε_target ≤ P.epsBal ∧ ε_target ≤ resEpsR P ∧ ε_target ≤ P.εH2)
    (hε_slice : 4 * (q : ℝ) * ε_req ≤ ε_target ∧ 2 * ε_req ≤ ε_target)
    (hε_sum : ε_u + 25 * ε_req ≤ ε_target)
    (hd_min : ε_u ≤ P.β₁ - 25 * ε_req ∧ ε_u ≤ resRho0 P - 25 * ε_req ∧ ε_u ≤ resRho1 P - 25 * ε_req)
    (hd_01 : 0 ≤ P.β₁ ∧ P.β₁ ≤ 1 ∧ 0 ≤ resRho0 P ∧ resRho0 P ≤ 1 ∧ 0 ≤ resRho1 P ∧ resRho1 P ≤ 1)
    {m0 k0 : ℕ}
    (href_exists : ∀ (k m : ℕ), k0 ≤ k → m0 ≤ m → k ≤ m → (2 * q) ∣ m →
      Fintype.card V ≤ 2 * k * m →
      ∀ (P0 : EqualPartition V k m) (Gs : Fin 6 → Finset (V × V)),
        ∃ P' : EqualPartition V (k * (2 * q)) (m / (2 * q)),
          IsUniformRefinementFamily ε_u (2 * q) 6 P0 P' Gs)
    (hk0 : k0 ≤ S.k)
    (hm0 : m0 ≤ 2 * q * trimHalfSize S.M_cl ε_req q)
    (hkm : S.k ≤ 2 * q * trimHalfSize S.M_cl ε_req q) :
    let m := 2 * trimHalfSize S.M_cl ε_req q
    ∃ slices : Fin q × Fin q → FullPrepSlice V D m L_min P,
      (∀ p₁ p₂, p₁ ≠ p₂ → Disjoint (slices p₁).G (slices p₂).G) ∧
      (∀ p, (slices p).G ⊆ S.G_fac t) ∧
      (∀ p (j : Fin (slices p).k) (b₁ b₂ : Fin 2),
        IsSuperregular (resEpsR P) (resRho0 P) S.H0p
          ((slices p).cl2 j b₁) ((slices p).cl2 ((slices p).σ j) b₂)) ∧
      (∀ p (j : Fin (slices p).k) (b₁ b₂ : Fin 2),
        IsSuperregular (resEpsR P) (resRho0 P) S.H0m
          ((slices p).cl2 j b₁) ((slices p).cl2 ((slices p).σ j) b₂)) ∧
      (∀ p (j : Fin (slices p).k),
        IsSuperregular (resEpsR P) (resRho1 P) S.H1p
          ((slices p).cl j) ((slices p).cl ((slices p).σ j))) ∧
      (∀ p (j : Fin (slices p).k),
        IsSuperregular (resEpsR P) (resRho1 P) S.H1m
          ((slices p).cl j) ((slices p).cl ((slices p).σ j))) ∧
      (∀ p (j j' : Fin (slices p).k), (j, j') ∈ (slices p).R_red → ∀ b₁ b₂ : Fin 2,
        IsEpsDRegular P.εH2 P.dH2 S.H2
          ((slices p).cl2 j b₁) ((slices p).cl2 j' b₂)) := by
  classical
  set h := trimHalfSize S.M_cl ε_req q
  set M_trim := 2 * q * h
  set m := 2 * h
  have htb := trimHalfSize_bounds hq hε0 hε_small hM_large
  have h2q_pos : 0 < 2 * q := by omega
  have hcardV_le : Fintype.card V ≤ 2 * S.k * M_trim := by
    have hcov : (98 / 100 : ℝ) * (Fintype.card V : ℝ) ≤ (S.k : ℝ) * (S.M_cl : ℝ) := by
      simpa [Nat.cast_mul] using S.hcover_large
    have h99 : (99 / 100 : ℝ) * (S.M_cl : ℝ) ≤ (M_trim : ℝ) := htb.2.1
    have hk_nn : (0 : ℝ) ≤ (S.k : ℝ) := by positivity
    have hk99 : (99 / 100 : ℝ) * ((S.k : ℝ) * (S.M_cl : ℝ)) ≤ (S.k : ℝ) * (M_trim : ℝ) := by
      have := mul_le_mul_of_nonneg_left h99 hk_nn
      linarith
    have hV_r : (Fintype.card V : ℝ) ≤ ((2 * S.k * M_trim : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hV_r
  obtain ⟨P_trim, hPtrim_sub, hPtrim_out, hPtrim_in⟩ :=
    trim_clusters_for_factor S t hq hε0 hε_small hM_large hd_01
  let Gs : Fin 6 → Finset (V × V) := ![S.G_fac t, S.H0p, S.H0m, S.H1p, S.H1m, S.H2]
  obtain ⟨P', hUref⟩ := href_exists S.k M_trim hk0 hm0 hkm ⟨h, rfl⟩ hcardV_le P_trim Gs
  have hdiv_h : M_trim / (2 * q) = h := Nat.mul_div_cancel_left h h2q_pos
  have hsub_idx : ∀ j : Fin S.k,
      ∃ sub : Fin q → Fin 2 → Fin (S.k * (2 * q)),
        (∀ c₁ c₂ b₁ b₂, sub c₁ b₁ = sub c₂ b₂ → c₁ = c₂ ∧ b₁ = b₂) ∧
        (∀ c b, P'.cl (sub c b) ⊆ P_trim.cl j) := by
    intro j
    have hcard_f : (Finset.univ.filter (fun i' : Fin (S.k * (2 * q)) => P'.cl i' ⊆ P_trim.cl j)).card = 2 * q :=
      hUref.1.2.2.2.2 j
    let e1 := (Finset.univ.filter (fun i' : Fin (S.k * (2 * q)) => P'.cl i' ⊆ P_trim.cl j)).equivFinOfCardEq hcard_f
    let sub : Fin q → Fin 2 → Fin (S.k * (2 * q)) := fun c b =>
      (e1.symm ⟨2 * c.1 + b.1, by omega⟩).1
    refine ⟨sub, ?_, ?_⟩
    · intro c₁ c₂ b₁ b₂ heq
      have hsub_eq : e1.symm ⟨2 * c₁.1 + b₁.1, by omega⟩ = e1.symm ⟨2 * c₂.1 + b₂.1, by omega⟩ :=
        Subtype.ext heq
      have hfin : (⟨2 * c₁.1 + b₁.1, by omega⟩ : Fin (2 * q)) = ⟨2 * c₂.1 + b₂.1, by omega⟩ :=
        e1.symm.injective hsub_eq
      have hval : 2 * c₁.1 + b₁.1 = 2 * c₂.1 + b₂.1 := congrArg Fin.val hfin
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · intro c b
      exact (Finset.mem_filter.mp (e1.symm ⟨2 * c.1 + b.1, by omega⟩).2).2
  choose sub hsub_inj hsub_sub using hsub_idx
  let cl2_all (j : Fin S.k) (c : Fin q) (b : Fin 2) : Finset V := P'.cl (sub j c b)
  let block (j : Fin S.k) (c : Fin q) : Finset V := cl2_all j c 0 ∪ cl2_all j c 1
  have hP'_disj : ∀ i₁ i₂ : Fin (S.k * (2 * q)), i₁ ≠ i₂ → Disjoint (P'.cl i₁) (P'.cl i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact hne (Option.some.inj (hv1.symm.trans hv2))
  have hcl2_card : ∀ j c b, (cl2_all j c b).card = h := by
    intro j c b; exact (P'.hcard (sub j c b)).trans hdiv_h
  have hcl2_disj : ∀ j c, Disjoint (cl2_all j c 0) (cl2_all j c 1) := by
    intro j c
    apply hP'_disj
    intro heq
    exact absurd (hsub_inj j c c 0 1 heq).2 (by decide)
  have hblock_card : ∀ j c, (block j c).card = m := by
    intro j c
    rw [Finset.card_union_of_disjoint (hcl2_disj j c), hcl2_card, hcl2_card]
    dsimp only [m]; omega
  have hblock_sub_cl0 : ∀ j c, block j c ⊆ S.cl0 j := fun j c =>
    Finset.union_subset ((hsub_sub j c 0).trans (hPtrim_sub j))
      ((hsub_sub j c 1).trans (hPtrim_sub j))
  have hblock_disj_c : ∀ j c₁ c₂, c₁ ≠ c₂ → Disjoint (block j c₁) (block j c₂) := by
    intro j c₁ c₂ hne
    have hd : ∀ b₁ b₂ : Fin 2, Disjoint (cl2_all j c₁ b₁) (cl2_all j c₂ b₂) := fun b₁ b₂ =>
      hP'_disj _ _ (fun heq => hne (hsub_inj j c₁ c₂ b₁ b₂ heq).1)
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hd 0 0, hd 0 1⟩,
       Finset.disjoint_union_right.mpr ⟨hd 1 0, hd 1 1⟩⟩
  have hMtrim_r : (M_trim : ℝ) = 2 * (q : ℝ) * (h : ℝ) := by
    dsimp only [M_trim]; push_cast; ring
  have hh_ge : (99 / 100 : ℝ) * (S.M_cl : ℝ) ≤ 2 * (q : ℝ) * (h : ℝ) := by
    linarith [htb.2.1]
  have hreg_h : S.ε_reg * (S.M_cl : ℝ) ≤ ε_target * (h : ℝ) := by
    have hMcl_r : (0 : ℝ) ≤ (S.M_cl : ℝ) := by positivity
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have h2 : 4 * (q : ℝ) * S.ε_reg ≤ ε_target := by
      have := mul_le_mul_of_nonneg_left S.hε_le (show (0 : ℝ) ≤ 4 * (q : ℝ) by positivity)
      linarith [hε_slice.1]
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (h : ℝ) by positivity)
    have h4 := mul_le_mul_of_nonneg_left hh_ge (show (0 : ℝ) ≤ S.ε_reg by linarith [S.hε_pos])
    have h5 : (0 : ℝ) ≤ S.ε_reg * (S.M_cl : ℝ) := mul_nonneg (le_of_lt S.hε_pos) hMcl_r
    ring_nf at h3 h4 ⊢
    linarith
  have hreg_h1 : S.ε_reg * (S.M_cl : ℝ) ≤ (h : ℝ) := by
    have hh_nn : (0 : ℝ) ≤ (h : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_right hεt1 hh_nn
    linarith [hreg_h]
  have hreg_cl2 : ∀ (H : Finset (V × V)) (d : ℝ) (j j' : Fin S.k),
      IsEpsDRegular S.ε_reg d H (S.cl0 j) (S.cl0 j') →
      ∀ c c' b b', IsEpsDRegular ε_target d H (cl2_all j c b) (cl2_all j' c' b') := by
    intro H d j j' hreg c c' b b'
    apply isEpsDRegular_of_subclusters hreg
      ((hsub_sub j c b).trans (hPtrim_sub j))
      ((hsub_sub j' c' b').trans (hPtrim_sub j'))
      (by linarith [S.hε_le, hε_slice.2])
    · rw [S.hcl0_card, hcl2_card]; exact hreg_h1
    · rw [S.hcl0_card, hcl2_card]; exact hreg_h1
    · rw [S.hcl0_card, hcl2_card]; exact hreg_h
    · rw [S.hcl0_card, hcl2_card]; exact hreg_h
  have hreg_block : ∀ (H : Finset (V × V)) (d : ℝ) (j j' : Fin S.k),
      IsEpsDRegular S.ε_reg d H (S.cl0 j) (S.cl0 j') →
      ∀ c c', IsEpsDRegular ε_target d H (block j c) (block j' c') := by
    intro H d j j' hreg c c'
    have hm_r : (m : ℝ) = 2 * (h : ℝ) := by dsimp only [m]; push_cast; ring
    have hh_nn : (0 : ℝ) ≤ (h : ℝ) := by positivity
    have hεt_nn : (0 : ℝ) ≤ ε_target := by linarith [S.hε_pos, S.hε_le, hε_slice.2]
    have hεh_nn : 0 ≤ ε_target * (h : ℝ) := mul_nonneg hεt_nn hh_nn
    apply isEpsDRegular_of_subclusters hreg
      (hblock_sub_cl0 j c) (hblock_sub_cl0 j' c')
      (by linarith [S.hε_le, hε_slice.2])
    · rw [S.hcl0_card, hblock_card, hm_r]; linarith
    · rw [S.hcl0_card, hblock_card, hm_r]; linarith
    · rw [S.hcl0_card, hblock_card, hm_r]; linarith [hreg_h, hεh_nn]
    · rw [S.hcl0_card, hblock_card, hm_r]; linarith [hreg_h, hεh_nn]
  have hsup_cl2_G : ∀ j c c' b b',
      IsSuperregular ε_target P.β₁ (S.G_fac t) (cl2_all j c b) (cl2_all (S.σ t j) c' b') := fun j c c' b b' =>
    isSuperregular_of_uniformRef (hreg_cl2 _ _ j (S.σ t j) (S.hGfac_reg t j) c c' b b')
      (hUref.2 0) (hsub_sub j c b) (hsub_sub (S.σ t j) c' b') h2q_pos ⟨h, rfl⟩
      hεu0 hε_sum hd_min.1 (fun a ha => (hPtrim_out j a ha).1) (fun x hx => (hPtrim_in j x hx).1)
  have hsup_cl2_H0p : ∀ j c c' b b',
      IsSuperregular ε_target (resRho0 P) S.H0p (cl2_all j c b) (cl2_all (S.σ t j) c' b') := fun j c c' b b' =>
    isSuperregular_of_uniformRef (hreg_cl2 _ _ j (S.σ t j) (S.hH0p_reg _ _ (S.hσ_R t j)) c c' b b')
      (hUref.2 1) (hsub_sub j c b) (hsub_sub (S.σ t j) c' b') h2q_pos ⟨h, rfl⟩
      hεu0 hε_sum hd_min.2.1 (fun a ha => (hPtrim_out j a ha).2.1) (fun x hx => (hPtrim_in j x hx).2.1)
  have hsup_cl2_H0m : ∀ j c c' b b',
      IsSuperregular ε_target (resRho0 P) S.H0m (cl2_all j c b) (cl2_all (S.σ t j) c' b') := fun j c c' b b' =>
    isSuperregular_of_uniformRef (hreg_cl2 _ _ j (S.σ t j) (S.hH0m_reg _ _ (S.hσ_R t j)) c c' b b')
      (hUref.2 2) (hsub_sub j c b) (hsub_sub (S.σ t j) c' b') h2q_pos ⟨h, rfl⟩
      hεu0 hε_sum hd_min.2.1 (fun a ha => (hPtrim_out j a ha).2.2.1) (fun x hx => (hPtrim_in j x hx).2.2.1)
  have hsup_cl2_H1p : ∀ j c c' b b',
      IsSuperregular ε_target (resRho1 P) S.H1p (cl2_all j c b) (cl2_all (S.σ t j) c' b') := fun j c c' b b' =>
    isSuperregular_of_uniformRef (hreg_cl2 _ _ j (S.σ t j) (S.hH1p_reg _ _ (S.hσ_R t j)) c c' b b')
      (hUref.2 3) (hsub_sub j c b) (hsub_sub (S.σ t j) c' b') h2q_pos ⟨h, rfl⟩
      hεu0 hε_sum hd_min.2.2 (fun a ha => (hPtrim_out j a ha).2.2.2.1) (fun x hx => (hPtrim_in j x hx).2.2.2.1)
  have hsup_cl2_H1m : ∀ j c c' b b',
      IsSuperregular ε_target (resRho1 P) S.H1m (cl2_all j c b) (cl2_all (S.σ t j) c' b') := fun j c c' b b' =>
    isSuperregular_of_uniformRef (hreg_cl2 _ _ j (S.σ t j) (S.hH1m_reg _ _ (S.hσ_R t j)) c c' b b')
      (hUref.2 4) (hsub_sub j c b) (hsub_sub (S.σ t j) c' b') h2q_pos ⟨h, rfl⟩
      hεu0 hε_sum hd_min.2.2 (fun a ha => (hPtrim_out j a ha).2.2.2.2) (fun x hx => (hPtrim_in j x hx).2.2.2.2)
  have hqpos : 0 < q := by omega
  let mkSlice (p : Fin q × Fin q) : FullPrepSlice V D m L_min P :=
    let f := sliceColor hqpos (S.σ t) p
    let cl_p : Fin S.k → Finset V := fun j => block j (f j)
    let cl2_p : Fin S.k → Fin 2 → Finset V := fun j b => cl2_all j (f j) b
    let exc_p : Finset V := Finset.univ.filter (fun v => ∀ j : Fin S.k, v ∉ cl_p j)
    let G_p : Finset (V × V) :=
      (S.G_fac t).filter (fun e => ∃ j : Fin S.k, e.1 ∈ cl_p j ∧ e.2 ∈ cl_p (S.σ t j))
    { k := S.k
      hk3 := S.hk3
      hk_min := le_trans hLmin S.hk_min
      cl := cl_p
      σ := S.σ t
      hσ := fun j heq => S.hRred_loop (j, S.σ t j) (S.hσ_R t j) heq.symm
      hcyc := S.hσ_cyc t
      hcard := fun j => hblock_card j (f j)
      hdisj := fun j j' hne =>
        Disjoint.mono (hblock_sub_cl0 j (f j)) (hblock_sub_cl0 j' (f j'))
          (S.hcl0_disj j j' hne)
      exc := exc_p
      hcover := fun v => by simp [exc_p]
      hexc_small := by
        have hbi_eq : Finset.univ.biUnion cl_p = Finset.univ \ exc_p := by
          ext v; simp [exc_p]
        have hbi_card : (Finset.univ.biUnion cl_p).card = S.k * m := by
          rw [Finset.card_biUnion]
          · simp [cl_p, hblock_card]
          · intro j _ j' _ hne
            exact Disjoint.mono (hblock_sub_cl0 j (f j)) (hblock_sub_cl0 j' (f j'))
              (S.hcl0_disj j j' hne)
        have hexc_add : exc_p.card + (Finset.univ.biUnion cl_p).card = Fintype.card V := by
          rw [hbi_eq, add_comm, Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ]
          exact Nat.sub_add_cancel (Finset.card_le_univ _)
        have hexc_r : (exc_p.card : ℝ) = (Fintype.card V : ℝ) - ((S.k * m : ℕ) : ℝ) := by
          have : (exc_p.card : ℝ) + ((S.k * m : ℕ) : ℝ) = (Fintype.card V : ℝ) := by
            rw [← hbi_card]; exact_mod_cast hexc_add
          linarith
        rw [hexc_r]
        have hkm_q : (q : ℝ) * ((S.k * m : ℕ) : ℝ) = (S.k : ℝ) * (M_trim : ℝ) := by
          dsimp only [M_trim, m]; push_cast; ring
        have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        have h1mg_pos : 0 < 1 - P.γ := by linarith
        have hq_le : (q : ℝ) * (1 - P.γ) ≤ 95 / 100 := by
          have h := (le_div_iff₀ (show (0 : ℝ) < 100 * (1 - P.γ) by positivity)).mp hq_ub
          linarith
        have hcov : (98 / 100 : ℝ) * (Fintype.card V : ℝ) ≤ (S.k : ℝ) * (S.M_cl : ℝ) := by
          simpa [Nat.cast_mul] using S.hcover_large
        have hkm_ge : (99 / 100 : ℝ) * (98 / 100 : ℝ) * (Fintype.card V : ℝ) ≤
            (q : ℝ) * ((S.k * m : ℕ) : ℝ) := by
          rw [hkm_q]
          have hk_nn : (0 : ℝ) ≤ (S.k : ℝ) := by positivity
          have hk99 := mul_le_mul_of_nonneg_left htb.2.1 hk_nn
          linarith
        have hV_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := by positivity
        have hqV : (q : ℝ) * ((1 - P.γ) * (Fintype.card V : ℝ)) ≤ (q : ℝ) * ((S.k * m : ℕ) : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hq_le hV_nn
          linarith
        have hdiv : (1 - P.γ) * (Fintype.card V : ℝ) ≤ ((S.k * m : ℕ) : ℝ) :=
          le_of_mul_le_mul_left hqV hq_pos_r
        linarith
      G := G_p
      hGsub := (Finset.filter_subset _ _).trans (S.hGfac_sub t)
      hNonred := fun a ha => (Finset.mem_filter.mp ha).2
      hSup := fun j => by
        apply isSuperregular_mono hε_target_le.1
        apply isSuperregular_of_pairArcCard_eq (H := S.G_fac t)
        · intro X Y hX hY
          unfold pairArcCard
          congr 1; ext e; simp only [G_p, Finset.mem_filter]
          constructor
          · rintro ⟨⟨he, _⟩, h1, h2⟩; exact ⟨he, h1, h2⟩
          · rintro ⟨he, h1, h2⟩; exact ⟨⟨he, j, hX h1, hY h2⟩, h1, h2⟩
        · exact isSuperregular_union_halves (hcl2_disj j (f j)) (hcl2_disj (S.σ t j) (f (S.σ t j)))
            (hreg_block _ _ j (S.σ t j) (S.hGfac_reg t j) (f j) (f (S.σ t j)))
            (hsup_cl2_G j (f j) (f (S.σ t j)) 0 0) (hsup_cl2_G j (f j) (f (S.σ t j)) 0 1)
            (hsup_cl2_G j (f j) (f (S.σ t j)) 1 0) (hsup_cl2_G j (f j) (f (S.σ t j)) 1 1)
      cl2 := cl2_p
      hcl2card := fun j b => by rw [hcl2_card j (f j) b]; dsimp only [m]; omega
      hcl2disj := fun j => hcl2_disj j (f j)
      hcl2cover := fun j => rfl
      R_red := S.R_red
      hRred_loop := S.hRred_loop
      hRred_exp := S.hRred_exp
      hRred_deg := S.hRred_deg }
  refine ⟨mkSlice, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p₁ p₂ hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases (Finset.mem_filter.mp he1).2 with ⟨j₁, hj1a, hj1b⟩
    rcases (Finset.mem_filter.mp he2).2 with ⟨j₂, hj2a, hj2b⟩
    have hj_eq : j₁ = j₂ := by
      by_contra hjne
      exact Finset.disjoint_left.mp (S.hcl0_disj j₁ j₂ hjne)
        (hblock_sub_cl0 j₁ _ hj1a) (hblock_sub_cl0 j₂ _ hj2a)
    subst hj_eq
    have hc1 : sliceColor hqpos (S.σ t) p₁ j₁ = sliceColor hqpos (S.σ t) p₂ j₁ := by
      by_contra hcne
      exact Finset.disjoint_left.mp (hblock_disj_c j₁ _ _ hcne) hj1a hj2a
    have hc2 : sliceColor hqpos (S.σ t) p₁ (S.σ t j₁) = sliceColor hqpos (S.σ t) p₂ (S.σ t j₁) := by
      by_contra hcne
      exact Finset.disjoint_left.mp (hblock_disj_c (S.σ t j₁) _ _ hcne) hj1b hj2b
    exact hne (sliceColor_pair_injective hqpos (S.σ t) (S.hσ_cyc t) j₁ (Prod.ext hc1 hc2))
  · intro p; exact Finset.filter_subset _ _
  · intro p j b₁ b₂; exact isSuperregular_mono hε_target_le.2.1 (hsup_cl2_H0p j _ _ b₁ b₂)
  · intro p j b₁ b₂; exact isSuperregular_mono hε_target_le.2.1 (hsup_cl2_H0m j _ _ b₁ b₂)
  · intro p j
    exact isSuperregular_mono hε_target_le.2.1
      (isSuperregular_union_halves (hcl2_disj j _) (hcl2_disj (S.σ t j) _)
        (hreg_block _ _ j (S.σ t j) (S.hH1p_reg _ _ (S.hσ_R t j)) _ _)
        (hsup_cl2_H1p j _ _ 0 0) (hsup_cl2_H1p j _ _ 0 1)
        (hsup_cl2_H1p j _ _ 1 0) (hsup_cl2_H1p j _ _ 1 1))
  · intro p j
    exact isSuperregular_mono hε_target_le.2.1
      (isSuperregular_union_halves (hcl2_disj j _) (hcl2_disj (S.σ t j) _)
        (hreg_block _ _ j (S.σ t j) (S.hH1m_reg _ _ (S.hσ_R t j)) _ _)
        (hsup_cl2_H1m j _ _ 0 0) (hsup_cl2_H1m j _ _ 0 1)
        (hsup_cl2_H1m j _ _ 1 0) (hsup_cl2_H1m j _ _ 1 1))
  · intro p j j' hjj' b₁ b₂
    exact isEpsDRegular_mono hε_target_le.2.2
      (hreg_cl2 _ _ j j' (S.hH2_reg j j' hjj') _ _ b₁ b₂)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.Refine
