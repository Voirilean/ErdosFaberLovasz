import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardCycleAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.LayerBuild

/-!
# `EFL_CORE_HARD_CYCLE_ONE` — Main Assembly

Proves `SingleParityCycleAbsorberStatement` by partitioning the cyclic blow-up
clusters `Fin L` into `K` balanced contiguous intervals `I_0, ..., I_{K-1}`,
iteratively constructing `K` arc-disjoint layer absorbers `P_0, ..., P_{K-1}`
via `build_layer_absorber`, and setting `P = ⋃_k P_k`.

Every 1-regular pure cyclic blow-up `F ⊆ D` disjoint from `P` splits into `K`
arc-disjoint pieces `F_k` supported on `I_k`, each absorbed by `P_k` into
`3 * T + 1` directed Hamilton cycles, yielding `K * (3 * T + 1) = c + 1`
edge-disjoint directed Hamilton cycles decomposing `P ∪ F`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardCycleAux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.SwitchAlgebra
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.ReducedWalk
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.HamiltonClose
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.PathSwitch
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.LayerBuild

section MainHelpers

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `IsSuperregularBlowupSetup` is monotone in the regularity parameter `ε`. -/
private lemma isSuperregularBlowupSetup_mono_eps
    {α ν τ ε ε0 d : ℝ} {L m : ℕ} {hL : 0 < L}
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)}
    (hε : ε ≤ ε0)
    (hsetup : IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R) :
    IsSuperregularBlowupSetup α ν τ ε0 d L m hL D V0 Vc R := by
  refine ⟨hsetup.1, hsetup.2.1, hsetup.2.2.1, hsetup.2.2.2.1, ?_,
    hsetup.2.2.2.2.2.1, hsetup.2.2.2.2.2.2.1, hsetup.2.2.2.2.2.2.2.1,
    hsetup.2.2.2.2.2.2.2.2.1, ?_, hsetup.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · have hV0 := hsetup.2.2.2.2.1
    have hnn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    nlinarith
  · intro p hp
    rcases hsetup.2.2.2.2.2.2.2.2.2.1 p hp with ⟨hreg, hdens⟩
    refine ⟨?_, hdens⟩
    intro X Y hX hY hXc hYc
    have hnn1 : (0 : ℝ) ≤ ((Vc p.1).card : ℝ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ ((Vc p.2).card : ℝ) := Nat.cast_nonneg _
    exact (hreg X Y hX hY (by nlinarith) (by nlinarith)).trans hε
  · intro i a ha
    have h := hsetup.2.2.2.2.2.2.2.2.2.2.2.1 i a ha
    have hnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    nlinarith
  · intro i b hb
    have h := hsetup.2.2.2.2.2.2.2.2.2.2.2.2 i b hb
    have hnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Balanced interval start index in `0..L` for partitioning `L` into `K` intervals. -/
private def partStart (L K k : ℕ) : ℕ := k * (L / K) + min k (L % K)

/-- Balanced interval length for partitioning `L` into `K` intervals. -/
private def partLen (L K k : ℕ) : ℕ := L / K + if k < L % K then 1 else 0

private lemma partStart_zero (L K : ℕ) : partStart L K 0 = 0 := by
  simp [partStart]

private lemma partStart_succ (L K k : ℕ) :
    partStart L K (k + 1) = partStart L K k + partLen L K k := by
  unfold partStart partLen
  split_ifs with h
  · have h1 : min k (L % K) = k := min_eq_left (le_of_lt h)
    have h2 : min (k + 1) (L % K) = k + 1 := min_eq_left h
    rw [h1, h2]; ring
  · have h1 : min k (L % K) = L % K := min_eq_right (le_of_not_lt h)
    have h2 : min (k + 1) (L % K) = L % K := min_eq_right (by omega)
    rw [h1, h2]; ring

private lemma partStart_end {L K : ℕ} (hK : 0 < K) : partStart L K K = L := by
  unfold partStart
  have hmod : L % K < K := Nat.mod_lt L hK
  rw [min_eq_right (le_of_lt hmod)]
  have hdiv := Nat.div_add_mod L K
  linarith

private lemma partStart_mono {L K : ℕ} {a b : ℕ} (h : a ≤ b) :
    partStart L K a ≤ partStart L K b := by
  unfold partStart
  have h1 : a * (L / K) ≤ b * (L / K) := Nat.mul_le_mul_right _ h
  have h2 : min a (L % K) ≤ min b (L % K) := min_le_min h le_rfl
  omega

private lemma exists_unique_part {L K : ℕ} (hK : 0 < K) (i : ℕ) (hi : i < L) :
    ∃ k : Fin K, partStart L K k.1 ≤ i ∧ i < partStart L K (k.1 + 1) := by
  have hex : ∀ m : ℕ, m ≤ K → i < partStart L K m →
      ∃ k : Fin K, k.1 < m ∧ partStart L K k.1 ≤ i ∧ i < partStart L K (k.1 + 1) := by
    intro m
    induction m with
    | zero => intro _ h; rw [partStart_zero] at h; omega
    | succ m ih =>
      intro hm hlt
      by_cases hprev : i < partStart L K m
      · rcases ih (by omega) hprev with ⟨k, hkm, hk1, hk2⟩
        exact ⟨k, by omega, hk1, hk2⟩
      · exact ⟨⟨m, by omega⟩, Nat.lt_succ_self m, le_of_not_lt hprev, hlt⟩
  rcases hex K le_rfl (by rwa [partStart_end hK]) with ⟨k, _, hk1, hk2⟩
  exact ⟨k, hk1, hk2⟩

private lemma part_unique {L K : ℕ} {k1 k2 : Fin K} {i : ℕ}
    (h1a : partStart L K k1.1 ≤ i) (h1b : i < partStart L K (k1.1 + 1))
    (h2a : partStart L K k2.1 ≤ i) (h2b : i < partStart L K (k2.1 + 1)) :
    k1 = k2 := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : partStart L K (k1.1 + 1) ≤ partStart L K k2.1 := partStart_mono (by omega)
    omega
  · have hle : partStart L K (k2.1 + 1) ≤ partStart L K k1.1 := partStart_mono (by omega)
    omega

/-- Summing a function on `Fin K` that equals `a` at one index `k0` and `a + 1` elsewhere. -/
private lemma sum_fin_one_less {K : ℕ} (k0 : Fin K) (a : ℕ) (f : Fin K → ℕ)
    (h0 : f k0 = a) (hother : ∀ k : Fin K, k ≠ k0 → f k = a + 1) :
    ∑ k : Fin K, f k = K * (a + 1) - 1 := by
  have h1 : (∑ k : Fin K, f k) + 1 = ∑ _k : Fin K, (a + 1) := by
    have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ k0)
    have hsplit2 := Finset.add_sum_erase Finset.univ (fun _ : Fin K => a + 1) (Finset.mem_univ k0)
    have heq : ∑ k ∈ Finset.univ.erase k0, f k = ∑ _k ∈ Finset.univ.erase k0, (a + 1) :=
      Finset.sum_congr rfl fun k hk => hother k (Finset.mem_erase.mp hk).1
    dsimp only at hsplit2
    rw [h0, heq] at hsplit
    omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  omega

/-- Combining `K` pairwise disjoint Hamilton decompositions of size `t` yields a
Hamilton decomposition of size `K * t`. -/
private lemma hasDirHamiltonDecomposition_biUnion {K t : ℕ}
    {G : Fin K → Finset (V × V)}
    (hdisj : ∀ k1 k2 : Fin K, k1 ≠ k2 → Disjoint (G k1) (G k2))
    (hdecomp : ∀ k : Fin K, HasDirHamiltonDecomposition (G k) t) :
    HasDirHamiltonDecomposition (Finset.univ.biUnion G) (K * t) := by
  choose C hCHC hCdisj hCunion using hdecomp
  let e : Fin (K * t) ≃ Fin K × Fin t := finProdFinEquiv.symm
  let C_all : Fin (K * t) → Finset (V × V) := fun idx => C (e idx).1 (e idx).2
  refine ⟨C_all, ?_, ?_, ?_⟩
  · intro idx
    have h := hCHC (e idx).1 (e idx).2
    refine ⟨h.1, h.2.1.trans (Finset.subset_biUnion_of_mem G (Finset.mem_univ _)), h.2.2⟩
  · intro idx1 idx2 hne
    have hne' : e idx1 ≠ e idx2 := fun hEq => hne (e.injective hEq)
    by_cases hk : (e idx1).1 = (e idx2).1
    · have hj : (e idx1).2 ≠ (e idx2).2 := fun hEq => hne' (Prod.ext hk hEq)
      dsimp only [C_all]
      rw [← hk]
      exact hCdisj (e idx1).1 (e idx1).2 (e idx2).2 (by simpa [hk] using hj)
    · exact Disjoint.mono (hCHC (e idx1).1 (e idx1).2).2.1 (hCHC (e idx2).1 (e idx2).2).2.1
        (hdisj _ _ hk)
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨idx, hx⟩
      exact ⟨(e idx).1, (hCHC (e idx).1 (e idx).2).2.1 hx⟩
    · rintro ⟨k, hx⟩
      rw [← hCunion k, Finset.mem_biUnion] at hx
      rcases hx with ⟨j, _, hxj⟩
      refine ⟨e.symm (k, j), ?_⟩
      dsimp only [C_all]
      simpa using hxj

end MainHelpers

set_option maxHeartbeats 4000000 in
/-- **Main Theorem (`EFL_CORE_HARD_CYCLE_ONE`)**:
Single-layer parity-extended cycle absorber for 1-regular pure cyclic blow-ups
(Kühn–Osthus §10). -/
theorem single_parity_cycle_absorber : SingleParityCycleAbsorberStatement := by
  intro α hα hα1 τ hτ hτα hτ6 ν hν hντ δ0 hδ0 hδ01 d hd hd1
  -- Pure constants independent of `L1`
  let γ : ℝ := min (min α d) (mergeEps d / 8)
  have hme_pos : 0 < mergeEps d := by unfold mergeEps; positivity
  have hγ_pos : 0 < γ := lt_min (lt_min hα hd) (by linarith)
  have hγ_le_α : γ ≤ α := (min_le_left _ _).trans (min_le_left _ _)
  have hγ_le_d : γ ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have hγ_out : γ ≤ mergeEps d / 8 := min_le_right _ _
  let q_coeff : ℝ := min (d * d / 16) (γ / 40)
  have hqc_pos : 0 < q_coeff := lt_min (by positivity) (by linarith)
  let N_half : ℕ := Nat.ceil (2 / q_coeff)
  have hNh_pos : 1 ≤ N_half := by
    have h1 : (0 : ℝ) < 2 / q_coeff := by positivity
    have h2 : (2 / q_coeff : ℝ) ≤ (N_half : ℝ) := Nat.le_ceil _
    have h3 : (0 : ℝ) < (N_half : ℝ) := lt_of_lt_of_le h1 h2
    exact_mod_cast h3
  let T : ℕ := 2 * N_half + 2
  let K : ℕ := max 2 (Nat.ceil (6 / ν))
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK_ge : 6 / ν ≤ (K : ℝ) := (Nat.le_ceil (6 / ν)).trans (by exact_mod_cast le_max_right 2 (Nat.ceil (6 / ν)))
  let c : ℕ := K * (3 * T + 1) - 1
  have hc_pos : 1 ≤ c := by
    have : 2 * 1 ≤ K * (3 * T + 1) := Nat.mul_le_mul hK2 (by omega)
    omega
  have hc1 : c + 1 = K * (3 * T + 1) := by
    have : 1 ≤ K * (3 * T + 1) := by
      have : 2 * 1 ≤ K * (3 * T + 1) := Nat.mul_le_mul hK2 (by omega)
      omega
    omega
  let ε0 : ℝ := min (min (1 / 2) (δ0 / 4))
    (min (min (ν * γ / (1024 * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ))) (d * d * d / 192))
      (mergeEps d / 128))
  have hε0_pos : 0 < ε0 := by
    have hden : (0 : ℝ) < (1024 * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ)) := by positivity
    exact lt_min (lt_min (by norm_num) (by linarith))
      (lt_min (lt_min (div_pos (mul_pos hν hγ_pos) hden) (by positivity)) (by linarith))
  have hε0_half : ε0 ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε0_lt1 : ε0 < 1 := by linarith
  have hε0_δ0 : ε0 ≤ δ0 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hε0_small : ε0 ≤ ν * γ / (1024 * ((Nat.ceil (12 / ν) + 5 : ℕ) : ℝ)) :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hε0_cube : 24 * ε0 ≤ d * d * d / 8 := by
    have h1 : ε0 ≤ d * d * d / 192 :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    linarith
  have hε0_out : ε0 ≤ mergeEps d / 128 := (min_le_right _ _).trans (min_le_right _ _)
  let L0 : ℕ := max 7 (max (Nat.ceil (12 * ((T + 1 : ℕ) : ℝ) / ν) + 1) (2 * K + T + 2))
  have hL0_7 : 7 ≤ L0 := le_max_left _ _
  refine ⟨L0, hL0_7, ε0, hε0_pos, hε0_lt1, hε0_δ0, c, hc_pos, ?_⟩
  intro L1 hL0L1
  let η_cap : ℝ := min (ε0 * ε0) (min ((mergeEps d) * (mergeEps d) / 16) (d / 16))
  have hηcap_pos : 0 < η_cap := lt_min (mul_pos hε0_pos hε0_pos) (lt_min (by positivity) (by linarith))
  let η1 : ℝ := min (min (δ0 / 4) (α / 8)) (η_cap / 2)
  have hη1_pos : 0 < η1 := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hη1_δ0 : η1 ≤ δ0 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη1_α : η1 ≤ α / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hη1_cap : η1 ≤ η_cap / 2 := min_le_right _ _
  let M_req : ℕ := max (Nat.ceil (64 / γ) + 1)
    (max (Nat.ceil (64 / (d * d * d)) + 1)
      (max (2 * mergeM0 hd hd1)
        (max (Nat.ceil (2 / q_coeff) + 1)
          (max (Nat.ceil (480 / γ) + 1)
            (Nat.ceil (2 * ((K * (3 * T + 1) + 3 * T + 4 : ℕ) : ℝ) / η_cap) + 1)))))
  let n0 : ℕ := max 3 (max (2 * L1 * M_req)
    (Nat.ceil (8 * ((K * (3 * T + 1) + 3 * T + 4 : ℕ) : ℝ) / α) + 1))
  refine ⟨η1, hη1_pos, hη1_δ0, n0, le_max_left _ _, ?_⟩
  intro n hn0 V _ _ hcardV D hD_loopless _ r hr hD_reg ε _ hε_le V0 L m Vc R hL0 hLL1 hsetup _ _ Q' hQ'_sub hQ'_deg
  have hL : 0 < L := by omega
  have hL7 : 7 ≤ L := by omega
  have hcardV3 : 3 ≤ Fintype.card V := by omega
  -- Upgrade `hsetup` from `ε` to `ε0`
  have hsetup0 : IsSuperregularBlowupSetup α ν τ ε0 d L m hL D V0 Vc R :=
    isSuperregularBlowupSetup_mono_eps hε_le hsetup
  have hVc_card := hsetup0.2.1
  have hVc_disj := hsetup0.2.2.1
  have hV0_disj := hsetup0.2.2.2.1
  have hV0_card := hsetup0.2.2.2.2.1
  have hcover := hsetup0.2.2.2.2.2.1
  -- Cardinality relation: `n = |V0| + L * m`, hence `n / 2 ≤ L * m ≤ n` and `M_req ≤ m`
  have hunion_V : V0 ∪ Finset.univ.biUnion Vc = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hcover v
  have hdisj_V0_bi : Disjoint V0 (Finset.univ.biUnion Vc) :=
    (Finset.disjoint_biUnion_right (s := V0) (t := Finset.univ) (f := Vc)).mpr fun i _ => hV0_disj i
  have hcard_bi : (Finset.univ.biUnion Vc).card = L * m := by
    rw [Finset.card_biUnion (fun i _ j _ hne => hVc_disj i j hne)]
    simp [hVc_card]
  have hn_eq : n = V0.card + L * m := by
    have h1 : Fintype.card V = (V0 ∪ Finset.univ.biUnion Vc).card := by
      rw [hunion_V, Finset.card_univ]
    rw [Finset.card_union_of_disjoint hdisj_V0_bi, hcard_bi] at h1
    omega
  have hm_le_n : m ≤ n := by
    have h1 : 1 * m ≤ L * m := Nat.mul_le_mul_right m hL
    omega
  have hLm_ge_half : (n : ℝ) / 2 ≤ (L * m : ℕ) := by
    have h1 : (V0.card : ℝ) ≤ (1 / 2) * (n : ℝ) := by
      have hV0' : (V0.card : ℝ) ≤ ε0 * (n : ℝ) := by simpa [hcardV] using hV0_card
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : (n : ℝ) = (V0.card : ℝ) + ((L * m : ℕ) : ℝ) := by exact_mod_cast hn_eq
    linarith
  have hm_ge_Mreq : M_req ≤ m := by
    have h1 : 2 * L1 * M_req ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn0)
    have h2 : (L1 * M_req : ℝ) ≤ (L * m : ℝ) := by
      have h1' : (2 * L1 * M_req : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      have hhalf : (n : ℝ) / 2 ≤ (L : ℝ) * (m : ℝ) := by simpa [Nat.cast_mul] using hLm_ge_half
      linarith
    have h3 : (L * M_req : ℝ) ≤ (L * m : ℝ) := by
      have hL_le : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
      have hM_nn : (0 : ℝ) ≤ (M_req : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have h4 : (M_req : ℝ) ≤ (m : ℝ) := le_of_mul_le_mul_left h3 hL_pos_r
    exact_mod_cast h4
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hsetup0.1
  have hm_γ : 64 / γ ≤ (m : ℝ) := by
    have h1 : Nat.ceil (64 / γ) ≤ M_req := by
      have := le_max_left (Nat.ceil (64 / γ) + 1)
        (max (Nat.ceil (64 / (d * d * d)) + 1)
          (max (2 * mergeM0 hd hd1)
            (max (Nat.ceil (2 / q_coeff) + 1)
              (max (Nat.ceil (480 / γ) + 1)
                (Nat.ceil (2 * ((K * (3 * T + 1) + 3 * T + 4 : ℕ) : ℝ) / η_cap) + 1)))))
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1.trans hm_ge_Mreq)
  have hm_d3 : 64 / (d * d * d) ≤ (m : ℝ) := by
    have h1 : Nat.ceil (64 / (d * d * d)) ≤ M_req := by
      have h' : Nat.ceil (64 / (d * d * d)) + 1 ≤ M_req :=
        (le_max_left _ _).trans (le_max_right _ _)
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1.trans hm_ge_Mreq)
  have hm_merge : 2 * mergeM0 hd hd1 ≤ m := by
    have h1 : 2 * mergeM0 hd hd1 ≤ M_req :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact h1.trans hm_ge_Mreq
  have hm_qc : 2 / q_coeff ≤ (m : ℝ) := by
    have h1 : Nat.ceil (2 / q_coeff) ≤ M_req := by
      have h' : Nat.ceil (2 / q_coeff) + 1 ≤ M_req :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1.trans hm_ge_Mreq)
  have hm_480 : 480 / γ ≤ (m : ℝ) := by
    have h1 : Nat.ceil (480 / γ) ≤ M_req := by
      have h' : Nat.ceil (480 / γ) + 1 ≤ M_req :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1.trans hm_ge_Mreq)
  have hm_η : 2 * ((K * (3 * T + 1) + 3 * T + 4 : ℕ) : ℝ) / η_cap ≤ (m : ℝ) := by
    have h1 : Nat.ceil (2 * ((K * (3 * T + 1) + 3 * T + 4 : ℕ) : ℝ) / η_cap) ≤ M_req := by
      have h' : Nat.ceil (2 * ((K * (3 * T + 1) + 3 * T + 4 : ℕ) : ℝ) / η_cap) + 1 ≤ M_req :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1.trans hm_ge_Mreq)
  have hn_α : 8 * ((K * (3 * T + 1) + 3 * T + 4 : ℕ) : ℝ) / α ≤ (n : ℝ) := by
    have h1 : Nat.ceil (8 * ((K * (3 * T + 1) + 3 * T + 4 : ℕ) : ℝ) / α) ≤ n0 := by
      have h' : Nat.ceil (8 * ((K * (3 * T + 1) + 3 * T + 4 : ℕ) : ℝ) / α) + 1 ≤ n0 :=
        (le_max_right _ _).trans (le_max_right _ _)
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1.trans hn0)
  -- Define `q := ⌊q_coeff * m⌋` and verify all 4 bounds on `q`
  let q : ℕ := Nat.floor (q_coeff * (m : ℝ))
  have hq_ge2_r : (2 : ℝ) ≤ q_coeff * (m : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hm_qc (le_of_lt hqc_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hqc_pos)] at h1
  have hq_pos : 1 ≤ q := by
    have h2 : 2 ≤ q := Nat.le_floor hq_ge2_r
    omega
  have hq_le : (q : ℝ) ≤ q_coeff * (m : ℝ) := Nat.floor_le (by positivity)
  have hq_ge_half : (q_coeff / 2) * (m : ℝ) ≤ (q : ℝ) := by
    have hsub := Nat.sub_one_lt_floor (q_coeff * (m : ℝ))
    linarith
  have hm_cov : m ≤ N_half * q := by
    have hNh : 2 / q_coeff ≤ (N_half : ℝ) := Nat.le_ceil _
    have h1 : (m : ℝ) = (2 / q_coeff) * ((q_coeff / 2) * (m : ℝ)) := by
      field_simp [ne_of_gt hqc_pos]; ring
    have h2 : (2 / q_coeff) * ((q_coeff / 2) * (m : ℝ)) ≤ (N_half : ℝ) * (q : ℝ) :=
      mul_le_mul hNh hq_ge_half (by positivity) (by positivity)
    have h3 : (m : ℝ) ≤ ((N_half * q : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; linarith
    exact_mod_cast h3
  have hq_bd : (4 * q : ℝ) ≤ (d * d / 4) * (m : ℝ) := by
    have h1 : q_coeff ≤ d * d / 16 := min_le_left _ _
    nlinarith
  have hq_cap : (4 * q + 12 : ℝ) ≤ (γ / 8) * (m : ℝ) := by
    have h1 : q_coeff ≤ γ / 40 := min_le_right _ _
    have h2 : (12 : ℝ) ≤ (γ / 40) * (m : ℝ) := by
      have h3 := mul_le_mul_of_nonneg_left hm_480 (le_of_lt hγ_pos)
      rw [mul_div_cancel₀ _ (ne_of_gt hγ_pos)] at h3
      linarith
    nlinarith
  -- Balanced partition of `Fin L` into `K` contiguous intervals `I_k`
  have hK_pos : 0 < K := by omega
  have hK_le_L : K ≤ L := by
    have : 2 * K + T + 2 ≤ L0 := (le_max_right _ _).trans (le_max_right _ _)
    omega
  let a_of : Fin K → Fin L := fun k => ⟨partStart L K k.1, by
    have h1 : partStart L K k.1 + partLen L K k.1 = partStart L K (k.1 + 1) := (partStart_succ L K k.1).symm
    have h2 : partStart L K (k.1 + 1) ≤ partStart L K K := partStart_mono k.2
    have h3 : partStart L K K = L := partStart_end hK_pos
    have h4 : 1 ≤ partLen L K k.1 := by
      unfold partLen; have := Nat.div_pos hK_le_L hK_pos; omega
    omega⟩
  let len_of : Fin K → ℕ := fun k => partLen L K k.1
  let I_of : Fin K → Finset (Fin L) := fun k => (Finset.range (len_of k)).image (cycShift hL (a_of k))
  have hmem_Iof : ∀ (k : Fin K) (i : Fin L),
      i ∈ I_of k ↔ partStart L K k.1 ≤ i.1 ∧ i.1 < partStart L K (k.1 + 1) := by
    intro k i
    simp only [I_of, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have h1 : partStart L K k.1 + s < L := by
        have hsucc := partStart_succ L K k.1
        have hle : partStart L K (k.1 + 1) ≤ L := (partStart_mono k.2).trans (le_of_eq (partStart_end hK_pos))
        dsimp only [len_of] at hs; omega
      have hval : (cycShift hL (a_of k) s).1 = partStart L K k.1 + s := by
        simp only [cycShift, a_of]; exact Nat.mod_eq_of_lt h1
      rw [hval]
      have hsucc := partStart_succ L K k.1
      dsimp only [len_of] at hs; omega
    · rintro ⟨h1, h2⟩
      refine ⟨i.1 - partStart L K k.1, ?_, ?_⟩
      · have hsucc := partStart_succ L K k.1; dsimp only [len_of]; omega
      · apply Fin.ext; simp only [cycShift, a_of]
        have hsum : partStart L K k.1 + (i.1 - partStart L K k.1) = i.1 := by omega
        rw [hsum, Nat.mod_eq_of_lt i.2]
  have hIof_disj : ∀ k1 k2 : Fin K, k1 ≠ k2 → Disjoint (I_of k1) (I_of k2) := by
    intro k1 k2 hne
    rw [Finset.disjoint_left]; intro i hi1 hi2
    rw [hmem_Iof] at hi1 hi2
    exact hne (part_unique hi1.1 hi1.2 hi2.1 hi2.2)
  have hIof_ex : ∀ i : Fin L, ∃ k : Fin K, i ∈ I_of k := by
    intro i
    rcases exists_unique_part hK_pos i.1 i.2 with ⟨k, hk1, hk2⟩
    exact ⟨k, (hmem_Iof k i).mpr ⟨hk1, hk2⟩⟩
  have hlen_pos : ∀ k : Fin K, 1 ≤ len_of k := fun k => by
    dsimp only [len_of, partLen]; have := Nat.div_pos hK_le_L hK_pos; omega
  have hforb_card : ∀ k : Fin K, ((len_of k + (2 * N_half + 2) : ℕ) : ℝ) ≤ (ν / 3) * (L : ℝ) := by
    intro k
    have hdiv_le : ((L / K : ℕ) : ℝ) ≤ (L : ℝ) / (K : ℝ) := by
      have h1 : (L / K) * K ≤ L := Nat.div_mul_le_self L K
      have h1' : ((L / K : ℕ) : ℝ) * (K : ℝ) ≤ (L : ℝ) := by exact_mod_cast h1
      have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
      exact (le_div_iff₀ hK_pos_r).mpr h1'
    have hLK_le : (L : ℝ) / (K : ℝ) ≤ (ν / 6) * (L : ℝ) := by
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
      have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
      have h1 : 6 ≤ ν * (K : ℝ) := by
        have := mul_le_mul_of_nonneg_left hK_ge (le_of_lt hν)
        rwa [mul_div_cancel₀ _ (ne_of_gt hν)] at this
      rw [div_le_iff₀ hK_pos_r]
      nlinarith
    have hlen_le : (len_of k : ℝ) ≤ ((L / K : ℕ) : ℝ) + 1 := by
      dsimp only [len_of, partLen]; split_ifs <;> push_cast <;> linarith
    have hT_le : ((T + 1 : ℕ) : ℝ) ≤ (ν / 6) * (L : ℝ) := by
      have hL_ge : 12 * ((T + 1 : ℕ) : ℝ) / ν ≤ (L : ℝ) := by
        have h1 : Nat.ceil (12 * ((T + 1 : ℕ) : ℝ) / ν) ≤ L0 := by
          have h' : Nat.ceil (12 * ((T + 1 : ℕ) : ℝ) / ν) + 1 ≤ L0 :=
            (le_max_left _ _).trans (le_max_right _ _)
          omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1.trans hL0)
      have h2 := mul_le_mul_of_nonneg_left hL_ge (le_of_lt hν)
      rw [mul_div_cancel₀ _ (ne_of_gt hν)] at h2
      linarith
    push_cast at hT_le ⊢
    change (len_of k : ℝ) + (2 * (N_half : ℝ) + 2) ≤ (ν / 3) * (L : ℝ)
    have hT_eq : (T : ℝ) = 2 * (N_half : ℝ) + 2 := by dsimp [T]; push_cast; ring
    linarith
  have hforb_lt : ∀ k : Fin K, len_of k + (2 * N_half + 2) < L := by
    intro k
    have h1 := hforb_card k
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have h2 : ((len_of k + (2 * N_half + 2) : ℕ) : ℝ) < (L : ℝ) := by nlinarith
    exact_mod_cast h2
  -- Sequentially build `K` arc-disjoint layer absorbers `P_0, ..., P_{K-1}`
  have hbuild_layers : ∀ k : ℕ, ∀ hk_le : k ≤ K,
      ∃ P_arr : Fin k → Finset (V × V),
        (∀ j : Fin k, P_arr j ⊆ D \ Q') ∧
        (∀ j1 j2 : Fin k, j1 ≠ j2 → Disjoint (P_arr j1) (P_arr j2)) ∧
        (∀ j : Fin k, ∀ v ∈ V0, dOut (P_arr j) v = 3 * T + 1 ∧ dIn (P_arr j) v = 3 * T + 1) ∧
        (∀ j : Fin k, let kj : Fin K := ⟨j.1, lt_of_lt_of_le j.2 hk_le⟩
          (∀ i ∈ I_of kj, (∀ u ∈ Vc i, dOut (P_arr j) u = 3 * T) ∧
            (∀ w ∈ Vc (cycSucc hL i), dIn (P_arr j) w = 3 * T)) ∧
          (∀ i ∉ I_of kj, (∀ u ∈ Vc i, dOut (P_arr j) u = 3 * T + 1) ∧
            (∀ w ∈ Vc (cycSucc hL i), dIn (P_arr j) w = 3 * T + 1))) ∧
        (∀ j : Fin k, let kj : Fin K := ⟨j.1, lt_of_lt_of_le j.2 hk_le⟩
          ∀ F_k : Finset (V × V),
            F_k ⊆ D → Disjoint F_k (P_arr j) →
            (∀ u v : V, (u, v) ∈ F_k → ∃ i ∈ I_of kj, u ∈ Vc i ∧ v ∈ Vc (cycSucc hL i)) →
            (∀ i ∈ I_of kj, (∀ u ∈ Vc i, dOut F_k u = 1) ∧ (∀ w ∈ Vc (cycSucc hL i), dIn F_k w = 1)) →
            HasDirHamiltonDecomposition (P_arr j ∪ F_k) (3 * T + 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
        fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨P_prev, hprev_sub, hprev_disj, hprev_V0, hprev_Vc, hprev_abs⟩
      let Used : Finset (V × V) := Finset.univ.biUnion P_prev
      let D_avail : Finset (V × V) := (D \ Q') \ Used
      have hDav_sub_DQ : D_avail ⊆ D \ Q' := Finset.sdiff_subset
      have hDav_sub_D : D_avail ⊆ D := hDav_sub_DQ.trans Finset.sdiff_subset
      have hDav_disj_Used : Disjoint D_avail Used := Finset.sdiff_disjoint
      have hprev_deg_le : ∀ j : Fin k, ∀ v : V, dOut (P_prev j) v ≤ 3 * T + 1 ∧ dIn (P_prev j) v ≤ 3 * T + 1 := by
        intro j v
        rcases hcover v with hv0 | ⟨i, hvi⟩
        · have h := hprev_V0 j v hv0; omega
        · constructor
          · by_cases hi : i ∈ I_of ⟨j.1, by omega⟩
            · have h := ((hprev_Vc j).1 i hi).1 v hvi; omega
            · have h := ((hprev_Vc j).2 i hi).1 v hvi; omega
          · let ip := cycPred hL i
            have hvi' : v ∈ Vc (cycSucc hL ip) := by rwa [cycSucc_cycPred]
            by_cases hip : ip ∈ I_of ⟨j.1, by omega⟩
            · have h := ((hprev_Vc j).1 ip hip).2 v hvi'; omega
            · have h := ((hprev_Vc j).2 ip hip).2 v hvi'; omega
      have hUsed_deg : ∀ v : V, dOut Used v ≤ k * (3 * T + 1) ∧ dIn Used v ≤ k * (3 * T + 1) := by
        intro v
        constructor
        · unfold dOut Used
          rw [Finset.filter_biUnion, Finset.card_biUnion (fun j1 _ j2 _ hne =>
            Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hprev_disj j1 j2 hne))]
          calc ∑ j : Fin k, dOut (P_prev j) v
              ≤ ∑ _j : Fin k, (3 * T + 1) := Finset.sum_le_sum fun j _ => (hprev_deg_le j v).1
            _ = k * (3 * T + 1) := by simp
        · unfold dIn Used
          rw [Finset.filter_biUnion, Finset.card_biUnion (fun j1 _ j2 _ hne =>
            Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hprev_disj j1 j2 hne))]
          calc ∑ j : Fin k, dIn (P_prev j) v
              ≤ ∑ _j : Fin k, (3 * T + 1) := Finset.sum_le_sum fun j _ => (hprev_deg_le j v).2
            _ = k * (3 * T + 1) := by simp
      have hdiff_sub : D \ D_avail ⊆ Q' ∪ Used := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨heD, hnot⟩
        by_cases hQ : e ∈ Q'
        · exact Finset.mem_union_left _ hQ
        · refine Finset.mem_union_right _ ?_
          by_contra hU
          exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨heD, hQ⟩, hU⟩)
      let η_k : ℝ := η1 + ((k * (3 * T + 1) : ℕ) : ℝ) / (m : ℝ)
      have hdiff_cur : ∀ v : V, (dOut (D \ D_avail) v : ℝ) ≤ η_k * (m : ℝ) ∧
          (dIn (D \ D_avail) v : ℝ) ≤ η_k * (m : ℝ) := by
        intro v
        have hη_mul : η_k * (m : ℝ) = η1 * (m : ℝ) + ((k * (3 * T + 1) : ℕ) : ℝ) := by
          dsimp only [η_k]; field_simp [ne_of_gt hm_pos_r]
        rw [hη_mul]
        constructor
        · have h1 : dOut (D \ D_avail) v ≤ dOut Q' v + dOut Used v := by
            unfold dOut
            calc ((D \ D_avail).filter (fun a => a.1 = v)).card
                ≤ ((Q' ∪ Used).filter (fun a => a.1 = v)).card :=
                  Finset.card_le_card (Finset.filter_subset_filter _ hdiff_sub)
              _ ≤ (Q'.filter (fun a => a.1 = v)).card + (Used.filter (fun a => a.1 = v)).card := by
                  rw [Finset.filter_union]; exact Finset.card_union_le _ _
          have h1' : (dOut (D \ D_avail) v : ℝ) ≤ (dOut Q' v : ℝ) + (dOut Used v : ℝ) := by exact_mod_cast h1
          have hU' : (dOut Used v : ℝ) ≤ ((k * (3 * T + 1) : ℕ) : ℝ) := by exact_mod_cast (hUsed_deg v).1
          linarith [(hQ'_deg v).1]
        · have h1 : dIn (D \ D_avail) v ≤ dIn Q' v + dIn Used v := by
            unfold dIn
            calc ((D \ D_avail).filter (fun a => a.2 = v)).card
                ≤ ((Q' ∪ Used).filter (fun a => a.2 = v)).card :=
                  Finset.card_le_card (Finset.filter_subset_filter _ hdiff_sub)
              _ ≤ (Q'.filter (fun a => a.2 = v)).card + (Used.filter (fun a => a.2 = v)).card := by
                  rw [Finset.filter_union]; exact Finset.card_union_le _ _
          have h1' : (dIn (D \ D_avail) v : ℝ) ≤ (dIn Q' v : ℝ) + (dIn Used v : ℝ) := by exact_mod_cast h1
          have hU' : (dIn Used v : ℝ) ≤ ((k * (3 * T + 1) : ℕ) : ℝ) := by exact_mod_cast (hUsed_deg v).2
          linarith [(hQ'_deg v).2]
      have hηk_cap : η_k + ((3 * (2 * N_half + 2) + 4 : ℕ) : ℝ) / (m : ℝ) ≤ η_cap := by
        have hsum_le : ((k * (3 * T + 1) : ℕ) : ℝ) + ((3 * (2 * N_half + 2) + 4 : ℕ) : ℝ) ≤
            ((K * (3 * T + 1) + 3 * T + 4 : ℕ) : ℝ) := by
          have hmul : k * (3 * T + 1) ≤ K * (3 * T + 1) := Nat.mul_le_mul_right (3 * T + 1) (by omega)
          have hTeq : 2 * N_half + 2 = T := rfl
          have hnat : k * (3 * T + 1) + (3 * (2 * N_half + 2) + 4) ≤ K * (3 * T + 1) + 3 * T + 4 := by
            rw [hTeq]; omega
          exact_mod_cast hnat
        have hfrac : ((K * (3 * T + 1) + 3 * T + 4 : ℕ) : ℝ) / (m : ℝ) ≤ η_cap / 2 := by
          rw [div_le_iff₀ hm_pos_r]
          have h1 := mul_le_mul_of_nonneg_left hm_η (le_of_lt hηcap_pos)
          rw [mul_div_cancel₀ _ (ne_of_gt hηcap_pos)] at h1
          linarith
        have hcomb : ((k * (3 * T + 1) : ℕ) : ℝ) / (m : ℝ) +
            ((3 * (2 * N_half + 2) + 4 : ℕ) : ℝ) / (m : ℝ) ≤ η_cap / 2 := by
          rw [← add_div]
          exact (div_le_div_of_nonneg_right hsum_le (le_of_lt hm_pos_r)).trans hfrac
        dsimp only [η_k]
        linarith
      have hD_deg_cur : ∀ v : V,
          (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) + ((3 * (2 * N_half + 2) + 4 : ℕ) : ℝ) ≤ (dOut D_avail v : ℝ) ∧
          (3 / 4 : ℝ) * α * (Fintype.card V : ℝ) + ((3 * (2 * N_half + 2) + 4 : ℕ) : ℝ) ≤ (dIn D_avail v : ℝ) := by
        intro v
        have hpart_o : dOut D_avail v + dOut (D \ D_avail) v = dOut D v := by
          unfold dOut
          rw [← Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.disjoint_sdiff),
              ← Finset.filter_union, Finset.union_sdiff_of_subset hDav_sub_D]
        have hpart_i : dIn D_avail v + dIn (D \ D_avail) v = dIn D v := by
          unfold dIn
          rw [← Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.disjoint_sdiff),
              ← Finset.filter_union, Finset.union_sdiff_of_subset hDav_sub_D]
        have htail : η_k * (m : ℝ) + ((3 * (2 * N_half + 2) + 4 : ℕ) : ℝ) ≤ (α / 4) * (n : ℝ) := by
          have h1 : η_k * (m : ℝ) = η1 * (m : ℝ) + ((k * (3 * T + 1) : ℕ) : ℝ) := by
            dsimp only [η_k]; field_simp [ne_of_gt hm_pos_r]
          have h2 : η1 * (m : ℝ) ≤ (α / 8) * (n : ℝ) := by
            have hm_le' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_n
            nlinarith
          have h3 : ((k * (3 * T + 1) : ℕ) : ℝ) + ((3 * (2 * N_half + 2) + 4 : ℕ) : ℝ) ≤ (α / 8) * (n : ℝ) := by
            have hle : ((k * (3 * T + 1) : ℕ) : ℝ) + ((3 * (2 * N_half + 2) + 4 : ℕ) : ℝ) ≤
                ((K * (3 * T + 1) + 3 * T + 4 : ℕ) : ℝ) := by
              have hmul : k * (3 * T + 1) ≤ K * (3 * T + 1) := Nat.mul_le_mul_right (3 * T + 1) (by omega)
              have hTeq : 2 * N_half + 2 = T := rfl
              have hnat : k * (3 * T + 1) + (3 * (2 * N_half + 2) + 4) ≤ K * (3 * T + 1) + 3 * T + 4 := by
                rw [hTeq]; omega
              exact_mod_cast hnat
            have h4 := mul_le_mul_of_nonneg_left hn_α (le_of_lt hα)
            rw [mul_div_cancel₀ _ (ne_of_gt hα)] at h4
            linarith
          have hα_split : (α / 8) * (n : ℝ) + (α / 8) * (n : ℝ) = (α / 4) * (n : ℝ) := by ring
          rw [h1]; linarith only [h2, h3, hα_split]
        have hr_o : (dOut D v : ℝ) ≥ α * (n : ℝ) := by rw [(hD_reg v).1]; exact hr
        have hr_i : (dIn D v : ℝ) ≥ α * (n : ℝ) := by rw [(hD_reg v).2]; exact hr
        have hpo' : (dOut D_avail v : ℝ) + (dOut (D \ D_avail) v : ℝ) = (dOut D v : ℝ) := by exact_mod_cast hpart_o
        have hpi' : (dIn D_avail v : ℝ) + (dIn (D \ D_avail) v : ℝ) = (dIn D v : ℝ) := by exact_mod_cast hpart_i
        have hdo := (hdiff_cur v).1
        have hdi := (hdiff_cur v).2
        rw [hcardV]
        constructor
        · calc (3 / 4 : ℝ) * α * (n : ℝ) + ((3 * (2 * N_half + 2) + 4 : ℕ) : ℝ)
              ≤ (3 / 4 : ℝ) * α * (n : ℝ) + ((α / 4) * (n : ℝ) - η_k * (m : ℝ)) := by linarith only [htail]
            _ = α * (n : ℝ) - η_k * (m : ℝ) := by ring
            _ ≤ (dOut D v : ℝ) - (dOut (D \ D_avail) v : ℝ) := by linarith only [hr_o, hdo]
            _ = (dOut D_avail v : ℝ) := by linarith only [hpo']
        · calc (3 / 4 : ℝ) * α * (n : ℝ) + ((3 * (2 * N_half + 2) + 4 : ℕ) : ℝ)
              ≤ (3 / 4 : ℝ) * α * (n : ℝ) + ((α / 4) * (n : ℝ) - η_k * (m : ℝ)) := by linarith only [htail]
            _ = α * (n : ℝ) - η_k * (m : ℝ) := by ring
            _ ≤ (dIn D v : ℝ) - (dIn (D \ D_avail) v : ℝ) := by linarith only [hr_i, hdi]
            _ = (dIn D_avail v : ℝ) := by linarith only [hpi']
      let k_cur : Fin K := ⟨k, hk⟩
      rcases build_layer_absorber hL hL7 hα hν hτ hε0_pos hd hd1 hγ_pos hγ_le_α hγ_le_d
          hτα hντ hε0_small hε0_half hε0_cube hε0_out hγ_out
          (hηk_cap.trans (min_le_left _ _))
          (hηk_cap.trans ((min_le_right _ _).trans (min_le_left _ _)))
          (hηk_cap.trans ((min_le_right _ _).trans (min_le_right _ _)))
          hcardV3 hD_loopless hDav_sub_D hsetup0 hD_deg_cur hdiff_cur
          hm_γ hm_d3 hm_merge hq_pos hm_cov hq_bd hq_cap
          (a_of k_cur) (hlen_pos k_cur) (hforb_lt k_cur) (hforb_card k_cur) with
        ⟨P_new, hPnew_sub, hPnew_V0, hPnew_Ik, hPnew_notIk, hPnew_abs⟩
      let P_arr' : Fin (k + 1) → Finset (V × V) := fun j =>
        if hj : j.1 < k then P_prev ⟨j.1, hj⟩ else P_new
      refine ⟨P_arr', ?_, ?_, ?_, ?_, ?_⟩
      · intro j; dsimp only [P_arr']; split_ifs with hj
        · exact hprev_sub ⟨j.1, hj⟩
        · exact hPnew_sub.trans hDav_sub_DQ
      · intro j1 j2 hne; dsimp only [P_arr']
        by_cases h1 : j1.1 < k
        · rw [dif_pos h1]
          by_cases h2 : j2.1 < k
          · rw [dif_pos h2]
            exact hprev_disj ⟨j1.1, h1⟩ ⟨j2.1, h2⟩ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
          · rw [dif_neg h2]
            exact (Disjoint.mono hPnew_sub (Finset.subset_biUnion_of_mem P_prev (Finset.mem_univ (⟨j1.1, h1⟩ : Fin k))) hDav_disj_Used).symm
        · rw [dif_neg h1]
          by_cases h2 : j2.1 < k
          · rw [dif_pos h2]
            exact Disjoint.mono hPnew_sub (Finset.subset_biUnion_of_mem P_prev (Finset.mem_univ (⟨j2.1, h2⟩ : Fin k))) hDav_disj_Used
          · rw [dif_neg h2]
            exact absurd (Fin.ext (by omega : j1.1 = j2.1)) hne
      · intro j v hv0; dsimp only [P_arr']; split_ifs with hj
        · exact hprev_V0 ⟨j.1, hj⟩ v hv0
        · exact hPnew_V0 v hv0
      · intro j; dsimp only [P_arr']; split_ifs with hj
        · exact hprev_Vc ⟨j.1, hj⟩
        · have hj_eq : (⟨j.1, by omega⟩ : Fin K) = k_cur := Fin.ext (by dsimp [k_cur]; omega)
          rw [hj_eq]; exact ⟨hPnew_Ik, hPnew_notIk⟩
      · intro j; dsimp only [P_arr']; split_ifs with hj
        · exact hprev_abs ⟨j.1, hj⟩
        · have hj_eq : (⟨j.1, by omega⟩ : Fin K) = k_cur := Fin.ext (by dsimp [k_cur]; omega)
          rw [hj_eq]; exact hPnew_abs
  rcases hbuild_layers K le_rfl with ⟨P_arr, hP_sub, hP_disj, hP_V0, hP_Vc, hP_abs⟩
  let P : Finset (V × V) := Finset.univ.biUnion P_arr
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · exact Finset.biUnion_subset.mpr fun k _ => (hP_sub k).trans Finset.sdiff_subset
  · exact (Finset.disjoint_biUnion_left (s := Finset.univ) (f := P_arr) (t := Q')).mpr fun k _ => Disjoint.mono_left (hP_sub k) Finset.sdiff_disjoint
  · -- `IsV0Biregular V0 P c (c + 1)`
    constructor
    · intro v hv0
      rcases hcover v with hmem0 | ⟨i, hvi⟩
      · exact absurd hmem0 hv0
      · constructor
        · rcases hIof_ex i with ⟨k0, hk0⟩
          unfold dOut P
          rw [Finset.filter_biUnion, Finset.card_biUnion (fun k1 _ k2 _ hne =>
            Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hP_disj k1 k2 hne))]
          exact sum_fin_one_less k0 (3 * T) (fun k => dOut (P_arr k) v)
            (((hP_Vc k0).1 i hk0).1 v hvi)
            (fun k hne => ((hP_Vc k).2 i (fun hi => Finset.disjoint_left.mp (hIof_disj k k0 hne) hi hk0)).1 v hvi)
        · let ip := cycPred hL i
          have hvi' : v ∈ Vc (cycSucc hL ip) := by rwa [cycSucc_cycPred]
          rcases hIof_ex ip with ⟨k1, hk1⟩
          unfold dIn P
          rw [Finset.filter_biUnion, Finset.card_biUnion (fun k1' _ k2' _ hne =>
            Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hP_disj k1' k2' hne))]
          exact sum_fin_one_less k1 (3 * T) (fun k => dIn (P_arr k) v)
            (((hP_Vc k1).1 ip hk1).2 v hvi')
            (fun k hne => ((hP_Vc k).2 ip (fun hi => Finset.disjoint_left.mp (hIof_disj k k1 hne) hi hk1)).2 v hvi')
    · intro v hv0
      constructor
      · unfold dOut P
        rw [Finset.filter_biUnion, Finset.card_biUnion (fun k1 _ k2 _ hne =>
          Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hP_disj k1 k2 hne))]
        change ∑ k : Fin K, dOut (P_arr k) v = c + 1
        have hsum : ∑ k : Fin K, dOut (P_arr k) v = ∑ _k : Fin K, (3 * T + 1) :=
          Finset.sum_congr rfl fun k _ => (hP_V0 k v hv0).1
        rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hc1]
      · unfold dIn P
        rw [Finset.filter_biUnion, Finset.card_biUnion (fun k1 _ k2 _ hne =>
          Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hP_disj k1 k2 hne))]
        change ∑ k : Fin K, dIn (P_arr k) v = c + 1
        have hsum : ∑ k : Fin K, dIn (P_arr k) v = ∑ _k : Fin K, (3 * T + 1) :=
          Finset.sum_congr rfl fun k _ => (hP_V0 k v hv0).2
        rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hc1]
  · -- Absorption of any 1-regular pure cyclic blow-up `F ⊆ D` disjoint from `P`
    intro F hF_sub hF_disj hF_pure
    let F_arr : Fin K → Finset (V × V) := fun k => F.filter (fun e => ∃ i ∈ I_of k, e.1 ∈ Vc i)
    have hF_arr_disj : ∀ k1 k2 : Fin K, k1 ≠ k2 → Disjoint (F_arr k1) (F_arr k2) := by
      intro k1 k2 hne
      rw [Finset.disjoint_left]; intro e he1 he2
      rcases (Finset.mem_filter.mp he1).2 with ⟨i1, hi1, he1Vc⟩
      rcases (Finset.mem_filter.mp he2).2 with ⟨i2, hi2, he2Vc⟩
      have hi_eq : i1 = i2 := by
        by_contra hnei
        exact Finset.disjoint_left.mp (hVc_disj i1 i2 hnei) he1Vc he2Vc
      subst hi_eq
      exact Finset.disjoint_left.mp (hIof_disj k1 k2 hne) hi1 hi2
    have hF_union : Finset.univ.biUnion F_arr = F := by
      ext ⟨u, v⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F_arr, Finset.mem_filter]
      constructor
      · rintro ⟨k, hmem, _⟩; exact hmem
      · intro hmem
        rcases hF_pure.1 u v hmem with ⟨i, hui, _⟩
        rcases hIof_ex i with ⟨k, hk⟩
        exact ⟨k, hmem, i, hk, hui⟩
    have hG_disj : ∀ k1 k2 : Fin K, k1 ≠ k2 → Disjoint (P_arr k1 ∪ F_arr k1) (P_arr k2 ∪ F_arr k2) := by
      intro k1 k2 hne
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hP_disj k1 k2 hne, ?_⟩,
        Finset.disjoint_union_right.mpr ⟨?_, hF_arr_disj k1 k2 hne⟩⟩
      · exact Disjoint.mono (Finset.subset_biUnion_of_mem P_arr (Finset.mem_univ k1))
          (Finset.filter_subset _ _) hF_disj.symm
      · exact Disjoint.mono (Finset.filter_subset _ _)
          (Finset.subset_biUnion_of_mem P_arr (Finset.mem_univ k2)) hF_disj
    have hG_decomp : ∀ k : Fin K, HasDirHamiltonDecomposition (P_arr k ∪ F_arr k) (3 * T + 1) := by
      intro k
      refine hP_abs k (F_arr k) ((Finset.filter_subset _ _).trans hF_sub)
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.subset_biUnion_of_mem P_arr (Finset.mem_univ k)) hF_disj) ?_ ?_
      · intro u v huv
        rcases Finset.mem_filter.mp huv with ⟨huvF, i1, hi1, hu1⟩
        rcases hF_pure.1 u v huvF with ⟨i2, hu2, hv2⟩
        have hi_eq : i1 = i2 := by
          by_contra hnei
          exact Finset.disjoint_left.mp (hVc_disj i1 i2 hnei) hu1 hu2
        subst hi_eq
        exact ⟨i1, hi1, hu1, hv2⟩
      · intro i hi
        constructor
        · intro u hu
          have hu0 : u ∉ V0 := fun h => Finset.disjoint_left.mp (hV0_disj i) h hu
          have hfeq : (F_arr k).filter (fun a => a.1 = u) = F.filter (fun a => a.1 = u) := by
            ext e; simp only [F_arr, Finset.mem_filter]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, i, hi, h2.symm ▸ hu⟩, h2⟩⟩
          unfold dOut; rw [hfeq]
          exact (hF_pure.2 u hu0).1
        · intro w hw
          have hw0 : w ∉ V0 := fun h => Finset.disjoint_left.mp (hV0_disj (cycSucc hL i)) h hw
          have hfeq : (F_arr k).filter (fun a => a.2 = w) = F.filter (fun a => a.2 = w) := by
            ext e; simp only [F_arr, Finset.mem_filter]
            constructor
            · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩
              rcases hF_pure.1 e.1 e.2 h1 with ⟨i', he1, he2⟩
              have hi_eq : i' = i := cycSucc_injective hL (by
                by_contra hne
                exact Finset.disjoint_left.mp (hVc_disj _ _ hne) he2 (h2.symm ▸ hw))
              subst hi_eq
              exact ⟨⟨h1, i', hi, he1⟩, h2⟩
          unfold dIn; rw [hfeq]
          exact (hF_pure.2 w hw0).2
    have hunion_PF : Finset.univ.biUnion (fun k : Fin K => P_arr k ∪ F_arr k) = P ∪ F := by
      rw [← hF_union]
      ext e; simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨k, h | h⟩
        · exact Or.inl ⟨k, h⟩
        · exact Or.inr ⟨k, h⟩
      · rintro (⟨k, h⟩ | ⟨k, h⟩)
        · exact ⟨k, Or.inl h⟩
        · exact ⟨k, Or.inr h⟩
    rw [← hunion_PF, hc1]
    exact hasDirHamiltonDecomposition_biUnion hG_disj hG_decomp

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One
