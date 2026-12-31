import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoTrueAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.BalSplit.L311.ClusterRefine
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.BalSplit.L311.DensityTransfer

/-!
# Lemma 3.11 of Osthus--Staden (true form): main assembly

Constructs an `ε`-uniform `ℓ`-refinement `P'` of an equal partition `P` with
respect to a family `Gs : Fin t → Finset (V × V)` by partitioning each cluster
independently via `ClusterRefine.exists_uniform_cluster_partition` at scale
`η = ε / (2 * ℓ)`, then transfers pair densities and `(ε, d)`-(super)regularity
via `DensityTransfer`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.BalSplit.L311.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirKoTrueAux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.BalSplit.L311.ClusterRefine
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.BalSplit.L311.DensityTransfer

private lemma cube_div_27_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 27 ≤ Real.exp x := by
  have h1 : x / 3 ≤ Real.exp (x / 3) := by linarith [Real.add_one_le_exp (x / 3)]
  have h2 : (x / 3) ^ 3 ≤ (Real.exp (x / 3)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  have h3 : (Real.exp (x / 3)) ^ 3 = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h4 : (x / 3) ^ 3 = x ^ 3 / 27 := by ring
  linarith

private lemma exp_tail_bound {c : ℝ} {ℓ t : ℕ} (hc : 0 < c) (hℓ : 1 ≤ ℓ) :
    ∃ m0 : ℕ, 3 ≤ m0 ∧ ℓ ≤ m0 ∧
      ∀ k m M : ℕ, m0 ≤ m → k ≤ m → ℓ ∣ m → M ≤ 2 * t * (2 * k * m) →
        ((2 * M + 2 : ℕ) : ℝ) * Real.exp (-c * ((m / ℓ : ℕ) : ℝ)) ≤ 1 / 2 := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  let α : ℝ := c / (ℓ : ℝ)
  have hα : 0 < α := div_pos hc hℓpos
  let B : ℕ := Nat.ceil (54 * (8 * (t : ℝ) + 2) / α ^ 3) + 1
  refine ⟨max (max 3 ℓ) B, le_trans (le_max_left 3 ℓ) (le_max_left _ _),
    le_trans (le_max_right 3 ℓ) (le_max_left _ _), ?_⟩
  intro k m M hm hkm hdiv hM
  have hm3 : 3 ≤ m := le_trans (le_trans (le_max_left 3 ℓ) (le_max_left _ _)) hm
  have hmB : B ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hM_le : ((2 * M + 2 : ℕ) : ℝ) ≤ (8 * (t : ℝ) + 2) * (m : ℝ) ^ 2 := by
    have hM1 : M ≤ 4 * t * (m * m) := by
      calc M ≤ 2 * t * (2 * k * m) := hM
        _ ≤ 2 * t * (2 * m * m) := by gcongr
        _ = 4 * t * (m * m) := by ring
    have hM2 : (M : ℝ) ≤ 4 * (t : ℝ) * (m : ℝ) ^ 2 := by
      have : (M : ℝ) ≤ ((4 * t * (m * m) : ℕ) : ℝ) := by exact_mod_cast hM1
      push_cast at this; linarith [sq (m : ℝ)]
    have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    push_cast; nlinarith
  have hexp_arg : c * ((m / ℓ : ℕ) : ℝ) = α * (m : ℝ) := by
    rw [Nat.cast_div hdiv (ne_of_gt hℓpos)]; dsimp only [α]; ring
  have hexp_lo : (α * (m : ℝ)) ^ 3 / 27 ≤ Real.exp (α * (m : ℝ)) :=
    cube_div_27_le_exp (le_of_lt (mul_pos hα hm_pos))
  have hexp_neg : Real.exp (-c * ((m / ℓ : ℕ) : ℝ)) ≤ 27 / (α * (m : ℝ)) ^ 3 := by
    have hrew : -c * ((m / ℓ : ℕ) : ℝ) = -(α * (m : ℝ)) := by linarith
    rw [hrew, Real.exp_neg, ← one_div,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0 < (α * (m : ℝ)) ^ 3)]
    nlinarith
  have hm_ge_bound : 54 * (8 * (t : ℝ) + 2) / α ^ 3 ≤ (m : ℝ) := by
    have h1 := Nat.le_ceil (54 * (8 * (t : ℝ) + 2) / α ^ 3)
    have h2 : (Nat.ceil (54 * (8 * (t : ℝ) + 2) / α ^ 3) : ℝ) ≤ (B : ℝ) := by
      dsimp only [B]; push_cast; linarith
    have h3 : (B : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmB
    linarith
  have hprod_le : ((2 * M + 2 : ℕ) : ℝ) * Real.exp (-c * ((m / ℓ : ℕ) : ℝ)) ≤
      ((8 * (t : ℝ) + 2) * (m : ℝ) ^ 2) * (27 / (α * (m : ℝ)) ^ 3) :=
    mul_le_mul hM_le hexp_neg (le_of_lt (Real.exp_pos _)) (by positivity)
  have hsimp : ((8 * (t : ℝ) + 2) * (m : ℝ) ^ 2) * (27 / (α * (m : ℝ)) ^ 3) =
      27 * (8 * (t : ℝ) + 2) / (α ^ 3 * (m : ℝ)) := by
    field_simp [ne_of_gt hα, ne_of_gt hm_pos]; ring
  have hfinal : 27 * (8 * (t : ℝ) + 2) / (α ^ 3 * (m : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [(div_le_iff₀ (by positivity : 0 < α ^ 3)).mp hm_ge_bound]
  linarith

private lemma card_inter_outNbr {V : Type} [Fintype V] [DecidableEq V]
    (H : Finset (V × V)) (x : V) (C : Finset V) :
    (C ∩ Finset.univ.filter (fun y : V => (x, y) ∈ H)).card = outCardInto H x C := by
  unfold outCardInto
  refine Finset.card_bij (fun y _ => (x, y)) ?_ (fun _ _ _ _ h => (Prod.mk.inj h).2) ?_
  · intro y hy; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨hy.2, hy.1⟩
  · rintro ⟨u, v⟩ hp; simp only [Finset.mem_filter] at hp
    rcases hp with ⟨hmem, rfl, hv⟩
    exact ⟨v, by simp [hmem, hv], rfl⟩

private lemma card_inter_inNbr {V : Type} [Fintype V] [DecidableEq V]
    (H : Finset (V × V)) (x : V) (C : Finset V) :
    (C ∩ Finset.univ.filter (fun y : V => (y, x) ∈ H)).card = inCardInto H x C := by
  unfold inCardInto
  refine Finset.card_bij (fun y _ => (y, x)) ?_ (fun _ _ _ _ h => (Prod.mk.inj h).1) ?_
  · intro y hy; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨hy.2, hy.1⟩
  · rintro ⟨u, v⟩ hp; simp only [Finset.mem_filter] at hp
    rcases hp with ⟨hmem, rfl, hu⟩
    exact ⟨u, by simp [hmem, hu], rfl⟩

private lemma isUniformRef_mono {V : Type} [Fintype V] [DecidableEq V]
    {H : Finset (V × V)} {η ε : ℝ} {ℓ L L' m m' : ℕ}
    {P : EqualPartition V L m} {P' : EqualPartition V L' m'}
    (hηε : η ≤ ε) (h : IsUniformRef H η ℓ P P') : IsUniformRef H ε ℓ P P' := by
  intro x i i' hi
  have h1 := h x i i' hi
  refine ⟨fun hbig => ?_, fun hbig => ?_⟩
  · have h2 := h1.1 (by linarith [mul_le_mul_of_nonneg_right hηε (Nat.cast_nonneg (P.cl i).card)])
    have h3 := mul_le_mul_of_nonneg_right hηε (by positivity : (0 : ℝ) ≤ (outCardInto H x (P.cl i) : ℝ) / (ℓ : ℝ))
    linarith
  · have h2 := h1.2 (by linarith [mul_le_mul_of_nonneg_right hηε (Nat.cast_nonneg (P.cl i).card)])
    have h3 := mul_le_mul_of_nonneg_right hηε (by positivity : (0 : ℝ) ≤ (inCardInto H x (P.cl i) : ℝ) / (ℓ : ℝ))
    linarith

/-- **Lemma 3.11 of Osthus--Staden (true form)**. -/
theorem lemma311_true : Lemma311TrueStatement := by
  classical
  intro ε ε' d ℓ t hε0 hε1 _hε'0 _hε'1 _hd0 hd1 hℓ _hεε' h100ε h100d hℓε
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  let η : ℝ := ε / (2 * (ℓ : ℝ))
  have hη0 : 0 < η := by positivity
  have hη_le_ε : η ≤ ε := by
    dsimp only [η]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hη1 : η < 1 := lt_of_le_of_lt hη_le_ε hε1
  let c : ℝ := (((η ^ 2 / (8 * (ℓ : ℝ))) ^ 2) / 3) * (η / 2)
  have hc : 0 < c := by positivity
  obtain ⟨m0, hm0_3, hm0_ℓ, htail⟩ := exp_tail_bound (t := t) hc hℓ
  refine ⟨m0, 1, hm0_3, le_refl 1, ?_⟩
  intro k m hk hm hkm hdiv V _ _ hV P Gs
  let q : ℕ := m / ℓ
  have hmul_q : ℓ * q = m := Nat.mul_div_cancel' hdiv
  have hq1 : 1 ≤ q := by
    have hmℓ : ℓ ≤ m := le_trans hm0_ℓ hm
    exact (Nat.le_div_iff_mul_le (by omega : 0 < ℓ)).mpr (by simpa using hmℓ)
  -- Index all out- and in-neighbourhoods across all `j : Fin t` and `x : V`.
  let nV : ℕ := Fintype.card V
  let eV : Fin nV ≃ V := (Fintype.equivFin V).symm
  let M : ℕ := 2 * (t * nV)
  let eIdx : Fin M ≃ Fin 2 × (Fin t × Fin nV) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
  let F : Fin M → Finset V := fun a =>
    let p := eIdx a
    let x := eV p.2.2
    if p.1 = 0 then Finset.univ.filter (fun y : V => (x, y) ∈ Gs p.2.1)
    else Finset.univ.filter (fun y : V => (y, x) ∈ Gs p.2.1)
  have hM_le : M ≤ 2 * t * (2 * k * m) := by
    dsimp only [M, nV]
    calc 2 * (t * Fintype.card V) = 2 * t * Fintype.card V := by ring
      _ ≤ 2 * t * (2 * k * m) := Nat.mul_le_mul_left _ hV
  have hprob : ((2 * M + 2 : ℕ) : ℝ) *
      Real.exp (-(((η ^ 2 / (8 * (ℓ : ℝ))) ^ 2) / 3) * ((η / 2) * (q : ℝ))) ≤ 1 / 2 := by
    have harg : -(((η ^ 2 / (8 * (ℓ : ℝ))) ^ 2) / 3) * ((η / 2) * (q : ℝ)) =
        -c * ((m / ℓ : ℕ) : ℝ) := by
      dsimp only [c, q]; ring
    rw [harg]
    exact htail k m M hm hkm hdiv hM_le
  have hPcard : ∀ i : Fin k, (P.cl i).card = m := P.hcard
  -- Partition each cluster `P.cl i` into `ℓ` balanced parts of size `q`.
  have hex : ∀ i : Fin k,
      ∃ parts : Fin ℓ → Finset V,
        (∀ u : Fin ℓ, (parts u).card = q) ∧
        (∀ u v : Fin ℓ, u ≠ v → Disjoint (parts u) (parts v)) ∧
        (Finset.univ.biUnion parts = P.cl i) ∧
        (∀ (u : Fin ℓ) (a : Fin M),
          η * ((P.cl i).card : ℝ) ≤ ((P.cl i ∩ F a).card : ℝ) →
          |((parts u ∩ F a).card : ℝ) - ((P.cl i ∩ F a).card : ℝ) / (ℓ : ℝ)| ≤
            η * (((P.cl i ∩ F a).card : ℝ) / (ℓ : ℝ))) := fun i =>
    exists_uniform_cluster_partition hℓ hq1 (by rw [hPcard i, hmul_q]) hη0 hη1 hprob
  choose parts hpart_card hpart_disj hpart_union hpart_bound using hex
  -- Build the refined partition `P'`.
  have hmem_part : ∀ (v : V) (i : Fin k), P.color v = some i → ∃ u : Fin ℓ, v ∈ parts i u := by
    intro v i hcol
    have hv : v ∈ P.cl i := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcol⟩
    rw [← hpart_union i] at hv
    rcases Finset.mem_biUnion.mp hv with ⟨u, _, hvu⟩
    exact ⟨u, hvu⟩
  let col' : V → Option (Fin (k * ℓ)) := fun v =>
    match h : P.color v with
    | none => none
    | some i => some (finProdFinEquiv (i, Classical.choose (hmem_part v i h)))
  have hcl'_eq : ∀ (i : Fin k) (u : Fin ℓ),
      Finset.univ.filter (fun v => col' v = some (finProdFinEquiv (i, u))) = parts i u := by
    intro i u
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hcol'
      dsimp only [col'] at hcol'
      split at hcol'
      · simp at hcol'
      · rename_i i0 hPcol
        have heq := finProdFinEquiv.injective (Option.some.inj hcol')
        have hi0 : i0 = i := congrArg Prod.fst heq
        have hu0 : Classical.choose (hmem_part v i0 hPcol) = u := congrArg Prod.snd heq
        subst hi0
        rw [← hu0]
        exact Classical.choose_spec (hmem_part v i0 hPcol)
    · intro hvu
      have hvP : v ∈ P.cl i := by
        rw [← hpart_union i]
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hvu⟩
      have hPcol : P.color v = some i := (Finset.mem_filter.mp hvP).2
      have hspec := Classical.choose_spec (hmem_part v i hPcol)
      have hu_eq : Classical.choose (hmem_part v i hPcol) = u := by
        by_contra hne
        exact Finset.disjoint_left.mp (hpart_disj i _ _ hne) hspec hvu
      dsimp only [col']
      split
      · rename_i hnone; rw [hnone] at hPcol; simp at hPcol
      · rename_i i0 hsome
        have hi0 : i0 = i := Option.some.inj (hsome.symm.trans hPcol)
        subst hi0
        rw [hu_eq]
  let P' : EqualPartition V (k * ℓ) q :=
    { color := col'
      hcard := fun idx => by
        let p := finProdFinEquiv.symm idx
        have hidx : idx = finProdFinEquiv p := (finProdFinEquiv.apply_symm_apply idx).symm
        rw [hidx, hcl'_eq p.1 p.2, hpart_card p.1 p.2] }
  have hP'cl : ∀ (i : Fin k) (u : Fin ℓ), P'.cl (finProdFinEquiv (i, u)) = parts i u :=
    fun i u => hcl'_eq i u
  have hP'card : ∀ i' : Fin (k * ℓ), (P'.cl i').card = q := P'.hcard
  -- Uniqueness of parent cluster for every subcluster of `P'`.
  have hsub_parent : ∀ (i : Fin k) (i' : Fin (k * ℓ)),
      P'.cl i' ⊆ P.cl i → (finProdFinEquiv.symm i').1 = i := by
    intro i i' hsub
    let p := finProdFinEquiv.symm i'
    have hne : (P'.cl i').Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have h0 : (P'.cl i').card = 0 := by rw [hemp]; simp
      rw [hP'card i'] at h0
      omega
    obtain ⟨v, hv⟩ := hne
    have hv1 : v ∈ P.cl p.1 := by
      have hi' : i' = finProdFinEquiv p := (finProdFinEquiv.apply_symm_apply i').symm
      rw [hi', hP'cl p.1 p.2] at hv
      rw [← hpart_union p.1]
      exact Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _, hv⟩
    have hv2 : v ∈ P.cl i := hsub hv
    have hc1 : P.color v = some p.1 := (Finset.mem_filter.mp hv1).2
    have hc2 : P.color v = some i := (Finset.mem_filter.mp hv2).2
    exact Option.some.inj (hc1.symm.trans hc2)
  have href : IsRefinement ℓ P P' := by
    refine ⟨?_, rfl, hmul_q.symm, ?_, ?_⟩
    · ext v
      simp only [EqualPartition.exc, Finset.mem_filter, Finset.mem_univ, true_and, P', col']
      split <;> simp [*]
    · intro i'
      let p := finProdFinEquiv.symm i'
      refine ⟨p.1, ?_⟩
      have hi' : i' = finProdFinEquiv p := (finProdFinEquiv.apply_symm_apply i').symm
      rw [hi', hP'cl p.1 p.2, ← hpart_union p.1]
      exact Finset.subset_biUnion_of_mem (parts p.1) (Finset.mem_univ p.2)
    · intro i
      have hfilt : Finset.univ.filter (fun i' : Fin (k * ℓ) => P'.cl i' ⊆ P.cl i) =
          Finset.univ.image (fun u : Fin ℓ => finProdFinEquiv (i, u)) := by
        ext i'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hsub
          refine ⟨(finProdFinEquiv.symm i').2, ?_⟩
          have hp1 : (finProdFinEquiv.symm i').1 = i := hsub_parent i i' hsub
          conv_rhs => rw [← finProdFinEquiv.apply_symm_apply i']
          exact congrArg finProdFinEquiv (Prod.ext hp1.symm rfl)
        · rintro ⟨u, rfl⟩
          rw [hP'cl i u, ← hpart_union i]
          exact Finset.subset_biUnion_of_mem (parts i) (Finset.mem_univ u)
      rw [hfilt, Finset.card_image_of_injective]
      · simp
      · intro u₁ u₂ h
        exact congrArg Prod.snd (finProdFinEquiv.injective h)
  have hunif_η : ∀ j : Fin t, IsUniformRef (Gs j) η ℓ P P' := by
    intro j x i i' hsub
    let p := finProdFinEquiv.symm i'
    have hp1 : p.1 = i := hsub_parent i i' hsub
    have hcl_eq : P'.cl i' = parts i p.2 := by
      have hi' : i' = finProdFinEquiv p := (finProdFinEquiv.apply_symm_apply i').symm
      rw [hi', hP'cl p.1 p.2, hp1]
    refine ⟨?_, ?_⟩
    · intro hbig
      let a : Fin M := eIdx.symm (0, (j, eV.symm x))
      have hFa : F a = Finset.univ.filter (fun y : V => (x, y) ∈ Gs j) := by
        dsimp only [F, a]
        rw [Equiv.apply_symm_apply]
        simp [eV]
      have h1 := hpart_bound i p.2 a
      rw [hFa, card_inter_outNbr, card_inter_outNbr, ← hcl_eq] at h1
      exact h1 hbig
    · intro hbig
      let a : Fin M := eIdx.symm (1, (j, eV.symm x))
      have hFa : F a = Finset.univ.filter (fun y : V => (y, x) ∈ Gs j) := by
        dsimp only [F, a]
        rw [Equiv.apply_symm_apply]
        simp [eV]
      have h1 := hpart_bound i p.2 a
      rw [hFa, card_inter_inNbr, card_inter_inNbr, ← hcl_eq] at h1
      exact h1 hbig
  have hunif_ε : ∀ j : Fin t, IsUniformRef (Gs j) ε ℓ P P' :=
    fun j => isUniformRef_mono hη_le_ε (hunif_η j)
  refine ⟨P', ⟨href, hunif_ε⟩, ?_⟩
  intro j i w i' w' hi hw
  have hdens : |pairDensity (Gs j) (P'.cl i') (P'.cl w') -
      pairDensity (Gs j) (P.cl i) (P.cl w)| ≤ ε := by
    have h2ℓη : 2 * (ℓ : ℝ) * η = ε := by
      dsimp only [η]; field_simp [ne_of_gt hℓpos]
    rw [← h2ℓη]
    exact density_diff_of_uniform hη0 hℓ hq1
      (by rw [hPcard i, hmul_q]) (by rw [hPcard w, hmul_q])
      (hP'card i') (hP'card w') hi hw
      (fun a _ => (hunif_η j a w w' hw).1)
      (fun b _ => (hunif_η j b i i' hi).2)
  exact ⟨transfer_superregular hε0 hε1 hd1 h100ε h100d hℓε hℓ hdiv hi hw (hunif_ε j) hdens,
    transfer_epsDRegular hε0 h100ε hℓε hℓ hdiv hi hw hdens⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.BalSplit.L311.Main
