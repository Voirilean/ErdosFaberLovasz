import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.Asm.LiftPerm

/-!
# Blow-up Balancing Digraph `R_star` on `Tout ∪ Tin` (Osthus--Staden Section 5.4)

Constructs the loopless balancing digraph `mkRStar` on `Tout ∪ Tin` from `R0` and
proves its out- and in-degree lower bounds and robust out-expansion.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.Asm

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalBuild
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedSplit
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedPrepSplit

/-- Blow-up balancing digraph `R_star` on `Tout ∪ Tin` induced by `R0`. -/
def mkRStar {L p : ℕ} (σ0 : Equiv.Perm (Fin L)) (rShift : Fin p)
    (R0 : Finset (Fin L × Fin L)) : Finset (Fin (L * p) × Fin (L * p)) :=
  let T := sliceTout L p rShift ∪ sliceTin L p rShift
  (T ×ˢ T).filter (fun e => e.1 ≠ e.2 ∧ (headL σ0 rShift e.1, tailL σ0 rShift e.2) ∈ R0)

lemma mkRStar_dOut_ge {L p : ℕ} (hp : 2 ≤ p) (σ0 : Equiv.Perm (Fin L)) (rShift : Fin p)
    (R0 : Finset (Fin L × Fin L)) {u : Fin (L * p)}
    (hu : u ∈ sliceTout L p rShift ∪ sliceTin L p rShift) :
    2 * dOut R0 (headL σ0 rShift u) ≤ dOut (mkRStar σ0 rShift R0) u + 1 := by
  let a := headL σ0 rShift u
  let S_out : Finset (Fin (L * p)) :=
    (R0.filter (fun e => e.1 = a)).image (fun e => finProdFinEquiv (σ0.symm e.2, rShift))
  let S_in : Finset (Fin (L * p)) :=
    (R0.filter (fun e => e.1 = a)).image (fun e => finProdFinEquiv (e.2, finRotate p rShift))
  have hcard1 : S_out.card = dOut R0 a := by
    rw [Finset.card_image_of_injOn]
    · rfl
    · intro e1 he1 e2 he2 h
      have h1 : e1.1 = a := (Finset.mem_filter.mp he1).2
      have h2 : e2.1 = a := (Finset.mem_filter.mp he2).2
      have hc := σ0.symm.injective (congrArg Prod.fst (finProdFinEquiv.injective h))
      exact Prod.ext (h1.trans h2.symm) hc
  have hcard2 : S_in.card = dOut R0 a := by
    rw [Finset.card_image_of_injOn]
    · rfl
    · intro e1 he1 e2 he2 h
      have h1 : e1.1 = a := (Finset.mem_filter.mp he1).2
      have h2 : e2.1 = a := (Finset.mem_filter.mp he2).2
      have hc := congrArg Prod.fst (finProdFinEquiv.injective h)
      exact Prod.ext (h1.trans h2.symm) hc
  have hdisj : Disjoint S_out S_in := by
    refine (sliceTout_disjoint_sliceTin hp rShift).mono ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
      exact Finset.mem_image.mpr ⟨σ0.symm e.2, Finset.mem_univ _, rfl⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
      exact Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, rfl⟩
  have hsub : (S_out ∪ S_in).erase u ⊆
      ((mkRStar σ0 rShift R0).filter (fun e => e.1 = u)).image Prod.snd := by
    intro v hv
    rw [Finset.mem_erase] at hv
    refine Finset.mem_image.mpr ⟨(u, v), ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨?_, rfl⟩
    rw [mkRStar, Finset.mem_filter, Finset.mem_product]
    rcases Finset.mem_union.mp hv.2 with hv1 | hv2
    · rcases Finset.mem_image.mp hv1 with ⟨e, he, rfl⟩
      rcases Finset.mem_filter.mp he with ⟨heR, he1⟩
      refine ⟨⟨hu, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)⟩,
        hv.1.symm, ?_⟩
      simpa [a, tailL_tout hp, ← he1] using heR
    · rcases Finset.mem_image.mp hv2 with ⟨e, he, rfl⟩
      rcases Finset.mem_filter.mp he with ⟨heR, he1⟩
      refine ⟨⟨hu, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)⟩,
        hv.1.symm, ?_⟩
      simpa [a, tailL_tin, ← he1] using heR
  have hle1 : (S_out ∪ S_in).card - 1 ≤ ((S_out ∪ S_in).erase u).card := Finset.pred_card_le_card_erase
  have hle2 : ((S_out ∪ S_in).erase u).card ≤ dOut (mkRStar σ0 rShift R0) u :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2, ← two_mul] at hle1
  dsimp only [a] at hle1
  omega

lemma mkRStar_dIn_ge {L p : ℕ} (hp : 2 ≤ p) (σ0 : Equiv.Perm (Fin L)) (rShift : Fin p)
    (R0 : Finset (Fin L × Fin L)) {v : Fin (L * p)}
    (hv : v ∈ sliceTout L p rShift ∪ sliceTin L p rShift) :
    2 * dIn R0 (tailL σ0 rShift v) ≤ dIn (mkRStar σ0 rShift R0) v + 1 := by
  let b := tailL σ0 rShift v
  let S_out : Finset (Fin (L * p)) :=
    (R0.filter (fun e => e.2 = b)).image (fun e => finProdFinEquiv (e.1, rShift))
  let S_in : Finset (Fin (L * p)) :=
    (R0.filter (fun e => e.2 = b)).image (fun e => finProdFinEquiv (σ0 e.1, finRotate p rShift))
  have hcard1 : S_out.card = dIn R0 b := by
    rw [Finset.card_image_of_injOn]
    · rfl
    · intro e1 he1 e2 he2 h
      have h1 : e1.2 = b := (Finset.mem_filter.mp he1).2
      have h2 : e2.2 = b := (Finset.mem_filter.mp he2).2
      have hc := congrArg Prod.fst (finProdFinEquiv.injective h)
      exact Prod.ext hc (h1.trans h2.symm)
  have hcard2 : S_in.card = dIn R0 b := by
    rw [Finset.card_image_of_injOn]
    · rfl
    · intro e1 he1 e2 he2 h
      have h1 : e1.2 = b := (Finset.mem_filter.mp he1).2
      have h2 : e2.2 = b := (Finset.mem_filter.mp he2).2
      have hc := σ0.injective (congrArg Prod.fst (finProdFinEquiv.injective h))
      exact Prod.ext hc (h1.trans h2.symm)
  have hdisj : Disjoint S_out S_in := by
    refine (sliceTout_disjoint_sliceTin hp rShift).mono ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
      exact Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, rfl⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
      exact Finset.mem_image.mpr ⟨σ0 e.1, Finset.mem_univ _, rfl⟩
  have hsub : (S_out ∪ S_in).erase v ⊆
      ((mkRStar σ0 rShift R0).filter (fun e => e.2 = v)).image Prod.fst := by
    intro u hu
    rw [Finset.mem_erase] at hu
    refine Finset.mem_image.mpr ⟨(u, v), ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨?_, rfl⟩
    rw [mkRStar, Finset.mem_filter, Finset.mem_product]
    rcases Finset.mem_union.mp hu.2 with hu1 | hu2
    · rcases Finset.mem_image.mp hu1 with ⟨e, he, rfl⟩
      rcases Finset.mem_filter.mp he with ⟨heR, he2⟩
      refine ⟨⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩), hv⟩,
        hu.1, ?_⟩
      simpa [b, headL_tout hp, ← he2] using heR
    · rcases Finset.mem_image.mp hu2 with ⟨e, he, rfl⟩
      rcases Finset.mem_filter.mp he with ⟨heR, he2⟩
      refine ⟨⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩), hv⟩,
        hu.1, ?_⟩
      simpa [b, headL_tin, ← he2] using heR
  have hle1 : (S_out ∪ S_in).card - 1 ≤ ((S_out ∪ S_in).erase v).card := Finset.pred_card_le_card_erase
  have hle2 : ((S_out ∪ S_in).erase v).card ≤ dIn (mkRStar σ0 rShift R0) v :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2, ← two_mul] at hle1
  dsimp only [b] at hle1
  omega

/-- Robust out-expansion of `mkRStar` on `Tout ∪ Tin`. -/
lemma mkRStar_exp {L p : ℕ} (hp : 2 ≤ p) (σ0 : Equiv.Perm (Fin L)) (rShift : Fin p)
    (R0 : Finset (Fin L × Fin L)) {α τ ν : ℝ}
    (hα0 : 0 < α) (hν0 : 0 < ν) (hντ : ν ≤ τ) (hτα : τ ≤ α / 600) (hτ1 : τ < 1)
    (hL_lb : (16 : ℝ) ≤ (ν / 4) * (L : ℝ))
    (hR0_deg : ∀ u : Fin L, (3 * α / 4) * (L : ℝ) ≤ (dOut R0 u : ℝ) ∧
      (3 * α / 4) * (L : ℝ) ≤ (dIn R0 u : ℝ))
    (hR0_exp : IsRobustOutExpander (ν / 4) (3 * τ) R0)
    (S : Finset (Fin (L * p)))
    (hS_sub : S ⊆ sliceTout L p rShift ∪ sliceTin L p rShift)
    (hS_lo : balTauStar τ * ((sliceTout L p rShift ∪ sliceTin L p rShift).card : ℝ) ≤ (S.card : ℝ))
    (hS_hi : (S.card : ℝ) ≤ (1 - balTauStar τ) * ((sliceTout L p rShift ∪ sliceTin L p rShift).card : ℝ)) :
    (S.card : ℝ) + balNuStar ν * ((sliceTout L p rShift ∪ sliceTin L p rShift).card : ℝ) ≤
      (((sliceTout L p rShift ∪ sliceTin L p rShift).filter (fun v =>
        balNuStar ν * ((sliceTout L p rShift ∪ sliceTin L p rShift).card : ℝ) ≤
          ((S.filter (fun u => (u, v) ∈ mkRStar σ0 rShift R0)).card : ℝ))).card : ℝ) := by
  let T := sliceTout L p rShift ∪ sliceTin L p rShift
  let R_star := mkRStar σ0 rShift R0
  let RN := T.filter (fun v =>
    balNuStar ν * (T.card : ℝ) ≤ ((S.filter (fun u => (u, v) ∈ R_star)).card : ℝ))
  have hTcard : (T.card : ℝ) = 2 * (L : ℝ) := by
    exact_mod_cast sliceUnion_card hp rShift
  have hnu_cube : balNuStar ν * (2 * (L : ℝ)) ≤ (ν / 4) * (L : ℝ) - 1 := by
    have hν1 : ν < 1 := lt_of_le_of_lt hντ hτ1
    have hsq : (ν / 4) ^ 2 ≤ 1 / 16 := by nlinarith
    have hcb : balNuStar ν = (ν / 4) * (ν / 4) ^ 2 := by unfold balNuStar; ring
    rw [hcb]
    have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have h1 : (ν / 4) * (ν / 4) ^ 2 * (2 * (L : ℝ)) ≤ (ν / 4) * (1 / 16) * (2 * (L : ℝ)) := by nlinarith
    linarith
  let A1 : Finset (Fin L) := S.image (headL σ0 rShift)
  have hS_le_2A1 : S.card ≤ 2 * A1.card := by
    have hsub : S ⊆ A1.biUnion (fun a =>
        {finProdFinEquiv (a, rShift), finProdFinEquiv (σ0 a, finRotate p rShift)}) := by
      intro u hu
      refine Finset.mem_biUnion.mpr ⟨headL σ0 rShift u, Finset.mem_image_of_mem _ hu, ?_⟩
      rcases Finset.mem_union.mp (hS_sub hu) with hu1 | hu2
      · rcases Finset.mem_image.mp hu1 with ⟨c, _, rfl⟩
        simp [headL_tout hp]
      · rcases Finset.mem_image.mp hu2 with ⟨c, _, rfl⟩
        simp [headL_tin]
    calc S.card ≤ (A1.biUnion (fun a =>
            {finProdFinEquiv (a, rShift), finProdFinEquiv (σ0 a, finRotate p rShift)})).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ _a ∈ A1, 2 := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_le_two)
      _ = 2 * A1.card := by simp [mul_comm]
  have hdeg_from_A1 : ∀ v ∈ T,
      ((inNbrs R0 (tailL σ0 rShift v) ∩ A1).card : ℝ) - 1 ≤
        ((S.filter (fun u => (u, v) ∈ R_star)).card : ℝ) := by
    intro v hv
    have hchoose : ∀ a ∈ inNbrs R0 (tailL σ0 rShift v) ∩ A1,
        ∃ u ∈ S, headL σ0 rShift u = a := fun a ha => by
      rcases Finset.mem_image.mp (Finset.mem_inter.mp ha).2 with ⟨u, huS, hua⟩
      exact ⟨u, huS, hua⟩
    classical
    choose f hfS hfa using hchoose
    let img := (inNbrs R0 (tailL σ0 rShift v) ∩ A1).attach.image (fun x => f x.1 x.2)
    have himg_card : img.card = (inNbrs R0 (tailL σ0 rShift v) ∩ A1).card := by
      rw [Finset.card_image_of_injective, Finset.card_attach]
      intro x y hxy; dsimp only at hxy; apply Subtype.ext; rw [← hfa x.1 x.2, ← hfa y.1 y.2, hxy]
    have himg_sub : img.erase v ⊆ S.filter (fun u => (u, v) ∈ R_star) := by
      intro u hu
      rw [Finset.mem_erase] at hu
      rcases Finset.mem_image.mp hu.2 with ⟨⟨a, ha⟩, _, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨hfS a ha, ?_⟩
      dsimp only [R_star]; rw [mkRStar, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hS_sub (hfS a ha), hv⟩, hu.1, ?_⟩
      rw [hfa a ha]
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
    have hnat : (inNbrs R0 (tailL σ0 rShift v) ∩ A1).card - 1 ≤
        (S.filter (fun u => (u, v) ∈ R_star)).card := by
      rw [← himg_card]
      exact Finset.pred_card_le_card_erase.trans (Finset.card_le_card himg_sub)
    have hnat' : (inNbrs R0 (tailL σ0 rShift v) ∩ A1).card ≤
        (S.filter (fun u => (u, v) ∈ R_star)).card + 1 := by omega
    have hreal : ((inNbrs R0 (tailL σ0 rShift v) ∩ A1).card : ℝ) ≤
        ((S.filter (fun u => (u, v) ∈ R_star)).card : ℝ) + 1 := by exact_mod_cast hnat'
    linarith
  have hlift_RN : ∀ B : Finset (Fin L),
      (∀ b ∈ B, (ν / 4) * (L : ℝ) ≤ ((inNbrs R0 b ∩ A1).card : ℝ)) →
      2 * B.card ≤ RN.card := by
    intro B hB
    let B_out := B.image (fun b => finProdFinEquiv (σ0.symm b, rShift))
    let B_in := B.image (fun b => finProdFinEquiv (b, finRotate p rShift))
    have hc1 : B_out.card = B.card := Finset.card_image_of_injective _ fun _ _ h =>
      σ0.symm.injective (congrArg Prod.fst (finProdFinEquiv.injective h))
    have hc2 : B_in.card = B.card := Finset.card_image_of_injective _ fun _ _ h =>
      congrArg Prod.fst (finProdFinEquiv.injective h)
    have hdisj : Disjoint B_out B_in :=
      (sliceTout_disjoint_sliceTin hp rShift).mono
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    have hsub : B_out ∪ B_in ⊆ RN := by
      intro v hv
      rw [Finset.mem_filter]
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · rcases Finset.mem_image.mp hv1 with ⟨b, hb, rfl⟩
        have hvT : finProdFinEquiv (σ0.symm b, rShift) ∈ T :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        refine ⟨hvT, ?_⟩
        have h1 := hdeg_from_A1 _ hvT
        rw [tailL_tout hp, Equiv.apply_symm_apply] at h1
        have h2 := hB b hb; rw [hTcard]; linarith
      · rcases Finset.mem_image.mp hv2 with ⟨b, hb, rfl⟩
        have hvT : finProdFinEquiv (b, finRotate p rShift) ∈ T :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        refine ⟨hvT, ?_⟩
        have h1 := hdeg_from_A1 _ hvT
        rw [tailL_tin] at h1
        have h2 := hB b hb; rw [hTcard]; linarith
    calc 2 * B.card = B_out.card + B_in.card := by rw [hc1, hc2, two_mul]
      _ = (B_out ∪ B_in).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ RN.card := Finset.card_le_card hsub
  change (S.card : ℝ) + balNuStar ν * (T.card : ℝ) ≤ (RN.card : ℝ)
  by_cases hA1 : (A1.card : ℝ) ≤ (1 - 3 * τ) * (L : ℝ)
  · have hA1_lo : (3 * τ) * (Fintype.card (Fin L) : ℝ) ≤ (A1.card : ℝ) := by
      have hS2 : (S.card : ℝ) ≤ 2 * (A1.card : ℝ) := by exact_mod_cast hS_le_2A1
      simp only [Fintype.card_fin]; rw [hTcard, balTauStar] at hS_lo; linarith
    have hexp := hR0_exp.2.2 A1 hA1_lo (by simpa [Fintype.card_fin] using hA1)
    simp only [Fintype.card_fin] at hexp
    have hRN := hlift_RN (robustOutNbrs (ν / 4) R0 A1) fun b hb => by
      simpa [Fintype.card_fin] using (Finset.mem_filter.mp hb).2
    have hRN_r : 2 * ((robustOutNbrs (ν / 4) R0 A1).card : ℝ) ≤ (RN.card : ℝ) := by exact_mod_cast hRN
    have hS2 : (S.card : ℝ) ≤ 2 * (A1.card : ℝ) := by exact_mod_cast hS_le_2A1
    rw [hTcard]; linarith
  · push_neg at hA1
    have hall : ∀ b ∈ (Finset.univ : Finset (Fin L)),
        (ν / 4) * (L : ℝ) ≤ ((inNbrs R0 b ∩ A1).card : ℝ) := by
      intro b _
      have hdin_eq : (inNbrs R0 b).card = dIn R0 b := by
        rw [inNbrs, dIn]
        refine Finset.card_bij (fun u _ => (u, b)) ?_ ?_ ?_
        · intro u hu; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩
        · intro u1 _ u2 _ h; exact congrArg Prod.fst h
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heR, rfl⟩
          exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heR⟩, Prod.ext rfl rfl⟩
      have hcov : (inNbrs R0 b).card ≤ (inNbrs R0 b ∩ A1).card + (Finset.univ \ A1).card := by
        have hsub : inNbrs R0 b ⊆ (inNbrs R0 b ∩ A1) ∪ (Finset.univ \ A1) := by
          intro x hx
          by_cases hxa : x ∈ A1
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxa⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxa⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hsdiff : (Finset.univ \ A1).card = L - A1.card := by
        rw [Finset.card_sdiff (Finset.subset_univ A1), Finset.card_univ, Fintype.card_fin]
      have hA1_le_L : A1.card ≤ L := by simpa [Fintype.card_fin] using Finset.card_le_univ A1
      have hcov_r : (dIn R0 b : ℝ) ≤ ((inNbrs R0 b ∩ A1).card : ℝ) + ((L : ℝ) - (A1.card : ℝ)) := by
        rw [← hdin_eq]
        have h1 : (inNbrs R0 b).card + A1.card ≤ (inNbrs R0 b ∩ A1).card + L := by omega
        have h2 : ((inNbrs R0 b).card : ℝ) + (A1.card : ℝ) ≤ ((inNbrs R0 b ∩ A1).card : ℝ) + (L : ℝ) := by
          exact_mod_cast h1
        linarith
      have hdeg_b := (hR0_deg b).2
      have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      nlinarith
    have hRN := hlift_RN Finset.univ hall
    have hRN_r : 2 * (L : ℝ) ≤ (RN.card : ℝ) := by
      have : 2 * (Finset.univ : Finset (Fin L)).card ≤ RN.card := hRN
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    rw [hTcard] at hS_hi ⊢; rw [balTauStar] at hS_hi
    have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have hnu_lt : balNuStar ν ≤ 6 * τ := by
      have hν1 : ν < 1 := lt_of_le_of_lt hντ hτ1
      unfold balNuStar; nlinarith [sq_nonneg (ν / 4)]
    nlinarith

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.Asm
