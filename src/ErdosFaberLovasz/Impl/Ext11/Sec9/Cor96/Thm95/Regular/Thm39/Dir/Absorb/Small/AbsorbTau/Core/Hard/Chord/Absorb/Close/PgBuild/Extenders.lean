import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild.Params
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice.PairSample

/-!
# Cyclic (`BcPE`) and reduced-digraph (`BrPE`) path-system extenders (`Close/PgBuild`)
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice

section Extenders

private lemma card_star_out_eq {V : Type} [DecidableEq V] (E : Finset (V × V)) (u : V) (P : Finset V) :
    (E.filter (fun e => e.1 = u ∧ e.2 ∈ P)).card = (P.filter (fun w => (u, w) ∈ E)).card := by
  refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
  · intro e he; rcases Finset.mem_filter.mp he with ⟨hE, h1, h2⟩
    refine Finset.mem_filter.mpr ⟨h2, ?_⟩
    cases e; dsimp at h1 ⊢; subst h1; exact hE
  · intro _ h1 _ h2 hs
    exact Prod.ext ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm) hs
  · intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwP, hwE⟩
    exact ⟨(u, w), Finset.mem_filter.mpr ⟨hwE, rfl, hwP⟩, rfl⟩

private lemma card_star_in_eq {V : Type} [DecidableEq V] (E : Finset (V × V)) (w : V) (P : Finset V) :
    (E.filter (fun e => e.2 = w ∧ e.1 ∈ P)).card = (P.filter (fun u => (u, w) ∈ E)).card := by
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he; rcases Finset.mem_filter.mp he with ⟨hE, h2, h1⟩
    refine Finset.mem_filter.mpr ⟨h1, ?_⟩
    cases e; dsimp at h2 ⊢; subst h2; exact hE
  · intro _ h1 _ h2 hf
    exact Prod.ext hf ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm)
  · intro u hu; rcases Finset.mem_filter.mp hu with ⟨huP, huE⟩
    exact ⟨(u, w), Finset.mem_filter.mpr ⟨huE, rfl, huP⟩, rfl⟩

set_option maxHeartbeats 400000 in
/-- Single cyclic pair Bernoulli sampling for `BcPE`. -/
lemma sample_BcPE_pair {d ηPE : ℝ} (hd : 0 < d) (hd1 : d < 1) (hηPE : 0 < ηPE) :
    ∃ m0 : ℕ, ∀ {V : Type} [DecidableEq V] (m : ℕ), m0 ≤ m →
      ∀ (D' : Finset (V × V)) (A B : Finset V) (styA styB : Fin 50 → Finset V),
        A.card = m → B.card = m →
        (∀ b, styA b ⊆ A) → (∀ b, styB b ⊆ B) →
        (∀ b u, u ∈ A → ((d / 2) / 65) * (m : ℝ) ≤ ((styB b).filter (fun w => (u, w) ∈ D')).card) →
        (∀ b w, w ∈ B → ((d / 2) / 65) * (m : ℝ) ≤ ((styA b).filter (fun u => (u, w) ∈ D')).card) →
        ∃ F : Finset (V × V),
          F ⊆ D'.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B) ∧
          (∀ u ∈ A, ((F.filter (fun e => e.1 = u)).card : ℝ) ≤ 3 * closeRhoCA (d / 2) ηPE * (m : ℝ)) ∧
          (∀ w ∈ B, ((F.filter (fun e => e.2 = w)).card : ℝ) ≤ 3 * closeRhoCA (d / 2) ηPE * (m : ℝ)) ∧
          (∀ b u, u ∈ A →
            (closeRhoCA (d / 2) ηPE * (d / 2) / 50) * (m : ℝ) ≤
              (((styB b).filter (fun w => (u, w) ∈ F)).card : ℝ)) ∧
          (∀ b w, w ∈ B →
            (closeRhoCA (d / 2) ηPE * (d / 2) / 50) * (m : ℝ) ≤
              (((styA b).filter (fun u => (u, w) ∈ F)).card : ℝ)) ∧
          (∀ X Y : Finset V, X ⊆ A → Y ⊆ B →
            (closeTau0 (d / 2) ηPE / 2) * (m : ℝ) ≤ (X.card : ℝ) →
            (closeTau0 (d / 2) ηPE / 2) * (m : ℝ) ≤ (Y.card : ℝ) →
            ((closeRhoCA (d / 2) ηPE / 4) * pairDensity D' X Y -
              closeRhoCA (d / 2) ηPE * (d / 2) / 32) * (X.card : ℝ) * (Y.card : ℝ) ≤
              (pairArcCard F X Y : ℝ)) := by
  let ρ : ℝ := closeRhoCA (d / 2) ηPE
  let τ : ℝ := closeTau0 (d / 2) ηPE
  let p : ℝ := 2 * ρ
  have hρ0 : 0 < ρ := closeRhoCA_pos (by linarith) hηPE
  have hτ0 : 0 < τ := closeTau0_pos (by linarith) hηPE
  have hρ_le : ρ ≤ (d / 2) / 8 := min_le_right _ _
  have hp0 : 0 < p := by dsimp [p]; linarith
  have hp1 : p < 1 := by dsimp [p]; linarith
  obtain ⟨m1, hm1⟩ := nat_exp_bound ((3 / 8 : ℝ) * ρ ^ 2) (by positivity)
  obtain ⟨m2, hm2⟩ := nat_sq_exp_bound (ρ * d / 1170) (by positivity)
  obtain ⟨m3, hm3⟩ := four_pow_exp_sq_bound (ρ * d * τ ^ 2 / 576) (by positivity)
  refine ⟨max (max m1 m2) (max m3 50), fun {V} _ m hm D' A B styA styB hA hB hstyA hstyB hout hin => ?_⟩
  let E : Finset (V × V) := D'.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)
  let U1 : Finset (Finset (V × V)) :=
    (A.image fun u => E.filter (fun e => e.1 = u)).filter (fun S => 3 * ρ * (m : ℝ) ≤ (S.card : ℝ))
  let U2 : Finset (Finset (V × V)) :=
    (B.image fun w => E.filter (fun e => e.2 = w)).filter (fun S => 3 * ρ * (m : ℝ) ≤ (S.card : ℝ))
  let U : Finset (Finset (V × V)) := U1 ∪ U2
  let L1 : Finset (Finset (V × V)) :=
    (A ×ˢ (Finset.univ : Finset (Fin 50))).image fun q => E.filter (fun e => e.1 = q.1 ∧ e.2 ∈ styB q.2)
  let L2 : Finset (Finset (V × V)) :=
    (B ×ˢ (Finset.univ : Finset (Fin 50))).image fun q => E.filter (fun e => e.2 = q.1 ∧ e.1 ∈ styA q.2)
  let L3 : Finset (Finset (V × V)) :=
    ((A.powerset ×ˢ B.powerset).filter fun q =>
      (τ / 2) * (m : ℝ) ≤ (q.1.card : ℝ) ∧ (τ / 2) * (m : ℝ) ≤ (q.2.card : ℝ) ∧
      d / 16 ≤ pairDensity D' q.1 q.2).image fun q => E.filter (fun e => e.1 ∈ q.1 ∧ e.2 ∈ q.2)
  let Lfam : Finset (Finset (V × V)) := (L1 ∪ L2) ∪ L3
  have hU_sub : ∀ S ∈ U, S ⊆ E := by
    intro S hS; rcases Finset.mem_union.mp hS with h | h
    · rcases Finset.mem_image.mp (Finset.mem_filter.mp h).1 with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
    · rcases Finset.mem_image.mp (Finset.mem_filter.mp h).1 with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
  have hL_sub : ∀ S ∈ Lfam, S ⊆ E := by
    intro S hS; rcases Finset.mem_union.mp hS with h12 | h3
    · rcases Finset.mem_union.mp h12 with h | h <;>
        (rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _)
    · rcases Finset.mem_image.mp h3 with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
  have hU_prob : (∑ S ∈ U, Real.exp (-(p * (S.card : ℝ)) / 16)) < 1 / 4 := by
    have hcardU : (U.card : ℝ) ≤ 2 * (m : ℝ) := by
      have h1 : U1.card ≤ m := (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq hA)
      have h2 : U2.card ≤ m := (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq hB)
      have h3 : U.card ≤ 2 * m := (Finset.card_union_le U1 U2).trans (by omega)
      exact_mod_cast h3
    have hterm : ∀ S ∈ U, Real.exp (-(p * (S.card : ℝ)) / 16) ≤ Real.exp (-((3 / 8 : ℝ) * ρ ^ 2) * (m : ℝ)) := by
      intro S hS
      have hge : 3 * ρ * (m : ℝ) ≤ (S.card : ℝ) := by
        rcases Finset.mem_union.mp hS with h | h <;> exact (Finset.mem_filter.mp h).2
      exact Real.exp_le_exp.mpr (by dsimp [p]; nlinarith)
    calc ∑ S ∈ U, Real.exp (-(p * (S.card : ℝ)) / 16)
        ≤ ∑ _S ∈ U, Real.exp (-((3 / 8 : ℝ) * ρ ^ 2) * (m : ℝ)) := Finset.sum_le_sum hterm
      _ = (U.card : ℝ) * Real.exp (-((3 / 8 : ℝ) * ρ ^ 2) * (m : ℝ)) := by simp
      _ ≤ 2 * (m : ℝ) * Real.exp (-((3 / 8 : ℝ) * ρ ^ 2) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hcardU (Real.exp_pos _).le
      _ < 1 / 4 := hm1 m (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm)
  have hL12_prob : (∑ S ∈ L1 ∪ L2, Real.exp (-(p * (S.card : ℝ)) / 18)) < 1 / 4 := by
    have hcard : ((L1 ∪ L2).card : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
      have h1 : L1.card ≤ m * 50 := Finset.card_image_le.trans (by simp [hA])
      have h2 : L2.card ≤ m * 50 := Finset.card_image_le.trans (by simp [hB])
      have hm50 : 50 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
      have h3 : (L1 ∪ L2).card ≤ 2 * m ^ 2 := (Finset.card_union_le L1 L2).trans (by nlinarith)
      exact_mod_cast h3
    have hterm : ∀ S ∈ L1 ∪ L2, Real.exp (-(p * (S.card : ℝ)) / 18) ≤ Real.exp (-(ρ * d / 1170) * (m : ℝ)) := by
      intro S hS
      have hSge : ((d / 2) / 65) * (m : ℝ) ≤ (S.card : ℝ) := by
        rcases Finset.mem_union.mp hS with h | h
        · rcases Finset.mem_image.mp h with ⟨⟨u, b⟩, hub, rfl⟩
          have hu : u ∈ A := (Finset.mem_product.mp hub).1
          rw [card_star_out_eq]
          have heq : (styB b).filter (fun w => (u, w) ∈ E) = (styB b).filter (fun w => (u, w) ∈ D') := by
            ext w; simp only [E, Finset.mem_filter]
            exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hu, hstyB b h1⟩⟩
          rw [heq]; exact hout b u hu
        · rcases Finset.mem_image.mp h with ⟨⟨w, b⟩, hwb, rfl⟩
          have hw : w ∈ B := (Finset.mem_product.mp hwb).1
          rw [card_star_in_eq]
          have heq : (styA b).filter (fun u => (u, w) ∈ E) = (styA b).filter (fun u => (u, w) ∈ D') := by
            ext u; simp only [E, Finset.mem_filter]
            exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hstyA b h1, hw⟩⟩
          rw [heq]; exact hin b w hw
      exact Real.exp_le_exp.mpr (by dsimp [p]; nlinarith)
    calc ∑ S ∈ L1 ∪ L2, Real.exp (-(p * (S.card : ℝ)) / 18)
        ≤ ∑ _S ∈ L1 ∪ L2, Real.exp (-(ρ * d / 1170) * (m : ℝ)) := Finset.sum_le_sum hterm
      _ = ((L1 ∪ L2).card : ℝ) * Real.exp (-(ρ * d / 1170) * (m : ℝ)) := by simp
      _ ≤ 2 * (m : ℝ) ^ 2 * Real.exp (-(ρ * d / 1170) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ < 1 / 4 := hm2 m (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm)
  have hL3_prob : (∑ S ∈ L3, Real.exp (-(p * (S.card : ℝ)) / 18)) < 1 / 4 := by
    have hcard : (L3.card : ℝ) ≤ (4 : ℝ) ^ m := by
      have h1 : L3.card ≤ 4 ^ m := Finset.card_image_le.trans
        ((Finset.card_filter_le _ _).trans (by
          rw [Finset.card_product, Finset.card_powerset, Finset.card_powerset, hA, hB, ← mul_pow]; norm_num))
      exact_mod_cast h1
    have hterm : ∀ S ∈ L3, Real.exp (-(p * (S.card : ℝ)) / 18) ≤ Real.exp (-(ρ * d * τ ^ 2 / 576) * (m : ℝ) ^ 2) := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨⟨X, Y⟩, hXY, rfl⟩
      rcases Finset.mem_filter.mp hXY with ⟨hprod, hXc, hYc, hdens⟩
      have hXA : X ⊆ A := Finset.mem_powerset.mp (Finset.mem_product.mp hprod).1
      have hYB : Y ⊆ B := Finset.mem_powerset.mp (Finset.mem_product.mp hprod).2
      have hSeq : E.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) = D'.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) := by
        ext e; simp only [E, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, hXA h2, hYB h3⟩, h2, h3⟩⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by omega : 0 < 50) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm)
      have hXYpos : 0 < (X.card : ℝ) * (Y.card : ℝ) := mul_pos (by nlinarith) (by nlinarith)
      have hcard_ge : (d / 16) * ((X.card : ℝ) * (Y.card : ℝ)) ≤ ((E.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) := by
        rw [hSeq]; change _ ≤ (pairArcCard D' X Y : ℝ)
        have := (le_div_iff₀ hXYpos).mp hdens; linarith
      have hXY_ge : (τ / 2) * (m : ℝ) * ((τ / 2) * (m : ℝ)) ≤ (X.card : ℝ) * (Y.card : ℝ) :=
        mul_le_mul hXc hYc (by positivity) (by positivity)
      have hcard_m : (d * τ ^ 2 / 64) * (m : ℝ) ^ 2 ≤ ((E.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) := by
        have h1 : (d / 16) * ((τ / 2) * (m : ℝ) * ((τ / 2) * (m : ℝ))) ≤ (d / 16) * ((X.card : ℝ) * (Y.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hXY_ge (by positivity)
        have h2 : (d / 16) * ((τ / 2) * (m : ℝ) * ((τ / 2) * (m : ℝ))) = (d * τ ^ 2 / 64) * (m : ℝ) ^ 2 := by ring
        linarith only [h1, h2, hcard_ge]
      refine Real.exp_le_exp.mpr ?_
      have h3 : (2 * ρ) * ((d * τ ^ 2 / 64) * (m : ℝ) ^ 2) ≤ (2 * ρ) * ((E.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard_m (by positivity)
      dsimp [p]; linarith only [h3]
    calc ∑ S ∈ L3, Real.exp (-(p * (S.card : ℝ)) / 18)
        ≤ ∑ _S ∈ L3, Real.exp (-(ρ * d * τ ^ 2 / 576) * (m : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (L3.card : ℝ) * Real.exp (-(ρ * d * τ ^ 2 / 576) * (m : ℝ) ^ 2) := by simp
      _ ≤ (4 : ℝ) ^ m * Real.exp (-(ρ * d * τ ^ 2 / 576) * (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ < 1 / 4 := hm3 m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm)
  have hL_prob : (∑ S ∈ Lfam, Real.exp (-(p * (S.card : ℝ)) / 18)) < 1 / 2 := by
    have hle := finset_sum_union_le' (L1 ∪ L2) L3 (fun S => Real.exp (-(p * (S.card : ℝ)) / 18))
      (fun _ => (Real.exp_pos _).le)
    linarith only [hle, hL12_prob, hL3_prob]
  obtain ⟨F, hF_sub, hF_U, hF_L⟩ := exists_good_bern_subset hp0 hp1 E U Lfam hU_sub hL_sub
    (by linarith only [hU_prob, hL_prob])
  refine ⟨F, hF_sub, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    set Su := E.filter (fun e => e.1 = u)
    have hint : F ∩ Su = F.filter (fun e => e.1 = u) := by
      ext e; simp only [Su, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hF_sub h1, h2⟩⟩
    rw [← hint]
    by_cases hge : 3 * ρ * (m : ℝ) ≤ (Su.card : ℝ)
    · have hmem : Su ∈ U := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hu, hge⟩)
      have hSu_le : Su.card ≤ m := (Finset.card_le_card_of_injOn Prod.snd
        (fun _ he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2)
        (fun _ h1 _ h2 hs => Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) hs)).trans_eq hB
      have hSuR : (Su.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hSu_le
      have hb := hF_U Su hmem
      dsimp [p] at hb; nlinarith only [hb, hSuR, hρ0]
    · have hle : ((F ∩ Su).card : ℝ) ≤ (Su.card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      linarith only [hle, hge]
  · intro w hw
    set Sw := E.filter (fun e => e.2 = w)
    have hint : F ∩ Sw = F.filter (fun e => e.2 = w) := by
      ext e; simp only [Sw, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hF_sub h1, h2⟩⟩
    rw [← hint]
    by_cases hge : 3 * ρ * (m : ℝ) ≤ (Sw.card : ℝ)
    · have hmem : Sw ∈ U := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hw, hge⟩)
      have hSw_le : Sw.card ≤ m := (Finset.card_le_card_of_injOn Prod.fst
        (fun _ he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1)
        (fun _ h1 _ h2 hf => Prod.ext hf ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))).trans_eq hA
      have hSwR : (Sw.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hSw_le
      have hb := hF_U Sw hmem
      dsimp [p] at hb; nlinarith only [hb, hSwR, hρ0]
    · have hle : ((F ∩ Sw).card : ℝ) ≤ (Sw.card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      linarith only [hle, hge]
  · intro b u hu
    set S := E.filter (fun e => e.1 = u ∧ e.2 ∈ styB b)
    have hmem : S ∈ Lfam := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(u, b), Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩, rfl⟩))
    have hb := hF_L S hmem
    have heqS : (styB b).filter (fun w => (u, w) ∈ E) = (styB b).filter (fun w => (u, w) ∈ D') := by
      ext w; simp only [E, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hu, hstyB b h1⟩⟩
    rw [card_star_out_eq, heqS] at hb
    have hF_eq : (F ∩ S).card = ((styB b).filter (fun w => (u, w) ∈ F)).card := by
      rw [← card_star_out_eq]; congr 1; ext e
      simp only [S, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hF_sub h1, h2⟩⟩
    rw [hF_eq] at hb
    have ho := hout b u hu
    dsimp [p] at hb; nlinarith only [hb, ho, hρ0, hd]
  · intro b w hw
    set S := E.filter (fun e => e.2 = w ∧ e.1 ∈ styA b)
    have hmem : S ∈ Lfam := Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(w, b), Finset.mem_product.mpr ⟨hw, Finset.mem_univ _⟩, rfl⟩))
    have hb := hF_L S hmem
    have heqS : (styA b).filter (fun u => (u, w) ∈ E) = (styA b).filter (fun u => (u, w) ∈ D') := by
      ext u; simp only [E, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hstyA b h1, hw⟩⟩
    rw [card_star_in_eq, heqS] at hb
    have hF_eq : (F ∩ S).card = ((styA b).filter (fun u => (u, w) ∈ F)).card := by
      rw [← card_star_in_eq]; congr 1; ext e
      simp only [S, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hF_sub h1, h2⟩⟩
    rw [hF_eq] at hb
    have hi := hin b w hw
    dsimp [p] at hb; nlinarith only [hb, hi, hρ0, hd]
  · intro X Y hXA hYB hXc hYc
    by_cases hdens : d / 16 ≤ pairDensity D' X Y
    · set S := E.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)
      have hmem : S ∈ Lfam := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(X, Y),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hXA,
          Finset.mem_powerset.mpr hYB⟩, hXc, hYc, hdens⟩, rfl⟩)
      have hb := hF_L S hmem
      have hSeq : S = D'.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) := by
        ext e; simp only [S, E, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, hXA h2, hYB h3⟩, h2, h3⟩⟩
      have hFeq : F ∩ S = F.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) := by
        ext e; simp only [S, Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hF_sub h1, h2⟩⟩
      rw [hFeq, hSeq] at hb
      change (2 / 3 : ℝ) * (p * (pairArcCard D' X Y : ℝ)) ≤ (pairArcCard F X Y : ℝ) at hb
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by omega : 0 < 50) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm)
      have hXYpos : 0 < (X.card : ℝ) * (Y.card : ℝ) :=
        mul_pos (by nlinarith only [hXc, hτ0, hm_pos]) (by nlinarith only [hYc, hτ0, hm_pos])
      have hmul : pairDensity D' X Y * ((X.card : ℝ) * (Y.card : ℝ)) = (pairArcCard D' X Y : ℝ) :=
        div_mul_cancel₀ _ hXYpos.ne'
      dsimp [p] at hb
      have h0 : 0 ≤ (pairArcCard D' X Y : ℝ) := by positivity
      have h1 : (ρ / 4) * (pairArcCard D' X Y : ℝ) ≤ (pairArcCard F X Y : ℝ) := by
        have h1a : (ρ / 4) * (pairArcCard D' X Y : ℝ) ≤ (2 / 3 : ℝ) * (2 * ρ * (pairArcCard D' X Y : ℝ)) := by
          have : 0 ≤ ρ * (pairArcCard D' X Y : ℝ) := mul_nonneg hρ0.le h0
          linarith only [this]
        exact h1a.trans hb
      have h2 : ((ρ / 4) * pairDensity D' X Y - ρ * (d / 2) / 32) * (X.card : ℝ) * (Y.card : ℝ) ≤
          (ρ / 4) * (pairArcCard D' X Y : ℝ) := by
        have hsub : 0 ≤ (ρ * (d / 2) / 32) * ((X.card : ℝ) * (Y.card : ℝ)) := by positivity
        have hrew : ((ρ / 4) * pairDensity D' X Y - ρ * (d / 2) / 32) * (X.card : ℝ) * (Y.card : ℝ) =
            (ρ / 4) * (pairDensity D' X Y * ((X.card : ℝ) * (Y.card : ℝ))) -
              (ρ * (d / 2) / 32) * ((X.card : ℝ) * (Y.card : ℝ)) := by ring
        rw [hrew, hmul]; linarith only [hsub]
      linarith only [h1, h2]
    · push_neg at hdens
      have hnonpos : (ρ / 4) * pairDensity D' X Y - ρ * (d / 2) / 32 ≤ 0 := by
        have h1 : (ρ / 4) * pairDensity D' X Y ≤ (ρ / 4) * (d / 16) :=
          mul_le_mul_of_nonneg_left hdens.le (by positivity)
        linarith only [h1]
      have hXY0 : 0 ≤ (X.card : ℝ) * (Y.card : ℝ) := by positivity
      have h1 : ((ρ / 4) * pairDensity D' X Y - ρ * (d / 2) / 32) * (X.card : ℝ) * (Y.card : ℝ) ≤ 0 := by
        rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hnonpos hXY0
      have h2 : (0 : ℝ) ≤ (pairArcCard F X Y : ℝ) := by positivity
      linarith only [h1, h2]

/-- Single reduced-digraph pair Bernoulli sampling for `BrPE`. -/
lemma sample_BrPE_pair {d dR : ℝ} (hd : 0 < d) (hdR0 : 0 < dR) (hdR1 : dR < 1) :
    ∃ m0 : ℕ, ∀ {V : Type} [DecidableEq V] (m : ℕ), m0 ≤ m →
      ∀ (D'' : Finset (V × V)) (A B : Finset V),
        A.card = m → B.card = m →
        (∀ X Y : Finset V, X ⊆ A → Y ⊆ B → (m : ℝ) / 5 ≤ (X.card : ℝ) → (m : ℝ) / 5 ≤ (Y.card : ℝ) →
          (3 / 4 : ℝ) * d * (X.card : ℝ) * (Y.card : ℝ) ≤ (pairArcCard D'' X Y : ℝ)) →
        ∃ F : Finset (V × V),
          F ⊆ D''.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B) ∧
          (∀ u ∈ A, ((F.filter (fun e => e.1 = u)).card : ℝ) ≤ (3 / 2 : ℝ) * dR * (m : ℝ)) ∧
          (∀ w ∈ B, ((F.filter (fun e => e.2 = w)).card : ℝ) ≤ (3 / 2 : ℝ) * dR * (m : ℝ)) ∧
          (∀ X Y : Finset V, X ⊆ A → Y ⊆ B → (m : ℝ) / 5 ≤ (X.card : ℝ) → (m : ℝ) / 5 ≤ (Y.card : ℝ) →
            (dR * d / 4) * (X.card : ℝ) * (Y.card : ℝ) ≤ (pairArcCard F X Y : ℝ)) := by
  obtain ⟨m1, hm1⟩ := nat_exp_bound ((3 / 32 : ℝ) * dR ^ 2) (by positivity)
  obtain ⟨m2, hm2⟩ := four_pow_exp_sq_bound (dR * d / 600) (by positivity)
  refine ⟨max m1 (max m2 10), fun {V} _ m hm D'' A B hA hB hdense => ?_⟩
  let E : Finset (V × V) := D''.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)
  let U1 : Finset (Finset (V × V)) :=
    (A.image fun u => E.filter (fun e => e.1 = u)).filter (fun S => (3 / 2 : ℝ) * dR * (m : ℝ) ≤ (S.card : ℝ))
  let U2 : Finset (Finset (V × V)) :=
    (B.image fun w => E.filter (fun e => e.2 = w)).filter (fun S => (3 / 2 : ℝ) * dR * (m : ℝ) ≤ (S.card : ℝ))
  let U : Finset (Finset (V × V)) := U1 ∪ U2
  let Lfam : Finset (Finset (V × V)) :=
    ((A.powerset ×ˢ B.powerset).filter fun q =>
      (m : ℝ) / 5 ≤ (q.1.card : ℝ) ∧ (m : ℝ) / 5 ≤ (q.2.card : ℝ)).image fun q =>
      E.filter (fun e => e.1 ∈ q.1 ∧ e.2 ∈ q.2)
  have hU_sub : ∀ S ∈ U, S ⊆ E := by
    intro S hS; rcases Finset.mem_union.mp hS with h | h <;>
      (rcases Finset.mem_image.mp (Finset.mem_filter.mp h).1 with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _)
  have hL_sub : ∀ S ∈ Lfam, S ⊆ E := by
    intro S hS; rcases Finset.mem_image.mp hS with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
  have hU_prob : (∑ S ∈ U, Real.exp (-(dR * (S.card : ℝ)) / 16)) < 1 / 4 := by
    have hcardU : (U.card : ℝ) ≤ 2 * (m : ℝ) := by
      have h1 : U1.card ≤ m := (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq hA)
      have h2 : U2.card ≤ m := (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq hB)
      exact_mod_cast (Finset.card_union_le U1 U2).trans (by omega : U1.card + U2.card ≤ 2 * m)
    have hterm : ∀ S ∈ U, Real.exp (-(dR * (S.card : ℝ)) / 16) ≤ Real.exp (-((3 / 32 : ℝ) * dR ^ 2) * (m : ℝ)) := by
      intro S hS
      have hge : (3 / 2 : ℝ) * dR * (m : ℝ) ≤ (S.card : ℝ) := by
        rcases Finset.mem_union.mp hS with h | h <;> exact (Finset.mem_filter.mp h).2
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc ∑ S ∈ U, Real.exp (-(dR * (S.card : ℝ)) / 16)
        ≤ ∑ _S ∈ U, Real.exp (-((3 / 32 : ℝ) * dR ^ 2) * (m : ℝ)) := Finset.sum_le_sum hterm
      _ = (U.card : ℝ) * Real.exp (-((3 / 32 : ℝ) * dR ^ 2) * (m : ℝ)) := by simp
      _ ≤ 2 * (m : ℝ) * Real.exp (-((3 / 32 : ℝ) * dR ^ 2) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hcardU (Real.exp_pos _).le
      _ < 1 / 4 := hm1 m (le_trans (le_max_left _ _) hm)
  have hL_prob : (∑ S ∈ Lfam, Real.exp (-(dR * (S.card : ℝ)) / 18)) < 1 / 4 := by
    have hcard : (Lfam.card : ℝ) ≤ (4 : ℝ) ^ m := by
      have h1 : Lfam.card ≤ 4 ^ m := Finset.card_image_le.trans
        ((Finset.card_filter_le _ _).trans (by
          rw [Finset.card_product, Finset.card_powerset, Finset.card_powerset, hA, hB, ← mul_pow]; norm_num))
      exact_mod_cast h1
    have hterm : ∀ S ∈ Lfam, Real.exp (-(dR * (S.card : ℝ)) / 18) ≤ Real.exp (-(dR * d / 600) * (m : ℝ) ^ 2) := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨⟨X, Y⟩, hXY, rfl⟩
      rcases Finset.mem_filter.mp hXY with ⟨hprod, hXc, hYc⟩
      have hXA : X ⊆ A := Finset.mem_powerset.mp (Finset.mem_product.mp hprod).1
      have hYB : Y ⊆ B := Finset.mem_powerset.mp (Finset.mem_product.mp hprod).2
      have hSeq : E.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) = D''.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) := by
        ext e; simp only [E, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, hXA h2, hYB h3⟩, h2, h3⟩⟩
      have hge := hdense X Y hXA hYB hXc hYc
      rw [hSeq]
      change Real.exp (-(dR * (pairArcCard D'' X Y : ℝ)) / 18) ≤ _
      have hXY_ge : ((m : ℝ) / 5) * ((m : ℝ) / 5) ≤ (X.card : ℝ) * (Y.card : ℝ) :=
        mul_le_mul hXc hYc (by positivity) (by positivity)
      have hcard_m : (3 * d / 100) * (m : ℝ) ^ 2 ≤ (pairArcCard D'' X Y : ℝ) := by
        have h1 : (3 / 4 : ℝ) * d * (((m : ℝ) / 5) * ((m : ℝ) / 5)) ≤ (3 / 4 : ℝ) * d * ((X.card : ℝ) * (Y.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hXY_ge (by positivity)
        have h2 : (3 / 4 : ℝ) * d * (((m : ℝ) / 5) * ((m : ℝ) / 5)) = (3 * d / 100) * (m : ℝ) ^ 2 := by ring
        have h3 : (3 / 4 : ℝ) * d * ((X.card : ℝ) * (Y.card : ℝ)) = (3 / 4 : ℝ) * d * (X.card : ℝ) * (Y.card : ℝ) := by ring
        linarith only [h1, h2, h3, hge]
      refine Real.exp_le_exp.mpr ?_
      have h4 : dR * ((3 * d / 100) * (m : ℝ) ^ 2) ≤ dR * (pairArcCard D'' X Y : ℝ) :=
        mul_le_mul_of_nonneg_left hcard_m hdR0.le
      linarith only [h4]
    calc ∑ S ∈ Lfam, Real.exp (-(dR * (S.card : ℝ)) / 18)
        ≤ ∑ _S ∈ Lfam, Real.exp (-(dR * d / 600) * (m : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (Lfam.card : ℝ) * Real.exp (-(dR * d / 600) * (m : ℝ) ^ 2) := by simp
      _ ≤ (4 : ℝ) ^ m * Real.exp (-(dR * d / 600) * (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ < 1 / 4 := hm2 m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm)
  obtain ⟨F, hF_sub, hF_U, hF_L⟩ := exists_good_bern_subset hdR0 hdR1 E U Lfam hU_sub hL_sub (by linarith)
  refine ⟨F, hF_sub, ?_, ?_, ?_⟩
  · intro u hu
    set Su := E.filter (fun e => e.1 = u)
    have hint : F ∩ Su = F.filter (fun e => e.1 = u) := by
      ext e; simp only [Su, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hF_sub h1, h2⟩⟩
    rw [← hint]
    by_cases hge : (3 / 2 : ℝ) * dR * (m : ℝ) ≤ (Su.card : ℝ)
    · have hmem : Su ∈ U := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hu, hge⟩)
      have hSu_le : Su.card ≤ m := (Finset.card_le_card_of_injOn Prod.snd
        (fun _ he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2)
        (fun _ h1 _ h2 hs => Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) hs)).trans_eq hB
      have hSuR : (Su.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hSu_le
      have hb := hF_U Su hmem; nlinarith
    · have hle : ((F ∩ Su).card : ℝ) ≤ (Su.card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      linarith
  · intro w hw
    set Sw := E.filter (fun e => e.2 = w)
    have hint : F ∩ Sw = F.filter (fun e => e.2 = w) := by
      ext e; simp only [Sw, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hF_sub h1, h2⟩⟩
    rw [← hint]
    by_cases hge : (3 / 2 : ℝ) * dR * (m : ℝ) ≤ (Sw.card : ℝ)
    · have hmem : Sw ∈ U := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hw, hge⟩)
      have hSw_le : Sw.card ≤ m := (Finset.card_le_card_of_injOn Prod.fst
        (fun _ he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1)
        (fun _ h1 _ h2 hf => Prod.ext hf ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))).trans_eq hA
      have hSwR : (Sw.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hSw_le
      have hb := hF_U Sw hmem; nlinarith
    · have hle : ((F ∩ Sw).card : ℝ) ≤ (Sw.card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      linarith
  · intro X Y hXA hYB hXc hYc
    set S := E.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)
    have hmem : S ∈ Lfam := Finset.mem_image.mpr ⟨(X, Y),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hXA,
        Finset.mem_powerset.mpr hYB⟩, hXc, hYc⟩, rfl⟩
    have hb := hF_L S hmem
    have hSeq : S = D''.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) := by
      ext e; simp only [S, E, Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, hXA h2, hYB h3⟩, h2, h3⟩⟩
    have hFeq : F ∩ S = F.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) := by
      ext e; simp only [S, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hF_sub h1, h2⟩⟩
    rw [hFeq, hSeq] at hb
    change (2 / 3 : ℝ) * (dR * (pairArcCard D'' X Y : ℝ)) ≤ (pairArcCard F X Y : ℝ) at hb
    have hge := hdense X Y hXA hYB hXc hYc
    have hXY0 : 0 ≤ (X.card : ℝ) * (Y.card : ℝ) := by positivity
    nlinarith

end Extenders

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild
