import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L33.Flow

/-!
# Gale–Ore complementing digraph `PG_comp ⊆ (D' - V0) \ PG*` (`Close/PgBuild`)
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L33

section ComplementGaleOre

variable {V : Type} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 400000 in
private lemma gale_ore_cut_on_V1
    {α τ ν ε : ℝ} {n r rPG : ℕ}
    (hτα : τ ≤ α / 8) (hν0 : 0 < ν) (hντ : ν ≤ τ)
    (hεα : ε ≤ α / 1000) (hεν : ε ≤ ν / 1000)
    (hn : Fintype.card V = n)
    (D CA_chord PGstar : Finset (V × V)) (V0 : Finset V)
    (hExp : IsRobustOutExpander ν τ D)
    (hD_reg : IsDigraphRegular D r) (hr : α * (n : ℝ) ≤ (r : ℝ))
    (hV0 : (V0.card : ℝ) ≤ ε * (n : ℝ))
    (hCA_out : ∀ v, v ∉ V0 → (dOut CA_chord v : ℝ) ≤ (ν / 400) * (n : ℝ))
    (hCA_in : ∀ v, v ∉ V0 → (dIn CA_chord v : ℝ) ≤ (ν / 400) * (n : ℝ))
    (hPG_out : ∀ v, v ∉ V0 → (dOut PGstar v : ℝ) ≤ (ν / 1000) * (rPG : ℝ))
    (hPG_in : ∀ v, v ∉ V0 → (dIn PGstar v : ℝ) ≤ (ν / 1000) * (rPG : ℝ))
    (hrPG_le : (rPG : ℝ) ≤ (ν ^ 2 / 100) * (n : ℝ))
    (hbal : ∑ v ∈ Finset.univ \ V0, dOut PGstar v = ∑ v ∈ Finset.univ \ V0, dIn PGstar v)
    (S T : Finset V) (hSV1 : S ⊆ Finset.univ \ V0) (hTV1 : T ⊆ Finset.univ \ V0) :
    let V1 := Finset.univ \ V0
    let G2 := ((D \ CA_chord) \ PGstar).filter (fun e => e.1 ∈ V1 ∧ e.2 ∈ V1)
    let a : V → ℕ := fun v => rPG - dOut PGstar v
    let b : V → ℕ := fun v => rPG - dIn PGstar v
    (∑ u ∈ S, a u) + (∑ w ∈ T, b w) ≤ (∑ u ∈ V1, a u) +
      (G2.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card := by
  classical
  intro V1 G2 a b
  have hν1 : ν ≤ 1 := by linarith [hExp.2.1]
  have hPG_le_r : ∀ v ∈ V1, dOut PGstar v ≤ rPG ∧ dIn PGstar v ≤ rPG := by
    intro v hv
    have hv0 : v ∉ V0 := (Finset.mem_sdiff.mp hv).2
    have h1 := hPG_out v hv0; have h2 := hPG_in v hv0
    have hr0 : (0 : ℝ) ≤ (rPG : ℝ) := by positivity
    exact ⟨by exact_mod_cast (by nlinarith only [h1, hν0, hν1, hr0] : (dOut PGstar v : ℝ) ≤ (rPG : ℝ)),
           by exact_mod_cast (by nlinarith only [h2, hν0, hν1, hr0] : (dIn PGstar v : ℝ) ≤ (rPG : ℝ))⟩
  have ha_ge : ∀ v ∈ V1, (1 - ν / 100) * (rPG : ℝ) ≤ (a v : ℝ) := by
    intro v hv
    have hle := (hPG_le_r v hv).1
    have h1 := hPG_out v (Finset.mem_sdiff.mp hv).2
    have hcast : (a v : ℝ) = (rPG : ℝ) - (dOut PGstar v : ℝ) := by
      dsimp [a]; rw [Nat.cast_sub hle]
    have hr0 : (0 : ℝ) ≤ (rPG : ℝ) := by positivity
    nlinarith
  have hb_ge : ∀ v ∈ V1, (1 - ν / 100) * (rPG : ℝ) ≤ (b v : ℝ) := by
    intro v hv
    have hle := (hPG_le_r v hv).2
    have h1 := hPG_in v (Finset.mem_sdiff.mp hv).2
    have hcast : (b v : ℝ) = (rPG : ℝ) - (dIn PGstar v : ℝ) := by
      dsimp [b]; rw [Nat.cast_sub hle]
    have hr0 : (0 : ℝ) ≤ (rPG : ℝ) := by positivity
    nlinarith
  have ha_le : ∀ v ∈ V1, (a v : ℝ) ≤ (rPG : ℝ) := fun v _ => by
    exact_mod_cast Nat.sub_le rPG (dOut PGstar v)
  have hb_le : ∀ v ∈ V1, (b v : ℝ) ≤ (rPG : ℝ) := fun v _ => by
    exact_mod_cast Nat.sub_le rPG (dIn PGstar v)
  have hsum_eq : ∑ u ∈ V1, a u = ∑ w ∈ V1, b w := by
    have h1 : (∑ u ∈ V1, a u) + (∑ u ∈ V1, dOut PGstar u) = ∑ _u ∈ V1, rPG := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u hu => Nat.sub_add_cancel (hPG_le_r u hu).1
    have h2 : (∑ w ∈ V1, b w) + (∑ w ∈ V1, dIn PGstar w) = ∑ _w ∈ V1, rPG := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w hw => Nat.sub_add_cancel (hPG_le_r w hw).2
    dsimp only [V1] at h1 h2 ⊢
    omega
  suffices hR : (∑ u ∈ S, (a u : ℝ)) + (∑ w ∈ T, (b w : ℝ)) ≤
      (∑ u ∈ V1, (a u : ℝ)) + ((G2.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) by
    exact_mod_cast hR
  set Sc : Finset V := V1 \ S
  set Tc : Finset V := V1 \ T
  have hsumA : (∑ u ∈ Sc, (a u : ℝ)) + (∑ u ∈ S, (a u : ℝ)) = ∑ u ∈ V1, (a u : ℝ) :=
    Finset.sum_sdiff hSV1
  have hsumB : (∑ w ∈ Tc, (b w : ℝ)) + (∑ w ∈ T, (b w : ℝ)) = ∑ w ∈ V1, (b w : ℝ) :=
    Finset.sum_sdiff hTV1
  have hsumAB : (∑ u ∈ V1, (a u : ℝ)) = ∑ w ∈ V1, (b w : ℝ) := by exact_mod_cast hsum_eq
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hrPG0 : (0 : ℝ) ≤ (rPG : ℝ) := by positivity
  have hνsq : ν ^ 2 ≤ ν := by nlinarith only [hν0, hν1]
  have hrPG_le_α : (rPG : ℝ) ≤ (α / 8) * (n : ℝ) := by nlinarith only [hrPG_le, hνsq, hντ, hτα, hn0]
  have hG2_out : ∀ u ∈ V1, (3 / 4 : ℝ) * α * (n : ℝ) ≤ ((G2.filter (fun e => e.1 = u)).card : ℝ) := by
    intro u hu
    have hu0 : u ∉ V0 := (Finset.mem_sdiff.mp hu).2
    have hcov : D.filter (fun e => e.1 = u) ⊆
        G2.filter (fun e => e.1 = u) ∪ D.filter (fun e => e.1 = u ∧ e.2 ∈ V0) ∪
        CA_chord.filter (fun e => e.1 = u) ∪ PGstar.filter (fun e => e.1 = u) := by
      intro e he; rcases Finset.mem_filter.mp he with ⟨heD, he1⟩
      by_cases hP : e ∈ PGstar
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, he1⟩)
      · by_cases hC : e ∈ CA_chord
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, he1⟩))
        · by_cases h2 : e.2 ∈ V0
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heD, he1, h2⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                ⟨Finset.mem_sdiff.mpr ⟨heD, hC⟩, hP⟩, he1 ▸ hu,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩, he1⟩)))
    have hV0_le : (D.filter (fun e => e.1 = u ∧ e.2 ∈ V0)).card ≤ V0.card :=
      Finset.card_le_card_of_injOn Prod.snd (fun _ h => (Finset.mem_filter.mp h).2.2)
        (fun _ h1 _ h2 hs => Prod.ext ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm) hs)
    have hcard : r ≤ (G2.filter (fun e => e.1 = u)).card + V0.card + dOut CA_chord u + dOut PGstar u := by
      have h1 := Finset.card_le_card hcov
      have h2 := Finset.card_union_le
        (G2.filter (fun e => e.1 = u) ∪ D.filter (fun e => e.1 = u ∧ e.2 ∈ V0) ∪ CA_chord.filter (fun e => e.1 = u))
        (PGstar.filter (fun e => e.1 = u))
      have h3 := Finset.card_union_le
        (G2.filter (fun e => e.1 = u) ∪ D.filter (fun e => e.1 = u ∧ e.2 ∈ V0))
        (CA_chord.filter (fun e => e.1 = u))
      have h4 := Finset.card_union_le (G2.filter (fun e => e.1 = u)) (D.filter (fun e => e.1 = u ∧ e.2 ∈ V0))
      have hreg := (hD_reg u).1; simp only [dOut] at *; omega
    have hcardR : (r : ℝ) ≤ ((G2.filter (fun e => e.1 = u)).card : ℝ) + (V0.card : ℝ) +
        (dOut CA_chord u : ℝ) + (dOut PGstar u : ℝ) := by exact_mod_cast hcard
    have hC := hCA_out u hu0; have hP := hPG_out u hu0
    nlinarith only [hcardR, hr, hV0, hεα, hC, hP, hrPG_le_α, hντ, hτα, hν1, hn0, hrPG0]
  have hG2_in : ∀ w ∈ V1, (3 / 4 : ℝ) * α * (n : ℝ) ≤ ((G2.filter (fun e => e.2 = w)).card : ℝ) := by
    intro w hw
    have hw0 : w ∉ V0 := (Finset.mem_sdiff.mp hw).2
    have hcov : D.filter (fun e => e.2 = w) ⊆
        G2.filter (fun e => e.2 = w) ∪ D.filter (fun e => e.1 ∈ V0 ∧ e.2 = w) ∪
        CA_chord.filter (fun e => e.2 = w) ∪ PGstar.filter (fun e => e.2 = w) := by
      intro e he; rcases Finset.mem_filter.mp he with ⟨heD, he2⟩
      by_cases hP : e ∈ PGstar
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, he2⟩)
      · by_cases hC : e ∈ CA_chord
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, he2⟩))
        · by_cases h1 : e.1 ∈ V0
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heD, h1, he2⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                ⟨Finset.mem_sdiff.mpr ⟨heD, hC⟩, hP⟩,
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩, he2 ▸ hw⟩, he2⟩)))
    have hV0_le : (D.filter (fun e => e.1 ∈ V0 ∧ e.2 = w)).card ≤ V0.card :=
      Finset.card_le_card_of_injOn Prod.fst (fun _ h => (Finset.mem_filter.mp h).2.1)
        (fun _ h1 _ h2 hf => Prod.ext hf ((Finset.mem_filter.mp h1).2.2.trans (Finset.mem_filter.mp h2).2.2.symm))
    have hcard : r ≤ (G2.filter (fun e => e.2 = w)).card + V0.card + dIn CA_chord w + dIn PGstar w := by
      have h1 := Finset.card_le_card hcov
      have h2 := Finset.card_union_le
        (G2.filter (fun e => e.2 = w) ∪ D.filter (fun e => e.1 ∈ V0 ∧ e.2 = w) ∪ CA_chord.filter (fun e => e.2 = w))
        (PGstar.filter (fun e => e.2 = w))
      have h3 := Finset.card_union_le
        (G2.filter (fun e => e.2 = w) ∪ D.filter (fun e => e.1 ∈ V0 ∧ e.2 = w))
        (CA_chord.filter (fun e => e.2 = w))
      have h4 := Finset.card_union_le (G2.filter (fun e => e.2 = w)) (D.filter (fun e => e.1 ∈ V0 ∧ e.2 = w))
      have hreg := (hD_reg w).2; simp only [dIn] at *; omega
    have hcardR : (r : ℝ) ≤ ((G2.filter (fun e => e.2 = w)).card : ℝ) + (V0.card : ℝ) +
        (dIn CA_chord w : ℝ) + (dIn PGstar w : ℝ) := by exact_mod_cast hcard
    have hC := hCA_in w hw0; have hP := hPG_in w hw0
    nlinarith only [hcardR, hr, hV0, hεα, hC, hP, hrPG_le_α, hντ, hτα, hν1, hn0, hrPG0]
  have hcr_out : ((3 / 4 : ℝ) * α * (n : ℝ) - (Tc.card : ℝ)) * (S.card : ℝ) ≤
      ((G2.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by
    have hcard_eq : (G2.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card =
        ∑ u ∈ S, (G2.filter (fun e => e.1 = u ∧ e.2 ∈ T)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨hG, h1, h2⟩ => ⟨e.1, h1, hG, rfl, h2⟩, fun ⟨u, hu, hG, h1, h2⟩ => ⟨hG, h1 ▸ hu, h2⟩⟩
      · intro _ _ _ _ hne; rw [Finset.disjoint_left]; intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [hcard_eq, Nat.cast_sum]
    calc ((3 / 4 : ℝ) * α * (n : ℝ) - (Tc.card : ℝ)) * (S.card : ℝ)
        = ∑ _u ∈ S, ((3 / 4 : ℝ) * α * (n : ℝ) - (Tc.card : ℝ)) := by simp; ring
      _ ≤ ∑ u ∈ S, ((G2.filter (fun e => e.1 = u ∧ e.2 ∈ T)).card : ℝ) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hcov : G2.filter (fun e => e.1 = u) ⊆
              G2.filter (fun e => e.1 = u ∧ e.2 ∈ T) ∪ G2.filter (fun e => e.1 = u ∧ e.2 ∈ Tc) := by
            intro e he; rcases Finset.mem_filter.mp he with ⟨hG, h1⟩
            by_cases h2 : e.2 ∈ T
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hG, h1, h2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨hG, h1, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hG).2.2, h2⟩⟩)
          have hleTc : (G2.filter (fun e => e.1 = u ∧ e.2 ∈ Tc)).card ≤ Tc.card :=
            Finset.card_le_card_of_injOn Prod.snd (fun _ h => (Finset.mem_filter.mp h).2.2)
              (fun _ h1 _ h2 hs => Prod.ext ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm) hs)
          have h1 : (G2.filter (fun e => e.1 = u)).card ≤
              (G2.filter (fun e => e.1 = u ∧ e.2 ∈ T)).card + Tc.card :=
            (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hleTc _))
          have h1R : ((G2.filter (fun e => e.1 = u)).card : ℝ) ≤
              ((G2.filter (fun e => e.1 = u ∧ e.2 ∈ T)).card : ℝ) + (Tc.card : ℝ) := by exact_mod_cast h1
          linarith [hG2_out u (hSV1 hu)]
  have hcr_in : ((3 / 4 : ℝ) * α * (n : ℝ) - (Sc.card : ℝ)) * (T.card : ℝ) ≤
      ((G2.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by
    have hcard_eq : (G2.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card =
        ∑ w ∈ T, (G2.filter (fun e => e.2 = w ∧ e.1 ∈ S)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨hG, h1, h2⟩ => ⟨e.2, h2, hG, rfl, h1⟩, fun ⟨w, hw, hG, h2, h1⟩ => ⟨hG, h1, h2 ▸ hw⟩⟩
      · intro _ _ _ _ hne; rw [Finset.disjoint_left]; intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [hcard_eq, Nat.cast_sum]
    calc ((3 / 4 : ℝ) * α * (n : ℝ) - (Sc.card : ℝ)) * (T.card : ℝ)
        = ∑ _w ∈ T, ((3 / 4 : ℝ) * α * (n : ℝ) - (Sc.card : ℝ)) := by simp; ring
      _ ≤ ∑ w ∈ T, ((G2.filter (fun e => e.2 = w ∧ e.1 ∈ S)).card : ℝ) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hcov : G2.filter (fun e => e.2 = w) ⊆
              G2.filter (fun e => e.2 = w ∧ e.1 ∈ S) ∪ G2.filter (fun e => e.2 = w ∧ e.1 ∈ Sc) := by
            intro e he; rcases Finset.mem_filter.mp he with ⟨hG, h2⟩
            by_cases h1 : e.1 ∈ S
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hG, h2, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨hG, h2, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hG).2.1, h1⟩⟩)
          have hleSc : (G2.filter (fun e => e.2 = w ∧ e.1 ∈ Sc)).card ≤ Sc.card :=
            Finset.card_le_card_of_injOn Prod.fst (fun _ h => (Finset.mem_filter.mp h).2.2)
              (fun _ h1 _ h2 hf => Prod.ext hf ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm))
          have h1 : (G2.filter (fun e => e.2 = w)).card ≤
              (G2.filter (fun e => e.2 = w ∧ e.1 ∈ S)).card + Sc.card :=
            (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hleSc _))
          have h1R : ((G2.filter (fun e => e.2 = w)).card : ℝ) ≤
              ((G2.filter (fun e => e.2 = w ∧ e.1 ∈ S)).card : ℝ) + (Sc.card : ℝ) := by exact_mod_cast h1
          linarith [hG2_in w (hTV1 hw)]
  have haS_le : ∑ u ∈ S, (a u : ℝ) ≤ (S.card : ℝ) * (rPG : ℝ) :=
    (Finset.sum_le_sum fun u hu => ha_le u (hSV1 hu)).trans (by simp)
  have hbT_le : ∑ w ∈ T, (b w : ℝ) ≤ (T.card : ℝ) * (rPG : ℝ) :=
    (Finset.sum_le_sum fun w hw => hb_le w (hTV1 hw)).trans (by simp)
  have haSc_ge : (Sc.card : ℝ) * ((1 - ν / 100) * (rPG : ℝ)) ≤ ∑ u ∈ Sc, (a u : ℝ) :=
    (by simp : (Sc.card : ℝ) * ((1 - ν / 100) * (rPG : ℝ)) = ∑ _u ∈ Sc, ((1 - ν / 100) * (rPG : ℝ))).trans_le
      (Finset.sum_le_sum fun u hu => ha_ge u (Finset.mem_sdiff.mp hu).1)
  have hbTc_ge : (Tc.card : ℝ) * ((1 - ν / 100) * (rPG : ℝ)) ≤ ∑ w ∈ Tc, (b w : ℝ) :=
    (by simp : (Tc.card : ℝ) * ((1 - ν / 100) * (rPG : ℝ)) = ∑ _w ∈ Tc, ((1 - ν / 100) * (rPG : ℝ))).trans_le
      (Finset.sum_le_sum fun w hw => hb_ge w (Finset.mem_sdiff.mp hw).1)
  have hcr0 : (0 : ℝ) ≤ ((G2.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by positivity
  -- Case 1: |S| ≤ τ n
  by_cases hS_sm : (S.card : ℝ) ≤ τ * (n : ℝ)
  · by_cases hTc_sm : (Tc.card : ℝ) ≤ (α / 2) * (n : ℝ)
    · have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      have hlin : (rPG : ℝ) ≤ (3 / 4 : ℝ) * α * (n : ℝ) - (Tc.card : ℝ) :=
        by linarith only [hTc_sm, hrPG_le_α]
      have h1 : (S.card : ℝ) * (rPG : ℝ) ≤ ((G2.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by
        rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hlin hS0).trans hcr_out
      have h2 : 0 ≤ ∑ w ∈ Tc, (b w : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith only [hsumB, hsumAB, haS_le, h1, h2]
    · push_neg at hTc_sm
      have hlin : (S.card : ℝ) ≤ (Tc.card : ℝ) * (1 - ν / 100) := by
        have h1 : (S.card : ℝ) ≤ (α / 8) * (n : ℝ) := hS_sm.trans (mul_le_mul_of_nonneg_right hτα hn0)
        have h2 : (α / 4) * (n : ℝ) ≤ (Tc.card : ℝ) * (1 - ν / 100) := by
          have : (1 / 2 : ℝ) ≤ 1 - ν / 100 := by linarith only [hν1]
          nlinarith only [hTc_sm, this, hν0, hντ, hτα, hn0]
        linarith only [h1, h2, hν0, hντ, hτα, hn0]
      have h1 : (S.card : ℝ) * (rPG : ℝ) ≤ (Tc.card : ℝ) * ((1 - ν / 100) * (rPG : ℝ)) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlin hrPG0
      linarith only [hsumB, hsumAB, haS_le, hbTc_ge, h1, hcr0]
  push_neg at hS_sm
  -- Case 2: |T| ≤ τ n
  by_cases hT_sm : (T.card : ℝ) ≤ τ * (n : ℝ)
  · by_cases hSc_sm : (Sc.card : ℝ) ≤ (α / 2) * (n : ℝ)
    · have hT0 : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
      have hlin : (rPG : ℝ) ≤ (3 / 4 : ℝ) * α * (n : ℝ) - (Sc.card : ℝ) :=
        by linarith only [hSc_sm, hrPG_le_α]
      have h1 : (T.card : ℝ) * (rPG : ℝ) ≤ ((G2.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by
        rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hlin hT0).trans hcr_in
      have h2 : 0 ≤ ∑ u ∈ Sc, (a u : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith only [hsumA, hbT_le, h1, h2]
    · push_neg at hSc_sm
      have hlin : (T.card : ℝ) ≤ (Sc.card : ℝ) * (1 - ν / 100) := by
        have h1 : (T.card : ℝ) ≤ (α / 8) * (n : ℝ) := hT_sm.trans (mul_le_mul_of_nonneg_right hτα hn0)
        have h2 : (α / 4) * (n : ℝ) ≤ (Sc.card : ℝ) * (1 - ν / 100) := by
          have : (1 / 2 : ℝ) ≤ 1 - ν / 100 := by linarith only [hν1]
          nlinarith only [hSc_sm, this, hν0, hντ, hτα, hn0]
        linarith only [h1, h2, hν0, hντ, hτα, hn0]
      have h1 : (T.card : ℝ) * (rPG : ℝ) ≤ (Sc.card : ℝ) * ((1 - ν / 100) * (rPG : ℝ)) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlin hrPG0
      linarith only [hsumA, hbT_le, haSc_ge, h1, hcr0]
  push_neg at hT_sm
  have hV1_le_n : (V1.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hn ▸ Finset.card_le_univ V1)
  have hS_add : (Sc.card : ℝ) + (S.card : ℝ) = (V1.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hSV1
  have hT_add : (Tc.card : ℝ) + (T.card : ℝ) = (V1.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hTV1
  -- Case 3a: |S| ≥ (1 - τ) n
  by_cases hS_lg : (1 - τ) * (n : ℝ) ≤ (S.card : ℝ)
  · have hSc_le : (Sc.card : ℝ) ≤ (α / 8) * (n : ℝ) := by
      have h1 : (Sc.card : ℝ) ≤ τ * (n : ℝ) := by linarith only [hS_add, hV1_le_n, hS_lg]
      exact h1.trans (mul_le_mul_of_nonneg_right hτα hn0)
    have hT0 : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
    have hlin : (rPG : ℝ) ≤ (3 / 4 : ℝ) * α * (n : ℝ) - (Sc.card : ℝ) :=
      by linarith only [hSc_le, hrPG_le_α, hν0, hντ, hτα, hn0]
    have h1 : (T.card : ℝ) * (rPG : ℝ) ≤ ((G2.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by
      rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hlin hT0).trans hcr_in
    have h2 : 0 ≤ ∑ u ∈ Sc, (a u : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith only [hsumA, hbT_le, h1, h2]
  push_neg at hS_lg
  -- Case 3b: |T| ≥ (1 - τ) n
  by_cases hT_lg : (1 - τ) * (n : ℝ) ≤ (T.card : ℝ)
  · have hTc_le : (Tc.card : ℝ) ≤ (α / 8) * (n : ℝ) := by
      have h1 : (Tc.card : ℝ) ≤ τ * (n : ℝ) := by linarith only [hT_add, hV1_le_n, hT_lg]
      exact h1.trans (mul_le_mul_of_nonneg_right hτα hn0)
    have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hlin : (rPG : ℝ) ≤ (3 / 4 : ℝ) * α * (n : ℝ) - (Tc.card : ℝ) :=
      by linarith only [hTc_le, hrPG_le_α, hν0, hντ, hτα, hn0]
    have h1 : (S.card : ℝ) * (rPG : ℝ) ≤ ((G2.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by
      rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hlin hS0).trans hcr_out
    have h2 : 0 ≤ ∑ w ∈ Tc, (b w : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith only [hsumB, hsumAB, haS_le, h1, h2]
  push_neg at hT_lg
  -- Case 4: middle regime using robust out-expansion of D
  by_cases hdiff : (S.card : ℝ) - (Tc.card : ℝ) ≤ -(ν / 4) * (n : ℝ)
  · have hTc_le_n : (Tc.card : ℝ) ≤ (n : ℝ) := by linarith only [hT_add, hV1_le_n, (Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)]
    have hlin : (S.card : ℝ) ≤ (Tc.card : ℝ) * (1 - ν / 100) := by
      have h1 : (Tc.card : ℝ) * (ν / 100) ≤ (n : ℝ) * (ν / 100) :=
        mul_le_mul_of_nonneg_right hTc_le_n (by linarith only [hν0])
      have h2 : (Tc.card : ℝ) * (1 - ν / 100) = (Tc.card : ℝ) - (Tc.card : ℝ) * (ν / 100) := by ring
      have h3 : (n : ℝ) * (ν / 100) ≤ (ν / 4) * (n : ℝ) := by
        have : 0 ≤ ν * (n : ℝ) := mul_nonneg hν0.le hn0
        linarith only [this]
      linarith only [hdiff, h1, h2, h3]
    have h1 : (S.card : ℝ) * (rPG : ℝ) ≤ (Tc.card : ℝ) * ((1 - ν / 100) * (rPG : ℝ)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlin hrPG0
    linarith only [hsumB, hsumAB, haS_le, hbTc_ge, h1, hcr0]
  push_neg at hdiff
  let RN : Finset V := robustOutNbrs ν D S
  have hRN_card : (S.card : ℝ) + ν * (n : ℝ) ≤ (RN.card : ℝ) := by
    have h := hExp.2.2 S (by rw [hn]; linarith only [hS_sm]) (by rw [hn]; linarith only [hS_lg])
    rw [hn] at h; exact h
  let R1 : Finset V := RN ∩ T
  have hR1_card : (ν / 2) * (n : ℝ) ≤ (R1.card : ℝ) := by
    have hcov : RN ⊆ R1 ∪ Tc ∪ V0 := by
      intro w hw
      by_cases hwV0 : w ∈ V0
      · exact Finset.mem_union_right _ hwV0
      · by_cases hwT : w ∈ T
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwT⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwV0⟩, hwT⟩))
    have hle : RN.card ≤ R1.card + Tc.card + V0.card :=
      (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hleR : (RN.card : ℝ) ≤ (R1.card : ℝ) + (Tc.card : ℝ) + (V0.card : ℝ) := by exact_mod_cast hle
    nlinarith only [hRN_card, hleR, hdiff, hV0, hεν, hn0]
  have hcr_R1 : (R1.card : ℝ) * ((ν / 2) * (n : ℝ)) ≤
      ((G2.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by
    have hsub : (R1.biUnion fun w => G2.filter (fun e => e.2 = w ∧ e.1 ∈ S)) ⊆
        G2.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T) := by
      intro e he; rcases Finset.mem_biUnion.mp he with ⟨w, hwR1, hew⟩
      rcases Finset.mem_filter.mp hew with ⟨hG, h2, h1⟩
      exact Finset.mem_filter.mpr ⟨hG, h1, h2 ▸ (Finset.mem_inter.mp hwR1).2⟩
    have hcard_le : ∑ w ∈ R1, (G2.filter (fun e => e.2 = w ∧ e.1 ∈ S)).card ≤
        (G2.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card := by
      rw [← Finset.card_biUnion]
      · exact Finset.card_le_card hsub
      · intro w1 _ w2 _ hne; rw [Finset.disjoint_left]; intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    have hcard_leR : ∑ w ∈ R1, ((G2.filter (fun e => e.2 = w ∧ e.1 ∈ S)).card : ℝ) ≤
        ((G2.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by
      have : ((∑ w ∈ R1, (G2.filter (fun e => e.2 = w ∧ e.1 ∈ S)).card : ℕ) : ℝ) ≤
          ((G2.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by
        exact_mod_cast hcard_le
      simpa [Nat.cast_sum] using this
    refine (?_ : (R1.card : ℝ) * ((ν / 2) * (n : ℝ)) ≤
      ∑ w ∈ R1, ((G2.filter (fun e => e.2 = w ∧ e.1 ∈ S)).card : ℝ)).trans hcard_leR
    calc (R1.card : ℝ) * ((ν / 2) * (n : ℝ)) = ∑ _w ∈ R1, ((ν / 2) * (n : ℝ)) := by simp
      _ ≤ ∑ w ∈ R1, ((G2.filter (fun e => e.2 = w ∧ e.1 ∈ S)).card : ℝ) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hwRN : w ∈ RN := (Finset.mem_inter.mp hw).1
          have hwT : w ∈ T := (Finset.mem_inter.mp hw).2
          have hwV1 : w ∈ V1 := hTV1 hwT
          have hw0 : w ∉ V0 := (Finset.mem_sdiff.mp hwV1).2
          have hRNw : ν * (n : ℝ) ≤ ((inNbrs D w ∩ S).card : ℝ) := by
            have := (Finset.mem_filter.mp hwRN).2; rw [hn] at this; exact this
          have hcov : (inNbrs D w ∩ S) ⊆
              (G2.filter (fun e => e.2 = w ∧ e.1 ∈ S)).image Prod.fst ∪
              (CA_chord.filter (fun e => e.2 = w)).image Prod.fst ∪
              (PGstar.filter (fun e => e.2 = w)).image Prod.fst := by
            intro u hu
            rcases Finset.mem_inter.mp hu with ⟨huD, huS⟩
            have hmemD : (u, w) ∈ D := (Finset.mem_filter.mp huD).2
            by_cases hP : (u, w) ∈ PGstar
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, w), Finset.mem_filter.mpr ⟨hP, rfl⟩, rfl⟩)
            · by_cases hC : (u, w) ∈ CA_chord
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨(u, w), Finset.mem_filter.mpr ⟨hC, rfl⟩, rfl⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨(u, w), Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hmemD, hC⟩, hP⟩,
                      hSV1 huS, hwV1⟩, rfl, huS⟩, rfl⟩))
          have hle : (inNbrs D w ∩ S).card ≤
              (G2.filter (fun e => e.2 = w ∧ e.1 ∈ S)).card + dIn CA_chord w + dIn PGstar w := by
            have h1 := Finset.card_le_card hcov
            have h2 := Finset.card_union_le
              ((G2.filter (fun e => e.2 = w ∧ e.1 ∈ S)).image Prod.fst ∪ (CA_chord.filter (fun e => e.2 = w)).image Prod.fst)
              ((PGstar.filter (fun e => e.2 = w)).image Prod.fst)
            have h3 := Finset.card_union_le
              ((G2.filter (fun e => e.2 = w ∧ e.1 ∈ S)).image Prod.fst)
              ((CA_chord.filter (fun e => e.2 = w)).image Prod.fst)
            have hi1 := Finset.card_image_le (f := Prod.fst) (s := G2.filter (fun e => e.2 = w ∧ e.1 ∈ S))
            have hi2 := Finset.card_image_le (f := Prod.fst) (s := CA_chord.filter (fun e => e.2 = w))
            have hi3 := Finset.card_image_le (f := Prod.fst) (s := PGstar.filter (fun e => e.2 = w))
            simp only [dIn]; omega
          have hleR : ((inNbrs D w ∩ S).card : ℝ) ≤
              ((G2.filter (fun e => e.2 = w ∧ e.1 ∈ S)).card : ℝ) + (dIn CA_chord w : ℝ) + (dIn PGstar w : ℝ) := by
            exact_mod_cast hle
          have hC := hCA_in w hw0; have hP := hPG_in w hw0
          nlinarith only [hRNw, hleR, hC, hP, hrPG_le, hν0, hν1, hνsq, hn0]
  have hS_le_n : (S.card : ℝ) ≤ (n : ℝ) := by
    linarith only [hS_add, hV1_le_n, (Nat.cast_nonneg Sc.card : (0 : ℝ) ≤ Sc.card)]
  have h1 : (S.card : ℝ) * (rPG : ℝ) ≤ ((G2.filter (fun e => e.1 ∈ S ∧ e.2 ∈ T)).card : ℝ) := by
    have h1a : (ν / 2) * (n : ℝ) * ((ν / 2) * (n : ℝ)) ≤ (R1.card : ℝ) * ((ν / 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hR1_card (mul_nonneg (by linarith only [hν0]) hn0)
    have h1b : (S.card : ℝ) * (rPG : ℝ) ≤ (n : ℝ) * ((ν ^ 2 / 100) * (n : ℝ)) :=
      mul_le_mul hS_le_n hrPG_le hrPG0 hn0
    have h1c : (n : ℝ) * ((ν ^ 2 / 100) * (n : ℝ)) ≤ (ν / 2) * (n : ℝ) * ((ν / 2) * (n : ℝ)) := by
      have : 0 ≤ (ν * (n : ℝ)) ^ 2 := sq_nonneg _
      linarith only [this]
    linarith only [h1a, h1b, h1c, hcr_R1]
  have h2 : 0 ≤ ∑ w ∈ Tc, (b w : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [hsumB, hsumAB, haS_le, h1, h2]

/-- Builds `PG_comp ⊆ ((D \ CA_chord) \ PG*) ∩ (V1 ×ˢ V1)` with exact complementing degrees on `V1`. -/
theorem build_PG_comp
    {α τ ν ε : ℝ} {n r rPG : ℕ}
    (hτα : τ ≤ α / 8) (hν0 : 0 < ν) (hντ : ν ≤ τ)
    (hεα : ε ≤ α / 1000) (hεν : ε ≤ ν / 1000)
    (hn : Fintype.card V = n)
    (D CA_chord PGstar : Finset (V × V)) (V0 : Finset V)
    (hV1_ne : (Finset.univ \ V0).Nonempty)
    (hExp : IsRobustOutExpander ν τ D)
    (hD_reg : IsDigraphRegular D r) (hr : α * (n : ℝ) ≤ (r : ℝ))
    (hV0 : (V0.card : ℝ) ≤ ε * (n : ℝ))
    (hCA_out : ∀ v, v ∉ V0 → (dOut CA_chord v : ℝ) ≤ (ν / 400) * (n : ℝ))
    (hCA_in : ∀ v, v ∉ V0 → (dIn CA_chord v : ℝ) ≤ (ν / 400) * (n : ℝ))
    (hPG_out : ∀ v, v ∉ V0 → (dOut PGstar v : ℝ) ≤ (ν / 1000) * (rPG : ℝ))
    (hPG_in : ∀ v, v ∉ V0 → (dIn PGstar v : ℝ) ≤ (ν / 1000) * (rPG : ℝ))
    (hrPG_le : (rPG : ℝ) ≤ (ν ^ 2 / 100) * (n : ℝ))
    (hbal : ∑ v ∈ Finset.univ \ V0, dOut PGstar v = ∑ v ∈ Finset.univ \ V0, dIn PGstar v) :
    ∃ PG_comp : Finset (V × V),
      PG_comp ⊆ (D \ CA_chord) \ PGstar ∧
      (∀ a ∈ PG_comp, a.1 ∉ V0 ∧ a.2 ∉ V0) ∧
      (∀ v, v ∉ V0 → dOut PG_comp v = rPG - dOut PGstar v ∧ dIn PG_comp v = rPG - dIn PGstar v) := by
  classical
  let V1 : Finset V := Finset.univ \ V0
  haveI : Nonempty {v : V // v ∈ V1} := ⟨⟨hV1_ne.choose, hV1_ne.choose_spec⟩⟩
  let G2 : Finset (V × V) := ((D \ CA_chord) \ PGstar).filter (fun e => e.1 ∈ V1 ∧ e.2 ∈ V1)
  let E : Finset ({v : V // v ∈ V1} × {v : V // v ∈ V1}) :=
    Finset.univ.filter (fun p => (p.1.1, p.2.1) ∈ G2)
  let a : {v : V // v ∈ V1} → ℕ := fun v => rPG - dOut PGstar v.1
  let b : {v : V // v ∈ V1} → ℕ := fun v => rPG - dIn PGstar v.1
  have hPG_le_r : ∀ v ∈ V1, dOut PGstar v ≤ rPG ∧ dIn PGstar v ≤ rPG := by
    intro v hv
    have hv0 : v ∉ V0 := (Finset.mem_sdiff.mp hv).2
    have hν1 : ν ≤ 1 := by linarith [hExp.2.1]
    have h1 := hPG_out v hv0; have h2 := hPG_in v hv0
    have hr0 : (0 : ℝ) ≤ (rPG : ℝ) := by positivity
    exact ⟨by exact_mod_cast (by nlinarith only [h1, hν0, hν1, hr0] : (dOut PGstar v : ℝ) ≤ (rPG : ℝ)),
           by exact_mod_cast (by nlinarith only [h2, hν0, hν1, hr0] : (dIn PGstar v : ℝ) ≤ (rPG : ℝ))⟩
  have hsum : ∑ x : {v : V // v ∈ V1}, a x = ∑ y : {v : V // v ∈ V1}, b y := by
    have h1 : ∑ x : {v : V // v ∈ V1}, a x = ∑ v ∈ V1, (rPG - dOut PGstar v) := by
      simpa [a] using (Finset.sum_coe_sort V1 (fun v => rPG - dOut PGstar v))
    have h2 : ∑ y : {v : V // v ∈ V1}, b y = ∑ v ∈ V1, (rPG - dIn PGstar v) := by
      simpa [b] using (Finset.sum_coe_sort V1 (fun v => rPG - dIn PGstar v))
    rw [h1, h2]
    have ha : (∑ v ∈ V1, (rPG - dOut PGstar v)) + (∑ v ∈ V1, dOut PGstar v) = ∑ _v ∈ V1, rPG := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (hPG_le_r v hv).1
    have hb : (∑ v ∈ V1, (rPG - dIn PGstar v)) + (∑ v ∈ V1, dIn PGstar v) = ∑ _v ∈ V1, rPG := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (hPG_le_r v hv).2
    dsimp only [V1] at ha hb ⊢
    omega
  have hcut : ∀ S T : Finset {v : V // v ∈ V1},
      (∑ x ∈ S, a x) + (∑ y ∈ T, b y) ≤ (∑ x : {v : V // v ∈ V1}, a x) + crossCount E S T := by
    intro S T
    let S' : Finset V := S.image Subtype.val
    let T' : Finset V := T.image Subtype.val
    have hSV1 : S' ⊆ V1 := fun v hv => by rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
    have hTV1 : T' ⊆ V1 := fun v hv => by rcases Finset.mem_image.mp hv with ⟨y, _, rfl⟩; exact y.2
    have hS_sum : ∑ x ∈ S, a x = ∑ u ∈ S', (rPG - dOut PGstar u) := by
      dsimp only [S', a]
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    have hT_sum : ∑ y ∈ T, b y = ∑ w ∈ T', (rPG - dIn PGstar w) := by
      dsimp only [T', b]
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    have hV1_sum : ∑ x : {v : V // v ∈ V1}, a x = ∑ u ∈ V1, (rPG - dOut PGstar u) := by
      simpa [a] using (Finset.sum_coe_sort V1 (fun u => rPG - dOut PGstar u))
    have hcr_eq : crossCount E S T = (G2.filter (fun e => e.1 ∈ S' ∧ e.2 ∈ T')).card := by
      unfold crossCount
      refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpE, h1, h2⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpE).2,
          Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩
      · intro p1 _ p2 _ h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨hG, h1, h2⟩
        rcases Finset.mem_image.mp h1 with ⟨x, hxS, hx⟩
        rcases Finset.mem_image.mp h2 with ⟨y, hyT, hy⟩
        refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hxS, hyT⟩,
          Prod.ext hx hy⟩
        rw [hx, hy]; exact hG
    rw [hS_sum, hT_sum, hV1_sum, hcr_eq]
    exact gale_ore_cut_on_V1 hτα hν0 hντ hεα hεν hn D CA_chord PGstar V0
      hExp hD_reg hr hV0 hCA_out hCA_in hPG_out hPG_in hrPG_le hbal S' T' hSV1 hTV1
  obtain ⟨F, hF_sub, hF_L, hF_R⟩ := exists_bipartite_degree_subgraph E a b hsum hcut
  let PG_comp : Finset (V × V) := F.image (fun p => (p.1.1, p.2.1))
  refine ⟨PG_comp, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨p, hpF, rfl⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hF_sub hpF)).2).1
  · intro e he
    rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
    exact ⟨(Finset.mem_sdiff.mp p.1.2).2, (Finset.mem_sdiff.mp p.2.2).2⟩
  · intro v hv
    have hvV1 : v ∈ V1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
    let xv : {u : V // u ∈ V1} := ⟨v, hvV1⟩
    constructor
    · change dOut PG_comp v = a xv
      rw [← hF_L xv]
      unfold dOut bdegL
      symm
      refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpF, hp1⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpF, congrArg Subtype.val hp1⟩
      · intro p1 _ p2 _ h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heP, he1⟩
        rcases Finset.mem_image.mp heP with ⟨p, hpF, rfl⟩
        exact ⟨p, Finset.mem_filter.mpr ⟨hpF, Subtype.ext he1⟩, rfl⟩
    · change dIn PG_comp v = b xv
      rw [← hF_R xv]
      unfold dIn bdegR
      symm
      refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpF, hp2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpF, congrArg Subtype.val hp2⟩
      · intro p1 _ p2 _ h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heP, he2⟩
        rcases Finset.mem_image.mp heP with ⟨p, hpF, rfl⟩
        exact ⟨p, Finset.mem_filter.mpr ⟨hpF, Subtype.ext he2⟩, rfl⟩

end ComplementGaleOre

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild
