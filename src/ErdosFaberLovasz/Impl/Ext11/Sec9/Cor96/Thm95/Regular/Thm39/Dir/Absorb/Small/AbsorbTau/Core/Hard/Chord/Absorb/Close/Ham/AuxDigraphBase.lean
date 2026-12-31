import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux
import ErdosFaberLovasz.Impl.Thm39MergeT46.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham.CycleGlue

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux

section AuxDigraphBase

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def hamNuT46 (d η : ℝ) : ℝ :=
  closeRhoCA d η * d * closeTau0 d η / 1024

lemma closeRhoCA_pos_lt {d η : ℝ} (hd : 0 < d) (hd1 : d < 1) (hη : 0 < η) :
    0 < closeRhoCA d η ∧ closeRhoCA d η ≤ d / 8 ∧ closeRhoCA d η < 1 := by
  unfold closeRhoCA
  refine ⟨lt_min (by linarith) (by linarith), min_le_right _ _, ?_⟩
  exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

lemma hamParams_valid {d η : ℝ} (hd : 0 < d) (hd1 : d < 1) (hη : 0 < η) :
    0 < closeAlpha0 d η ∧ closeAlpha0 d η < 1 ∧
    0 < hamNuT46 d η ∧ hamNuT46 d η ≤ closeTau0 d η ∧
    100 * closeTau0 d η ≤ closeAlpha0 d η := by
  obtain ⟨hρ0, _, hρ1⟩ := closeRhoCA_pos_lt hd hd1 hη
  have hα0 : 0 < closeAlpha0 d η := by unfold closeAlpha0; positivity
  have hα1 : closeAlpha0 d η < 1 := by
    unfold closeAlpha0
    have : closeRhoCA d η * d < 1 := by nlinarith
    linarith
  have hτ0 : 0 < closeTau0 d η := by unfold closeTau0; positivity
  have hν0 : 0 < hamNuT46 d η := by unfold hamNuT46; positivity
  have hντ : hamNuT46 d η ≤ closeTau0 d η := by
    unfold hamNuT46
    have : closeRhoCA d η * d ≤ 1 := by nlinarith
    nlinarith
  have h100 : 100 * closeTau0 d η ≤ closeAlpha0 d η := by
    unfold closeTau0; linarith
  exact ⟨hα0, hα1, hν0, hντ, h100⟩

def auxDigraph (Bc U : Finset (V × V)) (A B : Finset V)
    (g : {a // a ∈ A} ≃ {b // b ∈ B}) : Finset ({a // a ∈ A} × {a // a ∈ A}) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ (p.1.1, (g p.2).1) ∈ Bc \ U)

omit [Fintype V] in
lemma auxDigraph_loopless (Bc U : Finset (V × V)) (A B : Finset V)
    (g : {a // a ∈ A} ≃ {b // b ∈ B}) :
    IsLooplessDigraph (auxDigraph Bc U A B g) := fun _ hp => (Finset.mem_filter.mp hp).2.1

lemma pairArcCard_eq_sum_out (E : Finset (V × V)) (X Y : Finset V) :
    pairArcCard E X Y = ∑ u ∈ X, (Y.filter (fun w => (u, w) ∈ E)).card := by
  unfold pairArcCard
  have hcard : (E.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card =
      ((X.biUnion (fun u => (Y.filter (fun w => (u, w) ∈ E)).image (fun w => (u, w)))).card) := by
    congr 1; ext ⟨u, w⟩
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hE, hu, hw⟩; exact ⟨u, hu, w, ⟨hw, hE⟩, rfl⟩
    · rintro ⟨u', hu', w', ⟨hw', hE⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨hE, hu', hw'⟩
  rw [hcard, Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun u _ =>
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2))
  · intro u1 _ u2 _ hne; rw [Finset.disjoint_left]; intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm

lemma pairArcCard_eq_sum_in (E : Finset (V × V)) (X Y : Finset V) :
    pairArcCard E X Y = ∑ w ∈ Y, (X.filter (fun u => (u, w) ∈ E)).card := by
  unfold pairArcCard
  have hcard : (E.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card =
      ((Y.biUnion (fun w => (X.filter (fun u => (u, w) ∈ E)).image (fun u => (u, w)))).card) := by
    congr 1; ext ⟨u, w⟩
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hE, hu, hw⟩; exact ⟨w, hw, u, ⟨hu, hE⟩, rfl⟩
    · rintro ⟨w', hw', u', ⟨hu', hE⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨hE, hu', hw'⟩
  rw [hcard, Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun w _ =>
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1))
  · intro w1 _ w2 _ hne; rw [Finset.disjoint_left]; intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
    exact hne (congrArg Prod.snd heq).symm

lemma sum_dOut_eq_sum_inNbrs_inter {W : Type} [Fintype W] [DecidableEq W]
    (G : Finset (W × W)) (S : Finset W) :
    ∑ u ∈ S, dOut G u = ∑ v : W, (inNbrs G v ∩ S).card := by
  have hL : ∑ u ∈ S, dOut G u = (G.filter (fun p => p.1 ∈ S)).card := by
    unfold dOut
    have : G.filter (fun p => p.1 ∈ S) = S.biUnion (fun u => G.filter (fun p => p.1 = u)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hp, hS⟩; exact ⟨p.1, hS, hp, rfl⟩
      · rintro ⟨_, hS, hp, rfl⟩; exact ⟨hp, hS⟩
    rw [this, Finset.card_biUnion]
    intro u1 _ u2 _ hne; rw [Finset.disjoint_left]; intro p hp1 hp2
    exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hR' : ∑ v : W, (inNbrs G v ∩ S).card = (G.filter (fun p => p.1 ∈ S)).card := by
    have h1 : ∀ v, (inNbrs G v ∩ S).card = (G.filter (fun p => p.1 ∈ S ∧ p.2 = v)).card := by
      intro v
      calc (inNbrs G v ∩ S).card = ((inNbrs G v ∩ S).image (fun u => (u, v))).card :=
            (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)).symm
        _ = (G.filter (fun p => p.1 ∈ S ∧ p.2 = v)).card := by
            congr 1; ext ⟨u, w⟩
            simp only [Finset.mem_image, Finset.mem_inter, inNbrs, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨u', ⟨hG, hu'⟩, hpair⟩
              rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨hG, hu', rfl⟩
            · rintro ⟨hG, hu, rfl⟩; exact ⟨u, ⟨hG, hu⟩, rfl⟩
    simp_rw [h1]
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp
    · intro v1 _ v2 _ hne; rw [Finset.disjoint_left]; intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.2.symm.trans (Finset.mem_filter.mp hp2).2.2)
  rw [hL, hR']

lemma card_inNbrs_eq_dIn {W : Type} [Fintype W] [DecidableEq W]
    (G : Finset (W × W)) (v : W) : (inNbrs G v).card = dIn G v := by
  unfold dIn inNbrs
  calc (Finset.univ.filter (fun u => (u, v) ∈ G)).card
      = ((Finset.univ.filter (fun u => (u, v) ∈ G)).image (fun u => (u, v))).card :=
        (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)).symm
    _ = (G.filter (fun p => p.2 = v)).card := by
        congr 1; ext ⟨u, w⟩
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u', hG, hpair⟩; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact ⟨hG, rfl⟩
        · rintro ⟨hG, rfl⟩; exact ⟨u, hG, rfl⟩

lemma auxDigraph_dOut_ge (Bc U : Finset (V × V)) (A B : Finset V)
    (g : {a // a ∈ A} ≃ {b // b ∈ B}) (u : {a // a ∈ A}) :
    (B.filter (fun w => (u.1, w) ∈ Bc)).card ≤
      dOut (auxDigraph Bc U A B g) u + dOut U u.1 + 1 := by
  set S_all := B.filter (fun w => (u.1, w) ∈ Bc)
  set S_rem := B.filter (fun w => (u.1, w) ∈ Bc \ U ∧ w ≠ (g u).1)
  set S_U := B.filter (fun w => (u.1, w) ∈ U)
  have hsub : S_all ⊆ S_rem ∪ S_U ∪ {(g u).1} := by
    intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwB, hwBc⟩
    by_cases hwg : w = (g u).1
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hwg)
    · by_cases hwU : (u.1, w) ∈ U
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwB, hwU⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hwB, Finset.mem_sdiff.mpr ⟨hwBc, hwU⟩, hwg⟩))
  have h1 : S_all.card ≤ S_rem.card + S_U.card + 1 := by
    calc S_all.card ≤ (S_rem ∪ S_U ∪ {(g u).1}).card := Finset.card_le_card hsub
      _ ≤ (S_rem ∪ S_U).card + ({(g u).1} : Finset V).card := Finset.card_union_le _ _
      _ ≤ S_rem.card + S_U.card + 1 := by
        have := Finset.card_union_le S_rem S_U; simp only [Finset.card_singleton]; omega
  have h2 : S_U.card ≤ dOut U u.1 := by
    unfold dOut
    calc S_U.card = (S_U.image (fun w => (u.1, w))).card :=
          (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
      _ ≤ (U.filter (fun a => a.1 = u.1)).card := Finset.card_le_card (fun p hp => by
          rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, rfl⟩)
  have h3 : S_rem.card ≤ dOut (auxDigraph Bc U A B g) u := by
    unfold dOut
    let f : {w // w ∈ S_rem} → {a // a ∈ A} × {a // a ∈ A} :=
      fun w => (u, g.symm ⟨w.1, (Finset.mem_filter.mp w.2).1⟩)
    have hf_inj : Function.Injective f := fun _ _ heq =>
      Subtype.ext (congrArg (Subtype.val : {b // b ∈ B} → V) (g.symm.injective (Prod.mk.inj heq).2))
    calc S_rem.card = Fintype.card {w // w ∈ S_rem} := (Fintype.card_coe S_rem).symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ ((auxDigraph Bc U A B g).filter (fun p => p.1 = u)).card := Finset.card_le_card (fun p hp => by
          rcases Finset.mem_image.mp hp with ⟨w, _, rfl⟩
          dsimp only [f]
          rcases Finset.mem_filter.mp w.2 with ⟨_, hwBcU, hwg⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
          · intro hEq; apply hwg
            have := congrArg (fun x => (g x).1) hEq; simpa using this.symm
          · simpa using hwBcU)
  omega

lemma auxDigraph_dIn_ge (Bc U : Finset (V × V)) (A B : Finset V)
    (g : {a // a ∈ A} ≃ {b // b ∈ B}) (v : {a // a ∈ A}) :
    (A.filter (fun u => (u, (g v).1) ∈ Bc)).card ≤
      dIn (auxDigraph Bc U A B g) v + dIn U (g v).1 + 1 := by
  set S_all := A.filter (fun u => (u, (g v).1) ∈ Bc)
  set S_rem := A.filter (fun u => (u, (g v).1) ∈ Bc \ U ∧ u ≠ v.1)
  set S_U := A.filter (fun u => (u, (g v).1) ∈ U)
  have hsub : S_all ⊆ S_rem ∪ S_U ∪ {v.1} := by
    intro u hu; rcases Finset.mem_filter.mp hu with ⟨huA, huBc⟩
    by_cases huv : u = v.1
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr huv)
    · by_cases huU : (u, (g v).1) ∈ U
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huA, huU⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨huA, Finset.mem_sdiff.mpr ⟨huBc, huU⟩, huv⟩))
  have h1 : S_all.card ≤ S_rem.card + S_U.card + 1 := by
    calc S_all.card ≤ (S_rem ∪ S_U ∪ {v.1}).card := Finset.card_le_card hsub
      _ ≤ (S_rem ∪ S_U).card + ({v.1} : Finset V).card := Finset.card_union_le _ _
      _ ≤ S_rem.card + S_U.card + 1 := by
        have := Finset.card_union_le S_rem S_U; simp only [Finset.card_singleton]; omega
  have h2 : S_U.card ≤ dIn U (g v).1 := by
    unfold dIn
    calc S_U.card = (S_U.image (fun u => (u, (g v).1))).card :=
          (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)).symm
      _ ≤ (U.filter (fun a => a.2 = (g v).1)).card := Finset.card_le_card (fun p hp => by
          rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩)
  have h3 : S_rem.card ≤ dIn (auxDigraph Bc U A B g) v := by
    unfold dIn
    let f : {u // u ∈ S_rem} → {a // a ∈ A} × {a // a ∈ A} :=
      fun u => (⟨u.1, (Finset.mem_filter.mp u.2).1⟩, v)
    have hf_inj : Function.Injective f := fun _ _ heq =>
      Subtype.ext (congrArg (Subtype.val : {a // a ∈ A} → V) (Prod.mk.inj heq).1)
    calc S_rem.card = Fintype.card {u // u ∈ S_rem} := (Fintype.card_coe S_rem).symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ ((auxDigraph Bc U A B g).filter (fun p => p.2 = v)).card := Finset.card_le_card (fun p hp => by
          rcases Finset.mem_image.mp hp with ⟨u, _, rfl⟩
          dsimp only [f]
          rcases Finset.mem_filter.mp u.2 with ⟨_, huBcU, huv⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, huBcU⟩, rfl⟩
          intro hEq; exact huv (congrArg (Subtype.val : {a // a ∈ A} → V) hEq))
  omega

omit [Fintype V] in
lemma pairArcCard_Bc_le_aux (Bc U : Finset (V × V)) (A B : Finset V)
    (g : {a // a ∈ A} ≃ {b // b ∈ B}) (S YA : Finset {a // a ∈ A}) :
    pairArcCard Bc (S.image Subtype.val) (YA.image (fun v => (g v).1)) ≤
      (∑ v ∈ YA, (inNbrs (auxDigraph Bc U A B g) v ∩ S).card) +
        (∑ u ∈ S.image Subtype.val, dOut U u) + S.card := by
  set SV := S.image Subtype.val
  set YV := YA.image (fun v => (g v).1)
  set G := auxDigraph Bc U A B g
  let E_G : Finset (V × V) := YA.biUnion (fun v => (inNbrs G v ∩ S).image (fun u => (u.1, (g v).1)))
  let E_U : Finset (V × V) := SV.biUnion (fun u => U.filter (fun p => p.1 = u))
  let E_diag : Finset (V × V) := S.image (fun u => (u.1, (g u).1))
  have hsub : Bc.filter (fun p => p.1 ∈ SV ∧ p.2 ∈ YV) ⊆ E_G ∪ E_U ∪ E_diag := by
    intro ⟨u, w⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpBc, huSV, hwYV⟩
    rcases Finset.mem_image.mp huSV with ⟨u', hu'S, rfl⟩
    rcases Finset.mem_image.mp hwYV with ⟨v', hv'YA, rfl⟩
    by_cases hEq : u' = v'
    · subst hEq; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u', hu'S, rfl⟩)
    · by_cases hU : (u'.1, (g v').1) ∈ U
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨u'.1, Finset.mem_image_of_mem _ hu'S,
            Finset.mem_filter.mpr ⟨hU, rfl⟩⟩))
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        refine Finset.mem_biUnion.mpr ⟨v', hv'YA, Finset.mem_image.mpr ⟨u', ?_, rfl⟩⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq, Finset.mem_sdiff.mpr ⟨hpBc, hU⟩⟩⟩, hu'S⟩
  have hcG : E_G.card ≤ ∑ v ∈ YA, (inNbrs G v ∩ S).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))
  have hcU : E_U.card ≤ ∑ u ∈ SV, dOut U u := Finset.card_biUnion_le
  have hcD : E_diag.card ≤ S.card := Finset.card_image_le
  calc pairArcCard Bc SV YV ≤ (E_G ∪ E_U ∪ E_diag).card := Finset.card_le_card hsub
    _ ≤ (E_G ∪ E_U).card + E_diag.card := Finset.card_union_le _ _
    _ ≤ E_G.card + E_U.card + E_diag.card := by have := Finset.card_union_le E_G E_U; omega
    _ ≤ _ := by omega

lemma hamNuT46_lt_tau {d η : ℝ} (hd : 0 < d) (hd1 : d < 1) (hη : 0 < η) :
    hamNuT46 d η < closeTau0 d η := by
  obtain ⟨hρ0, _, hρ1⟩ := closeRhoCA_pos_lt hd hd1 hη
  have hτ0 : 0 < closeTau0 d η := by unfold closeTau0 closeAlpha0; positivity
  have h1 : closeRhoCA d η * d / 1024 < 1 := by nlinarith
  have h2 : (closeRhoCA d η * d / 1024) * closeTau0 d η < 1 * closeTau0 d η :=
    mul_lt_mul_of_pos_right h1 hτ0
  unfold hamNuT46
  linarith

lemma aux_case1_contra {ρ d α τ ν m m' s r : ℝ}
    (hρ0 : 0 < ρ) (hd0 : 0 < d) (hd1 : d < 1) (hρ1 : ρ < 1)
    (hα_eq : α = ρ * d / 32) (hτ_eq : τ = α / 200) (hν_eq : ν = ρ * d * τ / 1024)
    (hm'_pos : 0 < m') (hm'_le : m' ≤ m)
    (hs_lo : τ * m' ≤ s) (hs_lt : s < (τ / 2) * m)
    (hr_lt : r < s + ν * m')
    (hcomb : s * (α * m) ≤ r * s + m' * (ν * m')) : False := by
  have hα0 : 0 < α := by rw [hα_eq]; positivity
  have hτ0 : 0 < τ := by rw [hτ_eq]; positivity
  have hν0 : 0 < ν := by rw [hν_eq]; positivity
  have hs_pos : 0 < s := lt_of_lt_of_le (mul_pos hτ0 hm'_pos) hs_lo
  have hmul : τ * (m' * (ν * m')) ≤ ν * s * m' := by
    have h := mul_le_mul_of_nonneg_right hs_lo (by positivity : 0 ≤ ν * m')
    linarith
  have h1 : τ * (s * (α * m)) ≤ τ * (r * s) + ν * s * m' := by
    have h := mul_le_mul_of_nonneg_left hcomb (le_of_lt hτ0)
    linarith
  have h1' : s * (τ * α * m) ≤ s * (τ * r + ν * m) := by
    have hm'm : ν * s * m' ≤ ν * s * m := mul_le_mul_of_nonneg_left hm'_le (by positivity)
    linarith
  have h2 : τ * α * m ≤ τ * r + ν * m := le_of_mul_le_mul_left h1' hs_pos
  have hν_small : ν ≤ τ * α / 2 := by rw [hν_eq, hα_eq]; nlinarith
  have hνm : ν * m ≤ (τ * α / 2) * m :=
    mul_le_mul_of_nonneg_right hν_small (le_of_lt (lt_of_lt_of_le hm'_pos hm'_le))
  have hR_big : (α / 2) * m ≤ r := by nlinarith
  have hντ : ν ≤ τ := by
    rw [hν_eq]
    have h : ρ * d / 1024 ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_right h (le_of_lt hτ0)
    linarith
  nlinarith

lemma aux_case2_contra {ρ d α τ ν m m' s y sumYA : ℝ}
    (hρ0 : 0 < ρ) (hd0 : 0 < d) (hd1 : d < 1) (hρ1 : ρ < 1)
    (hα_eq : α = ρ * d / 32) (hτ_eq : τ = α / 200) (hν_eq : ν = ρ * d * τ / 1024)
    (hm_pos : 0 < m) (hm'_le : m' ≤ m)
    (hs_ge : (τ / 2) * m ≤ s) (hy_ge : (α / 2) * m ≤ y)
    (hm_large : 1 ≤ (ρ * d * α / 1024) * m)
    (hYA_sum : sumYA ≤ y * (ν * m'))
    (hchain : (ρ * d / 64) * s * y ≤ sumYA + s * ((ρ * d * α / 32768) * m) + s) : False := by
  have hα0 : 0 < α := by rw [hα_eq]; positivity
  have hτ0 : 0 < τ := by rw [hτ_eq]; positivity
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_ge
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_ge
  have ht1 : y * (ν * m') ≤ (ρ * d / 512) * s * y := by
    have h1 : ν * m' ≤ ν * m := mul_le_mul_of_nonneg_left hm'_le (by rw [hν_eq]; positivity)
    have h2 : (τ / 2 * m) * (ρ * d / 512) ≤ s * (ρ * d / 512) :=
      mul_le_mul_of_nonneg_right hs_ge (by positivity)
    have h3 : ν * m' ≤ (ρ * d / 512) * s := by rw [hν_eq] at h1 ⊢; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hy_pos)
    linarith
  have ht2 : s * ((ρ * d * α / 32768) * m) ≤ (ρ * d / 16384) * s * y := by
    have h1 : (ρ * d / 16384) * ((α / 2) * m) ≤ (ρ * d / 16384) * y :=
      mul_le_mul_of_nonneg_left hy_ge (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hs_pos)
    linarith
  have ht3 : s ≤ (ρ * d / 512) * s * y := by
    have h1 : (ρ * d / 512) * ((α / 2) * m) ≤ (ρ * d / 512) * y :=
      mul_le_mul_of_nonneg_left hy_ge (by positivity)
    have h2 : 1 ≤ (ρ * d / 512) * y := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hs_pos)
    linarith
  have hpos : 0 < ρ * d * s * y := by positivity
  linarith

end AuxDigraphBase

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham
