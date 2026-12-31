import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

/-!
# Parameter bounds and `D \ CA_chord` degree/density estimates for `Close/PgBuild`
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

section Params

lemma closeV3EtaChord_pos {d η ν : ℝ} (hd : 0 < d) (hη : 0 < η) (hν : 0 < ν) :
    0 < closeV3EtaChord d η ν := by
  unfold closeV3EtaChord; positivity

lemma closeV3EtaChord_le_eta_half (d η ν : ℝ) :
    closeV3EtaChord d η ν ≤ η / 2 := min_le_left _ _

lemma closeV3EtaChord_le_d_sq (d η ν : ℝ) :
    closeV3EtaChord d η ν ≤ d ^ 2 / 100000 :=
  le_trans (min_le_right _ _) (min_le_left _ _)

lemma closeV3EtaChord_le_nu (d η ν : ℝ) :
    closeV3EtaChord d η ν ≤ ν / 64 :=
  le_trans (min_le_right _ _) (min_le_right _ _)

lemma closeV3SPEBlocks_ge (ν : ℝ) : 100 ≤ closeV3SPEBlocks ν := le_max_left _ _

lemma closeV3SPE_pos (ν : ℝ) : 0 < closeV3SPE ν := by
  unfold closeV3SPE; omega

lemma closeV3SPE_sub_one (ν : ℝ) : closeV3SPE ν - 1 = 50 * closeV3SPEBlocks ν := by
  unfold closeV3SPE; omega

lemma closeRhoCA_pos {d η : ℝ} (hd : 0 < d) (hη : 0 < η) : 0 < closeRhoCA d η := by
  unfold closeRhoCA; positivity

lemma closeAlpha0_pos {d η : ℝ} (hd : 0 < d) (hη : 0 < η) : 0 < closeAlpha0 d η := by
  unfold closeAlpha0; have := closeRhoCA_pos hd hη; positivity

lemma closeTau0_pos {d η : ℝ} (hd : 0 < d) (hη : 0 < η) : 0 < closeTau0 d η := by
  unfold closeTau0; have := closeAlpha0_pos hd hη; positivity

lemma closeNu0_pos {d η : ℝ} (hd : 0 < d) (hη : 0 < η) : 0 < closeNu0 d η := by
  unfold closeNu0
  have h1 := closeTau0_pos hd hη
  have h2 := closeRhoCA_pos hd hη
  have h3 := closeAlpha0_pos hd hη
  positivity

lemma closeRhoE_pos {δ0 d η : ℝ} (hδ0 : 0 < δ0) (hd : 0 < d) (hη : 0 < η) :
    0 < closeRhoE δ0 d η := by
  unfold closeRhoE
  have h1 := closeRhoCA_pos hd hη
  have h2 := closeNu0_pos hd hη
  have h3 := closeAlpha0_pos hd hη
  positivity

lemma closeV3RhoPG_pos {δ0 d η ν : ℝ} {L1 : ℕ}
    (hδ0 : 0 < δ0) (hd : 0 < d) (hη : 0 < η) (hν : 0 < ν) (hL1 : 0 < L1) :
    0 < closeV3RhoPG δ0 d η ν L1 := by
  unfold closeV3RhoPG
  have hηc := closeV3EtaChord_pos hd hη hν
  have hρE := closeRhoE_pos hδ0 hd hηc
  have hρCA := closeRhoCA_pos hd hηc
  have hL1R : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast hL1
  positivity

lemma closeV3RhoPG_le_eta_div4 (δ0 d η ν : ℝ) (L1 : ℕ) :
    closeV3RhoPG δ0 d η ν L1 ≤ η / 4 := min_le_left _ _

lemma closeV3RhoPG_le_d_div64 (δ0 d η ν : ℝ) (L1 : ℕ) :
    closeV3RhoPG δ0 d η ν L1 ≤ d / 64 :=
  le_trans (min_le_right _ _) (min_le_left _ _)

lemma closeV3RhoPG_le_nu_sq (δ0 d η ν : ℝ) (L1 : ℕ) :
    closeV3RhoPG δ0 d η ν L1 ≤ ν ^ 2 / 100 :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))

lemma closeV3EtaPE_pos {δ0 d η ν : ℝ} {L1 : ℕ}
    (hδ0 : 0 < δ0) (hd : 0 < d) (hη : 0 < η) (hν : 0 < ν) (hL1 : 0 < L1) :
    0 < closeV3EtaPE δ0 d η ν L1 := by
  unfold closeV3EtaPE
  have := closeV3RhoPG_pos hδ0 hd hη hν hL1; positivity

lemma closeV3DR_pos {δ0 d η ν : ℝ} {L1 : ℕ}
    (hδ0 : 0 < δ0) (hd : 0 < d) (hη : 0 < η) (hν : 0 < ν) (hL1 : 0 < L1) :
    0 < closeV3DR δ0 d η ν L1 := by
  unfold closeV3DR
  have := closeV3RhoPG_pos hδ0 hd hη hν hL1
  have hL1R : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast hL1
  positivity

lemma closeV3DR_lt_one {δ0 d η ν : ℝ} {L1 : ℕ}
    (hd : 0 < d) (hd1 : d < 1) (hν : 0 < ν) (hν1 : ν < 1) (hL1 : 1 ≤ L1) :
    closeV3DR δ0 d η ν L1 < 1 := by
  unfold closeV3DR
  have hρ : closeV3RhoPG δ0 d η ν L1 ≤ d / 64 := closeV3RhoPG_le_d_div64 _ _ _ _ _
  have hL1R : (1 : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hL1
  have hnum : closeV3RhoPG δ0 d η ν L1 * d * ν ≤ (d / 64) * d * ν := by
    nlinarith [mul_pos hd hν]
  have hnum1 : (d / 64) * d * ν < 1 := by nlinarith
  have hden : (10000 : ℝ) ≤ 10000 * (L1 : ℝ) := by linarith
  rw [div_lt_one (by linarith)]
  linarith

lemma closeV3GammaMax_le_rhoPG (δ0 d η ν : ℝ) (L1 : ℕ) :
    closeV3GammaMax δ0 d η ν L1 ≤
      closeV3RhoPG δ0 d η ν L1 * ν / (10000 * (closeV3SPE ν : ℝ) * (L1 : ℝ)) :=
  le_trans (min_le_right _ _) (min_le_left _ _)

end Params

section BlowupHelpers

variable {V : Type} [Fintype V] [DecidableEq V]

lemma blowup_V1_eq_biUnion {L : ℕ} (V0 : Finset V) (Vc : Fin L → Finset V)
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hcover : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i) :
    Finset.univ \ V0 = Finset.univ.biUnion Vc := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · intro hv
    rcases hcover v with h0 | ⟨i, hi⟩
    · exact (hv h0).elim
    · exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩ h0
    exact Finset.disjoint_left.mp (hV0_disj i) h0 hi

lemma blowup_card_V1 {L m : ℕ} (V0 : Finset V) (Vc : Fin L → Finset V)
    (hVc_card : ∀ i : Fin L, (Vc i).card = m)
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hcover : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i) :
    (Finset.univ \ V0).card = L * m := by
  rw [blowup_V1_eq_biUnion V0 Vc hV0_disj hcover, Finset.card_biUnion]
  · simp [hVc_card]
  · intro i _ j _ hij; exact hVc_disj i j hij

lemma blowup_card_eq {L m n : ℕ} (hn : Fintype.card V = n)
    (V0 : Finset V) (Vc : Fin L → Finset V)
    (hVc_card : ∀ i : Fin L, (Vc i).card = m)
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hcover : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i) :
    V0.card + L * m = n := by
  have h1 := blowup_card_V1 V0 Vc hVc_card hVc_disj hV0_disj hcover
  have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V0)
  rw [Finset.card_univ, hn, h1] at h2
  omega

omit [DecidableEq V] in
lemma blowup_n_le_two_Lm {L m n : ℕ} {ε : ℝ} (V0 : Finset V) (hε : ε ≤ 1 / 2)
    (hn : Fintype.card V = n) (hV0 : (V0.card : ℝ) ≤ ε * (Fintype.card V : ℝ))
    (hsum : V0.card + L * m = n) :
    (n : ℝ) ≤ 2 * (L : ℝ) * (m : ℝ) := by
  have hsumR : (V0.card : ℝ) + (L : ℝ) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  rw [hn] at hV0
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  nlinarith

omit [Fintype V] in
lemma dPrime_cyc_out_ge {L m : ℕ} (hL : 0 < L) {d η ν ε : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (hε : ε ≤ d / 1000)
    (D CA_chord : Finset (V × V)) (Vc : Fin L → Finset V)
    (hsup : ∀ i : Fin L, ∀ a ∈ Vc i,
      (d - ε) * (m : ℝ) ≤ (pairArcCard D {a} (Vc (cycSucc hL i)) : ℝ))
    (hCA : ∀ v : V, (dOut CA_chord v : ℝ) ≤ closeV3EtaChord d η ν * (m : ℝ))
    (i : Fin L) (u : V) (hu : u ∈ Vc i) :
    (7 / 8 : ℝ) * d * (m : ℝ) ≤
      (((Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ D \ CA_chord)).card : ℝ) := by
  have hsub : (D.filter (fun a => a.1 ∈ ({u} : Finset V) ∧ a.2 ∈ Vc (cycSucc hL i))).card ≤
      ((Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ D \ CA_chord)).card + dOut CA_chord u := by
    have h1 : (D.filter (fun a => a.1 ∈ ({u} : Finset V) ∧ a.2 ∈ Vc (cycSucc hL i))) ⊆
        ((D \ CA_chord).filter (fun a => a.1 = u ∧ a.2 ∈ Vc (cycSucc hL i))) ∪
        (CA_chord.filter (fun a => a.1 = u)) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_union,
        Finset.mem_sdiff] at ha ⊢
      by_cases hca : a ∈ CA_chord
      · exact Or.inr ⟨hca, ha.2.1⟩
      · exact Or.inl ⟨⟨ha.1, hca⟩, ha.2.1, ha.2.2⟩
    have h2 : ((D \ CA_chord).filter (fun a => a.1 = u ∧ a.2 ∈ Vc (cycSucc hL i))).card =
        ((Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ D \ CA_chord)).card := by
      refine Finset.card_bij (fun a _ => a.2) ?_ ?_ ?_
      · intro a ha; rcases Finset.mem_filter.mp ha with ⟨haD, h1, h2⟩
        refine Finset.mem_filter.mpr ⟨h2, ?_⟩
        cases a; dsimp at h1 ⊢; subst h1; exact haD
      · intro _ h1 _ h2 hs
        exact Prod.ext ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm) hs
      · intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwV, hwD⟩
        exact ⟨(u, w), Finset.mem_filter.mpr ⟨hwD, rfl, hwV⟩, rfl⟩
    calc (D.filter (fun a => a.1 ∈ ({u} : Finset V) ∧ a.2 ∈ Vc (cycSucc hL i))).card
        ≤ (((D \ CA_chord).filter (fun a => a.1 = u ∧ a.2 ∈ Vc (cycSucc hL i))) ∪
            (CA_chord.filter (fun a => a.1 = u))).card := Finset.card_le_card h1
      _ ≤ ((D \ CA_chord).filter (fun a => a.1 = u ∧ a.2 ∈ Vc (cycSucc hL i))).card +
            (CA_chord.filter (fun a => a.1 = u)).card := Finset.card_union_le _ _
      _ = ((Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ D \ CA_chord)).card + dOut CA_chord u := by
            rw [h2]; rfl
  have hsubR : (pairArcCard D {u} (Vc (cycSucc hL i)) : ℝ) ≤
      (((Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ D \ CA_chord)).card : ℝ) +
      (dOut CA_chord u : ℝ) := by exact_mod_cast hsub
  have hsupu := hsup i u hu
  have hCAu := hCA u
  have hηc : closeV3EtaChord d η ν ≤ d ^ 2 / 100000 := closeV3EtaChord_le_d_sq d η ν
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hdsq : d ^ 2 ≤ d := by nlinarith [hd]
  nlinarith

omit [Fintype V] in
lemma dPrime_cyc_in_ge {L m : ℕ} (hL : 0 < L) {d η ν ε : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (hε : ε ≤ d / 1000)
    (D CA_chord : Finset (V × V)) (Vc : Fin L → Finset V)
    (hsup : ∀ i : Fin L, ∀ b ∈ Vc (cycSucc hL i),
      (d - ε) * (m : ℝ) ≤ (pairArcCard D (Vc i) {b} : ℝ))
    (hCA : ∀ v : V, (dIn CA_chord v : ℝ) ≤ closeV3EtaChord d η ν * (m : ℝ))
    (i : Fin L) (w : V) (hw : w ∈ Vc (cycSucc hL i)) :
    (7 / 8 : ℝ) * d * (m : ℝ) ≤
      (((Vc i).filter (fun u => (u, w) ∈ D \ CA_chord)).card : ℝ) := by
  have hsub : (D.filter (fun a => a.1 ∈ Vc i ∧ a.2 ∈ ({w} : Finset V))).card ≤
      ((Vc i).filter (fun u => (u, w) ∈ D \ CA_chord)).card + dIn CA_chord w := by
    have h1 : (D.filter (fun a => a.1 ∈ Vc i ∧ a.2 ∈ ({w} : Finset V))) ⊆
        ((D \ CA_chord).filter (fun a => a.1 ∈ Vc i ∧ a.2 = w)) ∪
        (CA_chord.filter (fun a => a.2 = w)) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_union,
        Finset.mem_sdiff] at ha ⊢
      by_cases hca : a ∈ CA_chord
      · exact Or.inr ⟨hca, ha.2.2⟩
      · exact Or.inl ⟨⟨ha.1, hca⟩, ha.2.1, ha.2.2⟩
    have h2 : ((D \ CA_chord).filter (fun a => a.1 ∈ Vc i ∧ a.2 = w)).card =
        ((Vc i).filter (fun u => (u, w) ∈ D \ CA_chord)).card := by
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha; rcases Finset.mem_filter.mp ha with ⟨haD, h1, h2⟩
        refine Finset.mem_filter.mpr ⟨h1, ?_⟩
        cases a; dsimp at h2 ⊢; subst h2; exact haD
      · intro _ h1 _ h2 hf
        exact Prod.ext hf ((Finset.mem_filter.mp h1).2.2.trans (Finset.mem_filter.mp h2).2.2.symm)
      · intro u hu; rcases Finset.mem_filter.mp hu with ⟨huV, huD⟩
        exact ⟨(u, w), Finset.mem_filter.mpr ⟨huD, huV, rfl⟩, rfl⟩
    calc (D.filter (fun a => a.1 ∈ Vc i ∧ a.2 ∈ ({w} : Finset V))).card
        ≤ (((D \ CA_chord).filter (fun a => a.1 ∈ Vc i ∧ a.2 = w)) ∪
            (CA_chord.filter (fun a => a.2 = w))).card := Finset.card_le_card h1
      _ ≤ ((D \ CA_chord).filter (fun a => a.1 ∈ Vc i ∧ a.2 = w)).card +
            (CA_chord.filter (fun a => a.2 = w)).card := Finset.card_union_le _ _
      _ = ((Vc i).filter (fun u => (u, w) ∈ D \ CA_chord)).card + dIn CA_chord w := by
            rw [h2]; rfl
  have hsubR : (pairArcCard D (Vc i) {w} : ℝ) ≤
      (((Vc i).filter (fun u => (u, w) ∈ D \ CA_chord)).card : ℝ) +
      (dIn CA_chord w : ℝ) := by exact_mod_cast hsub
  have hsupw := hsup i w hw
  have hCAw := hCA w
  have hηc : closeV3EtaChord d η ν ≤ d ^ 2 / 100000 := closeV3EtaChord_le_d_sq d η ν
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hdsq : d ^ 2 ≤ d := by nlinarith [hd]
  nlinarith

lemma dPrime_V0_out_ge {L m n r : ℕ} {δ0 d η ν ε : ℝ}
    (hL7 : 7 ≤ L) (hδ0 : 0 < δ0) (hη : η ≤ δ0 / 4) (hε : ε ≤ δ0 / 100)
    (hn : Fintype.card V = n) (hLm : (L : ℝ) * (m : ℝ) ≤ (n : ℝ))
    (hr : (δ0 / 2) * (n : ℝ) < (r : ℝ))
    (D CA_chord : Finset (V × V)) (V0 : Finset V)
    (hD_reg : IsDigraphRegular D r)
    (hV0 : (V0.card : ℝ) ≤ ε * (Fintype.card V : ℝ))
    (hCA : ∀ v : V, (dOut CA_chord v : ℝ) ≤ closeV3EtaChord d η ν * (m : ℝ))
    (x : V) :
    (3 * δ0 / 8 : ℝ) * (n : ℝ) ≤
      (((Finset.univ \ V0).filter (fun w => (x, w) ∈ D \ CA_chord)).card : ℝ) := by
  have hsub : D.filter (fun a => a.1 = x) ⊆
      ((D \ CA_chord).filter (fun a => a.1 = x ∧ a.2 ∉ V0)) ∪
      (D.filter (fun a => a.1 = x ∧ a.2 ∈ V0)) ∪
      (CA_chord.filter (fun a => a.1 = x)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at ha ⊢
    by_cases hca : a ∈ CA_chord
    · exact Or.inr ⟨hca, ha.2⟩
    · by_cases h2 : a.2 ∈ V0
      · exact Or.inl (Or.inr ⟨ha.1, ha.2, h2⟩)
      · exact Or.inl (Or.inl ⟨⟨ha.1, hca⟩, ha.2, h2⟩)
  have hbij : ((D \ CA_chord).filter (fun a => a.1 = x ∧ a.2 ∉ V0)).card =
      ((Finset.univ \ V0).filter (fun w => (x, w) ∈ D \ CA_chord)).card := by
    refine Finset.card_bij (fun a _ => a.2) ?_ ?_ ?_
    · intro a ha; rcases Finset.mem_filter.mp ha with ⟨haD, h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩, ?_⟩
      cases a; dsimp at h1 ⊢; subst h1; exact haD
    · intro _ h1 _ h2 hs
      exact Prod.ext ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm) hs
    · intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwV, hwD⟩
      exact ⟨(x, w), Finset.mem_filter.mpr ⟨hwD, rfl, (Finset.mem_sdiff.mp hwV).2⟩, rfl⟩
  have hV0_le : (D.filter (fun a => a.1 = x ∧ a.2 ∈ V0)).card ≤ V0.card :=
    Finset.card_le_card_of_injOn Prod.snd (fun _ h => (Finset.mem_filter.mp h).2.2)
      (fun _ h1 _ h2 hs => Prod.ext ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm) hs)
  have hcard : r ≤ ((Finset.univ \ V0).filter (fun w => (x, w) ∈ D \ CA_chord)).card +
      V0.card + dOut CA_chord x := by
    calc r = (D.filter (fun a => a.1 = x)).card := (hD_reg x).1.symm
      _ ≤ (((D \ CA_chord).filter (fun a => a.1 = x ∧ a.2 ∉ V0)) ∪
            (D.filter (fun a => a.1 = x ∧ a.2 ∈ V0)) ∪
            (CA_chord.filter (fun a => a.1 = x))).card := Finset.card_le_card hsub
      _ ≤ (((D \ CA_chord).filter (fun a => a.1 = x ∧ a.2 ∉ V0)) ∪
            (D.filter (fun a => a.1 = x ∧ a.2 ∈ V0))).card +
            (CA_chord.filter (fun a => a.1 = x)).card := Finset.card_union_le _ _
      _ ≤ ((D \ CA_chord).filter (fun a => a.1 = x ∧ a.2 ∉ V0)).card +
            (D.filter (fun a => a.1 = x ∧ a.2 ∈ V0)).card +
            dOut CA_chord x := by
            have := Finset.card_union_le
              ((D \ CA_chord).filter (fun a => a.1 = x ∧ a.2 ∉ V0))
              (D.filter (fun a => a.1 = x ∧ a.2 ∈ V0))
            simp only [dOut] at *
            omega
      _ ≤ _ := by omega
  have hcardR : (r : ℝ) ≤
      (((Finset.univ \ V0).filter (fun w => (x, w) ∈ D \ CA_chord)).card : ℝ) +
      (V0.card : ℝ) + (dOut CA_chord x : ℝ) := by exact_mod_cast hcard
  rw [hn] at hV0
  have hηc := closeV3EtaChord_le_eta_half d η ν
  have hCAx := hCA x
  have hL7R : (7 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL7
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have h7m : 7 * (m : ℝ) ≤ (n : ℝ) := by nlinarith
  nlinarith [hδ0]

lemma dPrime_V0_in_ge {L m n r : ℕ} {δ0 d η ν ε : ℝ}
    (hL7 : 7 ≤ L) (hδ0 : 0 < δ0) (hη : η ≤ δ0 / 4) (hε : ε ≤ δ0 / 100)
    (hn : Fintype.card V = n) (hLm : (L : ℝ) * (m : ℝ) ≤ (n : ℝ))
    (hr : (δ0 / 2) * (n : ℝ) < (r : ℝ))
    (D CA_chord : Finset (V × V)) (V0 : Finset V)
    (hD_reg : IsDigraphRegular D r)
    (hV0 : (V0.card : ℝ) ≤ ε * (Fintype.card V : ℝ))
    (hCA : ∀ v : V, (dIn CA_chord v : ℝ) ≤ closeV3EtaChord d η ν * (m : ℝ))
    (x : V) :
    (3 * δ0 / 8 : ℝ) * (n : ℝ) ≤
      (((Finset.univ \ V0).filter (fun u => (u, x) ∈ D \ CA_chord)).card : ℝ) := by
  have hsub : D.filter (fun a => a.2 = x) ⊆
      ((D \ CA_chord).filter (fun a => a.1 ∉ V0 ∧ a.2 = x)) ∪
      (D.filter (fun a => a.1 ∈ V0 ∧ a.2 = x)) ∪
      (CA_chord.filter (fun a => a.2 = x)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at ha ⊢
    by_cases hca : a ∈ CA_chord
    · exact Or.inr ⟨hca, ha.2⟩
    · by_cases h1 : a.1 ∈ V0
      · exact Or.inl (Or.inr ⟨ha.1, h1, ha.2⟩)
      · exact Or.inl (Or.inl ⟨⟨ha.1, hca⟩, h1, ha.2⟩)
  have hbij : ((D \ CA_chord).filter (fun a => a.1 ∉ V0 ∧ a.2 = x)).card =
      ((Finset.univ \ V0).filter (fun u => (u, x) ∈ D \ CA_chord)).card := by
    refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha; rcases Finset.mem_filter.mp ha with ⟨haD, h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩, ?_⟩
      cases a; dsimp at h2 ⊢; subst h2; exact haD
    · intro _ h1 _ h2 hf
      exact Prod.ext hf ((Finset.mem_filter.mp h1).2.2.trans (Finset.mem_filter.mp h2).2.2.symm)
    · intro u hu; rcases Finset.mem_filter.mp hu with ⟨huV, huD⟩
      exact ⟨(u, x), Finset.mem_filter.mpr ⟨huD, (Finset.mem_sdiff.mp huV).2, rfl⟩, rfl⟩
  have hV0_le : (D.filter (fun a => a.1 ∈ V0 ∧ a.2 = x)).card ≤ V0.card :=
    Finset.card_le_card_of_injOn Prod.fst (fun _ h => (Finset.mem_filter.mp h).2.1)
      (fun _ h1 _ h2 hf => Prod.ext hf ((Finset.mem_filter.mp h1).2.2.trans (Finset.mem_filter.mp h2).2.2.symm))
  have hcard : r ≤ ((Finset.univ \ V0).filter (fun u => (u, x) ∈ D \ CA_chord)).card +
      V0.card + dIn CA_chord x := by
    calc r = (D.filter (fun a => a.2 = x)).card := (hD_reg x).2.symm
      _ ≤ (((D \ CA_chord).filter (fun a => a.1 ∉ V0 ∧ a.2 = x)) ∪
            (D.filter (fun a => a.1 ∈ V0 ∧ a.2 = x)) ∪
            (CA_chord.filter (fun a => a.2 = x))).card := Finset.card_le_card hsub
      _ ≤ (((D \ CA_chord).filter (fun a => a.1 ∉ V0 ∧ a.2 = x)) ∪
            (D.filter (fun a => a.1 ∈ V0 ∧ a.2 = x))).card +
            (CA_chord.filter (fun a => a.2 = x)).card := Finset.card_union_le _ _
      _ ≤ ((D \ CA_chord).filter (fun a => a.1 ∉ V0 ∧ a.2 = x)).card +
            (D.filter (fun a => a.1 ∈ V0 ∧ a.2 = x)).card +
            dIn CA_chord x := by
            have := Finset.card_union_le
              ((D \ CA_chord).filter (fun a => a.1 ∉ V0 ∧ a.2 = x))
              (D.filter (fun a => a.1 ∈ V0 ∧ a.2 = x))
            simp only [dIn] at *
            omega
      _ ≤ _ := by omega
  have hcardR : (r : ℝ) ≤
      (((Finset.univ \ V0).filter (fun u => (u, x) ∈ D \ CA_chord)).card : ℝ) +
      (V0.card : ℝ) + (dIn CA_chord x : ℝ) := by exact_mod_cast hcard
  rw [hn] at hV0
  have hηc := closeV3EtaChord_le_eta_half d η ν
  have hCAx := hCA x
  have hL7R : (7 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL7
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have h7m : 7 * (m : ℝ) ≤ (n : ℝ) := by nlinarith
  nlinarith [hδ0]

end BlowupHelpers

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild
