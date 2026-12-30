import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordFactorAux
import ErdosFaberLovasz.Specs.Thm39AbsorbLargeAux
import ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.Sub.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Walk.Main
import ErdosFaberLovasz.Impl.Thm39MergeL45.SuperregMerge

set_option maxHeartbeats 4000000

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Factor

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordFactorAux
open ErdosFaberLovasz.Specs.Thm39AbsorbLargeAux
open ErdosFaberLovasz.Impl.Thm39MergeL45.SuperregMerge
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Walk
  (cycSucc_eq_iff cycPred_cycSucc cycSucc_cycPred)

/-! ### Residual Hall matching helper

Given an `ε`-regular pair `(A, B)` of equal size `m` with density at least `d`
(`4 ε ≤ d`) and singleton in/out-degree at least `(d - ε) m` in `D`, removing a
subdigraph `A0` whose in- and out-degrees are at most `ra ≤ d m / 4` still leaves
a perfect matching between `A` and `B`.  This is the quantitative Hall estimate
used to build the pure cyclic matching disjoint from the extracted regular
robust outexpander. -/

private lemma pairArcCard_residual_out_ge
    {V : Type} [Fintype V] [DecidableEq V]
    {D A0 : Finset (V × V)} {A B : Finset V} {ra : ℕ}
    (houtA0 : ∀ v : V, dOut A0 v ≤ ra) (a : V) (ha : a ∈ A) :
    pairArcCard ((D \ A0).filter (fun p => p.1 ∈ A ∧ p.2 ∈ B)) {a} B + ra ≥
      pairArcCard D {a} B := by
  let E : Finset (V × V) := (D \ A0).filter (fun p => p.1 ∈ A ∧ p.2 ∈ B)
  have hsub : (B.filter (fun y => (a, y) ∈ D)) ⊆
      (B.filter (fun y => (a, y) ∈ E)) ∪ (B.filter (fun y => (a, y) ∈ A0)) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    by_cases hA0 : (a, y) ∈ A0
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hy.1, hA0⟩))
    · have hE : (a, y) ∈ E := by
        simp only [E, Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨⟨hy.2, hA0⟩, ha, hy.1⟩
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hy.1, hE⟩))
  have hleA0 : (B.filter (fun y => (a, y) ∈ A0)).card ≤ ra := by
    have h1 : (B.filter (fun y => (a, y) ∈ A0)).card ≤ dOut A0 a := by
      unfold dOut
      have hinj : Function.Injective (fun y : V => ((a, y) : V × V)) := by
        intro y1 y2 h; exact congrArg Prod.snd h
      have himg : (B.filter (fun y => (a, y) ∈ A0)).image (fun y : V => ((a, y) : V × V))
          ⊆ A0.filter (fun p => p.1 = a) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
        rw [Finset.mem_filter] at hy
        exact Finset.mem_filter.mpr ⟨hy.2, rfl⟩
      calc (B.filter (fun y => (a, y) ∈ A0)).card
          = ((B.filter (fun y => (a, y) ∈ A0)).image
              (fun y : V => ((a, y) : V × V))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (A0.filter (fun p => p.1 = a)).card := Finset.card_le_card himg
    exact le_trans h1 (houtA0 a)
  calc pairArcCard D {a} B = (B.filter (fun y => (a, y) ∈ D)).card := by
        rw [pairArcCard_singleton_left]
    _ ≤ ((B.filter (fun y => (a, y) ∈ E)) ∪ (B.filter (fun y => (a, y) ∈ A0))).card :=
        Finset.card_le_card hsub
    _ ≤ (B.filter (fun y => (a, y) ∈ E)).card + (B.filter (fun y => (a, y) ∈ A0)).card :=
        Finset.card_union_le _ _
    _ ≤ pairArcCard E {a} B + ra := by
        rw [pairArcCard_singleton_left]
        exact add_le_add_left hleA0 _

private lemma pairArcCard_residual_in_ge
    {V : Type} [Fintype V] [DecidableEq V]
    {D A0 : Finset (V × V)} {A B : Finset V} {ra : ℕ}
    (hinA0 : ∀ v : V, dIn A0 v ≤ ra) (b : V) (hb : b ∈ B) :
    pairArcCard ((D \ A0).filter (fun p => p.1 ∈ A ∧ p.2 ∈ B)) A {b} + ra ≥
      pairArcCard D A {b} := by
  let E : Finset (V × V) := (D \ A0).filter (fun p => p.1 ∈ A ∧ p.2 ∈ B)
  have hsub : (A.filter (fun x => (x, b) ∈ D)) ⊆
      (A.filter (fun x => (x, b) ∈ E)) ∪ (A.filter (fun x => (x, b) ∈ A0)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    by_cases hA0 : (x, b) ∈ A0
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx.1, hA0⟩))
    · have hE : (x, b) ∈ E := by
        simp only [E, Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨⟨hx.2, hA0⟩, hx.1, hb⟩
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx.1, hE⟩))
  have hleA0 : (A.filter (fun x => (x, b) ∈ A0)).card ≤ ra := by
    have h1 : (A.filter (fun x => (x, b) ∈ A0)).card ≤ dIn A0 b := by
      unfold dIn
      have hinj : Function.Injective (fun x : V => ((x, b) : V × V)) := by
        intro x1 x2 h; exact congrArg Prod.fst h
      have himg : (A.filter (fun x => (x, b) ∈ A0)).image (fun x : V => ((x, b) : V × V))
          ⊆ A0.filter (fun p => p.2 = b) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        rw [Finset.mem_filter] at hx
        exact Finset.mem_filter.mpr ⟨hx.2, rfl⟩
      calc (A.filter (fun x => (x, b) ∈ A0)).card
          = ((A.filter (fun x => (x, b) ∈ A0)).image
              (fun x : V => ((x, b) : V × V))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (A0.filter (fun p => p.2 = b)).card := Finset.card_le_card himg
    exact le_trans h1 (hinA0 b)
  calc pairArcCard D A {b} = (A.filter (fun x => (x, b) ∈ D)).card := by
        rw [pairArcCard_singleton_right]
    _ ≤ ((A.filter (fun x => (x, b) ∈ E)) ∪ (A.filter (fun x => (x, b) ∈ A0))).card :=
        Finset.card_le_card hsub
    _ ≤ (A.filter (fun x => (x, b) ∈ E)).card + (A.filter (fun x => (x, b) ∈ A0)).card :=
        Finset.card_union_le _ _
    _ ≤ pairArcCard E A {b} + ra := by
        rw [pairArcCard_singleton_right]
        exact add_le_add_left hleA0 _

private lemma exists_perfect_matching_residual
    {V : Type} [Fintype V] [DecidableEq V]
    {ε d : ℝ} (hε : 0 < ε) (hεd : 4 * ε ≤ d)
    {m : ℕ} (hmpos : 0 < m)
    {D A0 : Finset (V × V)} {A B : Finset V}
    (hAcard : A.card = m) (hBcard : B.card = m)
    (hreg : IsEpsRegular ε D A B) (hdens : d ≤ pairDensity D A B)
    (hout : ∀ a ∈ A, (d - ε) * (m : ℝ) ≤ (pairArcCard D {a} B : ℝ))
    (hin : ∀ b ∈ B, (d - ε) * (m : ℝ) ≤ (pairArcCard D A {b} : ℝ))
    {ra : ℕ} (hraout : ∀ v : V, dOut A0 v ≤ ra) (hrain : ∀ v : V, dIn A0 v ≤ ra)
    (hra : (ra : ℝ) ≤ d * (m : ℝ) / 4) :
    ∃ M : Finset (V × V),
      M ⊆ D \ A0 ∧
      (∀ a ∈ A, dOut M a = 1) ∧
      (∀ b ∈ B, dIn M b = 1) ∧
      (∀ p ∈ M, p.1 ∈ A ∧ p.2 ∈ B) ∧
      M.card = m := by
  classical
  let E : Finset (V × V) := (D \ A0).filter (fun p => p.1 ∈ A ∧ p.2 ∈ B)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hdm : 0 < d := by linarith
  have hlowE : (d - ε) * (m : ℝ) - (ra : ℝ) ≥ d * (m : ℝ) / 2 := by
    have hεm : ε * (m : ℝ) ≤ (d / 4) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hmR.le
    nlinarith [hra, hεm, hmR, hdm]
  have hgtε : ε * (m : ℝ) < (d - ε) * (m : ℝ) - (ra : ℝ) := by
    have h1 : ε * (m : ℝ) < (d / 2) * (m : ℝ) := by
      apply mul_lt_mul_of_pos_right _ hmR
      linarith
    linarith
  have hEout : ∀ a ∈ A, (d - ε) * (m : ℝ) - (ra : ℝ) ≤ (pairArcCard E {a} B : ℝ) := by
    intro a ha
    have h1 := hout a ha
    have h2 := pairArcCard_residual_out_ge (D := D) (A0 := A0) (A := A) (B := B) hraout a ha
    have h2r : (pairArcCard D {a} B : ℝ) ≤ (pairArcCard E {a} B : ℝ) + (ra : ℝ) := by
      exact_mod_cast h2
    linarith
  have hEin : ∀ b ∈ B, (d - ε) * (m : ℝ) - (ra : ℝ) ≤ (pairArcCard E A {b} : ℝ) := by
    intro b hb
    have h1 := hin b hb
    have h2 := pairArcCard_residual_in_ge (D := D) (A0 := A0) (A := A) (B := B) hrain b hb
    have h2r : (pairArcCard D A {b} : ℝ) ≤ (pairArcCard E A {b} : ℝ) + (ra : ℝ) := by
      exact_mod_cast h2
    linarith
  let t : {a // a ∈ A} → Finset {b // b ∈ B} :=
    fun a => Finset.univ.filter (fun b => (a.1, b.1) ∈ E)
  have ht_mem : ∀ (a : {a // a ∈ A}) (b : {b // b ∈ B}),
      b ∈ t a ↔ (a.1, b.1) ∈ E := by
    intro a b; simp [t]
  have ht_card : ∀ a : {a // a ∈ A}, (t a).card = pairArcCard E {a.1} B := by
    intro a
    rw [pairArcCard_singleton_left]
    refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_filter.mpr ⟨b.2, (ht_mem a b).mp hb⟩
    · intro b₁ _ b₂ _ h; exact Subtype.ext h
    · intro y hy
      simp only [Finset.mem_filter] at hy
      exact ⟨⟨y, hy.1⟩, (ht_mem a ⟨y, hy.1⟩).mpr hy.2, rfl⟩
  have hcardA : Fintype.card {a // a ∈ A} = m := by rw [Fintype.card_coe, hAcard]
  have hcardB : Fintype.card {b // b ∈ B} = m := by rw [Fintype.card_coe, hBcard]
  have hHall : ∀ s : Finset {a // a ∈ A}, s.card ≤ (s.biUnion t).card := by
    intro s
    set N := s.biUnion t with hNdef
    by_contra hlt
    push_neg at hlt
    have hN_le_m : N.card ≤ m := by
      calc N.card ≤ (Finset.univ : Finset {b // b ∈ B}).card := Finset.card_le_univ N
        _ = m := by rw [Finset.card_univ, hcardB]
    have hs_le_m : s.card ≤ m := by
      calc s.card ≤ (Finset.univ : Finset {a // a ∈ A}).card := Finset.card_le_univ s
        _ = m := by rw [Finset.card_univ, hcardA]
    have hs_pos : 0 < s.card := by omega
    let S : Finset V := s.image Subtype.val
    let W : Finset {b // b ∈ B} := Finset.univ \ N
    let Wv : Finset V := W.image Subtype.val
    have hS_sub : S ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact a.2
    have hW_sub : Wv ⊆ B := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
      exact b.2
    have hS_card : S.card = s.card := by
      dsimp only [S]
      exact Finset.card_image_of_injective s Subtype.val_injective
    have hWv_card : Wv.card = m - N.card := by
      dsimp only [Wv]
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      dsimp only [W]
      rw [Finset.card_sdiff (Finset.subset_univ N), Finset.card_univ, hcardB]
    have hno_arc : ∀ x ∈ S, ∀ y ∈ Wv, (x, y) ∉ E := by
      intro x hxS y hyW hxy
      rcases Finset.mem_image.mp hxS with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hyW with ⟨b, hbW, rfl⟩
      have hbW' : b ∈ Finset.univ \ N := by simpa [W] using hbW
      have hbN : b ∈ N := Finset.mem_biUnion.mpr ⟨a, ha, (ht_mem a b).mpr hxy⟩
      exact (Finset.mem_sdiff.mp hbW').2 hbN
    have hS_real : (S.card : ℝ) = (s.card : ℝ) := by exact_mod_cast hS_card
    have hN_lt : (N.card : ℝ) < (s.card : ℝ) := by exact_mod_cast hlt
    by_cases hsmallS : (S.card : ℝ) < ε * (m : ℝ)
    · rcases Finset.card_pos.mp hs_pos with ⟨a, ha⟩
      have hsub : t a ⊆ N := Finset.subset_biUnion_of_mem t ha
      have hle : (t a).card ≤ N.card := Finset.card_le_card hsub
      have hdeg := hEout a.1 a.2
      rw [← ht_card a] at hdeg
      have hleR : ((t a).card : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast hle
      have hN_ltS : (N.card : ℝ) < (S.card : ℝ) := by rw [hS_real]; exact hN_lt
      linarith
    · push_neg at hsmallS
      have hW_ne : W.Nonempty := by
        by_contra hWempty
        rw [Finset.not_nonempty_iff_eq_empty] at hWempty
        have hWv0 : Wv.card = 0 := by simp [Wv, hWempty]
        omega
      by_cases hsmallW : (Wv.card : ℝ) < ε * (m : ℝ)
      · rcases hW_ne with ⟨b, hbW⟩
        have hbW' : b ∈ Finset.univ \ N := by simpa [W] using hbW
        have hbN : b ∉ N := (Finset.mem_sdiff.mp hbW').2
        have hcard_le : pairArcCard E A {b.1} ≤ m - s.card := by
          have hsub : A.filter (fun x => (x, b.1) ∈ E) ⊆ A \ S := by
            intro x hx
            rw [Finset.mem_filter] at hx
            refine Finset.mem_sdiff.mpr ⟨hx.1, ?_⟩
            intro hxS
            rcases Finset.mem_image.mp hxS with ⟨a, ha, rfl⟩
            have hbN' : b ∈ N := Finset.mem_biUnion.mpr ⟨a, ha, (ht_mem a b).mpr hx.2⟩
            exact hbN hbN'
          calc pairArcCard E A {b.1}
              = (A.filter (fun x => (x, b.1) ∈ E)).card := by
                rw [pairArcCard_singleton_right]
            _ ≤ (A \ S).card := Finset.card_le_card hsub
            _ = m - s.card := by
              rw [Finset.card_sdiff hS_sub, hAcard, hS_card]
        have hdeg := hEin b.1 b.2
        have hle_real : ((pairArcCard E A {b.1} : ℕ) : ℝ) ≤ ((m - s.card : ℕ) : ℝ) := by
          exact_mod_cast hcard_le
        rw [Nat.cast_sub hs_le_m] at hle_real
        have hWv_real : (Wv.card : ℝ) = (m : ℝ) - (N.card : ℝ) := by
          rw [hWv_card, Nat.cast_sub hN_le_m]
        have h1 : (m : ℝ) - (s.card : ℝ) < (Wv.card : ℝ) := by
          rw [hWv_real]; linarith [hN_lt]
        linarith
      · push_neg at hsmallW
        have hSbig : ε * (A.card : ℝ) ≤ (S.card : ℝ) := by rw [hAcard]; exact hsmallS
        have hWbig : ε * (B.card : ℝ) ≤ (Wv.card : ℝ) := by rw [hBcard]; exact hsmallW
        have hsm_pos : (0 : ℝ) < ε * (m : ℝ) := mul_pos hε hmR
        have hSposR : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le hsm_pos (by simpa [hAcard] using hSbig)
        have hWposR : (0 : ℝ) < (Wv.card : ℝ) := lt_of_lt_of_le hsm_pos (by simpa [hBcard] using hWbig)
        have hSpos : 0 < S.card := by exact_mod_cast hSposR
        have hWpos : 0 < Wv.card := by exact_mod_cast hWposR
        -- regularity lower bound on the pair (S, Wv)
        have hregSW := hreg S Wv hS_sub hW_sub hSbig hWbig
        have hdensSW : d - ε ≤ pairDensity D S Wv := by
          have := (abs_le.mp hregSW).2
          linarith
        have hXYpos : (0 : ℝ) < (S.card : ℝ) * (Wv.card : ℝ) := mul_pos hSposR hWposR
        rw [pairDensity, le_div_iff₀ hXYpos] at hdensSW
        have hDlower : (d - ε) * (S.card : ℝ) * (Wv.card : ℝ) ≤ (pairArcCard D S Wv : ℝ) := by
          linarith
        -- upper bound through the removed subdigraph `A0`
        have hD_le_A0 : pairArcCard D S Wv ≤ pairArcCard A0 S Wv := by
          unfold pairArcCard
          refine Finset.card_le_card ?_
          intro p hp
          rw [Finset.mem_filter] at hp ⊢
          rcases hp with ⟨hpD, hpS, hpW⟩
          by_cases hpA0 : p ∈ A0
          · exact ⟨hpA0, hpS, hpW⟩
          · exfalso
            have hpE : p ∈ E := by
              simp only [E, Finset.mem_filter, Finset.mem_sdiff]
              exact ⟨⟨hpD, hpA0⟩, hS_sub hpS, hW_sub hpW⟩
            exact hno_arc p.1 hpS p.2 hpW hpE
        have hD_le_A0R : (pairArcCard D S Wv : ℝ) ≤ (pairArcCard A0 S Wv : ℝ) := by
          exact_mod_cast hD_le_A0
        have hA0_out : pairArcCard A0 S Wv ≤ S.card * ra := by
          rw [pairArcCard_eq_sum_out]
          calc ∑ x ∈ S, (Wv.filter (fun y => (x, y) ∈ A0)).card
              ≤ ∑ _x ∈ S, ra := by
                refine Finset.sum_le_sum ?_
                intro x hxS
                have hle : (Wv.filter (fun y => (x, y) ∈ A0)).card ≤ dOut A0 x := by
                  unfold dOut
                  have hinj : Function.Injective (fun y : V => ((x, y) : V × V)) := by
                    intro y1 y2 h; exact congrArg Prod.snd h
                  have himg : (Wv.filter (fun y => (x, y) ∈ A0)).image
                      (fun y : V => ((x, y) : V × V)) ⊆ A0.filter (fun p => p.1 = x) := by
                    intro p hp
                    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
                    rw [Finset.mem_filter] at hy
                    exact Finset.mem_filter.mpr ⟨hy.2, rfl⟩
                  calc (Wv.filter (fun y => (x, y) ∈ A0)).card
                      = ((Wv.filter (fun y => (x, y) ∈ A0)).image
                          (fun y : V => ((x, y) : V × V))).card :=
                        (Finset.card_image_of_injective _ hinj).symm
                    _ ≤ (A0.filter (fun p => p.1 = x)).card := Finset.card_le_card himg
                exact le_trans hle (hraout x)
            _ = S.card * ra := by
                rw [Finset.sum_const, nsmul_eq_mul]
                simp
        have hA0_in : pairArcCard A0 S Wv ≤ Wv.card * ra := by
          rw [pairArcCard_eq_sum_in]
          calc ∑ y ∈ Wv, (S.filter (fun x => (x, y) ∈ A0)).card
              ≤ ∑ _y ∈ Wv, ra := by
                refine Finset.sum_le_sum ?_
                intro y hyW
                have hle : (S.filter (fun x => (x, y) ∈ A0)).card ≤ dIn A0 y := by
                  unfold dIn
                  have hinj : Function.Injective (fun x : V => ((x, y) : V × V)) := by
                    intro x1 x2 h; exact congrArg Prod.fst h
                  have himg : (S.filter (fun x => (x, y) ∈ A0)).image
                      (fun x : V => ((x, y) : V × V)) ⊆ A0.filter (fun p => p.2 = y) := by
                    intro p hp
                    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
                    rw [Finset.mem_filter] at hx
                    exact Finset.mem_filter.mpr ⟨hx.2, rfl⟩
                  calc (S.filter (fun x => (x, y) ∈ A0)).card
                      = ((S.filter (fun x => (x, y) ∈ A0)).image
                          (fun x : V => ((x, y) : V × V))).card :=
                        (Finset.card_image_of_injective _ hinj).symm
                    _ ≤ (A0.filter (fun p => p.2 = y)).card := Finset.card_le_card himg
                exact le_trans hle (hrain y)
            _ = Wv.card * ra := by
                rw [Finset.sum_const, nsmul_eq_mul]
                simp
        have hA0_outR : (pairArcCard A0 S Wv : ℝ) ≤ (S.card : ℝ) * (ra : ℝ) := by
          exact_mod_cast hA0_out
        have hA0_inR : (pairArcCard A0 S Wv : ℝ) ≤ (Wv.card : ℝ) * (ra : ℝ) := by
          exact_mod_cast hA0_in
        have hbigW : (d - ε) * (Wv.card : ℝ) ≤ (ra : ℝ) := by
          have h1 : (S.card : ℝ) * ((d - ε) * (Wv.card : ℝ)) ≤ (S.card : ℝ) * (ra : ℝ) := by
            have h0 : (S.card : ℝ) * ((d - ε) * (Wv.card : ℝ))
                = (d - ε) * (S.card : ℝ) * (Wv.card : ℝ) := by ring
            linarith [hDlower, hD_le_A0R, hA0_outR, h0]
          exact le_of_mul_le_mul_left h1 hSposR
        have hbigS : (d - ε) * (S.card : ℝ) ≤ (ra : ℝ) := by
          have h1 : (Wv.card : ℝ) * ((d - ε) * (S.card : ℝ)) ≤ (Wv.card : ℝ) * (ra : ℝ) := by
            have h0 : (Wv.card : ℝ) * ((d - ε) * (S.card : ℝ))
                = (d - ε) * (S.card : ℝ) * (Wv.card : ℝ) := by ring
            linarith [hDlower, hD_le_A0R, hA0_inR, h0]
          exact le_of_mul_le_mul_left h1 hWposR
        have hsum_le : (d - ε) * ((S.card : ℝ) + (Wv.card : ℝ)) / 2 ≤ (ra : ℝ) := by
          nlinarith [hbigW, hbigS]
        have hWv_real : (Wv.card : ℝ) = (m : ℝ) - (N.card : ℝ) := by
          rw [hWv_card, Nat.cast_sub hN_le_m]
        have hsum_gt : (m : ℝ) < (S.card : ℝ) + (Wv.card : ℝ) := by
          rw [hS_real, hWv_real]; linarith [hN_lt]
        have hdεpos : 0 < d - ε := by linarith
        have hdmul : (d - ε) * (m : ℝ) < (d - ε) * ((S.card : ℝ) + (Wv.card : ℝ)) :=
          mul_lt_mul_of_pos_left hsum_gt hdεpos
        have hra_gt : (d - ε) * (m : ℝ) / 2 < (ra : ℝ) := by linarith
        have hddiv : d * (m : ℝ) / 4 ≤ (d - ε) * (m : ℝ) / 2 := by
          have hdiff : (d - ε) * (m : ℝ) / 2 - d * (m : ℝ) / 4 = (d - 2 * ε) * (m : ℝ) / 4 := by ring
          have hnonneg : 0 ≤ (d - 2 * ε) * (m : ℝ) := mul_nonneg (by linarith) hmR.le
          linarith [hdiff, hnonneg]
        linarith
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall with
    ⟨f, hf_inj, hf_mem⟩
  have hf_edge : ∀ a : {a // a ∈ A}, (a.1, (f a).1) ∈ E := by
    intro a
    exact (ht_mem a (f a)).mp (hf_mem a)
  let M : Finset (V × V) :=
    Finset.univ.image (fun a : {a // a ∈ A} => (a.1, (f a).1))
  have hM_sub : M ⊆ D \ A0 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
    exact (Finset.mem_filter.mp (hf_edge a)).1
  have hM_tail : ∀ p ∈ M, p.1 ∈ A ∧ p.2 ∈ B := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
    have hE := hf_edge a
    have h1 : (a.1, (f a).1) ∈ E := hE
    exact ⟨(Finset.mem_filter.mp h1).2.1, (f a).2⟩
  have hM_card : M.card = m := by
    dsimp only [M]
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, hcardA]
    · intro a₁ a₂ h
      exact Subtype.ext (congrArg Prod.fst h)
  have hM_out : ∀ a ∈ A, dOut M a = 1 := by
    intro a ha
    let a0 : {a // a ∈ A} := ⟨a, ha⟩
    have hfilt : M.filter (fun p => p.1 = a) = {(a, (f a0).1)} := by
      ext p
      simp only [M, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x, rfl⟩, hx⟩
        have hxeq : x = a0 := Subtype.ext (by simpa using hx)
        rw [hxeq]
      · rintro rfl
        exact ⟨⟨a0, rfl⟩, rfl⟩
    unfold dOut
    rw [hfilt, Finset.card_singleton]
  have hM_in : ∀ b ∈ B, dIn M b = 1 := by
    intro b hb
    have hf_surj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [hcardA, hcardB]⟩).2
    rcases hf_surj ⟨b, hb⟩ with ⟨a0, ha0⟩
    have hfst : (f a0).1 = b := by rw [ha0]
    have hfilt : M.filter (fun p => p.2 = b) = {(a0.1, b)} := by
      ext p
      simp only [M, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x, rfl⟩, hx⟩
        have hfa : (f x).1 = b := hx
        have hax : x = a0 := by
          apply hf_inj
          apply Subtype.ext
          rw [hfa, hfst]
        rw [hax, hfst]
      · rintro rfl
        exact ⟨⟨a0, by rw [hfst]⟩, rfl⟩
    unfold dIn
    rw [hfilt, Finset.card_singleton]
  exact ⟨M, hM_sub, hM_out, hM_in, hM_tail, hM_card⟩

/-! ### Main theorem -/

theorem factor_exists : HardChordFactorStatement := by
  unfold HardChordFactorStatement
  intro α hα0 hα1 τ hτ0 hτα hτ16 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  let ε0 : ℝ := min (d / 4) (δ0 / 4)
  have hε0pos : 0 < ε0 := lt_min (by linarith) (by linarith)
  have hε0lt : ε0 < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε0leδ : ε0 ≤ δ0 / 4 := min_le_right _ _
  have hε0le_d : ε0 ≤ d / 4 := min_le_left _ _
  refine ⟨7, le_rfl, ε0, hε0pos, hε0lt, hε0leδ, ?_⟩
  intro L1 hL1
  have hL1pos : 0 < L1 := by omega
  have hL1posR : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast hL1pos
  intro η hη0 hηle
  let δR : ℝ := min (δ0 / 4)
    (min (η * (1 - δ0 / 4) / (2 * (L1 : ℝ))) (d * (1 - δ0 / 4) / (4 * (L1 : ℝ))))
  have hOnePos : (0 : ℝ) < 1 - δ0 / 4 := by linarith
  have hδRpos : 0 < δR := by
    refine lt_min (by linarith) (lt_min ?_ ?_)
    · exact div_pos (mul_pos hη0 hOnePos) (by positivity)
    · exact div_pos (mul_pos hd0 hOnePos) (by positivity)
  have hδRlt : δR < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδR_le_δ04 : δR ≤ δ0 / 4 := min_le_left _ _
  have hδR_le_eta : δR ≤ η * (1 - δ0 / 4) / (2 * (L1 : ℝ)) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hδR_le_d : δR ≤ d * (1 - δ0 / 4) / (4 * (L1 : ℝ)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  let αA : ℝ := δR / 4
  have hαApos : 0 < αA := by positivity
  refine ⟨αA, hαApos, ?_⟩
  intro τ' hτ'0 hτ'le
  have hτα2 : τ ≤ α / 2 := by linarith
  obtain ⟨νR, hνR0, hνRle, n0R, hn0R3, hn0R⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.Sub.reg_expander_subdigraph
      α hα0 hα1 ν τ hν0 hντ hτα2 δR hδRpos hδRlt τ' hτ'0 hτ'le
  have hdenpos : 0 < η * (1 - δ0 / 4) := mul_pos hη0 hOnePos
  obtain ⟨Nη0, hNη0⟩ := exists_nat_ge (2 * (L1 : ℝ) / (η * (1 - δ0 / 4)))
  let n0 : ℕ := max n0R (max Nη0 3)
  refine ⟨νR, hνR0, hνRle, n0, by omega, ?_⟩
  intro n hn V _ _ hcard D hloop hrob r hr hDreg ε hεpos hεle V0 L m Vc R hL0L hLL1
    hsetup h4L hhard
  have hnR : n0R ≤ n := le_trans (le_max_left _ _) hn
  have hnNη : Nη0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : 3 ≤ n := le_trans hn0R3 hnR
  have hLpos : 0 < L := by omega
  rcases hsetup with ⟨hm0, hVccard, hVcdisj, hV0disj, hV0card, hcover, hRloop, hRrob,
    hRdeg, hRpair, hRcyc, hMinOut, hMinIn⟩
  have hmpos : 0 < m := hm0
  have hmposR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  -- cardinality decomposition `n = |V0| + L * m`
  have hcard_sum : Fintype.card V = V0.card + L * m := by
    have hcoverEq : (Finset.univ : Finset V) = V0 ∪ Finset.univ.biUnion Vc := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff]
      exact hcover v
    have hdisj_union : Disjoint V0 (Finset.univ.biUnion Vc) := by
      rw [Finset.disjoint_left]
      intro v hv0 hvbi
      rw [Finset.mem_biUnion] at hvbi
      rcases hvbi with ⟨i, _, hvi⟩
      exact (Finset.disjoint_left.mp (hV0disj i)) hv0 hvi
    have hbiCard : (Finset.univ.biUnion Vc : Finset V).card = L * m := by
      rw [Finset.card_biUnion]
      · simp [hVccard]
      · intro i _ j _ hij
        exact hVcdisj i j hij
    calc Fintype.card V = (Finset.univ : Finset V).card := by rw [Finset.card_univ]
      _ = (V0 ∪ Finset.univ.biUnion Vc).card := by rw [hcoverEq]
      _ = V0.card + (Finset.univ.biUnion Vc).card := Finset.card_union_of_disjoint hdisj_union
      _ = V0.card + L * m := by rw [hbiCard]
  have hcard_n : n = V0.card + L * m := by rw [← hcard]; exact hcard_sum
  have hV0card' : (V0.card : ℝ) ≤ ε * (n : ℝ) := by simpa [hcard] using hV0card
  have hdecomp : (n : ℝ) = (V0.card : ℝ) + (L : ℝ) * (m : ℝ) := by exact_mod_cast hcard_n
  have hmlowε : (1 - ε) * (n : ℝ) ≤ (L1 : ℝ) * (m : ℝ) := by
    have h1 : (1 - ε) * (n : ℝ) ≤ (L : ℝ) * (m : ℝ) := by
      have hring : (1 - ε) * (n : ℝ) = (n : ℝ) - ε * (n : ℝ) := by ring
      linarith [hV0card', hdecomp, hring]
    have h3 : (L : ℝ) * (m : ℝ) ≤ (L1 : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hLL1) hmposR.le
    linarith
  have hmlow : (1 - δ0 / 4) * (n : ℝ) ≤ (L1 : ℝ) * (m : ℝ) := by
    have hle : 1 - δ0 / 4 ≤ 1 - ε := by linarith [hεle, hε0leδ]
    have h1 := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ (n : ℝ))
    linarith
  -- `n0` was chosen so that `η m ≥ 2`
  have hn_ge : 2 * (L1 : ℝ) / (η * (1 - δ0 / 4)) ≤ (n : ℝ) := by
    have hle : (Nη0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnNη
    linarith
  have hprod : (2 : ℝ) * (L1 : ℝ) ≤ η * (1 - δ0 / 4) * (n : ℝ) := by
    have h := (div_le_iff₀ hdenpos).mp hn_ge
    calc (2 : ℝ) * (L1 : ℝ) ≤ (n : ℝ) * (η * (1 - δ0 / 4)) := h
      _ = η * (1 - δ0 / 4) * (n : ℝ) := by ring
  have hmul : η * (1 - δ0 / 4) * (n : ℝ) ≤ η * ((L1 : ℝ) * (m : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hmlow hη0.le
    calc η * (1 - δ0 / 4) * (n : ℝ) = η * ((1 - δ0 / 4) * (n : ℝ)) := by ring
      _ ≤ η * ((L1 : ℝ) * (m : ℝ)) := h
  have hη2 : (2 : ℝ) ≤ η * (m : ℝ) := by
    have h1 : (2 : ℝ) * (L1 : ℝ) ≤ η * ((L1 : ℝ) * (m : ℝ)) := le_trans hprod hmul
    have h2 : η * ((L1 : ℝ) * (m : ℝ)) = (L1 : ℝ) * (η * (m : ℝ)) := by ring
    have h3 : (L1 : ℝ) * 2 ≤ (L1 : ℝ) * (η * (m : ℝ)) := by linarith
    exact le_of_mul_le_mul_left h3 hL1posR
  -- apply the regular robust outexpander extraction
  have hδRn : δR * (n : ℝ) < (r : ℝ) := by
    have h1 : δR * (n : ℝ) ≤ (δ0 / 4) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hδR_le_δ04 (by positivity)
    have h2 : (δ0 / 4) * (n : ℝ) ≤ (δ0 / 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  obtain ⟨A, ra, hAsub, hAreg, hra_lo, hra_hi, hAexp⟩ :=
    hn0R n hnR (V := V) hcard D hloop hrob r hr hδRn hDreg
  have hra_eta : (ra : ℝ) ≤ η * (m : ℝ) / 2 := by
    have h1 : (ra : ℝ) ≤ δR * (n : ℝ) := hra_hi
    have h2 : δR * (n : ℝ) ≤ (η * (1 - δ0 / 4) / (2 * (L1 : ℝ))) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hδR_le_eta (by positivity)
    have h3 : (η * (1 - δ0 / 4) / (2 * (L1 : ℝ))) * (n : ℝ)
        = η * (1 - δ0 / 4) * (n : ℝ) / (2 * (L1 : ℝ)) := by ring
    have hmlow' : η * ((1 - δ0 / 4) * (n : ℝ)) ≤ η * ((L1 : ℝ) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hmlow hη0.le
    have h4 : η * (1 - δ0 / 4) * (n : ℝ) / (2 * (L1 : ℝ)) ≤ η * (m : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hmlow']
    linarith
  have hra_plus_one : (ra : ℝ) + 1 ≤ η * (m : ℝ) := by linarith
  have hra_dm4 : (ra : ℝ) ≤ d * (m : ℝ) / 4 := by
    have h1 : (ra : ℝ) ≤ δR * (n : ℝ) := hra_hi
    have h2 : δR * (n : ℝ) ≤ (d * (1 - δ0 / 4) / (4 * (L1 : ℝ))) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hδR_le_d (by positivity)
    have h3 : (d * (1 - δ0 / 4) / (4 * (L1 : ℝ))) * (n : ℝ)
        = d * (1 - δ0 / 4) * (n : ℝ) / (4 * (L1 : ℝ)) := by ring
    have hmlow' : d * ((1 - δ0 / 4) * (n : ℝ)) ≤ d * ((L1 : ℝ) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hmlow hd0.le
    have h4 : d * (1 - δ0 / 4) * (n : ℝ) / (4 * (L1 : ℝ)) ≤ d * (m : ℝ) / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      nlinarith [hmlow']
    linarith
  have hαA_le : αA * (n : ℝ) ≤ (ra : ℝ) := by
    have h2 : (δR / 4) * (n : ℝ) ≤ (δR / 2) * (n : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [hδRpos]
    change (δR / 4) * (n : ℝ) ≤ (ra : ℝ)
    exact le_trans h2 hra_lo
  have hra_pos : 1 ≤ ra := by
    have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlt : (0 : ℝ) < (ra : ℝ) := lt_of_lt_of_le (mul_pos hαApos hnposR) hαA_le
    have hpos : 0 < ra := by exact_mod_cast hlt
    omega
  -- build a perfect matching in every residual cyclic pair
  have hM_exists : ∀ i : Fin L, ∃ M : Finset (V × V),
      M ⊆ D \ A ∧
      (∀ a ∈ Vc i, dOut M a = 1) ∧
      (∀ b ∈ Vc (cycSucc hLpos i), dIn M b = 1) ∧
      (∀ p ∈ M, p.1 ∈ Vc i ∧ p.2 ∈ Vc (cycSucc hLpos i)) ∧
      M.card = m := by
    intro i
    have hpd := hRpair (i, cycSucc hLpos i) (hRcyc i)
    have h4ε : 4 * ε ≤ d := by
      have h1 : ε ≤ d / 4 := le_trans hεle hε0le_d
      linarith
    exact exists_perfect_matching_residual hεpos h4ε hmpos (hVccard i)
      (hVccard (cycSucc hLpos i)) hpd.1 hpd.2
      (fun a ha => hMinOut i a ha) (fun b hb => hMinIn i b hb)
      (fun v => le_of_eq (hAreg v).1) (fun v => le_of_eq (hAreg v).2) hra_dm4
  choose M hM_sub hM_out hM_in hM_tail hM_card using hM_exists
  let H1 : Finset (V × V) := Finset.univ.biUnion M
  have hVc_eq_of_mem : ∀ {i j : Fin L} {v : V}, v ∈ Vc i → v ∈ Vc j → i = j := by
    intro i j v hi hj
    by_contra hne
    exact (Finset.disjoint_left.mp (hVcdisj i j hne)) hi hj
  have hH1_sub : H1 ⊆ D := by
    intro p hp
    rw [show H1 = Finset.univ.biUnion M from rfl, Finset.mem_biUnion] at hp
    rcases hp with ⟨i, _, hpi⟩
    exact (Finset.mem_sdiff.mp (hM_sub i hpi)).1
  have hH1_disj : Disjoint A H1 := by
    rw [Finset.disjoint_left]
    intro p hpA hpH1
    rw [show H1 = Finset.univ.biUnion M from rfl, Finset.mem_biUnion] at hpH1
    rcases hpH1 with ⟨i, _, hpi⟩
    exact (Finset.mem_sdiff.mp (hM_sub i hpi)).2 hpA
  have hH1_cycle : ∀ u v : V, (u, v) ∈ H1 →
      ∃ i : Fin L, u ∈ Vc i ∧ v ∈ Vc (cycSucc hLpos i) := by
    intro u v huv
    rw [show H1 = Finset.univ.biUnion M from rfl, Finset.mem_biUnion] at huv
    rcases huv with ⟨i, _, hi⟩
    exact ⟨i, (hM_tail i (u, v) hi).1, (hM_tail i (u, v) hi).2⟩
  have hH1_out : ∀ v : V, v ∉ V0 → dOut H1 v = 1 := by
    intro v hvnot
    obtain ⟨i, hvi⟩ : ∃ i : Fin L, v ∈ Vc i := by
      rcases hcover v with h0 | h
      · exact absurd h0 hvnot
      · exact h
    have hfilt : H1.filter (fun p => p.1 = v) = (M i).filter (fun p => p.1 = v) := by
      ext p
      constructor
      · intro hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpH1, hp1⟩
        rw [show H1 = Finset.univ.biUnion M from rfl, Finset.mem_biUnion] at hpH1
        rcases hpH1 with ⟨j, _, hpj⟩
        have hvj : v ∈ Vc j := by rw [← hp1]; exact (hM_tail j p hpj).1
        have hji : j = i := hVc_eq_of_mem hvj hvi
        subst hji
        exact Finset.mem_filter.mpr ⟨hpj, hp1⟩
      · intro hp
        rw [Finset.mem_filter] at hp
        exact Finset.mem_filter.mpr
          ⟨by rw [show H1 = Finset.univ.biUnion M from rfl, Finset.mem_biUnion];
              exact ⟨i, Finset.mem_univ _, hp.1⟩, hp.2⟩
    unfold dOut
    rw [hfilt]
    exact hM_out i v hvi
  have hH1_in : ∀ v : V, v ∉ V0 → dIn H1 v = 1 := by
    intro v hvnot
    obtain ⟨i, hvi⟩ : ∃ i : Fin L, v ∈ Vc i := by
      rcases hcover v with h0 | h
      · exact absurd h0 hvnot
      · exact h
    let i' : Fin L := cycPred hLpos i
    have hvi' : v ∈ Vc (cycSucc hLpos i') := by
      rw [show i' = cycPred hLpos i from rfl, cycSucc_cycPred hLpos i]
      exact hvi
    have hfilt : H1.filter (fun p => p.2 = v) = (M i').filter (fun p => p.2 = v) := by
      ext p
      constructor
      · intro hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpH1, hp2⟩
        rw [show H1 = Finset.univ.biUnion M from rfl, Finset.mem_biUnion] at hpH1
        rcases hpH1 with ⟨j, _, hpj⟩
        have hvj : v ∈ Vc (cycSucc hLpos j) := by rw [← hp2]; exact (hM_tail j p hpj).2
        have hcs : cycSucc hLpos j = cycSucc hLpos i' := hVc_eq_of_mem hvj hvi'
        have hji : j = i' := by
          have h1 := (cycSucc_eq_iff hLpos j (cycSucc hLpos i')).mp hcs
          rwa [cycPred_cycSucc hLpos i'] at h1
        subst hji
        exact Finset.mem_filter.mpr ⟨hpj, hp2⟩
      · intro hp
        rw [Finset.mem_filter] at hp
        exact Finset.mem_filter.mpr
          ⟨by rw [show H1 = Finset.univ.biUnion M from rfl, Finset.mem_biUnion];
              exact ⟨i', Finset.mem_univ _, hp.1⟩, hp.2⟩
    unfold dIn
    rw [hfilt]
    exact hM_in i' v hvi'
  have hPure : IsPureCyclicBlowup (hL := hLpos) V0 Vc H1 1 :=
    ⟨hH1_cycle, fun v hv => ⟨hH1_out v hv, hH1_in v hv⟩⟩
  exact ⟨A, ra, H1, hAsub, hAreg, hra_pos, hαA_le, hra_plus_one, hAexp,
    hH1_sub, hH1_disj, hPure⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Factor
