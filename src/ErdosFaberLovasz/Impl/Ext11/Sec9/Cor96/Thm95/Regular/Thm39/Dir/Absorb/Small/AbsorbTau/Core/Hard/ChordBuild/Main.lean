import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Seq.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Step.Fine.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Walk.Main
import ErdosFaberLovasz.Impl.Thm39MergeL45.SuperregMerge

set_option maxHeartbeats 2000000

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.ChordBuild

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbTauCoreStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAux
open ErdosFaberLovasz.Impl.Thm39MergeL45.SuperregMerge
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Walk (cycSucc_eq_iff cycPred_cycSucc cycSucc_cycPred)

/-- A pair which is `ε`-regular with density at least `d > 2ε` and has singleton
in/out-degrees at least `(d - ε) m` admits a perfect matching.  This is the Hall
argument used to build the cyclic matching `Ac`. -/
private lemma exists_perfect_matching_of_eps_regular
    {V : Type} [Fintype V] [DecidableEq V]
    {ε d : ℝ} (hε : 0 < ε) (hεd : 2 * ε < d)
    {m : ℕ} (hmpos : 0 < m) {D : Finset (V × V)} {A B : Finset V}
    (hA : A.card = m) (hB : B.card = m)
    (hreg : IsEpsRegular ε D A B) (hdens : d ≤ pairDensity D A B)
    (hout : ∀ a ∈ A, (d - ε) * (m : ℝ) ≤ (pairArcCard D {a} B : ℝ))
    (hin : ∀ b ∈ B, (d - ε) * (m : ℝ) ≤ (pairArcCard D A {b} : ℝ)) :
    ∃ M : Finset (V × V), M ⊆ D ∧
      (∀ a ∈ A, dOut M a = 1) ∧ (∀ b ∈ B, dIn M b = 1) ∧
      (∀ p ∈ M, p.1 ∈ A ∧ p.2 ∈ B) ∧ M.card = m := by
  classical
  let t : {a // a ∈ A} → Finset {b // b ∈ B} :=
    fun a => Finset.univ.filter (fun b => (a.1, b.1) ∈ D)
  have ht_mem : ∀ (a : {a // a ∈ A}) (b : {b // b ∈ B}),
      b ∈ t a ↔ (a.1, b.1) ∈ D := by
    intro a b; simp [t]
  have ht_card : ∀ a : {a // a ∈ A}, (t a).card = pairArcCard D {a.1} B := by
    intro a
    rw [pairArcCard_singleton_left]
    refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_filter.mpr ⟨b.2, (ht_mem a b).mp hb⟩
    · intro b₁ _ b₂ _ h; exact Subtype.ext h
    · intro y hy
      simp only [Finset.mem_filter] at hy
      exact ⟨⟨y, hy.1⟩, (ht_mem a ⟨y, hy.1⟩).mpr hy.2, rfl⟩
  have hcardA : Fintype.card {a // a ∈ A} = m := by rw [Fintype.card_coe, hA]
  have hcardB : Fintype.card {b // b ∈ B} = m := by rw [Fintype.card_coe, hB]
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
    have hno_arc : ∀ x ∈ S, ∀ y ∈ Wv, (x, y) ∉ D := by
      intro x hxS y hyW hxy
      rcases Finset.mem_image.mp hxS with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hyW with ⟨b, hbW, rfl⟩
      have hbW' : b ∈ Finset.univ \ N := by simpa [W] using hbW
      have hbN : b ∈ N := Finset.mem_biUnion.mpr ⟨a, ha, (ht_mem a b).mpr hxy⟩
      exact (Finset.mem_sdiff.mp hbW').2 hbN
    have hmposR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    have hdm : ε * (m : ℝ) < (d - ε) * (m : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith) hmposR
    by_cases hsmall : (s.card : ℝ) ≤ ε * (m : ℝ)
    · rcases Finset.card_pos.mp hs_pos with ⟨a, ha⟩
      have hsub : t a ⊆ N := Finset.subset_biUnion_of_mem t ha
      have hle : (t a).card ≤ N.card := Finset.card_le_card hsub
      have hdeg := hout a.1 a.2
      have htR : ((t a).card : ℝ) = (pairArcCard D {a.1} B : ℝ) := by rw [ht_card]
      have hle_real : ((t a).card : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast hle
      have hNlt : (N.card : ℝ) < (s.card : ℝ) := by exact_mod_cast hlt
      linarith
    · push_neg at hsmall
      by_cases hWbig : ε * (m : ℝ) ≤ (Wv.card : ℝ)
      · have hρ : 2 * ε < pairDensity D A B := lt_of_lt_of_le hεd hdens
        have hregD : IsEpsDRegular ε (pairDensity D A B) D A B :=
          ⟨hreg, by simp [hε.le]⟩
        have hSbig : ε * (A.card : ℝ) ≤ (S.card : ℝ) := by
          rw [hA, hS_card]; exact le_of_lt hsmall
        have hWbigB : ε * (B.card : ℝ) ≤ (Wv.card : ℝ) := by rwa [hB]
        have hSpos : 0 < S.card := by rw [hS_card]; exact hs_pos
        have hWpos : 0 < Wv.card := by
          have h0 : (0 : ℝ) < ε * (m : ℝ) := mul_pos hε hmposR
          have h1 : (0 : ℝ) < (Wv.card : ℝ) := lt_of_lt_of_le h0 hWbig
          exact_mod_cast h1
        rcases exists_arc_of_regular hregD hρ hS_sub hW_sub hSbig hWbigB hSpos hWpos with
          ⟨x, hxS, y, hyW, hxy⟩
        exact hno_arc x hxS y hyW hxy
      · push_neg at hWbig
        by_cases hWempty : W = ∅
        · have hNu : N = Finset.univ := by
            ext b
            simp only [Finset.mem_univ, iff_true]
            by_contra hb
            have hbW : b ∈ W := by
              rw [show W = Finset.univ \ N from rfl]
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩
            rw [hWempty] at hbW
            exact Finset.not_mem_empty b hbW
          have hNm : N.card = m := by rw [hNu, Finset.card_univ, hcardB]
          omega
        · have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWempty
          rcases hWne with ⟨b, hbW⟩
          have hbW' : b ∈ Finset.univ \ N := by simpa [W] using hbW
          have hbN : b ∉ N := (Finset.mem_sdiff.mp hbW').2
          have hdeg := hin b.1 b.2
          have hcard_le : pairArcCard D A {b.1} ≤ m - s.card := by
            have hsub : A.filter (fun x => (x, b.1) ∈ D) ⊆ A \ S := by
              intro x hx
              rw [Finset.mem_filter] at hx
              refine Finset.mem_sdiff.mpr ⟨hx.1, ?_⟩
              intro hxS
              rcases Finset.mem_image.mp hxS with ⟨a, ha, rfl⟩
              have hbN' : b ∈ N := Finset.mem_biUnion.mpr ⟨a, ha, (ht_mem a b).mpr hx.2⟩
              exact hbN hbN'
            calc pairArcCard D A {b.1}
                = (A.filter (fun x => (x, b.1) ∈ D)).card := by
                  rw [pairArcCard_singleton_right]
              _ ≤ (A \ S).card := Finset.card_le_card hsub
              _ = m - s.card := by
                rw [Finset.card_sdiff hS_sub, hA, hS_card]
          have hNs : (N.card : ℝ) < (s.card : ℝ) := by exact_mod_cast hlt
          have hWv_real : (Wv.card : ℝ) = (m : ℝ) - (N.card : ℝ) := by
            rw [hWv_card, Nat.cast_sub hN_le_m]
          have hle_real : ((pairArcCard D A {b.1} : ℕ) : ℝ) ≤ ((m - s.card : ℕ) : ℝ) := by
            exact_mod_cast hcard_le
          rw [Nat.cast_sub (by omega : s.card ≤ m)] at hle_real
          linarith
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall with
    ⟨f, hf_inj, hf_mem⟩
  have hf_edge : ∀ a : {a // a ∈ A}, (a.1, (f a).1) ∈ D := by
    intro a
    exact (ht_mem a (f a)).mp (hf_mem a)
  let M : Finset (V × V) :=
    Finset.univ.image (fun a : {a // a ∈ A} => (a.1, (f a).1))
  have hM_sub : M ⊆ D := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
    exact hf_edge a
  have hM_tail : ∀ p ∈ M, p.1 ∈ A ∧ p.2 ∈ B := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
    exact ⟨a.2, (f a).2⟩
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

/-- Main construction: the biregular chord absorber with trivial `Ac` (a cyclic
perfect matching), empty `Au` and `Ae`, and degrees `rCA = d1 = rc = 1`,
`ru = re = 0`. -/
theorem biregular_chord_build : BiregularChordBuildStatement := by
  unfold BiregularChordBuildStatement
  intro α hα0 hα1 τ hτ0 hτα hτ16 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  -- Universal walk threshold (Lemma 9.1).
  have huw :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Walk.universal_walk_from_chord
      ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Seq.chord_sequence
  obtain ⟨Lw, hLw7, huwL⟩ := huw α ν τ hα0 hα1 hν0 hντ hτα hτ16
  -- Fine subcluster walk thresholds (Lemmas 9.2--9.3).
  obtain ⟨L0f, hL0f7, ε0f, hε0f0, hε0f1, hε0fle, hfine⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Step.Fine.chord_fine
      α hα0 hα1 τ hτ0 hτα hτ16 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  let L0 : ℕ := max L0f Lw
  have hL0_7 : 7 ≤ L0 := le_trans hL0f7 (le_max_left L0f Lw)
  let ε0 : ℝ := min ε0f (d / 4)
  have hε0_pos : 0 < ε0 := lt_min hε0f0 (by linarith)
  have hε0_lt1 : ε0 < 1 := lt_of_le_of_lt (min_le_left _ _) hε0f1
  have hε0_le_δ : ε0 ≤ δ0 / 4 := le_trans (min_le_left _ _) hε0fle
  have hε0_le_d : ε0 ≤ d / 4 := min_le_right _ _
  have hε0_le_f : ε0 ≤ ε0f := min_le_left _ _
  refine ⟨L0, hL0_7, ε0, hε0_pos, hε0_lt1, hε0_le_δ, ?_⟩
  intro L1 hL1
  have hL0fL1 : L0f ≤ L1 := le_trans (le_max_left L0f Lw) hL1
  obtain ⟨γf, hγf0, hγfle, n0f, hn0f3, hn0f⟩ := hfine L1 hL0fL1
  intro η hη0 hηle
  have hL1pos : 0 < L1 := by omega
  have h1ε0 : (0 : ℝ) < 1 - ε0 := by linarith
  have hdenpos : 0 < η * (1 - ε0) := mul_pos hη0 h1ε0
  have hL1posR : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast hL1pos
  obtain ⟨Nη0, hNη0⟩ := exists_nat_ge ((L1 : ℝ) / (η * (1 - ε0)))
  let Nη : ℕ := max Nη0 3
  have hNη3 : 3 ≤ Nη := le_max_right Nη0 3
  have hNη : (L1 : ℝ) / (η * (1 - ε0)) ≤ (Nη : ℝ) := by
    have h1 : (Nη0 : ℝ) ≤ (Nη : ℝ) := by exact_mod_cast le_max_left Nη0 3
    linarith
  refine ⟨γf, hγf0, hγfle, max n0f Nη, by omega, ?_⟩
  intro n hn
  have hn_f : n0f ≤ n := le_trans (le_max_left _ _) hn
  have hn_η : Nη ≤ n := le_trans (le_max_right _ _) hn
  intro V _ _ hcard D hloop hrob r hr hDreg ε hεpos hεle V0 L m Vc R hL0L hLL1
    hsetup h4L hhard
  have hLf : L0f ≤ L := le_trans (le_max_left L0f Lw) hL0L
  have hLw : Lw ≤ L := le_trans (le_max_right L0f Lw) hL0L
  have hLpos : 0 < L := by omega
  have hε_le_f : ε ≤ ε0f := le_trans hεle (le_trans hε0_le_f (le_rfl))
  have hε_le_d4 : ε ≤ d / 4 := le_trans hεle hε0_le_d
  have hε2d : 2 * ε < d := by linarith
  obtain ⟨ℓ0, hℓ0, hF⟩ :=
    hn0f n hn_f (V := V) hcard D hloop hrob r hr hDreg ε hεpos hε_le_f V0 L m Vc R hLf hLL1
      hsetup h4L hhard
  rcases hsetup with ⟨hm0, hVccard, hVcdisj, hV0disj, hV0card, hcover, hRloop, hRrob,
    hRdeg, hRpair, hRcyc, hMinOut, hMinIn⟩
  -- `m` is large (`4L ≤ m` and `L ≥ 7`) and `n0` was chosen so that `η m ≥ 1`.
  have hL7 : 7 ≤ L := le_trans hL0_7 hL0L
  have hm28 : 28 ≤ m := by
    have h4L' : (4 : ℝ) * (L : ℝ) ≤ (m : ℝ) := h4L
    have h7L : (7 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL7
    have h47 : (4 : ℝ) * 7 ≤ (4 : ℝ) * (L : ℝ) :=
      mul_le_mul_of_nonneg_left h7L (by norm_num)
    have h4L' : (4 : ℝ) * (L : ℝ) ≤ (m : ℝ) := h4L
    have : (28 : ℝ) ≤ (m : ℝ) := by norm_num at h47; linarith
    exact_mod_cast this
  have hmpos : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hmposR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmposR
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
  -- `η m ≥ 1`.
  have hηm : (1 : ℝ) ≤ η * (m : ℝ) := by
    have hV0card' : (V0.card : ℝ) ≤ ε * (n : ℝ) := by
      simpa [hcard] using hV0card
    have hdecomp : (n : ℝ) = (V0.card : ℝ) + (L : ℝ) * (m : ℝ) := by
      exact_mod_cast hcard_n
    have hmlow : (1 - ε0) * (n : ℝ) ≤ (L1 : ℝ) * (m : ℝ) := by
      have h1 : (1 - ε) * (n : ℝ) ≤ (L : ℝ) * (m : ℝ) := by
        have hring : (1 - ε) * (n : ℝ) = (n : ℝ) - ε * (n : ℝ) := by ring
        linarith [hV0card', hdecomp, hring]
      have h2 : (1 - ε0) * (n : ℝ) ≤ (1 - ε) * (n : ℝ) := by
        have hle : 1 - ε0 ≤ 1 - ε := by linarith
        have hn0' : (0 : ℝ) ≤ (n : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_right hle hn0'
      have h3 : (L : ℝ) * (m : ℝ) ≤ (L1 : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hLL1) hmposR.le
      linarith
    have hn_ge : (L1 : ℝ) / (η * (1 - ε0)) ≤ (n : ℝ) := by
      have hNle : (Nη : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_η
      linarith
    have hprod : (L1 : ℝ) ≤ η * (1 - ε0) * (n : ℝ) := by
      have h := (div_le_iff₀ hdenpos).mp hn_ge
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have hmul : η * (1 - ε0) * (n : ℝ) ≤ η * ((L1 : ℝ) * (m : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hmlow hη0.le
      simpa [mul_assoc] using h
    have hfinal : (L1 : ℝ) ≤ (L1 : ℝ) * (η * (m : ℝ)) := by
      have hring : η * ((L1 : ℝ) * (m : ℝ)) = (L1 : ℝ) * (η * (m : ℝ)) := by ring
      linarith [hprod, hmul, hring]
    have hfinal2 : (L1 : ℝ) * 1 ≤ (L1 : ℝ) * (η * (m : ℝ)) := by simpa using hfinal
    exact le_of_mul_le_mul_left hfinal2 hL1posR
  -- Build a perfect matching in every cyclic pair.
  have hVc_eq_of_mem : ∀ {i j : Fin L} {v : V}, v ∈ Vc i → v ∈ Vc j → i = j := by
    intro i j v hi hj
    by_contra hne
    exact (Finset.disjoint_left.mp (hVcdisj i j hne)) hi hj
  have hM_exists : ∀ i : Fin L, ∃ M : Finset (V × V),
      M ⊆ D ∧ (∀ a ∈ Vc i, dOut M a = 1) ∧
      (∀ b ∈ Vc (cycSucc hLpos i), dIn M b = 1) ∧
      (∀ p ∈ M, p.1 ∈ Vc i ∧ p.2 ∈ Vc (cycSucc hLpos i)) ∧ M.card = m := by
    intro i
    have hp := hRpair (i, cycSucc hLpos i) (hRcyc i)
    exact exists_perfect_matching_of_eps_regular hεpos hε2d hmpos (hVccard i)
      (hVccard (cycSucc hLpos i)) hp.1 hp.2 (fun a ha => hMinOut i a ha)
      (fun b hb => hMinIn i b hb)
  choose M hM_sub hM_out hM_in hM_tail hM_card using hM_exists
  let Ac : Finset (V × V) := Finset.univ.biUnion M
  have hAc_sub : Ac ⊆ D := by
    intro p hp
    rw [show Ac = Finset.univ.biUnion M from rfl, Finset.mem_biUnion] at hp
    rcases hp with ⟨i, _, hpi⟩
    exact hM_sub i hpi
  have hAc_cycle : ∀ a ∈ Ac, ∃ i : Fin L, a.1 ∈ Vc i ∧ a.2 ∈ Vc (cycSucc hLpos i) := by
    intro a ha
    rw [show Ac = Finset.univ.biUnion M from rfl, Finset.mem_biUnion] at ha
    rcases ha with ⟨i, _, hai⟩
    exact ⟨i, (hM_tail i a hai).1, (hM_tail i a hai).2⟩
  have hAc_noV0 : ∀ a ∈ Ac, a.1 ∉ V0 ∧ a.2 ∉ V0 := by
    intro a ha
    obtain ⟨i, h1, h2⟩ := hAc_cycle a ha
    refine ⟨?_, ?_⟩
    · intro hv0
      exact (Finset.disjoint_left.mp (hV0disj i)) hv0 h1
    · intro hv0
      exact (Finset.disjoint_left.mp (hV0disj (cycSucc hLpos i))) hv0 h2
  have hAc_out : ∀ v : V, v ∉ V0 → dOut Ac v = 1 := by
    intro v hvnot
    obtain ⟨i, hvi⟩ : ∃ i : Fin L, v ∈ Vc i := by
      rcases hcover v with h0 | h
      · exact absurd h0 hvnot
      · exact h
    have hfilt : Ac.filter (fun p => p.1 = v) = (M i).filter (fun p => p.1 = v) := by
      ext p
      constructor
      · intro hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpAc, hp1⟩
        rw [show Ac = Finset.univ.biUnion M from rfl, Finset.mem_biUnion] at hpAc
        rcases hpAc with ⟨j, _, hpj⟩
        have hvj : v ∈ Vc j := by rw [← hp1]; exact (hM_tail j p hpj).1
        have hji : j = i := hVc_eq_of_mem hvj hvi
        subst hji
        exact Finset.mem_filter.mpr ⟨hpj, hp1⟩
      · intro hp
        rw [Finset.mem_filter] at hp
        exact Finset.mem_filter.mpr
          ⟨by rw [show Ac = Finset.univ.biUnion M from rfl, Finset.mem_biUnion];
              exact ⟨i, Finset.mem_univ _, hp.1⟩, hp.2⟩
    unfold dOut
    rw [hfilt]
    exact hM_out i v hvi
  have hAc_in : ∀ v : V, v ∉ V0 → dIn Ac v = 1 := by
    intro v hvnot
    obtain ⟨i, hvi⟩ : ∃ i : Fin L, v ∈ Vc i := by
      rcases hcover v with h0 | h
      · exact absurd h0 hvnot
      · exact h
    let i' : Fin L := cycPred hLpos i
    have hvi' : v ∈ Vc (cycSucc hLpos i') := by
      rw [show i' = cycPred hLpos i from rfl, cycSucc_cycPred hLpos i]
      exact hvi
    have hfilt : Ac.filter (fun p => p.2 = v) = (M i').filter (fun p => p.2 = v) := by
      ext p
      constructor
      · intro hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpAc, hp2⟩
        rw [show Ac = Finset.univ.biUnion M from rfl, Finset.mem_biUnion] at hpAc
        rcases hpAc with ⟨j, _, hpj⟩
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
          ⟨by rw [show Ac = Finset.univ.biUnion M from rfl, Finset.mem_biUnion];
              exact ⟨i', Finset.mem_univ _, hp.1⟩, hp.2⟩
    unfold dIn
    rw [hfilt]
    exact hM_in i' v hvi'
  -- The cyclic pair cardinalities.
  have hpairCard : ∀ i : Fin L,
      pairArcCard Ac (Vc i) (Vc (cycSucc hLpos i)) = m := by
    intro i
    unfold pairArcCard
    have hfilt : Ac.filter (fun p => p.1 ∈ Vc i ∧ p.2 ∈ Vc (cycSucc hLpos i)) = M i := by
      ext p
      constructor
      · intro hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpAc, hp1, hp2⟩
        rw [show Ac = Finset.univ.biUnion M from rfl, Finset.mem_biUnion] at hpAc
        rcases hpAc with ⟨j, _, hpj⟩
        have hji : j = i := hVc_eq_of_mem (hM_tail j p hpj).1 hp1
        subst hji
        exact hpj
      · intro hp
        exact Finset.mem_filter.mpr
          ⟨by rw [show Ac = Finset.univ.biUnion M from rfl, Finset.mem_biUnion];
              exact ⟨i, Finset.mem_univ _, hp⟩,
            (hM_tail i p hp).1, (hM_tail i p hp).2⟩
    rw [hfilt]
    exact hM_card i
  -- Singleton pair cardinalities for the vertex-degree part of superregularity.
  have hpairOut : ∀ i : Fin L, ∀ a ∈ Vc i,
      pairArcCard Ac {a} (Vc (cycSucc hLpos i)) = 1 := by
    intro i a ha
    unfold pairArcCard
    have hfilt : Ac.filter (fun p => p.1 ∈ ({a} : Finset V) ∧ p.2 ∈ Vc (cycSucc hLpos i)) =
        (M i).filter (fun p => p.1 = a) := by
      ext p
      constructor
      · intro hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpAc, hp1, hp2⟩
        have hp1' : p.1 = a := by simpa using hp1
        rw [show Ac = Finset.univ.biUnion M from rfl, Finset.mem_biUnion] at hpAc
        rcases hpAc with ⟨j, _, hpj⟩
        have hji : j = i := hVc_eq_of_mem (hM_tail j p hpj).1 (by rw [hp1']; exact ha)
        subst hji
        exact Finset.mem_filter.mpr ⟨hpj, hp1'⟩
      · intro hp
        rw [Finset.mem_filter] at hp
        exact Finset.mem_filter.mpr
          ⟨by rw [show Ac = Finset.univ.biUnion M from rfl, Finset.mem_biUnion];
              exact ⟨i, Finset.mem_univ _, hp.1⟩,
            by simp [hp.2], (hM_tail i p hp.1).2⟩
    rw [hfilt]
    exact hM_out i a ha
  have hpairIn : ∀ i : Fin L, ∀ b ∈ Vc (cycSucc hLpos i),
      pairArcCard Ac (Vc i) {b} = 1 := by
    intro i b hb
    unfold pairArcCard
    have hfilt : Ac.filter (fun p => p.1 ∈ Vc i ∧ p.2 ∈ ({b} : Finset V)) =
        (M i).filter (fun p => p.2 = b) := by
      ext p
      constructor
      · intro hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpAc, hp1, hp2⟩
        have hp2' : p.2 = b := by simpa using hp2
        rw [show Ac = Finset.univ.biUnion M from rfl, Finset.mem_biUnion] at hpAc
        rcases hpAc with ⟨j, _, hpj⟩
        have hcs : cycSucc hLpos j = cycSucc hLpos i :=
          hVc_eq_of_mem (i := cycSucc hLpos j) (j := cycSucc hLpos i)
            (hM_tail j p hpj).2 (by rw [hp2']; exact hb)
        have hji : j = i := by
          have h1 := (cycSucc_eq_iff hLpos j (cycSucc hLpos i)).mp hcs
          rwa [cycPred_cycSucc hLpos i] at h1
        subst hji
        exact Finset.mem_filter.mpr ⟨hpj, hp2'⟩
      · intro hp
        rw [Finset.mem_filter] at hp
        exact Finset.mem_filter.mpr
          ⟨by rw [show Ac = Finset.univ.biUnion M from rfl, Finset.mem_biUnion];
              exact ⟨i, Finset.mem_univ _, hp.1⟩,
            (hM_tail i p hp.1).1, by simp [hp.2]⟩
    rw [hfilt]
    exact hM_in i b hb
  -- Superregularity of the cyclic matching.
  have hIsSuper : ∀ i : Fin L,
      IsSuperregular (1 / 2 : ℝ) (1 / (m : ℝ)) Ac (Vc i) (Vc (cycSucc hLpos i)) := by
    intro i
    have hA := hVccard i
    have hB := hVccard (cycSucc hLpos i)
    have hpD : pairDensity Ac (Vc i) (Vc (cycSucc hLpos i)) = 1 / (m : ℝ) := by
      unfold pairDensity
      rw [hpairCard i, hA, hB]
      field_simp [hmne]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro X Y hXA hYB hX hY
      rw [hA] at hX
      rw [hB] at hY
      have hXpos : (0 : ℝ) < (X.card : ℝ) := by linarith [hX, hmposR]
      have hYpos : (0 : ℝ) < (Y.card : ℝ) := by linarith [hY, hmposR]
      have hXY : (pairArcCard Ac X Y : ℝ) ≤ (X.card : ℝ) := by
        rw [pairArcCard_eq_sum_out Ac X Y, Nat.cast_sum]
        calc ∑ x ∈ X, ((Y.filter (fun y => (x, y) ∈ Ac)).card : ℝ)
            ≤ ∑ _x ∈ X, (1 : ℝ) := by
              refine Finset.sum_le_sum ?_
              intro x hxX
              have hxnotV0 : x ∉ V0 := by
                intro hx0
                exact (Finset.disjoint_left.mp (hV0disj i)) hx0 (hXA hxX)
              have hd := hAc_out x hxnotV0
              have hcard1 : (Y.filter (fun y => (x, y) ∈ Ac)).card ≤ 1 := by
                have hinj : Function.Injective (fun y : V => ((x, y) : V × V)) := by
                  intro y1 y2 h
                  exact congrArg Prod.snd h
                have hsub : (Y.filter (fun y => (x, y) ∈ Ac)).image
                      (fun y : V => ((x, y) : V × V)) ⊆
                    Ac.filter (fun p => p.1 = x) := by
                  intro p hp
                  rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
                  rw [Finset.mem_filter] at hy ⊢
                  exact ⟨hy.2, rfl⟩
                calc (Y.filter (fun y => (x, y) ∈ Ac)).card
                    = ((Y.filter (fun y => (x, y) ∈ Ac)).image
                        (fun y : V => ((x, y) : V × V))).card :=
                      (Finset.card_image_of_injective _ hinj).symm
                  _ ≤ (Ac.filter (fun p => p.1 = x)).card := Finset.card_le_card hsub
                  _ = 1 := hd
              have hcard1R : ((Y.filter (fun y => (x, y) ∈ Ac)).card : ℝ) ≤ 1 := by
                exact_mod_cast hcard1
              exact hcard1R
          _ = (X.card : ℝ) := by simp
      have hden_le2 : pairDensity Ac X Y ≤ 2 / (m : ℝ) := by
        unfold pairDensity
        have hdenom : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) := mul_pos hXpos hYpos
        have hm_le_2Y : (m : ℝ) ≤ 2 * (Y.card : ℝ) := by linarith [hY]
        have hXYm : (pairArcCard Ac X Y : ℝ) * (m : ℝ) ≤ (X.card : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hXY hmposR.le
        have hXm : (X.card : ℝ) * (m : ℝ) ≤ 2 * ((X.card : ℝ) * (Y.card : ℝ)) := by
          calc (X.card : ℝ) * (m : ℝ) ≤ (X.card : ℝ) * (2 * (Y.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hm_le_2Y hXpos.le
            _ = 2 * ((X.card : ℝ) * (Y.card : ℝ)) := by ring
        rw [div_le_div_iff₀ hdenom hmposR]
        linarith [hXYm, hXm]
      have hnonneg : 0 ≤ pairDensity Ac X Y := by
        unfold pairDensity
        positivity
      have h1m : (1 : ℝ) / (m : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hmposR]
        have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have h2m2 : (2 : ℝ) / (m : ℝ) ≤ 1 := by
        rw [div_le_iff₀ hmposR]
        have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hden_le2' : pairDensity Ac X Y ≤ 2 * (1 / (m : ℝ)) := by
        calc pairDensity Ac X Y ≤ 2 / (m : ℝ) := hden_le2
          _ = 2 * (1 / (m : ℝ)) := div_eq_mul_one_div 2 (m : ℝ)
      rw [hpD, abs_le]
      constructor <;> linarith [h1m, h2m2, hnonneg, hden_le2', hden_le2]
    · rw [hpD, sub_self, abs_zero]
      norm_num
    · intro a ha
      rw [hpairOut i a ha, hB]
      have hzero : (1 : ℝ) - (1 / (m : ℝ)) * (m : ℝ) = 0 := by
        rw [one_div_mul_cancel hmne, sub_self]
      rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, hzero, abs_zero]
      exact mul_nonneg (by norm_num) hmposR.le
    · intro b hb
      rw [hpairIn i b hb, hA]
      have hzero : (1 : ℝ) - (1 / (m : ℝ)) * (m : ℝ) = 0 := by
        rw [one_div_mul_cancel hmne, sub_self]
      rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, hzero, abs_zero]
      exact mul_nonneg (by norm_num) hmposR.le
  have hAc_superreg : ∃ εA dA : ℝ, 0 < εA ∧ εA < 1 ∧ 0 < dA ∧ dA < 1 ∧
      ∀ i : Fin L, IsSuperregular εA dA Ac (Vc i) (Vc (cycSucc hLpos i)) := by
    refine ⟨1 / 2, 1 / (m : ℝ), by norm_num, by norm_num, ?_, ?_, hIsSuper⟩
    · positivity
    · rw [div_lt_one hmposR]
      exact_mod_cast (by omega : 1 < m)
  -- `V0`-degree zero for `Ac`.
  have hAc_zeroV0 : ∀ x ∈ V0, dOut Ac x = 0 ∧ dIn Ac x = 0 := by
    intro x hx
    constructor
    · unfold dOut
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_not_mem]
      intro p hp
      rw [Finset.mem_filter] at hp
      exact (hAc_noV0 p hp.1).1 (by rw [hp.2]; exact hx)
    · unfold dIn
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_not_mem]
      intro p hp
      rw [Finset.mem_filter] at hp
      exact (hAc_noV0 p hp.1).2 (by rw [hp.2]; exact hx)
  -- Choose the universal walk at `ℓ0`, and the fine setup for it.
  have hUWnonempty := huwL L hLpos hLw R hRloop hRrob hRdeg hRcyc ℓ0 hℓ0
  rcases hUWnonempty with ⟨U⟩
  have hFnonempty := hF U
  rcases hFnonempty with ⟨F⟩
  refine ⟨ℓ0, hℓ0, U, F, Ac, 1, 1, ⟨?_cert⟩⟩
  refine
    { cert_sub := hAc_sub
      cert_bireg := ?_
      cert_d1 := ⟨le_rfl, le_rfl⟩
      cert_rCA := by simpa using hηm
      Ac := Ac
      Au := ∅
      Ae := ∅
      rc := 1
      ru := 0
      re := 0
      parts_sub := ⟨hAc_sub, by simp, by simp⟩
      parts_disj := ⟨by simp, by simp, by simp⟩
      CA_eq := by simp
      deg_eq := by norm_num
      Ac_cycle := hAc_cycle
      Ac_noV0 := hAc_noV0
      Ac_reg := fun v hv => ⟨hAc_out v hv, hAc_in v hv⟩
      Ac_superreg := hAc_superreg
      Au_walk := by intro a ha; simp at ha
      Au_noV0 := by intro a ha; simp at ha
      Au_reg := by intro v hv; simp [dOut, dIn]
      Ae_incident := by intro a ha; simp at ha
      Ae_regV0 := by intro x hx; simp [dOut, dIn]
      Ae_reg := by intro v hv; simp [dOut, dIn] }
  refine ⟨fun v hv => ⟨hAc_out v hv, hAc_in v hv⟩, ?_⟩
  intro x hx
  obtain ⟨h1, h2⟩ := hAc_zeroV0 x hx
  exact ⟨by simpa using h1, by simpa using h2⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.ChordBuild
