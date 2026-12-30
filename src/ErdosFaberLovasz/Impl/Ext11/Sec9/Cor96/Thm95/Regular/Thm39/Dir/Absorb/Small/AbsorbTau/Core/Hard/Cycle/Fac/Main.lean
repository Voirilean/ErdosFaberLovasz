import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardCycleAux

/-!
# 1-factorization of `d1`-regular pure cyclic blow-ups on `V \ V0` (`EFL_CORE_HARD_CYCLE_FAC`)

We prove `PureCyclicBlowupFactorizationStatement` by partitioning `H1` into its
`L` cyclic bipartite slices `E i ⊆ Vc i ×ˢ Vc (cycSucc hL i)`, applying König–Hall
1-factorization (`Finset.all_card_le_biUnion_card_iff_exists_injective` + induction
on `d1`) to each `d1`-regular bipartite slice, and reassembling the `t`-th 1-factors
across all `i : Fin L`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.Fac

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardCycleAux

private lemma cycSucc_injective {L : ℕ} (hL : 0 < L) :
    Function.Injective (cycSucc hL) := by
  intro i j hij
  have hval : (i.1 + 1) % L = (j.1 + 1) % L := congrArg Fin.val hij
  apply Fin.ext
  by_cases hi : i.1 + 1 < L <;> by_cases hj : j.1 + 1 < L
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; omega
  · have hj' : j.1 + 1 = L := by omega
    rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hval; omega
  · have hi' : i.1 + 1 = L := by omega
    rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; omega
  · omega

private lemma cycSucc_surjective {L : ℕ} (hL : 0 < L) :
    Function.Surjective (cycSucc hL) := by
  intro i
  by_cases hi : i.1 = 0
  · refine ⟨⟨L - 1, by omega⟩, ?_⟩
    apply Fin.ext
    change (L - 1 + 1) % L = i.1
    rw [Nat.sub_add_cancel hL, Nat.mod_self, hi]
  · refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
    apply Fin.ext
    change (i.1 - 1 + 1) % L = i.1
    have h1 : i.1 - 1 + 1 = i.1 := by omega
    rw [h1, Nat.mod_eq_of_lt i.2]

private lemma dOut_sdiff_of_subset {V : Type} [DecidableEq V]
    {E M : Finset (V × V)} (hME : M ⊆ E) (u : V) :
    dOut (E \ M) u = dOut E u - dOut M u := by
  unfold dOut
  have hfilt : (E \ M).filter (fun a => a.1 = u) =
      (E.filter (fun a => a.1 = u)) \ (M.filter (fun a => a.1 = u)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hfilt, Finset.card_sdiff (Finset.filter_subset_filter _ hME)]

private lemma dIn_sdiff_of_subset {V : Type} [DecidableEq V]
    {E M : Finset (V × V)} (hME : M ⊆ E) (v : V) :
    dIn (E \ M) v = dIn E v - dIn M v := by
  unfold dIn
  have hfilt : (E \ M).filter (fun a => a.2 = v) =
      (E.filter (fun a => a.2 = v)) \ (M.filter (fun a => a.2 = v)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hfilt, Finset.card_sdiff (Finset.filter_subset_filter _ hME)]

private lemma exists_one_factor {V : Type} [DecidableEq V]
    (A B : Finset V) (hcard : A.card = B.card)
    (E : Finset (V × V)) (k : ℕ) (hk : 1 ≤ k)
    (hE_mem : ∀ a ∈ E, a.1 ∈ A ∧ a.2 ∈ B)
    (hE_out : ∀ u ∈ A, dOut E u = k)
    (hE_in : ∀ v ∈ B, dIn E v = k) :
    ∃ M : Finset (V × V),
      M ⊆ E ∧
      (∀ u ∈ A, dOut M u = 1) ∧
      (∀ v ∈ B, dIn M v = 1) := by
  let t : {u : V // u ∈ A} → Finset V :=
    fun u => (E.filter (fun a => a.1 = u.1)).image Prod.snd
  have hHall : ∀ s : Finset {u : V // u ∈ A}, s.card ≤ (s.biUnion t).card := by
    intro s
    let T : Finset V := s.biUnion t
    let Es : Finset (V × V) := s.biUnion (fun u => E.filter (fun a => a.1 = u.1))
    have hEs_disj : Set.PairwiseDisjoint (s : Set {u : V // u ∈ A})
        (fun u => E.filter (fun a => a.1 = u.1)) := by
      intro u1 _ u2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Finset.mem_filter] at ha1 ha2
      apply hne
      exact Subtype.ext (ha1.2.symm.trans ha2.2)
    have hEs_card : Es.card = s.card * k := by
      dsimp only [Es]
      rw [Finset.card_biUnion hEs_disj]
      have hsum : ∑ u ∈ s, (E.filter (fun a => a.1 = u.1)).card = ∑ _u ∈ s, k := by
        refine Finset.sum_congr rfl ?_
        intro u _
        exact hE_out u.1 u.2
      rw [hsum, Finset.sum_const, smul_eq_mul]
    have hEs_sub : Es ⊆ T.biUnion (fun v => E.filter (fun a => a.2 = v)) := by
      intro a ha
      dsimp only [Es] at ha
      rw [Finset.mem_biUnion] at ha
      rcases ha with ⟨u, hu_s, ha_f⟩
      simp only [Finset.mem_filter] at ha_f
      rw [Finset.mem_biUnion]
      refine ⟨a.2, ?_, Finset.mem_filter.mpr ⟨ha_f.1, rfl⟩⟩
      dsimp only [T]
      rw [Finset.mem_biUnion]
      refine ⟨u, hu_s, ?_⟩
      dsimp only [t]
      rw [Finset.mem_image]
      exact ⟨a, Finset.mem_filter.mpr ha_f, rfl⟩
    have hT_sub : ∀ v ∈ T, v ∈ B := by
      intro v hv
      dsimp only [T] at hv
      rw [Finset.mem_biUnion] at hv
      rcases hv with ⟨u, _, hv_t⟩
      dsimp only [t] at hv_t
      rw [Finset.mem_image] at hv_t
      rcases hv_t with ⟨a, ha_f, rfl⟩
      exact (hE_mem a (Finset.mem_filter.mp ha_f).1).2
    have hEs_le : Es.card ≤ T.card * k := by
      calc Es.card
          ≤ (T.biUnion (fun v => E.filter (fun a => a.2 = v))).card :=
            Finset.card_le_card hEs_sub
        _ ≤ ∑ v ∈ T, (E.filter (fun a => a.2 = v)).card :=
            Finset.card_biUnion_le
        _ = ∑ _v ∈ T, k := by
            refine Finset.sum_congr rfl ?_
            intro v hv
            exact hE_in v (hT_sub v hv)
        _ = T.card * k := by
            rw [Finset.sum_const, smul_eq_mul]
    rw [hEs_card] at hEs_le
    exact Nat.le_of_mul_le_mul_right hEs_le (by omega)
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall with
    ⟨f, hf_inj, hf_mem⟩
  have hf_edge : ∀ u : {u : V // u ∈ A}, (u.1, f u) ∈ E := by
    intro u
    have hu := hf_mem u
    dsimp only [t] at hu
    rw [Finset.mem_image] at hu
    rcases hu with ⟨a, ha_f, ha_snd⟩
    simp only [Finset.mem_filter] at ha_f
    have hpair : a = (u.1, f u) := Prod.ext ha_f.2 ha_snd
    rw [← hpair]
    exact ha_f.1
  let M : Finset (V × V) := A.attach.image (fun u => (u.1, f u))
  refine ⟨M, ?_, ?_, ?_⟩
  · intro a ha
    dsimp only [M] at ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨u, _, rfl⟩
    exact hf_edge u
  · intro u hu
    unfold dOut
    have hfilt : M.filter (fun a => a.1 = u) = {(u, f ⟨u, hu⟩)} := by
      ext a
      simp only [M, Finset.mem_filter, Finset.mem_image, Finset.mem_attach,
        true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x, rfl⟩, hx⟩
        have hxeq : x = ⟨u, hu⟩ := Subtype.ext hx
        rw [hxeq]
      · rintro rfl
        exact ⟨⟨⟨u, hu⟩, rfl⟩, rfl⟩
    rw [hfilt, Finset.card_singleton]
  · intro v hv
    have himg_sub : A.attach.image f ⊆ B := by
      intro w hw
      rw [Finset.mem_image] at hw
      rcases hw with ⟨u, _, rfl⟩
      exact (hE_mem (u.1, f u) (hf_edge u)).2
    have himg_card : (A.attach.image f).card = B.card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach, hcard]
    have himg_eq : A.attach.image f = B :=
      Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
    have hv_img : v ∈ A.attach.image f := himg_eq.symm ▸ hv
    rw [Finset.mem_image] at hv_img
    rcases hv_img with ⟨u, _, hfu⟩
    unfold dIn
    have hfilt : M.filter (fun a => a.2 = v) = {(u.1, v)} := by
      ext a
      simp only [M, Finset.mem_filter, Finset.mem_image, Finset.mem_attach,
        true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x, rfl⟩, hx⟩
        have hxeq : x = u := hf_inj (hx.trans hfu.symm)
        rw [hxeq, hfu]
      · rintro rfl
        exact ⟨⟨u, by rw [hfu]⟩, rfl⟩
    rw [hfilt, Finset.card_singleton]

private lemma bipartite_factorization {V : Type} [DecidableEq V]
    (A B : Finset V) (hcard : A.card = B.card) :
    ∀ k : ℕ, ∀ E : Finset (V × V),
      (∀ a ∈ E, a.1 ∈ A ∧ a.2 ∈ B) →
      (∀ u ∈ A, dOut E u = k) →
      (∀ v ∈ B, dIn E v = k) →
      ∃ F : Fin k → Finset (V × V),
        (∀ i j : Fin k, i ≠ j → Disjoint (F i) (F j)) ∧
        Finset.univ.biUnion F = E ∧
        (∀ i : Fin k,
          (∀ a ∈ F i, a.1 ∈ A ∧ a.2 ∈ B) ∧
          (∀ u ∈ A, dOut (F i) u = 1) ∧
          (∀ v ∈ B, dIn (F i) v = 1)) := by
  intro k
  induction k with
  | zero =>
    intro E hE_mem hE_out _
    have hE_empty : E = ∅ := by
      rw [Finset.eq_empty_iff_forall_not_mem]
      intro a ha
      have hu : a.1 ∈ A := (hE_mem a ha).1
      have hout := hE_out a.1 hu
      have hpos : 0 < dOut E a.1 := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
      omega
    refine ⟨Fin.elim0, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · simp [hE_empty]
    · intro i; exact Fin.elim0 i
  | succ k ih =>
    intro E hE_mem hE_out hE_in
    rcases exists_one_factor A B hcard E (k + 1) (by omega) hE_mem hE_out hE_in with
      ⟨M, hME, hM_out, hM_in⟩
    have hrem_mem : ∀ a ∈ E \ M, a.1 ∈ A ∧ a.2 ∈ B := fun a ha =>
      hE_mem a (Finset.mem_sdiff.mp ha).1
    have hrem_out : ∀ u ∈ A, dOut (E \ M) u = k := by
      intro u hu
      rw [dOut_sdiff_of_subset hME u, hE_out u hu, hM_out u hu]
      omega
    have hrem_in : ∀ v ∈ B, dIn (E \ M) v = k := by
      intro v hv
      rw [dIn_sdiff_of_subset hME v, hE_in v hv, hM_in v hv]
      omega
    rcases ih (E \ M) hrem_mem hrem_out hrem_in with ⟨F', hF'_disj, hF'_union, hF'_fac⟩
    let F : Fin (k + 1) → Finset (V × V) :=
      fun i => if h : i.1 < k then F' ⟨i.1, h⟩ else M
    refine ⟨F, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp only [F]
      by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
      · rw [dif_pos hi, dif_pos hj]
        apply hF'_disj
        intro heq
        apply hij
        exact Fin.ext (Fin.mk.inj heq)
      · rw [dif_pos hi, dif_neg hj, Finset.disjoint_left]
        intro a haF haM
        have ha_rem : a ∈ E \ M := by
          rw [← hF'_union]
          exact Finset.mem_biUnion.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, haF⟩
        exact (Finset.mem_sdiff.mp ha_rem).2 haM
      · rw [dif_neg hi, dif_pos hj, Finset.disjoint_left]
        intro a haM haF
        have ha_rem : a ∈ E \ M := by
          rw [← hF'_union]
          exact Finset.mem_biUnion.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, haF⟩
        exact (Finset.mem_sdiff.mp ha_rem).2 haM
      · exfalso
        apply hij
        exact Fin.ext (by omega)
    · ext a
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨i, _, ha⟩
        dsimp only [F] at ha
        by_cases hi : i.1 < k
        · rw [dif_pos hi] at ha
          have ha_rem : a ∈ E \ M := by
            rw [← hF'_union]
            exact Finset.mem_biUnion.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, ha⟩
          exact (Finset.mem_sdiff.mp ha_rem).1
        · rw [dif_neg hi] at ha
          exact hME ha
      · intro haE
        by_cases haM : a ∈ M
        · refine ⟨⟨k, by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only [F]
          rw [dif_neg (by omega)]
          exact haM
        · have ha_rem : a ∈ E \ M := Finset.mem_sdiff.mpr ⟨haE, haM⟩
          rw [← hF'_union, Finset.mem_biUnion] at ha_rem
          rcases ha_rem with ⟨i, _, haFi⟩
          refine ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only [F]
          rw [dif_pos i.2]
          exact haFi
    · intro i
      dsimp only [F]
      by_cases hi : i.1 < k
      · rw [dif_pos hi]
        exact hF'_fac ⟨i.1, hi⟩
      · rw [dif_neg hi]
        exact ⟨fun a ha => hE_mem a (hME ha), hM_out, hM_in⟩

theorem pure_cyclic_blowup_factorization : PureCyclicBlowupFactorizationStatement := by
  intro V _ _ L m hL V0 Vc hVc_card hVc_disj hV0_disj hpart H1 d1 _hd1 hH1
  let E : Fin L → Finset (V × V) := fun i => H1.filter (fun a => a.1 ∈ Vc i)
  have hslice_mem : ∀ i : Fin L, ∀ a ∈ E i, a.1 ∈ Vc i ∧ a.2 ∈ Vc (cycSucc hL i) := by
    intro i a ha
    simp only [E, Finset.mem_filter] at ha
    rcases hH1.1 a.1 a.2 ha.1 with ⟨j, hj1, hj2⟩
    have hji : j = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hVc_disj j i hne) hj1 ha.2
    subst hji
    exact ⟨ha.2, hj2⟩
  have hslice_out : ∀ i : Fin L, ∀ u ∈ Vc i, dOut (E i) u = d1 := by
    intro i u hu
    have hu_not_V0 : u ∉ V0 := fun h0 => Finset.disjoint_left.mp (hV0_disj i) h0 hu
    have hfilt : (E i).filter (fun a => a.1 = u) = H1.filter (fun a => a.1 = u) := by
      ext a
      simp only [E, Finset.mem_filter]
      constructor
      · rintro ⟨⟨haH, _⟩, ha1⟩; exact ⟨haH, ha1⟩
      · rintro ⟨haH, ha1⟩; exact ⟨⟨haH, ha1 ▸ hu⟩, ha1⟩
    unfold dOut
    rw [hfilt]
    exact (hH1.2 u hu_not_V0).1
  have hslice_in : ∀ i : Fin L, ∀ v ∈ Vc (cycSucc hL i), dIn (E i) v = d1 := by
    intro i v hv
    have hv_not_V0 : v ∉ V0 :=
      fun h0 => Finset.disjoint_left.mp (hV0_disj (cycSucc hL i)) h0 hv
    have hfilt : (E i).filter (fun a => a.2 = v) = H1.filter (fun a => a.2 = v) := by
      ext a
      simp only [E, Finset.mem_filter]
      constructor
      · rintro ⟨⟨haH, _⟩, ha2⟩; exact ⟨haH, ha2⟩
      · rintro ⟨haH, ha2⟩
        rcases hH1.1 a.1 a.2 haH with ⟨j, hj1, hj2⟩
        rw [ha2] at hj2
        have hsucc_eq : cycSucc hL j = cycSucc hL i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hVc_disj _ _ hne) hj2 hv
        have hji : j = i := cycSucc_injective hL hsucc_eq
        subst hji
        exact ⟨⟨haH, hj1⟩, ha2⟩
    unfold dIn
    rw [hfilt]
    exact (hH1.2 v hv_not_V0).2
  have hex : ∀ i : Fin L,
      ∃ Mi : Fin d1 → Finset (V × V),
        (∀ t1 t2 : Fin d1, t1 ≠ t2 → Disjoint (Mi t1) (Mi t2)) ∧
        Finset.univ.biUnion Mi = E i ∧
        (∀ t : Fin d1,
          (∀ a ∈ Mi t, a.1 ∈ Vc i ∧ a.2 ∈ Vc (cycSucc hL i)) ∧
          (∀ u ∈ Vc i, dOut (Mi t) u = 1) ∧
          (∀ v ∈ Vc (cycSucc hL i), dIn (Mi t) v = 1)) := by
    intro i
    exact bipartite_factorization (Vc i) (Vc (cycSucc hL i))
      ((hVc_card i).trans (hVc_card (cycSucc hL i)).symm)
      d1 (E i) (hslice_mem i) (hslice_out i) (hslice_in i)
  choose M hM_disj hM_union hM_fac using hex
  let F : Fin d1 → Finset (V × V) := fun t => Finset.univ.biUnion (fun i : Fin L => M i t)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro t1 t2 hne
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    dsimp only [F] at ha1 ha2
    rw [Finset.mem_biUnion] at ha1 ha2
    rcases ha1 with ⟨i1, _, ha1⟩
    rcases ha2 with ⟨i2, _, ha2⟩
    have hi1 : a.1 ∈ Vc i1 := ((hM_fac i1 t1).1 a ha1).1
    have hi2 : a.1 ∈ Vc i2 := ((hM_fac i2 t2).1 a ha2).1
    have hi_eq : i1 = i2 := by
      by_contra hne_i
      exact Finset.disjoint_left.mp (hVc_disj i1 i2 hne_i) hi1 hi2
    subst hi_eq
    exact Finset.disjoint_left.mp (hM_disj i1 t1 t2 hne) ha1 ha2
  · ext a
    simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, i, ha⟩
      have haE : a ∈ E i := by
        rw [← hM_union i]
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ha⟩
      exact (Finset.mem_filter.mp haE).1
    · intro haH
      rcases hH1.1 a.1 a.2 haH with ⟨i, hi1, _⟩
      have haE : a ∈ E i := Finset.mem_filter.mpr ⟨haH, hi1⟩
      rw [← hM_union i, Finset.mem_biUnion] at haE
      rcases haE with ⟨t, _, haMit⟩
      exact ⟨t, i, haMit⟩
  · intro t
    refine ⟨?_, ?_⟩
    · intro u v huv
      dsimp only [F] at huv
      rw [Finset.mem_biUnion] at huv
      rcases huv with ⟨i, _, hi⟩
      exact ⟨i, (hM_fac i t).1 (u, v) hi⟩
    · intro v hv_not_V0
      have hv_cluster : ∃ i : Fin L, v ∈ Vc i := by
        rcases hpart v with h0 | hi
        · exact absurd h0 hv_not_V0
        · exact hi
      rcases hv_cluster with ⟨i, hvi⟩
      constructor
      · have hfilt : (F t).filter (fun a => a.1 = v) = (M i t).filter (fun a => a.1 = v) := by
          ext a
          simp only [F, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨j, haj⟩, ha1⟩
            have hj1 : a.1 ∈ Vc j := ((hM_fac j t).1 a haj).1
            rw [ha1] at hj1
            have hji : j = i := by
              by_contra hne
              exact Finset.disjoint_left.mp (hVc_disj j i hne) hj1 hvi
            subst hji
            exact ⟨haj, ha1⟩
          · rintro ⟨hai, ha1⟩
            exact ⟨⟨i, hai⟩, ha1⟩
        unfold dOut
        rw [hfilt]
        exact (hM_fac i t).2.1 v hvi
      · rcases cycSucc_surjective hL i with ⟨j, hj⟩
        have hvj : v ∈ Vc (cycSucc hL j) := hj.symm ▸ hvi
        have hfilt : (F t).filter (fun a => a.2 = v) = (M j t).filter (fun a => a.2 = v) := by
          ext a
          simp only [F, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨k, hak⟩, ha2⟩
            have hk2 : a.2 ∈ Vc (cycSucc hL k) := ((hM_fac k t).1 a hak).2
            rw [ha2] at hk2
            have hsucc_eq : cycSucc hL k = cycSucc hL j := by
              by_contra hne
              exact Finset.disjoint_left.mp (hVc_disj _ _ hne) hk2 hvj
            have hkj : k = j := cycSucc_injective hL hsucc_eq
            subst hkj
            exact ⟨hak, ha2⟩
          · rintro ⟨haj, ha2⟩
            exact ⟨⟨j, haj⟩, ha2⟩
        unfold dIn
        rw [hfilt]
        exact (hM_fac j t).2.2 v hvj

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.Fac
