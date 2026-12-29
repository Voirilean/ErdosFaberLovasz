import Mathlib
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep

/-!
# Sections 5.2--5.3 (Osthus--Staden): packaging `FullPrepCert` from `PrepCore` and `PrepReservoir`

Proves `ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep.AuxStage`: given a slice core
`PrepCore` and a superregular reservoir `PrepReservoir`, derives the Section 5.2
degree bounds `(H1)` and useful-vertex condition `(H0)` and packages them into a
`FullPrepCert`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Aux.Main

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep

private lemma pairArcCard_singleton_left_eq_outTo {V : Type} [Fintype V] [DecidableEq V]
    (H : Finset (V × V)) (x : V) (B : Finset V) :
    pairArcCard H {x} B = outTo H x B := by
  unfold pairArcCard outTo
  congr 1
  ext a
  simp

private lemma pairArcCard_singleton_right_eq_inFrom {V : Type} [Fintype V] [DecidableEq V]
    (H : Finset (V × V)) (A : Finset V) (x : V) :
    pairArcCard H A {x} = inFrom H x A := by
  unfold pairArcCard inFrom
  congr 1
  ext a
  simp [and_comm]

private lemma pairArcCard_singleton_left_le_dOut {V : Type} [Fintype V] [DecidableEq V]
    (H : Finset (V × V)) (x : V) (B : Finset V) :
    pairArcCard H {x} B ≤ dOut H x := by
  unfold pairArcCard dOut
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_singleton] at ha ⊢
  exact ⟨ha.1, ha.2.1⟩

private lemma pairArcCard_singleton_right_le_dIn {V : Type} [Fintype V] [DecidableEq V]
    (H : Finset (V × V)) (A : Finset V) (x : V) :
    pairArcCard H A {x} ≤ dIn H x := by
  unfold pairArcCard dIn
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_singleton] at ha ⊢
  exact ⟨ha.1, ha.2.2⟩

private lemma dOut_le_card {V : Type} [Fintype V] [DecidableEq V]
    (H : Finset (V × V)) (x : V) :
    dOut H x ≤ Fintype.card V := by
  unfold dOut
  have hsub : H.filter (fun a => a.1 = x) ⊆ Finset.univ.image (fun y : V => (x, y)) := by
    intro a ha
    simp only [Finset.mem_filter] at ha
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨a.2, Prod.ext ha.2.symm rfl⟩
  calc (H.filter (fun a => a.1 = x)).card
      ≤ (Finset.univ.image (fun y : V => (x, y))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset V).card := Finset.card_image_le
    _ = Fintype.card V := Finset.card_univ

private lemma dIn_le_card {V : Type} [Fintype V] [DecidableEq V]
    (H : Finset (V × V)) (x : V) :
    dIn H x ≤ Fintype.card V := by
  unfold dIn
  have hsub : H.filter (fun a => a.2 = x) ⊆ Finset.univ.image (fun y : V => (y, x)) := by
    intro a ha
    simp only [Finset.mem_filter] at ha
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨a.1, Prod.ext rfl ha.2.symm⟩
  calc (H.filter (fun a => a.2 = x)).card
      ≤ (Finset.univ.image (fun y : V => (y, x))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset V).card := Finset.card_image_le
    _ = Fintype.card V := Finset.card_univ

theorem aux_stage : AuxStage := by
  intro V _ _ D r η P L_min m_min core ⟨res⟩
  have hm_pos : (0 : ℝ) < (core.m : ℝ) := by
    have hm0 := core.hm0
    exact_mod_cast (by omega : 0 < core.m)
  have hm_half_cast : ((core.m / 2 : ℕ) : ℝ) = (core.m : ℝ) / 2 := by
    obtain ⟨q, hq⟩ := core.hm_even
    rw [hq, Nat.mul_div_cancel_left q (by norm_num : 0 < 2)]
    push_cast
    ring
  refine ⟨{
    rp := core.rp
    hrp := core.hrp
    kap := core.kap
    hkap := core.hkap
    m := core.m
    hm0 := core.hm0
    hm_min := core.hm_min
    hm_even := core.hm_even
    hcount := core.hcount
    hcountle := core.hcountle
    hkap_approx := core.hkap_approx
    slices := core.slices
    hdisjSlices := core.hdisjSlices
    H0p := res.H0p
    H0m := res.H0m
    H1p := res.H1p
    H1m := res.H1m
    H2 := res.H2
    hHsub := res.hHsub
    hHslices := res.hHslices
    hHsep := res.hHsep
    hH1deg := ?_
    hH0use := ?_
    hH2reg := res.hH2reg
  }⟩
  · refine ⟨(res.ρ1 - res.εR) * (core.m : ℝ), (Fintype.card V : ℝ),
      mul_pos (sub_pos.mpr res.hρ1) hm_pos, ?_⟩
    intro i x hx
    have hex : ∃ j : Fin (core.slices i).k, x ∈ (core.slices i).cl j := by
      by_contra h
      push_neg at h
      exact hx (((core.slices i).hcover x).mpr h)
    obtain ⟨j, hxj⟩ := hex
    have hout_lo : (res.ρ1 - res.εR) * (core.m : ℝ) ≤ (dOut res.H1p x : ℝ) := by
      have hsup := (res.hH1psup i j).2.1 x hxj
      rw [(core.slices i).hcard ((core.slices i).σ j)] at hsup
      have hle : (res.ρ1 - res.εR) * (core.m : ℝ) ≤
          (pairArcCard res.H1p {x} ((core.slices i).cl ((core.slices i).σ j)) : ℝ) := by
        linarith [(abs_le.mp hsup).1]
      have hcard : (pairArcCard res.H1p {x} ((core.slices i).cl ((core.slices i).σ j)) : ℝ) ≤
          (dOut res.H1p x : ℝ) := by
        exact_mod_cast pairArcCard_singleton_left_le_dOut res.H1p x _
      linarith
    have hout_hi : (dOut res.H1p x : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast dOut_le_card res.H1p x
    have hin_lo : (res.ρ1 - res.εR) * (core.m : ℝ) ≤ (dIn res.H1m x : ℝ) := by
      let j' : Fin (core.slices i).k := (core.slices i).σ.symm j
      have hxj' : x ∈ (core.slices i).cl ((core.slices i).σ j') := by
        simpa [j'] using hxj
      have hsup := (res.hH1msup i j').2.2 x hxj'
      rw [(core.slices i).hcard j'] at hsup
      have hle : (res.ρ1 - res.εR) * (core.m : ℝ) ≤
          (pairArcCard res.H1m ((core.slices i).cl j') {x} : ℝ) := by
        linarith [(abs_le.mp hsup).1]
      have hcard : (pairArcCard res.H1m ((core.slices i).cl j') {x} : ℝ) ≤
          (dIn res.H1m x : ℝ) := by
        exact_mod_cast pairArcCard_singleton_right_le_dIn res.H1m _ x
      linarith
    have hin_hi : (dIn res.H1m x : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast dIn_le_card res.H1m x
    exact ⟨hout_lo, hout_hi, hin_lo, hin_hi⟩
  · intro i j t t' t''
    refine ⟨(core.slices i).cl2 j t, Finset.Subset.rfl, by omega, ?_⟩
    intro x hx
    constructor
    · have hsup := (res.hH0psup i j t t').2.1 x hx
      rw [(core.slices i).hcl2card ((core.slices i).σ j) t', hm_half_cast] at hsup
      rw [pairArcCard_singleton_left_eq_outTo] at hsup
      have hle : (core.kap : ℝ) ≤
          (outTo res.H0p x ((core.slices i).cl2 ((core.slices i).σ j) t') : ℝ) := by
        linarith [(abs_le.mp hsup).1, res.hkap_le]
      exact_mod_cast hle
    · let j' : Fin (core.slices i).k := (core.slices i).σ.symm j
      have hx' : x ∈ (core.slices i).cl2 ((core.slices i).σ j') t := by
        simpa [j'] using hx
      have hsup := (res.hH0msup i j' t'' t).2.2 x hx'
      rw [(core.slices i).hcl2card j' t'', hm_half_cast] at hsup
      rw [pairArcCard_singleton_right_eq_inFrom] at hsup
      have hle : (core.kap : ℝ) ≤
          (inFrom res.H0m x ((core.slices i).cl2 j' t'') : ℝ) := by
        linarith [(abs_le.mp hsup).1, res.hkap_le]
      exact_mod_cast hle

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Aux.Main
