import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham.CycleGlue

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux

section SingleLayerHelpers

variable {V : Type} [Fintype V] [DecidableEq V]

-- Extend a partial injection φ : S → B (with S ⊆ A and |A| = |B|) to a bijection A ≃ B.
lemma exists_equiv_extending_inj {A B S : Finset V} (hcard : A.card = B.card)
    (hS : S ⊆ A) (φ : V → V) (hφ_mem : ∀ a ∈ S, φ a ∈ B)
    (hφ_inj : Set.InjOn φ (S : Set V)) :
    ∃ g : {a // a ∈ A} ≃ {b // b ∈ B}, ∀ a : {a // a ∈ A}, a.1 ∈ S → (g a).1 = φ a.1 := by
  set T : Finset V := S.image φ
  have hT_sub : T ⊆ B := fun y hy => by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact hφ_mem x hx
  have hT_card : T.card = S.card := Finset.card_image_of_injOn hφ_inj
  have hrem_card : (A \ S).card = (B \ T).card := by
    rw [Finset.card_sdiff hS, Finset.card_sdiff hT_sub, hcard, hT_card]
  have hft_rem : Fintype.card {a // a ∈ A \ S} = Fintype.card {b // b ∈ B \ T} := by
    simpa only [Fintype.card_coe] using hrem_card
  let e_rest : {a // a ∈ A \ S} ≃ {b // b ∈ B \ T} := Fintype.equivOfCardEq hft_rem
  let toFun : {a // a ∈ A} → {b // b ∈ B} := fun a =>
    if h : a.1 ∈ S then ⟨φ a.1, hφ_mem a.1 h⟩
    else ⟨(e_rest ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, h⟩⟩).1,
          (Finset.mem_sdiff.mp (e_rest ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, h⟩⟩).2).1⟩
  have hinj : Function.Injective toFun := by
    intro a1 a2 heq
    by_cases h1 : a1.1 ∈ S <;> by_cases h2 : a2.1 ∈ S
    · simp only [toFun, dif_pos h1, dif_pos h2, Subtype.mk.injEq] at heq
      exact Subtype.ext (hφ_inj h1 h2 heq)
    · exfalso
      simp only [toFun, dif_pos h1, dif_neg h2, Subtype.mk.injEq] at heq
      have hmemT : φ a1.1 ∈ T := Finset.mem_image_of_mem φ h1
      have hnotT := (Finset.mem_sdiff.mp (e_rest ⟨a2.1, Finset.mem_sdiff.mpr ⟨a2.2, h2⟩⟩).2).2
      exact hnotT (heq ▸ hmemT)
    · exfalso
      simp only [toFun, dif_neg h1, dif_pos h2, Subtype.mk.injEq] at heq
      have hmemT : φ a2.1 ∈ T := Finset.mem_image_of_mem φ h2
      have hnotT := (Finset.mem_sdiff.mp (e_rest ⟨a1.1, Finset.mem_sdiff.mpr ⟨a1.2, h1⟩⟩).2).2
      exact hnotT (heq.symm ▸ hmemT)
    · simp only [toFun, dif_neg h1, dif_neg h2, Subtype.mk.injEq] at heq
      have hsub := e_rest.injective (Subtype.ext heq)
      exact Subtype.ext (congrArg (Subtype.val : {a // a ∈ A \ S} → V) hsub)
  have hbij : Function.Bijective toFun :=
    (Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, by simpa only [Fintype.card_coe]⟩
  refine ⟨Equiv.ofBijective toFun hbij, fun a ha => ?_⟩
  simp [toFun, dif_pos ha]

lemma clusterOut_eq_sum_dOut {L : ℕ} (Vc : Fin L → Finset V) (P : Finset (V × V)) (c : Fin L) :
    clusterOut Vc P c = ∑ v ∈ Vc c, dOut P v := by
  unfold clusterOut dOut
  have heq : P.filter (fun a => a.1 ∈ Vc c) = (Vc c).biUnion (fun v => P.filter (fun a => a.1 = v)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hp, h1⟩ => ⟨p.1, h1, hp, rfl⟩, fun ⟨_, ha, hp, h1⟩ => ⟨hp, h1 ▸ ha⟩⟩
  rw [heq, Finset.card_biUnion]
  intro x _ y _ hxy
  rw [Finset.disjoint_left]
  intro p hpx hpy
  exact hxy ((Finset.mem_filter.mp hpx).2.symm.trans (Finset.mem_filter.mp hpy).2)

lemma clusterIn_eq_sum_dIn {L : ℕ} (Vc : Fin L → Finset V) (P : Finset (V × V)) (c : Fin L) :
    clusterIn Vc P c = ∑ v ∈ Vc c, dIn P v := by
  unfold clusterIn dIn
  have heq : P.filter (fun a => a.2 ∈ Vc c) = (Vc c).biUnion (fun v => P.filter (fun a => a.2 = v)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hp, h2⟩ => ⟨p.2, h2, hp, rfl⟩, fun ⟨_, ha, hp, h2⟩ => ⟨hp, h2 ▸ ha⟩⟩
  rw [heq, Finset.card_biUnion]
  intro x _ y _ hxy
  rw [Finset.disjoint_left]
  intro p hpx hpy
  exact hxy ((Finset.mem_filter.mp hpx).2.symm.trans (Finset.mem_filter.mp hpy).2)

lemma card_zero_deg_eq {L m : ℕ} (hL : 0 < L) {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_card : ∀ i, (Vc i).card = m) (hV0_disj : ∀ i, Disjoint V0 (Vc i))
    {P : Finset (V × V)} (hP_deg : ∀ v ∉ V0, dOut P v ≤ 1 ∧ dIn P v ≤ 1)
    (hP_bal : ∀ c : Fin L, clusterOut Vc P c = clusterIn Vc P (cycSucc hL c)) (i : Fin L) :
    ((Vc i).filter (fun v => dOut P v = 0)).card =
      ((Vc (cycSucc hL i)).filter (fun v => dIn P v = 0)).card := by
  have h1 : clusterOut Vc P i + ((Vc i).filter (fun v => dOut P v = 0)).card = m := by
    rw [clusterOut_eq_sum_dOut, ← hVc_card i]
    have hsplit : ∑ v ∈ Vc i, (dOut P v + if dOut P v = 0 then 1 else 0) = (Vc i).card := by
      calc ∑ v ∈ Vc i, (dOut P v + if dOut P v = 0 then 1 else 0)
          = ∑ _v ∈ Vc i, 1 := Finset.sum_congr rfl (fun v hv => by
              have hle := (hP_deg v (Finset.disjoint_right.mp (hV0_disj i) hv)).1
              split_ifs <;> omega)
        _ = (Vc i).card := by simp
    rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsplit
    exact hsplit
  have h2 : clusterIn Vc P (cycSucc hL i) +
      ((Vc (cycSucc hL i)).filter (fun v => dIn P v = 0)).card = m := by
    rw [clusterIn_eq_sum_dIn, ← hVc_card (cycSucc hL i)]
    have hsplit : ∑ v ∈ Vc (cycSucc hL i), (dIn P v + if dIn P v = 0 then 1 else 0) =
        (Vc (cycSucc hL i)).card := by
      calc ∑ v ∈ Vc (cycSucc hL i), (dIn P v + if dIn P v = 0 then 1 else 0)
          = ∑ _v ∈ Vc (cycSucc hL i), 1 := Finset.sum_congr rfl (fun v hv => by
              have hle := (hP_deg v (Finset.disjoint_right.mp (hV0_disj (cycSucc hL i)) hv)).2
              split_ifs <;> omega)
        _ = (Vc (cycSucc hL i)).card := by simp
    rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsplit
    exact hsplit
  have hbal := hP_bal i
  omega

lemma dirHamiltonCycle_deg_one {C : Finset (V × V)} (hHam : IsDirHamiltonCycle C C) (v : V) :
    dOut C v = 1 ∧ dIn C v = 1 := by
  obtain ⟨hn3, _, f, hf⟩ := hHam
  have hNpos : 0 < Fintype.card V := by omega
  have hOut1 : dOut C v = 1 := by
    unfold dOut; rw [Finset.card_eq_one]
    refine ⟨dirCycleEdge hNpos f (f.symm v), ?_⟩
    ext p; simp only [Finset.mem_filter, Finset.mem_singleton, hf, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, hfst⟩
      have hi : i = f.symm v := by apply f.injective; simpa [dirCycleEdge] using hfst
      subst hi; rfl
    · rintro rfl; exact ⟨⟨f.symm v, rfl⟩, by simp [dirCycleEdge]⟩
  have hIn1 : dIn C v = 1 := by
    unfold dIn; rw [Finset.card_eq_one]
    let i0 : Fin (Fintype.card V) := ⟨((f.symm v).1 + Fintype.card V - 1) % Fintype.card V, Nat.mod_lt _ hNpos⟩
    have hnext : (⟨(i0.1 + 1) % Fintype.card V, Nat.mod_lt _ hNpos⟩ : Fin (Fintype.card V)) = f.symm v := by
      ext; dsimp [i0]; have hx := (f.symm v).2
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : (f.symm v).1 + Fintype.card V - 1 + 1 = (f.symm v).1 + Fintype.card V := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    refine ⟨dirCycleEdge hNpos f i0, ?_⟩
    ext p; simp only [Finset.mem_filter, Finset.mem_singleton, hf, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, hsnd⟩
      have hstep : (⟨(i.1 + 1) % Fintype.card V, Nat.mod_lt _ hNpos⟩ : Fin (Fintype.card V)) = f.symm v := by
        apply f.injective; simpa [dirCycleEdge] using hsnd
      have hi : i = i0 := by
        ext; have hi2 := i.2; have hv2 := (f.symm v).2
        have hm : (i.1 + 1) % Fintype.card V = (f.symm v).1 := congrArg Fin.val hstep
        dsimp [i0]
        by_cases hlast : i.1 + 1 = Fintype.card V
        · rw [hlast, Nat.mod_self] at hm; rw [← hm, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hm
          have hsum : i.1 + 1 + Fintype.card V - 1 = i.1 + Fintype.card V := by omega
          rw [← hm, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi2]
      subst hi; rfl
    · rintro rfl; exact ⟨⟨i0, rfl⟩, by simp [dirCycleEdge, hnext]⟩
  exact ⟨hOut1, hIn1⟩

end SingleLayerHelpers

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham
