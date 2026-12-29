import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirCoverAux
import ErdosFaberLovasz.Specs.Thm39DirKoCoverAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.Tillson.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.Thm62.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.Step.Main

open Finset
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirCoverAux
open ErdosFaberLovasz.Specs.Thm39DirKoCoverAux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover

private lemma dirCycle_dOut_eq_one {V : Type} [Fintype V] [DecidableEq V]
    {D C : Finset (V × V)} (hC : IsDirHamiltonCycle D C) (v : V) :
    dOut C v = 1 := by
  obtain ⟨hn, _, f, rfl⟩ := hC
  have hn0 : 0 < Fintype.card V := by omega
  unfold dOut
  have heq : (Finset.univ.image (dirCycleEdge hn0 f)).filter (fun a => a.1 = v) =
      {dirCycleEdge hn0 f (f.symm v)} := by
    ext a
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, h1⟩
      have hi : i = f.symm v := by
        apply f.injective
        simpa [dirCycleEdge] using h1
      subst hi; rfl
    · rintro rfl
      exact ⟨⟨f.symm v, rfl⟩, by simp [dirCycleEdge]⟩
  rw [heq, card_singleton]

private lemma dirCycle_dIn_eq_one {V : Type} [Fintype V] [DecidableEq V]
    {D C : Finset (V × V)} (hC : IsDirHamiltonCycle D C) (v : V) :
    dIn C v = 1 := by
  obtain ⟨hn, _, f, rfl⟩ := hC
  have hn0 : 0 < Fintype.card V := by omega
  let n := Fintype.card V
  let j0 : Fin n := ⟨((f.symm v).1 + n - 1) % n, Nat.mod_lt _ hn0⟩
  have hsucc : ∀ i : Fin n, (⟨(i.1 + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) = f.symm v ↔ i = j0 := by
    intro i
    constructor
    · intro h
      have hval : (i.1 + 1) % n = (f.symm v).1 := congrArg Fin.val h
      apply Fin.ext
      change i.1 = ((f.symm v).1 + n - 1) % n
      have hi := i.2
      have hv := (f.symm v).2
      by_cases hlt : i.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hval
        rw [← hval]
        have : i.1 + 1 + n - 1 = i.1 + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · have hi_eq : i.1 + 1 = n := by omega
        rw [hi_eq, Nat.mod_self] at hval
        rw [← hval]
        have : 0 + n - 1 = i.1 := by omega
        rw [this, Nat.mod_eq_of_lt hi]
    · rintro rfl
      apply Fin.ext
      change (((f.symm v).1 + n - 1) % n + 1) % n = (f.symm v).1
      have hv := (f.symm v).2
      by_cases hv0 : (f.symm v).1 = 0
      · rw [hv0]
        have h1 : (0 + n - 1) % n = n - 1 := by
          rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, show n - 1 + 1 = n by omega, Nat.mod_self]
      · have h1 : ((f.symm v).1 + n - 1) % n = (f.symm v).1 - 1 := by
          have : (f.symm v).1 + n - 1 = ((f.symm v).1 - 1) + n := by omega
          have hlt' : (f.symm v).1 - 1 < n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
        rw [h1, show (f.symm v).1 - 1 + 1 = (f.symm v).1 by omega, Nat.mod_eq_of_lt hv]
  unfold dIn
  have heq : (Finset.univ.image (dirCycleEdge hn0 f)).filter (fun a => a.2 = v) =
      {dirCycleEdge hn0 f j0} := by
    ext a
    simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, h2⟩
      have hi : (⟨(i.1 + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) = f.symm v := by
        apply f.injective
        simpa [dirCycleEdge] using h2
      rw [(hsucc i).mp hi]
    · rintro rfl
      refine ⟨⟨j0, rfl⟩, ?_⟩
      change f ⟨(j0.1 + 1) % n, Nat.mod_lt _ hn0⟩ = v
      rw [(hsucc j0).mpr rfl, Equiv.apply_symm_apply]
  rw [heq, card_singleton]

private lemma inNbrs_card_eq_dIn {V : Type} [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (v : V) :
    (inNbrs D v).card = dIn D v := by
  unfold inNbrs dIn
  let g : V → V × V := fun u => (u, v)
  have hinj : Function.Injective g := fun x y h => (Prod.mk.inj h).1
  have himg : (Finset.univ.filter (fun u => (u, v) ∈ D)).image g =
      D.filter (fun a => a.2 = v) := by
    ext ⟨a, b⟩
    simp only [mem_image, mem_filter, mem_univ, true_and, g, Prod.mk.injEq]
    constructor
    · rintro ⟨u, hu, rfl, rfl⟩; exact ⟨hu, rfl⟩
    · rintro ⟨hab, rfl⟩; exact ⟨a, hab, rfl, rfl⟩
  rw [← himg, card_image_of_injective _ hinj]

private lemma dOut_sdiff_union_ge {V : Type} [Fintype V] [DecidableEq V]
    {t : ℕ} (D : Finset (V × V)) (C : Fin t → Finset (V × V))
    (hC : ∀ i, IsDirHamiltonCycle D (C i)) (v : V) :
    dOut D v ≤ dOut (D \ Finset.univ.biUnion C) v + t := by
  unfold dOut
  have hsub : D.filter (fun a => a.1 = v) ⊆
      (D \ Finset.univ.biUnion C).filter (fun a => a.1 = v) ∪
      Finset.univ.biUnion (fun i => (C i).filter (fun a => a.1 = v)) := by
    intro a ha
    rw [mem_filter] at ha
    rw [mem_union, mem_filter, mem_sdiff]
    by_cases hmem : a ∈ Finset.univ.biUnion C
    · right
      rw [mem_biUnion] at hmem ⊢
      obtain ⟨i, _, hi⟩ := hmem
      exact ⟨i, mem_univ i, mem_filter.mpr ⟨hi, ha.2⟩⟩
    · left
      exact ⟨⟨ha.1, hmem⟩, ha.2⟩
  calc (D.filter (fun a => a.1 = v)).card
      ≤ ((D \ Finset.univ.biUnion C).filter (fun a => a.1 = v) ∪
          Finset.univ.biUnion (fun i => (C i).filter (fun a => a.1 = v))).card := card_le_card hsub
    _ ≤ ((D \ Finset.univ.biUnion C).filter (fun a => a.1 = v)).card +
          (Finset.univ.biUnion (fun i => (C i).filter (fun a => a.1 = v))).card := card_union_le _ _
    _ ≤ ((D \ Finset.univ.biUnion C).filter (fun a => a.1 = v)).card +
          ∑ i : Fin t, ((C i).filter (fun a => a.1 = v)).card := by
        gcongr; exact card_biUnion_le
    _ = ((D \ Finset.univ.biUnion C).filter (fun a => a.1 = v)).card + t := by
        congr 1
        have : ∀ i : Fin t, ((C i).filter (fun a => a.1 = v)).card = 1 :=
          fun i => dirCycle_dOut_eq_one (hC i) v
        simp [this]

private lemma dIn_sdiff_union_ge {V : Type} [Fintype V] [DecidableEq V]
    {t : ℕ} (D : Finset (V × V)) (C : Fin t → Finset (V × V))
    (hC : ∀ i, IsDirHamiltonCycle D (C i)) (v : V) :
    dIn D v ≤ dIn (D \ Finset.univ.biUnion C) v + t := by
  unfold dIn
  have hsub : D.filter (fun a => a.2 = v) ⊆
      (D \ Finset.univ.biUnion C).filter (fun a => a.2 = v) ∪
      Finset.univ.biUnion (fun i => (C i).filter (fun a => a.2 = v)) := by
    intro a ha
    rw [mem_filter] at ha
    rw [mem_union, mem_filter, mem_sdiff]
    by_cases hmem : a ∈ Finset.univ.biUnion C
    · right
      rw [mem_biUnion] at hmem ⊢
      obtain ⟨i, _, hi⟩ := hmem
      exact ⟨i, mem_univ i, mem_filter.mpr ⟨hi, ha.2⟩⟩
    · left
      exact ⟨⟨ha.1, hmem⟩, ha.2⟩
  calc (D.filter (fun a => a.2 = v)).card
      ≤ ((D \ Finset.univ.biUnion C).filter (fun a => a.2 = v) ∪
          Finset.univ.biUnion (fun i => (C i).filter (fun a => a.2 = v))).card := card_le_card hsub
    _ ≤ ((D \ Finset.univ.biUnion C).filter (fun a => a.2 = v)).card +
          (Finset.univ.biUnion (fun i => (C i).filter (fun a => a.2 = v))).card := card_union_le _ _
    _ ≤ ((D \ Finset.univ.biUnion C).filter (fun a => a.2 = v)).card +
          ∑ i : Fin t, ((C i).filter (fun a => a.2 = v)).card := by
        gcongr; exact card_biUnion_le
    _ = ((D \ Finset.univ.biUnion C).filter (fun a => a.2 = v)).card + t := by
        congr 1
        have : ∀ i : Fin t, ((C i).filter (fun a => a.2 = v)).card = 1 :=
          fun i => dirCycle_dIn_eq_one (hC i) v
        simp [this]

private lemma inNbrs_inter_sdiff_ge {V : Type} [Fintype V] [DecidableEq V]
    {t : ℕ} (D : Finset (V × V)) (C : Fin t → Finset (V × V))
    (hC : ∀ i, IsDirHamiltonCycle D (C i)) (x : V) (S : Finset V) :
    (inNbrs D x ∩ S).card ≤ (inNbrs (D \ Finset.univ.biUnion C) x ∩ S).card + t := by
  have hsub : inNbrs D x ∩ S ⊆
      (inNbrs (D \ Finset.univ.biUnion C) x ∩ S) ∪
      Finset.univ.biUnion (fun i => inNbrs (C i) x) := by
    intro u hu
    rw [mem_inter, inNbrs, mem_filter] at hu
    rw [mem_union, mem_inter, inNbrs, mem_filter, mem_sdiff]
    by_cases hmem : (u, x) ∈ Finset.univ.biUnion C
    · right
      rw [mem_biUnion] at hmem ⊢
      obtain ⟨i, _, hi⟩ := hmem
      exact ⟨i, mem_univ i, by simp [inNbrs, hi]⟩
    · left
      exact ⟨⟨mem_univ u, hu.1.2, hmem⟩, hu.2⟩
  calc (inNbrs D x ∩ S).card
      ≤ ((inNbrs (D \ Finset.univ.biUnion C) x ∩ S) ∪
          Finset.univ.biUnion (fun i => inNbrs (C i) x)).card := card_le_card hsub
    _ ≤ (inNbrs (D \ Finset.univ.biUnion C) x ∩ S).card +
          (Finset.univ.biUnion (fun i => inNbrs (C i) x)).card := card_union_le _ _
    _ ≤ (inNbrs (D \ Finset.univ.biUnion C) x ∩ S).card +
          ∑ i : Fin t, (inNbrs (C i) x).card := by
        gcongr; exact card_biUnion_le
    _ = (inNbrs (D \ Finset.univ.biUnion C) x ∩ S).card + t := by
        congr 1
        have : ∀ i : Fin t, (inNbrs (C i) x).card = 1 :=
          fun i => (inNbrs_card_eq_dIn (C i) x).trans (dirCycle_dIn_eq_one (hC i) x)
        simp [this]

private lemma exists_superset_card_eight {V : Type} [Fintype V] [DecidableEq V]
    (V0 : Finset V) (hV0 : V0.card < 8) (hn : 8 ≤ Fintype.card V) :
    ∃ V0' : Finset V, V0 ⊆ V0' ∧ V0'.card = 8 := by
  have hrem : 8 - V0.card ≤ (Finset.univ \ V0).card := by
    rw [card_sdiff (subset_univ V0), card_univ]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hrem
  refine ⟨V0 ∪ T, subset_union_left, ?_⟩
  have hdisj : Disjoint V0 T := by
    rw [Finset.disjoint_right]
    intro x hx
    exact (mem_sdiff.mp (hTsub hx)).2
  rw [card_union_of_disjoint hdisj, hTcard]
  omega

private theorem cover_edges_from_children
    (hTillson : TillsonDecompStatement)
    (hHC : RobustOutExpanderHamiltonCycleStatement)
    (hStep : PathCoverStepStatement) :
    CoverEdgesStatement := by
  intro α ε ν τ hα0 hα1 hε0 hε1 hν0 hντ hτ1 hεα hεν hτα
  obtain ⟨n0_step, hn0_step, hstep_main⟩ :=
    hStep hHC α ε ν τ hα0 hα1 hε0 hε1 hν0 hντ hτ1 hεα hεν hτα
  refine ⟨max n0_step (max 8 (Nat.ceil (8 / ε))), by omega, ?_⟩
  intro n hn V _ _ hVcard D hloop hExp hdeg V0 hV0_le
  have h8_le_en : (8 : ℝ) ≤ ε * (n : ℝ) := by
    have hceil : (Nat.ceil (8 / ε) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (le_trans (le_max_right 8 _) (le_max_right n0_step _)) hn)
    have h8div : 8 / ε ≤ (n : ℝ) := le_trans (Nat.le_ceil _) hceil
    linarith [(div_le_iff₀ hε0).mp h8div]
  have h8_le_V : 8 ≤ Fintype.card V := by
    rw [hVcard]
    exact le_trans (le_trans (le_max_left 8 _) (le_max_right n0_step _)) hn
  obtain ⟨V0', hV0_sub, h8_le_m, hm_le_en⟩ :
      ∃ V0' : Finset V, V0 ⊆ V0' ∧ 8 ≤ V0'.card ∧ (V0'.card : ℝ) ≤ ε * (n : ℝ) := by
    by_cases hlt : V0.card < 8
    · obtain ⟨V0', hsub, hcard⟩ := exists_superset_card_eight V0 hlt h8_le_V
      exact ⟨V0', hsub, by omega, by rw [hcard]; exact h8_le_en⟩
    · exact ⟨V0, Subset.rfl, by omega, hV0_le⟩
  let m : ℕ := V0'.card
  have hm8 : 8 ≤ m := h8_le_m
  have hm_en : (m : ℝ) ≤ ε * (n : ℝ) := hm_le_en
  let e : Fin m ≃ V0' := (Fintype.equivFinOfCardEq (Fintype.card_coe V0')).symm
  obtain ⟨p, hp_cov⟩ := hTillson m hm8
  have hbuild : ∀ (t : ℕ) (ht : t ≤ m),
      ∃ C : Fin t → Finset (V × V),
        (∀ i : Fin t, IsDirHamiltonCycle D (C i)) ∧
        (∀ i j : Fin t, i ≠ j → Disjoint (C i) (C j)) ∧
        (∀ i : Fin t, ∀ k : ℕ, ∀ hk : k + 1 < m,
          ((e (p ⟨i.1, by omega⟩ ⟨k, by omega⟩) : V),
           (e (p ⟨i.1, by omega⟩ ⟨k + 1, hk⟩) : V)) ∈ D →
          ∃ j : Fin t,
            ((e (p ⟨i.1, by omega⟩ ⟨k, by omega⟩) : V),
             (e (p ⟨i.1, by omega⟩ ⟨k + 1, hk⟩) : V)) ∈ C j) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ t ih =>
      intro ht_le
      obtain ⟨Cprev, hCprev, hDisjPrev, hCovPrev⟩ := ih (by omega)
      let Uprev : Finset (V × V) := Finset.univ.biUnion Cprev
      let Drem : Finset (V × V) := D \ Uprev
      have ht_en : (t : ℝ) ≤ ε * (n : ℝ) := by
        have : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show t ≤ m by omega)
        linarith
      have hDrem_loop : IsLooplessDigraph Drem :=
        fun a ha => hloop a (mem_sdiff.mp ha).1
      have hDrem_deg : ∀ v : V,
          (α - ε) * (n : ℝ) ≤ (dOut Drem v : ℝ) ∧ (α - ε) * (n : ℝ) ≤ (dIn Drem v : ℝ) := by
        intro v
        have h1 := dOut_sdiff_union_ge D Cprev hCprev v
        have h2 := dIn_sdiff_union_ge D Cprev hCprev v
        have h1r : (dOut D v : ℝ) ≤ (dOut Drem v : ℝ) + (t : ℝ) := by exact_mod_cast h1
        have h2r : (dIn D v : ℝ) ≤ (dIn Drem v : ℝ) + (t : ℝ) := by exact_mod_cast h2
        constructor <;> linarith [(hdeg v).1, (hdeg v).2]
      have hDrem_exp : IsRobustOutExpander (ν - ε) τ Drem := by
        refine ⟨by linarith, hτ1, ?_⟩
        intro S hS1 hS2
        have hExpS := hExp.2.2 S hS1 hS2
        have hsub : robustOutNbrs ν D S ⊆ robustOutNbrs (ν - ε) Drem S := by
          intro x hx
          simp only [robustOutNbrs, mem_filter, mem_univ, true_and] at hx ⊢
          have hcard := inNbrs_inter_sdiff_ge D Cprev hCprev x S
          have hcard_r : ((inNbrs D x ∩ S).card : ℝ) ≤
              ((inNbrs Drem x ∩ S).card : ℝ) + (t : ℝ) := by exact_mod_cast hcard
          rw [hVcard] at hx ⊢
          linarith
        have hle : ((robustOutNbrs ν D S).card : ℝ) ≤
            ((robustOutNbrs (ν - ε) Drem S).card : ℝ) := by exact_mod_cast card_le_card hsub
        rw [hVcard] at hExpS ⊢
        linarith
      let f0 : Fin m ↪ V :=
        ⟨fun k => (e (p ⟨t, by omega⟩ k) : V),
         fun x y h => (p ⟨t, by omega⟩).injective (e.injective (Subtype.ext h))⟩
      obtain ⟨Cnew, hCnew_rem, hCnew_cov⟩ :=
        hstep_main n (le_trans (le_max_left _ _) hn) hVcard Drem hDrem_loop hDrem_exp hDrem_deg
          m (by omega) hm_en f0
      have hCnew_D : IsDirHamiltonCycle D Cnew := by
        obtain ⟨hn3, hsub, f, hf⟩ := hCnew_rem
        exact ⟨hn3, Subset.trans hsub sdiff_subset, f, hf⟩
      have hCnew_disj : ∀ j : Fin t, Disjoint Cnew (Cprev j) := by
        intro j
        obtain ⟨_, hsub, _, _⟩ := hCnew_rem
        rw [Finset.disjoint_left]
        intro a ha hj
        exact (mem_sdiff.mp (hsub ha)).2 (mem_biUnion.mpr ⟨j, mem_univ j, hj⟩)
      let Cnext : Fin (t + 1) → Finset (V × V) := Fin.snoc Cprev Cnew
      refine ⟨Cnext, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa [Cnext] using hCnew_D
        · intro j; simpa [Cnext] using hCprev j
      · intro i j
        refine Fin.lastCases ?_ ?_ i
        · refine Fin.lastCases ?_ ?_ j
          · intro hij; exact (hij rfl).elim
          · intro j' _; simpa [Cnext] using hCnew_disj j'
        · intro i'
          refine Fin.lastCases ?_ ?_ j
          · intro _; simpa [Cnext] using (hCnew_disj i').symm
          · intro j' hij
            have hne : i' ≠ j' := fun h => hij (by subst h; rfl)
            simpa [Cnext] using hDisjPrev i' j' hne
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · intro k hk haD
          by_cases hmem : (f0 ⟨k, by omega⟩, f0 ⟨k + 1, hk⟩) ∈ Uprev
          · rw [mem_biUnion] at hmem
            obtain ⟨j, _, hj⟩ := hmem
            exact ⟨j.castSucc, by simpa [Cnext, f0] using hj⟩
          · have haRem : (f0 ⟨k, by omega⟩, f0 ⟨k + 1, hk⟩) ∈ Drem :=
              mem_sdiff.mpr ⟨haD, hmem⟩
            exact ⟨Fin.last t, by simpa [Cnext, f0] using hCnew_cov k hk haRem⟩
        · intro i' k hk haD
          obtain ⟨j, hj⟩ := hCovPrev i' k hk haD
          exact ⟨j.castSucc, by simpa [Cnext] using hj⟩
  obtain ⟨C, hC, hDisj, hCov⟩ := hbuild m le_rfl
  refine ⟨m, hm_en, C, hC, hDisj, ?_⟩
  intro u v hu hv huvD
  have hu' : u ∈ V0' := hV0_sub hu
  have hv' : v ∈ V0' := hV0_sub hv
  have huv_ne : u ≠ v := hloop (u, v) huvD
  let x : Fin m := e.symm ⟨u, hu'⟩
  let y : Fin m := e.symm ⟨v, hv'⟩
  have hxy : x ≠ y := by
    intro h
    have := congrArg (fun z => (e z : V)) h
    simp [x, y] at this
    exact huv_ne this
  obtain ⟨i, k, hk, hpx, hpy⟩ := hp_cov x y hxy
  have hex : (e (p i ⟨k, by omega⟩) : V) = u := by
    rw [hpx]; simp [x]
  have hey : (e (p i ⟨k + 1, hk⟩) : V) = v := by
    rw [hpy]; simp [y]
  have hD' : ((e (p ⟨i.1, i.2⟩ ⟨k, by omega⟩) : V),
      (e (p ⟨i.1, i.2⟩ ⟨k + 1, hk⟩) : V)) ∈ D := by
    simpa [hex, hey] using huvD
  obtain ⟨j, hj⟩ := hCov i k hk hD'
  exact ⟨j, by simpa [hex, hey] using hj⟩

theorem cover_edges : CoverEdgesStatement :=
  cover_edges_from_children
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.Tillson.tillson_decomp
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.Thm62.robust_outexpander_hamilton_cycle
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.Step.path_cover_step

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover
