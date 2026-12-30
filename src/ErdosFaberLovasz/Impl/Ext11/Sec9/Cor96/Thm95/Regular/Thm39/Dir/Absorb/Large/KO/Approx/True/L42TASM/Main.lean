import Mathlib
import ErdosFaberLovasz.Specs.L42TCutAux
import ErdosFaberLovasz.Specs.Thm39DirKoTrueAux

/-!
# Lemma 4.2 (true form) assembly from the cut condition (max-flow/min-cut)

Proves `ErdosFaberLovasz.Specs.L42TCutAux.Lemma42CutStatement →
ErdosFaberLovasz.Specs.Thm39DirKoTrueAux.Lemma42TrueStatement` via the
bipartite supply–demand theorem (max-flow/min-cut via BFS alternating paths on
a maximum-weight feasible sub-multidigraph).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.L42TASM

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.L42TCutAux
open ErdosFaberLovasz.Specs.Thm39DirKoTrueAux

section SupplyDemand

variable {V : Type} [Fintype V] [DecidableEq V]

private def totalWeight (Q : MultiDigraph V) : ℕ := ∑ x : V, mdOut Q x

omit [DecidableEq V] in
private lemma sum_mdIn_eq_totalWeight (Q : MultiDigraph V) :
    ∑ y : V, mdIn Q y = totalWeight Q := by
  simp only [mdIn, mdOut, totalWeight]
  exact Finset.sum_comm

private def IsFeasible (Q : MultiDigraph V) (f g : V → ℕ) (Q' : MultiDigraph V) : Prop :=
  IsSubMulti Q' Q ∧ (∀ x : V, mdOut Q' x ≤ f x) ∧ (∀ y : V, mdIn Q' y ≤ g y)

omit [DecidableEq V] in
private lemma isFeasible_zero (Q : MultiDigraph V) (f g : V → ℕ) :
    IsFeasible Q f g (fun _ _ => 0) := by
  refine ⟨fun _ _ => Nat.zero_le _, ?_, ?_⟩
  · intro x; simp [mdOut]
  · intro y; simp [mdIn]

omit [DecidableEq V] in
private lemma totalWeight_le_sum (Q : MultiDigraph V) (f g : V → ℕ) (Q' : MultiDigraph V)
    (hQ' : IsFeasible Q f g Q') :
    totalWeight Q' ≤ ∑ x : V, f x :=
  Finset.sum_le_sum (fun x _ => hQ'.2.1 x)

/-- BFS alternating-path layers from unsaturated out-degree vertices. -/
private noncomputable def bfsLayers (Q Q' : MultiDigraph V) (f : V → ℕ) :
    ℕ → Finset V × Finset V
  | 0 =>
    let A0 := Finset.univ.filter (fun a => mdOut Q' a < f a)
    let B0 := Finset.univ.filter (fun b => ∃ a ∈ A0, Q' a b < Q a b)
    (A0, B0)
  | k + 1 =>
    let prev := bfsLayers Q Q' f k
    let Ak := prev.1 ∪ Finset.univ.filter (fun a => ∃ b ∈ prev.2, 0 < Q' a b)
    let Bk := prev.2 ∪ Finset.univ.filter (fun b => ∃ a ∈ Ak, Q' a b < Q a b)
    (Ak, Bk)

private noncomputable def layerA (Q Q' : MultiDigraph V) (f : V → ℕ) (k : ℕ) : Finset V :=
  (bfsLayers Q Q' f k).1

private noncomputable def layerB (Q Q' : MultiDigraph V) (f : V → ℕ) (k : ℕ) : Finset V :=
  (bfsLayers Q Q' f k).2

private lemma layerA_mono (Q Q' : MultiDigraph V) (f : V → ℕ) :
    Monotone (layerA Q Q' f) := by
  refine monotone_nat_of_le_succ fun k => ?_
  simp only [layerA, bfsLayers]
  exact Finset.subset_union_left

private lemma mem_layerB_of_forward {Q Q' : MultiDigraph V} {f : V → ℕ} {k : ℕ} {a b : V}
    (ha : a ∈ layerA Q Q' f k) (hlt : Q' a b < Q a b) :
    b ∈ layerB Q Q' f k := by
  cases k with
  | zero =>
    simp only [layerA, bfsLayers, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [layerB, bfsLayers, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a, ha, hlt⟩
  | succ k =>
    simp only [layerA, bfsLayers, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at ha
    simp only [layerB, bfsLayers, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    right
    exact ⟨a, ha, hlt⟩

private lemma mem_layerA_succ_of_backward {Q Q' : MultiDigraph V} {f : V → ℕ} {k : ℕ} {a b : V}
    (hb : b ∈ layerB Q Q' f k) (hpos : 0 < Q' a b) :
    a ∈ layerA Q Q' f (k + 1) := by
  simp only [layerA, bfsLayers, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  right
  exact ⟨b, hb, hpos⟩

private lemma exists_fixed_layerA (Q Q' : MultiDigraph V) (f : V → ℕ) :
    ∃ N : ℕ, layerA Q Q' f (N + 1) = layerA Q Q' f N := by
  by_contra h
  push_neg at h
  have hlt : ∀ k : ℕ, (layerA Q Q' f k).card < (layerA Q Q' f (k + 1)).card := fun k =>
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨layerA_mono Q Q' f (Nat.le_succ k), (h k).symm⟩)
  have hge : ∀ k : ℕ, k ≤ (layerA Q Q' f k).card := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hlt k))
  have hle : (layerA Q Q' f (Fintype.card V + 1)).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  have := hge (Fintype.card V + 1)
  omega

/-- Extract a simple alternating path from `layerA 0` to any `b ∈ layerB k` of minimal depth `k`. -/
private lemma exists_alt_path {Q Q' : MultiDigraph V} {f : V → ℕ} :
    ∀ (k : ℕ) (b : V),
      b ∈ layerB Q Q' f k →
      (∀ j < k, b ∉ layerB Q Q' f j) →
      ∃ (aSeq bSeq : Fin (k + 1) → V),
        aSeq 0 ∈ layerA Q Q' f 0 ∧
        bSeq (Fin.last k) = b ∧
        (∀ j : Fin (k + 1), Q' (aSeq j) (bSeq j) < Q (aSeq j) (bSeq j)) ∧
        (∀ j : Fin k, 0 < Q' (aSeq j.succ) (bSeq j.castSucc)) ∧
        (∀ j : Fin (k + 1), aSeq j ∈ layerA Q Q' f j.1 ∧
          ∀ i < j.1, aSeq j ∉ layerA Q Q' f i) ∧
        (∀ j : Fin (k + 1), bSeq j ∈ layerB Q Q' f j.1 ∧
          ∀ i < j.1, bSeq j ∉ layerB Q Q' f i) := by
  intro k
  induction k with
  | zero =>
    intro b hb _
    simp only [layerB, bfsLayers, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rcases hb with ⟨a, ha, hlt⟩
    have haA : a ∈ layerA Q Q' f 0 := by
      simp only [layerA, bfsLayers, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ha
    refine ⟨fun _ => a, fun _ => b, haA, rfl, fun _ => hlt, fun j => Fin.elim0 j, ?_, ?_⟩
    · intro j
      refine ⟨?_, fun i hi => by omega⟩
      have hj : j.1 = 0 := by omega
      rw [hj]; exact haA
    · intro j
      refine ⟨?_, fun i hi => by omega⟩
      have hj : j.1 = 0 := by omega
      rw [hj]
      simp only [layerB, bfsLayers, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, ha, hlt⟩
  | succ k ih =>
    intro b hb hmin
    have hb_not_k : b ∉ layerB Q Q' f k := hmin k (Nat.lt_succ_self k)
    have hb_unfold : b ∈ layerB Q Q' f k ∨
        ∃ a ∈ layerA Q Q' f (k + 1), Q' a b < Q a b := by
      simp only [layerB, layerA, bfsLayers, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hb ⊢
      exact hb
    rcases hb_unfold with hbk | ⟨a, ha, hlt⟩
    · exact (hb_not_k hbk).elim
    have ha_not : ∀ i < k + 1, a ∉ layerA Q Q' f i := by
      intro i hi hai
      exact hmin i hi (mem_layerB_of_forward hai hlt)
    have ha_not_k : a ∉ layerA Q Q' f k := ha_not k (Nat.lt_succ_self k)
    have ha_unfold : a ∈ layerA Q Q' f k ∨
        ∃ b' ∈ layerB Q Q' f k, 0 < Q' a b' := by
      simpa only [layerA, bfsLayers, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] using ha
    rcases ha_unfold with hak | ⟨b', hb', hpos⟩
    · exact (ha_not_k hak).elim
    have hb'_not : ∀ i < k, b' ∉ layerB Q Q' f i := by
      intro i hi hb'i
      have : a ∈ layerA Q Q' f (i + 1) := mem_layerA_succ_of_backward hb'i hpos
      exact ha_not (i + 1) (Nat.succ_lt_succ hi) this
    rcases ih b' hb' hb'_not with ⟨aPrev, bPrev, ha0, hblast, hfwd, hbwd, haLay, hbLay⟩
    let aSeq : Fin (k + 2) → V := Fin.snoc aPrev a
    let bSeq : Fin (k + 2) → V := Fin.snoc bPrev b
    refine ⟨aSeq, bSeq, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [aSeq, Fin.snoc] using ha0
    · simp [bSeq, Fin.snoc_last]
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [aSeq, bSeq, Fin.snoc_last] using hlt
      · simpa [aSeq, bSeq, Fin.snoc_castSucc] using hfwd i
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · change 0 < Q' (aSeq (Fin.last (k + 1))) (bSeq (Fin.last k).castSucc)
        simp only [aSeq, bSeq, Fin.snoc_last, Fin.snoc_castSucc, hblast]
        exact hpos
      · change 0 < Q' (aSeq i.succ.castSucc) (bSeq i.castSucc.castSucc)
        simp only [aSeq, bSeq, Fin.snoc_castSucc]
        exact hbwd i
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [aSeq, Fin.snoc_last] using ⟨ha, ha_not⟩
      · simpa [aSeq, Fin.snoc_castSucc] using haLay i
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [bSeq, Fin.snoc_last] using ⟨hb, hmin⟩
      · simpa [bSeq, Fin.snoc_castSucc] using hbLay i

/-- Augment `Q'` along a vertex-disjoint alternating path `(aSeq, bSeq)`. -/
private noncomputable def augMulti (Q' : MultiDigraph V) {k : ℕ}
    (aSeq bSeq : Fin (k + 1) → V) : MultiDigraph V := by
  classical
  exact fun x y =>
    if ∃ j : Fin (k + 1), x = aSeq j ∧ y = bSeq j then Q' x y + 1
    else if ∃ j : Fin k, x = aSeq j.succ ∧ y = bSeq j.castSucc then Q' x y - 1
    else Q' x y

private lemma no_unsat_in_layerB {Q Q' : MultiDigraph V} {f g : V → ℕ}
    (hQ' : IsFeasible Q f g Q')
    (hmax : ∀ Q'' : MultiDigraph V, IsFeasible Q f g Q'' → totalWeight Q'' ≤ totalWeight Q') :
    ∀ k : ℕ, ∀ b ∈ layerB Q Q' f k, mdIn Q' b = g b := by
  classical
  by_contra h
  push_neg at h
  have hex : ∃ k : ℕ, ∃ b ∈ layerB Q Q' f k, mdIn Q' b < g b := by
    rcases h with ⟨k, b, hb, hne⟩
    exact ⟨k, b, hb, lt_of_le_of_ne (hQ'.2.2 b) hne⟩
  let k := Nat.find hex
  have hk_spec : ∃ b ∈ layerB Q Q' f k, mdIn Q' b < g b := Nat.find_spec hex
  rcases hk_spec with ⟨b, hb, hlt_g⟩
  have hmin : ∀ j < k, b ∉ layerB Q Q' f j := by
    intro j hj hbj
    exact Nat.find_min hex hj ⟨b, hbj, hlt_g⟩
  rcases exists_alt_path k b hb hmin with ⟨aSeq, bSeq, ha0, hblast, hfwd, hbwd, haLay, hbLay⟩
  have ha_inj : Function.Injective aSeq := by
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact ((haLay j).2 i.1 hlt (hij ▸ (haLay i).1)).elim
    · exact Fin.ext heq
    · exact ((haLay i).2 j.1 hgt (hij.symm ▸ (haLay j).1)).elim
  have hb_inj : Function.Injective bSeq := by
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact ((hbLay j).2 i.1 hlt (hij ▸ (hbLay i).1)).elim
    · exact Fin.ext heq
    · exact ((hbLay i).2 j.1 hgt (hij.symm ▸ (hbLay j).1)).elim
  let Q'' := augMulti Q' aSeq bSeq
  have hQ''_fwd : ∀ j : Fin (k + 1), Q'' (aSeq j) (bSeq j) = Q' (aSeq j) (bSeq j) + 1 := by
    intro j
    simp only [Q'', augMulti]
    rw [if_pos ⟨j, rfl, rfl⟩]
  have hQ''_bwd : ∀ j : Fin k,
      Q'' (aSeq j.succ) (bSeq j.castSucc) = Q' (aSeq j.succ) (bSeq j.castSucc) - 1 := by
    intro j
    simp only [Q'', augMulti]
    rw [if_neg]
    · rw [if_pos ⟨j, rfl, rfl⟩]
    · rintro ⟨i, hi1, hi2⟩
      have h1 : j.succ = i := ha_inj hi1
      have h2 : j.castSucc = i := hb_inj hi2
      have : j.succ.1 = j.castSucc.1 := congrArg Fin.val (h1.trans h2.symm)
      simp at this
  have hQ''_sub : IsSubMulti Q'' Q := by
    intro x y
    simp only [Q'', augMulti]
    split_ifs with h1 h2
    · rcases h1 with ⟨j, rfl, rfl⟩
      exact Nat.succ_le_of_lt (hfwd j)
    · exact le_trans (Nat.sub_le _ _) (hQ'.1 x y)
    · exact hQ'.1 x y
  have hQ''_mdOut_zero : mdOut Q'' (aSeq 0) = mdOut Q' (aSeq 0) + 1 := by
    simp only [mdOut]
    have hpt : ∀ y : V, Q'' (aSeq 0) y =
        Q' (aSeq 0) y + if y = bSeq 0 then 1 else 0 := by
      intro y
      by_cases hy : y = bSeq 0
      · subst hy; rw [hQ''_fwd 0, if_pos rfl]
      · rw [if_neg hy, add_zero]
        simp only [Q'', augMulti]
        rw [if_neg, if_neg]
        · rintro ⟨j, hj1, _⟩
          have : (0 : Fin (k + 1)) = j.succ := ha_inj hj1
          exact Fin.succ_ne_zero j this.symm
        · rintro ⟨j, hj1, hj2⟩
          have h0 : (0 : Fin (k + 1)) = j := ha_inj hj1
          exact hy (hj2.trans (congrArg bSeq h0.symm))
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hQ''_mdOut_succ : ∀ j : Fin k, mdOut Q'' (aSeq j.succ) = mdOut Q' (aSeq j.succ) := by
    intro j
    simp only [mdOut]
    have hne : bSeq j.succ ≠ bSeq j.castSucc := fun heq => by
      have : j.succ.1 = j.castSucc.1 := congrArg Fin.val (hb_inj heq)
      simp at this
    have hother : ∀ y : V, y ≠ bSeq j.succ → y ≠ bSeq j.castSucc →
        Q'' (aSeq j.succ) y = Q' (aSeq j.succ) y := by
      intro y hy1 hy2
      simp only [Q'', augMulti]
      rw [if_neg, if_neg]
      · rintro ⟨i, hi1, hi2⟩
        have : j = i := Fin.succ_injective _ (ha_inj hi1)
        exact hy2 (hi2.trans (congrArg (fun t : Fin k => bSeq t.castSucc) this.symm))
      · rintro ⟨i, hi1, hi2⟩
        have : j.succ = i := ha_inj hi1
        exact hy1 (hi2.trans (congrArg bSeq this.symm))
    have h1 := Finset.add_sum_erase Finset.univ (fun y => Q'' (aSeq j.succ) y) (Finset.mem_univ (bSeq j.succ))
    have h2 := Finset.add_sum_erase Finset.univ (fun y => Q' (aSeq j.succ) y) (Finset.mem_univ (bSeq j.succ))
    have hmem : bSeq j.castSucc ∈ Finset.univ.erase (bSeq j.succ) :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    have h3 := Finset.add_sum_erase _ (fun y => Q'' (aSeq j.succ) y) hmem
    have h4 := Finset.add_sum_erase _ (fun y => Q' (aSeq j.succ) y) hmem
    have hrest :
        ∑ y ∈ (Finset.univ.erase (bSeq j.succ)).erase (bSeq j.castSucc), Q'' (aSeq j.succ) y =
        ∑ y ∈ (Finset.univ.erase (bSeq j.succ)).erase (bSeq j.castSucc), Q' (aSeq j.succ) y := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mem_erase] at hy
      rw [Finset.mem_erase] at hy
      exact hother y hy.2.1 hy.1
    have hpos := hbwd j
    have hf := hQ''_fwd j.succ
    have hb' := hQ''_bwd j
    dsimp only at h1 h2 h3 h4
    omega
  have hQ''_mdOut_other : ∀ x : V, (∀ j : Fin (k + 1), x ≠ aSeq j) →
      mdOut Q'' x = mdOut Q' x := by
    intro x hx
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Q'', augMulti]
    rw [if_neg, if_neg]
    · rintro ⟨j, hj, _⟩; exact hx j.succ hj
    · rintro ⟨j, hj, _⟩; exact hx j hj
  have hQ''_mdOut : ∀ x : V, mdOut Q'' x ≤ f x := by
    intro x
    by_cases hx : ∃ j : Fin (k + 1), x = aSeq j
    · rcases hx with ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [hQ''_mdOut_zero]
        have ha0' : mdOut Q' (aSeq 0) < f (aSeq 0) := by
          simpa only [layerA, bfsLayers, Finset.mem_filter, Finset.mem_univ, true_and] using ha0
        exact Nat.succ_le_of_lt ha0'
      · rw [hQ''_mdOut_succ i]; exact hQ'.2.1 (aSeq i.succ)
    · push_neg at hx
      rw [hQ''_mdOut_other x hx]; exact hQ'.2.1 x
  have hQ''_mdIn_last : mdIn Q'' (bSeq (Fin.last k)) = mdIn Q' (bSeq (Fin.last k)) + 1 := by
    simp only [mdIn]
    have hpt : ∀ x : V, Q'' x (bSeq (Fin.last k)) =
        Q' x (bSeq (Fin.last k)) + if x = aSeq (Fin.last k) then 1 else 0 := by
      intro x
      by_cases hx : x = aSeq (Fin.last k)
      · subst hx; rw [hQ''_fwd (Fin.last k), if_pos rfl]
      · rw [if_neg hx, add_zero]
        simp only [Q'', augMulti]
        rw [if_neg, if_neg]
        · rintro ⟨j, _, hj2⟩
          have : Fin.last k = j.castSucc := hb_inj hj2
          exact (Fin.castSucc_lt_last j).ne this.symm
        · rintro ⟨j, hj1, hj2⟩
          have hlast : Fin.last k = j := hb_inj hj2
          exact hx (hj1.trans (congrArg aSeq hlast.symm))
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hQ''_mdIn_cast : ∀ j : Fin k, mdIn Q'' (bSeq j.castSucc) = mdIn Q' (bSeq j.castSucc) := by
    intro j
    simp only [mdIn]
    have hne : aSeq j.castSucc ≠ aSeq j.succ := fun heq => by
      have : j.castSucc.1 = j.succ.1 := congrArg Fin.val (ha_inj heq)
      simp at this
    have hother : ∀ x : V, x ≠ aSeq j.castSucc → x ≠ aSeq j.succ →
        Q'' x (bSeq j.castSucc) = Q' x (bSeq j.castSucc) := by
      intro x hx1 hx2
      simp only [Q'', augMulti]
      rw [if_neg, if_neg]
      · rintro ⟨i, hi1, hi2⟩
        have : j = i := Fin.castSucc_injective _ (hb_inj hi2)
        exact hx2 (hi1.trans (congrArg (fun t : Fin k => aSeq t.succ) this.symm))
      · rintro ⟨i, hi1, hi2⟩
        have : j.castSucc = i := hb_inj hi2
        exact hx1 (hi1.trans (congrArg aSeq this.symm))
    have h1 := Finset.add_sum_erase Finset.univ (fun x => Q'' x (bSeq j.castSucc)) (Finset.mem_univ (aSeq j.castSucc))
    have h2 := Finset.add_sum_erase Finset.univ (fun x => Q' x (bSeq j.castSucc)) (Finset.mem_univ (aSeq j.castSucc))
    have hmem : aSeq j.succ ∈ Finset.univ.erase (aSeq j.castSucc) :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    have h3 := Finset.add_sum_erase _ (fun x => Q'' x (bSeq j.castSucc)) hmem
    have h4 := Finset.add_sum_erase _ (fun x => Q' x (bSeq j.castSucc)) hmem
    have hrest :
        ∑ x ∈ (Finset.univ.erase (aSeq j.castSucc)).erase (aSeq j.succ), Q'' x (bSeq j.castSucc) =
        ∑ x ∈ (Finset.univ.erase (aSeq j.castSucc)).erase (aSeq j.succ), Q' x (bSeq j.castSucc) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_erase] at hx
      rw [Finset.mem_erase] at hx
      exact hother x hx.2.1 hx.1
    have hpos := hbwd j
    have hf := hQ''_fwd j.castSucc
    have hb' := hQ''_bwd j
    dsimp only at h1 h2 h3 h4
    omega
  have hQ''_mdIn_other : ∀ y : V, (∀ j : Fin (k + 1), y ≠ bSeq j) →
      mdIn Q'' y = mdIn Q' y := by
    intro y hy
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Q'', augMulti]
    rw [if_neg, if_neg]
    · rintro ⟨j, _, hj⟩; exact hy j.castSucc hj
    · rintro ⟨j, _, hj⟩; exact hy j hj
  have hQ''_mdIn : ∀ y : V, mdIn Q'' y ≤ g y := by
    intro y
    by_cases hy : ∃ j : Fin (k + 1), y = bSeq j
    · rcases hy with ⟨j, rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [hQ''_mdIn_last, hblast]
        exact Nat.succ_le_of_lt hlt_g
      · rw [hQ''_mdIn_cast i]; exact hQ'.2.2 (bSeq i.castSucc)
    · push_neg at hy
      rw [hQ''_mdIn_other y hy]; exact hQ'.2.2 y
  have hQ''_weight : totalWeight Q'' = totalWeight Q' + 1 := by
    simp only [totalWeight]
    have hpt : ∀ x : V, mdOut Q'' x = mdOut Q' x + if x = aSeq 0 then 1 else 0 := by
      intro x
      by_cases hx0 : x = aSeq 0
      · subst hx0; rw [hQ''_mdOut_zero, if_pos rfl]
      · rw [if_neg hx0, add_zero]
        by_cases hx : ∃ j : Fin (k + 1), x = aSeq j
        · rcases hx with ⟨j, rfl⟩
          refine Fin.cases (fun h => (h rfl).elim) (fun i _ => hQ''_mdOut_succ i) j hx0
        · push_neg at hx
          exact hQ''_mdOut_other x hx
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hle := hmax Q'' ⟨hQ''_sub, hQ''_mdOut, hQ''_mdIn⟩
  omega

/-- Bipartite multidigraph supply–demand theorem (Gale–Ryser / max-flow min-cut). -/
private lemma exists_subMulti_of_cut (Q : MultiDigraph V) (f g : V → ℕ)
    (hsum : ∑ x : V, f x = ∑ y : V, g y)
    (hcut : ∀ S T : Finset V,
      ∑ x ∈ S, f x ≤ (∑ x ∈ S, ∑ y ∈ T, Q x y) + ∑ y ∈ Finset.univ \ T, g y) :
    ∃ Q' : MultiDigraph V,
      IsSubMulti Q' Q ∧
      (∀ x : V, mdOut Q' x = f x) ∧
      (∀ y : V, mdIn Q' y = g y) := by
  classical
  let P : ℕ → Prop := fun k => ∃ Q' : MultiDigraph V, IsFeasible Q f g Q' ∧ totalWeight Q' = k
  have hP0 : P 0 := ⟨fun _ _ => 0, isFeasible_zero Q f g, by simp [totalWeight, mdOut]⟩
  let M := ∑ x : V, f x
  let kMax := Nat.findGreatest P M
  have hkMax : P kMax := Nat.findGreatest_spec (Nat.zero_le M) hP0
  rcases hkMax with ⟨Q', hQ', hQ'_w⟩
  have hmax : ∀ Q'' : MultiDigraph V, IsFeasible Q f g Q'' → totalWeight Q'' ≤ totalWeight Q' := by
    intro Q'' hQ''
    rw [hQ'_w]
    exact Nat.le_findGreatest (totalWeight_le_sum Q f g Q'' hQ'') ⟨Q'', hQ'', rfl⟩
  have hfull : totalWeight Q' = M := by
    by_contra hne
    have hlt_M : totalWeight Q' < M := lt_of_le_of_ne (totalWeight_le_sum Q f g Q' hQ') hne
    have hex0 : ∃ x0 : V, mdOut Q' x0 < f x0 := by
      by_contra hall
      push_neg at hall
      have : M ≤ totalWeight Q' := Finset.sum_le_sum (fun x _ => hall x)
      omega
    rcases hex0 with ⟨x0, hx0⟩
    rcases exists_fixed_layerA Q Q' f with ⟨N, hN⟩
    let S := layerA Q Q' f N
    let B := layerB Q Q' f N
    let T := Finset.univ \ B
    have hx0_S : x0 ∈ S := by
      have hx0_0 : x0 ∈ layerA Q Q' f 0 := by
        simp only [layerA, bfsLayers, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx0
      exact layerA_mono Q Q' f (Nat.zero_le N) hx0_0
    have hST_eq : ∀ a ∈ S, ∀ y ∈ T, Q' a y = Q a y := by
      intro a ha y hy
      have hy_not_B : y ∉ B := (Finset.mem_sdiff.mp hy).2
      apply le_antisymm (hQ'.1 a y)
      by_contra hgt
      push_neg at hgt
      exact hy_not_B (mem_layerB_of_forward ha hgt)
    have hSB_zero : ∀ a : V, a ∉ S → ∀ y ∈ B, Q' a y = 0 := by
      intro a ha y hy
      by_contra hne0
      have hpos : 0 < Q' a y := Nat.pos_of_ne_zero hne0
      have : a ∈ layerA Q Q' f (N + 1) := mem_layerA_succ_of_backward hy hpos
      rw [hN] at this
      exact ha this
    have hB_sat : ∀ y ∈ B, mdIn Q' y = g y := no_unsat_in_layerB hQ' hmax N
    have hS_lt : ∑ a ∈ S, mdOut Q' a < ∑ a ∈ S, f a :=
      Finset.sum_lt_sum (fun a _ => hQ'.2.1 a) ⟨x0, hx0_S, hx0⟩
    have hdecomp : ∑ a ∈ S, mdOut Q' a =
        (∑ a ∈ S, ∑ y ∈ T, Q a y) + ∑ y ∈ Finset.univ \ T, g y := by
      have hTB : Finset.univ \ T = B := by
        ext y; simp [T]
      rw [hTB]
      have h1 : ∑ a ∈ S, mdOut Q' a =
          (∑ a ∈ S, ∑ y ∈ T, Q' a y) + (∑ a ∈ S, ∑ y ∈ B, Q' a y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [mdOut]
        have hdisj : Disjoint T B := by
          rw [Finset.disjoint_left]
          intro y hyT hyB
          exact (Finset.mem_sdiff.mp hyT).2 hyB
        have hunion : T ∪ B = Finset.univ := by
          ext y; simp [T, em]
        rw [← Finset.sum_union hdisj, hunion]
      rw [h1]
      congr 1
      · refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun y hy => hST_eq a ha y hy
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [← hB_sat y hy]
        simp only [mdIn]
        refine Finset.sum_subset (f := fun a => Q' a y) (Finset.subset_univ S) ?_
        intro a _ haS
        exact hSB_zero a haS y hy
    have hcut_ST := hcut S T
    omega
  refine ⟨Q', hQ'.1, ?_, ?_⟩
  · intro x
    have hle : ∀ a ∈ (Finset.univ : Finset V), mdOut Q' a ≤ f a := fun a _ => hQ'.2.1 a
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hfull x (Finset.mem_univ x)
  · intro y
    have hle : ∀ b ∈ (Finset.univ : Finset V), mdIn Q' b ≤ g b := fun b _ => hQ'.2.2 b
    have hfull_in : ∑ b : V, mdIn Q' b = ∑ b : V, g b := by
      rw [sum_mdIn_eq_totalWeight, hfull]
      exact hsum
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hfull_in y (Finset.mem_univ y)

end SupplyDemand

section Assembly

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma sum_degPlusExt_add (A : Finset V) (mplus : A → ℕ) (κ : ℕ)
    (hle : ∀ a : A, mplus a ≤ κ) :
    (∑ x : V, degPlusExt A mplus κ x) + (∑ a : A, mplus a) = A.card * κ := by
  have h1 : ∑ x : V, degPlusExt A mplus κ x = ∑ x ∈ A, degPlusExt A mplus κ x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ A) ?_
    intro x _ hxA
    simp [degPlusExt, hxA]
  rw [h1]
  have h2 : ∑ x ∈ A, degPlusExt A mplus κ x = ∑ a : A, (κ - mplus a) := by
    rw [← Finset.sum_coe_sort A (fun x => degPlusExt A mplus κ x)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [degPlusExt, a.2]
  rw [h2, ← Finset.sum_add_distrib]
  have h3 : ∑ a : A, (κ - mplus a + mplus a) = ∑ _a : A, κ :=
    Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (hle a)
  rw [h3, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]

private lemma sum_degMinusExt_add (B : Finset V) (mminus : B → ℕ) (κ : ℕ)
    (hle : ∀ b : B, mminus b ≤ κ) :
    (∑ y : V, degMinusExt B mminus κ y) + (∑ b : B, mminus b) = B.card * κ := by
  have h1 : ∑ y : V, degMinusExt B mminus κ y = ∑ y ∈ B, degMinusExt B mminus κ y := by
    symm
    refine Finset.sum_subset (Finset.subset_univ B) ?_
    intro y _ hyB
    simp [degMinusExt, hyB]
  rw [h1]
  have h2 : ∑ y ∈ B, degMinusExt B mminus κ y = ∑ b : B, (κ - mminus b) := by
    rw [← Finset.sum_coe_sort B (fun y => degMinusExt B mminus κ y)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [degMinusExt, b.2]
  rw [h2, ← Finset.sum_add_distrib]
  have h3 : ∑ b : B, (κ - mminus b + mminus b) = ∑ _b : B, κ :=
    Finset.sum_congr rfl fun b _ => Nat.sub_add_cancel (hle b)
  rw [h3, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]

omit [Fintype V] in
private lemma sum_indicator_eq_pairArcCard (D : Finset (V × V)) (S T : Finset V) :
    (∑ x ∈ S, ∑ y ∈ T, if (x, y) ∈ D then 1 else 0) = pairArcCard D S T := by
  simp only [pairArcCard]
  rw [← Finset.sum_product']
  rw [← Finset.card_filter]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  tauto

private lemma dOut_eq_mdOut_indicator (H : Finset (V × V)) (x : V) :
    dOut H x = ∑ y : V, if (x, y) ∈ H then 1 else 0 := by
  simp only [dOut]
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun a _ => a.2) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ha.2 ▸ ha.1
  · intro a1 ha1 a2 ha2 hEq
    simp only [Finset.mem_filter] at ha1 ha2
    exact Prod.ext (ha1.2.trans ha2.2.symm) hEq
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨(x, y), by simp [Finset.mem_filter, hy], rfl⟩

private lemma dIn_eq_mdIn_indicator (H : Finset (V × V)) (y : V) :
    dIn H y = ∑ x : V, if (x, y) ∈ H then 1 else 0 := by
  simp only [dIn]
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ha.2 ▸ ha.1
  · intro a1 ha1 a2 ha2 hEq
    simp only [Finset.mem_filter] at ha1 ha2
    exact Prod.ext hEq (ha1.2.trans ha2.2.symm)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨(x, y), by simp [Finset.mem_filter, hx], rfl⟩

end Assembly

/-- Assembly of Lemma 4.2 (true form) from `Lemma42CutStatement` via max-flow/min-cut. -/
theorem lemma42_true_of_cut : Lemma42CutStatement → Lemma42TrueStatement := by
  intro hCut ε β α' α hε0 hε1 hβ0 hβ1 hα'0 hα'1 hα0 hα1 h1 h2 h3 h4 h5
  rcases hCut ε β α' α hε0 hε1 hβ0 hβ1 hα'0 hα'1 hα0 hα1 h1 h2 h3 h4 h5 with
    ⟨n0, hn0, hbody⟩
  refine ⟨n0, hn0, ?_⟩
  intro n hn V _ _ A B D hA hB hdisj hD hsup κ hκ mplus mminus hmplus hmminus hbal
  rcases hbody n hn A B D hA hB hdisj hD hsup κ hκ mplus mminus hmplus hmminus hbal with
    ⟨hmplus_le, hmminus_le, hcutAB⟩
  let f : V → ℕ := degPlusExt A mplus κ
  let g : V → ℕ := degMinusExt B mminus κ
  let Q : MultiDigraph V := fun x y => if (x, y) ∈ D then 1 else 0
  have hsum : ∑ x : V, f x = ∑ y : V, g y := by
    have h1 := sum_degPlusExt_add A mplus κ hmplus_le
    have h2 := sum_degMinusExt_add B mminus κ hmminus_le
    rw [hA] at h1
    rw [hB] at h2
    dsimp only [f, g]
    omega
  have hcut : ∀ S T : Finset V,
      ∑ x ∈ S, f x ≤ (∑ x ∈ S, ∑ y ∈ T, Q x y) + ∑ y ∈ Finset.univ \ T, g y := by
    intro S T
    let S' := S ∩ A
    let T' := T ∩ B
    have hS_eq : ∑ x ∈ S, f x = ∑ x ∈ S', f x := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left ?_
      intro x hxS hxS'
      have hxA : x ∉ A := fun h => hxS' (Finset.mem_inter.mpr ⟨hxS, h⟩)
      simp [f, degPlusExt, hxA]
    have hQ_eq : (∑ x ∈ S, ∑ y ∈ T, Q x y) = pairArcCard D S' T' := by
      rw [sum_indicator_eq_pairArcCard]
      simp only [pairArcCard]
      congr 1
      ext a
      simp only [Finset.mem_filter, S', T', Finset.mem_inter]
      constructor
      · rintro ⟨haD, haS, haT⟩
        exact ⟨haD, ⟨haS, (hD a haD).1⟩, ⟨haT, (hD a haD).2⟩⟩
      · rintro ⟨haD, ⟨haS, _⟩, ⟨haT, _⟩⟩
        exact ⟨haD, haS, haT⟩
    have hT_split : (∑ y ∈ Finset.univ \ T, g y) + (∑ y ∈ T', g y) = ∑ y : V, g y := by
      have hT_eq : ∑ y ∈ T, g y = ∑ y ∈ T', g y := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left ?_
        intro y hyT hyT'
        have hyB : y ∉ B := fun h => hyT' (Finset.mem_inter.mpr ⟨hyT, h⟩)
        simp [g, degMinusExt, hyB]
      rw [← hT_eq, ← Finset.sum_union Finset.sdiff_disjoint]
      congr 1
      ext y
      simp [em]
    have hcut' := hcutAB S' Finset.inter_subset_right T' Finset.inter_subset_right
    rw [hS_eq, hQ_eq]
    dsimp only [f, g] at hT_split hsum ⊢
    omega
  rcases exists_subMulti_of_cut Q f g hsum hcut with ⟨Q', hQ'sub, hQ'out, hQ'in⟩
  let H : Finset (V × V) := D.filter (fun p => 0 < Q' p.1 p.2)
  have hQ'_ind : ∀ x y : V, Q' x y = if (x, y) ∈ H then 1 else 0 := by
    intro x y
    have hle := hQ'sub x y
    simp only [Q] at hle
    by_cases hDxy : (x, y) ∈ D
    · rw [if_pos hDxy] at hle
      by_cases hpos : 0 < Q' x y
      · have hmem : (x, y) ∈ H := Finset.mem_filter.mpr ⟨hDxy, hpos⟩
        rw [if_pos hmem]
        omega
      · have hnot : (x, y) ∉ H := fun hm => hpos (Finset.mem_filter.mp hm).2
        rw [if_neg hnot]
        omega
    · rw [if_neg hDxy] at hle
      have hnot : (x, y) ∉ H := fun hm => hDxy (Finset.mem_filter.mp hm).1
      rw [if_neg hnot]
      omega
  refine ⟨H, Finset.filter_subset _ D, ?_, ?_⟩
  · intro a
    rw [dOut_eq_mdOut_indicator]
    have hEq : (∑ y : V, if ((a : V), y) ∈ H then 1 else 0) = mdOut Q' (a : V) := by
      simp only [mdOut]
      refine Finset.sum_congr rfl fun y _ => (hQ'_ind a.1 y).symm
    rw [hEq, hQ'out a.1]
    simp [f, degPlusExt, a.2]
  · intro b
    rw [dIn_eq_mdIn_indicator]
    have hEq : (∑ x : V, if (x, (b : V)) ∈ H then 1 else 0) = mdIn Q' (b : V) := by
      simp only [mdIn]
      refine Finset.sum_congr rfl fun x _ => (hQ'_ind x b.1).symm
    rw [hEq, hQ'in b.1]
    simp [g, degMinusExt, b.2]

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.L42TASM
