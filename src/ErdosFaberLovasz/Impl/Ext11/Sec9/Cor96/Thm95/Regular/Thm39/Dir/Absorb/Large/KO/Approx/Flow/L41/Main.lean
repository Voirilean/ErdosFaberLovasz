import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-!
# Lemma 4.1 (Osthus–Staden): Prescribed Almost Regular Degree Sequence in a Robust Outexpander

Proves `ErdosFaberLovasz.Specs.Thm39DirApproxAux.Lemma41Statement`:
a robust `(ν, τ)`-outexpander with linear minimum semidegree `α n` and arc multiplicity at least `q`
in a multidigraph `Q` contains a spanning sub-multidigraph `Q' ≤ Q` with any prescribed balanced
almost-regular degree sequences `nplus, nminus ∈ [(1 - ε) ρ n, (1 + ε) ρ n]` where `ρ ≤ q ν² / 3`.

The proof has two parts:
1. A self-contained bipartite multidigraph supply–demand theorem (Gale–Ryser / max-flow min-cut
   via BFS alternating paths on a maximum-weight feasible sub-multidigraph).
2. Verification of the cut condition `∑_{x ∈ S} n^+(x) ≤ e_Q(S, T) + ∑_{y ∉ T} n^-(y)` for all
   `S, T ⊆ V` using minimum semidegree (for small/large `S`) and robust outexpansion (for
   intermediate `S`).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Flow.L41

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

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

private lemma layerB_mono (Q Q' : MultiDigraph V) (f : V → ℕ) :
    Monotone (layerB Q Q' f) := by
  refine monotone_nat_of_le_succ fun k => ?_
  simp only [layerB, bfsLayers]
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

section CutVerification

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma pairArcCard_eq_sum_inNbrs (G : Finset (V × V)) (S T : Finset V) :
    pairArcCard G S T = ∑ y ∈ T, (inNbrs G y ∩ S).card := by
  simp only [pairArcCard]
  have h1 : (G.filter (fun a => a.1 ∈ S ∧ a.2 ∈ T)).card =
      ∑ y ∈ T, ((G.filter (fun a => a.1 ∈ S ∧ a.2 ∈ T)).filter (fun a => a.2 = y)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := T)]
    intro a ha
    exact (Finset.mem_filter.mp ha).2.2
  rw [h1]
  refine Finset.sum_congr rfl fun y hy => ?_
  refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter] at ha
    simp only [Finset.mem_inter, inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ha.2 ▸ ha.1.1, ha.1.2.1⟩
  · intro a1 ha1 a2 ha2 hEq
    simp only [Finset.mem_filter] at ha1 ha2
    exact Prod.ext hEq (ha1.2.trans ha2.2.symm)
  · intro x hx
    simp only [Finset.mem_inter, inNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨(x, y), by simp [Finset.mem_filter, hx.1, hx.2, hy], rfl⟩

omit [Fintype V] in
private lemma pairArcCard_eq_sum_out (G : Finset (V × V)) (S T : Finset V) :
    pairArcCard G S T = ∑ x ∈ S, (G.filter (fun a => a.1 = x ∧ a.2 ∈ T)).card := by
  simp only [pairArcCard]
  have h1 : (G.filter (fun a => a.1 ∈ S ∧ a.2 ∈ T)).card =
      ∑ x ∈ S, ((G.filter (fun a => a.1 ∈ S ∧ a.2 ∈ T)).filter (fun a => a.1 = x)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)]
    intro a ha
    exact (Finset.mem_filter.mp ha).2.1
  rw [h1]
  refine Finset.sum_congr rfl fun x hx => ?_
  congr 1
  ext a
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨haG, _, haT⟩, rfl⟩; exact ⟨haG, rfl, haT⟩
  · rintro ⟨haG, rfl, haT⟩; exact ⟨⟨haG, hx, haT⟩, rfl⟩

omit [Fintype V] in
private lemma q_mul_pairArcCard_le_sum (G : Finset (V × V)) (Q : MultiDigraph V) (q : ℕ)
    (hQ : ∀ x y : V, (x, y) ∈ G → q ≤ Q x y) (S T : Finset V) :
    q * pairArcCard G S T ≤ ∑ x ∈ S, ∑ y ∈ T, Q x y := by
  rw [pairArcCard_eq_sum_out, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  let Nx := T.filter (fun y => (x, y) ∈ G)
  have hcard : (G.filter (fun a => a.1 = x ∧ a.2 ∈ T)).card = Nx.card := by
    refine Finset.card_bij (fun a _ => a.2) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter] at ha
      simp only [Nx, Finset.mem_filter]
      exact ⟨ha.2.2, ha.2.1 ▸ ha.1⟩
    · intro a1 ha1 a2 ha2 hEq
      simp only [Finset.mem_filter] at ha1 ha2
      exact Prod.ext (ha1.2.1.trans ha2.2.1.symm) hEq
    · intro y hy
      simp only [Nx, Finset.mem_filter] at hy
      exact ⟨(x, y), by simp [Finset.mem_filter, hy.1, hy.2], rfl⟩
  rw [hcard]
  calc q * Nx.card
      = ∑ _y ∈ Nx, q := by simp [mul_comm]
    _ ≤ ∑ y ∈ Nx, Q x y := Finset.sum_le_sum fun y hy => hQ x y (Finset.mem_filter.mp hy).2
    _ ≤ ∑ y ∈ T, Q x y := Finset.sum_le_sum_of_subset (Finset.filter_subset _ T)

private lemma out_inter_card_ge (G : Finset (V × V)) (x : V) (T : Finset V) :
    dOut G x ≤ (G.filter (fun a => a.1 = x ∧ a.2 ∈ T)).card + (Finset.univ \ T).card := by
  simp only [dOut]
  have hsplit : (G.filter (fun a => a.1 = x)).card =
      (G.filter (fun a => a.1 = x ∧ a.2 ∈ T)).card +
      (G.filter (fun a => a.1 = x ∧ a.2 ∉ T)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext a
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact (Finset.mem_filter.mp ha2).2.2 (Finset.mem_filter.mp ha1).2.2
  rw [hsplit]
  refine Nat.add_le_add_left ?_ _
  have hle : (G.filter (fun a => a.1 = x ∧ a.2 ∉ T)).card ≤ (Finset.univ \ T).card := by
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter] at ha
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ha.2.2
    · intro a1 ha1 a2 ha2 hEq
      simp only [Finset.mem_coe, Finset.mem_filter] at ha1 ha2
      exact Prod.ext (ha1.2.1.trans ha2.2.1.symm) hEq
  exact hle

private lemma in_inter_card_ge (G : Finset (V × V)) (y : V) (S : Finset V) :
    dIn G y ≤ (inNbrs G y ∩ S).card + (Finset.univ \ S).card := by
  have hdIn : dIn G y = (inNbrs G y).card := by
    simp only [dIn, inNbrs]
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
  rw [hdIn]
  have hsplit : (inNbrs G y).card = (inNbrs G y ∩ S).card + (inNbrs G y \ S).card := by
    rw [← Finset.card_sdiff_add_card_inter (inNbrs G y) S, add_comm]
  rw [hsplit]
  exact Nat.add_le_add_left (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl)) _

end CutVerification

/-- **Lemma 4.1 of Osthus–Staden (arXiv:1206.2810)**:
a robust outexpander with linear minimum semidegree and arc multiplicity at least `q`
contains a spanning sub-multidigraph with any prescribed balanced almost-regular degree sequence. -/
theorem lemma41 : Lemma41Statement := by
  intro α τ ν ε ρ q hq hα0 hα1 hν0 hντ h100τ hε0 hε1 h100ε hρ0 hρ_le
  refine ⟨3, le_rfl, ?_⟩
  intro n hn V _ _ hcard G _hloopless hexp hdeg Q hQ nplus nminus hnplus hnminus hsum
  apply exists_subMulti_of_cut Q nplus nminus hsum
  intro S T
  suffices hreal : ((∑ x ∈ S, nplus x : ℕ) : ℝ) ≤
      ((∑ x ∈ S, ∑ y ∈ T, Q x y : ℕ) : ℝ) + ((∑ y ∈ Finset.univ \ T, nminus y : ℕ) : ℝ) by
    exact_mod_cast hreal
  let N : ℝ := (n : ℝ)
  let s : ℝ := (S.card : ℝ)
  let t : ℝ := (T.card : ℝ)
  have hN_pos : (0 : ℝ) < N := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hs_nonneg : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have ht_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hs_le_N : s ≤ N := by
    have : S.card ≤ n := hcard ▸ Finset.card_le_univ S
    dsimp only [s, N]; exact_mod_cast this
  have ht_le_N : t ≤ N := by
    have : T.card ≤ n := hcard ▸ Finset.card_le_univ T
    dsimp only [t, N]; exact_mod_cast this
  have hcard_sdiff_T : ((Finset.univ \ T).card : ℝ) = N - t := by
    have h1 : (Finset.univ \ T).card + T.card = n := by
      rw [Finset.card_sdiff (Finset.subset_univ T), Finset.card_univ, hcard]
      exact Nat.sub_add_cancel (hcard ▸ Finset.card_le_univ T)
    have h1' : ((Finset.univ \ T).card : ℝ) + (T.card : ℝ) = (n : ℝ) := by exact_mod_cast h1
    linarith
  have hcard_sdiff_S : ((Finset.univ \ S).card : ℝ) = N - s := by
    have h1 : (Finset.univ \ S).card + S.card = n := by
      rw [Finset.card_sdiff (Finset.subset_univ S), Finset.card_univ, hcard]
      exact Nat.sub_add_cancel (hcard ▸ Finset.card_le_univ S)
    have h1' : ((Finset.univ \ S).card : ℝ) + (S.card : ℝ) = (n : ℝ) := by exact_mod_cast h1
    linarith
  have hsum_S_ub : ((∑ x ∈ S, nplus x : ℕ) : ℝ) ≤ s * ((1 + ε) * (ρ * N)) := by
    push_cast
    calc ∑ x ∈ S, (nplus x : ℝ)
        ≤ ∑ _x ∈ S, ((1 + ε) * (ρ * N)) := Finset.sum_le_sum fun x _ => (hnplus x).2
      _ = s * ((1 + ε) * (ρ * N)) := by simp [s]
  have hsum_T_ub : ((∑ y ∈ T, nminus y : ℕ) : ℝ) ≤ t * ((1 + ε) * (ρ * N)) := by
    push_cast
    calc ∑ y ∈ T, (nminus y : ℝ)
        ≤ ∑ _y ∈ T, ((1 + ε) * (ρ * N)) := Finset.sum_le_sum fun y _ => (hnminus y).2
      _ = t * ((1 + ε) * (ρ * N)) := by simp [t]
  have hsum_cT_lb : (N - t) * ((1 - ε) * (ρ * N)) ≤ ((∑ y ∈ Finset.univ \ T, nminus y : ℕ) : ℝ) := by
    push_cast
    calc (N - t) * ((1 - ε) * (ρ * N))
        = ((Finset.univ \ T).card : ℝ) * ((1 - ε) * (ρ * N)) := by rw [hcard_sdiff_T]
      _ = ∑ _y ∈ Finset.univ \ T, ((1 - ε) * (ρ * N)) := by simp
      _ ≤ ∑ y ∈ Finset.univ \ T, (nminus y : ℝ) := Finset.sum_le_sum fun y _ => (hnminus y).1
  have heQ_ge : (q : ℝ) * (pairArcCard G S T : ℝ) ≤ ((∑ x ∈ S, ∑ y ∈ T, Q x y : ℕ) : ℝ) := by
    exact_mod_cast q_mul_pairArcCard_le_sum G Q q hQ S T
  have heQ_nonneg : (0 : ℝ) ≤ ((∑ x ∈ S, ∑ y ∈ T, Q x y : ℕ) : ℝ) := Nat.cast_nonneg _
  -- Dual bound: ∑_{x ∈ S} nplus x - ∑_{y ∉ T} nminus y ≤ ∑_{y ∈ T} nminus y
  have hdual : ((∑ x ∈ S, nplus x : ℕ) : ℝ) - ((∑ y ∈ Finset.univ \ T, nminus y : ℕ) : ℝ) ≤
      ((∑ y ∈ T, nminus y : ℕ) : ℝ) := by
    have h1 : ∑ x ∈ S, nplus x ≤ ∑ x : V, nplus x :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    have h2 : ∑ y ∈ Finset.univ \ T, nminus y + ∑ y ∈ T, nminus y = ∑ y : V, nminus y := by
      rw [← Finset.sum_union Finset.sdiff_disjoint]
      congr 1; ext y; simp [em]
    have h3 : ∑ x ∈ S, nplus x ≤ ∑ y ∈ Finset.univ \ T, nminus y + ∑ y ∈ T, nminus y := by
      rw [h2, ← hsum]; exact h1
    have h3' : ((∑ x ∈ S, nplus x : ℕ) : ℝ) ≤
        ((∑ y ∈ Finset.univ \ T, nminus y : ℕ) : ℝ) + ((∑ y ∈ T, nminus y : ℕ) : ℝ) := by
      exact_mod_cast h3
    linarith
  -- Case 1: s + t - N + 2 * ε * N ≤ 0
  by_cases hcase1 : s + t - N + 2 * ε * N ≤ 0
  · have hdiff : s * (1 + ε) - (N - t) * (1 - ε) ≤ 0 := by
      have haux : s + N - t ≤ 2 * N := by linarith only [hs_le_N, ht_nonneg]
      nlinarith only [hcase1, haux, hε0]
    have hprod : (s * (1 + ε) - (N - t) * (1 - ε)) * (ρ * N) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hdiff (by positivity)
    linarith only [hsum_S_ub, hsum_cT_lb, hprod, heQ_nonneg]
  push_neg at hcase1
  -- Subcase 2a: s ≤ τ * N
  by_cases hs_small : s ≤ τ * N
  · have hpair_lb : s * ((α - τ - 2 * ε) * N) ≤ (pairArcCard G S T : ℝ) := by
      rw [pairArcCard_eq_sum_out]
      push_cast
      calc s * ((α - τ - 2 * ε) * N)
          = ∑ _x ∈ S, ((α - τ - 2 * ε) * N) := by simp [s]
        _ ≤ ∑ x ∈ S, ((G.filter (fun a => a.1 = x ∧ a.2 ∈ T)).card : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h1 : (dOut G x : ℝ) ≤
                ((G.filter (fun a => a.1 = x ∧ a.2 ∈ T)).card : ℝ) +
                ((Finset.univ \ T).card : ℝ) := by
              exact_mod_cast out_inter_card_ge G x T
            have h2 : α * N ≤ (dOut G x : ℝ) := (hdeg x).1
            rw [hcard_sdiff_T] at h1
            linarith only [h1, h2, hcase1, hs_small]
    have hν2_le : 2 * ν ^ 2 / 3 ≤ α - τ - 2 * ε := by
      have hν_le_1 : ν ≤ 1 := by linarith only [hντ, h100τ, hα1]
      have hν2 : ν ^ 2 ≤ ν := by nlinarith only [hν0, hν_le_1]
      linarith only [hν2, hντ, h100τ, h100ε, hε0]
    have h1 : (1 + ε) * ρ ≤ (q : ℝ) * (2 * ν ^ 2 / 3) := by
      nlinarith only [hε1, hρ0, hρ_le]
    have h2 : (q : ℝ) * (2 * ν ^ 2 / 3) ≤ (q : ℝ) * (α - τ - 2 * ε) :=
      mul_le_mul_of_nonneg_left hν2_le (by positivity)
    have h3 : s * ((1 + ε) * (ρ * N)) ≤ (q : ℝ) * (s * ((α - τ - 2 * ε) * N)) := by
      have hsN : 0 ≤ s * N := by positivity
      have hrew1 : s * ((1 + ε) * (ρ * N)) = (s * N) * ((1 + ε) * ρ) := by ring
      have hrew2 : (q : ℝ) * (s * ((α - τ - 2 * ε) * N)) = (s * N) * ((q : ℝ) * (α - τ - 2 * ε)) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left (le_trans h1 h2) hsN
    have hRHS_ge : (q : ℝ) * (s * ((α - τ - 2 * ε) * N)) ≤
        ((∑ x ∈ S, ∑ y ∈ T, Q x y : ℕ) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hpair_lb (by positivity)) heQ_ge
    have hcT_nonneg : (0 : ℝ) ≤ ((∑ y ∈ Finset.univ \ T, nminus y : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith only [hsum_S_ub, h3, hRHS_ge, hcT_nonneg]
  push_neg at hs_small
  -- Subcase 2b: (1 - τ) * N ≤ s
  by_cases hs_large : (1 - τ) * N ≤ s
  · have hpair_lb : t * ((α - τ) * N) ≤ (pairArcCard G S T : ℝ) := by
      rw [pairArcCard_eq_sum_inNbrs]
      push_cast
      calc t * ((α - τ) * N)
          = ∑ _y ∈ T, ((α - τ) * N) := by simp [t]
        _ ≤ ∑ y ∈ T, ((inNbrs G y ∩ S).card : ℝ) := by
            refine Finset.sum_le_sum fun y _ => ?_
            have h1 : (dIn G y : ℝ) ≤
                ((inNbrs G y ∩ S).card : ℝ) + ((Finset.univ \ S).card : ℝ) := by
              exact_mod_cast in_inter_card_ge G y S
            have h2 : α * N ≤ (dIn G y : ℝ) := (hdeg y).2
            rw [hcard_sdiff_S] at h1
            linarith only [h1, h2, hs_large]
    have hν2_le : 2 * ν ^ 2 / 3 ≤ α - τ := by
      have hν_le_1 : ν ≤ 1 := by linarith only [hντ, h100τ, hα1]
      have hν2 : ν ^ 2 ≤ ν := by nlinarith only [hν0, hν_le_1]
      linarith only [hν0, hν2, hντ, h100τ]
    have h1 : (1 + ε) * ρ ≤ (q : ℝ) * (2 * ν ^ 2 / 3) := by
      nlinarith only [hε1, hρ0, hρ_le]
    have h2 : (q : ℝ) * (2 * ν ^ 2 / 3) ≤ (q : ℝ) * (α - τ) :=
      mul_le_mul_of_nonneg_left hν2_le (by positivity)
    have h3 : t * ((1 + ε) * (ρ * N)) ≤ (q : ℝ) * (t * ((α - τ) * N)) := by
      have htN : 0 ≤ t * N := by positivity
      have hrew1 : t * ((1 + ε) * (ρ * N)) = (t * N) * ((1 + ε) * ρ) := by ring
      have hrew2 : (q : ℝ) * (t * ((α - τ) * N)) = (t * N) * ((q : ℝ) * (α - τ)) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left (le_trans h1 h2) htN
    have hRHS_ge : (q : ℝ) * (t * ((α - τ) * N)) ≤ ((∑ x ∈ S, ∑ y ∈ T, Q x y : ℕ) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hpair_lb (by positivity)) heQ_ge
    linarith only [hdual, hsum_T_ub, h3, hRHS_ge]
  push_neg at hs_large
  -- Subcase 2c: τ * N < s < (1 - τ) * N (robust outexpansion)
  have hRN : s + ν * N ≤ ((robustOutNbrs ν G S).card : ℝ) := by
    have := hexp.2.2 S (by rw [hcard]; exact le_of_lt hs_small) (by rw [hcard]; exact le_of_lt hs_large)
    simpa only [hcard] using this
  let R := robustOutNbrs ν G S ∩ T
  have hR_card : (s + t - N) + ν * N ≤ (R.card : ℝ) := by
    have hiu := Finset.card_union_add_card_inter (robustOutNbrs ν G S) T
    have hunion : (robustOutNbrs ν G S ∪ T).card ≤ n := hcard ▸ Finset.card_le_univ _
    have hiu' : ((robustOutNbrs ν G S ∪ T).card : ℝ) + (R.card : ℝ) =
        ((robustOutNbrs ν G S).card : ℝ) + (T.card : ℝ) := by
      exact_mod_cast hiu
    have hunion' : ((robustOutNbrs ν G S ∪ T).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hunion
    linarith only [hRN, hiu', hunion']
  have hpair_lb : ((s + t - N) + ν * N) * (ν * N) ≤ (pairArcCard G S T : ℝ) := by
    rw [pairArcCard_eq_sum_inNbrs]
    have hsub : R ⊆ T := Finset.inter_subset_right
    have hsum_sub : ∑ y ∈ R, (inNbrs G y ∩ S).card ≤ ∑ y ∈ T, (inNbrs G y ∩ S).card :=
      Finset.sum_le_sum_of_subset hsub
    have hsum_sub' : (∑ y ∈ R, ((inNbrs G y ∩ S).card : ℝ)) ≤
        ((∑ y ∈ T, (inNbrs G y ∩ S).card : ℕ) : ℝ) := by
      exact_mod_cast hsum_sub
    have hR_lb : (R.card : ℝ) * (ν * N) ≤ ∑ y ∈ R, ((inNbrs G y ∩ S).card : ℝ) := by
      calc (R.card : ℝ) * (ν * N)
          = ∑ _y ∈ R, (ν * N) := by simp
        _ ≤ ∑ y ∈ R, ((inNbrs G y ∩ S).card : ℝ) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hyRN : y ∈ robustOutNbrs ν G S := (Finset.mem_inter.mp hy).1
            simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and, hcard] at hyRN
            exact hyRN
    have hνN_nonneg : (0 : ℝ) ≤ ν * N := by positivity
    have hmul : ((s + t - N) + ν * N) * (ν * N) ≤ (R.card : ℝ) * (ν * N) :=
      mul_le_mul_of_nonneg_right hR_card hνN_nonneg
    linarith only [hmul, hR_lb, hsum_sub']
  have hLHS_diff : ((∑ x ∈ S, nplus x : ℕ) : ℝ) - ((∑ y ∈ Finset.univ \ T, nminus y : ℕ) : ℝ) ≤
      ρ * N * ((s + t - N) + 2 * ε * N) := by
    have haux : s + N - t ≤ 2 * N := by linarith only [hs_le_N, ht_nonneg]
    have h1 : s * (1 + ε) - (N - t) * (1 - ε) ≤ (s + t - N) + 2 * ε * N := by
      nlinarith only [haux, hε0]
    have h2 : (s * (1 + ε) - (N - t) * (1 - ε)) * (ρ * N) ≤
        ((s + t - N) + 2 * ε * N) * (ρ * N) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith only [hsum_S_ub, hsum_cT_lb, h2]
  have hLHS_q : ρ * N * ((s + t - N) + 2 * ε * N) ≤
      ((q : ℝ) * ν ^ 2 / 3) * N * ((s + t - N) + 2 * ε * N) := by
    have hpos_fac : 0 ≤ N * ((s + t - N) + 2 * ε * N) := by positivity
    have hrew1 : ρ * N * ((s + t - N) + 2 * ε * N) = ρ * (N * ((s + t - N) + 2 * ε * N)) := by ring
    have hrew2 : ((q : ℝ) * ν ^ 2 / 3) * N * ((s + t - N) + 2 * ε * N) =
        ((q : ℝ) * ν ^ 2 / 3) * (N * ((s + t - N) + 2 * ε * N)) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_right hρ_le hpos_fac
  have hkey : (ν / 3) * ((s + t - N) + 2 * ε * N) ≤ (s + t - N) + ν * N := by
    have hν_le_1 : ν ≤ 1 := by linarith only [hντ, h100τ, hα1]
    have hν2_le_ν : ν ^ 2 ≤ ν := by nlinarith only [hν0, hν_le_1]
    have h2ε_le_ν : 2 * ε ≤ ν := by linarith only [h100ε, hν2_le_ν, hε0]
    have h1m : 0 ≤ 1 - ν / 3 := by linarith only [hν_le_1]
    have hδ_lb : -(2 * ε * N) ≤ s + t - N := by linarith only [hcase1]
    nlinarith only [h1m, hδ_lb, h2ε_le_ν, hN_pos]
  have hmid : ((q : ℝ) * ν ^ 2 / 3) * N * ((s + t - N) + 2 * ε * N) ≤
      (q : ℝ) * (((s + t - N) + ν * N) * (ν * N)) := by
    have hqνN : 0 ≤ (q : ℝ) * (ν * N) := by positivity
    have hrew1 : ((q : ℝ) * ν ^ 2 / 3) * N * ((s + t - N) + 2 * ε * N) =
        ((q : ℝ) * (ν * N)) * ((ν / 3) * ((s + t - N) + 2 * ε * N)) := by ring
    have hrew2 : (q : ℝ) * (((s + t - N) + ν * N) * (ν * N)) =
        ((q : ℝ) * (ν * N)) * ((s + t - N) + ν * N) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left hkey hqνN
  have hRHS_ge : (q : ℝ) * (((s + t - N) + ν * N) * (ν * N)) ≤
      ((∑ x ∈ S, ∑ y ∈ T, Q x y : ℕ) : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hpair_lb (by positivity)) heQ_ge
  linarith only [hLHS_diff, hLHS_q, hmid, hRHS_ge]

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Flow.L41
