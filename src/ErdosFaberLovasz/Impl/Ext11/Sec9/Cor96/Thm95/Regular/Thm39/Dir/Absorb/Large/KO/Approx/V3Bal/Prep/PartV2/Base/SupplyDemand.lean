import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-!
# Bipartite Multidigraph Supply–Demand Theorem for `V3_BAL_PREP_PART_V2_BASE`

Provides `exists_regular_subMulti_of_cut`: a multidigraph `Q` on `V` contains an
`r`-regular sub-multidigraph `Q* ≤ Q` if and only if for all `S, T ⊆ V`,
`r * S.card ≤ (∑ x ∈ S, ∑ y ∈ T, Q x y) + r * (Finset.univ \ T).card`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.SupplyDemand

open scoped BigOperators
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
    intro j; simp only [Q'', augMulti]; rw [if_pos ⟨j, rfl, rfl⟩]
  have hQ''_bwd : ∀ j : Fin k,
      Q'' (aSeq j.succ) (bSeq j.castSucc) = Q' (aSeq j.succ) (bSeq j.castSucc) - 1 := by
    intro j; simp only [Q'', augMulti]; rw [if_neg]
    · rw [if_pos ⟨j, rfl, rfl⟩]
    · rintro ⟨i, hi1, hi2⟩
      have : j.succ.1 = j.castSucc.1 := congrArg Fin.val ((ha_inj hi1).trans (hb_inj hi2).symm)
      simp at this
  have hQ''_sub : IsSubMulti Q'' Q := by
    intro x y; simp only [Q'', augMulti]
    split_ifs with h1 h2
    · rcases h1 with ⟨j, rfl, rfl⟩; exact Nat.succ_le_of_lt (hfwd j)
    · exact le_trans (Nat.sub_le _ _) (hQ'.1 x y)
    · exact hQ'.1 x y
  have hQ''_mdOut_zero : mdOut Q'' (aSeq 0) = mdOut Q' (aSeq 0) + 1 := by
    simp only [mdOut]
    have hpt : ∀ y : V, Q'' (aSeq 0) y = Q' (aSeq 0) y + if y = bSeq 0 then 1 else 0 := by
      intro y
      by_cases hy : y = bSeq 0
      · subst hy; rw [hQ''_fwd 0, if_pos rfl]
      · rw [if_neg hy, add_zero]; simp only [Q'', augMulti]; rw [if_neg, if_neg]
        · rintro ⟨j, hj1, _⟩; exact Fin.succ_ne_zero j (ha_inj hj1).symm
        · rintro ⟨j, hj1, hj2⟩; exact hy (hj2.trans (congrArg bSeq (ha_inj hj1).symm))
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hQ''_mdOut_succ : ∀ j : Fin k, mdOut Q'' (aSeq j.succ) = mdOut Q' (aSeq j.succ) := by
    intro j; simp only [mdOut]
    have hne : bSeq j.succ ≠ bSeq j.castSucc := fun heq => by
      have : j.succ.1 = j.castSucc.1 := congrArg Fin.val (hb_inj heq); simp at this
    have hother : ∀ y : V, y ≠ bSeq j.succ → y ≠ bSeq j.castSucc →
        Q'' (aSeq j.succ) y = Q' (aSeq j.succ) y := by
      intro y hy1 hy2; simp only [Q'', augMulti]; rw [if_neg, if_neg]
      · rintro ⟨i, hi1, hi2⟩
        exact hy2 (hi2.trans (congrArg (fun t : Fin k => bSeq t.castSucc)
          (Fin.succ_injective _ (ha_inj hi1)).symm))
      · rintro ⟨i, hi1, hi2⟩; exact hy1 (hi2.trans (congrArg bSeq (ha_inj hi1).symm))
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
      rw [Finset.mem_erase, Finset.mem_erase] at hy
      exact hother y hy.2.1 hy.1
    have hpos := hbwd j; have hf := hQ''_fwd j.succ; have hb' := hQ''_bwd j
    dsimp only at h1 h2 h3 h4; omega
  have hQ''_mdOut_other : ∀ x : V, (∀ j : Fin (k + 1), x ≠ aSeq j) →
      mdOut Q'' x = mdOut Q' x := by
    intro x hx; refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Q'', augMulti]; rw [if_neg, if_neg]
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
    · push_neg at hx; rw [hQ''_mdOut_other x hx]; exact hQ'.2.1 x
  have hQ''_mdIn_last : mdIn Q'' (bSeq (Fin.last k)) = mdIn Q' (bSeq (Fin.last k)) + 1 := by
    simp only [mdIn]
    have hpt : ∀ x : V, Q'' x (bSeq (Fin.last k)) =
        Q' x (bSeq (Fin.last k)) + if x = aSeq (Fin.last k) then 1 else 0 := by
      intro x
      by_cases hx : x = aSeq (Fin.last k)
      · subst hx; rw [hQ''_fwd (Fin.last k), if_pos rfl]
      · rw [if_neg hx, add_zero]; simp only [Q'', augMulti]; rw [if_neg, if_neg]
        · rintro ⟨j, _, hj2⟩; exact (Fin.castSucc_lt_last j).ne (hb_inj hj2).symm
        · rintro ⟨j, hj1, hj2⟩; exact hx (hj1.trans (congrArg aSeq (hb_inj hj2).symm))
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hQ''_mdIn_cast : ∀ j : Fin k, mdIn Q'' (bSeq j.castSucc) = mdIn Q' (bSeq j.castSucc) := by
    intro j; simp only [mdIn]
    have hne : aSeq j.castSucc ≠ aSeq j.succ := fun heq => by
      have : j.castSucc.1 = j.succ.1 := congrArg Fin.val (ha_inj heq); simp at this
    have hother : ∀ x : V, x ≠ aSeq j.castSucc → x ≠ aSeq j.succ →
        Q'' x (bSeq j.castSucc) = Q' x (bSeq j.castSucc) := by
      intro x hx1 hx2; simp only [Q'', augMulti]; rw [if_neg, if_neg]
      · rintro ⟨i, hi1, hi2⟩
        exact hx2 (hi1.trans (congrArg (fun t : Fin k => aSeq t.succ)
          (Fin.castSucc_injective _ (hb_inj hi2)).symm))
      · rintro ⟨i, hi1, hi2⟩; exact hx1 (hi1.trans (congrArg aSeq (hb_inj hi2).symm))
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
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      exact hother x hx.2.1 hx.1
    have hpos := hbwd j; have hf := hQ''_fwd j.castSucc; have hb' := hQ''_bwd j
    dsimp only at h1 h2 h3 h4; omega
  have hQ''_mdIn_other : ∀ y : V, (∀ j : Fin (k + 1), y ≠ bSeq j) →
      mdIn Q'' y = mdIn Q' y := by
    intro y hy; refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Q'', augMulti]; rw [if_neg, if_neg]
    · rintro ⟨j, _, hj⟩; exact hy j.castSucc hj
    · rintro ⟨j, _, hj⟩; exact hy j hj
  have hQ''_mdIn : ∀ y : V, mdIn Q'' y ≤ g y := by
    intro y
    by_cases hy : ∃ j : Fin (k + 1), y = bSeq j
    · rcases hy with ⟨j, rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [hQ''_mdIn_last, hblast]; exact Nat.succ_le_of_lt hlt_g
      · rw [hQ''_mdIn_cast i]; exact hQ'.2.2 (bSeq i.castSucc)
    · push_neg at hy; rw [hQ''_mdIn_other y hy]; exact hQ'.2.2 y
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
        · push_neg at hx; exact hQ''_mdOut_other x hx
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hle := hmax Q'' ⟨hQ''_sub, hQ''_mdOut, hQ''_mdIn⟩
  omega

/-- Bipartite multidigraph supply–demand theorem (Gale–Ryser / max-flow min-cut). -/
theorem exists_subMulti_of_cut (Q : MultiDigraph V) (f g : V → ℕ)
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
      have hTB : Finset.univ \ T = B := by ext y; simp [T]
      rw [hTB]
      have h1 : ∑ a ∈ S, mdOut Q' a =
          (∑ a ∈ S, ∑ y ∈ T, Q' a y) + (∑ a ∈ S, ∑ y ∈ B, Q' a y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [mdOut]
        have hdisj : Disjoint T B := by
          rw [Finset.disjoint_left]
          intro y hyT hyB; exact (Finset.mem_sdiff.mp hyT).2 hyB
        have hunion : T ∪ B = Finset.univ := by ext y; simp [T, em]
        rw [← Finset.sum_union hdisj, hunion]
      rw [h1]
      congr 1
      · refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun y hy => hST_eq a ha y hy
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [← hB_sat y hy]
        simp only [mdIn]
        refine Finset.sum_subset (f := fun a => Q' a y) (Finset.subset_univ S) ?_
        intro a _ haS; exact hSB_zero a haS y hy
    have hcut_ST := hcut S T
    omega
  refine ⟨Q', hQ'.1, ?_, ?_⟩
  · intro x
    have hle : ∀ a ∈ (Finset.univ : Finset V), mdOut Q' a ≤ f a := fun a _ => hQ'.2.1 a
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hfull x (Finset.mem_univ x)
  · intro y
    have hle : ∀ b ∈ (Finset.univ : Finset V), mdIn Q' b ≤ g b := fun b _ => hQ'.2.2 b
    have hfull_in : ∑ b : V, mdIn Q' b = ∑ b : V, g b := by
      rw [sum_mdIn_eq_totalWeight, hfull]; exact hsum
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hfull_in y (Finset.mem_univ y)

/-- Specialization to an `r`-regular sub-multidigraph `Q* ≤ Q`. -/
theorem exists_regular_subMulti_of_cut (Q : MultiDigraph V) (r : ℕ)
    (hcut : ∀ S T : Finset V,
      Fintype.card V < S.card + T.card →
      r * (S.card + T.card - Fintype.card V) ≤ ∑ x ∈ S, ∑ y ∈ T, Q x y) :
    ∃ Q' : MultiDigraph V,
      IsSubMulti Q' Q ∧
      (∀ x : V, mdOut Q' x = r ∧ mdIn Q' x = r) := by
  obtain ⟨Q', hsub, hout, hin⟩ := exists_subMulti_of_cut Q (fun _ => r) (fun _ => r) rfl (by
    intro S T
    simp only [Finset.sum_const, smul_eq_mul, Finset.card_sdiff (Finset.subset_univ T),
      Finset.card_univ]
    have hTle : T.card ≤ Fintype.card V := Finset.card_le_univ T
    by_cases hgt : Fintype.card V < S.card + T.card
    · have hc := hcut S T hgt
      have hsub_eq : S.card * r = (S.card + T.card - Fintype.card V) * r +
          (Fintype.card V - T.card) * r := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [hsub_eq, mul_comm (S.card + T.card - Fintype.card V) r]
      exact Nat.add_le_add_right hc _
    · have hle : S.card ≤ Fintype.card V - T.card := by omega
      calc S.card * r ≤ (Fintype.card V - T.card) * r := Nat.mul_le_mul_right r hle
        _ ≤ (∑ x ∈ S, ∑ y ∈ T, Q x y) + (Fintype.card V - T.card) * r := Nat.le_add_left _ _)
  exact ⟨Q', hsub, fun x => ⟨hout x, hin x⟩⟩

end SupplyDemand

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.SupplyDemand
