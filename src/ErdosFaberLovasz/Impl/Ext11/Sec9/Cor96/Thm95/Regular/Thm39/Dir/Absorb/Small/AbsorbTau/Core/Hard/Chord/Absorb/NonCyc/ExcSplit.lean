import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc.DyadicSplit

/-!
# Balanced 2-splitting and recursive dyadic decomposition of `Be` (`EFL_HC_S9_ABSORB_NONCYC`)

Combines `exists_euler_orientation` (`EulerSplit.lean`) and `exists_hierarchical_pairing`
(`DyadicSplit.lean`) to prove:
1. `exists_balanced_two_split`: exact halving on `V0` with `≤ (d + 1) / 2` halving on
   every `v ∉ V0` and every cluster `Vc c`.
2. `exists_dyadic_exc_split`: `t`-level recursive dyadic split of `Be` into `2^t`
   pairwise arc-disjoint acyclic `FullException` layers satisfying `hE_dyadic` and
   per-cluster degree bounds.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux

section TwoSplit

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma card_filter_eq_sum_pairs {α : Type*} [DecidableEq α]
    (P : List (α × α)) (H : Finset α) (pred : α → Prop) [DecidablePred pred]
    (hP_nodup : (P.flatMap (fun p => [p.1, p.2])).Nodup)
    (hP_cov : ∀ x : α, x ∈ H ↔ x ∈ P.flatMap (fun p => [p.1, p.2])) :
    (H.filter pred).card =
      ∑ i : Fin P.length,
        ((if pred (P[i.1]'i.2).1 then 1 else 0) + (if pred (P[i.1]'i.2).2 then 1 else 0)) := by
  classical
  have hmem_iff : ∀ x, x ∈ H.filter pred ↔
      x ∈ (P.flatMap (fun p => [p.1, p.2])).filter (fun a => decide (pred a)) := by
    intro x; simp [Finset.mem_filter, List.mem_filter, hP_cov]
  have hnod : ((P.flatMap (fun p => [p.1, p.2])).filter (fun a => decide (pred a))).Nodup :=
    hP_nodup.filter _
  have hcard : (H.filter pred).card =
      ((P.flatMap (fun p => [p.1, p.2])).filter (fun a => decide (pred a))).length := by
    rw [← List.toFinset_card_of_nodup hnod]
    congr 1; ext x; simp [hmem_iff]
  rw [hcard]
  have hlen : ∀ (L : List (α × α)),
      ((L.flatMap (fun p => [p.1, p.2])).filter (fun a => decide (pred a))).length =
      ∑ i : Fin L.length,
        ((if pred (L[i.1]'i.2).1 then 1 else 0) + (if pred (L[i.1]'i.2).2 then 1 else 0)) := by
    intro L
    induction L with
    | nil => simp
    | cons p t ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append, ih]
      simp only [List.length_cons, Fin.sum_univ_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      congr 1
      by_cases h1 : pred p.1 <;> by_cases h2 : pred p.2 <;> simp [h1, h2]
  exact hlen P

/-- Given a pairing `P` of `H` and a choice `dir : Fin P.length → Bool` picking one element
of each pair into `H0` and the other into `H1`, if at most 1 pair crosses `key = c`, then
the count of `key = c` in `H0` (and `H1`) is at most `(count in H + 1) / 2`. -/
private lemma pair_color_fiber_bound {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (P : List (α × α)) (H : Finset α) (dir : Fin P.length → Bool)
    (key : α → γ) (c : γ)
    (hP_nodup : (P.flatMap (fun p => [p.1, p.2])).Nodup)
    (hP_cov : ∀ x : α, x ∈ H ↔ x ∈ P.flatMap (fun p => [p.1, p.2]))
    (hcross : (P.filter (fun p => decide ((key p.1 = c ∧ key p.2 ≠ c) ∨
      (key p.1 ≠ c ∧ key p.2 = c)))).length ≤ 1) :
    let pick0 : Fin P.length → α := fun i => if dir i then (P[i.1]'i.2).1 else (P[i.1]'i.2).2
    let pick1 : Fin P.length → α := fun i => if dir i then (P[i.1]'i.2).2 else (P[i.1]'i.2).1
    let H0 : Finset α := Finset.univ.image pick0
    let H1 : Finset α := Finset.univ.image pick1
    (H0.filter (fun x => key x = c)).card ≤ ((H.filter (fun x => key x = c)).card + 1) / 2 ∧
    (H1.filter (fun x => key x = c)).card ≤ ((H.filter (fun x => key x = c)).card + 1) / 2 := by
  classical
  intro pick0 pick1 H0 H1
  have h0_le : (H0.filter (fun x => key x = c)).card ≤
      ∑ i : Fin P.length, (if key (pick0 i) = c then 1 else 0) := by
    have hsub : H0.filter (fun x => key x = c) ⊆
        (Finset.univ.filter (fun i : Fin P.length => key (pick0 i) = c)).image pick0 := by
      intro x hx
      obtain ⟨hxH0, hxc⟩ := Finset.mem_filter.1 hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hxH0
      exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxc⟩, rfl⟩
    calc (H0.filter (fun x => key x = c)).card
        ≤ ((Finset.univ.filter (fun i : Fin P.length => key (pick0 i) = c)).image pick0).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun i : Fin P.length => key (pick0 i) = c)).card :=
          Finset.card_image_le
      _ = ∑ i : Fin P.length, (if key (pick0 i) = c then 1 else 0) := by rw [Finset.card_filter]
  have h1_le : (H1.filter (fun x => key x = c)).card ≤
      ∑ i : Fin P.length, (if key (pick1 i) = c then 1 else 0) := by
    have hsub : H1.filter (fun x => key x = c) ⊆
        (Finset.univ.filter (fun i : Fin P.length => key (pick1 i) = c)).image pick1 := by
      intro x hx
      obtain ⟨hxH1, hxc⟩ := Finset.mem_filter.1 hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hxH1
      exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxc⟩, rfl⟩
    calc (H1.filter (fun x => key x = c)).card
        ≤ ((Finset.univ.filter (fun i : Fin P.length => key (pick1 i) = c)).image pick1).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun i : Fin P.length => key (pick1 i) = c)).card :=
          Finset.card_image_le
      _ = ∑ i : Fin P.length, (if key (pick1 i) = c then 1 else 0) := by rw [Finset.card_filter]
  have htot : (H.filter (fun x => key x = c)).card =
      ∑ i : Fin P.length, ((if key (pick0 i) = c then 1 else 0) +
        (if key (pick1 i) = c then 1 else 0)) := by
    rw [card_filter_eq_sum_pairs P H (fun x => key x = c) hP_nodup hP_cov]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : dir i <;> simp [pick0, pick1, h, add_comm]
  have hcross_sum :
      (∑ i : Fin P.length, if (key (P[i.1]'i.2).1 = c ∧ key (P[i.1]'i.2).2 ≠ c) ∨
        (key (P[i.1]'i.2).1 ≠ c ∧ key (P[i.1]'i.2).2 = c) then 1 else 0) ≤ 1 := by
    have heq : ∀ (L : List (α × α)) (q : α × α → Bool),
        (L.filter q).length = ∑ i : Fin L.length, if q (L[i.1]'i.2) = true then 1 else 0 := by
      intro L q
      induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.filter_cons, List.length_cons, Fin.sum_univ_succ,
          List.getElem_cons_zero, List.getElem_cons_succ]
        cases hq : q a <;> simp [hq, ih, add_comm]
    have := heq P (fun p => decide ((key p.1 = c ∧ key p.2 ≠ c) ∨ (key p.1 ≠ c ∧ key p.2 = c)))
    simpa [decide_eq_true_eq] using this.symm.le.trans hcross
  -- Pointwise: `2 * a_i ≤ (a_i + b_i) + cross_i` and `2 * b_i ≤ (a_i + b_i) + cross_i`.
  have hpw0 : ∀ i : Fin P.length,
      2 * (if key (pick0 i) = c then 1 else 0) ≤
        ((if key (pick0 i) = c then 1 else 0) + (if key (pick1 i) = c then 1 else 0)) +
        (if (key (P[i.1]'i.2).1 = c ∧ key (P[i.1]'i.2).2 ≠ c) ∨
          (key (P[i.1]'i.2).1 ≠ c ∧ key (P[i.1]'i.2).2 = c) then 1 else 0) := by
    intro i
    cases hd : dir i <;> by_cases h1 : key (P[i.1]'i.2).1 = c <;>
      by_cases h2 : key (P[i.1]'i.2).2 = c <;> simp [pick0, pick1, hd, h1, h2]
  have hpw1 : ∀ i : Fin P.length,
      2 * (if key (pick1 i) = c then 1 else 0) ≤
        ((if key (pick0 i) = c then 1 else 0) + (if key (pick1 i) = c then 1 else 0)) +
        (if (key (P[i.1]'i.2).1 = c ∧ key (P[i.1]'i.2).2 ≠ c) ∨
          (key (P[i.1]'i.2).1 ≠ c ∧ key (P[i.1]'i.2).2 = c) then 1 else 0) := by
    intro i
    cases hd : dir i <;> by_cases h1 : key (P[i.1]'i.2).1 = c <;>
      by_cases h2 : key (P[i.1]'i.2).2 = c <;> simp [pick0, pick1, hd, h1, h2]
  have hsum0 : 2 * (H0.filter (fun x => key x = c)).card ≤
      (H.filter (fun x => key x = c)).card + 1 := by
    calc 2 * (H0.filter (fun x => key x = c)).card
        ≤ 2 * ∑ i : Fin P.length, (if key (pick0 i) = c then 1 else 0) :=
          Nat.mul_le_mul_left 2 h0_le
      _ = ∑ i : Fin P.length, 2 * (if key (pick0 i) = c then 1 else 0) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin P.length, (((if key (pick0 i) = c then 1 else 0) +
            (if key (pick1 i) = c then 1 else 0)) +
            (if (key (P[i.1]'i.2).1 = c ∧ key (P[i.1]'i.2).2 ≠ c) ∨
              (key (P[i.1]'i.2).1 ≠ c ∧ key (P[i.1]'i.2).2 = c) then 1 else 0)) :=
          Finset.sum_le_sum (fun i _ => hpw0 i)
      _ = (H.filter (fun x => key x = c)).card +
          ∑ i : Fin P.length, (if (key (P[i.1]'i.2).1 = c ∧ key (P[i.1]'i.2).2 ≠ c) ∨
            (key (P[i.1]'i.2).1 ≠ c ∧ key (P[i.1]'i.2).2 = c) then 1 else 0) := by
          rw [Finset.sum_add_distrib, htot]
      _ ≤ (H.filter (fun x => key x = c)).card + 1 := Nat.add_le_add_left hcross_sum _
  have hsum1 : 2 * (H1.filter (fun x => key x = c)).card ≤
      (H.filter (fun x => key x = c)).card + 1 := by
    calc 2 * (H1.filter (fun x => key x = c)).card
        ≤ 2 * ∑ i : Fin P.length, (if key (pick1 i) = c then 1 else 0) :=
          Nat.mul_le_mul_left 2 h1_le
      _ = ∑ i : Fin P.length, 2 * (if key (pick1 i) = c then 1 else 0) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin P.length, (((if key (pick0 i) = c then 1 else 0) +
            (if key (pick1 i) = c then 1 else 0)) +
            (if (key (P[i.1]'i.2).1 = c ∧ key (P[i.1]'i.2).2 ≠ c) ∨
              (key (P[i.1]'i.2).1 ≠ c ∧ key (P[i.1]'i.2).2 = c) then 1 else 0)) :=
          Finset.sum_le_sum (fun i _ => hpw1 i)
      _ = (H.filter (fun x => key x = c)).card +
          ∑ i : Fin P.length, (if (key (P[i.1]'i.2).1 = c ∧ key (P[i.1]'i.2).2 ≠ c) ∨
            (key (P[i.1]'i.2).1 ≠ c ∧ key (P[i.1]'i.2).2 = c) then 1 else 0) := by
          rw [Finset.sum_add_distrib, htot]
      _ ≤ (H.filter (fun x => key x = c)).card + 1 := Nat.add_le_add_left hcross_sum _
  exact ⟨by omega, by omega⟩

/-- **Balanced 2-splitting**: splits any bipartite arc set `H` between `V0` and `V \ V0`
with even `V0`-degrees `2 * k` into disjoint `H0 ∪ H1 = H` halving all `V0`-degrees
exactly and halving (`≤ (d + 1) / 2`) every `v ∉ V0` total degree and every cluster
`Vc c` total degree. -/
theorem exists_balanced_two_split {L : ℕ}
    (V0 : Finset V) (Vc : Fin L → Finset V)
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (H : Finset (V × V)) (k : ℕ)
    (hcross : ∀ a ∈ H, (a.1 ∈ V0 ∧ a.2 ∉ V0) ∨ (a.1 ∉ V0 ∧ a.2 ∈ V0))
    (hdeg : ∀ x ∈ V0, dOut H x = 2 * k ∧ dIn H x = 2 * k) :
    ∃ H0 H1 : Finset (V × V),
      Disjoint H0 H1 ∧ H0 ∪ H1 = H ∧
      (∀ x ∈ V0, dOut H0 x = k ∧ dIn H0 x = k ∧ dOut H1 x = k ∧ dIn H1 x = k) ∧
      (∀ v : V, v ∉ V0 →
        dOut H0 v + dIn H0 v ≤ (dOut H v + dIn H v + 1) / 2 ∧
        dOut H1 v + dIn H1 v ≤ (dOut H v + dIn H v + 1) / 2) ∧
      (∀ c : Fin L,
        clusterOut Vc H0 c + clusterIn Vc H0 c ≤
          (clusterOut Vc H c + clusterIn Vc H c + 1) / 2 ∧
        clusterOut Vc H1 c + clusterIn Vc H1 c ≤
          (clusterOut Vc H c + clusterIn Vc H c + 1) / 2) := by
  classical
  let leftEnd : V × V → V ⊕ V := fun a => if a.1 ∈ V0 then Sum.inl a.1 else Sum.inr a.2
  let rightEnd : V × V → V := fun a => if a.1 ∈ V0 then a.2 else a.1
  let clusOf : V → Option (Fin L) := fun v => (Finset.univ.filter (fun c : Fin L => v ∈ Vc c)).toList.head?
  have hclusOf_eq : ∀ (c : Fin L) (v : V), v ∈ Vc c ↔ clusOf v = some c := by
    intro c v
    constructor
    · intro hv
      have hfilt : Finset.univ.filter (fun c' : Fin L => v ∈ Vc c') = {c} := by
        ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hv'; by_contra hne
          exact Finset.disjoint_left.1 (hVc_disj c' c hne) hv' hv
        · rintro rfl; exact hv
      simp [clusOf, hfilt]
    · intro h
      obtain ⟨tail, htail⟩ := List.head?_eq_some_iff.1 h
      have hmem : c ∈ (Finset.univ.filter (fun c' : Fin L => v ∈ Vc c')).toList := by
        rw [htail]; simp
      exact (Finset.mem_filter.1 (Finset.mem_toList.1 hmem)).2
  -- Show `H.card` is even: `H.card = ∑_{x ∈ V0} (dOut H x + dIn H x)`.
  have hHcard_even : Even H.card := by
    have hHpart : H.card = ∑ x ∈ V0, (dOut H x + dIn H x) := by
      have hdisj : Disjoint (H.filter (fun a => a.1 ∈ V0)) (H.filter (fun a => a.2 ∈ V0)) := by
        rw [Finset.disjoint_left]
        intro a h1 h2
        rcases hcross a (Finset.mem_filter.1 h1).1 with ⟨_, hnot⟩ | ⟨hnot, _⟩
        · exact hnot (Finset.mem_filter.1 h2).2
        · exact hnot (Finset.mem_filter.1 h1).2
      have hunion : H = H.filter (fun a => a.1 ∈ V0) ∪ H.filter (fun a => a.2 ∈ V0) := by
        ext a; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro ha; rcases hcross a ha with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl ⟨ha, h1⟩
          · exact Or.inr ⟨ha, h2⟩
        · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
      have h1 : (H.filter (fun a => a.1 ∈ V0)).card = ∑ x ∈ V0, dOut H x := by
        have hbi : H.filter (fun a => a.1 ∈ V0) = V0.biUnion (fun x => H.filter (fun a => a.1 = x)) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun ⟨ha, hx⟩ => ⟨a.1, hx, ha, rfl⟩, fun ⟨x, hx, ha, h⟩ => ⟨ha, h ▸ hx⟩⟩
        rw [hbi, Finset.card_biUnion]
        · rfl
        · intro x _ y _ hxy; rw [Finset.disjoint_left]; intro a ha hb
          exact hxy ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
      have h2 : (H.filter (fun a => a.2 ∈ V0)).card = ∑ x ∈ V0, dIn H x := by
        have hbi : H.filter (fun a => a.2 ∈ V0) = V0.biUnion (fun x => H.filter (fun a => a.2 = x)) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun ⟨ha, hx⟩ => ⟨a.2, hx, ha, rfl⟩, fun ⟨x, hx, ha, h⟩ => ⟨ha, h ▸ hx⟩⟩
        rw [hbi, Finset.card_biUnion]
        · rfl
        · intro x _ y _ hxy; rw [Finset.disjoint_left]; intro a ha hb
          exact hxy ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
      calc H.card = (H.filter (fun a => a.1 ∈ V0) ∪ H.filter (fun a => a.2 ∈ V0)).card := by
            rw [← hunion]
        _ = (H.filter (fun a => a.1 ∈ V0)).card + (H.filter (fun a => a.2 ∈ V0)).card :=
            Finset.card_union_of_disjoint hdisj
        _ = ∑ x ∈ V0, (dOut H x + dIn H x) := by rw [h1, h2, Finset.sum_add_distrib]
    rw [hHpart]
    have hsum : ∑ x ∈ V0, (dOut H x + dIn H x) = V0.card * (4 * k) := by
      calc ∑ x ∈ V0, (dOut H x + dIn H x)
          = ∑ _x ∈ V0, (4 * k) := Finset.sum_congr rfl fun x hx => by
            have := hdeg x hx; omega
        _ = V0.card * (4 * k) := by rw [Finset.sum_const, smul_eq_mul]
    rw [hsum]; exact ⟨V0.card * (2 * k), by ring⟩
  -- Hierarchical pairing on `H` by `rightEnd` then `clusOf ∘ rightEnd`.
  obtain ⟨P, hP_nodup, hP_cov, hcross1, hcross2⟩ :=
    exists_hierarchical_pairing H hHcard_even rightEnd (fun a => clusOf (rightEnd a))
      (fun x y h => congrArg clusOf h)
  -- Build undirected multigraph on `V ⊕ V` with edges `(leftEnd p.1, leftEnd p.2)`.
  let edge : Fin P.length → (V ⊕ V) × (V ⊕ V) :=
    fun i => (leftEnd (P[i.1]'i.2).1, leftEnd (P[i.1]'i.2).2)
  have hundir_eq : ∀ u : V ⊕ V, undirDeg edge Finset.univ u = (H.filter (fun a => leftEnd a = u)).card := by
    intro u
    rw [card_filter_eq_sum_pairs P H (fun a => leftEnd a = u) hP_nodup hP_cov]
    unfold undirDeg
    simp only [Finset.card_filter, Finset.sum_add_distrib, edge]
  have heven_u : ∀ u : V ⊕ V, Even (undirDeg edge Finset.univ u) := by
    intro u
    rw [hundir_eq u]
    cases u with
    | inl x =>
      by_cases hx : x ∈ V0
      · have hfilt : H.filter (fun a => leftEnd a = Sum.inl x) = H.filter (fun a => a.1 = x) := by
          ext a; simp only [Finset.mem_filter, leftEnd]
          constructor
          · rintro ⟨ha, h⟩
            by_cases h1 : a.1 ∈ V0
            · simp only [h1, ↓reduceIte, Sum.inl.injEq] at h; exact ⟨ha, h⟩
            · simp only [h1, ↓reduceIte] at h; exact absurd h (by simp)
          · rintro ⟨ha, rfl⟩; exact ⟨ha, by simp [hx]⟩
        rw [hfilt]; exact ⟨k, by have := (hdeg x hx).1; unfold dOut at this; omega⟩
      · have hfilt : H.filter (fun a => leftEnd a = Sum.inl x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro a ha h
          by_cases h1 : a.1 ∈ V0
          · simp only [leftEnd, h1, ↓reduceIte, Sum.inl.injEq] at h; exact hx (h ▸ h1)
          · simp only [leftEnd, h1, ↓reduceIte] at h; exact absurd h (by simp)
        rw [hfilt, Finset.card_empty]; exact even_zero
    | inr x =>
      by_cases hx : x ∈ V0
      · have hfilt : H.filter (fun a => leftEnd a = Sum.inr x) = H.filter (fun a => a.2 = x) := by
          ext a; simp only [Finset.mem_filter, leftEnd]
          constructor
          · rintro ⟨ha, h⟩
            by_cases h1 : a.1 ∈ V0
            · simp only [h1, ↓reduceIte] at h; exact absurd h (by simp)
            · simp only [h1, ↓reduceIte, Sum.inr.injEq] at h; exact ⟨ha, h⟩
          · rintro ⟨ha, rfl⟩
            have h1 : a.1 ∉ V0 := by
              rcases hcross a ha with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact absurd hx h2
              · exact h1
            exact ⟨ha, by simp [h1]⟩
        rw [hfilt]; exact ⟨k, by have := (hdeg x hx).2; unfold dIn at this; omega⟩
      · have hfilt : H.filter (fun a => leftEnd a = Sum.inr x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro a ha h
          by_cases h1 : a.1 ∈ V0
          · simp only [leftEnd, h1, ↓reduceIte] at h; exact absurd h (by simp)
          · simp only [leftEnd, h1, ↓reduceIte, Sum.inr.injEq] at h
            rcases hcross a ha with ⟨h1', _⟩ | ⟨_, h2'⟩
            · exact h1 h1'
            · exact hx (h ▸ h2')
        rw [hfilt, Finset.card_empty]; exact even_zero
  obtain ⟨dir, hdir_bal⟩ := exists_euler_orientation edge Finset.univ heven_u
  let pick0 : Fin P.length → V × V := fun i => if dir i then (P[i.1]'i.2).1 else (P[i.1]'i.2).2
  let pick1 : Fin P.length → V × V := fun i => if dir i then (P[i.1]'i.2).2 else (P[i.1]'i.2).1
  let H0 : Finset (V × V) := Finset.univ.image pick0
  let H1 : Finset (V × V) := Finset.univ.image pick1
  -- Injectivity and disjointness of `pick0` and `pick1` from `hP_nodup`:
  have hflat_len : ∀ (L : List ((V × V) × (V × V))),
      (L.flatMap (fun p => [p.1, p.2])).length = 2 * L.length := by
    intro L; induction L with
    | nil => simp
    | cons _ t ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]; omega
  have hflat_idx : ∀ (L : List ((V × V) × (V × V))) (i : Fin L.length) (b : Bool),
      (L.flatMap (fun p => [p.1, p.2]))[2 * i.1 + (if b then 0 else 1)]'(by
        rw [hflat_len L]; cases b <;> simp <;> omega) =
      (if b then (L[i.1]'i.2).1 else (L[i.1]'i.2).2) := by
    intro L
    induction L with
    | nil => intro i; exact Fin.elim0 i
    | cons p t ih =>
      intro i b
      rcases i with ⟨i, hi⟩
      cases i with
      | zero => cases b <;> simp [List.flatMap_cons]
      | succ j =>
        have hj : j < t.length := by simpa using hi
        have hrec := ih ⟨j, hj⟩ b
        cases b <;> simpa [List.flatMap_cons, Nat.mul_succ, Nat.add_assoc] using hrec
  have hpick_inj_disj :
      Function.Injective pick0 ∧ Function.Injective pick1 ∧
      (∀ i j : Fin P.length, pick0 i ≠ pick1 j) := by
    rw [List.nodup_iff_injective_getElem] at hP_nodup
    have hlt : ∀ (i : Fin P.length) (b : Bool),
        2 * i.1 + (if b then 0 else 1) < (P.flatMap (fun p => [p.1, p.2])).length := by
      intro i b; rw [hflat_len P]; cases b <;> simp <;> omega
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      have h1 : (P.flatMap (fun p => [p.1, p.2]))[2 * i.1 + if dir i then 0 else 1]'(hlt i (dir i)) =
          (P.flatMap (fun p => [p.1, p.2]))[2 * j.1 + if dir j then 0 else 1]'(hlt j (dir j)) := by
        rw [hflat_idx P i (dir i), hflat_idx P j (dir j)]; exact hij
      have h2 := congrArg Fin.val (hP_nodup (a₁ := ⟨_, hlt i (dir i)⟩) (a₂ := ⟨_, hlt j (dir j)⟩) h1)
      dsimp only at h2
      ext; cases hi : dir i <;> cases hj : dir j <;> simp [hi, hj] at h2 <;> omega
    · intro i j hij
      have h1 : (P.flatMap (fun p => [p.1, p.2]))[2 * i.1 + if !dir i then 0 else 1]'(hlt i (!dir i)) =
          (P.flatMap (fun p => [p.1, p.2]))[2 * j.1 + if !dir j then 0 else 1]'(hlt j (!dir j)) := by
        rw [hflat_idx P i (!dir i), hflat_idx P j (!dir j)]
        cases hi : dir i <;> cases hj : dir j <;> simpa [pick1, hi, hj] using hij
      have h2 := congrArg Fin.val (hP_nodup (a₁ := ⟨_, hlt i (!dir i)⟩) (a₂ := ⟨_, hlt j (!dir j)⟩) h1)
      dsimp only at h2
      ext; cases hi : dir i <;> cases hj : dir j <;> simp [hi, hj] at h2 <;> omega
    · intro i j hij
      have h1 : (P.flatMap (fun p => [p.1, p.2]))[2 * i.1 + if dir i then 0 else 1]'(hlt i (dir i)) =
          (P.flatMap (fun p => [p.1, p.2]))[2 * j.1 + if !dir j then 0 else 1]'(hlt j (!dir j)) := by
        rw [hflat_idx P i (dir i), hflat_idx P j (!dir j)]
        cases hj : dir j <;> simpa [pick0, pick1, hj] using hij
      have h2 := congrArg Fin.val (hP_nodup (a₁ := ⟨_, hlt i (dir i)⟩) (a₂ := ⟨_, hlt j (!dir j)⟩) h1)
      dsimp only at h2
      cases hi : dir i <;> cases hj : dir j <;> simp [hi, hj] at h2
      · omega
      · have hij' : i = j := Fin.ext (by omega)
        subst hij'; rw [hi] at hj; cases hj
      · have hij' : i = j := Fin.ext (by omega)
        subst hij'; rw [hi] at hj; cases hj
      · omega
  have hdisj : Disjoint H0 H1 := by
    rw [Finset.disjoint_left]
    intro a ha0 ha1
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha0
    obtain ⟨j, _, h⟩ := Finset.mem_image.1 ha1
    exact hpick_inj_disj.2.2 i j h.symm
  have hunion : H0 ∪ H1 = H := by
    ext a
    rw [Finset.mem_union, hP_cov a, List.mem_flatMap]
    constructor
    · rintro (ha | ha)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
        refine ⟨P[i.1]'i.2, List.getElem_mem i.2, ?_⟩
        cases h : dir i <;> simp [pick0, h]
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
        refine ⟨P[i.1]'i.2, List.getElem_mem i.2, ?_⟩
        cases h : dir i <;> simp [pick1, h]
    · rintro ⟨p, hp, hap⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hap
      rcases hap with rfl | rfl <;> cases h : dir ⟨i, hi⟩
      · exact Or.inr (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, by simp [pick1, h]⟩)
      · exact Or.inl (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, by simp [pick0, h]⟩)
      · exact Or.inl (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, by simp [pick0, h]⟩)
      · exact Or.inr (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, by simp [pick1, h]⟩)
  have hH0_sub : H0 ⊆ H := by rw [← hunion]; exact Finset.subset_union_left
  have hH1_sub : H1 ⊆ H := by rw [← hunion]; exact Finset.subset_union_right
  -- Exact `V0`-degree halving via `hdir_bal`:
  have hleft_card0 : ∀ u : V ⊕ V, (H0.filter (fun a => leftEnd a = u)).card =
      orientOutDeg edge dir Finset.univ u := by
    intro u
    unfold orientOutDeg
    symm
    refine Finset.card_bij (fun i _ => pick0 i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
      cases h : dir i <;> simpa [pick0, edge, orientEdge, h] using hi
    · intro i _ j _ h; exact hpick_inj_disj.1 h
    · intro a ha
      obtain ⟨ha0, hu⟩ := Finset.mem_filter.1 ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha0
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases h : dir i <;> simpa [pick0, edge, orientEdge, h] using hu
  have hleft_card1 : ∀ u : V ⊕ V, (H1.filter (fun a => leftEnd a = u)).card =
      orientInDeg edge dir Finset.univ u := by
    intro u
    unfold orientInDeg
    symm
    refine Finset.card_bij (fun i _ => pick1 i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
      cases h : dir i <;> simpa [pick1, edge, orientEdge, h] using hi
    · intro i _ j _ h; exact hpick_inj_disj.2.1 h
    · intro a ha
      obtain ⟨ha1, hu⟩ := Finset.mem_filter.1 ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha1
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases h : dir i <;> simpa [pick1, edge, orientEdge, h] using hu
  have hV0_out : ∀ (S : Finset (V × V)), S ⊆ H → ∀ x ∈ V0,
      dOut S x = (S.filter (fun a => leftEnd a = Sum.inl x)).card := by
    intro S hSH x hx
    unfold dOut; congr 1; ext a; simp only [Finset.mem_filter, leftEnd]
    constructor
    · rintro ⟨ha, rfl⟩; exact ⟨ha, by simp [hx]⟩
    · rintro ⟨ha, h⟩
      by_cases h1 : a.1 ∈ V0
      · simp only [h1, ↓reduceIte, Sum.inl.injEq] at h; exact ⟨ha, h⟩
      · simp only [h1, ↓reduceIte] at h; exact absurd h (by simp)
  have hV0_in : ∀ (S : Finset (V × V)), S ⊆ H → ∀ x ∈ V0,
      dIn S x = (S.filter (fun a => leftEnd a = Sum.inr x)).card := by
    intro S hSH x hx
    unfold dIn; congr 1; ext a; simp only [Finset.mem_filter, leftEnd]
    constructor
    · rintro ⟨ha, rfl⟩
      have h1 : a.1 ∉ V0 := by
        rcases hcross a (hSH ha) with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact absurd hx h2
        · exact h1
      exact ⟨ha, by simp [h1]⟩
    · rintro ⟨ha, h⟩
      by_cases h1 : a.1 ∈ V0
      · simp only [h1, ↓reduceIte] at h; exact absurd h (by simp)
      · simp only [h1, ↓reduceIte, Sum.inr.injEq] at h; exact ⟨ha, h⟩
  have hv_deg : ∀ (S : Finset (V × V)), S ⊆ H → ∀ v : V, v ∉ V0 →
      dOut S v + dIn S v = (S.filter (fun a => rightEnd a = v)).card := by
    intro S hSH v hv
    unfold dOut dIn
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, rightEnd]
      constructor
      · rintro (⟨ha, rfl⟩ | ⟨ha, rfl⟩)
        · exact ⟨ha, by simp [hv]⟩
        · have h1 : a.1 ∈ V0 := by
            rcases hcross a (hSH ha) with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h1
            · exact absurd h2 hv
          exact ⟨ha, by simp [h1]⟩
      · rintro ⟨ha, h⟩
        by_cases h1 : a.1 ∈ V0
        · simp only [h1, ↓reduceIte] at h; exact Or.inr ⟨ha, h⟩
        · simp only [h1, ↓reduceIte] at h; exact Or.inl ⟨ha, h⟩
    · rw [Finset.disjoint_left]; intro a h1 h2
      have ha1 := (Finset.mem_filter.1 h1).2
      have ha2 := (Finset.mem_filter.1 h2).2
      rcases hcross a (hSH (Finset.mem_filter.1 h1).1) with ⟨h, _⟩ | ⟨_, h⟩
      · exact hv (ha1 ▸ h)
      · exact hv (ha2 ▸ h)
  have hc_deg : ∀ (S : Finset (V × V)), S ⊆ H → ∀ c : Fin L,
      clusterOut Vc S c + clusterIn Vc S c = (S.filter (fun a => clusOf (rightEnd a) = some c)).card := by
    intro S hSH c
    unfold clusterOut clusterIn
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter, ← hclusOf_eq c, rightEnd]
      constructor
      · rintro (⟨ha, h1⟩ | ⟨ha, h2⟩)
        · have hnot : a.1 ∉ V0 := fun h => Finset.disjoint_left.1 (hV0_disj c) h h1
          exact ⟨ha, by simp [hnot, h1]⟩
        · have hnot : a.2 ∉ V0 := fun h => Finset.disjoint_left.1 (hV0_disj c) h h2
          have h1 : a.1 ∈ V0 := by
            rcases hcross a (hSH ha) with ⟨h1, _⟩ | ⟨_, h2'⟩
            · exact h1
            · exact absurd h2' hnot
          exact ⟨ha, by simp [h1, h2]⟩
      · rintro ⟨ha, h⟩
        by_cases h1 : a.1 ∈ V0
        · simp only [h1, ↓reduceIte] at h; exact Or.inr ⟨ha, h⟩
        · simp only [h1, ↓reduceIte] at h; exact Or.inl ⟨ha, h⟩
    · rw [Finset.disjoint_left]; intro a h1 h2
      have ha1 := (Finset.mem_filter.1 h1).2
      have ha2 := (Finset.mem_filter.1 h2).2
      rcases hcross a (hSH (Finset.mem_filter.1 h1).1) with ⟨h, _⟩ | ⟨_, h⟩
      · exact Finset.disjoint_left.1 (hV0_disj c) h ha1
      · exact Finset.disjoint_left.1 (hV0_disj c) h ha2
  refine ⟨H0, H1, hdisj, hunion, ?_, ?_, ?_⟩
  · intro x hx
    have hsum_out := orientOut_add_orientIn edge dir Finset.univ (Sum.inl x)
    have hbal_out := hdir_bal (Sum.inl x)
    have hund_out := hundir_eq (Sum.inl x)
    have hsum_in := orientOut_add_orientIn edge dir Finset.univ (Sum.inr x)
    have hbal_in := hdir_bal (Sum.inr x)
    have hund_in := hundir_eq (Sum.inr x)
    rw [hV0_out H0 hH0_sub x hx, hV0_in H0 hH0_sub x hx,
        hV0_out H1 hH1_sub x hx, hV0_in H1 hH1_sub x hx,
        hleft_card0, hleft_card0, hleft_card1, hleft_card1]
    have hHout := hV0_out H Finset.Subset.rfl x hx
    have hHin := hV0_in H Finset.Subset.rfl x hx
    have hd := hdeg x hx
    omega
  · intro v hv
    rw [hv_deg H0 hH0_sub v hv, hv_deg H1 hH1_sub v hv, hv_deg H Finset.Subset.rfl v hv]
    exact pair_color_fiber_bound P H dir rightEnd v hP_nodup hP_cov (hcross1 v)
  · intro c
    rw [hc_deg H0 hH0_sub c, hc_deg H1 hH1_sub c, hc_deg H Finset.Subset.rfl c]
    exact pair_color_fiber_bound P H dir (fun a => clusOf (rightEnd a)) (some c)
      hP_nodup hP_cov (hcross2 (some c))

/-- Recursive `t`-step dyadic split of a `2^t`-regular exceptional core `Be` into
`E : Fin (2^t) → Finset (V × V)` with `FullException`, `dOut + dIn ≤ 1`, `hE_dyadic`,
and uniform per-cluster degree bound. -/
theorem exists_dyadic_exc_split {L : ℕ}
    (V0 : Finset V) (Vc : Fin L → Finset V)
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (t : ℕ) (C : ℝ) (Be : Finset (V × V))
    (hcross : ∀ a ∈ Be, (a.1 ∈ V0 ∧ a.2 ∉ V0) ∨ (a.1 ∉ V0 ∧ a.2 ∈ V0))
    (hdeg : ∀ x ∈ V0, dOut Be x = 2 ^ t ∧ dIn Be x = 2 ^ t)
    (hv_bound : ∀ v : V, v ∉ V0 → dOut Be v + dIn Be v ≤ 2 ^ t / 8 + 2 ∧
      (t ≤ 1 → dOut Be v + dIn Be v ≤ 1))
    (hc_bound : ∀ c : Fin L,
      (clusterOut Vc Be c + clusterIn Vc Be c : ℝ) ≤ C * (2 ^ t : ℝ) + 1) :
    ∃ E : Fin (2 ^ t) → Finset (V × V),
      (∀ j1 j2 : Fin (2 ^ t), j1 ≠ j2 → Disjoint (E j1) (E j2)) ∧
      Be = Finset.univ.biUnion E ∧
      (∀ j : Fin (2 ^ t), FullException V0 (E j)) ∧
      (∀ j : Fin (2 ^ t), ∀ v : V, v ∉ V0 → dOut (E j) v + dIn (E j) v ≤ 1) ∧
      (∀ (q b : ℕ), (b + 1) * 2 ^ q ≤ 2 ^ t → ∀ v : V, v ∉ V0 →
        dOut ((Finset.univ.filter (fun j : Fin (2 ^ t) =>
          b * 2 ^ q ≤ j.1 ∧ j.1 < (b + 1) * 2 ^ q)).biUnion E) v +
        dIn ((Finset.univ.filter (fun j : Fin (2 ^ t) =>
          b * 2 ^ q ≤ j.1 ∧ j.1 < (b + 1) * 2 ^ q)).biUnion E) v ≤ 2 ^ q / 8 + 2) ∧
      (∀ j : Fin (2 ^ t), ∀ c : Fin L,
        (clusterOut Vc (E j) c + clusterIn Vc (E j) c : ℝ) ≤ C + 1) := by
  classical
  induction t generalizing Be with
  | zero =>
    let E : Fin (2 ^ 0) → Finset (V × V) := fun _ => Be
    refine ⟨E, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j1 j2 hne
      have h1 : j1.1 = 0 := Nat.lt_one_iff.1 j1.2
      have h2 : j2.1 = 0 := Nat.lt_one_iff.1 j2.2
      exact absurd (Fin.ext (h1.trans h2.symm)) hne
    · ext a; simp [E]
    · intro j
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha; rcases hcross a ha with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      · intro a ha; rcases hcross a ha with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact fun h => h2 h.2
        · exact fun h => h1 h.1
      · intro x hx; exact (hdeg x hx).1
      · intro x hx; exact (hdeg x hx).2
      · intro a ha b hb h1
        have hle : (Be.filter (fun e => e.1 = a.1)).card ≤ 1 := by
          by_cases hV : a.1 ∈ V0
          · rw [show (Be.filter (fun e => e.1 = a.1)).card = dOut Be a.1 from rfl, (hdeg a.1 hV).1]
            simp
          · have := (hv_bound a.1 hV).2 (by omega); unfold dOut at this; omega
        exact Finset.card_le_one.1 hle a (Finset.mem_filter.2 ⟨ha, rfl⟩)
          b (Finset.mem_filter.2 ⟨hb, h1.symm⟩)
      · intro a ha b hb h2
        have hle : (Be.filter (fun e => e.2 = a.2)).card ≤ 1 := by
          by_cases hV : a.2 ∈ V0
          · rw [show (Be.filter (fun e => e.2 = a.2)).card = dIn Be a.2 from rfl, (hdeg a.2 hV).2]
            simp
          · have := (hv_bound a.2 hV).2 (by omega); unfold dIn at this; omega
        exact Finset.card_le_one.1 hle a (Finset.mem_filter.2 ⟨ha, rfl⟩)
          b (Finset.mem_filter.2 ⟨hb, h2.symm⟩)
    · intro j v hv; exact (hv_bound v hv).2 (by omega)
    · intro q b hqb v hv
      have hq0 : q = 0 := by
        by_contra hq
        have : 2 ≤ 2 ^ q := Nat.le_self_pow hq 2
        have : 1 ≤ b + 1 := by omega
        nlinarith
      subst hq0
      have hb0 : b = 0 := by simp at hqb; omega
      subst hb0
      have hbi : (Finset.univ.filter (fun j : Fin (2 ^ 0) => 0 * 2 ^ 0 ≤ j.1 ∧ j.1 < 1 * 2 ^ 0)).biUnion E = Be := by
        ext a; simp [E]
      rw [hbi]; exact (hv_bound v hv).1
    · intro j c; simpa [E] using hc_bound c
  | succ t ih =>
    have hpow2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    have hdeg' : ∀ x ∈ V0, dOut Be x = 2 * 2 ^ t ∧ dIn Be x = 2 * 2 ^ t := by
      intro x hx; simpa [hpow2] using hdeg x hx
    obtain ⟨H0, H1, hdisj01, hunion01, hdeg01, hv01, hc01⟩ :=
      exists_balanced_two_split V0 Vc hVc_disj hV0_disj Be (2 ^ t) hcross hdeg'
    have hH0_sub : H0 ⊆ Be := by rw [← hunion01]; exact Finset.subset_union_left
    have hH1_sub : H1 ⊆ Be := by rw [← hunion01]; exact Finset.subset_union_right
    have hv_step : ∀ (d : ℕ), (d ≤ 2 ^ (t + 1) / 8 + 2 ∧ (t + 1 ≤ 1 → d ≤ 1)) →
        (d + 1) / 2 ≤ 2 ^ t / 8 + 2 ∧ (t ≤ 1 → (d + 1) / 2 ≤ 1) := by
      intro d ⟨hd1, hd2⟩
      constructor
      · rw [hpow2] at hd1; omega
      · intro ht1
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht1 with rfl | rfl
        · have := hd2 (by omega); omega
        · simp at hd1; omega
    have hc_step : ∀ (d : ℕ), (d : ℝ) ≤ C * (2 ^ (t + 1) : ℝ) + 1 →
        (((d + 1) / 2 : ℕ) : ℝ) ≤ C * (2 ^ t : ℝ) + 1 := by
      intro d hd
      have hdiv : (((d + 1) / 2 : ℕ) : ℝ) ≤ ((d : ℝ) + 1) / 2 := by
        have h2 : 2 * ((d + 1) / 2) ≤ d + 1 := Nat.mul_div_le (d + 1) 2
        have h2r : (2 : ℝ) * (((d + 1) / 2 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast h2
        linarith
      have hpow : (2 ^ (t + 1) : ℝ) = 2 * (2 ^ t : ℝ) := by push_cast [pow_succ]; ring
      rw [hpow] at hd; linarith
    obtain ⟨E0, hE0_disj, hE0_eq, hE0_full, hE0_acyc, hE0_dy, hE0_c⟩ :=
      ih H0 (fun a ha => hcross a (hH0_sub ha)) (fun x hx => ⟨(hdeg01 x hx).1, (hdeg01 x hx).2.1⟩)
        (fun v hv => by
          have hs := hv_step (dOut Be v + dIn Be v) (hv_bound v hv)
          have hle := (hv01 v hv).1
          exact ⟨hle.trans hs.1, fun ht1 => hle.trans (hs.2 ht1)⟩)
        (fun c => by
          have hle : ((clusterOut Vc H0 c + clusterIn Vc H0 c : ℕ) : ℝ) ≤
              (((clusterOut Vc Be c + clusterIn Vc Be c + 1) / 2 : ℕ) : ℝ) := by
            exact_mod_cast (hc01 c).1
          simpa [Nat.cast_add] using hle.trans (hc_step _ (by push_cast; exact hc_bound c)))
    obtain ⟨E1, hE1_disj, hE1_eq, hE1_full, hE1_acyc, hE1_dy, hE1_c⟩ :=
      ih H1 (fun a ha => hcross a (hH1_sub ha)) (fun x hx => ⟨(hdeg01 x hx).2.2.1, (hdeg01 x hx).2.2.2⟩)
        (fun v hv => by
          have hs := hv_step (dOut Be v + dIn Be v) (hv_bound v hv)
          have hle := (hv01 v hv).2
          exact ⟨hle.trans hs.1, fun ht1 => hle.trans (hs.2 ht1)⟩)
        (fun c => by
          have hle : ((clusterOut Vc H1 c + clusterIn Vc H1 c : ℕ) : ℝ) ≤
              (((clusterOut Vc Be c + clusterIn Vc Be c + 1) / 2 : ℕ) : ℝ) := by
            exact_mod_cast (hc01 c).2
          simpa [Nat.cast_add] using hle.trans (hc_step _ (by push_cast; exact hc_bound c)))
    let E : Fin (2 ^ (t + 1)) → Finset (V × V) := fun j =>
      if hj : j.1 < 2 ^ t then E0 ⟨j.1, hj⟩ else E1 ⟨j.1 - 2 ^ t, by have := j.2; omega⟩
    have hE0_sub_H0 : ∀ j : Fin (2 ^ t), E0 j ⊆ H0 := fun j => by
      rw [hE0_eq]; exact Finset.subset_biUnion_of_mem E0 (Finset.mem_univ j)
    have hE1_sub_H1 : ∀ j : Fin (2 ^ t), E1 j ⊆ H1 := fun j => by
      rw [hE1_eq]; exact Finset.subset_biUnion_of_mem E1 (Finset.mem_univ j)
    refine ⟨E, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j1 j2 hne
      dsimp only [E]
      by_cases h1 : j1.1 < 2 ^ t <;> by_cases h2 : j2.1 < 2 ^ t
      · simp only [h1, h2, ↓reduceDIte]
        exact hE0_disj _ _ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
      · simp only [h1, h2, ↓reduceDIte]
        exact hdisj01.mono (hE0_sub_H0 _) (hE1_sub_H1 _)
      · simp only [h1, h2, ↓reduceDIte]
        exact hdisj01.symm.mono (hE1_sub_H1 _) (hE0_sub_H0 _)
      · simp only [h1, h2, ↓reduceDIte]
        exact hE1_disj _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    · rw [← hunion01, hE0_eq, hE1_eq]
      ext a
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, E]
      constructor
      · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
        · exact ⟨⟨j.1, by have := j.2; omega⟩, by simp [j.2, hj]⟩
        · exact ⟨⟨j.1 + 2 ^ t, by have := j.2; omega⟩, by
            have hnot : ¬ j.1 + 2 ^ t < 2 ^ t := by omega
            simp [hnot, hj]⟩
      · rintro ⟨j, hj⟩
        by_cases hlt : j.1 < 2 ^ t
        · simp only [hlt, ↓reduceDIte] at hj; exact Or.inl ⟨⟨j.1, hlt⟩, hj⟩
        · simp only [hlt, ↓reduceDIte] at hj
          exact Or.inr ⟨⟨j.1 - 2 ^ t, by have := j.2; omega⟩, hj⟩
    · intro j; dsimp only [E]; split_ifs with hlt
      · exact hE0_full _
      · exact hE1_full _
    · intro j v hv; dsimp only [E]; split_ifs with hlt
      · exact hE0_acyc _ v hv
      · exact hE1_acyc _ v hv
    · intro q b hqb v hv
      by_cases hqt : q = t + 1
      · subst hqt
        have hb0 : b = 0 := by
          have hpos : 0 < 2 ^ (t + 1) := by positivity
          nlinarith
        subst hb0
        have hbi : (Finset.univ.filter (fun j : Fin (2 ^ (t + 1)) =>
            0 * 2 ^ (t + 1) ≤ j.1 ∧ j.1 < 1 * 2 ^ (t + 1))).biUnion E = Be := by
          rw [← hunion01, hE0_eq, hE1_eq]
          ext a
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, zero_mul, Nat.zero_le, one_mul, E]
          constructor
          · rintro ⟨j, _, hj⟩
            by_cases hlt : j.1 < 2 ^ t
            · simp only [hlt, ↓reduceDIte] at hj; exact Or.inl ⟨⟨j.1, hlt⟩, hj⟩
            · simp only [hlt, ↓reduceDIte] at hj
              exact Or.inr ⟨⟨j.1 - 2 ^ t, by have := j.2; omega⟩, hj⟩
          · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
            · exact ⟨⟨j.1, by have := j.2; omega⟩, by have := j.2; omega, by simp [j.2, hj]⟩
            · exact ⟨⟨j.1 + 2 ^ t, by have := j.2; omega⟩, by have := j.2; omega, by
                have hnot : ¬ j.1 + 2 ^ t < 2 ^ t := by omega
                simp [hnot, hj]⟩
        rw [hbi]; exact (hv_bound v hv).1
      · have hqle : q ≤ t := by
          by_contra hgt
          have hpow : 2 ^ (t + 1) < 2 ^ q := Nat.pow_lt_pow_right (by omega) (by omega)
          have h1 : 2 ^ q ≤ (b + 1) * 2 ^ q := by
            calc 2 ^ q = 1 * 2 ^ q := (one_mul _).symm
              _ ≤ (b + 1) * 2 ^ q := Nat.mul_le_mul_right _ (by omega)
          omega
        have hdiv : 2 ^ q ∣ 2 ^ t := Nat.pow_dvd_pow 2 hqle
        obtain ⟨k, hk⟩ := hdiv
        by_cases hleft : (b + 1) * 2 ^ q ≤ 2 ^ t
        · have hbi : (Finset.univ.filter (fun j : Fin (2 ^ (t + 1)) =>
              b * 2 ^ q ≤ j.1 ∧ j.1 < (b + 1) * 2 ^ q)).biUnion E =
            (Finset.univ.filter (fun j : Fin (2 ^ t) =>
              b * 2 ^ q ≤ j.1 ∧ j.1 < (b + 1) * 2 ^ q)).biUnion E0 := by
            ext a
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, E]
            constructor
            · rintro ⟨j, ⟨hlo, hhi⟩, hj⟩
              have hlt : j.1 < 2 ^ t := by omega
              simp only [hlt, ↓reduceDIte] at hj
              exact ⟨⟨j.1, hlt⟩, ⟨hlo, hhi⟩, hj⟩
            · rintro ⟨j, ⟨hlo, hhi⟩, hj⟩
              exact ⟨⟨j.1, by have := j.2; omega⟩, ⟨hlo, hhi⟩, by simp [j.2, hj]⟩
          rw [hbi]; exact hE0_dy q b hleft v hv
        · have hbk : k ≤ b := by
            by_contra hlt; push_neg at hlt
            have : (b + 1) * 2 ^ q ≤ k * 2 ^ q := Nat.mul_le_mul_right _ (by omega)
            rw [mul_comm] at hk; omega
          have hright : (b - k + 1) * 2 ^ q ≤ 2 ^ t := by
            have hbk1 : (b - k + 1) * 2 ^ q + k * 2 ^ q = (b + 1) * 2 ^ q := by
              rw [← add_mul]; congr 1; omega
            rw [mul_comm] at hk; omega
          have hbi : (Finset.univ.filter (fun j : Fin (2 ^ (t + 1)) =>
              b * 2 ^ q ≤ j.1 ∧ j.1 < (b + 1) * 2 ^ q)).biUnion E =
            (Finset.univ.filter (fun j : Fin (2 ^ t) =>
              (b - k) * 2 ^ q ≤ j.1 ∧ j.1 < (b - k + 1) * 2 ^ q)).biUnion E1 := by
            have hk_eq : k * 2 ^ q = 2 ^ t := by rw [mul_comm]; exact hk.symm
            have hbmul : (b - k) * 2 ^ q + 2 ^ t = b * 2 ^ q := by
              rw [← hk_eq, ← add_mul]; congr 1; omega
            have hb1mul : (b - k + 1) * 2 ^ q + 2 ^ t = (b + 1) * 2 ^ q := by
              rw [← hk_eq, ← add_mul]; congr 1; omega
            ext a
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, E]
            constructor
            · rintro ⟨j, ⟨hlo, hhi⟩, hj⟩
              have hnot : ¬ j.1 < 2 ^ t := by omega
              simp only [hnot, ↓reduceDIte] at hj
              exact ⟨⟨j.1 - 2 ^ t, by have := j.2; omega⟩,
                ⟨by dsimp only; omega, by dsimp only; omega⟩, hj⟩
            · rintro ⟨j, ⟨hlo, hhi⟩, hj⟩
              exact ⟨⟨j.1 + 2 ^ t, by have := j.2; omega⟩,
                ⟨by dsimp only; omega, by dsimp only; omega⟩, by
                have hnot : ¬ j.1 + 2 ^ t < 2 ^ t := by omega
                simp [hnot, hj]⟩
          rw [hbi]; exact hE1_dy q (b - k) hright v hv
    · intro j c; dsimp only [E]; split_ifs with hlt
      · exact hE0_c _ c
      · exact hE1_c _ c

end TwoSplit

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc
