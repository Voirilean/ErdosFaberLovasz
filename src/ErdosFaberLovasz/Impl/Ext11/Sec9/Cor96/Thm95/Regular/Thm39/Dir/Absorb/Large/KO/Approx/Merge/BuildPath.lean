import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Merge.Walks
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Merge.PathAbsorb

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Merge

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

section BuildPath

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Convert `AbsorbState` to `UnbalState`. -/
def AbsorbState.toUnbal {L : ℕ} {G : Finset (V × V)} {σ : Equiv.Perm (Fin L)}
    {V' : Fin L → Finset V} (st : AbsorbState G σ V') : UnbalState G V' where
  F := st.F
  doneExc := st.doneExc
  usedOut := st.usedOut
  usedIn := st.usedIn
  hFsub := st.hFsub
  hFloop := st.hFloop
  hdoneSub := st.hdoneSub
  hOutSub := st.hOutSub
  hInSub := st.hInSub
  hdisjUsed := st.hdisjUsed
  hdOut := st.hdOut
  hdIn := st.hdIn
  hreach := st.hreach

/-- Extract consecutive pairs from a list. -/
def consecutivePairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: consecutivePairs (b :: t)

lemma length_consecutivePairs {α : Type*} : ∀ l : List α, (consecutivePairs l).length ≤ l.length
  | [] => by simp [consecutivePairs]
  | [_] => by simp [consecutivePairs]
  | _ :: b :: t => by
    simp only [consecutivePairs, List.length_cons]
    have := length_consecutivePairs (b :: t)
    simp only [List.length_cons] at this
    omega

lemma consecutivePairs_chain' {α : Type*} {r : α → α → Prop} :
    ∀ {l : List α}, l.Chain' r → ∀ p ∈ consecutivePairs l, r p.1 p.2
  | [], _, _, hp => by simp [consecutivePairs] at hp
  | [_], _, _, hp => by simp [consecutivePairs] at hp
  | a :: b :: t, hch, p, hp => by
    simp only [consecutivePairs, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact (List.chain_cons.mp hch).1
    · exact consecutivePairs_chain' (List.Chain'.tail hch) p hp'

/-- If a predicate `P : α → Prop` agrees across every consecutive pair of `l`,
then it agrees between the head and last element of `l`. -/
lemma prop_iff_of_consecutivePairs {α : Type*} (P : α → Prop) :
    ∀ {l : List α} {a b : α},
      l.head? = some a → l.getLast? = some b →
      (∀ p ∈ consecutivePairs l, P p.1 ↔ P p.2) →
      (P a ↔ P b)
  | [], _, _, hh, _, _ => by simp at hh
  | [x], a, b, hh, hl, _ => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
    subst hh; subst hl; rfl
  | x :: y :: t, a, b, hh, hl, hstep => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hxy : P x ↔ P y := hstep (x, y) (by simp [consecutivePairs])
    have hl' : (y :: t).getLast? = some b := by simpa using hl
    have hyb : P y ↔ P b :=
      prop_iff_of_consecutivePairs P rfl hl' (fun p hp => hstep p (by simp [consecutivePairs, hp]))
    exact hxy.trans hyb

omit [Fintype V] in
/-- Helper: cardinality of `V' j ∩ (usedOut ∪ usedIn)` equals the sum of `V' j ∩ usedOut`
and `V' j ∩ usedIn` when `usedOut` and `usedIn` are disjoint. -/
lemma card_inter_used_eq {L : ℕ} {V' : Fin L → Finset V} {uO uI : Finset V}
    (hdisj : Disjoint uO uI) (j : Fin L) :
    (V' j ∩ (uO ∪ uI)).card = (V' j ∩ uO).card + (V' j ∩ uI).card := by
  rw [Finset.inter_union_distrib_left]
  refine Finset.card_union_of_disjoint ?_
  exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj

omit [Fintype V] in
/-- Helper: `|V' j \ U| = |V' j| - |V' j ∩ U|`. -/
lemma card_sdiff_eq_sub_inter (A U : Finset V) :
    (A \ U).card + (A ∩ U).card = A.card :=
  Finset.card_sdiff_add_card_inter A U

omit [Fintype V] in
/-- Helper: `|V' i ∩ insert x S|` update. -/
lemma card_inter_insert_cluster {L : ℕ} {V' : Fin L → Finset V}
    (hV'disj : ∀ i j : Fin L, i ≠ j → Disjoint (V' i) (V' j))
    {a : Fin L} {x : V} {S : Finset V} (hxV : x ∈ V' a) (hxNot : x ∉ S) (i : Fin L) :
    (V' i ∩ insert x S).card = (V' i ∩ S).card + if i = a then 1 else 0 := by
  by_cases hia : i = a
  · subst hia
    have heq : V' i ∩ insert x S = insert x (V' i ∩ S) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hz1, rfl | hz2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hz1, hz2⟩
      · rintro (rfl | ⟨hz1, hz2⟩)
        · exact ⟨hxV, Or.inl rfl⟩
        · exact ⟨hz1, Or.inr hz2⟩
    rw [heq, Finset.card_insert_of_not_mem (fun h => hxNot (Finset.mem_inter.mp h).2)]
    simp
  · have heq : V' i ∩ insert x S = V' i ∩ S := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hz1, rfl | hz2⟩
        · exact (Finset.disjoint_left.mp (hV'disj i a hia) hz1 hxV).elim
        · exact ⟨hz1, hz2⟩
      · rintro ⟨hz1, hz2⟩; exact ⟨hz1, Or.inr hz2⟩
    rw [heq]; simp [hia]

omit [Fintype V] in
/-- Helper: `V' i ∩ insert x S = V' i ∩ S` when `x ∈ V' a` and `i ≠ a`. -/
lemma inter_insert_cluster_of_ne {L : ℕ} {V' : Fin L → Finset V}
    (hV'disj : ∀ i j : Fin L, i ≠ j → Disjoint (V' i) (V' j))
    {a : Fin L} {x : V} {S : Finset V} (hxV : x ∈ V' a) {i : Fin L} (hia : i ≠ a) :
    V' i ∩ insert x S = V' i ∩ S := by
  ext z; simp only [Finset.mem_inter, Finset.mem_insert]
  constructor
  · rintro ⟨hz1, rfl | hz2⟩
    · exact (Finset.disjoint_left.mp (hV'disj i a hia) hz1 hxV).elim
    · exact ⟨hz1, hz2⟩
  · rintro ⟨hz1, hz2⟩; exact ⟨hz1, Or.inr hz2⟩

omit [Fintype V] in
/-- Helper: summing `|V' i ∩ U|` over `S ⊆ Fin L` is at most `|U|`. -/
lemma sum_card_inter_clusters_le {L : ℕ} {V' : Fin L → Finset V}
    (hV'disj : ∀ i j : Fin L, i ≠ j → Disjoint (V' i) (V' j))
    (S : Finset (Fin L)) (U : Finset V) :
    ∑ i ∈ S, (V' i ∩ U).card ≤ U.card := by
  have hpw : Set.PairwiseDisjoint (S : Set (Fin L)) (fun i => V' i ∩ U) := by
    intro i _ j _ hij
    exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hV'disj i j hij)
  rw [← Finset.card_biUnion hpw]
  refine Finset.card_le_card ?_
  intro x hx
  rw [Finset.mem_biUnion] at hx
  obtain ⟨i, _, hxi⟩ := hx
  exact (Finset.mem_inter.mp hxi).2

set_option maxHeartbeats 800000 in
/-- Loop 1: add one balanced connectivity arc `(x, y) ∈ G'` for each edge `(u, v)` in `edges`
(where `(σ u, v) ∈ R`). Assumes `m'` is large enough that total used vertices stay tiny. -/
lemma add_conn_edges
    {α ν τ d ε η_use : ℝ} {L m m' : ℕ}
    {P : EqualPartition V L m} {G G' : Finset (V × V)}
    {σ : Equiv.Perm (Fin L)} {V' : Fin L → Finset V}
    (hα0 : 0 < α) (hν0 : 0 < ν) (hντ : ν ≤ τ) (h100τ : 100 * τ ≤ α)
    (hε0 : 0 < ε) (hd : ε < d) (hη0 : 0 < η_use)
    (h2L : 2 ≤ L) (hm_pos : 0 < m)
    (hG'sub : G' ⊆ G) (hG'loop : IsLooplessDigraph G')
    (hV'sub : ∀ i : Fin L, V' i ⊆ P.cl i)
    (hV'card : ∀ i : Fin L, (V' i).card = m')
    (hV'disj : ∀ i j : Fin L, i ≠ j → Disjoint (V' i) (V' j))
    (hRexp : IsRobustOutExpander (ν / 4) (3 * τ) (reducedHighGraph ε d P G'))
    (hRdeg : ∀ i : Fin L,
      (α / 2) * (L : ℝ) ≤ (dOut (reducedHighGraph ε d P G') i : ℝ) ∧
      (α / 2) * (L : ℝ) ≤ (dIn (reducedHighGraph ε d P G') i : ℝ))
    (edges : List (Fin L × Fin L))
    (hedges : ∀ p ∈ edges, (σ p.1, p.2) ∈ reducedHighGraph ε d P G')
    (hroom_all :
      ε * (m : ℝ) + ((2 * (Nat.ceil (8 / ν) + 3) * edges.length + (Nat.ceil (8 / ν) + 3) + 4 : ℕ) : ℝ)
        ≤ (m' : ℝ))
    (hcap_all :
      ((2 * (Nat.ceil (8 / ν) + 3) * edges.length : ℕ) : ℝ) ≤ η_use * (m' : ℝ)) :
    ∃ st : AbsorbState G σ V',
      st.doneExc = ∅ ∧
      (st.usedOut ∪ st.usedIn).card ≤ 2 * (Nat.ceil (8 / ν) + 3) * edges.length ∧
      (∀ i : Fin L, ((V' i ∩ (st.usedOut ∪ st.usedIn)).card : ℝ) ≤ η_use * (m' : ℝ)) ∧
      (∀ p ∈ edges, ∃ x ∈ V' (σ p.1), ∃ y ∈ V' p.2,
        x ∈ st.usedOut ∧ y ∈ st.usedIn ∧ (x, y) ∈ st.F) := by
  set K : ℕ := Nat.ceil (8 / ν) + 3 with hK_def
  induction edges with
  | nil =>
    refine ⟨AbsorbState.empty G σ V', rfl, by simp [AbsorbState.empty], ?_, by simp⟩
    intro i; simp only [AbsorbState.empty, Finset.union_empty, Finset.inter_empty,
      Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (le_of_lt hη0) (Nat.cast_nonneg m')
  | cons p rest ih =>
    have hrest_edges : ∀ q ∈ rest, (σ q.1, q.2) ∈ reducedHighGraph ε d P G' :=
      fun q hq => hedges q (List.mem_cons_of_mem _ hq)
    have hroom_rest :
        ε * (m : ℝ) + ((2 * K * rest.length + K + 4 : ℕ) : ℝ) ≤ (m' : ℝ) := by
      have h1 : 2 * K * rest.length + K + 4 ≤ 2 * K * (p :: rest).length + K + 4 := by
        simp only [List.length_cons]; nlinarith
      have h1R : ((2 * K * rest.length + K + 4 : ℕ) : ℝ) ≤
          ((2 * K * (p :: rest).length + K + 4 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hcap_rest : ((2 * K * rest.length : ℕ) : ℝ) ≤ η_use * (m' : ℝ) := by
      have h1 : 2 * K * rest.length ≤ 2 * K * (p :: rest).length := by
        simp only [List.length_cons]; nlinarith
      have h1R : ((2 * K * rest.length : ℕ) : ℝ) ≤ ((2 * K * (p :: rest).length : ℕ) : ℝ) := by
        exact_mod_cast h1
      linarith
    obtain ⟨st, hdone, hused_le, _, hconn_rest⟩ := ih hrest_edges hroom_rest hcap_rest
    have hpR : (σ p.1, p.2) ∈ reducedHighGraph ε d P G' := hedges p (List.mem_cons_self _ _)
    have havail_st : ∀ j : Fin L,
        ε * (m : ℝ) + (K : ℝ) + 4 ≤ ((V' j \ (st.usedOut ∪ st.usedIn)).card : ℝ) := by
      intro j
      have h1 := card_sdiff_eq_sub_inter (V' j) (st.usedOut ∪ st.usedIn)
      rw [hV'card j] at h1
      have h2 : (V' j ∩ (st.usedOut ∪ st.usedIn)).card ≤ (st.usedOut ∪ st.usedIn).card :=
        Finset.card_le_card Finset.inter_subset_right
      have h3 : (V' j ∩ (st.usedOut ∪ st.usedIn)).card ≤ 2 * K * rest.length := le_trans h2 hused_le
      have h1R : ((V' j \ (st.usedOut ∪ st.usedIn)).card : ℝ) +
          ((V' j ∩ (st.usedOut ∪ st.usedIn)).card : ℝ) = (m' : ℝ) := by exact_mod_cast h1
      have h3R : ((V' j ∩ (st.usedOut ∪ st.usedIn)).card : ℝ) ≤ ((2 * K * rest.length : ℕ) : ℝ) := by
        exact_mod_cast h3
      have hlen : (2 * K * rest.length : ℕ) + K + 4 ≤ 2 * K * (p :: rest).length + K + 4 := by
        simp only [List.length_cons]; nlinarith
      have hlenR : ((2 * K * rest.length : ℕ) : ℝ) + (K : ℝ) + 4 ≤
          ((2 * K * (p :: rest).length + K + 4 : ℕ) : ℝ) := by
        push_cast; exact_mod_cast hlen
      linarith
    have hX : ε * (m : ℝ) ≤ ((V' (σ p.1) \ (st.usedOut ∪ st.usedIn)).card : ℝ) := by
      have := havail_st (σ p.1); linarith
    have hY : ε * (m : ℝ) ≤ ((V' p.2 \ (st.usedOut ∪ st.usedIn)).card : ℝ) := by
      have := havail_st p.2; linarith
    obtain ⟨x, hx, y, hy, hxyG'⟩ := exists_arc_of_reduced_edge hε0 hd hpR
      (Finset.sdiff_subset.trans (hV'sub (σ p.1)))
      (Finset.sdiff_subset.trans (hV'sub p.2)) hX hY hm_pos
    rw [Finset.mem_sdiff] at hx hy
    have hxy_ne : x ≠ y := hG'loop (x, y) hxyG'
    let st1 := st.toUnbal.addArc hx.1 hy.1 hx.2 hy.2 hxy_ne (hG'sub hxyG')
    have hst1_out : st1.usedOut = insert x st.usedOut := rfl
    have hst1_in : st1.usedIn = insert y st.usedIn := rfl
    have hst1_used : st1.usedOut ∪ st1.usedIn = insert x (insert y (st.usedOut ∪ st.usedIn)) := by
      rw [hst1_out, hst1_in]
      ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hst1_used_card : (st1.usedOut ∪ st1.usedIn).card ≤ (st.usedOut ∪ st.usedIn).card + 2 := by
      rw [hst1_used]
      have h1 := Finset.card_insert_le x (insert y (st.usedOut ∪ st.usedIn))
      have h2 := Finset.card_insert_le y (st.usedOut ∪ st.usedIn)
      omega
    obtain ⟨w, hwnodup, hwh, hwl, hwlen, _, hwch⟩ :=
      right_shift_walk hα0 hν0 hντ h100τ h2L (reducedHighGraph ε d P G') σ hRexp hRdeg
        ∅ (by simp; positivity) (σ.symm p.2) (σ p.1) (Finset.not_mem_empty _) (Finset.not_mem_empty _)
    have hroom_w : ∀ i : Fin L, i ∈ w →
        ε * (m : ℝ) + (w.length : ℝ) + 2 ≤ ((V' i \ (st1.usedOut ∪ st1.usedIn)).card : ℝ) ∧
        ε * (m : ℝ) + (w.length : ℝ) + 2 ≤ ((V' (σ i) \ (st1.usedOut ∪ st1.usedIn)).card : ℝ) := by
      have hdrop : ∀ j : Fin L,
          ε * (m : ℝ) + (w.length : ℝ) + 2 ≤ ((V' j \ (st1.usedOut ∪ st1.usedIn)).card : ℝ) := by
        intro j
        have h1 := card_sdiff_eq_sub_inter (V' j) (st1.usedOut ∪ st1.usedIn)
        rw [hV'card j] at h1
        have h2 : (V' j ∩ (st1.usedOut ∪ st1.usedIn)).card ≤ (st1.usedOut ∪ st1.usedIn).card :=
          Finset.card_le_card Finset.inter_subset_right
        have h3 : (V' j ∩ (st1.usedOut ∪ st1.usedIn)).card ≤ 2 * K * rest.length + 2 :=
          le_trans h2 (le_trans hst1_used_card (Nat.add_le_add_right hused_le 2))
        have h1R : ((V' j \ (st1.usedOut ∪ st1.usedIn)).card : ℝ) +
            ((V' j ∩ (st1.usedOut ∪ st1.usedIn)).card : ℝ) = (m' : ℝ) := by exact_mod_cast h1
        have h3R : ((V' j ∩ (st1.usedOut ∪ st1.usedIn)).card : ℝ) ≤
            ((2 * K * rest.length + 2 : ℕ) : ℝ) := by exact_mod_cast h3
        have hwR : (w.length : ℝ) ≤ (K : ℝ) := by exact_mod_cast hwlen
        have hlen : 2 * K * rest.length + 2 + K + 2 ≤ 2 * K * (p :: rest).length + K + 4 := by
          simp only [List.length_cons]; nlinarith
        have hlenR : ((2 * K * rest.length + 2 : ℕ) : ℝ) + (K : ℝ) + 2 ≤
            ((2 * K * (p :: rest).length + K + 4 : ℕ) : ℝ) := by
          have h1 : ((2 * K * rest.length + 2 + K + 2 : ℕ) : ℝ) ≤
              ((2 * K * (p :: rest).length + K + 4 : ℕ) : ℝ) := by exact_mod_cast hlen
          push_cast at h1 ⊢
          linarith
        linarith
      exact fun i _ => ⟨hdrop i, hdrop (σ i)⟩
    obtain ⟨st2, hF12, hdone2, hcard2, hout2, hin2, _, _⟩ :=
      add_right_shift_walk hε0 hd hm_pos hG'sub hG'loop hV'sub hV'disj w hwnodup hwch st1 hroom_w
        (σ.symm p.2) (σ p.1) hwh hwl
    have hbal2 : ∀ i : Fin L, (V' i ∩ st2.usedOut).card = (V' (σ i) ∩ st2.usedIn).card := by
      intro i
      rw [hout2 i, hin2 i]
      have hxNotOut : x ∉ st.usedOut := fun h => hx.2 (Finset.mem_union_left _ h)
      have hyNotIn : y ∉ st.usedIn := fun h => hy.2 (Finset.mem_union_right _ h)
      have ho1 : (V' i ∩ st1.usedOut).card = (V' i ∩ st.usedOut).card + if i = σ p.1 then 1 else 0 :=
        card_inter_insert_cluster hV'disj hx.1 hxNotOut i
      have hi1 : (V' (σ i) ∩ st1.usedIn).card = (V' (σ i) ∩ st.usedIn).card + if i = σ.symm p.2 then 1 else 0 := by
        have h := card_inter_insert_cluster hV'disj hy.1 hyNotIn (σ i)
        have hiff : σ i = p.2 ↔ i = σ.symm p.2 := by
          constructor
          · intro h1; rw [← h1, Equiv.symm_apply_apply]
          · intro h1; rw [h1, Equiv.apply_symm_apply]
        simpa [hiff] using h
      rw [ho1, hi1, st.hbal i]
      have ha_mem : σ p.1 ∈ w := by
        obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.mp hwl; rw [hl']; simp
      have hb_mem : σ.symm p.2 ∈ w := by
        cases w with
        | nil => simp at hwh
        | cons z zs => simp at hwh; subst hwh; exact List.mem_cons_self _ _
      by_cases hiw : i ∈ w <;> by_cases hia : i = σ p.1 <;> by_cases hib : i = σ.symm p.2 <;>
        simp_all <;> omega
    let st_out : AbsorbState G σ V' :=
      { F := st2.F, doneExc := st2.doneExc, usedOut := st2.usedOut, usedIn := st2.usedIn
        hFsub := st2.hFsub, hFloop := st2.hFloop, hdoneSub := st2.hdoneSub
        hOutSub := st2.hOutSub, hInSub := st2.hInSub, hdisjUsed := st2.hdisjUsed
        hdOut := st2.hdOut, hdIn := st2.hdIn, hbal := hbal2, hreach := st2.hreach }
    have hcard_out : (st_out.usedOut ∪ st_out.usedIn).card ≤ 2 * K * (p :: rest).length := by
      simp only [st_out, List.length_cons]
      have hK_pos : 1 ≤ K := by omega
      have h1 : 2 + 2 * (w.length - 1) ≤ 2 * K := by omega
      calc
        (st2.usedOut ∪ st2.usedIn).card ≤ (st1.usedOut ∪ st1.usedIn).card + 2 * (w.length - 1) := hcard2
        _ ≤ (st.usedOut ∪ st.usedIn).card + 2 + 2 * (w.length - 1) := by omega
        _ ≤ 2 * K * rest.length + 2 * K := by omega
        _ = 2 * K * (rest.length + 1) := by ring
    have hst1_done : st1.doneExc = st.doneExc := rfl
    have hsubOut : st.usedOut ⊆ st2.usedOut := by
      intro z hz
      have h1 : dOut st.F z = 1 := by rw [st.hdOut z]; simp [hz]
      have h2 : st.F ⊆ st2.F := (Finset.subset_insert (x, y) st.F).trans hF12
      have h3 : dOut st.F z ≤ dOut st2.F z :=
        Finset.card_le_card (Finset.filter_subset_filter _ h2)
      rw [st2.hdOut z, hdone2, hst1_done, hdone] at h3
      simp only [Finset.not_mem_empty, false_or] at h3
      by_contra hnot; simp [hnot] at h3; omega
    have hsubIn : st.usedIn ⊆ st2.usedIn := by
      intro z hz
      have h1 : dIn st.F z = 1 := by rw [st.hdIn z]; simp [hz]
      have h2 : st.F ⊆ st2.F := (Finset.subset_insert (x, y) st.F).trans hF12
      have h3 : dIn st.F z ≤ dIn st2.F z :=
        Finset.card_le_card (Finset.filter_subset_filter _ h2)
      rw [st2.hdIn z, hdone2, hst1_done, hdone] at h3
      simp only [Finset.not_mem_empty, false_or] at h3
      by_contra hnot; simp [hnot] at h3; omega
    have hx_in_out : x ∈ st2.usedOut := by
      have h1 : dOut st1.F x = 1 := by
        rw [st1.hdOut x, hst1_out]; simp
      have h3 : dOut st1.F x ≤ dOut st2.F x :=
        Finset.card_le_card (Finset.filter_subset_filter _ hF12)
      rw [st2.hdOut x, hdone2, hst1_done, hdone] at h3
      simp only [Finset.not_mem_empty, false_or] at h3
      by_contra hnot; simp [hnot] at h3; omega
    have hy_in_in : y ∈ st2.usedIn := by
      have h1 : dIn st1.F y = 1 := by
        rw [st1.hdIn y, hst1_in]; simp
      have h3 : dIn st1.F y ≤ dIn st2.F y :=
        Finset.card_le_card (Finset.filter_subset_filter _ hF12)
      rw [st2.hdIn y, hdone2, hst1_done, hdone] at h3
      simp only [Finset.not_mem_empty, false_or] at h3
      by_contra hnot; simp [hnot] at h3; omega
    refine ⟨st_out, hdone2.trans hdone, hcard_out, ?_, ?_⟩
    · intro i
      have h1 : (V' i ∩ (st_out.usedOut ∪ st_out.usedIn)).card ≤ (st_out.usedOut ∪ st_out.usedIn).card :=
        Finset.card_le_card Finset.inter_subset_right
      have h2 : ((V' i ∩ (st_out.usedOut ∪ st_out.usedIn)).card : ℝ) ≤
          ((2 * K * (p :: rest).length : ℕ) : ℝ) := by exact_mod_cast le_trans h1 hcard_out
      exact le_trans h2 hcap_all
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨x, hx.1, y, hy.1, hx_in_out, hy_in_in, hF12 (Finset.mem_insert_self _ _)⟩
      · obtain ⟨x0, hx0V, y0, hy0V, hx0O, hy0I, hxy0F⟩ := hconn_rest q hq'
        exact ⟨x0, hx0V, y0, hy0V, hsubOut hx0O, hsubIn hy0I,
          hF12 (Finset.mem_insert_of_mem hxy0F)⟩

set_option maxHeartbeats 2000000 in
/-- Loop 2: absorb all remaining exceptional vertices in `todo ⊆ Exc \ st.doneExc` while
maintaining balance and per-cluster usage `≤ η_use * m'`. -/
lemma absorb_exc_set
    {α ν τ d ε η_use : ℝ} {L m m' : ℕ}
    {P : EqualPartition V L m} {G G' : Finset (V × V)}
    {σ : Equiv.Perm (Fin L)} {V' : Fin L → Finset V}
    (hα0 : 0 < α) (hν0 : 0 < ν) (hντ : ν ≤ τ) (h100τ : 100 * τ ≤ α)
    (hε0 : 0 < ε) (hd : ε < d) (hη0 : 0 < η_use) (hη4 : η_use ≤ 1 / 4)
    (h2L : 2 ≤ L) (hm_pos : 0 < m)
    (hG'sub : G' ⊆ G) (hG'loop : IsLooplessDigraph G')
    (hGdeg : ∀ v : V, α * (Fintype.card V : ℝ) ≤ (dOut G v : ℝ) ∧
                      α * (Fintype.card V : ℝ) ≤ (dIn G v : ℝ))
    (hV'sub : ∀ i : Fin L, V' i ⊆ P.cl i)
    (hV'card : ∀ i : Fin L, (V' i).card = m')
    (hV'disj : ∀ i j : Fin L, i ≠ j → Disjoint (V' i) (V' j))
    (hRexp : IsRobustOutExpander (ν / 4) (3 * τ) (reducedHighGraph ε d P G'))
    (hRdeg : ∀ i : Fin L,
      (α / 2) * (L : ℝ) ≤ (dOut (reducedHighGraph ε d P G') i : ℝ) ∧
      (α / 2) * (L : ℝ) ≤ (dIn (reducedHighGraph ε d P G') i : ℝ))
    (U_max : ℝ)
    (hU_bad : U_max ≤ (ν / 16) * (L : ℝ) * ((η_use / 2) * (m' : ℝ)))
    (hU_deg : ((Finset.univ \ Finset.univ.biUnion V').card : ℝ) + U_max + 1 +
        ((ν / 8) * (L : ℝ)) * (m' : ℝ) < α * (Fintype.card V : ℝ))
    (hm'_room : ε * (m : ℝ) + ((Nat.ceil (8 / ν) + 3 : ℕ) : ℝ) + 4 ≤ (1 - η_use) * (m' : ℝ))
    (hstep_cap : (4 : ℝ) ≤ (η_use / 2) * (m' : ℝ))
    (todo : Finset V) :
    ∀ st : AbsorbState G σ V',
      todo ⊆ (Finset.univ \ Finset.univ.biUnion V') \ st.doneExc →
      ((st.usedOut ∪ st.usedIn).card : ℝ) +
          ((2 * (Nat.ceil (8 / ν) + 3) * todo.card : ℕ) : ℝ) ≤ U_max →
      (∀ i : Fin L, ((V' i ∩ (st.usedOut ∪ st.usedIn)).card : ℝ) ≤ η_use * (m' : ℝ)) →
      ∃ st' : AbsorbState G σ V',
        st.F ⊆ st'.F ∧
        st.usedOut ⊆ st'.usedOut ∧
        st.usedIn ⊆ st'.usedIn ∧
        st'.doneExc = st.doneExc ∪ todo ∧
        (∀ i : Fin L, ((V' i ∩ (st'.usedOut ∪ st'.usedIn)).card : ℝ) ≤ η_use * (m' : ℝ)) := by
  set K : ℕ := Nat.ceil (8 / ν) + 3 with hK_def
  induction todo using Finset.induction_on with
  | empty =>
    intro st _ _ hcap
    exact ⟨st, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, by simp, hcap⟩
  | @insert v rest hvNotRest ih =>
    intro st htodo hU_budget hcap
    have hvSub := htodo (Finset.mem_insert_self v rest)
    rw [Finset.mem_sdiff] at hvSub
    obtain ⟨hvExc, hvNotDone⟩ := hvSub
    have hU_cur : ((st.usedOut ∪ st.usedIn).card : ℝ) ≤ U_max := by
      have : (0 : ℝ) ≤ ((2 * K * (insert v rest).card : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    -- Define Bad and Bad_walk
    let Bad : Finset (Fin L) :=
      Finset.univ.filter (fun i : Fin L =>
        (η_use / 2) * (m' : ℝ) ≤ ((V' i ∩ (st.usedOut ∪ st.usedIn)).card : ℝ))
    let Bad_walk : Finset (Fin L) :=
      Finset.univ.filter (fun i : Fin L => i ∈ Bad ∨ σ i ∈ Bad)
    have hBad_card : (Bad.card : ℝ) ≤ (ν / 16) * (L : ℝ) := by
      have hm'_pos : (0 : ℝ) < (m' : ℝ) := by
        have h1 : (0 : ℝ) < (η_use / 2) * (m' : ℝ) := by linarith
        by_contra hle; push_neg at hle
        have : (η_use / 2) * (m' : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
        linarith
      have hsum_lo : (Bad.card : ℝ) * ((η_use / 2) * (m' : ℝ)) ≤
          ∑ i ∈ Bad, ((V' i ∩ (st.usedOut ∪ st.usedIn)).card : ℝ) := by
        calc
          (Bad.card : ℝ) * ((η_use / 2) * (m' : ℝ))
            = ∑ _i ∈ Bad, ((η_use / 2) * (m' : ℝ)) := by simp
          _ ≤ ∑ i ∈ Bad, ((V' i ∩ (st.usedOut ∪ st.usedIn)).card : ℝ) := by
              refine Finset.sum_le_sum ?_
              intro i hi
              exact (Finset.mem_filter.mp hi).2
      have hsum_hi : ∑ i ∈ Bad, ((V' i ∩ (st.usedOut ∪ st.usedIn)).card : ℝ) ≤
          ((st.usedOut ∪ st.usedIn).card : ℝ) := by
        exact_mod_cast sum_card_inter_clusters_le hV'disj Bad (st.usedOut ∪ st.usedIn)
      have hpos : (0 : ℝ) < (η_use / 2) * (m' : ℝ) := mul_pos (by linarith) hm'_pos
      nlinarith
    have hBad_walk_card : (Bad_walk.card : ℝ) ≤ (ν / 8) * (L : ℝ) := by
      have hsub : Bad_walk ⊆ Bad ∪ Bad.image σ.symm := by
        intro i hi
        simp only [Bad_walk, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨σ i, h2, Equiv.symm_apply_apply σ i⟩)
      have hle : Bad_walk.card ≤ Bad.card + (Bad.image σ.symm).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_image_of_injective _ σ.symm.injective] at hle
      have hleR : (Bad_walk.card : ℝ) ≤ (Bad.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hle
      linarith
    -- Pick in-neighbor s ∈ V' a with a ∉ Bad_walk and s ∉ Used
    let ForbIn : Finset V :=
      (Finset.univ \ Finset.univ.biUnion V') ∪ (st.usedOut ∪ st.usedIn) ∪ Bad_walk.biUnion V'
    have hForbIn_card : (ForbIn.card : ℝ) < ((inNbrs G v).card : ℝ) := by
      have h1 : ForbIn.card ≤ (Finset.univ \ Finset.univ.biUnion V').card +
          (st.usedOut ∪ st.usedIn).card + (Bad_walk.biUnion V').card := by
        calc
          ForbIn.card ≤ ((Finset.univ \ Finset.univ.biUnion V') ∪ (st.usedOut ∪ st.usedIn)).card +
              (Bad_walk.biUnion V').card := Finset.card_union_le _ _
          _ ≤ (Finset.univ \ Finset.univ.biUnion V').card + (st.usedOut ∪ st.usedIn).card +
              (Bad_walk.biUnion V').card := by
              have := Finset.card_union_le (Finset.univ \ Finset.univ.biUnion V') (st.usedOut ∪ st.usedIn)
              omega
      have h2 : (Bad_walk.biUnion V').card ≤ Bad_walk.card * m' := by
        calc
          (Bad_walk.biUnion V').card ≤ ∑ i ∈ Bad_walk, (V' i).card := Finset.card_biUnion_le
          _ = Bad_walk.card * m' := by simp [hV'card]
      have h1R : (ForbIn.card : ℝ) ≤ ((Finset.univ \ Finset.univ.biUnion V').card : ℝ) +
          ((st.usedOut ∪ st.usedIn).card : ℝ) + (Bad_walk.card : ℝ) * (m' : ℝ) := by
        have h12 : ForbIn.card ≤ (Finset.univ \ Finset.univ.biUnion V').card +
            (st.usedOut ∪ st.usedIn).card + Bad_walk.card * m' := by omega
        exact_mod_cast h12
      have hInCard : (inNbrs G v).card = dIn G v := by
        unfold inNbrs dIn
        refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact ⟨hu, trivial⟩
        · intro _ _ _ _ h; exact congrArg Prod.fst h
        · intro p hp; simp only [Finset.mem_filter] at hp
          exact ⟨p.1, by simp [← hp.2, hp.1], Prod.ext rfl hp.2.symm⟩
      rw [hInCard]
      have hdv := (hGdeg v).2
      have hbw_m : (Bad_walk.card : ℝ) * (m' : ℝ) ≤ ((ν / 8) * (L : ℝ)) * (m' : ℝ) :=
        mul_le_mul_of_nonneg_right hBad_walk_card (Nat.cast_nonneg m')
      linarith
    have hInDiff_ne : (inNbrs G v \ ForbIn).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : inNbrs G v ⊆ ForbIn := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle : ((inNbrs G v).card : ℝ) ≤ (ForbIn.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      linarith
    obtain ⟨s, hs⟩ := hInDiff_ne
    rw [Finset.mem_sdiff] at hs
    have hsvG : (s, v) ∈ G := by simpa [inNbrs] using hs.1
    have hsNotExc : s ∉ Finset.univ \ Finset.univ.biUnion V' := fun h =>
      hs.2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hsNotUsed : s ∉ st.usedOut ∪ st.usedIn := fun h =>
      hs.2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hsNotBad : s ∉ Bad_walk.biUnion V' := fun h =>
      hs.2 (Finset.mem_union_right _ h)
    have hsCore : s ∈ Finset.univ.biUnion V' := by
      by_contra hnot
      exact hsNotExc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hnot⟩)
    obtain ⟨a, _, hsa⟩ := Finset.mem_biUnion.mp hsCore
    have haNotBad : a ∉ Bad_walk := fun h =>
      hsNotBad (Finset.mem_biUnion.mpr ⟨a, h, hsa⟩)
    -- Pick out-neighbor t ∈ V' b with σ.symm b ∉ Bad_walk, t ∉ Used, t ≠ s
    let ForbOut : Finset V :=
      (Finset.univ \ Finset.univ.biUnion V') ∪ (st.usedOut ∪ st.usedIn) ∪ {s} ∪
        (Bad_walk.image σ).biUnion V'
    have hForbOut_card : (ForbOut.card : ℝ) < ((Finset.univ.filter (fun u => (v, u) ∈ G)).card : ℝ) := by
      have h1 : ForbOut.card ≤ (Finset.univ \ Finset.univ.biUnion V').card +
          (st.usedOut ∪ st.usedIn).card + 1 + ((Bad_walk.image σ).biUnion V').card := by
        dsimp only [ForbOut]
        have h1a := Finset.card_union_le
          ((Finset.univ \ Finset.univ.biUnion V') ∪ (st.usedOut ∪ st.usedIn) ∪ {s})
          ((Bad_walk.image σ).biUnion V')
        have h1b := Finset.card_union_le
          ((Finset.univ \ Finset.univ.biUnion V') ∪ (st.usedOut ∪ st.usedIn)) {s}
        have h1c := Finset.card_union_le
          (Finset.univ \ Finset.univ.biUnion V') (st.usedOut ∪ st.usedIn)
        simp only [Finset.card_singleton] at h1b
        omega
      have h2 : ((Bad_walk.image σ).biUnion V').card ≤ Bad_walk.card * m' := by
        calc
          ((Bad_walk.image σ).biUnion V').card ≤ ∑ i ∈ Bad_walk.image σ, (V' i).card :=
            Finset.card_biUnion_le
          _ = (Bad_walk.image σ).card * m' := by simp [hV'card]
          _ = Bad_walk.card * m' := by rw [Finset.card_image_of_injective _ σ.injective]
      have h1R : (ForbOut.card : ℝ) ≤ ((Finset.univ \ Finset.univ.biUnion V').card : ℝ) +
          ((st.usedOut ∪ st.usedIn).card : ℝ) + 1 + (Bad_walk.card : ℝ) * (m' : ℝ) := by
        have h12 : ForbOut.card ≤ (Finset.univ \ Finset.univ.biUnion V').card +
            (st.usedOut ∪ st.usedIn).card + 1 + Bad_walk.card * m' := by omega
        exact_mod_cast h12
      have hOutCard : (Finset.univ.filter (fun u => (v, u) ∈ G)).card = dOut G v := by
        unfold dOut
        refine Finset.card_bij (fun u _ => (v, u)) ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact ⟨hu, trivial⟩
        · intro _ _ _ _ h; exact congrArg Prod.snd h
        · intro p hp; simp only [Finset.mem_filter] at hp
          exact ⟨p.2, by simp [← hp.2, hp.1], Prod.ext hp.2.symm rfl⟩
      rw [hOutCard]
      have hdv := (hGdeg v).1
      have hbw_m : (Bad_walk.card : ℝ) * (m' : ℝ) ≤ ((ν / 8) * (L : ℝ)) * (m' : ℝ) :=
        mul_le_mul_of_nonneg_right hBad_walk_card (Nat.cast_nonneg m')
      linarith
    have hOutDiff_ne : (Finset.univ.filter (fun u => (v, u) ∈ G) \ ForbOut).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle : ((Finset.univ.filter (fun u => (v, u) ∈ G)).card : ℝ) ≤ (ForbOut.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      linarith
    obtain ⟨t, ht⟩ := hOutDiff_ne
    rw [Finset.mem_sdiff] at ht
    have hvtG : (v, t) ∈ G := (Finset.mem_filter.mp ht.1).2
    have htNotExc : t ∉ Finset.univ \ Finset.univ.biUnion V' := fun h =>
      ht.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have htNotUsed : t ∉ st.usedOut ∪ st.usedIn := fun h =>
      ht.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have hst_ne : s ≠ t := fun h =>
      ht.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [h])))
    have htNotBad : t ∉ (Bad_walk.image σ).biUnion V' := fun h =>
      ht.2 (Finset.mem_union_right _ h)
    have htCore : t ∈ Finset.univ.biUnion V' := by
      by_contra hnot
      exact htNotExc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnot⟩)
    obtain ⟨b, _, htb⟩ := Finset.mem_biUnion.mp htCore
    have hsbNotBad : σ.symm b ∉ Bad_walk := fun h =>
      htNotBad (Finset.mem_biUnion.mpr ⟨b, Finset.mem_image.mpr ⟨σ.symm b, h, Equiv.apply_symm_apply σ b⟩, htb⟩)
    -- Add `s → v → t`
    let st1 := st.toUnbal.addExcPath hvExc hvNotDone hsa htb hsNotUsed htNotUsed hst_ne hsvG hvtG
    have hst1_F : st1.F = insert (v, t) (insert (s, v) st.F) :=
      UnbalState.addExcPath_F _ _ _ _ _ _ _ _ _ _
    have hst1_done : st1.doneExc = insert v st.doneExc :=
      UnbalState.addExcPath_doneExc _ _ _ _ _ _ _ _ _ _
    have hst1_out : st1.usedOut = insert s st.usedOut :=
      UnbalState.addExcPath_usedOut _ _ _ _ _ _ _ _ _ _
    have hst1_in : st1.usedIn = insert t st.usedIn :=
      UnbalState.addExcPath_usedIn _ _ _ _ _ _ _ _ _ _
    have hst1_used : st1.usedOut ∪ st1.usedIn = insert s (insert t (st.usedOut ∪ st.usedIn)) := by
      rw [hst1_out, hst1_in]
      ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hst1_card : (st1.usedOut ∪ st1.usedIn).card ≤ (st.usedOut ∪ st.usedIn).card + 2 := by
      rw [hst1_used]
      exact (Finset.card_insert_le s _).trans (Nat.add_le_add_right (Finset.card_insert_le t _) 1)
    -- Find short right-shifted walk from `σ.symm b` to `a` avoiding `Bad_walk`
    obtain ⟨w, hwnodup, hwh, hwl, hwlen, hwgood, hwch⟩ :=
      right_shift_walk hα0 hν0 hντ h100τ h2L (reducedHighGraph ε d P G') σ hRexp hRdeg
        Bad_walk hBad_walk_card (σ.symm b) a hsbNotBad haNotBad
    have hroom_w : ∀ i : Fin L, i ∈ w →
        ε * (m : ℝ) + (w.length : ℝ) + 2 ≤ ((V' i \ (st1.usedOut ∪ st1.usedIn)).card : ℝ) ∧
        ε * (m : ℝ) + (w.length : ℝ) + 2 ≤ ((V' (σ i) \ (st1.usedOut ∪ st1.usedIn)).card : ℝ) := by
      have hgood_drop : ∀ j : Fin L, j ∉ Bad →
          ε * (m : ℝ) + (w.length : ℝ) + 2 ≤ ((V' j \ (st1.usedOut ∪ st1.usedIn)).card : ℝ) := by
        intro j hjNotBad
        have hj_lt : ((V' j ∩ (st.usedOut ∪ st.usedIn)).card : ℝ) < (η_use / 2) * (m' : ℝ) := by
          by_contra hge; push_neg at hge
          exact hjNotBad (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩)
        have h1 := card_sdiff_eq_sub_inter (V' j) (st1.usedOut ∪ st1.usedIn)
        rw [hV'card j] at h1
        have h2 : (V' j ∩ (st1.usedOut ∪ st1.usedIn)).card ≤
            (V' j ∩ (st.usedOut ∪ st.usedIn)).card + 2 := by
          rw [hst1_used]
          have hsub : V' j ∩ insert s (insert t (st.usedOut ∪ st.usedIn)) ⊆
              insert s (insert t (V' j ∩ (st.usedOut ∪ st.usedIn))) := by
            intro z hz; simp only [Finset.mem_inter, Finset.mem_insert] at hz ⊢
            rcases hz.2 with rfl | rfl | hz0
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨hz.1, hz0⟩)
          calc
            (V' j ∩ insert s (insert t (st.usedOut ∪ st.usedIn))).card
              ≤ (insert s (insert t (V' j ∩ (st.usedOut ∪ st.usedIn)))).card := Finset.card_le_card hsub
            _ ≤ (insert t (V' j ∩ (st.usedOut ∪ st.usedIn))).card + 1 := Finset.card_insert_le _ _
            _ ≤ (V' j ∩ (st.usedOut ∪ st.usedIn)).card + 2 := by
                have := Finset.card_insert_le t (V' j ∩ (st.usedOut ∪ st.usedIn)); omega
        have h1R : ((V' j \ (st1.usedOut ∪ st1.usedIn)).card : ℝ) +
            ((V' j ∩ (st1.usedOut ∪ st1.usedIn)).card : ℝ) = (m' : ℝ) := by exact_mod_cast h1
        have h2R : ((V' j ∩ (st1.usedOut ∪ st1.usedIn)).card : ℝ) ≤
            ((V' j ∩ (st.usedOut ∪ st.usedIn)).card : ℝ) + 2 := by exact_mod_cast h2
        have hwR : (w.length : ℝ) ≤ (K : ℝ) := by exact_mod_cast hwlen
        linarith
      intro i hi
      have hiNotBW : i ∉ Bad_walk := hwgood i hi
      have hiNotBad : i ∉ Bad := fun h => hiNotBW (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl h⟩)
      have hsiNotBad : σ i ∉ Bad := fun h => hiNotBW (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr h⟩)
      exact ⟨hgood_drop i hiNotBad, hgood_drop (σ i) hsiNotBad⟩
    obtain ⟨st2, hF12, hdone2, hcard2, hout2, hin2, hnotOut2, hnotIn2⟩ :=
      add_right_shift_walk hε0 hd hm_pos hG'sub hG'loop hV'sub hV'disj w hwnodup hwch st1 hroom_w
        (σ.symm b) a hwh hwl
    have hsNotOut : s ∉ st.usedOut := fun h => hsNotUsed (Finset.mem_union_left _ h)
    have htNotIn : t ∉ st.usedIn := fun h => htNotUsed (Finset.mem_union_right _ h)
    have hbal2 : ∀ i : Fin L, (V' i ∩ st2.usedOut).card = (V' (σ i) ∩ st2.usedIn).card := by
      intro i
      rw [hout2 i, hin2 i]
      have ho1 : (V' i ∩ st1.usedOut).card = (V' i ∩ st.usedOut).card + if i = a then 1 else 0 := by
        rw [hst1_out]; exact card_inter_insert_cluster hV'disj hsa hsNotOut i
      have hi1 : (V' (σ i) ∩ st1.usedIn).card = (V' (σ i) ∩ st.usedIn).card + if i = σ.symm b then 1 else 0 := by
        rw [hst1_in]
        have h := card_inter_insert_cluster hV'disj htb htNotIn (σ i)
        have hiff : σ i = b ↔ i = σ.symm b := by
          constructor
          · intro h1; rw [← h1, Equiv.symm_apply_apply]
          · intro h1; rw [h1, Equiv.apply_symm_apply]
        simpa [hiff] using h
      rw [ho1, hi1, st.hbal i]
      have ha_mem : a ∈ w := by
        obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.mp hwl; rw [hl']; simp
      have hb_mem : σ.symm b ∈ w := by
        cases w with
        | nil => simp at hwh
        | cons z zs => simp at hwh; subst hwh; exact List.mem_cons_self _ _
      by_cases hiw : i ∈ w <;> by_cases hia : i = a <;> by_cases hib : i = σ.symm b <;>
        simp_all <;> omega
    let st_mid : AbsorbState G σ V' :=
      { F := st2.F, doneExc := st2.doneExc, usedOut := st2.usedOut, usedIn := st2.usedIn
        hFsub := st2.hFsub, hFloop := st2.hFloop, hdoneSub := st2.hdoneSub
        hOutSub := st2.hOutSub, hInSub := st2.hInSub, hdisjUsed := st2.hdisjUsed
        hdOut := st2.hdOut, hdIn := st2.hdIn, hbal := hbal2, hreach := st2.hreach }
    have hcap_mid : ∀ i : Fin L, ((V' i ∩ (st_mid.usedOut ∪ st_mid.usedIn)).card : ℝ) ≤ η_use * (m' : ℝ) := by
      intro i
      by_cases hiBad : i ∈ Bad
      · -- `i ∈ Bad` ⇒ `i ∉ Bad_walk` is false, so `i ≠ a`, `σ.symm i ≠ σ.symm b` (i.e. `i ≠ b`), `i ∉ w`, `σ.symm i ∉ w`!
        have hiBW : i ∈ Bad_walk := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hiBad⟩
        have hsiBW : σ.symm i ∈ Bad_walk :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ (σ.symm i), Or.inr (by simpa using hiBad)⟩
        have hiNotW : i ∉ w := fun h => hwgood i h hiBW
        have hsiNotW : σ.symm i ∉ w := fun h => hwgood (σ.symm i) h hsiBW
        have hia : i ≠ a := fun h => haNotBad (h ▸ hiBW)
        have hib : i ≠ b := fun h => hsbNotBad (h ▸ hsiBW)
        have hOutEq : V' i ∩ st2.usedOut = V' i ∩ st.usedOut := by
          rw [hnotOut2 i hiNotW, hst1_out]
          exact inter_insert_cluster_of_ne hV'disj hsa hia
        have hInEq : V' i ∩ st2.usedIn = V' i ∩ st.usedIn := by
          have h1 := hnotIn2 (σ.symm i) hsiNotW
          rw [Equiv.apply_symm_apply] at h1
          rw [h1, hst1_in]
          exact inter_insert_cluster_of_ne hV'disj htb hib
        have hEq : V' i ∩ (st2.usedOut ∪ st2.usedIn) = V' i ∩ (st.usedOut ∪ st.usedIn) := by
          rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left, hOutEq, hInEq]
        change ((V' i ∩ (st2.usedOut ∪ st2.usedIn)).card : ℝ) ≤ η_use * (m' : ℝ)
        rw [hEq]
        exact hcap i
      · have hi_lt : ((V' i ∩ (st.usedOut ∪ st.usedIn)).card : ℝ) < (η_use / 2) * (m' : ℝ) := by
          by_contra hge; push_neg at hge
          exact hiBad (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩)
        have hOut_le : (V' i ∩ st2.usedOut).card ≤ (V' i ∩ st.usedOut).card + 2 := by
          rw [hout2 i, hst1_out, card_inter_insert_cluster hV'disj hsa hsNotOut i]
          split_ifs <;> omega
        have hIn_le : (V' i ∩ st2.usedIn).card ≤ (V' i ∩ st.usedIn).card + 2 := by
          have h1 := hin2 (σ.symm i)
          rw [Equiv.apply_symm_apply] at h1
          rw [h1, hst1_in, card_inter_insert_cluster hV'disj htb htNotIn i]
          split_ifs <;> omega
        have htot : (V' i ∩ (st2.usedOut ∪ st2.usedIn)).card ≤
            (V' i ∩ (st.usedOut ∪ st.usedIn)).card + 4 := by
          rw [card_inter_used_eq st2.hdisjUsed i, card_inter_used_eq st.hdisjUsed i]
          omega
        have htotR : ((V' i ∩ (st2.usedOut ∪ st2.usedIn)).card : ℝ) ≤
            ((V' i ∩ (st.usedOut ∪ st.usedIn)).card : ℝ) + 4 := by exact_mod_cast htot
        change ((V' i ∩ (st2.usedOut ∪ st2.usedIn)).card : ℝ) ≤ η_use * (m' : ℝ)
        linarith
    have hdone_mid : st_mid.doneExc = insert v st.doneExc := hdone2.trans hst1_done
    have hrest_sub : rest ⊆ (Finset.univ \ Finset.univ.biUnion V') \ st_mid.doneExc := by
      intro z hz
      have hz1 := htodo (Finset.mem_insert_of_mem hz)
      rw [Finset.mem_sdiff] at hz1 ⊢
      refine ⟨hz1.1, ?_⟩
      rw [hdone_mid, Finset.mem_insert]
      rintro (rfl | hz2)
      · exact hvNotRest hz
      · exact hz1.2 hz2
    have hU_mid : ((st_mid.usedOut ∪ st_mid.usedIn).card : ℝ) +
        ((2 * K * rest.card : ℕ) : ℝ) ≤ U_max := by
      have hK_pos : 1 ≤ K := by omega
      have hcard_mid : (st_mid.usedOut ∪ st_mid.usedIn).card ≤ (st.usedOut ∪ st.usedIn).card + 2 * K := by
        calc
          (st2.usedOut ∪ st2.usedIn).card ≤ (st1.usedOut ∪ st1.usedIn).card + 2 * (w.length - 1) := hcard2
          _ ≤ (st.usedOut ∪ st.usedIn).card + 2 + 2 * (w.length - 1) := by omega
          _ ≤ (st.usedOut ∪ st.usedIn).card + 2 * K := by omega
      have hcard_midR : ((st_mid.usedOut ∪ st_mid.usedIn).card : ℝ) ≤
          ((st.usedOut ∪ st.usedIn).card : ℝ) + ((2 * K : ℕ) : ℝ) := by exact_mod_cast hcard_mid
      have hcard_ins : (insert v rest).card = rest.card + 1 := Finset.card_insert_of_not_mem hvNotRest
      have hmul : 2 * K * (insert v rest).card = 2 * K * rest.card + 2 * K := by
        rw [hcard_ins]; ring
      have hmulR : ((2 * K * (insert v rest).card : ℕ) : ℝ) =
          ((2 * K * rest.card : ℕ) : ℝ) + ((2 * K : ℕ) : ℝ) := by exact_mod_cast hmul
      linarith
    obtain ⟨st', hFmid', hOmid', hImid', hdone', hcap'⟩ := ih st_mid hrest_sub hU_mid hcap_mid
    have hF_st_mid : st.F ⊆ st_mid.F := by
      have h1 : st.F ⊆ st1.F := by
        rw [hst1_F]
        exact (Finset.subset_insert (s, v) st.F).trans (Finset.subset_insert (v, t) _)
      exact h1.trans hF12
    have hO_st_mid : st.usedOut ⊆ st_mid.usedOut := by
      intro z hz
      have h1 : dOut st.F z = 1 := by rw [st.hdOut z]; simp [hz]
      have h3 : dOut st.F z ≤ dOut st_mid.F z :=
        Finset.card_le_card (Finset.filter_subset_filter _ hF_st_mid)
      rw [st_mid.hdOut z, hdone_mid] at h3
      have hzNotDone : z ∉ insert v st.doneExc := by
        rw [Finset.mem_insert]
        rintro (rfl | hz2)
        · exact (Finset.mem_sdiff.mp hvExc).2 (st.hOutSub hz)
        · exact (Finset.mem_sdiff.mp (st.hdoneSub hz2)).2 (st.hOutSub hz)
      by_contra hnot; simp only [h1, hzNotDone, hnot, or_self, ↓reduceIte] at h3; exact Nat.not_succ_le_zero 0 h3
    have hI_st_mid : st.usedIn ⊆ st_mid.usedIn := by
      intro z hz
      have h1 : dIn st.F z = 1 := by rw [st.hdIn z]; simp [hz]
      have h3 : dIn st.F z ≤ dIn st_mid.F z :=
        Finset.card_le_card (Finset.filter_subset_filter _ hF_st_mid)
      rw [st_mid.hdIn z, hdone_mid] at h3
      have hzNotDone : z ∉ insert v st.doneExc := by
        rw [Finset.mem_insert]
        rintro (rfl | hz2)
        · exact (Finset.mem_sdiff.mp hvExc).2 (st.hInSub hz)
        · exact (Finset.mem_sdiff.mp (st.hdoneSub hz2)).2 (st.hInSub hz)
      by_contra hnot; simp only [h1, hzNotDone, hnot, or_self, ↓reduceIte] at h3; exact Nat.not_succ_le_zero 0 h3
    refine ⟨st', hF_st_mid.trans hFmid', hO_st_mid.trans hOmid', hI_st_mid.trans hImid', ?_, hcap'⟩
    rw [hdone', hdone_mid, Finset.insert_union, Finset.union_insert]

end BuildPath

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Merge
