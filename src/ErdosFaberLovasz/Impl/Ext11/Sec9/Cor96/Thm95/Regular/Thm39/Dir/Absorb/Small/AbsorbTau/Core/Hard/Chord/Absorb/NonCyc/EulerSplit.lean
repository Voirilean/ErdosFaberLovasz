import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux

/-!
# Eulerian orientation for hierarchical 2-splitting (`EFL_HC_S9_ABSORB_NONCYC`)

Proves `exists_euler_orientation`: every finite indexed multigraph whose vertex degrees
are all even admits an orientation `dir : Fin n → Bool` with `orientOutDeg = orientInDeg`
at every vertex.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc

open scoped BigOperators

section EulerOrientation

variable {A : Type*} [DecidableEq A]

/-- Directed endpoints of edge `e` under orientation bit `b`: `true` keeps `(e.1, e.2)`,
`false` reverses to `(e.2, e.1)`. -/
def orientEdge (e : A × A) (b : Bool) : A × A :=
  if b then e else (e.2, e.1)

/-- Total undirected incidence degree of `u` in a finite set of indexed edges `S`. -/
def undirDeg {n : ℕ} (edge : Fin n → A × A) (S : Finset (Fin n)) (u : A) : ℕ :=
  (S.filter (fun i => (edge i).1 = u)).card + (S.filter (fun i => (edge i).2 = u)).card

/-- Out-degree of `u` under orientation `dir` restricted to edge index set `S`. -/
def orientOutDeg {n : ℕ} (edge : Fin n → A × A) (dir : Fin n → Bool)
    (S : Finset (Fin n)) (u : A) : ℕ :=
  (S.filter (fun i => (orientEdge (edge i) (dir i)).1 = u)).card

/-- In-degree of `u` under orientation `dir` restricted to edge index set `S`. -/
def orientInDeg {n : ℕ} (edge : Fin n → A × A) (dir : Fin n → Bool)
    (S : Finset (Fin n)) (u : A) : ℕ :=
  (S.filter (fun i => (orientEdge (edge i) (dir i)).2 = u)).card

lemma orientOut_add_orientIn {n : ℕ} (edge : Fin n → A × A) (dir : Fin n → Bool)
    (S : Finset (Fin n)) (u : A) :
    orientOutDeg edge dir S u + orientInDeg edge dir S u = undirDeg edge S u := by
  unfold orientOutDeg orientInDeg undirDeg
  have h1 : ∀ i : Fin n,
      (if (orientEdge (edge i) (dir i)).1 = u then 1 else 0) +
      (if (orientEdge (edge i) (dir i)).2 = u then 1 else 0) =
      (if (edge i).1 = u then 1 else 0) + (if (edge i).2 = u then 1 else 0) := by
    intro i; cases h : dir i <;> simp [orientEdge, h, add_comm]
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => h1 i)

private lemma mod_pred_succ {N k : ℕ} (hN : 0 < N) (hk : k < N) :
    ((k + N - 1) % N + 1) % N = k := by
  by_cases hk0 : k = 0
  · subst hk0
    have h1 : (0 + N - 1) % N = N - 1 := by
      rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show N - 1 + 1 = N by omega, Nat.mod_self]
  · have h1 : (k + N - 1) % N = k - 1 := by
      rw [show k + N - 1 = (k - 1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]

private lemma mod_succ_pred {N k : ℕ} (hN : 0 < N) (hk : k < N) :
    ((k + 1) % N + N - 1) % N = k := by
  by_cases hlast : k + 1 = N
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have h1 : (k + 1) % N = k + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, show k + 1 + N - 1 = k + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

private structure SimpleTrail {n : ℕ} (edge : Fin n → A × A) (S : Finset (Fin n)) where
  steps : List (Fin n × Bool)
  start : A
  mem_S : ∀ p ∈ steps, p.1 ∈ S
  nodup_idx : (steps.map Prod.fst).Nodup
  chain : ∀ (k : ℕ) (hk : k < steps.length),
    (orientEdge (edge (steps[k]'hk).1) (steps[k]'hk).2).1 =
      if h0 : k = 0 then start
      else (orientEdge (edge (steps[k - 1]'(by omega)).1)
        (steps[k - 1]'(by omega)).2).2

private def trailVertex {n : ℕ} {edge : Fin n → A × A} {S : Finset (Fin n)}
    (T : SimpleTrail edge S) (k : ℕ) (hk : k ≤ T.steps.length) : A :=
  if h0 : k = 0 then T.start
  else (orientEdge (edge (T.steps[k - 1]'(by omega)).1)
    (T.steps[k - 1]'(by omega)).2).2

omit [DecidableEq A] in
private lemma trail_step_endpoints {n : ℕ} {edge : Fin n → A × A} {S : Finset (Fin n)}
    (T : SimpleTrail edge S) (k : ℕ) (hk : k < T.steps.length) :
    orientEdge (edge (T.steps[k]'hk).1) (T.steps[k]'hk).2 =
      (trailVertex T k (Nat.le_of_lt hk), trailVertex T (k + 1) hk) := by
  ext
  · exact T.chain k hk
  · simp [trailVertex]

private lemma closed_cycle_balanced {n : ℕ} (edge : Fin n → A × A)
    (steps : List (Fin n × Bool)) (hlen : 0 < steps.length)
    (hchain : ∀ (k : ℕ) (hk : k < steps.length),
      (orientEdge (edge (steps[k]'hk).1) (steps[k]'hk).2).2 =
        (orientEdge (edge (steps[(k + 1) % steps.length]'(Nat.mod_lt _ hlen)).1)
          (steps[(k + 1) % steps.length]'(Nat.mod_lt _ hlen)).2).1)
    (u : A) :
    (Finset.univ.filter (fun k : Fin steps.length =>
      (orientEdge (edge (steps[k.1]'k.2).1) (steps[k.1]'k.2).2).1 = u)).card =
    (Finset.univ.filter (fun k : Fin steps.length =>
      (orientEdge (edge (steps[k.1]'k.2).1) (steps[k.1]'k.2).2).2 = u)).card := by
  refine Finset.card_bij
    (fun k _ => ⟨(k.1 + steps.length - 1) % steps.length, Nat.mod_lt _ hlen⟩) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [hchain _ (Nat.mod_lt _ hlen)]
    have hmod : ((k.1 + steps.length - 1) % steps.length + 1) % steps.length = k.1 :=
      mod_pred_succ hlen k.2
    simpa [hmod] using hk
  · intro k1 _ k2 _ h
    have hval : (k1.1 + steps.length - 1) % steps.length =
        (k2.1 + steps.length - 1) % steps.length := congrArg Fin.val h
    ext
    rw [← mod_pred_succ hlen k1.2, ← mod_pred_succ hlen k2.2, hval]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨⟨(k.1 + 1) % steps.length, Nat.mod_lt _ hlen⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hchain k.1 k.2]; exact hk
    · ext; exact mod_succ_pred hlen k.2

private lemma exists_balanced_cycle {n : ℕ} (edge : Fin n → A × A)
    (S : Finset (Fin n)) (hne : S.Nonempty)
    (heven : ∀ u : A, Even (undirDeg edge S u)) :
    ∃ (C : Finset (Fin n)) (dirC : Fin n → Bool),
      C.Nonempty ∧ C ⊆ S ∧
      ∀ u : A, orientOutDeg edge dirC C u = orientInDeg edge dirC C u := by
  classical
  let P (k : ℕ) : Prop := ∃ T : SimpleTrail edge S, T.steps.length = k ∧
    ∀ a b : ℕ, (ha : a < T.steps.length) → (hb : b < T.steps.length) →
      trailVertex T a (Nat.le_of_lt ha) = trailVertex T b (Nat.le_of_lt hb) → a = b
  have hP1 : P 1 := by
    obtain ⟨i0, hi0⟩ := hne
    refine ⟨⟨[(i0, true)], (edge i0).1, ?_, by simp, ?_⟩, rfl, ?_⟩
    · intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact hi0
    · intro k hk; have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simp [orientEdge]
    · intro a b ha hb _; simp at ha hb; omega
  have hPub : ∀ k, P k → k ≤ S.card := by
    rintro k ⟨T, rfl, _⟩
    have hsub : (T.steps.map Prod.fst).toFinset ⊆ S := by
      intro i hi; rw [List.mem_toFinset, List.mem_map] at hi
      obtain ⟨p, hp, rfl⟩ := hi; exact T.mem_S p hp
    calc T.steps.length = (T.steps.map Prod.fst).length := by simp
      _ = (T.steps.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup T.nodup_idx).symm
      _ ≤ S.card := Finset.card_le_card hsub
  let Mset := (Finset.range (S.card + 1)).filter P
  have hMne : Mset.Nonempty := ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
    have := hPub 1 hP1; omega), hP1⟩⟩
  let m := Mset.max' hMne
  have hm_P : P m := (Finset.mem_filter.1 (Finset.max'_mem Mset hMne)).2
  have hm_ge1 : 1 ≤ m := Finset.le_max' Mset 1 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
    have := hPub 1 hP1; omega), hP1⟩)
  obtain ⟨T, hTm, hTinj⟩ := hm_P
  let vend := trailVertex T T.steps.length (le_refl _)
  have hrevisit : ∃ j : ℕ, ∃ hj : j < T.steps.length,
      trailVertex T j (Nat.le_of_lt hj) = vend := by
    by_contra hno
    push_neg at hno
    let Tidx : Finset (Fin n) := (T.steps.map Prod.fst).toFinset
    have hTidx_sub : Tidx ⊆ S := by
      intro i hi; rw [List.mem_toFinset, List.mem_map] at hi
      obtain ⟨p, hp, rfl⟩ := hi; exact T.mem_S p hp
    have hTidx_deg : undirDeg edge Tidx vend = 1 := by
      let dirT : Fin n → Bool := fun i =>
        match T.steps.find? (fun p => p.1 == i) with
        | some p => p.2
        | none => true
      have hdirT : ∀ (k : ℕ) (hk : k < T.steps.length),
          dirT (T.steps[k]'hk).1 = (T.steps[k]'hk).2 := by
        intro k hk
        dsimp only [dirT]
        have hmem : T.steps[k]'hk ∈ T.steps := List.getElem_mem hk
        cases h : T.steps.find? (fun q => q.1 == (T.steps[k]'hk).1) with
        | none =>
          exfalso; have := List.find?_eq_none.1 h (T.steps[k]'hk) hmem; simp at this
        | some p =>
          have hp_mem : p ∈ T.steps := List.mem_of_find?_eq_some h
          have hp_eq : p.1 = (T.steps[k]'hk).1 := by simpa using List.find?_some h
          obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.1 hp_mem
          have hk'_eq : k' = k := by
            have hnodup := T.nodup_idx
            rw [List.nodup_iff_injective_getElem] at hnodup
            have h1 : (T.steps.map Prod.fst)[k']'(by simp [hk']) =
                (T.steps.map Prod.fst)[k]'(by simp [hk]) := by simp [hp_eq]
            exact congrArg Fin.val (hnodup (a₁ := ⟨k', by simp [hk']⟩) (a₂ := ⟨k, by simp [hk]⟩) h1)
          subst hk'_eq; rfl
      rw [← orientOut_add_orientIn edge dirT Tidx vend]
      have hout0 : orientOutDeg edge dirT Tidx vend = 0 := by
        unfold orientOutDeg
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi
        rw [List.mem_toFinset, List.mem_map] at hi
        obtain ⟨p, hp, rfl⟩ := hi
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
        rw [hdirT k hk, trail_step_endpoints T k hk]
        exact hno k hk
      have hin1 : orientInDeg edge dirT Tidx vend = 1 := by
        unfold orientInDeg
        let ilast := (T.steps[T.steps.length - 1]'(by omega)).1
        have hfilt : Tidx.filter (fun i => (orientEdge (edge i) (dirT i)).2 = vend) = {ilast} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hi, hhead⟩
            rw [List.mem_toFinset, List.mem_map] at hi
            obtain ⟨p, hp, rfl⟩ := hi
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
            rw [hdirT k hk, trail_step_endpoints T k hk] at hhead
            dsimp only at hhead
            by_cases hklast : k + 1 = T.steps.length
            · have : k = T.steps.length - 1 := by omega
              subst this; rfl
            · exact absurd hhead (hno (k + 1) (by omega))
          · rintro rfl
            refine ⟨?_, ?_⟩
            · rw [List.mem_toFinset, List.mem_map]
              exact ⟨T.steps[T.steps.length - 1]'(by omega), List.getElem_mem _, rfl⟩
            · rw [hdirT (T.steps.length - 1) (by omega),
                trail_step_endpoints T (T.steps.length - 1) (by omega)]
              have hlen1 : T.steps.length - 1 + 1 = T.steps.length := by omega
              simp [vend, trailVertex, hlen1]
        rw [hfilt, Finset.card_singleton]
      omega
    have hrem_pos : 0 < undirDeg edge (S \ Tidx) vend := by
      have hsplit : undirDeg edge S vend = undirDeg edge Tidx vend + undirDeg edge (S \ Tidx) vend := by
        unfold undirDeg
        have h1 := Finset.card_union_of_disjoint
          (s := Tidx.filter (fun i => (edge i).1 = vend))
          (t := (S \ Tidx).filter (fun i => (edge i).1 = vend))
          (Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have h2 := Finset.card_union_of_disjoint
          (s := Tidx.filter (fun i => (edge i).2 = vend))
          (t := (S \ Tidx).filter (fun i => (edge i).2 = vend))
          (Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        rw [← Finset.filter_union, Finset.union_sdiff_of_subset hTidx_sub] at h1 h2
        omega
      obtain ⟨r, hr⟩ := heven vend; omega
    have hex_next : ∃ inext ∈ S \ Tidx, (edge inext).1 = vend ∨ (edge inext).2 = vend := by
      unfold undirDeg at hrem_pos
      by_cases h1 : 0 < ((S \ Tidx).filter (fun i => (edge i).1 = vend)).card
      · obtain ⟨i, hi⟩ := Finset.card_pos.1 h1
        exact ⟨i, (Finset.mem_filter.1 hi).1, Or.inl (Finset.mem_filter.1 hi).2⟩
      · have h2 : 0 < ((S \ Tidx).filter (fun i => (edge i).2 = vend)).card := by omega
        obtain ⟨i, hi⟩ := Finset.card_pos.1 h2
        exact ⟨i, (Finset.mem_filter.1 hi).1, Or.inr (Finset.mem_filter.1 hi).2⟩
    obtain ⟨inext, hinext_mem, hinext_inc⟩ := hex_next
    let bnext : Bool := decide ((edge inext).1 = vend)
    have hbnext_fst : (orientEdge (edge inext) bnext).1 = vend := by
      rcases hinext_inc with h1 | h2
      · simp [bnext, orientEdge, h1]
      · by_cases h1 : (edge inext).1 = vend <;> simp [bnext, orientEdge, h1, h2]
    have hinext_S : inext ∈ S := (Finset.mem_sdiff.1 hinext_mem).1
    have hinext_not_T : inext ∉ T.steps.map Prod.fst := fun h =>
      (Finset.mem_sdiff.1 hinext_mem).2 (List.mem_toFinset.2 h)
    let T' : SimpleTrail edge S := {
      steps := T.steps ++ [(inext, bnext)]
      start := T.start
      mem_S := by
        intro p hp
        rcases List.mem_append.1 hp with hpT | hp1
        · exact T.mem_S p hpT
        · simp only [List.mem_singleton] at hp1; rw [hp1]; exact hinext_S
      nodup_idx := by
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨T.nodup_idx, List.nodup_singleton _, ?_⟩
        intro a ha hb; simp only [List.mem_singleton] at hb
        exact hinext_not_T (hb ▸ ha)
      chain := by
        intro k hk
        have hlen' : (T.steps ++ [(inext, bnext)]).length = T.steps.length + 1 := by simp
        by_cases hkT : k < T.steps.length
        · rw [List.getElem_append_left hkT]
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceDIte]; simpa [hk0] using T.chain 0 (by omega)
          · simp only [hk0, ↓reduceDIte]
            rw [List.getElem_append_left (by omega)]
            simpa [hk0] using T.chain k hkT
        · have hkeq : k = T.steps.length := by omega
          have hne0 : k ≠ 0 := by omega
          simp only [hne0, ↓reduceDIte]
          have h1 : (T.steps ++ [(inext, bnext)])[k]'hk = (inext, bnext) := by
            subst hkeq; simp
          have h2 : (T.steps ++ [(inext, bnext)])[k - 1]'(by omega) =
              T.steps[T.steps.length - 1]'(by omega) := by
            rw [List.getElem_append_left (by omega)]; simp [hkeq]
          rw [h1, h2, hbnext_fst]
          simp [vend, trailVertex, show T.steps.length ≠ 0 by omega]
    }
    have hPm1 : P (m + 1) := by
      refine ⟨T', by simp [T', hTm], ?_⟩
      intro a b ha hb hab
      have hTv : ∀ c (hc : c ≤ T.steps.length),
          trailVertex T' c (by simp [T']; omega) = trailVertex T c hc := by
        intro c hc
        by_cases hc0 : c = 0
        · simp [trailVertex, T', hc0]
        · simp only [trailVertex, hc0, ↓reduceDIte, T']
          rw [List.getElem_append_left (by omega)]
      simp only [T', List.length_append, List.length_singleton] at ha hb
      rw [hTv a (by omega), hTv b (by omega)] at hab
      by_cases haT : a < T.steps.length <;> by_cases hbT : b < T.steps.length
      · exact hTinj a b haT hbT hab
      · have hbeq : b = T.steps.length := by omega
        subst hbeq; exact absurd hab (hno a haT)
      · have haeq : a = T.steps.length := by omega
        subst haeq; exact absurd hab.symm (hno b hbT)
      · omega
    have hm1_le : m + 1 ≤ m := Finset.le_max' Mset (m + 1) (Finset.mem_filter.2
      ⟨Finset.mem_range.2 (by have := hPub (m + 1) hPm1; omega), hPm1⟩)
    omega
  obtain ⟨j, hj, hj_eq⟩ := hrevisit
  let cycSteps : List (Fin n × Bool) := T.steps.drop j
  have hcyc_len : 0 < cycSteps.length := by simp [cycSteps]; omega
  have hcyc_nodup : (cycSteps.map Prod.fst).Nodup := by
    rw [show cycSteps.map Prod.fst = (T.steps.map Prod.fst).drop j by simp [cycSteps]]
    exact T.nodup_idx.drop
  let C : Finset (Fin n) := (cycSteps.map Prod.fst).toFinset
  have hC_ne : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard : C.card = 0 := by rw [hemp]; rfl
    rw [List.toFinset_card_of_nodup hcyc_nodup, List.length_map] at hcard; omega
  have hC_sub : C ⊆ S := by
    intro i hi; rw [List.mem_toFinset, List.mem_map] at hi
    obtain ⟨p, hp, rfl⟩ := hi; exact T.mem_S p (List.mem_of_mem_drop hp)
  let dirC : Fin n → Bool := fun i =>
    match cycSteps.find? (fun p => p.1 == i) with
    | some p => p.2
    | none => true
  have hdirC : ∀ (k : ℕ) (hk : k < cycSteps.length),
      dirC (cycSteps[k]'hk).1 = (cycSteps[k]'hk).2 := by
    intro k hk
    dsimp only [dirC]
    have hmem : cycSteps[k]'hk ∈ cycSteps := List.getElem_mem hk
    cases h : cycSteps.find? (fun q => q.1 == (cycSteps[k]'hk).1) with
    | none =>
      exfalso; have := List.find?_eq_none.1 h (cycSteps[k]'hk) hmem; simp at this
    | some p =>
      have hp_mem : p ∈ cycSteps := List.mem_of_find?_eq_some h
      have hp_eq : p.1 = (cycSteps[k]'hk).1 := by simpa using List.find?_some h
      obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.1 hp_mem
      have hkeq : k' = k := by
        rw [List.nodup_iff_injective_getElem] at hcyc_nodup
        have h1 : (cycSteps.map Prod.fst)[k']'(by simp [hk']) =
            (cycSteps.map Prod.fst)[k]'(by simp [hk]) := by simp [hp_eq]
        exact congrArg Fin.val (hcyc_nodup (a₁ := ⟨k', by simp [hk']⟩) (a₂ := ⟨k, by simp [hk]⟩) h1)
      subst hkeq; rfl
  have hcyc_chain : ∀ (k : ℕ) (hk : k < cycSteps.length),
      (orientEdge (edge (cycSteps[k]'hk).1) (cycSteps[k]'hk).2).2 =
        (orientEdge (edge (cycSteps[(k + 1) % cycSteps.length]'(Nat.mod_lt _ hcyc_len)).1)
          (cycSteps[(k + 1) % cycSteps.length]'(Nat.mod_lt _ hcyc_len)).2).1 := by
    intro k hk
    have hlen_eq : cycSteps.length = T.steps.length - j := List.length_drop _ _
    have hjk : j + k < T.steps.length := by omega
    have hget1 : cycSteps[k]'hk = T.steps[j + k]'hjk := (List.getElem_drop' T.steps hjk).symm
    rw [hget1, trail_step_endpoints T (j + k) hjk]
    by_cases hlast : k + 1 = cycSteps.length
    · have hmod : (k + 1) % cycSteps.length = 0 := by rw [hlast, Nat.mod_self]
      have hget2 : cycSteps[(k + 1) % cycSteps.length]'(Nat.mod_lt _ hcyc_len) = T.steps[j]'hj := by
        simp only [cycSteps, hmod]
        simpa using (List.getElem_drop' T.steps (i := j) (j := 0) (by omega)).symm
      rw [hget2, trail_step_endpoints T j hj]
      have htop : j + k + 1 = T.steps.length := by omega
      simpa [vend, htop] using hj_eq.symm
    · have hmod : (k + 1) % cycSteps.length = k + 1 := Nat.mod_eq_of_lt (by omega)
      have hjk1 : j + (k + 1) < T.steps.length := by omega
      have hget2 : cycSteps[(k + 1) % cycSteps.length]'(Nat.mod_lt _ hcyc_len) =
          T.steps[j + (k + 1)]'hjk1 := by
        simp only [cycSteps, hmod]
        exact (List.getElem_drop' T.steps hjk1).symm
      rw [hget2, trail_step_endpoints T (j + (k + 1)) hjk1]
      simp [show j + k + 1 = j + (k + 1) by omega]
  refine ⟨C, dirC, hC_ne, hC_sub, ?_⟩
  intro u
  have hbij_out : orientOutDeg edge dirC C u =
      (Finset.univ.filter (fun k : Fin cycSteps.length =>
        (orientEdge (edge (cycSteps[k.1]'k.2).1) (cycSteps[k.1]'k.2).2).1 = u)).card := by
    unfold orientOutDeg; symm
    refine Finset.card_bij (fun k _ => (cycSteps[k.1]'k.2).1) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨?_, ?_⟩
      · rw [List.mem_toFinset, List.mem_map]; exact ⟨cycSteps[k.1]'k.2, List.getElem_mem k.2, rfl⟩
      · rw [hdirC k.1 k.2]; exact hk
    · intro k1 _ k2 _ h
      rw [List.nodup_iff_injective_getElem] at hcyc_nodup
      have h1 : (cycSteps.map Prod.fst)[k1.1]'(by simp [k1.2]) =
          (cycSteps.map Prod.fst)[k2.1]'(by simp [k2.2]) := by simp [h]
      have h2 := hcyc_nodup (a₁ := ⟨k1.1, by simp [k1.2]⟩) (a₂ := ⟨k2.1, by simp [k2.2]⟩) h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    · intro i hi
      simp only [Finset.mem_filter] at hi
      rw [List.mem_toFinset, List.mem_map] at hi
      obtain ⟨⟨p, hp, rfl⟩, hu⟩ := hi
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
      refine ⟨⟨k, hk⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [← hdirC k hk]
  have hbij_in : orientInDeg edge dirC C u =
      (Finset.univ.filter (fun k : Fin cycSteps.length =>
        (orientEdge (edge (cycSteps[k.1]'k.2).1) (cycSteps[k.1]'k.2).2).2 = u)).card := by
    unfold orientInDeg; symm
    refine Finset.card_bij (fun k _ => (cycSteps[k.1]'k.2).1) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨?_, ?_⟩
      · rw [List.mem_toFinset, List.mem_map]; exact ⟨cycSteps[k.1]'k.2, List.getElem_mem k.2, rfl⟩
      · rw [hdirC k.1 k.2]; exact hk
    · intro k1 _ k2 _ h
      rw [List.nodup_iff_injective_getElem] at hcyc_nodup
      have h1 : (cycSteps.map Prod.fst)[k1.1]'(by simp [k1.2]) =
          (cycSteps.map Prod.fst)[k2.1]'(by simp [k2.2]) := by simp [h]
      have h2 := hcyc_nodup (a₁ := ⟨k1.1, by simp [k1.2]⟩) (a₂ := ⟨k2.1, by simp [k2.2]⟩) h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    · intro i hi
      simp only [Finset.mem_filter] at hi
      rw [List.mem_toFinset, List.mem_map] at hi
      obtain ⟨⟨p, hp, rfl⟩, hu⟩ := hi
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
      refine ⟨⟨k, hk⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [← hdirC k hk]
  rw [hbij_out, hbij_in]
  exact closed_cycle_balanced edge cycSteps hcyc_len hcyc_chain u

/-- Every finite indexed multigraph whose vertex degrees are all even admits an Eulerian
orientation `dir : Fin n → Bool` with `orientOutDeg = orientInDeg` at every vertex. -/
theorem exists_euler_orientation {n : ℕ} (edge : Fin n → A × A)
    (S : Finset (Fin n)) (heven : ∀ u : A, Even (undirDeg edge S u)) :
    ∃ dir : Fin n → Bool,
      ∀ u : A, orientOutDeg edge dir S u = orientInDeg edge dir S u := by
  classical
  generalize hk : S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨C, dirC, hCne, hCsub, hCbal⟩ := exists_balanced_cycle edge S hne heven
      have hrem_lt : (S \ C).card < k := by
        have h1 : C.card + (S \ C).card = S.card := by
          rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset hCsub]
        have hCpos : 0 < C.card := Finset.card_pos.2 hCne
        omega
      have hrem_even : ∀ u : A, Even (undirDeg edge (S \ C) u) := by
        intro u
        have hsplit : undirDeg edge S u = undirDeg edge C u + undirDeg edge (S \ C) u := by
          unfold undirDeg
          have h1 := Finset.card_union_of_disjoint
            (s := C.filter (fun i => (edge i).1 = u))
            (t := (S \ C).filter (fun i => (edge i).1 = u))
            (Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          have h2 := Finset.card_union_of_disjoint
            (s := C.filter (fun i => (edge i).2 = u))
            (t := (S \ C).filter (fun i => (edge i).2 = u))
            (Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          rw [← Finset.filter_union, Finset.union_sdiff_of_subset hCsub] at h1 h2
          omega
        have hCeven : Even (undirDeg edge C u) := by
          rw [← orientOut_add_orientIn edge dirC C u, hCbal u]
          exact ⟨orientInDeg edge dirC C u, rfl⟩
        obtain ⟨r, hr⟩ := heven u; obtain ⟨c, hc⟩ := hCeven
        exact ⟨r - c, by omega⟩
      obtain ⟨dirR, hRbal⟩ := ih (S \ C).card hrem_lt (S \ C) hrem_even rfl
      let dir : Fin n → Bool := fun i => if i ∈ C then dirC i else dirR i
      refine ⟨dir, fun u => ?_⟩
      have hout : orientOutDeg edge dir S u =
          orientOutDeg edge dirC C u + orientOutDeg edge dirR (S \ C) u := by
        unfold orientOutDeg
        have h1 := Finset.card_union_of_disjoint
          (s := C.filter (fun i => (orientEdge (edge i) (dir i)).1 = u))
          (t := (S \ C).filter (fun i => (orientEdge (edge i) (dir i)).1 = u))
          (Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        rw [← Finset.filter_union, Finset.union_sdiff_of_subset hCsub] at h1
        rw [h1]; congr 1
        · apply congrArg Finset.card; apply Finset.filter_congr; intro i hi; simp [dir, hi]
        · apply congrArg Finset.card; apply Finset.filter_congr
          intro i hi; simp [dir, (Finset.mem_sdiff.1 hi).2]
      have hin : orientInDeg edge dir S u =
          orientInDeg edge dirC C u + orientInDeg edge dirR (S \ C) u := by
        unfold orientInDeg
        have h1 := Finset.card_union_of_disjoint
          (s := C.filter (fun i => (orientEdge (edge i) (dir i)).2 = u))
          (t := (S \ C).filter (fun i => (orientEdge (edge i) (dir i)).2 = u))
          (Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        rw [← Finset.filter_union, Finset.union_sdiff_of_subset hCsub] at h1
        rw [h1]; congr 1
        · apply congrArg Finset.card; apply Finset.filter_congr; intro i hi; simp [dir, hi]
        · apply congrArg Finset.card; apply Finset.filter_congr
          intro i hi; simp [dir, (Finset.mem_sdiff.1 hi).2]
      rw [hout, hin, hCbal u, hRbal u]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨fun _ => true, fun _ => by simp [orientOutDeg, orientInDeg]⟩

end EulerOrientation

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc
