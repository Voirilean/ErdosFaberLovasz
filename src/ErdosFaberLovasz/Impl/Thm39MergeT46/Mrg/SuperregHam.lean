import Mathlib

/-!
# Directed Hamilton cycles in superregular-like digraphs

We prove that a digraph `H` on `Fin m` satisfying two combinatorial properties:
1. between any two vertex sets `X, Y` of size at least `k`, there is an arc from `X` to `Y`,
2. every vertex has out-degree and in-degree at least `10 * k + 6`,

with `1 ≤ k` and `4 * k + 2 ≤ m`, contains a directed Hamilton cycle.

The proof has three elementary steps:
* A DFS traversal yields a directed path of length at least `m - 2 * k`.
* The edge-between-large-sets property closes this path into a directed cycle of length
  at least `m - 4 * k`.
* Remaining vertices are absorbed into the cycle one by one using a 3-interval cyclic
  partition and a 3-arc splice.
-/

namespace ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.SuperregHam

open scoped BigOperators

section Definitions

variable {m : ℕ}

/-- A reverse-ordered directed path in `H` (the head is the current tip). -/
def IsRevPath (H : Finset (Fin m × Fin m)) : List (Fin m) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => (b, a) ∈ H ∧ IsRevPath H (b :: t)

/-- A forward-ordered directed path in `H`. -/
def IsDirPath (H : Finset (Fin m × Fin m)) (P : List (Fin m)) : Prop :=
  P.Nodup ∧ ∀ (i : ℕ) (hi : i + 1 < P.length), (P[i]'(by omega), P[i + 1]'hi) ∈ H

/-- A directed cycle in `H`, represented as a duplicate-free nonempty list. -/
def IsDirCycle (H : Finset (Fin m × Fin m)) (C : List (Fin m)) : Prop :=
  C.Nodup ∧ ∃ hpos : 0 < C.length,
    ∀ i : Fin C.length,
      (C[i.1]'i.2, C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hpos)) ∈ H

end Definitions

section PathFromDFS

variable {m : ℕ}

private lemma isRevPath_tail {H : Finset (Fin m × Fin m)} {a : Fin m} {P : List (Fin m)}
    (h : IsRevPath H (a :: P)) : IsRevPath H P := by
  cases P with
  | nil => trivial
  | cons b t => exact h.2

private lemma isRevPath_getElem {H : Finset (Fin m × Fin m)} :
    ∀ (P : List (Fin m)), IsRevPath H P →
      ∀ (i : ℕ) (hi : i + 1 < P.length), (P[i + 1]'hi, P[i]'(by omega)) ∈ H
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | a :: b :: t, ⟨hab, ht⟩, 0, _ => hab
  | a :: b :: t, ⟨_, ht⟩, i + 1, hi =>
      isRevPath_getElem (b :: t) ht i (by simpa using hi)

private lemma isDirPath_reverse_of_isRevPath {H : Finset (Fin m × Fin m)} {P : List (Fin m)}
    (hnodup : P.Nodup) (hrev : IsRevPath H P) : IsDirPath H P.reverse := by
  refine ⟨List.nodup_reverse.mpr hnodup, ?_⟩
  intro i hi
  rw [List.length_reverse] at hi
  have h1 : P.reverse[i]'(by rw [List.length_reverse]; omega) =
      P[P.length - 1 - i]'(by omega) := List.getElem_reverse _
  have h2 : P.reverse[i + 1]'(by rw [List.length_reverse]; omega) =
      P[P.length - 1 - (i + 1)]'(by omega) := List.getElem_reverse _
  rw [h1, h2]
  have hlt : P.length - 1 - (i + 1) + 1 < P.length := by omega
  have hmem := isRevPath_getElem P hrev (P.length - 1 - (i + 1)) hlt
  convert hmem using 2
  congr 1
  omega

private lemma dfs_aux (H : Finset (Fin m × Fin m)) (k : ℕ)
    (hEdge : ∀ X Y : Finset (Fin m), k ≤ X.card → k ≤ Y.card → ∃ u ∈ X, ∃ v ∈ Y, (u, v) ∈ H) :
    ∀ (n : ℕ) (B W : Finset (Fin m)) (P : List (Fin m)),
      2 * W.card + P.length ≤ n →
      B.card ≤ k →
      P.Nodup →
      IsRevPath H P →
      Disjoint B W →
      Disjoint B P.toFinset →
      Disjoint W P.toFinset →
      B ∪ W ∪ P.toFinset = Finset.univ →
      (∀ b ∈ B, ∀ w ∈ W, (b, w) ∉ H) →
      ∃ Q : List (Fin m), Q.Nodup ∧ IsRevPath H Q ∧ m ≤ Q.length + 2 * k := by
  intro n
  induction n with
  | zero =>
    intro B W P hmeas hBk hnodup hrev _ _ _ huniv _
    have hW0 : W.card = 0 := by omega
    have hP0 : P.length = 0 := by omega
    refine ⟨P, hnodup, hrev, ?_⟩
    have hm : m = (B ∪ W ∪ P.toFinset).card := by rw [huniv]; simp
    have hle : (B ∪ W ∪ P.toFinset).card ≤ B.card + W.card + P.toFinset.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hPcard : P.toFinset.card ≤ P.length := List.toFinset_card_le P
    omega
  | succ n ih =>
    intro B W P hmeas hBk hnodup hrev hBW hBP hWP huniv hno
    by_cases hWempty : W = ∅
    · refine ⟨P, hnodup, hrev, ?_⟩
      have hm : m = (B ∪ W ∪ P.toFinset).card := by rw [huniv]; simp
      have hW0 : W.card = 0 := by rw [hWempty]; simp
      have hle : (B ∪ W ∪ P.toFinset).card ≤ B.card + W.card + P.toFinset.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have hPcard : P.toFinset.card ≤ P.length := List.toFinset_card_le P
      omega
    · by_cases hBeq : B.card = k
      · have hWlt : W.card < k := by
          by_contra hge
          push_neg at hge
          obtain ⟨b, hb, w, hw, hbw⟩ := hEdge B W (by omega) hge
          exact hno b hb w hw hbw
        refine ⟨P, hnodup, hrev, ?_⟩
        have hm : m = (B ∪ W ∪ P.toFinset).card := by rw [huniv]; simp
        have hle : (B ∪ W ∪ P.toFinset).card ≤ B.card + W.card + P.toFinset.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have hPcard : P.toFinset.card ≤ P.length := List.toFinset_card_le P
        omega
      · have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWempty
        have hBlt : B.card < k := by omega
        cases P with
        | nil =>
          obtain ⟨w, hw⟩ := hWne
          apply ih B (W.erase w) [w]
          · have : (W.erase w).card = W.card - 1 := Finset.card_erase_of_mem hw
            have hWpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨w, hw⟩
            simp only [List.length_singleton]
            omega
          · exact hBk
          · exact List.nodup_singleton w
          · trivial
          · exact hBW.mono_right (Finset.erase_subset w W)
          · simp only [List.toFinset_cons, List.toFinset_nil, insert_emptyc_eq,
              Finset.disjoint_singleton_right]
            exact Finset.disjoint_right.mp hBW hw
          · simp only [List.toFinset_cons, List.toFinset_nil, insert_emptyc_eq,
              Finset.disjoint_singleton_right]
            exact Finset.not_mem_erase w W
          · ext x
            simp only [Finset.mem_union, List.toFinset_cons, List.toFinset_nil,
              Finset.mem_insert, Finset.not_mem_empty, or_false, Finset.mem_erase,
              Finset.mem_univ, iff_true]
            have hx : x ∈ B ∪ W ∪ ([] : List (Fin m)).toFinset := by rw [huniv]; simp
            simp only [Finset.mem_union, List.toFinset_nil, Finset.not_mem_empty, or_false] at hx
            rcases hx with hxB | hxW
            · exact Or.inl (Or.inl hxB)
            · by_cases hxw : x = w
              · exact Or.inr hxw
              · exact Or.inl (Or.inr ⟨hxw, hxW⟩)
          · intro b hb u hu
            exact hno b hb u (Finset.mem_of_mem_erase hu)
        | cons p rest =>
          by_cases hex : ∃ w ∈ W, (p, w) ∈ H
          · obtain ⟨w, hw, hpw⟩ := hex
            have hw_not_P : w ∉ (p :: rest) := by
              intro hmem
              exact Finset.disjoint_left.mp hWP hw (List.mem_toFinset.mpr hmem)
            apply ih B (W.erase w) (w :: p :: rest)
            · have : (W.erase w).card = W.card - 1 := Finset.card_erase_of_mem hw
              have hWpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨w, hw⟩
              simp only [List.length_cons] at hmeas ⊢
              omega
            · exact hBk
            · exact List.nodup_cons.mpr ⟨hw_not_P, hnodup⟩
            · exact ⟨hpw, hrev⟩
            · exact hBW.mono_right (Finset.erase_subset w W)
            · rw [List.toFinset_cons, Finset.disjoint_insert_right]
              exact ⟨Finset.disjoint_right.mp hBW hw, hBP⟩
            · rw [List.toFinset_cons, Finset.disjoint_insert_right]
              exact ⟨Finset.not_mem_erase w W, hWP.mono_left (Finset.erase_subset w W)⟩
            · ext x
              simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert,
                Finset.mem_erase, Finset.mem_univ, iff_true]
              have hx : x ∈ B ∪ W ∪ (p :: rest).toFinset := by rw [huniv]; simp
              simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at hx
              rcases hx with (hxB | hxW) | hxP
              · exact Or.inl (Or.inl hxB)
              · by_cases hxw : x = w
                · exact Or.inr (Or.inl hxw)
                · exact Or.inl (Or.inr ⟨hxw, hxW⟩)
              · exact Or.inr (Or.inr hxP)
            · intro b hb u hu
              exact hno b hb u (Finset.mem_of_mem_erase hu)
          · push_neg at hex
            have hp_not_B : p ∉ B :=
              Finset.disjoint_right.mp hBP (List.mem_toFinset.mpr (List.mem_cons_self p rest))
            have hp_not_W : p ∉ W :=
              Finset.disjoint_right.mp hWP (List.mem_toFinset.mpr (List.mem_cons_self p rest))
            have hp_not_rest : p ∉ rest := (List.nodup_cons.mp hnodup).1
            apply ih (insert p B) W rest
            · simp only [List.length_cons] at hmeas
              omega
            · rw [Finset.card_insert_of_not_mem hp_not_B]
              omega
            · exact (List.nodup_cons.mp hnodup).2
            · exact isRevPath_tail hrev
            · rw [Finset.disjoint_insert_left]
              exact ⟨hp_not_W, hBW⟩
            · rw [Finset.disjoint_insert_left]
              refine ⟨by simpa using hp_not_rest, ?_⟩
              exact hBP.mono_right (by intro x hx; exact List.mem_toFinset.mpr (List.mem_cons_of_mem p (List.mem_toFinset.mp hx)))
            · exact hWP.mono_right (by intro x hx; exact List.mem_toFinset.mpr (List.mem_cons_of_mem p (List.mem_toFinset.mp hx)))
            · ext x
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
              have hx : x ∈ B ∪ W ∪ (p :: rest).toFinset := by rw [huniv]; simp
              simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at hx
              rcases hx with (hxB | hxW) | (hxp | hxrest)
              · exact Or.inl (Or.inl (Or.inr hxB))
              · exact Or.inl (Or.inr hxW)
              · exact Or.inl (Or.inl (Or.inl hxp))
              · exact Or.inr hxrest
            · intro b hb w hw
              rcases Finset.mem_insert.mp hb with rfl | hbB
              · exact hex w hw
              · exact hno b hbB w hw

lemma exists_long_dirPath (H : Finset (Fin m × Fin m)) (k : ℕ)
    (hEdge : ∀ X Y : Finset (Fin m), k ≤ X.card → k ≤ Y.card → ∃ u ∈ X, ∃ v ∈ Y, (u, v) ∈ H) :
    ∃ P : List (Fin m), IsDirPath H P ∧ m ≤ P.length + 2 * k := by
  obtain ⟨Q, hnodup, hrev, hlen⟩ :=
    dfs_aux H k hEdge (2 * m) ∅ Finset.univ []
      (by simp) (by simp) List.nodup_nil trivial
      (by simp) (by simp) (by simp) (by simp) (by simp)
  exact ⟨Q.reverse, isDirPath_reverse_of_isRevPath hnodup hrev, by simpa using hlen⟩

end PathFromDFS

section ClosePath

variable {m : ℕ}

lemma close_path_to_cycle (H : Finset (Fin m × Fin m)) (k : ℕ) (hk : 1 ≤ k)
    (hEdge : ∀ X Y : Finset (Fin m), k ≤ X.card → k ≤ Y.card → ∃ u ∈ X, ∃ v ∈ Y, (u, v) ∈ H)
    (P : List (Fin m)) (hP : IsDirPath H P) (hPlen : 2 * k + 1 ≤ P.length) :
    ∃ C : List (Fin m), IsDirCycle H C ∧ P.length ≤ C.length + 2 * k := by
  have htake_nodup : (P.take k).Nodup := hP.1.sublist (List.take_sublist k P)
  have hdrop_nodup : (P.drop (P.length - k)).Nodup := hP.1.sublist (List.drop_sublist _ P)
  have htake_card : (P.take k).toFinset.card = k := by
    rw [List.toFinset_card_of_nodup htake_nodup, List.length_take]
    omega
  have hdrop_card : (P.drop (P.length - k)).toFinset.card = k := by
    rw [List.toFinset_card_of_nodup hdrop_nodup, List.length_drop]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    hEdge (P.drop (P.length - k)).toFinset (P.take k).toFinset (by omega) (by omega)
  rw [List.mem_toFinset] at hx hy
  obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hy
  have hi_k : i < k := by rw [List.length_take] at hi_lt; omega
  have hi_P : i < P.length := by omega
  have hPi : P[i]'hi_P = y := by
    simpa [List.getElem_take] using hi_eq
  obtain ⟨j0, hj0_lt, hj0_eq⟩ := List.getElem_of_mem hx
  have hj0_k : j0 < k := by rw [List.length_drop] at hj0_lt; omega
  set j := P.length - k + j0 with hj_def
  have hj_P : j < P.length := by omega
  have hPj : P[j]'hj_P = x := by
    simpa [List.getElem_drop, hj_def] using hj0_eq
  have hij : i < j := by omega
  set C := (P.drop i).take (j - i + 1) with hC_def
  have hClen : C.length = j - i + 1 := by
    rw [hC_def, List.length_take, List.length_drop]
    omega
  have hC_nodup : C.Nodup :=
    (hP.1.sublist (List.drop_sublist i P)).sublist (List.take_sublist _ _)
  have hC_get : ∀ (t : ℕ) (ht : t < C.length), C[t]'ht = P[i + t]'(by omega) := by
    intro t ht
    simp only [hC_def, List.getElem_take, List.getElem_drop]
  refine ⟨C, ⟨hC_nodup, by omega, ?_⟩, by omega⟩
  intro ⟨t, ht⟩
  by_cases hlast : t + 1 < C.length
  · have hmod : (t + 1) % C.length = t + 1 := Nat.mod_eq_of_lt hlast
    simp only [hmod]
    rw [hC_get t ht, hC_get (t + 1) hlast]
    have hstep := hP.2 (i + t) (by omega)
    convert hstep using 2
  · have ht_eq : t = C.length - 1 := by omega
    have hmod : (t + 1) % C.length = 0 := by
      have : t + 1 = C.length := by omega
      rw [this, Nat.mod_self]
    simp only [hmod]
    rw [hC_get t ht, hC_get 0 (by omega)]
    have h1 : P[i + t]'(by omega) = x := by
      rw [← hPj]; congr 1; omega
    have h2 : P[i + 0]'(by omega) = y := by
      rw [← hPi]; congr 1
    rw [h1, h2]
    exact hxy

end ClosePath

section AbsorbVertex

variable {m : ℕ}

private lemma isDirCycle_rotate {H : Finset (Fin m × Fin m)} {C : List (Fin m)}
    (hC : IsDirCycle H C) (s : ℕ) : IsDirCycle H (C.rotate s) := by
  rcases hC with ⟨hnodup, hpos, harcs⟩
  have hlen : (C.rotate s).length = C.length := List.length_rotate C s
  refine ⟨List.nodup_rotate.mpr hnodup, by omega, ?_⟩
  intro ⟨i, hi⟩
  have hget1 : (C.rotate s)[i]'hi = C[(i + s) % C.length]'(Nat.mod_lt _ hpos) :=
    List.getElem_rotate C s i hi
  have hget2 : (C.rotate s)[(i + 1) % (C.rotate s).length]'(Nat.mod_lt _ (by omega)) =
      C[(((i + 1) % C.length) + s) % C.length]'(Nat.mod_lt _ hpos) := by
    have h1 := List.getElem_rotate C s ((i + 1) % (C.rotate s).length) (Nat.mod_lt _ (by omega))
    simpa [hlen] using h1
  rw [hget1, hget2]
  have hmod_eq : (((i + 1) % C.length) + s) % C.length = (((i + s) % C.length) + 1) % C.length := by
    conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    omega
  convert harcs ⟨(i + s) % C.length, Nat.mod_lt _ hpos⟩ using 2
  congr 1

/-- Given two index sets `S, T ⊆ Fin c` each of size at least `3 * q` (`q ≥ 1`),
there is a cyclic rotation `s < c` and cut points `0 < b1 < b2 < c` such that
the rotated `S` has `≥ q` elements in `[0, b1)`, the rotated `T` has `≥ q` elements
in `[b1, b2)`, and `b2 + q ≤ c`. -/
private lemma three_intervals_fin {c q : ℕ} (hq : 1 ≤ q) (hc : 0 < c)
    (S T : Finset (Fin c)) (hS : 3 * q ≤ S.card) (hT : 3 * q ≤ T.card) :
    ∃ (s b1 b2 : ℕ), s < c ∧ 0 < b1 ∧ b1 < b2 ∧ b2 < c ∧
      q ≤ (Finset.univ.filter (fun i : Fin c =>
            i.1 < b1 ∧ ⟨(i.1 + s) % c, Nat.mod_lt _ hc⟩ ∈ S)).card ∧
      q ≤ (Finset.univ.filter (fun i : Fin c =>
            b1 ≤ i.1 ∧ i.1 < b2 ∧ ⟨(i.1 + s) % c, Nat.mod_lt _ hc⟩ ∈ T)).card ∧
      q ≤ c - b2 := by
  let LT := T.sort (· ≤ ·)
  have hLT_len : LT.length = T.card := Finset.length_sort _
  have hLT_sorted : LT.Pairwise (· < ·) := Finset.sort_sorted_lt T
  have hLT_strict : ∀ {u v : ℕ} (hu : u < LT.length) (hv : v < LT.length),
      u < v → (LT[u]'hu).1 < (LT[v]'hv).1 := by
    intro u v hu hv huv
    exact List.pairwise_iff_getElem.mp hLT_sorted u v hu hv huv
  have hLT_mem : ∀ (u : ℕ) (hu : u < LT.length), LT[u]'hu ∈ T := by
    intro u hu
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hu)
  have hq1 : q < LT.length := by omega
  have hq2 : 2 * q < LT.length := by omega
  let a1 : ℕ := (LT[q]'hq1).1
  let a2 : ℕ := (LT[2 * q]'hq2).1
  have ha1_pos : 0 < a1 := by
    have h0 := hLT_strict (by omega : 0 < LT.length) hq1 (by omega)
    omega
  have ha1_lt_a2 : a1 < a2 := hLT_strict hq1 hq2 (by omega)
  have ha2_lt_c : a2 < c := (LT[2 * q]'hq2).2
  have hT0 : q ≤ (T.filter (fun x : Fin c => x.1 < a1)).card := by
    have hsub : (Finset.range q).image (fun u => if hu : u < LT.length then LT[u]'hu else ⟨0, hc⟩) ⊆
        T.filter (fun x : Fin c => x.1 < a1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      have hul : u < LT.length := by rw [Finset.mem_range] at hu; omega
      simp only [dif_pos hul, Finset.mem_filter]
      exact ⟨hLT_mem u hul, hLT_strict hul hq1 (Finset.mem_range.mp hu)⟩
    have hinj : Set.InjOn (fun u => if hu : u < LT.length then LT[u]'hu else ⟨0, hc⟩) (Finset.range q : Set ℕ) := by
      intro u hu v hv heq
      have hul : u < LT.length := by simp at hu; omega
      have hvl : v < LT.length := by simp at hv; omega
      simp only [dif_pos hul, dif_pos hvl] at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (hLT_strict hul hvl hlt) (congrArg Fin.val heq)
      · exact ne_of_gt (hLT_strict hvl hul hgt) (congrArg Fin.val heq)
    calc q = (Finset.range q).card := (Finset.card_range q).symm
      _ = ((Finset.range q).image _).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (T.filter (fun x : Fin c => x.1 < a1)).card := Finset.card_le_card hsub
  have hT1 : q ≤ (T.filter (fun x : Fin c => a1 ≤ x.1 ∧ x.1 < a2)).card := by
    have hsub : (Finset.range q).image (fun u => if hu : q + u < LT.length then LT[q + u]'hu else ⟨0, hc⟩) ⊆
        T.filter (fun x : Fin c => a1 ≤ x.1 ∧ x.1 < a2) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      have huq : u < q := Finset.mem_range.mp hu
      have hul : q + u < LT.length := by omega
      simp only [dif_pos hul, Finset.mem_filter]
      refine ⟨hLT_mem (q + u) hul, ?_, hLT_strict hul hq2 (by omega)⟩
      by_cases hu0 : u = 0
      · subst hu0; simp [a1]
      · exact le_of_lt (hLT_strict hq1 hul (by omega))
    have hinj : Set.InjOn (fun u => if hu : q + u < LT.length then LT[q + u]'hu else ⟨0, hc⟩) (Finset.range q : Set ℕ) := by
      intro u hu v hv heq
      have huq : u < q := by simpa using hu
      have hvq : v < q := by simpa using hv
      have hul : q + u < LT.length := by omega
      have hvl : q + v < LT.length := by omega
      simp only [dif_pos hul, dif_pos hvl] at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (hLT_strict hul hvl (by omega)) (congrArg Fin.val heq)
      · exact ne_of_gt (hLT_strict hvl hul (by omega)) (congrArg Fin.val heq)
    calc q = (Finset.range q).card := (Finset.card_range q).symm
      _ = ((Finset.range q).image _).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (T.filter (fun x : Fin c => a1 ≤ x.1 ∧ x.1 < a2)).card := Finset.card_le_card hsub
  have hT2 : q ≤ (T.filter (fun x : Fin c => a2 ≤ x.1)).card := by
    have hsub : (Finset.range q).image (fun u => if hu : 2 * q + u < LT.length then LT[2 * q + u]'hu else ⟨0, hc⟩) ⊆
        T.filter (fun x : Fin c => a2 ≤ x.1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      have huq : u < q := Finset.mem_range.mp hu
      have hul : 2 * q + u < LT.length := by omega
      simp only [dif_pos hul, Finset.mem_filter]
      refine ⟨hLT_mem (2 * q + u) hul, ?_⟩
      by_cases hu0 : u = 0
      · subst hu0; simp [a2]
      · exact le_of_lt (hLT_strict hq2 hul (by omega))
    have hinj : Set.InjOn (fun u => if hu : 2 * q + u < LT.length then LT[2 * q + u]'hu else ⟨0, hc⟩) (Finset.range q : Set ℕ) := by
      intro u hu v hv heq
      have huq : u < q := by simpa using hu
      have hvq : v < q := by simpa using hv
      have hul : 2 * q + u < LT.length := by omega
      have hvl : 2 * q + v < LT.length := by omega
      simp only [dif_pos hul, dif_pos hvl] at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (hLT_strict hul hvl (by omega)) (congrArg Fin.val heq)
      · exact ne_of_gt (hLT_strict hvl hul (by omega)) (congrArg Fin.val heq)
    calc q = (Finset.range q).card := (Finset.card_range q).symm
      _ = ((Finset.range q).image _).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (T.filter (fun x : Fin c => a2 ≤ x.1)).card := Finset.card_le_card hsub
  have hT0_len : q ≤ a1 := by
    have hle : (T.filter (fun x : Fin c => x.1 < a1)).card ≤
        (Finset.univ.filter (fun x : Fin c => x.1 < a1)).card :=
      Finset.card_le_card (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2)
    have hcard : (Finset.univ.filter (fun x : Fin c => x.1 < a1)).card = a1 := by
      have : Finset.univ.filter (fun x : Fin c => x.1 < a1) =
          (Finset.range a1).attach.image (fun ⟨u, hu⟩ => ⟨u, by have := Finset.mem_range.mp hu; omega⟩) := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Fin.mk.injEq]
        exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨u, hu, hux⟩ => by omega⟩
      rw [this, Finset.card_image_of_injective _ (fun a b h => by cases a; cases b; simp_all),
        Finset.card_attach, Finset.card_range]
    omega
  have hT1_len : q ≤ a2 - a1 := by
    have hle : (T.filter (fun x : Fin c => a1 ≤ x.1 ∧ x.1 < a2)).card ≤
        (Finset.Ico a1 a2).card := by
      have hsub : (T.filter (fun x : Fin c => a1 ≤ x.1 ∧ x.1 < a2)).image Fin.val ⊆ Finset.Ico a1 a2 := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
        simp only [Finset.mem_filter] at hx
        exact Finset.mem_Ico.mpr hx.2
      calc (T.filter (fun x : Fin c => a1 ≤ x.1 ∧ x.1 < a2)).card
          = ((T.filter (fun x : Fin c => a1 ≤ x.1 ∧ x.1 < a2)).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Ico a1 a2).card := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hle
    omega
  have hT2_len : q ≤ c - a2 := by
    have hle : (T.filter (fun x : Fin c => a2 ≤ x.1)).card ≤ (Finset.Ico a2 c).card := by
      have hsub : (T.filter (fun x : Fin c => a2 ≤ x.1)).image Fin.val ⊆ Finset.Ico a2 c := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
        simp only [Finset.mem_filter] at hx
        exact Finset.mem_Ico.mpr ⟨hx.2, x.2⟩
      calc (T.filter (fun x : Fin c => a2 ≤ x.1)).card
          = ((T.filter (fun x : Fin c => a2 ≤ x.1)).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Ico a2 c).card := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hle
    omega
  have hScov : S ⊆ S.filter (fun x : Fin c => x.1 < a1) ∪
      S.filter (fun x : Fin c => a1 ≤ x.1 ∧ x.1 < a2) ∪
      S.filter (fun x : Fin c => a2 ≤ x.1) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h1 : x.1 < a1
    · exact Or.inl (Or.inl ⟨hx, h1⟩)
    · by_cases h2 : x.1 < a2
      · exact Or.inl (Or.inr ⟨hx, by omega, h2⟩)
      · exact Or.inr ⟨hx, by omega⟩
  have hSsum : S.card ≤ (S.filter (fun x : Fin c => x.1 < a1)).card +
      (S.filter (fun x : Fin c => a1 ≤ x.1 ∧ x.1 < a2)).card +
      (S.filter (fun x : Fin c => a2 ≤ x.1)).card :=
    (Finset.card_le_card hScov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  by_cases hS0 : q ≤ (S.filter (fun x : Fin c => x.1 < a1)).card
  · refine ⟨0, a1, a2, hc, ha1_pos, ha1_lt_a2, ha2_lt_c, ?_, ?_, hT2_len⟩
    · refine hS0.trans (Finset.card_le_card ?_)
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_zero,
        Nat.mod_eq_of_lt x.2, Fin.eta] at hx ⊢
      exact ⟨hx.2, hx.1⟩
    · refine hT1.trans (Finset.card_le_card ?_)
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_zero,
        Nat.mod_eq_of_lt x.2, Fin.eta] at hx ⊢
      exact ⟨hx.2.1, hx.2.2, hx.1⟩
  · by_cases hS1 : q ≤ (S.filter (fun x : Fin c => a1 ≤ x.1 ∧ x.1 < a2)).card
    · refine ⟨a1, a2 - a1, c - a1, by omega, by omega, by omega, by omega, ?_, ?_, by omega⟩
      · have hcard : (S.filter (fun x : Fin c => a1 ≤ x.1 ∧ x.1 < a2)).card ≤
            (Finset.univ.filter (fun i : Fin c =>
              i.1 < a2 - a1 ∧ ⟨(i.1 + a1) % c, Nat.mod_lt _ hc⟩ ∈ S)).card := by
          let f : Fin c → Fin c := fun x => ⟨(x.1 + c - a1) % c, Nat.mod_lt _ hc⟩
          have hsub : (S.filter (fun x : Fin c => a1 ≤ x.1 ∧ x.1 < a2)).image f ⊆
              Finset.univ.filter (fun i : Fin c =>
                i.1 < a2 - a1 ∧ ⟨(i.1 + a1) % c, Nat.mod_lt _ hc⟩ ∈ S) := by
            intro i hi
            rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            have hval : (x.1 + c - a1) % c = x.1 - a1 := by
              have : x.1 + c - a1 = c + (x.1 - a1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            simp only [f, hval]
            refine ⟨by omega, ?_⟩
            have hback : (x.1 - a1 + a1) % c = x.1 := by
              rw [Nat.sub_add_cancel hx.2.1, Nat.mod_eq_of_lt x.2]
            simpa [hback] using hx.1
          have hinj : Set.InjOn f (S.filter (fun x : Fin c => a1 ≤ x.1 ∧ x.1 < a2) : Set (Fin c)) := by
            intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
            have hv := congrArg Fin.val hxy
            have hxv : (x.1 + c - a1) % c = x.1 - a1 := by
              have : x.1 + c - a1 = c + (x.1 - a1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            have hyv : (y.1 + c - a1) % c = y.1 - a1 := by
              have : y.1 + c - a1 = c + (y.1 - a1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            simp only [f, hxv, hyv] at hv
            exact Fin.ext (by omega)
          calc (S.filter (fun x : Fin c => a1 ≤ x.1 ∧ x.1 < a2)).card
              = ((S.filter (fun x : Fin c => a1 ≤ x.1 ∧ x.1 < a2)).image f).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ _ := Finset.card_le_card hsub
        exact hS1.trans hcard
      · have hcard : (T.filter (fun x : Fin c => a2 ≤ x.1)).card ≤
            (Finset.univ.filter (fun i : Fin c =>
              a2 - a1 ≤ i.1 ∧ i.1 < c - a1 ∧ ⟨(i.1 + a1) % c, Nat.mod_lt _ hc⟩ ∈ T)).card := by
          let f : Fin c → Fin c := fun x => ⟨x.1 - a1, by omega⟩
          have hsub : (T.filter (fun x : Fin c => a2 ≤ x.1)).image f ⊆
              Finset.univ.filter (fun i : Fin c =>
                a2 - a1 ≤ i.1 ∧ i.1 < c - a1 ∧ ⟨(i.1 + a1) % c, Nat.mod_lt _ hc⟩ ∈ T) := by
            intro i hi
            rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
            have hxc := x.2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hx ⊢
            refine ⟨by omega, by omega, ?_⟩
            have hback : (x.1 - a1 + a1) % c = x.1 := by
              rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hxc]
            simpa [hback] using hx.1
          have hinj : Set.InjOn f (T.filter (fun x : Fin c => a2 ≤ x.1) : Set (Fin c)) := by
            intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
            have hv := congrArg Fin.val hxy
            simp only [f] at hv
            exact Fin.ext (by omega)
          calc (T.filter (fun x : Fin c => a2 ≤ x.1)).card
              = ((T.filter (fun x : Fin c => a2 ≤ x.1)).image f).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ _ := Finset.card_le_card hsub
        exact hT2.trans hcard
    · have hS2 : q ≤ (S.filter (fun x : Fin c => a2 ≤ x.1)).card := by omega
      refine ⟨a2, c - a2, c - a2 + a1, ha2_lt_c, by omega, by omega, by omega, ?_, ?_, by omega⟩
      · have hcard : (S.filter (fun x : Fin c => a2 ≤ x.1)).card ≤
            (Finset.univ.filter (fun i : Fin c =>
              i.1 < c - a2 ∧ ⟨(i.1 + a2) % c, Nat.mod_lt _ hc⟩ ∈ S)).card := by
          let f : Fin c → Fin c := fun x => ⟨x.1 - a2, by have := x.2; omega⟩
          have hsub : (S.filter (fun x : Fin c => a2 ≤ x.1)).image f ⊆
              Finset.univ.filter (fun i : Fin c =>
                i.1 < c - a2 ∧ ⟨(i.1 + a2) % c, Nat.mod_lt _ hc⟩ ∈ S) := by
            intro i hi
            rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
            have hxc := x.2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hx ⊢
            refine ⟨by omega, ?_⟩
            have hback : (x.1 - a2 + a2) % c = x.1 := by
              rw [Nat.sub_add_cancel hx.2, Nat.mod_eq_of_lt hxc]
            simpa [hback] using hx.1
          have hinj : Set.InjOn f (S.filter (fun x : Fin c => a2 ≤ x.1) : Set (Fin c)) := by
            intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
            have hv := congrArg Fin.val hxy
            simp only [f] at hv
            exact Fin.ext (by omega)
          calc (S.filter (fun x : Fin c => a2 ≤ x.1)).card
              = ((S.filter (fun x : Fin c => a2 ≤ x.1)).image f).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ _ := Finset.card_le_card hsub
        exact hS2.trans hcard
      · have hcard : (T.filter (fun x : Fin c => x.1 < a1)).card ≤
            (Finset.univ.filter (fun i : Fin c =>
              c - a2 ≤ i.1 ∧ i.1 < c - a2 + a1 ∧ ⟨(i.1 + a2) % c, Nat.mod_lt _ hc⟩ ∈ T)).card := by
          let f : Fin c → Fin c := fun x => ⟨(c - a2 + x.1) % c, Nat.mod_lt _ hc⟩
          have hsub : (T.filter (fun x : Fin c => x.1 < a1)).image f ⊆
              Finset.univ.filter (fun i : Fin c =>
                c - a2 ≤ i.1 ∧ i.1 < c - a2 + a1 ∧ ⟨(i.1 + a2) % c, Nat.mod_lt _ hc⟩ ∈ T) := by
            intro i hi
            rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
            have hxc := x.2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            have hfx : (c - a2 + x.1) % c = c - a2 + x.1 := Nat.mod_eq_of_lt (by omega)
            simp only [f, hfx]
            refine ⟨by omega, by omega, ?_⟩
            have hback : (c - a2 + x.1 + a2) % c = x.1 := by
              have : c - a2 + x.1 + a2 = c + x.1 := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hxc]
            simpa [hback] using hx.1
          have hinj : Set.InjOn f (T.filter (fun x : Fin c => x.1 < a1) : Set (Fin c)) := by
            intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
            have hv := congrArg Fin.val hxy
            have hfx : (c - a2 + x.1) % c = c - a2 + x.1 := Nat.mod_eq_of_lt (by omega)
            have hfy : (c - a2 + y.1) % c = c - a2 + y.1 := Nat.mod_eq_of_lt (by omega)
            simp only [f, hfx, hfy] at hv
            exact Fin.ext (by omega)
          calc (T.filter (fun x : Fin c => x.1 < a1)).card
              = ((T.filter (fun x : Fin c => x.1 < a1)).image f).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ _ := Finset.card_le_card hsub
        exact hT0.trans hcard

/-- Splice a vertex `r ∉ C` into a directed cycle `C` using indices `0 ≤ x`, `x + 1 < y`,
`y ≤ z`, `z + 1 < C.length` with arcs `(C[x], r)`, `(r, C[y])`, `(C[z], C[x+1])`,
and `(C[y-1], C[z+1])`. -/
private lemma splice_cycle {H : Finset (Fin m × Fin m)} {C : List (Fin m)}
    (hC : IsDirCycle H C) (r : Fin m) (hr : r ∉ C)
    (x y z : ℕ) (hxy : x + 1 < y) (hyz : y ≤ z) (hzc : z + 1 < C.length)
    (hxr : (C[x]'(by omega), r) ∈ H)
    (hry : (r, C[y]'(by omega)) ∈ H)
    (hzx : (C[z]'(by omega), C[x + 1]'(by omega)) ∈ H)
    (hyz_arc : (C[y - 1]'(by omega), C[z + 1]'(by omega)) ∈ H) :
    ∃ C' : List (Fin m), IsDirCycle H C' ∧ C'.length = C.length + 1 := by
  rcases hC with ⟨hnodup, hpos, harcs⟩
  have hstep : ∀ (a : ℕ) (ha : a + 1 < C.length), (C[a]'(by omega), C[a + 1]'ha) ∈ H := by
    intro a ha
    have h := harcs ⟨a, by omega⟩
    convert h using 2
    congr 1
    exact (Nat.mod_eq_of_lt ha).symm
  have hwrap : (C[C.length - 1]'(by omega), C[0]'(by omega)) ∈ H := by
    have h := harcs ⟨C.length - 1, by omega⟩
    convert h using 2
    congr 1
    have : C.length - 1 + 1 = C.length := by omega
    rw [this, Nat.mod_self]
  let c := C.length
  let l1 := z - y + 1          -- [y .. z]
  let l2 := y - 1 - x          -- [x+1 .. y-1]
  let l3 := c - 1 - z          -- [z+1 .. c-1]
  let pos : ℕ → ℕ := fun i =>
    if i ≤ l1 then y + (i - 1)
    else if i ≤ l1 + l2 then x + 1 + (i - 1 - l1)
    else if i ≤ l1 + l2 + l3 then z + 1 + (i - 1 - l1 - l2)
    else i - 1 - l1 - l2 - l3
  have hpos_lt : ∀ i : ℕ, 1 ≤ i → i ≤ c → pos i < C.length := by
    intro i hi1 hic
    simp only [pos]
    split_ifs <;> omega
  have hpos_inj : ∀ i j : ℕ, 1 ≤ i → i ≤ c → 1 ≤ j → j ≤ c → pos i = pos j → i = j := by
    intro i j hi1 hic hj1 hjc heq
    simp only [pos] at heq
    split_ifs at heq <;> omega
  let idxMap : Fin (c + 1) → Fin m := fun ⟨i, hi⟩ =>
    if h0 : i = 0 then r
    else C[pos i]'(hpos_lt i (by omega) (by omega))
  have hinj : Function.Injective idxMap := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    apply Fin.ext
    dsimp only
    simp only [idxMap] at heq
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · simp only [dif_pos hi0, dif_neg hj0] at heq
      exact absurd (heq ▸ List.getElem_mem _) hr
    · simp only [dif_neg hi0, dif_pos hj0] at heq
      exact absurd (heq.symm ▸ List.getElem_mem _) hr
    · simp only [dif_neg hi0, dif_neg hj0] at heq
      have hp : pos i = pos j := (List.Nodup.getElem_inj_iff hnodup).mp heq
      exact hpos_inj i j (by omega) (by omega) (by omega) (by omega) hp
  let C' := List.ofFn idxMap
  have hC'_len : C'.length = c + 1 := List.length_ofFn idxMap
  have hC'_get : ∀ (i : ℕ) (hi : i < C'.length), C'[i]'hi = idxMap ⟨i, by omega⟩ := by
    intro i hi
    simp only [C', List.getElem_ofFn]
  have hC'_nodup : C'.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hget
    change C'[i]'hi = C'[j]'hj at hget
    rw [hC'_get i hi, hC'_get j hj] at hget
    have heq : (⟨i, by omega⟩ : Fin (c + 1)) = ⟨j, by omega⟩ := hinj hget
    have hval : i = j := congrArg Fin.val heq
    exact Fin.ext hval
  refine ⟨C', ⟨hC'_nodup, by omega, ?_⟩, hC'_len⟩
  intro ⟨i, hi⟩
  rw [hC'_get i hi, hC'_get ((i + 1) % C'.length) (Nat.mod_lt _ (by omega))]
  have hmod_eq : (i + 1) % C'.length = (i + 1) % (c + 1) := by rw [hC'_len]
  -- Helper: arc between two nonzero positions
  have hstep_pos : ∀ {a b : ℕ} (ha : a < C.length) (hb : b < C.length),
      b = a + 1 → (C[a]'ha, C[b]'hb) ∈ H := by
    intro a b ha hb hba
    subst hba
    exact hstep a hb
  by_cases hi0 : i = 0
  · subst hi0
    have h1 : (0 + 1) % C'.length = 1 := by rw [hC'_len]; exact Nat.mod_eq_of_lt (by omega)
    simp only [idxMap, h1, ↓reduceDIte, show ¬(1 = 0) by omega]
    convert hry using 2
    congr 1
    simp [pos, l1]
  · by_cases hi1 : i < l1
    · have h1 : (i + 1) % C'.length = i + 1 := by rw [hC'_len]; exact Nat.mod_eq_of_lt (by omega)
      simp only [idxMap, h1, hi0, ↓reduceDIte, show ¬(i + 1 = 0) by omega]
      apply hstep_pos
      simp only [pos, show i ≤ l1 by omega, show i + 1 ≤ l1 by omega, ↓reduceIte]
      omega
    · by_cases hi1e : i = l1
      · subst hi1e
        have h1 : (l1 + 1) % C'.length = l1 + 1 := by rw [hC'_len]; exact Nat.mod_eq_of_lt (by omega)
        simp only [idxMap, h1, show ¬(l1 = 0) by omega, show ¬(l1 + 1 = 0) by omega, ↓reduceDIte]
        convert hzx using 2 <;> congr 1
        · simp only [pos, le_refl, ↓reduceIte]; omega
        · simp only [pos, show ¬(l1 + 1 ≤ l1) by omega, show l1 + 1 ≤ l1 + l2 by omega, ↓reduceIte]; omega
      · by_cases hi2 : i < l1 + l2
        · have h1 : (i + 1) % C'.length = i + 1 := by rw [hC'_len]; exact Nat.mod_eq_of_lt (by omega)
          simp only [idxMap, h1, hi0, ↓reduceDIte, show ¬(i + 1 = 0) by omega]
          apply hstep_pos
          simp only [pos, show ¬(i ≤ l1) by omega, show i ≤ l1 + l2 by omega,
            show ¬(i + 1 ≤ l1) by omega, show i + 1 ≤ l1 + l2 by omega, ↓reduceIte]
          omega
        · by_cases hi2e : i = l1 + l2
          · subst hi2e
            have h1 : (l1 + l2 + 1) % C'.length = l1 + l2 + 1 := by rw [hC'_len]; exact Nat.mod_eq_of_lt (by omega)
            simp only [idxMap, h1, show ¬(l1 + l2 = 0) by omega, show ¬(l1 + l2 + 1 = 0) by omega, ↓reduceDIte]
            convert hyz_arc using 2 <;> congr 1
            · simp only [pos, show ¬(l1 + l2 ≤ l1) by omega, le_refl, ↓reduceIte]; omega
            · simp only [pos, show ¬(l1 + l2 + 1 ≤ l1) by omega, show ¬(l1 + l2 + 1 ≤ l1 + l2) by omega,
                show l1 + l2 + 1 ≤ l1 + l2 + l3 by omega, ↓reduceIte]; omega
          · by_cases hi3 : i < l1 + l2 + l3
            · have h1 : (i + 1) % C'.length = i + 1 := by rw [hC'_len]; exact Nat.mod_eq_of_lt (by omega)
              simp only [idxMap, h1, hi0, ↓reduceDIte, show ¬(i + 1 = 0) by omega]
              apply hstep_pos
              simp only [pos, show ¬(i ≤ l1) by omega, show ¬(i ≤ l1 + l2) by omega,
                show i ≤ l1 + l2 + l3 by omega, show ¬(i + 1 ≤ l1) by omega,
                show ¬(i + 1 ≤ l1 + l2) by omega, show i + 1 ≤ l1 + l2 + l3 by omega, ↓reduceIte]
              omega
            · by_cases hi3e : i = l1 + l2 + l3
              · subst hi3e
                have h1 : (l1 + l2 + l3 + 1) % C'.length = l1 + l2 + l3 + 1 := by
                  rw [hC'_len]; exact Nat.mod_eq_of_lt (by omega)
                simp only [idxMap, h1, show ¬(l1 + l2 + l3 = 0) by omega,
                  show ¬(l1 + l2 + l3 + 1 = 0) by omega, ↓reduceDIte]
                convert hwrap using 2 <;> congr 1
                · simp only [pos, show ¬(l1 + l2 + l3 ≤ l1) by omega,
                    show ¬(l1 + l2 + l3 ≤ l1 + l2) by omega, le_refl, ↓reduceIte]; omega
                · simp only [pos, show ¬(l1 + l2 + l3 + 1 ≤ l1) by omega,
                    show ¬(l1 + l2 + l3 + 1 ≤ l1 + l2) by omega,
                    show ¬(l1 + l2 + l3 + 1 ≤ l1 + l2 + l3) by omega, ↓reduceIte]; omega
              · by_cases hilast : i < c
                · have h1 : (i + 1) % C'.length = i + 1 := by rw [hC'_len]; exact Nat.mod_eq_of_lt (by omega)
                  simp only [idxMap, h1, hi0, ↓reduceDIte, show ¬(i + 1 = 0) by omega]
                  apply hstep_pos
                  simp only [pos, show ¬(i ≤ l1) by omega, show ¬(i ≤ l1 + l2) by omega,
                    show ¬(i ≤ l1 + l2 + l3) by omega, show ¬(i + 1 ≤ l1) by omega,
                    show ¬(i + 1 ≤ l1 + l2) by omega, show ¬(i + 1 ≤ l1 + l2 + l3) by omega, ↓reduceIte]
                  omega
                · have hieq : i = c := by omega
                  subst hieq
                  have h1 : (c + 1) % C'.length = 0 := by rw [hC'_len, Nat.mod_self]
                  simp only [idxMap, h1, show ¬(c = 0) by omega, ↓reduceDIte]
                  convert hxr using 2
                  congr 1
                  simp only [pos, show ¬(c ≤ l1) by omega, show ¬(c ≤ l1 + l2) by omega,
                    show ¬(c ≤ l1 + l2 + l3) by omega, ↓reduceIte]
                  omega

lemma absorb_one_vertex (H : Finset (Fin m × Fin m)) (k : ℕ) (hk : 1 ≤ k)
    (hEdge : ∀ X Y : Finset (Fin m), k ≤ X.card → k ≤ Y.card → ∃ u ∈ X, ∃ v ∈ Y, (u, v) ∈ H)
    (C : List (Fin m)) (hC : IsDirCycle H C) (r : Fin m) (hr : r ∉ C)
    (hS_deg : 3 * (2 * k + 2) ≤ (Finset.univ.filter (fun i : Fin C.length => (C[i.1]'i.2, r) ∈ H)).card)
    (hT_deg : 3 * (2 * k + 2) ≤ (Finset.univ.filter (fun i : Fin C.length => (r, C[i.1]'i.2) ∈ H)).card) :
    ∃ C' : List (Fin m), IsDirCycle H C' ∧ C'.length = C.length + 1 := by
  have hc_pos : 0 < C.length := hC.2.1
  let q := 2 * k + 2
  obtain ⟨s, b1, b2, hs_lt, hb1_pos, hb1_lt_b2, hb2_lt_c, hS_rot, hT_rot, hZ_len⟩ :=
    three_intervals_fin (q := q) (by omega) hc_pos
      (Finset.univ.filter (fun i : Fin C.length => (C[i.1]'i.2, r) ∈ H))
      (Finset.univ.filter (fun i : Fin C.length => (r, C[i.1]'i.2) ∈ H))
      hS_deg hT_deg
  let Cr := C.rotate s
  have hCr : IsDirCycle H Cr := isDirCycle_rotate hC s
  have hCr_len : Cr.length = C.length := List.length_rotate C s
  have hr_Cr : r ∉ Cr := by simpa [Cr, List.mem_rotate] using hr
  have hCr_get : ∀ (i : ℕ) (hi : i < C.length),
      Cr[i]'(by omega) = C[(i + s) % C.length]'(Nat.mod_lt _ hc_pos) := by
    intro i hi
    exact List.getElem_rotate C s i (by rw [List.length_rotate]; exact hi)
  let X_idx : Finset (Fin C.length) :=
    Finset.univ.filter (fun i : Fin C.length => i.1 + 1 < b1 ∧ (Cr[i.1]'(by omega), r) ∈ H)
  let Y_idx : Finset (Fin C.length) :=
    Finset.univ.filter (fun i : Fin C.length => b1 < i.1 ∧ i.1 < b2 ∧ (r, Cr[i.1]'(by omega)) ∈ H)
  let Z_idx : Finset (Fin C.length) :=
    Finset.univ.filter (fun i : Fin C.length => b2 ≤ i.1 ∧ i.1 + 1 < C.length)
  have hX_card : k ≤ X_idx.card := by
    have hdiff : Finset.univ.filter (fun i : Fin C.length =>
          i.1 < b1 ∧ ⟨(i.1 + s) % C.length, Nat.mod_lt _ hc_pos⟩ ∈
            Finset.univ.filter (fun j : Fin C.length => (C[j.1]'j.2, r) ∈ H)) ⊆
        insert ⟨b1 - 1, by omega⟩ X_idx := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hib : i.1 = b1 - 1
      · have : i = ⟨b1 - 1, by omega⟩ := Fin.ext hib
        rw [this]
        exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        simp only [X_idx, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by simpa [hCr_get i.1 i.2] using hi.2⟩
    have hle := (Finset.card_le_card hdiff).trans (Finset.card_insert_le _ _)
    omega
  have hY_card : k ≤ Y_idx.card := by
    have hdiff : Finset.univ.filter (fun i : Fin C.length =>
          b1 ≤ i.1 ∧ i.1 < b2 ∧ ⟨(i.1 + s) % C.length, Nat.mod_lt _ hc_pos⟩ ∈
            Finset.univ.filter (fun j : Fin C.length => (r, C[j.1]'j.2) ∈ H)) ⊆
        insert ⟨b1, by omega⟩ Y_idx := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hib : i.1 = b1
      · have : i = ⟨b1, by omega⟩ := Fin.ext hib
        rw [this]
        exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        simp only [Y_idx, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, hi.2.1, by simpa [hCr_get i.1 i.2] using hi.2.2⟩
    have hle := (Finset.card_le_card hdiff).trans (Finset.card_insert_le _ _)
    omega
  have hZ_card : 2 * k + 1 ≤ Z_idx.card := by
    have hsub : (Finset.Ico b2 (C.length - 1)).attach.image
        (fun ⟨u, hu⟩ => (⟨u, by have := (Finset.mem_Ico.mp hu).2; omega⟩ : Fin C.length)) ⊆ Z_idx := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨⟨u, hu⟩, _, rfl⟩
      have hu' := Finset.mem_Ico.mp hu
      simp only [Z_idx, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b h => by cases a; cases b; simp_all),
      Finset.card_attach, Nat.card_Ico] at hle
    omega
  let X_plus : Finset (Fin m) :=
    X_idx.image (fun i => if hi : i.1 + 1 < Cr.length then Cr[i.1 + 1]'hi else r)
  let Y_minus : Finset (Fin m) :=
    Y_idx.image (fun i => if hi : i.1 - 1 < Cr.length then Cr[i.1 - 1]'hi else r)
  have hCr_inj : ∀ {a b : ℕ} (ha : a < Cr.length) (hb : b < Cr.length),
      Cr[a]'ha = Cr[b]'hb → a = b :=
    fun ha hb hab => (List.Nodup.getElem_inj_iff hCr.1).mp hab
  have hXp_card : k ≤ X_plus.card := by
    have hinj : Set.InjOn (fun i : Fin C.length => if hi : i.1 + 1 < Cr.length then Cr[i.1 + 1]'hi else r) (X_idx : Set (Fin C.length)) := by
      intro i hi j hj heq
      simp only [Finset.mem_coe, X_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hi' : i.1 + 1 < Cr.length := by omega
      have hj' : j.1 + 1 < Cr.length := by omega
      simp only [dif_pos hi', dif_pos hj'] at heq
      exact Fin.ext (by have := hCr_inj hi' hj' heq; omega)
    rw [Finset.card_image_of_injOn hinj]
    exact hX_card
  have hYm_card : k ≤ Y_minus.card := by
    have hinj : Set.InjOn (fun i : Fin C.length => if hi : i.1 - 1 < Cr.length then Cr[i.1 - 1]'hi else r) (Y_idx : Set (Fin C.length)) := by
      intro i hi j hj heq
      simp only [Finset.mem_coe, Y_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hi' : i.1 - 1 < Cr.length := by omega
      have hj' : j.1 - 1 < Cr.length := by omega
      simp only [dif_pos hi', dif_pos hj'] at heq
      exact Fin.ext (by have := hCr_inj hi' hj' heq; omega)
    rw [Finset.card_image_of_injOn hinj]
    exact hY_card
  let Z_bad1 := Z_idx.filter (fun z => ∀ u ∈ X_plus, (Cr[z.1]'(by omega), u) ∉ H)
  let Z_bad2' := Z_idx.filter (fun z =>
    ∀ u ∈ Y_minus, ∀ hz : z.1 + 1 < Cr.length, (u, Cr[z.1 + 1]'hz) ∉ H)
  have hbad1_lt : Z_bad1.card < k := by
    by_contra hge
    push_neg at hge
    let Z1V := Z_bad1.image (fun z => Cr[z.1]'(by omega))
    have hZ1V_card : k ≤ Z1V.card := by
      have hinj : Set.InjOn (fun z : Fin C.length => Cr[z.1]'(by omega)) (Z_bad1 : Set (Fin C.length)) := by
        intro a _ b _ hab
        exact Fin.ext (hCr_inj _ _ hab)
      rw [Finset.card_image_of_injOn hinj]
      exact hge
    obtain ⟨v, hv, u, hu, hvu⟩ := hEdge Z1V X_plus hZ1V_card hXp_card
    rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
    exact (Finset.mem_filter.mp hz).2 u hu hvu
  have hbad2_lt : Z_bad2'.card < k := by
    by_contra hge
    push_neg at hge
    let Z2V := Z_bad2'.image (fun z => if hz : z.1 + 1 < Cr.length then Cr[z.1 + 1]'hz else r)
    have hZ2V_card : k ≤ Z2V.card := by
      have hinj : Set.InjOn (fun z : Fin C.length => if hz : z.1 + 1 < Cr.length then Cr[z.1 + 1]'hz else r) (Z_bad2' : Set (Fin C.length)) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Z_bad2', Z_idx, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have ha' : a.1 + 1 < Cr.length := by omega
        have hb' : b.1 + 1 < Cr.length := by omega
        simp only [dif_pos ha', dif_pos hb'] at hab
        exact Fin.ext (by have := hCr_inj ha' hb' hab; omega)
      rw [Finset.card_image_of_injOn hinj]
      exact hge
    obtain ⟨u, hu, v, hv, huv⟩ := hEdge Y_minus Z2V hYm_card hZ2V_card
    rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
    have hz_idx := (Finset.mem_filter.mp hz).1
    have hz_lt : z.1 + 1 < Cr.length := by
      simp only [Z_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hz_idx
      omega
    simp only [dif_pos hz_lt] at huv
    exact (Finset.mem_filter.mp hz).2 u hu hz_lt huv
  have hgood_ne : (Z_idx \ (Z_bad1 ∪ Z_bad2')).Nonempty := by
    apply Finset.card_pos.mp
    have h1 : (Z_bad1 ∪ Z_bad2').card ≤ Z_bad1.card + Z_bad2'.card := Finset.card_union_le _ _
    have h2 : Z_idx.card - (Z_bad1 ∪ Z_bad2').card ≤ (Z_idx \ (Z_bad1 ∪ Z_bad2')).card :=
      Finset.le_card_sdiff _ _
    omega
  obtain ⟨z, hz⟩ := hgood_ne
  rw [Finset.mem_sdiff, Finset.mem_union] at hz
  obtain ⟨hzZ, hz_not⟩ := hz
  have hz_not1 : z ∉ Z_bad1 := fun h => hz_not (Or.inl h)
  have hz_not2 : z ∉ Z_bad2' := fun h => hz_not (Or.inr h)
  have hz_bounds : b2 ≤ z.1 ∧ z.1 + 1 < C.length := by
    simpa [Z_idx] using hzZ
  have hz_lt_Cr : z.1 + 1 < Cr.length := by omega
  have hex1 : ∃ u ∈ X_plus, (Cr[z.1]'(by omega), u) ∈ H := by
    by_contra h
    push_neg at h
    exact hz_not1 (Finset.mem_filter.mpr ⟨hzZ, h⟩)
  have hex2 : ∃ u ∈ Y_minus, (u, Cr[z.1 + 1]'hz_lt_Cr) ∈ H := by
    by_contra h
    push_neg at h
    exact hz_not2 (Finset.mem_filter.mpr ⟨hzZ, fun u hu hz' => by simpa using h u hu⟩)
  obtain ⟨u1, hu1, hzu1⟩ := hex1
  obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hu1
  have hx_bounds : x.1 + 1 < b1 ∧ (Cr[x.1]'(by omega), r) ∈ H := by
    simpa [X_idx] using hxX
  have hx_lt_Cr : x.1 + 1 < Cr.length := by omega
  simp only [dif_pos hx_lt_Cr] at hzu1
  obtain ⟨u2, hu2, hu2z⟩ := hex2
  obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hu2
  have hy_bounds : b1 < y.1 ∧ y.1 < b2 ∧ (r, Cr[y.1]'(by omega)) ∈ H := by
    simpa [Y_idx] using hyY
  have hy_lt_Cr : y.1 - 1 < Cr.length := by omega
  simp only [dif_pos hy_lt_Cr] at hu2z
  obtain ⟨C', hC', hC'_len⟩ :=
    splice_cycle hCr r hr_Cr x.1 y.1 z.1 (by omega) (by omega) hz_lt_Cr
      hx_bounds.2 hy_bounds.2.2 hzu1 hu2z
  exact ⟨C', hC', by omega⟩

end AbsorbVertex

section MainTheorem

variable {m : ℕ}

/-- Main theorem: any digraph `H` on `Fin m` with the `k`-edge property and minimum
semidegree at least `10 * k + 6` (with `1 ≤ k` and `4 * k + 2 ≤ m`) has a directed
Hamilton cycle. -/
theorem exists_hamilton_cycle_of_edge_and_deg (H : Finset (Fin m × Fin m)) (k : ℕ)
    (hk : 1 ≤ k) (hm : 4 * k + 2 ≤ m)
    (hEdge : ∀ X Y : Finset (Fin m), k ≤ X.card → k ≤ Y.card → ∃ u ∈ X, ∃ v ∈ Y, (u, v) ∈ H)
    (hOut : ∀ v : Fin m, 10 * k + 6 ≤ (Finset.univ.filter (fun w => (v, w) ∈ H)).card)
    (hIn : ∀ v : Fin m, 10 * k + 6 ≤ (Finset.univ.filter (fun w => (w, v) ∈ H)).card) :
    ∃ C : List (Fin m), IsDirCycle H C ∧ C.length = m := by
  obtain ⟨P, hP, hPlen⟩ := exists_long_dirPath H k hEdge
  obtain ⟨C0, hC0, hC0len⟩ := close_path_to_cycle H k hk hEdge P hP (by omega)
  have hC0_lb : m ≤ C0.length + 4 * k := by omega
  suffices hstep : ∀ (rem : ℕ) (C : List (Fin m)),
      IsDirCycle H C → m ≤ C.length + 4 * k → m - C.length ≤ rem →
      ∃ C' : List (Fin m), IsDirCycle H C' ∧ C'.length = m by
    exact hstep (m - C0.length) C0 hC0 hC0_lb le_rfl
  intro rem
  induction rem with
  | zero =>
    intro C hC _ hrem
    have hle : C.length ≤ m := by
      calc C.length = C.toFinset.card := (List.toFinset_card_of_nodup hC.1).symm
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := by simp
    exact ⟨C, hC, by omega⟩
  | succ rem ih =>
    intro C hC hClb hrem
    have hle : C.length ≤ m := by
      calc C.length = C.toFinset.card := (List.toFinset_card_of_nodup hC.1).symm
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := by simp
    by_cases hfull : C.length = m
    · exact ⟨C, hC, hfull⟩
    · have hlt : C.toFinset.card < (Finset.univ : Finset (Fin m)).card := by
        rw [List.toFinset_card_of_nodup hC.1, Finset.card_univ, Fintype.card_fin]
        omega
      have hne_sdiff : ((Finset.univ : Finset (Fin m)) \ C.toFinset).Nonempty := by
        apply Finset.card_pos.mp
        have h1 := Finset.le_card_sdiff C.toFinset (Finset.univ : Finset (Fin m))
        omega
      obtain ⟨r, hr_sdiff⟩ := hne_sdiff
      have hr : r ∉ C := by
        have := (Finset.mem_sdiff.mp hr_sdiff).2
        simpa using this
      have hS_deg : 3 * (2 * k + 2) ≤
          (Finset.univ.filter (fun i : Fin C.length => (C[i.1]'i.2, r) ∈ H)).card := by
        let inV := Finset.univ.filter (fun w : Fin m => (w, r) ∈ H)
        have hsub : inV ⊆ (Finset.univ.filter (fun i : Fin C.length => (C[i.1]'i.2, r) ∈ H)).image
            (fun i : Fin C.length => C[i.1]'i.2) ∪ (Finset.univ \ C.toFinset) := by
          intro w hw
          by_cases hwC : w ∈ C
          · apply Finset.mem_union_left
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwC
            exact Finset.mem_image.mpr ⟨⟨i, hi⟩, by simpa [inV] using hw, rfl⟩
          · apply Finset.mem_union_right
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simpa using hwC⟩
        have hcard1 : inV.card ≤
            (Finset.univ.filter (fun i : Fin C.length => (C[i.1]'i.2, r) ∈ H)).card +
            (Finset.univ \ C.toFinset).card :=
          (Finset.card_le_card hsub).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))
        have hsdiff : (Finset.univ \ C.toFinset).card = m - C.length := by
          rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            List.toFinset_card_of_nodup hC.1]
        have hin : 10 * k + 6 ≤ inV.card := hIn r
        omega
      have hT_deg : 3 * (2 * k + 2) ≤
          (Finset.univ.filter (fun i : Fin C.length => (r, C[i.1]'i.2) ∈ H)).card := by
        let outV := Finset.univ.filter (fun w : Fin m => (r, w) ∈ H)
        have hsub : outV ⊆ (Finset.univ.filter (fun i : Fin C.length => (r, C[i.1]'i.2) ∈ H)).image
            (fun i : Fin C.length => C[i.1]'i.2) ∪ (Finset.univ \ C.toFinset) := by
          intro w hw
          by_cases hwC : w ∈ C
          · apply Finset.mem_union_left
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwC
            exact Finset.mem_image.mpr ⟨⟨i, hi⟩, by simpa [outV] using hw, rfl⟩
          · apply Finset.mem_union_right
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simpa using hwC⟩
        have hcard1 : outV.card ≤
            (Finset.univ.filter (fun i : Fin C.length => (r, C[i.1]'i.2) ∈ H)).card +
            (Finset.univ \ C.toFinset).card :=
          (Finset.card_le_card hsub).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))
        have hsdiff : (Finset.univ \ C.toFinset).card = m - C.length := by
          rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            List.toFinset_card_of_nodup hC.1]
        have hout : 10 * k + 6 ≤ outV.card := hOut r
        omega
      obtain ⟨C', hC', hC'_len⟩ := absorb_one_vertex H k hk hEdge C hC r hr hS_deg hT_deg
      exact ih C' hC' (by omega) (by omega)

end MainTheorem

end ErdosFaberLovasz.Impl.Thm39MergeT46.Mrg.SuperregHam
