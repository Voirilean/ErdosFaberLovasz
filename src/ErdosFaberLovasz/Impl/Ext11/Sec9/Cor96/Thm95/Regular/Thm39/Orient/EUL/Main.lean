import Mathlib
import ErdosFaberLovasz.Specs.Thm39Aux
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39OrientAux

/-!
# Even-degree graph orientation via cycle decomposition

Proves `ErdosFaberLovasz.Specs.Thm39OrientAux.EvenGraphOrientStatement`:
every finite 2-graph `H : Finset (Finset V)` with all vertex degrees even admits an
orientation `D : Finset (V × V)` with `d⁺_D(v) = d⁻_D(v) = finsetDeg H v / 2` for every `v`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.EUL.Main

open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39OrientAux

section Helpers

variable {V : Type} [DecidableEq V]

private lemma finsetDeg_union_disjoint (H1 H2 : Finset (Finset V)) (hdisj : Disjoint H1 H2)
    (v : V) :
    finsetDeg (H1 ∪ H2) v = finsetDeg H1 v + finsetDeg H2 v := by
  unfold finsetDeg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hdisj

private lemma dOut_union_disjoint (D1 D2 : Finset (V × V)) (hdisj : Disjoint D1 D2) (v : V) :
    dOut (D1 ∪ D2) v = dOut D1 v + dOut D2 v := by
  unfold dOut
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hdisj

private lemma dIn_union_disjoint (D1 D2 : Finset (V × V)) (hdisj : Disjoint D1 D2) (v : V) :
    dIn (D1 ∪ D2) v = dIn D1 v + dIn D2 v := by
  unfold dIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hdisj

private lemma isOrientation_disjoint_arcs {H1 H2 : Finset (Finset V)} {D1 D2 : Finset (V × V)}
    (h1 : IsOrientation H1 D1) (h2 : IsOrientation H2 D2) (hdisj : Disjoint H1 H2) :
    Disjoint D1 D2 := by
  rw [Finset.disjoint_left]
  intro a ha1 ha2
  exact Finset.disjoint_left.mp hdisj (h1.1 a ha1).2 (h2.1 a ha2).2

private lemma isOrientation_union {H1 H2 : Finset (Finset V)} {D1 D2 : Finset (V × V)}
    (h1 : IsOrientation H1 D1) (h2 : IsOrientation H2 D2) (hdisj : Disjoint H1 H2) :
    IsOrientation (H1 ∪ H2) (D1 ∪ D2) := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with ha1 | ha2
    · exact ⟨(h1.1 a ha1).1, Finset.mem_union_left _ (h1.1 a ha1).2⟩
    · exact ⟨(h2.1 a ha2).1, Finset.mem_union_right _ (h2.1 a ha2).2⟩
  · intro u v huv hne
    have hnot12 : ∀ a, a ∈ D1 → {a.1, a.2} ∉ H2 := fun a ha =>
      Finset.disjoint_left.mp hdisj (h1.1 a ha).2
    have hnot21 : ∀ a, a ∈ D2 → {a.1, a.2} ∉ H1 := fun a ha =>
      Finset.disjoint_right.mp hdisj (h2.1 a ha).2
    rcases Finset.mem_union.mp huv with hH1 | hH2
    · have huv1 := h1.2 u v hH1 hne
      have hvu_not2 : (v, u) ∉ D2 := fun h => by
        have hm := (h2.1 (v, u) h).2
        rw [Finset.pair_comm] at hm
        exact Finset.disjoint_left.mp hdisj hH1 hm
      have huv_not2 : (u, v) ∉ D2 := fun h => hnot21 (u, v) h hH1
      constructor
      · rcases huv1.1 with h | h
        · exact Or.inl (Finset.mem_union_left _ h)
        · exact Or.inr (Finset.mem_union_left _ h)
      · rintro ⟨hu, hv⟩
        rcases Finset.mem_union.mp hu with hu1 | hu2
        · rcases Finset.mem_union.mp hv with hv1 | hv2
          · exact huv1.2 ⟨hu1, hv1⟩
          · exact hvu_not2 hv2
        · exact huv_not2 hu2
    · have huv2 := h2.2 u v hH2 hne
      have hvu_not1 : (v, u) ∉ D1 := fun h => by
        have hm := (h1.1 (v, u) h).2
        rw [Finset.pair_comm] at hm
        exact Finset.disjoint_right.mp hdisj hH2 hm
      have huv_not1 : (u, v) ∉ D1 := fun h => hnot12 (u, v) h hH2
      constructor
      · rcases huv2.1 with h | h
        · exact Or.inl (Finset.mem_union_right _ h)
        · exact Or.inr (Finset.mem_union_right _ h)
      · rintro ⟨hu, hv⟩
        rcases Finset.mem_union.mp hu with hu1 | hu2
        · exact huv_not1 hu1
        · rcases Finset.mem_union.mp hv with hv1 | hv2
          · exact hvu_not1 hv1
          · exact huv2.2 ⟨hu2, hv2⟩

/-- Simple path predicate in `H`: nonempty, duplicate-free, consecutive pairs form edges of `H`. -/
private def IsSimplePath (H : Finset (Finset V)) (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ L.Chain' (fun u w => u ≠ w ∧ ({u, w} : Finset V) ∈ H)

private lemma chain'_getElem {α : Type} {R : α → α → Prop} {L : List α}
    (h : L.Chain' R) : ∀ (i : ℕ) (hi : i + 1 < L.length), R L[i] L[i + 1] := by
  induction L with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    cases l with
    | nil => intro i hi; simp at hi
    | cons b t =>
      intro i hi
      cases i with
      | zero => exact (List.chain'_cons.mp h).1
      | succ j => exact ih (List.chain'_cons.mp h).2 j (by simpa using hi)

/-- Every nonempty graph with all degrees even contains a simple cycle of length ≥ 3. -/
private lemma exists_cycle_of_even_nonempty [Fintype V] (H : Finset (Finset V))
    (h2 : ∀ e ∈ H, e.card = 2) (heven : ∀ v : V, 2 ∣ finsetDeg H v) (hne : H.Nonempty) :
    ∃ (C : List V), 3 ≤ C.length ∧ C.Nodup ∧
      C.Chain' (fun u w => u ≠ w ∧ ({u, w} : Finset V) ∈ H) ∧
      ∃ (hC : C ≠ []), C.getLast hC ≠ C.head hC ∧
        ({C.getLast hC, C.head hC} : Finset V) ∈ H := by
  classical
  -- Step 1: produce a simple path of length 2 from an edge of H
  rcases hne with ⟨e0, he0⟩
  rcases Finset.card_eq_two.mp (h2 e0 he0) with ⟨v0, v1, hv01, rfl⟩
  have hpath2 : ∃ L : List V, L.length = 2 ∧ IsSimplePath H L := by
    refine ⟨[v0, v1], rfl, List.cons_ne_nil _ _, ?_, ?_⟩
    · simp [hv01]
    · simp [hv01, he0]
  -- Step 2: take a longest simple path (length ≤ Fintype.card V)
  let P : ℕ → Prop := fun k => ∃ L : List V, L.length = k ∧ IsSimplePath H L
  have hP2 : P 2 := hpath2
  have hbound : 2 ≤ Fintype.card V := by
    have hcard : ({v0, v1} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_pair hv01] at hcard
    exact hcard
  let kmax := Nat.findGreatest P (Fintype.card V)
  have hkmax_ge : 2 ≤ kmax := Nat.le_findGreatest hbound hP2
  have hPkmax : P kmax := Nat.findGreatest_spec hbound hP2
  rcases hPkmax with ⟨L, hLlen, hLne, hLnodup, hLchain⟩
  have hLge2 : 2 ≤ L.length := by omega
  -- Last vertex u and predecessor p
  let u : V := L[L.length - 1]'(by omega)
  let p : V := L[L.length - 2]'(by omega)
  have hpu : p ≠ u ∧ ({p, u} : Finset V) ∈ H := by
    have hc := chain'_getElem hLchain (L.length - 2) (by omega)
    have hidx : L.length - 2 + 1 = L.length - 1 := by omega
    simpa only [p, u, hidx] using hc
  -- Degree of u in H is ≥ 1 and even, so ≥ 2
  have hdeg_pos : 1 ≤ finsetDeg H u := by
    unfold finsetDeg
    exact Finset.card_pos.mpr ⟨{p, u}, Finset.mem_filter.mpr ⟨hpu.2, by simp⟩⟩
  have hdeg_ge2 : 2 ≤ finsetDeg H u := by
    rcases heven u with ⟨m, hm⟩
    omega
  -- Hence there is an edge e' ∈ H incident to u distinct from {p, u}
  have hex_edge : ∃ e' ∈ H, u ∈ e' ∧ e' ≠ {p, u} := by
    have hgt : 1 < (H.filter (fun e => u ∈ e)).card := by
      unfold finsetDeg at hdeg_ge2; omega
    rcases Finset.one_lt_card.mp hgt with ⟨e1, he1, e2, he2, hne12⟩
    by_cases h1 : e1 = {p, u}
    · refine ⟨e2, (Finset.mem_filter.mp he2).1, (Finset.mem_filter.mp he2).2, ?_⟩
      rintro rfl; exact hne12 h1
    · exact ⟨e1, (Finset.mem_filter.mp he1).1, (Finset.mem_filter.mp he1).2, h1⟩
  rcases hex_edge with ⟨e', he'H, hu_e', he'ne⟩
  rcases Finset.card_eq_two.mp (h2 e' he'H) with ⟨a, b, hab, rfl⟩
  have hneighbor : ∃ w : V, w ≠ u ∧ w ≠ p ∧ ({u, w} : Finset V) ∈ H := by
    rcases Finset.mem_insert.mp hu_e' with rfl | hb
    · refine ⟨b, hab.symm, ?_, he'H⟩
      intro hbp; subst hbp
      exact he'ne (Finset.pair_comm _ _)
    · have hbu : u = b := Finset.mem_singleton.mp hb
      subst hbu
      refine ⟨a, hab, ?_, by rwa [Finset.pair_comm]⟩
      intro hap; subst hap
      exact he'ne rfl
  rcases hneighbor with ⟨w, hwu, hwp, huwH⟩
  -- w must belong to L, otherwise L ++ [w] is a longer simple path
  have hw_mem : w ∈ L := by
    by_contra hw_not
    have hlen' : (L ++ [w]).length = kmax + 1 := by simp [hLlen]
    have hnodup' : (L ++ [w]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hLnodup, List.nodup_singleton w, ?_⟩
      intro x hx hy
      rw [List.mem_singleton.mp hy] at hx
      exact hw_not hx
    have hchain' : (L ++ [w]).Chain' (fun x y => x ≠ y ∧ ({x, y} : Finset V) ∈ H) := by
      rw [List.chain'_append]
      refine ⟨hLchain, List.chain'_singleton w, ?_⟩
      intro x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      have hx_last : x = u := by
        have hgl : ∀ (l : List V) (h : l ≠ []), l.getLast? = some (l.getLast h) := by
          intro l
          induction l with
          | nil => intro h; exact False.elim (h rfl)
          | cons a t ih =>
            cases t with
            | nil => intro _; rfl
            | cons b r => intro _; exact ih (List.cons_ne_nil _ _)
        rw [hgl L hLne, Option.mem_def, Option.some.injEq] at hx
        rw [← hx, List.getLast_eq_getElem]
      rw [hx_last]
      exact ⟨hwu.symm, huwH⟩
    have hcard_le : kmax + 1 ≤ Fintype.card V := by
      rw [← hlen']
      have := hnodup'.length_le_card
      simpa using this
    have hle : kmax + 1 ≤ kmax :=
      Nat.le_findGreatest hcard_le ⟨L ++ [w], hlen', List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), hnodup', hchain'⟩
    omega
  -- Take the suffix C = L.drop i where L[i] = w
  rcases List.mem_iff_getElem.mp hw_mem with ⟨i, hi_lt, hLi⟩
  have hi_ne_last : i ≠ L.length - 1 := by
    intro h
    have : w = u := by rw [← hLi]; simp only [u, h]
    exact hwu this
  have hi_ne_prev : i ≠ L.length - 2 := by
    intro h
    have : w = p := by rw [← hLi]; simp only [p, h]
    exact hwp this
  have hi_le : i + 3 ≤ L.length := by omega
  let C := L.drop i
  have hClen : 3 ≤ C.length := by simp only [C, List.length_drop]; omega
  have hCne : C ≠ [] := by
    intro h; rw [h] at hClen; simp at hClen
  have hCnodup : C.Nodup := hLnodup.drop
  have hCchain : C.Chain' (fun x y => x ≠ y ∧ ({x, y} : Finset V) ∈ H) := hLchain.drop i
  have hChead : C.head hCne = w := by
    rw [List.head_eq_getElem]
    simp only [C, List.getElem_drop, add_zero]
    exact hLi
  have hClast : C.getLast hCne = u := by
    rw [List.getLast_eq_getElem]
    simp only [C, List.length_drop, List.getElem_drop]
    have hidx : i + (L.length - i - 1) = L.length - 1 := by omega
    simp only [u, hidx]
  refine ⟨C, hClen, hCnodup, hCchain, hCne, ?_, ?_⟩
  · rw [hClast, hChead]; exact hwu.symm
  · rw [hClast, hChead]; exact huwH

/-- Orient a simple cycle `C` of length ≥ 3 into an arc set `D_C` and edge set `E_C`
with `d⁺ = d⁻ = deg / 2` at every vertex. -/
private lemma cycle_orientation (H : Finset (Finset V)) (C : List V)
    (hClen : 3 ≤ C.length) (hCnodup : C.Nodup)
    (hCchain : C.Chain' (fun u w => u ≠ w ∧ ({u, w} : Finset V) ∈ H))
    (hCne : C ≠ []) (hlast_ne : C.getLast hCne ≠ C.head hCne)
    (hlast_mem : ({C.getLast hCne, C.head hCne} : Finset V) ∈ H) :
    ∃ (E_C : Finset (Finset V)) (D_C : Finset (V × V)),
      E_C ⊆ H ∧ E_C.Nonempty ∧ IsOrientation E_C D_C ∧
      (∀ v : V, 2 ∣ finsetDeg E_C v ∧
        dOut D_C v = finsetDeg E_C v / 2 ∧ dIn D_C v = finsetDeg E_C v / 2) := by
  let m := C.length
  have hm3 : 3 ≤ m := hClen
  have hm0 : 0 < m := by omega
  let v : Fin m → V := fun k => C[k.1]'k.2
  let nxtIdx : Fin m → Fin m := fun k => ⟨(k.1 + 1) % m, Nat.mod_lt _ hm0⟩
  let prevIdx : Fin m → Fin m := fun k => ⟨(k.1 + m - 1) % m, Nat.mod_lt _ hm0⟩
  have hv_inj : Function.Injective v := by
    intro j k hjk
    exact Fin.ext ((List.Nodup.getElem_inj_iff hCnodup).mp hjk)
  have hnxt_prev : ∀ k : Fin m, nxtIdx (prevIdx k) = k := by
    intro ⟨k, hk⟩
    apply Fin.ext
    change ((k + m - 1) % m + 1) % m = k
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : (0 + m - 1) % m = m - 1 := by
        have h0 : 0 + m - 1 = m - 1 := by omega
        rw [h0]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : m - 1 + 1 = m := by omega
      rw [h2, Nat.mod_self]
    · have h1 : (k + m - 1) % m = k - 1 := by
        have : k + m - 1 = (k - 1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : k - 1 + 1 = k := by omega
      rw [h2, Nat.mod_eq_of_lt hk]
  have hprev_nxt : ∀ k : Fin m, prevIdx (nxtIdx k) = k := by
    intro ⟨k, hk⟩
    apply Fin.ext
    change ((k + 1) % m + m - 1) % m = k
    by_cases hkm : k + 1 = m
    · rw [hkm, Nat.mod_self]
      have h1 : 0 + m - 1 = m - 1 := by omega
      have hlt : m - 1 < m := by omega
      rw [h1, Nat.mod_eq_of_lt hlt]
      omega
    · have hlt : k + 1 < m := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h1 : k + 1 + m - 1 = k + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have hnxt_ne : ∀ k : Fin m, nxtIdx k ≠ k := by
    intro ⟨k, hk⟩ h
    have heq : (k + 1) % m = k := congrArg Fin.val h
    by_cases hkm : k + 1 = m
    · rw [hkm, Nat.mod_self] at heq; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
  have hnxt_ne_prev : ∀ k : Fin m, nxtIdx k ≠ prevIdx k := by
    intro ⟨k, hk⟩ h
    have heq : (k + 1) % m = (k + m - 1) % m := congrArg Fin.val h
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (0 + m - 1) % m = m - 1 := by
        have h0 : 0 + m - 1 = m - 1 := by omega
        rw [h0]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at heq
      omega
    · by_cases hkm : k + 1 = m
      · rw [hkm, Nat.mod_self] at heq
        have h1 : (k + m - 1) % m = k - 1 := by
          have : k + m - 1 = (k - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at heq
        have h1 : (k + m - 1) % m = k - 1 := by
          have : k + m - 1 = (k - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1] at heq; omega
  have hedge_valid : ∀ k : Fin m, v k ≠ v (nxtIdx k) ∧ ({v k, v (nxtIdx k)} : Finset V) ∈ H := by
    intro ⟨k, hk⟩
    by_cases hkm : k + 1 = m
    · have hv_last : v ⟨k, hk⟩ = C.getLast hCne := by
        rw [List.getLast_eq_getElem]
        have : k = m - 1 := by omega
        simp only [v, this, m]
      have hv_head : v (nxtIdx ⟨k, hk⟩) = C.head hCne := by
        rw [List.head_eq_getElem]
        have : (k + 1) % m = 0 := by rw [hkm, Nat.mod_self]
        simp only [v, nxtIdx, this]
      rw [hv_last, hv_head]
      exact ⟨hlast_ne, hlast_mem⟩
    · have hlt : k + 1 < m := by omega
      have hmod : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hlt
      have hc := chain'_getElem hCchain k hlt
      simpa only [v, nxtIdx, hmod] using hc
  let arc : Fin m → V × V := fun k => (v k, v (nxtIdx k))
  let edge : Fin m → Finset V := fun k => {v k, v (nxtIdx k)}
  let D_C : Finset (V × V) := Finset.univ.image arc
  let E_C : Finset (Finset V) := Finset.univ.image edge
  have hno_rev : ∀ j k : Fin m, ¬ (v j = v (nxtIdx k) ∧ v (nxtIdx j) = v k) := by
    rintro j k ⟨h1, h2⟩
    have hj : j = nxtIdx k := hv_inj h1
    have hk : nxtIdx j = k := hv_inj h2
    have h1' : nxtIdx k = prevIdx k := by
      rw [← hj]
      have := congrArg prevIdx hk
      rw [hprev_nxt] at this
      exact this
    exact hnxt_ne_prev k h1'
  have hedge_inj : Function.Injective edge := by
    intro j k hjk
    have h1 : v j ∈ edge k := by
      rw [← hjk]; exact Finset.mem_insert_self _ _
    have h2 : v (nxtIdx j) ∈ edge k := by
      rw [← hjk]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp h1 with h1a | h1b
    · exact hv_inj h1a
    · have h1b' : v j = v (nxtIdx k) := Finset.mem_singleton.mp h1b
      rcases Finset.mem_insert.mp h2 with h2a | h2b
      · exact False.elim (hno_rev j k ⟨h1b', h2a⟩)
      · have h2b' : v (nxtIdx j) = v (nxtIdx k) := Finset.mem_singleton.mp h2b
        have hnj : nxtIdx j = nxtIdx k := hv_inj h2b'
        have := congrArg prevIdx hnj
        rwa [hprev_nxt, hprev_nxt] at this
  have hEsub : E_C ⊆ H := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    exact (hedge_valid k).2
  have hEne : E_C.Nonempty := ⟨edge ⟨0, hm0⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hori : IsOrientation E_C D_C := by
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
      exact ⟨(hedge_valid k).1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · intro x y hxy hne
      rcases Finset.mem_image.mp hxy with ⟨k, _, hk⟩
      have hx : x ∈ edge k := by rw [hk]; simp
      have hy : y ∈ edge k := by rw [hk]; simp
      have hor : (x, y) ∈ D_C ∨ (y, x) ∈ D_C := by
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · rcases Finset.mem_insert.mp hy with hy1 | hy2
          · exact False.elim (hne hy1.symm)
          · rw [Finset.mem_singleton.mp hy2]
            exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        · rw [Finset.mem_singleton.mp hx2]
          rcases Finset.mem_insert.mp hy with rfl | hy2
          · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ k))
          · exact False.elim (hne (by rw [Finset.mem_singleton.mp hx2, Finset.mem_singleton.mp hy2]))
      have hnotboth : ¬ ((x, y) ∈ D_C ∧ (y, x) ∈ D_C) := by
        rintro ⟨h1, h2⟩
        rcases Finset.mem_image.mp h1 with ⟨j1, _, hj1⟩
        rcases Finset.mem_image.mp h2 with ⟨j2, _, hj2⟩
        have h1a : v j1 = x := congrArg Prod.fst hj1
        have h1b : v (nxtIdx j1) = y := congrArg Prod.snd hj1
        have h2a : v j2 = y := congrArg Prod.fst hj2
        have h2b : v (nxtIdx j2) = x := congrArg Prod.snd hj2
        exact hno_rev j1 j2 ⟨h1a.trans h2b.symm, h1b.trans h2a.symm⟩
      exact ⟨hor, hnotboth⟩
  refine ⟨E_C, D_C, hEsub, hEne, hori, ?_⟩
  intro x
  by_cases hx : ∃ k : Fin m, v k = x
  · rcases hx with ⟨k0, rfl⟩
    have hdOut : dOut D_C (v k0) = 1 := by
      unfold dOut
      have hfilt : D_C.filter (fun a => a.1 = v k0) = {arc k0} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_singleton, D_C, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨⟨k, rfl⟩, hk⟩
          have hk0 : k = k0 := hv_inj hk
          subst hk0; rfl
        · rintro rfl
          exact ⟨⟨k0, rfl⟩, rfl⟩
      rw [hfilt, Finset.card_singleton]
    have hdIn : dIn D_C (v k0) = 1 := by
      unfold dIn
      have hfilt : D_C.filter (fun a => a.2 = v k0) = {arc (prevIdx k0)} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_singleton, D_C, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨⟨k, rfl⟩, hk⟩
          have hnk : nxtIdx k = k0 := hv_inj hk
          have hkp : k = prevIdx k0 := by
            rw [← hprev_nxt k, hnk]
          subst hkp; rfl
        · rintro rfl
          exact ⟨⟨prevIdx k0, rfl⟩, by simp only [arc, hnxt_prev]⟩
      rw [hfilt, Finset.card_singleton]
    have hdeg : finsetDeg E_C (v k0) = 2 := by
      unfold finsetDeg
      have hfilt : E_C.filter (fun e => v k0 ∈ e) = {edge k0, edge (prevIdx k0)} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, E_C,
          Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨k, rfl⟩, hk⟩
          rcases Finset.mem_insert.mp hk with h1 | h2
          · left; rw [hv_inj h1.symm]
          · right
            have hnk : nxtIdx k = k0 := hv_inj (Finset.mem_singleton.mp h2).symm
            have hkp : k = prevIdx k0 := by rw [← hprev_nxt k, hnk]
            rw [hkp]
        · rintro (rfl | rfl)
          · exact ⟨⟨k0, rfl⟩, Finset.mem_insert_self _ _⟩
          · exact ⟨⟨prevIdx k0, rfl⟩, by
              simp only [edge, hnxt_prev, Finset.mem_insert, Finset.mem_singleton, or_true]⟩
      rw [hfilt, Finset.card_pair]
      intro hEq
      have hk_eq : k0 = prevIdx k0 := hedge_inj hEq
      have := congrArg nxtIdx hk_eq
      rw [hnxt_prev] at this
      exact hnxt_ne k0 this
    rw [hdOut, hdIn, hdeg]
    exact ⟨dvd_refl 2, rfl, rfl⟩
  · push_neg at hx
    have hdOut : dOut D_C x = 0 := by
      unfold dOut
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
      exact hx k
    have hdIn : dIn D_C x = 0 := by
      unfold dIn
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
      exact hx (nxtIdx k)
    have hdeg : finsetDeg E_C x = 0 := by
      unfold finsetDeg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      simp only [edge, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hx k).symm, (hx (nxtIdx k)).symm⟩
    rw [hdOut, hdIn, hdeg]
    exact ⟨dvd_zero 2, rfl, rfl⟩

/-- Auxiliary induction on `N ≥ H.card` for `even_orientation`. -/
private lemma even_orientation_aux [Fintype V] :
    ∀ (N : ℕ) (H : Finset (Finset V)), H.card ≤ N →
      (∀ e ∈ H, e.card = 2) → (∀ v : V, 2 ∣ finsetDeg H v) →
      ∃ D : Finset (V × V), IsOrientation H D ∧
        ∀ v : V, dOut D v = finsetDeg H v / 2 ∧ dIn D v = finsetDeg H v / 2 := by
  intro N
  induction N with
  | zero =>
    intro H hcard _ _
    have hH : H = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hH
    refine ⟨∅, ⟨fun _ h => False.elim (Finset.not_mem_empty _ h),
      fun _ _ h _ => False.elim (Finset.not_mem_empty _ h)⟩, ?_⟩
    intro v
    simp [dOut, dIn, finsetDeg]
  | succ N ih =>
    intro H hcard h2 heven
    by_cases hne : H.Nonempty
    · rcases exists_cycle_of_even_nonempty H h2 heven hne with
        ⟨C, hClen, hCnodup, hCchain, hCne, hlast_ne, hlast_mem⟩
      rcases cycle_orientation H C hClen hCnodup hCchain hCne hlast_ne hlast_mem with
        ⟨E_C, D_C, hEsub, hEne, horiC, hdegC⟩
      let H' : Finset (Finset V) := H \ E_C
      have hdisj : Disjoint H' E_C := Finset.sdiff_disjoint
      have hunion : H' ∪ E_C = H := Finset.sdiff_union_of_subset hEsub
      have hcard' : H'.card ≤ N := by
        have hsum : H'.card + E_C.card = H.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hEpos : 1 ≤ E_C.card := Finset.card_pos.mpr hEne
        omega
      have h2' : ∀ e ∈ H', e.card = 2 := fun e he => h2 e (Finset.mem_sdiff.mp he).1
      have heven' : ∀ v : V, 2 ∣ finsetDeg H' v := by
        intro v
        have hsum : finsetDeg H v = finsetDeg H' v + finsetDeg E_C v := by
          rw [← hunion, finsetDeg_union_disjoint H' E_C hdisj v]
        rcases heven v with ⟨a, ha⟩
        rcases (hdegC v).1 with ⟨b, hb⟩
        exact ⟨a - b, by omega⟩
      rcases ih H' hcard' h2' heven' with ⟨D', hori', hdeg'⟩
      have hdisjD : Disjoint D' D_C := isOrientation_disjoint_arcs hori' horiC hdisj
      refine ⟨D' ∪ D_C, ?_, ?_⟩
      · rw [← hunion]
        exact isOrientation_union hori' horiC hdisj
      · intro v
        have hsum : finsetDeg H v = finsetDeg H' v + finsetDeg E_C v := by
          rw [← hunion, finsetDeg_union_disjoint H' E_C hdisj v]
        have hdOut_eq : dOut (D' ∪ D_C) v = dOut D' v + dOut D_C v :=
          dOut_union_disjoint D' D_C hdisjD v
        have hdIn_eq : dIn (D' ∪ D_C) v = dIn D' v + dIn D_C v :=
          dIn_union_disjoint D' D_C hdisjD v
        rcases heven' v with ⟨a, ha⟩
        rcases (hdegC v).1 with ⟨b, hb⟩
        have h1 := (hdeg' v).1
        have h2d := (hdeg' v).2
        have h3 := (hdegC v).2.1
        have h4 := (hdegC v).2.2
        constructor <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨∅, ⟨fun _ h => False.elim (Finset.not_mem_empty _ h),
        fun _ _ h _ => False.elim (Finset.not_mem_empty _ h)⟩, ?_⟩
      intro v
      simp [dOut, dIn, finsetDeg]

end Helpers

theorem even_orientation : EvenGraphOrientStatement := by
  intro V _ _ H h2 heven
  exact even_orientation_aux H.card H le_rfl h2 heven

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.EUL.Main
