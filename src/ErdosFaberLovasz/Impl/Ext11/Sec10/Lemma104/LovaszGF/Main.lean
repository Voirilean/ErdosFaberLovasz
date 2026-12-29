import Mathlib
import ErdosFaberLovasz.Specs.LovaszGFFactor

/-!
# Theorem 4.7: Lovász's `(g, f)`-factor theorem (for `g < f`)

Direct alternating-trail proof of Lovász's `(g, f)`-factor theorem when `g x < f x ≤ d_G(x)`
for all `x : V`. Because `g x < f x` strictly everywhere, no odd components arise and the
necessary and sufficient condition simplifies to
`e_G(S, T) ≤ ∑ s ∈ S, f s + ∑ t ∈ T, (d_G(t) - g(t))` for all disjoint `S, T ⊆ V`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma104.LovaszGF.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.LovaszGFFactor

section Helpers

variable {V : Type} [DecidableEq V]

/-- Edge-simple alternating trail starting at `r` with a non-`F` (`+`) edge.
`b = false` means the trail is empty (at `r`) or ends with an `F` (`-`) edge;
`b = true` means the trail ends with a `G \ F` (`+`) edge. -/
private inductive AltTrail (G F : Finset (Finset V)) (r : V) :
    V → Bool → List (Finset V) → Prop
  | nil : AltTrail G F r r false []
  | step_pos {u v : V} {es : List (Finset V)} :
      AltTrail G F r u false es →
      u ≠ v →
      ({u, v} : Finset V) ∈ G \ F →
      ({u, v} : Finset V) ∉ es →
      AltTrail G F r v true ({u, v} :: es)
  | step_neg {u v : V} {es : List (Finset V)} :
      AltTrail G F r u true es →
      u ≠ v →
      ({u, v} : Finset V) ∈ F →
      ({u, v} : Finset V) ∉ es →
      AltTrail G F r v false ({u, v} :: es)

/-- Toggle a list of edges against `F`. -/
private def toggle (F : Finset (Finset V)) : List (Finset V) → Finset (Finset V)
  | [] => F
  | e :: es =>
      let F' := toggle F es
      if e ∈ F' then F'.erase e else insert e F'

private lemma mem_toggle_of_not_mem {F : Finset (Finset V)} {e : Finset V}
    {es : List (Finset V)} (he : e ∉ es) :
    e ∈ toggle F es ↔ e ∈ F := by
  induction es with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.mem_cons, not_or] at he
    have ih' := ih he.2
    simp only [toggle]
    split_ifs with ha
    · rw [Finset.mem_erase]
      exact ⟨fun h => ih'.mp h.2, fun h => ⟨he.1, ih'.mpr h⟩⟩
    · rw [Finset.mem_insert]
      exact ⟨fun h => ih'.mp (h.resolve_left he.1), fun h => Or.inr (ih'.mpr h)⟩

private lemma toggle_subset {G F : Finset (Finset V)} {r v : V} {b : Bool}
    {es : List (Finset V)} (hFG : F ⊆ G) (ht : AltTrail G F r v b es) :
    toggle F es ⊆ G := by
  induction ht with
  | nil => exact hFG
  | @step_pos u v es hprev _ hmem hnotmem ih =>
    simp only [toggle]
    have hnot : ({u, v} : Finset V) ∉ toggle F es := by
      rw [mem_toggle_of_not_mem hnotmem]
      exact (Finset.mem_sdiff.mp hmem).2
    rw [if_neg hnot]
    exact Finset.insert_subset (Finset.mem_sdiff.mp hmem).1 ih
  | @step_neg u v es hprev _ hmem hnotmem ih =>
    simp only [toggle]
    have hin : ({u, v} : Finset V) ∈ toggle F es := by
      rw [mem_toggle_of_not_mem hnotmem]
      exact hmem
    rw [if_pos hin]
    exact Finset.Subset.trans (Finset.erase_subset _ _) ih

private lemma finsetDeg_insert_pair {H : Finset (Finset V)} {u v w : V}
    (huv : u ≠ v) (hnot : ({u, v} : Finset V) ∉ H) :
    (finsetDeg (insert ({u, v} : Finset V) H) w : ℤ) =
      (finsetDeg H w : ℤ) + (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
  unfold finsetDeg
  rw [Finset.filter_insert]
  by_cases hwu : w = u
  · subst hwu
    have hmem : w ∈ ({w, v} : Finset V) := by simp
    rw [if_pos hmem, Finset.card_insert_of_not_mem (by simp [hnot])]
    simp [huv]
  · by_cases hwv : w = v
    · subst hwv
      have hmem : w ∈ ({u, w} : Finset V) := by simp
      rw [if_pos hmem, Finset.card_insert_of_not_mem (by simp [hnot])]
      simp [Ne.symm huv]
    · have hnotmem : w ∉ ({u, v} : Finset V) := by simp [hwu, hwv]
      rw [if_neg hnotmem]
      simp [hwu, hwv]

private lemma finsetDeg_erase_pair {H : Finset (Finset V)} {u v w : V}
    (huv : u ≠ v) (hin : ({u, v} : Finset V) ∈ H) :
    (finsetDeg (H.erase ({u, v} : Finset V)) w : ℤ) =
      (finsetDeg H w : ℤ) - (if w = u then 1 else 0) - (if w = v then 1 else 0) := by
  have h1 := finsetDeg_insert_pair (H := H.erase ({u, v} : Finset V)) (w := w) huv
    (Finset.not_mem_erase _ _)
  rw [Finset.insert_erase hin] at h1
  linarith

/-- Exact degree change formula when toggling an alternating trail. -/
private lemma finsetDeg_toggle {G F : Finset (Finset V)} {r v : V} {b : Bool}
    {es : List (Finset V)} (ht : AltTrail G F r v b es) (w : V) :
    (finsetDeg (toggle F es) w : ℤ) =
      (finsetDeg F w : ℤ) +
        if b then (if w = r then 1 else 0) + (if w = v then 1 else 0)
        else (if w = r then 1 else 0) - (if w = v then 1 else 0) := by
  induction ht with
  | nil => simp [toggle]
  | @step_pos u v es hprev huv hmem hnotmem ih =>
    simp only [toggle]
    have hnot : ({u, v} : Finset V) ∉ toggle F es := by
      rw [mem_toggle_of_not_mem hnotmem]
      exact (Finset.mem_sdiff.mp hmem).2
    rw [if_neg hnot, finsetDeg_insert_pair huv hnot, ih]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  | @step_neg u v es hprev huv hmem hnotmem ih =>
    simp only [toggle]
    have hin : ({u, v} : Finset V) ∈ toggle F es := by
      rw [mem_toggle_of_not_mem hnotmem]
      exact hmem
    rw [if_pos hin, finsetDeg_erase_pair huv hin, ih]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring

/-- Any `+`-edge appearing in an alternating trail has an endpoint reachable via `+`. -/
private lemma mem_es_pos {G F : Finset (Finset V)} {r x : V} {b : Bool}
    {es : List (Finset V)} (ht : AltTrail G F r x b es)
    {e : Finset V} (he : e ∈ es) (hpos : e ∈ G \ F) :
    ∃ y ∈ e, ∃ es', AltTrail G F r y true es' := by
  induction ht with
  | nil => cases he
  | @step_pos u v es hprev huv hmem hnotmem ih =>
    simp only [List.mem_cons] at he
    rcases he with rfl | htl
    · exact ⟨v, by simp, ({u, v} :: es), AltTrail.step_pos hprev huv hmem hnotmem⟩
    · exact ih htl
  | @step_neg u v es hprev huv hmem hnotmem ih =>
    simp only [List.mem_cons] at he
    rcases he with rfl | htl
    · exact False.elim ((Finset.mem_sdiff.mp hpos).2 hmem)
    · exact ih htl

/-- Any `-`-edge appearing in an alternating trail has an endpoint reachable via `-`. -/
private lemma mem_es_neg {G F : Finset (Finset V)} {r x : V} {b : Bool}
    {es : List (Finset V)} (ht : AltTrail G F r x b es)
    {e : Finset V} (he : e ∈ es) (hneg : e ∈ F) :
    ∃ y ∈ e, ∃ es', AltTrail G F r y false es' := by
  induction ht with
  | nil => cases he
  | @step_pos u v es hprev huv hmem hnotmem ih =>
    simp only [List.mem_cons] at he
    rcases he with rfl | htl
    · exact False.elim ((Finset.mem_sdiff.mp hmem).2 hneg)
    · exact ih htl
  | @step_neg u v es hprev huv hmem hnotmem ih =>
    simp only [List.mem_cons] at he
    rcases he with rfl | htl
    · exact ⟨v, by simp, ({u, v} :: es), AltTrail.step_neg hprev huv hmem hnotmem⟩
    · exact ih htl

private lemma finsetDeg_sdiff {G F : Finset (Finset V)} (hFG : F ⊆ G) (w : V) :
    finsetDeg (G \ F) w + finsetDeg F w = finsetDeg G w := by
  unfold finsetDeg
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨heG, _⟩, hw⟩ | ⟨heF, hw⟩)
      · exact ⟨heG, hw⟩
      · exact ⟨hFG heF, hw⟩
    · rintro ⟨heG, hw⟩
      by_cases heF : e ∈ F
      · exact Or.inr ⟨heF, hw⟩
      · exact Or.inl ⟨⟨heG, heF⟩, hw⟩
  · rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1

private lemma crossEdges_card_add {G F : Finset (Finset V)} (hFG : F ⊆ G) (S T : Finset V) :
    (crossEdges F S T).card + (crossEdges (G \ F) S T).card = (crossEdges G S T).card := by
  unfold crossEdges
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨heF, hST⟩ | ⟨⟨heG, _⟩, hST⟩)
      · exact ⟨hFG heF, hST⟩
      · exact ⟨heG, hST⟩
    · rintro ⟨heG, hST⟩
      by_cases heF : e ∈ F
      · exact Or.inl ⟨heF, hST⟩
      · exact Or.inr ⟨⟨heG, heF⟩, hST⟩
  · rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1

/-- If every edge in `H` incident to `A` has its other endpoint in `B` (with `Disjoint A B`),
then `∑ a ∈ A, d_H(a) = (crossEdges H A B).card`. -/
private lemma sum_finsetDeg_eq_crossEdges {H : Finset (Finset V)}
    (hH2 : ∀ e ∈ H, e.card = 2) {A B : Finset V} (hAB : Disjoint A B)
    (hclose : ∀ e ∈ H, ∀ a ∈ A, a ∈ e → ∃ b ∈ B, b ∈ e ∧ b ≠ a) :
    ∑ a ∈ A, finsetDeg H a = (crossEdges H A B).card := by
  have h1 : ∑ a ∈ A, finsetDeg H a = ∑ e ∈ H, (A.filter (fun a => a ∈ e)).card := by
    unfold finsetDeg
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [h1]
  have h2 : (crossEdges H A B).card = ∑ e ∈ H, if e ∈ crossEdges H A B then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext e
    simp only [Finset.mem_filter, crossEdges]
    tauto
  rw [h2]
  refine Finset.sum_congr rfl fun e heH => ?_
  by_cases hcross : e ∈ crossEdges H A B
  · rw [if_pos hcross]
    have hneA : (e ∩ A).Nonempty := (Finset.mem_filter.mp hcross).2.1
    have hneB : (e ∩ B).Nonempty := (Finset.mem_filter.mp hcross).2.2
    rcases hneA with ⟨a, ha⟩
    rcases hneB with ⟨b, hb⟩
    have hae : a ∈ e := (Finset.mem_inter.mp ha).1
    have haA : a ∈ A := (Finset.mem_inter.mp ha).2
    have hbe : b ∈ e := (Finset.mem_inter.mp hb).1
    have hbB : b ∈ B := (Finset.mem_inter.mp hb).2
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hAB haA (h ▸ hbB)
    have he_eq : e = {a, b} := by
      have hsub : ({a, b} : Finset V) ⊆ e := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard : ({a, b} : Finset V).card = e.card := by
        rw [Finset.card_pair hab, hH2 e heH]
      exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm
    have hfilt : A.filter (fun x => x ∈ e) = {a} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, he_eq, Finset.mem_insert]
      constructor
      · rintro ⟨hxA, rfl | rfl⟩
        · rfl
        · exact False.elim (Finset.disjoint_left.mp hAB hxA hbB)
      · rintro rfl
        exact ⟨haA, Or.inl rfl⟩
    rw [hfilt, Finset.card_singleton]
  · rw [if_neg hcross]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a haA hae
    rcases hclose e heH a haA hae with ⟨b, hbB, hbe, _⟩
    apply hcross
    exact Finset.mem_filter.mpr ⟨heH, ⟨a, Finset.mem_inter.mpr ⟨hae, haA⟩⟩,
      ⟨b, Finset.mem_inter.mpr ⟨hbe, hbB⟩⟩⟩

private lemma crossEdges_comm (H : Finset (Finset V)) (S T : Finset V) :
    crossEdges H S T = crossEdges H T S := by
  ext e
  simp only [crossEdges, Finset.mem_filter, and_comm]

private lemma card_two_other {e : Finset V} (he : e.card = 2) {a : V} (ha : a ∈ e) :
    ∃ b : V, b ≠ a ∧ e = {a, b} := by
  rw [Finset.card_eq_two] at he
  rcases he with ⟨x, y, hxy, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨y, Ne.symm hxy, rfl⟩
  · exact ⟨x, hxy, Finset.pair_comm x a⟩

end Helpers

section MainTheorem

/-- Total lower-degree deficiency `∑ v, (g v - d_F(v))`. -/
private def deficiency {V : Type} [Fintype V] [DecidableEq V]
    (g : V → ℕ) (F : Finset (Finset V)) : ℕ :=
  ∑ v : V, (g v - finsetDeg F v)

/-- Theorem 4.7 (Lovász's `(g, f)`-factor theorem for `g < f`). -/
theorem lovasz_gf_factor : LovaszGFFactorStatement := by
  intro V _ _ G hG2 g f hgf hcond
  classical
  -- Consider all subgraphs F ⊆ G satisfying ∀ w, d_F(w) ≤ f(w).
  let valid : Finset (Finset (Finset V)) :=
    G.powerset.filter (fun F => ∀ w : V, finsetDeg F w ≤ f w)
  have h_empty_mem : (∅ : Finset (Finset V)) ∈ valid := by
    simp [valid, finsetDeg]
  -- Pick F ∈ valid minimizing deficiency(g, F).
  obtain ⟨F, hFmem, hFmin⟩ := Finset.exists_min_image valid (deficiency g) ⟨∅, h_empty_mem⟩
  have hFG : F ⊆ G := Finset.mem_powerset.mp (Finset.mem_filter.mp hFmem).1
  have hF_le : ∀ w : V, finsetDeg F w ≤ f w := (Finset.mem_filter.mp hFmem).2
  -- If deficiency is 0, F is already a (g, f)-factor.
  by_cases hdef0 : deficiency g F = 0
  · refine ⟨F, hFG, fun w => ⟨?_, hF_le w⟩⟩
    have h0 : g w - finsetDeg F w = 0 := by
      have hsum := Finset.sum_eq_zero_iff.mp hdef0
      exact hsum w (Finset.mem_univ w)
    omega
  -- Otherwise, pick r with d_F(r) < g(r).
  have hex_r : ∃ r : V, finsetDeg F r < g r := by
    by_contra hall
    push_neg at hall
    have : deficiency g F = 0 := by
      apply Finset.sum_eq_zero
      intro w _
      exact Nat.sub_eq_zero_of_le (hall w)
    exact hdef0 this
  obtain ⟨r, hr_lt⟩ := hex_r
  -- Define reachability sets S (via +) and T (via -).
  let S : Finset V := Finset.univ.filter (fun v => ∃ es, AltTrail G F r v true es)
  let T : Finset V := Finset.univ.filter (fun v => ∃ es, AltTrail G F r v false es)
  -- Helper: r ∈ T.
  have hrT : r ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨[], AltTrail.nil⟩
  -- Key property 1: r ∉ S.
  have hr_not_S : r ∉ S := by
    intro hrS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hrS
    obtain ⟨es, ht⟩ := hrS
    set F' := toggle F es
    have hF'G : F' ⊆ G := toggle_subset hFG ht
    have hF'deg : ∀ w : V, finsetDeg F' w =
        if w = r then finsetDeg F r + 2 else finsetDeg F w := by
      intro w
      have hZ : (finsetDeg F' w : ℤ) =
          (finsetDeg F w : ℤ) + ((if w = r then 1 else 0) + (if w = r then 1 else 0)) := by
        simpa [F'] using finsetDeg_toggle ht w
      split_ifs with hwr
      · subst hwr; simp only [↓reduceIte] at hZ; omega
      · simp only [hwr, ↓reduceIte] at hZ; omega
    have hF'valid : F' ∈ valid := by
      simp only [valid, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨hF'G, fun w => ?_⟩
      rw [hF'deg w]
      split_ifs with hwr
      · subst hwr
        have := (hgf w).1
        omega
      · exact hF_le w
    have hlt : deficiency g F' < deficiency g F := by
      apply Finset.sum_lt_sum
      · intro w _
        rw [hF'deg w]
        split_ifs with hwr
        · subst hwr; omega
        · exact le_rfl
      · refine ⟨r, Finset.mem_univ r, ?_⟩
        rw [hF'deg r, if_pos rfl]
        omega
    exact not_lt_of_ge (hFmin F' hF'valid) hlt
  -- Key property 2: ∀ s ∈ S, d_F(s) = f(s).
  have hS_eq : ∀ s ∈ S, finsetDeg F s = f s := by
    intro s hsS
    have hsr : s ≠ r := fun h => hr_not_S (h ▸ hsS)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hsS
    obtain ⟨es, ht⟩ := hsS
    by_contra hne
    have hslt : finsetDeg F s < f s := lt_of_le_of_ne (hF_le s) hne
    set F' := toggle F es
    have hF'G : F' ⊆ G := toggle_subset hFG ht
    have hF'deg : ∀ w : V, finsetDeg F' w =
        if w = r then finsetDeg F r + 1
        else if w = s then finsetDeg F s + 1
        else finsetDeg F w := by
      intro w
      have hZ : (finsetDeg F' w : ℤ) =
          (finsetDeg F w : ℤ) + ((if w = r then 1 else 0) + (if w = s then 1 else 0)) := by
        simpa [F'] using finsetDeg_toggle ht w
      split_ifs with hwr hws
      · subst hwr; simp only [↓reduceIte, Ne.symm hsr] at hZ; omega
      · subst hws; simp only [↓reduceIte, hsr] at hZ; omega
      · simp only [hwr, hws, ↓reduceIte] at hZ; omega
    have hF'valid : F' ∈ valid := by
      simp only [valid, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨hF'G, fun w => ?_⟩
      rw [hF'deg w]
      split_ifs with hwr hws
      · subst hwr; have := (hgf w).1; omega
      · subst hws; omega
      · exact hF_le w
    have hlt : deficiency g F' < deficiency g F := by
      apply Finset.sum_lt_sum
      · intro w _
        rw [hF'deg w]
        split_ifs with hwr hws
        · subst hwr; omega
        · subst hws; omega
        · exact le_rfl
      · refine ⟨r, Finset.mem_univ r, ?_⟩
        rw [hF'deg r, if_pos rfl]
        omega
    exact not_lt_of_ge (hFmin F' hF'valid) hlt
  -- Key property 3: ∀ t ∈ T, d_F(t) ≤ g(t).
  have hT_le : ∀ t ∈ T, finsetDeg F t ≤ g t := by
    intro t htT
    by_cases htr : t = r
    · subst htr; exact le_of_lt hr_lt
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at htT
    obtain ⟨es, ht⟩ := htT
    by_contra hgt
    push_neg at hgt
    set F' := toggle F es
    have hF'G : F' ⊆ G := toggle_subset hFG ht
    have hF'deg : ∀ w : V, finsetDeg F' w =
        if w = r then finsetDeg F r + 1
        else if w = t then finsetDeg F t - 1
        else finsetDeg F w := by
      intro w
      have hZ : (finsetDeg F' w : ℤ) =
          (finsetDeg F w : ℤ) + ((if w = r then 1 else 0) - (if w = t then 1 else 0)) := by
        simpa [F'] using finsetDeg_toggle ht w
      split_ifs with hwr hwt
      · subst hwr; simp only [↓reduceIte, Ne.symm htr] at hZ; omega
      · subst hwt; simp only [↓reduceIte, htr] at hZ; omega
      · simp only [hwr, hwt, ↓reduceIte] at hZ; omega
    have hF'valid : F' ∈ valid := by
      simp only [valid, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨hF'G, fun w => ?_⟩
      rw [hF'deg w]
      split_ifs with hwr hwt
      · subst hwr; have := (hgf w).1; omega
      · subst hwt; have := hF_le w; omega
      · exact hF_le w
    have hlt : deficiency g F' < deficiency g F := by
      apply Finset.sum_lt_sum
      · intro w _
        rw [hF'deg w]
        split_ifs with hwr hwt
        · subst hwr; omega
        · subst hwt; omega
        · exact le_rfl
      · refine ⟨r, Finset.mem_univ r, ?_⟩
        rw [hF'deg r, if_pos rfl]
        omega
    exact not_lt_of_ge (hFmin F' hF'valid) hlt
  -- Key property 4: S and T are disjoint.
  have hST_disj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    have h1 := hS_eq x hxS
    have h2 := hT_le x hxT
    have h3 := (hgf x).1
    omega
  -- Key property 5: Every F-edge incident to S has its other endpoint in T.
  have hF_close : ∀ e ∈ F, ∀ s ∈ S, s ∈ e → ∃ t ∈ T, t ∈ e ∧ t ≠ s := by
    intro e heF s hsS hse
    obtain ⟨u, hus, rfl⟩ := card_two_other (hG2 e (hFG heF)) hse
    refine ⟨u, ?_, by simp, hus⟩
    have hsS' := hsS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hsS'
    obtain ⟨es, ht⟩ := hsS'
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hmem : ({s, u} : Finset V) ∈ es
    · obtain ⟨y, hy, es', hty⟩ := mem_es_neg ht hmem heF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hys | hyu
      · subst hys
        exfalso
        have hyT : y ∈ T := by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨es', hty⟩
        exact Finset.disjoint_left.mp hST_disj hsS hyT
      · subst hyu
        exact ⟨es', hty⟩
    · exact ⟨({s, u} :: es), AltTrail.step_neg ht (Ne.symm hus) heF hmem⟩
  -- Key property 6: Every (G \ F)-edge incident to T has its other endpoint in S.
  have hGF_close : ∀ e ∈ G \ F, ∀ t ∈ T, t ∈ e → ∃ s ∈ S, s ∈ e ∧ s ≠ t := by
    intro e heGF t htT hte
    obtain ⟨u, hut, rfl⟩ := card_two_other (hG2 e (Finset.mem_sdiff.mp heGF).1) hte
    refine ⟨u, ?_, by simp, hut⟩
    have htT' := htT
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at htT'
    obtain ⟨es, ht⟩ := htT'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hmem : ({t, u} : Finset V) ∈ es
    · obtain ⟨y, hy, es', hty⟩ := mem_es_pos ht hmem heGF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hyt | hyu
      · subst hyt
        exfalso
        have hyS : y ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨es', hty⟩
        exact Finset.disjoint_left.mp hST_disj hyS htT
      · subst hyu
        exact ⟨es', hty⟩
    · exact ⟨({t, u} :: es), AltTrail.step_pos ht (Ne.symm hut) heGF hmem⟩
  -- Final counting contradiction!
  have hF2 : ∀ e ∈ F, e.card = 2 := fun e he => hG2 e (hFG he)
  have hGF2 : ∀ e ∈ G \ F, e.card = 2 := fun e he => hG2 e (Finset.mem_sdiff.mp he).1
  have hcrossF : ∑ s ∈ S, finsetDeg F s = (crossEdges F S T).card :=
    sum_finsetDeg_eq_crossEdges hF2 hST_disj hF_close
  have hcrossGF : ∑ t ∈ T, finsetDeg (G \ F) t = (crossEdges (G \ F) S T).card := by
    rw [crossEdges_comm]
    exact sum_finsetDeg_eq_crossEdges hGF2 hST_disj.symm hGF_close
  have hsumS : ∑ s ∈ S, finsetDeg F s = ∑ s ∈ S, f s :=
    Finset.sum_congr rfl fun s hs => hS_eq s hs
  have hsumT : ∑ t ∈ T, (finsetDeg G t - g t) < ∑ t ∈ T, finsetDeg (G \ F) t := by
    apply Finset.sum_lt_sum
    · intro t htT
      have h1 := finsetDeg_sdiff hFG t
      have h2 := hT_le t htT
      have h3 := (hgf t).1
      have h4 := (hgf t).2
      omega
    · refine ⟨r, hrT, ?_⟩
      have h1 := finsetDeg_sdiff hFG r
      have h3 := (hgf r).1
      have h4 := (hgf r).2
      omega
  have hcrossG := crossEdges_card_add hFG S T
  have hbound := hcond S T hST_disj
  omega

end MainTheorem

end ErdosFaberLovasz.Impl.Ext11.Sec10.Lemma104.LovaszGF.Main
