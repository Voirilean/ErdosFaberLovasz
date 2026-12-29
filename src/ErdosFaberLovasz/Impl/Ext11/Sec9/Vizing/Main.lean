import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Vizing's Theorem (Theorem 4.5)

Formalises Vizing's theorem (`ErdosFaberLovasz.Specs.Ext11Framework.VizingStatement`):
every finite simple graph `G` with maximum degree at most `D` admits a proper edge-colouring
with `D + 1` colours, using Vizing fans and Kempe chains.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Vizing.Main

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework

section VizingProof

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A partial proper edge-colouring of a 2-uniform graph `G` with `D + 1` colours,
represented as a symmetric partial map `V → V → Option (Fin (D + 1))`. -/
structure PartialCol (G : Finset (Finset V)) (D : ℕ) where
  col : V → V → Option (Fin (D + 1))
  symm : ∀ x y, col x y = col y x
  supp : ∀ x y k, col x y = some k → ({x, y} : Finset V) ∈ G
  proper : ∀ x y z k, col x y = some k → col x z = some k → y = z

/-- Colour `k` is free (unused) at vertex `x` under partial colouring `c`. -/
def Free {G : Finset (Finset V)} {D : ℕ} (c : PartialCol G D) (x : V) (k : Fin (D + 1)) : Prop :=
  ∀ y, c.col x y ≠ some k

/-- Every vertex in a graph of max degree `≤ D` has at least one free colour in `Fin (D + 1)`. -/
lemma exists_free {G : Finset (Finset V)} {D : ℕ}
    (hG : ∀ e ∈ G, e.card = 2)
    (hdeg : ∀ v : V, finsetDeg G v ≤ D)
    (c : PartialCol G D) (x : V) :
    ∃ k : Fin (D + 1), Free c x k := by
  classical
  let used : Finset (Fin (D + 1)) := Finset.univ.filter (fun k => ∃ y, c.col x y = some k)
  have hcard : used.card ≤ finsetDeg G x := by
    let f : Fin (D + 1) → Finset V := fun k =>
      if h : ∃ y, c.col x y = some k then ({x, h.choose} : Finset V) else ∅
    have hmaps : ∀ k ∈ used, f k ∈ G.filter (fun e => x ∈ e) := by
      intro k hk
      have hEx : ∃ y, c.col x y = some k := (Finset.mem_filter.mp hk).2
      simp only [f, dif_pos hEx, Finset.mem_filter, Finset.mem_insert, true_or, and_true]
      exact c.supp x hEx.choose k hEx.choose_spec
    have hinj : Set.InjOn f used := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 : ∃ y, c.col x y = some k₁ := (Finset.mem_filter.mp hk₁).2
      have h2 : ∃ y, c.col x y = some k₂ := (Finset.mem_filter.mp hk₂).2
      simp only [f, dif_pos h1, dif_pos h2] at heq
      have hne1 : x ≠ h1.choose := by
        intro hxx
        have hmem := c.supp x h1.choose k₁ h1.choose_spec
        have hc := hG _ hmem
        rw [← hxx] at hc
        simp at hc
      have hmem2 : h1.choose ∈ ({x, h2.choose} : Finset V) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
      have hy : h1.choose = h2.choose := hmem2.resolve_left hne1.symm
      have h1s := h1.choose_spec
      rw [hy, h2.choose_spec] at h1s
      exact Option.some.inj h1s.symm
    exact Finset.card_le_card_of_injOn f hmaps hinj
  have hlt : used.card < Fintype.card (Fin (D + 1)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (hcard.trans (hdeg x))
  have hne : (Finset.univ \ used).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨k, hk⟩ := hne
  refine ⟨k, fun y hy => ?_⟩
  have hnot : k ∉ used := (Finset.mem_sdiff.mp hk).2
  exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, y, hy⟩)

/-- A partial colouring `c` covers every edge in `G` except possibly `{u, v}`. -/
def CoversExcept {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) (u v : V) : Prop :=
  ∀ e ∈ G, e ≠ ({u, v} : Finset V) → ∀ x y, e = {x, y} → x ≠ y → (c.col x y).isSome

/-- A partial colouring `c` covers every edge in `G`. -/
def CoversAll {G : Finset (Finset V)} {D : ℕ} (c : PartialCol G D) : Prop :=
  ∀ e ∈ G, ∀ x y, e = {x, y} → x ≠ y → (c.col x y).isSome

/-- Helper: setting the colour of an uncoloured edge `{u, v}` to a mutually free colour `d`. -/
def colorEdge {G : Finset (Finset V)} {D : ℕ}
    (hG : ∀ e ∈ G, e.card = 2)
    (c : PartialCol G D) (u v : V) (huv : ({u, v} : Finset V) ∈ G)
    (d : Fin (D + 1)) (hfu : Free c u d) (hfv : Free c v d) :
    PartialCol G D where
  col x y := if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then some d else c.col x y
  symm x y := by
    by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · have h' : (y = u ∧ x = v) ∨ (y = v ∧ x = u) := by tauto
      simp [h, h']
    · have h' : ¬((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by tauto
      simp [h, h', c.symm]
  supp x y k hk := by
    by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · rw [Finset.pair_comm]; exact huv
    · simp only [h, ite_false] at hk
      exact c.supp x y k hk
  proper x y z k hxy hxz := by
    have hne : u ≠ v := by
      intro h; subst h; have hc := hG _ huv; simp at hc
    by_cases h1 : (x = u ∧ y = v) ∨ (x = v ∧ y = u) <;>
    by_cases h2 : (x = u ∧ z = v) ∨ (x = v ∧ z = u)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h21, rfl⟩ | ⟨h21, rfl⟩
      · rfl
      · exact (hne h21).elim
      · exact (hne h21.symm).elim
      · rfl
    · simp only [h1, ite_true] at hxy
      simp only [h2, ite_false] at hxz
      cases Option.some.inj hxy
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hfu z hxz).elim
      · exact (hfv z hxz).elim
    · simp only [h1, ite_false] at hxy
      simp only [h2, ite_true] at hxz
      cases Option.some.inj hxz
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hfu y hxy).elim
      · exact (hfv y hxy).elim
    · simp only [h1, ite_false] at hxy
      simp only [h2, ite_false] at hxz
      exact c.proper x y z k hxy hxz

/-- Helper: one-step fan shift — move colour `col₀` from `{u, v₁}` to `{u, v₀}` and uncolour `{u, v₁}`. -/
def shiftStep {G : Finset (Finset V)} {D : ℕ}
    (hG : ∀ e ∈ G, e.card = 2)
    (c : PartialCol G D) (u v₀ v₁ : V)
    (hv₀ : ({u, v₀} : Finset V) ∈ G)
    (hv₀₁ : v₀ ≠ v₁)
    (col₀ : Fin (D + 1)) (hc₁ : c.col u v₁ = some col₀) (hf₀ : Free c v₀ col₀) :
    PartialCol G D where
  col x y :=
    if (x = u ∧ y = v₀) ∨ (x = v₀ ∧ y = u) then some col₀
    else if (x = u ∧ y = v₁) ∨ (x = v₁ ∧ y = u) then none
    else c.col x y
  symm x y := by
    by_cases h0 : (x = u ∧ y = v₀) ∨ (x = v₀ ∧ y = u)
    · have h0' : (y = u ∧ x = v₀) ∨ (y = v₀ ∧ x = u) := by tauto
      simp [h0, h0']
    · have h0' : ¬((y = u ∧ x = v₀) ∨ (y = v₀ ∧ x = u)) := by tauto
      by_cases h1 : (x = u ∧ y = v₁) ∨ (x = v₁ ∧ y = u)
      · have h1' : (y = u ∧ x = v₁) ∨ (y = v₁ ∧ x = u) := by tauto
        simp [h0, h0', h1, h1']
      · have h1' : ¬((y = u ∧ x = v₁) ∨ (y = v₁ ∧ x = u)) := by tauto
        simp [h0, h0', h1, h1', c.symm]
  supp x y k hk := by
    by_cases h0 : (x = u ∧ y = v₀) ∨ (x = v₀ ∧ y = u)
    · rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv₀
      · rw [Finset.pair_comm]; exact hv₀
    · simp only [h0, ite_false] at hk
      by_cases h1 : (x = u ∧ y = v₁) ∨ (x = v₁ ∧ y = u)
      · simp [h1] at hk
      · simp only [h1, ite_false] at hk
        exact c.supp x y k hk
  proper x y z k hxy hxz := by
    have huv₀ : u ≠ v₀ := by intro h; subst h; have hc := hG _ hv₀; simp at hc
    by_cases hy0 : (x = u ∧ y = v₀) ∨ (x = v₀ ∧ y = u) <;>
    by_cases hz0 : (x = u ∧ z = v₀) ∨ (x = v₀ ∧ z = u)
    · rcases hy0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz0 with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
      · rfl
      · exact (huv₀ h2).elim
      · exact (huv₀ h2.symm).elim
      · rfl
    · simp only [hy0, ite_true] at hxy
      simp only [hz0, ite_false] at hxz
      cases Option.some.inj hxy
      by_cases hz1 : (x = u ∧ z = v₁) ∨ (x = v₁ ∧ z = u)
      · simp [hz1] at hxz
      · simp only [hz1, ite_false] at hxz
        rcases hy0 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx] at hxz
          have hz_eq := c.proper u z v₁ col₀ hxz hc₁
          exact (hz1 (Or.inl ⟨hx, hz_eq⟩)).elim
        · rw [hx] at hxz
          exact (hf₀ z hxz).elim
    · simp only [hy0, ite_false] at hxy
      simp only [hz0, ite_true] at hxz
      cases Option.some.inj hxz
      by_cases hy1 : (x = u ∧ y = v₁) ∨ (x = v₁ ∧ y = u)
      · simp [hy1] at hxy
      · simp only [hy1, ite_false] at hxy
        rcases hz0 with ⟨hx, hz⟩ | ⟨hx, hz⟩
        · rw [hx] at hxy
          have hy_eq := c.proper u y v₁ col₀ hxy hc₁
          exact (hy1 (Or.inl ⟨hx, hy_eq⟩)).elim
        · rw [hx] at hxy
          exact (hf₀ y hxy).elim
    · simp only [hy0, ite_false] at hxy
      simp only [hz0, ite_false] at hxz
      by_cases hy1 : (x = u ∧ y = v₁) ∨ (x = v₁ ∧ y = u)
      · simp [hy1] at hxy
      · simp only [hy1, ite_false] at hxy
        by_cases hz1 : (x = u ∧ z = v₁) ∨ (x = v₁ ∧ z = u)
        · simp [hz1] at hxz
        · simp only [hz1, ite_false] at hxz
          exact c.proper x y z k hxy hxz

/-- A Vizing fan at `u` is a nonempty nodup list of neighbours of `u` starting at an uncoloured
neighbour `v₀`, where each subsequent edge `{u, v_{i+1}}` has a colour free at `v_i`. -/
def IsFan {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) (u : V) (F : List V) : Prop :=
  ∃ hne : F ≠ [],
    F.Nodup ∧
    (∀ v ∈ F, ({u, v} : Finset V) ∈ G) ∧
    c.col u (F.head hne) = none ∧
    (∀ (i : ℕ) (hi : i + 1 < F.length),
      ∃ col, c.col u F[i + 1] = some col ∧ Free c F[i] col)

/-- Shifting a fan whose last vertex shares a free colour `d` with `u` yields a complete colouring. -/
lemma extend_by_fan {G : Finset (Finset V)} {D : ℕ}
    (hG : ∀ e ∈ G, e.card = 2)
    (u : V) :
    ∀ (F : List V) (hne : F ≠ []) (c : PartialCol G D),
      IsFan c u F →
      CoversExcept c u (F.head hne) →
      ∀ d : Fin (D + 1), Free c u d → Free c (F.getLast hne) d →
      ∃ c' : PartialCol G D, CoversAll c' := by
  intro F
  induction F with
  | nil => intro hne; exact (hne rfl).elim
  | cons v₀ rest ih =>
    intro hne c hfan hcov d hfu hflast
    cases rest with
    | nil =>
      rcases hfan with ⟨_, _, hmem, _, _⟩
      have hv₀ : ({u, v₀} : Finset V) ∈ G := hmem v₀ (by simp)
      refine ⟨colorEdge hG c u v₀ hv₀ d hfu hflast, ?_⟩
      intro e he x y hexy hxy
      by_cases hpair : e = ({u, v₀} : Finset V)
      · have hcases : (x = u ∧ y = v₀) ∨ (x = v₀ ∧ y = u) := by
          rw [hpair] at hexy
          have hx : x ∈ ({u, v₀} : Finset V) := by rw [hexy]; simp
          have hy : y ∈ ({u, v₀} : Finset V) := by rw [hexy]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hxy rfl).elim
        simp [colorEdge, hcases]
      · have hcases : ¬((x = u ∧ y = v₀) ∨ (x = v₀ ∧ y = u)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hpair hexy
          · exact hpair (by rw [hexy, Finset.pair_comm])
        simp only [colorEdge, hcases, ite_false]
        exact hcov e he hpair x y hexy hxy
    | cons v₁ tail =>
      rcases hfan with ⟨_, hnodup, hmem, _, hstep⟩
      have hv₀ : ({u, v₀} : Finset V) ∈ G := hmem v₀ (by simp)
      have hv₁ : ({u, v₁} : Finset V) ∈ G := hmem v₁ (by simp)
      have hv₀₁ : v₀ ≠ v₁ := (List.nodup_cons.mp hnodup).1 ∘ (fun h => by simp [h])
      have huv₀ : u ≠ v₀ := by intro h; subst h; have hc := hG _ hv₀; simp at hc
      have huv₁ : u ≠ v₁ := by intro h; subst h; have hc := hG _ hv₁; simp at hc
      have h0 : 0 + 1 < (v₀ :: v₁ :: tail).length := by simp
      obtain ⟨col₀, hc₁, hf₀⟩ := hstep 0 h0
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hc₁ hf₀
      let c₁ := shiftStep hG c u v₀ v₁ hv₀ hv₀₁ col₀ hc₁ hf₀
      have hnodup' : (v₁ :: tail).Nodup := (List.nodup_cons.mp hnodup).2
      have hv₀_not_in : v₀ ∉ v₁ :: tail := (List.nodup_cons.mp hnodup).1
      have hfree_other : ∀ w, w ≠ u → w ≠ v₀ → ∀ k, Free c w k → Free c₁ w k := by
        intro w hwu hwv₀ k hfw y hy
        simp only [c₁, shiftStep] at hy
        have h0' : ¬((w = u ∧ y = v₀) ∨ (w = v₀ ∧ y = u)) := by tauto
        rw [if_neg h0'] at hy
        split_ifs at hy
        exact hfw y hy
      have hfan₁ : IsFan c₁ u (v₁ :: tail) := by
        refine ⟨List.cons_ne_nil _ _, hnodup', fun v hv => hmem v (List.mem_cons_of_mem _ hv), ?_, ?_⟩
        · simp [List.head_cons, c₁, shiftStep, hv₀₁.symm, huv₀]
        · intro i hi
          have hi' : (i + 1) + 1 < (v₀ :: v₁ :: tail).length := by simpa using hi
          obtain ⟨col, hcu, hfi⟩ := hstep (i + 1) hi'
          simp only [List.getElem_cons_succ] at hcu hfi
          have hvi_ne_v₀ : (v₁ :: tail)[i] ≠ v₀ := fun heq =>
            hv₀_not_in (heq ▸ List.getElem_mem _)
          have hvi_ne_u : (v₁ :: tail)[i] ≠ u := by
            intro heq
            have hm := hmem ((v₁ :: tail)[i]) (List.mem_cons_of_mem _ (List.getElem_mem (Nat.lt_of_succ_lt hi)))
            rw [heq] at hm
            have hc := hG _ hm; simp at hc
          have hvip1_ne_v₀ : (v₁ :: tail)[i + 1] ≠ v₀ := fun heq =>
            hv₀_not_in (heq ▸ List.getElem_mem _)
          have hvip1_ne_v₁ : (v₁ :: tail)[i + 1] ≠ v₁ := by
            intro heq
            have := (List.Nodup.getElem_inj_iff hnodup').mp
              (by simpa using heq : (v₁ :: tail)[i + 1] = (v₁ :: tail)[0])
            omega
          simp only [List.getElem_cons_succ] at hvip1_ne_v₀ hvip1_ne_v₁
          refine ⟨col, ?_, hfree_other _ hvi_ne_u hvi_ne_v₀ col hfi⟩
          simp only [List.getElem_cons_succ, c₁, shiftStep, hvip1_ne_v₀, hvip1_ne_v₁,
            huv₀, huv₁, and_false, false_and, or_self, ite_false, hcu]
      have hcov₁ : CoversExcept c₁ u ((v₁ :: tail).head (List.cons_ne_nil _ _)) := by
        intro e he hne1 x y hexy hxy
        simp only [List.head_cons] at hne1
        simp only [c₁, shiftStep]
        by_cases h0' : (x = u ∧ y = v₀) ∨ (x = v₀ ∧ y = u)
        · simp [h0']
        · rw [if_neg h0']
          have h1' : ¬((x = u ∧ y = v₁) ∨ (x = v₁ ∧ y = u)) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hne1 hexy
            · exact hne1 (by rw [hexy, Finset.pair_comm])
          rw [if_neg h1']
          have hne0 : e ≠ ({u, v₀} : Finset V) := by
            intro hpair
            rw [hpair] at hexy
            have hx : x ∈ ({u, v₀} : Finset V) := by rw [hexy]; simp
            have hy : y ∈ ({u, v₀} : Finset V) := by rw [hexy]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact hxy rfl
            · exact h0' (Or.inl ⟨rfl, rfl⟩)
            · exact h0' (Or.inr ⟨rfl, rfl⟩)
            · exact hxy rfl
          exact hcov e he hne0 x y hexy hxy
      have hfu₁ : Free c₁ u d := by
        intro y hy
        simp only [c₁, shiftStep] at hy
        split_ifs at hy
        · have hcd : col₀ = d := Option.some.inj hy
          rw [hcd] at hc₁
          exact hfu v₁ hc₁
        · exact hfu y hy
      have hlast_ne_v₀ : (v₁ :: tail).getLast (List.cons_ne_nil _ _) ≠ v₀ := fun heq =>
        hv₀_not_in (heq ▸ List.getLast_mem _)
      have hlast_ne_u : (v₁ :: tail).getLast (List.cons_ne_nil _ _) ≠ u := by
        intro heq
        have hm := hmem ((v₁ :: tail).getLast (List.cons_ne_nil _ _))
          (List.mem_cons_of_mem _ (List.getLast_mem (List.cons_ne_nil _ _)))
        rw [heq] at hm; have hc := hG _ hm; simp at hc
      have hflast' : Free c ((v₁ :: tail).getLast (List.cons_ne_nil _ _)) d := by
        simpa [List.getLast_cons] using hflast
      exact ih (List.cons_ne_nil _ _) c₁ hfan₁ hcov₁ d hfu₁
        (hfree_other _ hlast_ne_u hlast_ne_v₀ d hflast')

/-- Alternating `{a, d}` adjacency relation in partial colouring `c`. -/
def AdjAD {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) (a d : Fin (D + 1)) (x y : V) : Prop :=
  c.col x y = some a ∨ c.col x y = some d

/-- The `{a, d}`-Kempe component of `u`. -/
def KempeComp {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) (a d : Fin (D + 1)) (u : V) (x : V) : Prop :=
  Relation.ReflTransGen (AdjAD c a d) u x

lemma adjAD_symm {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) (a d : Fin (D + 1)) {x y : V} :
    AdjAD c a d x y → AdjAD c a d y x := by
  intro h; unfold AdjAD at *; rw [c.symm]; exact h

lemma kempeComp_adj_iff {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) (a d : Fin (D + 1)) (u : V) {x y : V}
    (hadj : AdjAD c a d x y) :
    KempeComp c a d u x ↔ KempeComp c a d u y :=
  ⟨fun hx => Relation.ReflTransGen.tail hx hadj,
   fun hy => Relation.ReflTransGen.tail hy (adjAD_symm c a d hadj)⟩

/-- Swap colours `a` and `d` on the `{a, d}`-Kempe component of `u`. -/
noncomputable def swapKempe {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) (a d : Fin (D + 1)) (u : V) : PartialCol G D := by
  classical
  exact
    { col := fun x y =>
        if KempeComp c a d u x then
          if c.col x y = some a then some d
          else if c.col x y = some d then some a
          else c.col x y
        else c.col x y
      symm := fun x y => by
        by_cases ha : c.col x y = some a
        · have hadj : AdjAD c a d x y := Or.inl ha
          have hiff := kempeComp_adj_iff c a d u hadj
          have ha' : c.col y x = some a := by rw [c.symm]; exact ha
          by_cases hx : KempeComp c a d u x
          · simp [hx, hiff.mp hx, ha, ha']
          · simp [hx, mt hiff.mpr hx, ha, ha']
        · by_cases hd : c.col x y = some d
          · have hadj : AdjAD c a d x y := Or.inr hd
            have hiff := kempeComp_adj_iff c a d u hadj
            have hd' : c.col y x = some d := by rw [c.symm]; exact hd
            have ha' : c.col y x ≠ some a := by rw [c.symm]; exact ha
            by_cases hx : KempeComp c a d u x
            · simp [hx, hiff.mp hx, ha, ha', hd, hd']
            · simp [hx, mt hiff.mpr hx, ha, ha', hd, hd']
          · have ha' : c.col y x ≠ some a := by rw [c.symm]; exact ha
            have hd' : c.col y x ≠ some d := by rw [c.symm]; exact hd
            by_cases hx : KempeComp c a d u x <;> by_cases hy : KempeComp c a d u y <;>
              simp [hx, hy, ha, hd, ha', hd', c.symm]
      supp := fun x y k hk => by
        by_cases hx : KempeComp c a d u x
        · simp only [hx, ite_true] at hk
          split_ifs at hk with ha hd
          · exact c.supp x y a ha
          · exact c.supp x y d hd
          · exact c.supp x y k hk
        · simp only [hx, ite_false] at hk
          exact c.supp x y k hk
      proper := fun x y z k hxy hxz => by
        by_cases hx : KempeComp c a d u x
        · simp only [hx, ite_true] at hxy hxz
          split_ifs at hxy with hya hyd <;> split_ifs at hxz with hza hzd
          · exact c.proper x y z a hya hza
          · cases Option.some.inj hxy
            have : a = d := Option.some.inj hxz
            subst this; exact (hza hzd).elim
          · cases Option.some.inj hxy
            exact (hzd hxz).elim
          · cases Option.some.inj hxz
            have : a = d := Option.some.inj hxy
            subst this; exact (hya hyd).elim
          · exact c.proper x y z d hyd hzd
          · cases Option.some.inj hxy
            exact (hza hxz).elim
          · cases Option.some.inj hxz
            exact (hyd hxy).elim
          · cases Option.some.inj hxz
            exact (hya hxy).elim
          · exact c.proper x y z k hxy hxz
        · simp only [hx, ite_false] at hxy hxz
          exact c.proper x y z k hxy hxz }

lemma swapKempe_isSome {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) (a d : Fin (D + 1)) (u x y : V) :
    ((swapKempe c a d u).col x y).isSome ↔ (c.col x y).isSome := by
  classical
  simp only [swapKempe]
  split_ifs with hx ha hd
  · simp [ha]
  · simp [hd]
  · rfl
  · rfl

lemma swapKempe_col_ne {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) (a d : Fin (D + 1)) (u x y : V)
    {k : Fin (D + 1)} (hka : k ≠ a) (hkd : k ≠ d) :
    (swapKempe c a d u).col x y = some k ↔ c.col x y = some k := by
  classical
  simp only [swapKempe]
  split_ifs with hx ha hd
  · simp [hkd.symm, ha, hka.symm]
  · simp [hka.symm, hd, hkd.symm]
  · rfl
  · rfl

lemma swapKempe_free_ne {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) (a d : Fin (D + 1)) (u x : V)
    {k : Fin (D + 1)} (hka : k ≠ a) (hkd : k ≠ d) :
    Free (swapKempe c a d u) x k ↔ Free c x k := by
  constructor <;> intro hf y hy
  · exact hf y ((swapKempe_col_ne c a d u x y hka hkd).mpr hy)
  · exact hf y ((swapKempe_col_ne c a d u x y hka hkd).mp hy)

lemma swapKempe_free_d_of_mem {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) {a d : Fin (D + 1)} (had : a ≠ d) (u x : V)
    (hx : KempeComp c a d u x) (hfa : Free c x a) :
    Free (swapKempe c a d u) x d := by
  classical
  intro y hy
  simp only [swapKempe, hx, ite_true] at hy
  split_ifs at hy with ha hd
  · exact hfa y ha
  · exact had (Option.some.inj hy)
  · exact hd hy

lemma swapKempe_free_a_of_mem {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) {a d : Fin (D + 1)} (had : a ≠ d) (u x : V)
    (hx : KempeComp c a d u x) (hfd : Free c x d) :
    Free (swapKempe c a d u) x a := by
  classical
  intro y hy
  simp only [swapKempe, hx, ite_true] at hy
  split_ifs at hy with ha hd
  · exact had (Option.some.inj hy).symm
  · exact hfd y hd
  · exact ha hy

lemma swapKempe_free_not_mem {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) (a d : Fin (D + 1)) (u x : V)
    (hx : ¬ KempeComp c a d u x) (k : Fin (D + 1)) (hfk : Free c x k) :
    Free (swapKempe c a d u) x k := by
  classical
  intro y hy
  simp only [swapKempe, hx, ite_false] at hy
  exact hfk y hy

/-- Alternating colour sequence `d, a, d, a, ...`. -/
def altCol {D : ℕ} (a d : Fin (D + 1)) (n : ℕ) : Fin (D + 1) :=
  if Even n then d else a

/-- Deterministic step along an edge of colour `col` from `x`. -/
noncomputable def stepCol {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) (col : Fin (D + 1)) (x : V) : Option V := by
  classical
  exact if h : ∃ y, c.col x y = some col then some h.choose else none

lemma stepCol_eq_some_iff {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) (col : Fin (D + 1)) (x y : V) :
    stepCol c col x = some y ↔ c.col x y = some col := by
  classical
  unfold stepCol
  constructor
  · intro h
    split_ifs at h with hEx
    · have hy := Option.some.inj h
      rw [← hy]; exact hEx.choose_spec
  · intro hc
    have hEx : ∃ z, c.col x z = some col := ⟨y, hc⟩
    rw [dif_pos hEx]
    congr 1
    exact c.proper x hEx.choose y col hEx.choose_spec hc

/-- Deterministic alternating `{d, a}`-walk starting from `u`. -/
noncomputable def kempeWalk {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) (a d : Fin (D + 1)) (u : V) : ℕ → Option V
  | 0 => some u
  | n + 1 => (kempeWalk c a d u n).bind (stepCol c (altCol a d n))

lemma kempeWalk_none_of_le {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) (a d : Fin (D + 1)) (u : V) :
    ∀ {n k : ℕ}, kempeWalk c a d u n = none → n ≤ k → kempeWalk c a d u k = none := by
  intro n k hn hle
  induction k with
  | zero =>
    have : n = 0 := Nat.le_zero.mp hle
    subst this; exact hn
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact hn
    · simp [kempeWalk, ih (Nat.lt_succ_iff.mp hlt)]

lemma mem_kempeWalk_of_comp {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) {a d : Fin (D + 1)} (u : V) (hfa : Free c u a)
    {z : V} (hz : KempeComp c a d u z) :
    ∃ n, kempeWalk c a d u n = some z := by
  induction hz with
  | refl => exact ⟨0, rfl⟩
  | @tail x y _ hadj ih =>
    obtain ⟨n, hn⟩ := ih
    by_cases hcur : c.col x y = some (altCol a d n)
    · refine ⟨n + 1, ?_⟩
      simp [kempeWalk, hn, (stepCol_eq_some_iff c _ x y).mpr hcur]
    · cases n with
      | zero =>
        simp only [kempeWalk, Option.some.injEq] at hn
        subst hn
        simp only [altCol, Even.zero, ite_true] at hcur
        rcases hadj with ha | hd
        · exact (hfa y ha).elim
        · exact (hcur hd).elim
      | succ m =>
        simp only [kempeWalk] at hn
        cases hwm : kempeWalk c a d u m with
        | none => simp [hwm] at hn
        | some p =>
          simp only [hwm, Option.bind_some] at hn
          have hpx : c.col p x = some (altCol a d m) := (stepCol_eq_some_iff c _ p x).mp hn
          have hxp : c.col x p = some (altCol a d m) := by rw [c.symm]; exact hpx
          have hxy : c.col x y = some (altCol a d m) := by
            by_cases hm : Even m
            · have hm1 : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
              simp only [altCol, hm, ite_true]
              simp only [altCol, hm1, ite_false] at hcur
              exact hadj.resolve_left hcur
            · have hm1 : Even (m + 1) := by simpa [Nat.even_add_one] using hm
              simp only [altCol, hm, ite_false]
              simp only [altCol, hm1, ite_true] at hcur
              exact hadj.resolve_right hcur
          have hyp : y = p := c.proper x y p (altCol a d m) hxy hxp
          exact ⟨m, hyp ▸ hwm⟩

lemma kempeWalk_stops_at_free_d {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) {a d : Fin (D + 1)} (_had : a ≠ d) (u x : V)
    (hxu : x ≠ u) (hfd : Free c x d) {n : ℕ} (hn : kempeWalk c a d u n = some x) :
    kempeWalk c a d u (n + 1) = none := by
  cases n with
  | zero =>
    simp only [kempeWalk, Option.some.injEq] at hn
    exact (hxu hn.symm).elim
  | succ m =>
    have hn' := hn
    simp only [kempeWalk] at hn'
    cases hwm : kempeWalk c a d u m with
    | none => simp [hwm] at hn'
    | some p =>
      simp only [hwm, Option.bind_some] at hn'
      have hpx : c.col p x = some (altCol a d m) := (stepCol_eq_some_iff c _ p x).mp hn'
      have hxp : c.col x p = some (altCol a d m) := by rw [c.symm]; exact hpx
      have hnot_even : ¬ Even m := by
        intro hm
        simp only [altCol, hm, ite_true] at hxp
        exact hfd p hxp
      have heven : Even (m + 1) := by simpa [Nat.even_add_one] using hnot_even
      have hstep : stepCol c d x = none := by
        classical
        unfold stepCol
        split_ifs with hEx
        · exact (hfd hEx.choose hEx.choose_spec).elim
        · rfl
      rw [kempeWalk, hn]
      simp [altCol, heven, hstep]

/-- In a Kempe component of `u` (with `a` free at `u`), at most one vertex `x ≠ u` has `d` free. -/
lemma kempeComp_at_most_one_free_d {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) {a d : Fin (D + 1)} (had : a ≠ d) (u : V) (hfa : Free c u a)
    {x y : V} (hx : KempeComp c a d u x) (hy : KempeComp c a d u y)
    (hxu : x ≠ u) (hyu : y ≠ u) (hfx : Free c x d) (hfy : Free c y d) :
    x = y := by
  obtain ⟨nx, hnx⟩ := mem_kempeWalk_of_comp c u hfa hx
  obtain ⟨ny, hny⟩ := mem_kempeWalk_of_comp c u hfa hy
  have hstopx := kempeWalk_stops_at_free_d c had u x hxu hfx hnx
  have hstopy := kempeWalk_stops_at_free_d c had u y hyu hfy hny
  have hle1 : ny ≤ nx := by
    by_contra hlt
    have hnone := kempeWalk_none_of_le c a d u hstopx (Nat.lt_of_not_ge hlt)
    rw [hny] at hnone; cases hnone
  have hle2 : nx ≤ ny := by
    by_contra hlt
    have hnone := kempeWalk_none_of_le c a d u hstopy (Nat.lt_of_not_ge hlt)
    rw [hnx] at hnone; cases hnone
  have heq : nx = ny := le_antisymm hle2 hle1
  rw [heq, hny] at hnx
  exact Option.some.inj hnx.symm

/-- Existence of a maximal Vizing fan starting from a given fan `F`. -/
lemma exists_maximal_fan {G : Finset (Finset V)} {D : ℕ}
    (c : PartialCol G D) (u : V) :
    ∀ (m : ℕ) (F : List V) (hne : F ≠ []),
      Fintype.card V - F.length ≤ m →
      IsFan c u F →
      ∃ (F' : List V) (hne' : F' ≠ []),
        IsFan c u F' ∧
        F'.head hne' = F.head hne ∧
        (∀ w col, ({u, w} : Finset V) ∈ G → c.col u w = some col →
          Free c (F'.getLast hne') col → w ∈ F') := by
  intro m
  induction m with
  | zero =>
    intro F hne hlen hfan
    refine ⟨F, hne, hfan, rfl, ?_⟩
    intro w _ _ _ _
    have hnodup := hfan.2.1
    have hcard : F.toFinset.card = F.length := List.toFinset_card_of_nodup hnodup
    have hle : F.length ≤ Fintype.card V := by
      rw [← hcard]; exact Finset.card_le_univ _
    have heq : F.toFinset.card = Fintype.card V := by omega
    have huniv : F.toFinset = Finset.univ := Finset.eq_univ_of_card _ heq
    exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ w)
  | succ m ih =>
    intro F hne hlen hfan
    by_cases hmax : ∀ w col, ({u, w} : Finset V) ∈ G → c.col u w = some col →
        Free c (F.getLast hne) col → w ∈ F
    · exact ⟨F, hne, hfan, rfl, hmax⟩
    · push_neg at hmax
      obtain ⟨w, col, hmemw, hcuw, hfw, hnotmem⟩ := hmax
      let F1 := F ++ [w]
      have hne1 : F1 ≠ [] := List.append_ne_nil_of_left_ne_nil hne _
      have hhead1 : F1.head hne1 = F.head hne := List.head_append_of_ne_nil hne
      have hfan1 : IsFan c u F1 := by
        rcases hfan with ⟨_, hnodup, hmem, hhead0, hstep⟩
        refine ⟨hne1, ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnodup, List.nodup_singleton w, ?_⟩
          intro x hx hxw
          simp only [List.mem_singleton] at hxw
          exact hnotmem (hxw ▸ hx)
        · intro v hv
          simp only [F1, List.mem_append, List.mem_singleton] at hv
          rcases hv with hv | rfl
          · exact hmem v hv
          · exact hmemw
        · rw [hhead1]; exact hhead0
        · intro i hi
          simp only [F1, List.length_append, List.length_singleton] at hi
          by_cases hil : i + 1 < F.length
          · obtain ⟨col', h1, h2⟩ := hstep i hil
            have hi0 : i < F.length := Nat.lt_of_succ_lt hil
            refine ⟨col', ?_, ?_⟩
            · simpa [F1, List.getElem_append_left hil] using h1
            · simpa [F1, List.getElem_append_left hi0] using h2
          · have hieq : i + 1 = F.length := by omega
            have hi0 : i < F.length := by omega
            refine ⟨col, ?_, ?_⟩
            · simp [F1, List.getElem_append_right (by omega : F.length ≤ i + 1), hieq]
              exact hcuw
            · have hlast_eq : F[i] = F.getLast hne := by
                rw [List.getLast_eq_getElem F hne]
                congr 1; omega
              simpa [F1, List.getElem_append_left hi0, hlast_eq] using hfw
      have hlen1 : Fintype.card V - F1.length ≤ m := by
        have hlenF1 : F1.length = F.length + 1 := by simp [F1]
        have hle : F1.length ≤ Fintype.card V := by
          rw [← List.toFinset_card_of_nodup hfan1.2.1]
          exact Finset.card_le_univ _
        omega
      obtain ⟨F', hne', hfan', hhead', hmax'⟩ := ih F1 hne1 hlen1 hfan1
      exact ⟨F', hne', hfan', hhead'.trans hhead1, hmax'⟩

/-- Main extension step: given a proper partial colouring covering `G \ {{u, v₀}}`,
extend it to a proper partial colouring covering all of `G`. -/
lemma extend_edge {G : Finset (Finset V)} {D : ℕ}
    (hG : ∀ e ∈ G, e.card = 2)
    (hdeg : ∀ v : V, finsetDeg G v ≤ D)
    (c : PartialCol G D) (u v₀ : V)
    (huv₀ : ({u, v₀} : Finset V) ∈ G)
    (hnone : c.col u v₀ = none)
    (hcov : CoversExcept c u v₀) :
    ∃ c' : PartialCol G D, CoversAll c' := by
  have hinit_fan : IsFan c u [v₀] := by
    refine ⟨List.cons_ne_nil _ _, List.nodup_singleton v₀, ?_, hnone, ?_⟩
    · intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact huv₀
    · intro i hi; simp at hi
  obtain ⟨F, hne, hfan, hhead, hmax⟩ :=
    exists_maximal_fan c u (Fintype.card V) [v₀] (List.cons_ne_nil _ _) (Nat.sub_le _ _) hinit_fan
  simp only [List.head_cons] at hhead
  have hcovF : CoversExcept c u (F.head hne) := hhead ▸ hcov
  obtain ⟨d, hfd⟩ := exists_free hG hdeg c (F.getLast hne)
  by_cases hfu_d : Free c u d
  · exact extend_by_fan hG u F hne c hfan hcovF d hfu_d hfd
  · obtain ⟨a, hfa⟩ := exists_free hG hdeg c u
    have had : a ≠ d := by
      intro heq; subst heq; exact hfu_d hfa
    unfold Free at hfu_d
    push_neg at hfu_d
    obtain ⟨w, hcuw⟩ := hfu_d
    have hmemw : ({u, w} : Finset V) ∈ G := c.supp u w d hcuw
    have hw_in_F : w ∈ F := hmax w d hmemw hcuw hfd
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hw_in_F
    rcases hfan with ⟨_, hnodup, hmemF, hhead_none, hstep⟩
    have hj_pos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := Nat.eq_zero_of_not_pos h0
      subst hj0
      have h0eq : F[0] = F.head hne := (List.head_eq_getElem F hne).symm
      rw [h0eq] at hj_eq
      rw [← hj_eq, hhead_none] at hcuw
      cases hcuw
    have hjm1_lt : j - 1 + 1 < F.length := by omega
    obtain ⟨col_j, hcu_j, hfd_jm1⟩ := hstep (j - 1) hjm1_lt
    have hj_idx : j - 1 + 1 = j := by omega
    have hcol_j_eq : col_j = d := by
      have : F[j - 1 + 1] = w := by simpa [hj_idx] using hj_eq
      rw [this] at hcu_j
      rw [hcuw] at hcu_j
      exact Option.some.inj hcu_j.symm
    rw [hcol_j_eq] at hfd_jm1
    let v_prev := F[j - 1]
    let v_last := F.getLast hne
    have hv_prev_ne_last : v_prev ≠ v_last := by
      intro heq
      have hlast_idx : v_last = F[F.length - 1] := List.getLast_eq_getElem F hne
      rw [hlast_idx] at heq
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp heq
      have hw_ne_last : w ≠ v_last := by
        intro hwl
        rw [hwl] at hcuw
        exact hfd u (by rw [c.symm]; exact hcuw)
      have hj_lt_last : j < F.length - 1 := by
        have : j ≠ F.length - 1 := by
          intro hjl
          apply hw_ne_last
          rw [← hj_eq, hlast_idx]; congr 1
        omega
      omega
    have hv_prev_ne_u : v_prev ≠ u := by
      intro heq
      have hm := hmemF v_prev (List.getElem_mem _)
      rw [heq] at hm; have hc := hG _ hm; simp at hc
    have hv_last_ne_u : v_last ≠ u := by
      intro heq
      have hm := hmemF v_last (List.getLast_mem _)
      rw [heq] at hm; have hc := hG _ hm; simp at hc
    let c₁ := swapKempe c a d u
    have hfu_d1 : Free c₁ u d :=
      swapKempe_free_d_of_mem c had u u Relation.ReflTransGen.refl hfa
    have hcov₁ : CoversExcept c₁ u (F.head hne) := by
      intro e he hnee x y hexy hxy
      exact (swapKempe_isSome c a d u x y).mpr (hcovF e he hnee x y hexy hxy)
    by_cases hcomp_prev : KempeComp c a d u v_prev
    · have hnot_last : ¬ KempeComp c a d u v_last := by
        intro hcomp_last
        exact hv_prev_ne_last
          (kempeComp_at_most_one_free_d c had u hfa hcomp_prev hcomp_last
            hv_prev_ne_u hv_last_ne_u hfd_jm1 hfd)
      have hfd_last1 : Free c₁ v_last d :=
        swapKempe_free_not_mem c a d u v_last hnot_last d hfd
      have hfan₁ : IsFan c₁ u F := by
        refine ⟨hne, hnodup, hmemF, ?_, ?_⟩
        · by_contra hsome
          have h1 : (c₁.col u (F.head hne)).isSome := Option.ne_none_iff_isSome.mp hsome
          have h2 : (c.col u (F.head hne)).isSome := (swapKempe_isSome c a d u _ _).mp h1
          rw [hhead_none] at h2; simp at h2
        · intro i hi
          by_cases hij : i + 1 = j
          · refine ⟨a, ?_, ?_⟩
            · have hFi : F[i + 1] = w := by simpa [hij] using hj_eq
              rw [hFi]
              classical
              have hku : KempeComp c a d u u := Relation.ReflTransGen.refl
              simp [c₁, swapKempe, hku, hcuw, had.symm]
            · have hFi : F[i] = v_prev := by
                show F[i] = F[j - 1]
                congr 1; omega
              rw [hFi]
              exact swapKempe_free_a_of_mem c had u v_prev hcomp_prev hfd_jm1
          · obtain ⟨col, hcu, hfi⟩ := hstep i hi
            have hcol_ne_a : col ≠ a := by
              intro hca; subst hca; exact hfa _ hcu
            have hcol_ne_d : col ≠ d := by
              intro hcd
              rw [hcd] at hcu
              have hFeq : F[i + 1] = w := c.proper u F[i + 1] w d hcu hcuw
              rw [← hj_eq] at hFeq
              exact hij ((List.Nodup.getElem_inj_iff hnodup).mp hFeq)
            exact ⟨col,
              (swapKempe_col_ne c a d u u F[i + 1] hcol_ne_a hcol_ne_d).mpr hcu,
              (swapKempe_free_ne c a d u F[i] hcol_ne_a hcol_ne_d).mpr hfi⟩
      exact extend_by_fan hG u F hne c₁ hfan₁ hcov₁ d hfu_d1 hfd_last1
    · let F' := F.take j
      have hlenF' : F'.length = j := List.length_take_of_le (Nat.le_of_lt hj_lt)
      have hneF' : F' ≠ [] := by
        intro h; have := congrArg List.length h; simp [hlenF'] at this; omega
      have hheadF' : F'.head hneF' = F.head hne := by
        rw [List.head_eq_getElem F' hneF', List.head_eq_getElem F hne]
        exact List.getElem_take F
      have hlastF' : F'.getLast hneF' = v_prev := by
        rw [List.getLast_eq_getElem F' hneF']
        simp only [F', List.getElem_take]
        show F[F'.length - 1] = F[j - 1]
        congr 1; omega
      have hfd_prev1 : Free c₁ (F'.getLast hneF') d := by
        rw [hlastF']
        exact swapKempe_free_not_mem c a d u v_prev hcomp_prev d hfd_jm1
      have hfan₁ : IsFan c₁ u F' := by
        refine ⟨hneF', hnodup.take, fun v hv => hmemF v (List.mem_of_mem_take hv), ?_, ?_⟩
        · rw [hheadF']
          by_contra hsome
          have h1 : (c₁.col u (F.head hne)).isSome := Option.ne_none_iff_isSome.mp hsome
          have h2 : (c.col u (F.head hne)).isSome := (swapKempe_isSome c a d u _ _).mp h1
          rw [hhead_none] at h2; simp at h2
        · intro i hi
          have hi_lt_j : i + 1 < j := by omega
          have hi_lt_F : i + 1 < F.length := Nat.lt_trans hi_lt_j hj_lt
          obtain ⟨col, hcu, hfi⟩ := hstep i hi_lt_F
          have hcol_ne_a : col ≠ a := by
            intro hca; subst hca; exact hfa _ hcu
          have hcol_ne_d : col ≠ d := by
            intro hcd
            rw [hcd] at hcu
            have hFeq : F[i + 1] = w := c.proper u F[i + 1] w d hcu hcuw
            rw [← hj_eq] at hFeq
            have := (List.Nodup.getElem_inj_iff hnodup).mp hFeq
            omega
          refine ⟨col, ?_, ?_⟩
          · simp only [F', List.getElem_take]
            exact (swapKempe_col_ne c a d u u F[i + 1] hcol_ne_a hcol_ne_d).mpr hcu
          · simp only [F', List.getElem_take]
            exact (swapKempe_free_ne c a d u F[i] hcol_ne_a hcol_ne_d).mpr hfi
      exact extend_by_fan hG u F' hneF' c₁ hfan₁ (hheadF'.symm ▸ hcov₁) d hfu_d1 hfd_prev1

/-- Every 2-uniform graph of max degree `≤ D` has a complete `PartialCol G D`. -/
lemma exists_complete_partialCol (G : Finset (Finset V)) (D : ℕ)
    (hG : ∀ e ∈ G, e.card = 2) (hdeg : ∀ v : V, finsetDeg G v ≤ D) :
    ∃ c : PartialCol G D, CoversAll c := by
  induction G using Finset.induction_on with
  | empty =>
    refine ⟨⟨fun _ _ => none, fun _ _ => rfl, (fun _ _ _ h => by cases h),
      (fun _ _ _ _ h => by cases h)⟩, ?_⟩
    intro e he; exact (Finset.not_mem_empty e he).elim
  | @insert e₀ G' he₀ ih =>
    have hG' : ∀ e ∈ G', e.card = 2 := fun e he => hG e (Finset.mem_insert_of_mem he)
    have hdeg' : ∀ v : V, finsetDeg G' v ≤ D := fun v => by
      have hsub : G'.filter (fun e => v ∈ e) ⊆ (insert e₀ G').filter (fun e => v ∈ e) :=
        Finset.filter_subset_filter _ (Finset.subset_insert e₀ G')
      exact (Finset.card_le_card hsub).trans (hdeg v)
    obtain ⟨c', hcov'⟩ := ih hG' hdeg'
    have he₀_card : e₀.card = 2 := hG e₀ (Finset.mem_insert_self e₀ G')
    obtain ⟨u, v₀, huv₀_ne, rfl⟩ := Finset.card_eq_two.mp he₀_card
    let c : PartialCol (insert ({u, v₀} : Finset V) G') D :=
      { col := c'.col
        symm := c'.symm
        supp := fun x y k hk => Finset.mem_insert_of_mem (c'.supp x y k hk)
        proper := c'.proper }
    have hnone : c.col u v₀ = none := by
      cases h : c'.col u v₀ with
      | none => rfl
      | some k => exact (he₀ (c'.supp u v₀ k h)).elim
    have hcov : CoversExcept c u v₀ := by
      intro e he hne x y hexy hxy
      have heG' : e ∈ G' := (Finset.mem_insert.mp he).resolve_left hne
      exact hcov' e heG' x y hexy hxy
    exact extend_edge hG hdeg c u v₀ (Finset.mem_insert_self _ _) hnone hcov

end VizingProof

/-- Theorem 4.5 (Vizing's theorem): every finite simple graph with maximum degree `≤ D`
admits a proper edge-colouring with `D + 1` colours. -/
theorem vizing : ErdosFaberLovasz.Specs.Ext11Framework.VizingStatement := by
  intro V _ _ G hG D hdeg
  classical
  obtain ⟨c, hcov⟩ := exists_complete_partialCol G D hG hdeg
  let edgeColor : {e : Finset V // e ∈ G} → Fin (D + 1) := fun e =>
    let h2 := Finset.card_eq_two.mp (hG e.1 e.2)
    let x := h2.choose
    let y := h2.choose_spec.choose
    have hne : x ≠ y := h2.choose_spec.choose_spec.1
    have heq : e.1 = {x, y} := h2.choose_spec.choose_spec.2
    (c.col x y).get (hcov e.1 e.2 x y heq hne)
  have hedge_val : ∀ (e : {e : Finset V // e ∈ G}) (x y : V),
      e.1 = {x, y} → x ≠ y → c.col x y = some (edgeColor e) := by
    intro e x y heq hxy
    simp only [edgeColor]
    set h2 := Finset.card_eq_two.mp (hG e.1 e.2)
    set a := h2.choose
    set b := h2.choose_spec.choose
    have hab_ne : a ≠ b := h2.choose_spec.choose_spec.1
    have heq_ab : e.1 = {a, b} := h2.choose_spec.choose_spec.2
    have hpair : ({x, y} : Finset V) = {a, b} := heq.symm.trans heq_ab
    have hcases : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      have hx : x ∈ ({a, b} : Finset V) := by rw [← hpair]; simp
      have hy : y ∈ ({a, b} : Finset V) := by rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hxy rfl).elim
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (Option.some_get _).symm
    · rw [c.symm]; exact (Option.some_get _).symm
  refine ⟨edgeColor, ?_⟩
  intro e f hef hinter hcol_eq
  have hnonempty : (e.1 ∩ f.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr hinter
  obtain ⟨w, hw⟩ := hnonempty
  obtain ⟨hwe, hwf⟩ := Finset.mem_inter.mp hw
  obtain ⟨a, ha_ne, he_eq⟩ : ∃ a, w ≠ a ∧ e.1 = {w, a} := by
    obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp (hG e.1 e.2)
    rw [heq] at hwe
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwe
    rcases hwe with rfl | rfl
    · exact ⟨y, hxy, heq⟩
    · exact ⟨x, hxy.symm, by rw [heq, Finset.pair_comm]⟩
  obtain ⟨b, hb_ne, hf_eq⟩ : ∃ b, w ≠ b ∧ f.1 = {w, b} := by
    obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp (hG f.1 f.2)
    rw [heq] at hwf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
    rcases hwf with rfl | rfl
    · exact ⟨y, hxy, heq⟩
    · exact ⟨x, hxy.symm, by rw [heq, Finset.pair_comm]⟩
  have hce : c.col w a = some (edgeColor e) := hedge_val e w a he_eq ha_ne
  have hcf : c.col w b = some (edgeColor e) := hcol_eq ▸ hedge_val f w b hf_eq hb_ne
  have hab : a = b := c.proper w a b (edgeColor e) hce hcf
  apply hef
  exact Subtype.ext (he_eq.trans (hab ▸ hf_eq.symm))

end ErdosFaberLovasz.Impl.Ext11.Sec9.Vizing.Main
