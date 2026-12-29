import Mathlib
import ErdosFaberLovasz.Specs.Thm39Aux
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Helpers

/-!
# The random orientation of a graph encoded by independent coins

A coin assignment `a : V × V → Bool` orients every edge `{u, v}` of `G`: the coin
`a (canon u v)` on the canonically ordered pair decides whether the arc runs from the
smaller-indexed endpoint to the larger one (`true`) or backwards (`false`).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L31.Coin

open scoped BigOperators
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Thm39Aux
open ErdosFaberLovasz.Specs.Thm39Orientation

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Index of a vertex, used to break the symmetry between the endpoints of an edge. -/
noncomputable def idx (v : V) : ℕ := (Fintype.equivFin V v).val

lemma idx_inj : Function.Injective (idx : V → ℕ) := by
  intro a b hab
  exact (Fintype.equivFin V).injective (Fin.ext hab)

lemma idx_ne {u v : V} (h : u ≠ v) : idx u ≠ idx v := fun h' => h (idx_inj h')

/-- The canonically ordered pair of endpoints of `{u, v}`. -/
noncomputable def canon (u v : V) : V × V := if idx u ≤ idx v then (u, v) else (v, u)

lemma canon_symm (u v : V) : canon u v = canon v u := by
  unfold canon
  rcases Nat.lt_or_ge (idx u) (idx v) with h | h
  · rw [if_pos (by omega), if_neg (by omega)]
  · rcases Nat.lt_or_ge (idx v) (idx u) with h2 | h2
    · rw [if_neg (by omega), if_pos (by omega)]
    · have huv : u = v := idx_inj (by omega)
      subst huv
      simp

/-- The coin value that makes the arc run from `u` towards `v`. -/
noncomputable def coinDir (u v : V) : Bool := decide (idx u ≤ idx v)

lemma coinDir_true {u v : V} : coinDir u v = true ↔ idx u ≤ idx v := by
  unfold coinDir; simp

lemma coinDir_false {u v : V} : coinDir u v = false ↔ ¬ idx u ≤ idx v := by
  unfold coinDir; simp

lemma coinDir_ne {u v : V} (h : u ≠ v) : coinDir u v = Bool.not (coinDir v u) := by
  have hne : idx u ≠ idx v := idx_ne h
  cases hb : coinDir u v
  · have h1 : ¬ idx u ≤ idx v := coinDir_false.1 hb
    have h2 : idx v ≤ idx u := by omega
    show false = Bool.not (coinDir v u)
    rw [coinDir_true.2 h2, Bool.not_true]
  · have h1 : idx u ≤ idx v := coinDir_true.1 hb
    have h2 : ¬ idx v ≤ idx u := by omega
    show true = Bool.not (coinDir v u)
    rw [coinDir_false.2 h2, Bool.not_false]

/-- The arc predicate for the coin assignment `a`: `p` is an arc of the orientation. -/
def isArc (G : Finset (Finset V)) (a : V × V → Bool) (p : V × V) : Prop :=
  p.1 ≠ p.2 ∧ {p.1, p.2} ∈ G ∧ a (canon p.1 p.2) = coinDir p.1 p.2

/-- The arc predicate is decidable (classically). -/
noncomputable instance decIsArc (G : Finset (Finset V)) (a : V × V → Bool) (p : V × V) :
    Decidable (isArc G a p) := Classical.propDecidable _

/-- The orientation of `G` encoded by the coins `a`. -/
noncomputable def orientCoin (G : Finset (Finset V)) (a : V × V → Bool) : Finset (V × V) :=
  Finset.univ.filter (isArc G a)

lemma mem_orientCoin {G : Finset (Finset V)} {a : V × V → Bool} {p : V × V} :
    p ∈ orientCoin G a ↔ isArc G a p := by
  simp only [orientCoin, Finset.mem_filter, Finset.mem_univ, true_and]

lemma isArc_total {G : Finset (Finset V)} {a : V × V → Bool} {u v : V} (huv : u ≠ v)
    (hG : {u, v} ∈ G) : isArc G a (u, v) ∨ isArc G a (v, u) := by
  have hne : idx u ≠ idx v := idx_ne huv
  rcases Nat.lt_or_ge (idx u) (idx v) with hlt | hge
  · have hc1 : coinDir u v = true := coinDir_true.2 hlt.le
    have hc2 : coinDir v u = false := coinDir_false.2 (by omega)
    rcases hb : a (canon u v) with _ | _
    · refine Or.inr ⟨huv.symm, by rw [Finset.pair_comm]; exact hG, ?_⟩
      rw [canon_symm v u, hb, hc2]
    · refine Or.inl ⟨huv, hG, ?_⟩
      rw [hb, hc1]
  · have hc1 : coinDir u v = false := coinDir_false.2 (by omega)
    have hc2 : coinDir v u = true := coinDir_true.2 (by omega)
    rcases hb : a (canon u v) with _ | _
    · refine Or.inl ⟨huv, hG, ?_⟩
      rw [hb, hc1]
    · refine Or.inr ⟨huv.symm, by rw [Finset.pair_comm]; exact hG, ?_⟩
      rw [canon_symm v u, hb, hc2]

lemma isArc_flip {G : Finset (Finset V)} {a : V × V → Bool} {u v : V} (huv : u ≠ v) :
    ¬ (isArc G a (u, v) ∧ isArc G a (v, u)) := by
  rintro ⟨⟨-, -, h1⟩, ⟨-, -, h2⟩⟩
  rw [canon_symm u v] at h1
  rw [h1] at h2
  rw [coinDir_ne huv] at h2
  cases hb : coinDir v u <;> rw [hb] at h2 <;> simp at h2

/-- The encoded orientation is an orientation of `G`. -/
lemma orientCoin_isOrientation (G : Finset (Finset V)) (a : V × V → Bool) :
    IsOrientation G (orientCoin G a) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    have h := mem_orientCoin.1 hp
    exact ⟨h.1, h.2.1⟩
  · intro u v hG huv
    have h1 : isArc G a (u, v) ∨ isArc G a (v, u) := isArc_total huv hG
    have h2 : ¬ (isArc G a (u, v) ∧ isArc G a (v, u)) := isArc_flip huv
    refine ⟨?_, ?_⟩
    · rcases h1 with h | h
      · exact Or.inl (mem_orientCoin.2 h)
      · exact Or.inr (mem_orientCoin.2 h)
    · intro hc
      exact h2 ⟨mem_orientCoin.1 hc.1, mem_orientCoin.1 hc.2⟩

/-- Out-degree of the encoded orientation as a sum of coin indicators. -/
lemma dOut_orientCoin (G : Finset (Finset V)) (a : V × V → Bool) (v : V) :
    dOut (orientCoin G a) v
      = ∑ w ∈ nbrs G v, (if a (canon v w) = coinDir v w then (1 : ℝ) else 0) := by
  classical
  have h1 : (orientCoin G a).filter (fun p : V × V => p.1 = v)
      = {v} ×ˢ (Finset.univ.filter
          (fun w => v ≠ w ∧ {v, w} ∈ G ∧ a (canon v w) = coinDir v w)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, mem_orientCoin,
      isArc, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h2, h3, h4⟩, h5⟩
      refine ⟨h5, ?_, ?_, ?_⟩
      · rw [← h5]; exact h2
      · rw [← h5]; exact h3
      · rw [← h5]; exact h4
    · rintro ⟨h2, h3, h4, h5⟩
      refine ⟨⟨?_, ?_, ?_⟩, h2⟩
      · rw [h2]; exact h3
      · rw [h2]; exact h4
      · rw [h2]; exact h5
  rw [dOut, h1, Finset.card_product, Finset.card_singleton, one_mul]
  have h2 : (Finset.univ.filter (fun w => v ≠ w ∧ {v, w} ∈ G ∧ a (canon v w) = coinDir v w))
      = (nbrs G v).filter (fun w => a (canon v w) = coinDir v w) := by
    ext w
    simp only [Finset.mem_filter, nbrs, ne_eq, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h3, h4, h5⟩
      exact ⟨⟨by exact fun h => h3 h.symm, h4⟩, h5⟩
    · rintro ⟨⟨h3, h4⟩, h5⟩
      exact ⟨by exact fun h => h3 h.symm, h4, h5⟩
  rw [h2, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases h : a (canon v w) = coinDir v w <;> simp [h]

/-- In-degree of the encoded orientation as a sum of coin indicators. -/
lemma dIn_orientCoin (G : Finset (Finset V)) (a : V × V → Bool) (v : V) :
    dIn (orientCoin G a) v
      = ∑ w ∈ nbrs G v, (if a (canon v w) = Bool.not (coinDir v w) then (1 : ℝ) else 0) := by
  classical
  have h1 : (orientCoin G a).filter (fun p : V × V => p.2 = v)
      = (Finset.univ.filter
          (fun w => w ≠ v ∧ {w, v} ∈ G ∧ a (canon w v) = coinDir w v)) ×ˢ {v} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, mem_orientCoin,
      isArc, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h2, h3, h4⟩, h5⟩
      refine ⟨⟨?_, ?_, ?_⟩, h5⟩
      · rw [← h5]; exact h2
      · rw [← h5]; exact h3
      · rw [← h5]; exact h4
    · rintro ⟨⟨h2, h3, h4⟩, h5⟩
      refine ⟨⟨?_, ?_, ?_⟩, h5⟩
      · rw [h5]; exact h2
      · rw [h5]; exact h3
      · rw [h5]; exact h4
  rw [dIn, h1, Finset.card_product, Finset.card_singleton, mul_one]
  have h2 : (Finset.univ.filter (fun w => w ≠ v ∧ {w, v} ∈ G ∧ a (canon w v) = coinDir w v))
      = (nbrs G v).filter (fun w => a (canon v w) = Bool.not (coinDir v w)) := by
    ext w
    simp only [Finset.mem_filter, nbrs, ne_eq, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h3, h4, h5⟩
      have hne : w ≠ v := h3
      refine ⟨⟨h3, by rw [Finset.pair_comm]; exact h4⟩, ?_⟩
      rw [canon_symm, h5, coinDir_ne hne]
    · rintro ⟨⟨h3, h4⟩, h5⟩
      have hne : w ≠ v := h3
      refine ⟨h3, by rw [Finset.pair_comm]; exact h4, ?_⟩
      rw [canon_symm, h5, coinDir_ne hne]
  rw [h2, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases h : a (canon v w) = Bool.not (coinDir v w) <;> simp [h]

/-- For a vertex `u` and a set `S`, the in-neighbourhood of `u` in the encoded
orientation, restricted to `S`, is counted by coin indicators. -/
lemma card_inNbrs_orientCoin (G : Finset (Finset V)) (a : V × V → Bool) (u : V)
    (S : Finset V) :
    ((inNbrs (orientCoin G a) u ∩ S).card : ℝ)
      = ∑ s ∈ S, (if (s, u) ∈ orientCoin G a then (1 : ℝ) else 0) := by
  classical
  have h1 : inNbrs (orientCoin G a) u ∩ S
      = S.filter (fun s => (s, u) ∈ orientCoin G a) := by
    unfold inNbrs
    ext s
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  rw [h1, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun s _ => by
    by_cases h : (s, u) ∈ orientCoin G a <;> simp [h])

lemma canon_pair (u v : V) : ({u, v} : Finset V) = {(canon u v).1, (canon u v).2} := by
  unfold canon
  by_cases h : idx u ≤ idx v
  · rw [if_pos h]
  · rw [if_neg h]; simp [Finset.pair_comm]

lemma canon_inj_on {u : V} {s s' : V} (hs : s ≠ u) (hs' : s' ≠ u)
    (h : canon s u = canon s' u) : s = s' := by
  have h1 : ({s, u} : Finset V) = {s', u} := by
    rw [canon_pair s u, canon_pair s' u, h]
  have h2 : s ∈ ({s, u} : Finset V) := by simp
  rw [h1] at h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h2
  rcases h2 with rfl | h3
  · rfl
  · exact absurd h3 hs

lemma canon_inj_right {x u u' : V} (hxu : x ≠ u) (hxu' : x ≠ u')
    (h : canon x u = canon x u') : u = u' := by
  have h1 : ({x, u} : Finset V) = {x, u'} := by
    rw [canon_pair x u, canon_pair x u', h]
  have h2 : u ∈ ({x, u} : Finset V) := by simp
  rw [h1] at h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h2
  rcases h2 with h3 | h3
  · exact absurd h3.symm hxu
  · exact h3

lemma decide_eq_coinDir (s u : V) : decide (u = (canon s u).2) = coinDir s u := by
  unfold canon coinDir
  by_cases h : idx s ≤ idx u
  · rw [if_pos h]
    show decide (u = u) = decide (idx s ≤ idx u)
    simp [h]
  · have hsu : s ≠ u := by
      intro h'; subst h'; exact h (le_refl _)
    rw [if_neg h]
    show decide (u = s) = decide (idx s ≤ idx u)
    simp [h, Ne.symm hsu]

/-- For a vertex `u`, the number of arcs entering `u` from a set `S` is at least the
number of coins on the canonical pairs from `S` that point into `u`. -/
lemma coinSum_le_card_inNbrs (G : Finset (Finset V)) (a : V × V → Bool) (u : V)
    (S U : Finset V) :
    ∑ i ∈ (nbrs G u ∩ (S \ U)).image (fun s => canon s u),
        (if a i = decide (u = i.2) then (1 : ℝ) else 0)
      ≤ ((inNbrs (orientCoin G a) u ∩ S).card : ℝ) := by
  classical
  have hinj : ∀ x ∈ nbrs G u ∩ (S \ U), ∀ y ∈ nbrs G u ∩ (S \ U),
      canon x u = canon y u → x = y := by
    intro x hx y hy h
    have hxu : x ≠ u := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2.1
    have hyu : y ≠ u := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2.1
    exact canon_inj_on hxu hyu h
  rw [Finset.sum_image hinj, card_inNbrs_orientCoin]
  calc ∑ x ∈ nbrs G u ∩ (S \ U),
          (if a (canon x u) = decide (u = (canon x u).2) then (1 : ℝ) else 0)
      ≤ ∑ x ∈ nbrs G u ∩ (S \ U),
          (if (x, u) ∈ orientCoin G a then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum (fun x hx => ?_)
        by_cases h : a (canon x u) = decide (u = (canon x u).2)
        · rw [if_pos h, if_pos]
          refine mem_orientCoin.2 ⟨?_, ?_, ?_⟩
          · exact (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2.1
          · show ({x, u} : Finset V) ∈ G
            rw [Finset.pair_comm]
            exact (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2.2
          · rw [h, decide_eq_coinDir]
        · rw [if_neg h]; positivity
    _ ≤ ∑ x ∈ S, (if (x, u) ∈ orientCoin G a then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).1) ?_
        intro x _ _; positivity

/-- The out-degrees and in-degrees of the encoded orientation add up to the degree. -/
lemma dOut_add_dIn (G : Finset (Finset V)) (hG : ∀ e ∈ G, e.card = 2) (a : V × V → Bool)
    (v : V) :
    (dOut (orientCoin G a) v : ℝ) + (dIn (orientCoin G a) v : ℝ) = (finsetDeg G v : ℝ) := by
  rw [dOut_orientCoin, dIn_orientCoin, ← Finset.sum_add_distrib]
  have hpt : ∀ w ∈ nbrs G v, (if a (canon v w) = coinDir v w then (1 : ℝ) else 0)
      + (if a (canon v w) = Bool.not (coinDir v w) then (1 : ℝ) else 0) = 1 := by
    intro w _
    cases hb : a (canon v w) <;> cases hc : coinDir v w <;> simp [hb, hc]
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Helpers.card_nbrs_eq_finsetDeg hG v]

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L31.Coin
