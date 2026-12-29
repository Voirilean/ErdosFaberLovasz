import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Auxiliary specifications for Section 8 (Lemma 8.1 and Lemma 8.2)

Breaks `EXT11_S8_L82` into three flat parallel proof cards:
* `EXT11_S8_L82_PART`: random `K`-part degree-preserving partition of `H'`
* `EXT11_S8_L82_NIB`: Lemma 8.1 (Nibble Lemma)
* `EXT11_S8_L82_RED`: inductive assembly of Lemma 8.2 from `Sec7Bundle`, `PART`, and `NIB`
-/

namespace ErdosFaberLovasz.Specs.Sec8Aux

open scoped BigOperators
open ErdosFaberLovasz.Specs.Ext11Framework

/-- Random `K`-part edge partitioning of a nearly `D`-regular multi-hypergraph `H'`
(Kang et al. 2023, proof of Lemma 8.2, pp. 29–30). -/
def HypergraphPartitionStatement : Prop :=
  ∀ β : ℝ, 0 < β →
  ∀ K : ℕ, 1 ≤ K →
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : ℕ, (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (D : ℝ) → (D : ℝ) ≤ (n : ℝ) →
  ∀ H' : Multiset (Finset V),
    (∀ w : V, |(multiDeg H' w : ℝ) - (D : ℝ)| ≤ β * (D : ℝ)) →
    ∃ Hpart : Fin K → Multiset (Finset V),
      (∑ j : Fin K, Hpart j) = H' ∧
      ∀ j : Fin K, ∀ w : V,
        |(multiDeg (Hpart j) w : ℝ) - (D : ℝ) / (K : ℝ)| ≤ 2 * β * ((D : ℝ) / (K : ℝ))

/-- Lemma 8.1 (Nibble Lemma) from Kang et al. (2023), pp. 27–29, formulated with
vertex-star leftover degree bounds as used in Lemma 8.2. -/
def NibbleLemmaStatement : Prop :=
  ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ c0 →
  ∀ κ : ℝ, 0 < κ → κ ≤ c0 →
  ∃ β0 : ℝ, 0 < β0 ∧ β0 ≤ 1 ∧
  ∀ β : ℝ, 0 < β → β ≤ β0 →
  ∀ r : ℕ, 1 ≤ r →
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : ℕ, (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (D : ℝ) → (D : ℝ) ≤ (n : ℝ) →
  ∀ H : Multiset (Finset V), IsLinearMultiHypergraph H →
  ∀ H' : Multiset (Finset V),
    (∀ e ∈ H', e.card ≤ r) →
    (∀ w : V, |(multiDeg H' w : ℝ) - (D : ℝ)| ≤ β * (D : ℝ)) →
  ∀ FV : Finset (Finset V),
    (FV.card : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) →
  ∀ M : Fin D → Finset (Finset V),
    (∀ i, IsMatching (M i)) →
    (∑ i : Fin D, (M i).val) + H' ≤ H →
    (∀ i, ((vertsOf (M i)).card : ℝ) ≤ β * (D : ℝ)) →
    (∀ e ∈ H', ((Finset.univ.filter (fun i => (e ∩ vertsOf (M i)).Nonempty)).card : ℝ) ≤ β * (D : ℝ)) →
    ∃ N : Fin D → Finset (Finset V),
      IsEdgeDisjointMatchings H N ∧
      (∀ i, M i ⊆ N i) ∧
      (∑ i : Fin D, (N i \ M i).val) ≤ H' ∧
      (∀ i, IsPseudorandomMatching γ κ FV (N i)) ∧
      (∀ w : V,
        (multiDeg (H' - ∑ i : Fin D, (N i \ M i).val) w : ℝ) ≤
          γ * (multiDeg H' w : ℝ) + κ * max (multiDeg H' w : ℝ) (D : ℝ))

/-- Inductive assembly of Lemma 8.2 from Section 7, hypergraph partitioning, and Lemma 8.1. -/
def Lemma82ReductionStatement : Prop :=
  Sec7Bundle → HypergraphPartitionStatement → NibbleLemmaStatement → Lemma82Statement

end ErdosFaberLovasz.Specs.Sec8Aux
