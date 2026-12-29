import Mathlib
import ErdosFaberLovasz.Specs.Thm61Fixed

/-!
# Auxiliary statements for Lemma 5.1 (Section 5 of Kang--Kelly--Kühn--Methuku--Osthus)

This file declares the intermediate statements used in the proof of `Lemma51Fixed`:
Observation 5.2, Proposition 5.3, Proposition 5.4, Proposition 5.5, and the main
Section 5 assembly.
-/

namespace ErdosFaberLovasz.Specs.Lem51Aux

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Thm61Fixed

/-- A proper edge-colouring of `H` with `n` colours where each colour is used at most twice. -/
def HasAtMostTwoColouring {V : Type} [DecidableEq V] (n : ℕ) (H : Finset (Finset V)) : Prop :=
  ∃ φ : {e // e ∈ H} → Fin n, IsProperColouring H φ ∧ ∀ c : Fin n, classCard H φ c ≤ 2

/-- A pair `{e, f}` of distinct intersecting edges in `H` is useful if
`|N_H(e) ∩ N_H(f)| ≤ n - 2` (written without `ℕ`-subtraction as `... + 2 ≤ n`). -/
def IsUsefulPair {V : Type} [DecidableEq V] (n : ℕ) (H : Finset (Finset V))
    (e f : Finset V) : Prop :=
  e ≠ f ∧ e ∩ f ≠ ∅ ∧ ((edgeNB H e) ∩ (edgeNB H f)).card + 2 ≤ n

/-- A matching of size `k` in the complement of the line graph `L(H)`: `k` pairwise disjoint
pairs of disjoint distinct edges of `H`. -/
def IsCoLineMatching {V : Type} [DecidableEq V] (H : Finset (Finset V)) {k : ℕ}
    (M : Fin k → Finset V × Finset V) : Prop :=
  (∀ i, (M i).1 ∈ H ∧ (M i).2 ∈ H ∧ (M i).1 ≠ (M i).2 ∧ (M i).1 ∩ (M i).2 = ∅) ∧
  (∀ i j, i ≠ j →
    (M i).1 ≠ (M j).1 ∧ (M i).1 ≠ (M j).2 ∧ (M i).2 ≠ (M j).1 ∧ (M i).2 ≠ (M j).2)

/-- Observation 5.2 of Kang--Kelly--Kühn--Methuku--Osthus (Section 5, p. 10). -/
def Obs52Statement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (n : ℕ), Fintype.card V = n →
  ∀ H : Finset (Finset V),
  ∀ (k : ℕ) (M : Fin k → Finset V × Finset V),
    H.card - n ≤ k → IsCoLineMatching H M → HasAtMostTwoColouring n H

/-- Proposition 5.3 of Kang--Kelly--Kühn--Methuku--Osthus (Section 5, p. 10). -/
def Prop53Statement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (n : ℕ), Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinearHypergraph H →
  (∃ e : Fin (2 * (H.card - n)) → Finset V,
     Function.Injective e ∧
     (∀ i, e i ∈ H) ∧
     (∀ i j, i ≠ j → e i ∩ e j ≠ ∅) ∧
     (∀ i : Fin (H.card - n),
       IsUsefulPair n H (e ⟨2 * i.1, by omega⟩) (e ⟨2 * i.1 + 1, by omega⟩))) →
  HasAtMostTwoColouring n H

/-- Proposition 5.4 of Kang--Kelly--Kühn--Methuku--Osthus (Section 5, p. 10). -/
def Prop54Statement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (n : ℕ), Fintype.card V = n →
  ∀ H A : Finset (Finset V), IsLinearHypergraph H → A ⊆ H →
  4 * (H.card - n) ≤ A.card →
  (∀ e ∈ A, ∀ f ∈ A, e ≠ f → e ∩ f ≠ ∅ → IsUsefulPair n H e f) →
  HasAtMostTwoColouring n H

/-- Proposition 5.5 of Kang--Kelly--Kühn--Methuku--Osthus (Section 5, p. 11). -/
def Prop55Statement : Prop :=
  ∃ δ0 : ℝ, 0 < δ0 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
    ∃ n0 : ℕ, 1 ≤ n0 ∧
    ∀ n k : ℕ, n0 ≤ n → k ^ 2 - k + 2 ≤ n → n ≤ k ^ 2 + k + 1 →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ H : Finset (Finset V), IsLinearHypergraph H →
    (∀ e ∈ H, (1 - δ) * Real.sqrt (n : ℝ) ≤ (e.card : ℝ)) →
    ∀ e ∈ H, ∀ f ∈ H, e ≠ f → e.card ≤ k → f.card ≤ k →
    ∀ w : V, w ∈ e → w ∈ f →
    (e.card ≤ k - 1 ∨ f.card ≤ k - 1 ∨
      (((H.filter (fun e' => w ∈ e' ∧ e'.card ≤ k - 1)).card : ℝ) ≤ 1 / (3 * δ))) →
    IsUsefulPair n H e f

/-- Main assembly of Lemma 5.1 from Observation 5.2 and Propositions 5.3--5.5. -/
def Lem51AssemblyStatement : Prop :=
  Obs52Statement → Prop53Statement → Prop54Statement → Prop55Statement → Lemma51Fixed

end ErdosFaberLovasz.Specs.Lem51Aux
