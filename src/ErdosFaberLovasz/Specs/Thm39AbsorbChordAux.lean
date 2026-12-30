import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
import ErdosFaberLovasz.Specs.Thm39AbsorbTauCoreStepsAux

/-!
# Auxiliary contracts for the Section 9 chord absorber step

This file isolates the universal-walk ingredient (Kühn--Osthus, Section 7.2 and
Lemma 9.1) from the chord absorber construction/absorption step (Lemma 9.3--9.7)
in the proof of `BlowupChordStepStatement`.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbChordAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbTauCoreStepsAux

/-- The cyclic predecessor on `Fin L`. -/
def cycPred {L : ℕ} (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL⟩

/-- A chord sequence from `a` to `b` in the reduced digraph `R` with respect to the
Hamilton cycle `i ↦ cycSucc hL i`: a sequence of clusters
`v 0 = a, v 1, …, v t = b` whose chord edges `(pred (v j), v (j+1))` all belong to
`R`. -/
structure IsChordSequence {L : ℕ} (hL : 0 < L) (R : Finset (Fin L × Fin L))
    (a b : Fin L) (t : ℕ) (v : Fin (t + 1) → Fin L) : Prop where
  start : v ⟨0, Nat.succ_pos t⟩ = a
  finish : v ⟨t, Nat.lt_succ_self t⟩ = b
  edges : ∀ j : Fin t,
    (cycPred hL (v ⟨j.1, Nat.lt_succ_of_lt j.2⟩),
      v ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) ∈ R

/-- Number of occurrences of `(a, b)` as a chord edge among the family of chord
sequences encoded by `len` and `seq`. -/
noncomputable def chordCount {L : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (a b : Fin L) : ℕ := by
  classical
  exact ∑ i : Fin L, (Finset.univ.filter (fun j : Fin (len i) =>
    cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = a ∧
    seq i ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = b)).card

/-- A universal walk for the cycle `cycSucc` in `R` with parameter `ℓ0` (Kühn--Osthus
conditions (U1)--(U3)): a regular multiplicity vector `mult` on the arcs of `R`
entering and leaving every cluster exactly `ℓ0` times, together with, for each cluster
`i`, a chord sequence from `i` to `i + 1` of at most `3 / ν'` chord edges, all of whose
chord occurrences are accounted for by `mult`, and all non-chord multiplicity lies on
the cycle edges. -/
structure IsUniversalWalk {L : ℕ} (hL : 0 < L) (R : Finset (Fin L × Fin L))
    (ν' : ℝ) (ℓ0 : ℕ) where
  len : Fin L → ℕ
  seq : ∀ i : Fin L, Fin (len i + 1) → Fin L
  chord : ∀ i : Fin L, IsChordSequence hL R i (cycSucc hL i) (len i) (seq i)
  len_bound : ∀ i : Fin L, (len i : ℝ) ≤ 3 / ν'
  mult : Fin L → Fin L → ℕ
  mult_support : ∀ a b : Fin L, mult a b ≠ 0 → (a, b) ∈ R
  mult_out : ∀ a : Fin L, ∑ b : Fin L, mult a b = ℓ0
  mult_in : ∀ b : Fin L, ∑ a : Fin L, mult a b = ℓ0
  mult_cyclic : ∀ a b : Fin L, mult a b ≠ 0 →
    b = cycSucc hL a ∨ mult a b ≤ chordCount hL len seq a b
  chord_le_mult : ∀ a b : Fin L, chordCount hL len seq a b ≤ mult a b
  hN : 0 < ℓ0 * L
  trace : Fin (ℓ0 * L) → Fin L
  trace_edge : ∀ k : Fin (ℓ0 * L),
    (trace k, trace ⟨(k.1 + 1) % (ℓ0 * L), Nat.mod_lt _ hN⟩) ∈ R
  trace_count : ∀ a b : Fin L,
    (Finset.univ.filter (fun k : Fin (ℓ0 * L) =>
      trace k = a ∧
        trace ⟨(k.1 + 1) % (ℓ0 * L), Nat.mod_lt _ hN⟩ = b)).card = mult a b

/-- **Lemma 7.2 of Kühn--Osthus**: short chord sequences in a robust outexpander
avoiding a small set of forbidden clusters. -/
def ChordSequenceStatement : Prop :=
  ∀ α ν τ : ℝ, 0 < α → α < 1 → 0 < ν → ν ≤ τ → τ ≤ α / 8 → τ ≤ 1 / 6 →
  ∃ Lc : ℕ, 7 ≤ Lc ∧
  ∀ L : ℕ, ∀ hL : 0 < L, Lc ≤ L →
  ∀ R : Finset (Fin L × Fin L),
    IsLooplessDigraph R →
    IsRobustOutExpander (ν / 2) (2 * τ) R →
    (∀ i : Fin L, (α / 2) * (L : ℝ) ≤ (dOut R i : ℝ) ∧
      (α / 2) * (L : ℝ) ≤ (dIn R i : ℝ)) →
    (∀ i : Fin L, (i, cycSucc hL i) ∈ R) →
    ∀ a b : Fin L, ∀ W : Finset (Fin L), (W.card : ℝ) ≤ (ν / 8) * (L : ℝ) →
      ∃ (t : ℕ) (v : Fin (t + 1) → Fin L),
        IsChordSequence hL R a b t v ∧ (t : ℝ) ≤ 6 / ν ∧
        (∀ j : Fin (t + 1), 1 ≤ j.1 → j.1 < t →
          v j ∉ W ∧ cycPred hL (v j) ∉ W)

/-- **Lemma 9.1 of Kühn--Osthus**: for every `ℓ0 ≥ 36 / (ν / 2)² = 144 / ν²` the
reduced digraph `R` of a superregular blow-up setup carries a universal walk for its
cluster cycle with parameter `ℓ0`. -/
def UniversalWalkStatement : Prop :=
  ∀ α ν τ : ℝ, 0 < α → α < 1 → 0 < ν → ν ≤ τ → τ ≤ α / 8 → τ ≤ 1 / 6 →
  ∃ Lw : ℕ, 7 ≤ Lw ∧
  ∀ L : ℕ, ∀ hL : 0 < L, Lw ≤ L →
  ∀ R : Finset (Fin L × Fin L),
    IsLooplessDigraph R →
    IsRobustOutExpander (ν / 2) (2 * τ) R →
    (∀ i : Fin L, (α / 2) * (L : ℝ) ≤ (dOut R i : ℝ) ∧
      (α / 2) * (L : ℝ) ≤ (dIn R i : ℝ)) →
    (∀ i : Fin L, (i, cycSucc hL i) ∈ R) →
    ∀ ℓ0 : ℕ, (144 / ν ^ 2 : ℝ) ≤ (ℓ0 : ℝ) →
      Nonempty (IsUniversalWalk hL R (ν / 2) ℓ0)

/-- **Lemma 9.1 of Kühn--Osthus**: the short chord sequences of Lemma 7.2 yield a
universal walk for the cluster cycle. -/
def UniversalWalkFromChordStatement : Prop :=
  ChordSequenceStatement → UniversalWalkStatement

/-- **Chord absorber construction and absorption from a universal walk**
(Kühn--Osthus, Section 9, Lemmas 9.2--9.7 recast on `IsSuperregularBlowupSetup`).
A universal walk with parameter `ℓ0 ≥ 144 / ν²` is chosen first, and the absorption
statement of `BlowupChordStepStatement` is required for every such universal walk. -/
def ChordCoreStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ τ : ℝ, 0 < τ → τ ≤ α / 8 → τ ≤ 1 / 6 →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ δ0 : ℝ, 0 < δ0 → δ0 < 1 →
  ∀ d : ℝ, 0 < d → d < 1 →
  ∃ L0 : ℕ, ∃ hL0_7 : 7 ≤ L0,
  ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 < 1 ∧ ε0 ≤ δ0 / 4 ∧
  ∀ L1 : ℕ, L0 ≤ L1 →
  ∃ γ : ℝ, 0 < γ ∧ γ ≤ δ0 / 2 ∧
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
    IsDigraphRegular D r →
  ∀ ε : ℝ, 0 < ε → ε ≤ ε0 →
  ∀ V0 : Finset V, ∀ L m : ℕ, ∀ Vc : Fin L → Finset V, ∀ R : Finset (Fin L × Fin L),
  ∀ hL0 : L0 ≤ L, L ≤ L1 →
    IsSuperregularBlowupSetup α ν τ ε d L m (by omega) D V0 Vc R →
    (4 : ℝ) * (L : ℝ) ≤ (m : ℝ) →
    (δ0 / 2) * (n : ℝ) < (r : ℝ) →
  ∃ ℓ0 : ℕ, (144 / ν ^ 2 : ℝ) ≤ (ℓ0 : ℝ) ∧
  ∀ U : IsUniversalWalk (by omega : 0 < L) R (ν / 2) ℓ0,
  ∃ A : Finset (V × V), ∃ ra : ℕ,
    A ⊆ D ∧ IsDigraphRegular A ra ∧ (ra : ℝ) ≤ (δ0 / 4) * (n : ℝ) ∧
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ γ * (n : ℝ) →
    ∀ H : Finset (V × V),
      H ⊆ D → Disjoint H A → IsDigraphRegular H k →
      (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) →
      ∃ d1 : ℕ, ∃ H1 : Finset (V × V),
        1 ≤ d1 ∧ (d1 : ℝ) ≤ (ra : ℝ) ∧
        H1 ⊆ A ∧ IsCyclicResidual (by omega : 0 < L) V0 Vc H1 d1 ∧
        HasDirHamiltonDecomposition ((A \ H1) ∪ H) (ra - d1 + k)

end ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
