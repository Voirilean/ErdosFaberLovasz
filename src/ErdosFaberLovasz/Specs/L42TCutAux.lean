import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoTrueAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-!
# Cut condition for Lemma 4.2 (true form)

This file isolates the max-flow/min-cut feasibility condition used in the proof
of `Lemma42TrueStatement` (Lemma 4.2 of Osthus-Staden, arXiv:1206.2810, in the
form of Lemma 16 of Kühn-Osthus-Treglown, arXiv:0908.3411).

For a superregular pair `(A, B)` and prescribed degrees `κ - mplus a`,
`κ - mminus b`, we extend the prescribed degree sequences by `0` outside `A`
and `B`. The predicate `Lemma42CutStatement` asserts, with an explicit choice
of threshold `n0`, that the network cut condition
`sum_{S} deg+ + sum_{T} deg- ≤ sum_{A} deg+ + e(S, T)`
holds for all `S ⊆ A`, `T ⊆ B`, together with the non-truncation bounds
`mplus a ≤ κ` and `mminus b ≤ κ`.  This is exactly the hypothesis needed to
apply the bipartite degree-constrained subgraph theorem (max-flow/min-cut).
-/

namespace ErdosFaberLovasz.Specs.L42TCutAux

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-- Prescribed out-degrees extended by `0` outside `A`. -/
def degPlusExt {V : Type} [DecidableEq V] (A : Finset V) (mplus : A → ℕ) (κ : ℕ) : V → ℕ :=
  fun x => if h : x ∈ A then κ - mplus ⟨x, h⟩ else 0

/-- Prescribed in-degrees extended by `0` outside `B`. -/
def degMinusExt {V : Type} [DecidableEq V] (B : Finset V) (mminus : B → ℕ) (κ : ℕ) : V → ℕ :=
  fun y => if h : y ∈ B then κ - mminus ⟨y, h⟩ else 0

/-- The cut condition (with the non-truncation bounds on the prescribed
degrees) for the network associated to Lemma 4.2 (true form). -/
def Lemma42CutStatement : Prop :=
  ∀ ε β α' α : ℝ,
    0 < ε → ε < 1 → 0 < β → β < 1 → 0 < α' → α' < 1 → 0 < α → α < 1 →
    100 * ε ≤ β → 100 * β ≤ α' → 100 * α' ≤ α → 2 * α' ≤ 1 - α →
    100 * ε ≤ α * β →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ (A B : Finset V) (D : Finset (V × V)),
    A.card = n → B.card = n → Disjoint A B →
    (∀ a ∈ D, a.1 ∈ A ∧ a.2 ∈ B) →
    IsSuperregular ε (β + ε) D A B →
  ∀ (κ : ℕ), |(κ : ℝ) - (1 - α) * β * (n : ℝ)| ≤ 1 →
  ∀ (mplus : A → ℕ) (mminus : B → ℕ),
    (∀ a : A, (mplus a : ℝ) ≤ α' * β * (n : ℝ)) →
    (∀ b : B, (mminus b : ℝ) ≤ α' * β * (n : ℝ)) →
    (∑ a : A, mplus a = ∑ b : B, mminus b) →
    (∀ a : A, mplus a ≤ κ) ∧ (∀ b : B, mminus b ≤ κ) ∧
    (∀ S : Finset V, S ⊆ A → ∀ T : Finset V, T ⊆ B →
      (∑ x ∈ S, degPlusExt A mplus κ x) + (∑ y ∈ T, degMinusExt B mminus κ y)
        ≤ (∑ x : V, degPlusExt A mplus κ x) + pairArcCard D S T)

end ErdosFaberLovasz.Specs.L42TCutAux
