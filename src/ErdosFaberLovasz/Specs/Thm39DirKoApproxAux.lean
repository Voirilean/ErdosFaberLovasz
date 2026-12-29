import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-!
# Fixed auxiliary statements for the Osthus–Staden approximate decomposition theorem

This file provides corrected versions of `Lemma38Statement`, `Lemma310Statement`,
and `Proposition43Statement` from `ErdosFaberLovasz.Specs.Thm39DirApproxAux`,
fixing the refutable edge cases (missing vertex lower bound in Lemma 3.10,
two-sided degree pruning count in Lemma 3.8, and contradictory disjoint-support
clause in Proposition 4.3), and packages the corresponding `RegularityKitFixed`,
`FlowKitFixed`, and `KoApproxAssemblyStatement`.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoApproxAux

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-- **Lemma 3.8 of Osthus–Staden (fixed for two-sided superregularity)**: a
cyclic chain of `(ε, γ)`-regular pairs (with `10 * ε ≤ γ`) contains a cyclic
chain of `(12 * ε, γ)`-superregular pairs on subsets of equal size
`mp ≥ (1 - 4 * ε) * m`. -/
def Lemma38FixedStatement : Prop :=
  ∀ ε γ : ℝ, 0 < ε → 10 * ε ≤ γ → γ ≤ 1 →
  ∃ m0 : ℕ, 3 ≤ m0 ∧
  ∀ (k m : ℕ) (hk : 0 < k), m0 ≤ m →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ (D : Finset (V × V)) (Vc : Fin k → Finset V),
    (∀ i : Fin k, (Vc i).card = m) →
    (∀ i j : Fin k, i ≠ j → Disjoint (Vc i) (Vc j)) →
    (∀ i : Fin k, IsEpsDRegular ε γ D (Vc i) (Vc (cycSucc hk i))) →
    ∃ (mp : ℕ) (V' : Fin k → Finset V) (D' : Finset (V × V)),
      (1 - 4 * ε) * (m : ℝ) ≤ (mp : ℝ) ∧ (mp : ℝ) ≤ m ∧
      (∀ i, V' i ⊆ Vc i) ∧
      (∀ i, (V' i).card = mp) ∧
      D' ⊆ D ∧
      (∀ i : Fin k, IsSuperregular (12 * ε) γ D' (V' i) (V' (cycSucc hk i)))

/-- **Lemma 3.10 of Osthus–Staden (fixed with vertex lower bound)**: the
`r`-fold blow-up of a sufficiently large robust `(ν, τ)`-outexpander is a
robust `(ν³, 2τ)`-outexpander. -/
def Lemma310FixedStatement : Prop :=
  ∀ ν τ : ℝ, 0 < ν → 3 * ν ≤ τ → 6 * τ ≤ 1 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧
  ∀ r : ℕ, 3 ≤ r →
  ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ G : Finset (V × V), IsLooplessDigraph G →
    IsRobustOutExpander ν τ G →
    (∀ x : V, ∀ i : Fin r,
      dOut (blowUp G r) (x, i) = r * dOut G x ∧
      dIn (blowUp G r) (x, i) = r * dIn G x) ∧
    IsRobustOutExpander (ν ^ 3) (2 * τ) (blowUp G r)

/-- **Proposition 4.3 of Osthus–Staden (fixed)**: every `r`-regular
multidigraph decomposes into `r` 1-factors summing pointwise to `Q`. -/
def Proposition43FixedStatement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ (Q : MultiDigraph V) (r : ℕ),
    (∀ x : V, mdOut Q x = r ∧ mdIn Q x = r) →
    ∃ F : Fin r → MultiDigraph V,
      (∀ i, IsMultiOneFactor (F i) Q) ∧
      (∀ x y : V, Q x y = ∑ i : Fin r, F i x y)

/-- Fixed Section 3 regularity kit of Osthus–Staden. -/
def RegularityKitFixed : Prop :=
  Lemma33Statement ∧ Lemma35Statement ∧ Proposition36Statement ∧
    Lemma37Statement ∧ Lemma38FixedStatement ∧ Lemma39Statement ∧
    Lemma310FixedStatement

/-- Fixed Section 4.1–4.2 flow and 1-factorization kit of Osthus–Staden. -/
def FlowKitFixed : Prop :=
  Lemma41Statement ∧ Lemma42Statement ∧ Proposition43FixedStatement

/-- **Assembly of Theorem 1.1 of Osthus–Staden (fixed kits)**: the fixed
Section 3–4 kits imply `ApproxKOStatement`. -/
def KoApproxAssemblyStatement : Prop :=
  RegularityKitFixed → FlowKitFixed → MergeKit → ApproxKOStatement

end ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
