import Mathlib
import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Thm61Tools

/-!
# Corrected auxiliary statements for Theorem 6.1

The file `ErdosFaberLovasz.Specs.Thm61Tools` records two statements which are *false* as
stated there, so that no proof of them can exist:

* `Lemma51Statement` quantifies over every `0 < δ < 1`, whereas Lemma 5.1 of
  Kang--Kelly--Kühn--Methuku--Osthus is stated for `0 < 1/n0 ≪ δ ≪ 1`, that is, for all
  *sufficiently small* `δ`.  Indeed for `δ = 3/4` and a prime `p`, splitting each of the
  `p²` affine lines of `(ZMod p)²` into three segments of length `⌊p/3⌋` yields a linear
  hypergraph on `n = p²` vertices with `3n` edges, each of size at least
  `(1 - δ)√n = p/4`, and such a hypergraph has no proper edge-colouring with `n` colours in
  which every colour is assigned to at most two edges (such a colouring assigns at most
  `2n` edges).
* `Prop68Statement` quantifies over every finite vertex type `V`, the empty one included,
  whereas the proof of Proposition 6.8 of the paper divides by `n = |V|`; for `V = Empty`
  part (i) fails, since `t = 1` and `M 0 = ∅` satisfy all hypotheses vacuously while the
  conclusion asserts `(1 : ℝ) ≤ 0`.

The present file records the corrected statements `Lemma51Fixed` and `Prop68Fixed`, obtained
by adding exactly the hypotheses which the paper imposes, together with the statements
`Prop69Fixed`, `Prop610Fixed` and `Asm61Fixed` which result from the corresponding
statements of `Thm61Tools` by substituting the corrected statements for the false ones.
-/

namespace ErdosFaberLovasz.Specs.Thm61Fixed

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Thm61Tools
open scoped BigOperators

/-- Lemma 5.1 of Kang--Kelly--Kühn--Methuku--Osthus (Section 5, pp. 10--13), with the
hypothesis `δ ≪ 1` of the paper made explicit: there is `δ0 > 0` such that for every
`0 < δ ≤ δ0` there is `n0` such that every `n`-vertex linear hypergraph with `n ≥ n0`, all
of whose edges have size at least `(1 - δ)√n`, has a proper edge-colouring with `n` colours
in which every colour is assigned to at most two edges. -/
def Lemma51Fixed : Prop :=
  ∃ δ0 : ℝ, 0 < δ0 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
    ∃ n0 : ℕ, 1 ≤ n0 ∧
    ∀ n : ℕ, n0 ≤ n →
    ∀ {V : Type} [Fintype V] [DecidableEq V],
      Fintype.card V = n →
      ∀ H : Finset (Finset V), IsLinearHypergraph H →
      (∀ e ∈ H, (1 - δ) * Real.sqrt (n : ℝ) ≤ (e.card : ℝ)) →
      ∃ φ : {e // e ∈ H} → Fin n,
        IsProperColouring H φ ∧ ∀ c : Fin n, classCard H φ c ≤ 2

/-- Proposition 6.8 of the paper (Section 6.3, p. 17), with the hypothesis `n ≥ 1` that the
proof of the paper implicitly assumes (its volume computation divides by `n`):
for `α > 0` and an `n`-vertex linear hypergraph `H` with `|e| ≥ r + 1` for all `e ∈ H`
(`r ≥ 1`),
(i) every family of `t` pairwise edge-disjoint matchings of `H` each covering at least `αn`
     vertices satisfies `t ≤ n/(αr)`, and
(ii) `H` has an `α`-bounded proper edge-colouring using at most `χ'(H) + 2n/(α²r)` colours. -/
def Prop68Fixed : Prop :=
  ∀ α : ℝ, 0 < α →
  ∀ {V : Type} [Fintype V] [DecidableEq V], 0 < Fintype.card V →
  ∀ H : Finset (Finset V), IsLinearHypergraph H →
  ∀ r : ℕ, 1 ≤ r →
  (∀ e ∈ H, r + 1 ≤ e.card) →
  ((∀ (t : ℕ) (M : Fin t → Finset (Finset V)),
      (∀ i, M i ⊆ H) →
      (∀ i, IsMatching (M i)) →
      (∀ i j : Fin t, i ≠ j → Disjoint (M i) (M j)) →
      (∀ i, α * (Fintype.card V : ℝ) ≤ (((M i).biUnion id).card : ℝ)) →
      (t : ℝ) ≤ (Fintype.card V : ℝ) / (α * (r : ℝ))) ∧
   (∃ m' : ℕ,
      (m' : ℝ) ≤ (chromaticIndex H : ℝ) +
        2 * (Fintype.card V : ℝ) / (α ^ 2 * (r : ℝ)) ∧
      ∃ φ' : {e // e ∈ H} → Fin m', IsProperColouring H φ' ∧
        IsAlphaBounded α (Fintype.card V) H φ'))

/-- Proposition 6.9 of the paper (greedy list colouring along a linear ordering), phrased
as in `Thm61Tools.Prop69Statement` but derived from the corrected Proposition 6.8. -/
def Prop69Fixed : Prop := Prop68Fixed → Prop69Statement

/-- Proposition 6.10 of the paper (colouring the medium edges), phrased as in
`Thm61Tools.Prop610Statement` but derived from Theorem 4.6 of Kahn and the corrected
Proposition 6.8. -/
def Prop610Fixed : Prop := KahnThm46 → Prop68Fixed → Prop610Statement

/-- The proof of Theorem 6.1 from Lemma 5.1, the Reordering Lemma 6.2, Corollary 6.5 and
Propositions 6.8, 6.9 and 6.10, with the corrected statements of Lemma 5.1 and
Proposition 6.8. -/
def Asm61Fixed : Prop :=
  Lemma51Fixed → Lemma62Statement → Cor65Statement → Prop68Fixed → Prop69Statement →
    Prop610Statement → Chain P61

end ErdosFaberLovasz.Specs.Thm61Fixed
