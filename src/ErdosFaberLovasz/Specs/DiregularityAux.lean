import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-!
# Standard Diregularity Lemma interface

This file isolates the standard Alon--Shapira diregularity lemma
(`StandardDiregularityStatement`) from the degree-form cleanup
(`Lemma33Statement` in `Thm39DirApproxAux`).
-/

namespace ErdosFaberLovasz.Specs.DiregularityAux

open ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-- Number of ordered off-diagonal pairs `(i, j)` (`i ≠ j`) of clusters in `P`
that fail to be `ε`-regular in `D`. -/
noncomputable def irregularPairCount {V : Type} [Fintype V] [DecidableEq V]
    (ε : ℝ) (D : Finset (V × V)) {L m : ℕ} (P : EqualPartition V L m) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p =>
    p.1 ≠ p.2 ∧ ¬ IsEpsRegular ε D (P.cl p.1) (P.cl p.2))).card

/-- **Standard Diregularity Lemma** (Alon--Shapira 2004, Lemma 3.1):
for every `ε ∈ (0, 1)` and `M' ≥ 1`, there exist `M ≥ M'` and `n0 ≥ 3` such that
every digraph `D` on `n ≥ n0` vertices admits an `EqualPartition V L m` with
`M' ≤ L ≤ M`, `|P.exc| ≤ ε n`, and at most `ε L²` ordered off-diagonal pairs
failing `IsEpsRegular ε D (P.cl i) (P.cl j)`. -/
def StandardDiregularityStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ M' : ℕ, 1 ≤ M' →
  ∃ M n0 : ℕ, 3 ≤ n0 ∧ M' ≤ M ∧
  ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V),
  ∃ (L : ℕ) (m : ℕ) (P : EqualPartition V L m),
    M' ≤ L ∧ L ≤ M ∧
    (P.exc.card : ℝ) ≤ ε * (n : ℝ) ∧
    (irregularPairCount ε D P : ℝ) ≤ ε * (L : ℝ) ^ 2

end ErdosFaberLovasz.Specs.DiregularityAux
