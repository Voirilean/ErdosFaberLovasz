import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
import ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
import ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux

/-!
# Section 9 flat split contracts for `BlowupHardChordStatement`

This file decomposes `ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux.BlowupHardChordStatement`
(Kühn–Osthus, arXiv:1202.6219, §9 Lemmas 9.1–9.7 and §11) into three independent flat
sub-cards without circularity or fragile monolithic certificate quantification:

1. `ChordBalanceStatement` (`EFL_HC_S9_BAL`): König–Hall 1-factorization of any loopless
   `k`-regular subdigraph `H` (`1 ≤ k`, no arcs inside `V0`) plus cluster-level
   chord-sequence balancing via any universal walk `IsUniversalWalk`.
2. `V0BiregularExceptionalStatement` (`EFL_HC_S9_EXC`): in the hard regime `(δ0 / 2) n < r`
   with `|V0| ≤ ε n`, for any `1 ≤ rE ≤ (δ0 / 4) m`, constructs `rE` pairwise arc-disjoint
   complete exceptional sequences `FullException V0 (E j)` inside `D` whose union has
   exact degree `rE` on `V0` and bounded semidegree `≤ rE / 16 + 1` on every `v ∉ V0`.
3. `HardChordFromBalExcStatement` (`EFL_HC_S9_ABSORB`): constructs the `V0`-biregular
   hard-regime chord absorber `CA ⊆ D` and performs Section 9 absorption using the two
   kits above together with the mainline universal-walk and fine-setup infrastructure.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux

/-- Number of arcs of `M` leaving cluster `Vc c`. -/
def clusterOut {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}
    (Vc : Fin L → Finset V) (M : Finset (V × V)) (c : Fin L) : ℕ :=
  (M.filter (fun a => a.1 ∈ Vc c)).card

/-- Number of arcs of `M` entering cluster `Vc c`. -/
def clusterIn {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}
    (Vc : Fin L → Finset V) (M : Finset (V × V)) (c : Fin L) : ℕ :=
  (M.filter (fun a => a.2 ∈ Vc c)).card

/-- Number of chord edges in the `i`-th chord sequence of a universal walk whose tail
lies in cluster `c`. -/
noncomputable def chordSeqOut {L : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (i c : Fin L) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : Fin (len i) =>
    cycPred hL (seq i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = c)).card

/-- Number of chord edges in the `i`-th chord sequence of a universal walk whose head
lies in cluster `c`. -/
noncomputable def chordSeqIn {L : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (i c : Fin L) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : Fin (len i) =>
    seq i ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = c)).card

/-- **Combinatorial kit 1 (`EFL_HC_S9_BAL`)**:
(1) König–Hall 1-factorization of any loopless `k`-regular subdigraph `H` (`1 ≤ k`,
no arcs inside `V0`) into `k` pairwise arc-disjoint 1-regular subdigraphs;
(2) cluster-level chord-sequence balancing along any universal walk `U`. -/
def ChordBalanceStatement : Prop :=
  (∀ {V : Type} [Fintype V] [DecidableEq V],
    ∀ (V0 : Finset V) (H : Finset (V × V)) (k : ℕ),
      1 ≤ k →
      IsLooplessDigraph H →
      IsDigraphRegular H k →
      (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) →
      ∃ F : Fin k → Finset (V × V),
        (∀ i j : Fin k, i ≠ j → Disjoint (F i) (F j)) ∧
        Finset.univ.biUnion F = H ∧
        (∀ i : Fin k, IsDigraphRegular (F i) 1 ∧
          (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ F i))) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V],
    ∀ (L : ℕ) (hL : 0 < L) (V0 : Finset V) (Vc : Fin L → Finset V)
      (R : Finset (Fin L × Fin L)) (ν' : ℝ) (ℓ0 : ℕ)
      (U : IsUniversalWalk hL R ν' ℓ0)
      (M : Finset (V × V)),
      (∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j)) →
      (∀ i : Fin L, Disjoint V0 (Vc i)) →
      (∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i) →
      IsDigraphRegular M 1 →
      (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ M) →
      ∃ w : Fin L → ℕ,
        (∀ i : Fin L, (w i : ℤ) ≤ 2 * ∑ c : Fin L,
          |(clusterOut Vc M c : ℤ) - (clusterIn Vc M (cycSucc hL c) : ℤ)|) ∧
        (∀ c : Fin L,
          (clusterOut Vc M c : ℤ) +
            ∑ i : Fin L, (w i : ℤ) * (chordSeqOut hL U.len U.seq i c : ℤ) =
          (clusterIn Vc M (cycSucc hL c) : ℤ) +
            ∑ i : Fin L, (w i : ℤ) * (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ)))

/-- **Combinatorial kit 2 (`EFL_HC_S9_EXC`)**: in the hard regime `(δ0 / 2) n < r`
with `|V0| ≤ ε n`, for any `1 ≤ rE ≤ (δ0 / 4) m`, there exist `rE` pairwise arc-disjoint
complete exceptional sequences `FullException V0 (E j)` inside `D` whose union has
degree `rE` on `V0` and bounded semidegree `≤ rE / 16 + 1` on every `v ∉ V0`. -/
def V0BiregularExceptionalStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ τ : ℝ, 0 < τ → τ ≤ α / 8 → τ ≤ 1 / 6 →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ δ0 : ℝ, 0 < δ0 → δ0 < 1 →
  ∀ d : ℝ, 0 < d → d < 1 →
  ∃ L0 : ℕ, ∃ hL0_7 : 7 ≤ L0,
  ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 < 1 ∧ ε0 ≤ δ0 / 4 ∧
  ∀ L1 : ℕ, L0 ≤ L1 →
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
  ∀ rE : ℕ, 1 ≤ rE → (rE : ℝ) ≤ (δ0 / 4) * (m : ℝ) →
  ∃ E : Fin rE → Finset (V × V),
    (∀ j : Fin rE, E j ⊆ D) ∧
    (∀ j : Fin rE, FullException V0 (E j)) ∧
    (∀ j1 j2 : Fin rE, j1 ≠ j2 → Disjoint (E j1) (E j2)) ∧
    (∀ v : V, v ∈ V0 →
      dOut (Finset.univ.biUnion E) v = rE ∧
      dIn (Finset.univ.biUnion E) v = rE) ∧
    (∀ v : V, v ∉ V0 →
      dOut (Finset.univ.biUnion E) v ≤ rE / 16 + 1 ∧
      dIn (Finset.univ.biUnion E) v ≤ rE / 16 + 1)

/-- **Section 9 construction and absorption (`EFL_HC_S9_ABSORB`)**: derives
`BlowupHardChordStatement` from `ChordBalanceStatement` and
`V0BiregularExceptionalStatement`. -/
def HardChordFromBalExcStatement : Prop :=
  ChordBalanceStatement → V0BiregularExceptionalStatement → BlowupHardChordStatement

end ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
