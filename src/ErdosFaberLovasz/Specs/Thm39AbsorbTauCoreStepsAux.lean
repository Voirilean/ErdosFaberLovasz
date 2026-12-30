import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreAux

/-!
# Step contracts for the robust decomposition / absorption core (Kühn–Osthus §§9–10)

We factor `ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreAux.BlowupAbsorberCoreStatement`
into the two structural steps of Kühn–Osthus (arXiv:1202.6219):

* `BlowupChordStepStatement` (Section 9, chord absorber / Lemma 9.4 + Lemma 9.7):
  from the superregular cyclic blow-up setup one constructs a fixed regular
  `ra`-regular chord absorber `A ⊆ D` (`ra ≤ (δ0 / 4) n`) such that, for every
  small-degree regular `H ⊆ D` disjoint from `A` with no arcs inside `V0`, one can
  remove from `A` a regular *cyclic residual* `H₁ ⊆ A` (a regular blow-up of the
  cluster cycle outside `V0`) so that `(A \ H₁) ∪ H` is Hamilton-decomposable.
* `BlowupCycleStepStatement` (Section 10, parity extended cycle absorber /
  Lemma 10.4 + Lemma 10.5): given any prior regular subdigraph `Q ⊆ D` of degree
  at most `(δ0 / 4) n`, one constructs a fixed regular cycle absorber `A ⊆ D`
  (`ra ≤ (δ0 / 4) n`) disjoint from `Q`, such that `A ∪ H₁` is Hamilton-decomposable
  for every small-degree cyclic residual `H₁ ⊆ D` disjoint from `A`.
* The parent statement is recovered by taking `A_chord ∪ A_cycle` in the hard
  regime `(δ0 / 2) n < r` (and `A := D` in the trivial regime `r ≤ (δ0 / 2) n`).
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbTauCoreStepsAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreAux

/-- A `d`-regular digraph whose arcs are either incident with the exceptional set
`V0` or run along the cluster cycle `Vc i → Vc (i + 1)`.  This is the regular
`V0`-extended form of the "regular blow-up of the cluster cycle" left over after the
chord-absorbing step (Section 9 of Kühn–Osthus). -/
def IsCyclicResidual {V : Type} [Fintype V] [DecidableEq V]
    {L : ℕ} (hL : 0 < L) (V0 : Finset V) (Vc : Fin L → Finset V)
    (H1 : Finset (V × V)) (d1 : ℕ) : Prop :=
  IsDigraphRegular H1 d1 ∧
  ∀ u v : V, (u, v) ∈ H1 →
    u ∈ V0 ∨ v ∈ V0 ∨ ∃ i : Fin L, u ∈ Vc i ∧ v ∈ Vc (cycSucc hL i)

/-- **Chord absorber step (Kühn–Osthus, Section 9, Lemma 9.4 / Lemma 9.7)**

In the hard regime `(δ0 / 2) n < r` there is a fixed regular absorber `A ⊆ D` of
degree `ra ≤ (δ0 / 4) n` such that for every `k`-regular `H ⊆ D` (`1 ≤ k ≤ γ n`)
disjoint from `A` with no arcs inside `V0`, one can decompose `(A \ H₁) ∪ H` into
`ra - d1 + k` directed Hamilton cycles where `H₁ ⊆ A` is a `d1`-regular cyclic
residual with `1 ≤ d1 ≤ ra`. -/
def BlowupChordStepStatement : Prop :=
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

/-- **Cycle absorber step (Kühn–Osthus, Section 10, Lemma 10.4 / Lemma 10.5)**

Given a prior regular subdigraph `Q ⊆ D` of degree `q ≤ (δ0 / 4) n`, there is a
fixed regular cycle absorber `A ⊆ D` of degree `ra ≤ (δ0 / 4) n` and disjoint from
`Q`, which absorbs every cyclic residual `H₁ ⊆ D` of degree
`1 ≤ d1 ≤ (δ0 / 4) n` disjoint from `A`: `A ∪ H₁` has a Hamilton decomposition
into `ra + d1` directed Hamilton cycles. -/
def BlowupCycleStepStatement : Prop :=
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
  ∀ Q : Finset (V × V), ∀ q : ℕ,
    Q ⊆ D → IsDigraphRegular Q q → (q : ℝ) ≤ (δ0 / 4) * (n : ℝ) →
  ∃ A : Finset (V × V), ∃ ra : ℕ,
    A ⊆ D ∧ Disjoint A Q ∧ IsDigraphRegular A ra ∧
    (ra : ℝ) ≤ (δ0 / 4) * (n : ℝ) ∧
    ∀ d1 : ℕ, 1 ≤ d1 → (d1 : ℝ) ≤ (δ0 / 4) * (n : ℝ) →
    ∀ H1 : Finset (V × V),
      H1 ⊆ D → Disjoint H1 A →
      IsCyclicResidual (by omega : 0 < L) V0 Vc H1 d1 →
      HasDirHamiltonDecomposition (A ∪ H1) (ra + d1)

end ErdosFaberLovasz.Specs.Thm39AbsorbTauCoreStepsAux
