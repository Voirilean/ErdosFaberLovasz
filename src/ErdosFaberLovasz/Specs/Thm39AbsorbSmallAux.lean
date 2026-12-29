import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39AbsorbAux

/-!
# Auxiliary contracts for `SmallDegreeRobustAbsorberStatement` (Kühn–Osthus Lemma 11.2)

Splits `ErdosFaberLovasz.Specs.Thm39AbsorbAux.SmallDegreeRobustAbsorberStatement` into:
1. `BlowupSetupStatement` (Kühn–Osthus Sections 7–8): regularity partition, reduced robust
   outexpander `R`, and `(ε, ≥ d)`-superregular cyclic blow-up cycle `V_1 → ... → V_L → V_1`.
2. `BlowupAbsorberStatement` (Kühn–Osthus Sections 9–10, Lemma 12.1): given such a superregular
   blow-up setup, construct a regular absorbing subdigraph `A ⊆ D` (`ra ≤ δ0 n`) absorbing
   every `k`-regular `H ⊆ D` disjoint from `A` with no arcs inside `V0` for `1 ≤ k ≤ γ n`.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

section BlowupSetupDef

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `(V0, Vc, R)` is an `(ε, ≥ d)`-superregular cyclic blow-up setup for the digraph `D`
(with `L ≥ 7` clusters of equal size `m`, exceptional set `|V0| ≤ ε |V|`, reduced digraph `R`
which is a robust `(ν/2, 2τ)`-outexpander with minimum semidegree `≥ (α/2) L`, and cyclic
pairs `(Vc i, Vc (i + 1))` all `(ε, ≥ d)`-superregular in `D`). -/
def IsSuperregularBlowupSetup
    (α ν τ ε d : ℝ) (L m : ℕ) (hL : 0 < L)
    (D : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (R : Finset (Fin L × Fin L)) : Prop :=
  0 < m ∧
  (∀ i : Fin L, (Vc i).card = m) ∧
  (∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j)) ∧
  (∀ i : Fin L, Disjoint V0 (Vc i)) ∧
  (V0.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧
  (∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i) ∧
  IsLooplessDigraph R ∧
  IsRobustOutExpander (ν / 2) (2 * τ) R ∧
  (∀ i : Fin L, (α / 2) * (L : ℝ) ≤ (dOut R i : ℝ) ∧ (α / 2) * (L : ℝ) ≤ (dIn R i : ℝ)) ∧
  (∀ p ∈ R, IsEpsRegular ε D (Vc p.1) (Vc p.2) ∧ d ≤ pairDensity D (Vc p.1) (Vc p.2)) ∧
  (∀ i : Fin L, (i, cycSucc hL i) ∈ R) ∧
  (∀ i : Fin L, ∀ a ∈ Vc i,
    (d - ε) * (m : ℝ) ≤ (pairArcCard D {a} (Vc (cycSucc hL i)) : ℝ)) ∧
  (∀ i : Fin L, ∀ b ∈ Vc (cycSucc hL i),
    (d - ε) * (m : ℝ) ≤ (pairArcCard D (Vc i) {b} : ℝ))

end BlowupSetupDef

/-- **Sections 7–8 of Kühn–Osthus (`arXiv:1202.6219`)**: every sufficiently large `r`-regular
robust `(ν, τ)`-outexpander `D` (`r ≥ α n`) admits an `(ε, ≥ d)`-superregular cyclic blow-up
setup with `L0 ≤ L ≤ L1`. -/
def BlowupSetupStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∃ d : ℝ, 0 < d ∧ d < 1 ∧
  ∀ ε : ℝ, 0 < ε → ε < 1 →
  ∀ L0 : ℕ, ∀ hL0_7 : 7 ≤ L0,
  ∃ L1 : ℕ, L0 ≤ L1 ∧
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
    IsDigraphRegular D r →
  ∃ V0 : Finset V, ∃ L m : ℕ, ∃ Vc : Fin L → Finset V, ∃ R : Finset (Fin L × Fin L),
    ∃ hL0 : L0 ≤ L, L ≤ L1 ∧
      IsSuperregularBlowupSetup α ν τ ε d L m (by omega) D V0 Vc R

/-- **Sections 9–10 (Robust Decomposition Lemma, Lemma 12.1) of Kühn–Osthus (`arXiv:1202.6219`)**:
given an `r`-regular robust `(ν, τ)`-outexpander `D` equipped with an `(ε, ≥ d)`-superregular
cyclic blow-up setup `(V0, Vc, R)` (`L0 ≤ L ≤ L1`, `ε ≤ ε0`), there exists a regular absorber
`A ⊆ D` (`ra ≤ δ0 n`) absorbing every `k`-regular `H ⊆ D` disjoint from `A` with no arcs inside
`V0` whenever `1 ≤ k ≤ γ n`. -/
def BlowupAbsorberStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ δ0 : ℝ, 0 < δ0 → δ0 < 1 →
  ∀ d : ℝ, 0 < d → d < 1 →
  ∃ L0 : ℕ, ∃ hL0_7 : 7 ≤ L0,
  ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 < 1 ∧
  ∀ L1 : ℕ, L0 ≤ L1 →
  ∃ γ : ℝ, 0 < γ ∧ γ ≤ δ0 ∧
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
  ∃ A : Finset (V × V), ∃ ra : ℕ,
    A ⊆ D ∧ IsDigraphRegular A ra ∧ (ra : ℝ) ≤ δ0 * (n : ℝ) ∧
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ γ * (n : ℝ) →
    ∀ H : Finset (V × V),
      H ⊆ D → Disjoint H A → IsDigraphRegular H k →
      (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) →
      HasDirHamiltonDecomposition (A ∪ H) (ra + k)

end ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
