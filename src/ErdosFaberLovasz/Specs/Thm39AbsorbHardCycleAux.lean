import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux

/-!
# Auxiliary contracts for `BlowupHardCycleStatement` (Kühn–Osthus §§10–11)

We split `ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux.BlowupHardCycleStatement`
into two independent flat sub-cards:

1. `PureCyclicBlowupFactorizationStatement` (`EFL_CORE_HARD_CYCLE_FAC`):
   every `d1`-regular pure cyclic blow-up `H1` on `V \ V0` (`1 ≤ d1`) decomposes
   into `d1` arc-disjoint 1-regular pure cyclic blow-ups (König–Hall 1-factorization
   on each cyclic pair `(Vc i, Vc (cycSucc hL i))`).
2. `SingleParityCycleAbsorberStatement` (`EFL_CORE_HARD_CYCLE_ONE`):
   single-layer (`s = 1`) parity-extended cycle absorber (Kühn–Osthus §§7.3 & 10.2–10.5),
   constructing a `(c, c + 1)`-biregular absorber `P ⊆ D` disjoint from any prior
   forbidden subdigraph `Q' ⊆ D` of max semidegree `≤ η1 m`, absorbing every
   1-regular pure cyclic blow-up `F ⊆ D` disjoint from `P` into `c + 1` directed
   Hamilton cycles.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbHardCycleAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux

/-- Elementary König–Hall 1-factorization for `d1`-regular pure cyclic blow-ups on `V \ V0`. -/
def PureCyclicBlowupFactorizationStatement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ L m : ℕ, ∀ hL : 0 < L,
  ∀ V0 : Finset V, ∀ Vc : Fin L → Finset V,
    (∀ i : Fin L, (Vc i).card = m) →
    (∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j)) →
    (∀ i : Fin L, Disjoint V0 (Vc i)) →
    (∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i) →
  ∀ H1 : Finset (V × V), ∀ d1 : ℕ,
    1 ≤ d1 →
    IsPureCyclicBlowup hL V0 Vc H1 d1 →
    ∃ F : Fin d1 → Finset (V × V),
      (∀ i j : Fin d1, i ≠ j → Disjoint (F i) (F j)) ∧
      Finset.univ.biUnion F = H1 ∧
      (∀ i : Fin d1, IsPureCyclicBlowup hL V0 Vc (F i) 1)

/-- Single-layer parity-extended cycle absorber (Kühn–Osthus §10): for a constant
`c ≥ 1` independent of `L1` and a density threshold `η1 ∈ (0, δ0 / 4]` depending on
`L1`, any forbidden subdigraph `Q' ⊆ D` with maximum semidegree at most `η1 m`
admits a disjoint `(c, c + 1)`-biregular subdigraph `P ⊆ D` such that `P ∪ F` has
a directed Hamilton decomposition into `c + 1` cycles for every 1-regular pure
cyclic blow-up `F ⊆ D` disjoint from `P`. -/
def SingleParityCycleAbsorberStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ τ : ℝ, 0 < τ → τ ≤ α / 8 → τ ≤ 1 / 6 →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ δ0 : ℝ, 0 < δ0 → δ0 < 1 →
  ∀ d : ℝ, 0 < d → d < 1 →
  ∃ L0 : ℕ, ∃ hL0_7 : 7 ≤ L0,
  ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 < 1 ∧ ε0 ≤ δ0 / 4 ∧
  ∃ c : ℕ, 1 ≤ c ∧
  ∀ L1 : ℕ, L0 ≤ L1 →
  ∃ η1 : ℝ, 0 < η1 ∧ η1 ≤ δ0 / 4 ∧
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
  ∀ Q' : Finset (V × V),
    Q' ⊆ D →
    (∀ v : V, (dOut Q' v : ℝ) ≤ η1 * (m : ℝ) ∧ (dIn Q' v : ℝ) ≤ η1 * (m : ℝ)) →
  ∃ P : Finset (V × V),
    P ⊆ D ∧ Disjoint P Q' ∧
    IsV0Biregular V0 P c (c + 1) ∧
    ∀ F : Finset (V × V),
      F ⊆ D → Disjoint F P →
      IsPureCyclicBlowup (by omega : 0 < L) V0 Vc F 1 →
      HasDirHamiltonDecomposition (P ∪ F) (c + 1)

end ErdosFaberLovasz.Specs.Thm39AbsorbHardCycleAux
