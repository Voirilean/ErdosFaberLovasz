import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39AbsorbAux
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux

/-!
# Corrected auxiliary contracts for the small-degree robust absorber (Kühn–Osthus Lemma 11.2)

Splits `ErdosFaberLovasz.Specs.Thm39AbsorbAux.SmallDegreeRobustAbsorberStatement` into
two flat sub-cards with the hierarchy condition `τ ≤ α / 8`, `τ ≤ 1 / 6` made explicit:

1. `BlowupSetupSmallTauStatement` (Kühn–Osthus §§7–8): the `BLOWUP_SETUP` statement of
   `Thm39AbsorbSmallAux` strengthened by recording `τ ≤ α / 8` and `τ ≤ 1 / 6` in the
   conclusion (the existing proof already produces such a `τ`).
2. `BlowupAbsorberSmallTauStatement` (Kühn–Osthus §§9–10, Lemma 11.2 / Lemma 12.1): the
   corrected robust decomposition / absorption lemma. The smallness `τ ≤ min(α / 8, 1 / 6)`
   is needed so that `2 * τ ≤ α / 4` and `2 * τ ≤ 1 / 3`: it makes the hypothesis
   `IsRobustOutExpander (ν / 2) (2 * τ) R` of `IsSuperregularBlowupSetup` non-vacuous and
   puts the reduced semidegree `(α / 2) * L` above the threshold `2 * (2 * τ) * L` required
   by Kühn–Osthus Lemma 7.2 (`arXiv:1202.6219`, p. 30) and Lemma 9.1 (p. 49, universal walk).
   The exceptional set may be enlarged from the setup's `V0` to some `V0' ⊇ V0` with
   `|V0'| ≤ δ0 n`, matching the preprocessing moves into `V0` in Sections 9–11 of the paper.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbSmallAbsorbAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux

/-- **Sections 7–8 of Kühn–Osthus (`arXiv:1202.6219`), with `τ ≤ α / 8` and `τ ≤ 1 / 6`**:
every sufficiently large `r`-regular robust `(ν, τ)`-outexpander `D` (`r ≥ α n`) has an
`(ε, ≥ d)`-superregular cyclic blow-up setup with `L0 ≤ L ≤ L1`, where the robustness
parameter satisfies the hierarchy `τ ≤ α / 8`, `τ ≤ 1 / 6`. -/
def BlowupSetupSmallTauStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ ≤ α / 8 ∧ τ ≤ 1 / 6 ∧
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

/-- **Corrected Sections 9–10 (Robust Decomposition Lemma, Lemma 11.2 / 12.1) of Kühn–Osthus
(`arXiv:1202.6219`)**: given an `r`-regular robust `(ν, τ)`-outexpander `D` equipped with an
`(ε, ≥ d)`-superregular cyclic blow-up setup `(V0, Vc, R)` (`L0 ≤ L ≤ L1`, `ε ≤ ε0`) and
`τ ≤ α / 8`, `τ ≤ 1 / 6`, there exist a regular absorber `A ⊆ D` (`ra ≤ δ0 n`) and a vertex
set `V0' ⊇ V0` (`|V0'| ≤ δ0 n`) such that every `k`-regular `H ⊆ D` disjoint from `A` with
no arcs inside `V0'` has `A ∪ H` Hamilton-decomposable, whenever `1 ≤ k ≤ γ n`. -/
def BlowupAbsorberSmallTauStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ τ : ℝ, 0 < τ → τ ≤ α / 8 → τ ≤ 1 / 6 →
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
  ∃ A : Finset (V × V), ∃ ra : ℕ, ∃ V0' : Finset V,
    A ⊆ D ∧ IsDigraphRegular A ra ∧ (ra : ℝ) ≤ δ0 * (n : ℝ) ∧
    V0 ⊆ V0' ∧ (V0'.card : ℝ) ≤ δ0 * (n : ℝ) ∧
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ γ * (n : ℝ) →
    ∀ H : Finset (V × V),
      H ⊆ D → Disjoint H A → IsDigraphRegular H k →
      (∀ u v : V, u ∈ V0' → v ∈ V0' → (u, v) ∉ H) →
      HasDirHamiltonDecomposition (A ∪ H) (ra + k)

end ErdosFaberLovasz.Specs.Thm39AbsorbSmallAbsorbAux
