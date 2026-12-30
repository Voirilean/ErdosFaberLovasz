import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreSplitAux

/-!
# Step contracts for the hard regime of the core robust absorber (Kühn–Osthus §§9–11)

We split `ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreSplitAux.BlowupAbsorberCoreHardStatement`
into two independent flat sub-cards:

1. `BlowupHardChordStatement` (Section 9 + §11, chord absorber `CA`):
   in the hard regime `(δ0 / 2) n < r`, for any density parameter `η ∈ (0, δ0 / 4]`
   chosen after `L1`, constructs `CA ⊆ D` with `1 ≤ d1 ≤ rCA ≤ η m` which is
   `(rCA, rCA - d1)`-biregular on `(V \ V0, V0)`, such that for every `k`-regular
   `H ⊆ D` (`1 ≤ k ≤ γ n`) disjoint from `CA` with no arcs inside `V0`, there exists
   a `d1`-regular **pure cyclic blow-up** `H1 ⊆ CA` supported strictly on `V \ V0`
   for which `(CA \ H1) ∪ H` has a directed Hamilton decomposition into
   `rCA - d1 + k` cycles.
2. `BlowupHardCycleStatement` (Section 10 + §11, parity-extended cycle absorber `PCA`):
   chooses `η ∈ (0, δ0 / 4]` (after `L1`) so that for any prior `(q, q - d1)`-biregular
   subdigraph `Q ⊆ D` with `1 ≤ d1 ≤ q ≤ η m`, there exists `PCA ⊆ D` disjoint from `Q`
   which is `(rPCA, rPCA + d1)`-biregular on `(V \ V0, V0)` with
   `rPCA + q ≤ (δ0 / 2) n`, such that `PCA ∪ H1` has a directed Hamilton decomposition
   into `rPCA + d1` cycles for every `d1`-regular pure cyclic blow-up `H1 ⊆ Q` on
   `V \ V0`.

Using a pure `V \ V0` cyclic blow-up residual `H1` with compensating `V0`-biregular
degrees `(rCA - d1)` and `(rPCA + d1)` eliminates the `V0` cut-balance obstruction
of the earlier `IsCyclicResidual` formulation, while the explicit `(δ0 / 2) n < r`
and `q ≤ η m` hypotheses preserve superregularity in `D \ Q`.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreSplitAux

/-- A subdigraph `A` is `(rMain, rExc)`-biregular with respect to `V0` if every vertex
outside `V0` has out-degree and in-degree `rMain`, and every vertex in `V0` has
out-degree and in-degree `rExc`. -/
def IsV0Biregular {V : Type} [Fintype V] [DecidableEq V]
    (V0 : Finset V) (A : Finset (V × V)) (rMain rExc : ℕ) : Prop :=
  (∀ v : V, v ∉ V0 → dOut A v = rMain ∧ dIn A v = rMain) ∧
  (∀ v : V, v ∈ V0 → dOut A v = rExc ∧ dIn A v = rExc)

/-- A `d1`-regular pure cyclic blow-up on `V \ V0`: every arc goes from `Vc i` to
`Vc (cycSucc hL i)` (so no arc is incident with `V0`), and every vertex outside `V0`
has out-degree and in-degree equal to `d1`. -/
def IsPureCyclicBlowup {V : Type} [Fintype V] [DecidableEq V]
    {L : ℕ} (hL : 0 < L) (V0 : Finset V) (Vc : Fin L → Finset V)
    (H1 : Finset (V × V)) (d1 : ℕ) : Prop :=
  (∀ u v : V, (u, v) ∈ H1 → ∃ i : Fin L, u ∈ Vc i ∧ v ∈ Vc (cycSucc hL i)) ∧
  (∀ v : V, v ∉ V0 → dOut H1 v = d1 ∧ dIn H1 v = d1)

/-- **Hard-regime chord absorber step (Kühn–Osthus §9 + §11)** with `V0`-biregular
degree split and pure `V \ V0` cyclic residual. -/
def BlowupHardChordStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ τ : ℝ, 0 < τ → τ ≤ α / 8 → τ ≤ 1 / 6 →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ δ0 : ℝ, 0 < δ0 → δ0 < 1 →
  ∀ d : ℝ, 0 < d → d < 1 →
  ∃ L0 : ℕ, ∃ hL0_7 : 7 ≤ L0,
  ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 < 1 ∧ ε0 ≤ δ0 / 4 ∧
  ∀ L1 : ℕ, L0 ≤ L1 →
  ∀ η : ℝ, 0 < η → η ≤ δ0 / 4 →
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
  ∃ CA : Finset (V × V), ∃ rCA d1 : ℕ,
    CA ⊆ D ∧ 1 ≤ d1 ∧ d1 ≤ rCA ∧ (rCA : ℝ) ≤ η * (m : ℝ) ∧
    IsV0Biregular V0 CA rCA (rCA - d1) ∧
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ γ * (n : ℝ) →
    ∀ H : Finset (V × V),
      H ⊆ D → Disjoint H CA → IsDigraphRegular H k →
      (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) →
      ∃ H1 : Finset (V × V),
        H1 ⊆ CA ∧ IsPureCyclicBlowup (by omega : 0 < L) V0 Vc H1 d1 ∧
        HasDirHamiltonDecomposition ((CA \ H1) ∪ H) (rCA - d1 + k)

/-- **Hard-regime parity-extended cycle absorber step (Kühn–Osthus §10 + §11)**
absorbing any `d1`-regular pure `V \ V0` cyclic blow-up `H1 ⊆ Q`. -/
def BlowupHardCycleStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ τ : ℝ, 0 < τ → τ ≤ α / 8 → τ ≤ 1 / 6 →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ δ0 : ℝ, 0 < δ0 → δ0 < 1 →
  ∀ d : ℝ, 0 < d → d < 1 →
  ∃ L0 : ℕ, ∃ hL0_7 : 7 ≤ L0,
  ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 < 1 ∧ ε0 ≤ δ0 / 4 ∧
  ∀ L1 : ℕ, L0 ≤ L1 →
  ∃ η : ℝ, 0 < η ∧ η ≤ δ0 / 4 ∧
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
  ∀ Q : Finset (V × V), ∀ q d1 : ℕ,
    Q ⊆ D → 1 ≤ d1 → d1 ≤ q → (q : ℝ) ≤ η * (m : ℝ) →
    IsV0Biregular V0 Q q (q - d1) →
  ∃ PCA : Finset (V × V), ∃ rPCA : ℕ,
    PCA ⊆ D ∧ Disjoint PCA Q ∧
    IsV0Biregular V0 PCA rPCA (rPCA + d1) ∧
    (rPCA : ℝ) + (q : ℝ) ≤ (δ0 / 2) * (n : ℝ) ∧
    ∀ H1 : Finset (V × V),
      H1 ⊆ Q →
      IsPureCyclicBlowup (by omega : 0 < L) V0 Vc H1 d1 →
      HasDirHamiltonDecomposition (PCA ∪ H1) (rPCA + d1)

end ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
