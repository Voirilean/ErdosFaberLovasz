import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallAbsorbAux

/-!
# Auxiliary contracts for the superregular blow-up absorber with small `τ`
(Kühn–Osthus, arXiv:1202.6219, §§9–10)

We split
`ErdosFaberLovasz.Specs.Thm39AbsorbSmallAbsorbAux.BlowupAbsorberSmallTauStatement`
into two independent sub-cards:

1. `BlowupAbsorberCoreStatement`: the robust decomposition / absorption lemma
   (Kühn–Osthus Lemma 11.2 / Lemma 12.1) in a quantitatively strengthened form:
   the absorber has degree `ra ≤ (δ0 / 2) n`, the small-degree threshold satisfies
   `γ ≤ δ0 / 2`, the smallness condition `ε ≤ ε0 ≤ δ0 / 4` is recorded, the absorber
   must absorb `H` avoiding arcs inside the original exceptional set `V0` itself
   (no enlargement `V0'` is needed), and the cluster size satisfies `4 L ≤ m`.
2. `BlowupClusterSizeStatement`: the elementary regularity-partition counting
   lemma: in a superregular cyclic blow-up setup with `L ≤ L1` clusters and
   `|V0| ≤ n / 2`, the vertex bound `8 L1^2 ≤ n` forces `4 L ≤ m`.

The parent statement follows by choosing `ε0 ≤ δ0 / 4` (so `|V0| ≤ n / 2`),
applying the cluster-size counting lemma to obtain `4 L ≤ m`, invoking the core
absorber, and taking `V0' := V0`.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux

/-- **Strengthened Sections 9–10 of Kühn–Osthus (`arXiv:1202.6219`), Lemma 11.2 / 12.1**:
given an `r`-regular robust `(ν, τ)`-outexpander `D` with `τ ≤ α / 8`, `τ ≤ 1 / 6`
and an `(ε, ≥ d)`-superregular cyclic blow-up setup `(V0, Vc, R)` with
`L0 ≤ L ≤ L1`, `ε ≤ δ0 / 4` and `4 L ≤ m`, there exist a regular absorber
`A ⊆ D` of degree `ra ≤ (δ0 / 2) n` and a threshold `γ ≤ δ0 / 2` such that every
`k`-regular `H ⊆ D` disjoint from `A`, with no arcs inside `V0` and `1 ≤ k ≤ γ n`,
has `A ∪ H` Hamilton-decomposable into `ra + k` directed Hamilton cycles. -/
def BlowupAbsorberCoreStatement : Prop :=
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
  ∃ A : Finset (V × V), ∃ ra : ℕ,
    A ⊆ D ∧ IsDigraphRegular A ra ∧ (ra : ℝ) ≤ (δ0 / 2) * (n : ℝ) ∧
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ γ * (n : ℝ) →
    ∀ H : Finset (V × V),
      H ⊆ D → Disjoint H A → IsDigraphRegular H k →
      (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) →
      HasDirHamiltonDecomposition (A ∪ H) (ra + k)

/-- **Count of clusters versus cluster size** in a superregular cyclic blow-up
setup: if `L ≤ L1`, `|V0| ≤ n / 2` and `8 L1^2 ≤ n`, then `4 L ≤ m`. -/
def BlowupClusterSizeStatement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {α ν τ ε d : ℝ} {L m : ℕ}
    {hL : 0 < L}
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)},
    IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R →
    ∀ L1 : ℕ, L ≤ L1 →
    ∀ n : ℕ, Fintype.card V = n →
    (V0.card : ℝ) ≤ (1 / 2) * (n : ℝ) →
    8 * L1 * L1 ≤ n →
    4 * L ≤ m

end ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreAux
