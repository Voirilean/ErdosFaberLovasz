import ErdosFaberLovasz.Specs.Kahn46

namespace ErdosFaberLovasz.Specs.Kahn46Aux

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Thm61Tools

/-- Kahn's asymptotic list-edge-colouring theorem, specialized to linear hypergraphs of bounded rank and stated at the exact maximum degree. -/
def Kahn46LargeDegree : Prop :=
  ∀ alpha : ℝ, 0 < alpha →
  ∀ r : ℕ, 2 ≤ r →
  ∃ d0 : ℕ, 1 ≤ d0 ∧
    ∀ d : ℕ, d0 ≤ d →
    ∀ {V : Type} [Fintype V] [DecidableEq V],
    ∀ H : Finset (Finset V), IsLinearHypergraph H →
      (∀ e ∈ H, e.card ≤ r) →
      maxDegree H = d →
      ∀ lists : {e // e ∈ H} → Finset ℕ,
        (∀ e, (1 + alpha) * (d : ℝ) ≤ ((lists e).card : ℝ)) →
        ∃ phi : {e // e ∈ H} → ℕ,
          (∀ e, phi e ∈ lists e) ∧ IsProperColouringGen H phi

/-- A greedy list-colouring bound for bounded-rank hypergraphs, used only below the asymptotic threshold. -/
def Kahn46Greedy : Prop :=
  ∀ r : ℕ, 2 ≤ r →
  ∀ M : ℕ,
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ H : Finset (Finset V), IsLinearHypergraph H →
    (∀ e ∈ H, e.card ≤ r) →
    maxDegree H ≤ M →
    ∀ lists : {e // e ∈ H} → Finset ℕ,
      (∀ e, ((r * M + 1 : ℕ) : ℝ) ≤ ((lists e).card : ℝ)) →
      ∃ phi : {e // e ∈ H} → ℕ,
        (∀ e, phi e ∈ lists e) ∧ IsProperColouringGen H phi

end ErdosFaberLovasz.Specs.Kahn46Aux
