import ErdosFaberLovasz.Specs.Thm61Tools

namespace ErdosFaberLovasz.Specs.Kahn46

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Thm61Tools

/-- Uniform list-colouring consequence of Kahn's asymptotic list edge-colouring theorem, specialized to linear hypergraphs and an upper bound D on maximum degree. -/
def KahnListColouring : Prop :=
  ∀ α : ℝ, 0 < α →
  ∀ r : ℕ, 2 ≤ r →
  ∃ D0 : ℕ, 1 ≤ D0 ∧
  ∀ D : ℕ, D0 ≤ D →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ H : Finset (Finset V), IsLinearHypergraph H →
    (∀ e ∈ H, e.card ≤ r) →
    maxDegree H ≤ D →
    ∀ lists : {e // e ∈ H} → Finset ℕ,
      (∀ e, (1 + α) * (D : ℝ) ≤ ((lists e).card : ℝ)) →
      ∃ φ : {e // e ∈ H} → ℕ,
        (∀ e, φ e ∈ lists e) ∧ IsProperColouringGen H φ

end ErdosFaberLovasz.Specs.Kahn46
