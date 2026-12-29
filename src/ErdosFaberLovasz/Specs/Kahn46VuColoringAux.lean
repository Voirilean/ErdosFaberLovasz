import ErdosFaberLovasz.Specs.Kahn46VuAux

/-!
# Shared final-state contract for the iterative proof of Proposition 3.2
-/

namespace ErdosFaberLovasz.Specs.Kahn46VuColoringAux

open ErdosFaberLovasz.Specs.Kahn46VuAux.Vu

/-- A final state can be extended to a proper list-colouring while retaining
all previously assigned colours. -/
def FinishStateTheorem : Prop :=
  ∀ {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) (k : ℕ), 0 < k →
    ∀ (s : ColoringState G L k) (tests : V → Finset (Finset V)) (a b τ cap : ℝ),
    RoundBounds s tests a b τ cap → τ/a ≤ 1/8 →
    ∃ f : V → C, (∀ x, f x ∈ L x) ∧ (∀ x c, s.color x = some c → f x=c) ∧
      ∀ ⦃x y⦄, G.Adj x y → f x ≠ f y

end ErdosFaberLovasz.Specs.Kahn46VuColoringAux
