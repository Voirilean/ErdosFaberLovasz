import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Theorem 4.7: Lovász's `(g, f)`-factor theorem

Special case of Lovász's `(g, f)`-factor theorem stated in Section 4.4 (p. 10) of
Kang–Kelly–Kühn–Methuku–Osthus (arXiv:2101.04698v3).
-/

namespace ErdosFaberLovasz.Specs.LovaszGFFactor

open scoped BigOperators
open ErdosFaberLovasz.Specs.Ext11Framework

/-- Theorem 4.7 (Lovász's `(g, f)`-factor theorem): for a finite simple 2-graph `G`
and functions `g, f : V → ℕ` with `g x < f x ≤ d_G(x)` for all `x`, if
`e_G(S, T) ≤ ∑_{s ∈ S} f(s) + ∑_{t ∈ T} (d_G(t) - g(t))` for all disjoint `S, T ⊆ V`,
then `G` contains a `(g, f)`-factor `F ⊆ G`. -/
def LovaszGFFactorStatement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) →
  ∀ g f : V → ℕ,
    (∀ x : V, g x < f x ∧ f x ≤ finsetDeg G x) →
    (∀ S T : Finset V, Disjoint S T →
      (crossEdges G S T).card ≤ (∑ s ∈ S, f s) + (∑ t ∈ T, (finsetDeg G t - g t))) →
    ∃ F : Finset (Finset V), F ⊆ G ∧
      ∀ w : V, g w ≤ finsetDeg F w ∧ finsetDeg F w ≤ f w

end ErdosFaberLovasz.Specs.LovaszGFFactor
