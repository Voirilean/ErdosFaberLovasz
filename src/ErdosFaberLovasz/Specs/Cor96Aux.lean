import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Auxiliary specifications for Section 9.2 (Corollary 9.6)

Records Theorem 9.5 (Glock--Kühn--Osthus [22]) as stated on p. 33 of
Kang--Kelly--Kühn--Methuku--Osthus (arXiv:2101.04698v3), used to split
`EXT11_S9_C96` into Theorem 9.5 and the Proposition 9.4(9.4.2) + odd/even reduction.
-/

namespace ErdosFaberLovasz.Specs.Cor96Aux

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework

/-- Theorem 9.5 of Kang--Kelly--Kühn--Methuku--Osthus (Glock--Kühn--Osthus [22], p. 33):
every sufficiently large even-order lower `(p, ε)`-regular graph `G` with
`Δ(G) - δ(G) ≤ ν n` and `2 (Δ(G) - δ(G)) ≤ ∑ v, (Δ(G) - d_G(v))` (equivalent to (9.4))
admits a proper `Δ(G)`-edge-colouring. -/
def Theorem95Statement : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
  ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ c0 →
  ∀ ν : ℝ, 0 < ν → ν ≤ c0 →
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n → Even n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) →
    IsLowerRegular p ε G →
  ∀ Δ δ : ℕ,
    (∀ v : V, δ ≤ finsetDeg G v ∧ finsetDeg G v ≤ Δ) →
    (∃ v : V, finsetDeg G v = Δ) →
    (∃ w : V, finsetDeg G w = δ) →
    ((Δ : ℝ) - (δ : ℝ) ≤ ν * (n : ℝ)) →
    2 * (Δ - δ) ≤ ∑ v : V, (Δ - finsetDeg G v) →
    HasProperEdgeColoring G Δ

end ErdosFaberLovasz.Specs.Cor96Aux
