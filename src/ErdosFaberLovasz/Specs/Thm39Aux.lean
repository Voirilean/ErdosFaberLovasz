import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework

namespace ErdosFaberLovasz.Specs.Thm39Aux

open ErdosFaberLovasz.Specs.Ext11Framework

noncomputable def robustNbrs {V : Type} [Fintype V] [DecidableEq V]
    (ν : ℝ) (G : Finset (Finset V)) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ν * (Fintype.card V : ℝ) ≤ ((nbrs G x ∩ S).card : ℝ))

def IsRobustExpander {V : Type} [Fintype V] [DecidableEq V]
    (ν τ : ℝ) (G : Finset (Finset V)) : Prop :=
  ν ≤ τ ∧ τ < 1 ∧
  ∀ S : Finset V,
    τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) →
    (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
    (S.card : ℝ) + ν * (Fintype.card V : ℝ) ≤ ((robustNbrs ν G S).card : ℝ)

def cycleEdge {V : Type} [DecidableEq V] {n : ℕ} (hn : 0 < n) (f : Fin n ≃ V) (i : Fin n) :
    Finset V :=
  {f i, f ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩}

def IsHamiltonCycle {V : Type} [Fintype V] [DecidableEq V]
    (G C : Finset (Finset V)) : Prop :=
  ∃ hn : 3 ≤ Fintype.card V,
    C ⊆ G ∧
    ∃ f : Fin (Fintype.card V) ≃ V,
      C = Finset.univ.image (cycleEdge (by omega : 0 < Fintype.card V) f)

def HasHamiltonDecomposition {V : Type} [Fintype V] [DecidableEq V]
    (G : Finset (Finset V)) (r : ℕ) : Prop :=
  ∃ C : Fin (r / 2) → Finset (Finset V),
    (∀ i, IsHamiltonCycle G (C i)) ∧
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
    Finset.univ.biUnion C = G

def Thm39Statement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) →
    IsRobustExpander ν τ G →
  ∀ r : ℕ, Even r → α * (n : ℝ) ≤ (r : ℝ) →
    (∀ v : V, finsetDeg G v = r) →
    HasHamiltonDecomposition G r

end ErdosFaberLovasz.Specs.Thm39Aux
