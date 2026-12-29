import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework

namespace ErdosFaberLovasz.Specs.Sec11Cases

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework

/-- Section 11 extension for Type A1 colourings (Type A and not `(ρ1, ε1)`-full). -/
def P11TypeA1 (p : EFLParams) (n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ H : Finset (Finset V), IsLinearHypergraph H → (∀ e ∈ H, 2 ≤ e.card) →
      ∀ φ : {e // e ∈ H.filter (fun e => p.r1 < e.card)} → Fin n,
        TypeA p n (H.filter (fun e => p.r1 < e.card)) φ →
        ¬ IsFull p.ρ1 p.ε1 H →
        HasProperEdgeColoring H n

/-- Section 11 extension for Type A2 colourings (Type A and `(ρ1, ε1)`-full). -/
def P11TypeA2 (p : EFLParams) (n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ H : Finset (Finset V), IsLinearHypergraph H → (∀ e ∈ H, 2 ≤ e.card) →
      ∀ φ : {e // e ∈ H.filter (fun e => p.r1 < e.card)} → Fin n,
        TypeA p n (H.filter (fun e => p.r1 < e.card)) φ →
        IsFull p.ρ1 p.ε1 H →
        HasProperEdgeColoring H n

/-- Section 11 extension for Type B colourings. -/
def P11TypeB (p : EFLParams) (n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ H : Finset (Finset V), IsLinearHypergraph H → (∀ e ∈ H, 2 ≤ e.card) →
      ∀ φ : {e // e ∈ H.filter (fun e => p.r1 < e.card)} → Fin n,
        TypeB p n (H.filter (fun e => p.r1 < e.card)) φ →
        HasProperEdgeColoring H n

end ErdosFaberLovasz.Specs.Sec11Cases
