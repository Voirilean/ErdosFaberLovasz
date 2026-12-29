import Mathlib
import ErdosFaberLovasz.Specs.MainStatement

/-!
# Framework for the reduction of the edge-surplus EFL statement

This file records the parameter hierarchy (2.1), the edge-size classes of
Definition 2.3, the Type A / Type B colouring conditions of Theorem 6.1, and the
two intermediate statements (Theorem 6.1 and the Section 11 extension) to which
the present card's target is reduced.
-/

namespace ErdosFaberLovasz.Specs.PaperFramework

open scoped BigOperators

/-- The parameters of the hierarchy (2.1) of Kang--Kelly--Kühn--Methuku--Osthus. -/
structure EFLParams where
  r0 : ℕ
  r1 : ℕ
  ξ : ℝ
  β : ℝ
  κ : ℝ
  γ1 : ℝ
  ε1 : ℝ
  ρ1 : ℝ
  σ : ℝ
  δ : ℝ
  γ2 : ℝ
  ρ2 : ℝ
  ε2 : ℝ

/-- The right-to-left `≪` hierarchy (2.1) of the paper:
`0 < 1/n0 ≪ 1/r0 ≪ ξ ≪ 1/r1 ≪ β ≪ κ ≪ γ1 ≪ ε1 ≪ ρ1 ≪ σ ≪ δ ≪ γ2 ≪ ρ2 ≪ ε2 ≪ 1`. -/
def Chain (P : EFLParams → ℕ → Prop) : Prop :=
  ∀ ε2 : ℝ, 0 < ε2 → ε2 ≤ 1 →
  ∃ ρ20 : ℝ, 0 < ρ20 ∧ ρ20 ≤ 1 ∧
  ∀ ρ2 : ℝ, 0 < ρ2 → ρ2 ≤ ρ20 →
  ∃ γ20 : ℝ, 0 < γ20 ∧ γ20 ≤ 1 ∧
  ∀ γ2 : ℝ, 0 < γ2 → γ2 ≤ γ20 →
  ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 ∧
  ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
  ∃ σ0 : ℝ, 0 < σ0 ∧ σ0 ≤ 1 ∧
  ∀ σ : ℝ, 0 < σ → σ ≤ σ0 →
  ∃ ρ10 : ℝ, 0 < ρ10 ∧ ρ10 ≤ 1 ∧
  ∀ ρ1 : ℝ, 0 < ρ1 → ρ1 ≤ ρ10 →
  ∃ ε10 : ℝ, 0 < ε10 ∧ ε10 ≤ 1 ∧
  ∀ ε1 : ℝ, 0 < ε1 → ε1 ≤ ε10 →
  ∃ γ10 : ℝ, 0 < γ10 ∧ γ10 ≤ 1 ∧
  ∀ γ1 : ℝ, 0 < γ1 → γ1 ≤ γ10 →
  ∃ κ0 : ℝ, 0 < κ0 ∧ κ0 ≤ 1 ∧
  ∀ κ : ℝ, 0 < κ → κ ≤ κ0 →
  ∃ β0 : ℝ, 0 < β0 ∧ β0 ≤ 1 ∧
  ∀ β : ℝ, 0 < β → β ≤ β0 →
  ∃ r10 : ℕ, 1 ≤ r10 ∧
  ∀ r1 : ℕ, r10 ≤ r1 →
  ∃ ξ0 : ℝ, 0 < ξ0 ∧ ξ0 ≤ 1 ∧
  ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ0 →
  ∃ r00 : ℕ, 1 ≤ r00 ∧
  ∀ r0 : ℕ, r00 ≤ r0 →
  ∃ n0 : ℕ, 1 ≤ n0 ∧
  ∀ n : ℕ, n0 ≤ n → P ⟨r0, r1, ξ, β, κ, γ1, ε1, ρ1, σ, δ, γ2, ρ2, ε2⟩ n

section EdgePredicates

variable {V : Type} [DecidableEq V]

/-- `e` is huge (Definition 2.3): `|e| ≥ βn/4`. -/
def IsHuge (p : EFLParams) (n : ℕ) (e : Finset V) : Prop :=
  p.β * (n : ℝ) / 4 ≤ (e.card : ℝ)

/-- `e` is FPP-extremal (Definition 2.3): `|e| = (1 ± δ)√n`. -/
def IsFPPExtremal (p : EFLParams) (n : ℕ) (e : Finset V) : Prop :=
  (1 - p.δ) * Real.sqrt (n : ℝ) ≤ (e.card : ℝ) ∧
    (e.card : ℝ) ≤ (1 + p.δ) * Real.sqrt (n : ℝ)

/-- `e` is small: `|e| ≤ r1`. -/
def IsSmall (p : EFLParams) (e : Finset V) : Prop := e.card ≤ p.r1

/-- `e` is medium: `r1 < |e| ≤ r0`. -/
def IsMed (p : EFLParams) (e : Finset V) : Prop := p.r1 < e.card ∧ e.card ≤ p.r0

/-- `e` is large: `|e| > r0`. -/
def IsLarge (p : EFLParams) (e : Finset V) : Prop := p.r0 < e.card

/-- The normalised volume `vol_H(W)` of a family `W` of edges. -/
noncomputable def volume (n : ℕ) (W : Finset (Finset V)) : ℝ :=
  (∑ e ∈ W, ((e.card.choose 2 : ℕ) : ℝ)) / ((n.choose 2 : ℕ) : ℝ)

end EdgePredicates

section Colourings

variable {V : Type} [DecidableEq V]

/-- A colouring `φ` of the edges in `S` with `m` colours is proper if intersecting
distinct edges receive different colours. -/
def IsProperColouring (S : Finset (Finset V)) {m : ℕ} (φ : {e // e ∈ S} → Fin m) : Prop :=
  ∀ e f : {e // e ∈ S}, e ≠ f → e.1 ∩ f.1 ≠ ∅ → φ e ≠ φ f

/-- The set of colours actually used by `φ` on `S`. -/
def coloursUsed (S : Finset (Finset V)) {m : ℕ} (φ : {e // e ∈ S} → Fin m) : Finset (Fin m) :=
  Finset.univ.image φ

/-- The vertices covered by the colour class of `c`. -/
def cover (S : Finset (Finset V)) {m : ℕ} (φ : {e // e ∈ S} → Fin m) (c : Fin m) : Finset V :=
  (Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c)).biUnion (fun e => e.1)

/-- The number of edges in the colour class of `c`. -/
def classCard (S : Finset (Finset V)) {m : ℕ} (φ : {e // e ∈ S} → Fin m) (c : Fin m) : ℕ :=
  (Finset.univ.filter (fun e : {e // e ∈ S} => φ e = c)).card

/-- Some edge in the colour class of `c` is huge. -/
def HasHugeInClass (p : EFLParams) (n : ℕ) (S : Finset (Finset V)) {m : ℕ}
    (φ : {e // e ∈ S} → Fin m) (c : Fin m) : Prop :=
  ∃ e : {e // e ∈ S}, φ e = c ∧ IsHuge p n e.1

/-- Condition (6.1:a) of Theorem 6.1 (Type A colouring). -/
def TypeA (p : EFLParams) (n : ℕ) (S : Finset (Finset V)) {m : ℕ}
    (φ : {e // e ∈ S} → Fin m) : Prop :=
  IsProperColouring S φ ∧
  ((coloursUsed S φ).card : ℝ) ≤ (1 - p.σ) * (n : ℝ) ∧
  ∃ Cmed : Finset (Fin m),
    (Cmed.card : ℝ) ≤ p.γ1 * (n : ℝ) ∧
    (∀ e : {e // e ∈ S}, IsMed p e.1 → φ e ∈ Cmed) ∧
    (∀ c ∈ Cmed, ((cover S φ c).card : ℝ) ≤ p.γ1 * (n : ℝ)) ∧
    (∀ c : Fin m, c ∉ Cmed → ¬ HasHugeInClass p n S φ c →
      ((cover S φ c).card : ℝ) ≤ p.β * (n : ℝ)) ∧
    (∀ c : Fin m, HasHugeInClass p n S φ c → classCard S φ c = 1)

/-- Condition (6.1:b) of Theorem 6.1 (Type B colouring). -/
def TypeB (p : EFLParams) (n : ℕ) (S : Finset (Finset V)) {m : ℕ}
    (φ : {e // e ∈ S} → Fin m) : Prop :=
  IsProperColouring S φ ∧
  (∃ W : Finset (Finset V), W ⊆ S ∧ (∀ e ∈ W, IsFPPExtremal p n e) ∧
    (1 - p.δ) ≤ volume n W) ∧
  ∃ Cmed : Finset (Fin m),
    (Cmed.card : ℝ) ≤ p.γ2 * (n : ℝ) ∧
    (∀ e : {e // e ∈ S}, IsMed p e.1 → φ e ∈ Cmed) ∧
    (∀ c ∈ Cmed, ((cover S φ c).card : ℝ) ≤ p.γ1 * (n : ℝ)) ∧
    (∀ c : Fin m, c ∉ Cmed → ¬ HasHugeInClass p n S φ c →
      ((cover S φ c).card : ℝ) ≤ p.β * (n : ℝ)) ∧
    (∀ c : Fin m, HasHugeInClass p n S φ c → ((cover S φ c).card : ℝ) ≤ p.δ * (n : ℝ))

end Colourings

/-- Theorem 6.1 of Kang--Kelly--Kühn--Methuku--Osthus under the full hierarchy (2.1):
every `n`-vertex linear hypergraph all of whose edges have size greater than `r1` has a
proper edge-colouring with `n` colours of Type A or of Type B. -/
def P61 (p : EFLParams) (n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ H : Finset (Finset V), IsLinearHypergraph H → (∀ e ∈ H, p.r1 < e.card) →
      ∃ φ : {e // e ∈ H} → Fin n, TypeA p n H φ ∨ TypeB p n H φ

/-- The outcome of Sections 7--11 of the paper: any Type A or Type B proper colouring of
the medium and large edges of an `n`-vertex linear hypergraph without singleton edges extends
to a proper edge-colouring of the whole hypergraph with `n` colours. -/
def P11 (p : EFLParams) (n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ H : Finset (Finset V), IsLinearHypergraph H → (∀ e ∈ H, 2 ≤ e.card) →
      ∀ φ : {e // e ∈ H.filter (fun e => p.r1 < e.card)} → Fin n,
        TypeA p n (H.filter (fun e => p.r1 < e.card)) φ ∨
        TypeB p n (H.filter (fun e => p.r1 < e.card)) φ →
        HasProperEdgeColoring H n

end ErdosFaberLovasz.Specs.PaperFramework
