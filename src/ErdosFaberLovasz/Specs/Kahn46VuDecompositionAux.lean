import ErdosFaberLovasz.Specs.Kahn46VuAux

/-!
# Shared definitions for the graph decomposition of Proposition 3.1

This file records the combinatorial notions used by the revised proof of
Bradshaw--Methuku, *A proof of Vu's conjecture* (the `Vu.Revised.*`
development of `methuku-git-hub/vu-list-coloring` at commit
`8a54f935dfd47a17174ca3002a8373bd3ff49cc5`): densities, irregular pairs,
dense pieces, the `Classes` data and the intermediate existence statements
(tests/omissions and the signed cut) which together yield
`Vu.Revised.GraphDecompositionTheorem`.
-/

namespace ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux

open Finset
open ErdosFaberLovasz.Specs.Kahn46VuAux
open ErdosFaberLovasz.Specs.Kahn46VuAux.Vu
open ErdosFaberLovasz.Specs.Kahn46VuAux.Vu.Revised

section Densities

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edge density between two finite vertex sets, counting ordered incidences. -/
noncomputable def crossDensity (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℝ :=
  (∑ x ∈ A, ((G.neighborFinset x ∩ B).card : ℝ)) / (A.card * B.card : ℝ)

/-- Failure of the weak density inequality, with its exact relative-size thresholds. -/
def irregularPair (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : ℝ) (A B : Finset V) : Prop :=
  ∃ X ⊆ A, ∃ Y ⊆ B, ρ*A.card ≤ X.card ∧ ρ*B.card ≤ Y.card ∧
    ρ < |crossDensity G X Y - crossDensity G A B|

/-- The graph of edges whose endpoints are in no common member of `F`. -/
def uncoveredGraph (G : SimpleGraph V) (F : Finset (Finset V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ∀ P ∈ F, x ∈ P → y ∉ P
  symm := fun _ _ h => ⟨h.1.symm, fun P hp hy hx => h.2 P hp hx hy⟩
  loopless := fun x h => G.loopless x h.1

/-- Ordered edge density is symmetric. -/
theorem crossDensity_swap (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossDensity G A B = crossDensity G B A := by
  classical
  have hmem (x : V) (S : Finset V) :
      G.neighborFinset x ∩ S = S.filter (fun y => G.Adj x y) := by
    ext y
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  have hcard (x : V) (S : Finset V) :
      ((G.neighborFinset x ∩ S).card : ℝ) = ∑ y ∈ S, if G.Adj x y then (1:ℝ) else 0 := by
    rw [hmem, Finset.card_filter]
    push_cast
    rfl
  simp only [crossDensity]
  rw [sum_congr rfl (fun x _ => hcard x B), sum_comm]
  have hswap : (∑ y ∈ B, ∑ x ∈ A, (if G.Adj x y then (1:ℝ) else 0))
      = ∑ y ∈ B, ((G.neighborFinset y ∩ A).card : ℝ) := by
    apply sum_congr rfl
    intro y _
    rw [hcard y A]
    apply sum_congr rfl
    intro x _
    simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
  rw [hswap, mul_comm]

/-- Irregularity of a pair of sets is symmetric. -/
theorem irregular_swap (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : ℝ) (A B : Finset V) :
    irregularPair G ρ A B → irregularPair G ρ B A := by
  rintro ⟨X, hX, Y, hY, hxs, hys, hbad⟩
  refine ⟨Y, hY, X, hX, hys, hxs, ?_⟩
  rw [crossDensity_swap G Y X, crossDensity_swap G B A]
  exact hbad

end Densities

section Pieces

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The three properties of the dense piece family extracted iteratively:
lower and upper size bounds, a per-vertex incidence budget, and a bound on
the uncovered ordered edges of every small rectangle. -/
def PieceFamily (G : SimpleGraph V) (D : ℕ) (q K : ℝ) (F : Finset (Finset V)) : Prop := by
  classical
  exact
    (∀ P ∈ F, P.Nonempty ∧ q * D ≤ P.card ∧ P.card ≤ 2*D ∧
      ∀ x ∈ P, q * D ≤ ((P.filter (G.Adj x)).card : ℝ)) ∧
    (∀ x : V, q * D * ((F.filter fun P => x ∈ P).card : ℝ) ≤ G.degree x) ∧
    ∀ X Y : Finset V, X.card ≤ D → Y.card ≤ D →
      (∑ x ∈ X, ∑ y ∈ Y, if (uncoveredGraph G F).Adj x y then (1:ℝ) else 0) ≤ K

end Pieces

section GoodRows

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def regularPartners (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Finset V} (R : Finpartition P) (ρ : ℝ) (A : Finset V) : Finset (Finset V) := by
  classical exact R.parts.filter fun B => ¬ irregularPair G ρ A B

noncomputable def regularRowError (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Finset V} (R : Finpartition P) (ρ : ℝ) (A : Finset V) (x : V) : ℝ :=
  ∑ B ∈ regularPartners G R ρ A, |((G.neighborFinset x ∩ B).card : ℝ) - crossDensity G A B * B.card|

noncomputable def goodVertices (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Finset V} (R : Finpartition P) (ρ : ℝ) : Finset V := by
  classical exact P.filter fun x => regularRowError G R ρ (R.part x) x ≤ 4*√ρ*P.card

end GoodRows

section Classes

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]

/-- Indices of the pieces containing both vertices, in the chosen order. -/
def jointPieces (P : I → Finset V) (x y : V) : Finset I :=
  univ.filter fun i => x ∈ P i ∧ y ∈ P i

/-- Eligibility of two classes in piece `i`. -/
def eligibleClasses (P : I → Finset V) (z : ℝ) (i : I) (A B : Finset V) : Prop :=
  ∀ j < i, z < ((P i ∩ P j).card : ℝ) → ¬(A ⊆ P j ∧ B ⊆ P j)

/-- Data used after the regular partitions have been fixed. -/
structure Classes (G : SimpleGraph V) [DecidableRel G.Adj] (D r K : ℕ) (ω ρ δ : ℝ)
    (I : Type*) [Fintype I] [LinearOrder I] where
  piece : I → Finset V
  partition : ∀ i, Finpartition (piece i)
  size : ∀ i, (piece i).card ≤ 2*D
  multiplicity : ∀ x, (univ.filter fun i => x ∈ piece i).card ≤ r
  num : ∀ i, (partition i).parts.card ≤ K
  refines : ∀ i A, A ∈ (partition i).parts → ∀ j < i, ω*D < ((piece i ∩ piece j).card:ℝ) →
    A ⊆ piece j ∨ Disjoint A (piece j)
  irregular : ∀ i, (by classical exact ∑ e ∈ ((partition i).parts ×ˢ (partition i).parts).filter (fun e => irregularPair G ρ e.1 e.2), (e.1.card:ℝ)*e.2.card) ≤ ρ*((piece i).card:ℝ)^2

namespace Classes

variable {G : SimpleGraph V} [DecidableRel G.Adj] {D r K : ℕ} {ω ρ δ : ℝ}
  (d : Classes G D r K ω ρ δ I)

noncomputable def good (i : I) : Finset V := goodVertices G (d.partition i) ρ

noncomputable def part (i : I) (x : V) : Finset V := (d.partition i).part x

def eligible (i : I) (A B : Finset V) : Prop := eligibleClasses d.piece (ω*D) i A B

def first (i : I) (x y : V) : Prop :=
  i ∈ jointPieces d.piece x y ∧ ∀ j ∈ jointPieces d.piece x y, i ≤ j

def regular (i : I) (A B : Finset V) : Prop :=
  d.eligible i A B ∧ ¬ irregularPair G ρ A B

noncomputable def low (i : I) (A B : Finset V) : Prop :=
  d.regular i A B ∧ crossDensity G A B < 1-δ

noncomputable def high (i : I) (A B : Finset V) : Prop :=
  d.regular i A B ∧ 1-δ ≤ crossDensity G A B

noncomputable def ordinary (i : I) (x y : V) : Prop :=
  x ∈ d.good i ∧ y ∈ d.good i ∧ d.low i (d.part i x) (d.part i y)

noncomputable def dense (i : I) (x y : V) : Prop :=
  x ∈ d.good i ∧ y ∈ d.good i ∧ d.high i (d.part i x) (d.part i y)

theorem first_symm (i : I) (x y : V) : d.first i x y ↔ d.first i y x := by
  have e : jointPieces d.piece x y = jointPieces d.piece y x := by
    ext j; simp [jointPieces, and_comm]
  simp only [first, e]

theorem eligible_swap (i : I) (A B : Finset V) (h : d.eligible i A B) : d.eligible i B A :=
  fun j hj hz hg => h j hj hz ⟨hg.2, hg.1⟩

theorem regular_swap (i : I) (A B : Finset V) (h : d.regular i A B) : d.regular i B A :=
  ⟨d.eligible_swap i A B h.1, fun hh => h.2 (irregular_swap G ρ B A hh)⟩

theorem dense_swap (i : I) (x y : V) (h : d.dense i x y) : d.dense i y x := by
  refine ⟨h.2.1, h.1, d.regular_swap i _ _ h.2.2.1, ?_⟩
  rw [crossDensity_swap G (d.part i y) (d.part i x)]
  exact h.2.2.2

def hardGraph : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ∃ i, d.first i x y ∧ d.dense i x y
  symm := by
    intro x y h
    obtain ⟨hG, i, hf, hd⟩ := h
    exact ⟨hG.symm, i, (d.first_symm i x y).mp hf, d.dense_swap i x y hd⟩
  loopless := by
    intro x h
    exact G.loopless x h.1

noncomputable def uncovered (x y : V) : ℝ := by
  classical exact if G.Adj x y ∧ ¬(jointPieces d.piece x y).Nonempty then 1 else 0

end Classes

end Classes

section Theorems

/-- Lemma 4.2 (regular refinement) in the form used by the revised proof. -/
def RegularRefinementTheorem : Prop :=
  ∀ (ρ : ℝ), 0 < ρ → ρ < 1/4 → ∀ (m₀ : ℕ), 1 ≤ m₀ →
    ∃ K : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (Q : Finpartition (univ : Finset V)), Q.parts.card ≤ m₀ →
      ∃ R : Finpartition (univ : Finset V), R ≤ Q ∧ R.parts.card ≤ K ∧
        (by classical exact ∑ e ∈ (R.parts ×ˢ R.parts).filter (fun e => irregularPair G ρ e.1 e.2), (e.1.card : ℝ)*e.2.card) ≤ ρ*(Fintype.card V : ℝ)^2

/-- Regular partitions of the ambient vertex set according to a piece family. -/
def AmbientRegularPartitionsTheorem : Prop :=
  ∀ (ρ ω : ℝ), 0 < ρ → ρ < 1/4 → 0 < ω → ∀ (r k : ℕ), 0 < k →
    ∃ K : ℕ, 0 < K ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (F : Finset (Finset V)) (D : ℕ), 0 < D →
      (∀ x, (F.filter fun P => x ∈ P).card ≤ r) → (∀ P ∈ F, P.card ≤ 2*D) →
      ∀ P ∈ F, ∃ R : Finpartition P,
        R.parts.card ≤ K ∧ (∀ A ∈ R.parts, A.card ≤ P.card/k+1) ∧
        (∀ A ∈ R.parts, ∀ Q ∈ F, ω*D < ((P ∩ Q).card : ℝ) → A ⊆ Q ∨ Disjoint A Q) ∧
        (by classical exact ∑ e ∈ (R.parts ×ˢ R.parts).filter (fun e => irregularPair G ρ e.1 e.2), (e.1.card : ℝ)*e.2.card) ≤ ρ*(P.card : ℝ)^2

/-- Lemma 4.1 (extracting dense pieces). -/
def DensePiecesTheorem : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
    (∀ x, G.degree x ≤ D) → ∀ (lam : ℝ), 0 < lam →
    let q := lam/8
    ∃ F : Finset (Finset V), PieceFamily G D q (lam*D^2) F ∧
      ∀ x : V, (F.filter fun P => x ∈ P).card ≤ ⌈1/q⌉₊

/-- The test-family and omission construction for the hard graph of `Classes`. -/
def TestsAndOmissionsTheorem : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D r K : ℕ) (ω ρ δ : ℝ)
    (d : Classes G D r K ω ρ δ I)
    (s η : ℝ) (h : ℕ), 0 < h → 0 < D → 1 ≤ s →
    0 ≤ ω → (r:ℝ)^2*ω ≤ 1 → 0 ≤ ρ → 8*r*√ρ ≤ δ → 0 ≤ δ → δ ≤ 1/4 →
    (∀ v, G.degree v ≤ D) →
    (maxCodegree G : ℝ) + 8*δ*D ≤ s →
    ((r*K)*((2^(∑ n ∈ range r, (2*r*h^2)^n))+(r+1)*(D/h)) : ℕ) ≤ η*(D:ℝ)/2 →
    ∃ U : V → Finset (Finset V),
      (∀ x, (U x).biUnion id = (by classical exact d.hardGraph.neighborFinset x)) ∧
      (∀ x, ∀ B ∈ U x, (B.card : ℝ) ≤ s) ∧
      (∀ x, ((U x).card : ℝ) ≤ 2*D/s + 1) ∧
      ∀ T : Finset V, T.card ≤ D → ∃ S : V → Finset V,
        (∀ x ∈ T, S x = ∅ ∨ S x ∈ U x) ∧
        (by classical exact ∀ z, ((T.filter (fun x => d.hardGraph.Adj x z ∧ z ∉ S x)).card : ℝ) ≤ η*D/2)

/-- The signed cut producing the `SignedDecomposition` from a test family. -/
def SignedCutTheorem : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D r K : ℕ) (ω ρ δ : ℝ)
    (d : Classes G D r K ω ρ δ I)
    (k R : ℕ) (b M η lam : ℝ) (U : V → Finset (Finset V)),
    0 ≤ ω → (r:ℝ)^2*ω ≤ 1 → 0 < ρ → ρ ≤ 1 → 8*r*√ρ ≤ δ →
    0 < δ → δ ≤ 1 → 4 ≤ M → 1/δ ≤ M →
    1+2*r ≤ D → (∀ x, G.degree x ≤ D) →
    (∀ X Y : Finset V, X.card ≤ D → Y.card ≤ D →
      (∑ x ∈ X, ∑ y ∈ Y, d.uncovered x y) ≤ lam*D^2) →
    2*r*√((ρ/δ+ρ+2*√ρ)/δ)+(r:ℝ)^2*ω/δ+lam ≤ η/2 →
    (∀ x, (U x).biUnion id = (by classical exact d.hardGraph.neighborFinset x)) →
    (∀ x, (U x).card ≤ R) →
    (∀ x B, B ∈ U x → (B.card:ℝ) ≤ (1-b)*k) →
    (∀ T : Finset V, T.card ≤ D → ∃ S : V → Finset V,
      (∀ x ∈ T, S x = ∅ ∨ S x ∈ U x) ∧
      (by classical exact ∀ z, ((T.filter (fun x => d.hardGraph.Adj x z ∧ z ∉ S x)).card:ℝ) ≤ η*D/2)) →
    0 ≤ η →
    Nonempty (SignedDecomposition G D k R b M η)

end Theorems

end ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux
