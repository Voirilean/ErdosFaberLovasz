import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
import ErdosFaberLovasz.Specs.Thm39AbsorbTauCoreStepsAux

/-!
# Auxiliary contracts for the split of the Section 9 chord-absorber step

This file isolates the interface between the parts of the chord-absorber step
`ErdosFaberLovasz.Specs.Thm39AbsorbChordAux.ChordCoreStatement`
(Kühn--Osthus, arXiv:1202.6219, Section 9, Lemmas 9.2--9.7).

* `FineChordSetup` is the bookkeeping output of Lemmas 9.2--9.3: a near-equal
  partition of every cluster of `Vc` into `ℓ0` subclusters — no divisibility of
  the cluster size `m` by `ℓ0` is assumed, the parts have sizes `m / ℓ0` or
  `m / ℓ0 + 1` — together with the induced assignment of the `ℓ0` visits of the
  universal walk `U` to the subclusters, such that every step of the subcluster
  walk is an `(ε₁, d₁)`-regular pair of `D`.

* `FullException`, `StylePartition`, `ExceptionalPathSystem` and
  `ExceptionalFactor` spell out the exceptional-factor formalism of
  Kühn--Osthus §7.3 in the `Basic`-free language of `V`: an exceptional
  sequence is a matching of `V0`-incident arcs covering every exceptional vertex
  once in and once out; an exceptional factor is the arc-disjoint union of
  complete exceptional path systems, one for every (interval, style) pair.

* `ChordAbsorberCert` is the chord-absorber certificate of Lemmas 9.3--9.4: a
  regular absorber `A ⊆ D` of degree `ra ≤ (δ0 / 4) n` decomposed into the
  cycle blow-up `Ac`, the universal-walk blow-up `Au` and the exceptional part
  `Ae`, together with `r3` exceptional factors with `q` complete exceptional
  sequences each and `r3 * q = ra`.

The card `..._CHORD_STEP` is split into two flat children:
`..._CHORD_STEP_CABS` proves `ChordAbsorberStatement` (construction, Lemmas
9.2--9.4 and §7.3) and `..._CHORD_STEP_ABS` proves
`ChordAbsorberStatement → ChordCoreStatement` (absorption, Lemmas 9.5--9.7).
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbTauCoreStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The cyclic successor on `Fin N`. -/
def nextIdx (N : ℕ) (hN : 0 < N) (k : Fin N) : Fin N :=
  ⟨(k.1 + 1) % N, Nat.mod_lt _ hN⟩

/-- A near-equal partition of every cluster `Vc i` into `ℓ0` subclusters together
with the assignment of the `ℓ0` visits of the universal walk `U` to the
subclusters. -/
structure FineSubclusterWalk {L m ℓ0 : ℕ} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {ν' : ℝ} {hL : 0 < L}
    (U : IsUniversalWalk hL R ν' ℓ0) where
  /-- The subclusters of the clusters. -/
  sub : Fin L → Fin ℓ0 → Finset V
  sub_subset : ∀ i a, sub i a ⊆ Vc i
  sub_disj : ∀ i : Fin L, ∀ a b : Fin ℓ0, a ≠ b → Disjoint (sub i a) (sub i b)
  sub_cover : ∀ i : Fin L, Finset.univ.biUnion (fun a => sub i a) = Vc i
  sub_size : ∀ i : Fin L, ∀ a : Fin ℓ0,
    (sub i a).card = m / ℓ0 ∨ (sub i a).card = m / ℓ0 + 1
  /-- The subcluster visited at the `k`-th step of `U`. -/
  visit : Fin (ℓ0 * L) → Fin L × Fin ℓ0
  visit_trace : ∀ k, (visit k).1 = U.trace k
  visit_bij : ∀ i : Fin L, ∀ a : Fin ℓ0, ∃! k : Fin (ℓ0 * L), visit k = (i, a)

/-- The fine (subcluster) setup of the chord-absorbing step: the subcluster walk
of `FineSubclusterWalk` whose consecutive pairs are `(ε₁, d₁)`-regular in `D`. -/
structure FineChordSetup (D : Finset (V × V)) {L m ℓ0 : ℕ} {V0 : Finset V}
    {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)} {ν' : ℝ} {hL : 0 < L}
    (U : IsUniversalWalk hL R ν' ℓ0) where
  walk : FineSubclusterWalk (m := m) (V0 := V0) (Vc := Vc) U
  eps₁ : ℝ
  d₁ : ℝ
  heps₁0 : 0 < eps₁
  heps₁1 : eps₁ < 1
  hd₁0 : 0 < d₁
  hd₁1 : d₁ < 1
  walk_reg : ∀ k : Fin (ℓ0 * L),
    IsEpsDRegular eps₁ d₁ D
      (walk.sub (walk.visit k).1 (walk.visit k).2)
      (walk.sub (walk.visit (nextIdx (ℓ0 * L) U.hN k)).1
                (walk.visit (nextIdx (ℓ0 * L) U.hN k)).2)

/-- A complete exceptional sequence: a matching of `V0`-incident arcs covering
every vertex of `V0` exactly once as a tail and once as a head. -/
structure FullException (V0 : Finset V) (E : Finset (V × V)) : Prop where
  incident : ∀ a ∈ E, a.1 ∈ V0 ∨ a.2 ∈ V0
  cross : ∀ a ∈ E, ¬ (a.1 ∈ V0 ∧ a.2 ∈ V0)
  out_one : ∀ x ∈ V0, (E.filter (fun a => a.1 = x)).card = 1
  in_one : ∀ x ∈ V0, (E.filter (fun a => a.2 = x)).card = 1
  tails_inj : ∀ a ∈ E, ∀ b ∈ E, a.1 = b.1 → a = b
  heads_inj : ∀ a ∈ E, ∀ b ∈ E, a.2 = b.2 → a = b

/-- A near-equal refinement of the clusters into `K` style classes. -/
structure StylePartition {L m K : ℕ} (Vc : Fin L → Finset V) where
  style : Fin L → Fin K → Finset V
  subset : ∀ i b, style i b ⊆ Vc i
  disj : ∀ i : Fin L, ∀ b b' : Fin K, b ≠ b' → Disjoint (style i b) (style i b')
  cover : ∀ i : Fin L, Finset.univ.biUnion (fun b => style i b) = Vc i
  size : ∀ i : Fin L, ∀ b : Fin K,
    (style i b).card = m / K ∨ (style i b).card = m / K + 1

/-- A complete exceptional path system of style `b` spanning the interval `I`:
a complete exceptional sequence whose `V \ V0` endpoints are exactly the
style-`b` subclusters of the clusters in `I`. -/
structure ExceptionalPathSystem {L m K : ℕ} {V0 : Finset V} {Vc : Fin L → Finset V}
    (sty : StylePartition (m := m) (K := K) Vc) (I : Finset (Fin L)) (b : Fin K)
    (E : Finset (V × V)) : Prop where
  ex : FullException V0 E
  vertexset : ∀ v : V, v ∉ V0 →
    ((∃ a ∈ E, a.1 = v) ∨ (∃ a ∈ E, a.2 = v)) ↔ ∃ i ∈ I, v ∈ sty.style i b

/-- An exceptional factor with `f` intervals and `K` styles: on every interval of
the interval map `iv` it is the arc-disjoint union of `K` complete exceptional
path systems, one of each style. -/
structure ExceptionalFactor {L m K f : ℕ} {V0 : Finset V} {Vc : Fin L → Finset V}
    (sty : StylePartition (m := m) (K := K) Vc) (iv : Fin L → Fin f)
    (E : Finset (V × V)) where
  parts : Fin f → Fin K → Finset (V × V)
  part_sys : ∀ t b, ExceptionalPathSystem (m := m) (V0 := V0) sty
    (Finset.univ.filter (fun i => iv i = t)) b (parts t b)
  cover : E = Finset.univ.biUnion (fun tb : Fin f × Fin K => parts tb.1 tb.2)
  disj : ∀ tb tb' : Fin f × Fin K, tb ≠ tb' →
    Disjoint (parts tb.1 tb.2) (parts tb'.1 tb'.2)

/-- The chord-absorber certificate: the construction of Kühn--Osthus
Lemmas 9.2--9.4 on the raw superregular blow-up setup (without enlarging `V0`
and without any divisibility assumption on `m`), packaged around a regular
absorber `A ⊆ D` of degree `ra ≤ (δ0 / 4) n`. -/
structure ChordAbsorberCert (D : Finset (V × V)) {L m ℓ0 : ℕ} {V0 : Finset V}
    {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)} {ν' : ℝ} {hL : 0 < L}
    (U : IsUniversalWalk hL R ν' ℓ0) (n : ℕ) (δ0 : ℝ)
    (A : Finset (V × V)) (ra : ℕ) where
  A_sub : A ⊆ D
  A_reg : IsDigraphRegular A ra
  A_le : (ra : ℝ) ≤ (δ0 / 4) * (n : ℝ)
  /-- the fine subcluster walk of Lemmas 9.2--9.3 -/
  fine : FineChordSetup (m := m) (V0 := V0) (Vc := Vc) D U
  /-- (CA1) the cycle blow-up part `B(C)` -/
  Ac : Finset (V × V)
  /-- (CA2) the universal-walk blow-up part `B(U')` -/
  Au : Finset (V × V)
  /-- (CA3) the exceptional part `CAexc` -/
  Ae : Finset (V × V)
  rc : ℕ
  ru : ℕ
  re : ℕ
  A_eq : A = Ac ∪ Au ∪ Ae
  Ac_disj_Au : Disjoint Ac Au
  Ac_disj_Ae : Disjoint Ac Ae
  Au_disj_Ae : Disjoint Au Ae
  Ac_sub : Ac ⊆ D
  Ac_noV0 : ∀ a ∈ Ac, a.1 ∉ V0 ∧ a.2 ∉ V0
  Ac_cycle : ∀ a ∈ Ac, ∃ i : Fin L, a.1 ∈ Vc i ∧ a.2 ∈ Vc (cycSucc hL i)
  Ac_reg : ∀ v : V, v ∉ V0 → dOut Ac v = rc ∧ dIn Ac v = rc
  Au_sub : Au ⊆ D
  Au_noV0 : ∀ a ∈ Au, a.1 ∉ V0 ∧ a.2 ∉ V0
  Au_walk : ∀ a ∈ Au, ∃ k : Fin (ℓ0 * L),
    a.1 ∈ fine.walk.sub (fine.walk.visit k).1 (fine.walk.visit k).2 ∧
    a.2 ∈ fine.walk.sub (fine.walk.visit (nextIdx (ℓ0 * L) U.hN k)).1
                       (fine.walk.visit (nextIdx (ℓ0 * L) U.hN k)).2
  Au_reg : ∀ v : V, v ∉ V0 → dOut Au v = ru ∧ dIn Au v = ru
  Ae_sub : Ae ⊆ D
  Ae_incident : ∀ a ∈ Ae, a.1 ∈ V0 ∨ a.2 ∈ V0
  Ae_regV0 : ∀ x ∈ V0, dOut Ae x = ra ∧ dIn Ae x = ra
  Ae_reg : ∀ v : V, v ∉ V0 → dOut Ae v = re ∧ dIn Ae v = re
  deg_sum : ra = rc + ru + re
  /-- the number of styles and the number of intervals of the refinement -/
  K : ℕ
  f : ℕ
  /-- the number of exceptional factors and the number of complete exceptional
  path systems per factor -/
  r3 : ℕ
  q : ℕ
  hK0 : 0 < K
  hf0 : 0 < f
  hr30 : 0 < r3
  hq0 : 0 < q
  styles : StylePartition (m := m) (K := K) Vc
  iv : Fin L → Fin f
  EF : Fin r3 → Finset (V × V)
  EF_sub : ∀ j, EF j ⊆ Ae
  EF_disj : ∀ i j, i ≠ j → Disjoint (EF i) (EF j)
  EF_factor : ∀ j, ExceptionalFactor (m := m) (V0 := V0) styles iv (EF j)
  hdeg_exc : r3 * q = ra

/-- **Bookkeeping step (Kühn--Osthus Lemmas 9.2--9.3)**: for every universal
walk `U` with parameter `ℓ0 ≥ 144 / ν²` the clusters admit a near-equal
subcluster partition supporting the subcluster walk of `U` (no divisibility of
`m` by `ℓ0` is assumed). -/
def ChordFineSetupStatement : Prop :=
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
  ∀ V0 : Finset V, ∀ L m : ℕ, ∀ Vc : Fin L → Finset V,
    ∀ R : Finset (Fin L × Fin L),
  ∀ hL0 : L0 ≤ L, L ≤ L1 →
    IsSuperregularBlowupSetup α ν τ ε d L m (by omega) D V0 Vc R →
    (4 : ℝ) * (L : ℝ) ≤ (m : ℝ) →
    (δ0 / 2) * (n : ℝ) < (r : ℝ) →
  ∃ ℓ0 : ℕ, (144 / ν ^ 2 : ℝ) ≤ (ℓ0 : ℝ) ∧
  ∀ U : IsUniversalWalk (by omega : 0 < L) R (ν / 2) ℓ0,
    Nonempty (FineChordSetup (m := m) (V0 := V0) (Vc := Vc) D U)

/-- **Chord-absorber construction (Kühn--Osthus Lemmas 9.2--9.4 and §7.3)**: for
every admissible instance and every universal walk `U` there is a regular
absorber `A ⊆ D` of degree `ra ≤ (δ0 / 4) n` carrying the certificate
`ChordAbsorberCert`. -/
def ChordAbsorberStatement : Prop :=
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
  ∀ V0 : Finset V, ∀ L m : ℕ, ∀ Vc : Fin L → Finset V,
    ∀ R : Finset (Fin L × Fin L),
  ∀ hL0 : L0 ≤ L, L ≤ L1 →
    IsSuperregularBlowupSetup α ν τ ε d L m (by omega) D V0 Vc R →
    (4 : ℝ) * (L : ℝ) ≤ (m : ℝ) →
    (δ0 / 2) * (n : ℝ) < (r : ℝ) →
  ∃ ℓ0 : ℕ, (144 / ν ^ 2 : ℝ) ≤ (ℓ0 : ℝ) ∧
  ∀ U : IsUniversalWalk (by omega : 0 < L) R (ν / 2) ℓ0,
    ∃ A : Finset (V × V), ∃ ra : ℕ,
      Nonempty (ChordAbsorberCert (m := m) (V0 := V0) (Vc := Vc) D U n δ0 A ra)

end ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
