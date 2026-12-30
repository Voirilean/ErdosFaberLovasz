import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5

/-!
# Corrected Osthus-Staden interfaces for the approximate decomposition assembly

This file collects the corrected forms of the auxiliary statements of
Osthus-Staden (arXiv:1206.2810) that are needed for the assembly of
Theorem 1.1, together with the two corrected Section 5 interfaces
(`ConstructFix` for Sections 5.1--5.10 and `MergeFix` for Section 5.11).

Each Fixed statement below repairs a missing hypothesis that was identified by
machine refutation of the earlier interfaces:

* `Lemma42FixedStatement` adds `2 * alpha' <= 1 - alpha` to Lemma 4.2, so that
  the prescribed complement degrees `kappa - mplus` stay nonnegative without
  truncated natural subtraction;
* `Lemma34FixedStatement` adds the hierarchy condition `d + 2 * epsilon <= 2 * d'`
  to Lemma 3.4, which is needed for the degree bound on the reduced digraph;
* `Lemma311FixedStatement` adds `k <= m` and the hierarchy relations
  `100 * epsilon <= epsilon'`, `100 * epsilon <= d`, `l * epsilon <= epsilon'`
  to Lemma 3.11 (uniform refinements);
* `Lemma312FixedStatement` adds `k <= m`, `k' <= m'` and the hierarchy
  relations `100 * epsilon_i <= epsilon'`, `l * epsilon_i <= epsilon'` to
  Lemma 3.12 (close refinements);
* `Lemma45GeneralFixedStatement` adds `J.Nonempty` and
  `forall i, Vc i subseteq incidentVerts F` to the general merging lemma 4.5.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5

/-- **Lemma 4.2 of Osthus-Staden (fixed)**: a superregular pair contains a
spanning bipartite subgraph with prescribed degrees close to `(1 - alpha) beta n`,
under the additional regime condition `2 * alpha' <= 1 - alpha`. -/
def Lemma42FixedStatement : Prop :=
  ∀ ε β α' α : ℝ,
    0 < ε → ε < 1 → 0 < β → β < 1 → 0 < α' → α' < 1 → 0 < α → α < 1 →
    100 * ε ≤ β → 100 * β ≤ α' → 100 * α' ≤ α → 2 * α' ≤ 1 - α →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ (A B : Finset V) (D : Finset (V × V)),
    A.card = n → B.card = n → Disjoint A B →
    (∀ a ∈ D, a.1 ∈ A ∧ a.2 ∈ B) →
    IsSuperregular ε (β + ε) D A B →
  ∀ (κ : ℕ), |(κ : ℝ) - (1 - α) * β * (n : ℝ)| ≤ 1 →
  ∀ (mplus : A → ℕ) (mminus : B → ℕ),
    (∀ a : A, (mplus a : ℝ) ≤ α' * β * (n : ℝ)) →
    (∀ b : B, (mminus b : ℝ) ≤ α' * β * (n : ℝ)) →
    (∑ a : A, mplus a = ∑ b : B, mminus b) →
    ∃ H : Finset (V × V), H ⊆ D ∧
      (∀ a : A, dOut H (a : V) = κ - mplus a) ∧
      (∀ b : B, dIn H (b : V) = κ - mminus b)

/-- **Lemma 3.4 of Osthus-Staden (fixed)**: degree bounds on the reduced digraph
and reduced multidigraphs, with the missing hierarchy condition
`d + 2 * epsilon <= 2 * d'`. -/
def Lemma34FixedStatement : Prop :=
  ∀ ε β d d' c1 c2 : ℝ,
    0 < ε → ε < 1 → 0 < β → β < 1 → 0 < d → d ≤ d' → d' < 1 →
    0 < c1 → c1 ≤ c2 → c2 < 1 →
    ε ≤ β → β ≤ d → d' ≤ c1 / 4 → c2 + 2 * ε ≤ 1 →
    100 * ε ≤ β → β + 2 * ε ≤ d → d + 2 * ε ≤ 2 * d' →
  ∃ M0 n0 : ℕ, 1 ≤ M0 ∧ 3 ≤ n0 ∧
  ∀ M' : ℕ, M0 ≤ M' →
  ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (L m : ℕ) (P : EqualPartition V L m) (G G' : Finset (V × V)),
    M' ≤ L →
    (P.exc.card : ℝ) ≤ ε * (n : ℝ) →
    G' ⊆ G →
    (∀ v : V,
      c1 * (n : ℝ) ≤ (dOut G v : ℝ) ∧ c1 * (n : ℝ) ≤ (dIn G v : ℝ)) →
    (∀ v : V,
      (dOut G v : ℝ) ≤ c2 * (n : ℝ) ∧ (dIn G v : ℝ) ≤ c2 * (n : ℝ)) →
    (∀ v : V,
      (dOut G v : ℝ) - (d + ε) * (n : ℝ) < (dOut G' v : ℝ) ∧
      (dIn G v : ℝ) - (d + ε) * (n : ℝ) < (dIn G' v : ℝ)) →
    (∀ i : Fin L, ∀ a ∈ G', a.1 ∈ P.cl i → a.2 ∈ P.cl i → False) →
    (∀ i j : Fin L, i ≠ j →
      IsEpsRegular ε G' (P.cl i) (P.cl j) ∧
        (pairDensity G' (P.cl i) (P.cl j) = 0 ∨
          d ≤ pairDensity G' (P.cl i) (P.cl j))) →
    (∀ i : Fin L,
      (c1 - 3 * d') * (L : ℝ) ≤
        (dOut (reducedHighGraph ε d' P G') i : ℝ) ∧
      (c1 - 3 * d') * (L : ℝ) ≤
        (dIn (reducedHighGraph ε d' P G') i : ℝ)) ∧
    (∀ i : Fin L,
      (c1 - 4 * d') * ((L : ℝ) / β) ≤
        (mdOut (reducedMultiOf ε β d' P G') i : ℝ) ∧
      (c1 - 4 * d') * ((L : ℝ) / β) ≤
        (mdIn (reducedMultiOf ε β d' P G') i : ℝ)) ∧
    (∀ i : Fin L,
      (mdOut (reducedMultiOf ε β d' P G') i : ℝ) ≤
        (c2 + 2 * ε) * ((L : ℝ) / β) ∧
      (mdIn (reducedMultiOf ε β d' P G') i : ℝ) ≤
        (c2 + 2 * ε) * ((L : ℝ) / β)) ∧
    (∀ i : Fin L,
      (c1 - 4 * d) * ((L : ℝ) / β) ≤
        (mdOut (reducedMultiOf ε β d P G') i : ℝ) ∧
      (c1 - 4 * d) * ((L : ℝ) / β) ≤
        (mdIn (reducedMultiOf ε β d P G') i : ℝ)) ∧
    (∀ i : Fin L,
      (mdOut (reducedMultiOf ε β d P G') i : ℝ) ≤
        (c2 + 2 * ε) * ((L : ℝ) / β) ∧
      (mdIn (reducedMultiOf ε β d P G') i : ℝ) ≤
        (c2 + 2 * ε) * ((L : ℝ) / β))

/-- **Lemma 3.11 of Osthus-Staden (fixed)**: existence of an
`epsilon`-uniform `l`-refinement with respect to a finite family of digraphs,
with the regime conditions `k <= m` and `epsilon` much smaller than
`epsilon', d, 1/l`. -/
def Lemma311FixedStatement : Prop :=
  ∀ (ε ε' d : ℝ) (ℓ t : ℕ),
    0 < ε → ε < 1 → 0 < ε' → ε' < 1 → 0 ≤ d → d ≤ 1 →
    1 ≤ ℓ → ε ≤ ε' → 100 * ε ≤ ε' → 100 * ε ≤ d → (ℓ : ℝ) * ε ≤ ε' →
  ∃ m0 k0 : ℕ, 3 ≤ m0 ∧ 1 ≤ k0 ∧
  ∀ k m : ℕ, k0 ≤ k → m0 ≤ m → k ≤ m →
  ℓ ∣ m →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V ≤ 2 * k * m →
  ∀ (P : EqualPartition V k m) (Gs : Fin t → Finset (V × V)),
    ∃ P' : EqualPartition V (k * ℓ) (m / ℓ),
      IsUniformRefinementFamily ε ℓ t P P' Gs ∧
      (∀ (j : Fin t) (i w : Fin k) (i' w' : Fin (k * ℓ)),
        P'.cl i' ⊆ P.cl i → P'.cl w' ⊆ P.cl w →
        (IsSuperregular ε d (Gs j) (P.cl i) (P.cl w) →
          IsSuperregular ε' d (Gs j) (P'.cl i') (P'.cl w')) ∧
        (IsEpsDRegular ε d (Gs j) (P.cl i) (P.cl w) →
          IsEpsDRegular ε' d (Gs j) (P'.cl i') (P'.cl w')))

/-- **Lemma 3.12 of Osthus-Staden (fixed)**: an `epsilon'`-uniform
`l`-refinement of `R` which is `epsilon'`-close to `P'`, with the regime
conditions `k <= m`, `k' <= m'` and `epsilon_1, epsilon_2` much smaller than
`epsilon', 1/l`. -/
def Lemma312FixedStatement : Prop :=
  ∀ (ε1 ε2 ε' d : ℝ) (ℓ : ℕ),
    0 < ε1 → ε1 < 1 → 0 < ε2 → ε2 < 1 → 0 < ε' → ε' < 1 →
    ε1 ≤ ε' → ε2 ≤ ε' → 100 * ε1 ≤ ε' → 100 * ε2 ≤ ε' → (ℓ : ℝ) * ε1 ≤ ε' → (ℓ : ℝ) * ε2 ≤ ε' → 0 ≤ d → d ≤ 1 → 1 ≤ ℓ →
  ∃ m0 k0 : ℕ, 3 ≤ m0 ∧ 1 ≤ k0 ∧
  ∀ k m m' k' : ℕ, k0 ≤ k → m0 ≤ m → k ≤ m → k' ≤ m' →
  ℓ ∣ m → ℓ ∣ m' →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V ≤ 2 * k * m →
  ∀ (G : Finset (V × V))
    (P : EqualPartition V k m) (P' : EqualPartition V (k * ℓ) (m / ℓ))
    (R : EqualPartition V k' m'),
    IsUniformRefinementFamily ε1 ℓ 1 P P' (fun _ => G) →
    IsEpsClose ε2 P R →
    ∃ R' : EqualPartition V (k' * ℓ) (m' / ℓ),
      IsUniformRefinementFamily ε' ℓ 1 R R' (fun _ => G) ∧
      IsEpsClose ε' P' R'

/-- **Lemma 4.5 of Osthus-Staden, general form (fixed)**: merging 1-factors in
blown-up cycles, with the hypotheses `J.Nonempty` and
`forall i, Vc i subseteq incidentVerts F`. -/
def Lemma45GeneralFixedStatement : Prop :=
  ∀ (ε d : ℝ),
    0 < ε → ε < 1 → 0 < d → d < 1 → 100 * ε ≤ d →
  ∃ m0 : ℕ, 3 ≤ m0 ∧ ∀ m : ℕ, m0 ≤ m →
  ∀ {V : Type} [Fintype V] [DecidableEq V],
  ∀ (k : ℕ) (hk : 0 < k) (_hk3 : 3 ≤ k) (Vc : Fin k → Finset V),
    (∀ i : Fin k, (Vc i).card = m) →
    (∀ i j : Fin k, i ≠ j → Disjoint (Vc i) (Vc j)) →
  ∀ (J : Finset (Fin k)) (G F : Finset (V × V)),
    J.Nonempty →
    (∀ i : Fin k, Vc i ⊆ incidentVerts F) →
    (∀ i ∈ J, IsSuperregular ε d G (Vc i) (Vc (cycSucc hk i))) →
    IsOneFactorOnSupport F →
    (∀ i ∈ J, IsPerfectMatchingBetween F (Vc i) (Vc (cycSucc hk i))) →
    (∀ v ∈ incidentVerts F, ∃ u : V,
      Relation.ReflTransGen (fun x y => (x, y) ∈ F) v u ∧
        ∃ i ∈ J, u ∈ Vc i) →
    (∀ i j : Fin k, i ∈ J → j ∈ J →
      (∀ l : Fin k,
        cycDist k (cycSucc hk i) l < cycDist k (cycSucc hk i) j → l ∉ J) →
      HasWindingPath hk Vc F (Vc (cycSucc hk i)) (Vc j)) →
    ∃ C : Finset (V × V),
      IsDirHamiltonCycleOn (F ∪ G) C (incidentVerts F) ∧
      C ⊆ F ∪ G ∧
      (∀ a ∈ C,
        (∃ i ∈ J, a.1 ∈ Vc i ∧ a.2 ∈ Vc (cycSucc hk i)) ∨ a ∈ F) ∧
      (∀ i ∈ J,
        IsPerfectMatchingBetween
          (C.filter (fun a => a.1 ∈ Vc i ∧ a.2 ∈ Vc (cycSucc hk i)))
          (Vc i) (Vc (cycSucc hk i))) ∧
      (∀ i ∈ J, ∀ a ∈ C, a.1 ∈ Vc i → a.2 ∈ Vc (cycSucc hk i) → a ∈ G)

/-- Corrected Section 4.1--4.2 flow and 1-factorization kit. -/
def FlowKitFix : Prop :=
  Lemma41Statement ∧ Lemma42FixedStatement ∧ Proposition43FixedStatement

/-- Corrected Section 3--4 auxiliary toolkit for the Section 5 assembly. -/
def AuxKitFix : Prop :=
  Lemma34FixedStatement ∧ (Lemma311FixedStatement ∧ Lemma312FixedStatement) ∧
    Lemma44Statement ∧ ProbToolsStatement

/-- **Sections 5.1--5.10 of Osthus-Staden** with the corrected kits: every
valid input digraph has a ready certificate `ReadyCert D r eta`. -/
def ConstructFix : Prop :=
  RegularityKitFixed → FlowKitFix → MergeKit → AuxKitFix →
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V),
    IsLooplessDigraph D → IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
  Nonempty (ReadyCert D r η)

/-- **Section 5.11 of Osthus-Staden**: a ready certificate yields
`(1 - eta) r` edge-disjoint directed Hamilton cycles in `D`. -/
def MergeFix : Prop :=
  Lemma45GeneralFixedStatement →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
    IsLooplessDigraph D →
    ∀ c : ReadyCert D r η,
    ∃ k : ℕ, (1 - η) * (r : ℝ) ≤ (k : ℝ) ∧ k ≤ r ∧
      ∃ C : Fin k → Finset (V × V),
        (∀ i, IsDirHamiltonCycle D (C i)) ∧
        (∀ i j, i ≠ j → Disjoint (C i) (C j))

end ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux
