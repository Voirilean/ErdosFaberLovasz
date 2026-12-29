import Mathlib
import ErdosFaberLovasz.Specs.Thm39MergeT46Aux

/-!
# Auxiliary contracts for `ConnectedFactorStatement`

Shared specifications for splitting
`EXT11_S9_C96_T95_REG_T39_DIR_APPROX_MERGE_T46_FAC` (`ConnectedFactorStatement`)
into four independent proof-carrying subcards:

* `ReducedFactorAndShiftStatement`: 1-factor `σ` and short `σ`-shifted walks in
  the reduced digraph `R`;
* `SuperregTrimStatement`: trimming `ε`-regular pairs along `σ` to equal-size
  `(10ε, d_pair i)`-superregular pairs `(V' i, V' (σ i))`;
* `PathAbsorbBalanceStatement`: path absorption of exceptional and trimmed
  vertices plus balancing into `(A i, B i)` preserving superregularity,
  regularity/min-degree, complementary `0/1` degrees, and connectivity;
* `RegularHallMatchingStatement`: Hall perfect matching in a regular pair with
  linear minimum degree.
-/

namespace ErdosFaberLovasz.Specs.Thm39MergeT46FacAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-- **1-factor and short `σ`-shifted walks in the reduced digraph**:
any loopless robust `(ν/4, 3τ)`-outexpander `R` on `Fin L` (`L ≥ 2`) with
minimum semidegree at least `(α/2) L` admits a 1-factor `σ : Equiv.Perm (Fin L)`
such that avoiding any `Bad` of size `≤ (ν/8) L`, every `a, b ∉ Bad` are joined
by a `Nodup` `σ`-shifted walk of length `≤ ⌈8/ν⌉ + 3`. -/
def ReducedFactorAndShiftStatement : Prop :=
  ∀ α ν τ : ℝ,
    0 < α → α < 1 → 0 < ν → ν ≤ τ → 100 * τ ≤ α →
  ∀ (L : ℕ), 2 ≤ L →
  ∀ (R : Finset (Fin L × Fin L)),
    IsLooplessDigraph R →
    IsRobustOutExpander (ν / 4) (3 * τ) R →
    (∀ i : Fin L, (α / 2) * (L : ℝ) ≤ (dOut R i : ℝ) ∧
                  (α / 2) * (L : ℝ) ≤ (dIn R i : ℝ)) →
    ∃ σ : Equiv.Perm (Fin L),
      (∀ i : Fin L, (i, σ i) ∈ R) ∧
      (∀ (Bad : Finset (Fin L)),
        (Bad.card : ℝ) ≤ (ν / 8) * (L : ℝ) →
        ∀ a b : Fin L, a ∉ Bad → b ∉ Bad →
          ∃ w : List (Fin L),
            w.Nodup ∧
            w.head? = some a ∧
            w.getLast? = some b ∧
            w.length ≤ Nat.ceil (8 / ν) + 3 ∧
            (∀ x ∈ w, x ∉ Bad) ∧
            w.Chain' (fun u v => (σ u, v) ∈ R))

/-- **Superregular trimming along a cluster 1-factor**:
trim at most `5 ε m` vertices per cluster `P.cl i` to obtain equal-size
subsets `V' i ⊆ P.cl i` (`|V' i| = m' ≥ (1 - 5ε) m`) such that every
`(V' i, V' (σ i))` is `(10ε, d_pair i)`-superregular with `d ≤ d_pair i ≤ 1`. -/
def SuperregTrimStatement : Prop :=
  ∀ ε d : ℝ, 0 < ε → ε < 1 → 0 < d → 100 * ε ≤ d →
  ∃ m_trim : ℕ, 3 ≤ m_trim ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G' : Finset (V × V)) (L m : ℕ) (P : EqualPartition V L m)
    (σ : Equiv.Perm (Fin L)),
    m_trim ≤ m →
    (∀ i : Fin L, σ i ≠ i) →
    (∀ i : Fin L,
      IsEpsRegular ε G' (P.cl i) (P.cl (σ i)) ∧
      d ≤ pairDensity G' (P.cl i) (P.cl (σ i))) →
    ∃ (m' : ℕ) (V' : Fin L → Finset V) (d_pair : Fin L → ℝ),
      (1 - 5 * ε) * (m : ℝ) ≤ (m' : ℝ) ∧ m' ≤ m ∧
      (∀ i : Fin L, V' i ⊆ P.cl i) ∧
      (∀ i : Fin L, (V' i).card = m') ∧
      (∀ i : Fin L, d ≤ d_pair i ∧ d_pair i ≤ 1) ∧
      (∀ i : Fin L, IsSuperregular (10 * ε) (d_pair i) G' (V' i) (V' (σ i)))

/-- **Path absorption, cluster balancing, and connectivity**:
given the reduced 1-factor `σ`, short `σ`-shifted walks, and superregular pairs
`(V' i, V' (σ i))`, construct a loopless path-absorbing subdigraph `F_path ⊆ G`
and balanced subsets `A i ⊆ V' i`, `B i ⊆ V' (σ i)` preserving superregularity,
`(2ε)`-regularity with `d_pair i / 2` density and `d_pair i / 4` min-degree,
complementary `0/1` degrees in `F_path`, and connectivity across `(A i, B i)`. -/
def PathAbsorbBalanceStatement : Prop :=
  ∀ α ν d ε ε_out : ℝ,
    0 < α → α < 1 → 0 < ν →
    0 < d → d ≤ α / 100 → 20 * d ≤ ν →
    0 < ε → ε < 1 → 200 * ε ≤ ν ^ 2 → 100 * ε ≤ d →
    0 < ε_out → ε_out < 1 → 10 ^ 6 * ε ≤ ν ^ 2 * ε_out ^ 2 →
  ∀ M' M m0 : ℕ, 1 ≤ M' → M' ≤ M → 3 ≤ m0 →
  ∃ n_path : ℕ, 3 ≤ n_path ∧ ∀ n : ℕ, n_path ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (G G' : Finset (V × V)) (L m m' : ℕ) (P : EqualPartition V L m)
    (σ : Equiv.Perm (Fin L)) (V' : Fin L → Finset V) (d_pair : Fin L → ℝ),
    IsLooplessDigraph G →
    (∀ v : V, α * (n : ℝ) ≤ (dOut G v : ℝ) ∧ α * (n : ℝ) ≤ (dIn G v : ℝ)) →
    M' ≤ L → L ≤ M →
    (P.exc.card : ℝ) ≤ ε * (n : ℝ) →
    G' ⊆ G →
    (∀ i : Fin L, σ i ≠ i) →
    (∀ i : Fin L, (i, σ i) ∈ reducedHighGraph ε d P G') →
    (∀ (Bad : Finset (Fin L)),
      (Bad.card : ℝ) ≤ (ν / 8) * (L : ℝ) →
      ∀ a b : Fin L, a ∉ Bad → b ∉ Bad →
        ∃ w : List (Fin L),
          w.Nodup ∧
          w.head? = some a ∧
          w.getLast? = some b ∧
          w.length ≤ Nat.ceil (8 / ν) + 3 ∧
          (∀ x ∈ w, x ∉ Bad) ∧
          w.Chain' (fun u v => (σ u, v) ∈ reducedHighGraph ε d P G')) →
    (1 - 5 * ε) * (m : ℝ) ≤ (m' : ℝ) → m' ≤ m →
    (∀ i : Fin L, V' i ⊆ P.cl i) →
    (∀ i : Fin L, (V' i).card = m') →
    (∀ i : Fin L, d ≤ d_pair i ∧ d_pair i ≤ 1) →
    (∀ i : Fin L, IsSuperregular (10 * ε) (d_pair i) G' (V' i) (V' (σ i))) →
    ∃ (F_path : Finset (V × V)) (A B : Fin L → Finset V),
      F_path ⊆ G ∧
      IsLooplessDigraph F_path ∧
      (∀ i : Fin L, A i ⊆ V' i) ∧
      (∀ i : Fin L, B i ⊆ V' (σ i)) ∧
      (∀ i : Fin L, m0 ≤ (A i).card ∧ (A i).card = (B i).card) ∧
      (∀ i : Fin L, IsSuperregular ε_out (d_pair i) G' (A i) (B i)) ∧
      (∀ i : Fin L,
        IsEpsRegular (2 * ε) G' (A i) (B i) ∧
        d_pair i / 2 ≤ pairDensity G' (A i) (B i)) ∧
      (∀ i : Fin L,
        (∀ a ∈ A i, (d_pair i / 4) * ((B i).card : ℝ) ≤ (pairArcCard G' {a} (B i) : ℝ)) ∧
        (∀ b ∈ B i, (d_pair i / 4) * ((A i).card : ℝ) ≤ (pairArcCard G' (A i) {b} : ℝ))) ∧
      (∀ v : V, dOut F_path v = if (∃ i : Fin L, v ∈ A i) then 0 else 1) ∧
      (∀ v : V, dIn F_path v = if (∃ i : Fin L, v ∈ B i) then 0 else 1) ∧
      (∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
        (∀ u v : V, (u, v) ∈ F_path → (u ∈ U ↔ v ∈ U)) →
        (∀ i : Fin L, (A i ∩ U).Nonempty → (A i \ U).Nonempty → False) →
        (∀ i : Fin L, ∀ a ∈ A i, ∀ b ∈ B i, a ∈ U → b ∈ U) →
        False)

/-- **Hall perfect matching in a regular pair with linear minimum degree**:
an `ε`-regular bipartite pair `(A, B)` of equal size with density `≥ d/2`,
minimum degree `≥ (d/4)|B|` from `A` and `≥ (d/4)|A|` from `B`, and `8ε ≤ d`,
contains a perfect matching `M ⊆ G'` between `A` and `B`. -/
def RegularHallMatchingStatement : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (ε d : ℝ) (G' : Finset (V × V)) (A B : Finset V),
    0 < ε → 0 < d → 8 * ε ≤ d →
    Disjoint A B →
    A.card = B.card →
    IsEpsRegular ε G' A B →
    d / 2 ≤ pairDensity G' A B →
    (∀ a ∈ A, (d / 4) * (B.card : ℝ) ≤ (pairArcCard G' {a} B : ℝ)) →
    (∀ b ∈ B, (d / 4) * (A.card : ℝ) ≤ (pairArcCard G' A {b} : ℝ)) →
    ∃ M : Finset (V × V),
      M ⊆ G' ∧
      (∀ p ∈ M, p.1 ∈ A ∧ p.2 ∈ B) ∧
      IsPerfectMatchingBetween M A B

end ErdosFaberLovasz.Specs.Thm39MergeT46FacAux
