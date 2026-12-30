import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux

/-!
# True (paper-faithful) Osthus-Staden interfaces for the approximate decomposition

This file collects the *true* forms of the auxiliary statements of
Osthus-Staden (arXiv:1206.2810) that are needed for the assembly of
Theorem 1.1 (= Theorem 1.3 of Kuhn-Osthus, arXiv:1202.6219), i.e. for
`ErdosFaberLovasz.Specs.Thm39DirAux.ApproxKOStatement`.

The earlier interfaces were machine-refuted because the linear hierarchy
`100 * ε ≤ β`, `100 * β ≤ α'`, `100 * α' ≤ α` does not capture the nonlinear
smallness relation `ε ≪ β ≪ α' ≪ α ≪ 1` of Lemma 4.2 of Osthus-Staden, and
because `ℓ * εᵢ ≤ ε'` does not capture `εᵢ ≪ 1/ℓ` of Lemma 3.12:

* `Lemma42TrueStatement` adds the nonlinear smallness condition
  `100 * ε ≤ α * β` to Lemma 4.2. It is exactly the hypothesis needed for the
  max-flow/min-cut verification of Lemma 4.2: for all `S ⊆ A`, `T ⊆ B` the
  cut condition `∑_{a∈S}(κ - m⁺ a) - ∑_{b∈T}(κ - m⁻ b) ≤ e(S, B \ T)` follows
  from superregularity (which gives `e(S, B\T) ≥ (β - ε)|S||B\T|` whenever
  `|S|, |B\T| ≥ ε n`) together with `κ ≤ (1-α)βn + 1`, `m⁺, m⁻ ≤ α'βn`,
  `2α' ≤ 1 - α` and `ε ≤ αβ`: the critical inequality
  `(αβ - ε)|S||B\T| ≥ α'βn · min(|T|, n - |S|)` holds in all cases.
* `Lemma311TrueStatement` is the (unmodified) corrected form of Lemma 3.11;
  the thresholds `m0`, `k0` may depend on `ℓ` and `t`, so the paper's
  conditions `ε ≪ 1/ℓ, 1/t` are absorbed into them.
* `Lemma312TrueStatement` adds `100 * ℓ * ε1 ≤ 1` and `100 * ℓ * ε2 ≤ 1`,
  i.e. the paper's `ε1, ε2 ≪ 1/ℓ`, to Lemma 3.12.
* `Section5AsmStatement` is the paper-faithful Section 5 assembly: from the
  Section 3-4 toolkit (with the true Lemma 4.2 and the true Lemmas 3.11-3.12)
  one obtains `ApproxKOStatement`, exactly as in Sections 5.1-5.11 of
  Osthus-Staden.
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoTrueAux

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5

/-- **Lemma 4.2 of Osthus-Staden (true form)**: a superregular pair contains a
spanning bipartite subgraph with prescribed degrees close to `(1 - alpha) beta n`,
under the regime conditions `2 * alpha' <= 1 - alpha` (which keeps the
prescribed complement degrees `kappa - mplus` without truncated natural
subtraction) and `100 * epsilon <= alpha * beta` (the nonlinear smallness
condition `epsilon ≪ beta ≪ alpha' ≪ alpha` of the paper). -/
def Lemma42TrueStatement : Prop :=
  ∀ ε β α' α : ℝ,
    0 < ε → ε < 1 → 0 < β → β < 1 → 0 < α' → α' < 1 → 0 < α → α < 1 →
    100 * ε ≤ β → 100 * β ≤ α' → 100 * α' ≤ α → 2 * α' ≤ 1 - α →
    100 * ε ≤ α * β →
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

/-- **Lemma 3.11 of Osthus-Staden (true form)**: existence of an
`epsilon`-uniform `l`-refinement with respect to a finite family of digraphs.
The thresholds `m0`, `k0` are chosen after `l` and `t`, so the paper's
conditions `epsilon ≪ 1/l, 1/t` are absorbed into them. -/
def Lemma311TrueStatement : Prop :=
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

/-- **Lemma 3.12 of Osthus-Staden (true form)**: an `epsilon'`-uniform
`l`-refinement of `R` which is `epsilon'`-close to `P'`, with the regime
conditions `100 * l * epsilon_i <= 1` (the paper's `epsilon_1, epsilon_2 ≪ 1/l`)
in addition to `100 * epsilon_i ≤ epsilon'` and `l * epsilon_i ≤ epsilon'`. -/
def Lemma312TrueStatement : Prop :=
  ∀ (ε1 ε2 ε' d : ℝ) (ℓ : ℕ),
    0 < ε1 → ε1 < 1 → 0 < ε2 → ε2 < 1 → 0 < ε' → ε' < 1 →
    ε1 ≤ ε' → ε2 ≤ ε' → 100 * ε1 ≤ ε' → 100 * ε2 ≤ ε' →
    (ℓ : ℝ) * ε1 ≤ ε' → (ℓ : ℝ) * ε2 ≤ ε' →
    100 * (ℓ : ℝ) * ε1 ≤ 1 → 100 * (ℓ : ℝ) * ε2 ≤ 1 →
    0 ≤ d → d ≤ 1 → 1 ≤ ℓ →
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

/-- **Section 5 of Osthus-Staden with the true toolkit**: the assembly of
Theorem 1.1 (= Theorem 1.3 of Kuhn-Osthus). From the fixed Section 3
regularity kit, the Section 4.1-4.2 flow and 1-factorization kit with the
*true* Lemma 4.2, the Section 4.3-4.4 merging kit, the degree bounds of
Lemma 3.4, the *true* refinement Lemmas 3.11-3.12, the unwinding Lemma 4.4,
the finite probability bounds and the general merging Lemma 4.5, one obtains
`ApproxKOStatement` by Sections 5.1-5.11 of Osthus-Staden. -/
def Section5AsmStatement : Prop :=
  ErdosFaberLovasz.Specs.Thm39DirKoApproxAux.RegularityKitFixed →
  (ErdosFaberLovasz.Specs.Thm39DirApproxAux.Lemma41Statement ∧
    Lemma42TrueStatement ∧
    ErdosFaberLovasz.Specs.Thm39DirKoApproxAux.Proposition43FixedStatement) →
  ErdosFaberLovasz.Specs.Thm39DirApproxAux.MergeKit →
  ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux.Lemma34FixedStatement →
  (Lemma311TrueStatement ∧ Lemma312TrueStatement) →
  ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma44Statement →
  ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.ProbToolsStatement →
  ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux.Lemma45GeneralFixedStatement →
  ErdosFaberLovasz.Specs.Thm39DirAux.ApproxKOStatement

end ErdosFaberLovasz.Specs.Thm39DirKoTrueAux
