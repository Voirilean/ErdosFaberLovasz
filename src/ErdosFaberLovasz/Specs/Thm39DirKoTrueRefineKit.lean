import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux

/-!
# Shared core statement for the true Lemmas 3.11-3.12 of Osthus-Staden

This file collects the intermediate statement shared by the split of the card `L311T`
(the true forms of Lemmas 3.11 and 3.12 of D. Osthus and K. Staden, *Approximate
Hamilton decompositions of robustly expanding regular digraphs*, arXiv:1206.2810).

* `UniformRefinementCore` is the probabilistic core of Lemma 3.11: for every partition
  `P` of a vertex set into `k` clusters of size `m` (plus an exceptional set) and every
  family `Gs` of `t` digraphs on the same vertex set, there is an equal `ℓ`-refinement
  `P'` of `P` which is `ε`-uniform with respect to all the digraphs `Gs j` and changes
  the density of every pair of clusters by at most `δ`.  The thresholds `m0`, `k0` are
  chosen after `ε`, `δ`, `ℓ` and `t`, so the paper's conditions `ε ≪ 1/ℓ, 1/t` are
  absorbed into them (exactly as in `Lemma311TrueStatement`).
-/

namespace ErdosFaberLovasz.Specs.Thm39DirKoTrueRefineKit

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux

/-- **Core of Lemma 3.11 of Osthus-Staden (true form)**: existence of an
`ε`-uniform `ℓ`-refinement which additionally preserves all pair densities.
The density error `δ` is an independent parameter; Lemma 3.11 uses `δ = ε' - ε`. -/
structure UniformRefinementCore : Prop where
  /-- For every partition `P` into `k` clusters of size `m` plus an exceptional set,
  and every family `Gs` of `t` digraphs on the same vertex set, there is an equal
  `ℓ`-refinement `P'` of `P` which is `ε`-uniform with respect to all the `Gs j` and
  satisfies `|d(Gs j, P'.cl i', P'.cl w') - d(Gs j, P.cl i, P.cl w)| ≤ δ` for all
  clusters `P.cl i`, `P.cl w` of `P` and all subclusters `P'.cl i' ⊆ P.cl i`,
  `P'.cl w' ⊆ P.cl w` of `P'`. -/
  exists_uniform :
    ∀ (ε δ : ℝ) (ℓ t : ℕ), 0 < ε → ε < 1 → 0 ≤ δ → 1 ≤ ℓ →
    ∃ m0 k0 : ℕ, 3 ≤ m0 ∧ 1 ≤ k0 ∧
    ∀ k m : ℕ, k0 ≤ k → m0 ≤ m → k ≤ m → ℓ ∣ m →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V ≤ 2 * k * m →
    ∀ (P : EqualPartition V k m) (Gs : Fin t → Finset (V × V)),
      ∃ P' : EqualPartition V (k * ℓ) (m / ℓ),
        IsUniformRefinementFamily ε ℓ t P P' Gs ∧
        ∀ (j : Fin t) (i w : Fin k) (i' w' : Fin (k * ℓ)),
          P'.cl i' ⊆ P.cl i → P'.cl w' ⊆ P.cl w →
          |pairDensity (Gs j) (P'.cl i') (P'.cl w') -
              pairDensity (Gs j) (P.cl i) (P.cl w)| ≤ δ

end ErdosFaberLovasz.Specs.Thm39DirKoTrueRefineKit
