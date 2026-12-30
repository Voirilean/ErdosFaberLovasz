# `EFL_HC_UNION_DECOMP` is logically equivalent to the blocked ancestor `DirectedKOStatement`

Session `ba82b5ca-230a-4427-8ff5-998a117a388a` (card `EFL_HC_UNION_DECOMP`, project
`erdos-faber-lovasz`).

## Target

`src/ErdosFaberLovasz/Specs/Thm39AbsorbHardChordFactorAux.lean`:

```
def RobustUnionDecompStatement : Prop :=
  ∀ α, 0 < α → α < 1 → ∃ τ, 0 < τ ∧ τ < 1 ∧
  ∀ ν, 0 < ν → ν ≤ τ → ∃ n0, 3 ≤ n0 ∧ ∀ n ≥ n0,
  ∀ {V} [Fintype V] [DecidableEq V], card V = n →
  ∀ A H, IsLooplessDigraph A → IsRobustOutExpander ν τ A →
    α n ≤ a → IsDigraphRegular A a →
    ∀ k, 1 ≤ k → k ≤ a/2 → IsLooplessDigraph H → Disjoint A H →
      IsDigraphRegular H k → HasDirHamiltonDecomposition (A ∪ H) (a + k)
```

This is a corollary of Kühn–Osthus Theorem 1.2 (`arXiv:1202.6219`), i.e. of
`ErdosFaberLovasz.Specs.Thm39Orientation.DirectedKOStatement`, whose card
`EXT11_S9_C96_T95_REG_T39_DIR` is a BLOCKED ancestor of `EFL_HC_UNION_DECOMP`
(chain: `EFL_HC_UNION_DECOMP → EFL_CORE_HARD_CHORD → … → DIR_ABSORB_SMALL → … →
DIR_ABSORB → DIR → … → TERMINAL`).

## Machine-checked equivalence (session scratch, both PASSED, no sorry)

* `scratch/UnionFromKO.lean` (job `d5ea6c75`, PASSED):
  `DirectedKOStatement → RobustUnionDecompStatement`.
  Proof: `A ∪ H` is loopless, `(a+k)`-regular, has degree `a+k ≥ α n`, and
  `inNbrs A x ⊆ inNbrs (A ∪ H) x` so it inherits robust outexpansion from `A`.
* `scratch/UnionToKO.lean` (job `dae8185e`, PASSED):
  `RobustUnionDecompStatement → DirectedKOStatement`.
  Proof: given a loopless `r`-regular robust `(ν,τ)`-outexpander `D` with
  `r ≥ α n`, Hall's theorem on the `r`-regular bipartite double cover gives a
  `1`-regular subdigraph `H ⊆ D` (`Finset.all_card_le_biUnion_card_iff_exists_injective`;
  Hall condition by double counting arcs). Then `A := D \ H` is loopless
  `(r-1)`-regular and still a robust `(ν/2, τ)`-outexpander (every robust
  in-neighbourhood loses at most one vertex from `H`). Apply
  `RobustUnionDecompStatement` at `(α/2, ν/2)` with `k = 1` to get a Hamilton
  decomposition of `A ∪ H = D` into `(r-1)+1 = r` cycles.

So the card is not a lemma of the ancestor theorem: it *is* the ancestor theorem
up to a trivial Hall matching.

## Unfinished frontier of `EXT11_S9_C96_T95_REG_T39_DIR`

At the time of this session the unfinished cards in the prerequisite DAG of
`EXT11_S9_C96_T95_REG_T39_DIR` (ignoring machine-refuted/ERROR cards) are:

* `EFL_HC_UNION_DECOMP` (ACTIVE, this card)
* `EFL_CORE_HARD_CYCLE_ONE` (ACTIVE)
* `PREP_REFINE_UNCOND_SETUP` (ACTIVE), `PREP_REFINE_UNCOND_SLICE` (ACTIVE)
* `S5ASM` (ACTIVE)

All 22 other unfinished cards in that DAG are BLOCKED on one of these five.
In particular `EFL_CORE_HARD_CHORD` is blocked *only* by `EFL_HC_UNION_DECOMP`,
and `EFL_CORE_HARD_CHORD → … → DIR_ABSORB_SMALL → DIR_ABSORB → DIR`. Hence
`DirectedKOStatement` cannot be completed until `EFL_HC_UNION_DECOMP` is
proved, while `EFL_HC_UNION_DECOMP` implies `DirectedKOStatement`.

## Recommendation

The split creating `EFL_HC_UNION_DECOMP` (together with `EFL_HC_FACTOR` and the
`EFL_HC_BUILD` sibling under `EFL_CORE_HARD_CHORD`) introduced a semantic cycle:
the leaf `RobustUnionDecompStatement` is equivalent to the root
`DirectedKOStatement` of the same proof tree. Splitting `EFL_HC_UNION_DECOMP`
again only duplicates blocked obligations (`DirectedKOStatement`, or
`ApproxKOStatement` + `SmallDegreeRobustAbsorberStatement`).

`EFL_CORE_HARD_CHORD` (`BlowupHardChordStatement`) should instead be proved
directly by the Kühn–Osthus §9 chord-absorption argument (Lemmas 9.5–9.7) with
a corrected certificate statement: the previous contract
`BiregularChordAbsorbStatement` was machine-refuted (card `EFL_HC_ABSORB`) with
`V0 = ∅`, `L = 11`, `m = 44`, `D` the complete digraph, `CA` the 1-regular pure
cyclic blow-up (`rCA = d1 = 1`), and `H` a union of 2-cycles, because those
certificate conditions do not force the absorber residual to contain a Hamilton
cycle. Note also that the parent target `EFL_CORE_HARD_CHORD` imports
`…/Hard/Chord/Main.lean`, which does not exist in mainline.
