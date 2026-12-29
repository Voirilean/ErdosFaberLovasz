# Kahn (1996) Theorem 1.1 for linear hypergraphs via Vu's conjecture

## References

- J. Kahn, *Asymptotically good list-colorings*, J. Combin. Theory Ser. A 73 (1996), 1–59.
  Theorem 1.1: for fixed edge-size bound `r` and `α > 0`, every linear hypergraph of
  maximum degree `D ≥ D0` with edges of size at most `r` has list chromatic index at
  most `(1 + α) D`. Cited as Theorem 4.6 (Kahn [30]) in Kang–Kelly–Kühn–Methuku–Osthus,
  *A proof of the Erdős–Faber–Lovász conjecture* (arXiv:2101.04698; Annals of Math. 198
  (2023), 537–618), Section 4.3.
- P. Bradshaw and A. Methuku, *A proof of Vu's conjecture*, manuscript 2026
  (PDF: `docs/shared/papers/BradshawMethuku2026-VuConjecture.pdf`). Theorem 1.1: for
  every `ζ > 0` and `ε > 0` there is `Δ0` such that every finite simple graph `G` with
  maximum degree at most `Δ ≥ Δ0` and maximum codegree at most `ζ Δ` satisfies
  `χ_ℓ(G) ≤ (ζ + ε) Δ` (in fact lists of size `⌊t + ε Δ⌋` suffice, where `t` is the
  maximum codegree).
- Lean 4 formalization of Vu's conjecture: `github.com/methuku-git-hub/vu-list-coloring`
  (commit `8a54f935dfd47a17174ca3002a8373bd3ff49cc5`, Apache 2.0), main declarations
  `Vu.main_result` / `Vu.main_result_real`.
- Lean 4 formalization of Kahn's theorem from Vu's conjecture:
  `github.com/PalomarArchive/jtraverso--kahn-list-edge-colouring--3d91cc0180ba`
  (`KahnListEdge/Hypergraph.lean`, `KahnListEdge/Core.lean`), where the same reduction is
  carried out for `hyperLineGraph`.

## Reduction (used by card `KAHN46_LARGE`)

Let `H` be a linear hypergraph with `|e| ≤ r` for all `e ∈ H` and `maxDegree H = d`, and
let `G = hyperLineGraph H` be its line graph (vertices are the edges `e ∈ H`, two distinct
edges are adjacent when they intersect).

1. `deg_G(e) ≤ r d`: an edge `e` has at most `r` vertices, and each vertex lies in at most
   `d` edges of `H`.
2. For distinct edges `x ≠ y`, `|commonNeighbors_G(x, y)| ≤ d + r²`: a common neighbour
   `f` of `x` and `y` meets `x` in `a` and `y` in `b`.
   - If `a = b`, then `a ∈ x ∩ y`, and by linearity `|x ∩ y| ≤ 1`; there are at most `d`
     edges containing `a`.
   - If `a ≠ b`, then `f` is the unique edge of `H` containing the pair `{a, b}`
     (linearity), and there are at most `|x| |y| ≤ r²` such pairs.

Now fix `α > 0` and `r ≥ 2`, set `R = r + 1`, and apply Vu's conjecture with
`ζ = 1/R`, `ε = α/(2R)`, obtaining `D0`. For `d ≥ d0 := max(D0, ⌈2R²/α + R²⌉) + 1`, put
`D = (r+1)d + (r+1)³ = R d + R³`. Then `d ≤ D`, `D0 ≤ D`,

- `deg_G(e) ≤ r d ≤ D`,
- `codeg_G(x, y) ≤ d + r² ≤ d + R² = (1/R) D`,

and, using `d ≥ 2R²/α + R²`,

  (1/R + α/(2R)) D = d + R² + α d/2 + α R²/2 ≤ d + α d = (1 + α) d.

Hence every list of size at least `(1+α) d` has size at least
`⌊(1/R + α/(2R)) D⌋`, and Vu's theorem yields a proper list colouring of `G`, i.e. a
proper list edge-colouring of `H`.

## Formal split of `KAHN46_LARGE`

- `KAHN46_LARGE_LINE`: `ErdosFaberLovasz.Specs.Kahn46LargeAux.Kahn46LineGraphBounds`
  (the two line-graph bound statements above).
- `KAHN46_LARGE_VU`: `ErdosFaberLovasz.Specs.Kahn46LargeAux.Kahn46VuGraph` (Vu's
  conjecture for finite simple graphs, in the integer-degree form matching the
  formalization `Vu.main_result`).
- The parent reduction `Kahn46LargeDegree.kahn46_large` applies the two.
