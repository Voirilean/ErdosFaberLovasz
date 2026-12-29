# EFL reference and formalization alignment

Primary source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku, and D. Osthus, “A proof of the Erdős–Faber–Lovász conjecture,” arXiv:2101.04698v3 (25 Jan 2023), also Annals of Mathematics 198 (2023), 537–618. The paper PDF is stored at `docs/shared/papers/KangEtAl2023-EFL.pdf`.

The formal target follows Theorem 1.1 on p. 1: for every sufficiently large `n`, every linear hypergraph on `n` vertices has chromatic index at most `n`. The paper defines linearity as any two distinct edges intersecting in at most one vertex, and proper edge-colouring as assigning different colours to any two edges sharing a vertex.

Lean representation: a finite vertex type `V`; an edge family `Finset (Finset V)`; linearity by the cardinality of each intersection; and an edge-colouring as a function from the subtype of edges to `Fin n`, injective on intersecting distinct edges. The target expresses “sufficiently large” as an existential threshold `N` followed by the theorem for all finite `V` with `N ≤ Fintype.card V`. This matches Theorem 1.1, rather than silently strengthening it to a claim for every finite `n`; stability Theorems 1.2 and 1.3 are outside this terminal goal.
