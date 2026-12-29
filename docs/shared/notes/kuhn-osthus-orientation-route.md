# Kühn–Osthus: Hamilton decompositions of robust expanders (route for `EXT11_S9_C96_T95_REG_T39`)

## Sources (both stored under `docs/shared/papers/`)

* `KuhnOsthus2013-RegularExpandersTournaments.pdf` — D. Kühn, D. Osthus,
  *Hamilton decompositions of regular expanders: a proof of Kelly's conjecture for
  large tournaments*, arXiv:1202.6219 / Adv. Math. 237 (2013) 62–146.
  Contains **Theorem 1.2** (directed case): every sufficiently large
  `r`-regular robust `(ν,τ)`-outexpander digraph with `r ≥ αn` has a Hamilton
  decomposition.
* `KuhnOsthus2013-HamiltonDecompositionsApplications.pdf` — D. Kühn, D. Osthus,
  *Hamilton decompositions of regular expanders: applications*, arXiv:1203.0659.
  Section 3.1 derives the **undirected** case from the directed one.  This is the
  paper that Theorem 3.9 of Kang–Kelly–Kühn–Methuku–Osthus (EFL) quotes as
  "Kühn–Osthus".

## Statements used

* **Theorem 1.1 of arXiv:1203.0659** (= Theorem 1.2 of arXiv:1202.6219), the directed
  version: for every `α > 0` there is `τ > 0` such that for every `ν > 0` there is
  `n0(α,ν,τ)` with: every `r`-regular digraph `G` on `n ≥ n0` vertices with
  `r ≥ αn` which is a robust `(ν,τ)`-outexpander has a Hamilton decomposition.
* **Lemma 3.6 of arXiv:1203.0659**: if `0 < 1/n ≪ ν' ≪ ν ≤ τ ≪ α < 1` and `G` is an
  `r`-regular graph on `n` vertices with `r ≥ αn` even which is a robust
  `(ν,τ)`-expander, then the edges of `G` can be oriented so that the resulting
  digraph is `r/2`-regular and a robust `(ν',τ)`-outexpander.
  (Lemma 3.6 is proved from Lemma 3.1 — random orientation — Lemma 3.4 — a sparse
  regular robust outexpander factor — and Petersen's 2-factor theorem.)
* **Theorem 1.2 of arXiv:1203.0659** (the target of the card): every sufficiently
  large even-regular robust expander of linear degree has a Hamilton decomposition.

## Card split of `EXT11_S9_C96_T95_REG_T39`

Following Section 3.1 of arXiv:1203.0659 verbatim:

| Card | Content |
| --- | --- |
| `EXT11_S9_C96_T95_REG_T39_DIR` | `DirectedKOStatement`: Theorem 1.1 of Kühn–Osthus (directed case). |
| `EXT11_S9_C96_T95_REG_T39_ORI` | `OrientationLemmaStatement`: Lemma 3.6 of Kühn–Osthus. |
| parent reduction | Theorem 1.2 from Theorem 1.1 + Lemma 3.6: orient `G`, decompose the
  orientation into `r/2` directed Hamilton cycles, and forget the orientations. |

The reduction is elementary: the map `arc ↦ underlying undirected edge` is injective
on an orientation (both orientations of an edge cannot be present), it maps the arcs
of a directed Hamilton cycle onto the edges of an undirected Hamilton cycle, and every
edge of `G` is oriented in exactly one direction, so the `r/2` undirected cycles are
edge-disjoint and cover `E(G)`.  Note that Theorem 1.1 must be applied with `α/2`,
since the orientation is only `r/2`-regular.
