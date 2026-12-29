# Kühn–Osthus–Treglown: Hamilton cycles in robust outexpanders (route for `..._ABSORB_SMALL_SETUP_HAM`)

## Sources

* `docs/shared/papers/KuhnOsthusTreglown2010-HamiltonianDegreeSequences.pdf`
  (arXiv:0807.1827v2 = J. Combin. Theory B 100 (2010), 367–380).
  Contains **Lemma 11** (degree form of the Diregularity Lemma), **Lemma 12**
  (blow-up lemma for reduced digraphs, quoted from KKO 2009), **Lemma 14**
  (reduced digraph inherits robust outexpansion), **Lemma 15** (random spanning
  oriented subgraph), and **Theorem 16** (every robust `(ν,τ)`-outexpander
  with `δ⁰(G) ≥ ηn` and `1/n₀ ≪ ν ≤ τ ≪ η < 1` contains a directed Hamilton cycle).
* `docs/shared/papers/KeevashKuhnOsthus2009-ExactMinimumDegreeOrientedGraphs.pdf`
  (arXiv:0801.0394v3 = J. London Math. Soc. 79 (2009), 144–166).
  Contains **Lemma 10**, the blow-up lemma used as KOT Lemma 12: if
  `1/n₀ ≪ 1/M′ ≪ ε ≪ d ≪ ν ≤ τ ≪ η < 1`, `G` is an oriented graph with
  `δ⁰(G) ≥ 2ηn`, `R` is the reduced digraph of `G`, and `R` has a spanning
  oriented subgraph `R*` with `δ⁰(R*) ≥ η|R*|` that is a robust `(ν,τ)`-outexpander
  (expansion `= |S| + ν|S|`), then `G` has a Hamilton cycle.
* `docs/shared/papers/KuhnOsthus2013-RegularExpandersTournaments.pdf`
  (arXiv:1202.6219): **Theorem 6.2** quotes the same statement as Theorem 16 of
  Kühn–Osthus–Treglown. Its proof (Section 6) is not repeated there; the citation
  [37] is the KOT 2010 paper above.
* `docs/shared/papers/OsthusStaden2013-ApproximateHamiltonDecompositions.pdf`
  (arXiv:1206.2810): **Theorem 4.6** is the same Hamilton-cycle theorem, used as a
  black box and restated with `1/n₀ ≪ ν ≤ τ ≪ α < 1` and `δ⁰(G) ≥ αn`.

## Proof structure of KOT Theorem 16 (formalization route)

Fix `η = α`. Choose constants with `1/n₀ ≪ 1/M′ ≪ ε ≪ d ≪ ν`, and `τ ≪ α`.

1. Apply the degree-form Diregularity Lemma (Lemma 11 / Osthus–Staden Lemma 3.3,
   already formalized by `Thm39DirApproxAux.Lemma33Statement`) to `G` to obtain
   clusters `V₁,…,V_k` of size `m`, an exceptional set `V₀` with `|V₀| ≤ εn`,
   a pure digraph `G′ ⊆ G` with `d^{±}_{G′}(x) > d^{±}_G(x) − (d+ε)n`, no
   intra-cluster arcs, and off-diagonal pairs that are `ε`-regular of density
   `0` or `≥ d`.
2. Let `R` be the reduced digraph (`reducedHighGraph ε d P G′`). By Lemma 14
   (= Osthus–Staden Lemma 3.5, formalized by `Thm39DirApproxAux.Lemma35Statement`)
   `R` is a robust `(ν/2, 2τ)`-outexpander and `δ⁰(R) ≥ ηk/2`.
3. Let `H ⊆ R` consist of the pairs of density `≥ η/4`. Counting edges from a
   cluster gives `δ⁰(H) ≥ ηk/4`.
4. **Lemma 15**: `R` has a spanning oriented subgraph `R*` that is a robust
   `(ν/24, 2τ)`-outexpander with `δ⁰(R* ∩ H) ≥ ηk/16`. Proved by deleting one
   direction of every 2-cycle independently at random and applying Chernoff
   bounds to neighbourhoods of single vertices and to all sets `S` (a union bound
   over `2^k` sets using the fact that distinct vertices fail independently in the
   external robust neighbourhood).
5. Construct `G*`: keep only arcs of `G′` corresponding to `R*`; for each cluster
   move vertices with too few out- or in-neighbours in the `H`-neighbours of the
   cluster into `V₀` (at most `√ε m` per cluster and direction, so at most
   `3√ε n` overall); for each exceptional vertex add `ηn/2` out-neighbours and
   `ηn/2` in-neighbours from `G`. Then `G*` is an oriented graph with
   `δ⁰(G*) ≥ η²n/100` and `R*` is a reduced digraph of `G*` with respect to
   parameters `(3√ε, d−ε, M′)`.
6. Apply **Lemma 12** (KKO Lemma 10 blow-up lemma) to `G*` with `R*` playing both
   the role of the reduced digraph and of the robustly expanding spanning oriented
   subgraph, with parameter `η′ = η²/200`. This yields a Hamilton cycle in `G*`,
   hence in `G`.

## Split of `EXT11_S9_C96_T95_REG_T39_DIR_ABSORB_SMALL_SETUP_HAM`

The statement `ReducedHamCycleStatement` allows the whole range `2τ ≤ α` instead of
`τ ≪ α`. This is reduced to the small-`τ` regime by a τ-lowering lemma:

* **`LowerTauStatement`**: under `0 < α < 1`, `0 < τ < 1/2`, `0 < ν ≤ τ`, `2τ ≤ α`,
  if `R` on `Fin L` is a loopless robust `(ν,τ)`-outexpander with semidegree
  `≥ αL`, then for every `0 < τ₁ ≤ τ` there is `ν₁ = min(ν, τ₁α/4)` such that
  `R` is a robust `(ν₁,τ₁)`-outexpander. Proof:
  * `τL ≤ |S| ≤ (1−τ)L`: monotonicity of `RN⁺` in the threshold parameter;
  * `|S| < τL`: double count arcs from `S`:
    `αL|S| ≤ ∑_{x∈S} d⁺(x) = ∑_y |inNbrs(y) ∩ S| ≤ |RN⁺_{ν₁}(S)|·|S| + ν₁L²`,
    so `|RN⁺_{ν₁}(S)| ≥ (3/4)αL ≥ |S| + ν₁L`;
  * `|S| > (1−τ)L`: `|V\S| < τL ≤ αL/2` and `d⁻(y) ≥ αL`, so every vertex has
    `≥ αL/2 ≥ ν₁L` in-neighbours in `S`, i.e. `RN⁺_{ν₁}(S) = V`.
  The same bootstrapping is used in `EXT11_S9_C96_T95_REG_T39_DIR_ABSORB_LARGE_SUB`.
* **`SmallTauHamStatement`**: KOT Theorem 16 in the asymptotic form
  `∀ α ∈ (0,1), ∃ τ₀ > 0, ∀ 0 < ν ≤ τ ≤ τ₀, ∃ L_ham, ...` on `Fin L`, with
  conclusion `∃ f : Fin L ≃ Fin L, ∀ i, (f i, f (cycSucc i)) ∈ R`.
  This is also implied by the project statements `Theorem46Statement`
  (`EXT11_..._DIR_APPROX_MERGE_T46`) and `RobustOutExpanderHamiltonCycleStatement`
  (`EXT11_..._DIR_COVER_THM62`), after the elementary bridge from
  `IsDirHamiltonCycle` to the permutation representation, and taking `τ₀ = α/100`
  (resp. `3α/4`).
* **Reduction**: given `α, τ, ν` and the `τ₀` of `SmallTauHamStatement`, set
  `τ₁ := min(τ/2, τ₀)`, apply `LowerTauStatement` to get `ν₁ ≤ τ₁`, then apply
  `SmallTauHamStatement` to `R` with parameters `(α, τ₁, ν₁)`.
