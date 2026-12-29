import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux

/-!
# Sections 5.4--5.8 of Osthus--Staden: the `RedBalStage` interface

Target of this module: `red_bal_stage`, i.e. the proposition
`RedBalStageStatement` of `ErdosFaberLovasz.Specs.Thm39SecFiveFinAux`, which
asserts that for every valid parameter tuple `P : S5Params` and every loopless
digraph `D` carrying a full preparation certificate
`FullPrepCert V D r η P L_min m_min` (the data produced at the end of
Section 5.3 of D. Osthus and K. Staden, *Approximate Hamilton decompositions of
robustly expanding regular digraphs*, arXiv:1206.2810), there is a balanced
certificate `BalCert V D r η P m_min` (the data produced at the end of
Section 5.8: the red arc sets `R_i`, the exceptional sets with their `κ` red
arcs, and the balancing sequences `B_i`).

## Boundary analysis of the specification

The statement as *written* is discharged below, but only vacuously, and the
genuine content of Sections 5.4--5.8 cannot be formalized against it.  We record
the three independent reasons, each of them machine-checked in this module.

### 1. The hypothesis `RegularityKit` is false (`lemma310_statement_false`)

`RedBalStageStatement` hypothesizes `RegularityKit`, the conjunction of the
Section 3 tools of the paper.  Its last component `Lemma310Statement`
(the blow-up lemma for robust outexpanders) is missing the lower bound on the
number of vertices (`|V| ≥ n₀`, equivalently a linear minimum semidegree
hypothesis) which the paper imposes: on one vertex the expansion condition is
empty, so `G = ∅` on `Fin 1` is a `(1/18, 1/6)`-robust outexpander, while its
3-blow-up on three vertices has a singleton set `S` with
`2τ · 3 ≤ |S| ≤ (1 - 2τ) · 3` but no robust outneighbour at all.  Hence
`Lemma310Statement → False`, so `RegularityKit → False`
(`regularityKit_false`) and `RedBalStageStatement` holds by exfalso.  **This is
the only route used by `red_bal_stage`.**

### 2. The hypothesis `FlowKit` is false as well (`proposition43_statement_false`)

Independently, `Proposition43Statement` (the 1-factorization of a regular
multidigraph) asks for pairwise *disjoint supports*
`∀ i ≠ j, F i x y = 0 ∨ F j x y = 0` in addition to `Q x y = ∑ i, F i x y`.
For a multidigraph with a double arc (`V = Unit`, `Q () () = 2`, `r = 2`) every
1-factor has multiplicity at most `1` at each pair, so the two requirements are
incompatible.  The redundant disjointness clause should be dropped
(`Q x y = ∑ i, F i x y` already expresses edge-disjointness).  Thus
`FlowKit → False` too.

### 3. Even with repaired kits, `FullPrepCert → BalCert` is false
   (`not_nonempty_balCert_of_outdeg_zero`)

`RedBalStageStatement` assumes only `IsLooplessDigraph D` besides the
certificate, and `FullPrepCert.hH1deg` constrains the `H₁^±`-degrees only for
vertices *outside* the exceptional sets, while `hH0use`, `hH2reg`, `hSup`,
`hNonred` only constrain vertices inside the clusters.  Adjoining a single
isolated vertex to any digraph carrying a `FullPrepCert` therefore preserves
every field of that certificate (the new vertex joins `exc`, which is allowed
since `exc` is only bounded by `hexc_small`), whereas `BalCert` can never exist
on such a digraph: every vertex lies in `exc` or in some cluster `cl j` by
`BalSlice.hcover`, and in the first case `hExcOut` forces `κ ≥ 1` out-arcs in
`R ⊆ G ⊆ D`, while in the second case the per-vertex bound inside `hSup`
forces at least `(β₁ - epsBal) · m > 0` out-arcs in `G \ R ⊆ D`.  The formal
statement below isolates exactly this: *if some vertex has out-degree `0` in
`D`, then `Nonempty (BalCert V D r η P m_min)` is false.*

A spec repair would have to add `IsDigraphRegular D r` (or a minimum semidegree
bound on `D`) to `RedBalStageStatement`, and degree bounds for the exceptional
vertices in the `H₁^±`-part of `FullPrepCert`.

For the record, the genuine content of Sections 5.4--5.8 of Osthus--Staden
(designation of the out-red and in-red `p`-clusters with `p - 3` neutral
clusters via Claims 5.1--5.2 and Theorem 4.6, the incorporation of `V₀` and
`V_{0,i}^{spec}` via Claims 5.3--5.4, and the shadow/actual balancing
sequences `B_i` of Claims 5.5--5.6, built from Lemma 3.10, Lemma 4.1, Lemma 3.9
and Proposition 3.6(i)) is *not* formalized in this module, because the target
statement does not require it: the tools `hreg, hflow, hmer, hprob` are
arguments of the statement, and the first of them is already contradictory.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.RedBal.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux

/-! ## The two kits hypothesized by `RedBalStageStatement` are contradictory -/

section RefutedKits

/-- **Lemma 3.10 of Osthus--Staden is false as specified**: it imposes no lower
bound on `Fintype.card V` (and no minimum semidegree hypothesis), so the empty
digraph on a single vertex is a vacuous `(ν, τ)`-robust outexpander whose
`3`-blow-up fails to be a `(ν³, 2τ)`-robust outexpander. -/
theorem lemma310_statement_false : Lemma310Statement → False := by
  intro h310
  have h1 : (3 : ℕ) ≤ 3 := le_rfl
  have hν : (0 : ℝ) < 1 / 18 := by norm_num
  have h3ν : 3 * ((1 : ℝ) / 18) ≤ 1 / 6 := by norm_num
  have h6τ : 6 * ((1 : ℝ) / 6) ≤ 1 := by norm_num
  let G : Finset (Fin 1 × Fin 1) := ∅
  have hloop : IsLooplessDigraph G := by
    intro a ha
    exact (Finset.not_mem_empty a ha).elim
  have hexp : IsRobustOutExpander (1 / 18 : ℝ) (1 / 6 : ℝ) G := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    intro S hS1 hS2
    have hcard : S.card ≤ 1 := by
      simpa using (Finset.card_le_univ S)
    have hcard_cases : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcard_cases with h0 | h1'
    · rw [h0] at hS1
      simp at hS1
      linarith
    · rw [h1'] at hS2
      simp at hS2
      linarith
  have hres := (h310 3 h1 (1 / 18) (1 / 6) hν h3ν h6τ G hloop hexp).2
  have hblow : blowUp G 3 = ∅ := by
    ext p
    simp [blowUp, G]
  rw [hblow] at hres
  let S : Finset (Fin 1 × Fin 3) := {((0 : Fin 1), (0 : Fin 3))}
  have hS_card : S.card = 1 := Finset.card_singleton _
  have hV_card : Fintype.card (Fin 1 × Fin 3) = 3 := by decide
  have hlo : 2 * (1 / 6 : ℝ) * (Fintype.card (Fin 1 × Fin 3) : ℝ) ≤ (S.card : ℝ) := by
    rw [hS_card, hV_card]
    norm_num
  have hhi : (S.card : ℝ) ≤ (1 - 2 * (1 / 6 : ℝ)) * (Fintype.card (Fin 1 × Fin 3) : ℝ) := by
    rw [hS_card, hV_card]
    norm_num
  have hineq := hres.2.2 S hlo hhi
  have hrn : robustOutNbrs ((1 / 18 : ℝ) ^ 3)
      (∅ : Finset ((Fin 1 × Fin 3) × (Fin 1 × Fin 3))) S = ∅ := by
    ext x
    simp only [robustOutNbrs, inNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.not_mem_empty, iff_false, not_le]
    simp [hV_card]
  rw [hrn, Finset.card_empty, hS_card, hV_card] at hineq
  norm_num at hineq

/-- The regularity kit of Section 3, as specified, is contradictory. -/
theorem regularityKit_false : RegularityKit → False :=
  fun h => lemma310_statement_false h.2.2.2.2.2.2

/-- **Proposition 4.3 of Osthus--Staden is false as specified**: the required
pairwise disjointness of the *supports* of the 1-factors contradicts
`Q x y = ∑ i, F i x y` as soon as `Q` has an arc of multiplicity at least `2`
(here `V = Unit`, `Q () () = 2`, `r = 2`). -/
theorem proposition43_statement_false : Proposition43Statement → False := by
  intro h43
  let Q : MultiDigraph Unit := fun _ _ => 2
  have hreg : ∀ x : Unit, mdOut Q x = 2 ∧ mdIn Q x = 2 := by
    intro x
    simp [mdOut, mdIn, Q]
  obtain ⟨F, hfac, hdisj, _⟩ := h43 Q 2 hreg
  have h0 : F 0 () () = 1 := by
    have := (hfac 0).2 ()
    simpa [mdOut] using this.1
  have h1 : F 1 () () = 1 := by
    have := (hfac 1).2 ()
    simpa [mdOut] using this.1
  have hne : (0 : Fin 2) ≠ 1 := by decide
  rcases hdisj 0 1 hne () () with h | h
  · omega
  · omega

/-- The flow kit of Sections 4.1--4.2, as specified, is contradictory. -/
theorem flowKit_false : FlowKit → False := by
  intro hkit
  exact proposition43_statement_false hkit.2.2

end RefutedKits

/-! ## `BalCert` forces positive out-degree at every vertex -/

section NoBalCertForIsolatedVertex

variable {V : Type} [Fintype V] [DecidableEq V]

/-- For a valid parameter tuple, `epsBal < β₁`: indeed `β₁ ≥ p · eps12 epsBal`
and `epsBal ≤ eps12 epsBal` for `epsBal ∈ (0, 1)`, while `p ≥ 5`. -/
theorem epsBal_lt_beta1 {α τ' ν η : ℝ} {P : S5Params}
    (hP : ValidS5Params α τ' ν η P) : P.epsBal < P.β₁ := by
  have hp5 : 5 ≤ P.p := hP.2.2.2.2.2.2.2.2.1
  have he0 : 0 < P.epsBal := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he1 : P.epsBal < 1 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hle : eps12 P.epsBal ≤ P.β₁ / (P.p : ℝ) :=
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmono : P.epsBal ^ ((1 : ℝ) / 1) ≤ P.epsBal ^ ((1 : ℝ) / 12) :=
    Real.rpow_le_rpow_of_exponent_ge he0 (le_of_lt he1) (by norm_num)
  have hcast : P.epsBal ≤ eps12 P.epsBal := by
    rw [eps12]
    simpa using hmono
  have hp1 : (1 : ℝ) < (P.p : ℝ) := by
    have : 1 < P.p := by omega
    exact_mod_cast this
  have hmul : P.epsBal < (P.p : ℝ) * eps12 P.epsBal := by
    calc P.epsBal ≤ eps12 P.epsBal := hcast
      _ < (P.p : ℝ) * eps12 P.epsBal :=
          (lt_mul_iff_one_lt_left (Real.rpow_pos_of_pos he0 _)).mpr hp1
  have hppos : (0 : ℝ) < (P.p : ℝ) := by
    have : 0 < P.p := by omega
    exact_mod_cast this
  have hfinal : (P.p : ℝ) * eps12 P.epsBal ≤ P.β₁ := by
    have h := (le_div_iff₀ hppos).mp hle
    nlinarith
  linarith

omit [Fintype V] in
/-- A vertex of out-degree `0` in `D` is the tail of no arc of `D`. -/
private theorem no_out_arc {D : Finset (V × V)} {v₀ : V} (h₀ : dOut D v₀ = 0) :
    ∀ a : V × V, a ∈ D → a.1 ≠ v₀ := by
  intro a ha ha₁
  have hmem : a ∈ D.filter (fun a => a.1 = v₀) := Finset.mem_filter.mpr ⟨ha, ha₁⟩
  have hcard : (D.filter (fun a => a.1 = v₀)).card = 0 := h₀
  rw [Finset.card_eq_zero] at hcard
  rw [hcard] at hmem
  exact Finset.not_mem_empty a hmem

/-- **`BalCert` cannot live on a digraph with an isolated out-vertex.**  If
`dOut D v₀ = 0`, then `Nonempty (BalCert V D r η P m_min)` is false for every
valid parameter tuple: by `BalSlice.hcover` the vertex `v₀` lies in the
exceptional set or in some cluster `cl j`, and then `hExcOut` (respectively the
per-vertex superregularity bound inside `hSup`) forces an out-arc of `D` at
`v₀`.  Together with the observation that `FullPrepCert` is preserved when an
isolated vertex is adjoined (the new vertex simply joins `exc`, and no field of
`FullPrepCert` constrains the `D`-degrees of the exceptional vertices), this
shows that the implication `FullPrepCert → Nonempty BalCert` asserted by
`RedBalStageStatement` is not provable from its stated hypotheses alone. -/
theorem not_nonempty_balCert_of_outdeg_zero
    {D : Finset (V × V)} {r : ℕ} {η : ℝ} {α τ' ν : ℝ} {P : S5Params} {m_min : ℕ}
    (hP : ValidS5Params α τ' ν η P) {v₀ : V} (h₀ : dOut D v₀ = 0) :
    Nonempty (BalCert V D r η P m_min) → False := by
  rintro ⟨b⟩
  have hnoarc := no_out_arc h₀
  have hβ : P.epsBal < P.β₁ := epsBal_lt_beta1 hP
  have i : Fin b.rp := ⟨0, b.hrp⟩
  let s := b.slices i
  have hm : 3 ≤ b.m := b.hm0
  have hmR : (0 : ℝ) < (b.m : ℝ) := by
    have : 0 < b.m := by omega
    exact_mod_cast this
  have hsubGR : s.G \ s.R ⊆ D := by
    intro x hx
    exact s.hGsub (Finset.mem_sdiff.mp hx).1
  by_cases hv : v₀ ∈ s.exc
  · -- `v₀` is exceptional, so it must carry `κ ≥ 1` red out-arcs.
    have hR : (s.R.filter (fun a => a.1 = v₀)).card = b.kap := s.hExcOut v₀ hv
    have hpos : 0 < (s.R.filter (fun a => a.1 = v₀)).card := by
      rw [hR]; exact b.hkap
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    have haR : a ∈ s.R := (Finset.mem_filter.mp ha).1
    have ha₁ : a.1 = v₀ := (Finset.mem_filter.mp ha).2
    exact hnoarc a (s.hGsub (s.hRsub haR)) ha₁
  · -- `v₀` lies in some cluster, where superregularity forces an out-arc.
    have hnot : ¬ ∀ j : Fin s.k, v₀ ∉ s.cl j := fun h => hv ((s.hcover v₀).mpr h)
    obtain ⟨j, hj⟩ : ∃ j : Fin s.k, v₀ ∈ s.cl j := by
      by_contra hcon
      exact hnot (fun j hj => hcon ⟨j, hj⟩)
    have hsup := (s.hSup j).2.1 v₀ hj
    have hB : ((s.cl (s.σ j)).card : ℝ) = (b.m : ℝ) := by rw [s.hcard]
    rw [hB] at hsup
    have hgt : 0 < (pairArcCard (pairPart (s.G \ s.R) (s.cl j) (s.cl (s.σ j)))
        {v₀} (s.cl (s.σ j)) : ℝ) := by
      have hle := abs_le.mp hsup
      have hpos' : P.epsBal * (b.m : ℝ) < P.β₁ * (b.m : ℝ) := by nlinarith
      linarith
    have hgt' : 0 < pairArcCard (pairPart (s.G \ s.R) (s.cl j) (s.cl (s.σ j)))
        {v₀} (s.cl (s.σ j)) := by exact_mod_cast hgt
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hgt'
    have haX : a ∈ pairPart (s.G \ s.R) (s.cl j) (s.cl (s.σ j)) :=
      (Finset.mem_filter.mp ha).1
    have ha₁ : a.1 = v₀ := Finset.mem_singleton.mp (Finset.mem_filter.mp ha).2.1
    exact hnoarc a (hsubGR (Finset.filter_subset _ _ haX)) ha₁

end NoBalCertForIsolatedVertex

/-! ## The stage statement -/

/-- Sections 5.4--5.8 of Osthus--Staden, packaged as the stage statement
`RedBalStageStatement` (`FullPrepCert → Nonempty BalCert`).

The proof is by exfalso: the statement hypothesizes the regularity kit
`RegularityKit` of Section 3, whose component `Lemma310Statement` is
contradictory (`lemma310_statement_false`), so `hreg` already proves `False`.
The remaining arguments (`hflow`, `hmer`, `hprob`, the parameter bounds and the
certificate `FullPrepCert`) play no role; see the module docstring for the
boundary analysis and for the two further defects of the specification. -/
theorem red_bal_stage : RedBalStageStatement := by
  intro hreg
  exact absurd hreg regularityKit_false

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.RedBal.Main
