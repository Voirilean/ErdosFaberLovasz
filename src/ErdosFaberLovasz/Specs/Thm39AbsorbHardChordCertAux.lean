import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAux

/-!
# Auxiliary contracts for the split of `BlowupHardChordStatement` (Kühn–Osthus §9)

`BlowupHardChordStatement` (the hard-regime chord-absorber step of
Kühn–Osthus, arXiv:1202.6219, Section 9, Lemmas 9.2–9.7 and §11) is split into two
independent flat sub-cards:

1. `HardChordBuildStatement` (Kühn–Osthus §9, Lemmas 9.2–9.4): every admissible
   instance of the hard regime `(δ0 / 2) n < r` admits a chord-absorber certificate
   `HardChordCert` with a three-part blow-up decomposition `CA = Ac ∪ Au ∪ Ae`
   of `(rCA, rCA - d1)`-biregular degree split, non-degenerate cyclic part
   (`d1 < rc`) and non-trivial universal-walk part (`1 ≤ ru`).
2. `HardChordAbsorbStatement` (Kühn–Osthus §9, Lemmas 9.5–9.7): for every such
   certificate and every `k`-regular `H ⊆ D` (`1 ≤ k ≤ γ n`) disjoint from `CA`
   with no arcs inside `V0`, a `d1`-regular pure cyclic blow-up `H1 ⊆ CA` on
   `V \ V0` exists such that `(CA \ H1) ∪ H` has a directed Hamilton decomposition
   into `rCA - d1 + k` cycles.

The non-degeneracy hypotheses `d1 < rc` and `1 ≤ ru` exclude the degenerate
certificates (`CA = Ac` a single cyclic matching, `d1 = rCA = rc = 1`,
`ru = re = 0`) for which the absorption statement is false; they hold for the
chord absorbers produced by the construction of Lemmas 9.3–9.4.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCertAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreSplitAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAux

/-- A chord-absorber certificate with `V0`-biregular degree split `(rCA, rCA - d1)`
and the three-part blow-up decomposition `CA = Ac ∪ Au ∪ Ae` of Kühn–Osthus
(CA1)–(CA3) of Section 9:

* `Ac` is the blow-up of the cluster cycle: every arc runs from `Vc i` to
  `Vc (cycSucc hL i)`, no arc is incident with `V0`, it is `rc`-regular outside `V0`
  and every cyclic pair is `(εA, dA)`-superregular in `Ac`;
* `Au` is a `ru`-regular subdigraph of `D - V0` (the blow-up of a universal walk);
* `Ae` is the exceptional part: every arc of `Ae` is incident with `V0`, it is
  `(rCA - d1)`-regular on `V0` and `re`-regular outside `V0`.

The structural decomposition is non-degenerate: the cyclic part has degree strictly
larger than the residual degree `d1` and the walk part has positive degree. -/
structure HardChordCert {V : Type} [Fintype V] [DecidableEq V]
    {L m : ℕ} {hL : 0 < L} (D : Finset (V × V)) (V0 : Finset V)
    (Vc : Fin L → Finset V) (η : ℝ) (CA : Finset (V × V)) (rCA d1 : ℕ) where
  /-- `CA` is a subdigraph of `D` -/
  sub : CA ⊆ D
  /-- the residual degree `d1` is admissible -/
  d1_pos : 1 ≤ d1
  /-- the residual degree is at most `rCA` -/
  d1_le : d1 ≤ rCA
  /-- the absorber degree is at most `η m` -/
  rCA_le : (rCA : ℝ) ≤ η * (m : ℝ)
  /-- `CA` is `(rCA, rCA - d1)`-biregular with respect to `V0` -/
  bireg : IsV0Biregular V0 CA rCA (rCA - d1)
  /-- the blow-up of the cluster cycle -/
  Ac : Finset (V × V)
  /-- the blow-up of the universal walk -/
  Au : Finset (V × V)
  /-- the exceptional part -/
  Ae : Finset (V × V)
  /-- degree of `Ac` outside `V0` -/
  rc : ℕ
  /-- degree of `Au` outside `V0` -/
  ru : ℕ
  /-- degree of `Ae` outside `V0` -/
  re : ℕ
  /-- the three parts are pairwise arc-disjoint -/
  parts_disj : Disjoint Ac Au ∧ Disjoint Ac Ae ∧ Disjoint Au Ae
  /-- `CA` is the arc-disjoint union of the three parts -/
  CA_eq : CA = Ac ∪ Au ∪ Ae
  /-- the degree of `CA` outside `V0` is `rc + ru + re` -/
  deg_eq : rCA = rc + ru + re
  /-- `Ac` winds around the cluster cycle -/
  Ac_cycle : ∀ a ∈ Ac, ∃ i : Fin L, a.1 ∈ Vc i ∧ a.2 ∈ Vc (cycSucc hL i)
  /-- no arc of `Ac` is incident with `V0` -/
  Ac_noV0 : ∀ a ∈ Ac, a.1 ∉ V0 ∧ a.2 ∉ V0
  /-- `Ac` has degree `rc` outside `V0` -/
  Ac_reg : ∀ v : V, v ∉ V0 → dOut Ac v = rc ∧ dIn Ac v = rc
  /-- every cyclic pair is `(εA, dA)`-superregular in `Ac` -/
  Ac_superreg : ∃ εA dA : ℝ, 0 < εA ∧ εA < 1 ∧ 0 < dA ∧ dA < 1 ∧
    ∀ i : Fin L, IsSuperregular εA dA Ac (Vc i) (Vc (cycSucc hL i))
  /-- no arc of `Au` is incident with `V0` -/
  Au_noV0 : ∀ a ∈ Au, a.1 ∉ V0 ∧ a.2 ∉ V0
  /-- `Au` has degree `ru` outside `V0` -/
  Au_reg : ∀ v : V, v ∉ V0 → dOut Au v = ru ∧ dIn Au v = ru
  /-- every arc of `Ae` is incident with `V0` -/
  Ae_incident : ∀ a ∈ Ae, a.1 ∈ V0 ∨ a.2 ∈ V0
  /-- `Ae` has degree `rCA - d1` on `V0` -/
  Ae_regV0 : ∀ x ∈ V0, dOut Ae x = rCA - d1 ∧ dIn Ae x = rCA - d1
  /-- `Ae` has degree `re` outside `V0` -/
  Ae_reg : ∀ v : V, v ∉ V0 → dOut Ae v = re ∧ dIn Ae v = re
  /-- non-degeneracy: the cyclic blow-up part has degree strictly larger than the
  residual degree `d1` -/
  rc_gt : d1 < rc
  /-- non-degeneracy: the universal-walk part has positive degree -/
  ru_pos : 1 ≤ ru

/-- **Construction of the hard-regime chord absorber (Kühn–Osthus §9, Lemmas
9.2–9.4)**: every admissible instance of the hard regime `(δ0 / 2) n < r` admits
a chord-absorber certificate `HardChordCert`. -/
def HardChordBuildStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ τ : ℝ, 0 < τ → τ ≤ α / 8 → τ ≤ 1 / 6 →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ δ0 : ℝ, 0 < δ0 → δ0 < 1 →
  ∀ d : ℝ, 0 < d → d < 1 →
  ∃ L0 : ℕ, ∃ hL0_7 : 7 ≤ L0,
  ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 < 1 ∧ ε0 ≤ δ0 / 4 ∧
  ∀ L1 : ℕ, L0 ≤ L1 →
  ∀ η : ℝ, 0 < η → η ≤ δ0 / 4 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
    IsDigraphRegular D r →
  ∀ ε : ℝ, 0 < ε → ε ≤ ε0 →
  ∀ V0 : Finset V, ∀ L m : ℕ, ∀ Vc : Fin L → Finset V, ∀ R : Finset (Fin L × Fin L),
  ∀ hL0 : L0 ≤ L, L ≤ L1 →
    IsSuperregularBlowupSetup α ν τ ε d L m (by omega : 0 < L) D V0 Vc R →
    (4 : ℝ) * (L : ℝ) ≤ (m : ℝ) →
    (δ0 / 2) * (n : ℝ) < (r : ℝ) →
  ∃ CA : Finset (V × V), ∃ rCA d1 : ℕ,
    Nonempty (HardChordCert (m := m) (hL := (by omega : 0 < L)) D V0 Vc η CA rCA d1)

/-- **Chord absorption from a hard-regime certificate (Kühn–Osthus §9, Lemmas
9.5–9.7)**: for every certificate `HardChordCert` and every `k`-regular
`H ⊆ D` (`1 ≤ k ≤ γ n`) disjoint from `CA` with no arcs inside `V0`, a `d1`-regular
pure `V \ V0` cyclic blow-up `H1 ⊆ CA` exists such that `(CA \ H1) ∪ H` has a
directed Hamilton decomposition into `rCA - d1 + k` cycles. -/
def HardChordAbsorbStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ τ : ℝ, 0 < τ → τ ≤ α / 8 → τ ≤ 1 / 6 →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ δ0 : ℝ, 0 < δ0 → δ0 < 1 →
  ∀ d : ℝ, 0 < d → d < 1 →
  ∃ L0 : ℕ, ∃ hL0_7 : 7 ≤ L0,
  ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 < 1 ∧ ε0 ≤ δ0 / 4 ∧
  ∀ L1 : ℕ, L0 ≤ L1 →
  ∀ η : ℝ, 0 < η → η ≤ δ0 / 4 →
  ∃ γ : ℝ, 0 < γ ∧ γ ≤ δ0 / 2 ∧
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
    IsDigraphRegular D r →
  ∀ ε : ℝ, 0 < ε → ε ≤ ε0 →
  ∀ V0 : Finset V, ∀ L m : ℕ, ∀ Vc : Fin L → Finset V, ∀ R : Finset (Fin L × Fin L),
  ∀ hL0 : L0 ≤ L, L ≤ L1 →
    IsSuperregularBlowupSetup α ν τ ε d L m (by omega : 0 < L) D V0 Vc R →
    (4 : ℝ) * (L : ℝ) ≤ (m : ℝ) →
    (δ0 / 2) * (n : ℝ) < (r : ℝ) →
  ∀ CA : Finset (V × V), ∀ rCA d1 : ℕ,
    HardChordCert (m := m) (hL := (by omega : 0 < L)) D V0 Vc η CA rCA d1 →
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ γ * (n : ℝ) →
    ∀ H : Finset (V × V),
      H ⊆ D → Disjoint H CA → IsDigraphRegular H k →
      (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) →
      ∃ H1 : Finset (V × V),
        H1 ⊆ CA ∧ IsPureCyclicBlowup (by omega : 0 < L) V0 Vc H1 d1 ∧
        HasDirHamiltonDecomposition ((CA \ H1) ∪ H) (rCA - d1 + k)

end ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCertAux
