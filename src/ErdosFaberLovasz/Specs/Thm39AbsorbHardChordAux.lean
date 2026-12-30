import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
import ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux

/-!
# Auxiliary contracts for the hard-regime chord absorber (Kühn–Osthus §9, Lemmas 9.2–9.7)
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAux

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbTauCoreStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux

/-- Common hypotheses of the hard-regime chord-absorber step, shared by both sub-cards. -/
structure HardChordHyps {V : Type} [Fintype V] [DecidableEq V]
    (α ν τ δ0 d ε η : ℝ) (n L m r : ℕ) (hL : 0 < L)
    (D : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (R : Finset (Fin L × Fin L)) : Prop where
  /-- the vertex set has cardinality `n` -/
  hncard : Fintype.card V = n
  /-- `D` is loopless -/
  hDloop : IsLooplessDigraph D
  /-- `D` is a robust `(ν, τ)`-outexpander -/
  hDrob : IsRobustOutExpander ν τ D
  /-- `r` is linear in `n` -/
  hrge : α * (n : ℝ) ≤ (r : ℝ)
  /-- `D` is `r`-regular -/
  hDreg : IsDigraphRegular D r
  /-- the `(ε, ≥ d)`-superregular cyclic blow-up setup -/
  hsetup : IsSuperregularBlowupSetup α ν τ ε d L m hL D V0 Vc R
  /-- the clusters are large compared to their number -/
  h4L : (4 : ℝ) * (L : ℝ) ≤ (m : ℝ)
  /-- the hard regime -/
  hhard : (δ0 / 2) * (n : ℝ) < (r : ℝ)

/-- **The biregular chord-absorber certificate** (Kühn–Osthus §9, Lemma 9.4 in
`(rCA, rCA - d1)`-biregular form).  Besides the `(rCA, rCA - d1)`-biregularity of `CA`
and the degree bound `rCA ≤ η m`, it records the blow-up decomposition
`CA = Ac ∪ Au ∪ Ae` of Kühn–Osthus (CA1)–(CA3):

* `Ac` is the blow-up `B(C)` of the cluster cycle: all its arcs run from `Vc i` to
  `Vc (i + 1)`, it has degree `rc` outside `V0`, no arc is incident with `V0`, and
  every cyclic pair `(Vc i, Vc (i + 1))` is `(εA, dA)`-superregular in `Ac`;
* `Au` is the blow-up `B(U')` of the universal walk `U`: all its arcs run along the
  subcluster walk of the fine setup, it has degree `ru` outside `V0` and no arc is
  incident with `V0`;
* `Ae` is the exceptional part `CAexc`: all its arcs are incident with `V0`, it has
  degree `rCA - d1` on `V0` and degree `re` outside `V0`. -/
structure BiregularChordCert {V : Type} [Fintype V] [DecidableEq V]
    {L m ℓ0 : ℕ} {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)}
    {ν' : ℝ} {hL : 0 < L} (U : IsUniversalWalk hL R ν' ℓ0)
    (D : Finset (V × V)) (F : FineChordSetup (m := m) (V0 := V0) (Vc := Vc) D U)
    (CA : Finset (V × V)) (rCA d1 : ℕ) (η : ℝ) where
  /-- `CA` is a subdigraph of `D` -/
  cert_sub : CA ⊆ D
  /-- `CA` is `(rCA, rCA - d1)`-biregular with respect to `V0` -/
  cert_bireg : IsV0Biregular V0 CA rCA (rCA - d1)
  /-- the residual degree `d1` is admissible -/
  cert_d1 : 1 ≤ d1 ∧ d1 ≤ rCA
  /-- the absorber degree is at most `η m` -/
  cert_rCA : (rCA : ℝ) ≤ η * (m : ℝ)
  /-- the blow-up `B(C)` of the cluster cycle -/
  Ac : Finset (V × V)
  /-- the blow-up `B(U')` of the universal walk -/
  Au : Finset (V × V)
  /-- the exceptional part `CAexc` -/
  Ae : Finset (V × V)
  /-- degree of `Ac` outside `V0` -/
  rc : ℕ
  /-- degree of `Au` outside `V0` -/
  ru : ℕ
  /-- degree of `Ae` outside `V0` -/
  re : ℕ
  /-- all three parts are subdigraphs of `D` -/
  parts_sub : Ac ⊆ D ∧ Au ⊆ D ∧ Ae ⊆ D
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
  /-- every arc of `Au` runs along the subcluster walk -/
  Au_walk : ∀ a ∈ Au, ∃ k : Fin (ℓ0 * L),
    a.1 ∈ F.walk.sub (F.walk.visit k).1 (F.walk.visit k).2 ∧
    a.2 ∈ F.walk.sub (F.walk.visit (nextIdx (ℓ0 * L) U.hN k)).1
               (F.walk.visit (nextIdx (ℓ0 * L) U.hN k)).2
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

/-- **Construction of the biregular chord absorber** (Kühn–Osthus §9, Lemmas 9.2–9.4
together with the exceptional factors of §7.3): for every universal walk `U` with
parameter `ℓ0 ≥ 144 / ν²` there is a `V0`-biregular chord absorber `CA` of degree
`rCA ≤ η m` carrying the certificate `BiregularChordCert`. -/
def BiregularChordBuildStatement : Prop :=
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
  ∃ ℓ0 : ℕ, (144 / ν ^ 2 : ℝ) ≤ (ℓ0 : ℝ) ∧
  ∃ U : IsUniversalWalk (by omega : 0 < L) R (ν / 2) ℓ0,
  ∃ F : FineChordSetup (m := m) (V0 := V0) (Vc := Vc) D U,
  ∃ CA : Finset (V × V), ∃ rCA d1 : ℕ,
    Nonempty (BiregularChordCert (m := m) (V0 := V0) (Vc := Vc) U D F CA rCA d1 η)

/-- **Chord absorption from a biregular certificate** (Kühn–Osthus §9, Lemmas 9.5–9.7):
every admissible `k`-regular `H ⊆ D` disjoint from `CA` (with no arcs inside `V0`)
can be absorbed by removing from `CA` a `d1`-regular pure `V \ V0` cyclic blow-up
`H1` so that `(CA \ H1) ∪ H` has a directed Hamilton decomposition. -/
def BiregularChordAbsorbStatement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ τ : ℝ, 0 < τ → τ ≤ α / 8 → τ ≤ 1 / 6 →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ δ0 : ℝ, 0 < δ0 → δ0 < 1 →
  ∀ d : ℝ, 0 < d → d < 1 →
  ∀ L0 : ℕ, ∀ hL0_7 : 7 ≤ L0,
  ∀ ε0 : ℝ, 0 < ε0 → ε0 < 1 → ε0 ≤ δ0 / 4 →
  ∀ L1 : ℕ, ∀ hL0L1 : L0 ≤ L1,
  ∀ η : ℝ, 0 < η → η ≤ δ0 / 4 →
  ∀ γ : ℝ, 0 < γ → γ ≤ δ0 / 2 →
  ∀ n0 : ℕ, 3 ≤ n0 → ∀ n : ℕ, n0 ≤ n →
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
  ∀ ℓ0 : ℕ,
  ∀ U : IsUniversalWalk (by omega : 0 < L) R (ν / 2) ℓ0,
  ∀ F : FineChordSetup (m := m) (V0 := V0) (Vc := Vc) D U,
  ∀ CA : Finset (V × V), ∀ rCA d1 : ℕ,
    ∀ cert : BiregularChordCert (m := m) (V0 := V0) (Vc := Vc) U D F CA rCA d1 η,
  ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ γ * (n : ℝ) →
  ∀ H : Finset (V × V),
    H ⊆ D → Disjoint H CA → IsDigraphRegular H k →
    (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) →
    ∃ H1 : Finset (V × V),
      H1 ⊆ CA ∧ IsPureCyclicBlowup (by omega : 0 < L) V0 Vc H1 d1 ∧
      HasDirHamiltonDecomposition ((CA \ H1) ∪ H) (rCA - d1 + k)

end ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAux
