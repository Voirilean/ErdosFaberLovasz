import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux

/-!
# Flat split contract for `EFL_HC_S9_ABSORB`

Splits `HardChordFromBalExcStatement` into two independent flat sub-cards:
1. `HardChordAbsorberBuildStatement` (`EFL_HC_S9_ABSORB_BUILD`): constructs the
   `V0`-biregular hard-regime chord absorber `CA = Bc ∪ Bu ∪ Be ⊆ D` together with
   its structural certificate `Section9AbsorberCert`.
2. `HardChordAbsorbFromCertStatement` (`EFL_HC_S9_ABSORB_DECOMP`): absorbs any
   disjoint `k`-regular `H ⊆ D` (`1 ≤ k ≤ γ n`, no arcs inside `V0`) into `rE + k`
   directed Hamilton cycles of `(CA \ H1) ∪ H` while leaving a `(rCA - rE)`-regular
   pure `V \ V0` cyclic blow-up `H1 ⊆ CA`.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbAux

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux

/-- A single vertex-disjoint realization `P` of the `i`-th chord sequence of a universal
walk `U`: no `V0`-incident arcs, `dOut P v + dIn P v ≤ 1` for every vertex `v`, and exact
cluster out/in counts matching `chordSeqOut` and `chordSeqIn`. -/
def IsChordSeqCopy {V : Type} [Fintype V] [DecidableEq V]
    {L : ℕ} (hL : 0 < L) (V0 : Finset V) (Vc : Fin L → Finset V)
    {R : Finset (Fin L × Fin L)} {ν' : ℝ} {ℓ0 : ℕ}
    (U : IsUniversalWalk hL R ν' ℓ0) (i : Fin L) (P : Finset (V × V)) : Prop :=
  (∀ u v : V, (u, v) ∈ P → u ∉ V0 ∧ v ∉ V0) ∧
  (∀ v : V, dOut P v + dIn P v ≤ 1) ∧
  (∀ c : Fin L, clusterOut Vc P c = chordSeqOut hL U.len U.seq i c) ∧
  (∀ c : Fin L, clusterIn Vc P c = chordSeqIn hL U.len U.seq i c)

/-- Explicit structural certificate for the Section 9 hard-regime chord absorber
`CA = Bc ∪ Bu ∪ Be ⊆ D`:
- `Be` is the disjoint union of `rE` acyclic complete exceptional layers `E j`;
- `Bu` is a cluster-balanced disjoint union of `w0 i ≥ Nu` copies of each chord sequence
  of the universal walk `U`;
- `Bc` is a pure cyclic blow-up slice with minimum semidegree `≥ (η / 4) m`, pre-known
  `E j`-avoidance `≥ (η / 8) m`, 3-step expansion, and large-set density. -/
structure Section9AbsorberCert {V : Type} [Fintype V] [DecidableEq V]
    {L : ℕ} (hL : 0 < L) (m : ℕ) (d η γ : ℝ) (n : ℕ)
    (D : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (R : Finset (Fin L × Fin L)) (ν : ℝ) (ℓ0 : ℕ)
    (U : IsUniversalWalk hL R (ν / 2) ℓ0)
    (CA : Finset (V × V)) (rCA rE : ℕ) where
  hCA_sub : CA ⊆ D
  hrE_pos : 1 ≤ rE
  hrE_lt_rCA : rE < rCA
  hrCA_le : (rCA : ℝ) ≤ η * (m : ℝ)
  hbireg : IsV0Biregular V0 CA rCA rE
  hrE_gamma_le : (rE : ℝ) + γ * (n : ℝ) ≤ (η * d ^ 2 / 4096) * (m : ℝ)
  hgamma_le_rE : 100 * γ * (n : ℝ) ≤ (rE : ℝ)
  Be : Finset (V × V)
  Bu : Finset (V × V)
  Bc : Finset (V × V)
  hdisj_e_u : Disjoint Be Bu
  hdisj_e_c : Disjoint Be Bc
  hdisj_u_c : Disjoint Bu Bc
  hCA_eq : CA = Bc ∪ Bu ∪ Be
  E : Fin rE → Finset (V × V)
  hE_disj : ∀ j1 j2 : Fin rE, j1 ≠ j2 → Disjoint (E j1) (E j2)
  hBe_eq : Be = Finset.univ.biUnion E
  hE_full : ∀ j : Fin rE, FullException V0 (E j)
  hE_acyc : ∀ j : Fin rE, ∀ v : V, v ∉ V0 → dOut (E j) v + dIn (E j) v ≤ 1
  hBe_off : ∀ v : V, v ∉ V0 → dOut Be v ≤ rE / 16 + 1 ∧ dIn Be v ≤ rE / 16 + 1
  Nu : ℕ
  hNu_ge : 4 * (rE + 1) * (V0.card + 1) + 4 * Nat.ceil (γ * (n : ℝ)) * n ≤ Nu
  w0 : Fin L → ℕ
  hw0_ge : ∀ i : Fin L, Nu ≤ w0 i
  P : ∀ i : Fin L, Fin (w0 i) → Finset (V × V)
  hP_disj : ∀ (i1 i2 : Fin L) (t1 : Fin (w0 i1)) (t2 : Fin (w0 i2)),
    (⟨i1, t1⟩ : Sigma fun i => Fin (w0 i)) ≠ ⟨i2, t2⟩ → Disjoint (P i1 t1) (P i2 t2)
  hBu_eq : Bu = Finset.univ.biUnion (fun i : Fin L => Finset.univ.biUnion (P i))
  hP_copy : ∀ (i : Fin L) (t : Fin (w0 i)), IsChordSeqCopy hL V0 Vc U i (P i t)
  hBu_bal : ∀ c : Fin L,
    clusterOut Vc (Be ∪ Bu) c = clusterIn Vc (Be ∪ Bu) (cycSucc hL c)
  hBc_pure : ∀ u v : V, (u, v) ∈ Bc → ∃ i : Fin L, u ∈ Vc i ∧ v ∈ Vc (cycSucc hL i)
  hBc_deg : ∀ v : V, v ∉ V0 →
    (η / 4) * (m : ℝ) ≤ (dOut Bc v : ℝ) ∧ (η / 4) * (m : ℝ) ≤ (dIn Bc v : ℝ)
  hBc_avoid_E_out : ∀ (j : Fin rE) (i : Fin L) (u : V), u ∈ Vc i →
    (η / 8) * (m : ℝ) ≤
      (((Vc (cycSucc hL i)).filter (fun w =>
        (u, w) ∈ Bc ∧ dOut (E j) w = 0 ∧ dIn (E j) w = 0)).card : ℝ)
  hBc_avoid_E_in : ∀ (j : Fin rE) (i : Fin L) (w : V), w ∈ Vc (cycSucc hL i) →
    (η / 8) * (m : ℝ) ≤
      (((Vc i).filter (fun u =>
        (u, w) ∈ Bc ∧ dOut (E j) u = 0 ∧ dIn (E j) u = 0)).card : ℝ)
  hBc_exp_out : ∀ (i : Fin L) (S : Finset V), S ⊆ Vc i →
    (η / 16) * (m : ℝ) ≤ (S.card : ℝ) →
    (d / 4) * (m : ℝ) ≤
      (((Vc (cycSucc hL i)).filter (fun w => ∃ u ∈ S, (u, w) ∈ Bc)).card : ℝ)
  hBc_exp_in : ∀ (i : Fin L) (T : Finset V), T ⊆ Vc (cycSucc hL i) →
    (η / 16) * (m : ℝ) ≤ (T.card : ℝ) →
    (d / 4) * (m : ℝ) ≤
      (((Vc i).filter (fun u => ∃ w ∈ T, (u, w) ∈ Bc)).card : ℝ)
  hBc_dense : ∀ (i : Fin L) (S T : Finset V),
    S ⊆ Vc i → T ⊆ Vc (cycSucc hL i) →
    (d / 8) * (m : ℝ) ≤ (S.card : ℝ) → (d / 8) * (m : ℝ) ≤ (T.card : ℝ) →
    (η * d ^ 2 / 1024) * (m : ℝ) ^ 2 ≤ (pairArcCard Bc S T : ℝ)

/-- **Child 1 (`EFL_HC_S9_ABSORB_BUILD`)**: constructs `CA` and `Section9AbsorberCert`
from `ChordBalanceStatement` and `V0BiregularExceptionalStatement`. -/
def HardChordAbsorberBuildStatement : Prop :=
  ChordBalanceStatement → V0BiregularExceptionalStatement →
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
    IsSuperregularBlowupSetup α ν τ ε d L m (by omega) D V0 Vc R →
    (4 : ℝ) * (L : ℝ) ≤ (m : ℝ) →
    (δ0 / 2) * (n : ℝ) < (r : ℝ) →
  ∃ (CA : Finset (V × V)) (rCA rE ℓ0 : ℕ)
    (U : IsUniversalWalk (by omega : 0 < L) R (ν / 2) ℓ0),
    Nonempty (Section9AbsorberCert (by omega : 0 < L) m d η γ n D V0 Vc R ν ℓ0 U CA rCA rE)

/-- **Child 2 (`EFL_HC_S9_ABSORB_DECOMP`)**: absorbs any disjoint `k`-regular `H ⊆ D`
(`1 ≤ k ≤ γ n`, no arcs inside `V0`) into `rE + k` directed Hamilton cycles using
`Section9AbsorberCert`, leaving a `(rCA - rE)`-regular pure `V \ V0` cyclic blow-up
`H1 ⊆ CA`. -/
def HardChordAbsorbFromCertStatement : Prop :=
  ChordBalanceStatement →
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ τ : ℝ, 0 < τ → τ ≤ α / 8 → τ ≤ 1 / 6 →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ δ0 : ℝ, 0 < δ0 → δ0 < 1 →
  ∀ d : ℝ, 0 < d → d < 1 →
  ∀ L1 : ℕ, 7 ≤ L1 →
  ∀ η : ℝ, 0 < η → η ≤ δ0 / 4 →
  ∀ γ : ℝ, 0 < γ → γ ≤ δ0 / 2 →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D →
    IsRobustOutExpander ν τ D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) →
    IsDigraphRegular D r →
  ∀ ε : ℝ, 0 < ε → ε ≤ δ0 / 4 →
  ∀ V0 : Finset V, ∀ L m : ℕ, ∀ Vc : Fin L → Finset V, ∀ R : Finset (Fin L × Fin L),
  ∀ hL7 : 7 ≤ L, L ≤ L1 →
    IsSuperregularBlowupSetup α ν τ ε d L m (by omega) D V0 Vc R →
    (4 : ℝ) * (L : ℝ) ≤ (m : ℝ) →
    (δ0 / 2) * (n : ℝ) < (r : ℝ) →
  ∀ (CA : Finset (V × V)) (rCA rE ℓ0 : ℕ)
    (U : IsUniversalWalk (by omega : 0 < L) R (ν / 2) ℓ0),
    Section9AbsorberCert (by omega : 0 < L) m d η γ n D V0 Vc R ν ℓ0 U CA rCA rE →
  ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ γ * (n : ℝ) →
  ∀ H : Finset (V × V),
    H ⊆ D → Disjoint H CA → IsDigraphRegular H k →
    (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) →
  ∃ H1 : Finset (V × V),
    H1 ⊆ CA ∧ IsPureCyclicBlowup (by omega : 0 < L) V0 Vc H1 (rCA - rE) ∧
    HasDirHamiltonDecomposition ((CA \ H1) ∪ H) (rE + k)

end ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbAux
