import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux

/-!
# V2 flat split contract for `EFL_HC_S9_ABSORB`

Splits `HardChordFromBalExcStatement` cleanly into two independent flat sub-cards
without hardcoding `Bc` density bounds against `η` or leaving `Bu` degrees unbounded:

1. `HardChordNonCyclicBuildStatement` (`EFL_HC_S9_ABSORB_NONCYC`): given
   `V0BiregularExceptionalStatement` and an upper density target `ρE ∈ (0, δ0 / 4]`,
   constructs the balanced non-cyclic core `(Be, Bq, Bu) ⊆ D` with `rE = 2^t` layers
   in `[(ρE / 4) * m, ρE * m]`, dyadic prefix bounds on `E`, prefix bounds on `Q`,
   per-layer cluster balance of `E j ∪ Q j`, `D`-neighborhood avoidance for every `E j ∪ Q j`,
   self-balanced universal-walk chord bundles `Bu`, and total non-cyclic semidegree `≤ rE / 2`.
2. `HardChordCloseFromNonCyclicStatement` (`EFL_HC_S9_ABSORB_CLOSE`): given
   `ChordBalanceStatement`, chooses `ρE` and `γ_max` (depending on `L1` and `η`), builds
   the complementing pure cyclic slice `Bc ⊆ D \ (Be ∪ Bq ∪ Bu)` with exact degree
   `rCA - d(Be ∪ Bq ∪ Bu)`, and absorbs every disjoint `k`-regular `H ⊆ D` (`1 ≤ k ≤ γ n`,
   no arcs inside `V0`) into `rE + k` directed Hamilton cycles of `(CA \ H1) ∪ H` while
   leaving a `(rCA - rE)`-regular pure cyclic blow-up `H1 ⊆ CA`.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux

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
def IsChordSeqCopyV2 {V : Type} [Fintype V] [DecidableEq V]
    {L : ℕ} (hL : 0 < L) (V0 : Finset V) (Vc : Fin L → Finset V)
    {R : Finset (Fin L × Fin L)} {ν' : ℝ} {ℓ0 : ℕ}
    (U : IsUniversalWalk hL R ν' ℓ0) (i : Fin L) (P : Finset (V × V)) : Prop :=
  (∀ u v : V, (u, v) ∈ P → u ∉ V0 ∧ v ∉ V0) ∧
  (∀ v : V, dOut P v + dIn P v ≤ 1) ∧
  (∀ c : Fin L, clusterOut Vc P c = chordSeqOut hL U.len U.seq i c) ∧
  (∀ c : Fin L, clusterIn Vc P c = chordSeqIn hL U.len U.seq i c)

/-- Certificate for the balanced non-cyclic core `(Be, Bq, Bu) ⊆ D` of the Section 9
hard-regime chord absorber:
- `Be = ⋃_{j : Fin rE} E j` consists of `rE = 2^t ≥ 256` arc-disjoint acyclic complete
  exceptional layers with dyadic block bound `dOut + dIn ≤ 2^q / 8 + 2`;
- `Bq = ⋃_{j : Fin rE} Q j` consists of `rE` arc-disjoint matchings on `V \ V0`, each
  vertex-disjoint from `E j` so `E j ∪ Q j` is an acyclic cluster-balanced linear forest
  avoiding at least `(d / 2) * m` cyclic `D`-neighbors of every vertex, with prefix bound
  `dOut + dIn ≤ s / 5 + 2`;
- `Bu` is a disjoint union of `Nu` self-balanced bundles of chord-sequence copies of `U`,
  with `dOut Bu v + dIn Bu v ≤ rE / 16`;
- the combined non-cyclic core `Be ∪ Bq ∪ Bu` has semidegree `≤ rE / 2` on `V \ V0`. -/
structure BalancedNonCyclicCert {V : Type} [Fintype V] [DecidableEq V]
    {L : ℕ} (hL : 0 < L) (m : ℕ) (d γ : ℝ) (n : ℕ)
    (D : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (R : Finset (Fin L × Fin L)) (ν : ℝ) (ℓ0 : ℕ)
    (U : IsUniversalWalk hL R (ν / 2) ℓ0) (rE : ℕ) where
  t : ℕ
  hrE_pow : rE = 2 ^ t
  hrE_ge : 256 ≤ rE
  Be : Finset (V × V)
  Bq : Finset (V × V)
  Bu : Finset (V × V)
  hBe_sub : Be ⊆ D
  hBq_sub : Bq ⊆ D
  hBu_sub : Bu ⊆ D
  hdisj_e_q : Disjoint Be Bq
  hdisj_e_u : Disjoint Be Bu
  hdisj_q_u : Disjoint Bq Bu
  hBq_noV0 : ∀ a ∈ Bq, a.1 ∉ V0 ∧ a.2 ∉ V0
  hBu_noV0 : ∀ a ∈ Bu, a.1 ∉ V0 ∧ a.2 ∉ V0
  E : Fin rE → Finset (V × V)
  hE_disj : ∀ j1 j2 : Fin rE, j1 ≠ j2 → Disjoint (E j1) (E j2)
  hBe_eq : Be = Finset.univ.biUnion E
  hE_full : ∀ j : Fin rE, FullException V0 (E j)
  hE_acyc : ∀ j : Fin rE, ∀ v : V, v ∉ V0 → dOut (E j) v + dIn (E j) v ≤ 1
  hE_dyadic : ∀ (q b : ℕ), (b + 1) * 2 ^ q ≤ rE → ∀ v : V, v ∉ V0 →
    dOut ((Finset.univ.filter (fun j : Fin rE => b * 2 ^ q ≤ j.1 ∧ j.1 < (b + 1) * 2 ^ q)).biUnion E) v +
    dIn ((Finset.univ.filter (fun j : Fin rE => b * 2 ^ q ≤ j.1 ∧ j.1 < (b + 1) * 2 ^ q)).biUnion E) v ≤
    2 ^ q / 8 + 2
  Q : Fin rE → Finset (V × V)
  hQ_disj : ∀ j1 j2 : Fin rE, j1 ≠ j2 → Disjoint (Q j1) (Q j2)
  hBq_eq : Bq = Finset.univ.biUnion Q
  hQ_acyc : ∀ j : Fin rE, ∀ v : V, dOut (Q j) v + dIn (Q j) v ≤ 1
  hEQ_vdisj : ∀ j : Fin rE, ∀ v : V, v ∉ V0 → dOut (E j ∪ Q j) v + dIn (E j ∪ Q j) v ≤ 1
  hEQ_bal : ∀ (j : Fin rE) (c : Fin L),
    clusterOut Vc (E j ∪ Q j) c = clusterIn Vc (E j ∪ Q j) (cycSucc hL c)
  hQ_prefix : ∀ (s : ℕ), s ≤ rE → ∀ v : V, v ∉ V0 →
    dOut ((Finset.univ.filter (fun j : Fin rE => j.1 < s)).biUnion Q) v +
    dIn ((Finset.univ.filter (fun j : Fin rE => j.1 < s)).biUnion Q) v ≤ s / 5 + 2
  hEQ_avoid_D_out : ∀ (j : Fin rE) (i : Fin L) (u : V), u ∈ Vc i →
    (d / 2) * (m : ℝ) ≤
      (((Vc (cycSucc hL i)).filter (fun w =>
        (u, w) ∈ D ∧ dOut (E j ∪ Q j) w = 0 ∧ dIn (E j ∪ Q j) w = 0)).card : ℝ)
  hEQ_avoid_D_in : ∀ (j : Fin rE) (i : Fin L) (w : V), w ∈ Vc (cycSucc hL i) →
    (d / 2) * (m : ℝ) ≤
      (((Vc i).filter (fun u =>
        (u, w) ∈ D ∧ dOut (E j ∪ Q j) u = 0 ∧ dIn (E j ∪ Q j) u = 0)).card : ℝ)
  Nu : ℕ
  hNu_ge : 4 * (100 * Nat.ceil (γ * (n : ℝ)) + 100) * n ≤ Nu
  P : Fin L → Fin Nu → Finset (V × V)
  hP_disj : ∀ (i1 i2 : Fin L) (s1 s2 : Fin Nu),
    (i1, s1) ≠ (i2, s2) → Disjoint (P i1 s1) (P i2 s2)
  hBu_eq : Bu = Finset.univ.biUnion (fun i : Fin L => Finset.univ.biUnion (P i))
  hP_copy : ∀ (i : Fin L) (s : Fin Nu), IsChordSeqCopyV2 hL V0 Vc U i (P i s)
  hBu_deg : ∀ v : V, v ∉ V0 → dOut Bu v + dIn Bu v ≤ rE / 16
  hnoncyc_deg : ∀ v : V, v ∉ V0 →
    dOut (Be ∪ Bq ∪ Bu) v ≤ rE / 2 ∧ dIn (Be ∪ Bq ∪ Bu) v ≤ rE / 2

/-- **Child 1 (`EFL_HC_S9_ABSORB_NONCYC`)**: builds the balanced non-cyclic core
`(Be, Bq, Bu)` and its `BalancedNonCyclicCert` from `V0BiregularExceptionalStatement`. -/
def HardChordNonCyclicBuildStatement : Prop :=
  V0BiregularExceptionalStatement →
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ τ : ℝ, 0 < τ → τ ≤ α / 8 → τ ≤ 1 / 6 →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ δ0 : ℝ, 0 < δ0 → δ0 < 1 →
  ∀ d : ℝ, 0 < d → d < 1 →
  ∃ L0 : ℕ, ∃ hL0_7 : 7 ≤ L0,
  ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 < 1 ∧ ε0 ≤ δ0 / 4 ∧
  ∀ L1 : ℕ, L0 ≤ L1 →
  ∀ η : ℝ, 0 < η → η ≤ δ0 / 4 →
  ∀ ρE : ℝ, 0 < ρE → ρE ≤ δ0 / 4 →
  ∀ γ_max : ℝ, 0 < γ_max → γ_max ≤ δ0 / 2 →
  ∃ γ : ℝ, 0 < γ ∧ γ ≤ γ_max ∧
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
  ∃ (rE ℓ0 : ℕ) (U : IsUniversalWalk (by omega : 0 < L) R (ν / 2) ℓ0),
    (ρE / 4) * (m : ℝ) ≤ (rE : ℝ) ∧ (rE : ℝ) ≤ ρE * (m : ℝ) ∧
    Nonempty (BalancedNonCyclicCert (by omega : 0 < L) m d γ n D V0 Vc R ν ℓ0 U rE)

/-- **Child 2 (`EFL_HC_S9_ABSORB_CLOSE`)**: given `ChordBalanceStatement` and any
`BalancedNonCyclicCert` for `(Be, Bq, Bu)`, constructs the complementing pure cyclic
slice `Bc ⊆ D \ (Be ∪ Bq ∪ Bu)` and performs Section 9 absorption and Hamilton closing. -/
def HardChordCloseFromNonCyclicStatement : Prop :=
  ChordBalanceStatement →
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ τ : ℝ, 0 < τ → τ ≤ α / 8 → τ ≤ 1 / 6 →
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∀ δ0 : ℝ, 0 < δ0 → δ0 < 1 →
  ∀ d : ℝ, 0 < d → d < 1 →
  ∃ L0 : ℕ, ∃ hL0_7 : 7 ≤ L0,
  ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 < 1 ∧ ε0 ≤ δ0 / 4 ∧
  ∀ L1 : ℕ, L0 ≤ L1 →
  ∀ η : ℝ, 0 < η → η ≤ δ0 / 4 →
  ∃ ρE : ℝ, 0 < ρE ∧ ρE ≤ δ0 / 4 ∧
  ∃ γ_max : ℝ, 0 < γ_max ∧ γ_max ≤ δ0 / 2 ∧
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
  ∀ γ : ℝ, 0 < γ → γ ≤ γ_max →
  ∀ (rE ℓ0 : ℕ) (U : IsUniversalWalk (by omega : 0 < L) R (ν / 2) ℓ0),
    (ρE / 4) * (m : ℝ) ≤ (rE : ℝ) → (rE : ℝ) ≤ ρE * (m : ℝ) →
    BalancedNonCyclicCert (by omega : 0 < L) m d γ n D V0 Vc R ν ℓ0 U rE →
  ∃ CA : Finset (V × V), ∃ rCA d1 : ℕ,
    CA ⊆ D ∧ 1 ≤ d1 ∧ d1 ≤ rCA ∧ (rCA : ℝ) ≤ η * (m : ℝ) ∧
    IsV0Biregular V0 CA rCA (rCA - d1) ∧
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ γ * (n : ℝ) →
    ∀ H : Finset (V × V),
      H ⊆ D → Disjoint H CA → IsDigraphRegular H k →
      (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) →
      ∃ H1 : Finset (V × V),
        H1 ⊆ CA ∧ IsPureCyclicBlowup (by omega : 0 < L) V0 Vc H1 d1 ∧
        HasDirHamiltonDecomposition ((CA \ H1) ∪ H) (rCA - d1 + k)

end ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
