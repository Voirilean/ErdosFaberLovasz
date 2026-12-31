import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux

/-!
# V2 flat split contract for `EFL_HC_S9_ABSORB_CLOSE`

Replaces the rolled-back `EFL_HC_S9_CLOSE_LAYERS` child by isolating a clean layered
universal-walk chord-bundle certificate `CleanBuCert` (`EFL_HC_S9_CLOSE_CLEAN_BU`) before
layer absorption (`EFL_HC_S9_CLOSE_CLEAN_LAYERS`), while reusing the already-completed
mainline `Slice.close_slice` and `Ham.close_ham` directly in the parent reduction.

1. `CleanBuBuildStatement` (`EFL_HC_S9_CLOSE_CLEAN_BU`): given any `BalancedNonCyclicCert` `C`,
   builds a replacement `BalancedNonCyclicCert` `C'` with the same `(E, Q, Be, Bq)` whose
   chord-bundle family `C'.Bu` is partitioned into `rE - rE / 2` layers `layerBu b0 C'.P j`
   (`j ∈ [rE / 2, rE)`), each vertex-disjoint from `E j ∪ Q j`, with
   `b0 ∈ [(closeRhoCA d η * d * ν / (2000 * L)) * m, (closeRhoCA d η * d * ν / (1000 * L)) * m]`
   copies of every chord sequence per layer (independent of `γ`).
2. `CleanLayersStatement` (`EFL_HC_S9_CLOSE_CLEAN_LAYERS`): given `ChordBalanceStatement`,
   `C'` with `CleanBuCert`, `GoodCyclicSliceCert` `Bc` for `C'`, and any disjoint `k`-regular
   `H ⊆ D` (`1 ≤ k ≤ γ n` with `γ ≤ closeGammaMaxV2`, no arcs inside `V0`), partitions
   `(C'.Be ∪ C'.Bq ∪ C'.Bu) ∪ H` into `rE + k` pairwise arc-disjoint acyclic cluster-balanced
   layers covering `V0` with degree 1 and preserving `Bc`- and `D`-neighborhood avoidance.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV2Aux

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
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux

/-- Tighter upper bound on `γ` ensuring `k ≤ γ n` is tiny compared to `b0` and `rE`. -/
noncomputable def closeGammaMaxV2 (δ0 d η ν : ℝ) (L1 : ℕ) : ℝ :=
  min (closeGammaMax δ0 d η L1)
    (closeRhoE δ0 d η * closeRhoCA d η * d * ν / (100000000 * (L1 : ℝ) ^ 3))

/-- The chord-bundle slice assigned to layer `j : Fin rE`: empty for `j < rE / 2`, and
the union of `b0` consecutive chord-sequence bundles `P i s` across all `i : Fin L` for
`j ≥ rE / 2`. -/
def layerBu {V : Type} [DecidableEq V] {L rE Nu : ℕ}
    (b0 : ℕ) (P : Fin L → Fin Nu → Finset (V × V)) (j : Fin rE) : Finset (V × V) :=
  if rE / 2 ≤ j.1 then
    Finset.univ.biUnion fun i : Fin L =>
      (Finset.univ.filter fun s : Fin Nu =>
        (j.1 - rE / 2) * b0 ≤ s.1 ∧ s.1 < (j.1 - rE / 2 + 1) * b0).biUnion (P i)
  else ∅

/-- Certificate that `C'` is a clean-layered chord-bundle replacement of `C`: it preserves
`(E, Q, Be, Bq)` verbatim, sets `C'.Nu = (rE - rE / 2) * b0` with `b0 = Θ(closeRhoCA d η * d * ν * m / L)`,
and ensures each `layerBu b0 C'.P j` is vertex-disjoint from `C'.E j ∪ C'.Q j` and touches
few vertices in every cluster `Vc c`. -/
structure CleanBuCert {V : Type} [Fintype V] [DecidableEq V]
    {L : ℕ} (hL : 0 < L) (m : ℕ) (d η γ : ℝ) (n : ℕ)
    (D : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (R : Finset (Fin L × Fin L)) (ν : ℝ) (ℓ0 : ℕ)
    (U : IsUniversalWalk hL R (ν / 2) ℓ0) (rE : ℕ)
    (C C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (b0 : ℕ) : Prop where
  hE_eq : C'.E = C.E
  hQ_eq : C'.Q = C.Q
  hBe_eq : C'.Be = C.Be
  hBq_eq : C'.Bq = C.Bq
  hNu_eq : C'.Nu = (rE - rE / 2) * b0
  hb0_ge : (closeRhoCA d η * d * ν / (2000 * (L : ℝ))) * (m : ℝ) ≤ (b0 : ℝ)
  hb0_le : (b0 : ℝ) ≤ (closeRhoCA d η * d * ν / (1000 * (L : ℝ))) * (m : ℝ)
  hlayer_vdisj : ∀ (j : Fin rE) (v : V), v ∉ V0 →
    dOut (C'.E j ∪ C'.Q j ∪ layerBu b0 C'.P j) v +
    dIn (C'.E j ∪ C'.Q j ∪ layerBu b0 C'.P j) v ≤ 1
  hlayer_vc_card : ∀ (j : Fin rE) (c : Fin L),
    (((Vc c).filter (fun w =>
      0 < dOut (layerBu b0 C'.P j) w ∨ 0 < dIn (layerBu b0 C'.P j) w)).card : ℝ) ≤
      (closeRhoCA d η * d / 64) * (m : ℝ)

/-- Child 1 (`EFL_HC_S9_CLOSE_CLEAN_BU`): constructs a clean-layered replacement `C'`
for any `BalancedNonCyclicCert` `C`. -/
def CleanBuBuildStatement : Prop :=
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
    IsSuperregularBlowupSetup α ν τ ε d L m (by omega) D V0 Vc R →
    (4 : ℝ) * (L : ℝ) ≤ (m : ℝ) →
    (δ0 / 2) * (n : ℝ) < (r : ℝ) →
  ∀ γ : ℝ, 0 < γ → γ ≤ closeGammaMaxV2 δ0 d η ν L1 →
  ∀ (rE ℓ0 : ℕ) (U : IsUniversalWalk (by omega : 0 < L) R (ν / 2) ℓ0),
    (closeRhoE δ0 d η / 4) * (m : ℝ) ≤ (rE : ℝ) → (rE : ℝ) ≤ closeRhoE δ0 d η * (m : ℝ) →
  ∀ C : BalancedNonCyclicCert (by omega : 0 < L) m d γ n D V0 Vc R ν ℓ0 U rE,
  ∃ C' : BalancedNonCyclicCert (by omega : 0 < L) m d γ n D V0 Vc R ν ℓ0 U rE,
  ∃ b0 : ℕ,
    CleanBuCert (by omega : 0 < L) m d η γ n D V0 Vc R ν ℓ0 U rE C C' b0

/-- Child 2 (`EFL_HC_S9_CLOSE_CLEAN_LAYERS`): partitions `(C'.Be ∪ C'.Bq ∪ C'.Bu) ∪ H`
into `rE + k` acyclic cluster-balanced layers using `CleanBuCert`. -/
def CleanLayersStatement : Prop :=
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
  ∀ γ : ℝ, 0 < γ → γ ≤ closeGammaMaxV2 δ0 d η ν L1 →
  ∀ (rE ℓ0 : ℕ) (U : IsUniversalWalk (by omega : 0 < L) R (ν / 2) ℓ0),
    (closeRhoE δ0 d η / 4) * (m : ℝ) ≤ (rE : ℝ) → (rE : ℝ) ≤ closeRhoE δ0 d η * (m : ℝ) →
  ∀ C' : BalancedNonCyclicCert (by omega : 0 < L) m d γ n D V0 Vc R ν ℓ0 U rE,
  ∀ b0 : ℕ,
    CleanBuCert (by omega : 0 < L) m d η γ n D V0 Vc R ν ℓ0 U rE C' C' b0 →
  ∀ Bc : Finset (V × V), ∀ rCA : ℕ,
    GoodCyclicSliceCert (by omega : 0 < L) m d η γ n D V0 Vc R ν ℓ0 U rE C' Bc rCA →
  ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ γ * (n : ℝ) →
  ∀ H : Finset (V × V),
    H ⊆ D → Disjoint H (Bc ∪ (C'.Be ∪ C'.Bq ∪ C'.Bu)) → IsDigraphRegular H k →
    (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) →
  ∃ P : Fin (rE + k) → Finset (V × V),
    (∀ j1 j2 : Fin (rE + k), j1 ≠ j2 → Disjoint (P j1) (P j2)) ∧
    Finset.univ.biUnion P = (C'.Be ∪ C'.Bq ∪ C'.Bu) ∪ H ∧
    (∀ j : Fin (rE + k), NoClosedCycle (P j)) ∧
    (∀ j : Fin (rE + k), ∀ v ∈ V0, dOut (P j) v = 1 ∧ dIn (P j) v = 1) ∧
    (∀ j : Fin (rE + k), ∀ v ∉ V0, dOut (P j) v ≤ 1 ∧ dIn (P j) v ≤ 1) ∧
    (∀ j : Fin (rE + k), ∀ c : Fin L,
      clusterOut Vc (P j) c = clusterIn Vc (P j) (cycSucc (by omega : 0 < L) c)) ∧
    (∀ j : Fin (rE + k), ∀ i : Fin L, ∀ u ∈ Vc i,
      (closeRhoCA d η * d / 16) * (m : ℝ) ≤
        (((Vc (cycSucc (by omega : 0 < L) i)).filter (fun w =>
          (u, w) ∈ Bc ∧ dOut (P j) w = 0 ∧ dIn (P j) w = 0)).card : ℝ)) ∧
    (∀ j : Fin (rE + k), ∀ i : Fin L, ∀ w ∈ Vc (cycSucc (by omega : 0 < L) i),
      (closeRhoCA d η * d / 16) * (m : ℝ) ≤
        (((Vc i).filter (fun u =>
          (u, w) ∈ Bc ∧ dOut (P j) u = 0 ∧ dIn (P j) u = 0)).card : ℝ)) ∧
    (∀ j : Fin (rE + k), ∀ i : Fin L, ∀ u ∈ Vc i,
      (d / 4) * (m : ℝ) ≤
        (((Vc (cycSucc (by omega : 0 < L) i)).filter (fun w =>
          (u, w) ∈ D ∧ dOut (P j) w = 0 ∧ dIn (P j) w = 0)).card : ℝ)) ∧
    (∀ j : Fin (rE + k), ∀ i : Fin L, ∀ w ∈ Vc (cycSucc (by omega : 0 < L) i),
      (d / 4) * (m : ℝ) ≤
        (((Vc i).filter (fun u =>
          (u, w) ∈ D ∧ dOut (P j) u = 0 ∧ dIn (P j) u = 0)).card : ℝ))

end ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV2Aux
