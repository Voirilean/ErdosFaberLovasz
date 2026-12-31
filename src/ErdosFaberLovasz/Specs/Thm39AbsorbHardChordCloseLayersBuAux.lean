import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseLayersAux

/-!
# Flat 2-way split contract for `EFL_HC_S9_LAYERS_BU`

Decomposes `CloseLayersBuStatement` cleanly around `FullBaseLayersCert` across all `rE + k`
layers:

1. `FullBaseLayersMixStatement` (`EFL_HC_S9_BU_MIX`): partitions `(C.Be ∪ C.Bq) ∪ H` into
   `rE + k` pairwise arc-disjoint acyclic layers `B j` with exact degree 1 on `V0`, total
   degree `≤ 1` outside `V0`, cluster imbalance `|clusterOut - clusterIn| ≤ 20`,
   `Bc`-avoidance `≥ (closeRhoCA d η * d * 3 / 40) * m`, and `D`-avoidance `≥ (d * 3 / 10) * m`.
2. `FullBuDistStatement` (`EFL_HC_S9_BU_DIST`): given `FullBaseLayersCert`, distributes the
   chord absorber `C.Bu` across all `rE + k` base layers `B j` to achieve exact cluster
   balance, `NoClosedCycle`, degree bounds, and preserved `Bc`- and `D`-neighborhood
   avoidance (`≥ 1/16` and `≥ 1/4`).
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseLayersBuAux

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
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseLayersAux

structure FullBaseLayersCert {V : Type} [Fintype V] [DecidableEq V]
    {L : ℕ} (hL : 0 < L) (m : ℕ) (d η γ : ℝ) (n : ℕ)
    (D : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (R : Finset (Fin L × Fin L)) (ν : ℝ) (ℓ0 : ℕ)
    (U : IsUniversalWalk hL R (ν / 2) ℓ0) (rE : ℕ)
    (C : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (Bc : Finset (V × V)) (k : ℕ) (H : Finset (V × V))
    (B : Fin (rE + k) → Finset (V × V)) : Prop where
  hB_disj : ∀ j1 j2 : Fin (rE + k), j1 ≠ j2 → Disjoint (B j1) (B j2)
  hB_eq : Finset.univ.biUnion B = (C.Be ∪ C.Bq) ∪ H
  hB_V0 : ∀ j : Fin (rE + k), ∀ v ∈ V0, dOut (B j) v = 1 ∧ dIn (B j) v = 1
  hB_nonV0 : ∀ j : Fin (rE + k), ∀ v ∉ V0, dOut (B j) v + dIn (B j) v ≤ 1
  hB_bal : ∀ j : Fin (rE + k), ∀ c : Fin L,
    |(clusterOut Vc (B j) c : ℤ) - (clusterIn Vc (B j) (cycSucc hL c) : ℤ)| ≤ 20
  hB_Bc_out : ∀ j : Fin (rE + k), ∀ i : Fin L, ∀ u ∈ Vc i,
    (closeRhoCA d η * d * 3 / 40) * (m : ℝ) ≤
      (((Vc (cycSucc hL i)).filter (fun w =>
        (u, w) ∈ Bc ∧ dOut (B j) w = 0 ∧ dIn (B j) w = 0)).card : ℝ)
  hB_Bc_in : ∀ j : Fin (rE + k), ∀ i : Fin L, ∀ w ∈ Vc (cycSucc hL i),
    (closeRhoCA d η * d * 3 / 40) * (m : ℝ) ≤
      (((Vc i).filter (fun u =>
        (u, w) ∈ Bc ∧ dOut (B j) u = 0 ∧ dIn (B j) u = 0)).card : ℝ)
  hB_D_out : ∀ j : Fin (rE + k), ∀ i : Fin L, ∀ u ∈ Vc i,
    (d * 3 / 10) * (m : ℝ) ≤
      (((Vc (cycSucc hL i)).filter (fun w =>
        (u, w) ∈ D ∧ dOut (B j) w = 0 ∧ dIn (B j) w = 0)).card : ℝ)
  hB_D_in : ∀ j : Fin (rE + k), ∀ i : Fin L, ∀ w ∈ Vc (cycSucc hL i),
    (d * 3 / 10) * (m : ℝ) ≤
      (((Vc i).filter (fun u =>
        (u, w) ∈ D ∧ dOut (B j) u = 0 ∧ dIn (B j) u = 0)).card : ℝ)

def FullBaseLayersMixStatement : Prop :=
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
  ∀ γ : ℝ, 0 < γ → γ ≤ closeGammaMax δ0 d η L1 →
  ∀ (rE ℓ0 : ℕ) (U : IsUniversalWalk (by omega : 0 < L) R (ν / 2) ℓ0),
    (closeRhoE δ0 d η / 4) * (m : ℝ) ≤ (rE : ℝ) → (rE : ℝ) ≤ closeRhoE δ0 d η * (m : ℝ) →
  ∀ C : BalancedNonCyclicCert (by omega : 0 < L) m d γ n D V0 Vc R ν ℓ0 U rE,
  ∀ Bc : Finset (V × V), ∀ rCA : ℕ,
    GoodCyclicSliceCert (by omega : 0 < L) m d η γ n D V0 Vc R ν ℓ0 U rE C Bc rCA →
  ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ γ * (n : ℝ) →
  ∀ H : Finset (V × V),
    H ⊆ D → Disjoint H (Bc ∪ (C.Be ∪ C.Bq ∪ C.Bu)) → IsDigraphRegular H k →
    (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) →
  ∃ B : Fin (rE + k) → Finset (V × V),
    FullBaseLayersCert (by omega : 0 < L) m d η γ n D V0 Vc R ν ℓ0 U rE C Bc k H B

def FullBuDistStatement : Prop :=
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
  ∀ γ : ℝ, 0 < γ → γ ≤ closeGammaMax δ0 d η L1 →
  ∀ (rE ℓ0 : ℕ) (U : IsUniversalWalk (by omega : 0 < L) R (ν / 2) ℓ0),
    (closeRhoE δ0 d η / 4) * (m : ℝ) ≤ (rE : ℝ) → (rE : ℝ) ≤ closeRhoE δ0 d η * (m : ℝ) →
  ∀ C : BalancedNonCyclicCert (by omega : 0 < L) m d γ n D V0 Vc R ν ℓ0 U rE,
  ∀ Bc : Finset (V × V), ∀ rCA : ℕ,
    GoodCyclicSliceCert (by omega : 0 < L) m d η γ n D V0 Vc R ν ℓ0 U rE C Bc rCA →
  ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ γ * (n : ℝ) →
  ∀ H : Finset (V × V),
    H ⊆ D → Disjoint H (Bc ∪ (C.Be ∪ C.Bq ∪ C.Bu)) → IsDigraphRegular H k →
    (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) →
  ∀ B : Fin (rE + k) → Finset (V × V),
    FullBaseLayersCert (by omega : 0 < L) m d η γ n D V0 Vc R ν ℓ0 U rE C Bc k H B →
  ∃ P : Fin (rE + k) → Finset (V × V),
    (∀ j1 j2 : Fin (rE + k), j1 ≠ j2 → Disjoint (P j1) (P j2)) ∧
    Finset.univ.biUnion P = (C.Be ∪ C.Bq ∪ C.Bu) ∪ H ∧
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

end ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseLayersBuAux
