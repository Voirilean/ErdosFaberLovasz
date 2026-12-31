import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux

/-!
# Flat 3-way split contract for `EFL_HC_S9_ABSORB_CLOSE`

Decomposes `HardChordCloseFromNonCyclicStatement` cleanly around `GoodCyclicSliceCert`:

1. `CloseSliceStatement` (`EFL_HC_S9_CLOSE_SLICE`): constructs the pure cyclic slice
   `Bc ⊆ D \ (Be ∪ Bq ∪ Bu)` with exact complementing degrees `rCA - d(Bnc)`,
   `(E j ∪ Q j)`-avoidance in `Bc`, and universal bipartite concentration `hBc_good_slice`.
2. `CloseLayersStatement` (`EFL_HC_S9_CLOSE_LAYERS`): given `ChordBalanceStatement`,
   partitions `Bnc ∪ H` into `rE + k` pairwise arc-disjoint acyclic (`NoClosedCycle`)
   cluster-balanced layers `P j` covering `V0` with degree 1 and preserving `Bc`- and
   `D`-neighborhood avoidance.
3. `CloseHamStatement` (`EFL_HC_S9_CLOSE_HAM`): sequentially closes the `rE + k` layers `P j`
   into directed Hamilton cycles using `Bc` (via Hall matchings and `Theorem46Statement`),
   leaving a `(rCA - rE)`-regular pure cyclic blow-up `H1 ⊆ Bc`.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux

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

noncomputable def closeRhoCA (d η : ℝ) : ℝ := min (η / 2) (d / 8)

noncomputable def closeAlpha0 (d η : ℝ) : ℝ := closeRhoCA d η * d / 32

noncomputable def closeTau0 (d η : ℝ) : ℝ := closeAlpha0 d η / 200

noncomputable def closeNu0 (d η : ℝ) : ℝ :=
  min (closeTau0 d η / 2) (closeRhoCA d η * d * closeAlpha0 d η / 4096)

noncomputable def closeRhoE (δ0 d η : ℝ) : ℝ :=
  min (δ0 / 4) (min (closeRhoCA d η / 16) (min (closeNu0 d η / 16) (d * closeAlpha0 d η / 256)))

noncomputable def closeGammaMax (δ0 d η : ℝ) (L1 : ℕ) : ℝ :=
  min (δ0 / 2) (closeRhoE δ0 d η / (1000 * (L1 : ℝ)))

-- A directed arc set P contains no directed cycle.
def NoClosedCycle {V : Type} [DecidableEq V] (P : Finset (V × V)) : Prop :=
  ∀ W : Finset V, W.Nonempty → (∀ u ∈ W, ∃ v ∈ W, (u, v) ∈ P) → False

-- Certificate for the complementing pure cyclic slice Bc with exact complementing degrees,
-- (E j ∪ Q j)-avoidance, and universal bipartite concentration.
structure GoodCyclicSliceCert {V : Type} [Fintype V] [DecidableEq V]
    {L : ℕ} (hL : 0 < L) (m : ℕ) (d η γ : ℝ) (n : ℕ)
    (D : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (R : Finset (Fin L × Fin L)) (ν : ℝ) (ℓ0 : ℕ)
    (U : IsUniversalWalk hL R (ν / 2) ℓ0) (rE : ℕ)
    (C : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (Bc : Finset (V × V)) (rCA : ℕ) : Prop where
  hBc_sub : Bc ⊆ D
  hBc_disj : Disjoint Bc (C.Be ∪ C.Bq ∪ C.Bu)
  hBc_cyclic : ∀ u v : V, (u, v) ∈ Bc → ∃ i : Fin L, u ∈ Vc i ∧ v ∈ Vc (cycSucc hL i)
  hrCA_ge : rE + 1 ≤ rCA
  hrCA_le : (rCA : ℝ) ≤ η * (m : ℝ)
  hBc_deg : ∀ v : V, v ∉ V0 →
    dOut Bc v = rCA - dOut (C.Be ∪ C.Bq ∪ C.Bu) v ∧
    dIn Bc v = rCA - dIn (C.Be ∪ C.Bq ∪ C.Bu) v
  hBc_avoid_out : ∀ (j : Fin rE) (i : Fin L) (u : V), u ∈ Vc i →
    (closeRhoCA d η * d / 8) * (m : ℝ) ≤
      (((Vc (cycSucc hL i)).filter (fun w =>
        (u, w) ∈ Bc ∧ dOut (C.E j ∪ C.Q j) w = 0 ∧ dIn (C.E j ∪ C.Q j) w = 0)).card : ℝ)
  hBc_avoid_in : ∀ (j : Fin rE) (i : Fin L) (w : V), w ∈ Vc (cycSucc hL i) →
    (closeRhoCA d η * d / 8) * (m : ℝ) ≤
      (((Vc i).filter (fun u =>
        (u, w) ∈ Bc ∧ dOut (C.E j ∪ C.Q j) u = 0 ∧ dIn (C.E j ∪ C.Q j) u = 0)).card : ℝ)
  hBc_good_slice : ∀ (i : Fin L) (X Y : Finset V),
    X ⊆ Vc i → Y ⊆ Vc (cycSucc hL i) →
    (closeTau0 d η / 2) * (m : ℝ) ≤ (X.card : ℝ) →
    (closeTau0 d η / 2) * (m : ℝ) ≤ (Y.card : ℝ) →
    ((closeRhoCA d η / 4) * pairDensity D X Y - closeRhoCA d η * d / 32) *
        (X.card : ℝ) * (Y.card : ℝ) ≤
      (pairArcCard Bc X Y : ℝ)

-- Child 1 (EFL_HC_S9_CLOSE_SLICE): constructs the complementing pure cyclic slice Bc.
def CloseSliceStatement : Prop :=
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
  ∃ Bc : Finset (V × V), ∃ rCA : ℕ,
    GoodCyclicSliceCert (by omega : 0 < L) m d η γ n D V0 Vc R ν ℓ0 U rE C Bc rCA

-- Child 2 (EFL_HC_S9_CLOSE_LAYERS): partitions Bnc ∪ H into rE + k acyclic balanced layers.
def CloseLayersStatement : Prop :=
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

-- Child 3 (EFL_HC_S9_CLOSE_HAM): sequentially closes layers into Hamilton cycles via Bc.
def CloseHamStatement : Prop :=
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
  ∀ P : Fin (rE + k) → Finset (V × V),
    (∀ j1 j2 : Fin (rE + k), j1 ≠ j2 → Disjoint (P j1) (P j2)) →
    Finset.univ.biUnion P = (C.Be ∪ C.Bq ∪ C.Bu) ∪ H →
    (∀ j : Fin (rE + k), NoClosedCycle (P j)) →
    (∀ j : Fin (rE + k), ∀ v ∈ V0, dOut (P j) v = 1 ∧ dIn (P j) v = 1) →
    (∀ j : Fin (rE + k), ∀ v ∉ V0, dOut (P j) v ≤ 1 ∧ dIn (P j) v ≤ 1) →
    (∀ j : Fin (rE + k), ∀ c : Fin L,
      clusterOut Vc (P j) c = clusterIn Vc (P j) (cycSucc (by omega : 0 < L) c)) →
    (∀ j : Fin (rE + k), ∀ i : Fin L, ∀ u ∈ Vc i,
      (closeRhoCA d η * d / 16) * (m : ℝ) ≤
        (((Vc (cycSucc (by omega : 0 < L) i)).filter (fun w =>
          (u, w) ∈ Bc ∧ dOut (P j) w = 0 ∧ dIn (P j) w = 0)).card : ℝ)) →
    (∀ j : Fin (rE + k), ∀ i : Fin L, ∀ w ∈ Vc (cycSucc (by omega : 0 < L) i),
      (closeRhoCA d η * d / 16) * (m : ℝ) ≤
        (((Vc i).filter (fun u =>
          (u, w) ∈ Bc ∧ dOut (P j) u = 0 ∧ dIn (P j) u = 0)).card : ℝ)) →
    (∀ j : Fin (rE + k), ∀ i : Fin L, ∀ u ∈ Vc i,
      (d / 4) * (m : ℝ) ≤
        (((Vc (cycSucc (by omega : 0 < L) i)).filter (fun w =>
          (u, w) ∈ D ∧ dOut (P j) w = 0 ∧ dIn (P j) w = 0)).card : ℝ)) →
    (∀ j : Fin (rE + k), ∀ i : Fin L, ∀ w ∈ Vc (cycSucc (by omega : 0 < L) i),
      (d / 4) * (m : ℝ) ≤
        (((Vc i).filter (fun u =>
          (u, w) ∈ D ∧ dOut (P j) u = 0 ∧ dIn (P j) u = 0)).card : ℝ)) →
  ∃ H1 : Finset (V × V),
    H1 ⊆ Bc ∧ IsPureCyclicBlowup (by omega : 0 < L) V0 Vc H1 (rCA - rE) ∧
    HasDirHamiltonDecomposition (((Bc ∪ (C.Be ∪ C.Bq ∪ C.Bu)) \ H1) ∪ H) (rE + k)

end ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux
