import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux

/-!
# V3 flat 4-way split contract for `EFL_HC_S9_ABSORB_CLOSE`

Resolves all four contract obstructions of the rolled-back V1 (`EFL_HC_S9_CLOSE_LAYERS`)
and V2 (`EFL_HC_S9_CLOSE_CLEAN_LAYERS`) splits while reusing the completed
`Close.Slice.close_slice` (`EFL_HC_S9_CLOSE_SLICE`) and
`Close.Ham.close_single_layer` (`EFL_HC_S9_CLOSE_HAM`) directly:

1. **`ε0` before `L1 / η` (`|V0| ≤ ε0 n` possibly `≫ m, η m`)**: resolved by embedding a
   Kühn–Osthus Section 8 preprocessing graph `PG ⊆ D \ CA_chord` inside `CA := PG ∪ CA_chord`.
   `PG` absorbs every `k`-regular `H ⊆ D \ CA` (`1 ≤ k ≤ r_max := ⌊γ n⌋`, no arcs inside `V0`)
   via a 50-style partition, vertex-disjoint exceptional blocks `CB`, and path system extender
   `BcPE ∪ BrPE` (using `Close.Ham.close_single_layer` on `D \ CA_chord`), leaving a
   **`V0`-isolated** regular leftover `H_left ⊆ PG` of exact degree
   `k_left = rPG - r_max * (s_PE - 1)` on `V \ V0` (independent of `k`).
2. **`γ` after `n` & adversarial `C.Bu`**: resolved by discarding `C.Bu` and building a fresh
   well-spread prefix-layered chord-bundle pool `C'.Bu` with `b0 = Θ(closeRhoCA * d^4 * ν * m / L)`
   copies per layer (independent of `γ`), and handling `⌊γ n⌋ = 0` vacuously in the parent.
3. **`layerBu` placement avoiding degree `> 1`**: `C'.Bu` is placed exclusively on the
   prefix `[0, rE / 2)` where `hE_dyadic` + `hQ_prefix` + tight `hBu_deg_tight ≤ rE / 1000`
   bound vertex incidence by `≤ 0.327 * (rE / 2) + 4`, leaving `≥ 0.34 * (rE / 2)` free layers
   for every arc of `H_left` and every chord step of `C'.Bu`.
4. **No new layers needed in chord closing**: since `H_left` has zero `V0`-incident arcs,
   `(CA_chord \ H1) ∪ H_left` is decomposed into exactly `rE` acyclic cluster-balanced layers
   (leaving `[rE / 2, rE)` untouched) and closed via `Close.Ham.close_single_layer` into `rE`
   Hamilton cycles with a `(rCA_chord - rE + k_left)`-regular pure cyclic blow-up `H1 ⊆ Bc`.
-/

namespace ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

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

/-- Chord-absorber density target `η_chord ≤ η / 2` chosen small enough relative to `d²` and `ν`
so that `D \ CA_chord` remains `(d / 64, ≥ d / 2)`-regular on cyclic pairs and robustly expanding. -/
noncomputable def closeV3EtaChord (d η ν : ℝ) : ℝ :=
  min (η / 2) (min (d ^ 2 / 100000) (ν / 64))

/-- Non-cyclic core density target `ρE` matched verbatim to `CloseSliceStatement` at `η_chord`. -/
noncomputable def closeV3RhoE (δ0 d η ν : ℝ) : ℝ :=
  closeRhoE δ0 d (closeV3EtaChord d η ν)

/-- Number of complete exceptional systems per style (out of 50 styles) in each PG block.
Depends only on `ν` (hence fixed before `L1` and `η`). -/
noncomputable def closeV3SPEBlocks (ν : ℝ) : ℕ :=
  max 100 (Nat.ceil (2000000 / ν ^ 2))

/-- Number of Hamilton cycles produced per 1-factor of `H` in PG preprocessing (`50 ∣ s_PE - 1`). -/
noncomputable def closeV3SPE (ν : ℝ) : ℕ :=
  50 * closeV3SPEBlocks ν + 1

/-- Density target `ρ_PG` for the `V \ V0` degree `rPG` of the preprocessing graph `PG`. -/
noncomputable def closeV3RhoPG (δ0 d η ν : ℝ) (L1 : ℕ) : ℝ :=
  let ηc := closeV3EtaChord d η ν
  let ρE := closeRhoE δ0 d ηc
  let ρCA := closeRhoCA d ηc
  min (η / 4)
    (min (d / 64)
      (min (ν ^ 2 / 100)
        (min (ρE / 10000)
          (ρE * ρCA * d ^ 30 * ν ^ 2 / ((10 : ℝ) ^ 50 * (L1 : ℝ) ^ 3)))))

/-- Cyclic path-system extender density parameter `η_PE` inside `PG`. -/
noncomputable def closeV3EtaPE (δ0 d η ν : ℝ) (L1 : ℕ) : ℝ :=
  closeV3RhoPG δ0 d η ν L1 * d * ν / 20000

/-- Reduced-digraph path-system extender per-pair density `d_R` inside `PG`. -/
noncomputable def closeV3DR (δ0 d η ν : ℝ) (L1 : ℕ) : ℝ :=
  closeV3RhoPG δ0 d η ν L1 * d * ν / (10000 * (L1 : ℝ))

/-- Upper bound `γ_max` ensuring `r_max = ⌊γ n⌋` fits comfortably inside `PG`, `BcPE`, `BrPE`,
and `CloseSliceStatement`. -/
noncomputable def closeV3GammaMax (δ0 d η ν : ℝ) (L1 : ℕ) : ℝ :=
  let ηc := closeV3EtaChord d η ν
  let ρPG := closeV3RhoPG δ0 d η ν L1
  let ηPE := closeV3EtaPE δ0 d η ν L1
  let dR := closeV3DR δ0 d η ν L1
  let sPE : ℝ := (closeV3SPE ν : ℝ)
  min (closeGammaMax δ0 d ηc L1)
    (min (ρPG * ν / (10000 * sPE * (L1 : ℝ)))
      (min (dR * d / (20000 * sPE * (L1 : ℝ)))
        (closeRhoCA (d / 2) ηPE * (d / 2) * closeAlpha0 (d / 2) ηPE /
          (131072 * sPE * (L1 : ℝ)))))

/-- Prefix chord-bundle slice assigned to layer `j : Fin rE`: populated on the prefix `[0, rE / 2)`
(where `hE_dyadic` and `hQ_prefix` constrain degrees) and empty on `[rE / 2, rE)`. -/
def layerBuPrefix {V : Type} [DecidableEq V] {L rE Nu : ℕ}
    (b0 : ℕ) (P : Fin L → Fin Nu → Finset (V × V)) (j : Fin rE) : Finset (V × V) :=
  if j.1 < rE / 2 then
    Finset.univ.biUnion fun i : Fin L =>
      (Finset.univ.filter fun s : Fin Nu =>
        j.1 * b0 ≤ s.1 ∧ s.1 < (j.1 + 1) * b0).biUnion (P i)
  else ∅

/-- Vertices of `Vc c` isolated in `E j ∪ Q j`. -/
def eqIsoSet {V : Type} [DecidableEq V] {L rE : ℕ}
    (Vc : Fin L → Finset V) (E Q : Fin rE → Finset (V × V))
    (j : Fin rE) (c : Fin L) : Finset V :=
  (Vc c).filter (fun w => dOut (E j ∪ Q j) w = 0 ∧ dIn (E j ∪ Q j) w = 0)

/-- Vertices of `Vc c` isolated in `E j ∪ Q j ∪ layerBuPrefix b0 P j`. -/
def eqBuIsoSet {V : Type} [DecidableEq V] {L rE Nu : ℕ}
    (Vc : Fin L → Finset V) (E Q : Fin rE → Finset (V × V))
    (b0 : ℕ) (P : Fin L → Fin Nu → Finset (V × V))
    (j : Fin rE) (c : Fin L) : Finset V :=
  (Vc c).filter (fun w =>
    dOut (E j ∪ Q j ∪ layerBuPrefix b0 P j) w = 0 ∧
    dIn (E j ∪ Q j ∪ layerBuPrefix b0 P j) w = 0)

/-- Number of prefix layers `j ∈ T` in which vertex `w` is incident to `E j ∪ Q j`. -/
def badPrefixCount {V : Type} [DecidableEq V] {rE : ℕ}
    (E Q : Fin rE → Finset (V × V)) (T : Finset (Fin (rE / 2))) (w : V) : ℕ :=
  (T.filter (fun j =>
    let jf : Fin rE := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.div_le_self rE 2)⟩
    0 < dOut (E jf ∪ Q jf) w ∨ 0 < dIn (E jf ∪ Q jf) w)).card

/-- Certificate for a well-spread prefix-layered chord-bundle replacement `C'` of `C`:
preserves `(E, Q, Be, Bq)` verbatim, places `C'.Bu` on `[0, rE / 2)` with `b0` copies per
layer, bounds `dOut C'.Bu + dIn C'.Bu ≤ rE / 1000`, and exposes per-step arc sets `stepArcs`
with pairwise and subset-`T` expansion for Hall routing in `NoV0ChordAbsorbStatement`. -/
structure PrefixCleanBuCert {V : Type} [Fintype V] [DecidableEq V]
    {L : ℕ} (hL : 0 < L) (m : ℕ) (d η ν γ : ℝ) (n : ℕ)
    (D : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (R : Finset (Fin L × Fin L)) (ℓ0 : ℕ)
    (U : IsUniversalWalk hL R (ν / 2) ℓ0) (rE : ℕ)
    (C C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (b0 : ℕ) where
  hE_eq : C'.E = C.E
  hQ_eq : C'.Q = C.Q
  hBe_eq : C'.Be = C.Be
  hBq_eq : C'.Bq = C.Bq
  hNu_eq : C'.Nu = (rE / 2) * b0
  hb0_ge : (closeRhoCA d (closeV3EtaChord d η ν) * d ^ 4 * ν / (200000 * (L : ℝ))) * (m : ℝ) ≤
    (b0 : ℝ)
  hb0_le : (b0 : ℝ) ≤
    (closeRhoCA d (closeV3EtaChord d η ν) * d ^ 4 * ν / (100000 * (L : ℝ))) * (m : ℝ)
  hlayer_vdisj : ∀ (j : Fin rE) (v : V), v ∉ V0 →
    dOut (C'.E j ∪ C'.Q j ∪ layerBuPrefix b0 C'.P j) v +
    dIn (C'.E j ∪ C'.Q j ∪ layerBuPrefix b0 C'.P j) v ≤ 1
  hBu_deg_tight : ∀ v : V, v ∉ V0 → dOut C'.Bu v + dIn C'.Bu v ≤ rE / 1000
  hlayer_vc_card : ∀ (j : Fin rE) (c : Fin L),
    (((Vc c).filter (fun w =>
      0 < dOut (layerBuPrefix b0 C'.P j) w ∨ 0 < dIn (layerBuPrefix b0 C'.P j) w)).card : ℝ) ≤
      (closeRhoCA d (closeV3EtaChord d η ν) * d / 64) * (m : ℝ)
  stepArcs : (i : Fin L) → Fin (U.len i) → Fin (rE / 2) → Finset (V × V)
  hstep_card : ∀ (i : Fin L) (st : Fin (U.len i)) (j : Fin (rE / 2)),
    (stepArcs i st j).card = b0
  hstep_clusters : ∀ (i : Fin L) (st : Fin (U.len i)) (j : Fin (rE / 2)) (a : V × V),
    a ∈ stepArcs i st j →
      a.1 ∈ Vc (cycPred hL (U.seq i ⟨st.1, Nat.lt_succ_of_lt st.2⟩)) ∧
      a.2 ∈ Vc (U.seq i ⟨st.1 + 1, Nat.succ_lt_succ st.2⟩)
  hstep_disj : ∀ (i1 i2 : Fin L) (st1 : Fin (U.len i1)) (st2 : Fin (U.len i2))
      (j1 j2 : Fin (rE / 2)),
    (⟨i1, st1, j1⟩ : (i : Fin L) × Fin (U.len i) × Fin (rE / 2)) ≠ ⟨i2, st2, j2⟩ →
      Disjoint (stepArcs i1 st1 j1) (stepArcs i2 st2 j2)
  hstep_layer_eq : ∀ j : Fin (rE / 2),
    Finset.univ.biUnion (fun i : Fin L =>
      Finset.univ.biUnion (fun st : Fin (U.len i) => stepArcs i st j)) =
    layerBuPrefix b0 C'.P ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.div_le_self rE 2)⟩
  hstep_Bu_eq :
    Finset.univ.biUnion (fun j : Fin (rE / 2) =>
      layerBuPrefix b0 C'.P ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.div_le_self rE 2)⟩) = C'.Bu
  hstep_pair : ∀ (i : Fin L) (st : Fin (U.len i)) (j0 j' : Fin (rE / 2)), j0 ≠ j' →
    let ca := cycPred hL (U.seq i ⟨st.1, Nat.lt_succ_of_lt st.2⟩)
    let cb := U.seq i ⟨st.1 + 1, Nat.succ_lt_succ st.2⟩
    let jf0 : Fin rE := ⟨j0.1, Nat.lt_of_lt_of_le j0.2 (Nat.div_le_self rE 2)⟩
    let jf' : Fin rE := ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.div_le_self rE 2)⟩
    let U0 := eqBuIsoSet Vc C'.E C'.Q b0 C'.P jf0 ca
    let W0 := eqBuIsoSet Vc C'.E C'.Q b0 C'.P jf0 cb
    let U' := eqIsoSet Vc C'.E C'.Q jf' ca
    let W' := eqIsoSet Vc C'.E C'.Q jf' cb
    (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((U0 ∩ U').card : ℝ) →
    (5 / 10000 : ℝ) * d ^ 2 * (m : ℝ) ≤ ((W0 ∩ W').card : ℝ) →
    (1 / (10 : ℝ) ^ 8) * d ^ 5 * (b0 : ℝ) ≤
      (((stepArcs i st j').filter (fun e => e.1 ∈ U0 ∧ e.2 ∈ W0)).card : ℝ)
  hstep_T_out : ∀ (i : Fin L) (st : Fin (U.len i)) (T : Finset (Fin (rE / 2)))
      (j0 : Fin (rE / 2)),
    j0 ∈ T →
    (335 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ) < (T.card : ℝ) →
    (T.card : ℝ) ≤ (66 / 100 : ℝ) * ((rE / 2 : ℕ) : ℝ) →
    let ca := cycPred hL (U.seq i ⟨st.1, Nat.lt_succ_of_lt st.2⟩)
    let jf0 : Fin rE := ⟨j0.1, Nat.lt_of_lt_of_le j0.2 (Nat.div_le_self rE 2)⟩
    let Ustar := (eqIsoSet Vc C'.E C'.Q jf0 ca).filter (fun u =>
      2 * (badPrefixCount C'.E C'.Q T u : ℝ) ≤
        (T.card : ℝ) - (332 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ))
    (5 / 10000 : ℝ) * d * (m : ℝ) ≤ (Ustar.card : ℝ) →
    (1 / (10 : ℝ) ^ 10) * d ^ 7 * ((rE / 2 : ℕ) : ℝ) * (b0 : ℝ) ≤
      ∑ j' ∈ (Finset.univ \ T), (((stepArcs i st j').filter (fun e => e.1 ∈ Ustar)).card : ℝ)
  hstep_T_in : ∀ (i : Fin L) (st : Fin (U.len i)) (T : Finset (Fin (rE / 2)))
      (j0 : Fin (rE / 2)),
    j0 ∈ T →
    (335 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ) < (T.card : ℝ) →
    (T.card : ℝ) ≤ (66 / 100 : ℝ) * ((rE / 2 : ℕ) : ℝ) →
    let cb := U.seq i ⟨st.1 + 1, Nat.succ_lt_succ st.2⟩
    let jf0 : Fin rE := ⟨j0.1, Nat.lt_of_lt_of_le j0.2 (Nat.div_le_self rE 2)⟩
    let Wstar := (eqIsoSet Vc C'.E C'.Q jf0 cb).filter (fun w =>
      2 * (badPrefixCount C'.E C'.Q T w : ℝ) ≤
        (T.card : ℝ) - (332 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ))
    (5 / 10000 : ℝ) * d * (m : ℝ) ≤ (Wstar.card : ℝ) →
    (1 / (10 : ℝ) ^ 10) * d ^ 7 * ((rE / 2 : ℕ) : ℝ) * (b0 : ℝ) ≤
      ∑ j' ∈ (Finset.univ \ T), (((stepArcs i st j').filter (fun e => e.2 ∈ Wstar)).card : ℝ)

/-- Certificate for the Kühn–Osthus Section 8 preprocessing graph `PG ⊆ D \ CA_chord`:
`(rPG, r_max * (s_PE - 1))`-biregular on `(V \ V0, V0)`, carrying a 50-style partition `sty`,
`r_max` vertex-disjoint exceptional blocks `CB`, cyclic extender `BcPE` (compatible with
`Close.Ham.close_single_layer` on `D \ CA_chord` at `(d / 2, η_PE)`), and reduced extender `BrPE`. -/
structure PgCert {V : Type} [Fintype V] [DecidableEq V]
    {L : ℕ} (hL : 0 < L) (m L1 : ℕ) (δ0 d η ν : ℝ)
    (D CA_chord : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (R : Finset (Fin L × Fin L)) (r_max : ℕ) where
  PG : Finset (V × V)
  rPG : ℕ
  hPG_sub : PG ⊆ D
  hPG_disj : Disjoint PG CA_chord
  hrPG_le : (rPG : ℝ) ≤ closeV3RhoPG δ0 d η ν L1 * (m : ℝ)
  hrmax_le_rPG : r_max * (closeV3SPE ν - 1) ≤ rPG
  hPG_bireg : IsV0Biregular V0 PG rPG (r_max * (closeV3SPE ν - 1))
  sty : StylePartition (m := m) (K := 50) Vc
  cbStyle : Fin (closeV3SPE ν - 1) → Fin 50
  hcbStyle_card : ∀ b : Fin 50,
    (Finset.univ.filter (fun idx => cbStyle idx = b)).card = closeV3SPEBlocks ν
  CB : Fin r_max → Fin (closeV3SPE ν - 1) → Finset (V × V)
  hCB_sub : ∀ t idx, CB t idx ⊆ PG
  hCB_disj : ∀ t1 t2 idx1 idx2, (t1, idx1) ≠ (t2, idx2) → Disjoint (CB t1 idx1) (CB t2 idx2)
  hCB_full : ∀ t idx, FullException V0 (CB t idx)
  hCB_style : ∀ t idx a, a ∈ CB t idx →
    (a.1 ∉ V0 → ∃ c : Fin L, a.1 ∈ sty.style c (cbStyle idx)) ∧
    (a.2 ∉ V0 → ∃ c : Fin L, a.2 ∈ sty.style c (cbStyle idx))
  hCB_block_vdisj : ∀ (t : Fin r_max) (v : V), v ∉ V0 →
    dOut (Finset.univ.biUnion (CB t)) v + dIn (Finset.univ.biUnion (CB t)) v ≤ 1
  BcPE : Finset (V × V)
  BrPE : Finset (V × V)
  hBcPE_sub : BcPE ⊆ PG
  hBrPE_sub : BrPE ⊆ PG
  hdisj_Bc_Br : Disjoint BcPE BrPE
  hdisj_Bc_CB : ∀ t idx, Disjoint BcPE (CB t idx)
  hdisj_Br_CB : ∀ t idx, Disjoint BrPE (CB t idx)
  hBcPE_cyclic : ∀ u v : V, (u, v) ∈ BcPE → ∃ i : Fin L, u ∈ Vc i ∧ v ∈ Vc (cycSucc hL i)
  hBrPE_noV0 : ∀ a ∈ BrPE, a.1 ∉ V0 ∧ a.2 ∉ V0
  hD'_style_out : ∀ (i : Fin L) (b : Fin 50) (u : V), u ∈ Vc i →
    ((d / 2) / 65) * (m : ℝ) ≤
      (((sty.style (cycSucc hL i) b).filter (fun w => (u, w) ∈ D \ CA_chord)).card : ℝ)
  hD'_style_in : ∀ (i : Fin L) (b : Fin 50) (w : V), w ∈ Vc (cycSucc hL i) →
    ((d / 2) / 65) * (m : ℝ) ≤
      (((sty.style i b).filter (fun u => (u, w) ∈ D \ CA_chord)).card : ℝ)
  hBcPE_style_out : ∀ (i : Fin L) (b : Fin 50) (u : V), u ∈ Vc i →
    (closeRhoCA (d / 2) (closeV3EtaPE δ0 d η ν L1) * (d / 2) / 50) * (m : ℝ) ≤
      (((sty.style (cycSucc hL i) b).filter (fun w => (u, w) ∈ BcPE)).card : ℝ)
  hBcPE_style_in : ∀ (i : Fin L) (b : Fin 50) (w : V), w ∈ Vc (cycSucc hL i) →
    (closeRhoCA (d / 2) (closeV3EtaPE δ0 d η ν L1) * (d / 2) / 50) * (m : ℝ) ≤
      (((sty.style i b).filter (fun u => (u, w) ∈ BcPE)).card : ℝ)
  hBcPE_good : ∀ (i : Fin L) (X Y : Finset V),
    X ⊆ Vc i → Y ⊆ Vc (cycSucc hL i) →
    (closeTau0 (d / 2) (closeV3EtaPE δ0 d η ν L1) / 2) * (m : ℝ) ≤ (X.card : ℝ) →
    (closeTau0 (d / 2) (closeV3EtaPE δ0 d η ν L1) / 2) * (m : ℝ) ≤ (Y.card : ℝ) →
    ((closeRhoCA (d / 2) (closeV3EtaPE δ0 d η ν L1) / 4) * pairDensity (D \ CA_chord) X Y -
      closeRhoCA (d / 2) (closeV3EtaPE δ0 d η ν L1) * (d / 2) / 32) *
        (X.card : ℝ) * (Y.card : ℝ) ≤
      (pairArcCard BcPE X Y : ℝ)
  hBrPE_dense : ∀ p ∈ R, ∀ X Y : Finset V,
    X ⊆ Vc p.1 → Y ⊆ Vc p.2 →
    (m : ℝ) / 5 ≤ (X.card : ℝ) → (m : ℝ) / 5 ≤ (Y.card : ℝ) →
    (closeV3DR δ0 d η ν L1 * d / 4) * (X.card : ℝ) * (Y.card : ℝ) ≤
      (pairArcCard BrPE X Y : ℝ)

/-- **Child 1 (`EFL_HC_S9_CLOSE_PG_BUILD`)**: builds the preprocessing graph `PG ⊆ D \ CA_chord`
and its `PgCert` for any `CA_chord ⊆ D` of semidegree `≤ closeV3EtaChord d η ν * m` and any
`1 ≤ r_max ≤ closeV3GammaMax δ0 d η ν L1 * n`. -/
def PgBuildStatement : Prop :=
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
  ∀ CA_chord : Finset (V × V),
    CA_chord ⊆ D →
    (∀ v : V, (dOut CA_chord v : ℝ) ≤ closeV3EtaChord d η ν * (m : ℝ) ∧
      (dIn CA_chord v : ℝ) ≤ closeV3EtaChord d η ν * (m : ℝ)) →
  ∀ r_max : ℕ, 1 ≤ r_max → (r_max : ℝ) ≤ closeV3GammaMax δ0 d η ν L1 * (n : ℝ) →
    Nonempty (PgCert (by omega : 0 < L) m L1 δ0 d η ν D CA_chord V0 Vc R r_max)

/-- **Child 2 (`EFL_HC_S9_CLOSE_PG_ABSORB`)**: given `ChordBalanceStatement`, `PgCert`, and any
`k`-regular `H ⊆ D \ (CA_chord ∪ PG)` (`1 ≤ k ≤ r_max`, no arcs inside `V0`), decomposes
`(PG \ H_left) ∪ H` into `r_max * (s_PE - 1) + k` directed Hamilton cycles leaving a `V0`-isolated
regular leftover `H_left ⊆ PG` of degree `rPG - r_max * (s_PE - 1)` on `V \ V0`. -/
def PgAbsorbStatement : Prop :=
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
  ∀ CA_chord : Finset (V × V),
    CA_chord ⊆ D →
    (∀ v : V, (dOut CA_chord v : ℝ) ≤ closeV3EtaChord d η ν * (m : ℝ) ∧
      (dIn CA_chord v : ℝ) ≤ closeV3EtaChord d η ν * (m : ℝ)) →
  ∀ r_max : ℕ, 1 ≤ r_max → (r_max : ℝ) ≤ closeV3GammaMax δ0 d η ν L1 * (n : ℝ) →
  ∀ PGc : PgCert (by omega : 0 < L) m L1 δ0 d η ν D CA_chord V0 Vc R r_max,
  ∀ k : ℕ, 1 ≤ k → k ≤ r_max →
  ∀ H : Finset (V × V),
    H ⊆ D → Disjoint H (PGc.PG ∪ CA_chord) → IsDigraphRegular H k →
    (∀ u v : V, u ∈ V0 → v ∈ V0 → (u, v) ∉ H) →
  ∃ H_left : Finset (V × V),
    H_left ⊆ PGc.PG ∧
    (∀ v ∈ V0, dOut H_left v = 0 ∧ dIn H_left v = 0) ∧
    (∀ v ∉ V0, dOut H_left v = PGc.rPG - r_max * (closeV3SPE ν - 1) ∧
      dIn H_left v = PGc.rPG - r_max * (closeV3SPE ν - 1)) ∧
    HasDirHamiltonDecomposition ((PGc.PG \ H_left) ∪ H) (r_max * (closeV3SPE ν - 1) + k)

/-- **Child 3 (`EFL_HC_S9_CLOSE_PREFIX_BU`)**: constructs a well-spread prefix-layered
chord-bundle replacement `C'` (`PrefixCleanBuCert`) for any `BalancedNonCyclicCert` `C`. -/
def PrefixCleanBuBuildStatement : Prop :=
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
  ∀ γ : ℝ, 0 < γ → γ ≤ closeV3GammaMax δ0 d η ν L1 →
  ∀ (rE ℓ0 : ℕ) (U : IsUniversalWalk (by omega : 0 < L) R (ν / 2) ℓ0),
    (closeV3RhoE δ0 d η ν / 4) * (m : ℝ) ≤ (rE : ℝ) →
    (rE : ℝ) ≤ closeV3RhoE δ0 d η ν * (m : ℝ) →
  ∀ C : BalancedNonCyclicCert (by omega : 0 < L) m d γ n D V0 Vc R ν ℓ0 U rE,
  ∃ C' : BalancedNonCyclicCert (by omega : 0 < L) m d γ n D V0 Vc R ν ℓ0 U rE,
  ∃ b0 : ℕ,
    Nonempty (PrefixCleanBuCert (by omega : 0 < L) m d η ν γ n D V0 Vc R ℓ0 U rE C C' b0)

/-- **Child 4 (`EFL_HC_S9_CLOSE_NO_V0_ABSORB`)**: absorbs any `V0`-isolated `k_left`-regular
subdigraph `H_left ⊆ D \ CA_chord` (`k_left ≤ closeV3RhoPG * m`) into `rE` directed Hamilton
cycles of `(CA_chord \ H1) ∪ H_left` using `PrefixCleanBuCert`, `GoodCyclicSliceCert`, and
`Close.Ham.close_single_layer`, leaving a `(rCA_chord - rE + k_left)`-regular pure cyclic
blow-up `H1 ⊆ Bc`. -/
def NoV0ChordAbsorbStatement : Prop :=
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
  ∀ γ : ℝ, 0 < γ → γ ≤ closeV3GammaMax δ0 d η ν L1 →
  ∀ (rE ℓ0 : ℕ) (U : IsUniversalWalk (by omega : 0 < L) R (ν / 2) ℓ0),
    (closeV3RhoE δ0 d η ν / 4) * (m : ℝ) ≤ (rE : ℝ) →
    (rE : ℝ) ≤ closeV3RhoE δ0 d η ν * (m : ℝ) →
  ∀ C' : BalancedNonCyclicCert (by omega : 0 < L) m d γ n D V0 Vc R ν ℓ0 U rE,
  ∀ b0 : ℕ,
    PrefixCleanBuCert (by omega : 0 < L) m d η ν γ n D V0 Vc R ℓ0 U rE C' C' b0 →
  ∀ Bc : Finset (V × V), ∀ rCA_chord : ℕ,
    GoodCyclicSliceCert (by omega : 0 < L) m d (closeV3EtaChord d η ν) γ n
      D V0 Vc R ν ℓ0 U rE C' Bc rCA_chord →
  ∀ k_left : ℕ, (k_left : ℝ) ≤ closeV3RhoPG δ0 d η ν L1 * (m : ℝ) →
  ∀ H_left : Finset (V × V),
    H_left ⊆ D → Disjoint H_left (Bc ∪ (C'.Be ∪ C'.Bq ∪ C'.Bu)) →
    (∀ v ∈ V0, dOut H_left v = 0 ∧ dIn H_left v = 0) →
    (∀ v ∉ V0, dOut H_left v = k_left ∧ dIn H_left v = k_left) →
  ∃ H1 : Finset (V × V),
    H1 ⊆ Bc ∧
    IsPureCyclicBlowup (by omega : 0 < L) V0 Vc H1 (rCA_chord - rE + k_left) ∧
    HasDirHamiltonDecomposition (((Bc ∪ (C'.Be ∪ C'.Bq ∪ C'.Bu)) \ H1) ∪ H_left) rE

end ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux
