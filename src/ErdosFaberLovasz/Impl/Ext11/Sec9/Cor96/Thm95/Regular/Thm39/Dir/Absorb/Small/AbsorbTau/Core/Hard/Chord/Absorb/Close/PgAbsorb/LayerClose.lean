import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham.SingleLayer
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb.Helpers

/-!
# Regularity of `D \ CA_chord` and sequential Hamilton closure via `Close.Ham.close_single_layer`

1. Proves that deleting `CA_chord` (semidegree `≤ (d² / 100000) * m`) from an `(ε, ≥ d)`-regular
   pair `(A, B)` with `ε ≤ d / 256` leaves a `(d / 64, ≥ d / 2)`-regular pair in `D \ CA_chord`.
2. Converts 21 isolated styles (`J_free`) into the `BcPE` and `D \ CA_chord` neighborhood
   avoidance bounds of `Close.Ham.close_single_layer`.
3. Sequentially closes `N_tot` balanced layers `P j` into pairwise disjoint directed Hamilton
   cycles using `PGc.BcPE`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Ham

section LayerClose

private lemma pairArcCard_sdiff {V : Type} [DecidableEq V] {D CA : Finset (V × V)}
    (hCA : CA ⊆ D) (X Y : Finset V) :
    pairArcCard (D \ CA) X Y + pairArcCard CA X Y = pairArcCard D X Y := by
  unfold pairArcCard
  have hdisj : Disjoint ((D \ CA).filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y))
      (CA.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y)) :=
    Finset.disjoint_sdiff.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union,
    Finset.sdiff_union_of_subset hCA]

private lemma pairArcCard_le_sum_dOut {V : Type} [DecidableEq V]
    (G : Finset (V × V)) (X Y : Finset V) :
    pairArcCard G X Y ≤ ∑ u ∈ X, dOut G u := by
  unfold pairArcCard
  have hsub : G.filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y) ⊆
      X.biUnion (fun u => G.filter (fun a => a.1 = u)) := fun a ha => by
    rcases Finset.mem_filter.mp ha with ⟨haG, h1, _⟩
    exact Finset.mem_biUnion.mpr ⟨a.1, h1, Finset.mem_filter.mpr ⟨haG, rfl⟩⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le

/-- Deleting `CA ⊆ D` of out-degree `≤ (d² / 100000) * m` preserves `(d / 64, ≥ d / 2)`-regularity. -/
theorem isEpsRegular_sdiff_ca {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (hm : 0 < m)
    {ε d : ℝ} (hd0 : 0 < d) (hε_le : ε ≤ d / 256)
    {D CA : Finset (V × V)} {A B : Finset V}
    (hA : A.card = m) (hB : B.card = m)
    (hreg : IsEpsRegular ε D A B) (hdens : d ≤ pairDensity D A B)
    (hCA_sub : CA ⊆ D)
    (hCA_out : ∀ v : V, (dOut CA v : ℝ) ≤ (d ^ 2 / 100000) * (m : ℝ)) :
    IsEpsRegular (d / 64) (D \ CA) A B ∧ d / 2 ≤ pairDensity (D \ CA) A B := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hshift : ∀ X Y : Finset V, (d / 64) * (m : ℝ) ≤ (X.card : ℝ) →
      (d / 64) * (m : ℝ) ≤ (Y.card : ℝ) →
      0 ≤ pairDensity D X Y - pairDensity (D \ CA) X Y ∧
      pairDensity D X Y - pairDensity (D \ CA) X Y ≤ d / 1000 := fun X Y hX hY => by
    have hX_pos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (by positivity) hX
    have hY_pos : (0 : ℝ) < (Y.card : ℝ) := lt_of_lt_of_le (by positivity) hY
    have hXY_pos : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) := mul_pos hX_pos hY_pos
    have hdiff : pairDensity D X Y - pairDensity (D \ CA) X Y = pairDensity CA X Y := by
      unfold pairDensity
      have hadd : (pairArcCard (D \ CA) X Y : ℝ) + (pairArcCard CA X Y : ℝ) =
          (pairArcCard D X Y : ℝ) := by exact_mod_cast pairArcCard_sdiff hCA_sub X Y
      rw [← sub_div]; congr 1; linarith
    rw [hdiff]
    constructor
    · unfold pairDensity; positivity
    · unfold pairDensity
      have hCA_card : (pairArcCard CA X Y : ℝ) ≤ (X.card : ℝ) * ((d ^ 2 / 100000) * (m : ℝ)) := by
        have h1 : (pairArcCard CA X Y : ℝ) ≤ ∑ u ∈ X, (dOut CA u : ℝ) := by
          exact_mod_cast pairArcCard_le_sum_dOut CA X Y
        have h2 : ∑ u ∈ X, (dOut CA u : ℝ) ≤ ∑ _u ∈ X, ((d ^ 2 / 100000) * (m : ℝ)) :=
          Finset.sum_le_sum (fun u _ => hCA_out u)
        simp only [Finset.sum_const, nsmul_eq_mul] at h2
        exact le_trans h1 h2
      rw [div_le_iff₀ hXY_pos]
      have h1 : (X.card : ℝ) * ((d ^ 2 / 100000) * (m : ℝ)) ≤
          (d / 1000) * ((X.card : ℝ) * ((d / 64) * (m : ℝ))) := by
        have : (d ^ 2 / 100000) ≤ (d / 1000) * (d / 64) := by nlinarith
        have hXm : (0 : ℝ) ≤ (X.card : ℝ) * (m : ℝ) := by positivity
        nlinarith
      have h2 : (d / 1000) * ((X.card : ℝ) * ((d / 64) * (m : ℝ))) ≤
          (d / 1000) * ((X.card : ℝ) * (Y.card : ℝ)) := by
        have : (0 : ℝ) ≤ (d / 1000) * (X.card : ℝ) := by positivity
        nlinarith
      linarith
  have hAB_ge : (d / 64) * (m : ℝ) ≤ (A.card : ℝ) ∧ (d / 64) * (m : ℝ) ≤ (B.card : ℝ) := by
    rw [hA, hB]; constructor <;> nlinarith [show d / 64 ≤ 1 by
      have : d < 64 := by
        have hdens1 : pairDensity D A B ≤ 1 := by
          unfold pairDensity pairArcCard
          have hsub : D.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B) ⊆ A ×ˢ B := fun a ha =>
            Finset.mem_product.mpr (Finset.mem_filter.mp ha).2
          have hc : (D.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B)).card ≤ A.card * B.card := by
            simpa [Finset.card_product] using Finset.card_le_card hsub
          have hAB_pos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by rw [hA, hB]; positivity
          rw [div_le_one hAB_pos]; exact_mod_cast hc
        linarith
      linarith]
  have hAB_sh := hshift A B hAB_ge.1 hAB_ge.2
  constructor
  · intro X Y hXA hYB hX hY
    rw [hA] at hX; rw [hB] at hY
    have hX_eps : ε * (A.card : ℝ) ≤ (X.card : ℝ) := by rw [hA]; nlinarith
    have hY_eps : ε * (B.card : ℝ) ≤ (Y.card : ℝ) := by rw [hB]; nlinarith
    have hD_abs := hreg X Y hXA hYB hX_eps hY_eps
    have hXY_sh := hshift X Y hX hY
    rw [abs_le] at hD_abs ⊢
    constructor <;> linarith
  · linarith

/-- Convert 21 isolated styles into the four neighborhood avoidance bounds for `close_single_layer`. -/
lemma isolated_styles_avoidance {V : Type} [Fintype V] [DecidableEq V] {L m : ℕ}
    (hL : 0 < L) {d' ηPE : ℝ} (hd' : 0 < d') (hρ_pos : 0 < closeRhoCA d' ηPE)
    {Vc : Fin L → Finset V} (sty : StylePartition (m := m) (K := 50) Vc)
    {D' BcPE P : Finset (V × V)}
    (hD'_out : ∀ (i : Fin L) (b : Fin 50) (u : V), u ∈ Vc i →
      (d' / 65) * (m : ℝ) ≤ (((sty.style (cycSucc hL i) b).filter (fun w => (u, w) ∈ D')).card : ℝ))
    (hD'_in : ∀ (i : Fin L) (b : Fin 50) (w : V), w ∈ Vc (cycSucc hL i) →
      (d' / 65) * (m : ℝ) ≤ (((sty.style i b).filter (fun u => (u, w) ∈ D')).card : ℝ))
    (hBc_out : ∀ (i : Fin L) (b : Fin 50) (u : V), u ∈ Vc i →
      (closeRhoCA d' ηPE * d' / 50) * (m : ℝ) ≤
        (((sty.style (cycSucc hL i) b).filter (fun w => (u, w) ∈ BcPE)).card : ℝ))
    (hBc_in : ∀ (i : Fin L) (b : Fin 50) (w : V), w ∈ Vc (cycSucc hL i) →
      (closeRhoCA d' ηPE * d' / 50) * (m : ℝ) ≤
        (((sty.style i b).filter (fun u => (u, w) ∈ BcPE)).card : ℝ))
    (J_free : Finset (Fin 50)) (hJf_card : 21 ≤ J_free.card)
    (hJf_iso : ∀ c : Fin L, ∀ b ∈ J_free, ∀ w ∈ sty.style c b, dOut P w = 0 ∧ dIn P w = 0) :
    (∀ (i : Fin L) (u : V), u ∈ Vc i → (closeRhoCA d' ηPE * d' / 16) * (m : ℝ) ≤
      (((Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ BcPE ∧ dOut P w = 0 ∧ dIn P w = 0)).card : ℝ)) ∧
    (∀ (i : Fin L) (w : V), w ∈ Vc (cycSucc hL i) → (closeRhoCA d' ηPE * d' / 16) * (m : ℝ) ≤
      (((Vc i).filter (fun u => (u, w) ∈ BcPE ∧ dOut P u = 0 ∧ dIn P u = 0)).card : ℝ)) ∧
    (∀ (i : Fin L) (u : V), u ∈ Vc i → (d' / 4) * (m : ℝ) ≤
      (((Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ D' ∧ dOut P w = 0 ∧ dIn P w = 0)).card : ℝ)) ∧
    (∀ (i : Fin L) (w : V), w ∈ Vc (cycSucc hL i) → (d' / 4) * (m : ℝ) ≤
      (((Vc i).filter (fun u => (u, w) ∈ D' ∧ dOut P u = 0 ∧ dIn P u = 0)).card : ℝ)) := by
  have hagg : ∀ (c : Fin L) (pred : V → Prop) [DecidablePred pred] (C : ℝ),
      0 ≤ C →
      (∀ b ∈ J_free, C * (m : ℝ) ≤ (((sty.style c b).filter pred).card : ℝ)) →
      21 * C * (m : ℝ) ≤
        (((Vc c).filter (fun w => pred w ∧ dOut P w = 0 ∧ dIn P w = 0)).card : ℝ) := by
    intro c pred _ C hC hlb
    have hsub : J_free.biUnion (fun b => (sty.style c b).filter pred) ⊆
        (Vc c).filter (fun w => pred w ∧ dOut P w = 0 ∧ dIn P w = 0) := fun w hw => by
      rcases Finset.mem_biUnion.mp hw with ⟨b, hb, hwb⟩
      rcases Finset.mem_filter.mp hwb with ⟨hw_sty, hpred⟩
      exact Finset.mem_filter.mpr ⟨sty.subset c b hw_sty, hpred, hJf_iso c b hb w hw_sty⟩
    have hcard_bi : (J_free.biUnion (fun b => (sty.style c b).filter pred)).card =
        ∑ b ∈ J_free, ((sty.style c b).filter pred).card :=
      Finset.card_biUnion (fun b1 _ b2 _ hne =>
        (sty.disj c b1 b2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hle1 : (∑ b ∈ J_free, (((sty.style c b).filter pred).card : ℝ)) ≤
        (((Vc c).filter (fun w => pred w ∧ dOut P w = 0 ∧ dIn P w = 0)).card : ℝ) := by
      have : ∑ b ∈ J_free, ((sty.style c b).filter pred).card ≤
          ((Vc c).filter (fun w => pred w ∧ dOut P w = 0 ∧ dIn P w = 0)).card := by
        rw [← hcard_bi]; exact Finset.card_le_card hsub
      exact_mod_cast this
    have hle2 : (J_free.card : ℝ) * (C * (m : ℝ)) ≤
        ∑ b ∈ J_free, (((sty.style c b).filter pred).card : ℝ) := by
      calc (J_free.card : ℝ) * (C * (m : ℝ)) = ∑ _b ∈ J_free, (C * (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ J_free, (((sty.style c b).filter pred).card : ℝ) :=
            Finset.sum_le_sum (fun b hb => hlb b hb)
    have h21 : (21 : ℝ) ≤ (J_free.card : ℝ) := by exact_mod_cast hJf_card
    have hCm : (0 : ℝ) ≤ C * (m : ℝ) := by positivity
    nlinarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  refine ⟨fun i u hu => ?_, fun i w hw => ?_, fun i u hu => ?_, fun i w hw => ?_⟩
  · have h := hagg (cycSucc hL i) (fun w => (u, w) ∈ BcPE) (closeRhoCA d' ηPE * d' / 50)
      (by positivity) (fun b _ => hBc_out i b u hu)
    nlinarith [mul_nonneg (mul_nonneg (le_of_lt hρ_pos) (le_of_lt hd')) hm_nn]
  · have h := hagg i (fun u => (u, w) ∈ BcPE) (closeRhoCA d' ηPE * d' / 50)
      (by positivity) (fun b _ => hBc_in i b w hw)
    nlinarith [mul_nonneg (mul_nonneg (le_of_lt hρ_pos) (le_of_lt hd')) hm_nn]
  · have h := hagg (cycSucc hL i) (fun w => (u, w) ∈ D') (d' / 65)
      (by positivity) (fun b _ => hD'_out i b u hu)
    nlinarith [mul_nonneg (le_of_lt hd') hm_nn]
  · have h := hagg i (fun u => (u, w) ∈ D') (d' / 65)
      (by positivity) (fun b _ => hD'_in i b w hw)
    nlinarith [mul_nonneg (le_of_lt hd') hm_nn]

/-- Sequentially close `N_tot` balanced acyclic layers `P j` into pairwise disjoint directed
Hamilton cycles using `BcPE` via `Close.Ham.close_single_layer`. -/
theorem close_all_layers {V : Type} [Fintype V] [DecidableEq V]
    {L m n0_T46 N_tot : ℕ} (hL : 0 < L) (hL2 : 2 ≤ L) (hm_pos : 0 < m)
    {d' ηPE : ℝ} (hd' : 0 < d') (hd'1 : d' < 1) (hηPE : 0 < ηPE)
    (hn3 : 3 ≤ Fintype.card V) (hn0_le : (n0_T46 : ℝ) ≤ (d' / 4) * (m : ℝ)) (hn0_pos : 3 ≤ n0_T46)
    (hm_large : (1 : ℝ) ≤ (closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE / 1024) * (m : ℝ))
    (hN_ub : (N_tot : ℝ) ≤ (closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE / 32768) * (m : ℝ))
    {D' BcPE : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_card : ∀ i, (Vc i).card = m)
    (hVc_disj : ∀ i j, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i, Disjoint V0 (Vc i))
    (hV_cov : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i)
    (hD'_reg : ∀ i : Fin L, IsEpsRegular (d' / 32) D' (Vc i) (Vc (cycSucc hL i)) ∧
      d' ≤ pairDensity D' (Vc i) (Vc (cycSucc hL i)))
    (hBc_good : ∀ (i : Fin L) (X Y : Finset V), X ⊆ Vc i → Y ⊆ Vc (cycSucc hL i) →
      (closeTau0 d' ηPE / 2) * (m : ℝ) ≤ (X.card : ℝ) →
      (closeTau0 d' ηPE / 2) * (m : ℝ) ≤ (Y.card : ℝ) →
      ((closeRhoCA d' ηPE / 4) * pairDensity D' X Y - closeRhoCA d' ηPE * d' / 32) *
          (X.card : ℝ) * (Y.card : ℝ) ≤ (pairArcCard BcPE X Y : ℝ))
    (P : Fin N_tot → Finset (V × V))
    (hP_acyc : ∀ j, NoClosedCycle (P j))
    (hP_V0 : ∀ j, ∀ v ∈ V0, dOut (P j) v = 1 ∧ dIn (P j) v = 1)
    (hP_deg : ∀ j, ∀ v ∉ V0, dOut (P j) v ≤ 1 ∧ dIn (P j) v ≤ 1)
    (hP_bal : ∀ j, ∀ c : Fin L, clusterOut Vc (P j) c = clusterIn Vc (P j) (cycSucc hL c))
    (hBc_out : ∀ j (i : Fin L) (u : V), u ∈ Vc i → (closeRhoCA d' ηPE * d' / 16) * (m : ℝ) ≤
      (((Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ BcPE ∧ dOut (P j) w = 0 ∧ dIn (P j) w = 0)).card : ℝ))
    (hBc_in : ∀ j (i : Fin L) (w : V), w ∈ Vc (cycSucc hL i) → (closeRhoCA d' ηPE * d' / 16) * (m : ℝ) ≤
      (((Vc i).filter (fun u => (u, w) ∈ BcPE ∧ dOut (P j) u = 0 ∧ dIn (P j) u = 0)).card : ℝ))
    (hD_out : ∀ j (i : Fin L) (u : V), u ∈ Vc i → (d' / 4) * (m : ℝ) ≤
      (((Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ D' ∧ dOut (P j) w = 0 ∧ dIn (P j) w = 0)).card : ℝ))
    (hD_in : ∀ j (i : Fin L) (w : V), w ∈ Vc (cycSucc hL i) → (d' / 4) * (m : ℝ) ≤
      (((Vc i).filter (fun u => (u, w) ∈ D' ∧ dOut (P j) u = 0 ∧ dIn (P j) u = 0)).card : ℝ))
    (hT46 : ∀ {W : Type} [Fintype W] [DecidableEq W], n0_T46 ≤ Fintype.card W →
      ∀ G : Finset (W × W), IsLooplessDigraph G →
        IsRobustOutExpander (hamNuT46 d' ηPE) (closeTau0 d' ηPE) G →
        (∀ v : W, closeAlpha0 d' ηPE * (Fintype.card W : ℝ) ≤ (dOut G v : ℝ) ∧
          closeAlpha0 d' ηPE * (Fintype.card W : ℝ) ≤ (dIn G v : ℝ)) →
        ∃ C : Finset (W × W), IsDirHamiltonCycle G C) :
    ∃ M : Fin N_tot → Finset (V × V),
      (∀ j, M j ⊆ BcPE) ∧
      (∀ j1 j2, j1 ≠ j2 → Disjoint (M j1) (M j2)) ∧
      (∀ j, Disjoint (P j) (M j)) ∧
      (∀ j, IsDirHamiltonCycle (P j ∪ M j) (P j ∪ M j)) ∧
      (∀ j, ∀ v ∈ V0, dOut (M j) v = 0 ∧ dIn (M j) v = 0) ∧
      (∀ j, ∀ v ∉ V0, dOut (M j) v = 1 - dOut (P j) v ∧ dIn (M j) v = 1 - dIn (P j) v) := by
  have hind : ∀ s : ℕ, (hs : s ≤ N_tot) → ∃ M : Fin s → Finset (V × V),
      (∀ j : Fin s, M j ⊆ BcPE) ∧
      (∀ j1 j2 : Fin s, j1 ≠ j2 → Disjoint (M j1) (M j2)) ∧
      (∀ j : Fin s, Disjoint (P ⟨j.1, by omega⟩) (M j)) ∧
      (∀ j : Fin s, IsDirHamiltonCycle (P ⟨j.1, by omega⟩ ∪ M j) (P ⟨j.1, by omega⟩ ∪ M j)) ∧
      (∀ j : Fin s, ∀ v ∈ V0, dOut (M j) v = 0 ∧ dIn (M j) v = 0) ∧
      (∀ j : Fin s, ∀ v ∉ V0, dOut (M j) v = 1 - dOut (P ⟨j.1, by omega⟩) v ∧
        dIn (M j) v = 1 - dIn (P ⟨j.1, by omega⟩) v) := by
    intro s
    induction s with
    | zero =>
      exact fun _ => ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ s ih =>
      intro hs
      obtain ⟨M, hM_sub, hM_disj, hPM_disj, hM_ham, hM_V0, hM_deg⟩ := ih (by omega)
      set U_cur : Finset (V × V) := Finset.univ.biUnion M
      have hU_deg : ∀ v : V,
          (dOut U_cur v : ℝ) ≤ (closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE / 32768) * (m : ℝ) ∧
          (dIn U_cur v : ℝ) ≤ (closeRhoCA d' ηPE * d' * closeAlpha0 d' ηPE / 32768) * (m : ℝ) := by
        intro v
        have hOut_le : dOut U_cur v ≤ s := by
          rw [dOut_biUnion_disj _ _ (fun i _ j _ hij => hM_disj i j hij)]
          calc ∑ j : Fin s, dOut (M j) v ≤ ∑ _j : Fin s, 1 := Finset.sum_le_sum (fun j _ => by
                by_cases hv : v ∈ V0
                · rw [(hM_V0 j v hv).1]; omega
                · rw [(hM_deg j v hv).1]; omega)
            _ = s := by simp
        have hIn_le : dIn U_cur v ≤ s := by
          rw [dIn_biUnion_disj _ _ (fun i _ j _ hij => hM_disj i j hij)]
          calc ∑ j : Fin s, dIn (M j) v ≤ ∑ _j : Fin s, 1 := Finset.sum_le_sum (fun j _ => by
                by_cases hv : v ∈ V0
                · rw [(hM_V0 j v hv).2]; omega
                · rw [(hM_deg j v hv).2]; omega)
            _ = s := by simp
        exact ⟨le_trans (by exact_mod_cast (le_trans hOut_le (by omega : s ≤ N_tot))) hN_ub,
          le_trans (by exact_mod_cast (le_trans hIn_le (by omega : s ≤ N_tot))) hN_ub⟩
      let js : Fin N_tot := ⟨s, by omega⟩
      obtain ⟨Ms, hMs_sub, hPs_disj, hMs_ham, hMs_V0, hMs_deg⟩ :=
        close_single_layer hL hL2 hm_pos hd' hd'1 hηPE le_rfl hn3 hn0_le hn0_pos hm_large
          hVc_card hVc_disj hV0_disj hV_cov hD'_reg hBc_good hU_deg
          (hP_acyc js) (hP_V0 js) (hP_deg js) (hP_bal js)
          (hBc_out js) (hBc_in js) (hD_out js) (hD_in js) hT46
      let M' : Fin (s + 1) → Finset (V × V) := fun j => if h : j.1 < s then M ⟨j.1, h⟩ else Ms
      have hMs_disj_U : Disjoint U_cur Ms := Finset.disjoint_left.mpr (fun p hpU hpMs =>
        (Finset.mem_sdiff.mp (hMs_sub hpMs)).2 hpU)
      refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; dsimp only [M']; split_ifs with h
        · exact hM_sub ⟨j.1, h⟩
        · exact hMs_sub.trans Finset.sdiff_subset
      · intro j1 j2 hne; dsimp only [M']; split_ifs with h1 h2 h2
        · exact hM_disj ⟨j1.1, h1⟩ ⟨j2.1, h2⟩ (fun h => hne (Fin.ext (congrArg (Fin.val : Fin s → ℕ) h)))
        · exact hMs_disj_U.mono_left (Finset.subset_biUnion_of_mem M (Finset.mem_univ (⟨j1.1, h1⟩ : Fin s)))
        · exact (hMs_disj_U.mono_left (Finset.subset_biUnion_of_mem M (Finset.mem_univ (⟨j2.1, h2⟩ : Fin s)))).symm
        · exact absurd (Fin.ext (by omega : j1.1 = j2.1)) hne
      · intro j; dsimp only [M']; split_ifs with h
        · exact hPM_disj ⟨j.1, h⟩
        · have hj : (⟨j.1, by omega⟩ : Fin N_tot) = js := Fin.ext (by dsimp [js]; omega)
          rw [hj]; exact hPs_disj
      · intro j; dsimp only [M']; split_ifs with h
        · exact hM_ham ⟨j.1, h⟩
        · have hj : (⟨j.1, by omega⟩ : Fin N_tot) = js := Fin.ext (by dsimp [js]; omega)
          rw [hj]; exact hMs_ham
      · intro j v hv; dsimp only [M']; split_ifs with h
        · exact hM_V0 ⟨j.1, h⟩ v hv
        · exact hMs_V0 v hv
      · intro j v hv; dsimp only [M']; split_ifs with h
        · exact hM_deg ⟨j.1, h⟩ v hv
        · have hj : (⟨j.1, by omega⟩ : Fin N_tot) = js := Fin.ext (by dsimp [js]; omega)
          rw [hj]; exact hMs_deg v hv
  simpa only [Fin.eta] using hind N_tot le_rfl

end LayerClose

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb
