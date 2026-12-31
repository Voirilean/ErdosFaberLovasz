import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu.SlotState

/-!
# Event-counting and trace lemmas for `PrefixBu`

Provides:
1. Lower/upper cardinality bounds on `prefixAvail` and its filtered subsets via `pairArcCard_sdiff_ge`.
2. Canonical subset selector `canonSubset` of size `min S.card M`.
3. Trace-freezing lemmas showing that `layer j` and `step idx j` are finalized once all slots of
   layer `j` have elapsed, and bridging slot-filter counts to `step`/`layer` filter counts.
4. Matching-spoiling bound `untouched_arcs_ge` for the `j' < j0` upper-tail pair event.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

section PrefixEvents

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Canonical subset of `S` of cardinality `min S.card M`. -/
noncomputable def canonSubset {α : Type*} [DecidableEq α] (S : Finset α) (M : ℕ) : Finset α :=
  Classical.choose (Finset.exists_subset_card_eq (Nat.min_le_left S.card M))

lemma canonSubset_subset {α : Type*} [DecidableEq α] (S : Finset α) (M : ℕ) :
    canonSubset S M ⊆ S :=
  (Classical.choose_spec (Finset.exists_subset_card_eq (Nat.min_le_left S.card M))).1

lemma canonSubset_card {α : Type*} [DecidableEq α] (S : Finset α) (M : ℕ) :
    (canonSubset S M).card = min S.card M :=
  (Classical.choose_spec (Finset.exists_subset_card_eq (Nat.min_le_left S.card M))).2

lemma prefixAvail_subset_prod {L rE N_st b0 : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (eSt : Fin N_st ≃ StepIdx len)
    (D Be Bq : Finset (V × V)) (Vc : Fin L → Finset V)
    (E Q : Fin rE → Finset (V × V))
    (t : ℕ) (ht : t < (rE / 2) * (N_st * b0)) (s : PrefixState V (rE / 2) N_st) :
    prefixAvail (b0 := b0) hL len seq eSt D Be Bq Vc E Q t s ⊆
      Vc (stepCa hL len seq (eSt (slotStFin ht))) ×ˢ Vc (stepCb len seq (eSt (slotStFin ht))) := by
  intro a ha
  simp only [prefixAvail, dif_pos ht, Finset.mem_filter, Finset.mem_sdiff, eqIsoSet] at ha
  exact Finset.mem_product.2 ⟨ha.2.1.1.1, ha.2.2.1.1⟩

lemma prefixAvail_card_le_msq {L rE N_st b0 m : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (eSt : Fin N_st ≃ StepIdx len)
    (D Be Bq : Finset (V × V)) (Vc : Fin L → Finset V)
    (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (E Q : Fin rE → Finset (V × V))
    (t : ℕ) (ht : t < (rE / 2) * (N_st * b0)) (s : PrefixState V (rE / 2) N_st) :
    ((prefixAvail (b0 := b0) hL len seq eSt D Be Bq Vc E Q t s).card : ℝ) ≤ (m : ℝ) ^ 2 := by
  have h1 : (prefixAvail (b0 := b0) hL len seq eSt D Be Bq Vc E Q t s).card ≤ m * m := by
    calc (prefixAvail (b0 := b0) hL len seq eSt D Be Bq Vc E Q t s).card
        ≤ (Vc (stepCa hL len seq (eSt (slotStFin ht))) ×ˢ Vc (stepCb len seq (eSt (slotStFin ht)))).card :=
          Finset.card_le_card (prefixAvail_subset_prod hL len seq eSt D Be Bq Vc E Q t ht s)
      _ = m * m := by rw [Finset.card_product, hVc_card, hVc_card]
  have h1r : ((prefixAvail (b0 := b0) hL len seq eSt D Be Bq Vc E Q t s).card : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
    exact_mod_cast h1
  linarith [sq (m : ℝ)]

lemma prefixAvail_touch_le {L rE N_st b0 m : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (eSt : Fin N_st ≃ StepIdx len)
    (D Be Bq : Finset (V × V)) (Vc : Fin L → Finset V)
    (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (E Q : Fin rE → Finset (V × V))
    (t : ℕ) (ht : t < (rE / 2) * (N_st * b0)) (s : PrefixState V (rE / 2) N_st)
    (V_sub : Finset V) :
    ((prefixAvail (b0 := b0) hL len seq eSt D Be Bq Vc E Q t s).filter
        (fun a => a.1 ∈ V_sub ∨ a.2 ∈ V_sub)).card ≤ 2 * V_sub.card * m := by
  classical
  let A := prefixAvail (b0 := b0) hL len seq eSt D Be Bq Vc E Q t s
  let ca := stepCa hL len seq (eSt (slotStFin ht))
  let cb := stepCb len seq (eSt (slotStFin ht))
  have hsub : A.filter (fun a => a.1 ∈ V_sub ∨ a.2 ∈ V_sub) ⊆
      (V_sub ×ˢ Vc cb) ∪ (Vc ca ×ˢ V_sub) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have hprod := Finset.mem_product.1 (prefixAvail_subset_prod hL len seq eSt D Be Bq Vc E Q t ht s ha.1)
    rcases ha.2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_product.2 ⟨h1, hprod.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.2 ⟨hprod.1, h2⟩)
  calc (A.filter (fun a => a.1 ∈ V_sub ∨ a.2 ∈ V_sub)).card
      ≤ ((V_sub ×ˢ Vc cb) ∪ (Vc ca ×ˢ V_sub)).card := Finset.card_le_card hsub
    _ ≤ (V_sub ×ˢ Vc cb).card + (Vc ca ×ˢ V_sub).card := Finset.card_union_le _ _
    _ = V_sub.card * m + m * V_sub.card := by
        rw [Finset.card_product, Finset.card_product, hVc_card, hVc_card]
    _ = 2 * V_sub.card * m := by ring

lemma prefixAvail_filter_pair_ge {ε d : ℝ} {L rE N_st b0 m : ℕ} (hL : 0 < L)
    (hd0 : 0 < d) (hε_d4 : ε ≤ d / 4) (hm : 0 < m)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (eSt : Fin N_st ≃ StepIdx len)
    (D Be Bq : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (hVc_card : ∀ c : Fin L, (Vc c).card = m)
    (hV0_disj : ∀ c : Fin L, Disjoint V0 (Vc c))
    (hBe_V0 : ∀ a ∈ Be, a.1 ∈ V0 ∨ a.2 ∈ V0)
    (E Q : Fin rE → Finset (V × V))
    (t : ℕ) (ht : t < (rE / 2) * (N_st * b0)) (s : PrefixState V (rE / 2) N_st)
    (hreg : IsEpsRegular ε D (Vc (stepCa hL len seq (eSt (slotStFin ht))))
      (Vc (stepCb len seq (eSt (slotStFin ht)))))
    (hdens : d ≤ pairDensity D (Vc (stepCa hL len seq (eSt (slotStFin ht))))
      (Vc (stepCb len seq (eSt (slotStFin ht)))))
    (X Y : Finset V)
    (hX_sub : X ⊆ eqIsoSet Vc E Q (toFull (slotJ ht)) (stepCa hL len seq (eSt (slotStFin ht))) \
      (forbDeg rE s ∪ forbLay s (slotJ ht)))
    (hY_sub : Y ⊆ eqIsoSet Vc E Q (toFull (slotJ ht)) (stepCb len seq (eSt (slotStFin ht))) \
      (forbDeg rE s ∪ forbLay s (slotJ ht)))
    (hX_pos : 0 < X.card) (hY_pos : 0 < Y.card)
    (hX_eps : ε * (m : ℝ) ≤ (X.card : ℝ)) (hY_eps : ε * (m : ℝ) ≤ (Y.card : ℝ))
    (hBad_deg : ∀ u ∈ X, (dOut (Bq ∪ s.bu) u : ℝ) ≤ (d / 4) * (Y.card : ℝ)) :
    (d / 2) * (X.card : ℝ) * (Y.card : ℝ) ≤
      (((prefixAvail (b0 := b0) hL len seq eSt D Be Bq Vc E Q t s).filter
        (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card : ℝ) := by
  classical
  let ca := stepCa hL len seq (eSt (slotStFin ht))
  let cb := stepCb len seq (eSt (slotStFin ht))
  have hXA : X ⊆ Vc ca := fun u hu => (Finset.mem_filter.1 (Finset.mem_sdiff.1 (hX_sub hu)).1).1
  have hYB : Y ⊆ Vc cb := fun w hw => (Finset.mem_filter.1 (Finset.mem_sdiff.1 (hY_sub hw)).1).1
  have hpair := pairArcCard_sdiff_ge hd0 hε_d4 hm (hVc_card ca) (hVc_card cb) hreg hdens
    hXA hYB hX_pos hY_pos hX_eps hY_eps hBad_deg
  have hsub : (D \ (Bq ∪ s.bu)).filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y) ⊆
      (prefixAvail (b0 := b0) hL len seq eSt D Be Bq Vc E Q t s).filter (fun a => a.1 ∈ X ∧ a.2 ∈ Y) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union] at ha
    rw [Finset.mem_filter]
    refine ⟨?_, ha.2⟩
    simp only [prefixAvail, dif_pos ht, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
    have haNotBe : a ∉ Be := by
      intro hbe
      rcases hBe_V0 a hbe with h1 | h2
      · exact Finset.disjoint_left.1 (hV0_disj ca) h1 (hXA ha.2.1)
      · exact Finset.disjoint_left.1 (hV0_disj cb) h2 (hYB ha.2.2)
    refine ⟨⟨ha.1.1, ?_⟩,
      by simpa [Finset.mem_sdiff, Finset.mem_union] using hX_sub ha.2.1,
      by simpa [Finset.mem_sdiff, Finset.mem_union] using hY_sub ha.2.2⟩
    push_neg; exact ⟨⟨haNotBe, fun h => ha.1.2 (Or.inl h)⟩, fun h => ha.1.2 (Or.inr h)⟩
  have hle : (pairArcCard (D \ (Bq ∪ s.bu)) X Y : ℝ) ≤
      (((prefixAvail (b0 := b0) hL len seq eSt D Be Bq Vc E Q t s).filter
        (fun a => a.1 ∈ X ∧ a.2 ∈ Y)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans hpair hle

/-- Trace freezing: once `t ≥ (j.1 + 1) * (N_st * b0)`, `layer j` and `step idx j` never change. -/
lemma trace_layer_frozen {K N_st b0 : ℕ}
    (tr : ℕ → PrefixState V K N_st) (ch : ℕ → V × V)
    (hstep : ∀ t < K * (N_st * b0), tr (t + 1) = prefixStepFn (b0 := b0) t (tr t) (ch t))
    (j : Fin K) {t1 t2 : ℕ}
    (ht1 : (j.1 + 1) * (N_st * b0) ≤ t1) (ht12 : t1 ≤ t2) (ht2 : t2 ≤ K * (N_st * b0)) :
    (tr t2).layer j = (tr t1).layer j ∧ ∀ idx : Fin N_st, (tr t2).step idx j = (tr t1).step idx j := by
  induction t2 with
  | zero =>
    have : t1 = 0 := by omega
    subst this; exact ⟨rfl, fun _ => rfl⟩
  | succ k ih =>
    rcases eq_or_lt_of_le ht12 with rfl | hlt
    · exact ⟨rfl, fun _ => rfl⟩
    · have hk1 : t1 ≤ k := Nat.lt_succ_iff.1 hlt
      have hk_lt : k < K * (N_st * b0) := by omega
      obtain ⟨hL, hS⟩ := ih hk1 (le_of_lt hk_lt)
      have hne : j ≠ slotJ hk_lt := by
        intro heq
        have hval : j.1 = k / (N_st * b0) := congrArg Fin.val heq
        have hpos : 0 < N_st * b0 := by
          by_contra h0; push_neg at h0
          have : N_st * b0 = 0 := Nat.eq_zero_of_le_zero h0
          rw [this, mul_zero] at hk_lt; omega
        have hge : j.1 + 1 ≤ k / (N_st * b0) := (Nat.le_div_iff_mul_le hpos).2 (by omega)
        omega
      rw [hstep k hk_lt]
      simp only [prefixStepFn, dif_pos hk_lt, hne, ↓reduceIte, and_false]
      exact ⟨hL, hS⟩

/-- Exact characterization of `(tr T).step idx j` and `(tr T).layer j` in terms of `ch`. -/
lemma trace_mem_step_iff {K N_st b0 : ℕ}
    (tr : ℕ → PrefixState V K N_st) (ch : ℕ → V × V)
    (htr0 : tr 0 = prefixInitState V K N_st)
    (hstep : ∀ t < K * (N_st * b0), tr (t + 1) = prefixStepFn (b0 := b0) t (tr t) (ch t))
    (k : ℕ) (hk : k ≤ K * (N_st * b0)) (idx : Fin N_st) (j : Fin K) (a : V × V) :
    a ∈ (tr k).step idx j ↔
      ∃ t < k, ∃ h : t < K * (N_st * b0), slotJ h = j ∧ slotStFin h = idx ∧ ch t = a := by
  induction k with
  | zero => simp [htr0, prefixInitState]
  | succ m ih =>
    have hm_lt : m < K * (N_st * b0) := by omega
    rw [hstep m hm_lt]
    simp only [prefixStepFn, dif_pos hm_lt]
    by_cases hmatch : idx = slotStFin hm_lt ∧ j = slotJ hm_lt
    · rw [if_pos hmatch, Finset.mem_insert, ih (le_of_lt hm_lt)]
      constructor
      · rintro (rfl | ⟨t, htm, ht, hj, hi, hch⟩)
        · exact ⟨m, Nat.lt_succ_self m, hm_lt, hmatch.2.symm, hmatch.1.symm, rfl⟩
        · exact ⟨t, Nat.lt_succ_of_lt htm, ht, hj, hi, hch⟩
      · rintro ⟨t, htm, ht, hj, hi, hch⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 htm) with rfl | hlt
        · exact Or.inl hch.symm
        · exact Or.inr ⟨t, hlt, ht, hj, hi, hch⟩
    · rw [if_neg hmatch, ih (le_of_lt hm_lt)]
      constructor
      · rintro ⟨t, htm, ht, hj, hi, hch⟩
        exact ⟨t, Nat.lt_succ_of_lt htm, ht, hj, hi, hch⟩
      · rintro ⟨t, htm, ht, hj, hi, hch⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 htm) with rfl | hlt
        · exact absurd ⟨hi.symm, hj.symm⟩ hmatch
        · exact ⟨t, hlt, ht, hj, hi, hch⟩

/-- Injectivity of `ch` on `{t | t < T}` when `ch t ∈ prefixAvail t (tr t)`. -/
lemma trace_ch_injOn {L rE N_st b0 : ℕ} (hL : 0 < L)
    (len : Fin L → ℕ) (seq : ∀ i : Fin L, Fin (len i + 1) → Fin L)
    (eSt : Fin N_st ≃ StepIdx len)
    (D Be Bq : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V)
    (E Q : Fin rE → Finset (V × V))
    (tr : ℕ → PrefixState V (rE / 2) N_st) (ch : ℕ → V × V)
    (htr0 : tr 0 = prefixInitState V (rE / 2) N_st)
    (hinv : ∀ t ≤ (rE / 2) * (N_st * b0), PrefixInv (b0 := b0) hL len seq eSt D Be Bq V0 Vc E Q t (tr t))
    (hch : ∀ t < (rE / 2) * (N_st * b0),
      ch t ∈ prefixAvail (b0 := b0) hL len seq eSt D Be Bq Vc E Q t (tr t) ∧
      tr (t + 1) = prefixStepFn (b0 := b0) t (tr t) (ch t)) :
    Set.InjOn ch {t | t < (rE / 2) * (N_st * b0)} := by
  have hmem_bu : ∀ t1 t2, t1 < t2 → t2 ≤ (rE / 2) * (N_st * b0) → ch t1 ∈ (tr t2).bu := by
    intro t1 t2 hlt ht2
    induction t2 with
    | zero => omega
    | succ k ih =>
      have hk : k < (rE / 2) * (N_st * b0) := by omega
      rw [(hch k hk).2]
      simp only [prefixStepFn, dif_pos hk, Finset.mem_insert]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt) with rfl | hlt'
      · exact Or.inl rfl
      · exact Or.inr (ih hlt' (le_of_lt hk))
  intro t1 ht1 t2 ht2 heq
  have ht1' : t1 < (rE / 2) * (N_st * b0) := ht1
  have ht2' : t2 < (rE / 2) * (N_st * b0) := ht2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem := hmem_bu t1 t2 hlt (le_of_lt ht2')
    have hnot : ch t2 ∉ (tr t2).bu := by
      have ha := (hch t2 ht2').1
      simp only [prefixAvail, dif_pos ht2', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union] at ha
      exact fun h => ha.1.2 (Or.inr h)
    exact hnot (heq ▸ hmem)
  · have hmem := hmem_bu t2 t1 hgt (le_of_lt ht1')
    have hnot : ch t1 ∉ (tr t1).bu := by
      have ha := (hch t1 ht1').1
      simp only [prefixAvail, dif_pos ht1', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union] at ha
      exact fun h => ha.1.2 (Or.inr h)
    exact hnot (heq.symm ▸ hmem)

/-- Matching-spoiling bound: if `S_sub` has max total degree `≤ 1` and `V_sub` is its vertex set,
then at most `2 * |B.filter (touches V_sub)|` arcs of `S_sub` share an endpoint with `B`. -/
lemma untouched_arcs_ge (S_sub B : Finset (V × V))
    (hS_deg : ∀ v : V, dOut S_sub v + dIn S_sub v ≤ 1) :
    let V_sub := S_sub.image Prod.fst ∪ S_sub.image Prod.snd
    S_sub.card ≤
      (S_sub.filter (fun e =>
        dOut B e.1 = 0 ∧ dIn B e.1 = 0 ∧ dOut B e.2 = 0 ∧ dIn B e.2 = 0)).card +
      2 * (B.filter (fun a => a.1 ∈ V_sub ∨ a.2 ∈ V_sub)).card := by
  classical
  dsimp only
  let V_sub := S_sub.image Prod.fst ∪ S_sub.image Prod.snd
  let good := S_sub.filter (fun e =>
    dOut B e.1 = 0 ∧ dIn B e.1 = 0 ∧ dOut B e.2 = 0 ∧ dIn B e.2 = 0)
  let bad := S_sub.filter (fun e =>
    ¬ (dOut B e.1 = 0 ∧ dIn B e.1 = 0 ∧ dOut B e.2 = 0 ∧ dIn B e.2 = 0))
  have hpart : good.card + bad.card = S_sub.card :=
    Finset.filter_card_add_filter_neg_card_eq_card _
  let Bhit := B.filter (fun a => a.1 ∈ V_sub ∨ a.2 ∈ V_sub)
  let Vhit := Bhit.image Prod.fst ∪ Bhit.image Prod.snd
  have hbad_le : bad.card ≤ Vhit.card := by
    have hsub : bad ⊆ Vhit.biUnion (fun v => S_sub.filter (fun e => e.1 = v ∨ e.2 = v)) := by
      intro e he
      rw [Finset.mem_filter] at he
      have hpos : 0 < dOut B e.1 ∨ 0 < dIn B e.1 ∨ 0 < dOut B e.2 ∨ 0 < dIn B e.2 := by omega
      have he1_V : e.1 ∈ V_sub := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he.1)
      have he2_V : e.2 ∈ V_sub := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he.1)
      rcases hpos with h1 | h2 | h3 | h4
      · obtain ⟨a, ha⟩ := Finset.card_pos.1 h1; rw [Finset.mem_filter] at ha
        have haB : a ∈ Bhit := Finset.mem_filter.2 ⟨ha.1, Or.inl (ha.2.symm ▸ he1_V)⟩
        have hv : e.1 ∈ Vhit := Finset.mem_union_left _ (ha.2 ▸ Finset.mem_image_of_mem _ haB)
        exact Finset.mem_biUnion.2 ⟨e.1, hv, Finset.mem_filter.2 ⟨he.1, Or.inl rfl⟩⟩
      · obtain ⟨a, ha⟩ := Finset.card_pos.1 h2; rw [Finset.mem_filter] at ha
        have haB : a ∈ Bhit := Finset.mem_filter.2 ⟨ha.1, Or.inr (ha.2.symm ▸ he1_V)⟩
        have hv : e.1 ∈ Vhit := Finset.mem_union_right _ (ha.2 ▸ Finset.mem_image_of_mem _ haB)
        exact Finset.mem_biUnion.2 ⟨e.1, hv, Finset.mem_filter.2 ⟨he.1, Or.inl rfl⟩⟩
      · obtain ⟨a, ha⟩ := Finset.card_pos.1 h3; rw [Finset.mem_filter] at ha
        have haB : a ∈ Bhit := Finset.mem_filter.2 ⟨ha.1, Or.inl (ha.2.symm ▸ he2_V)⟩
        have hv : e.2 ∈ Vhit := Finset.mem_union_left _ (ha.2 ▸ Finset.mem_image_of_mem _ haB)
        exact Finset.mem_biUnion.2 ⟨e.2, hv, Finset.mem_filter.2 ⟨he.1, Or.inr rfl⟩⟩
      · obtain ⟨a, ha⟩ := Finset.card_pos.1 h4; rw [Finset.mem_filter] at ha
        have haB : a ∈ Bhit := Finset.mem_filter.2 ⟨ha.1, Or.inr (ha.2.symm ▸ he2_V)⟩
        have hv : e.2 ∈ Vhit := Finset.mem_union_right _ (ha.2 ▸ Finset.mem_image_of_mem _ haB)
        exact Finset.mem_biUnion.2 ⟨e.2, hv, Finset.mem_filter.2 ⟨he.1, Or.inr rfl⟩⟩
    calc bad.card
        ≤ (Vhit.biUnion (fun v => S_sub.filter (fun e => e.1 = v ∨ e.2 = v))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ v ∈ Vhit, (S_sub.filter (fun e => e.1 = v ∨ e.2 = v)).card := Finset.card_biUnion_le
      _ ≤ ∑ v ∈ Vhit, (dOut S_sub v + dIn S_sub v) := Finset.sum_le_sum fun v _ => by
          have hu : S_sub.filter (fun e => e.1 = v ∨ e.2 = v) =
              S_sub.filter (fun e => e.1 = v) ∪ S_sub.filter (fun e => e.2 = v) := by
            ext e; simp [Finset.mem_filter, Finset.mem_union, and_or_left]
          rw [hu]; exact Finset.card_union_le _ _
      _ ≤ ∑ _v ∈ Vhit, 1 := Finset.sum_le_sum fun v _ => hS_deg v
      _ = Vhit.card := by simp
  have hVhit_le : Vhit.card ≤ 2 * Bhit.card := by
    calc Vhit.card
        ≤ (Bhit.image Prod.fst).card + (Bhit.image Prod.snd).card := Finset.card_union_le _ _
      _ ≤ Bhit.card + Bhit.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * Bhit.card := by omega
  change S_sub.card ≤ good.card + 2 * Bhit.card
  omega

end PrefixEvents

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PrefixBu
