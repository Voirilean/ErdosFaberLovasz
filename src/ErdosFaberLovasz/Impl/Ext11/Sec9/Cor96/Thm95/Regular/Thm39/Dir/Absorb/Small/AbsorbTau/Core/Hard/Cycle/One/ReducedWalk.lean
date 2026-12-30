import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardCycleAux

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Reduced-Digraph Exact-Length Walks & Degree-1 Arc 3-Coloring (`EFL_CORE_HARD_CYCLE_ONE`)

Provides:
1. `exists_exact_len_walk`: in any robust `(ν', τ')`-outexpander `R` on `Fin L`
   with minimum semidegree `≥ 2 τ' L` (`0 < ν'`, `0 < τ' < 1/2`), every pair
   `(x, y)` is joined by a directed walk in `R` of the **exact** fixed length
   `t0 = Nat.ceil (1 / ν') + 2`.
2. `three_color_deg1_arcs`: every loopless subdigraph `S` with `dOut S v ≤ 1` and
   `dIn S v ≤ 1` partitions into 3 subsets `S 0, S 1, S 2` of pairwise
   vertex-disjoint arcs.
3. Cyclic index helpers `cycPred`, `cycPred_cycSucc`, `cycSucc_cycPred`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.ReducedWalk

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux

/-- Cyclic predecessor on `Fin L` (inverse to `cycSucc hL`). -/
def cycPred {L : ℕ} (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL⟩

lemma cycPred_cycSucc {L : ℕ} (hL : 0 < L) (i : Fin L) :
    cycPred hL (cycSucc hL i) = i := by
  apply Fin.ext
  change ((i.1 + 1) % L + L - 1) % L = i.1
  have hi := i.2
  by_cases h : i.1 + 1 < L
  · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + L - 1 = i.1 + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.1 + 1 = L := by omega
    rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
    omega

lemma cycSucc_cycPred {L : ℕ} (hL : 0 < L) (i : Fin L) :
    cycSucc hL (cycPred hL i) = i := by
  apply Fin.ext
  change ((i.1 + L - 1) % L + 1) % L = i.1
  have hi := i.2
  by_cases h : i.1 = 0
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
        show L - 1 + 1 = L by omega, Nat.mod_self]
  · rw [show i.1 + L - 1 = (i.1 - 1) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.1 - 1 < L),
        show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]

lemma cycSucc_injective {L : ℕ} (hL : 0 < L) : Function.Injective (cycSucc hL) := by
  intro i j hij
  have := congrArg (cycPred hL) hij
  rwa [cycPred_cycSucc, cycPred_cycSucc] at this

/-- Vertices reachable from `x` in `R` by a directed walk of exact length `t`. -/
private def reach {L : ℕ} (R : Finset (Fin L × Fin L)) (x : Fin L) : ℕ → Finset (Fin L)
  | 0 => {x}
  | t + 1 => Finset.univ.filter (fun v => ∃ u ∈ reach R x t, (u, v) ∈ R)

private lemma mem_reach_succ {L : ℕ} (R : Finset (Fin L × Fin L)) (x : Fin L)
    (t : ℕ) (v : Fin L) :
    v ∈ reach R x (t + 1) ↔ ∃ u ∈ reach R x t, (u, v) ∈ R := by
  simp [reach]

private lemma reach_exists_walk {L : ℕ} (R : Finset (Fin L × Fin L)) (x : Fin L) :
    ∀ (t : ℕ) (y : Fin L), y ∈ reach R x t →
      ∃ w : Fin (t + 1) → Fin L,
        w ⟨0, Nat.zero_lt_succ t⟩ = x ∧
        w ⟨t, Nat.lt_succ_self t⟩ = y ∧
        ∀ s : Fin t, (w ⟨s.1, by omega⟩, w ⟨s.1 + 1, by omega⟩) ∈ R
  | 0, y, hy => by
    have hxy : y = x := by simpa [reach] using hy
    refine ⟨fun _ => x, rfl, hxy.symm, fun s => Fin.elim0 s⟩
  | t + 1, y, hy => by
    rcases (mem_reach_succ R x t y).mp hy with ⟨u, hu, huy⟩
    rcases reach_exists_walk R x t u hu with ⟨w, hw0, hwt, hstep⟩
    let w' : Fin (t + 2) → Fin L := fun i =>
      if h : i.1 ≤ t then w ⟨i.1, by omega⟩ else y
    refine ⟨w', ?_, ?_, ?_⟩
    · simp only [w', Nat.zero_le, ↓reduceDIte]; exact hw0
    · simp only [w', show ¬(t + 1 ≤ t) by omega, ↓reduceDIte]
    · intro s
      by_cases hs : s.1 < t
      · simp only [w', show s.1 ≤ t by omega, show s.1 + 1 ≤ t by omega, ↓reduceDIte]
        exact hstep ⟨s.1, hs⟩
      · have hst : s.1 = t := by omega
        simp only [w', show s.1 ≤ t by omega, show ¬(s.1 + 1 ≤ t) by omega, ↓reduceDIte]
        have hws : w ⟨s.1, by omega⟩ = u := by
          have : (⟨s.1, by omega⟩ : Fin (t + 1)) = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext hst
          rw [this, hwt]
        rw [hws]; exact huy

private lemma card_inNbrs_eq_dIn {L : ℕ} (R : Finset (Fin L × Fin L)) (v : Fin L) :
    (inNbrs R v).card = dIn R v := by
  unfold inNbrs dIn
  refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Finset.mem_filter.mpr ⟨hu, rfl⟩
  · intro u1 _ u2 _ h; exact congrArg Prod.fst h
  · rintro ⟨a1, a2⟩ ha
    simp only [Finset.mem_filter] at ha
    rcases ha with ⟨haR, rfl⟩
    exact ⟨a1, by simp [haR], rfl⟩

private lemma card_reach_one_eq_dOut {L : ℕ} (R : Finset (Fin L × Fin L)) (x : Fin L) :
    (reach R x 1).card = dOut R x := by
  unfold dOut
  refine Finset.card_bij (fun v _ => (x, v)) ?_ ?_ ?_
  · intro v hv
    rw [mem_reach_succ] at hv
    rcases hv with ⟨u, hu, huv⟩
    have hux : u = x := by simpa [reach] using hu
    subst hux
    exact Finset.mem_filter.mpr ⟨huv, rfl⟩
  · intro v1 _ v2 _ h; exact congrArg Prod.snd h
  · rintro ⟨a1, a2⟩ ha
    simp only [Finset.mem_filter] at ha
    rcases ha with ⟨haR, rfl⟩
    refine ⟨a2, ?_, rfl⟩
    rw [mem_reach_succ]
    exact ⟨a1, by simp [reach], haR⟩

/-- In a robust `(ν', τ')`-outexpander `R` on `Fin L` (`0 < L`, `0 < ν'`, `0 < τ' < 1/2`)
with minimum semidegree `≥ 2 τ' L`, every pair `(x, y)` is connected by a directed walk
of the **exact** fixed length `Nat.ceil (1 / ν') + 2`. -/
theorem exists_exact_len_walk {L : ℕ} (hL : 0 < L)
    {ν' τ' : ℝ} (hν' : 0 < ν') (hτ' : 0 < τ') (hτ'half : τ' < 1 / 2)
    (R : Finset (Fin L × Fin L))
    (hexp : IsRobustOutExpander ν' τ' R)
    (hdeg : ∀ i : Fin L, 2 * τ' * (L : ℝ) ≤ (dOut R i : ℝ) ∧ 2 * τ' * (L : ℝ) ≤ (dIn R i : ℝ))
    (x y : Fin L) :
    let t0 := Nat.ceil (1 / ν') + 2
    ∃ w : Fin (t0 + 1) → Fin L,
      w ⟨0, Nat.zero_lt_succ t0⟩ = x ∧
      w ⟨t0, Nat.lt_succ_self t0⟩ = y ∧
      ∀ s : Fin t0, (w ⟨s.1, by omega⟩, w ⟨s.1 + 1, by omega⟩) ∈ R := by
  intro t0
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hcardFin : (Fintype.card (Fin L) : ℝ) = (L : ℝ) := by simp
  have hreach1 : 2 * τ' * (L : ℝ) ≤ ((reach R x 1).card : ℝ) := by
    rw [card_reach_one_eq_dOut]; exact (hdeg x).1
  have huniv_absorb : ∀ t : ℕ, reach R x t = Finset.univ → reach R x (t + 1) = Finset.univ := by
    intro t ht
    ext v
    simp only [Finset.mem_univ, iff_true, mem_reach_succ, ht]
    have hpos : (0 : ℝ) < ((inNbrs R v).card : ℝ) := by
      rw [card_inNbrs_eq_dIn]
      have h1 : (0 : ℝ) < 2 * τ' * (L : ℝ) := by positivity
      linarith [(hdeg v).2]
    have hne : (inNbrs R v).Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
    rcases hne with ⟨u, hu⟩
    simp only [inNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨u, trivial, hu⟩
  have hgt_to_univ : ∀ t : ℕ, (1 - τ') * (L : ℝ) < ((reach R x t).card : ℝ) →
      reach R x (t + 1) = Finset.univ := by
    intro t hbig
    ext v
    simp only [Finset.mem_univ, iff_true, mem_reach_succ]
    by_contra hnone
    push_neg at hnone
    have hdisj : Disjoint (inNbrs R v) (reach R x t) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [inNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
      exact hnone u hu2 hu1
    have hsum_le : (inNbrs R v).card + (reach R x t).card ≤ L := by
      calc (inNbrs R v).card + (reach R x t).card
          = (inNbrs R v ∪ reach R x t).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
        _ = L := by simp
    have hsum_real : ((inNbrs R v).card : ℝ) + ((reach R x t).card : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast hsum_le
    rw [card_inNbrs_eq_dIn] at hsum_real
    have hdv := (hdeg v).2
    have hτL : (0 : ℝ) < τ' * (L : ℝ) := mul_pos hτ' hLpos
    linarith
  have hstep_grow : ∀ t : ℕ,
      τ' * (L : ℝ) ≤ ((reach R x t).card : ℝ) →
      ((reach R x t).card : ℝ) ≤ (1 - τ') * (L : ℝ) →
      ((reach R x t).card : ℝ) + ν' * (L : ℝ) ≤ ((reach R x (t + 1)).card : ℝ) := by
    intro t hlo hhi
    have hRN := hexp.2.2 (reach R x t) (by rwa [hcardFin]) (by rwa [hcardFin])
    rw [hcardFin] at hRN
    have hsub : robustOutNbrs ν' R (reach R x t) ⊆ reach R x (t + 1) := by
      intro v hv
      unfold robustOutNbrs at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [hcardFin] at hv
      have hpos : (0 : ℝ) < ((inNbrs R v ∩ reach R x t).card : ℝ) :=
        lt_of_lt_of_le (mul_pos hν' hLpos) hv
      rcases Finset.card_pos.mp (by exact_mod_cast hpos) with ⟨u, hu⟩
      rcases Finset.mem_inter.mp hu with ⟨hu1, hu2⟩
      simp only [inNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
      exact (mem_reach_succ R x t v).mpr ⟨u, hu2, hu1⟩
    have hle : ((robustOutNbrs ν' R (reach R x t)).card : ℝ) ≤ ((reach R x (t + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  have hind : ∀ k : ℕ,
      reach R x (k + 1) = Finset.univ ∨
      2 * τ' * (L : ℝ) + (k : ℝ) * ν' * (L : ℝ) ≤ ((reach R x (k + 1)).card : ℝ) := by
    intro k
    induction k with
    | zero => right; simpa using hreach1
    | succ k ih =>
      rcases ih with huniv | hlb
      · left; exact huniv_absorb (k + 1) huniv
      · by_cases hbig : (1 - τ') * (L : ℝ) < ((reach R x (k + 1)).card : ℝ)
        · left; exact hgt_to_univ (k + 1) hbig
        · push_neg at hbig
          have hlo : τ' * (L : ℝ) ≤ ((reach R x (k + 1)).card : ℝ) := by
            have hkν : (0 : ℝ) ≤ (k : ℝ) * ν' * (L : ℝ) := by positivity
            have hτL : (0 : ℝ) < τ' * (L : ℝ) := mul_pos hτ' hLpos
            linarith
          have hgrow := hstep_grow (k + 1) hlo hbig
          right
          push_cast
          linarith
  have ht0_univ : reach R x t0 = Finset.univ := by
    have hprev := hind (Nat.ceil (1 / ν'))
    rcases hprev with huniv | hlb
    · exact huniv_absorb (Nat.ceil (1 / ν') + 1) huniv
    · have hceil : (1 / ν') ≤ (Nat.ceil (1 / ν') : ℝ) := Nat.le_ceil (1 / ν')
      have hmul : (1 : ℝ) ≤ (Nat.ceil (1 / ν') : ℝ) * ν' := by
        have := mul_le_mul_of_nonneg_right hceil hν'.le
        rwa [one_div_mul_cancel hν'.ne'] at this
      have hbig : (1 - τ') * (L : ℝ) < ((reach R x (Nat.ceil (1 / ν') + 1)).card : ℝ) := by
        have h1 : (L : ℝ) ≤ (Nat.ceil (1 / ν') : ℝ) * ν' * (L : ℝ) := by
          simpa using mul_le_mul_of_nonneg_right hmul hLpos.le
        have hτL : (0 : ℝ) < τ' * (L : ℝ) := mul_pos hτ' hLpos
        linarith
      exact hgt_to_univ (Nat.ceil (1 / ν') + 1) hbig
  have hy_mem : y ∈ reach R x t0 := by rw [ht0_univ]; exact Finset.mem_univ y
  exact reach_exists_walk R x t0 y hy_mem

/-- Two arcs are vertex-disjoint if their endpoints share no vertex. -/
def ArcVertexDisjoint {V : Type} (e1 e2 : V × V) : Prop :=
  e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1

/-- Every loopless subdigraph `S` with `dOut S v ≤ 1` and `dIn S v ≤ 1` partitions
into 3 pairwise disjoint arc sets `C 0, C 1, C 2` such that within each `C r`,
all distinct arcs are pairwise vertex-disjoint. -/
theorem three_color_deg1_arcs {V : Type} [DecidableEq V]
    (S : Finset (V × V)) (hloop : IsLooplessDigraph S)
    (hdeg : ∀ v : V, dOut S v ≤ 1 ∧ dIn S v ≤ 1) :
    ∃ C : Fin 3 → Finset (V × V),
      (∀ r1 r2 : Fin 3, r1 ≠ r2 → Disjoint (C r1) (C r2)) ∧
      Finset.univ.biUnion C = S ∧
      ∀ r : Fin 3, ∀ e1 ∈ C r, ∀ e2 ∈ C r, e1 ≠ e2 → ArcVertexDisjoint e1 e2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ∅, ?_, by ext x; simp, ?_⟩
    · intro r1 r2 _; exact Finset.disjoint_empty_left _
    · intro r e1 he1; exact False.elim (Finset.not_mem_empty e1 he1)
  | @insert e S he ih =>
    have hloopS : IsLooplessDigraph S := fun a ha => hloop a (Finset.mem_insert_of_mem ha)
    have hdegS : ∀ v : V, dOut S v ≤ 1 ∧ dIn S v ≤ 1 := by
      intro v
      have hsub : S ⊆ insert e S := Finset.subset_insert e S
      exact ⟨le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hdeg v).1,
             le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hdeg v).2⟩
    rcases ih hloopS hdegS with ⟨C, hdisj, hunion, hvd⟩
    have hno_out : ∀ a ∈ S, a.1 ≠ e.1 := by
      intro a ha hEq
      have hcard : 2 ≤ dOut (insert e S) e.1 := by
        unfold dOut
        have hsub : ({e, a} : Finset (V × V)) ⊆ (insert e S).filter (fun x => x.1 = e.1) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hxe | hxa
          · rw [hxe]; exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self e S, rfl⟩
          · rw [Finset.mem_singleton.mp hxa]
            exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ha, hEq⟩
        have hne : e ≠ a := fun h => he (h ▸ ha)
        have h2 : ({e, a} : Finset (V × V)).card = 2 := Finset.card_pair hne
        exact h2 ▸ Finset.card_le_card hsub
      have := (hdeg e.1).1; omega
    have hno_in : ∀ a ∈ S, a.2 ≠ e.2 := by
      intro a ha hEq
      have hcard : 2 ≤ dIn (insert e S) e.2 := by
        unfold dIn
        have hsub : ({e, a} : Finset (V × V)) ⊆ (insert e S).filter (fun x => x.2 = e.2) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hxe | hxa
          · rw [hxe]; exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self e S, rfl⟩
          · rw [Finset.mem_singleton.mp hxa]
            exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ha, hEq⟩
        have hne : e ≠ a := fun h => he (h ▸ ha)
        have h2 : ({e, a} : Finset (V × V)).card = 2 := Finset.card_pair hne
        exact h2 ▸ Finset.card_le_card hsub
      have := (hdeg e.2).2; omega
    let bad : Finset (V × V) := S.filter (fun a => a.2 = e.1 ∨ a.1 = e.2)
    have hbad_le : bad.card ≤ 2 := by
      have hsub : bad ⊆ S.filter (fun a => a.2 = e.1) ∪ S.filter (fun a => a.1 = e.2) := by
        intro a ha
        simp only [bad, Finset.mem_filter, Finset.mem_union] at ha ⊢
        rcases ha.2 with h1 | h2
        · left; exact ⟨ha.1, h1⟩
        · right; exact ⟨ha.1, h2⟩
      calc bad.card
          ≤ (S.filter (fun a => a.2 = e.1) ∪ S.filter (fun a => a.1 = e.2)).card :=
            Finset.card_le_card hsub
        _ ≤ (S.filter (fun a => a.2 = e.1)).card + (S.filter (fun a => a.1 = e.2)).card :=
            Finset.card_union_le _ _
        _ = dIn S e.1 + dOut S e.2 := rfl
        _ ≤ 1 + 1 := add_le_add (hdegS e.1).2 (hdegS e.2).1
        _ = 2 := rfl
    let usedColors : Finset (Fin 3) := Finset.univ.filter (fun r => ∃ a ∈ bad, a ∈ C r)
    have hused_le : usedColors.card ≤ bad.card := by
      have hex : ∀ r ∈ usedColors, ∃ a ∈ bad, a ∈ C r := by
        intro r hr; exact (Finset.mem_filter.mp hr).2
      choose f hf_bad hf_C using hex
      refine Finset.card_le_card_of_injOn (fun r => if hr : r ∈ usedColors then f r hr else e) ?_ ?_
      · intro r hr
        dsimp only
        rw [dif_pos hr]
        exact hf_bad r hr
      · intro r1 hr1 r2 hr2 hEq
        rw [Finset.mem_coe] at hr1 hr2
        dsimp only at hEq
        rw [dif_pos hr1, dif_pos hr2] at hEq
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj r1 r2 hne) (hf_C r1 hr1) (hEq ▸ hf_C r2 hr2)
    have hfree : ∃ r0 : Fin 3, r0 ∉ usedColors := by
      by_contra hall
      push_neg at hall
      have hcard3 : usedColors.card = 3 := by
        have hEq : usedColors = Finset.univ := by
          ext r; simp [hall r]
        rw [hEq]; simp
      omega
    rcases hfree with ⟨r0, hr0⟩
    let C' : Fin 3 → Finset (V × V) := fun r => if r = r0 then insert e (C r) else C r
    have he_not_C : ∀ r, e ∉ C r := by
      intro r her
      apply he
      rw [← hunion]
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, her⟩
    refine ⟨C', ?_, ?_, ?_⟩
    · intro r1 r2 hne
      dsimp only [C']
      split_ifs with h1 h2
      · exact False.elim (hne (h1.trans h2.symm))
      · rw [Finset.disjoint_insert_left]
        exact ⟨he_not_C r2, hdisj r1 r2 hne⟩
      · rw [Finset.disjoint_insert_right]
        exact ⟨he_not_C r1, hdisj r1 r2 hne⟩
      · exact hdisj r1 r2 hne
    · ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, C']
      constructor
      · rintro ⟨r, hr⟩
        split_ifs at hr with hrr0
        · rcases Finset.mem_insert.mp hr with rfl | hr'
          · left; rfl
          · right; rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hr'⟩
        · right; rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hr⟩
      · rintro (rfl | haS)
        · exact ⟨r0, by simp⟩
        · rw [← hunion] at haS
          rcases Finset.mem_biUnion.mp haS with ⟨r, _, har⟩
          refine ⟨r, ?_⟩
          split_ifs
          · exact Finset.mem_insert_of_mem har
          · exact har
    · intro r e1 he1 e2 he2 hne
      dsimp only [C'] at he1 he2
      by_cases hrr0 : r = r0
      · subst hrr0
        simp only [↓reduceIte, Finset.mem_insert] at he1 he2
        have he_disj : ∀ a ∈ C r, ArcVertexDisjoint e a := by
          intro a ha
          have haS : a ∈ S := by rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ha⟩
          have hnotbad : a ∉ bad := by
            intro hab
            apply hr0
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, a, hab, ha⟩
          simp only [bad, Finset.mem_filter, haS, true_and, not_or] at hnotbad
          exact ⟨Ne.symm (hno_out a haS), Ne.symm (hno_in a haS),
                 Ne.symm hnotbad.1, Ne.symm hnotbad.2⟩
        rcases he1 with rfl | h1 <;> rcases he2 with rfl | h2
        · exact False.elim (hne rfl)
        · exact he_disj e2 h2
        · rcases he_disj e1 h1 with ⟨c1, c2, c3, c4⟩
          exact ⟨c1.symm, c2.symm, c4.symm, c3.symm⟩
        · exact hvd r e1 h1 e2 h2 hne
      · simp only [hrr0, ↓reduceIte] at he1 he2
        exact hvd r e1 he1 e2 he2 hne

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.ReducedWalk
