import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardCycleAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.LowerSuperreg
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.ReducedWalk

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Balanced `V0`-Skeleton Construction (`EFL_CORE_HARD_CYCLE_ONE`)

For any forbidden cluster set `I_k ⊆ Fin L` of size `≤ (ν / 3) L`, constructs a
subdigraph `S ⊆ D_avail` covering `V0` (degree 1 in/out on `V0`, degree `≤ 1` on
`V \ V0`, avoiding `I_k` as tails and `cycSucc(I_k)` as heads) such that:
1. Every cyclic pair `(Vc i, Vc (cycSucc hL i))` for `i ∉ I_k` is **exactly balanced**:
   `|{u ∈ Vc i | dOut S u = 1}| = |{w ∈ Vc (cycSucc hL i) | dIn S w = 1}|`;
2. Every cluster `Vc i` has uniformly bounded load `≤ B` (`≪ m`, independent of `L1`);
3. Every arc `(a, b) ∈ S` with `b ∈ Vc j` has large out-degree of `a` into `Vc j`
   in `D_avail` (enabling `C_4` switching later).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.V0Skeleton

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.ReducedWalk

/-- Shifted reduced digraph: `(x, y) ∈ shiftR hL R ↔ (x, cycSucc hL y) ∈ R`. -/
def shiftR {L : ℕ} (hL : 0 < L) (R : Finset (Fin L × Fin L)) : Finset (Fin L × Fin L) :=
  Finset.univ.filter (fun p => (p.1, cycSucc hL p.2) ∈ R)

lemma mem_shiftR {L : ℕ} (hL : 0 < L) (R : Finset (Fin L × Fin L)) (x y : Fin L) :
    (x, y) ∈ shiftR hL R ↔ (x, cycSucc hL y) ∈ R := by
  simp [shiftR]

lemma dOut_shiftR {L : ℕ} (hL : 0 < L) (R : Finset (Fin L × Fin L)) (x : Fin L) :
    dOut (shiftR hL R) x = dOut R x := by
  unfold dOut
  refine Finset.card_bij (fun p _ => (p.1, cycSucc hL p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, mem_shiftR] at hp ⊢
    exact ⟨hp.1, hp.2⟩
  · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (cycSucc_injective hL h.2)
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter] at hp
    refine ⟨(a, cycPred hL b), ?_, by simp [cycSucc_cycPred]⟩
    simp only [Finset.mem_filter, mem_shiftR, cycSucc_cycPred]
    exact hp

lemma dIn_shiftR {L : ℕ} (hL : 0 < L) (R : Finset (Fin L × Fin L)) (y : Fin L) :
    dIn (shiftR hL R) y = dIn R (cycSucc hL y) := by
  unfold dIn
  refine Finset.card_bij (fun p _ => (p.1, cycSucc hL p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, mem_shiftR] at hp ⊢
    exact ⟨hp.1, congrArg (cycSucc hL) hp.2⟩
  · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (cycSucc_injective hL h.2)
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter] at hp
    rcases hp with ⟨hpR, rfl⟩
    refine ⟨(a, y), ?_, rfl⟩
    simp only [Finset.mem_filter, mem_shiftR]
    exact ⟨hpR, trivial⟩

lemma isRobustOutExpander_shiftR {L : ℕ} (hL : 0 < L) {ν' τ' : ℝ}
    (R : Finset (Fin L × Fin L)) (hexp : IsRobustOutExpander ν' τ' R) :
    IsRobustOutExpander ν' τ' (shiftR hL R) := by
  refine ⟨hexp.1, hexp.2.1, ?_⟩
  intro S hlo hhi
  have hR := hexp.2.2 S hlo hhi
  have hcard : (robustOutNbrs ν' (shiftR hL R) S).card = (robustOutNbrs ν' R S).card := by
    refine Finset.card_bij (fun y _ => cycSucc hL y) ?_ ?_ ?_
    · intro y hy
      unfold robustOutNbrs at hy ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have heq : inNbrs (shiftR hL R) y = inNbrs R (cycSucc hL y) := by
        ext u; simp [inNbrs, mem_shiftR]
      rwa [heq] at hy
    · intro y1 _ y2 _ h; exact cycSucc_injective hL h
    · intro z hz
      refine ⟨cycPred hL z, ?_, cycSucc_cycPred hL z⟩
      unfold robustOutNbrs at hz ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      have heq : inNbrs (shiftR hL R) (cycPred hL z) = inNbrs R z := by
        ext u; simp [inNbrs, mem_shiftR, cycSucc_cycPred]
      rwa [heq]
  rw [hcard]; exact hR

/-- Short simple path in `shiftR hL R` avoiding a forbidden set `Forb ⊆ Fin L` of size
`≤ (5 / 12) * ν * L` (when `R` is a `(ν/2, 2τ)`-robust outexpander with min semidegree
`≥ (α/2) L` and `4 * τ ≤ α/2`). Returns a `List (Fin L)` with `Nodup`, starting at `x`,
ending at `y`, length `≤ Nat.ceil (12 / ν) + 3`, all internal vertices outside `Forb`. -/
theorem exists_short_avoiding_path_shiftR {L : ℕ} (hL : 0 < L)
    {α ν τ : ℝ} (hα : 0 < α) (hν : 0 < ν) (hτ : 0 < τ) (hτα : τ ≤ α / 8) (hντ : ν ≤ τ)
    (R : Finset (Fin L × Fin L))
    (hexp : IsRobustOutExpander (ν / 2) (2 * τ) R)
    (hdeg : ∀ i : Fin L, (α / 2) * (L : ℝ) ≤ (dOut R i : ℝ) ∧ (α / 2) * (L : ℝ) ≤ (dIn R i : ℝ))
    (Forb : Finset (Fin L)) (hForb : (Forb.card : ℝ) ≤ (5 / 12 : ℝ) * ν * (L : ℝ))
    (x y : Fin L) (hx : x ∉ Forb) (hy : y ∉ Forb) :
    ∃ p : List (Fin L),
      p.Nodup ∧
      p.head? = some x ∧
      p.getLast? = some y ∧
      p.length ≤ Nat.ceil (12 / ν) + 3 ∧
      (∀ z ∈ p, z ∉ Forb) ∧
      ∀ (idx : ℕ) (hidx : idx + 1 < p.length),
        (p[idx]'(by omega), p[idx + 1]'hidx) ∈ shiftR hL R := by
  classical
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hcardFin : (Fintype.card (Fin L) : ℝ) = (L : ℝ) := by simp
  set RS := shiftR hL R
  have hexpS : IsRobustOutExpander (ν / 2) (2 * τ) RS := isRobustOutExpander_shiftR hL R hexp
  -- Define `reachG t` = vertices reachable from `x` in `≤ t` steps inside `Finset.univ \ Forb`.
  let Good : Finset (Fin L) := Finset.univ \ Forb
  let reachG : ℕ → Finset (Fin L) := Nat.rec {x}
    (fun _ prev => prev ∪ Good.filter (fun v => ∃ u ∈ prev, (u, v) ∈ RS))
  have hreachG_sub : ∀ t, reachG t ⊆ Good := by
    intro t
    induction t with
    | zero =>
      intro z hz
      rw [Finset.mem_singleton.mp hz]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    | succ t ih =>
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact ih h1
      · exact (Finset.mem_filter.mp h2).1
  have hreachG_path : ∀ t z, z ∈ reachG t →
      ∃ p : List (Fin L), p.Nodup ∧ p.head? = some x ∧ p.getLast? = some z ∧
        p.length ≤ t + 1 ∧ (∀ w ∈ p, w ∉ Forb) ∧
        ∀ (idx : ℕ) (hidx : idx + 1 < p.length),
          (p[idx]'(by omega), p[idx + 1]'hidx) ∈ RS := by
    intro t
    induction t with
    | zero =>
      intro z hz
      have hzx : z = x := Finset.mem_singleton.mp hz
      rw [hzx]
      refine ⟨[x], by simp, rfl, rfl, le_rfl, ?_, ?_⟩
      · intro w hw; rw [List.mem_singleton.mp hw]; exact hx
      · intro idx hidx; simp at hidx
    | succ t ih =>
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · rcases ih z h1 with ⟨p, hnd, hh, hl, hlen, hnf, hstep⟩
        exact ⟨p, hnd, hh, hl, by omega, hnf, hstep⟩
      · rcases Finset.mem_filter.mp h2 with ⟨hzG, u, hu, huz⟩
        have hzF : z ∉ Forb := (Finset.mem_sdiff.mp hzG).2
        rcases ih u hu with ⟨p, hnd, hh, hl, hlen, hnf, hstep⟩
        have hp_ne : p ≠ [] := by intro h; rw [h] at hh; simp at hh
        by_cases hzp : z ∈ p
        · have hidx_ex : ∃ k : ℕ, ∃ hk : k < p.length, p[k]'hk = z := List.mem_iff_getElem.mp hzp
          rcases hidx_ex with ⟨k, hk, hpk⟩
          let q := p.take (k + 1)
          have hq_len : q.length = k + 1 := by simp [q, Nat.min_eq_left (by omega : k + 1 ≤ p.length)]
          have hq_nd : q.Nodup := hnd.sublist (List.take_sublist _ _)
          have hq_head : q.head? = some x := by
            rw [← hh]
            cases p with
            | nil => simp at hp_ne
            | cons a as => simp [q]
          have hq_last : q.getLast? = some z := by
            rw [List.getLast?_eq_getElem?]
            rw [hq_len, show k + 1 - 1 = k by omega, List.getElem?_eq_getElem (by omega)]
            simp [q, hpk]
          refine ⟨q, hq_nd, hq_head, hq_last, by omega, ?_, ?_⟩
          · intro w hw; exact hnf w (List.mem_of_mem_take hw)
          · intro idx hidx
            have hidx' : idx + 1 < p.length := by omega
            have h1 : q[idx]'(by omega) = p[idx]'(by omega) := List.getElem_take p
            have h2 : q[idx + 1]'hidx = p[idx + 1]'hidx' := List.getElem_take p
            rw [h1, h2]
            exact hstep idx hidx'
        · let q := p ++ [z]
          have hq_nd : q.Nodup := by
            rw [List.nodup_append]
            refine ⟨hnd, List.nodup_singleton z, ?_⟩
            intro a ha hb
            rw [List.mem_singleton.mp hb] at ha
            exact hzp ha
          have hq_head : q.head? = some x := by
            rw [List.head?_append_of_ne_nil _ hp_ne]; exact hh
          have hq_last : q.getLast? = some z := by simp [q]
          refine ⟨q, hq_nd, hq_head, hq_last, by simp [q]; omega, ?_, ?_⟩
          · intro w hw
            rcases List.mem_append.mp hw with hwp | hwz
            · exact hnf w hwp
            · rw [List.mem_singleton.mp hwz]; exact hzF
          · intro idx hidx
            have hqlen : q.length = p.length + 1 := by simp [q]
            by_cases hlt : idx + 1 < p.length
            · have h1 : q[idx]'(by omega) = p[idx]'(by omega) :=
                List.getElem_append_left (by omega)
              have h2 : q[idx + 1]'hidx = p[idx + 1]'hlt :=
                List.getElem_append_left hlt
              rw [h1, h2]; exact hstep idx hlt
            · have heq : idx + 1 = p.length := by omega
              have h1 : q[idx]'(by omega) = p[p.length - 1]'(by omega) := by
                rw [List.getElem_append_left (by omega)]
                congr 1; omega
              have h2 : q[idx + 1]'hidx = z := by
                simp [q, heq]
              have hlast_eq : p[p.length - 1]'(by omega) = u := by
                have hgl := hl
                rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hgl
                exact Option.some.inj hgl
              rw [h1, h2, hlast_eq]; exact huz
  -- Now prove `y ∈ reachG (Nat.ceil (12 / ν) + 2)`!
  have hcard1 : (2 * τ) * (L : ℝ) ≤ ((reachG 1).card : ℝ) := by
    have hsub : Finset.univ.filter (fun v => (x, v) ∈ RS) \ Forb ⊆ reachG 1 := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hv1, hvF⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvF⟩,
        x, Finset.mem_singleton_self x, hv1⟩
    have hcard_out : (Finset.univ.filter (fun v => (x, v) ∈ RS)).card = dOut RS x := by
      unfold dOut
      refine Finset.card_bij (fun v _ => (x, v)) ?_ ?_ ?_
      · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_filter.mpr ⟨hv, rfl⟩
      · intro v1 _ v2 _ h; exact congrArg Prod.snd h
      · rintro ⟨a, b⟩ hp; simp only [Finset.mem_filter] at hp
        rcases hp with ⟨hpRS, rfl⟩; exact ⟨b, by simp [hpRS], rfl⟩
    have hsdiff : (dOut RS x : ℝ) - (Forb.card : ℝ) ≤ ((reachG 1).card : ℝ) := by
      have h1 : (Finset.univ.filter (fun v => (x, v) ∈ RS)).card ≤
          (Finset.univ.filter (fun v => (x, v) ∈ RS) \ Forb).card + Forb.card := by
        calc (Finset.univ.filter (fun v => (x, v) ∈ RS)).card
            ≤ ((Finset.univ.filter (fun v => (x, v) ∈ RS) \ Forb) ∪ Forb).card :=
              Finset.card_le_card (fun v hv => by
                by_cases h : v ∈ Forb
                · exact Finset.mem_union_right _ h
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, h⟩))
          _ ≤ _ := Finset.card_union_le _ _
      have h2 := Finset.card_le_card hsub
      have h1r : ((Finset.univ.filter (fun v => (x, v) ∈ RS)).card : ℝ) ≤
          ((reachG 1).card : ℝ) + (Forb.card : ℝ) := by exact_mod_cast le_trans h1 (by omega)
      rw [hcard_out] at h1r; linarith
    have hdout : (α / 2) * (L : ℝ) ≤ (dOut RS x : ℝ) := by
      rw [dOut_shiftR]; exact (hdeg x).1
    have hνL : (0 : ℝ) < ν * (L : ℝ) := mul_pos hν hLpos
    nlinarith
  have hbig_hits_y : ∀ t, (1 - 2 * τ) * (L : ℝ) < ((reachG t).card : ℝ) → y ∈ reachG (t + 1) := by
    intro t hbig
    apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩, ?_⟩
    by_contra hnone
    push_neg at hnone
    have hdisj : Disjoint (inNbrs RS y) (reachG t) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [inNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
      exact hnone u hu2 hu1
    have hsum : (inNbrs RS y).card + (reachG t).card ≤ L := by
      calc (inNbrs RS y).card + (reachG t).card
          = (inNbrs RS y ∪ reachG t).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
        _ = L := by simp
    have hsumR : ((inNbrs RS y).card : ℝ) + ((reachG t).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hsum
    have hcard_in : (inNbrs RS y).card = dIn RS y := by
      unfold inNbrs dIn
      refine Finset.card_bij (fun u _ => (u, y)) ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Finset.mem_filter.mpr ⟨hu, rfl⟩
      · intro u1 _ u2 _ h; exact congrArg Prod.fst h
      · rintro ⟨a, b⟩ hp; simp only [Finset.mem_filter] at hp
        rcases hp with ⟨hpRS, rfl⟩; exact ⟨a, by simp [hpRS], rfl⟩
    rw [hcard_in, dIn_shiftR] at hsumR
    have hdy := (hdeg (cycSucc hL y)).2
    have hτL : (0 : ℝ) < τ * (L : ℝ) := mul_pos hτ hLpos
    nlinarith
  have hgrow : ∀ t, (2 * τ) * (L : ℝ) ≤ ((reachG t).card : ℝ) →
      ((reachG t).card : ℝ) ≤ (1 - 2 * τ) * (L : ℝ) →
      ((reachG t).card : ℝ) + (ν / 12) * (L : ℝ) ≤ ((reachG (t + 1)).card : ℝ) := by
    intro t hlo hhi
    have hRN := hexpS.2.2 (reachG t) (by rwa [hcardFin]) (by rwa [hcardFin])
    rw [hcardFin] at hRN
    have hsub : robustOutNbrs (ν / 2) RS (reachG t) \ Forb ⊆ reachG (t + 1) := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvRN, hvF⟩
      unfold robustOutNbrs at hvRN
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvRN
      rw [hcardFin] at hvRN
      have hpos : (0 : ℝ) < ((inNbrs RS v ∩ reachG t).card : ℝ) :=
        lt_of_lt_of_le (by positivity) hvRN
      rcases Finset.card_pos.mp (by exact_mod_cast hpos) with ⟨u, hu⟩
      rcases Finset.mem_inter.mp hu with ⟨hu1, hu2⟩
      simp only [inNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvF⟩, u, hu2, hu1⟩
    have h1 : (robustOutNbrs (ν / 2) RS (reachG t)).card ≤
        (robustOutNbrs (ν / 2) RS (reachG t) \ Forb).card + Forb.card := by
      calc (robustOutNbrs (ν / 2) RS (reachG t)).card
          ≤ ((robustOutNbrs (ν / 2) RS (reachG t) \ Forb) ∪ Forb).card :=
            Finset.card_le_card (fun v hv => by
              by_cases h : v ∈ Forb
              · exact Finset.mem_union_right _ h
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, h⟩))
        _ ≤ _ := Finset.card_union_le _ _
    have h2 := Finset.card_le_card hsub
    have hle : ((robustOutNbrs (ν / 2) RS (reachG t)).card : ℝ) ≤
        ((reachG (t + 1)).card : ℝ) + (Forb.card : ℝ) := by exact_mod_cast le_trans h1 (by omega)
    linarith
  have hmono : ∀ t, reachG t ⊆ reachG (t + 1) := fun t => Finset.subset_union_left
  have hind : ∀ k : ℕ,
      (1 - 2 * τ) * (L : ℝ) < ((reachG (k + 1)).card : ℝ) ∨
      2 * τ * (L : ℝ) + (k : ℝ) * (ν / 12) * (L : ℝ) ≤ ((reachG (k + 1)).card : ℝ) := by
    intro k
    induction k with
    | zero => right; simpa using hcard1
    | succ k ih =>
      rcases ih with hbig | hlb
      · left
        have hle : ((reachG (k + 1)).card : ℝ) ≤ ((reachG (k + 2)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (hmono (k + 1))
        linarith
      · by_cases hbig : (1 - 2 * τ) * (L : ℝ) < ((reachG (k + 1)).card : ℝ)
        · left
          have hle : ((reachG (k + 1)).card : ℝ) ≤ ((reachG (k + 2)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (hmono (k + 1))
          linarith
        · push_neg at hbig
          have hlo : (2 * τ) * (L : ℝ) ≤ ((reachG (k + 1)).card : ℝ) := by
            have hkν : (0 : ℝ) ≤ (k : ℝ) * (ν / 12) * (L : ℝ) := by positivity
            linarith
          have hg := hgrow (k + 1) hlo hbig
          right; push_cast; linarith
  have hy_in : y ∈ reachG (Nat.ceil (12 / ν) + 2) := by
    have hprev := hind (Nat.ceil (12 / ν))
    have hbig : (1 - 2 * τ) * (L : ℝ) < ((reachG (Nat.ceil (12 / ν) + 1)).card : ℝ) := by
      rcases hprev with h1 | hlb
      · exact h1
      · have hceil : (12 / ν) ≤ (Nat.ceil (12 / ν) : ℝ) := Nat.le_ceil (12 / ν)
        have hmul : (1 : ℝ) ≤ (Nat.ceil (12 / ν) : ℝ) * (ν / 12) := by
          have := mul_le_mul_of_nonneg_right hceil (by positivity : (0 : ℝ) ≤ ν / 12)
          have hcancel : (12 / ν) * (ν / 12) = 1 := by field_simp
          rwa [hcancel] at this
        have hLle : (L : ℝ) ≤ (Nat.ceil (12 / ν) : ℝ) * (ν / 12) * (L : ℝ) := by
          simpa using mul_le_mul_of_nonneg_right hmul hLpos.le
        have hτL : (0 : ℝ) < τ * (L : ℝ) := mul_pos hτ hLpos
        linarith
    exact hbig_hits_y (Nat.ceil (12 / ν) + 1) hbig
  exact hreachG_path (Nat.ceil (12 / ν) + 2) y hy_in

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.V0Skeleton
