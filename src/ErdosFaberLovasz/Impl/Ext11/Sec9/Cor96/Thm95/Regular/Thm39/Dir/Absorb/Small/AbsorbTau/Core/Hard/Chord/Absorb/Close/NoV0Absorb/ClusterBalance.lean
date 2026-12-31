import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbTauCoreStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux

section ClusterBalance

variable {V : Type} [Fintype V] [DecidableEq V]

lemma cycPred_cycSucc {L : ℕ} (hL : 0 < L) (c : Fin L) : cycPred hL (cycSucc hL c) = c := by
  apply Fin.ext
  change ((c.1 + 1) % L + L - 1) % L = c.1
  have hc := c.2
  have h1 : (c.1 + 1) % L + L - 1 = ((c.1 + 1) % L + (L - 1)) := by omega
  rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : c.1 + 1 + (L - 1) = c.1 + L := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

lemma cycSucc_cycPred {L : ℕ} (hL : 0 < L) (c : Fin L) : cycSucc hL (cycPred hL c) = c := by
  apply Fin.ext
  change ((c.1 + L - 1) % L + 1) % L = c.1
  have hc := c.2
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : c.1 + L - 1 + 1 = c.1 + L := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

lemma cycPred_eq_iff {L : ℕ} (hL : 0 < L) (a b : Fin L) :
    cycPred hL a = b ↔ a = cycSucc hL b := by
  constructor
  · intro h; rw [← h, cycSucc_cycPred]
  · intro h; rw [h, cycPred_cycSucc]

lemma cycSucc_injective {L : ℕ} (hL : 0 < L) : Function.Injective (cycSucc hL) := by
  intro a b h
  have := congrArg (cycPred hL) h
  simpa [cycPred_cycSucc] using this

/-- Telescoping identity for the `i`-th chord sequence of a universal walk `U`:
its net cluster imbalance at `(c, cycSucc c)` is `+1` at `c = cycPred i` and `-1` at `c = i`. -/
lemma chordSeq_telescope {L ℓ0 : ℕ} (hL : 0 < L) {R : Finset (Fin L × Fin L)} {ν' : ℝ}
    (U : IsUniversalWalk hL R ν' ℓ0) (i c : Fin L) :
    (chordSeqOut hL U.len U.seq i c : ℤ) -
      (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ) =
    (if cycPred hL i = c then (1 : ℤ) else 0) - (if i = c then (1 : ℤ) else 0) := by
  classical
  let f : ℕ → ℤ := fun k =>
    if hk : k < U.len i + 1 then
      if U.seq i ⟨k, hk⟩ = cycSucc hL c then 1 else 0
    else 0
  have hout : (chordSeqOut hL U.len U.seq i c : ℤ) = ∑ k ∈ Finset.range (U.len i), f k := by
    unfold chordSeqOut
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    rw [← Fin.sum_univ_eq_sum_range (fun k => f k)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hj : j.1 < U.len i + 1 := Nat.lt_succ_of_lt j.2
    simp only [f, hj, dite_true, cycPred_eq_iff hL, Nat.cast_one, Nat.cast_zero]
  have hin : (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ) =
      ∑ k ∈ Finset.range (U.len i), f (k + 1) := by
    unfold chordSeqIn
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    rw [← Fin.sum_univ_eq_sum_range (fun k => f (k + 1))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hj : j.1 + 1 < U.len i + 1 := Nat.succ_lt_succ j.2
    simp only [f, hj, dite_true, Nat.cast_one, Nat.cast_zero]
  rw [hout, hin, ← Finset.sum_sub_distrib]
  have htel : ∑ k ∈ Finset.range (U.len i), (f k - f (k + 1)) = f 0 - f (U.len i) := by
    have := Finset.sum_range_sub' f (U.len i)
    exact this
  rw [htel]
  have h0 : f 0 = if cycPred hL i = c then (1 : ℤ) else 0 := by
    simp only [f, Nat.succ_pos, dite_true, (U.chord i).start, ← cycPred_eq_iff hL]
  have hend : f (U.len i) = if i = c then (1 : ℤ) else 0 := by
    simp only [f, Nat.lt_succ_self, dite_true, (U.chord i).finish]
    by_cases hic : i = c
    · subst hic; simp
    · have hne : cycSucc hL i ≠ cycSucc hL c := fun h => hic (cycSucc_injective hL h)
      simp [hic, hne]
  rw [h0, hend]

/-- Indicator of whether chord sequence `i` lies in the cyclic balancing interval `[b, a]`
for a single arc from cluster `a` to cluster `b`. -/
def arcInInterval {L : ℕ} (a b i : Fin L) : Prop :=
  (i.1 + L - b.1) % L < (a.1 + 1 + L - b.1) % L

instance {L : ℕ} (a b i : Fin L) : Decidable (arcInInterval a b i) := by
  unfold arcInInterval; infer_instance

lemma sum_arcInInterval_telescope {L : ℕ} (hL : 0 < L) (a b c : Fin L) :
    ∑ i : Fin L, (if arcInInterval a b i then (1 : ℤ) else 0) *
      ((if cycPred hL i = c then (1 : ℤ) else 0) - (if i = c then (1 : ℤ) else 0)) =
    (if cycPred hL b = c then (1 : ℤ) else 0) - (if a = c then (1 : ℤ) else 0) := by
  set k : ℕ := (a.1 + 1 + L - b.1) % L
  have hk_lt : k < L := Nat.mod_lt _ hL
  let φ : ℕ → Fin L := fun t => ⟨(b.1 + t) % L, Nat.mod_lt _ hL⟩
  have hsum_filt : ∑ i : Fin L, (if arcInInterval a b i then (1 : ℤ) else 0) *
        ((if cycPred hL i = c then (1 : ℤ) else 0) - (if i = c then (1 : ℤ) else 0)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin L => arcInInterval a b i),
        ((if cycPred hL i = c then (1 : ℤ) else 0) - (if i = c then (1 : ℤ) else 0)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> ring
  rw [hsum_filt]
  have hfilt_eq : Finset.univ.filter (fun i : Fin L => arcInInterval a b i) =
      (Finset.range k).image φ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range,
      arcInInterval]
    constructor
    · intro hi
      refine ⟨(i.1 + L - b.1) % L, hi, ?_⟩
      apply Fin.ext
      change (b.1 + (i.1 + L - b.1) % L) % L = i.1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : b.1 + (i.1 + L - b.1) = i.1 + L := by have := b.2; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · rintro ⟨t, ht, rfl⟩
      change ((b.1 + t) % L + L - b.1) % L < k
      have h1 : (b.1 + t) % L + L - b.1 = (b.1 + t) % L + (L - b.1) := by have := b.2; omega
      rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : b.1 + t + (L - b.1) = t + L := by have := b.2; omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (lt_trans ht hk_lt)]
      exact ht
  rw [hfilt_eq, Finset.sum_image]
  · let g : ℕ → ℤ := fun t =>
      if (⟨(b.1 + t + L - 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = c then 1 else 0
    have hstep : ∀ t ∈ Finset.range k,
        ((if cycPred hL (φ t) = c then (1 : ℤ) else 0) - (if φ t = c then (1 : ℤ) else 0)) =
        g t - g (t + 1) := by
      intro t _
      have hpred : cycPred hL (φ t) = ⟨(b.1 + t + L - 1) % L, Nat.mod_lt _ hL⟩ := by
        apply Fin.ext
        change ((b.1 + t) % L + L - 1) % L = (b.1 + t + L - 1) % L
        have h1 : (b.1 + t) % L + L - 1 = (b.1 + t) % L + (L - 1) := by omega
        rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : b.1 + t + (L - 1) = b.1 + t + L - 1 := by omega
        rw [h2]
      have hcur : φ t = ⟨(b.1 + (t + 1) + L - 1) % L, Nat.mod_lt _ hL⟩ := by
        apply Fin.ext
        change (b.1 + t) % L = (b.1 + (t + 1) + L - 1) % L
        have h1 : b.1 + (t + 1) + L - 1 = (b.1 + t) + L := by omega
        rw [h1, Nat.add_mod_right]
      rw [hpred, hcur]
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub' g k]
    have hg0 : g 0 = if cycPred hL b = c then (1 : ℤ) else 0 := by
      simp only [g, cycPred, add_zero]
    have hgk : g k = if a = c then (1 : ℤ) else 0 := by
      have ha : (⟨(b.1 + k + L - 1) % L, Nat.mod_lt _ hL⟩ : Fin L) = a := by
        apply Fin.ext
        change (b.1 + (a.1 + 1 + L - b.1) % L + L - 1) % L = a.1
        have h1 : b.1 + (a.1 + 1 + L - b.1) % L + L - 1 =
            (a.1 + 1 + L - b.1) % L + (b.1 + L - 1) := by omega
        rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : a.1 + 1 + L - b.1 + (b.1 + L - 1) = a.1 + 2 * L := by have := b.2; omega
        rw [h2, show a.1 + 2 * L = a.1 + L * 2 by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt a.2]
      simp only [g, ha]
    rw [hg0, hgk]
  · intro t1 ht1 t2 ht2 heq
    have hlt1 : t1 < L := lt_trans (Finset.mem_range.mp ht1) hk_lt
    have hlt2 : t2 < L := lt_trans (Finset.mem_range.mp ht2) hk_lt
    have hmod : (b.1 + t1) % L = (b.1 + t2) % L := Fin.mk.inj heq
    have h1 : ((b.1 + t1) % L + (L - b.1)) % L = t1 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : b.1 + t1 + (L - b.1) = t1 + L := by have := b.2; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
    have h2 : ((b.1 + t2) % L + (L - b.1)) % L = t2 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : b.1 + t2 + (L - b.1) = t2 + L := by have := b.2; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [← h1, ← h2, hmod]

lemma sum_all_chordSeq_zero {L ℓ0 : ℕ} (hL : 0 < L) {R : Finset (Fin L × Fin L)} {ν' : ℝ}
    (U : IsUniversalWalk hL R ν' ℓ0) (c : Fin L) :
    ∑ i : Fin L, ((chordSeqOut hL U.len U.seq i c : ℤ) -
      (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ)) = 0 := by
  have h1 : ∀ i : Fin L, (chordSeqOut hL U.len U.seq i c : ℤ) -
        (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ) =
      (if cycPred hL i = c then (1 : ℤ) else 0) - (if i = c then (1 : ℤ) else 0) :=
    fun i => chordSeq_telescope hL U i c
  simp_rw [h1, Finset.sum_sub_distrib, cycPred_eq_iff hL]
  simp

/-- **Kühn–Osthus Lemma 9.5 Claims 1–4**: Given a partition `H : Fin s → Finset (V × V)` of a
`V0`-isolated `k_left`-regular digraph `H_left` with `|H j| ≤ K_H ≤ b0`, produces exact integer
chord-sequence demands `targetDemand : Fin s → Fin L → ℕ` summing to `s * b0` for every `i`,
within `K_H + 1` of `b0`, and cancelling the exact cluster imbalance of every `H j`. -/
theorem exists_balanced_chord_demands {L m s b0 k_left K_H ℓ0 : ℕ} (hL : 0 < L) (hs : 0 < s)
    {V0 : Finset V} {Vc : Fin L → Finset V} {R : Finset (Fin L × Fin L)} {ν' : ℝ}
    (U : IsUniversalWalk hL R ν' ℓ0)
    (hVc_card : ∀ i : Fin L, (Vc i).card = m)
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hV_cov : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i)
    {H_left : Finset (V × V)}
    (hH_reg : ∀ v ∉ V0, dOut H_left v = k_left ∧ dIn H_left v = k_left)
    {H : Fin s → Finset (V × V)}
    (hH_disj : ∀ j1 j2 : Fin s, j1 ≠ j2 → Disjoint (H j1) (H j2))
    (hH_union : Finset.univ.biUnion H = H_left)
    (hH_noV0 : ∀ j : Fin s, ∀ a ∈ H j, a.1 ∉ V0 ∧ a.2 ∉ V0)
    (hH_card : ∀ j : Fin s, (H j).card ≤ K_H)
    (hKH_le_b0 : K_H ≤ b0) :
    ∃ targetDemand : Fin s → Fin L → ℕ,
      (∀ i : Fin L, ∑ j : Fin s, targetDemand j i = s * b0) ∧
      (∀ (j : Fin s) (i : Fin L), ((targetDemand j i : ℤ) - (b0 : ℤ)).natAbs ≤ K_H + 1) ∧
      (∀ (j : Fin s) (c : Fin L),
        (clusterOut Vc (H j) c : ℤ) +
          ∑ i : Fin L, (targetDemand j i : ℤ) * (chordSeqOut hL U.len U.seq i c : ℤ) =
        (clusterIn Vc (H j) (cycSucc hL c) : ℤ) +
          ∑ i : Fin L, (targetDemand j i : ℤ) * (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ)) := by
  classical
  -- Map each vertex `v ∉ V0` to its unique cluster.
  let cl : V → Fin L := fun v =>
    if hv : ∃ c : Fin L, v ∈ Vc c then Classical.choose hv else ⟨0, hL⟩
  have hcl_mem : ∀ v : V, v ∉ V0 → v ∈ Vc (cl v) := fun v hv => by
    have hex : ∃ c : Fin L, v ∈ Vc c := (hV_cov v).resolve_left hv
    simpa only [cl, hex, dite_true] using Classical.choose_spec hex
  have hcl_iff : ∀ (v : V) (c : Fin L), v ∉ V0 → (v ∈ Vc c ↔ cl v = c) := fun v c hv => by
    constructor
    · intro hvc
      by_contra hne
      exact Finset.disjoint_left.mp (hVc_disj (cl v) c hne) (hcl_mem v hv) hvc
    · intro h; rw [← h]; exact hcl_mem v hv
  let w : Fin s → Fin L → ℕ := fun j i =>
    ((H j).filter (fun e => arcInInterval (cl e.1) (cl e.2) i)).card
  have hw_le : ∀ j i, w j i ≤ K_H := fun j i =>
    le_trans (Finset.card_filter_le _ _) (hH_card j)
  -- Per-layer cancellation of `H j` by `w j`.
  have hw_bal : ∀ (j : Fin s) (c : Fin L),
      (clusterOut Vc (H j) c : ℤ) - (clusterIn Vc (H j) (cycSucc hL c) : ℤ) +
        ∑ i : Fin L, (w j i : ℤ) *
          ((chordSeqOut hL U.len U.seq i c : ℤ) -
           (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ)) = 0 := by
    intro j c
    have hsum_swap :
        ∑ i : Fin L, (w j i : ℤ) *
          ((chordSeqOut hL U.len U.seq i c : ℤ) -
           (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ)) =
        ∑ e ∈ H j, ((if cycPred hL (cl e.2) = c then (1 : ℤ) else 0) -
          (if cl e.1 = c then (1 : ℤ) else 0)) := by
      have hw_cast : ∀ i : Fin L, (w j i : ℤ) =
          ∑ e ∈ H j, (if arcInInterval (cl e.1) (cl e.2) i then (1 : ℤ) else 0) := fun i => by
        dsimp only [w]
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        split_ifs <;> simp
      simp_rw [hw_cast, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      simp_rw [chordSeq_telescope hL U _ c]
      exact sum_arcInInterval_telescope hL (cl e.1) (cl e.2) c
    have hout_eq : (clusterOut Vc (H j) c : ℤ) =
        ∑ e ∈ H j, (if cl e.1 = c then (1 : ℤ) else 0) := by
      unfold clusterOut
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun e he => ?_)
      simp only [hcl_iff e.1 c (hH_noV0 j e he).1, Nat.cast_one]
    have hin_eq : (clusterIn Vc (H j) (cycSucc hL c) : ℤ) =
        ∑ e ∈ H j, (if cycPred hL (cl e.2) = c then (1 : ℤ) else 0) := by
      unfold clusterIn
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun e he => ?_)
      simp only [hcl_iff e.2 (cycSucc hL c) (hH_noV0 j e he).2, ← cycPred_eq_iff hL, Nat.cast_one]
    rw [hsum_swap, hout_eq, hin_eq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun e _ => by ring)
  -- Global sum `W i = ∑ j, w j i` is constant across `i : Fin L` (Kühn–Osthus Claim 2).
  let W : Fin L → ℕ := fun i => ∑ j : Fin s, w j i
  have hH_left_bal : ∀ c : Fin L, clusterOut Vc H_left c = clusterIn Vc H_left (cycSucc hL c) := by
    intro c
    have hout : clusterOut Vc H_left c = m * k_left := by
      unfold clusterOut
      have heq : (H_left.filter (fun a => a.1 ∈ Vc c)).card = ∑ v ∈ Vc c, dOut H_left v := by
        unfold dOut
        rw [← Finset.card_biUnion]
        · congr 1; ext a
          simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun h => ⟨a.1, h.2, h.1, rfl⟩, fun ⟨u, hu, ha, h⟩ => ⟨ha, h ▸ hu⟩⟩
        · intro u _ v _ huv
          rw [Finset.disjoint_left]; intro a ha1 ha2
          exact huv ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
      rw [heq]
      calc ∑ v ∈ Vc c, dOut H_left v = ∑ _v ∈ Vc c, k_left :=
            Finset.sum_congr rfl (fun v hv =>
              (hH_reg v (fun hv0 => Finset.disjoint_left.mp (hV0_disj c) hv0 hv)).1)
        _ = (Vc c).card * k_left := by simp
        _ = m * k_left := by rw [hVc_card c]
    have hin : clusterIn Vc H_left (cycSucc hL c) = m * k_left := by
      unfold clusterIn
      have heq : (H_left.filter (fun a => a.2 ∈ Vc (cycSucc hL c))).card =
          ∑ v ∈ Vc (cycSucc hL c), dIn H_left v := by
        unfold dIn
        rw [← Finset.card_biUnion]
        · congr 1; ext a
          simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun h => ⟨a.2, h.2, h.1, rfl⟩, fun ⟨u, hu, ha, h⟩ => ⟨ha, h ▸ hu⟩⟩
        · intro u _ v _ huv
          rw [Finset.disjoint_left]; intro a ha1 ha2
          exact huv ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
      rw [heq]
      calc ∑ v ∈ Vc (cycSucc hL c), dIn H_left v = ∑ _v ∈ Vc (cycSucc hL c), k_left :=
            Finset.sum_congr rfl (fun v hv =>
              (hH_reg v (fun hv0 => Finset.disjoint_left.mp (hV0_disj (cycSucc hL c)) hv0 hv)).2)
        _ = (Vc (cycSucc hL c)).card * k_left := by simp
        _ = m * k_left := by rw [hVc_card (cycSucc hL c)]
    rw [hout, hin]
  have hW_step : ∀ c : Fin L, W (cycSucc hL c) = W c := by
    intro c
    have hsum0 : ∑ j : Fin s, ((clusterOut Vc (H j) c : ℤ) -
        (clusterIn Vc (H j) (cycSucc hL c) : ℤ) +
        ∑ i : Fin L, (w j i : ℤ) *
          ((chordSeqOut hL U.len U.seq i c : ℤ) -
           (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ))) = 0 :=
      Finset.sum_eq_zero (fun j _ => hw_bal j c)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum0
    have hsumOut : ∑ j : Fin s, clusterOut Vc (H j) c = clusterOut Vc H_left c := by
      unfold clusterOut
      rw [← hH_union, Finset.filter_biUnion, Finset.card_biUnion]
      intro j1 _ j2 _ hne
      exact (hH_disj j1 j2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsumIn : ∑ j : Fin s, clusterIn Vc (H j) (cycSucc hL c) =
        clusterIn Vc H_left (cycSucc hL c) := by
      unfold clusterIn
      rw [← hH_union, Finset.filter_biUnion, Finset.card_biUnion]
      intro j1 _ j2 _ hne
      exact (hH_disj j1 j2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hdiff0 : (∑ j : Fin s, (clusterOut Vc (H j) c : ℤ)) -
        (∑ j : Fin s, (clusterIn Vc (H j) (cycSucc hL c) : ℤ)) = 0 := by
      rw [← Nat.cast_sum, ← Nat.cast_sum, hsumOut, hsumIn, hH_left_bal c, sub_self]
    rw [hdiff0, zero_add] at hsum0
    rw [Finset.sum_comm] at hsum0
    have hW_eq : ∑ i : Fin L, ∑ j : Fin s, (w j i : ℤ) *
        ((chordSeqOut hL U.len U.seq i c : ℤ) -
         (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ)) =
        (W (cycSucc hL c) : ℤ) - (W c : ℤ) := by
      calc ∑ i : Fin L, ∑ j : Fin s, (w j i : ℤ) *
            ((chordSeqOut hL U.len U.seq i c : ℤ) -
             (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ))
          = ∑ i : Fin L, (W i : ℤ) *
            ((if cycPred hL i = c then (1 : ℤ) else 0) - (if i = c then (1 : ℤ) else 0)) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [← Finset.sum_mul, ← Nat.cast_sum, chordSeq_telescope hL U i c]
        _ = (∑ i : Fin L, (W i : ℤ) * (if i = cycSucc hL c then (1 : ℤ) else 0)) -
            (∑ i : Fin L, (W i : ℤ) * (if i = c then (1 : ℤ) else 0)) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, cycPred_eq_iff hL]
        _ = (W (cycSucc hL c) : ℤ) - (W c : ℤ) := by simp
    rw [hW_eq] at hsum0
    exact_mod_cast (sub_eq_zero.mp hsum0)
  have hW_const : ∀ i : Fin L, W i = W ⟨0, hL⟩ := by
    have hstep_nat : ∀ k : ℕ, W ⟨k % L, Nat.mod_lt _ hL⟩ = W ⟨0, hL⟩ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have heq : (⟨(k + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
            cycSucc hL ⟨k % L, Nat.mod_lt _ hL⟩ := by
          apply Fin.ext
          change (k + 1) % L = (k % L + 1) % L
          simp [Nat.add_mod]
        rw [heq, hW_step, ih]
    intro i
    have := hstep_nat i.1
    simpa [Nat.mod_eq_of_lt i.2] using this
  -- Build shifted demands `targetDemand j i = w j i + s' j`.
  set W0 : ℕ := W ⟨0, hL⟩
  have hW0_le : W0 ≤ s * K_H := by
    calc W0 = ∑ j : Fin s, w j ⟨0, hL⟩ := rfl
      _ ≤ ∑ _j : Fin s, K_H := Finset.sum_le_sum (fun j _ => hw_le j ⟨0, hL⟩)
      _ = s * K_H := by simp
  have hW0_le_sb0 : W0 ≤ s * b0 := le_trans hW0_le (Nat.mul_le_mul_left s hKH_le_b0)
  set q : ℕ := (s * b0 - W0) / s
  set rem : ℕ := (s * b0 - W0) % s
  let s' : Fin s → ℕ := fun j => q + (if j.1 < rem then 1 else 0)
  let targetDemand : Fin s → Fin L → ℕ := fun j i => w j i + s' j
  refine ⟨targetDemand, ?_, ?_, ?_⟩
  · intro i
    dsimp only [targetDemand]
    rw [Finset.sum_add_distrib]
    have hsum_w : ∑ j : Fin s, w j i = W0 := hW_const i
    have hsum_s' : ∑ j : Fin s, s' j = s * b0 - W0 := by
      dsimp only [s']
      rw [Finset.sum_add_distrib]
      have h1 : ∑ _j : Fin s, q = s * q := by simp
      have h2 : ∑ j : Fin s, (if j.1 < rem then 1 else 0) = rem := by
        rw [← Finset.sum_filter]
        have hcard : (Finset.univ.filter (fun j : Fin s => j.1 < rem)).card = rem := by
          have hrem_lt : rem < s := Nat.mod_lt _ hs
          have heq : Finset.univ.filter (fun j : Fin s => j.1 < rem) =
              (Finset.range rem).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) hrem_lt⟩) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            exact ⟨fun h => ⟨j.1, h, Fin.ext rfl⟩, fun ⟨x, hx, hxj⟩ => by rw [← hxj]; exact hx⟩
          rw [heq, Finset.card_image_of_injective]
          · simp
          · intro x y h; exact Subtype.ext (Fin.mk.inj h)
        simp [hcard]
      rw [h1, h2]
      exact Nat.div_add_mod (s * b0 - W0) s
    rw [hsum_w, hsum_s']
    omega
  · intro j i
    dsimp only [targetDemand, s']
    have hq_lo : b0 - K_H ≤ q := by
      have h1 : s * (b0 - K_H) ≤ s * b0 - W0 := by
        have h2 : s * (b0 - K_H) = s * b0 - s * K_H := Nat.mul_sub_left_distrib s b0 K_H
        omega
      exact (Nat.le_div_iff_mul_le hs).mpr (by rw [mul_comm]; exact h1)
    have hq_hi : q ≤ b0 := by
      have h1 : s * b0 - W0 ≤ b0 * s := by rw [mul_comm]; exact Nat.sub_le _ _
      exact (Nat.div_le_iff_le_mul_add_pred hs).mpr (by omega)
    have hwj := hw_le j i
    split_ifs <;> omega
  · intro j c
    have hbal := hw_bal j c
    have hzero := sum_all_chordSeq_zero hL U c
    have hlin : ∑ i : Fin L, (targetDemand j i : ℤ) *
        ((chordSeqOut hL U.len U.seq i c : ℤ) -
         (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ)) =
        ∑ i : Fin L, (w j i : ℤ) *
          ((chordSeqOut hL U.len U.seq i c : ℤ) -
           (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ)) := by
      calc ∑ i : Fin L, (targetDemand j i : ℤ) *
            ((chordSeqOut hL U.len U.seq i c : ℤ) -
             (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ))
          = ∑ i : Fin L, ((w j i : ℤ) *
              ((chordSeqOut hL U.len U.seq i c : ℤ) -
               (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ)) +
            (s' j : ℤ) *
              ((chordSeqOut hL U.len U.seq i c : ℤ) -
               (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ))) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            dsimp only [targetDemand]; push_cast; ring
        _ = (∑ i : Fin L, (w j i : ℤ) *
              ((chordSeqOut hL U.len U.seq i c : ℤ) -
               (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ))) +
            (s' j : ℤ) * ∑ i : Fin L,
              ((chordSeqOut hL U.len U.seq i c : ℤ) -
               (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = _ := by rw [hzero, mul_zero, add_zero]
    have hsub0 : (clusterOut Vc (H j) c : ℤ) - (clusterIn Vc (H j) (cycSucc hL c) : ℤ) +
        ((∑ i : Fin L, (targetDemand j i : ℤ) * (chordSeqOut hL U.len U.seq i c : ℤ)) -
         (∑ i : Fin L, (targetDemand j i : ℤ) * (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ))) = 0 := by
      rw [← Finset.sum_sub_distrib]
      have : ∑ i : Fin L, ((targetDemand j i : ℤ) * (chordSeqOut hL U.len U.seq i c : ℤ) -
          (targetDemand j i : ℤ) * (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ)) =
          ∑ i : Fin L, (targetDemand j i : ℤ) *
            ((chordSeqOut hL U.len U.seq i c : ℤ) -
             (chordSeqIn hL U.len U.seq i (cycSucc hL c) : ℤ)) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      rw [this, hlin]
      exact hbal
    linarith

end ClusterBalance

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb
