import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordAbsorbV2Aux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

section GreedyHLeft

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Embed a prefix index `Fin (rE / 2)` into `Fin rE`. -/
def prefixFin {rE : ℕ} (j : Fin (rE / 2)) : Fin rE :=
  ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.div_le_self rE 2)⟩

lemma prefixFin_injective {rE : ℕ} : Function.Injective (@prefixFin rE) := by
  intro a b h; exact Fin.ext (Fin.mk.inj h)

omit [Fintype V] in
lemma dOut_biUnion_disj {ι : Type} (S : Finset ι) (f : ι → Finset (V × V))
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (f i) (f j)) (v : V) :
    dOut (S.biUnion f) v = ∑ i ∈ S, dOut (f i) v := by
  unfold dOut
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  intro i hi j hj hij
  exact (hdisj i hi j hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

omit [Fintype V] in
lemma dIn_biUnion_disj {ι : Type} (S : Finset ι) (f : ι → Finset (V × V))
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (f i) (f j)) (v : V) :
    dIn (S.biUnion f) v = ∑ i ∈ S, dIn (f i) v := by
  unfold dIn
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  intro i hi j hj hij
  exact (hdisj i hi j hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

omit [Fintype V] in
lemma dOut_union_le (A B : Finset (V × V)) (v : V) :
    dOut (A ∪ B) v ≤ dOut A v + dOut B v := by
  unfold dOut; rw [Finset.filter_union]; exact Finset.card_union_le _ _

omit [Fintype V] in
lemma dIn_union_le (A B : Finset (V × V)) (v : V) :
    dIn (A ∪ B) v ≤ dIn A v + dIn B v := by
  unfold dIn; rw [Finset.filter_union]; exact Finset.card_union_le _ _

lemma rE_eq_two_mul_half {L m n rE ℓ0 : ℕ} {hL : 0 < L} {d γ ν : ℝ}
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE) :
    rE = 2 * (rE / 2) ∧ rE / 2 = 2 ^ (C'.t - 1) ∧ 1 ≤ C'.t := by
  have ht1 : 1 ≤ C'.t := by
    by_contra h
    have ht0 : C'.t = 0 := by omega
    have hr := C'.hrE_pow
    rw [ht0] at hr
    have := C'.hrE_ge
    omega
  have hpow : rE = 2 * 2 ^ (C'.t - 1) := by
    have h1 : C'.t = (C'.t - 1) + 1 := by omega
    calc rE = 2 ^ C'.t := C'.hrE_pow
      _ = 2 ^ ((C'.t - 1) + 1) := by rw [← h1]
      _ = 2 * 2 ^ (C'.t - 1) := by rw [pow_succ, mul_comm]
  refine ⟨by omega, by omega, ht1⟩

lemma layerBuPrefix_disj {L m n rE ℓ0 b0 : ℕ} {hL : 0 < L} {d η ν γ : ℝ}
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    {C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE}
    (PB : PrefixCleanBuCert hL m d η ν γ n D V0 Vc R ℓ0 U rE C' C' b0)
    (j1 j2 : Fin (rE / 2)) (hne : j1 ≠ j2) :
    Disjoint (layerBuPrefix b0 C'.P (prefixFin j1))
      (layerBuPrefix b0 C'.P (prefixFin j2)) := by
  unfold prefixFin
  rw [← PB.hstep_layer_eq j1, ← PB.hstep_layer_eq j2]
  rw [Finset.disjoint_biUnion_left]
  intro i1 _
  rw [Finset.disjoint_biUnion_left]
  intro st1 _
  rw [Finset.disjoint_biUnion_right]
  intro i2 _
  rw [Finset.disjoint_biUnion_right]
  intro st2 _
  exact PB.hstep_disj i1 i2 st1 st2 j1 j2 (fun h => by
    have := congrArg (fun x : (i : Fin L) × Fin (U.len i) × Fin (rE / 2) => x.2.2) h
    exact hne this)

/-- Every vertex `w ∉ V0` is incident to `C'.E j ∪ C'.Q j` in at most `(s / 8 + 2) + (s / 5 + 2)`
prefix layers `j ∈ Fin (rE / 2)`. -/
lemma badPrefixCount_univ_le {L m n rE ℓ0 : ℕ} {hL : 0 < L} {d γ ν : ℝ}
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    {w : V} (hw : w ∉ V0) :
    badPrefixCount C'.E C'.Q Finset.univ w ≤ (rE / 2) / 8 + 2 + ((rE / 2) / 5 + 2) := by
  set s := rE / 2
  obtain ⟨hrE2, hs_pow, _⟩ := rE_eq_two_mul_half C'
  have hE_bd := C'.hE_dyadic (C'.t - 1) 0 (by omega) w hw
  have hQ_bd := C'.hQ_prefix s (Nat.div_le_self rE 2) w hw
  have hE_filt : (Finset.univ.filter (fun j : Fin rE =>
      0 * 2 ^ (C'.t - 1) ≤ j.1 ∧ j.1 < (0 + 1) * 2 ^ (C'.t - 1))) =
      Finset.univ.image (@prefixFin rE) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, prefixFin,
      zero_mul, Nat.zero_le, zero_add, one_mul, ← hs_pow]
    exact ⟨fun h => ⟨⟨j.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact a.2⟩
  have hQ_filt : (Finset.univ.filter (fun j : Fin rE => j.1 < s)) =
      Finset.univ.image (@prefixFin rE) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, prefixFin]
    exact ⟨fun h => ⟨⟨j.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact a.2⟩
  rw [hE_filt, ← hs_pow] at hE_bd
  rw [hQ_filt] at hQ_bd
  have hE_sum : ∑ j : Fin s, (dOut (C'.E (prefixFin j)) w + dIn (C'.E (prefixFin j)) w) ≤
      s / 8 + 2 := by
    rw [Finset.sum_add_distrib]
    have ho : ∑ j : Fin s, dOut (C'.E (prefixFin j)) w =
        dOut ((Finset.univ.image (@prefixFin rE)).biUnion C'.E) w := by
      rw [dOut_biUnion_disj _ _ (fun i _ j _ hij => C'.hE_disj i j hij),
        Finset.sum_image (fun a _ b _ h => prefixFin_injective h)]
    have hi : ∑ j : Fin s, dIn (C'.E (prefixFin j)) w =
        dIn ((Finset.univ.image (@prefixFin rE)).biUnion C'.E) w := by
      rw [dIn_biUnion_disj _ _ (fun i _ j _ hij => C'.hE_disj i j hij),
        Finset.sum_image (fun a _ b _ h => prefixFin_injective h)]
    rw [ho, hi]; exact hE_bd
  have hQ_sum : ∑ j : Fin s, (dOut (C'.Q (prefixFin j)) w + dIn (C'.Q (prefixFin j)) w) ≤
      s / 5 + 2 := by
    rw [Finset.sum_add_distrib]
    have ho : ∑ j : Fin s, dOut (C'.Q (prefixFin j)) w =
        dOut ((Finset.univ.image (@prefixFin rE)).biUnion C'.Q) w := by
      rw [dOut_biUnion_disj _ _ (fun i _ j _ hij => C'.hQ_disj i j hij),
        Finset.sum_image (fun a _ b _ h => prefixFin_injective h)]
    have hi : ∑ j : Fin s, dIn (C'.Q (prefixFin j)) w =
        dIn ((Finset.univ.image (@prefixFin rE)).biUnion C'.Q) w := by
      rw [dIn_biUnion_disj _ _ (fun i _ j _ hij => C'.hQ_disj i j hij),
        Finset.sum_image (fun a _ b _ h => prefixFin_injective h)]
    rw [ho, hi]; exact hQ_bd
  unfold badPrefixCount
  calc (Finset.univ.filter (fun j : Fin s =>
        0 < dOut (C'.E (prefixFin j) ∪ C'.Q (prefixFin j)) w ∨
        0 < dIn (C'.E (prefixFin j) ∪ C'.Q (prefixFin j)) w)).card
      = ∑ j ∈ Finset.univ.filter (fun j : Fin s =>
          0 < dOut (C'.E (prefixFin j) ∪ C'.Q (prefixFin j)) w ∨
          0 < dIn (C'.E (prefixFin j) ∪ C'.Q (prefixFin j)) w), 1 := by simp
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin s =>
          0 < dOut (C'.E (prefixFin j) ∪ C'.Q (prefixFin j)) w ∨
          0 < dIn (C'.E (prefixFin j) ∪ C'.Q (prefixFin j)) w),
          ((dOut (C'.E (prefixFin j)) w + dIn (C'.E (prefixFin j)) w) +
           (dOut (C'.Q (prefixFin j)) w + dIn (C'.Q (prefixFin j)) w)) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hmem := (Finset.mem_filter.mp hj).2
        have h1 := dOut_union_le (C'.E (prefixFin j)) (C'.Q (prefixFin j)) w
        have h2 := dIn_union_le (C'.E (prefixFin j)) (C'.Q (prefixFin j)) w
        omega
    _ ≤ ∑ j : Fin s, ((dOut (C'.E (prefixFin j)) w + dIn (C'.E (prefixFin j)) w) +
          (dOut (C'.Q (prefixFin j)) w + dIn (C'.Q (prefixFin j)) w)) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = (∑ j : Fin s, (dOut (C'.E (prefixFin j)) w + dIn (C'.E (prefixFin j)) w)) +
        (∑ j : Fin s, (dOut (C'.Q (prefixFin j)) w + dIn (C'.Q (prefixFin j)) w)) :=
        Finset.sum_add_distrib
    _ ≤ s / 8 + 2 + (s / 5 + 2) := add_le_add hE_sum hQ_sum

lemma badPrefixCount_univ_le_real {L m n rE ℓ0 : ℕ} {hL : 0 < L} {d γ ν : ℝ}
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    {w : V} (hw : w ∉ V0) :
    (badPrefixCount C'.E C'.Q Finset.univ w : ℝ) ≤
      (325 / 1000 : ℝ) * ((rE / 2 : ℕ) : ℝ) + 4 := by
  have hnat := badPrefixCount_univ_le C' hw
  have h1 : (((rE / 2) / 8 : ℕ) : ℝ) ≤ ((rE / 2 : ℕ) : ℝ) / 8 := by
    have : ((rE / 2) / 8) * 8 ≤ rE / 2 := Nat.div_mul_le_self _ _
    have hR : (((rE / 2) / 8 : ℕ) : ℝ) * 8 ≤ ((rE / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h2 : (((rE / 2) / 5 : ℕ) : ℝ) ≤ ((rE / 2 : ℕ) : ℝ) / 5 := by
    have : ((rE / 2) / 5) * 5 ≤ rE / 2 := Nat.div_mul_le_self _ _
    have hR : (((rE / 2) / 5 : ℕ) : ℝ) * 5 ≤ ((rE / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hnatR : (badPrefixCount C'.E C'.Q Finset.univ w : ℝ) ≤
      (((rE / 2) / 8 : ℕ) : ℝ) + 2 + ((((rE / 2) / 5 : ℕ) : ℝ) + 2) := by
    exact_mod_cast hnat
  linarith

omit [Fintype V] in
/-- Number of prefix layers `j : Fin (rE / 2)` where `w ∉ V0` is incident to a pairwise-disjoint
family `F : Fin (rE / 2) → Finset (V × V)` is at most `dOut (⋃ F) w + dIn (⋃ F) w`. -/
lemma incident_layers_card_le {s : ℕ} (F : Fin s → Finset (V × V))
    (hdisj : ∀ j1 j2 : Fin s, j1 ≠ j2 → Disjoint (F j1) (F j2)) (w : V) :
    (Finset.univ.filter (fun j : Fin s => 0 < dOut (F j) w ∨ 0 < dIn (F j) w)).card ≤
      dOut (Finset.univ.biUnion F) w + dIn (Finset.univ.biUnion F) w := by
  rw [dOut_biUnion_disj _ _ (fun i _ j _ hij => hdisj i j hij),
    dIn_biUnion_disj _ _ (fun i _ j _ hij => hdisj i j hij), ← Finset.sum_add_distrib]
  calc (Finset.univ.filter (fun j : Fin s => 0 < dOut (F j) w ∨ 0 < dIn (F j) w)).card
      = ∑ _j ∈ Finset.univ.filter (fun j : Fin s => 0 < dOut (F j) w ∨ 0 < dIn (F j) w), 1 := by simp
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin s => 0 < dOut (F j) w ∨ 0 < dIn (F j) w),
          (dOut (F j) w + dIn (F j) w) := Finset.sum_le_sum (fun j hj => by
            have := (Finset.mem_filter.mp hj).2; omega)
    _ ≤ ∑ j : Fin s, (dOut (F j) w + dIn (F j) w) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

lemma H_left_card_eq {L m k_left : ℕ} {V0 : Finset V} {Vc : Fin L → Finset V}
    (hVc_card : ∀ i, (Vc i).card = m)
    (hVc_disj : ∀ i j, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0_disj : ∀ i, Disjoint V0 (Vc i))
    (hV_cov : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i)
    {H_left : Finset (V × V)}
    (hH_V0 : ∀ v ∈ V0, dOut H_left v = 0 ∧ dIn H_left v = 0)
    (hH_reg : ∀ v ∉ V0, dOut H_left v = k_left ∧ dIn H_left v = k_left) :
    H_left.card = L * m * k_left := by
  have hsum_card : H_left.card = ∑ v : V, dOut H_left v := by
    unfold dOut
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp
    · intro u _ v _ huv
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact huv ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
  have hunion : V0 ∪ Finset.univ.biUnion Vc = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hV_cov v
  have hdisj0 : Disjoint V0 (Finset.univ.biUnion Vc) := by
    rw [Finset.disjoint_left]; intro v hv0 hvbi
    rcases Finset.mem_biUnion.mp hvbi with ⟨i, _, hvi⟩
    exact Finset.disjoint_left.mp (hV0_disj i) hv0 hvi
  rw [hsum_card, ← hunion, Finset.sum_union hdisj0,
    Finset.sum_biUnion (fun i _ j _ hij => hVc_disj i j hij)]
  have hV0_sum : ∑ v ∈ V0, dOut H_left v = 0 :=
    Finset.sum_eq_zero (fun v hv => (hH_V0 v hv).1)
  have hVc_sum : ∀ i : Fin L, ∑ v ∈ Vc i, dOut H_left v = m * k_left := fun i => by
    calc ∑ v ∈ Vc i, dOut H_left v = ∑ _v ∈ Vc i, k_left :=
          Finset.sum_congr rfl (fun v hv =>
            (hH_reg v (fun hv0 => Finset.disjoint_left.mp (hV0_disj i) hv0 hv)).1)
      _ = (Vc i).card * k_left := by simp
      _ = m * k_left := by rw [hVc_card i]
  simp [hV0_sum, hVc_sum, mul_assoc]

/-- **Greedy Prefix Placement of `H_left`**: partitions `V0`-isolated `k_left`-regular `H_left`
into `s = rE / 2` matchings `H j` on `[0, s)` that are vertex-disjoint from
`C'.E jf ∪ C'.Q jf ∪ layerBuPrefix b0 C'.P jf` and balanced in size `|H j| ≤ 20 * |H_left| / s + 1`. -/
theorem greedy_place_H_left {L m n rE ℓ0 b0 k_left : ℕ} {hL : 0 < L} {d η ν γ : ℝ}
    {D : Finset (V × V)} {V0 : Finset V} {Vc : Fin L → Finset V}
    {R : Finset (Fin L × Fin L)} {U : IsUniversalWalk hL R (ν / 2) ℓ0}
    (hDloop : IsLooplessDigraph D)
    (C' : BalancedNonCyclicCert hL m d γ n D V0 Vc R ν ℓ0 U rE)
    (PB : PrefixCleanBuCert hL m d η ν γ n D V0 Vc R ℓ0 U rE C' C' b0)
    {H_left : Finset (V × V)}
    (hHsub : H_left ⊆ D)
    (hH_V0 : ∀ v ∈ V0, dOut H_left v = 0 ∧ dIn H_left v = 0)
    (hH_reg : ∀ v ∉ V0, dOut H_left v = k_left ∧ dIn H_left v = k_left)
    (hs_ge : 100 ≤ rE / 2)
    (hk_small : 4 * k_left ≤ (rE / 2) / 10) :
    ∃ H : Fin (rE / 2) → Finset (V × V),
      (∀ j1 j2 : Fin (rE / 2), j1 ≠ j2 → Disjoint (H j1) (H j2)) ∧
      Finset.univ.biUnion H = H_left ∧
      (∀ j : Fin (rE / 2), (H j).card ≤ (20 * H_left.card) / (rE / 2) + 1) ∧
      (∀ j : Fin (rE / 2), ∀ a ∈ H j, a.1 ∉ V0 ∧ a.2 ∉ V0) ∧
      (∀ j : Fin (rE / 2), ∀ v ∉ V0,
        dOut (C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪
          layerBuPrefix b0 C'.P (prefixFin j) ∪ H j) v +
        dIn (C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪
          layerBuPrefix b0 C'.P (prefixFin j) ∪ H j) v ≤ 1) := by
  set s := rE / 2
  set K_H : ℕ := (20 * H_left.card) / s + 1
  have hrE2 := (rE_eq_two_mul_half C').1
  have hH_noV0 : ∀ a ∈ H_left, a.1 ∉ V0 ∧ a.2 ∉ V0 := fun a ha => by
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · have hpos : 0 < dOut H_left a.1 := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
      rw [(hH_V0 a.1 h1).1] at hpos; exact Nat.lt_irrefl 0 hpos
    · have hpos : 0 < dIn H_left a.2 := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
      rw [(hH_V0 a.2 h2).2] at hpos; exact Nat.lt_irrefl 0 hpos
  -- Induction on subsets `S ⊆ H_left`.
  suffices hind : ∀ S : Finset (V × V), S ⊆ H_left →
      ∃ H : Fin s → Finset (V × V),
        (∀ j1 j2 : Fin s, j1 ≠ j2 → Disjoint (H j1) (H j2)) ∧
        Finset.univ.biUnion H = S ∧
        (∀ j : Fin s, (H j).card ≤ K_H) ∧
        (∀ j : Fin s, ∀ a ∈ H j, a.1 ∉ V0 ∧ a.2 ∉ V0) ∧
        (∀ j : Fin s, ∀ v ∉ V0,
          dOut (C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪
            layerBuPrefix b0 C'.P (prefixFin j) ∪ H j) v +
          dIn (C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪
            layerBuPrefix b0 C'.P (prefixFin j) ∪ H j) v ≤ 1) from
    hind H_left Finset.Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => ∅, fun _ _ _ => Finset.disjoint_empty_left _, by ext; simp,
      fun _ => Nat.zero_le _, fun _ _ h => (Finset.not_mem_empty _ h).elim, ?_⟩
    intro j v hv
    rw [Finset.union_empty]
    exact PB.hlayer_vdisj (prefixFin j) v hv
  | @insert e S' heS' ih =>
    intro hsub
    have heH : e ∈ H_left := hsub (Finset.mem_insert_self e S')
    have hS'sub : S' ⊆ H_left := (Finset.subset_insert e S').trans hsub
    obtain ⟨H, hH_disj, hH_union, hH_card, hH_nV0, hH_vdisj⟩ := ih hS'sub
    have he_noV0 := hH_noV0 e heH
    have he_ne : e.1 ≠ e.2 := hDloop e (hHsub heH)
    -- Bound the forbidden layers for `e`.
    let badEQ (w : V) : Finset (Fin s) :=
      Finset.univ.filter (fun j : Fin s =>
        0 < dOut (C'.E (prefixFin j) ∪ C'.Q (prefixFin j)) w ∨
        0 < dIn (C'.E (prefixFin j) ∪ C'.Q (prefixFin j)) w)
    let badBu (w : V) : Finset (Fin s) :=
      Finset.univ.filter (fun j : Fin s =>
        0 < dOut (layerBuPrefix b0 C'.P (prefixFin j)) w ∨
        0 < dIn (layerBuPrefix b0 C'.P (prefixFin j)) w)
    let badH (w : V) : Finset (Fin s) :=
      Finset.univ.filter (fun j : Fin s => 0 < dOut (H j) w ∨ 0 < dIn (H j) w)
    let fullL : Finset (Fin s) := Finset.univ.filter (fun j : Fin s => K_H ≤ (H j).card)
    have hbadEQ_le : ∀ w, w ∉ V0 → (badEQ w).card ≤ s / 8 + 2 + (s / 5 + 2) := fun w hw =>
      badPrefixCount_univ_le C' hw
    have hbadBu_le : ∀ w, w ∉ V0 → (badBu w).card ≤ s / 500 := fun w hw => by
      dsimp only [badBu]
      have h1 := incident_layers_card_le (fun j : Fin s => layerBuPrefix b0 C'.P (prefixFin j))
        (fun j1 j2 hne => layerBuPrefix_disj PB j1 j2 hne) w
      have hbu_eq : Finset.univ.biUnion (fun j : Fin s => layerBuPrefix b0 C'.P (prefixFin j)) = C'.Bu :=
        PB.hstep_Bu_eq
      rw [hbu_eq] at h1
      have h2 := PB.hBu_deg_tight w hw
      omega
    have hbadH_le : ∀ w, w ∉ V0 → (badH w).card ≤ 2 * k_left := fun w hw => by
      dsimp only [badH]
      have h1 := incident_layers_card_le H hH_disj w
      rw [hH_union] at h1
      have ho : dOut S' w ≤ dOut H_left w := Finset.card_le_card (Finset.filter_subset_filter _ hS'sub)
      have hi : dIn S' w ≤ dIn H_left w := Finset.card_le_card (Finset.filter_subset_filter _ hS'sub)
      have hr := hH_reg w hw
      omega
    have hfull_le : fullL.card ≤ s / 20 := by
      have hsum_ge : fullL.card * K_H ≤ S'.card := by
        calc fullL.card * K_H = ∑ _j ∈ fullL, K_H := by simp
          _ ≤ ∑ j ∈ fullL, (H j).card := Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
          _ ≤ ∑ j : Fin s, (H j).card := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          _ = (Finset.univ.biUnion H).card :=
              (Finset.card_biUnion (fun i _ j _ hij => hH_disj i j hij)).symm
          _ = S'.card := by rw [hH_union]
      have hS'_le : S'.card ≤ H_left.card := Finset.card_le_card hS'sub
      have hmul : 20 * H_left.card < s * K_H := by
        dsimp only [K_H]
        have hdm := Nat.div_add_mod (20 * H_left.card) s
        have hlt := Nat.mod_lt (20 * H_left.card) (by omega : 0 < s)
        nlinarith
      have h1 : fullL.card * (20 * K_H) ≤ 20 * H_left.card := by nlinarith
      have h2 : fullL.card * 20 * K_H < s * K_H := by linarith
      have h3 : fullL.card * 20 < s := Nat.lt_of_mul_lt_mul_right h2
      omega
    let forb : Finset (Fin s) :=
      badEQ e.1 ∪ badEQ e.2 ∪ badBu e.1 ∪ badBu e.2 ∪ badH e.1 ∪ badH e.2 ∪ fullL
    have hforb_lt : forb.card < (Finset.univ : Finset (Fin s)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have hcard_le : forb.card ≤ (badEQ e.1).card + (badEQ e.2).card +
          (badBu e.1).card + (badBu e.2).card + (badH e.1).card + (badH e.2).card +
          fullL.card := by
        calc forb.card ≤ (badEQ e.1 ∪ badEQ e.2 ∪ badBu e.1 ∪ badBu e.2 ∪ badH e.1 ∪ badH e.2).card +
              fullL.card := Finset.card_union_le _ _
          _ ≤ (badEQ e.1 ∪ badEQ e.2 ∪ badBu e.1 ∪ badBu e.2 ∪ badH e.1).card +
              (badH e.2).card + fullL.card := by linarith [Finset.card_union_le (badEQ e.1 ∪ badEQ e.2 ∪ badBu e.1 ∪ badBu e.2 ∪ badH e.1) (badH e.2)]
          _ ≤ (badEQ e.1 ∪ badEQ e.2 ∪ badBu e.1 ∪ badBu e.2).card +
              (badH e.1).card + (badH e.2).card + fullL.card := by linarith [Finset.card_union_le (badEQ e.1 ∪ badEQ e.2 ∪ badBu e.1 ∪ badBu e.2) (badH e.1)]
          _ ≤ (badEQ e.1 ∪ badEQ e.2 ∪ badBu e.1).card + (badBu e.2).card +
              (badH e.1).card + (badH e.2).card + fullL.card := by linarith [Finset.card_union_le (badEQ e.1 ∪ badEQ e.2 ∪ badBu e.1) (badBu e.2)]
          _ ≤ (badEQ e.1 ∪ badEQ e.2).card + (badBu e.1).card + (badBu e.2).card +
              (badH e.1).card + (badH e.2).card + fullL.card := by linarith [Finset.card_union_le (badEQ e.1 ∪ badEQ e.2) (badBu e.1)]
          _ ≤ (badEQ e.1).card + (badEQ e.2).card + (badBu e.1).card + (badBu e.2).card +
              (badH e.1).card + (badH e.2).card + fullL.card := by linarith [Finset.card_union_le (badEQ e.1) (badEQ e.2)]
      have h1 := hbadEQ_le e.1 he_noV0.1
      have h2 := hbadEQ_le e.2 he_noV0.2
      have h3 := hbadBu_le e.1 he_noV0.1
      have h4 := hbadBu_le e.2 he_noV0.2
      have h5 := hbadH_le e.1 he_noV0.1
      have h6 := hbadH_le e.2 he_noV0.2
      omega
    have hrem_ne : (Finset.univ \ forb).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff (Finset.subset_univ _)]; omega)
    obtain ⟨j0, hj0⟩ := hrem_ne
    have hj0_not : j0 ∉ forb := (Finset.mem_sdiff.mp hj0).2
    have hj0_not_bad : ∀ w ∈ ({e.1, e.2} : Finset V),
        dOut (C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0) ∪
          layerBuPrefix b0 C'.P (prefixFin j0) ∪ H j0) w = 0 ∧
        dIn (C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0) ∪
          layerBuPrefix b0 C'.P (prefixFin j0) ∪ H j0) w = 0 := by
      intro w hw
      have hcases : w = e.1 ∨ w = e.2 := by simpa using hw
      have hEQ0 : dOut (C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0)) w = 0 ∧
          dIn (C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0)) w = 0 := by
        have hnot : j0 ∉ badEQ w := fun hm => hj0_not (by
          rcases hcases with rfl | rfl <;> simp [forb, hm])
        simp only [badEQ, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hnot
        exact ⟨Nat.eq_zero_of_le_zero hnot.1, Nat.eq_zero_of_le_zero hnot.2⟩
      have hBu0 : dOut (layerBuPrefix b0 C'.P (prefixFin j0)) w = 0 ∧
          dIn (layerBuPrefix b0 C'.P (prefixFin j0)) w = 0 := by
        have hnot : j0 ∉ badBu w := fun hm => hj0_not (by
          rcases hcases with rfl | rfl <;> simp [forb, hm])
        simp only [badBu, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hnot
        exact ⟨Nat.eq_zero_of_le_zero hnot.1, Nat.eq_zero_of_le_zero hnot.2⟩
      have hH0 : dOut (H j0) w = 0 ∧ dIn (H j0) w = 0 := by
        have hnot : j0 ∉ badH w := fun hm => hj0_not (by
          rcases hcases with rfl | rfl <;> simp [forb, hm])
        simp only [badH, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hnot
        exact ⟨Nat.eq_zero_of_le_zero hnot.1, Nat.eq_zero_of_le_zero hnot.2⟩
      have ho1 := dOut_union_le (C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0) ∪
        layerBuPrefix b0 C'.P (prefixFin j0)) (H j0) w
      have ho2 := dOut_union_le (C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0))
        (layerBuPrefix b0 C'.P (prefixFin j0)) w
      have hi1 := dIn_union_le (C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0) ∪
        layerBuPrefix b0 C'.P (prefixFin j0)) (H j0) w
      have hi2 := dIn_union_le (C'.E (prefixFin j0) ∪ C'.Q (prefixFin j0))
        (layerBuPrefix b0 C'.P (prefixFin j0)) w
      omega
    have hj0_lt_K : (H j0).card < K_H := by
      have hnot : j0 ∉ fullL := fun hm => hj0_not (by simp [forb, hm])
      simp only [fullL, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact hnot
    let H' : Fin s → Finset (V × V) := fun j => if j = j0 then insert e (H j0) else H j
    have he_not_H : ∀ j : Fin s, e ∉ H j := fun j hej =>
      heS' (hH_union ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hej⟩)
    refine ⟨H', ?_, ?_, ?_, ?_, ?_⟩
    · intro j1 j2 hne
      dsimp only [H']
      by_cases h1 : j1 = j0
      · rcases h1 with rfl; simp only [ite_true, hne.symm, ite_false]
        exact Finset.disjoint_insert_left.mpr ⟨he_not_H j2, hH_disj j1 j2 hne⟩
      · by_cases h2 : j2 = j0
        · rcases h2 with rfl; simp only [h1, ite_false, ite_true]
          exact Finset.disjoint_insert_right.mpr ⟨he_not_H j1, hH_disj j1 j2 hne⟩
        · simp only [h1, h2, ite_false]; exact hH_disj j1 j2 hne
    · ext a
      simp only [H', Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨j, haj⟩
        by_cases h1 : j = j0
        · rcases h1 with rfl; simp only [ite_true, Finset.mem_insert] at haj
          exact haj.elim Or.inl (fun ha => Or.inr (hH_union ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ha⟩))
        · simp only [h1, ite_false] at haj
          exact Or.inr (hH_union ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, haj⟩)
      · rintro (rfl | haS')
        · exact ⟨j0, by simp⟩
        · rw [← hH_union] at haS'
          rcases Finset.mem_biUnion.mp haS' with ⟨j, _, haj⟩
          refine ⟨j, ?_⟩
          by_cases h1 : j = j0
          · subst h1; simp [haj]
          · simp [h1, haj]
    · intro j
      dsimp only [H']
      by_cases h1 : j = j0
      · rcases h1 with rfl
        simp only [ite_true]
        rw [Finset.card_insert_of_not_mem (he_not_H j)]
        omega
      · simp only [h1, ite_false]; exact hH_card j
    · intro j a ha
      dsimp only [H'] at ha
      by_cases h1 : j = j0
      · rcases h1 with rfl; simp only [ite_true, Finset.mem_insert] at ha
        exact ha.elim (fun h => h ▸ he_noV0) (hH_nV0 j a)
      · simp only [h1, ite_false] at ha; exact hH_nV0 j a ha
    · intro j v hv
      dsimp only [H']
      by_cases h1 : j = j0
      · rcases h1 with rfl; simp only [ite_true]
        rw [Finset.union_insert]
        let G := C'.E (prefixFin j) ∪ C'.Q (prefixFin j) ∪
          layerBuPrefix b0 C'.P (prefixFin j) ∪ H j
        change dOut (insert e G) v + dIn (insert e G) v ≤ 1
        have ho : dOut (insert e G) v ≤ dOut G v + (if e.1 = v then 1 else 0) := by
          unfold dOut; rw [Finset.filter_insert]; split_ifs
          · exact Finset.card_insert_le _ _
          · exact le_rfl
        have hi : dIn (insert e G) v ≤ dIn G v + (if e.2 = v then 1 else 0) := by
          unfold dIn; rw [Finset.filter_insert]; split_ifs
          · exact Finset.card_insert_le _ _
          · exact le_rfl
        by_cases hv1 : e.1 = v
        · rcases hv1 with rfl
          have h0 := hj0_not_bad e.1 (by simp)
          have hv2 : e.2 ≠ e.1 := Ne.symm he_ne
          have h01 : dOut G e.1 = 0 := h0.1
          have h02 : dIn G e.1 = 0 := h0.2
          simp only [ite_true, hv2, ite_false, h01, h02] at ho hi
          omega
        · by_cases hv2 : e.2 = v
          · rcases hv2 with rfl
            have h0 := hj0_not_bad e.2 (by simp)
            have h01 : dOut G e.2 = 0 := h0.1
            have h02 : dIn G e.2 = 0 := h0.2
            simp only [hv1, ite_false, ite_true, h01, h02] at ho hi
            omega
          · simp only [hv1, hv2, ite_false] at ho hi
            have hprev : dOut G v + dIn G v ≤ 1 := hH_vdisj j v hv
            omega
      · simp only [h1, ite_false]; exact hH_vdisj j v hv

end GreedyHLeft

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.NoV0Absorb
