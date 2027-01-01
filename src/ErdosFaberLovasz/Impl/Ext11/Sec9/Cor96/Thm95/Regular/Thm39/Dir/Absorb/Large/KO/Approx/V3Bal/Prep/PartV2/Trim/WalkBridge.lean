import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedPrepSplit
import ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedShiftSplit
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.ParamBounds

/-!
# Spanning Closed Walk in `R0` and Orbit Covering (`V3_BAL_PREP_PART_V2_TRIM`)
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.WalkBridge

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedPrepSplit
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedShiftSplit
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.ParamBounds

section SpanningWalk

inductive ReachablePos {L : ℕ} (R0 : Finset (Fin L × Fin L)) (u : Fin L) : Fin L → Prop
  | step {v : Fin L} : (u, v) ∈ R0 → ReachablePos R0 u v
  | trans {v w : Fin L} : ReachablePos R0 u v → (v, w) ∈ R0 → ReachablePos R0 u w

lemma exists_short_walk_of_reachablePos {L : ℕ} (R0 : Finset (Fin L × Fin L)) {u v : Fin L}
    (hr : ReachablePos R0 u v) :
    ∃ (len : ℕ) (f : ℕ → Fin L),
      1 ≤ len ∧ len ≤ L ∧ f 0 = u ∧ f len = v ∧
      ∀ k < len, (f k, f (k + 1)) ∈ R0 := by
  classical
  have hex : ∃ len : ℕ, 1 ≤ len ∧
      ∃ f : ℕ → Fin L,
        f 0 = u ∧ f len = v ∧
        ∀ k < len, (f k, f (k + 1)) ∈ R0 := by
    induction hr with
    | @step v huv =>
      refine ⟨1, le_rfl, fun i => if i = 0 then u else v, rfl, rfl, ?_⟩
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0; simpa using huv
    | @trans v w _ hvw ih =>
      rcases ih with ⟨len, hlen, f, hf0, hfl, hfstep⟩
      refine ⟨len + 1, by omega, fun i => if i ≤ len then f i else w,
        by simp [hf0], by simp, ?_⟩
      intro k hk
      by_cases hkl : k < len
      · have h1 : k ≤ len := le_of_lt hkl
        have h2 : k + 1 ≤ len := hkl
        simp only [h1, h2, ↓reduceIte]
        exact hfstep k hkl
      · have hk_eq : k = len := by omega
        subst hk_eq
        have h2 : ¬ (k + 1 ≤ k) := by omega
        simp only [le_refl, h2, ↓reduceIte, hfl]
        exact hvw
  let len := Nat.find hex
  have hspec := Nat.find_spec hex
  rcases hspec with ⟨hlen1, f, hf0, hfl, hfstep⟩
  refine ⟨len, f, hlen1, ?_, hf0, hfl, hfstep⟩
  by_contra hgt; push_neg at hgt
  have hcard : Fintype.card (Fin L) < Fintype.card (Fin len) := by
    simp only [Fintype.card_fin]; exact hgt
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin len => f i.1) hcard
  wlog hlt : a.1 < b.1 generalizing a b
  · exact this b a hab.symm hfab.symm (by omega)
  let len' := len - (b.1 - a.1)
  have hlen'_lt : len' < len := by omega
  have hlen'_ge1 : 1 ≤ len' := by omega
  let f' : ℕ → Fin L := fun i => if i ≤ a.1 then f i else f (i + (b.1 - a.1))
  have hcontr : ∃ g : ℕ → Fin L,
      g 0 = u ∧ g len' = v ∧ ∀ k < len', (g k, g (k + 1)) ∈ R0 := by
    refine ⟨f', ?_, ?_, ?_⟩
    · simp only [f', Nat.zero_le, ↓reduceIte]; exact hf0
    · simp only [f', show ¬ (len' ≤ a.1) by omega, ↓reduceIte]
      have : len' + (b.1 - a.1) = len := by omega
      rw [this]; exact hfl
    · intro k hk
      by_cases hk1 : k < a.1
      · have h1 : k ≤ a.1 := le_of_lt hk1
        have h2 : k + 1 ≤ a.1 := hk1
        simp only [f', h1, h2, ↓reduceIte]
        exact hfstep k (by omega)
      · by_cases hk2 : k = a.1
        · subst hk2
          simp only [f', le_refl, show ¬ (a.1 + 1 ≤ a.1) by omega, ↓reduceIte]
          rw [hfab, show a.1 + 1 + (b.1 - a.1) = b.1 + 1 by omega]
          exact hfstep b.1 b.2
        · simp only [f', show ¬ (k ≤ a.1) by omega, show ¬ (k + 1 ≤ a.1) by omega, ↓reduceIte]
          rw [show k + 1 + (b.1 - a.1) = k + (b.1 - a.1) + 1 by omega]
          exact hfstep (k + (b.1 - a.1)) (by omega)
  exact Nat.find_min hex hlen'_lt ⟨hlen'_ge1, hcontr⟩

lemma reachablePos_of_robustOutExpander {L : ℕ} {α τ ν : ℝ}
    (R0 : Finset (Fin L × Fin L))
    (hL3 : 3 ≤ L) (hτ_lt : 3 * τ < 3 * α / 4) (hL_lb : (16 : ℝ) ≤ (ν / 4) * (L : ℝ))
    (hR0_deg : ∀ u : Fin L, (3 * α / 4) * (L : ℝ) ≤ (dOut R0 u : ℝ) ∧
      (3 * α / 4) * (L : ℝ) ≤ (dIn R0 u : ℝ))
    (hR0_exp : IsRobustOutExpander (ν / 4) (3 * τ) R0)
    (u v : Fin L) : ReachablePos R0 u v := by
  classical
  set S : Finset (Fin L) := Finset.univ.filter (fun w => ReachablePos R0 u w)
  have hOut_sub : (R0.filter (fun e => e.1 = u)).image Prod.snd ⊆ S := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨e, he, rfl⟩
    rcases Finset.mem_filter.mp he with ⟨heR, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReachablePos.step heR⟩
  have hOut_card : (dOut R0 u : ℝ) ≤ (S.card : ℝ) := by
    have h1 : dOut R0 u = ((R0.filter (fun e => e.1 = u)).image Prod.snd).card := by
      unfold dOut
      symm
      apply Finset.card_image_of_injOn
      intro e1 he1 e2 he2 hEq
      have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp he1)).2
      have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp he2)).2
      exact Prod.ext (h1'.trans h2'.symm) hEq
    rw [h1]
    exact_mod_cast Finset.card_le_card hOut_sub
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hS_lo : 3 * τ * (Fintype.card (Fin L) : ℝ) ≤ (S.card : ℝ) := by
    rw [Fintype.card_fin]
    have := (hR0_deg u).1
    nlinarith
  have hS_large : (1 - 3 * τ) * (L : ℝ) < (S.card : ℝ) := by
    by_contra hle; push_neg at hle
    have hS_hi : (S.card : ℝ) ≤ (1 - 3 * τ) * (Fintype.card (Fin L) : ℝ) := by
      rw [Fintype.card_fin]; exact hle
    have hexp := hR0_exp.2.2 S hS_lo hS_hi
    rw [Fintype.card_fin] at hexp
    have hrob_sub : robustOutNbrs (ν / 4) R0 S ⊆ S := by
      intro y hy
      have hcard_ge : (ν / 4) * (L : ℝ) ≤ ((inNbrs R0 y ∩ S).card : ℝ) := by
        have := (Finset.mem_filter.mp hy).2
        rwa [Fintype.card_fin] at this
      have hne : (inNbrs R0 y ∩ S).Nonempty := Finset.card_pos.mp (by
        have : (0 : ℝ) < ((inNbrs R0 y ∩ S).card : ℝ) := by linarith
        exact_mod_cast this)
      rcases hne with ⟨z, hz⟩
      rcases Finset.mem_inter.mp hz with ⟨hzIn, hzS⟩
      have hzy : (z, y) ∈ R0 := (Finset.mem_filter.mp hzIn).2
      have huz : ReachablePos R0 u z := (Finset.mem_filter.mp hzS).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReachablePos.trans huz hzy⟩
    have hle_card : ((robustOutNbrs (ν / 4) R0 S).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hrob_sub
    linarith
  have hIn_card : (3 * α / 4) * (L : ℝ) ≤ ((inNbrs R0 v).card : ℝ) := by
    have h1 : dIn R0 v = (inNbrs R0 v).card := by
      unfold dIn inNbrs
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; rcases Finset.mem_filter.mp he with ⟨heR, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heR⟩
      · intro e1 he1 e2 he2 hEq
        have h1' := (Finset.mem_filter.mp he1).2
        have h2' := (Finset.mem_filter.mp he2).2
        exact Prod.ext hEq (h1'.trans h2'.symm)
      · intro z hz
        exact ⟨(z, v), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2, rfl⟩, rfl⟩
    rw [← h1]
    exact (hR0_deg v).2
  have hinter_ne : (S ∩ inNbrs R0 v).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint S (inNbrs R0 v) := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hunion : (S ∪ inNbrs R0 v).card ≤ L := by
      calc (S ∪ inNbrs R0 v).card ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
        _ = L := by simp
    rw [Finset.card_union_of_disjoint hdisj] at hunion
    have hunionR : (S.card : ℝ) + ((inNbrs R0 v).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hunion
    nlinarith
  rcases hinter_ne with ⟨z, hz⟩
  rcases Finset.mem_inter.mp hz with ⟨hzS, hzIn⟩
  exact ReachablePos.trans (Finset.mem_filter.mp hzS).2 (Finset.mem_filter.mp hzIn).2

lemma exists_spanning_closed_walk {L : ℕ} {α τ ν : ℝ}
    (R0 : Finset (Fin L × Fin L))
    (hL3 : 3 ≤ L) (hτ_lt : 3 * τ < 3 * α / 4) (hL_lb : (16 : ℝ) ≤ (ν / 4) * (L : ℝ))
    (hR0_deg : ∀ u : Fin L, (3 * α / 4) * (L : ℝ) ≤ (dOut R0 u : ℝ) ∧
      (3 * α / 4) * (L : ℝ) ≤ (dIn R0 u : ℝ))
    (hR0_exp : IsRobustOutExpander (ν / 4) (3 * τ) R0) :
    ∃ (ℓ : ℕ) (hℓ : 0 < ℓ) (w : Fin ℓ → Fin L),
      ℓ ≤ L * L ∧
      (∀ j : Fin ℓ, (w j, w ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩) ∈ R0) ∧
      (∀ u : Fin L, ∃ j : Fin ℓ, w j = u) := by
  classical
  have hLpos : 0 < L := by omega
  have hreach : ∀ u : Fin L,
      ∃ (len : ℕ) (f : ℕ → Fin L),
        1 ≤ len ∧ len ≤ L ∧ f 0 = u ∧
        f len = ⟨(u.1 + 1) % L, Nat.mod_lt _ hLpos⟩ ∧
        ∀ k < len, (f k, f (k + 1)) ∈ R0 := fun u =>
    exists_short_walk_of_reachablePos R0
      (reachablePos_of_robustOutExpander R0 hL3 hτ_lt hL_lb hR0_deg hR0_exp u _)
  choose segLen segF hseg_ge1 hseg_leL hseg0 hsegEnd hsegStep using hreach
  let pref : ℕ → ℕ := fun t => (Finset.univ.filter (fun u : Fin L => u.1 < t)).sum segLen
  let ℓ : ℕ := pref L
  have hpref0 : pref 0 = 0 := by simp [pref]
  have hprefL : ℓ = ∑ u : Fin L, segLen u := by simp [ℓ, pref]
  have hpref_succ : ∀ u : Fin L, pref (u.1 + 1) = pref u.1 + segLen u := by
    intro u
    simp only [pref]
    have hEq : Finset.univ.filter (fun x : Fin L => x.1 < u.1 + 1) =
        insert u (Finset.univ.filter (fun x : Fin L => x.1 < u.1)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hEq, Finset.sum_insert (by simp)]
    ring
  have hpref_mono : ∀ {a b : ℕ}, a ≤ b → pref a ≤ pref b := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega)
  have hℓ_pos : 0 < ℓ := by
    rw [hprefL]
    calc 0 < L := hLpos
      _ = ∑ _u : Fin L, 1 := by simp
      _ ≤ ∑ u : Fin L, segLen u := Finset.sum_le_sum (fun u _ => hseg_ge1 u)
  have hℓ_le : ℓ ≤ L * L := by
    rw [hprefL]
    calc ∑ u : Fin L, segLen u ≤ ∑ _u : Fin L, L := Finset.sum_le_sum (fun u _ => hseg_leL u)
      _ = L * L := by simp
  have hex_t : ∀ idx : ℕ, idx < ℓ → ∃ t : ℕ, t < L ∧ idx < pref (t + 1) := by
    intro idx hidx
    refine ⟨L - 1, by omega, ?_⟩
    rw [show L - 1 + 1 = L by omega]; exact hidx
  let blk : Fin ℓ → Fin L := fun j => ⟨Nat.find (hex_t j.1 j.2), (Nat.find_spec (hex_t j.1 j.2)).1⟩
  have hblk_lt : ∀ j : Fin ℓ, j.1 < pref ((blk j).1 + 1) := fun j =>
    (Nat.find_spec (hex_t j.1 j.2)).2
  have hblk_ge : ∀ j : Fin ℓ, pref (blk j).1 ≤ j.1 := by
    intro j
    cases h : (blk j).1 with
    | zero => rw [hpref0]; exact Nat.zero_le _
    | succ t' =>
      by_contra hlt; push_neg at hlt
      have ht'_lt : t' < Nat.find (hex_t j.1 j.2) := by
        have : (blk j).1 = Nat.find (hex_t j.1 j.2) := rfl
        omega
      exact Nat.find_min (hex_t j.1 j.2) ht'_lt ⟨by have := (blk j).2; omega, hlt⟩
  have hblk_eq : ∀ (u : Fin L) (k : ℕ) (hk : k < segLen u) (h : pref u.1 + k < ℓ),
      blk ⟨pref u.1 + k, h⟩ = u := by
    intro u k hk h
    let j : Fin ℓ := ⟨pref u.1 + k, h⟩
    have hj_val : j.1 = pref u.1 + k := rfl
    have hge : pref (blk j).1 ≤ pref u.1 + k := by simpa [hj_val] using hblk_ge j
    have hlt : pref u.1 + k < pref ((blk j).1 + 1) := by simpa [hj_val] using hblk_lt j
    have hpu_lt : pref u.1 + k < pref (u.1 + 1) := by rw [hpref_succ u]; omega
    ext
    change (blk j).1 = u.1
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · have : pref ((blk j).1 + 1) ≤ pref u.1 := hpref_mono (by omega)
      omega
    · have : pref (u.1 + 1) ≤ pref (blk j).1 := hpref_mono (by omega)
      omega
  let w : Fin ℓ → Fin L := fun j => segF (blk j) (j.1 - pref (blk j).1)
  have hw_eval : ∀ (u : Fin L) (k : ℕ) (hk : k < segLen u) (h : pref u.1 + k < ℓ),
      w ⟨pref u.1 + k, h⟩ = segF u k := by
    intro u k hk h
    simp only [w, hblk_eq u k hk h, Nat.add_sub_cancel_left]
  refine ⟨ℓ, hℓ_pos, w, hℓ_le, ?_, ?_⟩
  · intro j
    set u := blk j with hu_def
    set k := j.1 - pref u.1 with hk_def
    have hge : pref u.1 ≤ j.1 := by rw [hu_def]; exact hblk_ge j
    have hlt : j.1 < pref u.1 + segLen u := by
      have := hblk_lt j; rw [← hu_def, hpref_succ u] at this; exact this
    have hk_lt : k < segLen u := by omega
    have hj_eq : j.1 = pref u.1 + k := by omega
    have hwj : w j = segF u k := rfl
    rw [hwj]
    by_cases hk1 : k + 1 < segLen u
    · have h1_lt : pref u.1 + (k + 1) < ℓ := by
        have hle : pref (u.1 + 1) ≤ ℓ := hpref_mono u.2
        rw [hpref_succ u] at hle; omega
      have hidx : (⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ_pos⟩ : Fin ℓ) = ⟨pref u.1 + (k + 1), h1_lt⟩ := by
        ext; dsimp
        have hj1 : j.1 + 1 = pref u.1 + (k + 1) := by omega
        rw [hj1, Nat.mod_eq_of_lt h1_lt]
      rw [hidx, hw_eval u (k + 1) hk1 h1_lt]
      exact hsegStep u k hk_lt
    · have hk_end : k + 1 = segLen u := by omega
      have hstep := hsegStep u k hk_lt
      rw [hk_end, hsegEnd u] at hstep
      let u' : Fin L := ⟨(u.1 + 1) % L, Nat.mod_lt _ hLpos⟩
      have h0_lt : pref u'.1 + 0 < ℓ := by
        have hle : pref (u'.1 + 1) ≤ ℓ := hpref_mono u'.2
        rw [hpref_succ u'] at hle
        have := hseg_ge1 u'; omega
      have hidx : (⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ_pos⟩ : Fin ℓ) = ⟨pref u'.1 + 0, h0_lt⟩ := by
        ext; dsimp
        by_cases hu : u.1 + 1 < L
        · have hu' : u'.1 = u.1 + 1 := Nat.mod_eq_of_lt hu
          have hj1 : j.1 + 1 = pref u'.1 := by rw [hu', hpref_succ u]; omega
          simp [hj1, Nat.mod_eq_of_lt (by omega : pref u'.1 < ℓ)]
        · have hu_eq : u.1 + 1 = L := by omega
          have hu' : u'.1 = 0 := by simp [u', hu_eq]
          have hj1 : j.1 + 1 = ℓ := by
            show j.1 + 1 = pref L
            rw [← hu_eq, hpref_succ u]; omega
          rw [hj1, Nat.mod_self, hu', hpref0]
      rw [hidx, hw_eval u' 0 (hseg_ge1 u') h0_lt, hseg0 u']
      exact hstep
  · intro u
    have h0_lt : pref u.1 + 0 < ℓ := by
      have hle : pref (u.1 + 1) ≤ ℓ := hpref_mono u.2
      rw [hpref_succ u] at hle
      have := hseg_ge1 u; omega
    refine ⟨⟨pref u.1 + 0, h0_lt⟩, ?_⟩
    rw [hw_eval u 0 (hseg_ge1 u) h0_lt, hseg0 u]

end SpanningWalk

section OrbitCover

lemma finRotate_iterate_surj {p : ℕ} (hp : 0 < p) (a b : Fin p) :
    ∃ t : ℕ, ((finRotate p) ^ t) a = b := by
  have hpow : ∀ t : ℕ, (((finRotate p) ^ t) a).1 = (a.1 + t) % p := by
    intro t
    induction t with
    | zero => simp [Nat.mod_eq_of_lt a.2]
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val hp, ih, Nat.mod_add_mod, add_assoc]
  refine ⟨(b.1 + p - a.1) % p, ?_⟩
  ext
  rw [hpow, Nat.add_mod_mod]
  have : a.1 + (b.1 + p - a.1) = b.1 + p := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]

lemma liftPerm_pow_apply {L p : ℕ} (σ0 : Equiv.Perm (Fin L)) (t : ℕ) (c : Fin L) (a : Fin p) :
    ((liftPerm σ0) ^ t) (finProdFinEquiv (c, a)) =
      finProdFinEquiv (((σ0 ^ t) c), ((finRotate p) ^ t) a) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply,
      pow_succ', Equiv.Perm.mul_apply]
    simp [liftPerm]

lemma mem_permOrbit_symm {k : ℕ} (σ : Equiv.Perm (Fin k)) (x y : Fin k)
    (h : y ∈ permOrbit σ x) : x ∈ permOrbit σ y := by
  classical
  simp only [permOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  rcases h with ⟨t, rfl⟩
  have hfin : ∃ d > 0, σ ^ d = 1 := ⟨orderOf σ, orderOf_pos σ, pow_orderOf_eq_one σ⟩
  rcases hfin with ⟨d, hd, hσd⟩
  let q := (t / d + 1) * d - t
  refine ⟨q, ?_⟩
  rw [← Equiv.Perm.mul_apply, ← pow_add]
  have hsum : q + t = (t / d + 1) * d := by
    have : t < (t / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := t) (b := d) hd
      nlinarith
    omega
  rw [hsum, mul_comm, pow_mul, hσd, one_pow, Equiv.Perm.one_apply]

end OrbitCover

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.WalkBridge
