import Mathlib
import ErdosFaberLovasz.Specs.Thm39Aux
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39OrientAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L31.Coin
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L31.Prob

set_option maxHeartbeats 2000000

/-!
# Lemma 3.1 of Kühn–Osthus: a random orientation of a robust expander is a robust
outexpander (arXiv:1203.0659, Section 3.1)

Every edge of `G` is oriented by an independent fair coin (Section `Coin`).  Two
Chernoff bounds (Section `Prob`) show that with positive probability no vertex has a
deviating out-degree and no set `S` with `τ n ≤ |S| ≤ (1-τ) n` has a small robust
outneighbourhood, which is exactly Lemma 3.1.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L31.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Thm39Aux
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L31.Coin
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L31.Prob
open ErdosFaberLovasz.Specs.Kahn46VuAux.Vu (FiniteLaw)

/-! ### Numerical auxiliaries -/

lemma exp_neg_le_div {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : 0 < 1 + x := by linarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le h2 h1

lemma two_mul_le_exp {c : ℝ} (hc : 0 < c) {n : ℕ} (h : 32 / c ^ 2 ≤ n) :
    (2 : ℝ) * n ≤ Real.exp (c * n / 2) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hcn : 0 ≤ c * (n : ℝ) := mul_nonneg hc.le hn
  have h5 : 32 / c ^ 2 ≤ (n : ℝ) := by exact_mod_cast h
  have h6 : 0 < c ^ 2 := by positivity
  have h1 : 1 + c * (n : ℝ) / 4 ≤ Real.exp (c * (n : ℝ) / 4) := by
    linarith [Real.add_one_le_exp (c * (n : ℝ) / 4)]
  have h2 : (1 + c * (n : ℝ) / 4) ^ 2 ≤ (Real.exp (c * (n : ℝ) / 4)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  have h3 : (Real.exp (c * (n : ℝ) / 4)) ^ 2 = Real.exp (c * (n : ℝ) / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h7 : 32 / c ^ 2 * c ^ 2 ≤ (n : ℝ) * c ^ 2 := mul_le_mul_of_nonneg_right h5 h6.le
  rw [div_mul_cancel₀ _ (by positivity)] at h7
  have h9 : (32 : ℝ) * (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) * c ^ 2) := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left h7 hn
  have h4 : (2 : ℝ) * (n : ℝ) ≤ (c * (n : ℝ) / 4) ^ 2 := by
    have h8 : (c * (n : ℝ) / 4) ^ 2 = ((n : ℝ) ^ 2 * c ^ 2) / 16 := by ring
    rw [h8]
    apply (le_div_iff₀ (show (0 : ℝ) < 16 by norm_num)).mpr
    have h10 : (2 : ℝ) * (n : ℝ) * 16 = (32 : ℝ) * (n : ℝ) := by ring
    rw [h10]
    have h12 : ((n : ℝ) ^ 2 * c ^ 2) = (n : ℝ) * ((n : ℝ) * c ^ 2) := by ring
    rw [h12]
    exact h9
  have h11 : (c * (n : ℝ) / 4) ^ 2 ≤ (1 + c * (n : ℝ) / 4) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

lemma four_pow_le_exp {n : ℕ} : ((4 : ℝ) ^ n) ≤ Real.exp (2 * (n : ℝ)) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2 : ((2 : ℝ) ^ n) ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by positivity) h1 n
  have h3 : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by
    rw [← Real.exp_nat_mul]
    simp
  have h4 : ((4 : ℝ) ^ n) = ((2 : ℝ) ^ n) ^ 2 := by
    rw [show ((4 : ℝ)) = ((2 : ℝ)) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [h4]
  calc ((2 : ℝ) ^ n) ^ 2 ≤ ((Real.exp 1) ^ n) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
    _ = Real.exp (2 * (n : ℝ)) := by
        rw [h3, sq, ← Real.exp_add]
        congr 1
        ring

/-! ### Additional coin lemmas -/

variable {V : Type} [Fintype V] [DecidableEq V]

lemma decide_fst_eq_coinDir (v w : V) : decide (v = (canon v w).1) = coinDir v w := by
  unfold canon coinDir
  by_cases h : idx v ≤ idx w
  · rw [if_pos h]
    show decide (v = v) = decide (idx v ≤ idx w)
    simp [h]
  · have hvw : v ≠ w := by
      intro h'; subst h'; exact h (le_refl _)
    rw [if_neg h]
    show decide (v = w) = decide (idx v ≤ idx w)
    simp [h, hvw]

/-- The out-degree as a sum over the canonical coordinates. -/
lemma dOut_eq_coinSum (G : Finset (Finset V)) (a : V × V → Bool) (v : V) :
    (dOut (orientCoin G a) v : ℝ)
      = ∑ i ∈ (nbrs G v).image (fun w => canon v w),
          (if a i = decide (v = i.1) then (1 : ℝ) else 0) := by
  classical
  have hinj : ∀ x ∈ nbrs G v, ∀ y ∈ nbrs G v, canon v x = canon v y → x = y := by
    intro x hx y hy h
    have hxv : x ≠ v := (Finset.mem_filter.mp hx).2.1
    have hyv : y ≠ v := (Finset.mem_filter.mp hy).2.1
    exact canon_inj_on hxv hyv (by rw [canon_symm x v, canon_symm y v]; exact h)
  have h1 : ∑ i ∈ (nbrs G v).image (fun w => canon v w),
        (if a i = decide (v = i.1) then (1 : ℝ) else 0)
      = ∑ w ∈ nbrs G v, (if a (canon v w) = coinDir v w then (1 : ℝ) else 0) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl (fun w _ => by rw [decide_fst_eq_coinDir])
  rw [dOut_orientCoin]
  exact h1.symm

lemma card_canon_image (G : Finset (Finset V)) (u : V) (S U : Finset V) :
    ((nbrs G u ∩ (S \ U)).image (fun x => canon x u)).card = (nbrs G u ∩ (S \ U)).card := by
  classical
  refine Eq.symm ?_
  refine Finset.card_bij (fun x _ => canon x u) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_image_of_mem _ hx
  · intro x hx y hy h
    have hx' : x ∈ nbrs G u := (Finset.mem_inter.mp hx).1
    have hy' : y ∈ nbrs G u := (Finset.mem_inter.mp hy).1
    exact canon_inj_on (Finset.mem_filter.mp hx').2.1 (Finset.mem_filter.mp hy').2.1 h
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨x, hx, rfl⟩

lemma canon_inj_right {x u u' : V} (hxu : x ≠ u) (hxu' : x ≠ u')
    (h : canon x u = canon x u') : u = u' := by
  have h1 : ({x, u} : Finset V) = {x, u'} := by
    rw [canon_pair x u, canon_pair x u', h]
  have h2 : u ∈ ({x, u} : Finset V) := by simp
  rw [h1] at h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h2
  rcases h2 with h3 | h3
  · exact absurd h3.symm hxu
  · exact h3

/-- The canonical coordinate sets used for different vertices of `W` are disjoint. -/
lemma canon_image_disjoint (G : Finset (Finset V)) {S U : Finset V} {u u' : V}
    (hu : u ∈ U) (hu' : u' ∈ U) (hune : u ≠ u') :
    Disjoint ((nbrs G u ∩ (S \ U)).image (fun x => canon x u))
      ((nbrs G u' ∩ (S \ U)).image (fun x => canon x u')) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨x', hx', hx'eq⟩ := Finset.mem_image.mp hi'
  have hxU : x ∉ U := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2
  have hxu : x ≠ u := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2.1
  have hxu' : x ≠ u' := by
    intro h'
    refine hxU ?_
    rw [h']
    exact hu'
  have heq : ({x', u'} : Finset V) = {x, u} := by
    have h1 : ({x', u'} : Finset V) = {(canon x' u').1, (canon x' u').2} := canon_pair x' u'
    have h2 : ({x, u} : Finset V) = {(canon x u).1, (canon x u).2} := canon_pair x u
    rw [h1, h2, hx'eq]
  have hmem : x' ∈ ({x, u} : Finset V) := by
    rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h
  · rw [h] at hx'eq
    exact hune (canon_inj_right hxu hxu' hx'eq.symm)
  · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx').2).2 (h ▸ hu)

lemma chance_degDev (G : Finset (Finset V)) (hG : ∀ e ∈ G, e.card = 2)
    (η : ℝ) (hη : 0 < η) (v : V) (hd0 : 0 < finsetDeg G v) :
    (coinLaw (V × V)).chance (fun a =>
      η * ((finsetDeg G v : ℝ) / 2)
        < |(dOut (orientCoin G a) v : ℝ) - (finsetDeg G v : ℝ) / 2|)
      ≤ 2 * Real.exp (-(η ^ 2 * (finsetDeg G v : ℝ) / 4)) := by
  classical
  have hTcard : ((nbrs G v).image (fun w => canon v w)).card = finsetDeg G v := by
    have h1 : ((nbrs G v).image (fun w => canon v w)).card = (nbrs G v).card := by
      refine Eq.symm ?_
      refine Finset.card_bij (fun x _ => canon v x) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_image_of_mem _ hx
      · intro x hx y hy h
        exact canon_inj_on (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1
          (by rw [canon_symm x v, canon_symm y v]; exact h)
      · intro i hi
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨x, hx, rfl⟩
    rw [h1, ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Helpers.card_nbrs_eq_finsetDeg hG v]
  set T := (nbrs G v).image (fun w => canon v w) with hT
  have hTpos : 0 < T.card := by rw [hTcard]; exact hd0
  have hsum : ∀ a : V × V → Bool,
      (∑ i ∈ T, (if a i = decide (v = i.1) then (1 : ℝ) else 0))
        = (dOut (orientCoin G a) v : ℝ) := fun a => (dOut_eq_coinSum G a v).symm
  set t : ℝ := η * (finsetDeg G v : ℝ) / 2 with ht
  have htt : 0 < t := by rw [ht]; positivity
  have hmono : (coinLaw (V × V)).chance (fun a =>
          η * ((finsetDeg G v : ℝ) / 2)
            < |(dOut (orientCoin G a) v : ℝ) - (finsetDeg G v : ℝ) / 2|)
      ≤ (coinLaw (V × V)).chance (fun a =>
          (dOut (orientCoin G a) v : ℝ) ≤ (finsetDeg G v : ℝ) / 2 - t
            ∨ (finsetDeg G v : ℝ) / 2 + t ≤ (dOut (orientCoin G a) v : ℝ)) :=
    FiniteLaw.chance_mono _ (fun a ha => by
      by_cases h : (dOut (orientCoin G a) v : ℝ) ≤ (finsetDeg G v : ℝ) / 2 - t
      · exact Or.inl h
      · refine Or.inr ?_
        have h1 : (finsetDeg G v : ℝ) / 2 - t < (dOut (orientCoin G a) v : ℝ) :=
          lt_of_not_ge h
        rcases lt_abs.mp ha with h2 | h2
        · linarith
        · linarith)
  have hlow : (coinLaw (V × V)).chance (fun a =>
        (dOut (orientCoin G a) v : ℝ) ≤ (finsetDeg G v : ℝ) / 2 - t)
      ≤ Real.exp (-(t ^ 2) / (finsetDeg G v : ℝ)) := by
    have h1 : (coinLaw (V × V)).chance (fun a =>
          (dOut (orientCoin G a) v : ℝ) ≤ (finsetDeg G v : ℝ) / 2 - t)
        ≤ (coinLaw (V × V)).chance (fun a =>
            (∑ i ∈ T, (if a i = decide (v = i.1) then (1 : ℝ) else 0))
              ≤ (finsetDeg G v : ℝ) / 2 - t) :=
      FiniteLaw.chance_mono _ (fun a ha => by rw [hsum a]; exact ha)
    refine le_trans h1 ?_
    have h2 := coinLaw_lower_tail T (fun i => decide (v = i.1)) htt hTpos
    rw [hTcard] at h2
    exact h2
  have hhigh : (coinLaw (V × V)).chance (fun a =>
        (finsetDeg G v : ℝ) / 2 + t ≤ (dOut (orientCoin G a) v : ℝ))
      ≤ Real.exp (-(t ^ 2) / (finsetDeg G v : ℝ)) := by
    have h1 : (coinLaw (V × V)).chance (fun a =>
          (finsetDeg G v : ℝ) / 2 + t ≤ (dOut (orientCoin G a) v : ℝ))
        ≤ (coinLaw (V × V)).chance (fun a =>
            (finsetDeg G v : ℝ) / 2 + t
              ≤ (∑ i ∈ T, (if a i = decide (v = i.1) then (1 : ℝ) else 0))) :=
      FiniteLaw.chance_mono _ (fun a ha => by rw [hsum a]; exact ha)
    refine le_trans h1 ?_
    have h2 := coinLaw_upper_tail T (fun i => decide (v = i.1)) htt hTpos
    rw [hTcard] at h2
    exact h2
  have hexp : Real.exp (-(t ^ 2) / (finsetDeg G v : ℝ))
      ≤ Real.exp (-(η ^ 2 * (finsetDeg G v : ℝ) / 4)) := by
    apply Real.exp_le_exp.mpr
    have h1 : (t ^ 2) / (finsetDeg G v : ℝ) = η ^ 2 * (finsetDeg G v : ℝ) / 4 := by
      rw [ht]
      have h2 : (0 : ℝ) < (finsetDeg G v : ℝ) := by exact_mod_cast hd0
      field_simp
      ring
    have h3 : -(t ^ 2) / (finsetDeg G v : ℝ)
        = -(η ^ 2 * (finsetDeg G v : ℝ) / 4) := by
      calc -(t ^ 2) / (finsetDeg G v : ℝ)
          = -(((t : ℝ) ^ 2) / (finsetDeg G v : ℝ)) := by
              show (-(t : ℝ) ^ 2) / (finsetDeg G v : ℝ)
                = -(((t : ℝ) ^ 2) / (finsetDeg G v : ℝ))
              ring_nf
        _ = -(η ^ 2 * (finsetDeg G v : ℝ) / 4) := by rw [h1]
    rw [h3]
  have hor := FiniteLaw.chance_or_le (coinLaw (V × V))
    (fun a => (dOut (orientCoin G a) v : ℝ) ≤ (finsetDeg G v : ℝ) / 2 - t)
    (fun a => (finsetDeg G v : ℝ) / 2 + t ≤ (dOut (orientCoin G a) v : ℝ))
  linarith

/-! ### The expansion failure estimate -/

/-- The expansion failure at a fixed set `S` is very unlikely. -/
lemma chance_expFail (G : Finset (Finset V)) (hG : ∀ e ∈ G, e.card = 2)
    {ν τ : ℝ} (hν : 0 < ν) (hExp : IsRobustExpander ν τ G)
    (S : Finset V)
    (hS1 : τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ))
    (hS2 : (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ))
    (hnn : 8 / ν ≤ (Fintype.card V : ℝ)) :
    (coinLaw (V × V)).chance (fun a =>
      ((robustOutNbrs (ν / 4) (orientCoin G a) S).card : ℝ)
        < (S.card : ℝ) + ν * (Fintype.card V : ℝ) / 4)
      ≤ (2 : ℝ) ^ (Fintype.card V)
        * Real.exp (-(ν ^ 3 * (Fintype.card V : ℝ) ^ 2 / 512)) := by
  classical
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hnpos : 0 < n := by
    have h1 : 0 < 8 / ν := div_pos (by norm_num) hν
    exact lt_of_lt_of_le h1 hnn
  set U := robustNbrs ν G S with hUdef
  set s := Nat.floor (ν * n / 4) with hs
  have hsle : (s : ℝ) ≤ ν * n / 4 :=
    Nat.floor_le (div_nonneg (mul_nonneg hν.le hnpos.le) (by norm_num))
  have hsge : ν * n / 8 ≤ (s : ℝ) := by
    have h1 := Nat.lt_floor_add_one (ν * n / 4)
    have h2 : 1 ≤ ν * n / 8 := by
      have h3 : 8 / ν ≤ n := hnn
      rw [div_le_iff₀ hν] at h3
      linarith
    linarith
  have hEach : ∀ W : Finset V, W ⊆ U → W.card = s →
      (coinLaw (V × V)).chance (fun a => ∀ u ∈ W,
        (∑ i ∈ (nbrs G u ∩ (S \ W)).image (fun x => canon x u),
            (if a i = decide (u = i.2) then (1 : ℝ) else 0)) ≤ ν * n / 4)
        ≤ Real.exp (-(ν ^ 3 * n ^ 2 / 512)) := by
    intro W hWsub hWcard
    have hfactors : ∀ u ∈ W, (coinLaw (V × V)).chance (fun a =>
        (∑ i ∈ (nbrs G u ∩ (S \ W)).image (fun x => canon x u),
            (if a i = decide (u = i.2) then (1 : ℝ) else 0)) ≤ ν * n / 4)
        ≤ Real.exp (-(ν ^ 2 * n / 64)) := by
      intro u hu
      set T := (nbrs G u ∩ (S \ W)).image (fun x => canon x u) with hT
      have hTcard : T.card = (nbrs G u ∩ (S \ W)).card := card_canon_image G u S W
      have huint : ((nbrs G u ∩ S) \ W : Finset V) = (nbrs G u ∩ (S \ W)) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_sdiff, and_assoc]
      have hlow' : (nbrs G u ∩ S).card ≤ (nbrs G u ∩ (S \ W)).card + s := by
        have h1 := Finset.card_sdiff_add_card_inter (nbrs G u ∩ S) W
        rw [huint] at h1
        have h2 : (nbrs G u ∩ W).card ≤ W.card := Finset.card_le_card Finset.inter_subset_right
        rw [hWcard] at h2
        have h3 : ((nbrs G u ∩ S) ∩ W).card ≤ (nbrs G u ∩ W).card := by
          apply Finset.card_le_card
          intro x hx
          have hx1 := (Finset.mem_inter.mp hx).1
          have hx2 := (Finset.mem_inter.mp hx).2
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).1, hx2⟩
        omega
      have hlow : ((nbrs G u ∩ S).card : ℝ) - (s : ℝ) ≤ (T.card : ℝ) := by
        rw [hTcard]
        have h3 : ((nbrs G u ∩ S).card : ℝ) ≤ ((nbrs G u ∩ (S \ W)).card : ℝ) + (s : ℝ) := by
          exact_mod_cast hlow'
        linarith
      have huu : u ∈ U := hWsub hu
      have hnu : ν * n ≤ ((nbrs G u ∩ S).card : ℝ) := by
        have h1 := (Finset.mem_filter.mp (hUdef ▸ huu)).2
        rw [hn]
        exact h1
      have hnun : 0 < ν * n := mul_pos hν hnpos
      have hTpos : 0 < T.card := by
        have h1 : (0 : ℝ) < (T.card : ℝ) := by linarith
        exact_mod_cast h1
      have hTle : (T.card : ℝ) ≤ n := by
        rw [hTcard, hn]
        have h1 : (nbrs G u ∩ (S \ W)).card ≤ Fintype.card V := Finset.card_le_univ _
        exact_mod_cast h1
      set t : ℝ := (T.card : ℝ) / 2 - ν * n / 4 with ht
      have htpos : 0 < t := by
        rw [ht]
        linarith
      have htail := coinLaw_lower_tail T (fun i => decide (u = i.2)) htpos hTpos
      have hmono : (coinLaw (V × V)).chance (fun a =>
          (∑ i ∈ (nbrs G u ∩ (S \ W)).image (fun x => canon x u),
              (if a i = decide (u = i.2) then (1 : ℝ) else 0)) ≤ ν * n / 4)
          ≤ Real.exp (-(t ^ 2) / (T.card : ℝ)) := by
        refine le_trans (FiniteLaw.chance_mono _ (fun a ha => ?_)) htail
        have hteq : (T.card : ℝ) / 2 - t = ν * n / 4 := by rw [ht]; ring
        rw [hteq]
        exact ha
      refine le_trans hmono ?_
      apply Real.exp_le_exp.mpr
      have h1 : ν * n / 8 ≤ t := by
        rw [ht]
        linarith
      have h2 : 0 < (T.card : ℝ) := by exact_mod_cast hTpos
      calc -(t ^ 2) / (T.card : ℝ) ≤ -((ν * n / 8) ^ 2) / (T.card : ℝ) := by
            apply div_le_div_of_nonneg_right _ h2.le
            nlinarith
        _ ≤ -((ν * n / 8) ^ 2) / n := by
            have hx : (0 : ℝ) ≤ (ν * n / 8) ^ 2 := by positivity
            have hdiv : ((ν * n / 8) ^ 2) / n ≤ ((ν * n / 8) ^ 2) / (T.card : ℝ) :=
              div_le_div_of_nonneg_left hx (by exact_mod_cast hTpos) hTle
            simp only [neg_div]
            exact neg_le_neg hdiv
        _ = -(ν ^ 2 * n / 64) := by
            field_simp
            ring
    have hprod : (coinLaw (V × V)).chance (fun a => ∀ u ∈ W,
        (∑ i ∈ (nbrs G u ∩ (S \ W)).image (fun x => canon x u),
            (if a i = decide (u = i.2) then (1 : ℝ) else 0)) ≤ ν * n / 4)
        = ∏ u ∈ W, (coinLaw (V × V)).chance (fun a =>
            (∑ i ∈ (nbrs G u ∩ (S \ W)).image (fun x => canon x u),
                (if a i = decide (u = i.2) then (1 : ℝ) else 0)) ≤ ν * n / 4) := by
      apply coinLaw_chance_forall
      · intro u hu u' hu' hune
        exact canon_image_disjoint G (S := S) (U := W) hu hu' hune
      · intro u _ a b hab
        have hsum : (∑ i ∈ (nbrs G u ∩ (S \ W)).image (fun x => canon x u),
              (if a i = decide (u = i.2) then (1 : ℝ) else 0))
            = (∑ i ∈ (nbrs G u ∩ (S \ W)).image (fun x => canon x u),
              (if b i = decide (u = i.2) then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl (fun i hi => by rw [hab i hi])
        rw [hsum]
    rw [hprod]
    calc (∏ u ∈ W, (coinLaw (V × V)).chance (fun a =>
            (∑ i ∈ (nbrs G u ∩ (S \ W)).image (fun x => canon x u),
                (if a i = decide (u = i.2) then (1 : ℝ) else 0)) ≤ ν * n / 4))
        ≤ ∏ u ∈ W, Real.exp (-(ν ^ 2 * n / 64)) :=
          Finset.prod_le_prod (fun u _ => FiniteLaw.chance_nonneg _ _) hfactors
      _ = (Real.exp (-(ν ^ 2 * n / 64))) ^ W.card := by rw [Finset.prod_const]
      _ ≤ Real.exp (-(ν ^ 3 * n ^ 2 / 512)) := by
          rw [hWcard, ← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          have h1 : ν * n / 8 ≤ (s : ℝ) := hsge
          have h2 : 0 ≤ ν ^ 2 * n / 64 := by positivity
          nlinarith
  have hWitness : ∀ a : V × V → Bool,
      ((robustOutNbrs (ν / 4) (orientCoin G a) S).card : ℝ)
          < (S.card : ℝ) + ν * n / 4 →
      ∃ W ∈ U.powersetCard s, ∀ u ∈ W,
        (∑ i ∈ (nbrs G u ∩ (S \ W)).image (fun x => canon x u),
            (if a i = decide (u = i.2) then (1 : ℝ) else 0)) ≤ ν * n / 4 := by
    intro a hfail
    have hUsize : (S.card : ℝ) + ν * n ≤ ((U.card : ℕ) : ℝ) := by
      exact_mod_cast hExp.2.2 S hS1 hS2
    have hsub : s ≤ (U \ robustOutNbrs (ν / 4) (orientCoin G a) S).card := by
      have h1 : (((U \ robustOutNbrs (ν / 4) (orientCoin G a) S).card : ℕ) : ℝ)
          + (((U ∩ robustOutNbrs (ν / 4) (orientCoin G a) S).card : ℕ) : ℝ)
          = ((U.card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_inter U _
      have h2 : (((U ∩ robustOutNbrs (ν / 4) (orientCoin G a) S).card : ℕ) : ℝ)
          ≤ (((robustOutNbrs (ν / 4) (orientCoin G a) S).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      have h4 : (((robustOutNbrs (ν / 4) (orientCoin G a) S).card : ℕ) : ℝ)
          < (S.card : ℝ) + ν * n / 4 := hfail
      have h5 : ((s : ℕ) : ℝ) ≤ ν * n / 4 := hsle
      have hlt : ((s : ℕ) : ℝ)
          < (((U \ robustOutNbrs (ν / 4) (orientCoin G a) S).card : ℕ) : ℝ) := by
        nlinarith
      exact le_of_lt (Nat.cast_lt.mp hlt)
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hsub
    refine ⟨W, Finset.mem_powersetCard.mpr
      ⟨Finset.Subset.trans hWsub (Finset.sdiff_subset), hWcard⟩, ?_⟩
    intro u hu
    have huu : u ∈ U := (Finset.mem_sdiff.mp (hWsub hu)).1
    have huU' : u ∉ robustOutNbrs (ν / 4) (orientCoin G a) S := by
      intro hmem
      exact (Finset.mem_sdiff.mp (hWsub hu)).2 hmem
    have hcard : ((inNbrs (orientCoin G a) u ∩ S).card : ℝ) < ν * n / 4 := by
      by_contra hcon
      push_neg at hcon
      refine huU' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have h2 : (ν / 4) * (Fintype.card V : ℝ) = ν * n / 4 := by rw [hn]; ring
      rw [h2]
      exact hcon
    exact le_trans (coinSum_le_card_inNbrs G a u S W) hcard.le
  refine le_trans (FiniteLaw.chance_mono _ hWitness) ?_
  refine le_trans (FiniteLaw.chance_exists_le _ _ _) ?_
  calc ∑ W ∈ U.powersetCard s, (coinLaw (V × V)).chance (fun a => ∀ u ∈ W,
          (∑ i ∈ (nbrs G u ∩ (S \ W)).image (fun x => canon x u),
              (if a i = decide (u = i.2) then (1 : ℝ) else 0)) ≤ ν * n / 4)
      ≤ ∑ W ∈ U.powersetCard s, Real.exp (-(ν ^ 3 * n ^ 2 / 512)) := by
        refine Finset.sum_le_sum (fun W hW => ?_)
        exact hEach W (Finset.mem_powersetCard.mp hW).1 (Finset.mem_powersetCard.mp hW).2
    _ = ((U.powersetCard s).card : ℝ) * Real.exp (-(ν ^ 3 * n ^ 2 / 512)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ (Fintype.card V)) * Real.exp (-(ν ^ 3 * n ^ 2 / 512)) := by
        have h1 : (U.powersetCard s).card ≤ (2 : ℕ) ^ U.card := by
          calc (U.powersetCard s).card = Nat.choose U.card s := Finset.card_powersetCard s U
            _ ≤ (2 : ℕ) ^ U.card := by
                have hsub2 : U.powersetCard s ⊆ U.powerset := by
                  intro W hW
                  exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hW).1
                have hsub3 := Finset.card_le_card hsub2
                rw [Finset.card_powerset, Finset.card_powersetCard] at hsub3
                exact hsub3
        have h2 : U.card ≤ Fintype.card V := Finset.card_le_univ U
        have h3 : ((U.powersetCard s).card : ℕ) ≤ (2 : ℕ) ^ (Fintype.card V) :=
          le_trans h1 (pow_le_pow_right₀ (by norm_num) h2)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast h3

/-! ### Assembly -/

lemma chance_exists_univ {Ω : Type} [Fintype Ω] {γ : Type} [Fintype γ] [DecidableEq Ω]
    (p : FiniteLaw Ω) (E : γ → Ω → Prop) :
    p.chance (fun a => ∃ x : γ, E x a) ≤ ∑ x : γ, p.chance (E x) := by
  have h := FiniteLaw.chance_exists_le p (Finset.univ : Finset γ) E
  refine le_trans (FiniteLaw.chance_mono p (fun a ha => ?_)) h
  obtain ⟨x, hx⟩ := ha
  exact ⟨x, Finset.mem_univ _, hx⟩

/-- **Lemma 3.1 of Kühn–Osthus** (`arXiv:1203.0659`): a random orientation of a robust
`(ν, τ)`-expander of minimum degree at least `α n` is an almost regular robust
`(ν / 4, τ)`-outexpander. -/
theorem lemma31 : ErdosFaberLovasz.Specs.Thm39OrientAux.Lemma31Statement := by
  intro α τ ν η hα hα1 hτ hτ1 hν hντ hη hη1
  classical
  have hν4 : ν / 4 ≤ τ := by linarith
  set c1 : ℝ := η ^ 2 * α / 4 with hc1def
  set c2 : ℝ := ν ^ 3 / 512 with hc2def
  have hc1pos : 0 < c1 := by dsimp [c1]; positivity
  have hc2pos : 0 < c2 := by dsimp [c2]; positivity
  set M : ℝ := max 3 (max (32 / c1 ^ 2) (max (4 / c1) (max (4 / c2) (16 / ν)))) with hMdef
  refine ⟨Nat.ceil M, ?_, ?_⟩
  · have h1 : (3 : ℝ) ≤ M := le_max_left _ _
    have h2 : M ≤ ((Nat.ceil M : ℕ) : ℝ) := Nat.le_ceil M
    exact_mod_cast le_trans h1 h2
  · intro n hn
    have hM : M ≤ (n : ℝ) := (Nat.ceil_le).mp hn
    have hnA : 32 / c1 ^ 2 ≤ (n : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
    have hnB : 4 / c1 ≤ (n : ℝ) :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hM
    have hnC : 4 / c2 ≤ (n : ℝ) :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        (le_trans (le_max_right _ _) hM)
    have hnD : 16 / ν ≤ (n : ℝ) :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        (le_trans (le_max_right _ _) hM)
    have hn3 : 3 ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hM
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : (1 : ℕ) ≤ n := by omega
      exact_mod_cast this
    intro V instF instD hVn G hG2 hExp hdeg
    -- the degree deviation estimate
    have hBadDeg : (coinLaw (V × V)).chance (fun a =>
        ∃ v : V, η * ((finsetDeg G v : ℝ) / 2)
          < |(dOut (orientCoin G a) v : ℝ) - (finsetDeg G v : ℝ) / 2|)
        ≤ 2 * (n : ℝ) * Real.exp (-(c1 * n)) := by
      calc (coinLaw (V × V)).chance (fun a =>
            ∃ v : V, η * ((finsetDeg G v : ℝ) / 2)
              < |(dOut (orientCoin G a) v : ℝ) - (finsetDeg G v : ℝ) / 2|)
          ≤ ∑ v : V, (coinLaw (V × V)).chance (fun a =>
              η * ((finsetDeg G v : ℝ) / 2)
                < |(dOut (orientCoin G a) v : ℝ) - (finsetDeg G v : ℝ) / 2|) :=
        chance_exists_univ _ _
        _ ≤ ∑ v : V, 2 * Real.exp (-(c1 * n)) := by
          refine Finset.sum_le_sum (fun v _ => ?_)
          have hd0 : 0 < finsetDeg G v := by
            have := hdeg v
            have : (0 : ℝ) < α * (n : ℝ) := mul_pos hα (by exact_mod_cast (show (0:ℕ) < n by omega))
            exact_mod_cast (by linarith : (0 : ℝ) < (finsetDeg G v : ℝ))
          refine le_trans (chance_degDev G hG2 η hη v hd0) ?_
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          have h1 : α * (n : ℝ) ≤ (finsetDeg G v : ℝ) := hdeg v
          have h2 : (0 : ℝ) ≤ η ^ 2 := by positivity
          have h3 : (0 : ℝ) ≤ η ^ 2 * ((finsetDeg G v : ℝ) - α * (n : ℝ)) :=
            mul_nonneg h2 (sub_nonneg.mpr h1)
          dsimp [c1]
          nlinarith
        _ = (Fintype.card V : ℝ) * (2 * Real.exp (-(c1 * n))) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        _ = 2 * (n : ℝ) * Real.exp (-(c1 * n)) := by rw [hVn]; ring
    -- the expansion failure estimate
    have hBadExp : (coinLaw (V × V)).chance (fun a =>
        ¬ IsRobustOutExpander (ν / 4) τ (orientCoin G a))
        ≤ ((2 : ℝ) ^ (Fintype.card V)) ^ 2
          * Real.exp (-(ν ^ 3 * (Fintype.card V : ℝ) ^ 2 / 512)) := by
      have hEq : ∀ a : V × V → Bool, (¬ IsRobustOutExpander (ν / 4) τ (orientCoin G a))
          ↔ (∃ S : Finset V, (τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ)
              ∧ (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ)
              ∧ ((robustOutNbrs (ν / 4) (orientCoin G a) S).card : ℝ)
                < (S.card : ℝ) + (ν / 4) * (Fintype.card V : ℝ))) := by
        intro a
        constructor
        · intro h
          have h1 : ¬ IsRobustOutExpander (ν / 4) τ (orientCoin G a) := h
          have h6 : ¬ (∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) →
              (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
              (S.card : ℝ) + (ν / 4) * (Fintype.card V : ℝ)
                ≤ ((robustOutNbrs (ν / 4) (orientCoin G a) S).card : ℝ)) := by
            intro hall
            exact h1 ⟨hν4, hτ1, hall⟩
          push_neg at h6
          obtain ⟨S, hS1, hS2, hS3⟩ := h6
          exact ⟨S, hS1, hS2, hS3⟩
        · rintro ⟨S, hS1, hS2, hS3⟩ hexp
          have h4 := hexp.2.2 S hS1 hS2
          linarith
      rw [chance_congr (coinLaw (V × V)) hEq]
      calc (coinLaw (V × V)).chance (fun a => ∃ S : Finset V,
              (τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ)
                ∧ (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ)
                ∧ ((robustOutNbrs (ν / 4) (orientCoin G a) S).card : ℝ)
                  < (S.card : ℝ) + (ν / 4) * (Fintype.card V : ℝ)))
          ≤ ∑ S : Finset V, (coinLaw (V × V)).chance (fun a =>
              (τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ)
                ∧ (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ)
                ∧ ((robustOutNbrs (ν / 4) (orientCoin G a) S).card : ℝ)
                  < (S.card : ℝ) + (ν / 4) * (Fintype.card V : ℝ))) :=
        chance_exists_univ _ _
        _ ≤ ∑ S : Finset V, ((2 : ℝ) ^ (Fintype.card V)
            * Real.exp (-(ν ^ 3 * (Fintype.card V : ℝ) ^ 2 / 512))) := by
          refine Finset.sum_le_sum (fun S _ => ?_)
          by_cases hS : τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ)
              ∧ (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ)
          · have h1 : (coinLaw (V × V)).chance (fun a => (τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ)
                ∧ (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ)
                ∧ ((robustOutNbrs (ν / 4) (orientCoin G a) S).card : ℝ)
                  < (S.card : ℝ) + (ν / 4) * (Fintype.card V : ℝ)))
              ≤ (coinLaw (V × V)).chance (fun a =>
                  ((robustOutNbrs (ν / 4) (orientCoin G a) S).card : ℝ)
                    < (S.card : ℝ) + ν * (Fintype.card V : ℝ) / 4) :=
              FiniteLaw.chance_mono _ (fun a ha => by
                have h2 : (ν / 4) * (Fintype.card V : ℝ)
                    = ν * (Fintype.card V : ℝ) / 4 := by ring
                rw [h2] at ha
                exact ha.2.2)
            refine le_trans h1 ?_
            refine chance_expFail G hG2 hν hExp S hS.1 hS.2 ?_
            rw [hVn]
            have h1 : (8 : ℝ) / ν ≤ 16 / ν :=
              div_le_div_of_nonneg_right (by norm_num) hν.le
            linarith
          · have h1 : (coinLaw (V × V)).chance (fun a => (τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ)
                ∧ (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ)
                ∧ ((robustOutNbrs (ν / 4) (orientCoin G a) S).card : ℝ)
                  < (S.card : ℝ) + (ν / 4) * (Fintype.card V : ℝ)))
              ≤ (coinLaw (V × V)).chance (fun _ => False) :=
              FiniteLaw.chance_mono _ (fun a ha => absurd ⟨ha.1, ha.2.1⟩ hS)
            have h2 : (coinLaw (V × V)).chance (fun _ => False) = 0 := by
              simp [FiniteLaw.chance, FiniteLaw.mean]
            rw [h2] at h1
            exact le_trans h1 (by positivity)
        _ = (Fintype.card (Finset V) : ℝ) * ((2 : ℝ) ^ (Fintype.card V)
            * Real.exp (-(ν ^ 3 * (Fintype.card V : ℝ) ^ 2 / 512))) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        _ = ((2 : ℝ) ^ (Fintype.card V)) ^ 2
            * Real.exp (-(ν ^ 3 * (Fintype.card V : ℝ) ^ 2 / 512)) := by
          rw [Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat, sq]
          ring
    -- numerics
    have hnum1 : 2 * (n : ℝ) * Real.exp (-(c1 * n)) ≤ 1 / 3 := by
      have h1 : (2 : ℝ) * (n : ℝ) ≤ Real.exp (c1 * (n : ℝ) / 2) := two_mul_le_exp hc1pos hnA
      have h4 : (4 : ℝ) ≤ c1 * (n : ℝ) := by
        have h3 : 4 / c1 ≤ (n : ℝ) := hnB
        rw [div_le_iff₀ hc1pos] at h3
        nlinarith
      calc (2 : ℝ) * (n : ℝ) * Real.exp (-(c1 * (n : ℝ)))
          ≤ Real.exp (c1 * (n : ℝ) / 2) * Real.exp (-(c1 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Real.exp (c1 * (n : ℝ) / 2 - c1 * (n : ℝ)) := by
            have h5 : c1 * (n : ℝ) / 2 - c1 * (n : ℝ)
                = c1 * (n : ℝ) / 2 + -(c1 * (n : ℝ)) := by ring
            rw [h5, Real.exp_add]
        _ = Real.exp (-(c1 * (n : ℝ) / 2)) := by congr 1; ring
        _ ≤ 1 / (1 + c1 * (n : ℝ) / 2) := by
            apply exp_neg_le_div
            positivity
        _ ≤ 1 / 3 := by
            apply (div_le_div_iff₀ (by
              have h5 : (0 : ℝ) ≤ c1 * (n : ℝ) := mul_nonneg hc1pos.le (by positivity)
              linarith) (by norm_num : (0:ℝ) < 3)).mpr
            linarith
    have hnum2 : ((2 : ℝ) ^ (Fintype.card V)) ^ 2
        * Real.exp (-(ν ^ 3 * (Fintype.card V : ℝ) ^ 2 / 512)) ≤ 1 / 3 := by
      have h4 : (4 : ℝ) ≤ c2 * (n : ℝ) := by
        have h3 : 4 / c2 ≤ (n : ℝ) := hnC
        rw [div_le_iff₀ hc2pos] at h3
        nlinarith
      have h5 : ((2 : ℝ) ^ (Fintype.card V)) ^ 2 = ((4 : ℝ) ^ (Fintype.card V)) := by
        rw [show ((4 : ℝ)) = ((2 : ℝ)) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
        congr 1
        ring
      have h6 : ((4 : ℝ) ^ (Fintype.card V)) ≤ Real.exp (2 * (Fintype.card V : ℝ)) :=
        four_pow_le_exp
      have h7 : (4 : ℝ) * (n : ℝ) ≤ c2 * (n : ℝ) ^ 2 := by
        nlinarith [mul_nonneg (show (0:ℝ) ≤ (n:ℝ) by linarith)
          (show (0:ℝ) ≤ c2 * (n : ℝ) - 4 by linarith)]
      calc ((2 : ℝ) ^ (Fintype.card V)) ^ 2
            * Real.exp (-(ν ^ 3 * (Fintype.card V : ℝ) ^ 2 / 512))
          = ((4 : ℝ) ^ (Fintype.card V))
              * Real.exp (-(ν ^ 3 * (Fintype.card V : ℝ) ^ 2 / 512)) := by rw [h5]
        _ ≤ Real.exp (2 * (Fintype.card V : ℝ))
              * Real.exp (-(ν ^ 3 * (Fintype.card V : ℝ) ^ 2 / 512)) :=
              mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
        _ = Real.exp (2 * (Fintype.card V : ℝ)
              - ν ^ 3 * (Fintype.card V : ℝ) ^ 2 / 512) := by
            have h8 : 2 * (Fintype.card V : ℝ) - ν ^ 3 * (Fintype.card V : ℝ) ^ 2 / 512
                = 2 * (Fintype.card V : ℝ)
                    + -(ν ^ 3 * (Fintype.card V : ℝ) ^ 2 / 512) := by ring
            rw [h8, Real.exp_add]
        _ ≤ Real.exp (-(2 * (Fintype.card V : ℝ))) := by
            apply Real.exp_le_exp.mpr
            rw [hVn]
            dsimp [c2] at h7
            nlinarith
        _ ≤ 1 / (1 + 2 * (Fintype.card V : ℝ)) := by
            have h8 := exp_neg_le_div (show (0 : ℝ) ≤ 2 * (Fintype.card V : ℝ) by positivity)
            simpa using h8
        _ ≤ 1 / 3 := by
            apply (div_le_div_iff₀ (by
              have h10 : (0 : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by positivity
              linarith) (by norm_num : (0:ℝ) < 3)).mpr
            have h9 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by rw [hVn]; exact hn1
            linarith
    -- combine
    have hcomb : (coinLaw (V × V)).chance (fun a =>
        (∃ v : V, η * ((finsetDeg G v : ℝ) / 2)
            < |(dOut (orientCoin G a) v : ℝ) - (finsetDeg G v : ℝ) / 2|)
          ∨ ¬ IsRobustOutExpander (ν / 4) τ (orientCoin G a)) < 1 := by
      calc (coinLaw (V × V)).chance (fun a =>
            (∃ v : V, η * ((finsetDeg G v : ℝ) / 2)
              < |(dOut (orientCoin G a) v : ℝ) - (finsetDeg G v : ℝ) / 2|)
              ∨ ¬ IsRobustOutExpander (ν / 4) τ (orientCoin G a))
          ≤ (coinLaw (V × V)).chance (fun a =>
              ∃ v : V, η * ((finsetDeg G v : ℝ) / 2)
                < |(dOut (orientCoin G a) v : ℝ) - (finsetDeg G v : ℝ) / 2|)
            + (coinLaw (V × V)).chance (fun a =>
                ¬ IsRobustOutExpander (ν / 4) τ (orientCoin G a)) :=
        FiniteLaw.chance_or_le _ _ _
        _ ≤ 2 * (n : ℝ) * Real.exp (-(c1 * n))
            + ((2 : ℝ) ^ (Fintype.card V)) ^ 2
              * Real.exp (-(ν ^ 3 * (Fintype.card V : ℝ) ^ 2 / 512)) :=
          add_le_add hBadDeg hBadExp
        _ ≤ 1 / 3 + 1 / 3 := add_le_add hnum1 hnum2
        _ < 1 := by norm_num
    have hpos : 0 < (coinLaw (V × V)).chance (fun a =>
        ¬ ((∃ v : V, η * ((finsetDeg G v : ℝ) / 2)
              < |(dOut (orientCoin G a) v : ℝ) - (finsetDeg G v : ℝ) / 2|)
            ∨ ¬ IsRobustOutExpander (ν / 4) τ (orientCoin G a))) := by
      have h := chance_add_compl (coinLaw (V × V)) (fun a =>
        (∃ v : V, η * ((finsetDeg G v : ℝ) / 2)
            < |(dOut (orientCoin G a) v : ℝ) - (finsetDeg G v : ℝ) / 2|)
          ∨ ¬ IsRobustOutExpander (ν / 4) τ (orientCoin G a))
      linarith
    obtain ⟨a, -, hgood⟩ := FiniteLaw.exists_of_chance_pos _ _ hpos
    refine ⟨orientCoin G a, orientCoin_isOrientation G a, ?_, ?_, ?_⟩
    · have h1 : ¬ ¬ IsRobustOutExpander (ν / 4) τ (orientCoin G a) := by
        intro h
        exact hgood (Or.inr h)
      exact not_not.mp h1
    · intro v
      by_contra hcon
      exact hgood (Or.inl ⟨v, by push_neg at hcon; exact hcon⟩)
    · intro v
      have h1 := dOut_add_dIn G hG2 a v
      have h2 : η * ((finsetDeg G v : ℝ) / 2)
          ≥ |(dOut (orientCoin G a) v : ℝ) - (finsetDeg G v : ℝ) / 2| := by
        by_contra hcon
        exact hgood (Or.inl ⟨v, by push_neg at hcon; exact hcon⟩)
      have h3 : |(dIn (orientCoin G a) v : ℝ) - (finsetDeg G v : ℝ) / 2|
          = |(dOut (orientCoin G a) v : ℝ) - (finsetDeg G v : ℝ) / 2| := by
        rw [abs_sub_comm]
        congr 1
        linarith
      rw [h3]
      exact h2

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L31.Main
