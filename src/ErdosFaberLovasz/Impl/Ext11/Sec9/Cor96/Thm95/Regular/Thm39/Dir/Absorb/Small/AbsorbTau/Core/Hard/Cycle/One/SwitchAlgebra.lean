import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardCycleAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.Antipodal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Permutation-Graph & Switch Algebra (`EFL_CORE_HARD_CYCLE_ONE`)

Provides the algebraic layer for `C_4` and `K_{3,3}` switches between spanning
1-factors represented as permutations `σ : Equiv.Perm V`:
- `permGraph σ` and its equivalence with `IsDirHamiltonCycle` when `σ` is a single cycle;
- `c4_swap_left` (`C_4` switch) and `k33_swap_left` (`K_{3,3}` switch);
- `sameCycle_swap_merge` (multiplying on the left by `swap x y` when `x, y` lie in
  different cycles merges their cycles and preserves all existing `SameCycle` pairs);
- `greedy_antipodal_c4_merge` (iterated greedy `C_4` merging over a set of antipodal slots).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.SwitchAlgebra

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.Antipodal

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The directed 1-factor (spanning functional digraph) associated to a permutation `σ`. -/
def permGraph (σ : Equiv.Perm V) : Finset (V × V) :=
  Finset.univ.image (fun x => (x, σ x))

lemma mem_permGraph (σ : Equiv.Perm V) (u v : V) :
    (u, v) ∈ permGraph σ ↔ σ u = v := by
  simp only [permGraph, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨x, rfl, rfl⟩; rfl
  · intro h; exact ⟨u, rfl, h⟩

lemma permGraph_disjoint_iff (σ τ : Equiv.Perm V) :
    Disjoint (permGraph σ) (permGraph τ) ↔ ∀ x : V, σ x ≠ τ x := by
  rw [Finset.disjoint_left]
  constructor
  · intro h x hEq
    exact h ((mem_permGraph σ x (σ x)).mpr rfl) ((mem_permGraph τ x (σ x)).mpr hEq.symm)
  · intro h p hp1 hp2
    rcases p with ⟨u, v⟩
    rw [mem_permGraph] at hp1 hp2
    exact h u (hp1.trans hp2.symm)

lemma permGraph_dOut (σ : Equiv.Perm V) (u : V) :
    dOut (permGraph σ) u = 1 := by
  unfold dOut
  have h : (permGraph σ).filter (fun a => a.1 = u) = {(u, σ u)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, mem_permGraph, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, rfl⟩; exact ⟨rfl, hxy.symm⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  rw [h, Finset.card_singleton]

lemma permGraph_dIn (σ : Equiv.Perm V) (v : V) :
    dIn (permGraph σ) v = 1 := by
  unfold dIn
  have h : (permGraph σ).filter (fun a => a.2 = v) = {(σ.symm v, v)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, mem_permGraph, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, rfl⟩
      exact ⟨by rw [← hxy, Equiv.symm_apply_apply], rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨Equiv.apply_symm_apply σ _, rfl⟩
  rw [h, Finset.card_singleton]

/-- If `σ` is a single cycle on `V` (`∀ x y, σ.SameCycle x y`) and `3 ≤ Fintype.card V`,
then `permGraph σ` is a directed Hamilton cycle in any `D ⊇ permGraph σ`. -/
theorem isDirHamiltonCycle_of_sameCycle {D : Finset (V × V)} (σ : Equiv.Perm V)
    (h3 : 3 ≤ Fintype.card V) (hsub : permGraph σ ⊆ D)
    (hcyc : ∀ x y : V, σ.SameCycle x y) :
    IsDirHamiltonCycle D (permGraph σ) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v0 : V := Classical.arbitrary V
  set n := Fintype.card V with hn_def
  have hn_pos : 0 < n := by omega
  have hsurj : Function.Surjective (fun k : Fin n => (σ ^ k.1) v0) := by
    intro y
    rcases hcyc v0 y with ⟨m, hm⟩
    have hfin : ∃ d : ℕ, 0 < d ∧ (σ ^ d) v0 = v0 := by
      let g : Fin (n + 1) → V := fun i => (σ ^ i.1) v0
      have hnotinj : ¬ Function.Injective g := by
        intro hinj
        have hle := Fintype.card_le_of_injective g hinj
        simp only [Fintype.card_fin] at hle
        omega
      rw [Function.Injective] at hnotinj
      push_neg at hnotinj
      rcases hnotinj with ⟨i, j, hij, hneij⟩
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hlt
      · refine ⟨j.1 - i.1, by omega, ?_⟩
        have h1 : (σ ^ (i.1 + (j.1 - i.1))) v0 = (σ ^ i.1) v0 := by
          rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact hij.symm
        rw [pow_add, Equiv.Perm.mul_apply] at h1
        exact (σ ^ i.1).injective h1
      · exact False.elim (hneij (Fin.ext heq))
      · refine ⟨i.1 - j.1, by omega, ?_⟩
        have h1 : (σ ^ (j.1 + (i.1 - j.1))) v0 = (σ ^ j.1) v0 := by
          rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact hij
        rw [pow_add, Equiv.Perm.mul_apply] at h1
        exact (σ ^ j.1).injective h1
    let d := Nat.find hfin
    have hd_spec : 0 < d ∧ (σ ^ d) v0 = v0 := Nat.find_spec hfin
    have hd_pos : 0 < d := hd_spec.1
    have hd_eq : (σ ^ d) v0 = v0 := hd_spec.2
    have hperiod_zpow : ∀ z : ℤ, (σ ^ (z % (d : ℤ))) v0 = (σ ^ z) v0 := by
      intro z
      have hdiv : z = (d : ℤ) * (z / d) + z % d := (Int.ediv_add_emod z d).symm
      have hzpow_d : ∀ q : ℤ, (σ ^ ((d : ℤ) * q)) v0 = v0 := by
        intro q
        have hd_z : (σ ^ (d : ℤ)) v0 = v0 := by rw [zpow_natCast]; exact hd_eq
        induction q using Int.induction_on with
        | hz => simp
        | hp k ih =>
          rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, hd_z, ih]
        | hn k ih =>
          rw [mul_sub, mul_one, zpow_sub, Equiv.Perm.mul_apply]
          have hinv : (σ ^ (d : ℤ))⁻¹ v0 = v0 := by
            apply (σ ^ (d : ℤ)).injective
            rw [Equiv.Perm.apply_inv_self, hd_z]
          rw [hinv, ih]
      have hstep : (σ ^ (z % (d : ℤ))) ((σ ^ ((d : ℤ) * (z / d))) v0) = (σ ^ (z % (d : ℤ))) v0 := by
        rw [hzpow_d]
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm, ← hdiv] at hstep
      exact hstep.symm
    have hmod_nonneg : 0 ≤ m % (d : ℤ) := Int.emod_nonneg m (by omega)
    have hmod_lt : m % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos m (by omega)
    let r : ℕ := (m % (d : ℤ)).toNat
    have hr_lt_d : r < d := by omega
    have hr_eq : (σ ^ r) v0 = y := by
      have h1 : (r : ℤ) = m % (d : ℤ) := Int.toNat_of_nonneg hmod_nonneg
      rw [← zpow_natCast, h1, hperiod_zpow, hm]
    have hd_le_n : d ≤ n := by
      have hinj_d : Function.Injective (fun k : Fin d => (σ ^ k.1) v0) := by
        intro a b hab
        by_contra hneab
        rcases lt_trichotomy a.1 b.1 with hlt | heq | hlt
        · have hdiff : (σ ^ (b.1 - a.1)) v0 = v0 := by
            have h1 : (σ ^ (a.1 + (b.1 - a.1))) v0 = (σ ^ a.1) v0 := by
              rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact hab.symm
            rw [pow_add, Equiv.Perm.mul_apply] at h1
            exact (σ ^ a.1).injective h1
          exact Nat.find_min hfin (show b.1 - a.1 < d by omega) ⟨by omega, hdiff⟩
        · exact hneab (Fin.ext heq)
        · have hdiff : (σ ^ (a.1 - b.1)) v0 = v0 := by
            have h1 : (σ ^ (b.1 + (a.1 - b.1))) v0 = (σ ^ b.1) v0 := by
              rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact hab
            rw [pow_add, Equiv.Perm.mul_apply] at h1
            exact (σ ^ b.1).injective h1
          exact Nat.find_min hfin (show a.1 - b.1 < d by omega) ⟨by omega, hdiff⟩
      have hle := Fintype.card_le_of_injective _ hinj_d
      simpa only [Fintype.card_fin] using hle
    exact ⟨⟨r, by omega⟩, hr_eq⟩
  have hbij : Function.Bijective (fun k : Fin n => (σ ^ k.1) v0) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, by simp [hn_def]⟩
  let f : Fin n ≃ V := Equiv.ofBijective (fun k : Fin n => (σ ^ k.1) v0) hbij
  have hpow_n : (σ ^ n) v0 = v0 := by
    obtain ⟨j, hj⟩ := f.surjective ((σ ^ n) v0)
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, hn_pos⟩ := Fin.ext hj0
      rw [hj_eq] at hj
      simpa [f] using hj.symm
    · have h1 : (σ ^ (n - 1)) v0 = (σ ^ (j.1 - 1)) v0 := by
        apply σ.injective
        have hL : σ ((σ ^ (n - 1)) v0) = (σ ^ n) v0 := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hn_pos]
        have hR : σ ((σ ^ (j.1 - 1)) v0) = (σ ^ j.1) v0 := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hL, hR]
        exact hj.symm
      have heq : (⟨n - 1, by omega⟩ : Fin n) = ⟨j.1 - 1, by omega⟩ := f.injective h1
      have hval : n - 1 = j.1 - 1 := congrArg Fin.val heq
      omega
  have hf_step : ∀ i : Fin n, σ (f i) = f ⟨(i.1 + 1) % n, Nat.mod_lt _ hn_pos⟩ := by
    intro i
    change σ ((σ ^ i.1) v0) = (σ ^ ((i.1 + 1) % n)) v0
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    by_cases hi : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hi]
    · have heq : i.1 + 1 = n := by omega
      rw [heq, Nat.mod_self, pow_zero, hpow_n]; rfl
  refine ⟨h3, hsub, f, ?_⟩
  ext ⟨u, v⟩
  simp only [mem_permGraph, Finset.mem_image, Finset.mem_univ, true_and, dirCycleEdge,
    Prod.mk.injEq]
  constructor
  · intro huv
    refine ⟨f.symm u, Equiv.apply_symm_apply f u, ?_⟩
    rw [← hf_step, Equiv.apply_symm_apply f u, huv]
  · rintro ⟨i, rfl, rfl⟩
    exact hf_step i

private lemma permCongr_one_eq {n : ℕ} (f : Fin n ≃ V) :
    f.permCongr (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x; simp [Equiv.permCongr_apply]

private lemma permCongr_mul_eq {n : ℕ} (f : Fin n ≃ V) (π1 π2 : Equiv.Perm (Fin n)) :
    f.permCongr (π1 * π2) = f.permCongr π1 * f.permCongr π2 := by
  ext x; simp [Equiv.permCongr_apply]

private lemma permCongr_inv_eq {n : ℕ} (f : Fin n ≃ V) (π : Equiv.Perm (Fin n)) :
    f.permCongr π⁻¹ = (f.permCongr π)⁻¹ := by
  apply mul_right_cancel (b := f.permCongr π)
  rw [← permCongr_mul_eq, inv_mul_cancel, inv_mul_cancel, permCongr_one_eq]

private lemma permCongr_swap_eq {n : ℕ} (f : Fin n ≃ V) (a b : Fin n) :
    f.permCongr (Equiv.swap a b) = Equiv.swap (f a) (f b) := by
  ext x
  simp only [Equiv.permCongr_apply]
  by_cases h1 : x = f a
  · subst h1; simp [Equiv.swap_apply_left]
  · by_cases h2 : x = f b
    · subst h2; simp [Equiv.swap_apply_right]
    · have ha : f.symm x ≠ a := fun h => h1 (by rw [← h, Equiv.apply_symm_apply])
      have hb : f.symm x ≠ b := fun h => h2 (by rw [← h, Equiv.apply_symm_apply])
      rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.apply_symm_apply,
          Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma permCongr_zpow_eq {n : ℕ} (f : Fin n ≃ V) (π : Equiv.Perm (Fin n)) (z : ℤ) :
    f.permCongr (π ^ z) = (f.permCongr π) ^ z := by
  induction z using Int.induction_on with
  | hz => simp [permCongr_one_eq]
  | hp k ih => rw [zpow_add, zpow_one, permCongr_mul_eq, ih, zpow_add, zpow_one]
  | hn k ih => rw [zpow_sub, zpow_one, permCongr_mul_eq, permCongr_inv_eq, ih, zpow_sub, zpow_one]

/-- Transporting `Antipodal.antipodal_chord_sameCycle` along `f : Fin n ≃ V`. -/
lemma antipodal_permCongr_sameCycle {n q : ℕ} (hn : 0 < n) (h2q : 2 * q ≤ n)
    (f : Fin n ≃ V) (S : Finset (Fin q)) (hSeven : Even S.card) :
    ∀ x y : V, (f.permCongr (antiInv h2q S * stdCycle n hn)).SameCycle x y := by
  intro x y
  rcases antipodal_chord_sameCycle hn h2q S hSeven (f.symm x) (f.symm y) with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [← permCongr_zpow_eq, Equiv.permCongr_apply, hk, Equiv.apply_symm_apply]

/-- `C_4` switch on two disjoint permutations `σ, τ`: multiplying both on the left
by `Equiv.swap b b'` swaps `{(a, b), (a', b')} ⊆ permGraph σ` with
`{(a, b'), (a', b)} ⊆ permGraph τ`, preserving disjointness and union. -/
theorem c4_swap_left (σ τ : Equiv.Perm V) (a a' b b' : V)
    (hdisj : Disjoint (permGraph σ) (permGraph τ))
    (h1 : σ a = b) (h2 : σ a' = b') (h3 : τ a = b') (h4 : τ a' = b) :
    Disjoint (permGraph (Equiv.swap b b' * σ)) (permGraph (Equiv.swap b b' * τ)) ∧
    permGraph (Equiv.swap b b' * σ) ∪ permGraph (Equiv.swap b b' * τ) =
      permGraph σ ∪ permGraph τ ∧
    (∀ x, x ≠ a → x ≠ a' → (Equiv.swap b b' * σ) x = σ x ∧ (Equiv.swap b b' * τ) x = τ x) := by
  have hne_all : ∀ x, σ x ≠ τ x := (permGraph_disjoint_iff σ τ).mp hdisj
  have hdisj' : Disjoint (permGraph (Equiv.swap b b' * σ)) (permGraph (Equiv.swap b b' * τ)) := by
    rw [permGraph_disjoint_iff]
    intro x hEq
    exact hne_all x ((Equiv.swap b b').injective hEq)
  have hfix : ∀ x, x ≠ a → x ≠ a' →
      (Equiv.swap b b' * σ) x = σ x ∧ (Equiv.swap b b' * τ) x = τ x := by
    intro x hxa hxa'
    have hσb : σ x ≠ b := fun h => hxa (σ.injective (h.trans h1.symm))
    have hσb' : σ x ≠ b' := fun h => hxa' (σ.injective (h.trans h2.symm))
    have hτb' : τ x ≠ b' := fun h => hxa (τ.injective (h.trans h3.symm))
    have hτb : τ x ≠ b := fun h => hxa' (τ.injective (h.trans h4.symm))
    exact ⟨Equiv.swap_apply_of_ne_of_ne hσb hσb', Equiv.swap_apply_of_ne_of_ne hτb hτb'⟩
  have hunion : permGraph (Equiv.swap b b' * σ) ∪ permGraph (Equiv.swap b b' * τ) =
      permGraph σ ∪ permGraph τ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, mem_permGraph, Equiv.Perm.mul_apply]
    by_cases hua : u = a
    · subst hua; rw [h1, h3, Equiv.swap_apply_left, Equiv.swap_apply_right]; tauto
    · by_cases hua' : u = a'
      · subst hua'; rw [h2, h4, Equiv.swap_apply_right, Equiv.swap_apply_left]; tauto
      · rcases hfix u hua hua' with ⟨hL, hR⟩
        simp only [Equiv.Perm.mul_apply] at hL hR
        rw [hL, hR]
  exact ⟨hdisj', hunion, hfix⟩

/-- `K_{3,3}` parity switch on three pairwise disjoint permutations `σ0, σ1, σ2`:
multiplying all three on the left by `Equiv.swap b1 b2` preserves pairwise disjointness,
preserves their 3-way union, and fixes all vertices outside `{a0, a1, a2}`. -/
theorem k33_swap_left (σ0 σ1 σ2 : Equiv.Perm V) (a0 a1 a2 b0 b1 b2 : V)
    (h01 : Disjoint (permGraph σ0) (permGraph σ1))
    (h02 : Disjoint (permGraph σ0) (permGraph σ2))
    (h12 : Disjoint (permGraph σ1) (permGraph σ2))
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2)
    (hσ0 : σ0 a0 = b0 ∧ σ0 a1 = b1 ∧ σ0 a2 = b2)
    (hσ1 : σ1 a0 = b1 ∧ σ1 a1 = b2 ∧ σ1 a2 = b0)
    (hσ2 : σ2 a0 = b2 ∧ σ2 a1 = b0 ∧ σ2 a2 = b1) :
    Disjoint (permGraph (Equiv.swap b1 b2 * σ0)) (permGraph (Equiv.swap b1 b2 * σ1)) ∧
    Disjoint (permGraph (Equiv.swap b1 b2 * σ0)) (permGraph (Equiv.swap b1 b2 * σ2)) ∧
    Disjoint (permGraph (Equiv.swap b1 b2 * σ1)) (permGraph (Equiv.swap b1 b2 * σ2)) ∧
    permGraph (Equiv.swap b1 b2 * σ0) ∪ permGraph (Equiv.swap b1 b2 * σ1) ∪
        permGraph (Equiv.swap b1 b2 * σ2) =
      permGraph σ0 ∪ permGraph σ1 ∪ permGraph σ2 := by
  have hd01 : Disjoint (permGraph (Equiv.swap b1 b2 * σ0)) (permGraph (Equiv.swap b1 b2 * σ1)) := by
    rw [permGraph_disjoint_iff]; intro x h
    exact (permGraph_disjoint_iff _ _).mp h01 x ((Equiv.swap b1 b2).injective h)
  have hd02 : Disjoint (permGraph (Equiv.swap b1 b2 * σ0)) (permGraph (Equiv.swap b1 b2 * σ2)) := by
    rw [permGraph_disjoint_iff]; intro x h
    exact (permGraph_disjoint_iff _ _).mp h02 x ((Equiv.swap b1 b2).injective h)
  have hd12 : Disjoint (permGraph (Equiv.swap b1 b2 * σ1)) (permGraph (Equiv.swap b1 b2 * σ2)) := by
    rw [permGraph_disjoint_iff]; intro x h
    exact (permGraph_disjoint_iff _ _).mp h12 x ((Equiv.swap b1 b2).injective h)
  have hunion : permGraph (Equiv.swap b1 b2 * σ0) ∪ permGraph (Equiv.swap b1 b2 * σ1) ∪
      permGraph (Equiv.swap b1 b2 * σ2) =
      permGraph σ0 ∪ permGraph σ1 ∪ permGraph σ2 := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, mem_permGraph, Equiv.Perm.mul_apply]
    by_cases hu0 : u = a0
    · subst hu0
      rw [hσ0.1, hσ1.1, hσ2.1, Equiv.swap_apply_of_ne_of_ne hb01 hb02,
          Equiv.swap_apply_left, Equiv.swap_apply_right]
      tauto
    · by_cases hu1 : u = a1
      · subst hu1
        rw [hσ0.2.1, hσ1.2.1, hσ2.2.1, Equiv.swap_apply_left, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hb01 hb02]
        tauto
      · by_cases hu2 : u = a2
        · subst hu2
          rw [hσ0.2.2, hσ1.2.2, hσ2.2.2, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hb01 hb02, Equiv.swap_apply_left]
          tauto
        · have h0b1 : σ0 u ≠ b1 := fun h => hu1 (σ0.injective (h.trans hσ0.2.1.symm))
          have h0b2 : σ0 u ≠ b2 := fun h => hu2 (σ0.injective (h.trans hσ0.2.2.symm))
          have h1b1 : σ1 u ≠ b1 := fun h => hu0 (σ1.injective (h.trans hσ1.1.symm))
          have h1b2 : σ1 u ≠ b2 := fun h => hu1 (σ1.injective (h.trans hσ1.2.1.symm))
          have h2b1 : σ2 u ≠ b1 := fun h => hu2 (σ2.injective (h.trans hσ2.2.2.symm))
          have h2b2 : σ2 u ≠ b2 := fun h => hu0 (σ2.injective (h.trans hσ2.1.symm))
          rw [Equiv.swap_apply_of_ne_of_ne h0b1 h0b2,
              Equiv.swap_apply_of_ne_of_ne h1b1 h1b2,
              Equiv.swap_apply_of_ne_of_ne h2b1 h2b2]
  exact ⟨hd01, hd02, hd12, hunion⟩

/-- Helper: every `z` in `σ`'s cycle of `a` is reached by a minimal non-negative power of `σ`. -/
private lemma exists_min_pow_of_sameCycle (σ : Equiv.Perm V) {a z : V}
    (h : σ.SameCycle a z) :
    ∃ k : ℕ, (σ ^ k) a = z ∧ ∀ j < k, (σ ^ j) a ≠ z := by
  have hex : ∃ k : ℕ, (σ ^ k) a = z := by
    rcases h with ⟨m, hm⟩
    have hord : 0 < orderOf σ := orderOf_pos σ
    refine ⟨(m % (orderOf σ : ℤ)).toNat, ?_⟩
    have h1 : ((m % (orderOf σ : ℤ)).toNat : ℤ) = m % (orderOf σ : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
    rw [← zpow_natCast, h1]
    have hdiv : m = (orderOf σ : ℤ) * (m / orderOf σ) + m % orderOf σ :=
      (Int.ediv_add_emod m (orderOf σ)).symm
    have hpow : σ ^ ((orderOf σ : ℤ) * (m / orderOf σ)) = 1 := by
      rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    conv_rhs => rw [← hm, hdiv, zpow_add, hpow, one_mul]
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩

/-- Core cycle-merging lemma: if `x` and `y` lie in DIFFERENT cycles of `σ`, then
multiplying `σ` on the left by `Equiv.swap x y` puts `x` and `y` into the SAME cycle
and preserves `SameCycle` for all pairs `(u, v)`. -/
theorem sameCycle_swap_merge (σ : Equiv.Perm V) {x y : V}
    (hdiff : ¬ σ.SameCycle x y) :
    (Equiv.swap x y * σ).SameCycle x y ∧
    ∀ u v : V, σ.SameCycle u v → (Equiv.swap x y * σ).SameCycle u v := by
  set τ := Equiv.swap x y * σ
  have hwalk : ∀ (a : V) (ha : σ.SameCycle x a), τ.SameCycle x a := by
    intro a ha
    rcases exists_min_pow_of_sameCycle σ ha with ⟨k, hk, hmin⟩
    have hpow : ∀ j ≤ k, (τ ^ j) x = (σ ^ j) x := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), pow_succ', Equiv.Perm.mul_apply]
        change Equiv.swap x y (σ ((σ ^ j) x)) = σ ((σ ^ j) x)
        have hne_y : σ ((σ ^ j) x) ≠ y := by
          intro hy; apply hdiff
          exact ⟨(j + 1 : ℕ), by rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, hy]⟩
        have hne_x : σ ((σ ^ j) x) ≠ x := by
          intro hx
          have h1 : (σ ^ (j + 1)) x = x := by rw [pow_succ', Equiv.Perm.mul_apply, hx]
          have h2 : (σ ^ (k - (j + 1))) x = a := by
            calc (σ ^ (k - (j + 1))) x
                = (σ ^ (k - (j + 1))) ((σ ^ (j + 1)) x) := by rw [h1]
              _ = (σ ^ (k - (j + 1) + (j + 1))) x := by rw [← Equiv.Perm.mul_apply, ← pow_add]
              _ = (σ ^ k) x := by rw [Nat.sub_add_cancel hj]
              _ = a := hk
          exact hmin (k - (j + 1)) (by omega) h2
        exact Equiv.swap_apply_of_ne_of_ne hne_x hne_y
    refine ⟨k, ?_⟩
    rw [zpow_natCast, hpow k le_rfl, hk]
  have hxy : τ.SameCycle x y := by
    have hex : ∃ d : ℕ, 0 < d ∧ (σ ^ d) x = x :=
      ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; rfl⟩
    let d := Nat.find hex
    have hd_pos : 0 < d := (Nat.find_spec hex).1
    have hd_eq : (σ ^ d) x = x := (Nat.find_spec hex).2
    have hprev : (τ ^ (d - 1)) x = (σ ^ (d - 1)) x := by
      have hpow : ∀ j ≤ d - 1, (τ ^ j) x = (σ ^ j) x := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), pow_succ', Equiv.Perm.mul_apply]
          change Equiv.swap x y (σ ((σ ^ j) x)) = σ ((σ ^ j) x)
          have hne_y : σ ((σ ^ j) x) ≠ y := by
            intro hy; apply hdiff
            exact ⟨(j + 1 : ℕ), by rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, hy]⟩
          have hne_x : σ ((σ ^ j) x) ≠ x := by
            intro hx
            have h1 : (σ ^ (j + 1)) x = x := by rw [pow_succ', Equiv.Perm.mul_apply, hx]
            exact Nat.find_min hex (show j + 1 < d by omega) ⟨by omega, h1⟩
          exact Equiv.swap_apply_of_ne_of_ne hne_x hne_y
      exact hpow (d - 1) le_rfl
    refine ⟨d, ?_⟩
    rw [zpow_natCast, show d = (d - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply, hprev]
    change Equiv.swap x y (σ ((σ ^ (d - 1)) x)) = y
    have hstep : σ ((σ ^ (d - 1)) x) = x := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hd_pos, hd_eq]
    rw [hstep, Equiv.swap_apply_left]
  have hwalk_y : ∀ (a : V) (ha : σ.SameCycle y a), τ.SameCycle y a := by
    have hdiff_symm : ¬ σ.SameCycle y x := fun h => hdiff h.symm
    intro a ha
    rcases exists_min_pow_of_sameCycle σ ha with ⟨k, hk, hmin⟩
    have hpow : ∀ j ≤ k, (τ ^ j) y = (σ ^ j) y := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), pow_succ', Equiv.Perm.mul_apply]
        change Equiv.swap x y (σ ((σ ^ j) y)) = σ ((σ ^ j) y)
        have hne_x : σ ((σ ^ j) y) ≠ x := by
          intro hx; apply hdiff_symm
          exact ⟨(j + 1 : ℕ), by rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, hx]⟩
        have hne_y : σ ((σ ^ j) y) ≠ y := by
          intro hy
          have h1 : (σ ^ (j + 1)) y = y := by rw [pow_succ', Equiv.Perm.mul_apply, hy]
          have h2 : (σ ^ (k - (j + 1))) y = a := by
            calc (σ ^ (k - (j + 1))) y
                = (σ ^ (k - (j + 1))) ((σ ^ (j + 1)) y) := by rw [h1]
              _ = (σ ^ (k - (j + 1) + (j + 1))) y := by rw [← Equiv.Perm.mul_apply, ← pow_add]
              _ = (σ ^ k) y := by rw [Nat.sub_add_cancel hj]
              _ = a := hk
          exact hmin (k - (j + 1)) (by omega) h2
        exact Equiv.swap_apply_of_ne_of_ne hne_x hne_y
    refine ⟨k, ?_⟩
    rw [zpow_natCast, hpow k le_rfl, hk]
  refine ⟨hxy, ?_⟩
  intro u v huv
  by_cases hux : σ.SameCycle x u
  · exact (hwalk u hux).symm.trans (hwalk v (hux.trans huv))
  · by_cases huy : σ.SameCycle y u
    · exact (hwalk_y u huy).symm.trans (hwalk_y v (huy.trans huv))
    · rcases exists_min_pow_of_sameCycle σ huv with ⟨k, hk, _⟩
      have hpow : ∀ j : ℕ, (τ ^ j) u = (σ ^ j) u := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
          change Equiv.swap x y (σ ((σ ^ j) u)) = σ ((σ ^ j) u)
          have hne_x : σ ((σ ^ j) u) ≠ x := by
            intro hx; apply hux
            have : σ.SameCycle u x := ⟨(j + 1 : ℕ), by
              rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, hx]⟩
            exact this.symm
          have hne_y : σ ((σ ^ j) u) ≠ y := by
            intro hy; apply huy
            have : σ.SameCycle u y := ⟨(j + 1 : ℕ), by
              rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, hy]⟩
            exact this.symm
          exact Equiv.swap_apply_of_ne_of_ne hne_x hne_y
      refine ⟨k, ?_⟩
      rw [zpow_natCast, hpow k, hk]

/-- Left-multiplying `σ` and `H` by `f.permCongr (antiInv h2q S)` on a subset `S ⊆ I`
of valid antipodal `C_4` slots between `σ` and `H`: greedy selection merges every
pair `(f i, f (i + q))` for `i ∈ I` into the same cycle of `σ'`, while preserving
all prior `SameCycle` relations, disjointness, and the union `permGraph σ ∪ permGraph H`. -/
theorem greedy_antipodal_c4_merge {n q : ℕ} (hn : 0 < n) (h2q : 2 * q ≤ n)
    (f : Fin n ≃ V) (σ : Equiv.Perm V) (I : Finset (Fin q))
    (hdisj : Disjoint (permGraph σ) (permGraph (f.permCongr (stdCycle n hn))))
    (hslots : ∀ i ∈ I,
      σ (f ((stdCycle n hn).symm ⟨i.1 + q, by omega⟩)) = f ⟨i.1, by omega⟩ ∧
      σ (f ((stdCycle n hn).symm ⟨i.1, by omega⟩)) = f ⟨i.1 + q, by omega⟩) :
    ∃ S : Finset (Fin q), S ⊆ I ∧
      let π := f.permCongr (antiInv h2q S)
      Disjoint (permGraph (π * σ)) (permGraph (π * f.permCongr (stdCycle n hn))) ∧
      permGraph (π * σ) ∪ permGraph (π * f.permCongr (stdCycle n hn)) =
        permGraph σ ∪ permGraph (f.permCongr (stdCycle n hn)) ∧
      (∀ i ∈ I, (π * σ).SameCycle (f ⟨i.1, by omega⟩) (f ⟨i.1 + q, by omega⟩)) ∧
      (∀ u v : V, σ.SameCycle u v → (π * σ).SameCycle u v) ∧
      (∀ x : V, (∀ i ∈ I, x ≠ f ((stdCycle n hn).symm ⟨i.1, by omega⟩) ∧
          x ≠ f ((stdCycle n hn).symm ⟨i.1 + q, by omega⟩)) →
        (π * σ) x = σ x ∧ (π * f.permCongr (stdCycle n hn)) x = (f.permCongr (stdCycle n hn)) x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, ?_⟩
    have hπ : f.permCongr (antiInv h2q (∅ : Finset (Fin q))) = 1 := by
      rw [antiInv_empty h2q, permCongr_one_eq]
    simp [hπ, hdisj]
  | @insert i I hi ih =>
    have hslots_I : ∀ j ∈ I,
        σ (f ((stdCycle n hn).symm ⟨j.1 + q, by omega⟩)) = f ⟨j.1, by omega⟩ ∧
        σ (f ((stdCycle n hn).symm ⟨j.1, by omega⟩)) = f ⟨j.1 + q, by omega⟩ :=
      fun j hj => hslots j (Finset.mem_insert_of_mem hj)
    rcases ih hslots_I with ⟨S, hSI, hdisjS, hunionS, hmergeS, hpresS, hfixS⟩
    set πS := f.permCongr (antiInv h2q S)
    set H0 := f.permCongr (stdCycle n hn)
    set bi := f ⟨i.1, by omega⟩
    set bi' := f ⟨i.1 + q, by omega⟩
    set ai' := f ((stdCycle n hn).symm ⟨i.1, by omega⟩)
    set ai := f ((stdCycle n hn).symm ⟨i.1 + q, by omega⟩)
    have hi_not_S : i ∉ S := fun h => hi (hSI h)
    have hai_ne_I : ∀ j ∈ I, ai ≠ f ((stdCycle n hn).symm ⟨j.1, by omega⟩) ∧
        ai ≠ f ((stdCycle n hn).symm ⟨j.1 + q, by omega⟩) := by
      intro j hj
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      constructor
      · intro h
        have h1 := (stdCycle n hn).symm.injective (f.injective h)
        have h2 : i.1 + q = j.1 := congrArg (Fin.val (n := n)) h1
        omega
      · intro h
        have h1 := (stdCycle n hn).symm.injective (f.injective h)
        have h2 : i.1 + q = j.1 + q := congrArg (Fin.val (n := n)) h1
        exact hij (Fin.ext (by omega))
    have hai'_ne_I : ∀ j ∈ I, ai' ≠ f ((stdCycle n hn).symm ⟨j.1, by omega⟩) ∧
        ai' ≠ f ((stdCycle n hn).symm ⟨j.1 + q, by omega⟩) := by
      intro j hj
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      constructor
      · intro h
        have h1 := (stdCycle n hn).symm.injective (f.injective h)
        have h2 : i.1 = j.1 := congrArg (Fin.val (n := n)) h1
        exact hij (Fin.ext h2)
      · intro h
        have h1 := (stdCycle n hn).symm.injective (f.injective h)
        have h2 : i.1 = j.1 + q := congrArg (Fin.val (n := n)) h1
        omega
    by_cases hsame : (πS * σ).SameCycle bi bi'
    · refine ⟨S, hSI.trans (Finset.subset_insert i I), hdisjS, hunionS, ?_, hpresS, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjI
        · exact hsame
        · exact hmergeS j hjI
      · intro x hx
        exact hfixS x (fun j hj => hx j (Finset.mem_insert_of_mem hj))
    · refine ⟨insert i S, Finset.insert_subset_insert i hSI, ?_⟩
      have hπ_ins : f.permCongr (antiInv h2q (insert i S)) = Equiv.swap bi bi' * πS := by
        rw [antiInv_insert h2q hi_not_S, permCongr_mul_eq, permCongr_swap_eq]
      dsimp only
      rw [hπ_ins, mul_assoc, mul_assoc]
      have hslot_i := hslots i (Finset.mem_insert_self i I)
      have hσS_ai : (πS * σ) ai = bi := by rw [(hfixS ai hai_ne_I).1]; exact hslot_i.1
      have hσS_ai' : (πS * σ) ai' = bi' := by rw [(hfixS ai' hai'_ne_I).1]; exact hslot_i.2
      have hHS_ai : (πS * H0) ai = bi' := by
        rw [(hfixS ai hai_ne_I).2]
        simp [H0, ai, bi', Equiv.permCongr_apply]
      have hHS_ai' : (πS * H0) ai' = bi := by
        rw [(hfixS ai' hai'_ne_I).2]
        simp [H0, ai', bi, Equiv.permCongr_apply]
      rcases c4_swap_left (πS * σ) (πS * H0) ai ai' bi bi' hdisjS
          hσS_ai hσS_ai' hHS_ai hHS_ai' with ⟨hdisj', hunion', hfix'⟩
      rcases sameCycle_swap_merge (πS * σ) hsame with ⟨hmerge_i, hpres_i⟩
      refine ⟨hdisj', hunion'.trans hunionS, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjI
        · exact hmerge_i
        · exact hpres_i _ _ (hmergeS j hjI)
      · intro u v huv
        exact hpres_i u v (hpresS u v huv)
      · intro x hx
        have hxi := hx i (Finset.mem_insert_self i I)
        have h1 := hfix' x hxi.2 hxi.1
        have h2 := hfixS x (fun j hj => hx j (Finset.mem_insert_of_mem hj))
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.SwitchAlgebra
