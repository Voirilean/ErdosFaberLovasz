import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5

/-!
# Edge-disjoint cycle colorings for permutations with orbits of length at least 3

Given a permutation `σ : Equiv.Perm (Fin k)` whose orbits all have cardinality at least 3
and a positive integer `q`, we construct `q^2` colorings `f : Fin q × Fin q → Fin k → Fin q`
such that for every `j : Fin k`, the pair map `(a, b) ↦ (f (a, b) j, f (a, b) (σ j))`
is injective. This yields `q^2` pairwise edge-disjoint slices per 1-factor `G_fac t`
without needing Lemma 4.4.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.CycleColor

open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5

section OrbitHelpers

variable {k : ℕ} (σ : Equiv.Perm (Fin k))

lemma mem_permOrbit_self (j : Fin k) : j ∈ permOrbit σ j := by
  classical
  simp [permOrbit]
  exact ⟨0, by simp⟩

lemma permOrbit_nonempty (j : Fin k) : (permOrbit σ j).Nonempty :=
  ⟨j, mem_permOrbit_self σ j⟩

lemma mem_permOrbit_apply {i j : Fin k} (h : j ∈ permOrbit σ i) :
    σ j ∈ permOrbit σ i := by
  classical
  simp only [permOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  rcases h with ⟨t, rfl⟩
  refine ⟨t + 1, ?_⟩
  rw [pow_succ']
  rfl

lemma mem_permOrbit_symm {i j : Fin k} (h : j ∈ permOrbit σ i) :
    i ∈ permOrbit σ j := by
  classical
  simp only [permOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  rcases h with ⟨t, rfl⟩
  have hord : 0 < orderOf σ := orderOf_pos σ
  let m := orderOf σ
  refine ⟨(m - t % m) % m, ?_⟩
  have hpow : σ ^ ((m - t % m) % m + t) = 1 := by
    have hdvd : m ∣ ((m - t % m) % m + t) := by
      have h1 : t % m < m := Nat.mod_lt t hord
      have h2 : (m - t % m) % m + t % m ≡ 0 [MOD m] := by
        rw [Nat.ModEq]
        simp only [Nat.mod_add_mod]
        rw [Nat.sub_add_cancel (le_of_lt h1)]
        simp
      have h3 : (m - t % m) % m + t ≡ (m - t % m) % m + t % m [MOD m] :=
        Nat.ModEq.add_left _ (Nat.mod_modEq t m).symm
      exact Nat.dvd_of_mod_eq_zero (h3.trans h2)
    rcases hdvd with ⟨c, hc⟩
    rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
  calc
    (σ ^ ((m - t % m) % m)) ((σ ^ t) i)
        = (σ ^ ((m - t % m) % m) * σ ^ t) i := rfl
    _ = (σ ^ ((m - t % m) % m + t)) i := by rw [← pow_add]
    _ = (1 : Equiv.Perm (Fin k)) i := by rw [hpow]
    _ = i := rfl

lemma mem_permOrbit_trans {a b c : Fin k}
    (hab : b ∈ permOrbit σ a) (hbc : c ∈ permOrbit σ b) :
    c ∈ permOrbit σ a := by
  classical
  simp only [permOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at hab hbc ⊢
  rcases hab with ⟨t1, rfl⟩
  rcases hbc with ⟨t2, rfl⟩
  refine ⟨t2 + t1, ?_⟩
  rw [pow_add]
  rfl

lemma permOrbit_eq_of_mem {i j : Fin k} (h : j ∈ permOrbit σ i) :
    permOrbit σ j = permOrbit σ i := by
  ext x
  constructor
  · intro hx
    exact mem_permOrbit_trans σ h hx
  · intro hx
    exact mem_permOrbit_trans σ (mem_permOrbit_symm σ h) hx

lemma permOrbit_apply_eq (j : Fin k) : permOrbit σ (σ j) = permOrbit σ j :=
  permOrbit_eq_of_mem σ (mem_permOrbit_apply σ (mem_permOrbit_self σ j))

/-- Canonical orbit representative: the minimum element of `permOrbit σ j`. -/
noncomputable def orbitRep (j : Fin k) : Fin k :=
  (permOrbit σ j).min' (permOrbit_nonempty σ j)

lemma orbitRep_mem (j : Fin k) : orbitRep σ j ∈ permOrbit σ j :=
  Finset.min'_mem _ _

lemma orbitRep_apply (j : Fin k) : orbitRep σ (σ j) = orbitRep σ j := by
  simp only [orbitRep, permOrbit_apply_eq]

lemma exists_pow_orbitRep (j : Fin k) : ∃ t : ℕ, (σ ^ t) (orbitRep σ j) = j := by
  classical
  have h : j ∈ permOrbit σ (orbitRep σ j) :=
    mem_permOrbit_symm σ (orbitRep_mem σ j)
  simpa [permOrbit] using h

/-- The unique index `t ∈ [0, |orbit|)` such that `(σ ^ t) (orbitRep σ j) = j`. -/
noncomputable def orbitIdx (j : Fin k) : ℕ := by
  classical
  exact Nat.find (exists_pow_orbitRep σ j)

lemma pow_orbitIdx (j : Fin k) : (σ ^ (orbitIdx σ j)) (orbitRep σ j) = j := by
  classical
  exact Nat.find_spec (exists_pow_orbitRep σ j)

lemma orbitIdx_min {j : Fin k} {t : ℕ} (ht : (σ ^ t) (orbitRep σ j) = j) :
    orbitIdx σ j ≤ t := by
  classical
  exact Nat.find_min' (exists_pow_orbitRep σ j) ht

lemma orbit_pow_injOn (r : Fin k) {a b : ℕ} (ha : a < b)
    (hmin : ∀ t, 0 < t → t ≤ b → (σ ^ t) r ≠ r) :
    (σ ^ a) r ≠ (σ ^ b) r := by
  intro heq
  have h1 : (σ ^ (b - a)) r = r := by
    have hmul : (σ ^ a) ((σ ^ (b - a)) r) = (σ ^ a) r := by
      change (σ ^ a * σ ^ (b - a)) r = (σ ^ a) r
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt ha), heq]
    exact (σ ^ a).injective hmul
  exact hmin (b - a) (by omega) (by omega) h1

/-- Minimal positive period of `r` under `σ`. -/
lemma exists_pos_period (r : Fin k) : ∃ t : ℕ, 0 < t ∧ (σ ^ t) r = r :=
  ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; rfl⟩

noncomputable def orbitPeriod (r : Fin k) : ℕ := by
  classical
  exact Nat.find (exists_pos_period σ r)

lemma orbitPeriod_pos (r : Fin k) : 0 < orbitPeriod σ r := by
  classical
  exact (Nat.find_spec (exists_pos_period σ r)).1

lemma pow_orbitPeriod (r : Fin k) : (σ ^ (orbitPeriod σ r)) r = r := by
  classical
  exact (Nat.find_spec (exists_pos_period σ r)).2

lemma orbitPeriod_min (r : Fin k) {t : ℕ} (ht : 0 < t) (h : (σ ^ t) r = r) :
    orbitPeriod σ r ≤ t := by
  classical
  exact Nat.find_min' (exists_pos_period σ r) ⟨ht, h⟩

lemma pow_mod_orbitPeriod (r : Fin k) (t : ℕ) :
    (σ ^ (t % orbitPeriod σ r)) r = (σ ^ t) r := by
  have hdiv : t = orbitPeriod σ r * (t / orbitPeriod σ r) + t % orbitPeriod σ r :=
    (Nat.div_add_mod t (orbitPeriod σ r)).symm
  conv_rhs => rw [hdiv, add_comm, pow_add]
  change (σ ^ (t % orbitPeriod σ r)) r =
    (σ ^ (t % orbitPeriod σ r)) ((σ ^ (orbitPeriod σ r * (t / orbitPeriod σ r))) r)
  congr 1
  induction (t / orbitPeriod σ r) with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, pow_add]
    change r = (σ ^ (orbitPeriod σ r * n)) ((σ ^ orbitPeriod σ r) r)
    rw [pow_orbitPeriod]
    exact ih

lemma card_permOrbit_eq_orbitPeriod (r : Fin k) :
    (permOrbit σ r).card = orbitPeriod σ r := by
  classical
  have hbij : permOrbit σ r = (Finset.range (orbitPeriod σ r)).image (fun t => (σ ^ t) r) := by
    ext x
    simp only [permOrbit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t % orbitPeriod σ r, Nat.mod_lt t (orbitPeriod_pos σ r), pow_mod_orbitPeriod σ r t⟩
    · rintro ⟨t, _, rfl⟩
      exact ⟨t, rfl⟩
  rw [hbij, Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact orbit_pow_injOn σ r hlt
        (fun t ht1 ht2 heq => absurd (orbitPeriod_min σ r ht1 heq) (by omega)) hab
    · exact orbit_pow_injOn σ r hgt
        (fun t ht1 ht2 heq => absurd (orbitPeriod_min σ r ht1 heq) (by omega)) hab.symm

lemma orbitPeriod_orbitRep (j : Fin k) :
    orbitPeriod σ (orbitRep σ j) = (permOrbit σ j).card := by
  rw [← card_permOrbit_eq_orbitPeriod, permOrbit_eq_of_mem σ (orbitRep_mem σ j)]

lemma orbitIdx_lt (j : Fin k) : orbitIdx σ j < (permOrbit σ j).card := by
  rw [← orbitPeriod_orbitRep]
  have h1 : (σ ^ (orbitIdx σ j % orbitPeriod σ (orbitRep σ j))) (orbitRep σ j) = j := by
    rw [pow_mod_orbitPeriod, pow_orbitIdx]
  have hle := orbitIdx_min σ h1
  have hlt := Nat.mod_lt (orbitIdx σ j) (orbitPeriod_pos σ (orbitRep σ j))
  omega

lemma orbitIdx_apply (j : Fin k) :
    orbitIdx σ (σ j) = (orbitIdx σ j + 1) % (permOrbit σ j).card := by
  set L := (permOrbit σ j).card
  have hL : L = orbitPeriod σ (orbitRep σ j) := (orbitPeriod_orbitRep σ j).symm
  have hLpos : 0 < L := by rw [hL]; exact orbitPeriod_pos σ _
  have hrep : orbitRep σ (σ j) = orbitRep σ j := orbitRep_apply σ j
  have hpow1 : (σ ^ ((orbitIdx σ j + 1) % L)) (orbitRep σ (σ j)) = σ j := by
    rw [hrep, hL, pow_mod_orbitPeriod, pow_succ']
    change σ ((σ ^ orbitIdx σ j) (orbitRep σ j)) = σ j
    rw [pow_orbitIdx]
  have hle : orbitIdx σ (σ j) ≤ (orbitIdx σ j + 1) % L := orbitIdx_min σ hpow1
  have hlt1 : orbitIdx σ (σ j) < L := by
    simpa [L, permOrbit_apply_eq] using orbitIdx_lt σ (σ j)
  have hlt2 : (orbitIdx σ j + 1) % L < L := Nat.mod_lt _ hLpos
  by_contra hne
  have hlt : orbitIdx σ (σ j) < (orbitIdx σ j + 1) % L := lt_of_le_of_ne hle hne
  have heq : (σ ^ orbitIdx σ (σ j)) (orbitRep σ j) =
      (σ ^ ((orbitIdx σ j + 1) % L)) (orbitRep σ j) := by
    rw [← hrep, pow_orbitIdx, hpow1]
  exact orbit_pow_injOn σ (orbitRep σ j) hlt
    (fun t ht1 ht2 h => absurd (orbitPeriod_min σ _ ht1 h) (by omega)) heq

end OrbitHelpers

section Coloring

/-- Color of cluster `j` under color-pair `(a, b) : Fin q × Fin q`. -/
noncomputable def sliceColor {k q : ℕ} (hq : 0 < q) (σ : Equiv.Perm (Fin k))
    (p : Fin q × Fin q) (j : Fin k) : Fin q :=
  let L := (permOrbit σ j).card
  let idx := orbitIdx σ j
  if L % 2 = 0 then
    if idx % 2 = 0 then p.1 else p.2
  else
    if idx = 0 then p.1
    else if idx = 1 then p.2
    else if idx = 2 then ⟨(p.1.1 + p.2.1) % q, Nat.mod_lt _ hq⟩
    else if idx % 2 = 1 then p.1
    else p.2

private lemma fin_add_mod_cancel_left {q : ℕ} {a b₁ b₂ : Fin q}
    (h : (a.1 + b₁.1) % q = (a.1 + b₂.1) % q) : b₁ = b₂ := by
  ext
  have hb₁ := b₁.2
  have hb₂ := b₂.2
  have h1 : (a.1 + b₁.1) % q = if a.1 + b₁.1 < q then a.1 + b₁.1 else a.1 + b₁.1 - q := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have h2 : (a.1 + b₂.1) % q = if a.1 + b₂.1 < q then a.1 + b₂.1 else a.1 + b₂.1 - q := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2] at h
  split_ifs at h <;> omega

private lemma fin_add_mod_cancel_right {q : ℕ} {a₁ a₂ b : Fin q}
    (h : (a₁.1 + b.1) % q = (a₂.1 + b.1) % q) : a₁ = a₂ := by
  apply fin_add_mod_cancel_left (a := b)
  simpa [add_comm] using h

/-- For every `j : Fin k`, the pair `(sliceColor hq σ p j, sliceColor hq σ p (σ j))`
uniquely determines `p : Fin q × Fin q`. -/
theorem sliceColor_pair_injective {k q : ℕ} (hq : 0 < q) (σ : Equiv.Perm (Fin k))
    (hcyc : ∀ j : Fin k, 3 ≤ (permOrbit σ j).card) (j : Fin k) :
    Function.Injective (fun p : Fin q × Fin q =>
      (sliceColor hq σ p j, sliceColor hq σ p (σ j))) := by
  intro p₁ p₂ h
  have h1 : sliceColor hq σ p₁ j = sliceColor hq σ p₂ j := congrArg Prod.fst h
  have h2 : sliceColor hq σ p₁ (σ j) = sliceColor hq σ p₂ (σ j) := congrArg Prod.snd h
  have hL3 : 3 ≤ (permOrbit σ j).card := hcyc j
  have hL_apply : (permOrbit σ (σ j)).card = (permOrbit σ j).card := by rw [permOrbit_apply_eq]
  have hidx_lt : orbitIdx σ j < (permOrbit σ j).card := orbitIdx_lt σ j
  have hidx_next : orbitIdx σ (σ j) = (orbitIdx σ j + 1) % (permOrbit σ j).card := orbitIdx_apply σ j
  simp only [sliceColor, hL_apply, hidx_next] at h1 h2
  generalize hLeq : (permOrbit σ j).card = L at hL3 hidx_lt h1 h2
  generalize hteq : orbitIdx σ j = t at hidx_lt h1 h2
  by_cases hpar : L % 2 = 0
  · simp only [hpar, ↓reduceIte] at h1 h2
    have hnext_par : ((t + 1) % L) % 2 = (t + 1) % 2 := by
      have hdvd : 2 ∣ L := Nat.dvd_of_mod_eq_zero hpar
      exact Nat.mod_mod_of_dvd _ hdvd
    rw [hnext_par] at h2
    by_cases hev : t % 2 = 0
    · have hodd : (t + 1) % 2 ≠ 0 := by omega
      simp only [hev, ↓reduceIte, hodd] at h1 h2
      exact Prod.ext h1 h2
    · have hev2 : (t + 1) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte, hev2] at h1 h2
      exact Prod.ext h2 h1
  · simp only [hpar, ↓reduceIte] at h1 h2
    by_cases ht0 : t = 0
    · have ht1 : (t + 1) % L = 1 := by rw [ht0]; exact Nat.mod_eq_of_lt (by omega)
      rw [ht1] at h2
      simp only [ht0, ↓reduceIte, one_ne_zero] at h1 h2
      exact Prod.ext h1 h2
    · by_cases ht1 : t = 1
      · have ht2 : (t + 1) % L = 2 := by rw [ht1]; exact Nat.mod_eq_of_lt (by omega)
        rw [ht2] at h2
        simp only [ht1, one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero,
          show (2 : ℕ) ≠ 1 by decide] at h1 h2
        have hsum : (p₁.1.1 + p₁.2.1) % q = (p₂.1.1 + p₂.2.1) % q := congrArg Fin.val h2
        rw [h1] at hsum
        exact Prod.ext (fin_add_mod_cancel_right hsum) h1
      · by_cases ht2 : t = 2
        · by_cases hL3eq : L = 3
          · have ht3 : (t + 1) % L = 0 := by rw [ht2, hL3eq]
            rw [ht3] at h2
            simp only [ht2, OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h1 h2
            have hsum : (p₁.1.1 + p₁.2.1) % q = (p₂.1.1 + p₂.2.1) % q := congrArg Fin.val h1
            rw [h2] at hsum
            exact Prod.ext h2 (fin_add_mod_cancel_left hsum)
          · have ht3 : (t + 1) % L = 3 := by rw [ht2]; exact Nat.mod_eq_of_lt (by omega)
            rw [ht3] at h2
            simp only [ht2, OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
              show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
              show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) % 2 = 1 by decide] at h1 h2
            have hsum : (p₁.1.1 + p₁.2.1) % q = (p₂.1.1 + p₂.2.1) % q := congrArg Fin.val h1
            rw [h2] at hsum
            exact Prod.ext h2 (fin_add_mod_cancel_left hsum)
        · have ht3 : 3 ≤ t := by omega
          by_cases hlast : t + 1 = L
          · have htnext : (t + 1) % L = 0 := by rw [hlast, Nat.mod_self]
            rw [htnext] at h2
            have htev : t % 2 ≠ 1 := by omega
            simp only [ht0, ht1, ht2, htev, ↓reduceIte] at h1 h2
            exact Prod.ext h2 h1
          · have htnext : (t + 1) % L = t + 1 := Nat.mod_eq_of_lt (by omega)
            rw [htnext] at h2
            have hn0 : t + 1 ≠ 0 := by omega
            have hn1 : t + 1 ≠ 1 := by omega
            have hn2 : t + 1 ≠ 2 := by omega
            simp only [ht0, ht1, ht2, hn0, hn1, hn2, ↓reduceIte] at h1 h2
            by_cases hto : t % 2 = 1
            · have hne : (t + 1) % 2 ≠ 1 := by omega
              simp only [hto, ↓reduceIte, hne] at h1 h2
              exact Prod.ext h1 h2
            · have hno : (t + 1) % 2 = 1 := by omega
              simp only [hto, ↓reduceIte, hno] at h1 h2
              exact Prod.ext h2 h1

end Coloring

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.AsmSlice.CycleColor
