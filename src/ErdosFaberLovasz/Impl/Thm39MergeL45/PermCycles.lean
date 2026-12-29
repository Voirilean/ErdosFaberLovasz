import Mathlib

/-!
# Permutation cycle merging utilities for Osthus–Staden Lemma 4.5

Provides:
* `cycleClass` and `numCycles` for a permutation `σ : Equiv.Perm T` on a finite type `T`;
* `numCycles_mul_c3_lt`: multiplying `σ` on the right by a 3-cycle `(a₁ a₂ a₃)` whose
  elements lie in 3 distinct cycles of `σ` strictly decreases `numCycles`;
* `numCycles_mul_c4_lt`: multiplying `σ` on the right by a 4-cycle `(a₁ a₂ a₃ a₄)` with
  `a₁` in one cycle and `a₂, a₃, a₄` in strict cyclic order in another cycle strictly
  decreases `numCycles`;
* `exists_cyclic_triple_sets`: on `Fin L`, any two sets `X, Y` of size `≥ 4k + 2` admit
  pairwise disjoint subsets `S ⊆ X`, `M`, `T ⊆ Y` of sizes `≥ k, 2k, k` in strict cyclic order.
-/

namespace ErdosFaberLovasz.Impl.Thm39MergeL45.PermCycles

open Finset

section Cycles

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- `SameCycle σ x y` iff `y` is reachable from `x` by iterating `σ`. -/
def SameCycle (σ : Equiv.Perm T) (x y : T) : Prop :=
  ∃ n : ℕ, (σ^[n]) x = y

lemma sameCycle_refl (σ : Equiv.Perm T) (x : T) : SameCycle σ x x :=
  ⟨0, rfl⟩

lemma sameCycle_trans {σ : Equiv.Perm T} {x y z : T}
    (h1 : SameCycle σ x y) (h2 : SameCycle σ y z) : SameCycle σ x z := by
  rcases h1 with ⟨n1, rfl⟩
  rcases h2 with ⟨n2, rfl⟩
  exact ⟨n2 + n1, by rw [Function.iterate_add_apply]⟩

lemma exists_pos_iterate_eq_self (σ : Equiv.Perm T) (x : T) :
    ∃ k : ℕ, 0 < k ∧ (σ^[k]) x = x := by
  have h : ¬ Function.Injective (fun n : ℕ => (σ^[n]) x) :=
    not_injective_infinite_finite _
  rw [Function.Injective] at h
  push_neg at h
  rcases h with ⟨i, j, hij, hne⟩
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hne.symm (by omega)
  refine ⟨j - i, by omega, ?_⟩
  have h1 : (σ^[i]) ((σ^[j - i]) x) = (σ^[i]) x := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
    exact hij.symm
  exact (σ.bijective.iterate i).1 h1

lemma sameCycle_symm {σ : Equiv.Perm T} {x y : T} (h : SameCycle σ x y) :
    SameCycle σ y x := by
  rcases h with ⟨n, rfl⟩
  rcases exists_pos_iterate_eq_self σ x with ⟨k, hk, hkx⟩
  have hmul : ∀ m : ℕ, (σ^[m * k]) x = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hkx, ih]
  have hle : n ≤ (n + 1) * k := by nlinarith
  refine ⟨(n + 1) * k - n, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  exact hmul (n + 1)

lemma sameCycle_step (σ : Equiv.Perm T) (x : T) : SameCycle σ x (σ x) :=
  ⟨1, rfl⟩

lemma sameCycle_iterate (σ : Equiv.Perm T) (x : T) (n : ℕ) :
    SameCycle σ x ((σ^[n]) x) :=
  ⟨n, rfl⟩

noncomputable instance decSameCycle (σ : Equiv.Perm T) : DecidableRel (SameCycle σ) := by
  classical infer_instance

/-- The cycle (orbit) of `x` under `σ`, as a `Finset T`. -/
noncomputable def cycleClass (σ : Equiv.Perm T) (x : T) : Finset T := by
  classical
  exact Finset.univ.filter (fun y => SameCycle σ x y)

lemma mem_cycleClass {σ : Equiv.Perm T} {x y : T} :
    y ∈ cycleClass σ x ↔ SameCycle σ x y := by
  classical simp [cycleClass]

lemma mem_cycleClass_self (σ : Equiv.Perm T) (x : T) : x ∈ cycleClass σ x :=
  mem_cycleClass.mpr (sameCycle_refl σ x)

lemma cycleClass_eq_iff {σ : Equiv.Perm T} {x y : T} :
    cycleClass σ x = cycleClass σ y ↔ SameCycle σ x y := by
  constructor
  · intro h
    have : y ∈ cycleClass σ x := h ▸ mem_cycleClass_self σ y
    exact mem_cycleClass.mp this
  · intro h
    ext z
    simp only [mem_cycleClass]
    exact ⟨fun hz => sameCycle_trans (sameCycle_symm h) hz, fun hz => sameCycle_trans h hz⟩

lemma cycleClass_disjoint_of_not_sameCycle {σ : Equiv.Perm T} {x y : T}
    (h : ¬ SameCycle σ x y) : Disjoint (cycleClass σ x) (cycleClass σ y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  exact h (sameCycle_trans (mem_cycleClass.mp hzx) (sameCycle_symm (mem_cycleClass.mp hzy)))

/-- The number of cycles of `σ` on `T`. -/
noncomputable def numCycles (σ : Equiv.Perm T) : ℕ := by
  classical
  exact (Finset.univ.image (cycleClass σ)).card

/-- The minimal positive period of `x` under `σ` equals `(cycleClass σ x).card`. -/
noncomputable def cycleLen (σ : Equiv.Perm T) (x : T) : ℕ :=
  Nat.find (exists_pos_iterate_eq_self σ x)

lemma cycleLen_pos (σ : Equiv.Perm T) (x : T) : 0 < cycleLen σ x :=
  (Nat.find_spec (exists_pos_iterate_eq_self σ x)).1

lemma iterate_cycleLen (σ : Equiv.Perm T) (x : T) : (σ^[cycleLen σ x]) x = x :=
  (Nat.find_spec (exists_pos_iterate_eq_self σ x)).2

lemma iterate_inj_on_lt_cycleLen (σ : Equiv.Perm T) (x : T) {i j : ℕ}
    (hi : i < cycleLen σ x) (hj : j < cycleLen σ x)
    (heq : (σ^[i]) x = (σ^[j]) x) : i = j := by
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hj hi heq.symm (Ne.symm hne) (by omega)
  have hdiff_pos : 0 < j - i := by omega
  have hdiff_lt : j - i < cycleLen σ x := by omega
  have hfix : (σ^[j - i]) x = x := by
    have h1 : (σ^[i]) ((σ^[j - i]) x) = (σ^[i]) x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
      exact heq.symm
    exact (σ.bijective.iterate i).1 h1
  exact Nat.find_min (exists_pos_iterate_eq_self σ x) hdiff_lt ⟨hdiff_pos, hfix⟩

lemma iterate_mod_cycleLen (σ : Equiv.Perm T) (x : T) (n : ℕ) :
    (σ^[n]) x = (σ^[n % cycleLen σ x]) x := by
  have hdiv := Nat.div_add_mod n (cycleLen σ x)
  conv_lhs => rw [← hdiv]
  rw [Nat.add_comm, Function.iterate_add_apply]
  have hmul : ∀ m : ℕ, (σ^[cycleLen σ x * m]) x = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, iterate_cycleLen, ih]
  rw [hmul]

lemma cycleClass_eq_image_fin (σ : Equiv.Perm T) (x : T) :
    cycleClass σ x = Finset.univ.image (fun i : Fin (cycleLen σ x) => (σ^[i.1]) x) := by
  ext y
  simp only [mem_cycleClass, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n % cycleLen σ x, Nat.mod_lt _ (cycleLen_pos σ x)⟩, (iterate_mod_cycleLen σ x n).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.1, rfl⟩

lemma cycleLen_eq_card (σ : Equiv.Perm T) (x : T) :
    cycleLen σ x = (cycleClass σ x).card := by
  rw [cycleClass_eq_image_fin, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact Fin.ext (iterate_inj_on_lt_cycleLen σ x i.2 j.2 hij)

/-- Bijection between `Fin (cycleLen σ x)` and `cycleClass σ x` in cyclic order. -/
noncomputable def cycleEquiv (σ : Equiv.Perm T) (x : T) :
    Fin (cycleLen σ x) ≃ { y : T // y ∈ cycleClass σ x } :=
  Equiv.ofBijective
    (fun i => ⟨(σ^[i.1]) x, mem_cycleClass.mpr ⟨i.1, rfl⟩⟩)
    ⟨fun i j hij => by
        have h : (σ^[i.1]) x = (σ^[j.1]) x := congrArg Subtype.val hij
        exact Fin.ext (iterate_inj_on_lt_cycleLen σ x i.2 j.2 h),
     fun ⟨y, hy⟩ => by
        rcases mem_cycleClass.mp hy with ⟨n, rfl⟩
        exact ⟨⟨n % cycleLen σ x, Nat.mod_lt _ (cycleLen_pos σ x)⟩,
          Subtype.ext (iterate_mod_cycleLen σ x n).symm⟩⟩

/-- If `numCycles σ = 1` and `T` is nonempty, then every two elements are in the same cycle. -/
lemma sameCycle_of_numCycles_eq_one {σ : Equiv.Perm T} (h1 : numCycles σ = 1) (x y : T) :
    SameCycle σ x y := by
  classical
  have hcard : (Finset.univ.image (cycleClass σ)).card = 1 := h1
  rw [Finset.card_eq_one] at hcard
  rcases hcard with ⟨C, hC⟩
  have hx : cycleClass σ x ∈ Finset.univ.image (cycleClass σ) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hy : cycleClass σ y ∈ Finset.univ.image (cycleClass σ) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ y)
  rw [hC, Finset.mem_singleton] at hx hy
  exact cycleClass_eq_iff.mp (hx.trans hy.symm)

/-- Comparing `numCycles` via a surjection on cycle classes that identifies two distinct classes. -/
lemma numCycles_lt_of_merge {σ σ' : Equiv.Perm T} {u v : T}
    (hdiff : ¬ SameCycle σ u v)
    (hmerged : SameCycle σ' u v)
    (hsub : ∀ x y : T, SameCycle σ x y → SameCycle σ' x y) :
    numCycles σ' < numCycles σ := by
  classical
  let S := Finset.univ.image (cycleClass σ)
  let S' := Finset.univ.image (cycleClass σ')
  -- Map each `σ'`-cycle to a representative, or map `σ`-cycles to `σ'`-cycles.
  -- Define `f : Finset T → Finset T` sending a `σ`-cycle `C` to `cycleClass σ' (rep C)`.
  let f : Finset T → Finset T := fun C =>
    if h : C.Nonempty then cycleClass σ' h.choose else ∅
  have hf_eq : ∀ x : T, f (cycleClass σ x) = cycleClass σ' x := by
    intro x
    have hne : (cycleClass σ x).Nonempty := ⟨x, mem_cycleClass_self σ x⟩
    simp only [f, dif_pos hne]
    exact cycleClass_eq_iff.mpr (hsub _ _ (sameCycle_symm (mem_cycleClass.mp hne.choose_spec)))
  have hS'_sub : S' ⊆ S.image f := by
    intro C' hC'
    rcases Finset.mem_image.mp hC' with ⟨x, _, rfl⟩
    exact Finset.mem_image.mpr ⟨cycleClass σ x, Finset.mem_image_of_mem _ (Finset.mem_univ x),
      hf_eq x⟩
  have hcard_le : S'.card ≤ (S.image f).card := Finset.card_le_card hS'_sub
  have huS : cycleClass σ u ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have hvS : cycleClass σ v ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have huv_ne : cycleClass σ u ≠ cycleClass σ v := fun h => hdiff (cycleClass_eq_iff.mp h)
  have hf_uv : f (cycleClass σ u) = f (cycleClass σ v) := by
    rw [hf_eq u, hf_eq v]
    exact cycleClass_eq_iff.mpr hmerged
  have hlt : (S.image f).card < S.card := by
    have hsub2 : S.image f ⊆ (S.erase (cycleClass σ v)).image f := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨C, hCS, rfl⟩
      by_cases hCv : C = cycleClass σ v
      · subst hCv
        exact Finset.mem_image.mpr ⟨cycleClass σ u, Finset.mem_erase.mpr ⟨huv_ne, huS⟩, hf_uv⟩
      · exact Finset.mem_image.mpr ⟨C, Finset.mem_erase.mpr ⟨hCv, hCS⟩, rfl⟩
    calc (S.image f).card
        ≤ ((S.erase (cycleClass σ v)).image f).card := Finset.card_le_card hsub2
      _ ≤ (S.erase (cycleClass σ v)).card := Finset.card_image_le
      _ < S.card := Finset.card_erase_lt_of_mem hvS
  exact lt_of_le_of_lt hcard_le hlt

/-! ### 3-switch and 4-switch permutations -/

/-- The 3-cycle sending `a₁ ↦ a₂ ↦ a₃ ↦ a₁`. -/
def c3 (a₁ a₂ a₃ : T) : Equiv.Perm T :=
  Equiv.swap a₁ a₂ * Equiv.swap a₂ a₃

lemma c3_apply_1 {a₁ a₂ a₃ : T} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    c3 a₁ a₂ a₃ a₁ = a₂ := by
  simp [c3, Equiv.swap_apply_of_ne_of_ne h12 h13]

lemma c3_apply_2 {a₁ a₂ a₃ : T} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    c3 a₁ a₂ a₃ a₂ = a₃ := by
  simp [c3, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]

lemma c3_apply_3 {a₁ a₂ a₃ : T} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    c3 a₁ a₂ a₃ a₃ = a₁ := by
  simp [c3]

lemma c3_apply_other {a₁ a₂ a₃ x : T} (hx1 : x ≠ a₁) (hx2 : x ≠ a₂) (hx3 : x ≠ a₃) :
    c3 a₁ a₂ a₃ x = x := by
  simp [c3, Equiv.swap_apply_of_ne_of_ne hx2 hx3, Equiv.swap_apply_of_ne_of_ne hx1 hx2]

/-- Helper: following `σ` along a segment avoiding `{a₁, a₂, a₃}` agrees with `σ'`. -/
lemma iterate_eq_of_avoid {σ σ' : Equiv.Perm T} {S : Finset T}
    (hagree : ∀ x, x ∉ S → σ' x = σ x)
    (x : T) (n : ℕ)
    (havoid : ∀ j < n, (σ^[j]) x ∉ S) :
    (σ'^[n]) x = (σ^[n]) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hprev := ih (fun j hj => havoid j (Nat.lt_succ_of_lt hj))
    rw [hprev]
    exact hagree ((σ^[n]) x) (havoid n (Nat.lt_succ_self n))

/-- Helper: along a cycle of `σ`, if we avoid a set `S` except possibly at the endpoint `b`,
then `SameCycle σ' x b` holds. -/
lemma sameCycle_of_avoid_segment {σ σ' : Equiv.Perm T} {S : Finset T}
    (hagree : ∀ x, x ∉ S → σ' x = σ x)
    (x : T) (n : ℕ) (havoid : ∀ j < n, (σ^[j]) x ∉ S) :
    SameCycle σ' x ((σ^[n]) x) :=
  ⟨n, iterate_eq_of_avoid hagree x n havoid⟩

/-- Helper: in `σ`, from `σ a` we reach `a` in `cycleLen σ a - 1` steps without hitting `a`. -/
lemma iterate_avoid_self (σ : Equiv.Perm T) (a : T) :
    (σ^[cycleLen σ a - 1]) (σ a) = a ∧
    ∀ j < cycleLen σ a - 1, (σ^[j]) (σ a) ≠ a := by
  have hpos := cycleLen_pos σ a
  constructor
  · rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    exact iterate_cycleLen σ a
  · intro j hj heq
    rw [← Function.iterate_succ_apply] at heq
    have hlt : j + 1 < cycleLen σ a := by omega
    have h0 := iterate_inj_on_lt_cycleLen σ a hlt hpos (heq.trans (by simp))
    omega

/-- **3-switch merging lemma**: if `a₁, a₂, a₃` lie in 3 distinct cycles of `σ`,
then `σ' = σ * c3 a₁ a₂ a₃` (i.e. `σ' x = σ (c3 a₁ a₂ a₃ x)`) strictly decreases `numCycles`. -/
lemma numCycles_mul_c3_lt {σ : Equiv.Perm T} {a₁ a₂ a₃ : T}
    (h12 : ¬ SameCycle σ a₁ a₂) (h13 : ¬ SameCycle σ a₁ a₃) (h23 : ¬ SameCycle σ a₂ a₃) :
    numCycles (σ * c3 a₁ a₂ a₃) < numCycles σ := by
  set σ' := σ * c3 a₁ a₂ a₃
  have hne12 : a₁ ≠ a₂ := fun h => h12 (h ▸ sameCycle_refl σ a₁)
  have hne13 : a₁ ≠ a₃ := fun h => h13 (h ▸ sameCycle_refl σ a₁)
  have hne23 : a₂ ≠ a₃ := fun h => h23 (h ▸ sameCycle_refl σ a₂)
  have hagree : ∀ x, x ∉ ({a₁, a₂, a₃} : Finset T) → σ' x = σ x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [σ', Equiv.Perm.mul_apply, c3_apply_other hx.1 hx.2.1 hx.2.2]
  have hstep1 : σ' a₁ = σ a₂ := by
    simp [σ', Equiv.Perm.mul_apply, c3_apply_1 hne12 hne13 hne23]
  have hstep2 : σ' a₂ = σ a₃ := by
    simp [σ', Equiv.Perm.mul_apply, c3_apply_2 hne12 hne13 hne23]
  have hstep3 : σ' a₃ = σ a₁ := by
    simp [σ', Equiv.Perm.mul_apply, c3_apply_3 hne12 hne13 hne23]
  -- Show `σ a₂` reaches `a₂` in `σ'`, etc.
  have hreach : ∀ a b c : T, ¬ SameCycle σ a b → ¬ SameCycle σ a c →
      (∀ x, x ∉ ({a, b, c} : Finset T) → σ' x = σ x) →
      ∀ j < cycleLen σ a, SameCycle σ' (σ a) ((σ^[j]) (σ a)) := by
    intro a b c hab hac hag j hj
    refine sameCycle_of_avoid_segment hag (σ a) j (fun i hi => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    have hsame : SameCycle σ a ((σ^[i]) (σ a)) := ⟨i + 1, by rw [Function.iterate_succ_apply]⟩
    refine ⟨?_, fun h => hab (h ▸ hsame), fun h => hac (h ▸ hsame)⟩
    exact (iterate_avoid_self σ a).2 i (by omega)
  have hreach1 : SameCycle σ' (σ a₁) a₁ := by
    have h := hreach a₁ a₂ a₃ h12 h13 hagree (cycleLen σ a₁ - 1) (by have := cycleLen_pos σ a₁; omega)
    rwa [(iterate_avoid_self σ a₁).1] at h
  have hreach2 : SameCycle σ' (σ a₂) a₂ := by
    have hag2 : ∀ x, x ∉ ({a₂, a₁, a₃} : Finset T) → σ' x = σ x := by
      intro x hx; apply hagree; simp_all
    have h := hreach a₂ a₁ a₃ (fun h => h12 (sameCycle_symm h)) h23 hag2
      (cycleLen σ a₂ - 1) (by have := cycleLen_pos σ a₂; omega)
    rwa [(iterate_avoid_self σ a₂).1] at h
  have hreach3 : SameCycle σ' (σ a₃) a₃ := by
    have hag3 : ∀ x, x ∉ ({a₃, a₁, a₂} : Finset T) → σ' x = σ x := by
      intro x hx; apply hagree; simp_all
    have h := hreach a₃ a₁ a₂ (fun h => h13 (sameCycle_symm h)) (fun h => h23 (sameCycle_symm h)) hag3
      (cycleLen σ a₃ - 1) (by have := cycleLen_pos σ a₃; omega)
    rwa [(iterate_avoid_self σ a₃).1] at h
  have h1_to_2 : SameCycle σ' a₁ a₂ :=
    sameCycle_trans (hstep1 ▸ sameCycle_step σ' a₁) hreach2
  have h2_to_3 : SameCycle σ' a₂ a₃ :=
    sameCycle_trans (hstep2 ▸ sameCycle_step σ' a₂) hreach3
  have h3_to_1 : SameCycle σ' a₃ a₁ :=
    sameCycle_trans (hstep3 ▸ sameCycle_step σ' a₃) hreach1
  -- Show every `σ`-cycle is contained in a `σ'`-cycle.
  refine numCycles_lt_of_merge h12 h1_to_2 (fun x y hxy => ?_)
  -- Case split on whether `x` is in the `σ`-cycle of `a₁`, `a₂`, `a₃`, or none.
  by_cases hx1 : SameCycle σ a₁ x
  · have hy1 : SameCycle σ a₁ y := sameCycle_trans hx1 hxy
    have hmem : ∀ z, SameCycle σ a₁ z → SameCycle σ' a₁ z := by
      intro z hz
      rcases hz with ⟨n, rfl⟩
      have hmod := iterate_mod_cycleLen σ a₁ n
      rw [hmod]
      by_cases h0 : n % cycleLen σ a₁ = 0
      · simp [h0, sameCycle_refl]
      · have hlt : n % cycleLen σ a₁ - 1 < cycleLen σ a₁ := by
          have := Nat.mod_lt n (cycleLen_pos σ a₁); omega
        have hstep := hreach a₁ a₂ a₃ h12 h13 hagree (n % cycleLen σ a₁ - 1) hlt
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
            Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at hstep
        exact sameCycle_trans (sameCycle_trans h1_to_2 (sameCycle_trans h2_to_3
          (hstep3 ▸ sameCycle_step σ' a₃))) hstep
    exact sameCycle_trans (sameCycle_symm (hmem x hx1)) (hmem y hy1)
  · by_cases hx2 : SameCycle σ a₂ x
    · have hy2 : SameCycle σ a₂ y := sameCycle_trans hx2 hxy
      have hag2 : ∀ z, z ∉ ({a₂, a₁, a₃} : Finset T) → σ' z = σ z := by
        intro z hz; apply hagree; simp_all
      have hmem : ∀ z, SameCycle σ a₂ z → SameCycle σ' a₂ z := by
        intro z hz
        rcases hz with ⟨n, rfl⟩
        rw [iterate_mod_cycleLen σ a₂ n]
        by_cases h0 : n % cycleLen σ a₂ = 0
        · simp [h0, sameCycle_refl]
        · have hlt : n % cycleLen σ a₂ - 1 < cycleLen σ a₂ := by
            have := Nat.mod_lt n (cycleLen_pos σ a₂); omega
          have hstep := hreach a₂ a₁ a₃ (fun h => h12 (sameCycle_symm h)) h23 hag2
            (n % cycleLen σ a₂ - 1) hlt
          rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
              Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at hstep
          exact sameCycle_trans (sameCycle_trans (sameCycle_symm h1_to_2)
            (hstep1 ▸ sameCycle_step σ' a₁)) hstep
      exact sameCycle_trans (sameCycle_symm (hmem x hx2)) (hmem y hy2)
    · by_cases hx3 : SameCycle σ a₃ x
      · have hy3 : SameCycle σ a₃ y := sameCycle_trans hx3 hxy
        have hag3 : ∀ z, z ∉ ({a₃, a₁, a₂} : Finset T) → σ' z = σ z := by
          intro z hz; apply hagree; simp_all
        have hmem : ∀ z, SameCycle σ a₃ z → SameCycle σ' a₃ z := by
          intro z hz
          rcases hz with ⟨n, rfl⟩
          rw [iterate_mod_cycleLen σ a₃ n]
          by_cases h0 : n % cycleLen σ a₃ = 0
          · simp [h0, sameCycle_refl]
          · have hlt : n % cycleLen σ a₃ - 1 < cycleLen σ a₃ := by
              have := Nat.mod_lt n (cycleLen_pos σ a₃); omega
            have hstep := hreach a₃ a₁ a₂ (fun h => h13 (sameCycle_symm h))
              (fun h => h23 (sameCycle_symm h)) hag3 (n % cycleLen σ a₃ - 1) hlt
            rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
                Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at hstep
            exact sameCycle_trans (sameCycle_trans (sameCycle_symm h2_to_3)
              (hstep2 ▸ sameCycle_step σ' a₂)) hstep
        exact sameCycle_trans (sameCycle_symm (hmem x hx3)) (hmem y hy3)
      · rcases hxy with ⟨n, rfl⟩
        refine sameCycle_of_avoid_segment hagree x n (fun j _ => ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        have hxj : SameCycle σ x ((σ^[j]) x) := ⟨j, rfl⟩
        exact ⟨fun h => hx1 (sameCycle_symm (h ▸ hxj)),
               fun h => hx2 (sameCycle_symm (h ▸ hxj)),
               fun h => hx3 (sameCycle_symm (h ▸ hxj))⟩

/-- The 4-cycle sending `a₁ ↦ a₂ ↦ a₃ ↦ a₄ ↦ a₁`. -/
def c4 (a₁ a₂ a₃ a₄ : T) : Equiv.Perm T :=
  Equiv.swap a₁ a₂ * Equiv.swap a₂ a₃ * Equiv.swap a₃ a₄

lemma c4_apply_1 {a₁ a₂ a₃ a₄ : T}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h34 : a₃ ≠ a₄) :
    c4 a₁ a₂ a₃ a₄ a₁ = a₂ := by
  simp [c4, Equiv.swap_apply_of_ne_of_ne h13 h14, Equiv.swap_apply_of_ne_of_ne h12 h13]

lemma c4_apply_2 {a₁ a₂ a₃ a₄ : T}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h34 : a₃ ≠ a₄) :
    c4 a₁ a₂ a₃ a₄ a₂ = a₃ := by
  simp [c4, Equiv.swap_apply_of_ne_of_ne h23 h24, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm]

lemma c4_apply_3 {a₁ a₂ a₃ a₄ : T}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h34 : a₃ ≠ a₄) :
    c4 a₁ a₂ a₃ a₄ a₃ = a₄ := by
  simp [c4, Equiv.swap_apply_of_ne_of_ne h24.symm h34.symm,
    Equiv.swap_apply_of_ne_of_ne h14.symm h24.symm]

lemma c4_apply_4 {a₁ a₂ a₃ a₄ : T}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h34 : a₃ ≠ a₄) :
    c4 a₁ a₂ a₃ a₄ a₄ = a₁ := by
  simp [c4]

lemma c4_apply_other {a₁ a₂ a₃ a₄ x : T}
    (hx1 : x ≠ a₁) (hx2 : x ≠ a₂) (hx3 : x ≠ a₃) (hx4 : x ≠ a₄) :
    c4 a₁ a₂ a₃ a₄ x = x := by
  simp [c4, Equiv.swap_apply_of_ne_of_ne hx3 hx4,
    Equiv.swap_apply_of_ne_of_ne hx2 hx3, Equiv.swap_apply_of_ne_of_ne hx1 hx2]

/-- **4-switch merging lemma**: if `a₁` is in one cycle of `σ`, and `a₂, a₃, a₄` lie in
another cycle of `σ` in strict cyclic order `a₂ →^{d₁} a₃ →^{d₂} a₄ →^{d₃} a₂`
with `0 < d₁, d₂, d₃` and `d₁ + d₂ + d₃ = cycleLen σ a₂`, then `σ' = σ * c4 a₁ a₂ a₃ a₄`
strictly decreases `numCycles`. -/
lemma numCycles_mul_c4_lt {σ : Equiv.Perm T} {a₁ a₂ a₃ a₄ : T}
    (h12 : ¬ SameCycle σ a₁ a₂)
    {d₁ d₂ d₃ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hsum : d₁ + d₂ + d₃ = cycleLen σ a₂)
    (h23_eq : (σ^[d₁]) a₂ = a₃)
    (h34_eq : (σ^[d₂]) a₃ = a₄)
    (h42_eq : (σ^[d₃]) a₄ = a₂) :
    numCycles (σ * c4 a₁ a₂ a₃ a₄) < numCycles σ := by
  set σ' := σ * c4 a₁ a₂ a₃ a₄
  set L := cycleLen σ a₂
  have h2_to_3_σ : SameCycle σ a₂ a₃ := ⟨d₁, h23_eq⟩
  have h3_to_4_σ : SameCycle σ a₃ a₄ := ⟨d₂, h34_eq⟩
  have h2_to_4_σ : SameCycle σ a₂ a₄ := sameCycle_trans h2_to_3_σ h3_to_4_σ
  have h13 : ¬ SameCycle σ a₁ a₃ := fun h => h12 (sameCycle_trans h (sameCycle_symm h2_to_3_σ))
  have h14 : ¬ SameCycle σ a₁ a₄ := fun h => h12 (sameCycle_trans h (sameCycle_symm h2_to_4_σ))
  have hne12 : a₁ ≠ a₂ := fun h => h12 (h ▸ sameCycle_refl σ a₁)
  have hne13 : a₁ ≠ a₃ := fun h => h13 (h ▸ sameCycle_refl σ a₁)
  have hne14 : a₁ ≠ a₄ := fun h => h14 (h ▸ sameCycle_refl σ a₁)
  have ha4_eq : (σ^[d₁ + d₂]) a₂ = a₄ := by
    rw [Nat.add_comm, Function.iterate_add_apply, h23_eq, h34_eq]
  have hne23 : a₂ ≠ a₃ := by
    intro h
    have := iterate_inj_on_lt_cycleLen σ a₂ (by omega : 0 < L) (by omega : d₁ < L) (h.trans h23_eq.symm)
    omega
  have hne24 : a₂ ≠ a₄ := by
    intro h
    have := iterate_inj_on_lt_cycleLen σ a₂ (by omega : 0 < L) (by omega : d₁ + d₂ < L) (h.trans ha4_eq.symm)
    omega
  have hne34 : a₃ ≠ a₄ := by
    intro h
    have := iterate_inj_on_lt_cycleLen σ a₂ (by omega : d₁ < L) (by omega : d₁ + d₂ < L)
      (h23_eq.trans (h.trans ha4_eq.symm))
    omega
  have hagree : ∀ x, x ∉ ({a₁, a₂, a₃, a₄} : Finset T) → σ' x = σ x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [σ', Equiv.Perm.mul_apply, c4_apply_other hx.1 hx.2.1 hx.2.2.1 hx.2.2.2]
  have hstep1 : σ' a₁ = σ a₂ := by
    simp [σ', Equiv.Perm.mul_apply, c4_apply_1 hne12 hne13 hne14 hne23 hne24 hne34]
  have hstep2 : σ' a₂ = σ a₃ := by
    simp [σ', Equiv.Perm.mul_apply, c4_apply_2 hne12 hne13 hne14 hne23 hne24 hne34]
  have hstep3 : σ' a₃ = σ a₄ := by
    simp [σ', Equiv.Perm.mul_apply, c4_apply_3 hne12 hne13 hne14 hne23 hne24 hne34]
  have hstep4 : σ' a₄ = σ a₁ := by
    simp [σ', Equiv.Perm.mul_apply, c4_apply_4 hne12 hne13 hne14 hne23 hne24 hne34]
  -- Helper: `(σ^[k]) a₂ ∉ {a₁, a₂, a₃, a₄}` for `k ∈ (0, d₁) ∪ (d₁, d₁+d₂) ∪ (d₁+d₂, L)`.
  have havoid_a2 : ∀ k < L, k ≠ 0 → k ≠ d₁ → k ≠ d₁ + d₂ →
      (σ^[k]) a₂ ∉ ({a₁, a₂, a₃, a₄} : Finset T) := by
    intro k hk h0 hkd1 hkd12
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact h12 (sameCycle_symm (h ▸ ⟨k, rfl⟩))
    · intro h; exact h0 (iterate_inj_on_lt_cycleLen σ a₂ hk (by omega) h)
    · intro h; exact hkd1 (iterate_inj_on_lt_cycleLen σ a₂ hk (by omega) (h.trans h23_eq.symm))
    · intro h; exact hkd12 (iterate_inj_on_lt_cycleLen σ a₂ hk (by omega) (h.trans ha4_eq.symm))
  -- Segment 1: `σ a₂ → ... → a₃` in `σ'` (length `d₁ - 1`)
  have hseg1 : ∀ j ≤ d₁ - 1, SameCycle σ' (σ a₂) ((σ^[j]) (σ a₂)) := by
    intro j hj
    refine sameCycle_of_avoid_segment hagree (σ a₂) j (fun i hi => ?_)
    rw [← Function.iterate_succ_apply]
    exact havoid_a2 (i + 1) (by omega) (by omega) (by omega) (by omega)
  have h_a1_a3 : SameCycle σ' a₁ a₃ := by
    have h := hseg1 (d₁ - 1) le_rfl
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hd₁, h23_eq] at h
    exact sameCycle_trans (hstep1 ▸ sameCycle_step σ' a₁) h
  -- Segment 2: `σ a₄ → ... → a₂` in `σ'` (length `d₃ - 1`)
  have hseg3 : ∀ j ≤ d₃ - 1, SameCycle σ' (σ a₄) ((σ^[j]) (σ a₄)) := by
    intro j hj
    refine sameCycle_of_avoid_segment hagree (σ a₄) j (fun i hi => ?_)
    have hkey : (σ^[i]) (σ a₄) = (σ^[i + 1 + (d₁ + d₂)]) a₂ := by
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← ha4_eq, ← Function.iterate_add_apply]
    rw [hkey]
    exact havoid_a2 (i + 1 + (d₁ + d₂)) (by omega) (by omega) (by omega) (by omega)
  have h_a3_a2 : SameCycle σ' a₃ a₂ := by
    have h := hseg3 (d₃ - 1) le_rfl
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hd₃, h42_eq] at h
    exact sameCycle_trans (hstep3 ▸ sameCycle_step σ' a₃) h
  -- Segment 3: `σ a₃ → ... → a₄` in `σ'` (length `d₂ - 1`)
  have hseg2 : ∀ j ≤ d₂ - 1, SameCycle σ' (σ a₃) ((σ^[j]) (σ a₃)) := by
    intro j hj
    refine sameCycle_of_avoid_segment hagree (σ a₃) j (fun i hi => ?_)
    have hkey : (σ^[i]) (σ a₃) = (σ^[i + 1 + d₁]) a₂ := by
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← h23_eq, ← Function.iterate_add_apply]
    rw [hkey]
    exact havoid_a2 (i + 1 + d₁) (by omega) (by omega) (by omega) (by omega)
  have h_a2_a4 : SameCycle σ' a₂ a₄ := by
    have h := hseg2 (d₂ - 1) le_rfl
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hd₂, h34_eq] at h
    exact sameCycle_trans (hstep2 ▸ sameCycle_step σ' a₂) h
  -- Segment 4: `σ a₁ → ... → a₁` in `σ'` (length `cycleLen σ a₁ - 1`)
  have hseg4 : ∀ j < cycleLen σ a₁, SameCycle σ' (σ a₁) ((σ^[j]) (σ a₁)) := by
    intro j hj
    refine sameCycle_of_avoid_segment hagree (σ a₁) j (fun i hi => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    have hsame : SameCycle σ a₁ ((σ^[i]) (σ a₁)) := ⟨i + 1, by rw [Function.iterate_succ_apply]⟩
    refine ⟨(iterate_avoid_self σ a₁).2 i (by omega),
      fun h => h12 (h ▸ hsame), fun h => h13 (h ▸ hsame), fun h => h14 (h ▸ hsame)⟩
  have h_a1_a2 : SameCycle σ' a₁ a₂ := sameCycle_trans h_a1_a3 h_a3_a2
  -- Show every `σ`-cycle is contained in a `σ'`-cycle.
  refine numCycles_lt_of_merge h12 h_a1_a2 (fun x y hxy => ?_)
  by_cases hx1 : SameCycle σ a₁ x
  · have hy1 : SameCycle σ a₁ y := sameCycle_trans hx1 hxy
    have hmem : ∀ z, SameCycle σ a₁ z → SameCycle σ' a₁ z := by
      intro z hz
      rcases hz with ⟨n, rfl⟩
      rw [iterate_mod_cycleLen σ a₁ n]
      by_cases h0 : n % cycleLen σ a₁ = 0
      · simp [h0, sameCycle_refl]
      · have hlt : n % cycleLen σ a₁ - 1 < cycleLen σ a₁ := by
          have := Nat.mod_lt n (cycleLen_pos σ a₁); omega
        have hstep := hseg4 (n % cycleLen σ a₁ - 1) hlt
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
            Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at hstep
        exact sameCycle_trans (sameCycle_trans h_a1_a2 (sameCycle_trans h_a2_a4
          (hstep4 ▸ sameCycle_step σ' a₄))) hstep
    exact sameCycle_trans (sameCycle_symm (hmem x hx1)) (hmem y hy1)
  · by_cases hx2 : SameCycle σ a₂ x
    · have hy2 : SameCycle σ a₂ y := sameCycle_trans hx2 hxy
      have hmem : ∀ z, SameCycle σ a₂ z → SameCycle σ' a₁ z := by
        intro z hz
        rcases hz with ⟨n, rfl⟩
        rw [iterate_mod_cycleLen σ a₂ n]
        set r := n % L
        have hr : r < L := Nat.mod_lt n (cycleLen_pos σ a₂)
        by_cases h0 : r = 0
        · simp [h0, h_a1_a2]
        · by_cases hle1 : r ≤ d₁
          · have hstep := hseg1 (r - 1) (by omega)
            rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
                Nat.sub_add_cancel (by omega)] at hstep
            exact sameCycle_trans (hstep1 ▸ sameCycle_step σ' a₁) hstep
          · by_cases hle2 : r ≤ d₁ + d₂
            · have hstep := hseg2 (r - d₁ - 1) (by omega)
              have hr_eq : (σ^[r - d₁ - 1]) (σ a₃) = (σ^[r]) a₂ := by
                rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
                    Nat.sub_add_cancel (by omega), ← h23_eq, ← Function.iterate_add_apply,
                    Nat.sub_add_cancel (by omega)]
              rw [hr_eq] at hstep
              exact sameCycle_trans (sameCycle_trans h_a1_a2 (hstep2 ▸ sameCycle_step σ' a₂)) hstep
            · have hstep := hseg3 (r - (d₁ + d₂) - 1) (by omega)
              have hr_eq : (σ^[r - (d₁ + d₂) - 1]) (σ a₄) = (σ^[r]) a₂ := by
                rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
                    Nat.sub_add_cancel (by omega), ← ha4_eq, ← Function.iterate_add_apply,
                    Nat.sub_add_cancel (by omega)]
              rw [hr_eq] at hstep
              exact sameCycle_trans (sameCycle_trans h_a1_a3 (hstep3 ▸ sameCycle_step σ' a₃)) hstep
      exact sameCycle_trans (sameCycle_symm (hmem x hx2)) (hmem y hy2)
    · rcases hxy with ⟨n, rfl⟩
      refine sameCycle_of_avoid_segment hagree x n (fun j _ => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have hxj : SameCycle σ x ((σ^[j]) x) := ⟨j, rfl⟩
      exact ⟨fun h => hx1 (sameCycle_symm (h ▸ hxj)),
             fun h => hx2 (sameCycle_symm (h ▸ hxj)),
             fun h => hx2 (sameCycle_trans h2_to_3_σ (sameCycle_symm (h ▸ hxj))),
             fun h => hx2 (sameCycle_trans h2_to_4_σ (sameCycle_symm (h ▸ hxj)))⟩

/-! ### Circle-partition lemma on `Fin L` -/

/-- Strict cyclic order on `Fin L`: `i → j → k → i` with positive steps summing to `L`. -/
def InCyclicOrder {L : ℕ} (a b c : Fin L) : Prop :=
  (a.1 < b.1 ∧ b.1 < c.1) ∨ (b.1 < c.1 ∧ c.1 < a.1) ∨ (c.1 < a.1 ∧ a.1 < b.1)

/-- Exists threshold `p : Fin L` where `A ∩ [0, p]` has size exactly `k`. -/
lemma exists_prefix_card {L : ℕ} (A : Finset (Fin L)) {k : ℕ} (hk : 1 ≤ k) (hA : k ≤ A.card) :
    ∃ p : Fin L, (A.filter (fun i => i.1 ≤ p.1)).card = k := by
  have hL : 0 < L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    subst hL0
    have : A.card = 0 := by simp [Finset.eq_empty_of_isEmpty A]
    omega
  -- Find least `m < L` such that `(A.filter (fun i => i.1 ≤ m)).card ≥ k`.
  have hex : ∃ m : ℕ, m < L ∧ k ≤ (A.filter (fun i => i.1 ≤ m)).card := by
    refine ⟨L - 1, by omega, ?_⟩
    have : A.filter (fun i : Fin L => i.1 ≤ L - 1) = A := by
      ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; omega
    rw [this]; exact hA
  classical
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm_lt : m < L := hm_spec.1
  have hm_ge : k ≤ (A.filter (fun i => i.1 ≤ m)).card := hm_spec.2
  refine ⟨⟨m, hm_lt⟩, le_antisymm ?_ hm_ge⟩
  by_cases hm0 : m = 0
  · have hsub : A.filter (fun i : Fin L => i.1 ≤ m) ⊆ {⟨0, hL⟩} := by
      intro i hi
      simp only [Finset.mem_filter] at hi
      simp only [Finset.mem_singleton]
      exact Fin.ext (by dsimp; omega)
    calc (A.filter (fun i => i.1 ≤ m)).card
        ≤ ({⟨0, hL⟩} : Finset (Fin L)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ ≤ k := hk
  · have hprev_lt : (A.filter (fun i => i.1 ≤ m - 1)).card < k := by
      by_contra hge
      push_neg at hge
      exact Nat.find_min hex (by omega : m - 1 < m) ⟨by omega, hge⟩
    have hsplit : A.filter (fun i : Fin L => i.1 ≤ m) ⊆
        (A.filter (fun i : Fin L => i.1 ≤ m - 1)) ∪ {⟨m, hm_lt⟩} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at hi ⊢
      by_cases h : i.1 ≤ m - 1
      · left; exact ⟨hi.1, h⟩
      · right; exact Fin.ext (by dsimp; omega)
    calc (A.filter (fun i => i.1 ≤ m)).card
        ≤ ((A.filter (fun i => i.1 ≤ m - 1)) ∪ {⟨m, hm_lt⟩}).card := Finset.card_le_card hsplit
      _ ≤ (A.filter (fun i => i.1 ≤ m - 1)).card + 1 := Finset.card_union_le _ _
      _ ≤ k := by omega

/-- Exists threshold `q : Fin L` where `A ∩ [q, L-1]` has size exactly `k`. -/
lemma exists_suffix_card {L : ℕ} (A : Finset (Fin L)) {k : ℕ} (hk : 1 ≤ k) (hA : k ≤ A.card) :
    ∃ q : Fin L, (A.filter (fun i => q.1 ≤ i.1)).card = k := by
  have hL : 0 < L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    subst hL0
    have : A.card = 0 := by simp [Finset.eq_empty_of_isEmpty A]
    omega
  let rev : Fin L ≃ Fin L :=
    { toFun := fun i => ⟨L - 1 - i.1, by omega⟩
      invFun := fun i => ⟨L - 1 - i.1, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  have hcard : (A.map rev.toEmbedding).card = A.card := Finset.card_map _
  rcases exists_prefix_card (A.map rev.toEmbedding) hk (hcard ▸ hA) with ⟨p, hp⟩
  refine ⟨rev p, ?_⟩
  have hbij : (A.filter (fun i => (rev p).1 ≤ i.1)).card =
      ((A.map rev.toEmbedding).filter (fun j => j.1 ≤ p.1)).card := by
    refine Finset.card_bij (fun i _ => rev i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding] at hi ⊢
      exact ⟨⟨i, hi.1, rfl⟩, by simp only [rev, Equiv.coe_fn_mk] at hi ⊢; omega⟩
    · intro i₁ _ i₂ _ h; exact rev.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding] at hj
      rcases hj.1 with ⟨i, hi, rfl⟩
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.mem_filter]
      exact ⟨hi, by simp only [rev, Equiv.coe_fn_mk] at hj ⊢; omega⟩
  rw [hbij, hp]

/-- On `Fin L`, any two subsets `X, Y` of size `≥ 5k` (with `1 ≤ k`) admit pairwise disjoint
subsets `S ⊆ X`, `M`, `T ⊆ Y` of sizes `≥ k, 2k, k` such that every `a₂ ∈ S, a₃ ∈ M, a₄ ∈ T`
satisfies `InCyclicOrder a₂ a₃ a₄`. -/
lemma exists_cyclic_triple_sets {L : ℕ} (X Y : Finset (Fin L)) {k : ℕ}
    (hk : 1 ≤ k) (hX : 5 * k ≤ X.card) (hY : 5 * k ≤ Y.card) :
    ∃ S M T : Finset (Fin L),
      S ⊆ X ∧ T ⊆ Y ∧
      k ≤ S.card ∧ 2 * k ≤ M.card ∧ k ≤ T.card ∧
      (∀ a₂ ∈ S, ∀ a₃ ∈ M, ∀ a₄ ∈ T, InCyclicOrder a₂ a₃ a₄) := by
  rcases exists_prefix_card X hk (by omega) with ⟨p, hp⟩
  rcases exists_suffix_card Y hk (by omega) with ⟨q, hq⟩
  by_cases hgap : p.1 + 2 * k < q.1
  · -- Case A: linear order `S ≤ p < M < q ≤ T`
    refine ⟨X.filter (fun i => i.1 ≤ p.1),
            Finset.univ.filter (fun i : Fin L => p.1 < i.1 ∧ i.1 < q.1),
            Y.filter (fun i => q.1 ≤ i.1),
            Finset.filter_subset _ _, Finset.filter_subset _ _,
            by omega, ?_, by omega, ?_⟩
    · have hsub : (Finset.Ioo p.1 q.1).card ≤
          (Finset.univ.filter (fun i : Fin L => p.1 < i.1 ∧ i.1 < q.1)).card := by
        refine Finset.card_le_card_of_injOn
          (fun n => if h : n < q.1 then ⟨n, lt_trans h q.2⟩ else ⟨0, lt_of_le_of_lt (Nat.zero_le _) q.2⟩) ?_ ?_
        · intro n hn
          simp only [Finset.mem_coe, Finset.mem_Ioo] at hn
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, dif_pos hn.2]
          exact hn
        · intro n₁ hn₁ n₂ hn₂ h
          simp only [Finset.mem_coe, Finset.mem_Ioo] at hn₁ hn₂
          simp only [dif_pos hn₁.2, dif_pos hn₂.2] at h
          exact congrArg Fin.val h
      rw [Nat.card_Ioo] at hsub
      omega
    · intro a₂ ha₂ a₃ ha₃ a₄ ha₄
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₂ ha₃ ha₄
      left; exact ⟨by omega, by omega⟩
  · -- Case B: `q.1 ≤ p.1 + 2 * k`
    set a := min p.1 q.1
    set b := max p.1 q.1
    let X' := X.filter (fun i => b < i.1)
    let Y' := Y.filter (fun i => i.1 < a)
    have hX'_card : 2 * k ≤ X'.card := by
      have hmid_le : (X.filter (fun i => p.1 < i.1 ∧ i.1 ≤ b)).card ≤ b - p.1 := by
        have h1 : (X.filter (fun i => p.1 < i.1 ∧ i.1 ≤ b)).card ≤
            (Finset.Ioc p.1 b).card := by
          refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter] at hi
            simp only [Finset.mem_coe, Finset.mem_Ioc]
            exact hi.2
          · intro i₁ _ i₂ _ h; exact Fin.ext h
        rw [Nat.card_Ioc] at h1
        exact h1
      have hcov : X ⊆ X' ∪ X.filter (fun i => i.1 ≤ p.1) ∪
          X.filter (fun i => p.1 < i.1 ∧ i.1 ≤ b) := by
        intro i hi
        simp only [Finset.mem_union, Finset.mem_filter, X']
        by_cases h1 : b < i.1
        · left; left; exact ⟨hi, h1⟩
        · by_cases h2 : i.1 ≤ p.1
          · left; right; exact ⟨hi, h2⟩
          · right; exact ⟨hi, by omega, by omega⟩
      have hle := Finset.card_le_card hcov
      have hu1 := Finset.card_union_le (X' ∪ X.filter (fun i => i.1 ≤ p.1))
        (X.filter (fun i => p.1 < i.1 ∧ i.1 ≤ b))
      have hu2 := Finset.card_union_le X' (X.filter (fun i => i.1 ≤ p.1))
      omega
    have hY'_card : 2 * k ≤ Y'.card := by
      have hmid_le : (Y.filter (fun i => a ≤ i.1 ∧ i.1 < q.1)).card ≤ q.1 - a := by
        have h1 : (Y.filter (fun i => a ≤ i.1 ∧ i.1 < q.1)).card ≤
            (Finset.Ico a q.1).card := by
          refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter] at hi
            simp only [Finset.mem_coe, Finset.mem_Ico]
            exact hi.2
          · intro i₁ _ i₂ _ h; exact Fin.ext h
        rw [Nat.card_Ico] at h1
        exact h1
      have hcov : Y ⊆ Y' ∪ Y.filter (fun i => q.1 ≤ i.1) ∪
          Y.filter (fun i => a ≤ i.1 ∧ i.1 < q.1) := by
        intro i hi
        simp only [Finset.mem_union, Finset.mem_filter, Y']
        by_cases h1 : i.1 < a
        · left; left; exact ⟨hi, h1⟩
        · by_cases h2 : q.1 ≤ i.1
          · left; right; exact ⟨hi, h2⟩
          · right; exact ⟨hi, by omega, by omega⟩
      have hle := Finset.card_le_card hcov
      have hu1 := Finset.card_union_le (Y' ∪ Y.filter (fun i => q.1 ≤ i.1))
        (Y.filter (fun i => a ≤ i.1 ∧ i.1 < q.1))
      have hu2 := Finset.card_union_le Y' (Y.filter (fun i => q.1 ≤ i.1))
      omega
    rcases exists_prefix_card X' hk (by omega) with ⟨p', hp'⟩
    rcases exists_suffix_card Y' hk (by omega) with ⟨q', hq'⟩
    let S := X'.filter (fun i => i.1 ≤ p'.1)
    let T := Y'.filter (fun i => q'.1 ≤ i.1)
    let M₁ := Finset.univ.filter (fun i : Fin L => p'.1 < i.1)
    let M₂ := Finset.univ.filter (fun i : Fin L => i.1 < q'.1)
    have hS_card : S.card = k := hp'
    have hT_card : T.card = k := hq'
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    rcases hS_ne with ⟨iS, hiS⟩
    rcases hT_ne with ⟨iT, hiT⟩
    simp only [S, X', Finset.mem_filter] at hiS
    simp only [T, Y', Finset.mem_filter] at hiT
    have hqp' : q'.1 < a ∧ a ≤ b ∧ b < p'.1 := ⟨by omega, by omega, by omega⟩
    have hM_disj : Disjoint M₁ M₂ := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [M₁, M₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega
    have hM1_card : k ≤ M₁.card := by
      have hsub : X'.filter (fun i => p'.1 < i.1) ⊆ M₁ := by
        intro i hi; simp only [M₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
      have hpart : X'.card = S.card + (X'.filter (fun i => p'.1 < i.1)).card := by
        have h := Finset.filter_card_add_filter_neg_card_eq_card (s := X') (fun i => i.1 ≤ p'.1)
        have heq : X'.filter (fun i => ¬ i.1 ≤ p'.1) = X'.filter (fun i => p'.1 < i.1) := by
          ext i; simp [not_le]
        rw [heq] at h
        exact h.symm
      have hle := Finset.card_le_card hsub
      omega
    have hM2_card : k ≤ M₂.card := by
      have hsub : Y'.filter (fun i => i.1 < q'.1) ⊆ M₂ := by
        intro i hi; simp only [M₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
      have hpart : Y'.card = T.card + (Y'.filter (fun i => i.1 < q'.1)).card := by
        have h := Finset.filter_card_add_filter_neg_card_eq_card (s := Y') (fun i => q'.1 ≤ i.1)
        have heq : Y'.filter (fun i => ¬ q'.1 ≤ i.1) = Y'.filter (fun i => i.1 < q'.1) := by
          ext i; simp [not_le]
        rw [heq] at h
        exact h.symm
      have hle := Finset.card_le_card hsub
      omega
    refine ⟨S, M₁ ∪ M₂, T,
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
      by omega, by rw [Finset.card_union_of_disjoint hM_disj]; omega, by omega, ?_⟩
    intro a₂ ha₂ a₃ ha₃ a₄ ha₄
    simp only [S, X', Finset.mem_filter] at ha₂
    simp only [T, Y', Finset.mem_filter] at ha₄
    simp only [Finset.mem_union, M₁, M₂, Finset.mem_filter, Finset.mem_univ, true_and] at ha₃
    rcases ha₃ with h1 | h2
    · right; right; exact ⟨by omega, by omega⟩
    · right; left; exact ⟨by omega, by omega⟩

end Cycles

end ErdosFaberLovasz.Impl.Thm39MergeL45.PermCycles
