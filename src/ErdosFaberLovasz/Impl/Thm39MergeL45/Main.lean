import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Impl.Thm39MergeL45.PermCycles
import ErdosFaberLovasz.Impl.Thm39MergeL45.SuperregMerge

/-!
# Proof of Osthus–Staden Lemma 4.5 (`Lemma45Statement`)

Merges a 1-factor `F` into a directed Hamilton cycle `C ⊆ F ∪ G` by replacing `F` on the
`(ε, d)`-superregular pairs `(V_i, V_{i+1})` for `i ∈ J` using Hall's theorem, path
contraction, local 3- or 4-switch cycle merging (`SuperregMerge.exists_local_merge`), and
the winding-path hypothesis (`HasWindingPath`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ErdosFaberLovasz.Impl.Thm39MergeL45.Main

open scoped BigOperators
open Finset
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Impl.Thm39MergeL45.PermCycles
open ErdosFaberLovasz.Impl.Thm39MergeL45.SuperregMerge

/-! ### Helper lemmas for 1-factors, cyclic clusters, and Hamilton cycles -/

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A 1-factor `F` induces a permutation `fF : Equiv.Perm V` with `(u, v) ∈ F ↔ fF u = v`. -/
lemma oneFactor_to_perm {F : Finset (V × V)} (hF : IsOneFactor F) :
    ∃ fF : Equiv.Perm V, ∀ u v : V, (u, v) ∈ F ↔ fF u = v := by
  have hout : ∀ u : V, ∃! v : V, (u, v) ∈ F := by
    intro u
    have hcard : (F.filter (fun a => a.1 = u)).card = 1 := (hF.1 u).1
    rcases Finset.card_eq_one.mp hcard with ⟨⟨u', v⟩, hsing⟩
    have hmem : (u', v) ∈ F.filter (fun a => a.1 = u) := by rw [hsing]; simp
    simp only [Finset.mem_filter] at hmem
    rcases hmem with ⟨huvF, hu'⟩
    rw [hu'] at huvF hsing
    refine ⟨v, huvF, fun w hw => ?_⟩
    have hwm : (u, w) ∈ F.filter (fun a => a.1 = u) := Finset.mem_filter.mpr ⟨hw, rfl⟩
    rw [hsing, Finset.mem_singleton] at hwm
    exact congrArg Prod.snd hwm
  have hin : ∀ v : V, ∃! u : V, (u, v) ∈ F := by
    intro v
    have hcard : (F.filter (fun a => a.2 = v)).card = 1 := (hF.1 v).2
    rcases Finset.card_eq_one.mp hcard with ⟨⟨u, v'⟩, hsing⟩
    have hmem : (u, v') ∈ F.filter (fun a => a.2 = v) := by rw [hsing]; simp
    simp only [Finset.mem_filter] at hmem
    rcases hmem with ⟨huvF, hv'⟩
    rw [hv'] at huvF hsing
    refine ⟨u, huvF, fun w hw => ?_⟩
    have hwm : (w, v) ∈ F.filter (fun a => a.2 = v) := Finset.mem_filter.mpr ⟨hw, rfl⟩
    rw [hsing, Finset.mem_singleton] at hwm
    exact congrArg Prod.fst hwm
  choose f hf_mem hf_uniq using hout
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ h
    rcases hin (f u₂) with ⟨u, _, hu_uniq⟩
    have h1 : u₁ = u := hu_uniq u₁ (h ▸ hf_mem u₁)
    have h2 : u₂ = u := hu_uniq u₂ (hf_mem u₂)
    exact h1.trans h2.symm
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  refine ⟨Equiv.ofBijective f hf_bij, fun u v => ?_⟩
  constructor
  · intro huv; exact (hf_uniq u v huv).symm
  · intro huv; rw [← huv]; exact hf_mem u

/-- Reachability in a 1-factor `F` is equivalent to iterating its permutation `fF`. -/
lemma reflTransGen_iff_iterate {F : Finset (V × V)} {fF : Equiv.Perm V}
    (hfF : ∀ u v : V, (u, v) ∈ F ↔ fF u = v) (u v : V) :
    Relation.ReflTransGen (fun x y => (x, y) ∈ F) u v ↔ ∃ n : ℕ, (fF^[n]) u = v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨n, rfl⟩
      rw [hfF] at hstep
      exact ⟨n + 1, by rw [Function.iterate_succ_apply', hstep]⟩
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Relation.ReflTransGen.tail ih ((hfF _ _).mpr rfl)

/-- A single-cycle permutation on `V` (with `3 ≤ |V|`) yields a directed Hamilton cycle. -/
lemma isDirHamiltonCycle_of_single_cycle {D : Finset (V × V)} (hn : 3 ≤ Fintype.card V)
    (f : Equiv.Perm V) (hsub : ∀ v : V, (v, f v) ∈ D)
    (hsingle : ∀ u v : V, SameCycle f u v) :
    IsDirHamiltonCycle D (Finset.univ.image (fun v => (v, f v))) := by
  refine ⟨hn, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨v, _, rfl⟩
    exact hsub v
  · have hpos : 0 < Fintype.card V := by omega
    have hne : Nonempty V := Fintype.card_pos_iff.mp hpos
    obtain ⟨v₀⟩ := hne
    have hcc : cycleClass f v₀ = Finset.univ := by
      ext v
      simp only [mem_cycleClass, Finset.mem_univ, iff_true]
      exact hsingle v₀ v
    have hL : cycleLen f v₀ = Fintype.card V := by
      have h1 : (Finset.univ : Finset (Fin (cycleLen f v₀))).card = (Finset.univ : Finset V).card := by
        refine Finset.card_bij (fun (i : Fin (cycleLen f v₀)) _ => (f^[i.1]) v₀)
          (fun _ _ => Finset.mem_univ _)
          (fun i _ j _ hij => Fin.ext (iterate_inj_on_lt_cycleLen f v₀ i.2 j.2 hij))
          (fun v _ => ?_)
        rcases hsingle v₀ v with ⟨n, rfl⟩
        refine ⟨⟨n % cycleLen f v₀, Nat.mod_lt n (cycleLen_pos f v₀)⟩, Finset.mem_univ _, ?_⟩
        exact (iterate_mod_cycleLen f v₀ n).symm
      simpa only [Finset.card_univ, Fintype.card_fin] using h1
    let g : Fin (Fintype.card V) → V := fun i => (f^[i.1]) v₀
    have hg_inj : Function.Injective g := by
      intro i j hij
      exact Fin.ext (iterate_inj_on_lt_cycleLen f v₀
        (lt_of_lt_of_eq i.2 hL.symm) (lt_of_lt_of_eq j.2 hL.symm) hij)
    have hg_bij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp⟩
    let eqv : Fin (Fintype.card V) ≃ V := Equiv.ofBijective g hg_bij
    refine ⟨eqv, ?_⟩
    ext ⟨u, v⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, dirCycleEdge]
    constructor
    · rintro ⟨w, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      refine ⟨eqv.symm w, ?_⟩
      have h1 : eqv (eqv.symm w) = w := eqv.apply_symm_apply w
      have h2 : eqv ⟨((eqv.symm w).1 + 1) % Fintype.card V, Nat.mod_lt _ hpos⟩ = f w := by
        change (f^[((eqv.symm w).1 + 1) % Fintype.card V]) v₀ = f w
        have hmod : ((eqv.symm w).1 + 1) % Fintype.card V =
            ((eqv.symm w).1 + 1) % cycleLen f v₀ := by rw [hL]
        rw [hmod, ← iterate_mod_cycleLen f v₀ ((eqv.symm w).1 + 1),
            Function.iterate_succ_apply']
        exact congrArg f h1
      exact Prod.ext h1 h2
    · rintro ⟨i, h⟩
      refine ⟨eqv i, ?_⟩
      have h2 : eqv ⟨(i.1 + 1) % Fintype.card V, Nat.mod_lt _ hpos⟩ = f (eqv i) := by
        change (f^[(i.1 + 1) % Fintype.card V]) v₀ = f ((f^[i.1]) v₀)
        have hmod : (i.1 + 1) % Fintype.card V = (i.1 + 1) % cycleLen f v₀ := by rw [hL]
        rw [hmod, ← iterate_mod_cycleLen f v₀ (i.1 + 1), Function.iterate_succ_apply']
      rw [h2] at h
      exact h

/-- `cycSucc hk` is a bijection on `Fin k`. -/
lemma cycSucc_bijective {k : ℕ} (hk : 0 < k) : Function.Bijective (cycSucc hk) := by
  have hinj : Function.Injective (cycSucc hk) := by
    intro a b h
    have hval : (a.1 + 1) % k = (b.1 + 1) % k := congrArg Fin.val h
    have ha : a.1 < k := a.2
    have hb : b.1 < k := b.2
    apply Fin.ext
    by_cases ha1 : a.1 + 1 < k <;> by_cases hb1 : b.1 + 1 < k
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hval; omega
    · have : b.1 + 1 = k := by omega
      rw [Nat.mod_eq_of_lt ha1, this, Nat.mod_self] at hval; omega
    · have : a.1 + 1 = k := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hval; omega
    · omega
  exact Finite.injective_iff_bijective.mp hinj

/-- Cyclic distance after `t` steps of `cycSucc`. -/
lemma cycSucc_iterate_val {k : ℕ} (hk : 0 < k) (i : Fin k) (t : ℕ) :
    ((cycSucc hk)^[t] i).1 = (i.1 + t) % k := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    change (((cycSucc hk)^[t] i).1 + 1) % k = (i.1 + (t + 1)) % k
    rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

lemma cycDist_self {k : ℕ} (hk : 0 < k) (a : Fin k) : cycDist k a a = 0 := by
  simp [cycDist, Nat.add_sub_cancel_left]

lemma cycDist_lt {k : ℕ} (hk : 0 < k) (a b : Fin k) : cycDist k a b < k :=
  Nat.mod_lt _ hk

lemma cycSucc_iterate_cycDist {k : ℕ} (hk : 0 < k) (a b : Fin k) :
    (cycSucc hk)^[cycDist k a b] a = b := by
  apply Fin.ext
  rw [cycSucc_iterate_val hk a (cycDist k a b)]
  simp only [cycDist]
  have ha : a.1 < k := a.2
  have hb : b.1 < k := b.2
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : a.1 + (b.1 + k - a.1) = b.1 + k := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

lemma cycDist_cycSucc_iterate {k : ℕ} (hk : 0 < k) (a : Fin k) {t : ℕ} (ht : t < k) :
    cycDist k a ((cycSucc hk)^[t] a) = t := by
  simp only [cycDist, cycSucc_iterate_val hk a t]
  have ha : a.1 < k := a.2
  by_cases h : a.1 + t < k
  · rw [Nat.mod_eq_of_lt h]
    have h1 : a.1 + t + k - a.1 = t + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · have hmod : (a.1 + t) % k = a.1 + t - k := by
      have h2 : a.1 + t = (a.1 + t - k) + k := by omega
      conv_lhs => rw [h2]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h1 : a.1 + t - k + k - a.1 = t := by omega
    rw [h1, Nat.mod_eq_of_lt ht]

/-- If `a ≠ b` and `cycDist k (cycSucc hk a) c ≤ cycDist k (cycSucc hk a) b`, then
`cycDist k c b < cycDist k a b`. -/
lemma cycDist_step_lt {k : ℕ} (hk : 0 < k) {a b c : Fin k}
    (hab : a ≠ b)
    (hle : cycDist k (cycSucc hk a) c ≤ cycDist k (cycSucc hk a) b) :
    cycDist k c b < cycDist k a b := by
  set d_ab := cycDist k (cycSucc hk a) b
  set d_ac := cycDist k (cycSucc hk a) c
  have hd_ab_lt : d_ab < k := cycDist_lt hk _ _
  have h1 : cycDist k a b = d_ab + 1 := by
    have hb_eq : b = (cycSucc hk)^[d_ab + 1] a := by
      rw [Function.iterate_succ_apply, cycSucc_iterate_cycDist hk (cycSucc hk a) b]
    have hlt : d_ab + 1 < k := by
      by_contra hge
      have heq : d_ab = k - 1 := by omega
      have : (cycSucc hk)^[k] a = b := by
        have h' : d_ab + 1 = k := by omega
        exact (congrArg (fun n => (cycSucc hk)^[n] a) h'.symm).trans hb_eq.symm
      have ha_eq : (cycSucc hk)^[k] a = a := by
        apply Fin.ext
        rw [cycSucc_iterate_val hk a k, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
      exact hab (ha_eq.symm.trans this)
    rw [hb_eq, cycDist_cycSucc_iterate hk a hlt]
  have h2 : cycDist k c b = d_ab - d_ac := by
    have hc_eq : c = (cycSucc hk)^[d_ac] (cycSucc hk a) := (cycSucc_iterate_cycDist hk _ _).symm
    have hb_eq : b = (cycSucc hk)^[d_ab - d_ac] c := by
      rw [hc_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
      exact (cycSucc_iterate_cycDist hk _ _).symm
    rw [hb_eq, cycDist_cycSucc_iterate hk c (by omega)]
  omega

/-- Transport `IsSuperregular` along bijections on the two vertex classes. -/
lemma isSuperregular_transfer
    {V T : Type} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
    {ε d : ℝ} {G : Finset (V × V)} {A B : Finset V}
    (hreg : IsSuperregular ε d G A B)
    {A' B' : Finset T} {H : Finset (T × T)}
    (eA : {x // x ∈ A'} ≃ {a // a ∈ A})
    (eB : {y // y ∈ B'} ≃ {b // b ∈ B})
    (hH : ∀ x : {x // x ∈ A'}, ∀ y : {y // y ∈ B'}, (x.1, y.1) ∈ H ↔ ((eA x).1, (eB y).1) ∈ G) :
    IsSuperregular ε d H A' B' := by
  have hA_card : A'.card = A.card := by
    have h1 := Fintype.card_congr eA
    simpa only [Fintype.card_coe] using h1
  have hB_card : B'.card = B.card := by
    have h1 := Fintype.card_congr eB
    simpa only [Fintype.card_coe] using h1
  -- Lift subsets `X' ⊆ A'` to `X ⊆ A` and `Y' ⊆ B'` to `Y ⊆ B` preserving `card` and `pairArcCard`.
  have hpair : ∀ (X' Y' : Finset T) (hX' : X' ⊆ A') (hY' : Y' ⊆ B'),
      ∃ (X Y : Finset V), X ⊆ A ∧ Y ⊆ B ∧ X.card = X'.card ∧ Y.card = Y'.card ∧
        pairArcCard H X' Y' = pairArcCard G X Y := by
    intro X' Y' hX' hY'
    let X : Finset V := (X'.attach).image (fun x => (eA ⟨x.1, hX' x.2⟩).1)
    let Y : Finset V := (Y'.attach).image (fun y => (eB ⟨y.1, hY' y.2⟩).1)
    have hX_sub : X ⊆ A := by
      intro a ha; rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩; exact (eA _).2
    have hY_sub : Y ⊆ B := by
      intro b hb; rcases Finset.mem_image.mp hb with ⟨y, _, rfl⟩; exact (eB _).2
    have hX_inj : Function.Injective (fun x : {x // x ∈ X'} => (eA ⟨x.1, hX' x.2⟩).1) := by
      intro x₁ x₂ h
      have h1 : eA ⟨x₁.1, hX' x₁.2⟩ = eA ⟨x₂.1, hX' x₂.2⟩ := Subtype.ext h
      have h2 := eA.injective h1
      have hval : x₁.1 = x₂.1 := congrArg (fun (z : {x // x ∈ A'}) => z.1) h2
      exact Subtype.ext hval
    have hY_inj : Function.Injective (fun y : {y // y ∈ Y'} => (eB ⟨y.1, hY' y.2⟩).1) := by
      intro y₁ y₂ h
      have h1 : eB ⟨y₁.1, hY' y₁.2⟩ = eB ⟨y₂.1, hY' y₂.2⟩ := Subtype.ext h
      have h2 := eB.injective h1
      have hval : y₁.1 = y₂.1 := congrArg (fun (z : {y // y ∈ B'}) => z.1) h2
      exact Subtype.ext hval
    have hX_card : X.card = X'.card := by
      rw [Finset.card_image_of_injective _ hX_inj, Finset.card_attach]
    have hY_card : Y.card = Y'.card := by
      rw [Finset.card_image_of_injective _ hY_inj, Finset.card_attach]
    refine ⟨X, Y, hX_sub, hY_sub, hX_card, hY_card, ?_⟩
    rw [pairArcCard, pairArcCard]
    refine Finset.card_bij
      (fun p hp =>
        let h := Finset.mem_filter.mp hp
        ((eA ⟨p.1, hX' h.2.1⟩).1, (eB ⟨p.2, hY' h.2.2⟩).1)) ?_ ?_ ?_
    · intro p hp
      have h := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨(hH ⟨p.1, hX' h.2.1⟩ ⟨p.2, hY' h.2.2⟩).mp h.1, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨⟨p.1, h.2.1⟩, Finset.mem_attach _ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨p.2, h.2.2⟩, Finset.mem_attach _ _, rfl⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := Finset.mem_filter.mp hp₁
      have h2 := Finset.mem_filter.mp hp₂
      have he1 := congrArg Prod.fst heq
      have he2 := congrArg Prod.snd heq
      have hx : p₁.1 = p₂.1 :=
        congrArg Subtype.val (eA.injective (Subtype.ext he1))
      have hy : p₁.2 = p₂.2 :=
        congrArg Subtype.val (eB.injective (Subtype.ext he2))
      exact Prod.ext hx hy
    · intro q hq
      have h := Finset.mem_filter.mp hq
      rcases Finset.mem_image.mp h.2.1 with ⟨x, _, hx⟩
      rcases Finset.mem_image.mp h.2.2 with ⟨y, _, hy⟩
      have hqG : ((eA ⟨x.1, hX' x.2⟩).1, (eB ⟨y.1, hY' y.2⟩).1) ∈ G := by
        rw [hx, hy]; exact h.1
      have hxyH : (x.1, y.1) ∈ H := (hH ⟨x.1, hX' x.2⟩ ⟨y.1, hY' y.2⟩).mpr hqG
      refine ⟨(x.1, y.1), Finset.mem_filter.mpr ⟨hxyH, x.2, y.2⟩, ?_⟩
      exact Prod.ext hx hy
  have hdens_AB : pairDensity H A' B' = pairDensity G A B := by
    rcases hpair A' B' (Finset.Subset.refl _) (Finset.Subset.refl _) with
      ⟨X, Y, hXA, hYB, hXc, hYc, harc⟩
    have hXeq : X = A := Finset.eq_of_subset_of_card_le hXA (by omega)
    have hYeq : Y = B := Finset.eq_of_subset_of_card_le hYB (by omega)
    rw [hXeq, hYeq] at harc
    simp only [pairDensity, harc, hA_card, hB_card]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro X' Y' hX' hY' hXc hYc
    rcases hpair X' Y' hX' hY' with ⟨X, Y, hXA, hYB, hXeq, hYeq, harc⟩
    have hdens_XY : pairDensity H X' Y' = pairDensity G X Y := by
      simp only [pairDensity, harc, hXeq, hYeq]
    rw [hdens_AB, hdens_XY]
    exact hreg.1.1 X Y hXA hYB (by rw [hXeq, ← hA_card]; exact hXc) (by rw [hYeq, ← hB_card]; exact hYc)
  · rw [hdens_AB]; exact hreg.1.2
  · intro x hx
    have harc : pairArcCard H {x} B' = pairArcCard G {(eA ⟨x, hx⟩).1} B := by
      rw [pairArcCard_singleton_left, pairArcCard_singleton_left]
      refine Finset.card_bij (fun y hy => (eB ⟨y, (Finset.mem_filter.mp hy).1⟩).1) ?_ ?_ ?_
      · intro y hy
        have h := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨(eB ⟨y, h.1⟩).2, (hH ⟨x, hx⟩ ⟨y, h.1⟩).mp h.2⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        exact congrArg Subtype.val (eB.injective (Subtype.ext heq))
      · intro b hb
        have h := Finset.mem_filter.mp hb
        let y := eB.symm ⟨b, h.1⟩
        refine ⟨y.1, Finset.mem_filter.mpr ⟨y.2, ?_⟩, ?_⟩
        · have hG : ((eA ⟨x, hx⟩).1, (eB y).1) ∈ G := by
            have hyb : (eB y).1 = b := congrArg Subtype.val (eB.apply_symm_apply ⟨b, h.1⟩)
            rw [hyb]; exact h.2
          exact (hH ⟨x, hx⟩ y).mpr hG
        · exact congrArg Subtype.val (eB.apply_symm_apply ⟨b, h.1⟩)
    rw [harc, hB_card]
    exact hreg.2.1 _ (eA ⟨x, hx⟩).2
  · intro y hy
    have harc : pairArcCard H A' {y} = pairArcCard G A {(eB ⟨y, hy⟩).1} := by
      rw [pairArcCard_singleton_right, pairArcCard_singleton_right]
      refine Finset.card_bij (fun x hx => (eA ⟨x, (Finset.mem_filter.mp hx).1⟩).1) ?_ ?_ ?_
      · intro x hx
        have h := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨(eA ⟨x, h.1⟩).2, (hH ⟨x, h.1⟩ ⟨y, hy⟩).mp h.2⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        exact congrArg Subtype.val (eA.injective (Subtype.ext heq))
      · intro a ha
        have h := Finset.mem_filter.mp ha
        let x := eA.symm ⟨a, h.1⟩
        refine ⟨x.1, Finset.mem_filter.mpr ⟨x.2, ?_⟩, ?_⟩
        · have hG : ((eA x).1, (eB ⟨y, hy⟩).1) ∈ G := by
            have hxa : (eA x).1 = a := congrArg Subtype.val (eA.apply_symm_apply ⟨a, h.1⟩)
            rw [hxa]; exact h.2
          exact (hH x ⟨y, hy⟩).mpr hG
        · exact congrArg Subtype.val (eA.apply_symm_apply ⟨a, h.1⟩)
    rw [harc, hA_card]
    exact hreg.2.2 _ (eB ⟨y, hy⟩).2

end Helpers

/-! ### Main proof of Osthus–Staden Lemma 4.5 -/

set_option maxHeartbeats 800000 in
/-- **Lemma 4.5 of Osthus–Staden** (`Lemma45Statement`). -/
theorem lemma45 : Lemma45Statement := by
  intro ε d hε hε1 hd hd1 hεd
  refine ⟨max 3 (Nat.ceil ((5 : ℝ) / ε) + 1), le_max_left _ _, ?_⟩
  intro m hm V _ _ k hk hk3 Vc hcover J G F hG_reg hF hF_match hreach hwinding
  have hm3 : 3 ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : 1 ≤ m := by omega
  have hm_div : (5 : ℝ) / ε ≤ (m : ℝ) := by
    have h1 : Nat.ceil ((5 : ℝ) / ε) ≤ m := by
      have := le_trans (le_max_right 3 (Nat.ceil ((5 : ℝ) / ε) + 1)) hm
      omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hVc_uniq : ∀ i j : Fin k, ∀ v : V, v ∈ Vc i → v ∈ Vc j → i = j := by
    intro i j v hi hj
    by_contra hne
    exact Finset.disjoint_left.mp (hcover.2.1 i j hne) hi hj
  have hV_card : Fintype.card V = k * m := by
    have huniv : (Finset.univ : Finset (Fin k)).biUnion Vc = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact hcover.2.2 v
    have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint Vc := by
      intro i _ j _ hne; exact hcover.2.1 i j hne
    have h1 : (Finset.univ : Finset V).card = ∑ i : Fin k, (Vc i).card := by
      rw [← huniv, Finset.card_biUnion hdisj]
    simp only [Finset.card_univ, hcover.1, Finset.sum_const, smul_eq_mul, Fintype.card_fin] at h1
    exact h1
  have hV_ge3 : 3 ≤ Fintype.card V := by
    rw [hV_card]; nlinarith
  have hJ_ne : J.Nonempty := by
    have hne0 : (Vc ⟨0, hk⟩).Nonempty := Finset.card_pos.mp (by rw [hcover.1 ⟨0, hk⟩]; omega)
    rcases hne0 with ⟨v₀, _⟩
    rcases hreach v₀ with ⟨_, _, i, hiJ, _⟩
    exact ⟨i, hiJ⟩
  rcases oneFactor_to_perm hF with ⟨fF, hfF⟩
  -- Define the junction sets `Tset = ⋃_{i ∈ J} Vc i` and `Sset = ⋃_{i ∈ J} Vc (i + 1)`.
  let Tset : Finset V := J.biUnion Vc
  let Sset : Finset V := J.biUnion (fun i => Vc (cycSucc hk i))
  let T := {x : V // x ∈ Tset}
  let S := {y : V // y ∈ Sset}
  have hcard_T : Fintype.card T = J.card * m := by
    rw [Fintype.card_coe]
    have hdisj : (J : Set (Fin k)).PairwiseDisjoint Vc := by
      intro i _ j _ hne; exact hcover.2.1 i j hne
    rw [Finset.card_biUnion hdisj]
    simp [hcover.1]
  have hcard_S : Fintype.card S = J.card * m := by
    rw [Fintype.card_coe]
    have hdisj : (J : Set (Fin k)).PairwiseDisjoint (fun i => Vc (cycSucc hk i)) := by
      intro i _ j _ hne
      exact hcover.2.1 _ _ (fun h => hne ((cycSucc_bijective hk).1 h))
    rw [Finset.card_biUnion hdisj]
    simp [hcover.1]
  have hfF_T : ∀ x : V, x ∈ Tset → fF x ∈ Sset := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, hiJ, hxi⟩
    rcases (hF_match i hiJ).1 x hxi with ⟨b, ⟨hb, hxbF⟩, _⟩
    have hfb : fF x = b := (hfF x b).mp hxbF
    rw [hfb]
    exact Finset.mem_biUnion.mpr ⟨i, hiJ, hb⟩
  have hfF_inv_S : ∀ y : V, y ∈ Sset → fF.symm y ∈ Tset := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨i, hiJ, hyi⟩
    rcases (hF_match i hiJ).2 y hyi with ⟨a, ⟨ha, hayF⟩, _⟩
    have hfa : fF a = y := (hfF a y).mp hayF
    have hinv : fF.symm y = a := by rw [← hfa, Equiv.symm_apply_apply]
    rw [hinv]
    exact Finset.mem_biUnion.mpr ⟨i, hiJ, ha⟩
  -- Path contraction `π : S ≃ T` via first-hit time of `fF` into `Tset`.
  have hex_hit : ∀ v : V, ∃ n : ℕ, (fF^[n]) v ∈ Tset := by
    intro v
    rcases hreach v with ⟨u, huv, i, hiJ, hui⟩
    rcases (reflTransGen_iff_iterate hfF v u).mp huv with ⟨n, rfl⟩
    exact ⟨n, Finset.mem_biUnion.mpr ⟨i, hiJ, hui⟩⟩
  let hitTime : V → ℕ := fun v => Nat.find (hex_hit v)
  have hitTime_mem : ∀ v : V, (fF^[hitTime v]) v ∈ Tset := fun v => Nat.find_spec (hex_hit v)
  have hitTime_min : ∀ v : V, ∀ j < hitTime v, (fF^[j]) v ∉ Tset :=
    fun v j hj => Nat.find_min (hex_hit v) hj
  let πFun : S → T := fun y => ⟨(fF^[hitTime y.1]) y.1, hitTime_mem y.1⟩
  have hπ_inj_aux : ∀ y₁ y₂ : S, πFun y₁ = πFun y₂ → hitTime y₁.1 ≤ hitTime y₂.1 → y₁ = y₂ := by
    intro y₁ y₂ h hle
    have hval : (fF^[hitTime y₁.1]) y₁.1 = (fF^[hitTime y₂.1]) y₂.1 := congrArg Subtype.val h
    by_cases hlt : hitTime y₁.1 < hitTime y₂.1
    · exfalso
      set d := hitTime y₂.1 - hitTime y₁.1
      have hd_pos : 0 < d := by omega
      have h1 : (fF^[hitTime y₁.1]) y₁.1 = (fF^[hitTime y₁.1]) ((fF^[d]) y₂.1) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle]; exact hval
      have hy1 : y₁.1 = (fF^[d]) y₂.1 := (fF.bijective.iterate (hitTime y₁.1)).1 h1
      have hy1' : y₁.1 = fF ((fF^[d - 1]) y₂.1) := by
        have hd1 : d = (d - 1) + 1 := by omega
        have hstep : (fF^[d]) y₂.1 = fF ((fF^[d - 1]) y₂.1) := by
          conv_lhs => rw [hd1]
          exact Function.iterate_succ_apply' fF (d - 1) y₂.1
        exact hy1.trans hstep
      have hprev : (fF^[d - 1]) y₂.1 = fF.symm y₁.1 := by
        rw [hy1', Equiv.symm_apply_apply]
      have hmem : (fF^[d - 1]) y₂.1 ∈ Tset := by
        rw [hprev]; exact hfF_inv_S y₁.1 y₁.2
      exact hitTime_min y₂.1 (d - 1) (by omega) hmem
    · have heq : hitTime y₁.1 = hitTime y₂.1 := by omega
      rw [heq] at hval
      exact Subtype.ext ((fF.bijective.iterate (hitTime y₂.1)).1 hval)
  have hπ_inj : Function.Injective πFun := by
    intro y₁ y₂ h
    rcases le_total (hitTime y₁.1) (hitTime y₂.1) with hle | hle
    · exact hπ_inj_aux y₁ y₂ h hle
    · exact (hπ_inj_aux y₂ y₁ h.symm hle).symm
  let π : S ≃ T :=
    Equiv.ofBijective πFun
      ((Fintype.bijective_iff_injective_and_card πFun).mpr ⟨hπ_inj, by rw [hcard_S, hcard_T]⟩)
  -- Valid matching families `M : T ≃ S` respecting `(Vc i, Vc (i+1))` and contained in `G`.
  let ValidM (M : T ≃ S) : Prop :=
    (∀ i ∈ J, ∀ x : T, x.1 ∈ Vc i → (M x).1 ∈ Vc (cycSucc hk i)) ∧
    (∀ x : T, (x.1, (M x).1) ∈ G)
  -- Step 1: Initial valid matching `M₀ : T ≃ S` via Hall's theorem on each `i ∈ J`.
  have hex_M0 : ∃ M₀ : T ≃ S, ValidM M₀ := by
    have hHall : ∀ i : {i // i ∈ J},
        ∃ Mi : {a // a ∈ Vc i.1} ≃ {b // b ∈ Vc (cycSucc hk i.1)},
          ∀ a : {a // a ∈ Vc i.1}, (a.1, (Mi a).1) ∈ G := by
      intro i
      exact exists_perfectMatching_of_superregular hε hd hεd hm_pos
        (hcover.1 i.1) (hcover.1 (cycSucc hk i.1)) (hG_reg i.1 i.2)
    choose Mi hMi using hHall
    let clOfT : T → {i // i ∈ J} := fun x =>
      let h := Finset.mem_biUnion.mp x.2
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩
    have hcl_mem : ∀ x : T, x.1 ∈ Vc (clOfT x).1 := fun x =>
      (Classical.choose_spec (Finset.mem_biUnion.mp x.2)).2
    let M0Fun : T → S := fun x =>
      ⟨(Mi (clOfT x) ⟨x.1, hcl_mem x⟩).1,
        Finset.mem_biUnion.mpr ⟨(clOfT x).1, (clOfT x).2, (Mi (clOfT x) ⟨x.1, hcl_mem x⟩).2⟩⟩
    have hM0_inj : Function.Injective M0Fun := by
      intro x₁ x₂ h
      have hval : (Mi (clOfT x₁) ⟨x₁.1, hcl_mem x₁⟩).1 =
                  (Mi (clOfT x₂) ⟨x₂.1, hcl_mem x₂⟩).1 := congrArg Subtype.val h
      have hmem1 : (Mi (clOfT x₁) ⟨x₁.1, hcl_mem x₁⟩).1 ∈ Vc (cycSucc hk (clOfT x₁).1) :=
        (Mi (clOfT x₁) ⟨x₁.1, hcl_mem x₁⟩).2
      have hmem2 : (Mi (clOfT x₁) ⟨x₁.1, hcl_mem x₁⟩).1 ∈ Vc (cycSucc hk (clOfT x₂).1) :=
        hval ▸ (Mi (clOfT x₂) ⟨x₂.1, hcl_mem x₂⟩).2
      have hcl_eq : clOfT x₁ = clOfT x₂ :=
        Subtype.ext ((cycSucc_bijective hk).1 (hVc_uniq _ _ _ hmem1 hmem2))
      have hMi_inj : ∀ (c₁ c₂ : {i // i ∈ J}) (hc : c₁ = c₂)
          (a₁ : {a // a ∈ Vc c₁.1}) (a₂ : {a // a ∈ Vc c₂.1}),
          (Mi c₁ a₁).1 = (Mi c₂ a₂).1 → a₁.1 = a₂.1 := by
        rintro c _ rfl a₁ a₂ h
        exact congrArg Subtype.val ((Mi c).injective (Subtype.ext h))
      have hx_eq : x₁.1 = x₂.1 :=
        hMi_inj (clOfT x₁) (clOfT x₂) hcl_eq ⟨x₁.1, hcl_mem x₁⟩ ⟨x₂.1, hcl_mem x₂⟩ hval
      exact Subtype.ext hx_eq
    let M₀ : T ≃ S :=
      Equiv.ofBijective M0Fun
        ((Fintype.bijective_iff_injective_and_card M0Fun).mpr ⟨hM0_inj, by rw [hcard_T, hcard_S]⟩)
    refine ⟨M₀, ?_, ?_⟩
    · intro i hiJ x hxi
      have hcl : (clOfT x).1 = i := hVc_uniq _ _ x.1 (hcl_mem x) hxi
      have hmem : (M₀ x).1 ∈ Vc (cycSucc hk (clOfT x).1) :=
        (Mi (clOfT x) ⟨x.1, hcl_mem x⟩).2
      rwa [hcl] at hmem
    · intro x
      exact hMi (clOfT x) ⟨x.1, hcl_mem x⟩
  -- Step 2: Global merging induction — minimize `numCycles (M.trans π)` until every `Vc i` (`i ∈ J`)
  -- lies in a single cycle of `M.trans π`.
  have hex_mono : ∃ M : T ≃ S, ValidM M ∧
      ∀ i ∈ J, ∀ u v : T, u.1 ∈ Vc i → v.1 ∈ Vc i → SameCycle (M.trans π) u v := by
    have hind : ∀ n : ℕ, ∀ M : T ≃ S, ValidM M → numCycles (M.trans π) = n →
        ∃ M' : T ≃ S, ValidM M' ∧
          ∀ i ∈ J, ∀ u v : T, u.1 ∈ Vc i → v.1 ∈ Vc i → SameCycle (M'.trans π) u v := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro M hM hn
        by_cases hmono : ∀ i ∈ J, ∀ u v : T, u.1 ∈ Vc i → v.1 ∈ Vc i → SameCycle (M.trans π) u v
        · exact ⟨M, hM, hmono⟩
        · push_neg at hmono
          rcases hmono with ⟨i, hiJ, u, v, hui, hvi, huv⟩
          let Ai : Finset T := Finset.univ.filter (fun x : T => x.1 ∈ Vc i)
          let Hi : Finset (T × T) :=
            Finset.univ.filter (fun p : T × T => p.1 ∈ Ai ∧ p.2 ∈ Ai ∧ (p.1.1, (M p.2).1) ∈ G)
          -- Bijections `eA : Ai ≃ Vc i` and `eB : Ai ≃ Vc (cycSucc hk i)` via `M`.
          let eA : {x : T // x ∈ Ai} ≃ {a : V // a ∈ Vc i} :=
            { toFun := fun x => ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
              invFun := fun a =>
                ⟨⟨a.1, Finset.mem_biUnion.mpr ⟨i, hiJ, a.2⟩⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
              left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
              right_inv := fun _ => Subtype.ext rfl }
          have hM_Ai : ∀ x : T, x ∈ Ai → (M x).1 ∈ Vc (cycSucc hk i) := fun x hx =>
            hM.1 i hiJ x (Finset.mem_filter.mp hx).2
          have hM_inv_Ai : ∀ b : {b : V // b ∈ Vc (cycSucc hk i)},
              M.symm ⟨b.1, Finset.mem_biUnion.mpr ⟨i, hiJ, b.2⟩⟩ ∈ Ai := by
            intro b
            set x := M.symm ⟨b.1, Finset.mem_biUnion.mpr ⟨i, hiJ, b.2⟩⟩
            rcases Finset.mem_biUnion.mp x.2 with ⟨j, hjJ, hxj⟩
            have hMx : (M x).1 ∈ Vc (cycSucc hk j) := hM.1 j hjJ x hxj
            have hMxb : (M x).1 = b.1 := congrArg Subtype.val (M.apply_symm_apply _)
            have hji : j = i :=
              (cycSucc_bijective hk).1 (hVc_uniq _ _ (M x).1 hMx (hMxb ▸ b.2))
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji ▸ hxj⟩
          let eB : {x : T // x ∈ Ai} ≃ {b : V // b ∈ Vc (cycSucc hk i)} :=
            { toFun := fun x => ⟨(M x.1).1, hM_Ai x.1 x.2⟩
              invFun := fun b =>
                ⟨M.symm ⟨b.1, Finset.mem_biUnion.mpr ⟨i, hiJ, b.2⟩⟩, hM_inv_Ai b⟩
              left_inv := fun x => by
                apply Subtype.ext
                exact M.symm_apply_apply x.1
              right_inv := fun b => by
                dsimp only
                apply Subtype.ext
                exact congrArg (fun (s : S) => s.1)
                  (M.apply_symm_apply ⟨b.1, Finset.mem_biUnion.mpr ⟨i, hiJ, b.2⟩⟩) }
          have hAi_card : Ai.card = m := by
            have h1 := Fintype.card_congr eA
            simpa only [Fintype.card_coe, hcover.1 i] using h1
          have hHi_reg : IsSuperregular ε d Hi Ai Ai := by
            refine isSuperregular_transfer (hG_reg i hiJ) eA eB (fun x y => ?_)
            simp only [Hi, Finset.mem_filter, Finset.mem_univ, true_and, x.2, y.2, eA, eB,
              Equiv.coe_fn_mk]
          have hsplit : ∃ u' ∈ Ai, ∃ v' ∈ Ai, ¬ SameCycle (M.trans π) u' v' :=
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩,
             v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩, huv⟩
          -- Helper to update `M` by a permutation `c : Equiv.Perm T` supported in `Ai`.
          have hstep : ∀ c : Equiv.Perm T,
              (∀ x : T, x ∉ Ai → c x = x) →
              (∀ x : T, x ∈ Ai → c x ∈ Ai) →
              (∀ x : T, x ∈ Ai → (x.1, (M (c x)).1) ∈ G) →
              numCycles ((M.trans π) * c) < numCycles (M.trans π) →
              ∃ M' : T ≃ S, ValidM M' ∧
                ∀ j ∈ J, ∀ u' v' : T, u'.1 ∈ Vc j → v'.1 ∈ Vc j → SameCycle (M'.trans π) u' v' := by
            intro c hc_out hc_in hc_G hlt
            let M1 : T ≃ S := c.trans M
            have hM1_valid : ValidM M1 := by
              constructor
              · intro j hjJ x hxj
                by_cases hxAi : x ∈ Ai
                · have hji : j = i := hVc_uniq j i x.1 hxj (Finset.mem_filter.mp hxAi).2
                  subst hji
                  exact hM_Ai (c x) (hc_in x hxAi)
                · change (M (c x)).1 ∈ Vc (cycSucc hk j)
                  rw [hc_out x hxAi]
                  exact hM.1 j hjJ x hxj
              · intro x
                by_cases hxAi : x ∈ Ai
                · exact hc_G x hxAi
                · change (x.1, (M (c x)).1) ∈ G
                  rw [hc_out x hxAi]
                  exact hM.2 x
            have hσ_eq : M1.trans π = (M.trans π) * c := by
              ext x; rfl
            exact ih (numCycles (M1.trans π)) (by rw [hσ_eq, ← hn]; exact hlt) M1 hM1_valid rfl
          rcases exists_local_merge hε hd hd1 hεd hm_div hAi_card hHi_reg (M.trans π) hsplit with
            ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hne12, hne13, hne23, h12, h23, h31, hlt⟩ |
            ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, hne12, hne13, hne14, hne23, hne24, hne34,
              h12, h23, h34, h41, hlt⟩
          · -- 3-cycle merge
            have hG12 : (a₁.1, (M a₂).1) ∈ G := (Finset.mem_filter.mp h12).2.2.2
            have hG23 : (a₂.1, (M a₃).1) ∈ G := (Finset.mem_filter.mp h23).2.2.2
            have hG31 : (a₃.1, (M a₁).1) ∈ G := (Finset.mem_filter.mp h31).2.2.2
            refine hstep (c3 a₁ a₂ a₃) ?_ ?_ ?_ hlt
            · intro x hx
              exact c3_apply_other (fun h => hx (h ▸ ha₁)) (fun h => hx (h ▸ ha₂)) (fun h => hx (h ▸ ha₃))
            · intro x hx
              by_cases h1 : x = a₁
              · rw [h1, c3_apply_1 hne12 hne13 hne23]; exact ha₂
              · by_cases h2 : x = a₂
                · rw [h2, c3_apply_2 hne12 hne13 hne23]; exact ha₃
                · by_cases h3 : x = a₃
                  · rw [h3, c3_apply_3 hne12 hne13 hne23]; exact ha₁
                  · rw [c3_apply_other h1 h2 h3]; exact hx
            · intro x hx
              by_cases h1 : x = a₁
              · subst h1; rw [c3_apply_1 hne12 hne13 hne23]; exact hG12
              · by_cases h2 : x = a₂
                · subst h2; rw [c3_apply_2 hne12 hne13 hne23]; exact hG23
                · by_cases h3 : x = a₃
                  · subst h3; rw [c3_apply_3 hne12 hne13 hne23]; exact hG31
                  · rw [c3_apply_other h1 h2 h3]; exact hM.2 x
          · -- 4-cycle merge
            have hG12 : (a₁.1, (M a₂).1) ∈ G := (Finset.mem_filter.mp h12).2.2.2
            have hG23 : (a₂.1, (M a₃).1) ∈ G := (Finset.mem_filter.mp h23).2.2.2
            have hG34 : (a₃.1, (M a₄).1) ∈ G := (Finset.mem_filter.mp h34).2.2.2
            have hG41 : (a₄.1, (M a₁).1) ∈ G := (Finset.mem_filter.mp h41).2.2.2
            refine hstep (c4 a₁ a₂ a₃ a₄) ?_ ?_ ?_ hlt
            · intro x hx
              exact c4_apply_other (fun h => hx (h ▸ ha₁)) (fun h => hx (h ▸ ha₂))
                (fun h => hx (h ▸ ha₃)) (fun h => hx (h ▸ ha₄))
            · intro x hx
              by_cases h1 : x = a₁
              · rw [h1, c4_apply_1 hne12 hne13 hne14 hne23 hne24 hne34]; exact ha₂
              · by_cases h2 : x = a₂
                · rw [h2, c4_apply_2 hne12 hne13 hne14 hne23 hne24 hne34]; exact ha₃
                · by_cases h3 : x = a₃
                  · rw [h3, c4_apply_3 hne12 hne13 hne14 hne23 hne24 hne34]; exact ha₄
                  · by_cases h4 : x = a₄
                    · rw [h4, c4_apply_4 hne12 hne13 hne14 hne23 hne24 hne34]; exact ha₁
                    · rw [c4_apply_other h1 h2 h3 h4]; exact hx
            · intro x hx
              by_cases h1 : x = a₁
              · subst h1; rw [c4_apply_1 hne12 hne13 hne14 hne23 hne24 hne34]; exact hG12
              · by_cases h2 : x = a₂
                · subst h2; rw [c4_apply_2 hne12 hne13 hne14 hne23 hne24 hne34]; exact hG23
                · by_cases h3 : x = a₃
                  · subst h3; rw [c4_apply_3 hne12 hne13 hne14 hne23 hne24 hne34]; exact hG34
                  · by_cases h4 : x = a₄
                    · subst h4; rw [c4_apply_4 hne12 hne13 hne14 hne23 hne24 hne34]; exact hG41
                    · rw [c4_apply_other h1 h2 h3 h4]; exact hM.2 x
    rcases hex_M0 with ⟨M₀, hM₀⟩
    exact hind (numCycles (M₀.trans π)) M₀ hM₀ rfl
  rcases hex_mono with ⟨M, hM, hmono⟩
  set σ : Equiv.Perm T := M.trans π
  -- Step 3: Use `HasWindingPath` to show all clusters `Vc i` (`i ∈ J`) lie in the SAME cycle of `σ`.
  have hM_symm_mem : ∀ i ∈ J, ∀ y : S, y.1 ∈ Vc (cycSucc hk i) → (M.symm y).1 ∈ Vc i := by
    intro i hiJ y hy
    set x := M.symm y
    rcases Finset.mem_biUnion.mp x.2 with ⟨j, hjJ, hxj⟩
    have hMx : (M x).1 ∈ Vc (cycSucc hk j) := hM.1 j hjJ x hxj
    have hMxy : (M x).1 = y.1 := congrArg Subtype.val (M.apply_symm_apply y)
    have hji : j = i := (cycSucc_bijective hk).1 (hVc_uniq _ _ (M x).1 hMx (hMxy ▸ hy))
    exact hji ▸ hxj
  have hwind_trace : ∀ (a : Fin k) (u v : V), u ∈ Vc a →
      Relation.ReflTransGen
        (fun x y => (x, y) ∈ F ∧ ∃ l : Fin k, x ∈ Vc l ∧ y ∈ Vc (cycSucc hk l)) u v →
      ∃ t : ℕ, (fF^[t]) u = v ∧ ∀ s ≤ t, (fF^[s]) u ∈ Vc ((cycSucc hk)^[s] a) := by
    intro a u v hu hw
    induction hw with
    | refl =>
      refine ⟨0, rfl, fun s hs => ?_⟩
      have hs0 : s = 0 := by omega
      subst hs0; exact hu
    | @tail b c _ hstep ih =>
      rcases ih with ⟨t, htu, hcl⟩
      rcases hstep with ⟨hFstep, l, hl1, hl2⟩
      have hl_eq : l = (cycSucc hk)^[t] a := hVc_uniq _ _ _ hl1 (htu ▸ hcl t le_rfl)
      have hy_eq : (fF^[t + 1]) u = c := by
        rw [Function.iterate_succ_apply', htu]
        exact (hfF _ _).mp hFstep
      refine ⟨t + 1, hy_eq, fun s hs => ?_⟩
      by_cases hst : s ≤ t
      · exact hcl s hst
      · have hs1 : s = t + 1 := by omega
        subst hs1
        rw [hy_eq, Function.iterate_succ_apply', ← hl_eq]
        exact hl2
  have hnext_same : ∀ i ∈ J, ∃ j ∈ J,
      (∀ l ∈ J, cycDist k (cycSucc hk i) j ≤ cycDist k (cycSucc hk i) l) ∧
      (∀ x₁ x₂ : T, x₁.1 ∈ Vc i → x₂.1 ∈ Vc j → SameCycle σ x₁ x₂) := by
    intro i hiJ
    rcases Finset.exists_min_image J (cycDist k (cycSucc hk i)) hJ_ne with ⟨j, hjJ, hjmin⟩
    refine ⟨j, hjJ, hjmin, ?_⟩
    have hmin_not : ∀ l : Fin k, cycDist k (cycSucc hk i) l < cycDist k (cycSucc hk i) j → l ∉ J :=
      fun l hlt hlJ => not_le_of_gt hlt (hjmin l hlJ)
    rcases hwinding i j hiJ hjJ hmin_not with ⟨u, hu, v, hv, hw⟩
    rcases hwind_trace (cycSucc hk i) u v hu hw with ⟨t, htu, hcl⟩
    set d := cycDist k (cycSucc hk i) j
    have hd_lt : d < k := cycDist_lt hk _ _
    have hd_le_t : d ≤ t := by
      by_contra hlt
      push_neg at hlt
      have hvt : v ∈ Vc ((cycSucc hk)^[t] (cycSucc hk i)) := htu ▸ hcl t le_rfl
      have hjeq : (cycSucc hk)^[t] (cycSucc hk i) = j := hVc_uniq _ _ v hvt hv
      have hdt : d = t := by
        dsimp [d]; rw [← hjeq, cycDist_cycSucc_iterate hk (cycSucc hk i) (by omega)]
      omega
    have hfd_mem : (fF^[d]) u ∈ Vc j := by
      have h1 := hcl d hd_le_t
      rwa [cycSucc_iterate_cycDist hk (cycSucc hk i) j] at h1
    have hfd_T : (fF^[d]) u ∈ Tset := Finset.mem_biUnion.mpr ⟨j, hjJ, hfd_mem⟩
    have hhit_eq : hitTime u = d := by
      refine le_antisymm (Nat.find_min' (hex_hit u) hfd_T) ?_
      by_contra hlt
      push_neg at hlt
      have hmemT : (fF^[hitTime u]) u ∈ Tset := hitTime_mem u
      rcases Finset.mem_biUnion.mp hmemT with ⟨l, hlJ, hlmem⟩
      have hl_eq : l = (cycSucc hk)^[hitTime u] (cycSucc hk i) :=
        hVc_uniq _ _ _ hlmem (hcl (hitTime u) (by omega))
      have hdist_l : cycDist k (cycSucc hk i) l = hitTime u := by
        rw [hl_eq, cycDist_cycSucc_iterate hk (cycSucc hk i) (by omega)]
      exact hmin_not l (by omega) hlJ
    let y : S := ⟨u, Finset.mem_biUnion.mpr ⟨i, hiJ, hu⟩⟩
    let x : T := M.symm y
    have hx_i : x.1 ∈ Vc i := hM_symm_mem i hiJ y hu
    have hσx_j : (σ x).1 ∈ Vc j := by
      have h1 : (σ x).1 = (π y).1 := by
        dsimp [σ, x]; rw [M.apply_symm_apply]
      rw [h1]
      change (fF^[hitTime u]) u ∈ Vc j
      rw [hhit_eq]
      exact hfd_mem
    intro x₁ x₂ hx₁ hx₂
    exact sameCycle_trans (hmono i hiJ x₁ x hx₁ hx_i)
      (sameCycle_trans (sameCycle_step σ x) (hmono j hjJ (σ x) x₂ hσx_j hx₂))
  have hsame_clusters : ∀ n : ℕ, ∀ i₁ ∈ J, ∀ i₂ ∈ J, cycDist k i₁ i₂ = n →
      ∀ x₁ x₂ : T, x₁.1 ∈ Vc i₁ → x₂.1 ∈ Vc i₂ → SameCycle σ x₁ x₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i₁ hi₁ i₂ hi₂ hdist x₁ x₂ hx₁ hx₂
      by_cases heq : i₁ = i₂
      · subst heq; exact hmono i₁ hi₁ x₁ x₂ hx₁ hx₂
      · rcases hnext_same i₁ hi₁ with ⟨j, hjJ, hjmin, h1j⟩
        have hlt : cycDist k j i₂ < n := by
          rw [← hdist]
          exact cycDist_step_lt hk heq (hjmin i₂ hi₂)
        have hj_ne : (Vc j).Nonempty := Finset.card_pos.mp (by rw [hcover.1 j]; omega)
        rcases hj_ne with ⟨vj, hvj⟩
        let xj : T := ⟨vj, Finset.mem_biUnion.mpr ⟨j, hjJ, hvj⟩⟩
        exact sameCycle_trans (h1j x₁ xj hx₁ hvj)
          (ih (cycDist k j i₂) hlt j hjJ i₂ hi₂ rfl xj x₂ hvj hx₂)
  have hsingle_σ : ∀ x₁ x₂ : T, SameCycle σ x₁ x₂ := by
    intro x₁ x₂
    rcases Finset.mem_biUnion.mp x₁.2 with ⟨i₁, hi₁, hx₁⟩
    rcases Finset.mem_biUnion.mp x₂.2 with ⟨i₂, hi₂, hx₂⟩
    exact hsame_clusters (cycDist k i₁ i₂) i₁ hi₁ i₂ hi₂ rfl x₁ x₂ hx₁ hx₂
  -- Step 4: Construct `f_new : Equiv.Perm V`, prove it is a single cycle, and verify `C`.
  let fNewFun : V → V := fun v => if hv : v ∈ Tset then (M ⟨v, hv⟩).1 else fF v
  have hfNew_inj : Function.Injective fNewFun := by
    intro v₁ v₂ h
    by_cases h1 : v₁ ∈ Tset <;> by_cases h2 : v₂ ∈ Tset
    · simp only [fNewFun, dif_pos h1, dif_pos h2] at h
      exact congrArg Subtype.val (M.injective (Subtype.ext h))
    · exfalso
      simp only [fNewFun, dif_pos h1, dif_neg h2] at h
      have hS : fF v₂ ∈ Sset := h ▸ (M ⟨v₁, h1⟩).2
      have hT : v₂ ∈ Tset := by
        have := hfF_inv_S (fF v₂) hS
        rwa [Equiv.symm_apply_apply] at this
      exact h2 hT
    · exfalso
      simp only [fNewFun, dif_neg h1, dif_pos h2] at h
      have hS : fF v₁ ∈ Sset := h.symm ▸ (M ⟨v₂, h2⟩).2
      have hT : v₁ ∈ Tset := by
        have := hfF_inv_S (fF v₁) hS
        rwa [Equiv.symm_apply_apply] at this
      exact h1 hT
    · simp only [fNewFun, dif_neg h1, dif_neg h2] at h
      exact fF.injective h
  let f_new : Equiv.Perm V :=
    Equiv.ofBijective fNewFun (Finite.injective_iff_bijective.mp hfNew_inj)
  have hf_new_T : ∀ (x : T), f_new x.1 = (M x).1 := fun x => dif_pos x.2
  have hf_new_notT : ∀ v : V, v ∉ Tset → f_new v = fF v := fun v hv => dif_neg hv
  have hreach_fnew : ∀ v : V, ∃ x : T, SameCycle f_new v x.1 := by
    intro v
    refine ⟨⟨(fF^[hitTime v]) v, hitTime_mem v⟩, hitTime v, ?_⟩
    exact iterate_eq_of_avoid hf_new_notT v (hitTime v) (fun j hj => hitTime_min v j hj)
  have hstep_fnew : ∀ x : T, SameCycle f_new x.1 (σ x).1 := by
    intro x
    have h1 : SameCycle f_new x.1 (M x).1 := by
      have := sameCycle_step f_new x.1
      rwa [hf_new_T x] at this
    have h2 : SameCycle f_new (M x).1 (σ x).1 := by
      refine ⟨hitTime (M x).1, ?_⟩
      exact iterate_eq_of_avoid hf_new_notT (M x).1 (hitTime (M x).1)
        (fun j hj => hitTime_min (M x).1 j hj)
    exact sameCycle_trans h1 h2
  have hlift_σ : ∀ x₁ x₂ : T, SameCycle σ x₁ x₂ → SameCycle f_new x₁.1 x₂.1 := by
    intro x₁ x₂ h
    rcases h with ⟨n, rfl⟩
    induction n with
    | zero => exact sameCycle_refl f_new x₁.1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact sameCycle_trans ih (hstep_fnew ((σ^[n]) x₁))
  have hsingle_V : ∀ v₁ v₂ : V, SameCycle f_new v₁ v₂ := by
    intro v₁ v₂
    rcases hreach_fnew v₁ with ⟨x₁, h1⟩
    rcases hreach_fnew v₂ with ⟨x₂, h2⟩
    exact sameCycle_trans h1 (sameCycle_trans (hlift_σ x₁ x₂ (hsingle_σ x₁ x₂)) (sameCycle_symm h2))
  -- Build the directed Hamilton cycle `C` and verify all 5 properties.
  let C : Finset (V × V) := Finset.univ.image (fun v : V => (v, f_new v))
  have hC_sub : C ⊆ F ∪ G := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨v, _, rfl⟩
    by_cases hv : v ∈ Tset
    · exact Finset.mem_union_right _ (by rw [hf_new_T ⟨v, hv⟩]; exact hM.2 ⟨v, hv⟩)
    · exact Finset.mem_union_left _ (by rw [hf_new_notT v hv]; exact (hfF v (fF v)).mpr rfl)
  refine ⟨C, ?_, hC_sub, ?_, ?_, ?_⟩
  · exact isDirHamiltonCycle_of_single_cycle hV_ge3 f_new
      (fun v => hC_sub (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)) hsingle_V
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨v, _, rfl⟩
    by_cases hv : v ∈ Tset
    · left
      rcases Finset.mem_biUnion.mp hv with ⟨i, hiJ, hvi⟩
      exact ⟨i, hiJ, hvi, by rw [hf_new_T ⟨v, hv⟩]; exact hM.1 i hiJ ⟨v, hv⟩ hvi⟩
    · right
      rw [hf_new_notT v hv]
      exact (hfF v (fF v)).mpr rfl
  · intro i hiJ
    constructor
    · intro a ha
      let x : T := ⟨a, Finset.mem_biUnion.mpr ⟨i, hiJ, ha⟩⟩
      refine ⟨(M x).1, ⟨hM.1 i hiJ x ha, ?_⟩, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩, ha, hM.1 i hiJ x ha⟩
        exact Prod.ext rfl (hf_new_T x)
      · intro b ⟨_, hbC⟩
        have hbC' := (Finset.mem_filter.mp hbC).1
        rcases Finset.mem_image.mp hbC' with ⟨v, _, hv⟩
        rcases Prod.mk.inj hv with ⟨rfl, rfl⟩
        exact hf_new_T x
    · intro b hb
      let y : S := ⟨b, Finset.mem_biUnion.mpr ⟨i, hiJ, hb⟩⟩
      let x : T := M.symm y
      have hxi : x.1 ∈ Vc i := hM_symm_mem i hiJ y hb
      have hfx : f_new x.1 = b := by
        rw [hf_new_T x]
        exact congrArg Subtype.val (M.apply_symm_apply y)
      refine ⟨x.1, ⟨hxi, ?_⟩, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x.1, Finset.mem_univ x.1, ?_⟩, hxi, hb⟩
        exact Prod.ext rfl hfx
      · intro a ⟨hai, haC⟩
        have haC' := (Finset.mem_filter.mp haC).1
        rcases Finset.mem_image.mp haC' with ⟨v, _, hv⟩
        rcases Prod.mk.inj hv with ⟨rfl, hfb⟩
        exact f_new.injective (hfb.trans hfx.symm)
  · intro i hiJ a haC ha1 _
    rcases Finset.mem_image.mp haC with ⟨v, _, rfl⟩
    have hvT : v ∈ Tset := Finset.mem_biUnion.mpr ⟨i, hiJ, ha1⟩
    rw [hf_new_T ⟨v, hvT⟩]
    exact hM.2 ⟨v, hvT⟩

end ErdosFaberLovasz.Impl.Thm39MergeL45.Main
