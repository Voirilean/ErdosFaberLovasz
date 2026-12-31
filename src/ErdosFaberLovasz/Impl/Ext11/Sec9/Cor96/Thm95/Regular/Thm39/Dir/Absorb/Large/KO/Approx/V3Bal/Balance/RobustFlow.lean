import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Balance.MaxFlow

/-!
# Vertex- and Edge-Capacitated Balancing Flow in a Robust Out-Expander

Given a robust `(ν*, τ*)`-outexpander `R*` on `U` with minimum semidegree at least `α* |U|`
and zero-sum integer demands `demand : V → ℤ` bounded by `M` on `U`, uses vertex-splitting
and `MaxFlow.exists_integral_flow` to construct an integral flow `f` supported on `R*`
satisfying both edge capacity `f u v ≤ C_edge` and vertex out/in capacity `≤ C_vtx`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Balance.RobustFlow

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Balance.MaxFlow

section RobustFlow

set_option maxHeartbeats 800000

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma card_filter_out_sdiff {U A : Finset V} {R_star : Finset (V × V)}
    (hRsub : ∀ e ∈ R_star, e.1 ∈ U ∧ e.2 ∈ U)
    (hA : A ⊆ U) (u : V) :
    dOut R_star u ≤ A.card + (R_star.filter (fun e => e.1 = u ∧ e.2 ∈ U \ A)).card := by
  have hsplit : R_star.filter (fun e => e.1 = u) =
      R_star.filter (fun e => e.1 = u ∧ e.2 ∈ A) ∪
      R_star.filter (fun e => e.1 = u ∧ e.2 ∈ U \ A) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨he, he1⟩
      have he2 : e.2 ∈ U := (hRsub e he).2
      by_cases h : e.2 ∈ A
      · exact Or.inl ⟨he, he1, h⟩
      · exact Or.inr ⟨he, he1, he2, h⟩
    · rintro (⟨he, he1, _⟩ | ⟨he, he1, _⟩) <;> exact ⟨he, he1⟩
  have hA_bound : (R_star.filter (fun e => e.1 = u ∧ e.2 ∈ A)).card ≤ A.card := by
    have hinj : Set.InjOn Prod.snd (R_star.filter (fun e => e.1 = u ∧ e.2 ∈ A) : Set (V × V)) := by
      intro e1 he1 e2 he2 hEq
      have h1 : e1.1 = u := (Finset.mem_filter.mp he1).2.1
      have h2 : e2.1 = u := (Finset.mem_filter.mp he2).2.1
      exact Prod.ext (h1.trans h2.symm) hEq
    have himg : (R_star.filter (fun e => e.1 = u ∧ e.2 ∈ A)).image Prod.snd ⊆ A := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
      exact (Finset.mem_filter.mp he).2.2
    calc (R_star.filter (fun e => e.1 = u ∧ e.2 ∈ A)).card
        = ((R_star.filter (fun e => e.1 = u ∧ e.2 ∈ A)).image Prod.snd).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ A.card := Finset.card_le_card himg
  have hdisj : Disjoint (R_star.filter (fun e => e.1 = u ∧ e.2 ∈ A))
      (R_star.filter (fun e => e.1 = u ∧ e.2 ∈ U \ A)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2.2).2 (Finset.mem_filter.mp h1).2.2
  have _ := hA
  unfold dOut
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  omega

omit [Fintype V] in
private lemma card_filter_in_sdiff {U B : Finset V} {R_star : Finset (V × V)}
    (hRsub : ∀ e ∈ R_star, e.1 ∈ U ∧ e.2 ∈ U)
    (v : V) :
    dIn R_star v ≤ (U \ B).card + (R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v)).card := by
  have hsplit : R_star.filter (fun e => e.2 = v) =
      R_star.filter (fun e => e.1 ∈ U \ B ∧ e.2 = v) ∪
      R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨he, he2⟩
      have he1 : e.1 ∈ U := (hRsub e he).1
      by_cases h : e.1 ∈ B
      · exact Or.inr ⟨he, h, he2⟩
      · exact Or.inl ⟨he, ⟨he1, h⟩, he2⟩
    · rintro (⟨he, _, he2⟩ | ⟨he, _, he2⟩) <;> exact ⟨he, he2⟩
  have hB_bound : (R_star.filter (fun e => e.1 ∈ U \ B ∧ e.2 = v)).card ≤ (U \ B).card := by
    have hinj : Set.InjOn Prod.fst (R_star.filter (fun e => e.1 ∈ U \ B ∧ e.2 = v) : Set (V × V)) := by
      intro e1 he1 e2 he2 hEq
      have h1 : e1.2 = v := (Finset.mem_filter.mp he1).2.2
      have h2 : e2.2 = v := (Finset.mem_filter.mp he2).2.2
      exact Prod.ext hEq (h1.trans h2.symm)
    have himg : (R_star.filter (fun e => e.1 ∈ U \ B ∧ e.2 = v)).image Prod.fst ⊆ U \ B := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨e, he, rfl⟩
      exact (Finset.mem_filter.mp he).2.1
    calc (R_star.filter (fun e => e.1 ∈ U \ B ∧ e.2 = v)).card
        = ((R_star.filter (fun e => e.1 ∈ U \ B ∧ e.2 = v)).image Prod.fst).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (U \ B).card := Finset.card_le_card himg
  have hdisj : Disjoint (R_star.filter (fun e => e.1 ∈ U \ B ∧ e.2 = v))
      (R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).2.1).2 (Finset.mem_filter.mp h2).2.1
  unfold dIn
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  omega

omit [Fintype V] in
private lemma card_cross_eq_sum_out (R_star : Finset (V × V)) (B C : Finset V) :
    (R_star.filter (fun e => e.1 ∈ B ∧ e.2 ∈ C)).card =
    ∑ u ∈ B, (R_star.filter (fun e => e.1 = u ∧ e.2 ∈ C)).card := by
  have hEq : R_star.filter (fun e => e.1 ∈ B ∧ e.2 ∈ C) =
      B.biUnion (fun u => R_star.filter (fun e => e.1 = u ∧ e.2 ∈ C)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨he, hu, hv⟩; exact ⟨e.1, hu, he, rfl, hv⟩
    · rintro ⟨u, hu, he, rfl, hv⟩; exact ⟨he, hu, hv⟩
  rw [hEq, Finset.card_biUnion]
  intro u1 _ u2 _ hne
  rw [Finset.disjoint_left]
  intro e h1 h2
  exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)

omit [Fintype V] in
private lemma card_cross_eq_sum_in (R_star : Finset (V × V)) (B C : Finset V) :
    (R_star.filter (fun e => e.1 ∈ B ∧ e.2 ∈ C)).card =
    ∑ v ∈ C, (R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v)).card := by
  have hEq : R_star.filter (fun e => e.1 ∈ B ∧ e.2 ∈ C) =
      C.biUnion (fun v => R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨he, hu, hv⟩; exact ⟨e.2, hv, he, hu, rfl⟩
    · rintro ⟨v, hv, he, hu, rfl⟩; exact ⟨he, hu, hv⟩
  rw [hEq, Finset.card_biUnion]
  intro v1 _ v2 _ hne
  rw [Finset.disjoint_left]
  intro e h1 h2
  exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)

omit [Fintype V] in
private lemma card_filter_in_eq_B_filter (R_star : Finset (V × V)) (B : Finset V) (v : V) :
    (R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v)).card =
    (B.filter (fun u => (u, v) ∈ R_star)).card := by
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heR, huB, rfl⟩
    exact Finset.mem_filter.mpr ⟨huB, heR⟩
  · intro e1 he1 e2 he2 hEq
    exact Prod.ext hEq ((Finset.mem_filter.mp he1).2.2.trans (Finset.mem_filter.mp he2).2.2.symm)
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huB, huR⟩
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨huR, huB, rfl⟩, rfl⟩

/-- **Vertex- and edge-capacitated balancing flow on a robust out-expander `R_star` over `U`.** -/
theorem exists_robust_balancing_flow
    (U : Finset V) (R_star : Finset (V × V))
    (αs τs νs M : ℝ)
    (hαs : 0 < αs) (hνs : 0 < νs) (hντ : νs ≤ τs) (hτα : 4 * τs ≤ αs)
    (hM : 0 ≤ M)
    (hRsub : ∀ e ∈ R_star, e.1 ∈ U ∧ e.2 ∈ U)
    (hdeg : ∀ u ∈ U,
      αs * (U.card : ℝ) ≤ (dOut R_star u : ℝ) ∧
      αs * (U.card : ℝ) ≤ (dIn R_star u : ℝ))
    (hexp : ∀ S : Finset V, S ⊆ U →
      τs * (U.card : ℝ) ≤ (S.card : ℝ) →
      (S.card : ℝ) ≤ (1 - τs) * (U.card : ℝ) →
      (S.card : ℝ) + νs * (U.card : ℝ) ≤
        ((U.filter (fun v =>
          νs * (U.card : ℝ) ≤
            ((S.filter (fun u => (u, v) ∈ R_star)).card : ℝ))).card : ℝ))
    (demand : V → ℤ)
    (hbal : ∑ u ∈ U, demand u = 0)
    (hbd : ∀ u ∈ U, |(demand u : ℝ)| ≤ M)
    (C_edge C_vtx : ℕ)
    (hC_edge : 2 * M ≤ (C_edge : ℝ) * νs ^ 2 * (U.card : ℝ))
    (hC_edge_α : M ≤ (C_edge : ℝ) * (αs / 2) * (U.card : ℝ))
    (hC_vtx : 2 * M ≤ (C_vtx : ℝ) * νs)
    (hC_vtx_M : M ≤ (C_vtx : ℝ)) :
    ∃ f : V → V → ℕ,
      (∀ u v, 0 < f u v → (u, v) ∈ R_star) ∧
      (∀ u v, f u v ≤ C_edge) ∧
      (∀ u ∈ U, ∑ v ∈ U, f u v ≤ C_vtx ∧ ∑ v ∈ U, f v u ≤ C_vtx) ∧
      (∀ u ∈ U, (∑ v ∈ U, f u v : ℤ) - (∑ v ∈ U, f v u : ℤ) = demand u) := by
  let U' := {u : V // u ∈ U}
  let cap : (U' × Bool) → (U' × Bool) → ℕ := fun x y =>
    match x.2, y.2 with
    | false, true => if x.1 = y.1 then C_vtx else 0
    | true, false => if (x.1.1, y.1.1) ∈ R_star then C_edge else 0
    | _, _ => 0
  let sup : (U' × Bool) → ℕ := fun x =>
    if x.2 = false then (demand x.1.1).toNat else 0
  let dem : (U' × Bool) → ℕ := fun x =>
    if x.2 = true then (-demand x.1.1).toNat else 0
  -- Sum of supplies equals sum of demands
  have hsup_dem_eq : ∀ u : V, ((demand u).toNat : ℤ) - ((-demand u).toNat : ℤ) = demand u := by
    intro u; omega
  have hbal_net : ∑ x : U' × Bool, sup x = ∑ x : U' × Bool, dem x := by
    have h1 : ∑ x : U' × Bool, sup x = ∑ u ∈ U, (demand u).toNat := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, sup, Bool.true_eq_false, ↓reduceIte, zero_add]
      exact Finset.sum_coe_sort U (fun u => (demand u).toNat)
    have h2 : ∑ x : U' × Bool, dem x = ∑ u ∈ U, (-demand u).toNat := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, dem, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact Finset.sum_coe_sort U (fun u => (-demand u).toNat)
    rw [h1, h2]
    have hZ : (∑ u ∈ U, ((demand u).toNat : ℤ)) - (∑ u ∈ U, ((-demand u).toNat : ℤ)) = 0 := by
      rw [← Finset.sum_sub_distrib]
      simpa only [hsup_dem_eq] using hbal
    exact_mod_cast sub_eq_zero.mp hZ
  -- Verify cut condition for every S : Finset (U' × Bool)
  have hcut : ∀ S : Finset (U' × Bool),
      ∑ x ∈ S, sup x ≤ ∑ x ∈ S, dem x + ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, cap x y := by
    intro S
    let A : Finset V := U.filter (fun u => ∃ hu : u ∈ U, (⟨u, hu⟩, false) ∈ S)
    let B : Finset V := U.filter (fun u => ∃ hu : u ∈ U, (⟨u, hu⟩, true) ∈ S)
    have hA_sub : A ⊆ U := Finset.filter_subset _ _
    have hB_sub : B ⊆ U := Finset.filter_subset _ _
    -- Express ∑_{x ∈ S} sup x = ∑_{u ∈ A} (demand u).toNat
    have hsum_sup : ∑ x ∈ S, sup x = ∑ u ∈ A, (demand u).toNat := by
      have hfilt : S.filter (fun x => x.2 = false) = A.attach.image (fun u => (⟨u.1, hA_sub u.2⟩, false)) := by
        ext ⟨⟨u, hu⟩, b⟩
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨hmem, rfl⟩
          exact ⟨u, Finset.mem_filter.mpr ⟨hu, hu, hmem⟩, rfl⟩
        · rintro ⟨u', hu', hEq⟩
          cases hEq
          have := (Finset.mem_filter.mp hu').2
          rcases this with ⟨_, hmem⟩
          exact ⟨hmem, rfl⟩
      calc ∑ x ∈ S, sup x
          = ∑ x ∈ S.filter (fun x => x.2 = false), (demand x.1.1).toNat := by
            rw [Finset.sum_filter]
        _ = ∑ u ∈ A.attach, (demand u.1).toNat := by
            rw [hfilt, Finset.sum_image]
            intro u1 _ u2 _ hEq
            exact Subtype.ext (congrArg (fun p : U' × Bool => p.1.1) hEq)
        _ = ∑ u ∈ A, (demand u).toNat := Finset.sum_attach A (fun u => (demand u).toNat)
    -- Express ∑_{x ∈ S} dem x = ∑_{u ∈ B} (-demand u).toNat
    have hsum_dem : ∑ x ∈ S, dem x = ∑ u ∈ B, (-demand u).toNat := by
      have hfilt : S.filter (fun x => x.2 = true) = B.attach.image (fun u => (⟨u.1, hB_sub u.2⟩, true)) := by
        ext ⟨⟨u, hu⟩, b⟩
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨hmem, rfl⟩
          exact ⟨u, Finset.mem_filter.mpr ⟨hu, hu, hmem⟩, rfl⟩
        · rintro ⟨u', hu', hEq⟩
          cases hEq
          have := (Finset.mem_filter.mp hu').2
          rcases this with ⟨_, hmem⟩
          exact ⟨hmem, rfl⟩
      calc ∑ x ∈ S, dem x
          = ∑ x ∈ S.filter (fun x => x.2 = true), (-demand x.1.1).toNat := by
            rw [Finset.sum_filter]
        _ = ∑ u ∈ B.attach, (-demand u.1).toNat := by
            rw [hfilt, Finset.sum_image]
            intro u1 _ u2 _ hEq
            exact Subtype.ext (congrArg (fun p : U' × Bool => p.1.1) hEq)
        _ = ∑ u ∈ B, (-demand u).toNat := Finset.sum_attach B (fun u => (-demand u).toNat)
    -- Lower bound the cut capacity by (A \ B).card * C_vtx + cross_edges * C_edge
    have hcap_ge : (A \ B).card * C_vtx +
        (R_star.filter (fun e => e.1 ∈ B ∧ e.2 ∈ U \ A)).card * C_edge ≤
        ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, cap x y := by
      -- Split ∑_{x ∈ S} into false (in A) and true (in B)
      have hsplitS : ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, cap x y =
          (∑ x ∈ S.filter (fun x => x.2 = false), ∑ y ∈ Finset.univ \ S, cap x y) +
          (∑ x ∈ S.filter (fun x => x.2 = true), ∑ y ∈ Finset.univ \ S, cap x y) := by
        rw [← Finset.sum_filter_add_sum_filter_not S (fun x => x.2 = false)]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x; simp
      rw [hsplitS]
      have hpart1 : (A \ B).card * C_vtx ≤
          ∑ x ∈ S.filter (fun x => x.2 = false), ∑ y ∈ Finset.univ \ S, cap x y := by
        have hsub : (A \ B).attach.image (fun u => (⟨u.1, hA_sub (Finset.mem_sdiff.mp u.2).1⟩, false)) ⊆
            S.filter (fun x => x.2 = false) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨⟨u, hu⟩, _, rfl⟩
          have huA : u ∈ A := (Finset.mem_sdiff.mp hu).1
          rcases (Finset.mem_filter.mp huA).2 with ⟨_, hmem⟩
          exact Finset.mem_filter.mpr ⟨hmem, rfl⟩
        calc (A \ B).card * C_vtx
            = ∑ _u ∈ (A \ B).attach, C_vtx := by simp
          _ ≤ ∑ u ∈ (A \ B).attach, ∑ y ∈ Finset.univ \ S, cap (⟨u.1, hA_sub (Finset.mem_sdiff.mp u.2).1⟩, false) y := by
              refine Finset.sum_le_sum fun ⟨u, hu⟩ _ => ?_
              have huU : u ∈ U := hA_sub (Finset.mem_sdiff.mp hu).1
              have huB : u ∉ B := (Finset.mem_sdiff.mp hu).2
              have hy_mem : (⟨u, huU⟩, true) ∈ Finset.univ \ S := by
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hS => huB ?_⟩
                exact Finset.mem_filter.mpr ⟨huU, huU, hS⟩
              have hle := Finset.single_le_sum (f := fun y => cap (⟨u, huU⟩, false) y)
                (fun _ _ => Nat.zero_le _) hy_mem
              simpa only [cap, ite_true] using hle
          _ = ∑ x ∈ (A \ B).attach.image (fun u => (⟨u.1, hA_sub (Finset.mem_sdiff.mp u.2).1⟩, false)),
                ∑ y ∈ Finset.univ \ S, cap x y := by
              rw [Finset.sum_image]
              intro u1 _ u2 _ hEq
              exact Subtype.ext (congrArg (fun p : U' × Bool => p.1.1) hEq)
          _ ≤ ∑ x ∈ S.filter (fun x => x.2 = false), ∑ y ∈ Finset.univ \ S, cap x y :=
              Finset.sum_le_sum_of_subset hsub
      have hpart2 : (R_star.filter (fun e => e.1 ∈ B ∧ e.2 ∈ U \ A)).card * C_edge ≤
          ∑ x ∈ S.filter (fun x => x.2 = true), ∑ y ∈ Finset.univ \ S, cap x y := by
        rw [card_cross_eq_sum_out, Finset.sum_mul]
        have hsub : B.attach.image (fun u => (⟨u.1, hB_sub u.2⟩, true)) ⊆
            S.filter (fun x => x.2 = true) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨⟨u, hu⟩, _, rfl⟩
          rcases (Finset.mem_filter.mp hu).2 with ⟨_, hmem⟩
          exact Finset.mem_filter.mpr ⟨hmem, rfl⟩
        calc ∑ u ∈ B, (R_star.filter (fun e => e.1 = u ∧ e.2 ∈ U \ A)).card * C_edge
            = ∑ u ∈ B.attach, (R_star.filter (fun e => e.1 = u.1 ∧ e.2 ∈ U \ A)).card * C_edge :=
              (Finset.sum_attach B _).symm
          _ ≤ ∑ u ∈ B.attach, ∑ y ∈ Finset.univ \ S, cap (⟨u.1, hB_sub u.2⟩, true) y := by
              refine Finset.sum_le_sum fun ⟨u, hu⟩ _ => ?_
              have huU : u ∈ U := hB_sub hu
              let target : Finset (U' × Bool) :=
                (R_star.filter (fun e => e.1 = u ∧ e.2 ∈ U \ A)).attach.image
                  (fun e => (⟨e.1.2, (Finset.mem_sdiff.mp (Finset.mem_filter.mp e.2).2.2).1⟩, false))
              have htarget_sub : target ⊆ Finset.univ \ S := by
                intro y hy
                rcases Finset.mem_image.mp hy with ⟨⟨e, he⟩, _, rfl⟩
                have hv_sdiff := (Finset.mem_filter.mp he).2.2
                have hvU := (Finset.mem_sdiff.mp hv_sdiff).1
                have hvA := (Finset.mem_sdiff.mp hv_sdiff).2
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hS =>
                  hvA (Finset.mem_filter.mpr ⟨hvU, hvU, hS⟩)⟩
              have htarget_inj : Set.InjOn
                  (fun e : {e // e ∈ R_star.filter (fun e => e.1 = u ∧ e.2 ∈ U \ A)} =>
                    (⟨e.1.2, (Finset.mem_sdiff.mp (Finset.mem_filter.mp e.2).2.2).1⟩, false) : _ → U' × Bool)
                  (R_star.filter (fun e => e.1 = u ∧ e.2 ∈ U \ A)).attach := by
                intro e1 _ e2 _ hEq
                have h2 : e1.1.2 = e2.1.2 := congrArg (fun p : U' × Bool => p.1.1) hEq
                have h1 : e1.1.1 = e2.1.1 :=
                  (Finset.mem_filter.mp e1.2).2.1.trans (Finset.mem_filter.mp e2.2).2.1.symm
                exact Subtype.ext (Prod.ext h1 h2)
              calc (R_star.filter (fun e => e.1 = u ∧ e.2 ∈ U \ A)).card * C_edge
                  = ∑ _e ∈ (R_star.filter (fun e => e.1 = u ∧ e.2 ∈ U \ A)).attach, C_edge := by simp
                _ = ∑ y ∈ target, cap (⟨u, huU⟩, true) y := by
                    rw [Finset.sum_image htarget_inj]
                    refine Finset.sum_congr rfl fun ⟨e, he⟩ _ => ?_
                    rcases Finset.mem_filter.mp he with ⟨heR, rfl, _⟩
                    simp only [cap, if_pos heR]
                _ ≤ ∑ y ∈ Finset.univ \ S, cap (⟨u, huU⟩, true) y :=
                    Finset.sum_le_sum_of_subset htarget_sub
          _ = ∑ x ∈ B.attach.image (fun u => (⟨u.1, hB_sub u.2⟩, true)),
                ∑ y ∈ Finset.univ \ S, cap x y := by
              rw [Finset.sum_image]
              intro u1 _ u2 _ hEq
              exact Subtype.ext (congrArg (fun p : U' × Bool => p.1.1) hEq)
          _ ≤ ∑ x ∈ S.filter (fun x => x.2 = true), ∑ y ∈ Finset.univ \ S, cap x y :=
              Finset.sum_le_sum_of_subset hsub
      omega
    -- Now prove the real inequality using the 4 cases on (A, B)
    rw [hsum_sup, hsum_dem]
    suffices hR : ((∑ u ∈ A, (demand u).toNat : ℕ) : ℝ) ≤
        ((∑ u ∈ B, (-demand u).toNat : ℕ) : ℝ) +
        ((A \ B).card : ℝ) * (C_vtx : ℝ) +
        ((R_star.filter (fun e => e.1 ∈ B ∧ e.2 ∈ U \ A)).card : ℝ) * (C_edge : ℝ) by
      have hN : ∑ u ∈ A, (demand u).toNat ≤
          ∑ u ∈ B, (-demand u).toNat + (A \ B).card * C_vtx +
          (R_star.filter (fun e => e.1 ∈ B ∧ e.2 ∈ U \ A)).card * C_edge := by
        exact_mod_cast hR
      omega
    set K : ℝ := (U.card : ℝ)
    set sA : ℝ := (A.card : ℝ)
    set sB : ℝ := (B.card : ℝ)
    set sAB : ℝ := ((A \ B).card : ℝ)
    set sUA : ℝ := ((U \ A).card : ℝ)
    set sUB : ℝ := ((U \ B).card : ℝ)
    set lhs : ℝ := ((∑ u ∈ A, (demand u).toNat : ℕ) : ℝ) - ((∑ u ∈ B, (-demand u).toNat : ℕ) : ℝ)
    set eBA : ℝ := ((R_star.filter (fun e => e.1 ∈ B ∧ e.2 ∈ U \ A)).card : ℝ)
    suffices hlhs : lhs ≤ sAB * (C_vtx : ℝ) + eBA * (C_edge : ℝ) by
      dsimp only [lhs] at hlhs; linarith
    -- Helper bounds on demand.toNat
    have hpos_le : ∀ u ∈ U, (((demand u).toNat : ℕ) : ℝ) ≤ M := by
      intro u hu
      have h1 := (abs_le.mp (hbd u hu)).2
      by_cases hd : 0 ≤ demand u
      · have : ((demand u).toNat : ℤ) = demand u := Int.toNat_of_nonneg hd
        have : (((demand u).toNat : ℕ) : ℝ) = (demand u : ℝ) := by exact_mod_cast this
        linarith
      · have : (demand u).toNat = 0 := Int.toNat_of_nonpos (le_of_not_ge hd)
        simp [this, hM]
    have hneg_le : ∀ u ∈ U, (((-demand u).toNat : ℕ) : ℝ) ≤ M := by
      intro u hu
      have h1 := (abs_le.mp (hbd u hu)).1
      by_cases hd : 0 ≤ -demand u
      · have : ((-demand u).toNat : ℤ) = -demand u := Int.toNat_of_nonneg hd
        have : (((-demand u).toNat : ℕ) : ℝ) = -(demand u : ℝ) := by exact_mod_cast this
        linarith
      · have : (-demand u).toNat = 0 := Int.toNat_of_nonpos (le_of_not_ge hd)
        simp [this, hM]
    have hsumA_le : ((∑ u ∈ A, (demand u).toNat : ℕ) : ℝ) ≤ sA * M := by
      push_cast
      calc ∑ u ∈ A, (((demand u).toNat : ℕ) : ℝ)
          ≤ ∑ _u ∈ A, M := Finset.sum_le_sum fun u hu => hpos_le u (hA_sub hu)
        _ = sA * M := by simp [sA]
    have hsumUB_le : ((∑ u ∈ U \ B, (-demand u).toNat : ℕ) : ℝ) ≤ sUB * M := by
      push_cast
      calc ∑ u ∈ U \ B, (((-demand u).toNat : ℕ) : ℝ)
          ≤ ∑ _u ∈ U \ B, M := Finset.sum_le_sum fun u hu => hneg_le u (Finset.mem_sdiff.mp hu).1
        _ = sUB * M := by simp [sUB]
    have hlhs_le_A : lhs ≤ sA * M := by
      dsimp only [lhs]
      have : (0 : ℝ) ≤ ((∑ u ∈ B, (-demand u).toNat : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hlhs_le_UB : lhs ≤ sUB * M := by
      dsimp only [lhs]
      have htot : ∑ u ∈ U, (demand u).toNat = ∑ u ∈ U, (-demand u).toNat := by
        have hZ : (∑ u ∈ U, ((demand u).toNat : ℤ)) - (∑ u ∈ U, ((-demand u).toNat : ℤ)) = 0 := by
          rw [← Finset.sum_sub_distrib]
          simpa only [hsup_dem_eq] using hbal
        exact_mod_cast sub_eq_zero.mp hZ
      have hA_le_U : ∑ u ∈ A, (demand u).toNat ≤ ∑ u ∈ U, (demand u).toNat :=
        Finset.sum_le_sum_of_subset hA_sub
      have hB_split : ∑ u ∈ B, (-demand u).toNat + ∑ u ∈ U \ B, (-demand u).toNat =
          ∑ u ∈ U, (-demand u).toNat := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB_sub]
      have hleN : ∑ u ∈ A, (demand u).toNat ≤
          ∑ u ∈ B, (-demand u).toNat + ∑ u ∈ U \ B, (-demand u).toNat := by omega
      have hleR : ((∑ u ∈ A, (demand u).toNat : ℕ) : ℝ) ≤
          ((∑ u ∈ B, (-demand u).toNat : ℕ) : ℝ) + ((∑ u ∈ U \ B, (-demand u).toNat : ℕ) : ℝ) := by
        exact_mod_cast hleN
      linarith
    have hsA_le_K : sA ≤ K := by dsimp only [sA, K]; exact_mod_cast Finset.card_le_card hA_sub
    have hlhs_le_K : lhs ≤ K * M := le_trans hlhs_le_A (mul_le_mul_of_nonneg_right hsA_le_K hM)
    have hsA_le_BsAB : sA ≤ sB + sAB := by
      have hsub : A ⊆ B ∪ (A \ B) := fun u hu => by
        by_cases h : u ∈ B
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, h⟩)
      have hN : A.card ≤ B.card + (A \ B).card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      dsimp only [sA, sB, sAB]; exact_mod_cast hN
    have hsUB_le_UAsAB : sUB ≤ sUA + sAB := by
      have hsub : U \ B ⊆ (U \ A) ∪ (A \ B) := fun u hu => by
        rcases Finset.mem_sdiff.mp hu with ⟨huU, huB⟩
        by_cases h : u ∈ A
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, huB⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huU, h⟩)
      have hN : (U \ B).card ≤ (U \ A).card + (A \ B).card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      dsimp only [sUB, sUA, sAB]; exact_mod_cast hN
    have hsUA_eq : sUA = K - sA := by
      have hN : (U \ A).card + A.card = U.card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
            Finset.sdiff_union_of_subset hA_sub]
      have hR : sUA + sA = K := by dsimp only [sUA, sA, K]; exact_mod_cast hN
      linarith
    have hsUB_eq : sUB = K - sB := by
      have hN : (U \ B).card + B.card = U.card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
            Finset.sdiff_union_of_subset hB_sub]
      have hR : sUB + sB = K := by dsimp only [sUB, sB, K]; exact_mod_cast hN
      linarith
    have heBA_nonneg : 0 ≤ eBA := Nat.cast_nonneg _
    have hsAB_nonneg : 0 ≤ sAB := Nat.cast_nonneg _
    have hK_nonneg : 0 ≤ K := Nat.cast_nonneg _
    have hντK : νs * K ≤ τs * K := mul_le_mul_of_nonneg_right hντ hK_nonneg
    have hταK : 4 * τs * K ≤ αs * K := mul_le_mul_of_nonneg_right hτα hK_nonneg
    -- Case 1: sAB ≥ νs * K / 2
    by_cases hAB_big : νs * K / 2 ≤ sAB
    · have h1 : K * M ≤ sAB * (C_vtx : ℝ) := by
        have hmul : (νs * K / 2) * (C_vtx : ℝ) ≤ sAB * (C_vtx : ℝ) :=
          mul_le_mul_of_nonneg_right hAB_big (Nat.cast_nonneg _)
        have h2 : K * M ≤ (νs * K / 2) * (C_vtx : ℝ) := by
          have : K * (2 * M) ≤ K * ((C_vtx : ℝ) * νs) :=
            mul_le_mul_of_nonneg_left hC_vtx hK_nonneg
          linarith
        linarith
      have h3 : 0 ≤ eBA * (C_edge : ℝ) := mul_nonneg heBA_nonneg (Nat.cast_nonneg _)
      linarith
    push_neg at hAB_big
    -- Case 2a: sB ≤ τs * K
    by_cases hB_small : sB ≤ τs * K
    · have heBA_ge : sB * ((αs / 2) * K) ≤ eBA := by
        have hcard_eq : eBA = ∑ u ∈ B, ((R_star.filter (fun e => e.1 = u ∧ e.2 ∈ U \ A)).card : ℝ) := by
          dsimp only [eBA]; exact_mod_cast card_cross_eq_sum_out R_star B (U \ A)
        rw [hcard_eq]
        calc sB * ((αs / 2) * K)
            = ∑ _u ∈ B, ((αs / 2) * K) := by simp [sB]
          _ ≤ ∑ u ∈ B, ((R_star.filter (fun e => e.1 = u ∧ e.2 ∈ U \ A)).card : ℝ) := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hd := (hdeg u (hB_sub hu)).1
              have hle : (dOut R_star u : ℝ) ≤
                  sA + ((R_star.filter (fun e => e.1 = u ∧ e.2 ∈ U \ A)).card : ℝ) := by
                dsimp only [sA]; exact_mod_cast card_filter_out_sdiff hRsub hA_sub u
              have hA_small : sA ≤ (αs / 2) * K := by linarith
              linarith
      have h1 : sB * M ≤ eBA * (C_edge : ℝ) := by
        have hmul1 : sB * M ≤ sB * ((C_edge : ℝ) * (αs / 2) * K) :=
          mul_le_mul_of_nonneg_left hC_edge_α (Nat.cast_nonneg _)
        have hmul2 : sB * ((αs / 2) * K) * (C_edge : ℝ) ≤ eBA * (C_edge : ℝ) :=
          mul_le_mul_of_nonneg_right heBA_ge (Nat.cast_nonneg _)
        linarith
      have h2 : sAB * M ≤ sAB * (C_vtx : ℝ) := mul_le_mul_of_nonneg_left hC_vtx_M hsAB_nonneg
      have h3 : lhs ≤ sB * M + sAB * M := by nlinarith only [hlhs_le_A, hsA_le_BsAB, hM]
      linarith
    push_neg at hB_small
    -- Case 2b: sUA ≤ τs * K
    by_cases hUA_small : sUA ≤ τs * K
    · have heBA_ge : sUA * ((αs / 2) * K) ≤ eBA := by
        have hcard_eq : eBA = ∑ v ∈ U \ A, ((R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v)).card : ℝ) := by
          dsimp only [eBA]; exact_mod_cast card_cross_eq_sum_in R_star B (U \ A)
        rw [hcard_eq]
        calc sUA * ((αs / 2) * K)
            = ∑ _v ∈ U \ A, ((αs / 2) * K) := by simp [sUA]
          _ ≤ ∑ v ∈ U \ A, ((R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v)).card : ℝ) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hd := (hdeg v (Finset.mem_sdiff.mp hv).1).2
              have hle : (dIn R_star v : ℝ) ≤
                  sUB + ((R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v)).card : ℝ) := by
                dsimp only [sUB]; exact_mod_cast card_filter_in_sdiff (B := B) hRsub v
              have hUB_small : sUB ≤ (αs / 2) * K := by linarith
              linarith
      have h1 : sUA * M ≤ eBA * (C_edge : ℝ) := by
        have hmul1 : sUA * M ≤ sUA * ((C_edge : ℝ) * (αs / 2) * K) :=
          mul_le_mul_of_nonneg_left hC_edge_α (Nat.cast_nonneg _)
        have hmul2 : sUA * ((αs / 2) * K) * (C_edge : ℝ) ≤ eBA * (C_edge : ℝ) :=
          mul_le_mul_of_nonneg_right heBA_ge (Nat.cast_nonneg _)
        linarith
      have h2 : sAB * M ≤ sAB * (C_vtx : ℝ) := mul_le_mul_of_nonneg_left hC_vtx_M hsAB_nonneg
      have h3 : lhs ≤ sUA * M + sAB * M := by nlinarith only [hlhs_le_UB, hsUB_le_UAsAB, hM]
      linarith
    push_neg at hUA_small
    -- Case 2c: sB > (1 - τs) * K
    by_cases hB_large : (1 - τs) * K < sB
    · have hUB_lt : sUB < τs * K := by linarith
      have heBA_ge : sUB * ((αs / 2) * K) ≤ eBA := by
        have hcard_eq : eBA = ∑ v ∈ U \ A, ((R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v)).card : ℝ) := by
          dsimp only [eBA]; exact_mod_cast card_cross_eq_sum_in R_star B (U \ A)
        rw [hcard_eq]
        have h1 : sUA * ((αs / 2) * K) ≤ ∑ v ∈ U \ A, ((R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v)).card : ℝ) := by
          calc sUA * ((αs / 2) * K)
              = ∑ _v ∈ U \ A, ((αs / 2) * K) := by simp [sUA]
            _ ≤ ∑ v ∈ U \ A, ((R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v)).card : ℝ) := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hd := (hdeg v (Finset.mem_sdiff.mp hv).1).2
                have hle : (dIn R_star v : ℝ) ≤
                    sUB + ((R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v)).card : ℝ) := by
                  dsimp only [sUB]; exact_mod_cast card_filter_in_sdiff (B := B) hRsub v
                have hUB_small : sUB ≤ (αs / 2) * K := by linarith
                linarith
        have h2 : sUB * ((αs / 2) * K) ≤ sUA * ((αs / 2) * K) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hK_nonneg)
        linarith
      have h1 : sUB * M ≤ eBA * (C_edge : ℝ) := by
        have hmul1 : sUB * M ≤ sUB * ((C_edge : ℝ) * (αs / 2) * K) :=
          mul_le_mul_of_nonneg_left hC_edge_α (Nat.cast_nonneg _)
        have hmul2 : sUB * ((αs / 2) * K) * (C_edge : ℝ) ≤ eBA * (C_edge : ℝ) :=
          mul_le_mul_of_nonneg_right heBA_ge (Nat.cast_nonneg _)
        linarith
      have h2 : 0 ≤ sAB * (C_vtx : ℝ) := mul_nonneg hsAB_nonneg (Nat.cast_nonneg _)
      linarith
    push_neg at hB_large
    -- Case 2d: τs * K < sB ≤ (1 - τs) * K (robust outexpansion!)
    let RN : Finset V := U.filter (fun v => νs * K ≤ ((B.filter (fun u => (u, v) ∈ R_star)).card : ℝ))
    have hRN_card : sB + νs * K ≤ (RN.card : ℝ) := hexp B hB_sub (le_of_lt hB_small) hB_large
    have hRNsdiff_card : νs * K / 2 ≤ ((RN \ A).card : ℝ) := by
      have hN : RN.card ≤ (RN \ A).card + A.card := by
        have hsub : RN ⊆ (RN \ A) ∪ A := fun v hv => by
          by_cases h : v ∈ A
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hR : (RN.card : ℝ) ≤ ((RN \ A).card : ℝ) + sA := by dsimp only [sA]; exact_mod_cast hN
      linarith
    have heBA_ge : (νs * K / 2) * (νs * K) ≤ eBA := by
      have hcard_eq : eBA = ∑ v ∈ U \ A, ((R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v)).card : ℝ) := by
        dsimp only [eBA]; exact_mod_cast card_cross_eq_sum_in R_star B (U \ A)
      rw [hcard_eq]
      have hsub : RN \ A ⊆ U \ A := Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) (Finset.Subset.refl A)
      have h1 : ((RN \ A).card : ℝ) * (νs * K) ≤
          ∑ v ∈ RN \ A, ((R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v)).card : ℝ) := by
        calc ((RN \ A).card : ℝ) * (νs * K)
            = ∑ _v ∈ RN \ A, (νs * K) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ RN \ A, ((R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v)).card : ℝ) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hvRN : v ∈ RN := (Finset.mem_sdiff.mp hv).1
              have hge := (Finset.mem_filter.mp hvRN).2
              rwa [card_filter_in_eq_B_filter]
      have h2 : ∑ v ∈ RN \ A, ((R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v)).card : ℝ) ≤
          ∑ v ∈ U \ A, ((R_star.filter (fun e => e.1 ∈ B ∧ e.2 = v)).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
      have h3 : (νs * K / 2) * (νs * K) ≤ ((RN \ A).card : ℝ) * (νs * K) :=
        mul_le_mul_of_nonneg_right hRNsdiff_card (mul_nonneg (le_of_lt hνs) hK_nonneg)
      linarith
    have h1 : K * M ≤ eBA * (C_edge : ℝ) := by
      have hmul1 : K * (2 * M) ≤ K * ((C_edge : ℝ) * νs ^ 2 * K) :=
        mul_le_mul_of_nonneg_left hC_edge hK_nonneg
      have hmul2 : ((νs * K / 2) * (νs * K)) * (C_edge : ℝ) ≤ eBA * (C_edge : ℝ) :=
        mul_le_mul_of_nonneg_right heBA_ge (Nat.cast_nonneg _)
      have hrew : ((νs * K / 2) * (νs * K)) * (C_edge : ℝ) = K * ((C_edge : ℝ) * νs ^ 2 * K) / 2 := by ring
      linarith
    have h2 : 0 ≤ sAB * (C_vtx : ℝ) := mul_nonneg hsAB_nonneg (Nat.cast_nonneg _)
    linarith
  -- Apply MaxFlow.exists_integral_flow!
  obtain ⟨g, hg_cap, hg_bal⟩ := exists_integral_flow cap sup dem hbal_net hcut
  -- Extract f : V → V → ℕ
  let f : V → V → ℕ := fun u v =>
    if hu : u ∈ U then if hv : v ∈ U then g (⟨u, hu⟩, true) (⟨v, hv⟩, false) else 0 else 0
  -- Helper: sums over U match sums over U'
  have hsum_out_f : ∀ (u : V) (hu : u ∈ U),
      ∑ v ∈ U, f u v = ∑ v : U', g (⟨u, hu⟩, true) (v, false) := by
    intro u hu
    rw [← Finset.sum_coe_sort U]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [f, dif_pos hu, dif_pos v.2]
  have hsum_in_f : ∀ (u : V) (hu : u ∈ U),
      ∑ v ∈ U, f v u = ∑ v : U', g (v, true) (⟨u, hu⟩, false) := by
    intro u hu
    rw [← Finset.sum_coe_sort U]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [f, dif_pos v.2, dif_pos hu]
  -- Simplify g sums at (u, false) and (u, true)
  have hg_false_out : ∀ u : U', ∑ y : U' × Bool, g (u, false) y = g (u, false) (u, true) := by
    intro u
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have h0 : ∀ v : U', g (u, false) (v, false) = 0 := fun v =>
      Nat.eq_zero_of_le_zero (hg_cap (u, false) (v, false))
    simp only [h0, add_zero]
    refine Finset.sum_eq_single u (fun v _ hne => ?_) (fun h => (h (Finset.mem_univ u)).elim)
    have hcap0 : cap (u, false) (v, true) = 0 := by simp [cap, Ne.symm hne]
    exact Nat.eq_zero_of_le_zero (hcap0 ▸ hg_cap (u, false) (v, true))
  have hg_false_in : ∀ u : U', ∑ y : U' × Bool, g y (u, false) = ∑ v : U', g (v, true) (u, false) := by
    intro u
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have h0 : ∀ v : U', g (v, false) (u, false) = 0 := fun v =>
      Nat.eq_zero_of_le_zero (hg_cap (v, false) (u, false))
    simp [h0]
  have hg_true_out : ∀ u : U', ∑ y : U' × Bool, g (u, true) y = ∑ v : U', g (u, true) (v, false) := by
    intro u
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have h0 : ∀ v : U', g (u, true) (v, true) = 0 := fun v =>
      Nat.eq_zero_of_le_zero (hg_cap (u, true) (v, true))
    simp [h0]
  have hg_true_in : ∀ u : U', ∑ y : U' × Bool, g y (u, true) = g (u, false) (u, true) := by
    intro u
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have h0 : ∀ v : U', g (v, true) (u, true) = 0 := fun v =>
      Nat.eq_zero_of_le_zero (hg_cap (v, true) (u, true))
    simp only [h0, zero_add]
    refine Finset.sum_eq_single u (fun v _ hne => ?_) (fun h => (h (Finset.mem_univ u)).elim)
    have hcap0 : cap (v, false) (u, true) = 0 := by simp [cap, hne]
    exact Nat.eq_zero_of_le_zero (hcap0 ▸ hg_cap (v, false) (u, true))
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro u v hpos
    by_cases hu : u ∈ U
    · by_cases hv : v ∈ U
      · simp only [f, dif_pos hu, dif_pos hv] at hpos
        have hle := hg_cap (⟨u, hu⟩, true) (⟨v, hv⟩, false)
        by_contra hnot
        have hcap0 : cap (⟨u, hu⟩, true) (⟨v, hv⟩, false) = 0 := by simp [cap, hnot]
        omega
      · simp [f, hu, hv] at hpos
    · simp [f, hu] at hpos
  · intro u v
    by_cases hu : u ∈ U
    · by_cases hv : v ∈ U
      · simp only [f, dif_pos hu, dif_pos hv]
        have hle := hg_cap (⟨u, hu⟩, true) (⟨v, hv⟩, false)
        by_cases hR : (u, v) ∈ R_star
        · simpa [cap, hR] using hle
        · have : cap (⟨u, hu⟩, true) (⟨v, hv⟩, false) = 0 := by simp [cap, hR]
          omega
      · simp [f, hu, hv]
    · simp [f, hu]
  · intro u hu
    have hbf : ((g (⟨u, hu⟩, false) (⟨u, hu⟩, true) : ℕ) : ℤ) -
        ((∑ v : U', g (v, true) (⟨u, hu⟩, false) : ℕ) : ℤ) = ((demand u).toNat : ℤ) := by
      have h := hg_bal (⟨u, hu⟩, false)
      have hsf : sup (⟨u, hu⟩, false) = (demand u).toNat := if_pos rfl
      have hdf : dem (⟨u, hu⟩, false) = 0 := if_neg (by simp)
      rw [hsf, hdf, Nat.cast_zero, sub_zero] at h
      rw [← Nat.cast_sum, ← Nat.cast_sum, hg_false_out, hg_false_in] at h
      exact h
    have hbt : ((∑ v : U', g (⟨u, hu⟩, true) (v, false) : ℕ) : ℤ) -
        ((g (⟨u, hu⟩, false) (⟨u, hu⟩, true) : ℕ) : ℤ) = -((-demand u).toNat : ℤ) := by
      have h := hg_bal (⟨u, hu⟩, true)
      have hst : sup (⟨u, hu⟩, true) = 0 := if_neg (by simp)
      have hdt : dem (⟨u, hu⟩, true) = (-demand u).toNat := if_pos rfl
      rw [hst, hdt, Nat.cast_zero, zero_sub] at h
      rw [← Nat.cast_sum, ← Nat.cast_sum, hg_true_out, hg_true_in] at h
      exact h
    have hvtx : g (⟨u, hu⟩, false) (⟨u, hu⟩, true) ≤ C_vtx := by
      simpa [cap] using hg_cap (⟨u, hu⟩, false) (⟨u, hu⟩, true)
    rw [hsum_out_f u hu, hsum_in_f u hu]
    constructor <;> omega
  · intro u hu
    have hbf : ((g (⟨u, hu⟩, false) (⟨u, hu⟩, true) : ℕ) : ℤ) -
        ((∑ v : U', g (v, true) (⟨u, hu⟩, false) : ℕ) : ℤ) = ((demand u).toNat : ℤ) := by
      have h := hg_bal (⟨u, hu⟩, false)
      have hsf : sup (⟨u, hu⟩, false) = (demand u).toNat := if_pos rfl
      have hdf : dem (⟨u, hu⟩, false) = 0 := if_neg (by simp)
      rw [hsf, hdf, Nat.cast_zero, sub_zero] at h
      rw [← Nat.cast_sum, ← Nat.cast_sum, hg_false_out, hg_false_in] at h
      exact h
    have hbt : ((∑ v : U', g (⟨u, hu⟩, true) (v, false) : ℕ) : ℤ) -
        ((g (⟨u, hu⟩, false) (⟨u, hu⟩, true) : ℕ) : ℤ) = -((-demand u).toNat : ℤ) := by
      have h := hg_bal (⟨u, hu⟩, true)
      have hst : sup (⟨u, hu⟩, true) = 0 := if_neg (by simp)
      have hdt : dem (⟨u, hu⟩, true) = (-demand u).toNat := if_pos rfl
      rw [hst, hdt, Nat.cast_zero, zero_sub] at h
      rw [← Nat.cast_sum, ← Nat.cast_sum, hg_true_out, hg_true_in] at h
      exact h
    rw [← Nat.cast_sum, ← Nat.cast_sum, hsum_out_f u hu, hsum_in_f u hu]
    have hsd := hsup_dem_eq u
    omega

end RobustFlow

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Balance.RobustFlow
