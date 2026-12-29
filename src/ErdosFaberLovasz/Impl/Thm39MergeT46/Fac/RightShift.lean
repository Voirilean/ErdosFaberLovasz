import Mathlib
import ErdosFaberLovasz.Specs.Thm39MergeT46Aux

/-!
# Right-shifted short walks and reduced-digraph degree bounds

For a 1-factor `σ` of the reduced digraph `R = reducedHighGraph ε d P G'`, an edge from
cluster `P.cl u` to cluster `P.cl (σ v)` removes one vertex from `A u` and one vertex from
`B v`. Thus balancing `|A k| = |B k|` requires short `Nodup` walks with step relation
`(u, σ v) ∈ R` avoiding an overused set `Bad` of size `≤ (ν/8) L`.

This module proves:
1. `exists_right_shifted_walk`: existence of such right-shifted walks of length `≤ ⌈8/ν⌉ + 3`
   from robust `(ν/4, 3τ)`-outexpansion and minimum semidegree `(α/2) L` of `R`.
2. `partition_card_eq`, `reduced_isLoopless`, `reduced_min_semidegree`, `reduced_card_ge_two`:
   basic properties of `EqualPartition` and `reducedHighGraph` under the hypotheses of
   `ConnectedFactorStatement`.
-/

namespace ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.RightShift

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39MergeT46Aux

section RightShiftWalks

private def outNbrs {L : ℕ} (R : Finset (Fin L × Fin L)) (u : Fin L) : Finset (Fin L) :=
  Finset.univ.filter (fun v => (u, v) ∈ R)

private lemma mem_outNbrs {L : ℕ} {R : Finset (Fin L × Fin L)} {u v : Fin L} :
    v ∈ outNbrs R u ↔ (u, v) ∈ R := by
  simp [outNbrs]

private lemma card_outNbrs {L : ℕ} (R : Finset (Fin L × Fin L)) (u : Fin L) :
    (outNbrs R u).card = dOut R u := by
  unfold outNbrs dOut
  refine Finset.card_bij (fun v _ => (u, v)) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨hv, trivial⟩
  · intro _ _ _ _ h
    exact congrArg Prod.snd h
  · intro p hp
    simp only [Finset.mem_filter] at hp
    refine ⟨p.2, ?_, Prod.ext hp.2.symm rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hp.2]
    exact hp.1

private lemma card_inNbrs {L : ℕ} (R : Finset (Fin L × Fin L)) (v : Fin L) :
    (inNbrs R v).card = dIn R v := by
  unfold inNbrs dIn
  refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu, trivial⟩
  · intro _ _ _ _ h
    exact congrArg Prod.fst h
  · intro p hp
    simp only [Finset.mem_filter] at hp
    refine ⟨p.1, ?_, Prod.ext rfl hp.2.symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hp.2]
    exact hp.1

private lemma robustOutNbrs_subset_biUnion {L : ℕ} {ν : ℝ} (hν : 0 < ν) (hL : 0 < L)
    (R : Finset (Fin L × Fin L)) (S : Finset (Fin L)) :
    robustOutNbrs ν R S ⊆ S.biUnion (outNbrs R) := by
  intro y hy
  simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
    Fintype.card_fin] at hy
  have hpos : (0 : ℝ) < ((inNbrs R y ∩ S).card : ℝ) :=
    lt_of_lt_of_le (mul_pos hν (Nat.cast_pos.mpr hL)) hy
  have hcard_pos : 0 < (inNbrs R y ∩ S).card := by exact_mod_cast hpos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard_pos
  rw [Finset.mem_inter] at hx
  rw [Finset.mem_biUnion]
  refine ⟨x, hx.2, ?_⟩
  rw [mem_outNbrs]
  simpa [inNbrs] using hx.1

private lemma exists_inNbr_of_large {L : ℕ} {α τ : ℝ} (hα : 0 < α) (hτ : 100 * τ ≤ α)
    (hL : 0 < L) (R : Finset (Fin L × Fin L))
    (hdeg : ∀ i : Fin L, (α / 2) * (L : ℝ) ≤ (dIn R i : ℝ))
    (S : Finset (Fin L)) (hS : (1 - 3 * τ) * (L : ℝ) < (S.card : ℝ)) (y : Fin L) :
    ∃ x ∈ S, (x, y) ∈ R := by
  by_contra hnone
  push_neg at hnone
  have hsub : inNbrs R y ⊆ Sᶜ := by
    intro x hx
    rw [Finset.mem_compl]
    intro hxS
    exact hnone x hxS (by simpa [inNbrs] using hx)
  have hle : (inNbrs R y).card ≤ Sᶜ.card := Finset.card_le_card hsub
  have hcompl : Sᶜ.card = L - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  rw [card_inNbrs, hcompl] at hle
  have hS_le : S.card ≤ L := by simpa using Finset.card_le_univ S
  have hleR : (dIn R y : ℝ) ≤ (L : ℝ) - (S.card : ℝ) := by
    have h1 : (dIn R y : ℝ) ≤ ((L - S.card : ℕ) : ℝ) := by exact_mod_cast hle
    rwa [Nat.cast_sub hS_le] at h1
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have h1 : (α / 2) * (L : ℝ) ≤ (dIn R y : ℝ) := hdeg y
  have h2 : (L : ℝ) - (S.card : ℝ) < 3 * τ * (L : ℝ) := by linarith
  have h3 : (α / 2) * (L : ℝ) < 3 * τ * (L : ℝ) := lt_of_le_of_lt (le_trans h1 hleR) h2
  have h4 : α / 2 < 3 * τ := by nlinarith
  linarith

private lemma chain'_append_singleton {α : Type*} {r : α → α → Prop} {w : List α} {u x : α}
    (hw : w.Chain' r) (hlast : w.getLast? = some u) (hux : r u x) :
    (w ++ [x]).Chain' r := by
  induction w with
  | nil => simp at hlast
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [hux]
    | cons b t' =>
      simp only [List.cons_append, List.Chain', List.chain_cons] at hw ⊢
      refine ⟨hw.1, ih hw.2 ?_⟩
      simpa using hlast

private lemma chain'_suffix {α : Type*} {r : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).Chain' r) : l₂.Chain' r := by
  induction l₁ with
  | nil => simpa using h
  | cons _ _ ih =>
    simp only [List.cons_append] at h
    exact ih (List.Chain'.tail h)

private lemma dedup_walk {α : Type*} [DecidableEq α] {r : α → α → Prop} :
    ∀ (n : ℕ) (w : List α) (a b : α),
      w.length ≤ n →
      w.head? = some a →
      w.getLast? = some b →
      w.Chain' r →
      ∃ w' : List α,
        w'.Nodup ∧
        w'.head? = some a ∧
        w'.getLast? = some b ∧
        w'.length ≤ w.length ∧
        (∀ z ∈ w', z ∈ w) ∧
        w'.Chain' r := by
  intro n
  induction n with
  | zero =>
    intro w a _ hlen hhead
    have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    simp [hw] at hhead
  | succ n ih =>
    intro w a b hlen hhead hlast hchain
    match w with
    | [] => simp at hhead
    | [x] =>
      exact ⟨[x], List.nodup_singleton x, hhead, hlast, le_rfl, fun _ hz => hz, hchain⟩
    | x :: y :: t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      by_cases hmem : x ∈ (y :: t)
      · obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hmem
        have hlen_eq : (y :: t).length = l₁.length + (x :: l₂).length := by
          rw [heq, List.length_append]
        have hlen' : (x :: l₂).length ≤ n := by
          simp only [List.length_cons] at hlen hlen_eq ⊢
          omega
        have hlast' : (x :: l₂).getLast? = some b := by
          have h1 : (x :: (l₁ ++ x :: l₂)).getLast? = some b := by
            rw [← heq]; exact hlast
          have hne : (x :: l₂) ≠ [] := List.cons_ne_nil _ _
          have h2 : ((x :: l₁) ++ (x :: l₂)).getLast? = (x :: l₂).getLast? :=
            List.getLast?_append_of_ne_nil _ hne
          simpa using h2.symm.trans h1
        have hchain' : (x :: l₂).Chain' r := by
          have h1 : ((x :: l₁) ++ (x :: l₂)).Chain' r := by
            simpa [heq] using hchain
          exact chain'_suffix h1
        obtain ⟨w', hnodup, hh, hl, hwl, hsub, hwc⟩ :=
          ih (x :: l₂) x b hlen' rfl hlast' hchain'
        refine ⟨w', hnodup, hh, hl, ?_, ?_, hwc⟩
        · simp only [List.length_cons] at hwl hlen_eq ⊢
          omega
        · intro z hz
          have hz' := hsub z hz
          rcases List.mem_cons.mp hz' with rfl | hzl2
          · exact List.mem_cons_self _ _
          · apply List.mem_cons_of_mem x
            rw [heq]
            exact List.mem_append_right l₁ (List.mem_cons_of_mem x hzl2)
      · have hlen' : (y :: t).length ≤ n := by
          simp only [List.length_cons] at hlen ⊢
          omega
        have hlast' : (y :: t).getLast? = some b := by simpa using hlast
        have hchain' : (y :: t).Chain' r := List.Chain'.tail hchain
        have hxy : r x y := (List.chain_cons.mp hchain).1
        obtain ⟨w', hnodup, hh, hl, hwl, hsub, hwc⟩ :=
          ih (y :: t) y b hlen' rfl hlast' hchain'
        have hx_not_mem : x ∉ w' := fun hx => hmem (hsub x hx)
        refine ⟨x :: w', List.nodup_cons.mpr ⟨hx_not_mem, hnodup⟩, rfl, ?_, ?_, ?_, ?_⟩
        · cases hw' : w' with
          | nil => simp [hw'] at hh
          | cons c cs =>
            rw [hw'] at hl
            simpa using hl
        · simp only [List.length_cons] at hwl ⊢
          omega
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hzw'
          · exact List.mem_cons_self _ _
          · exact List.mem_cons_of_mem _ (hsub z hzw')
        · cases hw' : w' with
          | nil => simp [hw'] at hh
          | cons c cs =>
            rw [hw'] at hh hwc
            simp only [List.head?_cons, Option.some.injEq] at hh
            subst hh
            exact List.chain_cons.mpr ⟨hxy, hwc⟩

private def rReach {L : ℕ} (R : Finset (Fin L × Fin L)) (σ : Equiv.Perm (Fin L))
    (Bad : Finset (Fin L)) (a : Fin L) : ℕ → Finset (Fin L)
  | 0 => {a}
  | t + 1 =>
    rReach R σ Bad a t ∪
      Finset.univ.filter (fun v => v ∉ Bad ∧ ∃ u ∈ rReach R σ Bad a t, (u, σ v) ∈ R)

private lemma rReach_mono {L : ℕ} (R : Finset (Fin L × Fin L)) (σ : Equiv.Perm (Fin L))
    (Bad : Finset (Fin L)) (a : Fin L) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    rReach R σ Bad a t₁ ⊆ rReach R σ Bad a t₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | @step _ _ ih =>
    intro x hx
    exact Finset.mem_union_left _ (ih hx)

private lemma rReach_walk {L : ℕ} (R : Finset (Fin L × Fin L)) (σ : Equiv.Perm (Fin L))
    (Bad : Finset (Fin L)) (a : Fin L) (ha : a ∉ Bad) :
    ∀ t : ℕ, ∀ x ∈ rReach R σ Bad a t,
      ∃ w : List (Fin L),
        w.head? = some a ∧
        w.getLast? = some x ∧
        w.length ≤ t + 1 ∧
        (∀ z ∈ w, z ∉ Bad) ∧
        w.Chain' (fun u v => (u, σ v) ∈ R) := by
  intro t
  induction t with
  | zero =>
    intro x hx
    simp only [rReach, Finset.mem_singleton] at hx
    rcases hx with rfl
    exact ⟨[x], rfl, rfl, le_rfl, fun z hz => by rw [List.mem_singleton.mp hz]; exact ha,
      List.chain'_singleton x⟩
  | succ t ih =>
    intro x hx
    simp only [rReach, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with hprev | ⟨hxBad, u, hu, hux⟩
    · obtain ⟨w, hh, hl, hlen, hgood, hch⟩ := ih x hprev
      exact ⟨w, hh, hl, Nat.le_succ_of_le hlen, hgood, hch⟩
    · obtain ⟨w, hh, hl, hlen, hgood, hch⟩ := ih u hu
      refine ⟨w ++ [x], ?_, ?_, ?_, ?_, chain'_append_singleton hch hl hux⟩
      · cases w with
        | nil => simp at hh
        | cons _ _ => simpa using hh
      · simp
      · simp only [List.length_append, List.length_singleton]
        omega
      · intro z hz
        simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with hzw | rfl
        · exact hgood z hzw
        · exact hxBad

private lemma card_sdiff_ge_real {α : Type*} [DecidableEq α] (S B : Finset α) :
    (S.card : ℝ) - (B.card : ℝ) ≤ ((S \ B).card : ℝ) := by
  have hle : S.card ≤ (S \ B).card + B.card := by
    have hsub : S ⊆ (S \ B) ∪ B := by
      intro x hx
      by_cases hxb : x ∈ B
      · exact Finset.mem_union_right _ hxb
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxb⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hleR : (S.card : ℝ) ≤ ((S \ B).card : ℝ) + (B.card : ℝ) := by exact_mod_cast hle
  linarith

/-- Short `Nodup` right-shifted walks `(u, σ v) ∈ R` avoiding any `Bad` of size `≤ (ν/8) L`. -/
theorem exists_right_shifted_walk {α ν τ : ℝ}
    (hα0 : 0 < α) (hν0 : 0 < ν) (hντ : ν ≤ τ) (h100τ : 100 * τ ≤ α)
    {L : ℕ} (hL : 2 ≤ L)
    (R : Finset (Fin L × Fin L))
    (hexp : IsRobustOutExpander (ν / 4) (3 * τ) R)
    (hdeg : ∀ i : Fin L, (α / 2) * (L : ℝ) ≤ (dOut R i : ℝ) ∧
                          (α / 2) * (L : ℝ) ≤ (dIn R i : ℝ))
    (σ : Equiv.Perm (Fin L))
    (Bad : Finset (Fin L)) (hBad : (Bad.card : ℝ) ≤ (ν / 8) * (L : ℝ))
    (a b : Fin L) (ha : a ∉ Bad) (hb : b ∉ Bad) :
    ∃ w : List (Fin L),
      w.Nodup ∧
      w.head? = some a ∧
      w.getLast? = some b ∧
      w.length ≤ Nat.ceil (8 / ν) + 3 ∧
      (∀ x ∈ w, x ∉ Bad) ∧
      w.Chain' (fun u v => (u, σ v) ∈ R) := by
  have hLpos : 0 < L := by omega
  have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
  -- Step 1: lower bound on `rReach R σ Bad a 1`
  have hreach1_sub : (outNbrs R a).image σ.symm \ Bad ⊆ rReach R σ Bad a 1 := by
    intro v hv
    rw [Finset.mem_sdiff, Finset.mem_image] at hv
    obtain ⟨⟨y, hy, rfl⟩, hvBad⟩ := hv
    rw [mem_outNbrs] at hy
    simp only [rReach, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨hvBad, a, Finset.mem_singleton_self a, by simpa using hy⟩
  have hreach1_card : 3 * τ * (L : ℝ) ≤ ((rReach R σ Bad a 1).card : ℝ) := by
    have h1 : (((outNbrs R a).image σ.symm \ Bad).card : ℝ) ≤ ((rReach R σ Bad a 1).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hreach1_sub
    have h2 := card_sdiff_ge_real ((outNbrs R a).image σ.symm) Bad
    rw [Finset.card_image_of_injective _ σ.symm.injective, card_outNbrs] at h2
    have hda : (α / 2) * (L : ℝ) ≤ (dOut R a : ℝ) := (hdeg a).1
    nlinarith
  -- Step 2: expansion step for `rReach R σ Bad a t`
  have hexp_step : ∀ t : ℕ, 1 ≤ t →
      ((rReach R σ Bad a t).card : ℝ) ≤ (1 - 3 * τ) * (L : ℝ) →
      ((rReach R σ Bad a t).card : ℝ) + (ν / 8) * (L : ℝ) ≤
        ((rReach R σ Bad a (t + 1)).card : ℝ) := by
    intro t ht hupper
    let T := rReach R σ Bad a t
    have hT_lo : 3 * τ * (Fintype.card (Fin L) : ℝ) ≤ (T.card : ℝ) := by
      rw [Fintype.card_fin]
      have hmono : ((rReach R σ Bad a 1).card : ℝ) ≤ (T.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (rReach_mono R σ Bad a ht)
      exact le_trans hreach1_card hmono
    have hT_hi : (T.card : ℝ) ≤ (1 - 3 * τ) * (Fintype.card (Fin L) : ℝ) := by
      rw [Fintype.card_fin]
      exact hupper
    have hexpT := hexp.2.2 T hT_lo hT_hi
    rw [Fintype.card_fin] at hexpT
    have hsub : (robustOutNbrs (ν / 4) R T).image σ.symm \ Bad ⊆ rReach R σ Bad a (t + 1) := by
      intro v hv
      rw [Finset.mem_sdiff, Finset.mem_image] at hv
      obtain ⟨⟨y, hy, rfl⟩, hvBad⟩ := hv
      have hy_bi : y ∈ T.biUnion (outNbrs R) :=
        robustOutNbrs_subset_biUnion (by linarith) hLpos R T hy
      rw [Finset.mem_biUnion] at hy_bi
      obtain ⟨u, hu, huy⟩ := hy_bi
      simp only [rReach, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨hvBad, u, hu, by simpa [mem_outNbrs] using huy⟩
    have h1 : (((robustOutNbrs (ν / 4) R T).image σ.symm \ Bad).card : ℝ) ≤
        ((rReach R σ Bad a (t + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 := card_sdiff_ge_real ((robustOutNbrs (ν / 4) R T).image σ.symm) Bad
    rw [Finset.card_image_of_injective _ σ.symm.injective] at h2
    linarith
  -- Step 3: at `K = Nat.ceil (8 / ν)`, `rReach R σ Bad a (K + 1)` exceeds `(1 - 3τ) L`
  let K : ℕ := Nat.ceil (8 / ν)
  have hlarge : (1 - 3 * τ) * (L : ℝ) < ((rReach R σ Bad a (K + 1)).card : ℝ) := by
    by_contra hnot
    push_neg at hnot
    have hgrowth : ∀ k : ℕ, k ≤ K →
        ((rReach R σ Bad a 1).card : ℝ) + (k : ℝ) * ((ν / 8) * (L : ℝ)) ≤
          ((rReach R σ Bad a (k + 1)).card : ℝ) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have hupper : ((rReach R σ Bad a (k + 1)).card : ℝ) ≤ (1 - 3 * τ) * (L : ℝ) := by
          have hmono : ((rReach R σ Bad a (k + 1)).card : ℝ) ≤
              ((rReach R σ Bad a (K + 1)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (rReach_mono R σ Bad a (by omega))
          exact le_trans hmono hnot
        have hstep := hexp_step (k + 1) (by omega) hupper
        push_cast
        linarith
    have hK_bound := hgrowth K le_rfl
    have hK_ge : 8 / ν ≤ (K : ℝ) := Nat.le_ceil (8 / ν)
    have hKL : (L : ℝ) ≤ (K : ℝ) * ((ν / 8) * (L : ℝ)) := by
      have h1 : (8 / ν) * ((ν / 8) * (L : ℝ)) = (L : ℝ) := by field_simp; ring
      have h2 : (8 / ν) * ((ν / 8) * (L : ℝ)) ≤ (K : ℝ) * ((ν / 8) * (L : ℝ)) :=
        mul_le_mul_of_nonneg_right hK_ge (by positivity)
      linarith
    have hcard_le_L : ((rReach R σ Bad a (K + 1)).card : ℝ) ≤ (L : ℝ) := by
      have hle : (rReach R σ Bad a (K + 1)).card ≤ L := by
        simpa using Finset.card_le_univ (rReach R σ Bad a (K + 1))
      exact_mod_cast hle
    have hτpos : 0 < τ := lt_of_lt_of_le hν0 hντ
    nlinarith
  -- Step 4: reach `b` in one more step (`K + 2`)
  have hb_reach : b ∈ rReach R σ Bad a (K + 2) := by
    obtain ⟨u, hu, hub⟩ := exists_inNbr_of_large hα0 h100τ hLpos R (fun i => (hdeg i).2)
      (rReach R σ Bad a (K + 1)) hlarge (σ b)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb, u, hu, hub⟩)
  -- Step 5: extract walk and erase loops for `Nodup`
  obtain ⟨w0, hh0, hl0, hlen0, hgood0, hch0⟩ := rReach_walk R σ Bad a ha (K + 2) b hb_reach
  obtain ⟨w, hnodup, hh, hl, hwl, hsub, hch⟩ := dedup_walk w0.length w0 a b le_rfl hh0 hl0 hch0
  refine ⟨w, hnodup, hh, hl, ?_, fun z hz => hgood0 z (hsub z hz), hch⟩
  have : K + 2 + 1 = Nat.ceil (8 / ν) + 3 := rfl
  omega

end RightShiftWalks

section PartitionAndReduced

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The total cardinality of `V` splits as `|P.exc| + L * m`. -/
lemma partition_card_eq {L m : ℕ} (P : EqualPartition V L m) :
    Fintype.card V = P.exc.card + L * m := by
  have hunion : (Finset.univ : Finset V) =
      P.exc ∪ (Finset.univ : Finset (Fin L)).biUnion P.cl := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_iff,
      EqualPartition.exc, EqualPartition.cl, Finset.mem_filter, true_and]
    cases h : P.color v with
    | none => left; rfl
    | some i => right; exact ⟨i, rfl⟩
  have hdisj_exc : Disjoint P.exc ((Finset.univ : Finset (Fin L)).biUnion P.cl) := by
    rw [Finset.disjoint_left]
    intro v hv hbi
    simp only [EqualPartition.exc, EqualPartition.cl, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion] at hv hbi
    obtain ⟨i, hi⟩ := hbi
    rw [hv] at hi
    exact Option.noConfusion hi
  have hdisj_cl : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L))) P.cl := by
    intro i _ j _ hij
    change Disjoint (P.cl i) (P.cl j)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    rw [hvi] at hvj
    exact hij (Option.some.inj hvj)
  calc Fintype.card V
      = (Finset.univ : Finset V).card := (Finset.card_univ).symm
    _ = (P.exc ∪ (Finset.univ : Finset (Fin L)).biUnion P.cl).card := by rw [hunion]
    _ = P.exc.card + ((Finset.univ : Finset (Fin L)).biUnion P.cl).card :=
          Finset.card_union_of_disjoint hdisj_exc
    _ = P.exc.card + ∑ i : Fin L, (P.cl i).card := by
          rw [Finset.card_biUnion hdisj_cl]
    _ = P.exc.card + L * m := by
          simp [EqualPartition.cl, P.hcard]

/-- `reducedHighGraph` is always loopless. -/
lemma reduced_isLoopless (ε d : ℝ) {L m : ℕ} (P : EqualPartition V L m) (G' : Finset (V × V)) :
    IsLooplessDigraph (reducedHighGraph ε d P G') := by
  intro a ha
  simp only [reducedHighGraph, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  exact ha.1

/-- Minimum semidegree `(α/2) L` for the reduced digraph `R = reducedHighGraph ε d P G'`. -/
lemma reduced_min_semidegree {α d ε : ℝ}
    (_hα0 : 0 < α) (_hd0 : 0 < d) (hdα : d ≤ α / 100) (hε0 : 0 < ε) (h100ε : 100 * ε ≤ d)
    {n L m : ℕ} (hn : Fintype.card V = n) (hm : 0 < m)
    (G G' : Finset (V × V)) (P : EqualPartition V L m)
    (hdegG : ∀ v : V, α * (n : ℝ) ≤ (dOut G v : ℝ) ∧ α * (n : ℝ) ≤ (dIn G v : ℝ))
    (hexc : (P.exc.card : ℝ) ≤ ε * (n : ℝ))
    (hdegG' : ∀ v : V,
      (dOut G v : ℝ) - (d + ε) * (n : ℝ) < (dOut G' v : ℝ) ∧
      (dIn G v : ℝ) - (d + ε) * (n : ℝ) < (dIn G' v : ℝ))
    (hnoIntra : ∀ i : Fin L, ∀ a ∈ G', a.1 ∈ P.cl i → a.2 ∈ P.cl i → False)
    (hreg : ∀ i j : Fin L, i ≠ j →
      IsEpsRegular ε G' (P.cl i) (P.cl j) ∧
      (pairDensity G' (P.cl i) (P.cl j) = 0 ∨ d ≤ pairDensity G' (P.cl i) (P.cl j))) :
    let R := reducedHighGraph ε d P G'
    ∀ i : Fin L, (α / 2) * (L : ℝ) ≤ (dOut R i : ℝ) ∧ (α / 2) * (L : ℝ) ≤ (dIn R i : ℝ) := by
  intro R i
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcl_card : ∀ j : Fin L, (P.cl j).card = m := fun j => P.hcard j
  have hLm_le_n : (L : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have hpart := partition_card_eq P
    rw [hn] at hpart
    have : L * m ≤ n := by omega
    exact_mod_cast this
  -- Out-degree bound
  have hout : (α / 2) * (L : ℝ) ≤ (dOut R i : ℝ) := by
    -- Lower bound ∑_{v ∈ P.cl i} dOut G' v
    have hsum_lb : (m : ℝ) * ((α - d - ε) * (n : ℝ)) ≤ ∑ v ∈ P.cl i, (dOut G' v : ℝ) := by
      have hterm : ∀ v ∈ P.cl i, (α - d - ε) * (n : ℝ) ≤ (dOut G' v : ℝ) := by
        intro v _
        have h1 := (hdegG v).1
        have h2 := (hdegG' v).1
        linarith
      calc (m : ℝ) * ((α - d - ε) * (n : ℝ))
          = ∑ _v ∈ P.cl i, ((α - d - ε) * (n : ℝ)) := by simp [hcl_card i]
        _ ≤ ∑ v ∈ P.cl i, (dOut G' v : ℝ) := Finset.sum_le_sum hterm
    -- Identify ∑_{v ∈ P.cl i} dOut G' v = (G'.filter (fun a => a.1 ∈ P.cl i)).card
    have hsum_eq : ∑ v ∈ P.cl i, dOut G' v = (G'.filter (fun a => a.1 ∈ P.cl i)).card := by
      have hbi : (G'.filter (fun a => a.1 ∈ P.cl i)) =
          (P.cl i).biUnion (fun v => G'.filter (fun a => a.1 = v)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · intro ⟨ha, h1⟩; exact ⟨a.1, h1, ha, rfl⟩
        · rintro ⟨v, hv, ha, rfl⟩; exact ⟨ha, hv⟩
      rw [hbi, Finset.card_biUnion]
      · rfl
      · intro v₁ _ v₂ _ hne
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [Finset.mem_filter] at ha1 ha2
        exact hne (ha1.2.symm.trans ha2.2)
    -- Upper bound (G'.filter (fun a => a.1 ∈ P.cl i)).card ≤ m * |P.exc| + dOut R i * m^2
    have hsub_arcs : G'.filter (fun a => a.1 ∈ P.cl i) ⊆
        (P.cl i ×ˢ P.exc) ∪ (outNbrs R i).biUnion (fun j => P.cl i ×ˢ P.cl j) := by
      intro a ha
      simp only [Finset.mem_filter] at ha
      rcases ha with ⟨haG', ha1⟩
      cases hc : P.color a.2 with
      | none =>
        apply Finset.mem_union_left
        exact Finset.mem_product.mpr ⟨ha1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
      | some j =>
        have ha2 : a.2 ∈ P.cl j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
        have hij : i ≠ j := by
          intro heq
          subst heq
          exact hnoIntra i a haG' ha1 ha2
        have hmemR : (i, j) ∈ R := by
          simp only [R, reducedHighGraph, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hij, (hreg i j hij).1, ?_⟩
          rcases (hreg i j hij).2 with hzero | hge
          · exfalso
            unfold pairDensity at hzero
            rw [hcl_card i, hcl_card j] at hzero
            have hpos_den : (0 : ℝ) < (m : ℝ) * (m : ℝ) := mul_pos hmR hmR
            have hcard0 : (pairArcCard G' (P.cl i) (P.cl j) : ℝ) = 0 :=
              (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hpos_den)
            have hcard_pos : 0 < pairArcCard G' (P.cl i) (P.cl j) :=
              Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haG', ha1, ha2⟩⟩
            have : (0 : ℝ) < (pairArcCard G' (P.cl i) (P.cl j) : ℝ) := Nat.cast_pos.mpr hcard_pos
            linarith
          · exact hge
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨j, (mem_outNbrs).mpr hmemR, Finset.mem_product.mpr ⟨ha1, ha2⟩⟩
    have hcard_ub : (G'.filter (fun a => a.1 ∈ P.cl i)).card ≤
        m * P.exc.card + dOut R i * (m * m) := by
      calc (G'.filter (fun a => a.1 ∈ P.cl i)).card
          ≤ ((P.cl i ×ˢ P.exc) ∪ (outNbrs R i).biUnion (fun j => P.cl i ×ˢ P.cl j)).card :=
            Finset.card_le_card hsub_arcs
        _ ≤ (P.cl i ×ˢ P.exc).card + ((outNbrs R i).biUnion (fun j => P.cl i ×ˢ P.cl j)).card :=
            Finset.card_union_le _ _
        _ ≤ (P.cl i ×ˢ P.exc).card + ∑ j ∈ outNbrs R i, (P.cl i ×ˢ P.cl j).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ = m * P.exc.card + dOut R i * (m * m) := by
            simp [Finset.card_product, hcl_card, card_outNbrs]
    have hsum_ub : (∑ v ∈ P.cl i, (dOut G' v : ℝ)) ≤
        (m : ℝ) * (P.exc.card : ℝ) + (dOut R i : ℝ) * ((m : ℝ) * (m : ℝ)) := by
      have h1 : (∑ v ∈ P.cl i, (dOut G' v : ℝ)) = ((∑ v ∈ P.cl i, dOut G' v : ℕ) : ℝ) := by
        push_cast; rfl
      rw [h1, hsum_eq]
      exact_mod_cast hcard_ub
    have hcomb : (m : ℝ) * ((α - d - 2 * ε) * (n : ℝ)) ≤ (dOut R i : ℝ) * ((m : ℝ) * (m : ℝ)) := by
      have h3 : (m : ℝ) * (P.exc.card : ℝ) ≤ (m : ℝ) * (ε * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hexc (le_of_lt hmR)
      linarith
    have hcoeff : α / 2 ≤ α - d - 2 * ε := by linarith
    have hstep1 : (m : ℝ) * ((α / 2) * ((L : ℝ) * (m : ℝ))) ≤ (dOut R i : ℝ) * ((m : ℝ) * (m : ℝ)) := by
      have h4 : (α / 2) * ((L : ℝ) * (m : ℝ)) ≤ (α - d - 2 * ε) * (n : ℝ) := by
        calc (α / 2) * ((L : ℝ) * (m : ℝ))
            ≤ (α / 2) * (n : ℝ) := mul_le_mul_of_nonneg_left hLm_le_n (by linarith)
          _ ≤ (α - d - 2 * ε) * (n : ℝ) := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n)
      exact le_trans (mul_le_mul_of_nonneg_left h4 (le_of_lt hmR)) hcomb
    have hm2 : (0 : ℝ) < (m : ℝ) * (m : ℝ) := mul_pos hmR hmR
    nlinarith
  -- In-degree bound (symmetric)
  have hin : (α / 2) * (L : ℝ) ≤ (dIn R i : ℝ) := by
    have hsum_lb : (m : ℝ) * ((α - d - ε) * (n : ℝ)) ≤ ∑ v ∈ P.cl i, (dIn G' v : ℝ) := by
      have hterm : ∀ v ∈ P.cl i, (α - d - ε) * (n : ℝ) ≤ (dIn G' v : ℝ) := by
        intro v _
        have h1 := (hdegG v).2
        have h2 := (hdegG' v).2
        linarith
      calc (m : ℝ) * ((α - d - ε) * (n : ℝ))
          = ∑ _v ∈ P.cl i, ((α - d - ε) * (n : ℝ)) := by simp [hcl_card i]
        _ ≤ ∑ v ∈ P.cl i, (dIn G' v : ℝ) := Finset.sum_le_sum hterm
    have hsum_eq : ∑ v ∈ P.cl i, dIn G' v = (G'.filter (fun a => a.2 ∈ P.cl i)).card := by
      have hbi : (G'.filter (fun a => a.2 ∈ P.cl i)) =
          (P.cl i).biUnion (fun v => G'.filter (fun a => a.2 = v)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · intro ⟨ha, h2⟩; exact ⟨a.2, h2, ha, rfl⟩
        · rintro ⟨v, hv, ha, rfl⟩; exact ⟨ha, hv⟩
      rw [hbi, Finset.card_biUnion]
      · rfl
      · intro v₁ _ v₂ _ hne
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [Finset.mem_filter] at ha1 ha2
        exact hne (ha1.2.symm.trans ha2.2)
    have hsub_arcs : G'.filter (fun a => a.2 ∈ P.cl i) ⊆
        (P.exc ×ˢ P.cl i) ∪ (inNbrs R i).biUnion (fun j => P.cl j ×ˢ P.cl i) := by
      intro a ha
      simp only [Finset.mem_filter] at ha
      rcases ha with ⟨haG', ha2⟩
      cases hc : P.color a.1 with
      | none =>
        apply Finset.mem_union_left
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, ha2⟩
      | some j =>
        have ha1 : a.1 ∈ P.cl j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
        have hji : j ≠ i := by
          intro heq
          subst heq
          exact hnoIntra j a haG' ha1 ha2
        have hmemR : (j, i) ∈ R := by
          simp only [R, reducedHighGraph, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hji, (hreg j i hji).1, ?_⟩
          rcases (hreg j i hji).2 with hzero | hge
          · exfalso
            unfold pairDensity at hzero
            rw [hcl_card j, hcl_card i] at hzero
            have hpos_den : (0 : ℝ) < (m : ℝ) * (m : ℝ) := mul_pos hmR hmR
            have hcard0 : (pairArcCard G' (P.cl j) (P.cl i) : ℝ) = 0 :=
              (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hpos_den)
            have hcard_pos : 0 < pairArcCard G' (P.cl j) (P.cl i) :=
              Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haG', ha1, ha2⟩⟩
            have : (0 : ℝ) < (pairArcCard G' (P.cl j) (P.cl i) : ℝ) := Nat.cast_pos.mpr hcard_pos
            linarith
          · exact hge
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨j, by simpa [inNbrs] using hmemR,
          Finset.mem_product.mpr ⟨ha1, ha2⟩⟩
    have hcard_ub : (G'.filter (fun a => a.2 ∈ P.cl i)).card ≤
        P.exc.card * m + dIn R i * (m * m) := by
      calc (G'.filter (fun a => a.2 ∈ P.cl i)).card
          ≤ ((P.exc ×ˢ P.cl i) ∪ (inNbrs R i).biUnion (fun j => P.cl j ×ˢ P.cl i)).card :=
            Finset.card_le_card hsub_arcs
        _ ≤ (P.exc ×ˢ P.cl i).card + ((inNbrs R i).biUnion (fun j => P.cl j ×ˢ P.cl i)).card :=
            Finset.card_union_le _ _
        _ ≤ (P.exc ×ˢ P.cl i).card + ∑ j ∈ inNbrs R i, (P.cl j ×ˢ P.cl i).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ = P.exc.card * m + dIn R i * (m * m) := by
            simp [Finset.card_product, hcl_card, card_inNbrs]
    have hsum_ub : (∑ v ∈ P.cl i, (dIn G' v : ℝ)) ≤
        (P.exc.card : ℝ) * (m : ℝ) + (dIn R i : ℝ) * ((m : ℝ) * (m : ℝ)) := by
      have h1 : (∑ v ∈ P.cl i, (dIn G' v : ℝ)) = ((∑ v ∈ P.cl i, dIn G' v : ℕ) : ℝ) := by
        push_cast; rfl
      rw [h1, hsum_eq]
      exact_mod_cast hcard_ub
    have hcomb : (m : ℝ) * ((α - d - 2 * ε) * (n : ℝ)) ≤ (dIn R i : ℝ) * ((m : ℝ) * (m : ℝ)) := by
      have h3 : (P.exc.card : ℝ) * (m : ℝ) ≤ (ε * (n : ℝ)) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hexc (le_of_lt hmR)
      linarith
    have hcoeff : α / 2 ≤ α - d - 2 * ε := by linarith
    have hstep1 : (m : ℝ) * ((α / 2) * ((L : ℝ) * (m : ℝ))) ≤ (dIn R i : ℝ) * ((m : ℝ) * (m : ℝ)) := by
      have h4 : (α / 2) * ((L : ℝ) * (m : ℝ)) ≤ (α - d - 2 * ε) * (n : ℝ) := by
        calc (α / 2) * ((L : ℝ) * (m : ℝ))
            ≤ (α / 2) * (n : ℝ) := mul_le_mul_of_nonneg_left hLm_le_n (by linarith)
          _ ≤ (α - d - 2 * ε) * (n : ℝ) := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n)
      exact le_trans (mul_le_mul_of_nonneg_left h4 (le_of_lt hmR)) hcomb
    have hm2 : (0 : ℝ) < (m : ℝ) * (m : ℝ) := mul_pos hmR hmR
    nlinarith
  exact ⟨hout, hin⟩

/-- A loopless digraph on `Fin L` (`1 ≤ L`) with positive out-degree must have `2 ≤ L`. -/
lemma reduced_card_ge_two {α : ℝ} (hα0 : 0 < α) {L : ℕ} (hL1 : 1 ≤ L)
    (R : Finset (Fin L × Fin L)) (hloop : IsLooplessDigraph R)
    (hdeg : ∀ i : Fin L, (α / 2) * (L : ℝ) ≤ (dOut R i : ℝ)) :
    2 ≤ L := by
  by_contra hlt
  have hL_eq : L = 1 := by omega
  subst hL_eq
  let i0 : Fin 1 := ⟨0, by omega⟩
  have hpos : (0 : ℝ) < (dOut R i0 : ℝ) :=
    lt_of_lt_of_le (by positivity) (hdeg i0)
  have hcard_pos : 0 < (outNbrs R i0).card := by
    rw [card_outNbrs]; exact_mod_cast hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard_pos
  rw [mem_outNbrs] at hj
  have : j = i0 := Subsingleton.elim j i0
  subst this
  exact hloop (i0, i0) hj rfl

end PartitionAndReduced

end ErdosFaberLovasz.Impl.Thm39MergeT46.Fac.RightShift
