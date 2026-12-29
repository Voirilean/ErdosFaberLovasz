import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirApproxAux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Merge

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

section RightShiftWalks

private def outNbrsL {L : ℕ} (R : Finset (Fin L × Fin L)) (u : Fin L) : Finset (Fin L) :=
  Finset.univ.filter (fun v => (u, v) ∈ R)

private lemma mem_outNbrsL {L : ℕ} {R : Finset (Fin L × Fin L)} {u v : Fin L} :
    v ∈ outNbrsL R u ↔ (u, v) ∈ R := by
  simp [outNbrsL]

private lemma card_outNbrsL {L : ℕ} (R : Finset (Fin L × Fin L)) (u : Fin L) :
    (outNbrsL R u).card = dOut R u := by
  unfold outNbrsL dOut
  refine Finset.card_bij (fun v _ => (u, v)) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨hv, trivial⟩
  · intro v₁ _ v₂ _ h
    exact congrArg Prod.snd h
  · intro p hp
    simp only [Finset.mem_filter] at hp
    refine ⟨p.2, ?_, Prod.ext hp.2.symm rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hp.2]
    exact hp.1

private lemma card_inNbrsL {L : ℕ} (R : Finset (Fin L × Fin L)) (v : Fin L) :
    (inNbrs R v).card = dIn R v := by
  unfold inNbrs dIn
  refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu, trivial⟩
  · intro u₁ _ u₂ _ h
    exact congrArg Prod.fst h
  · intro p hp
    simp only [Finset.mem_filter] at hp
    refine ⟨p.1, ?_, Prod.ext rfl hp.2.symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hp.2]
    exact hp.1

private lemma robustOutNbrs_subset_biUnionL {L : ℕ} {ν : ℝ} (hν : 0 < ν) (hL : 0 < L)
    (R : Finset (Fin L × Fin L)) (S : Finset (Fin L)) :
    robustOutNbrs ν R S ⊆ S.biUnion (outNbrsL R) := by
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
  rw [mem_outNbrsL]
  simpa [inNbrs] using hx.1

private lemma exists_inNbr_of_largeL {L : ℕ} {α τ : ℝ} (hα : 0 < α) (hτ : 100 * τ ≤ α)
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
  rw [card_inNbrsL, hcompl] at hle
  have hS_le : S.card ≤ L := by
    simpa using Finset.card_le_univ S
  have hleR : (dIn R y : ℝ) ≤ (L : ℝ) - (S.card : ℝ) := by
    have h1 : (dIn R y : ℝ) ≤ ((L - S.card : ℕ) : ℝ) := by exact_mod_cast hle
    rwa [Nat.cast_sub hS_le] at h1
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have h1 : (α / 2) * (L : ℝ) ≤ (dIn R y : ℝ) := hdeg y
  have h2 : (L : ℝ) - (S.card : ℝ) < 3 * τ * (L : ℝ) := by linarith
  have h3 : (α / 2) * (L : ℝ) < 3 * τ * (L : ℝ) := lt_of_le_of_lt (le_trans h1 hleR) h2
  have h4 : α / 2 < 3 * τ := by nlinarith
  linarith

private lemma chain'_append_singletonL {α : Type*} {r : α → α → Prop} {w : List α} {u x : α}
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

private lemma chain'_suffixL {α : Type*} {r : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).Chain' r) : l₂.Chain' r := by
  induction l₁ with
  | nil => simpa using h
  | cons a t ih =>
    simp only [List.cons_append] at h
    exact ih (List.Chain'.tail h)

private lemma dedup_walkL {α : Type*} [DecidableEq α] {r : α → α → Prop} :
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
    intro w a b hlen hhead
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
          exact chain'_suffixL h1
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
        have hlast' : (y :: t).getLast? = some b := by
          simpa using hlast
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

private def reachR {L : ℕ} (R : Finset (Fin L × Fin L)) (σ : Equiv.Perm (Fin L))
    (Bad : Finset (Fin L)) (a : Fin L) : ℕ → Finset (Fin L)
  | 0 => {a}
  | t + 1 =>
    reachR R σ Bad a t ∪
      Finset.univ.filter (fun v => v ∉ Bad ∧ ∃ u ∈ reachR R σ Bad a t, (u, σ v) ∈ R)

private lemma reachR_mono {L : ℕ} (R : Finset (Fin L × Fin L)) (σ : Equiv.Perm (Fin L))
    (Bad : Finset (Fin L)) (a : Fin L) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    reachR R σ Bad a t₁ ⊆ reachR R σ Bad a t₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih =>
    intro x hx
    exact Finset.mem_union_left _ (ih hx)

private lemma reachR_walk {L : ℕ} (R : Finset (Fin L × Fin L)) (σ : Equiv.Perm (Fin L))
    (Bad : Finset (Fin L)) (a : Fin L) (ha : a ∉ Bad) :
    ∀ t : ℕ, ∀ x ∈ reachR R σ Bad a t,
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
    simp only [reachR, Finset.mem_singleton] at hx
    rcases hx with rfl
    exact ⟨[x], rfl, rfl, le_rfl, fun z hz => by rw [List.mem_singleton.mp hz]; exact ha, List.chain'_singleton x⟩
  | succ t ih =>
    intro x hx
    simp only [reachR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with hprev | ⟨hxBad, u, hu, hux⟩
    · obtain ⟨w, hh, hl, hlen, hgood, hch⟩ := ih x hprev
      exact ⟨w, hh, hl, Nat.le_succ_of_le hlen, hgood, hch⟩
    · obtain ⟨w, hh, hl, hlen, hgood, hch⟩ := ih u hu
      refine ⟨w ++ [x], ?_, ?_, ?_, ?_, chain'_append_singletonL hch hl hux⟩
      · cases w with
        | nil => simp at hh
        | cons c cs => simpa using hh
      · simp
      · simp only [List.length_append, List.length_singleton]
        omega
      · intro z hz
        simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with hzw | rfl
        · exact hgood z hzw
        · exact hxBad

/-- Short `Nodup` right-shifted walks `(u, σ v) ∈ R` avoiding any forbidden set `Bad`
of size `≤ (ν / 8) * L`. Used for balancing cluster sizes in `F_path`. -/
theorem right_shift_walk {L : ℕ} {α ν τ : ℝ}
    (hα0 : 0 < α) (hν0 : 0 < ν) (hντ : ν ≤ τ) (h100τ : 100 * τ ≤ α) (hL : 2 ≤ L)
    (R : Finset (Fin L × Fin L)) (σ : Equiv.Perm (Fin L))
    (hexp : IsRobustOutExpander (ν / 4) (3 * τ) R)
    (hdeg : ∀ i : Fin L, (α / 2) * (L : ℝ) ≤ (dOut R i : ℝ) ∧
                          (α / 2) * (L : ℝ) ≤ (dIn R i : ℝ))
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
  -- Step 1: lower bound on `reachR R σ Bad a 1`
  have hreach1_sub : (outNbrsL R a).image σ.symm \ Bad ⊆ reachR R σ Bad a 1 := by
    intro v hv
    rw [Finset.mem_sdiff, Finset.mem_image] at hv
    obtain ⟨⟨y, hy, rfl⟩, hvBad⟩ := hv
    simp only [reachR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine Or.inr ⟨hvBad, a, Finset.mem_singleton_self a, ?_⟩
    simpa [mem_outNbrsL] using hy
  have hreach1_card : 3 * τ * (L : ℝ) ≤ ((reachR R σ Bad a 1).card : ℝ) := by
    have h1 : (((outNbrsL R a).image σ.symm \ Bad).card : ℝ) ≤ ((reachR R σ Bad a 1).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hreach1_sub
    have h2 : (((outNbrsL R a).image σ.symm).card : ℝ) - (Bad.card : ℝ) ≤
        (((outNbrsL R a).image σ.symm \ Bad).card : ℝ) := by
      have hcard_le : ((outNbrsL R a).image σ.symm).card ≤
          ((outNbrsL R a).image σ.symm \ Bad).card + Bad.card := by
        have hsub : (outNbrsL R a).image σ.symm ⊆ ((outNbrsL R a).image σ.symm \ Bad) ∪ Bad := by
          intro x hx
          by_cases hxb : x ∈ Bad
          · exact Finset.mem_union_right _ hxb
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxb⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hcard_leR : (((outNbrsL R a).image σ.symm).card : ℝ) ≤
          (((outNbrsL R a).image σ.symm \ Bad).card : ℝ) + (Bad.card : ℝ) := by
        exact_mod_cast hcard_le
      linarith
    rw [Finset.card_image_of_injective _ σ.symm.injective, card_outNbrsL] at h2
    have hda : (α / 2) * (L : ℝ) ≤ (dOut R a : ℝ) := (hdeg a).1
    nlinarith
  -- Step 2: expansion step for `reachR R σ Bad a t`
  have hexp_step : ∀ t : ℕ, 1 ≤ t →
      ((reachR R σ Bad a t).card : ℝ) ≤ (1 - 3 * τ) * (L : ℝ) →
      ((reachR R σ Bad a t).card : ℝ) + (ν / 8) * (L : ℝ) ≤
        ((reachR R σ Bad a (t + 1)).card : ℝ) := by
    intro t ht hupper
    let T := reachR R σ Bad a t
    have hT_lo : 3 * τ * (Fintype.card (Fin L) : ℝ) ≤ (T.card : ℝ) := by
      rw [Fintype.card_fin]
      have hmono : ((reachR R σ Bad a 1).card : ℝ) ≤ (T.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (reachR_mono R σ Bad a ht)
      exact le_trans hreach1_card hmono
    have hT_hi : (T.card : ℝ) ≤ (1 - 3 * τ) * (Fintype.card (Fin L) : ℝ) := by
      rw [Fintype.card_fin]
      exact hupper
    have hexpT := hexp.2.2 T hT_lo hT_hi
    rw [Fintype.card_fin] at hexpT
    have hsub : (robustOutNbrs (ν / 4) R T).image σ.symm \ Bad ⊆ reachR R σ Bad a (t + 1) := by
      intro v hv
      rw [Finset.mem_sdiff, Finset.mem_image] at hv
      obtain ⟨⟨y, hy, rfl⟩, hvBad⟩ := hv
      have hy_bi : y ∈ T.biUnion (outNbrsL R) :=
        robustOutNbrs_subset_biUnionL (by linarith) hLpos R T hy
      rw [Finset.mem_biUnion] at hy_bi
      obtain ⟨u, huT, huy⟩ := hy_bi
      simp only [reachR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨hvBad, u, huT, by simpa [mem_outNbrsL] using huy⟩
    have h1 : (((robustOutNbrs (ν / 4) R T).image σ.symm \ Bad).card : ℝ) ≤
        ((reachR R σ Bad a (t + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 : (((robustOutNbrs (ν / 4) R T).image σ.symm).card : ℝ) - (Bad.card : ℝ) ≤
        (((robustOutNbrs (ν / 4) R T).image σ.symm \ Bad).card : ℝ) := by
      have hcard_le : ((robustOutNbrs (ν / 4) R T).image σ.symm).card ≤
          ((robustOutNbrs (ν / 4) R T).image σ.symm \ Bad).card + Bad.card := by
        have hsub' : (robustOutNbrs (ν / 4) R T).image σ.symm ⊆
            ((robustOutNbrs (ν / 4) R T).image σ.symm \ Bad) ∪ Bad := by
          intro x hx
          by_cases hxb : x ∈ Bad
          · exact Finset.mem_union_right _ hxb
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxb⟩)
        exact le_trans (Finset.card_le_card hsub') (Finset.card_union_le _ _)
      have hcard_leR : (((robustOutNbrs (ν / 4) R T).image σ.symm).card : ℝ) ≤
          (((robustOutNbrs (ν / 4) R T).image σ.symm \ Bad).card : ℝ) + (Bad.card : ℝ) := by
        exact_mod_cast hcard_le
      linarith
    rw [Finset.card_image_of_injective _ σ.symm.injective] at h2
    linarith
  -- Step 3: at `K = Nat.ceil (8 / ν)`, `reachR R σ Bad a (K + 1)` exceeds `(1 - 3τ) L`
  let K : ℕ := Nat.ceil (8 / ν)
  have hlarge : (1 - 3 * τ) * (L : ℝ) < ((reachR R σ Bad a (K + 1)).card : ℝ) := by
    by_contra hnot
    push_neg at hnot
    have hgrowth : ∀ k : ℕ, k ≤ K →
        ((reachR R σ Bad a 1).card : ℝ) + (k : ℝ) * ((ν / 8) * (L : ℝ)) ≤
          ((reachR R σ Bad a (k + 1)).card : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp
      | succ k ih =>
        intro hk
        have hkle : k ≤ K := Nat.le_of_succ_le hk
        have hprev := ih hkle
        have hupper : ((reachR R σ Bad a (k + 1)).card : ℝ) ≤ (1 - 3 * τ) * (L : ℝ) := by
          have hmono : ((reachR R σ Bad a (k + 1)).card : ℝ) ≤
              ((reachR R σ Bad a (K + 1)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (reachR_mono R σ Bad a (by omega))
          exact le_trans hmono hnot
        have hstep := hexp_step (k + 1) (by omega) hupper
        push_cast
        linarith
    have hK_bound := hgrowth K le_rfl
    have hK_ge : 8 / ν ≤ (K : ℝ) := Nat.le_ceil (8 / ν)
    have hKL : (L : ℝ) ≤ (K : ℝ) * ((ν / 8) * (L : ℝ)) := by
      have h1 : (8 / ν) * ((ν / 8) * (L : ℝ)) = (L : ℝ) := by
        field_simp
        ring
      have h2 : (8 / ν) * ((ν / 8) * (L : ℝ)) ≤ (K : ℝ) * ((ν / 8) * (L : ℝ)) :=
        mul_le_mul_of_nonneg_right hK_ge (by positivity)
      linarith
    have hcard_le_L : ((reachR R σ Bad a (K + 1)).card : ℝ) ≤ (L : ℝ) := by
      have hle : (reachR R σ Bad a (K + 1)).card ≤ L := by
        simpa using Finset.card_le_univ (reachR R σ Bad a (K + 1))
      exact_mod_cast hle
    have hτpos : 0 < τ := lt_of_lt_of_le hν0 hντ
    nlinarith
  -- Step 4: reach `b` in one more step (`K + 2`)
  have hb_reach : b ∈ reachR R σ Bad a (K + 2) := by
    let T := reachR R σ Bad a (K + 1)
    obtain ⟨u, huT, huσb⟩ :=
      exists_inNbr_of_largeL hα0 h100τ hLpos R (fun i => (hdeg i).2) T hlarge (σ b)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb, u, huT, huσb⟩)
  -- Step 5: extract walk and erase loops for `Nodup`
  obtain ⟨w0, hh0, hl0, hlen0, hgood0, hch0⟩ := reachR_walk R σ Bad a ha (K + 2) b hb_reach
  obtain ⟨w, hnodup, hh, hl, hwl, hsub, hch⟩ := dedup_walkL w0.length w0 a b le_rfl hh0 hl0 hch0
  refine ⟨w, hnodup, hh, hl, ?_, fun z hz => hgood0 z (hsub z hz), hch⟩
  have : K + 2 + 1 = Nat.ceil (8 / ν) + 3 := rfl
  omega

end RightShiftWalks

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Merge
