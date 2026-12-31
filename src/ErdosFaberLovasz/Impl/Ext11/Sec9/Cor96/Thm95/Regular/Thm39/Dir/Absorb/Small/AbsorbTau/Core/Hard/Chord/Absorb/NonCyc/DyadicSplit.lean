import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc.EulerSplit

/-!
# Hierarchical pairing for 2-splitting (`EFL_HC_S9_ABSORB_NONCYC`)

Proves `exists_hierarchical_pairing`: any even-cardinality Finset `H` can be partitioned
into pairs `P` respecting a two-level hierarchy (`key1` refined by `key2`) so that at most
one pair crosses any `key1`-fiber and at most one pair crosses any `key2`-fiber.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc

open scoped BigOperators

section Pairing

variable {α : Type*} [DecidableEq α]

private lemma flatMap_flatMap_aux {X Y Z : Type*} (l : List X) (f : X → List Y) (g : Y → List Z) :
    (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g) := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private lemma sublist_flatMap_aux {X Y : Type*} {l1 l2 : List X} (h : l1.Sublist l2)
    (f : X → List Y) : (l1.flatMap f).Sublist (l2.flatMap f) := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons a _ ih =>
    simp only [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | cons₂ a _ ih =>
    simp only [List.flatMap_cons]
    exact List.Sublist.append (List.Sublist.refl _) ih

/-- Partition any Finset `S` into a list of disjoint pairs inside `S` plus at most one
leftover element. -/
private lemma exists_pairing (S : Finset α) :
    ∃ (P : List (α × α)) (rem : Finset α),
      rem.card ≤ 1 ∧ rem ⊆ S ∧
      (∀ p ∈ P, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2) ∧
      (P.flatMap (fun p => [p.1, p.2])).Nodup ∧
      (∀ x : α, x ∈ S ↔ x ∈ P.flatMap (fun p => [p.1, p.2]) ∨ x ∈ rem) ∧
      (∀ x ∈ rem, x ∉ P.flatMap (fun p => [p.1, p.2])) := by
  classical
  generalize hn : S.card = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hle : S.card ≤ 1
    · exact ⟨[], S, hle, Finset.Subset.refl _, by simp, by simp, by simp, by simp⟩
    · have hge2 : 2 ≤ S.card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
      obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (S.erase x).card by
        rw [Finset.card_erase_of_mem hx]; omega)
      have hxy : x ≠ y := (Finset.mem_erase.1 hy).1.symm
      have hyS : y ∈ S := (Finset.mem_erase.1 hy).2
      let S' := (S.erase x).erase y
      have hS'card : S'.card < n := by
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega
      obtain ⟨P', rem, hrem_card, hrem_sub, hP'_mem, hP'_nodup, hP'_cov, hrem_disj⟩ :=
        ih S'.card hS'card S' rfl
      have hx_not_S' : x ∉ S' := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).1 rfl
      have hy_not_S' : y ∉ S' := fun h => (Finset.mem_erase.1 h).1 rfl
      have hS'_sub : S' ⊆ S := (Finset.erase_subset y _).trans (Finset.erase_subset x _)
      refine ⟨(x, y) :: P', rem, hrem_card, hrem_sub.trans hS'_sub, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp'
        · exact ⟨hx, hyS, hxy⟩
        · have h := hP'_mem p hp'; exact ⟨hS'_sub h.1, hS'_sub h.2.1, h.2.2⟩
      · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
        refine ⟨?_, ?_, hP'_nodup⟩
        · intro hmem
          rcases List.mem_cons.1 hmem with rfl | hmem'
          · exact hxy rfl
          · exact hx_not_S' ((hP'_cov x).2 (Or.inl hmem'))
        · intro hmem'
          exact hy_not_S' ((hP'_cov y).2 (Or.inl hmem'))
      · intro z
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons]
        constructor
        · intro hz
          by_cases hzx : z = x
          · exact Or.inl (Or.inl hzx)
          · by_cases hzy : z = y
            · exact Or.inl (Or.inr (Or.inl hzy))
            · have hzS' : z ∈ S' := Finset.mem_erase.2 ⟨hzy, Finset.mem_erase.2 ⟨hzx, hz⟩⟩
              rcases (hP'_cov z).1 hzS' with h1 | h2
              · exact Or.inl (Or.inr (Or.inr h1))
              · exact Or.inr h2
        · rintro ((rfl | rfl | h1) | h2)
          · exact hx
          · exact hyS
          · exact hS'_sub ((hP'_cov z).2 (Or.inl h1))
          · exact hS'_sub (hrem_sub h2)
      · intro z hz
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, not_or]
        refine ⟨?_, ?_, hrem_disj z hz⟩
        · rintro rfl; exact hx_not_S' (hrem_sub hz)
        · rintro rfl; exact hy_not_S' (hrem_sub hz)

/-- If every pair in a filtered sublist `Q` of a nodup pair list `P` touches a set `rem`
of cardinality `≤ 1`, then `Q.length ≤ 1`. -/
private lemma filter_pairs_length_le_one (P : List (α × α)) (pred : α × α → Bool)
    (rem : Finset α) (hP_nodup : (P.flatMap (fun p => [p.1, p.2])).Nodup)
    (hrem_card : rem.card ≤ 1)
    (htouch : ∀ p ∈ P, pred p = true → p.1 ∈ rem ∨ p.2 ∈ rem) :
    (P.filter pred).length ≤ 1 := by
  by_contra hgt
  push_neg at hgt
  have hQnodup : ((P.filter pred).flatMap (fun p => [p.1, p.2])).Nodup :=
    hP_nodup.sublist (sublist_flatMap_aux (List.filter_sublist P) _)
  cases hQ : P.filter pred with
  | nil => rw [hQ] at hgt; simp at hgt
  | cons p0 rest =>
    cases rest with
    | nil => rw [hQ] at hgt; simp at hgt
    | cons p1 tail =>
      rw [hQ] at hQnodup
      have h4 : ([p0.1, p0.2, p1.1, p1.2]).Nodup := by
        have hsub : [p0, p1].Sublist (p0 :: p1 :: tail) :=
          List.Sublist.cons₂ p0 (List.Sublist.cons₂ p1 (List.nil_sublist tail))
        simpa [List.flatMap_cons, List.flatMap_nil] using
          hQnodup.sublist (sublist_flatMap_aux hsub (fun p => [p.1, p.2]))
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4
      have hp0_mem : p0 ∈ P.filter pred := by rw [hQ]; simp
      have hp1_mem : p1 ∈ P.filter pred := by rw [hQ]; simp
      have h0 := htouch p0 (List.mem_filter.1 hp0_mem).1 (List.mem_filter.1 hp0_mem).2
      have h1 := htouch p1 (List.mem_filter.1 hp1_mem).1 (List.mem_filter.1 hp1_mem).2
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · have := Finset.one_lt_card.2 ⟨p0.1, h0, p1.1, h1, h4.1.2.1⟩; omega
      · have := Finset.one_lt_card.2 ⟨p0.1, h0, p1.2, h1, h4.1.2.2⟩; omega
      · have := Finset.one_lt_card.2 ⟨p0.2, h0, p1.1, h1, h4.2.1.1⟩; omega
      · have := Finset.one_lt_card.2 ⟨p0.2, h0, p1.2, h1, h4.2.1.2⟩; omega

/-- Partition an even-cardinality Finset `H` into pairs `P` respecting a two-level
hierarchy: first pairing within fibers of `key1`, then within fibers of `key2` (which
coarsens `key1`), then pairing the remaining leftovers. -/
theorem exists_hierarchical_pairing {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (H : Finset α) (heven : Even H.card) (key1 : α → β) (key2 : α → γ)
    (hcoarse : ∀ x y : α, key1 x = key1 y → key2 x = key2 y) :
    ∃ P : List (α × α),
      (P.flatMap (fun p => [p.1, p.2])).Nodup ∧
      (∀ x : α, x ∈ H ↔ x ∈ P.flatMap (fun p => [p.1, p.2])) ∧
      (∀ b : β, (P.filter (fun p => decide ((key1 p.1 = b ∧ key1 p.2 ≠ b) ∨
        (key1 p.1 ≠ b ∧ key1 p.2 = b)))).length ≤ 1) ∧
      (∀ c : γ, (P.filter (fun p => decide ((key2 p.1 = c ∧ key2 p.2 ≠ c) ∨
        (key2 p.1 ≠ c ∧ key2 p.2 = c)))).length ≤ 1) := by
  classical
  have h1 : ∀ b : β, ∃ (Pb : List (α × α)) (rb : Finset α),
      rb.card ≤ 1 ∧ rb ⊆ H.filter (fun x => key1 x = b) ∧
      (∀ p ∈ Pb, p.1 ∈ H.filter (fun x => key1 x = b) ∧
        p.2 ∈ H.filter (fun x => key1 x = b) ∧ p.1 ≠ p.2) ∧
      (Pb.flatMap (fun p => [p.1, p.2])).Nodup ∧
      (∀ x, x ∈ H.filter (fun x => key1 x = b) ↔
        x ∈ Pb.flatMap (fun p => [p.1, p.2]) ∨ x ∈ rb) ∧
      (∀ x ∈ rb, x ∉ Pb.flatMap (fun p => [p.1, p.2])) :=
    fun b => exists_pairing (H.filter (fun x => key1 x = b))
  choose P1 rem1 hrem1_card hrem1_sub hP1_mem hP1_nodup hP1_cov hrem1_disj using h1
  let Blist : List β := (H.image key1).toList
  have hBnodup : Blist.Nodup := Finset.nodup_toList _
  let L1_pairs : List (α × α) := Blist.flatMap P1
  let R1 : Finset α := (H.image key1).biUnion rem1
  have h2 : ∀ c : γ, ∃ (Pc : List (α × α)) (rc : Finset α),
      rc.card ≤ 1 ∧ rc ⊆ R1.filter (fun x => key2 x = c) ∧
      (∀ p ∈ Pc, p.1 ∈ R1.filter (fun x => key2 x = c) ∧
        p.2 ∈ R1.filter (fun x => key2 x = c) ∧ p.1 ≠ p.2) ∧
      (Pc.flatMap (fun p => [p.1, p.2])).Nodup ∧
      (∀ x, x ∈ R1.filter (fun x => key2 x = c) ↔
        x ∈ Pc.flatMap (fun p => [p.1, p.2]) ∨ x ∈ rc) ∧
      (∀ x ∈ rc, x ∉ Pc.flatMap (fun p => [p.1, p.2])) :=
    fun c => exists_pairing (R1.filter (fun x => key2 x = c))
  choose P2 rem2 hrem2_card hrem2_sub hP2_mem hP2_nodup hP2_cov hrem2_disj using h2
  let Clist : List γ := (R1.image key2).toList
  have hCnodup : Clist.Nodup := Finset.nodup_toList _
  let L2_pairs : List (α × α) := Clist.flatMap P2
  let R2 : Finset α := (R1.image key2).biUnion rem2
  obtain ⟨L3_pairs, rem3, hrem3_card, hrem3_sub, hP3_mem, hP3_nodup, hP3_cov, hrem3_disj⟩ :=
    exists_pairing R2
  let P := L1_pairs ++ L2_pairs ++ L3_pairs
  have hL1_flat : ∀ x, x ∈ L1_pairs.flatMap (fun p => [p.1, p.2]) ↔
      ∃ b ∈ H.image key1, x ∈ (P1 b).flatMap (fun p => [p.1, p.2]) := by
    intro x
    rw [show L1_pairs.flatMap (fun p => [p.1, p.2]) =
      Blist.flatMap (fun b => (P1 b).flatMap (fun p => [p.1, p.2])) from
      flatMap_flatMap_aux Blist P1 _]
    simp only [List.mem_flatMap, Blist, Finset.mem_toList]
  have hL2_flat : ∀ x, x ∈ L2_pairs.flatMap (fun p => [p.1, p.2]) ↔
      ∃ c ∈ R1.image key2, x ∈ (P2 c).flatMap (fun p => [p.1, p.2]) := by
    intro x
    rw [show L2_pairs.flatMap (fun p => [p.1, p.2]) =
      Clist.flatMap (fun c => (P2 c).flatMap (fun p => [p.1, p.2])) from
      flatMap_flatMap_aux Clist P2 _]
    simp only [List.mem_flatMap, Clist, Finset.mem_toList]
  have hL1_key1 : ∀ b, ∀ x ∈ (P1 b).flatMap (fun p => [p.1, p.2]), key1 x = b := by
    intro b x hx
    obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
    have hpm := hP1_mem b p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
    rcases hxp with rfl | rfl
    · exact (Finset.mem_filter.1 hpm.1).2
    · exact (Finset.mem_filter.1 hpm.2.1).2
  have hL2_key2 : ∀ c, ∀ x ∈ (P2 c).flatMap (fun p => [p.1, p.2]), key2 x = c := by
    intro c x hx
    obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
    have hpm := hP2_mem c p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
    rcases hxp with rfl | rfl
    · exact (Finset.mem_filter.1 hpm.1).2
    · exact (Finset.mem_filter.1 hpm.2.1).2
  have hR1_sub_H : R1 ⊆ H := fun x hx => by
    obtain ⟨b, _, hxb⟩ := Finset.mem_biUnion.1 hx
    exact (Finset.mem_filter.1 (hrem1_sub b hxb)).1
  have hR2_sub_R1 : R2 ⊆ R1 := fun x hx => by
    obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.1 hx
    exact (Finset.mem_filter.1 (hrem2_sub c hxc)).1
  have hL1_nodup : (L1_pairs.flatMap (fun p => [p.1, p.2])).Nodup := by
    rw [show L1_pairs.flatMap (fun p => [p.1, p.2]) =
      Blist.flatMap (fun b => (P1 b).flatMap (fun p => [p.1, p.2])) from
      flatMap_flatMap_aux Blist P1 _]
    rw [List.nodup_flatMap]
    refine ⟨fun b _ => hP1_nodup b, ?_⟩
    exact hBnodup.imp_of_mem fun {b1 b2} _ _ hne x hx1 hx2 =>
      hne ((hL1_key1 b1 x hx1).symm.trans (hL1_key1 b2 x hx2))
  have hL2_nodup : (L2_pairs.flatMap (fun p => [p.1, p.2])).Nodup := by
    rw [show L2_pairs.flatMap (fun p => [p.1, p.2]) =
      Clist.flatMap (fun c => (P2 c).flatMap (fun p => [p.1, p.2])) from
      flatMap_flatMap_aux Clist P2 _]
    rw [List.nodup_flatMap]
    refine ⟨fun c _ => hP2_nodup c, ?_⟩
    exact hCnodup.imp_of_mem fun {c1 c2} _ _ hne x hx1 hx2 =>
      hne ((hL2_key2 c1 x hx1).symm.trans (hL2_key2 c2 x hx2))
  have hL1_disj_R1 : ∀ x ∈ R1, x ∉ L1_pairs.flatMap (fun p => [p.1, p.2]) := by
    intro x hxR1 hxL1
    obtain ⟨b1, _, hxb1⟩ := Finset.mem_biUnion.1 hxR1
    obtain ⟨b2, _, hxb2⟩ := (hL1_flat x).1 hxL1
    have hb : b1 = b2 :=
      ((Finset.mem_filter.1 (hrem1_sub b1 hxb1)).2).symm.trans (hL1_key1 b2 x hxb2)
    subst hb; exact hrem1_disj b1 x hxb1 hxb2
  have hL2_sub_R1 : ∀ x ∈ L2_pairs.flatMap (fun p => [p.1, p.2]), x ∈ R1 := by
    intro x hx
    obtain ⟨c, _, hxc⟩ := (hL2_flat x).1 hx
    obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hxc
    have hpm := hP2_mem c p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
    rcases hxp with rfl | rfl
    · exact (Finset.mem_filter.1 hpm.1).1
    · exact (Finset.mem_filter.1 hpm.2.1).1
  have hL2_disj_R2 : ∀ x ∈ R2, x ∉ L2_pairs.flatMap (fun p => [p.1, p.2]) := by
    intro x hxR2 hxL2
    obtain ⟨c1, _, hxc1⟩ := Finset.mem_biUnion.1 hxR2
    obtain ⟨c2, _, hxc2⟩ := (hL2_flat x).1 hxL2
    have hc : c1 = c2 :=
      ((Finset.mem_filter.1 (hrem2_sub c1 hxc1)).2).symm.trans (hL2_key2 c2 x hxc2)
    subst hc; exact hrem2_disj c1 x hxc1 hxc2
  have hL3_sub_R2 : ∀ x ∈ L3_pairs.flatMap (fun p => [p.1, p.2]), x ∈ R2 := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
    have hpm := hP3_mem p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
    rcases hxp with rfl | rfl
    · exact hpm.1
    · exact hpm.2.1
  have hP_nodup : (P.flatMap (fun p => [p.1, p.2])).Nodup := by
    simp only [P, List.flatMap_append]
    rw [List.nodup_append]
    refine ⟨?_, hP3_nodup, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hL1_nodup, hL2_nodup, fun x hx1 hx2 => hL1_disj_R1 x (hL2_sub_R1 x hx2) hx1⟩
    · intro x hx12 hx3
      have hxR2 := hL3_sub_R2 x hx3
      rcases List.mem_append.1 hx12 with hx1 | hx2
      · exact hL1_disj_R1 x (hR2_sub_R1 hxR2) hx1
      · exact hL2_disj_R2 x hxR2 hx2
  have hcov_with_rem3 : ∀ x, x ∈ H ↔ x ∈ P.flatMap (fun p => [p.1, p.2]) ∨ x ∈ rem3 := by
    intro x
    simp only [P, List.flatMap_append, List.mem_append]
    constructor
    · intro hxH
      have hxb : x ∈ H.filter (fun y => key1 y = key1 x) := Finset.mem_filter.2 ⟨hxH, rfl⟩
      rcases (hP1_cov (key1 x) x).1 hxb with h1 | h1r
      · exact Or.inl (Or.inl (Or.inl ((hL1_flat x).2 ⟨key1 x, Finset.mem_image_of_mem _ hxH, h1⟩)))
      · have hxR1 : x ∈ R1 := Finset.mem_biUnion.2 ⟨key1 x, Finset.mem_image_of_mem _ hxH, h1r⟩
        have hxc : x ∈ R1.filter (fun y => key2 y = key2 x) := Finset.mem_filter.2 ⟨hxR1, rfl⟩
        rcases (hP2_cov (key2 x) x).1 hxc with h2 | h2r
        · exact Or.inl (Or.inl (Or.inr ((hL2_flat x).2 ⟨key2 x, Finset.mem_image_of_mem _ hxR1, h2⟩)))
        · have hxR2 : x ∈ R2 := Finset.mem_biUnion.2 ⟨key2 x, Finset.mem_image_of_mem _ hxR1, h2r⟩
          rcases (hP3_cov x).1 hxR2 with h3 | h3r
          · exact Or.inl (Or.inr h3)
          · exact Or.inr h3r
    · rintro (((h1 | h2) | h3) | h3r)
      · obtain ⟨b, _, hxb⟩ := (hL1_flat x).1 h1
        exact (Finset.mem_filter.1 ((hP1_cov b x).2 (Or.inl hxb))).1
      · exact hR1_sub_H (hL2_sub_R1 x h2)
      · exact hR1_sub_H (hR2_sub_R1 (hL3_sub_R2 x h3))
      · exact hR1_sub_H (hR2_sub_R1 (hrem3_sub h3r))
  have hrem3_empty : rem3 = ∅ := by
    by_contra hne
    have hcard1 : rem3.card = 1 := by
      have hpos : 0 < rem3.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
      omega
    have hdisj : Disjoint (P.flatMap (fun p => [p.1, p.2])).toFinset rem3 := by
      rw [Finset.disjoint_left]
      intro x hxP hx3
      rw [List.mem_toFinset] at hxP
      simp only [P, List.flatMap_append, List.mem_append] at hxP
      have hxR2 := hrem3_sub hx3
      rcases hxP with (h1 | h2) | h3
      · exact hL1_disj_R1 x (hR2_sub_R1 hxR2) h1
      · exact hL2_disj_R2 x hxR2 h2
      · exact hrem3_disj x hx3 h3
    have hHeq : H = (P.flatMap (fun p => [p.1, p.2])).toFinset ∪ rem3 := by
      ext x; simp only [Finset.mem_union, List.mem_toFinset]; exact hcov_with_rem3 x
    have hHcard : H.card = (P.flatMap (fun p => [p.1, p.2])).length + rem3.card := by
      rw [hHeq, Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hP_nodup]
    have hPlen : (P.flatMap (fun p => [p.1, p.2])).length = 2 * P.length := by
      induction P with
      | nil => simp
      | cons a l ih => simp [List.flatMap_cons, ih]; omega
    obtain ⟨r, hr⟩ := heven; omega
  refine ⟨P, hP_nodup, fun x => by simpa [hrem3_empty] using hcov_with_rem3 x, ?_, ?_⟩
  · intro b
    refine filter_pairs_length_le_one P _ (rem1 b) hP_nodup (hrem1_card b) ?_
    intro p hp hpred
    have hcross : (key1 p.1 = b ∧ key1 p.2 ≠ b) ∨ (key1 p.1 ≠ b ∧ key1 p.2 = b) := by
      simpa using hpred
    simp only [P, List.mem_append] at hp
    rcases hp with (hp1 | hp2) | hp3
    · rw [List.mem_flatMap] at hp1
      obtain ⟨b', _, hpb'⟩ := hp1
      have hpm := hP1_mem b' p hpb'
      have h12 : key1 p.1 = key1 p.2 :=
        ((Finset.mem_filter.1 hpm.1).2).trans ((Finset.mem_filter.1 hpm.2.1).2).symm
      rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (h12.symm.trans h1) h2
      · exact absurd (h12.trans h2) h1
    · have hp1R1 : p.1 ∈ R1 := hL2_sub_R1 p.1 (List.mem_flatMap.2 ⟨p, hp2, by simp⟩)
      have hp2R1 : p.2 ∈ R1 := hL2_sub_R1 p.2 (List.mem_flatMap.2 ⟨p, hp2, by simp⟩)
      rcases hcross with ⟨h1, _⟩ | ⟨_, h2⟩
      · left; obtain ⟨b', _, hmem⟩ := Finset.mem_biUnion.1 hp1R1
        have hb' : b' = b := ((Finset.mem_filter.1 (hrem1_sub b' hmem)).2).symm.trans h1
        exact hb' ▸ hmem
      · right; obtain ⟨b', _, hmem⟩ := Finset.mem_biUnion.1 hp2R1
        have hb' : b' = b := ((Finset.mem_filter.1 (hrem1_sub b' hmem)).2).symm.trans h2
        exact hb' ▸ hmem
    · have hp1R1 : p.1 ∈ R1 := hR2_sub_R1 (hL3_sub_R2 p.1 (List.mem_flatMap.2 ⟨p, hp3, by simp⟩))
      have hp2R1 : p.2 ∈ R1 := hR2_sub_R1 (hL3_sub_R2 p.2 (List.mem_flatMap.2 ⟨p, hp3, by simp⟩))
      rcases hcross with ⟨h1, _⟩ | ⟨_, h2⟩
      · left; obtain ⟨b', _, hmem⟩ := Finset.mem_biUnion.1 hp1R1
        have hb' : b' = b := ((Finset.mem_filter.1 (hrem1_sub b' hmem)).2).symm.trans h1
        exact hb' ▸ hmem
      · right; obtain ⟨b', _, hmem⟩ := Finset.mem_biUnion.1 hp2R1
        have hb' : b' = b := ((Finset.mem_filter.1 (hrem1_sub b' hmem)).2).symm.trans h2
        exact hb' ▸ hmem
  · intro c
    refine filter_pairs_length_le_one P _ (rem2 c) hP_nodup (hrem2_card c) ?_
    intro p hp hpred
    have hcross : (key2 p.1 = c ∧ key2 p.2 ≠ c) ∨ (key2 p.1 ≠ c ∧ key2 p.2 = c) := by
      simpa using hpred
    simp only [P, List.mem_append] at hp
    rcases hp with (hp1 | hp2) | hp3
    · rw [List.mem_flatMap] at hp1
      obtain ⟨b', _, hpb'⟩ := hp1
      have hpm := hP1_mem b' p hpb'
      have h2eq : key2 p.1 = key2 p.2 := hcoarse p.1 p.2
        (((Finset.mem_filter.1 hpm.1).2).trans ((Finset.mem_filter.1 hpm.2.1).2).symm)
      rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (h2eq.symm.trans h1) h2
      · exact absurd (h2eq.trans h2) h1
    · rw [List.mem_flatMap] at hp2
      obtain ⟨c', _, hpc'⟩ := hp2
      have hpm := hP2_mem c' p hpc'
      have h2eq : key2 p.1 = key2 p.2 :=
        ((Finset.mem_filter.1 hpm.1).2).trans ((Finset.mem_filter.1 hpm.2.1).2).symm
      rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (h2eq.symm.trans h1) h2
      · exact absurd (h2eq.trans h2) h1
    · have hp1R2 : p.1 ∈ R2 := hL3_sub_R2 p.1 (List.mem_flatMap.2 ⟨p, hp3, by simp⟩)
      have hp2R2 : p.2 ∈ R2 := hL3_sub_R2 p.2 (List.mem_flatMap.2 ⟨p, hp3, by simp⟩)
      rcases hcross with ⟨h1, _⟩ | ⟨_, h2⟩
      · left; obtain ⟨c', _, hmem⟩ := Finset.mem_biUnion.1 hp1R2
        have hc' : c' = c := ((Finset.mem_filter.1 (hrem2_sub c' hmem)).2).symm.trans h1
        exact hc' ▸ hmem
      · right; obtain ⟨c', _, hmem⟩ := Finset.mem_biUnion.1 hp2R2
        have hc' : c' = c := ((Finset.mem_filter.1 (hrem2_sub c' hmem)).2).symm.trans h2
        exact hc' ▸ hmem

end Pairing

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.NonCyc
