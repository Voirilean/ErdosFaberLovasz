import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb.Helpers

/-!
# Acyclicity, 2-color cycle breaking, and chunking primitives for `Close/PgAbsorb`
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux

section Acyclicity

lemma noClosedCycle_empty {V : Type} [DecidableEq V] : NoClosedCycle (∅ : Finset (V × V)) := by
  intro W ⟨u, hu⟩ hcl
  obtain ⟨_, _, hmem⟩ := hcl u hu
  exact Finset.not_mem_empty _ hmem

lemma noClosedCycle_subset {V : Type} [DecidableEq V] {A B : Finset (V × V)}
    (hA : NoClosedCycle A) (hBA : B ⊆ A) : NoClosedCycle B :=
  fun W hW hcl => hA W hW (fun u hu => let ⟨v, hv, huv⟩ := hcl u hu; ⟨v, hv, hBA huv⟩)

lemma noClosedCycle_singleton {V : Type} [DecidableEq V] {u v : V} (hne : u ≠ v) :
    NoClosedCycle ({(u, v)} : Finset (V × V)) := by
  intro W ⟨x, hx⟩ hcl
  obtain ⟨y, hy, hxy⟩ := hcl x hx
  have h1 : x = u ∧ y = v := Prod.mk.inj (Finset.mem_singleton.mp hxy)
  obtain ⟨z, _, hyz⟩ := hcl y hy
  have h2 : y = u ∧ z = v := Prod.mk.inj (Finset.mem_singleton.mp hyz)
  exact hne (h2.1.symm.trans h1.2)

/-- Every nonempty out-closed subset contains a nonempty subset that is both out- and in-closed. -/
lemma exists_sub_out_in_of_closed {V : Type} [DecidableEq V] {P : Finset (V × V)}
    {W : Finset V} (hW : W.Nonempty) (hcl : ∀ u ∈ W, ∃ v ∈ W, (u, v) ∈ P) :
    ∃ W' : Finset V, W'.Nonempty ∧ W' ⊆ W ∧
      ∀ u ∈ W', (∃ v ∈ W', (u, v) ∈ P) ∧ (∃ w ∈ W', (w, u) ∈ P) := by
  classical
  suffices h : ∀ n : ℕ, ∀ W : Finset V, W.card = n → W.Nonempty →
      (∀ u ∈ W, ∃ v ∈ W, (u, v) ∈ P) →
      ∃ W' : Finset V, W'.Nonempty ∧ W' ⊆ W ∧
        ∀ u ∈ W', (∃ v ∈ W', (u, v) ∈ P) ∧ (∃ w ∈ W', (w, u) ∈ P) from h W.card W rfl hW hcl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hn hW hcl
    by_cases hin : ∀ u ∈ W, ∃ w ∈ W, (w, u) ∈ P
    · exact ⟨W, hW, Finset.Subset.refl W, fun u hu => ⟨hcl u hu, hin u hu⟩⟩
    · push_neg at hin
      obtain ⟨u0, hu0, hno_in⟩ := hin
      obtain ⟨v0, hv0, huv0⟩ := hcl u0 hu0
      have hv0_ne : v0 ≠ u0 := fun heq => hno_in u0 hu0 (heq ▸ huv0)
      let W1 := W.erase u0
      have hW1_ne : W1.Nonempty := ⟨v0, Finset.mem_erase.mpr ⟨hv0_ne, hv0⟩⟩
      have hW1_card : W1.card < n := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem hu0
      have hW1_cl : ∀ u ∈ W1, ∃ v ∈ W1, (u, v) ∈ P := fun u hu => by
        have huW : u ∈ W := Finset.mem_of_mem_erase hu
        obtain ⟨v, hv, huv⟩ := hcl u huW
        have hv_ne : v ≠ u0 := fun heq => hno_in u huW (heq ▸ huv)
        exact ⟨v, Finset.mem_erase.mpr ⟨hv_ne, hv⟩, huv⟩
      obtain ⟨W', hW'ne, hW'sub, hW'cl⟩ := ih W1.card hW1_card W1 rfl hW1_ne hW1_cl
      exact ⟨W', hW'ne, hW'sub.trans (Finset.erase_subset _ _), hW'cl⟩

/-- Adding arcs `B` whose every arc hits a dead-end in `A ∪ B` preserves `NoClosedCycle`. -/
lemma noClosedCycle_union_of_dead_ends {V : Type} [DecidableEq V] {A B : Finset (V × V)}
    (hA : NoClosedCycle A)
    (hdead : ∀ a ∈ B, dOut (A ∪ B) a.2 = 0 ∨ dIn (A ∪ B) a.1 = 0) :
    NoClosedCycle (A ∪ B) := by
  intro W hW hcl
  obtain ⟨W', hW'ne, _, hW'cl⟩ := exists_sub_out_in_of_closed hW hcl
  refine hA W' hW'ne (fun u hu => ?_)
  obtain ⟨v, hv, huv⟩ := (hW'cl u hu).1
  rcases Finset.mem_union.mp huv with hInA | hInB
  · exact ⟨v, hv, hInA⟩
  · exfalso
    rcases hdead (u, v) hInB with hOut0 | hIn0
    · obtain ⟨w, _, hvw⟩ := (hW'cl v hv).1
      exact dOut_eq_zero_iff.mp hOut0 w hvw
    · obtain ⟨w, _, hwu⟩ := (hW'cl u hu).2
      exact dIn_eq_zero_iff.mp hIn0 w hwu

/-- Every loopless digraph with `dOut ≤ 1` and `dIn ≤ 1` splits into 2 disjoint acyclic parts. -/
lemma split_acyclic_two {V : Type} [DecidableEq V] (A : Finset (V × V))
    (hloop : IsLooplessDigraph A) (hdeg : ∀ v : V, dOut A v ≤ 1 ∧ dIn A v ≤ 1) :
    ∃ A1 A2 : Finset (V × V),
      Disjoint A1 A2 ∧ A1 ∪ A2 = A ∧ NoClosedCycle A1 ∧ NoClosedCycle A2 := by
  classical
  suffices h : ∀ n : ℕ, ∀ A : Finset (V × V), A.card = n →
      IsLooplessDigraph A → (∀ v : V, dOut A v ≤ 1 ∧ dIn A v ≤ 1) →
      ∃ A1 A2 : Finset (V × V),
        Disjoint A1 A2 ∧ A1 ∪ A2 = A ∧ NoClosedCycle A1 ∧ NoClosedCycle A2 from
    h A.card A rfl hloop hdeg
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hn hloop hdeg
    by_cases hacyc : NoClosedCycle A
    · exact ⟨A, ∅, Finset.disjoint_empty_right A, Finset.union_empty A, hacyc, noClosedCycle_empty⟩
    · have hexW : ∃ k : ℕ, ∃ W : Finset V, W.card = k ∧ W.Nonempty ∧
          ∀ u ∈ W, ∃ v ∈ W, (u, v) ∈ A := by
        unfold NoClosedCycle at hacyc; push_neg at hacyc
        obtain ⟨W, hWne, hWcl, _⟩ := hacyc
        exact ⟨W.card, W, rfl, hWne, hWcl⟩
      obtain ⟨W, hWcard, hWne, hWcl⟩ := Nat.find_spec hexW
      have hWmin : ∀ W' : Finset V, W'.Nonempty → (∀ u ∈ W', ∃ v ∈ W', (u, v) ∈ A) →
          W.card ≤ W'.card := fun W' hW'ne hW'cl => by
        rw [hWcard]; exact Nat.find_min' hexW ⟨W', rfl, hW'ne, hW'cl⟩
      let C := A.filter (fun a => a.1 ∈ W ∧ a.2 ∈ W)
      have hout_C : ∀ a ∈ A, a.1 ∈ W → a ∈ C := fun a ha h1 => by
        obtain ⟨v, hv, hav⟩ := hWcl a.1 h1
        have hEq : a = (a.1, v) := Finset.card_le_one.mp (hdeg a.1).1
          a (Finset.mem_filter.mpr ⟨ha, rfl⟩) (a.1, v) (Finset.mem_filter.mpr ⟨hav, rfl⟩)
        exact Finset.mem_filter.mpr ⟨ha, h1, hEq ▸ hv⟩
      have hC_out : ∀ u ∈ W, dOut C u = 1 := fun u hu => by
        obtain ⟨v, hv, huv⟩ := hWcl u hu
        have h1 : 1 ≤ dOut C u := Finset.card_pos.mpr
          ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huv, hu, hv⟩, rfl⟩⟩
        have h2 : dOut C u ≤ 1 := le_trans (dOut_mono (Finset.filter_subset _ _) u) (hdeg u).1
        omega
      have hC_card : C.card = W.card := by
        rw [card_eq_sum_dOut C W (fun a ha => (Finset.mem_filter.mp ha).2.1),
          Finset.sum_congr rfl hC_out, Finset.sum_const, smul_eq_mul, mul_one]
      have hC_in : ∀ v ∈ W, dIn C v = 1 := by
        have hsum : ∑ v ∈ W, dIn C v = W.card := by
          rw [← card_eq_sum_dIn C W (fun a ha => (Finset.mem_filter.mp ha).2.2), hC_card]
        have hle : ∀ v ∈ W, dIn C v ≤ 1 := fun v _ =>
          le_trans (dIn_mono (Finset.filter_subset _ _) v) (hdeg v).2
        intro v hv
        by_contra hne
        have hlt : ∑ x ∈ W, dIn C x < ∑ _x ∈ W, 1 :=
          Finset.sum_lt_sum (fun x hx => hle x hx) ⟨v, hv, by have := hle v hv; omega⟩
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt
        omega
      have hin_C : ∀ a ∈ A, a.2 ∈ W → a ∈ C := fun a ha h2 => by
        have hpos : 0 < dIn C a.2 := by rw [hC_in a.2 h2]; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
        rcases Finset.mem_filter.mp hb with ⟨hbC, hb2⟩
        have hEq : a = b := Finset.card_le_one.mp (hdeg a.2).2
          a (Finset.mem_filter.mpr ⟨ha, rfl⟩) b
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hbC).1, hb2⟩)
        exact hEq ▸ hbC
      obtain ⟨u0, hu0⟩ := hWne
      obtain ⟨v0, hv0, huv0⟩ := hWcl u0 hu0
      have hmemC : (u0, v0) ∈ C := Finset.mem_filter.mpr ⟨huv0, hu0, hv0⟩
      let C1 : Finset (V × V) := {(u0, v0)}
      let C2 : Finset (V × V) := C.erase (u0, v0)
      have hC1_acyc : NoClosedCycle C1 := noClosedCycle_singleton (hloop (u0, v0) huv0)
      have hC2_acyc : NoClosedCycle C2 := by
        intro W' hW'ne hW'cl
        have hsubW : W' ⊆ W := fun x hx => by
          obtain ⟨y, _, hxy⟩ := hW'cl x hx
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxy)).2.1
        have hu0_not : u0 ∉ W' := fun hu0' => by
          obtain ⟨y, _, hy⟩ := hW'cl u0 hu0'
          have hC' := Finset.mem_of_mem_erase hy
          have hcard1 : (C.filter (fun a => a.1 = u0)).card ≤ 1 := by
            have := hC_out u0 hu0; unfold dOut at this; omega
          have hEq : (u0, y) = (u0, v0) := Finset.card_le_one.mp hcard1
            (u0, y) (Finset.mem_filter.mpr ⟨hC', rfl⟩) (u0, v0) (Finset.mem_filter.mpr ⟨hmemC, rfl⟩)
          exact (Finset.mem_erase.mp hy).1 hEq
        have hlt : W'.card < W.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsubW, fun heq => hu0_not (heq ▸ hu0)⟩)
        have hle := hWmin W' hW'ne (fun x hx =>
          let ⟨y, hy, hxy⟩ := hW'cl x hx; ⟨y, hy, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxy)).1⟩)
        omega
      let A' := A \ C
      have hA'_card : A'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun heq => (Finset.mem_sdiff.mp (heq ▸ huv0)).2 hmemC⟩)
      obtain ⟨A1', A2', hdisj', hunion', hA1', hA2'⟩ :=
        ih A'.card hA'_card A' rfl (fun a ha => hloop a (Finset.sdiff_subset ha))
          (fun v => ⟨le_trans (dOut_mono Finset.sdiff_subset v) (hdeg v).1,
                     le_trans (dIn_mono Finset.sdiff_subset v) (hdeg v).2⟩)
      have hA'_vdisj : ∀ a ∈ A', a.1 ∉ W ∧ a.2 ∉ W := fun a ha => by
        rcases Finset.mem_sdiff.mp ha with ⟨haA, haC⟩
        exact ⟨fun h1 => haC (hout_C a haA h1), fun h2 => haC (hin_C a haA h2)⟩
      have hmerge : ∀ (X Y : Finset (V × V)), X ⊆ C → Y ⊆ A' →
          NoClosedCycle X → NoClosedCycle Y → NoClosedCycle (X ∪ Y) := fun X Y hXC hYA hX hY => by
        intro U hUne hUcl
        by_cases hUW : (U ∩ W).Nonempty
        · refine hX (U ∩ W) hUW (fun x hx => ?_)
          rcases Finset.mem_inter.mp hx with ⟨hxU, hxW⟩
          obtain ⟨y, hyU, hxy⟩ := hUcl x hxU
          rcases Finset.mem_union.mp hxy with hInX | hInY
          · exact ⟨y, Finset.mem_inter.mpr ⟨hyU, (Finset.mem_filter.mp (hXC hInX)).2.2⟩, hInX⟩
          · exact absurd hxW (hA'_vdisj (x, y) (hYA hInY)).1
        · refine hY U hUne (fun x hx => ?_)
          have hx_notW : x ∉ W := fun hxW => hUW ⟨x, Finset.mem_inter.mpr ⟨hx, hxW⟩⟩
          obtain ⟨y, hyU, hxy⟩ := hUcl x hx
          rcases Finset.mem_union.mp hxy with hInX | hInY
          · exact absurd (Finset.mem_filter.mp (hXC hInX)).2.1 hx_notW
          · exact ⟨y, hyU, hInY⟩
      refine ⟨C1 ∪ A1', C2 ∪ A2', ?_, ?_,
        hmerge C1 A1' (Finset.singleton_subset_iff.mpr hmemC) (hunion' ▸ Finset.subset_union_left) hC1_acyc hA1',
        hmerge C2 A2' (Finset.erase_subset _ _) (hunion' ▸ Finset.subset_union_right) hC2_acyc hA2'⟩
      · have hdisj_C12 : Disjoint C1 C2 := by simp [C1, C2]
        have hdisj_CA' : Disjoint C A' := Finset.disjoint_sdiff
        exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr
            ⟨hdisj_C12, hdisj_CA'.mono (Finset.singleton_subset_iff.mpr hmemC)
              (hunion' ▸ Finset.subset_union_right)⟩,
           Finset.disjoint_union_right.mpr
            ⟨(hdisj_CA'.mono (Finset.erase_subset _ _)
              (hunion' ▸ Finset.subset_union_left)).symm, hdisj'⟩⟩
      · ext a; simp only [Finset.mem_union, C1, C2, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro ((rfl | h1) | (⟨_, h2⟩ | h3))
          · exact huv0
          · exact Finset.sdiff_subset (hunion' ▸ Finset.mem_union_left A2' h1)
          · exact (Finset.mem_filter.mp h2).1
          · exact Finset.sdiff_subset (hunion' ▸ Finset.mem_union_right A1' h3)
        · intro ha
          by_cases haC : a ∈ C
          · by_cases heq : a = (u0, v0)
            · exact Or.inl (Or.inl heq)
            · exact Or.inr (Or.inl ⟨heq, haC⟩)
          · have ha' : a ∈ A1' ∪ A2' := by rw [hunion']; exact Finset.mem_sdiff.mpr ⟨ha, haC⟩
            rcases Finset.mem_union.mp ha' with h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr (Or.inr h2)

end Acyclicity

section Chunking

/-- Chop a finite set `A` into pairwise disjoint subsets of size `≤ q` (`0 < q`),
producing at most `A.card / q + 1` chunks (and `0` chunks when `A = ∅`). -/
lemma chop_finset {α : Type} [DecidableEq α] (A : Finset α) {q : ℕ} (hq : 0 < q) :
    ∃ chunks : List (Finset α),
      chunks.Pairwise Disjoint ∧
      (∀ s ∈ chunks, s ⊆ A ∧ s.card ≤ q) ∧
      (∀ a ∈ A, ∃ s ∈ chunks, a ∈ s) ∧
      chunks.length ≤ A.card / q + 1 := by
  classical
  suffices h : ∀ n : ℕ, ∀ A : Finset α, A.card = n →
      ∃ chunks : List (Finset α),
        chunks.Pairwise Disjoint ∧
        (∀ s ∈ chunks, s ⊆ A ∧ s.card ≤ q) ∧
        (∀ a ∈ A, ∃ s ∈ chunks, a ∈ s) ∧
        chunks.length ≤ A.card / q + 1 from h A.card A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hn
    by_cases hle : A.card ≤ q
    · by_cases hempty : A = ∅
      · refine ⟨[], List.Pairwise.nil, by simp, by simp [hempty], by simp⟩
      · refine ⟨[A], List.pairwise_singleton _ _, ?_, ?_, by simp⟩
        · intro s hs; rw [List.mem_singleton.mp hs]; exact ⟨Finset.Subset.refl A, hle⟩
        · intro a ha; exact ⟨A, List.mem_singleton_self A, ha⟩
    · push_neg at hle
      obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq (le_of_lt hle)
      let R := A \ S
      have hRcard : R.card = A.card - q := by rw [Finset.card_sdiff hSA, hScard]
      have hRlt : R.card < n := by omega
      obtain ⟨rest, hrest_pw, hrest_sub, hrest_cov, hrest_len⟩ := ih R.card hRlt R rfl
      refine ⟨S :: rest, ?_, ?_, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨fun T hT => ?_, hrest_pw⟩
        exact Finset.disjoint_sdiff.mono_right (hrest_sub T hT).1
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact ⟨hSA, le_of_eq hScard⟩
        · exact ⟨(hrest_sub s hs').1.trans Finset.sdiff_subset, (hrest_sub s hs').2⟩
      · intro a ha
        by_cases haS : a ∈ S
        · exact ⟨S, List.mem_cons_self S rest, haS⟩
        · obtain ⟨T, hT, haT⟩ := hrest_cov a (Finset.mem_sdiff.mpr ⟨ha, haS⟩)
          exact ⟨T, List.mem_cons_of_mem S hT, haT⟩
      · rw [List.length_cons]
        have hdiv : (A.card - q) / q + 1 = A.card / q := by
          rw [← Nat.add_div_right (A.card - q) hq, Nat.sub_add_cancel (le_of_lt hle)]
        rw [hRcard] at hrest_len
        omega

end Chunking

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb
