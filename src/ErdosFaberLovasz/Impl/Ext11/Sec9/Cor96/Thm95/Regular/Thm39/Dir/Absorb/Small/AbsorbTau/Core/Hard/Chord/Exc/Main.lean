import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Exc.Greedy

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Exc

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux

section MarkovAndStep

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma dOut_union_disjoint {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    dOut (A ∪ B) v = dOut A v + dOut B v := by
  simp only [dOut, Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

private lemma dIn_union_disjoint {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    dIn (A ∪ B) v = dIn A v + dIn B v := by
  simp only [dIn, Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

private lemma sum_dOut_outside (U : Finset (V × V)) (V0 : Finset V) :
    ∑ v ∈ Finset.univ.filter (fun v : V => v ∉ V0), dOut U v =
      (U.filter (fun a => a.1 ∉ V0)).card := by
  have hbi : U.filter (fun a => a.1 ∉ V0) =
      (Finset.univ.filter (fun v : V => v ∉ V0)).biUnion (fun v => U.filter (fun a => a.1 = v)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, hv⟩; exact ⟨a.1, hv, ha, rfl⟩
    · rintro ⟨v, hv, ha, h1⟩; exact ⟨ha, h1 ▸ hv⟩
  rw [hbi, Finset.card_biUnion]
  · rfl
  · intro x _ y _ hxy
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter] at ha hb
    exact hxy (ha.2.symm.trans hb.2)

private lemma sum_dIn_outside (U : Finset (V × V)) (V0 : Finset V) :
    ∑ v ∈ Finset.univ.filter (fun v : V => v ∉ V0), dIn U v =
      (U.filter (fun a => a.2 ∉ V0)).card := by
  have hbi : U.filter (fun a => a.2 ∉ V0) =
      (Finset.univ.filter (fun v : V => v ∉ V0)).biUnion (fun v => U.filter (fun a => a.2 = v)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, hv⟩; exact ⟨a.2, hv, ha, rfl⟩
    · rintro ⟨v, hv, ha, h2⟩; exact ⟨ha, h2 ▸ hv⟩
  rw [hbi, Finset.card_biUnion]
  · rfl
  · intro x _ y _ hxy
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_filter] at ha hb
    exact hxy (ha.2.symm.trans hb.2)

private lemma markov_bad_in_card (U : Finset (V × V)) (V0 : Finset V) (t rE : ℕ)
    (ht : t < rE) (hcard : (U.filter (fun a => a.2 ∉ V0)).card = t * V0.card) :
    let cap := rE / 16 + 1
    (Finset.univ.filter (fun v : V => v ∉ V0 ∧ cap ≤ dIn U v)).card ≤ 16 * V0.card := by
  intro cap
  let B := Finset.univ.filter (fun v : V => v ∉ V0 ∧ cap ≤ dIn U v)
  have hcap_pos : 0 < cap := by omega
  have h16cap : t ≤ 16 * cap := by omega
  have hmul : B.card * cap ≤ (16 * V0.card) * cap := by
    calc B.card * cap
        = ∑ _v ∈ B, cap := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ B, dIn U v := Finset.sum_le_sum (fun v hv => (Finset.mem_filter.1 hv).2.2)
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : V => v ∉ V0), dIn U v := by
          refine Finset.sum_le_sum_of_subset ?_
          intro v hv
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact hv.1
      _ = t * V0.card := by rw [sum_dIn_outside, hcard]
      _ ≤ (16 * cap) * V0.card := Nat.mul_le_mul_right V0.card h16cap
      _ = (16 * V0.card) * cap := by ring
  exact Nat.le_of_mul_le_mul_right hmul hcap_pos

private lemma markov_bad_out_card (U : Finset (V × V)) (V0 : Finset V) (t rE : ℕ)
    (ht : t < rE) (hcard : (U.filter (fun a => a.1 ∉ V0)).card = t * V0.card) :
    let cap := rE / 16 + 1
    (Finset.univ.filter (fun v : V => v ∉ V0 ∧ cap ≤ dOut U v)).card ≤ 16 * V0.card := by
  intro cap
  let B := Finset.univ.filter (fun v : V => v ∉ V0 ∧ cap ≤ dOut U v)
  have hcap_pos : 0 < cap := by omega
  have h16cap : t ≤ 16 * cap := by omega
  have hmul : B.card * cap ≤ (16 * V0.card) * cap := by
    calc B.card * cap
        = ∑ _v ∈ B, cap := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ B, dOut U v := Finset.sum_le_sum (fun v hv => (Finset.mem_filter.1 hv).2.2)
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : V => v ∉ V0), dOut U v := by
          refine Finset.sum_le_sum_of_subset ?_
          intro v hv
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact hv.1
      _ = t * V0.card := by rw [sum_dOut_outside, hcard]
      _ ≤ (16 * cap) * V0.card := Nat.mul_le_mul_right V0.card h16cap
      _ = (16 * V0.card) * cap := by ring
  exact Nat.le_of_mul_le_mul_right hmul hcap_pos

private lemma card_filter_fst_eq_snd_mem (D : Finset (V × V)) (x : V) (S : Finset V) :
    (D.filter (fun a => a.1 = x ∧ a.2 ∈ S)).card ≤ S.card := by
  calc (D.filter (fun a => a.1 = x ∧ a.2 ∈ S)).card
      = ((D.filter (fun a => a.1 = x ∧ a.2 ∈ S)).image Prod.snd).card := by
          symm
          apply Finset.card_image_of_injOn
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
          exact Prod.ext (ha.2.1.trans hb.2.1.symm) hab
    _ ≤ S.card := by
          apply Finset.card_le_card
          intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨a, ha, rfl⟩ := hy
          exact (Finset.mem_filter.1 ha).2.2

private lemma card_filter_snd_eq_fst_mem (D : Finset (V × V)) (x : V) (S : Finset V) :
    (D.filter (fun a => a.2 = x ∧ a.1 ∈ S)).card ≤ S.card := by
  calc (D.filter (fun a => a.2 = x ∧ a.1 ∈ S)).card
      = ((D.filter (fun a => a.2 = x ∧ a.1 ∈ S)).image Prod.fst).card := by
          symm
          apply Finset.card_image_of_injOn
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
          exact Prod.ext hab (ha.2.1.trans hb.2.1.symm)
    _ ≤ S.card := by
          apply Finset.card_le_card
          intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨a, ha, rfl⟩ := hy
          exact (Finset.mem_filter.1 ha).2.2

private lemma fullException_out_in_card {V0 : Finset V} {E : Finset (V × V)}
    (h : FullException V0 E) :
    (E.filter (fun a => a.1 ∉ V0)).card = V0.card ∧
    (E.filter (fun a => a.2 ∉ V0)).card = V0.card := by
  constructor
  · have heq : E.filter (fun a => a.1 ∉ V0) =
        V0.biUnion (fun x => E.filter (fun a => a.2 = x)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨ha, h1⟩
        rcases h.incident a ha with h1' | h2
        · exact absurd h1' h1
        · exact ⟨a.2, h2, ha, rfl⟩
      · rintro ⟨x, hx, ha, hax⟩
        exact ⟨ha, fun h1 => h.cross a ha ⟨h1, hax ▸ hx⟩⟩
    rw [heq, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun x hx => h.in_one x hx)]; simp
    · intro x _ y _ hxy
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hxy (ha.2.symm.trans hb.2)
  · have heq : E.filter (fun a => a.2 ∉ V0) =
        V0.biUnion (fun x => E.filter (fun a => a.1 = x)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨ha, h2⟩
        rcases h.incident a ha with h1 | h2'
        · exact ⟨a.1, h1, ha, rfl⟩
        · exact absurd h2' h2
      · rintro ⟨x, hx, ha, hax⟩
        exact ⟨ha, fun h2 => h.cross a ha ⟨hax ▸ hx, h2⟩⟩
    rw [heq, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun x hx => h.out_one x hx)]; simp
    · intro x _ y _ hxy
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hxy (ha.2.symm.trans hb.2)

/-- Inductive construction of `t ≤ rE` pairwise arc-disjoint `FullException V0 (E j)`
inside an `r`-regular digraph `D` whenever `18 * |V0| + rE < r`. -/
private theorem build_exc_family (D : Finset (V × V)) (V0 : Finset V) (r rE : ℕ)
    (hreg : IsDigraphRegular D r)
    (hbound : 18 * V0.card + rE < r) :
    ∀ t : ℕ, t ≤ rE →
    ∃ E : Fin t → Finset (V × V),
      (∀ j : Fin t, E j ⊆ D) ∧
      (∀ j : Fin t, FullException V0 (E j)) ∧
      (∀ j1 j2 : Fin t, j1 ≠ j2 → Disjoint (E j1) (E j2)) ∧
      (∀ v : V, v ∈ V0 →
        dOut (Finset.univ.biUnion E) v = t ∧
        dIn (Finset.univ.biUnion E) v = t) ∧
      (∀ v : V, v ∉ V0 →
        dOut (Finset.univ.biUnion E) v ≤ rE / 16 + 1 ∧
        dIn (Finset.univ.biUnion E) v ≤ rE / 16 + 1) ∧
      ((Finset.univ.biUnion E).filter (fun a => a.1 ∉ V0)).card = t * V0.card ∧
      ((Finset.univ.biUnion E).filter (fun a => a.2 ∉ V0)).card = t * V0.card := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨Fin.elim0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [dOut, dIn]
  | succ t ih =>
    intro ht_le
    have ht_lt : t < rE := by omega
    obtain ⟨Eprev, hsub, hfe, hdisj, hdegV0, hdegOut, hcard1, hcard2⟩ := ih (by omega)
    let U : Finset (V × V) := Finset.univ.biUnion Eprev
    let cap : ℕ := rE / 16 + 1
    let Bin : Finset V := Finset.univ.filter (fun v : V => v ∉ V0 ∧ cap ≤ dIn U v)
    let Bout : Finset V := Finset.univ.filter (fun v : V => v ∉ V0 ∧ cap ≤ dOut U v)
    have hBin : Bin.card ≤ 16 * V0.card := markov_bad_in_card U V0 t rE ht_lt hcard2
    have hBout : Bout.card ≤ 16 * V0.card := markov_bad_out_card U V0 t rE ht_lt hcard1
    let Fout : Finset (V × V) := (D \ U).filter (fun a => a.2 ∉ V0 ∧ a.2 ∉ Bin)
    let Fin_ : Finset (V × V) := (D \ U).filter (fun a => a.1 ∉ V0 ∧ a.1 ∉ Bout)
    have hFout_deg : ∀ x ∈ V0, V0.card ≤ (Fout.filter (fun a => a.1 = x)).card := by
      intro x hx
      have hcov : D.filter (fun a => a.1 = x) ⊆
          (Fout.filter (fun a => a.1 = x)) ∪
          (U.filter (fun a => a.1 = x)) ∪
          (D.filter (fun a => a.1 = x ∧ a.2 ∈ V0)) ∪
          (D.filter (fun a => a.1 = x ∧ a.2 ∈ Bin)) := by
        intro a ha
        simp only [Fout, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at ha ⊢
        by_cases haU : a ∈ U
        · exact Or.inl (Or.inl (Or.inr ⟨haU, ha.2⟩))
        · by_cases haV0 : a.2 ∈ V0
          · exact Or.inl (Or.inr ⟨ha.1, ha.2, haV0⟩)
          · by_cases haB : a.2 ∈ Bin
            · exact Or.inr ⟨ha.1, ha.2, haB⟩
            · exact Or.inl (Or.inl (Or.inl ⟨⟨⟨ha.1, haU⟩, haV0, haB⟩, ha.2⟩))
      have hcard_le : r ≤ (Fout.filter (fun a => a.1 = x)).card +
          dOut U x + V0.card + Bin.card := by
        calc r = (D.filter (fun a => a.1 = x)).card := (hreg x).1.symm
          _ ≤ ((Fout.filter (fun a => a.1 = x)) ∪ (U.filter (fun a => a.1 = x)) ∪
                (D.filter (fun a => a.1 = x ∧ a.2 ∈ V0)) ∪
                (D.filter (fun a => a.1 = x ∧ a.2 ∈ Bin))).card := Finset.card_le_card hcov
          _ ≤ ((Fout.filter (fun a => a.1 = x)) ∪ (U.filter (fun a => a.1 = x)) ∪
                (D.filter (fun a => a.1 = x ∧ a.2 ∈ V0))).card +
                (D.filter (fun a => a.1 = x ∧ a.2 ∈ Bin)).card := Finset.card_union_le _ _
          _ ≤ ((Fout.filter (fun a => a.1 = x)) ∪ (U.filter (fun a => a.1 = x))).card +
                (D.filter (fun a => a.1 = x ∧ a.2 ∈ V0)).card +
                (D.filter (fun a => a.1 = x ∧ a.2 ∈ Bin)).card := by
                have := Finset.card_union_le
                  ((Fout.filter (fun a => a.1 = x)) ∪ (U.filter (fun a => a.1 = x)))
                  (D.filter (fun a => a.1 = x ∧ a.2 ∈ V0))
                omega
          _ ≤ (Fout.filter (fun a => a.1 = x)).card + dOut U x + V0.card + Bin.card := by
                have h1 := Finset.card_union_le
                  (Fout.filter (fun a => a.1 = x)) (U.filter (fun a => a.1 = x))
                have h2 := card_filter_fst_eq_snd_mem D x V0
                have h3 := card_filter_fst_eq_snd_mem D x Bin
                simp only [dOut] at *
                omega
      have hUx : dOut U x = t := (hdegV0 x hx).1
      omega
    have hFin_deg : ∀ x ∈ V0, V0.card ≤ (Fin_.filter (fun a => a.2 = x)).card := by
      intro x hx
      have hcov : D.filter (fun a => a.2 = x) ⊆
          (Fin_.filter (fun a => a.2 = x)) ∪
          (U.filter (fun a => a.2 = x)) ∪
          (D.filter (fun a => a.2 = x ∧ a.1 ∈ V0)) ∪
          (D.filter (fun a => a.2 = x ∧ a.1 ∈ Bout)) := by
        intro a ha
        simp only [Fin_, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at ha ⊢
        by_cases haU : a ∈ U
        · exact Or.inl (Or.inl (Or.inr ⟨haU, ha.2⟩))
        · by_cases haV0 : a.1 ∈ V0
          · exact Or.inl (Or.inr ⟨ha.1, ha.2, haV0⟩)
          · by_cases haB : a.1 ∈ Bout
            · exact Or.inr ⟨ha.1, ha.2, haB⟩
            · exact Or.inl (Or.inl (Or.inl ⟨⟨⟨ha.1, haU⟩, haV0, haB⟩, ha.2⟩))
      have hcard_le : r ≤ (Fin_.filter (fun a => a.2 = x)).card +
          dIn U x + V0.card + Bout.card := by
        calc r = (D.filter (fun a => a.2 = x)).card := (hreg x).2.symm
          _ ≤ ((Fin_.filter (fun a => a.2 = x)) ∪ (U.filter (fun a => a.2 = x)) ∪
                (D.filter (fun a => a.2 = x ∧ a.1 ∈ V0)) ∪
                (D.filter (fun a => a.2 = x ∧ a.1 ∈ Bout))).card := Finset.card_le_card hcov
          _ ≤ ((Fin_.filter (fun a => a.2 = x)) ∪ (U.filter (fun a => a.2 = x)) ∪
                (D.filter (fun a => a.2 = x ∧ a.1 ∈ V0))).card +
                (D.filter (fun a => a.2 = x ∧ a.1 ∈ Bout)).card := Finset.card_union_le _ _
          _ ≤ ((Fin_.filter (fun a => a.2 = x)) ∪ (U.filter (fun a => a.2 = x))).card +
                (D.filter (fun a => a.2 = x ∧ a.1 ∈ V0)).card +
                (D.filter (fun a => a.2 = x ∧ a.1 ∈ Bout)).card := by
                have := Finset.card_union_le
                  ((Fin_.filter (fun a => a.2 = x)) ∪ (U.filter (fun a => a.2 = x)))
                  (D.filter (fun a => a.2 = x ∧ a.1 ∈ V0))
                omega
          _ ≤ (Fin_.filter (fun a => a.2 = x)).card + dIn U x + V0.card + Bout.card := by
                have h1 := Finset.card_union_le
                  (Fin_.filter (fun a => a.2 = x)) (U.filter (fun a => a.2 = x))
                have h2 := card_filter_snd_eq_fst_mem D x V0
                have h3 := card_filter_snd_eq_fst_mem D x Bout
                simp only [dIn] at *
                omega
      have hUx : dIn U x = t := (hdegV0 x hx).2
      omega
    obtain ⟨Mout, hMout_sub, hMout_tail, hMout_one, hMout_tinj, hMout_hinj, _⟩ :=
      exists_greedy_out_matching Fout V0.card V0 le_rfl hFout_deg
    obtain ⟨Min_, hMin_sub, hMin_head, hMin_one, hMin_tinj, hMin_hinj, _⟩ :=
      exists_greedy_in_matching Fin_ V0.card V0 le_rfl hFin_deg
    let Enext : Finset (V × V) := Mout ∪ Min_
    have hcomb := fullException_of_out_in V0 Mout Min_
      (fun a ha => ⟨hMout_tail a ha, (Finset.mem_filter.1 (hMout_sub ha)).2.1⟩)
      hMout_one hMout_tinj hMout_hinj
      (fun a ha => ⟨(Finset.mem_filter.1 (hMin_sub ha)).2.1, hMin_head a ha⟩)
      hMin_one hMin_tinj hMin_hinj
    have hEnext_fe : FullException V0 Enext := hcomb.1
    have hEnext_V0 := hcomb.2.1
    have hEnext_out := hcomb.2.2.1
    have hEnext_out_src := hcomb.2.2.2.1
    have hEnext_in_src := hcomb.2.2.2.2
    have hEnext_sub : Enext ⊆ D \ U := by
      intro a ha
      rcases Finset.mem_union.1 ha with h | h
      · exact (Finset.mem_filter.1 (hMout_sub h)).1
      · exact (Finset.mem_filter.1 (hMin_sub h)).1
    have hEnext_disj_U : Disjoint Enext U :=
      Disjoint.mono_left hEnext_sub disjoint_sdiff_self_left
    let Enew : Fin (t + 1) → Finset (V × V) := Fin.cases Enext Eprev
    have hbiU : Finset.univ.biUnion Enew = Enext ∪ U := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, U]
      rw [Fin.exists_fin_succ]
      simp [Enew]
    refine ⟨Enew, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · exact fun a ha => (Finset.mem_sdiff.1 (hEnext_sub ha)).1
      · intro j'; exact hsub j'
    · intro j
      refine Fin.cases ?_ ?_ j
      · exact hEnext_fe
      · intro j'; exact hfe j'
    · intro j1 j2
      refine Fin.cases ?_ ?_ j1 <;> refine Fin.cases ?_ ?_ j2
      · intro hne; exact (hne rfl).elim
      · intro j2' _
        exact hEnext_disj_U.mono_right (Finset.subset_biUnion_of_mem Eprev (Finset.mem_univ j2'))
      · intro j1' _
        exact hEnext_disj_U.symm.mono_left (Finset.subset_biUnion_of_mem Eprev (Finset.mem_univ j1'))
      · intro j2' j1' hne
        exact hdisj j1' j2' (fun h => hne (congrArg Fin.succ h))
    · intro v hv
      rw [hbiU, dOut_union_disjoint hEnext_disj_U, dIn_union_disjoint hEnext_disj_U]
      have h1 : dOut Enext v = 1 ∧ dIn Enext v = 1 := hEnext_V0 v hv
      have h2 : dOut U v = t ∧ dIn U v = t := hdegV0 v hv
      omega
    · intro v hv
      rw [hbiU, dOut_union_disjoint hEnext_disj_U, dIn_union_disjoint hEnext_disj_U]
      have hEout : dOut Enext v ≤ 1 ∧ dIn Enext v ≤ 1 := hEnext_out v hv
      have hUout : dOut U v ≤ rE / 16 + 1 ∧ dIn U v ≤ rE / 16 + 1 := hdegOut v hv
      constructor
      · by_cases h0 : dOut Enext v = 0
        · omega
        · obtain ⟨a, haMin, hav⟩ := hEnext_out_src v hv h0
          have hnotB : v ∉ Bout := hav ▸ (Finset.mem_filter.1 (hMin_sub haMin)).2.2
          have hlt : dOut U v < rE / 16 + 1 := by
            by_contra hge
            apply hnotB
            exact Finset.mem_filter.2 ⟨Finset.mem_univ v, hv, Nat.le_of_not_lt hge⟩
          omega
      · by_cases h0 : dIn Enext v = 0
        · omega
        · obtain ⟨a, haMout, hav⟩ := hEnext_in_src v hv h0
          have hnotB : v ∉ Bin := hav ▸ (Finset.mem_filter.1 (hMout_sub haMout)).2.2
          have hlt : dIn U v < rE / 16 + 1 := by
            by_contra hge
            apply hnotB
            exact Finset.mem_filter.2 ⟨Finset.mem_univ v, hv, Nat.le_of_not_lt hge⟩
          omega
    · rw [hbiU, Finset.filter_union,
        Finset.card_union_of_disjoint
          (hEnext_disj_U.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        (fullException_out_in_card hEnext_fe).1, hcard1]
      ring
    · rw [hbiU, Finset.filter_union,
        Finset.card_union_of_disjoint
          (hEnext_disj_U.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        (fullException_out_in_card hEnext_fe).2, hcard2]
      ring

end MarkovAndStep

/-- Main theorem for `EFL_HC_S9_EXC`: proves `V0BiregularExceptionalStatement`. -/
theorem v0_biregular_exceptional : V0BiregularExceptionalStatement := by
  intro α hα0 hα1 τ hτ0 hτα hτ6 ν hν0 hντ δ0 hδ0 hδ1 d hd0 hd1
  refine ⟨7, le_rfl, δ0 / 128, by linarith, by linarith, by linarith, ?_⟩
  intro L1 hL1
  refine ⟨3, le_rfl, ?_⟩
  intro n hn V _ _ hcardV D _ _ r _ hreg ε hε0 hεle V0 L m Vc R hL0 _ hsetup _ hr_hard rE hrE1 hrE_le
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
    have hLpos : 0 < L := by omega
    have hmc : (Vc ⟨0, hLpos⟩).card = m := hsetup.2.1 ⟨0, hLpos⟩
    have hle : (Vc ⟨0, hLpos⟩).card ≤ Fintype.card V := Finset.card_le_univ _
    have hmn : m ≤ n := by omega
    exact_mod_cast hmn
  have hV0_le : (V0.card : ℝ) ≤ (δ0 / 128) * (n : ℝ) := by
    have h1 : (V0.card : ℝ) ≤ ε * (Fintype.card V : ℝ) := hsetup.2.2.2.2.1
    rw [hcardV] at h1
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hrE_le_n : (rE : ℝ) ≤ (δ0 / 4) * (n : ℝ) := by nlinarith
  have hbound_real : ((18 * V0.card + rE : ℕ) : ℝ) < (r : ℝ) := by
    push_cast
    nlinarith
  have hbound : 18 * V0.card + rE < r := Nat.cast_lt.1 hbound_real
  obtain ⟨E, hsub, hfe, hdisj, hdegV0, hdegOut, _, _⟩ :=
    build_exc_family D V0 r rE hreg hbound rE le_rfl
  exact ⟨E, hsub, hfe, hdisj, hdegV0, hdegOut⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Exc
