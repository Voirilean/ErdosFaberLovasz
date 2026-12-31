import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux

/-!
# Basic degree, `FullException`, and style-lookup helpers for `Close/PgAbsorb`
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux

section Helpers

lemma dOut_biUnion_disj {V ι : Type} [DecidableEq V]
    (s : Finset ι) (f : ι → Finset (V × V))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) (v : V) :
    dOut (s.biUnion f) v = ∑ i ∈ s, dOut (f i) v := by
  unfold dOut
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  intro i hi j hj hij
  exact (hdisj i hi j hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

lemma dIn_biUnion_disj {V ι : Type} [DecidableEq V]
    (s : Finset ι) (f : ι → Finset (V × V))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) (v : V) :
    dIn (s.biUnion f) v = ∑ i ∈ s, dIn (f i) v := by
  unfold dIn
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  intro i hi j hj hij
  exact (hdisj i hi j hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

lemma dOut_union_disj {V : Type} [DecidableEq V] {A B : Finset (V × V)}
    (h : Disjoint A B) (v : V) : dOut (A ∪ B) v = dOut A v + dOut B v := by
  unfold dOut
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

lemma dIn_union_disj {V : Type} [DecidableEq V] {A B : Finset (V × V)}
    (h : Disjoint A B) (v : V) : dIn (A ∪ B) v = dIn A v + dIn B v := by
  unfold dIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

lemma dOut_sdiff_sub {V : Type} [DecidableEq V] {A B : Finset (V × V)}
    (h : B ⊆ A) (v : V) : dOut (A \ B) v = dOut A v - dOut B v := by
  unfold dOut
  have heq : (A \ B).filter (fun a => a.1 = v) =
      A.filter (fun a => a.1 = v) \ B.filter (fun a => a.1 = v) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [heq, Finset.card_sdiff (Finset.filter_subset_filter _ h)]

lemma dIn_sdiff_sub {V : Type} [DecidableEq V] {A B : Finset (V × V)}
    (h : B ⊆ A) (v : V) : dIn (A \ B) v = dIn A v - dIn B v := by
  unfold dIn
  have heq : (A \ B).filter (fun a => a.2 = v) =
      A.filter (fun a => a.2 = v) \ B.filter (fun a => a.2 = v) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [heq, Finset.card_sdiff (Finset.filter_subset_filter _ h)]

lemma dOut_mono {V : Type} [DecidableEq V] {A B : Finset (V × V)}
    (h : A ⊆ B) (v : V) : dOut A v ≤ dOut B v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma dIn_mono {V : Type} [DecidableEq V] {A B : Finset (V × V)}
    (h : A ⊆ B) (v : V) : dIn A v ≤ dIn B v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma dOut_eq_zero_iff {V : Type} [DecidableEq V] {A : Finset (V × V)} {v : V} :
    dOut A v = 0 ↔ ∀ w : V, (v, w) ∉ A := by
  unfold dOut
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h w hw; exact h hw rfl
  · intro h ⟨u, w⟩ hu heq; subst heq; exact h w hu

lemma dIn_eq_zero_iff {V : Type} [DecidableEq V] {A : Finset (V × V)} {v : V} :
    dIn A v = 0 ↔ ∀ u : V, (u, v) ∉ A := by
  unfold dIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h u hu; exact h hu rfl
  · intro h ⟨u, w⟩ hu heq; subst heq; exact h u hu

lemma card_eq_sum_dOut {V : Type} [DecidableEq V] (A : Finset (V × V)) (S : Finset V)
    (hS : ∀ a ∈ A, a.1 ∈ S) : A.card = ∑ v ∈ S, dOut A v := by
  have heq : A = S.biUnion (fun v => A.filter (fun a => a.1 = v)) := by
    ext a; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ha => ⟨a.1, hS a ha, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
  conv_lhs => rw [heq]
  rw [Finset.card_biUnion]
  · rfl
  · intro x _ y _ hxy
    rw [Finset.disjoint_left]
    intro a hax hay
    exact hxy ((Finset.mem_filter.mp hax).2.symm.trans (Finset.mem_filter.mp hay).2)

lemma card_eq_sum_dIn {V : Type} [DecidableEq V] (A : Finset (V × V)) (S : Finset V)
    (hS : ∀ a ∈ A, a.2 ∈ S) : A.card = ∑ v ∈ S, dIn A v := by
  have heq : A = S.biUnion (fun v => A.filter (fun a => a.2 = v)) := by
    ext a; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ha => ⟨a.2, hS a ha, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
  conv_lhs => rw [heq]
  rw [Finset.card_biUnion]
  · rfl
  · intro x _ y _ hxy
    rw [Finset.disjoint_left]
    intro a hax hay
    exact hxy ((Finset.mem_filter.mp hax).2.symm.trans (Finset.mem_filter.mp hay).2)

lemma card_eq_two_mul_V0 {V : Type} [DecidableEq V] {V0 : Finset V} {E : Finset (V × V)}
    (hinc : ∀ a ∈ E, a.1 ∈ V0 ∨ a.2 ∈ V0)
    (hcross : ∀ a ∈ E, ¬ (a.1 ∈ V0 ∧ a.2 ∈ V0))
    (hdeg : ∀ x ∈ V0, dOut E x = 1 ∧ dIn E x = 1) :
    E.card = 2 * V0.card := by
  have hpart : E = E.filter (fun a => a.1 ∈ V0) ∪ E.filter (fun a => a.2 ∈ V0) := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ha => (hinc a ha).elim (fun h1 => Or.inl ⟨ha, h1⟩) (fun h2 => Or.inr ⟨ha, h2⟩),
      fun h => h.elim (fun h1 => h1.1) (fun h2 => h2.1)⟩
  have hdisj : Disjoint (E.filter (fun a => a.1 ∈ V0)) (E.filter (fun a => a.2 ∈ V0)) := by
    rw [Finset.disjoint_left]; intro a h1 h2
    exact hcross a (Finset.mem_filter.mp h1).1
      ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  have hc1 : (E.filter (fun a => a.1 ∈ V0)).card = V0.card := by
    rw [card_eq_sum_dOut _ V0 (fun a ha => (Finset.mem_filter.mp ha).2)]
    have hpt : ∀ x ∈ V0, dOut (E.filter (fun a => a.1 ∈ V0)) x = 1 := fun x hx => by
      have hf : (E.filter (fun a => a.1 ∈ V0)).filter (fun a => a.1 = x) =
          E.filter (fun a => a.1 = x) := by
        ext a; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hx⟩, h.2⟩⟩
      unfold dOut; rw [hf]; exact (hdeg x hx).1
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one]
  have hc2 : (E.filter (fun a => a.2 ∈ V0)).card = V0.card := by
    rw [card_eq_sum_dIn _ V0 (fun a ha => (Finset.mem_filter.mp ha).2)]
    have hpt : ∀ x ∈ V0, dIn (E.filter (fun a => a.2 ∈ V0)) x = 1 := fun x hx => by
      have hf : (E.filter (fun a => a.2 ∈ V0)).filter (fun a => a.2 = x) =
          E.filter (fun a => a.2 = x) := by
        ext a; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hx⟩, h.2⟩⟩
      unfold dIn; rw [hf]; exact (hdeg x hx).2
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one]
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hdisj, hc1, hc2, two_mul]

lemma fullException_card {V : Type} [DecidableEq V] {V0 : Finset V} {E : Finset (V × V)}
    (hE : FullException V0 E) : E.card = 2 * V0.card :=
  card_eq_two_mul_V0 hE.incident hE.cross (fun x hx => ⟨hE.out_one x hx, hE.in_one x hx⟩)

/-- Style index of a vertex `v ∉ V0` in a 50-style partition (arbitrary `0` for `v ∈ V0`). -/
noncomputable def vStyle {V : Type} [DecidableEq V] {L m : ℕ}
    {Vc : Fin L → Finset V} (sty : StylePartition (m := m) (K := 50) Vc) (v : V) : Fin 50 := by
  classical
  exact if h : ∃ b : Fin 50, ∃ c : Fin L, v ∈ sty.style c b then Classical.choose h else 0

lemma mem_style_vStyle {V : Type} [DecidableEq V] {L m : ℕ}
    {V0 : Finset V} {Vc : Fin L → Finset V}
    (hV_cov : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i)
    (sty : StylePartition (m := m) (K := 50) Vc) {v : V} (hv : v ∉ V0) :
    ∃ c : Fin L, v ∈ sty.style c (vStyle sty v) := by
  classical
  have hex : ∃ b : Fin 50, ∃ c : Fin L, v ∈ sty.style c b := by
    rcases (hV_cov v).resolve_left hv with ⟨c, hvc⟩
    rw [← sty.cover c] at hvc
    rcases Finset.mem_biUnion.mp hvc with ⟨b, _, hvb⟩
    exact ⟨b, c, hvb⟩
  unfold vStyle
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma vStyle_eq_of_mem {V : Type} [DecidableEq V] {L m : ℕ}
    {Vc : Fin L → Finset V}
    (hVc_disj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (sty : StylePartition (m := m) (K := 50) Vc) {v : V} {c : Fin L} {b : Fin 50}
    (hv : v ∈ sty.style c b) : vStyle sty v = b := by
  classical
  have hex : ∃ b' : Fin 50, ∃ c' : Fin L, v ∈ sty.style c' b' := ⟨b, c, hv⟩
  unfold vStyle
  rw [dif_pos hex]
  obtain ⟨c', hc'⟩ := Classical.choose_spec hex
  have hcc : c' = c := by
    by_contra hne
    exact Finset.disjoint_left.mp (hVc_disj c' c hne) (sty.subset c' _ hc') (sty.subset c b hv)
  subst hcc
  by_contra hne
  exact Finset.disjoint_left.mp (sty.disj c' _ b hne) hc' hv

end Helpers

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb
