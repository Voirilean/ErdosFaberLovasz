import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux

/-!
# Helpers for `SliceStageTrue` (Sections 5.9--5.10)

Provides degree-sum identities and 1-factor decomposition extraction from
`Proposition43FixedStatement` for regular loopless digraphs.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Slice.Helpers

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma sum_filter_fst_eq (R : Finset (V × V)) (A : Finset V) :
    ∑ a : A, (R.filter (fun e => e.1 = (a : V))).card =
      (R.filter (fun e => e.1 ∈ A)).card := by
  classical
  rw [Finset.sum_coe_sort A (fun a => (R.filter (fun e => e.1 = a)).card)]
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨a, ha, heR, rfl⟩
      exact ⟨heR, ha⟩
    · rintro ⟨heR, heA⟩
      exact ⟨e.1, heA, heR, rfl⟩
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e hea heb
    simp only [Finset.mem_filter] at hea heb
    exact hab (hea.2.symm.trans heb.2)

omit [Fintype V] in
lemma sum_filter_snd_eq (R : Finset (V × V)) (B : Finset V) :
    ∑ b : B, (R.filter (fun e => e.2 = (b : V))).card =
      (R.filter (fun e => e.2 ∈ B)).card := by
  classical
  rw [Finset.sum_coe_sort B (fun b => (R.filter (fun e => e.2 = b)).card)]
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨b, hb, heR, rfl⟩
      exact ⟨heR, hb⟩
    · rintro ⟨heR, heB⟩
      exact ⟨e.2, heB, heR, rfl⟩
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e hea heb
    simp only [Finset.mem_filter] at hea heb
    exact hab (hea.2.symm.trans heb.2)

omit [Fintype V] in
lemma dOut_eq_filter_card (G : Finset (V × V)) (x : V) :
    dOut G x = (G.filter (fun a => a.1 = x)).card := by
  rfl

omit [Fintype V] in
lemma dIn_eq_filter_card (G : Finset (V × V)) (x : V) :
    dIn G x = (G.filter (fun a => a.2 = x)).card := by
  rfl

lemma mdOut_indicator (G : Finset (V × V)) (x : V) :
    mdOut (fun u v => if (u, v) ∈ G then 1 else 0) x = dOut G x := by
  unfold mdOut dOut
  rw [Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij (fun y _ => (x, y)) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨hy, trivial⟩
  · intro y₁ _ y₂ _ h
    exact (Prod.mk.inj h).2
  · rintro ⟨u, w⟩ ha
    simp only [Finset.mem_filter] at ha
    rcases ha with ⟨hG, rfl⟩
    exact ⟨w, by simpa using hG, rfl⟩

lemma mdIn_indicator (G : Finset (V × V)) (x : V) :
    mdIn (fun u v => if (u, v) ∈ G then 1 else 0) x = dIn G x := by
  unfold mdIn dIn
  rw [Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij (fun y _ => (y, x)) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨hy, trivial⟩
  · intro y₁ _ y₂ _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨u, w⟩ ha
    simp only [Finset.mem_filter] at ha
    rcases ha with ⟨hG, rfl⟩
    exact ⟨u, by simpa using hG, rfl⟩

lemma factor_decomp_of_regular (hP43 : Proposition43FixedStatement)
    (G : Finset (V × V)) (kap : ℕ)
    (hloop : IsLooplessDigraph G) (hreg : IsDigraphRegular G kap) :
    ∃ f : Fin kap → Finset (V × V),
      (∀ t, IsOneFactor (f t)) ∧
      (∀ t t', t ≠ t' → Disjoint (f t) (f t')) ∧
      (∀ a, a ∈ G ↔ ∃ t, a ∈ f t) := by
  classical
  let Q : MultiDigraph V := fun u v => if (u, v) ∈ G then 1 else 0
  have hQreg : ∀ x : V, mdOut Q x = kap ∧ mdIn Q x = kap := fun x => by
    rw [mdOut_indicator, mdIn_indicator]
    exact hreg x
  obtain ⟨F, hFfac, hFsum⟩ := hP43 Q kap hQreg
  let f : Fin kap → Finset (V × V) := fun t => Finset.univ.filter (fun a => F t a.1 a.2 = 1)
  have hF_le_one : ∀ (t : Fin kap) (u v : V), F t u v ≤ 1 := fun t u v => by
    have hle := (hFfac t).1 u v
    dsimp only [Q] at hle
    split_ifs at hle <;> omega
  have hf_sub : ∀ t : Fin kap, f t ⊆ G := by
    intro t a ha
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hle := (hFfac t).1 a.1 a.2
    dsimp only [Q] at hle
    by_contra hnot
    rw [if_neg hnot] at hle
    omega
  refine ⟨f, ?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_⟩
    · intro x
      have hFt := (hFfac t).2 x
      have hF_eq_ind : ∀ u v, F t u v = if (u, v) ∈ f t then 1 else 0 := by
        intro u v
        have hle := hF_le_one t u v
        simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h
        · exact h
        · omega
      have hout : mdOut (F t) x = dOut (f t) x := by
        rw [← mdOut_indicator (f t) x]
        unfold mdOut
        exact Finset.sum_congr rfl (fun y _ => hF_eq_ind x y)
      have hin : mdIn (F t) x = dIn (f t) x := by
        rw [← mdIn_indicator (f t) x]
        unfold mdIn
        exact Finset.sum_congr rfl (fun y _ => hF_eq_ind y x)
      exact ⟨hout.symm.trans hFt.1, hin.symm.trans hFt.2⟩
    · intro a ha
      exact hloop a (hf_sub t ha)
  · intro t t' htt'
    rw [Finset.disjoint_left]
    intro a hat hat'
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hat hat'
    have hsum_le : F t a.1 a.2 + F t' a.1 a.2 ≤ ∑ i : Fin kap, F i a.1 a.2 := by
      have hsub : ({t, t'} : Finset (Fin kap)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset (f := fun i : Fin kap => F i a.1 a.2) hsub
      simpa [Finset.sum_pair htt'] using this
    have hQ_le : Q a.1 a.2 ≤ 1 := by
      dsimp only [Q]
      split_ifs <;> omega
    have hsum_eq := hFsum a.1 a.2
    omega
  · intro a
    constructor
    · intro haG
      have hsum1 : ∑ t : Fin kap, F t a.1 a.2 = 1 := by
        have := hFsum a.1 a.2
        dsimp only [Q] at this
        rw [if_pos haG] at this
        exact this.symm
      by_contra hall
      push_neg at hall
      have hzero : ∀ t : Fin kap, F t a.1 a.2 = 0 := fun t => by
        have hle := hF_le_one t a.1 a.2
        have hne : F t a.1 a.2 ≠ 1 := by
          intro h1
          exact hall t (by simp [f, h1])
        omega
      have : ∑ t : Fin kap, F t a.1 a.2 = 0 := Finset.sum_eq_zero (fun t _ => hzero t)
      omega
    · rintro ⟨t, hat⟩
      exact hf_sub t hat

end Helpers

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Slice.Helpers
