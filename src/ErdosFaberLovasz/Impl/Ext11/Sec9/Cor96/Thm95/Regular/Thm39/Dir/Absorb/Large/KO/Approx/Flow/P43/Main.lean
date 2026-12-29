import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Flow.P43

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux

private lemma exists_oneFactor_of_regular_succ {V : Type} [Fintype V] [DecidableEq V]
    (Q : MultiDigraph V) (r : ℕ)
    (hreg : ∀ x : V, mdOut Q x = r + 1 ∧ mdIn Q x = r + 1) :
    ∃ F0 : MultiDigraph V, IsMultiOneFactor F0 Q := by
  let N : V → Finset V := fun x => Finset.univ.filter (fun y => 0 < Q x y)
  have hHall : ∀ s : Finset V, s.card ≤ (s.biUnion N).card := by
    intro s
    set T := s.biUnion N
    have hmul : (r + 1) * s.card ≤ (r + 1) * T.card := by
      have hL : (r + 1) * s.card = ∑ x ∈ s, ∑ y ∈ T, Q x y := by
        calc (r + 1) * s.card
            = ∑ _x ∈ s, (r + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ x ∈ s, mdOut Q x := by
              refine Finset.sum_congr rfl fun x _ => (hreg x).1.symm
          _ = ∑ x ∈ s, ∑ y : V, Q x y := rfl
          _ = ∑ x ∈ s, ∑ y ∈ T, Q x y := by
              refine Finset.sum_congr rfl fun x hx => ?_
              symm
              refine Finset.sum_subset (Finset.subset_univ T) fun y _ hyT => ?_
              by_contra hpos
              have hlt : 0 < Q x y := Nat.pos_of_ne_zero hpos
              have hyN : y ∈ N x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
              exact hyT (Finset.mem_biUnion.mpr ⟨x, hx, hyN⟩)
      have hR : ∑ x ∈ s, ∑ y ∈ T, Q x y ≤ (r + 1) * T.card := by
        rw [Finset.sum_comm]
        calc ∑ y ∈ T, ∑ x ∈ s, Q x y
            ≤ ∑ y ∈ T, mdIn Q y := by
              refine Finset.sum_le_sum fun y _ => ?_
              exact Finset.sum_le_univ_sum_of_nonneg fun x => Nat.zero_le _
          _ = ∑ _y ∈ T, (r + 1) := by
              refine Finset.sum_congr rfl fun y _ => (hreg y).2
          _ = (r + 1) * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos r)
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hHall
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  refine ⟨fun x y => if f x = y then 1 else 0, ?_, ?_⟩
  · intro x y
    dsimp only
    split_ifs with h
    · subst h
      have hpos : 0 < Q x (f x) := (Finset.mem_filter.mp (hf_mem x)).2
      exact hpos
    · exact Nat.zero_le _
  · intro x
    constructor
    · simp [mdOut]
    · obtain ⟨x0, hx0⟩ := hf_bij.2 x
      have hsum : mdIn (fun a b => if f a = b then 1 else 0) x =
          ∑ a ∈ Finset.univ, if a = x0 then 1 else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hax : a = x0
        · subst hax; simp [hx0]
        · have hne : f a ≠ x := fun h => hax (hf_inj (h.trans hx0.symm))
          simp [hax, hne]
      rw [hsum]
      simp

private lemma prop43_aux {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (r : ℕ) (Q : MultiDigraph V),
      (∀ x : V, mdOut Q x = r ∧ mdIn Q x = r) →
      ∃ F : Fin r → MultiDigraph V,
        (∀ i, IsMultiOneFactor (F i) Q) ∧
        (∀ x y : V, Q x y = ∑ i : Fin r, F i x y) := by
  intro r
  induction r with
  | zero =>
    intro Q hreg
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun x y => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h0 : ∑ z : V, Q x z = 0 := (hreg x).1
    exact (Finset.sum_eq_zero_iff.mp h0) y (Finset.mem_univ y)
  | succ r ih =>
    intro Q hreg
    obtain ⟨F0, hF0_sub, hF0_reg⟩ := exists_oneFactor_of_regular_succ Q r hreg
    let Q' : MultiDigraph V := fun x y => Q x y - F0 x y
    have hadd : ∀ x y : V, F0 x y + Q' x y = Q x y := fun x y =>
      Nat.add_sub_of_le (hF0_sub x y)
    have hQ'_sub : IsSubMulti Q' Q := fun x y => Nat.sub_le _ _
    have hQ'_reg : ∀ x : V, mdOut Q' x = r ∧ mdIn Q' x = r := by
      intro x
      constructor
      · have hsum : mdOut F0 x + mdOut Q' x = mdOut Q x := by
          simp only [mdOut, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => hadd x y
        have h1 := (hF0_reg x).1
        have h2 := (hreg x).1
        omega
      · have hsum : mdIn F0 x + mdIn Q' x = mdIn Q x := by
          simp only [mdIn, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => hadd y x
        have h1 := (hF0_reg x).2
        have h2 := (hreg x).2
        omega
    obtain ⟨F', hF'_fac, hF'_sum⟩ := ih Q' hQ'_reg
    refine ⟨Fin.cons F0 F', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨hF0_sub, hF0_reg⟩
      · intro j
        refine ⟨fun x y => le_trans ((hF'_fac j).1 x y) (hQ'_sub x y), (hF'_fac j).2⟩
    · intro x y
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hF'_sum x y, hadd x y]

theorem prop43_fixed : Proposition43FixedStatement := by
  intro V _ _ Q r hreg
  exact prop43_aux r Q hreg

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Flow.P43
