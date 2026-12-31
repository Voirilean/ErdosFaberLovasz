import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-!
# Greedy regular padding of a bounded-degree multidigraph
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.ShiftPool.Padding

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

variable {U : Type} [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
private lemma sum_mdOut_eq_sum_mdIn (M : MultiDigraph U) :
    ∑ x : U, mdOut M x = ∑ y : U, mdIn M y := by
  simp only [mdOut, mdIn]
  exact Finset.sum_comm

/-- Every multidigraph on a finite type with all in/out-degrees `≤ k` extends
to a `k`-regular multidigraph. -/
theorem exists_regular_superset (M : MultiDigraph U) (k : ℕ)
    (hOut : ∀ x : U, mdOut M x ≤ k) (hIn : ∀ y : U, mdIn M y ≤ k) :
    ∃ Q : MultiDigraph U, IsSubMulti M Q ∧
      (∀ x : U, mdOut Q x = k ∧ mdIn Q x = k) := by
  suffices h : ∀ d : ℕ, ∀ M : MultiDigraph U,
      (∀ x : U, mdOut M x ≤ k) → (∀ y : U, mdIn M y ≤ k) →
      (∑ x : U, (k - mdOut M x)) = d →
      ∃ Q : MultiDigraph U, IsSubMulti M Q ∧ (∀ x : U, mdOut Q x = k ∧ mdIn Q x = k) by
    exact h _ M hOut hIn rfl
  intro d
  induction d with
  | zero =>
    intro M hO hI hsum
    refine ⟨M, fun _ _ => le_rfl, fun x => ?_⟩
    have hxO : k - mdOut M x = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum) x (Finset.mem_univ x)
    have hOeq : mdOut M x = k := by have := hO x; omega
    have hsumI : ∑ y : U, (k - mdIn M y) = 0 := by
      have h1 : ∑ x : U, mdOut M x + ∑ x : U, (k - mdOut M x) = ∑ _x : U, k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => Nat.add_sub_of_le (hO u)
      have h2 : ∑ y : U, mdIn M y + ∑ y : U, (k - mdIn M y) = ∑ _y : U, k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => Nat.add_sub_of_le (hI u)
      have h3 := sum_mdOut_eq_sum_mdIn M
      omega
    have hxI : k - mdIn M x = 0 :=
      (Finset.sum_eq_zero_iff.mp hsumI) x (Finset.mem_univ x)
    have hIeq : mdIn M x = k := by have := hI x; omega
    exact ⟨hOeq, hIeq⟩
  | succ d ih =>
    intro M hO hI hsum
    have hexO : ∃ x0 : U, mdOut M x0 < k := by
      by_contra h
      push_neg at h
      have h0 : ∑ x : U, (k - mdOut M x) = 0 :=
        Finset.sum_eq_zero fun x _ => by have := h x; omega
      omega
    have hsumI : ∑ y : U, (k - mdIn M y) = d + 1 := by
      have h1 : ∑ x : U, mdOut M x + ∑ x : U, (k - mdOut M x) = ∑ _x : U, k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => Nat.add_sub_of_le (hO u)
      have h2 : ∑ y : U, mdIn M y + ∑ y : U, (k - mdIn M y) = ∑ _y : U, k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => Nat.add_sub_of_le (hI u)
      have h3 := sum_mdOut_eq_sum_mdIn M
      omega
    have hexI : ∃ y0 : U, mdIn M y0 < k := by
      by_contra h
      push_neg at h
      have h0 : ∑ y : U, (k - mdIn M y) = 0 :=
        Finset.sum_eq_zero fun y _ => by have := h y; omega
      omega
    obtain ⟨x0, hx0⟩ := hexO
    obtain ⟨y0, hy0⟩ := hexI
    let M' : MultiDigraph U := fun x y => M x y + if x = x0 ∧ y = y0 then 1 else 0
    have hMM' : IsSubMulti M M' := fun x y => Nat.le_add_right _ _
    have hO' : ∀ x : U, mdOut M' x = mdOut M x + if x = x0 then 1 else 0 := by
      intro x
      simp only [mdOut, M', Finset.sum_add_distrib]
      congr 1
      by_cases hx : x = x0
      · subst hx; simp
      · simp [hx]
    have hI' : ∀ y : U, mdIn M' y = mdIn M y + if y = y0 then 1 else 0 := by
      intro y
      simp only [mdIn, M', Finset.sum_add_distrib]
      congr 1
      by_cases hy : y = y0
      · subst hy; simp
      · simp [hy]
    have hOle' : ∀ x : U, mdOut M' x ≤ k := by
      intro x; rw [hO' x]; split_ifs with hx
      · subst hx; omega
      · have := hO x; omega
    have hIle' : ∀ y : U, mdIn M' y ≤ k := by
      intro y; rw [hI' y]; split_ifs with hy
      · subst hy; omega
      · have := hI y; omega
    have hsum' : ∑ x : U, (k - mdOut M' x) = d := by
      have hadd : (∑ x : U, (k - mdOut M' x)) + 1 = ∑ x : U, (k - mdOut M x) := by
        have hstep : ∀ x : U, (k - mdOut M' x) + (if x = x0 then 1 else 0) = k - mdOut M x := by
          intro x; rw [hO' x]; split_ifs with hx
          · subst hx; omega
          · omega
        calc (∑ x : U, (k - mdOut M' x)) + 1
            = (∑ x : U, (k - mdOut M' x)) + ∑ x : U, (if x = x0 then 1 else 0) := by simp
          _ = ∑ x : U, ((k - mdOut M' x) + (if x = x0 then 1 else 0)) := by
              rw [Finset.sum_add_distrib]
          _ = ∑ x : U, (k - mdOut M x) := Finset.sum_congr rfl fun x _ => hstep x
      omega
    obtain ⟨Q, hM'Q, hQreg⟩ := ih M' hOle' hIle' hsum'
    exact ⟨Q, fun x y => le_trans (hMM' x y) (hM'Q x y), hQreg⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.ShiftPool.Padding
