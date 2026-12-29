import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
import ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreAux

/-!
# Cluster-size counting in a superregular cyclic blow-up setup

Kühn–Osthus (arXiv:1202.6219), proof of Lemma 12.1 (small `τ`): the elementary
regularity-partition counting step.  In an `(ε, ≥ d)`-superregular cyclic blow-up setup
`(V0, Vc, R)` with `L` clusters of equal size `m` the clusters together with the exceptional
set `V0` partition the vertex set, whence `|V0| + L m = |V|`.  If in addition `L ≤ L1`,
`|V0| ≤ |V| / 2` and `8 L1^2 ≤ |V|`, then `L m ≥ |V| / 2 ≥ 4 L1^2 ≥ 4 L^2`, and cancelling
the positive factor `L` yields `4 L ≤ m`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Size

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux

/-- If `Vc 0, …, Vc (L-1)` are pairwise disjoint finite sets of size `m`, each disjoint from
`V0`, and every vertex lies in `V0` or in one of the `Vc i`, then
`|V0| + L * m = |V|`. -/
private lemma card_eq_card_add_mul {V : Type} [Fintype V] [DecidableEq V]
    {L m : ℕ} {V0 : Finset V} {Vc : Fin L → Finset V}
    (hcard : ∀ i : Fin L, (Vc i).card = m)
    (hdisj : ∀ i j : Fin L, i ≠ j → Disjoint (Vc i) (Vc j))
    (hV0 : ∀ i : Fin L, Disjoint V0 (Vc i))
    (hcover : ∀ v : V, v ∈ V0 ∨ ∃ i : Fin L, v ∈ Vc i) :
    V0.card + L * m = Fintype.card V := by
  classical
  -- the union of the clusters has cardinality `L * m`
  have hcardS : (Finset.univ.biUnion Vc).card = L * m := by
    rw [Finset.card_biUnion]
    · calc ∑ i : Fin L, (Vc i).card
          = ∑ i : Fin L, m := Finset.sum_congr rfl fun i _ => hcard i
      _ = L * m := by simp
    · intro i _ j _ hij
      exact hdisj i j hij
  -- `V0` misses the union of the clusters
  have hdisjV0 : Disjoint V0 (Finset.univ.biUnion Vc) := by
    rw [Finset.disjoint_biUnion_right]
    exact fun i _ => hV0 i
  -- `V0` together with the clusters covers everything
  have hcover' : V0 ∪ (Finset.univ.biUnion Vc) = Finset.univ := by
    ext v
    constructor
    · intro _
      exact Finset.mem_univ v
    · intro _
      rcases hcover v with h | ⟨i, hi⟩
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
  have h := congrArg Finset.card hcover'
  rw [Finset.card_union_of_disjoint hdisjV0, hcardS, Finset.card_univ] at h
  exact h

/-- **Count of clusters versus cluster size** in a superregular cyclic blow-up setup:
if `L ≤ L1`, `|V0| ≤ |V| / 2` and `8 L1^2 ≤ |V|`, then `4 L ≤ m`. -/
theorem blowup_cluster_size :
    ErdosFaberLovasz.Specs.Thm39AbsorbSmallTauCoreAux.BlowupClusterSizeStatement := by
  intro V _ _ α ν τ ε d L m hL D V0 Vc R hsetup L1 hL1 n hn hV0 h8
  classical
  obtain ⟨-, hcard, hdisj, hV0disj, -, hcover, -⟩ := hsetup
  -- the vertex partition count, in ℕ
  have hdecomp : V0.card + L * m = n := by
    rw [← hn]
    exact card_eq_card_add_mul hcard hdisj hV0disj hcover
  -- cast to ℝ
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL1R : ((L : ℕ) : ℝ) ≤ ((L1 : ℕ) : ℝ) := by exact_mod_cast hL1
  have hA : ((L : ℕ) : ℝ) * ((m : ℕ) : ℝ) = ((n : ℕ) : ℝ) - ((V0.card : ℕ) : ℝ) := by
    have h : (((V0.card + L * m : ℕ)) : ℝ) = ((n : ℕ) : ℝ) := by exact_mod_cast hdecomp
    push_cast at h
    linarith
  have hD : ((L : ℕ) : ℝ) * ((L : ℕ) : ℝ) ≤ ((L1 : ℕ) : ℝ) * ((L1 : ℕ) : ℝ) :=
    mul_le_mul hL1R hL1R (by positivity) (by positivity)
  have h8' : ((8 * L1 * L1 : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast h8
  push_cast at h8'
  -- `4 L^2 ≤ L m`
  have hprod : (4 : ℝ) * ((L : ℕ) : ℝ) * ((L : ℕ) : ℝ) ≤ ((L : ℕ) : ℝ) * ((m : ℕ) : ℝ) := by
    linarith
  -- cancel the positive factor `L`
  rcases le_or_lt (4 * (L : ℝ)) ((m : ℕ) : ℝ) with h | h
  · have h' : (((4 * L : ℕ)) : ℝ) ≤ ((m : ℕ) : ℝ) := by
      push_cast
      exact h
    exact_mod_cast h'
  · exact absurd (mul_lt_mul_of_pos_left h hLpos) (by linarith)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Size
