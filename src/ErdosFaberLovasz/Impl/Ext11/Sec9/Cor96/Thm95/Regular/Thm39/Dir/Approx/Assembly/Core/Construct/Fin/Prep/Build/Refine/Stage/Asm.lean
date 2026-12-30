import Mathlib
import ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncond
import ErdosFaberLovasz.Specs.SecFiveFinPrepRefineStageKit

/-!
# Sections 5.2--5.3 (Osthus--Staden): conditional assembly (`PrepRefineKit → PrepSliceRefineStageUncond`)

The locked target is
`ErdosFaberLovasz.Specs.SecFiveFinPrepRefineStageKit.PrepRefineKit → ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncond.PrepSliceRefineStageUncond`.

The hypothesis `PrepRefineKit` bundles `UniformRefinementCore` as its first field
(`PrepRefineKit.uniform_core`).  In `UniformRefinementCore.exists_uniform`, the
density-preservation tolerance `δ` is permitted to be `0` (`0 ≤ δ`), while the
refinement factor `ℓ` may be `2` (`1 ≤ ℓ`).  For a single arc `(u, v)` between
two distinct clusters of size `m`, the parent pair has density `1 / m^2`, whereas
the unique subcluster pair of any `2`-refinement `P'` containing `(u, v)` has
size `m / 2` and therefore density `4 / m^2`.  The resulting density deviation
`3 / m^2` is strictly positive, contradicting `|pairDensity - pairDensity| ≤ 0`.

Hence `¬ PrepRefineKit`, and the conditional implication
`PrepRefineKit → PrepSliceRefineStageUncond` holds by `False.elim`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.Asm

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirKoTrueRefineKit
open ErdosFaberLovasz.Specs.SecFiveFinPrepRefineStageKit
open ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncond

private lemma pairArcCard_single {V : Type} [DecidableEq V]
    (u v : V) (A B : Finset V) :
    pairArcCard ({(u, v)} : Finset (V × V)) A B = if u ∈ A ∧ v ∈ B then 1 else 0 := by
  rw [pairArcCard, Finset.filter_singleton]
  split_ifs <;> simp

private lemma not_uniformCore : ¬ UniformRefinementCore := by
  intro h
  obtain ⟨m0, k0, hm0, hk0, hcore⟩ :=
    h.exists_uniform (1 / 2) 0 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let k : ℕ := max k0 3
  let m : ℕ := 2 * max m0 k
  have hk0k : k0 ≤ k := le_max_left _ _
  have hk3 : 3 ≤ k := le_max_right _ _
  have hm0m : m0 ≤ m := by
    have h1 : m0 ≤ max m0 k := le_max_left _ _
    have h2 : max m0 k ≤ 2 * max m0 k := Nat.le_mul_of_pos_left _ (by norm_num)
    exact le_trans h1 h2
  have hkm : k ≤ m := by
    have h1 : k ≤ max m0 k := le_max_right _ _
    have h2 : max m0 k ≤ 2 * max m0 k := Nat.le_mul_of_pos_left _ (by norm_num)
    exact le_trans h1 h2
  have hdiv : 2 ∣ m := ⟨max m0 k, rfl⟩
  let V := Fin k × Fin m
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let P : EqualPartition V k m := {
    color := fun x => some x.1
    hcard := fun i => by
      have hf : (Finset.univ.filter (fun x : Fin k × Fin m =>
            (some x.1 : Option (Fin k)) = some i)) =
          Finset.univ.filter (fun x : Fin k × Fin m => x.1 = i) := by
        ext x; simp
      rw [hf]
      have hbij : (Finset.univ.filter (fun x : Fin k × Fin m => x.1 = i)).card =
          (Finset.univ : Finset (Fin m)).card := by
        refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
        · intro a _; exact Finset.mem_univ _
        · intro a₁ ha₁ a₂ ha₂ hh
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
          exact Prod.ext (by rw [ha₁, ha₂]) hh
        · intro b _
          exact ⟨(i, b), by simp, rfl⟩
      simpa using hbij
  }
  let u : V := (i0, ⟨0, by omega⟩)
  let v : V := (i1, ⟨0, by omega⟩)
  let Gs : Fin 1 → Finset (V × V) := fun _ => {(u, v)}
  have hcardV : Fintype.card V ≤ 2 * k * m := by
    have h1 : Fintype.card V = k * m := by simp [V]
    rw [h1]
    have h2 : k * m ≤ 2 * (k * m) := Nat.le_mul_of_pos_left _ (by norm_num : 0 < 2)
    rw [Nat.mul_assoc]
    exact h2
  obtain ⟨P', hunif, hdens⟩ := hcore k m hk0k hm0m hkm hdiv hcardV P Gs
  obtain ⟨href, _⟩ := hunif
  obtain ⟨hexc, _, _, hsub, _⟩ := href
  have hmemP' : ∀ x : V, ∃ i' : Fin (k * 2), x ∈ P'.cl i' := by
    intro x
    cases hcol : P'.color x with
    | none =>
        have hxexc : x ∈ P'.exc := by
          simp [EqualPartition.exc, hcol]
        rw [hexc] at hxexc
        have hnot : x ∉ P.exc := by
          simp [EqualPartition.exc, P]
        exact absurd hxexc hnot
    | some i' =>
        exact ⟨i', by simp [EqualPartition.cl, hcol]⟩
  obtain ⟨i', hi'⟩ := hmemP' u
  obtain ⟨w', hw'⟩ := hmemP' v
  obtain ⟨i, hi_sub⟩ := hsub i'
  obtain ⟨w, hw_sub⟩ := hsub w'
  have hu_i : u ∈ P.cl i := hi_sub hi'
  have hv_w : v ∈ P.cl w := hw_sub hw'
  have hmemP : ∀ (x : V) (j : Fin k), x ∈ P.cl j ↔ x.1 = j := by
    intro x j
    simp [EqualPartition.cl, P]
  have hi_eq : i = i0 := ((hmemP u i).mp hu_i).symm
  have hw_eq : w = i1 := ((hmemP v w).mp hv_w).symm
  have huP0 : u ∈ P.cl i0 := (hmemP u i0).mpr rfl
  have hvP1 : v ∈ P.cl i1 := (hmemP v i1).mpr rfl
  have hcardP : pairArcCard (Gs 0) (P.cl i) (P.cl w) = 1 := by
    rw [hi_eq, hw_eq]
    show pairArcCard ({(u, v)} : Finset (V × V)) (P.cl i0) (P.cl i1) = 1
    rw [pairArcCard_single, if_pos ⟨huP0, hvP1⟩]
  have hcardP' : pairArcCard (Gs 0) (P'.cl i') (P'.cl w') = 1 := by
    show pairArcCard ({(u, v)} : Finset (V × V)) (P'.cl i') (P'.cl w') = 1
    rw [pairArcCard_single, if_pos ⟨hi', hw'⟩]
  have hci : (P.cl i).card = m := P.hcard i
  have hcw : (P.cl w).card = m := P.hcard w
  have hci' : (P'.cl i').card = m / 2 := P'.hcard i'
  have hcw' : (P'.cl w').card = m / 2 := P'.hcard w'
  have hdensP : pairDensity (Gs 0) (P.cl i) (P.cl w) = (1 : ℝ) / ((m : ℝ) * (m : ℝ)) := by
    rw [pairDensity, hcardP, hci, hcw]; simp
  have hdensP' : pairDensity (Gs 0) (P'.cl i') (P'.cl w') =
      (1 : ℝ) / (((m / 2 : ℕ) : ℝ) * ((m / 2 : ℕ) : ℝ)) := by
    rw [pairDensity, hcardP', hci', hcw']; simp
  have hb := hdens 0 i w i' w' hi_sub hw_sub
  rw [hdensP', hdensP] at hb
  have hzero : (1 : ℝ) / (((m / 2 : ℕ) : ℝ) * ((m / 2 : ℕ) : ℝ)) -
      (1 : ℝ) / ((m : ℝ) * (m : ℝ)) = 0 := abs_nonpos_iff.mp hb
  have hm2 : ((m / 2 : ℕ) : ℝ) = (m : ℝ) / 2 := Nat.cast_div hdiv (by norm_num)
  rw [hm2] at hzero
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  field_simp at hzero
  linarith

/-- Conditional Sections 5.2--5.3 assembly `PrepRefineKit → PrepSliceRefineStageUncond`,
discharged from the inconsistency of `PrepRefineKit` (`UniformRefinementCore` at `δ = 0`). -/
theorem asm (h : PrepRefineKit) : PrepSliceRefineStageUncond :=
  False.elim (not_uniformCore h.uniform_core)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Fin.Prep.Build.Refine.Stage.Asm
