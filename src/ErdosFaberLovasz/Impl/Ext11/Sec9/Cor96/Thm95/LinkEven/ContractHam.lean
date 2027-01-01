import Mathlib
import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven.Basic
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven.Induced
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven.ContractDigraph

/-!
# Uncontracting a directed Hamilton cycle into an undirected Hamilton path
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Thm39Orientation

/-- Uncontract a directed Hamilton cycle of `contractedDigraph (inducedGraph G R) a' b'`
into an undirected Hamilton path in `G` spanning `R` from `a` to `b`. -/
lemma hamilton_path_of_contracted_cycle {V : Type} [Fintype V] [DecidableEq V]
    {G : Finset (Finset V)} {R : Finset V} {a b : V}
    (haR : a ∈ R) (hbR : b ∈ R) (hab : a ≠ b)
    {C : Finset ({x : {v : V // v ∈ R} // x ≠ ⟨b, hbR⟩} × {x : {v : V // v ∈ R} // x ≠ ⟨b, hbR⟩})}
    (hC : IsDirHamiltonCycle (contractedDigraph (inducedGraph G R) ⟨a, haR⟩ ⟨b, hbR⟩) C) :
    ∃ P : Finset (Finset V),
      P ⊆ G ∧ (∀ e ∈ P, e ⊆ R) ∧ HasProperEdgeColoring P 2 ∧
      ∀ v : V, finsetDeg P v =
        if v ∈ R then (if v = a ∨ v = b then 1 else 2) else 0 := by
  classical
  let W := {v : V // v ∈ R}
  let a' : W := ⟨a, haR⟩
  let b' : W := ⟨b, hbR⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  let W' := {x : W // x ≠ b'}
  let m : ℕ := Fintype.card W'
  rcases hC with ⟨hm3, hCD, f, hCeq⟩
  have hm_pos : 0 < m := by dsimp only [m, W', W, b']; omega
  let a'' : W' := ⟨a', hab'⟩
  let i0 : Fin m := f.symm a''
  let rot : Fin m → Fin m := fun i => ⟨(i.val + i0.val) % m, Nat.mod_lt _ hm_pos⟩
  have hrot_inj : Function.Injective rot := by
    intro i j hij
    have hval : (i.val + i0.val) % m = (j.val + i0.val) % m := congrArg Fin.val hij
    have hi := i.isLt; have hj := j.isLt; have hi0 := i0.isLt
    by_cases h1 : i.val + i0.val < m <;> by_cases h2 : j.val + i0.val < m
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt h1] at hval
      have : (j.val + i0.val) % m = j.val + i0.val - m := by
        rw [Nat.mod_eq_sub_mod (by omega : m ≤ j.val + i0.val),
          Nat.mod_eq_of_lt (by omega : j.val + i0.val - m < m)]
      rw [this] at hval; omega
    · rw [Nat.mod_eq_of_lt h2] at hval
      have : (i.val + i0.val) % m = i.val + i0.val - m := by
        rw [Nat.mod_eq_sub_mod (by omega : m ≤ i.val + i0.val),
          Nat.mod_eq_of_lt (by omega : i.val + i0.val - m < m)]
      rw [this] at hval; omega
    · have h1' : (i.val + i0.val) % m = i.val + i0.val - m := by
        rw [Nat.mod_eq_sub_mod (by omega : m ≤ i.val + i0.val),
          Nat.mod_eq_of_lt (by omega : i.val + i0.val - m < m)]
      have h2' : (j.val + i0.val) % m = j.val + i0.val - m := by
        rw [Nat.mod_eq_sub_mod (by omega : m ≤ j.val + i0.val),
          Nat.mod_eq_of_lt (by omega : j.val + i0.val - m < m)]
      rw [h1', h2'] at hval; exact Fin.ext (by omega)
  let g : Fin (m + 1) → V := fun i =>
    if h : i.val < m then (f (rot ⟨i.val, h⟩)).1.1 else b
  have hg_cast : ∀ k : Fin m, g k.castSucc = (f (rot k)).1.1 := fun k => dif_pos k.isLt
  have hg0 : g 0 = a := by
    have h0eq : (0 : Fin (m + 1)) = (⟨0, hm_pos⟩ : Fin m).castSucc := rfl
    rw [h0eq, hg_cast]
    have : rot ⟨0, hm_pos⟩ = i0 := Fin.ext (by dsimp [rot]; rw [zero_add, Nat.mod_eq_of_lt i0.isLt])
    rw [this]; exact congrArg (fun x : W' => x.1.1) (f.apply_symm_apply a'')
  have hgm : g (Fin.last m) = b := by simp [g]
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [g, hi, hj, ↓reduceDIte] at hij
      have heq_fin : (⟨i.val, hi⟩ : Fin m) = ⟨j.val, hj⟩ :=
        hrot_inj (f.injective (Subtype.ext (Subtype.ext hij)))
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq_fin)
    · simp only [g, hi, hj, ↓reduceDIte] at hij
      exact absurd (Subtype.ext hij) (f (rot ⟨i.val, hi⟩)).2
    · simp only [g, hi, hj, ↓reduceDIte] at hij
      exact absurd (Subtype.ext hij.symm) (f (rot ⟨j.val, hj⟩)).2
    · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  have hg_mem_R : ∀ i : Fin (m + 1), g i ∈ R := by
    intro i; by_cases hi : i.val < m
    · simp only [g, hi, ↓reduceDIte]; exact (f (rot ⟨i.val, hi⟩)).1.2
    · simp only [g, hi, ↓reduceDIte]; exact hbR
  have hg_surj_R : ∀ v ∈ R, ∃ i : Fin (m + 1), g i = v := by
    intro v hv
    by_cases hvb : v = b
    · exact ⟨Fin.last m, by rw [hgm, hvb]⟩
    · let v'' : W' := ⟨⟨v, hv⟩, fun h => hvb (congrArg Subtype.val h)⟩
      let k : Fin m := f.symm v''
      let idx : Fin m := ⟨(k.val + m - i0.val) % m, Nat.mod_lt _ hm_pos⟩
      refine ⟨idx.castSucc, ?_⟩
      rw [hg_cast]
      have hrot_idx : rot idx = k := by
        apply Fin.ext; have hk := k.isLt; have hi0 := i0.isLt; dsimp [rot, idx]
        by_cases hki : i0.val ≤ k.val
        · rw [show k.val + m - i0.val = m + (k.val - i0.val) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : k.val - i0.val < m),
            show k.val - i0.val + i0.val = k.val by omega, Nat.mod_eq_of_lt hk]
        · rw [Nat.mod_eq_of_lt (by omega : k.val + m - i0.val < m),
            show k.val + m - i0.val + i0.val = m + k.val by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt hk]
      rw [hrot_idx]; exact congrArg (fun x : W' => x.1.1) (f.apply_symm_apply v'')
  refine ⟨pathEdges g, ?_, ?_, pathEdges_two_coloring hg_inj, ?_⟩
  · apply pathEdges_subset
    intro i
    let r : Fin m := rot i
    have harc : (f r, f ⟨(r.val + 1) % m, Nat.mod_lt _ hm_pos⟩) ∈
        contractedDigraph (inducedGraph G R) a' b' :=
      hCD (hCeq ▸ Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
    have harc' := (Finset.mem_filter.mp harc).2
    have hsucc_eq : (⟨(r.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
        rot ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩ := by
      apply Fin.ext; dsimp [r, rot]
      rw [Nat.mod_add_mod, show i.val + i0.val + 1 = i.val + 1 + i0.val by omega,
        ← Nat.mod_add_mod (i.val + 1)]
    by_cases hlast : i.val + 1 < m
    · have hg1 : g i.castSucc = (f r).1.1 := hg_cast i
      have hg2 : g i.succ = (f ⟨(r.val + 1) % m, Nat.mod_lt _ hm_pos⟩).1.1 := by
        have h1 : g i.succ = (f (rot ⟨i.val + 1, hlast⟩)).1.1 := dif_pos hlast
        have harg : (⟨i.val + 1, hlast⟩ : Fin m) = ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hlast).symm
        rw [h1, harg, ← hsucc_eq]
      rw [hg1, hg2]
      have hne_a : (f ⟨(r.val + 1) % m, Nat.mod_lt _ hm_pos⟩).1 ≠ a' := by
        intro heq
        have hidx_eq : (⟨(r.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = i0 := by
          apply f.injective; rw [f.apply_symm_apply]; exact Subtype.ext heq
        rw [hsucc_eq] at hidx_eq
        have h0eq : rot ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩ = rot ⟨0, hm_pos⟩ := by
          rw [hidx_eq]; apply Fin.ext; simp [rot, Nat.mod_eq_of_lt i0.isLt]
        have := congrArg Fin.val (hrot_inj h0eq)
        simp [Nat.mod_eq_of_lt hlast] at this
      simp only [hne_a, ↓reduceIte] at harc'
      exact mem_inducedGraph_pair.mp harc'.2
    · have hi_last : i.val + 1 = m := by have := i.isLt; omega
      have hg1 : g i.castSucc = (f r).1.1 := hg_cast i
      have hg2 : g i.succ = b := dif_neg hlast
      rw [hg1, hg2]
      have heq_a : (f ⟨(r.val + 1) % m, Nat.mod_lt _ hm_pos⟩).1 = a' := by
        rw [hsucc_eq]
        have hrot0 : rot ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩ = i0 := by
          apply Fin.ext; dsimp [rot]; rw [hi_last, Nat.mod_self, zero_add, Nat.mod_eq_of_lt i0.isLt]
        rw [hrot0]; exact congrArg Subtype.val (f.apply_symm_apply a'')
      simp only [heq_a, ↓reduceIte] at harc'
      exact mem_inducedGraph_pair.mp harc'.2
  · intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl; exact hg_mem_R i.castSucc; exact hg_mem_R i.succ
  · intro v
    rw [pathEdges_deg (by omega : 1 ≤ m) hg_inj v, hg0, hgm]
    have hiff : (∃ j : Fin (m + 1), g j = v) ↔ v ∈ R :=
      ⟨fun ⟨j, hj⟩ => hj ▸ hg_mem_R j, hg_surj_R v⟩
    by_cases hv : v ∈ R
    · simp [hiff.mpr hv, hv]
    · simp [mt hiff.mp hv, hv]

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven
