import ErdosFaberLovasz.Specs.Kahn46LargeAux
import ErdosFaberLovasz.Specs.Kahn46VuAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuDecomposition
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuColoring

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46VuGraph

open ErdosFaberLovasz.Specs.Kahn46LargeAux
open ErdosFaberLovasz.Specs.Kahn46VuAux
open ErdosFaberLovasz.Specs.Kahn46VuAux.Vu
open ErdosFaberLovasz.Impl.Thm61.Kahn46VuDecomposition
open ErdosFaberLovasz.Impl.Thm61.Kahn46VuColoring
open Finset

/-- Maximum pair codegree is characterized by the family of upper bounds. -/
theorem maxCodegree_le_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) :
    maxCodegree G ≤ t ↔ ∀ x y : V, x ≠ y → Fintype.card (G.commonNeighbors x y) ≤ t := by
  classical
  simp [maxCodegree, Finset.sup_le_iff, ne_comm]

/-- Assemble the two propositions of Section 3 into the additive bound. -/
theorem uniformBound_of_decomposition_and_coloring
    (hStructure : Revised.GraphDecompositionTheorem)
    (hColor : Revised.ColoringFromDecompositionTheorem) : UniformBound := by
  classical
  intro ε hε
  let e := min ε 1
  obtain ⟨a, b, R, M, ha, hb, hM, hS⟩ :=
    hStructure e (lt_min hε zero_lt_one) (min_le_right _ _)
  obtain ⟨η, hη, D₂, hD₂⟩ := hColor a b R M ha hb hM
  obtain ⟨D₁, hD₁⟩ := hS η hη
  refine ⟨max D₁ D₂, ?_⟩
  intro D hD V P _ G _ hdeg t ht L hL
  let k := ⌊(maxCodegree G : ℝ) + e * D⌋₊
  obtain ⟨hkl, hku, dec⟩ := hD₁ D ((le_max_left _ _).trans hD) V G hdeg
  have hcap : k ≤ ⌊(t : ℝ) + ε * D⌋₊ := by
    apply Nat.floor_mono
    exact add_le_add (Nat.cast_le.mpr ((maxCodegree_le_iff G t).mpr ht))
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg D))
  choose L' hsub hsize using fun v => Finset.exists_subset_card_eq (hcap.trans (hL v))
  obtain ⟨f, hf, hproper⟩ :=
    hD₂ D ((le_max_right _ _).trans hD) V P G hdeg k hkl hku dec L' hsize
  exact ⟨f, fun v => hsub v (hf v), hproper⟩

/-- The fixed-ratio statement follows by taking `t = ⌊ζD⌋`. -/
theorem fixedRatio_of_uniformBound (h : UniformBound) : FixedRatioBound := by
  intro ζ hζ ε hε
  obtain ⟨D₀, hD₀⟩ := h ε hε
  refine ⟨D₀, ?_⟩
  intro D hD V C _ G _ hdeg hcodeg L hL
  apply hD₀ D hD V C G hdeg ⌊ζ * D⌋₊
    (fun x y hxy => Nat.le_floor (hcodeg x y hxy)) L
  intro v
  apply le_trans _ (hL v)
  apply Nat.floor_mono
  rw [add_mul]
  exact add_le_add_right (Nat.floor_le (mul_nonneg hζ.le (Nat.cast_nonneg D))) _

/-- Vu's conjecture in the exact form required by the Kahn reduction. -/
theorem kahn46_vu_graph : Kahn46VuGraph := by
  intro ζ hζ ε hε
  obtain ⟨D₀, hD₀⟩ := fixedRatio_of_uniformBound
    (uniformBound_of_decomposition_and_coloring graph_decomposition coloring_from_decomposition)
    ζ hζ ε hε
  refine ⟨max 1 D₀, le_max_left _ _, ?_⟩
  intro D hD W C _ _ _ G _ hdeg hcodeg L hL
  obtain ⟨f, hf, hp⟩ := hD₀ D ((le_max_right _ _).trans hD) W C G hdeg hcodeg L hL
  exact ⟨f, hf, fun x y hxy => hp hxy⟩

end ErdosFaberLovasz.Impl.Thm61.Kahn46VuGraph
