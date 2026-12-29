import Mathlib
import ErdosFaberLovasz.Specs.Kahn46Aux
import ErdosFaberLovasz.Specs.Kahn46LargeAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuGraph
import ErdosFaberLovasz.Impl.Thm61.Kahn46LineGraph

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46LargeDegree

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Kahn46Aux
open ErdosFaberLovasz.Specs.Kahn46LargeAux

private theorem reduce_kahn46_large (hvu : Kahn46VuGraph) (hline : Kahn46LineGraphBounds) :
    Kahn46LargeDegree := by
  intro alpha halpha r hr
  -- Vu parameters
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (r : ℝ) + 1 := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; positivity
  obtain ⟨DV0, hDV0pos, hVu⟩ :=
    hvu (1 / R) (by positivity) (alpha / (2 * R)) (by positivity)
  -- threshold for d
  obtain ⟨d0, hd0def⟩ : ∃ d0 : ℕ,
      d0 = max DV0 (Nat.ceil (2 * R ^ 2 / alpha + R ^ 2)) + 1 := ⟨_, rfl⟩
  have hd0pos : 1 ≤ d0 := by rw [hd0def]; omega
  refine ⟨d0, hd0pos, ?_⟩
  intro d hd V _ _ H hlin hcard hmax lists hlists
  -- threshold facts
  have hdVD : DV0 ≤ d := by
    have : DV0 ≤ max DV0 (Nat.ceil (2 * R ^ 2 / alpha + R ^ 2)) := le_max_left _ _
    rw [hd0def] at hd
    omega
  have hdbig : 2 * R ^ 2 / alpha + R ^ 2 ≤ (d : ℝ) := by
    have hceil : 2 * R ^ 2 / alpha + R ^ 2 ≤
        (Nat.ceil (2 * R ^ 2 / alpha + R ^ 2) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (2 * R ^ 2 / alpha + R ^ 2) : ℕ) ≤ d := by
      have := le_max_right DV0 (Nat.ceil (2 * R ^ 2 / alpha + R ^ 2))
      rw [hd0def] at hd
      omega
    have hle' : (Nat.ceil (2 * R ^ 2 / alpha + R ^ 2) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast hle
    linarith
  -- degree bound D
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = (r + 1) * d + (r + 1) ^ 3 := ⟨_, rfl⟩
  have hDval : (D : ℝ) = R * (d : ℝ) + R ^ 3 := by
    rw [hDdef, hRdef]
    push_cast
    ring
  have hDV0D : DV0 ≤ D := by
    have h1 : d ≤ (r + 1) * d := Nat.le_mul_of_pos_left d (by omega)
    have h2 : d ≤ D := by rw [hDdef]; exact le_trans h1 (Nat.le_add_right _ _)
    omega
  -- degree bound for the line graph
  have hdeg : ∀ e : {e // e ∈ H}, (hyperLineGraph H).degree e ≤ D := by
    intro e
    have h1 := (hline H hlin r hcard d hmax).1 e
    have hru : (r : ℝ) ≤ R := by
      rw [hRdef]; push_cast; linarith
    have h2 : (r : ℝ) * (d : ℝ) ≤ R * (d : ℝ) :=
      mul_le_mul_of_nonneg_right hru (Nat.cast_nonneg d)
    have h3 : ((hyperLineGraph H).degree e : ℝ) ≤ (r : ℝ) * (d : ℝ) := by
      exact_mod_cast h1
    have h4 : R * (d : ℝ) ≤ (D : ℝ) := by
      rw [hDval]; linarith [pow_pos hR 3]
    exact_mod_cast le_trans (le_trans h3 h2) h4
  -- codegree bound for the line graph
  have hcod : ∀ x y : {e // e ∈ H}, x ≠ y →
      (Fintype.card ((hyperLineGraph H).commonNeighbors x y) : ℝ) ≤ (1 / R) * (D : ℝ) := by
    intro x y hxy
    have h1 := (hline H hlin r hcard d hmax).2 x y hxy
    have h2 : (d : ℝ) + (r : ℝ) ^ 2 ≤ (1 / R) * (D : ℝ) := by
      have hrr : (r : ℝ) ^ 2 ≤ R ^ 2 := by
        rw [hRdef]
        have h0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        nlinarith
      have hRne : R ≠ 0 := ne_of_gt hR
      have hsame : (1 / R) * (R * (d : ℝ) + R ^ 3) = (d : ℝ) + R ^ 2 := by
        field_simp
        ring
      rw [hDval, hsame]
      linarith
    calc (Fintype.card ((hyperLineGraph H).commonNeighbors x y) : ℝ)
        ≤ (d : ℝ) + (r : ℝ) ^ 2 := h1
      _ ≤ (1 / R) * (D : ℝ) := h2
  -- list sizes
  have hlist : ∀ e : {e // e ∈ H},
      ⌊(1 / R + alpha / (2 * R)) * (D : ℝ)⌋₊ ≤ (lists e).card := by
    intro e
    have harith : (1 / R + alpha / (2 * R)) * (D : ℝ) ≤ (1 + alpha) * (d : ℝ) := by
      have hRne : R ≠ 0 := ne_of_gt hR
      have hαd' : alpha * (2 * R ^ 2 / alpha + R ^ 2) = 2 * R ^ 2 + alpha * R ^ 2 := by
        field_simp
        ring
      have hmain : 2 * R ^ 2 + alpha * R ^ 2 ≤ alpha * (d : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hdbig halpha.le
        rwa [hαd'] at h
      have key : (1 / R + alpha / (2 * R)) * (R * (d : ℝ) + R ^ 3)
          = (d : ℝ) + R ^ 2 + (alpha * (d : ℝ)) / 2 + (alpha * R ^ 2) / 2 := by
        field_simp
        ring
      have hhalf : R ^ 2 + alpha * R ^ 2 / 2 ≤ alpha * (d : ℝ) / 2 := by
        linarith only [hmain]
      have hexp : (1 + alpha) * (d : ℝ) = (d : ℝ) + alpha * (d : ℝ) := by ring
      rw [hDval, key, hexp]
      linarith only [hhalf]
    have hfloor1 : ⌊(1 / R + alpha / (2 * R)) * (D : ℝ)⌋₊ ≤ ⌊(1 + alpha) * (d : ℝ)⌋₊ :=
      Nat.floor_le_floor harith
    have hfloor2 : ⌊(1 + alpha) * (d : ℝ)⌋₊ ≤ (lists e).card := by
      have h0 : 0 ≤ (1 + alpha) * (d : ℝ) := by positivity
      have hlt : (1 + alpha) * (d : ℝ) < (((lists e).card + 1 : ℕ) : ℝ) := by
        have := hlists e
        push_cast
        linarith
      have hltfloor : ⌊(1 + alpha) * (d : ℝ)⌋₊ < (lists e).card + 1 :=
        (Nat.floor_lt h0).mpr hlt
      omega
    exact le_trans hfloor1 hfloor2
  -- apply Vu's theorem to the line graph
  obtain ⟨f, hfmem, hfproper⟩ :=
    hVu D hDV0D (W := {e // e ∈ H}) (C := ℕ) (G := hyperLineGraph H) hdeg hcod lists hlist
  refine ⟨f, hfmem, ?_⟩
  intro e g heg hne
  exact hfproper e g ((hyperLineGraph_adj).mpr ⟨heg, Finset.nonempty_iff_ne_empty.mpr hne⟩)


/-- Kahn's asymptotic list edge-colouring theorem at exact maximum degree, deduced from
Vu's conjecture (`Kahn46VuGraph`) applied to the line graph of `H`, together with the
line-graph degree and codegree bounds (`Kahn46LineGraphBounds`). -/
theorem kahn46_large : Kahn46LargeDegree :=
  reduce_kahn46_large
    ErdosFaberLovasz.Impl.Thm61.Kahn46VuGraph.kahn46_vu_graph
    ErdosFaberLovasz.Impl.Thm61.Kahn46LineGraph.kahn46_line_graph_bounds

end ErdosFaberLovasz.Impl.Thm61.Kahn46LargeDegree
