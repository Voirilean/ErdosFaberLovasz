import ErdosFaberLovasz.Specs.Kahn46

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46Bridge

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Kahn46

/-- Direct reduction from `KahnListColouring` to `KahnThm46` by taking complements of
the forbidden colour lists inside `C`. -/
theorem kahn46_bridge (h : KahnListColouring) : KahnThm46 := by
  intro α hα r hr
  obtain ⟨D0, hD0, hcol⟩ := h (α / 2) (by linarith) r hr
  refine ⟨D0, hD0, ?_⟩
  intro D hD V _ _ H hlin hcard hdeg C hC forbid hsub hforbid
  have hlists : ∀ e : {e // e ∈ H},
      (1 + α / 2) * (D : ℝ) ≤ (((C \ forbid e).card : ℕ) : ℝ) := by
    intro e
    have hle : (forbid e).card ≤ C.card := Finset.card_le_card (hsub e)
    have hsdiff : ((C \ forbid e).card : ℝ) = (C.card : ℝ) - ((forbid e).card : ℝ) := by
      rw [Finset.card_sdiff (hsub e), Nat.cast_sub hle]
    have hfe := hforbid e
    linarith
  obtain ⟨φ, hmem, hprop⟩ := hcol D hD H hlin hcard hdeg (fun e => C \ forbid e) hlists
  refine ⟨φ, ?_, ?_, hprop⟩
  · intro e
    exact (Finset.mem_sdiff.mp (hmem e)).1
  · intro e
    exact (Finset.mem_sdiff.mp (hmem e)).2

end ErdosFaberLovasz.Impl.Thm61.Kahn46Bridge
