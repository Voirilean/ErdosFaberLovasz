import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11Cases
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Main
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Main
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeB.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec11.Main

open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Sec11Cases

private theorem real_step {P Q R : ℝ → Prop}
    (hP : ∃ x0 : ℝ, 0 < x0 ∧ x0 ≤ 1 ∧ ∀ x, 0 < x → x ≤ x0 → P x)
    (hQ : ∃ y0 : ℝ, 0 < y0 ∧ y0 ≤ 1 ∧ ∀ x, 0 < x → x ≤ y0 → Q x)
    (hR : ∀ x, P x → Q x → R x) :
    ∃ z0 : ℝ, 0 < z0 ∧ z0 ≤ 1 ∧ ∀ x, 0 < x → x ≤ z0 → R x := by
  rcases hP with ⟨x0, hx0, hx1, hP⟩
  rcases hQ with ⟨y0, hy0, hy1, hQ⟩
  refine ⟨min x0 y0, lt_min hx0 hy0, le_trans (min_le_left _ _) hx1, fun x hx hle => ?_⟩
  exact hR x (hP x hx (le_trans hle (min_le_left _ _))) (hQ x hx (le_trans hle (min_le_right _ _)))

private theorem nat_step {P Q R : ℕ → Prop}
    (hP : ∃ x0 : ℕ, 1 ≤ x0 ∧ ∀ x, x0 ≤ x → P x)
    (hQ : ∃ y0 : ℕ, 1 ≤ y0 ∧ ∀ x, y0 ≤ x → Q x)
    (hR : ∀ x, P x → Q x → R x) :
    ∃ z0 : ℕ, 1 ≤ z0 ∧ ∀ x, z0 ≤ x → R x := by
  rcases hP with ⟨x0, hx1, hP⟩
  rcases hQ with ⟨y0, hy1, hQ⟩
  refine ⟨max x0 y0, le_trans hx1 (le_max_left _ _), fun x hle => ?_⟩
  exact hR x (hP x (le_trans (le_max_left _ _) hle)) (hQ x (le_trans (le_max_right _ _) hle))

private theorem chain_combine {P Q R : EFLParams → ℕ → Prop}
    (hP : Chain P) (hQ : Chain Q) (hR : ∀ p n, P p n → Q p n → R p n) : Chain R := by
  intro ε2 hε2 hε2'
  refine real_step (hP ε2 hε2 hε2') (hQ ε2 hε2 hε2') (fun ρ2 hP1 hQ1 => ?_)
  refine real_step hP1 hQ1 (fun γ2 hP2 hQ2 => ?_)
  refine real_step hP2 hQ2 (fun δ hP3 hQ3 => ?_)
  refine real_step hP3 hQ3 (fun σ hP4 hQ4 => ?_)
  refine real_step hP4 hQ4 (fun ρ1 hP5 hQ5 => ?_)
  refine real_step hP5 hQ5 (fun ε1 hP6 hQ6 => ?_)
  refine real_step hP6 hQ6 (fun γ1 hP7 hQ7 => ?_)
  refine real_step hP7 hQ7 (fun κ hP8 hQ8 => ?_)
  refine real_step hP8 hQ8 (fun β hP9 hQ9 => ?_)
  refine nat_step hP9 hQ9 (fun r1 hP10 hQ10 => ?_)
  refine real_step hP10 hQ10 (fun ξ hP11 hQ11 => ?_)
  refine nat_step hP11 hQ11 (fun r0 hP12 hQ12 => ?_)
  refine nat_step hP12 hQ12 (fun n hP13 hQ13 => ?_)
  exact hR ⟨r0, r1, ξ, β, κ, γ1, ε1, ρ1, σ, δ, γ2, ρ2, ε2⟩ n hP13 hQ13

theorem sec11
    (h7 : Sec7Bundle) (h8 : Sec8Bundle) (h9 : Sec9Bundle) (h10 : Sec10Bundle) :
    Chain P11 := by
  have hA1 : Chain P11TypeA1 :=
    ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Main.sec11_a1 h7 h8 h9 h10
  have hA2 : Chain P11TypeA2 :=
    ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Main.sec11_a2 h7 h8 h9 h10
  have hB : Chain P11TypeB :=
    ErdosFaberLovasz.Impl.Ext11.Sec11.TypeB.Main.sec11_b h7 h8 h9 h10
  have hA : Chain (fun p n => P11TypeA1 p n ∧ P11TypeA2 p n) :=
    chain_combine hA1 hA2 (fun _ _ h1 h2 => ⟨h1, h2⟩)
  refine chain_combine hA hB (fun p n ⟨h1, h2⟩ h3 => ?_)
  intro hcard H hlin hge φ hAB
  rcases hAB with hTA | hTB
  · by_cases hfull : IsFull p.ρ1 p.ε1 H
    · exact h2 hcard H hlin hge φ hTA hfull
    · exact h1 hcard H hlin hge φ hTA hfull
  · exact h3 hcard H hlin hge φ hTB

end ErdosFaberLovasz.Impl.Ext11.Sec11.Main
