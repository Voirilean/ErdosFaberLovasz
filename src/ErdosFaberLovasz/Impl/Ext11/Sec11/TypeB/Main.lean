import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11Cases
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeB.Prelims
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeB.Steps

namespace ErdosFaberLovasz.Impl.Ext11.Sec11.TypeB.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Sec11Cases
open ErdosFaberLovasz.Impl.Ext11.Sec11.TypeB.Prelims
open ErdosFaberLovasz.Impl.Ext11.Sec11.TypeB.Steps

private theorem nat_rpow_two_thirds_le {n : ℕ} (hn : 27 ≤ n) :
    (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (3 / 4 : ℝ) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h27 : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcube : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) ≤ ((3 / 4 : ℝ) * (n : ℝ)) ^ (3 : ℕ) := by
    have h1 : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (n : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
      norm_num
    rw [h1]
    have h2 : (n : ℝ) ^ (2 : ℕ) ≤ (27 / 64 : ℝ) * (n : ℝ) ^ (3 : ℕ) := by
      have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := sq_nonneg _
      have hfac : (1 : ℝ) ≤ (27 / 64 : ℝ) * (n : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_right hfac hn2
      simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using this
    have h3 : ((3 / 4 : ℝ) * (n : ℝ)) ^ (3 : ℕ) = (27 / 64 : ℝ) * (n : ℝ) ^ (3 : ℕ) := by ring
    linarith
  by_contra hlt
  push_neg at hlt
  have hpos : (0 : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) := by linarith
  have hstrict : ((3 / 4 : ℝ) * (n : ℝ)) ^ (3 : ℕ) < ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ hlt hpos (by norm_num)
  linarith

private theorem two_mul_add_two_le_rpow_log {n : ℕ} (hn : 100 ≤ n) :
    2 * (n : ℝ) + 2 ≤ (n : ℝ) ^ (Real.log (n : ℝ)) := by
  have hn_ge100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hexp1 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans_le (by norm_num))
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [hexp2]
    have h0 : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    nlinarith only [hexp1, h0, hn_ge100]
  have hrpow : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 hlog_ge2
  have hsq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) * (n : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
  rw [hsq] at hrpow
  have hlin : 2 * (n : ℝ) + 2 ≤ (n : ℝ) * (n : ℝ) := by nlinarith only [hn_ge100]
  exact le_trans hlin hrpow

private theorem frac_cancel_4 {x : ℝ} (hx : 0 < x) :
    x / 4 * (4 / x) = 1 := by
  have hx' : x ≠ 0 := ne_of_gt hx
  field_simp

private theorem frac_cancel_400 {s r : ℝ} (hs : 0 < s) :
    3 * s / 400 * (400 * r / (3 * s)) = r := by
  have hs' : s ≠ 0 := ne_of_gt hs
  field_simp; ring

private theorem frac_cancel_128 {g b : ℝ} (hg : 0 < g) (hb : 0 < b) :
    g / 2 * (128 / (g * b ^ 2)) = 64 / b ^ 2 := by
  have hg' : g ≠ 0 := ne_of_gt hg
  have hb' : b ≠ 0 := ne_of_gt hb
  field_simp; ring

theorem sec11_b
    (h7 : Sec7Bundle)
    (h8 : Sec8Bundle)
    (h9 : Sec9Bundle)
    (h10 : Sec10Bundle) :
    Chain P11TypeB := by
  intro ε2 hε2_pos hε2_le1
  rcases h7.lemma712 with ⟨c0_712, hc0_712_pos, _, h712_body⟩
  rcases h8.lemma82 with ⟨c0_82, hc0_82_pos, _, h82_body⟩
  rcases h8.lemma83 with ⟨c0_83, hc0_83_pos, _, h83_body⟩
  rcases h10.lemma106 with ⟨c0_106, hc0_106_pos, _, h106_body⟩
  obtain ⟨ε, hε_pos, hε_le_half, hε_712, hε_82, hε_83, hε_106⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 20 ∧ ε ≤ c0_712 ∧ ε ≤ c0_82 ∧ ε ≤ c0_83 ∧ ε ≤ c0_106 := by
    refine ⟨min (min ε2 (1 / 20)) (min (min c0_712 c0_82) (min c0_83 c0_106)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [lt_min_iff]
      exact ⟨⟨hε2_pos, by norm_num⟩, ⟨⟨hc0_712_pos, hc0_82_pos⟩, ⟨hc0_83_pos, hc0_106_pos⟩⟩⟩
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hε_lt1 : ε < 1 := by linarith
  -- Choose ρ20
  refine ⟨min (ε / 3) (1 / 2), lt_min (by linarith) (by norm_num), le_trans (min_le_right _ _) (by norm_num), ?_⟩
  intro ρ2 hρ2_pos hρ2_le
  have h3ρ_le_ε : 3 * ρ2 ≤ ε := by
    have : ρ2 ≤ ε / 3 := le_trans hρ2_le (min_le_left _ _)
    linarith
  have hρ2_le_ε : ρ2 ≤ ε := by linarith
  have hρ2_lt1 : ρ2 < 1 := by linarith
  have hρ2_712 : ρ2 ≤ c0_712 := le_trans hρ2_le_ε hε_712
  have hρ2_82 : ρ2 ≤ c0_82 := le_trans hρ2_le_ε hε_82
  have hρ2_83 : ρ2 ≤ c0_83 := le_trans hρ2_le_ε hε_83
  have hρ2_106 : ρ2 ≤ c0_106 := le_trans hρ2_le_ε hε_106
  rcases h712_body ε hε_pos hε_712 ρ2 hρ2_pos hρ2_712 with ⟨γ0_712, hγ0_712_pos, _, h712_γ⟩
  rcases h82_body ρ2 hρ2_pos hρ2_82 ε hε_pos hε_82 with ⟨γ0_82, hγ0_82_pos, _, h82_γ⟩
  rcases h83_body ε hε_pos hε_83 ρ2 hρ2_pos hρ2_83 with ⟨γ0_83, hγ0_83_pos, _, h83_γ⟩
  -- Choose γ20
  obtain ⟨γ20, hγ20_pos, hγ20_le1, hγ20_712, hγ20_82, hγ20_100, hγ20_83, hγ20_ρ, hγ20_UC⟩ :
      ∃ γ20 : ℝ, 0 < γ20 ∧ γ20 ≤ 1 ∧
        γ20 ≤ γ0_712 / 2 ∧ γ20 ≤ γ0_82 / 2 ∧ γ20 ≤ 1 / 100 ∧
        γ20 ≤ (γ0_83 / 10) ^ 2 ∧ γ20 ≤ (ρ2 / 30) ^ 2 ∧ γ20 ≤ (ρ2 * ε / 60) ^ 2 := by
    refine ⟨min (min (min (γ0_712 / 2) (γ0_82 / 2)) (1 / 100))
        (min ((γ0_83 / 10) ^ 2) (min ((ρ2 / 30) ^ 2) ((ρ2 * ε / 60) ^ 2))),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [lt_min_iff]
      exact ⟨⟨⟨by linarith, by linarith⟩, by norm_num⟩, ⟨by positivity, ⟨by positivity, by positivity⟩⟩⟩
    · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by norm_num))
    · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨γ20, hγ20_pos, hγ20_le1, ?_⟩
  intro γ2 hγ2_pos hγ2_le
  have hγ2_le_712 : 3 * γ2 / 2 ≤ γ0_712 := by
    have : γ2 ≤ γ0_712 / 2 := le_trans hγ2_le hγ20_712; linarith
  have hγ2_le_82 : 2 * γ2 ≤ γ0_82 := by
    have : γ2 ≤ γ0_82 / 2 := le_trans hγ2_le hγ20_82; linarith
  have hγ2_le_100 : γ2 ≤ 1 / 100 := le_trans hγ2_le hγ20_100
  have hsqrt_83 : 10 * Real.sqrt γ2 ≤ γ0_83 := by
    have h1 : γ2 ≤ (γ0_83 / 10) ^ 2 := le_trans hγ2_le hγ20_83
    have h2 : Real.sqrt γ2 ≤ γ0_83 / 10 := by
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by linarith)] at this
    linarith
  have h15sqrt_le_ρ : 15 * Real.sqrt γ2 ≤ ρ2 / 2 := by
    have h1 : γ2 ≤ (ρ2 / 30) ^ 2 := le_trans hγ2_le hγ20_ρ
    have h2 : Real.sqrt γ2 ≤ ρ2 / 30 := by
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by linarith)] at this
    linarith
  have h15sqrt_le_UC : 15 * Real.sqrt γ2 ≤ ρ2 * ε / 4 := by
    have h1 : γ2 ≤ (ρ2 * ε / 60) ^ 2 := le_trans hγ2_le hγ20_UC
    have h2 : Real.sqrt γ2 ≤ ρ2 * ε / 60 := by
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at this
    linarith
  rcases h712_γ (3 * γ2 / 2) (by linarith) hγ2_le_712 with ⟨κ0_712, hκ0_712_pos, hκ0_712_le1, h712_κ⟩
  rcases h82_γ (2 * γ2) (by linarith) hγ2_le_82 with
    ⟨β0_82, hβ0_82_pos, _, ξ0_82, hξ0_82_pos, _, r0_82, hr0_82_ge1, h82_βξr⟩
  rcases h83_γ (10 * Real.sqrt γ2) (by positivity) hsqrt_83 with
    ⟨ξ0_83, hξ0_83_pos, _, r0_83, hr0_83_ge1, h83_ξr⟩
  -- Choose δ0
  refine ⟨min (min ε (1 / 8)) (ρ2 / 28), lt_min (lt_min hε_pos (by norm_num)) (by linarith),
    le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by norm_num)), ?_⟩
  intro δ hδ_pos hδ_le
  have hδ_le_ε : δ ≤ ε := le_trans hδ_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ_le_eighth : δ ≤ 1 / 8 := le_trans hδ_le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδ_lt_half : 2 * δ < 1 := by linarith
  have h14δ_le_ρ : 14 * δ ≤ ρ2 / 2 := by
    have : δ ≤ ρ2 / 28 := le_trans hδ_le (min_le_right _ _)
    linarith
  -- σ, ρ1, ε1 unused
  refine ⟨1, by norm_num, le_refl 1, ?_⟩
  intro σ _ _
  refine ⟨1, by norm_num, le_refl 1, ?_⟩
  intro ρ1 _ _
  refine ⟨1, by norm_num, le_refl 1, ?_⟩
  intro ε1 _ _
  -- Choose γ10
  refine ⟨min δ γ2, lt_min hδ_pos hγ2_pos, le_trans (min_le_left _ _) (by linarith), ?_⟩
  intro γ1 _ hγ1_le
  have hγ1_le_δ : γ1 ≤ δ := le_trans hγ1_le (min_le_left _ _)
  have hγ1_le_γ2 : γ1 ≤ γ2 := le_trans hγ1_le (min_le_right _ _)
  -- Choose κ0
  refine ⟨κ0_712, hκ0_712_pos, hκ0_712_le1, ?_⟩
  intro κ hκ_pos hκ_le
  rcases h712_κ κ hκ_pos hκ_le with ⟨ξ0_712, hξ0_712_pos, _, h712_ξ⟩
  -- Choose β0
  obtain ⟨β0, hβ0_pos, hβ0_le1, hβ0_82', hβ0_106, hβ0_δ, hβ0_5sqrt⟩ :
      ∃ β0 : ℝ, 0 < β0 ∧ β0 ≤ 1 ∧ β0 ≤ β0_82 / 2 ∧ β0 ≤ c0_106 ∧ β0 ≤ δ ∧ β0 ≤ 5 * Real.sqrt γ2 := by
    refine ⟨min (min (min (β0_82 / 2) c0_106) (min δ (5 * Real.sqrt γ2))) 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [lt_min_iff]
      exact ⟨⟨⟨by linarith, hc0_106_pos⟩, ⟨hδ_pos, by positivity⟩⟩, by norm_num⟩
    · exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨β0, hβ0_pos, hβ0_le1, ?_⟩
  intro β hβ_pos hβ_le
  have h2β_82 : 2 * β ≤ β0_82 := by
    have : β ≤ β0_82 / 2 := le_trans hβ_le hβ0_82'; linarith
  have hβhalf_106 : β / 2 ≤ c0_106 := by
    have : β ≤ c0_106 := le_trans hβ_le hβ0_106; linarith
  have hβ_le_δ : β ≤ δ := le_trans hβ_le hβ0_δ
  have hβ_le_5sqrt : β ≤ 5 * Real.sqrt γ2 := le_trans hβ_le hβ0_5sqrt
  rcases h106_body ρ2 hρ2_pos hρ2_106 ε hε_pos hε_106 (β / 2) (by linarith) hβhalf_106 with
    ⟨r10_106, hr10_106_ge1, ξ0_106, hξ0_106_pos, _, h106_r1ξ⟩
  -- Choose r10
  obtain ⟨r10, hr10_2, hr10_106', hr10_82, hr10_83⟩ :
      ∃ r10 : ℕ, 2 ≤ r10 ∧ r10_106 ≤ r10 ∧ r0_82 ≤ r10 ∧ r0_83 ≤ r10 :=
    ⟨max 2 (max r10_106 (max r0_82 r0_83)),
     le_max_left _ _,
     le_trans (le_max_left _ _) (le_max_right _ _),
     le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
     le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  refine ⟨r10, by omega, ?_⟩
  intro r1 hr1_ge
  have hr1_ge2 : 2 ≤ r1 := le_trans hr10_2 hr1_ge
  have hr1_106 : r10_106 ≤ r1 := le_trans hr10_106' hr1_ge
  have hr1_82 : r0_82 ≤ r1 := le_trans hr10_82 hr1_ge
  have hr1_83 : r0_83 ≤ r1 := le_trans hr10_83 hr1_ge
  -- Choose ξ0
  obtain ⟨ξ0, hξ0_pos, hξ0_le_half, hξ0_712', hξ0_82', hξ0_83', hξ0_106', hξ0_γ2, hξ0_UC⟩ :
      ∃ ξ0 : ℝ, 0 < ξ0 ∧ ξ0 ≤ 1 / 2 ∧
        ξ0 ≤ ξ0_712 ∧ ξ0 ≤ ξ0_82 ∧ ξ0 ≤ ξ0_83 ∧ ξ0 ≤ ξ0_106 ∧
        ξ0 ≤ γ2 / 2 ∧ ξ0 ≤ ρ2 * ε / 4 := by
    refine ⟨min (min (min ξ0_712 ξ0_82) (min ξ0_83 ξ0_106))
        (min (min (γ2 / 2) (ρ2 * ε / 4)) (1 / 2)),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [lt_min_iff]
      exact ⟨⟨⟨hξ0_712_pos, hξ0_82_pos⟩, ⟨hξ0_83_pos, hξ0_106_pos⟩⟩,
        ⟨⟨by linarith, by positivity⟩, by norm_num⟩⟩
    · exact le_trans (min_le_right _ _) (min_le_right _ _)
    · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  refine ⟨ξ0, hξ0_pos, by linarith, ?_⟩
  intro ξ hξ_pos hξ_le
  have hξ_712 : ξ ≤ ξ0_712 := le_trans hξ_le hξ0_712'
  have hξ_82 : ξ ≤ ξ0_82 := le_trans hξ_le hξ0_82'
  have hξ_83 : ξ ≤ ξ0_83 := le_trans hξ_le hξ0_83'
  have hξ_106 : ξ ≤ ξ0_106 := le_trans hξ_le hξ0_106'
  have hξ_le_γ2 : ξ ≤ γ2 / 2 := le_trans hξ_le hξ0_γ2
  have hξ_le_UC : ξ ≤ ρ2 * ε / 4 := le_trans hξ_le hξ0_UC
  have hξ_lt1 : ξ < 1 := by linarith
  rcases h10.prop103 ρ2 ε ξ hρ2_pos hρ2_lt1 hε_pos hε_lt1 hξ_pos hξ_lt1 with ⟨n0_103, _, hProp103_n⟩
  rcases h106_r1ξ r1 hr1_106 ξ hξ_pos hξ_106 with ⟨n0_106, _, hLem106_n⟩
  rcases h712_ξ ξ hξ_pos hξ_712 with ⟨n0_712, _, hLem712_n⟩
  rcases h82_βξr (2 * β) (by linarith) h2β_82 ξ hξ_pos hξ_82 r1 hr1_82 with ⟨n0_82, _, hLem82_n⟩
  rcases h83_ξr ξ hξ_pos hξ_83 r1 hr1_83 with ⟨n0_83, _, hLem83_n⟩
  -- Choose r00
  obtain ⟨r00, hr00_r1, hr00_UC, hr00_δ, hr00_82, hr00_83⟩ :
      ∃ r00 : ℕ, r1 ≤ r00 ∧
        Nat.ceil (4 / (ρ2 * ε)) ≤ r00 ∧
        Nat.ceil (1 / (2 * δ)) ≤ r00 ∧
        Nat.ceil ((r1 : ℝ) / (3 / 2 * β)) ≤ r00 ∧
        Nat.ceil (400 * (r1 : ℝ) / (3 * (10 * Real.sqrt γ2) ^ 2)) ≤ r00 :=
    ⟨max r1 (max (Nat.ceil (4 / (ρ2 * ε))) (max (Nat.ceil (1 / (2 * δ)))
      (max (Nat.ceil ((r1 : ℝ) / (3 / 2 * β)))
        (Nat.ceil (400 * (r1 : ℝ) / (3 * (10 * Real.sqrt γ2) ^ 2)))))),
     le_max_left _ _,
     le_trans (le_max_left _ _) (le_max_right _ _),
     le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
     le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
     le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))⟩
  refine ⟨r00, by omega, ?_⟩
  intro r0 hr0_ge
  have hr0_ge_r1 : r1 ≤ r0 := le_trans hr00_r1 hr0_ge
  have hr0_pos : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast (show 0 < r0 by omega)
  have hr0_UC : (1 : ℝ) / (r0 : ℝ) ≤ ρ2 * ε / 4 := by
    have h1 : 4 / (ρ2 * ε) ≤ (r0 : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans hr00_UC hr0_ge)
    rw [div_le_iff₀ hr0_pos]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ρ2 * ε / 4 by positivity)
    have h3 : ρ2 * ε / 4 * (4 / (ρ2 * ε)) = 1 := frac_cancel_4 (mul_pos hρ2_pos hε_pos)
    rwa [h3] at h2
  have hCw_ineq : (1 : ℝ) / (r0 : ℝ) ≤ 2 * δ := by
    have h1 : 1 / (2 * δ) ≤ (r0 : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans hr00_δ hr0_ge)
    rw [div_le_iff₀ hr0_pos]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * δ by linarith only [hδ_pos])
    have h3 : 2 * δ * (1 / (2 * δ)) = 1 := mul_one_div_cancel (ne_of_gt (by linarith only [hδ_pos]))
    rwa [h3] at h2
  have hr0_82 : (r1 : ℝ) / (r0 : ℝ) ≤ 3 / 2 * β := by
    have h1 : (r1 : ℝ) / (3 / 2 * β) ≤ (r0 : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans hr00_82 hr0_ge)
    rw [div_le_iff₀ hr0_pos]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 3 / 2 * β by linarith only [hβ_pos])
    have h3 : 3 / 2 * β * ((r1 : ℝ) / (3 / 2 * β)) = (r1 : ℝ) := mul_div_cancel₀ _ (ne_of_gt (by linarith only [hβ_pos]))
    rwa [h3] at h2
  have hr0_83 : (r1 : ℝ) / (r0 : ℝ) ≤ 3 * (10 * Real.sqrt γ2) ^ 2 / 400 := by
    have hsq_pos : (0 : ℝ) < (10 * Real.sqrt γ2) ^ 2 := by positivity
    have h1 : 400 * (r1 : ℝ) / (3 * (10 * Real.sqrt γ2) ^ 2) ≤ (r0 : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans hr00_83 hr0_ge)
    rw [div_le_iff₀ hr0_pos]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 3 * (10 * Real.sqrt γ2) ^ 2 / 400 by positivity)
    have h3 : 3 * (10 * Real.sqrt γ2) ^ 2 / 400 * (400 * (r1 : ℝ) / (3 * (10 * Real.sqrt γ2) ^ 2)) = (r1 : ℝ) :=
      frac_cancel_400 hsq_pos
    rwa [h3] at h2
  -- Choose n0
  obtain ⟨n0, hn0_100, hn0_103, hn0_106, hn0_712, hn0_82, hn0_83, hn0_β, hn0_huge, hn0_UC, hn0_sqrt⟩ :
      ∃ n0 : ℕ, 100 ≤ n0 ∧ n0_103 ≤ n0 ∧ n0_106 ≤ n0 ∧ n0_712 ≤ n0 ∧ n0_82 ≤ n0 ∧ n0_83 ≤ n0 ∧
        Nat.ceil (8 / β) ≤ n0 ∧ Nat.ceil (128 / (γ2 * β ^ 2)) ≤ n0 ∧
        Nat.ceil (4 / (ρ2 * ε)) ≤ n0 ∧ Nat.ceil (1 / Real.sqrt γ2) ≤ n0 := by
    refine ⟨max (max (max 100 n0_103) (max n0_106 n0_712))
        (max (max n0_82 n0_83) (max (max (Nat.ceil (8 / β)) (Nat.ceil (128 / (γ2 * β ^ 2))))
          (max (Nat.ceil (4 / (ρ2 * ε))) (Nat.ceil (1 / Real.sqrt γ2))))),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
    · exact le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (le_max_right _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (le_max_right _ _)
    · exact le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (le_max_right _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (le_max_right _ _)
  clear h712_body h82_body h83_body h106_body h712_γ h82_γ h83_γ h712_κ h82_βξr h83_ξr h712_ξ h106_r1ξ
  refine ⟨n0, by omega, ?_⟩
  intro n hn_ge
  intro V _ _ hcard H hlin hge φ hTB
  have hn_100_nat : 100 ≤ n := le_trans hn0_100 hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_100_nat
  -- Bounds on D = ⌊(1 - ρ2) * (n - 1)⌋₊
  let D : ℕ := Nat.floor ((1 - ρ2) * ((n : ℝ) - 1))
  have hD_ge_34 : (3 / 4 : ℝ) * (n : ℝ) ≤ (D : ℝ) := by
    have hfl : (1 - ρ2) * ((n : ℝ) - 1) - 1 < (D : ℝ) := by
      have := Nat.lt_floor_add_one ((1 - ρ2) * ((n : ℝ) - 1)); linarith only [this]
    have hρ_sm : ρ2 ≤ 1 / 60 := by linarith only [h3ρ_le_ε, hε_le_half]
    have h1 : (59 / 60 : ℝ) * ((n : ℝ) - 1) ≤ (1 - ρ2) * ((n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hρ_sm]) (by linarith only [hn_100])
    linarith only [hfl, h1, hn_100]
  have hD_le_n : (D : ℝ) ≤ (n : ℝ) := by
    have hfl : (D : ℝ) ≤ (1 - ρ2) * ((n : ℝ) - 1) :=
      Nat.floor_le (mul_nonneg (by linarith only [hρ2_lt1]) (by linarith only [hn_100]))
    have h1 : (1 - ρ2) * ((n : ℝ) - 1) ≤ 1 * ((n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hρ2_pos]) (by linarith only [hn_100])
    linarith only [hfl, h1]
  have hD_ge_pow : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (D : ℝ) :=
    le_trans (nat_rpow_two_thirds_le (by omega)) hD_ge_34
  have hD_ge_half : (1 - ρ2) * ((n : ℝ) - 1) / 2 ≤ (D : ℝ) := by
    have hfl : (1 - ρ2) * ((n : ℝ) - 1) - 1 < (D : ℝ) := by
      have := Nat.lt_floor_add_one ((1 - ρ2) * ((n : ℝ) - 1)); linarith only [this]
    have hρ_sm : ρ2 ≤ 1 / 60 := by linarith only [h3ρ_le_ε, hε_le_half]
    have h1 : (59 / 60 : ℝ) * ((n : ℝ) - 1) ≤ (1 - ρ2) * ((n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hρ_sm]) (by linarith only [hn_100])
    linarith only [hfl, h1, hn_100]
  have hβn_ge8 : 8 ≤ β * (n : ℝ) := by
    have h1 : 8 / β ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans hn0_β hn_ge)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hβ_pos)
    have h3 : β * (8 / β) = 8 := mul_div_cancel₀ 8 (ne_of_gt hβ_pos)
    rwa [h3] at h2
  have hhuge_le : 64 / β ^ 2 ≤ γ2 * (n : ℝ) / 2 := by
    have h1 : 128 / (γ2 * β ^ 2) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans hn0_huge hn_ge)
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ γ2 / 2 by linarith only [hγ2_pos])
    have h3 : γ2 / 2 * (128 / (γ2 * β ^ 2)) = 64 / β ^ 2 := frac_cancel_128 hγ2_pos hβ_pos
    rw [h3] at h2
    linarith only [h2]
  have hn_UC : (1 : ℝ) / (n : ℝ) ≤ ρ2 * ε / 4 := by
    have h1 : 4 / (ρ2 * ε) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans hn0_UC hn_ge)
    rw [div_le_iff₀ hn_pos]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ρ2 * ε / 4 by positivity)
    have h3 : ρ2 * ε / 4 * (4 / (ρ2 * ε)) = 1 := frac_cancel_4 (mul_pos hρ2_pos hε_pos)
    rwa [h3] at h2
  have hUC1_ineq : 15 * Real.sqrt γ2 + ξ + 1 / (r0 : ℝ) + 1 / (n : ℝ) ≤ ρ2 * ε := by
    linarith only [h15sqrt_le_UC, hξ_le_UC, hr0_UC, hn_UC]
  have hβn_le_2βD : β * (n : ℝ) ≤ 2 * β * (D : ℝ) := by
    have h0 := mul_le_mul_of_nonneg_left hD_ge_34 (show (0 : ℝ) ≤ 2 * β by linarith only [hβ_pos])
    have h1 : β * (n : ℝ) ≤ (3 / 2 : ℝ) * β * (n : ℝ) := by
      have h0' := mul_le_mul_of_nonneg_right (show β ≤ 3 / 2 * β by linarith only [hβ_pos]) (le_of_lt hn_pos)
      linarith only [h0']
    linarith only [h0, h1]
  have hHstar_deg : (1 - ρ2) * (β / 2) * (n : ℝ) + 1 ≤ 2 * β * (D : ℝ) := by
    have h1 : (1 - ρ2) * (β / 2) * (n : ℝ) ≤ (β / 2) * (n : ℝ) := by
      have h0' := mul_le_mul_of_nonneg_right (show (1 - ρ2) * (β / 2) ≤ β / 2 by nlinarith only [hρ2_pos, hβ_pos]) (le_of_lt hn_pos)
      linarith only [h0']
    linarith only [h1, hβn_ge8, hβn_le_2βD]
  have hclaim82 : (r1 : ℝ) * (n : ℝ) / (r0 : ℝ) ≤ 2 * β * (D : ℝ) := by
    have h1 : (r1 : ℝ) * (n : ℝ) / (r0 : ℝ) = ((r1 : ℝ) / (r0 : ℝ)) * (n : ℝ) := by ring
    rw [h1]
    have h2 : ((r1 : ℝ) / (r0 : ℝ)) * (n : ℝ) ≤ (3 / 2 * β) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hr0_82 (le_of_lt hn_pos)
    have h3 : (3 / 2 * β) * (n : ℝ) ≤ 2 * β * (D : ℝ) := by
      have h0 := mul_le_mul_of_nonneg_left hD_ge_34 (show (0 : ℝ) ≤ 2 * β by linarith only [hβ_pos])
      linarith only [h0]
    exact le_trans h2 h3
  have hclaim83 : (r1 : ℝ) * (n : ℝ) / (r0 : ℝ) ≤ (10 * Real.sqrt γ2) ^ 2 * (D : ℝ) / 100 := by
    have h1 : (r1 : ℝ) * (n : ℝ) / (r0 : ℝ) = ((r1 : ℝ) / (r0 : ℝ)) * (n : ℝ) := by ring
    rw [h1]
    have h2 : ((r1 : ℝ) / (r0 : ℝ)) * (n : ℝ) ≤ (3 * (10 * Real.sqrt γ2) ^ 2 / 400) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hr0_83 (le_of_lt hn_pos)
    have h3 : (3 * (10 * Real.sqrt γ2) ^ 2 / 400) * (n : ℝ) ≤ (10 * Real.sqrt γ2) ^ 2 * (D : ℝ) / 100 := by
      have h0 := mul_le_mul_of_nonneg_left hD_ge_34 (show (0 : ℝ) ≤ (10 * Real.sqrt γ2) ^ 2 / 100 by positivity)
      linarith only [h0]
    exact le_trans h2 h3
  have hD'_lb : (10 * Real.sqrt γ2) * (D : ℝ) / 2 ≤
      ((Nat.floor (10 * Real.sqrt γ2 * (D : ℝ)) : ℕ) : ℝ) := by
    have hfl : 10 * Real.sqrt γ2 * (D : ℝ) - 1 < ((Nat.floor (10 * Real.sqrt γ2 * (D : ℝ)) : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one (10 * Real.sqrt γ2 * (D : ℝ)); linarith only [this]
    have h1 : 1 / Real.sqrt γ2 ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans hn0_sqrt hn_ge)
    have h2 : 1 ≤ Real.sqrt γ2 * (n : ℝ) := by
      have h0 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg γ2)
      have h3 : Real.sqrt γ2 * (1 / Real.sqrt γ2) = 1 :=
        mul_one_div_cancel (ne_of_gt (Real.sqrt_pos.mpr hγ2_pos))
      rwa [h3] at h0
    have h3 : (3 / 4 : ℝ) * (Real.sqrt γ2 * (n : ℝ)) ≤ Real.sqrt γ2 * (D : ℝ) := by
      have h0 := mul_le_mul_of_nonneg_left hD_ge_34 (Real.sqrt_nonneg γ2)
      linarith only [h0]
    linarith only [hfl, h2, h3]
  have hD'_ub : ((Nat.floor (10 * Real.sqrt γ2 * (D : ℝ)) : ℕ) : ℝ) ≤ (10 * Real.sqrt γ2) * (D : ℝ) :=
    Nat.floor_le (by positivity)
  have hFam_bound : 2 * (n : ℝ) + 2 ≤ (n : ℝ) ^ (Real.log (n : ℝ)) :=
    two_mul_add_two_le_rpow_log hn_100_nat
  have hD_room : (3 * γ2 / 2) * (n : ℝ) + (D : ℝ) +
      ((Nat.floor (10 * Real.sqrt γ2 * (D : ℝ)) : ℕ) : ℝ) ≤
      (1 - ρ2 + 15 * Real.sqrt γ2) * (n : ℝ) := by
    have hD_ub : (D : ℝ) ≤ (1 - ρ2) * (n : ℝ) := by
      have hfl : (D : ℝ) ≤ (1 - ρ2) * ((n : ℝ) - 1) :=
        Nat.floor_le (mul_nonneg (by linarith only [hρ2_lt1]) (by linarith only [hn_100]))
      have h1 : (1 - ρ2) * ((n : ℝ) - 1) ≤ (1 - ρ2) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith only []) (by linarith only [hρ2_lt1])
      exact le_trans hfl h1
    have hD'_n : ((Nat.floor (10 * Real.sqrt γ2 * (D : ℝ)) : ℕ) : ℝ) ≤ 10 * Real.sqrt γ2 * (n : ℝ) :=
      le_trans hD'_ub (mul_le_mul_of_nonneg_left hD_le_n (by positivity))
    have hγ_le_sqrt : γ2 ≤ Real.sqrt γ2 := by
      have hle1 : γ2 ≤ 1 := by linarith only [hγ2_le_100]
      exact Real.le_sqrt_of_sq_le (by nlinarith only [hγ2_pos, hle1])
    have h32 : (3 * γ2 / 2) * (n : ℝ) ≤ (5 * Real.sqrt γ2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hγ_le_sqrt, hγ2_pos]) (le_of_lt hn_pos)
    linarith only [hD_ub, hD'_n, h32]
  let p : EFLParams := ⟨r0, r1, ξ, β, κ, γ1, ε1, ρ1, σ, δ, γ2, ρ2, ε2⟩
  exact sec11_b_core p n hcard H hlin hge φ hTB
    ε hε_pos hε_le_half hρ2_pos hρ2_lt1 h3ρ_le_ε hγ2_pos hδ_pos hβ_pos hξ_pos
    hr1_ge2 hr0_ge_r1 (le_trans (by decide : 2 ≤ 100) hn_100_nat)
    hδ_lt_half hδ_le_ε hδ_le_eighth hγ1_le_δ hγ1_le_γ2 hβ_le_δ hβ_le_5sqrt
    hβn_ge8 hhuge_le hξ_le_γ2 h15sqrt_le_ρ h14δ_le_ρ hUC1_ineq hCw_ineq
    hD_ge_pow hD_le_n hD_ge_half hHstar_deg hβn_le_2βD hclaim82 hclaim83
    hD'_lb hD'_ub hFam_bound hD_room
    (hProp103_n n (le_trans hn0_103 hn_ge) hcard H hlin)
    (fun Fam hFam Rres hB => hLem106_n n (le_trans hn0_106 hn_ge) hcard H hlin Fam hFam Rres (Or.inr (Or.inr hB)))
    (hLem712_n n (le_trans hn0_712 hn_ge) hcard H hlin)
    (hLem82_n n (le_trans hn0_82 hn_ge) hcard D hD_ge_pow hD_le_n (regularisedHypergraph H)
      (isLinearMultiHypergraph_regularised H hlin))
    (hLem83_n n (le_trans hn0_83 hn_ge) hcard D hD_ge_pow hD_le_n H hlin
      (Nat.floor (10 * Real.sqrt γ2 * (D : ℝ))) hD'_lb hD'_ub)
    h9.lemma92

end ErdosFaberLovasz.Impl.Ext11.Sec11.TypeB.Main
