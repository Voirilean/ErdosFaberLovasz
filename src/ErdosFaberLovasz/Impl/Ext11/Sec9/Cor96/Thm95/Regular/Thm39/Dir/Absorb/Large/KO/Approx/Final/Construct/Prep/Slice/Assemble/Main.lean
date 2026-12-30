import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages

/-!
# Section 5.3 counting trim and `PrepCore` / `PrepReservoir` assembly

Proves `ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages.PrepSliceAssembleStage`:
from a `PrepSliceFamily` with `N * kap ≥ (1 - η) r` and `kap ≤ η r`, set
`rp := ⌈(1 - η) r / kap⌉`, verify `0 < rp ≤ N`, `(1 - η) r ≤ rp * kap ≤ r`, restrict
the slices along `Fin.castLE`, and copy the five reservoir digraphs together with
their superregularity / regularity conditions to the assembled core.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Slice.Assemble.Main

open ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
open ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSlice
open ErdosFaberLovasz.Specs.SecFiveFinPrepPack

/-- **Section 5.3 counting and packaging stage**: a slice family with counting
budget `N * kap ≥ (1 - η) r` and `kap ≤ η r` can be trimmed to
`rp = ⌈(1 - η) r / kap⌉ ≤ N` slices with `(1 - η) r ≤ rp * kap ≤ r`, yielding
a `PrepCore` together with a `PrepReservoir`. -/
theorem prep_slice_assemble_stage : PrepSliceAssembleStage := by
  intro η hη0 hη1 V _ _ D r P L_min m_min hfam
  obtain ⟨F⟩ := hfam
  have hkap_pos : (0 : ℝ) < (F.kap : ℝ) := by exact_mod_cast F.hkap
  have hr_pos_real : (0 : ℝ) < (r : ℝ) := by
    have hsmall := F.hkap_small
    have h : (0 : ℝ) < η * (r : ℝ) := lt_of_lt_of_le hkap_pos hsmall
    nlinarith [hη0]
  have hη0' : (0 : ℝ) < 1 - η := by linarith
  have hpos_val : (0 : ℝ) < (1 - η) * (r : ℝ) / (F.kap : ℝ) :=
    div_pos (mul_pos hη0' hr_pos_real) hkap_pos
  set rp : ℕ := Nat.ceil ((1 - η) * (r : ℝ) / (F.kap : ℝ)) with hrp_def
  have hceil_ge : (1 - η) * (r : ℝ) / (F.kap : ℝ) ≤ (rp : ℝ) := by
    rw [hrp_def]
    exact Nat.le_ceil _
  have hrp_pos : 0 < rp := by
    have h : (0 : ℝ) < (rp : ℝ) := lt_of_lt_of_le hpos_val hceil_ge
    exact_mod_cast h
  have hx_le_N : (1 - η) * (r : ℝ) / (F.kap : ℝ) ≤ (F.N : ℝ) := by
    rw [div_le_iff₀ hkap_pos]
    exact F.hcap
  have hle : rp ≤ F.N := by
    rw [hrp_def]
    exact Nat.ceil_le.mpr hx_le_N
  have hcount : (1 - η) * (r : ℝ) ≤ ((rp * F.kap : ℕ) : ℝ) := by
    have hmul : (1 - η) * (r : ℝ) / (F.kap : ℝ) * (F.kap : ℝ) ≤
        (rp : ℝ) * (F.kap : ℝ) :=
      mul_le_mul_of_nonneg_right hceil_ge (le_of_lt hkap_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt hkap_pos)] at hmul
    have hcast : ((rp * F.kap : ℕ) : ℝ) = (rp : ℝ) * (F.kap : ℝ) := by
      push_cast
      ring
    rwa [hcast]
  have hcountle : rp * F.kap ≤ r := by
    have hx_nonneg : (0 : ℝ) ≤ (1 - η) * (r : ℝ) / (F.kap : ℝ) := le_of_lt hpos_val
    have hlt := Nat.ceil_lt_add_one hx_nonneg
    have hlt' : (rp : ℝ) < (1 - η) * (r : ℝ) / (F.kap : ℝ) + 1 := by
      rw [hrp_def]
      exact hlt
    have hmul : (rp : ℝ) * (F.kap : ℝ) <
        ((1 - η) * (r : ℝ) / (F.kap : ℝ) + 1) * (F.kap : ℝ) :=
      mul_lt_mul_of_pos_right hlt' hkap_pos
    have hsimp : ((1 - η) * (r : ℝ) / (F.kap : ℝ) + 1) * (F.kap : ℝ) =
        (1 - η) * (r : ℝ) + (F.kap : ℝ) := by
      field_simp
    rw [hsimp] at hmul
    have hsum : (1 - η) * (r : ℝ) + (F.kap : ℝ) ≤ (r : ℝ) := by
      have hsmall := F.hkap_small
      nlinarith
    have hcast : ((rp * F.kap : ℕ) : ℝ) = (rp : ℝ) * (F.kap : ℝ) := by
      push_cast
      ring
    have hlt_nat : ((rp * F.kap : ℕ) : ℝ) < (r : ℝ) := by
      rw [hcast]
      linarith
    exact le_of_lt (by exact_mod_cast hlt_nat)
  let sl : Fin rp → FullPrepSlice V D F.m L_min P :=
    fun i => F.slices (Fin.castLE hle i)
  have hdisj : ∀ i j : Fin rp, i ≠ j → Disjoint (sl i).G (sl j).G := by
    intro i j hij
    have h := F.hdisjSlices (Fin.castLE hle i) (Fin.castLE hle j)
      (fun h => hij (Fin.castLE_injective hle h))
    simpa [sl] using h
  let core : PrepCore V D r η P L_min m_min :=
    { rp := rp
      hrp := hrp_pos
      kap := F.kap
      hkap := F.hkap
      m := F.m
      hm0 := F.hm0
      hm_min := F.hm_min
      hm_even := F.hm_even
      hcount := hcount
      hcountle := hcountle
      hkap_approx := F.hkap_approx
      slices := sl
      hdisjSlices := hdisj }
  refine ⟨core, ⟨?_⟩⟩
  exact
    { H0p := F.H0p
      H0m := F.H0m
      H1p := F.H1p
      H1m := F.H1m
      H2 := F.H2
      ρ0 := F.ρ0
      ρ1 := F.ρ1
      εR := F.εR
      hεR0 := F.hεR0
      hρ0 := F.hρ0
      hρ1 := F.hρ1
      hHsub := F.hHsub
      hHslices := by
        intro i
        simpa [core, sl] using F.hHslices (Fin.castLE hle i)
      hHsep := F.hHsep
      hH0psup := by
        intro i j t t'
        simpa [core, sl] using F.hH0psup (Fin.castLE hle i) j t t'
      hH0msup := by
        intro i j t t'
        simpa [core, sl] using F.hH0msup (Fin.castLE hle i) j t t'
      hH1psup := by
        intro i j
        simpa [core, sl] using F.hH1psup (Fin.castLE hle i) j
      hH1msup := by
        intro i j
        simpa [core, sl] using F.hH1msup (Fin.castLE hle i) j
      hH2reg := by
        intro i j j' hj t t'
        simpa [core, sl] using F.hH2reg (Fin.castLE hle i) j j' hj t t'
      hkap_le := by
        simpa [core] using F.hkap_le }

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.Construct.Prep.Slice.Assemble.Main
