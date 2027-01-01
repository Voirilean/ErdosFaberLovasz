import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepSplitV2
import ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepPartV2Split
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.Main

/-!
# Flat 2-way split reduction for `V3_BAL_PREP_PART_V2` (`RegPartTrimV3V2Statement`)

Chains `V3_BAL_PREP_PART_V2_BASE` (`RegBaseV3V2Statement`, regularity partition, `R0`,
`H2`, `H_trim`, `H_bridge`, and `rp` edge-disjoint regular 1-factors) with
`V3_BAL_PREP_PART_V2_TRIM` (`RegTrimLocalV3V2Statement`, equal-half trimming, Markov `exc0`,
spanning closed-walk bridges, and greedy `Hlocal`).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Main

open ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepSplitV2
open ErdosFaberLovasz.Specs.Thm39DirKoV3BalPrepPartV2Split

theorem reg_part_trim_v3_v2 : RegPartTrimV3V2Statement := by
  intro α τ ν η P hP m_min
  obtain ⟨n0, hn0, hbase⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Base.Main.reg_base_v3_v2
      α τ ν η P hP m_min
  refine ⟨n0, hn0, ?_⟩
  intro n hn V _ _ hcard D hloop hrob r hr hregD
  obtain ⟨cert⟩ := hbase n hn hcard D hloop hrob r hr hregD
  exact ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.Main.reg_trim_local_v3_v2
    α τ ν η P hP m_min D r hloop cert

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Main
