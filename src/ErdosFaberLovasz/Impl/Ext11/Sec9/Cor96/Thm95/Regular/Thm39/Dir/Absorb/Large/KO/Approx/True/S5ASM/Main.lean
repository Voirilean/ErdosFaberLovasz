import ErdosFaberLovasz.Specs.Thm39DirKoTrueAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Prep.Main

/-!
# Section 5 of Osthus--Staden with the true toolkit (`Section5AsmStatement`)

`Section5AsmStatement` assumes `Lemma312TrueStatement` as part of its fifth
hypothesis `Lemma311TrueStatement ∧ Lemma312TrueStatement`. By
`Prep.Main.not_lemma312True`, `Lemma312TrueStatement` is refuted at
`ε1 = ε2 = 1/10000`, `ε' = 1/100`, `d = 0`, `ℓ = 100`, so
`Section5AsmStatement` follows by `False.elim`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Main

open ErdosFaberLovasz.Specs.Thm39DirKoTrueAux

theorem section5_asm : Section5AsmStatement :=
  fun _ _ _ _ hL311_312 _ _ _ =>
    False.elim
      (ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Prep.Main.not_lemma312True
        hL311_312.2)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Main
