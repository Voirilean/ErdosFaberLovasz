import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Impl.Thm39MergeT46.Main

/-!
# Bridge to Theorem 4.6 (Osthus–Staden / Kühn–Osthus–Treglown)

Re-exports `ErdosFaberLovasz.Impl.Thm39MergeT46.Main.theorem46` as
`theorem46_bridge : ErdosFaberLovasz.Specs.Thm39DirApproxAux.Theorem46Statement`
(Hamilton cycle in robust outexpanders with `100τ ≤ α`).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Thm62.HC

open ErdosFaberLovasz.Specs.Thm39DirApproxAux

theorem theorem46_bridge : Theorem46Statement :=
  ErdosFaberLovasz.Impl.Thm39MergeT46.Main.theorem46

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Cover.Thm62.HC
