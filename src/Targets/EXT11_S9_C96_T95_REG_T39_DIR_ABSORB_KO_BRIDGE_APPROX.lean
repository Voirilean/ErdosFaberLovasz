import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39AbsorbAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.Bridge.Approx.Main

theorem verify_ext11_s9_c96_t95_reg_t39_dir_absorb_ko_bridge_approx :
    ErdosFaberLovasz.Specs.Thm39AbsorbAux.SmallDegreeRobustAbsorberStatement ∧
    ErdosFaberLovasz.Specs.Thm39DirAux.ApproxKOStatement :=
  ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Absorb.Bridge.Approx.small_and_approx
