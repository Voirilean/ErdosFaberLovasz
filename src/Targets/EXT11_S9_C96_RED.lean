import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Cor96Aux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Red.Main

theorem verify_ext11_s9_c96_red
    (h95 : ErdosFaberLovasz.Specs.Cor96Aux.Theorem95Statement) :
    ErdosFaberLovasz.Specs.Ext11Framework.Corollary96Statement :=
  ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Red.Main.cor96_of_thm95 h95
