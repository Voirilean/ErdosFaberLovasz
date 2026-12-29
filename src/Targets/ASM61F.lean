import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Thm61Tools
import ErdosFaberLovasz.Specs.Thm61Fixed
import ErdosFaberLovasz.Impl.Thm61Fixed.Asm61

theorem verify_asm61f :
    ErdosFaberLovasz.Specs.Thm61Fixed.Asm61Fixed :=
  ErdosFaberLovasz.Impl.Thm61Fixed.Asm61.asm61
