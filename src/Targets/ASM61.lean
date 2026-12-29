import ErdosFaberLovasz.Specs.Thm61Tools
import ErdosFaberLovasz.Impl.Thm61.Asm61

theorem verify_asm61 :
    ErdosFaberLovasz.Specs.Thm61Tools.Lemma51Statement → ErdosFaberLovasz.Specs.Thm61Tools.Lemma62Statement → ErdosFaberLovasz.Specs.Thm61Tools.Cor65Statement → ErdosFaberLovasz.Specs.Thm61Tools.Prop68Statement →
      ErdosFaberLovasz.Specs.Thm61Tools.Prop69Statement → ErdosFaberLovasz.Specs.Thm61Tools.Prop610Statement → ErdosFaberLovasz.Specs.PaperFramework.Chain ErdosFaberLovasz.Specs.PaperFramework.P61 :=
  ErdosFaberLovasz.Impl.Thm61.Asm61.asm61
