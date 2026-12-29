import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Prep.Main

theorem verify_ext11_s9_c96_t95_reg_t39_dir_absorb_large_ko_approx_asm_ready_s1 :
    ErdosFaberLovasz.Specs.Thm39DirKoApproxAux.RegularityKitFixed →
    ErdosFaberLovasz.Specs.Thm39DirKoApproxAux.FlowKitFixed →
    ErdosFaberLovasz.Specs.Thm39DirApproxAux.MergeKit →
    ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma34Statement →
    (ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma311Statement ∧
      ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma312Statement) →
    ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma44Statement →
    ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.ProbToolsStatement →
    ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage.S5Chain
      ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage.PrepStage :=
  ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Prep.Main.stage_prep
