import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Pre.Main

theorem verify_pre
    (hreg : ErdosFaberLovasz.Specs.Thm39DirApproxAux.RegularityKit)
    (hflow : ErdosFaberLovasz.Specs.Thm39DirApproxAux.FlowKit)
    (hmer : ErdosFaberLovasz.Specs.Thm39DirApproxAux.MergeKit)
    (hl34 : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma34Statement)
    (hl31 : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma311Statement /\ ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma312Statement)
    (hl44 : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma44Statement)
    (hprob : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.ProbToolsStatement)
    (hl45 : ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma45GeneralStatement) :
    ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage.S5Chain
      ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage.PrepStage :=
  ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Approx.Assembly.Core.Construct.Pre.Main.stage_pre hreg hflow hmer hl34 hl31 hl44 hprob hl45
