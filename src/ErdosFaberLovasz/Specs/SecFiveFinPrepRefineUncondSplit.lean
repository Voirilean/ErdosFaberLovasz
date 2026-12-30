import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
import ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
import ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages
import ErdosFaberLovasz.Specs.SecFiveFinPrepRefineStageKit

/-!
# Split interface for `PREP_REFINE_UNCOND_ASM` (Sections 5.1--5.3 of Osthus--Staden)

Decomposes `PrepRefineKit → PrepSliceRefineStageUncond` into two independent
flat subcards:
* `FreshBoundedPackedSetupStatement` (Sections 5.1--5.2)
* `BoundedPackedRefineStatement` (Sections 5.2--5.3)
-/

namespace ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncondSplit

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrep
open ErdosFaberLovasz.Specs.Thm39SecFiveFinPrepBuild
open ErdosFaberLovasz.Specs.Thm39DirKoFinalS1PrepSliceStages
open ErdosFaberLovasz.Specs.SecFiveFinPrepRefineStageKit

def FreshBoundedPackedSetupStatement : Prop :=
  ∀ (α τ' ν η : ℝ) (P : S5Params), GoodS5Params α τ' ν η P →
  ∀ (L_req M_req C : ℕ) (ε_req : ℝ), 0 < ε_req → 1 ≤ C →
  ∃ n0 : ℕ, 3 ≤ n0 ∧
  ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ D : Finset (V × V), IsLooplessDigraph D → IsRobustOutExpander ν τ' D →
  ∀ r : ℕ, α * (n : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
  ∃ S : PrepPackedSetup V D r P L_req M_req ε_req, C * S.k ≤ S.M_cl

def BoundedPackedRefineStatement : Prop :=
  PrepRefineKit →
  ∀ (α τ' ν η : ℝ) (P : S5Params), GoodS5Params α τ' ν η P →
  ∀ (L_min m_min : ℕ),
  ∃ (ε_req : ℝ) (L_req M_req C : ℕ),
    0 < ε_req ∧ L_min ≤ L_req ∧ m_min ≤ M_req ∧ 3 ≤ M_req ∧ 1 ≤ C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Finset (V × V)) (r : ℕ),
      IsLooplessDigraph D → IsRobustOutExpander ν τ' D →
      α * (Fintype.card V : ℝ) ≤ (r : ℝ) → IsDigraphRegular D r →
      ∀ (S : PrepPackedSetup V D r P L_req M_req ε_req),
        C * S.k ≤ S.M_cl →
        Nonempty (PrepSliceFamily V D r η P L_min m_min)

end ErdosFaberLovasz.Specs.SecFiveFinPrepRefineUncondSplit
