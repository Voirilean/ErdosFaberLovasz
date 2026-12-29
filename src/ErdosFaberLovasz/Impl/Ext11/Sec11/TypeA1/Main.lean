import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11Cases
import ErdosFaberLovasz.Specs.Sec11A1
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Steps13
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Steps49
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Step10

namespace ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Main

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Sec11Cases
open ErdosFaberLovasz.Specs.Sec11A1

/-- Section 11, Case A1, assembled from the three flat subcards:

* `Steps13.chain_a1Data` proves `Chain A1Data` (Steps 1--3);
* `Steps49.chain_steps49` proves `Chain (A1Data → A1Final)` (Steps 4--9);
* `Step10.chain_step10` proves `Chain (A1Final → P11TypeA1)` (Step 10, Vizing).

The parent statement `Chain P11TypeA1` follows by combining the three chains with
`chain_imp` (composition of chains under pointwise implication). -/
theorem sec11_a1
    (h7 : Sec7Bundle) (h8 : Sec8Bundle) (h9 : Sec9Bundle) (h10 : Sec10Bundle) :
    Chain P11TypeA1 := by
  have h1 : Chain A1Data :=
    ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Steps13.chain_a1Data h10
  have h2 : Chain (fun p n => A1Data p n → A1Final p n) :=
    ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Steps49.chain_steps49 h7 h8 h10
  have h3 : Chain (fun p n => A1Final p n → P11TypeA1 p n) :=
    ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Step10.chain_step10 h9
  exact chain_imp (chain_imp h1 h2) h3

end ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Main
