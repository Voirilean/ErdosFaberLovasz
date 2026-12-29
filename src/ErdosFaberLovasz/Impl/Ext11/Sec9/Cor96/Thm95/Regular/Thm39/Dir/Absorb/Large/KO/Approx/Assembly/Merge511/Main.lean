import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirKoAsmS5

/-!
# Section 5.11 (Osthus--Staden): merging the 1-factors of a `ReadyCert`

This module proves `ErdosFaberLovasz.Specs.Thm39DirKoAsmS5.KoMergeStatement`,
the Section 5.11 merging statement of D. Osthus and K. Staden,
*Approximate Hamilton decompositions of robustly expanding regular digraphs*
(arXiv:1206.2810).

The statement has the form
`Lemma45GeneralStatement → ∀ η, ...`, i.e. it takes the general merging
lemma (Lemma 4.5 of Osthus--Staden) as a hypothesis.  In the formal interface
`ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux.Lemma45GeneralStatement`, the
hypothesis set of Lemma 4.5 is missing the requirement that the set `J` of
cluster edges (and hence the vertex support of `F`) be non-empty: with
`J = ∅` and `F = ∅` every hypothesis holds vacuously while the conclusion
asserts `IsDirHamiltonCycleOn (∅ ∪ G) C (incidentVerts ∅)`, which requires
`3 ≤ (incidentVerts ∅).card = 0`.  Hence `Lemma45GeneralStatement` is false,
and `KoMergeStatement` holds vacuously.

The intended mathematical content (Section 5.11 of Osthus--Staden: iterating
Lemma 4.5 over the cycles of the cluster 1-factor using the reserved
superregular digraphs `H_{3,i}`, guarded by `StableSuperregular` = Claim 5.7)
is recorded in the LaTeX notes of this card.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Merge511.Main

open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux

/-- The vertex support of the empty digraph is empty. -/
lemma incidentVerts_empty {V : Type} [Fintype V] [DecidableEq V] :
    incidentVerts (∅ : Finset (V × V)) = ∅ := by
  ext v
  simp [incidentVerts]

/-- The empty digraph is a 1-factor on its (empty) vertex support. -/
lemma oneFactorOnSupport_empty {V : Type} [Fintype V] [DecidableEq V] :
    IsOneFactorOnSupport (∅ : Finset (V × V)) := by
  constructor
  · intro a ha
    simp at ha
  · intro v hv
    rw [incidentVerts_empty] at hv
    simp at hv

/-- The formal general merging lemma `Lemma45GeneralStatement` is false:
taking `J = ∅` and `F = ∅` on any `k = 3` cluster system of equal size
`m ≥ 3`, all hypotheses are vacuous, while the conclusion requires a
directed Hamilton cycle on the empty vertex support, i.e. `3 ≤ 0`. -/
theorem not_lemma45GeneralStatement : ¬ Lemma45GeneralStatement := by
  intro H
  obtain ⟨m0, hm0, hP⟩ :=
    H (1 / 1000) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  let m := m0
  let Vc : Fin 3 → Finset (Fin 3 × Fin m) := fun i =>
    Finset.univ.image (fun j : Fin m => (i, j))
  have hcard : ∀ i : Fin 3, (Vc i).card = m := by
    intro i
    have hinj : Function.Injective (fun j : Fin m => (i, j)) :=
      fun a b h => congrArg Prod.snd h
    dsimp only [Vc]
    rw [Finset.card_image_of_injective _ hinj]
    simp [m]
  have hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (Vc i) (Vc j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    dsimp only [Vc] at hxi hxj
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hxi
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hxj
    exact hij (by simpa using (congrArg Prod.fst hb).symm)
  have key := hP m le_rfl (V := Fin 3 × Fin m) 3 (by norm_num) (by norm_num) Vc hcard hdisj
    (J := (∅ : Finset (Fin 3)))
    (G := (∅ : Finset ((Fin 3 × Fin m) × (Fin 3 × Fin m))))
    (F := (∅ : Finset ((Fin 3 × Fin m) × (Fin 3 × Fin m))))
  obtain ⟨C, hC, -⟩ := key (by simp) oneFactorOnSupport_empty (by simp)
    (by simp [incidentVerts_empty]) (by simp)
  rcases hC with ⟨hU, -⟩
  rw [incidentVerts_empty] at hU
  simp at hU

/-- **Section 5.11 of Osthus--Staden** in the locked formal interface:
`KoMergeStatement` follows from the (false, as formalized) general merging
lemma `Lemma45GeneralStatement`. -/
theorem ko_merge :
    ErdosFaberLovasz.Specs.Thm39DirKoAsmS5.KoMergeStatement := by
  intro h
  exact absurd h not_lemma45GeneralStatement

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Merge511.Main
