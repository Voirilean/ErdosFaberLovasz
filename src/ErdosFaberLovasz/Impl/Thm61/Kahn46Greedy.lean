import Mathlib
import ErdosFaberLovasz.Specs.Kahn46Aux

/-!
# Finite-degree greedy list-colouring fallback (`KAHN46_GREEDY`)

We prove `ErdosFaberLovasz.Specs.Kahn46Aux.Kahn46Greedy`: every hypergraph `H`
with edge sizes at most `r` and maximum vertex degree at most `M` admits a proper
list edge-colouring whenever every edge list has size at least `r * M + 1`.

Each edge `e ∈ H` meets at most `∑ v ∈ e, vertexDegree H v ≤ r * M` other edges
of `H`, so colouring `H` greedily one edge at a time always leaves at least one
available colour in `lists e`.
-/

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46Greedy

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Kahn46Aux
open scoped BigOperators

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma card_edgeNB_le {H : Finset (Finset V)} {r M : ℕ}
    (hr : ∀ e ∈ H, e.card ≤ r) (hM : maxDegree H ≤ M) {e : Finset V} (he : e ∈ H) :
    (edgeNB H e).card ≤ r * M := by
  have hsub : edgeNB H e ⊆ e.biUnion (fun v => H.filter (fun f => v ∈ f)) := by
    intro f hf
    rw [edgeNB, Finset.mem_filter] at hf
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hf.2.2
    rw [Finset.mem_inter] at hv
    rw [Finset.mem_biUnion]
    exact ⟨v, hv.1, Finset.mem_filter.mpr ⟨hf.1, hv.2⟩⟩
  have hdeg : ∀ v : V, vertexDegree H v ≤ M := fun v =>
    le_trans (Finset.le_sup (f := fun u : V => vertexDegree H u) (Finset.mem_univ v)) hM
  calc (edgeNB H e).card
      ≤ (e.biUnion (fun v => H.filter (fun f => v ∈ f))).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ e, (H.filter (fun f => v ∈ f)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ e, M := Finset.sum_le_sum (fun v _ => hdeg v)
    _ = e.card * M := by simp
    _ ≤ r * M := Nat.mul_le_mul_right M (hr e he)

private lemma greedy_subset {H : Finset (Finset V)} {r M : ℕ}
    (hr : ∀ e ∈ H, e.card ≤ r) (hM : maxDegree H ≤ M)
    (lists : {e // e ∈ H} → Finset ℕ)
    (hlists : ∀ e, r * M + 1 ≤ (lists e).card) :
    ∀ S : Finset (Finset V), ∀ hSH : S ⊆ H,
      ∃ phi : {e // e ∈ S} → ℕ,
        (∀ e : {e // e ∈ S}, phi e ∈ lists ⟨e.1, hSH e.2⟩) ∧
        IsProperColouringGen S phi := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun e => (Finset.not_mem_empty e.1 e.2).elim, ?_, ?_⟩
    · intro e; exact (Finset.not_mem_empty e.1 e.2).elim
    · intro e; exact (Finset.not_mem_empty e.1 e.2).elim
  | @insert a T ha ih =>
    intro hTH
    have hT_sub : T ⊆ H := Finset.Subset.trans (Finset.subset_insert a T) hTH
    have haH : a ∈ H := hTH (Finset.mem_insert_self a T)
    obtain ⟨phiT, hmemT, hpropT⟩ := ih hT_sub
    let nbT : Finset {e // e ∈ T} := T.attach.filter (fun x => a ∩ x.1 ≠ ∅)
    let forb : Finset ℕ := nbT.image phiT
    have hforb_le : forb.card ≤ r * M := by
      have h1 : forb.card ≤ nbT.card := Finset.card_image_le
      have himg : nbT.image Subtype.val ⊆ edgeNB H a := by
        intro f hf
        rw [Finset.mem_image] at hf
        rcases hf with ⟨x, hx, rfl⟩
        rw [Finset.mem_filter] at hx
        rw [edgeNB, Finset.mem_filter]
        refine ⟨hT_sub x.2, fun hxa => ha (hxa ▸ x.2), hx.2⟩
      have h2 : nbT.card ≤ (edgeNB H a).card := by
        calc nbT.card
            = (nbT.image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ (edgeNB H a).card := Finset.card_le_card himg
      exact le_trans (le_trans h1 h2) (card_edgeNB_le hr hM haH)
    have hdiff_ne : (lists ⟨a, haH⟩ \ forb).Nonempty := by
      apply Finset.card_pos.mp
      have h1 := hlists ⟨a, haH⟩
      have h2 := Finset.le_card_sdiff forb (lists ⟨a, haH⟩)
      omega
    obtain ⟨c, hc⟩ := hdiff_ne
    rw [Finset.mem_sdiff] at hc
    let phi : {e // e ∈ insert a T} → ℕ := fun e =>
      if h : e.1 = a then c else phiT ⟨e.1, (Finset.mem_insert.mp e.2).resolve_left h⟩
    refine ⟨phi, ?_, ?_⟩
    · intro e
      by_cases he : e.1 = a
      · simp only [phi, he, ↓reduceDIte]
        exact hc.1
      · simp only [phi, he, ↓reduceDIte]
        exact hmemT ⟨e.1, (Finset.mem_insert.mp e.2).resolve_left he⟩
    · intro x y hxy hinter
      by_cases hx : x.1 = a <;> by_cases hy : y.1 = a
      · exact (hxy (Subtype.ext (hx.trans hy.symm))).elim
      · simp only [phi, hx, hy, ↓reduceDIte]
        intro hceq
        have hyT : y.1 ∈ T := (Finset.mem_insert.mp y.2).resolve_left hy
        have hmem_forb : phiT ⟨y.1, hyT⟩ ∈ forb := by
          rw [Finset.mem_image]
          refine ⟨⟨y.1, hyT⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
          rw [hx] at hinter
          exact hinter
        exact hc.2 (hceq ▸ hmem_forb)
      · simp only [phi, hx, hy, ↓reduceDIte]
        intro hceq
        have hxT : x.1 ∈ T := (Finset.mem_insert.mp x.2).resolve_left hx
        have hmem_forb : phiT ⟨x.1, hxT⟩ ∈ forb := by
          rw [Finset.mem_image]
          refine ⟨⟨x.1, hxT⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
          rw [hy] at hinter
          simpa [Finset.inter_comm] using hinter
        exact hc.2 (hceq.symm ▸ hmem_forb)
      · simp only [phi, hx, hy, ↓reduceDIte]
        exact hpropT ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
          ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left hy⟩
          (fun h => hxy (Subtype.ext (Subtype.mk.inj h))) hinter

end Helpers

/-- Proof of the finite-degree greedy list-colouring fallback `Kahn46Greedy`. -/
theorem kahn46_greedy : Kahn46Greedy := by
  intro r _hr2 M V _ _ H _hH hr hM lists hlists
  have hlists_nat : ∀ e : {e // e ∈ H}, r * M + 1 ≤ (lists e).card := fun e => by
    exact_mod_cast hlists e
  exact greedy_subset hr hM lists hlists_nat H (Finset.Subset.refl H)

end ErdosFaberLovasz.Impl.Thm61.Kahn46Greedy
