import Mathlib
import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11A1

/-!
# Section 11 (Case A1, Steps 4--9)

Formalizes Steps 4--9 of Section 11 (Type A1, non-full case) of
Kang--Kelly--Kühn--Methuku--Osthus (arXiv:2101.04698v3, pp. 40--44):
given `A1Data p n`, produces `A1Final p n` using Lemma 7.13 (Step 4),
Lemma 7.12 (Step 5), Lemma 10.6 and Lemma 8.2 (Step 6), Lemma 8.3 (Step 7),
and the degree bounds F1, F3, UC1, UC2, UC4 (Steps 8--9).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Steps49

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Sec11A1

section BasicHelpers

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma finsetDeg_mono {H1 H2 : Finset (Finset V)} (h : H1 ⊆ H2) (w : V) :
    finsetDeg H1 w ≤ finsetDeg H2 w :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

private lemma finsetDeg_le_card_sub_one {H : Finset (Finset V)}
    (hlin : IsLinearHypergraph H) (h2 : ∀ e ∈ H, 2 ≤ e.card) (w : V) :
    finsetDeg H w ≤ Fintype.card V - 1 := by
  classical
  let E := H.filter (fun e => w ∈ e)
  have hne : ∀ e ∈ E, (e.erase w).Nonempty := by
    intro e he
    rw [Finset.mem_filter] at he
    have hc : 2 ≤ e.card := h2 e he.1
    have hce : 1 ≤ (e.erase w).card := by
      rw [Finset.card_erase_of_mem he.2]; omega
    exact Finset.card_pos.mp (by omega)
  let f : Finset V → V := fun e => if h : (e.erase w).Nonempty then h.choose else w
  have hf_mem : ∀ e ∈ E, f e ∈ Finset.univ.erase w := by
    intro e he
    have h := hne e he
    simp only [f, dif_pos h, Finset.mem_erase]
    exact ⟨(Finset.mem_erase.mp h.choose_spec).1, Finset.mem_univ _⟩
  have hf_inj : Set.InjOn f (E : Set (Finset V)) := by
    intro e1 he1 e2 he2 heq
    have h1 := hne e1 he1
    have h2' := hne e2 he2
    simp only [f, dif_pos h1, dif_pos h2'] at heq
    by_contra hne_e
    have hm1 : h1.choose ∈ e1.erase w := h1.choose_spec
    have hm2 : h2'.choose ∈ e2.erase w := h2'.choose_spec
    rw [← heq] at hm2
    have hsub : ({w, h1.choose} : Finset V) ⊆ e1 ∩ e2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_inter]
      rcases hx with rfl | rfl
      · exact ⟨(Finset.mem_filter.mp he1).2, (Finset.mem_filter.mp he2).2⟩
      · exact ⟨(Finset.mem_erase.mp hm1).2, (Finset.mem_erase.mp hm2).2⟩
    have hc2 : 2 ≤ (e1 ∩ e2).card := by
      calc 2 = ({w, h1.choose} : Finset V).card := by
            rw [Finset.card_pair (Ne.symm (Finset.mem_erase.mp hm1).1)]
        _ ≤ (e1 ∩ e2).card := Finset.card_le_card hsub
    have hle1 := hlin (Finset.mem_filter.mp he1).1 (Finset.mem_filter.mp he2).1 hne_e
    omega
  have hcard := Finset.card_le_card_of_injOn f hf_mem hf_inj
  rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ] at hcard
  exact hcard

private lemma count_large_incident_le {H : Finset (Finset V)} {r0 : ℕ}
    (hlin : IsLinearHypergraph H) (w : V) :
    ((H.filter (fun e => r0 < e.card ∧ w ∈ e)).card : ℝ) * (r0 : ℝ) ≤ (Fintype.card V : ℝ) := by
  classical
  let E := H.filter (fun e => r0 < e.card ∧ w ∈ e)
  have hdisj : Set.PairwiseDisjoint (E : Set (Finset V)) (fun e => e.erase w) := by
    intro e1 he1 e2 he2 hne
    change Disjoint (e1.erase w) (e2.erase w)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxw : x ≠ w := (Finset.mem_erase.mp hx1).1
    have hsub : ({w, x} : Finset V) ⊆ e1 ∩ e2 := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Finset.mem_inter]
      rcases hy with rfl | rfl
      · exact ⟨(Finset.mem_filter.mp he1).2.2, (Finset.mem_filter.mp he2).2.2⟩
      · exact ⟨(Finset.mem_erase.mp hx1).2, (Finset.mem_erase.mp hx2).2⟩
    have hc2 : 2 ≤ (e1 ∩ e2).card := by
      calc 2 = ({w, x} : Finset V).card := by rw [Finset.card_pair hxw.symm]
        _ ≤ (e1 ∩ e2).card := Finset.card_le_card hsub
    have hle1 := hlin (Finset.mem_filter.mp he1).1 (Finset.mem_filter.mp he2).1 hne
    omega
  have hsum : ∑ e ∈ E, (e.erase w).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  have hlb : E.card * r0 ≤ ∑ e ∈ E, (e.erase w).card := by
    calc E.card * r0 = ∑ _e ∈ E, r0 := by simp
      _ ≤ ∑ e ∈ E, (e.erase w).card := by
        apply Finset.sum_le_sum
        intro e he
        rw [Finset.mem_filter] at he
        rw [Finset.card_erase_of_mem he.2.2]
        omega
  exact_mod_cast le_trans hlb hsum

private lemma vertsOf_colourClass {m : ℕ} (S : Finset (Finset V))
    (φ : {e // e ∈ S} → Fin m) (c : Fin m) :
    vertsOf (colourClass S φ c) = cover S φ c := by
  classical
  ext v
  simp only [vertsOf, colourClass, cover, Finset.mem_biUnion, id_eq, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, ⟨⟨e', he'⟩, hφ, rfl⟩, hv⟩
    exact ⟨⟨e', he'⟩, hφ, hv⟩
  · rintro ⟨e, hφ, hv⟩
    exact ⟨e.1, ⟨e, hφ, rfl⟩, hv⟩

private lemma isMatching_colourClass {m : ℕ} {S : Finset (Finset V)}
    {φ : {e // e ∈ S} → Fin m} (hφ : IsProperColouring S φ) (c : Fin m) :
    IsMatching (colourClass S φ c) := by
  intro e he f hf hne
  rw [mem_colourClass_iff] at he hf
  rcases he with ⟨heS, hec⟩
  rcases hf with ⟨hfS, hfc⟩
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne_int
  have hsub_ne : (⟨e, heS⟩ : {x // x ∈ S}) ≠ ⟨f, hfS⟩ := fun h => hne (congrArg Subtype.val h)
  exact hφ ⟨e, heS⟩ ⟨f, hfS⟩ hsub_ne hne_int (hec.trans hfc.symm)

private lemma colourClass_disjoint {m : ℕ} (S : Finset (Finset V))
    (φ : {e // e ∈ S} → Fin m) {c1 c2 : Fin m} (hne : c1 ≠ c2) :
    Disjoint (colourClass S φ c1) (colourClass S φ c2) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [mem_colourClass_iff] at he1 he2
  rcases he1 with ⟨heS, h1⟩
  rcases he2 with ⟨_, h2⟩
  exact hne (h1.symm.trans h2)

private lemma colourClass_card_eq_classCard {m : ℕ} (S : Finset (Finset V))
    (φ : {e // e ∈ S} → Fin m) (c : Fin m) :
    (colourClass S φ c).card = classCard S φ c := by
  classical
  unfold colourClass classCard
  exact Finset.card_image_of_injective _ Subtype.val_injective

private lemma multiGraphPart_val (H : Finset (Finset V)) :
    multiGraphPart H.val = graphPart H := by
  ext e
  simp [multiGraphPart, graphPart]

private lemma multiGraphPart_regularised (H : Finset (Finset V)) :
    multiGraphPart (regularisedHypergraph H) = graphPart H := by
  ext e
  simp only [multiGraphPart, regularisedHypergraph, graphPart, Multiset.mem_toFinset,
    Multiset.mem_filter, Multiset.mem_add, Finset.mem_val, Finset.mem_filter,
    Multiset.mem_sum, Finset.mem_univ, true_and, Multiset.mem_replicate]
  constructor
  · rintro ⟨h1 | ⟨w, _, rfl⟩, hc⟩
    · exact ⟨h1, hc⟩
    · simp at hc
  · rintro ⟨h1, hc⟩
    exact ⟨Or.inl h1, hc⟩

private lemma isLinearMultiHypergraph_regularised {H : Finset (Finset V)}
    (hlin : IsLinearHypergraph H) :
    IsLinearMultiHypergraph (regularisedHypergraph H) := by
  have hmem : ∀ e ∈ regularisedHypergraph H, e ∈ H ∨ ∃ w : V, e = {w} := by
    intro e he
    simp only [regularisedHypergraph, Multiset.mem_add, Finset.mem_val, Multiset.mem_sum,
      Finset.mem_univ, true_and, Multiset.mem_replicate] at he
    rcases he with h1 | ⟨w, _, rfl⟩
    · exact Or.inl h1
    · exact Or.inr ⟨w, rfl⟩
  constructor
  · intro e he hc
    simp only [regularisedHypergraph, Multiset.count_add, Multiset.count_sum']
    have hsing : ∀ w : V, Multiset.count e
        (Multiset.replicate (Fintype.card V - 3 - finsetDeg H w) ({w} : Finset V)) = 0 := by
      intro w
      rw [Multiset.count_replicate]
      split_ifs with h
      · subst h; simp at hc
      · rfl
    simp [hsing, Multiset.nodup_iff_count_le_one.mp H.nodup e]
  · intro e he f hf hne
    rcases hmem e he with heH | ⟨w, rfl⟩
    · rcases hmem f hf with hfH | ⟨w', rfl⟩
      · exact hlin heH hfH hne
      · exact le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
    · exact le_trans (Finset.card_le_card Finset.inter_subset_left) (by simp)

private lemma isAbsorber_regularised {ρ γ ξ ε : ℝ} {H : Finset (Finset V)}
    {Fam R : Finset (Finset V)} (h : IsAbsorber ρ γ ξ ε H.val Fam R) :
    IsAbsorber ρ γ ξ ε (regularisedHypergraph H) Fam R := by
  simpa only [IsAbsorber, multiGraphPart_regularised, multiGraphPart_val] using h

private lemma isAbsorber_mono_fam {ρ γ ξ ε : ℝ} {H : Multiset (Finset V)}
    {Fam1 Fam2 R : Finset (Finset V)} (hsub : Fam1 ⊆ Fam2)
    (h : IsAbsorber ρ γ ξ ε H Fam2 R) :
    IsAbsorber ρ γ ξ ε H Fam1 R := by
  rcases h with ⟨hR, htyp, hreg⟩
  exact ⟨hR, fun X hX => htyp X (hsub hX), hreg⟩

private lemma card_nbrs_sdiff_le {R1 R2 : Finset (Finset V)} (_hsub : R2 ⊆ R1) (v : V) :
    (nbrs R1 v \ nbrs R2 v).card ≤ finsetDeg (R1 \ R2) v := by
  classical
  have hmap : ∀ u ∈ nbrs R1 v \ nbrs R2 v,
      ({v, u} : Finset V) ∈ (R1 \ R2).filter (fun e => v ∈ e) := by
    intro u hu
    rw [Finset.mem_sdiff, nbrs, nbrs, Finset.mem_filter, Finset.mem_filter] at hu
    rcases hu with ⟨⟨_, huv, h1⟩, h2⟩
    rw [Finset.mem_filter, Finset.mem_sdiff]
    refine ⟨⟨h1, fun hmem => h2 ⟨Finset.mem_univ _, huv, hmem⟩⟩, by simp⟩
  have hinj : Set.InjOn (fun u : V => ({v, u} : Finset V))
      ((nbrs R1 v \ nbrs R2 v : Finset V) : Set V) := by
    intro u1 hu1 u2 hu2 heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_sdiff, nbrs, Finset.mem_filter] at hu1
    have h1 : u1 ∈ ({v, u2} : Finset V) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl
    · exact absurd rfl hu1.1.2.1
    · rfl
  exact Finset.card_le_card_of_injOn _ hmap hinj

/-- Observation 7.4: deleting a bounded-degree subgraph from an absorber preserves
absorber properties with a small increase in the typicality error. -/
private lemma isAbsorber_sub_of_deg_le {ρ γ γ' ξ ε d : ℝ} {H : Finset (Finset V)}
    {Fam R R' : Finset (Finset V)} (habs : IsAbsorber ρ γ ξ ε H.val Fam R)
    (hsub : R' ⊆ R) (hdeg : ∀ v : V, (finsetDeg (R \ R') v : ℝ) ≤ d)
    (hγ : γ * (Fintype.card V : ℝ) + d ≤ γ' * (Fintype.card V : ℝ)) :
    IsAbsorber ρ γ' ξ ε H.val Fam R' := by
  rcases habs with ⟨hRG', htyp, hreg⟩
  refine ⟨Finset.Subset.trans hsub hRG', ?_, ?_⟩
  · intro X hX v
    have ⟨ht1, ht2⟩ := htyp X hX v
    have hnbr_sub : nbrs R' v ⊆ nbrs R v := by
      intro u hu
      simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨hu.1, hsub hu.2⟩
    have hdiff_le : ((nbrs R v \ nbrs R' v).card : ℝ) ≤ d :=
      le_trans (Nat.cast_le.mpr (card_nbrs_sdiff_le hsub v)) (hdeg v)
    constructor
    · have hsub_i : nbrs R' v ∩ X ⊆ nbrs R v ∩ X := Finset.inter_subset_inter_right hnbr_sub
      have hsdiff_sub : (nbrs R v ∩ X) \ (nbrs R' v ∩ X) ⊆ nbrs R v \ nbrs R' v := by
        intro u hu
        simp only [Finset.mem_sdiff, Finset.mem_inter] at hu ⊢
        exact ⟨hu.1.1, fun h => hu.2 ⟨h, hu.1.2⟩⟩
      have hc_eq : ((nbrs R v ∩ X) \ (nbrs R' v ∩ X)).card + (nbrs R' v ∩ X).card =
          (nbrs R v ∩ X).card := Finset.card_sdiff_add_card_eq_card hsub_i
      have hc_diff : (((nbrs R v ∩ X) \ (nbrs R' v ∩ X)).card : ℝ) ≤ d :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card hsdiff_sub)) hdiff_le
      have hcast : (((nbrs R v ∩ X) \ (nbrs R' v ∩ X)).card : ℝ) +
          ((nbrs R' v ∩ X).card : ℝ) = ((nbrs R v ∩ X).card : ℝ) := by
        exact_mod_cast hc_eq
      rw [abs_le] at ht1 ⊢
      constructor <;> linarith
    · have hsub_s : nbrs R' v \ X ⊆ nbrs R v \ X :=
        Finset.sdiff_subset_sdiff hnbr_sub Finset.Subset.rfl
      have hsdiff_sub : (nbrs R v \ X) \ (nbrs R' v \ X) ⊆ nbrs R v \ nbrs R' v := by
        intro u hu
        simp only [Finset.mem_sdiff] at hu ⊢
        exact ⟨hu.1.1, fun h => hu.2 ⟨h, hu.1.2⟩⟩
      have hc_eq : ((nbrs R v \ X) \ (nbrs R' v \ X)).card + (nbrs R' v \ X).card =
          (nbrs R v \ X).card := Finset.card_sdiff_add_card_eq_card hsub_s
      have hc_diff : (((nbrs R v \ X) \ (nbrs R' v \ X)).card : ℝ) ≤ d :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card hsdiff_sub)) hdiff_le
      have hcast : (((nbrs R v \ X) \ (nbrs R' v \ X)).card : ℝ) +
          ((nbrs R' v \ X).card : ℝ) = ((nbrs R v \ X).card : ℝ) := by
        exact_mod_cast hc_eq
      rw [abs_le] at ht2 ⊢
      constructor <;> linarith
  · intro S T hdisj hS hT
    have hle : (crossEdges (incidentSubgraph (multiGraphPart H.val)
        (highDegVerts (multiGraphPart H.val) ε (Fintype.card V))) S T ∩ R').card ≤
        (crossEdges (incidentSubgraph (multiGraphPart H.val)
        (highDegVerts (multiGraphPart H.val) ε (Fintype.card V))) S T ∩ R).card :=
      Finset.card_le_card (Finset.inter_subset_inter_left hsub)
    exact le_trans (Nat.cast_le.mpr hle) (hreg S T hdisj hS hT)

/-- If `H` already admits a proper `n`-edge-colouring, `A1Final` holds with `k = n` and `R = ∅`. -/
private lemma a1Final_of_properEdgeColoring {H : Finset (Finset V)} {n : ℕ}
    (hcol : HasProperEdgeColoring H n) :
    ∃ (k : ℕ) (R : Finset (Finset V)) (M : Fin k → Finset (Finset V)),
      k ≤ n ∧ R ⊆ graphPart H ∧ (∀ i, IsMatching (M i)) ∧ (∀ i, M i ⊆ H) ∧
      (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧ (∀ i, Disjoint (M i) R) ∧
      (∀ e ∈ H, e ∈ R ∨ ∃ i, e ∈ M i) ∧ (∀ w : V, finsetDeg R w ≤ n - k - 1) := by
  classical
  rcases hcol with ⟨ψ, hψ⟩
  refine ⟨n, ∅, fun c => colourClass H ψ c, le_rfl, Finset.empty_subset _,
    fun c => isMatching_colourClass hψ c,
    fun c => colourClass_subset H ψ c,
    fun c1 c2 hne => colourClass_disjoint H ψ hne,
    fun _ => Finset.disjoint_empty_right _,
    fun e he => Or.inr ⟨ψ ⟨e, he⟩, (mem_colourClass_iff H ψ _ e).mpr ⟨he, rfl⟩⟩,
    fun w => by simp [finsetDeg]⟩

private lemma finsetDeg_le_of_matching_union {ι : Type} [DecidableEq ι]
    {S : Finset ι} {M : ι → Finset (Finset V)} (hM : ∀ i ∈ S, IsMatching (M i)) (w : V) :
    finsetDeg (S.biUnion M) w ≤ S.card := by
  classical
  calc finsetDeg (S.biUnion M) w
      = ((S.biUnion M).filter (fun e => w ∈ e)).card := rfl
    _ = (S.biUnion (fun i => (M i).filter (fun e => w ∈ e))).card := by
        congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨i, hi, he⟩, hw⟩; exact ⟨i, hi, he, hw⟩
        · rintro ⟨i, hi, he, hw⟩; exact ⟨⟨i, hi, he⟩, hw⟩
    _ ≤ ∑ i ∈ S, ((M i).filter (fun e => w ∈ e)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, 1 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.card_le_one]
        intro e1 he1 e2 he2
        rw [Finset.mem_filter] at he1 he2
        by_contra hne
        exact Finset.disjoint_left.mp (hM i hi e1 he1.1 e2 he2.1 hne) he1.2 he2.2
    _ = S.card := by simp

private lemma card_sdiff_biUnion_le {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (A : Finset α) (I : Finset ι) (B : ι → Finset α) :
    A.card ≤ (A \ I.biUnion B).card + ∑ i ∈ I, (B i).card := by
  have hsub : A ⊆ (A \ I.biUnion B) ∪ I.biUnion B := by
    intro x hx
    by_cases hxB : x ∈ I.biUnion B
    · exact Finset.mem_union_right _ hxB
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxB⟩)
  calc A.card ≤ ((A \ I.biUnion B) ∪ I.biUnion B).card := Finset.card_le_card hsub
    _ ≤ (A \ I.biUnion B).card + (I.biUnion B).card := Finset.card_union_le _ _
    _ ≤ (A \ I.biUnion B).card + ∑ i ∈ I, (B i).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _

/-- Key degree accounting lemma (11.24): relates `finsetDeg R w` to `finsetDeg H w`,
the number of matchings `k`, the number of misses `m(w)` in `Mstar`, and the singleton
budget `n - 3 - finsetDeg H w`. -/
private lemma deg_accounting_1124 {k : ℕ} {H R : Finset (Finset V)}
    {M Mstar : Fin k → Finset (Finset V)}
    (h2 : ∀ e ∈ H, 2 ≤ e.card)
    (hR : R ⊆ H)
    (hM_sub : ∀ i, M i ⊆ H)
    (hM_disj : ∀ i j, i ≠ j → Disjoint (M i) (M j))
    (hMR_disj : ∀ i, Disjoint (M i) R)
    (hM_eq : ∀ i, M i = (Mstar i).filter (fun e => 2 ≤ e.card))
    (hMstar_le : (∑ i : Fin k, (Mstar i).val) ≤ regularisedHypergraph H)
    (hMstar_sub_reg : ∀ i, ∀ e ∈ Mstar i, 2 ≤ e.card ∨ ∃ u : V, e = {u})
    (w : V) :
    finsetDeg R w + k ≤
      finsetDeg H w +
      (Finset.univ.filter (fun i : Fin k => w ∉ vertsOf (Mstar i))).card +
      (Fintype.card V - 3 - finsetDeg H w) := by
  classical
  let Icov := Finset.univ.filter (fun i : Fin k => w ∈ vertsOf (M i))
  let Isin := Finset.univ.filter (fun i : Fin k => w ∉ vertsOf (M i) ∧ w ∈ vertsOf (Mstar i))
  let Imiss := Finset.univ.filter (fun i : Fin k => w ∉ vertsOf (Mstar i))
  have hk_le : k ≤ Icov.card + Isin.card + Imiss.card := by
    have hunion : (Finset.univ : Finset (Fin k)) ⊆ Icov ∪ Isin ∪ Imiss := by
      intro i _
      simp only [Finset.mem_union, Icov, Isin, Imiss, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : w ∈ vertsOf (M i)
      · exact Or.inl (Or.inl h1)
      · by_cases h2' : w ∈ vertsOf (Mstar i)
        · exact Or.inl (Or.inr ⟨h1, h2'⟩)
        · exact Or.inr h2'
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
      _ ≤ (Icov ∪ Isin ∪ Imiss).card := Finset.card_le_card hunion
      _ ≤ (Icov ∪ Isin).card + Imiss.card := Finset.card_union_le _ _
      _ ≤ Icov.card + Isin.card + Imiss.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  -- Bound 1: `finsetDeg R w + Icov.card ≤ finsetDeg H w`
  have hbound1 : finsetDeg R w + Icov.card ≤ finsetDeg H w := by
    have hpick : ∀ i ∈ Icov, ∃ e ∈ M i, w ∈ e := by
      intro i hi
      rw [Finset.mem_filter] at hi
      simpa [vertsOf] using hi.2
    let f : Fin k → Finset V := fun i =>
      if h : ∃ e ∈ M i, w ∈ e then h.choose else ∅
    have hf_mem : ∀ i ∈ Icov,
        f i ∈ (H.filter (fun e => w ∈ e)) \ (R.filter (fun e => w ∈ e)) := by
      intro i hi
      have h := hpick i hi
      simp only [f, dif_pos h, Finset.mem_sdiff, Finset.mem_filter]
      have hmem : h.choose ∈ M i := h.choose_spec.1
      have hw : w ∈ h.choose := h.choose_spec.2
      refine ⟨⟨hM_sub i hmem, hw⟩, ?_⟩
      intro hR'
      exact Finset.disjoint_left.mp (hMR_disj i) hmem hR'.1
    have hf_inj : Set.InjOn f (Icov : Set (Fin k)) := by
      intro i hi j hj heq
      have h1 := hpick i hi
      have h2' := hpick j hj
      simp only [f, dif_pos h1, dif_pos h2'] at heq
      by_contra hne
      have hm1 : h1.choose ∈ M i := h1.choose_spec.1
      have hm2 : h2'.choose ∈ M j := h2'.choose_spec.1
      rw [← heq] at hm2
      exact Finset.disjoint_left.mp (hM_disj i j hne) hm1 hm2
    have hIcov : Icov.card ≤ ((H.filter (fun e => w ∈ e)) \ (R.filter (fun e => w ∈ e))).card :=
      Finset.card_le_card_of_injOn f hf_mem hf_inj
    have hsubR : R.filter (fun e => w ∈ e) ⊆ H.filter (fun e => w ∈ e) :=
      Finset.filter_subset_filter _ hR
    have hsumR := Finset.card_sdiff_add_card_eq_card hsubR
    unfold finsetDeg
    omega
  -- Bound 2: `Isin.card ≤ Fintype.card V - 3 - finsetDeg H w`
  have hbound2 : Isin.card ≤ Fintype.card V - 3 - finsetDeg H w := by
    have hsing_in : ∀ i ∈ Isin, ({w} : Finset V) ∈ Mstar i := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rcases Finset.mem_biUnion.mp hi.2.2 with ⟨e, heM, hwe⟩
      rcases hMstar_sub_reg i e heM with hc2 | ⟨u, rfl⟩
      · exfalso
        apply hi.2.1
        rw [vertsOf, Finset.mem_biUnion]
        refine ⟨e, ?_, hwe⟩
        rw [hM_eq i, Finset.mem_filter]
        exact ⟨heM, hc2⟩
      · have hwu : w = u := Finset.mem_singleton.mp hwe
        rw [hwu]
        exact heM
    have hcount_le : Isin.card ≤ Multiset.count ({w} : Finset V) (∑ i : Fin k, (Mstar i).val) := by
      rw [Multiset.count_sum']
      calc Isin.card = ∑ _i ∈ Isin, 1 := by simp
        _ ≤ ∑ i ∈ Isin, Multiset.count ({w} : Finset V) (Mstar i).val := by
            apply Finset.sum_le_sum
            intro i hi
            exact Multiset.one_le_count_iff_mem.mpr (hsing_in i hi)
        _ ≤ ∑ i : Fin k, Multiset.count ({w} : Finset V) (Mstar i).val :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hnotmemH : ({w} : Finset V) ∉ H := by
      intro hmem
      have := h2 {w} hmem
      simp at this
    have hcount_H : Multiset.count ({w} : Finset V) H.val = 0 :=
      Multiset.count_eq_zero.mpr hnotmemH
    have hcount_reg : Multiset.count ({w} : Finset V) (regularisedHypergraph H) =
        Fintype.card V - 3 - finsetDeg H w := by
      simp only [regularisedHypergraph, Multiset.count_add, hcount_H, zero_add, Multiset.count_sum']
      rw [Finset.sum_eq_single w]
      · simp
      · intro u _ hu
        rw [Multiset.count_replicate]
        split_ifs with h
        · exfalso; apply hu
          have hmem : u ∈ ({w} : Finset V) := by rw [← h]; exact Finset.mem_singleton_self u
          exact Finset.mem_singleton.mp hmem
        · rfl
      · intro hw; exact absurd (Finset.mem_univ w) hw
    calc Isin.card ≤ Multiset.count ({w} : Finset V) (∑ i : Fin k, (Mstar i).val) := hcount_le
      _ ≤ Multiset.count ({w} : Finset V) (regularisedHypergraph H) :=
          Multiset.count_le_of_le _ hMstar_le
      _ = Fintype.card V - 3 - finsetDeg H w := hcount_reg
  change finsetDeg R w + k ≤ finsetDeg H w + Imiss.card + (Fintype.card V - 3 - finsetDeg H w)
  omega

private lemma sum_val_le_of_pairwise_disjoint {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Finset (Finset V)} {M : ι → Finset (Finset V)}
    (hsub : ∀ i, M i ⊆ H)
    (hdisj : ∀ i j, i ≠ j → Disjoint (M i) (M j)) :
    (∑ i : ι, (M i).val) ≤ H.val := by
  rw [Multiset.le_iff_count]
  intro e
  rw [Multiset.count_sum']
  by_cases he : e ∈ H
  · rw [Multiset.count_eq_one_of_mem H.nodup he]
    by_cases hex : ∃ i : ι, e ∈ M i
    · rcases hex with ⟨i0, hi0⟩
      rw [Finset.sum_eq_single i0]
      · exact le_of_eq (Multiset.count_eq_one_of_mem (M i0).nodup hi0)
      · intro j _ hne
        have hnot : e ∉ M j := fun hj => Finset.disjoint_left.mp (hdisj i0 j hne.symm) hi0 hj
        exact Multiset.count_eq_zero.mpr hnot
      · intro h; exact absurd (Finset.mem_univ i0) h
    · push_neg at hex
      have h0 : ∑ i : ι, Multiset.count e (M i).val = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact Multiset.count_eq_zero.mpr (hex i)
      omega
  · have h0 : ∑ i : ι, Multiset.count e (M i).val = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact Multiset.count_eq_zero.mpr (fun hm => he (hsub i hm))
    omega

private lemma mem_sum_val_iff {ι : Type} [Fintype ι] {M : ι → Finset (Finset V)}
    {e : Finset V} :
    e ∈ (∑ i : ι, (M i).val) ↔ ∃ i : ι, e ∈ M i := by
  simp [Multiset.mem_sum]

private lemma rpow_two_thirds_le_half (n : ℕ) (hn : 8 ≤ n) :
    ((n : ℝ) ^ ((2 : ℝ) / 3)) ≤ (n : ℝ) / 2 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := (Nat.cast_nonneg (α := ℝ) n)
  have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (((n : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ)) ≤ ((n : ℝ) / 2) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hn0]
    norm_num
    nlinarith
  have hnonneg2 : 0 ≤ (n : ℝ) / 2 := by linarith
  by_contra hlt
  push_neg at hlt
  have hpow : ((n : ℝ) / 2) ^ (3 : ℕ) < ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ hlt hnonneg2 (by norm_num)
  linarith

end BasicHelpers

section FixedParams

/-- Instantiated theorem handles for Steps 4--7 at fixed `(p, n)`. -/
private structure StepHandles (p : EFLParams) (n : ℕ) : Prop where
  h713 :
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ H : Finset (Finset V), IsLinearHypergraph H → (∀ e ∈ H, 2 ≤ e.card) →
    ∀ e ∈ H, p.β * (n : ℝ) / 4 ≤ (e.card : ℝ) →
      (∃ M' : Finset (Finset V),
        IsMatching M' ∧ e ∈ M' ∧ M' \ {e} ⊆ graphPart H ∧
        degEqVerts H (n - 1) ⊆ vertsOf M' ∧
        (degEqVerts H (n - 2) \ vertsOf M').card ≤ 5) ∨
      HasProperEdgeColoring H n
  h712 :
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ H : Finset (Finset V), IsLinearHypergraph H →
    ∀ R : Finset (Finset V), R ⊆ graphPart H →
    let U := highDegVerts (graphPart H) p.ε1 n
    ∀ S : Finset V, S ⊆ U →
      ((1 - 10 * p.ε1) * (n : ℝ) < (U.card : ℝ) →
        (3 * p.γ1 / 2 + p.ε1) * (n : ℝ) < (S.card : ℝ)) →
    ∀ k : ℕ, (k : ℝ) ≤ (3 * p.γ1 / 2) * (n : ℝ) →
    ∀ N : Fin k → Finset (Finset V),
      IsEdgeDisjointMatchings H.val N →
      (∀ i, IsAbsorbableBySmall p.ρ1 p.ε1 (3 * p.γ1 / 2) p.κ p.ξ H.val (N i) R S ∨
        (IsAbsorbableByTyp p.ρ1 p.ε1 (3 * p.γ1 / 2) p.κ p.ξ H.val (N i) R S ∧
          ¬ IsDifficult p.ε1 H (N i))) →
      ∃ N' : Fin k → Finset (Finset V),
        IsEdgeDisjointMatchings H.val N' ∧
        (∀ i, N i ⊆ N' i ∧ N' i \ N i ⊆ R) ∧
        (if (U.card : ℝ) ≤ (1 - 10 * p.ε1) * (n : ℝ) then PerfectCoverage U N'
         else NearlyPerfectCoverage U S N')
  h106 :
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ H : Finset (Finset V), IsLinearHypergraph H →
    ∀ Fam : Finset (Finset V), Finset.univ ∈ Fam →
    ∀ Rres : Finset (Finset V),
      (IsReservoirA1 p.ρ1 p.ξ p.ε1 H Fam Rres ∨
       IsReservoirA2 p.ρ1 p.ξ p.ε1 H Fam Rres ∨
       (IsReservoirB p.ρ1 p.ξ p.ε1 H Fam Rres ∧ 3 * p.ρ1 ≤ p.ε1)) →
      ∃ s : V → ℕ,
        let H' := ((H.filter (fun e => e.card ≤ p.r1)) \ Rres).val +
          ∑ w : V, Multiset.replicate (s w) ({w} : Finset V)
        H' ≤ regularisedHypergraph H ∧
        ∀ w : V, |(multiDeg H' w : ℝ) - (1 - p.ρ1) * ((n : ℝ) - 1)| ≤
          (1 - p.ρ1) * (p.β / 2) * (n : ℝ)
  h82 :
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ D : ℕ, (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (D : ℝ) → (D : ℝ) ≤ (n : ℝ) →
    ∀ H : Multiset (Finset V), IsLinearMultiHypergraph H →
    let G := multiGraphPart H
    let U := highDegVerts G p.ε1 n
    ∀ S : Finset V, S ⊆ U →
      ((1 - 2 * p.ε1) * (n : ℝ) < (U.card : ℝ) →
        (D : ℝ) + (2 * p.γ1) * (n : ℝ) ≤ (S.card : ℝ)) →
    ∀ R : Finset (Finset V), R ⊆ G →
      (∃ Fam : Finset (Finset V), U ∈ Fam ∧ Finset.univ ∈ Fam ∧
        IsAbsorber p.ρ1 (2 * p.γ1) p.ξ p.ε1 H Fam R) →
    ∀ H' : Multiset (Finset V),
      (∀ e ∈ H', e.card ≤ p.r1) →
      (∀ w : V, |(multiDeg H' w : ℝ) - (D : ℝ)| ≤ (2 * p.β) * (D : ℝ)) →
    ∀ M : Fin D → Finset (Finset V),
      (∀ i, IsMatching (M i)) →
      (∑ i : Fin D, (M i).val) + H' + R.val ≤ H →
      (∀ i, ((vertsOf (M i)).card : ℝ) ≤ (2 * p.β) * (D : ℝ)) →
      (∀ e ∈ H', ((Finset.univ.filter (fun i => (e ∩ vertsOf (M i)).Nonempty)).card : ℝ) ≤
        (2 * p.β) * (D : ℝ)) →
      ∃ N : Fin D → Finset (Finset V),
        IsEdgeDisjointMatchings H N ∧
        (∀ i, M i ⊆ N i) ∧
        (∑ i : Fin D, (N i \ M i).val) ≤ H' + R.val ∧
        (∀ w : V,
          (((R.filter (fun e => w ∈ e)).filter (fun e => ∃ i, e ∈ N i)).card : ℝ) ≤
            (2 * p.γ1) * (D : ℝ) ∧
          ((multiDeg (H' - ∑ i : Fin D, (N i \ M i).val) w : ℕ) : ℝ) ≤
            (2 * p.γ1) * (D : ℝ)) ∧
        (if (U.card : ℝ) ≤ (1 - 2 * p.ε1) * (n : ℝ) then PerfectCoverage U N
         else NearlyPerfectCoverage U S N)
  h83 :
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ D : ℕ, (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (D : ℝ) → (D : ℝ) ≤ (n : ℝ) →
    ∀ H : Finset (Finset V), IsLinearHypergraph H →
    let G := graphPart H
    let U := highDegVerts G p.ε1 n
    ∀ k : ℕ, (10 * Real.sqrt p.γ1) * (D : ℝ) / 2 ≤ (k : ℝ) →
      (k : ℝ) ≤ (10 * Real.sqrt p.γ1) * (D : ℝ) →
    ∀ M : Fin k → Finset (Finset V),
      IsEdgeDisjointMatchings H.val M →
      (∀ i, ((vertsOf (M i)).card : ℝ) ≤ (10 * Real.sqrt p.γ1) * (n : ℝ) / 2) →
    ∀ R : Finset (Finset V), R ⊆ G → Disjoint R (Finset.univ.biUnion M) →
      IsAbsorber p.ρ1 (10 * (10 * Real.sqrt p.γ1)) p.ξ p.ε1 H.val ({Finset.univ, U} : Finset (Finset V)) R →
    ∀ Hrem : Finset (Finset V), Hrem ⊆ H →
      Disjoint Hrem R → Disjoint Hrem (Finset.univ.biUnion M) →
      (∀ w : V, (finsetDeg Hrem w : ℝ) ≤ (10 * Real.sqrt p.γ1) ^ 2 * (D : ℝ) / 20) →
      (∀ e ∈ Hrem, e.card ≤ p.r1) →
      (∀ e ∈ Hrem, ((Finset.univ.filter (fun i => (e ∩ vertsOf (M i)).Nonempty)).card : ℝ) ≤
        (10 * Real.sqrt p.γ1) ^ 2 * (D : ℝ) / 100) →
    ∀ S : Finset V, S ⊆ U →
      ((1 - 10 * p.ε1) * (n : ℝ) < (U.card : ℝ) →
        (10 * Real.sqrt p.γ1 + p.ε1) * (n : ℝ) < (S.card : ℝ)) →
      ∃ N : Fin k → Finset (Finset V),
        IsEdgeDisjointMatchings H.val N ∧
        (∀ i, M i ⊆ N i ∧ N i \ M i ⊆ Hrem ∪ R) ∧
        Hrem ⊆ Finset.univ.biUnion (fun i => N i \ M i) ∧
        (if (U.card : ℝ) ≤ (1 - 10 * p.ε1) * (n : ℝ) then PerfectCoverage U N
         else NearlyPerfectCoverage U S N)

/-- Parameter inequalities needed for Steps 4--9 at fixed `(p, n)`. -/
private structure StepParamBounds (p : EFLParams) (n : ℕ) : Prop where
  hρ1_pos : 0 < p.ρ1
  hρ1_le : p.ρ1 ≤ 1 / 4
  hε1_pos : 0 < p.ε1
  hε1_le : p.ε1 ≤ p.ρ1 / 40
  hγ1_pos : 0 < p.γ1
  hγ1_le_sqrt : Real.sqrt p.γ1 ≤ p.ρ1 * p.ε1 / 100
  hγ1_le_one : p.γ1 ≤ 1
  hβ_pos : 0 < p.β
  hβ_le : p.β ≤ p.γ1
  hr1_ge : 2 ≤ p.r1
  hξ_pos : 0 < p.ξ
  hξ_le_γ1 : p.ξ ≤ p.γ1 / 10
  hξ_le_ρε : p.ξ ≤ p.ρ1 * p.ε1 / 4
  hr0_pos : 1 ≤ p.r0
  hr0_large : 2 * (p.r1 : ℝ) / (p.r0 : ℝ) ≤ p.β / 2
  hn_ge : 64 ≤ n
  hn_γ1 : 8 / p.β + 10 ≤ p.γ1 * (n : ℝ) / 4
  hn_ρε : 1 ≤ p.ρ1 * p.ε1 * (n : ℝ) / 4
  hn_sqrtγ1 : 1 ≤ Real.sqrt p.γ1 * (n : ℝ)
  hn_β : 2 ≤ p.β * (n : ℝ) / 4
  hn_ε1 : 10 ≤ p.ε1 * (n : ℝ)

set_option maxHeartbeats 1200000 in
private theorem steps49_at_params (p : EFLParams) (n : ℕ)
    (hb : StepParamBounds p n) (hh : StepHandles p n) :
    A1Data p n → A1Final p n := by
  intro hdata V _ _ hcard H φ hlin h2 htypeA hnotfull
  classical
  -- Unpack `A1Data`
  obtain ⟨Cmed, Cdiff, Chuge, Cmain, Cbuff, Cfinal, Rres, Rabs,
    hφ_prop, hCmed_card, hMed_in, hCmed_cov, hNonMed_cov, hHuge_card1,
    hCunion, hCsum, _hCdisj, _hLarge_in, hT1,
    hCdiff_le1, _hCdiff_spec, hCdiff_iff, hCdiff_eq,
    hChuge_huge, hHuge_in, hChuge_diff_card,
    hCmain_card, hCbuff_card, _hCprev_lb, hCprev_ub,
    hClaim11, hClaim12, hRres, hRabs_sub, hRabs, hS_lb⟩ :=
    hdata hcard H φ hlin h2 htypeA hnotfull
  -- Shorthands
  let S0 := a1S0 p H
  let U := a1U p n H
  let G := graphPart H
  let S := a1S p n H
  let Fam := a1Fam p n H φ
  let D := A1D p n
  let D' := A1D' p n
  have hG_sub_H : G ⊆ H := Finset.filter_subset _ _
  have hRres_sub_G : Rres ⊆ G := hRres.1
  have hRabs_sub_G : Rabs ⊆ G := Finset.Subset.trans hRabs_sub hRres_sub_G
  have hRabs_sub_H : Rabs ⊆ H := Finset.Subset.trans hRabs_sub_G hG_sub_H
  have hU_mem_Fam : U ∈ Fam := by
    simp [Fam, a1Fam, U, a1U]
  have huniv_mem_Fam : (Finset.univ : Finset V) ∈ Fam := by
    simp [Fam, a1Fam]
  have hcov_union_Fam : ∀ c : Fin n, U ∪ cover S0 φ c ∈ Fam := by
    intro c
    simp only [Fam, a1Fam, a1U, S0, a1S0, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr ⟨c, Or.inl rfl⟩
  have hcov_sdiff_Fam : ∀ c : Fin n, U \ cover S0 φ c ∈ Fam := by
    intro c
    simp only [Fam, a1Fam, a1U, S0, a1S0, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr ⟨c, Or.inr rfl⟩
  -- Pairwise disjointness of the 6 colour sets from `hCsum` and `hCunion`
  have hdisj_all :
      Disjoint Cmed Cdiff ∧ Disjoint Cmed Chuge ∧ Disjoint Cmed Cmain ∧ Disjoint Cmed Cbuff ∧
      Disjoint Cmed Cfinal ∧ Disjoint Cdiff Chuge ∧ Disjoint Cdiff Cmain ∧ Disjoint Cdiff Cbuff ∧
      Disjoint Cdiff Cfinal ∧ Disjoint Chuge Cmain ∧ Disjoint Chuge Cbuff ∧ Disjoint Chuge Cfinal ∧
      Disjoint Cmain Cbuff ∧ Disjoint Cmain Cfinal ∧ Disjoint Cbuff Cfinal := by
    have hcard_union : (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff ∪ Cfinal).card = n := by
      rw [hCunion, Finset.card_univ, Fintype.card_fin]
    have hu1 : (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff ∪ Cfinal).card ≤
        (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff).card + Cfinal.card := Finset.card_union_le _ _
    have hu2 : (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff).card ≤
        (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain).card + Cbuff.card := Finset.card_union_le _ _
    have hu3 : (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain).card ≤
        (Cmed ∪ Cdiff ∪ Chuge).card + Cmain.card := Finset.card_union_le _ _
    have hu4 : (Cmed ∪ Cdiff ∪ Chuge).card ≤
        (Cmed ∪ Cdiff).card + Chuge.card := Finset.card_union_le _ _
    have hu5 : (Cmed ∪ Cdiff).card ≤ Cmed.card + Cdiff.card := Finset.card_union_le _ _
    have hd_of_eq : ∀ X Y : Finset (Fin n), (X ∪ Y).card = X.card + Y.card → Disjoint X Y := by
      intro X Y heq
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      have h := Finset.card_union_add_card_inter X Y
      omega
    have h5 : Disjoint Cmed Cdiff := hd_of_eq _ _ (by omega)
    have h4 : Disjoint (Cmed ∪ Cdiff) Chuge := hd_of_eq _ _ (by omega)
    have h3 : Disjoint (Cmed ∪ Cdiff ∪ Chuge) Cmain := hd_of_eq _ _ (by omega)
    have h2' : Disjoint (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain) Cbuff := hd_of_eq _ _ (by omega)
    have h1 : Disjoint (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff) Cfinal := hd_of_eq _ _ (by omega)
    simp only [Finset.disjoint_union_left] at h4 h3 h2' h1
    exact ⟨h5, h4.1, h3.1.1, h2'.1.1.1, h1.1.1.1.1,
           h4.2, h3.1.2, h2'.1.1.2, h1.1.1.1.2,
           h3.2, h2'.1.2, h1.1.1.2,
           h2'.2, h1.1.2, h1.2⟩
  rcases hdisj_all with
    ⟨hd_md, hd_mh, hd_mm, _hd_mb, hd_mf,
     hd_dh, hd_dm, _hd_db, hd_df,
     hd_hm, _hd_hb, hd_hf,
     _hd_mb', hd_mf', hd_bf⟩
  -- Basic real inequalities from `hb`
  have hγ1_le_ε1 : p.γ1 ≤ p.ε1 / 100 := by
    have h1 : p.γ1 ≤ Real.sqrt p.γ1 := by
      have hs : (Real.sqrt p.γ1) ^ 2 = p.γ1 := Real.sq_sqrt (le_of_lt hb.hγ1_pos)
      have hle1 : Real.sqrt p.γ1 ≤ 1 := by
        rw [Real.sqrt_le_one]; exact hb.hγ1_le_one
      nlinarith only [hs, hle1, Real.sqrt_nonneg p.γ1]
    nlinarith only [h1, hb.hγ1_le_sqrt, hb.hρ1_le, hb.hε1_pos]
  have hD_bounds : (n : ℝ) / 2 ≤ (D : ℝ) ∧ (D : ℝ) ≤ (1 - p.ρ1) * ((n : ℝ) - 1) ∧
      (1 - p.ρ1) * ((n : ℝ) - 1) - 1 ≤ (D : ℝ) ∧ (D : ℝ) ≤ (n : ℝ) := by
    have hn64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb.hn_ge
    have hx_nonneg : 0 ≤ (1 - p.ρ1) * ((n : ℝ) - 1) := by nlinarith only [hb.hρ1_le, hn64]
    have hfl_nonneg : 0 ≤ ⌊(1 - p.ρ1) * ((n : ℝ) - 1)⌋ := Int.floor_nonneg.mpr hx_nonneg
    have hD_eq : (D : ℝ) = (⌊(1 - p.ρ1) * ((n : ℝ) - 1)⌋ : ℝ) := by
      simp only [D, A1D]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl_nonneg]
    have hfl_le : (⌊(1 - p.ρ1) * ((n : ℝ) - 1)⌋ : ℝ) ≤ (1 - p.ρ1) * ((n : ℝ) - 1) :=
      Int.floor_le _
    have hfl_gt : (1 - p.ρ1) * ((n : ℝ) - 1) - 1 < (⌊(1 - p.ρ1) * ((n : ℝ) - 1)⌋ : ℝ) :=
      Int.sub_one_lt_floor _
    rw [hD_eq]
    refine ⟨?_, hfl_le, le_of_lt hfl_gt, ?_⟩
    · nlinarith only [hb.hρ1_le, hn64, hfl_gt]
    · nlinarith only [hb.hρ1_pos, hn64, hfl_le]
  have hD_rpow : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (D : ℝ) := by
    have hn8 : 8 ≤ n := le_trans (by decide : 8 ≤ 64) hb.hn_ge
    exact le_trans (rpow_two_thirds_le_half n hn8) hD_bounds.1
  -- =========================================================================
  -- STEP 4: Extend Cdiff via Lemma 7.13
  -- =========================================================================
  have hStep4 :
      HasProperEdgeColoring H n ∨
      ∃ Mdiff : Fin n → Finset (Finset V),
        (∀ c ∉ Cdiff, Mdiff c = ∅) ∧
        (∀ c ∈ Cdiff,
          IsMatching (Mdiff c) ∧
          colourClass S0 φ c ⊆ Mdiff c ∧
          Mdiff c \ colourClass S0 φ c ⊆ G ∧
          Mdiff c ⊆ H ∧
          degEqVerts H (n - 1) ⊆ vertsOf (Mdiff c) ∧
          (degEqVerts H (n - 2) \ vertsOf (Mdiff c)).card ≤ 5) := by
    by_cases hCdiff_empty : Cdiff = ∅
    · refine Or.inr ⟨fun _ => ∅, fun _ _ => rfl, ?_⟩
      intro c hc; rw [hCdiff_empty] at hc; exact absurd hc (Finset.not_mem_empty _)
    · obtain ⟨cdiff, hcdiff⟩ := Finset.nonempty_iff_ne_empty.mpr hCdiff_empty
      obtain ⟨e, heH, heHuge, hcc_eq⟩ := hCdiff_eq cdiff hcdiff
      rcases hh.h713 hcard H hlin h2 e heH heHuge with
        ⟨M', hM'_m, heM', hM'_sdiff, hM'_n1, hM'_n2⟩ | hcol
      · refine Or.inr ⟨fun c => if c = cdiff then M' else ∅, ?_, ?_⟩
        · intro c hc
          dsimp only
          rw [if_neg]
          intro hce; rw [hce] at hc; exact hc hcdiff
        · intro c hc
          have hce : c = cdiff := Finset.card_le_one.mp hCdiff_le1 c hc cdiff hcdiff
          rw [hce]
          simp only [ite_true]
          have hcc_sub : colourClass S0 φ cdiff ⊆ M' := by
            rw [show colourClass S0 φ cdiff = {e} from hcc_eq]
            exact Finset.singleton_subset_iff.mpr heM'
          have hM'_sub_H : M' ⊆ H := by
            intro f hf
            by_cases hfe : f = e
            · subst hfe; exact heH
            · exact hG_sub_H (hM'_sdiff (Finset.mem_sdiff.mpr ⟨hf, by simp [hfe]⟩))
          refine ⟨hM'_m, hcc_sub, ?_, hM'_sub_H, hM'_n1, hM'_n2⟩
          rw [show colourClass S0 φ cdiff = {e} from hcc_eq]
          exact hM'_sdiff
      · exact Or.inl hcol
  rcases hStep4 with hcol | ⟨Mdiff, _hMdiff_out, hMdiff_in⟩
  · exact a1Final_of_properEdgeColoring hcol
  -- Define R1 and S1 (11.7)
  let R1 := Rabs \ Cdiff.biUnion Mdiff
  let S1 := S \ Cdiff.biUnion (fun c => degEqVerts H (n - 2) \ vertsOf (Mdiff c))
  have hR1_sub_Rabs : R1 ⊆ Rabs := Finset.sdiff_subset
  have hR1_sub_G : R1 ⊆ G := Finset.Subset.trans hR1_sub_Rabs hRabs_sub_G
  have hS1_sub_S : S1 ⊆ S := Finset.sdiff_subset
  have hS1_sub_U : S1 ⊆ U := Finset.Subset.trans hS1_sub_S Finset.sdiff_subset
  -- (11.8): R1 is a (ρ1, γ1/2, ξ, ε1)-absorber (hence also (ρ1, 15*γ1, ξ, ε1)-absorber)
  have hRabs_sdiff_R1_deg : ∀ v : V, (finsetDeg (Rabs \ R1) v : ℝ) ≤ 1 := by
    intro v
    have hsub : Rabs \ R1 ⊆ Cdiff.biUnion Mdiff := by
      intro e he
      simp only [R1, Finset.mem_sdiff, not_and, not_not] at he
      exact he.2 he.1
    have hd := le_trans (finsetDeg_mono hsub v)
      (finsetDeg_le_of_matching_union (fun c hc => (hMdiff_in c hc).1) v)
    exact_mod_cast le_trans hd hCdiff_le1
  have hR1_abs_half : IsAbsorber p.ρ1 (p.γ1 / 2) p.ξ p.ε1 H.val Fam R1 := by
    apply isAbsorber_sub_of_deg_le hRabs hR1_sub_Rabs hRabs_sdiff_R1_deg
    rw [hcard]
    have h8pos : (0 : ℝ) < 8 / p.β := div_pos (by norm_num) hb.hβ_pos
    nlinarith only [hb.hξ_le_γ1, hb.hn_γ1, h8pos, (Nat.cast_nonneg (α := ℝ) n)]
  have hR1_abs_712 : IsAbsorber p.ρ1 (10 * (3 * p.γ1 / 2)) p.ξ p.ε1 H.val Fam R1 := by
    apply isAbsorber_sub_of_deg_le hR1_abs_half Finset.Subset.rfl (d := 0)
    · intro v; simp [finsetDeg]
    · rw [hcard]; nlinarith only [hb.hγ1_pos, (Nat.cast_nonneg (α := ℝ) n)]
  -- (11.9): S1 lower bound
  have hS1_card_lb : (S.card : ℝ) - 5 ≤ (S1.card : ℝ) := by
    have hle := card_sdiff_biUnion_le S Cdiff (fun c => degEqVerts H (n - 2) \ vertsOf (Mdiff c))
    have hsum_le : ∑ c ∈ Cdiff, (degEqVerts H (n - 2) \ vertsOf (Mdiff c)).card ≤ 5 := by
      calc ∑ c ∈ Cdiff, (degEqVerts H (n - 2) \ vertsOf (Mdiff c)).card
          ≤ ∑ _c ∈ Cdiff, 5 := Finset.sum_le_sum (fun c hc => (hMdiff_in c hc).2.2.2.2.2)
        _ = Cdiff.card * 5 := by simp
        _ ≤ 1 * 5 := Nat.mul_le_mul_right 5 hCdiff_le1
        _ = 5 := by omega
    have hnat : S.card ≤ S1.card + 5 := le_trans hle (Nat.add_le_add_left hsum_le _)
    have hcast : (S.card : ℝ) ≤ (S1.card : ℝ) + 5 := by exact_mod_cast hnat
    linarith only [hcast]
  -- =========================================================================
  -- STEP 5: Extend Chuge ∪ Cmed via Lemma 7.12
  -- =========================================================================
  let Chm := Chuge ∪ Cmed
  let k_hm := Chm.card
  let e_hm' : Fin k_hm ≃ {c // c ∈ Chm} := (Finset.equivFin Chm).symm
  let N0_hm : Fin k_hm → Finset (Finset V) := fun i => colourClass S0 φ (e_hm' i).1
  have hChm_card_le : (k_hm : ℝ) ≤ (3 * p.γ1 / 2) * (n : ℝ) := by
    have h1 : k_hm ≤ Chuge.card + Cmed.card := Finset.card_union_le _ _
    have h2' : Chuge.card ≤ (Chuge ∪ Cdiff).card := Finset.card_le_card Finset.subset_union_left
    have h3 : (k_hm : ℝ) ≤ ((Chuge ∪ Cdiff).card : ℝ) + (Cmed.card : ℝ) := by
      exact_mod_cast le_trans h1 (Nat.add_le_add_right h2' _)
    nlinarith only [h3, hChuge_diff_card, hCmed_card, hb.hn_γ1]
  have hN0_hm_ed : IsEdgeDisjointMatchings H.val N0_hm := by
    refine ⟨fun i => isMatching_colourClass hφ_prop _, ?_⟩
    apply sum_val_le_of_pairwise_disjoint
    · intro i
      exact Finset.Subset.trans (colourClass_subset S0 φ _) (Finset.filter_subset _ _)
    · intro i j hne
      apply colourClass_disjoint
      intro heq
      apply hne
      apply e_hm'.injective
      exact Subtype.ext heq
  have hN0_hm_disj_R1 : ∀ i, Disjoint (N0_hm i) R1 := by
    intro i
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 := colourClass_subset S0 φ _ he1
    rw [show S0 = H.filter (fun e => p.r1 < e.card) from rfl, Finset.mem_filter] at h1
    have h2' := hR1_sub_G he2
    rw [show G = H.filter (fun e => e.card = 2) from rfl, Finset.mem_filter] at h2'
    have := hb.hr1_ge
    omega
  have hN0_hm_abs : ∀ i,
      IsAbsorbableBySmall p.ρ1 p.ε1 (3 * p.γ1 / 2) p.κ p.ξ H.val (N0_hm i) R1 S1 ∨
      (IsAbsorbableByTyp p.ρ1 p.ε1 (3 * p.γ1 / 2) p.κ p.ξ H.val (N0_hm i) R1 S1 ∧
        ¬ IsDifficult p.ε1 H (N0_hm i)) := by
    intro i
    have hmem : (e_hm' i).1 ∈ Chuge ∪ Cmed := (e_hm' i).2
    have hval_le : (N0_hm i).val ≤ H.val :=
      Finset.val_le_iff.mpr
        (Finset.Subset.trans (colourClass_subset S0 φ _) (Finset.filter_subset _ _))
    rw [Finset.mem_union] at hmem
    rcases hmem with hch | hcm
    · refine Or.inr ⟨?_, ?_⟩
      · refine ⟨⟨Fam, ?_, ?_, ?_, ?_, hR1_abs_712⟩, ⟨hval_le, hN0_hm_disj_R1 i⟩, ?_⟩
        · simpa [hcard, U, a1U, multiGraphPart_val, G] using hU_mem_Fam
        · exact huniv_mem_Fam
        · rw [vertsOf_colourClass]
          simpa [hcard, U, a1U, multiGraphPart_val, G] using hcov_union_Fam (e_hm' i).1
        · rw [vertsOf_colourClass]
          simpa [hcard, U, a1U, multiGraphPart_val, G] using hcov_sdiff_Fam (e_hm' i).1
        · have hhuge : HasHugeInClass p n S0 φ (e_hm' i).1 := hChuge_huge _ hch
          have hcc1 : (N0_hm i).card = 1 := by
            rw [colourClass_card_eq_classCard]
            exact hHuge_card1 _ hhuge
          obtain ⟨e0, he0_eq⟩ := Finset.card_eq_one.mp hcc1
          have he0_mem : e0 ∈ N0_hm i := by rw [he0_eq]; simp
          have he0_H : e0 ∈ H := (Finset.filter_subset _ _) (colourClass_subset S0 φ _ he0_mem)
          have hverts_eq : vertsOf (N0_hm i) = e0 := by
            rw [vertsOf, he0_eq]; simp
          rw [hverts_eq, hcard]
          by_cases hint : (e0 ∩ U).Nonempty
          · have hle : (e0 ∩ highDegVerts (multiGraphPart H.val) p.ε1 n).card ≤ e0.card :=
              Finset.card_le_card Finset.inter_subset_left
            exact le_trans (Nat.cast_le.mpr hle) (hClaim11 e0 he0_H hint)
          · have hemp : e0 ∩ highDegVerts (multiGraphPart H.val) p.ε1 n = ∅ := by
              rw [multiGraphPart_val]
              exact Finset.not_nonempty_iff_eq_empty.mp hint
            rw [hemp, Finset.card_empty, Nat.cast_zero]
            nlinarith only [hb.hε1_pos, (Nat.cast_nonneg (α := ℝ) n)]
      · intro hdiff
        have hnot_med : (e_hm' i).1 ∉ Cmed :=
          fun hm => Finset.disjoint_left.mp hd_mh hm hch
        have hcdiff := hCdiff_iff _ hnot_med (hChuge_huge _ hch) hdiff
        exact Finset.disjoint_left.mp hd_dh hcdiff hch
    · refine Or.inl ⟨⟨Fam, ?_, ?_, hR1_abs_712⟩, ⟨hval_le, hN0_hm_disj_R1 i⟩, ?_⟩
      · simpa [hcard, U, a1U, multiGraphPart_val, G] using hU_mem_Fam
      · exact huniv_mem_Fam
      · rw [vertsOf_colourClass, hcard]
        have hc := hCmed_cov _ hcm
        nlinarith only [hc, hb.hγ1_pos, (Nat.cast_nonneg (α := ℝ) n)]
  have hS1_712 : (1 - 10 * p.ε1) * (n : ℝ) < (U.card : ℝ) →
      (3 * p.γ1 / 2 + p.ε1) * (n : ℝ) < (S1.card : ℝ) := by
    intro hU_gt
    have hS_ge := hS_lb hU_gt
    have hn64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb.hn_ge
    nlinarith only [hS_ge, hS1_card_lb, hb.hρ1_le, hb.hε1_pos, hγ1_le_ε1, hb.hn_ε1, hn64]
  obtain ⟨N_hm, hN_hm_ed, hN_hm_ext, hN_hm_cov⟩ :=
    hh.h712 hcard H hlin R1 hR1_sub_G S1 hS1_sub_U hS1_712 k_hm hChm_card_le N0_hm hN0_hm_ed hN0_hm_abs
  -- Define R2 and S2 (11.11)
  let R2 := R1 \ Finset.univ.biUnion N_hm
  let S2 := S1 \ Finset.univ.biUnion (fun i => U \ vertsOf (N_hm i))
  have hR2_sub_R1 : R2 ⊆ R1 := Finset.sdiff_subset
  have hR2_sub_G : R2 ⊆ G := Finset.Subset.trans hR2_sub_R1 hR1_sub_G
  have hS2_sub_S1 : S2 ⊆ S1 := Finset.sdiff_subset
  have hS2_sub_U : S2 ⊆ U := Finset.Subset.trans hS2_sub_S1 hS1_sub_U
  -- (11.12): R2 is a (ρ1, 2*γ1, ξ, ε1)-absorber for Fam
  have hR1_sdiff_R2_deg : ∀ v : V, (finsetDeg (R1 \ R2) v : ℝ) ≤ (3 * p.γ1 / 2) * (n : ℝ) := by
    intro v
    have hsub : R1 \ R2 ⊆ Finset.univ.biUnion N_hm := by
      intro e he
      simp only [R2, Finset.mem_sdiff, not_and, not_not] at he
      exact he.2 he.1
    have hd := le_trans (finsetDeg_mono hsub v)
      (finsetDeg_le_of_matching_union (fun i _ => hN_hm_ed.1 i) v)
    rw [Finset.card_univ, Fintype.card_fin] at hd
    exact le_trans (Nat.cast_le.mpr hd) hChm_card_le
  have hR2_abs : IsAbsorber p.ρ1 (2 * p.γ1) p.ξ p.ε1 H.val Fam R2 := by
    apply isAbsorber_sub_of_deg_le hR1_abs_half hR2_sub_R1 hR1_sdiff_R2_deg
    rw [hcard]; linarith
  -- (11.13): S2 lower bound when `(1 - 10 * ε1) * n < U.card`
  have hS2_card_lb : (1 - 10 * p.ε1) * (n : ℝ) < (U.card : ℝ) →
      (S1.card : ℝ) - (3 * p.γ1 / 2) * (n : ℝ) ≤ (S2.card : ℝ) := by
    intro hU_gt
    have hnp : NearlyPerfectCoverage U S1 N_hm := by
      have hnot : ¬ (((highDegVerts (graphPart H) p.ε1 n).card : ℝ) ≤ (1 - 10 * p.ε1) * (n : ℝ)) :=
        not_le.mpr hU_gt
      simpa [U, a1U, G, hnot] using hN_hm_cov
    have hle := card_sdiff_biUnion_le S1 Finset.univ (fun i => U \ vertsOf (N_hm i))
    have hsum_le : ∑ i : Fin k_hm, (U \ vertsOf (N_hm i)).card ≤ k_hm := by
      calc ∑ i : Fin k_hm, (U \ vertsOf (N_hm i)).card
          ≤ ∑ _i : Fin k_hm, 1 := Finset.sum_le_sum (fun i _ => (hnp.2 i).1)
        _ = k_hm := by simp
    have hnat : S1.card ≤ S2.card + k_hm := le_trans hle (Nat.add_le_add_left hsum_le _)
    have hcast : (S1.card : ℝ) ≤ (S2.card : ℝ) + (k_hm : ℝ) := by exact_mod_cast hnat
    linarith only [hcast, hChm_card_le]
  -- =========================================================================
  -- STEP 6: Regularise (Lemma 10.6) and colour Cmain (Lemma 8.2)
  -- =========================================================================
  obtain ⟨s_reg, hH'_le, hH'_deg⟩ :=
    hh.h106 hcard H hlin Fam huniv_mem_Fam Rres (Or.inl hRres)
  let Hsmall := H.filter (fun e => e.card ≤ p.r1)
  let Hsmall_rem0 := Hsmall \ (Rres ∪ Cdiff.biUnion Mdiff)
  let Hstar : Multiset (Finset V) :=
    Hsmall_rem0.val + ∑ w : V, Multiset.replicate (s_reg w) ({w} : Finset V)
  have hHsmall_rem0_sub : Hsmall_rem0 ⊆ Hsmall \ Rres := by
    intro e he
    simp only [Hsmall_rem0, Finset.mem_sdiff, Finset.mem_union, not_or] at he ⊢
    exact ⟨he.1, he.2.1⟩
  have hHstar_le_H' : Hstar ≤ (Hsmall \ Rres).val +
      ∑ w : V, Multiset.replicate (s_reg w) ({w} : Finset V) :=
    add_le_add_right (Finset.val_le_iff.mpr hHsmall_rem0_sub) _
  -- Degree of Hstar: `multiDeg H' w - 1 ≤ multiDeg Hstar w ≤ multiDeg H' w`
  have hHstar_deg : ∀ w : V, |(multiDeg Hstar w : ℝ) - (D : ℝ)| ≤ (2 * p.β) * (D : ℝ) := by
    intro w
    let H' := (Hsmall \ Rres).val + ∑ w : V, Multiset.replicate (s_reg w) ({w} : Finset V)
    have hle1 : multiDeg Hstar w ≤ multiDeg H' w :=
      Multiset.card_le_card (Multiset.filter_le_filter _ hHstar_le_H')
    have hle2 : multiDeg H' w ≤ multiDeg Hstar w + 1 := by
      have hdiff_sub : (Hsmall \ Rres) \ Hsmall_rem0 ⊆ Cdiff.biUnion Mdiff := by
        intro e he
        simp only [Hsmall_rem0, Finset.mem_sdiff, Finset.mem_union, not_and, not_or, not_not] at he
        exact he.2 he.1.1 he.1.2
      have hd1 : finsetDeg ((Hsmall \ Rres) \ Hsmall_rem0) w ≤ 1 :=
        le_trans (le_trans (finsetDeg_mono hdiff_sub w)
          (finsetDeg_le_of_matching_union (fun c hc => (hMdiff_in c hc).1) w)) hCdiff_le1
      have heq_f : finsetDeg (Hsmall \ Rres) w =
          finsetDeg ((Hsmall \ Rres) \ Hsmall_rem0) w + finsetDeg Hsmall_rem0 w := by
        unfold finsetDeg
        rw [← Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hHsmall_rem0_sub)]
        congr 2
        ext e; simp [Finset.mem_sdiff, Finset.mem_filter]; tauto
      have hmd_eq : ∀ A : Finset (Finset V),
          multiDeg (A.val + ∑ u : V, Multiset.replicate (s_reg u) ({u} : Finset V)) w =
          finsetDeg A w + multiDeg (∑ u : V, Multiset.replicate (s_reg u) ({u} : Finset V)) w := by
        intro A
        simp only [multiDeg, finsetDeg, Multiset.filter_add, Multiset.card_add]
        rfl
      rw [hmd_eq (Hsmall \ Rres), hmd_eq Hsmall_rem0]
      omega
    have hcast1 : (multiDeg Hstar w : ℝ) ≤ (multiDeg H' w : ℝ) := by exact_mod_cast hle1
    have hcast2 : (multiDeg H' w : ℝ) ≤ (multiDeg Hstar w : ℝ) + 1 := by exact_mod_cast hle2
    have hd_H' := hH'_deg w
    rw [abs_le] at hd_H' ⊢
    constructor <;>
      nlinarith only [hcast1, hcast2, hd_H'.1, hd_H'.2, hD_bounds.1, hD_bounds.2.1,
        hD_bounds.2.2.1, hb.hρ1_pos, hb.hβ_pos, hb.hn_β]
  -- Prepare `M_main0 : Fin D → Finset (Finset V)`
  let e_main : Fin D ≃ {c // c ∈ Cmain} :=
    (Equiv.cast (congrArg Fin hCmain_card.symm)).trans (Finset.equivFin Cmain).symm
  let M_main0 : Fin D → Finset (Finset V) := fun i => colourClass S0 φ (e_main i).1
  have hM_main0_match : ∀ i, IsMatching (M_main0 i) := fun i => isMatching_colourClass hφ_prop _
  have hM_main0_sum_le :
      (∑ i : Fin D, (M_main0 i).val) + Hstar + R2.val ≤ regularisedHypergraph H := by
    have hsing_le : ∑ w : V, Multiset.replicate (s_reg w) ({w} : Finset V) ≤
        ∑ w : V, Multiset.replicate (Fintype.card V - 3 - finsetDeg H w) ({w} : Finset V) := by
      rw [Multiset.le_iff_count]
      intro e
      by_cases hex : ∃ w : V, e = {w}
      · rcases hex with ⟨w, rfl⟩
        have hnotH : ({w} : Finset V) ∉ H := fun hm => by have := h2 {w} hm; simp at this
        have hnotHs : ({w} : Finset V) ∉ H.filter (fun e => e.card ≤ p.r1) \ Rres :=
          fun hm => hnotH ((Finset.filter_subset _ _) (Finset.sdiff_subset hm))
        have hle_cnt := Multiset.count_le_of_le ({w} : Finset V) hH'_le
        simp only [regularisedHypergraph, Multiset.count_add,
          Multiset.count_eq_zero.mpr hnotH, Multiset.count_eq_zero.mpr hnotHs, zero_add] at hle_cnt
        exact hle_cnt
      · push_neg at hex
        have h0 : Multiset.count e (∑ w : V, Multiset.replicate (s_reg w) ({w} : Finset V)) = 0 := by
          rw [Multiset.count_sum']
          apply Finset.sum_eq_zero
          intro w _
          rw [Multiset.count_replicate, if_neg (Ne.symm (hex w))]
        omega
    have hnonsing_le : (∑ i : Fin D, (M_main0 i).val) + Hsmall_rem0.val + R2.val ≤ H.val := by
      rw [Multiset.le_iff_count]
      intro e
      simp only [Multiset.count_add, Multiset.count_sum']
      have hM_le1 : ∑ i : Fin D, Multiset.count e (M_main0 i).val ≤
          if e ∈ S0 then 1 else 0 := by
        by_cases he : e ∈ S0
        · rw [if_pos he]
          have hsub_S0 : (∑ i : Fin D, (M_main0 i).val) ≤ S0.val := by
            apply sum_val_le_of_pairwise_disjoint
            · intro i; exact colourClass_subset S0 φ _
            · intro i j hne
              apply colourClass_disjoint
              intro heq; apply hne; apply e_main.injective; exact Subtype.ext heq
          have hc := Multiset.count_le_of_le e hsub_S0
          rw [Multiset.count_sum'] at hc
          exact le_trans hc (Multiset.nodup_iff_count_le_one.mp S0.nodup e)
        · rw [if_neg he]
          have h0 : ∑ i : Fin D, Multiset.count e (M_main0 i).val = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            exact Multiset.count_eq_zero.mpr (fun hm => he (colourClass_subset S0 φ _ hm))
          omega
      by_cases heH : e ∈ H
      · rw [Multiset.count_eq_one_of_mem H.nodup heH]
        by_cases heS0 : e ∈ S0
        · have hgt : p.r1 < e.card := (Finset.mem_filter.mp heS0).2
          have hnot1 : e ∉ Hsmall_rem0 := by
            intro hm
            have hle := (Finset.mem_filter.mp (Finset.sdiff_subset hm)).2
            omega
          have hnot2 : e ∉ R2 := by
            intro hm
            have heq2 := (Finset.mem_filter.mp (hR2_sub_G hm)).2
            have := hb.hr1_ge; omega
          rw [if_pos heS0] at hM_le1
          rw [Multiset.count_eq_zero.mpr hnot1, Multiset.count_eq_zero.mpr hnot2]
          omega
        · rw [if_neg heS0] at hM_le1
          by_cases heR2 : e ∈ R2
          · have hnot1 : e ∉ Hsmall_rem0 := by
              intro hm
              have hnotRres := (Finset.mem_sdiff.mp hm).2
              exact hnotRres (Finset.mem_union_left _ (hRabs_sub (hR1_sub_Rabs (hR2_sub_R1 heR2))))
            rw [Multiset.count_eq_zero.mpr hnot1, Multiset.count_eq_one_of_mem R2.nodup heR2]
            omega
          · rw [Multiset.count_eq_zero.mpr heR2]
            have hc1 : Multiset.count e Hsmall_rem0.val ≤ 1 :=
              Multiset.nodup_iff_count_le_one.mp Hsmall_rem0.nodup e
            omega
      · have hnotS0 : e ∉ S0 := fun hm => heH (Finset.filter_subset _ _ hm)
        have hnot1 : e ∉ Hsmall_rem0 :=
          fun hm => heH (Finset.filter_subset _ _ (Finset.sdiff_subset hm))
        have hnot2 : e ∉ R2 := fun hm => heH (hG_sub_H (hR2_sub_G hm))
        rw [if_neg hnotS0] at hM_le1
        rw [Multiset.count_eq_zero.mpr hnot1, Multiset.count_eq_zero.mpr hnot2]
        omega
    calc (∑ i : Fin D, (M_main0 i).val) + Hstar + R2.val
        = ((∑ i : Fin D, (M_main0 i).val) + Hsmall_rem0.val + R2.val) +
          ∑ w : V, Multiset.replicate (s_reg w) ({w} : Finset V) := by
          simp only [Hstar]; abel
      _ ≤ H.val + ∑ w : V, Multiset.replicate (Fintype.card V - 3 - finsetDeg H w) ({w} : Finset V) :=
          add_le_add hnonsing_le hsing_le
  have hM_main0_verts : ∀ i : Fin D, ((vertsOf (M_main0 i)).card : ℝ) ≤ (2 * p.β) * (D : ℝ) := by
    intro i
    rw [vertsOf_colourClass]
    have hc_main : (e_main i).1 ∈ Cmain := (e_main i).2
    have hnot_med : (e_main i).1 ∉ Cmed := fun hm => Finset.disjoint_left.mp hd_mm hm hc_main
    have hnot_huge : ¬ HasHugeInClass p n S0 φ (e_main i).1 := by
      intro hhuge
      rcases hHuge_in _ hhuge with h1 | h2' | h3
      · exact hnot_med h1
      · exact Finset.disjoint_left.mp hd_dm h2' hc_main
      · exact Finset.disjoint_left.mp hd_hm h3 hc_main
    have hcov := hNonMed_cov _ hnot_med hnot_huge
    nlinarith only [hcov, hD_bounds.1, hb.hβ_pos]
  have hM_main0_inter : ∀ e ∈ Hstar,
      ((Finset.univ.filter (fun i : Fin D => (e ∩ vertsOf (M_main0 i)).Nonempty)).card : ℝ) ≤
        (2 * p.β) * (D : ℝ) := by
    intro e he
    have hlarge_M : ∀ i : Fin D, ∀ f ∈ M_main0 i, f ∈ H ∧ p.r0 < f.card := by
      intro i f hf
      rw [mem_colourClass_iff] at hf
      rcases hf with ⟨hfS0, hφf⟩
      have hfH : f ∈ H := (Finset.filter_subset _ _) hfS0
      have hfr1 : p.r1 < f.card := (Finset.mem_filter.mp hfS0).2
      have hnot_med : ¬ IsMed p f := by
        intro hmed
        have hin : (e_main i).1 ∈ Cmed := hφf ▸ hMed_in ⟨f, hfS0⟩ hmed
        exact Finset.disjoint_left.mp hd_mm hin (e_main i).2
      refine ⟨hfH, ?_⟩
      simp only [IsMed, not_and, not_le] at hnot_med
      exact hnot_med hfr1
    let I := Finset.univ.filter (fun i : Fin D => (e ∩ vertsOf (M_main0 i)).Nonempty)
    have hpick : ∀ i ∈ I, ∃ f ∈ M_main0 i, (e ∩ f).Nonempty := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rcases hi.2 with ⟨v, hv⟩
      rw [Finset.mem_inter] at hv
      rcases Finset.mem_biUnion.mp hv.2 with ⟨f, hfM, hvf⟩
      exact ⟨f, hfM, ⟨v, Finset.mem_inter.mpr ⟨hv.1, hvf⟩⟩⟩
    let g : Fin D → Finset V := fun i =>
      if h : ∃ f ∈ M_main0 i, (e ∩ f).Nonempty then h.choose else ∅
    have hg_inj : Set.InjOn g (I : Set (Fin D)) := by
      intro i hi j hj heq
      have h1 := hpick i hi
      have h2' := hpick j hj
      simp only [g, dif_pos h1, dif_pos h2'] at heq
      by_contra hne
      have hm1 : h1.choose ∈ M_main0 i := h1.choose_spec.1
      have hm2 : h2'.choose ∈ M_main0 j := h2'.choose_spec.1
      rw [← heq] at hm2
      have hdisj_ij : Disjoint (M_main0 i) (M_main0 j) :=
        colourClass_disjoint S0 φ (fun hce => hne (e_main.injective (Subtype.ext hce)))
      exact Finset.disjoint_left.mp hdisj_ij hm1 hm2
    simp only [Hstar, Multiset.mem_add, Finset.mem_val, Multiset.mem_sum, Finset.mem_univ,
      true_and, Multiset.mem_replicate] at he
    rcases he with he_rem | ⟨w, _, rfl⟩
    · have heH : e ∈ H := (Finset.filter_subset _ _) (Finset.sdiff_subset he_rem)
      have her1 : e.card ≤ p.r1 := (Finset.mem_filter.mp (Finset.sdiff_subset he_rem)).2
      have hg_mem : ∀ i ∈ I, g i ∈ Finset.univ.filter
          (fun f : Finset V => f ∈ H ∧ p.r0 < f.card ∧ (e ∩ f).Nonempty) := by
        intro i hi
        have h := hpick i hi
        simp only [g, dif_pos h, Finset.mem_filter, Finset.mem_univ, true_and]
        have ⟨hfH, hfr0⟩ := hlarge_M i h.choose h.choose_spec.1
        exact ⟨hfH, hfr0, h.choose_spec.2⟩
      have hcard_le := Finset.card_le_card_of_injOn g hg_mem hg_inj
      have hcl := hClaim12 e heH her1
      have hcast : (I.card : ℝ) ≤ 2 * (p.r1 : ℝ) * (n : ℝ) / (p.r0 : ℝ) :=
        le_trans (Nat.cast_le.mpr hcard_le) hcl
      have hprod : 2 * (p.r1 : ℝ) * (n : ℝ) / (p.r0 : ℝ) ≤ (p.β / 2) * (n : ℝ) := by
        have hrew : 2 * (p.r1 : ℝ) * (n : ℝ) / (p.r0 : ℝ) =
            (2 * (p.r1 : ℝ) / (p.r0 : ℝ)) * (n : ℝ) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hb.hr0_large ((Nat.cast_nonneg (α := ℝ) n))
      nlinarith only [hcast, hprod, hD_bounds.1, hb.hβ_pos]
    · have hg_mem : ∀ i ∈ I, g i ∈ H.filter (fun f => p.r0 < f.card ∧ w ∈ f) := by
        intro i hi
        have h := hpick i hi
        simp only [g, dif_pos h, Finset.mem_filter]
        have ⟨hfH, hfr0⟩ := hlarge_M i h.choose h.choose_spec.1
        rcases h.choose_spec.2 with ⟨u, hu⟩
        rw [Finset.mem_inter, Finset.mem_singleton] at hu
        exact ⟨hfH, hfr0, hu.1 ▸ hu.2⟩
      have hcard_le := Finset.card_le_card_of_injOn g hg_mem hg_inj
      have hinc := count_large_incident_le (r0 := p.r0) hlin w
      rw [hcard] at hinc
      have hr0_pos : (0 : ℝ) < (p.r0 : ℝ) := by exact_mod_cast hb.hr0_pos
      have hr1_ge1 : (1 : ℝ) ≤ (p.r1 : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hb.hr1_ge
      have hcast : (I.card : ℝ) * (p.r0 : ℝ) ≤ (n : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (le_of_lt hr0_pos)) hinc
      have hdiv : (I.card : ℝ) ≤ (n : ℝ) / (p.r0 : ℝ) := (le_div_iff₀ hr0_pos).mpr hcast
      have hdiv2 : (n : ℝ) / (p.r0 : ℝ) ≤ (p.β / 2) * (n : ℝ) := by
        have h1 : (1 : ℝ) / (p.r0 : ℝ) ≤ 2 * (p.r1 : ℝ) / (p.r0 : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hr1_ge1]) (le_of_lt hr0_pos)
        have h2' : (n : ℝ) / (p.r0 : ℝ) = (1 / (p.r0 : ℝ)) * (n : ℝ) := by ring
        rw [h2']
        exact mul_le_mul_of_nonneg_right (le_trans h1 hb.hr0_large) ((Nat.cast_nonneg (α := ℝ) n))
      nlinarith only [hdiv, hdiv2, hD_bounds.1, hb.hβ_pos]
  have hHstar_card : ∀ e ∈ Hstar, e.card ≤ p.r1 := by
    intro e he
    simp only [Hstar, Multiset.mem_add, Finset.mem_val, Multiset.mem_sum, Finset.mem_univ,
      true_and, Multiset.mem_replicate] at he
    rcases he with he_rem | ⟨w, _, rfl⟩
    · exact (Finset.mem_filter.mp (Finset.sdiff_subset he_rem)).2
    · simp; have := hb.hr1_ge; omega
  have hS2_82 : (1 - 2 * p.ε1) * (n : ℝ) < (U.card : ℝ) →
      (D : ℝ) + (2 * p.γ1) * (n : ℝ) ≤ (S2.card : ℝ) := by
    intro hU_gt2
    have hU_gt10 : (1 - 10 * p.ε1) * (n : ℝ) < (U.card : ℝ) := by
      nlinarith only [hU_gt2, hb.hε1_pos, (Nat.cast_nonneg (α := ℝ) n)]
    have hS_ge : (1 - p.ρ1) * (n : ℝ) + 5 * p.ε1 * (n : ℝ) ≤ (S.card : ℝ) := hS_lb hU_gt10
    have hS2_ge := hS2_card_lb hU_gt10
    nlinarith only [hS_ge, hS2_ge, hS1_card_lb, hD_bounds.2.1, hb.hρ1_pos, hb.hρ1_le, hb.hε1_pos,
      hγ1_le_ε1, hb.hn_ε1, (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨N_main_star, hN_main_star_ed, hN_main_star_ext, hN_main_star_diff_le,
      hN_main_star_deg, hN_main_star_cov⟩ :=
    hh.h82 hcard D hD_rpow hD_bounds.2.2.2 (regularisedHypergraph H)
      (isLinearMultiHypergraph_regularised hlin) S2
      (by simpa [multiGraphPart_regularised, U, a1U, G] using hS2_sub_U)
      (by simpa [multiGraphPart_regularised, U, a1U, G] using hS2_82)
      R2 (by simpa [multiGraphPart_regularised, G] using hR2_sub_G)
      ⟨Fam, by simpa [multiGraphPart_regularised, U, a1U, G] using hU_mem_Fam,
        huniv_mem_Fam, isAbsorber_regularised hR2_abs⟩
      Hstar hHstar_card hHstar_deg M_main0 hM_main0_match hM_main0_sum_le
      hM_main0_verts hM_main0_inter
  -- Remove singleton edges from `N_main_star` to obtain `N_main` in `H`
  let N_main : Fin D → Finset (Finset V) := fun i => (N_main_star i).filter (fun e => 2 ≤ e.card)
  have hN_main_sub_star : ∀ i, N_main i ⊆ N_main_star i := fun i => Finset.filter_subset _ _
  have hN_main_match : ∀ i, IsMatching (N_main i) := by
    intro i e he f hf hne
    exact hN_main_star_ed.1 i e (hN_main_sub_star i he) f (hN_main_sub_star i hf) hne
  have hN_main_ext : ∀ i, M_main0 i ⊆ N_main i := by
    intro i e he
    rw [Finset.mem_filter]
    have hgt : p.r1 < e.card := (Finset.mem_filter.mp (colourClass_subset S0 φ _ he)).2
    exact ⟨hN_main_star_ext i he, by have := hb.hr1_ge; omega⟩
  have hN_main_sdiff_sub : ∀ i, N_main i \ M_main0 i ⊆ Hsmall_rem0 ∪ R2 := by
    intro i e he
    rw [Finset.mem_sdiff] at he
    have he_c2 : 2 ≤ e.card := (Finset.mem_filter.mp he.1).2
    have he_in_sum : e ∈ ∑ j : Fin D, (N_main_star j \ M_main0 j).val := by
      rw [mem_sum_val_iff]
      exact ⟨i, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he.1).1, he.2⟩⟩
    have he_in_HR : e ∈ Hstar + R2.val := Multiset.mem_of_le hN_main_star_diff_le he_in_sum
    simp only [Hstar, Multiset.mem_add, Finset.mem_val, Multiset.mem_sum, Finset.mem_univ,
      true_and, Multiset.mem_replicate] at he_in_HR
    rcases he_in_HR with (h1 | ⟨w, _, rfl⟩) | h2'
    · exact Finset.mem_union_left _ h1
    · simp at he_c2
    · exact Finset.mem_union_right _ h2'
  have hN_main_sub_H : ∀ i, N_main i ⊆ H := by
    intro i e he
    by_cases hm : e ∈ M_main0 i
    · exact (Finset.filter_subset _ _) (colourClass_subset S0 φ _ hm)
    · rcases Finset.mem_union.mp (hN_main_sdiff_sub i (Finset.mem_sdiff.mpr ⟨he, hm⟩)) with h1 | h2'
      · exact (Finset.filter_subset _ _) (Finset.sdiff_subset h1)
      · exact hG_sub_H (hR2_sub_G h2')
  have hN_main_disj : ∀ i j, i ≠ j → Disjoint (N_main i) (N_main j) := by
    intro i j hne
    rw [Finset.disjoint_left]
    intro e hei hej
    have hc2 : 2 ≤ e.card := (Finset.mem_filter.mp hei).2
    have hcnt := Multiset.count_le_of_le e hN_main_star_ed.2
    have hcnt_reg : Multiset.count e (regularisedHypergraph H) ≤ 1 :=
      (isLinearMultiHypergraph_regularised hlin).1 e
        (Multiset.mem_of_le hN_main_star_ed.2 (mem_sum_val_iff.mpr ⟨i, hN_main_sub_star i hei⟩)) hc2
    have hge2 : 2 ≤ Multiset.count e (∑ k : Fin D, (N_main_star k).val) := by
      rw [Multiset.count_sum']
      have h1 : 1 ≤ Multiset.count e (N_main_star i).val :=
        Multiset.one_le_count_iff_mem.mpr (hN_main_sub_star i hei)
      have h2' : 1 ≤ Multiset.count e (N_main_star j).val :=
        Multiset.one_le_count_iff_mem.mpr (hN_main_sub_star j hej)
      have hsub2 : ({i, j} : Finset (Fin D)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun k : Fin D => Multiset.count e (N_main_star k).val) hsub2 (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hne] at hsum2
      dsimp only at hsum2
      omega
    omega
  -- Define `Hrem`, `R3`, `S3`
  let Hrem := Hsmall_rem0 \ Finset.univ.biUnion N_main
  let R3 := R2 \ Finset.univ.biUnion N_main
  let S3 := S2 \ Finset.univ.biUnion (fun i => U \ vertsOf (N_main_star i))
  have hHrem_sub_H : Hrem ⊆ H :=
    Finset.Subset.trans Finset.sdiff_subset
      (Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ _))
  have hR3_sub_R2 : R3 ⊆ R2 := Finset.sdiff_subset
  have hR3_sub_G : R3 ⊆ G := Finset.Subset.trans hR3_sub_R2 hR2_sub_G
  have hS3_sub_S2 : S3 ⊆ S2 := Finset.sdiff_subset
  have hS3_sub_U : S3 ⊆ U := Finset.Subset.trans hS3_sub_S2 hS2_sub_U
  -- Degree bound on `R2 \ R3` and absorber property of `R3` (11.18)
  have hR2_sdiff_R3_deg : ∀ w : V, (finsetDeg (R2 \ R3) w : ℝ) ≤ (2 * p.γ1) * (D : ℝ) := by
    intro w
    have hsub : (R2 \ R3).filter (fun e => w ∈ e) ⊆
        (R2.filter (fun e => w ∈ e)).filter (fun e => ∃ i, e ∈ N_main_star i) := by
      intro e he
      simp only [R3, Finset.mem_filter, Finset.mem_sdiff, not_and, not_not,
        Finset.mem_biUnion, Finset.mem_univ, true_and] at he ⊢
      rcases he.1.2 he.1.1 with ⟨i, hi⟩
      exact ⟨⟨he.1.1, he.2⟩, ⟨i, hN_main_sub_star i hi⟩⟩
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hN_main_star_deg w).1
  have hR3_abs : IsAbsorber p.ρ1 (10 * (10 * Real.sqrt p.γ1)) p.ξ p.ε1 H.val
      ({Finset.univ, U} : Finset (Finset V)) R3 := by
    have hR3_abs_Fam : IsAbsorber p.ρ1 (4 * p.γ1) p.ξ p.ε1 H.val Fam R3 := by
      apply isAbsorber_sub_of_deg_le hR2_abs hR3_sub_R2 (d := (2 * p.γ1) * (n : ℝ))
      · intro w
        exact le_trans (hR2_sdiff_R3_deg w) (by nlinarith only [hD_bounds.2.2.2, hb.hγ1_pos])
      · rw [hcard]; linarith
    have hR3_abs_big : IsAbsorber p.ρ1 (10 * (10 * Real.sqrt p.γ1)) p.ξ p.ε1 H.val Fam R3 := by
      apply isAbsorber_sub_of_deg_le hR3_abs_Fam Finset.Subset.rfl (d := 0)
      · intro v; simp [finsetDeg]
      · rw [hcard]
        have h1 : p.γ1 ≤ Real.sqrt p.γ1 := by
          have hs : (Real.sqrt p.γ1) ^ 2 = p.γ1 := Real.sq_sqrt (le_of_lt hb.hγ1_pos)
          have hle1 : Real.sqrt p.γ1 ≤ 1 := by rw [Real.sqrt_le_one]; exact hb.hγ1_le_one
          nlinarith only [hs, hle1, Real.sqrt_nonneg p.γ1]
        nlinarith only [h1, hb.hγ1_pos, (Nat.cast_nonneg (α := ℝ) n)]
    apply isAbsorber_mono_fam _ hR3_abs_big
    intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact huniv_mem_Fam
    · exact hU_mem_Fam
  -- Degree bound on `Hrem` (MA2(ii))
  have hHrem_deg : ∀ w : V, (finsetDeg Hrem w : ℝ) ≤ (2 * p.γ1) * (D : ℝ) := by
    intro w
    have hle : (Hrem.filter (fun e => w ∈ e)).val ≤
        (Hstar - ∑ i : Fin D, (N_main_star i \ M_main0 i).val).filter (fun e => w ∈ e) := by
      rw [Multiset.le_iff_count]
      intro e
      by_cases he : e ∈ Hrem.filter (fun e => w ∈ e)
      · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) he]
        rw [Finset.mem_filter, Finset.mem_sdiff] at he
        have he_rem0 : e ∈ Hsmall_rem0 := he.1.1
        have he_notN : e ∉ Finset.univ.biUnion N_main := he.1.2
        have he_c2 : 2 ≤ e.card := h2 e ((Finset.filter_subset _ _) (Finset.sdiff_subset he_rem0))
        have he_in_Hstar : 1 ≤ Multiset.count e Hstar :=
          Multiset.one_le_count_iff_mem.mpr (Multiset.mem_add.mpr (Or.inl he_rem0))
        have he_not_sub : Multiset.count e (∑ i : Fin D, (N_main_star i \ M_main0 i).val) = 0 := by
          rw [Multiset.count_sum']
          apply Finset.sum_eq_zero
          intro i _
          apply Multiset.count_eq_zero.mpr
          intro hm
          apply he_notN
          rw [Finset.mem_biUnion]
          exact ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hm).1, he_c2⟩⟩
        rw [Multiset.count_filter, if_pos he.2, Multiset.count_sub, he_not_sub]
        omega
      · rw [Multiset.count_eq_zero.mpr he]; exact Nat.zero_le _
    have hcard_le : finsetDeg Hrem w ≤ multiDeg (Hstar - ∑ i : Fin D, (N_main_star i \ M_main0 i).val) w :=
      Multiset.card_le_card hle
    exact le_trans (Nat.cast_le.mpr hcard_le) (hN_main_star_deg w).2
  -- (11.17): S3 lower bound when `(1 - 10 * ε1) * n < U.card`
  have hS3_83 : (1 - 10 * p.ε1) * (n : ℝ) < (U.card : ℝ) →
      (10 * Real.sqrt p.γ1 + p.ε1) * (n : ℝ) < (S3.card : ℝ) := by
    intro hU_gt10
    have hS3_ge_S2_sub_D : (S2.card : ℝ) - (D : ℝ) ≤ (S3.card : ℝ) := by
      by_cases hU_le2 : ((highDegVerts (graphPart H) p.ε1 n).card : ℝ) ≤ (1 - 2 * p.ε1) * (n : ℝ)
      · have hpc : PerfectCoverage U N_main_star := by
          simpa [multiGraphPart_regularised, U, a1U, G, hU_le2] using hN_main_star_cov
        have hemp : ∀ i : Fin D, U \ vertsOf (N_main_star i) = ∅ :=
          fun i => Finset.sdiff_eq_empty_iff_subset.mpr (hpc i)
        have hS3_eq : S3 = S2 := by
          ext x; simp [S3, hemp]
        rw [hS3_eq]; linarith only [hD_bounds.1, (Nat.cast_nonneg (α := ℝ) n)]
      · have hnp : NearlyPerfectCoverage U S2 N_main_star := by
          simpa [multiGraphPart_regularised, U, a1U, G, hU_le2] using hN_main_star_cov
        have hle := card_sdiff_biUnion_le S2 Finset.univ (fun i => U \ vertsOf (N_main_star i))
        have hsum_le : ∑ i : Fin D, (U \ vertsOf (N_main_star i)).card ≤ D := by
          calc ∑ i : Fin D, (U \ vertsOf (N_main_star i)).card
              ≤ ∑ _i : Fin D, 1 := Finset.sum_le_sum (fun i _ => (hnp.2 i).1)
            _ = D := by simp
        have hnat : S2.card ≤ S3.card + D := le_trans hle (Nat.add_le_add_left hsum_le _)
        have hcast : (S2.card : ℝ) ≤ (S3.card : ℝ) + (D : ℝ) := by exact_mod_cast hnat
        linarith only [hcast]
    have hS_ge : (1 - p.ρ1) * (n : ℝ) + 5 * p.ε1 * (n : ℝ) ≤ (S.card : ℝ) := hS_lb hU_gt10
    have hS2_ge := hS2_card_lb hU_gt10
    have hsqrt_le : 10 * Real.sqrt p.γ1 ≤ p.ε1 := by
      nlinarith only [hb.hγ1_le_sqrt, hb.hρ1_le, hb.hε1_pos]
    have hn64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb.hn_ge
    nlinarith only [hS3_ge_S2_sub_D, hS_ge, hS2_ge, hS1_card_lb, hD_bounds.2.1, hsqrt_le,
      hb.hρ1_pos, hb.hρ1_le, hb.hε1_pos, hγ1_le_ε1, hb.hn_ε1, hn64]
  -- =========================================================================
  -- STEP 7: Cover Hrem using Cbuff via Lemma 8.3
  -- =========================================================================
  have hD'_bounds : (10 * Real.sqrt p.γ1) * (D : ℝ) / 2 ≤ (D' : ℝ) ∧
      (D' : ℝ) ≤ (10 * Real.sqrt p.γ1) * (D : ℝ) := by
    have hx_nonneg : 0 ≤ 10 * Real.sqrt p.γ1 * (D : ℝ) := by
      have := Real.sqrt_nonneg p.γ1; nlinarith only [this, hD_bounds.1, (Nat.cast_nonneg (α := ℝ) n)]
    have hfl_nonneg : 0 ≤ ⌊10 * Real.sqrt p.γ1 * (D : ℝ)⌋ := Int.floor_nonneg.mpr hx_nonneg
    have hD'_eq : (D' : ℝ) = (⌊10 * Real.sqrt p.γ1 * (D : ℝ)⌋ : ℝ) := by
      simp only [D', A1D']
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl_nonneg]
    have hfl_le : (⌊10 * Real.sqrt p.γ1 * (D : ℝ)⌋ : ℝ) ≤ 10 * Real.sqrt p.γ1 * (D : ℝ) :=
      Int.floor_le _
    have hfl_gt : 10 * Real.sqrt p.γ1 * (D : ℝ) - 1 < (⌊10 * Real.sqrt p.γ1 * (D : ℝ)⌋ : ℝ) :=
      Int.sub_one_lt_floor _
    rw [hD'_eq]
    constructor
    · nlinarith only [hfl_gt, hD_bounds.1, hb.hn_sqrtγ1, Real.sqrt_nonneg p.γ1]
    · exact hfl_le
  have hHrem_disj_R3 : Disjoint Hrem R3 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have h1 : e ∈ Hsmall_rem0 := Finset.sdiff_subset he1
    have h2' : e ∈ Rres := hRabs_sub (hR1_sub_Rabs (hR2_sub_R1 (hR3_sub_R2 he2)))
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ h2')
  have hHrem_deg_83 : ∀ w : V,
      (finsetDeg Hrem w : ℝ) ≤ (10 * Real.sqrt p.γ1) ^ 2 * (D : ℝ) / 20 := by
    intro w
    have hsq : (10 * Real.sqrt p.γ1) ^ 2 = 100 * p.γ1 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hb.hγ1_pos)]; norm_num
    rw [hsq]
    have h1 := hHrem_deg w
    nlinarith only [h1, hD_bounds.1, hb.hγ1_pos, (Nat.cast_nonneg (α := ℝ) n)]
  have hHrem_card : ∀ e ∈ Hrem, e.card ≤ p.r1 :=
    fun e he => (Finset.mem_filter.mp (Finset.sdiff_subset (Finset.sdiff_subset he))).2
  obtain ⟨N_buff, hN_buff_ed, hN_buff_ext, hN_buff_cov_Hrem, hN_buff_cov_U⟩ :=
    hh.h83 hcard D hD_rpow hD_bounds.2.2.2 H hlin D' hD'_bounds.1 hD'_bounds.2
      (fun _ => ∅)
      ⟨fun _ => by intro e he; exact absurd he (Finset.not_mem_empty _), by simp⟩
      (fun _ => by simp [vertsOf]; positivity)
      R3 hR3_sub_G (by rw [Finset.disjoint_right]; intro e he; simp at he) hR3_abs
      Hrem hHrem_sub_H hHrem_disj_R3 (by rw [Finset.disjoint_right]; intro e he; simp at he) hHrem_deg_83 hHrem_card
      (fun _ _ => by simp [vertsOf]; positivity)
      S3 hS3_sub_U hS3_83
  -- =========================================================================
  -- STEPS 8--9: Assemble M_prev, R_final, and prove A1Final
  -- =========================================================================
  let k_diff := Cdiff.card
  let e_diff : Fin k_diff ≃ {c // c ∈ Cdiff} := (Finset.equivFin Cdiff).symm
  let N_diff : Fin k_diff → Finset (Finset V) := fun i => Mdiff (e_diff i).1
  let k_tot := k_diff + k_hm + D + D'
  have hk_tot_eq : k_tot + Cfinal.card = n := by
    have h1 : k_hm = Chuge.card + Cmed.card := Finset.card_union_of_disjoint hd_mh.symm
    omega
  have hk_tot_le : k_tot ≤ n := by omega
  let e_tot : Fin k_tot ≃ (Fin k_diff ⊕ Fin k_hm) ⊕ (Fin D ⊕ Fin D') :=
    (Equiv.cast (congrArg Fin (show k_tot = (k_diff + k_hm) + (D + D') by omega))).trans
      ((finSumFinEquiv (m := k_diff + k_hm) (n := D + D')).symm.trans
        (Equiv.sumCongr (finSumFinEquiv (m := k_diff) (n := k_hm)).symm
          (finSumFinEquiv (m := D) (n := D')).symm))
  let M_prev : Fin k_tot → Finset (Finset V) := fun i =>
    match e_tot i with
    | Sum.inl (Sum.inl i1) => N_diff i1
    | Sum.inl (Sum.inr i2) => N_hm i2
    | Sum.inr (Sum.inl i3) => N_main i3
    | Sum.inr (Sum.inr i4) => N_buff i4
  let M_prev_star : Fin k_tot → Finset (Finset V) := fun i =>
    match e_tot i with
    | Sum.inl (Sum.inl i1) => N_diff i1
    | Sum.inl (Sum.inr i2) => N_hm i2
    | Sum.inr (Sum.inl i3) => N_main_star i3
    | Sum.inr (Sum.inr i4) => N_buff i4
  let R_final := Rres \ Finset.univ.biUnion M_prev
  have hM_prev_match : ∀ i, IsMatching (M_prev i) := by
    intro i; simp only [M_prev]
    cases h : e_tot i with
    | inl x => cases x with
      | inl i1 => exact (hMdiff_in _ (e_diff i1).2).1
      | inr i2 => exact hN_hm_ed.1 i2
    | inr y => cases y with
      | inl i3 => exact hN_main_match i3
      | inr i4 => exact hN_buff_ed.1 i4
  have hM_prev_sub_H : ∀ i, M_prev i ⊆ H := by
    intro i; simp only [M_prev]
    cases h : e_tot i with
    | inl x => cases x with
      | inl i1 => exact (hMdiff_in _ (e_diff i1).2).2.2.2.1
      | inr i2 =>
        exact Finset.val_le_iff.mp (le_trans
          (Finset.single_le_sum (f := fun j => (N_hm j).val) (fun _ _ => Multiset.zero_le _)
            (Finset.mem_univ i2)) hN_hm_ed.2)
    | inr y => cases y with
      | inl i3 => exact hN_main_sub_H i3
      | inr i4 =>
        exact Finset.val_le_iff.mp (le_trans
          (Finset.single_le_sum (f := fun j => (N_buff j).val) (fun _ _ => Multiset.zero_le _)
            (Finset.mem_univ i4)) hN_buff_ed.2)
  have hN_hm_disj : ∀ i j, i ≠ j → Disjoint (N_hm i) (N_hm j) := by
    intro i j hne
    rw [Finset.disjoint_left]
    intro e hei hej
    have hcnt := Multiset.count_le_of_le e hN_hm_ed.2
    have hcntH : Multiset.count e H.val ≤ 1 := Multiset.nodup_iff_count_le_one.mp H.nodup e
    have hge2 : 2 ≤ Multiset.count e (∑ k : Fin k_hm, (N_hm k).val) := by
      rw [Multiset.count_sum']
      have h1 : 1 ≤ Multiset.count e (N_hm i).val := Multiset.one_le_count_iff_mem.mpr hei
      have h2' : 1 ≤ Multiset.count e (N_hm j).val := Multiset.one_le_count_iff_mem.mpr hej
      have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun k : Fin k_hm => Multiset.count e (N_hm k).val)
        (Finset.subset_univ ({i, j} : Finset _)) (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hne] at hsum2
      dsimp only at hsum2
      omega
    omega
  have hN_buff_disj : ∀ i j, i ≠ j → Disjoint (N_buff i) (N_buff j) := by
    intro i j hne
    rw [Finset.disjoint_left]
    intro e hei hej
    have hcnt := Multiset.count_le_of_le e hN_buff_ed.2
    have hcntH : Multiset.count e H.val ≤ 1 := Multiset.nodup_iff_count_le_one.mp H.nodup e
    have hge2 : 2 ≤ Multiset.count e (∑ k : Fin D', (N_buff k).val) := by
      rw [Multiset.count_sum']
      have h1 : 1 ≤ Multiset.count e (N_buff i).val := Multiset.one_le_count_iff_mem.mpr hei
      have h2' : 1 ≤ Multiset.count e (N_buff j).val := Multiset.one_le_count_iff_mem.mpr hej
      have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun k : Fin D' => Multiset.count e (N_buff k).val)
        (Finset.subset_univ ({i, j} : Finset _)) (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hne] at hsum2
      dsimp only at hsum2
      omega
    omega
  have hdiff_hm_disj : ∀ i1 i2, Disjoint (N_diff i1) (N_hm i2) := by
    intro i1 i2
    rw [Finset.disjoint_left]
    intro e he1 he2
    by_cases h0 : e ∈ N0_hm i2
    · have heS0 : e ∈ S0 := colourClass_subset S0 φ _ h0
      have hgt : p.r1 < e.card := (Finset.mem_filter.mp heS0).2
      by_cases h0' : e ∈ colourClass S0 φ (e_diff i1).1
      · have hne_c : (e_diff i1).1 ≠ (e_hm' i2).1 := by
          intro heq
          have hmem_hm := (e_hm' i2).2
          rw [← heq, Finset.mem_union] at hmem_hm
          rcases hmem_hm with hch | hcm
          · exact Finset.disjoint_left.mp hd_dh (e_diff i1).2 hch
          · exact Finset.disjoint_left.mp hd_md hcm (e_diff i1).2
        exact Finset.disjoint_left.mp (colourClass_disjoint S0 φ hne_c) h0' h0
      · have heG : e ∈ G := (hMdiff_in _ (e_diff i1).2).2.2.1 (Finset.mem_sdiff.mpr ⟨he1, h0'⟩)
        have heq2 : e.card = 2 := (Finset.mem_filter.mp heG).2
        have := hb.hr1_ge; omega
    · have heR1 : e ∈ R1 := (hN_hm_ext i2).2 (Finset.mem_sdiff.mpr ⟨he2, h0⟩)
      have hnot := (Finset.mem_sdiff.mp heR1).2
      exact hnot (Finset.mem_biUnion.mpr ⟨(e_diff i1).1, (e_diff i1).2, he1⟩)
  have hdiff_main_disj : ∀ i1 i3, Disjoint (N_diff i1) (N_main i3) := by
    intro i1 i3
    rw [Finset.disjoint_left]
    intro e he1 he3
    by_cases h0 : e ∈ M_main0 i3
    · have hgt : p.r1 < e.card := (Finset.mem_filter.mp (colourClass_subset S0 φ _ h0)).2
      by_cases h0' : e ∈ colourClass S0 φ (e_diff i1).1
      · have hne_c : (e_diff i1).1 ≠ (e_main i3).1 :=
          fun heq => Finset.disjoint_left.mp hd_dm (e_diff i1).2 (heq ▸ (e_main i3).2)
        exact Finset.disjoint_left.mp (colourClass_disjoint S0 φ hne_c) h0' h0
      · have heG : e ∈ G := (hMdiff_in _ (e_diff i1).2).2.2.1 (Finset.mem_sdiff.mpr ⟨he1, h0'⟩)
        have heq2 : e.card = 2 := (Finset.mem_filter.mp heG).2
        have := hb.hr1_ge; omega
    · rcases Finset.mem_union.mp (hN_main_sdiff_sub i3 (Finset.mem_sdiff.mpr ⟨he3, h0⟩)) with h1 | h2'
      · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨(e_diff i1).1, (e_diff i1).2, he1⟩))
      · exact (Finset.mem_sdiff.mp (hR2_sub_R1 h2')).2
          (Finset.mem_biUnion.mpr ⟨(e_diff i1).1, (e_diff i1).2, he1⟩)
  have hhm_main_disj : ∀ i2 i3, Disjoint (N_hm i2) (N_main i3) := by
    intro i2 i3
    rw [Finset.disjoint_left]
    intro e he2 he3
    by_cases h0 : e ∈ M_main0 i3
    · have hgt : p.r1 < e.card := (Finset.mem_filter.mp (colourClass_subset S0 φ _ h0)).2
      by_cases h0' : e ∈ N0_hm i2
      · have hne_c : (e_hm' i2).1 ≠ (e_main i3).1 := by
          intro heq
          rcases Finset.mem_union.mp (e_hm' i2).2 with hch | hcm
          · exact Finset.disjoint_left.mp hd_hm hch (heq ▸ (e_main i3).2)
          · exact Finset.disjoint_left.mp hd_mm hcm (heq ▸ (e_main i3).2)
        exact Finset.disjoint_left.mp (colourClass_disjoint S0 φ hne_c) h0' h0
      · have heR1 : e ∈ R1 := (hN_hm_ext i2).2 (Finset.mem_sdiff.mpr ⟨he2, h0'⟩)
        have heq2 : e.card = 2 := (Finset.mem_filter.mp (hR1_sub_G heR1)).2
        have := hb.hr1_ge; omega
    · rcases Finset.mem_union.mp (hN_main_sdiff_sub i3 (Finset.mem_sdiff.mpr ⟨he3, h0⟩)) with h1 | h2'
      · have hle : e.card ≤ p.r1 := (Finset.mem_filter.mp (Finset.sdiff_subset h1)).2
        have hnot0 : e ∉ N0_hm i2 := by
          intro hm; have hgt := (Finset.mem_filter.mp (colourClass_subset S0 φ _ hm)).2; omega
        have heR1 : e ∈ R1 := (hN_hm_ext i2).2 (Finset.mem_sdiff.mpr ⟨he2, hnot0⟩)
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ (hRabs_sub (hR1_sub_Rabs heR1)))
      · exact (Finset.mem_sdiff.mp h2').2 (Finset.mem_biUnion.mpr ⟨i2, Finset.mem_univ _, he2⟩)
  have hbuff_disj_prev : ∀ i4,
      (∀ i1, Disjoint (N_diff i1) (N_buff i4)) ∧
      (∀ i2, Disjoint (N_hm i2) (N_buff i4)) ∧
      (∀ i3, Disjoint (N_main i3) (N_buff i4)) := by
    intro i4
    have hsub_b : N_buff i4 ⊆ Hrem ∪ R3 := by
      have h := (hN_buff_ext i4).2
      simpa using h
    refine ⟨fun i1 => ?_, fun i2 => ?_, fun i3 => ?_⟩
    · rw [Finset.disjoint_left]
      intro e he1 he4
      rcases Finset.mem_union.mp (hsub_b he4) with hr | hr3
      · exact (Finset.mem_sdiff.mp (Finset.sdiff_subset hr)).2
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(e_diff i1).1, (e_diff i1).2, he1⟩))
      · exact (Finset.mem_sdiff.mp (hR2_sub_R1 (hR3_sub_R2 hr3))).2
          (Finset.mem_biUnion.mpr ⟨(e_diff i1).1, (e_diff i1).2, he1⟩)
    · rw [Finset.disjoint_left]
      intro e he2 he4
      rcases Finset.mem_union.mp (hsub_b he4) with hr | hr3
      · have hle : e.card ≤ p.r1 := hHrem_card e hr
        have hnot0 : e ∉ N0_hm i2 := by
          intro hm; have hgt := (Finset.mem_filter.mp (colourClass_subset S0 φ _ hm)).2; omega
        have heR1 : e ∈ R1 := (hN_hm_ext i2).2 (Finset.mem_sdiff.mpr ⟨he2, hnot0⟩)
        exact (Finset.mem_sdiff.mp (Finset.sdiff_subset hr)).2
          (Finset.mem_union_left _ (hRabs_sub (hR1_sub_Rabs heR1)))
      · exact (Finset.mem_sdiff.mp (hR3_sub_R2 hr3)).2
          (Finset.mem_biUnion.mpr ⟨i2, Finset.mem_univ _, he2⟩)
    · rw [Finset.disjoint_left]
      intro e he3 he4
      rcases Finset.mem_union.mp (hsub_b he4) with hr | hr3
      · exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_biUnion.mpr ⟨i3, Finset.mem_univ _, he3⟩)
      · exact (Finset.mem_sdiff.mp hr3).2 (Finset.mem_biUnion.mpr ⟨i3, Finset.mem_univ _, he3⟩)
  have hM_prev_disj : ∀ i j, i ≠ j → Disjoint (M_prev i) (M_prev j) := by
    intro i j hne
    have hne_e : e_tot i ≠ e_tot j := fun h => hne (e_tot.injective h)
    simp only [M_prev]
    cases hi : e_tot i with
    | inl x => cases x with
      | inl i1 => cases hj : e_tot j with
        | inl y => cases y with
          | inl j1 =>
            have hne1 : i1 ≠ j1 := fun h => hne_e (by rw [hi, hj, h])
            exfalso; apply hne1; apply Fin.ext; omega
          | inr j2 => exact hdiff_hm_disj i1 j2
        | inr y => cases y with
          | inl j3 => exact hdiff_main_disj i1 j3
          | inr j4 => exact (hbuff_disj_prev j4).1 i1
      | inr i2 => cases hj : e_tot j with
        | inl y => cases y with
          | inl j1 => exact (hdiff_hm_disj j1 i2).symm
          | inr j2 => exact hN_hm_disj i2 j2 (fun h => hne_e (by rw [hi, hj, h]))
        | inr y => cases y with
          | inl j3 => exact hhm_main_disj i2 j3
          | inr j4 => exact (hbuff_disj_prev j4).2.1 i2
    | inr x => cases x with
      | inl i3 => cases hj : e_tot j with
        | inl y => cases y with
          | inl j1 => exact (hdiff_main_disj j1 i3).symm
          | inr j2 => exact (hhm_main_disj j2 i3).symm
        | inr y => cases y with
          | inl j3 => exact hN_main_disj i3 j3 (fun h => hne_e (by rw [hi, hj, h]))
          | inr j4 => exact (hbuff_disj_prev j4).2.2 i3
      | inr i4 => cases hj : e_tot j with
        | inl y => cases y with
          | inl j1 => exact ((hbuff_disj_prev i4).1 j1).symm
          | inr j2 => exact ((hbuff_disj_prev i4).2.1 j2).symm
        | inr y => cases y with
          | inl j3 => exact ((hbuff_disj_prev i4).2.2 j3).symm
          | inr j4 => exact hN_buff_disj i4 j4 (fun h => hne_e (by rw [hi, hj, h]))
  -- Check coverage of `H` (F3)
  have hcover_H : ∀ e ∈ H, e ∈ R_final ∨ ∃ i : Fin k_tot, e ∈ M_prev i := by
    intro e heH
    by_cases hgt : p.r1 < e.card
    · have heS0 : e ∈ S0 := Finset.mem_filter.mpr ⟨heH, hgt⟩
      let c := φ ⟨e, heS0⟩
      have he_cc : e ∈ colourClass S0 φ c := (mem_colourClass_iff S0 φ c e).mpr ⟨heS0, rfl⟩
      have hc_in : c ∈ Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff ∪ Cfinal := by
        rw [hCunion]; exact Finset.mem_univ c
      have hnot_bf : c ∉ Cbuff ∪ Cfinal := fun hbf => hT1 c hbf ⟨e, heS0⟩ rfl
      simp only [Finset.mem_union] at hc_in hnot_bf
      push_neg at hnot_bf
      rcases hc_in with ((((hcm | hcd) | hch) | hcmain) | hcb) | hcf
      · let i2 : Fin k_hm := e_hm'.symm ⟨c, Finset.mem_union_right _ hcm⟩
        refine Or.inr ⟨e_tot.symm (Sum.inl (Sum.inr i2)), ?_⟩
        simp only [M_prev, Equiv.apply_symm_apply]
        exact (hN_hm_ext i2).1 (by simpa [N0_hm, i2] using he_cc)
      · let i1 : Fin k_diff := e_diff.symm ⟨c, hcd⟩
        refine Or.inr ⟨e_tot.symm (Sum.inl (Sum.inl i1)), ?_⟩
        simp only [M_prev, Equiv.apply_symm_apply]
        simpa [N_diff, i1] using (hMdiff_in c hcd).2.1 he_cc
      · let i2 : Fin k_hm := e_hm'.symm ⟨c, Finset.mem_union_left _ hch⟩
        refine Or.inr ⟨e_tot.symm (Sum.inl (Sum.inr i2)), ?_⟩
        simp only [M_prev, Equiv.apply_symm_apply]
        exact (hN_hm_ext i2).1 (by simpa [N0_hm, i2] using he_cc)
      · let i3 : Fin D := e_main.symm ⟨c, hcmain⟩
        refine Or.inr ⟨e_tot.symm (Sum.inr (Sum.inl i3)), ?_⟩
        simp only [M_prev, Equiv.apply_symm_apply]
        exact hN_main_ext i3 (by simpa [M_main0, i3] using he_cc)
      · exact absurd hcb hnot_bf.1
      · exact absurd hcf hnot_bf.2
    · have hle : e.card ≤ p.r1 := not_lt.mp hgt
      have he_small : e ∈ Hsmall := Finset.mem_filter.mpr ⟨heH, hle⟩
      by_cases heR : e ∈ Rres
      · by_cases heM : e ∈ Finset.univ.biUnion M_prev
        · rcases Finset.mem_biUnion.mp heM with ⟨i, _, hi⟩
          exact Or.inr ⟨i, hi⟩
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨heR, heM⟩)
      · by_cases heD : e ∈ Cdiff.biUnion Mdiff
        · rcases Finset.mem_biUnion.mp heD with ⟨c, hc, hce⟩
          let i1 : Fin k_diff := e_diff.symm ⟨c, hc⟩
          refine Or.inr ⟨e_tot.symm (Sum.inl (Sum.inl i1)), ?_⟩
          simp only [M_prev, Equiv.apply_symm_apply]
          simpa [N_diff, i1] using hce
        · have he_rem0 : e ∈ Hsmall_rem0 :=
            Finset.mem_sdiff.mpr ⟨he_small, fun h => by
              rcases Finset.mem_union.mp h with h1 | h2'
              · exact heR h1
              · exact heD h2'⟩
          by_cases heN : e ∈ Finset.univ.biUnion N_main
          · rcases Finset.mem_biUnion.mp heN with ⟨i3, _, hi3⟩
            refine Or.inr ⟨e_tot.symm (Sum.inr (Sum.inl i3)), ?_⟩
            simp only [M_prev, Equiv.apply_symm_apply]
            exact hi3
          · have he_rem : e ∈ Hrem := Finset.mem_sdiff.mpr ⟨he_rem0, heN⟩
            have he_b := hN_buff_cov_Hrem he_rem
            rcases Finset.mem_biUnion.mp he_b with ⟨i4, _, hi4⟩
            refine Or.inr ⟨e_tot.symm (Sum.inr (Sum.inr i4)), ?_⟩
            simp only [M_prev, Equiv.apply_symm_apply]
            exact (Finset.mem_sdiff.mp hi4).1
  -- =========================================================================
  -- STEP 9: Degree bound `finsetDeg R_final w ≤ n - k_tot - 1` (UC1, UC2, UC4)
  -- =========================================================================
  have hdeg_R_final : ∀ w : V, finsetDeg R_final w ≤ n - k_tot - 1 := by
    intro w
    by_cases hwU : w ∈ U
    · have hM_eq_star : ∀ i, M_prev i = (M_prev_star i).filter (fun e => 2 ≤ e.card) := by
        intro i
        have hfix : ∀ A : Finset (Finset V), A ⊆ H → A = A.filter (fun e => 2 ≤ e.card) := by
          intro A hA; ext e; simp only [Finset.mem_filter]
          exact ⟨fun he => ⟨he, h2 e (hA he)⟩, fun h => h.1⟩
        simp only [M_prev, M_prev_star]
        cases h : e_tot i with
        | inl x => cases x with
          | inl i1 => exact hfix _ (hMdiff_in _ (e_diff i1).2).2.2.2.1
          | inr i2 =>
            exact hfix _ (Finset.val_le_iff.mp (le_trans
              (Finset.single_le_sum (f := fun j => (N_hm j).val) (fun _ _ => Multiset.zero_le _)
                (Finset.mem_univ i2)) hN_hm_ed.2))
        | inr y => cases y with
          | inl i3 => rfl
          | inr i4 =>
            exact hfix _ (Finset.val_le_iff.mp (le_trans
              (Finset.single_le_sum (f := fun j => (N_buff j).val) (fun _ _ => Multiset.zero_le _)
                (Finset.mem_univ i4)) hN_buff_ed.2))
      have hMstar_sub_reg : ∀ i, ∀ e ∈ M_prev_star i, 2 ≤ e.card ∨ ∃ u : V, e = {u} := by
        intro i e he
        simp only [M_prev_star] at he
        cases h : e_tot i with
        | inl x => cases x with
          | inl i1 =>
            rw [h] at he; exact Or.inl (h2 e ((hMdiff_in _ (e_diff i1).2).2.2.2.1 he))
          | inr i2 =>
            rw [h] at he
            have heH : e ∈ H := Finset.val_le_iff.mp (le_trans
              (Finset.single_le_sum (f := fun j => (N_hm j).val) (fun _ _ => Multiset.zero_le _)
                (Finset.mem_univ i2)) hN_hm_ed.2) he
            exact Or.inl (h2 e heH)
        | inr y => cases y with
          | inl i3 =>
            rw [h] at he
            have hmem := Multiset.mem_of_le hN_main_star_ed.2 (mem_sum_val_iff.mpr ⟨i3, he⟩)
            simp only [regularisedHypergraph, Multiset.mem_add, Finset.mem_val, Multiset.mem_sum,
              Finset.mem_univ, true_and, Multiset.mem_replicate] at hmem
            rcases hmem with heH | ⟨u, _, rfl⟩
            · exact Or.inl (h2 e heH)
            · exact Or.inr ⟨u, rfl⟩
          | inr i4 =>
            rw [h] at he
            have heH : e ∈ H := Finset.val_le_iff.mp (le_trans
              (Finset.single_le_sum (f := fun j => (N_buff j).val) (fun _ _ => Multiset.zero_le _)
                (Finset.mem_univ i4)) hN_buff_ed.2) he
            exact Or.inl (h2 e heH)
      have hMstar_le : (∑ i : Fin k_tot, (M_prev_star i).val) ≤ regularisedHypergraph H := by
        rw [Multiset.le_iff_count]
        intro e
        by_cases hc2 : 2 ≤ e.card
        · have heq_cnt : Multiset.count e (∑ i : Fin k_tot, (M_prev_star i).val) =
              Multiset.count e (∑ i : Fin k_tot, (M_prev i).val) := by
            simp only [Multiset.count_sum']
            apply Finset.sum_congr rfl
            intro i _
            by_cases hm : e ∈ M_prev_star i
            · have hm' : e ∈ M_prev i := by rw [hM_eq_star i, Finset.mem_filter]; exact ⟨hm, hc2⟩
              rw [Multiset.count_eq_one_of_mem (M_prev_star i).nodup hm,
                  Multiset.count_eq_one_of_mem (M_prev i).nodup hm']
            · have hm' : e ∉ M_prev i := by rw [hM_eq_star i, Finset.mem_filter]; exact fun h => hm h.1
              rw [Multiset.count_eq_zero.mpr hm, Multiset.count_eq_zero.mpr hm']
          rw [heq_cnt]
          have hleH := Multiset.count_le_of_le e
            (sum_val_le_of_pairwise_disjoint hM_prev_sub_H hM_prev_disj)
          exact le_trans hleH (Multiset.count_le_of_le e (Multiset.le_add_right H.val _))
        · have hle_main : Multiset.count e (∑ i : Fin k_tot, (M_prev_star i).val) ≤
              Multiset.count e (∑ i3 : Fin D, (N_main_star i3).val) := by
            rw [Multiset.count_sum', Multiset.count_sum']
            have hsum_eq := Equiv.sum_comp e_tot.symm
              (fun i : Fin k_tot => Multiset.count e (M_prev_star i).val)
            rw [← hsum_eq]
            simp only [M_prev_star, Equiv.apply_symm_apply, Fintype.sum_sum_type]
            have h0_diff : ∑ i1 : Fin k_diff, Multiset.count e (N_diff i1).val = 0 := by
              apply Finset.sum_eq_zero; intro i1 _
              apply Multiset.count_eq_zero.mpr; intro hm
              exact hc2 (h2 e ((hMdiff_in _ (e_diff i1).2).2.2.2.1 hm))
            have h0_hm : ∑ i2 : Fin k_hm, Multiset.count e (N_hm i2).val = 0 := by
              apply Finset.sum_eq_zero; intro i2 _
              apply Multiset.count_eq_zero.mpr; intro hm
              have heH : e ∈ H := Finset.val_le_iff.mp (le_trans
                (Finset.single_le_sum (f := fun j => (N_hm j).val) (fun _ _ => Multiset.zero_le _)
                  (Finset.mem_univ i2)) hN_hm_ed.2) hm
              exact hc2 (h2 e heH)
            have h0_buff : ∑ i4 : Fin D', Multiset.count e (N_buff i4).val = 0 := by
              apply Finset.sum_eq_zero; intro i4 _
              apply Multiset.count_eq_zero.mpr; intro hm
              have heH : e ∈ H := Finset.val_le_iff.mp (le_trans
                (Finset.single_le_sum (f := fun j => (N_buff j).val) (fun _ _ => Multiset.zero_le _)
                  (Finset.mem_univ i4)) hN_buff_ed.2) hm
              exact hc2 (h2 e heH)
            rw [h0_diff, h0_hm, h0_buff]; omega
          exact le_trans hle_main (Multiset.count_le_of_le e hN_main_star_ed.2)
      have hacc := deg_accounting_1124 h2
        (Finset.Subset.trans Finset.sdiff_subset (Finset.Subset.trans hRres_sub_G hG_sub_H))
        hM_prev_sub_H hM_prev_disj
        (fun i => Finset.disjoint_left.mpr (fun e hei heR =>
          (Finset.mem_sdiff.mp heR).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hei⟩)))
        hM_eq_star hMstar_le hMstar_sub_reg w
      rw [hcard] at hacc
      let m_diff := (Finset.univ.filter (fun i1 : Fin k_diff => w ∉ vertsOf (N_diff i1))).card
      let m_hm := (Finset.univ.filter (fun i2 : Fin k_hm => w ∉ vertsOf (N_hm i2))).card
      let m_main := (Finset.univ.filter (fun i3 : Fin D => w ∉ vertsOf (N_main_star i3))).card
      let m_buff := (Finset.univ.filter (fun i4 : Fin D' => w ∉ vertsOf (N_buff i4))).card
      have hm_eq : (Finset.univ.filter (fun i : Fin k_tot => w ∉ vertsOf (M_prev_star i))).card =
          m_diff + m_hm + m_main + m_buff := by
        have hcard_sum : ∀ {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P],
            (Finset.univ.filter P).card = ∑ a : α, if P a then 1 else 0 := by
          intro α _ P _; simp [Finset.sum_boole]
        dsimp only [m_diff, m_hm, m_main, m_buff]
        rw [hcard_sum, hcard_sum, hcard_sum, hcard_sum, hcard_sum]
        rw [← Equiv.sum_comp e_tot.symm]
        simp only [M_prev_star, Equiv.apply_symm_apply, Fintype.sum_sum_type]
        omega
      have hacc' : finsetDeg R_final w + k_tot ≤
          finsetDeg H w + (m_diff + m_hm + m_main + m_buff) + (n - 3 - finsetDeg H w) := by
        simpa only [R_final, hm_eq] using hacc
      have hm_rest : (w ∉ S1 → m_hm + m_main + m_buff = 0) ∧ m_hm + m_main + m_buff ≤ 1 := by
        by_cases hU_le10 : ((highDegVerts (graphPart H) p.ε1 n).card : ℝ) ≤ (1 - 10 * p.ε1) * (n : ℝ)
        · have hpc_hm : PerfectCoverage U N_hm := by
            simpa [U, a1U, G, hU_le10] using hN_hm_cov
          have hU_le2 : ((highDegVerts (graphPart H) p.ε1 n).card : ℝ) ≤ (1 - 2 * p.ε1) * (n : ℝ) := by
            nlinarith only [hU_le10, hb.hε1_pos, (Nat.cast_nonneg (α := ℝ) n)]
          have hpc_main : PerfectCoverage U N_main_star := by
            simpa [multiGraphPart_regularised, U, a1U, G, hU_le2] using hN_main_star_cov
          have hpc_buff : PerfectCoverage U N_buff := by
            simpa [U, a1U, G, hU_le10] using hN_buff_cov_U
          have h1 : m_hm = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
            (fun i _ => not_not.mpr (hpc_hm i hwU)))
          have h2' : m_main = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
            (fun i _ => not_not.mpr (hpc_main i hwU)))
          have h3 : m_buff = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
            (fun i _ => not_not.mpr (hpc_buff i hwU)))
          omega
        · have hnp_hm : NearlyPerfectCoverage U S1 N_hm := by
            simpa [U, a1U, G, hU_le10] using hN_hm_cov
          have hnp_buff : NearlyPerfectCoverage U S3 N_buff := by
            simpa [U, a1U, G, hU_le10] using hN_buff_cov_U
          have hhm_le1 : m_hm ≤ 1 := hnp_hm.1 w hwU
          have hbuff_le1 : m_buff ≤ 1 := hnp_buff.1 w hwU
          have hhm_zero_of : w ∉ S1 → m_hm = 0 := by
            intro hnot
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _ hmiss
            exact hnot ((hnp_hm.2 i).2 (Finset.mem_sdiff.mpr ⟨hwU, hmiss⟩))
          have hbuff_zero_of : w ∉ S3 → m_buff = 0 := by
            intro hnot
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _ hmiss
            exact hnot ((hnp_buff.2 i).2 (Finset.mem_sdiff.mpr ⟨hwU, hmiss⟩))
          have hmain_props : (w ∉ S2 → m_main = 0) ∧ m_main ≤ 1 := by
            by_cases hU_le2 : ((highDegVerts (graphPart H) p.ε1 n).card : ℝ) ≤ (1 - 2 * p.ε1) * (n : ℝ)
            · have hpc_main : PerfectCoverage U N_main_star := by
                simpa [multiGraphPart_regularised, U, a1U, G, hU_le2] using hN_main_star_cov
              have h0 : m_main = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
                (fun i _ => not_not.mpr (hpc_main i hwU)))
              omega
            · have hnp_main : NearlyPerfectCoverage U S2 N_main_star := by
                simpa [multiGraphPart_regularised, U, a1U, G, hU_le2] using hN_main_star_cov
              refine ⟨fun hnot => ?_, hnp_main.1 w hwU⟩
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro i _ hmiss
              exact hnot ((hnp_main.2 i).2 (Finset.mem_sdiff.mpr ⟨hwU, hmiss⟩))
          constructor
          · intro hnotS1
            have hnotS2 : w ∉ S2 := fun h => hnotS1 (hS2_sub_S1 h)
            have hnotS3 : w ∉ S3 := fun h => hnotS2 (hS3_sub_S2 h)
            have := hhm_zero_of hnotS1
            have := hmain_props.1 hnotS2
            have := hbuff_zero_of hnotS3
            omega
          · by_cases hhm0 : m_hm = 0
            · by_cases hmain0 : m_main = 0
              · omega
              · have hnotS3 : w ∉ S3 := by
                  obtain ⟨i3, hi3⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hmain0)
                  rw [Finset.mem_filter] at hi3
                  intro hwS3
                  exact (Finset.mem_sdiff.mp hwS3).2
                    (Finset.mem_biUnion.mpr ⟨i3, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hwU, hi3.2⟩⟩)
                have := hbuff_zero_of hnotS3
                omega
            · have hnotS2 : w ∉ S2 := by
                obtain ⟨i2, hi2⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hhm0)
                rw [Finset.mem_filter] at hi2
                intro hwS2
                exact (Finset.mem_sdiff.mp hwS2).2
                  (Finset.mem_biUnion.mpr ⟨i2, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hwU, hi2.2⟩⟩)
              have hnotS3 : w ∉ S3 := fun h => hnotS2 (hS3_sub_S2 h)
              have := hmain_props.1 hnotS2
              have := hbuff_zero_of hnotS3
              omega
      have hm_diff_le1 : m_diff ≤ 1 := by
        calc m_diff ≤ (Finset.univ : Finset (Fin k_diff)).card := Finset.card_filter_le _ _
          _ = k_diff := by simp
          _ ≤ 1 := hCdiff_le1
      have hdegH_le : finsetDeg H w ≤ n - 1 := by
        have := finsetDeg_le_card_sub_one hlin h2 w; rw [hcard] at this; exact this
      by_cases hdn1 : finsetDeg H w = n - 1
      · have hw_n1 : w ∈ degEqVerts H (n - 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdn1⟩
        have hmd0 : m_diff = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i1 _ hmiss
          exact hmiss ((hMdiff_in _ (e_diff i1).2).2.2.2.2.1 hw_n1)
        have hnotS1 : w ∉ S1 := by
          intro hwS1
          exact (Finset.mem_sdiff.mp (hS1_sub_S hwS1)).2 hw_n1
        have hrest0 := hm_rest.1 hnotS1
        omega
      · by_cases hdn2 : finsetDeg H w = n - 2
        · have hm_le1 : m_diff + m_hm + m_main + m_buff ≤ 1 := by
            by_cases hmd0 : m_diff = 0
            · omega
            · obtain ⟨i1, hi1⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hmd0)
              rw [Finset.mem_filter] at hi1
              have hnotS1 : w ∉ S1 := by
                intro hwS1
                exact (Finset.mem_sdiff.mp hwS1).2
                  (Finset.mem_biUnion.mpr ⟨(e_diff i1).1, (e_diff i1).2,
                    Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdn2⟩, hi1.2⟩⟩)
              have hrest0 := hm_rest.1 hnotS1
              omega
          omega
        · have hdn3 : finsetDeg H w ≤ n - 3 := by omega
          omega
    · have hG_lt : (finsetDeg G w : ℝ) < (1 - p.ε1) * (n : ℝ) := by
        by_contra hge
        push_neg at hge
        apply hwU
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have hRres_w := hRres.2.1 w
      rw [hcard, abs_le] at hRres_w
      have hRfin_le : (finsetDeg R_final w : ℝ) ≤ (finsetDeg Rres w : ℝ) :=
        Nat.cast_le.mpr (finsetDeg_mono Finset.sdiff_subset w)
      have hCprev_card : k_tot = (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff).card := by
        have h1 : (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff ∪ Cfinal).card = n := by
          rw [hCunion, Finset.card_univ, Fintype.card_fin]
        have hd_cf : Disjoint (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff) Cfinal := by
          simp only [Finset.disjoint_union_left]
          exact ⟨⟨⟨⟨hd_mf, hd_df⟩, hd_hf⟩, hd_mf'⟩, hd_bf⟩
        rw [Finset.card_union_of_disjoint hd_cf] at h1
        omega
      have hCfinal_lb : (p.ρ1 - 15 * Real.sqrt p.γ1) * (n : ℝ) ≤ (Cfinal.card : ℝ) := by
        have h1 : (k_tot : ℝ) ≤ (1 - p.ρ1 + 15 * Real.sqrt p.γ1) * (n : ℝ) := by
          rw [hCprev_card]; exact hCprev_ub
        have h2' : (k_tot : ℝ) + (Cfinal.card : ℝ) = (n : ℝ) := by exact_mod_cast hk_tot_eq
        linarith only [h1, h2']
      have hreal : (finsetDeg R_final w : ℝ) + 1 ≤ (Cfinal.card : ℝ) := by
        nlinarith only [hRfin_le, hRres_w.2, hG_lt, hCfinal_lb, hb.hρ1_pos, hb.hε1_pos,
          hb.hγ1_le_sqrt, hb.hξ_le_ρε, hb.hn_ρε, (Nat.cast_nonneg (α := ℝ) n)]
      have hnat : finsetDeg R_final w + 1 ≤ Cfinal.card := by exact_mod_cast hreal
      omega
  exact ⟨k_tot, R_final, M_prev, hk_tot_le,
    Finset.Subset.trans Finset.sdiff_subset hRres_sub_G,
    hM_prev_match, hM_prev_sub_H, hM_prev_disj,
    fun i => Finset.disjoint_left.mpr (fun e hei heR =>
      (Finset.mem_sdiff.mp heR).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hei⟩)),
    hcover_H, hdeg_R_final⟩

end FixedParams

section MainTheorem

set_option maxHeartbeats 600000 in
/-- Steps 4--9 of Section 11 (Case A1): `Chain (fun p n => A1Data p n → A1Final p n)`. -/
theorem chain_steps49
    (h7 : Sec7Bundle)
    (h8 : Sec8Bundle)
    (h10 : Sec10Bundle) :
    Chain (fun p n => A1Data p n → A1Final p n) := by
  obtain ⟨β0_713, hβ0_713_pos, _, h713_base⟩ := h7.lemma713
  obtain ⟨c0_712, hc0_712_pos, _, h712_base⟩ := h7.lemma712
  obtain ⟨c0_106, hc0_106_pos, _, h106_base⟩ := h10.lemma106
  obtain ⟨c0_82, hc0_82_pos, _, h82_base⟩ := h8.lemma82
  obtain ⟨c0_83, hc0_83_pos, _, h83_base⟩ := h8.lemma83
  intro ε2 _ _
  refine ⟨1, zero_lt_one, le_rfl, ?_⟩
  intro ρ2 _ _
  refine ⟨1, zero_lt_one, le_rfl, ?_⟩
  intro γ2 _ _
  refine ⟨1, zero_lt_one, le_rfl, ?_⟩
  intro δ _ _
  refine ⟨1, zero_lt_one, le_rfl, ?_⟩
  intro σ _ _
  let ρ10 := min (1 / 4 : ℝ) (min c0_712 (min c0_106 (min c0_82 c0_83)))
  have hρ10_pos : 0 < ρ10 := lt_min (by norm_num)
    (lt_min hc0_712_pos (lt_min hc0_106_pos (lt_min hc0_82_pos hc0_83_pos)))
  have hρ10_le1 : ρ10 ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  refine ⟨ρ10, hρ10_pos, hρ10_le1, ?_⟩
  intro ρ1 hρ1 hρ1le
  have hρ1_le_quarter : ρ1 ≤ 1 / 4 := le_trans hρ1le (min_le_left _ _)
  have hρ1_le_712 : ρ1 ≤ c0_712 :=
    le_trans hρ1le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hρ1_le_106 : ρ1 ≤ c0_106 :=
    le_trans hρ1le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hρ1_le_82 : ρ1 ≤ c0_82 :=
    le_trans hρ1le (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hρ1_le_83 : ρ1 ≤ c0_83 :=
    le_trans hρ1le (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  let ε10 := min (ρ1 / 40) (min c0_712 (min c0_106 (min c0_82 c0_83)))
  have hε10_pos : 0 < ε10 := lt_min (by linarith only [hρ1])
    (lt_min hc0_712_pos (lt_min hc0_106_pos (lt_min hc0_82_pos hc0_83_pos)))
  have hε10_le1 : ε10 ≤ 1 := le_trans (min_le_left _ _) (by linarith only [hρ1_le_quarter])
  refine ⟨ε10, hε10_pos, hε10_le1, ?_⟩
  intro ε1 hε1 hε1le
  have hε1_le_ρ1 : ε1 ≤ ρ1 / 40 := le_trans hε1le (min_le_left _ _)
  have hε1_le_712 : ε1 ≤ c0_712 :=
    le_trans hε1le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε1_le_106 : ε1 ≤ c0_106 :=
    le_trans hε1le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε1_le_82 : ε1 ≤ c0_82 :=
    le_trans hε1le (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hε1_le_83 : ε1 ≤ c0_83 :=
    le_trans hε1le (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  obtain ⟨γ0_712, hγ0_712_pos, _, h712_γ⟩ := h712_base ε1 hε1 hε1_le_712 ρ1 hρ1 hρ1_le_712
  obtain ⟨γ0_82, hγ0_82_pos, _, h82_γ⟩ := h82_base ρ1 hρ1 hρ1_le_82 ε1 hε1 hε1_le_82
  obtain ⟨γ0_83, hγ0_83_pos, _, h83_γ⟩ := h83_base ε1 hε1 hε1_le_83 ρ1 hρ1 hρ1_le_83
  let γ10 := min ((ρ1 * ε1 / 100) ^ 2)
    (min (2 * γ0_712 / 3) (min (γ0_82 / 2) ((γ0_83 / 10) ^ 2)))
  have hγ10_pos : 0 < γ10 := lt_min (by positivity)
    (lt_min (by linarith only [hγ0_712_pos]) (lt_min (by linarith only [hγ0_82_pos]) (by positivity)))
  have hγ10_le1 : γ10 ≤ 1 := by
    have h1 : ρ1 * ε1 / 100 ≤ 1 := by nlinarith only [hρ1, hρ1_le_quarter, hε1, hε1_le_ρ1]
    have h2 : (ρ1 * ε1 / 100) ^ 2 ≤ 1 := by nlinarith only [h1, mul_pos hρ1 hε1]
    exact le_trans (min_le_left _ _) h2
  refine ⟨γ10, hγ10_pos, hγ10_le1, ?_⟩
  intro γ1 hγ1 hγ1le
  have hγ1_le_sq : γ1 ≤ (ρ1 * ε1 / 100) ^ 2 := le_trans hγ1le (min_le_left _ _)
  have hγ1_sqrt : Real.sqrt γ1 ≤ ρ1 * ε1 / 100 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact hγ1_le_sq
  have hγ1_le1 : γ1 ≤ 1 := le_trans hγ1le hγ10_le1
  have hγ1_712 : 3 * γ1 / 2 ≤ γ0_712 := by
    have h := le_trans hγ1le (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith only [h]
  have hγ1_82 : 2 * γ1 ≤ γ0_82 := by
    have h := le_trans hγ1le (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
    linarith only [h]
  have hγ1_83 : 10 * Real.sqrt γ1 ≤ γ0_83 := by
    have h := le_trans hγ1le (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hsq : Real.sqrt γ1 ≤ γ0_83 / 10 := by
      rw [Real.sqrt_le_left (by positivity)]; exact h
    linarith only [hsq]
  obtain ⟨κ0_712, hκ0_712_pos, _, h712_κ⟩ := h712_γ (3 * γ1 / 2) (by linarith only [hγ1]) hγ1_712
  obtain ⟨β0_82, hβ0_82_pos, _, ξ0_82, hξ0_82_pos, _, r0_82, _, h82_βξr⟩ :=
    h82_γ (2 * γ1) (by linarith only [hγ1]) hγ1_82
  obtain ⟨ξ0_83, hξ0_83_pos, _, r0_83, _, h83_ξr⟩ :=
    h83_γ (10 * Real.sqrt γ1) (by positivity) hγ1_83
  let κ0 := min γ1 κ0_712
  have hκ0_pos : 0 < κ0 := lt_min hγ1 hκ0_712_pos
  have hκ0_le1 : κ0 ≤ 1 := le_trans (min_le_left _ _) hγ1_le1
  refine ⟨κ0, hκ0_pos, hκ0_le1, ?_⟩
  intro κ hκ hκle
  have hκ_712 : κ ≤ κ0_712 := le_trans hκle (min_le_right _ _)
  obtain ⟨ξ0_712, hξ0_712_pos, _, h712_ξ⟩ := h712_κ κ hκ hκ_712
  let β0 := min γ1 (min β0_713 (min (β0_82 / 2) c0_106))
  have hβ0_pos : 0 < β0 := lt_min hγ1 (lt_min hβ0_713_pos
    (lt_min (by linarith only [hβ0_82_pos]) hc0_106_pos))
  have hβ0_le1 : β0 ≤ 1 := le_trans (min_le_left _ _) hγ1_le1
  refine ⟨β0, hβ0_pos, hβ0_le1, ?_⟩
  intro β hβ hβle
  have hβ_le_γ1 : β ≤ γ1 := le_trans hβle (min_le_left _ _)
  have hβ_713 : β ≤ β0_713 :=
    le_trans hβle (le_trans (min_le_right _ _) (min_le_left _ _))
  have hβ_82 : 2 * β ≤ β0_82 := by
    have h := le_trans hβle (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
    linarith only [h]
  have hβ_106 : β / 2 ≤ c0_106 := by
    have h := le_trans hβle (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
    linarith only [h, hβ]
  obtain ⟨n0_713, _, h713_n⟩ := h713_base β hβ hβ_713
  obtain ⟨r10_106, _, ξ0_106, hξ0_106_pos, _, h106_r1ξ⟩ :=
    h106_base ρ1 hρ1 hρ1_le_106 ε1 hε1 hε1_le_106 (β / 2) (by linarith only [hβ]) hβ_106
  let r10 := max 2 (max r10_106 (max r0_82 r0_83))
  refine ⟨r10, le_trans (by decide : 1 ≤ 2) (le_max_left _ _), ?_⟩
  intro r1 hr1
  have hr1_ge2 : 2 ≤ r1 := le_trans (le_max_left _ _) hr1
  have hr1_106 : r10_106 ≤ r1 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr1
  have hr1_82 : r0_82 ≤ r1 :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hr1
  have hr1_83 : r0_83 ≤ r1 :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hr1
  let ξ0 := min (γ1 / 10) (min (ρ1 * ε1 / 4) (min ξ0_712 (min ξ0_106 (min ξ0_82 ξ0_83))))
  have hξ0_pos : 0 < ξ0 := lt_min (by linarith only [hγ1])
    (lt_min (by positivity) (lt_min hξ0_712_pos (lt_min hξ0_106_pos (lt_min hξ0_82_pos hξ0_83_pos))))
  have hξ0_le1 : ξ0 ≤ 1 := le_trans (min_le_left _ _) (by linarith only [hγ1_le1])
  refine ⟨ξ0, hξ0_pos, hξ0_le1, ?_⟩
  intro ξ hξ hξle
  have hξ_le_γ1 : ξ ≤ γ1 / 10 := le_trans hξle (min_le_left _ _)
  have hξ_le_ρε : ξ ≤ ρ1 * ε1 / 4 :=
    le_trans hξle (le_trans (min_le_right _ _) (min_le_left _ _))
  have hξ_712 : ξ ≤ ξ0_712 :=
    le_trans hξle (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hξ_106 : ξ ≤ ξ0_106 :=
    le_trans hξle (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hξ_82 : ξ ≤ ξ0_82 :=
    le_trans hξle (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have hξ_83 : ξ ≤ ξ0_83 :=
    le_trans hξle (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))
  obtain ⟨n0_712, _, h712_n⟩ := h712_ξ ξ hξ hξ_712
  obtain ⟨n0_106, _, h106_n⟩ := h106_r1ξ r1 hr1_106 ξ hξ hξ_106
  obtain ⟨n0_82, _, h82_n⟩ := h82_βξr (2 * β) (by linarith only [hβ]) hβ_82 ξ hξ hξ_82 r1 hr1_82
  obtain ⟨n0_83, _, h83_n⟩ := h83_ξr ξ hξ hξ_83 r1 hr1_83
  let r00 := max 1 (Nat.ceil (4 * (r1 : ℝ) / β))
  refine ⟨r00, le_max_left _ _, ?_⟩
  intro r0 hr0
  have hr0_pos : 1 ≤ r0 := le_trans (le_max_left _ _) hr0
  have hr0_large : 2 * (r1 : ℝ) / (r0 : ℝ) ≤ β / 2 := by
    have h0 : Nat.ceil (4 * (r1 : ℝ) / β) ≤ r0 := le_trans (le_max_right _ _) hr0
    have h1 : 4 * (r1 : ℝ) / β ≤ (r0 : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h0)
    have hr0_rpos : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast hr0_pos
    rw [div_le_iff₀ hr0_rpos]
    have h2 : 4 * (r1 : ℝ) ≤ (r0 : ℝ) * β := (div_le_iff₀ hβ).mp h1
    linarith only [h2]
  let n0_arith := max 64
    (max (Nat.ceil (4 * (8 / β + 10) / γ1))
      (max (Nat.ceil (4 / (ρ1 * ε1)))
        (max (Nat.ceil (1 / Real.sqrt γ1))
          (max (Nat.ceil (8 / β)) (Nat.ceil (10 / ε1))))))
  let n0 := max n0_arith (max n0_713 (max n0_712 (max n0_106 (max n0_82 n0_83))))
  refine ⟨n0, le_trans (by decide : 1 ≤ 64) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro n hn
  have hn_arith : n0_arith ≤ n := le_trans (le_max_left _ _) hn
  have hn_ge64 : 64 ≤ n := le_trans (le_max_left _ _) hn_arith
  have hn_713 : n0_713 ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_712 : n0_712 ≤ n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hn
  have hn_106 : n0_106 ≤ n :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) hn
  have hn_82 : n0_82 ≤ n :=
    le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hn
  have hn_83 : n0_83 ≤ n :=
    le_trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hn
  have hn_γ1 : 8 / β + 10 ≤ γ1 * (n : ℝ) / 4 := by
    have h0 : Nat.ceil (4 * (8 / β + 10) / γ1) ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_arith
    have h1 : 4 * (8 / β + 10) / γ1 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h0)
    have h2 : 4 * (8 / β + 10) ≤ (n : ℝ) * γ1 := (div_le_iff₀ hγ1).mp h1
    linarith only [h2]
  have hn_ρε : 1 ≤ ρ1 * ε1 * (n : ℝ) / 4 := by
    have h0 : Nat.ceil (4 / (ρ1 * ε1)) ≤ n :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hn_arith
    have h1 : 4 / (ρ1 * ε1) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h0)
    have h2 : 4 ≤ (n : ℝ) * (ρ1 * ε1) := (div_le_iff₀ (mul_pos hρ1 hε1)).mp h1
    linarith only [h2]
  have hn_sqrtγ1 : 1 ≤ Real.sqrt γ1 * (n : ℝ) := by
    have h0 : Nat.ceil (1 / Real.sqrt γ1) ≤ n :=
      le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right _ _)) (le_max_right _ _)) hn_arith
    have h1 : 1 / Real.sqrt γ1 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h0)
    have h2 : 1 ≤ (n : ℝ) * Real.sqrt γ1 := (div_le_iff₀ (Real.sqrt_pos.mpr hγ1)).mp h1
    linarith only [h2]
  have hn_β : 2 ≤ β * (n : ℝ) / 4 := by
    have h0 : Nat.ceil (8 / β) ≤ n :=
      le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hn_arith
    have h1 : 8 / β ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h0)
    have h2 : 8 ≤ (n : ℝ) * β := (div_le_iff₀ hβ).mp h1
    linarith only [h2]
  have hn_ε1 : 10 ≤ ε1 * (n : ℝ) := by
    have h0 : Nat.ceil (10 / ε1) ≤ n :=
      le_trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hn_arith
    have h1 : 10 / ε1 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h0)
    have h2 : 10 ≤ (n : ℝ) * ε1 := (div_le_iff₀ hε1).mp h1
    linarith only [h2]
  let p : EFLParams := ⟨r0, r1, ξ, β, κ, γ1, ε1, ρ1, σ, δ, γ2, ρ2, ε2⟩
  exact steps49_at_params p n
    ⟨hρ1, hρ1_le_quarter, hε1, hε1_le_ρ1, hγ1, hγ1_sqrt, hγ1_le1, hβ, hβ_le_γ1,
     hr1_ge2, hξ, hξ_le_γ1, hξ_le_ρε, hr0_pos, hr0_large,
     hn_ge64, hn_γ1, hn_ρε, hn_sqrtγ1, hn_β, hn_ε1⟩
    ⟨h713_n n hn_713, h712_n n hn_712, h106_n n hn_106, h82_n n hn_82, h83_n n hn_83⟩

end MainTheorem

end ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Steps49
