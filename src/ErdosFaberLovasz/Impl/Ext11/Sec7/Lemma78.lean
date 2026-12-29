import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Section 7: Lemma 7.8 — Absorption for pseudorandom matchings with a large high-degree set

Formalization of Lemma 7.8 from Kang–Kelly–Kühn–Methuku–Osthus (2023),
*A proof of the Erdős–Faber–Lovász conjecture*, arXiv:2101.04698v3, Section 7.2.

When `|U| ≥ n / 100`, we extend the edge-disjoint pseudorandom matchings `N 0, ..., N (k - 1)`
one by one using pairwise disjoint edges from the absorber `R`. In each step, after adjusting
the parity of `U \ V(N i)` by either one edge to `(V \ U) \ V(N i)` (when `|U| ≤ (1 - 2 ε) n`)
or one fresh defect vertex in `S \ V(N i)` (when `|U| > (1 - 2 ε) n`), we find a perfect
matching on the resulting even-sized subset `A ⊆ U \ V(N i)` by taking a balanced max-cut
`(A₁, A₂)` of `R_rem[A]` and verifying Hall's marriage condition via upper regularity.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec7.Lemma78

open scoped BigOperators
open ErdosFaberLovasz.Specs.Ext11Framework

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma card_two_of_mem_multiGraphPart {H : Multiset (Finset V)} {e : Finset V}
    (he : e ∈ multiGraphPart H) : e.card = 2 := by
  simp only [multiGraphPart, Multiset.mem_toFinset, Multiset.mem_filter] at he
  exact he.2

omit [Fintype V] in
private lemma mem_of_mem_multiGraphPart {H : Multiset (Finset V)} {e : Finset V}
    (he : e ∈ multiGraphPart H) : e ∈ H := by
  simp only [multiGraphPart, Multiset.mem_toFinset, Multiset.mem_filter] at he
  exact he.1

private lemma mem_nbrs_symm {G : Finset (Finset V)} {u v : V} :
    v ∈ nbrs G u ↔ u ∈ nbrs G v := by
  simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hne, he⟩
  · exact ⟨hne.symm, by rwa [Finset.pair_comm]⟩
  · exact ⟨hne.symm, by rwa [Finset.pair_comm]⟩

private lemma not_mem_nbrs_self {G : Finset (Finset V)} {u : V} :
    u ∉ nbrs G u := by
  simp [nbrs]

private lemma nbrs_incident_card_eq_finsetDeg {G : Finset (Finset V)}
    (hG : ∀ e ∈ G, e.card = 2) {U : Finset V} {v : V} (hv : v ∈ U) :
    (nbrs (incidentSubgraph G U) v).card = finsetDeg G v := by
  unfold nbrs incidentSubgraph finsetDeg
  refine Finset.card_bij (fun u _ => ({v, u} : Finset V)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu.2.1, by simp⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    have hmem : u₁ ∈ ({v, u₂} : Finset V) := by
      rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact (hu₁.1 rfl).elim
    · rfl
  · intro e he
    simp only [Finset.mem_filter] at he
    rcases Finset.card_eq_two.mp (hG e he.1) with ⟨a, b, hab, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he.2 with rfl | rfl
    · refine ⟨b, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hab.symm, he.1, ⟨v, Finset.mem_inter.mpr ⟨by simp, hv⟩⟩⟩
    · refine ⟨a, ?_, Finset.pair_comm v a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hab, ?_, ?_⟩
      · rw [Finset.pair_comm]; exact he.1
      · exact ⟨v, Finset.mem_inter.mpr ⟨by simp, hv⟩⟩

omit [Fintype V] in
private lemma crossEdges_card_le {G' : Finset (Finset V)} (hG' : ∀ e ∈ G', e.card = 2)
    {X Y : Finset V} (hXY : Disjoint X Y) :
    (crossEdges G' X Y).card ≤ X.card * Y.card := by
  calc
    (crossEdges G' X Y).card ≤ ((X ×ˢ Y).image (fun p => ({p.1, p.2} : Finset V))).card := by
      refine Finset.card_le_card ?_
      intro e he
      simp only [crossEdges, Finset.mem_filter] at he
      rcases he.2.1 with ⟨x, hx⟩
      rcases he.2.2 with ⟨y, hy⟩
      rw [Finset.mem_inter] at hx hy
      have hxy : x ≠ y := fun h => by
        subst h
        exact Finset.disjoint_left.mp hXY hx.2 hy.2
      have hsub : ({x, y} : Finset V) ⊆ e := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx.1
        · exact hy.1
      have heq : ({x, y} : Finset V) = e :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy, hG' e he.1])
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx.2, hy.2⟩, heq⟩
    _ ≤ (X ×ˢ Y).card := Finset.card_image_le
    _ = X.card * Y.card := Finset.card_product X Y

private lemma sum_remNbrs_le_crossEdges {G' R Rrem : Finset (Finset V)}
    (hRG' : R ⊆ G') (hRrem : Rrem ⊆ R)
    {X Y : Finset V} (hXY : Disjoint X Y) :
    ∑ u ∈ X, (nbrs Rrem u ∩ Y).card ≤ (crossEdges G' X Y ∩ R).card := by
  have h1 : ∑ u ∈ X, (nbrs Rrem u ∩ Y).card =
      (X.sigma (fun u => nbrs Rrem u ∩ Y)).card := by
    rw [Finset.card_sigma]
  rw [h1]
  refine Finset.card_le_card_of_injOn (fun p => ({p.1, p.2} : Finset V)) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_inter, nbrs, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp
    have heR : ({p.1, p.2} : Finset V) ∈ R := hRrem hp.2.1.2
    have heG' : ({p.1, p.2} : Finset V) ∈ G' := hRG' heR
    simp only [Finset.mem_coe, Finset.mem_inter, crossEdges, Finset.mem_filter]
    exact ⟨⟨heG', ⟨p.1, Finset.mem_inter.mpr ⟨by simp, hp.1⟩⟩,
      ⟨p.2, Finset.mem_inter.mpr ⟨by simp, hp.2.2⟩⟩⟩, heR⟩
  · intro p hp q hq heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_inter] at hp hq
    have hmem1 : p.1 ∈ ({q.1, q.2} : Finset V) := by rw [← heq]; simp
    have hmem2 : p.2 ∈ ({q.1, q.2} : Finset V) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have hp1q1 : p.1 = q.1 := by
      rcases hmem1 with h | h
      · exact h
      · exfalso
        exact Finset.disjoint_left.mp hXY hp.1 (h ▸ hq.2.2)
    have hp2q2 : p.2 = q.2 := by
      rcases hmem2 with h | h
      · exfalso
        exact Finset.disjoint_left.mp hXY (h ▸ hq.1) hp.2.2
      · exact h
    exact Sigma.ext hp1q1 (heq_of_eq hp2q2)

private lemma nbrs_sdiff_card_ge {R Used : Finset (Finset V)} {u : V} {X : Finset V} :
    (nbrs R u ∩ X).card ≤ (nbrs (R \ Used) u ∩ X).card + finsetDeg Used u := by
  have hsub : nbrs R u ∩ X ⊆ (nbrs (R \ Used) u ∩ X) ∪ nbrs Used u := by
    intro w hw
    simp only [Finset.mem_inter, Finset.mem_union, nbrs, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff] at hw ⊢
    by_cases hmem : ({u, w} : Finset V) ∈ Used
    · exact Or.inr ⟨hw.1.1, hmem⟩
    · exact Or.inl ⟨⟨hw.1.1, hw.1.2, hmem⟩, hw.2⟩
  have hdeg : (nbrs Used u).card ≤ finsetDeg Used u := by
    unfold nbrs finsetDeg
    refine Finset.card_le_card_of_injOn (fun w => ({u, w} : Finset V)) ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨hw.2, by simp⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      have hm : w₁ ∈ ({u, w₂} : Finset V) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact (hw₁.1 rfl).elim
      · rfl
  calc
    (nbrs R u ∩ X).card ≤ ((nbrs (R \ Used) u ∩ X) ∪ nbrs Used u).card :=
      Finset.card_le_card hsub
    _ ≤ (nbrs (R \ Used) u ∩ X).card + (nbrs Used u).card := Finset.card_union_le _ _
    _ ≤ (nbrs (R \ Used) u ∩ X).card + finsetDeg Used u := Nat.add_le_add_left hdeg _

omit [Fintype V] in
private lemma finsetDeg_matching_le_one {P : Finset (Finset V)} (hP : IsMatching P) (v : V) :
    finsetDeg P v ≤ 1 := by
  unfold finsetDeg
  refine Finset.card_le_one.mpr ?_
  intro e₁ he₁ e₂ he₂
  simp only [Finset.mem_filter] at he₁ he₂
  by_contra hne
  exact Finset.disjoint_left.mp (hP e₁ he₁.1 e₂ he₂.1 hne) he₁.2 he₂.2

omit [Fintype V] in
private lemma finsetDeg_union_le {A B : Finset (Finset V)} (v : V) :
    finsetDeg (A ∪ B) v ≤ finsetDeg A v + finsetDeg B v := by
  unfold finsetDeg
  rw [Finset.filter_union]
  exact Finset.card_union_le _ _

omit [Fintype V] in
private lemma vertsOf_union (M P : Finset (Finset V)) :
    vertsOf (M ∪ P) = vertsOf M ∪ vertsOf P := by
  ext x
  simp only [vertsOf, Finset.mem_biUnion, Finset.mem_union, id_eq]
  constructor
  · rintro ⟨e, heM | heP, hxe⟩
    · exact Or.inl ⟨e, heM, hxe⟩
    · exact Or.inr ⟨e, heP, hxe⟩
  · rintro (⟨e, heM, hxe⟩ | ⟨e, heP, hxe⟩)
    · exact ⟨e, Or.inl heM, hxe⟩
    · exact ⟨e, Or.inr heP, hxe⟩

omit [Fintype V] in
private lemma isMatching_union {M P : Finset (Finset V)}
    (hM : IsMatching M) (hP : IsMatching P)
    (hdisj : Disjoint (vertsOf M) (vertsOf P)) :
    IsMatching (M ∪ P) := by
  intro e he f hf hne
  rw [Finset.mem_union] at he hf
  rcases he with heM | heP <;> rcases hf with hfM | hfP
  · exact hM e heM f hfM hne
  · exact Disjoint.mono (Finset.subset_biUnion_of_mem id heM)
      (Finset.subset_biUnion_of_mem id hfP) hdisj
  · exact (Disjoint.mono (Finset.subset_biUnion_of_mem id hfM)
      (Finset.subset_biUnion_of_mem id heP) hdisj).symm
  · exact hP e heP f hfP hne

omit [Fintype V] in
private lemma isMatching_insert {P : Finset (Finset V)} {e : Finset V}
    (hP : IsMatching P) (he : Disjoint e (vertsOf P)) :
    IsMatching (insert e P) := by
  intro a ha b hb hne
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | haP <;> rcases hb with rfl | hbP
  · exact (hne rfl).elim
  · exact Disjoint.mono_right (Finset.subset_biUnion_of_mem id hbP) he
  · exact (Disjoint.mono_right (Finset.subset_biUnion_of_mem id haP) he).symm
  · exact hP a haP b hbP hne

omit [Fintype V] in
private lemma vertsOf_insert (e : Finset V) (P : Finset (Finset V)) :
    vertsOf (insert e P) = e ∪ vertsOf P := by
  unfold vertsOf
  exact Finset.biUnion_insert

private lemma matching_of_bipartite_inj {Rrem : Finset (Finset V)}
    {A₁ A₂ : Finset V} (hdisj : Disjoint A₁ A₂) (hcard : A₁.card = A₂.card)
    {f : V → V} (hinj : Set.InjOn f A₁)
    (hf : ∀ u ∈ A₁, f u ∈ nbrs Rrem u ∩ A₂) :
    ∃ P : Finset (Finset V), P ⊆ Rrem ∧ IsMatching P ∧ vertsOf P = A₁ ∪ A₂ := by
  let P : Finset (Finset V) := A₁.image (fun u => ({u, f u} : Finset V))
  refine ⟨P, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
    have hfu := hf u hu
    simp only [Finset.mem_inter, nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hfu
    exact hfu.1.2
  · intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_image.mp he₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨u₂, hu₂, rfl⟩
    have hu12 : u₁ ≠ u₂ := fun h => hne (by rw [h])
    have hf12 : f u₁ ≠ f u₂ := fun h => hu12 (hinj hu₁ hu₂ h)
    have hfu1 : f u₁ ∈ A₂ := (Finset.mem_inter.mp (hf u₁ hu₁)).2
    have hfu2 : f u₂ ∈ A₂ := (Finset.mem_inter.mp (hf u₂ hu₂)).2
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hu12 h
    · exact Finset.disjoint_left.mp hdisj hu₁ (h ▸ hfu2)
    · exact Finset.disjoint_left.mp hdisj (h ▸ hu₂) hfu1
    · exact hf12 h
  · apply Finset.Subset.antisymm
    · intro x hx
      simp only [vertsOf, Finset.mem_biUnion, id_eq] at hx
      rcases hx with ⟨e, he, hxe⟩
      rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rw [Finset.mem_union]
      rcases hxe with rfl | rfl
      · exact Or.inl hu
      · exact Or.inr (Finset.mem_inter.mp (hf u hu)).2
    · have himg : A₁.image f = A₂ := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
          exact (Finset.mem_inter.mp (hf u hu)).2
        · rw [Finset.card_image_of_injOn hinj, hcard]
      intro x hx
      rw [Finset.mem_union] at hx
      simp only [vertsOf, Finset.mem_biUnion, id_eq]
      rcases hx with hx1 | hx2
      · exact ⟨{x, f x}, Finset.mem_image.mpr ⟨x, hx1, rfl⟩, by simp⟩
      · rw [← himg] at hx2
        rcases Finset.mem_image.mp hx2 with ⟨u, hu, rfl⟩
        exact ⟨{u, f u}, Finset.mem_image.mpr ⟨u, hu, rfl⟩, by simp⟩

end Helpers

section BalancedMaxCutHall

variable {V : Type} [Fintype V] [DecidableEq V]

private def cutCount (Rrem : Finset (Finset V)) (A A₁ : Finset V) : ℕ :=
  ∑ u ∈ A₁, (nbrs Rrem u ∩ (A \ A₁)).card

private lemma sum_nbrs_inter_symm (Rrem : Finset (Finset V)) (X Y : Finset V) :
    ∑ u ∈ X, (nbrs Rrem u ∩ Y).card = ∑ v ∈ Y, (nbrs Rrem v ∩ X).card := by
  have h1 : ∀ u, (nbrs Rrem u ∩ Y).card = ∑ v ∈ Y, if v ∈ nbrs Rrem u then 1 else 0 := by
    intro u
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp [and_comm]
  have h2 : ∀ v, (nbrs Rrem v ∩ X).card = ∑ u ∈ X, if u ∈ nbrs Rrem v then 1 else 0 := by
    intro v
    rw [← Finset.card_filter]
    congr 1
    ext u
    simp [and_comm]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  simp [mem_nbrs_symm]

private lemma sum_nbrs_insert_right (Rrem : Finset (Finset V)) (X Y : Finset V)
    {w : V} (hw : w ∉ Y) :
    ∑ x ∈ X, (nbrs Rrem x ∩ insert w Y).card =
      ∑ x ∈ X, (nbrs Rrem x ∩ Y).card + (nbrs Rrem w ∩ X).card := by
  rw [sum_nbrs_inter_symm Rrem X (insert w Y), Finset.sum_insert hw,
    sum_nbrs_inter_symm Rrem Y X, add_comm]

private lemma swap_ineq_of_max_cut {Rrem : Finset (Finset V)} {A A₁ : Finset V} {m : ℕ}
    (hA₁ : A₁ ∈ A.powersetCard m)
    (hmax : ∀ B ∈ A.powersetCard m, cutCount Rrem A B ≤ cutCount Rrem A A₁)
    {u v : V} (hu : u ∈ A₁) (hv : v ∈ A \ A₁) :
    (nbrs Rrem u ∩ A₁).card + (nbrs Rrem v ∩ (A \ A₁)).card ≤
      (nbrs Rrem v ∩ A₁).card + (nbrs Rrem u ∩ (A \ A₁)).card := by
  have hA₁sub : A₁ ⊆ A := (Finset.mem_powersetCard.mp hA₁).1
  have hA₁card : A₁.card = m := (Finset.mem_powersetCard.mp hA₁).2
  have hvA : v ∈ A := (Finset.mem_sdiff.mp hv).1
  have hv_not_A₁ : v ∉ A₁ := (Finset.mem_sdiff.mp hv).2
  have huv : u ≠ v := fun h => hv_not_A₁ (h ▸ hu)
  let A₁₀ := A₁.erase u
  let A₂ := A \ A₁
  let A₂₀ := A₂.erase v
  let A₁' := insert v A₁₀
  have hu_not_A₁₀ : u ∉ A₁₀ := Finset.not_mem_erase u A₁
  have hv_not_A₁₀ : v ∉ A₁₀ := fun h => hv_not_A₁ (Finset.mem_of_mem_erase h)
  have hv_not_A₂₀ : v ∉ A₂₀ := Finset.not_mem_erase v A₂
  have hu_not_A₂ : u ∉ A₂ := fun h => (Finset.mem_sdiff.mp h).2 hu
  have hu_not_A₂₀ : u ∉ A₂₀ := fun h => hu_not_A₂ (Finset.mem_of_mem_erase h)
  have hA₁_eq : A₁ = insert u A₁₀ := (Finset.insert_erase hu).symm
  have hA₂_eq : A₂ = insert v A₂₀ := (Finset.insert_erase hv).symm
  have hA₂'_eq : A \ A₁' = insert u A₂₀ := by
    ext x
    simp only [A₁', A₁₀, A₂₀, A₂, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hxA, hxnot⟩
      by_cases hxu : x = u
      · exact Or.inl hxu
      · right
        refine ⟨?_, hxA, ?_⟩
        · intro hxv; exact hxnot (Or.inl hxv)
        · intro hxA₁; exact hxnot (Or.inr ⟨hxu, hxA₁⟩)
    · rintro (rfl | ⟨hxv, hxA, hxA₁⟩)
      · exact ⟨hA₁sub hu, by rintro (h | ⟨hne, _⟩); exact huv h; exact hne rfl⟩
      · exact ⟨hxA, by rintro (rfl | ⟨_, hx⟩); exact hxv rfl; exact hxA₁ hx⟩
  have hA₁'_mem : A₁' ∈ A.powersetCard m := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hvA
      · exact hA₁sub (Finset.mem_of_mem_erase hx)
    · rw [Finset.card_insert_of_not_mem hv_not_A₁₀, Finset.card_erase_of_mem hu, hA₁card]
      have hpos : 0 < m := by rw [← hA₁card]; exact Finset.card_pos.mpr ⟨u, hu⟩
      omega
  have hle : cutCount Rrem A A₁' ≤ cutCount Rrem A A₁ := hmax A₁' hA₁'_mem
  have hcut1 : cutCount Rrem A A₁ =
      ∑ x ∈ A₁₀, (nbrs Rrem x ∩ A₂₀).card + (nbrs Rrem v ∩ A₁₀).card +
        (nbrs Rrem u ∩ A₂).card := by
    unfold cutCount
    change ∑ x ∈ A₁, (nbrs Rrem x ∩ A₂).card = _
    conv_lhs => rw [hA₁_eq]
    rw [Finset.sum_insert hu_not_A₁₀]
    conv_lhs => rw [hA₂_eq]
    rw [sum_nbrs_insert_right Rrem A₁₀ A₂₀ hv_not_A₂₀, ← hA₂_eq]
    omega
  have hcut2 : cutCount Rrem A A₁' =
      ∑ x ∈ A₁₀, (nbrs Rrem x ∩ A₂₀).card + (nbrs Rrem u ∩ A₁₀).card +
        (nbrs Rrem v ∩ insert u A₂₀).card := by
    unfold cutCount
    rw [hA₂'_eq]
    change ∑ x ∈ insert v A₁₀, (nbrs Rrem x ∩ insert u A₂₀).card = _
    rw [Finset.sum_insert hv_not_A₁₀, sum_nbrs_insert_right Rrem A₁₀ A₂₀ hu_not_A₂₀]
    omega
  have huA₁ : (nbrs Rrem u ∩ A₁₀).card = (nbrs Rrem u ∩ A₁).card := by
    congr 1; ext x
    simp only [A₁₀, Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨hx, _, hx1⟩ => ⟨hx, hx1⟩,
      fun ⟨hx, hx1⟩ => ⟨hx, fun h => not_mem_nbrs_self (h ▸ hx), hx1⟩⟩
  have hvA₂ : (nbrs Rrem v ∩ A₂₀).card = (nbrs Rrem v ∩ A₂).card := by
    congr 1; ext x
    simp only [A₂₀, Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨hx, _, hx2⟩ => ⟨hx, hx2⟩,
      fun ⟨hx, hx2⟩ => ⟨hx, fun h => not_mem_nbrs_self (h ▸ hx), hx2⟩⟩
  let ind : ℕ := if u ∈ nbrs Rrem v then 1 else 0
  have hvA₁ : (nbrs Rrem v ∩ A₁).card = (nbrs Rrem v ∩ A₁₀).card + ind := by
    rw [hA₁_eq]
    by_cases hmem : u ∈ nbrs Rrem v
    · have h1 : nbrs Rrem v ∩ insert u A₁₀ = insert u (nbrs Rrem v ∩ A₁₀) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
        · rintro ⟨hx, rfl | hx2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hx2⟩
        · rintro (rfl | ⟨hx, hx2⟩)
          · exact ⟨hmem, Or.inl rfl⟩
          · exact ⟨hx, Or.inr hx2⟩
      rw [h1, Finset.card_insert_of_not_mem (fun h => hu_not_A₁₀ (Finset.mem_inter.mp h).2)]
      simp [ind, hmem]
    · have h1 : nbrs Rrem v ∩ insert u A₁₀ = nbrs Rrem v ∩ A₁₀ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
        · rintro ⟨hx, rfl | hx2⟩
          · exact (hmem hx).elim
          · exact ⟨hx, hx2⟩
        · rintro ⟨hx, hx2⟩; exact ⟨hx, Or.inr hx2⟩
      rw [h1]; simp [ind, hmem]
  have hvA₂' : (nbrs Rrem v ∩ insert u A₂₀).card = (nbrs Rrem v ∩ A₂).card + ind := by
    rw [← hvA₂]
    by_cases hmem : u ∈ nbrs Rrem v
    · have h1 : nbrs Rrem v ∩ insert u A₂₀ = insert u (nbrs Rrem v ∩ A₂₀) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
        · rintro ⟨hx, rfl | hx2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hx2⟩
        · rintro (rfl | ⟨hx, hx2⟩)
          · exact ⟨hmem, Or.inl rfl⟩
          · exact ⟨hx, Or.inr hx2⟩
      rw [h1, Finset.card_insert_of_not_mem (fun h => hu_not_A₂₀ (Finset.mem_inter.mp h).2)]
      simp [ind, hmem]
    · have h1 : nbrs Rrem v ∩ insert u A₂₀ = nbrs Rrem v ∩ A₂₀ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
        · rintro ⟨hx, rfl | hx2⟩
          · exact (hmem hx).elim
          · exact ⟨hx, hx2⟩
        · rintro ⟨hx, hx2⟩; exact ⟨hx, Or.inr hx2⟩
      rw [h1]; simp [ind, hmem]
  change (nbrs Rrem u ∩ A₁).card + (nbrs Rrem v ∩ A₂).card ≤
    (nbrs Rrem v ∩ A₁).card + (nbrs Rrem u ∩ A₂).card
  omega

/-- Core deterministic Lemma (Proposition 7.9 / 7.10 style):
An upper-regular graph on an even-sized vertex set `A` (`|A| = 2m ≥ 2`) with minimum degree
at least `1.92 * ρ * m` has a perfect matching, proved by taking a balanced max-cut and
verifying Hall's marriage condition. -/
private lemma exists_perfect_matching_on_even
    {G' R Rrem : Finset (Finset V)} {A : Finset V} {m : ℕ} {ρ ξ : ℝ}
    (hG'2 : ∀ e ∈ G', e.card = 2)
    (hRG' : R ⊆ G') (hRrem : Rrem ⊆ R)
    (hureg : IsUpperRegularIn ρ ξ G' R)
    (hρ : 0 < ρ) (_hξ : 0 < ξ) (hξρ : ξ ≤ (1 : ℝ) / 100 * ρ)
    (hm : 1 ≤ m) (hAcard : A.card = 2 * m)
    (hξm : ξ * (Fintype.card V : ℝ) ≤ (91 : ℝ) / 100 * ρ * (m : ℝ))
    (hdeg : ∀ u ∈ A, (192 : ℝ) / 100 * ρ * (m : ℝ) ≤ ((nbrs Rrem u ∩ A).card : ℝ)) :
    ∃ P : Finset (Finset V), P ⊆ Rrem ∧ IsMatching P ∧ vertsOf P = A := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow_ne : (A.powersetCard m).Nonempty := by
    rw [Finset.powersetCard_nonempty]
    omega
  obtain ⟨A₁, hA₁mem, hmax⟩ := Finset.exists_max_image (A.powersetCard m) (cutCount Rrem A) hpow_ne
  have hA₁sub : A₁ ⊆ A := (Finset.mem_powersetCard.mp hA₁mem).1
  have hA₁card : A₁.card = m := (Finset.mem_powersetCard.mp hA₁mem).2
  let A₂ : Finset V := A \ A₁
  have hA₂sub : A₂ ⊆ A := Finset.sdiff_subset
  have hdisj : Disjoint A₁ A₂ := Finset.disjoint_sdiff
  have hunion : A₁ ∪ A₂ = A := Finset.union_sdiff_of_subset hA₁sub
  have hA₂card : A₂.card = m := by
    rw [Finset.card_sdiff hA₁sub, hAcard, hA₁card]; omega
  have hdeg_split : ∀ w ∈ A, (nbrs Rrem w ∩ A₁).card + (nbrs Rrem w ∩ A₂).card =
      (nbrs Rrem w ∩ A).card := by
    intro w _
    rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
      Finset.inter_subset_right hdisj), ← Finset.inter_union_distrib_left, hunion]
  -- Upper bound on cross-edges between any two large disjoint subsets
  have hcross_ub : ∀ X Y : Finset V, Disjoint X Y →
      ξ * (Fintype.card V : ℝ) ≤ (X.card : ℝ) →
      ξ * (Fintype.card V : ℝ) ≤ (Y.card : ℝ) →
      ((∑ u ∈ X, (nbrs Rrem u ∩ Y).card : ℕ) : ℝ) ≤
        (101 : ℝ) / 100 * ρ * (X.card : ℝ) * (Y.card : ℝ) := by
    intro X Y hXY hX hY
    have h1 : ((∑ u ∈ X, (nbrs Rrem u ∩ Y).card : ℕ) : ℝ) ≤
        ((crossEdges G' X Y ∩ R).card : ℝ) := by
      exact_mod_cast sum_remNbrs_le_crossEdges hRG' hRrem hXY
    have h2 := hureg X Y hXY hX hY
    have h3 : ((crossEdges G' X Y).card : ℝ) ≤ (X.card : ℝ) * (Y.card : ℝ) := by
      exact_mod_cast crossEdges_card_le hG'2 hXY
    have hXY_nn : 0 ≤ (X.card : ℝ) * (Y.card : ℝ) := by positivity
    nlinarith only [h1, h2, h3, hρ, hξρ, hXY_nn]
  -- Cut upper bound on (A₁, A₂)
  have hm_ge_ξ : ξ * (Fintype.card V : ℝ) ≤ (m : ℝ) := by
    obtain ⟨u0, hu0⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    have hleA : ((nbrs Rrem u0 ∩ A).card : ℝ) ≤ (2 * m : ℝ) := by
      have : (nbrs Rrem u0 ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
      rw [hAcard] at this
      exact_mod_cast this
    have hd0 := hdeg u0 hu0
    nlinarith only [hξm, hd0, hleA, hmR, hρ]
  have hcut_ub : ((cutCount Rrem A A₁ : ℕ) : ℝ) ≤ (101 : ℝ) / 100 * ρ * (m : ℝ) * (m : ℝ) := by
    have h := hcross_ub A₁ A₂ hdisj (by rw [hA₁card]; exact hm_ge_ξ)
      (by rw [hA₂card]; exact hm_ge_ξ)
    rw [hA₁card, hA₂card] at h
    exact h
  -- Existence of low-cross-degree witnesses in A₂ and A₁
  have hv0_ex : ∃ v0 ∈ A₂, ((nbrs Rrem v0 ∩ A₁).card : ℝ) ≤ (101 : ℝ) / 100 * ρ * (m : ℝ) := by
    by_contra h
    push_neg at h
    have hsum : ∑ v ∈ A₂, ((101 : ℝ) / 100 * ρ * (m : ℝ)) <
        ∑ v ∈ A₂, ((nbrs Rrem v ∩ A₁).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) h
    rw [Finset.sum_const, nsmul_eq_mul, hA₂card] at hsum
    have hsym : (∑ v ∈ A₂, ((nbrs Rrem v ∩ A₁).card : ℝ)) = ((cutCount Rrem A A₁ : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (sum_nbrs_inter_symm Rrem A₁ A₂).symm
    rw [hsym] at hsum
    nlinarith only [hsum, hcut_ub]
  have hu0_ex : ∃ u0 ∈ A₁, ((nbrs Rrem u0 ∩ A₂).card : ℝ) ≤ (101 : ℝ) / 100 * ρ * (m : ℝ) := by
    by_contra h
    push_neg at h
    have hsum : ∑ u ∈ A₁, ((101 : ℝ) / 100 * ρ * (m : ℝ)) <
        ∑ u ∈ A₁, ((nbrs Rrem u ∩ A₂).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) h
    rw [Finset.sum_const, nsmul_eq_mul, hA₁card] at hsum
    have hcast : (∑ u ∈ A₁, ((nbrs Rrem u ∩ A₂).card : ℝ)) = ((cutCount Rrem A A₁ : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]; rfl
    rw [hcast] at hsum
    nlinarith only [hsum, hcut_ub]
  -- Deduce minimum bipartite degrees ≥ 0.91 * ρ * m on BOTH sides!
  have hdeg_A₁ : ∀ u ∈ A₁, (91 : ℝ) / 100 * ρ * (m : ℝ) ≤ ((nbrs Rrem u ∩ A₂).card : ℝ) := by
    obtain ⟨v0, hv0, hv0le⟩ := hv0_ex
    intro u hu
    have hsw : ((nbrs Rrem u ∩ A₁).card : ℝ) + ((nbrs Rrem v0 ∩ A₂).card : ℝ) ≤
        ((nbrs Rrem v0 ∩ A₁).card : ℝ) + ((nbrs Rrem u ∩ A₂).card : ℝ) := by
      exact_mod_cast swap_ineq_of_max_cut hA₁mem hmax hu hv0
    have hdu : ((nbrs Rrem u ∩ A₁).card : ℝ) + ((nbrs Rrem u ∩ A₂).card : ℝ) =
        ((nbrs Rrem u ∩ A).card : ℝ) := by exact_mod_cast hdeg_split u (hA₁sub hu)
    have hdv0 : ((nbrs Rrem v0 ∩ A₁).card : ℝ) + ((nbrs Rrem v0 ∩ A₂).card : ℝ) =
        ((nbrs Rrem v0 ∩ A).card : ℝ) := by exact_mod_cast hdeg_split v0 (hA₂sub hv0)
    have hdu_ge := hdeg u (hA₁sub hu)
    have hdv0_ge := hdeg v0 (hA₂sub hv0)
    nlinarith only [hsw, hdu, hdv0, hdu_ge, hdv0_ge, hv0le]
  have hdeg_A₂ : ∀ v ∈ A₂, (91 : ℝ) / 100 * ρ * (m : ℝ) ≤ ((nbrs Rrem v ∩ A₁).card : ℝ) := by
    obtain ⟨u0, hu0, hu0le⟩ := hu0_ex
    intro v hv
    have hsw : ((nbrs Rrem u0 ∩ A₁).card : ℝ) + ((nbrs Rrem v ∩ A₂).card : ℝ) ≤
        ((nbrs Rrem v ∩ A₁).card : ℝ) + ((nbrs Rrem u0 ∩ A₂).card : ℝ) := by
      exact_mod_cast swap_ineq_of_max_cut hA₁mem hmax hu0 hv
    have hdu0 : ((nbrs Rrem u0 ∩ A₁).card : ℝ) + ((nbrs Rrem u0 ∩ A₂).card : ℝ) =
        ((nbrs Rrem u0 ∩ A).card : ℝ) := by exact_mod_cast hdeg_split u0 (hA₁sub hu0)
    have hdv : ((nbrs Rrem v ∩ A₁).card : ℝ) + ((nbrs Rrem v ∩ A₂).card : ℝ) =
        ((nbrs Rrem v ∩ A).card : ℝ) := by exact_mod_cast hdeg_split v (hA₂sub hv)
    have hdu0_ge := hdeg u0 (hA₁sub hu0)
    have hdv_ge := hdeg v (hA₂sub hv)
    nlinarith only [hsw, hdu0, hdv, hdu0_ge, hdv_ge, hu0le]
  -- Verify Hall's marriage condition on (A₁, A₂)
  have hhall : ∀ X ⊆ A₁, X.card ≤ (X.biUnion (fun u => nbrs Rrem u ∩ A₂)).card := by
    intro X hXA₁
    set Y := X.biUnion (fun u => nbrs Rrem u ∩ A₂) with hYdef
    have hYA₂ : Y ⊆ A₂ := by
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨u, _, hyu⟩
      exact (Finset.mem_inter.mp hyu).2
    by_cases hXempty : X = ∅
    · subst hXempty; simp
    have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXempty
    have hY_ge_min : (91 : ℝ) / 100 * ρ * (m : ℝ) ≤ (Y.card : ℝ) := by
      obtain ⟨u, hu⟩ := hXne
      have hsub : nbrs Rrem u ∩ A₂ ⊆ Y :=
        Finset.subset_biUnion_of_mem (fun x => nbrs Rrem x ∩ A₂) hu
      have hle : ((nbrs Rrem u ∩ A₂).card : ℝ) ≤ (Y.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact le_trans (hdeg_A₁ u (hXA₁ hu)) hle
    by_cases hsmall : (X.card : ℝ) ≤ (91 : ℝ) / 100 * ρ * (m : ℝ)
    · exact_mod_cast le_trans hsmall hY_ge_min
    push_neg at hsmall
    by_cases hlarge : (m : ℝ) - (91 : ℝ) / 100 * ρ * (m : ℝ) < (X.card : ℝ)
    · -- Every v ∈ A₂ must have a neighbor in X, so Y = A₂
      have hA₂Y : A₂ ⊆ Y := by
        intro v hv
        have hcomp : ((A₁ \ X).card : ℝ) < ((nbrs Rrem v ∩ A₁).card : ℝ) := by
          have hc : (A₁ \ X).card = m - X.card := by rw [Finset.card_sdiff hXA₁, hA₁card]
          have hXle : X.card ≤ m := by rw [← hA₁card]; exact Finset.card_le_card hXA₁
          have hcR : ((A₁ \ X).card : ℝ) = (m : ℝ) - (X.card : ℝ) := by
            rw [hc, Nat.cast_sub hXle]
          linarith [hdeg_A₂ v hv]
        have hne : ((nbrs Rrem v ∩ A₁) \ (A₁ \ X)).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          have : ((nbrs Rrem v ∩ A₁).card : ℝ) ≤ ((A₁ \ X).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hempty
          linarith
        obtain ⟨u, hu⟩ := hne
        simp only [Finset.mem_sdiff, Finset.mem_inter] at hu
        have huX : u ∈ X := by
          by_contra hnotX
          exact hu.2 ⟨hu.1.2, hnotX⟩
        exact Finset.mem_biUnion.mpr ⟨u, huX, Finset.mem_inter.mpr
          ⟨mem_nbrs_symm.mp hu.1.1, hv⟩⟩
      have h1 : X.card ≤ A₁.card := Finset.card_le_card hXA₁
      have h2 : A₂.card ≤ Y.card := Finset.card_le_card hA₂Y
      omega
    push_neg at hlarge
    -- Middle regime: 0.91 ρ m < |X| ≤ m - 0.91 ρ m
    by_contra hlt
    push_neg at hlt
    have hltR : (Y.card : ℝ) < (X.card : ℝ) := by exact_mod_cast hlt
    have hXle : X.card ≤ m := by rw [← hA₁card]; exact Finset.card_le_card hXA₁
    have hYle : Y.card ≤ m := by rw [← hA₂card]; exact Finset.card_le_card hYA₂
    have hX'card : ((A₁ \ X).card : ℝ) = (m : ℝ) - (X.card : ℝ) := by
      rw [Finset.card_sdiff hXA₁, hA₁card, Nat.cast_sub hXle]
    have hY'card : ((A₂ \ Y).card : ℝ) = (m : ℝ) - (Y.card : ℝ) := by
      rw [Finset.card_sdiff hYA₂, hA₂card, Nat.cast_sub hYle]
    -- 1. Bound |Y| ≥ 0.90 m via upper regularity on (X, Y)
    have hXY_lb : (91 : ℝ) / 100 * ρ * (m : ℝ) * (X.card : ℝ) ≤
        ((∑ u ∈ X, (nbrs Rrem u ∩ Y).card : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      calc
        (91 : ℝ) / 100 * ρ * (m : ℝ) * (X.card : ℝ)
            = ∑ _u ∈ X, ((91 : ℝ) / 100 * ρ * (m : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ X, ((nbrs Rrem u ∩ Y).card : ℝ) := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hsub : nbrs Rrem u ∩ A₂ ⊆ nbrs Rrem u ∩ Y := by
                intro w hw
                exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
                  Finset.mem_biUnion.mpr ⟨u, hu, hw⟩⟩
              exact le_trans (hdeg_A₁ u (hXA₁ hu)) (by exact_mod_cast Finset.card_le_card hsub)
    have hXY_ub : ((∑ u ∈ X, (nbrs Rrem u ∩ Y).card : ℕ) : ℝ) ≤
        (101 : ℝ) / 100 * ρ * (X.card : ℝ) * (Y.card : ℝ) :=
      hcross_ub X Y (Disjoint.mono hXA₁ hYA₂ hdisj)
        (le_trans hξm (le_of_lt hsmall)) (le_trans hξm hY_ge_min)
    have hXpos : 0 < (X.card : ℝ) := by positivity
    have hY_big : (91 : ℝ) / 100 * (m : ℝ) ≤ (101 : ℝ) / 100 * (Y.card : ℝ) := by
      have hprod : (91 : ℝ) / 100 * ρ * (m : ℝ) * (X.card : ℝ) ≤
          (101 : ℝ) / 100 * ρ * (X.card : ℝ) * (Y.card : ℝ) := le_trans hXY_lb hXY_ub
      have hρX : 0 < ρ * (X.card : ℝ) := mul_pos hρ hXpos
      nlinarith only [hprod, hρX]
    -- 2. Bound |A₁ \ X| ≥ 0.90 m via upper regularity on (A₂ \ Y, A₁ \ X)
    have hX'Y'_lb : (91 : ℝ) / 100 * ρ * (m : ℝ) * ((A₂ \ Y).card : ℝ) ≤
        ((∑ v ∈ A₂ \ Y, (nbrs Rrem v ∩ (A₁ \ X)).card : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      calc
        (91 : ℝ) / 100 * ρ * (m : ℝ) * ((A₂ \ Y).card : ℝ)
            = ∑ _v ∈ A₂ \ Y, ((91 : ℝ) / 100 * ρ * (m : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ A₂ \ Y, ((nbrs Rrem v ∩ (A₁ \ X)).card : ℝ) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hvA₂ : v ∈ A₂ := (Finset.mem_sdiff.mp hv).1
              have hv_not_Y : v ∉ Y := (Finset.mem_sdiff.mp hv).2
              have hsub : nbrs Rrem v ∩ A₁ ⊆ nbrs Rrem v ∩ (A₁ \ X) := by
                intro u hu
                rw [Finset.mem_inter] at hu ⊢
                refine ⟨hu.1, Finset.mem_sdiff.mpr ⟨hu.2, fun huX => hv_not_Y ?_⟩⟩
                exact Finset.mem_biUnion.mpr ⟨u, huX,
                  Finset.mem_inter.mpr ⟨mem_nbrs_symm.mp hu.1, hvA₂⟩⟩
              exact le_trans (hdeg_A₂ v hvA₂) (by exact_mod_cast Finset.card_le_card hsub)
    have hX'_ge : (91 : ℝ) / 100 * ρ * (m : ℝ) ≤ ((A₁ \ X).card : ℝ) := by linarith
    have hY'_ge : (91 : ℝ) / 100 * ρ * (m : ℝ) ≤ ((A₂ \ Y).card : ℝ) := by linarith
    have hX'Y'_ub : ((∑ v ∈ A₂ \ Y, (nbrs Rrem v ∩ (A₁ \ X)).card : ℕ) : ℝ) ≤
        (101 : ℝ) / 100 * ρ * ((A₂ \ Y).card : ℝ) * ((A₁ \ X).card : ℝ) :=
      hcross_ub (A₂ \ Y) (A₁ \ X)
        (Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj.symm)
        (le_trans hξm hY'_ge) (le_trans hξm hX'_ge)
    have hY'pos : 0 < ((A₂ \ Y).card : ℝ) := by
      have : 0 < (91 : ℝ) / 100 * ρ * (m : ℝ) := by positivity
      linarith
    have hX'_big : (91 : ℝ) / 100 * (m : ℝ) ≤ (101 : ℝ) / 100 * ((A₁ \ X).card : ℝ) := by
      have hprod : (91 : ℝ) / 100 * ρ * (m : ℝ) * ((A₂ \ Y).card : ℝ) ≤
          (101 : ℝ) / 100 * ρ * ((A₂ \ Y).card : ℝ) * ((A₁ \ X).card : ℝ) :=
        le_trans hX'Y'_lb hX'Y'_ub
      have hρY' : 0 < ρ * ((A₂ \ Y).card : ℝ) := mul_pos hρ hY'pos
      nlinarith only [hprod, hρY']
    -- Contradiction: |Y| + |A₁ \ X| < |X| + |A₁ \ X| = m, yet ≥ 1.80 m
    nlinarith only [hY_big, hX'_big, hX'card, hltR, hmR]
  -- Apply Hall's marriage theorem
  have hhall_sub : ∀ s : Finset {x // x ∈ A₁},
      s.card ≤ (s.biUnion (fun u => nbrs Rrem u.1 ∩ A₂)).card := by
    intro s
    let X : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hXA₁ : X ⊆ A₁ := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
      exact u.2
    have hcardX : X.card = s.card := Finset.card_map _
    have hbiU : X.biUnion (fun u => nbrs Rrem u ∩ A₂) =
        s.biUnion (fun u => nbrs Rrem u.1 ∩ A₂) := by
      ext y
      simp only [X, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨x, ⟨u, hus, rfl⟩, hy⟩; exact ⟨u, hus, hy⟩
      · rintro ⟨u, hus, hy⟩; exact ⟨u.1, ⟨u, hus, rfl⟩, hy⟩
    rw [← hcardX, ← hbiU]
    exact hhall X hXA₁
  obtain ⟨f, hinj, hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun u : {x // x ∈ A₁} => nbrs Rrem u.1 ∩ A₂)).mp hhall_sub
  let g : V → V := fun x => if h : x ∈ A₁ then f ⟨x, h⟩ else x
  have hginj : Set.InjOn g A₁ := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    simp only [g, hx, hy, ↓reduceDIte] at hxy
    have hsub := hinj hxy
    exact congrArg Subtype.val hsub
  have hgf : ∀ u ∈ A₁, g u ∈ nbrs Rrem u ∩ A₂ := by
    intro u hu
    simp only [g, hu, ↓reduceDIte]
    exact hf ⟨u, hu⟩
  obtain ⟨P, hPR, hPM, hPverts⟩ :=
    matching_of_bipartite_inj hdisj (by rw [hA₁card, hA₂card]) hginj hgf
  exact ⟨P, hPR, hPM, by rw [hPverts, hunion]⟩

end BalancedMaxCutHall

section MainTheorem

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Common degree lower bound inside `A ⊆ U \ V(M)` for an absorbable pseudorandom matching `M`. -/
private lemma deg_in_A_ge
    {H : Multiset (Finset V)} {R Used M : Finset (Finset V)} {S A : Finset V}
    {ε ρ γ κ ξ : ℝ} {t : ℕ}
    (hε : 0 < ε) (hε_le : ε ≤ (1 : ℝ) / 10000)
    (hρ : 0 < ρ) (hρ_le : ρ ≤ (1 : ℝ) / 10000)
    (hγ : 0 < γ) (hγ_le : γ ≤ ρ * ε / 10000)
    (_hκ : 0 < κ) (hκ_le : κ ≤ ρ * ε * γ * γ / 100000)
    (hn_lb : (1000000 : ℝ) / (ρ * ε * γ * γ) ≤ (Fintype.card V : ℝ))
    (hU_lb : (Fintype.card V : ℝ) / 100 ≤
      ((highDegVerts (multiGraphPart H) ε (Fintype.card V)).card : ℝ))
    (habs : IsAbsorbableByPseudo ρ ε γ κ ξ H M R S)
    (ht_le : (t : ℝ) ≤ κ * (Fintype.card V : ℝ))
    (hUsed_deg : ∀ v : V, finsetDeg Used v ≤ t)
    (hA_sub : A ⊆ highDegVerts (multiGraphPart H) ε (Fintype.card V) \ vertsOf M)
    (hA_diff : ((highDegVerts (multiGraphPart H) ε (Fintype.card V) \ vertsOf M).card : ℝ) - 1 ≤
      (A.card : ℝ)) :
    (∀ u ∈ A, (96 : ℝ) / 100 * ρ * (A.card : ℝ) ≤ ((nbrs (R \ Used) u ∩ A).card : ℝ)) ∧
    (998 : ℝ) / 1000 * γ * ((highDegVerts (multiGraphPart H) ε (Fintype.card V)).card : ℝ) ≤
      (A.card : ℝ) ∧
    (A.card : ℝ) ≤
      (1001 : ℝ) / 1000 * γ * ((highDegVerts (multiGraphPart H) ε (Fintype.card V)).card : ℝ) := by
  set n := Fintype.card V
  set G := multiGraphPart H
  set U := highDegVerts G ε n
  set G' := incidentSubgraph G U
  rcases habs with ⟨⟨Fam, hUFam, _, hRG', htyp, _⟩, _, hpseudo⟩
  have hG2 : ∀ e ∈ G, e.card = 2 := fun _ he => card_two_of_mem_multiGraphPart he
  have hden_pos : 0 < ρ * ε * γ * γ := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) < 1000000 / (ρ * ε * γ * γ) := by positivity
    linarith
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by linarith
  have hn_big : (1000000 : ℝ) ≤ ρ * ε * γ * γ * (n : ℝ) := by
    have h1 := (div_le_iff₀ hden_pos).mp hn_lb
    linarith
  -- Useful tiny-term bounds
  have hγ_le_ρ : γ ≤ ρ / 100000000 := by
    have h1 : ρ * ε ≤ ρ * ((1 : ℝ) / 10000) := mul_le_mul_of_nonneg_left hε_le (le_of_lt hρ)
    linarith
  have hγ_le_1 : γ ≤ 1 := by linarith
  have hκ_le_ργ : κ ≤ ρ * γ / 1000000000 := by
    have h1 : ε * γ ≤ (1 : ℝ) / 10000 := by
      have := mul_le_mul hε_le hγ_le_1 (le_of_lt hγ) (by norm_num)
      linarith
    have h2 : ρ * γ * (ε * γ) ≤ ρ * γ * ((1 : ℝ) / 10000) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : ρ * ε * γ * γ = ρ * γ * (ε * γ) := by ring
    linarith
  have h1_le_ργU : (1 : ℝ) ≤ (1 : ℝ) / 1000 * ρ * γ * (U.card : ℝ) := by
    have h2 : ε * γ ≤ 1 := by
      have := mul_le_mul hε_le hγ_le_1 (le_of_lt hγ) (by norm_num)
      linarith
    have h1 : ρ * γ * (n : ℝ) * (ε * γ) ≤ ρ * γ * (n : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h3 : ρ * ε * γ * γ * (n : ℝ) = ρ * γ * (n : ℝ) * (ε * γ) := by ring
    have h4 : (1000000 : ℝ) ≤ ρ * γ * (n : ℝ) := by linarith
    have h5 : ρ * γ * ((n : ℝ) / 100) ≤ ρ * γ * (U.card : ℝ) :=
      mul_le_mul_of_nonneg_left hU_lb (by positivity)
    linarith
  have h1_le_γU : (1 : ℝ) ≤ (1 : ℝ) / 1000 * γ * (U.card : ℝ) := by
    have h1 : ρ * (γ * (U.card : ℝ)) ≤ ((1 : ℝ) / 10000) * (γ * (U.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hρ_le (by positivity)
    linarith
  -- Bounds on |U \ V(M)| from pseudorandomness on U
  have hU_mem : U ∈ absorberFam R U ∪ {U, S} := by simp
  have hU_pseudo := hpseudo U hU_mem
  rw [abs_le] at hU_pseudo
  have hκn_le_ργU : κ * (n : ℝ) ≤ (1 : ℝ) / 1000 * ρ * γ * (U.card : ℝ) := by
    have h1 : κ * (n : ℝ) ≤ (ρ * γ / 1000000000) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hκ_le_ργ (le_of_lt hn_pos)
    have h2 : (ρ * γ / 1000000000) * (n : ℝ) ≤ (ρ * γ / 1000000000) * (100 * (U.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : (ρ * γ / 1000000000) * (100 * (U.card : ℝ)) =
        (1 : ℝ) / 10000000 * (ρ * γ * (U.card : ℝ)) := by ring
    have h4 : 0 ≤ ρ * γ * (U.card : ℝ) := by positivity
    linarith
  have hκn_le_γU : κ * (n : ℝ) ≤ (1 : ℝ) / 1000 * γ * (U.card : ℝ) := by
    have h1 : ρ * (γ * (U.card : ℝ)) ≤ ((1 : ℝ) / 10000) * (γ * (U.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hρ_le (by positivity)
    linarith
  have hA_ub : (A.card : ℝ) ≤ (1001 : ℝ) / 1000 * γ * (U.card : ℝ) := by
    have hle : (A.card : ℝ) ≤ ((U \ vertsOf M).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hA_sub
    linarith [hU_pseudo.2, hκn_le_γU]
  have hA_lb : (998 : ℝ) / 1000 * γ * (U.card : ℝ) ≤ (A.card : ℝ) := by
    linarith [hU_pseudo.1, hκn_le_γU, h1_le_γU, hA_diff]
  refine ⟨?_, hA_lb, hA_ub⟩
  intro u huA
  have huU : u ∈ U := (Finset.mem_sdiff.mp (hA_sub huA)).1
  -- 1. |nbrs G' u ∩ U| ≥ 0.99 |U|
  have hdegG : (1 - ε) * (n : ℝ) ≤ (finsetDeg G u : ℝ) := by
    simp only [U, highDegVerts, Finset.mem_filter, Finset.mem_univ, true_and] at huU
    exact huU
  have hnbrG' : ((nbrs G' u).card : ℝ) = (finsetDeg G u : ℝ) := by
    exact_mod_cast nbrs_incident_card_eq_finsetDeg hG2 huU
  have hnbrG'_split : (nbrs G' u ∩ U).card + (nbrs G' u \ U).card = (nbrs G' u).card :=
    Finset.card_inter_add_card_sdiff (nbrs G' u) U
  have hsdiff_le : (nbrs G' u \ U).card ≤ n - U.card := by
    have hsub : nbrs G' u \ U ⊆ Finset.univ \ U :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl U)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_sdiff (Finset.subset_univ U), Finset.card_univ] at h1
    exact h1
  have hUle_n : U.card ≤ n := Finset.card_le_univ U
  have hnbrG'_U : (99 : ℝ) / 100 * (U.card : ℝ) ≤ ((nbrs G' u ∩ U).card : ℝ) := by
    have h1 : ((nbrs G' u ∩ U).card : ℝ) + ((nbrs G' u \ U).card : ℝ) =
        ((nbrs G' u).card : ℝ) := by exact_mod_cast hnbrG'_split
    have h2 : ((nbrs G' u \ U).card : ℝ) ≤ (n : ℝ) - (U.card : ℝ) := by
      have : ((nbrs G' u \ U).card : ℝ) ≤ ((n - U.card : ℕ) : ℝ) := by exact_mod_cast hsdiff_le
      rwa [Nat.cast_sub hUle_n] at this
    have hεn : ε * (n : ℝ) ≤ (1 : ℝ) / 100 * (U.card : ℝ) := by
      nlinarith only [hε_le, hU_lb, hn_pos, hε]
    linarith
  -- 2. Typicality of R on U: |nbrs R u ∩ U| ≥ 0.98 * ρ * |U|
  have htyp_u := (htyp U hUFam u).1
  rw [abs_le] at htyp_u
  have hnbrR_U : (98 : ℝ) / 100 * ρ * (U.card : ℝ) ≤ ((nbrs R u ∩ U).card : ℝ) := by
    have h1 : 10 * γ * (n : ℝ) ≤ (1 : ℝ) / 100 * ρ * (U.card : ℝ) := by
      have h2 : 10 * γ * (n : ℝ) ≤ 10 * (ρ / 100000000) * (100 * (U.card : ℝ)) := by
        nlinarith only [hγ_le_ρ, hU_lb, hn_pos, hγ, hρ]
      nlinarith only [h2, hρ, hU_pos]
    nlinarith only [htyp_u.1, hnbrG'_U, h1, hρ]
  -- 3. Pseudorandomness of M on (nbrs R u ∩ U)
  have hfam_mem : nbrs R u ∩ U ∈ absorberFam R U ∪ {U, S} := by
    rw [Finset.mem_union]
    left
    unfold absorberFam
    rw [Finset.mem_union]
    left
    exact Finset.mem_image.mpr ⟨u, huU, rfl⟩
  have hps_u := hpseudo (nbrs R u ∩ U) hfam_mem
  rw [abs_le] at hps_u
  have hset_eq : (nbrs R u ∩ U) \ vertsOf M = nbrs R u ∩ (U \ vertsOf M) := by
    ext w; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  -- 4. Removing Used (≤ t edges at u) and at most 1 vertex from U \ V(M) to get A
  have hrem1 : ((nbrs R u ∩ (U \ vertsOf M)).card : ℝ) ≤
      ((nbrs (R \ Used) u ∩ (U \ vertsOf M)).card : ℝ) + (t : ℝ) := by
    have h1 : (nbrs R u ∩ (U \ vertsOf M)).card ≤
        (nbrs (R \ Used) u ∩ (U \ vertsOf M)).card + finsetDeg Used u :=
      nbrs_sdiff_card_ge
    have h2 : finsetDeg Used u ≤ t := hUsed_deg u
    have h3 : (nbrs R u ∩ (U \ vertsOf M)).card ≤
        (nbrs (R \ Used) u ∩ (U \ vertsOf M)).card + t := le_trans h1 (Nat.add_le_add_left h2 _)
    exact_mod_cast h3
  have hrem2 : ((nbrs (R \ Used) u ∩ (U \ vertsOf M)).card : ℝ) ≤
      ((nbrs (R \ Used) u ∩ A).card : ℝ) + 1 := by
    have hsub : nbrs (R \ Used) u ∩ (U \ vertsOf M) ⊆
        (nbrs (R \ Used) u ∩ A) ∪ ((U \ vertsOf M) \ A) := by
      intro w hw
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hw ⊢
      by_cases hwA : w ∈ A
      · exact Or.inl ⟨hw.1, hwA⟩
      · exact Or.inr ⟨hw.2, hwA⟩
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (nbrs (R \ Used) u ∩ A) ((U \ vertsOf M) \ A)
    have hdiff_le : ((U \ vertsOf M) \ A).card ≤ 1 := by
      have hcard_sdiff : ((U \ vertsOf M) \ A).card = (U \ vertsOf M).card - A.card :=
        Finset.card_sdiff hA_sub
      have hAle : A.card ≤ (U \ vertsOf M).card := Finset.card_le_card hA_sub
      have hdiffR : (((U \ vertsOf M) \ A).card : ℝ) ≤ 1 := by
        rw [hcard_sdiff, Nat.cast_sub hAle]
        linarith
      exact_mod_cast hdiffR
    have hc3 : (nbrs (R \ Used) u ∩ (U \ vertsOf M)).card ≤
        (nbrs (R \ Used) u ∩ A).card + 1 :=
      le_trans hc1 (le_trans hc2 (Nat.add_le_add_left hdiff_le _))
    exact_mod_cast hc3
  have hdeg_γU : (97 : ℝ) / 100 * ρ * γ * (U.card : ℝ) ≤ ((nbrs (R \ Used) u ∩ A).card : ℝ) := by
    rw [hset_eq] at hps_u
    nlinarith only [hps_u.1, hnbrR_U, hrem1, hrem2, ht_le, hκn_le_ργU, h1_le_ργU, hγ]
  nlinarith only [hdeg_γU, hA_ub, hρ]

/-- Single-step absorption in Case A (`|U| ≤ (1 - 2 ε) n`): covers all of `U \ V(M)`. -/
private lemma absorb_step_caseA
    {H : Multiset (Finset V)} {R Used M : Finset (Finset V)} {S : Finset V}
    {ε ρ γ κ ξ : ℝ} {t : ℕ}
    (hε : 0 < ε) (hε_le : ε ≤ (1 : ℝ) / 10000)
    (hρ : 0 < ρ) (hρ_le : ρ ≤ (1 : ℝ) / 10000)
    (hγ : 0 < γ) (hγ_le : γ ≤ ρ * ε / 10000)
    (hκ : 0 < κ) (hκ_le : κ ≤ ρ * ε * γ * γ / 100000)
    (hξ : 0 < ξ) (hξ_le : ξ ≤ ρ * γ / 100000)
    (hn_lb : (1000000 : ℝ) / (ρ * ε * γ * γ) ≤ (Fintype.card V : ℝ))
    (hU_lb : (Fintype.card V : ℝ) / 100 ≤
      ((highDegVerts (multiGraphPart H) ε (Fintype.card V)).card : ℝ))
    (hU_ub : ((highDegVerts (multiGraphPart H) ε (Fintype.card V)).card : ℝ) ≤
      (1 - 2 * ε) * (Fintype.card V : ℝ))
    (habs : IsAbsorbableByPseudo ρ ε γ κ ξ H M R S)
    (ht_le : (t : ℝ) ≤ κ * (Fintype.card V : ℝ))
    (hUsed_deg : ∀ v : V, finsetDeg Used v ≤ t) :
    ∃ P : Finset (Finset V),
      P ⊆ R \ Used ∧ IsMatching P ∧ Disjoint (vertsOf M) (vertsOf P) ∧
      highDegVerts (multiGraphPart H) ε (Fintype.card V) ⊆ vertsOf (M ∪ P) := by
  set n := Fintype.card V
  set G := multiGraphPart H
  set U := highDegVerts G ε n
  set G' := incidentSubgraph G U
  set A₀ := U \ vertsOf M
  rcases habs with ⟨⟨Fam, hUFam, _, hRG', htyp, hureg⟩, hMR, hpseudo⟩
  have habs' : IsAbsorbableByPseudo ρ ε γ κ ξ H M R S :=
    ⟨⟨Fam, hUFam, by assumption, hRG', htyp, hureg⟩, hMR, hpseudo⟩
  have hG2 : ∀ e ∈ G, e.card = 2 := fun _ he => card_two_of_mem_multiGraphPart he
  have hG'2 : ∀ e ∈ G', e.card = 2 := fun e he => hG2 e (Finset.mem_filter.mp he).1
  have hden_pos : 0 < ρ * ε * γ * γ := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) < 1000000 / (ρ * ε * γ * γ) := by positivity
    linarith
  have hn_big : (1000000 : ℝ) ≤ ρ * ε * γ * γ * (n : ℝ) := by
    have h1 := (div_le_iff₀ hden_pos).mp hn_lb
    linarith
  -- Helper to run balanced max-cut + Hall on an even subset A ⊆ A₀ of size ≥ |A₀| - 1
  have hpm : ∀ A : Finset V, A ⊆ A₀ → ((A₀.card : ℝ) - 1 ≤ (A.card : ℝ)) → Even A.card →
      ∃ P : Finset (Finset V), P ⊆ R \ Used ∧ IsMatching P ∧ vertsOf P = A := by
    intro A hAsub hAdiff ⟨m, hmEq⟩
    have hAcard : A.card = 2 * m := by omega
    obtain ⟨hdegA, hAlb, _⟩ :=
      deg_in_A_ge hε hε_le hρ hρ_le hγ hγ_le hκ hκ_le hn_lb hU_lb habs' ht_le hUsed_deg
        hAsub hAdiff
    have hm_lb : (4 : ℝ) / 1000 * γ * (n : ℝ) ≤ (m : ℝ) := by
      have h1 : (2 * m : ℝ) = (A.card : ℝ) := by exact_mod_cast hAcard.symm
      nlinarith only [h1, hAlb, hU_lb, hγ]
    have hm_ge_one : 1 ≤ m := by
      have h1 : ρ * ε * γ * γ * (n : ℝ) ≤ γ * (n : ℝ) := by
        have h2a : ρ * ε ≤ 1 := by nlinarith only [hρ_le, hε_le, hρ, hε]
        have h2b : γ ≤ 1 := by nlinarith only [hγ_le, h2a]
        have h2 : ρ * ε * γ ≤ 1 := by nlinarith only [h2a, h2b, hρ, hε, hγ]
        have h3 : 0 ≤ γ * (n : ℝ) := by positivity
        nlinarith only [h2, h3]
      have h2 : (1000000 : ℝ) ≤ γ * (n : ℝ) := le_trans hn_big h1
      have h3 : (1 : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast h3
    have hξρ : ξ ≤ (1 : ℝ) / 100 * ρ := by
      have : γ ≤ 1 := by nlinarith only [hγ_le, hρ_le, hε_le, hρ, hε]
      nlinarith only [hξ_le, hρ, this]
    have hξm : ξ * (n : ℝ) ≤ (91 : ℝ) / 100 * ρ * (m : ℝ) := by
      have h1 : ξ * (n : ℝ) ≤ ρ * γ / 100000 * (n : ℝ) := by
        nlinarith only [hξ_le, hn_pos]
      nlinarith only [h1, hm_lb, hρ, hγ, hn_pos]
    have hdeg_m : ∀ u ∈ A, (192 : ℝ) / 100 * ρ * (m : ℝ) ≤ ((nbrs (R \ Used) u ∩ A).card : ℝ) := by
      intro u hu
      have h1 := hdegA u hu
      have h2 : (A.card : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hAcard
      rw [h2] at h1
      nlinarith only [h1]
    exact exists_perfect_matching_on_even hG'2 hRG' Finset.sdiff_subset hureg
      hρ hξ hξρ hm_ge_one hAcard hξm hdeg_m
  rcases Nat.even_or_odd A₀.card with heven | hodd
  · obtain ⟨P, hPR, hPM, hPv⟩ := hpm A₀ (Finset.Subset.refl A₀) (by linarith) heven
    refine ⟨P, hPR, hPM, ?_, ?_⟩
    · rw [hPv]
      exact Finset.disjoint_sdiff
    · rw [vertsOf_union, hPv]
      intro u hu
      by_cases hum : u ∈ vertsOf M
      · exact Finset.mem_union_left _ hum
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, hum⟩)
  · -- Odd case: match one vertex u* ∈ A₀ to some w* ∈ (V \ U) \ V(M)
    have hA₀_pos : 0 < A₀.card := by
      rcases hodd with ⟨r, hr⟩; omega
    obtain ⟨u, huA₀⟩ := Finset.card_pos.mp hA₀_pos
    have huU : u ∈ U := (Finset.mem_sdiff.mp huA₀).1
    have hu_not_M : u ∉ vertsOf M := (Finset.mem_sdiff.mp huA₀).2
    -- Show nbrs (R \ Used) u ∩ ((Finset.univ \ U) \ vertsOf M) is nonempty
    have hdegG : (1 - ε) * (n : ℝ) ≤ (finsetDeg G u : ℝ) := by
      simp only [U, highDegVerts, Finset.mem_filter, Finset.mem_univ, true_and] at huU
      exact huU
    have hnbrG' : ((nbrs G' u).card : ℝ) = (finsetDeg G u : ℝ) := by
      exact_mod_cast nbrs_incident_card_eq_finsetDeg hG2 huU
    have hnbrG'_split : (nbrs G' u ∩ U).card + (nbrs G' u \ U).card = (nbrs G' u).card :=
      Finset.card_inter_add_card_sdiff (nbrs G' u) U
    have hinter_le : ((nbrs G' u ∩ U).card : ℝ) ≤ (U.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have hnbrG'_out : ε * (n : ℝ) ≤ ((nbrs G' u \ U).card : ℝ) := by
      have h1 : ((nbrs G' u ∩ U).card : ℝ) + ((nbrs G' u \ U).card : ℝ) =
          ((nbrs G' u).card : ℝ) := by exact_mod_cast hnbrG'_split
      linarith
    have htyp_out := (htyp U hUFam u).2
    rw [abs_le] at htyp_out
    have hnbrR_out : (99 : ℝ) / 100 * ρ * ε * (n : ℝ) ≤ ((nbrs R u \ U).card : ℝ) := by
      nlinarith only [htyp_out.1, hnbrG'_out, hγ_le, hρ, hε, hn_pos]
    have hfam_out : nbrs R u \ U ∈ absorberFam R U ∪ {U, S} := by
      rw [Finset.mem_union]; left; unfold absorberFam; rw [Finset.mem_union]; right
      exact Finset.mem_image.mpr ⟨u, huU, rfl⟩
    have hps_out := hpseudo (nbrs R u \ U) hfam_out
    rw [abs_le] at hps_out
    set B := (Finset.univ \ U) \ vertsOf M
    have hB_eq : (nbrs R u \ U) \ vertsOf M = nbrs R u ∩ B := by
      ext w; simp only [B, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_univ, true_and]; tauto
    have hrem_out : ((nbrs R u ∩ B).card : ℝ) ≤ ((nbrs (R \ Used) u ∩ B).card : ℝ) + (t : ℝ) := by
      have h1 : (nbrs R u ∩ B).card ≤ (nbrs (R \ Used) u ∩ B).card + finsetDeg Used u :=
        nbrs_sdiff_card_ge
      have h2 := le_trans h1 (Nat.add_le_add_left (hUsed_deg u) _)
      exact_mod_cast h2
    have hpos_out : (0 : ℝ) < ((nbrs (R \ Used) u ∩ B).card : ℝ) := by
      rw [hB_eq] at hps_out
      have hκ_tiny : κ ≤ ρ * ε * γ / 100000 := by
        have hγ1 : γ ≤ 1 := by nlinarith only [hγ_le, hρ_le, hε_le, hρ, hε]
        have hnn : 0 ≤ ρ * ε * γ := by positivity
        nlinarith only [hκ_le, hnn, hγ1]
      have hκn : κ * (n : ℝ) ≤ ρ * ε * γ / 100000 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hκ_tiny (le_of_lt hn_pos)
      have hps1 : γ * ((nbrs R u \ U).card : ℝ) - κ * (n : ℝ) ≤ ((nbrs R u ∩ B).card : ℝ) := by
        have h := hps_out.1
        change -(κ * (n : ℝ)) ≤ ((nbrs R u ∩ B).card : ℝ) - γ * ((nbrs R u \ U).card : ℝ) at h
        linarith
      have hγout : γ * ((99 : ℝ) / 100 * ρ * ε * (n : ℝ)) ≤ γ * ((nbrs R u \ U).card : ℝ) :=
        mul_le_mul_of_nonneg_left hnbrR_out (le_of_lt hγ)
      have hpos : 0 < ρ * ε * γ * (n : ℝ) := by positivity
      linarith
    have hne_out : (nbrs (R \ Used) u ∩ B).Nonempty :=
      Finset.card_pos.mp (by exact_mod_cast hpos_out)
    obtain ⟨w, hw⟩ := hne_out
    rw [Finset.mem_inter] at hw
    have hwR : ({u, w} : Finset V) ∈ R \ Used := by
      simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact hw.1.2
    have hw_not_U : w ∉ U := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw.2).1).2
    have hw_not_M : w ∉ vertsOf M := (Finset.mem_sdiff.mp hw.2).2
    -- Apply perfect matching on A = A₀.erase u
    set A := A₀.erase u
    have hAsub : A ⊆ A₀ := Finset.erase_subset u A₀
    have hAdiff : (A₀.card : ℝ) - 1 ≤ (A.card : ℝ) := by
      have hc : A.card = A₀.card - 1 := Finset.card_erase_of_mem huA₀
      rw [hc, Nat.cast_sub (Nat.succ_le_of_lt hA₀_pos)]
      simp
    have hAeven : Even A.card := by
      rcases hodd with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      have hc : A.card = A₀.card - 1 := Finset.card_erase_of_mem huA₀
      omega
    obtain ⟨P₀, hP₀R, hP₀M, hP₀v⟩ := hpm A hAsub hAdiff hAeven
    refine ⟨insert ({u, w} : Finset V) P₀, ?_, ?_, ?_, ?_⟩
    · exact Finset.insert_subset hwR hP₀R
    · refine isMatching_insert hP₀M ?_
      rw [hP₀v, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with h | h
      · rw [h] at hx2
        exact Finset.not_mem_erase u A₀ hx2
      · rw [h] at hx2
        exact hw_not_U (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx2)).1
    · rw [vertsOf_insert, hP₀v, Finset.disjoint_union_right]
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_right]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu_not_M
        · exact hw_not_M
      · exact Disjoint.mono_right hAsub Finset.disjoint_sdiff
    · rw [vertsOf_union, vertsOf_insert, hP₀v]
      intro x hx
      by_cases hxm : x ∈ vertsOf M
      · exact Finset.mem_union_left _ hxm
      · apply Finset.mem_union_right
        by_cases hxu : x = u
        · subst hxu; exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨hxu, Finset.mem_sdiff.mpr ⟨hx, hxm⟩⟩)

/-- Single-step absorption in Case B (`(1 - 2 ε) n < |U|`): covers `U \ V(M)` up to at most
one fresh defect vertex in `S \ Defects`. -/
private lemma absorb_step_caseB
    {H : Multiset (Finset V)} {R Used M : Finset (Finset V)} {S Defects : Finset V}
    {ε ρ γ κ ξ : ℝ} {t : ℕ}
    (hε : 0 < ε) (hε_le : ε ≤ (1 : ℝ) / 10000)
    (hρ : 0 < ρ) (hρ_le : ρ ≤ (1 : ℝ) / 10000)
    (hγ : 0 < γ) (hγ_le : γ ≤ ρ * ε / 10000)
    (hκ : 0 < κ) (hκ_le : κ ≤ ρ * ε * γ * γ / 100000)
    (hξ : 0 < ξ) (hξ_le : ξ ≤ ρ * γ / 100000)
    (hn_lb : (1000000 : ℝ) / (ρ * ε * γ * γ) ≤ (Fintype.card V : ℝ))
    (hU_lb : (Fintype.card V : ℝ) / 100 ≤
      ((highDegVerts (multiGraphPart H) ε (Fintype.card V)).card : ℝ))
    (hSsub : S ⊆ highDegVerts (multiGraphPart H) ε (Fintype.card V))
    (hS_lb : γ * (Fintype.card V : ℝ) ≤ (S.card : ℝ))
    (habs : IsAbsorbableByPseudo ρ ε γ κ ξ H M R S)
    (ht_le : (t : ℝ) ≤ κ * (Fintype.card V : ℝ))
    (hUsed_deg : ∀ v : V, finsetDeg Used v ≤ t)
    (hDef_card : Defects.card ≤ t) :
    ∃ P : Finset (Finset V),
      P ⊆ R \ Used ∧ IsMatching P ∧ Disjoint (vertsOf M) (vertsOf P) ∧
      (highDegVerts (multiGraphPart H) ε (Fintype.card V) \ vertsOf (M ∪ P)).card ≤ 1 ∧
      highDegVerts (multiGraphPart H) ε (Fintype.card V) \ vertsOf (M ∪ P) ⊆ S ∧
      Disjoint (highDegVerts (multiGraphPart H) ε (Fintype.card V) \ vertsOf (M ∪ P)) Defects := by
  set n := Fintype.card V
  set G := multiGraphPart H
  set U := highDegVerts G ε n
  set G' := incidentSubgraph G U
  set A₀ := U \ vertsOf M
  rcases habs with ⟨⟨Fam, hUFam, _, hRG', htyp, hureg⟩, hMR, hpseudo⟩
  have habs' : IsAbsorbableByPseudo ρ ε γ κ ξ H M R S :=
    ⟨⟨Fam, hUFam, by assumption, hRG', htyp, hureg⟩, hMR, hpseudo⟩
  have hG2 : ∀ e ∈ G, e.card = 2 := fun _ he => card_two_of_mem_multiGraphPart he
  have hG'2 : ∀ e ∈ G', e.card = 2 := fun e he => hG2 e (Finset.mem_filter.mp he).1
  have hden_pos : 0 < ρ * ε * γ * γ := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) < 1000000 / (ρ * ε * γ * γ) := by positivity
    linarith
  have hn_big : (1000000 : ℝ) ≤ ρ * ε * γ * γ * (n : ℝ) := by
    have h1 := (div_le_iff₀ hden_pos).mp hn_lb
    linarith
  have hpm : ∀ A : Finset V, A ⊆ A₀ → ((A₀.card : ℝ) - 1 ≤ (A.card : ℝ)) → Even A.card →
      ∃ P : Finset (Finset V), P ⊆ R \ Used ∧ IsMatching P ∧ vertsOf P = A := by
    intro A hAsub hAdiff ⟨m, hmEq⟩
    have hAcard : A.card = 2 * m := by omega
    obtain ⟨hdegA, hAlb, _⟩ :=
      deg_in_A_ge hε hε_le hρ hρ_le hγ hγ_le hκ hκ_le hn_lb hU_lb habs' ht_le hUsed_deg
        hAsub hAdiff
    have hm_lb : (4 : ℝ) / 1000 * γ * (n : ℝ) ≤ (m : ℝ) := by
      have h1 : (2 * m : ℝ) = (A.card : ℝ) := by exact_mod_cast hAcard.symm
      nlinarith only [h1, hAlb, hU_lb, hγ]
    have hm_ge_one : 1 ≤ m := by
      have h1 : ρ * ε * γ * γ * (n : ℝ) ≤ γ * (n : ℝ) := by
        have h2a : ρ * ε ≤ 1 := by nlinarith only [hρ_le, hε_le, hρ, hε]
        have h2b : γ ≤ 1 := by nlinarith only [hγ_le, h2a]
        have h2 : ρ * ε * γ ≤ 1 := by nlinarith only [h2a, h2b, hρ, hε, hγ]
        have h3 : 0 ≤ γ * (n : ℝ) := by positivity
        nlinarith only [h2, h3]
      have h2 : (1000000 : ℝ) ≤ γ * (n : ℝ) := le_trans hn_big h1
      have h3 : (1 : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast h3
    have hξρ : ξ ≤ (1 : ℝ) / 100 * ρ := by
      have : γ ≤ 1 := by nlinarith only [hγ_le, hρ_le, hε_le, hρ, hε]
      nlinarith only [hξ_le, hρ, this]
    have hξm : ξ * (n : ℝ) ≤ (91 : ℝ) / 100 * ρ * (m : ℝ) := by
      have h1 : ξ * (n : ℝ) ≤ ρ * γ / 100000 * (n : ℝ) := by
        nlinarith only [hξ_le, hn_pos]
      nlinarith only [h1, hm_lb, hρ, hγ, hn_pos]
    have hdeg_m : ∀ u ∈ A, (192 : ℝ) / 100 * ρ * (m : ℝ) ≤ ((nbrs (R \ Used) u ∩ A).card : ℝ) := by
      intro u hu
      have h1 := hdegA u hu
      have h2 : (A.card : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hAcard
      rw [h2] at h1
      nlinarith only [h1]
    exact exists_perfect_matching_on_even hG'2 hRG' Finset.sdiff_subset hureg
      hρ hξ hξρ hm_ge_one hAcard hξm hdeg_m
  rcases Nat.even_or_odd A₀.card with heven | hodd
  · obtain ⟨P, hPR, hPM, hPv⟩ := hpm A₀ (Finset.Subset.refl A₀) (by linarith) heven
    have hrem_empty : U \ vertsOf (M ∪ P) = ∅ := by
      rw [vertsOf_union, hPv, Finset.sdiff_eq_empty_iff_subset]
      intro u hu
      by_cases hum : u ∈ vertsOf M
      · exact Finset.mem_union_left _ hum
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, hum⟩)
    refine ⟨P, hPR, hPM, ?_, ?_, ?_, ?_⟩
    · rw [hPv]; exact Finset.disjoint_sdiff
    · rw [hrem_empty]; simp
    · rw [hrem_empty]; exact Finset.empty_subset S
    · rw [hrem_empty]; exact Finset.disjoint_empty_left Defects
  · -- Odd case: pick a fresh defect s* ∈ (S \ vertsOf M) \ Defects
    have hS_mem : S ∈ absorberFam R U ∪ {U, S} := by simp
    have hps_S := hpseudo S hS_mem
    rw [abs_le] at hps_S
    have hSrem_pos : (0 : ℝ) < (((S \ vertsOf M) \ Defects).card : ℝ) := by
      have h1 : (S \ vertsOf M).card ≤ ((S \ vertsOf M) \ Defects).card + Defects.card := by
        have := Finset.card_sdiff_add_card_inter (S \ vertsOf M) Defects
        have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := S \ vertsOf M) (s₂ := Defects))
        omega
      have h1R : ((S \ vertsOf M).card : ℝ) ≤
          (((S \ vertsOf M) \ Defects).card : ℝ) + (Defects.card : ℝ) := by exact_mod_cast h1
      have hDefR : (Defects.card : ℝ) ≤ (t : ℝ) := by exact_mod_cast hDef_card
      have hκ_tiny : κ ≤ γ * γ / 100000 := by
        have hρε1 : ρ * ε ≤ 1 := by nlinarith only [hρ_le, hε_le, hρ, hε]
        have hnn : 0 ≤ γ * γ := by positivity
        nlinarith only [hκ_le, hnn, hρε1]
      have hκn : κ * (n : ℝ) ≤ γ * γ / 100000 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hκ_tiny (le_of_lt hn_pos)
      have hps1 : γ * (S.card : ℝ) - κ * (n : ℝ) ≤ ((S \ vertsOf M).card : ℝ) := by
        have h := hps_S.1
        change -(κ * (n : ℝ)) ≤ ((S \ vertsOf M).card : ℝ) - γ * (S.card : ℝ) at h
        linarith
      have hγS : γ * (γ * (n : ℝ)) ≤ γ * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left hS_lb (le_of_lt hγ)
      have hpos : 0 < γ * γ * (n : ℝ) := by positivity
      linarith
    have hSrem_ne : ((S \ vertsOf M) \ Defects).Nonempty :=
      Finset.card_pos.mp (by exact_mod_cast hSrem_pos)
    obtain ⟨s, hs⟩ := hSrem_ne
    have hsS : s ∈ S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hs).1).1
    have hs_not_M : s ∉ vertsOf M := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hs).1).2
    have hs_not_Def : s ∉ Defects := (Finset.mem_sdiff.mp hs).2
    have hsA₀ : s ∈ A₀ := Finset.mem_sdiff.mpr ⟨hSsub hsS, hs_not_M⟩
    set A := A₀.erase s
    have hAsub : A ⊆ A₀ := Finset.erase_subset s A₀
    have hA₀_pos : 0 < A₀.card := Finset.card_pos.mpr ⟨s, hsA₀⟩
    have hAdiff : (A₀.card : ℝ) - 1 ≤ (A.card : ℝ) := by
      have hc : A.card = A₀.card - 1 := Finset.card_erase_of_mem hsA₀
      rw [hc, Nat.cast_sub (Nat.succ_le_of_lt hA₀_pos)]
      simp
    have hAeven : Even A.card := by
      rcases hodd with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      have hc : A.card = A₀.card - 1 := Finset.card_erase_of_mem hsA₀
      omega
    obtain ⟨P, hPR, hPM, hPv⟩ := hpm A hAsub hAdiff hAeven
    have hrem_eq : U \ vertsOf (M ∪ P) = {s} := by
      rw [vertsOf_union, hPv]
      ext x
      simp only [A, A₀, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨hxU, hnot⟩
        by_contra hxs
        exact hnot (Or.inr ⟨hxs, hxU, fun hxm => hnot (Or.inl hxm)⟩)
      · rintro rfl
        exact ⟨hSsub hsS, by rintro (h | ⟨hne, _⟩); exact hs_not_M h; exact hne rfl⟩
    refine ⟨P, hPR, hPM, ?_, ?_, ?_, ?_⟩
    · rw [hPv]; exact Disjoint.mono_right hAsub Finset.disjoint_sdiff
    · rw [hrem_eq]; simp
    · rw [hrem_eq]; exact Finset.singleton_subset_iff.mpr hsS
    · rw [hrem_eq]; exact Finset.disjoint_singleton_left.mpr hs_not_Def

theorem lemma78 : Lemma78Statement := by
  refine ⟨(1 : ℝ) / 10000, by norm_num, by norm_num, ?_⟩
  intro ε hε hε_le ρ hρ hρ_le
  refine ⟨ρ * ε / 10000, by positivity, by nlinarith only [hρ_le, hε_le, hρ, hε], ?_⟩
  intro γ hγ hγ_le
  refine ⟨ρ * ε * γ * γ / 100000, by positivity, ?_, ?_⟩
  · have h1 : γ ≤ 1 := by nlinarith only [hγ_le, hρ_le, hε_le, hρ, hε]
    have h2 : ρ * ε ≤ 1 := by nlinarith only [hρ_le, hε_le, hρ, hε]
    have h3 : γ * γ ≤ 1 := by nlinarith only [h1, hγ]
    nlinarith only [h2, h3, hρ, hε, hγ]
  intro κ hκ hκ_le
  refine ⟨ρ * γ / 100000, by positivity, ?_, ?_⟩
  · have h1 : γ ≤ 1 := by nlinarith only [hγ_le, hρ_le, hε_le, hρ, hε]
    nlinarith only [h1, hρ_le, hρ, hγ]
  intro ξ hξ hξ_le
  refine ⟨Nat.ceil ((1000000 : ℝ) / (ρ * ε * γ * γ)) + 1, by omega, ?_⟩
  intro n hn0 V _ _ hcard
  subst hcard
  intro H hHlin R hRG U hU_lb S hSsub hS_cond k hk N hNdisj habs
  have hn_lb : (1000000 : ℝ) / (ρ * ε * γ * γ) ≤ (Fintype.card V : ℝ) := by
    have h1 : (Nat.ceil ((1000000 : ℝ) / (ρ * ε * γ * γ)) : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) hn0
    exact le_trans (Nat.le_ceil _) h1
  -- Helper: given extensions P i ⊆ R that are pairwise disjoint matchings disjoint from N i,
  -- N' i = N i ∪ P i satisfies IsEdgeDisjointMatchings H N' and N i ⊆ N' i, N' i \ N i ⊆ R.
  have hbuild : ∀ P : Fin k → Finset (Finset V),
      (∀ i, P i ⊆ R) →
      (∀ i, IsMatching (P i)) →
      (∀ i, Disjoint (vertsOf (N i)) (vertsOf (P i))) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      IsEdgeDisjointMatchings H (fun i => N i ∪ P i) ∧
      (∀ i, N i ⊆ N i ∪ P i ∧ (N i ∪ P i) \ N i ⊆ R) := by
    intro P hPR hPM hNPv hPdisj
    refine ⟨⟨fun i => isMatching_union (hNdisj.1 i) (hPM i) (hNPv i), ?_⟩, ?_⟩
    · -- Multiset sum ≤ H
      have hdisj_NP : ∀ i, Disjoint (N i) (P i) := fun i =>
        Disjoint.mono_right (hPR i) (habs i).2.1.2
      have hsum_eq : ∑ i : Fin k, (N i ∪ P i).val =
          (∑ i : Fin k, (N i).val) + (∑ i : Fin k, (P i).val) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.disjUnion_eq_union (N i) (P i) (hdisj_NP i)]
        rfl
      rw [hsum_eq]
      rw [Multiset.le_iff_count]
      intro e
      rw [Multiset.count_add]
      by_cases heR : e ∈ R
      · -- e ∈ R implies e ∉ N i for all i, and e ∈ P i for at most one i, and e ∈ H with count ≥ 1
        have hcountN : Multiset.count e (∑ i : Fin k, (N i).val) = 0 := by
          rw [Multiset.count_eq_zero]
          intro hmem
          rw [Finset.mem_sum] at hmem
          rcases hmem with ⟨i, _, hi⟩
          exact Finset.disjoint_left.mp (habs i).2.1.2 hi heR
        have hcountP : Multiset.count e (∑ i : Fin k, (P i).val) ≤ 1 := by
          rw [Multiset.count_sum']
          have hle1 : (Finset.univ.filter (fun i : Fin k => e ∈ P i)).card ≤ 1 := by
            refine Finset.card_le_one.mpr ?_
            intro i hi j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
            by_contra hne
            exact Finset.disjoint_left.mp (hPdisj i j hne) hi hj
          have hsum_le : ∑ i : Fin k, Multiset.count e (P i).val ≤
              (Finset.univ.filter (fun i : Fin k => e ∈ P i)).card := by
            rw [Finset.card_filter]
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : e ∈ P i
            · simp only [hi, ↓reduceIte]
              exact Multiset.nodup_iff_count_le_one.mp (P i).nodup e
            · simp only [hi, ↓reduceIte]
              exact Nat.le_of_eq (Multiset.count_eq_zero.mpr hi)
          exact le_trans hsum_le hle1
        have heH : 1 ≤ Multiset.count e H :=
          Multiset.one_le_count_iff_mem.mpr (mem_of_mem_multiGraphPart (hRG heR))
        omega
      · -- e ∉ R implies e ∉ P i for all i, so count in ∑ P i is 0
        have hcountP : Multiset.count e (∑ i : Fin k, (P i).val) = 0 := by
          rw [Multiset.count_eq_zero]
          intro hmem
          rw [Finset.mem_sum] at hmem
          rcases hmem with ⟨i, _, hi⟩
          exact heR (hPR i hi)
        have hcountN : Multiset.count e (∑ i : Fin k, (N i).val) ≤ Multiset.count e H :=
          Multiset.le_iff_count.mp hNdisj.2 e
        omega
    · intro i
      refine ⟨Finset.subset_union_left, ?_⟩
      intro e he
      rw [Finset.mem_sdiff, Finset.mem_union] at he
      rcases he.1 with h | h
      · exact (he.2 h).elim
      · exact hPR i h
  -- Split into Case A (`|U| ≤ (1 - 2 ε) n`) and Case B (`(1 - 2 ε) n < |U|`)
  split_ifs with hcase
  · -- Case A: PerfectCoverage U N'
    have hind : ∀ t : ℕ, (htk : t ≤ k) →
        ∃ (P : Fin t → Finset (Finset V)) (Used : Finset (Finset V)),
          (∀ i, P i ⊆ R) ∧
          (∀ i, IsMatching (P i)) ∧
          (∀ i, Disjoint (vertsOf (N ⟨i.1, lt_of_lt_of_le i.2 htk⟩)) (vertsOf (P i))) ∧
          (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
          (∀ i, U ⊆ vertsOf (N ⟨i.1, lt_of_lt_of_le i.2 htk⟩ ∪ P i)) ∧
          (∀ i, P i ⊆ Used) ∧
          (∀ v : V, finsetDeg Used v ≤ t) := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨fun i => Fin.elim0 i, ∅, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i, fun _ => by simp [finsetDeg]⟩
      | succ t ih =>
        intro htk
        obtain ⟨P, Used, hPR, hPM, hNPv, hPdisj, hcov, hPUsed, hUdeg⟩ :=
          ih (Nat.le_of_succ_le htk)
        let idx : Fin k := ⟨t, htk⟩
        have ht_le : (t : ℝ) ≤ κ * (Fintype.card V : ℝ) := by
          have : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_succ_le htk
          linarith
        obtain ⟨Pt, hPtR, hPtM, hPtNv, hPtcov⟩ :=
          absorb_step_caseA hε hε_le hρ hρ_le hγ hγ_le hκ hκ_le hξ hξ_le hn_lb hU_lb hcase
            (habs idx) ht_le hUdeg
        let P' : Fin (t + 1) → Finset (Finset V) := fun i =>
          if h : i.1 < t then P ⟨i.1, h⟩ else Pt
        refine ⟨P', Used ∪ Pt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          dsimp only [P']
          split_ifs with h
          · exact hPR ⟨i.1, h⟩
          · exact Finset.Subset.trans hPtR Finset.sdiff_subset
        · intro i
          dsimp only [P']
          split_ifs with h
          · exact hPM ⟨i.1, h⟩
          · exact hPtM
        · intro i
          dsimp only [P']
          split_ifs with h
          · exact hNPv ⟨i.1, h⟩
          · have hi_eq : (⟨i.1, lt_of_lt_of_le i.2 htk⟩ : Fin k) = idx := by
              ext; dsimp only [idx]; omega
            rw [hi_eq]; exact hPtNv
        · intro i j hij
          dsimp only [P']
          split_ifs with h1 h2 h3
          · exact hPdisj ⟨i.1, h1⟩ ⟨j.1, h2⟩ (fun heq => by
              have hval : i.1 = j.1 := congrArg (Fin.val : Fin t → ℕ) heq
              exact hij (Fin.ext hval))
          · exact Disjoint.mono (hPUsed ⟨i.1, h1⟩) hPtR Finset.disjoint_sdiff
          · exact (Disjoint.mono (hPUsed ⟨j.1, h3⟩) hPtR Finset.disjoint_sdiff).symm
          · exact (hij (Fin.ext (by omega))).elim
        · intro i
          dsimp only [P']
          split_ifs with h
          · exact hcov ⟨i.1, h⟩
          · have hi_eq : (⟨i.1, lt_of_lt_of_le i.2 htk⟩ : Fin k) = idx := by
              ext; dsimp only [idx]; omega
            rw [hi_eq]; exact hPtcov
        · intro i
          dsimp only [P']
          split_ifs with h
          · exact Finset.Subset.trans (hPUsed ⟨i.1, h⟩) Finset.subset_union_left
          · exact Finset.subset_union_right
        · intro v
          calc
            finsetDeg (Used ∪ Pt) v ≤ finsetDeg Used v + finsetDeg Pt v := finsetDeg_union_le v
            _ ≤ t + 1 := Nat.add_le_add (hUdeg v) (finsetDeg_matching_le_one hPtM v)
    obtain ⟨P, _, hPR, hPM, hNPv, hPdisj, hcov, _, _⟩ := hind k le_rfl
    obtain ⟨hedm, hsub⟩ := hbuild P hPR hPM hNPv hPdisj
    exact ⟨fun i => N i ∪ P i, hedm, hsub, hcov⟩
  · -- Case B: NearlyPerfectCoverage U S N'
    push_neg at hcase
    have hS_lb : γ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) := hS_cond hcase
    have hind : ∀ t : ℕ, (htk : t ≤ k) →
        ∃ (P : Fin t → Finset (Finset V)) (Used : Finset (Finset V)) (Defects : Finset V),
          (∀ i, P i ⊆ R) ∧
          (∀ i, IsMatching (P i)) ∧
          (∀ i, Disjoint (vertsOf (N ⟨i.1, lt_of_lt_of_le i.2 htk⟩)) (vertsOf (P i))) ∧
          (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
          (∀ i, (U \ vertsOf (N ⟨i.1, lt_of_lt_of_le i.2 htk⟩ ∪ P i)).card ≤ 1 ∧
                U \ vertsOf (N ⟨i.1, lt_of_lt_of_le i.2 htk⟩ ∪ P i) ⊆ S) ∧
          (∀ i j, i ≠ j →
            Disjoint (U \ vertsOf (N ⟨i.1, lt_of_lt_of_le i.2 htk⟩ ∪ P i))
              (U \ vertsOf (N ⟨j.1, lt_of_lt_of_le j.2 htk⟩ ∪ P j))) ∧
          (∀ i, P i ⊆ Used) ∧
          (∀ v : V, finsetDeg Used v ≤ t) ∧
          (∀ i, U \ vertsOf (N ⟨i.1, lt_of_lt_of_le i.2 htk⟩ ∪ P i) ⊆ Defects) ∧
          Defects.card ≤ t := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨fun i => Fin.elim0 i, ∅, ∅, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ => by simp [finsetDeg],
          fun i => Fin.elim0 i, by simp⟩
      | succ t ih =>
        intro htk
        obtain ⟨P, Used, Defects, hPR, hPM, hNPv, hPdisj, hdef1, hdef_disj,
          hPUsed, hUdeg, hdef_sub, hDef_card⟩ := ih (Nat.le_of_succ_le htk)
        let idx : Fin k := ⟨t, htk⟩
        have ht_le : (t : ℝ) ≤ κ * (Fintype.card V : ℝ) := by
          have : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_succ_le htk
          linarith
        obtain ⟨Pt, hPtR, hPtM, hPtNv, hPt_card, hPt_S, hPt_disjDef⟩ :=
          absorb_step_caseB hε hε_le hρ hρ_le hγ hγ_le hκ hκ_le hξ hξ_le hn_lb hU_lb
            hSsub hS_lb (habs idx) ht_le hUdeg hDef_card
        let P' : Fin (t + 1) → Finset (Finset V) := fun i =>
          if h : i.1 < t then P ⟨i.1, h⟩ else Pt
        let Defects' : Finset V := Defects ∪ (U \ vertsOf (N idx ∪ Pt))
        refine ⟨P', Used ∪ Pt, Defects', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i; dsimp only [P']; split_ifs with h
          · exact hPR ⟨i.1, h⟩
          · exact Finset.Subset.trans hPtR Finset.sdiff_subset
        · intro i; dsimp only [P']; split_ifs with h
          · exact hPM ⟨i.1, h⟩
          · exact hPtM
        · intro i; dsimp only [P']; split_ifs with h
          · exact hNPv ⟨i.1, h⟩
          · have hi_eq : (⟨i.1, lt_of_lt_of_le i.2 htk⟩ : Fin k) = idx := by
              ext; dsimp only [idx]; omega
            rw [hi_eq]; exact hPtNv
        · intro i j hij; dsimp only [P']; split_ifs with h1 h2 h3
          · exact hPdisj ⟨i.1, h1⟩ ⟨j.1, h2⟩ (fun heq => by
              have hval : i.1 = j.1 := congrArg (Fin.val : Fin t → ℕ) heq
              exact hij (Fin.ext hval))
          · exact Disjoint.mono (hPUsed ⟨i.1, h1⟩) hPtR Finset.disjoint_sdiff
          · exact (Disjoint.mono (hPUsed ⟨j.1, h3⟩) hPtR Finset.disjoint_sdiff).symm
          · exact (hij (Fin.ext (by omega))).elim
        · intro i; dsimp only [P']; split_ifs with h
          · exact hdef1 ⟨i.1, h⟩
          · have hi_eq : (⟨i.1, lt_of_lt_of_le i.2 htk⟩ : Fin k) = idx := by
              ext; dsimp only [idx]; omega
            rw [hi_eq]; exact ⟨hPt_card, hPt_S⟩
        · intro i j hij; dsimp only [P']; split_ifs with h1 h2 h3
          · exact hdef_disj ⟨i.1, h1⟩ ⟨j.1, h2⟩ (fun heq => by
              have hval : i.1 = j.1 := congrArg (Fin.val : Fin t → ℕ) heq
              exact hij (Fin.ext hval))
          · have hj_eq : (⟨j.1, lt_of_lt_of_le j.2 htk⟩ : Fin k) = idx := by
              ext; dsimp only [idx]; omega
            rw [hj_eq]
            exact Disjoint.mono_left (hdef_sub ⟨i.1, h1⟩) hPt_disjDef.symm
          · have hi_eq : (⟨i.1, lt_of_lt_of_le i.2 htk⟩ : Fin k) = idx := by
              ext; dsimp only [idx]; omega
            rw [hi_eq]
            exact Disjoint.mono_right (hdef_sub ⟨j.1, h3⟩) hPt_disjDef
          · exact (hij (Fin.ext (by omega))).elim
        · intro i; dsimp only [P']; split_ifs with h
          · exact Finset.Subset.trans (hPUsed ⟨i.1, h⟩) Finset.subset_union_left
          · exact Finset.subset_union_right
        · intro v
          calc
            finsetDeg (Used ∪ Pt) v ≤ finsetDeg Used v + finsetDeg Pt v := finsetDeg_union_le v
            _ ≤ t + 1 := Nat.add_le_add (hUdeg v) (finsetDeg_matching_le_one hPtM v)
        · intro i; dsimp only [P']; split_ifs with h
          · exact Finset.Subset.trans (hdef_sub ⟨i.1, h⟩) Finset.subset_union_left
          · have hi_eq : (⟨i.1, lt_of_lt_of_le i.2 htk⟩ : Fin k) = idx := by
              ext; dsimp only [idx]; omega
            rw [hi_eq]; exact Finset.subset_union_right
        · calc
            Defects'.card ≤ Defects.card + (U \ vertsOf (N idx ∪ Pt)).card :=
              Finset.card_union_le _ _
            _ ≤ t + 1 := Nat.add_le_add hDef_card hPt_card
    obtain ⟨P, _, _, hPR, hPM, hNPv, hPdisj, hdef1, hdef_disj, _, _, _, _⟩ := hind k le_rfl
    obtain ⟨hedm, hsub⟩ := hbuild P hPR hPM hNPv hPdisj
    refine ⟨fun i => N i ∪ P i, hedm, hsub, ?_, hdef1⟩
    intro u huU
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hne
    exact Finset.disjoint_left.mp (hdef_disj i j hne)
      (Finset.mem_sdiff.mpr ⟨huU, hi⟩) (Finset.mem_sdiff.mpr ⟨huU, hj⟩)

end MainTheorem

end ErdosFaberLovasz.Impl.Ext11.Sec7.Lemma78
