import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Section 7.3: Lemma 7.13 (Extending a difficult matching containing a huge edge)

This file proves `ErdosFaberLovasz.Specs.Ext11Framework.Lemma713Statement`
(Lemma 7.13 of Kang--Kelly--Kühn--Methuku--Osthus, arXiv:2101.04698v3, pp. 26--27).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec7.Lemma713

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework
open scoped BigOperators

/-- For any vertex `u` in a linear hypergraph `H` with no edges of size `< 2`,
the sets `f \ {u}` for edges `f ∈ H` containing `u` are pairwise disjoint subsets of
`univ \ {u}`, giving `∑ f ∈ H_u, (f.card - 1) ≤ n - 1`. -/
private lemma sum_pred_card_incident_le
    {V : Type} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    (u : V) :
    ∑ f ∈ H.filter (fun e => u ∈ e), (f.card - 1) ≤ Fintype.card V - 1 := by
  let Hu := H.filter (fun e => u ∈ e)
  have hdisj : Set.PairwiseDisjoint (Hu : Set (Finset V)) (fun f => f.erase u) := by
    intro f1 hf1 f2 hf2 hne
    change Disjoint (f1.erase u) (f2.erase u)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hvne : v ≠ u := (Finset.mem_erase.mp hv1).1
    have hvf1 : v ∈ f1 := (Finset.mem_erase.mp hv1).2
    have hvf2 : v ∈ f2 := (Finset.mem_erase.mp hv2).2
    have hf1' : f1 ∈ H ∧ u ∈ f1 := Finset.mem_filter.mp hf1
    have hf2' : f2 ∈ H ∧ u ∈ f2 := Finset.mem_filter.mp hf2
    have hsub : ({u, v} : Finset V) ⊆ f1 ∩ f2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hf1'.2, hf2'.2⟩
      · exact Finset.mem_inter.mpr ⟨hvf1, hvf2⟩
    have h2 : 2 ≤ (f1 ∩ f2).card := by
      calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hvne.symm).symm
        _ ≤ (f1 ∩ f2).card := Finset.card_le_card hsub
    have h1 : (f1 ∩ f2).card ≤ 1 := hlin hf1'.1 hf2'.1 hne
    omega
  have hsub_univ : Hu.biUnion (fun f => f.erase u) ⊆ Finset.univ.erase u := by
    intro v hv
    simp only [Finset.mem_biUnion, Finset.mem_erase] at hv ⊢
    rcases hv with ⟨f, _, hvne, _⟩
    exact ⟨hvne, Finset.mem_univ v⟩
  calc ∑ f ∈ Hu, (f.card - 1)
      = ∑ f ∈ Hu, (f.erase u).card := by
          apply Finset.sum_congr rfl
          intro f hf
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hf).2]
    _ = (Hu.biUnion (fun f => f.erase u)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ.erase u).card := Finset.card_le_card hsub_univ
    _ = Fintype.card V - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]

/-- Every edge incident to a vertex of degree `n - 1` has size 2, and every other vertex
is joined to it by a size-2 edge in `graphPart H`. -/
private lemma deg_sub_one_props
    {V : Type} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    (hge2 : ∀ f ∈ H, 2 ≤ f.card)
    {u : V} (hdeg : finsetDeg H u = Fintype.card V - 1) :
    (∀ f ∈ H, u ∈ f → f.card = 2) ∧
    (∀ v : V, v ≠ u → ({u, v} : Finset V) ∈ graphPart H) := by
  let Hu := H.filter (fun e => u ∈ e)
  have hcardHu : Hu.card = Fintype.card V - 1 := hdeg
  have hsum_le : ∑ f ∈ Hu, (f.card - 1) ≤ Fintype.card V - 1 :=
    sum_pred_card_incident_le hlin u
  have hge1 : ∀ f ∈ Hu, 1 ≤ f.card - 1 := by
    intro f hf
    have := hge2 f (Finset.mem_filter.mp hf).1
    omega
  have hsum_ge : Fintype.card V - 1 ≤ ∑ f ∈ Hu, (f.card - 1) := by
    calc Fintype.card V - 1 = Hu.card := hcardHu.symm
      _ = ∑ _f ∈ Hu, 1 := by simp
      _ ≤ ∑ f ∈ Hu, (f.card - 1) := Finset.sum_le_sum hge1
  have hcard2 : ∀ f ∈ Hu, f.card = 2 := by
    intro f hf
    have heq1 : f.card - 1 = 1 := by
      by_contra hne
      have hgt : 1 < f.card - 1 := by have := hge1 f hf; omega
      have hlt : Hu.card < ∑ g ∈ Hu, (g.card - 1) := by
        calc Hu.card = ∑ _g ∈ Hu, 1 := by simp
          _ < ∑ g ∈ Hu, (g.card - 1) := Finset.sum_lt_sum hge1 ⟨f, hf, hgt⟩
      omega
    have := hge2 f (Finset.mem_filter.mp hf).1
    omega
  refine ⟨fun f hf hu => hcard2 f (Finset.mem_filter.mpr ⟨hf, hu⟩), ?_⟩
  have hdisj : Set.PairwiseDisjoint (Hu : Set (Finset V)) (fun f => f.erase u) := by
    intro f1 hf1 f2 hf2 hne
    change Disjoint (f1.erase u) (f2.erase u)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hvne : v ≠ u := (Finset.mem_erase.mp hv1).1
    have hsub : ({u, v} : Finset V) ⊆ f1 ∩ f2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hf1).2, (Finset.mem_filter.mp hf2).2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hv1).2, (Finset.mem_erase.mp hv2).2⟩
    have h2 : 2 ≤ (f1 ∩ f2).card := by
      calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hvne.symm).symm
        _ ≤ (f1 ∩ f2).card := Finset.card_le_card hsub
    have h1 : (f1 ∩ f2).card ≤ 1 := hlin (Finset.mem_filter.mp hf1).1 (Finset.mem_filter.mp hf2).1 hne
    omega
  have hsub_univ : Hu.biUnion (fun f => f.erase u) ⊆ Finset.univ.erase u := by
    intro v hv
    simp only [Finset.mem_biUnion, Finset.mem_erase] at hv ⊢
    rcases hv with ⟨f, _, hvne, _⟩
    exact ⟨hvne, Finset.mem_univ v⟩
  have hcard_eq : (Hu.biUnion (fun f => f.erase u)).card = (Finset.univ.erase u).card := by
    rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    calc ∑ f ∈ Hu, (f.erase u).card
        = ∑ f ∈ Hu, (f.card - 1) := Finset.sum_congr rfl (fun f hf => Finset.card_erase_of_mem (Finset.mem_filter.mp hf).2)
      _ = Fintype.card V - 1 := by omega
  have hbi_eq : Hu.biUnion (fun f => f.erase u) = Finset.univ.erase u :=
    Finset.eq_of_subset_of_card_le hsub_univ (by omega)
  intro v hvne
  have hv_mem : v ∈ Hu.biUnion (fun f => f.erase u) := by
    rw [hbi_eq]
    exact Finset.mem_erase.mpr ⟨hvne, Finset.mem_univ v⟩
  rcases Finset.mem_biUnion.mp hv_mem with ⟨f, hfHu, hvf⟩
  have hf2 : f.card = 2 := hcard2 f hfHu
  have hfeq : f = {u, v} := by
    have hsub : ({u, v} : Finset V) ⊆ f := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Finset.mem_filter.mp hfHu).2
      · exact (Finset.mem_erase.mp hvf).2
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hvne.symm, hf2])).symm
  rw [← hfeq]
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfHu).1, hf2⟩

/-- A vertex of degree `n - 2` cannot belong to an edge of size `≥ 4`, and has at least
`W.card - 3` neighbours in `graphPart H` inside any vertex subset `W` containing it. -/
private lemma deg_sub_two_props
    {V : Type} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    (hge2 : ∀ f ∈ H, 2 ≤ f.card)
    {u : V} (hdeg : finsetDeg H u = Fintype.card V - 2) :
    (∀ f ∈ H, 4 ≤ f.card → u ∉ f) ∧
    (∀ W : Finset V, u ∈ W →
      W.card - 3 ≤ (W.filter (fun v => v ≠ u ∧ ({u, v} : Finset V) ∈ graphPart H)).card) := by
  let Hu := H.filter (fun e => u ∈ e)
  have hcardHu : Hu.card = Fintype.card V - 2 := hdeg
  have hsum_le : ∑ f ∈ Hu, (f.card - 1) ≤ Fintype.card V - 1 :=
    sum_pred_card_incident_le hlin u
  constructor
  · intro f hf hf4 hu
    have hfHu : f ∈ Hu := Finset.mem_filter.mpr ⟨hf, hu⟩
    have hsplit : ∑ g ∈ Hu, (g.card - 1) = (f.card - 1) + ∑ g ∈ Hu.erase f, (g.card - 1) :=
      (Finset.add_sum_erase Hu (fun g => g.card - 1) hfHu).symm
    have herase_ge : Hu.card - 1 ≤ ∑ g ∈ Hu.erase f, (g.card - 1) := by
      calc Hu.card - 1 = (Hu.erase f).card := (Finset.card_erase_of_mem hfHu).symm
        _ = ∑ _g ∈ Hu.erase f, 1 := by simp
        _ ≤ ∑ g ∈ Hu.erase f, (g.card - 1) := by
            apply Finset.sum_le_sum
            intro g hg
            have := hge2 g (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).1
            omega
    have hnpos : 1 ≤ Hu.card := Finset.card_pos.mpr ⟨f, hfHu⟩
    omega
  · intro W huW
    let Hu2 := Hu.filter (fun f => f.card = 2)
    let Hu3 := Hu.filter (fun f => f.card ≠ 2)
    have hpart : Hu.card = Hu2.card + Hu3.card := (Finset.filter_card_add_filter_neg_card_eq_card _).symm
    have hsum_split : ∑ f ∈ Hu, (f.card - 1) =
        ∑ f ∈ Hu2, (f.card - 1) + ∑ f ∈ Hu3, (f.card - 1) :=
      (Finset.sum_filter_add_sum_filter_not Hu (fun f => f.card = 2) (fun f => f.card - 1)).symm
    have h2ge : Hu2.card ≤ ∑ f ∈ Hu2, (f.card - 1) := by
      calc Hu2.card = ∑ _f ∈ Hu2, 1 := by simp
        _ ≤ ∑ f ∈ Hu2, (f.card - 1) := by
            apply Finset.sum_le_sum
            intro f hf
            have := (Finset.mem_filter.mp hf).2
            omega
    have h3ge : 2 * Hu3.card ≤ ∑ f ∈ Hu3, (f.card - 1) := by
      calc 2 * Hu3.card = ∑ _f ∈ Hu3, 2 := by simp [mul_comm]
        _ ≤ ∑ f ∈ Hu3, (f.card - 1) := by
            apply Finset.sum_le_sum
            intro f hf
            have h1 := hge2 f (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
            have h2 := (Finset.mem_filter.mp hf).2
            omega
    have hHu3_le : Hu3.card ≤ 1 := by omega
    have hHu2_ge : Fintype.card V - 3 ≤ Hu2.card := by omega
    let Nall := Finset.univ.filter (fun v => v ≠ u ∧ ({u, v} : Finset V) ∈ graphPart H)
    have hHu2_le_Nall : Hu2.card ≤ Nall.card := by
      have hsub : Hu2.biUnion (fun f => f.erase u) ⊆ Nall := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨f, hf, hvf⟩
        have hvne : v ≠ u := (Finset.mem_erase.mp hvf).1
        have hfH : f ∈ H := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
        have huf : u ∈ f := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hf2 : f.card = 2 := (Finset.mem_filter.mp hf).2
        have hfeq : f = {u, v} := by
          have hsub' : ({u, v} : Finset V) ⊆ f := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact huf
            · exact (Finset.mem_erase.mp hvf).2
          exact (Finset.eq_of_subset_of_card_le hsub' (by rw [Finset.card_pair hvne.symm, hf2])).symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvne,
          Finset.mem_filter.mpr ⟨hfeq ▸ hfH, hfeq ▸ hf2⟩⟩
      have hdisj : Set.PairwiseDisjoint (Hu2 : Set (Finset V)) (fun f => f.erase u) := by
        intro f1 hf1 f2 hf2 hne
        change Disjoint (f1.erase u) (f2.erase u)
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have hvne : v ≠ u := (Finset.mem_erase.mp hv1).1
        have hsub' : ({u, v} : Finset V) ⊆ f1 ∩ f2 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr
              ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf1).1).2,
               (Finset.mem_filter.mp (Finset.mem_filter.mp hf2).1).2⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hv1).2, (Finset.mem_erase.mp hv2).2⟩
        have h2 : 2 ≤ (f1 ∩ f2).card := by
          calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hvne.symm).symm
            _ ≤ (f1 ∩ f2).card := Finset.card_le_card hsub'
        have h1 : (f1 ∩ f2).card ≤ 1 := hlin
          (Finset.mem_filter.mp (Finset.mem_filter.mp hf1).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hf2).1).1 hne
        omega
      calc Hu2.card
          = ∑ _f ∈ Hu2, 1 := by simp
        _ = ∑ f ∈ Hu2, (f.erase u).card := by
              apply Finset.sum_congr rfl
              intro f hf
              rw [Finset.card_erase_of_mem (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2,
                  (Finset.mem_filter.mp hf).2]
        _ = (Hu2.biUnion (fun f => f.erase u)).card := (Finset.card_biUnion hdisj).symm
        _ ≤ Nall.card := Finset.card_le_card hsub
    have hNall_sub : Nall ⊆ Finset.univ.erase u := by
      intro v hv
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2.1, Finset.mem_univ v⟩
    have hnon_card : ((Finset.univ.erase u) \ Nall).card ≤ 2 := by
      have h := Finset.card_sdiff hNall_sub
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h
      omega
    have hW_eq : W.filter (fun v => v ≠ u ∧ ({u, v} : Finset V) ∈ graphPart H) =
        (W.erase u) ∩ Nall := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_erase, Nall, Finset.mem_univ,
        true_and]
      tauto
    rw [hW_eq]
    have hsplitW : ((W.erase u) \ Nall).card + ((W.erase u) ∩ Nall).card = (W.erase u).card :=
      Finset.card_sdiff_add_card_inter (W.erase u) Nall
    have hsub_non : (W.erase u) \ Nall ⊆ (Finset.univ.erase u) \ Nall := by
      intro v hv
      rw [Finset.mem_sdiff] at hv ⊢
      exact ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv.1).1, Finset.mem_univ v⟩, hv.2⟩
    have hcard_er : (W.erase u).card = W.card - 1 := Finset.card_erase_of_mem huW
    have hle2 : ((W.erase u) \ Nall).card ≤ 2 := le_trans (Finset.card_le_card hsub_non) hnon_card
    omega

/-- Helper bound for intersecting a finset with a pair `{a, b}`. -/
private lemma card_inter_pair_le {V : Type} [DecidableEq V] (S : Finset V) (a b : V) :
    (S ∩ {a, b}).card ≤ (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · simp only [ha, hb, ↓reduceIte]
    calc (S ∩ {a, b}).card ≤ ({a, b} : Finset V).card := Finset.card_le_card Finset.inter_subset_right
      _ ≤ 2 := Finset.card_le_two
  · simp only [ha, hb, ↓reduceIte]
    have hsub : S ∩ {a, b} ⊆ {a} := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvS, hvp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvp
      rcases hvp with rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact absurd hvS hb
    exact le_trans (Finset.card_le_card hsub) (by simp)
  · simp only [ha, hb, ↓reduceIte]
    have hsub : S ∩ {a, b} ⊆ {b} := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvS, hvp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvp
      rcases hvp with rfl | rfl
      · exact absurd hvS ha
      · exact Finset.mem_singleton_self _
    exact le_trans (Finset.card_le_card hsub) (by simp)
  · simp only [ha, hb, ↓reduceIte]
    have hempty : S ∩ {a, b} = ∅ := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.not_mem_empty, iff_false]
      rintro ⟨hvS, rfl | rfl⟩
      · exact ha hvS
      · exact hb hvS
    simp [hempty]

/-- Elementary Dirac-type perfect matching lemma: any graph `G` on an even vertex set `W`
where every vertex has at least `W.card / 2` neighbours in `W` has a perfect matching. -/
private lemma exists_perfect_matching_of_min_deg
    {V : Type} [Fintype V] [DecidableEq V]
    (G : Finset (Finset V)) (hG2 : ∀ f ∈ G, f.card = 2)
    (W : Finset V) (heven : Even W.card)
    (hdeg : ∀ v ∈ W, W.card / 2 ≤ (W.filter (fun u => u ≠ v ∧ ({v, u} : Finset V) ∈ G)).card) :
    ∃ P : Finset (Finset V), IsMatching P ∧ P ⊆ G ∧ vertsOf P = W := by
  classical
  let Ms := G.powerset.filter (fun P => IsMatching P ∧ vertsOf P ⊆ W)
  have hMs_ne : Ms.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_, ?_⟩⟩
    · intro e he; exact absurd he (Finset.not_mem_empty _)
    · intro v hv; simp [vertsOf] at hv
  obtain ⟨P, hPMs, hPmax⟩ := Finset.exists_max_image Ms Finset.card hMs_ne
  have hPG : P ⊆ G := Finset.mem_powerset.mp (Finset.mem_filter.mp hPMs).1
  have hPmatch : IsMatching P := (Finset.mem_filter.mp hPMs).2.1
  have hPsub : vertsOf P ⊆ W := (Finset.mem_filter.mp hPMs).2.2
  by_cases hcov : vertsOf P = W
  · exact ⟨P, hPmatch, hPG, hcov⟩
  exfalso
  have hPcard2 : (vertsOf P).card = 2 * P.card := by
    rw [vertsOf, Finset.card_biUnion]
    · calc ∑ f ∈ P, f.card = ∑ _f ∈ P, 2 := Finset.sum_congr rfl (fun f hf => hG2 f (hPG hf))
        _ = 2 * P.card := by simp [mul_comm]
    · intro f1 hf1 f2 hf2 hne
      exact hPmatch f1 hf1 f2 hf2 hne
  have hssub : vertsOf P ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨hPsub, hcov⟩
  have hlt : (vertsOf P).card < W.card := Finset.card_lt_card hssub
  rcases heven with ⟨k, hk⟩
  have hdiff_ge2 : 2 ≤ (W \ vertsOf P).card := by
    rw [Finset.card_sdiff hPsub]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (W \ vertsOf P).card)
  have hxW : x ∈ W := (Finset.mem_sdiff.mp hx).1
  have hxP : x ∉ vertsOf P := (Finset.mem_sdiff.mp hx).2
  have hyW : y ∈ W := (Finset.mem_sdiff.mp hy).1
  have hyP : y ∉ vertsOf P := (Finset.mem_sdiff.mp hy).2
  let Nx := W.filter (fun u => u ≠ x ∧ ({x, u} : Finset V) ∈ G)
  let Ny := W.filter (fun u => u ≠ y ∧ ({y, u} : Finset V) ∈ G)
  have hnbr_sub : ∀ z ∈ W, z ∉ vertsOf P →
      W.filter (fun u => u ≠ z ∧ ({z, u} : Finset V) ∈ G) ⊆ vertsOf P := by
    intro z hzW hzP u hu
    by_contra huP
    have huW : u ∈ W := (Finset.mem_filter.mp hu).1
    have heG : ({z, u} : Finset V) ∈ G := (Finset.mem_filter.mp hu).2.2
    have hnotmem : ({z, u} : Finset V) ∉ P := by
      intro hmem
      exact hzP (Finset.mem_biUnion.mpr ⟨{z, u}, hmem, Finset.mem_insert_self z _⟩)
    let P' := insert ({z, u} : Finset V) P
    have hP'Ms : P' ∈ Ms := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset heG hPG), ?_, ?_⟩
      · intro e1 he1 e2 he2 hne
        simp only [P', Finset.mem_insert] at he1 he2
        rcases he1 with rfl | he1 <;> rcases he2 with rfl | he2
        · exact absurd rfl hne
        · rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
          rcases hv1 with rfl | rfl
          · exact hzP (Finset.mem_biUnion.mpr ⟨e2, he2, hv2⟩)
          · exact huP (Finset.mem_biUnion.mpr ⟨e2, he2, hv2⟩)
        · rw [Finset.disjoint_right]
          intro v hv2 hv1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
          rcases hv2 with rfl | rfl
          · exact hzP (Finset.mem_biUnion.mpr ⟨e1, he1, hv1⟩)
          · exact huP (Finset.mem_biUnion.mpr ⟨e1, he1, hv1⟩)
        · exact hPmatch e1 he1 e2 he2 hne
      · intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
        rcases Finset.mem_insert.mp he with rfl | heP
        · simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with rfl | rfl <;> assumption
        · exact hPsub (Finset.mem_biUnion.mpr ⟨e, heP, hve⟩)
    have hle := hPmax P' hP'Ms
    rw [Finset.card_insert_of_not_mem hnotmem] at hle
    omega
  have hNx_sub : Nx ⊆ vertsOf P := hnbr_sub x hxW hxP
  have hNy_sub : Ny ⊆ vertsOf P := hnbr_sub y hyW hyP
  have hcard_sum : ∀ S : Finset V, S ⊆ vertsOf P → S.card = ∑ f ∈ P, (S ∩ f).card := by
    intro S hS
    have heq : S = P.biUnion (fun f => S ∩ f) := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hv
        rcases Finset.mem_biUnion.mp (hS hv) with ⟨f, hfP, hvf⟩
        exact ⟨f, hfP, hv, hvf⟩
      · rintro ⟨f, _, hv, _⟩; exact hv
    have hdisj : Set.PairwiseDisjoint (P : Set (Finset V)) (fun f => S ∩ f) := by
      intro f1 hf1 f2 hf2 hne
      change Disjoint (S ∩ f1) (S ∩ f2)
      exact (hPmatch f1 hf1 f2 hf2 hne).mono Finset.inter_subset_right Finset.inter_subset_right
    conv_lhs => rw [heq]
    exact Finset.card_biUnion hdisj
  have hsum_big : 2 * P.card < ∑ f ∈ P, ((Nx ∩ f).card + (Ny ∩ f).card) := by
    rw [Finset.sum_add_distrib, ← hcard_sum Nx hNx_sub, ← hcard_sum Ny hNy_sub]
    have h1 : W.card / 2 ≤ Nx.card := hdeg x hxW
    have h2 : W.card / 2 ≤ Ny.card := hdeg y hyW
    omega
  have hex : ∃ f ∈ P, 3 ≤ (Nx ∩ f).card + (Ny ∩ f).card := by
    by_contra hno
    push_neg at hno
    have hle : ∑ f ∈ P, ((Nx ∩ f).card + (Ny ∩ f).card) ≤ ∑ _f ∈ P, 2 :=
      Finset.sum_le_sum (fun f hf => by have := hno f hf; omega)
    have h2P : ∑ _f ∈ P, 2 = 2 * P.card := by simp [mul_comm]
    omega
  obtain ⟨f, hfP, hf3⟩ := hex
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hG2 f (hPG hfP))
  have hcross : (a ∈ Nx ∧ b ∈ Ny) ∨ (b ∈ Nx ∧ a ∈ Ny) := by
    have h1 := card_inter_pair_le Nx a b
    have h2 := card_inter_pair_le Ny a b
    by_cases haN : a ∈ Nx <;> by_cases hbN : b ∈ Nx <;>
      by_cases haM : a ∈ Ny <;> by_cases hbM : b ∈ Ny <;>
      simp only [haN, hbN, haM, hbM, ↓reduceIte] at h1 h2
    all_goals first | exact Or.inl ⟨haN, hbM⟩ | exact Or.inr ⟨hbN, haM⟩ | omega
  have haug : ∀ u1 u2 : V, u1 ≠ u2 → ({a, b} : Finset V) = {u1, u2} →
      u1 ∈ Nx → u2 ∈ Ny → False := by
    intro u1 u2 hu12 hpair hu1N hu2N
    have hu1W : u1 ∈ W := (Finset.mem_filter.mp hu1N).1
    have hu2W : u2 ∈ W := (Finset.mem_filter.mp hu2N).1
    have he1G : ({x, u1} : Finset V) ∈ G := (Finset.mem_filter.mp hu1N).2.2
    have he2G : ({y, u2} : Finset V) ∈ G := (Finset.mem_filter.mp hu2N).2.2
    have hu1P : u1 ∈ vertsOf P := Finset.mem_biUnion.mpr ⟨{a, b}, hfP, by rw [hpair]; simp⟩
    have hu2P : u2 ∈ vertsOf P := Finset.mem_biUnion.mpr ⟨{a, b}, hfP, by rw [hpair]; simp⟩
    have hxu2 : x ≠ u2 := fun h => hxP (h ▸ hu2P)
    have hyu1 : y ≠ u1 := fun h => hyP (h ▸ hu1P)
    have hdisj12 : Disjoint ({x, u1} : Finset V) ({y, u2} : Finset V) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
      · exact hxy rfl
      · exact hxu2 rfl
      · exact hyu1 rfl
      · exact hu12 rfl
    have hdisj_er : ∀ e ∈ P.erase ({a, b} : Finset V),
        Disjoint ({x, u1} : Finset V) e ∧ Disjoint ({y, u2} : Finset V) e := by
      intro e he
      have hene : e ≠ {a, b} := (Finset.mem_erase.mp he).1
      have heP : e ∈ P := (Finset.mem_erase.mp he).2
      have hdisjf : Disjoint ({a, b} : Finset V) e := hPmatch {a, b} hfP e heP hene.symm
      constructor <;> rw [Finset.disjoint_left] <;> intro v hv1 hv2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
        rcases hv1 with rfl | rfl
        · exact hxP (Finset.mem_biUnion.mpr ⟨e, heP, hv2⟩)
        · exact Finset.disjoint_left.mp hdisjf (by rw [hpair]; simp) hv2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
        rcases hv1 with rfl | rfl
        · exact hyP (Finset.mem_biUnion.mpr ⟨e, heP, hv2⟩)
        · exact Finset.disjoint_left.mp hdisjf (by rw [hpair]; simp) hv2
    let P' := insert ({x, u1} : Finset V) (insert ({y, u2} : Finset V) (P.erase {a, b}))
    have hP'Ms : P' ∈ Ms := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
      · exact Finset.insert_subset he1G (Finset.insert_subset he2G (Finset.Subset.trans (Finset.erase_subset _ _) hPG))
      · intro e1 he1 e2 he2 hne
        simp only [P', Finset.mem_insert] at he1 he2
        rcases he1 with rfl | rfl | he1 <;> rcases he2 with rfl | rfl | he2
        · exact absurd rfl hne
        · exact hdisj12
        · exact (hdisj_er e2 he2).1
        · exact hdisj12.symm
        · exact absurd rfl hne
        · exact (hdisj_er e2 he2).2
        · exact (hdisj_er e1 he1).1.symm
        · exact (hdisj_er e1 he1).2.symm
        · exact hPmatch e1 (Finset.mem_of_mem_erase he1) e2 (Finset.mem_of_mem_erase he2) hne
      · intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
        simp only [P', Finset.mem_insert] at he
        rcases he with rfl | rfl | he
        · simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with rfl | rfl <;> assumption
        · simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with rfl | rfl <;> assumption
        · exact hPsub (Finset.mem_biUnion.mpr ⟨e, Finset.mem_of_mem_erase he, hve⟩)
    have hnot1 : ({x, u1} : Finset V) ∉ insert ({y, u2} : Finset V) (P.erase {a, b}) := by
      intro hm
      rcases Finset.mem_insert.mp hm with heq | hm'
      · exact Finset.disjoint_left.mp hdisj12 (Finset.mem_insert_self x _) (heq ▸ Finset.mem_insert_self x _)
      · exact hxP (Finset.mem_biUnion.mpr ⟨{x, u1}, Finset.mem_of_mem_erase hm', Finset.mem_insert_self x _⟩)
    have hnot2 : ({y, u2} : Finset V) ∉ P.erase {a, b} := by
      intro hm
      exact hyP (Finset.mem_biUnion.mpr ⟨{y, u2}, Finset.mem_of_mem_erase hm, Finset.mem_insert_self y _⟩)
    have hle := hPmax P' hP'Ms
    rw [Finset.card_insert_of_not_mem hnot1, Finset.card_insert_of_not_mem hnot2,
        Finset.card_erase_of_mem hfP] at hle
    have hPpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨{a, b}, hfP⟩
    omega
  rcases hcross with ⟨haN, hbM⟩ | ⟨hbN, haM⟩
  · exact haug a b hab rfl haN hbM
  · exact haug b a hab.symm (Finset.pair_comm a b) hbN haM

/-- Explicit `n`-edge-colouring of `H = {e} ∪ G` when `e` is the unique edge of size `≥ 3`
(so all other edges lie in `graphPart H` and have at most 1 vertex in `e`), and `n ≥ 4`. -/
private lemma proper_coloring_single_big_edge
    {V : Type} [Fintype V] [DecidableEq V]
    {n : ℕ} (hn_card : Fintype.card V = n) (hn4 : 4 ≤ n)
    {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    {e : Finset V} (he : e ∈ H)
    (honly : ∀ f ∈ H, f ≠ e → f.card = 2)
    (he_even_of_odd : Odd n → Even e.card) :
    HasProperEdgeColoring H n := by
  classical
  have hnot_sub_e : ∀ f ∈ H, f ≠ e → ¬ (f ⊆ e) := by
    intro f hf hne hsub
    have hf2 : f.card = 2 := honly f hf hne
    have hinter : f ∩ e = f := Finset.inter_eq_left.mpr hsub
    have hle : (f ∩ e).card ≤ 1 := hlin hf he hne
    rw [hinter] at hle
    omega
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
  · -- Case n = 2m is even: K_n has a (n-1)-edge-colouring, and e gets colour n-1
    have hn1_odd : Odd (n - 1) := ⟨m - 1, by omega⟩
    haveI : NeZero (n - 1) := ⟨by omega⟩
    have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let v0 : V := Classical.arbitrary V
    have hcard_er : Fintype.card {v : V // v ≠ v0} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn_card]
    let π : {v : V // v ≠ v0} ≃ ZMod (n - 1) :=
      Fintype.equivOfCardEq (by rw [hcard_er, ZMod.card])
    have htwo_unit : ∀ x y : ZMod (n - 1), 2 * x = 2 * y → x = y := by
      intro x y h
      have hcop : Nat.Coprime 2 (n - 1) := by
        rw [Nat.coprime_two_left]
        exact hn1_odd
      have hinv : IsUnit (2 : ZMod (n - 1)) := (ZMod.isUnit_iff_coprime 2 (n - 1)).mpr hcop
      exact hinv.mul_left_cancel h
    let fval : V → ZMod (n - 1) := fun v => if hv : v = v0 then 0 else π ⟨v, hv⟩
    let pairColor : Finset V → ZMod (n - 1) := fun f =>
      if v0 ∈ f then 2 * ∑ v ∈ f, fval v else ∑ v ∈ f, fval v
    have hpairColor_eq : ∀ (a b : V) (hab : a ≠ b),
        pairColor {a, b} =
          if ha : a = v0 then 2 * π ⟨b, fun hb => hab (ha.trans hb.symm)⟩
          else if hb : b = v0 then 2 * π ⟨a, ha⟩
          else π ⟨a, ha⟩ + π ⟨b, hb⟩ := by
      intro a b hab
      simp only [pairColor, Finset.sum_pair hab, fval, Finset.mem_insert, Finset.mem_singleton]
      by_cases ha : a = v0
      · subst ha
        have hb : b ≠ v0 := hab.symm
        simp [hb]
      · by_cases hb : b = v0
        · subst hb
          simp [ha]
        · have hne1 : v0 ≠ a := fun h => ha h.symm
          have hne2 : v0 ≠ b := fun h => hb h.symm
          simp [ha, hb, hne1, hne2]
    let toFinN : ZMod (n - 1) → Fin n := fun z =>
      ⟨z.val, lt_trans (ZMod.val_lt z) (by omega)⟩
    have htoFinN_inj : Function.Injective toFinN := by
      intro z1 z2 h
      have hv : z1.val = z2.val := congrArg Fin.val h
      exact (ZMod.val_injective (n - 1)) hv
    let col : {f : Finset V // f ∈ H} → Fin n := fun f =>
      if f.1 = e then ⟨n - 1, by omega⟩ else toFinN (pairColor f.1)
    refine ⟨col, ?_⟩
    intro f1 f2 hne hinter
    have hne1 : f1.1 ≠ f2.1 := fun h => hne (Subtype.ext h)
    by_cases hf1e : f1.1 = e
    · have hf2e : f2.1 ≠ e := fun h => hne1 (hf1e.trans h.symm)
      simp only [col, if_pos hf1e, if_neg hf2e]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [toFinN] at hval
      have hlt := ZMod.val_lt (pairColor f2.1)
      omega
    · by_cases hf2e : f2.1 = e
      · simp only [col, if_neg hf1e, if_pos hf2e]
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only [toFinN] at hval
        have hlt := ZMod.val_lt (pairColor f1.1)
        omega
      · simp only [col, if_neg hf1e, if_neg hf2e]
        intro heq
        have hpeq : pairColor f1.1 = pairColor f2.1 := htoFinN_inj heq
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hinter
        have hx1 : x ∈ f1.1 := (Finset.mem_inter.mp hx).1
        have hx2 : x ∈ f2.1 := (Finset.mem_inter.mp hx).2
        have h1card : f1.1.card = 2 := honly f1.1 f1.2 hf1e
        have h2card : f2.1.card = 2 := honly f2.1 f2.2 hf2e
        have h1er : (f1.1.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx1, h1card]
        have h2er : (f2.1.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx2, h2card]
        obtain ⟨y1, hy1⟩ := Finset.card_eq_one.mp h1er
        obtain ⟨y2, hy2⟩ := Finset.card_eq_one.mp h2er
        have hxy1 : x ≠ y1 := by
          have : y1 ∈ f1.1.erase x := by rw [hy1]; simp
          exact (Finset.mem_erase.mp this).1.symm
        have hxy2 : x ≠ y2 := by
          have : y2 ∈ f2.1.erase x := by rw [hy2]; simp
          exact (Finset.mem_erase.mp this).1.symm
        have hf1_eq : f1.1 = {x, y1} := by rw [← Finset.insert_erase hx1, hy1]
        have hf2_eq : f2.1 = {x, y2} := by rw [← Finset.insert_erase hx2, hy2]
        have hy12 : y1 ≠ y2 := fun h => hne1 (by rw [hf1_eq, hf2_eq, h])
        rw [hf1_eq, hf2_eq, hpairColor_eq x y1 hxy1, hpairColor_eq x y2 hxy2] at hpeq
        by_cases hxv0 : x = v0
        · subst hxv0
          simp only [dif_pos rfl] at hpeq
          have := htwo_unit _ _ hpeq
          have := π.injective this
          exact hy12 (congrArg Subtype.val this)
        · simp only [dif_neg hxv0] at hpeq
          by_cases hy1v0 : y1 = v0
          · by_cases hy2v0 : y2 = v0
            · exact hy12 (hy1v0.trans hy2v0.symm)
            · simp only [dif_pos hy1v0, dif_neg hy2v0] at hpeq
              have hsub : π ⟨x, hxv0⟩ = π ⟨y2, hy2v0⟩ := by
                have : π ⟨x, hxv0⟩ + π ⟨x, hxv0⟩ = π ⟨x, hxv0⟩ + π ⟨y2, hy2v0⟩ := by
                  simpa [two_mul] using hpeq
                exact add_left_cancel this
              exact hxy2 (congrArg Subtype.val (π.injective hsub))
          · by_cases hy2v0 : y2 = v0
            · simp only [dif_neg hy1v0, dif_pos hy2v0] at hpeq
              have hsub : π ⟨y1, hy1v0⟩ = π ⟨x, hxv0⟩ := by
                have : π ⟨x, hxv0⟩ + π ⟨y1, hy1v0⟩ = π ⟨x, hxv0⟩ + π ⟨x, hxv0⟩ := by
                  simpa [two_mul] using hpeq
                exact add_left_cancel this
              exact hxy1 (congrArg Subtype.val (π.injective hsub)).symm
            · simp only [dif_neg hy1v0, dif_neg hy2v0] at hpeq
              have := add_left_cancel hpeq
              exact hy12 (congrArg Subtype.val (π.injective this))
  · -- Case n is odd and e.card is even
    haveI : NeZero n := ⟨by omega⟩
    obtain ⟨t, ht⟩ := he_even_of_odd hodd
    obtain ⟨m, hm⟩ := hodd
    have ht_le : t ≤ m := by
      have : e.card ≤ n := by rw [← hn_card]; exact Finset.card_le_univ e
      omega
    let posSet : Finset (ZMod n) := (Finset.Icc 1 t).image (fun i : ℕ => (i : ZMod n))
    let negSet : Finset (ZMod n) := (Finset.Icc 1 t).image (fun i : ℕ => -(i : ZMod n))
    let S : Finset (ZMod n) := posSet ∪ negSet
    have hinj_pos : Set.InjOn (fun i : ℕ => (i : ZMod n)) (Finset.Icc 1 t : Set ℕ) := by
      intro i hi j hj hij
      dsimp only at hij
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
      have h1 : (i : ZMod n).val = i := ZMod.val_natCast_of_lt (by omega)
      have h2 : (j : ZMod n).val = j := ZMod.val_natCast_of_lt (by omega)
      have hv := congrArg ZMod.val hij
      rw [h1, h2] at hv
      exact hv
    have hinj_neg : Set.InjOn (fun i : ℕ => -(i : ZMod n)) (Finset.Icc 1 t : Set ℕ) := by
      intro i hi j hj hij
      exact hinj_pos hi hj (neg_injective hij)
    have hdisj_pn : Disjoint posSet negSet := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨j, hj, hij⟩
      simp only [Finset.mem_Icc] at hi hj
      have hsum : ((i + j : ℕ) : ZMod n) = 0 := by
        push_cast
        linear_combination -hij
      have hval : ((i + j : ℕ) : ZMod n).val = i + j := ZMod.val_natCast_of_lt (by omega)
      have h0 : ((i + j : ℕ) : ZMod n).val = 0 := by rw [hsum]; simp
      omega
    have hS_card : S.card = e.card := by
      rw [Finset.card_union_of_disjoint hdisj_pn,
          Finset.card_image_of_injOn hinj_pos,
          Finset.card_image_of_injOn hinj_neg,
          Nat.card_Icc]
      omega
    have hS_neg : ∀ z ∈ S, -z ∈ S := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      · rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
        rw [neg_neg]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    have hcard_e : Fintype.card {v : V // v ∈ e} = Fintype.card {z : ZMod n // z ∈ S} := by
      rw [Fintype.card_coe, Fintype.card_coe, hS_card]
    have hcard_ce : Fintype.card {v : V // v ∉ e} = Fintype.card {z : ZMod n // z ∉ S} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hn_card, ZMod.card,
          Fintype.card_coe, Fintype.card_coe, hS_card]
    let π1 : {v : V // v ∈ e} ≃ {z : ZMod n // z ∈ S} := Fintype.equivOfCardEq hcard_e
    let π2 : {v : V // v ∉ e} ≃ {z : ZMod n // z ∉ S} := Fintype.equivOfCardEq hcard_ce
    let π : V ≃ ZMod n :=
      (Equiv.sumCompl (· ∈ e)).symm.trans ((Equiv.sumCongr π1 π2).trans (Equiv.sumCompl (· ∈ S)))
    have hπ_mem : ∀ v : V, π v ∈ S ↔ v ∈ e := by
      intro v
      by_cases hv : v ∈ e
      · have hsymm : (Equiv.sumCompl (· ∈ e)).symm v = Sum.inl ⟨v, hv⟩ :=
          (Equiv.symm_apply_eq _).mpr rfl
        have hπv : π v = (π1 ⟨v, hv⟩).1 := by
          simp only [π, Equiv.trans_apply, hsymm, Equiv.sumCongr_apply, Sum.map_inl,
            Equiv.sumCompl_apply_inl]
        rw [hπv]
        exact ⟨fun _ => hv, fun _ => (π1 ⟨v, hv⟩).2⟩
      · have hsymm : (Equiv.sumCompl (· ∈ e)).symm v = Sum.inr ⟨v, hv⟩ :=
          (Equiv.symm_apply_eq _).mpr rfl
        have hπv : π v = (π2 ⟨v, hv⟩).1 := by
          simp only [π, Equiv.trans_apply, hsymm, Equiv.sumCongr_apply, Sum.map_inr,
            Equiv.sumCompl_apply_inr]
        rw [hπv]
        exact ⟨fun h => absurd h (π2 ⟨v, hv⟩).2, fun h => absurd h hv⟩
    let pairSum : Finset V → ZMod n := fun f => ∑ v ∈ f, π v
    have hpairSum_eq : ∀ a b : V, a ≠ b → pairSum {a, b} = π a + π b :=
      fun a b hab => Finset.sum_pair hab
    let toFinN : ZMod n → Fin n := fun z => ⟨z.val, ZMod.val_lt z⟩
    have htoFinN_inj : Function.Injective toFinN := by
      intro z1 z2 h
      exact (ZMod.val_injective n) (congrArg Fin.val h)
    let col : {f : Finset V // f ∈ H} → Fin n := fun f =>
      if f.1 = e then toFinN 0 else toFinN (pairSum f.1)
    refine ⟨col, ?_⟩
    intro f1 f2 hne hinter
    have hne1 : f1.1 ≠ f2.1 := fun h => hne (Subtype.ext h)
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hinter
    have hx1 : x ∈ f1.1 := (Finset.mem_inter.mp hx).1
    have hx2 : x ∈ f2.1 := (Finset.mem_inter.mp hx).2
    by_cases hf1e : f1.1 = e
    · have hf2e : f2.1 ≠ e := fun h => hne1 (hf1e.trans h.symm)
      simp only [col, if_pos hf1e, if_neg hf2e]
      intro heq
      have h0 : 0 = pairSum f2.1 := htoFinN_inj heq
      have h2card : f2.1.card = 2 := honly f2.1 f2.2 hf2e
      have h2er : (f2.1.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx2, h2card]
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h2er
      have hxy : x ≠ y := by
        have : y ∈ f2.1.erase x := by rw [hy]; simp
        exact (Finset.mem_erase.mp this).1.symm
      have hf2_eq : f2.1 = {x, y} := by rw [← Finset.insert_erase hx2, hy]
      rw [hf2_eq, hpairSum_eq x y hxy] at h0
      have hπy : π y = -(π x) := eq_neg_of_add_eq_zero_right h0.symm
      have hxS : π x ∈ S := (hπ_mem x).mpr (hf1e ▸ hx1)
      have hyS : π y ∈ S := hπy ▸ hS_neg (π x) hxS
      have hye : y ∈ e := (hπ_mem y).mp hyS
      have hsub : f2.1 ⊆ e := by
        rw [hf2_eq]
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hf1e ▸ hx1
        · exact hye
      exact hnot_sub_e f2.1 f2.2 hf2e hsub
    · by_cases hf2e : f2.1 = e
      · simp only [col, if_neg hf1e, if_pos hf2e]
        intro heq
        have h0 : pairSum f1.1 = 0 := htoFinN_inj heq
        have h1card : f1.1.card = 2 := honly f1.1 f1.2 hf1e
        have h1er : (f1.1.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx1, h1card]
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1er
        have hxy : x ≠ y := by
          have : y ∈ f1.1.erase x := by rw [hy]; simp
          exact (Finset.mem_erase.mp this).1.symm
        have hf1_eq : f1.1 = {x, y} := by rw [← Finset.insert_erase hx1, hy]
        rw [hf1_eq, hpairSum_eq x y hxy] at h0
        have hπy : π y = -(π x) := eq_neg_of_add_eq_zero_right h0
        have hxS : π x ∈ S := (hπ_mem x).mpr (hf2e ▸ hx2)
        have hyS : π y ∈ S := hπy ▸ hS_neg (π x) hxS
        have hye : y ∈ e := (hπ_mem y).mp hyS
        have hsub : f1.1 ⊆ e := by
          rw [hf1_eq]
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact hf2e ▸ hx2
          · exact hye
        exact hnot_sub_e f1.1 f1.2 hf1e hsub
      · simp only [col, if_neg hf1e, if_neg hf2e]
        intro heq
        have hpeq : pairSum f1.1 = pairSum f2.1 := htoFinN_inj heq
        have h1card : f1.1.card = 2 := honly f1.1 f1.2 hf1e
        have h2card : f2.1.card = 2 := honly f2.1 f2.2 hf2e
        have h1er : (f1.1.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx1, h1card]
        have h2er : (f2.1.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx2, h2card]
        obtain ⟨y1, hy1⟩ := Finset.card_eq_one.mp h1er
        obtain ⟨y2, hy2⟩ := Finset.card_eq_one.mp h2er
        have hxy1 : x ≠ y1 := by
          have : y1 ∈ f1.1.erase x := by rw [hy1]; simp
          exact (Finset.mem_erase.mp this).1.symm
        have hxy2 : x ≠ y2 := by
          have : y2 ∈ f2.1.erase x := by rw [hy2]; simp
          exact (Finset.mem_erase.mp this).1.symm
        have hf1_eq : f1.1 = {x, y1} := by rw [← Finset.insert_erase hx1, hy1]
        have hf2_eq : f2.1 = {x, y2} := by rw [← Finset.insert_erase hx2, hy2]
        rw [hf1_eq, hf2_eq, hpairSum_eq x y1 hxy1, hpairSum_eq x y2 hxy2] at hpeq
        have hy12 : y1 = y2 := π.injective (add_left_cancel hpeq)
        exact hne1 (by rw [hf1_eq, hf2_eq, hy12])

/-- Helper: extending a matching `P ⊆ graphPart H` disjoint from `e` by inserting `e`. -/
private lemma insert_e_matching
    {V : Type} [DecidableEq V]
    {G : Finset (Finset V)} {e : Finset V}
    {P : Finset (Finset V)} (hPmatch : IsMatching P) (hPG : P ⊆ G)
    (hdisj_e : Disjoint e (vertsOf P)) :
    IsMatching (insert e P) ∧ e ∈ insert e P ∧ (insert e P) \ {e} ⊆ G ∧
    vertsOf P ⊆ vertsOf (insert e P) := by
  refine ⟨?_, Finset.mem_insert_self e P, ?_, ?_⟩
  · intro f1 hf1 f2 hf2 hne
    rcases Finset.mem_insert.mp hf1 with h1 | hf1 <;>
      rcases Finset.mem_insert.mp hf2 with h2 | hf2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1]
      exact hdisj_e.mono_right (Finset.subset_biUnion_of_mem id hf2)
    · rw [h2]
      exact (hdisj_e.mono_right (Finset.subset_biUnion_of_mem id hf1)).symm
    · exact hPmatch f1 hf1 f2 hf2 hne
  · intro f hf
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with ⟨rfl | hfP, hne⟩
    · exact absurd rfl hne
    · exact hPG hfP
  · intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨f, hfP, hvf⟩
    exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_insert_of_mem hfP, hvf⟩

theorem lemma713 : Lemma713Statement := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  intro β hβ_pos _
  refine ⟨Nat.ceil (16 / β) + 4, by omega, ?_⟩
  intro n hn V _ _ hn_card H hlin hge2 e he he_sz
  have hn4 : 4 ≤ n := by omega
  have he4 : 4 ≤ e.card := by
    have hceil : 16 / β ≤ (n : ℝ) := by
      have h1 : (Nat.ceil (16 / β) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (16 / β) ≤ n)
      exact le_trans (Nat.le_ceil _) h1
    have h16 : (4 : ℝ) ≤ β * (n : ℝ) / 4 := by
      have hmul : 16 ≤ β * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hceil hβ_pos.le
        rwa [mul_div_cancel₀ _ hβ_pos.ne'] at this
      linarith
    have : (4 : ℝ) ≤ (e.card : ℝ) := le_trans h16 he_sz
    exact_mod_cast this
  let G := graphPart H
  let U1 := degEqVerts H (n - 1)
  let U2 := degEqVerts H (n - 2)
  have hG2 : ∀ f ∈ G, f.card = 2 := fun f hf => (Finset.mem_filter.mp hf).2
  have hU1_props : ∀ u ∈ U1, (∀ f ∈ H, u ∈ f → f.card = 2) ∧
      (∀ v : V, v ≠ u → ({u, v} : Finset V) ∈ G) := by
    intro u hu
    have hdeg : finsetDeg H u = Fintype.card V - 1 := by
      rw [hn_card]; exact (Finset.mem_filter.mp hu).2
    exact deg_sub_one_props hlin hge2 hdeg
  have hU2_props : ∀ u ∈ U2, (∀ f ∈ H, 4 ≤ f.card → u ∉ f) ∧
      (∀ W : Finset V, u ∈ W →
        W.card - 3 ≤ (W.filter (fun v => v ≠ u ∧ ({u, v} : Finset V) ∈ G)).card) := by
    intro u hu
    have hdeg : finsetDeg H u = Fintype.card V - 2 := by
      rw [hn_card]; exact (Finset.mem_filter.mp hu).2
    exact deg_sub_two_props hlin hge2 hdeg
  have hU1_disj_e : Disjoint e U1 := by
    rw [Finset.disjoint_left]
    intro u hue hu1
    have := (hU1_props u hu1).1 e he hue
    omega
  have hU2_disj_e : Disjoint e U2 := by
    rw [Finset.disjoint_left]
    intro u hue hu2
    exact (hU2_props u hu2).1 e he he4 hue
  have hU1_pm : ∀ A : Finset V, A ⊆ U1 → Even A.card →
      ∃ P : Finset (Finset V), IsMatching P ∧ P ⊆ G ∧ vertsOf P = A := by
    intro A hAU1 hAeven
    apply exists_perfect_matching_of_min_deg G hG2 A hAeven
    intro v hvA
    have heq : A.filter (fun u => u ≠ v ∧ ({v, u} : Finset V) ∈ G) = A.erase v := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨huA, huv, _⟩; exact ⟨huv, huA⟩
      · rintro ⟨huv, huA⟩
        exact ⟨huA, huv, (hU1_props v (hAU1 hvA)).2 u huv⟩
    rw [heq, Finset.card_erase_of_mem hvA]
    have : 1 ≤ A.card := Finset.card_pos.mpr ⟨v, hvA⟩
    omega
  by_cases hU2_empty : U2 = ∅
  · rcases Nat.even_or_odd U1.card with hU1_even | hU1_odd
    · obtain ⟨P, hPmatch, hPG, hPverts⟩ := hU1_pm U1 Finset.Subset.rfl hU1_even
      have hins := insert_e_matching hPmatch hPG (hPverts ▸ hU1_disj_e)
      refine Or.inl ⟨insert e P, hins.1, hins.2.1, hins.2.2.1, ?_, ?_⟩
      · show U1 ⊆ vertsOf (insert e P)
        exact hPverts ▸ hins.2.2.2
      · change (U2 \ vertsOf (insert e P)).card ≤ 5
        simp [hU2_empty]
    · let X := Finset.univ \ (e ∪ U1)
      by_cases hX_ne : X.Nonempty
      · obtain ⟨x, hxX⟩ := hX_ne
        have hx_ne : x ∉ e := fun h => (Finset.mem_sdiff.mp hxX).2 (Finset.mem_union_left _ h)
        have hx_nU1 : x ∉ U1 := fun h => (Finset.mem_sdiff.mp hxX).2 (Finset.mem_union_right _ h)
        have hU1_ne : U1.Nonempty := Finset.card_pos.mp (by rcases hU1_odd with ⟨k, hk⟩; omega)
        obtain ⟨u, huU1⟩ := hU1_ne
        have hux : u ≠ x := fun h => hx_nU1 (h ▸ huU1)
        have heux : ({u, x} : Finset V) ∈ G := (hU1_props u huU1).2 x hux.symm
        have her_even : Even (U1.erase u).card := by
          rw [Finset.card_erase_of_mem huU1]
          rcases hU1_odd with ⟨k, hk⟩
          exact ⟨k, by omega⟩
        obtain ⟨P, hPmatch, hPG, hPverts⟩ := hU1_pm (U1.erase u) (Finset.erase_subset _ _) her_even
        let P1 := insert ({u, x} : Finset V) P
        have hdisj_ux_P : Disjoint ({u, x} : Finset V) (vertsOf P) := by
          rw [hPverts, Finset.disjoint_left]
          intro v hv1 hv2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
          rcases hv1 with rfl | rfl
          · exact (Finset.mem_erase.mp hv2).1 rfl
          · exact hx_nU1 (Finset.mem_of_mem_erase hv2)
        have hP1match : IsMatching P1 := by
          intro f1 hf1 f2 hf2 hne
          rcases Finset.mem_insert.mp hf1 with h1 | hf1 <;>
            rcases Finset.mem_insert.mp hf2 with h2 | hf2
          · exact absurd (h1.trans h2.symm) hne
          · rw [h1]
            exact hdisj_ux_P.mono_right (Finset.subset_biUnion_of_mem id hf2)
          · rw [h2]
            exact (hdisj_ux_P.mono_right (Finset.subset_biUnion_of_mem id hf1)).symm
          · exact hPmatch f1 hf1 f2 hf2 hne
        have hP1G : P1 ⊆ G := Finset.insert_subset heux hPG
        have hP1verts : vertsOf P1 = insert x U1 := by
          ext v
          simp only [vertsOf, P1, Finset.biUnion_insert, id_eq, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton]
          rw [show P.biUnion id = U1.erase u from hPverts]
          simp only [Finset.mem_erase]
          constructor
          · rintro ((rfl | rfl) | ⟨_, hv⟩)
            · exact Or.inr huU1
            · exact Or.inl rfl
            · exact Or.inr hv
          · rintro (rfl | hv)
            · exact Or.inl (Or.inr rfl)
            · by_cases hvu : v = u
              · exact Or.inl (Or.inl hvu)
              · exact Or.inr ⟨hvu, hv⟩
        have hdisj_e_P1 : Disjoint e (vertsOf P1) := by
          rw [hP1verts, Finset.disjoint_insert_right]
          exact ⟨hx_ne, hU1_disj_e⟩
        have hins := insert_e_matching hP1match hP1G hdisj_e_P1
        refine Or.inl ⟨insert e P1, hins.1, hins.2.1, hins.2.2.1, ?_, ?_⟩
        · intro v hv
          exact hins.2.2.2 (by rw [hP1verts]; exact Finset.mem_insert_of_mem hv)
        · change (U2 \ vertsOf (insert e P1)).card ≤ 5
          simp [hU2_empty]
      · have hX_empty : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX_ne
        have hV_eq : e ∪ U1 = Finset.univ := by
          ext v
          simp only [Finset.mem_univ, iff_true]
          by_contra hnot
          have : v ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩
          rw [hX_empty] at this
          exact Finset.not_mem_empty v this
        have honly : ∀ f ∈ H, f ≠ e → f.card = 2 := by
          intro f hf hne
          by_cases hU1_meet : ∃ u ∈ U1, u ∈ f
          · rcases hU1_meet with ⟨u, huU1, huf⟩
            exact (hU1_props u huU1).1 f hf huf
          · push_neg at hU1_meet
            have hsub : f ⊆ e := by
              intro v hvf
              have hv : v ∈ e ∪ U1 := hV_eq.symm ▸ Finset.mem_univ v
              rcases Finset.mem_union.mp hv with hve | hvU1
              · exact hve
              · exact absurd hvf (hU1_meet v hvU1)
            have hinter : f ∩ e = f := Finset.inter_eq_left.mpr hsub
            have hle : (f ∩ e).card ≤ 1 := hlin hf he hne
            have h2 : 2 ≤ f.card := hge2 f hf
            rw [hinter] at hle
            omega
        have he_even : Odd n → Even e.card := by
          intro hodd
          have hcard_sum : e.card + U1.card = n := by
            rw [← Finset.card_union_of_disjoint hU1_disj_e, hV_eq, Finset.card_univ, hn_card]
          rcases hodd with ⟨a, ha⟩
          rcases hU1_odd with ⟨b, hb⟩
          exact ⟨a - b, by omega⟩
        exact Or.inr (proper_coloring_single_big_edge hn_card hn4 hlin he honly he_even)
  · have hU2_ne : U2.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU2_empty
    let W0 := U1 ∪ U2
    have hU12_disj : Disjoint U1 U2 := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 := (Finset.mem_filter.mp hv1).2
      have h2 := (Finset.mem_filter.mp hv2).2
      omega
    by_cases hW0_small : W0.card ≤ 5
    · have hU2_le5 : U2.card ≤ 5 := le_trans (Finset.card_le_card Finset.subset_union_right) hW0_small
      rcases Nat.even_or_odd U1.card with hU1_even | hU1_odd
      · obtain ⟨P, hPmatch, hPG, hPverts⟩ := hU1_pm U1 Finset.Subset.rfl hU1_even
        have hins := insert_e_matching hPmatch hPG (hPverts ▸ hU1_disj_e)
        refine Or.inl ⟨insert e P, hins.1, hins.2.1, hins.2.2.1, ?_, ?_⟩
        · show U1 ⊆ vertsOf (insert e P)
          exact hPverts ▸ hins.2.2.2
        · exact le_trans (Finset.card_le_card Finset.sdiff_subset) hU2_le5
      · obtain ⟨u2, hu2⟩ := hU2_ne
        have hU1_ne : U1.Nonempty := Finset.card_pos.mp (by rcases hU1_odd with ⟨k, hk⟩; omega)
        obtain ⟨u1, hu1⟩ := hU1_ne
        have hu2_nU1 : u2 ∉ U1 := Finset.disjoint_right.mp hU12_disj hu2
        have hu2_ne : u2 ∉ e := Finset.disjoint_right.mp hU2_disj_e hu2
        have hu12 : u1 ≠ u2 := fun h => hu2_nU1 (h ▸ hu1)
        have he12 : ({u1, u2} : Finset V) ∈ G := (hU1_props u1 hu1).2 u2 hu12.symm
        have her_even : Even (U1.erase u1).card := by
          rw [Finset.card_erase_of_mem hu1]
          rcases hU1_odd with ⟨k, hk⟩
          exact ⟨k, by omega⟩
        obtain ⟨P, hPmatch, hPG, hPverts⟩ := hU1_pm (U1.erase u1) (Finset.erase_subset _ _) her_even
        let P1 := insert ({u1, u2} : Finset V) P
        have hdisj_12_P : Disjoint ({u1, u2} : Finset V) (vertsOf P) := by
          rw [hPverts, Finset.disjoint_left]
          intro v hv1 hv2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
          rcases hv1 with rfl | rfl
          · exact (Finset.mem_erase.mp hv2).1 rfl
          · exact hu2_nU1 (Finset.mem_of_mem_erase hv2)
        have hP1match : IsMatching P1 := by
          intro f1 hf1 f2 hf2 hne
          rcases Finset.mem_insert.mp hf1 with h1 | hf1 <;>
            rcases Finset.mem_insert.mp hf2 with h2 | hf2
          · exact absurd (h1.trans h2.symm) hne
          · rw [h1]
            exact hdisj_12_P.mono_right (Finset.subset_biUnion_of_mem id hf2)
          · rw [h2]
            exact (hdisj_12_P.mono_right (Finset.subset_biUnion_of_mem id hf1)).symm
          · exact hPmatch f1 hf1 f2 hf2 hne
        have hP1G : P1 ⊆ G := Finset.insert_subset he12 hPG
        have hP1verts : vertsOf P1 = insert u2 U1 := by
          ext v
          simp only [vertsOf, P1, Finset.biUnion_insert, id_eq, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton]
          rw [show P.biUnion id = U1.erase u1 from hPverts]
          simp only [Finset.mem_erase]
          constructor
          · rintro ((rfl | rfl) | ⟨_, hv⟩)
            · exact Or.inr hu1
            · exact Or.inl rfl
            · exact Or.inr hv
          · rintro (rfl | hv)
            · exact Or.inl (Or.inr rfl)
            · by_cases hvu : v = u1
              · exact Or.inl (Or.inl hvu)
              · exact Or.inr ⟨hvu, hv⟩
        have hdisj_e_P1 : Disjoint e (vertsOf P1) := by
          rw [hP1verts, Finset.disjoint_insert_right]
          exact ⟨hu2_ne, hU1_disj_e⟩
        have hins := insert_e_matching hP1match hP1G hdisj_e_P1
        refine Or.inl ⟨insert e P1, hins.1, hins.2.1, hins.2.2.1, ?_, ?_⟩
        · intro v hv
          exact hins.2.2.2 (by rw [hP1verts]; exact Finset.mem_insert_of_mem hv)
        · exact le_trans (Finset.card_le_card Finset.sdiff_subset) hU2_le5
    · obtain ⟨u0, hu0⟩ := hU2_ne
      have hu0W0 : u0 ∈ W0 := Finset.mem_union_right _ hu0
      let W : Finset V := if Even W0.card then W0 else W0.erase u0
      have hW_sub : W ⊆ W0 := by
        dsimp only [W]
        split_ifs
        · exact Finset.Subset.rfl
        · exact Finset.erase_subset _ _
      have hW_even : Even W.card := by
        dsimp only [W]
        split_ifs with hev
        · exact hev
        · rw [Finset.card_erase_of_mem hu0W0]
          rcases Nat.even_or_odd W0.card with h | ⟨k, hk⟩
          · exact absurd h hev
          · exact ⟨k, by omega⟩
      have hW_ge6 : 6 ≤ W.card := by
        dsimp only [W]
        split_ifs with hev
        · omega
        · rw [Finset.card_erase_of_mem hu0W0]
          rcases Nat.even_or_odd W0.card with h | ⟨k, hk⟩
          · exact absurd h hev
          · omega
      have hW_deg : ∀ v ∈ W, W.card / 2 ≤ (W.filter (fun u => u ≠ v ∧ ({v, u} : Finset V) ∈ G)).card := by
        intro v hvW
        have hvW0 : v ∈ W0 := hW_sub hvW
        rcases Finset.mem_union.mp hvW0 with hv1 | hv2
        · have heq : W.filter (fun u => u ≠ v ∧ ({v, u} : Finset V) ∈ G) = W.erase v := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨huW, huv, _⟩; exact ⟨huv, huW⟩
            · rintro ⟨huv, huW⟩; exact ⟨huW, huv, (hU1_props v hv1).2 u huv⟩
          rw [heq, Finset.card_erase_of_mem hvW]
          omega
        · have hge := (hU2_props v hv2).2 W hvW
          omega
      obtain ⟨P, hPmatch, hPG, hPverts⟩ := exists_perfect_matching_of_min_deg G hG2 W hW_even hW_deg
      have hdisj_e_W : Disjoint e W :=
        (Finset.disjoint_union_right.mpr ⟨hU1_disj_e, hU2_disj_e⟩).mono_right hW_sub
      have hins := insert_e_matching hPmatch hPG (hPverts ▸ hdisj_e_W)
      refine Or.inl ⟨insert e P, hins.1, hins.2.1, hins.2.2.1, ?_, ?_⟩
      · intro v hv1
        have hvW : v ∈ W := by
          dsimp only [W]
          split_ifs
          · exact Finset.mem_union_left _ hv1
          · exact Finset.mem_erase.mpr
              ⟨fun h => (Finset.disjoint_right.mp hU12_disj hu0) (h ▸ hv1), Finset.mem_union_left _ hv1⟩
        exact hins.2.2.2 (hPverts.symm ▸ hvW)
      · have hsub_sdiff : U2 \ vertsOf (insert e P) ⊆ {u0} := by
          intro v hv
          rcases Finset.mem_sdiff.mp hv with ⟨hv2, hvnot⟩
          have hvnotW : v ∉ W := fun h => hvnot (hins.2.2.2 (hPverts.symm ▸ h))
          dsimp only [W] at hvnotW
          split_ifs at hvnotW
          · exact absurd (Finset.mem_union_right _ hv2) hvnotW
          · by_contra hne
            have hne' : v ≠ u0 := fun h => hne (Finset.mem_singleton.mpr h)
            exact hvnotW (Finset.mem_erase.mpr ⟨hne', Finset.mem_union_right _ hv2⟩)
        calc (U2 \ vertsOf (insert e P)).card
            ≤ ({u0} : Finset V).card := Finset.card_le_card hsub_sdiff
          _ = 1 := Finset.card_singleton u0
          _ ≤ 5 := by omega

end ErdosFaberLovasz.Impl.Ext11.Sec7.Lemma713
