import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Section 7: Lemma 7.7 — Absorption for pseudorandom matchings when `|U| ≤ n / 100`

Formalization of Lemma 7.7 from Kang–Kelly–Kühn–Methuku–Osthus (2023),
*A proof of the Erdős–Faber–Lovász conjecture*, arXiv:2101.04698v3, Section 7.2.

We extend the edge-disjoint pseudorandom matchings `N 0, ..., N (k - 1)` one by one using
pairwise disjoint edges from the absorber `R`, verifying Hall's marriage condition between
`U \ V(N i)` and `(V \ U) \ V(N i)` in the remaining absorber graph `R \ Used` via
typicality, pseudorandomness, and upper regularity of `R`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec7.Lemma77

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
      · exact (Finset.disjoint_left.mp hXY hp.1 (h ▸ hq.2.2)).elim
    have hp2q2 : p.2 = q.2 := by
      rcases hmem2 with h | h
      · exact (Finset.disjoint_left.mp hXY (h ▸ hq.1) hp.2.2).elim
      · exact h
    exact Sigma.ext hp1q1 (heq_of_eq hp2q2)

omit [Fintype V] in
private lemma matching_incident_card_le_one {E : Finset (Finset V)} (hE : IsMatching E) (u : V) :
    (E.filter (fun e => u ∈ e)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro e₁ he₁ e₂ he₂
  simp only [Finset.mem_filter] at he₁ he₂
  by_contra hne
  exact Finset.disjoint_left.mp (hE e₁ he₁.1 e₂ he₂.1 hne) he₁.2 he₂.2

private lemma biUnion_matching_nbrs_card_le {m : ℕ} (E : Fin m → Finset (Finset V))
    (hE : ∀ j, IsMatching (E j)) (u : V) :
    (nbrs (Finset.univ.biUnion E) u).card ≤ m := by
  have h1 : (nbrs (Finset.univ.biUnion E) u).card ≤
      ((Finset.univ.biUnion E).filter (fun e => u ∈ e)).card := by
    refine Finset.card_le_card_of_injOn (fun w => ({u, w} : Finset V)) ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨hw.2, by simp⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      have hmem : w₁ ∈ ({u, w₂} : Finset V) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact (hw₁.1 rfl).elim
      · rfl
  have h2 : ((Finset.univ.biUnion E).filter (fun e => u ∈ e)).card ≤
      ∑ j : Fin m, ((E j).filter (fun e => u ∈ e)).card := by
    have hsub : (Finset.univ.biUnion E).filter (fun e => u ∈ e) ⊆
        Finset.univ.biUnion (fun j => (E j).filter (fun e => u ∈ e)) := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at he ⊢
      rcases he.1 with ⟨j, hj⟩
      exact ⟨j, hj, he.2⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have h3 : ∑ j : Fin m, ((E j).filter (fun e => u ∈ e)).card ≤ m := by
    calc
      ∑ j : Fin m, ((E j).filter (fun e => u ∈ e)).card ≤ ∑ _j : Fin m, 1 :=
        Finset.sum_le_sum (fun j _ => matching_incident_card_le_one (hE j) u)
      _ = m := by simp
  omega

private lemma nbrs_sdiff_eq (R Used : Finset (Finset V)) (u : V) :
    nbrs (R \ Used) u = nbrs R u \ nbrs Used u := by
  ext w
  simp only [nbrs, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

end Helpers

/-- Lemma 7.7 of Kang–Kelly–Kühn–Methuku–Osthus (2023): absorption for pseudorandom
matchings when `|U| ≤ n / 100`. -/
theorem lemma77 : Lemma77Statement := by
  refine ⟨(1 : ℝ) / 100, by norm_num, by norm_num, ?_⟩
  intro ε hε0 hε1 ρ hρ0 hρ1
  refine ⟨ρ / 100, by positivity, by linarith, ?_⟩
  intro γ hγ0 hγ1
  refine ⟨ρ * γ / 100, by positivity, by nlinarith, ?_⟩
  intro κ hκ0 hκ1
  refine ⟨ρ * γ / 100, by positivity, by nlinarith, ?_⟩
  intro ξ hξ0 hξ1
  refine ⟨1, le_refl 1, ?_⟩
  intro n hn0 V _ _ hcard H _hHlin R hRG
  subst hcard
  intro U hUcard k hk N hNdisj hNabs
  set G : Finset (Finset V) := multiGraphPart H
  set G' : Finset (Finset V) := incidentSubgraph G U
  have hG2 : ∀ e ∈ G, e.card = 2 := fun e he => card_two_of_mem_multiGraphPart he
  have hG'2 : ∀ e ∈ G', e.card = 2 := fun e he => hG2 e (Finset.mem_filter.mp he).1
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  -- Inductive construction of pairwise disjoint absorber matchings `E_0, ..., E_{m-1}` in `R`.
  have hstep : ∀ (m : ℕ) (hmk : m ≤ k),
      ∃ E : Fin m → Finset (Finset V),
        (∀ j : Fin m, E j ⊆ R) ∧
        (∀ j : Fin m, IsMatching (E j)) ∧
        (∀ j : Fin m, Disjoint (vertsOf (E j)) (vertsOf (N ⟨j.1, lt_of_lt_of_le j.2 hmk⟩))) ∧
        (∀ j : Fin m, U \ vertsOf (N ⟨j.1, lt_of_lt_of_le j.2 hmk⟩) ⊆ vertsOf (E j)) ∧
        (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Disjoint (E j₁) (E j₂)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
        fun j => j.elim0, fun j => j.elim0⟩
    | succ m ih =>
      intro hmk
      obtain ⟨E, hER, hEmatch, hEdisjN, hEcov, hEpair⟩ := ih (Nat.le_of_succ_le hmk)
      let im : Fin k := ⟨m, hmk⟩
      have habs := hNabs im
      rcases habs with ⟨⟨Fam, hUFam, _hUnivFam, hRG', hTyp, hUpReg⟩, ⟨_hNleH, _hNdisjR⟩, hPseudo⟩
      let Used : Finset (Finset V) := Finset.univ.biUnion E
      let Rrem : Finset (Finset V) := R \ Used
      let A : Finset V := U \ vertsOf (N im)
      let B : Finset V := (Finset.univ \ U) \ vertsOf (N im)
      let t : V → Finset V := fun u => nbrs Rrem u ∩ B
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp only [A, B, Finset.mem_sdiff, Finset.mem_univ, true_and] at hxA hxB
        exact hxB.1 hxA.1
      -- Lower bound on `|t u|` for every `u ∈ U`
      have ht_lb : ∀ u ∈ U, (86 / 100 : ℝ) * ρ * γ * (Fintype.card V : ℝ) ≤ ((t u).card : ℝ) := by
        intro u hu
        -- 1. `|nbrs G' u \ U| ≥ (98 / 100) * n`
        have hdegG : (1 - ε) * (Fintype.card V : ℝ) ≤ (finsetDeg G u : ℝ) := by
          have hu' : u ∈ highDegVerts G ε (Fintype.card V) := hu
          simpa [highDegVerts] using hu'
        have hnbrG' : (nbrs G' u).card = finsetDeg G u :=
          nbrs_incident_card_eq_finsetDeg hG2 hu
        have hG'sdiff : (98 / 100 : ℝ) * (Fintype.card V : ℝ) ≤ ((nbrs G' u \ U).card : ℝ) := by
          have hsub : (nbrs G' u).card ≤ (nbrs G' u \ U).card + U.card := by
            have := Finset.card_sdiff_add_card_inter (nbrs G' u) U
            have hle : (nbrs G' u ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
            omega
          have hsubR : ((nbrs G' u).card : ℝ) ≤ ((nbrs G' u \ U).card : ℝ) + (U.card : ℝ) := by
            exact_mod_cast hsub
          rw [hnbrG'] at hsubR
          nlinarith only [hdegG, hsubR, hUcard, hε1, hn_pos]
        -- 2. Typicality of `R` at `U ∈ Fam`: `|nbrs R u \ U| ≥ (88 / 100) * ρ * n`
        have hTypU := (hTyp U hUFam u).2
        have hRsdiff : (88 / 100 : ℝ) * ρ * (Fintype.card V : ℝ) ≤ ((nbrs R u \ U).card : ℝ) := by
          have h1 := (abs_le.mp hTypU).1
          nlinarith only [h1, hG'sdiff, hρ0, hγ1, hn_pos]
        -- 3. Pseudorandomness of `N im` on `S := nbrs R u \ U ∈ absorberFam R U`
        have hSmem : nbrs R u \ U ∈ absorberFam R U ∪ {U, ∅} := by
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
        have hPsS := hPseudo (nbrs R u \ U) hSmem
        have hSrem : (87 / 100 : ℝ) * ρ * γ * (Fintype.card V : ℝ) ≤
            (((nbrs R u \ U) \ vertsOf (N im)).card : ℝ) := by
          have h1 := (abs_le.mp hPsS).1
          nlinarith only [h1, hRsdiff, hγ0, hκ1, hn_pos]
        -- 4. Subtract at most `m < k ≤ κ * n` edges of `Used` incident to `u`
        have hUsed_le : ((nbrs Used u).card : ℝ) ≤ κ * (Fintype.card V : ℝ) := by
          have h1 : (nbrs Used u).card ≤ m := biUnion_matching_nbrs_card_le E hEmatch u
          have h2 : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hmk)
          have h1R : ((nbrs Used u).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
          linarith
        have ht_eq : t u = ((nbrs R u \ U) \ vertsOf (N im)) \ nbrs Used u := by
          ext w
          simp only [t, B, Rrem, nbrs_sdiff_eq, Finset.mem_inter, Finset.mem_sdiff,
            Finset.mem_univ, true_and]
          tauto
        rw [ht_eq]
        have hcard_diff : (((nbrs R u \ U) \ vertsOf (N im)).card : ℝ) ≤
            ((((nbrs R u \ U) \ vertsOf (N im)) \ nbrs Used u).card : ℝ) +
              ((nbrs Used u).card : ℝ) := by
          have hsub : ((nbrs R u \ U) \ vertsOf (N im)).card ≤
              (((nbrs R u \ U) \ vertsOf (N im)) \ nbrs Used u).card + (nbrs Used u).card := by
            have := Finset.card_sdiff_add_card_inter ((nbrs R u \ U) \ vertsOf (N im)) (nbrs Used u)
            have hle := Finset.card_le_card
              (Finset.inter_subset_right (s₁ := (nbrs R u \ U) \ vertsOf (N im)) (s₂ := nbrs Used u))
            omega
          exact_mod_cast hsub
        nlinarith only [hSrem, hUsed_le, hcard_diff, hκ1, hn_pos]
      -- Upper bound on `|A| = |U \ vertsOf (N im)|`
      have hA_ub : (A.card : ℝ) ≤ (2 / 100 : ℝ) * γ * (Fintype.card V : ℝ) := by
        have hUmem : U ∈ absorberFam R U ∪ {U, ∅} :=
          Finset.mem_union_right _ (Finset.mem_insert_self U _)
        have hPsU := hPseudo U hUmem
        have h1 := (abs_le.mp hPsU).2
        have hκle : κ ≤ (1 / 100 : ℝ) * γ := by nlinarith only [hκ1, hρ1, hγ0]
        change ((U \ vertsOf (N im)).card : ℝ) ≤ (2 / 100 : ℝ) * γ * (Fintype.card V : ℝ)
        nlinarith only [h1, hUcard, hγ0, hκle, hn_pos]
      -- Verify Hall's condition: `∀ X ⊆ A, X.card ≤ (X.biUnion t).card`
      have hHall : ∀ X ⊆ A, X.card ≤ (X.biUnion t).card := by
        intro X hXA
        by_cases hXempty : X = ∅
        · subst hXempty; simp
        obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hXempty
        set Y : Finset V := X.biUnion t
        have hY_sub_B : Y ⊆ B := by
          intro y hy
          rcases Finset.mem_biUnion.mp hy with ⟨u, _, huy⟩
          exact (Finset.mem_inter.mp huy).2
        have hXY_disj : Disjoint X Y :=
          Disjoint.mono hXA hY_sub_B hAB_disj
        have hu₀U : u₀ ∈ U := (Finset.mem_sdiff.mp (hXA hu₀)).1
        have hY_lb_base : (86 / 100 : ℝ) * ρ * γ * (Fintype.card V : ℝ) ≤ (Y.card : ℝ) := by
          have hsub : t u₀ ⊆ Y := Finset.subset_biUnion_of_mem t hu₀
          have hle : ((t u₀).card : ℝ) ≤ (Y.card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          exact le_trans (ht_lb u₀ hu₀U) hle
        by_cases hXsmall : (X.card : ℝ) ≤ (86 / 100 : ℝ) * ρ * γ * (Fintype.card V : ℝ)
        · exact_mod_cast le_trans hXsmall hY_lb_base
        · push_neg at hXsmall
          have hXξ : ξ * (Fintype.card V : ℝ) ≤ (X.card : ℝ) := by
            nlinarith only [hXsmall, hξ1, hρ0, hγ0, hn_pos]
          have hYξ : ξ * (Fintype.card V : ℝ) ≤ (Y.card : ℝ) := by
            nlinarith only [hY_lb_base, hξ1, hρ0, hγ0, hn_pos]
          have hUp := hUpReg X Y hXY_disj hXξ hYξ
          have hCrossUb : ((crossEdges G' X Y).card : ℝ) ≤ (X.card : ℝ) * (Y.card : ℝ) := by
            exact_mod_cast crossEdges_card_le hG'2 hXY_disj
          -- Lower bound on `|crossEdges G' X Y ∩ R|`
          have hCrossLb : (X.card : ℝ) * ((86 / 100 : ℝ) * ρ * γ * (Fintype.card V : ℝ)) ≤
              ((crossEdges G' X Y ∩ R).card : ℝ) := by
            have hsum_le : ∑ u ∈ X, (nbrs Rrem u ∩ Y).card ≤ (crossEdges G' X Y ∩ R).card :=
              sum_remNbrs_le_crossEdges hRG' Finset.sdiff_subset hXY_disj
            have hsum_leR : (∑ u ∈ X, ((nbrs Rrem u ∩ Y).card : ℝ)) ≤
                ((crossEdges G' X Y ∩ R).card : ℝ) := by
              exact_mod_cast hsum_le
            have hterm : ∀ u ∈ X, (86 / 100 : ℝ) * ρ * γ * (Fintype.card V : ℝ) ≤
                ((nbrs Rrem u ∩ Y).card : ℝ) := by
              intro u hu
              have htuY : t u ⊆ nbrs Rrem u ∩ Y := by
                intro w hw
                exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
                  Finset.mem_biUnion.mpr ⟨u, hu, hw⟩⟩
              have hle : ((t u).card : ℝ) ≤ ((nbrs Rrem u ∩ Y).card : ℝ) := by
                exact_mod_cast Finset.card_le_card htuY
              exact le_trans (ht_lb u (Finset.mem_sdiff.mp (hXA hu)).1) hle
            have hsum_lb : (X.card : ℝ) * ((86 / 100 : ℝ) * ρ * γ * (Fintype.card V : ℝ)) ≤
                ∑ u ∈ X, ((nbrs Rrem u ∩ Y).card : ℝ) := by
              calc
                (X.card : ℝ) * ((86 / 100 : ℝ) * ρ * γ * (Fintype.card V : ℝ))
                    = ∑ _u ∈ X, (86 / 100 : ℝ) * ρ * γ * (Fintype.card V : ℝ) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ∑ u ∈ X, ((nbrs Rrem u ∩ Y).card : ℝ) := Finset.sum_le_sum hterm
            exact le_trans hsum_lb hsum_leR
          have hXpos : (0 : ℝ) < (X.card : ℝ) := by
            have : 0 < X.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
            exact_mod_cast this
          have hX_le_A : (X.card : ℝ) ≤ (A.card : ℝ) := by
            exact_mod_cast Finset.card_le_card hXA
          -- Combine: `(86/100) * ρ * γ * n * |X| ≤ (ρ + ξ) * |X| * |Y|`
          have hY_big : (X.card : ℝ) ≤ (Y.card : ℝ) := by
            have h1 : (X.card : ℝ) * ((86 / 100 : ℝ) * ρ * γ * (Fintype.card V : ℝ)) ≤
                (ρ + ξ) * (X.card : ℝ) * (Y.card : ℝ) := by
              nlinarith only [hCrossLb, hUp, hCrossUb, hρ0]
            have h2 : (86 / 100 : ℝ) * ρ * γ * (Fintype.card V : ℝ) ≤ (ρ + ξ) * (Y.card : ℝ) := by
              nlinarith only [h1, hXpos]
            have h3 : (ρ + ξ) ≤ (101 / 100 : ℝ) * ρ := by
              nlinarith only [hξ1, hγ1, hρ0, hρ1]
            have hYnn : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
            have h4 : (86 / 100 : ℝ) * ρ * γ * (Fintype.card V : ℝ) ≤
                (101 / 100 : ℝ) * ρ * (Y.card : ℝ) := by
              nlinarith only [h2, h3, hYnn]
            have h5 : (2 / 100 : ℝ) * γ * (Fintype.card V : ℝ) ≤ (Y.card : ℝ) := by
              nlinarith only [h4, hρ0, hγ0, hn_pos]
            linarith only [hX_le_A, hA_ub, h5]
          exact_mod_cast hY_big
      -- Apply Hall's marriage theorem on subtype `A`
      have hHallSub : ∀ s : Finset A, s.card ≤ (s.biUnion (fun u : A => t u.1)).card := by
        intro s
        have hsub : s.image Subtype.val ⊆ A := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
          exact u.2
        have hcard_img : (s.image Subtype.val).card = s.card :=
          Finset.card_image_of_injective s Subtype.val_injective
        have hbi : (s.image Subtype.val).biUnion t = s.biUnion (fun u : A => t u.1) := by
          ext x
          simp [Finset.mem_biUnion, Finset.mem_image]
        rw [← hcard_img, ← hbi]
        exact hHall (s.image Subtype.val) hsub
      obtain ⟨f, hf_inj, hf_mem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective (fun u : A => t u.1)).mp hHallSub
      let Em : Finset (Finset V) := A.attach.image (fun u => ({u.1, f u} : Finset V))
      have hEm_sub_Rrem : Em ⊆ Rrem := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨u, _, rfl⟩
        have hmem := hf_mem u
        simp only [t, nbrs, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem.1.2
      have hEm_sub_R : Em ⊆ R := Finset.Subset.trans hEm_sub_Rrem Finset.sdiff_subset
      have hEm_match : IsMatching Em := by
        intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_image.mp he₁ with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨u₂, _, rfl⟩
        have hu12 : u₁ ≠ u₂ := fun h => hne (by subst h; rfl)
        have hfu1B : f u₁ ∈ B := (Finset.mem_inter.mp (hf_mem u₁)).2
        have hfu2B : f u₂ ∈ B := (Finset.mem_inter.mp (hf_mem u₂)).2
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
        rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
        · exact hu12 (Subtype.ext h)
        · exact Finset.disjoint_left.mp hAB_disj u₁.2 (h ▸ hfu2B)
        · exact Finset.disjoint_left.mp hAB_disj (h ▸ u₂.2) hfu1B
        · exact hu12 (hf_inj h)
      have hEm_disjN : Disjoint (vertsOf Em) (vertsOf (N im)) := by
        rw [Finset.disjoint_left]
        intro z hzE hzN
        rcases Finset.mem_biUnion.mp hzE with ⟨e, heEm, hze⟩
        rcases Finset.mem_image.mp heEm with ⟨u, _, rfl⟩
        simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hze
        rcases hze with rfl | rfl
        · exact (Finset.mem_sdiff.mp u.2).2 hzN
        · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hf_mem u)).2).2 hzN
      have hEm_cov : A ⊆ vertsOf Em := by
        intro u hu
        refine Finset.mem_biUnion.mpr ⟨({u, f ⟨u, hu⟩} : Finset V), ?_, by simp⟩
        exact Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩
      have hEm_disjUsed : Disjoint Em Used :=
        Finset.disjoint_of_subset_left hEm_sub_Rrem disjoint_sdiff_self_left
      -- Extend `E` to `Fin (m + 1)`
      let E' : Fin (m + 1) → Finset (Finset V) :=
        fun j => if hj : j.1 < m then E ⟨j.1, hj⟩ else Em
      refine ⟨E', ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        dsimp only [E']
        split_ifs with hj
        · exact hER ⟨j.1, hj⟩
        · exact hEm_sub_R
      · intro j
        dsimp only [E']
        split_ifs with hj
        · exact hEmatch ⟨j.1, hj⟩
        · exact hEm_match
      · intro j
        dsimp only [E']
        split_ifs with hj
        · exact hEdisjN ⟨j.1, hj⟩
        · have hj_eq : j.1 = m := by omega
          have hfin : (⟨j.1, lt_of_lt_of_le j.2 hmk⟩ : Fin k) = im := Fin.ext hj_eq
          rw [hfin]
          exact hEm_disjN
      · intro j
        dsimp only [E']
        split_ifs with hj
        · exact hEcov ⟨j.1, hj⟩
        · have hj_eq : j.1 = m := by omega
          have hfin : (⟨j.1, lt_of_lt_of_le j.2 hmk⟩ : Fin k) = im := Fin.ext hj_eq
          rw [hfin]
          exact hEm_cov
      · intro j₁ j₂ hne
        dsimp only [E']
        split_ifs with h1 h2 h3
        · exact hEpair ⟨j₁.1, h1⟩ ⟨j₂.1, h2⟩ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
        · exact Disjoint.symm (Finset.disjoint_of_subset_right
            (Finset.subset_biUnion_of_mem E (Finset.mem_univ (⟨j₁.1, h1⟩ : Fin m))) hEm_disjUsed)
        · exact Finset.disjoint_of_subset_right
            (Finset.subset_biUnion_of_mem E (Finset.mem_univ (⟨j₂.1, h3⟩ : Fin m))) hEm_disjUsed
        · exfalso
          apply hne
          ext
          omega
  -- Instantiate at `m = k`
  obtain ⟨E, hER, hEmatch, hEdisjN, hEcov, hEpair⟩ := hstep k (le_refl k)
  let N' : Fin k → Finset (Finset V) := fun i => N i ∪ E i
  refine ⟨N', ?_, ?_, ?_⟩
  · -- `IsEdgeDisjointMatchings H N'`
    refine ⟨?_, ?_⟩
    · intro i e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_union.mp he₁ with h1 | h1 <;> rcases Finset.mem_union.mp he₂ with h2 | h2
      · exact hNdisj.1 i e₁ h1 e₂ h2 hne
      · refine Finset.disjoint_left.mpr (fun x hx1 hx2 => ?_)
        exact Finset.disjoint_left.mp (hEdisjN i)
          (Finset.mem_biUnion.mpr ⟨e₂, h2, hx2⟩) (Finset.mem_biUnion.mpr ⟨e₁, h1, hx1⟩)
      · refine Finset.disjoint_left.mpr (fun x hx1 hx2 => ?_)
        exact Finset.disjoint_left.mp (hEdisjN i)
          (Finset.mem_biUnion.mpr ⟨e₁, h1, hx1⟩) (Finset.mem_biUnion.mpr ⟨e₂, h2, hx2⟩)
      · exact hEmatch i e₁ h1 e₂ h2 hne
    · -- `∑ i, (N' i).val ≤ H`
      rw [Multiset.le_iff_count]
      intro e
      have hdisj_i : ∀ i : Fin k, Disjoint (N i) (E i) := fun i =>
        Finset.disjoint_of_subset_right (hER i) (hNabs i).2.1.2
      have hval : ∀ i : Fin k, (N' i).val = (N i).val + (E i).val := fun i => by
        change (N i ∪ E i).val = (N i).val + (E i).val
        rw [← Finset.disjUnion_eq_union _ _ (hdisj_i i)]
        rfl
      have hsum : (∑ i : Fin k, (N' i).val) = (∑ i : Fin k, (N i).val) + ∑ i : Fin k, (E i).val := by
        simp_rw [hval]
        rw [Finset.sum_add_distrib]
      rw [hsum, Multiset.count_add]
      by_cases heR : e ∈ R
      · have hcountN : Multiset.count e (∑ i : Fin k, (N i).val) = 0 := by
          rw [Multiset.count_sum']
          refine Finset.sum_eq_zero (fun i _ => ?_)
          rw [Multiset.count_eq_zero]
          exact fun hmem => Finset.disjoint_left.mp (hNabs i).2.1.2 hmem heR
        have hcountE : Multiset.count e (∑ i : Fin k, (E i).val) ≤ 1 := by
          rw [Multiset.count_sum']
          by_cases hex : ∃ i : Fin k, e ∈ E i
          · rcases hex with ⟨i₀, hi₀⟩
            rw [Finset.sum_eq_single i₀]
            · exact Multiset.nodup_iff_count_le_one.mp (E i₀).nodup e
            · intro j _ hjne
              rw [Multiset.count_eq_zero]
              exact fun hmem => Finset.disjoint_left.mp (hEpair j i₀ hjne) hmem hi₀
            · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
          · push_neg at hex
            have : ∑ i : Fin k, Multiset.count e (E i).val = 0 :=
              Finset.sum_eq_zero (fun i _ => Multiset.count_eq_zero.mpr (hex i))
            omega
        have hcountH : 1 ≤ Multiset.count e H :=
          Multiset.one_le_count_iff_mem.mpr (mem_of_mem_multiGraphPart (hRG heR))
        omega
      · have hcountE : Multiset.count e (∑ i : Fin k, (E i).val) = 0 := by
          rw [Multiset.count_sum']
          refine Finset.sum_eq_zero (fun i _ => ?_)
          rw [Multiset.count_eq_zero]
          exact fun hmem => heR (hER i hmem)
        have hcountN : Multiset.count e (∑ i : Fin k, (N i).val) ≤ Multiset.count e H :=
          Multiset.le_iff_count.mp hNdisj.2 e
        omega
  · -- `∀ i, N i ⊆ N' i ∧ N' i \ N i ⊆ R`
    intro i
    refine ⟨Finset.subset_union_left, ?_⟩
    intro e he
    simp only [N', Finset.mem_sdiff, Finset.mem_union] at he
    rcases he.1 with h1 | h1
    · exact (he.2 h1).elim
    · exact hER i h1
  · -- `PerfectCoverage U N'`
    intro i u hu
    by_cases huN : u ∈ vertsOf (N i)
    · exact Finset.biUnion_subset_biUnion_of_subset_left id Finset.subset_union_left huN
    · have huE : u ∈ vertsOf (E i) := hEcov i (Finset.mem_sdiff.mpr ⟨hu, huN⟩)
      exact Finset.biUnion_subset_biUnion_of_subset_left id Finset.subset_union_right huE

end ErdosFaberLovasz.Impl.Ext11.Sec7.Lemma77
