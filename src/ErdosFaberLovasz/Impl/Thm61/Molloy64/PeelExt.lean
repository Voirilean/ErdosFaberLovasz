import Mathlib
import ErdosFaberLovasz.Specs.Molloy64Tools

/-!
# Molloy--Reed Theorem 6.4: Peeling, Induced Bounds, and Greedy Extension

Formalization of `ErdosFaberLovasz.Specs.Molloy64Tools.PeelAndExtStatement`:
1. Peeling vertices of degree `< m` reduces `m`-colourability to induced subgraphs of
   minimum degree `≥ m`.
2. Induced subgraphs preserve maximum degree and neighbourhood edge upper bounds.
3. Any partial colouring `σ : V → Fin k` (`k ≤ m`) whose retained repeated-colour count
   at every vertex `v` is at least `Δ - m + 1` extends greedily to a proper `m`-colouring of `G`.
-/

namespace ErdosFaberLovasz.Impl.Thm61.Molloy64.PeelExt

open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Molloy64Tools
open scoped BigOperators

section Part1

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma peel_colorable (G : SimpleGraph V) (m : ℕ)
    (hmin : ∀ S : Finset V,
      (∀ w : {v : V // v ∈ S}, m ≤ graphDeg (G.induce (S : Set V)) w) →
      (G.induce (S : Set V)).Colorable m) :
    G.Colorable m := by
  classical
  have hS : ∀ n : ℕ, ∀ S : Finset V, S.card = n → (G.induce (S : Set V)).Colorable m := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hcard
      by_cases hall : ∀ w : {v : V // v ∈ S}, m ≤ graphDeg (G.induce (S : Set V)) w
      · exact hmin S hall
      · push_neg at hall
        obtain ⟨w, hwlt⟩ := hall
        let S' : Finset V := S.erase w.1
        have hS'card : S'.card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem w.2
        obtain ⟨φ'⟩ := ih S'.card hS'card S' rfl
        let used : Finset (Fin m) :=
          ((G.induce (S : Set V)).neighborFinset w).attach.image (fun u =>
            φ' ⟨u.1.1, Finset.mem_erase.mpr
              ⟨fun heq => ((G.induce (S : Set V)).ne_of_adj
                (((G.induce (S : Set V)).mem_neighborFinset w u.1).mp u.2)) (Subtype.ext heq.symm),
                u.1.2⟩⟩)
        have hused_lt : used.card < m := by
          have h1 : used.card ≤ ((G.induce (S : Set V)).neighborFinset w).attach.card :=
            Finset.card_image_le
          rw [Finset.card_attach, SimpleGraph.card_neighborFinset_eq_degree] at h1
          have hdeg_eq : (G.induce (S : Set V)).degree w = graphDeg (G.induce (S : Set V)) w := by
            unfold graphDeg
            congr 1
          rw [hdeg_eq] at h1
          exact lt_of_le_of_lt h1 hwlt
        have hfree_ne : (Finset.univ \ used).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
          intro hsub
          have := Finset.card_le_card hsub
          rw [Finset.card_univ, Fintype.card_fin] at this
          omega
        obtain ⟨c, hc⟩ := hfree_ne
        have hc_not_used : c ∉ used := (Finset.mem_sdiff.mp hc).2
        refine ⟨SimpleGraph.Coloring.mk
          (fun x : {v : V // v ∈ S} =>
            if h : x.1 = w.1 then c
            else φ' ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩) ?_⟩
        intro x y hxy
        dsimp only
        have hne : x.1 ≠ y.1 := fun h => (G.induce (S : Set V)).ne_of_adj hxy (Subtype.ext h)
        split_ifs with h1 h2 h3
        · exact (hne (h1.trans h2.symm)).elim
        · intro hceq
          apply hc_not_used
          have hxw : x = w := Subtype.ext h1
          subst hxw
          have hy_nb : y ∈ (G.induce (S : Set V)).neighborFinset x :=
            ((G.induce (S : Set V)).mem_neighborFinset x y).mpr hxy
          exact Finset.mem_image.mpr ⟨⟨y, hy_nb⟩, Finset.mem_attach _ _, hceq.symm⟩
        · intro hceq
          apply hc_not_used
          have hyw : y = w := Subtype.ext h3
          subst hyw
          have hx_nb : x ∈ (G.induce (S : Set V)).neighborFinset y :=
            ((G.induce (S : Set V)).mem_neighborFinset y x).mpr hxy.symm
          exact Finset.mem_image.mpr ⟨⟨x, hx_nb⟩, Finset.mem_attach _ _, hceq⟩
        · exact φ'.valid hxy
  obtain ⟨φ⟩ := hS (Finset.univ : Finset V).card Finset.univ rfl
  exact ⟨SimpleGraph.Coloring.mk (fun v => φ ⟨v, Finset.mem_univ v⟩)
    (fun {u v} huv => φ.valid huv)⟩

end Part1

section Part2

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma induced_bounds (G : SimpleGraph V) (S : Finset V) :
    graphMaxDegree {v : V // v ∈ S} (G.induce (S : Set V)) ≤ graphMaxDegree V G ∧
    ∀ w : {v : V // v ∈ S},
      graphNeighbourEdges {v : V // v ∈ S} (G.induce (S : Set V)) w ≤
        graphNeighbourEdges V G w.1 := by
  classical
  constructor
  · unfold graphMaxDegree
    refine Finset.sup_le ?_
    intro w _
    have hdeg_le : (G.induce (S : Set V)).degree w ≤ G.degree w.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu ⊢
        exact hu
      · intro u₁ _ u₂ _ heq
        exact Subtype.ext heq
    exact le_trans hdeg_le (Finset.le_sup (f := fun v : V => G.degree v) (Finset.mem_univ w.1))
  · intro w
    unfold graphNeighbourEdges graphInducedEdgeCount
    let G' := G.induce (S : Set V)
    let f : {x : {v : V // v ∈ S} // x ∈ G'.neighborFinset w} →
        {x : V // x ∈ G.neighborFinset w.1} :=
      fun x => ⟨x.1.1, (G.mem_neighborFinset w.1 x.1.1).mpr ((G'.mem_neighborFinset w x.1).mp x.2)⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (Subtype.val : {x : V // x ∈ G.neighborFinset w.1} → V) hxy
    refine Finset.card_le_card_of_injOn (Sym2.map f) ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ a b =>
        simpa only [Sym2.map_pair_eq, SimpleGraph.mem_edgeSet] using he
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective hf_inj heq

end Part2

section Part3

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma greedy_extension (G : SimpleGraph V) (m k Δ : ℕ)
    (hkm : k ≤ m) (hΔ : graphMaxDegree V G ≤ Δ)
    (hσ : ∃ σ : V → Fin k, ∀ v : V, Δ - m + 1 ≤ repeatedRetainedColours G k σ v) :
    G.Colorable m := by
  classical
  obtain ⟨σ, hrep⟩ := hσ
  by_cases hm0 : m = 0
  · subst hm0
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk0
    exact ⟨SimpleGraph.Coloring.mk (fun v => Fin.elim0 (σ v))
      (fun {u _} _ => Fin.elim0 (σ u))⟩
  let R : Finset V := Finset.univ.filter (fun u => ∀ z ∈ G.neighborFinset u, σ z ≠ σ u)
  -- Helper: extend a proper colouring on T ⊇ R to all of V by induction on |univ \ T|
  have hext : ∀ r : ℕ, ∀ T : Finset V,
      (hRT : R ⊆ T) → (Finset.univ \ T).card = r →
      (∃ φ : {x : V // x ∈ T} → Fin m,
        (∀ x y : {x : V // x ∈ T}, G.Adj x.1 y.1 → φ x ≠ φ y) ∧
        (∀ u (hu : u ∈ R), φ ⟨u, hRT hu⟩ = Fin.castLE hkm (σ u))) →
      G.Colorable m := by
    intro r
    induction r with
    | zero =>
      intro T hRT hcard ⟨φ, hproper, _⟩
      have hTuniv : T = Finset.univ := by
        have h1 : Finset.univ \ T = ∅ := Finset.card_eq_zero.mp hcard
        rw [Finset.sdiff_eq_empty_iff_subset] at h1
        exact Finset.Subset.antisymm (Finset.subset_univ T) h1
      refine ⟨SimpleGraph.Coloring.mk (fun v => φ ⟨v, by rw [hTuniv]; exact Finset.mem_univ v⟩) ?_⟩
      intro u v huv
      exact hproper ⟨u, _⟩ ⟨v, _⟩ huv
    | succ r ih =>
      intro T hRT hcard ⟨φ, hproper, hagree⟩
      have hne : (Finset.univ \ T).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      have hv_not_T : v ∉ T := (Finset.mem_sdiff.mp hv).2
      -- Count distinct colours used by φ on N(v) ∩ T
      let NT : Finset V := G.neighborFinset v ∩ T
      let NR : Finset V := G.neighborFinset v ∩ R
      let NO : Finset V := G.neighborFinset v ∩ (T \ R)
      have hNR_eq : NR = retainedNeighbours G k σ v := by
        ext u
        simp only [NR, R, retainedNeighbours, Finset.mem_inter, Finset.mem_filter,
          Finset.mem_univ, true_and]
      have hNT_eq : NT = NR ∪ NO := by
        ext u
        simp only [NT, NR, NO, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases huR : u ∈ R
          · exact Or.inl ⟨h1, huR⟩
          · exact Or.inr ⟨h1, h2, huR⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
          · exact ⟨h1, hRT h2⟩
          · exact ⟨h1, h2⟩
      have hNR_NO_disj : Disjoint NR NO := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu2).2).2 (Finset.mem_inter.mp hu1).2
      let used : Finset (Fin m) :=
        NT.attach.image (fun u => φ ⟨u.1, (Finset.mem_inter.mp u.2).2⟩)
      -- Bound used.card ≤ (NR.image σ).card + NO.card
      have hused_le : used.card ≤ (NR.image σ).card + NO.card := by
        let usedR : Finset (Fin m) := (NR.image σ).image (Fin.castLE hkm)
        let usedO : Finset (Fin m) :=
          NO.attach.image (fun u => φ ⟨u.1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp u.2).2).1⟩)
        have hsub : used ⊆ usedR ∪ usedO := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨⟨u, huNT⟩, _, rfl⟩
          rw [Finset.mem_union]
          by_cases huR : u ∈ R
          · left
            have huNR : u ∈ NR := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp huNT).1, huR⟩
            rw [hagree u huR]
            exact Finset.mem_image.mpr ⟨σ u, Finset.mem_image.mpr ⟨u, huNR, rfl⟩, rfl⟩
          · right
            have huNO : u ∈ NO := Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp huNT).1, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp huNT).2, huR⟩⟩
            exact Finset.mem_image.mpr ⟨⟨u, huNO⟩, Finset.mem_attach _ _, rfl⟩
        calc
          used.card ≤ (usedR ∪ usedO).card := Finset.card_le_card hsub
          _ ≤ usedR.card + usedO.card := Finset.card_union_le _ _
          _ ≤ (NR.image σ).card + NO.attach.card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = (NR.image σ).card + NO.card := by rw [Finset.card_attach]
      -- Fibre counting: (NR.image σ).card + repeatedRetainedColours G k σ v ≤ NR.card
      have hfibre : (NR.image σ).card + repeatedRetainedColours G k σ v ≤ NR.card := by
        let C := NR.image σ
        let C₂ := Finset.univ.filter (fun c : Fin k => 2 ≤ (NR.filter (fun u => σ u = c)).card)
        have hC₂_eq : C₂.card = repeatedRetainedColours G k σ v := by
          simp only [C₂, repeatedRetainedColours, hNR_eq]
        have hC₂_sub : C₂ ⊆ C := by
          intro c hc
          simp only [C₂, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          have hpos : 0 < (NR.filter (fun u => σ u = c)).card := by omega
          obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
          simp only [Finset.mem_filter] at hu
          exact Finset.mem_image.mpr ⟨u, hu.1, hu.2⟩
        have hsum_eq : NR.card = ∑ c ∈ C, (NR.filter (fun u => σ u = c)).card := by
          rw [Finset.card_eq_sum_card_image σ NR]
        have hsum_ge : C.card + C₂.card ≤ ∑ c ∈ C, (NR.filter (fun u => σ u = c)).card := by
          have h1 : C.card + C₂.card = ∑ c ∈ C, (1 + if c ∈ C₂ then 1 else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
              ← Finset.card_filter]
            congr 1
            have : C.filter (fun c => c ∈ C₂) = C₂ := by
              ext c; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hC₂_sub h, h⟩⟩
            rw [this]
          rw [h1]
          refine Finset.sum_le_sum fun c hc => ?_
          by_cases hc2 : c ∈ C₂
          · simp only [hc2, ↓reduceIte]
            simp only [C₂, Finset.mem_filter, Finset.mem_univ, true_and] at hc2
            exact hc2
          · simp only [hc2, ↓reduceIte, add_zero]
            rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
            exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
        rw [← hC₂_eq, hsum_eq]
        exact hsum_ge
      have hNT_card : NT.card = NR.card + NO.card := by
        rw [hNT_eq, Finset.card_union_of_disjoint hNR_NO_disj]
      have hNT_le_Δ : NT.card ≤ Δ := by
        have h1 : NT.card ≤ (G.neighborFinset v).card := Finset.card_le_card Finset.inter_subset_left
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
        have h2 : G.degree v ≤ graphMaxDegree V G :=
          Finset.le_sup (f := fun x : V => G.degree x) (Finset.mem_univ v)
        exact le_trans h1 (le_trans h2 hΔ)
      have hrep_v : Δ - m + 1 ≤ repeatedRetainedColours G k σ v := hrep v
      have hused_lt_m : used.card < m := by omega
      have hfree_ne : (Finset.univ \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
        intro hsub
        have := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨c, hc⟩ := hfree_ne
      have hc_not_used : c ∉ used := (Finset.mem_sdiff.mp hc).2
      let T' : Finset V := insert v T
      have hRT' : R ⊆ T' := Finset.Subset.trans hRT (Finset.subset_insert v T)
      have hcard' : (Finset.univ \ T').card = r := by
        have h1 : Finset.univ \ T' = (Finset.univ \ T).erase v := by
          ext x
          simp only [T', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase]
          exact ⟨fun h => ⟨fun hxv => h (Or.inl hxv), fun hxT => h (Or.inr hxT)⟩,
            fun ⟨hxv, hxT⟩ h => h.elim hxv hxT⟩
        rw [h1, Finset.card_erase_of_mem hv]
        omega
      refine ih T' hRT' hcard' ⟨fun x => if hx : x.1 = v then c
        else φ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩, ?_, ?_⟩
      · intro x y hxy
        dsimp only
        have hne : x.1 ≠ y.1 := G.ne_of_adj hxy
        split_ifs with h1 h2 h3
        · exact (hne (h1.trans h2.symm)).elim
        · intro hceq
          apply hc_not_used
          have hyT : y.1 ∈ T := (Finset.mem_insert.mp y.2).resolve_left h2
          have hvy : G.Adj v y.1 := by rw [← h1]; exact hxy
          have hyNT : y.1 ∈ NT :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v y.1).mpr hvy, hyT⟩
          exact Finset.mem_image.mpr ⟨⟨y.1, hyNT⟩, Finset.mem_attach _ _, hceq.symm⟩
        · intro hceq
          apply hc_not_used
          have hxT : x.1 ∈ T := (Finset.mem_insert.mp x.2).resolve_left h1
          have hvx : G.Adj v x.1 := by rw [← h3]; exact hxy.symm
          have hxNT : x.1 ∈ NT :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v x.1).mpr hvx, hxT⟩
          exact Finset.mem_image.mpr ⟨⟨x.1, hxNT⟩, Finset.mem_attach _ _, hceq⟩
        · exact hproper ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h1⟩
            ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left h3⟩ hxy
      · intro u huR
        have huv : u ≠ v := fun h => hv_not_T (h ▸ hRT huR)
        simp only [huv, ↓reduceDIte]
        exact hagree u huR
  refine hext (Finset.univ \ R).card R (Finset.Subset.refl R) rfl
    ⟨fun x => Fin.castLE hkm (σ x.1), ?_, fun _ _ => rfl⟩
  intro x y hxy hceq
  have hσeq : σ x.1 = σ y.1 := Fin.castLE_injective hkm hceq
  have hxR := (Finset.mem_filter.mp x.2).2
  exact hxR y.1 ((G.mem_neighborFinset x.1 y.1).mpr hxy) hσeq.symm

end Part3

theorem peelAndExt : PeelAndExtStatement :=
  ⟨peel_colorable, induced_bounds, greedy_extension⟩

end ErdosFaberLovasz.Impl.Thm61.Molloy64.PeelExt
