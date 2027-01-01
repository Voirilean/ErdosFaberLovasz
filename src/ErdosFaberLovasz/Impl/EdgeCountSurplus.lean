import Mathlib
import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Impl.Thm61
import ErdosFaberLovasz.Impl.Ext11

namespace ErdosFaberLovasz.Impl.EdgeCountSurplus

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework

private theorem chain_and {P Q : EFLParams → ℕ → Prop} (hP : Chain P) (hQ : Chain Q) :
    Chain (fun p n => P p n ∧ Q p n) := by
  intro ε2 hε2 hε21
  obtain ⟨ρ20a, hρ20a0, hρ20a1, hρ20a⟩ := hP ε2 hε2 hε21
  obtain ⟨ρ20b, hρ20b0, hρ20b1, hρ20b⟩ := hQ ε2 hε2 hε21
  refine ⟨min ρ20a ρ20b, lt_min hρ20a0 hρ20b0, le_trans (min_le_left _ _) hρ20a1, ?_⟩
  intro ρ2 hρ20 hρ2le
  obtain ⟨γ20a, hγ20a0, hγ20a1, hγ20a⟩ := hρ20a ρ2 hρ20 (le_trans hρ2le (min_le_left _ _))
  obtain ⟨γ20b, hγ20b0, hγ20b1, hγ20b⟩ := hρ20b ρ2 hρ20 (le_trans hρ2le (min_le_right _ _))
  refine ⟨min γ20a γ20b, lt_min hγ20a0 hγ20b0, le_trans (min_le_left _ _) hγ20a1, ?_⟩
  intro γ2 hγ20 hγ2le
  obtain ⟨δ0a, hδ0a0, hδ0a1, hδ0a⟩ := hγ20a γ2 hγ20 (le_trans hγ2le (min_le_left _ _))
  obtain ⟨δ0b, hδ0b0, hδ0b1, hδ0b⟩ := hγ20b γ2 hγ20 (le_trans hγ2le (min_le_right _ _))
  refine ⟨min δ0a δ0b, lt_min hδ0a0 hδ0b0, le_trans (min_le_left _ _) hδ0a1, ?_⟩
  intro δ hδ0 hδle
  obtain ⟨σ0a, hσ0a0, hσ0a1, hσ0a⟩ := hδ0a δ hδ0 (le_trans hδle (min_le_left _ _))
  obtain ⟨σ0b, hσ0b0, hσ0b1, hσ0b⟩ := hδ0b δ hδ0 (le_trans hδle (min_le_right _ _))
  refine ⟨min σ0a σ0b, lt_min hσ0a0 hσ0b0, le_trans (min_le_left _ _) hσ0a1, ?_⟩
  intro σ hσ0 hσle
  obtain ⟨ρ10a, hρ10a0, hρ10a1, hρ10a⟩ := hσ0a σ hσ0 (le_trans hσle (min_le_left _ _))
  obtain ⟨ρ10b, hρ10b0, hρ10b1, hρ10b⟩ := hσ0b σ hσ0 (le_trans hσle (min_le_right _ _))
  refine ⟨min ρ10a ρ10b, lt_min hρ10a0 hρ10b0, le_trans (min_le_left _ _) hρ10a1, ?_⟩
  intro ρ1 hρ10 hρ1le
  obtain ⟨ε10a, hε10a0, hε10a1, hε10a⟩ := hρ10a ρ1 hρ10 (le_trans hρ1le (min_le_left _ _))
  obtain ⟨ε10b, hε10b0, hε10b1, hε10b⟩ := hρ10b ρ1 hρ10 (le_trans hρ1le (min_le_right _ _))
  refine ⟨min ε10a ε10b, lt_min hε10a0 hε10b0, le_trans (min_le_left _ _) hε10a1, ?_⟩
  intro ε1 hε10 hε1le
  obtain ⟨γ10a, hγ10a0, hγ10a1, hγ10a⟩ := hε10a ε1 hε10 (le_trans hε1le (min_le_left _ _))
  obtain ⟨γ10b, hγ10b0, hγ10b1, hγ10b⟩ := hε10b ε1 hε10 (le_trans hε1le (min_le_right _ _))
  refine ⟨min γ10a γ10b, lt_min hγ10a0 hγ10b0, le_trans (min_le_left _ _) hγ10a1, ?_⟩
  intro γ1 hγ10 hγ1le
  obtain ⟨κ0a, hκ0a0, hκ0a1, hκ0a⟩ := hγ10a γ1 hγ10 (le_trans hγ1le (min_le_left _ _))
  obtain ⟨κ0b, hκ0b0, hκ0b1, hκ0b⟩ := hγ10b γ1 hγ10 (le_trans hγ1le (min_le_right _ _))
  refine ⟨min κ0a κ0b, lt_min hκ0a0 hκ0b0, le_trans (min_le_left _ _) hκ0a1, ?_⟩
  intro κ hκ0 hκle
  obtain ⟨β0a, hβ0a0, hβ0a1, hβ0a⟩ := hκ0a κ hκ0 (le_trans hκle (min_le_left _ _))
  obtain ⟨β0b, hβ0b0, hβ0b1, hβ0b⟩ := hκ0b κ hκ0 (le_trans hκle (min_le_right _ _))
  refine ⟨min β0a β0b, lt_min hβ0a0 hβ0b0, le_trans (min_le_left _ _) hβ0a1, ?_⟩
  intro β hβ0 hβle
  obtain ⟨r10a, hr10a1, hr10a⟩ := hβ0a β hβ0 (le_trans hβle (min_le_left _ _))
  obtain ⟨r10b, hr10b1, hr10b⟩ := hβ0b β hβ0 (le_trans hβle (min_le_right _ _))
  refine ⟨max r10a r10b, le_trans hr10a1 (le_max_left _ _), ?_⟩
  intro r1 hr10
  obtain ⟨ξ0a, hξ0a0, hξ0a1, hξ0a⟩ := hr10a r1 (le_trans (le_max_left _ _) hr10)
  obtain ⟨ξ0b, hξ0b0, hξ0b1, hξ0b⟩ := hr10b r1 (le_trans (le_max_right _ _) hr10)
  refine ⟨min ξ0a ξ0b, lt_min hξ0a0 hξ0b0, le_trans (min_le_left _ _) hξ0a1, ?_⟩
  intro ξ hξ0 hξle
  obtain ⟨r00a, hr00a1, hr00a⟩ := hξ0a ξ hξ0 (le_trans hξle (min_le_left _ _))
  obtain ⟨r00b, hr00b1, hr00b⟩ := hξ0b ξ hξ0 (le_trans hξle (min_le_right _ _))
  refine ⟨max r00a r00b, ?_, ?_⟩
  · exact le_trans hr00a1 (le_max_left _ _)
  intro r0 hr00
  obtain ⟨n00a, hn00a1, hn00a⟩ := hr00a r0 (le_trans (le_max_left _ _) hr00)
  obtain ⟨n00b, hn00b1, hn00b⟩ := hr00b r0 (le_trans (le_max_right _ _) hr00)
  refine ⟨max n00a n00b, le_trans hn00a1 (le_max_left _ _), ?_⟩
  intro n hn
  exact ⟨hn00a n (le_trans (le_max_left _ _) hn), hn00b n (le_trans (le_max_right _ _) hn)⟩

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma card_filter_contains_le (H : Finset (Finset V)) (hlin : IsLinearHypergraph H)
    (h2 : ∀ e ∈ H, 2 ≤ e.card) (v : V) :
    (H.filter (fun e => v ∈ e)).card ≤ Fintype.card V - 1 := by
  classical
  set A := H.filter (fun e => v ∈ e) with hA
  have hex : ∀ e : {e // e ∈ A}, ∃ x : V, x ∈ e.1 ∧ x ≠ v := by
    intro e
    have heH : e.1 ∈ H := (Finset.mem_filter.mp e.2).1
    have hv : v ∈ e.1 := (Finset.mem_filter.mp e.2).2
    have hcard2 : 2 ≤ e.1.card := h2 e.1 heH
    have herase : (e.1.erase v).card = e.1.card - 1 := Finset.card_erase_of_mem hv
    have hpos : 0 < (e.1.erase v).card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩
  let w : {e // e ∈ A} → V := fun e => Classical.choose (hex e)
  have hw_mem : ∀ e, w e ∈ e.1 := fun e => (Classical.choose_spec (hex e)).1
  have hw_ne : ∀ e, w e ≠ v := fun e => (Classical.choose_spec (hex e)).2
  have hinj : Function.Injective w := by
    intro e f hwf
    by_contra hne
    have hne1 : e.1 ≠ f.1 := fun h => hne (Subtype.ext h)
    have heH : e.1 ∈ H := (Finset.mem_filter.mp e.2).1
    have hfH : f.1 ∈ H := (Finset.mem_filter.mp f.2).1
    have hv_e : v ∈ e.1 := (Finset.mem_filter.mp e.2).2
    have hv_f : v ∈ f.1 := (Finset.mem_filter.mp f.2).2
    have hlin' : (e.1 ∩ f.1).card ≤ 1 := hlin heH hfH hne1
    have hsub : ({v, w e} : Finset V) ⊆ e.1 ∩ f.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hv_e, hv_f⟩
      · exact Finset.mem_inter.mpr ⟨hw_mem e, by rw [hwf]; exact hw_mem f⟩
    have hpair : ({v, w e} : Finset V).card = 2 := Finset.card_pair (fun h => hw_ne e h.symm)
    have hle := Finset.card_le_card hsub
    omega
  let w' : {e // e ∈ A} → {x : V // x ≠ v} := fun e => ⟨w e, hw_ne e⟩
  have hinj' : Function.Injective w' := by
    intro e f h
    exact hinj (congrArg Subtype.val h)
  have hcard := Fintype.card_le_of_injective w' hinj'
  rw [Fintype.card_coe] at hcard
  have hcompl : Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl (fun x => x = v), Fintype.card_subtype_eq v]
  rw [hcompl] at hcard
  exact hcard

private lemma exists_injective_colouring (H : Finset (Finset V))
    (hH : H.card ≤ Fintype.card V) :
    ∃ φ : {e // e ∈ H} → Fin (Fintype.card V), Function.Injective φ := by
  classical
  let e : {x : Finset V // x ∈ H} ≃ Fin H.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe H)
  exact ⟨fun x => Fin.castLE hH (e x), fun x y hxy => e.injective (Fin.castLE_injective hH hxy)⟩

private lemma extend_colouring (edges : Finset (Finset V)) (hlin : IsLinearHypergraph edges)
    (hn : 1 ≤ Fintype.card V)
    (h : HasProperEdgeColoring (edges.filter (fun e => 2 ≤ e.card)) (Fintype.card V)) :
    HasProperEdgeColoring edges (Fintype.card V) := by
  classical
  set n := Fintype.card V with hn_def
  set H' := edges.filter (fun e => 2 ≤ e.card) with hH'
  obtain ⟨col, hcol⟩ := h
  have hlinH' : IsLinearHypergraph H' := by
    intro a b ha hb hab
    exact hlin (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  have h2H' : ∀ g ∈ H', 2 ≤ g.card := fun g hg => (Finset.mem_filter.mp hg).2
  have key : ∀ (e : Finset V) (he : e ∈ edges), ¬ 2 ≤ e.card →
      ∃ c : Fin n, ∀ (g : Finset V) (hgH' : g ∈ H'),
        (g ∩ e).Nonempty → col ⟨g, hgH'⟩ ≠ c := by
    intro e he hsmall
    have hcard1 : e.card ≤ 1 := by omega
    by_cases hempty : e = ∅
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro g hgH' hinter
      rw [hempty] at hinter
      simp at hinter
    · have hcard_pos : 0 < e.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
      have hcard_eq : e.card = 1 := by omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard_eq
      set A := H'.filter (fun g => v ∈ g) with hA
      have hAcard : A.card ≤ n - 1 := card_filter_contains_le H' hlinH' h2H' v
      let B : Finset (Fin n) := A.attach.image (fun g : {g // g ∈ A} =>
        col ⟨g.1, (Finset.mem_filter.mp g.2).1⟩)
      have hBcard : B.card ≤ n - 1 := le_trans Finset.card_image_le (by simpa using hAcard)
      have hexc : ∃ c : Fin n, c ∉ B := by
        by_contra hcon
        push_neg at hcon
        have hsub : (Finset.univ : Finset (Fin n)) ⊆ B := fun c _ => hcon c
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at h1
        omega
      refine ⟨Classical.choose hexc, ?_⟩
      have hcB : Classical.choose hexc ∉ B := Classical.choose_spec hexc
      intro g hgH' hinter
      obtain ⟨x, hx⟩ := hinter
      simp only [Finset.mem_inter, Finset.mem_singleton] at hx
      obtain ⟨hxg, rfl⟩ := hx
      have gA : g ∈ A := Finset.mem_filter.mpr ⟨hgH', hxg⟩
      have hmemB : col ⟨g, hgH'⟩ ∈ B := by
        refine Finset.mem_image.mpr ⟨⟨g, gA⟩, Finset.mem_attach _ _, ?_⟩
        exact congrArg col (Subtype.ext rfl)
      intro hce
      exact hcB (hce ▸ hmemB)
  let F : {e // e ∈ edges} → Fin n := fun e =>
    if h2 : 2 ≤ e.1.card then col ⟨e.1, Finset.mem_filter.mpr ⟨e.2, h2⟩⟩
    else Classical.choose (key e.1 e.2 h2)
  refine ⟨F, ?_⟩
  intro e f hef hinter hcol_eq
  have hkey_spec : ∀ (e : Finset V) (he : e ∈ edges) (h2 : ¬ 2 ≤ e.card)
      (g : Finset V) (hgH' : g ∈ H'), (g ∩ e).Nonempty →
      col ⟨g, hgH'⟩ ≠ Classical.choose (key e he h2) := by
    intro e he h2 g hgH' hinter
    exact Classical.choose_spec (key e he h2) g hgH' hinter
  by_cases he2 : 2 ≤ e.1.card <;> by_cases hf2 : 2 ≤ f.1.card
  · simp only [F, dif_pos he2, dif_pos hf2] at hcol_eq
    refine hcol ⟨e.1, Finset.mem_filter.mpr ⟨e.2, he2⟩⟩
      ⟨f.1, Finset.mem_filter.mpr ⟨f.2, hf2⟩⟩ ?_ hinter hcol_eq
    intro h
    exact hef (Subtype.ext (congrArg (Subtype.val : {x : Finset V // x ∈ H'} → Finset V) h))
  · simp only [F, dif_pos he2, dif_neg hf2] at hcol_eq
    have hne : (e.1 ∩ f.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr hinter
    exact hkey_spec f.1 f.2 hf2 e.1 (Finset.mem_filter.mpr ⟨e.2, he2⟩) hne hcol_eq
  · simp only [F, dif_neg he2, dif_pos hf2] at hcol_eq
    have hne : (f.1 ∩ e.1).Nonempty := by
      rw [Finset.inter_comm]; exact Finset.nonempty_iff_ne_empty.mpr hinter
    exact hkey_spec e.1 e.2 he2 f.1 (Finset.mem_filter.mpr ⟨f.2, hf2⟩) hne hcol_eq.symm
  · exfalso
    simp only [F, dif_neg he2, dif_neg hf2] at hcol_eq
    have he1 : e.1.card ≤ 1 := by omega
    have hf1 : f.1.card ≤ 1 := by omega
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hinter
    simp only [Finset.mem_inter] at hx
    have heq_e : e.1 = {x} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hx.1, ?_⟩
      intro y hy
      by_contra hyx
      have hsub : ({x, y} : Finset V) ⊆ e.1 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx.1
        · exact hy
      have hpair : ({x, y} : Finset V).card = 2 := Finset.card_pair (fun h => hyx h.symm)
      have hle := Finset.card_le_card hsub
      omega
    have heq_f : f.1 = {x} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hx.2, ?_⟩
      intro y hy
      by_contra hyx
      have hsub : ({x, y} : Finset V) ⊆ f.1 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx.2
        · exact hy
      have hpair : ({x, y} : Finset V).card = 2 := Finset.card_pair (fun h => hyx h.symm)
      have hle := Finset.card_le_card hsub
      omega
    exact hef (Subtype.ext (by rw [heq_e, heq_f]))

end Helpers


/-- Assembly of the main theorem from Theorem 6.1 (`h61`) and the Section 11
extension theorem (`h11`). -/
private theorem main_reduction (h61 : Chain P61) (h11 : Chain P11) :
    ∃ N : ℕ,
      ∀ {V : Type} [Fintype V] [DecidableEq V],
        N ≤ Fintype.card V →
        ∀ edges : Finset (Finset V),
          IsLinearHypergraph edges →
          Fintype.card V < edges.card →
          HasProperEdgeColoring edges (Fintype.card V) := by
  have hchain : Chain (fun p n => P61 p n ∧ P11 p n) := chain_and h61 h11
  obtain ⟨ρ2w, hρ2w_pos, hρ2w_le, hρ2⟩ := hchain (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨γ2w, hγ2w_pos, hγ2w_le, hγ2⟩ := hρ2 ρ2w hρ2w_pos le_rfl
  obtain ⟨δw, hδw_pos, hδw_le, hδ⟩ := hγ2 γ2w hγ2w_pos le_rfl
  obtain ⟨σw, hσw_pos, hσw_le, hσ⟩ := hδ δw hδw_pos le_rfl
  obtain ⟨ρ1w, hρ1w_pos, hρ1w_le, hρ1⟩ := hσ σw hσw_pos le_rfl
  obtain ⟨ε1w, hε1w_pos, hε1w_le, hε1⟩ := hρ1 ρ1w hρ1w_pos le_rfl
  obtain ⟨γ1w, hγ1w_pos, hγ1w_le, hγ1⟩ := hε1 ε1w hε1w_pos le_rfl
  obtain ⟨κw, hκw_pos, hκw_le, hκ⟩ := hγ1 γ1w hγ1w_pos le_rfl
  obtain ⟨βw, hβw_pos, hβw_le, hβ⟩ := hκ κw hκw_pos le_rfl
  obtain ⟨r1w, hr1w_pos, hr1⟩ := hβ βw hβw_pos le_rfl
  obtain ⟨ξw, hξw_pos, hξw_le, hξ⟩ := hr1 r1w le_rfl
  obtain ⟨r0w, hr0w_pos, hr0⟩ := hξ ξw hξw_pos le_rfl
  obtain ⟨n0w, hn0w_pos, hn0⟩ := hr0 r0w le_rfl
  refine ⟨n0w, ?_⟩
  intro V _ _ hN edges hlin hcard
  obtain ⟨h61n, h11n⟩ := hn0 (Fintype.card V) hN
  set H' : Finset (Finset V) := edges.filter (fun e => 2 ≤ e.card) with hH'def
  set S : Finset (Finset V) := H'.filter (fun e => r1w < e.card) with hSdef
  have hlinH' : IsLinearHypergraph H' := by
    intro a b ha hb hab
    exact hlin (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  have h2H' : ∀ e ∈ H', 2 ≤ e.card := fun e he => (Finset.mem_filter.mp he).2
  have hlinS : IsLinearHypergraph S := by
    intro a b ha hb hab
    exact hlinH' (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  have hsizeS : ∀ e ∈ S, r1w < e.card := fun e he => (Finset.mem_filter.mp he).2
  have hcolH' : HasProperEdgeColoring H' (Fintype.card V) := by
    by_cases hsmall : H'.card ≤ Fintype.card V
    · obtain ⟨φ, hφ⟩ := exists_injective_colouring H' hsmall
      exact ⟨φ, fun e f hef _ hcol => hef (hφ hcol)⟩
    · push_neg at hsmall
      obtain ⟨φ, hφ⟩ := h61n (V := V) rfl S hlinS hsizeS
      exact h11n (V := V) rfl H' hlinH' h2H' φ hφ
  have hn1 : 1 ≤ Fintype.card V := le_trans hn0w_pos hN
  exact extend_colouring edges hlin hn1 hcolH'


/-- The main theorem of the card, obtained by assembling Theorem 6.1 and the
Section 11 extension theorem. -/
theorem surplus_edge_count :
    ∃ N : ℕ,
      ∀ {V : Type} [Fintype V] [DecidableEq V],
        N ≤ Fintype.card V →
        ∀ edges : Finset (Finset V),
          ErdosFaberLovasz.Specs.IsLinearHypergraph edges →
          Fintype.card V < edges.card →
          ErdosFaberLovasz.Specs.HasProperEdgeColoring edges (Fintype.card V) :=
  main_reduction ErdosFaberLovasz.Impl.Thm61.thm61 ErdosFaberLovasz.Impl.Ext11.thm11

end ErdosFaberLovasz.Impl.EdgeCountSurplus
