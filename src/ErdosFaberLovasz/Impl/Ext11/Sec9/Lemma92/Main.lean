import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Section 9.1: Proposition 9.1 and Lemma 9.2

Formalisation of Proposition 9.1 (degree-sum Hall condition) and Lemma 9.2 (edge-colouring with
forbidden lists when every edge meets a small vertex cover `U`) from Kang, Kelly, Kühn, Methuku,
and Osthus, *A proof of the Erdős–Faber–Lovász conjecture* (arXiv:2101.04698v3, pp. 32–33).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Lemma92.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework

/-- Proposition 9.1 (Kang–Kelly–Kühn–Methuku–Osthus, p. 32):
If a bipartite graph on `(A, B)` satisfies `|A| ≤ |B|` and `d(a) + d(b) ≥ |A|` for all
`a ∈ A` and `b ∈ B`, then it has a matching covering `A`. -/
lemma prop91 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (adj : α → Finset β)
    (hsub : ∀ a ∈ A, adj a ⊆ B)
    (hAB : A.card ≤ B.card)
    (hdeg : ∀ a ∈ A, ∀ b ∈ B, A.card ≤ (adj a).card + (A.filter (fun a' => b ∈ adj a')).card) :
    ∃ f : {a // a ∈ A} → β, Function.Injective f ∧ ∀ a : {a // a ∈ A}, f a ∈ adj a.1 := by
  rw [← Finset.all_card_le_biUnion_card_iff_exists_injective]
  intro S
  by_contra hlt
  push_neg at hlt
  have hSne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero (by omega))
  obtain ⟨a₀, ha₀S⟩ := hSne
  have hbi_sub : S.biUnion (fun a : {a // a ∈ A} => adj a.1) ⊆ B := by
    intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨a, _, hab⟩
    exact hsub a.1 a.2 hab
  have hS_le_A : S.card ≤ A.card := by
    have : S.card ≤ (Finset.univ : Finset {a // a ∈ A}).card := Finset.card_le_univ S
    simpa [Fintype.card_coe] using this
  have hbi_lt_B : (S.biUnion (fun a : {a // a ∈ A} => adj a.1)).card < B.card :=
    lt_of_lt_of_le hlt (le_trans hS_le_A hAB)
  have hdiff_ne : (B \ S.biUnion (fun a : {a // a ∈ A} => adj a.1)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hBsub : B ⊆ S.biUnion (fun a : {a // a ∈ A} => adj a.1) :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hBsub
    omega
  obtain ⟨b₀, hb₀⟩ := hdiff_ne
  rw [Finset.mem_sdiff] at hb₀
  obtain ⟨hb₀B, hb₀not⟩ := hb₀
  have ha₀_le : (adj a₀.1).card ≤ (S.biUnion (fun a : {a // a ∈ A} => adj a.1)).card :=
    Finset.card_le_card (Finset.subset_biUnion_of_mem (fun a : {a // a ∈ A} => adj a.1) ha₀S)
  have hfilt_sub : A.filter (fun a => b₀ ∈ adj a) ⊆ A \ S.image Subtype.val := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_sdiff]
    refine ⟨ha.1, ?_⟩
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨a', ha'S, ha'eq⟩
    apply hb₀not
    exact Finset.mem_biUnion.mpr ⟨a', ha'S, by simpa [ha'eq] using ha.2⟩
  have hSimg_sub : S.image Subtype.val ⊆ A := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨a', _, rfl⟩
    exact a'.2
  have hSimg_card : (S.image Subtype.val).card = S.card :=
    Finset.card_image_of_injective S Subtype.val_injective
  have hb₀_le : (A.filter (fun a => b₀ ∈ adj a)).card ≤ A.card - S.card := by
    calc (A.filter (fun a => b₀ ∈ adj a)).card
        ≤ (A \ S.image Subtype.val).card := Finset.card_le_card hfilt_sub
      _ = A.card - (S.image Subtype.val).card := Finset.card_sdiff hSimg_sub
      _ = A.card - S.card := by rw [hSimg_card]
  have hsum := hdeg a₀.1 a₀.2 b₀ hb₀B
  omega

/-- Auxiliary: an edge `e` of cardinality 2 containing `u` has a unique other vertex `v ≠ u`. -/
lemma exists_other_vertex {V : Type*} [DecidableEq V] {e : Finset V} {u : V}
    (he2 : e.card = 2) (hu : u ∈ e) :
    ∃ v : V, v ≠ u ∧ e = {u, v} := by
  have h1 : (e.erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hu, he2]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
  have hv_mem : v ∈ e.erase u := by rw [hv]; exact Finset.mem_singleton_self v
  have hvu : v ≠ u := (Finset.mem_erase.mp hv_mem).1
  refine ⟨v, hvu, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxu : x = u
    · exact Or.inl hxu
    · right
      have : x ∈ e.erase u := Finset.mem_erase.mpr ⟨hxu, hx⟩
      rw [hv, Finset.mem_singleton] at this
      exact this
  · rintro (rfl | rfl)
    · exact hu
    · exact (Finset.mem_erase.mp hv_mem).2

/-- Lemma 9.2 (Kang–Kelly–Kühn–Methuku–Osthus, pp. 32–33). -/
theorem lemma92 : Lemma92Statement := by
  intro δ hδ0 hδ1 V _ _ n H hH2 m C hC Cw hCw_sub hdeg_le hU hCw_card hCc_card
  rcases hU with ⟨U, hU_card, hU_cover⟩
  -- Prove by induction on `S ⊆ U` that `E_S = {e ∈ H | (e ∩ S).Nonempty}` admits a valid colouring.
  suffices hmain : ∀ S : Finset V, S ⊆ U →
      let E := H.filter (fun e => (e ∩ S).Nonempty)
      ∃ φ : {e // e ∈ E} → Fin m,
        (∀ e, φ e ∈ C) ∧ IsProperColouring E φ ∧
        (∀ e : {e // e ∈ E}, ∀ w ∈ e.1, φ e ∉ Cw w) by
    have hEU : H.filter (fun e => (e ∩ U).Nonempty) = H := by
      ext e
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact hU_cover e
    obtain ⟨φ, hφC, hφP, hφF⟩ := hmain U (Finset.Subset.refl U)
    refine ⟨fun e => φ ⟨e.1, by rw [hEU]; exact e.2⟩, ?_, ?_, ?_⟩
    · intro e; exact hφC ⟨e.1, by rw [hEU]; exact e.2⟩
    · intro e f hef hinter
      exact hφP ⟨e.1, by rw [hEU]; exact e.2⟩ ⟨f.1, by rw [hEU]; exact f.2⟩
        (by intro h; injection h with h'; exact hef (Subtype.ext h')) hinter
    · intro e w hw
      exact hφF ⟨e.1, by rw [hEU]; exact e.2⟩ w hw
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    dsimp only
    have hno : ∀ e : {e // e ∈ H.filter (fun e => (e ∩ ∅).Nonempty)}, False := by
      intro e
      have := (Finset.mem_filter.mp e.2).2
      simp at this
    refine ⟨fun e => (hno e).elim, ?_, ?_, ?_⟩
    · intro e; exact (hno e).elim
    · intro e; exact (hno e).elim
    · intro e; exact (hno e).elim
  | @insert u S huS ih =>
    intro huSU
    have hSU : S ⊆ U := Finset.Subset.trans (Finset.subset_insert u S) huSU
    have hScard_lt : S.card < U.card := by
      have : (insert u S).card ≤ U.card := Finset.card_le_card huSU
      rw [Finset.card_insert_of_not_mem huS] at this
      omega
    have hScard_le : (S.card : ℝ) ≤ δ * (n : ℝ) := by
      have : (S.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast (le_of_lt hScard_lt)
      linarith
    set E_S := H.filter (fun e => (e ∩ S).Nonempty)
    set E_new := H.filter (fun e => (e ∩ insert u S).Nonempty)
    obtain ⟨φ, hφC, hφP, hφF⟩ := ih hSU
    -- New edges incident to `u` not yet in `E_S`
    set A := H.filter (fun e => u ∈ e ∧ Disjoint e S)
    have hE_union : ∀ e, e ∈ E_new ↔ e ∈ E_S ∨ e ∈ A := by
      intro e
      simp only [E_new, E_S, A, Finset.mem_filter]
      constructor
      · rintro ⟨heH, ⟨x, hx⟩⟩
        rw [Finset.mem_inter, Finset.mem_insert] at hx
        by_cases hS : (e ∩ S).Nonempty
        · exact Or.inl ⟨heH, hS⟩
        · refine Or.inr ⟨heH, ?_, ?_⟩
          · rcases hx.2 with rfl | hxS
            · exact hx.1
            · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx.1, hxS⟩⟩ hS
          · rw [Finset.disjoint_iff_inter_eq_empty]
            exact Finset.not_nonempty_iff_eq_empty.mp hS
      · rintro (⟨heH, ⟨x, hx⟩⟩ | ⟨heH, hu_e, _⟩)
        · rw [Finset.mem_inter] at hx
          exact ⟨heH, ⟨x, Finset.mem_inter.mpr ⟨hx.1, Finset.mem_insert_of_mem hx.2⟩⟩⟩
        · exact ⟨heH, ⟨u, Finset.mem_inter.mpr ⟨hu_e, Finset.mem_insert_self u S⟩⟩⟩
    have hEA_disj : Disjoint E_S A := by
      rw [Finset.disjoint_left]
      intro e heS heA
      rw [Finset.mem_filter] at heS heA
      exact Finset.nonempty_iff_ne_empty.mp heS.2
        (Finset.disjoint_iff_inter_eq_empty.mp heA.2.2)
    -- `Cstar v` = colours of edges in `E_S` incident to `v`
    let Cstar : V → Finset (Fin m) := fun v =>
      (Finset.univ.filter (fun e : {e // e ∈ E_S} => v ∈ e.1)).image φ
    have hCstar_sub : ∀ v, Cstar v ⊆ C := by
      intro v c hc
      rcases Finset.mem_image.mp hc with ⟨e, _, rfl⟩
      exact hφC e
    -- Bound `|Cstar v| ≤ |S|` for every `v ∉ S`
    have hCstar_card : ∀ v, v ∉ S → (Cstar v).card ≤ S.card := by
      intro v hvS
      calc (Cstar v).card
          ≤ (Finset.univ.filter (fun e : {e // e ∈ E_S} => v ∈ e.1)).card := Finset.card_image_le
        _ ≤ S.card := by
          have hchoose : ∀ e : {e // e ∈ E_S}, v ∈ e.1 → ∃ s ∈ S, s ≠ v ∧ e.1 = {v, s} := by
            intro e hve
            have heH : e.1 ∈ H := (Finset.mem_filter.mp e.2).1
            have hne : (e.1 ∩ S).Nonempty := (Finset.mem_filter.mp e.2).2
            obtain ⟨s, hs⟩ := hne
            rw [Finset.mem_inter] at hs
            have hsv : s ≠ v := fun h => hvS (h ▸ hs.2)
            obtain ⟨w, hwv, heq⟩ := exists_other_vertex (hH2 e.1 heH) hve
            have hsw : s = w := by
              have : s ∈ ({v, w} : Finset V) := heq ▸ hs.1
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact this.resolve_left hsv
            exact ⟨s, hs.2, hsv, hsw ▸ heq⟩
          let F := Finset.univ.filter (fun e : {e // e ∈ E_S} => v ∈ e.1)
          have hmap : ∀ e ∈ F, ∃ s ∈ S, e.1 = {v, s} := by
            intro e heF
            obtain ⟨s, hsS, _, heq⟩ := hchoose e (Finset.mem_filter.mp heF).2
            exact ⟨s, hsS, heq⟩
          choose g hgS hgeq using hmap
          refine Finset.card_le_card_of_injOn (fun e => if h : e ∈ F then g e h else v) ?_ ?_
          · intro e heF
            have heF' : e ∈ F := Finset.mem_coe.mp heF
            simp only [dif_pos heF']
            exact hgS e heF'
          · intro e1 he1 e2 he2 hge
            have he1' : e1 ∈ F := Finset.mem_coe.mp he1
            have he2' : e2 ∈ F := Finset.mem_coe.mp he2
            simp only [dif_pos he1', dif_pos he2'] at hge
            apply Subtype.ext
            rw [hgeq e1 he1', hgeq e2 he2', hge]
    -- Bound `|{v : V | c ∈ Cstar v}| ≤ 2 * |S|` for every `c`
    have hCstar_rev : ∀ c : Fin m,
        (Finset.univ.filter (fun v : V => c ∈ Cstar v)).card ≤ 2 * S.card := by
      intro c
      set M := Finset.univ.filter (fun e : {e // e ∈ E_S} => φ e = c)
      have hM_card : M.card ≤ S.card := by
        have hne : ∀ e ∈ M, (e.1 ∩ S).Nonempty := fun e _ => (Finset.mem_filter.mp e.2).2
        choose g hg using hne
        refine Finset.card_le_card_of_injOn (fun e => if h : e ∈ M then g e h else u) ?_ ?_
        · intro e heM
          have heM' : e ∈ M := Finset.mem_coe.mp heM
          simp only [dif_pos heM']
          exact (Finset.mem_inter.mp (hg e heM')).2
        · intro e1 he1 e2 he2 hge
          have he1' : e1 ∈ M := Finset.mem_coe.mp he1
          have he2' : e2 ∈ M := Finset.mem_coe.mp he2
          simp only [dif_pos he1', dif_pos he2'] at hge
          by_contra hneq
          have h1 := Finset.mem_inter.mp (hg e1 he1')
          have h2 := Finset.mem_inter.mp (hg e2 he2')
          have hinter : (e1.1 ∩ e2.1).Nonempty :=
            ⟨g e1 he1', Finset.mem_inter.mpr ⟨h1.1, hge ▸ h2.1⟩⟩
          have hφ1 : φ e1 = c := (Finset.mem_filter.mp he1').2
          have hφ2 : φ e2 = c := (Finset.mem_filter.mp he2').2
          exact hφP e1 e2 hneq (Finset.nonempty_iff_ne_empty.mp hinter) (hφ1.trans hφ2.symm)
      have hsub : Finset.univ.filter (fun v : V => c ∈ Cstar v) ⊆ M.biUnion (fun e => e.1) := by
        intro v hv
        rw [Finset.mem_filter] at hv
        rcases Finset.mem_image.mp hv.2 with ⟨e, he, hφe⟩
        rw [Finset.mem_filter] at he
        exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hφe⟩, he.2⟩
      calc (Finset.univ.filter (fun v : V => c ∈ Cstar v)).card
          ≤ (M.biUnion (fun e => e.1)).card := Finset.card_le_card hsub
        _ ≤ ∑ e ∈ M, e.1.card := Finset.card_biUnion_le
        _ = ∑ _e ∈ M, 2 := Finset.sum_congr rfl (fun e _ => hH2 e.1 (Finset.mem_filter.mp e.2).1)
        _ = M.card * 2 := by simp
        _ ≤ 2 * S.card := by omega
    -- Helper: for each `e ∈ A`, extract its other vertex `other e ≠ u` with `e = {u, other e}`
    have hA_other : ∀ e ∈ A, ∃ v : V, v ≠ u ∧ v ∉ S ∧ e = {u, v} := by
      intro e heA
      rw [Finset.mem_filter] at heA
      obtain ⟨v, hvu, heq⟩ := exists_other_vertex (hH2 e heA.1) heA.2.1
      have hvS : v ∉ S := by
        intro hv
        have : v ∈ e ∩ S := Finset.mem_inter.mpr ⟨by rw [heq]; simp, hv⟩
        exact Finset.disjoint_left.mp heA.2.2 (by rw [heq]; simp) hv
      exact ⟨v, hvu, hvS, heq⟩
    choose other hother_ne hother_notS hother_eq using hA_other
    -- Auxiliary bipartite graph `(A, B)`
    set B := C \ (Cw u ∪ Cstar u)
    let adj : Finset V → Finset (Fin m) := fun e =>
      if h : e ∈ A then B \ (Cw (other e h) ∪ Cstar (other e h)) else ∅
    have hadj_sub : ∀ e ∈ A, adj e ⊆ B := by
      intro e heA
      simp only [adj, dif_pos heA]
      exact Finset.sdiff_subset
    -- Check `|A| ≤ |B|`
    have hAB : A.card ≤ B.card := by
      have hdisj_u : Disjoint A (E_S.filter (fun e => u ∈ e)) :=
        Disjoint.mono_right (Finset.filter_subset _ _) hEA_disj.symm
      have hunion_sub : A ∪ E_S.filter (fun e => u ∈ e) ⊆ H.filter (fun e => u ∈ e) := by
        intro e he
        rcases Finset.mem_union.mp he with heA | heS
        · rw [Finset.mem_filter] at heA ⊢
          exact ⟨heA.1, heA.2.1⟩
        · rw [Finset.mem_filter] at heS ⊢
          exact ⟨(Finset.mem_filter.mp heS.1).1, heS.2⟩
      have hdeg_u : A.card + (E_S.filter (fun e => u ∈ e)).card ≤ finsetDeg H u := by
        rw [← Finset.card_union_of_disjoint hdisj_u]
        exact Finset.card_le_card hunion_sub
      have hCstar_u_le : (Cstar u).card ≤ (E_S.filter (fun e => u ∈ e)).card := by
        calc (Cstar u).card
            ≤ (Finset.univ.filter (fun e : {e // e ∈ E_S} => u ∈ e.1)).card := Finset.card_image_le
          _ = (E_S.filter (fun e => u ∈ e)).card := by
              refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
              · intro e he; exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
              · intro e1 _ e2 _ h; exact Subtype.ext h
              · intro e he
                rw [Finset.mem_filter] at he
                exact ⟨⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩
      have hB_card : C.card - ((Cw u).card + (Cstar u).card) ≤ B.card := by
        have hsubC : Cw u ∪ Cstar u ⊆ C := Finset.union_subset (hCw_sub u) (hCstar_sub u)
        rw [Finset.card_sdiff hsubC]
        have hcu : (Cw u ∪ Cstar u).card ≤ (Cw u).card + (Cstar u).card := Finset.card_union_le _ _
        omega
      have hdu := hdeg_le u
      omega
    -- Check `|A| ≤ d(e) + d(c)` for all `e ∈ A` and `c ∈ B`
    have hdeg_sum : ∀ e ∈ A, ∀ c ∈ B,
        A.card ≤ (adj e).card + (A.filter (fun e' => c ∈ adj e')).card := by
      intro e heA c hcB
      have hcC : c ∈ C := (Finset.mem_sdiff.mp hcB).1
      set v := other e heA
      have hv_notS : v ∉ S := hother_notS e heA
      -- Lower bound on `|(adj e).card|`
      have h1 : (C.card : ℝ) - (Cw u).card - (Cstar u).card - (Cw v).card - (Cstar v).card ≤
          ((adj e).card : ℝ) := by
        have hsubC1 : Cw u ∪ Cstar u ⊆ C := Finset.union_subset (hCw_sub u) (hCstar_sub u)
        have hB_ge : C.card - (Cw u).card - (Cstar u).card ≤ B.card := by
          rw [Finset.card_sdiff hsubC1]
          have := Finset.card_union_le (Cw u) (Cstar u)
          omega
        have hadj_ge : B.card - (Cw v).card - (Cstar v).card ≤ (adj e).card := by
          have hadj_eq : adj e = B \ (Cw v ∪ Cstar v) := by
            simp only [adj, dif_pos heA, v]
          rw [hadj_eq]
          have hcard_sdiff : B.card - (Cw v ∪ Cstar v).card ≤ (B \ (Cw v ∪ Cstar v)).card :=
            Finset.le_card_sdiff (Cw v ∪ Cstar v) B
          have := Finset.card_union_le (Cw v) (Cstar v)
          omega
        have hnat : C.card ≤ (adj e).card + (Cw u).card + (Cstar u).card + (Cw v).card + (Cstar v).card := by
          omega
        have hreal : (C.card : ℝ) ≤ (adj e).card + (Cw u).card + (Cstar u).card + (Cw v).card + (Cstar v).card := by
          exact_mod_cast hnat
        linarith
      have h1' : 3 * δ * (n : ℝ) ≤ ((adj e).card : ℝ) := by
        have hCwu := hCw_card u
        have hCwv := hCw_card v
        have hCsu : ((Cstar u).card : ℝ) ≤ δ * (n : ℝ) :=
          le_trans (by exact_mod_cast hCstar_card u huS) hScard_le
        have hCsv : ((Cstar v).card : ℝ) ≤ δ * (n : ℝ) :=
          le_trans (by exact_mod_cast hCstar_card v hv_notS) hScard_le
        linarith
      -- Lower bound on `|(A.filter (fun e' => c ∈ adj e')).card|`
      have hbad_card : (A.filter (fun e' => c ∉ adj e')).card ≤
          (Finset.univ.filter (fun w : V => c ∈ Cw w)).card +
          (Finset.univ.filter (fun w : V => c ∈ Cstar w)).card := by
        have hbad_inj : (A.filter (fun e' => c ∉ adj e')).card ≤
            (Finset.univ.filter (fun w : V => c ∈ Cw w ∨ c ∈ Cstar w)).card := by
          refine Finset.card_le_card_of_injOn
            (fun e' => if h : e' ∈ A then other e' h else u) ?_ ?_
          · intro e' he'
            rw [Finset.mem_filter] at he'
            simp only [dif_pos he'.1, Finset.mem_filter, Finset.mem_univ, true_and]
            have hnot : c ∉ B \ (Cw (other e' he'.1) ∪ Cstar (other e' he'.1)) := by
              simpa [adj, dif_pos he'.1] using he'.2
            rw [Finset.mem_sdiff] at hnot
            push_neg at hnot
            exact Finset.mem_union.mp (hnot hcB)
          · intro e1 he1 e2 he2 heq
            have h1A := (Finset.mem_filter.mp he1).1
            have h2A := (Finset.mem_filter.mp he2).1
            simp only [dif_pos h1A, dif_pos h2A] at heq
            rw [hother_eq e1 h1A, hother_eq e2 h2A, heq]
        calc (A.filter (fun e' => c ∉ adj e')).card
            ≤ (Finset.univ.filter (fun w : V => c ∈ Cw w ∨ c ∈ Cstar w)).card := hbad_inj
          _ = (Finset.univ.filter (fun w : V => c ∈ Cw w) ∪
               Finset.univ.filter (fun w : V => c ∈ Cstar w)).card := by
                congr 1; ext w; simp
          _ ≤ (Finset.univ.filter (fun w : V => c ∈ Cw w)).card +
              (Finset.univ.filter (fun w : V => c ∈ Cstar w)).card := Finset.card_union_le _ _
      have hpart : (A.filter (fun e' => c ∈ adj e')).card +
          (A.filter (fun e' => c ∉ adj e')).card = A.card :=
        Finset.filter_card_add_filter_neg_card_eq_card _
      have h2' : (A.card : ℝ) - 3 * δ * (n : ℝ) ≤
          ((A.filter (fun e' => c ∈ adj e')).card : ℝ) := by
        have hbad_r : ((A.filter (fun e' => c ∉ adj e')).card : ℝ) ≤
            ((Finset.univ.filter (fun w : V => c ∈ Cw w)).card : ℝ) +
            ((Finset.univ.filter (fun w : V => c ∈ Cstar w)).card : ℝ) := by
          exact_mod_cast hbad_card
        have hCcw := hCc_card c hcC
        have hCsr : ((Finset.univ.filter (fun w : V => c ∈ Cstar w)).card : ℝ) ≤ 2 * δ * (n : ℝ) := by
          have : ((Finset.univ.filter (fun w : V => c ∈ Cstar w)).card : ℝ) ≤ 2 * (S.card : ℝ) := by
            exact_mod_cast hCstar_rev c
          linarith
        have hpart_r : ((A.filter (fun e' => c ∈ adj e')).card : ℝ) +
            ((A.filter (fun e' => c ∉ adj e')).card : ℝ) = (A.card : ℝ) := by
          exact_mod_cast hpart
        linarith
      have hsum_r : (A.card : ℝ) ≤
          ((adj e).card : ℝ) + ((A.filter (fun e' => c ∈ adj e')).card : ℝ) := by
        linarith
      exact_mod_cast hsum_r
    -- Apply Proposition 9.1 to get a matching `f : {e // e ∈ A} → Fin m`
    obtain ⟨f, hf_inj, hf_adj⟩ := prop91 A B adj hadj_sub hAB hdeg_sum
    -- Extend `φ` to `E_new`
    let φ' : {e // e ∈ E_new} → Fin m := fun e =>
      if hS : e.1 ∈ E_S then φ ⟨e.1, hS⟩
      else f ⟨e.1, (hE_union e.1).mp e.2 |>.resolve_left hS⟩
    refine ⟨φ', ?_, ?_, ?_⟩
    · -- Every colour lies in `C`
      intro e
      dsimp only [φ']
      split_ifs with hS
      · exact hφC ⟨e.1, hS⟩
      · have heA : e.1 ∈ A := ((hE_union e.1).mp e.2).resolve_left hS
        exact (Finset.mem_sdiff.mp (hadj_sub e.1 heA (hf_adj ⟨e.1, heA⟩))).1
    · -- Proper edge-colouring of `E_new`
      intro e1 e2 hne hinter
      dsimp only [φ']
      split_ifs with h1 h2 h2'
      · exact hφP ⟨e1.1, h1⟩ ⟨e2.1, h2⟩
          (fun h => hne (Subtype.ext (congrArg (Subtype.val : {e // e ∈ E_S} → Finset V) h))) hinter
      · -- `e1 ∈ E_S`, `e2 ∈ A`
        intro heq
        have he2A : e2.1 ∈ A := ((hE_union e2.1).mp e2.2).resolve_left h2
        have hf2 := hf_adj ⟨e2.1, he2A⟩
        simp only [adj, dif_pos he2A, Finset.mem_sdiff, Finset.mem_union] at hf2
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hinter
        rw [Finset.mem_inter] at hx
        have hx2 : x ∈ ({u, other e2.1 he2A} : Finset V) := (hother_eq e2.1 he2A) ▸ hx.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
        have hmem_star : φ ⟨e1.1, h1⟩ ∈ Cstar x :=
          Finset.mem_image.mpr ⟨⟨e1.1, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩, rfl⟩
        rw [heq] at hmem_star
        rcases hx2 with rfl | rfl
        · exact (Finset.mem_sdiff.mp hf2.1).2 (Finset.mem_union.mpr (Or.inr hmem_star))
        · exact hf2.2 (Or.inr hmem_star)
      · -- `e1 ∈ A`, `e2 ∈ E_S`
        intro heq
        have he1A : e1.1 ∈ A := ((hE_union e1.1).mp e1.2).resolve_left h1
        have hf1 := hf_adj ⟨e1.1, he1A⟩
        simp only [adj, dif_pos he1A, Finset.mem_sdiff, Finset.mem_union] at hf1
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hinter
        rw [Finset.mem_inter] at hx
        have hx1 : x ∈ ({u, other e1.1 he1A} : Finset V) := (hother_eq e1.1 he1A) ▸ hx.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        have hmem_star : φ ⟨e2.1, h2'⟩ ∈ Cstar x :=
          Finset.mem_image.mpr ⟨⟨e2.1, h2'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩, rfl⟩
        rw [← heq] at hmem_star
        rcases hx1 with rfl | rfl
        · exact (Finset.mem_sdiff.mp hf1.1).2 (Finset.mem_union.mpr (Or.inr hmem_star))
        · exact hf1.2 (Or.inr hmem_star)
      · -- `e1 ∈ A`, `e2 ∈ A`
        intro heq
        exact hne (Subtype.ext (congrArg (Subtype.val : {e // e ∈ A} → Finset V) (hf_inj heq)))
    · -- Forbidden lists avoided
      intro e w hw
      dsimp only [φ']
      split_ifs with hS
      · exact hφF ⟨e.1, hS⟩ w hw
      · have heA : e.1 ∈ A := ((hE_union e.1).mp e.2).resolve_left hS
        have hfe := hf_adj ⟨e.1, heA⟩
        simp only [adj, dif_pos heA, Finset.mem_sdiff, Finset.mem_union] at hfe
        have hwe : w ∈ ({u, other e.1 heA} : Finset V) := (hother_eq e.1 heA) ▸ hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwe
        rcases hwe with rfl | rfl
        · exact fun h => (Finset.mem_sdiff.mp hfe.1).2 (Finset.mem_union.mpr (Or.inl h))
        · exact fun h => hfe.2 (Or.inl h)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Lemma92.Main
