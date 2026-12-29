import Mathlib
import ErdosFaberLovasz.Specs.Lem51Aux

/-!
# Observation 5.2, Proposition 5.3, and Proposition 5.4 (Section 5 of KKMMO)

This module proves `Obs52Statement`, `Prop53Statement`, and `Prop54Statement` from
`ErdosFaberLovasz.Specs.Lem51Aux`.
-/

namespace ErdosFaberLovasz.Impl.Thm61Fixed.Lem51Aux.Match

open Finset
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Lem51Aux

section CoLineHelpers

variable {V : Type} [DecidableEq V]

/-- The set of `2k` edges covered by a co-line matching `M : Fin k → Finset V × Finset V`. -/
private def matchingEdges {k : ℕ} (M : Fin k → Finset V × Finset V) : Finset (Finset V) :=
  (Finset.univ : Finset (Fin k)).biUnion (fun i => {(M i).1, (M i).2})

private lemma mem_matchingEdges_iff {k : ℕ} (M : Fin k → Finset V × Finset V) (e : Finset V) :
    e ∈ matchingEdges M ↔ ∃ i : Fin k, e = (M i).1 ∨ e = (M i).2 := by
  simp [matchingEdges]

private lemma matchingEdges_subset {H : Finset (Finset V)} {k : ℕ}
    {M : Fin k → Finset V × Finset V} (hM : IsCoLineMatching H M) :
    matchingEdges M ⊆ H := by
  intro e he
  rcases (mem_matchingEdges_iff M e).mp he with ⟨i, rfl | rfl⟩
  · exact (hM.1 i).1
  · exact (hM.1 i).2.1

private lemma matchingEdges_card {H : Finset (Finset V)} {k : ℕ}
    {M : Fin k → Finset V × Finset V} (hM : IsCoLineMatching H M) :
    (matchingEdges M).card = 2 * k := by
  unfold matchingEdges
  rw [Finset.card_biUnion]
  · have hpair : ∀ i : Fin k, ({(M i).1, (M i).2} : Finset (Finset V)).card = 2 := by
      intro i
      exact Finset.card_pair (hM.1 i).2.2.1
    simp [hpair, mul_comm]
  · intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro e hei hej
    simp only [mem_insert, mem_singleton] at hei hej
    have h := hM.2 i j hij
    rcases hei with rfl | rfl <;> rcases hej with h1 | h2
    · exact h.1 h1
    · exact h.2.1 h2
    · exact h.2.2.1 h1
    · exact h.2.2.2 h2

private lemma coLineMatching_two_mul_le {H : Finset (Finset V)} {k : ℕ}
    {M : Fin k → Finset V × Finset V} (hM : IsCoLineMatching H M) :
    2 * k ≤ H.card := by
  rw [← matchingEdges_card hM]
  exact Finset.card_le_card (matchingEdges_subset hM)

private lemma coLineMatching_mono {A H : Finset (Finset V)} (hAH : A ⊆ H) {k : ℕ}
    {M : Fin k → Finset V × Finset V} (hM : IsCoLineMatching A M) :
    IsCoLineMatching H M := by
  refine ⟨fun i => ?_, hM.2⟩
  exact ⟨hAH (hM.1 i).1, hAH (hM.1 i).2.1, (hM.1 i).2.2.1, (hM.1 i).2.2.2⟩

private lemma coLineMatching_take {H : Finset (Finset V)} {k t : ℕ} (htk : t ≤ k)
    {M : Fin k → Finset V × Finset V} (hM : IsCoLineMatching H M) :
    IsCoLineMatching H (fun i : Fin t => M ⟨i.1, lt_of_lt_of_le i.2 htk⟩) := by
  refine ⟨fun i => hM.1 ⟨i.1, lt_of_lt_of_le i.2 htk⟩, fun i j hij => ?_⟩
  apply hM.2
  intro h
  apply hij
  exact Fin.ext (Fin.mk.inj h)

end CoLineHelpers

/-- Observation 5.2 of Kang--Kelly--Kühn--Methuku--Osthus (Section 5, p. 10). -/
theorem obs52 : Obs52Statement := by
  intro V _ _ n _ H k M hk hM
  classical
  let t : ℕ := H.card - n
  have htk : t ≤ k := hk
  let M' : Fin t → Finset V × Finset V := fun i => M ⟨i.1, lt_of_lt_of_le i.2 htk⟩
  have hM' : IsCoLineMatching H M' := coLineMatching_take htk hM
  let P : Finset (Finset V) := matchingEdges M'
  have hPH : P ⊆ H := matchingEdges_subset hM'
  have hPcard : P.card = 2 * t := matchingEdges_card hM'
  have h2t : 2 * t ≤ H.card := coLineMatching_two_mul_le hM'
  have ht_le_n : t ≤ n := by omega
  let R : Finset (Finset V) := H \ P
  have hRcard : R.card ≤ n - t := by
    have : R.card = H.card - P.card := Finset.card_sdiff hPH
    omega
  let eR : {e // e ∈ R} ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  let φ : {e // e ∈ H} → Fin n := fun e =>
    if h : e.1 ∈ P then
      let i : Fin t := Classical.choose ((mem_matchingEdges_iff M' e.1).mp h)
      ⟨i.1, lt_of_lt_of_le i.2 ht_le_n⟩
    else
      let j : Fin R.card := eR ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
      ⟨t + j.1, by omega⟩
  have hφ_P : ∀ (e : {e // e ∈ H}) (i : Fin t),
      (e.1 = (M' i).1 ∨ e.1 = (M' i).2) → φ e = ⟨i.1, lt_of_lt_of_le i.2 ht_le_n⟩ := by
    intro e i hi
    have heP : e.1 ∈ P := (mem_matchingEdges_iff M' e.1).mpr ⟨i, hi⟩
    simp only [φ, dif_pos heP]
    set i0 : Fin t := Classical.choose ((mem_matchingEdges_iff M' e.1).mp heP)
    have hi0 : e.1 = (M' i0).1 ∨ e.1 = (M' i0).2 :=
      Classical.choose_spec ((mem_matchingEdges_iff M' e.1).mp heP)
    have heq : i0 = i := by
      by_contra hne
      have hdisj := hM'.2 i0 i hne
      rcases hi0 with h1 | h1 <;> rcases hi with h2 | h2
      · exact hdisj.1 (h1.symm.trans h2)
      · exact hdisj.2.1 (h1.symm.trans h2)
      · exact hdisj.2.2.1 (h1.symm.trans h2)
      · exact hdisj.2.2.2 (h1.symm.trans h2)
    simp [heq]
  have hφ_lt_t : ∀ (e : {e // e ∈ H}), (φ e).1 < t ↔ e.1 ∈ P := by
    intro e
    by_cases heP : e.1 ∈ P
    · simp only [φ, dif_pos heP, heP, iff_true]
      exact (Classical.choose ((mem_matchingEdges_iff M' e.1).mp heP)).2
    · simp only [φ, dif_neg heP, heP, iff_false]
      omega
  refine ⟨φ, ?_, ?_⟩
  · -- Proper colouring
    intro e f hef hinter hcol
    by_cases heP : e.1 ∈ P
    · have hfP : f.1 ∈ P := by
        rw [← hφ_lt_t f, ← hcol, hφ_lt_t e]
        exact heP
      rcases (mem_matchingEdges_iff M' e.1).mp heP with ⟨ie, hie⟩
      rcases (mem_matchingEdges_iff M' f.1).mp hfP with ⟨if_, hif⟩
      have hce := hφ_P e ie hie
      have hcf := hφ_P f if_ hif
      have hie_eq : ie = if_ := by
        apply Fin.ext
        have : (φ e).1 = (φ f).1 := congrArg Fin.val hcol
        simpa [hce, hcf] using this
      subst hie_eq
      have hne : e.1 ≠ f.1 := fun h => hef (Subtype.ext h)
      rcases hie with h1 | h1 <;> rcases hif with h2 | h2
      · exact hne (h1.trans h2.symm)
      · rw [h1, h2] at hinter
        exact hinter (hM'.1 ie).2.2.2
      · rw [h1, h2, Finset.inter_comm] at hinter
        exact hinter (hM'.1 ie).2.2.2
      · exact hne (h1.trans h2.symm)
    · have hfP : f.1 ∉ P := by
        intro hfP
        have : (φ f).1 < t := (hφ_lt_t f).mpr hfP
        rw [← hcol] at this
        exact heP ((hφ_lt_t e).mp this)
      have hval : (φ e).1 = (φ f).1 := congrArg Fin.val hcol
      simp only [φ, dif_neg heP, dif_neg hfP] at hval
      have hjeq : eR ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, heP⟩⟩ =
          eR ⟨f.1, Finset.mem_sdiff.mpr ⟨f.2, hfP⟩⟩ := by
        apply Fin.ext
        omega
      have hsub := eR.injective hjeq
      exact hef (Subtype.ext (Subtype.mk.inj hsub))
  · -- Each colour used at most twice
    intro c
    unfold classCard
    by_cases hc : c.1 < t
    · let i : Fin t := ⟨c.1, hc⟩
      have himg : ((Finset.univ.filter (fun e : {e // e ∈ H} => φ e = c)).image Subtype.val) ⊆
          {(M' i).1, (M' i).2} := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
        have hcol : φ e = c := (Finset.mem_filter.mp he).2
        have heP : e.1 ∈ P := (hφ_lt_t e).mp (by rw [hcol]; exact hc)
        rcases (mem_matchingEdges_iff M' e.1).mp heP with ⟨j, hj⟩
        have hcj := hφ_P e j hj
        have hji : j = i := by
          apply Fin.ext
          have : (φ e).1 = c.1 := congrArg Fin.val hcol
          simpa [hcj, i] using this
        subst hji
        simpa using hj
      calc (Finset.univ.filter (fun e : {e // e ∈ H} => φ e = c)).card
          = ((Finset.univ.filter (fun e : {e // e ∈ H} => φ e = c)).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ({(M' i).1, (M' i).2} : Finset (Finset V)).card := Finset.card_le_card himg
        _ ≤ 2 := Finset.card_le_two
    · have hle1 : (Finset.univ.filter (fun e : {e // e ∈ H} => φ e = c)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro e he f hf
        have hce : φ e = c := (Finset.mem_filter.mp he).2
        have hcf : φ f = c := (Finset.mem_filter.mp hf).2
        have heP : e.1 ∉ P := fun h => hc (by rw [← hce]; exact (hφ_lt_t e).mpr h)
        have hfP : f.1 ∉ P := fun h => hc (by rw [← hcf]; exact (hφ_lt_t f).mpr h)
        have hval : (φ e).1 = (φ f).1 := congrArg Fin.val (hce.trans hcf.symm)
        simp only [φ, dif_neg heP, dif_neg hfP] at hval
        have hjeq : eR ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, heP⟩⟩ =
            eR ⟨f.1, Finset.mem_sdiff.mpr ⟨f.2, hfP⟩⟩ := by
          apply Fin.ext
          omega
        exact Subtype.ext (Subtype.mk.inj (eR.injective hjeq))
      omega

/-- Proposition 5.3 of Kang--Kelly--Kühn--Methuku--Osthus (Section 5, p. 10). -/
theorem prop53 : Prop53Statement := by
  intro V _ _ n hV H _ ⟨e, he_inj, he_mem, he_inter, he_useful⟩
  classical
  let t : ℕ := H.card - n
  let E : Finset (Finset V) := (Finset.univ : Finset (Fin (2 * t))).image e
  -- Build `m` distinct edges in `H \ E`, each disjoint from one member of pair `j`, by induction.
  have hbuild : ∀ m : ℕ, ∀ (_hm : m ≤ t),
      ∃ f : Fin m → Finset V,
        Function.Injective f ∧
        (∀ j : Fin m, f j ∈ H \ E) ∧
        (∀ j : Fin m,
          e ⟨2 * j.1, by omega⟩ ∩ f j = ∅ ∨
          e ⟨2 * j.1 + 1, by omega⟩ ∩ f j = ∅) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      obtain ⟨f, hf_inj, hf_mem, hf_disj⟩ := ih (by omega)
      let i0 : Fin (2 * t) := ⟨2 * m, by omega⟩
      let i1 : Fin (2 * t) := ⟨2 * m + 1, by omega⟩
      let a : Finset V := e i0
      let b : Finset V := e i1
      have huseful : IsUsefulPair n H a b := he_useful ⟨m, by omega⟩
      let B : Finset (Finset V) := edgeNB H a ∩ edgeNB H b
      have hB : B.card + 2 ≤ n := huseful.2.2
      let U : Finset (Finset V) := (H \ E) \ B
      have hH_sub : H ⊆ B ∪ ({a, b} ∪ U) := by
        intro x hx
        by_cases hxab : x = a ∨ x = b
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simpa using hxab))
        · push_neg at hxab
          by_cases hxE : x ∈ E
          · rcases Finset.mem_image.mp hxE with ⟨idx, _, rfl⟩
            have hidx0 : idx ≠ i0 := fun h => hxab.1 (congrArg e h)
            have hidx1 : idx ≠ i1 := fun h => hxab.2 (congrArg e h)
            have ha_int : a ∩ e idx ≠ ∅ := he_inter i0 idx hidx0.symm
            have hb_int : b ∩ e idx ≠ ∅ := he_inter i1 idx hidx1.symm
            have hxB : e idx ∈ B := by
              simp only [B, edgeNB, Finset.mem_inter, Finset.mem_filter]
              exact ⟨⟨hx, hxab.1, ha_int⟩, ⟨hx, hxab.2, hb_int⟩⟩
            exact Finset.mem_union_left _ hxB
          · by_cases hxB : x ∈ B
            · exact Finset.mem_union_left _ hxB
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, hxE⟩, hxB⟩))
      have hU_ge : t ≤ U.card := by
        have hcard : H.card ≤ B.card + (2 + U.card) := by
          calc H.card
              ≤ (B ∪ ({a, b} ∪ U)).card := Finset.card_le_card hH_sub
            _ ≤ B.card + ({a, b} ∪ U).card := Finset.card_union_le _ _
            _ ≤ B.card + (({a, b} : Finset (Finset V)).card + U.card) :=
                Nat.add_le_add_left (Finset.card_union_le _ _) _
            _ ≤ B.card + (2 + U.card) :=
                Nat.add_le_add_left (Nat.add_le_add_right Finset.card_le_two _) _
        omega
      let used : Finset (Finset V) := (Finset.univ : Finset (Fin m)).image f
      have hused_le : used.card ≤ m := by
        calc used.card
            ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
          _ = m := by simp
      have hdiff_ne : (U \ used).Nonempty := by
        apply Finset.card_pos.mp
        have hsub : U.card - used.card ≤ (U \ used).card := Finset.le_card_sdiff used U
        omega
      obtain ⟨x, hx⟩ := hdiff_ne
      have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
      have hx_not_used : x ∉ used := (Finset.mem_sdiff.mp hx).2
      have hxHE : x ∈ H \ E := (Finset.mem_sdiff.mp hxU).1
      have hx_not_B : x ∉ B := (Finset.mem_sdiff.mp hxU).2
      have hxH : x ∈ H := (Finset.mem_sdiff.mp hxHE).1
      have hx_not_E : x ∉ E := (Finset.mem_sdiff.mp hxHE).2
      have hx_ne_a : x ≠ a := fun h => hx_not_E (h ▸ Finset.mem_image_of_mem e (Finset.mem_univ i0))
      have hx_ne_b : x ≠ b := fun h => hx_not_E (h ▸ Finset.mem_image_of_mem e (Finset.mem_univ i1))
      have hx_disj : a ∩ x = ∅ ∨ b ∩ x = ∅ := by
        by_contra hboth
        push_neg at hboth
        apply hx_not_B
        simp only [B, edgeNB, Finset.mem_inter, Finset.mem_filter]
        exact ⟨⟨hxH, hx_ne_a, hboth.1⟩, ⟨hxH, hx_ne_b, hboth.2⟩⟩
      let f' : Fin (m + 1) → Finset V := fun j =>
        if h : j.1 < m then f ⟨j.1, h⟩ else x
      refine ⟨f', ?_, ?_, ?_⟩
      · intro j1 j2 hj
        by_cases h1 : j1.1 < m <;> by_cases h2 : j2.1 < m
        · simp only [f', dif_pos h1, dif_pos h2] at hj
          have := hf_inj hj
          exact Fin.ext (Fin.mk.inj this)
        · simp only [f', dif_pos h1, dif_neg h2] at hj
          exfalso
          exact hx_not_used (hj ▸ Finset.mem_image_of_mem f (Finset.mem_univ (⟨j1.1, h1⟩ : Fin m)))
        · simp only [f', dif_neg h1, dif_pos h2] at hj
          exfalso
          exact hx_not_used (hj.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ (⟨j2.1, h2⟩ : Fin m)))
        · apply Fin.ext
          omega
      · intro j
        by_cases hj : j.1 < m
        · simp only [f', dif_pos hj]
          exact hf_mem ⟨j.1, hj⟩
        · simp only [f', dif_neg hj]
          exact hxHE
      · intro j
        by_cases hj : j.1 < m
        · simp only [f', dif_pos hj]
          exact hf_disj ⟨j.1, hj⟩
        · simp only [f', dif_neg hj]
          have hjm : j.1 = m := by omega
          simpa [a, b, i0, i1, hjm] using hx_disj
  obtain ⟨f, hf_inj, hf_mem, hf_disj⟩ := hbuild t le_rfl
  let firstEdge : Fin t → Finset V := fun i =>
    if e ⟨2 * i.1, by omega⟩ ∩ f i = ∅ then
      e ⟨2 * i.1, by omega⟩
    else
      e ⟨2 * i.1 + 1, by omega⟩
  let M : Fin t → Finset V × Finset V := fun i => (firstEdge i, f i)
  have hfirst_in_E : ∀ i : Fin t, firstEdge i ∈ E := by
    intro i
    unfold firstEdge
    split_ifs
    · exact Finset.mem_image_of_mem e (Finset.mem_univ _)
    · exact Finset.mem_image_of_mem e (Finset.mem_univ _)
  have hfirst_inj : Function.Injective firstEdge := by
    intro i j hij
    unfold firstEdge at hij
    split_ifs at hij <;>
    · have hval := Fin.mk.inj (he_inj hij)
      exact Fin.ext (by omega)
  have hM : IsCoLineMatching H M := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have hfH : f i ∈ H := (Finset.mem_sdiff.mp (hf_mem i)).1
      have hf_not_E : f i ∉ E := (Finset.mem_sdiff.mp (hf_mem i)).2
      have h1H : firstEdge i ∈ H := by
        unfold firstEdge
        split_ifs <;> exact he_mem _
      have hne : firstEdge i ≠ f i := fun h => hf_not_E (h ▸ hfirst_in_E i)
      have hdisj : firstEdge i ∩ f i = ∅ := by
        unfold firstEdge
        split_ifs with h
        · exact h
        · exact (hf_disj i).resolve_left h
      exact ⟨h1H, hfH, hne, hdisj⟩
    · have h11 : firstEdge i ≠ firstEdge j := fun h => hij (hfirst_inj h)
      have h12 : firstEdge i ≠ f j := fun h =>
        (Finset.mem_sdiff.mp (hf_mem j)).2 (h ▸ hfirst_in_E i)
      have h21 : f i ≠ firstEdge j := fun h =>
        (Finset.mem_sdiff.mp (hf_mem i)).2 (h.symm ▸ hfirst_in_E j)
      have h22 : f i ≠ f j := fun h => hij (hf_inj h)
      exact ⟨h11, h12, h21, h22⟩
  exact obs52 n hV H t M le_rfl hM

/-- Proposition 5.4 of Kang--Kelly--Kühn--Methuku--Osthus (Section 5, p. 10). -/
theorem prop54 : Prop54Statement := by
  intro V _ _ n hV H A hlin hAH hAcard huseful
  classical
  let S : Finset ℕ := (Finset.range (A.card + 1)).filter
    (fun k => ∃ M : Fin k → Finset V × Finset V, IsCoLineMatching A M)
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos _, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hS_ne : S.Nonempty := ⟨0, h0⟩
  let k : ℕ := S.max' hS_ne
  have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨M, hM⟩ := (Finset.mem_filter.mp hk_mem).2
  by_cases hkt : H.card - n ≤ k
  · exact obs52 n hV H k M hkt (coLineMatching_mono hAH hM)
  · push_neg at hkt
    let P : Finset (Finset V) := matchingEdges M
    have hPA : P ⊆ A := matchingEdges_subset hM
    have hPcard : P.card = 2 * k := matchingEdges_card hM
    let A' : Finset (Finset V) := A \ P
    have hA'card : 2 * (H.card - n) ≤ A'.card := by
      have : A'.card = A.card - P.card := Finset.card_sdiff hPA
      omega
    -- Every two distinct edges in `A'` must intersect, by maximality of `k`.
    have hA'_inter : ∀ u ∈ A', ∀ v ∈ A', u ≠ v → u ∩ v ≠ ∅ := by
      intro u hu v hv huv hdisj
      have huA : u ∈ A := (Finset.mem_sdiff.mp hu).1
      have hu_not_P : u ∉ P := (Finset.mem_sdiff.mp hu).2
      have hvA : v ∈ A := (Finset.mem_sdiff.mp hv).1
      have hv_not_P : v ∉ P := (Finset.mem_sdiff.mp hv).2
      let M' : Fin (k + 1) → Finset V × Finset V := fun i =>
        if h : i.1 < k then M ⟨i.1, h⟩ else (u, v)
      have hM' : IsCoLineMatching A M' := by
        refine ⟨fun i => ?_, fun i j hij => ?_⟩
        · by_cases hi : i.1 < k
          · simp only [M', dif_pos hi]
            exact hM.1 ⟨i.1, hi⟩
          · simp only [M', dif_neg hi]
            exact ⟨huA, hvA, huv, hdisj⟩
        · by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
          · simp only [M', dif_pos hi, dif_pos hj]
            apply hM.2
            intro h
            exact hij (Fin.ext (Fin.mk.inj h))
          · simp only [M', dif_pos hi, dif_neg hj]
            have h1u : (M ⟨i.1, hi⟩).1 ≠ u := fun h =>
              hu_not_P ((mem_matchingEdges_iff M u).mpr ⟨⟨i.1, hi⟩, Or.inl h.symm⟩)
            have h1v : (M ⟨i.1, hi⟩).1 ≠ v := fun h =>
              hv_not_P ((mem_matchingEdges_iff M v).mpr ⟨⟨i.1, hi⟩, Or.inl h.symm⟩)
            have h2u : (M ⟨i.1, hi⟩).2 ≠ u := fun h =>
              hu_not_P ((mem_matchingEdges_iff M u).mpr ⟨⟨i.1, hi⟩, Or.inr h.symm⟩)
            have h2v : (M ⟨i.1, hi⟩).2 ≠ v := fun h =>
              hv_not_P ((mem_matchingEdges_iff M v).mpr ⟨⟨i.1, hi⟩, Or.inr h.symm⟩)
            exact ⟨h1u, h1v, h2u, h2v⟩
          · simp only [M', dif_neg hi, dif_pos hj]
            have hu1 : u ≠ (M ⟨j.1, hj⟩).1 := fun h =>
              hu_not_P ((mem_matchingEdges_iff M u).mpr ⟨⟨j.1, hj⟩, Or.inl h⟩)
            have hu2 : u ≠ (M ⟨j.1, hj⟩).2 := fun h =>
              hu_not_P ((mem_matchingEdges_iff M u).mpr ⟨⟨j.1, hj⟩, Or.inr h⟩)
            have hv1 : v ≠ (M ⟨j.1, hj⟩).1 := fun h =>
              hv_not_P ((mem_matchingEdges_iff M v).mpr ⟨⟨j.1, hj⟩, Or.inl h⟩)
            have hv2 : v ≠ (M ⟨j.1, hj⟩).2 := fun h =>
              hv_not_P ((mem_matchingEdges_iff M v).mpr ⟨⟨j.1, hj⟩, Or.inr h⟩)
            exact ⟨hu1, hu2, hv1, hv2⟩
          · exfalso
            apply hij
            apply Fin.ext
            omega
      have hk1_le : k + 1 ≤ A.card := by
        have := coLineMatching_two_mul_le hM'
        omega
      have hk1_mem : k + 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le hk1_le, M', hM'⟩
      have hk1_le_k : k + 1 ≤ k := Finset.le_max' S (k + 1) hk1_mem
      omega
    -- Embed `Fin (2 * (H.card - n))` into `A'` and apply Proposition 5.3.
    let eA' : Fin A'.card ≃ {x // x ∈ A'} := (Fintype.equivFinOfCardEq (Fintype.card_coe A')).symm
    let e : Fin (2 * (H.card - n)) → Finset V := fun i =>
      (eA' ⟨i.1, lt_of_lt_of_le i.2 hA'card⟩).1
    have he_inj : Function.Injective e := by
      intro i j hij
      have hsub : eA' ⟨i.1, lt_of_lt_of_le i.2 hA'card⟩ = eA' ⟨j.1, lt_of_lt_of_le j.2 hA'card⟩ :=
        Subtype.ext hij
      exact Fin.ext (Fin.mk.inj (eA'.injective hsub))
    have he_in_A' : ∀ i, e i ∈ A' := fun i => (eA' ⟨i.1, lt_of_lt_of_le i.2 hA'card⟩).2
    have he_in_A : ∀ i, e i ∈ A := fun i => (Finset.mem_sdiff.mp (he_in_A' i)).1
    have he_in_H : ∀ i, e i ∈ H := fun i => hAH (he_in_A i)
    have he_inter : ∀ i j, i ≠ j → e i ∩ e j ≠ ∅ := fun i j hij =>
      hA'_inter (e i) (he_in_A' i) (e j) (he_in_A' j) (fun h => hij (he_inj h))
    have he_useful : ∀ i : Fin (H.card - n),
        IsUsefulPair n H (e ⟨2 * i.1, by omega⟩) (e ⟨2 * i.1 + 1, by omega⟩) := by
      intro i
      have hne_idx : (⟨2 * i.1, by omega⟩ : Fin (2 * (H.card - n))) ≠ ⟨2 * i.1 + 1, by omega⟩ := by
        intro h
        have := Fin.mk.inj h
        omega
      exact huseful (e ⟨2 * i.1, by omega⟩) (he_in_A _) (e ⟨2 * i.1 + 1, by omega⟩) (he_in_A _)
        (fun h => hne_idx (he_inj h)) (he_inter _ _ hne_idx)
    exact prop53 n hV H hlin ⟨e, he_inj, he_in_H, he_inter, he_useful⟩

/-- Combined bundle for target `Targets.LEM51F_MATCH`. -/
theorem match_bundle :
    Obs52Statement ∧ Prop53Statement ∧ Prop54Statement :=
  ⟨obs52, prop53, prop54⟩

end ErdosFaberLovasz.Impl.Thm61Fixed.Lem51Aux.Match
