import ErdosFaberLovasz.Specs.Kahn46VuTestsAux

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46VuTestsPacking

open Finset
open ErdosFaberLovasz.Specs.Kahn46VuAux.Vu
open ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux
open ErdosFaberLovasz.Specs.Kahn46VuTestsAux

section GreedyPack

variable {V : Type*} [DecidableEq V]

private lemma greedy_pack_aux (H : Finset V) (s : ℝ) (hs : 1 ≤ s) :
    ∀ n : ℕ, ∀ P : Finset (Finset V),
      P.card = n →
      (∀ A ∈ P, A.Nonempty) →
      (P : Set (Finset V)).PairwiseDisjoint id →
      P.biUnion id = H →
      (∀ A ∈ P, (A.card : ℝ) ≤ s) →
      ∃ U : Finset (Finset V),
        U.biUnion id = H ∧
        (∀ B ∈ U, (B.card : ℝ) ≤ s) ∧
        (∀ A ∈ P, ∃ B ∈ U, A ⊆ B) ∧
        ((U.card : ℝ) ≤ 2 * (H.card : ℝ) / s + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hPcard hPne hPdisj hPcover hPsize
    classical
    by_cases hmerge : ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ ((A ∪ B).card : ℝ) ≤ s
    · rcases hmerge with ⟨A, hAP, B, hBP, hAB, hABsize⟩
      let Q : Finset (Finset V) := (P.erase A).erase B
      let P' : Finset (Finset V) := insert (A ∪ B) Q
      have hB_in_erase : B ∈ P.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hBP⟩
      have hQ_card : Q.card + 2 = P.card := by
        have h1 : Q.card + 1 = (P.erase A).card := Finset.card_erase_add_one hB_in_erase
        have h2 : (P.erase A).card + 1 = P.card := Finset.card_erase_add_one hAP
        omega
      have hP'_lt : P'.card < n := by
        have hle : P'.card ≤ Q.card + 1 := Finset.card_insert_le _ _
        omega
      have hP'_ne : ∀ X ∈ P', X.Nonempty := by
        intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hXQ
        · exact (hPne A hAP).mono Finset.subset_union_left
        · exact hPne X (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hXQ))
      have hP'_disj : (P' : Set (Finset V)).PairwiseDisjoint id := by
        intro X hX Y hY hXY
        rw [Finset.mem_coe] at hX hY
        rcases Finset.mem_insert.mp hX with rfl | hXQ <;>
        rcases Finset.mem_insert.mp hY with rfl | hYQ
        · exact (hXY rfl).elim
        · have hYP : Y ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hYQ)
          have hYA : Y ≠ A := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hYQ)).1
          have hYB : Y ≠ B := (Finset.mem_erase.mp hYQ).1
          exact Finset.disjoint_union_left.mpr
            ⟨hPdisj hAP hYP hYA.symm, hPdisj hBP hYP hYB.symm⟩
        · have hXP : X ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hXQ)
          have hXA : X ≠ A := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hXQ)).1
          have hXB : X ≠ B := (Finset.mem_erase.mp hXQ).1
          exact Finset.disjoint_union_right.mpr
            ⟨hPdisj hXP hAP hXA, hPdisj hXP hBP hXB⟩
        · exact hPdisj (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hXQ))
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hYQ)) hXY
      have hP'_cover : P'.biUnion id = H := by
        rw [← hPcover]
        ext v
        simp only [P', Q, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase, id_eq]
        constructor
        · rintro ⟨X, rfl | ⟨_, _, hXP⟩, hvX⟩
          · rcases Finset.mem_union.mp hvX with hvA | hvB
            · exact ⟨A, hAP, hvA⟩
            · exact ⟨B, hBP, hvB⟩
          · exact ⟨X, hXP, hvX⟩
        · rintro ⟨X, hXP, hvX⟩
          by_cases hXA : X = A
          · exact ⟨A ∪ B, Or.inl rfl, Finset.mem_union_left _ (hXA ▸ hvX)⟩
          · by_cases hXB : X = B
            · exact ⟨A ∪ B, Or.inl rfl, Finset.mem_union_right _ (hXB ▸ hvX)⟩
            · exact ⟨X, Or.inr ⟨hXB, hXA, hXP⟩, hvX⟩
      have hP'_size : ∀ X ∈ P', (X.card : ℝ) ≤ s := by
        intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hXQ
        · exact hABsize
        · exact hPsize X (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hXQ))
      obtain ⟨U, hUcov, hUsize, hUsub, hUcard⟩ :=
        ih P'.card hP'_lt P' rfl hP'_ne hP'_disj hP'_cover hP'_size
      refine ⟨U, hUcov, hUsize, ?_, hUcard⟩
      intro X hXP
      by_cases hXA : X = A
      · subst hXA
        obtain ⟨Y, hYU, hsub⟩ := hUsub (X ∪ B) (Finset.mem_insert_self _ _)
        exact ⟨Y, hYU, Finset.subset_union_left.trans hsub⟩
      · by_cases hXB : X = B
        · subst hXB
          obtain ⟨Y, hYU, hsub⟩ := hUsub (A ∪ X) (Finset.mem_insert_self _ _)
          exact ⟨Y, hYU, Finset.subset_union_right.trans hsub⟩
        · have hXQ : X ∈ P' :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hXB, Finset.mem_erase.mpr ⟨hXA, hXP⟩⟩)
          exact hUsub X hXQ
    · -- No two distinct sets in P can be merged
      push_neg at hmerge
      refine ⟨P, hPcover, hPsize, fun A hAP => ⟨A, hAP, Subset.rfl⟩, ?_⟩
      have hs_pos : (0 : ℝ) < s := lt_of_lt_of_le zero_lt_one hs
      by_cases hle1 : P.card ≤ 1
      · have h1 : (P.card : ℝ) ≤ 1 := by exact_mod_cast hle1
        have hnonneg : (0 : ℝ) ≤ 2 * (H.card : ℝ) / s := by positivity
        linarith
      · have hge2 : 2 ≤ P.card := by omega
        have hsum_card : ∑ A ∈ P, (A.card : ℝ) = (H.card : ℝ) := by
          have hnat : ∑ A ∈ P, A.card = H.card := by
            rw [← hPcover, Finset.card_biUnion hPdisj]
            rfl
          exact_mod_cast hnat
        have hpair :
            ((P.card : ℝ) * ((P.card : ℝ) - 1)) * s ≤
              2 * ((P.card : ℝ) - 1) * (H.card : ℝ) := by
          have h1 :
              ∑ A ∈ P, ∑ B ∈ P.erase A, s ≤
                ∑ A ∈ P, ∑ B ∈ P.erase A, ((A.card : ℝ) + (B.card : ℝ)) := by
            apply Finset.sum_le_sum
            intro A hAP
            apply Finset.sum_le_sum
            intro B hBe
            have hBP : B ∈ P := Finset.mem_of_mem_erase hBe
            have hAB : A ≠ B := (Finset.mem_erase.mp hBe).1.symm
            have hdisjAB : Disjoint A B := hPdisj hAP hBP hAB
            have hgt := hmerge A hAP B hBP hAB
            rw [Finset.card_union_of_disjoint hdisjAB, Nat.cast_add] at hgt
            exact le_of_lt hgt
          have hLHS :
              ∑ A ∈ P, ∑ B ∈ P.erase A, s = ((P.card : ℝ) * ((P.card : ℝ) - 1)) * s := by
            have hinner : ∀ A ∈ P, ∑ _B ∈ P.erase A, s = ((P.card : ℝ) - 1) * s := by
              intro A hAP
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hAP]
              rw [Nat.cast_sub (by omega : 1 ≤ P.card), Nat.cast_one]
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
            ring
          have hRHS :
              ∑ A ∈ P, ∑ B ∈ P.erase A, ((A.card : ℝ) + (B.card : ℝ)) =
                2 * ((P.card : ℝ) - 1) * (H.card : ℝ) := by
            have hinner : ∀ A ∈ P,
                ∑ B ∈ P.erase A, ((A.card : ℝ) + (B.card : ℝ)) =
                  ((P.card : ℝ) - 2) * (A.card : ℝ) + (H.card : ℝ) := by
              intro A hAP
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                Finset.card_erase_of_mem hAP, Nat.cast_sub (by omega : 1 ≤ P.card), Nat.cast_one]
              have hsumB : ∑ B ∈ P.erase A, (B.card : ℝ) = (H.card : ℝ) - (A.card : ℝ) := by
                have := Finset.add_sum_erase P (fun B => (B.card : ℝ)) hAP
                linarith
              rw [hsumB]
              ring
            rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
              hsum_card, Finset.sum_const, nsmul_eq_mul]
            ring
          linarith
        have hpm1 : (0 : ℝ) < (P.card : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hge2
          linarith
        have hbound : (P.card : ℝ) * s ≤ 2 * (H.card : ℝ) := by
          nlinarith
        have hdiv : (P.card : ℝ) ≤ 2 * (H.card : ℝ) / s :=
          (le_div_iff₀ hs_pos).mpr hbound
        linarith

private lemma greedy_pack (H : Finset V) (s : ℝ) (hs : 1 ≤ s)
    (P : Finset (Finset V))
    (hdisj : (P : Set (Finset V)).PairwiseDisjoint id)
    (hcover : P.biUnion id = H)
    (hsize : ∀ A ∈ P, (A.card : ℝ) ≤ s) :
    ∃ U : Finset (Finset V),
      U.biUnion id = H ∧
      (∀ B ∈ U, (B.card : ℝ) ≤ s) ∧
      (∀ A ∈ P, A.Nonempty → ∃ B ∈ U, A ⊆ B) ∧
      ((U.card : ℝ) ≤ 2 * (H.card : ℝ) / s + 1) := by
  classical
  let P₀ := P.filter Finset.Nonempty
  have hP₀_ne : ∀ A ∈ P₀, A.Nonempty := fun A hA => (Finset.mem_filter.mp hA).2
  have hP₀_disj : (P₀ : Set (Finset V)).PairwiseDisjoint id :=
    hdisj.subset (by intro A hA; exact (Finset.mem_filter.mp hA).1)
  have hP₀_cover : P₀.biUnion id = H := by
    rw [← hcover]
    ext v
    simp only [P₀, Finset.mem_biUnion, Finset.mem_filter, id_eq]
    constructor
    · rintro ⟨A, ⟨hAP, _⟩, hvA⟩; exact ⟨A, hAP, hvA⟩
    · rintro ⟨A, hAP, hvA⟩; exact ⟨A, ⟨hAP, ⟨v, hvA⟩⟩, hvA⟩
  have hP₀_size : ∀ A ∈ P₀, (A.card : ℝ) ≤ s := fun A hA => hsize A (Finset.mem_filter.mp hA).1
  obtain ⟨U, hUcov, hUsize, hUsub, hUcard⟩ :=
    greedy_pack_aux H s hs P₀.card P₀ rfl hP₀_ne hP₀_disj hP₀_cover hP₀_size
  exact ⟨U, hUcov, hUsize, fun A hAP hAne => hUsub A (Finset.mem_filter.mpr ⟨hAP, hAne⟩), hUcard⟩

end GreedyPack

section LabelsAndComponents

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {D r K : ℕ} {ω ρ δ : ℝ}

private noncomputable def vLabel (d : Classes G D r K ω ρ δ I) (x : V) :
    Finset (I × Finset V) := by
  classical exact (univ.filter fun i => x ∈ d.good i).image (fun i => (i, d.part i x))

private lemma card_vLabel_le (d : Classes G D r K ω ρ δ I) (x : V) :
    (vLabel d x).card ≤ r := by
  classical
  calc (vLabel d x).card
      ≤ (univ.filter fun i => x ∈ d.good i).card := Finset.card_image_le
    _ ≤ (univ.filter fun i => x ∈ d.piece i).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (Finset.mem_filter.mp hi).1
    _ ≤ r := d.multiplicity x

private lemma mem_vLabel_iff (d : Classes G D r K ω ρ δ I) (x : V) (e : I × Finset V) :
    e ∈ vLabel d x ↔ x ∈ d.good e.1 ∧ d.part e.1 x = e.2 := by
  classical
  simp only [vLabel, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, heq⟩
    cases heq
    exact ⟨hi, rfl⟩
  · rintro ⟨hgood, hpart⟩
    exact ⟨e.1, hgood, Prod.ext rfl hpart⟩

private lemma card_support_le (d : Classes G D r K ω ρ δ I) (e : I × Finset V) :
    (by classical exact (univ.filter fun x : V => e ∈ vLabel d x).card) ≤ 2 * D := by
  classical
  calc (univ.filter fun x : V => e ∈ vLabel d x).card
      ≤ (d.piece e.1).card := by
        apply Finset.card_le_card
        intro x hx
        have hmem := (mem_vLabel_iff d x e).mp (Finset.mem_filter.mp hx).2
        exact (Finset.mem_filter.mp hmem.1).1
    _ ≤ 2 * D := d.size e.1

private lemma first_unique (d : Classes G D r K ω ρ δ I) {i j : I} {x z : V}
    (hi : d.first i x z) (hj : d.first j x z) : i = j :=
  le_antisymm (hi.2 j hj.1) (hj.2 i hi.1)

private noncomputable def hardSlice (d : Classes G D r K ω ρ δ I) (x : V) (i : I) :
    Finset V := by
  classical exact (d.hardGraph.neighborFinset x).filter (fun z => d.first i x z)

private noncomputable def compSlice (d : Classes G D r K ω ρ δ I) (x : V)
    (C : Finset (I × Finset V)) : Finset V :=
  C.biUnion (fun e => hardSlice d x e.1)

private lemma hardSlice_subset_highUnion (d : Classes G D r K ω ρ δ I) (x : V) (i : I) :
    hardSlice d x i ⊆ highUnion d i (d.part i x) := by
  classical
  intro z hz
  simp only [hardSlice, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz
  rcases hz with ⟨⟨_, j, hjf, hjd⟩, hif⟩
  have hij : i = j := first_unique d hif hjf
  subst hij
  simp only [highUnion, Finset.mem_biUnion, Finset.mem_filter, id_eq]
  have hz_piece : z ∈ d.piece i := (Finset.mem_filter.mp hjd.2.1).1
  refine ⟨d.part i z, ⟨(d.partition i).part_mem hz_piece, hjd.2.2⟩, ?_⟩
  exact (d.partition i).mem_part hz_piece

private lemma compSlice_card_le_of_cooccur (d : Classes G D r K ω ρ δ I) {s : ℝ}
    (hco : CooccurrenceSizeProp d s) {x x' : V} (hne : x ≠ x')
    {C : Finset (I × Finset V)} (hCx : C ⊆ vLabel d x) (hCx' : C ⊆ vLabel d x') :
    ((compSlice d x C).card : ℝ) ≤ s := by
  classical
  let F : Finset I := C.image Prod.fst
  have hF : ∀ i ∈ F, x ∈ d.good i ∧ x' ∈ d.good i ∧ d.part i x = d.part i x' := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨e, heC, rfl⟩
    have hx := (mem_vLabel_iff d x e).mp (hCx heC)
    have hx' := (mem_vLabel_iff d x' e).mp (hCx' heC)
    exact ⟨hx.1, hx'.1, hx.2.trans hx'.2.symm⟩
  have hsub : compSlice d x C ⊆ F.biUnion (fun i => highUnion d i (d.part i x)) := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨e, heC, hze⟩
    exact Finset.mem_biUnion.mpr
      ⟨e.1, Finset.mem_image_of_mem Prod.fst heC, hardSlice_subset_highUnion d x e.1 hze⟩
  have hcard : ((compSlice d x C).card : ℝ) ≤
      ((F.biUnion (fun i => highUnion d i (d.part i x))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (hco x x' hne F hF)

private def coAdj (d : Classes G D r K ω ρ δ I) (h : ℕ) (e₁ e₂ : I × Finset V) : Prop := by
  classical
  exact e₁ ≠ e₂ ∧ D / h ^ 2 < (univ.filter fun x : V => e₁ ∈ vLabel d x ∧ e₂ ∈ vLabel d x).card

private lemma coAdj_symm (d : Classes G D r K ω ρ δ I) (h : ℕ) {e₁ e₂ : I × Finset V}
    (h12 : coAdj d h e₁ e₂) : coAdj d h e₂ e₁ := by
  classical
  refine ⟨h12.1.symm, ?_⟩
  convert h12.2 using 2
  ext x
  simp [and_comm]

private noncomputable def coNeighbors (d : Classes G D r K ω ρ δ I) (h : ℕ)
    (e : I × Finset V) : Finset (I × Finset V) := by
  classical exact univ.filter (fun e' => coAdj d h e e')

private lemma card_coNeighbors_le (d : Classes G D r K ω ρ δ I) (h : ℕ)
    (hh : 0 < h) (hD : 0 < D) (e : I × Finset V) :
    (coNeighbors d h e).card ≤ 2 * r * h ^ 2 := by
  classical
  let N := coNeighbors d h e
  let S := univ.filter (fun x : V => e ∈ vLabel d x)
  have hsum_ub : ∑ e' ∈ N, (univ.filter fun x : V => e ∈ vLabel d x ∧ e' ∈ vLabel d x).card ≤
      2 * r * D := by
    have hswap :
        ∑ e' ∈ N, (univ.filter fun x : V => e ∈ vLabel d x ∧ e' ∈ vLabel d x).card =
          ∑ x ∈ S, (N.filter fun e' => e' ∈ vLabel d x).card := by
      calc ∑ e' ∈ N, (univ.filter fun x : V => e ∈ vLabel d x ∧ e' ∈ vLabel d x).card
          = ∑ e' ∈ N, ∑ x ∈ S, (if e' ∈ vLabel d x then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro e' _
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1
            ext x
            simp [S]
        _ = ∑ x ∈ S, ∑ e' ∈ N, (if e' ∈ vLabel d x then 1 else 0) := Finset.sum_comm
        _ = ∑ x ∈ S, (N.filter fun e' => e' ∈ vLabel d x).card := by
            apply Finset.sum_congr rfl
            intro x _
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hswap]
    calc ∑ x ∈ S, (N.filter fun e' => e' ∈ vLabel d x).card
        ≤ ∑ x ∈ S, (vLabel d x).card := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.card_le_card
          intro e' he'
          exact (Finset.mem_filter.mp he').2
      _ ≤ ∑ _x ∈ S, r := Finset.sum_le_sum fun x _ => card_vLabel_le d x
      _ = S.card * r := by simp [Finset.sum_const]
      _ ≤ (2 * D) * r := Nat.mul_le_mul_right r (card_support_le d e)
      _ = 2 * r * D := by ring
  have hsum_lb : N.card * (D / h ^ 2 + 1) ≤
      ∑ e' ∈ N, (univ.filter fun x : V => e ∈ vLabel d x ∧ e' ∈ vLabel d x).card := by
    calc N.card * (D / h ^ 2 + 1)
        = ∑ _e' ∈ N, (D / h ^ 2 + 1) := by simp [Finset.sum_const]
      _ ≤ ∑ e' ∈ N, (univ.filter fun x : V => e ∈ vLabel d x ∧ e' ∈ vLabel d x).card := by
          apply Finset.sum_le_sum
          intro e' he'
          have hadj : coAdj d h e e' := (Finset.mem_filter.mp he').2
          exact hadj.2
  have hcomb : N.card * (D / h ^ 2 + 1) ≤ 2 * r * D := hsum_lb.trans hsum_ub
  have hDlt : D < (D / h ^ 2 + 1) * h ^ 2 := by
    have hh2 : 0 < h ^ 2 := Nat.pow_pos hh
    have := Nat.lt_div_mul_add hh2 (a := D)
    linarith
  have hmul : N.card * D ≤ (2 * r * h ^ 2) * D := by
    have h1 : N.card * D ≤ N.card * ((D / h ^ 2 + 1) * h ^ 2) :=
      Nat.mul_le_mul_left N.card (le_of_lt hDlt)
    calc N.card * D
        ≤ N.card * ((D / h ^ 2 + 1) * h ^ 2) := h1
      _ = (N.card * (D / h ^ 2 + 1)) * h ^ 2 := by ring
      _ ≤ (2 * r * D) * h ^ 2 := Nat.mul_le_mul_right (h ^ 2) hcomb
      _ = (2 * r * h ^ 2) * D := by ring
  exact Nat.le_of_mul_le_mul_right hmul hD

private noncomputable def coLayer (d : Classes G D r K ω ρ δ I) (h : ℕ)
    (e : I × Finset V) : ℕ → Finset (I × Finset V)
  | 0 => {e}
  | n + 1 => (coLayer d h e n).biUnion (coNeighbors d h)

private noncomputable def coBall (d : Classes G D r K ω ρ δ I) (h : ℕ)
    (e : I × Finset V) (m : ℕ) : Finset (I × Finset V) :=
  (Finset.range (m + 1)).biUnion (coLayer d h e)

private lemma card_coLayer_le (d : Classes G D r K ω ρ δ I) (h : ℕ)
    (hh : 0 < h) (hD : 0 < D) (e : I × Finset V) (n : ℕ) :
    (coLayer d h e n).card ≤ (2 * r * h ^ 2) ^ n := by
  induction n with
  | zero => simp [coLayer]
  | succ n ih =>
    calc (coLayer d h e (n + 1)).card
        ≤ ∑ u ∈ coLayer d h e n, (coNeighbors d h u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ coLayer d h e n, (2 * r * h ^ 2) :=
          Finset.sum_le_sum fun u _ => card_coNeighbors_le d h hh hD u
      _ = (coLayer d h e n).card * (2 * r * h ^ 2) := by simp [Finset.sum_const]
      _ ≤ (2 * r * h ^ 2) ^ n * (2 * r * h ^ 2) := Nat.mul_le_mul_right _ ih
      _ = (2 * r * h ^ 2) ^ (n + 1) := by rw [pow_succ (2 * r * h ^ 2) n]

private lemma card_coBall_le (d : Classes G D r K ω ρ δ I) (h : ℕ)
    (hh : 0 < h) (hD : 0 < D) (e : I × Finset V) (m : ℕ) :
    (coBall d h e m).card ≤ ∑ n ∈ Finset.range (m + 1), (2 * r * h ^ 2) ^ n := by
  calc (coBall d h e m).card
      ≤ ∑ n ∈ Finset.range (m + 1), (coLayer d h e n).card := Finset.card_biUnion_le
    _ ≤ ∑ n ∈ Finset.range (m + 1), (2 * r * h ^ 2) ^ n :=
        Finset.sum_le_sum fun n _ => card_coLayer_le d h hh hD e n

private lemma coBall_mono (d : Classes G D r K ω ρ δ I) (h : ℕ) (e : I × Finset V)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : coBall d h e m₁ ⊆ coBall d h e m₂ := by
  intro u hu
  rcases Finset.mem_biUnion.mp hu with ⟨n, hn, hun⟩
  exact Finset.mem_biUnion.mpr
    ⟨n, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hn) (Nat.add_le_add_right hm 1)),
      hun⟩

private lemma mem_coBall_succ_of_adj (d : Classes G D r K ω ρ δ I) (h : ℕ)
    {e u v : I × Finset V} {m : ℕ} (hu : u ∈ coBall d h e m) (huv : coAdj d h u v) :
    v ∈ coBall d h e (m + 1) := by
  classical
  rcases Finset.mem_biUnion.mp hu with ⟨n, hn, hun⟩
  refine Finset.mem_biUnion.mpr ⟨n + 1, ?_, ?_⟩
  · exact Finset.mem_range.mpr (Nat.add_lt_add_right (Finset.mem_range.mp hn) 1)
  · exact Finset.mem_biUnion.mpr ⟨u, hun, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩

private def coReach (d : Classes G D r K ω ρ δ I) (h : ℕ) (x : V) :
    (I × Finset V) → (I × Finset V) → Prop :=
  Relation.ReflTransGen (fun u v => u ∈ vLabel d x ∧ v ∈ vLabel d x ∧ coAdj d h u v)

private lemma coReach_symm (d : Classes G D r K ω ρ δ I) (h : ℕ) (x : V)
    {u v : I × Finset V} (huv : coReach d h x u v) : coReach d h x v u := by
  induction huv with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, coAdj_symm d h hstep.2.2⟩ ih

private noncomputable def coComp (d : Classes G D r K ω ρ δ I) (h : ℕ) (x : V)
    (e : I × Finset V) : Finset (I × Finset V) := by
  classical exact (vLabel d x).filter (fun e' => coReach d h x e e')

private lemma mem_coComp_self (d : Classes G D r K ω ρ δ I) (h : ℕ) (x : V)
    {e : I × Finset V} (he : e ∈ vLabel d x) : e ∈ coComp d h x e := by
  classical exact Finset.mem_filter.mpr ⟨he, Relation.ReflTransGen.refl⟩

private lemma coComp_subset_vLabel (d : Classes G D r K ω ρ δ I) (h : ℕ) (x : V)
    (e : I × Finset V) : coComp d h x e ⊆ vLabel d x := by
  classical exact Finset.filter_subset _ _

private lemma coComp_eq_or_disjoint (d : Classes G D r K ω ρ δ I) (h : ℕ) (x : V)
    (e₁ e₂ : I × Finset V) :
    coComp d h x e₁ = coComp d h x e₂ ∨ Disjoint (coComp d h x e₁) (coComp d h x e₂) := by
  classical
  by_cases hreach : coReach d h x e₁ e₂
  · left
    ext u
    simp only [coComp, Finset.mem_filter]
    exact ⟨fun ⟨hu, h1u⟩ => ⟨hu, Relation.ReflTransGen.trans (coReach_symm d h x hreach) h1u⟩,
      fun ⟨hu, h2u⟩ => ⟨hu, Relation.ReflTransGen.trans hreach h2u⟩⟩
  · right
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact hreach (Relation.ReflTransGen.trans (Finset.mem_filter.mp hu1).2
      (coReach_symm d h x (Finset.mem_filter.mp hu2).2))

private lemma not_coAdj_of_ne_coComp (d : Classes G D r K ω ρ δ I) (h : ℕ) (x : V)
    {e₁ e₂ : I × Finset V} (h1 : e₁ ∈ vLabel d x) (h2 : e₂ ∈ vLabel d x)
    (hne : coComp d h x e₁ ≠ coComp d h x e₂) : ¬ coAdj d h e₁ e₂ := by
  intro hadj
  have hreach : coReach d h x e₁ e₂ := Relation.ReflTransGen.single ⟨h1, h2, hadj⟩
  apply hne
  classical
  ext u
  simp only [coComp, Finset.mem_filter]
  exact ⟨fun ⟨hu, h1u⟩ => ⟨hu, Relation.ReflTransGen.trans (coReach_symm d h x hreach) h1u⟩,
    fun ⟨hu, h2u⟩ => ⟨hu, Relation.ReflTransGen.trans hreach h2u⟩⟩

private lemma coComp_subset_coBall (d : Classes G D r K ω ρ δ I) (h : ℕ) (x : V)
    {e : I × Finset V} (he : e ∈ vLabel d x) :
    coComp d h x e ⊆ coBall d h e (r - 1) := by
  classical
  have hr : 1 ≤ r := by
    have hpos : 0 < (vLabel d x).card := Finset.card_pos.mpr ⟨e, he⟩
    have hle := card_vLabel_le d x
    omega
  let S : ℕ → Finset (I × Finset V) := fun k => vLabel d x ∩ coBall d h e k
  have hS_mono : ∀ k, S k ⊆ S (k + 1) := fun k =>
    Finset.inter_subset_inter_left (coBall_mono d h e (Nat.le_succ k))
  have hS0 : 1 ≤ (S 0).card := by
    apply Finset.card_pos.mpr
    refine ⟨e, Finset.mem_inter.mpr ⟨he, ?_⟩⟩
    exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), Finset.mem_singleton_self e⟩
  have hex : ∃ k < r, S (k + 1) = S k := by
    by_contra hno
    push_neg at hno
    have hgrow : ∀ k ≤ r, k + 1 ≤ (S k).card := by
      intro k hk
      induction k with
      | zero => exact hS0
      | succ k ih =>
        have hlt : k < r := by omega
        have hne : S (k + 1) ≠ S k := hno k hlt
        have hss : S k ⊂ S (k + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hS_mono k, hne.symm⟩
        have hcard_lt : (S k).card < (S (k + 1)).card := Finset.card_lt_card hss
        have := ih (by omega)
        omega
    have hSr : r + 1 ≤ (S r).card := hgrow r le_rfl
    have hle : (S r).card ≤ r :=
      (Finset.card_le_card Finset.inter_subset_left).trans (card_vLabel_le d x)
    omega
  rcases hex with ⟨k, hkr, hSk_eq⟩
  have hclosed : ∀ u v, coReach d h x u v → u ∈ S k → v ∈ S k := by
    intro u v hreach
    induction hreach with
    | refl => exact id
    | tail _ hstep ih =>
      intro hu
      have hmid := ih hu
      have hball : _ ∈ coBall d h e (k + 1) :=
        mem_coBall_succ_of_adj d h (Finset.mem_inter.mp hmid).2 hstep.2.2
      rw [← hSk_eq]
      exact Finset.mem_inter.mpr ⟨hstep.2.1, hball⟩
  intro u hu
  have heSk : e ∈ S k := by
    have he0 : e ∈ S 0 := Finset.mem_inter.mpr ⟨he,
      Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), Finset.mem_singleton_self e⟩⟩
    exact Finset.inter_subset_inter_left (coBall_mono d h e (Nat.zero_le k)) he0
  have huSk : u ∈ S k := hclosed e u (Finset.mem_filter.mp hu).2 heSk
  exact coBall_mono d h e (by omega : k ≤ r - 1) (Finset.mem_inter.mp huSk).2

end LabelsAndComponents

theorem tests_and_omissions_from_overlap : TestsAndOmissionsFromOverlapTheorem := by
  intro V I _ _ _ _ G _ D r K ω ρ δ d s η h hh hD hs hdeg hco hbudget
  classical
  -- Step 1: For each vertex x, construct the test family U x by packing the component slices.
  have hU_exists : ∀ x : V,
      ∃ Ux : Finset (Finset V),
        Ux.biUnion id = d.hardGraph.neighborFinset x ∧
        (∀ B ∈ Ux, (B.card : ℝ) ≤ s) ∧
        ((Ux.card : ℝ) ≤ 2 * (D : ℝ) / s + 1) ∧
        (∀ C ∈ (vLabel d x).image (coComp d h x),
          ((compSlice d x C).card : ℝ) ≤ s → (compSlice d x C).Nonempty →
          ∃ B ∈ Ux, compSlice d x C ⊆ B) := by
    intro x
    let Hx := d.hardGraph.neighborFinset x
    let comps := (vLabel d x).image (coComp d h x)
    let smallComps := comps.filter (fun C => ((compSlice d x C).card : ℝ) ≤ s)
    let bigComps := comps.filter (fun C => ¬ ((compSlice d x C).card : ℝ) ≤ s)
    let P_small : Finset (Finset V) := smallComps.image (compSlice d x)
    let P_big : Finset (Finset V) :=
      (bigComps.biUnion (compSlice d x)).image (fun z => ({z} : Finset V))
    let P : Finset (Finset V) := P_small ∪ P_big
    -- Disjointness of compSlice across distinct components
    have hcomp_disj : ∀ C₁ ∈ comps, ∀ C₂ ∈ comps, C₁ ≠ C₂ →
        Disjoint (compSlice d x C₁) (compSlice d x C₂) := by
      intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.mp hC₁ with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨e₂, _, rfl⟩
      have hdisjC : Disjoint (coComp d h x e₁) (coComp d h x e₂) :=
        (coComp_eq_or_disjoint d h x e₁ e₂).resolve_left hne
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_biUnion.mp hz1 with ⟨a₁, ha₁, hza₁⟩
      rcases Finset.mem_biUnion.mp hz2 with ⟨a₂, ha₂, hza₂⟩
      have hfirst1 : d.first a₁.1 x z := (Finset.mem_filter.mp hza₁).2
      have hfirst2 : d.first a₂.1 x z := (Finset.mem_filter.mp hza₂).2
      have hi_eq : a₁.1 = a₂.1 := first_unique d hfirst1 hfirst2
      have ha1_lab := (mem_vLabel_iff d x a₁).mp (coComp_subset_vLabel d h x e₁ ha₁)
      have ha2_lab := (mem_vLabel_iff d x a₂).mp (coComp_subset_vLabel d h x e₂ ha₂)
      have ha_eq : a₁ = a₂ := Prod.ext hi_eq (by rw [← ha1_lab.2, ← ha2_lab.2, hi_eq])
      exact Finset.disjoint_left.mp hdisjC ha₁ (ha_eq ▸ ha₂)
    have hP_disj : (P : Set (Finset V)).PairwiseDisjoint id := by
      intro A hA B hB hAB
      rw [Finset.mem_coe] at hA hB
      rcases Finset.mem_union.mp hA with hAs | hAb <;>
      rcases Finset.mem_union.mp hB with hBs | hBb
      · rcases Finset.mem_image.mp hAs with ⟨C₁, hC₁, rfl⟩
        rcases Finset.mem_image.mp hBs with ⟨C₂, hC₂, rfl⟩
        have hCne : C₁ ≠ C₂ := fun h => hAB (by rw [h])
        exact hcomp_disj C₁ (Finset.mem_filter.mp hC₁).1 C₂ (Finset.mem_filter.mp hC₂).1 hCne
      · rcases Finset.mem_image.mp hAs with ⟨C₁, hC₁, rfl⟩
        rcases Finset.mem_image.mp hBb with ⟨z, hz, rfl⟩
        rcases Finset.mem_biUnion.mp hz with ⟨C₂, hC₂, hzC₂⟩
        have hCne : C₁ ≠ C₂ := fun h =>
          (Finset.mem_filter.mp hC₂).2 (h ▸ (Finset.mem_filter.mp hC₁).2)
        have hdisj := hcomp_disj C₁ (Finset.mem_filter.mp hC₁).1 C₂ (Finset.mem_filter.mp hC₂).1 hCne
        exact Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdisj hzC₂)
      · rcases Finset.mem_image.mp hAb with ⟨z, hz, rfl⟩
        rcases Finset.mem_image.mp hBs with ⟨C₂, hC₂, rfl⟩
        rcases Finset.mem_biUnion.mp hz with ⟨C₁, hC₁, hzC₁⟩
        have hCne : C₁ ≠ C₂ := fun h =>
          (Finset.mem_filter.mp hC₁).2 (h ▸ (Finset.mem_filter.mp hC₂).2)
        have hdisj := hcomp_disj C₁ (Finset.mem_filter.mp hC₁).1 C₂ (Finset.mem_filter.mp hC₂).1 hCne
        exact Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hdisj hzC₁)
      · rcases Finset.mem_image.mp hAb with ⟨z₁, _, rfl⟩
        rcases Finset.mem_image.mp hBb with ⟨z₂, _, rfl⟩
        have hzne : z₁ ≠ z₂ := fun h => hAB (by rw [h])
        exact Finset.disjoint_singleton.mpr hzne
    have hP_cover : P.biUnion id = Hx := by
      ext z
      simp only [P, P_small, P_big, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image,
        id_eq]
      constructor
      · rintro ⟨A, ⟨C, _, rfl⟩ | ⟨w, hw, rfl⟩, hzA⟩
        · rcases Finset.mem_biUnion.mp hzA with ⟨e, _, hze⟩
          exact (Finset.mem_filter.mp hze).1
        · rw [Finset.mem_singleton] at hzA
          subst hzA
          rcases hw with ⟨C, _, hzC⟩
          rcases Finset.mem_biUnion.mp hzC with ⟨e, _, hze⟩
          exact (Finset.mem_filter.mp hze).1
      · intro hzHx
        have hadj : d.hardGraph.Adj x z := (SimpleGraph.mem_neighborFinset _ _ _).mp hzHx
        rcases hadj with ⟨_, i, hfirst, hdense⟩
        let e : I × Finset V := (i, d.part i x)
        have heL : e ∈ vLabel d x := (mem_vLabel_iff d x e).mpr ⟨hdense.1, rfl⟩
        let C := coComp d h x e
        have hC_mem : C ∈ comps := Finset.mem_image_of_mem _ heL
        have hzC : z ∈ compSlice d x C :=
          Finset.mem_biUnion.mpr
            ⟨e, mem_coComp_self d h x heL, Finset.mem_filter.mpr ⟨hzHx, hfirst⟩⟩
        by_cases hsz : ((compSlice d x C).card : ℝ) ≤ s
        · exact ⟨compSlice d x C, Or.inl ⟨C, Finset.mem_filter.mpr ⟨hC_mem, hsz⟩, rfl⟩, hzC⟩
        · refine ⟨{z}, Or.inr ⟨z, ?_, rfl⟩, Finset.mem_singleton_self z⟩
          exact ⟨C, Finset.mem_filter.mpr ⟨hC_mem, hsz⟩, hzC⟩
    have hP_size : ∀ A ∈ P, (A.card : ℝ) ≤ s := by
      intro A hA
      rcases Finset.mem_union.mp hA with hAs | hAb
      · rcases Finset.mem_image.mp hAs with ⟨C, hC, rfl⟩
        exact (Finset.mem_filter.mp hC).2
      · rcases Finset.mem_image.mp hAb with ⟨z, _, rfl⟩
        simpa using hs
    obtain ⟨Ux, hUcov, hUsize, hUsub, hUcard⟩ :=
      greedy_pack Hx s hs P hP_disj hP_cover hP_size
    have hHx_le_D : Hx.card ≤ D := by
      have hsub : Hx ⊆ G.neighborFinset x := by
        intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz ⊢
        exact hz.1
      exact (Finset.card_le_card hsub).trans (by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg x)
    have hUcard_D : (Ux.card : ℝ) ≤ 2 * (D : ℝ) / s + 1 := by
      have hHxR : (Hx.card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hHx_le_D
      have hs_pos : (0 : ℝ) < s := lt_of_lt_of_le zero_lt_one hs
      have hdiv : 2 * (Hx.card : ℝ) / s ≤ 2 * (D : ℝ) / s :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hs_pos)
      linarith
    refine ⟨Ux, hUcov, hUsize, hUcard_D, ?_⟩
    intro C hC hCsz hCne
    have hmem : compSlice d x C ∈ P :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hC, hCsz⟩))
    exact hUsub (compSlice d x C) hmem hCne
  choose U hU_cov hU_size hU_card hU_pack using hU_exists
  refine ⟨U, hU_cov, hU_size, hU_card, ?_⟩
  -- Step 2: Given T with T.card ≤ D, construct the omission selector S : V → Finset V.
  intro T hTcard
  let Heavy : Finset (I × Finset V) :=
    univ.filter (fun e => D / h < (T.filter fun x => e ∈ vLabel d x).card)
  have hHeavy_card : Heavy.card ≤ r * h := by
    have hsum_ub : ∑ e ∈ Heavy, (T.filter fun x => e ∈ vLabel d x).card ≤ r * D := by
      have hswap :
          ∑ e ∈ Heavy, (T.filter fun x => e ∈ vLabel d x).card =
            ∑ x ∈ T, (Heavy.filter fun e => e ∈ vLabel d x).card := by
        calc ∑ e ∈ Heavy, (T.filter fun x => e ∈ vLabel d x).card
            = ∑ e ∈ Heavy, ∑ x ∈ T, (if e ∈ vLabel d x then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro e _
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ x ∈ T, ∑ e ∈ Heavy, (if e ∈ vLabel d x then 1 else 0) := Finset.sum_comm
          _ = ∑ x ∈ T, (Heavy.filter fun e => e ∈ vLabel d x).card := by
              apply Finset.sum_congr rfl
              intro x _
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hswap]
      calc ∑ x ∈ T, (Heavy.filter fun e => e ∈ vLabel d x).card
          ≤ ∑ x ∈ T, (vLabel d x).card := by
            apply Finset.sum_le_sum
            intro x _
            apply Finset.card_le_card
            intro e he
            exact (Finset.mem_filter.mp he).2
        _ ≤ ∑ _x ∈ T, r := Finset.sum_le_sum fun x _ => card_vLabel_le d x
        _ = T.card * r := by simp [Finset.sum_const]
        _ ≤ D * r := Nat.mul_le_mul_right r hTcard
        _ = r * D := mul_comm _ _
    have hsum_lb : Heavy.card * (D / h + 1) ≤
        ∑ e ∈ Heavy, (T.filter fun x => e ∈ vLabel d x).card := by
      calc Heavy.card * (D / h + 1)
          = ∑ _e ∈ Heavy, (D / h + 1) := by simp [Finset.sum_const]
        _ ≤ ∑ e ∈ Heavy, (T.filter fun x => e ∈ vLabel d x).card := by
            apply Finset.sum_le_sum
            intro e he
            exact (Finset.mem_filter.mp he).2
    have hcomb : Heavy.card * (D / h + 1) ≤ r * D := hsum_lb.trans hsum_ub
    have hDlt : D < (D / h + 1) * h := by
      have := Nat.lt_div_mul_add hh (a := D)
      linarith
    have hmul : Heavy.card * D ≤ (r * h) * D := by
      calc Heavy.card * D
          ≤ Heavy.card * ((D / h + 1) * h) := Nat.mul_le_mul_left _ (le_of_lt hDlt)
        _ = (Heavy.card * (D / h + 1)) * h := by ring
        _ ≤ (r * D) * h := Nat.mul_le_mul_right h hcomb
        _ = (r * h) * D := by ring
    exact Nat.le_of_mul_le_mul_right hmul hD
  -- For each x, choose a heavy packed component if one exists.
  let cand (x : V) (C : Finset (I × Finset V)) : Prop :=
    C ∈ (vLabel d x).image (coComp d h x) ∧
    (∃ e ∈ C, e ∈ Heavy) ∧
    ((compSlice d x C).card : ℝ) ≤ s ∧
    (compSlice d x C).Nonempty
  let S : V → Finset V := fun x =>
    if hx : ∃ C, cand x C then
      (hU_pack x hx.choose hx.choose_spec.1 hx.choose_spec.2.2.1 hx.choose_spec.2.2.2).choose
    else ∅
  refine ⟨S, ?_, ?_⟩
  · intro x _
    dsimp only [S]
    split_ifs with hx
    · exact Or.inr
        (hU_pack x hx.choose hx.choose_spec.1 hx.choose_spec.2.2.1 hx.choose_spec.2.2.2).choose_spec.1
    · exact Or.inl rfl
  · intro z
    let activeLabels : Finset (I × Finset V) :=
      (univ.filter fun i => z ∈ d.piece i).biUnion
        (fun i => (d.partition i).parts.image (fun A => (i, A)))
    have hActive_card : activeLabels.card ≤ r * K := by
      calc activeLabels.card
          ≤ ∑ i ∈ univ.filter (fun i => z ∈ d.piece i),
              ((d.partition i).parts.image (fun A => (i, A))).card := Finset.card_biUnion_le
        _ ≤ ∑ i ∈ univ.filter (fun i => z ∈ d.piece i), (d.partition i).parts.card :=
            Finset.sum_le_sum fun i _ => Finset.card_image_le
        _ ≤ ∑ _i ∈ univ.filter (fun i => z ∈ d.piece i), K :=
            Finset.sum_le_sum fun i _ => d.num i
        _ = (univ.filter fun i => z ∈ d.piece i).card * K := by simp [Finset.sum_const]
        _ ≤ r * K := Nat.mul_le_mul_right K (d.multiplicity z)
    let Bcol : ℕ := 2 ^ (∑ n ∈ Finset.range r, (2 * r * h ^ 2) ^ n) + (r + 1) * (D / h)
    -- Every omitted neighbor x of z in T belongs to the bad set of some e ∈ activeLabels
    let Bad (e : I × Finset V) : Finset V :=
      T.filter (fun x => e ∈ vLabel d x ∧ ¬ (compSlice d x (coComp d h x e) ⊆ S x))
    have hcov_omit :
        T.filter (fun x => d.hardGraph.Adj x z ∧ z ∉ S x) ⊆ activeLabels.biUnion Bad := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxT, hadj, hzS⟩
      rcases hadj with ⟨hG, i, hfirst, hdense⟩
      let e : I × Finset V := (i, d.part i x)
      have heL : e ∈ vLabel d x := (mem_vLabel_iff d x e).mpr ⟨hdense.1, rfl⟩
      have heAct : e ∈ activeLabels := by
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hdense.2.1).1⟩, ?_⟩
        exact Finset.mem_image_of_mem _ ((d.partition i).part_mem (Finset.mem_filter.mp hdense.1).1)
      have hz_slice : z ∈ compSlice d x (coComp d h x e) := by
        refine Finset.mem_biUnion.mpr ⟨e, mem_coComp_self d h x heL, ?_⟩
        exact Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hG, i, hfirst, hdense⟩, hfirst⟩
      have hnot_sub : ¬ (compSlice d x (coComp d h x e) ⊆ S x) := fun hsub => hzS (hsub hz_slice)
      exact Finset.mem_biUnion.mpr ⟨e, heAct, Finset.mem_filter.mpr ⟨hxT, heL, hnot_sub⟩⟩
    -- Bound each |Bad e| ≤ Bcol
    have hBad_le : ∀ e ∈ activeLabels, (Bad e).card ≤ Bcol := by
      intro e _
      by_cases heH : e ∈ Heavy
      · -- e is heavy: split Bad e into unique-component vertices and cross-component vertices
        let BadUniq := (Bad e).filter (fun x => ∀ x' : V, x' ≠ x → ¬ (coComp d h x e ⊆ vLabel d x'))
        let BadCross := (Bad e).filter (fun x => ∃ x' : V, x' ≠ x ∧ coComp d h x e ⊆ vLabel d x')
        have hsplit : Bad e ⊆ BadUniq ∪ BadCross := by
          intro x hx
          by_cases huniq : ∀ x' : V, x' ≠ x → ¬ (coComp d h x e ⊆ vLabel d x')
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, huniq⟩)
          · push_neg at huniq
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, huniq⟩)
        -- Bound |BadUniq| ≤ 2 ^ (∑ n ∈ range r, (2 * r * h^2)^n)
        have hUniq_le : BadUniq.card ≤ 2 ^ (∑ n ∈ Finset.range r, (2 * r * h ^ 2) ^ n) := by
          by_cases hne : BadUniq.Nonempty
          · rcases hne with ⟨x₀, hx₀⟩
            have heLx₀ : e ∈ vLabel d x₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₀).1).2.1
            have hr_pos : 1 ≤ r := by
              have := card_vLabel_le d x₀
              have hpos : 0 < (vLabel d x₀).card := Finset.card_pos.mpr ⟨e, heLx₀⟩
              omega
            have hinj : BadUniq.card ≤ (coBall d h e (r - 1)).powerset.card := by
              apply Finset.card_le_card_of_injOn (fun x => coComp d h x e)
              · intro x hx
                have heLx : e ∈ vLabel d x := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
                exact Finset.mem_powerset.mpr (coComp_subset_coBall d h x heLx)
              · intro x₁ hx₁ x₂ hx₂ heq
                by_contra hne12
                have huniq1 := (Finset.mem_filter.mp hx₁).2 x₂ (Ne.symm hne12)
                apply huniq1
                dsimp only at heq
                rw [heq]
                exact coComp_subset_vLabel d h x₂ e
            calc BadUniq.card
                ≤ (coBall d h e (r - 1)).powerset.card := hinj
              _ = 2 ^ (coBall d h e (r - 1)).card := Finset.card_powerset _
              _ ≤ 2 ^ (∑ n ∈ Finset.range (r - 1 + 1), (2 * r * h ^ 2) ^ n) :=
                  Nat.pow_le_pow_right (by omega) (card_coBall_le d h hh hD e (r - 1))
              _ = 2 ^ (∑ n ∈ Finset.range r, (2 * r * h ^ 2) ^ n) := by
                  rw [Nat.sub_add_cancel hr_pos]
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
            exact Nat.zero_le _
        -- Bound |BadCross| ≤ r * (D / h)
        have hCross_le : BadCross.card ≤ r * (D / h) := by
          let OtherHeavy := Heavy.filter (fun e' => e' ≠ e ∧ ¬ coAdj d h e e')
          have hCross_sub : BadCross ⊆ OtherHeavy.biUnion
              (fun e' => T.filter fun x => e ∈ vLabel d x ∧ e' ∈ vLabel d x) := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxBad, ⟨x', hne', hco'⟩⟩
            rcases Finset.mem_filter.mp hxBad with ⟨hxT, heLx, hnot_sub⟩
            have hsz : ((compSlice d x (coComp d h x e)).card : ℝ) ≤ s :=
              compSlice_card_le_of_cooccur d hco (Ne.symm hne')
                (coComp_subset_vLabel d h x e) hco'
            have hne_slice : (compSlice d x (coComp d h x e)).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              exact hnot_sub (hemp ▸ Finset.empty_subset _)
            have hcand_e : cand x (coComp d h x e) :=
              ⟨Finset.mem_image_of_mem _ heLx, ⟨e, mem_coComp_self d h x heLx, heH⟩, hsz, hne_slice⟩
            have hex_cand : ∃ C, cand x C := ⟨coComp d h x e, hcand_e⟩
            let C' := hex_cand.choose
            have hC' : cand x C' := hex_cand.choose_spec
            have hC'_sub_S : compSlice d x C' ⊆ S x := by
              dsimp only [S]
              rw [dif_pos hex_cand]
              exact (hU_pack x C' hC'.1 hC'.2.2.1 hC'.2.2.2).choose_spec.2
            have hC'_ne : C' ≠ coComp d h x e := fun heq => hnot_sub (heq ▸ hC'_sub_S)
            rcases hC'.2.1 with ⟨e', he'C', he'H⟩
            rcases Finset.mem_image.mp hC'.1 with ⟨e₀, _, hC'eq⟩
            have he'Lx : e' ∈ vLabel d x := coComp_subset_vLabel d h x e₀ (hC'eq ▸ he'C')
            have hcomp_e' : coComp d h x e' = C' := by
              rcases coComp_eq_or_disjoint d h x e' e₀ with heq | hdisj
              · exact heq.trans hC'eq
              · exfalso
                exact Finset.disjoint_left.mp hdisj (mem_coComp_self d h x he'Lx) (hC'eq ▸ he'C')
            have hne_ee' : e' ≠ e := fun heq => hC'_ne (hcomp_e'.symm.trans (by rw [heq]))
            have hnot_adj : ¬ coAdj d h e e' :=
              not_coAdj_of_ne_coComp d h x heLx he'Lx (by rw [hcomp_e']; exact hC'_ne.symm)
            exact Finset.mem_biUnion.mpr
              ⟨e', Finset.mem_filter.mpr ⟨he'H, hne_ee', hnot_adj⟩,
                Finset.mem_filter.mpr ⟨hxT, heLx, he'Lx⟩⟩
          calc BadCross.card
              ≤ (OtherHeavy.biUnion
                  (fun e' => T.filter fun x => e ∈ vLabel d x ∧ e' ∈ vLabel d x)).card :=
                Finset.card_le_card hCross_sub
            _ ≤ ∑ e' ∈ OtherHeavy, (T.filter fun x => e ∈ vLabel d x ∧ e' ∈ vLabel d x).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _e' ∈ OtherHeavy, (D / h ^ 2) := by
                apply Finset.sum_le_sum
                intro e' he'
                rcases Finset.mem_filter.mp he' with ⟨_, hne', hnot_adj⟩
                have hleV : (univ.filter fun x : V => e ∈ vLabel d x ∧ e' ∈ vLabel d x).card ≤
                    D / h ^ 2 := by
                  by_contra hgt
                  push_neg at hgt
                  exact hnot_adj ⟨hne'.symm, hgt⟩
                exact (Finset.card_le_card (fun x hx =>
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)).trans hleV
            _ = OtherHeavy.card * (D / h ^ 2) := by simp [Finset.sum_const]
            _ ≤ Heavy.card * (D / h ^ 2) :=
                Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
            _ ≤ (r * h) * (D / h ^ 2) := Nat.mul_le_mul_right _ hHeavy_card
            _ = r * (h * (D / h ^ 2)) := by ring
            _ ≤ r * (D / h) := by
                apply Nat.mul_le_mul_left
                rw [Nat.le_div_iff_mul_le hh]
                have : h * (D / h ^ 2) * h = h ^ 2 * (D / h ^ 2) := by ring
                rw [this]
                exact Nat.mul_div_le D (h ^ 2)
        calc (Bad e).card
            ≤ (BadUniq ∪ BadCross).card := Finset.card_le_card hsplit
          _ ≤ BadUniq.card + BadCross.card := Finset.card_union_le _ _
          _ ≤ 2 ^ (∑ n ∈ Finset.range r, (2 * r * h ^ 2) ^ n) + r * (D / h) :=
              Nat.add_le_add hUniq_le hCross_le
          _ ≤ Bcol := by
              dsimp only [Bcol]
              have : r * (D / h) ≤ (r + 1) * (D / h) :=
                Nat.mul_le_mul_right _ (Nat.le_succ r)
              omega
      · -- e is light: |Bad e| ≤ D / h ≤ Bcol
        have hle : (T.filter fun x => e ∈ vLabel d x).card ≤ D / h := by
          by_contra hgt
          push_neg at hgt
          exact heH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        have hsub : Bad e ⊆ T.filter fun x => e ∈ vLabel d x := by
          intro x hx
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
        have h1 : (Bad e).card ≤ D / h := (Finset.card_le_card hsub).trans hle
        have h2 : D / h ≤ (r + 1) * (D / h) := Nat.le_mul_of_pos_left _ (Nat.succ_pos r)
        exact (h1.trans h2).trans (Nat.le_add_left _ _)
    -- Sum over activeLabels z
    have hnat : (T.filter (fun x => d.hardGraph.Adj x z ∧ z ∉ S x)).card ≤ (r * K) * Bcol := by
      calc (T.filter (fun x => d.hardGraph.Adj x z ∧ z ∉ S x)).card
          ≤ (activeLabels.biUnion Bad).card := Finset.card_le_card hcov_omit
        _ ≤ ∑ e ∈ activeLabels, (Bad e).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ activeLabels, Bcol := Finset.sum_le_sum hBad_le
        _ = activeLabels.card * Bcol := by simp [Finset.sum_const]
        _ ≤ (r * K) * Bcol := Nat.mul_le_mul_right Bcol hActive_card
    have hreal : ((T.filter (fun x => d.hardGraph.Adj x z ∧ z ∉ S x)).card : ℝ) ≤
        (((r * K) * Bcol : ℕ) : ℝ) := by exact_mod_cast hnat
    exact hreal.trans hbudget

end ErdosFaberLovasz.Impl.Thm61.Kahn46VuTestsPacking
