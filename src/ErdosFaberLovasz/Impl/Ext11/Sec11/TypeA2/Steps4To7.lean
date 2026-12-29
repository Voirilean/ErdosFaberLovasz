import Mathlib
import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11Cases
import ErdosFaberLovasz.Specs.Sec11A1
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Helpers
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Steps1To3

/-!
# Section 11 (Case A2), Steps 4–7: Absorption and Small-Edge Colouring

Starting from `A2Data p n` (Steps 1–3), this file executes:
* Step 4: Extends the (at most one) difficult huge edge in `Cdiff` via `h7.lemma713`
  (either exiting early with `HasProperEdgeColoring H n`, or obtaining `M_diff`).
* Step 5: Absorbs `Cmed ∪ Chuge` into `Rabs \ M_diff` via `h7.lemma712`.
* Step 6: Regularises `H_small \ Rres` via `h10.lemma106` and extends `Cmain` via `h8.lemma82`,
  stripping dummy singletons while tracking singleton counts at vertices with `d_H(w) < n - 3`.
* Step 7: Covers the remaining small edges `Hrem` using `Cbuff` via `h8.lemma83`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Steps4To7

open scoped BigOperators Classical
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Sec11A1
open ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Helpers
open ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Steps1To3

/-- Output of Steps 4–7 of Section 11 for Case A2. -/
def A2PreFinal (p : EFLParams) (n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (H : Finset (Finset V)) (φ : {e // e ∈ a1S0 p H} → Fin n),
    IsLinearHypergraph H → (∀ e ∈ H, 2 ≤ e.card) →
    TypeA p n (a1S0 p H) φ → IsFull p.ρ1 p.ε1 H →
    HasProperEdgeColoring H n ∨
    ∃ (Cprev Cdiff Cfinal : Finset (Fin n))
      (Mprev : Fin n → Finset (Finset V))
      (Rfinal Rres Rabs Rreg : Finset (Finset V)),
      -- Colour partition
      Cdiff ⊆ Cprev ∧ Cdiff.card ≤ 1 ∧
      Disjoint Cprev Cfinal ∧ Cprev ∪ Cfinal = Finset.univ ∧
      ((1 - p.ρ1) * (n : ℝ) ≤ (Cprev.card : ℝ)) ∧
      ((Cprev.card : ℝ) ≤ (1 - p.ρ1 + 15 * Real.sqrt p.γ1) * (n : ℝ)) ∧
      -- Matchings and residual graph partition H
      (∀ c ∈ Cprev, IsMatching (Mprev c)) ∧
      (∀ c ∈ Cprev, Mprev c ⊆ H) ∧
      (∀ c1 ∈ Cprev, ∀ c2 ∈ Cprev, c1 ≠ c2 → Disjoint (Mprev c1) (Mprev c2)) ∧
      Rfinal ⊆ Rres ∧ Rres = Rabs ∪ Rreg ∧
      (∀ c ∈ Cprev, Disjoint (Mprev c) Rfinal) ∧
      (∀ e ∈ H, e ∈ Rfinal ∨ ∃ c ∈ Cprev, e ∈ Mprev c) ∧
      -- Reservoir properties and bounded usage
      IsAbsorber (p.ρ1 / 2) p.ξ p.ξ p.ε1 H.val (a1Fam p n H φ) Rabs ∧
      IsLowerRegularIn (p.ρ1 / 2) p.ξ (a1G' p n H) Rabs ∧
      IsRegularisingReservoir p.ρ1 p.ξ p.ε1 H Rabs Rreg ∧
      (∀ w : V, (finsetDeg (Rres \ Rfinal) w : ℝ) ≤ 15 * Real.sqrt p.γ1 * (n : ℝ)) ∧
      -- Coverage of U and high-degree vertices (for Step 9)
      (∀ c ∈ Cdiff, degEqVerts H (n - 1) ⊆ vertsOf (Mprev c)) ∧
      (∀ w ∈ a1U p n H, n - 3 ≤ finsetDeg H w →
        ((Cprev \ Cdiff).filter (fun c => w ∉ vertsOf (Mprev c))).card ≤ 1) ∧
      (∀ w ∈ a1U p n H, finsetDeg H w < n - 3 →
        ((Cprev \ Cdiff).filter (fun c => w ∉ vertsOf (Mprev c))).card ≤ 1 + (n - 3 - finsetDeg H w)) ∧
      (∀ c ∈ Cprev \ Cdiff,
        ((a1U p n H).filter (fun w => n - 3 ≤ finsetDeg H w ∧ w ∉ vertsOf (Mprev c))).card ≤ 1)

section Helpers

private lemma toNat_floor_le {x : ℝ} (hx : 0 ≤ x) : (⌊x⌋.toNat : ℝ) ≤ x := by
  have h0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  have hcast : (⌊x⌋.toNat : ℝ) = (⌊x⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
  rw [hcast]
  exact Int.floor_le x

private lemma sub_one_lt_toNat_floor {x : ℝ} (hx : 0 ≤ x) : x - 1 < (⌊x⌋.toNat : ℝ) := by
  have h0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  have hcast : (⌊x⌋.toNat : ℝ) = (⌊x⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
  rw [hcast]
  exact Int.sub_one_lt_floor x

private lemma exists_disjoint_S123 {V : Type} [DecidableEq V]
    (U : Finset V) (n1 n3 : ℕ) (hsum : n1 + n3 ≤ U.card) :
    ∃ S1 S2 S3 : Finset V,
      S1 ⊆ U ∧ S2 ⊆ U ∧ S3 ⊆ U ∧
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 ∧
      S1.card = n1 ∧ S3.card = n3 ∧ S2.card = U.card - n1 - n3 := by
  obtain ⟨S1, hS1_sub, hS1_card⟩ := Finset.exists_subset_card_eq (show n1 ≤ U.card by omega)
  have h3_le : n3 ≤ (U \ S1).card := by
    rw [Finset.card_sdiff hS1_sub, hS1_card]; omega
  obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq h3_le
  let S2 := (U \ S1) \ S3
  have hS3_U : S3 ⊆ U := Finset.Subset.trans hS3_sub Finset.sdiff_subset
  have hS2_U : S2 ⊆ U := Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset
  have h13 : Disjoint S1 S3 := Disjoint.mono_right hS3_sub Finset.disjoint_sdiff
  have h12 : Disjoint S1 S2 := Disjoint.mono_right Finset.sdiff_subset Finset.disjoint_sdiff
  have h23 : Disjoint S2 S3 := Finset.sdiff_disjoint
  have hS2_card : S2.card = U.card - n1 - n3 := by
    rw [Finset.card_sdiff hS3_sub, Finset.card_sdiff hS1_sub, hS1_card, hS3_card]
  exact ⟨S1, S2, S3, hS1_sub, hS2_U, hS3_U, h12, h13, h23, hS1_card, hS3_card, hS2_card⟩

private lemma finsetDeg_le_card_of_biUnion_matchings {V ι : Type} [Fintype ι] [DecidableEq V]
    {E : Finset (Finset V)} {N : ι → Finset (Finset V)}
    (hmatch : ∀ i, IsMatching (N i)) (hsub : E ⊆ Finset.univ.biUnion N) (w : V) :
    finsetDeg E w ≤ Fintype.card ι := by
  have hex : ∀ e ∈ E.filter (fun e => w ∈ e), ∃ i : ι, e ∈ N i := by
    intro e he
    rw [Finset.mem_filter] at he
    have := hsub he.1
    rw [Finset.mem_biUnion] at this
    rcases this with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  by_cases hι : Nonempty ι
  · have hle : (E.filter (fun e => w ∈ e)).card ≤ (Finset.univ : Finset ι).card := by
      refine Finset.card_le_card_of_injOn
        (fun e => if he : e ∈ E.filter (fun e => w ∈ e) then Classical.choose (hex e he) else Classical.arbitrary ι)
        (fun _ _ => Finset.mem_univ _) ?_
      intro e1 he1 e2 he2 heq
      dsimp only at heq
      rw [Finset.mem_coe] at he1 he2
      rw [dif_pos he1, dif_pos he2] at heq
      have hm1 : e1 ∈ N (Classical.choose (hex e1 he1)) := Classical.choose_spec (hex e1 he1)
      have hm2 : e2 ∈ N (Classical.choose (hex e1 he1)) := by
        rw [heq]; exact Classical.choose_spec (hex e2 he2)
      by_contra hne
      have hdisj := hmatch (Classical.choose (hex e1 he1)) e1 hm1 e2 hm2 hne
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2
    simpa [finsetDeg] using hle
  · have hemp : E.filter (fun e => w ∈ e) = ∅ := by
      rw [Finset.eq_empty_iff_forall_not_mem]
      intro e he
      rcases hex e he with ⟨i, _⟩
      exact hι ⟨i⟩
    simp [finsetDeg, hemp]

private lemma finsetDeg_le_one_of_matching {V : Type} [DecidableEq V]
    {M : Finset (Finset V)} (hM : IsMatching M) (w : V) :
    finsetDeg M w ≤ 1 := by
  unfold finsetDeg
  refine Finset.card_le_one.mpr ?_
  intro e1 he1 e2 he2
  rw [Finset.mem_filter] at he1 he2
  by_contra hne
  exact Finset.disjoint_left.mp (hM e1 he1.1 e2 he2.1 hne) he1.2 he2.2

private lemma isEdgeDisjointMatchings_of_finset {V ι : Type} [Fintype ι] [DecidableEq V]
    {H : Finset (Finset V)} {N : ι → Finset (Finset V)}
    (hmatch : ∀ i, IsMatching (N i))
    (hsub : ∀ i, N i ⊆ H)
    (hdisj : ∀ i j, i ≠ j → Disjoint (N i) (N j)) :
    IsEdgeDisjointMatchings H.val N := by
  refine ⟨hmatch, ?_⟩
  rw [Multiset.le_iff_count]
  intro e
  rw [Multiset.count_sum']
  by_cases he : ∃ i, e ∈ N i
  · rcases he with ⟨i0, hi0⟩
    have hsum : ∑ i : ι, Multiset.count e (N i).val = 1 := by
      rw [Finset.sum_eq_single i0]
      · exact Multiset.count_eq_one_of_mem (N i0).nodup hi0
      · intro j _ hjne
        have hnot : e ∉ N j := fun hj => Finset.disjoint_left.mp (hdisj i0 j hjne.symm) hi0 hj
        exact Multiset.count_eq_zero.mpr hnot
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [hsum]
    have heH : e ∈ H := hsub i0 hi0
    rw [Multiset.count_eq_one_of_mem H.nodup heH]
  · push_neg at he
    have hsum : ∑ i : ι, Multiset.count e (N i).val = 0 :=
      Finset.sum_eq_zero (fun i _ => Multiset.count_eq_zero.mpr (he i))
    rw [hsum]
    exact Nat.zero_le _

private lemma disjoint_of_sum_le_finset {V ι : Type} [Fintype ι] [DecidableEq V]
    {H : Finset (Finset V)} {N : ι → Finset (Finset V)}
    (hle : (∑ i : ι, (N i).val) ≤ H.val) :
    (∀ i, N i ⊆ H) ∧ (∀ i j, i ≠ j → Disjoint (N i) (N j)) := by
  constructor
  · intro i e he
    have hc := Multiset.le_iff_count.mp hle e
    rw [Multiset.count_sum'] at hc
    have hge1 : 1 ≤ ∑ j : ι, Multiset.count e (N j).val := by
      calc 1 = Multiset.count e (N i).val := (Multiset.count_eq_one_of_mem (N i).nodup he).symm
        _ ≤ ∑ j : ι, Multiset.count e (N j).val :=
            Finset.single_le_sum (f := fun j => Multiset.count e (N j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact Multiset.count_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (le_trans hge1 hc))
  · intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    have hc := Multiset.le_iff_count.mp hle e
    rw [Multiset.count_sum'] at hc
    have hH : Multiset.count e H.val ≤ 1 := Multiset.nodup_iff_count_le_one.mp H.nodup e
    have hpair : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hge2 : 2 ≤ ∑ k : ι, Multiset.count e (N k).val := by
      calc 2 = Multiset.count e (N i).val + Multiset.count e (N j).val := by
              rw [Multiset.count_eq_one_of_mem (N i).nodup hei,
                  Multiset.count_eq_one_of_mem (N j).nodup hej]
        _ = ∑ k ∈ ({i, j} : Finset ι), Multiset.count e (N k).val := by
              rw [Finset.sum_pair hij]
        _ ≤ ∑ k : ι, Multiset.count e (N k).val :=
              Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => Nat.zero_le _)
    omega

private lemma sum_sdiff_le_sdiff_of_le {V ι : Type} [Fintype ι] [DecidableEq V]
    {N : ι → Finset (Finset V)} {A : Multiset (Finset V)}
    (hle : (∑ i : ι, (N i).val) ≤ A) (e : Finset V) :
    (Finset.univ.filter (fun i : ι => e ∈ N i)).card ≤ Multiset.count e A := by
  have hc := Multiset.le_iff_count.mp hle e
  rw [Multiset.count_sum'] at hc
  have hcard : (Finset.univ.filter (fun i : ι => e ∈ N i)).card =
      ∑ i : ι, Multiset.count e (N i).val := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : e ∈ N i
    · rw [if_pos h, Multiset.count_eq_one_of_mem (N i).nodup h]
    · rw [if_neg h, Multiset.count_eq_zero.mpr h]
  omega

private lemma count_singleton_regularised {V : Type} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (hge2 : ∀ e ∈ H, 2 ≤ e.card) (w : V) :
    Multiset.count ({w} : Finset V) (regularisedHypergraph H) =
      Fintype.card V - 3 - finsetDeg H w := by
  unfold regularisedHypergraph
  rw [Multiset.count_add, Multiset.count_sum']
  have hnotH : ({w} : Finset V) ∉ H := by
    intro hmem
    have := hge2 {w} hmem
    simp at this
  rw [Multiset.count_eq_zero.mpr hnotH, zero_add]
  rw [Finset.sum_eq_single w]
  · simp [Multiset.count_replicate]
  · intro u _ huw
    rw [Multiset.count_replicate]
    have hne : ({u} : Finset V) ≠ {w} := by
      intro h; exact huw (Finset.singleton_injective h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ w) h

private lemma vertsOf_filter_ge2 {V : Type} [DecidableEq V]
    {M : Finset (Finset V)} {w : V} (hw : w ∈ vertsOf M) :
    w ∈ vertsOf (M.filter (fun e => 2 ≤ e.card)) ∨ ({w} : Finset V) ∈ M := by
  unfold vertsOf at hw ⊢
  rw [Finset.mem_biUnion] at hw
  rcases hw with ⟨e, heM, hwe⟩
  by_cases h2 : 2 ≤ e.card
  · exact Or.inl (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, h2⟩, hwe⟩)
  · right
    have h1 : e.card = 1 := by
      have hpos : 0 < e.card := Finset.card_pos.mpr ⟨w, hwe⟩
      omega
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
    have hu : w = u := Finset.mem_singleton.mp hwe
    subst hu
    exact heM

private lemma filter_ge2_le_H {V : Type} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} {M : Finset (Finset V)}
    (hle : M.val ≤ regularisedHypergraph H) :
    M.filter (fun e => 2 ≤ e.card) ⊆ H := by
  intro e he
  rw [Finset.mem_filter] at he
  have hmem : e ∈ regularisedHypergraph H := Multiset.mem_of_le hle he.1
  rcases mem_regularisedHypergraph.mp hmem with heH | ⟨w, rfl, _⟩
  · exact heH
  · simp at he

private lemma colourClass_isMatching {V : Type} [DecidableEq V]
    {S : Finset (Finset V)} {φ : {e // e ∈ S} → Fin n}
    (hprop : IsProperColouring S φ) (c : Fin n) :
    IsMatching (colourClass S φ c) := by
  intro e he f hf hne
  rw [mem_colourClass_iff] at he hf
  by_contra hnd
  rw [Finset.not_disjoint_iff] at hnd
  rcases hnd with ⟨w, hwe, hwf⟩
  have hinter : e ∩ f ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨w, Finset.mem_inter.mpr ⟨hwe, hwf⟩⟩
  have hne' : (⟨e, he.1⟩ : {x // x ∈ S}) ≠ ⟨f, hf.1⟩ := fun h => hne (congrArg Subtype.val h)
  exact hprop ⟨e, he.1⟩ ⟨f, hf.1⟩ hne' hinter (he.2.trans hf.2.symm)

private lemma vertsOf_colourClass_eq_cover {V : Type} [DecidableEq V]
    {S : Finset (Finset V)} {φ : {e // e ∈ S} → Fin n} (c : Fin n) :
    vertsOf (colourClass S φ c) = cover S φ c := by
  ext v
  unfold vertsOf cover
  simp only [Finset.mem_biUnion, id_eq, mem_colourClass_iff, Finset.mem_filter, Finset.mem_univ,
    true_and, Subtype.exists]
  constructor
  · rintro ⟨e, ⟨heS, hφe⟩, hve⟩
    exact ⟨e, heS, hφe, hve⟩
  · rintro ⟨e, heS, hφe, hve⟩
    exact ⟨e, ⟨heS, hφe⟩, hve⟩

private lemma isAbsorber_weaken_typ {V : Type} [Fintype V] [DecidableEq V]
    {ρ γ1 γ2 ξ ε : ℝ} {H : Multiset (Finset V)} {Fam R : Finset (Finset V)}
    (h : IsAbsorber ρ γ1 ξ ε H Fam R) (hle : γ1 ≤ γ2) :
    IsAbsorber ρ γ2 ξ ε H Fam R := by
  rcases h with ⟨hsub, htyp, hupp⟩
  refine ⟨hsub, ?_, hupp⟩
  intro X hX v
  have hv := htyp X hX v
  have hnn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  exact ⟨le_trans hv.1 (mul_le_mul_of_nonneg_right hle hnn),
         le_trans hv.2 (mul_le_mul_of_nonneg_right hle hnn)⟩

private lemma multiset_sub_count_ge_of_not_mem {V : Type} [DecidableEq V]
    {A B : Multiset (Finset V)} {e : Finset V}
    (hA : 1 ≤ Multiset.count e A) (hB : Multiset.count e B = 0) :
    1 ≤ Multiset.count e (A - B) := by
  rw [Multiset.count_sub, hB]; omega

private lemma multiDeg_le_of_le {V : Type} [DecidableEq V]
    {A B : Multiset (Finset V)} (hle : A ≤ B) (w : V) :
    multiDeg A w ≤ multiDeg B w := by
  unfold multiDeg
  exact Multiset.card_le_card (Multiset.filter_le_filter _ hle)

private lemma multiDeg_val_eq_finsetDeg {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (w : V) :
    multiDeg H.val w = finsetDeg H w := by
  rfl

private lemma finsetDeg_mono {V : Type} [DecidableEq V]
    {A B : Finset (Finset V)} (h : A ⊆ B) (w : V) :
    finsetDeg A w ≤ finsetDeg B w :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

private lemma finsetDeg_union_le {V : Type} [DecidableEq V]
    (A B : Finset (Finset V)) (w : V) :
    finsetDeg (A ∪ B) w ≤ finsetDeg A w + finsetDeg B w := by
  unfold finsetDeg
  rw [Finset.filter_union]
  exact Finset.card_union_le _ _

end Helpers

set_option maxHeartbeats 4000000 in
/-- Pointwise execution of Steps 4–7 with opaque `p : EFLParams`. -/
private lemma steps4to7_pointwise {V : Type} [Fintype V] [DecidableEq V]
    (p : EFLParams) (n : ℕ) (hcard : Fintype.card V = n)
    (H : Finset (Finset V)) (φ : {e // e ∈ a1S0 p H} → Fin n)
    (hlin : IsLinearHypergraph H) (hge2 : ∀ e ∈ H, 2 ≤ e.card)
    (hTypeA : TypeA p n (a1S0 p H) φ) (hFull : IsFull p.ρ1 p.ε1 H)
    (hA2 : A2Data p n)
    -- Parameter inequalities
    (hρ1 : 0 < p.ρ1) (hρ1_q : p.ρ1 ≤ 1 / 4)
    (hε1 : 0 < p.ε1) (hε1_ρ1 : p.ε1 ≤ p.ρ1 / 40)
    (hγ1 : 0 < p.γ1) (hsqrtγ1_ρ1 : Real.sqrt p.γ1 ≤ p.ρ1 / 100)
    (hγ1_le_sqrt : p.γ1 ≤ Real.sqrt p.γ1)
    (hβ : 0 < p.β) (hβ_le : p.β ≤ 1 / 100)
    (hr1 : 2 ≤ p.r1) (hξ : 0 < p.ξ) (hξ_γ1 : p.ξ ≤ p.γ1)
    (hr0_pos : 1 ≤ p.r0) (hr0_r1 : 2 * (p.r1 : ℝ) ≤ p.β * (p.r0 : ℝ))
    (hn100 : 100 ≤ n)
    (hn_huge : 32 / p.β ^ 2 ≤ p.γ1 * (n : ℝ))
    (hn_γ1 : 10 ≤ p.γ1 * (n : ℝ))
    (hn_β : 10 ≤ p.β * (n : ℝ))
    (hn_D23 : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (A1D p n : ℝ))
    -- Specialized theorem instances at concrete (V, n)
    (h713_n : ∀ e ∈ H, p.β * (n : ℝ) / 4 ≤ (e.card : ℝ) →
      (∃ M' : Finset (Finset V),
        IsMatching M' ∧ e ∈ M' ∧ M' \ {e} ⊆ graphPart H ∧
        degEqVerts H (n - 1) ⊆ vertsOf M' ∧
        (degEqVerts H (n - 2) \ vertsOf M').card ≤ 5) ∨
      HasProperEdgeColoring H n)
    (h712_n : ∀ R : Finset (Finset V), R ⊆ graphPart H →
      let U := highDegVerts (graphPart H) p.ε1 n
      ∀ S : Finset V, S ⊆ U →
        ((1 - 10 * p.ε1) * (n : ℝ) < (U.card : ℝ) → (2 * p.γ1 + p.ε1) * (n : ℝ) < (S.card : ℝ)) →
      ∀ k : ℕ, (k : ℝ) ≤ (2 * p.γ1) * (n : ℝ) →
      ∀ N : Fin k → Finset (Finset V),
        IsEdgeDisjointMatchings H.val N →
        (∀ i, IsAbsorbableBySmall (p.ρ1 / 2) p.ε1 (2 * p.γ1) p.κ p.ξ H.val (N i) R S ∨
          (IsAbsorbableByTyp (p.ρ1 / 2) p.ε1 (2 * p.γ1) p.κ p.ξ H.val (N i) R S ∧
            ¬ IsDifficult p.ε1 H (N i))) →
        ∃ N' : Fin k → Finset (Finset V),
          IsEdgeDisjointMatchings H.val N' ∧
          (∀ i, N i ⊆ N' i ∧ N' i \ N i ⊆ R) ∧
          (if (U.card : ℝ) ≤ (1 - 10 * p.ε1) * (n : ℝ) then PerfectCoverage U N'
           else NearlyPerfectCoverage U S N'))
    (h106_n : ∀ Fam : Finset (Finset V), Finset.univ ∈ Fam →
      ∀ Rres : Finset (Finset V),
        (IsReservoirA1 p.ρ1 p.ξ p.ε1 H Fam Rres ∨
         IsReservoirA2 p.ρ1 p.ξ p.ε1 H Fam Rres ∨
         (IsReservoirB p.ρ1 p.ξ p.ε1 H Fam Rres ∧ 3 * p.ρ1 ≤ p.ε1)) →
        ∃ s : V → ℕ,
          let H' := ((H.filter (fun e => e.card ≤ p.r1)) \ Rres).val +
            ∑ w : V, Multiset.replicate (s w) ({w} : Finset V)
          H' ≤ regularisedHypergraph H ∧
          ∀ w : V, |(multiDeg H' w : ℝ) - (1 - p.ρ1) * ((n : ℝ) - 1)| ≤ (1 - p.ρ1) * p.β * (n : ℝ))
    (h82_n : ∀ D : ℕ, (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (D : ℝ) → (D : ℝ) ≤ (n : ℝ) →
      ∀ Hreg : Multiset (Finset V), IsLinearMultiHypergraph Hreg →
      let G := multiGraphPart Hreg
      let U := highDegVerts G p.ε1 n
      ∀ S : Finset V, S ⊆ U →
        ((1 - 2 * p.ε1) * (n : ℝ) < (U.card : ℝ) → (D : ℝ) + (5 * p.γ1) * (n : ℝ) ≤ (S.card : ℝ)) →
      ∀ R : Finset (Finset V), R ⊆ G →
        (∃ Fam : Finset (Finset V), U ∈ Fam ∧ Finset.univ ∈ Fam ∧
          IsAbsorber (p.ρ1 / 2) (5 * p.γ1) p.ξ p.ε1 Hreg Fam R) →
      ∀ H' : Multiset (Finset V),
        (∀ e ∈ H', e.card ≤ p.r1) →
        (∀ w : V, |(multiDeg H' w : ℝ) - (D : ℝ)| ≤ (4 * p.β) * (D : ℝ)) →
      ∀ M : Fin D → Finset (Finset V),
        (∀ i, IsMatching (M i)) →
        (∑ i : Fin D, (M i).val) + H' + R.val ≤ Hreg →
        (∀ i, ((vertsOf (M i)).card : ℝ) ≤ (4 * p.β) * (D : ℝ)) →
        (∀ e ∈ H', ((Finset.univ.filter (fun i => (e ∩ vertsOf (M i)).Nonempty)).card : ℝ) ≤
          (4 * p.β) * (D : ℝ)) →
        ∃ N : Fin D → Finset (Finset V),
          IsEdgeDisjointMatchings Hreg N ∧
          (∀ i, M i ⊆ N i) ∧
          (∑ i : Fin D, (N i \ M i).val) ≤ H' + R.val ∧
          (∀ w : V,
            (((R.filter (fun e => w ∈ e)).filter (fun e => ∃ i, e ∈ N i)).card : ℝ) ≤
              (5 * p.γ1) * (D : ℝ) ∧
            ((multiDeg (H' - ∑ i : Fin D, (N i \ M i).val) w : ℕ) : ℝ) ≤ (5 * p.γ1) * (D : ℝ)) ∧
          (if (U.card : ℝ) ≤ (1 - 2 * p.ε1) * (n : ℝ) then PerfectCoverage U N
           else NearlyPerfectCoverage U S N))
    (h83_n : ∀ D : ℕ, (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (D : ℝ) → (D : ℝ) ≤ (n : ℝ) →
      let G := graphPart H
      let U := highDegVerts G p.ε1 n
      ∀ k : ℕ, (10 * Real.sqrt p.γ1) * (D : ℝ) / 2 ≤ (k : ℝ) →
        (k : ℝ) ≤ (10 * Real.sqrt p.γ1) * (D : ℝ) →
      ∀ M : Fin k → Finset (Finset V),
        IsEdgeDisjointMatchings H.val M →
        (∀ i, ((vertsOf (M i)).card : ℝ) ≤ (10 * Real.sqrt p.γ1) * (n : ℝ) / 2) →
      ∀ R : Finset (Finset V), R ⊆ G → Disjoint R (Finset.univ.biUnion M) →
        IsAbsorber (p.ρ1 / 2) (10 * (10 * Real.sqrt p.γ1)) p.ξ p.ε1 H.val
          ({Finset.univ, U} : Finset (Finset V)) R →
      ∀ Hrem : Finset (Finset V), Hrem ⊆ H →
        Disjoint Hrem R → Disjoint Hrem (Finset.univ.biUnion M) →
        (∀ w : V, (finsetDeg Hrem w : ℝ) ≤ (10 * Real.sqrt p.γ1) ^ 2 * (D : ℝ) / 20) →
        (∀ e ∈ Hrem, e.card ≤ p.r1) →
        (∀ e ∈ Hrem, ((Finset.univ.filter (fun i => (e ∩ vertsOf (M i)).Nonempty)).card : ℝ) ≤
          (10 * Real.sqrt p.γ1) ^ 2 * (D : ℝ) / 100) →
      ∀ S : Finset V, S ⊆ U →
        ((1 - 10 * p.ε1) * (n : ℝ) < (U.card : ℝ) →
          ((10 * Real.sqrt p.γ1) + p.ε1) * (n : ℝ) < (S.card : ℝ)) →
        ∃ N : Fin k → Finset (Finset V),
          IsEdgeDisjointMatchings H.val N ∧
          (∀ i, M i ⊆ N i ∧ N i \ M i ⊆ Hrem ∪ R) ∧
          Hrem ⊆ Finset.univ.biUnion (fun i => N i \ M i) ∧
          (if (U.card : ℝ) ≤ (1 - 10 * p.ε1) * (n : ℝ) then PerfectCoverage U N
           else NearlyPerfectCoverage U S N)) :
    HasProperEdgeColoring H n ∨
    ∃ (Cprev Cdiff Cfinal : Finset (Fin n))
      (Mprev : Fin n → Finset (Finset V))
      (Rfinal Rres Rabs Rreg : Finset (Finset V)),
      Cdiff ⊆ Cprev ∧ Cdiff.card ≤ 1 ∧
      Disjoint Cprev Cfinal ∧ Cprev ∪ Cfinal = Finset.univ ∧
      ((1 - p.ρ1) * (n : ℝ) ≤ (Cprev.card : ℝ)) ∧
      ((Cprev.card : ℝ) ≤ (1 - p.ρ1 + 15 * Real.sqrt p.γ1) * (n : ℝ)) ∧
      (∀ c ∈ Cprev, IsMatching (Mprev c)) ∧
      (∀ c ∈ Cprev, Mprev c ⊆ H) ∧
      (∀ c1 ∈ Cprev, ∀ c2 ∈ Cprev, c1 ≠ c2 → Disjoint (Mprev c1) (Mprev c2)) ∧
      Rfinal ⊆ Rres ∧ Rres = Rabs ∪ Rreg ∧
      (∀ c ∈ Cprev, Disjoint (Mprev c) Rfinal) ∧
      (∀ e ∈ H, e ∈ Rfinal ∨ ∃ c ∈ Cprev, e ∈ Mprev c) ∧
      IsAbsorber (p.ρ1 / 2) p.ξ p.ξ p.ε1 H.val (a1Fam p n H φ) Rabs ∧
      IsLowerRegularIn (p.ρ1 / 2) p.ξ (a1G' p n H) Rabs ∧
      IsRegularisingReservoir p.ρ1 p.ξ p.ε1 H Rabs Rreg ∧
      (∀ w : V, (finsetDeg (Rres \ Rfinal) w : ℝ) ≤ 15 * Real.sqrt p.γ1 * (n : ℝ)) ∧
      (∀ c ∈ Cdiff, degEqVerts H (n - 1) ⊆ vertsOf (Mprev c)) ∧
      (∀ w ∈ a1U p n H, n - 3 ≤ finsetDeg H w →
        ((Cprev \ Cdiff).filter (fun c => w ∉ vertsOf (Mprev c))).card ≤ 1) ∧
      (∀ w ∈ a1U p n H, finsetDeg H w < n - 3 →
        ((Cprev \ Cdiff).filter (fun c => w ∉ vertsOf (Mprev c))).card ≤ 1 + (n - 3 - finsetDeg H w)) ∧
      (∀ c ∈ Cprev \ Cdiff,
        ((a1U p n H).filter (fun w => n - 3 ≤ finsetDeg H w ∧ w ∉ vertsOf (Mprev c))).card ≤ 1) := by
  obtain ⟨Cmed, Cdiff, Chuge, Cmain, Cbuff, Cfinal, Rres, Rabs, Rreg,
    hprop, hCmed_card, hCmed_med, hCmed_cov, hnonmed_cov, _hhuge_class1,
    hunion_all, hdisj_md, hdisj_mdh, hdisj_123m, hdisj_123mb, hdisj_allf,
    hT1, hCdiff_card, hCdiff_huge, hChuge_props, hHuge_in, hChuge_diff_card,
    hCmain_card, hCbuff_card, hprev_lo, hprev_hi, hClaim1_1, hClaim1_2,
    hRres_eq, hRabs_abs, hRabs_low, hRreg, hRres_A2⟩ :=
    hA2 hcard H φ hlin hge2 hTypeA hFull
  let S0 := a1S0 p H
  let U := a1U p n H
  let Fam := a1Fam p n H φ
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hU_full : (1 - 10 * p.ε1) * (n : ℝ) ≤ (U.card : ℝ) := by
    have := hFull.1; simpa [U, a1U, hcard] using this
  have hU_Fam : U ∈ Fam := by
    unfold Fam a1Fam U a1U
    exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have huniv_Fam : (Finset.univ : Finset V) ∈ Fam := by
    unfold Fam a1Fam
    exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  -- Disjoint defect sets S1, S2, S3 ⊆ U
  let n1 : ℕ := Nat.ceil ((2 * p.γ1 + p.ε1) * (n : ℝ)) + 1
  let n3 : ℕ := Nat.ceil ((10 * Real.sqrt p.γ1 + p.ε1) * (n : ℝ)) + 1
  have hn1_le : (n1 : ℝ) ≤ (2 * p.γ1 + p.ε1) * (n : ℝ) + 2 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (2 * p.γ1 + p.ε1) * (n : ℝ) by positivity)
    have hcast : (n1 : ℝ) = (Nat.ceil ((2 * p.γ1 + p.ε1) * (n : ℝ)) : ℝ) + 1 := by
      simp [n1]
    linarith
  have hn3_le : (n3 : ℝ) ≤ (10 * Real.sqrt p.γ1 + p.ε1) * (n : ℝ) + 2 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (10 * Real.sqrt p.γ1 + p.ε1) * (n : ℝ) by positivity)
    have hcast : (n3 : ℝ) = (Nat.ceil ((10 * Real.sqrt p.γ1 + p.ε1) * (n : ℝ)) : ℝ) + 1 := by
      simp [n3]
    linarith
  have hsum13_le : n1 + n3 ≤ U.card := by
    have hR : ((n1 + n3 : ℕ) : ℝ) ≤ (U.card : ℝ) := by
      push_cast
      nlinarith only [hn1_le, hn3_le, hU_full, hε1_ρ1, hsqrtγ1_ρ1, hγ1_le_sqrt, hρ1_q, hnR100]
    exact_mod_cast hR
  obtain ⟨S1, S2, S3, hS1_U, hS2_U, hS3_U, hS12, hS13, hS23, hS1_card, hS3_card, hS2_card⟩ :=
    exists_disjoint_S123 U n1 n3 hsum13_le
  -- Useful facts about D = A1D p n and D' = A1D' p n
  let D := A1D p n
  let D' := A1D' p n
  have hD_le : (D : ℝ) ≤ (1 - p.ρ1) * ((n : ℝ) - 1) :=
    toNat_floor_le (by nlinarith only [hρ1_q, hnR1])
  have hD_ge : (1 - p.ρ1) * ((n : ℝ) - 1) - 1 < (D : ℝ) :=
    sub_one_lt_toNat_floor (by nlinarith only [hρ1_q, hnR1])
  have hD_le_n : (D : ℝ) ≤ (n : ℝ) := by nlinarith only [hD_le, hρ1, hnR1]
  have hD_half : (n : ℝ) / 2 ≤ (D : ℝ) := by nlinarith only [hD_ge, hρ1_q, hnR100]
  have hD'_le : (D' : ℝ) ≤ 10 * Real.sqrt p.γ1 * (D : ℝ) :=
    toNat_floor_le (by positivity)
  have hD'_ge : 10 * Real.sqrt p.γ1 * (D : ℝ) - 1 < (D' : ℝ) :=
    sub_one_lt_toNat_floor (by positivity)
  -- Rabs ⊆ graphPart H and Rres ⊆ graphPart H
  have hRabs_sub_G : Rabs ⊆ graphPart H := by
    intro e he
    have h1 := hRabs_abs.1 he
    rw [multiGraphPart_val] at h1
    exact (Finset.mem_filter.mp h1).1
  have hRreg_sub_G : Rreg ⊆ graphPart H :=
    Finset.Subset.trans hRreg.1 Finset.sdiff_subset
  have hRres_sub_G : Rres ⊆ graphPart H := by
    rw [hRres_eq]; exact Finset.union_subset hRabs_sub_G hRreg_sub_G
  -- Disjointness of S0 and graphPart H (edges of S0 have card > r1 ≥ 2)
  have hS0_disj_G : Disjoint S0 (graphPart H) := by
    rw [Finset.disjoint_left]
    intro e heS heG
    have h1 := (Finset.mem_filter.mp heS).2
    have h2 := (Finset.mem_filter.mp heG).2
    omega
  -- Step 4: Handle Cdiff (at most 1 colour) via h7.lemma713
  have hStep4 : HasProperEdgeColoring H n ∨
      ∃ (Mdiff_fn : Fin n → Finset (Finset V)) (Mdiff_G : Finset (Finset V)),
        IsMatching Mdiff_G ∧ Mdiff_G ⊆ graphPart H ∧
        (∀ c ∈ Cdiff, IsMatching (Mdiff_fn c) ∧ Mdiff_fn c ⊆ H ∧
          colourClass S0 φ c ⊆ Mdiff_fn c ∧
          Mdiff_fn c \ colourClass S0 φ c = Mdiff_G ∧
          degEqVerts H (n - 1) ⊆ vertsOf (Mdiff_fn c)) ∧
        (Cdiff = ∅ → Mdiff_G = ∅) := by
    by_cases hCdiff_emp : Cdiff = ∅
    · refine Or.inr ⟨fun _ => ∅, ∅, ?_, Finset.empty_subset _, ?_, fun _ => rfl⟩
      · intro e he; exact absurd he (Finset.not_mem_empty _)
      · intro c hc; rw [hCdiff_emp] at hc; exact absurd hc (Finset.not_mem_empty _)
    · obtain ⟨cd, hcd⟩ := Finset.nonempty_iff_ne_empty.mpr hCdiff_emp
      obtain ⟨ed, hedH, hed_huge, hed_eq⟩ := hCdiff_huge cd hcd
      rcases h713_n ed hedH hed_huge with ⟨M', hM'_match, hed_in, hM'_G, hM'_cov, _⟩ | hcol
      · refine Or.inr ⟨fun _ => M', M' \ {ed}, ?_, hM'_G, ?_, fun h => absurd h hCdiff_emp⟩
        · intro e he f hf hne
          exact hM'_match e (Finset.mem_sdiff.mp he).1 f (Finset.mem_sdiff.mp hf).1 hne
        · intro c hc
          have hceq : c = cd := Finset.card_le_one.mp hCdiff_card c hc cd hcd
          subst hceq
          refine ⟨hM'_match, ?_, ?_, ?_, hM'_cov⟩
          · intro e he
            by_cases hed : e = ed
            · subst hed; exact hedH
            · exact (Finset.mem_filter.mp (hM'_G (Finset.mem_sdiff.mpr ⟨he, by simp [hed]⟩))).1
          · rw [hed_eq]; exact Finset.singleton_subset_iff.mpr hed_in
          · rw [hed_eq]
      · exact Or.inl hcol
  rcases hStep4 with hcol | ⟨Mdiff_fn, Mdiff_G, hMdiff_G_match, hMdiff_G_sub, hMdiff_props, hMdiff_emp⟩
  · exact Or.inl hcol
  right
  -- Step 5: Absorb Cmed ∪ Chuge into Rabs1 := Rabs \ Mdiff_G via h7.lemma712
  let Rabs1 := Rabs \ Mdiff_G
  have hRabs1_sub_G : Rabs1 ⊆ graphPart H := Finset.Subset.trans Finset.sdiff_subset hRabs_sub_G
  have hRabs_sdiff_1 : ∀ v : V, finsetDeg (Rabs \ Rabs1) v ≤ 1 := by
    intro v
    have hsub : Rabs \ Rabs1 ⊆ Mdiff_G := by
      intro e he
      rw [Finset.mem_sdiff] at he
      by_contra hnot
      exact he.2 (Finset.mem_sdiff.mpr ⟨he.1, hnot⟩)
    exact le_trans (finsetDeg_mono hsub v) (finsetDeg_le_one_of_matching hMdiff_G_match v)
  have hRabs1_abs : IsAbsorber (p.ρ1 / 2) (10 * (2 * p.γ1)) p.ξ p.ε1 H.val Fam Rabs1 := by
    refine isAbsorber_sdiff_of_deg_le hRabs_abs Finset.sdiff_subset
      (show ∀ v, (finsetDeg (Rabs \ Rabs1) v : ℝ) ≤ 1 from fun v => by exact_mod_cast hRabs_sdiff_1 v) ?_
    rw [hcard]
    nlinarith only [hξ_γ1, hn_γ1, hγ1, hnR1]
  let C5 := Cmed ∪ Chuge
  let e5 := C5.equivFin
  let k5 := C5.card
  let M5_init : Fin k5 → Finset (Finset V) := fun i => colourClass S0 φ (e5.symm i).1
  have hC5_disj : Disjoint Cmed Chuge := Disjoint.mono_left Finset.subset_union_left hdisj_mdh
  have hk5_le : (k5 : ℝ) ≤ (2 * p.γ1) * (n : ℝ) := by
    have h1 : k5 ≤ Cmed.card + (Chuge ∪ Cdiff).card := by
      have hsub : C5 ⊆ Cmed ∪ (Chuge ∪ Cdiff) := by
        intro x hx; rcases Finset.mem_union.mp hx with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcast : (k5 : ℝ) ≤ (Cmed.card : ℝ) + ((Chuge ∪ Cdiff).card : ℝ) := by exact_mod_cast h1
    linarith
  have hM5_init_edj : IsEdgeDisjointMatchings H.val M5_init := by
    refine isEdgeDisjointMatchings_of_finset
      (fun i => colourClass_isMatching hprop _)
      (fun i e he => (Finset.mem_filter.mp ((mem_colourClass_iff S0 φ _ _).mp he).1).1) ?_
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    rw [mem_colourClass_iff] at hei hej
    have hceq : (e5.symm i).1 = (e5.symm j).1 := hei.2.symm.trans hej.2
    exact hij (e5.symm.injective (Subtype.ext hceq))
  have hM5_abs : ∀ i : Fin k5,
      IsAbsorbableBySmall (p.ρ1 / 2) p.ε1 (2 * p.γ1) p.κ p.ξ H.val (M5_init i) Rabs1 S1 ∨
      (IsAbsorbableByTyp (p.ρ1 / 2) p.ε1 (2 * p.γ1) p.κ p.ξ H.val (M5_init i) Rabs1 S1 ∧
        ¬ IsDifficult p.ε1 H (M5_init i)) := by
    intro i
    have hsubH : (M5_init i).val ≤ H.val := by
      have hsub : M5_init i ⊆ H := fun e he => (Finset.mem_filter.mp ((mem_colourClass_iff S0 φ _ _).mp he).1).1
      exact Multiset.le_iff_count.mpr (fun e => by
        by_cases hm : e ∈ M5_init i
        · rw [Multiset.count_eq_one_of_mem (M5_init i).nodup hm,
              Multiset.count_eq_one_of_mem H.nodup (hsub hm)]
        · rw [Multiset.count_eq_zero.mpr hm]; exact Nat.zero_le _)
    have hdisjR : Disjoint (M5_init i) Rabs1 :=
      Disjoint.mono (colourClass_subset _ _ _) hRabs1_sub_G hS0_disj_G
    have hU_eq : highDegVerts (multiGraphPart H.val) p.ε1 (Fintype.card V) = U := by
      simp [U, a1U, multiGraphPart_val, hcard]
    rcases Finset.mem_union.mp (e5.symm i).2 with hcm | hch
    · left
      refine ⟨⟨Fam, hU_eq ▸ hU_Fam, huniv_Fam, hRabs1_abs⟩, ⟨hsubH, hdisjR⟩, ?_⟩
      rw [vertsOf_colourClass_eq_cover, hcard]
      exact le_trans (hCmed_cov _ hcm) (by linarith)
    · right
      obtain ⟨hndiff, e, heH, _hehuge, heeq⟩ := hChuge_props _ hch
      refine ⟨⟨⟨Fam, hU_eq ▸ hU_Fam, huniv_Fam, ?_, ?_, hRabs1_abs⟩, ⟨hsubH, hdisjR⟩, ?_⟩, hndiff⟩
      · rw [hU_eq, vertsOf_colourClass_eq_cover]
        unfold Fam a1Fam U a1U S0 a1S0
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(e5.symm i).1, Finset.mem_univ _,
          Finset.mem_insert_self _ _⟩)
      · rw [hU_eq, vertsOf_colourClass_eq_cover]
        unfold Fam a1Fam U a1U S0 a1S0
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(e5.symm i).1, Finset.mem_univ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      · rw [hU_eq, hcard]
        have hverts : vertsOf (M5_init i) = e := by
          show vertsOf (colourClass S0 φ (e5.symm i).1) = e
          rw [heeq]; unfold vertsOf; simp
        rw [hverts]
        by_cases hne : (e ∩ U).Nonempty
        · exact le_trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) (hClaim1_1 e heH hne)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          simp; positivity
  have hS1_size : (1 - 10 * p.ε1) * (n : ℝ) < (U.card : ℝ) →
      (2 * p.γ1 + p.ε1) * (n : ℝ) < (S1.card : ℝ) := by
    intro _
    rw [hS1_card]
    have h1 := Nat.le_ceil ((2 * p.γ1 + p.ε1) * (n : ℝ))
    have hcast : (n1 : ℝ) = (Nat.ceil ((2 * p.γ1 + p.ε1) * (n : ℝ)) : ℝ) + 1 := by simp [n1]
    linarith
  obtain ⟨M5_ext, hM5_edj, hM5_sub, hM5_cov⟩ :=
    h712_n Rabs1 hRabs1_sub_G S1 hS1_U hS1_size k5 hk5_le M5_init hM5_init_edj hM5_abs
  have hM5_npc : NearlyPerfectCoverage U S1 M5_ext := by
    change (if (U.card : ℝ) ≤ (1 - 10 * p.ε1) * (n : ℝ) then PerfectCoverage U M5_ext
      else NearlyPerfectCoverage U S1 M5_ext) at hM5_cov
    by_cases hle : (U.card : ℝ) ≤ (1 - 10 * p.ε1) * (n : ℝ)
    · rw [if_pos hle] at hM5_cov; exact perfectCoverage_imp_nearly hM5_cov
    · rw [if_neg hle] at hM5_cov; exact hM5_cov
  let R5_used : Finset (Finset V) := Finset.univ.biUnion (fun i => M5_ext i \ M5_init i)
  have hR5_sub : R5_used ⊆ Rabs1 := by
    intro e he
    rw [Finset.mem_biUnion] at he
    rcases he with ⟨i, _, hi⟩
    exact (hM5_sub i).2 hi
  have hR5_deg : ∀ w : V, finsetDeg R5_used w ≤ k5 := fun w =>
    finsetDeg_le_card_of_biUnion_matchings
      (fun i e1 he1 e2 he2 hne => hM5_edj.1 i e1 (Finset.mem_sdiff.mp he1).1 e2 (Finset.mem_sdiff.mp he2).1 hne)
      Finset.Subset.rfl w |> fun h => by simpa [Fintype.card_fin] using h
  -- Step 6a: Apply Lemma 10.6 to (H, Fam, Rres)
  obtain ⟨s_reg, hH'0_le, hH'0_deg⟩ := h106_n Fam huniv_Fam Rres (Or.inr (Or.inl hRres_A2))
  let H_small := H.filter (fun e => e.card ≤ p.r1)
  let H'0 : Multiset (Finset V) :=
    (H_small \ Rres).val + ∑ w : V, Multiset.replicate (s_reg w) ({w} : Finset V)
  let Mdiff_small : Finset (Finset V) := Mdiff_G \ Rres
  let H'1 : Multiset (Finset V) := H'0 - Mdiff_small.val
  -- Step 6b: Apply Lemma 8.2 to (Hreg, Rabs2, H'1, M6_init)
  let Rabs2 := Rabs1 \ R5_used
  have hRabs2_sub_G : Rabs2 ⊆ graphPart H := Finset.Subset.trans Finset.sdiff_subset hRabs1_sub_G
  have hRabs_sdiff_2 : ∀ w : V, (finsetDeg (Rabs \ Rabs2) w : ℝ) ≤ 1 + (k5 : ℝ) := by
    intro w
    have hsub : Rabs \ Rabs2 ⊆ (Rabs \ Rabs1) ∪ R5_used := by
      intro e he
      rw [Finset.mem_sdiff] at he
      by_cases h1 : e ∈ Rabs1
      · refine Finset.mem_union_right _ ?_
        by_contra hnot
        exact he.2 (Finset.mem_sdiff.mpr ⟨h1, hnot⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he.1, h1⟩)
    have h1 := le_trans (finsetDeg_mono hsub w) (finsetDeg_union_le _ _ w)
    have h2 : finsetDeg (Rabs \ Rabs1) w ≤ 1 := hRabs_sdiff_1 w
    have h3 : finsetDeg R5_used w ≤ k5 := hR5_deg w
    have h4 : finsetDeg (Rabs \ Rabs2) w ≤ 1 + k5 := by omega
    exact_mod_cast h4
  have hRabs2_abs_H : IsAbsorber (p.ρ1 / 2) (5 * p.γ1) p.ξ p.ε1 H.val Fam Rabs2 := by
    refine isAbsorber_sdiff_of_deg_le hRabs_abs
      (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset) hRabs_sdiff_2 ?_
    rw [hcard]
    nlinarith only [hξ_γ1, hk5_le, hn_γ1, hγ1, hnR1]
  let Hreg := regularisedHypergraph H
  have hHreg_lin : IsLinearMultiHypergraph Hreg := isLinearMultiHypergraph_regularised hlin
  have hRabs2_abs_reg : IsAbsorber (p.ρ1 / 2) (5 * p.γ1) p.ξ p.ε1 Hreg Fam Rabs2 :=
    isAbsorber_of_eq_graphPart (by rw [multiGraphPart_val, multiGraphPart_regularised]) hRabs2_abs_H
  let e6 := Cmain.equivFin
  let M6_init : Fin D → Finset (Finset V) := fun i =>
    colourClass S0 φ (e6.symm (Fin.cast hCmain_card.symm i)).1
  have hM6_init_match : ∀ i : Fin D, IsMatching (M6_init i) := fun i => colourClass_isMatching hprop _
  have hM6_sum_le : (∑ i : Fin D, (M6_init i).val) + H'1 + Rabs2.val ≤ Hreg := by
    rw [Multiset.le_iff_count]
    intro e
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_sum']
    by_cases h2 : 2 ≤ e.card
    · -- Edge of size ≥ 2: at most one of (M6_init, H'1, Rabs2) can contain e
      have hcount_M6 : ∑ i : Fin D, Multiset.count e (M6_init i).val ≤ if e ∈ S0 then 1 else 0 := by
        by_cases heS : e ∈ S0
        · rw [if_pos heS]
          have hdisj6 : ∀ i j : Fin D, i ≠ j → Disjoint (M6_init i) (M6_init j) := by
            intro i j hij
            rw [Finset.disjoint_left]; intro f hfi hfj
            rw [mem_colourClass_iff] at hfi hfj
            have hceq := hfi.2.symm.trans hfj.2
            have hcast := e6.symm.injective (Subtype.ext hceq)
            exact hij (Fin.ext (by simpa using congrArg Fin.val hcast))
          have hedj := isEdgeDisjointMatchings_of_finset hM6_init_match
            (fun i => colourClass_subset S0 φ _) hdisj6
          have := Multiset.le_iff_count.mp hedj.2 e
          rw [Multiset.count_sum'] at this
          exact le_trans this (Multiset.nodup_iff_count_le_one.mp S0.nodup e)
        · rw [if_neg heS]
          exact le_of_eq (Finset.sum_eq_zero (fun i _ => Multiset.count_eq_zero.mpr
            (fun hm => heS (colourClass_subset S0 φ _ hm))))
      have hcount_H'1 : Multiset.count e H'1 ≤ if e ∈ H_small \ Rres then 1 else 0 := by
        have hle0 : Multiset.count e H'1 ≤ Multiset.count e H'0 := Multiset.count_le_of_le e (Multiset.sub_le_self H'0 Mdiff_small.val)
        have hsing0 : Multiset.count e (∑ w : V, Multiset.replicate (s_reg w) ({w} : Finset V)) = 0 := by
          rw [Multiset.count_sum']
          refine Finset.sum_eq_zero (fun w _ => ?_)
          rw [Multiset.count_replicate]
          have hne : ({w} : Finset V) ≠ e := by intro h; subst h; simp at h2
          simp [hne]
        have hH'0_c : Multiset.count e H'0 = Multiset.count e (H_small \ Rres).val := by
          simp [H'0, Multiset.count_add, hsing0]
        rw [hH'0_c] at hle0
        by_cases hm : e ∈ H_small \ Rres
        · rw [if_pos hm]; exact le_trans hle0 (by rw [Multiset.count_eq_one_of_mem (H_small \ Rres).nodup hm])
        · rw [if_neg hm]; exact le_trans hle0 (by rw [Multiset.count_eq_zero.mpr hm])
      have hcount_R2 : Multiset.count e Rabs2.val ≤ if e ∈ Rres then 1 else 0 := by
        by_cases hm : e ∈ Rres
        · rw [if_pos hm]; exact Multiset.nodup_iff_count_le_one.mp Rabs2.nodup e
        · rw [if_neg hm]
          have hnot : e ∉ Rabs2 := fun h => hm (by
            rw [hRres_eq]; exact Finset.mem_union_left _ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1)
          rw [Multiset.count_eq_zero.mpr hnot]
      -- S0, H_small \ Rres, and Rres are pairwise disjoint subsets of H
      by_cases heS : e ∈ S0
      · have hnotH : e ∉ H_small \ Rres := fun h => by
          have h1 := (Finset.mem_filter.mp heS).2
          have h2' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
          omega
        have hnotR : e ∉ Rres := fun h =>
          Finset.disjoint_left.mp hS0_disj_G heS (hRres_sub_G h)
        rw [if_pos heS] at hcount_M6; rw [if_neg hnotH] at hcount_H'1; rw [if_neg hnotR] at hcount_R2
        have heH : e ∈ H := (Finset.mem_filter.mp heS).1
        have hreg : 1 ≤ Multiset.count e Hreg := by
          unfold Hreg regularisedHypergraph
          rw [Multiset.count_add, Multiset.count_eq_one_of_mem H.nodup heH]; omega
        omega
      · by_cases heR : e ∈ Rres
        · have hnotH : e ∉ H_small \ Rres := fun h => (Finset.mem_sdiff.mp h).2 heR
          rw [if_neg heS] at hcount_M6; rw [if_neg hnotH] at hcount_H'1; rw [if_pos heR] at hcount_R2
          have heH : e ∈ H := (Finset.mem_filter.mp (hRres_sub_G heR)).1
          have hreg : 1 ≤ Multiset.count e Hreg := by
            unfold Hreg regularisedHypergraph
            rw [Multiset.count_add, Multiset.count_eq_one_of_mem H.nodup heH]; omega
          omega
        · rw [if_neg heS] at hcount_M6; rw [if_neg heR] at hcount_R2
          by_cases heHs : e ∈ H_small \ Rres
          · rw [if_pos heHs] at hcount_H'1
            have heH : e ∈ H := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heHs).1).1
            have hreg : 1 ≤ Multiset.count e Hreg := by
              unfold Hreg regularisedHypergraph
              rw [Multiset.count_add, Multiset.count_eq_one_of_mem H.nodup heH]; omega
            omega
          · rw [if_neg heHs] at hcount_H'1; omega
    · -- Edge of size < 2: cannot be in M6_init or Rabs2, and H'1 ≤ H'0 ≤ Hreg
      have h0M : ∑ i : Fin D, Multiset.count e (M6_init i).val = 0 :=
        Finset.sum_eq_zero (fun i _ => Multiset.count_eq_zero.mpr (fun hm =>
          h2 (hge2 e (Finset.mem_filter.mp (colourClass_subset S0 φ _ hm)).1)))
      have h0R : Multiset.count e Rabs2.val = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => h2 (by rw [(Finset.mem_filter.mp (hRabs2_sub_G hm)).2]))
      rw [h0M, h0R, zero_add, add_zero]
      exact le_trans (Multiset.count_le_of_le e (Multiset.sub_le_self H'0 Mdiff_small.val)) (Multiset.le_iff_count.mp hH'0_le e)
  have hH'1_card : ∀ e ∈ H'1, e.card ≤ p.r1 := by
    intro e he
    have he0 : e ∈ H'0 := Multiset.mem_of_le (Multiset.sub_le_self H'0 Mdiff_small.val) he
    rcases Multiset.mem_add.mp he0 with he1 | he2
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp he1).1).2
    · rw [Multiset.mem_sum] at he2
      rcases he2 with ⟨w, _, hw⟩
      rw [Multiset.eq_of_mem_replicate hw]; simp; omega
  have hH'1_deg : ∀ w : V, |(multiDeg H'1 w : ℝ) - (D : ℝ)| ≤ (4 * p.β) * (D : ℝ) := by
    intro w
    have h0 := hH'0_deg w
    have hsub_deg : multiDeg H'0 w - 1 ≤ multiDeg H'1 w ∧ multiDeg H'1 w ≤ multiDeg H'0 w := by
      constructor
      · have hle : H'0 ≤ H'1 + Mdiff_small.val := Multiset.le_sub_add
        have hdeg := multiDeg_le_of_le hle w
        have hadd : multiDeg (H'1 + Mdiff_small.val) w = multiDeg H'1 w + finsetDeg Mdiff_small w := by
          unfold multiDeg finsetDeg; rw [Multiset.filter_add, Multiset.card_add]; rfl
        have hm1 : finsetDeg Mdiff_small w ≤ 1 :=
          le_trans (finsetDeg_mono Finset.sdiff_subset w) (finsetDeg_le_one_of_matching hMdiff_G_match w)
        omega
      · exact multiDeg_le_of_le (Multiset.sub_le_self H'0 Mdiff_small.val) w
    have hdiff_R : |(multiDeg H'1 w : ℝ) - (multiDeg H'0 w : ℝ)| ≤ 1 := by
      rw [abs_le]
      have h1 : (multiDeg H'0 w : ℝ) - 1 ≤ (multiDeg H'1 w : ℝ) := by
        have hcast : (multiDeg H'0 w : ℝ) ≤ (multiDeg H'1 w : ℝ) + 1 := by
          exact_mod_cast (show multiDeg H'0 w ≤ multiDeg H'1 w + 1 by omega)
        linarith
      have h2 : (multiDeg H'1 w : ℝ) ≤ (multiDeg H'0 w : ℝ) := by exact_mod_cast hsub_deg.2
      constructor <;> linarith
    have hD_diff : |(1 - p.ρ1) * ((n : ℝ) - 1) - (D : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hbound : 1 + (1 - p.ρ1) * p.β * (n : ℝ) + 1 ≤ (4 * p.β) * (D : ℝ) := by
      nlinarith only [hD_half, hρ1, hβ, hn_β]
    rw [abs_le] at hdiff_R h0 hD_diff ⊢
    constructor <;> linarith only [hdiff_R.1, hdiff_R.2, h0.1, h0.2, hD_diff.1, hD_diff.2, hbound]
  have hM6_verts : ∀ i : Fin D, ((vertsOf (M6_init i)).card : ℝ) ≤ (4 * p.β) * (D : ℝ) := by
    intro i
    let c := (e6.symm (Fin.cast hCmain_card.symm i)).1
    have hc_main : c ∈ Cmain := (e6.symm (Fin.cast hCmain_card.symm i)).2
    have hnot_123 : c ∉ Cmed ∪ Cdiff ∪ Chuge :=
      fun h => Finset.disjoint_left.mp hdisj_123m h hc_main
    have hnot_med : c ∉ Cmed := fun h => hnot_123 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hnot_huge : ¬ HasHugeInClass p n S0 φ c := by
      intro hh
      rcases hHuge_in c hh with h1 | h2 | h3
      · exact hnot_123 (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
      · exact hnot_123 (Finset.mem_union_left _ (Finset.mem_union_right _ h2))
      · exact hnot_123 (Finset.mem_union_right _ h3)
    have hcov := hnonmed_cov c hnot_med hnot_huge
    rw [vertsOf_colourClass_eq_cover]
    nlinarith only [hcov, hD_half, hβ]
  have hM6_inter : ∀ e ∈ H'1,
      ((Finset.univ.filter (fun i : Fin D => (e ∩ vertsOf (M6_init i)).Nonempty)).card : ℝ) ≤
        (4 * p.β) * (D : ℝ) := by
    intro e he
    -- Every edge f ∈ M6_init i has r0 < f.card (since c ∈ Cmain is disjoint from Cmed)
    have hM6_gt_r0 : ∀ i : Fin D, ∀ f ∈ M6_init i, p.r0 < f.card := by
      intro i f hf
      rw [mem_colourClass_iff] at hf
      have hfS := hf.1
      have hnot_med : (e6.symm (Fin.cast hCmain_card.symm i)).1 ∉ Cmed := fun h =>
        Finset.disjoint_left.mp hdisj_123m (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          (e6.symm (Fin.cast hCmain_card.symm i)).2
      by_contra hle
      push_neg at hle
      have hisMed : IsMed p f := ⟨(Finset.mem_filter.mp hfS).2, hle⟩
      have hcm := hCmed_med ⟨f, hfS⟩ hisMed
      rw [hf.2] at hcm
      exact hnot_med hcm
    -- Map each i with (e ∩ vertsOf (M6_init i)).Nonempty to an edge f ∈ H with r0 < f.card ∧ (e ∩ f).Nonempty
    have hex : ∀ i ∈ Finset.univ.filter (fun i : Fin D => (e ∩ vertsOf (M6_init i)).Nonempty),
        ∃ f ∈ H.filter (fun f => p.r0 < f.card ∧ (e ∩ f).Nonempty), f ∈ M6_init i := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rcases hi.2 with ⟨w, hw⟩
      rw [Finset.mem_inter] at hw
      unfold vertsOf at hw
      rw [Finset.mem_biUnion] at hw
      rcases hw.2 with ⟨f, hfM, hwf⟩
      refine ⟨f, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (colourClass_subset S0 φ _ hfM)).1,
        hM6_gt_r0 i f hfM, ⟨w, Finset.mem_inter.mpr ⟨hw.1, hwf⟩⟩⟩, hfM⟩
    have hcard_le : (Finset.univ.filter (fun i : Fin D => (e ∩ vertsOf (M6_init i)).Nonempty)).card ≤
        (H.filter (fun f => p.r0 < f.card ∧ (e ∩ f).Nonempty)).card := by
      refine Finset.card_le_card_of_injOn
        (fun i => if hi : i ∈ Finset.univ.filter (fun i : Fin D => (e ∩ vertsOf (M6_init i)).Nonempty)
          then Classical.choose (hex i hi) else ∅) ?_ ?_
      · intro i hi
        dsimp only; rw [dif_pos hi]
        exact (Classical.choose_spec (hex i hi)).1
      · intro i1 hi1 i2 hi2 heq
        dsimp only at heq
        rw [Finset.mem_coe] at hi1 hi2
        rw [dif_pos hi1, dif_pos hi2] at heq
        have hf1 : Classical.choose (hex i1 hi1) ∈ M6_init i1 := (Classical.choose_spec (hex i1 hi1)).2
        have hf2 : Classical.choose (hex i2 hi2) ∈ M6_init i2 := (Classical.choose_spec (hex i2 hi2)).2
        rw [← heq] at hf2
        rw [mem_colourClass_iff] at hf1 hf2
        have hceq := hf1.2.symm.trans hf2.2
        have hcast := e6.symm.injective (Subtype.ext hceq)
        exact Fin.ext (by simpa using congrArg Fin.val hcast)
    have he0 : e ∈ H'0 := Multiset.mem_of_le (Multiset.sub_le_self H'0 Mdiff_small.val) he
    rcases Multiset.mem_add.mp he0 with he1 | he2
    · have heH : e ∈ H := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he1).1).1
      have hec : e.card ≤ p.r1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he1).1).2
      have hc12 := hClaim1_2 e heH hec
      have hcast : ((Finset.univ.filter (fun i : Fin D => (e ∩ vertsOf (M6_init i)).Nonempty)).card : ℝ) ≤
          2 * (p.r1 : ℝ) * (n : ℝ) / (p.r0 : ℝ) :=
        le_trans (by exact_mod_cast hcard_le) hc12
      have hdiv : 2 * (p.r1 : ℝ) * (n : ℝ) / (p.r0 : ℝ) ≤ p.β * (n : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast (show 0 < p.r0 by omega))]
        nlinarith only [hr0_r1, hnR1]
      nlinarith only [hcast, hdiv, hD_half, hβ]
    · rw [Multiset.mem_sum] at he2
      rcases he2 with ⟨w, _, hw⟩
      rw [Multiset.eq_of_mem_replicate hw] at hcard_le ⊢
      have hsub : H.filter (fun f => p.r0 < f.card ∧ (({w} : Finset V) ∩ f).Nonempty) ⊆
          H.filter (fun f => p.r0 < f.card ∧ w ∈ f) := by
        intro f hf
        rw [Finset.mem_filter] at hf ⊢
        refine ⟨hf.1, hf.2.1, ?_⟩
        rcases hf.2.2 with ⟨u, hu⟩
        rw [Finset.mem_inter, Finset.mem_singleton] at hu
        exact hu.1 ▸ hu.2
      have hinc := card_large_incident_le hlin hcard hr0_pos w
      have hcast : ((Finset.univ.filter (fun i : Fin D => (({w} : Finset V) ∩ vertsOf (M6_init i)).Nonempty)).card : ℝ) ≤
          (n : ℝ) / (p.r0 : ℝ) :=
        le_trans (by exact_mod_cast le_trans hcard_le (Finset.card_le_card hsub)) hinc
      have hdiv : (n : ℝ) / (p.r0 : ℝ) ≤ p.β * (n : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast (show 0 < p.r0 by omega))]
        have hr1R : (2 : ℝ) ≤ (p.r1 : ℝ) := by exact_mod_cast hr1
        nlinarith only [hr0_r1, hr1R, hnR1]
      nlinarith only [hcast, hdiv, hD_half, hβ]
  have hS2_size : (1 - 2 * p.ε1) * (n : ℝ) < (U.card : ℝ) →
      (D : ℝ) + (5 * p.γ1) * (n : ℝ) ≤ (S2.card : ℝ) := by
    intro hU2
    rw [hS2_card]
    have hcast : ((U.card - n1 - n3 : ℕ) : ℝ) = (U.card : ℝ) - (n1 : ℝ) - (n3 : ℝ) := by
      have : n1 + n3 ≤ U.card := hsum13_le
      have h1 : U.card - n1 - n3 + n1 + n3 = U.card := by omega
      have h2 : ((U.card - n1 - n3 : ℕ) : ℝ) + (n1 : ℝ) + (n3 : ℝ) = (U.card : ℝ) := by exact_mod_cast h1
      linarith
    rw [hcast]
    have hρ1n : 10 ≤ p.ρ1 * (n : ℝ) := by nlinarith only [hn_γ1, hγ1_le_sqrt, hsqrtγ1_ρ1, hnR100]
    nlinarith only [hU2, hn1_le, hn3_le, hD_le, hε1_ρ1, hsqrtγ1_ρ1, hγ1_le_sqrt, hρ1, hρ1_q, hnR100, hρ1n]
  have hU_reg_eq : highDegVerts (multiGraphPart Hreg) p.ε1 n = U := by
    change highDegVerts (multiGraphPart (regularisedHypergraph H)) p.ε1 n = highDegVerts (graphPart H) p.ε1 n
    rw [multiGraphPart_regularised]
  have hRabs2_sub_Greg : Rabs2 ⊆ multiGraphPart Hreg := by
    rw [multiGraphPart_regularised]; exact hRabs2_sub_G
  obtain ⟨M6_ext, hM6_edj, hM6_sub, hM6_diff_le, hM6_bounds, hM6_cov⟩ :=
    h82_n D hn_D23 hD_le_n Hreg hHreg_lin S2 (hU_reg_eq ▸ hS2_U) (hU_reg_eq ▸ hS2_size)
      Rabs2 hRabs2_sub_Greg ⟨Fam, hU_reg_eq ▸ hU_Fam, huniv_Fam, hRabs2_abs_reg⟩
      H'1 hH'1_card hH'1_deg M6_init hM6_init_match hM6_sum_le hM6_verts hM6_inter
  have hM6_npc : NearlyPerfectCoverage U S2 M6_ext := by
    rw [hU_reg_eq] at hM6_cov
    by_cases hle : (U.card : ℝ) ≤ (1 - 2 * p.ε1) * (n : ℝ)
    · rw [if_pos hle] at hM6_cov; exact perfectCoverage_imp_nearly hM6_cov
    · rw [if_neg hle] at hM6_cov; exact hM6_cov
  let R6_used : Finset (Finset V) := Rabs2.filter (fun e => ∃ i : Fin D, e ∈ M6_ext i)
  have hR6_deg : ∀ w : V, (finsetDeg R6_used w : ℝ) ≤ (5 * p.γ1) * (D : ℝ) := by
    intro w
    have h1 := (hM6_bounds w).1
    have heq : R6_used.filter (fun e => w ∈ e) =
        (Rabs2.filter (fun e => w ∈ e)).filter (fun e => ∃ i : Fin D, e ∈ M6_ext i) := by
      ext e; simp only [R6_used, Finset.mem_filter]; tauto
    simpa [finsetDeg, heq] using h1
  -- Step 7: Cover Hrem using Cbuff via h8.lemma83
  let Rabs3 := Rabs2 \ R6_used
  have hRabs3_sub_G : Rabs3 ⊆ graphPart H := Finset.Subset.trans Finset.sdiff_subset hRabs2_sub_G
  have hRabs_sdiff_3 : ∀ w : V, (finsetDeg (Rabs \ Rabs3) w : ℝ) ≤ 1 + (k5 : ℝ) + (5 * p.γ1) * (D : ℝ) := by
    intro w
    have hsub : Rabs \ Rabs3 ⊆ (Rabs \ Rabs2) ∪ R6_used := by
      intro e he
      rw [Finset.mem_sdiff] at he
      by_cases h2 : e ∈ Rabs2
      · refine Finset.mem_union_right _ ?_
        by_contra hnot
        exact he.2 (Finset.mem_sdiff.mpr ⟨h2, hnot⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he.1, h2⟩)
    have h1 : (finsetDeg (Rabs \ Rabs3) w : ℝ) ≤
        (finsetDeg (Rabs \ Rabs2) w : ℝ) + (finsetDeg R6_used w : ℝ) := by
      exact_mod_cast le_trans (finsetDeg_mono hsub w) (finsetDeg_union_le _ _ w)
    linarith [hRabs_sdiff_2 w, hR6_deg w]
  have hRabs3_abs : IsAbsorber (p.ρ1 / 2) (10 * (10 * Real.sqrt p.γ1)) p.ξ p.ε1 H.val
      ({Finset.univ, U} : Finset (Finset V)) Rabs3 := by
    have h1 : IsAbsorber (p.ρ1 / 2) (10 * (10 * Real.sqrt p.γ1)) p.ξ p.ε1 H.val Fam Rabs3 := by
      refine isAbsorber_sdiff_of_deg_le hRabs_abs
        (Finset.Subset.trans Finset.sdiff_subset (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset))
        hRabs_sdiff_3 ?_
      rw [hcard]
      nlinarith only [hξ_γ1, hk5_le, hD_le_n, hn_γ1, hγ1, hγ1_le_sqrt, hnR1]
    exact isAbsorber_mono_fam h1 (by
      intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact huniv_Fam
      · exact hU_Fam)
  let Hrem : Finset (Finset V) :=
    ((H_small \ Rres) \ Mdiff_small) \ Finset.univ.biUnion (fun i : Fin D => M6_ext i \ M6_init i)
  have hHrem_sub_H : Hrem ⊆ H :=
    Finset.Subset.trans Finset.sdiff_subset (Finset.Subset.trans Finset.sdiff_subset
      (Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ _)))
  have hHrem_disj_R3 : Disjoint Hrem Rabs3 := by
    rw [Finset.disjoint_left]
    intro e he hr
    have hnotR : e ∉ Rres := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).1).2
    have hrR : e ∈ Rres := by
      rw [hRres_eq]
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).1).1
    exact hnotR hrR
  have hHrem_le_rem : Hrem.val ≤ H'1 - ∑ i : Fin D, (M6_ext i \ M6_init i).val := by
    rw [Multiset.le_iff_count]
    intro e
    by_cases he : e ∈ Hrem
    · rw [Multiset.count_eq_one_of_mem Hrem.nodup he]
      have h1 := Finset.mem_sdiff.mp he
      have h2 := Finset.mem_sdiff.mp h1.1
      have hnot_M6 : Multiset.count e (∑ i : Fin D, (M6_ext i \ M6_init i).val) = 0 := by
        rw [Multiset.count_sum']
        refine Finset.sum_eq_zero (fun i _ => Multiset.count_eq_zero.mpr (fun hm =>
          h1.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩)))
      have hH'1_ge : 1 ≤ Multiset.count e H'1 := by
        have hH'0_ge : 1 ≤ Multiset.count e H'0 := by
          unfold H'0
          rw [Multiset.count_add, Multiset.count_eq_one_of_mem (H_small \ Rres).nodup h2.1]; omega
        have hnot_Md : Multiset.count e Mdiff_small.val = 0 := Multiset.count_eq_zero.mpr h2.2
        exact multiset_sub_count_ge_of_not_mem hH'0_ge hnot_Md
      exact multiset_sub_count_ge_of_not_mem hH'1_ge hnot_M6
    · rw [Multiset.count_eq_zero.mpr he]; exact Nat.zero_le _
  have hHrem_deg : ∀ w : V, (finsetDeg Hrem w : ℝ) ≤ (10 * Real.sqrt p.γ1) ^ 2 * (D : ℝ) / 20 := by
    intro w
    have h1 : finsetDeg Hrem w ≤ multiDeg (H'1 - ∑ i : Fin D, (M6_ext i \ M6_init i).val) w :=
      multiDeg_le_of_le hHrem_le_rem w
    have h2 : (finsetDeg Hrem w : ℝ) ≤ (5 * p.γ1) * (D : ℝ) :=
      le_trans (by exact_mod_cast h1) (hM6_bounds w).2
    have hsq : (10 * Real.sqrt p.γ1) ^ 2 / 20 = 5 * p.γ1 := by
      rw [mul_pow, Real.sq_sqrt hγ1.le]; ring
    linarith [show (10 * Real.sqrt p.γ1) ^ 2 * (D : ℝ) / 20 = 5 * p.γ1 * (D : ℝ) by
      rw [mul_pow, Real.sq_sqrt hγ1.le]; ring]
  have hHrem_card : ∀ e ∈ Hrem, e.card ≤ p.r1 := fun e he =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).1).1).2
  have hD'_lo : (10 * Real.sqrt p.γ1) * (D : ℝ) / 2 ≤ (D' : ℝ) := by
    have h1 : 10 ≤ 10 * Real.sqrt p.γ1 * (D : ℝ) := by
      nlinarith only [hn_γ1, hγ1_le_sqrt, hD_half, hγ1]
    linarith
  have hS3_size : (1 - 10 * p.ε1) * (n : ℝ) < (U.card : ℝ) →
      (10 * Real.sqrt p.γ1 + p.ε1) * (n : ℝ) < (S3.card : ℝ) := by
    intro _
    rw [hS3_card]
    have h1 := Nat.le_ceil ((10 * Real.sqrt p.γ1 + p.ε1) * (n : ℝ))
    have hcast : (n3 : ℝ) = (Nat.ceil ((10 * Real.sqrt p.γ1 + p.ε1) * (n : ℝ)) : ℝ) + 1 := by simp [n3]
    linarith
  obtain ⟨M7_ext, hM7_edj, hM7_sub, hM7_cover, hM7_cov⟩ :=
    h83_n D hn_D23 hD_le_n D' hD'_lo hD'_le
      (fun _ => ∅)
      ⟨fun _ e he => absurd he (Finset.not_mem_empty _), by simp⟩
      (fun _ => by unfold vertsOf; simp; positivity)
      Rabs3 hRabs3_sub_G (by rw [Finset.disjoint_right]; intro e he; simp at he) hRabs3_abs
      Hrem hHrem_sub_H hHrem_disj_R3 (by rw [Finset.disjoint_right]; intro e he; simp at he) hHrem_deg hHrem_card
      (fun _ _ => by simp [vertsOf]; positivity)
      S3 hS3_U hS3_size
  have hM7_npc : NearlyPerfectCoverage U S3 M7_ext := by
    change (if (U.card : ℝ) ≤ (1 - 10 * p.ε1) * (n : ℝ) then PerfectCoverage U M7_ext
      else NearlyPerfectCoverage U S3 M7_ext) at hM7_cov
    by_cases hle : (U.card : ℝ) ≤ (1 - 10 * p.ε1) * (n : ℝ)
    · rw [if_pos hle] at hM7_cov; exact perfectCoverage_imp_nearly hM7_cov
    · rw [if_neg hle] at hM7_cov; exact hM7_cov
  -- Assemble Mprev on Cprev := Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff and Rfinal
  let Cprev := Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff
  let e7 := Cbuff.equivFin
  let M6_real : Fin D → Finset (Finset V) := fun i => (M6_ext i).filter (fun e => 2 ≤ e.card)
  let Mprev : Fin n → Finset (Finset V) := fun c =>
    if hc5 : c ∈ C5 then M5_ext (e5 ⟨c, hc5⟩)
    else if hc_diff : c ∈ Cdiff then Mdiff_fn c
    else if hc6 : c ∈ Cmain then M6_real (Fin.cast hCmain_card (e6 ⟨c, hc6⟩))
    else if hc7 : c ∈ Cbuff then M7_ext (Fin.cast hCbuff_card (e7 ⟨c, hc7⟩))
    else ∅
  let Rfinal : Finset (Finset V) := Rres \ Cprev.biUnion Mprev
  -- Basic disjointness of C5, Cdiff, Cmain, Cbuff
  have hC5_Cdiff : Disjoint C5 Cdiff :=
    Finset.disjoint_union_left.mpr ⟨hdisj_md, (Disjoint.mono_left Finset.subset_union_right hdisj_mdh).symm⟩
  have hC5_Cmain : Disjoint C5 Cmain :=
    Disjoint.mono_left (by intro x hx; rcases Finset.mem_union.mp hx with h | h
                           · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
                           · exact Finset.mem_union_right _ h) hdisj_123m
  have hCdiff_Cmain : Disjoint Cdiff Cmain :=
    Disjoint.mono_left (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) hdisj_123m
  have hC5_Cbuff : Disjoint C5 Cbuff :=
    Disjoint.mono_left (by intro x hx; rcases Finset.mem_union.mp hx with h | h
                           · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
                           · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)) hdisj_123mb
  have hCdiff_Cbuff : Disjoint Cdiff Cbuff :=
    Disjoint.mono_left (Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
      Finset.subset_union_left) hdisj_123mb
  have hCmain_Cbuff : Disjoint Cmain Cbuff := Disjoint.mono_left Finset.subset_union_right hdisj_123mb
  -- Pairwise disjointness and subset H of M5_ext, M6_real, M7_ext
  have hM5_dh := disjoint_of_sum_le_finset hM5_edj.2
  have hM7_dh := disjoint_of_sum_le_finset hM7_edj.2
  have hM6_real_sub : ∀ i : Fin D, M6_real i ⊆ H := fun i =>
    filter_ge2_le_H (le_trans (Finset.single_le_sum (f := fun j => (M6_ext j).val) (fun _ _ => Multiset.zero_le _) (Finset.mem_univ i)) hM6_edj.2)
  have hM6_real_disj : ∀ i j : Fin D, i ≠ j → Disjoint (M6_real i) (M6_real j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    have h2 : 2 ≤ e.card := (Finset.mem_filter.mp hei).2
    have hle := Multiset.le_iff_count.mp hM6_edj.2 e
    rw [Multiset.count_sum'] at hle
    have hreg1 : Multiset.count e Hreg ≤ 1 := by
      unfold Hreg regularisedHypergraph
      rw [Multiset.count_add, Multiset.count_sum']
      have h0 : ∑ w : V, Multiset.count e (Multiset.replicate (Fintype.card V - 3 - finsetDeg H w) ({w} : Finset V)) = 0 :=
        Finset.sum_eq_zero (fun w _ => by
          rw [Multiset.count_replicate]
          have hne : ({w} : Finset V) ≠ e := by intro h; subst h; simp at h2
          simp [hne])
      rw [h0, add_zero]
      exact Multiset.nodup_iff_count_le_one.mp H.nodup e
    have hge2' : 2 ≤ ∑ k : Fin D, Multiset.count e (M6_ext k).val := by
      calc 2 = Multiset.count e (M6_ext i).val + Multiset.count e (M6_ext j).val := by
              rw [Multiset.count_eq_one_of_mem (M6_ext i).nodup (Finset.mem_filter.mp hei).1,
                  Multiset.count_eq_one_of_mem (M6_ext j).nodup (Finset.mem_filter.mp hej).1]
        _ = ∑ k ∈ ({i, j} : Finset (Fin D)), Multiset.count e (M6_ext k).val := by rw [Finset.sum_pair hij]
        _ ≤ ∑ k : Fin D, Multiset.count e (M6_ext k).val :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    omega
  -- Helper: evaluate Mprev on each piece
  have hMprev_5 : ∀ c (hc : c ∈ C5), Mprev c = M5_ext (e5 ⟨c, hc⟩) := fun c hc => dif_pos hc
  have hMprev_d : ∀ c (hc : c ∈ Cdiff), Mprev c = Mdiff_fn c := fun c hc => by
    have h1 : c ∉ C5 := fun h => Finset.disjoint_left.mp hC5_Cdiff h hc
    simp only [Mprev, dif_neg h1, dif_pos hc]
  have hMprev_6 : ∀ c (hc : c ∈ Cmain), Mprev c = M6_real (Fin.cast hCmain_card (e6 ⟨c, hc⟩)) := fun c hc => by
    have h1 : c ∉ C5 := fun h => Finset.disjoint_left.mp hC5_Cmain h hc
    have h2 : c ∉ Cdiff := fun h => Finset.disjoint_left.mp hCdiff_Cmain h hc
    simp only [Mprev, dif_neg h1, dif_neg h2, dif_pos hc]
  have hMprev_7 : ∀ c (hc : c ∈ Cbuff), Mprev c = M7_ext (Fin.cast hCbuff_card (e7 ⟨c, hc⟩)) := fun c hc => by
    have h1 : c ∉ C5 := fun h => Finset.disjoint_left.mp hC5_Cbuff h hc
    have h2 : c ∉ Cdiff := fun h => Finset.disjoint_left.mp hCdiff_Cbuff h hc
    have h3 : c ∉ Cmain := fun h => Finset.disjoint_left.mp hCmain_Cbuff h hc
    simp only [Mprev, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos hc]
  -- Helper: where edges of each step live (for cross-step disjointness)
  have hM6_real_in : ∀ i : Fin D, M6_real i ⊆ M6_init i ∪ ((H_small \ Rres) \ Mdiff_small) ∪ Rabs2 := by
    intro i e he
    by_cases hm : e ∈ M6_init i
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hm)
    · have hdiff : e ∈ M6_ext i \ M6_init i := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he).1, hm⟩
      have hle := Multiset.le_iff_count.mp hM6_diff_le e
      have hge1 : 1 ≤ Multiset.count e (∑ j : Fin D, (M6_ext j \ M6_init j).val) := by
        rw [Multiset.count_sum']
        calc 1 = Multiset.count e (M6_ext i \ M6_init i).val :=
              (Multiset.count_eq_one_of_mem (M6_ext i \ M6_init i).nodup hdiff).symm
          _ ≤ _ := Finset.single_le_sum (f := fun j => Multiset.count e (M6_ext j \ M6_init j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hmem : e ∈ H'1 + Rabs2.val := Multiset.count_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (le_trans hge1 hle))
      rcases Multiset.mem_add.mp hmem with hH1 | hR2
      · have hnotMd : e ∉ Mdiff_small := by
          intro hmd
          have h2 : 2 ≤ e.card := (Finset.mem_filter.mp he).2
          have hH'0_le1 : Multiset.count e H'0 ≤ 1 := by
            unfold H'0
            rw [Multiset.count_add, Multiset.count_sum']
            have h0 : ∑ w : V, Multiset.count e (Multiset.replicate (s_reg w) ({w} : Finset V)) = 0 :=
              Finset.sum_eq_zero (fun w _ => by
                rw [Multiset.count_replicate]
                have hne : ({w} : Finset V) ≠ e := by intro h; subst h; simp at h2
                simp [hne])
            rw [h0, add_zero]
            exact Multiset.nodup_iff_count_le_one.mp (H_small \ Rres).nodup e
          have hMd1 : Multiset.count e Mdiff_small.val = 1 :=
            Multiset.count_eq_one_of_mem Mdiff_small.nodup hmd
          have h0 : Multiset.count e H'1 = 0 := by rw [Multiset.count_sub, hMd1]; omega
          exact (Multiset.count_pos.mpr hH1).ne' h0
        have he0 : e ∈ H'0 := Multiset.mem_of_le (Multiset.sub_le_self H'0 Mdiff_small.val) hH1
        rcases Multiset.mem_add.mp he0 with heHs | heSing
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨heHs, hnotMd⟩))
        · rw [Multiset.mem_sum] at heSing
          rcases heSing with ⟨w, _, hw⟩
          have heq := Multiset.eq_of_mem_replicate hw
          have h2 := (Finset.mem_filter.mp he).2
          rw [heq] at h2; simp at h2
      · exact Finset.mem_union_right _ hR2
  -- Prove cross-step disjointness cleanly!
  have hMprev_disj : ∀ c1 ∈ Cprev, ∀ c2 ∈ Cprev, c1 ≠ c2 → Disjoint (Mprev c1) (Mprev c2) := by
    have hcases : ∀ c ∈ Cprev, c ∈ C5 ∨ c ∈ Cdiff ∨ c ∈ Cmain ∨ c ∈ Cbuff := by
      intro c hc
      simp only [Cprev, C5, Finset.mem_union] at hc ⊢
      rcases hc with ((((h | h) | h) | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    -- Pairwise helper: if e ∈ M5_ext i, then e ∈ M5_init i ∪ R5_used
    have h5_in : ∀ i, M5_ext i ⊆ M5_init i ∪ R5_used := fun i e he => by
      by_cases hm : e ∈ M5_init i
      · exact Finset.mem_union_left _ hm
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨he, hm⟩⟩)
    -- If e ∈ Mdiff_fn c, then e ∈ colourClass S0 φ c ∪ Mdiff_G
    have hd_in : ∀ c (hc : c ∈ Cdiff), Mdiff_fn c ⊆ colourClass S0 φ c ∪ Mdiff_G := fun c hc e he => by
      have hp := hMdiff_props c hc
      by_cases hm : e ∈ colourClass S0 φ c
      · exact Finset.mem_union_left _ hm
      · rw [← hp.2.2.2.1]; exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, hm⟩)
    -- If e ∈ M7_ext i, then e ∈ Hrem ∪ Rabs3
    have h7_in : ∀ i, M7_ext i ⊆ Hrem ∪ Rabs3 := fun i e he => by
      have hsub := (hM7_sub i).2
      simpa using hsub (Finset.mem_sdiff.mpr ⟨he, Finset.not_mem_empty _⟩)
    -- Disjointness between distinct pieces (symmetric helper)
    have h5_d : ∀ i, ∀ c (hc : c ∈ Cdiff), Disjoint (M5_ext i) (Mdiff_fn c) := fun i c hc => by
      rw [Finset.disjoint_left]; intro e he5 hed
      rcases Finset.mem_union.mp (h5_in i he5) with h5S | h5R
      · rcases Finset.mem_union.mp (hd_in c hc hed) with hdS | hdG
        · rw [mem_colourClass_iff] at h5S hdS
          have hceq := h5S.2.symm.trans hdS.2
          exact Finset.disjoint_left.mp hC5_Cdiff (hceq ▸ (e5.symm i).2) hc
        · exact Finset.disjoint_left.mp hS0_disj_G (colourClass_subset S0 φ _ h5S) (hMdiff_G_sub hdG)
      · rcases Finset.mem_union.mp (hd_in c hc hed) with hdS | hdG
        · exact Finset.disjoint_left.mp hS0_disj_G (colourClass_subset S0 φ _ hdS) (hRabs1_sub_G (hR5_sub h5R))
        · exact (Finset.mem_sdiff.mp (hR5_sub h5R)).2 hdG
    have h5_6 : ∀ i j, Disjoint (M5_ext i) (M6_real j) := fun i j => by
      rw [Finset.disjoint_left]; intro e he5 he6
      rcases Finset.mem_union.mp (h5_in i he5) with h5S | h5R
      · rcases Finset.mem_union.mp (hM6_real_in j he6) with h6a | h6R
        · rcases Finset.mem_union.mp h6a with h6S | h6H
          · rw [mem_colourClass_iff] at h5S h6S
            have hceq := h5S.2.symm.trans h6S.2
            exact Finset.disjoint_left.mp hC5_Cmain (hceq ▸ (e5.symm i).2) (e6.symm _).2
          · have h1 := (Finset.mem_filter.mp (colourClass_subset S0 φ _ h5S)).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h6H).1).1).2
            omega
        · exact Finset.disjoint_left.mp hS0_disj_G (colourClass_subset S0 φ _ h5S) (hRabs2_sub_G h6R)
      · rcases Finset.mem_union.mp (hM6_real_in j he6) with h6a | h6R
        · rcases Finset.mem_union.mp h6a with h6S | h6H
          · exact Finset.disjoint_left.mp hS0_disj_G (colourClass_subset S0 φ _ h6S) (hRabs1_sub_G (hR5_sub h5R))
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h6H).1).2
              (by rw [hRres_eq]; exact Finset.mem_union_left _ (Finset.mem_sdiff.mp (hR5_sub h5R)).1)
        · exact (Finset.mem_sdiff.mp h6R).2 h5R
    have h5_7 : ∀ i j, Disjoint (M5_ext i) (M7_ext j) := fun i j => by
      rw [Finset.disjoint_left]; intro e he5 he7
      rcases Finset.mem_union.mp (h5_in i he5) with h5S | h5R
      · rcases Finset.mem_union.mp (h7_in j he7) with h7H | h7R
        · have h1 := (Finset.mem_filter.mp (colourClass_subset S0 φ _ h5S)).2
          have h2 := hHrem_card e h7H
          omega
        · exact Finset.disjoint_left.mp hS0_disj_G (colourClass_subset S0 φ _ h5S) (hRabs3_sub_G h7R)
      · rcases Finset.mem_union.mp (h7_in j he7) with h7H | h7R
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h7H).1).1).2
            (by rw [hRres_eq]; exact Finset.mem_union_left _ (Finset.mem_sdiff.mp (hR5_sub h5R)).1)
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h7R).1).2 h5R
    have hd_6 : ∀ c (hc : c ∈ Cdiff), ∀ j, Disjoint (Mdiff_fn c) (M6_real j) := fun c hc j => by
      rw [Finset.disjoint_left]; intro e hed he6
      rcases Finset.mem_union.mp (hd_in c hc hed) with hdS | hdG
      · rcases Finset.mem_union.mp (hM6_real_in j he6) with h6a | h6R
        · rcases Finset.mem_union.mp h6a with h6S | h6H
          · rw [mem_colourClass_iff] at hdS h6S
            have hceq := hdS.2.symm.trans h6S.2
            exact Finset.disjoint_left.mp hCdiff_Cmain (hceq ▸ hc) (e6.symm _).2
          · have h1 := (Finset.mem_filter.mp (colourClass_subset S0 φ _ hdS)).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h6H).1).1).2
            omega
        · exact Finset.disjoint_left.mp hS0_disj_G (colourClass_subset S0 φ _ hdS) (hRabs2_sub_G h6R)
      · rcases Finset.mem_union.mp (hM6_real_in j he6) with h6a | h6R
        · rcases Finset.mem_union.mp h6a with h6S | h6H
          · exact Finset.disjoint_left.mp hS0_disj_G (colourClass_subset S0 φ _ h6S) (hMdiff_G_sub hdG)
          · have hnotR := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h6H).1).2
            exact (Finset.mem_sdiff.mp h6H).2 (Finset.mem_sdiff.mpr ⟨hdG, hnotR⟩)
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h6R).1).2 hdG
    have hd_7 : ∀ c (hc : c ∈ Cdiff), ∀ j, Disjoint (Mdiff_fn c) (M7_ext j) := fun c hc j => by
      rw [Finset.disjoint_left]; intro e hed he7
      rcases Finset.mem_union.mp (hd_in c hc hed) with hdS | hdG
      · rcases Finset.mem_union.mp (h7_in j he7) with h7H | h7R
        · have h1 := (Finset.mem_filter.mp (colourClass_subset S0 φ _ hdS)).2
          have h2 := hHrem_card e h7H; omega
        · exact Finset.disjoint_left.mp hS0_disj_G (colourClass_subset S0 φ _ hdS) (hRabs3_sub_G h7R)
      · rcases Finset.mem_union.mp (h7_in j he7) with h7H | h7R
        · have hnotR := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h7H).1).1).2
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h7H).1).2 (Finset.mem_sdiff.mpr ⟨hdG, hnotR⟩)
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h7R).1).1).2 hdG
    have h6_7 : ∀ i j, Disjoint (M6_real i) (M7_ext j) := fun i j => by
      rw [Finset.disjoint_left]; intro e he6 he7
      rcases Finset.mem_union.mp (h7_in j he7) with h7H | h7R
      · by_cases hm : e ∈ M6_init i
        · have h1 := (Finset.mem_filter.mp (colourClass_subset S0 φ _ hm)).2
          have h2 := hHrem_card e h7H; omega
        · exact (Finset.mem_sdiff.mp h7H).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he6).1, hm⟩⟩)
      · rcases Finset.mem_union.mp (hM6_real_in i he6) with h6a | h6R
        · rcases Finset.mem_union.mp h6a with h6S | h6H
          · exact Finset.disjoint_left.mp hS0_disj_G (colourClass_subset S0 φ _ h6S) (hRabs3_sub_G h7R)
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h6H).1).2
              (by
                rw [hRres_eq]
                exact Finset.mem_union_left _
                  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h7R).1).1).1)
        · exact (Finset.mem_sdiff.mp h7R).2 (Finset.mem_filter.mpr ⟨h6R, ⟨i, (Finset.mem_filter.mp he6).1⟩⟩)
    intro c1 hc1 c2 hc2 hne
    rcases hcases c1 hc1 with h1 | h1 | h1 | h1 <;> rcases hcases c2 hc2 with h2 | h2 | h2 | h2
    · rw [hMprev_5 c1 h1, hMprev_5 c2 h2]
      exact hM5_dh.2 _ _ (fun heq => hne (congrArg Subtype.val (e5.injective heq)))
    · rw [hMprev_5 c1 h1, hMprev_d c2 h2]; exact h5_d _ c2 h2
    · rw [hMprev_5 c1 h1, hMprev_6 c2 h2]; exact h5_6 _ _
    · rw [hMprev_5 c1 h1, hMprev_7 c2 h2]; exact h5_7 _ _
    · rw [hMprev_d c1 h1, hMprev_5 c2 h2]; exact (h5_d _ c1 h1).symm
    · exact absurd (Finset.card_le_one.mp hCdiff_card c1 h1 c2 h2) hne
    · rw [hMprev_d c1 h1, hMprev_6 c2 h2]; exact hd_6 c1 h1 _
    · rw [hMprev_d c1 h1, hMprev_7 c2 h2]; exact hd_7 c1 h1 _
    · rw [hMprev_6 c1 h1, hMprev_5 c2 h2]; exact (h5_6 _ _).symm
    · rw [hMprev_6 c1 h1, hMprev_d c2 h2]; exact (hd_6 c2 h2 _).symm
    · rw [hMprev_6 c1 h1, hMprev_6 c2 h2]
      exact hM6_real_disj _ _ (fun heq => hne (congrArg Subtype.val (e6.injective
        (Fin.ext (by simpa using congrArg Fin.val heq)))))
    · rw [hMprev_6 c1 h1, hMprev_7 c2 h2]; exact h6_7 _ _
    · rw [hMprev_7 c1 h1, hMprev_5 c2 h2]; exact (h5_7 _ _).symm
    · rw [hMprev_7 c1 h1, hMprev_d c2 h2]; exact (hd_7 c2 h2 _).symm
    · rw [hMprev_7 c1 h1, hMprev_6 c2 h2]; exact (h6_7 _ _).symm
    · rw [hMprev_7 c1 h1, hMprev_7 c2 h2]
      exact hM7_dh.2 _ _ (fun heq => hne (congrArg Subtype.val (e7.injective
        (Fin.ext (by simpa using congrArg Fin.val heq)))))
  -- Every edge e ∈ H is in Rfinal or some Mprev c (c ∈ Cprev)
  have hcover_H : ∀ e ∈ H, e ∈ Rfinal ∨ ∃ c ∈ Cprev, e ∈ Mprev c := by
    intro e heH
    by_cases hR : e ∈ Rres
    · by_cases hu : e ∈ Cprev.biUnion Mprev
      · rw [Finset.mem_biUnion] at hu; exact Or.inr hu
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hR, hu⟩)
    · right
      by_cases hbig : p.r1 < e.card
      · have heS : e ∈ S0 := Finset.mem_filter.mpr ⟨heH, hbig⟩
        let c := φ ⟨e, heS⟩
        have hc_not_bf : c ∉ Cbuff ∪ Cfinal := fun h => hT1 c h ⟨e, heS⟩ rfl
        have hc_prev : c ∈ Cprev := by
          have huniv : c ∈ Cprev ∪ Cfinal := by rw [hunion_all]; exact Finset.mem_univ c
          rcases Finset.mem_union.mp huniv with h | h
          · exact h
          · exact absurd (Finset.mem_union_right _ h) hc_not_bf
        refine ⟨c, hc_prev, ?_⟩
        have hecc : e ∈ colourClass S0 φ c := (mem_colourClass_iff S0 φ c e).mpr ⟨heS, rfl⟩
        by_cases h5 : c ∈ C5
        · rw [hMprev_5 c h5]; exact (hM5_sub (e5 ⟨c, h5⟩)).1 (by simpa [M5_init] using hecc)
        · by_cases hd : c ∈ Cdiff
          · rw [hMprev_d c hd]; exact (hMdiff_props c hd).2.2.1 hecc
          · have h6 : c ∈ Cmain := by
              simp only [Cprev, C5, Finset.mem_union] at hc_prev h5 hc_not_bf
              rcases hc_prev with ((((h | h) | h) | h) | h)
              · exact absurd (Or.inl h) h5
              · exact absurd h hd
              · exact absurd (Or.inr h) h5
              · exact h
              · exact absurd (Or.inl h) hc_not_bf
            rw [hMprev_6 c h6]
            refine Finset.mem_filter.mpr ⟨?_, hge2 e heH⟩
            have hidx : e6.symm (Fin.cast hCmain_card.symm (Fin.cast hCmain_card (e6 ⟨c, h6⟩))) = ⟨c, h6⟩ := by
              have hcast : Fin.cast hCmain_card.symm (Fin.cast hCmain_card (e6 ⟨c, h6⟩)) = e6 ⟨c, h6⟩ := by
                ext; rfl
              rw [hcast, Equiv.symm_apply_apply]
            have hmem6 : e ∈ M6_init (Fin.cast hCmain_card (e6 ⟨c, h6⟩)) := by
              show e ∈ colourClass S0 φ (e6.symm (Fin.cast hCmain_card.symm (Fin.cast hCmain_card (e6 ⟨c, h6⟩)))).1
              rw [hidx]; exact hecc
            exact hM6_sub _ hmem6
      · push_neg at hbig
        have heHs : e ∈ H_small \ Rres := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨heH, hbig⟩, hR⟩
        by_cases hmd : e ∈ Mdiff_small
        · have hne : Cdiff ≠ ∅ := by
            intro hemp
            have hGemp : Mdiff_G = ∅ := hMdiff_emp hemp
            rw [Finset.mem_sdiff, hGemp] at hmd
            exact Finset.not_mem_empty e hmd.1
          obtain ⟨cd, hcd⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          refine ⟨cd, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ hcd))), ?_⟩
          rw [hMprev_d cd hcd]
          have h1 := (hMdiff_props cd hcd).2.2.2.1
          have heG : e ∈ Mdiff_G := (Finset.mem_sdiff.mp hmd).1
          rw [← h1] at heG
          exact (Finset.mem_sdiff.mp heG).1
        · by_cases h6 : e ∈ Finset.univ.biUnion (fun i : Fin D => M6_ext i \ M6_init i)
          · rw [Finset.mem_biUnion] at h6
            rcases h6 with ⟨i, _, hi⟩
            let c := (e6.symm (Fin.cast hCmain_card.symm i)).1
            have hc : c ∈ Cmain := (e6.symm (Fin.cast hCmain_card.symm i)).2
            refine ⟨c, Finset.mem_union_left _ (Finset.mem_union_right _ hc), ?_⟩
            rw [hMprev_6 c hc]
            have hidx : Fin.cast hCmain_card (e6 ⟨c, hc⟩) = i := by
              ext; simp [c]
            rw [hidx]
            exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hge2 e heH⟩
          · have heRem : e ∈ Hrem :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨heHs, hmd⟩, h6⟩
            have h7 := hM7_cover heRem
            rw [Finset.mem_biUnion] at h7
            rcases h7 with ⟨i, _, hi⟩
            let c := (e7.symm (Fin.cast hCbuff_card.symm i)).1
            have hc : c ∈ Cbuff := (e7.symm (Fin.cast hCbuff_card.symm i)).2
            refine ⟨c, Finset.mem_union_right _ hc, ?_⟩
            rw [hMprev_7 c hc]
            have hidx : Fin.cast hCbuff_card (e7 ⟨c, hc⟩) = i := by
              ext; simp [c]
            rw [hidx]
            exact (Finset.mem_sdiff.mp hi).1
  -- Bounded usage of Rres: finsetDeg (Rres \ Rfinal) w ≤ 15 √γ1 n
  have hRres_used_deg : ∀ w : V, (finsetDeg (Rres \ Rfinal) w : ℝ) ≤ 15 * Real.sqrt p.γ1 * (n : ℝ) := by
    intro w
    have hsub : Rres \ Rfinal ⊆ Mdiff_G ∪ R5_used ∪ R6_used ∪ Finset.univ.biUnion M7_ext := by
      intro e he
      rw [Finset.mem_sdiff] at he
      have heR : e ∈ Rres := he.1
      have heU : e ∈ Cprev.biUnion Mprev := by
        by_contra hnot; exact he.2 (Finset.mem_sdiff.mpr ⟨heR, hnot⟩)
      rw [Finset.mem_biUnion] at heU
      rcases heU with ⟨c, hc, heM⟩
      have hcases : c ∈ C5 ∨ c ∈ Cdiff ∨ c ∈ Cmain ∨ c ∈ Cbuff := by
        simp only [Cprev, C5, Finset.mem_union] at hc ⊢
        rcases hc with ((((h | h) | h) | h) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      rcases hcases with h5 | hd | h6 | h7
      · rw [hMprev_5 c h5] at heM
        have hnotS : e ∉ M5_init (e5 ⟨c, h5⟩) := fun h =>
          Finset.disjoint_left.mp hS0_disj_G (colourClass_subset S0 φ _ h) (hRres_sub_G heR)
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e5 ⟨c, h5⟩, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨heM, hnotS⟩⟩)))
      · rw [hMprev_d c hd] at heM
        have hnotS : e ∉ colourClass S0 φ c := fun h =>
          Finset.disjoint_left.mp hS0_disj_G (colourClass_subset S0 φ _ h) (hRres_sub_G heR)
        have hG : e ∈ Mdiff_G := by
          rw [← (hMdiff_props c hd).2.2.2.1]; exact Finset.mem_sdiff.mpr ⟨heM, hnotS⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hG))
      · rw [hMprev_6 c h6] at heM
        rcases Finset.mem_union.mp (hM6_real_in _ heM) with h6a | h6R
        · rcases Finset.mem_union.mp h6a with h6S | h6H
          · exact absurd (hRres_sub_G heR) (Finset.disjoint_left.mp hS0_disj_G (colourClass_subset S0 φ _ h6S))
          · exact absurd heR (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h6H).1).2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨h6R, ⟨_, (Finset.mem_filter.mp heM).1⟩⟩))
      · rw [hMprev_7 c h7] at heM
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, heM⟩)
    have hdeg1 : finsetDeg (Rres \ Rfinal) w ≤
        finsetDeg Mdiff_G w + finsetDeg R5_used w + finsetDeg R6_used w +
        finsetDeg (Finset.univ.biUnion M7_ext) w := by
      have h1 := finsetDeg_mono hsub w
      have h2 := finsetDeg_union_le (Mdiff_G ∪ R5_used ∪ R6_used) (Finset.univ.biUnion M7_ext) w
      have h3 := finsetDeg_union_le (Mdiff_G ∪ R5_used) R6_used w
      have h4 := finsetDeg_union_le Mdiff_G R5_used w
      omega
    have h7deg : finsetDeg (Finset.univ.biUnion M7_ext) w ≤ D' := by
      simpa [Fintype.card_fin] using finsetDeg_le_card_of_biUnion_matchings hM7_edj.1 Finset.Subset.rfl w
    have hcast : (finsetDeg (Rres \ Rfinal) w : ℝ) ≤
        1 + (k5 : ℝ) + (5 * p.γ1) * (D : ℝ) + (D' : ℝ) := by
      have hd1 : finsetDeg Mdiff_G w ≤ 1 := finsetDeg_le_one_of_matching hMdiff_G_match w
      have hd5 : finsetDeg R5_used w ≤ k5 := hR5_deg w
      have hle' : (finsetDeg (Rres \ Rfinal) w : ℝ) ≤
          (finsetDeg Mdiff_G w : ℝ) + (finsetDeg R5_used w : ℝ) + (finsetDeg R6_used w : ℝ) +
          (finsetDeg (Finset.univ.biUnion M7_ext) w : ℝ) := by exact_mod_cast hdeg1
      have h6' := hR6_deg w
      have h1' : (finsetDeg Mdiff_G w : ℝ) ≤ 1 := by exact_mod_cast hd1
      have h5' : (finsetDeg R5_used w : ℝ) ≤ (k5 : ℝ) := by exact_mod_cast hd5
      have h7' : (finsetDeg (Finset.univ.biUnion M7_ext) w : ℝ) ≤ (D' : ℝ) := by exact_mod_cast h7deg
      linarith
    have hD'_n : (D' : ℝ) ≤ 10 * Real.sqrt p.γ1 * (n : ℝ) := by
      nlinarith only [hD'_le, hD_le_n, Real.sqrt_nonneg p.γ1]
    have hγ1_sq : p.γ1 = (Real.sqrt p.γ1) ^ 2 := (Real.sq_sqrt hγ1.le).symm
    have hγ1_small : 8 * p.γ1 ≤ 5 * Real.sqrt p.γ1 := by
      nlinarith only [hγ1_sq, hsqrtγ1_ρ1, hρ1_q, Real.sqrt_nonneg p.γ1]
    nlinarith only [hcast, hk5_le, hD_le_n, hD'_n, hn_γ1, hγ1_small, hγ1, hnR1]
  -- Helper: Cprev \ Cdiff = C5 ∪ Cmain ∪ Cbuff
  have hCprev_sdiff : Cprev \ Cdiff = C5 ∪ Cmain ∪ Cbuff := by
    ext c
    simp only [Cprev, C5, Finset.mem_sdiff, Finset.mem_union]
    have h1 : c ∈ Cdiff → c ∉ Cmed := fun h hm => Finset.disjoint_left.mp hdisj_md hm h
    have h2 : c ∈ Cdiff → c ∉ Chuge := fun h hh =>
      Finset.disjoint_left.mp hdisj_mdh (Finset.mem_union_right _ h) hh
    have h3 : c ∈ Cdiff → c ∉ Cmain := fun h hm => Finset.disjoint_left.mp hCdiff_Cmain h hm
    have h4 : c ∈ Cdiff → c ∉ Cbuff := fun h hb => Finset.disjoint_left.mp hCdiff_Cbuff h hb
    constructor
    · rintro ⟨((((h | h) | h) | h) | h), hnd⟩
      · exact Or.inl (Or.inl (Or.inl h))
      · exact absurd h hnd
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro (((h | h) | h) | h)
      · exact ⟨Or.inl (Or.inl (Or.inl (Or.inl h))), fun hd => h1 hd h⟩
      · exact ⟨Or.inl (Or.inl (Or.inr h)), fun hd => h2 hd h⟩
      · exact ⟨Or.inl (Or.inr h), fun hd => h3 hd h⟩
      · exact ⟨Or.inr h, fun hd => h4 hd h⟩
  -- Coverage bounds for Step 9
  have hSing_count : ∀ w : V,
      (Finset.univ.filter (fun i : Fin D => ({w} : Finset V) ∈ M6_ext i)).card ≤
        n - 3 - finsetDeg H w := by
    intro w
    have h1 := sum_sdiff_le_sdiff_of_le hM6_edj.2 ({w} : Finset V)
    rw [count_singleton_regularised hge2 w, hcard] at h1
    exact h1
  have hcov_w_ge : ∀ w ∈ U, n - 3 ≤ finsetDeg H w →
      ((Cprev \ Cdiff).filter (fun c => w ∉ vertsOf (Mprev c))).card ≤ 1 := by
    intro w hwU hdeg
    have hsing0 : ∀ i : Fin D, ({w} : Finset V) ∉ M6_ext i := by
      intro i hm
      have hpos : 1 ≤ (Finset.univ.filter (fun i : Fin D => ({w} : Finset V) ∈ M6_ext i)).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
      have hle := hSing_count w
      omega
    have h6_iff : ∀ i : Fin D, w ∉ vertsOf (M6_real i) ↔ w ∉ vertsOf (M6_ext i) := by
      intro i; constructor
      · intro hnot hm
        rcases vertsOf_filter_ge2 hm with h | h
        · exact hnot h
        · exact hsing0 i h
      · intro hnot hm
        exact hnot (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _) hm)
    -- Split Cprev \ Cdiff into C5, Cmain, Cbuff; w can be in at most one of S1, S2, S3
    have h5_cnt : (C5.filter (fun c => w ∉ vertsOf (Mprev c))).card ≤ if w ∈ S1 then 1 else 0 := by
      by_cases hS : w ∈ S1
      · rw [if_pos hS]
        by_cases hC5 : C5.Nonempty
        · obtain ⟨c0, hc0⟩ := hC5
          have hle : (C5.filter (fun c => w ∉ vertsOf (Mprev c))).card ≤
              (Finset.univ.filter (fun i : Fin k5 => w ∉ vertsOf (M5_ext i))).card := by
            refine Finset.card_le_card_of_injOn (fun c => if hc : c ∈ C5 then e5 ⟨c, hc⟩ else e5 ⟨c0, hc0⟩) ?_ ?_
            · intro c hc
              rw [Finset.mem_filter] at hc
              dsimp only; rw [dif_pos hc.1]
              rw [hMprev_5 c hc.1] at hc
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩
            · intro c1 hc1 c2 hc2 heq
              dsimp only at heq
              rw [Finset.mem_coe, Finset.mem_filter] at hc1 hc2
              rw [dif_pos hc1.1, dif_pos hc2.1] at heq
              exact congrArg Subtype.val (e5.injective heq)
          exact le_trans hle (hM5_npc.1 w hwU)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hC5]; simp
      · rw [if_neg hS, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc; push_neg
        rw [hMprev_5 c hc]
        by_contra hnot
        exact hS ((hM5_npc.2 (e5 ⟨c, hc⟩)).2 (Finset.mem_sdiff.mpr ⟨hwU, hnot⟩))
    have h6_cnt : (Cmain.filter (fun c => w ∉ vertsOf (Mprev c))).card ≤ if w ∈ S2 then 1 else 0 := by
      by_cases hS : w ∈ S2
      · rw [if_pos hS]
        have hle : (Cmain.filter (fun c => w ∉ vertsOf (Mprev c))).card ≤
            (Finset.univ.filter (fun i : Fin D => w ∉ vertsOf (M6_ext i))).card := by
          refine Finset.card_le_card_of_injOn
            (fun c => if hc : c ∈ Cmain then Fin.cast hCmain_card (e6 ⟨c, hc⟩) else ⟨0, by
              have : (0 : ℝ) < (D : ℝ) := by linarith
              exact_mod_cast this⟩) ?_ ?_
          · intro c hc
            rw [Finset.mem_filter] at hc
            dsimp only; rw [dif_pos hc.1]
            rw [hMprev_6 c hc.1, h6_iff] at hc
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩
          · intro c1 hc1 c2 hc2 heq
            dsimp only at heq
            rw [Finset.mem_coe, Finset.mem_filter] at hc1 hc2
            rw [dif_pos hc1.1, dif_pos hc2.1] at heq
            exact congrArg Subtype.val (e6.injective (Fin.ext (by simpa using congrArg Fin.val heq)))
        exact le_trans hle (hM6_npc.1 w hwU)
      · rw [if_neg hS, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc; push_neg
        rw [hMprev_6 c hc]
        by_contra hnot
        rw [h6_iff] at hnot
        exact hS ((hM6_npc.2 _).2 (Finset.mem_sdiff.mpr ⟨hwU, hnot⟩))
    have h7_cnt : (Cbuff.filter (fun c => w ∉ vertsOf (Mprev c))).card ≤ if w ∈ S3 then 1 else 0 := by
      by_cases hS : w ∈ S3
      · rw [if_pos hS]
        have hle : (Cbuff.filter (fun c => w ∉ vertsOf (Mprev c))).card ≤
            (Finset.univ.filter (fun i : Fin D' => w ∉ vertsOf (M7_ext i))).card := by
          refine Finset.card_le_card_of_injOn
            (fun c => if hc : c ∈ Cbuff then Fin.cast hCbuff_card (e7 ⟨c, hc⟩) else ⟨0, by
              have : (0 : ℝ) < (D' : ℝ) := by
                have h1 : 10 ≤ 10 * Real.sqrt p.γ1 * (D : ℝ) := by
                  nlinarith only [hn_γ1, hγ1_le_sqrt, hD_half, hγ1]
                linarith
              exact_mod_cast this⟩) ?_ ?_
          · intro c hc
            rw [Finset.mem_filter] at hc
            dsimp only; rw [dif_pos hc.1]
            rw [hMprev_7 c hc.1] at hc
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩
          · intro c1 hc1 c2 hc2 heq
            dsimp only at heq
            rw [Finset.mem_coe, Finset.mem_filter] at hc1 hc2
            rw [dif_pos hc1.1, dif_pos hc2.1] at heq
            exact congrArg Subtype.val (e7.injective (Fin.ext (by simpa using congrArg Fin.val heq)))
        exact le_trans hle (hM7_npc.1 w hwU)
      · rw [if_neg hS, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc; push_neg
        rw [hMprev_7 c hc]
        by_contra hnot
        exact hS ((hM7_npc.2 _).2 (Finset.mem_sdiff.mpr ⟨hwU, hnot⟩))
    have hsplit : ((Cprev \ Cdiff).filter (fun c => w ∉ vertsOf (Mprev c))).card ≤
        (C5.filter (fun c => w ∉ vertsOf (Mprev c))).card +
        (Cmain.filter (fun c => w ∉ vertsOf (Mprev c))).card +
        (Cbuff.filter (fun c => w ∉ vertsOf (Mprev c))).card := by
      rw [hCprev_sdiff, Finset.filter_union, Finset.filter_union]
      have h1 := Finset.card_union_le (C5.filter (fun c => w ∉ vertsOf (Mprev c)) ∪
        Cmain.filter (fun c => w ∉ vertsOf (Mprev c))) (Cbuff.filter (fun c => w ∉ vertsOf (Mprev c)))
      have h2 := Finset.card_union_le (C5.filter (fun c => w ∉ vertsOf (Mprev c)))
        (Cmain.filter (fun c => w ∉ vertsOf (Mprev c)))
      omega
    by_cases h1 : w ∈ S1
    · have h2 : w ∉ S2 := Finset.disjoint_left.mp hS12 h1
      have h3 : w ∉ S3 := Finset.disjoint_left.mp hS13 h1
      rw [if_pos h1] at h5_cnt; rw [if_neg h2] at h6_cnt; rw [if_neg h3] at h7_cnt; omega
    · by_cases h2 : w ∈ S2
      · have h3 : w ∉ S3 := Finset.disjoint_left.mp hS23 h2
        rw [if_neg h1] at h5_cnt; rw [if_pos h2] at h6_cnt; rw [if_neg h3] at h7_cnt; omega
      · rw [if_neg h1] at h5_cnt; rw [if_neg h2] at h6_cnt
        by_cases h3 : w ∈ S3
        · rw [if_pos h3] at h7_cnt; omega
        · rw [if_neg h3] at h7_cnt; omega
  have hcov_w_lt : ∀ w ∈ U, finsetDeg H w < n - 3 →
      ((Cprev \ Cdiff).filter (fun c => w ∉ vertsOf (Mprev c))).card ≤ 1 + (n - 3 - finsetDeg H w) := by
    intro w hwU _
    have h5_cnt : (C5.filter (fun c => w ∉ vertsOf (Mprev c))).card ≤ if w ∈ S1 then 1 else 0 := by
      by_cases hS : w ∈ S1
      · rw [if_pos hS]
        by_cases hC5 : C5.Nonempty
        · obtain ⟨c0, hc0⟩ := hC5
          have hle : (C5.filter (fun c => w ∉ vertsOf (Mprev c))).card ≤
              (Finset.univ.filter (fun i : Fin k5 => w ∉ vertsOf (M5_ext i))).card := by
            refine Finset.card_le_card_of_injOn (fun c => if hc : c ∈ C5 then e5 ⟨c, hc⟩ else e5 ⟨c0, hc0⟩) ?_ ?_
            · intro c hc
              rw [Finset.mem_filter] at hc
              dsimp only; rw [dif_pos hc.1]
              rw [hMprev_5 c hc.1] at hc
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩
            · intro c1 hc1 c2 hc2 heq
              dsimp only at heq
              rw [Finset.mem_coe, Finset.mem_filter] at hc1 hc2
              rw [dif_pos hc1.1, dif_pos hc2.1] at heq
              exact congrArg Subtype.val (e5.injective heq)
          exact le_trans hle (hM5_npc.1 w hwU)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hC5]; simp
      · rw [if_neg hS, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc; push_neg
        rw [hMprev_5 c hc]
        by_contra hnot
        exact hS ((hM5_npc.2 (e5 ⟨c, hc⟩)).2 (Finset.mem_sdiff.mpr ⟨hwU, hnot⟩))
    have h6_cnt : (Cmain.filter (fun c => w ∉ vertsOf (Mprev c))).card ≤
        (if w ∈ S2 then 1 else 0) + (n - 3 - finsetDeg H w) := by
      have hsub : Cmain.filter (fun c => w ∉ vertsOf (Mprev c)) ⊆
          Cmain.filter (fun c => ∃ hc : c ∈ Cmain, w ∉ vertsOf (M6_ext (Fin.cast hCmain_card (e6 ⟨c, hc⟩)))) ∪
          Cmain.filter (fun c => ∃ hc : c ∈ Cmain, ({w} : Finset V) ∈ M6_ext (Fin.cast hCmain_card (e6 ⟨c, hc⟩))) := by
        intro c hc
        rw [Finset.mem_filter] at hc
        rw [hMprev_6 c hc.1] at hc
        by_cases hm : w ∈ vertsOf (M6_ext (Fin.cast hCmain_card (e6 ⟨c, hc.1⟩)))
        · rcases vertsOf_filter_ge2 hm with h | h
          · exact absurd h hc.2
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc.1, ⟨hc.1, h⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc.1, ⟨hc.1, hm⟩⟩)
      have hu := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have ha : (Cmain.filter (fun c => ∃ hc : c ∈ Cmain,
          w ∉ vertsOf (M6_ext (Fin.cast hCmain_card (e6 ⟨c, hc⟩))))).card ≤ if w ∈ S2 then 1 else 0 := by
        by_cases hS : w ∈ S2
        · rw [if_pos hS]
          have hle : (Cmain.filter (fun c => ∃ hc : c ∈ Cmain,
              w ∉ vertsOf (M6_ext (Fin.cast hCmain_card (e6 ⟨c, hc⟩))))).card ≤
              (Finset.univ.filter (fun i : Fin D => w ∉ vertsOf (M6_ext i))).card := by
            refine Finset.card_le_card_of_injOn
              (fun c => if hc : c ∈ Cmain then Fin.cast hCmain_card (e6 ⟨c, hc⟩) else ⟨0, by
                have : (0 : ℝ) < (D : ℝ) := by linarith
                exact_mod_cast this⟩) ?_ ?_
            · intro c hc
              rw [Finset.mem_filter] at hc
              dsimp only; rw [dif_pos hc.1]
              rcases hc.2 with ⟨_, hnot⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
            · intro c1 hc1 c2 hc2 heq
              dsimp only at heq
              rw [Finset.mem_coe, Finset.mem_filter] at hc1 hc2
              rw [dif_pos hc1.1, dif_pos hc2.1] at heq
              exact congrArg Subtype.val (e6.injective (Fin.ext (by simpa using congrArg Fin.val heq)))
          exact le_trans hle (hM6_npc.1 w hwU)
        · rw [if_neg hS, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro c hc; rintro ⟨_, hnot⟩
          exact hS ((hM6_npc.2 _).2 (Finset.mem_sdiff.mpr ⟨hwU, hnot⟩))
      have hb : (Cmain.filter (fun c => ∃ hc : c ∈ Cmain,
          ({w} : Finset V) ∈ M6_ext (Fin.cast hCmain_card (e6 ⟨c, hc⟩)))).card ≤ n - 3 - finsetDeg H w := by
        have hle : (Cmain.filter (fun c => ∃ hc : c ∈ Cmain,
            ({w} : Finset V) ∈ M6_ext (Fin.cast hCmain_card (e6 ⟨c, hc⟩)))).card ≤
            (Finset.univ.filter (fun i : Fin D => ({w} : Finset V) ∈ M6_ext i)).card := by
          refine Finset.card_le_card_of_injOn
            (fun c => if hc : c ∈ Cmain then Fin.cast hCmain_card (e6 ⟨c, hc⟩) else ⟨0, by
              have : (0 : ℝ) < (D : ℝ) := by linarith
              exact_mod_cast this⟩) ?_ ?_
          · intro c hc
            rw [Finset.mem_filter] at hc
            dsimp only; rw [dif_pos hc.1]
            rcases hc.2 with ⟨_, hmem⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
          · intro c1 hc1 c2 hc2 heq
            dsimp only at heq
            rw [Finset.mem_coe, Finset.mem_filter] at hc1 hc2
            rw [dif_pos hc1.1, dif_pos hc2.1] at heq
            exact congrArg Subtype.val (e6.injective (Fin.ext (by simpa using congrArg Fin.val heq)))
        exact le_trans hle (hSing_count w)
      omega
    have h7_cnt : (Cbuff.filter (fun c => w ∉ vertsOf (Mprev c))).card ≤ if w ∈ S3 then 1 else 0 := by
      by_cases hS : w ∈ S3
      · rw [if_pos hS]
        have hle : (Cbuff.filter (fun c => w ∉ vertsOf (Mprev c))).card ≤
            (Finset.univ.filter (fun i : Fin D' => w ∉ vertsOf (M7_ext i))).card := by
          refine Finset.card_le_card_of_injOn
            (fun c => if hc : c ∈ Cbuff then Fin.cast hCbuff_card (e7 ⟨c, hc⟩) else ⟨0, by
              have : (0 : ℝ) < (D' : ℝ) := by
                have h1 : 10 ≤ 10 * Real.sqrt p.γ1 * (D : ℝ) := by
                  nlinarith only [hn_γ1, hγ1_le_sqrt, hD_half, hγ1]
                linarith
              exact_mod_cast this⟩) ?_ ?_
          · intro c hc
            rw [Finset.mem_filter] at hc
            dsimp only; rw [dif_pos hc.1]
            rw [hMprev_7 c hc.1] at hc
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩
          · intro c1 hc1 c2 hc2 heq
            dsimp only at heq
            rw [Finset.mem_coe, Finset.mem_filter] at hc1 hc2
            rw [dif_pos hc1.1, dif_pos hc2.1] at heq
            exact congrArg Subtype.val (e7.injective (Fin.ext (by simpa using congrArg Fin.val heq)))
        exact le_trans hle (hM7_npc.1 w hwU)
      · rw [if_neg hS, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc; push_neg
        rw [hMprev_7 c hc]
        by_contra hnot
        exact hS ((hM7_npc.2 _).2 (Finset.mem_sdiff.mpr ⟨hwU, hnot⟩))
    have hsplit : ((Cprev \ Cdiff).filter (fun c => w ∉ vertsOf (Mprev c))).card ≤
        (C5.filter (fun c => w ∉ vertsOf (Mprev c))).card +
        (Cmain.filter (fun c => w ∉ vertsOf (Mprev c))).card +
        (Cbuff.filter (fun c => w ∉ vertsOf (Mprev c))).card := by
      rw [hCprev_sdiff, Finset.filter_union, Finset.filter_union]
      have h1 := Finset.card_union_le (C5.filter (fun c => w ∉ vertsOf (Mprev c)) ∪
        Cmain.filter (fun c => w ∉ vertsOf (Mprev c))) (Cbuff.filter (fun c => w ∉ vertsOf (Mprev c)))
      have h2 := Finset.card_union_le (C5.filter (fun c => w ∉ vertsOf (Mprev c)))
        (Cmain.filter (fun c => w ∉ vertsOf (Mprev c)))
      omega
    by_cases h1 : w ∈ S1
    · have h2 : w ∉ S2 := Finset.disjoint_left.mp hS12 h1
      have h3 : w ∉ S3 := Finset.disjoint_left.mp hS13 h1
      rw [if_pos h1] at h5_cnt; rw [if_neg h2] at h6_cnt; rw [if_neg h3] at h7_cnt; omega
    · by_cases h2 : w ∈ S2
      · have h3 : w ∉ S3 := Finset.disjoint_left.mp hS23 h2
        rw [if_neg h1] at h5_cnt; rw [if_pos h2] at h6_cnt; rw [if_neg h3] at h7_cnt; omega
      · rw [if_neg h1] at h5_cnt; rw [if_neg h2] at h6_cnt
        by_cases h3 : w ∈ S3
        · rw [if_pos h3] at h7_cnt; omega
        · rw [if_neg h3] at h7_cnt; omega
  have hcov_c : ∀ c ∈ Cprev \ Cdiff,
      (U.filter (fun w => n - 3 ≤ finsetDeg H w ∧ w ∉ vertsOf (Mprev c))).card ≤ 1 := by
    intro c hc
    rw [hCprev_sdiff] at hc
    rcases Finset.mem_union.mp hc with h56 | h7
    · rcases Finset.mem_union.mp h56 with h5 | h6
      · rw [hMprev_5 c h5]
        have hsub : U.filter (fun w => n - 3 ≤ finsetDeg H w ∧ w ∉ vertsOf (M5_ext (e5 ⟨c, h5⟩))) ⊆
            U \ vertsOf (M5_ext (e5 ⟨c, h5⟩)) := fun w hw => by
          rw [Finset.mem_filter] at hw; exact Finset.mem_sdiff.mpr ⟨hw.1, hw.2.2⟩
        exact le_trans (Finset.card_le_card hsub) (hM5_npc.2 _).1
      · rw [hMprev_6 c h6]
        have hsub : U.filter (fun w => n - 3 ≤ finsetDeg H w ∧
            w ∉ vertsOf (M6_real (Fin.cast hCmain_card (e6 ⟨c, h6⟩)))) ⊆
            U \ vertsOf (M6_ext (Fin.cast hCmain_card (e6 ⟨c, h6⟩))) := by
          intro w hw
          rw [Finset.mem_filter] at hw
          refine Finset.mem_sdiff.mpr ⟨hw.1, ?_⟩
          intro hm
          rcases vertsOf_filter_ge2 hm with h | h
          · exact hw.2.2 h
          · have hpos : 1 ≤ (Finset.univ.filter (fun i : Fin D => ({w} : Finset V) ∈ M6_ext i)).card :=
              Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
            have hle := hSing_count w
            omega
        exact le_trans (Finset.card_le_card hsub) (hM6_npc.2 _).1
    · rw [hMprev_7 c h7]
      have hsub : U.filter (fun w => n - 3 ≤ finsetDeg H w ∧
          w ∉ vertsOf (M7_ext (Fin.cast hCbuff_card (e7 ⟨c, h7⟩)))) ⊆
          U \ vertsOf (M7_ext (Fin.cast hCbuff_card (e7 ⟨c, h7⟩))) := fun w hw => by
        rw [Finset.mem_filter] at hw; exact Finset.mem_sdiff.mpr ⟨hw.1, hw.2.2⟩
      exact le_trans (Finset.card_le_card hsub) (hM7_npc.2 _).1
  refine ⟨Cprev, Cdiff, Cfinal, Mprev, Rfinal, Rres, Rabs, Rreg,
    ?_, hCdiff_card, hdisj_allf, hunion_all, hprev_lo, hprev_hi,
    ?_, ?_, hMprev_disj, Finset.sdiff_subset, hRres_eq, ?_, hcover_H,
    hRabs_abs, hRabs_low, hRreg, hRres_used_deg, ?_, hcov_w_ge, hcov_w_lt, hcov_c⟩
  · intro c hc
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ hc)))
  · intro c hc
    have hcases : c ∈ C5 ∨ c ∈ Cdiff ∨ c ∈ Cmain ∨ c ∈ Cbuff := by
      simp only [Cprev, C5, Finset.mem_union] at hc ⊢
      rcases hc with ((((h | h) | h) | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    rcases hcases with h5 | hd | h6 | h7
    · rw [hMprev_5 c h5]; exact hM5_edj.1 _
    · rw [hMprev_d c hd]; exact (hMdiff_props c hd).1
    · rw [hMprev_6 c h6]
      intro e1 he1 e2 he2 hne
      exact hM6_edj.1 _ e1 (Finset.mem_filter.mp he1).1 e2 (Finset.mem_filter.mp he2).1 hne
    · rw [hMprev_7 c h7]; exact hM7_edj.1 _
  · intro c hc
    have hcases : c ∈ C5 ∨ c ∈ Cdiff ∨ c ∈ Cmain ∨ c ∈ Cbuff := by
      simp only [Cprev, C5, Finset.mem_union] at hc ⊢
      rcases hc with ((((h | h) | h) | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    rcases hcases with h5 | hd | h6 | h7
    · rw [hMprev_5 c h5]; exact hM5_dh.1 _
    · rw [hMprev_d c hd]; exact (hMdiff_props c hd).2.1
    · rw [hMprev_6 c h6]; exact hM6_real_sub _
    · rw [hMprev_7 c h7]; exact hM7_dh.1 _
  · intro c hc
    rw [Finset.disjoint_left]
    intro e heM heR
    exact (Finset.mem_sdiff.mp heR).2 (Finset.mem_biUnion.mpr ⟨c, hc, heM⟩)
  · intro c hc
    rw [hMprev_d c hc]; exact (hMdiff_props c hc).2.2.2.2

theorem chain_steps4to7 (h7 : Sec7Bundle) (h8 : Sec8Bundle) (h10 : Sec10Bundle) :
    Chain (fun p n => A2Data p n → A2PreFinal p n) := by
  obtain ⟨c0_712, hc0_712, hc0_712_le, h712⟩ := h7.lemma712
  obtain ⟨β0_713, hβ0_713, hβ0_713_le, h713⟩ := h7.lemma713
  obtain ⟨c0_82, hc0_82, hc0_82_le, h82⟩ := h8.lemma82
  obtain ⟨c0_83, hc0_83, hc0_83_le, h83⟩ := h8.lemma83
  obtain ⟨c0_106, hc0_106, hc0_106_le, h106⟩ := h10.lemma106
  intro ε2 _ _
  refine ⟨1, zero_lt_one, le_rfl, fun ρ2 _ _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun γ2 _ _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun δ _ _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun σ _ _ => ?_⟩
  -- Choose ρ1 ≤ min (1/4) (min c0_106 (min c0_712 (min c0_82 c0_83)))
  let ρ10 : ℝ := min (1 / 4) (min c0_106 (min c0_712 (min c0_82 c0_83)))
  have hρ10_pos : 0 < ρ10 := lt_min (by norm_num) (lt_min hc0_106 (lt_min hc0_712 (lt_min hc0_82 hc0_83)))
  have hρ10_le1 : ρ10 ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  refine ⟨ρ10, hρ10_pos, hρ10_le1, fun ρ1 hρ1 hρ1_le => ?_⟩
  have hρ1_q : ρ1 ≤ 1 / 4 := le_trans hρ1_le (min_le_left _ _)
  have hρ1_106 : ρ1 ≤ c0_106 := le_trans hρ1_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hρ1_712 : ρ1 / 2 ≤ c0_712 := by
    have := le_trans hρ1_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    linarith
  have hρ1_82 : ρ1 / 2 ≤ c0_82 := by
    have := le_trans hρ1_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    linarith
  have hρ1_83 : ρ1 / 2 ≤ c0_83 := by
    have := le_trans hρ1_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    linarith
  -- Choose ε1 ≤ min (ρ1 / 40) (min c0_106 (min c0_712 (min c0_82 c0_83)))
  let ε10 : ℝ := min (ρ1 / 40) (min c0_106 (min c0_712 (min c0_82 c0_83)))
  have hε10_pos : 0 < ε10 := lt_min (by linarith) (lt_min hc0_106 (lt_min hc0_712 (lt_min hc0_82 hc0_83)))
  have hε10_le1 : ε10 ≤ 1 := le_trans (min_le_left _ _) (by linarith)
  refine ⟨ε10, hε10_pos, hε10_le1, fun ε1 hε1 hε1_le => ?_⟩
  have hε1_ρ1 : ε1 ≤ ρ1 / 40 := le_trans hε1_le (min_le_left _ _)
  have hε1_106 : ε1 ≤ c0_106 := le_trans hε1_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε1_712 : ε1 ≤ c0_712 := le_trans hε1_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε1_82 : ε1 ≤ c0_82 := le_trans hε1_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hε1_83 : ε1 ≤ c0_83 := le_trans hε1_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  obtain ⟨γ0_712, hγ0_712, _, h712⟩ := h712 ε1 hε1 hε1_712 (ρ1 / 2) (by linarith) hρ1_712
  obtain ⟨γ0_82, hγ0_82, _, h82⟩ := h82 (ρ1 / 2) (by linarith) hρ1_82 ε1 hε1 hε1_82
  obtain ⟨γ0_83, hγ0_83, _, h83⟩ := h83 ε1 hε1 hε1_83 (ρ1 / 2) (by linarith) hρ1_83
  -- Choose γ1 so 2*γ1 ≤ γ0_712, 5*γ1 ≤ γ0_82, 10*√γ1 ≤ γ0_83, √γ1 ≤ ρ1/100, γ1 ≤ 1
  let γ10 : ℝ := min 1 (min (γ0_712 / 2) (min (γ0_82 / 5) (min ((γ0_83 / 10) ^ 2) ((ρ1 / 100) ^ 2))))
  have hγ10_pos : 0 < γ10 :=
    lt_min zero_lt_one (lt_min (by linarith) (lt_min (by linarith)
      (lt_min (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith)))))
  have hγ10_le1 : γ10 ≤ 1 := min_le_left _ _
  refine ⟨γ10, hγ10_pos, hγ10_le1, fun γ1 hγ1 hγ1_le => ?_⟩
  have hγ1_1 : γ1 ≤ 1 := le_trans hγ1_le (min_le_left _ _)
  have hγ1_712 : 2 * γ1 ≤ γ0_712 := by
    have := le_trans hγ1_le (le_trans (min_le_right _ _) (min_le_left _ _)); linarith
  have hγ1_82 : 5 * γ1 ≤ γ0_82 := by
    have := le_trans hγ1_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))); linarith
  have hγ1_83 : 10 * Real.sqrt γ1 ≤ γ0_83 := by
    have hsq := le_trans hγ1_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    have := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by linarith)] at this
    linarith
  have hsqrtγ1_ρ1 : Real.sqrt γ1 ≤ ρ1 / 100 := by
    have hsq := le_trans hγ1_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by linarith)] at this
  have hγ1_le_sqrt : γ1 ≤ Real.sqrt γ1 := by
    have h2 : γ1 ^ 2 ≤ γ1 := by nlinarith only [hγ1, hγ1_1]
    have := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq hγ1.le] at this
  obtain ⟨κ0_712, hκ0_712, hκ0_712_le, h712⟩ := h712 (2 * γ1) (by linarith) hγ1_712
  obtain ⟨β0_82, hβ0_82, _, ξ0_82, hξ0_82, _, r0_82, hr0_82, h82⟩ := h82 (5 * γ1) (by linarith) hγ1_82
  obtain ⟨ξ0_83, hξ0_83, _, r0_83, hr0_83, h83⟩ := h83 (10 * Real.sqrt γ1) (by positivity) hγ1_83
  refine ⟨κ0_712, hκ0_712, hκ0_712_le, fun κ hκ hκ_le => ?_⟩
  obtain ⟨ξ0_712, hξ0_712, _, h712⟩ := h712 κ hκ hκ_le
  -- Choose β ≤ min (1/100) (min c0_106 (min β0_713 (β0_82 / 4)))
  let β0 : ℝ := min (1 / 100) (min c0_106 (min β0_713 (β0_82 / 4)))
  have hβ0_pos : 0 < β0 := lt_min (by norm_num) (lt_min hc0_106 (lt_min hβ0_713 (by linarith)))
  have hβ0_le1 : β0 ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  refine ⟨β0, hβ0_pos, hβ0_le1, fun β hβ hβ_le => ?_⟩
  have hβ_le100 : β ≤ 1 / 100 := le_trans hβ_le (min_le_left _ _)
  have hβ_106 : β ≤ c0_106 := le_trans hβ_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hβ_713 : β ≤ β0_713 := le_trans hβ_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hβ_82 : 4 * β ≤ β0_82 := by
    have := le_trans hβ_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))); linarith
  obtain ⟨n0_713, hn0_713, h713⟩ := h713 β hβ hβ_713
  obtain ⟨r10_106, hr10_106, ξ0_106, hξ0_106, _, h106⟩ := h106 ρ1 hρ1 hρ1_106 ε1 hε1 hε1_106 β hβ hβ_106
  -- Choose r1 ≥ max 2 (max r10_106 (max r0_82 r0_83))
  let r10 : ℕ := max 2 (max r10_106 (max r0_82 r0_83))
  refine ⟨r10, le_trans (by omega : 1 ≤ 2) (le_max_left _ _), fun r1 hr1 => ?_⟩
  have hr1_2 : 2 ≤ r1 := le_trans (le_max_left _ _) hr1
  have hr1_106 : r10_106 ≤ r1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr1
  have hr1_82 : r0_82 ≤ r1 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hr1
  have hr1_83 : r0_83 ≤ r1 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hr1
  -- Choose ξ ≤ min γ1 (min ξ0_712 (min ξ0_106 (min ξ0_82 ξ0_83)))
  let ξ0 : ℝ := min γ1 (min ξ0_712 (min ξ0_106 (min ξ0_82 ξ0_83)))
  have hξ0_pos : 0 < ξ0 := lt_min hγ1 (lt_min hξ0_712 (lt_min hξ0_106 (lt_min hξ0_82 hξ0_83)))
  have hξ0_le1 : ξ0 ≤ 1 := le_trans (min_le_left _ _) hγ1_1
  refine ⟨ξ0, hξ0_pos, hξ0_le1, fun ξ hξ hξ_le => ?_⟩
  have hξ_γ1 : ξ ≤ γ1 := le_trans hξ_le (min_le_left _ _)
  have hξ_712 : ξ ≤ ξ0_712 := le_trans hξ_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hξ_106 : ξ ≤ ξ0_106 := le_trans hξ_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hξ_82 : ξ ≤ ξ0_82 := le_trans hξ_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hξ_83 : ξ ≤ ξ0_83 := le_trans hξ_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  obtain ⟨n0_712, hn0_712, h712⟩ := h712 ξ hξ hξ_712
  obtain ⟨n0_106, hn0_106, h106⟩ := h106 r1 hr1_106 ξ hξ hξ_106
  obtain ⟨n0_82, hn0_82, h82⟩ := h82 (4 * β) (by linarith) hβ_82 ξ hξ hξ_82 r1 hr1_82
  obtain ⟨n0_83, hn0_83, h83⟩ := h83 ξ hξ hξ_83 r1 hr1_83
  -- Choose r0 ≥ max 1 (Nat.ceil (2 * r1 / β))
  let r00 : ℕ := max 1 (Nat.ceil (2 * (r1 : ℝ) / β))
  refine ⟨r00, le_max_left _ _, fun r0 hr0 => ?_⟩
  have hr0_1 : 1 ≤ r0 := le_trans (le_max_left _ _) hr0
  have hr0_r1 : 2 * (r1 : ℝ) ≤ β * (r0 : ℝ) := by
    have hceil : Nat.ceil (2 * (r1 : ℝ) / β) ≤ r0 := le_trans (le_max_right _ _) hr0
    have h1 : 2 * (r1 : ℝ) / β ≤ (r0 : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    rw [div_le_iff₀ hβ] at h1; linarith
  -- Choose n0 large enough
  let N_arith : ℕ :=
    max 100 (max (Nat.ceil (32 / (β ^ 2 * γ1))) (max (Nat.ceil (10 / γ1)) (Nat.ceil (10 / β))))
  let n0 : ℕ := max n0_713 (max n0_712 (max n0_106 (max n0_82 (max n0_83 N_arith))))
  refine ⟨n0, le_trans hn0_713 (le_max_left _ _), fun n hn => ?_⟩
  have hn_713 : n0_713 ≤ n := le_trans (le_max_left _ _) hn
  have hn_712 : n0_712 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_106 : n0_106 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn_82 : n0_82 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hn_83 : n0_83 ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hn
  have hn_arith : N_arith ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hn
  have hn100 : 100 ≤ n := le_trans (le_max_left _ _) hn_arith
  have hn_huge : 32 / β ^ 2 ≤ γ1 * (n : ℝ) := by
    have hceil : Nat.ceil (32 / (β ^ 2 * γ1)) ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_arith
    have h1 : 32 / (β ^ 2 * γ1) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hβ) hγ1)] at h1
    rw [div_le_iff₀ (sq_pos_of_pos hβ)]
    linarith
  have hn_γ1 : 10 ≤ γ1 * (n : ℝ) := by
    have hceil : Nat.ceil (10 / γ1) ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_arith
    have h1 : 10 / γ1 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    rw [div_le_iff₀ hγ1] at h1; linarith
  have hn_β : 10 ≤ β * (n : ℝ) := by
    have hceil : Nat.ceil (10 / β) ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_arith
    have h1 : 10 / β ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    rw [div_le_iff₀ hβ] at h1; linarith
  have hn_D23 : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (A1D ⟨r0, r1, ξ, β, κ, γ1, ε1, ρ1, σ, δ, γ2, ρ2, ε2⟩ n : ℝ) := by
    have hnR100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have hD_ge : (1 - ρ1) * ((n : ℝ) - 1) - 1 < (A1D ⟨r0, r1, ξ, β, κ, γ1, ε1, ρ1, σ, δ, γ2, ρ2, ε2⟩ n : ℝ) :=
      sub_one_lt_toNat_floor (by nlinarith only [hρ1_q, hnR100])
    have hD_half : (n : ℝ) / 2 ≤ (A1D ⟨r0, r1, ξ, β, κ, γ1, ε1, ρ1, σ, δ, γ2, ρ2, ε2⟩ n : ℝ) := by
      nlinarith only [hD_ge, hρ1_q, hnR100]
    have hcube : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) ≤ ((n : ℝ) / 2) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ (n : ℝ))]
      norm_num
      nlinarith only [hnR100]
    have hle_half : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) / 2 := by
      by_contra hgt
      push_neg at hgt
      have hpos : (0 : ℝ) ≤ (n : ℝ) / 2 := by linarith
      have h3 : ((n : ℝ) / 2) ^ (3 : ℕ) < ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hgt hpos (by norm_num)
      linarith
    exact le_trans hle_half hD_half
  intro hA2 V _ _ hcard H φ hlin hge2 hTypeA hFull
  exact steps4to7_pointwise ⟨r0, r1, ξ, β, κ, γ1, ε1, ρ1, σ, δ, γ2, ρ2, ε2⟩ n hcard H φ
    hlin hge2 hTypeA hFull hA2
    hρ1 hρ1_q hε1 hε1_ρ1 hγ1 hsqrtγ1_ρ1 hγ1_le_sqrt hβ hβ_le100 hr1_2 hξ hξ_γ1 hr0_1 hr0_r1
    hn100 hn_huge hn_γ1 hn_β hn_D23
    (h713 n hn_713 hcard H hlin hge2)
    (h712 n hn_712 hcard H hlin)
    (h106 n hn_106 hcard H hlin)
    (h82 n hn_82 hcard)
    (fun D hD1 hD2 => h83 n hn_83 hcard D hD1 hD2 H hlin)

end ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Steps4To7
