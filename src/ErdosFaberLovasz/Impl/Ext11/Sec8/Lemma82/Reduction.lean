import Mathlib
import ErdosFaberLovasz.Specs.Sec8Aux

/-!
# Section 8.2: Inductive Reduction for Lemma 8.2 (`EXT11_S8_L82_RED`)

Proves `ErdosFaberLovasz.Specs.Sec8Aux.Lemma82ReductionStatement` by partitioning
`H'` into `K = max 2 ⌈2 / κ⌉` parts via `HypergraphPartitionStatement`, partitioning
the `D` colour indices into `K` blocks of size `⌊D/K⌋` or `⌈D/K⌉`, and inducting over
the `K` blocks alternating `NibbleLemmaStatement` (Lemma 8.1) with `Sec7Bundle`
(Lemma 7.7 when `|U| ≤ n/100`, Lemma 7.8 when `|U| ≥ n/100`).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Reduction

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Sec8Aux

section BlockPartition

/-- Block sizes for partitioning `D` colours into `K` parts differing by at most 1. -/
def blockSize (D K : ℕ) (j : Fin K) : ℕ :=
  D / K + if j.val < D % K then 1 else 0

lemma sum_blockSize {D K : ℕ} (hK : 0 < K) :
    ∑ j : Fin K, blockSize D K j = D := by
  unfold blockSize
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmod : ∑ j : Fin K, (if j.val < D % K then 1 else 0) = D % K := by
    rw [Finset.sum_boole, Nat.cast_id]
    have hlt : D % K < K := Nat.mod_lt D hK
    have heq : Finset.univ.filter (fun j : Fin K => j.val < D % K) =
        (Finset.range (D % K)).attach.image
          (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) hlt⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
      constructor
      · intro hj; exact ⟨j.val, hj, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      exact Subtype.ext (congrArg Fin.val hxy)
  rw [hmod]
  exact Nat.div_add_mod D K

lemma blockSize_ge_div (D K : ℕ) (j : Fin K) : D / K ≤ blockSize D K j :=
  Nat.le_add_right _ _

lemma blockSize_le_div_add_one (D K : ℕ) (j : Fin K) : blockSize D K j ≤ D / K + 1 := by
  unfold blockSize
  split_ifs <;> omega

/-- Equivalence between the `K` blocks and `Fin D`. -/
noncomputable def blockEquiv {D K : ℕ} (hK : 0 < K) :
    (Σ j : Fin K, Fin (blockSize D K j)) ≃ Fin D :=
  Fintype.equivOfCardEq (by simp [sum_blockSize hK])

lemma sum_sigma_univ {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    {M : Type*} [AddCommMonoid M] (f : (Σ i : ι, α i) → M) :
    ∑ p : (Σ i : ι, α i), f p = ∑ i : ι, ∑ a : α i, f ⟨i, a⟩ := by
  have huniv : (Finset.univ : Finset (Σ i : ι, α i)) =
      Finset.univ.sigma (fun _ : ι => (Finset.univ : Finset (α _))) := by
    ext p; simp
  rw [huniv, Finset.sum_sigma]

lemma blockSize_bounds {n D K : ℕ} {κ β : ℝ}
    (hK_pos : 0 < K) (hκ_pos : 0 < κ) (hκ_le1 : κ ≤ 1) (hβ_pos : 0 < β)
    (hn_pos : (0 : ℝ) < (n : ℝ))
    (hD_lo : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (D : ℝ))
    (hD_hi : (D : ℝ) ≤ (n : ℝ))
    (hK_ge_inv : 2 / κ ≤ (K : ℝ))
    (hn_κ : 2 / κ ≤ (n : ℝ))
    (hn16 : 2 * (K : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6))
    (hD_ge_4Kβ : 4 * (K : ℝ) / β ≤ (D : ℝ))
    (hD_ge_4K : 4 * (K : ℝ) ≤ (D : ℝ))
    (j : Fin K) :
    let nj := blockSize D K j
    (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (nj : ℝ) ∧
    (nj : ℝ) ≤ (n : ℝ) ∧
    (nj : ℝ) ≤ κ * (n : ℝ) ∧
    (D : ℝ) / (2 * (K : ℝ)) ≤ (nj : ℝ) ∧
    |(D : ℝ) / (K : ℝ) - (nj : ℝ)| ≤ 1 ∧
    1 ≤ β * (nj : ℝ) := by
  dsimp only
  set nj := blockSize D K j
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hdiv_le : (D : ℝ) / (K : ℝ) - 1 ≤ (nj : ℝ) := by
    have h1 : D / K ≤ nj := blockSize_ge_div D K j
    have h2 : (D : ℝ) / (K : ℝ) - 1 ≤ ((D / K : ℕ) : ℝ) := by
      have hdm : D = K * (D / K) + D % K := (Nat.div_add_mod D K).symm
      have hmod : D % K < K := Nat.mod_lt D hK_pos
      have hcast : (D : ℝ) < (K : ℝ) * ((D / K : ℕ) : ℝ) + (K : ℝ) := by
        have : D < K * (D / K) + K := by omega
        exact_mod_cast this
      rw [sub_le_iff_le_add, div_le_iff₀ hK_real_pos]
      linarith
    exact le_trans h2 (Nat.cast_le.mpr h1)
  have hle_div : (nj : ℝ) ≤ (D : ℝ) / (K : ℝ) + 1 := by
    have h1 : nj ≤ D / K + 1 := blockSize_le_div_add_one D K j
    have h2 : ((D / K : ℕ) : ℝ) ≤ (D : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ hK_real_pos]
      have : ((D / K : ℕ) : ℝ) * (K : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.div_mul_le_self D K
      linarith
    have h3 : (nj : ℝ) ≤ ((D / K : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hDK_half : (D : ℝ) / (2 * (K : ℝ)) ≤ (nj : ℝ) := by
    have : 1 ≤ (D : ℝ) / (2 * (K : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have heq : (D : ℝ) / (K : ℝ) - (D : ℝ) / (2 * (K : ℝ)) = (D : ℝ) / (2 * (K : ℝ)) := by ring
    linarith
  have hnj_n12 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (nj : ℝ) := by
    have hprod : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 6) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    have h1 : 2 * (K : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (D : ℝ) := by
      calc 2 * (K : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hn16 (by positivity)
        _ = (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [mul_comm, hprod]
        _ ≤ (D : ℝ) := hD_lo
    have h2 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (D : ℝ) / (2 * (K : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact le_trans h2 hDK_half
  have hnj_κn : (nj : ℝ) ≤ κ * (n : ℝ) := by
    have h1 : (D : ℝ) / (K : ℝ) ≤ (κ / 2) * (n : ℝ) := by
      rw [div_le_iff₀ hK_real_pos]
      have hk : 1 ≤ (κ / 2) * (K : ℝ) := by
        have := (div_le_iff₀ hκ_pos).mp hK_ge_inv
        linarith
      nlinarith
    have h2 : 1 ≤ (κ / 2) * (n : ℝ) := by
      have := (div_le_iff₀ hκ_pos).mp hn_κ
      linarith
    linarith
  have hnj_n : (nj : ℝ) ≤ (n : ℝ) := by nlinarith
  have hβnj : 1 ≤ β * (nj : ℝ) := by
    have : 2 ≤ β * ((D : ℝ) / (2 * (K : ℝ))) := by
      have h1 := (div_le_iff₀ hβ_pos).mp hD_ge_4Kβ
      have h2 : 2 * (2 * (K : ℝ)) ≤ β * (D : ℝ) := by linarith
      have h3 : 2 ≤ (β * (D : ℝ)) / (2 * (K : ℝ)) :=
        (le_div_iff₀ (by positivity)).mpr h2
      simpa [mul_div_assoc] using h3
    nlinarith
  refine ⟨hnj_n12, hnj_n, hnj_κn, hDK_half, ?_, hβnj⟩
  rw [abs_le]
  constructor <;> linarith

end BlockPartition

section MultisetHelpers

variable {V : Type} [DecidableEq V]

lemma multiDeg_add (A B : Multiset (Finset V)) (w : V) :
    multiDeg (A + B) w = multiDeg A w + multiDeg B w := by
  simp [multiDeg, Multiset.filter_add]

lemma multiDeg_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset (Finset V)) (w : V) :
    multiDeg (∑ i ∈ s, f i) w = ∑ i ∈ s, multiDeg (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multiDeg]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, multiDeg_add, ih, Finset.sum_insert ha]

lemma multiDeg_mono {A B : Multiset (Finset V)} (h : A ≤ B) (w : V) :
    multiDeg A w ≤ multiDeg B w :=
  Multiset.card_le_card (Multiset.filter_le_filter _ h)

lemma multiDeg_sub_of_le {A B : Multiset (Finset V)} (h : B ≤ A) (w : V) :
    multiDeg (A - B) w + multiDeg B w = multiDeg A w := by
  rw [← multiDeg_add, Multiset.sub_add_cancel h]

lemma multiset_sub_le_sub_left {A B₁ B₂ : Multiset (Finset V)} (h : B₁ ≤ B₂) :
    A - B₂ ≤ A - B₁ := by
  rw [Multiset.le_iff_count]
  intro e
  simp only [Multiset.count_sub]
  have := Multiset.count_le_of_le e h
  omega

lemma finset_union_val_of_disjoint {A B : Finset (Finset V)} (h : Disjoint A B) :
    (A ∪ B).val = A.val + B.val := by
  ext e
  rw [Multiset.count_add]
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B
  · exact (Finset.disjoint_left.mp h hA hB).elim
  · have hAB : e ∈ A ∪ B := Finset.mem_union_left B hA
    rw [Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_def.mp hAB),
        Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_def.mp hA),
        Multiset.count_eq_zero.mpr (fun h' => hB (Finset.mem_def.mpr h'))]
  · have hAB : e ∈ A ∪ B := Finset.mem_union_right A hB
    rw [Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_def.mp hAB),
        Multiset.count_eq_zero.mpr (fun h' => hA (Finset.mem_def.mpr h')),
        Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_def.mp hB)]
  · have hAB : e ∉ A ∪ B := fun h' => (Finset.mem_union.mp h').elim hA hB
    rw [Multiset.count_eq_zero.mpr (fun h' => hAB (Finset.mem_def.mpr h')),
        Multiset.count_eq_zero.mpr (fun h' => hA (Finset.mem_def.mpr h')),
        Multiset.count_eq_zero.mpr (fun h' => hB (Finset.mem_def.mpr h'))]

lemma sum_val_le_of_pairwise_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Finset (Finset V)} {F : ι → Finset (Finset V)}
    (hsub : ∀ i, F i ⊆ R)
    (hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    (∑ i : ι, (F i).val) ≤ R.val := by
  rw [Multiset.le_iff_count]
  intro e
  rw [Multiset.count_sum']
  by_cases he : ∃ i : ι, e ∈ F i
  · rcases he with ⟨i₀, hi₀⟩
    have heR : e ∈ R := hsub i₀ hi₀
    rw [Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_def.mp heR)]
    have hsum : ∑ i : ι, Multiset.count e (F i).val = Multiset.count e (F i₀).val := by
      apply Finset.sum_eq_single i₀
      · intro i _ hne
        apply Multiset.count_eq_zero.mpr
        intro hi
        exact Finset.disjoint_left.mp (hdisj i i₀ hne) (Finset.mem_def.mpr hi) hi₀
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    rw [hsum, Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_def.mp hi₀)]
  · push_neg at he
    have hsum : ∑ i : ι, Multiset.count e (F i).val = 0 :=
      Finset.sum_eq_zero (fun i _ => Multiset.count_eq_zero.mpr (fun h => he i (Finset.mem_def.mpr h)))
    rw [hsum]
    exact Nat.zero_le _

lemma multiDeg_finset_eq (S : Finset (Finset V)) (w : V) :
    multiDeg S.val w = (S.filter (fun e => w ∈ e)).card := rfl

lemma matching_filter_card_le_one {M : Finset (Finset V)} (hM : IsMatching M) (w : V) :
    (M.filter (fun e => w ∈ e)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e he f hf
  rw [Finset.mem_filter] at he hf
  by_contra hne
  exact Finset.disjoint_left.mp (hM e he.1 f hf.1 hne) he.2 hf.2

lemma matching_deg_le_indicator {M : Finset (Finset V)} (hM : IsMatching M) (w : V) :
    (M.filter (fun e => w ∈ e)).card ≤ if w ∈ vertsOf M then 1 else 0 := by
  split_ifs with hw
  · exact matching_filter_card_le_one hM w
  · suffices h : M.filter (fun e => w ∈ e) = ∅ by simp [h]
    ext e
    simp only [Finset.mem_filter, Finset.not_mem_empty, iff_false, not_and]
    intro he hwe
    exact hw (Finset.mem_biUnion.mpr ⟨e, he, hwe⟩)

lemma mem_vertsOf_iff (M : Finset (Finset V)) (w : V) :
    w ∈ vertsOf M ↔ ∃ e ∈ M, w ∈ e := by
  simp [vertsOf]

lemma count_le_one_of_mem_multiGraphPart {H : Multiset (Finset V)}
    (hH : IsLinearMultiHypergraph H) {e : Finset V} (he : e ∈ multiGraphPart H) :
    H.count e ≤ 1 := by
  have he' : e ∈ H ∧ e.card = 2 := by
    simpa [multiGraphPart] using he
  exact hH.1 e he'.1 (by omega)

lemma disjoint_of_add_le_linear {H : Multiset (Finset V)} (hH : IsLinearMultiHypergraph H)
    {R : Finset (Finset V)} (hR : R ⊆ multiGraphPart H)
    {A : Multiset (Finset V)} (hle : A + R.val ≤ H) :
    ∀ e ∈ R, e ∉ A := by
  intro e heR heA
  have hcH : H.count e ≤ 1 := count_le_one_of_mem_multiGraphPart hH (hR heR)
  have hcle : (A + R.val).count e ≤ H.count e := Multiset.count_le_of_le e hle
  rw [Multiset.count_add] at hcle
  have h1 : 1 ≤ A.count e := Multiset.one_le_count_iff_mem.mpr heA
  have h2 : 1 ≤ R.val.count e := Multiset.one_le_count_iff_mem.mpr (Finset.mem_def.mp heR)
  omega

lemma sum_val_eq_biUnion_val_of_le_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Multiset (Finset V)} (hH : IsLinearMultiHypergraph H)
    {R : Finset (Finset V)} (hR : R ⊆ multiGraphPart H)
    {F : ι → Finset (Finset V)}
    (hFsub : ∀ i, F i ⊆ R) (hFle : (∑ i : ι, (F i).val) ≤ H) :
    (∑ i : ι, (F i).val) = (Finset.univ.biUnion F).val := by
  ext e
  by_cases he : e ∈ Finset.univ.biUnion F
  · have heR : e ∈ R := by
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
      exact hFsub i hi
    have hle1 : (∑ i : ι, (F i).val).count e ≤ 1 :=
      le_trans (Multiset.count_le_of_le e hFle) (count_le_one_of_mem_multiGraphPart hH (hR heR))
    have hge1 : 1 ≤ (∑ i : ι, (F i).val).count e := by
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
      rw [Multiset.count_sum']
      have hsingle : 1 ≤ (F i).val.count e :=
        Multiset.one_le_count_iff_mem.mpr (Finset.mem_def.mp hi)
      exact le_trans hsingle
        (Finset.single_le_sum (f := fun x => Multiset.count e (F x).val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    have hRhs : (Finset.univ.biUnion F).val.count e = 1 :=
      Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_def.mp he)
    omega
  · have hRhs : (Finset.univ.biUnion F).val.count e = 0 :=
      Multiset.count_eq_zero.mpr (fun h => he (Finset.mem_def.mpr h))
    rw [hRhs, Multiset.count_sum']
    apply Finset.sum_eq_zero
    intro i _
    apply Multiset.count_eq_zero.mpr
    intro hi
    exact he (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_def.mpr hi⟩)

end MultisetHelpers

section AbsorberAndFamilyHelpers

variable {V : Type} [Fintype V] [DecidableEq V]

lemma nbrs_subset_of_subset {R₁ R₂ : Finset (Finset V)} (h : R₁ ⊆ R₂) (v : V) :
    nbrs R₁ v ⊆ nbrs R₂ v := by
  intro u hu
  simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact ⟨hu.1, h hu.2⟩

lemma card_nbrs_sdiff_le {R₁ R₂ : Finset (Finset V)} (v : V) :
    (nbrs R₂ v \ nbrs R₁ v).card ≤ ((R₂ \ R₁).filter (fun e => v ∈ e)).card := by
  let f : V → Finset V := fun u => {v, u}
  have hinj : Set.InjOn f ↑(nbrs R₂ v \ nbrs R₁ v) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, Finset.mem_sdiff] at hu₁ hu₂
    have hu₁ne : u₁ ≠ v := (Finset.mem_filter.mp hu₁.1).2.1
    have hmem : u₁ ∈ f u₂ := by
      rw [← heq]
      simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact (hu₁ne rfl).elim
    · rfl
  have himg : (nbrs R₂ v \ nbrs R₁ v).image f ⊆ (R₂ \ R₁).filter (fun e => v ∈ e) := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
    simp only [Finset.mem_sdiff, nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Finset.mem_filter, Finset.mem_sdiff, f]
    exact ⟨⟨hu.1.2, fun h1 => hu.2 ⟨hu.1.1, h1⟩⟩, by simp⟩
  calc (nbrs R₂ v \ nbrs R₁ v).card
      = ((nbrs R₂ v \ nbrs R₁ v).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((R₂ \ R₁).filter (fun e => v ∈ e)).card := Finset.card_le_card himg

/-- Observation 7.4: deleting at most `γ n` edges per vertex from a `(ρ, γ, ξ, ε)`-absorber `R`
yields a `(ρ, 10 * (γ / 4), ξ, ε)`-absorber `R'`. -/
lemma isAbsorber_of_sdiff_deg_le {ρ γ ξ ε : ℝ} (_hγ : 0 ≤ γ)
    {H : Multiset (Finset V)} {Fam : Finset (Finset V)}
    {R R' : Finset (Finset V)}
    (habs : IsAbsorber ρ γ ξ ε H Fam R)
    (hsub : R' ⊆ R)
    (hdeg : ∀ v : V, (((R \ R').filter (fun e => v ∈ e)).card : ℝ) ≤ γ * (Fintype.card V : ℝ)) :
    IsAbsorber ρ (10 * (γ / 4)) ξ ε H Fam R' := by
  rcases habs with ⟨hRG', htyp, hreg⟩
  refine ⟨Finset.Subset.trans hsub hRG', ?_, ?_⟩
  · intro X hX v
    have ⟨ht1, ht2⟩ := htyp X hX v
    have hnsub : nbrs R' v ⊆ nbrs R v := nbrs_subset_of_subset hsub v
    have hdiff_le : ((nbrs R v \ nbrs R' v).card : ℝ) ≤ γ * (Fintype.card V : ℝ) :=
      le_trans (Nat.cast_le.mpr (card_nbrs_sdiff_le v)) (hdeg v)
    constructor
    · have h1 : nbrs R' v ∩ X ⊆ nbrs R v ∩ X := Finset.inter_subset_inter_right hnsub
      have h2 : (nbrs R v ∩ X) \ (nbrs R' v ∩ X) ⊆ nbrs R v \ nbrs R' v := by
        intro u hu
        simp only [Finset.mem_sdiff, Finset.mem_inter] at hu ⊢
        exact ⟨hu.1.1, fun h' => hu.2 ⟨h', hu.1.2⟩⟩
      have hcard_le1 : (nbrs R' v ∩ X).card ≤ (nbrs R v ∩ X).card := Finset.card_le_card h1
      have hcard_eq : (nbrs R v ∩ X).card =
          (nbrs R' v ∩ X).card + ((nbrs R v ∩ X) \ (nbrs R' v ∩ X)).card := by
        rw [Finset.card_sdiff h1]
        omega
      have hdiff_inter : (((nbrs R v ∩ X) \ (nbrs R' v ∩ X)).card : ℝ) ≤
          γ * (Fintype.card V : ℝ) :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card h2)) hdiff_le
      have hcast : ((nbrs R v ∩ X).card : ℝ) =
          ((nbrs R' v ∩ X).card : ℝ) + (((nbrs R v ∩ X) \ (nbrs R' v ∩ X)).card : ℝ) := by
        exact_mod_cast hcard_eq
      rw [abs_le] at ht1 ⊢
      constructor <;> linarith
    · have h1 : nbrs R' v \ X ⊆ nbrs R v \ X := Finset.sdiff_subset_sdiff hnsub Finset.Subset.rfl
      have h2 : (nbrs R v \ X) \ (nbrs R' v \ X) ⊆ nbrs R v \ nbrs R' v := by
        intro u hu
        simp only [Finset.mem_sdiff] at hu ⊢
        exact ⟨hu.1.1, fun h' => hu.2 ⟨h', hu.1.2⟩⟩
      have hcard_le1 : (nbrs R' v \ X).card ≤ (nbrs R v \ X).card := Finset.card_le_card h1
      have hcard_eq : (nbrs R v \ X).card =
          (nbrs R' v \ X).card + ((nbrs R v \ X) \ (nbrs R' v \ X)).card := by
        rw [Finset.card_sdiff h1]
        omega
      have hdiff_sdiff : (((nbrs R v \ X) \ (nbrs R' v \ X)).card : ℝ) ≤
          γ * (Fintype.card V : ℝ) :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card h2)) hdiff_le
      have hcast : ((nbrs R v \ X).card : ℝ) =
          ((nbrs R' v \ X).card : ℝ) + (((nbrs R v \ X) \ (nbrs R' v \ X)).card : ℝ) := by
        exact_mod_cast hcard_eq
      rw [abs_le] at ht2 ⊢
      constructor <;> linarith
  · intro S T hdisj hS hT
    have hle : ((crossEdges (incidentSubgraph (multiGraphPart H)
        (highDegVerts (multiGraphPart H) ε (Fintype.card V))) S T ∩ R').card : ℝ) ≤
        ((crossEdges (incidentSubgraph (multiGraphPart H)
        (highDegVerts (multiGraphPart H) ε (Fintype.card V))) S T ∩ R).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left hsub))
    exact le_trans hle (hreg S T hdisj hS hT)

lemma card_absorberFam_union_le (R : Finset (Finset V)) (U S : Finset V) :
    (absorberFam R U ∪ {U, S}).card ≤ 2 * Fintype.card V + 2 := by
  have h1 : (absorberFam R U).card ≤ 2 * U.card := by
    unfold absorberFam
    calc ((U.image (fun u => nbrs R u ∩ U)) ∪ (U.image (fun u => nbrs R u \ U))).card
        ≤ (U.image (fun u => nbrs R u ∩ U)).card + (U.image (fun u => nbrs R u \ U)).card :=
          Finset.card_union_le _ _
      _ ≤ U.card + U.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * U.card := by ring
  have hU : U.card ≤ Fintype.card V := Finset.card_le_univ U
  have h2 : ({U, S} : Finset (Finset V)).card ≤ 2 := Finset.card_le_two
  calc (absorberFam R U ∪ {U, S}).card
      ≤ (absorberFam R U).card + ({U, S} : Finset (Finset V)).card := Finset.card_union_le _ _
    _ ≤ 2 * Fintype.card V + 2 := by omega

lemma two_mul_add_two_le_rpow_log {n : ℕ} (hn : 100 ≤ n) :
    (2 * (n : ℝ) + 2) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : (3 : ℝ) ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp 3 ≤ (n : ℝ) := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hpow : (Real.exp 1) ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith
    exact (Real.le_log_iff_exp_le hn_pos).mpr hexp
  have hrpow : (n : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hlog
  have hcube : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) * (n : ℝ) * (n : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [hcube] at hrpow
  nlinarith

end AbsorberAndFamilyHelpers

section InductiveStep

variable {V : Type} [Fintype V] [DecidableEq V]

/-- State maintained across the `K` inductive blocks of Lemma 8.2. -/
structure BlockState (H : Multiset (Finset V)) (R : Finset (Finset V))
    (U S : Finset V) (D K : ℕ) (Hpart : Fin K → Multiset (Finset V))
    (M : ∀ j : Fin K, Fin (blockSize D K j) → Finset (Finset V))
    (γ ε : ℝ) (m : ℕ) (hm : m ≤ K) where
  N : ∀ (j : Fin K), j.val < m → Fin (blockSize D K j) → Finset (Finset V)
  Rused : ∀ (j : Fin K), j.val < m → Finset (Finset V)
  isMatching : ∀ j (hj : j.val < m) c, IsMatching (N j hj c)
  supM : ∀ j (hj : j.val < m) c, M j c ⊆ N j hj c
  Rused_sub : ∀ j (hj : j.val < m), Rused j hj ⊆ R
  Rused_disj : ∀ j₁ (hj₁ : j₁.val < m) j₂ (hj₂ : j₂.val < m),
    j₁ ≠ j₂ → Disjoint (Rused j₁ hj₁) (Rused j₂ hj₂)
  diff_le : ∀ j (hj : j.val < m),
    (∑ c : Fin (blockSize D K j), (N j hj c \ M j c).val) ≤ Hpart j + (Rused j hj).val
  R_deg : ∀ j (hj : j.val < m) (w : V),
    (((Rused j hj).filter (fun e => w ∈ e)).card : ℝ) ≤ γ * (blockSize D K j : ℝ)
  R_only_in_Rused : ∀ j (hj : j.val < m) c e, e ∈ R → e ∈ N j hj c → e ∈ Rused j hj
  Hrem_deg : ∀ j (hj : j.val < m) (w : V),
    (multiDeg (Hpart j - ∑ c : Fin (blockSize D K j), (N j hj c \ M j c).val) w : ℝ) ≤
      γ * (blockSize D K j : ℝ)
  cov :
    if (U.card : ℝ) ≤ (1 - 2 * ε) * (Fintype.card V : ℝ) then
      ∀ j (hj : j.val < m) c, U ⊆ vertsOf (N j hj c)
    else
      (∀ u ∈ U, (Finset.univ.filter (fun p : (Σ j : {j : Fin K // j.val < m},
          Fin (blockSize D K j.1)) => u ∉ vertsOf (N p.1.1 p.1.2 p.2))).card ≤ 1) ∧
      (∀ j (hj : j.val < m) c,
        (U \ vertsOf (N j hj c)).card ≤ 1 ∧ U \ vertsOf (N j hj c) ⊆ S)

/-- Base case `m = 0` of the induction. -/
def initBlockState (H : Multiset (Finset V)) (R : Finset (Finset V))
    (U S : Finset V) (D K : ℕ) (Hpart : Fin K → Multiset (Finset V))
    (M : ∀ j : Fin K, Fin (blockSize D K j) → Finset (Finset V))
    (γ ε : ℝ) : BlockState H R U S D K Hpart M γ ε 0 (Nat.zero_le K) where
  N := fun _ hj => (Nat.not_lt_zero _ hj).elim
  Rused := fun _ hj => (Nat.not_lt_zero _ hj).elim
  isMatching := fun _ hj => (Nat.not_lt_zero _ hj).elim
  supM := fun _ hj => (Nat.not_lt_zero _ hj).elim
  Rused_sub := fun _ hj => (Nat.not_lt_zero _ hj).elim
  Rused_disj := fun _ hj => (Nat.not_lt_zero _ hj).elim
  diff_le := fun _ hj => (Nat.not_lt_zero _ hj).elim
  R_deg := fun _ hj => (Nat.not_lt_zero _ hj).elim
  R_only_in_Rused := fun _ hj => (Nat.not_lt_zero _ hj).elim
  Hrem_deg := fun _ hj => (Nat.not_lt_zero _ hj).elim
  cov := by
    split_ifs
    · intro _ hj; exact (Nat.not_lt_zero _ hj).elim
    · refine ⟨fun u _ => ?_, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
      have hemp : IsEmpty (Σ j : {j : Fin K // j.val < 0}, Fin (blockSize D K j.1)) :=
        ⟨fun p => Nat.not_lt_zero _ p.1.2⟩
      simp

omit [Fintype V] in
/-- Helper bounding the leftover degree and reservoir usage in a single block. -/
lemma block_degree_bounds
    {γ κ β' : ℝ} (hγ_pos : 0 < γ) (hκ_pos : 0 < κ) (hβ'_pos : 0 < β')
    (hκ_γ : κ ≤ γ / 16) (hβ'_γ : β' ≤ γ / 4) (hβ'_q : β' ≤ 1 / 4)
    {nj : ℕ} {Hpart : Multiset (Finset V)}
    {M0 N' Nj : Fin nj → Finset (Finset V)}
    {Rj0 : Finset (Finset V)}
    (hHpart_deg : ∀ w : V, |(multiDeg Hpart w : ℝ) - (nj : ℝ)| ≤ β' * (nj : ℝ))
    (hN'match : ∀ c, IsMatching (N' c))
    (hNjmatch : ∀ c, IsMatching (Nj c))
    (hN'le : (∑ c : Fin nj, (N' c \ M0 c).val) ≤ Hpart)
    (hN'sub : ∀ c, N' c ⊆ Nj c)
    (hRj0_sum : (∑ c : Fin nj, (Nj c \ N' c).val) = Rj0.val)
    (hN'rem : ∀ w : V,
      (multiDeg (Hpart - ∑ c : Fin nj, (N' c \ M0 c).val) w : ℝ) ≤
        (γ / 4) * (multiDeg Hpart w : ℝ) + κ * max (multiDeg Hpart w : ℝ) (nj : ℝ)) :
    (∀ w : V, (multiDeg (Hpart - ∑ c : Fin nj, (Nj c \ M0 c).val) w : ℝ) ≤ γ * (nj : ℝ)) ∧
    (∀ w : V, ((Rj0.filter (fun e => w ∈ e)).card : ℝ) ≤ γ * (nj : ℝ)) := by
  have hnj_nn : (0 : ℝ) ≤ (nj : ℝ) := Nat.cast_nonneg nj
  have hrem_N' : ∀ w : V,
      (multiDeg (Hpart - ∑ c : Fin nj, (N' c \ M0 c).val) w : ℝ) ≤ (γ / 2) * (nj : ℝ) := by
    intro w
    have h1 := hN'rem w
    have hdeg_up : (multiDeg Hpart w : ℝ) ≤ (1 + β') * (nj : ℝ) := by
      have := (abs_le.mp (hHpart_deg w)).2
      linarith
    have hmax_le : max (multiDeg Hpart w : ℝ) (nj : ℝ) ≤ (1 + β') * (nj : ℝ) :=
      max_le hdeg_up (by nlinarith)
    calc (multiDeg (Hpart - ∑ c : Fin nj, (N' c \ M0 c).val) w : ℝ)
        ≤ (γ / 4) * (multiDeg Hpart w : ℝ) + κ * max (multiDeg Hpart w : ℝ) (nj : ℝ) := h1
      _ ≤ (γ / 4) * ((1 + β') * (nj : ℝ)) + κ * ((1 + β') * (nj : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hdeg_up (by linarith : 0 ≤ γ / 4)
          have := mul_le_mul_of_nonneg_left hmax_le hκ_pos.le
          linarith
      _ = (γ / 4 + κ) * (1 + β') * (nj : ℝ) := by ring
      _ ≤ (γ / 2) * (nj : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hnj_nn
          nlinarith
  constructor
  · intro w
    have hle_sum : (∑ c : Fin nj, (N' c \ M0 c).val) ≤ ∑ c : Fin nj, (Nj c \ M0 c).val :=
      Finset.sum_le_sum (fun c _ => (Multiset.le_iff_subset (Finset.nodup _)).mpr (fun e he =>
        Finset.mem_def.mp (Finset.sdiff_subset_sdiff (hN'sub c) Finset.Subset.rfl (Finset.mem_def.mpr he))))
    have hsub_le : Hpart - ∑ c : Fin nj, (Nj c \ M0 c).val ≤
        Hpart - ∑ c : Fin nj, (N' c \ M0 c).val :=
      multiset_sub_le_sub_left hle_sum
    have hm_le : (multiDeg (Hpart - ∑ c : Fin nj, (Nj c \ M0 c).val) w : ℝ) ≤
        (multiDeg (Hpart - ∑ c : Fin nj, (N' c \ M0 c).val) w : ℝ) :=
      Nat.cast_le.mpr (multiDeg_mono hsub_le w)
    exact le_trans hm_le (le_trans (hrem_N' w) (by nlinarith))
  · intro w
    have hcov_card :
        (multiDeg Hpart w : ℝ) -
          (multiDeg (Hpart - ∑ c : Fin nj, (N' c \ M0 c).val) w : ℝ) ≤
        ((Finset.univ.filter (fun c : Fin nj => w ∈ vertsOf (N' c))).card : ℝ) := by
      have hsub_eq : multiDeg (Hpart - ∑ c : Fin nj, (N' c \ M0 c).val) w +
          multiDeg (∑ c : Fin nj, (N' c \ M0 c).val) w = multiDeg Hpart w :=
        multiDeg_sub_of_le hN'le w
      have hdeg_used : multiDeg (∑ c : Fin nj, (N' c \ M0 c).val) w ≤
          (Finset.univ.filter (fun c : Fin nj => w ∈ vertsOf (N' c))).card := by
        rw [multiDeg_sum, Finset.card_filter]
        apply Finset.sum_le_sum
        intro c _
        have hle1 : multiDeg (N' c \ M0 c).val w ≤ multiDeg (N' c).val w :=
          multiDeg_mono ((Multiset.le_iff_subset (Finset.nodup _)).mpr (fun e he =>
            Finset.mem_def.mp (Finset.sdiff_subset (Finset.mem_def.mpr he)))) w
        exact le_trans hle1 (matching_deg_le_indicator (hN'match c) w)
      have hcast1 : (multiDeg (Hpart - ∑ c : Fin nj, (N' c \ M0 c).val) w : ℝ) +
          (multiDeg (∑ c : Fin nj, (N' c \ M0 c).val) w : ℝ) = (multiDeg Hpart w : ℝ) := by
        exact_mod_cast hsub_eq
      have hcast2 : (multiDeg (∑ c : Fin nj, (N' c \ M0 c).val) w : ℝ) ≤
          ((Finset.univ.filter (fun c : Fin nj => w ∈ vertsOf (N' c))).card : ℝ) := by
        exact_mod_cast hdeg_used
      linarith
    have hdeg_lo : (1 - β') * (nj : ℝ) ≤ (multiDeg Hpart w : ℝ) := by
      have := (abs_le.mp (hHpart_deg w)).1
      linarith
    have hmiss_le : ((Finset.univ.filter (fun c : Fin nj => w ∉ vertsOf (N' c))).card : ℝ) ≤
        γ * (nj : ℝ) := by
      have hcompl : (Finset.univ.filter (fun c : Fin nj => w ∈ vertsOf (N' c))).card +
          (Finset.univ.filter (fun c : Fin nj => w ∉ vertsOf (N' c))).card = nj := by
        rw [Finset.filter_card_add_filter_neg_card_eq_card, Finset.card_univ, Fintype.card_fin]
      have hcompl_r : ((Finset.univ.filter (fun c : Fin nj => w ∈ vertsOf (N' c))).card : ℝ) +
          ((Finset.univ.filter (fun c : Fin nj => w ∉ vertsOf (N' c))).card : ℝ) = (nj : ℝ) := by
        exact_mod_cast hcompl
      have := hrem_N' w
      nlinarith
    have hRcard_le : (Rj0.filter (fun e => w ∈ e)).card ≤
        (Finset.univ.filter (fun c : Fin nj => w ∉ vertsOf (N' c))).card := by
      have heq : (Rj0.filter (fun e => w ∈ e)).card =
          ∑ c : Fin nj, ((Nj c \ N' c).filter (fun e => w ∈ e)).card := by
        have hdeg_eq : multiDeg (∑ c : Fin nj, (Nj c \ N' c).val) w = multiDeg Rj0.val w :=
          congrArg (fun M => multiDeg M w) hRj0_sum
        rw [multiDeg_sum] at hdeg_eq
        simpa [multiDeg_finset_eq] using hdeg_eq.symm
      rw [heq, Finset.card_filter]
      apply Finset.sum_le_sum
      intro c _
      by_cases hcov : w ∈ vertsOf (N' c)
      · rw [if_neg (not_not.mpr hcov)]
        suffices hemp : (Nj c \ N' c).filter (fun e => w ∈ e) = ∅ by simp [hemp]
        ext e
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.not_mem_empty, iff_false, not_and]
        intro ⟨heNj, heNotN'⟩ hwe
        rcases (mem_vertsOf_iff (N' c) w).mp hcov with ⟨f, hfN', hwf⟩
        have hfNj : f ∈ Nj c := hN'sub c hfN'
        have hne : e ≠ f := fun h => heNotN' (h ▸ hfN')
        exact Finset.disjoint_left.mp (hNjmatch c e heNj f hfNj hne) hwe hwf
      · rw [if_pos hcov]
        have hsub1 : (Nj c \ N' c).filter (fun e => w ∈ e) ⊆ (Nj c).filter (fun e => w ∈ e) :=
          Finset.filter_subset_filter _ Finset.sdiff_subset
        exact le_trans (Finset.card_le_card hsub1) (matching_filter_card_le_one (hNjmatch c) w)
    exact le_trans (Nat.cast_le.mpr hRcard_le) hmiss_le

/-- Single inductive step advancing `BlockState` from `m` to `m + 1`. -/
lemma stepBlockState
    {ρ ε γ κ ξ β' : ℝ}
    (hγ_pos : 0 < γ) (hκ_pos : 0 < κ) (hβ'_pos : 0 < β') (hε_q : ε ≤ 1 / 4)
    (hκ_γ : κ ≤ γ / 16) (hβ'_γ : β' ≤ γ / 4) (hβ'_q : β' ≤ 1 / 4)
    {n D K m : ℕ} (hm : m < K) (hK_pos : 0 < K) (hn_100 : 100 ≤ n)
    (hcard : Fintype.card V = n) (hD_hi : (D : ℝ) ≤ (n : ℝ))
    {H : Multiset (Finset V)} (hH : IsLinearMultiHypergraph H)
    {R : Finset (Finset V)} (hRG : R ⊆ multiGraphPart H)
    {Fam : Finset (Finset V)}
    (hUFam : highDegVerts (multiGraphPart H) ε n ∈ Fam)
    (hunivFam : Finset.univ ∈ Fam)
    (hRabs : IsAbsorber ρ γ ξ ε H Fam R)
    {S : Finset V} (hSU : S ⊆ highDegVerts (multiGraphPart H) ε n)
    (hS_card : (1 - 2 * ε) * (n : ℝ) < ((highDegVerts (multiGraphPart H) ε n).card : ℝ) →
      (D : ℝ) + γ * (n : ℝ) ≤ (S.card : ℝ))
    {Hpart : Fin K → Multiset (Finset V)}
    {Mblk : ∀ j : Fin K, Fin (blockSize D K j) → Finset (Finset V)}
    (hR_disj_M : ∀ j c, Disjoint (Mblk j c) R)
    (hR_disj_Hpart : ∀ j, ∀ e ∈ R, e ∉ Hpart j)
    (hHpart_deg_nj : ∀ w : V,
      |(multiDeg (Hpart ⟨m, hm⟩) w : ℝ) - (blockSize D K ⟨m, hm⟩ : ℝ)| ≤
        β' * (blockSize D K ⟨m, hm⟩ : ℝ))
    (h77_inst :
      ∀ Rcur : Finset (Finset V), Rcur ⊆ multiGraphPart H →
        ((highDegVerts (multiGraphPart H) ε n).card : ℝ) ≤ (n : ℝ) / 100 →
        ∀ N' : Fin (blockSize D K ⟨m, hm⟩) → Finset (Finset V),
          IsEdgeDisjointMatchings H N' →
          (∀ c, IsAbsorbableByPseudo ρ ε (γ / 4) κ ξ H (N' c) Rcur ∅) →
          ∃ Nj : Fin (blockSize D K ⟨m, hm⟩) → Finset (Finset V),
            IsEdgeDisjointMatchings H Nj ∧
            (∀ c, N' c ⊆ Nj c ∧ Nj c \ N' c ⊆ Rcur) ∧
            PerfectCoverage (highDegVerts (multiGraphPart H) ε n) Nj)
    (h78_inst :
      ∀ Rcur : Finset (Finset V), Rcur ⊆ multiGraphPart H →
        (n : ℝ) / 100 ≤ ((highDegVerts (multiGraphPart H) ε n).card : ℝ) →
        ∀ Scur : Finset V, Scur ⊆ highDegVerts (multiGraphPart H) ε n →
          ((1 - 2 * ε) * (n : ℝ) < ((highDegVerts (multiGraphPart H) ε n).card : ℝ) →
            (γ / 4) * (n : ℝ) ≤ (Scur.card : ℝ)) →
        ∀ N' : Fin (blockSize D K ⟨m, hm⟩) → Finset (Finset V),
          IsEdgeDisjointMatchings H N' →
          (∀ c, IsAbsorbableByPseudo ρ ε (γ / 4) κ ξ H (N' c) Rcur Scur) →
          ∃ Nj : Fin (blockSize D K ⟨m, hm⟩) → Finset (Finset V),
            IsEdgeDisjointMatchings H Nj ∧
            (∀ c, N' c ⊆ Nj c ∧ Nj c \ N' c ⊆ Rcur) ∧
            (if ((highDegVerts (multiGraphPart H) ε n).card : ℝ) ≤ (1 - 2 * ε) * (n : ℝ)
             then PerfectCoverage (highDegVerts (multiGraphPart H) ε n) Nj
             else NearlyPerfectCoverage (highDegVerts (multiGraphPart H) ε n) Scur Nj))
    (hnib_inst :
      ∀ FV : Finset (Finset V), (FV.card : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) →
        ∃ N' : Fin (blockSize D K ⟨m, hm⟩) → Finset (Finset V),
          IsEdgeDisjointMatchings H N' ∧
          (∀ c, Mblk ⟨m, hm⟩ c ⊆ N' c) ∧
          (∑ c : Fin (blockSize D K ⟨m, hm⟩), (N' c \ Mblk ⟨m, hm⟩ c).val) ≤ Hpart ⟨m, hm⟩ ∧
          (∀ c, IsPseudorandomMatching (γ / 4) κ FV (N' c)) ∧
          (∀ w : V,
            (multiDeg (Hpart ⟨m, hm⟩ -
              ∑ c : Fin (blockSize D K ⟨m, hm⟩), (N' c \ Mblk ⟨m, hm⟩ c).val) w : ℝ) ≤
              (γ / 4) * (multiDeg (Hpart ⟨m, hm⟩) w : ℝ) +
                κ * max (multiDeg (Hpart ⟨m, hm⟩) w : ℝ) (blockSize D K ⟨m, hm⟩ : ℝ)))
    (st : BlockState H R (highDegVerts (multiGraphPart H) ε n) S D K Hpart Mblk γ ε m (Nat.le_of_lt hm)) :
    Nonempty (BlockState H R (highDegVerts (multiGraphPart H) ε n) S D K Hpart Mblk γ ε (m + 1) hm) := by
  let U := highDegVerts (multiGraphPart H) ε n
  let j0 : Fin K := ⟨m, hm⟩
  set nj := blockSize D K j0
  let Rprev : Finset (Finset V) :=
    Finset.univ.biUnion (fun j : {j : Fin K // j.val < m} => st.Rused j.1 j.2)
  let Rcur : Finset (Finset V) := R \ Rprev
  let Sprev : Finset V :=
    Finset.univ.biUnion (fun p : (Σ j : {j : Fin K // j.val < m},
      Fin (blockSize D K j.1)) => U \ vertsOf (st.N p.1.1 p.1.2 p.2))
  let Scur : Finset V := S \ Sprev
  have hRcur_sub : Rcur ⊆ R := Finset.sdiff_subset
  have hRcur_G : Rcur ⊆ multiGraphPart H := Finset.Subset.trans hRcur_sub hRG
  have hRdiff_deg : ∀ v : V,
      (((R \ Rcur).filter (fun e => v ∈ e)).card : ℝ) ≤ γ * (Fintype.card V : ℝ) := by
    intro v
    have hsub_prev : R \ Rcur ⊆ Rprev := by
      intro e he
      simp only [Rcur, Finset.mem_sdiff, not_and, not_not] at he
      exact he.2 he.1
    have hfilt : (R \ Rcur).filter (fun e => v ∈ e) ⊆
        Finset.univ.biUnion (fun j : {j : Fin K // j.val < m} =>
          (st.Rused j.1 j.2).filter (fun e => v ∈ e)) := by
      intro e he
      rw [Finset.mem_filter] at he
      rcases Finset.mem_biUnion.mp (hsub_prev he.1) with ⟨j, _, hj⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hj, he.2⟩⟩
    have hcard_le : ((R \ Rcur).filter (fun e => v ∈ e)).card ≤
        ∑ j : {j : Fin K // j.val < m}, ((st.Rused j.1 j.2).filter (fun e => v ∈ e)).card :=
      le_trans (Finset.card_le_card hfilt) Finset.card_biUnion_le
    have hsum_le : (∑ j : {j : Fin K // j.val < m},
        (((st.Rused j.1 j.2).filter (fun e => v ∈ e)).card : ℝ)) ≤ γ * (D : ℝ) := by
      calc ∑ j : {j : Fin K // j.val < m},
            (((st.Rused j.1 j.2).filter (fun e => v ∈ e)).card : ℝ)
          ≤ ∑ j : {j : Fin K // j.val < m}, γ * (blockSize D K j.1 : ℝ) :=
            Finset.sum_le_sum (fun j _ => st.R_deg j.1 j.2 v)
        _ = γ * ∑ j : {j : Fin K // j.val < m}, (blockSize D K j.1 : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ γ * ∑ j : Fin K, (blockSize D K j : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ hγ_pos.le
            have hnat : ∑ j : {j : Fin K // j.val < m}, blockSize D K j.1 ≤
                ∑ j : Fin K, blockSize D K j := by
              rw [← Finset.sum_subtype (Finset.univ.filter (fun j : Fin K => j.val < m))
                (fun j => by simp)]
              exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
            exact_mod_cast hnat
        _ = γ * (D : ℝ) := by
            congr 1
            exact_mod_cast sum_blockSize hK_pos
    calc (((R \ Rcur).filter (fun e => v ∈ e)).card : ℝ)
        ≤ ∑ j : {j : Fin K // j.val < m},
            (((st.Rused j.1 j.2).filter (fun e => v ∈ e)).card : ℝ) := by
          exact_mod_cast hcard_le
      _ ≤ γ * (D : ℝ) := hsum_le
      _ ≤ γ * (Fintype.card V : ℝ) := by
          rw [hcard]
          exact mul_le_mul_of_nonneg_left hD_hi hγ_pos.le
  have hRcur_abs : IsAbsorber ρ (10 * (γ / 4)) ξ ε H Fam Rcur :=
    isAbsorber_of_sdiff_deg_le hγ_pos.le hRabs hRcur_sub hRdiff_deg
  let FV : Finset (Finset V) := absorberFam Rcur U ∪ {U, Scur}
  have hFV_card : (FV.card : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) := by
    have h1 : (FV.card : ℝ) ≤ 2 * (n : ℝ) + 2 := by
      have := card_absorberFam_union_le Rcur U Scur
      rw [hcard] at this
      exact_mod_cast this
    exact le_trans h1 (two_mul_add_two_le_rpow_log hn_100)
  rcases hnib_inst FV hFV_card with ⟨N', hN'edj, hN'sup, hN'le, hN'pseudo, hN'rem⟩
  have hN'disjR : ∀ c : Fin nj, Disjoint (N' c) R := by
    intro c
    rw [Finset.disjoint_right]
    intro e heR heN'
    by_cases heM : e ∈ Mblk j0 c
    · exact Finset.disjoint_right.mp (hR_disj_M j0 c) heR heM
    · have hediff : e ∈ N' c \ Mblk j0 c := Finset.mem_sdiff.mpr ⟨heN', heM⟩
      have heH : e ∈ Hpart j0 := by
        have hle1 : (N' c \ Mblk j0 c).val ≤ ∑ c' : Fin nj, (N' c' \ Mblk j0 c').val :=
          Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ c)
        exact Multiset.mem_of_le (le_trans hle1 hN'le) (Finset.mem_def.mp hediff)
      exact hR_disj_Hpart j0 e heR heH
  have hN'abs : ∀ c : Fin nj, IsAbsorbableByPseudo ρ ε (γ / 4) κ ξ H (N' c) Rcur Scur := by
    intro c
    refine ⟨⟨Fam, by rw [hcard]; exact hUFam, hunivFam, hRcur_abs⟩,
      ⟨?_, Finset.disjoint_of_subset_right hRcur_sub (hN'disjR c)⟩,
      by rw [hcard]; exact hN'pseudo c⟩
    have hle1 : (N' c).val ≤ ∑ c' : Fin nj, (N' c').val :=
      Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ c)
    exact le_trans hle1 hN'edj.2
  have hNj_exists : ∃ Nj : Fin nj → Finset (Finset V),
      IsEdgeDisjointMatchings H Nj ∧
      (∀ c, N' c ⊆ Nj c ∧ Nj c \ N' c ⊆ Rcur) ∧
      (if (U.card : ℝ) ≤ (1 - 2 * ε) * (n : ℝ) then PerfectCoverage U Nj
       else NearlyPerfectCoverage U Scur Nj) := by
    by_cases hUsmall : (U.card : ℝ) ≤ (n : ℝ) / 100
    · have hUle2ε : (U.card : ℝ) ≤ (1 - 2 * ε) * (n : ℝ) := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hN'abs_empty : ∀ c : Fin nj, IsAbsorbableByPseudo ρ ε (γ / 4) κ ξ H (N' c) Rcur ∅ := by
        intro c
        rcases hN'abs c with ⟨h1, h2, h3⟩
        refine ⟨h1, h2, ?_⟩
        intro X hX
        rcases Finset.mem_union.mp hX with hX' | hX'
        · exact h3 X (Finset.mem_union_left _ hX')
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hX'
          rcases hX' with rfl | rfl
          · exact h3 _ (Finset.mem_union_right _ (by simp))
          · simp only [Finset.empty_sdiff, Finset.card_empty, Nat.cast_zero, mul_zero,
              sub_zero, abs_zero]
            positivity
      rcases h77_inst Rcur hRcur_G hUsmall N' hN'edj hN'abs_empty with
        ⟨Nj, hNj_edj, hNj_sub, hNj_cov⟩
      exact ⟨Nj, hNj_edj, hNj_sub, by rw [if_pos hUle2ε]; exact hNj_cov⟩
    · push_neg at hUsmall
      have hScur_sub : Scur ⊆ U := Finset.Subset.trans Finset.sdiff_subset hSU
      have hScur_card : (1 - 2 * ε) * (n : ℝ) < (U.card : ℝ) → (γ / 4) * (n : ℝ) ≤ (Scur.card : ℝ) := by
        intro hUbig
        have hSbig := hS_card hUbig
        have hcov_big := st.cov
        rw [hcard, if_neg (not_le.mpr hUbig)] at hcov_big
        have hSprev_card : Sprev.card ≤ D := by
          calc Sprev.card
              ≤ ∑ p : (Σ j : {j : Fin K // j.val < m}, Fin (blockSize D K j.1)),
                  (U \ vertsOf (st.N p.1.1 p.1.2 p.2)).card := Finset.card_biUnion_le
            _ ≤ ∑ _p : (Σ j : {j : Fin K // j.val < m}, Fin (blockSize D K j.1)), 1 :=
                Finset.sum_le_sum (fun p _ => (hcov_big.2 p.1.1 p.1.2 p.2).1)
            _ = ∑ j : {j : Fin K // j.val < m}, blockSize D K j.1 := by
                simp [Fintype.card_sigma]
            _ ≤ ∑ j : Fin K, blockSize D K j := by
                rw [← Finset.sum_subtype (Finset.univ.filter (fun j : Fin K => j.val < m))
                  (fun j => by simp)]
                exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
            _ = D := sum_blockSize hK_pos
        have hdiff : (S.card : ℝ) - (Sprev.card : ℝ) ≤ (Scur.card : ℝ) := by
          have h1 : S.card - Sprev.card ≤ (S \ Sprev).card := by
            have hle : (S ∩ Sprev).card ≤ Sprev.card := Finset.card_le_card Finset.inter_subset_right
            have hsd := Finset.card_sdiff_add_card_inter S Sprev
            omega
          by_cases hle : Sprev.card ≤ S.card
          · have : ((S.card - Sprev.card : ℕ) : ℝ) = (S.card : ℝ) - (Sprev.card : ℝ) :=
              Nat.cast_sub hle
            rw [← this]
            exact_mod_cast h1
          · have : (S.card : ℝ) - (Sprev.card : ℝ) ≤ 0 := by
              have : (S.card : ℝ) < (Sprev.card : ℝ) := by exact_mod_cast (not_le.mp hle)
              linarith
            exact le_trans this (Nat.cast_nonneg _)
        have hSp_real : (Sprev.card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hSprev_card
        have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      exact h78_inst Rcur hRcur_G hUsmall.le Scur hScur_sub hScur_card N' hN'edj hN'abs
  rcases hNj_exists with ⟨Nj, hNj_edj, hNj_sub, hNj_cov⟩
  let Rj0 : Finset (Finset V) := Finset.univ.biUnion (fun c : Fin nj => Nj c \ N' c)
  have hRj0_sub_Rcur : Rj0 ⊆ Rcur := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨c, _, hc⟩
    exact (hNj_sub c).2 hc
  have hRj0_sum : (∑ c : Fin nj, (Nj c \ N' c).val) = Rj0.val := by
    apply sum_val_eq_biUnion_val_of_le_linear hH hRG
    · intro c; exact Finset.Subset.trans (hNj_sub c).2 hRcur_sub
    · calc (∑ c : Fin nj, (Nj c \ N' c).val)
          ≤ ∑ c : Fin nj, (Nj c).val :=
            Finset.sum_le_sum (fun c _ => (Multiset.le_iff_subset (Finset.nodup _)).mpr
              (fun e he => Finset.mem_def.mp (Finset.sdiff_subset (Finset.mem_def.mpr he))))
        _ ≤ H := hNj_edj.2
  have ⟨hrem_Nj, hRj0_deg⟩ := block_degree_bounds hγ_pos hκ_pos hβ'_pos hκ_γ hβ'_γ hβ'_q
    hHpart_deg_nj hN'edj.1 hNj_edj.1 hN'le (fun c => (hNj_sub c).1) hRj0_sum hN'rem
  let Nnext : ∀ (j : Fin K), j.val < m + 1 → Fin (blockSize D K j) → Finset (Finset V) :=
    fun j hj =>
      if hlt : j.val < m then st.N j hlt
      else
        have heq : j = j0 := Fin.ext (show j.val = m by omega)
        heq ▸ Nj
  let Rnext : ∀ (j : Fin K), j.val < m + 1 → Finset (Finset V) :=
    fun j hj =>
      if hlt : j.val < m then st.Rused j hlt
      else Rj0
  refine ⟨{
    N := Nnext
    Rused := Rnext
    isMatching := fun j hj c => by
      dsimp only [Nnext]
      split_ifs with hlt
      · exact st.isMatching j hlt c
      · have heq : j = j0 := Fin.ext (show j.val = m by omega)
        subst heq
        exact hNj_edj.1 c
    supM := fun j hj c => by
      dsimp only [Nnext]
      split_ifs with hlt
      · exact st.supM j hlt c
      · have heq : j = j0 := Fin.ext (show j.val = m by omega)
        subst heq
        exact Finset.Subset.trans (hN'sup c) (hNj_sub c).1
    Rused_sub := fun j hj => by
      dsimp only [Rnext]
      split_ifs with hlt
      · exact st.Rused_sub j hlt
      · exact Finset.Subset.trans hRj0_sub_Rcur hRcur_sub
    Rused_disj := fun j₁ hj₁ j₂ hj₂ hne => by
      by_cases h1 : j₁.val < m <;> by_cases h2 : j₂.val < m <;>
        simp only [Rnext, h1, h2, ↓reduceDIte]
      · exact st.Rused_disj j₁ h1 j₂ h2 hne
      · rw [Finset.disjoint_right]
        intro e he2 he1
        exact (Finset.mem_sdiff.mp (hRj0_sub_Rcur he2)).2
          (Finset.mem_biUnion.mpr ⟨⟨j₁, h1⟩, Finset.mem_univ _, he1⟩)
      · rw [Finset.disjoint_left]
        intro e he1 he2
        exact (Finset.mem_sdiff.mp (hRj0_sub_Rcur he1)).2
          (Finset.mem_biUnion.mpr ⟨⟨j₂, h2⟩, Finset.mem_univ _, he2⟩)
      · exact (hne (Fin.ext (by omega))).elim
    diff_le := fun j hj => by
      dsimp only [Nnext, Rnext]
      split_ifs with hlt
      · exact st.diff_le j hlt
      · have heq : j = j0 := Fin.ext (show j.val = m by omega)
        subst heq
        have hsplit : ∀ c : Fin nj,
            (Nj c \ Mblk j0 c).val = (N' c \ Mblk j0 c).val + (Nj c \ N' c).val := by
          intro c
          have hdisj : Disjoint (N' c \ Mblk j0 c) (Nj c \ N' c) := by
            rw [Finset.disjoint_left]
            intro e h1 h2
            exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
          have hunion : (N' c \ Mblk j0 c) ∪ (Nj c \ N' c) = Nj c \ Mblk j0 c := by
            ext e
            simp only [Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨(hNj_sub c).1 h1, h2⟩
              · exact ⟨h1, fun hM => h2 (hN'sup c hM)⟩
            · rintro ⟨h1, h2⟩
              by_cases h3 : e ∈ N' c
              · exact Or.inl ⟨h3, h2⟩
              · exact Or.inr ⟨h1, h3⟩
          rw [← hunion, finset_union_val_of_disjoint hdisj]
        have hsum_eq : (∑ c : Fin nj, (Nj c \ Mblk j0 c).val) =
            (∑ c : Fin nj, (N' c \ Mblk j0 c).val) + Rj0.val := by
          rw [← hRj0_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun c _ => hsplit c)
        rw [hsum_eq]
        exact add_le_add_right hN'le Rj0.val
    R_deg := fun j hj w => by
      dsimp only [Rnext]
      split_ifs with hlt
      · exact st.R_deg j hlt w
      · have heq : j = j0 := Fin.ext (show j.val = m by omega)
        subst heq
        exact hRj0_deg w
    R_only_in_Rused := fun j hj c e heR heN => by
      dsimp only [Nnext, Rnext] at heN ⊢
      split_ifs at heN ⊢ with hlt
      · exact st.R_only_in_Rused j hlt c e heR heN
      · have heq : j = j0 := Fin.ext (show j.val = m by omega)
        subst heq
        have heNotN' : e ∉ N' c := Finset.disjoint_right.mp (hN'disjR c) heR
        exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_sdiff.mpr ⟨heN, heNotN'⟩⟩
    Hrem_deg := fun j hj w => by
      dsimp only [Nnext]
      split_ifs with hlt
      · exact st.Hrem_deg j hlt w
      · have heq : j = j0 := Fin.ext (show j.val = m by omega)
        subst heq
        exact hrem_Nj w
    cov := by
      split_ifs with hUle
      · have hst_cov := st.cov
        rw [if_pos hUle] at hst_cov
        have hUle' : (U.card : ℝ) ≤ (1 - 2 * ε) * (n : ℝ) := by rwa [← hcard]
        rw [if_pos hUle'] at hNj_cov
        intro j hj c
        dsimp only [Nnext]
        split_ifs with hlt
        · exact hst_cov j hlt c
        · have heq : j = j0 := Fin.ext (show j.val = m by omega)
          subst heq
          exact hNj_cov c
      · have hst_cov := st.cov
        rw [if_neg hUle] at hst_cov
        have hUle' : ¬ ((U.card : ℝ) ≤ (1 - 2 * ε) * (n : ℝ)) := by rwa [← hcard]
        rw [if_neg hUle'] at hNj_cov
        refine ⟨?_, ?_⟩
        · intro u hu
          rw [Finset.card_le_one]
          intro p₁ hp₁ p₂ hp₂
          rw [Finset.mem_filter] at hp₁ hp₂
          rcases p₁ with ⟨⟨j₁, hj₁⟩, c₁⟩
          rcases p₂ with ⟨⟨j₂, hj₂⟩, c₂⟩
          dsimp only at hp₁ hp₂
          by_cases h1 : j₁.val < m <;> by_cases h2 : j₂.val < m
          · have hp1' : u ∉ vertsOf (st.N j₁ h1 c₁) := by
              simpa [Nnext, h1] using hp₁.2
            have hp2' : u ∉ vertsOf (st.N j₂ h2 c₂) := by
              simpa [Nnext, h2] using hp₂.2
            have huniq := Finset.card_le_one.mp (hst_cov.1 u hu)
              (⟨⟨j₁, h1⟩, c₁⟩ : Σ j : {j : Fin K // j.val < m}, Fin (blockSize D K j.1))
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1'⟩)
              (⟨⟨j₂, h2⟩, c₂⟩ : Σ j : {j : Fin K // j.val < m}, Fin (blockSize D K j.1))
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2'⟩)
            have hj : j₁ = j₂ := congrArg (fun x => x.1.1) huniq
            subst hj
            have hc : c₁ = c₂ := eq_of_heq (Sigma.mk.inj_iff.mp huniq).2
            subst hc; rfl
          · have hp1' : u ∉ vertsOf (st.N j₁ h1 c₁) := by
              simpa [Nnext, h1] using hp₁.2
            have heq2 : j₂ = j0 := Fin.ext (show j₂.val = m by omega)
            subst heq2
            have hp2' : u ∉ vertsOf (Nj c₂) := by
              simpa [Nnext, h2] using hp₂.2
            have huScur : u ∈ Scur :=
              (hNj_cov.2 c₂).2 (Finset.mem_sdiff.mpr ⟨hu, hp2'⟩)
            have huSprev : u ∈ Sprev :=
              Finset.mem_biUnion.mpr ⟨⟨⟨j₁, h1⟩, c₁⟩, Finset.mem_univ _,
                Finset.mem_sdiff.mpr ⟨hu, hp1'⟩⟩
            exact ((Finset.mem_sdiff.mp huScur).2 huSprev).elim
          · have hp2' : u ∉ vertsOf (st.N j₂ h2 c₂) := by
              simpa [Nnext, h2] using hp₂.2
            have heq1 : j₁ = j0 := Fin.ext (show j₁.val = m by omega)
            subst heq1
            have hp1' : u ∉ vertsOf (Nj c₁) := by
              simpa [Nnext, h1] using hp₁.2
            have huScur : u ∈ Scur :=
              (hNj_cov.2 c₁).2 (Finset.mem_sdiff.mpr ⟨hu, hp1'⟩)
            have huSprev : u ∈ Sprev :=
              Finset.mem_biUnion.mpr ⟨⟨⟨j₂, h2⟩, c₂⟩, Finset.mem_univ _,
                Finset.mem_sdiff.mpr ⟨hu, hp2'⟩⟩
            exact ((Finset.mem_sdiff.mp huScur).2 huSprev).elim
          · have heq1 : j₁ = j0 := Fin.ext (show j₁.val = m by omega)
            have heq2 : j₂ = j0 := Fin.ext (show j₂.val = m by omega)
            subst heq1; subst heq2
            have hp1' : u ∉ vertsOf (Nj c₁) := by
              simpa [Nnext, h1] using hp₁.2
            have hp2' : u ∉ vertsOf (Nj c₂) := by
              simpa [Nnext, h2] using hp₂.2
            have hc : c₁ = c₂ := Finset.card_le_one.mp (hNj_cov.1 u hu)
              c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1'⟩)
              c₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2'⟩)
            subst hc; rfl
        · intro j hj c
          dsimp only [Nnext]
          split_ifs with hlt
          · exact hst_cov.2 j hlt c
          · have heq : j = j0 := Fin.ext (show j.val = m by omega)
            subst heq
            exact ⟨(hNj_cov.2 c).1, Finset.Subset.trans (hNj_cov.2 c).2 Finset.sdiff_subset⟩
  }⟩

/-- Final assembly: transport `BlockState` at `m = K` back along `blockEquiv` to `Fin D`. -/
lemma finishBlockState
    {ε γ : ℝ} {n D K : ℕ} (hK_pos : 0 < K) (hcard : Fintype.card V = n)
    {H H' : Multiset (Finset V)} {R : Finset (Finset V)} {U S : Finset V}
    {Hpart : Fin K → Multiset (Finset V)} (hHpart_sum : ∑ j : Fin K, Hpart j = H')
    {M : Fin D → Finset (Finset V)}
    (hMHR : (∑ i : Fin D, (M i).val) + H' + R.val ≤ H)
    (stK : BlockState H R U S D K Hpart
      (fun j c => M (blockEquiv hK_pos ⟨j, c⟩)) γ ε K (le_refl K)) :
    ∃ N : Fin D → Finset (Finset V),
      IsEdgeDisjointMatchings H N ∧
      (∀ i, M i ⊆ N i) ∧
      (∑ i : Fin D, (N i \ M i).val) ≤ H' + R.val ∧
      (∀ w : V,
        (((R.filter (fun e => w ∈ e)).filter (fun e => ∃ i, e ∈ N i)).card : ℝ) ≤ γ * (D : ℝ) ∧
        ((multiDeg (H' - ∑ i : Fin D, (N i \ M i).val) w : ℕ) : ℝ) ≤ γ * (D : ℝ)) ∧
      (if (U.card : ℝ) ≤ (1 - 2 * ε) * (n : ℝ) then PerfectCoverage U N
       else NearlyPerfectCoverage U S N) := by
  let eqv := blockEquiv (D := D) (K := K) hK_pos
  let Mblk : ∀ j : Fin K, Fin (blockSize D K j) → Finset (Finset V) :=
    fun j c => M (eqv ⟨j, c⟩)
  let Nfin : Fin D → Finset (Finset V) := fun i =>
    let p := eqv.symm i
    stK.N p.1 p.1.isLt p.2
  have hsupM : ∀ i : Fin D, M i ⊆ Nfin i := by
    intro i
    have h1 := stK.supM (eqv.symm i).1 (eqv.symm i).1.isLt (eqv.symm i).2
    have h2 : eqv ⟨(eqv.symm i).1, (eqv.symm i).2⟩ = i := eqv.apply_symm_apply i
    change M (eqv ⟨(eqv.symm i).1, (eqv.symm i).2⟩) ⊆ Nfin i at h1
    rwa [h2] at h1
  have hrew_diff : (∑ i : Fin D, (Nfin i \ M i).val) =
      ∑ j : Fin K, ∑ c : Fin (blockSize D K j), (stK.N j j.isLt c \ Mblk j c).val := by
    rw [← sum_sigma_univ (f := fun p : (Σ j : Fin K, Fin (blockSize D K j)) =>
      (stK.N p.1 p.1.isLt p.2 \ Mblk p.1 p.2).val)]
    exact (Equiv.sum_comp eqv (fun i => (Nfin i \ M i).val)).symm.trans (by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      cases p with | mk j c =>
      have hp : eqv.symm (eqv ⟨j, c⟩) = ⟨j, c⟩ := eqv.symm_apply_apply ⟨j, c⟩
      change ((let q := eqv.symm (eqv ⟨j, c⟩); stK.N q.1 q.1.isLt q.2) \ M (eqv ⟨j, c⟩)).val =
        (stK.N j j.isLt c \ M (eqv ⟨j, c⟩)).val
      rw [hp])
  have hdiff_sum_le : (∑ i : Fin D, (Nfin i \ M i).val) ≤ H' + R.val := by
    rw [hrew_diff]
    have h1 : (∑ j : Fin K, ∑ c : Fin (blockSize D K j), (stK.N j j.isLt c \ Mblk j c).val) ≤
        ∑ j : Fin K, (Hpart j + (stK.Rused j j.isLt).val) :=
      Finset.sum_le_sum (fun j _ => stK.diff_le j j.isLt)
    rw [Finset.sum_add_distrib, hHpart_sum] at h1
    have hRused_sum_le : (∑ j : Fin K, (stK.Rused j j.isLt).val) ≤ R.val :=
      sum_val_le_of_pairwise_disjoint
        (fun j => stK.Rused_sub j j.isLt)
        (fun j₁ j₂ hne => stK.Rused_disj j₁ j₁.isLt j₂ j₂.isLt hne)
    exact le_trans h1 (add_le_add_left hRused_sum_le H')
  have hNfin_edj : IsEdgeDisjointMatchings H Nfin := by
    refine ⟨fun i => stK.isMatching (eqv.symm i).1 (eqv.symm i).1.isLt (eqv.symm i).2, ?_⟩
    have hsplit : ∀ i : Fin D, (Nfin i).val = (M i).val + (Nfin i \ M i).val := fun i => by
      conv_lhs => rw [← Finset.union_sdiff_of_subset (hsupM i)]
      exact finset_union_val_of_disjoint Finset.disjoint_sdiff
    simp_rw [hsplit, Finset.sum_add_distrib]
    exact le_trans (add_le_add_left hdiff_sum_le _) (by simpa [add_assoc] using hMHR)
  refine ⟨Nfin, hNfin_edj, hsupM, hdiff_sum_le, ?_, ?_⟩
  · intro w
    constructor
    · have hsub : ((R.filter (fun e => w ∈ e)).filter (fun e => ∃ i, e ∈ Nfin i)) ⊆
          Finset.univ.biUnion (fun j : Fin K => (stK.Rused j j.isLt).filter (fun e => w ∈ e)) := by
        intro e he
        simp only [Finset.mem_filter] at he
        rcases he.2 with ⟨i, hi⟩
        let p := eqv.symm i
        have heRused : e ∈ stK.Rused p.1 p.1.isLt :=
          stK.R_only_in_Rused p.1 p.1.isLt p.2 e he.1.1 hi
        exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, Finset.mem_filter.mpr ⟨heRused, he.1.2⟩⟩
      have hcard_le : ((R.filter (fun e => w ∈ e)).filter (fun e => ∃ i, e ∈ Nfin i)).card ≤
          ∑ j : Fin K, ((stK.Rused j j.isLt).filter (fun e => w ∈ e)).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      calc (((R.filter (fun e => w ∈ e)).filter (fun e => ∃ i, e ∈ Nfin i)).card : ℝ)
          ≤ ∑ j : Fin K, (((stK.Rused j j.isLt).filter (fun e => w ∈ e)).card : ℝ) := by
            exact_mod_cast hcard_le
        _ ≤ ∑ j : Fin K, γ * (blockSize D K j : ℝ) :=
            Finset.sum_le_sum (fun j _ => stK.R_deg j j.isLt w)
        _ = γ * ∑ j : Fin K, (blockSize D K j : ℝ) := (Finset.mul_sum _ _ _).symm
        _ = γ * (D : ℝ) := by
            congr 1
            exact_mod_cast sum_blockSize hK_pos
    · have hsub_le : H' - ∑ i : Fin D, (Nfin i \ M i).val ≤
          ∑ j : Fin K, (Hpart j - ∑ c : Fin (blockSize D K j), (stK.N j j.isLt c \ Mblk j c).val) := by
        rw [← hHpart_sum, hrew_diff]
        have hgen : ∀ (s : Finset (Fin K)) (A B : Fin K → Multiset (Finset V)),
            (∑ j ∈ s, A j) - (∑ j ∈ s, B j) ≤ ∑ j ∈ s, (A j - B j) := by
          intro s A B
          rw [Multiset.le_iff_count]
          intro e
          simp only [Multiset.count_sub, Multiset.count_sum']
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
            omega
        exact hgen Finset.univ Hpart (fun j => ∑ c : Fin (blockSize D K j), (stK.N j j.isLt c \ Mblk j c).val)
      have hm_le : (multiDeg (H' - ∑ i : Fin D, (Nfin i \ M i).val) w : ℝ) ≤
          ∑ j : Fin K, (multiDeg (Hpart j - ∑ c : Fin (blockSize D K j), (stK.N j j.isLt c \ Mblk j c).val) w : ℝ) := by
        have h1 := multiDeg_mono hsub_le w
        rw [multiDeg_sum] at h1
        exact_mod_cast h1
      calc (multiDeg (H' - ∑ i : Fin D, (Nfin i \ M i).val) w : ℝ)
          ≤ ∑ j : Fin K, (multiDeg (Hpart j - ∑ c : Fin (blockSize D K j), (stK.N j j.isLt c \ Mblk j c).val) w : ℝ) := hm_le
        _ ≤ ∑ j : Fin K, γ * (blockSize D K j : ℝ) :=
            Finset.sum_le_sum (fun j _ => stK.Hrem_deg j j.isLt w)
        _ = γ * ∑ j : Fin K, (blockSize D K j : ℝ) := (Finset.mul_sum _ _ _).symm
        _ = γ * (D : ℝ) := by
            congr 1
            exact_mod_cast sum_blockSize hK_pos
  · have hcovK := stK.cov
    rw [hcard] at hcovK
    split_ifs with hUle
    · rw [if_pos hUle] at hcovK
      intro i
      exact hcovK (eqv.symm i).1 (eqv.symm i).1.isLt (eqv.symm i).2
    · rw [if_neg hUle] at hcovK
      refine ⟨?_, ?_⟩
      · intro u hu
        rw [Finset.card_le_one]
        intro i₁ hi₁ i₂ hi₂
        rw [Finset.mem_filter] at hi₁ hi₂
        have huniq := Finset.card_le_one.mp (hcovK.1 u hu)
          (⟨⟨(eqv.symm i₁).1, (eqv.symm i₁).1.isLt⟩, (eqv.symm i₁).2⟩ :
            Σ j : {j : Fin K // j.val < K}, Fin (blockSize D K j.1))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁.2⟩)
          (⟨⟨(eqv.symm i₂).1, (eqv.symm i₂).1.isLt⟩, (eqv.symm i₂).2⟩ :
            Σ j : {j : Fin K // j.val < K}, Fin (blockSize D K j.1))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂.2⟩)
        have hsymm : eqv.symm i₁ = eqv.symm i₂ := by
          cases h1 : eqv.symm i₁ with | mk j₁ c₁ =>
          cases h2 : eqv.symm i₂ with | mk j₂ c₂ =>
          rw [h1, h2] at huniq
          have hj : j₁ = j₂ := congrArg (fun x => x.1.1) huniq
          subst hj
          have hc : c₁ = c₂ := eq_of_heq (Sigma.mk.inj_iff.mp huniq).2
          subst hc; rfl
        exact eqv.symm.injective hsymm
      · intro i
        exact hcovK.2 (eqv.symm i).1 (eqv.symm i).1.isLt (eqv.symm i).2

end InductiveStep

section MainProof

set_option maxHeartbeats 800000 in
/-- Main theorem proving `Lemma82ReductionStatement` from `Sec7Bundle`,
`HypergraphPartitionStatement`, and `NibbleLemmaStatement`. -/
theorem lemma82_of_ingredients : Lemma82ReductionStatement := by
  intro h7 hpart hnib
  rcases h7.lemma77 with ⟨c77, hc77_pos, hc77_le, h77⟩
  rcases h7.lemma78 with ⟨c78, hc78_pos, hc78_le, h78⟩
  rcases hnib with ⟨cnib, hcnib_pos, hcnib_le, hnib'⟩
  refine ⟨min (min c77 c78) (1 / 4), by positivity,
    le_trans (min_le_right _ _) (by norm_num), ?_⟩
  intro ρ hρ_pos hρ_le ε hε_pos hε_le
  have hε_c77 : ε ≤ c77 := le_trans hε_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_c78 : ε ≤ c78 := le_trans hε_le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hρ_c77 : ρ ≤ c77 := le_trans hρ_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hρ_c78 : ρ ≤ c78 := le_trans hρ_le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_q : ε ≤ 1 / 4 := le_trans hε_le (min_le_right _ _)
  rcases h77 ε hε_pos hε_c77 ρ hρ_pos hρ_c77 with ⟨γ77, hγ77_pos, hγ77_le, h77_γ⟩
  rcases h78 ε hε_pos hε_c78 ρ hρ_pos hρ_c78 with ⟨γ78, hγ78_pos, hγ78_le, h78_γ⟩
  refine ⟨min (min γ77 γ78) cnib, by positivity,
    le_trans (min_le_right _ _) hcnib_le, ?_⟩
  intro γ hγ_pos hγ_le
  let γ' : ℝ := γ / 4
  have hγ'_pos : 0 < γ' := by dsimp [γ']; linarith
  have hγ'_77 : γ' ≤ γ77 := by
    have : γ ≤ γ77 := le_trans hγ_le (le_trans (min_le_left _ _) (min_le_left _ _))
    dsimp [γ']; linarith
  have hγ'_78 : γ' ≤ γ78 := by
    have : γ ≤ γ78 := le_trans hγ_le (le_trans (min_le_left _ _) (min_le_right _ _))
    dsimp [γ']; linarith
  have hγ'_nib : γ' ≤ cnib := by
    have : γ ≤ cnib := le_trans hγ_le (min_le_right _ _)
    dsimp [γ']; linarith
  rcases h77_γ γ' hγ'_pos hγ'_77 with ⟨κ77, hκ77_pos, hκ77_le, h77_κ⟩
  rcases h78_γ γ' hγ'_pos hγ'_78 with ⟨κ78, hκ78_pos, hκ78_le, h78_κ⟩
  obtain ⟨κ, hκ_pos, hκ_77, hκ_78, hκ_nib, hκ_γ, hκ_le1⟩ :
      ∃ κ : ℝ, 0 < κ ∧ κ ≤ κ77 ∧ κ ≤ κ78 ∧ κ ≤ cnib ∧ κ ≤ γ / 16 ∧ κ ≤ 1 := by
    refine ⟨min (min κ77 κ78) (min cnib (γ / 16)), by positivity,
      le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _) (min_le_right _ _),
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _),
      le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) hcnib_le⟩
  rcases h77_κ κ hκ_pos hκ_77 with ⟨ξ77, hξ77_pos, hξ77_le, h77_ξ⟩
  rcases h78_κ κ hκ_pos hκ_78 with ⟨ξ78, hξ78_pos, hξ78_le, h78_ξ⟩
  rcases hnib' γ' hγ'_pos hγ'_nib κ hκ_pos hκ_nib with ⟨βnib, hβnib_pos, hβnib_le, hnib_β⟩
  obtain ⟨K, hK_ge2, hK_pos, hK_ge_inv⟩ :
      ∃ K : ℕ, 2 ≤ K ∧ 0 < K ∧ 2 / κ ≤ (K : ℝ) := by
    refine ⟨max 2 (Nat.ceil (2 / κ)), le_max_left _ _, by omega,
      le_trans (Nat.le_ceil (2 / κ)) (Nat.cast_le.mpr (le_max_right _ _))⟩
  obtain ⟨β', hβ'_pos, hβ'_nib, hβ'_γ, hβ'_q⟩ :
      ∃ β' : ℝ, 0 < β' ∧ β' ≤ βnib ∧ β' ≤ γ / 4 ∧ β' ≤ 1 / 4 := by
    refine ⟨min βnib (min (γ / 4) (1 / 4)), by positivity,
      min_le_left _ _,
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  obtain ⟨β0, hβ0_pos, hβ0_le, hβ0_div⟩ :
      ∃ β0 : ℝ, 0 < β0 ∧ β0 ≤ 1 ∧ β0 ≤ β' / (4 * (K : ℝ)) :=
    ⟨min 1 (β' / (4 * (K : ℝ))), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ξ0, hξ0_pos, hξ0_le, hξ0_77, hξ0_78⟩ :
      ∃ ξ0 : ℝ, 0 < ξ0 ∧ ξ0 ≤ 1 ∧ ξ0 ≤ ξ77 ∧ ξ0 ≤ ξ78 :=
    ⟨min ξ77 ξ78, by positivity, le_trans (min_le_left _ _) hξ77_le,
      min_le_left _ _, min_le_right _ _⟩
  refine ⟨β0, hβ0_pos, hβ0_le, ξ0, hξ0_pos, hξ0_le, 1, le_refl 1, ?_⟩
  intro β hβ_pos hβ_le ξ hξ_pos hξ_le r hr_ge
  have hξ_77 : ξ ≤ ξ77 := le_trans hξ_le hξ0_77
  have hξ_78 : ξ ≤ ξ78 := le_trans hξ_le hξ0_78
  have hβ_K : 4 * (K : ℝ) * β ≤ β' := by
    have h1 : β ≤ β' / (4 * (K : ℝ)) := le_trans hβ_le hβ0_div
    have h4K : (0 : ℝ) < 4 * (K : ℝ) := by positivity
    have h2 := (le_div_iff₀ h4K).mp h1
    linarith
  rcases h77_ξ ξ hξ_pos hξ_77 with ⟨n77, _, h77_n⟩
  rcases h78_ξ ξ hξ_pos hξ_78 with ⟨n78, _, h78_n⟩
  rcases hpart β hβ_pos K (by omega) with ⟨npart, _, hpart_n⟩
  rcases hnib_β β' hβ'_pos hβ'_nib r hr_ge with ⟨nnib, _, hnib_n⟩
  obtain ⟨n0, hn0_pos, hn0_77, hn0_78, hn0_part, hn0_nib, hn0_100, hn0_κ, hn0_K6, hn0_β2⟩ :
      ∃ n0 : ℕ, 1 ≤ n0 ∧ n77 ≤ n0 ∧ n78 ≤ n0 ∧ npart ≤ n0 ∧ nnib ≤ n0 ∧ 100 ≤ n0 ∧
        2 / κ ≤ (n0 : ℝ) ∧ (2 * (K : ℝ)) ^ 6 ≤ (n0 : ℝ) ∧ (4 * (K : ℝ) / β) ^ 2 ≤ (n0 : ℝ) := by
    let n_asymp : ℕ := max 100
      (max (Nat.ceil (2 / κ))
        (max (Nat.ceil ((2 * (K : ℝ)) ^ 6))
          (Nat.ceil ((4 * (K : ℝ) / β) ^ 2))))
    let n0 : ℕ := max (max n77 n78) (max (max npart nnib) n_asymp)
    have hn_asymp : n_asymp ≤ n0 := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨n0, ?_, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (le_max_left _ _) hn_asymp,
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_asymp)),
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr
        (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_asymp)),
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr
        (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_asymp))⟩
    have : 100 ≤ n0 := le_trans (le_max_left _ _) hn_asymp
    omega
  refine ⟨n0, hn0_pos, ?_⟩
  intro n hn V _ _ hcard D hD_lo hD_hi H hH
  dsimp only
  intro S hSU hS_card R hRG ⟨Fam, hUFam, hunivFam, hRabs⟩ H' hH'r hH'deg M hMmatch hMHR hMverts hMe
  have hn_77 : n77 ≤ n := le_trans hn0_77 hn
  have hn_78 : n78 ≤ n := le_trans hn0_78 hn
  have hn_part : npart ≤ n := le_trans hn0_part hn
  have hn_nib : nnib ≤ n := le_trans hn0_nib hn
  have hn_100 : 100 ≤ n := le_trans hn0_100 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_100
    linarith
  have hn_cast : (n0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hn_κ : 2 / κ ≤ (n : ℝ) := le_trans hn0_κ hn_cast
  have hn_K6 : (2 * (K : ℝ)) ^ 6 ≤ (n : ℝ) := le_trans hn0_K6 hn_cast
  have hn_β2 : (4 * (K : ℝ) / β) ^ 2 ≤ (n : ℝ) := le_trans hn0_β2 hn_cast
  have hn16 : 2 * (K : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
    have h6 : (2 * (K : ℝ)) ^ (6 : ℝ) ≤ (n : ℝ) := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hn_K6
    calc 2 * (K : ℝ) = ((2 * (K : ℝ)) ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) h6 (by norm_num)
  have hD_ge_4Kβ : 4 * (K : ℝ) / β ≤ (D : ℝ) := by
    have hhalf : 4 * (K : ℝ) / β ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : (4 * (K : ℝ) / β) ^ (2 : ℝ) ≤ (n : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact hn_β2
      calc 4 * (K : ℝ) / β = ((4 * (K : ℝ) / β) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hsq (by norm_num)
    have hpow : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le (by
        have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_100
        linarith) (by norm_num)
    exact le_trans hhalf (le_trans hpow hD_lo)
  have hD_ge_4K : 4 * (K : ℝ) ≤ (D : ℝ) := by
    have hβ_le1 : β ≤ 1 := le_trans hβ_le hβ0_le
    have h4K : 4 * (K : ℝ) ≤ 4 * (K : ℝ) / β :=
      (le_div_iff₀ hβ_pos).mpr (mul_le_of_le_one_right (by positivity) hβ_le1)
    exact le_trans h4K hD_ge_4Kβ
  rcases hpart_n n hn_part hcard D hD_lo hD_hi H' hH'deg with ⟨Hpart, hHpart_sum, hHpart_deg⟩
  let eqv := blockEquiv (D := D) (K := K) hK_pos
  let Mblk : ∀ j : Fin K, Fin (blockSize D K j) → Finset (Finset V) :=
    fun j c => M (eqv ⟨j, c⟩)
  have hMblk_sum : (∑ j : Fin K, ∑ c : Fin (blockSize D K j), (Mblk j c).val) =
      ∑ i : Fin D, (M i).val := by
    rw [← sum_sigma_univ (f := fun p : (Σ j : Fin K, Fin (blockSize D K j)) => (Mblk p.1 p.2).val)]
    exact Equiv.sum_comp eqv (fun i => (M i).val)
  have hR_disj_MH' : ∀ e ∈ R, e ∉ (∑ i : Fin D, (M i).val) + H' :=
    disjoint_of_add_le_linear hH hRG hMHR
  have hR_disj_M : ∀ j c, Disjoint (Mblk j c) R := by
    intro j c
    rw [Finset.disjoint_right]
    intro e heR heM
    apply hR_disj_MH' e heR
    rw [← hMblk_sum]
    apply Multiset.mem_add.mpr; left
    have h1 : (Mblk j c).val ≤ ∑ c' : Fin (blockSize D K j), (Mblk j c').val :=
      Finset.single_le_sum (f := fun c' => (Mblk j c').val) (fun _ _ => Multiset.zero_le _) (Finset.mem_univ c)
    have h2 : (∑ c' : Fin (blockSize D K j), (Mblk j c').val) ≤
        ∑ j' : Fin K, ∑ c' : Fin (blockSize D K j'), (Mblk j' c').val :=
      Finset.single_le_sum (f := fun j' => ∑ c' : Fin (blockSize D K j'), (Mblk j' c').val)
        (fun _ _ => Multiset.zero_le _) (Finset.mem_univ j)
    exact Multiset.mem_of_le (le_trans h1 h2) (Finset.mem_def.mp heM)
  have hR_disj_Hpart : ∀ j, ∀ e ∈ R, e ∉ Hpart j := by
    intro j e heR heH
    apply hR_disj_MH' e heR
    apply Multiset.mem_add.mpr; right
    rw [← hHpart_sum]
    exact Multiset.mem_of_le
      (Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ j)) heH
  have hbuild : ∀ (m : ℕ) (hm : m ≤ K),
      Nonempty (BlockState H R (highDegVerts (multiGraphPart H) ε n) S D K Hpart Mblk γ ε m hm) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨initBlockState H R _ S D K Hpart Mblk γ ε⟩
    | succ m ih =>
      intro hm
      rcases ih (Nat.le_of_succ_le hm) with ⟨st⟩
      let j0 : Fin K := ⟨m, hm⟩
      have ⟨hnj_n12, hnj_n, hnj_κn, hDK_half, hnj_abs, hβnj⟩ :=
        blockSize_bounds hK_pos hκ_pos hκ_le1 hβ_pos hn_pos hD_lo hD_hi hK_ge_inv hn_κ hn16
          hD_ge_4Kβ hD_ge_4K j0
      have hHpart_r : ∀ e ∈ Hpart j0, e.card ≤ r := by
        intro e he
        apply hH'r e
        rw [← hHpart_sum]
        exact Multiset.mem_of_le
          (Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ j0)) he
      have hHpart_deg_nj : ∀ w : V,
          |(multiDeg (Hpart j0) w : ℝ) - (blockSize D K j0 : ℝ)| ≤
            β' * (blockSize D K j0 : ℝ) := by
        intro w
        have h1 := hHpart_deg j0 w
        have hDK_le : (D : ℝ) / (K : ℝ) ≤ 2 * (blockSize D K j0 : ℝ) := by
          have htmp : (D : ℝ) / (K : ℝ) / 2 = (D : ℝ) / (2 * (K : ℝ)) := by ring
          linarith
        have htri : |(multiDeg (Hpart j0) w : ℝ) - (blockSize D K j0 : ℝ)| ≤
            |(multiDeg (Hpart j0) w : ℝ) - (D : ℝ) / (K : ℝ)| +
            |(D : ℝ) / (K : ℝ) - (blockSize D K j0 : ℝ)| := abs_sub_le _ _ _
        have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
        have hnj_nn : (0 : ℝ) ≤ (blockSize D K j0 : ℝ) := Nat.cast_nonneg _
        nlinarith only [h1, hDK_le, htri, hK2, hnj_abs, hβnj, hβ_K, hβ_pos, hnj_nn]
      have hMblk_sum_le : (∑ c : Fin (blockSize D K j0), (Mblk j0 c).val) + Hpart j0 ≤ H := by
        have h1 : (∑ c : Fin (blockSize D K j0), (Mblk j0 c).val) ≤ ∑ i : Fin D, (M i).val := by
          rw [← hMblk_sum]
          exact Finset.single_le_sum (f := fun j => ∑ c : Fin (blockSize D K j), (Mblk j c).val)
            (fun _ _ => Multiset.zero_le _) (Finset.mem_univ j0)
        have h2 : Hpart j0 ≤ H' := by
          rw [← hHpart_sum]
          exact Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ j0)
        exact le_trans (add_le_add h1 h2) (le_trans (Multiset.le_add_right _ R.val) hMHR)
      have hMblk_verts : ∀ c : Fin (blockSize D K j0),
          ((vertsOf (Mblk j0 c)).card : ℝ) ≤ β' * (blockSize D K j0 : ℝ) := by
        intro c
        have h1 := hMverts (eqv ⟨j0, c⟩)
        have hD_le : (D : ℝ) ≤ 2 * (K : ℝ) * (blockSize D K j0 : ℝ) := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))).mp hDK_half
          linarith
        have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
        have hnj_nn : (0 : ℝ) ≤ (blockSize D K j0 : ℝ) := Nat.cast_nonneg _
        nlinarith only [h1, hD_le, hβ_K, hβ_pos, hK2, hnj_nn]
      have hMblk_e : ∀ e ∈ Hpart j0,
          ((Finset.univ.filter (fun c : Fin (blockSize D K j0) =>
            (e ∩ vertsOf (Mblk j0 c)).Nonempty)).card : ℝ) ≤
            β' * (blockSize D K j0 : ℝ) := by
        intro e he
        have heH' : e ∈ H' := by
          rw [← hHpart_sum]
          exact Multiset.mem_of_le
            (Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ j0)) he
        have h1 := hMe e heH'
        have hinj : (Finset.univ.filter (fun c : Fin (blockSize D K j0) =>
            (e ∩ vertsOf (Mblk j0 c)).Nonempty)).card ≤
            (Finset.univ.filter (fun i : Fin D => (e ∩ vertsOf (M i)).Nonempty)).card := by
          let f : Fin (blockSize D K j0) → Fin D := fun c => eqv ⟨j0, c⟩
          have hf_inj : Function.Injective f := fun c₁ c₂ h => by
            simpa using eqv.injective h
          calc (Finset.univ.filter (fun c : Fin (blockSize D K j0) =>
                (e ∩ vertsOf (Mblk j0 c)).Nonempty)).card
              = ((Finset.univ.filter (fun c : Fin (blockSize D K j0) =>
                  (e ∩ vertsOf (Mblk j0 c)).Nonempty)).image f).card :=
                (Finset.card_image_of_injective _ hf_inj).symm
            _ ≤ (Finset.univ.filter (fun i : Fin D => (e ∩ vertsOf (M i)).Nonempty)).card := by
                apply Finset.card_le_card
                intro i hi
                rcases Finset.mem_image.mp hi with ⟨c, hc, rfl⟩
                rw [Finset.mem_filter] at hc ⊢
                exact ⟨Finset.mem_univ _, hc.2⟩
        have hD_le : (D : ℝ) ≤ 2 * (K : ℝ) * (blockSize D K j0 : ℝ) := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))).mp hDK_half
          linarith
        have hcast : ((Finset.univ.filter (fun c : Fin (blockSize D K j0) =>
            (e ∩ vertsOf (Mblk j0 c)).Nonempty)).card : ℝ) ≤
            ((Finset.univ.filter (fun i : Fin D => (e ∩ vertsOf (M i)).Nonempty)).card : ℝ) :=
          Nat.cast_le.mpr hinj
        have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
        have hnj_nn : (0 : ℝ) ≤ (blockSize D K j0 : ℝ) := Nat.cast_nonneg _
        nlinarith only [h1, hD_le, hcast, hβ_K, hβ_pos, hK2, hnj_nn]
      exact stepBlockState hγ_pos hκ_pos hβ'_pos hε_q hκ_γ hβ'_γ hβ'_q hm hK_pos hn_100 hcard hD_hi
        hH hRG hUFam hunivFam hRabs hSU hS_card hR_disj_M hR_disj_Hpart hHpart_deg_nj
        (fun Rcur hRcurG hUsmall N' hN'edj hN'abs =>
          h77_n n hn_77 hcard H hH Rcur hRcurG hUsmall (blockSize D K j0) hnj_κn N' hN'edj hN'abs)
        (fun Rcur hRcurG hUbig Scur hScurSub hScurCard N' hN'edj hN'abs =>
          h78_n n hn_78 hcard H hH Rcur hRcurG hUbig Scur hScurSub hScurCard
            (blockSize D K j0) hnj_κn N' hN'edj hN'abs)
        (fun FV hFVcard =>
          hnib_n n hn_nib hcard (blockSize D K j0) hnj_n12 hnj_n H hH (Hpart j0)
            hHpart_r hHpart_deg_nj FV hFVcard (Mblk j0) (fun c => hMmatch (eqv ⟨j0, c⟩))
            hMblk_sum_le hMblk_verts hMblk_e)
        st
  rcases hbuild K (le_refl K) with ⟨stK⟩
  exact finishBlockState hK_pos hcard hHpart_sum hMHR stK

end MainProof

end ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Reduction
