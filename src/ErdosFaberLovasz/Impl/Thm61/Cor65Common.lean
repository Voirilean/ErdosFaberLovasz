import Mathlib
import ErdosFaberLovasz.Specs.Cor65Aux

/-!
# Common-neighbour bound for Corollary 6.5

The proof follows Kang--Kelly--Kühn--Methuku--Osthus, Corollary 6.5:
common neighbours meeting the shared vertex are bounded by incidence double
counting, while all other common neighbours inject into pairs of vertices of
the two given edges.
-/

namespace ErdosFaberLovasz.Impl.Thm61.Cor65Common

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Cor65Aux
open ErdosFaberLovasz.Specs.Thm61Tools

private lemma common_nbr_bound_aux
    {V : Type} [Fintype V] [DecidableEq V]
    {α : ℝ} {n r : ℕ}
    (hα : 0 < α) (hr : 2 ≤ r) (hcardV : Fintype.card V = n)
    {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    (hedge_size : ∀ g ∈ H,
      (r : ℝ) ≤ (g.card : ℝ) ∧ (g.card : ℝ) ≤ (1 + α) * (r : ℝ))
    (e f : {g // g ∈ H}) (hef : e ≠ f) (hinter : (e.1 ∩ f.1) ≠ ∅) :
    (((edgeNB H e.1) ∩ (edgeNB H f.1)).card : ℝ) ≤
      (n : ℝ) / ((r : ℝ) - 1) + (1 + α) ^ 2 * (r : ℝ) ^ 2 := by
  classical
  let C : Finset (Finset V) := edgeNB H e.1 ∩ edgeNB H f.1
  have hef_val : e.1 ≠ f.1 := by
    intro h
    exact hef (Subtype.ext h)
  have hinter_card : (e.1 ∩ f.1).card ≤ 1 := hlin e.2 f.2 hef_val
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hinter
  have hx_unique : ∀ y, y ∈ e.1 ∩ f.1 → y = x := by
    intro y hy
    by_contra hyx
    have hxy : x ≠ y := Ne.symm hyx
    have hsub : ({x, y} : Finset V) ⊆ e.1 ∩ f.1 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzx | hzy
      · subst z
        exact hx
      · subst z
        exact hy
    have hcard : 2 ≤ (e.1 ∩ f.1).card := by
      calc
        2 = ({x, y} : Finset V).card := (Finset.card_pair hxy).symm
        _ ≤ (e.1 ∩ f.1).card := Finset.card_le_card hsub
    omega
  have hCedge : ∀ g, g ∈ C →
      g ∈ H ∧ (e.1 ∩ g) ≠ ∅ ∧ (f.1 ∩ g) ≠ ∅ := by
    intro g hg
    have hg' := hg
    simp only [C, Finset.mem_inter, edgeNB, Finset.mem_filter] at hg'
    rcases hg' with ⟨⟨hgH, _, he_nonempty⟩, ⟨_, _, hf_nonempty⟩⟩
    exact ⟨hgH, he_nonempty, hf_nonempty⟩

  let A : Finset (Finset V) := C.filter (fun g => x ∈ g)
  let B : Finset (Finset V) := C.filter (fun g => x ∉ g)
  have hA_H : ∀ g ∈ A, g ∈ H := by
    intro g hg
    exact (hCedge g (Finset.mem_filter.mp hg).1).1
  have hA_x : ∀ g ∈ A, x ∈ g := by
    intro g hg
    exact (Finset.mem_filter.mp hg).2

  -- The incidence pairs (x,y), with y in g\{x}, are disjoint for distinct
  -- g in A, and all lie in {x} × V. Thus the sum of |g|-1 is at most n.
  let incidencePairs : Finset V → Finset (V × V) :=
    fun g => ({x} : Finset V) ×ˢ (g \ {x})
  have hpair_card : ∀ g ∈ A, (incidencePairs g).card = g.card - 1 := by
    intro g hg
    have hgx : x ∈ g := hA_x g hg
    have hinter_singleton : (g ∩ ({x} : Finset V)).card = 1 := by simp [hgx]
    have hsdiff := Finset.card_sdiff_add_card_inter g ({x} : Finset V)
    rw [hinter_singleton] at hsdiff
    simp only [incidencePairs, Finset.card_product, Finset.card_singleton, one_mul]
    omega
  have hpair_disjoint : Set.PairwiseDisjoint (A : Set (Finset V)) incidencePairs := by
    intro g₁ hg₁ g₂ hg₂ hne
    change Disjoint (incidencePairs g₁) (incidencePairs g₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [incidencePairs, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_sdiff] at hp₁ hp₂
    have hx₁ : x ∈ g₁ := hA_x g₁ hg₁
    have hx₂ : x ∈ g₂ := hA_x g₂ hg₂
    have hsub : ({x, p.2} : Finset V) ⊆ g₁ ∩ g₂ := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hyx | hyp
      · subst y
        exact Finset.mem_inter.mpr ⟨hx₁, hx₂⟩
      · subst y
        exact Finset.mem_inter.mpr ⟨hp₁.2.1, hp₂.2.1⟩
    have hcard : 2 ≤ (g₁ ∩ g₂).card := by
      calc
        2 = ({x, p.2} : Finset V).card := (Finset.card_pair (by
          have := hp₁.2.2
          exact Ne.symm this)).symm
        _ ≤ (g₁ ∩ g₂).card := Finset.card_le_card hsub
    have hlin' := hlin (hA_H g₁ hg₁) (hA_H g₂ hg₂) hne
    omega
  have hpair_union_sub : A.biUnion incidencePairs ⊆
      ({x} : Finset V) ×ˢ (Finset.univ : Finset V) := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨g, _, hpg⟩
    have hp' : p ∈ incidencePairs g := hpg
    simp only [incidencePairs, Finset.mem_product] at hp'
    exact Finset.mem_product.mpr ⟨hp'.1, Finset.mem_univ _⟩
  have hsum_le : (∑ g ∈ A, (g.card - 1)) ≤ Fintype.card V := by
    calc
      (∑ g ∈ A, (g.card - 1)) = ∑ g ∈ A, (incidencePairs g).card := by
        apply Finset.sum_congr rfl
        intro g hg
        exact (hpair_card g hg).symm
      _ = (A.biUnion incidencePairs).card := (Finset.card_biUnion hpair_disjoint).symm
      _ ≤ (({x} : Finset V) ×ˢ (Finset.univ : Finset V)).card :=
        Finset.card_le_card hpair_union_sub
      _ = Fintype.card V := by simp [Finset.card_product]
  have hsum_lower : A.card * (r - 1) ≤ ∑ g ∈ A, (g.card - 1) := by
    calc
      A.card * (r - 1) = ∑ _g ∈ A, (r - 1) := by simp
      _ ≤ ∑ g ∈ A, (g.card - 1) := by
        apply Finset.sum_le_sum
        intro g hg
        have hsize := (hedge_size g (hA_H g hg)).1
        have hsize_nat : r ≤ g.card := by exact_mod_cast hsize
        omega
  have hA_nat : A.card * (r - 1) ≤ n := by
    rw [← hcardV]
    exact le_trans hsum_lower hsum_le
  have hr_sub_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hr_den_pos : 0 < (r : ℝ) - 1 := by
    have hr_gt : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 < r by omega)
    linarith
  have hA_bound : (A.card : ℝ) ≤ (n : ℝ) / ((r : ℝ) - 1) := by
    apply (le_div_iff₀ hr_den_pos).2
    have hcast : ((A.card * (r - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hA_nat
    rw [Nat.cast_mul, hr_sub_cast] at hcast
    exact hcast

  -- For every g in B, choose one vertex from e∩g and one from f∩g.
  -- These are distinct, and the chosen ordered pair identifies g by linearity.
  have hleft_nonempty : ∀ z : {g // g ∈ B}, (e.1 ∩ z.1).Nonempty := by
    intro z
    have h := hCedge z.1 (Finset.mem_filter.mp z.2).1
    exact Finset.nonempty_iff_ne_empty.mpr h.2.1
  have hright_nonempty : ∀ z : {g // g ∈ B}, (f.1 ∩ z.1).Nonempty := by
    intro z
    have h := hCedge z.1 (Finset.mem_filter.mp z.2).1
    exact Finset.nonempty_iff_ne_empty.mpr h.2.2
  let leftVertex : {g // g ∈ B} → V := fun z => Classical.choose (hleft_nonempty z)
  let rightVertex : {g // g ∈ B} → V := fun z => Classical.choose (hright_nonempty z)
  have hleft_mem : ∀ z, leftVertex z ∈ e.1 ∩ z.1 := by
    intro z
    exact Classical.choose_spec (hleft_nonempty z)
  have hright_mem : ∀ z, rightVertex z ∈ f.1 ∩ z.1 := by
    intro z
    exact Classical.choose_spec (hright_nonempty z)
  have hselected_ne : ∀ z : {g // g ∈ B}, leftVertex z ≠ rightVertex z := by
    intro z heq
    have hleft_inter : leftVertex z ∈ e.1 ∩ f.1 :=
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hleft_mem z)).1,
        heq.symm ▸ (Finset.mem_inter.mp (hright_mem z)).1⟩
    have hu_eq : leftVertex z = x := hx_unique (leftVertex z) hleft_inter
    have hxnot : x ∉ z.1 := (Finset.mem_filter.mp z.2).2
    exact hxnot (hu_eq ▸ (Finset.mem_inter.mp (hleft_mem z)).2)

  let pairOf : {g // g ∈ B} → V × V := fun z => (leftVertex z, rightVertex z)
  have hpair_inj : Function.Injective pairOf := by
    intro z w hzw
    apply Subtype.ext
    by_contra hne
    have hleft_eq : leftVertex z = leftVertex w := congrArg Prod.fst hzw
    have hright_eq : rightVertex z = rightVertex w := congrArg Prod.snd hzw
    have hsub : ({leftVertex z, rightVertex z} : Finset V) ⊆ z.1 ∩ w.1 := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hyL | hyR
      · subst y
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hleft_mem z)).2,
          hleft_eq ▸ (Finset.mem_inter.mp (hleft_mem w)).2⟩
      · subst y
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hright_mem z)).2,
          hright_eq ▸ (Finset.mem_inter.mp (hright_mem w)).2⟩
    have hcard : 2 ≤ (z.1 ∩ w.1).card := by
      calc
        2 = ({leftVertex z, rightVertex z} : Finset V).card :=
          (Finset.card_pair (hselected_ne z)).symm
        _ ≤ (z.1 ∩ w.1).card := Finset.card_le_card hsub
    have hzH := (hCedge z.1 (Finset.mem_filter.mp z.2).1).1
    have hwH := (hCedge w.1 (Finset.mem_filter.mp w.2).1).1
    have hlin' := hlin hzH hwH hne
    omega
  let pairImage : Finset (V × V) := B.attach.image pairOf
  have hpairImage_sub : pairImage ⊆ e.1 ×ˢ f.1 := by
    intro p hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨z, _, rfl⟩
    exact Finset.mem_product.mpr ⟨(Finset.mem_inter.mp (hleft_mem z)).1,
      (Finset.mem_inter.mp (hright_mem z)).1⟩
  have hpairImage_card : pairImage.card = B.card := by
    dsimp [pairImage]
    rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_attach]
  have hB_nat : B.card ≤ e.1.card * f.1.card := by
    calc
      B.card = pairImage.card := hpairImage_card.symm
      _ ≤ (e.1 ×ˢ f.1).card := Finset.card_le_card hpairImage_sub
      _ = e.1.card * f.1.card := Finset.card_product e.1 f.1
  have hB_cast : (B.card : ℝ) ≤ (e.1.card : ℝ) * (f.1.card : ℝ) := by
    exact_mod_cast hB_nat
  have he_upper : (e.1.card : ℝ) ≤ (1 + α) * (r : ℝ) :=
    (hedge_size e.1 e.2).2
  have hf_upper : (f.1.card : ℝ) ≤ (1 + α) * (r : ℝ) :=
    (hedge_size f.1 f.2).2
  have he_nonneg : 0 ≤ (e.1.card : ℝ) := Nat.cast_nonneg _
  have hf_nonneg : 0 ≤ (f.1.card : ℝ) := Nat.cast_nonneg _
  have hK_nonneg : 0 ≤ (1 + α) * (r : ℝ) := by positivity
  have hB_bound : (B.card : ℝ) ≤ (1 + α) ^ 2 * (r : ℝ) ^ 2 := by
    calc
      (B.card : ℝ) ≤ (e.1.card : ℝ) * (f.1.card : ℝ) := hB_cast
      _ ≤ ((1 + α) * (r : ℝ)) * ((1 + α) * (r : ℝ)) := by
        calc
          (e.1.card : ℝ) * (f.1.card : ℝ) ≤ ((1 + α) * (r : ℝ)) * (f.1.card : ℝ) :=
            mul_le_mul_of_nonneg_right he_upper hf_nonneg
          _ ≤ ((1 + α) * (r : ℝ)) * ((1 + α) * (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hf_upper hK_nonneg
      _ = (1 + α) ^ 2 * (r : ℝ) ^ 2 := by ring

  have hC_sub : C ⊆ A ∪ B := by
    intro g hg
    by_cases hxg : x ∈ g
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg, hxg⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg, hxg⟩)
  have hC_nat : C.card ≤ A.card + B.card :=
    le_trans (Finset.card_le_card hC_sub) (Finset.card_union_le _ _)
  have hC_cast : (C.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast hC_nat
  calc
    (((edgeNB H e.1) ∩ (edgeNB H f.1)).card : ℝ) = (C.card : ℝ) := by rfl
    _ ≤ (A.card : ℝ) + (B.card : ℝ) := hC_cast
    _ ≤ (n : ℝ) / ((r : ℝ) - 1) + (1 + α) ^ 2 * (r : ℝ) ^ 2 :=
      add_le_add hA_bound hB_bound

theorem lineGraph_common_nbr_bound : LineGraphCommonNbrBound := by
  intro α n r hα hr2 _hrn V _ _ hcardV H hlin hedge_size e f hef hinter
  exact common_nbr_bound_aux hα hr2 hcardV hlin hedge_size e f hef hinter

end ErdosFaberLovasz.Impl.Thm61.Cor65Common
