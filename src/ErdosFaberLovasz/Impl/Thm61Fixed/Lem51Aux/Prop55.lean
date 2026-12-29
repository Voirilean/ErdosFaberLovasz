import Mathlib
import ErdosFaberLovasz.Specs.Lem51Aux

namespace ErdosFaberLovasz.Impl.Thm61Fixed.Lem51Aux.Prop55

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Lem51Aux

private lemma common_nb_le {V : Type} [DecidableEq V]
    {H : Finset (Finset V)} (hLin : IsLinearHypergraph H)
    {e f : Finset V} (he : e ∈ H) (hf : f ∈ H) (hne : e ≠ f)
    {w : V} (hwe : w ∈ e) (hwf : w ∈ f) :
    ((edgeNB H e) ∩ (edgeNB H f)).card ≤
      (e.card - 1) * (f.card - 1) + (vertexDegree H w - 2) := by
  classical
  set S := (edgeNB H e) ∩ (edgeNB H f)
  set S1 := S.filter (fun g => w ∈ g)
  set S2 := S.filter (fun g => w ∉ g)
  have hS_card : S.card = S1.card + S2.card :=
    (Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun g => w ∈ g)).symm
  have hS1_le : S1.card ≤ vertexDegree H w - 2 := by
    set Ew := H.filter (fun g => w ∈ g)
    have hsub : S1 ⊆ (Ew.erase e).erase f := by
      intro g hg
      simp only [S1, S, edgeNB, Finset.mem_filter, Finset.mem_inter] at hg
      simp only [Ew, Finset.mem_erase, Finset.mem_filter]
      exact ⟨hg.1.2.2.1, hg.1.1.2.1, hg.1.1.1, hg.2⟩
    have he_mem : e ∈ Ew := Finset.mem_filter.mpr ⟨he, hwe⟩
    have hf_mem : f ∈ Ew.erase e := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨hf, hwf⟩⟩
    have hcard_er : ((Ew.erase e).erase f).card = Ew.card - 2 := by
      rw [Finset.card_erase_of_mem hf_mem, Finset.card_erase_of_mem he_mem]
      omega
    calc S1.card ≤ ((Ew.erase e).erase f).card := Finset.card_le_card hsub
      _ = vertexDegree H w - 2 := hcard_er
  have hS2_le : S2.card ≤ (e.card - 1) * (f.card - 1) := by
    have hex : ∀ g : {g // g ∈ S2}, ∃ p : V × V, p ∈ (e.erase w) ×ˢ (f.erase w) ∧ p.1 ∈ g.1 ∧ p.2 ∈ g.1 := by
      intro g
      have hg := g.2
      simp only [S2, S, edgeNB, Finset.mem_filter, Finset.mem_inter] at hg
      have hne_eg : (e ∩ g.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr hg.1.1.2.2
      have hne_fg : (f ∩ g.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr hg.1.2.2.2
      rcases hne_eg with ⟨u, hu⟩
      rcases hne_fg with ⟨v, hv⟩
      rw [Finset.mem_inter] at hu hv
      have huw : u ≠ w := fun h => hg.2 (h ▸ hu.2)
      have hvw : v ≠ w := fun h => hg.2 (h ▸ hv.2)
      exact ⟨(u, v), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨huw, hu.1⟩,
        Finset.mem_erase.mpr ⟨hvw, hv.1⟩⟩, hu.2, hv.2⟩
    let φ : {g // g ∈ S2} → V × V := fun g => Classical.choose (hex g)
    have hφ_mem : ∀ g, φ g ∈ (e.erase w) ×ˢ (f.erase w) := fun g => (Classical.choose_spec (hex g)).1
    have hφ_inj : Function.Injective φ := by
      intro g1 g2 hEq
      have hspec1 := Classical.choose_spec (hex g1)
      have hspec2 := Classical.choose_spec (hex g2)
      have hu1 : (φ g1).1 ∈ g1.1 := hspec1.2.1
      have hv1 : (φ g1).2 ∈ g1.1 := hspec1.2.2
      have hu2 : (φ g1).1 ∈ g2.1 := (congrArg Prod.fst hEq).symm ▸ hspec2.2.1
      have hv2 : (φ g1).2 ∈ g2.1 := (congrArg Prod.snd hEq).symm ▸ hspec2.2.2
      have huv_mem := Finset.mem_product.mp hspec1.1
      have hue : (φ g1).1 ∈ e := (Finset.mem_erase.mp huv_mem.1).2
      have huw : (φ g1).1 ≠ w := (Finset.mem_erase.mp huv_mem.1).1
      have hvf : (φ g1).2 ∈ f := (Finset.mem_erase.mp huv_mem.2).2
      have huv : (φ g1).1 ≠ (φ g1).2 := by
        intro heq_uv
        have hu_ef : (φ g1).1 ∈ e ∩ f := Finset.mem_inter.mpr ⟨hue, heq_uv ▸ hvf⟩
        have hw_ef : w ∈ e ∩ f := Finset.mem_inter.mpr ⟨hwe, hwf⟩
        have hpair : ({(φ g1).1, w} : Finset V) ⊆ e ∩ f := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : 2 ≤ (e ∩ f).card := by
          calc 2 = ({(φ g1).1, w} : Finset V).card := (Finset.card_pair huw).symm
            _ ≤ (e ∩ f).card := Finset.card_le_card hpair
        have hlin := hLin he hf hne
        omega
      by_contra hne_g
      have hne_val : g1.1 ≠ g2.1 := fun h => hne_g (Subtype.ext h)
      have hg1H : g1.1 ∈ H := by
        have h := g1.2
        simp only [S2, S, edgeNB, Finset.mem_filter, Finset.mem_inter] at h
        exact h.1.1.1
      have hg2H : g2.1 ∈ H := by
        have h := g2.2
        simp only [S2, S, edgeNB, Finset.mem_filter, Finset.mem_inter] at h
        exact h.1.1.1
      have hpair : ({(φ g1).1, (φ g1).2} : Finset V) ⊆ g1.1 ∩ g2.1 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hu1, hu2⟩
        · exact Finset.mem_inter.mpr ⟨hv1, hv2⟩
      have h2 : 2 ≤ (g1.1 ∩ g2.1).card := by
        calc 2 = ({(φ g1).1, (φ g1).2} : Finset V).card := (Finset.card_pair huv).symm
          _ ≤ (g1.1 ∩ g2.1).card := Finset.card_le_card hpair
      have hlin := hLin hg1H hg2H hne_val
      omega
    have hcard_le : S2.card ≤ ((e.erase w) ×ˢ (f.erase w)).card := by
      calc S2.card = Fintype.card {g // g ∈ S2} := (Fintype.card_coe S2).symm
        _ = (Finset.univ.image φ).card := by
          rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
        _ ≤ ((e.erase w) ×ˢ (f.erase w)).card := by
          refine Finset.card_le_card (fun p hp => ?_)
          rcases Finset.mem_image.mp hp with ⟨g, _, rfl⟩
          exact hφ_mem g
    rw [Finset.card_product, Finset.card_erase_of_mem hwe, Finset.card_erase_of_mem hwf] at hcard_le
    exact hcard_le
  omega

private lemma sum_erase_le_pred {V : Type} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (hLin : IsLinearHypergraph H) (w : V) :
    ∑ g ∈ H.filter (fun g => w ∈ g), (g.card - 1) ≤ Fintype.card V - 1 := by
  set Ew := H.filter (fun g => w ∈ g)
  have hdisj : Set.PairwiseDisjoint (Ew : Set (Finset V)) (fun g => g.erase w) := by
    intro g1 hg1 g2 hg2 hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_erase] at hx1 hx2
    have hg1' := Finset.mem_filter.mp hg1
    have hg2' := Finset.mem_filter.mp hg2
    have hpair : ({x, w} : Finset V) ⊆ g1 ∩ g2 := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hx1.2, hx2.2⟩
      · exact Finset.mem_inter.mpr ⟨hg1'.2, hg2'.2⟩
    have h2 : 2 ≤ (g1 ∩ g2).card := by
      calc 2 = ({x, w} : Finset V).card := (Finset.card_pair hx1.1).symm
        _ ≤ (g1 ∩ g2).card := Finset.card_le_card hpair
    have hlin := hLin hg1'.1 hg2'.1 hne
    omega
  have hsub : Ew.biUnion (fun g => g.erase w) ⊆ (Finset.univ : Finset V).erase w := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨g, _, hgx⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hgx).1, Finset.mem_univ _⟩
  calc ∑ g ∈ Ew, (g.card - 1)
      = ∑ g ∈ Ew, (g.erase w).card := by
        refine Finset.sum_congr rfl (fun g hg => ?_)
        exact (Finset.card_erase_of_mem (Finset.mem_filter.mp hg).2).symm
    _ = (Ew.biUnion (fun g => g.erase w)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((Finset.univ : Finset V).erase w).card := Finset.card_le_card hsub
    _ = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]

private lemma prop55_case1 {V : Type} [Fintype V] [DecidableEq V]
    {δ : ℝ} (hδ_le : δ ≤ 1 / 100)
    {n k : ℕ} (hk_lo : k ^ 2 - k + 2 ≤ n) (hk_big : 100 ≤ k)
    (hsq_ge : (1000 : ℝ) ≤ Real.sqrt (n : ℝ))
    (hk_ge_sq : Real.sqrt (n : ℝ) - 1 ≤ (k : ℝ))
    {H : Finset (Finset V)} (hsize : ∀ e ∈ H, (1 - δ) * Real.sqrt (n : ℝ) ≤ (e.card : ℝ))
    {e f : Finset V} (he_le : e.card ≤ k) (hf_le : f.card ≤ k)
    {w : V}
    (hcommon : ((edgeNB H e) ∩ (edgeNB H f)).card ≤ (e.card - 1) * (f.card - 1) + (vertexDegree H w - 2))
    (hsum_w : ∑ g ∈ H.filter (fun g => w ∈ g), (g.card - 1) ≤ n - 1)
    (hlt : e.card ≤ k - 1 ∨ f.card ≤ k - 1) :
    ((edgeNB H e) ∩ (edgeNB H f)).card + 2 ≤ n := by
  have hsq_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hprod : (e.card - 1) * (f.card - 1) ≤ (k - 1) * (k - 2) := by
    rcases hlt with h1 | h2
    · calc (e.card - 1) * (f.card - 1)
          ≤ (k - 2) * (k - 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (k - 1) * (k - 2) := Nat.mul_comm _ _
    · exact Nat.mul_le_mul (by omega) (by omega)
  have hdeg_bound : (vertexDegree H w : ℝ) ≤ 1.2 * Real.sqrt (n : ℝ) := by
    have hsum_real : (∑ g ∈ H.filter (fun g => w ∈ g), ((g.card - 1 : ℕ) : ℝ)) ≤ (n : ℝ) := by
      have : ∑ g ∈ H.filter (fun g => w ∈ g), (g.card - 1) ≤ n := le_trans hsum_w (Nat.sub_le n 1)
      exact_mod_cast this
    have hlow : (vertexDegree H w : ℝ) * (0.9 * Real.sqrt (n : ℝ)) ≤ (n : ℝ) := by
      calc (vertexDegree H w : ℝ) * (0.9 * Real.sqrt (n : ℝ))
          = ∑ _g ∈ H.filter (fun g => w ∈ g), (0.9 * Real.sqrt (n : ℝ)) := by
            unfold vertexDegree
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ g ∈ H.filter (fun g => w ∈ g), ((g.card - 1 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum (fun g hg => ?_)
            have hgH : g ∈ H := (Finset.mem_filter.mp hg).1
            have hgs := hsize g hgH
            have hg_pos : 1 ≤ g.card := by
              have : (1 : ℝ) ≤ (g.card : ℝ) := by nlinarith only [hgs, hsq_ge, hδ_le]
              exact_mod_cast this
            rw [Nat.cast_sub hg_pos, Nat.cast_one]
            nlinarith only [hgs, hsq_ge, hδ_le]
        _ ≤ (n : ℝ) := hsum_real
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := by linarith only [hsq_ge]
    nlinarith only [hlow, hsq_sq, hsq_pos]
  have hnat_bound : ((edgeNB H e ∩ edgeNB H f).card + 2 : ℕ) ≤
      (k - 1) * (k - 2) + vertexDegree H w + 2 := by omega
  have hreal_final : (((k - 1) * (k - 2) + vertexDegree H w + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
    have hk2_nat : (k - 1) * (k - 2) + 2 * k = k ^ 2 - k + 2 := by
      zify [show 2 ≤ k by omega, show 1 ≤ k by omega, show k ≤ k ^ 2 by nlinarith]
      ring
    have hlo_real : (((k - 1) * (k - 2) : ℕ) : ℝ) + 2 * (k : ℝ) ≤ (n : ℝ) := by
      have hnat : (k - 1) * (k - 2) + 2 * k ≤ n := by omega
      exact_mod_cast hnat
    push_cast at hlo_real ⊢
    linarith only [hlo_real, hdeg_bound, hk_ge_sq, hsq_ge]
  have hfinal_nat : (k - 1) * (k - 2) + vertexDegree H w + 2 ≤ n := by exact_mod_cast hreal_final
  omega

private lemma prop55_case2 {V : Type} [Fintype V] [DecidableEq V]
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 100)
    {n k : ℕ} (hk_lo : k ^ 2 - k + 2 ≤ n) (hk_big : 100 ≤ k)
    (hsq_ge : (1000 : ℝ) ≤ Real.sqrt (n : ℝ))
    (hsq_δ : 10 / δ ≤ Real.sqrt (n : ℝ))
    (hk_ge_sq : Real.sqrt (n : ℝ) - 1 ≤ (k : ℝ))
    (hk_le_sq : (k : ℝ) ≤ Real.sqrt (n : ℝ) + 1)
    {H : Finset (Finset V)} (hsize : ∀ e ∈ H, (1 - δ) * Real.sqrt (n : ℝ) ≤ (e.card : ℝ))
    {e f : Finset V} (he : e ∈ H) (hf : f ∈ H) (hne : e ≠ f)
    (he_eq : e.card = k) (hf_eq : f.card = k)
    {w : V} (hwe : w ∈ e) (hwf : w ∈ f)
    (hcommon : ((edgeNB H e) ∩ (edgeNB H f)).card ≤ (e.card - 1) * (f.card - 1) + (vertexDegree H w - 2))
    (hsum_w : ∑ g ∈ H.filter (fun g => w ∈ g), (g.card - 1) ≤ n - 1)
    (hm_le : (((H.filter (fun e' => w ∈ e' ∧ e'.card ≤ k - 1)).card : ℝ) ≤ 1 / (3 * δ))) :
    ((edgeNB H e) ∩ (edgeNB H f)).card + 2 ≤ n := by
  set Ew := H.filter (fun g => w ∈ g)
  set R := (Ew.erase e).erase f
  set A := H.filter (fun g => w ∈ g ∧ g.card ≤ k - 1)
  set B := R.filter (fun g => k ≤ g.card)
  have he_mem : e ∈ Ew := Finset.mem_filter.mpr ⟨he, hwe⟩
  have hf_mem : f ∈ Ew.erase e := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨hf, hwf⟩⟩
  have hR_card : R.card = vertexDegree H w - 2 := by
    rw [Finset.card_erase_of_mem hf_mem, Finset.card_erase_of_mem he_mem]
    rfl
  have hA_eq : A = R.filter (fun g => g.card ≤ k - 1) := by
    ext g
    simp only [A, R, Ew, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hgH, hgw, hgcard⟩
      refine ⟨⟨?_, ?_, hgH, hgw⟩, hgcard⟩
      · intro hgf; subst hgf; omega
      · intro hge; subst hge; omega
    · rintro ⟨⟨_, _, hgH, hgw⟩, hgcard⟩
      exact ⟨hgH, hgw, hgcard⟩
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro g hgA hgB
    have h1 := (Finset.mem_filter.mp hgA).2.2
    have h2 := (Finset.mem_filter.mp hgB).2
    omega
  have hAB_union : A ∪ B = R := by
    ext g
    simp only [Finset.mem_union, hA_eq, B, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hc : g.card ≤ k - 1
      · exact Or.inl ⟨h, hc⟩
      · exact Or.inr ⟨h, by omega⟩
  have hAB_card : A.card + B.card = vertexDegree H w - 2 := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, hR_card]
  have hsum_split : (e.card - 1) + (f.card - 1) +
      (∑ g ∈ A, (g.card - 1)) + (∑ g ∈ B, (g.card - 1)) ≤ n - 1 := by
    have h1 : ∑ g ∈ Ew, (g.card - 1) = (e.card - 1) + ∑ g ∈ Ew.erase e, (g.card - 1) :=
      (Finset.add_sum_erase Ew (fun g => g.card - 1) he_mem).symm
    have h2 : ∑ g ∈ Ew.erase e, (g.card - 1) = (f.card - 1) + ∑ g ∈ R, (g.card - 1) :=
      (Finset.add_sum_erase (Ew.erase e) (fun g => g.card - 1) hf_mem).symm
    have h3 : ∑ g ∈ R, (g.card - 1) = ∑ g ∈ A, (g.card - 1) + ∑ g ∈ B, (g.card - 1) := by
      rw [← hAB_union, Finset.sum_union hAB_disj]
    omega
  have hsum_AB_nat : (∑ g ∈ A, (g.card - 1)) + (∑ g ∈ B, (g.card - 1)) + 2 * k ≤ n + 1 := by
    rw [he_eq, hf_eq] at hsum_split
    omega
  have hsum_AB_real : (∑ g ∈ A, ((g.card - 1 : ℕ) : ℝ)) +
      (∑ g ∈ B, ((g.card - 1 : ℕ) : ℝ)) ≤ (n : ℝ) - 2 * (k : ℝ) + 1 := by
    have hreal : (∑ g ∈ A, ((g.card - 1 : ℕ) : ℝ)) +
        (∑ g ∈ B, ((g.card - 1 : ℕ) : ℝ)) + 2 * (k : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast hsum_AB_nat
    linarith only [hreal]
  have hA_low : (A.card : ℝ) * ((1 - δ) * Real.sqrt (n : ℝ) - 1) ≤
      ∑ g ∈ A, ((g.card - 1 : ℕ) : ℝ) := by
    calc (A.card : ℝ) * ((1 - δ) * Real.sqrt (n : ℝ) - 1)
        = ∑ _g ∈ A, ((1 - δ) * Real.sqrt (n : ℝ) - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ g ∈ A, ((g.card - 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum (fun g hg => ?_)
          have hgH : g ∈ H := (Finset.mem_filter.mp hg).1
          have hgs := hsize g hgH
          have hg_pos : 1 ≤ g.card := by
            have : (1 : ℝ) ≤ (g.card : ℝ) := by nlinarith only [hgs, hsq_ge, hδ_le]
            exact_mod_cast this
          rw [Nat.cast_sub hg_pos, Nat.cast_one]
          linarith only [hgs]
  have hB_low : (B.card : ℝ) * ((k : ℝ) - 1) ≤ ∑ g ∈ B, ((g.card - 1 : ℕ) : ℝ) := by
    calc (B.card : ℝ) * ((k : ℝ) - 1)
        = ∑ _g ∈ B, ((k : ℝ) - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ g ∈ B, ((g.card - 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum (fun g hg => ?_)
          have hgk : k ≤ g.card := (Finset.mem_filter.mp hg).2
          have hnat : k - 1 ≤ g.card - 1 := by omega
          have hreal : ((k - 1 : ℕ) : ℝ) ≤ ((g.card - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hreal
          exact hreal
  have hAB_real : (A.card : ℝ) + (B.card : ℝ) = ((vertexDegree H w - 2 : ℕ) : ℝ) := by
    exact_mod_cast hAB_card
  have hd_mul : ((vertexDegree H w - 2 : ℕ) : ℝ) * ((k : ℝ) - 1) ≤
      ((n : ℝ) - 2 * (k : ℝ) + 1) + (A.card : ℝ) * ((k : ℝ) - (1 - δ) * Real.sqrt (n : ℝ)) := by
    nlinarith only [hsum_AB_real, hA_low, hB_low, hAB_real]
  have hA_term : (A.card : ℝ) * ((k : ℝ) - (1 - δ) * Real.sqrt (n : ℝ)) ≤ (k : ℝ) - 2 := by
    have hdiff : (k : ℝ) - (1 - δ) * Real.sqrt (n : ℝ) ≤ δ * Real.sqrt (n : ℝ) + 1 := by
      linarith only [hk_le_sq]
    have hm_mul : (A.card : ℝ) * (3 * δ) ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * δ)).mp hm_le
      linarith only [this]
    have h1_δ : 10 ≤ δ * Real.sqrt (n : ℝ) := by
      have := (div_le_iff₀ hδ_pos).mp hsq_δ
      linarith only [this]
    have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
    have hpos_rhs : (0 : ℝ) ≤ δ * Real.sqrt (n : ℝ) + 1 := by positivity
    have hstep1 : (A.card : ℝ) * ((k : ℝ) - (1 - δ) * Real.sqrt (n : ℝ)) ≤
        (A.card : ℝ) * (δ * Real.sqrt (n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hdiff hA_nn
    have hstep2 : (A.card : ℝ) * (3 * δ) * (δ * Real.sqrt (n : ℝ) + 1) ≤
        1 * (δ * Real.sqrt (n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hm_mul hpos_rhs
    have h3δ_pos : (0 : ℝ) < 3 * δ := by positivity
    have hstep3 : 1 * (δ * Real.sqrt (n : ℝ) + 1) ≤ ((k : ℝ) - 2) * (3 * δ) := by
      have hk_half : Real.sqrt (n : ℝ) / 2 ≤ (k : ℝ) - 2 := by linarith only [hk_ge_sq, hsq_ge]
      have hmul := mul_le_mul_of_nonneg_right hk_half (le_of_lt h3δ_pos)
      linarith only [hmul, h1_δ]
    have hmul_3δ : (A.card : ℝ) * ((k : ℝ) - (1 - δ) * Real.sqrt (n : ℝ)) * (3 * δ) ≤
        ((k : ℝ) - 2) * (3 * δ) := by
      have hstep1' : (A.card : ℝ) * ((k : ℝ) - (1 - δ) * Real.sqrt (n : ℝ)) * (3 * δ) ≤
          (A.card : ℝ) * (δ * Real.sqrt (n : ℝ) + 1) * (3 * δ) :=
        mul_le_mul_of_nonneg_right hstep1 (le_of_lt h3δ_pos)
      have hstep2' : (A.card : ℝ) * (δ * Real.sqrt (n : ℝ) + 1) * (3 * δ) =
          (A.card : ℝ) * (3 * δ) * (δ * Real.sqrt (n : ℝ) + 1) := by ring
      linarith only [hstep1', hstep2', hstep2, hstep3]
    exact le_of_mul_le_mul_right hmul_3δ h3δ_pos
  have hlo_real : (k : ℝ) ^ 2 - (k : ℝ) + 2 ≤ (n : ℝ) := by
    have hnat : k ^ 2 + 2 ≤ n + k := by omega
    have hreal : (k : ℝ) ^ 2 + 2 ≤ (n : ℝ) + (k : ℝ) := by exact_mod_cast hnat
    linarith only [hreal]
  have hk_real : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_big
  have hd_le : ((vertexDegree H w - 2 : ℕ) : ℝ) ≤ (n : ℝ) - 2 - ((k : ℝ) - 1) ^ 2 := by
    have hid : ((n : ℝ) - 2 - ((k : ℝ) - 1) ^ 2) * ((k : ℝ) - 1) - ((n : ℝ) - (k : ℝ) - 1) =
        ((n : ℝ) - ((k : ℝ) ^ 2 - (k : ℝ) + 2)) * ((k : ℝ) - 2) := by ring
    have hnn : (0 : ℝ) ≤ ((n : ℝ) - ((k : ℝ) ^ 2 - (k : ℝ) + 2)) * ((k : ℝ) - 2) :=
      mul_nonneg (by linarith only [hlo_real]) (by linarith only [hk_real])
    have hmul_le : ((vertexDegree H w - 2 : ℕ) : ℝ) * ((k : ℝ) - 1) ≤
        ((n : ℝ) - 2 - ((k : ℝ) - 1) ^ 2) * ((k : ℝ) - 1) := by
      linarith only [hd_mul, hA_term, hid, hnn]
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith only [hk_real]
    exact le_of_mul_le_mul_right hmul_le hk1_pos
  have hfinal_real : ((((k - 1) * (k - 1) + (vertexDegree H w - 2) + 2 : ℕ) : ℝ)) ≤ (n : ℝ) := by
    have hsub_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hsq_eq : ((k : ℝ) - 1) * ((k : ℝ) - 1) = ((k : ℝ) - 1) ^ 2 := (sq _).symm
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hsub_cast, hsq_eq]
    linarith only [hd_le]
  have hfinal_nat : (k - 1) * (k - 1) + (vertexDegree H w - 2) + 2 ≤ n := by
    exact_mod_cast hfinal_real
  rw [he_eq, hf_eq] at hcommon
  omega

/-- Proposition 5.5 of Kang--Kelly--Kühn--Methuku--Osthus (Section 5, p. 11). -/
theorem prop55 : Prop55Statement := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro δ hδ_pos hδ_le
  refine ⟨max 1000000 (Nat.ceil (100 / δ ^ 2)), by omega, ?_⟩
  intro n k hn hk_lo hk_hi V _ _ hcardV H hLin hsize e he f hf hne he_le hf_le w hwe hwf hcond
  have hn_big : 1000000 ≤ n := le_trans (le_max_left _ _) hn
  have hn_δ : (100 / δ ^ 2 : ℝ) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (100 / δ ^ 2) ≤ n := le_trans (le_max_right _ _) hn
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hsq_ge : (1000 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 : (1000 : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
      linarith only [this]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)] at h2
  have hsq_δ : 10 / δ ≤ Real.sqrt (n : ℝ) := by
    have h1 : (10 / δ) ^ 2 ≤ (n : ℝ) := by
      have hsq_eq : (10 / δ) ^ 2 = 100 / δ ^ 2 := by ring
      linarith only [hn_δ, hsq_eq]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hk_big : 100 ≤ k := by
    by_contra hk_lt
    push_neg at hk_lt
    nlinarith only [hk_lt, hk_hi, hn_big]
  have hk_ge_sq : Real.sqrt (n : ℝ) - 1 ≤ (k : ℝ) := by
    have h1 : (n : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have hhi : (n : ℝ) ≤ (k : ℝ) ^ 2 + (k : ℝ) + 1 := by exact_mod_cast hk_hi
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
      nlinarith only [hhi, hk_nn]
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at h2
    linarith only [h2]
  have hk_le_sq : (k : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
    have hlo : (k : ℝ) ^ 2 - (k : ℝ) + 2 ≤ (n : ℝ) := by
      have hnat : k ^ 2 + 2 ≤ n + k := by omega
      have hreal : (k : ℝ) ^ 2 + 2 ≤ (n : ℝ) + (k : ℝ) := by exact_mod_cast hnat
      linarith only [hreal]
    have h1 : ((k : ℝ) - 1) ^ 2 ≤ (n : ℝ) := by
      have hk_real : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_big
      nlinarith only [hlo, hk_real]
    have h2 := Real.sqrt_le_sqrt h1
    have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_big
      linarith only [this]
    rw [Real.sqrt_sq hk1_nn] at h2
    linarith only [h2]
  have hcommon := common_nb_le hLin he hf hne hwe hwf
  have hsum_w : ∑ g ∈ H.filter (fun g => w ∈ g), (g.card - 1) ≤ n - 1 := by
    simpa [hcardV] using sum_erase_le_pred hLin w
  refine ⟨hne, Finset.nonempty_iff_ne_empty.mp ⟨w, Finset.mem_inter.mpr ⟨hwe, hwf⟩⟩, ?_⟩
  by_cases hlt : e.card ≤ k - 1 ∨ f.card ≤ k - 1
  · exact prop55_case1 hδ_le hk_lo hk_big hsq_ge hk_ge_sq hsize he_le hf_le hcommon hsum_w hlt
  · have hm_le : (((H.filter (fun e' => w ∈ e' ∧ e'.card ≤ k - 1)).card : ℝ) ≤ 1 / (3 * δ)) := by
      rcases hcond with h1 | h2 | h3
      · exact absurd (Or.inl h1) hlt
      · exact absurd (Or.inr h2) hlt
      · exact h3
    push_neg at hlt
    exact prop55_case2 hδ_pos hδ_le hk_lo hk_big hsq_ge hsq_δ hk_ge_sq hk_le_sq hsize
      he hf hne (by omega) (by omega) hwe hwf hcommon hsum_w hm_le

end ErdosFaberLovasz.Impl.Thm61Fixed.Lem51Aux.Prop55
