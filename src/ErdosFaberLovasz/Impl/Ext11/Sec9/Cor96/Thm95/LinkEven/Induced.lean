import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Induced subgraph lower-regularity helpers
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven

open ErdosFaberLovasz.Specs.Ext11Framework

/-- Induced subgraph of `G` on `Subtype (· ∈ R)`. -/
noncomputable def inducedGraph {V : Type} [DecidableEq V]
    (G : Finset (Finset V)) (R : Finset V) : Finset (Finset {x : V // x ∈ R}) := by
  classical
  exact (G.filter (fun e => e ⊆ R)).image (fun e => R.attach.filter (fun x => x.1 ∈ e))

lemma mem_inducedGraph_pair {V : Type} [DecidableEq V]
    {G : Finset (Finset V)} {R : Finset V} {x y : {v : V // v ∈ R}} :
    ({x, y} : Finset {v : V // v ∈ R}) ∈ inducedGraph G R ↔ ({x.1, y.1} : Finset V) ∈ G := by
  classical
  unfold inducedGraph
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨heG, heR⟩, heq⟩
    have hval : e = {x.1, y.1} := by
      ext z; constructor
      · intro hz
        have hzm : (⟨z, heR hz⟩ : {v : V // v ∈ R}) ∈ ({x, y} : Finset {v : V // v ∈ R}) := by
          rw [← heq]; simp [hz]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzm ⊢
        rcases hzm with h | h <;> [left; right] <;> exact congrArg Subtype.val h
      · intro hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (Finset.mem_filter.mp (heq.symm ▸ by simp : x ∈ R.attach.filter (fun w => w.1 ∈ e))).2
        · exact (Finset.mem_filter.mp (heq.symm ▸ by simp : y ∈ R.attach.filter (fun w => w.1 ∈ e))).2
    exact hval ▸ heG
  · intro hxyG
    refine ⟨{x.1, y.1}, ⟨hxyG, ?_⟩, ?_⟩
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact x.2; exact y.2
    · ext z
      simp only [Finset.mem_filter, Finset.mem_attach, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with h | h <;> [left; right] <;> exact Subtype.ext h,
        fun h => by rcases h with rfl | rfl <;> [left; right] <;> rfl⟩

lemma inducedGraph_card_two {V : Type} [DecidableEq V]
    {G : Finset (Finset V)} (hG2 : ∀ e ∈ G, e.card = 2) (R : Finset V) :
    ∀ e' ∈ inducedGraph G R, e'.card = 2 := by
  classical
  intro e' he'
  rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
  have he' := Finset.mem_filter.mp he
  have hbij : (R.attach.filter (fun x => x.1 ∈ e)).card = e.card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ h; exact Subtype.ext h
    · intro z hz; exact ⟨⟨z, he'.2 hz⟩, by simp [hz], rfl⟩
  rw [hbij, hG2 e he'.1]

lemma inducedGraph_lowerRegular {V : Type} [Fintype V] [DecidableEq V]
    {p ε : ℝ} (hε0 : 0 < ε) {G : Finset (Finset V)} (hG2 : ∀ e ∈ G, e.card = 2)
    (hLR : IsLowerRegular p ε G) {R : Finset V}
    (hR : (Fintype.card V : ℝ) / 5 ≤ (R.card : ℝ)) :
    IsLowerRegular p (5 * ε) (inducedGraph G R) := by
  classical
  intro S T hdisj hS hT
  have hcardR : Fintype.card {x : V // x ∈ R} = R.card := Fintype.card_coe R
  rw [hcardR] at hS hT
  let S' : Finset V := S.image Subtype.val
  let T' : Finset V := T.image Subtype.val
  have hS'_card : S'.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
  have hT'_card : T'.card = T.card := Finset.card_image_of_injective T Subtype.val_injective
  have hdisj' : Disjoint S' T' := by
    rw [Finset.disjoint_left]
    intro v hvS hvT
    rcases Finset.mem_image.mp hvS with ⟨x, hxS, rfl⟩
    rcases Finset.mem_image.mp hvT with ⟨y, hyT, hyx⟩
    exact Finset.disjoint_left.mp hdisj hxS ((Subtype.ext hyx.symm) ▸ hyT)
  have hS'_ge : ε * (Fintype.card V : ℝ) ≤ (S'.card : ℝ) := by rw [hS'_card]; nlinarith only [hS, hR, hε0]
  have hT'_ge : ε * (Fintype.card V : ℝ) ≤ (T'.card : ℝ) := by rw [hT'_card]; nlinarith only [hT, hR, hε0]
  have hcross := hLR S' T' hdisj' hS'_ge hT'_ge
  have hsubR : ∀ e ∈ crossEdges G S' T', e ⊆ R := by
    intro e he
    have he' := Finset.mem_filter.mp he
    rcases he'.2.1 with ⟨u, hu⟩; rcases he'.2.2 with ⟨w, hw⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hu).2 with ⟨u', hu'S, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hw).2 with ⟨w', hw'T, rfl⟩
    have huw : u'.1 ≠ w'.1 := fun h =>
      Finset.disjoint_left.mp hdisj hu'S ((Subtype.ext h) ▸ hw'T)
    have he_eq : e = {u'.1, w'.1} := by
      have hsub : ({u'.1, w'.1} : Finset V) ⊆ e := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (Finset.mem_inter.mp hu).1
        · exact (Finset.mem_inter.mp hw).1
      exact (Finset.eq_of_subset_of_card_le hsub
        (le_of_eq (by rw [Finset.card_pair huw, hG2 e he'.1]))).symm
    rw [he_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl; exact u'.2; exact w'.2
  have hcard_le : (crossEdges G S' T').card ≤ (crossEdges (inducedGraph G R) S T).card := by
    refine Finset.card_le_card_of_injOn (fun e => R.attach.filter (fun x => x.1 ∈ e)) ?_ ?_
    · intro e he
      have he' := Finset.mem_filter.mp he
      rcases he'.2.1 with ⟨u, hu⟩; rcases he'.2.2 with ⟨w, hw⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hu).2 with ⟨u', hu'S, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hw).2 with ⟨w', hw'T, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he'.1, hsubR e he⟩, rfl⟩,
        ⟨u', Finset.mem_inter.mpr ⟨by simp [(Finset.mem_inter.mp hu).1], hu'S⟩⟩,
        ⟨w', Finset.mem_inter.mpr ⟨by simp [(Finset.mem_inter.mp hw).1], hw'T⟩⟩⟩
    · intro e₁ he₁ e₂ he₂ heq
      dsimp only at heq
      ext z; constructor
      · intro hz
        have h1 : (⟨z, hsubR e₁ he₁ hz⟩ : {x : V // x ∈ R}) ∈ R.attach.filter (fun x => x.1 ∈ e₁) := by simp [hz]
        rw [heq] at h1; exact (Finset.mem_filter.mp h1).2
      · intro hz
        have h2 : (⟨z, hsubR e₂ he₂ hz⟩ : {x : V // x ∈ R}) ∈ R.attach.filter (fun x => x.1 ∈ e₂) := by simp [hz]
        rw [← heq] at h2; exact (Finset.mem_filter.mp h2).2
  have hcard_le_real : ((crossEdges G S' T').card : ℝ) ≤
      ((crossEdges (inducedGraph G R) S T).card : ℝ) := by exact_mod_cast hcard_le
  rw [hS'_card, hT'_card] at hcross
  have hST_nn : (0 : ℝ) ≤ (S.card : ℝ) * (T.card : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  nlinarith only [hcross, hcard_le_real, hε0, hST_nn]

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven
