import Mathlib
import ErdosFaberLovasz.Specs.Lem51Aux

/-!
# Section 5 Assembly: Proof of `Lemma51Fixed` from Observation 5.2 and Propositions 5.3--5.5

This file proves `ErdosFaberLovasz.Specs.Lem51Aux.Lem51AssemblyStatement`, assembling
Lemma 5.1 of Kang--Kelly--Kühn--Methuku--Osthus (Section 5, pp. 11--13) from:
* `Obs52Statement` (co-line matching of size `≥ |H| - n`),
* `Prop53Statement` (`|H| - n` pairwise-intersecting useful pairs),
* `Prop54Statement` (`A ⊆ H` with `4(|H| - n) ≤ |A|` and all intersecting pairs in `A` useful),
* `Prop55Statement` (criterion for `{e, f}` to be useful when `|e|, |f| ≤ k`).
-/

namespace ErdosFaberLovasz.Impl.Thm61Fixed.Lem51Aux.Assembly

open scoped BigOperators Classical
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Thm61Fixed
open ErdosFaberLovasz.Specs.Lem51Aux

section Helpers

/-- Cardinality of off-diagonal pairs in `s ×ˢ s`. -/
private lemma card_offDiag {α : Type} [DecidableEq α] (s : Finset α) :
    ((s ×ˢ s).filter (fun p => p.1 ≠ p.2)).card = s.card * (s.card - 1) := by
  let off := (s ×ˢ s).filter (fun p => p.1 ≠ p.2)
  have h1 : off ∪ s.image (fun v => (v, v)) = s ×ˢ s := by
    ext ⟨u, v⟩
    simp only [off, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro (⟨⟨hu, hv⟩, _⟩ | ⟨w, hw, rfl, rfl⟩)
      · exact ⟨hu, hv⟩
      · exact ⟨hw, hw⟩
    · rintro ⟨hu, hv⟩
      by_cases huv : u = v
      · exact Or.inr ⟨u, hu, rfl, huv⟩
      · exact Or.inl ⟨⟨hu, hv⟩, huv⟩
  have hdisj : Disjoint off (s.image (fun v => (v, v))) := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    rw [Finset.mem_filter] at h1
    rw [Finset.mem_image] at h2
    rcases h2 with ⟨w, _, hw⟩
    rw [Prod.mk.injEq] at hw
    exact h1.2 (hw.1.symm.trans hw.2)
  have hdiag : (s.image (fun v => (v, v))).card = s.card :=
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.injEq ..).mp h |>.1)
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [h1, Finset.card_product, hdiag] at hsum
  change off.card = s.card * (s.card - 1)
  cases hc : s.card with
  | zero => rw [hc] at hsum; simp at hsum; omega
  | succ m =>
    rw [hc] at hsum
    simp only [Nat.add_sub_cancel]
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

/-- In any linear hypergraph `H` on `n` vertices, `∑ e ∈ H, |e|(|e| - 1) ≤ n(n - 1)`. -/
private lemma linear_volume_bound {V : Type} [Fintype V] [DecidableEq V]
    {n : ℕ} (hcard : Fintype.card V = n)
    {H : Finset (Finset V)} (hlin : IsLinearHypergraph H) :
    ∑ e ∈ H, e.card * (e.card - 1) ≤ n * (n - 1) := by
  let offDiag : Finset (V × V) := ((Finset.univ : Finset V) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2)
  let edgePairs : Finset V → Finset (V × V) := fun e => (e ×ˢ e).filter (fun p => p.1 ≠ p.2)
  have hpw : (H : Set (Finset V)).PairwiseDisjoint edgePairs := by
    intro e1 he1 e2 he2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [edgePairs, Finset.mem_filter, Finset.mem_product] at h1 h2
    have hsub : ({u, v} : Finset V) ⊆ e1 ∩ e2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨h1.1.1, h2.1.1⟩
      · exact Finset.mem_inter.mpr ⟨h1.1.2, h2.1.2⟩
    have h2card : 2 ≤ (e1 ∩ e2).card := by
      calc 2 = ({u, v} : Finset V).card := (Finset.card_pair h1.2).symm
        _ ≤ (e1 ∩ e2).card := Finset.card_le_card hsub
    have hlin1 := hlin he1 he2 hne
    omega
  have hsub : H.biUnion edgePairs ⊆ offDiag := by
    intro ⟨u, v⟩ hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨e, _, he⟩
    simp only [edgePairs, Finset.mem_filter] at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, he.2⟩
  calc ∑ e ∈ H, e.card * (e.card - 1)
      = ∑ e ∈ H, (edgePairs e).card := Finset.sum_congr rfl (fun e _ => (card_offDiag e).symm)
    _ = (H.biUnion edgePairs).card := (Finset.card_biUnion hpw).symm
    _ ≤ offDiag.card := Finset.card_le_card hsub
    _ = n * (n - 1) := by rw [card_offDiag, Finset.card_univ, hcard]

/-- In a linear hypergraph, if every edge in `S` has cardinality `k`, then at any vertex `w`,
`(S.filter (w ∈ ·)).card * (k - 1) ≤ n - 1`. -/
private lemma deg_uniform_mul_le {V : Type} [Fintype V] [DecidableEq V]
    {n k : ℕ} (hcard : Fintype.card V = n)
    {H S : Finset (Finset V)} (hlin : IsLinearHypergraph H) (hSH : S ⊆ H)
    (hunif : ∀ e ∈ S, e.card = k) (w : V) :
    (S.filter (fun e => w ∈ e)).card * (k - 1) ≤ n - 1 := by
  let Sw := S.filter (fun e => w ∈ e)
  have hpw : (Sw : Set (Finset V)).PairwiseDisjoint (fun e => e.erase w) := by
    intro e1 he1 e2 he2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu1 hu2
    rw [Finset.mem_erase] at hu1 hu2
    rw [Finset.mem_coe, Finset.mem_filter] at he1 he2
    have hsub : ({u, w} : Finset V) ⊆ e1 ∩ e2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hu1.2, hu2.2⟩
      · exact Finset.mem_inter.mpr ⟨he1.2, he2.2⟩
    have h2 : 2 ≤ (e1 ∩ e2).card := by
      calc 2 = ({u, w} : Finset V).card := (Finset.card_pair hu1.1).symm
        _ ≤ (e1 ∩ e2).card := Finset.card_le_card hsub
    have hlin1 := hlin (hSH he1.1) (hSH he2.1) hne
    omega
  have hsub : Sw.biUnion (fun e => e.erase w) ⊆ Finset.univ.erase w := by
    intro u hu
    rw [Finset.mem_biUnion] at hu
    rcases hu with ⟨e, _, hue⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hue).1, Finset.mem_univ _⟩
  have hsum : (Sw.biUnion (fun e => e.erase w)).card = Sw.card * (k - 1) := by
    rw [Finset.card_biUnion hpw]
    calc ∑ e ∈ Sw, (e.erase w).card
        = ∑ _e ∈ Sw, (k - 1) := by
          refine Finset.sum_congr rfl (fun e he => ?_)
          rw [Finset.mem_filter] at he
          rw [Finset.card_erase_of_mem he.2, hunif e he.1]
      _ = Sw.card * (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
  calc Sw.card * (k - 1)
      = (Sw.biUnion (fun e => e.erase w)).card := hsum.symm
    _ ≤ (Finset.univ.erase w).card := Finset.card_le_card hsub
    _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hcard]

/-- Dual volume bound on a subset `S ⊆ H` of a linear hypergraph:
`∑ w ∈ W, d_S(w) * (d_S(w) - 1) ≤ |S|^2`. -/
private lemma dual_linear_volume_bound {V : Type} [DecidableEq V]
    {H S : Finset (Finset V)} (hlin : IsLinearHypergraph H) (hSH : S ⊆ H)
    (W : Finset V) :
    ∑ w ∈ W, (S.filter (fun e => w ∈ e)).card * ((S.filter (fun e => w ∈ e)).card - 1) ≤
      S.card * S.card := by
  let Q : V → Finset (Finset V × Finset V) := fun w =>
    ((S.filter (fun e => w ∈ e)) ×ˢ (S.filter (fun e => w ∈ e))).filter (fun p => p.1 ≠ p.2)
  have hpw : (W : Set V).PairwiseDisjoint Q := by
    intro w1 _ w2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ⟨e1, e2⟩ h1 h2
    simp only [Q, Finset.mem_filter, Finset.mem_product] at h1 h2
    have hsub : ({w1, w2} : Finset V) ⊆ e1 ∩ e2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨h1.1.1.2, h1.1.2.2⟩
      · exact Finset.mem_inter.mpr ⟨h2.1.1.2, h2.1.2.2⟩
    have h2card : 2 ≤ (e1 ∩ e2).card := by
      calc 2 = ({w1, w2} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ (e1 ∩ e2).card := Finset.card_le_card hsub
    have hlin1 := hlin (hSH h1.1.1.1) (hSH h1.1.2.1) h1.2
    omega
  have hsub : W.biUnion Q ⊆ S ×ˢ S := by
    intro ⟨e1, e2⟩ hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨w, _, hw⟩
    simp only [Q, Finset.mem_filter, Finset.mem_product] at hw
    exact Finset.mem_product.mpr ⟨hw.1.1.1, hw.1.2.1⟩
  calc ∑ w ∈ W, (S.filter (fun e => w ∈ e)).card * ((S.filter (fun e => w ∈ e)).card - 1)
      = ∑ w ∈ W, (Q w).card := Finset.sum_congr rfl (fun w _ => (card_offDiag _).symm)
    _ = (W.biUnion Q).card := (Finset.card_biUnion hpw).symm
    _ ≤ (S ×ˢ S).card := Finset.card_le_card hsub
    _ = S.card * S.card := Finset.card_product S S

/-- Existence of a maximum-size co-line matching in `H`: its complement `H \ V(M)` is
pairwise intersecting. -/
private lemma exists_maximal_coline_matching {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) :
    ∃ (m : ℕ) (M : Fin m → Finset V × Finset V),
      IsCoLineMatching H M ∧
      let VN := Finset.univ.image (fun i => (M i).1) ∪ Finset.univ.image (fun i => (M i).2)
      VN.card ≤ 2 * m ∧
      ∀ e ∈ H \ VN, ∀ f ∈ H \ VN, e ≠ f → e ∩ f ≠ ∅ := by
  have hbdd : ∀ m : ℕ, (∃ M : Fin m → Finset V × Finset V, IsCoLineMatching H M) → m ≤ H.card := by
    intro m ⟨M, hM⟩
    have hinj : Function.Injective (fun i : Fin m => (M i).1) := by
      intro i j hij
      by_contra hne
      exact (hM.2 i j hne).1 hij
    have hsub : Finset.univ.image (fun i : Fin m => (M i).1) ⊆ H := by
      intro e he
      rw [Finset.mem_image] at he
      rcases he with ⟨i, _, rfl⟩
      exact (hM.1 i).1
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.image (fun i : Fin m => (M i).1)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ H.card := Finset.card_le_card hsub
  let P : ℕ → Prop := fun m => ∃ M : Fin m → Finset V × Finset V, IsCoLineMatching H M
  have hP0 : P 0 := ⟨fun i => Fin.elim0 i, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  let S : Finset ℕ := (Finset.range (H.card + 1)).filter P
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP0⟩⟩
  let m := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  rcases (Finset.mem_filter.mp hm_mem).2 with ⟨M, hM⟩
  refine ⟨m, M, hM, ?_, ?_⟩
  · calc (Finset.univ.image (fun i => (M i).1) ∪ Finset.univ.image (fun i => (M i).2)).card
        ≤ (Finset.univ.image (fun i => (M i).1)).card +
            (Finset.univ.image (fun i => (M i).2)).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin m)).card + (Finset.univ : Finset (Fin m)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * m := by simp; omega
  · intro e he f hf hne hinter
    rw [Finset.mem_sdiff] at he hf
    let M' : Fin (m + 1) → Finset V × Finset V := fun i =>
      if hi : i.1 < m then M ⟨i.1, hi⟩ else (e, f)
    have hM' : IsCoLineMatching H M' := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · dsimp only [M']
        by_cases hi : i.1 < m
        · rw [dif_pos hi]; exact hM.1 ⟨i.1, hi⟩
        · rw [dif_neg hi]; exact ⟨he.1, hf.1, hne, hinter⟩
      · dsimp only [M']
        by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
        · rw [dif_pos hi, dif_pos hj]
          exact hM.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (congrArg (fun x : Fin m => x.1) h)))
        · rw [dif_pos hi, dif_neg hj]
          refine ⟨fun h => he.2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, h⟩)),
                  fun h => hf.2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, h⟩)),
                  fun h => he.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, h⟩)),
                  fun h => hf.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, h⟩))⟩
        · rw [dif_neg hi, dif_pos hj]
          refine ⟨fun h => he.2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, h.symm⟩)),
                  fun h => he.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, h.symm⟩)),
                  fun h => hf.2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, h.symm⟩)),
                  fun h => hf.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, h.symm⟩))⟩
        · exact absurd (Fin.ext (by omega)) hij
    have hm1_le : m + 1 ≤ H.card := hbdd (m + 1) ⟨M', hM'⟩
    have hm1_mem : m + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨M', hM'⟩⟩
    have hle := Finset.le_max' S (m + 1) hm1_mem
    omega

/-- Greedy extraction of `t` pairwise disjoint pairs `(f (2i), f (2i+1))` in `S` satisfying `P`,
whenever every `a ∈ S` has at most `B` bad partners in `S` and `2 * t + B + 1 ≤ S.card`. -/
private lemma greedy_pairs {α : Type} [DecidableEq α]
    (S : Finset α) (P : α → α → Prop) [DecidableRel P]
    (B : ℕ) (hbad : ∀ a ∈ S, (S.filter (fun b => ¬ P a b)).card ≤ B) :
    ∀ t : ℕ, 2 * t + B + 1 ≤ S.card →
      ∃ f : Fin (2 * t) → α,
        Function.Injective f ∧
        (∀ i, f i ∈ S) ∧
        (∀ i : Fin t, P (f ⟨2 * i.1, by omega⟩) (f ⟨2 * i.1 + 1, by omega⟩)) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ t ih =>
    intro hcard
    obtain ⟨f, hinj, hmem, hP⟩ := ih (by omega)
    let used : Finset α := Finset.univ.image f
    have hused_card : used.card = 2 * t := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have ha_ne : (S \ used).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : S.card - used.card ≤ (S \ used).card := Finset.le_card_sdiff used S
      omega
    obtain ⟨a, ha⟩ := ha_ne
    rw [Finset.mem_sdiff] at ha
    let forbid : Finset α := used ∪ {a} ∪ S.filter (fun b => ¬ P a b)
    have hforbid_card : forbid.card ≤ 2 * t + 1 + B := by
      calc forbid.card
          ≤ (used ∪ {a}).card + (S.filter (fun b => ¬ P a b)).card := Finset.card_union_le _ _
        _ ≤ (used.card + ({a} : Finset α).card) + B :=
            Nat.add_le_add (Finset.card_union_le _ _) (hbad a ha.1)
        _ = 2 * t + 1 + B := by rw [hused_card, Finset.card_singleton]
    have hb_ne : (S \ forbid).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : S.card - forbid.card ≤ (S \ forbid).card := Finset.le_card_sdiff forbid S
      omega
    obtain ⟨b, hb⟩ := hb_ne
    rw [Finset.mem_sdiff] at hb
    have hb_not_used : b ∉ used := fun h => hb.2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hb_ne_a : b ≠ a := fun h => hb.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))
    have hPab : P a b := by
      by_contra hnot
      exact hb.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb.1, hnot⟩))
    let f' : Fin (2 * (t + 1)) → α := fun i =>
      if hi : i.1 < 2 * t then f ⟨i.1, hi⟩
      else if i.1 = 2 * t then a
      else b
    refine ⟨f', ?_, ?_, ?_⟩
    · intro i j hij
      dsimp only [f'] at hij
      by_cases hi : i.1 < 2 * t <;> by_cases hj : j.1 < 2 * t
      · rw [dif_pos hi, dif_pos hj] at hij
        exact Fin.ext (congrArg (fun x : Fin (2 * t) => x.1) (hinj hij))
      · rw [dif_pos hi, dif_neg hj] at hij
        by_cases hja : j.1 = 2 * t
        · rw [if_pos hja] at hij
          exact absurd (Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, hij⟩) ha.2
        · rw [if_neg hja] at hij
          exact absurd (Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, hij⟩) hb_not_used
      · rw [dif_neg hi, dif_pos hj] at hij
        by_cases hia : i.1 = 2 * t
        · rw [if_pos hia] at hij
          exact absurd (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, hij.symm⟩) ha.2
        · rw [if_neg hia] at hij
          exact absurd (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, hij.symm⟩) hb_not_used
      · rw [dif_neg hi, dif_neg hj] at hij
        by_cases hia : i.1 = 2 * t <;> by_cases hja : j.1 = 2 * t
        · exact Fin.ext (by omega)
        · rw [if_pos hia, if_neg hja] at hij; exact absurd hij.symm hb_ne_a
        · rw [if_neg hia, if_pos hja] at hij; exact absurd hij hb_ne_a
        · exact Fin.ext (by omega)
    · intro i
      dsimp only [f']
      by_cases hi : i.1 < 2 * t
      · rw [dif_pos hi]; exact hmem ⟨i.1, hi⟩
      · rw [dif_neg hi]
        by_cases hia : i.1 = 2 * t
        · rw [if_pos hia]; exact ha.1
        · rw [if_neg hia]; exact hb.1
    · intro i
      by_cases hi : i.1 < t
      · dsimp only [f']
        have h1 : 2 * i.1 < 2 * t := by omega
        have h2 : 2 * i.1 + 1 < 2 * t := by omega
        rw [dif_pos h1, dif_pos h2]
        exact hP ⟨i.1, hi⟩
      · dsimp only [f']
        have h1 : ¬ (2 * i.1 < 2 * t) := by omega
        have h2 : 2 * i.1 = 2 * t := by omega
        have h3 : ¬ (2 * i.1 + 1 < 2 * t) := by omega
        have h4 : ¬ (2 * i.1 + 1 = 2 * t) := by omega
        rw [dif_neg h1, if_pos h2, dif_neg h3, if_neg h4]
        exact hPab

/-- Master volume inequality `(n - 1) * t ≤ 2 * k * |A_+| + 3 * δ * n * |A_-|`. -/
private lemma master_volume_ineq {V : Type} [Fintype V] [DecidableEq V]
    {n k t : ℕ} {δ : ℝ}
    (hcard : Fintype.card V = n) (hn10000 : 10000 ≤ n) (hk_ge10 : 10 ≤ k)
    (hn_le_k : n ≤ k ^ 2 + k + 1)
    (hδ_pos : 0 < δ) (hδ_small : δ ≤ 1 / 1000)
    (hsqn_ge100 : (100 : ℝ) ≤ Real.sqrt (n : ℝ))
    (hsqn_ge_5δ : 5 / δ ≤ Real.sqrt (n : ℝ))
    (hk_le_sqn : (k : ℝ) ≤ Real.sqrt (n : ℝ) + 1)
    {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    (hsize : ∀ e ∈ H, (1 - δ) * Real.sqrt (n : ℝ) ≤ (e.card : ℝ))
    (hH_eq : H.card = n + t) :
    ((n : ℝ) - 1) * (t : ℝ) ≤
      2 * (k : ℝ) * ((H.filter (fun e => e.card = k)).card : ℝ) +
      3 * δ * (n : ℝ) * ((H.filter (fun e => e.card ≤ k - 1)).card : ℝ) := by
  let A_minus : Finset (Finset V) := H.filter (fun e => e.card ≤ k - 1)
  let A_plus : Finset (Finset V) := H.filter (fun e => e.card = k)
  let B : Finset (Finset V) := H.filter (fun e => k + 1 ≤ e.card)
  have hdisj_mp : Disjoint A_minus A_plus := by
    rw [Finset.disjoint_left]; intro e h1 h2; rw [Finset.mem_filter] at h1 h2; omega
  have hdisj_mB : Disjoint A_minus B := by
    rw [Finset.disjoint_left]; intro e h1 h2; rw [Finset.mem_filter] at h1 h2; omega
  have hdisj_pB : Disjoint A_plus B := by
    rw [Finset.disjoint_left]; intro e h1 h2; rw [Finset.mem_filter] at h1 h2; omega
  have hH_union : H = A_minus ∪ A_plus ∪ B := by
    ext e
    simp only [A_minus, A_plus, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      by_cases h1 : e.card ≤ k - 1
      · exact Or.inl (Or.inl ⟨he, h1⟩)
      · by_cases h2 : e.card = k
        · exact Or.inl (Or.inr ⟨he, h2⟩)
        · exact Or.inr ⟨he, by omega⟩
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  have hcard_part : H.card = A_minus.card + A_plus.card + B.card := by
    rw [hH_union, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_mB, hdisj_pB⟩),
      Finset.card_union_of_disjoint hdisj_mp]
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := by linarith
  have hvolN := linear_volume_bound hcard hlin
  have hsum_split : ∑ e ∈ H, e.card * (e.card - 1) =
      (∑ e ∈ A_minus, e.card * (e.card - 1)) +
      (∑ e ∈ A_plus, e.card * (e.card - 1)) +
      (∑ e ∈ B, e.card * (e.card - 1)) := by
    rw [hH_union, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_mB, hdisj_pB⟩),
      Finset.sum_union hdisj_mp]
  have hvolR : (∑ e ∈ A_minus, ((e.card * (e.card - 1) : ℕ) : ℝ)) +
      (∑ e ∈ A_plus, ((e.card * (e.card - 1) : ℕ) : ℝ)) +
      (∑ e ∈ B, ((e.card * (e.card - 1) : ℕ) : ℝ)) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 : ((∑ e ∈ H, e.card * (e.card - 1) : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hvolN
    rw [hsum_split, Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h1
    exact h1
  have hB_lb : (B.card : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) ≤
      ∑ e ∈ B, ((e.card * (e.card - 1) : ℕ) : ℝ) := by
    calc (B.card : ℝ) * ((k : ℝ) * ((k : ℝ) + 1))
        = ∑ _e ∈ B, ((k : ℝ) * ((k : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ B, ((e.card * (e.card - 1) : ℕ) : ℝ) := by
        refine Finset.sum_le_sum (fun e he => ?_)
        have hk1 : k + 1 ≤ e.card := (Finset.mem_filter.mp he).2
        have hnat : k * (k + 1) ≤ e.card * (e.card - 1) := by
          have := Nat.mul_le_mul hk1 (show k ≤ e.card - 1 by omega)
          linarith
        have hcast : ((k * (k + 1) : ℕ) : ℝ) ≤ ((e.card * (e.card - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
        exact hcast
  have hAp_lb : (A_plus.card : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) ≤
      ∑ e ∈ A_plus, ((e.card * (e.card - 1) : ℕ) : ℝ) := by
    calc (A_plus.card : ℝ) * ((k : ℝ) * ((k : ℝ) - 1))
        = ∑ _e ∈ A_plus, ((k : ℝ) * ((k : ℝ) - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ A_plus, ((e.card * (e.card - 1) : ℕ) : ℝ) := by
        refine Finset.sum_le_sum (fun e he => ?_)
        have hek : e.card = k := (Finset.mem_filter.mp he).2
        rw [hek, Nat.cast_mul, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  have hL_lb : (A_minus.card : ℝ) * ((1 - δ) * Real.sqrt (n : ℝ) * ((1 - δ) * Real.sqrt (n : ℝ) - 1)) ≤
      ∑ e ∈ A_minus, ((e.card * (e.card - 1) : ℕ) : ℝ) := by
    calc (A_minus.card : ℝ) * ((1 - δ) * Real.sqrt (n : ℝ) * ((1 - δ) * Real.sqrt (n : ℝ) - 1))
        = ∑ _e ∈ A_minus, ((1 - δ) * Real.sqrt (n : ℝ) * ((1 - δ) * Real.sqrt (n : ℝ) - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ A_minus, ((e.card * (e.card - 1) : ℕ) : ℝ) := by
        refine Finset.sum_le_sum (fun e he => ?_)
        have heH : e ∈ H := (Finset.mem_filter.mp he).1
        have hsz := hsize e heH
        have hge1 : (1 : ℝ) ≤ (1 - δ) * Real.sqrt (n : ℝ) := by nlinarith only [hδ_small, hsqn_ge100]
        have he_ge1 : 1 ≤ e.card := by
          have : (1 : ℝ) ≤ (e.card : ℝ) := le_trans hge1 hsz
          exact_mod_cast this
        rw [Nat.cast_mul, Nat.cast_sub he_ge1, Nat.cast_one]
        nlinarith only [hge1, hsz]
  have hB_eq : (B.card : ℝ) = (n : ℝ) + (t : ℝ) - (A_plus.card : ℝ) - (A_minus.card : ℝ) := by
    have : (n : ℝ) + (t : ℝ) = (A_minus.card : ℝ) + (A_plus.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast (show n + t = A_minus.card + A_plus.card + B.card by omega)
    linarith only [this]
  have hkk1_ge : (n : ℝ) - 1 ≤ (k : ℝ) * ((k : ℝ) + 1) := by
    have hcast : (n : ℝ) ≤ (k : ℝ) ^ 2 + (k : ℝ) + 1 := by exact_mod_cast hn_le_k
    nlinarith only [hcast]
  have hgap : (k : ℝ) * ((k : ℝ) + 1) -
      (1 - δ) * Real.sqrt (n : ℝ) * ((1 - δ) * Real.sqrt (n : ℝ) - 1) ≤ 3 * δ * (n : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnR_pos.le
    have h5 : 5 * Real.sqrt (n : ℝ) ≤ δ * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hsqn_ge_5δ (mul_nonneg hδ_pos.le hsqn_pos.le)
      have h1 : (5 / δ) * (δ * Real.sqrt (n : ℝ)) = 5 * Real.sqrt (n : ℝ) := by field_simp; ring
      have h2 : Real.sqrt (n : ℝ) * (δ * Real.sqrt (n : ℝ)) = δ * (n : ℝ) := by
        rw [mul_left_comm, hsq]
      linarith only [hmul, h1, h2]
    have hkk1_ub : (k : ℝ) * ((k : ℝ) + 1) ≤ (n : ℝ) + 3 * Real.sqrt (n : ℝ) + 2 := by
      have h1 : (k : ℝ) * ((k : ℝ) + 1) ≤ (Real.sqrt (n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 2) := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        nlinarith only [hk_le_sqn, hk_nn, hsqn_pos]
      nlinarith only [h1, hsq]
    have hL_ge : (1 - 2 * δ) * (n : ℝ) - Real.sqrt (n : ℝ) ≤
        (1 - δ) * Real.sqrt (n : ℝ) * ((1 - δ) * Real.sqrt (n : ℝ) - 1) := by
      have h1 : (1 - δ) * Real.sqrt (n : ℝ) * ((1 - δ) * Real.sqrt (n : ℝ) - 1) =
          (1 - 2 * δ + δ ^ 2) * (n : ℝ) - (1 - δ) * Real.sqrt (n : ℝ) := by
        calc (1 - δ) * Real.sqrt (n : ℝ) * ((1 - δ) * Real.sqrt (n : ℝ) - 1)
            = (1 - δ) ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) - (1 - δ) * Real.sqrt (n : ℝ) := by ring
          _ = (1 - 2 * δ + δ ^ 2) * (n : ℝ) - (1 - δ) * Real.sqrt (n : ℝ) := by rw [hsq]; ring
      rw [h1]
      nlinarith only [sq_nonneg δ, hnR_pos, hδ_pos, hsqn_pos]
    linarith only [hkk1_ub, hL_ge, h5, hsqn_ge100]
  have hAm_nn : (0 : ℝ) ≤ (A_minus.card : ℝ) := Nat.cast_nonneg _
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
  have h1 : (t : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) ≤
      2 * (k : ℝ) * (A_plus.card : ℝ) +
      ((k : ℝ) * ((k : ℝ) + 1) - (1 - δ) * Real.sqrt (n : ℝ) * ((1 - δ) * Real.sqrt (n : ℝ) - 1)) *
        (A_minus.card : ℝ) := by
    have hn_cancel : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hkk1_ge hnR_pos.le
    have hmul_B : (B.card : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) =
        (n : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) + (t : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) -
        (A_plus.card : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) -
        (A_minus.card : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) := by
      rw [hB_eq]; ring
    have hdiff_Ap : (A_plus.card : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) -
        (A_plus.card : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) = 2 * (k : ℝ) * (A_plus.card : ℝ) := by ring
    linarith only [hvolR, hB_lb, hAp_lb, hL_lb, hmul_B, hdiff_Ap, hn_cancel]
  have h2 : ((n : ℝ) - 1) * (t : ℝ) ≤ (t : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) := by
    have := mul_le_mul_of_nonneg_right hkk1_ge ht_nn
    linarith only [this]
  have h3 : ((k : ℝ) * ((k : ℝ) + 1) -
      (1 - δ) * Real.sqrt (n : ℝ) * ((1 - δ) * Real.sqrt (n : ℝ) - 1)) * (A_minus.card : ℝ) ≤
      3 * δ * (n : ℝ) * (A_minus.card : ℝ) :=
    mul_le_mul_of_nonneg_right hgap hAm_nn
  linarith only [h1, h2, h3]

private lemma vbad_card_bound {V : Type} [Fintype V] [DecidableEq V]
    {k : ℕ} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_small : δ ≤ 1 / 1000)
    {H : Finset (Finset V)} (hlin : IsLinearHypergraph H) :
    let A_minus : Finset (Finset V) := H.filter (fun e => e.card ≤ k - 1)
    let V_bad : Finset V := Finset.univ.filter (fun w => 1 / (3 * δ) < ((A_minus.filter (fun e => w ∈ e)).card : ℝ))
    (V_bad.card : ℝ) ≤ 18 * δ ^ 2 * (A_minus.card : ℝ) ^ 2 := by
  intro A_minus V_bad
  have hdual := dual_linear_volume_bound hlin (Finset.filter_subset (fun e => e.card ≤ k - 1) H) V_bad
  have hdualR : (∑ w ∈ V_bad, (((A_minus.filter (fun e => w ∈ e)).card *
      ((A_minus.filter (fun e => w ∈ e)).card - 1) : ℕ) : ℝ)) ≤ (A_minus.card : ℝ) ^ 2 := by
    have h1 : ((∑ w ∈ V_bad, (A_minus.filter (fun e => w ∈ e)).card *
        ((A_minus.filter (fun e => w ∈ e)).card - 1) : ℕ) : ℝ) ≤ ((A_minus.card * A_minus.card : ℕ) : ℝ) := by
      exact_mod_cast hdual
    rw [Nat.cast_sum, Nat.cast_mul, ← sq] at h1
    exact h1
  have hterm_lb : ∀ w ∈ V_bad, 1 / (18 * δ ^ 2) ≤
      (((A_minus.filter (fun e => w ∈ e)).card *
        ((A_minus.filter (fun e => w ∈ e)).card - 1) : ℕ) : ℝ) := by
    intro w hw
    have hgt : 1 / (3 * δ) < ((A_minus.filter (fun e => w ∈ e)).card : ℝ) :=
      (Finset.mem_filter.mp hw).2
    have h1_le : (1 : ℝ) ≤ 1 / (6 * δ) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hδ_small]
    have hd_ge1 : 1 ≤ (A_minus.filter (fun e => w ∈ e)).card := by
      have : (1 : ℝ) ≤ ((A_minus.filter (fun e => w ∈ e)).card : ℝ) := by
        have : 1 / (6 * δ) ≤ 1 / (3 * δ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hδ_pos]
        linarith only [h1_le, this, hgt]
      exact_mod_cast this
    rw [Nat.cast_mul, Nat.cast_sub hd_ge1, Nat.cast_one]
    have hd_sub : 1 / (6 * δ) ≤ ((A_minus.filter (fun e => w ∈ e)).card : ℝ) - 1 := by
      have : 1 / (3 * δ) - 1 / (6 * δ) = 1 / (6 * δ) := by field_simp; ring
      linarith only [h1_le, hgt, this]
    have hmul : (1 / (3 * δ)) * (1 / (6 * δ)) ≤
        ((A_minus.filter (fun e => w ∈ e)).card : ℝ) *
          (((A_minus.filter (fun e => w ∈ e)).card : ℝ) - 1) :=
      mul_le_mul hgt.le hd_sub (by positivity) (by positivity)
    have hsimp : (1 / (3 * δ)) * (1 / (6 * δ)) = 1 / (18 * δ ^ 2) := by field_simp; ring
    linarith only [hmul, hsimp]
  have hsum_lb : (V_bad.card : ℝ) * (1 / (18 * δ ^ 2)) ≤ (A_minus.card : ℝ) ^ 2 := by
    calc (V_bad.card : ℝ) * (1 / (18 * δ ^ 2))
        = ∑ _w ∈ V_bad, (1 / (18 * δ ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ V_bad, (((A_minus.filter (fun e => w ∈ e)).card *
            ((A_minus.filter (fun e => w ∈ e)).card - 1) : ℕ) : ℝ) := Finset.sum_le_sum hterm_lb
      _ ≤ (A_minus.card : ℝ) ^ 2 := hdualR
  have h18pos : (0 : ℝ) < 18 * δ ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hsum_lb h18pos.le
  have hlhs : (V_bad.card : ℝ) * (1 / (18 * δ ^ 2)) * (18 * δ ^ 2) = (V_bad.card : ℝ) := by field_simp
  linarith only [hmul, hlhs]

private lemma badset_sum_bound {V : Type} [Fintype V] [DecidableEq V]
    {n k : ℕ} {δ : ℝ}
    (hcard : Fintype.card V = n) (hn10000 : 10000 ≤ n) (hk_ge10 : 10 ≤ k)
    (hn_le_k : n ≤ k ^ 2 + k + 1)
    (hδ_pos : 0 < δ) (hδ_small : δ ≤ 1 / 1000)
    (hsqn_ge100 : (100 : ℝ) ≤ Real.sqrt (n : ℝ))
    (hk_le_sqn : (k : ℝ) ≤ Real.sqrt (n : ℝ) + 1)
    {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    (hAp_gt : Real.sqrt (n : ℝ) * ((H.filter (fun e => e.card ≤ k - 1)).card : ℝ) / 15 <
      ((H.filter (fun e => e.card = k)).card : ℝ)) :
    let A_minus : Finset (Finset V) := H.filter (fun e => e.card ≤ k - 1)
    let A_plus : Finset (Finset V) := H.filter (fun e => e.card = k)
    let V_bad : Finset V := Finset.univ.filter (fun w => 1 / (3 * δ) < ((A_minus.filter (fun e => w ∈ e)).card : ℝ))
    let badSet : Finset V → Finset (Finset V) := fun e =>
      A_plus.filter (fun f => ∃ w ∈ V_bad, w ∈ e ∧ w ∈ f)
    (∑ e ∈ A_plus, ((badSet e).card : ℝ)) ≤ 16200 * δ ^ 2 * (A_plus.card : ℝ) ^ 2 := by
  intro A_minus A_plus V_bad badSet
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnR_pos.le
  have hVbad_bound : (V_bad.card : ℝ) ≤ 18 * δ ^ 2 * (A_minus.card : ℝ) ^ 2 :=
    vbad_card_bound hδ_pos hδ_small hlin
  have hper_e : ∀ e ∈ A_plus, (badSet e).card ≤
      ∑ w ∈ V_bad.filter (fun w => w ∈ e), (A_plus.filter (fun f => w ∈ f)).card := by
    intro e _
    have hsub : badSet e ⊆ (V_bad.filter (fun w => w ∈ e)).biUnion (fun w => A_plus.filter (fun f => w ∈ f)) := by
      intro f hf
      rw [Finset.mem_filter] at hf
      rcases hf.2 with ⟨w, hwV, hwe, hwf⟩
      exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨hwV, hwe⟩, Finset.mem_filter.mpr ⟨hf.1, hwf⟩⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hdouble : (∑ e ∈ A_plus, ∑ w ∈ V_bad.filter (fun w => w ∈ e), (A_plus.filter (fun f => w ∈ f)).card) =
      ∑ w ∈ V_bad, (A_plus.filter (fun f => w ∈ f)).card * (A_plus.filter (fun f => w ∈ f)).card := by
    calc ∑ e ∈ A_plus, ∑ w ∈ V_bad.filter (fun w => w ∈ e), (A_plus.filter (fun f => w ∈ f)).card
        = ∑ e ∈ A_plus, ∑ w ∈ V_bad, if w ∈ e then (A_plus.filter (fun f => w ∈ f)).card else 0 :=
          Finset.sum_congr rfl (fun e _ => Finset.sum_filter _ _)
      _ = ∑ w ∈ V_bad, ∑ e ∈ A_plus, if w ∈ e then (A_plus.filter (fun f => w ∈ f)).card else 0 :=
          Finset.sum_comm
      _ = ∑ w ∈ V_bad, (A_plus.filter (fun f => w ∈ f)).card * (A_plus.filter (fun f => w ∈ f)).card := by
          refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hdeg_Ap : ∀ w : V, ((A_plus.filter (fun f => w ∈ f)).card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    intro w
    have h1 : (A_plus.filter (fun f => w ∈ f)).card * (k - 1) ≤ n - 1 :=
      deg_uniform_mul_le hcard hlin (Finset.filter_subset (fun e => e.card = k) H)
        (fun e he => (Finset.mem_filter.mp he).2) w
    have hk3 : k ^ 2 + k ≤ (k + 3) * (k - 1) := by
      obtain ⟨m', hm'⟩ : ∃ m', k = m' + 1 := ⟨k - 1, by omega⟩
      rw [hm']; simp only [Nat.add_sub_cancel]; nlinarith
    have hn1 : n - 1 ≤ k ^ 2 + k := by omega
    have h2 : (A_plus.filter (fun f => w ∈ f)).card ≤ k + 3 :=
      Nat.le_of_mul_le_mul_right (le_trans h1 (le_trans hn1 hk3)) (by omega)
    have h2R : ((A_plus.filter (fun f => w ∈ f)).card : ℝ) ≤ (k : ℝ) + 3 := by exact_mod_cast h2
    linarith only [h2R, hk_le_sqn, hsqn_ge100]
  have hsum_nat : (∑ e ∈ A_plus, (badSet e).card) ≤
      ∑ w ∈ V_bad, (A_plus.filter (fun f => w ∈ f)).card * (A_plus.filter (fun f => w ∈ f)).card :=
    le_trans (Finset.sum_le_sum hper_e) hdouble.le
  have hsum_R : (∑ e ∈ A_plus, ((badSet e).card : ℝ)) ≤ (V_bad.card : ℝ) * (4 * (n : ℝ)) := by
    have hcast : (∑ e ∈ A_plus, ((badSet e).card : ℝ)) ≤
        ∑ w ∈ V_bad, ((A_plus.filter (fun f => w ∈ f)).card : ℝ) *
          ((A_plus.filter (fun f => w ∈ f)).card : ℝ) := by
      exact_mod_cast hsum_nat
    calc (∑ e ∈ A_plus, ((badSet e).card : ℝ))
        ≤ ∑ w ∈ V_bad, ((A_plus.filter (fun f => w ∈ f)).card : ℝ) *
            ((A_plus.filter (fun f => w ∈ f)).card : ℝ) := hcast
      _ ≤ ∑ _w ∈ V_bad, (4 * (n : ℝ)) := by
          refine Finset.sum_le_sum (fun w _ => ?_)
          have hw := hdeg_Ap w
          have hnn : (0 : ℝ) ≤ ((A_plus.filter (fun f => w ∈ f)).card : ℝ) := Nat.cast_nonneg _
          nlinarith only [hw, hnn, hsq]
      _ = (V_bad.card : ℝ) * (4 * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hAm_sq : (n : ℝ) * (A_minus.card : ℝ) ^ 2 ≤ 225 * (A_plus.card : ℝ) ^ 2 := by
    have h1 : Real.sqrt (n : ℝ) * (A_minus.card : ℝ) ≤ 15 * (A_plus.card : ℝ) := by
      change Real.sqrt (n : ℝ) * (A_minus.card : ℝ) / 15 < (A_plus.card : ℝ) at hAp_gt
      linarith only [hAp_gt]
    have h2 : (Real.sqrt (n : ℝ) * (A_minus.card : ℝ)) ^ 2 ≤ (15 * (A_plus.card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (Real.sqrt (n : ℝ) * (A_minus.card : ℝ)) ^ 2 = (n : ℝ) * (A_minus.card : ℝ) ^ 2 := by
      calc (Real.sqrt (n : ℝ) * (A_minus.card : ℝ)) ^ 2
          = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (A_minus.card : ℝ) ^ 2 := by ring
        _ = (n : ℝ) * (A_minus.card : ℝ) ^ 2 := by rw [hsq]
    linarith only [h2, h3]
  calc (∑ e ∈ A_plus, ((badSet e).card : ℝ))
      ≤ (V_bad.card : ℝ) * (4 * (n : ℝ)) := hsum_R
    _ ≤ (18 * δ ^ 2 * (A_minus.card : ℝ) ^ 2) * (4 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hVbad_bound (by positivity)
    _ = 72 * δ ^ 2 * ((n : ℝ) * (A_minus.card : ℝ) ^ 2) := by ring
    _ ≤ 72 * δ ^ 2 * (225 * (A_plus.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hAm_sq (by positivity)
    _ = 16200 * δ ^ 2 * (A_plus.card : ℝ) ^ 2 := by ring

/-- Case 3 (Main Case): `|A_minus| > 1/(3δ)` and `|A_plus| > √n |A_minus| / 15`. -/
private lemma case3_main {V : Type} [Fintype V] [DecidableEq V]
    {n k t : ℕ} {δ : ℝ}
    (h52 : Obs52Statement) (h53 : Prop53Statement)
    (hcard : Fintype.card V = n) (hn10000 : 10000 ≤ n) (hk_ge10 : 10 ≤ k)
    (hn_le_k : n ≤ k ^ 2 + k + 1)
    (hδ_pos : 0 < δ) (hδ_small : δ ≤ 1 / 1000)
    (hsqn_ge100 : (100 : ℝ) ≤ Real.sqrt (n : ℝ))
    (hk_le_sqn : (k : ℝ) ≤ Real.sqrt (n : ℝ) + 1)
    {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    (ht_def : t = H.card - n) (ht_pos : 1 ≤ t)
    (hvol_master : ((n : ℝ) - 1) * (t : ℝ) ≤
      2 * (k : ℝ) * ((H.filter (fun e => e.card = k)).card : ℝ) +
      3 * δ * (n : ℝ) * ((H.filter (fun e => e.card ≤ k - 1)).card : ℝ))
    (hAp_gt : Real.sqrt (n : ℝ) * ((H.filter (fun e => e.card ≤ k - 1)).card : ℝ) / 15 <
      ((H.filter (fun e => e.card = k)).card : ℝ))
    (huse_k : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → e.card = k → f.card = k →
      ∀ w : V, w ∈ e → w ∈ f →
      (((H.filter (fun e' => w ∈ e' ∧ e'.card ≤ k - 1)).card : ℝ) ≤ 1 / (3 * δ)) →
      IsUsefulPair n H e f) :
    HasAtMostTwoColouring n H := by
  let A_minus : Finset (Finset V) := H.filter (fun e => e.card ≤ k - 1)
  let A_plus : Finset (Finset V) := H.filter (fun e => e.card = k)
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := by linarith only [hsqn_ge100]
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnR_pos.le
  -- Derive 20 * t ≤ |A_plus|
  have h20t_le_Ap : 20 * t ≤ A_plus.card := by
    have hAm_ub : (A_minus.card : ℝ) * Real.sqrt (n : ℝ) ≤ 15 * (A_plus.card : ℝ) := by
      change Real.sqrt (n : ℝ) * (A_minus.card : ℝ) / 15 < (A_plus.card : ℝ) at hAp_gt
      linarith only [hAp_gt]
    have hAp_nn : (0 : ℝ) ≤ (A_plus.card : ℝ) := Nat.cast_nonneg _
    have h3δ_ub : 3 * δ * (n : ℝ) * (A_minus.card : ℝ) ≤ Real.sqrt (n : ℝ) * (A_plus.card : ℝ) := by
      have h1 : 3 * δ * (n : ℝ) * (A_minus.card : ℝ) =
          3 * δ * Real.sqrt (n : ℝ) * ((A_minus.card : ℝ) * Real.sqrt (n : ℝ)) := by
        calc 3 * δ * (n : ℝ) * (A_minus.card : ℝ)
            = 3 * δ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (A_minus.card : ℝ) := by rw [hsq]
          _ = 3 * δ * Real.sqrt (n : ℝ) * ((A_minus.card : ℝ) * Real.sqrt (n : ℝ)) := by ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hAm_ub (show 0 ≤ 3 * δ * Real.sqrt (n : ℝ) by positivity)
      have h3 : 45 * δ ≤ 1 := by linarith only [hδ_small]
      have h4 : 0 ≤ Real.sqrt (n : ℝ) * (A_plus.card : ℝ) := mul_nonneg hsqn_pos.le hAp_nn
      nlinarith only [h2, h3, h4]
    have h2k_ub : 2 * (k : ℝ) * (A_plus.card : ℝ) ≤ 3 * Real.sqrt (n : ℝ) * (A_plus.card : ℝ) := by
      nlinarith only [hk_le_sqn, hsqn_ge100, hAp_nn]
    have hn1_ge : 80 * Real.sqrt (n : ℝ) ≤ (n : ℝ) - 1 := by nlinarith only [hsq, hsqn_ge100]
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
    have h4 : 80 * Real.sqrt (n : ℝ) * (t : ℝ) ≤ 4 * Real.sqrt (n : ℝ) * (A_plus.card : ℝ) := by
      nlinarith only [hvol_master, h3δ_ub, h2k_ub, hn1_ge, ht_nn]
    have h5 : 20 * (t : ℝ) ≤ (A_plus.card : ℝ) := by nlinarith only [h4, hsqn_pos]
    exact_mod_cast h5
  -- Maximal co-line matching M
  obtain ⟨m, M, hM, hVN_card, hVN_inter⟩ := exists_maximal_coline_matching H
  by_cases htm : t ≤ m
  · exact h52 n hcard H m M (by omega) hM
  push_neg at htm
  let VN : Finset (Finset V) :=
    Finset.univ.image (fun i => (M i).1) ∪ Finset.univ.image (fun i => (M i).2)
  -- V_bad & badSet sum bound
  let V_bad : Finset V := Finset.univ.filter (fun w => 1 / (3 * δ) < ((A_minus.filter (fun e => w ∈ e)).card : ℝ))
  let badSet : Finset V → Finset (Finset V) := fun e =>
    A_plus.filter (fun f => ∃ w ∈ V_bad, w ∈ e ∧ w ∈ f)
  have hbad_sum : (∑ e ∈ A_plus, ((badSet e).card : ℝ)) ≤
      16200 * δ ^ 2 * (A_plus.card : ℝ) ^ 2 :=
    badset_sum_bound hcard hn10000 hk_ge10 hn_le_k hδ_pos hδ_small hsqn_ge100 hk_le_sqn hlin hAp_gt
  -- A_star bound: 10 * |A_star| ≤ |A_plus|
  let A_star : Finset (Finset V) := A_plus.filter (fun e => A_plus.card / 4 < (badSet e).card)
  have hAstar_le : 10 * A_star.card ≤ A_plus.card := by
    have hAp_pos : (0 : ℝ) < (A_plus.card : ℝ) := by exact_mod_cast (show 0 < A_plus.card by omega)
    have hmarkov : (A_star.card : ℝ) * ((A_plus.card : ℝ) / 4) ≤
        ∑ e ∈ A_plus, ((badSet e).card : ℝ) := by
      calc (A_star.card : ℝ) * ((A_plus.card : ℝ) / 4)
          = ∑ _e ∈ A_star, ((A_plus.card : ℝ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ A_star, ((badSet e).card : ℝ) := by
            refine Finset.sum_le_sum (fun e he => ?_)
            have hlt : A_plus.card / 4 < (badSet e).card := (Finset.mem_filter.mp he).2
            have hle : A_plus.card ≤ 4 * (badSet e).card := by omega
            have hleR : (A_plus.card : ℝ) ≤ 4 * ((badSet e).card : ℝ) := by exact_mod_cast hle
            linarith only [hleR]
        _ ≤ ∑ e ∈ A_plus, ((badSet e).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    have hδsq : δ ^ 2 ≤ 1 / 1000000 := by nlinarith only [hδ_pos, hδ_small]
    have h1 : (A_star.card : ℝ) * ((A_plus.card : ℝ) / 4) ≤ (16200 / 1000000) * (A_plus.card : ℝ) ^ 2 := by
      nlinarith only [hmarkov, hbad_sum, hδsq, sq_nonneg (A_plus.card : ℝ)]
    have h2 : 10 * (A_star.card : ℝ) ≤ (A_plus.card : ℝ) := by nlinarith only [h1, hAp_pos]
    exact_mod_cast h2
  -- Greedy extraction of t useful pairs in A_good = A_plus \ (A_star ∪ VN)
  let A_good : Finset (Finset V) := A_plus \ (A_star ∪ VN)
  have hAgood_sub_H : A_good ⊆ H := Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ _)
  have hAgood_sub_HVN : A_good ⊆ H \ VN := by
    intro e he
    rw [Finset.mem_sdiff] at he ⊢
    exact ⟨(Finset.mem_filter.mp he.1).1, fun h => he.2 (Finset.mem_union_right _ h)⟩
  have hbad_Agood : ∀ a ∈ A_good,
      (A_good.filter (fun b => ¬ IsUsefulPair n H a b)).card ≤ A_plus.card / 4 + 1 := by
    intro a ha
    have ha_Ap : a ∈ A_plus := (Finset.mem_sdiff.mp ha).1
    have ha_not_star : a ∉ A_star := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ h)
    have hbad_le : (badSet a).card ≤ A_plus.card / 4 := by
      by_contra hgt; push_neg at hgt
      exact ha_not_star (Finset.mem_filter.mpr ⟨ha_Ap, hgt⟩)
    have hsub : A_good.filter (fun b => ¬ IsUsefulPair n H a b) ⊆ badSet a ∪ {a} := by
      intro b hb
      rw [Finset.mem_filter] at hb
      by_cases hba : b = a
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hba)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb.1).1, ?_⟩)
        have hinter := hVN_inter a (hAgood_sub_HVN ha) b (hAgood_sub_HVN hb.1) (Ne.symm hba)
        obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hinter
        rw [Finset.mem_inter] at hw
        refine ⟨w, ?_, hw.1, hw.2⟩
        by_contra hw_not_bad
        have hw_le : ((A_minus.filter (fun e => w ∈ e)).card : ℝ) ≤ 1 / (3 * δ) := by
          by_contra hgt; push_neg at hgt
          exact hw_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hgt⟩)
        have hfilt_eq : H.filter (fun e' => w ∈ e' ∧ e'.card ≤ k - 1) = A_minus.filter (fun e => w ∈ e) := by
          ext e'; simp only [A_minus, Finset.mem_filter]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩
        rw [← hfilt_eq] at hw_le
        have huse := huse_k a (hAgood_sub_H ha) b (hAgood_sub_H hb.1) (Ne.symm hba)
          (Finset.mem_filter.mp ha_Ap).2
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb.1).1).2
          w hw.1 hw.2 hw_le
        exact hb.2 huse
    calc (A_good.filter (fun b => ¬ IsUsefulPair n H a b)).card
        ≤ (badSet a ∪ {a}).card := Finset.card_le_card hsub
      _ ≤ (badSet a).card + ({a} : Finset (Finset V)).card := Finset.card_union_le _ _
      _ ≤ A_plus.card / 4 + 1 := by rw [Finset.card_singleton]; omega
  have hAgood_card : 2 * t + (A_plus.card / 4 + 1) + 1 ≤ A_good.card := by
    have h1 : A_plus.card - (A_star ∪ VN).card ≤ A_good.card := Finset.le_card_sdiff _ _
    have h2 : (A_star ∪ VN).card ≤ A_star.card + VN.card := Finset.card_union_le _ _
    have hVN_le : VN.card ≤ 2 * m := hVN_card
    omega
  obtain ⟨e_seq, hinj, hmem_Agood, huseful⟩ :=
    greedy_pairs A_good (fun a b => IsUsefulPair n H a b) (A_plus.card / 4 + 1)
      hbad_Agood t hAgood_card
  subst ht_def
  exact h53 n hcard H hlin ⟨e_seq, hinj, fun i => hAgood_sub_H (hmem_Agood i),
    fun i j hij => hVN_inter (e_seq i) (hAgood_sub_HVN (hmem_Agood i))
      (e_seq j) (hAgood_sub_HVN (hmem_Agood j)) (fun h => hij (hinj h)),
    huseful⟩

private lemma choose_proj_order {n : ℕ} (hn10000 : 10000 ≤ n) :
    ∃ k : ℕ, n ≤ k ^ 2 + k + 1 ∧ 10 ≤ k ∧ k ^ 2 - k + 2 ≤ n ∧ (k : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
  have hex_k : ∃ m : ℕ, n ≤ m ^ 2 + m + 1 := ⟨n, by nlinarith⟩
  let k0 : ℕ := Nat.find hex_k
  have hn_le : n ≤ k0 ^ 2 + k0 + 1 := Nat.find_spec hex_k
  have hk0_ge10 : 10 ≤ k0 := by
    by_contra hlt; push_neg at hlt
    have : k0 ^ 2 + k0 + 1 ≤ 9 ^ 2 + 9 + 1 := by nlinarith
    omega
  have hk0_lb : k0 ^ 2 - k0 + 2 ≤ n := by
    have hmin := Nat.find_min hex_k (show k0 - 1 < k0 by omega)
    push_neg at hmin
    have h1 : (k0 - 1) ^ 2 + (k0 - 1) + 1 + k0 = k0 ^ 2 + 1 := by
      obtain ⟨m, hm⟩ : ∃ m, k0 = m + 1 := ⟨k0 - 1, by omega⟩
      rw [hm]; simp only [Nat.add_sub_cancel]; ring
    have hk_le_k2 : k0 ≤ k0 ^ 2 := by nlinarith
    omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hkR_ge10 : (10 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hk0_ge10
  have hk_le_sqn : (k0 : ℝ) ≤ Real.sqrt (n : ℝ) + 1 := by
    have h1 : ((k0 : ℝ) - 1) ^ 2 ≤ (n : ℝ) := by
      have hk_le_k2 : k0 ≤ k0 ^ 2 := by nlinarith
      have hcast' : ((k0 ^ 2 - k0 + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk0_lb
      rw [Nat.cast_add, Nat.cast_sub hk_le_k2, Nat.cast_pow, Nat.cast_ofNat] at hcast'
      nlinarith
    have h2 : (k0 : ℝ) - 1 ≤ Real.sqrt (n : ℝ) :=
      (Real.le_sqrt (by linarith) hnR_pos.le).mpr h1
    linarith
  exact ⟨k0, hn_le, hk0_ge10, hk0_lb, hk_le_sqn⟩

private lemma case1_4t_bound {n k t am ap : ℕ} {δ : ℝ}
    (hn10000 : 10000 ≤ n) (hδ_small : δ ≤ 1 / 1000)
    (hsqn_ge100 : (100 : ℝ) ≤ Real.sqrt (n : ℝ))
    (hk_le_sqn : (k : ℝ) ≤ Real.sqrt (n : ℝ) + 1)
    (hvol : ((n : ℝ) - 1) * (t : ℝ) ≤ 2 * (k : ℝ) * (ap : ℝ) + 3 * δ * (n : ℝ) * (am : ℝ)) :
    4 * t ≤ am + ap := by
  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10000
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by linarith)
  have h2k_le : 2 * (k : ℝ) ≤ ((n : ℝ) - 1) / 4 := by nlinarith only [hk_le_sqn, hsqn_ge100, hsq]
  have h3δ_le : 3 * δ * (n : ℝ) ≤ ((n : ℝ) - 1) / 4 := by nlinarith only [hδ_small, hnR]
  have hap_nn : (0 : ℝ) ≤ (ap : ℝ) := Nat.cast_nonneg _
  have ham_nn : (0 : ℝ) ≤ (am : ℝ) := Nat.cast_nonneg _
  have hsum : 2 * (k : ℝ) * (ap : ℝ) + 3 * δ * (n : ℝ) * (am : ℝ) ≤
      (((n : ℝ) - 1) / 4) * ((am : ℝ) + (ap : ℝ)) := by
    nlinarith only [h2k_le, h3δ_le, hap_nn, ham_nn]
  have h4t : 4 * (t : ℝ) ≤ (am : ℝ) + (ap : ℝ) := by nlinarith only [hvol, hsum, hnR]
  exact_mod_cast h4t

private lemma case2_4t_bound {n k t am ap : ℕ} {δ : ℝ}
    (hn10000 : 10000 ≤ n) (hδ_small : δ ≤ 1 / 1000)
    (hsqn_ge100 : (100 : ℝ) ≤ Real.sqrt (n : ℝ))
    (hk_le_sqn : (k : ℝ) ≤ Real.sqrt (n : ℝ) + 1)
    (hvol : ((n : ℝ) - 1) * (t : ℝ) ≤ 2 * (k : ℝ) * (ap : ℝ) + 3 * δ * (n : ℝ) * (am : ℝ))
    (hAp_small : (ap : ℝ) ≤ Real.sqrt (n : ℝ) * (am : ℝ) / 15) :
    4 * t ≤ am := by
  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10000
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnR_pos.le
  have hap_nn : (0 : ℝ) ≤ (ap : ℝ) := Nat.cast_nonneg _
  have ham_nn : (0 : ℝ) ≤ (am : ℝ) := Nat.cast_nonneg _
  have h2k_Ap : 2 * (k : ℝ) * (ap : ℝ) ≤ (1 / 6) * (n : ℝ) * (am : ℝ) := by
    have hk_le2 : 2 * (k : ℝ) ≤ (21 / 10 : ℝ) * Real.sqrt (n : ℝ) := by linarith only [hk_le_sqn, hsqn_ge100]
    have h1 : 2 * (k : ℝ) * (ap : ℝ) ≤
        (21 / 10 : ℝ) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * (am : ℝ) / 15) :=
      mul_le_mul hk_le2 hAp_small hap_nn (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    have h2 : (21 / 10 : ℝ) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * (am : ℝ) / 15) =
        (7 / 50 : ℝ) * (n : ℝ) * (am : ℝ) := by
      calc (21 / 10 : ℝ) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * (am : ℝ) / 15)
          = (7 / 50 : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (am : ℝ) := by ring
        _ = (7 / 50 : ℝ) * (n : ℝ) * (am : ℝ) := by rw [hsq]
    rw [h2] at h1
    exact le_trans h1
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hnR_pos.le) ham_nn)
  have h3δ_Am : 3 * δ * (n : ℝ) * (am : ℝ) ≤ (1 / 24) * (n : ℝ) * (am : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hδ_small]) hnR_pos.le) ham_nn
  have hsum : 2 * (k : ℝ) * (ap : ℝ) + 3 * δ * (n : ℝ) * (am : ℝ) ≤ (((n : ℝ) - 1) / 4) * (am : ℝ) := by
    have hc : (1 / 6 : ℝ) * (n : ℝ) + (1 / 24 : ℝ) * (n : ℝ) ≤ ((n : ℝ) - 1) / 4 := by linarith only [hnR]
    linarith only [h2k_Ap, h3δ_Am, mul_le_mul_of_nonneg_right hc ham_nn]
  have hle : ((n : ℝ) - 1) * (t : ℝ) ≤ (((n : ℝ) - 1) / 4) * (am : ℝ) := le_trans hvol hsum
  have h4t : 4 * (t : ℝ) ≤ (am : ℝ) :=
    le_of_mul_le_mul_left (by linarith only [hle]) (show (0 : ℝ) < (n : ℝ) - 1 by linarith only [hnR])
  exact_mod_cast h4t

end Helpers

/-- Main assembly of `Lemma51Fixed` from Observation 5.2 and Propositions 5.3--5.5. -/
theorem lem51_assembly : Lem51AssemblyStatement := by
  intro h52 h53 h54 h55
  rcases h55 with ⟨δ55, hδ55_pos, h55_body⟩
  refine ⟨min δ55 (1 / 1000), lt_min hδ55_pos (by norm_num), ?_⟩
  intro δ hδ_pos hδ_le
  have hδ_le55 : δ ≤ δ55 := le_trans hδ_le (min_le_left _ _)
  have hδ_small : δ ≤ 1 / 1000 := le_trans hδ_le (min_le_right _ _)
  obtain ⟨n55, hn55_pos, hprop55⟩ := h55_body δ hδ_pos hδ_le55
  let nδ : ℕ := Nat.ceil ((5 / δ) ^ 2) + 1
  refine ⟨max (max n55 10000) nδ, le_trans hn55_pos (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro n hn_ge V _ _ hcard H hlin hsize
  have hn55 : n55 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge
  have hn10000 : 10000 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge
  have hnδ : nδ ≤ n := le_trans (le_max_right _ _) hn_ge
  by_cases hHle : H.card ≤ n
  · exact h52 n hcard H 0 (fun i => Fin.elim0 i) (by omega)
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  push_neg at hHle
  set t : ℕ := H.card - n
  have ht_pos : 1 ≤ t := by omega
  have hH_eq : H.card = n + t := by omega
  obtain ⟨k, hn_le_k, hk_ge10, hk_lb, hk_le_sqn⟩ := choose_proj_order hn10000
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqn_ge100 : (100 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    (Real.le_sqrt (by norm_num) hnR_pos.le).mpr (by exact_mod_cast hn10000)
  have hsqn_ge_5δ : 5 / δ ≤ Real.sqrt (n : ℝ) := by
    have hceil : (5 / δ) ^ 2 ≤ (Nat.ceil ((5 / δ) ^ 2) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil ((5 / δ) ^ 2) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show Nat.ceil ((5 / δ) ^ 2) ≤ n by omega)
    exact (Real.le_sqrt (by positivity) hnR_pos.le).mpr (le_trans hceil hle)
  let A_minus : Finset (Finset V) := H.filter (fun e => e.card ≤ k - 1)
  let A_plus : Finset (Finset V) := H.filter (fun e => e.card = k)
  have hdisj_mp : Disjoint A_minus A_plus := by
    rw [Finset.disjoint_left]; intro e h1 h2; rw [Finset.mem_filter] at h1 h2; omega
  have hvol_master : ((n : ℝ) - 1) * (t : ℝ) ≤
      2 * (k : ℝ) * (A_plus.card : ℝ) + 3 * δ * (n : ℝ) * (A_minus.card : ℝ) :=
    master_volume_ineq hcard hn10000 hk_ge10 hn_le_k hδ_pos hδ_small hsqn_ge100 hsqn_ge_5δ
      hk_le_sqn hlin hsize hH_eq
  -- Case 1: |A_minus| ≤ 1 / (3 * δ) → Prop 5.4 on A_minus ∪ A_plus
  by_cases hAm_small : (A_minus.card : ℝ) ≤ 1 / (3 * δ)
  · refine h54 n hcard H (A_minus ∪ A_plus) hlin
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_ ?_
    · rw [Finset.card_union_of_disjoint hdisj_mp]
      exact case1_4t_bound hn10000 hδ_small hsqn_ge100 hk_le_sqn hvol_master
    · intro e he f hf hne hinter
      obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hinter
      rw [Finset.mem_inter] at hw
      have he' : e ∈ H ∧ e.card ≤ k := by
        rw [Finset.mem_union] at he
        rcases he with h1 | h2
        · rw [Finset.mem_filter] at h1; exact ⟨h1.1, by omega⟩
        · rw [Finset.mem_filter] at h2; exact ⟨h2.1, by omega⟩
      have hf' : f ∈ H ∧ f.card ≤ k := by
        rw [Finset.mem_union] at hf
        rcases hf with h1 | h2
        · rw [Finset.mem_filter] at h1; exact ⟨h1.1, by omega⟩
        · rw [Finset.mem_filter] at h2; exact ⟨h2.1, by omega⟩
      have hsub : H.filter (fun e' => w ∈ e' ∧ e'.card ≤ k - 1) ⊆ A_minus := by
        intro e' he'; rw [Finset.mem_filter] at he' ⊢; exact ⟨he'.1, he'.2.2⟩
      have hdeg_le : ((H.filter (fun e' => w ∈ e' ∧ e'.card ≤ k - 1)).card : ℝ) ≤ 1 / (3 * δ) :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub) hAm_small
      exact hprop55 n k hn55 hk_lb hn_le_k hcard H hlin hsize e he'.1 f hf'.1 hne he'.2 hf'.2
        w hw.1 hw.2 (Or.inr (Or.inr hdeg_le))
  push_neg at hAm_small
  -- Case 2: |A_plus| ≤ √n * |A_minus| / 15 → Prop 5.4 on A_minus
  by_cases hAp_small : (A_plus.card : ℝ) ≤ Real.sqrt (n : ℝ) * (A_minus.card : ℝ) / 15
  · refine h54 n hcard H A_minus hlin (Finset.filter_subset _ _) ?_ ?_
    · exact case2_4t_bound hn10000 hδ_small hsqn_ge100 hk_le_sqn hvol_master hAp_small
    · intro e he f hf hne hinter
      obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hinter
      rw [Finset.mem_inter] at hw
      rw [Finset.mem_filter] at he hf
      exact hprop55 n k hn55 hk_lb hn_le_k hcard H hlin hsize e he.1 f hf.1 hne
        (by omega) (by omega) w hw.1 hw.2 (Or.inl he.2)
  push_neg at hAp_small
  exact case3_main h52 h53 hcard hn10000 hk_ge10 hn_le_k hδ_pos hδ_small hsqn_ge100 hk_le_sqn
    hlin rfl ht_pos hvol_master hAp_small
    (fun e he f hf hne hek hfk w hwe hwf hdeg =>
      hprop55 n k hn55 hk_lb hn_le_k hcard H hlin hsize e he f hf hne
        (le_of_eq hek) (le_of_eq hfk) w hwe hwf (Or.inr (Or.inr hdeg)))

end ErdosFaberLovasz.Impl.Thm61Fixed.Lem51Aux.Assembly
