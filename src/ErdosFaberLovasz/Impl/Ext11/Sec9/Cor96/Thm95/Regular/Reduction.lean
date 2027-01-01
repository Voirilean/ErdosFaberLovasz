import Mathlib
import ErdosFaberLovasz.Specs.Cor96Aux
import ErdosFaberLovasz.Specs.Thm95Aux
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Prop310
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.PerfectMatching

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Reduction

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Thm95Aux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Prop310
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.PerfectMatching

/-- The `i`-th edge of the Hamilton cycle defined by vertex ordering `f : Fin n ≃ V`. -/
def cycleEdge {V : Type} [DecidableEq V] {n : ℕ} (hn : 0 < n) (f : Fin n ≃ V) (i : Fin n) :
    Finset V :=
  {f i, f ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩}

/-- `C` is a Hamilton cycle of `G`. -/
def IsHamiltonCycle {V : Type} [Fintype V] [DecidableEq V]
    (G C : Finset (Finset V)) : Prop :=
  ∃ hn : 3 ≤ Fintype.card V,
    C ⊆ G ∧
    ∃ f : Fin (Fintype.card V) ≃ V,
      C = Finset.univ.image (cycleEdge (by omega : 0 < Fintype.card V) f)

/-- `G` has a decomposition into `r / 2` edge-disjoint Hamilton cycles. -/
def HasHamiltonDecomposition {V : Type} [Fintype V] [DecidableEq V]
    (G : Finset (Finset V)) (r : ℕ) : Prop :=
  ∃ C : Fin (r / 2) → Finset (Finset V),
    (∀ i, IsHamiltonCycle G (C i)) ∧
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
    Finset.univ.biUnion C = G

/-- Theorem 3.9 (Kühn–Osthus 2013, Glock–Kühn–Osthus p. 8):
every sufficiently large even-regular robust `(ν, τ)`-expander of linear degree
admits a Hamilton decomposition. -/
def Thm39Statement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
  ∀ ν : ℝ, 0 < ν → ν ≤ τ →
  ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) →
    IsRobustExpander ν τ G →
  ∀ r : ℕ, Even r → α * (n : ℝ) ≤ (r : ℝ) →
    (∀ v : V, finsetDeg G v = r) →
    HasHamiltonDecomposition G r

private lemma mod_succ_parity {n a b : ℕ} (heven : Even n) (hb : b < n)
    (h : a = (b + 1) % n) : a % 2 ≠ b % 2 := by
  rcases heven with ⟨k, rfl⟩
  by_cases hlt : b + 1 < k + k
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hb' : b + 1 = k + k := by omega
    rw [hb', Nat.mod_self] at h; omega

private lemma mod_succ_inj {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a + 1) % n = (b + 1) % n) : a = b := by
  by_cases ha' : a + 1 < n <;> by_cases hb' : b + 1 < n
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h; omega
  · have hb1 : b + 1 = n := by omega
    rw [Nat.mod_eq_of_lt ha', hb1, Nat.mod_self] at h; omega
  · have ha1 : a + 1 = n := by omega
    rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt hb'] at h; omega
  · omega

private lemma hamilton_cycle_even_two_coloring {V : Type} [Fintype V] [DecidableEq V]
    {G C : Finset (Finset V)} (hC : IsHamiltonCycle G C) (heven : Even (Fintype.card V)) :
    HasProperEdgeColoring C 2 := by
  classical
  rcases hC with ⟨hn3, _, f, rfl⟩
  have hpre : ∀ e : {e // e ∈ Finset.univ.image (cycleEdge (by omega : 0 < Fintype.card V) f)},
      ∃ i : Fin (Fintype.card V), cycleEdge (by omega : 0 < Fintype.card V) f i = e.1 := fun e => by
    rcases Finset.mem_image.mp e.2 with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  refine ⟨fun e => ⟨(Classical.choose (hpre e)).1 % 2, Nat.mod_lt _ (by omega)⟩, ?_⟩
  intro e₁ e₂ hne hinter hcol
  set i := Classical.choose (hpre e₁)
  set j := Classical.choose (hpre e₂)
  have hi : cycleEdge (by omega : 0 < Fintype.card V) f i = e₁.1 := Classical.choose_spec (hpre e₁)
  have hj : cycleEdge (by omega : 0 < Fintype.card V) f j = e₂.1 := Classical.choose_spec (hpre e₂)
  have hij : i ≠ j := by
    intro h
    apply hne
    apply Subtype.ext
    rw [← hi, ← hj, h]
  have hmod : i.1 % 2 = j.1 % 2 := congrArg Fin.val hcol
  rcases Finset.nonempty_iff_ne_empty.mpr hinter with ⟨v, hv⟩
  rw [Finset.mem_inter, ← hi, ← hj] at hv
  simp only [cycleEdge, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with ⟨h1 | h1, h2 | h2⟩
  · exact hij (f.injective (h1.symm.trans h2))
  · have hEq : i.1 = (j.1 + 1) % Fintype.card V := congrArg Fin.val (f.injective (h1.symm.trans h2))
    exact mod_succ_parity heven j.2 hEq hmod
  · have hEq : j.1 = (i.1 + 1) % Fintype.card V :=
      (congrArg Fin.val (f.injective (h1.symm.trans h2))).symm
    exact mod_succ_parity heven i.2 hEq hmod.symm
  · have hEq : (i.1 + 1) % Fintype.card V = (j.1 + 1) % Fintype.card V :=
      congrArg Fin.val (f.injective (h1.symm.trans h2))
    exact hij (Fin.ext (mod_succ_inj i.2 j.2 hEq))

private lemma hasProperEdgeColoring_biUnion {V : Type} [DecidableEq V] {m : ℕ}
    (C : Fin m → Finset (Finset V))
    (hcol : ∀ i, HasProperEdgeColoring (C i) 2) :
    HasProperEdgeColoring (Finset.univ.biUnion C) (2 * m) := by
  classical
  choose φ hφ using hcol
  have hex : ∀ e : {e // e ∈ Finset.univ.biUnion C}, ∃ i : Fin m, e.1 ∈ C i := fun e => by
    rcases Finset.mem_biUnion.mp e.2 with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  refine ⟨fun e =>
    let i := Classical.choose (hex e)
    let hi := Classical.choose_spec (hex e)
    ⟨2 * i.1 + (φ i ⟨e.1, hi⟩).1, by have := (φ i ⟨e.1, hi⟩).2; omega⟩, ?_⟩
  intro e₁ e₂ hne hinter hEq
  have haux : ∀ (i₁ i₂ : Fin m) (h1 : e₁.1 ∈ C i₁) (h2 : e₂.1 ∈ C i₂),
      2 * i₁.1 + (φ i₁ ⟨e₁.1, h1⟩).1 = 2 * i₂.1 + (φ i₂ ⟨e₂.1, h2⟩).1 → False := by
    intro i₁ i₂ h1 h2 hval
    have h1lt : (φ i₁ ⟨e₁.1, h1⟩).1 < 2 := (φ i₁ ⟨e₁.1, h1⟩).2
    have h2lt : (φ i₂ ⟨e₂.1, h2⟩).1 < 2 := (φ i₂ ⟨e₂.1, h2⟩).2
    have hiEq : i₁ = i₂ := Fin.ext (by omega)
    subst hiEq
    have hφEq : φ i₁ ⟨e₁.1, h1⟩ = φ i₁ ⟨e₂.1, h2⟩ := Fin.ext (by omega)
    exact hφ i₁ ⟨e₁.1, h1⟩ ⟨e₂.1, h2⟩
      (fun h => hne (Subtype.ext (congrArg (fun x : {e // e ∈ C i₁} => x.1) h)))
      hinter hφEq
  exact haux (Classical.choose (hex e₁)) (Classical.choose (hex e₂))
    (Classical.choose_spec (hex e₁)) (Classical.choose_spec (hex e₂))
    (congrArg Fin.val hEq)

private lemma hasProperEdgeColoring_union_matching {V : Type} [DecidableEq V]
    {G' M : Finset (Finset V)} {k : ℕ}
    (hG' : HasProperEdgeColoring G' k) (hM : IsMatching M) :
    HasProperEdgeColoring (G' ∪ M) (k + 1) := by
  classical
  rcases hG' with ⟨φ, hφ⟩
  refine ⟨fun e => if h : e.1 ∈ G' then (φ ⟨e.1, h⟩).castSucc else Fin.last k, ?_⟩
  intro e₁ e₂ hne hinter hcol
  by_cases h1 : e₁.1 ∈ G' <;> by_cases h2 : e₂.1 ∈ G'
  · simp only [dif_pos h1, dif_pos h2] at hcol
    have hφEq : φ ⟨e₁.1, h1⟩ = φ ⟨e₂.1, h2⟩ := Fin.castSucc_injective k hcol
    exact hφ ⟨e₁.1, h1⟩ ⟨e₂.1, h2⟩
      (fun h => hne (Subtype.ext (congrArg (fun x : {e // e ∈ G'} => x.1) h)))
      hinter hφEq
  · simp only [dif_pos h1, dif_neg h2] at hcol
    have hval : (φ ⟨e₁.1, h1⟩).1 = k := congrArg Fin.val hcol
    exact Nat.ne_of_lt (φ ⟨e₁.1, h1⟩).2 hval
  · simp only [dif_neg h1, dif_pos h2] at hcol
    have hval : k = (φ ⟨e₂.1, h2⟩).1 := congrArg Fin.val hcol
    exact Nat.ne_of_lt (φ ⟨e₂.1, h2⟩).2 hval.symm
  · have hm1 : e₁.1 ∈ M := (Finset.mem_union.mp e₁.2).resolve_left h1
    have hm2 : e₂.1 ∈ M := (Finset.mem_union.mp e₂.2).resolve_left h2
    have hdisj : Disjoint e₁.1 e₂.1 := hM _ hm1 _ hm2 (fun h => hne (Subtype.ext h))
    exact hinter (Finset.disjoint_iff_inter_eq_empty.mp hdisj)

private lemma finsetDeg_sdiff {V : Type} [DecidableEq V]
    {G M : Finset (Finset V)} (hMG : M ⊆ G) (v : V) :
    finsetDeg (G \ M) v = finsetDeg G v - finsetDeg M v := by
  unfold finsetDeg
  have h1 : (G \ M).filter (fun e => v ∈ e) =
      G.filter (fun e => v ∈ e) \ M.filter (fun e => v ∈ e) := by
    ext e; simp; tauto
  rw [h1, Finset.card_sdiff]
  intro e he
  simp only [Finset.mem_filter] at he ⊢
  exact ⟨hMG he.1, he.2⟩

private lemma robust_expander_sdiff_matching {V : Type} [Fintype V] [DecidableEq V]
    {ε τ : ℝ} {G M : Finset (Finset V)}
    (hε : 0 < ε) (hRE : IsRobustExpander ε τ G) (hM : IsMatching M)
    (hn : 2 ≤ ε * (Fintype.card V : ℝ)) :
    IsRobustExpander (ε / 2) τ (G \ M) := by
  rcases hRE with ⟨hετ, hτ1, hExp⟩
  refine ⟨by linarith only [hε, hετ], hτ1, ?_⟩
  intro S hS1 hS2
  have hsub : robustNbrs ε G S ⊆ robustNbrs (ε / 2) (G \ M) S := by
    intro x hx
    simp only [robustNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    set A := nbrs G x ∩ S
    set B := nbrs (G \ M) x ∩ S
    have hdiff_card : (A \ B).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu w hw
      simp only [A, B, Finset.mem_sdiff, Finset.mem_inter, nbrs, Finset.mem_filter,
        Finset.mem_univ, true_and] at hu hw
      have huM : ({x, u} : Finset V) ∈ M := by
        by_contra hnot
        exact hu.2 ⟨⟨hu.1.1.1, hu.1.1.2, hnot⟩, hu.1.2⟩
      have hwM : ({x, w} : Finset V) ∈ M := by
        by_contra hnot
        exact hw.2 ⟨⟨hw.1.1.1, hw.1.1.2, hnot⟩, hw.1.2⟩
      have hEq : ({x, u} : Finset V) = {x, w} := by
        by_contra hne
        have hdisj := hM _ huM _ hwM hne
        exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x _) (Finset.mem_insert_self x _)
      have huIn : u ∈ ({x, w} : Finset V) := by rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at huIn
      exact huIn.resolve_left hu.1.1.1
    have hA_le : A.card ≤ B.card + 1 := by
      have h1 : A ⊆ B ∪ (A \ B) := by intro u hu; by_cases h : u ∈ B <;> simp [h, hu]
      calc A.card ≤ (B ∪ (A \ B)).card := Finset.card_le_card h1
        _ ≤ B.card + (A \ B).card := Finset.card_union_le _ _
        _ ≤ B.card + 1 := by omega
    have hA_real : (A.card : ℝ) ≤ (B.card : ℝ) + 1 := by exact_mod_cast hA_le
    linarith only [hx, hA_real, hn]
  have hcard : ((robustNbrs ε G S).card : ℝ) ≤ ((robustNbrs (ε / 2) (G \ M) S).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hExpS := hExp S hS1 hS2
  linarith only [hcard, hExpS, hn]

private lemma lower_regular_deg_bound {V : Type} [Fintype V] [DecidableEq V]
    {p ε : ℝ} {n r : ℕ} {G : Finset (Finset V)}
    (hnV : Fintype.card V = n) (hLR : IsLowerRegular p ε G)
    (hreg : ∀ v : V, finsetDeg G v = r)
    (hε0 : 0 < ε) (hεp : ε ≤ p / 4) (hε4 : ε ≤ 1 / 4)
    (hn_large : (16 : ℝ) / ε ≤ (n : ℝ)) :
    (p / 2) * (n : ℝ) ≤ (r : ℝ) := by
  have h16 : (16 : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε0).mp hn_large
  have h16' : (16 : ℝ) ≤ ε * (n : ℝ) := by linarith only [h16]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) < 16 / ε := by positivity
    linarith only [this, hn_large]
  set k : ℕ := Nat.ceil (ε * (n : ℝ))
  have hk_ge : ε * (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < ε * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := by linarith only [h16', hk_ge]
  have h1n : (1 : ℝ) ≤ (1 / 16 : ℝ) * (n : ℝ) := by nlinarith only [h16', hε4, hn_pos]
  have hk_le_n : k ≤ n := by
    have h1 : (k : ℝ) ≤ (n : ℝ) := by nlinarith only [hk_lt, hε4, h1n, hn_pos]
    exact_mod_cast h1
  have hkle : k ≤ (Finset.univ : Finset V).card := by rw [Finset.card_univ, hnV]; exact hk_le_n
  rcases Finset.exists_subset_card_eq hkle with ⟨S, -, hScard⟩
  set T : Finset V := Finset.univ \ S
  have hdisj : Disjoint S T := disjoint_sdiff_self_right
  have hTcard : T.card = n - k := by
    rw [Finset.card_sdiff (Finset.subset_univ S), Finset.card_univ, hnV, hScard]
  have hT_real : (T.card : ℝ) = (n : ℝ) - (k : ℝ) := by
    rw [hTcard, Nat.cast_sub hk_le_n]
  have hT_ge : ε * (Fintype.card V : ℝ) ≤ (T.card : ℝ) := by
    rw [hnV, hT_real]
    nlinarith only [hk_lt, hε4, h1n, hn_pos]
  have hS_ge : ε * (Fintype.card V : ℝ) ≤ (S.card : ℝ) := by
    rw [hnV, hScard]; exact hk_ge
  have hcross_ge := hLR S T hdisj hS_ge hT_ge
  have hcross_le_nat : (crossEdges G S T).card ≤ k * r := by
    have hsub : crossEdges G S T ⊆ S.biUnion (fun v => G.filter (fun e => v ∈ e)) := by
      intro e he
      simp only [crossEdges, Finset.mem_filter] at he
      rcases he.2.1 with ⟨v, hv⟩
      rw [Finset.mem_inter] at hv
      exact Finset.mem_biUnion.mpr ⟨v, hv.2, Finset.mem_filter.mpr ⟨he.1, hv.1⟩⟩
    calc (crossEdges G S T).card
        ≤ (S.biUnion (fun v => G.filter (fun e => v ∈ e))).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ S, (G.filter (fun e => v ∈ e)).card := Finset.card_biUnion_le
      _ = ∑ _v ∈ S, r := Finset.sum_congr rfl (fun v _ => hreg v)
      _ = k * r := by rw [Finset.sum_const, hScard, smul_eq_mul]
  have hcross_le : ((crossEdges G S T).card : ℝ) ≤ (k : ℝ) * (r : ℝ) := by
    exact_mod_cast hcross_le_nat
  have h1 : (p - ε) * (k : ℝ) * ((n : ℝ) - (k : ℝ)) ≤ (k : ℝ) * (r : ℝ) := by
    rw [hScard, hT_real] at hcross_ge
    linarith only [hcross_ge, hcross_le]
  have h2 : (p - ε) * ((n : ℝ) - (k : ℝ)) ≤ (r : ℝ) := by
    have h1' : (k : ℝ) * ((p - ε) * ((n : ℝ) - (k : ℝ))) ≤ (k : ℝ) * (r : ℝ) := by linarith only [h1]
    exact le_of_mul_le_mul_left h1' hk_pos_real
  have hnk : (11 / 16 : ℝ) * (n : ℝ) ≤ (n : ℝ) - (k : ℝ) := by nlinarith only [hk_lt, hε4, h1n, hn_pos]
  have hpe : (3 / 4 : ℝ) * p ≤ p - ε := by linarith only [hεp]
  have hp0 : 0 < p := by linarith only [hε0, hεp]
  have h3 : (3 / 4 : ℝ) * p * ((11 / 16 : ℝ) * (n : ℝ)) ≤ (p - ε) * ((n : ℝ) - (k : ℝ)) :=
    mul_le_mul hpe hnk (by positivity) (by linarith only [hεp, hp0])
  nlinarith only [h2, h3, hp0, hn_pos]

/-- Full sorry-free reduction of `RegularOptimalColoringStatement` to Kühn–Osthus Theorem 3.9,
using the already-verified `Prop310.prop_3_10` and `PerfectMatching.perfect_matching_lower_regular`. -/
theorem regular_optimal_coloring_of_thm39 (hT39 : Thm39Statement) :
    RegularOptimalColoringStatement := by
  intro p hp0 hp1
  let α : ℝ := p / 4
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hα1 : α < 1 := by dsimp [α]; linarith only [hp1]
  rcases hT39 α hα0 hα1 with ⟨τ, hτ0, hτ1, hT39'⟩
  rcases prop_3_10 p τ hp0 hp1 hτ0 hτ1 with ⟨c1, hc10, hc1τ, hP310'⟩
  rcases perfect_matching_lower_regular p α hp0 hp1 hα0 hα1 with ⟨c2, hc20, hc21, hPM'⟩
  set c0 : ℝ := min (min c1 c2) (min (p / 4) (1 / 4))
  refine ⟨c0, by positivity, ?_, ?_⟩
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by norm_num))
  intro ε hε0 hεc0
  have hεc1 : ε ≤ c1 := le_trans hεc0 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hεc2 : ε ≤ c2 := le_trans hεc0 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hεp4 : ε ≤ p / 4 := le_trans hεc0 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε4 : ε ≤ 1 / 4 := le_trans hεc0 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hετ : ε ≤ τ := le_trans hεc1 hc1τ
  rcases hP310' ε hε0 hεc1 with ⟨n1, hn1, hP310''⟩
  rcases hPM' ε hε0 hεc2 with ⟨n2, hn2, hPM''⟩
  rcases hT39' ε hε0 hετ with ⟨n3, hn3, hT39_even⟩
  rcases hT39' (ε / 2) (by positivity) (by linarith only [hε0, hετ]) with ⟨n4, hn4, hT39_odd⟩
  set n5 : ℕ := max (Nat.ceil (16 / ε)) (Nat.ceil (4 / p))
  set n0 : ℕ := max (max n1 n2) (max (max n3 n4) (max n5 4))
  refine ⟨n0, by omega, ?_⟩
  intro n hn heven V _ _ hnV G hG2 hLR r hreg
  have hn_n1 : n1 ≤ n := by omega
  have hn_n2 : n2 ≤ n := by omega
  have hn_n3 : n3 ≤ n := by omega
  have hn_n4 : n4 ≤ n := by omega
  have hn_16ε : (16 : ℝ) / ε ≤ (n : ℝ) := by
    have h1 : Nat.ceil (16 / ε) ≤ n := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hn_4p : (4 : ℝ) / p ≤ (n : ℝ) := by
    have h1 : Nat.ceil (4 / p) ≤ n := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have h16ε : (16 : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hε0).mp hn_16ε
  have h4p : (4 : ℝ) ≤ (n : ℝ) * p := (div_le_iff₀ hp0).mp hn_4p
  have hr_ge : (p / 2) * (n : ℝ) ≤ (r : ℝ) :=
    lower_regular_deg_bound hnV hLR hreg hε0 hεp4 hε4 hn_16ε
  have hRE : IsRobustExpander ε τ G := hP310'' n hn_n1 hnV G hG2 hLR
  have hevenV : Even (Fintype.card V) := by rw [hnV]; exact heven
  by_cases hreven : Even r
  · have hrα : α * (n : ℝ) ≤ (r : ℝ) := by
      dsimp [α]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith only [hr_ge, hp0, hn_nn]
    rcases hT39_even n hn_n3 hnV G hG2 hRE r hreven hrα hreg with ⟨C, hCh, _, hCun⟩
    have hcol := hasProperEdgeColoring_biUnion C
      (fun i => hamilton_cycle_even_two_coloring (hCh i) hevenV)
    rw [hCun] at hcol
    have h2r : 2 * (r / 2) = r := by rcases hreven with ⟨m, rfl⟩; omega
    rwa [h2r] at hcol
  · have hdegα : ∀ v : V, α * (n : ℝ) ≤ (finsetDeg G v : ℝ) := by
      intro v; rw [hreg v]; dsimp [α]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith only [hr_ge, hp0, hn_nn]
    rcases hPM'' n hn_n2 heven hnV G hG2 hLR hdegα with ⟨M, hMG, hMmatch, hMdeg⟩
    set G' : Finset (Finset V) := G \ M
    have hG'2 : ∀ e ∈ G', e.card = 2 := fun e he => hG2 e (Finset.mem_sdiff.mp he).1
    have hG'reg : ∀ v : V, finsetDeg G' v = r - 1 := by
      intro v; rw [finsetDeg_sdiff hMG v, hreg v, hMdeg v]
    have h2εn : 2 ≤ ε * (Fintype.card V : ℝ) := by rw [hnV]; linarith only [h16ε]
    have hRE' : IsRobustExpander (ε / 2) τ G' :=
      robust_expander_sdiff_matching hε0 hRE hMmatch h2εn
    have hr1_pos : 1 ≤ r := by
      have : (1 : ℝ) ≤ (r : ℝ) := by linarith only [hr_ge, h4p]
      exact_mod_cast this
    have hr1_even : Even (r - 1) := by
      rcases Nat.even_or_odd r with h | ⟨m, rfl⟩
      · exact absurd h hreven
      · exact ⟨m, by omega⟩
    have hr1_α : α * (n : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hr1_pos, Nat.cast_one]
      dsimp [α]
      linarith only [hr_ge, h4p]
    rcases hT39_odd n hn_n4 hnV G' hG'2 hRE' (r - 1) hr1_even hr1_α hG'reg with
      ⟨C, hCh, _, hCun⟩
    have hcol' := hasProperEdgeColoring_biUnion C
      (fun i => hamilton_cycle_even_two_coloring (hCh i) hevenV)
    rw [hCun] at hcol'
    have h2r1 : 2 * ((r - 1) / 2) = r - 1 := by rcases hr1_even with ⟨m, hm⟩; omega
    rw [h2r1] at hcol'
    have hcol := hasProperEdgeColoring_union_matching hcol' hMmatch
    have hun : G' ∪ M = G := Finset.sdiff_union_of_subset hMG
    have hradd : r - 1 + 1 = r := by omega
    rwa [hun, hradd] at hcol

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Reduction
