import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec8Aux

/-!
# Iterative Rödl Nibble Reduction for Lemma 8.1 (`EXT11_S8_L82_NIB`)

Defines the indexed-edge nibble state (`NibbleState`) and the single-step theorem
interface (`NibbleStepStatement`), and proves the complete deterministic reduction
`nibble_from_step : NibbleStepStatement → NibbleLemmaStatement`.

Key design points:
* Empty edges (if any) are filtered from `H'` up front, and edges of `H'_ne` are indexed
  by `E : Fin m → Finset V` so multiplicity of singletons is handled cleanly without
  multiset subtraction ambiguity.
* Forbidden pairs `(a, i)` with `E a ∩ vertsOf (M0 i) ≠ ∅` are removed at `t = 0`.
  Linearity of `H` gives `availDeg_0(v, i) ∈ [(1 - 2β) D, (1 + β) D]` with no `r`-dependence.
* Exact `1 - η` per-round survival is achieved in `Step.lean` via per-vertex dummy cover
  coins and per-edge phantom deletion coins, eliminating exponential `γ^{-r}` error growth
  so `β0` depends only on `(γ, κ)` and not on `r`.
* Choosing `η = 1 - γ^(1/T)` makes `(1 - η)^T = γ` exact.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter

open scoped BigOperators
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Sec8Aux

/-- Linearity of an indexed non-empty multi-hypergraph `E : Fin m → Finset V`:
every edge is non-empty and any two distinct vertices lie in at most one edge index. -/
def IsLinearIndexed {V : Type} [DecidableEq V] {m : ℕ} (E : Fin m → Finset V) : Prop :=
  (∀ a : Fin m, (E a).Nonempty) ∧
  (∀ v u : V, v ≠ u → ∀ a b : Fin m, v ∈ E a → u ∈ E a → v ∈ E b → u ∈ E b → a = b)

/-- Available degree of vertex `v` in colour `i` for surviving edges `H_cur` and lists `L_cur`. -/
def availDeg {V : Type} [DecidableEq V] {m D : ℕ} (E : Fin m → Finset V)
    (H_cur : Finset (Fin m)) (L_cur : Fin m → Finset (Fin D)) (v : V) (i : Fin D) : ℕ :=
  (H_cur.filter (fun a => v ∈ E a ∧ i ∈ L_cur a)).card

/-- Vertices covered by an indexed matching `M : Finset (Fin m)`. -/
def idxVerts {V : Type} [DecidableEq V] {m : ℕ} (E : Fin m → Finset V)
    (M : Finset (Fin m)) : Finset V :=
  M.biUnion E

/-- An indexed matching has pairwise vertex-disjoint edges. -/
def IsIdxMatching {V : Type} [DecidableEq V] {m : ℕ} (E : Fin m → Finset V)
    (M : Finset (Fin m)) : Prop :=
  ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint (E a) (E b)

/-- State of the Rödl Nibble after `t` rounds. -/
structure NibbleState {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}
    (E : Fin m → Finset V) (BV : Fin D → Finset V) where
  H_cur : Finset (Fin m)
  M_cur : Fin D → Finset (Fin m)
  U_cur : Fin D → Finset V
  L_cur : Fin m → Finset (Fin D)
  PhKill : Finset (Fin m)
  hMatch : ∀ i, IsIdxMatching E (M_cur i)
  hDisjM : ∀ i j, i ≠ j → Disjoint (M_cur i) (M_cur j)
  hDisjBV : ∀ i, ∀ a ∈ M_cur i, Disjoint (E a) (BV i)
  hCoverU : ∀ i, BV i ∪ idxVerts E (M_cur i) ⊆ U_cur i
  hListDisj : ∀ a ∈ H_cur, ∀ i ∈ L_cur a, Disjoint (E a) (U_cur i)
  hPartH : ∀ a : Fin m, a ∈ H_cur ∨ a ∈ PhKill ∨ ∃ i : Fin D, a ∈ M_cur i
  hDisjHPh : Disjoint H_cur PhKill
  hDisjHM : ∀ i, Disjoint H_cur (M_cur i)
  hDisjPhM : ∀ i, Disjoint PhKill (M_cur i)

/-- Quantitative invariants at round `t` with step size `η`, base degree `D0`,
error tolerance `ε_t`, and cumulative dummy/phantom error budget `ζ_t`. -/
structure NibbleInv {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}
    (E : Fin m → Finset V) (BV : Fin D → Finset V) (FV : Finset (Finset V))
    (r : ℕ) (β η D0 : ℝ) (t : ℕ) (ε_t ζ_t : ℝ)
    (st : NibbleState E BV) : Prop where
  list_ub : ∀ a ∈ st.H_cur,
    ((st.L_cur a).card : ℝ) ≤ (1 + ε_t) * ((1 - η) ^ (r * t) * D0)
  list_lb : ∀ a ∈ st.H_cur,
    (1 - 2 * β - ε_t) * ((1 - η) ^ (r * t) * D0) ≤ ((st.L_cur a).card : ℝ)
  deg_ub : ∀ i : Fin D, ∀ v : V, v ∉ st.U_cur i →
    (availDeg E st.H_cur st.L_cur v i : ℝ) ≤ (1 + ε_t) * ((1 - η) ^ (r * t) * D0)
  deg_lb : ∀ i : Fin D, ∀ v : V, v ∉ st.U_cur i →
    (1 - 3 * β - ε_t) * ((1 - η) ^ (r * t) * D0) ≤ (availDeg E st.H_cur st.L_cur v i : ℝ)
  pseudo : ∀ i : Fin D, ∀ S ∈ FV,
    |(((S \ st.U_cur i).card : ℝ)) - (1 - η) ^ t * (((S \ BV i).card : ℝ))| ≤
      ε_t * (Fintype.card V : ℝ)
  dum_ub : ∀ i : Fin D,
    (((st.U_cur i \ (BV i ∪ idxVerts E (st.M_cur i))).card : ℝ)) ≤
      ζ_t * (Fintype.card V : ℝ)
  rem_deg_ub : ∀ w : V,
    (((st.H_cur.filter (fun a => w ∈ E a)).card : ℝ)) ≤
      (1 - η) ^ t * (((Finset.univ.filter (fun a => w ∈ E a)).card : ℝ)) + ε_t * D0
  ph_deg_ub : ∀ w : V,
    (((st.PhKill.filter (fun a => w ∈ E a)).card : ℝ)) ≤ ζ_t * D0

/-- Single-step Rödl Nibble theorem statement to be proved in `Step.lean`. -/
def NibbleStepStatement : Prop :=
  ∀ r : ℕ, 1 ≤ r →
  ∀ η : ℝ, 0 < η → η ≤ 1 / (16000 * (r : ℝ) ^ 2) →
  ∀ c_deg : ℝ, 0 < c_deg →
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ {m D : ℕ}, (D : ℝ) ≤ (n : ℝ) → 1 ≤ D →
  ∀ (E : Fin m → Finset V), IsLinearIndexed E → (∀ a, (E a).card ≤ r) →
  ∀ (BV : Fin D → Finset V) (FV : Finset (Finset V)),
    (FV.card : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) →
  ∀ (β D0 : ℝ), 0 < β → β ≤ 1 / 40 →
    (D : ℝ) ≤ D0 → D0 ≤ 2 * (D : ℝ) →
    (∀ w : V, ((Finset.univ.filter (fun a : Fin m => w ∈ E a)).card : ℝ) ≤ D0) →
  ∀ (t : ℕ) (ε_t ζ_t : ℝ),
    0 ≤ ε_t → ε_t ≤ 1 / 20 → 0 ≤ ζ_t →
    c_deg * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (1 - η) ^ (r * t) * D0 →
  ∀ st : NibbleState E BV, NibbleInv E BV FV r β η D0 t ε_t ζ_t st →
    ∃ st' : NibbleState E BV,
      NibbleInv E BV FV r β η D0 (t + 1)
        (ε_t + 100 * (r : ℝ) ^ 2 * η ^ 2)
        (ζ_t + 4 * β * η + 3 * ε_t * η + 100 * (r : ℝ) ^ 2 * η ^ 2)
        st'

section Helpers

/-- Elementary upper bound on `1 - γ^(1/T)` via `Real.add_one_le_exp`. -/
private lemma one_sub_rpow_inv_le {γ : ℝ} (hγ0 : 0 < γ) (_hγ1 : γ ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) :
    1 - γ ^ ((1 : ℝ) / (T : ℝ)) ≤ Real.log (1 / γ) / (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hlog : Real.log γ = -Real.log (1 / γ) := by
    rw [one_div, Real.log_inv, neg_neg]
  have hrpow : γ ^ ((1 : ℝ) / (T : ℝ)) = Real.exp (-Real.log (1 / γ) / (T : ℝ)) := by
    rw [Real.rpow_def_of_pos hγ0, hlog]
    congr 1
    ring
  rw [hrpow]
  have hexp := Real.add_one_le_exp (-Real.log (1 / γ) / (T : ℝ))
  have hneg : -Real.log (1 / γ) / (T : ℝ) = -(Real.log (1 / γ) / (T : ℝ)) := neg_div _ _
  linarith

private lemma rpow_inv_pow_eq {γ : ℝ} (hγ0 : 0 < γ) {T : ℕ} (hT : 1 ≤ T) :
    (γ ^ ((1 : ℝ) / (T : ℝ))) ^ T = γ := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hγ0.le]
  have hmul : (1 : ℝ) / (T : ℝ) * (T : ℝ) = 1 := one_div_mul_cancel hTpos.ne'
  rw [hmul, Real.rpow_one]

private lemma fin_univ_val (m : ℕ) :
    (Finset.univ : Finset (Fin m)).val = (List.finRange m : Multiset (Fin m)) := by
  have h : (⟨(List.finRange m : Multiset (Fin m)), List.nodup_finRange m⟩ : Finset (Fin m)) =
      Finset.univ := by
    ext i; simp
  exact congrArg Finset.val h.symm

private lemma univ_val_map_get {α : Type*} (L : List α) :
    ((Finset.univ : Finset (Fin L.length)).val).map (fun idx => L.get idx) = (L : Multiset α) := by
  rw [fin_univ_val, Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get]

private lemma multiDeg_eq_card_filter_get {V : Type} [DecidableEq V]
    (L : List (Finset V)) (w : V) :
    multiDeg (L : Multiset (Finset V)) w =
      (Finset.univ.filter (fun idx : Fin L.length => w ∈ L.get idx)).card := by
  unfold multiDeg
  rw [← univ_val_map_get L, Multiset.filter_map, Multiset.card_map]
  rfl

/-- Convert a linear multi-hypergraph (filtered to non-empty edges) into an indexed
linear multi-hypergraph. -/
private lemma isLinearIndexed_of_linear {V : Type} [DecidableEq V]
    (H' : Multiset (Finset V)) (hlin : IsLinearMultiHypergraph H')
    (hne : ∀ e ∈ H', e.Nonempty) (L : List (Finset V)) (hL : (L : Multiset (Finset V)) = H') :
    IsLinearIndexed (fun idx : Fin L.length => L.get idx) := by
  refine ⟨?_, ?_⟩
  · intro a
    apply hne (L.get a)
    rw [← hL]
    exact Multiset.mem_coe.mpr (List.get_mem L a)
  · intro v u hvu a b hva hua hvb hub
    have ha_mem : L.get a ∈ H' := by
      rw [← hL]; exact Multiset.mem_coe.mpr (List.get_mem L a)
    have hb_mem : L.get b ∈ H' := by
      rw [← hL]; exact Multiset.mem_coe.mpr (List.get_mem L b)
    have heq : L.get a = L.get b := by
      by_contra hne_ab
      have hcard := hlin.2 (L.get a) ha_mem (L.get b) hb_mem hne_ab
      have hsub : ({v, u} : Finset V) ⊆ L.get a ∩ L.get b := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hva, hvb⟩
        · exact Finset.mem_inter.mpr ⟨hua, hub⟩
      have h2 : 2 ≤ (L.get a ∩ L.get b).card := by
        have hpair : ({v, u} : Finset V).card = 2 := Finset.card_pair hvu
        calc 2 = ({v, u} : Finset V).card := hpair.symm
          _ ≤ (L.get a ∩ L.get b).card := Finset.card_le_card hsub
      omega
    have hcard_a : 2 ≤ (L.get a).card := by
      have hsub : ({v, u} : Finset V) ⊆ L.get a := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 2 = ({v, u} : Finset V).card := (Finset.card_pair hvu).symm
        _ ≤ (L.get a).card := Finset.card_le_card hsub
    have hcnt : H'.count (L.get a) ≤ 1 := hlin.1 (L.get a) ha_mem hcard_a
    by_contra hab
    have h2le : 2 ≤ (L : Multiset (Finset V)).count (L.get a) := by
      rw [← univ_val_map_get L, Multiset.count_eq_card_filter_eq, Multiset.filter_map,
        Multiset.card_map]
      have hsub : ({a, b} : Finset (Fin L.length)) ⊆
          Finset.univ.filter (fun idx : Fin L.length => L.get a = L.get idx) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl
        · rfl
        · exact heq
      have hpair : ({a, b} : Finset (Fin L.length)).card = 2 := Finset.card_pair hab
      have hle : ({a, b} : Finset (Fin L.length)).card ≤
          (Finset.univ.filter (fun idx : Fin L.length => L.get a = L.get idx)).card :=
        Finset.card_le_card hsub
      have hfilt_eq :
          (Multiset.filter ((fun x => L.get a = x) ∘ fun idx : Fin L.length => L.get idx)
            (Finset.univ : Finset (Fin L.length)).val).card =
          (Finset.univ.filter (fun idx : Fin L.length => L.get a = L.get idx)).card := rfl
      omega
    rw [hL] at h2le
    omega

/-- In a linear indexed hypergraph, the number of edges containing `v` and intersecting `B`
(where `v ∉ B`) is at most `B.card`. -/
private lemma card_incident_intersecting_le {V : Type} [DecidableEq V] {m : ℕ}
    (E : Fin m → Finset V) (hlin : IsLinearIndexed E)
    (v : V) (B : Finset V) (hvB : v ∉ B) :
    (Finset.univ.filter (fun a : Fin m => v ∈ E a ∧ (E a ∩ B).Nonempty)).card ≤ B.card := by
  classical
  let S := Finset.univ.filter (fun a : Fin m => v ∈ E a ∧ (E a ∩ B).Nonempty)
  let f : Fin m → V := fun a =>
    if h : (E a ∩ B).Nonempty then h.choose else v
  have hf_mem : ∀ a ∈ S, f a ∈ B := by
    intro a ha
    have hne : (E a ∩ B).Nonempty := (Finset.mem_filter.mp ha).2.2
    simp only [f, dif_pos hne]
    exact (Finset.mem_inter.mp hne.choose_spec).2
  have hf_inj : Set.InjOn f (S : Set (Fin m)) := by
    intro a ha b hb hfab
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hne_a : (E a ∩ B).Nonempty := ha'.2.2
    have hne_b : (E b ∩ B).Nonempty := hb'.2.2
    have hua : f a ∈ E a ∧ f a ∈ B := by
      simp only [f, dif_pos hne_a]
      exact Finset.mem_inter.mp hne_a.choose_spec
    have hub : f b ∈ E b ∧ f b ∈ B := by
      simp only [f, dif_pos hne_b]
      exact Finset.mem_inter.mp hne_b.choose_spec
    have hvu : v ≠ f a := fun h => hvB (h ▸ hua.2)
    exact hlin.2 v (f a) hvu a b ha'.2.1 hua.1 hb'.2.1 (hfab ▸ hub.1)
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ B.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)

/-- `IsLinearMultiHypergraph` is hereditary under `≤`. -/
private lemma isLinearMultiHypergraph_of_le {V : Type} [DecidableEq V]
    {H1 H2 : Multiset (Finset V)} (hle : H1 ≤ H2) (hlin : IsLinearMultiHypergraph H2) :
    IsLinearMultiHypergraph H1 := by
  refine ⟨?_, ?_⟩
  · intro e he hcard
    exact le_trans (Multiset.le_iff_count.mp hle e)
      (hlin.1 e (Multiset.mem_of_le hle he) hcard)
  · intro e he f hf hne
    exact hlin.2 e (Multiset.mem_of_le hle he) f (Multiset.mem_of_le hle hf) hne

/-- An indexed matching maps injectively into `Finset (Finset V)` and yields a matching. -/
private lemma idxMatching_image {V : Type} [DecidableEq V] {m : ℕ}
    (E : Fin m → Finset V) (hne : ∀ a, (E a).Nonempty)
    (M : Finset (Fin m)) (hM : IsIdxMatching E M) :
    IsMatching (M.image E) ∧
    (M.image E).val = M.val.map E ∧
    vertsOf (M.image E) = idxVerts E M := by
  have hinj : Set.InjOn E (M : Set (Fin m)) := by
    intro a ha b hb hab
    by_contra hne_ab
    have hdisj := hM a ha b hb hne_ab
    rw [hab] at hdisj
    rcases hne b with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hdisj hx hx
  refine ⟨?_, ?_, ?_⟩
  · intro e he f hf hef
    rcases Finset.mem_image.mp he with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hf with ⟨b, hb, rfl⟩
    exact hM a ha b hb (fun h => hef (congrArg E h))
  · exact Finset.image_val_of_injOn hinj
  · ext v
    simp [vertsOf, idxVerts]

private lemma finset_union_val_of_disjoint {α : Type*} [DecidableEq α]
    {s t : Finset α} (h : Disjoint s t) : (s ∪ t).val = s.val + t.val := by
  rw [← Finset.disjUnion_eq_union s t h]
  rfl

/-- Pairwise disjoint index sets have mapped multiset sum `≤ univ.val.map E`. -/
private lemma sum_map_le_univ_map {V : Type} [DecidableEq V] {m D : ℕ}
    (E : Fin m → Finset V) (M : Fin D → Finset (Fin m))
    (hdisj : ∀ i j, i ≠ j → Disjoint (M i) (M j)) :
    (∑ i : Fin D, (M i).val.map E) ≤ (Finset.univ : Finset (Fin m)).val.map E := by
  have hsum_map : (∑ i : Fin D, (M i).val.map E) = (∑ i : Fin D, (M i).val).map E := by
    have h : ∀ s : Finset (Fin D),
        (∑ i ∈ s, (M i).val.map E) = (∑ i ∈ s, (M i).val).map E := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]
    exact h Finset.univ
  rw [hsum_map]
  apply Multiset.map_le_map
  have hbi : (Finset.univ.biUnion M).val = ∑ i : Fin D, (M i).val := by
    have h : ∀ s : Finset (Fin D), (s.biUnion M).val = ∑ i ∈ s, (M i).val := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha, ← ih]
        have hda : Disjoint (M a) (s.biUnion M) := by
          rw [Finset.disjoint_biUnion_right]
          intro b hb
          exact hdisj a b (fun h => ha (h ▸ hb))
        exact finset_union_val_of_disjoint hda
    exact h Finset.univ
  rw [← hbi]
  exact Finset.val_le_iff.mpr (Finset.subset_univ _)

/-- Multiset degree of `H' - S` when `S ≤ H'_ne` and `H'_ne = H'.filter Nonempty`. -/
private lemma multiDeg_sub_eq_filter_nonempty {V : Type} [DecidableEq V]
    (H' S : Multiset (Finset V)) (hS : S ≤ H'.filter (fun e => e.Nonempty)) (w : V) :
    multiDeg (H' - S) w = multiDeg (H'.filter (fun e => e.Nonempty) - S) w := by
  have hHne_le : H'.filter (fun e => e.Nonempty) ≤ H' := Multiset.filter_le _ _
  have hS_le : S ≤ H' := le_trans hS hHne_le
  have hdeg_add : ∀ A B : Multiset (Finset V),
      multiDeg (A + B) w = multiDeg A w + multiDeg B w := by
    intro A B; unfold multiDeg; rw [Multiset.filter_add, Multiset.card_add]
  have h1 : multiDeg (H' - S) w + multiDeg S w = multiDeg H' w := by
    rw [← hdeg_add, Multiset.sub_add_cancel hS_le]
  have h2 : multiDeg (H'.filter (fun e => e.Nonempty) - S) w + multiDeg S w =
      multiDeg (H'.filter (fun e => e.Nonempty)) w := by
    rw [← hdeg_add, Multiset.sub_add_cancel hS]
  have h3 : multiDeg (H'.filter (fun e => e.Nonempty)) w = multiDeg H' w := by
    unfold multiDeg
    rw [Multiset.filter_filter]
    congr 1
    refine Multiset.filter_congr fun e _ => ?_
    exact ⟨fun h => h.1, fun h => ⟨h, ⟨w, h⟩⟩⟩
  omega

/-- Inductive `T`-step iteration of `NibbleStepStatement`. -/
private lemma run_nibble_rounds {V : Type} [Fintype V] [DecidableEq V] {m D : ℕ}
    {E : Fin m → Finset V} {BV : Fin D → Finset V} {FV : Finset (Finset V)}
    {r : ℕ} {β η D0 α : ℝ} {T : ℕ}
    (hstep : ∀ t < T, ∀ ε_t ζ_t : ℝ,
      0 ≤ ε_t → ε_t ≤ 1 / 20 → 0 ≤ ζ_t →
      ∀ st : NibbleState E BV, NibbleInv E BV FV r β η D0 t ε_t ζ_t st →
        ∃ st' : NibbleState E BV,
          NibbleInv E BV FV r β η D0 (t + 1) (ε_t + α)
            (ζ_t + 4 * β * η + 3 * ε_t * η + α) st')
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hη0 : 0 ≤ η) (hD0 : 0 ≤ D0)
    (hTα : (T : ℝ) * α ≤ 1 / 20)
    (st0 : NibbleState E BV)
    (h0 : NibbleInv E BV FV r β η D0 0 0 0 st0) :
    ∀ t ≤ T, ∃ st : NibbleState E BV,
      NibbleInv E BV FV r β η D0 t
        ((t : ℝ) * α)
        ((t : ℝ) * (4 * β * η + 3 * ((T : ℝ) * α) * η + α)) st := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨st0, by simpa using h0⟩
  | succ t ih =>
    intro htT
    have ht_lt : t < T := Nat.lt_of_succ_le htT
    rcases ih (Nat.le_of_lt ht_lt) with ⟨st, hst⟩
    set ε_t : ℝ := (t : ℝ) * α
    set ζ_t : ℝ := (t : ℝ) * (4 * β * η + 3 * ((T : ℝ) * α) * η + α)
    have hε0 : 0 ≤ ε_t := by positivity
    have hε_le : ε_t ≤ 1 / 20 := by
      have ht_le : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast (Nat.le_of_lt ht_lt)
      calc ε_t = (t : ℝ) * α := rfl
        _ ≤ (T : ℝ) * α := mul_le_mul_of_nonneg_right ht_le hα0
        _ ≤ 1 / 20 := hTα
    have hζ0 : 0 ≤ ζ_t := by positivity
    rcases hstep t ht_lt ε_t ζ_t hε0 hε_le hζ0 st hst with ⟨st', hst'⟩
    refine ⟨st', ?_⟩
    have hε_eq : ε_t + α = ((t + 1 : ℕ) : ℝ) * α := by push_cast; ring
    have hζ_le : ζ_t + 4 * β * η + 3 * ε_t * η + α ≤
        ((t + 1 : ℕ) : ℝ) * (4 * β * η + 3 * ((T : ℝ) * α) * η + α) := by
      have ht_le : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast (Nat.le_of_lt ht_lt)
      have hε_T : ε_t ≤ (T : ℝ) * α := mul_le_mul_of_nonneg_right ht_le hα0
      have h3 : 3 * ε_t * η ≤ 3 * ((T : ℝ) * α) * η := by nlinarith
      push_cast
      dsimp only [ζ_t]
      linarith
    exact
      { list_ub := fun a ha => by rw [← hε_eq]; exact hst'.list_ub a ha
        list_lb := fun a ha => by rw [← hε_eq]; exact hst'.list_lb a ha
        deg_ub := fun i v hv => by rw [← hε_eq]; exact hst'.deg_ub i v hv
        deg_lb := fun i v hv => by rw [← hε_eq]; exact hst'.deg_lb i v hv
        pseudo := fun i S hS => by rw [← hε_eq]; exact hst'.pseudo i S hS
        dum_ub := fun i => le_trans (hst'.dum_ub i)
          (mul_le_mul_of_nonneg_right hζ_le (Nat.cast_nonneg _))
        rem_deg_ub := fun w => by rw [← hε_eq]; exact hst'.rem_deg_ub w
        ph_deg_ub := fun w => le_trans (hst'.ph_deg_ub w)
          (mul_le_mul_of_nonneg_right hζ_le hD0) }

end Helpers

set_option maxHeartbeats 800000 in
/-- Main deterministic reduction: `NibbleStepStatement` implies `NibbleLemmaStatement`. -/
theorem nibble_from_step (hStep : NibbleStepStatement) : NibbleLemmaStatement := by
  refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
  intro γ hγ0 hγc κ hκ0 hκc
  set Lγ : ℝ := Real.log (1 / γ) + 1 with hLγ_def
  have hlog_pos : 0 < Real.log (1 / γ) := by
    apply Real.log_pos
    rw [one_lt_div hγ0]
    linarith
  have hLγ_gt1 : 1 < Lγ := by rw [hLγ_def]; linarith
  have hLγ_pos : 0 < Lγ := by linarith
  set β0 : ℝ := min (1 / 40) (κ / (40 * Lγ)) with hβ0_def
  refine ⟨β0, ?_, ?_, ?_⟩
  · exact lt_min (by norm_num) (div_pos hκ0 (by positivity))
  · exact le_trans (min_le_left _ _) (by norm_num)
  intro β hβ0' hβle r hr
  have hβ_40 : β ≤ 1 / 40 := le_trans hβle (min_le_left _ _)
  have hβ_κ : β ≤ κ / (40 * Lγ) := le_trans hβle (min_le_right _ _)
  -- Choose number of rounds T large enough
  obtain ⟨T, hT_def⟩ : ∃ T : ℕ, T = Nat.ceil (20000 * (r : ℝ) ^ 2 * Lγ ^ 3 / κ) + 100 := ⟨_, rfl⟩
  have hT_ge1 : 1 ≤ T := by omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT_ge1)
  have hT_lower : 20000 * (r : ℝ) ^ 2 * Lγ ^ 3 / κ ≤ (T : ℝ) := by
    have h1 : 20000 * (r : ℝ) ^ 2 * Lγ ^ 3 / κ ≤ (Nat.ceil (20000 * (r : ℝ) ^ 2 * Lγ ^ 3 / κ) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (20000 * (r : ℝ) ^ 2 * Lγ ^ 3 / κ) : ℝ) ≤ (T : ℝ) := by
      rw [hT_def]; push_cast; linarith
    exact le_trans h1 h2
  -- Exact step size η = 1 - γ^(1/T) so (1 - η)^T = γ
  set η : ℝ := 1 - γ ^ ((1 : ℝ) / (T : ℝ)) with hη_def
  have h1subη : 1 - η = γ ^ ((1 : ℝ) / (T : ℝ)) := by rw [hη_def]; ring
  have hpowT : (1 - η) ^ T = γ := by rw [h1subη]; exact rpow_inv_pow_eq hγ0 hT_ge1
  have hη_pos : 0 < η := by
    rw [hη_def, sub_pos]
    exact Real.rpow_lt_one hγ0.le (by linarith) (div_pos one_pos hT_pos)
  have hη_le_log : η ≤ Real.log (1 / γ) / (T : ℝ) :=
    one_sub_rpow_inv_le hγ0 (by linarith) hT_ge1
  have hη_le_L : η ≤ Lγ / (T : ℝ) :=
    le_trans hη_le_log (div_le_div_of_nonneg_right (by linarith) hT_pos.le)
  have hTη_le : (T : ℝ) * η ≤ Lγ := by
    calc (T : ℝ) * η ≤ (T : ℝ) * (Lγ / (T : ℝ)) := mul_le_mul_of_nonneg_left hη_le_L hT_pos.le
      _ = Lγ := mul_div_cancel₀ Lγ hT_pos.ne'
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
  have hη_small : η ≤ κ / (20000 * (r : ℝ) ^ 2 * Lγ ^ 2) := by
    have hden1 : 0 < 20000 * (r : ℝ) ^ 2 * Lγ ^ 2 := by positivity
    have h1 : Lγ / (T : ℝ) ≤ κ / (20000 * (r : ℝ) ^ 2 * Lγ ^ 2) := by
      rw [div_le_div_iff₀ hT_pos hden1]
      have hmul := (div_le_iff₀ hκ0).mp hT_lower
      calc Lγ * (20000 * (r : ℝ) ^ 2 * Lγ ^ 2)
          = 20000 * (r : ℝ) ^ 2 * Lγ ^ 3 := by ring
        _ ≤ (T : ℝ) * κ := hmul
        _ = κ * (T : ℝ) := mul_comm _ _
    exact le_trans hη_le_L h1
  have hη_bound : η ≤ 1 / (16000 * (r : ℝ) ^ 2) := by
    have h1 : κ / (20000 * (r : ℝ) ^ 2 * Lγ ^ 2) ≤ 1 / (16000 * (r : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hL2 : 1 ≤ Lγ ^ 2 := by nlinarith [hLγ_gt1]
      have hκ1 : κ ≤ 1 := by linarith
      calc κ * (16000 * (r : ℝ) ^ 2)
          ≤ 1 * (16000 * (r : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hκ1 (by positivity)
        _ ≤ 1 * (20000 * (r : ℝ) ^ 2 * 1) := by linarith [sq_nonneg (r : ℝ)]
        _ ≤ 1 * (20000 * (r : ℝ) ^ 2 * Lγ ^ 2) := by
            gcongr
    exact le_trans hη_small h1
  -- Get n0 from NibbleStepStatement with c_deg = γ ^ r
  have hcdeg_pos : 0 < γ ^ r := pow_pos hγ0 r
  rcases hStep r hr η hη_pos hη_bound (γ ^ r) hcdeg_pos with ⟨n0, hn0_ge1, hn0_spec⟩
  refine ⟨max n0 1, le_max_right _ _, ?_⟩
  intro n hn V _ _ hcardV D hD_lo hD_hi H hH_lin H' hH'_card hH'_deg FV hFV M hM_match hMH_le hM_verts hM_inter
  have hn_n0 : n0 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this)
  have hD_pos_real : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hD_lo
  have hD_ge1 : 1 ≤ D := by
    by_contra hD0
    have : D = 0 := by omega
    subst this
    simp at hD_pos_real
  -- Filter non-empty edges of H' and index them as E : Fin m → Finset V
  obtain ⟨Hne, hHne_def⟩ : ∃ Hne : Multiset (Finset V), Hne = H'.filter (fun e => e.Nonempty) :=
    ⟨_, rfl⟩
  have hHne_le_H' : Hne ≤ H' := by rw [hHne_def]; exact Multiset.filter_le _ _
  have hH'_le_H : H' ≤ H := le_trans (Multiset.le_add_left H' _) hMH_le
  have hHne_lin : IsLinearMultiHypergraph Hne :=
    isLinearMultiHypergraph_of_le (le_trans hHne_le_H' hH'_le_H) hH_lin
  obtain ⟨L, hL_eq⟩ : ∃ L : List (Finset V), (L : Multiset (Finset V)) = Hne :=
    ⟨Hne.toList, Multiset.coe_toList Hne⟩
  let m : ℕ := L.length
  let E : Fin m → Finset V := fun a => L.get a
  have hE_lin : IsLinearIndexed E :=
    isLinearIndexed_of_linear Hne hHne_lin
      (fun e he => (Multiset.mem_filter.mp (hHne_def ▸ he)).2) L hL_eq
  have hE_card : ∀ a : Fin m, (E a).card ≤ r := by
    intro a
    apply hH'_card (E a)
    apply Multiset.mem_of_le hHne_le_H'
    rw [← hL_eq]
    exact Multiset.mem_coe.mpr (List.get_mem L a)
  let BV : Fin D → Finset V := fun i => vertsOf (M i)
  -- Initial state st0 at t = 0
  set D0 : ℝ := (1 + β) * (D : ℝ) with hD0_def
  have hD0_lo : (D : ℝ) ≤ D0 := by
    have hmul : 0 ≤ β * (D : ℝ) := mul_nonneg hβ0'.le hD_pos_real.le
    linarith [hD0_def, show (1 + β) * (D : ℝ) = (D : ℝ) + β * (D : ℝ) by ring]
  have hD0_hi : D0 ≤ 2 * (D : ℝ) := by
    have hmul : β * (D : ℝ) ≤ (D : ℝ) := by
      calc β * (D : ℝ) ≤ 1 * (D : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hD_pos_real.le
        _ = (D : ℝ) := one_mul _
    linarith [hD0_def, show (1 + β) * (D : ℝ) = (D : ℝ) + β * (D : ℝ) by ring]
  let st0 : NibbleState E BV :=
    { H_cur := Finset.univ
      M_cur := fun _ => ∅
      U_cur := BV
      L_cur := fun a => Finset.univ.filter (fun i => Disjoint (E a) (BV i))
      PhKill := ∅
      hMatch := fun _ _ ha => absurd ha (Finset.not_mem_empty _)
      hDisjM := fun _ _ _ => Finset.disjoint_empty_left _
      hDisjBV := fun _ _ ha => absurd ha (Finset.not_mem_empty _)
      hCoverU := fun i => by simp [idxVerts]
      hListDisj := fun a _ i hi => (Finset.mem_filter.mp hi).2
      hPartH := fun a => Or.inl (Finset.mem_univ a)
      hDisjHPh := Finset.disjoint_empty_right _
      hDisjHM := fun _ => Finset.disjoint_empty_right _
      hDisjPhM := fun _ => Finset.disjoint_empty_left _ }
  -- Verify initial invariants h0 at t = 0
  have h0 : NibbleInv E BV FV r β η D0 0 0 0 st0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a _
      simp only [st0, mul_zero, pow_zero, one_mul, add_zero]
      have hle : ((Finset.univ.filter (fun i : Fin D => Disjoint (E a) (BV i))).card : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast (le_trans (Finset.card_le_univ _) (by simp))
      linarith
    · intro a _
      simp only [st0, mul_zero, pow_zero, one_mul, sub_zero]
      have ha_H' : E a ∈ H' := by
        apply Multiset.mem_of_le hHne_le_H'
        rw [← hL_eq]
        exact Multiset.mem_coe.mpr (List.get_mem L a)
      have hbad := hM_inter (E a) ha_H'
      have hcomp :
          (Finset.univ.filter (fun i : Fin D => Disjoint (E a) (BV i))).card +
          (Finset.univ.filter (fun i : Fin D => (E a ∩ BV i).Nonempty)).card = D := by
        have hdisj_f : Disjoint
            (Finset.univ.filter (fun i : Fin D => Disjoint (E a) (BV i)))
            (Finset.univ.filter (fun i : Fin D => (E a ∩ BV i).Nonempty)) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          have hd := (Finset.mem_filter.mp h1).2
          have hne := (Finset.mem_filter.mp h2).2
          rcases hne with ⟨v, hv⟩
          exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
        have hunion :
            (Finset.univ.filter (fun i : Fin D => Disjoint (E a) (BV i))) ∪
            (Finset.univ.filter (fun i : Fin D => (E a ∩ BV i).Nonempty)) = Finset.univ := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases h : (E a ∩ BV i).Nonempty
          · exact Or.inr h
          · exact Or.inl (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h))
        rw [← Finset.card_union_of_disjoint hdisj_f, hunion, Finset.card_univ, Fintype.card_fin]
      have hcompR :
          ((Finset.univ.filter (fun i : Fin D => Disjoint (E a) (BV i))).card : ℝ) +
          ((Finset.univ.filter (fun i : Fin D => (E a ∩ BV i).Nonempty)).card : ℝ) = (D : ℝ) := by
        exact_mod_cast hcomp
      rw [hD0_def]
      nlinarith [sq_nonneg β]
    · intro i v _
      simp only [st0, mul_zero, pow_zero, one_mul, add_zero]
      have hle : availDeg E Finset.univ st0.L_cur v i ≤ multiDeg H' v := by
        have h1 : availDeg E Finset.univ st0.L_cur v i ≤
            (Finset.univ.filter (fun a : Fin m => v ∈ E a)).card := by
          unfold availDeg
          exact Finset.card_le_card (fun a ha => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            exact ha.1)
        have h2 : (Finset.univ.filter (fun a : Fin m => v ∈ E a)).card = multiDeg Hne v := by
          rw [← hL_eq]; exact (multiDeg_eq_card_filter_get L v).symm
        have h3 : multiDeg Hne v = multiDeg H' v := by
          unfold multiDeg
          rw [hHne_def, Multiset.filter_filter]
          congr 1
          refine Multiset.filter_congr fun e _ => ⟨fun h => h.1, fun h => ⟨h, ⟨v, h⟩⟩⟩
        omega
      have hleR : (availDeg E Finset.univ st0.L_cur v i : ℝ) ≤ (multiDeg H' v : ℝ) := by
        exact_mod_cast hle
      have hdeg := abs_le.mp (hH'_deg v)
      rw [hD0_def]
      linarith
    · intro i v hv
      simp only [st0, mul_zero, pow_zero, one_mul, sub_zero]
      have hpart :
          availDeg E Finset.univ st0.L_cur v i +
          (Finset.univ.filter (fun a : Fin m => v ∈ E a ∧ (E a ∩ BV i).Nonempty)).card =
          (Finset.univ.filter (fun a : Fin m => v ∈ E a)).card := by
        unfold availDeg
        have hdisj_f : Disjoint
            (Finset.univ.filter (fun a : Fin m => v ∈ E a ∧ i ∈ st0.L_cur a))
            (Finset.univ.filter (fun a : Fin m => v ∈ E a ∧ (E a ∩ BV i).Nonempty)) := by
          rw [Finset.disjoint_left]
          intro a h1 h2
          have hd : Disjoint (E a) (BV i) := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2.2).2
          rcases (Finset.mem_filter.mp h2).2.2 with ⟨u, hu⟩
          exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2
        have hunion :
            (Finset.univ.filter (fun a : Fin m => v ∈ E a ∧ i ∈ st0.L_cur a)) ∪
            (Finset.univ.filter (fun a : Fin m => v ∈ E a ∧ (E a ∩ BV i).Nonempty)) =
            Finset.univ.filter (fun a : Fin m => v ∈ E a) := by
          ext a
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, st0]
          constructor
          · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
          · intro hv_a
            by_cases h : (E a ∩ BV i).Nonempty
            · exact Or.inr ⟨hv_a, h⟩
            · exact Or.inl ⟨hv_a, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h)⟩
        rw [← Finset.card_union_of_disjoint hdisj_f, hunion]
      have hbad_le : (Finset.univ.filter (fun a : Fin m => v ∈ E a ∧ (E a ∩ BV i).Nonempty)).card ≤
          (BV i).card := card_incident_intersecting_le E hE_lin v (BV i) hv
      have hdeg_eq : (Finset.univ.filter (fun a : Fin m => v ∈ E a)).card = multiDeg H' v := by
        have h2 : (Finset.univ.filter (fun a : Fin m => v ∈ E a)).card = multiDeg Hne v := by
          rw [← hL_eq]; exact (multiDeg_eq_card_filter_get L v).symm
        have h3 : multiDeg Hne v = multiDeg H' v := by
          unfold multiDeg
          rw [hHne_def, Multiset.filter_filter]
          congr 1
          refine Multiset.filter_congr fun e _ => ⟨fun h => h.1, fun h => ⟨h, ⟨v, h⟩⟩⟩
        omega
      have hpartR : (availDeg E Finset.univ st0.L_cur v i : ℝ) + ((BV i).card : ℝ) ≥
          (multiDeg H' v : ℝ) := by
        have : multiDeg H' v ≤ availDeg E Finset.univ st0.L_cur v i + (BV i).card := by omega
        exact_mod_cast this
      have hdeg := abs_le.mp (hH'_deg v)
      have hBV_le := hM_verts i
      rw [hD0_def]
      have hquad : (1 - 3 * β) * (1 + β) ≤ 1 - 2 * β := by
        linarith [sq_nonneg β, show (1 - 3 * β) * (1 + β) = 1 - 2 * β - 3 * β ^ 2 by ring]
      have h1 : (1 - 3 * β) * ((1 + β) * (D : ℝ)) ≤ (1 - 2 * β) * (D : ℝ) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hquad hD_pos_real.le
      linarith [h1, hpartR, hdeg.1, hBV_le, show (1 - 2 * β) * (D : ℝ) = (D : ℝ) - 2 * β * (D : ℝ) by ring]
    · intro i S _
      simp [st0]
    · intro i
      simp [st0]
    · intro w
      simp [st0]
    · intro w
      simp [st0]
  -- Run T rounds of the nibble!
  set α : ℝ := 100 * (r : ℝ) ^ 2 * η ^ 2 with hα_def
  have hα0 : 0 ≤ α := by positivity
  have hTα : (T : ℝ) * α ≤ κ / (200 * Lγ) := by
    calc (T : ℝ) * α = 100 * (r : ℝ) ^ 2 * ((T : ℝ) * η) * η := by rw [hα_def]; ring
      _ ≤ 100 * (r : ℝ) ^ 2 * Lγ * (κ / (20000 * (r : ℝ) ^ 2 * Lγ ^ 2)) := by
          have h1 : 100 * (r : ℝ) ^ 2 * ((T : ℝ) * η) ≤ 100 * (r : ℝ) ^ 2 * Lγ :=
            mul_le_mul_of_nonneg_left hTη_le (by positivity)
          exact mul_le_mul h1 hη_small hη_pos.le (by positivity)
      _ = κ / (200 * Lγ) := by
          field_simp [hr_pos.ne', hLγ_pos.ne']
          ring
  have hTα_20 : (T : ℝ) * α ≤ 1 / 20 := by
    have h1 : κ / (200 * Lγ) ≤ 1 / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [hκc, hLγ_gt1]
    exact le_trans hTα h1
  have hstep_inst : ∀ t < T, ∀ ε_t ζ_t : ℝ,
      0 ≤ ε_t → ε_t ≤ 1 / 20 → 0 ≤ ζ_t →
      ∀ st : NibbleState E BV, NibbleInv E BV FV r β η D0 t ε_t ζ_t st →
        ∃ st' : NibbleState E BV,
          NibbleInv E BV FV r β η D0 (t + 1) (ε_t + α)
            (ζ_t + 4 * β * η + 3 * ε_t * η + α) st' := by
    intro t htT ε_t ζ_t hε0 hε_le hζ0 st hst
    have hDt_lo : γ ^ r * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (1 - η) ^ (r * t) * D0 := by
      have h1η_pos : 0 < 1 - η := by rw [h1subη]; exact Real.rpow_pos_of_pos hγ0 _
      have h1η_le1 : 1 - η ≤ 1 := by linarith
      have hpow_le : (1 - η) ^ (r * T) ≤ (1 - η) ^ (r * t) :=
        pow_le_pow_of_le_one h1η_pos.le h1η_le1 (Nat.mul_le_mul_left r (Nat.le_of_lt htT))
      have hpow_eq : (1 - η) ^ (r * T) = γ ^ r := by
        rw [mul_comm, pow_mul, hpowT]
      rw [hpow_eq] at hpow_le
      calc γ ^ r * (n : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (1 - η) ^ (r * t) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hn_pos.le _)
        _ ≤ (1 - η) ^ (r * t) * D0 :=
            mul_le_mul_of_nonneg_left (le_trans hD_lo hD0_lo) (pow_nonneg h1η_pos.le _)
    have hdeg_D0 : ∀ w : V, ((Finset.univ.filter (fun a : Fin m => w ∈ E a)).card : ℝ) ≤ D0 := by
      intro w
      have h1 : (Finset.univ.filter (fun a : Fin m => w ∈ E a)).card = multiDeg Hne w := by
        rw [← hL_eq]; exact (multiDeg_eq_card_filter_get L w).symm
      have h2 : multiDeg Hne w = multiDeg H' w := by
        unfold multiDeg
        rw [hHne_def, Multiset.filter_filter]
        congr 1
        refine Multiset.filter_congr fun e _ => ⟨fun h => h.1, fun h => ⟨h, ⟨w, h⟩⟩⟩
      have h3 : ((Finset.univ.filter (fun a : Fin m => w ∈ E a)).card : ℝ) = (multiDeg H' w : ℝ) := by
        exact_mod_cast (h1.trans h2)
      rw [h3, hD0_def]
      linarith [(abs_le.mp (hH'_deg w)).2]
    exact hn0_spec n hn_n0 hcardV hD_hi hD_ge1 E hE_lin hE_card BV FV hFV β D0 hβ0' hβ_40
      hD0_lo hD0_hi hdeg_D0 t ε_t ζ_t hε0 hε_le hζ0 hDt_lo st hst
  rcases run_nibble_rounds hstep_inst hα0 hβ0'.le hη_pos.le (by positivity) hTα_20 st0 h0 T (le_refl T) with
    ⟨stT, hstT⟩
  -- Construct final matchings N i = M i ∪ (stT.M_cur i).image E
  let N : Fin D → Finset (Finset V) := fun i => M i ∪ (stT.M_cur i).image E
  have himg : ∀ i, IsMatching ((stT.M_cur i).image E) ∧
      ((stT.M_cur i).image E).val = (stT.M_cur i).val.map E ∧
      vertsOf ((stT.M_cur i).image E) = idxVerts E (stT.M_cur i) := fun i =>
    idxMatching_image E hE_lin.1 (stT.M_cur i) (stT.hMatch i)
  have hdisj_Mi : ∀ i, Disjoint (M i) ((stT.M_cur i).image E) := by
    intro i
    rw [Finset.disjoint_left]
    intro e heM heImg
    rcases Finset.mem_image.mp heImg with ⟨a, ha, rfl⟩
    have hdisjV : Disjoint (E a) (vertsOf (M i)) := stT.hDisjBV i a ha
    rcases hE_lin.1 a with ⟨v, hv⟩
    have hvM : v ∈ vertsOf (M i) := Finset.mem_biUnion.mpr ⟨E a, heM, hv⟩
    exact Finset.disjoint_left.mp hdisjV hv hvM
  have hN_sdiff : ∀ i, N i \ M i = (stT.M_cur i).image E := fun i =>
    Finset.union_sdiff_cancel_left (hdisj_Mi i)
  have hsum_new_le_Hne : (∑ i : Fin D, (N i \ M i).val) ≤ Hne := by
    have heq : (∑ i : Fin D, (N i \ M i).val) = ∑ i : Fin D, (stT.M_cur i).val.map E := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hN_sdiff i, (himg i).2.1]
    rw [heq, ← hL_eq, ← univ_val_map_get L]
    exact sum_map_le_univ_map E stT.M_cur stT.hDisjM
  have hN_match : ∀ i, IsMatching (N i) := by
    intro i e he f hf hef
    rcases Finset.mem_union.mp he with heM | heNew <;>
      rcases Finset.mem_union.mp hf with hfM | hfNew
    · exact hM_match i e heM f hfM hef
    · rcases Finset.mem_image.mp hfNew with ⟨b, hb, rfl⟩
      have hdisjV : Disjoint (E b) (vertsOf (M i)) := stT.hDisjBV i b hb
      rw [Finset.disjoint_left]
      intro v hve hvb
      exact Finset.disjoint_left.mp hdisjV hvb (Finset.mem_biUnion.mpr ⟨e, heM, hve⟩)
    · rcases Finset.mem_image.mp heNew with ⟨a, ha, rfl⟩
      have hdisjV : Disjoint (E a) (vertsOf (M i)) := stT.hDisjBV i a ha
      rw [Finset.disjoint_left]
      intro v hva hvf
      exact Finset.disjoint_left.mp hdisjV hva (Finset.mem_biUnion.mpr ⟨f, hfM, hvf⟩)
    · exact (himg i).1 e heNew f hfNew hef
  have hN_sum_le_H : (∑ i : Fin D, (N i).val) ≤ H := by
    have hsplit : ∀ i : Fin D, (N i).val = (M i).val + (N i \ M i).val := fun i => by
      rw [hN_sdiff i]
      exact finset_union_val_of_disjoint (hdisj_Mi i)
    have hsum : (∑ i : Fin D, (N i).val) =
        (∑ i : Fin D, (M i).val) + (∑ i : Fin D, (N i \ M i).val) := by
      simp_rw [hsplit]
      exact Finset.sum_add_distrib
    rw [hsum]
    exact le_trans (add_le_add_left (le_trans hsum_new_le_Hne hHne_le_H') _) hMH_le
  -- Bound cumulative ε_T and ζ_T
  set εT : ℝ := (T : ℝ) * α
  set ζT : ℝ := (T : ℝ) * (4 * β * η + 3 * εT * η + α)
  have hεT_le : εT ≤ κ / 200 := by
    have : κ / (200 * Lγ) ≤ κ / 200 :=
      div_le_div_of_nonneg_left hκ0.le (by norm_num) (by linarith)
    exact le_trans hTα this
  have hζT_le : ζT ≤ κ / 8 := by
    have h1 : (T : ℝ) * (4 * β * η) = 4 * β * ((T : ℝ) * η) := by ring
    have h2 : 4 * β * ((T : ℝ) * η) ≤ 4 * (κ / (40 * Lγ)) * Lγ := by
      exact mul_le_mul (by linarith) hTη_le (by positivity) (by positivity)
    have h2' : 4 * (κ / (40 * Lγ)) * Lγ = κ / 10 := by
      field_simp [hLγ_pos.ne']; ring
    have h3 : (T : ℝ) * (3 * εT * η) = 3 * εT * ((T : ℝ) * η) := by ring
    have h4 : 3 * εT * ((T : ℝ) * η) ≤ 3 * (κ / (200 * Lγ)) * Lγ := by
      exact mul_le_mul (by linarith [hTα]) hTη_le (by positivity) (by positivity)
    have h4' : 3 * (κ / (200 * Lγ)) * Lγ = 3 * κ / 200 := by
      field_simp [hLγ_pos.ne']; ring
    have h5 : (T : ℝ) * α ≤ κ / 200 := hεT_le
    dsimp only [ζT]
    have hexpand : (T : ℝ) * (4 * β * η + 3 * εT * η + α) =
        (T : ℝ) * (4 * β * η) + (T : ℝ) * (3 * εT * η) + (T : ℝ) * α := by ring
    linarith
  refine ⟨N, ⟨hN_match, hN_sum_le_H⟩, fun i => Finset.subset_union_left,
    le_trans hsum_new_le_Hne hHne_le_H', ?_, ?_⟩
  · -- Pseudorandomness of N i
    intro i S hS
    have hVN : vertsOf (N i) = BV i ∪ idxVerts E (stT.M_cur i) := by
      ext v
      simp only [N, vertsOf, Finset.mem_biUnion, Finset.mem_union, BV, idxVerts, Finset.mem_image]
      constructor
      · rintro ⟨e, heM | ⟨a, ha, rfl⟩, hve⟩
        · exact Or.inl ⟨e, heM, hve⟩
        · exact Or.inr ⟨a, ha, hve⟩
      · rintro (⟨e, heM, hve⟩ | ⟨a, ha, hve⟩)
        · exact ⟨e, Or.inl heM, hve⟩
        · exact ⟨E a, Or.inr ⟨a, ha, rfl⟩, hve⟩
    have hsub_VN : vertsOf (N i) ⊆ stT.U_cur i := by
      rw [hVN]; exact stT.hCoverU i
    have hsdiff_sub : S \ stT.U_cur i ⊆ S \ vertsOf (N i) :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl S) hsub_VN
    have hsdiff_diff : (S \ vertsOf (N i)) \ (S \ stT.U_cur i) ⊆
        stT.U_cur i \ (BV i ∪ idxVerts E (stT.M_cur i)) := by
      intro v hv
      simp only [Finset.mem_sdiff] at hv ⊢
      have hvU : v ∈ stT.U_cur i := by
        by_contra hnu; exact hv.2 ⟨hv.1.1, hnu⟩
      exact ⟨hvU, by rw [← hVN]; exact hv.1.2⟩
    have hcard_diff_le : ((S \ vertsOf (N i)).card : ℝ) - ((S \ stT.U_cur i).card : ℝ) ≤
        ζT * (n : ℝ) := by
      have h1 : (S \ vertsOf (N i)).card - (S \ stT.U_cur i).card =
          ((S \ vertsOf (N i)) \ (S \ stT.U_cur i)).card :=
        (Finset.card_sdiff hsdiff_sub).symm
      have h2 : ((S \ vertsOf (N i)) \ (S \ stT.U_cur i)).card ≤
          (stT.U_cur i \ (BV i ∪ idxVerts E (stT.M_cur i))).card :=
        Finset.card_le_card hsdiff_diff
      have h3 : (S \ stT.U_cur i).card ≤ (S \ vertsOf (N i)).card :=
        Finset.card_le_card hsdiff_sub
      have h4 : ((S \ vertsOf (N i)).card : ℝ) - ((S \ stT.U_cur i).card : ℝ) ≤
          ((stT.U_cur i \ (BV i ∪ idxVerts E (stT.M_cur i))).card : ℝ) := by
        have : (S \ vertsOf (N i)).card ≤ (S \ stT.U_cur i).card +
            (stT.U_cur i \ (BV i ∪ idxVerts E (stT.M_cur i))).card := by omega
        have hcast : ((S \ vertsOf (N i)).card : ℝ) ≤ ((S \ stT.U_cur i).card : ℝ) +
            ((stT.U_cur i \ (BV i ∪ idxVerts E (stT.M_cur i))).card : ℝ) := by exact_mod_cast this
        linarith
      have hdum := hstT.dum_ub i
      rw [hcardV] at hdum
      linarith
    have hcard_diff_ge : (0 : ℝ) ≤ ((S \ vertsOf (N i)).card : ℝ) - ((S \ stT.U_cur i).card : ℝ) := by
      have : (S \ stT.U_cur i).card ≤ (S \ vertsOf (N i)).card := Finset.card_le_card hsdiff_sub
      have : ((S \ stT.U_cur i).card : ℝ) ≤ ((S \ vertsOf (N i)).card : ℝ) := by exact_mod_cast this
      linarith
    -- Compare (S \ BV i).card with S.card
    have hS_BV_le : ((S \ BV i).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset)
    have hS_BV_ge : (S.card : ℝ) - ((BV i).card : ℝ) ≤ ((S \ BV i).card : ℝ) := by
      have h1 : S.card ≤ (S \ BV i).card + (BV i).card := by
        have hsub : S ⊆ (S \ BV i) ∪ BV i := by
          intro v hv; by_cases h : v ∈ BV i
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h1R : (S.card : ℝ) ≤ ((S \ BV i).card : ℝ) + ((BV i).card : ℝ) := by exact_mod_cast h1
      linarith
    have hBV_n : ((BV i).card : ℝ) ≤ β * (n : ℝ) := by
      have h1 := hM_verts i
      exact le_trans h1 (mul_le_mul_of_nonneg_left hD_hi hβ0'.le)
    have hpseudo := hstT.pseudo i S hS
    rw [hpowT, hcardV] at hpseudo
    rw [hcardV, abs_le]
    have hpseudo' := abs_le.mp hpseudo
    have hβ_le_κ : β ≤ κ / 40 := by
      have : κ / (40 * Lγ) ≤ κ / 40 :=
        div_le_div_of_nonneg_left hκ0.le (by norm_num) (by linarith)
      exact le_trans hβ_κ this
    have hγBV : γ * ((BV i).card : ℝ) ≤ (κ / 40) * (n : ℝ) := by
      calc γ * ((BV i).card : ℝ) ≤ 1 * (β * (n : ℝ)) :=
            mul_le_mul (by linarith) hBV_n (Nat.cast_nonneg _) zero_le_one
        _ = β * (n : ℝ) := one_mul _
        _ ≤ (κ / 40) * (n : ℝ) := mul_le_mul_of_nonneg_right hβ_le_κ hn_pos.le
    have hεn : εT * (n : ℝ) ≤ (κ / 200) * (n : ℝ) := mul_le_mul_of_nonneg_right hεT_le hn_pos.le
    have hζn : ζT * (n : ℝ) ≤ (κ / 8) * (n : ℝ) := mul_le_mul_of_nonneg_right hζT_le hn_pos.le
    have hγS_lo : γ * (S.card : ℝ) - γ * ((BV i).card : ℝ) ≤ γ * ((S \ BV i).card : ℝ) := by
      have := mul_le_mul_of_nonneg_left hS_BV_ge hγ0.le
      linarith
    have hγS_hi : γ * ((S \ BV i).card : ℝ) ≤ γ * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hS_BV_le hγ0.le
    constructor
    · linarith [hpseudo'.1, hcard_diff_ge, hγS_lo, hγBV, hεn, mul_pos hκ0 hn_pos]
    · linarith [hpseudo'.2, hcard_diff_le, hγS_hi, hεn, hζn, mul_pos hκ0 hn_pos]
  · -- Leftover degree bound for w : V
    intro w
    rw [multiDeg_sub_eq_filter_nonempty H' (∑ i : Fin D, (N i \ M i).val) (hHne_def ▸ hsum_new_le_Hne) w, ← hHne_def]
    -- Every edge of Hne - ∑ (N i \ M i) lies in H_cur ∪ PhKill
    have hdeg_le : multiDeg (Hne - ∑ i : Fin D, (N i \ M i).val) w ≤
        (stT.H_cur.filter (fun a => w ∈ E a)).card +
        (stT.PhKill.filter (fun a => w ∈ E a)).card := by
      have hsum_eq : (∑ i : Fin D, (N i \ M i).val) =
          (Finset.univ.biUnion stT.M_cur).val.map E := by
        have h1 : (∑ i : Fin D, (N i \ M i).val) = ∑ i : Fin D, (stT.M_cur i).val.map E := by
          refine Finset.sum_congr rfl fun i _ => by rw [hN_sdiff i, (himg i).2.1]
        rw [h1]
        have h2 : ∀ s : Finset (Fin D),
            (∑ i ∈ s, (stT.M_cur i).val.map E) = (s.biUnion stT.M_cur).val.map E := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.biUnion_insert, ih]
            have hda : Disjoint (stT.M_cur a) (s.biUnion stT.M_cur) := by
              rw [Finset.disjoint_biUnion_right]
              intro b hb
              exact stT.hDisjM a b (fun h => ha (h ▸ hb))
            rw [finset_union_val_of_disjoint hda, Multiset.map_add]
        exact h2 Finset.univ
      have hHne_eq : Hne = (Finset.univ : Finset (Fin m)).val.map E := by
        rw [← hL_eq, ← univ_val_map_get L]
      have hpart_univ : (Finset.univ : Finset (Fin m)) =
          (stT.H_cur ∪ stT.PhKill) ∪ (Finset.univ.biUnion stT.M_cur) := by
        ext a
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff]
        rcases stT.hPartH a with h | h | ⟨i, hi⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨i, hi⟩
      have hdisj_union : Disjoint (stT.H_cur ∪ stT.PhKill) (Finset.univ.biUnion stT.M_cur) := by
        rw [Finset.disjoint_biUnion_right]
        intro i _
        exact Finset.disjoint_union_left.mpr ⟨stT.hDisjHM i, stT.hDisjPhM i⟩
      have hsub_eq : Hne - ∑ i : Fin D, (N i \ M i).val =
          (stT.H_cur ∪ stT.PhKill).val.map E := by
        rw [hHne_eq, hsum_eq, hpart_univ, finset_union_val_of_disjoint hdisj_union,
          Multiset.map_add, add_tsub_cancel_right]
      rw [hsub_eq]
      unfold multiDeg
      rw [Multiset.filter_map, Multiset.card_map]
      have hcard_eq : (Multiset.filter ((fun e => w ∈ e) ∘ E) (stT.H_cur ∪ stT.PhKill).val).card =
          ((stT.H_cur ∪ stT.PhKill).filter (fun a => w ∈ E a)).card := rfl
      rw [hcard_eq, Finset.filter_union]
      exact Finset.card_union_le _ _
    have hdeg_leR : (multiDeg (Hne - ∑ i : Fin D, (N i \ M i).val) w : ℝ) ≤
        ((stT.H_cur.filter (fun a => w ∈ E a)).card : ℝ) +
        ((stT.PhKill.filter (fun a => w ∈ E a)).card : ℝ) := by
      exact_mod_cast hdeg_le
    have hrem := hstT.rem_deg_ub w
    have hph := hstT.ph_deg_ub w
    rw [hpowT] at hrem
    have htot_eq : (Finset.univ.filter (fun a : Fin m => w ∈ E a)).card = multiDeg H' w := by
      have h1 : (Finset.univ.filter (fun a : Fin m => w ∈ E a)).card = multiDeg Hne w := by
        rw [← hL_eq]; exact (multiDeg_eq_card_filter_get L w).symm
      have h2 : multiDeg Hne w = multiDeg H' w := by
        unfold multiDeg
        rw [hHne_def, Multiset.filter_filter]
        congr 1
        refine Multiset.filter_congr fun e _ => ⟨fun h => h.1, fun h => ⟨h, ⟨w, h⟩⟩⟩
      omega
    rw [htot_eq] at hrem
    have hD0_max : D0 ≤ 2 * max (multiDeg H' w : ℝ) (D : ℝ) := by
      have hle := le_max_right (multiDeg H' w : ℝ) (D : ℝ)
      linarith
    have hsum_err : (εT + ζT) * D0 ≤ κ * max (multiDeg H' w : ℝ) (D : ℝ) := by
      have hmax0 : 0 ≤ max (multiDeg H' w : ℝ) (D : ℝ) := le_trans (Nat.cast_nonneg D) (le_max_right _ _)
      have hεζ : εT + ζT ≤ κ / 2 := by linarith [hεT_le, hζT_le]
      calc (εT + ζT) * D0
          ≤ (κ / 2) * (2 * max (multiDeg H' w : ℝ) (D : ℝ)) :=
            mul_le_mul hεζ hD0_max (by linarith [hD_pos_real, hD0_lo]) (by linarith)
        _ = κ * max (multiDeg H' w : ℝ) (D : ℝ) := by ring
    linarith

end ErdosFaberLovasz.Impl.Ext11.Sec8.Lemma82.Nibble.Iter
