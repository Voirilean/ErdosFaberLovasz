import Mathlib
import ErdosFaberLovasz.Specs.Thm61Tools
import ErdosFaberLovasz.Specs.Thm61Fixed

/-!
# Proposition 6.9: Greedy list colouring along an edge ordering (from corrected Proposition 6.8)

We prove `ErdosFaberLovasz.Specs.Thm61Fixed.Prop69Fixed`, i.e.
`ErdosFaberLovasz.Specs.Thm61Tools.Prop69Statement` assuming
`ErdosFaberLovasz.Specs.Thm61Fixed.Prop68Fixed`.

Given `0 < α1, α2 < 1`, we partition `H` into:
- `H_big = {e ∈ H | (α2 / 2) * n < |e|}`, which has size at most `8 / α2^2` by
  double counting ordered pairs of distinct vertices in the linear hypergraph `H`;
- `H_small = H \ H_big`, where every edge has size at most `(α2 / 2) * n`.

We first greedily assign pairwise distinct colours from `lists e` to all `e ∈ H_big`,
using a set `C_big` of at most `8 / α2^2 < (α1 / 2) * n` colours. We then colour
`H_small` greedily along the strict linear order `rho` while avoiding:
1. colours already used on `rho`-predecessor neighbours (at most `dPre H rho e`),
2. colours in `C_big` (at most `8 / α2^2 < (α1 / 2) * n`), and
3. colours whose current colour class covers at least `(α2 / 2) * n` vertices
   (at most `n / ((α2 / 2) * (r - 1)) ≤ (α1 / 2) * n` by the corrected Proposition 6.8,
   since `|V| = n ≥ n0 ≥ 4 > 0`).

Every colour in `C_big` is used on exactly one edge, and every other colour class
covers at most `(α2 / 2) * n + (α2 / 2) * n = α2 * n` vertices, giving an
`α2`-bounded proper list edge-colouring of `H`.
-/

namespace ErdosFaberLovasz.Impl.Thm61Fixed.Prop69

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Thm61Fixed
open scoped BigOperators

section Helpers

variable {V : Type} [DecidableEq V]

/-- Every nonempty subset `S ⊆ H` has a `rho`-maximal element when `rho` is a strict
linear order on `H`. -/
private lemma exists_rho_max {H S : Finset (Finset V)} {rho : Finset V → Finset V → Prop}
    (hord : IsLinearOrderOn H rho) (hSH : S ⊆ H) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ g ∈ S, g ≠ m → rho g m := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a T ha ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨m, hmT, hmax⟩ := ih (Finset.Subset.trans (Finset.subset_insert a T) hSH) hT
      have haH : a ∈ H := hSH (Finset.mem_insert_self a T)
      have hmH : m ∈ H := hSH (Finset.mem_insert_of_mem hmT)
      have ham : a ≠ m := fun h => ha (h ▸ hmT)
      rcases hord.2.2 a haH m hmH ham with h_am | h_ma
      · refine ⟨m, Finset.mem_insert_of_mem hmT, fun g hg hgm => ?_⟩
        rcases Finset.mem_insert.mp hg with rfl | hgT
        · exact h_am
        · exact hmax g hgT hgm
      · refine ⟨a, Finset.mem_insert_self a T, fun g hg hga => ?_⟩
        rcases Finset.mem_insert.mp hg with rfl | hgT
        · exact (hga rfl).elim
        · by_cases hgm : g = m
          · exact hgm ▸ h_ma
          · exact hord.2.1 g (hSH (Finset.mem_insert_of_mem hgT)) m hmH a haH
              (hmax g hgT hgm) h_ma
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      refine ⟨a, Finset.mem_singleton_self a, fun g hg hga => ?_⟩
      exact (hga (Finset.mem_singleton.mp hg)).elim

/-- Double counting ordered pairs of distinct vertices in a linear hypergraph:
`∑ e ∈ T, e.card * (e.card - 1) ≤ n * (n - 1)`. -/
private lemma sum_offDiag_le [Fintype V] {H T : Finset (Finset V)}
    (hH : IsLinearHypergraph H) (hTH : T ⊆ H) :
    ∑ e ∈ T, e.card * (e.card - 1) ≤ Fintype.card V * (Fintype.card V - 1) := by
  have hdisj : (T : Set (Finset V)).PairwiseDisjoint (fun e => e.offDiag) := by
    intro e he f hf hef
    change Disjoint e.offDiag f.offDiag
    rw [Finset.disjoint_left]
    intro p hpe hpf
    rw [Finset.mem_offDiag] at hpe hpf
    have hsub : ({p.1, p.2} : Finset V) ⊆ e ∩ f := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_inter]
      rcases hx with rfl | rfl
      · exact ⟨hpe.1, hpf.1⟩
      · exact ⟨hpe.2.1, hpf.2.1⟩
    have hcard : 2 ≤ (e ∩ f).card := by
      calc 2 = ({p.1, p.2} : Finset V).card := (Finset.card_pair hpe.2.2).symm
        _ ≤ (e ∩ f).card := Finset.card_le_card hsub
    have hlin := hH (hTH he) (hTH hf) hef
    omega
  have hsub_univ : T.biUnion (fun e => e.offDiag) ⊆ (Finset.univ : Finset V).offDiag := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨e, _, hpe⟩
    rw [Finset.mem_offDiag] at hpe ⊢
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, hpe.2.2⟩
  have h1 : ∑ e ∈ T, e.offDiag.card ≤ (Finset.univ : Finset V).offDiag.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub_univ
  have hcard_off : ∀ s : Finset V, s.offDiag.card = s.card * (s.card - 1) := by
    intro s
    rw [Finset.offDiag_card]
    cases h : s.card with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  simpa [hcard_off] using h1

/-- Upper bound on the number of edges of size strictly greater than `(α2 / 2) * n`
in a linear hypergraph on `n` vertices. -/
private lemma card_big_le [Fintype V] {H T : Finset (Finset V)} {n : ℕ} {α2 : ℝ}
    (hcardV : Fintype.card V = n) (hH : IsLinearHypergraph H) (hTH : T ⊆ H)
    (hα2 : 0 < α2) (hn_big : 4 / α2 ≤ (n : ℝ))
    (hTbig : ∀ e ∈ T, (α2 / 2) * (n : ℝ) < (e.card : ℝ)) :
    (T.card : ℝ) ≤ 8 / α2 ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) < 4 / α2 := by positivity
    linarith
  have hterm : ∀ e ∈ T, (α2 ^ 2 / 8) * (n : ℝ) ^ 2 ≤ ((e.card * (e.card - 1) : ℕ) : ℝ) := by
    intro e he
    have he_gt : (α2 / 2) * (n : ℝ) < (e.card : ℝ) := hTbig e he
    have h2le : (2 : ℝ) ≤ (α2 / 2) * (n : ℝ) := by
      have hmul := (div_le_iff₀ hα2).mp hn_big
      linarith
    have he_ge2 : 2 ≤ e.card := by
      have : (2 : ℝ) < (e.card : ℝ) := lt_of_le_of_lt h2le he_gt
      exact_mod_cast le_of_lt this
    have he_sub : ((e.card - 1 : ℕ) : ℝ) = (e.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have h_half : (α2 / 4) * (n : ℝ) ≤ (e.card : ℝ) - 1 := by linarith
    have h1 : (0 : ℝ) ≤ (α2 / 2) * (n : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (α2 / 4) * (n : ℝ) := by positivity
    rw [Nat.cast_mul, he_sub]
    calc (α2 ^ 2 / 8) * (n : ℝ) ^ 2
        = ((α2 / 2) * (n : ℝ)) * ((α2 / 4) * (n : ℝ)) := by ring
      _ ≤ (e.card : ℝ) * ((e.card : ℝ) - 1) := by
          exact mul_le_mul (le_of_lt he_gt) h_half h2 (by linarith)
  have hsum_ge : (T.card : ℝ) * ((α2 ^ 2 / 8) * (n : ℝ) ^ 2) ≤
      (∑ e ∈ T, ((e.card * (e.card - 1) : ℕ) : ℝ)) := by
    calc (T.card : ℝ) * ((α2 ^ 2 / 8) * (n : ℝ) ^ 2)
        = ∑ _e ∈ T, ((α2 ^ 2 / 8) * (n : ℝ) ^ 2) := by simp
      _ ≤ ∑ e ∈ T, ((e.card * (e.card - 1) : ℕ) : ℝ) := Finset.sum_le_sum hterm
  have hsum_le : (∑ e ∈ T, ((e.card * (e.card - 1) : ℕ) : ℝ)) ≤ (n : ℝ) ^ 2 := by
    have hnat := sum_offDiag_le hH hTH
    rw [hcardV] at hnat
    have hreal : (∑ e ∈ T, ((e.card * (e.card - 1) : ℕ) : ℝ)) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hnn : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have hnn_r : ((n * (n - 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : ((n * (n - 1) : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hnn
      simpa [sq] using this
    exact le_trans hreal hnn_r
  have hcomb : (T.card : ℝ) * ((α2 ^ 2 / 8) * (n : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 :=
    le_trans hsum_ge hsum_le
  have hpos_factor : 0 < (α2 ^ 2 / 8) * (n : ℝ) ^ 2 := by positivity
  have hdiv : (T.card : ℝ) ≤ (n : ℝ) ^ 2 / ((α2 ^ 2 / 8) * (n : ℝ) ^ 2) :=
    (le_div_iff₀ hpos_factor).mpr hcomb
  have hsimp : (n : ℝ) ^ 2 / ((α2 ^ 2 / 8) * (n : ℝ) ^ 2) = 8 / α2 ^ 2 := by
    have hn2 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hn_pos)
    have ha2 : α2 ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hα2)
    field_simp
    ring
  rwa [hsimp] at hdiv

/-- Greedily assign pairwise distinct colours from `lists` to all edges in a finite
subset `T ⊆ H` whenever every list has size at least `T.card`. -/
private lemma exists_inj_list_colouring {H T : Finset (Finset V)} (hTH : T ⊆ H)
    (lists : {e // e ∈ H} → Finset ℕ)
    (hlists : ∀ e : {e // e ∈ T}, T.card ≤ (lists ⟨e.1, hTH e.2⟩).card) :
    ∃ φ : {e // e ∈ T} → ℕ,
      Function.Injective φ ∧ ∀ e : {e // e ∈ T}, φ e ∈ lists ⟨e.1, hTH e.2⟩ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun e => (Finset.not_mem_empty e.1 e.2).elim, ?_, ?_⟩
    · intro e; exact (Finset.not_mem_empty e.1 e.2).elim
    · intro e; exact (Finset.not_mem_empty e.1 e.2).elim
  | @insert a S ha ih =>
    have hSH : S ⊆ H := Finset.Subset.trans (Finset.subset_insert a S) hTH
    have hlistsS : ∀ e : {e // e ∈ S}, S.card ≤ (lists ⟨e.1, hSH e.2⟩).card := by
      intro e
      have h1 := hlists ⟨e.1, Finset.mem_insert_of_mem e.2⟩
      have h2 : S.card ≤ (insert a S).card := Finset.card_le_card (Finset.subset_insert a S)
      exact le_trans h2 h1
    obtain ⟨φS, hφS_inj, hφS_mem⟩ := ih hSH hlistsS
    let used : Finset ℕ := S.attach.image φS
    have hused_le : used.card ≤ S.card := by
      calc used.card ≤ S.attach.card := Finset.card_image_le
        _ = S.card := Finset.card_attach
    have ha_card : S.card < (lists ⟨a, hTH (Finset.mem_insert_self a S)⟩).card := by
      have h1 := hlists ⟨a, Finset.mem_insert_self a S⟩
      dsimp only at h1
      rw [Finset.card_insert_of_not_mem ha] at h1
      omega
    have hdiff_ne : (lists ⟨a, hTH (Finset.mem_insert_self a S)⟩ \ used).Nonempty := by
      apply Finset.card_pos.mp
      have hsub : (lists ⟨a, hTH (Finset.mem_insert_self a S)⟩).card - used.card ≤
          (lists ⟨a, hTH (Finset.mem_insert_self a S)⟩ \ used).card :=
        Finset.le_card_sdiff used _
      omega
    obtain ⟨c, hc⟩ := hdiff_ne
    rw [Finset.mem_sdiff] at hc
    let φ : {e // e ∈ insert a S} → ℕ := fun e =>
      if h : e.1 = a then c else φS ⟨e.1, (Finset.mem_insert.mp e.2).resolve_left h⟩
    refine ⟨φ, ?_, ?_⟩
    · intro x y hxy
      by_cases hx : x.1 = a <;> by_cases hy : y.1 = a
      · exact Subtype.ext (hx.trans hy.symm)
      · simp only [φ, hx, hy, ↓reduceDIte] at hxy
        have hmem : φS ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left hy⟩ ∈ used :=
          Finset.mem_image_of_mem φS (Finset.mem_attach _ _)
        exact (hc.2 (hxy ▸ hmem)).elim
      · simp only [φ, hx, hy, ↓reduceDIte] at hxy
        have hmem : φS ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩ ∈ used :=
          Finset.mem_image_of_mem φS (Finset.mem_attach _ _)
        exact (hc.2 (hxy.symm ▸ hmem)).elim
      · simp only [φ, hx, hy, ↓reduceDIte] at hxy
        exact Subtype.ext (Subtype.mk.inj (hφS_inj hxy))
    · intro e
      by_cases he : e.1 = a
      · simp only [φ, he, ↓reduceDIte]
        exact hc.1
      · simp only [φ, he, ↓reduceDIte]
        exact hφS_mem ⟨e.1, (Finset.mem_insert.mp e.2).resolve_left he⟩

/-- Bound on the number of large colour classes in any proper colouring of a subset `S ⊆ H`,
derived directly from the first part of `Prop68Fixed`. -/
private lemma card_large_classes_le [Fintype V]
    (h68 : Prop68Fixed) {H S : Finset (Finset V)} {n r : ℕ} {α : ℝ}
    (hcardV : Fintype.card V = n) (hcardPos : 0 < Fintype.card V)
    (hH : IsLinearHypergraph H) (hSH : S ⊆ H)
    (hα : 0 < α) (hr2 : 2 ≤ r) (hr_edge : ∀ e ∈ H, r ≤ e.card)
    (φ : {e // e ∈ S} → ℕ) (hprop : IsProperColouringGen S φ) :
    let L : Finset ℕ := (S.attach.image φ).filter
      (fun c => α * (n : ℝ) ≤ ((coverGen S φ c).card : ℝ))
    (L.card : ℝ) ≤ (n : ℝ) / (α * ((r - 1 : ℕ) : ℝ)) := by
  classical
  intro L
  have h1 := (h68 α hα hcardPos H hH (r - 1) (by omega) (fun e he => by
    have := hr_edge e he; omega)).1
  let eL : Fin L.card ≃ L := (Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm
  let M : Fin L.card → Finset (Finset V) := fun i =>
    (S.attach.filter (fun x => φ x = (eL i).1)).image Subtype.val
  have hM_sub : ∀ i, M i ⊆ H := by
    intro i e he
    rw [Finset.mem_image] at he
    rcases he with ⟨x, _, rfl⟩
    exact hSH x.2
  have hM_match : ∀ i, IsMatching (M i) := by
    intro i e he f hf hef
    rw [Finset.mem_image] at he hf
    rcases he with ⟨x, hx, rfl⟩
    rcases hf with ⟨y, hy, rfl⟩
    rw [Finset.mem_filter] at hx hy
    by_contra hne
    have hxy : x ≠ y := fun h => hef (congrArg Subtype.val h)
    exact hprop x y hxy hne (hx.2.trans hy.2.symm)
  have hM_disj : ∀ i j : Fin L.card, i ≠ j → Disjoint (M i) (M j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e hei hej
    rw [Finset.mem_image] at hei hej
    rcases hei with ⟨x, hx, rfl⟩
    rcases hej with ⟨y, hy, hyx⟩
    rw [Finset.mem_filter] at hx hy
    have hxy : x = y := Subtype.ext hyx.symm
    have hcol : (eL i).1 = (eL j).1 := hx.2.symm.trans (by rw [hxy]; exact hy.2)
    exact hij (eL.injective (Subtype.ext hcol))
  have hM_cover : ∀ i, α * (Fintype.card V : ℝ) ≤ (((M i).biUnion id).card : ℝ) := by
    intro i
    have hbi : (M i).biUnion id = coverGen S φ (eL i).1 := by
      ext v
      simp only [M, coverGen, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_attach, true_and, Finset.mem_univ, id_eq]
      constructor
      · rintro ⟨e, ⟨x, hx, rfl⟩, hv⟩
        exact ⟨x, hx, hv⟩
      · rintro ⟨x, hx, hv⟩
        exact ⟨x.1, ⟨x, hx, rfl⟩, hv⟩
    rw [hbi, hcardV]
    exact (Finset.mem_filter.mp (eL i).2).2
  have hbound := h1 L.card M hM_sub hM_match hM_disj hM_cover
  rwa [hcardV] at hbound

/-- Greedy list colouring of any subset `S ⊆ H_small` along `rho`, avoiding `C_big`
and keeping every colour class cover of size at most `α2 * n`. -/
private lemma colour_small_aux [Fintype V]
    (h68 : Prop68Fixed) {H H_small : Finset (Finset V)} {n r : ℕ} {α1 α2 : ℝ}
    {rho : Finset V → Finset V → Prop} {lists : {e // e ∈ H} → Finset ℕ} {C_big : Finset ℕ}
    (hcardV : Fintype.card V = n) (hcardPos : 0 < Fintype.card V)
    (hH : IsLinearHypergraph H)
    (hHsmall_sub : H_small ⊆ H) (hord : IsLinearOrderOn H rho)
    (_hα1 : 0 < α1) (hα2 : 0 < α2) (hr2 : 2 ≤ r)
    (hr_edge : ∀ e ∈ H, r ≤ e.card)
    (hsmall_size : ∀ e ∈ H_small, (e.card : ℝ) ≤ (α2 / 2) * (n : ℝ))
    (hlists : ∀ e : {e // e ∈ H}, (dPre H rho e.1 : ℝ) + α1 * (n : ℝ) ≤ ((lists e).card : ℝ))
    (hCbig_lt : (C_big.card : ℝ) < (α1 / 2) * (n : ℝ))
    (hL_bound : (n : ℝ) / ((α2 / 2) * ((r - 1 : ℕ) : ℝ)) ≤ (α1 / 2) * (n : ℝ)) :
    ∀ k : ℕ, ∀ S : Finset (Finset V), ∀ hS : S ⊆ H_small, S.card = k →
      ∃ φ : {e // e ∈ S} → ℕ,
        IsProperColouringGen S φ ∧
        (∀ e : {e // e ∈ S}, φ e ∈ lists ⟨e.1, hHsmall_sub (hS e.2)⟩) ∧
        (∀ e : {e // e ∈ S}, φ e ∉ C_big) ∧
        (∀ c : ℕ, ((coverGen S φ c).card : ℝ) ≤ α2 * (n : ℝ)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS hcard
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    refine ⟨fun e => (Finset.not_mem_empty e.1 e.2).elim, ?_, ?_, ?_, ?_⟩
    · intro e; exact (Finset.not_mem_empty e.1 e.2).elim
    · intro e; exact (Finset.not_mem_empty e.1 e.2).elim
    · intro e; exact (Finset.not_mem_empty e.1 e.2).elim
    · intro c
      have hcov : coverGen (∅ : Finset (Finset V))
          (fun e => (Finset.not_mem_empty e.1 e.2).elim) c = ∅ := by
        ext v; simp [coverGen]
      rw [hcov]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  | succ k ih =>
    intro S hS hcard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSH : S ⊆ H := Finset.Subset.trans hS hHsmall_sub
    obtain ⟨m, hmS, hmax⟩ := exists_rho_max hord hSH hSne
    let S' : Finset (Finset V) := S.erase m
    have hS'_sub : S' ⊆ H_small := Finset.Subset.trans (Finset.erase_subset m S) hS
    have hS'_card : S'.card = k := by
      rw [Finset.card_erase_of_mem hmS, hcard]; simp
    obtain ⟨φ', hprop', hmem', hCbig', hcov'⟩ := ih S' hS'_sub hS'_card
    let usedNB : Finset ℕ := (S'.attach.filter (fun x => x.1 ∈ edgeNB H m)).image φ'
    let L : Finset ℕ := (S'.attach.image φ').filter
      (fun c => (α2 / 2) * (n : ℝ) ≤ ((coverGen S' φ' c).card : ℝ))
    let forb : Finset ℕ := usedNB ∪ (C_big ∪ L)
    have husedNB_le : usedNB.card ≤ dPre H rho m := by
      have h1 : usedNB.card ≤ (S'.attach.filter (fun x => x.1 ∈ edgeNB H m)).card :=
        Finset.card_image_le
      have h2 : (S'.attach.filter (fun x => x.1 ∈ edgeNB H m)).card ≤
          ((edgeNB H m).filter (fun f => rho f m)).card := by
        have himg : ((S'.attach.filter (fun x => x.1 ∈ edgeNB H m)).image Subtype.val) ⊆
            (edgeNB H m).filter (fun f => rho f m) := by
          intro f hf
          rw [Finset.mem_image] at hf
          rcases hf with ⟨x, hx, rfl⟩
          rw [Finset.mem_filter] at hx ⊢
          have hxS : x.1 ∈ S := Finset.mem_of_mem_erase x.2
          have hxm : x.1 ≠ m := Finset.ne_of_mem_erase x.2
          exact ⟨hx.2, hmax x.1 hxS hxm⟩
        calc (S'.attach.filter (fun x => x.1 ∈ edgeNB H m)).card
            = ((S'.attach.filter (fun x => x.1 ∈ edgeNB H m)).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ ((edgeNB H m).filter (fun f => rho f m)).card := Finset.card_le_card himg
      simpa [dPre] using le_trans h1 h2
    have hL_le : (L.card : ℝ) ≤ (α1 / 2) * (n : ℝ) := by
      have h1 := card_large_classes_le h68 hcardV hcardPos hH
        (Finset.Subset.trans hS'_sub hHsmall_sub)
        (by linarith : 0 < α2 / 2) hr2 hr_edge φ' hprop'
      exact le_trans h1 hL_bound
    have hforb_lt : (forb.card : ℝ) < ((lists ⟨m, hSH hmS⟩).card : ℝ) := by
      have hcard_u : forb.card ≤ usedNB.card + (C_big.card + L.card) :=
        le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      have hcard_ur : (forb.card : ℝ) ≤ (usedNB.card : ℝ) + (C_big.card : ℝ) + (L.card : ℝ) := by
        have : (forb.card : ℝ) ≤ ((usedNB.card + (C_big.card + L.card) : ℕ) : ℝ) := by
          exact_mod_cast hcard_u
        push_cast at this
        linarith
      have hused_r : (usedNB.card : ℝ) ≤ (dPre H rho m : ℝ) := by exact_mod_cast husedNB_le
      have hlist_m := hlists ⟨m, hSH hmS⟩
      linarith
    have hforb_lt_nat : forb.card < (lists ⟨m, hSH hmS⟩).card := by exact_mod_cast hforb_lt
    have hdiff_ne : (lists ⟨m, hSH hmS⟩ \ forb).Nonempty := by
      apply Finset.card_pos.mp
      have hsub := Finset.le_card_sdiff forb (lists ⟨m, hSH hmS⟩)
      omega
    obtain ⟨c0, hc0⟩ := hdiff_ne
    rw [Finset.mem_sdiff] at hc0
    have hc0_not_usedNB : c0 ∉ usedNB := fun h => hc0.2 (Finset.mem_union_left _ h)
    have hc0_not_Cbig : c0 ∉ C_big := fun h =>
      hc0.2 (Finset.mem_union_right _ (Finset.mem_union_left _ h))
    have hc0_not_L : c0 ∉ L := fun h =>
      hc0.2 (Finset.mem_union_right _ (Finset.mem_union_right _ h))
    let φ : {e // e ∈ S} → ℕ := fun e =>
      if h : e.1 = m then c0 else φ' ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
    refine ⟨φ, ?_, ?_, ?_, ?_⟩
    · intro x y hxy hinter
      by_cases hx : x.1 = m <;> by_cases hy : y.1 = m
      · exact (hxy (Subtype.ext (hx.trans hy.symm))).elim
      · simp only [φ, hx, hy, ↓reduceDIte]
        intro hceq
        have hy_nb : y.1 ∈ edgeNB H m := by
          rw [edgeNB, Finset.mem_filter]
          refine ⟨hSH y.2, hy, ?_⟩
          rwa [← hx]
        have hmem_nb : φ' ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩ ∈ usedNB := by
          rw [Finset.mem_image]
          exact ⟨⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hy_nb⟩, rfl⟩
        exact hc0_not_usedNB (hceq ▸ hmem_nb)
      · simp only [φ, hx, hy, ↓reduceDIte]
        intro hceq
        have hx_nb : x.1 ∈ edgeNB H m := by
          rw [edgeNB, Finset.mem_filter]
          refine ⟨hSH x.2, hx, ?_⟩
          rw [Finset.inter_comm, ← hy]
          exact hinter
        have hmem_nb : φ' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ ∈ usedNB := by
          rw [Finset.mem_image]
          exact ⟨⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx_nb⟩, rfl⟩
        exact hc0_not_usedNB (hceq.symm ▸ hmem_nb)
      · simp only [φ, hx, hy, ↓reduceDIte]
        exact hprop' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
          ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩
          (fun h => hxy (Subtype.ext (Subtype.mk.inj h))) hinter
    · intro e
      by_cases he : e.1 = m
      · simp only [φ, he, ↓reduceDIte]
        exact hc0.1
      · simp only [φ, he, ↓reduceDIte]
        exact hmem' ⟨e.1, Finset.mem_erase.mpr ⟨he, e.2⟩⟩
    · intro e
      by_cases he : e.1 = m
      · simp only [φ, he, ↓reduceDIte]; exact hc0_not_Cbig
      · simp only [φ, he, ↓reduceDIte]; exact hCbig' ⟨e.1, Finset.mem_erase.mpr ⟨he, e.2⟩⟩
    · intro col
      by_cases hcol : col = c0
      · rw [hcol]
        have hcov_sub : coverGen S φ c0 ⊆ m ∪ coverGen S' φ' c0 := by
          intro v hv
          rw [coverGen, Finset.mem_biUnion] at hv
          rcases hv with ⟨e, he, hve⟩
          rw [Finset.mem_filter] at he
          by_cases hem : e.1 = m
          · exact Finset.mem_union_left _ (hem ▸ hve)
          · apply Finset.mem_union_right
            rw [coverGen, Finset.mem_biUnion]
            refine ⟨⟨e.1, Finset.mem_erase.mpr ⟨hem, e.2⟩⟩, ?_, hve⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            simpa [φ, hem] using he.2
        have hcov_le : ((coverGen S φ c0).card : ℝ) ≤
            (m.card : ℝ) + ((coverGen S' φ' c0).card : ℝ) := by
          have h1 : (coverGen S φ c0).card ≤ m.card + (coverGen S' φ' c0).card :=
            le_trans (Finset.card_le_card hcov_sub) (Finset.card_union_le _ _)
          exact_mod_cast h1
        have hm_le : (m.card : ℝ) ≤ (α2 / 2) * (n : ℝ) := hsmall_size m (hS hmS)
        have hprev_le : ((coverGen S' φ' c0).card : ℝ) ≤ (α2 / 2) * (n : ℝ) := by
          by_cases himg : c0 ∈ S'.attach.image φ'
          · have hnot : ¬ ((α2 / 2) * (n : ℝ) ≤ ((coverGen S' φ' c0).card : ℝ)) := fun h =>
              hc0_not_L (Finset.mem_filter.mpr ⟨himg, h⟩)
            linarith
          · have hempty : coverGen S' φ' c0 = ∅ := by
              ext v
              simp only [coverGen, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.not_mem_empty, iff_false, not_exists]
              intro x hx
              exact (himg (Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, hx.1⟩)).elim
            rw [hempty]
            simp only [Finset.card_empty, Nat.cast_zero]
            positivity
        linarith
      · have hcov_sub : coverGen S φ col ⊆ coverGen S' φ' col := by
          intro v hv
          rw [coverGen, Finset.mem_biUnion] at hv
          rcases hv with ⟨e, he, hve⟩
          rw [Finset.mem_filter] at he
          have hem : e.1 ≠ m := by
            intro h
            have : φ e = c0 := by simp [φ, h]
            exact hcol (he.2.symm.trans this)
          rw [coverGen, Finset.mem_biUnion]
          refine ⟨⟨e.1, Finset.mem_erase.mpr ⟨hem, e.2⟩⟩, ?_, hve⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa [φ, hem] using he.2
        have hle : ((coverGen S φ col).card : ℝ) ≤ ((coverGen S' φ' col).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hcov_sub
        exact le_trans hle (hcov' col)

end Helpers

/-- Proof of Proposition 6.9 assuming the corrected Proposition 6.8. -/
theorem prop69 : Prop69Fixed := by
  intro h68 α1 α2 hα1_pos _hα1_lt hα2_pos _hα2_lt
  let r0 : ℕ := max 2 (Nat.ceil (4 / (α1 * α2)) + 2)
  let n0 : ℕ := max 4 (Nat.ceil (16 / (α1 * α2 ^ 2)) + Nat.ceil (4 / α2) + 2)
  refine ⟨r0, n0, by omega, by omega, ?_⟩
  intro n hn r hr V _ _ hcardV H hH hr_edge rho hord lists hlists
  classical
  have hcardPos : 0 < Fintype.card V := by
    have : 4 ≤ n := le_trans (le_max_left _ _) hn
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 4 ≤ n := le_trans (le_max_left _ _) hn
    exact_mod_cast (show 0 < n by omega)
  have hr2 : 2 ≤ r := le_trans (le_max_left _ _) hr
  have hn_big : 4 / α2 ≤ (n : ℝ) := by
    have h1 : Nat.ceil (4 / α2) ≤ n := by
      have hle := le_trans (le_max_right 4 _) hn
      omega
    exact le_trans (Nat.le_ceil (4 / α2)) (by exact_mod_cast h1)
  have hn_Cbig : 16 / (α1 * α2 ^ 2) < (n : ℝ) := by
    have h1 : Nat.ceil (16 / (α1 * α2 ^ 2)) + 1 ≤ n := by
      have hle := le_trans (le_max_right 4 _) hn
      omega
    have h2 : (Nat.ceil (16 / (α1 * α2 ^ 2)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (16 / (α1 * α2 ^ 2))]
  have h8_lt : 8 / α2 ^ 2 < (α1 / 2) * (n : ℝ) := by
    have hmul := (div_lt_iff₀ (by positivity : 0 < α1 * α2 ^ 2)).mp hn_Cbig
    have hdiv : 8 / α2 ^ 2 < (α1 / 2) * (n : ℝ) ↔ 8 < ((α1 / 2) * (n : ℝ)) * α2 ^ 2 :=
      div_lt_iff₀ (by positivity : 0 < α2 ^ 2)
    rw [hdiv]
    linarith
  have hL_bound : (n : ℝ) / ((α2 / 2) * ((r - 1 : ℕ) : ℝ)) ≤ (α1 / 2) * (n : ℝ) := by
    have hr1_ge : 4 / (α1 * α2) ≤ ((r - 1 : ℕ) : ℝ) := by
      have h1 : Nat.ceil (4 / (α1 * α2)) ≤ r - 1 := by
        have hle := le_trans (le_max_right 2 _) hr
        omega
      exact le_trans (Nat.le_ceil (4 / (α1 * α2))) (by exact_mod_cast h1)
    have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < 4 / (α1 * α2) := by positivity
      linarith
    have hmul := (div_le_iff₀ (by positivity : 0 < α1 * α2)).mp hr1_ge
    rw [div_le_iff₀ (by positivity : 0 < (α2 / 2) * ((r - 1 : ℕ) : ℝ))]
    have hcoef : (1 : ℝ) ≤ (α1 / 2) * ((α2 / 2) * ((r - 1 : ℕ) : ℝ)) := by linarith
    calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) * ((α1 / 2) * ((α2 / 2) * ((r - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hcoef (le_of_lt hn_pos)
      _ = (α1 / 2) * (n : ℝ) * ((α2 / 2) * ((r - 1 : ℕ) : ℝ)) := by ring
  let H_big : Finset (Finset V) := H.filter (fun e => (α2 / 2) * (n : ℝ) < (e.card : ℝ))
  let H_small : Finset (Finset V) := H.filter (fun e => ¬ ((α2 / 2) * (n : ℝ) < (e.card : ℝ)))
  have hHbig_sub : H_big ⊆ H := Finset.filter_subset _ _
  have hHsmall_sub : H_small ⊆ H := Finset.filter_subset _ _
  have hHbig_card : (H_big.card : ℝ) ≤ 8 / α2 ^ 2 :=
    card_big_le hcardV hH hHbig_sub hα2_pos hn_big (fun e he => (Finset.mem_filter.mp he).2)
  have hlists_big : ∀ e : {e // e ∈ H_big}, H_big.card ≤ (lists ⟨e.1, hHbig_sub e.2⟩).card := by
    intro e
    have h1 := hlists ⟨e.1, hHbig_sub e.2⟩
    have h2 : (H_big.card : ℝ) ≤ ((lists ⟨e.1, hHbig_sub e.2⟩).card : ℝ) := by
      have hd : (0 : ℝ) ≤ (dPre H rho e.1 : ℝ) := Nat.cast_nonneg _
      linarith
    exact_mod_cast h2
  obtain ⟨φ_big, hφbig_inj, hφbig_mem⟩ := exists_inj_list_colouring hHbig_sub lists hlists_big
  let C_big : Finset ℕ := H_big.attach.image φ_big
  have hCbig_lt : (C_big.card : ℝ) < (α1 / 2) * (n : ℝ) := by
    have h1 : C_big.card ≤ H_big.card := by
      calc C_big.card ≤ H_big.attach.card := Finset.card_image_le
        _ = H_big.card := Finset.card_attach
    have h1r : (C_big.card : ℝ) ≤ (H_big.card : ℝ) := by exact_mod_cast h1
    linarith
  have hsmall_size : ∀ e ∈ H_small, (e.card : ℝ) ≤ (α2 / 2) * (n : ℝ) := by
    intro e he
    have := (Finset.mem_filter.mp he).2
    linarith
  obtain ⟨φ_small, hφsmall_prop, hφsmall_mem, hφsmall_Cbig, hφsmall_cov⟩ :=
    colour_small_aux h68 hcardV hcardPos hH hHsmall_sub hord hα1_pos hα2_pos hr2 hr_edge
      hsmall_size hlists hCbig_lt hL_bound H_small.card H_small (Finset.Subset.refl _) rfl
  let φ : {e // e ∈ H} → ℕ := fun e =>
    if h : e.1 ∈ H_big then φ_big ⟨e.1, h⟩
    else φ_small ⟨e.1, Finset.mem_filter.mpr ⟨e.2, fun hlt => h (Finset.mem_filter.mpr ⟨e.2, hlt⟩)⟩⟩
  refine ⟨φ, ?_, ?_, ?_⟩
  · -- Proper colouring
    intro x y hxy hinter
    by_cases hx : x.1 ∈ H_big <;> by_cases hy : y.1 ∈ H_big
    · simp only [φ, hx, hy, ↓reduceDIte]
      intro heq
      exact hxy (Subtype.ext (Subtype.mk.inj (hφbig_inj heq)))
    · simp only [φ, hx, hy, ↓reduceDIte]
      intro heq
      have h1 : φ_big ⟨x.1, hx⟩ ∈ C_big := Finset.mem_image_of_mem φ_big (Finset.mem_attach _ _)
      exact hφsmall_Cbig _ (heq ▸ h1)
    · simp only [φ, hx, hy, ↓reduceDIte]
      intro heq
      have h1 : φ_big ⟨y.1, hy⟩ ∈ C_big := Finset.mem_image_of_mem φ_big (Finset.mem_attach _ _)
      exact hφsmall_Cbig _ (heq.symm ▸ h1)
    · simp only [φ, hx, hy, ↓reduceDIte]
      exact hφsmall_prop _ _ (fun h => hxy (Subtype.ext (Subtype.mk.inj h))) hinter
  · -- α2-bounded
    intro c
    by_cases hc : c ∈ C_big
    · left
      rw [classCardGen]
      apply Finset.card_le_one.mpr
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      have hx_big : x.1 ∈ H_big := by
        by_contra hnot
        have : φ x ∉ C_big := by
          simp only [φ, hnot, ↓reduceDIte]
          exact hφsmall_Cbig _
        exact this (hx.2.symm ▸ hc)
      have hy_big : y.1 ∈ H_big := by
        by_contra hnot
        have : φ y ∉ C_big := by
          simp only [φ, hnot, ↓reduceDIte]
          exact hφsmall_Cbig _
        exact this (hy.2.symm ▸ hc)
      have hxeq : φ_big ⟨x.1, hx_big⟩ = c := by simpa [φ, hx_big] using hx.2
      have hyeq : φ_big ⟨y.1, hy_big⟩ = c := by simpa [φ, hy_big] using hy.2
      exact Subtype.ext (Subtype.mk.inj (hφbig_inj (hxeq.trans hyeq.symm)))
    · right
      have hcov_sub : coverGen H φ c ⊆ coverGen H_small φ_small c := by
        intro v hv
        rw [coverGen, Finset.mem_biUnion] at hv
        rcases hv with ⟨x, hx, hvx⟩
        rw [Finset.mem_filter] at hx
        have hx_not_big : x.1 ∉ H_big := by
          intro hbig
          have hmem : φ_big ⟨x.1, hbig⟩ ∈ C_big :=
            Finset.mem_image_of_mem φ_big (Finset.mem_attach _ _)
          have hxeq : φ_big ⟨x.1, hbig⟩ = c := by simpa [φ, hbig] using hx.2
          exact hc (hxeq ▸ hmem)
        have hx_small : x.1 ∈ H_small :=
          Finset.mem_filter.mpr ⟨x.2, fun hlt => hx_not_big (Finset.mem_filter.mpr ⟨x.2, hlt⟩)⟩
        rw [coverGen, Finset.mem_biUnion]
        refine ⟨⟨x.1, hx_small⟩, ?_, hvx⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [φ, hx_not_big] using hx.2
      have hle : ((coverGen H φ c).card : ℝ) ≤ ((coverGen H_small φ_small c).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hcov_sub
      exact le_trans hle (hφsmall_cov c)
  · -- List membership
    intro e
    by_cases he : e.1 ∈ H_big
    · simp only [φ, he, ↓reduceDIte]
      exact hφbig_mem ⟨e.1, he⟩
    · simp only [φ, he, ↓reduceDIte]
      exact hφsmall_mem _

end ErdosFaberLovasz.Impl.Thm61Fixed.Prop69
