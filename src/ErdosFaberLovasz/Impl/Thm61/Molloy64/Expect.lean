import Mathlib
import ErdosFaberLovasz.Specs.Molloy64Tools

/-!
# Expectation lower bound for Molloy--Reed Theorem 6.4

This file proves `ErdosFaberLovasz.Specs.Molloy64Tools.ExpectLowerBoundStatement`:
for a uniform random `k`-colouring `σ : V → Fin k` of a graph `G` with maximum degree
at most `Δ`, and any vertex `v`,
```
  (nonEdgeCountInNB G v / k) * (1 - 1 / k) ^ (3 * Δ)
    ≤ mean (fun σ => Acount G k σ v) - mean (fun σ => Dcount G k σ v).
```
-/

namespace ErdosFaberLovasz.Impl.Thm61.Molloy64.Expect

open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Molloy64Tools
open scoped BigOperators Classical

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma card_neighborFinset_le_of_maxDegree
    (G : SimpleGraph V) (Δ : ℕ)
    (hΔ : graphMaxDegree V G ≤ Δ) (u : V) :
    (G.neighborFinset u).card ≤ Δ := by
  have h1 : (G.neighborFinset u).card = G.degree u := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
  have h2 : G.degree u ≤ graphMaxDegree V G := by
    unfold graphMaxDegree
    have hle : G.degree u ≤ Finset.univ.sup (fun w : V => G.degree w) :=
      Finset.le_sup (f := fun w : V => G.degree w) (Finset.mem_univ u)
    convert hle using 1
  omega

/-- Non-edges inside the neighbourhood of `v`, represented as 2-element subsets of `N_G(v)`. -/
private noncomputable def nbNonEdges (G : SimpleGraph V) (v : V) : Finset (Finset V) :=
  ((G.neighborFinset v).powersetCard 2).filter (fun s => ∀ u ∈ s, ∀ w ∈ s, ¬ G.Adj u w)

private lemma card_nbNonEdges (G : SimpleGraph V) (v : V) :
    (nbNonEdges G v).card = nonEdgeCountInNB G v := by
  set P := (G.neighborFinset v).powersetCard 2 with hP_def
  set E := P.filter (fun s => ¬ (∀ u ∈ s, ∀ w ∈ s, ¬ G.Adj u w)) with hE_def
  have hsum : (nbNonEdges G v).card + E.card = P.card := by
    simpa [nbNonEdges, hP_def, hE_def] using
      Finset.filter_card_add_filter_neg_card_eq_card (s := P)
        (p := fun s => ∀ u ∈ s, ∀ w ∈ s, ¬ G.Adj u w)
  have hPcard : P.card = (G.neighborFinset v).card.choose 2 := by
    rw [hP_def, Finset.card_powersetCard]
  have hEcard : E.card = graphNeighbourEdges V G v := by
    unfold graphNeighbourEdges graphInducedEdgeCount
    symm
    let f : Sym2 {x : V // x ∈ G.neighborFinset v} → Finset V :=
      Sym2.lift ⟨fun a b => ({a.1, b.1} : Finset V), fun a b => Finset.pair_comm a.1 b.1⟩
    refine Finset.card_bij (fun e _ => f e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a.1 b.1 := by
          simpa [SimpleGraph.mem_edgeFinset] using he
        have hne : a.1 ≠ b.1 := hadj.ne
        rw [hE_def, Finset.mem_filter, hP_def, Finset.mem_powersetCard]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro x hx
          simp only [f, Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact a.2
          · exact b.2
        · simpa [f, Sym2.lift_mk] using Finset.card_pair hne
        · intro hno
          exact hno a.1 (by simp [f, Sym2.lift_mk]) b.1 (by simp [f, Sym2.lift_mk]) hadj
    · intro e₁ he₁ e₂ he₂ hfeq
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have hadj₁ : G.Adj a₁.1 b₁.1 := by simpa [SimpleGraph.mem_edgeFinset] using he₁
          have hadj₂ : G.Adj a₂.1 b₂.1 := by simpa [SimpleGraph.mem_edgeFinset] using he₂
          have hne₁ : a₁.1 ≠ b₁.1 := hadj₁.ne
          have hne₂ : a₂.1 ≠ b₂.1 := hadj₂.ne
          have hpair : ({a₁.1, b₁.1} : Finset V) = {a₂.1, b₂.1} := by
            simpa [f, Sym2.lift_mk] using hfeq
          have ha₁ : a₁.1 ∈ ({a₂.1, b₂.1} : Finset V) := by
            rw [← hpair]; simp
          have hb₁ : b₁.1 ∈ ({a₂.1, b₂.1} : Finset V) := by
            rw [← hpair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
          rcases ha₁ with h1 | h1 <;> rcases hb₁ with h2 | h2
          · exfalso; exact hne₁ (h1.trans h2.symm)
          · have ha : a₁ = a₂ := Subtype.ext h1
            have hb : b₁ = b₂ := Subtype.ext h2
            rw [ha, hb]
          · have ha : a₁ = b₂ := Subtype.ext h1
            have hb : b₁ = a₂ := Subtype.ext h2
            rw [ha, hb, Sym2.eq_swap]
          · exfalso; exact hne₁ (h1.trans h2.symm)
    · intro s hs
      rw [hE_def, Finset.mem_filter, hP_def, Finset.mem_powersetCard] at hs
      rcases hs with ⟨⟨hsub, hcard⟩, hnot⟩
      push_neg at hnot
      rcases hnot with ⟨u, hu, w, hw, hadj⟩
      have hne : u ≠ w := hadj.ne
      have hseq : ({u, w} : Finset V) = s := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [hcard, Finset.card_pair hne]
      refine ⟨s(⟨u, hsub hu⟩, ⟨w, hsub hw⟩), ?_, ?_⟩
      · simpa [SimpleGraph.mem_edgeFinset] using hadj
      · simpa [f, Sym2.lift_mk] using hseq
  unfold nonEdgeCountInNB
  omega

/-- Forbidden vertices for a non-edge `s ⊆ N_G(v)`: vertices outside `s` that lie in
`N_G(v)` or adjacent to `s`. -/
private noncomputable def forbidSet (G : SimpleGraph V) (v : V) (s : Finset V) : Finset V :=
  (G.neighborFinset v ∪ s.biUnion (fun u => G.neighborFinset u)) \ s

private lemma card_forbidSet_le (G : SimpleGraph V) (Δ : ℕ)
    (hΔ : graphMaxDegree V G ≤ Δ) (v : V) (s : Finset V) (hs : s.card = 2) :
    (forbidSet G v s).card ≤ 3 * Δ := by
  have h1 : (forbidSet G v s).card ≤
      (G.neighborFinset v ∪ s.biUnion (fun u => G.neighborFinset u)).card := by
    unfold forbidSet
    exact Finset.card_le_card Finset.sdiff_subset
  have h2 : (G.neighborFinset v ∪ s.biUnion (fun u => G.neighborFinset u)).card ≤
      (G.neighborFinset v).card + (s.biUnion (fun u => G.neighborFinset u)).card :=
    Finset.card_union_le _ _
  have h3 : (s.biUnion (fun u => G.neighborFinset u)).card ≤
      ∑ u ∈ s, (G.neighborFinset u).card :=
    Finset.card_biUnion_le
  have h4 : ∑ u ∈ s, (G.neighborFinset u).card ≤ ∑ _u ∈ s, Δ :=
    Finset.sum_le_sum (fun u _ => card_neighborFinset_le_of_maxDegree G Δ hΔ u)
  have h5 : ∑ _u ∈ s, Δ = 2 * Δ := by
    rw [Finset.sum_const, hs, smul_eq_mul]
  have h6 : (G.neighborFinset v).card ≤ Δ :=
    card_neighborFinset_le_of_maxDegree G Δ hΔ v
  omega

/-- Event that `s` receives colour `c` and no vertex in `forbidSet G v s` receives `c`. -/
private def GoodPair (G : SimpleGraph V) (k : ℕ) (v : V)
    (s : Finset V) (c : Fin k) (σ : V → Fin k) : Prop :=
  (∀ x ∈ s, σ x = c) ∧ (∀ z ∈ forbidSet G v s, σ z ≠ c)

private lemma goodPair_mem_Aset_sdiff_Dset
    (G : SimpleGraph V) (k : ℕ) (v : V) (s : Finset V) (c : Fin k) (σ : V → Fin k)
    (hs : s ∈ nbNonEdges G v) (hg : GoodPair G k v s c σ) :
    c ∈ Aset G k σ v \ Dset G k σ v := by
  have hs' := hs
  unfold nbNonEdges at hs'
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hs'
  rcases hs' with ⟨⟨hsub, hcard⟩, hnonadj⟩
  rw [Finset.card_eq_two] at hcard
  rcases hcard with ⟨u, w, hne, rfl⟩
  have hu_nb : u ∈ G.neighborFinset v := hsub (by simp)
  have hw_nb : w ∈ G.neighborFinset v := hsub (by simp)
  have hnotadj : ¬ G.Adj u w := hnonadj u (by simp) w (by simp)
  have hcA : c ∈ Aset G k σ v := by
    unfold Aset
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ c, u, hu_nb, w, hw_nb, hne, hnotadj,
      hg.1 u (by simp), hg.1 w (by simp)⟩
  have hcNotD : c ∉ Dset G k σ v := by
    intro hcD
    unfold Dset at hcD
    rw [Finset.mem_filter] at hcD
    rcases hcD.2 with ⟨x, hx_nb, hσx, z, hz_nb, hσz⟩
    have hx_in : x ∈ ({u, w} : Finset V) := by
      by_contra hx_not
      have hx_forb : x ∈ forbidSet G v {u, w} := by
        unfold forbidSet
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_union_left _ hx_nb, hx_not⟩
      exact hg.2 x hx_forb hσx
    have hz_not : z ∉ ({u, w} : Finset V) := by
      intro hz_in
      have hadj : G.Adj x z := by
        simpa [SimpleGraph.mem_neighborFinset] using hz_nb
      exact hnonadj x hx_in z hz_in hadj
    have hz_forb : z ∈ forbidSet G v {u, w} := by
      unfold forbidSet
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_union_right _ ?_, hz_not⟩
      rw [Finset.mem_biUnion]
      exact ⟨x, hx_in, hz_nb⟩
    exact hg.2 z hz_forb hσz
  exact Finset.mem_sdiff.mpr ⟨hcA, hcNotD⟩

private lemma goodPair_unique_s
    (G : SimpleGraph V) (k : ℕ) (v : V) (c : Fin k) (σ : V → Fin k)
    {s₁ s₂ : Finset V}
    (hs₁ : s₁ ∈ nbNonEdges G v) (hs₂ : s₂ ∈ nbNonEdges G v)
    (hg₁ : GoodPair G k v s₁ c σ) (hg₂ : GoodPair G k v s₂ c σ) :
    s₁ = s₂ := by
  unfold nbNonEdges at hs₁ hs₂
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hs₁ hs₂
  by_contra hne
  have hnot_sub : ¬ (s₂ ⊆ s₁) := by
    intro hsub
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hs₁.1.2, hs₂.1.2])
    exact hne heq.symm
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨x, hx₂, hx₁⟩
  have hx_forb : x ∈ forbidSet G v s₁ := by
    unfold forbidSet
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_union_left _ (hs₂.1.1 hx₂), hx₁⟩
  exact hg₁.2 x hx_forb (hg₂.1 x hx₂)

private lemma pointwise_goodPair_bound
    (G : SimpleGraph V) (k : ℕ) (v : V) (σ : V → Fin k) :
    (∑ s ∈ nbNonEdges G v, ∑ c : Fin k,
      if GoodPair G k v s c σ then (1 : ℝ) else 0) ≤
      (Acount G k σ v : ℝ) - (Dcount G k σ v : ℝ) := by
  rw [Finset.sum_comm]
  have hDsub : Dset G k σ v ⊆ Aset G k σ v := by
    unfold Dset
    exact Finset.filter_subset _ _
  have hdiff_nat : (Aset G k σ v \ Dset G k σ v).card = Acount G k σ v - Dcount G k σ v := by
    unfold Acount Dcount
    exact Finset.card_sdiff hDsub
  have hDleA : Dcount G k σ v ≤ Acount G k σ v :=
    Finset.card_le_card hDsub
  have hdiff_real :
      ((Aset G k σ v \ Dset G k σ v).card : ℝ) = (Acount G k σ v : ℝ) - (Dcount G k σ v : ℝ) := by
    rw [hdiff_nat, Nat.cast_sub hDleA]
  rw [← hdiff_real]
  calc
    ∑ c : Fin k, ∑ s ∈ nbNonEdges G v, (if GoodPair G k v s c σ then (1 : ℝ) else 0)
      ≤ ∑ c : Fin k, (if c ∈ Aset G k σ v \ Dset G k σ v then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum (fun c _ => ?_)
        by_cases hex : ∃ s ∈ nbNonEdges G v, GoodPair G k v s c σ
        · rcases hex with ⟨s₀, hs₀, hg₀⟩
          have hc : c ∈ Aset G k σ v \ Dset G k σ v :=
            goodPair_mem_Aset_sdiff_Dset G k v s₀ c σ hs₀ hg₀
          rw [if_pos hc]
          have hsum_eq :
              ∑ s ∈ nbNonEdges G v, (if GoodPair G k v s c σ then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single s₀]
            · simp [hg₀]
            · intro s hs hne
              have hnot : ¬ GoodPair G k v s c σ := by
                intro hg
                exact hne (goodPair_unique_s G k v c σ hs hs₀ hg hg₀)
              simp [hnot]
            · intro hnot
              exact absurd hs₀ hnot
          linarith
        · push_neg at hex
          have hsum0 :
              ∑ s ∈ nbNonEdges G v, (if GoodPair G k v s c σ then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero (fun s hs => ?_)
            simp [hex s hs]
          rw [hsum0]
          split_ifs <;> norm_num
    _ = ((Aset G k σ v \ Dset G k σ v).card : ℝ) := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma prob_goodPair_eq
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (v : V)
    (s : Finset V) (hs : s.card = 2) (c : Fin k) :
    ((Finset.univ.filter (fun σ : V → Fin k => GoodPair G k v s c σ)).card : ℝ) /
      (Fintype.card (V → Fin k) : ℝ) =
      (1 / (k : ℝ)) ^ 2 * (1 - 1 / (k : ℝ)) ^ (forbidSet G v s).card := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  let F := forbidSet G v s
  have hdisj : Disjoint s F := by
    rw [Finset.disjoint_left]
    intro x hx hxf
    change x ∈ forbidSet G v s at hxf
    unfold forbidSet at hxf
    exact (Finset.mem_sdiff.mp hxf).2 hx
  let allowed : V → Finset (Fin k) := fun x =>
    if x ∈ s then {c} else if x ∈ F then Finset.univ.erase c else Finset.univ
  have hfilter_eq :
      Finset.univ.filter (fun σ : V → Fin k => GoodPair G k v s c σ) =
        Fintype.piFinset allowed := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, GoodPair]
    constructor
    · rintro ⟨h1, h2⟩ x
      dsimp only [allowed]
      by_cases hxs : x ∈ s
      · rw [if_pos hxs, Finset.mem_singleton]
        exact h1 x hxs
      · rw [if_neg hxs]
        by_cases hxf : x ∈ F
        · rw [if_pos hxf, Finset.mem_erase]
          exact ⟨h2 x hxf, Finset.mem_univ _⟩
        · rw [if_neg hxf]
          exact Finset.mem_univ _
    · intro h
      refine ⟨fun x hxs => ?_, fun z hzf => ?_⟩
      · have hx := h x
        dsimp only [allowed] at hx
        rw [if_pos hxs, Finset.mem_singleton] at hx
        exact hx
      · have hzs : z ∉ s := Finset.disjoint_right.mp hdisj hzf
        have hz := h z
        dsimp only [allowed] at hz
        rw [if_neg hzs, if_pos hzf, Finset.mem_erase] at hz
        exact hz.1
  rw [hfilter_eq, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin]
  have hden : ((k ^ Fintype.card V : ℕ) : ℝ) = ∏ _x : V, (k : ℝ) := by
    rw [Nat.cast_pow, Finset.prod_const, Finset.card_univ]
  rw [Nat.cast_prod, hden, ← Finset.prod_div_distrib]
  have hsub_prod :
      ∏ x : V, ((allowed x).card : ℝ) / (k : ℝ) =
        ∏ x ∈ s ∪ F, ((allowed x).card : ℝ) / (k : ℝ) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) (fun x _ hx => ?_)
    have hxs : x ∉ s := fun h => hx (Finset.mem_union_left _ h)
    have hxf : x ∉ F := fun h => hx (Finset.mem_union_right _ h)
    dsimp only [allowed]
    rw [if_neg hxs, if_neg hxf, Finset.card_univ, Fintype.card_fin, div_self hk_ne]
  rw [hsub_prod, Finset.prod_union hdisj]
  have hprod_s : ∏ x ∈ s, ((allowed x).card : ℝ) / (k : ℝ) = (1 / (k : ℝ)) ^ 2 := by
    have h1 : ∀ x ∈ s, ((allowed x).card : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
      intro x hxs
      dsimp only [allowed]
      rw [if_pos hxs, Finset.card_singleton, Nat.cast_one]
    rw [Finset.prod_congr rfl h1, Finset.prod_const, hs]
  have hprod_F : ∏ x ∈ F, ((allowed x).card : ℝ) / (k : ℝ) = (1 - 1 / (k : ℝ)) ^ F.card := by
    have h1 : ∀ x ∈ F, ((allowed x).card : ℝ) / (k : ℝ) = 1 - 1 / (k : ℝ) := by
      intro x hxf
      have hxs : x ∉ s := Finset.disjoint_right.mp hdisj hxf
      dsimp only [allowed]
      rw [if_neg hxs, if_pos hxf, Finset.card_erase_of_mem (Finset.mem_univ c),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub hk, Nat.cast_one, sub_div,
        div_self hk_ne]
    rw [Finset.prod_congr rfl h1, Finset.prod_const]
  rw [hprod_s, hprod_F]

end Helpers

/-- Main expectation lower bound for `Acount - Dcount`. -/
theorem expectLowerBound : ExpectLowerBoundStatement := by
  intro V _ _ G k Δ hk hΔ v
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hcard_pos : (0 : ℝ) < (Fintype.card (V → Fin k) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact pow_pos hk_pos _
  have h1m_nonneg : 0 ≤ 1 - 1 / (k : ℝ) := by
    have hle : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiv : 1 / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk_pos]
      exact hle
    linarith
  have h1m_le_one : 1 - 1 / (k : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (k : ℝ) := div_nonneg zero_le_one (le_of_lt hk_pos)
    linarith
  have hsum_step :
      (∑ σ : V → Fin k, ∑ s ∈ nbNonEdges G v, ∑ c : Fin k,
        (if GoodPair G k v s c σ then (1 : ℝ) else 0)) / (Fintype.card (V → Fin k) : ℝ) ≤
        mean (fun σ => Acount G k σ v) - mean (fun σ => Dcount G k σ v) := by
    unfold mean
    rw [← sub_div, ← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun σ _ => pointwise_goodPair_bound G k v σ))
      (le_of_lt hcard_pos)
  have hlhs_ge :
      ((nonEdgeCountInNB G v : ℝ) / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ (3 * Δ) ≤
        (∑ σ : V → Fin k, ∑ s ∈ nbNonEdges G v, ∑ c : Fin k,
          (if GoodPair G k v s c σ then (1 : ℝ) else 0)) / (Fintype.card (V → Fin k) : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_div]
    calc
      ((nonEdgeCountInNB G v : ℝ) / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ (3 * Δ)
        = ∑ _s ∈ nbNonEdges G v,
            (1 / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ (3 * Δ) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_nbNonEdges]
            ring
      _ ≤ ∑ s ∈ nbNonEdges G v,
            (∑ σ : V → Fin k, ∑ c : Fin k,
              (if GoodPair G k v s c σ then (1 : ℝ) else 0)) /
              (Fintype.card (V → Fin k) : ℝ) := by
            refine Finset.sum_le_sum (fun s hs => ?_)
            have hscard : s.card = 2 := by
              unfold nbNonEdges at hs
              rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
              exact hs.1.2
            have hFle : (forbidSet G v s).card ≤ 3 * Δ :=
              card_forbidSet_le G Δ hΔ v s hscard
            have hpow : (1 - 1 / (k : ℝ)) ^ (3 * Δ) ≤
                (1 - 1 / (k : ℝ)) ^ (forbidSet G v s).card :=
              pow_le_pow_of_le_one h1m_nonneg h1m_le_one hFle
            rw [Finset.sum_comm, Finset.sum_div]
            calc
              (1 / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ (3 * Δ)
                = ∑ _c : Fin k, (1 / (k : ℝ)) ^ 2 * (1 - 1 / (k : ℝ)) ^ (3 * Δ) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    field_simp [hk_ne]
                    ring
              _ ≤ ∑ c : Fin k,
                    (1 / (k : ℝ)) ^ 2 * (1 - 1 / (k : ℝ)) ^ (forbidSet G v s).card := by
                    refine Finset.sum_le_sum (fun c _ => ?_)
                    exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
              _ = ∑ c : Fin k,
                    (∑ σ : V → Fin k, (if GoodPair G k v s c σ then (1 : ℝ) else 0)) /
                      (Fintype.card (V → Fin k) : ℝ) := by
                    refine Finset.sum_congr rfl (fun c _ => ?_)
                    rw [← prob_goodPair_eq G k hk v s hscard c]
                    simp [Finset.sum_boole]
  exact hlhs_ge.trans hsum_step

end ErdosFaberLovasz.Impl.Thm61.Molloy64.Expect
