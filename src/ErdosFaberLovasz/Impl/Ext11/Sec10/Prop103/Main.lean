import Mathlib
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Impl.Ext11.Sec10.Prop103.Prob

/-!
# Section 10.1: Proposition 10.3

Proof of `ErdosFaberLovasz.Specs.Ext11Framework.Prop103Statement`
(Proposition 10.3 of Kang--Kelly--Kühn--Methuku--Osthus, arXiv:2101.04698v3):
existence of a random subgraph `Rrnd` which is simultaneously an absorber,
lower-regular in `G'`, and a pseudorandom reservoir.

The probabilistic input (a binomial Chernoff bound and the finite union bound in
the product Bernoulli model) is developed in `Prop103.Prob`.  Here we build the
list of deviation events from the graph `G = H^{(2)}` and apply the union bound
for `n ≥ n0`.
-/

open scoped BigOperators

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Impl.Ext11.Sec10.Prop103.Prob

namespace ErdosFaberLovasz.Impl.Ext11.Sec10.Prop103.Main

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Edges of `G` containing `v`. -/
def degEdges (G : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  G.filter (fun e => v ∈ e)

/-- Edges of `G` joining `w` to a vertex of `S`. -/
def nbrEdges (G : Finset (Finset V)) (w : V) (S : Finset V) : Finset (Finset V) :=
  G.filter (fun e => w ∈ e ∧ ∃ u ∈ S, e = {w, u})

lemma multiGraphPart_val_eq_graphPart (H : Finset (Finset V)) :
    multiGraphPart H.val = graphPart H := by
  unfold multiGraphPart graphPart
  rw [Multiset.toFinset_filter]
  have h : H.val.toFinset = H := by
    ext e
    simp [Finset.mem_val]
  rw [h]

lemma mem_degEdges {G : Finset (Finset V)} {v : V} {e : Finset V} :
    e ∈ degEdges G v ↔ e ∈ G ∧ v ∈ e := by
  simp [degEdges]

lemma mem_nbrEdges {G : Finset (Finset V)} {w : V} {S : Finset V} {e : Finset V} :
    e ∈ nbrEdges G w S ↔ e ∈ G ∧ w ∈ e ∧ ∃ u ∈ S, e = {w, u} := by
  simp [nbrEdges]

/-- In a graph all of whose edges have size `2`, the number of edges of `G` at `v` is at
most the number of vertices. -/
lemma degEdges_card_le {G : Finset (Finset V)} (hG2 : ∀ e ∈ G, e.card = 2) (v : V) :
    (degEdges G v).card ≤ Fintype.card V := by
  classical
  let other : Finset V → V := fun e =>
    if h : ∃ u, u ∈ e ∧ u ≠ v then h.choose else v
  have hother_mem : ∀ e ∈ degEdges G v, other e ∈ e ∧ other e ≠ v := by
    intro e he
    rw [mem_degEdges] at he
    obtain ⟨heG, hve⟩ := he
    have hex : ∃ u, u ∈ e ∧ u ≠ v := by
      by_contra hcon
      push_neg at hcon
      have hsub : e ⊆ {v} := by
        intro x hx
        have hxv : x = v := hcon x hx
        rw [Finset.mem_singleton]
        exact hxv
      have hcard : e.card ≤ 1 := by
        calc e.card ≤ ({v} : Finset V).card := Finset.card_le_card hsub
          _ = 1 := by simp
      have := hG2 e heG
      omega
    simpa [other, dif_pos hex] using hex.choose_spec
  have hinj : Set.InjOn other ↑(degEdges G v) := by
    intro e1 he1 e2 he2 heq
    have h1 := hother_mem e1 he1
    have h2 := hother_mem e2 he2
    have he1G : e1 ∈ G := (mem_degEdges.mp he1).1
    have he2G : e2 ∈ G := (mem_degEdges.mp he2).1
    have hv1 : v ∈ e1 := (mem_degEdges.mp he1).2
    have hv2 : v ∈ e2 := (mem_degEdges.mp he2).2
    have hsub1 : ({v, other e1} : Finset V) ⊆ e1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv1
      · exact h1.1
    have hpair1 : ({v, other e1} : Finset V).card = 2 := Finset.card_pair (Ne.symm h1.2)
    have heq1 : e1 = {v, other e1} := by
      symm
      apply Finset.eq_of_subset_of_card_le hsub1
      rw [hG2 e1 he1G, hpair1]
    have hsub2 : ({v, other e2} : Finset V) ⊆ e2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv2
      · exact h2.1
    have hpair2 : ({v, other e2} : Finset V).card = 2 := Finset.card_pair (Ne.symm h2.2)
    have heq2 : e2 = {v, other e2} := by
      symm
      apply Finset.eq_of_subset_of_card_le hsub2
      rw [hG2 e2 he2G, hpair2]
    rw [heq1, heq2, heq]
  have := Finset.card_le_card_of_injOn (f := other) (s := degEdges G v)
    (t := Finset.univ)
    (fun e he => Finset.mem_univ _) hinj
  simpa using this

/-- The number of edges of `G` from `w` into `S` is at most `|S|`. -/
lemma nbrEdges_card_le (G : Finset (Finset V)) (w : V) (S : Finset V) :
    (nbrEdges G w S).card ≤ S.card := by
  classical
  let f : Finset V → V := fun e =>
    if h : ∃ u ∈ S, e = {w, u} then h.choose else w
  have hprop : ∀ e ∈ nbrEdges G w S, f e ∈ S ∧ e = {w, f e} := by
    intro e he
    rw [mem_nbrEdges] at he
    obtain ⟨-, -, hex⟩ := he
    have hf : f e = hex.choose := by simp only [f, dif_pos hex]
    rw [hf]
    exact hex.choose_spec
  have hinj : Set.InjOn f ↑(nbrEdges G w S) := by
    intro e1 he1 e2 he2 heq
    have h1 := hprop e1 he1
    have h2 := hprop e2 he2
    rw [h1.2, h2.2, heq]
  have := Finset.card_le_card_of_injOn (f := f) (s := nbrEdges G w S) (t := S)
    (fun e he => (hprop e he).1) hinj
  exact this

/-- In a graph with edges of size `2`, the number of cross edges between disjoint sets
`S, T` is at most `|S| * |T|`. -/
lemma crossEdges_card_le {G : Finset (Finset V)} (hG2 : ∀ e ∈ G, e.card = 2)
    {S T : Finset V} (hST : Disjoint S T) :
    (crossEdges G S T).card ≤ S.card * T.card := by
  by_cases hV : Nonempty V
  · haveI : Nonempty V := hV
    classical
    let f : Finset V → V × V := fun e =>

      if h : (e ∩ S).Nonempty ∧ (e ∩ T).Nonempty then
        (h.1.choose, h.2.choose)
      else (Classical.arbitrary V, Classical.arbitrary V)
    have hprop : ∀ e ∈ crossEdges G S T,
        f e ∈ S ×ˢ T ∧ e = { (f e).1, (f e).2 } := by
      intro e he
      rw [crossEdges, Finset.mem_filter] at he
      obtain ⟨heG, hSne, hTne⟩ := he
      have hboth : (e ∩ S).Nonempty ∧ (e ∩ T).Nonempty := ⟨hSne, hTne⟩
      have hspec1 := hSne.choose_spec
      have hspec2 := hTne.choose_spec
      have hf : f e = (hSne.choose, hTne.choose) := by
        simp only [f, dif_pos hboth]
      -- hSne.choose ∈ e ∩ S etc.
      have hsS : hSne.choose ∈ S := (Finset.mem_inter.mp hspec1).2
      have htT : hTne.choose ∈ T := (Finset.mem_inter.mp hspec2).2
      have hsE : hSne.choose ∈ e := (Finset.mem_inter.mp hspec1).1
      have htE : hTne.choose ∈ e := (Finset.mem_inter.mp hspec2).1
      have hne : hSne.choose ≠ hTne.choose := by
        intro h
        have hT : hSne.choose ∈ T := by rw [h]; exact htT
        exact Finset.disjoint_left.mp hST hsS hT
      have hsub : ({hSne.choose, hTne.choose} : Finset V) ⊆ e := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hsE
        · exact htE
      have hpair : ({hSne.choose, hTne.choose} : Finset V).card = 2 :=
        Finset.card_pair hne
      have heq : e = {hSne.choose, hTne.choose} := by
        symm
        apply Finset.eq_of_subset_of_card_le hsub
        rw [hG2 e heG, hpair]
      rw [hf]
      exact ⟨Finset.mem_product.mpr ⟨hsS, htT⟩, heq⟩
    have hinj : Set.InjOn f ↑(crossEdges G S T) := by
      intro e1 he1 e2 he2 heq
      have h1 := hprop e1 he1
      have h2 := hprop e2 he2
      rw [h1.2, h2.2, heq]
    have := Finset.card_le_card_of_injOn (f := f) (s := crossEdges G S T) (t := S ×ˢ T)
      (fun e he => (hprop e he).1) hinj
    rw [Finset.card_product] at this
    exact this
  · have hS : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_not_mem]
      intro x _
      exact hV ⟨x⟩
    have hST' : crossEdges G S T = ∅ := by
      rw [hS]
      simp [crossEdges]
    rw [hST', hS]
    simp

/-- For a graph `G` with edges of size `2`, the neighbours of `w` in `R ⊆ G` that lie in
`S` are in bijection with the edges of `R` joining `w` to `S`. -/
lemma card_nbrs_inter_eq {G R : Finset (Finset V)} (hRG : R ⊆ G)
    (hG2 : ∀ e ∈ G, e.card = 2) (w : V) (S : Finset V) :
    (nbrs R w ∩ S).card = (R ∩ nbrEdges G w S).card := by
  classical
  refine Finset.card_bij (fun (u : V) (hu : u ∈ nbrs R w ∩ S) => ({w, u} : Finset V)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_inter] at hu
    obtain ⟨huN, huS⟩ := hu
    rw [nbrs, Finset.mem_filter] at huN
    obtain ⟨-, hne, hmemR⟩ := huN
    rw [Finset.mem_inter]
    refine ⟨hmemR, ?_⟩
    rw [mem_nbrEdges]
    exact ⟨hRG hmemR, by simp, u, huS, rfl⟩
  · intro u1 hu1 u2 hu2 hEq
    change ({w, u1} : Finset V) = {w, u2} at hEq
    rw [Finset.mem_inter] at hu1 hu2
    have hne1 : u1 ≠ w := by
      have := hu1.1
      rw [nbrs, Finset.mem_filter] at this
      exact this.2.1
    have hmem : u1 ∈ ({w, u2} : Finset V) := by
      rw [← hEq]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact absurd h hne1
    · exact h
  · intro e he
    rw [Finset.mem_inter] at he
    obtain ⟨heR, heN⟩ := he
    rw [mem_nbrEdges] at heN
    obtain ⟨heG, hwe, u, huS, rfl⟩ := heN
    have hne : u ≠ w := by
      intro huw
      have h1 : ({w, u} : Finset V).card = 2 := hG2 _ heG
      rw [huw] at h1
      simp at h1
    refine ⟨u, ?_, rfl⟩
    rw [Finset.mem_inter]
    refine ⟨?_, huS⟩
    rw [nbrs, Finset.mem_filter]
    exact ⟨Finset.mem_univ u, hne, heR⟩

lemma inter_inter_of_subset {α : Type*} [DecidableEq α] {A B C : Finset α} (h : C ⊆ B) :
    (A ∩ B) ∩ C = A ∩ C := by
  ext x
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨⟨hxA, _⟩, hxC⟩
    exact ⟨hxA, hxC⟩
  · rintro ⟨hxA, hxC⟩
    exact ⟨⟨hxA, h hxC⟩, hxC⟩

lemma nbrEdges_subset (G : Finset (Finset V)) (w : V) (S : Finset V) :
    nbrEdges G w S ⊆ G := by
  intro e he
  exact (mem_nbrEdges.mp he).1

lemma nbrs_sdiff_eq_inter (R : Finset (Finset V)) (w : V) (X : Finset V) :
    nbrs R w \ X = nbrs R w ∩ (Finset.univ \ X) := by
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_univ, true_and]

lemma inter_degEdges_eq {G R : Finset (Finset V)} (hRG : R ⊆ G) (v : V) :
    R ∩ degEdges G v = R.filter (fun e => v ∈ e) := by
  ext e
  simp only [Finset.mem_inter, mem_degEdges, Finset.mem_filter]
  constructor
  · rintro ⟨heR, _, hve⟩
    exact ⟨heR, hve⟩
  · rintro ⟨heR, hve⟩
    exact ⟨heR, hRG heR, hve⟩

lemma sdiff_subset_univ (X : Finset V) : Finset.univ \ X ⊆ (Finset.univ : Finset V) := by
  intro x _
  exact Finset.mem_univ x

/-! ### Elementary numerical bounds -/

lemma exp_ge_sq_div_four {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 4 ≤ Real.exp x := by
  have h := Real.add_one_le_exp (x / 2)
  have h' : 1 + x / 2 ≤ Real.exp (x / 2) := by linarith
  have hsq : (x / 2) ^ 2 ≤ (1 + x / 2) ^ 2 := by nlinarith
  have hle : (1 + x / 2) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith) h' 2
  have hexp : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  linarith

lemma exp_neg_le_four_div_sq {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 4 / x ^ 2 := by
  have hx2 : (0 : ℝ) < x ^ 2 := by positivity
  have hExp : 0 < Real.exp x := Real.exp_pos x
  have hGoal : 1 * x ^ 2 ≤ 4 * Real.exp x := by
    have := exp_ge_sq_div_four hx.le
    linarith
  calc Real.exp (-x) = 1 / Real.exp x := by rw [Real.exp_neg, one_div]
    _ ≤ 4 / x ^ 2 := by
        rw [div_le_div_iff₀ hExp hx2]
        linarith

lemma log_sq_le_sixteen_sqrt (n : ℕ) (hn : 1 ≤ n) :
    (Real.log (n : ℝ)) ^ 2 ≤ 16 * Real.sqrt (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  set r : ℝ := Real.sqrt (Real.sqrt (n : ℝ)) with hr
  have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hrpos : 0 < r := Real.sqrt_pos.mpr hsqrtn_pos
  have hr2 : r ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt hsqrtn_pos.le
  have hr1 : 1 ≤ r := by
    have h2 : 1 ≤ r ^ 2 := by rw [hr2]; exact Real.one_le_sqrt.mpr hn1
    nlinarith
  have hr4 : r ^ 4 = (n : ℝ) := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [hr2]
      _ = (n : ℝ) := Real.sq_sqrt hnpos.le
  have hlog : Real.log (n : ℝ) = 4 * Real.log r := by
    rw [← hr4, Real.log_pow]
    norm_num
  have hlogle : Real.log r ≤ r := by
    have := Real.log_le_sub_one_of_pos hrpos
    linarith
  have hlogr_nonneg : 0 ≤ Real.log r := Real.log_nonneg hr1
  calc (Real.log (n : ℝ)) ^ 2 = 16 * (Real.log r) ^ 2 := by rw [hlog]; ring
    _ ≤ 16 * r ^ 2 := by nlinarith [pow_le_pow_left₀ hlogr_nonneg hlogle 2]
    _ = 16 * Real.sqrt (n : ℝ) := by rw [hr2]

lemma four_pow_le_exp_three_mul (n : ℕ) :
    (4 : ℝ) ^ n ≤ Real.exp (3 * (n : ℝ)) := by
  have hlog : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  calc (4 : ℝ) ^ n = (Real.exp (Real.log 4)) ^ n := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    _ = Real.exp ((n : ℝ) * Real.log 4) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (3 * (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hmul := mul_le_mul_of_nonneg_left hlog hn0
        linarith

lemma log_sq_le_half_mul {c1 : ℝ} (hc1 : 0 < c1) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : 1024 / c1 ^ 2 ≤ (n : ℝ)) :
    (Real.log (n : ℝ)) ^ 2 ≤ c1 * (n : ℝ) / 2 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
  have hsqrt : 32 / c1 ≤ Real.sqrt (n : ℝ) := by
    have hsq : (32 / c1) ^ 2 ≤ (n : ℝ) := by
      have h32 : (32 / c1) ^ 2 = 1024 / c1 ^ 2 := by field_simp; ring
      rwa [h32]
    calc 32 / c1 = Real.sqrt ((32 / c1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq
  have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn0
  have hmul : (c1 / 2) * (32 / c1) * Real.sqrt (n : ℝ) ≤
      (c1 / 2) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsqrt
      (by positivity : 0 ≤ (c1 / 2) * Real.sqrt (n : ℝ))
    nlinarith
  have h1 : (c1 / 2) * (32 / c1) * Real.sqrt (n : ℝ) = 16 * Real.sqrt (n : ℝ) := by
    field_simp
    ring
  have h2 : (c1 / 2) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = c1 * (n : ℝ) / 2 := by
    nlinarith [hsqn]
  have h16 : 16 * Real.sqrt (n : ℝ) ≤ c1 * (n : ℝ) / 2 := by linarith
  exact (log_sq_le_sixteen_sqrt n hn1).trans h16

lemma bound_deg_terms {c1 : ℝ} (hc1 : 0 < c1) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : 1024 / c1 ^ 2 ≤ (n : ℝ)) :
    2 * (n : ℝ) * Real.exp (-(c1 * (n : ℝ))) ≤ 1 / 128 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hx : 0 < c1 * (n : ℝ) := mul_pos hc1 hnpos
  have h1 := exp_neg_le_four_div_sq hx
  have h2 : 2 * (n : ℝ) * Real.exp (-(c1 * (n : ℝ))) ≤
      2 * (n : ℝ) * (4 / (c1 * (n : ℝ)) ^ 2) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (n : ℝ))
    linarith
  have h3 : 2 * (n : ℝ) * (4 / (c1 * (n : ℝ)) ^ 2) = 8 / (c1 ^ 2 * (n : ℝ)) := by
    field_simp
    ring
  rw [h3] at h2
  have hden : 0 < c1 ^ 2 * (n : ℝ) := by positivity
  have hc1n : 1024 ≤ c1 ^ 2 * (n : ℝ) := by
    have := (div_le_iff₀ (by positivity : 0 < c1 ^ 2)).mp hn
    linarith
  have h4 : 8 / (c1 ^ 2 * (n : ℝ)) ≤ 1 / 128 := by
    rw [div_le_iff₀ hden]
    linarith
  exact h2.trans h4

lemma bound_typ_terms {c1 : ℝ} (hc1 : 0 < c1) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : 1024 / c1 ^ 2 ≤ (n : ℝ)) :
    4 * (n : ℝ) * Real.exp ((Real.log (n : ℝ)) ^ 2 - c1 * (n : ℝ)) ≤ 1 / 16 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog := log_sq_le_half_mul hc1 hn1 hn
  have hexp_le : Real.exp ((Real.log (n : ℝ)) ^ 2 - c1 * (n : ℝ)) ≤
      Real.exp (-(c1 * (n : ℝ) / 2)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hx : 0 < c1 * (n : ℝ) / 2 := by positivity
  have h1 := exp_neg_le_four_div_sq hx
  have h2 : 4 * (n : ℝ) * Real.exp ((Real.log (n : ℝ)) ^ 2 - c1 * (n : ℝ)) ≤
      4 * (n : ℝ) * (4 / (c1 * (n : ℝ) / 2) ^ 2) := by
    have hstep : 4 * (n : ℝ) * Real.exp ((Real.log (n : ℝ)) ^ 2 - c1 * (n : ℝ)) ≤
        4 * (n : ℝ) * Real.exp (-(c1 * (n : ℝ) / 2)) := by
      apply mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hstep2 : 4 * (n : ℝ) * Real.exp (-(c1 * (n : ℝ) / 2)) ≤
        4 * (n : ℝ) * (4 / (c1 * (n : ℝ) / 2) ^ 2) := by
      apply mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa [neg_div] using h1
    linarith
  have h3 : 4 * (n : ℝ) * (4 / (c1 * (n : ℝ) / 2) ^ 2) =
      64 / (c1 ^ 2 * (n : ℝ)) := by
    field_simp
    ring
  rw [h3] at h2
  have hden : 0 < c1 ^ 2 * (n : ℝ) := by positivity
  have hc1n : 1024 ≤ c1 ^ 2 * (n : ℝ) := by
    have := (div_le_iff₀ (by positivity : 0 < c1 ^ 2)).mp hn
    linarith
  have h4 : 64 / (c1 ^ 2 * (n : ℝ)) ≤ 1 / 16 := by
    rw [div_le_iff₀ hden]
    linarith
  exact h2.trans h4

lemma bound_reg_terms {c2 : ℝ} (hc2 : 0 < c2) (hc2le : c2 ≤ 1) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : 10 / c2 ≤ (n : ℝ)) :
    2 * (4 : ℝ) ^ n * Real.exp (-(c2 * (n : ℝ) ^ 2)) ≤ 1 / 3 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hc2n : 10 ≤ c2 * (n : ℝ) := by
    have := (div_le_iff₀ hc2).mp hn
    linarith
  have hc2n2 : 10 ≤ c2 * (n : ℝ) ^ 2 := by
    have h1 : c2 * (n : ℝ) * 1 ≤ c2 * (n : ℝ) * (n : ℝ) := by
      exact mul_le_mul_of_nonneg_left hn1' (by positivity)
    have h2 : c2 * (n : ℝ) * (n : ℝ) = c2 * (n : ℝ) ^ 2 := by ring
    nlinarith
  have h4 := four_pow_le_exp_three_mul n
  have h1 : 2 * (4 : ℝ) ^ n * Real.exp (-(c2 * (n : ℝ) ^ 2)) ≤
      2 * Real.exp (3 * (n : ℝ) - c2 * (n : ℝ) ^ 2) := by
    have hstep : (4 : ℝ) ^ n * Real.exp (-(c2 * (n : ℝ) ^ 2)) ≤
        Real.exp (3 * (n : ℝ)) * Real.exp (-(c2 * (n : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    have hcomb : Real.exp (3 * (n : ℝ)) * Real.exp (-(c2 * (n : ℝ) ^ 2)) =
        Real.exp (3 * (n : ℝ) - c2 * (n : ℝ) ^ 2) := by
      rw [← Real.exp_add]
      congr 1
    nlinarith
  have hlin : 3 * (n : ℝ) - c2 * (n : ℝ) ^ 2 ≤ -(c2 * (n : ℝ) ^ 2 / 2) := by
    nlinarith
  have hexp_le : Real.exp (3 * (n : ℝ) - c2 * (n : ℝ) ^ 2) ≤
      Real.exp (-(c2 * (n : ℝ) ^ 2 / 2)) := Real.exp_le_exp.mpr hlin
  have hx : 0 < c2 * (n : ℝ) ^ 2 / 2 := by
    have : 0 < c2 * (n : ℝ) ^ 2 := by nlinarith
    linarith
  have h5 := exp_neg_le_four_div_sq hx
  have h6 : 2 * Real.exp (3 * (n : ℝ) - c2 * (n : ℝ) ^ 2) ≤
      2 * Real.exp (-(c2 * (n : ℝ) ^ 2 / 2)) := by
    apply mul_le_mul_of_nonneg_left hexp_le (by norm_num)
  have h7 : 2 * Real.exp (-(c2 * (n : ℝ) ^ 2 / 2)) ≤
      32 / (c2 * (n : ℝ) ^ 2) ^ 2 := by
    have hstep : 2 * Real.exp (-(c2 * (n : ℝ) ^ 2 / 2)) ≤
        2 * (4 / (c2 * (n : ℝ) ^ 2 / 2) ^ 2) := by
      apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
      simpa [neg_div] using h5
    have hsimp : 2 * (4 / (c2 * (n : ℝ) ^ 2 / 2) ^ 2) =
        32 / (c2 * (n : ℝ) ^ 2) ^ 2 := by
      field_simp
      ring
    linarith
  have hsq : (10 : ℝ) ≤ c2 * (n : ℝ) ^ 2 := hc2n2
  have hden : 0 < (c2 * (n : ℝ) ^ 2) ^ 2 := by nlinarith
  have h8 : 32 / (c2 * (n : ℝ) ^ 2) ^ 2 ≤ 1 / 3 := by
    rw [div_le_iff₀ hden]
    nlinarith
  linarith

/-! ### The deviation events and their total cost -/

/-- Cost of a deviation event `(A, t)` in the union bound. -/
noncomputable def eventCost (ρ : ℝ) (i : Finset (Finset V) × ℝ) : ℝ :=
  2 * Real.exp (- i.2 ^ 2 / (4 * (ρ * ((i.1).card : ℝ) + i.2)))

lemma eventCost_nonneg (ρ : ℝ) (i : Finset (Finset V) × ℝ) : 0 ≤ eventCost ρ i := by
  unfold eventCost
  exact mul_nonneg (by norm_num) (Real.exp_pos _).le

/-- Degree events `(degEdges G v, t)`. -/
noncomputable def degEvents (G : Finset (Finset V)) (t : ℝ) : Finset (Finset (Finset V) × ℝ) :=
  (Finset.univ : Finset V).image (fun v => (degEdges G v, t))

/-- Typicality events for `Fam` in `G'`. -/
noncomputable def typEvents (G' : Finset (Finset V)) (Fam : Finset (Finset V)) (t : ℝ) :
    Finset (Finset (Finset V) × ℝ) :=
  (Fam ×ˢ (Finset.univ : Finset V)).image
      (fun q => (nbrEdges G' q.2 q.1, t)) ∪
    (Fam ×ˢ (Finset.univ : Finset V)).image
      (fun q => (nbrEdges G' q.2 (Finset.univ \ q.1), t))

/-- Index set of regular pairs `(S, T)`. -/
noncomputable def regIndex (n : ℕ) (ξ : ℝ) : Finset (Finset V × Finset V) :=
  ((Finset.univ : Finset (Finset V)) ×ˢ (Finset.univ : Finset (Finset V))).filter
    (fun q => Disjoint q.1 q.2 ∧ ξ * (n : ℝ) ≤ (q.1.card : ℝ) ∧
      ξ * (n : ℝ) ≤ (q.2.card : ℝ))

/-- Regularity events `(crossEdges G' S T, ξ |S| |T|)`. -/
noncomputable def regEvents (G' : Finset (Finset V)) (n : ℕ) (ξ : ℝ) :
    Finset (Finset (Finset V) × ℝ) :=
  (regIndex (V := V) n ξ).image
    (fun q => (crossEdges G' q.1 q.2, ξ * (q.1.card : ℝ) * (q.2.card : ℝ)))

/-- All deviation events used in the proof of Proposition 10.3. -/
noncomputable def allEvents (G G' : Finset (Finset V)) (Fam : Finset (Finset V)) (n : ℕ) (ξ : ℝ) :
    Finset (Finset (Finset V) × ℝ) :=
  (degEvents G (ξ * (n : ℝ)) ∪ typEvents G' Fam (ξ * (n : ℝ))) ∪ regEvents G' n ξ

/-- Tail bound for an event whose defining edge set has size `m ≤ n`. -/
lemma exp_tail_le_of_le {ρ ξ m n : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) (hm0 : 0 ≤ m)
    (hmn : m ≤ n) (hn : 0 < n) :
    Real.exp (- (ξ * n) ^ 2 / (4 * (ρ * m + ξ * n)))
      ≤ Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * n) := by
  apply Real.exp_le_exp.mpr
  have hden_pos : 0 < 4 * (ρ * m + ξ * n) := by
    have : 0 < ξ * n := mul_pos hξ hn
    have : 0 ≤ ρ * m := mul_nonneg hρ.le hm0
    nlinarith
  have hden_le : 4 * (ρ * m + ξ * n) ≤ 4 * ((ρ + ξ) * n) := by
    have h1 : ρ * m ≤ ρ * n := mul_le_mul_of_nonneg_left hmn hρ.le
    nlinarith
  have hfrac : ξ ^ 2 / (4 * (ρ + ξ)) * n ≤ (ξ * n) ^ 2 / (4 * (ρ * m + ξ * n)) := by
    rw [le_div_iff₀ hden_pos]
    have heq : ξ ^ 2 / (4 * (ρ + ξ)) * n * (4 * ((ρ + ξ) * n)) = (ξ * n) ^ 2 := by
      field_simp
      ring
    have hle2 : ξ ^ 2 / (4 * (ρ + ξ)) * n * (4 * (ρ * m + ξ * n)) ≤
        ξ ^ 2 / (4 * (ρ + ξ)) * n * (4 * ((ρ + ξ) * n)) := by
      apply mul_le_mul_of_nonneg_left hden_le
      positivity
    linarith
  rw [neg_div]
  simpa [neg_mul] using neg_le_neg hfrac

/-- Tail bound for a regularity event between sets of size at least `ξ n`. -/
lemma exp_tail_reg_le {ρ ξ m S T n : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hξ : 0 < ξ)
    (hξ1 : ξ < 1) (hn : 0 < n) (hm0 : 0 ≤ m) (hm : m ≤ S * T)
    (hS : ξ * n ≤ S) (hT : ξ * n ≤ T) :
    Real.exp (- (ξ * S * T) ^ 2 / (4 * (ρ * m + ξ * S * T)))
      ≤ Real.exp (- (ξ ^ 4 / 8 * n ^ 2)) := by
  apply Real.exp_le_exp.mpr
  have hξn : 0 < ξ * n := mul_pos hξ hn
  have hSpos : 0 < S := by linarith
  have hTpos : 0 < T := by linarith
  have hSTpos : 0 < S * T := mul_pos hSpos hTpos
  have hden_pos : 0 < 4 * (ρ * m + ξ * S * T) := by
    have h1 : 0 ≤ ρ * m := mul_nonneg hρ.le hm0
    have h2 : 0 < ξ * S * T := by positivity
    nlinarith
  have hden_le : 4 * (ρ * m + ξ * S * T) ≤ 8 * (S * T) := by
    have h1 : ρ * m ≤ S * T := by
      have hρm : ρ * m ≤ ρ * (S * T) := mul_le_mul_of_nonneg_left hm hρ.le
      nlinarith
    have h2 : ξ * S * T ≤ S * T := by nlinarith
    nlinarith
  have hfrac : ξ ^ 4 / 8 * n ^ 2 ≤ (ξ * S * T) ^ 2 / (4 * (ρ * m + ξ * S * T)) := by
    rw [le_div_iff₀ hden_pos]
    have hSTge : ξ ^ 2 * n ^ 2 ≤ S * T := by
      have h := mul_le_mul hS hT (by positivity) (by positivity : 0 ≤ S)
      nlinarith
    have hbig : ξ ^ 4 / 8 * n ^ 2 * (8 * (S * T)) ≤ (ξ * S * T) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hSTge
        (by positivity : 0 ≤ ξ ^ 2 * S * T)
      nlinarith [hmul, hSTpos]
    have hmul2 := mul_le_mul_of_nonneg_left hden_le
      (by positivity : 0 ≤ ξ ^ 4 / 8 * n ^ 2)
    linarith
  rw [neg_div]
  simpa [neg_mul] using neg_le_neg hfrac

lemma degEvents_cost_le (G : Finset (Finset V)) (hG2 : ∀ e ∈ G, e.card = 2)
    {ρ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) {n : ℕ} (hn1 : 1 ≤ n)
    (hcard : Fintype.card V = n) :
    ∑ i ∈ degEvents (V := V) G (ξ * (n : ℝ)), eventCost ρ i ≤
      2 * (n : ℝ) * Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsum_img := sum_image_le' (f := fun v : V => (degEdges G v, ξ * (n : ℝ)))
    (s := (Finset.univ : Finset V)) (g := eventCost ρ)
    (fun a _ => eventCost_nonneg ρ _)
  refine hsum_img.trans ?_
  have hper : ∀ v : V, eventCost ρ (degEdges G v, ξ * (n : ℝ)) ≤
      2 * Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) := by
    intro v
    have hm_le_nat : (degEdges G v).card ≤ Fintype.card V := degEdges_card_le hG2 v
    rw [hcard] at hm_le_nat
    have hm_le : ((degEdges G v).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_nat
    have hm0 : 0 ≤ ((degEdges G v).card : ℝ) := Nat.cast_nonneg _
    have h := exp_tail_le_of_le hρ hξ hm0 hm_le hn0
    unfold eventCost
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
    simpa [mul_assoc] using this
  calc ∑ v : V, eventCost ρ (degEdges G v, ξ * (n : ℝ))
      ≤ ∑ _v : V, 2 * Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) :=
        Finset.sum_le_sum (fun v _ => hper v)
    _ = (n : ℝ) * (2 * Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, hcard]
        simp [nsmul_eq_mul]
    _ = 2 * (n : ℝ) * Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) := by ring

lemma typEvents_cost_le (G' : Finset (Finset V)) (Fam : Finset (Finset V))
    {ρ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) {n : ℕ} (hn1 : 1 ≤ n)
    (hcard : Fintype.card V = n) :
    ∑ i ∈ typEvents (V := V) G' Fam (ξ * (n : ℝ)), eventCost ρ i ≤
      4 * (Fam.card : ℝ) * (n : ℝ) *
        Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnonneg : ∀ a ∈ Fam ×ˢ (Finset.univ : Finset V),
      0 ≤ eventCost ρ ((fun q : Finset V × V => (nbrEdges G' q.2 q.1, ξ * (n : ℝ))) a) := by
    intro a _
    exact eventCost_nonneg ρ _
  have hsum1 := sum_image_le'
    (f := fun q : Finset V × V => (nbrEdges G' q.2 q.1, ξ * (n : ℝ)))
    (s := Fam ×ˢ (Finset.univ : Finset V)) (g := eventCost ρ) hnonneg
  have hnonneg2 : ∀ a ∈ Fam ×ˢ (Finset.univ : Finset V),
      0 ≤ eventCost ρ ((fun q : Finset V × V =>
        (nbrEdges G' q.2 (Finset.univ \ q.1), ξ * (n : ℝ))) a) := by
    intro a _
    exact eventCost_nonneg ρ _
  have hsum2 := sum_image_le'
    (f := fun q : Finset V × V => (nbrEdges G' q.2 (Finset.univ \ q.1), ξ * (n : ℝ)))
    (s := Fam ×ˢ (Finset.univ : Finset V)) (g := eventCost ρ) hnonneg2
  have hunion := sum_union_le (f := eventCost ρ) (s :=
      (Fam ×ˢ (Finset.univ : Finset V)).image
        (fun q : Finset V × V => (nbrEdges G' q.2 q.1, ξ * (n : ℝ))))
    (t := (Fam ×ˢ (Finset.univ : Finset V)).image
        (fun q : Finset V × V => (nbrEdges G' q.2 (Finset.univ \ q.1), ξ * (n : ℝ))))
    (fun x _ => eventCost_nonneg ρ x)
  have hper : ∀ q : Finset V × V, q ∈ Fam ×ˢ (Finset.univ : Finset V) →
      eventCost ρ (nbrEdges G' q.2 q.1, ξ * (n : ℝ)) ≤
        2 * Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) ∧
      eventCost ρ (nbrEdges G' q.2 (Finset.univ \ q.1), ξ * (n : ℝ)) ≤
        2 * Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) := by
    intro q _
    constructor
    · have hm_le_nat : (nbrEdges G' q.2 q.1).card ≤ q.1.card := nbrEdges_card_le G' q.2 q.1
      have hq1 : q.1.card ≤ Fintype.card V := Finset.card_le_univ q.1
      rw [hcard] at hq1
      have hm_le : ((nbrEdges G' q.2 q.1).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hm_le_nat.trans hq1
      have hm0 : 0 ≤ ((nbrEdges G' q.2 q.1).card : ℝ) := Nat.cast_nonneg _
      have h := exp_tail_le_of_le hρ hξ hm0 hm_le hn0
      unfold eventCost
      have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
      simpa [mul_assoc] using this
    · have hm_le_nat : (nbrEdges G' q.2 (Finset.univ \ q.1)).card ≤
          (Finset.univ \ q.1).card := nbrEdges_card_le G' q.2 _
      have hq1 : (Finset.univ \ q.1).card ≤ Fintype.card V := Finset.card_le_univ _
      rw [hcard] at hq1
      have hm_le : ((nbrEdges G' q.2 (Finset.univ \ q.1)).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hm_le_nat.trans hq1
      have hm0 : 0 ≤ ((nbrEdges G' q.2 (Finset.univ \ q.1)).card : ℝ) := Nat.cast_nonneg _
      have h := exp_tail_le_of_le hρ hξ hm0 hm_le hn0
      unfold eventCost
      have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
      simpa [mul_assoc] using this
  have hsum_both :
      (∑ q ∈ Fam ×ˢ (Finset.univ : Finset V),
          eventCost ρ (nbrEdges G' q.2 q.1, ξ * (n : ℝ))) +
        ∑ q ∈ Fam ×ˢ (Finset.univ : Finset V),
          eventCost ρ (nbrEdges G' q.2 (Finset.univ \ q.1), ξ * (n : ℝ))
      ≤ 2 * ((Fam.card : ℝ) * (n : ℝ) *
          (2 * Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)))) := by
    have hs1 : ∑ q ∈ Fam ×ˢ (Finset.univ : Finset V),
          eventCost ρ (nbrEdges G' q.2 q.1, ξ * (n : ℝ)) ≤
        (Fam.card : ℝ) * (n : ℝ) *
          (2 * Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ))) := by
      calc ∑ q ∈ Fam ×ˢ (Finset.univ : Finset V),
            eventCost ρ (nbrEdges G' q.2 q.1, ξ * (n : ℝ))
          ≤ ∑ _q ∈ Fam ×ˢ (Finset.univ : Finset V),
              2 * Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) := by
            apply Finset.sum_le_sum
            intro q hq
            exact (hper q hq).1
        _ = (Fam.card : ℝ) * (n : ℝ) *
              (2 * Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_product, Finset.card_univ, hcard]
            simp [nsmul_eq_mul]
    have hs2 : ∑ q ∈ Fam ×ˢ (Finset.univ : Finset V),
          eventCost ρ (nbrEdges G' q.2 (Finset.univ \ q.1), ξ * (n : ℝ)) ≤
        (Fam.card : ℝ) * (n : ℝ) *
          (2 * Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ))) := by
      calc ∑ q ∈ Fam ×ˢ (Finset.univ : Finset V),
            eventCost ρ (nbrEdges G' q.2 (Finset.univ \ q.1), ξ * (n : ℝ))
          ≤ ∑ _q ∈ Fam ×ˢ (Finset.univ : Finset V),
              2 * Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) := by
            apply Finset.sum_le_sum
            intro q hq
            exact (hper q hq).2
        _ = (Fam.card : ℝ) * (n : ℝ) *
              (2 * Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_product, Finset.card_univ, hcard]
            simp [nsmul_eq_mul]
    linarith
  have hstep : ∑ i ∈ typEvents (V := V) G' Fam (ξ * (n : ℝ)), eventCost ρ i
      ≤ (∑ q ∈ Fam ×ˢ (Finset.univ : Finset V),
            eventCost ρ (nbrEdges G' q.2 q.1, ξ * (n : ℝ))) +
          ∑ q ∈ Fam ×ˢ (Finset.univ : Finset V),
            eventCost ρ (nbrEdges G' q.2 (Finset.univ \ q.1), ξ * (n : ℝ)) :=
    hunion.trans (add_le_add hsum1 hsum2)
  have hfinal : 2 * ((Fam.card : ℝ) * (n : ℝ) *
        (2 * Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)))) =
      4 * (Fam.card : ℝ) * (n : ℝ) *
        Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) := by ring
  exact hstep.trans (hsum_both.trans (le_of_eq hfinal))

lemma regEvents_cost_le (G' : Finset (Finset V))
    (hG'2 : ∀ e ∈ G', e.card = 2)
    {ρ ξ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    {n : ℕ} (hn1 : 1 ≤ n) (hcard : Fintype.card V = n) :
    ∑ i ∈ regEvents (V := V) G' n ξ, eventCost ρ i ≤
      2 * (4 : ℝ) ^ n * Real.exp (- (ξ ^ 4 / 8 * (n : ℝ) ^ 2)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsum_img := sum_image_le'
    (f := fun q : Finset V × Finset V =>
      (crossEdges G' q.1 q.2, ξ * (q.1.card : ℝ) * (q.2.card : ℝ)))
    (s := regIndex (V := V) n ξ) (g := eventCost ρ)
    (fun a _ => eventCost_nonneg ρ _)
  refine hsum_img.trans ?_
  have hper : ∀ q ∈ regIndex (V := V) n ξ,
      eventCost ρ (crossEdges G' q.1 q.2, ξ * (q.1.card : ℝ) * (q.2.card : ℝ)) ≤
        2 * Real.exp (- (ξ ^ 4 / 8 * (n : ℝ) ^ 2)) := by
    intro q hq
    rw [regIndex, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨-, -⟩, hdisj, hS, hT⟩ := hq
    have hm_nat : (crossEdges G' q.1 q.2).card ≤ q.1.card * q.2.card :=
      crossEdges_card_le hG'2 hdisj
    have hm : ((crossEdges G' q.1 q.2).card : ℝ) ≤
        (q.1.card : ℝ) * (q.2.card : ℝ) := by exact_mod_cast hm_nat
    have hm0 : 0 ≤ ((crossEdges G' q.1 q.2).card : ℝ) := Nat.cast_nonneg _
    have h := exp_tail_reg_le hρ hρ1 hξ hξ1 hn0 hm0 hm hS hT
    unfold eventCost
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
    simpa [mul_assoc] using this
  have hcard_reg : ((regIndex (V := V) n ξ).card : ℝ) ≤ (4 : ℝ) ^ n := by
    have hsub : regIndex (V := V) n ξ ⊆
        (Finset.univ : Finset (Finset V)) ×ˢ (Finset.univ : Finset (Finset V)) :=
      Finset.filter_subset _ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_univ, Fintype.card_finset, hcard] at hle
    have hpow : (2 : ℕ) ^ n * 2 ^ n = 4 ^ n := by
      calc (2 : ℕ) ^ n * 2 ^ n = 2 ^ (n + n) := by rw [pow_add]
        _ = 2 ^ (2 * n) := by rw [show n + n = 2 * n by omega]
        _ = ((2 : ℕ) ^ 2) ^ n := pow_mul 2 2 n
        _ = 4 ^ n := by norm_num
    rw [hpow] at hle
    exact_mod_cast hle
  have hsum_le : ∑ q ∈ regIndex (V := V) n ξ,
      eventCost ρ (crossEdges G' q.1 q.2, ξ * (q.1.card : ℝ) * (q.2.card : ℝ)) ≤
      ∑ _q ∈ regIndex (V := V) n ξ, 2 * Real.exp (- (ξ ^ 4 / 8 * (n : ℝ) ^ 2)) :=
    Finset.sum_le_sum hper
  have hsum_const : ∑ _q ∈ regIndex (V := V) n ξ,
      2 * Real.exp (- (ξ ^ 4 / 8 * (n : ℝ) ^ 2)) =
      ((regIndex (V := V) n ξ).card : ℝ) * (2 * Real.exp (- (ξ ^ 4 / 8 * (n : ℝ) ^ 2))) := by
    rw [Finset.sum_const]
    simp [nsmul_eq_mul]
  have h3 : ((regIndex (V := V) n ξ).card : ℝ) * (2 * Real.exp (- (ξ ^ 4 / 8 * (n : ℝ) ^ 2))) ≤
      (4 : ℝ) ^ n * (2 * Real.exp (- (ξ ^ 4 / 8 * (n : ℝ) ^ 2))) := by
    apply mul_le_mul_of_nonneg_right hcard_reg
    positivity
  linarith

lemma events_cost_lt_one (G G' : Finset (Finset V)) (Fam : Finset (Finset V))
    (hG2 : ∀ e ∈ G, e.card = 2) (hG'2 : ∀ e ∈ G', e.card = 2)
    {ρ ξ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    {n : ℕ} (hn1 : 1 ≤ n) (hcard : Fintype.card V = n)
    (hFam : (Fam.card : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)))
    (hAn : 1024 / (ξ ^ 2 / (4 * (ρ + ξ))) ^ 2 ≤ (n : ℝ))
    (hBn : 10 / (ξ ^ 4 / 8) ≤ (n : ℝ)) :
    ∑ i ∈ allEvents (V := V) G G' Fam n ξ, eventCost ρ i < 1 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hc1 : 0 < ξ ^ 2 / (4 * (ρ + ξ)) := by positivity
  have hc2 : 0 < ξ ^ 4 / 8 := by positivity
  have hc2le : ξ ^ 4 / 8 ≤ 1 := by
    have hpow : ξ ^ 4 ≤ 1 := by
      have := pow_le_pow_left₀ hξ.le hξ1.le 4
      simpa using this
    linarith
  have hFam' : (Fam.card : ℝ) ≤ Real.exp ((Real.log (n : ℝ)) ^ 2) := by
    rw [Real.rpow_def_of_pos hnpos] at hFam
    have hsq : Real.log (n : ℝ) * Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ 2 := by ring
    rwa [hsq] at hFam
  have hdeg := degEvents_cost_le G hG2 hρ hξ hn1 hcard
  have htyp := typEvents_cost_le G' Fam hρ hξ hn1 hcard
  have hreg := regEvents_cost_le G' hG'2 hρ hρ1 hξ hξ1 hn1 hcard
  have htyp' : ∑ i ∈ typEvents (V := V) G' Fam (ξ * (n : ℝ)), eventCost ρ i ≤
      4 * (n : ℝ) * Real.exp ((Real.log (n : ℝ)) ^ 2 -
        (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) := by
    refine htyp.trans ?_
    have h1 : 4 * (Fam.card : ℝ) * (n : ℝ) *
          Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) ≤
        4 * Real.exp ((Real.log (n : ℝ)) ^ 2) * (n : ℝ) *
          Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) := by
      have hposn : (0 : ℝ) ≤ (n : ℝ) := hnpos.le
      have hposE : 0 ≤ Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) :=
        (Real.exp_pos _).le
      have hfam4 : 4 * (Fam.card : ℝ) ≤ 4 * Real.exp ((Real.log (n : ℝ)) ^ 2) := by
        linarith
      have := mul_le_mul_of_nonneg_right hfam4 hposn
      have := mul_le_mul_of_nonneg_right this hposE
      linarith
    have h2 : 4 * Real.exp ((Real.log (n : ℝ)) ^ 2) * (n : ℝ) *
          Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) =
        4 * (n : ℝ) * Real.exp ((Real.log (n : ℝ)) ^ 2 -
          (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) := by
      calc 4 * Real.exp ((Real.log (n : ℝ)) ^ 2) * (n : ℝ) *
              Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ))
          = 4 * (n : ℝ) * (Real.exp ((Real.log (n : ℝ)) ^ 2) *
              Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ))) := by ring
        _ = 4 * (n : ℝ) * Real.exp ((Real.log (n : ℝ)) ^ 2 +
              (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ))) := by rw [← Real.exp_add]
        _ = 4 * (n : ℝ) * Real.exp ((Real.log (n : ℝ)) ^ 2 -
              (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) := by
            congr 2
            ring
    exact h1.trans (le_of_eq h2)
  have hbdeg := bound_deg_terms hc1 hn1 hAn
  have hbtyp := bound_typ_terms hc1 hn1 hAn
  have hbreg := bound_reg_terms hc2 hc2le hn1 hBn
  have hun1 := sum_union_le (f := eventCost ρ)
    (s := degEvents (V := V) G (ξ * (n : ℝ)))
    (t := typEvents (V := V) G' Fam (ξ * (n : ℝ)))
    (fun x _ => eventCost_nonneg ρ x)
  have hun2 : ∑ i ∈ allEvents (V := V) G G' Fam n ξ, eventCost ρ i ≤
      (∑ i ∈ degEvents (V := V) G (ξ * (n : ℝ)), eventCost ρ i) +
        (∑ i ∈ typEvents (V := V) G' Fam (ξ * (n : ℝ)), eventCost ρ i) +
        (∑ i ∈ regEvents (V := V) G' n ξ, eventCost ρ i) := by
    unfold allEvents
    have h := sum_union_le (f := eventCost ρ)
      (s := degEvents (V := V) G (ξ * (n : ℝ)) ∪
        typEvents (V := V) G' Fam (ξ * (n : ℝ)))
      (t := regEvents (V := V) G' n ξ)
      (fun x _ => eventCost_nonneg ρ x)
    linarith
  have hbound : (∑ i ∈ degEvents (V := V) G (ξ * (n : ℝ)), eventCost ρ i) +
        (∑ i ∈ typEvents (V := V) G' Fam (ξ * (n : ℝ)), eventCost ρ i) +
        (∑ i ∈ regEvents (V := V) G' n ξ, eventCost ρ i) ≤
      1 / 128 + 1 / 16 + 1 / 3 := by
    have hbdeg' : 2 * (n : ℝ) * Real.exp (- (ξ ^ 2 / (4 * (ρ + ξ))) * (n : ℝ)) ≤
        1 / 128 := by
      simpa [neg_mul] using hbdeg
    linarith [hdeg, htyp', hreg, hbdeg', hbtyp, hbreg]
  have hlt : (1 / 128 + 1 / 16 + 1 / 3 : ℝ) < 1 := by norm_num
  linarith

lemma degEdges_subset (G : Finset (Finset V)) (v : V) : degEdges G v ⊆ G := by
  intro e he
  exact (mem_degEdges.mp he).1

lemma crossEdges_subset (G : Finset (Finset V)) (S T : Finset V) :
    crossEdges G S T ⊆ G := by
  intro e he
  simp only [crossEdges, Finset.mem_filter] at he
  exact he.1

lemma incidentSubgraph_subset (G : Finset (Finset V)) (U : Finset V) :
    incidentSubgraph G U ⊆ G := by
  intro e he
  simp only [incidentSubgraph, Finset.mem_filter] at he
  exact he.1

lemma graphPart_card_two (H : Finset (Finset V)) :
    ∀ e ∈ graphPart H, e.card = 2 := by
  intro e he
  simp only [graphPart, Finset.mem_filter] at he
  exact he.2

lemma cross_inter_eq (G R : Finset (Finset V)) (S T : Finset V) :
    crossEdges G S T ∩ (R ∩ G) = R ∩ crossEdges G S T := by
  ext e
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hc, hr, -⟩
    exact ⟨hr, hc⟩
  · rintro ⟨hr, hc⟩
    exact ⟨hc, hr, crossEdges_subset G S T hc⟩

set_option maxHeartbeats 1000000 in
/-- Proposition 10.3: existence of a pseudorandom reservoir and absorber. -/
theorem prop103 : Prop103Statement := by
  intro ρ ε ξ hρ0 hρ1 hε0 hε1 hξ0 hξ1
  set c1 : ℝ := ξ ^ 2 / (4 * (ρ + ξ)) with hc1def
  set c2 : ℝ := ξ ^ 4 / 8 with hc2def
  have hc1 : 0 < c1 := by rw [hc1def]; positivity
  have hc2 : 0 < c2 := by rw [hc2def]; positivity
  have hN : ∃ N : ℕ, (1 : ℝ) ≤ (N : ℝ) ∧ 1024 / c1 ^ 2 ≤ (N : ℝ) ∧ 10 / c2 ≤ (N : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max (1024 / c1 ^ 2) (10 / c2)))
    refine ⟨N, ?_, ?_, ?_⟩
    · have h : (1 : ℝ) ≤ max 1 (max (1024 / c1 ^ 2) (10 / c2)) := le_max_left _ _
      linarith
    · have h : (1024 / c1 ^ 2) ≤ max 1 (max (1024 / c1 ^ 2) (10 / c2)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    · have h : (10 / c2) ≤ max 1 (max (1024 / c1 ^ 2) (10 / c2)) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
  obtain ⟨N, hN1, hN2, hN3⟩ := hN
  have hNnat : 1 ≤ N := by exact_mod_cast hN1
  refine ⟨N, hNnat, ?_⟩
  intro n hn V instF instD hcard H hlin
  dsimp only
  intro Fam hFam
  have hn1 : 1 ≤ n := le_trans hNnat hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hAn : 1024 / c1 ^ 2 ≤ (n : ℝ) := le_trans hN2 hnN
  have hBn : 10 / c2 ≤ (n : ℝ) := le_trans hN3 hnN
  set G : Finset (Finset V) := graphPart H with hG
  set U : Finset V := highDegVerts G ε n with hU
  set G' : Finset (Finset V) := incidentSubgraph G U with hG'
  have hG2 : ∀ e ∈ G, e.card = 2 := by
    intro e he
    exact graphPart_card_two H e (by rwa [hG] at he)
  have hG'2 : ∀ e ∈ G', e.card = 2 := by
    intro e he
    apply hG2 e
    rw [hG', hG] at *
    exact incidentSubgraph_subset (graphPart H) U he
  have hG'sub : G' ⊆ G := by
    rw [hG', hG]
    exact incidentSubgraph_subset (graphPart H) U
  have hc1eq : c1 = ξ ^ 2 / (4 * (ρ + ξ)) := hc1def
  have hc2eq : c2 = ξ ^ 4 / 8 := hc2def
  have hcost := events_cost_lt_one G G' Fam hG2 hG'2 hρ0 hρ1 hξ0 hξ1 hn1 hcard hFam
    (by rwa [← hc1def]) (by rwa [← hc2def])
  have hIcond : ∀ i ∈ allEvents (V := V) G G' Fam n ξ, i.1 ⊆ G ∧ 0 ≤ i.2 := by
    intro i hi
    unfold allEvents at hi
    rw [Finset.mem_union, Finset.mem_union] at hi
    rcases hi with (hdeg | htyp) | hreg
    · rw [degEvents, Finset.mem_image] at hdeg
      rcases hdeg with ⟨v, -, rfl⟩
      exact ⟨degEdges_subset G v, mul_nonneg hξ0.le (Nat.cast_nonneg n)⟩
    · rw [typEvents, Finset.mem_union] at htyp
      rcases htyp with himg | himg
      · rw [Finset.mem_image] at himg
        rcases himg with ⟨q, -, rfl⟩
        exact ⟨(nbrEdges_subset G' q.2 q.1).trans hG'sub,
          mul_nonneg hξ0.le (Nat.cast_nonneg n)⟩
      · rw [Finset.mem_image] at himg
        rcases himg with ⟨q, -, rfl⟩
        exact ⟨(nbrEdges_subset G' q.2 (Finset.univ \ q.1)).trans hG'sub,
          mul_nonneg hξ0.le (Nat.cast_nonneg n)⟩
    · rw [regEvents, Finset.mem_image] at hreg
      rcases hreg with ⟨q, -, rfl⟩
      exact ⟨(crossEdges_subset G' q.1 q.2).trans hG'sub,
        mul_nonneg (mul_nonneg hξ0.le (Nat.cast_nonneg q.1.card))
          (Nat.cast_nonneg q.2.card)⟩
  obtain ⟨R, hRpow, hRgood⟩ :=
    goodSubset (E := G) (p := ρ) hρ0 hρ1 (allEvents (V := V) G G' Fam n ξ) hIcond
      (by simpa [eventCost] using hcost)
  have hRG : R ⊆ G := Finset.mem_powerset.mp hRpow
  have hdeg_event : ∀ v : V,
      |(((R ∩ degEdges G v).card : ℝ) - ρ * ((degEdges G v).card : ℝ))| ≤ ξ * (n : ℝ) := by
    intro v
    have hmem : (degEdges G v, ξ * (n : ℝ)) ∈
        allEvents (V := V) G G' Fam n ξ := by
      unfold allEvents
      rw [Finset.mem_union, Finset.mem_union]
      left; left
      rw [degEvents, Finset.mem_image]
      exact ⟨v, Finset.mem_univ v, rfl⟩
    exact hRgood (degEdges G v, ξ * (n : ℝ)) hmem
  have htyp_event : ∀ X ∈ Fam, ∀ w : V,
      |(((R ∩ nbrEdges G' w X).card : ℝ) - ρ * ((nbrEdges G' w X).card : ℝ))| ≤
        ξ * (n : ℝ) ∧
      |(((R ∩ nbrEdges G' w (Finset.univ \ X)).card : ℝ) -
          ρ * ((nbrEdges G' w (Finset.univ \ X)).card : ℝ))| ≤ ξ * (n : ℝ) := by
    intro X hX w
    constructor
    · have hmem : (nbrEdges G' w X, ξ * (n : ℝ)) ∈ allEvents (V := V) G G' Fam n ξ := by
        unfold allEvents
        rw [Finset.mem_union, Finset.mem_union]
        left; right
        rw [typEvents, Finset.mem_union]
        left
        rw [Finset.mem_image]
        exact ⟨(X, w), Finset.mem_product.mpr ⟨hX, Finset.mem_univ w⟩, rfl⟩
      exact hRgood (nbrEdges G' w X, ξ * (n : ℝ)) hmem
    · have hmem : (nbrEdges G' w (Finset.univ \ X), ξ * (n : ℝ)) ∈
          allEvents (V := V) G G' Fam n ξ := by
        unfold allEvents
        rw [Finset.mem_union, Finset.mem_union]
        left; right
        rw [typEvents, Finset.mem_union]
        right
        rw [Finset.mem_image]
        exact ⟨(X, w), Finset.mem_product.mpr ⟨hX, Finset.mem_univ w⟩, rfl⟩
      exact hRgood (nbrEdges G' w (Finset.univ \ X), ξ * (n : ℝ)) hmem
  have hreg_event : ∀ S T : Finset V, Disjoint S T → ξ * (n : ℝ) ≤ (S.card : ℝ) →
      ξ * (n : ℝ) ≤ (T.card : ℝ) →
      |(((R ∩ crossEdges G' S T).card : ℝ) - ρ * ((crossEdges G' S T).card : ℝ))| ≤
        ξ * (S.card : ℝ) * (T.card : ℝ) := by
    intro S T hST hS hT
    have hmem : (crossEdges G' S T, ξ * (S.card : ℝ) * (T.card : ℝ)) ∈
        allEvents (V := V) G G' Fam n ξ := by
      unfold allEvents
      rw [Finset.mem_union, Finset.mem_union]
      right
      rw [regEvents, Finset.mem_image]
      refine ⟨(S, T), ?_, rfl⟩
      rw [regIndex, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, hST, hS, hT⟩
    exact hRgood (crossEdges G' S T, ξ * (S.card : ℝ) * (T.card : ℝ)) hmem
  -- Typicality
  have hTyp : IsTypical ρ ξ G' (R ∩ G') Fam := by
    intro X hX w
    constructor
    · have h1 := (htyp_event X hX w).1
      have hcard1 : (nbrs (R ∩ G') w ∩ X).card = (R ∩ nbrEdges G' w X).card := by
        have h := card_nbrs_inter_eq (G := G') (R := R ∩ G') Finset.inter_subset_right hG'2 w X
        rw [inter_inter_of_subset (nbrEdges_subset G' w X)] at h
        exact h
      have hcard2 : (nbrEdges G' w X).card = (nbrs G' w ∩ X).card := by
        have h := card_nbrs_inter_eq (G := G') (R := G') (Finset.Subset.refl G') hG'2 w X
        have h2 : G' ∩ nbrEdges G' w X = nbrEdges G' w X :=
          Finset.inter_eq_right.mpr (nbrEdges_subset G' w X)
        rw [h2] at h
        exact h.symm
      rw [hcard1, ← hcard2]
      simpa [hcard] using h1
    · have h1 := (htyp_event X hX w).2
      have hcard1 : (nbrs (R ∩ G') w \ X).card =
          (R ∩ nbrEdges G' w (Finset.univ \ X)).card := by
        rw [nbrs_sdiff_eq_inter]
        have h := card_nbrs_inter_eq (G := G') (R := R ∩ G') Finset.inter_subset_right hG'2 w
          (Finset.univ \ X)
        rw [inter_inter_of_subset (nbrEdges_subset G' w (Finset.univ \ X))] at h
        exact h
      have hcard2 : (nbrEdges G' w (Finset.univ \ X)).card =
          (nbrs G' w \ X).card := by
        rw [nbrs_sdiff_eq_inter]
        have h := card_nbrs_inter_eq (G := G') (R := G') (Finset.Subset.refl G') hG'2 w
          (Finset.univ \ X)
        have h2 : G' ∩ nbrEdges G' w (Finset.univ \ X) =
            nbrEdges G' w (Finset.univ \ X) :=
          Finset.inter_eq_right.mpr (nbrEdges_subset G' w (Finset.univ \ X))
        rw [h2] at h
        exact h.symm
      rw [hcard1, ← hcard2]
      simpa [hcard] using h1
  -- Upper regularity
  have hUpper : IsUpperRegularIn ρ ξ G' (R ∩ G') := by
    intro S T hST hS hT
    rw [hcard] at hS hT
    have h := hreg_event S T hST hS hT
    have hle : (((R ∩ crossEdges G' S T).card : ℝ) -
        ρ * ((crossEdges G' S T).card : ℝ)) ≤ ξ * (S.card : ℝ) * (T.card : ℝ) :=
      (abs_le.mp h).2
    have hcardcross : crossEdges G' S T ∩ (R ∩ G') = R ∩ crossEdges G' S T :=
      cross_inter_eq G' R S T
    rw [hcardcross]
    linarith
  -- Lower regularity
  have hLower : IsLowerRegularIn ρ ξ G' (R ∩ G') := by
    intro S T hST hS hT
    rw [hcard] at hS hT
    have h := hreg_event S T hST hS hT
    have hge : ρ * ((crossEdges G' S T).card : ℝ) - ξ * (S.card : ℝ) * (T.card : ℝ) ≤
        ((R ∩ crossEdges G' S T).card : ℝ) := by
      have := (abs_le.mp h).1
      linarith
    have hcardcross : crossEdges G' S T ∩ (R ∩ G') = R ∩ crossEdges G' S T :=
      cross_inter_eq G' R S T
    rw [hcardcross]
    exact hge
  -- Absorber
  have hAbs : IsAbsorber ρ ξ ξ ε H.val Fam (R ∩ G') := by
    unfold IsAbsorber
    have hmulti : multiGraphPart H.val = G := by
      rw [multiGraphPart_val_eq_graphPart, hG]
    have hUeq : highDegVerts (multiGraphPart H.val) ε (Fintype.card V) = U := by
      rw [hmulti, hcard, hU]
    have hG'eq : incidentSubgraph (multiGraphPart H.val) U = G' := by
      rw [hmulti, hG']
    simp only [hUeq, hG'eq]
    exact ⟨Finset.inter_subset_right, hTyp, hUpper⟩
  -- Pseudorandom reservoir
  have hRes : IsPseudorandomReservoir ρ ξ ε H Fam R := by
    unfold IsPseudorandomReservoir
    have hUeq : highDegVerts (graphPart H) ε (Fintype.card V) = U := by
      rw [← hG, hcard, hU]
    have hG'eq : incidentSubgraph (graphPart H) U = G' := by
      rw [← hG, hG']
    simp only [hUeq, hG'eq, hcard]
    refine ⟨hRG, ?_, hAbs⟩
    intro v
    have h := hdeg_event v
    have hfilt : R.filter (fun e => v ∈ e) = R ∩ degEdges G v := by
      rw [inter_degEdges_eq hRG v]
    have hfiltG : G.filter (fun e => v ∈ e) = degEdges G v := rfl
    rw [finsetDeg, finsetDeg, hfilt, hfiltG]
    exact h
  refine ⟨R, hRG, ?_, hLower, hRes⟩
  exact hAbs
