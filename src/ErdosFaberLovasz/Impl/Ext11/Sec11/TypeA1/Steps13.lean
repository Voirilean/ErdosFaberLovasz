import Mathlib
import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11A1

/-!
# Section 11 (Case A1, Steps 1--3): `A1Data`

This file proves `chain_a1Data`, establishing `Chain A1Data` from `Sec10Bundle`
(specifically `Prop103Statement`).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Steps13

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Sec11A1

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma finsetDeg_graphPart_eq_card_nbrs (H : Finset (Finset V)) (v : V) :
    finsetDeg (graphPart H) v = (nbrs (graphPart H) v).card := by
  classical
  unfold finsetDeg nbrs
  symm
  refine Finset.card_bij (fun u _ => ({v, u} : Finset V)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.2.2, Finset.mem_insert_self v {u}⟩
  · intro u1 hu1 u2 hu2 hEq
    dsimp only at hEq
    rw [Finset.mem_filter] at hu1 hu2
    have hmem : u1 ∈ ({v, u2} : Finset V) := by
      rw [← hEq]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact (hu1.2.1 rfl).elim
    · rfl
  · intro e he
    rw [Finset.mem_filter] at he
    have he2 : e.card = 2 := (Finset.mem_filter.mp he.1).2
    have hcard_erase : (e.erase v).card = 1 := by
      rw [Finset.card_erase_of_mem he.2, he2]
    rcases Finset.card_eq_one.mp hcard_erase with ⟨u, hu⟩
    have hu_mem : u ∈ e.erase v := by rw [hu]; simp
    have huv : u ≠ v := (Finset.mem_erase.mp hu_mem).1
    have hue : u ∈ e := (Finset.mem_erase.mp hu_mem).2
    have he_eq : ({v, u} : Finset V) = e := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact he.2
        · exact hue
      · intro hx
        by_cases hxv : x = v
        · exact Or.inl hxv
        · right
          have hx_er : x ∈ e.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
          rw [hu, Finset.mem_singleton] at hx_er
          exact hx_er
    refine ⟨u, ?_, he_eq⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ u, huv, ?_⟩
    rw [he_eq]
    exact he.1

/-- Claim 1 (1.1): every edge intersecting `U` has size at most `ε1 * n`. -/
private lemma claim1_1 {n : ℕ} (hn : Fintype.card V = n)
    {p : EFLParams} (h2_le : (2 : ℝ) ≤ p.ε1 * (n : ℝ))
    {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    (e : Finset V) (he : e ∈ H) (hinter : (e ∩ a1U p n H).Nonempty) :
    (e.card : ℝ) ≤ p.ε1 * (n : ℝ) := by
  classical
  by_cases hcard2 : e.card = 2
  · rw [hcard2]
    exact_mod_cast h2_le
  · rcases hinter with ⟨v, hv⟩
    rw [Finset.mem_inter] at hv
    have hve : v ∈ e := hv.1
    have hvU : v ∈ a1U p n H := hv.2
    have hdeg_ge : (1 - p.ε1) * (n : ℝ) ≤ (finsetDeg (graphPart H) v : ℝ) := by
      unfold a1U highDegVerts at hvU
      exact (Finset.mem_filter.mp hvU).2
    have hdisj : Disjoint (e.erase v) (nbrs (graphPart H) v) := by
      rw [Finset.disjoint_left]
      intro u hu_er hu_nbr
      have huv : u ≠ v := (Finset.mem_erase.mp hu_er).1
      have hue : u ∈ e := (Finset.mem_erase.mp hu_er).2
      rw [nbrs, Finset.mem_filter] at hu_nbr
      have hfG : ({v, u} : Finset V) ∈ graphPart H := hu_nbr.2.2
      have hfH : ({v, u} : Finset V) ∈ H := (Finset.mem_filter.mp hfG).1
      have hf_card : ({v, u} : Finset V).card = 2 := (Finset.mem_filter.mp hfG).2
      have hne : e ≠ ({v, u} : Finset V) := by
        intro hEq
        apply hcard2
        rw [hEq, hf_card]
      have hsub : ({v, u} : Finset V) ⊆ e ∩ ({v, u} : Finset V) := by
        intro x hx
        rw [Finset.mem_inter]
        refine ⟨?_, hx⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hve
        · exact hue
      have hle1 : (e ∩ ({v, u} : Finset V)).card ≤ 1 := hlin he hfH hne
      have hge2 : 2 ≤ (e ∩ ({v, u} : Finset V)).card := by
        rw [← hf_card]
        exact Finset.card_le_card hsub
      omega
    have hsub_univ : (e.erase v) ∪ (nbrs (graphPart H) v) ⊆ Finset.univ.erase v := by
      intro u hu
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ u⟩
      rw [Finset.mem_union] at hu
      rcases hu with hu | hu
      · exact (Finset.mem_erase.mp hu).1
      · exact (Finset.mem_filter.mp hu).2.1
    have hcard_sum : (e.erase v).card + (nbrs (graphPart H) v).card ≤ n - 1 := by
      calc (e.erase v).card + (nbrs (graphPart H) v).card
          = ((e.erase v) ∪ (nbrs (graphPart H) v)).card :=
              (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub_univ
        _ = n - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn]
    have hcard_e : e.card + finsetDeg (graphPart H) v ≤ n := by
      rw [finsetDeg_graphPart_eq_card_nbrs]
      have h1 : 1 ≤ e.card := Finset.card_pos.mpr ⟨v, hve⟩
      have h2 : (e.erase v).card = e.card - 1 := Finset.card_erase_of_mem hve
      have h3 : 1 ≤ n := by
        rw [← hn]
        exact Fintype.card_pos_iff.mpr ⟨v⟩
      omega
    have hcard_e_real : (e.card : ℝ) + (finsetDeg (graphPart H) v : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hcard_e
    linarith

/-- Claim 1 (1.2): every small edge meets at most `2 * r1 * n / r0` large edges. -/
private lemma claim1_2 {n : ℕ} (hn : Fintype.card V = n)
    {p : EFLParams} (hr0 : 1 ≤ p.r0)
    {H : Finset (Finset V)} (hlin : IsLinearHypergraph H)
    (e : Finset V) (he_card : e.card ≤ p.r1) :
    ((Finset.univ.filter (fun f : Finset V =>
        f ∈ H ∧ p.r0 < f.card ∧ (e ∩ f).Nonempty)).card : ℝ) ≤
      2 * (p.r1 : ℝ) * (n : ℝ) / (p.r0 : ℝ) := by
  classical
  let F := Finset.univ.filter (fun f : Finset V => f ∈ H ∧ p.r0 < f.card ∧ (e ∩ f).Nonempty)
  have hF_sub : F ⊆ e.biUnion (fun v => H.filter (fun f => p.r0 < f.card ∧ v ∈ f)) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rcases hf.2.2.2 with ⟨v, hv⟩
    rw [Finset.mem_inter] at hv
    exact Finset.mem_biUnion.mpr ⟨v, hv.1, Finset.mem_filter.mpr ⟨hf.2.1, hf.2.2.1, hv.2⟩⟩
  have hper_v : ∀ v ∈ e,
      (H.filter (fun f => p.r0 < f.card ∧ v ∈ f)).card * p.r0 ≤ n := by
    intro v _
    let Fv := H.filter (fun f => p.r0 < f.card ∧ v ∈ f)
    have hdisj : Set.PairwiseDisjoint (Fv : Set (Finset V)) (fun f => f.erase v) := by
      intro f1 hf1 f2 hf2 hne
      rw [Finset.mem_coe, Finset.mem_filter] at hf1 hf2
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu1 hu2
      have huv : u ≠ v := (Finset.mem_erase.mp hu1).1
      have hsub : ({v, u} : Finset V) ⊆ f1 ∩ f2 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_inter]
        rcases hx with rfl | rfl
        · exact ⟨hf1.2.2, hf2.2.2⟩
        · exact ⟨(Finset.mem_erase.mp hu1).2, (Finset.mem_erase.mp hu2).2⟩
      have hle1 : (f1 ∩ f2).card ≤ 1 := hlin hf1.1 hf2.1 hne
      have hge2 : 2 ≤ (f1 ∩ f2).card := by
        have hpair : ({v, u} : Finset V).card = 2 := Finset.card_pair huv.symm
        rw [← hpair]
        exact Finset.card_le_card hsub
      omega
    have hsum_le : ∑ f ∈ Fv, p.r0 ≤ ∑ f ∈ Fv, (f.erase v).card := by
      refine Finset.sum_le_sum ?_
      intro f hf
      rw [Finset.mem_filter] at hf
      rw [Finset.card_erase_of_mem hf.2.2]
      omega
    have hbiUnion_card : (Fv.biUnion (fun f => f.erase v)).card = ∑ f ∈ Fv, (f.erase v).card :=
      Finset.card_biUnion hdisj
    have hbiUnion_le : (Fv.biUnion (fun f => f.erase v)).card ≤ n := by
      rw [← hn]
      exact Finset.card_le_univ _
    calc Fv.card * p.r0 = ∑ _f ∈ Fv, p.r0 := by simp
      _ ≤ ∑ f ∈ Fv, (f.erase v).card := hsum_le
      _ = (Fv.biUnion (fun f => f.erase v)).card := hbiUnion_card.symm
      _ ≤ n := hbiUnion_le
  have hF_nat : F.card * p.r0 ≤ p.r1 * n := by
    calc F.card * p.r0
        ≤ (e.biUnion (fun v => H.filter (fun f => p.r0 < f.card ∧ v ∈ f))).card * p.r0 :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hF_sub)
      _ ≤ (∑ v ∈ e, (H.filter (fun f => p.r0 < f.card ∧ v ∈ f)).card) * p.r0 :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ v ∈ e, (H.filter (fun f => p.r0 < f.card ∧ v ∈ f)).card * p.r0 :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _v ∈ e, n := Finset.sum_le_sum (fun v hv => hper_v v hv)
      _ = e.card * n := by simp
      _ ≤ p.r1 * n := Nat.mul_le_mul_right _ he_card
  have hr0_pos : (0 : ℝ) < (p.r0 : ℝ) := by exact_mod_cast (by omega : 0 < p.r0)
  rw [le_div_iff₀ hr0_pos]
  have hF_real : (F.card : ℝ) * (p.r0 : ℝ) ≤ (p.r1 : ℝ) * (n : ℝ) := by
    exact_mod_cast hF_nat
  have hnonneg : (0 : ℝ) ≤ (p.r1 : ℝ) * (n : ℝ) := by positivity
  linarith

omit [Fintype V] in
/-- Linear-hypergraph inclusion-exclusion lower bound on union size:
`∑ e ∈ E, |e| ≤ |⋃ E| + |E|^2`. -/
private lemma linear_sum_card_le (E : Finset (Finset V))
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1) :
    ∑ e ∈ E, e.card ≤ (E.biUnion id).card + E.card * E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hlin_s : ∀ e ∈ s, ∀ f ∈ s, e ≠ f → (e ∩ f).card ≤ 1 := by
      intro e he f hf hne
      exact hlin e (Finset.mem_insert_of_mem he) f (Finset.mem_insert_of_mem hf) hne
    have hih := ih hlin_s
    have hbi : (insert a s).biUnion id = a ∪ s.biUnion id := by
      simp [Finset.biUnion_insert]
    have hinter_eq : a ∩ s.biUnion id = s.biUnion (fun b => a ∩ b) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨hxa, b, hbs, hxb⟩
        exact ⟨b, hbs, hxa, hxb⟩
      · rintro ⟨b, hbs, hxa, hxb⟩
        exact ⟨hxa, b, hbs, hxb⟩
    have hinter_le : (a ∩ s.biUnion id).card ≤ s.card := by
      rw [hinter_eq]
      calc (s.biUnion (fun b => a ∩ b)).card
          ≤ ∑ b ∈ s, (a ∩ b).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ s, 1 := by
            refine Finset.sum_le_sum ?_
            intro b hb
            have hne : a ≠ b := fun hEq => has (hEq ▸ hb)
            exact hlin a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) hne
        _ = s.card := by simp
    have hunion := Finset.card_union_add_card_inter a (s.biUnion id)
    rw [Finset.sum_insert has, Finset.card_insert_of_not_mem has, hbi]
    nlinarith

/-- Every vertex of degree `n - 1` in a linear hypergraph `H` with edge sizes `≥ 2`
has all incident edges of size `2`, hence degree `n - 1` in `graphPart H`. -/
private lemma degEqVerts_subset_graphPart {n : ℕ} (hn : Fintype.card V = n)
    {H : Finset (Finset V)} (hlin : IsLinearHypergraph H) (hge2 : ∀ e ∈ H, 2 ≤ e.card) :
    degEqVerts H (n - 1) ⊆ degEqVerts (graphPart H) (n - 1) := by
  classical
  intro v hv
  rw [degEqVerts, Finset.mem_filter] at hv ⊢
  refine ⟨Finset.mem_univ v, ?_⟩
  let Iv := H.filter (fun e => v ∈ e)
  have hIv_card : Iv.card = n - 1 := hv.2
  have hdisj : Set.PairwiseDisjoint (Iv : Set (Finset V)) (fun e => e.erase v) := by
    intro e1 he1 e2 he2 hne
    rw [Finset.mem_coe, Finset.mem_filter] at he1 he2
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu1 hu2
    have huv : u ≠ v := (Finset.mem_erase.mp hu1).1
    have hsub : ({v, u} : Finset V) ⊆ e1 ∩ e2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_inter]
      rcases hx with rfl | rfl
      · exact ⟨he1.2, he2.2⟩
      · exact ⟨(Finset.mem_erase.mp hu1).2, (Finset.mem_erase.mp hu2).2⟩
    have hle1 : (e1 ∩ e2).card ≤ 1 := hlin he1.1 he2.1 hne
    have hge2' : 2 ≤ (e1 ∩ e2).card := by
      have hpair : ({v, u} : Finset V).card = 2 := Finset.card_pair huv.symm
      rw [← hpair]
      exact Finset.card_le_card hsub
    omega
  have hge1 : ∀ e ∈ Iv, 1 ≤ (e.erase v).card := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [Finset.card_erase_of_mem he.2]
    have := hge2 e he.1
    omega
  have hsub_er : Iv.biUnion (fun e => e.erase v) ⊆ Finset.univ.erase v := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨e, _, hue⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hue).1, Finset.mem_univ u⟩
  have hsum_le : ∑ e ∈ Iv, (e.erase v).card ≤ ∑ _e ∈ Iv, 1 := by
    calc ∑ e ∈ Iv, (e.erase v).card
        = (Iv.biUnion (fun e => e.erase v)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub_er
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn]
      _ = Iv.card := hIv_card.symm
      _ = ∑ _e ∈ Iv, 1 := by simp
  have hsum_ge : ∑ _e ∈ Iv, 1 ≤ ∑ e ∈ Iv, (e.erase v).card := Finset.sum_le_sum hge1
  have hsum_eq : ∑ _e ∈ Iv, 1 = ∑ e ∈ Iv, (e.erase v).card := le_antisymm hsum_ge hsum_le
  have hall1 : ∀ e ∈ Iv, (e.erase v).card = 1 := by
    intro e he
    have := (Finset.sum_eq_sum_iff_of_le hge1).mp hsum_eq e he
    exact this.symm
  have hfilter_eq : (graphPart H).filter (fun e => v ∈ e) = Iv := by
    ext e
    simp only [Iv, graphPart, Finset.mem_filter]
    constructor
    · rintro ⟨⟨heH, _⟩, hve⟩
      exact ⟨heH, hve⟩
    · rintro ⟨heH, hve⟩
      refine ⟨⟨heH, ?_⟩, hve⟩
      have h1 := hall1 e (Finset.mem_filter.mpr ⟨heH, hve⟩)
      rw [Finset.card_erase_of_mem hve] at h1
      have := hge2 e heH
      omega
  unfold finsetDeg
  rw [hfilter_eq, hIv_card]

private lemma card_a1Fam_le {p : EFLParams} {n : ℕ}
    (H : Finset (Finset V)) (φ : {e // e ∈ a1S0 p H} → Fin n) :
    (a1Fam p n H φ).card ≤ 2 + 2 * n := by
  classical
  unfold a1Fam
  calc ({highDegVerts (graphPart H) p.ε1 n, (Finset.univ : Finset V)} ∪
          (Finset.univ : Finset (Fin n)).biUnion
            (fun i => ({highDegVerts (graphPart H) p.ε1 n ∪ cover (H.filter (fun e => p.r1 < e.card)) φ i,
                        highDegVerts (graphPart H) p.ε1 n \ cover (H.filter (fun e => p.r1 < e.card)) φ i} : Finset (Finset V)))).card
      ≤ ({highDegVerts (graphPart H) p.ε1 n, (Finset.univ : Finset V)} : Finset (Finset V)).card +
        ((Finset.univ : Finset (Fin n)).biUnion
            (fun i => ({highDegVerts (graphPart H) p.ε1 n ∪ cover (H.filter (fun e => p.r1 < e.card)) φ i,
                        highDegVerts (graphPart H) p.ε1 n \ cover (H.filter (fun e => p.r1 < e.card)) φ i} : Finset (Finset V)))).card :=
          Finset.card_union_le _ _
    _ ≤ 2 + ∑ _i : Fin n, 2 := by
          refine add_le_add Finset.card_le_two ?_
          refine le_trans Finset.card_biUnion_le ?_
          exact Finset.sum_le_sum (fun _ _ => Finset.card_le_two)
    _ = 2 + 2 * n := by simp [mul_comm]

private lemma two_add_two_mul_le_rpow_log {n : ℕ} (hn : 27 ≤ n) :
    (2 + 2 * n : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) := by
  have hn_real : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1_le : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hexp3_le : Real.exp 3 ≤ (n : ℝ) := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    rw [h3]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have h3_le_log : (3 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 3]
    exact Real.log_le_log (Real.exp_pos 3) hexp3_le
  have hrpow : (n : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le h1_le h3_le_log
  have hnat : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (n : ℝ) 3
  rw [hnat] at hrpow
  have hcube_eq : (n : ℝ) ^ (3 : ℕ) = (n : ℝ) * (n : ℝ) * (n : ℝ) := by ring
  have hsq : (27 : ℝ) * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by nlinarith
  have hcube : 2 + 2 * (n : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := by
    rw [hcube_eq]
    nlinarith
  linarith

private lemma pairwiseDisjoint_six {ι : Type} [DecidableEq ι]
    (A B C D E F : Finset ι)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D) (hAE : Disjoint A E) (hAF : Disjoint A F)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hBE : Disjoint B E) (hBF : Disjoint B F)
    (hCD : Disjoint C D) (hCE : Disjoint C E) (hCF : Disjoint C F)
    (hDE : Disjoint D E) (hDF : Disjoint D F)
    (hEF : Disjoint E F) :
    PairwiseDisjointFinsets ({A, B, C, D, E, F} : Finset (Finset ι)) := by
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact (hxy rfl).elim
    | assumption
    | exact Disjoint.symm ‹_›

private lemma a1D_cast (p : EFLParams) (n : ℕ) (h : 0 ≤ (1 - p.ρ1) * ((n : ℝ) - 1)) :
    (A1D p n : ℝ) = (⌊(1 - p.ρ1) * ((n : ℝ) - 1)⌋ : ℝ) := by
  unfold A1D
  have hfl : 0 ≤ ⌊(1 - p.ρ1) * ((n : ℝ) - 1)⌋ := Int.floor_nonneg.mpr h
  exact_mod_cast Int.toNat_of_nonneg hfl

private lemma a1D'_cast (p : EFLParams) (n : ℕ) (h : 0 ≤ 10 * Real.sqrt p.γ1 * (A1D p n : ℝ)) :
    (A1D' p n : ℝ) = (⌊10 * Real.sqrt p.γ1 * (A1D p n : ℝ)⌋ : ℝ) := by
  unfold A1D'
  have hfl : 0 ≤ ⌊10 * Real.sqrt p.γ1 * (A1D p n : ℝ)⌋ := Int.floor_nonneg.mpr h
  exact_mod_cast Int.toNat_of_nonneg hfl

end Helpers

set_option maxHeartbeats 400000 in
/-- Steps 1--3 of Section 11 (Case A1): Claim 1, reservoir, absorber, defect set,
and colour partition. -/
theorem chain_a1Data (h10 : Sec10Bundle) : Chain A1Data := by
  intro ε2 hε2 hε21
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro ρ2 hρ2 hρ2le
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro γ2 hγ2 hγ2le
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro δ hδ hδle
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro σ hσ hσle
  refine ⟨min (σ / 2) (1 / 4), by positivity, le_trans (min_le_right _ _) (by norm_num), ?_⟩
  intro ρ1 hρ1 hρ1le
  have hρ1_le_σ : ρ1 ≤ σ / 2 := le_trans hρ1le (min_le_left _ _)
  have hρ1_le_q : ρ1 ≤ 1 / 4 := le_trans hρ1le (min_le_right _ _)
  have hρ1_lt1 : ρ1 < 1 := by linarith
  refine ⟨min (ρ1 / 4) (1 / 4), by positivity, le_trans (min_le_right _ _) (by norm_num), ?_⟩
  intro ε1 hε1 hε1le
  have hε1_lt1 : ε1 < 1 := lt_of_le_of_lt (le_trans hε1le (min_le_right _ _)) (by norm_num)
  refine ⟨min (ρ1 ^ 2 / 10000) (1 / 10000), by positivity, le_trans (min_le_right _ _) (by norm_num), ?_⟩
  intro γ1 hγ1 hγ1le
  have hγ1_le_ρ : γ1 ≤ ρ1 ^ 2 / 10000 := le_trans hγ1le (min_le_left _ _)
  have hγ1_le_c : γ1 ≤ 1 / 10000 := le_trans hγ1le (min_le_right _ _)
  have hsqrt_γ1_pos : 0 < Real.sqrt γ1 := Real.sqrt_pos.mpr hγ1
  have hsqrt_γ1_le_ρ : Real.sqrt γ1 ≤ ρ1 / 100 := by
    have hsq : γ1 ≤ (ρ1 / 100) ^ 2 := by nlinarith
    have h0 : 0 ≤ ρ1 / 100 := by positivity
    simpa [Real.sqrt_sq h0] using Real.sqrt_le_sqrt hsq
  have hγ1_le_sqrt : γ1 ≤ Real.sqrt γ1 := by
    have hle1 : γ1 ≤ 1 := by linarith
    have hsq : γ1 ^ 2 ≤ γ1 := by nlinarith
    simpa [Real.sqrt_sq (le_of_lt hγ1)] using Real.sqrt_le_sqrt hsq
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro κ hκ hκle
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro β hβ hβle
  refine ⟨1, le_rfl, ?_⟩
  intro r1 hr1
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro ξ hξ hξle
  have hξ_lt1 : ξ < 1 := by linarith
  refine ⟨1, le_rfl, ?_⟩
  intro r0 hr0
  obtain ⟨n0_103, hn0_103_ge1, hprop103⟩ :=
    h10.prop103 ρ1 ε1 ξ hρ1 hρ1_lt1 hε1 hε1_lt1 hξ hξ_lt1
  let mHuge : ℕ := Nat.ceil (8 / β) + 1
  let n0 : ℕ :=
    max n0_103 <|
    max 27 <|
    max (Nat.ceil (2 / ε1)) <|
    max (Nat.ceil (2 / ρ1)) <|
    max (Nat.ceil ((20 * Real.sqrt γ1 + 3) / (5 * Real.sqrt γ1))) <|
    max (Nat.ceil (8 / (β * Real.sqrt γ1))) <|
    (mHuge * mHuge + 1)
  refine ⟨n0, le_trans hn0_103_ge1 (le_max_left _ _), ?_⟩
  intro n hn
  let p : EFLParams := ⟨r0, r1, ξ, β, κ, γ1, ε1, ρ1, σ, δ, γ2, ρ2, ε2⟩
  have hn_103 : n0_103 ≤ n := le_trans (le_max_left _ _) hn
  have hn_27 : 27 ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_ε1 : Nat.ceil (2 / ε1) ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn_ρ1 : Nat.ceil (2 / ρ1) ≤ n :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hn_buf : Nat.ceil ((20 * Real.sqrt γ1 + 3) / (5 * Real.sqrt γ1)) ≤ n :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))) hn
  have hn_huge_γ : Nat.ceil (8 / (β * Real.sqrt γ1)) ≤ n :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hn
  have hn_huge_sq : mHuge * mHuge + 1 ≤ n :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hn
  have h2_le_ε1n : (2 : ℝ) ≤ ε1 * (n : ℝ) := by
    have h1 : 2 / ε1 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn_ε1)
    have h2 : (2 : ℝ) ≤ (n : ℝ) * ε1 := (div_le_iff₀ hε1).mp h1
    linarith
  have h2_le_ρ1n : (2 : ℝ) ≤ ρ1 * (n : ℝ) := by
    have h1 : 2 / ρ1 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn_ρ1)
    have h2 : (2 : ℝ) ≤ (n : ℝ) * ρ1 := (div_le_iff₀ hρ1).mp h1
    linarith
  have hbuf_n : 20 * Real.sqrt γ1 + 3 ≤ 5 * Real.sqrt γ1 * (n : ℝ) := by
    have h1 : (20 * Real.sqrt γ1 + 3) / (5 * Real.sqrt γ1) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hn_buf)
    have h2 : 20 * Real.sqrt γ1 + 3 ≤ (n : ℝ) * (5 * Real.sqrt γ1) :=
      (div_le_iff₀ (by positivity : 0 < 5 * Real.sqrt γ1)).mp h1
    linarith
  have h8β_le_γn : 8 / β ≤ Real.sqrt γ1 * (n : ℝ) := by
    have h1 : 8 / (β * Real.sqrt γ1) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hn_huge_γ)
    have h2 : 8 ≤ (n : ℝ) * (β * Real.sqrt γ1) := (div_le_iff₀ (by positivity)).mp h1
    rw [div_le_iff₀ hβ]
    linarith
  -- Bounds on A1D p n and A1D' p n
  have hD_nonneg : 0 ≤ (1 - ρ1) * ((n : ℝ) - 1) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact mul_nonneg (by linarith) (by linarith)
  have hD_cast : (A1D p n : ℝ) = (⌊(1 - ρ1) * ((n : ℝ) - 1)⌋ : ℝ) :=
    a1D_cast p n hD_nonneg
  have hD_le : (A1D p n : ℝ) ≤ (1 - ρ1) * (n : ℝ) := by
    rw [hD_cast]
    have hfl := Int.floor_le ((1 - ρ1) * ((n : ℝ) - 1))
    linarith [hρ1_lt1]
  have hD_ge : (1 - ρ1) * (n : ℝ) - 2 ≤ (A1D p n : ℝ) := by
    rw [hD_cast]
    have hfl := Int.sub_one_lt_floor ((1 - ρ1) * ((n : ℝ) - 1))
    linarith [hρ1]
  have hD'_nonneg : 0 ≤ 10 * Real.sqrt γ1 * (A1D p n : ℝ) := by positivity
  have hD'_cast : (A1D' p n : ℝ) = (⌊10 * Real.sqrt γ1 * (A1D p n : ℝ)⌋ : ℝ) :=
    a1D'_cast p n hD'_nonneg
  have hD'_le : (A1D' p n : ℝ) ≤ 10 * Real.sqrt γ1 * (n : ℝ) := by
    rw [hD'_cast]
    have hfl := Int.floor_le (10 * Real.sqrt γ1 * (A1D p n : ℝ))
    have hD_le_n : (A1D p n : ℝ) ≤ (n : ℝ) := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have : (1 - ρ1) * (n : ℝ) ≤ (n : ℝ) := by nlinarith only [hρ1, hnn]
      linarith
    have hmul : 10 * Real.sqrt γ1 * (A1D p n : ℝ) ≤ 10 * Real.sqrt γ1 * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hD_le_n (by positivity)
    linarith
  have hD'_ge : 10 * Real.sqrt γ1 * ((1 - ρ1) * (n : ℝ) - 2) - 1 ≤ (A1D' p n : ℝ) := by
    rw [hD'_cast]
    have hfl := Int.sub_one_lt_floor (10 * Real.sqrt γ1 * (A1D p n : ℝ))
    have hmul : 10 * Real.sqrt γ1 * ((1 - ρ1) * (n : ℝ) - 2) ≤ 10 * Real.sqrt γ1 * (A1D p n : ℝ) :=
      mul_le_mul_of_nonneg_left hD_ge (by positivity)
    linarith
  -- Now prove A1Data p n
  intro V _ _ hcardV H φ hlin hge2 hTypeA hnotFull
  classical
  rcases hTypeA with
    ⟨hProper, hUsedCard, Cmed, hCmedCard, hMedIn, hCmedCover, hNonHugeCover, hHugeClass1⟩
  let S0 := a1S0 p H
  -- Step 1: Cdiff and Chuge
  let Cdiff : Finset (Fin n) :=
    Finset.univ.filter (fun c =>
      c ∉ Cmed ∧ HasHugeInClass p n S0 φ c ∧ IsDifficult p.ε1 H (colourClass S0 φ c))
  let Chuge : Finset (Fin n) :=
    Finset.univ.filter (fun c =>
      c ∉ Cmed ∧ HasHugeInClass p n S0 φ c ∧ ¬ IsDifficult p.ε1 H (colourClass S0 φ c))
  have hdisj_med_diff : Disjoint Cmed Cdiff := by
    rw [Finset.disjoint_left]
    intro c hcM hcD
    exact (Finset.mem_filter.mp hcD).2.1 hcM
  have hdisj_med_huge : Disjoint Cmed Chuge := by
    rw [Finset.disjoint_left]
    intro c hcM hcH
    exact (Finset.mem_filter.mp hcH).2.1 hcM
  have hdisj_diff_huge : Disjoint Cdiff Chuge := by
    rw [Finset.disjoint_left]
    intro c hcD hcH
    exact (Finset.mem_filter.mp hcH).2.2.2 (Finset.mem_filter.mp hcD).2.2.2
  -- Helper: any colour with HasHugeInClass has a unique huge edge in H
  have hHugeSingleton : ∀ c : Fin n, HasHugeInClass p n S0 φ c →
      ∃ e : Finset V, e ∈ H ∧ IsHuge p n e ∧ colourClass S0 φ c = {e} := by
    intro c hc
    rcases hc with ⟨e, hφe, hHuge_e⟩
    have heH : e.1 ∈ H := (Finset.mem_filter.mp e.2).1
    have hcard1 : (colourClass S0 φ c).card = 1 := by
      unfold colourClass
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact hHugeClass1 c ⟨e, hφe, hHuge_e⟩
    have hmem : e.1 ∈ colourClass S0 φ c :=
      (mem_colourClass_iff S0 φ c e.1).mpr ⟨e.2, hφe⟩
    rcases Finset.card_eq_one.mp hcard1 with ⟨e', he'⟩
    have heq : e.1 = e' := by
      rw [he', Finset.mem_singleton] at hmem
      exact hmem
    exact ⟨e.1, heH, hHuge_e, by rw [he', heq]⟩
  -- Claim 1 (1.4): Cdiff.card ≤ 1
  have hCdiff_le1 : Cdiff.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro c1 hc1 c2 hc2
    by_contra hne
    have hc1' := (Finset.mem_filter.mp hc1).2
    have hc2' := (Finset.mem_filter.mp hc2).2
    rcases hHugeSingleton c1 hc1'.2.1 with ⟨e1, he1H, _, hcc1⟩
    rcases hHugeSingleton c2 hc2'.2.1 with ⟨e2, he2H, _, hcc2⟩
    have he12_ne : e1 ≠ e2 := by
      intro hEq
      have h1 : e1 ∈ colourClass S0 φ c1 := by rw [hcc1]; simp
      have h2 : e1 ∈ colourClass S0 φ c2 := by rw [hEq, hcc2]; simp
      rcases (mem_colourClass_iff S0 φ c1 e1).mp h1 with ⟨he1S0, hφ1⟩
      rcases (mem_colourClass_iff S0 φ c2 e1).mp h2 with ⟨_, hφ2⟩
      exact hne (hφ1.symm.trans hφ2)
    have hdiff1 := hc1'.2.2
    have hdiff2 := hc2'.2.2
    rw [hcc1] at hdiff1
    rw [hcc2] at hdiff2
    unfold IsDifficult vertsOf at hdiff1 hdiff2
    have hbi1 : ({e1} : Finset (Finset V)).biUnion id = e1 := by simp
    have hbi2 : ({e2} : Finset (Finset V)).biUnion id = e2 := by simp
    rw [hbi1] at hdiff1
    rw [hbi2] at hdiff2
    set W : Finset V := Finset.univ \ highDegVerts (graphPart H) p.ε1 (Fintype.card V)
    have hW2 : 2 ≤ W.card := hdiff1.1
    have h1_real : (3 : ℝ) / 4 * (W.card : ℝ) ≤ ((e1 ∩ W).card : ℝ) := hdiff1.2
    have h2_real : (3 : ℝ) / 4 * (W.card : ℝ) ≤ ((e2 ∩ W).card : ℝ) := hdiff2.2
    have h1_nat : 3 * W.card ≤ 4 * (e1 ∩ W).card := by
      have : (3 * W.card : ℝ) ≤ (4 * (e1 ∩ W).card : ℝ) := by linarith
      exact_mod_cast this
    have h2_nat : 3 * W.card ≤ 4 * (e2 ∩ W).card := by
      have : (3 * W.card : ℝ) ≤ (4 * (e2 ∩ W).card : ℝ) := by linarith
      exact_mod_cast this
    have hunion_le : ((e1 ∩ W) ∪ (e2 ∩ W)).card ≤ W.card := by
      refine Finset.card_le_card ?_
      intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with hx | hx <;> exact (Finset.mem_inter.mp hx).2
    have hinter_le : ((e1 ∩ W) ∩ (e2 ∩ W)).card ≤ (e1 ∩ e2).card := by
      refine Finset.card_le_card ?_
      intro x hx
      rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter] at hx
      exact Finset.mem_inter.mpr ⟨hx.1.1, hx.2.1⟩
    have hlin12 : (e1 ∩ e2).card ≤ 1 := hlin he1H he2H he12_ne
    have hinc := Finset.card_union_add_card_inter (e1 ∩ W) (e2 ∩ W)
    omega
  -- (11.5): ((Chuge ∪ Cdiff).card : ℝ) ≤ 8 / β
  have hHugeDiff_card : (((Chuge ∪ Cdiff).card : ℕ) : ℝ) ≤ 8 / β := by
    by_contra hlt
    push_neg at hlt
    let m : ℕ := Nat.floor (8 / β) + 1
    have hm_gt : 8 / β < (m : ℝ) := by
      simpa [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (8 / β)
    have hm_le_card : m ≤ (Chuge ∪ Cdiff).card := by
      have hfl_lt : (Nat.floor (8 / β) : ℝ) < ((Chuge ∪ Cdiff).card : ℝ) :=
        lt_of_le_of_lt (Nat.floor_le (by positivity)) hlt
      have hfl_lt_nat : Nat.floor (8 / β) < (Chuge ∪ Cdiff).card := by exact_mod_cast hfl_lt
      omega
    have hm_le_mHuge : m ≤ mHuge := by
      have hfl_le_ceil : Nat.floor (8 / β) ≤ Nat.ceil (8 / β) := by
        have h1 : (Nat.floor (8 / β) : ℝ) ≤ (Nat.ceil (8 / β) : ℝ) :=
          le_trans (Nat.floor_le (by positivity)) (Nat.le_ceil _)
        exact_mod_cast h1
      omega
    rcases Finset.exists_subset_card_eq hm_le_card with ⟨T, hT_sub, hT_card⟩
    have hT_huge : ∀ c ∈ T, ∃ e : {e // e ∈ S0}, φ e = c ∧ IsHuge p n e.1 := by
      intro c hc
      have hc' := hT_sub hc
      rw [Finset.mem_union] at hc'
      rcases hc' with hc' | hc'
      · exact (Finset.mem_filter.mp hc').2.2.1
      · exact (Finset.mem_filter.mp hc').2.2.1
    choose f hfφ hfHuge using hT_huge
    let E : Finset (Finset V) := T.attach.image (fun c => (f c.1 c.2).1)
    have hE_card : E.card = m := by
      rw [Finset.card_image_of_injective]
      · simp [hT_card]
      · intro c1 c2 hEq
        have hsubEq : f c1.1 c1.2 = f c2.1 c2.2 := Subtype.ext hEq
        have hcEq : c1.1 = c2.1 := by
          rw [← hfφ c1.1 c1.2, ← hfφ c2.1 c2.2, hsubEq]
        exact Subtype.ext hcEq
    have hE_sub_H : E ⊆ H := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨c, _, rfl⟩
      exact (Finset.mem_filter.mp (f c.1 c.2).2).1
    have hE_lin : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → (e ∩ e').card ≤ 1 := by
      intro e he e' he' hne
      exact hlin (hE_sub_H he) (hE_sub_H he') hne
    have hsum_le := linear_sum_card_le E hE_lin
    have hbi_le : (E.biUnion id).card ≤ n := by
      rw [← hcardV]
      exact Finset.card_le_univ _
    have hsum_ge : (m : ℝ) * (β * (n : ℝ) / 4) ≤ ∑ e ∈ E, (e.card : ℝ) := by
      calc (m : ℝ) * (β * (n : ℝ) / 4)
          = ∑ _e ∈ E, (β * (n : ℝ) / 4) := by simp [hE_card]
        _ ≤ ∑ e ∈ E, (e.card : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro e he
            rcases Finset.mem_image.mp he with ⟨c, _, rfl⟩
            exact hfHuge c.1 c.2
    have hsum_le_real : (∑ e ∈ E, (e.card : ℝ)) ≤ (n : ℝ) + (m : ℝ) * (m : ℝ) := by
      have h1 : ∑ e ∈ E, e.card ≤ n + m * m := by
        rw [← hE_card]
        omega
      exact_mod_cast h1
    have h2n_lt : 2 * (n : ℝ) < (m : ℝ) * (β * (n : ℝ) / 4) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hmb : 8 < (m : ℝ) * β := (div_lt_iff₀ hβ).mp hm_gt
      have hmul : 8 * (n : ℝ) < (m : ℝ) * β * (n : ℝ) := mul_lt_mul_of_pos_right hmb hn_pos
      linarith only [hmul]
    have hmsq_lt_n : (m : ℝ) * (m : ℝ) < (n : ℝ) := by
      have h1 : m * m + 1 ≤ n :=
        le_trans (Nat.add_le_add_right (Nat.mul_le_mul hm_le_mHuge hm_le_mHuge) 1) hn_huge_sq
      have h3 : ((m : ℝ) * (m : ℝ)) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith only [h3]
    linarith only [hsum_ge, hsum_le_real, h2n_lt, hmsq_lt_n]
  -- Step 2: Construct Cmain, Cbuff, Cfinal
  let Ctop : Finset (Fin n) := Cmed ∪ Cdiff ∪ Chuge
  have hCtop_card : Ctop.card = Cmed.card + (Chuge ∪ Cdiff).card := by
    have h1 : Ctop = Cmed ∪ (Chuge ∪ Cdiff) := by
      ext c; simp [Ctop, or_comm, or_left_comm, or_assoc]
    rw [h1, Finset.card_union_of_disjoint]
    exact Finset.disjoint_union_right.mpr ⟨hdisj_med_huge, hdisj_med_diff⟩
  have hCtop_le_real : (Ctop.card : ℝ) ≤ 2 * Real.sqrt γ1 * (n : ℝ) := by
    rw [hCtop_card, Nat.cast_add]
    have hCmed_le : (Cmed.card : ℝ) ≤ Real.sqrt γ1 * (n : ℝ) := by
      calc (Cmed.card : ℝ) ≤ γ1 * (n : ℝ) := hCmedCard
        _ ≤ Real.sqrt γ1 * (n : ℝ) := mul_le_mul_of_nonneg_right hγ1_le_sqrt (Nat.cast_nonneg n)
    have hHD_le : (((Chuge ∪ Cdiff).card : ℕ) : ℝ) ≤ Real.sqrt γ1 * (n : ℝ) :=
      le_trans hHugeDiff_card h8β_le_γn
    linarith only [hCmed_le, hHD_le]
  let Cused_rem : Finset (Fin n) := coloursUsed S0 φ \ Ctop
  have hCused_rem_le_D : Cused_rem.card ≤ A1D p n := by
    have h1 : (Cused_rem.card : ℝ) ≤ ((coloursUsed S0 φ).card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have h2 : (Cused_rem.card : ℝ) ≤ (A1D p n : ℝ) := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hσρ : (1 - σ) * (n : ℝ) ≤ (1 - 2 * ρ1) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hρ1_le_σ]) hnn
      linarith only [h1, hUsedCard, hσρ, h2_le_ρ1n, hD_ge]
    exact_mod_cast h2
  have hTotal_le_n : Ctop.card + A1D p n + A1D' p n ≤ n := by
    have hreal : (Ctop.card : ℝ) + (A1D p n : ℝ) + (A1D' p n : ℝ) ≤ (n : ℝ) := by
      have hsum : (Ctop.card : ℝ) + (A1D p n : ℝ) + (A1D' p n : ℝ) ≤
          (1 - ρ1 + 12 * Real.sqrt γ1) * (n : ℝ) := by
        linarith only [hCtop_le_real, hD_le, hD'_le]
      have h12 : 1 - ρ1 + 12 * Real.sqrt γ1 ≤ 1 := by linarith only [hsqrt_γ1_le_ρ, hρ1]
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hmul : (1 - ρ1 + 12 * Real.sqrt γ1) * (n : ℝ) ≤ 1 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h12 hnn
      linarith only [hsum, hmul]
    exact_mod_cast hreal
  -- Pick Cmain_extra ⊆ (Finset.univ \ (Ctop ∪ Cused_rem)) of size A1D p n - Cused_rem.card
  let Arem : Finset (Fin n) := Finset.univ \ (Ctop ∪ Cused_rem)
  have hArem_card : A1D p n - Cused_rem.card ≤ Arem.card := by
    have hdisj_tu : Disjoint Ctop Cused_rem := disjoint_sdiff_self_right
    have hcard_tu : (Ctop ∪ Cused_rem).card = Ctop.card + Cused_rem.card :=
      Finset.card_union_of_disjoint hdisj_tu
    have hcard_Arem : Arem.card = n - (Ctop.card + Cused_rem.card) := by
      rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard_tu]
    omega
  rcases Finset.exists_subset_card_eq hArem_card with ⟨Cmain_extra, hCmain_extra_sub, hCmain_extra_card⟩
  let Cmain : Finset (Fin n) := Cused_rem ∪ Cmain_extra
  have hdisj_ur_ex : Disjoint Cused_rem Cmain_extra := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    have := Finset.mem_sdiff.mp (hCmain_extra_sub hc2)
    exact this.2 (Finset.mem_union_right _ hc1)
  have hCmain_card : Cmain.card = A1D p n := by
    rw [Finset.card_union_of_disjoint hdisj_ur_ex, hCmain_extra_card]
    omega
  have hdisj_top_main : Disjoint Ctop Cmain := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rw [Finset.mem_union] at hc2
    rcases hc2 with hc2 | hc2
    · exact (Finset.mem_sdiff.mp hc2).2 hc1
    · exact (Finset.mem_sdiff.mp (hCmain_extra_sub hc2)).2 (Finset.mem_union_left _ hc1)
  -- Pick Cbuff ⊆ Finset.univ \ (Ctop ∪ Cmain) of size A1D' p n
  let Brem : Finset (Fin n) := Finset.univ \ (Ctop ∪ Cmain)
  have hBrem_card : A1D' p n ≤ Brem.card := by
    have hcard_tm : (Ctop ∪ Cmain).card = Ctop.card + A1D p n := by
      rw [Finset.card_union_of_disjoint hdisj_top_main, hCmain_card]
    have hcard_Brem : Brem.card = n - (Ctop.card + A1D p n) := by
      rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard_tm]
    omega
  rcases Finset.exists_subset_card_eq hBrem_card with ⟨Cbuff, hCbuff_sub, hCbuff_card⟩
  have hdisj_tm_buff : Disjoint (Ctop ∪ Cmain) Cbuff := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact (Finset.mem_sdiff.mp (hCbuff_sub hc2)).2 hc1
  let Cfinal : Finset (Fin n) := Finset.univ \ (Ctop ∪ Cmain ∪ Cbuff)
  -- Pairwise disjointness of all 6 sets
  have hdisj_med_main : Disjoint Cmed Cmain :=
    Disjoint.mono_left (Finset.subset_union_left.trans Finset.subset_union_left) hdisj_top_main
  have hdisj_diff_main : Disjoint Cdiff Cmain :=
    Disjoint.mono_left (Finset.subset_union_right.trans Finset.subset_union_left) hdisj_top_main
  have hdisj_huge_main : Disjoint Chuge Cmain :=
    Disjoint.mono_left Finset.subset_union_right hdisj_top_main
  have hdisj_top_buff : Disjoint Ctop Cbuff :=
    Disjoint.mono_left Finset.subset_union_left hdisj_tm_buff
  have hdisj_med_buff : Disjoint Cmed Cbuff :=
    Disjoint.mono_left (Finset.subset_union_left.trans Finset.subset_union_left) hdisj_top_buff
  have hdisj_diff_buff : Disjoint Cdiff Cbuff :=
    Disjoint.mono_left (Finset.subset_union_right.trans Finset.subset_union_left) hdisj_top_buff
  have hdisj_huge_buff : Disjoint Chuge Cbuff :=
    Disjoint.mono_left Finset.subset_union_right hdisj_top_buff
  have hdisj_main_buff : Disjoint Cmain Cbuff :=
    Disjoint.mono_left Finset.subset_union_right hdisj_tm_buff
  have hdisj_all_final : Disjoint (Ctop ∪ Cmain ∪ Cbuff) Cfinal := disjoint_sdiff_self_right
  have hdisj_med_final : Disjoint Cmed Cfinal :=
    Disjoint.mono_left
      (((Finset.subset_union_left.trans Finset.subset_union_left).trans
        Finset.subset_union_left).trans Finset.subset_union_left) hdisj_all_final
  have hdisj_diff_final : Disjoint Cdiff Cfinal :=
    Disjoint.mono_left
      (((Finset.subset_union_right.trans Finset.subset_union_left).trans
        Finset.subset_union_left).trans Finset.subset_union_left) hdisj_all_final
  have hdisj_huge_final : Disjoint Chuge Cfinal :=
    Disjoint.mono_left
      ((Finset.subset_union_right.trans Finset.subset_union_left).trans
        Finset.subset_union_left) hdisj_all_final
  have hdisj_main_final : Disjoint Cmain Cfinal :=
    Disjoint.mono_left (Finset.subset_union_right.trans Finset.subset_union_left) hdisj_all_final
  have hdisj_buff_final : Disjoint Cbuff Cfinal :=
    Disjoint.mono_left Finset.subset_union_right hdisj_all_final
  have hunion_univ : Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff ∪ Cfinal = Finset.univ := by
    exact Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have h5_card : (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff).card =
      Ctop.card + A1D p n + A1D' p n := by
    rw [Finset.card_union_of_disjoint hdisj_tm_buff,
        Finset.card_union_of_disjoint hdisj_top_main, hCmain_card, hCbuff_card]
  have h6_card : Cmed.card + Cdiff.card + Chuge.card + Cmain.card + Cbuff.card + Cfinal.card = n := by
    have htop_sum : Ctop.card = Cmed.card + Cdiff.card + Chuge.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_med_huge, hdisj_diff_huge⟩),
          Finset.card_union_of_disjoint hdisj_med_diff]
    have hall : (Ctop ∪ Cmain ∪ Cbuff ∪ Cfinal).card = n := by
      rw [hunion_univ, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hdisj_all_final, h5_card, htop_sum] at hall
    rw [hCmain_card, hCbuff_card]
    omega
  -- Step 3: Apply Prop 10.3 to get Rres and Rabs
  have hFam_card : ((a1Fam p n H φ).card : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) := by
    have h1 : ((a1Fam p n H φ).card : ℝ) ≤ (2 + 2 * n : ℝ) := by
      exact_mod_cast card_a1Fam_le H φ
    exact le_trans h1 (two_add_two_mul_le_rpow_log hn_27)
  obtain ⟨Rrnd, _, hAbs, _, hPseudo⟩ := hprop103 n hn_103 hcardV H hlin (a1Fam p n H φ) hFam_card
  -- Witness all 8 existential variables and prove all conjuncts
  refine ⟨Cmed, Cdiff, Chuge, Cmain, Cbuff, Cfinal, Rrnd, Rrnd ∩ a1G' p n H, ?_⟩
  refine ⟨hProper, hCmedCard, hMedIn, hCmedCover, hNonHugeCover, hHugeClass1,
    hunion_univ, h6_card,
    pairwiseDisjoint_six Cmed Cdiff Chuge Cmain Cbuff Cfinal
      hdisj_med_diff hdisj_med_huge hdisj_med_main hdisj_med_buff hdisj_med_final
      hdisj_diff_huge hdisj_diff_main hdisj_diff_buff hdisj_diff_final
      hdisj_huge_main hdisj_huge_buff hdisj_huge_final
      hdisj_main_buff hdisj_main_final hdisj_buff_final,
    ?_, ?_, hCdiff_le1, ?_, ?_, ?_, ?_, ?_, hHugeDiff_card, hCmain_card, hCbuff_card,
    ?_, ?_, ?_, ?_, hPseudo, Finset.inter_subset_left, hAbs, ?_⟩
  · -- Every colour of a large edge lies in Cmed ∪ Cdiff ∪ Chuge ∪ Cmain
    rintro c ⟨e, _, rfl⟩
    by_cases htop : φ e ∈ Ctop
    · simp only [Ctop, Finset.mem_union] at htop
      rcases htop with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr ?_))
      refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, htop⟩)
      exact Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩
  · -- T1: colours in Cbuff ∪ Cfinal are unused
    intro c hc e hφe
    have hused : c ∈ coloursUsed S0 φ := Finset.mem_image.mpr ⟨e, Finset.mem_univ e, hφe⟩
    have hc_in_tm : c ∈ Ctop ∪ Cmain := by
      by_cases htop : c ∈ Ctop
      · exact Finset.mem_union_left _ htop
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hused, htop⟩))
    rw [Finset.mem_union] at hc
    rcases hc with hcB | hcF
    · exact Finset.disjoint_left.mp hdisj_tm_buff hc_in_tm hcB
    · exact (Finset.mem_sdiff.mp hcF).2 (Finset.mem_union_left _ hc_in_tm)
  · -- Cdiff mem -> HasHugeInClass ∧ IsDifficult
    intro c hc
    have hc' := (Finset.mem_filter.mp hc).2
    exact ⟨hc'.2.1, hc'.2.2⟩
  · -- c ∉ Cmed ∧ HasHugeInClass ∧ IsDifficult -> c ∈ Cdiff
    intro c hcM hcH hcD
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcM, hcH, hcD⟩
  · -- Cdiff mem -> singleton huge edge
    intro c hc
    exact hHugeSingleton c (Finset.mem_filter.mp hc).2.2.1
  · -- Chuge mem -> HasHugeInClass
    intro c hc
    exact (Finset.mem_filter.mp hc).2.2.1
  · -- HasHugeInClass -> Cmed ∨ Cdiff ∨ Chuge
    intro c hcH
    by_cases hcM : c ∈ Cmed
    · exact Or.inl hcM
    · by_cases hcD : IsDifficult p.ε1 H (colourClass S0 φ c)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcM, hcH, hcD⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcM, hcH, hcD⟩))
  · -- (11.6) lower bound
    dsimp only
    rw [h5_card, Nat.cast_add, Nat.cast_add]
    have hCtop_nn : (0 : ℝ) ≤ (Ctop.card : ℝ) := Nat.cast_nonneg _
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hρ1_half : (3 : ℝ) / 4 ≤ 1 - ρ1 := by linarith only [hρ1_le_q]
    have hmul : 10 * Real.sqrt γ1 * ((3 : ℝ) / 4 * (n : ℝ)) ≤
        10 * Real.sqrt γ1 * ((1 - ρ1) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ1_half hnn) (by positivity)
    have hexp1 : 10 * Real.sqrt γ1 * ((1 - ρ1) * (n : ℝ) - 2) =
        10 * Real.sqrt γ1 * ((1 - ρ1) * (n : ℝ)) - 20 * Real.sqrt γ1 := by ring
    have hexp2 : 10 * Real.sqrt γ1 * ((3 : ℝ) / 4 * (n : ℝ)) =
        (15 : ℝ) / 2 * (Real.sqrt γ1 * (n : ℝ)) := by ring
    have hexp3 : 5 * Real.sqrt γ1 * (n : ℝ) = 5 * (Real.sqrt γ1 * (n : ℝ)) := by ring
    have hsqrt_nn : 0 ≤ Real.sqrt γ1 * (n : ℝ) := by positivity
    linarith only [hCtop_nn, hD_ge, hD'_ge, hmul, hbuf_n, hexp1, hexp2, hexp3, hsqrt_nn]
  · -- (11.6) upper bound
    rw [h5_card, Nat.cast_add, Nat.cast_add]
    have h3 : 0 ≤ 3 * Real.sqrt γ1 * (n : ℝ) := by positivity
    linarith only [hCtop_le_real, hD_le, hD'_le, h3]
  · -- Claim 1 (1.1)
    intro e he hinter
    exact claim1_1 hcardV h2_le_ε1n hlin e he hinter
  · -- Claim 1 (1.2)
    intro e _ he_card
    exact claim1_2 hcardV hr0 hlin e he_card
  · -- (11.4): size of defect set S
    intro hU_gt
    have hdeg_lt : ((degEqVerts (graphPart H) (n - 1)).card : ℝ) < (ρ1 - 15 * ε1) * (n : ℝ) := by
      by_contra hge
      push_neg at hge
      apply hnotFull
      unfold IsFull
      rw [hcardV]
      exact ⟨le_of_lt hU_gt, hge⟩
    have hsub_deg : degEqVerts H (n - 1) ⊆ degEqVerts (graphPart H) (n - 1) :=
      degEqVerts_subset_graphPart hcardV hlin hge2
    have hU_le : (a1U p n H).card ≤ (a1S p n H).card + (degEqVerts H (n - 1)).card := by
      unfold a1S
      have h1 : a1U p n H ⊆ (a1U p n H \ degEqVerts H (n - 1)) ∪ degEqVerts H (n - 1) := by
        intro v hv
        by_cases hmem : v ∈ degEqVerts H (n - 1)
        · exact Finset.mem_union_right _ hmem
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hmem⟩)
      exact le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
    have hdeg_le : (degEqVerts H (n - 1)).card ≤ (degEqVerts (graphPart H) (n - 1)).card :=
      Finset.card_le_card hsub_deg
    have hU_le_real : ((a1U p n H).card : ℝ) ≤
        ((a1S p n H).card : ℝ) + ((degEqVerts (graphPart H) (n - 1)).card : ℝ) := by
      exact_mod_cast le_trans hU_le (Nat.add_le_add_left hdeg_le _)
    linarith

end ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA1.Steps13
