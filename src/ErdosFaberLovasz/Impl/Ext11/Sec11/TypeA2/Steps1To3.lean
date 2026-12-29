import Mathlib
import ErdosFaberLovasz.Specs.PaperFramework
import ErdosFaberLovasz.Specs.Ext11Framework
import ErdosFaberLovasz.Specs.Sec11Cases
import ErdosFaberLovasz.Specs.Sec11A1
import ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Helpers

/-!
# Section 11 (Case A2), Steps 1–3: Reservoir, Defect Set, and Colour Partition

Constructs the Type A2 regularising reservoir `Rres = Rabs ∪ Rreg` using `h10.prop103` and
`h10.lemma104`, establishes Claim 1 ((1.1), (1.2), (1.4)) and the huge-edge bound, and
partitions `Fin n` into `Cmed, Cdiff, Chuge, Cmain, Cbuff, Cfinal` satisfying (11.4)–(11.6)
and T1.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Steps1To3

open scoped BigOperators Classical
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Sec11A1
open ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Helpers

/-- Output of Steps 1–3 of Section 11 for Case A2 (`TypeA` and `(ρ1, ε1)`-full). -/
def A2Data (p : EFLParams) (n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (H : Finset (Finset V)) (φ : {e // e ∈ a1S0 p H} → Fin n),
    IsLinearHypergraph H → (∀ e ∈ H, 2 ≤ e.card) →
    TypeA p n (a1S0 p H) φ → IsFull p.ρ1 p.ε1 H →
    ∃ (Cmed Cdiff Chuge Cmain Cbuff Cfinal : Finset (Fin n))
      (Rres Rabs Rreg : Finset (Finset V)),
      -- Type A properties
      IsProperColouring (a1S0 p H) φ ∧
      ((Cmed.card : ℝ) ≤ p.γ1 * (n : ℝ)) ∧
      (∀ e : {e // e ∈ a1S0 p H}, IsMed p e.1 → φ e ∈ Cmed) ∧
      (∀ c ∈ Cmed, ((cover (a1S0 p H) φ c).card : ℝ) ≤ p.γ1 * (n : ℝ)) ∧
      (∀ c : Fin n, c ∉ Cmed → ¬ HasHugeInClass p n (a1S0 p H) φ c →
        ((cover (a1S0 p H) φ c).card : ℝ) ≤ p.β * (n : ℝ)) ∧
      (∀ c : Fin n, HasHugeInClass p n (a1S0 p H) φ c →
        classCard (a1S0 p H) φ c = 1) ∧
      -- Colour partition of Fin n
      (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff ∪ Cfinal = Finset.univ) ∧
      Disjoint Cmed Cdiff ∧ Disjoint (Cmed ∪ Cdiff) Chuge ∧
      Disjoint (Cmed ∪ Cdiff ∪ Chuge) Cmain ∧
      Disjoint (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain) Cbuff ∧
      Disjoint (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff) Cfinal ∧
      -- T1: colours in Cbuff ∪ Cfinal are unused
      (∀ c ∈ Cbuff ∪ Cfinal, ∀ e : {e // e ∈ a1S0 p H}, φ e ≠ c) ∧
      -- Cdiff properties (S3, (1.4))
      (Cdiff.card ≤ 1) ∧
      (∀ c ∈ Cdiff, ∃ e : Finset V, e ∈ H ∧ IsHuge p n e ∧
        colourClass (a1S0 p H) φ c = {e}) ∧
      -- Chuge properties (S4)
      (∀ c ∈ Chuge, ¬ IsDifficult p.ε1 H (colourClass (a1S0 p H) φ c) ∧
        ∃ e : Finset V, e ∈ H ∧ IsHuge p n e ∧ colourClass (a1S0 p H) φ c = {e}) ∧
      (∀ c : Fin n, HasHugeInClass p n (a1S0 p H) φ c →
        c ∈ Cmed ∨ c ∈ Cdiff ∨ c ∈ Chuge) ∧
      (((Chuge ∪ Cdiff).card : ℝ) ≤ 32 / p.β ^ 2) ∧
      -- Sizes of Cmain, Cbuff, and (11.6)
      (Cmain.card = A1D p n) ∧
      (Cbuff.card = A1D' p n) ∧
      ((1 - p.ρ1) * (n : ℝ) ≤ ((Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff).card : ℝ)) ∧
      (((Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff).card : ℝ) ≤
        (1 - p.ρ1 + 15 * Real.sqrt p.γ1) * (n : ℝ)) ∧
      -- Claim 1 (1.1) and (1.2)
      (∀ e ∈ H, (e ∩ a1U p n H).Nonempty → (e.card : ℝ) ≤ p.ε1 * (n : ℝ)) ∧
      (∀ e ∈ H, e.card ≤ p.r1 →
        ((H.filter (fun f => p.r0 < f.card ∧ (e ∩ f).Nonempty)).card : ℝ) ≤
          2 * (p.r1 : ℝ) * (n : ℝ) / (p.r0 : ℝ)) ∧
      -- Type A2 reservoir (RES1, RES2)
      (Rres = Rabs ∪ Rreg) ∧
      (IsAbsorber (p.ρ1 / 2) p.ξ p.ξ p.ε1 H.val (a1Fam p n H φ) Rabs) ∧
      (IsLowerRegularIn (p.ρ1 / 2) p.ξ (a1G' p n H) Rabs) ∧
      (IsRegularisingReservoir p.ρ1 p.ξ p.ε1 H Rabs Rreg) ∧
      (IsReservoirA2 p.ρ1 p.ξ p.ε1 H (a1Fam p n H φ) Rres)

private lemma a1Fam_card_le {V : Type} [Fintype V] [DecidableEq V]
    (p : EFLParams) (n : ℕ) (H : Finset (Finset V))
    (φ : {e // e ∈ a1S0 p H} → Fin n) :
    (a1Fam p n H φ).card ≤ 2 * n + 2 := by
  unfold a1Fam
  calc ((({highDegVerts (graphPart H) p.ε1 n, (Finset.univ : Finset V)} : Finset (Finset V)) ∪
          (Finset.univ : Finset (Fin n)).biUnion
            (fun i => ({highDegVerts (graphPart H) p.ε1 n ∪ cover (H.filter (fun e => p.r1 < e.card)) φ i,
              highDegVerts (graphPart H) p.ε1 n \ cover (H.filter (fun e => p.r1 < e.card)) φ i} : Finset (Finset V)))).card)
      ≤ ({highDegVerts (graphPart H) p.ε1 n, (Finset.univ : Finset V)} : Finset (Finset V)).card +
        ((Finset.univ : Finset (Fin n)).biUnion
          (fun i => ({highDegVerts (graphPart H) p.ε1 n ∪ cover (H.filter (fun e => p.r1 < e.card)) φ i,
            highDegVerts (graphPart H) p.ε1 n \ cover (H.filter (fun e => p.r1 < e.card)) φ i} : Finset (Finset V)))).card :=
        Finset.card_union_le _ _
    _ ≤ 2 + ∑ _i : Fin n, 2 := by
        apply Nat.add_le_add Finset.card_le_two
        exact le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun _ _ => Finset.card_le_two))
    _ = 2 * n + 2 := by simp [Nat.mul_comm, Nat.add_comm]

private lemma two_mul_add_two_le_rpow_log {n : ℕ} (hn : 100 ≤ n) :
    ((2 * n + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) := by
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hlog : (2 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hpow : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le h1 hlog
  have hsq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) * (n : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
  have hlin : ((2 * n + 2 : ℕ) : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
    push_cast; nlinarith
  exact le_trans hlin (by rw [← hsq]; exact hpow)

private lemma toNat_floor_le {x : ℝ} (hx : 0 ≤ x) : (⌊x⌋.toNat : ℝ) ≤ x := by
  have h0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  have hcast : (⌊x⌋.toNat : ℝ) = (⌊x⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
  rw [hcast]
  exact Int.floor_le x

private lemma sub_one_lt_toNat_floor {x : ℝ} (hx : 0 ≤ x) : x - 1 < (⌊x⌋.toNat : ℝ) := by
  have h0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  have hcast : (⌊x⌋.toNat : ℝ) = (⌊x⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
  rw [hcast]
  exact Int.sub_one_lt_floor x

private lemma colourClass_eq_singleton_of_huge {V : Type} [DecidableEq V]
    {p : EFLParams} {n : ℕ} {S : Finset (Finset V)} {φ : {e // e ∈ S} → Fin n}
    {c : Fin n} (hclass1 : classCard S φ c = 1) (hhuge : HasHugeInClass p n S φ c) :
    ∃ e : Finset V, e ∈ S ∧ IsHuge p n e ∧ colourClass S φ c = {e} := by
  rcases hhuge with ⟨e, hφe, hehuge⟩
  refine ⟨e.1, e.2, hehuge, ?_⟩
  ext f
  rw [mem_colourClass_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hfS, hφf⟩
    have he_mem : e ∈ Finset.univ.filter (fun x : {x // x ∈ S} => φ x = c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφe⟩
    have hf_mem : (⟨f, hfS⟩ : {x // x ∈ S}) ∈ Finset.univ.filter (fun x : {x // x ∈ S} => φ x = c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφf⟩
    have h1 := Finset.card_le_one.mp hclass1.le
    exact congrArg Subtype.val (h1 ⟨f, hfS⟩ hf_mem e he_mem)
  · rintro rfl
    exact ⟨e.2, hφe⟩

private lemma steps1to3_pointwise {V : Type} [Fintype V] [DecidableEq V]
    (p : EFLParams) (n : ℕ) (hcard : Fintype.card V = n)
    (H : Finset (Finset V)) (φ : {e // e ∈ a1S0 p H} → Fin n)
    (hlin : IsLinearHypergraph H)
    (hTypeA : TypeA p n (a1S0 p H) φ) (hFull : IsFull p.ρ1 p.ε1 H)
    (hρ1 : 0 < p.ρ1) (hρ1_σ : p.ρ1 ≤ p.σ / 4) (hρ1_q : p.ρ1 ≤ 1 / 4)
    (hγ1 : 0 < p.γ1) (hsqrtγ1 : Real.sqrt p.γ1 ≤ p.ρ1 / 40) (hγ1_le_sqrt : p.γ1 ≤ Real.sqrt p.γ1)
    (hβ : 0 < p.β) (hβ_le1 : p.β ≤ 1) (hr0 : 1 ≤ p.r0)
    (hn100 : 100 ≤ n) (hn_β8 : 8 ≤ p.β * (n : ℝ)) (hn_ε2 : 2 ≤ p.ε1 * (n : ℝ))
    (hn_huge : 32 / p.β ^ 2 ≤ Real.sqrt p.γ1 * (n : ℝ) / 2)
    (hn_σ : 10 ≤ p.σ * (n : ℝ))
    (h103_n : ∀ Fam : Finset (Finset V), (Fam.card : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) →
      let G := graphPart H
      let U := highDegVerts G p.ε1 n
      let G' := incidentSubgraph G U
      ∃ Rrnd : Finset (Finset V),
        Rrnd ⊆ G ∧
        IsAbsorber (p.ρ1 / 2) p.ξ p.ξ p.ε1 H.val Fam (Rrnd ∩ G') ∧
        IsLowerRegularIn (p.ρ1 / 2) p.ξ G' (Rrnd ∩ G') ∧
        IsPseudorandomReservoir (p.ρ1 / 2) p.ξ p.ε1 H Fam Rrnd)
    (h104_n : ∀ Fam : Finset (Finset V), (Fam.card : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) →
      (Finset.univ : Finset V) ∈ Fam →
      IsFull p.ρ1 p.ε1 H →
      ∀ Rabs : Finset (Finset V),
        IsAbsorber (p.ρ1 / 2) p.ξ p.ξ p.ε1 H.val Fam Rabs →
      ∃ Rreg : Finset (Finset V),
        IsRegularisingReservoir p.ρ1 p.ξ p.ε1 H Rabs Rreg) :
    ∃ (Cmed Cdiff Chuge Cmain Cbuff Cfinal : Finset (Fin n))
      (Rres Rabs Rreg : Finset (Finset V)),
      IsProperColouring (a1S0 p H) φ ∧
      ((Cmed.card : ℝ) ≤ p.γ1 * (n : ℝ)) ∧
      (∀ e : {e // e ∈ a1S0 p H}, IsMed p e.1 → φ e ∈ Cmed) ∧
      (∀ c ∈ Cmed, ((cover (a1S0 p H) φ c).card : ℝ) ≤ p.γ1 * (n : ℝ)) ∧
      (∀ c : Fin n, c ∉ Cmed → ¬ HasHugeInClass p n (a1S0 p H) φ c →
        ((cover (a1S0 p H) φ c).card : ℝ) ≤ p.β * (n : ℝ)) ∧
      (∀ c : Fin n, HasHugeInClass p n (a1S0 p H) φ c →
        classCard (a1S0 p H) φ c = 1) ∧
      (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff ∪ Cfinal = Finset.univ) ∧
      Disjoint Cmed Cdiff ∧ Disjoint (Cmed ∪ Cdiff) Chuge ∧
      Disjoint (Cmed ∪ Cdiff ∪ Chuge) Cmain ∧
      Disjoint (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain) Cbuff ∧
      Disjoint (Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff) Cfinal ∧
      (∀ c ∈ Cbuff ∪ Cfinal, ∀ e : {e // e ∈ a1S0 p H}, φ e ≠ c) ∧
      (Cdiff.card ≤ 1) ∧
      (∀ c ∈ Cdiff, ∃ e : Finset V, e ∈ H ∧ IsHuge p n e ∧
        colourClass (a1S0 p H) φ c = {e}) ∧
      (∀ c ∈ Chuge, ¬ IsDifficult p.ε1 H (colourClass (a1S0 p H) φ c) ∧
        ∃ e : Finset V, e ∈ H ∧ IsHuge p n e ∧ colourClass (a1S0 p H) φ c = {e}) ∧
      (∀ c : Fin n, HasHugeInClass p n (a1S0 p H) φ c →
        c ∈ Cmed ∨ c ∈ Cdiff ∨ c ∈ Chuge) ∧
      (((Chuge ∪ Cdiff).card : ℝ) ≤ 32 / p.β ^ 2) ∧
      (Cmain.card = A1D p n) ∧
      (Cbuff.card = A1D' p n) ∧
      ((1 - p.ρ1) * (n : ℝ) ≤ ((Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff).card : ℝ)) ∧
      (((Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff).card : ℝ) ≤
        (1 - p.ρ1 + 15 * Real.sqrt p.γ1) * (n : ℝ)) ∧
      (∀ e ∈ H, (e ∩ a1U p n H).Nonempty → (e.card : ℝ) ≤ p.ε1 * (n : ℝ)) ∧
      (∀ e ∈ H, e.card ≤ p.r1 →
        ((H.filter (fun f => p.r0 < f.card ∧ (e ∩ f).Nonempty)).card : ℝ) ≤
          2 * (p.r1 : ℝ) * (n : ℝ) / (p.r0 : ℝ)) ∧
      (Rres = Rabs ∪ Rreg) ∧
      (IsAbsorber (p.ρ1 / 2) p.ξ p.ξ p.ε1 H.val (a1Fam p n H φ) Rabs) ∧
      (IsLowerRegularIn (p.ρ1 / 2) p.ξ (a1G' p n H) Rabs) ∧
      (IsRegularisingReservoir p.ρ1 p.ξ p.ε1 H Rabs Rreg) ∧
      (IsReservoirA2 p.ρ1 p.ξ p.ε1 H (a1Fam p n H φ) Rres) := by
  rcases hTypeA with ⟨hprop, hused, Cmed, hCmed_card, hCmed_med, hCmed_cov, hnonmed_cov, hhuge_class1⟩
  -- Step 2: Construct Type A2 reservoir via Prop 10.3 and Lemma 10.4
  let Fam := a1Fam p n H φ
  have hFam_card : (Fam.card : ℝ) ≤ (n : ℝ) ^ (Real.log (n : ℝ)) :=
    le_trans (by exact_mod_cast a1Fam_card_le p n H φ) (two_mul_add_two_le_rpow_log hn100)
  have huniv_Fam : (Finset.univ : Finset V) ∈ Fam := by
    unfold Fam a1Fam
    exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨Rrnd, _hRrnd_sub, hRabs_abs, hRabs_low, _hRrnd_res⟩ := h103_n Fam hFam_card
  let Rabs := Rrnd ∩ a1G' p n H
  have hRabs_abs' : IsAbsorber (p.ρ1 / 2) p.ξ p.ξ p.ε1 H.val Fam Rabs := hRabs_abs
  have hRabs_low' : IsLowerRegularIn (p.ρ1 / 2) p.ξ (a1G' p n H) Rabs := hRabs_low
  obtain ⟨Rreg, hRreg⟩ := h104_n Fam hFam_card huniv_Fam hFull Rabs hRabs_abs'
  let Rres := Rabs ∪ Rreg
  have hRres_A2 : IsReservoirA2 p.ρ1 p.ξ p.ε1 H Fam Rres :=
    ⟨Rabs, Rreg, rfl, hRabs_abs', by simpa [a1G', a1U, hcard] using hRabs_low', hRreg⟩
  -- Step 3: Partition Fin n into Cmed, Cdiff, Chuge, Cmain, Cbuff, Cfinal
  let S0 := a1S0 p H
  let Cdiff : Finset (Fin n) :=
    Finset.univ.filter (fun c => c ∉ Cmed ∧ HasHugeInClass p n S0 φ c ∧
      IsDifficult p.ε1 H (colourClass S0 φ c))
  let Chuge : Finset (Fin n) :=
    Finset.univ.filter (fun c => c ∉ Cmed ∧ HasHugeInClass p n S0 φ c ∧
      ¬ IsDifficult p.ε1 H (colourClass S0 φ c))
  have hCdiff_card : Cdiff.card ≤ 1 := by
    refine Finset.card_le_one.mpr (fun c1 hc1 c2 hc2 => ?_)
    rw [Finset.mem_filter] at hc1 hc2
    obtain ⟨e1, he1S, _, heq1⟩ := colourClass_eq_singleton_of_huge (hhuge_class1 c1 hc1.2.2.1) hc1.2.2.1
    obtain ⟨e2, he2S, _, heq2⟩ := colourClass_eq_singleton_of_huge (hhuge_class1 c2 hc2.2.2.1) hc2.2.2.1
    have hd1 : IsDifficult p.ε1 H {e1} := heq1 ▸ hc1.2.2.2
    have hd2 : IsDifficult p.ε1 H {e2} := heq2 ▸ hc2.2.2.2
    have he1H : e1 ∈ H := (Finset.mem_filter.mp he1S).1
    have he2H : e2 ∈ H := (Finset.mem_filter.mp he2S).1
    have he12 : e1 = e2 := claim1_4_unique hlin he1H he2H hd1 hd2
    have hm1 : e1 ∈ colourClass S0 φ c1 := by rw [heq1]; exact Finset.mem_singleton_self _
    have hm2 : e1 ∈ colourClass S0 φ c2 := by rw [he12, heq2]; exact Finset.mem_singleton_self _
    rw [mem_colourClass_iff] at hm1 hm2
    rcases hm1 with ⟨_, hφ1⟩
    rcases hm2 with ⟨_, hφ2⟩
    exact hφ1.symm.trans hφ2
  have hChuge_diff_card : ((Chuge ∪ Cdiff).card : ℝ) ≤ 32 / p.β ^ 2 := by
    have hinj : (Chuge ∪ Cdiff).card ≤ (H.filter (fun e => p.β * (n : ℝ) / 4 ≤ (e.card : ℝ))).card := by
      have hex : ∀ c ∈ Chuge ∪ Cdiff, ∃ e : Finset V, e ∈ H ∧ IsHuge p n e ∧ colourClass S0 φ c = {e} := by
        intro c hc
        rcases Finset.mem_union.mp hc with hc | hc
        · rw [Finset.mem_filter] at hc
          obtain ⟨e, heS, hh, heq⟩ := colourClass_eq_singleton_of_huge (hhuge_class1 c hc.2.2.1) hc.2.2.1
          exact ⟨e, (Finset.mem_filter.mp heS).1, hh, heq⟩
        · rw [Finset.mem_filter] at hc
          obtain ⟨e, heS, hh, heq⟩ := colourClass_eq_singleton_of_huge (hhuge_class1 c hc.2.2.1) hc.2.2.1
          exact ⟨e, (Finset.mem_filter.mp heS).1, hh, heq⟩
      refine Finset.card_le_card_of_injOn (fun c => if hc : c ∈ Chuge ∪ Cdiff then Classical.choose (hex c hc) else ∅) ?_ ?_
      · intro c hc
        dsimp only
        rw [dif_pos hc]
        have hspec := Classical.choose_spec (hex c hc)
        exact Finset.mem_filter.mpr ⟨hspec.1, hspec.2.1⟩
      · intro c1 hc1 c2 hc2 heq
        dsimp only at heq
        rw [Finset.mem_coe] at hc1 hc2
        rw [dif_pos hc1, dif_pos hc2] at heq
        have h1 : colourClass S0 φ c1 = {Classical.choose (hex c1 hc1)} := (Classical.choose_spec (hex c1 hc1)).2.2
        have h2 : colourClass S0 φ c2 = {Classical.choose (hex c2 hc2)} := (Classical.choose_spec (hex c2 hc2)).2.2
        have hm1 : Classical.choose (hex c1 hc1) ∈ colourClass S0 φ c1 :=
          (Finset.ext_iff.mp h1 _).mpr (Finset.mem_singleton_self _)
        have hm2 : Classical.choose (hex c2 hc2) ∈ colourClass S0 φ c2 :=
          (Finset.ext_iff.mp h2 _).mpr (Finset.mem_singleton_self _)
        rw [← heq] at hm2
        rw [mem_colourClass_iff] at hm1 hm2
        rcases hm1 with ⟨_, hφ1⟩
        rcases hm2 with ⟨_, hφ2⟩
        exact hφ1.symm.trans hφ2
    exact le_trans (by exact_mod_cast hinj) (card_huge_edges_le_sq hlin hcard hβ hn_β8)
  -- Define Clarge = coloursUsed S0 φ \ (Cmed ∪ Cdiff ∪ Chuge)
  let C123 := Cmed ∪ Cdiff ∪ Chuge
  let Clarge := coloursUsed S0 φ \ C123
  -- Check D = A1D p n satisfies Clarge.card ≤ D ≤ (univ \ C123).card
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hD_le_real : (A1D p n : ℝ) ≤ (1 - p.ρ1) * ((n : ℝ) - 1) :=
    toNat_floor_le (by nlinarith only [hρ1_q, hnR1])
  have hD_ge_real : (1 - p.ρ1) * ((n : ℝ) - 1) - 1 < (A1D p n : ℝ) :=
    sub_one_lt_toNat_floor (by nlinarith only [hρ1_q, hnR1])
  have hClarge_le_D : Clarge.card ≤ A1D p n := by
    have h1 : (Clarge.card : ℝ) ≤ (1 - p.σ) * (n : ℝ) :=
      le_trans (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) hused
    have h2 : (1 - p.σ) * (n : ℝ) ≤ (A1D p n : ℝ) := by
      nlinarith only [hD_ge_real, hρ1_σ, hρ1, hn_σ, hnR1]
    exact_mod_cast le_trans h1 h2
  have hC123_card_le : (C123.card : ℝ) ≤ (p.γ1 + Real.sqrt p.γ1 / 2) * (n : ℝ) := by
    have h1 : C123.card ≤ Cmed.card + (Chuge ∪ Cdiff).card := by
      have hsub : C123 ⊆ Cmed ∪ (Chuge ∪ Cdiff) := by
        intro x hx; simp only [C123, Finset.mem_union] at hx ⊢; tauto
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcast : (C123.card : ℝ) ≤ (Cmed.card : ℝ) + ((Chuge ∪ Cdiff).card : ℝ) := by exact_mod_cast h1
    linarith
  have hrem1_ge_D : A1D p n ≤ (Finset.univ \ C123).card := by
    have hadd : (Finset.univ \ C123).card + C123.card = n := by
      rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have : C123.card ≤ n := by
        calc C123.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      omega
    have hcast : ((Finset.univ \ C123).card : ℝ) + (C123.card : ℝ) = (n : ℝ) := by exact_mod_cast hadd
    have : (A1D p n : ℝ) ≤ ((Finset.univ \ C123).card : ℝ) := by
      nlinarith only [hcast, hC123_card_le, hD_le_real, hsqrtγ1, hγ1_le_sqrt, hρ1, hρ1_q, hnR1]
    exact_mod_cast this
  -- Choose Cmain with Clarge ⊆ Cmain ⊆ univ \ C123 and Cmain.card = A1D p n
  have hClarge_sub : Clarge ⊆ Finset.univ \ C123 := by
    intro x hx; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
  have hpad_le : A1D p n - Clarge.card ≤ ((Finset.univ \ C123) \ Clarge).card := by
    rw [Finset.card_sdiff hClarge_sub]; omega
  obtain ⟨Cpad, hCpad_sub, hCpad_card⟩ := Finset.exists_subset_card_eq hpad_le
  let Cmain := Clarge ∪ Cpad
  have hCmain_sub : Cmain ⊆ Finset.univ \ C123 :=
    Finset.union_subset hClarge_sub (Finset.Subset.trans hCpad_sub Finset.sdiff_subset)
  have hCmain_card : Cmain.card = A1D p n := by
    have hdisj : Disjoint Clarge Cpad :=
      Disjoint.mono_right hCpad_sub Finset.disjoint_sdiff
    rw [Finset.card_union_of_disjoint hdisj, hCpad_card]
    omega
  -- Choose Cbuff ⊆ univ \ (C123 ∪ Cmain) of card A1D' p n
  have hD'_le_real : (A1D' p n : ℝ) ≤ 10 * Real.sqrt p.γ1 * (A1D p n : ℝ) :=
    toNat_floor_le (by positivity)
  have hD'_le_rem : A1D' p n ≤ (Finset.univ \ (C123 ∪ Cmain)).card := by
    have hadd : (Finset.univ \ (C123 ∪ Cmain)).card + (C123 ∪ Cmain).card = n := by
      rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have : (C123 ∪ Cmain).card ≤ n := by
        calc (C123 ∪ Cmain).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      omega
    have hdisj123m : Disjoint C123 Cmain := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (hCmain_sub hx2)).2 hx1
    rw [Finset.card_union_of_disjoint hdisj123m, hCmain_card] at hadd
    have hcast : ((Finset.univ \ (C123 ∪ Cmain)).card : ℝ) + (C123.card : ℝ) + (A1D p n : ℝ) = (n : ℝ) := by
      have : (Finset.univ \ (C123 ∪ Cmain)).card + C123.card + A1D p n = n := by omega
      exact_mod_cast this
    have hD'_n : (A1D' p n : ℝ) ≤ 10 * Real.sqrt p.γ1 * (n : ℝ) := by
      have hDn : (A1D p n : ℝ) ≤ (n : ℝ) := by nlinarith only [hD_le_real, hρ1, hnR1]
      nlinarith only [hD'_le_real, hDn, Real.sqrt_nonneg p.γ1]
    have : (A1D' p n : ℝ) ≤ ((Finset.univ \ (C123 ∪ Cmain)).card : ℝ) := by
      nlinarith only [hcast, hC123_card_le, hD_le_real, hD'_n, hsqrtγ1, hγ1_le_sqrt, hρ1, hρ1_q, hnR1]
    exact_mod_cast this
  obtain ⟨Cbuff, hCbuff_sub, hCbuff_card⟩ := Finset.exists_subset_card_eq hD'_le_rem
  let Cfinal := Finset.univ \ (C123 ∪ Cmain ∪ Cbuff)
  -- Verify disjointness and bounds
  have hdisj_md : Disjoint Cmed Cdiff := by
    rw [Finset.disjoint_left]; intro c hcm hcd; exact (Finset.mem_filter.mp hcd).2.1 hcm
  have hdisj_mdh : Disjoint (Cmed ∪ Cdiff) Chuge := by
    rw [Finset.disjoint_left]; intro c h1 h2
    rw [Finset.mem_filter] at h2
    rcases Finset.mem_union.mp h1 with hcm | hcd
    · exact h2.2.1 hcm
    · exact h2.2.2.2 (Finset.mem_filter.mp hcd).2.2.2
  have hdisj_123m : Disjoint C123 Cmain := by
    rw [Finset.disjoint_left]; intro c h1 h2; exact (Finset.mem_sdiff.mp (hCmain_sub h2)).2 h1
  have hdisj_123mb : Disjoint (C123 ∪ Cmain) Cbuff := by
    rw [Finset.disjoint_left]; intro c h1 h2; exact (Finset.mem_sdiff.mp (hCbuff_sub h2)).2 h1
  have hdisj_allf : Disjoint (C123 ∪ Cmain ∪ Cbuff) Cfinal := Finset.disjoint_sdiff
  have hunion_all : Cmed ∪ Cdiff ∪ Chuge ∪ Cmain ∪ Cbuff ∪ Cfinal = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hT1 : ∀ c ∈ Cbuff ∪ Cfinal, ∀ e : {e // e ∈ S0}, φ e ≠ c := by
    intro c hc e hφe
    have hc_used : c ∈ coloursUsed S0 φ := Finset.mem_image.mpr ⟨e, Finset.mem_univ _, hφe⟩
    have hnot123 : c ∉ C123 ∧ c ∉ Cmain := by
      rcases Finset.mem_union.mp hc with hcb | hcf
      · have hs := Finset.mem_sdiff.mp (hCbuff_sub hcb)
        exact ⟨fun h => hs.2 (Finset.mem_union_left _ h), fun h => hs.2 (Finset.mem_union_right _ h)⟩
      · have hs := Finset.mem_sdiff.mp hcf
        exact ⟨fun h => hs.2 (Finset.mem_union_left _ (Finset.mem_union_left _ h)),
          fun h => hs.2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩
    have hc_large : c ∈ Clarge := Finset.mem_sdiff.mpr ⟨hc_used, hnot123.1⟩
    exact hnot123.2 (Finset.mem_union_left _ hc_large)
  have hprev_card_eq : (C123 ∪ Cmain ∪ Cbuff).card = C123.card + A1D p n + A1D' p n := by
    rw [Finset.card_union_of_disjoint hdisj_123mb, Finset.card_union_of_disjoint hdisj_123m,
      hCmain_card, hCbuff_card]
  have hprev_lo : (1 - p.ρ1) * (n : ℝ) ≤ ((C123 ∪ Cmain ∪ Cbuff).card : ℝ) := by
    rw [hprev_card_eq]
    have hD'_ge : 10 * Real.sqrt p.γ1 * (A1D p n : ℝ) - 1 < (A1D' p n : ℝ) :=
      sub_one_lt_toNat_floor (by positivity)
    have hcast : ((C123.card + A1D p n + A1D' p n : ℕ) : ℝ) =
        (C123.card : ℝ) + (A1D p n : ℝ) + (A1D' p n : ℝ) := by push_cast; ring
    rw [hcast]
    have hsqrt_n : 10 ≤ 10 * Real.sqrt p.γ1 * (A1D p n : ℝ) := by
      have hβ2_le1 : p.β ^ 2 ≤ 1 := by nlinarith only [hβ, hβ_le1]
      have h32 : 32 ≤ 32 / p.β ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hβ)]; linarith
      have h64 : 64 ≤ Real.sqrt p.γ1 * (n : ℝ) := by linarith
      have hD_half : (n : ℝ) / 2 ≤ (A1D p n : ℝ) := by nlinarith only [hD_ge_real, hρ1_q, hnR100]
      nlinarith only [h64, hD_half, Real.sqrt_nonneg p.γ1]
    have hC123_nn : (0 : ℝ) ≤ (C123.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hprev_hi : ((C123 ∪ Cmain ∪ Cbuff).card : ℝ) ≤ (1 - p.ρ1 + 15 * Real.sqrt p.γ1) * (n : ℝ) := by
    rw [hprev_card_eq]
    have hcast : ((C123.card + A1D p n + A1D' p n : ℕ) : ℝ) =
        (C123.card : ℝ) + (A1D p n : ℝ) + (A1D' p n : ℝ) := by push_cast; ring
    rw [hcast]
    have hDn : (A1D p n : ℝ) ≤ (n : ℝ) := by nlinarith only [hD_le_real, hρ1, hnR1]
    have hD'_n : (A1D' p n : ℝ) ≤ 10 * Real.sqrt p.γ1 * (n : ℝ) := by
      nlinarith only [hD'_le_real, hDn, Real.sqrt_nonneg p.γ1]
    nlinarith only [hC123_card_le, hD_le_real, hD'_n, hγ1_le_sqrt, hρ1_q, hnR1]
  refine ⟨Cmed, Cdiff, Chuge, Cmain, Cbuff, Cfinal, Rres, Rabs, Rreg,
    hprop, hCmed_card, hCmed_med, hCmed_cov, hnonmed_cov, hhuge_class1,
    hunion_all, hdisj_md, hdisj_mdh, hdisj_123m, hdisj_123mb, hdisj_allf,
    hT1, hCdiff_card, ?_, ?_, ?_, hChuge_diff_card, hCmain_card, hCbuff_card,
    hprev_lo, hprev_hi, ?_, ?_, rfl, hRabs_abs', hRabs_low', hRreg, hRres_A2⟩
  · intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨e, heS, hh, heq⟩ := colourClass_eq_singleton_of_huge (hhuge_class1 c hc.2.2.1) hc.2.2.1
    exact ⟨e, (Finset.mem_filter.mp heS).1, hh, heq⟩
  · intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨e, heS, hh, heq⟩ := colourClass_eq_singleton_of_huge (hhuge_class1 c hc.2.2.1) hc.2.2.1
    exact ⟨hc.2.2.2, e, (Finset.mem_filter.mp heS).1, hh, heq⟩
  · intro c hh
    by_cases hcm : c ∈ Cmed
    · exact Or.inl hcm
    · by_cases hd : IsDifficult p.ε1 H (colourClass S0 φ c)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcm, hh, hd⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcm, hh, hd⟩))
  · intro e he hU
    exact claim1_1 hlin hcard hn_ε2 he hU
  · intro e _ he_card
    exact claim1_2 hlin hcard hr0 he_card

theorem chain_steps1to3 (h10 : Sec10Bundle) : Chain A2Data := by
  obtain ⟨ρ0_104, hρ0_104, hρ0_104_le, h104⟩ := h10.lemma104
  intro ε2 _ _
  refine ⟨1, zero_lt_one, le_rfl, fun ρ2 _ _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun γ2 _ _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun δ _ _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun σ hσ _ => ?_⟩
  let ρ10 : ℝ := min ρ0_104 (min (σ / 4) (1 / 4))
  have hρ10_pos : 0 < ρ10 := lt_min hρ0_104 (lt_min (by linarith) (by norm_num))
  have hρ10_le1 : ρ10 ≤ 1 := le_trans (min_le_left _ _) hρ0_104_le
  refine ⟨ρ10, hρ10_pos, hρ10_le1, fun ρ1 hρ1 hρ1_le => ?_⟩
  have hρ1_104 : ρ1 ≤ ρ0_104 := le_trans hρ1_le (min_le_left _ _)
  have hρ1_σ : ρ1 ≤ σ / 4 := le_trans hρ1_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hρ1_q : ρ1 ≤ 1 / 4 := le_trans hρ1_le (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨ε0_104, hε0_104, hε0_104_le, h104⟩ := h104 ρ1 hρ1 hρ1_104
  let ε10 : ℝ := min ε0_104 (ρ1 / 20)
  have hε10_pos : 0 < ε10 := lt_min hε0_104 (by linarith)
  have hε10_le1 : ε10 ≤ 1 := le_trans (min_le_left _ _) hε0_104_le
  refine ⟨ε10, hε10_pos, hε10_le1, fun ε1 hε1 hε1_le => ?_⟩
  have hε1_104 : ε1 ≤ ε0_104 := le_trans hε1_le (min_le_left _ _)
  have hε1_ρ1 : ε1 ≤ ρ1 / 20 := le_trans hε1_le (min_le_right _ _)
  obtain ⟨ξ0_104, hξ0_104, hξ0_104_le, h104⟩ := h104 ε1 hε1 hε1_104
  let γ10 : ℝ := min (1 / 4) ((ρ1 / 40) ^ 2)
  have hγ10_pos : 0 < γ10 := lt_min (by norm_num) (sq_pos_of_pos (by linarith))
  have hγ10_le1 : γ10 ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  refine ⟨γ10, hγ10_pos, hγ10_le1, fun γ1 hγ1 hγ1_le => ?_⟩
  have hγ1_sq : γ1 ≤ (ρ1 / 40) ^ 2 := le_trans hγ1_le (min_le_right _ _)
  have hsqrtγ1 : Real.sqrt γ1 ≤ ρ1 / 40 := by
    have := Real.sqrt_le_sqrt hγ1_sq
    rwa [Real.sqrt_sq (by linarith)] at this
  have hγ1_le_sqrt : γ1 ≤ Real.sqrt γ1 := by
    have h1 : γ1 ≤ 1 := le_trans hγ1_le (le_trans (min_le_left _ _) (by norm_num))
    have h2 : γ1 ^ 2 ≤ γ1 := by nlinarith
    have := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq hγ1.le] at this
  refine ⟨1, zero_lt_one, le_rfl, fun κ _ _ => ?_⟩
  refine ⟨1, zero_lt_one, le_rfl, fun β hβ hβ_le1 => ?_⟩
  refine ⟨1, le_rfl, fun r1 _ => ?_⟩
  let ξ0 : ℝ := min ξ0_104 (1 / 2)
  have hξ0_pos : 0 < ξ0 := lt_min hξ0_104 (by norm_num)
  have hξ0_le1 : ξ0 ≤ 1 := le_trans (min_le_left _ _) hξ0_104_le
  refine ⟨ξ0, hξ0_pos, hξ0_le1, fun ξ hξ hξ_le => ?_⟩
  have hξ_104 : ξ ≤ ξ0_104 := le_trans hξ_le (min_le_left _ _)
  have hξ_lt1 : ξ < 1 := lt_of_le_of_lt (le_trans hξ_le (min_le_right _ _)) (by norm_num)
  obtain ⟨n0_104, hn0_104, h104⟩ := h104 ξ hξ hξ_104
  obtain ⟨n0_103, hn0_103, h103⟩ := h10.prop103 (ρ1 / 2) ε1 ξ (by linarith) (by linarith)
    hε1 (by linarith) hξ hξ_lt1
  refine ⟨1, le_rfl, fun r0 hr0 => ?_⟩
  let N_arith : ℕ :=
    max 100 (max (Nat.ceil (8 / β)) (max (Nat.ceil (2 / ε1))
      (max (Nat.ceil (64 / (β ^ 2 * Real.sqrt γ1))) (max (Nat.ceil (10 / ρ1)) (Nat.ceil (10 / σ))))))
  let n0 : ℕ := max n0_103 (max n0_104 N_arith)
  refine ⟨n0, le_trans hn0_103 (le_max_left _ _), fun n hn => ?_⟩
  have hn_103 : n0_103 ≤ n := le_trans (le_max_left _ _) hn
  have hn_104 : n0_104 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_arith : N_arith ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn100 : 100 ≤ n := le_trans (le_max_left _ _) hn_arith
  have hn_β8 : 8 ≤ β * (n : ℝ) := by
    have hceil : Nat.ceil (8 / β) ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_arith
    have h1 : 8 / β ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    rw [div_le_iff₀ hβ] at h1; linarith
  have hn_ε2 : 2 ≤ ε1 * (n : ℝ) := by
    have hceil : Nat.ceil (2 / ε1) ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn_arith
    have h1 : 2 / ε1 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    rw [div_le_iff₀ hε1] at h1; linarith
  have hn_huge : 32 / β ^ 2 ≤ Real.sqrt γ1 * (n : ℝ) / 2 := by
    have hceil : Nat.ceil (64 / (β ^ 2 * Real.sqrt γ1)) ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn_arith
    have h1 : 64 / (β ^ 2 * Real.sqrt γ1) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    have hpos : 0 < β ^ 2 * Real.sqrt γ1 := mul_pos (sq_pos_of_pos hβ) (Real.sqrt_pos.mpr hγ1)
    rw [div_le_iff₀ hpos] at h1
    rw [div_le_iff₀ (sq_pos_of_pos hβ)]
    linarith
  have hn_ρ1 : 10 ≤ ρ1 * (n : ℝ) := by
    have hceil : Nat.ceil (10 / ρ1) ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hn_arith
    have h1 : 10 / ρ1 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    rw [div_le_iff₀ hρ1] at h1; linarith
  have hn_σ : 10 ≤ σ * (n : ℝ) := by
    have hceil : Nat.ceil (10 / σ) ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hn_arith
    have h1 : 10 / σ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    rw [div_le_iff₀ hσ] at h1; linarith
  intro V _ _ hcard H φ hlin _hge2 hTypeA hFull
  exact steps1to3_pointwise ⟨r0, r1, ξ, β, κ, γ1, ε1, ρ1, σ, δ, γ2, ρ2, ε2⟩ n hcard H φ
    hlin hTypeA hFull hρ1 hρ1_σ hρ1_q hγ1 hsqrtγ1 hγ1_le_sqrt hβ hβ_le1 hr0
    hn100 hn_β8 hn_ε2 hn_huge hn_σ
    (h103 n hn_103 hcard H hlin) (h104 n hn_104 hcard H hlin)

end ErdosFaberLovasz.Impl.Ext11.Sec11.TypeA2.Steps1To3
