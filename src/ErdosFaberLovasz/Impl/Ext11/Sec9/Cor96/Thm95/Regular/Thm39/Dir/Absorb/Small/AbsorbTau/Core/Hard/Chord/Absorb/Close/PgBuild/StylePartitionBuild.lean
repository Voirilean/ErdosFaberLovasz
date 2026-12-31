import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild.Params
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild.ColorChernoff
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice.PairSample

/-!
# 50-style partition construction with `D'` and `V0` degree preservation (`Close/PgBuild`)
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseV3Aux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.Slice

section StyleBuild

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma partition_fin_of_sum_eq :
    ∀ (k : ℕ) (Pool : Finset V) (need : Fin k → ℕ),
      (∑ b : Fin k, need b) = Pool.card →
      ∃ Add : Fin k → Finset V,
        (∀ b, Add b ⊆ Pool) ∧
        (∀ b, (Add b).card = need b) ∧
        (∀ b1 b2, b1 ≠ b2 → Disjoint (Add b1) (Add b2)) ∧
        Finset.univ.biUnion Add = Pool
  | 0, Pool, need, hsum => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      have hP : Pool = ∅ := Finset.card_eq_zero.mp hsum.symm
      exact ⟨Fin.elim0, fun b => b.elim0, fun b => b.elim0, fun b => b.elim0, by simp [hP]⟩
  | k + 1, Pool, need, hsum => by
      rw [Fin.sum_univ_castSucc] at hsum
      have hlast_le : need (Fin.last k) ≤ Pool.card := by omega
      obtain ⟨Slast, hSlast_sub, hSlast_card⟩ := Finset.exists_subset_card_eq hlast_le
      have hrem_card : (∑ i : Fin k, need i.castSucc) = (Pool \ Slast).card := by
        rw [Finset.card_sdiff hSlast_sub, hSlast_card]; omega
      obtain ⟨Add', hsub', hcard', hdisj', hcov'⟩ :=
        partition_fin_of_sum_eq k (Pool \ Slast) (fun i => need i.castSucc) hrem_card
      let Add : Fin (k + 1) → Finset V := Fin.snoc Add' Slast
      refine ⟨Add, ?_, ?_, ?_, ?_⟩
      · intro b
        refine Fin.lastCases ?_ (fun i => ?_) b
        · simpa [Add] using hSlast_sub
        · simp only [Add, Fin.snoc_castSucc]
          exact (hsub' i).trans Finset.sdiff_subset
      · intro b
        refine Fin.lastCases ?_ (fun i => ?_) b
        · simpa [Add] using hSlast_card
        · simpa [Add] using hcard' i
      · intro b1 b2
        refine Fin.lastCases ?_ (fun i1 => ?_) b1 <;> refine Fin.lastCases ?_ (fun i2 => ?_) b2 <;> intro hne
        · exact (hne rfl).elim
        · simp only [Add, Fin.snoc_last, Fin.snoc_castSucc]
          exact Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_sdiff.mp (hsub' i2 hv2)).2 hv1
        · simp only [Add, Fin.snoc_last, Fin.snoc_castSucc]
          exact Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_sdiff.mp (hsub' i1 hv1)).2 hv2
        · simp only [Add, Fin.snoc_castSucc]
          exact hdisj' i1 i2 (fun h => hne (congrArg Fin.castSucc h))
      · ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨b, hb⟩
          refine Fin.lastCases (fun hb' => hSlast_sub (by simpa [Add] using hb'))
            (fun i hb' => Finset.sdiff_subset (hsub' i (by simpa [Add] using hb'))) b hb
        · intro hv
          by_cases hvs : v ∈ Slast
          · exact ⟨Fin.last k, by simpa [Add] using hvs⟩
          · have hv' : v ∈ Finset.univ.biUnion Add' := by
              rw [hcov']; exact Finset.mem_sdiff.mpr ⟨hv, hvs⟩
            rcases Finset.mem_biUnion.mp hv' with ⟨i, _, hi⟩
            exact ⟨i.castSucc, by simpa [Add] using hi⟩

omit [Fintype V] in
/-- Rebalances a 50-partition `P` of `A` (`|A| = m`) into an exact near-equal 50-partition `Q`,
removing at most `(P b).card - m / 50` elements from each bucket `P b`. -/
lemma rebalance_partition (A : Finset V) (m : ℕ) (hA : A.card = m)
    (P : Fin 50 → Finset V)
    (hP_disj : ∀ b1 b2, b1 ≠ b2 → Disjoint (P b1) (P b2))
    (hP_cov : Finset.univ.biUnion P = A) :
    ∃ Q : Fin 50 → Finset V,
      (∀ b, Q b ⊆ A) ∧
      (∀ b1 b2, b1 ≠ b2 → Disjoint (Q b1) (Q b2)) ∧
      Finset.univ.biUnion Q = A ∧
      (∀ b, (Q b).card = m / 50 ∨ (Q b).card = m / 50 + 1) ∧
      (∀ b, (P b \ Q b).card ≤ (P b).card - m / 50) := by
  let target : Fin 50 → ℕ := fun b => m / 50 + if b.1 < m % 50 then 1 else 0
  have hsum_target : ∑ b : Fin 50, target b = m := by
    simp only [target, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_boole, Nat.cast_id]
    have hflt : (Finset.univ.filter (fun b : Fin 50 => b.1 < m % 50)).card = m % 50 := by
      have hlt : m % 50 < 50 := Nat.mod_lt m (by norm_num)
      trans (Finset.range (m % 50)).card
      · refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
        · intro b hb; exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
        · intro _ _ _ _ h; exact Fin.ext h
        · intro r hr
          have hr' : r < m % 50 := Finset.mem_range.mp hr
          exact ⟨⟨r, lt_trans hr' hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩
      · exact Finset.card_range _
    rw [hflt]; omega
  have hexK : ∀ b : Fin 50, ∃ Kb ⊆ P b, Kb.card = min (P b).card (target b) :=
    fun b => Finset.exists_subset_card_eq (Nat.min_le_left _ _)
  choose K hK_sub hK_card using hexK
  have hK_disj : ∀ b1 b2, b1 ≠ b2 → Disjoint (K b1) (K b2) :=
    fun b1 b2 hne => (hP_disj b1 b2 hne).mono (hK_sub b1) (hK_sub b2)
  have hK_union_sub : Finset.univ.biUnion K ⊆ A := by
    rw [← hP_cov]; exact Finset.biUnion_mono (fun b _ => hK_sub b)
  let Pool : Finset V := A \ Finset.univ.biUnion K
  let need : Fin 50 → ℕ := fun b => target b - (K b).card
  have hsum_need : ∑ b : Fin 50, need b = Pool.card := by
    have hK_le : ∀ b : Fin 50, (K b).card ≤ target b := fun b => (hK_card b) ▸ Nat.min_le_right _ _
    have hadd : (∑ b : Fin 50, need b) + (∑ b : Fin 50, (K b).card) = ∑ b : Fin 50, target b := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => Nat.sub_add_cancel (hK_le b)
    have hKu_card : (Finset.univ.biUnion K).card = ∑ b : Fin 50, (K b).card :=
      Finset.card_biUnion fun b1 _ b2 _ hne => hK_disj b1 b2 hne
    rw [Finset.card_sdiff hK_union_sub, hA, hKu_card]
    omega
  obtain ⟨Add, hAdd_sub, hAdd_card, hAdd_disj, hAdd_cov⟩ :=
    partition_fin_of_sum_eq 50 Pool need hsum_need
  let Q : Fin 50 → Finset V := fun b => K b ∪ Add b
  have hK_Add_disj : ∀ b1 b2, Disjoint (K b1) (Add b2) := fun b1 b2 => by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.mp (hAdd_sub b2 hv2)).2 (Finset.mem_biUnion.mpr ⟨b1, Finset.mem_univ _, hv1⟩)
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    exact Finset.union_subset ((hK_sub b).trans (hP_cov ▸ Finset.subset_biUnion_of_mem P (Finset.mem_univ b)))
      ((hAdd_sub b).trans Finset.sdiff_subset)
  · intro b1 b2 hne
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hK_disj b1 b2 hne, hK_Add_disj b1 b2⟩,
       Finset.disjoint_union_right.mpr ⟨(hK_Add_disj b2 b1).symm, hAdd_disj b1 b2 hne⟩⟩
  · ext v
    simp only [Q, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨b, hb | hb⟩
      · exact hK_union_sub (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hb⟩)
      · exact Finset.sdiff_subset (hAdd_sub b hb)
    · intro hv
      by_cases hKmem : v ∈ Finset.univ.biUnion K
      · rcases Finset.mem_biUnion.mp hKmem with ⟨b, _, hb⟩; exact ⟨b, Or.inl hb⟩
      · have hvP : v ∈ Finset.univ.biUnion Add := hAdd_cov.symm ▸ Finset.mem_sdiff.mpr ⟨hv, hKmem⟩
        rcases Finset.mem_biUnion.mp hvP with ⟨b, _, hb⟩; exact ⟨b, Or.inr hb⟩
  · intro b
    have hKb : (K b).card ≤ target b := (hK_card b) ▸ Nat.min_le_right _ _
    have hQb : (Q b).card = target b := by
      rw [Finset.card_union_of_disjoint (hK_Add_disj b b), hAdd_card b]
      exact Nat.add_sub_of_le hKb
    rw [hQb]; dsimp [target]; split_ifs <;> simp
  · intro b
    have hsub : P b \ Q b ⊆ P b \ K b := fun v hv =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ h)⟩
    have h1 : (P b \ Q b).card ≤ (P b \ K b).card := Finset.card_le_card hsub
    rw [Finset.card_sdiff (hK_sub b), hK_card b] at h1
    have ht : m / 50 ≤ target b := by dsimp [target]; omega
    omega

set_option maxHeartbeats 400000 in
/-- Builds a balanced 50-style partition `sty` preserving `D'` cyclic and `V0` degrees per style. -/
theorem build_style_partition {δ0 d : ℝ} (hδ0 : 0 < δ0) (hδ01 : δ0 < 1) (hd : 0 < d) (hd1 : d < 1)
    (L1 : ℕ) (hL1 : 7 ≤ L1) :
    ∃ n0 : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {L m n : ℕ} (hL : 0 < L),
      n0 ≤ n → Fintype.card V = n → L ≤ L1 →
      ∀ (D' : Finset (V × V)) (V0 : Finset V) (Vc : Fin L → Finset V),
      (∀ i, (Vc i).card = m) →
      (∀ i j, i ≠ j → Disjoint (Vc i) (Vc j)) →
      (∀ i, Disjoint V0 (Vc i)) →
      (∀ v, v ∈ V0 ∨ ∃ i, v ∈ Vc i) →
      (n : ℝ) ≤ 2 * (L : ℝ) * (m : ℝ) →
      (L : ℝ) * (m : ℝ) ≤ (n : ℝ) →
      (∀ i u, u ∈ Vc i → (7 / 8 : ℝ) * d * (m : ℝ) ≤
        (((Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ D')).card : ℝ)) →
      (∀ i w, w ∈ Vc (cycSucc hL i) → (7 / 8 : ℝ) * d * (m : ℝ) ≤
        (((Vc i).filter (fun u => (u, w) ∈ D')).card : ℝ)) →
      (∀ x ∈ V0, (3 * δ0 / 8 : ℝ) * (n : ℝ) ≤
        (((Finset.univ \ V0).filter (fun w => (x, w) ∈ D')).card : ℝ)) →
      (∀ x ∈ V0, (3 * δ0 / 8 : ℝ) * (n : ℝ) ≤
        (((Finset.univ \ V0).filter (fun u => (u, x) ∈ D')).card : ℝ)) →
      ∃ sty : StylePartition (m := m) (K := 50) Vc,
        (∀ i b u, u ∈ Vc i → ((d / 2) / 65) * (m : ℝ) ≤
          (((sty.style (cycSucc hL i) b).filter (fun w => (u, w) ∈ D')).card : ℝ)) ∧
        (∀ i b w, w ∈ Vc (cycSucc hL i) → ((d / 2) / 65) * (m : ℝ) ≤
          (((sty.style i b).filter (fun u => (u, w) ∈ D')).card : ℝ)) ∧
        (∀ x ∈ V0, ∀ b : Fin 50, (δ0 / 200) * (n : ℝ) ≤
          (((Finset.univ.biUnion fun i => sty.style i b).filter (fun w => (x, w) ∈ D')).card : ℝ)) ∧
        (∀ x ∈ V0, ∀ b : Fin 50, (δ0 / 200) * (n : ℝ) ≤
          (((Finset.univ.biUnion fun i => sty.style i b).filter (fun u => (u, x) ∈ D')).card : ℝ)) := by
  let δsz : ℝ := min (d / 10) (δ0 / 100)
  have hδsz0 : 0 < δsz := by positivity
  have hδsz1 : δsz ≤ 1 := le_trans (min_le_left _ _) (by linarith)
  let c1 : ℝ := δsz ^ 2 / 200
  let c2 : ℝ := min ((1 / 10 : ℝ) ^ 2 * (7 / 8 * d) / 200) ((1 / 10 : ℝ) ^ 2 * (3 * δ0 / 8) / 200)
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := by positivity
  obtain ⟨m1, hm1⟩ := nat_exp_bound c1 hc1
  obtain ⟨m2, hm2⟩ := nat_sq_exp_bound c2 hc2
  obtain ⟨m3, hm3⟩ := exists_nat_gt (2000 * (L1 : ℝ) / min d δ0)
  obtain ⟨m4, hm4⟩ := exists_nat_gt (200 * (L1 : ℝ))
  let m0 : ℕ := max (max m1 m2) (max m3 (max m4 100))
  refine ⟨2 * L1 * m0, ?_⟩
  intro V _ _ L m n hL hn_ge hn hLL1 D' V0 Vc hVc_card hVc_disj hV0_disj hcover
    hn_le_2Lm hLm_le_n hcyc_out hcyc_in hV0_out hV0_in
  have hm_ge : m0 ≤ m := by
    have hL1pos : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast (by omega : 0 < L1)
    have hLL1R : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
    have hnR : (2 * L1 * m0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have hmR : (m0 : ℝ) ≤ (m : ℝ) := by
      have hm0_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
      nlinarith
    exact_mod_cast hmR
  let V1 : Finset V := Finset.univ \ V0
  have hV1_eq : V1 = Finset.univ.biUnion Vc := blowup_V1_eq_biUnion V0 Vc hV0_disj hcover
  have hVc_sub_V1 : ∀ i : Fin L, Vc i ⊆ V1 := fun i v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h0 => Finset.disjoint_left.mp (hV0_disj i) h0 hv⟩
  let U : Finset (Finset V × Fin 50) :=
    Finset.univ.image (fun p : Fin L × Fin 50 => (Vc p.1, p.2))
  let L_out : Finset (Finset V × Fin 50) :=
    Finset.univ.biUnion fun i : Fin L =>
      ((Vc i) ×ˢ (Finset.univ : Finset (Fin 50))).image fun p =>
        ((Vc (cycSucc hL i)).filter (fun w => (p.1, w) ∈ D'), p.2)
  let L_in : Finset (Finset V × Fin 50) :=
    Finset.univ.biUnion fun i : Fin L =>
      ((Vc (cycSucc hL i)) ×ˢ (Finset.univ : Finset (Fin 50))).image fun p =>
        ((Vc i).filter (fun u => (u, p.1) ∈ D'), p.2)
  let L_v0o : Finset (Finset V × Fin 50) :=
    (V0 ×ˢ (Finset.univ : Finset (Fin 50))).image fun p =>
      (V1.filter (fun w => (p.1, w) ∈ D'), p.2)
  let L_v0i : Finset (Finset V × Fin 50) :=
    (V0 ×ˢ (Finset.univ : Finset (Fin 50))).image fun p =>
      (V1.filter (fun u => (u, p.1) ∈ D'), p.2)
  let Lfam : Finset (Finset V × Fin 50) := L_out ∪ L_in ∪ L_v0o ∪ L_v0i
  have hU_sub : ∀ p ∈ U, p.1 ⊆ V1 := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨⟨i, b⟩, _, rfl⟩; exact hVc_sub_V1 i
  have hL_sub : ∀ p ∈ Lfam, p.1 ⊆ V1 := by
    intro p hp
    simp only [Lfam, Finset.mem_union] at hp
    rcases hp with ((hp | hp) | hp) | hp
    · rcases Finset.mem_biUnion.mp hp with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp hi with ⟨⟨u, b⟩, _, rfl⟩
      exact (Finset.filter_subset _ _).trans (hVc_sub_V1 _)
    · rcases Finset.mem_biUnion.mp hp with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp hi with ⟨⟨w, b⟩, _, rfl⟩
      exact (Finset.filter_subset _ _).trans (hVc_sub_V1 _)
    · rcases Finset.mem_image.mp hp with ⟨⟨x, b⟩, _, rfl⟩; exact Finset.filter_subset _ _
    · rcases Finset.mem_image.mp hp with ⟨⟨x, b⟩, _, rfl⟩; exact Finset.filter_subset _ _
  have hm_m4 : 200 * (L1 : ℝ) < (m : ℝ) := lt_of_lt_of_le hm4
    (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm_ge)
  have hU_prob : (∑ p ∈ U, Real.exp (-(δsz ^ 2) * (p.1.card : ℝ) / 200)) < 1 / 4 := by
    have hcardU : (U.card : ℝ) ≤ 50 * (L1 : ℝ) := by
      have h1 : U.card ≤ L * 50 := (Finset.card_image_le).trans (by simp)
      have h2 : L * 50 ≤ 50 * L1 := by omega
      exact_mod_cast le_trans h1 h2
    have hterm : ∀ p ∈ U, Real.exp (-(δsz ^ 2) * (p.1.card : ℝ) / 200) ≤ Real.exp (-c1 * (m : ℝ)) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨i, b⟩, _, rfl⟩
      rw [hVc_card i]; exact Real.exp_le_exp.mpr (by dsimp [c1]; linarith)
    have hb1 := hm1 m (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm_ge)
    have h50 : (U.card : ℝ) ≤ 2 * (m : ℝ) := by linarith
    calc ∑ p ∈ U, Real.exp (-(δsz ^ 2) * (p.1.card : ℝ) / 200)
        ≤ ∑ _p ∈ U, Real.exp (-c1 * (m : ℝ)) := Finset.sum_le_sum hterm
      _ = (U.card : ℝ) * Real.exp (-c1 * (m : ℝ)) := by simp
      _ ≤ 2 * (m : ℝ) * Real.exp (-c1 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right h50 (Real.exp_pos _).le
      _ < 1 / 4 := hb1
  have hL_prob : (∑ p ∈ Lfam, Real.exp (-((1 / 10 : ℝ) ^ 2) * (p.1.card : ℝ) / 200)) < 1 / 4 := by
    have hcardL : (Lfam.card : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
      have h1 : L_out.card ≤ L * (m * 50) := (Finset.card_biUnion_le).trans (by
        calc ∑ i : Fin L, (((Vc i) ×ˢ (Finset.univ : Finset (Fin 50))).image _).card
            ≤ ∑ i : Fin L, ((Vc i) ×ˢ (Finset.univ : Finset (Fin 50))).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = L * (m * 50) := by simp [hVc_card])
      have h2 : L_in.card ≤ L * (m * 50) := (Finset.card_biUnion_le).trans (by
        calc ∑ i : Fin L, (((Vc (cycSucc hL i)) ×ˢ (Finset.univ : Finset (Fin 50))).image _).card
            ≤ ∑ i : Fin L, ((Vc (cycSucc hL i)) ×ˢ (Finset.univ : Finset (Fin 50))).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = L * (m * 50) := by simp [hVc_card])
      have h3 : L_v0o.card ≤ n * 50 := (Finset.card_image_le).trans (by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right 50 (hn ▸ Finset.card_le_univ V0))
      have h4 : L_v0i.card ≤ n * 50 := (Finset.card_image_le).trans (by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right 50 (hn ▸ Finset.card_le_univ V0))
      have htot : Lfam.card ≤ L_out.card + L_in.card + L_v0o.card + L_v0i.card := by
        dsimp only [Lfam]
        have := Finset.card_union_le (L_out ∪ L_in ∪ L_v0o) L_v0i
        have := Finset.card_union_le (L_out ∪ L_in) L_v0o
        have := Finset.card_union_le L_out L_in
        omega
      have htotR : (Lfam.card : ℝ) ≤ 100 * (L : ℝ) * (m : ℝ) + 100 * (n : ℝ) := by
        have : (Lfam.card : ℝ) ≤ (L * (m * 50) + L * (m * 50) + n * 50 + n * 50 : ℕ) := by
          exact_mod_cast le_trans htot (by omega)
        push_cast at this; linarith
      have hLL1R : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
      nlinarith only [htotR, hn_le_2Lm, hLL1R, hm0, hm_m4]
    have hterm : ∀ p ∈ Lfam,
        Real.exp (-((1 / 10 : ℝ) ^ 2) * (p.1.card : ℝ) / 200) ≤ Real.exp (-c2 * (m : ℝ)) := by
      intro p hp
      refine Real.exp_le_exp.mpr ?_
      have hmin : min (7 / 8 * d) (3 * δ0 / 8) * (m : ℝ) ≤ (p.1.card : ℝ) := by
        simp only [Lfam, Finset.mem_union] at hp
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
        have hml := min_le_left (7 / 8 * d) (3 * δ0 / 8)
        have hmr := min_le_right (7 / 8 * d) (3 * δ0 / 8)
        rcases hp with ((hp | hp) | hp) | hp
        · rcases Finset.mem_biUnion.mp hp with ⟨i, _, hi⟩
          rcases Finset.mem_image.mp hi with ⟨⟨u, b⟩, hub, rfl⟩
          have hco := hcyc_out i u (Finset.mem_product.mp hub).1
          exact (mul_le_mul_of_nonneg_right hml hm0).trans (by linarith only [hco])
        · rcases Finset.mem_biUnion.mp hp with ⟨i, _, hi⟩
          rcases Finset.mem_image.mp hi with ⟨⟨w, b⟩, hwb, rfl⟩
          have hci := hcyc_in i w (Finset.mem_product.mp hwb).1
          exact (mul_le_mul_of_nonneg_right hml hm0).trans (by linarith only [hci])
        · rcases Finset.mem_image.mp hp with ⟨⟨x, b⟩, hxb, rfl⟩
          have h1 := hV0_out x (Finset.mem_product.mp hxb).1
          have hL1' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
          have hmn : (m : ℝ) ≤ (n : ℝ) := by nlinarith only [hL1', hm0, hLm_le_n]
          have h2 : (3 * δ0 / 8) * (m : ℝ) ≤ (3 * δ0 / 8) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hmn (by linarith only [hδ0])
          exact (mul_le_mul_of_nonneg_right hmr hm0).trans (h2.trans h1)
        · rcases Finset.mem_image.mp hp with ⟨⟨x, b⟩, hxb, rfl⟩
          have h1 := hV0_in x (Finset.mem_product.mp hxb).1
          have hL1' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
          have hmn : (m : ℝ) ≤ (n : ℝ) := by nlinarith only [hL1', hm0, hLm_le_n]
          have h2 : (3 * δ0 / 8) * (m : ℝ) ≤ (3 * δ0 / 8) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hmn (by linarith only [hδ0])
          exact (mul_le_mul_of_nonneg_right hmr hm0).trans (h2.trans h1)
      have hc2_le : c2 ≤ (1 / 10 : ℝ) ^ 2 * min (7 / 8 * d) (3 * δ0 / 8) / 200 := by
        dsimp [c2]
        by_cases h : 7 / 8 * d ≤ 3 * δ0 / 8
        · rw [min_eq_left h]; exact min_le_left _ _
        · rw [min_eq_right (le_of_not_ge h)]; exact min_le_right _ _
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
      have h1 : c2 * (m : ℝ) ≤ ((1 / 10 : ℝ) ^ 2 * min (7 / 8 * d) (3 * δ0 / 8) / 200) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hc2_le hm0
      linarith only [hmin, h1]
    have hb2 := hm2 m (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm_ge)
    calc ∑ p ∈ Lfam, Real.exp (-((1 / 10 : ℝ) ^ 2) * (p.1.card : ℝ) / 200)
        ≤ ∑ _p ∈ Lfam, Real.exp (-c2 * (m : ℝ)) := Finset.sum_le_sum hterm
      _ = (Lfam.card : ℝ) * Real.exp (-c2 * (m : ℝ)) := by simp
      _ ≤ 2 * (m : ℝ) ^ 2 * Real.exp (-c2 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hcardL (Real.exp_pos _).le
      _ < 1 / 4 := hb2
  obtain ⟨ω, hωU, hωL⟩ := exists_good_50coloring V1 U Lfam (δU := δsz) (δL := (1 / 10 : ℝ))
    hδsz0 hδsz1 (by norm_num) hU_sub hL_sub (by linarith only [hU_prob, hL_prob])
  let P : Fin L → Fin 50 → Finset V := fun i b =>
    (Vc i).filter (fun v => ∃ hv : v ∈ V1, ω ⟨v, hv⟩ = b)
  have hP_rebal : ∀ i : Fin L, ∃ Q : Fin 50 → Finset V,
      (∀ b, Q b ⊆ Vc i) ∧
      (∀ b1 b2, b1 ≠ b2 → Disjoint (Q b1) (Q b2)) ∧
      Finset.univ.biUnion Q = Vc i ∧
      (∀ b, (Q b).card = m / 50 ∨ (Q b).card = m / 50 + 1) ∧
      (∀ b, (P i b \ Q b).card ≤ (P i b).card - m / 50) := by
    intro i
    refine rebalance_partition (Vc i) m (hVc_card i) (P i) ?_ ?_
    · intro b1 b2 hne
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_filter.mp hv1 with ⟨_, h1, heq1⟩
      rcases Finset.mem_filter.mp hv2 with ⟨_, _, heq2⟩
      exact hne (heq1.symm.trans heq2)
    · ext v
      simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨_, hv, _⟩; exact hv
      · intro hv; exact ⟨ω ⟨v, hVc_sub_V1 i hv⟩, hv, hVc_sub_V1 i hv, rfl⟩
  choose Q hQ_sub hQ_disj hQ_cov hQ_size hQ_diff using hP_rebal
  let sty : StylePartition (m := m) (K := 50) Vc :=
    { style := Q, subset := hQ_sub, disj := hQ_disj, cover := hQ_cov, size := hQ_size }
  have hdiff_le : ∀ i b, ((P i b \ Q i b).card : ℝ) ≤ δsz * ((m : ℝ) / 50) + 1 := by
    intro i b
    have hPcard : ((P i b).card : ℝ) ≤ (1 + δsz) * ((m : ℝ) / 50) := by
      have hmem : (Vc i, b) ∈ U := Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, rfl⟩
      have h1 := hωU (Vc i, b) hmem
      rw [hVc_card i] at h1
      exact h1
    have hdiv : (m : ℝ) / 50 - 1 ≤ ((m / 50 : ℕ) : ℝ) := by
      have hlt : m < 50 * (m / 50 + 1) := by omega
      have hltR : (m : ℝ) < 50 * (((m / 50 : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
      linarith
    have hsubN := hQ_diff i b
    by_cases hle : m / 50 ≤ (P i b).card
    · have hsubR : ((P i b \ Q i b).card : ℝ) ≤ ((P i b).card : ℝ) - ((m / 50 : ℕ) : ℝ) := by
        have : ((P i b \ Q i b).card : ℝ) ≤ (((P i b).card - m / 50 : ℕ) : ℝ) := by
          exact_mod_cast hsubN
        rw [Nat.cast_sub hle] at this; exact this
      linarith
    · have h0 : (P i b \ Q i b).card = 0 := by omega
      rw [h0]; simp; positivity
  have hm_m3 : 2000 * (L1 : ℝ) / min d δ0 < (m : ℝ) := lt_of_lt_of_le hm3
    (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge)
  have hmin_pos : 0 < min d δ0 := by positivity
  have hm_L1 : 2000 * (L1 : ℝ) < min d δ0 * (m : ℝ) := by
    have := (div_lt_iff₀ hmin_pos).mp hm_m3; linarith only [this]
  have hm_d : 2000 * (L1 : ℝ) < d * (m : ℝ) := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    nlinarith only [hm_L1, min_le_left d δ0, hm0]
  have hm_δ0 : 2000 * (L1 : ℝ) < δ0 * (m : ℝ) := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    nlinarith only [hm_L1, min_le_right d δ0, hm0]
  have hL1R_ge1 : (1 : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ L1)
  have hδsz_d : δsz ≤ d / 10 := min_le_left _ _
  have hδsz_δ0 : δsz ≤ δ0 / 100 := min_le_right _ _
  refine ⟨sty, ?_, ?_, ?_, ?_⟩
  · intro i b u hu
    set S := (Vc (cycSucc hL i)).filter (fun w => (u, w) ∈ D')
    have hmem : (S, b) ∈ Lfam := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨(u, b), Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩, rfl⟩⟩)))
    have hcnt := hωL (S, b) hmem
    have hsub : S.filter (fun w => ∃ hv : w ∈ V1, ω ⟨w, hv⟩ = b) ⊆
        (Q (cycSucc hL i) b).filter (fun w => (u, w) ∈ D') ∪ (P (cycSucc hL i) b \ Q (cycSucc hL i) b) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwS, hv1, hωw⟩
      rcases Finset.mem_filter.mp hwS with ⟨hwVc, hwD⟩
      by_cases hwQ : w ∈ Q (cycSucc hL i) b
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwQ, hwD⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hwVc, hv1, hωw⟩, hwQ⟩)
    have hcard : colorCount V1 S b ω ≤
        ((Q (cycSucc hL i) b).filter (fun w => (u, w) ∈ D')).card + (P (cycSucc hL i) b \ Q (cycSucc hL i) b).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcardR : (colorCount V1 S b ω : ℝ) ≤
        (((Q (cycSucc hL i) b).filter (fun w => (u, w) ∈ D')).card : ℝ) +
        ((P (cycSucc hL i) b \ Q (cycSucc hL i) b).card : ℝ) := by exact_mod_cast hcard
    have hSge := hcyc_out i u hu
    have hdiff := hdiff_le (cycSucc hL i) b
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    nlinarith only [hcnt, hcardR, hSge, hdiff, hδsz_d, hm_d, hL1R_ge1, hm0]
  · intro i b w hw
    set S := (Vc i).filter (fun u => (u, w) ∈ D')
    have hmem : (S, b) ∈ Lfam := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨(w, b), Finset.mem_product.mpr ⟨hw, Finset.mem_univ _⟩, rfl⟩⟩)))
    have hcnt := hωL (S, b) hmem
    have hsub : S.filter (fun u => ∃ hv : u ∈ V1, ω ⟨u, hv⟩ = b) ⊆
        (Q i b).filter (fun u => (u, w) ∈ D') ∪ (P i b \ Q i b) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huS, hv1, hωu⟩
      rcases Finset.mem_filter.mp huS with ⟨huVc, huD⟩
      by_cases huQ : u ∈ Q i b
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huQ, huD⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨huVc, hv1, hωu⟩, huQ⟩)
    have hcard : colorCount V1 S b ω ≤
        ((Q i b).filter (fun u => (u, w) ∈ D')).card + (P i b \ Q i b).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcardR : (colorCount V1 S b ω : ℝ) ≤
        (((Q i b).filter (fun u => (u, w) ∈ D')).card : ℝ) + ((P i b \ Q i b).card : ℝ) := by exact_mod_cast hcard
    have hSge := hcyc_in i w hw
    have hdiff := hdiff_le i b
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    nlinarith only [hcnt, hcardR, hSge, hdiff, hδsz_d, hm_d, hL1R_ge1, hm0]
  · intro x hx b
    set S := V1.filter (fun w => (x, w) ∈ D')
    have hmem : (S, b) ∈ Lfam := Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(x, b), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩))
    have hcnt := hωL (S, b) hmem
    have hsub : S.filter (fun w => ∃ hv : w ∈ V1, ω ⟨w, hv⟩ = b) ⊆
        (Finset.univ.biUnion fun i => Q i b).filter (fun w => (x, w) ∈ D') ∪
        Finset.univ.biUnion (fun i : Fin L => P i b \ Q i b) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwS, hv1, hωw⟩
      rcases Finset.mem_filter.mp hwS with ⟨hwV1, hwD⟩
      have hwbi : w ∈ Finset.univ.biUnion Vc := hV1_eq ▸ hwV1
      rcases Finset.mem_biUnion.mp hwbi with ⟨i, _, hwi⟩
      by_cases hwQ : w ∈ Q i b
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hwQ⟩, hwD⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hwi, hv1, hωw⟩, hwQ⟩⟩)
    have hcard : colorCount V1 S b ω ≤
        ((Finset.univ.biUnion fun i => Q i b).filter (fun w => (x, w) ∈ D')).card +
        ∑ i : Fin L, (P i b \ Q i b).card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hcardR : (colorCount V1 S b ω : ℝ) ≤
        (((Finset.univ.biUnion fun i => Q i b).filter (fun w => (x, w) ∈ D')).card : ℝ) +
        ∑ i : Fin L, ((P i b \ Q i b).card : ℝ) := by
      have : (colorCount V1 S b ω : ℝ) ≤
          (((Finset.univ.biUnion fun i => Q i b).filter (fun w => (x, w) ∈ D')).card : ℝ) +
          ((∑ i : Fin L, (P i b \ Q i b).card : ℕ) : ℝ) := by exact_mod_cast hcard
      simpa [Nat.cast_sum] using this
    have hsum_diff : ∑ i : Fin L, ((P i b \ Q i b).card : ℝ) ≤
        (L : ℝ) * (δsz * ((m : ℝ) / 50)) + (L : ℝ) := by
      calc ∑ i : Fin L, ((P i b \ Q i b).card : ℝ)
          ≤ ∑ _i : Fin L, (δsz * ((m : ℝ) / 50) + 1) := Finset.sum_le_sum fun i _ => hdiff_le i b
        _ = (L : ℝ) * (δsz * ((m : ℝ) / 50) + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (L : ℝ) * (δsz * ((m : ℝ) / 50)) + (L : ℝ) := by ring
    have hSge := hV0_out x hx
    have hLL1R : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
    have hL1' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have hmn : (m : ℝ) ≤ (n : ℝ) := by nlinarith only [hL1', hm0, hLm_le_n]
    have hLm_δ : (L : ℝ) * (δsz * ((m : ℝ) / 50)) ≤ (δ0 / 5000) * (n : ℝ) := by
      have h1 : (L : ℝ) * (m : ℝ) * δsz ≤ (n : ℝ) * (δ0 / 100) :=
        mul_le_mul hLm_le_n hδsz_δ0 hδsz0.le (by positivity)
      linarith only [h1]
    have hL_δn : 2000 * (L : ℝ) ≤ δ0 * (n : ℝ) := by
      have h1 : δ0 * (m : ℝ) ≤ δ0 * (n : ℝ) := mul_le_mul_of_nonneg_left hmn hδ0.le
      linarith only [hm_δ0, hLL1R, h1]
    linarith only [hcnt, hcardR, hsum_diff, hLm_δ, hSge, hL_δn]
  · intro x hx b
    set S := V1.filter (fun u => (u, x) ∈ D')
    have hmem : (S, b) ∈ Lfam := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(x, b), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩)
    have hcnt := hωL (S, b) hmem
    have hsub : S.filter (fun u => ∃ hv : u ∈ V1, ω ⟨u, hv⟩ = b) ⊆
        (Finset.univ.biUnion fun i => Q i b).filter (fun u => (u, x) ∈ D') ∪
        Finset.univ.biUnion (fun i : Fin L => P i b \ Q i b) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huS, hv1, hωu⟩
      rcases Finset.mem_filter.mp huS with ⟨huV1, huD⟩
      have hubi : u ∈ Finset.univ.biUnion Vc := hV1_eq ▸ huV1
      rcases Finset.mem_biUnion.mp hubi with ⟨i, _, hui⟩
      by_cases huQ : u ∈ Q i b
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, huQ⟩, huD⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hui, hv1, hωu⟩, huQ⟩⟩)
    have hcard : colorCount V1 S b ω ≤
        ((Finset.univ.biUnion fun i => Q i b).filter (fun u => (u, x) ∈ D')).card +
        ∑ i : Fin L, (P i b \ Q i b).card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hcardR : (colorCount V1 S b ω : ℝ) ≤
        (((Finset.univ.biUnion fun i => Q i b).filter (fun u => (u, x) ∈ D')).card : ℝ) +
        ∑ i : Fin L, ((P i b \ Q i b).card : ℝ) := by
      have : (colorCount V1 S b ω : ℝ) ≤
          (((Finset.univ.biUnion fun i => Q i b).filter (fun u => (u, x) ∈ D')).card : ℝ) +
          ((∑ i : Fin L, (P i b \ Q i b).card : ℕ) : ℝ) := by exact_mod_cast hcard
      simpa [Nat.cast_sum] using this
    have hsum_diff : ∑ i : Fin L, ((P i b \ Q i b).card : ℝ) ≤
        (L : ℝ) * (δsz * ((m : ℝ) / 50)) + (L : ℝ) := by
      calc ∑ i : Fin L, ((P i b \ Q i b).card : ℝ)
          ≤ ∑ _i : Fin L, (δsz * ((m : ℝ) / 50) + 1) := Finset.sum_le_sum fun i _ => hdiff_le i b
        _ = (L : ℝ) * (δsz * ((m : ℝ) / 50) + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (L : ℝ) * (δsz * ((m : ℝ) / 50)) + (L : ℝ) := by ring
    have hSge := hV0_in x hx
    have hLL1R : (L : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hLL1
    have hL1' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have hmn : (m : ℝ) ≤ (n : ℝ) := by nlinarith only [hL1', hm0, hLm_le_n]
    have hLm_δ : (L : ℝ) * (δsz * ((m : ℝ) / 50)) ≤ (δ0 / 5000) * (n : ℝ) := by
      have h1 : (L : ℝ) * (m : ℝ) * δsz ≤ (n : ℝ) * (δ0 / 100) :=
        mul_le_mul hLm_le_n hδsz_δ0 hδsz0.le (by positivity)
      linarith only [h1]
    have hL_δn : 2000 * (L : ℝ) ≤ δ0 * (n : ℝ) := by
      have h1 : δ0 * (m : ℝ) ≤ δ0 * (n : ℝ) := mul_le_mul_of_nonneg_left hmn hδ0.le
      linarith only [hm_δ0, hLL1R, h1]
    linarith only [hcnt, hcardR, hsum_diff, hLm_δ, hSge, hL_δn]

end StyleBuild

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgBuild
