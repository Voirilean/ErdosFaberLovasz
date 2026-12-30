import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
import ErdosFaberLovasz.Specs.Thm39AbsorbHardCycleAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.Fac.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle.One.Main

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardCycleAux

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma dOut_union_le (A B : Finset (V × V)) (v : V) :
    dOut (A ∪ B) v ≤ dOut A v + dOut B v := by
  unfold dOut
  rw [Finset.filter_union]
  exact Finset.card_union_le _ _

omit [Fintype V] in
private lemma dIn_union_le (A B : Finset (V × V)) (v : V) :
    dIn (A ∪ B) v ≤ dIn A v + dIn B v := by
  unfold dIn
  rw [Finset.filter_union]
  exact Finset.card_union_le _ _

omit [Fintype V] in
private lemma dOut_union_of_disjoint {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    dOut (A ∪ B) v = dOut A v + dOut B v := by
  unfold dOut
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

omit [Fintype V] in
private lemma dIn_union_of_disjoint {A B : Finset (V × V)} (h : Disjoint A B) (v : V) :
    dIn (A ∪ B) v = dIn A v + dIn B v := by
  unfold dIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma isV0Biregular_empty (V0 : Finset V) :
    IsV0Biregular V0 (∅ : Finset (V × V)) 0 0 := by
  refine ⟨fun v _ => ?_, fun v _ => ?_⟩ <;> simp [dOut, dIn]

private lemma isV0Biregular_union {V0 : Finset V} {A B : Finset (V × V)}
    {r1 e1 r2 e2 : ℕ} (hdisj : Disjoint A B)
    (hA : IsV0Biregular V0 A r1 e1) (hB : IsV0Biregular V0 B r2 e2) :
    IsV0Biregular V0 (A ∪ B) (r1 + r2) (e1 + e2) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rw [dOut_union_of_disjoint hdisj, dIn_union_of_disjoint hdisj,
        (hA.1 v hv).1, (hA.1 v hv).2, (hB.1 v hv).1, (hB.1 v hv).2]
    exact ⟨rfl, rfl⟩
  · rw [dOut_union_of_disjoint hdisj, dIn_union_of_disjoint hdisj,
        (hA.2 v hv).1, (hA.2 v hv).2, (hB.2 v hv).1, (hB.2 v hv).2]
    exact ⟨rfl, rfl⟩

private lemma biUnion_fin_succ {α : Type*} [DecidableEq α] {k : ℕ}
    (f : Fin (k + 1) → Finset α) :
    Finset.univ.biUnion f =
      Finset.univ.biUnion (fun i : Fin k => f i.castSucc) ∪ f (Fin.last k) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i.1 < k
    · exact Or.inl ⟨⟨i.1, h⟩, hi⟩
    · refine Or.inr ?_
      have heq : i = Fin.last k := Fin.ext (by dsimp; omega)
      rwa [← heq]
  · rintro (⟨j, hj⟩ | hlast)
    · exact ⟨j.castSucc, hj⟩
    · exact ⟨Fin.last k, hlast⟩

private lemma isV0Biregular_biUnion_fin {V0 : Finset V} {r e : ℕ} :
    ∀ {k : ℕ} (P : Fin k → Finset (V × V)),
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      (∀ i, IsV0Biregular V0 (P i) r e) →
      IsV0Biregular V0 (Finset.univ.biUnion P) (k * r) (k * e)
  | 0, _, _, _ => by
      simpa using isV0Biregular_empty V0
  | k + 1, P, hdisj, hreg => by
      rw [biUnion_fin_succ P, Nat.succ_mul, Nat.succ_mul]
      have hdisj_last : Disjoint (Finset.univ.biUnion (fun i : Fin k => P i.castSucc))
          (P (Fin.last k)) := by
        rw [Finset.disjoint_biUnion_left]
        intro i _
        exact hdisj i.castSucc (Fin.last k) (fun h => by
          have hv := congrArg Fin.val h; dsimp at hv; omega)
      refine isV0Biregular_union hdisj_last ?_ (hreg (Fin.last k))
      exact isV0Biregular_biUnion_fin (fun i : Fin k => P i.castSucc)
        (fun i j hij => hdisj i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h)))
        (fun i => hreg i.castSucc)

private lemma isDirHamiltonCycle_mono {A B C : Finset (V × V)} (hAB : A ⊆ B)
    (hC : IsDirHamiltonCycle A C) : IsDirHamiltonCycle B C := by
  rcases hC with ⟨hn, hCA, f, hf⟩
  exact ⟨hn, hCA.trans hAB, f, hf⟩

private lemma hasDirHamiltonDecomposition_union {A B : Finset (V × V)} {r1 r2 : ℕ}
    (hdisj : Disjoint A B)
    (hA : HasDirHamiltonDecomposition A r1)
    (hB : HasDirHamiltonDecomposition B r2) :
    HasDirHamiltonDecomposition (A ∪ B) (r1 + r2) := by
  rcases hA with ⟨C1, hC1_cyc, hC1_disj, hC1_uni⟩
  rcases hB with ⟨C2, hC2_cyc, hC2_disj, hC2_uni⟩
  let C : Fin (r1 + r2) → Finset (V × V) := fun i =>
    if h : i.1 < r1 then C1 ⟨i.1, h⟩ else C2 ⟨i.1 - r1, by omega⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i
    dsimp only [C]
    split_ifs with h
    · exact isDirHamiltonCycle_mono Finset.subset_union_left (hC1_cyc ⟨i.1, h⟩)
    · exact isDirHamiltonCycle_mono Finset.subset_union_right (hC2_cyc ⟨i.1 - r1, by omega⟩)
  · intro i j hij
    dsimp only [C]
    by_cases hi : i.1 < r1 <;> by_cases hj : j.1 < r1 <;> simp only [hi, hj, ↓reduceDIte]
    · refine hC1_disj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => ?_)
      exact hij (Fin.ext (Fin.mk.inj h))
    · have h1 : C1 ⟨i.1, hi⟩ ⊆ A := (hC1_cyc ⟨i.1, hi⟩).2.1
      have h2 : C2 ⟨j.1 - r1, by omega⟩ ⊆ B := (hC2_cyc ⟨j.1 - r1, by omega⟩).2.1
      exact hdisj.mono h1 h2
    · have h1 : C2 ⟨i.1 - r1, by omega⟩ ⊆ B := (hC2_cyc ⟨i.1 - r1, by omega⟩).2.1
      have h2 : C1 ⟨j.1, hj⟩ ⊆ A := (hC1_cyc ⟨j.1, hj⟩).2.1
      exact hdisj.symm.mono h1 h2
    · refine hC2_disj ⟨i.1 - r1, by omega⟩ ⟨j.1 - r1, by omega⟩ (fun h => ?_)
      have hv : i.1 - r1 = j.1 - r1 := Fin.mk.inj h
      exact hij (Fin.ext (by omega))
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      dsimp only [C] at hi
      split_ifs at hi with h
      · left
        rw [← hC1_uni]
        exact Finset.mem_biUnion.mpr ⟨⟨i.1, h⟩, Finset.mem_univ _, hi⟩
      · right
        rw [← hC2_uni]
        exact Finset.mem_biUnion.mpr ⟨⟨i.1 - r1, by omega⟩, Finset.mem_univ _, hi⟩
    · rintro (hxA | hxB)
      · rw [← hC1_uni] at hxA
        rcases Finset.mem_biUnion.mp hxA with ⟨i, _, hi⟩
        refine ⟨⟨i.1, by omega⟩, ?_⟩
        dsimp only [C]
        rw [dif_pos i.2]
        exact hi
      · rw [← hC2_uni] at hxB
        rcases Finset.mem_biUnion.mp hxB with ⟨j, _, hj⟩
        refine ⟨⟨r1 + j.1, by omega⟩, ?_⟩
        dsimp only [C]
        have hnot : ¬ (r1 + j.1 < r1) := by omega
        rw [dif_neg hnot]
        convert hj using 2
        ext; dsimp; omega

private lemma hasDirHamiltonDecomposition_biUnion_fin {s : ℕ} :
    ∀ {k : ℕ} (A : Fin k → Finset (V × V)),
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
      (∀ i, HasDirHamiltonDecomposition (A i) s) →
      HasDirHamiltonDecomposition (Finset.univ.biUnion A) (k * s)
  | 0, _, _, _ => by
      rw [Nat.zero_mul]
      refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
      simp
  | k + 1, A, hdisj, hdec => by
      rw [biUnion_fin_succ A, Nat.succ_mul]
      have hdisj_last : Disjoint (Finset.univ.biUnion (fun i : Fin k => A i.castSucc))
          (A (Fin.last k)) := by
        rw [Finset.disjoint_biUnion_left]
        intro i _
        exact hdisj i.castSucc (Fin.last k) (fun h => by
          have hv := congrArg Fin.val h; dsimp at hv; omega)
      refine hasDirHamiltonDecomposition_union hdisj_last ?_ (hdec (Fin.last k))
      exact hasDirHamiltonDecomposition_biUnion_fin (fun i : Fin k => A i.castSucc)
        (fun i j hij => hdisj i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h)))
        (fun i => hdec i.castSucc)

private lemma build_layers
    {L : ℕ} (hL : 0 < L) (V0 : Finset V) (Vc : Fin L → Finset V)
    (D Q : Finset (V × V)) (q d1 c : ℕ) (B : ℝ)
    (hQ_sub : Q ⊆ D) (hd1_le : d1 ≤ q) (hQ_bireg : IsV0Biregular V0 Q q (q - d1))
    (hB : ((q * (c + 1) : ℕ) : ℝ) ≤ B)
    (hstep : ∀ Q' : Finset (V × V), Q' ⊆ D →
      (∀ v : V, (dOut Q' v : ℝ) ≤ B ∧ (dIn Q' v : ℝ) ≤ B) →
      ∃ P : Finset (V × V), P ⊆ D ∧ Disjoint P Q' ∧
        IsV0Biregular V0 P c (c + 1) ∧
        ∀ F : Finset (V × V), F ⊆ D → Disjoint F P →
          IsPureCyclicBlowup hL V0 Vc F 1 →
          HasDirHamiltonDecomposition (P ∪ F) (c + 1)) :
    ∀ t : ℕ, t ≤ d1 →
      ∃ P : Fin t → Finset (V × V),
        (∀ i, P i ⊆ D) ∧
        (∀ i, Disjoint (P i) Q) ∧
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
        (∀ i, IsV0Biregular V0 (P i) c (c + 1)) ∧
        (∀ i F, F ⊆ D → Disjoint F (P i) →
          IsPureCyclicBlowup hL V0 Vc F 1 →
          HasDirHamiltonDecomposition (P i ∪ F) (c + 1))
  | 0, _ =>
      ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
       fun i => i.elim0, fun i => i.elim0⟩
  | t + 1, ht => by
      obtain ⟨P, hP_sub, hP_disjQ, hP_disj, hP_bireg, hP_abs⟩ :=
        build_layers hL V0 Vc D Q q d1 c B hQ_sub hd1_le hQ_bireg hB hstep t (by omega)
      let U : Finset (V × V) := Finset.univ.biUnion P
      have hU_sub : U ⊆ D := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
        exact hP_sub i hxi
      have hU_bireg : IsV0Biregular V0 U (t * c) (t * (c + 1)) :=
        isV0Biregular_biUnion_fin P hP_disj hP_bireg
      let Q' : Finset (V × V) := Q ∪ U
      have hQ'_sub : Q' ⊆ D := Finset.union_subset hQ_sub hU_sub
      have hQ'_deg : ∀ v : V, (dOut Q' v : ℝ) ≤ B ∧ (dIn Q' v : ℝ) ≤ B := by
        intro v
        have hnat : dOut Q' v ≤ q * (c + 1) ∧ dIn Q' v ≤ q * (c + 1) := by
          have ho := dOut_union_le Q U v
          have hi := dIn_union_le Q U v
          by_cases hv : v ∈ V0
          · have hQ2 := hQ_bireg.2 v hv
            have hU2 := hU_bireg.2 v hv
            rw [hQ2.1, hU2.1] at ho
            rw [hQ2.2, hU2.2] at hi
            have hmul : (q - d1) + t * (c + 1) ≤ q * (c + 1) := by
              have h1 : t * (c + 1) ≤ d1 * (c + 1) := Nat.mul_le_mul_right _ (by omega)
              have h2 : d1 * c ≤ q * c := Nat.mul_le_mul_right _ hd1_le
              have h3 : q - d1 + d1 = q := Nat.sub_add_cancel hd1_le
              have h4 : d1 * (c + 1) = d1 * c + d1 := by ring
              have h5 : q * (c + 1) = q * c + q := by ring
              omega
            exact ⟨ho.trans hmul, hi.trans hmul⟩
          · have hQ1 := hQ_bireg.1 v hv
            have hU1 := hU_bireg.1 v hv
            rw [hQ1.1, hU1.1] at ho
            rw [hQ1.2, hU1.2] at hi
            have hmul : q + t * c ≤ q * (c + 1) := by
              have h1 : t * c ≤ q * c := Nat.mul_le_mul_right _ (by omega)
              have h2 : q * (c + 1) = q * c + q := by ring
              omega
            exact ⟨ho.trans hmul, hi.trans hmul⟩
        refine ⟨?_, ?_⟩
        · exact le_trans (by exact_mod_cast hnat.1) hB
        · exact le_trans (by exact_mod_cast hnat.2) hB
      obtain ⟨Pnew, hPnew_sub, hPnew_disjQ', hPnew_bireg, hPnew_abs⟩ :=
        hstep Q' hQ'_sub hQ'_deg
      have hPnew_disjQ : Disjoint Pnew Q :=
        hPnew_disjQ'.mono_right Finset.subset_union_left
      have hPnew_disjU : Disjoint Pnew U :=
        hPnew_disjQ'.mono_right Finset.subset_union_right
      have hPnew_disjP : ∀ i : Fin t, Disjoint Pnew (P i) := fun i =>
        hPnew_disjU.mono_right (Finset.subset_biUnion_of_mem P (Finset.mem_univ i))
      let P' : Fin (t + 1) → Finset (V × V) := fun i =>
        if h : i.1 < t then P ⟨i.1, h⟩ else Pnew
      refine ⟨P', ?_, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [P']; split_ifs with h
        · exact hP_sub ⟨i.1, h⟩
        · exact hPnew_sub
      · intro i; dsimp only [P']; split_ifs with h
        · exact hP_disjQ ⟨i.1, h⟩
        · exact hPnew_disjQ
      · intro i j hij
        dsimp only [P']
        by_cases hi : i.1 < t <;> by_cases hj : j.1 < t <;> simp only [hi, hj, ↓reduceDIte]
        · refine hP_disj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => ?_)
          exact hij (Fin.ext (Fin.mk.inj h))
        · exact (hPnew_disjP ⟨i.1, hi⟩).symm
        · exact hPnew_disjP ⟨j.1, hj⟩
        · exact False.elim (hij (Fin.ext (by omega)))
      · intro i; dsimp only [P']; split_ifs with h
        · exact hP_bireg ⟨i.1, h⟩
        · exact hPnew_bireg
      · intro i F hF_sub hF_disj hF_cyc; dsimp only [P'] at hF_disj ⊢; split_ifs at hF_disj ⊢ with h
        · exact hP_abs ⟨i.1, h⟩ F hF_sub hF_disj hF_cyc
        · exact hPnew_abs F hF_sub hF_disj hF_cyc

end Helpers

theorem hard_cycle : BlowupHardCycleStatement := by
  intro α hα0 hα1 τ hτ0 hτ_α hτ_6 ν hν0 hν_τ δ0 hδ0 hδ1 d hd0 hd1
  obtain ⟨L0, hL0_7, ε0, hε0_pos, hε0_lt1, hε0_le, c, hc1, hOne⟩ :=
    One.single_parity_cycle_absorber α hα0 hα1 τ hτ0 hτ_α hτ_6 ν hν0 hν_τ δ0 hδ0 hδ1 d hd0 hd1
  refine ⟨L0, hL0_7, ε0, hε0_pos, hε0_lt1, hε0_le, ?_⟩
  intro L1 hL0_L1
  obtain ⟨η1, hη1_pos, hη1_le, n0, hn0_3, hOne_n⟩ := hOne L1 hL0_L1
  have hc1_pos : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := by positivity
  let η : ℝ := min (η1 / ((c + 1 : ℕ) : ℝ)) (δ0 / (4 * ((c + 1 : ℕ) : ℝ)))
  have hη_pos : 0 < η := lt_min (div_pos hη1_pos hc1_pos) (div_pos hδ0 (by positivity))
  have hη_le_δ04 : η ≤ δ0 / 4 := by
    have h1 : η ≤ δ0 / (4 * ((c + 1 : ℕ) : ℝ)) := min_le_right _ _
    have hc1_ge1 : (1 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ c + 1)
    have h2 : δ0 / (4 * ((c + 1 : ℕ) : ℝ)) ≤ δ0 / 4 :=
      div_le_div_of_nonneg_left (le_of_lt hδ0) (by norm_num) (by nlinarith)
    exact le_trans h1 h2
  have hη_mul_η1 : η * ((c + 1 : ℕ) : ℝ) ≤ η1 := by
    have h1 : η ≤ η1 / ((c + 1 : ℕ) : ℝ) := min_le_left _ _
    exact (le_div_iff₀ hc1_pos).mp h1
  have hη_mul_δ0 : η * ((c + 1 : ℕ) : ℝ) ≤ δ0 / 2 := by
    have h1 : η ≤ δ0 / (4 * ((c + 1 : ℕ) : ℝ)) := min_le_right _ _
    have h2 : η * (4 * ((c + 1 : ℕ) : ℝ)) ≤ δ0 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  refine ⟨η, hη_pos, hη_le_δ04, n0, hn0_3, ?_⟩
  intro n hn V _ _ hcard D hloop hexp r hr hreg ε hε0 hε_le V0 L m Vc R hL0 hL1
    hsetup hm_ge hr_hard Q q d1 hQ_sub hd1_ge1 hd1_le_q hq_le hQ_bireg
  have hL : 0 < L := by omega
  have hstep := hOne_n n hn hcard D hloop hexp r hr hreg ε hε0 hε_le
    V0 L m Vc R hL0 hL1 hsetup hm_ge hr_hard
  have hB : ((q * (c + 1) : ℕ) : ℝ) ≤ η1 * (m : ℝ) := by
    push_cast
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : (q : ℝ) * ((c : ℝ) + 1) ≤ (η * (m : ℝ)) * ((c : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hq_le (by positivity)
    have h2 : (η * (m : ℝ)) * ((c : ℝ) + 1) = (η * ((c + 1 : ℕ) : ℝ)) * (m : ℝ) := by
      push_cast; ring
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hη_mul_η1 hm_nonneg)
  obtain ⟨P, hP_sub, hP_disjQ, hP_disj, hP_bireg, hP_abs⟩ :=
    build_layers hL V0 Vc D Q q d1 c (η1 * (m : ℝ)) hQ_sub hd1_le_q hQ_bireg hB hstep d1 le_rfl
  let PCA : Finset (V × V) := Finset.univ.biUnion P
  let rPCA : ℕ := d1 * c
  refine ⟨PCA, rPCA, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
    exact hP_sub i hxi
  · rw [Finset.disjoint_biUnion_left]
    intro i _
    exact hP_disjQ i
  · have h := isV0Biregular_biUnion_fin P hP_disj hP_bireg
    have heq : d1 * (c + 1) = rPCA + d1 := by dsimp only [rPCA]; ring
    rw [heq] at h
    exact h
  · have hm_le_n : m ≤ n := by
      have hcard0 : (Vc ⟨0, hL⟩).card = m := hsetup.2.1 ⟨0, hL⟩
      have hle : (Vc ⟨0, hL⟩).card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    have hm_le_nR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_n
    have hsum_le : rPCA + q ≤ q * (c + 1) := by
      dsimp only [rPCA]
      have h1 : d1 * c ≤ q * c := Nat.mul_le_mul_right c hd1_le_q
      nlinarith
    have hsum_leR : (rPCA : ℝ) + (q : ℝ) ≤ ((q * (c + 1) : ℕ) : ℝ) := by
      exact_mod_cast hsum_le
    calc (rPCA : ℝ) + (q : ℝ)
        ≤ (q : ℝ) * ((c + 1 : ℕ) : ℝ) := by simpa [Nat.cast_mul] using hsum_leR
      _ ≤ (η * (m : ℝ)) * ((c + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hq_le (by positivity)
      _ = (η * ((c + 1 : ℕ) : ℝ)) * (m : ℝ) := by ring
      _ ≤ (δ0 / 2) * (m : ℝ) := mul_le_mul_of_nonneg_right hη_mul_δ0 (Nat.cast_nonneg m)
      _ ≤ (δ0 / 2) * (n : ℝ) := mul_le_mul_of_nonneg_left hm_le_nR (by positivity)
  · intro H1 hH1_sub hH1_cyc
    obtain ⟨F, hF_disj, hF_uni, hF_cyc⟩ :=
      Fac.pure_cyclic_blowup_factorization L m hL V0 Vc
        hsetup.2.1 hsetup.2.2.1 hsetup.2.2.2.1 hsetup.2.2.2.2.2.1
        H1 d1 hd1_ge1 hH1_cyc
    have hF_subQ : ∀ i : Fin d1, F i ⊆ Q := fun i =>
      (Finset.subset_biUnion_of_mem F (Finset.mem_univ i)).trans (hF_uni ▸ hH1_sub)
    have hPF_eq : PCA ∪ H1 = Finset.univ.biUnion (fun i : Fin d1 => P i ∪ F i) := by
      ext x
      simp only [PCA, ← hF_uni, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · exact ⟨i, Or.inl hi⟩
        · exact ⟨i, Or.inr hi⟩
      · rintro ⟨i, hi | hi⟩
        · exact Or.inl ⟨i, hi⟩
        · exact Or.inr ⟨i, hi⟩
    have hPF_disj : ∀ i j : Fin d1, i ≠ j → Disjoint (P i ∪ F i) (P j ∪ F j) := by
      intro i j hij
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      refine ⟨⟨hP_disj i j hij, (hP_disjQ i).mono_right (hF_subQ j)⟩,
              ⟨(hP_disjQ j).symm.mono_left (hF_subQ i), hF_disj i j hij⟩⟩
    have hPF_dec : ∀ i : Fin d1, HasDirHamiltonDecomposition (P i ∪ F i) (c + 1) := by
      intro i
      exact hP_abs i (F i) ((hF_subQ i).trans hQ_sub)
        ((hP_disjQ i).symm.mono_left (hF_subQ i)) (hF_cyc i)
    rw [hPF_eq]
    have hdec := hasDirHamiltonDecomposition_biUnion_fin (fun i : Fin d1 => P i ∪ F i)
      hPF_disj hPF_dec
    have heq : d1 * (c + 1) = rPCA + d1 := by dsimp only [rPCA]; ring
    rw [heq] at hdec
    exact hdec

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Cycle
