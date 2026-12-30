import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Balanced

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Balanced

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Slice.Step.Main

private lemma isSuperregular_mono {V : Type} [Fintype V] [DecidableEq V]
    {ε1 ε2 d : ℝ} {D : Finset (V × V)} {A B : Finset V}
    (hε : ε1 ≤ ε2) (hsup : IsSuperregular ε1 d D A B) :
    IsSuperregular ε2 d D A B := by
  rcases hsup with ⟨⟨hreg, hdens⟩, hout, hin⟩
  refine ⟨⟨?_, le_trans hdens hε⟩, ?_, ?_⟩
  · intro X Y hX hY hXc hYc
    have hA : ε1 * (A.card : ℝ) ≤ (X.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)) hXc
    have hB : ε1 * (B.card : ℝ) ≤ (Y.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)) hYc
    exact le_trans (hreg X Y hX hY hA hB) hε
  · intro a ha
    exact le_trans (hout a ha) (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))
  · intro b hb
    exact le_trans (hin b hb) (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))

private lemma dOut_eq_sum_indicator {V : Type} [Fintype V] [DecidableEq V]
    (G : Finset (V × V)) (x : V) :
    dOut G x = ∑ y : V, if (x, y) ∈ G then 1 else 0 := by
  classical
  rw [Finset.sum_boole, Nat.cast_id]
  unfold dOut
  refine Finset.card_bij (fun a _ => a.2) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rcases ha with ⟨haG, hx⟩
    rw [← hx]
    exact haG
  · intro a1 ha1 a2 ha2 h
    have h1 := (Finset.mem_filter.mp ha1).2
    have h2 := (Finset.mem_filter.mp ha2).2
    exact Prod.ext (h1.trans h2.symm) h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨hy, rfl⟩, rfl⟩

private lemma dIn_eq_sum_indicator {V : Type} [Fintype V] [DecidableEq V]
    (G : Finset (V × V)) (x : V) :
    dIn G x = ∑ y : V, if (y, x) ∈ G then 1 else 0 := by
  classical
  rw [Finset.sum_boole, Nat.cast_id]
  unfold dIn
  refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rcases ha with ⟨haG, hx⟩
    rw [← hx]
    exact haG
  · intro a1 ha1 a2 ha2 h
    have h1 := (Finset.mem_filter.mp ha1).2
    have h2 := (Finset.mem_filter.mp ha2).2
    exact Prod.ext h (h1.trans h2.symm)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨(y, x), Finset.mem_filter.mpr ⟨hy, rfl⟩, rfl⟩

private lemma oneFactor_decomp_of_prop43 {V : Type} [Fintype V] [DecidableEq V]
    (hProp43 : Proposition43FixedStatement)
    (G : Finset (V × V)) (κ : ℕ)
    (hloop : IsLooplessDigraph G) (hreg : IsDigraphRegular G κ) :
    ∃ f : Fin κ → Finset (V × V),
      (∀ j, IsOneFactor (f j)) ∧
      (∀ j j', j ≠ j' → Disjoint (f j) (f j')) ∧
      (∀ a, a ∈ G ↔ ∃ j, a ∈ f j) := by
  classical
  let Q : MultiDigraph V := fun x y => if (x, y) ∈ G then 1 else 0
  have hQdeg : ∀ x : V, mdOut Q x = κ ∧ mdIn Q x = κ := by
    intro x
    have hx := hreg x
    constructor
    · change (∑ y : V, if (x, y) ∈ G then 1 else 0) = κ
      rw [← dOut_eq_sum_indicator, hx.1]
    · change (∑ y : V, if (y, x) ∈ G then 1 else 0) = κ
      rw [← dIn_eq_sum_indicator, hx.2]
  obtain ⟨F, hF1, hFsum⟩ := hProp43 Q κ hQdeg
  let f : Fin κ → Finset (V × V) := fun j =>
    Finset.univ.filter (fun a : V × V => F j a.1 a.2 = 1)
  have hFle1 : ∀ j x y, F j x y ≤ 1 := by
    intro j x y
    have hle := (hF1 j).1 x y
    have hQle : Q x y ≤ 1 := by
      dsimp [Q]; split_ifs <;> omega
    exact le_trans hle hQle
  have hFeq : ∀ j x y, (if (x, y) ∈ f j then 1 else 0) = F j x y := by
    intro j x y
    have hle := hFle1 j x y
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact h.symm
    · omega
  have hmemG : ∀ a, a ∈ G ↔ ∃ j, a ∈ f j := by
    intro ⟨x, y⟩
    constructor
    · intro hG
      have hsum1 : (∑ j : Fin κ, F j x y) = 1 := by
        rw [← hFsum x y]
        simp [Q, hG]
      by_contra hnone
      push_neg at hnone
      have hzero : ∀ j : Fin κ, F j x y = 0 := by
        intro j
        have hnot1 : F j x y ≠ 1 := by
          intro h1
          exact hnone j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        have hle := hFle1 j x y
        omega
      simp [hzero] at hsum1
    · rintro ⟨j, hj⟩
      have h1 : F j x y = 1 := (Finset.mem_filter.mp hj).2
      have hle := (hF1 j).1 x y
      by_contra hnotG
      have hQ0 : Q x y = 0 := by simp [Q, hnotG]
      omega
  refine ⟨f, ?_, ?_, hmemG⟩
  · intro j
    refine ⟨?_, ?_⟩
    · intro x
      constructor
      · rw [dOut_eq_sum_indicator]
        have hrew : (∑ y : V, if (x, y) ∈ f j then 1 else 0) = mdOut (F j) x := by
          unfold mdOut
          refine Finset.sum_congr rfl (fun y _ => hFeq j x y)
        rw [hrew]
        exact ((hF1 j).2 x).1
      · rw [dIn_eq_sum_indicator]
        have hrew : (∑ y : V, if (y, x) ∈ f j then 1 else 0) = mdIn (F j) x := by
          unfold mdIn
          refine Finset.sum_congr rfl (fun y _ => hFeq j y x)
        rw [hrew]
        exact ((hF1 j).2 x).2
    · intro a ha
      exact hloop a ((hmemG a).mpr ⟨j, ha⟩)
  · intro j j' hne
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ hj hj'
    have h1 : F j x y = 1 := (Finset.mem_filter.mp hj).2
    have h2 : F j' x y = 1 := (Finset.mem_filter.mp hj').2
    have hsum : F j x y + F j' x y ≤ ∑ t : Fin κ, F t x y := by
      have hsub : ({j, j'} : Finset (Fin κ)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun t : Fin κ => F t x y) hsub
      simpa [Finset.sum_pair hne] using hle
    have hQle : Q x y ≤ 1 := by dsimp [Q]; split_ifs <;> omega
    rw [← hFsum x y] at hsum
    omega

private noncomputable def stdParams : ReadyParams where
  p := 10 ^ 10
  β₁ := 1 / 40000
  redB := 1
  epsB := (1 / (10 : ℝ) ^ 16) ^ (12 : ℕ)
  dS := 1 / 80000
  epsS := 1 / 8000000
  α42 := 1 / 2
  α42' := 1 / 200

private lemma eps12_stdParams : eps12 stdParams.epsB = 1 / (10 : ℝ) ^ 16 := by
  change ((1 / (10 : ℝ) ^ 16) ^ (12 : ℕ)) ^ ((1 : ℝ) / 12) = 1 / (10 : ℝ) ^ 16
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

private lemma βhat_stdParams :
    stdParams.βhat = 1 / 80000 - 1 / (10 : ℝ) ^ 16 := by
  unfold ReadyParams.βhat
  rw [eps12_stdParams]
  dsimp [stdParams]
  norm_num

private lemma stdParams_valid : stdParams.Valid := by
  unfold ReadyParams.Valid
  rw [eps12_stdParams, βhat_stdParams]
  dsimp [stdParams]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by positivity, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hsq : Real.sqrt ((1 / 40000 : ℝ) / ((10 ^ 10 : ℕ) : ℝ)) ≤ 1 / 16000000 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    norm_num
  linarith

private lemma pairPart_biUnion_eq {V : Type} [Fintype V] [DecidableEq V]
    {k : ℕ} (cl : Fin k → Finset V) (σ : Equiv.Perm (Fin k))
    (hdisj : ∀ i j, i ≠ j → Disjoint (cl i) (cl j))
    (parts : Fin k → Finset (V × V))
    (hmem : ∀ j, ∀ a ∈ parts j, a.1 ∈ cl j ∧ a.2 ∈ cl (σ j))
    (j : Fin k) :
    pairPart (Finset.univ.biUnion parts) (cl j) (cl (σ j)) = parts j := by
  ext a
  simp only [pairPart, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j', hj'⟩, h1, _⟩
    have hj'1 := (hmem j' a hj').1
    have heq : j' = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj j' j hne) hj'1 h1
    subst heq
    exact hj'
  · intro ha
    exact ⟨⟨j, ha⟩, hmem j a ha⟩

private lemma dOut_biUnion_eq {V : Type} [Fintype V] [DecidableEq V]
    {k : ℕ} (cl : Fin k → Finset V) (σ : Equiv.Perm (Fin k))
    (hdisj : ∀ i j, i ≠ j → Disjoint (cl i) (cl j))
    (parts : Fin k → Finset (V × V))
    (hmem : ∀ j, ∀ a ∈ parts j, a.1 ∈ cl j ∧ a.2 ∈ cl (σ j))
    {j : Fin k} {y : V} (hy : y ∈ cl j) :
    dOut (Finset.univ.biUnion parts) y = dOut (parts j) y := by
  unfold dOut
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j', hj'⟩, ha1⟩
    have hj'1 := (hmem j' a hj').1
    rw [ha1] at hj'1
    have heq : j' = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj j' j hne) hj'1 hy
    subst heq
    exact ⟨hj', ha1⟩
  · rintro ⟨hj, ha1⟩
    exact ⟨⟨j, hj⟩, ha1⟩

private lemma dIn_biUnion_eq {V : Type} [Fintype V] [DecidableEq V]
    {k : ℕ} (cl : Fin k → Finset V) (σ : Equiv.Perm (Fin k))
    (hdisj : ∀ i j, i ≠ j → Disjoint (cl i) (cl j))
    (parts : Fin k → Finset (V × V))
    (hmem : ∀ j, ∀ a ∈ parts j, a.1 ∈ cl j ∧ a.2 ∈ cl (σ j))
    {j : Fin k} {y : V} (hy : y ∈ cl (σ j)) :
    dIn (Finset.univ.biUnion parts) y = dIn (parts j) y := by
  unfold dIn
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j', hj'⟩, ha2⟩
    have hj'2 := (hmem j' a hj').2
    rw [ha2] at hj'2
    have heq : σ j' = σ j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj (σ j') (σ j) hne) hj'2 hy
    have heq' : j' = j := σ.injective heq
    subst heq'
    exact ⟨hj', ha2⟩
  · rintro ⟨hj, ha2⟩
    exact ⟨⟨j, hj⟩, ha2⟩

private lemma sum_filter_fst_eq {V : Type} [Fintype V] [DecidableEq V]
    (R : Finset (V × V)) (A : Finset V) :
    (∑ a : A, (R.filter (fun e => e.1 = a.1)).card) =
    (R.filter (fun e => e.1 ∈ A)).card := by
  rw [Finset.sum_coe_sort A (fun x => (R.filter (fun e => e.1 = x)).card)]
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨x, hx, heR, he1⟩
      exact ⟨heR, he1 ▸ hx⟩
    · rintro ⟨heR, heA⟩
      exact ⟨e.1, heA, heR, rfl⟩
  · intro x _ y _ hxy
    rw [Finset.disjoint_left]
    intro e hx hy
    exact hxy ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)

private lemma sum_filter_snd_eq {V : Type} [Fintype V] [DecidableEq V]
    (R : Finset (V × V)) (B : Finset V) :
    (∑ b : B, (R.filter (fun e => e.2 = b.1)).card) =
    (R.filter (fun e => e.2 ∈ B)).card := by
  rw [Finset.sum_coe_sort B (fun x => (R.filter (fun e => e.2 = x)).card)]
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨x, hx, heR, he2⟩
      exact ⟨heR, he2 ▸ hx⟩
    · rintro ⟨heR, heB⟩
      exact ⟨e.2, heB, heR, rfl⟩
  · intro x _ y _ hxy
    rw [Finset.disjoint_left]
    intro e hx hy
    exact hxy ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)

theorem slice_step : SliceChain := by
  intro hReg hFlow _hMerge _hL34 _hL311 _hL44 _hProb
  intro α hα0 hα1
  refine ⟨1 / 2, by norm_num, by norm_num, fun τ' _ _ ν _ _ η _ _ => ?_⟩
  refine ⟨stdParams, stdParams_valid, ?_⟩
  have hL37 := hReg.2.2.2.1
  have hP36 := hReg.2.2.1
  have hL42 := hFlow.2.1
  have hP43 : Proposition43FixedStatement := hFlow.2.2
  have hValid := stdParams_valid
  let γ : Fin 2 → ℝ := ![stdParams.dS, stdParams.β₁ - stdParams.dS]
  have hγ_pos : ∀ k : Fin 2, 0 < γ k := by
    intro k
    fin_cases k
    · exact hValid.2.2.2.2.2.2.1
    · dsimp [γ]; linarith [hValid.2.2.2.2.2.2.2.2.2.2.2.1]
  have hγ_sum : (∑ k : Fin 2, γ k) ≤ stdParams.β₁ := by
    simp [Fin.sum_univ_two, γ]
  have hγ_le1 : ∀ k : Fin 2, γ k ≤ 1 := by
    intro k
    fin_cases k
    · exact le_of_lt hValid.2.2.2.2.2.2.2.1
    · dsimp [γ]; linarith [hValid.2.2.1, hValid.2.2.2.2.2.2.1]
  have hγ_eps : ∀ k : Fin 2, 100 * eps12 stdParams.epsB ≤ γ k := by
    intro k
    fin_cases k
    · exact hValid.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨m0_37, hm0_37, h37⟩ := hL37 stdParams.epsB stdParams.β₁
    hValid.2.2.2.2.1 hValid.2.2.2.2.2.1 hValid.2.1 (le_of_lt hValid.2.2.1)
    2 (by decide) γ hγ_pos hγ_sum hγ_le1 hγ_eps
  have heps12_pos : 0 < eps12 stdParams.epsB := by
    rw [eps12_stdParams]; positivity
  have heps12_lt1 : eps12 stdParams.epsB < 1 := by
    rw [eps12_stdParams]; norm_num
  have hd'_pos : 0 < stdParams.β₁ / (stdParams.p : ℝ) := by
    dsimp [stdParams]; positivity
  obtain ⟨m0_36, hm0_36, h36⟩ := hP36 (eps12 stdParams.epsB) stdParams.dS
    (stdParams.β₁ / (stdParams.p : ℝ))
    heps12_pos hd'_pos
    hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hValid.2.2.2.2.2.2.2.1
  have hβhat_lt1 : stdParams.βhat < 1 := by
    rw [βhat_stdParams]; norm_num
  obtain ⟨m0_42, hm0_42, h42⟩ := hL42 (eps12 stdParams.epsB) stdParams.βhat
    stdParams.α42' stdParams.α42
    heps12_pos heps12_lt1
    hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hβhat_lt1
    hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let m0 : ℕ := max (max m0_37 m0_36) (max m0_42 (10 ^ 9))
  refine ⟨m0, le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro V _ _ D r hDloop c hm_ge
  classical
  have hm_37 : m0_37 ≤ c.m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm_ge
  have hm_36 : m0_36 ≤ c.m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm_ge
  have hm_42 : m0_42 ≤ c.m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge
  have hm_big : 10 ^ 9 ≤ c.m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_ge
  have hredB_le_alpha : stdParams.redB ≤ stdParams.α42' * stdParams.βhat * (c.m : ℝ) := by
    have hmr : (1000000000 : ℝ) ≤ (c.m : ℝ) := by exact_mod_cast hm_big
    rw [βhat_stdParams]
    dsimp [stdParams]
    linarith
  have hredB_le_kap : stdParams.redB ≤ (c.kap : ℝ) := by
    have hmr : (1000000000 : ℝ) ≤ (c.m : ℝ) := by exact_mod_cast hm_big
    have happrox := abs_le.mp c.hkap_approx
    rw [βhat_stdParams] at happrox
    dsimp [stdParams] at happrox ⊢
    linarith
  -- Step 1: For each slice i and cluster j, split pairPart (G \ R) into H3_pair and Rem_pair
  have hsplit_ex : ∀ (i : Fin c.rp) (j : Fin (c.slices i).k),
      ∃ p : Finset (V × V) × Finset (V × V),
        p.1 ⊆ pairPart ((c.slices i).G \ (c.slices i).R) ((c.slices i).cl j) ((c.slices i).cl ((c.slices i).σ j)) ∧
        p.2 ⊆ pairPart ((c.slices i).G \ (c.slices i).R) ((c.slices i).cl j) ((c.slices i).cl ((c.slices i).σ j)) ∧
        Disjoint p.1 p.2 ∧
        IsSuperregular (eps12 stdParams.epsB) stdParams.dS p.1
          ((c.slices i).cl j) ((c.slices i).cl ((c.slices i).σ j)) ∧
        IsSuperregular (eps12 stdParams.epsB) (stdParams.βhat + eps12 stdParams.epsB) p.2
          ((c.slices i).cl j) ((c.slices i).cl ((c.slices i).σ j)) := by
    intro i j
    let s := c.slices i
    have hdisj_j : Disjoint (s.cl j) (s.cl (s.σ j)) :=
      s.hdisj j (s.σ j) (s.hσ j).symm
    have hpair_mem : ∀ a ∈ pairPart (s.G \ s.R) (s.cl j) (s.cl (s.σ j)),
        a.1 ∈ s.cl j ∧ a.2 ∈ s.cl (s.σ j) := by
      intro a ha
      exact (Finset.mem_filter.mp ha).2
    obtain ⟨J, hJsub, hJdisj, hJsup⟩ :=
      (h37 c.m hm_37 (s.cl j) (s.cl (s.σ j)) (s.hcard j) (s.hcard (s.σ j)) hdisj_j
        (pairPart (s.G \ s.R) (s.cl j) (s.cl (s.σ j))) hpair_mem).2 (s.hSup j)
    refine ⟨(J 0, J 1), hJsub 0, hJsub 1, hJdisj 0 1 (by decide), ?_, ?_⟩
    · simpa [γ] using hJsup 0
    · have hβeq : stdParams.βhat + eps12 stdParams.epsB = stdParams.β₁ - stdParams.dS := by
        unfold ReadyParams.βhat; ring
      rw [hβeq]
      simpa [γ] using hJsup 1
  let H3_pair : ∀ (i : Fin c.rp), Fin (c.slices i).k → Finset (V × V) :=
    fun i j => (Classical.choose (hsplit_ex i j)).1
  let Rem_pair : ∀ (i : Fin c.rp), Fin (c.slices i).k → Finset (V × V) :=
    fun i j => (Classical.choose (hsplit_ex i j)).2
  have hH3_sub_pair : ∀ i j, H3_pair i j ⊆
      pairPart ((c.slices i).G \ (c.slices i).R) ((c.slices i).cl j) ((c.slices i).cl ((c.slices i).σ j)) :=
    fun i j => (Classical.choose_spec (hsplit_ex i j)).1
  have hRem_sub_pair : ∀ i j, Rem_pair i j ⊆
      pairPart ((c.slices i).G \ (c.slices i).R) ((c.slices i).cl j) ((c.slices i).cl ((c.slices i).σ j)) :=
    fun i j => (Classical.choose_spec (hsplit_ex i j)).2.1
  have hH3_Rem_disj : ∀ i j, Disjoint (H3_pair i j) (Rem_pair i j) :=
    fun i j => (Classical.choose_spec (hsplit_ex i j)).2.2.1
  have hH3_sup_pair : ∀ i j, IsSuperregular (eps12 stdParams.epsB) stdParams.dS (H3_pair i j)
      ((c.slices i).cl j) ((c.slices i).cl ((c.slices i).σ j)) :=
    fun i j => (Classical.choose_spec (hsplit_ex i j)).2.2.2.1
  have hRem_sup_pair : ∀ i j, IsSuperregular (eps12 stdParams.epsB)
      (stdParams.βhat + eps12 stdParams.epsB) (Rem_pair i j)
      ((c.slices i).cl j) ((c.slices i).cl ((c.slices i).σ j)) :=
    fun i j => (Classical.choose_spec (hsplit_ex i j)).2.2.2.2
  -- Step 2: For each slice i and cluster j, apply Lemma 4.2 to Rem_pair i j
  have hH_ex : ∀ (i : Fin c.rp) (j : Fin (c.slices i).k),
      ∃ H : Finset (V × V),
        H ⊆ Rem_pair i j ∧
        (∀ a : (c.slices i).cl j,
          dOut H (a : V) = c.kap - ((c.slices i).R.filter (fun e => e.1 = a.1)).card) ∧
        (∀ b : (c.slices i).cl ((c.slices i).σ j),
          dIn H (b : V) = c.kap - ((c.slices i).R.filter (fun e => e.2 = b.1)).card) := by
    intro i j
    let s := c.slices i
    have hdisj_j : Disjoint (s.cl j) (s.cl (s.σ j)) := s.hdisj j (s.σ j) (s.hσ j).symm
    have hRem_mem : ∀ a ∈ Rem_pair i j, a.1 ∈ s.cl j ∧ a.2 ∈ s.cl (s.σ j) := by
      intro a ha
      exact (Finset.mem_filter.mp (hRem_sub_pair i j ha)).2
    let mplus : s.cl j → ℕ := fun a => (s.R.filter (fun e => e.1 = a.1)).card
    let mminus : s.cl (s.σ j) → ℕ := fun b => (s.R.filter (fun e => e.2 = b.1)).card
    have hmplus_le : ∀ a : s.cl j, (mplus a : ℝ) ≤ stdParams.α42' * stdParams.βhat * (c.m : ℝ) := by
      intro a
      have ha_not_exc : a.1 ∉ s.exc := by
        intro hmem
        exact (s.hcover a.1).mp hmem j a.2
      exact le_trans (s.hDegOut a.1 ha_not_exc) hredB_le_alpha
    have hmminus_le : ∀ b : s.cl (s.σ j),
        (mminus b : ℝ) ≤ stdParams.α42' * stdParams.βhat * (c.m : ℝ) := by
      intro b
      have hb_not_exc : b.1 ∉ s.exc := by
        intro hmem
        exact (s.hcover b.1).mp hmem (s.σ j) b.2
      exact le_trans (s.hDegIn b.1 hb_not_exc) hredB_le_alpha
    have hsum_eq : ∑ a : s.cl j, mplus a = ∑ b : s.cl (s.σ j), mminus b := by
      rw [sum_filter_fst_eq, sum_filter_snd_eq]
      exact s.hBal j
    exact h42 c.m hm_42 (s.cl j) (s.cl (s.σ j)) (Rem_pair i j)
      (s.hcard j) (s.hcard (s.σ j)) hdisj_j hRem_mem (hRem_sup_pair i j)
      c.kap c.hkap_approx mplus mminus hmplus_le hmminus_le hsum_eq
  let H_pair : ∀ (i : Fin c.rp), Fin (c.slices i).k → Finset (V × V) :=
    fun i j => Classical.choose (hH_ex i j)
  have hH_sub_Rem : ∀ i j, H_pair i j ⊆ Rem_pair i j :=
    fun i j => (Classical.choose_spec (hH_ex i j)).1
  have hH_out : ∀ i j (a : (c.slices i).cl j),
      dOut (H_pair i j) (a : V) = c.kap - ((c.slices i).R.filter (fun e => e.1 = a.1)).card :=
    fun i j => (Classical.choose_spec (hH_ex i j)).2.1
  have hH_in : ∀ i j (b : (c.slices i).cl ((c.slices i).σ j)),
      dIn (H_pair i j) (b : V) = c.kap - ((c.slices i).R.filter (fun e => e.2 = b.1)).card :=
    fun i j => (Classical.choose_spec (hH_ex i j)).2.2
  -- Define H3 i, H_i, and Gstar i
  let H3 : Fin c.rp → Finset (V × V) := fun i => Finset.univ.biUnion (H3_pair i)
  let Hi : Fin c.rp → Finset (V × V) := fun i => Finset.univ.biUnion (H_pair i)
  let Gstar : Fin c.rp → Finset (V × V) := fun i => (c.slices i).R ∪ Hi i
  have hH3_mem_pair : ∀ i j, ∀ a ∈ H3_pair i j,
      a.1 ∈ (c.slices i).cl j ∧ a.2 ∈ (c.slices i).cl ((c.slices i).σ j) := by
    intro i j a ha
    exact (Finset.mem_filter.mp (hH3_sub_pair i j ha)).2
  have hH_mem_pair : ∀ i j, ∀ a ∈ H_pair i j,
      a.1 ∈ (c.slices i).cl j ∧ a.2 ∈ (c.slices i).cl ((c.slices i).σ j) := by
    intro i j a ha
    exact (Finset.mem_filter.mp (hRem_sub_pair i j (hH_sub_Rem i j ha))).2
  have hH3_sub_GminusR : ∀ i, H3 i ⊆ (c.slices i).G \ (c.slices i).R := by
    intro i a ha
    rcases Finset.mem_biUnion.mp ha with ⟨j, _, haj⟩
    exact (Finset.mem_filter.mp (hH3_sub_pair i j haj)).1
  have hHi_sub_GminusR : ∀ i, Hi i ⊆ (c.slices i).G \ (c.slices i).R := by
    intro i a ha
    rcases Finset.mem_biUnion.mp ha with ⟨j, _, haj⟩
    exact (Finset.mem_filter.mp (hRem_sub_pair i j (hH_sub_Rem i j haj))).1
  have hGstar_sub_G : ∀ i, Gstar i ⊆ (c.slices i).G := by
    intro i
    exact Finset.union_subset (c.slices i).hRsub
      ((hHi_sub_GminusR i).trans Finset.sdiff_subset)
  have hH3_disj_Gstar : ∀ i j, Disjoint (H3 i) (Gstar j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [Finset.disjoint_left]
      intro a haH3 haGstar
      rcases Finset.mem_union.mp haGstar with haR | haHi
      · exact (Finset.mem_sdiff.mp (hH3_sub_GminusR i haH3)).2 haR
      · rcases Finset.mem_biUnion.mp haH3 with ⟨k1, _, hk1⟩
        rcases Finset.mem_biUnion.mp haHi with ⟨k2, _, hk2⟩
        have h1 := (hH3_mem_pair i k1 a hk1).1
        have h2 := (hH_mem_pair i k2 a hk2).1
        have heq : k1 = k2 := by
          by_contra hne
          exact Finset.disjoint_left.mp ((c.slices i).hdisj k1 k2 hne) h1 h2
        subst heq
        exact Finset.disjoint_left.mp (hH3_Rem_disj i k1) hk1 (hH_sub_Rem i k1 hk2)
    · exact Disjoint.mono ((hH3_sub_GminusR i).trans Finset.sdiff_subset)
        (hGstar_sub_G j) (c.hdisjSlices i j hij)
  have hGstar_reg : ∀ i, IsDigraphRegular (Gstar i) c.kap := by
    intro i v
    let s := c.slices i
    have hR_Hi_disj : Disjoint s.R (Hi i) := by
      rw [Finset.disjoint_left]
      intro a haR haHi
      exact (Finset.mem_sdiff.mp (hHi_sub_GminusR i haHi)).2 haR
    have hdOut_split : dOut (Gstar i) v = dOut s.R v + dOut (Hi i) v := by
      unfold dOut Gstar
      rw [Finset.filter_union, Finset.card_union_of_disjoint]
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hR_Hi_disj
    have hdIn_split : dIn (Gstar i) v = dIn s.R v + dIn (Hi i) v := by
      unfold dIn Gstar
      rw [Finset.filter_union, Finset.card_union_of_disjoint]
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hR_Hi_disj
    by_cases hv : v ∈ s.exc
    · have hHi_out0 : dOut (Hi i) v = 0 := by
        unfold dOut
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a ha ha1
        rcases Finset.mem_biUnion.mp ha with ⟨j, _, haj⟩
        have h1 := (hH_mem_pair i j a haj).1
        rw [ha1] at h1
        exact (s.hcover v).mp hv j h1
      have hHi_in0 : dIn (Hi i) v = 0 := by
        unfold dIn
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a ha ha2
        rcases Finset.mem_biUnion.mp ha with ⟨j, _, haj⟩
        have h2 := (hH_mem_pair i j a haj).2
        rw [ha2] at h2
        exact (s.hcover v).mp hv (s.σ j) h2
      rw [hdOut_split, hdIn_split, hHi_out0, hHi_in0, Nat.add_zero, Nat.add_zero]
      exact ⟨s.hExcOut v hv, s.hExcIn v hv⟩
    · have hex : ∃ j : Fin s.k, v ∈ s.cl j := by
        by_contra hnone
        push_neg at hnone
        exact hv ((s.hcover v).mpr hnone)
      obtain ⟨j, hvj⟩ := hex
      have hRout_le : (s.R.filter (fun a => a.1 = v)).card ≤ c.kap := by
        have hr : ((s.R.filter (fun a => a.1 = v)).card : ℝ) ≤ (c.kap : ℝ) :=
          le_trans (s.hDegOut v hv) hredB_le_kap
        exact_mod_cast hr
      have hRin_le : (s.R.filter (fun a => a.2 = v)).card ≤ c.kap := by
        have hr : ((s.R.filter (fun a => a.2 = v)).card : ℝ) ≤ (c.kap : ℝ) :=
          le_trans (s.hDegIn v hv) hredB_le_kap
        exact_mod_cast hr
      constructor
      · rw [hdOut_split]
        have h1 : dOut (Hi i) v = dOut (H_pair i j) v :=
          dOut_biUnion_eq s.cl s.σ s.hdisj (H_pair i) (hH_mem_pair i) hvj
        rw [h1, hH_out i j ⟨v, hvj⟩]
        change (s.R.filter (fun e => e.1 = v)).card +
            (c.kap - (s.R.filter (fun e => e.1 = v)).card) = c.kap
        have hle : (s.R.filter (fun e => e.1 = v)).card ≤ c.kap := hRout_le
        omega
      · rw [hdIn_split]
        let j' := s.σ.symm j
        have hvj' : v ∈ s.cl (s.σ j') := by simpa [j'] using hvj
        have h2 : dIn (Hi i) v = dIn (H_pair i j') v :=
          dIn_biUnion_eq s.cl s.σ s.hdisj (H_pair i) (hH_mem_pair i) hvj'
        rw [h2, hH_in i j' ⟨v, hvj'⟩]
        change (s.R.filter (fun e => e.2 = v)).card +
            (c.kap - (s.R.filter (fun e => e.2 = v)).card) = c.kap
        have hle : (s.R.filter (fun e => e.2 = v)).card ≤ c.kap := hRin_le
        omega
  -- Build ReadySlice for each i
  let rSlices : Fin c.rp → ReadySlice D c.kap c.m stdParams.p
      stdParams.redB stdParams.dS stdParams.epsS := fun i =>
    let s := c.slices i
    { k := s.k
      hk3 := s.hk3
      cl := s.cl
      σ := s.σ
      hσ := s.hσ
      hcard := s.hcard
      hdisj := s.hdisj
      hcyc := s.hcyc
      exc := s.exc
      hcover := s.hcover
      G := Gstar i
      hGsub := (hGstar_sub_G i).trans s.hGsub
      hGreg := hGstar_reg i
      hGfac := oneFactor_decomp_of_prop43 hP43 (Gstar i) c.kap
        (fun a ha => hDloop a (((hGstar_sub_G i).trans s.hGsub) ha))
        (hGstar_reg i)
      R := s.R
      hRsub := Finset.subset_union_left
      hExcIndep := fun a ha => s.hExcIndep a (hGstar_sub_G i ha)
      hNonred := fun a ha => s.hNonred a (hGstar_sub_G i ha)
      hExcOut := s.hExcOut
      hExcIn := s.hExcIn
      hDegOut := s.hDegOut
      hDegIn := s.hDegIn
      hRed6 := s.hRed6
      hRed5out := s.hRed5out
      hRed5in := s.hRed5in
      hRed4 := s.hRed4
      hRed0 := by
        obtain ⟨ℓ, hℓ, cl0, x, hx_inj, hx_exc, hcov_orb, hdeg_orb⟩ := s.hRed0
        refine ⟨ℓ, hℓ, cl0, x, hx_inj, hx_exc, hcov_orb, fun j => ?_⟩
        have hxj_exc := hx_exc j
        have hout_eq : ∀ S : Finset V, outTo (Gstar i) (x j) S = outTo s.G (x j) S := by
          intro S
          unfold outTo
          congr 1
          ext a
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨ha, h1, h2⟩
            exact ⟨hGstar_sub_G i ha, h1, h2⟩
          · rintro ⟨ha, h1, h2⟩
            have haR : a ∈ s.R := by
              by_contra hnotR
              obtain ⟨idx, hidx1, _⟩ := s.hNonred a ha hnotR
              rw [h1] at hidx1
              exact (s.hcover (x j)).mp hxj_exc idx hidx1
            exact ⟨Finset.mem_union_left _ haR, h1, h2⟩
        have hin_eq : ∀ S : Finset V, inFrom (Gstar i) (x j) S = inFrom s.G (x j) S := by
          intro S
          unfold inFrom
          congr 1
          ext a
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨ha, h1, h2⟩
            exact ⟨hGstar_sub_G i ha, h1, h2⟩
          · rintro ⟨ha, h1, h2⟩
            have haR : a ∈ s.R := by
              by_contra hnotR
              obtain ⟨idx, _, hidx2⟩ := s.hNonred a ha hnotR
              rw [h1] at hidx2
              exact (s.hcover (x j)).mp hxj_exc (s.σ idx) hidx2
            exact ⟨Finset.mem_union_left _ haR, h1, h2⟩
        rw [hout_eq, hin_eq]
        exact hdeg_orb j
      hBal := s.hBal }
  refine ⟨{
    rp := c.rp
    kap := c.kap
    hkap := c.hkap
    m := c.m
    hm0 := c.hm0
    p := stdParams.p
    hp5 := hValid.1
    β₁ := stdParams.β₁
    hβ₁0 := hValid.2.1
    hβ₁1 := hValid.2.2.1
    redB := stdParams.redB
    hredB := hValid.2.2.2.1
    epsS := stdParams.epsS
    heps0 := hValid.2.2.2.2.2.2.2.2.1
    heps1 := hValid.2.2.2.2.2.2.2.2.2.1
    dS := stdParams.dS
    hdS0 := hValid.2.2.2.2.2.2.1
    hdS1 := hValid.2.2.2.2.2.2.2.1
    htele := hValid.2.2.2.2.2.2.2.2.2.2.1
    slices := rSlices
    hdisjSlices := fun i j hij =>
      Disjoint.mono (hGstar_sub_G i) (hGstar_sub_G j) (c.hdisjSlices i j hij)
    H3 := H3
    hH3sub := fun i =>
      ((hH3_sub_GminusR i).trans Finset.sdiff_subset).trans (c.slices i).hGsub
    hH3disj := hH3_disj_Gstar
    hH3sup := by
      intro i j _ _ _ _
      let s := c.slices i
      change StableSuperregular stdParams.epsS stdParams.dS
        (pairPart (H3 i) (s.cl j) (s.cl (s.σ j))) (s.cl j) (s.cl (s.σ j))
        (stdParams.β₁ * (c.m : ℝ) / (stdParams.p : ℝ))
      rw [pairPart_biUnion_eq s.cl s.σ s.hdisj (H3_pair i) (hH3_mem_pair i) j]
      intro H' hH'sub hH'del
      have hdisj_j : Disjoint (s.cl j) (s.cl (s.σ j)) := s.hdisj j (s.σ j) (s.hσ j).symm
      have hdel' : ∀ x : V,
          (((H3_pair i j).filter (fun p => (p.1 = x ∨ p.2 = x) ∧ p ∉ H')).card : ℝ) ≤
          (stdParams.β₁ / (stdParams.p : ℝ)) * (c.m : ℝ) := by
        intro x
        have hrew : (H3_pair i j).filter (fun p => (p.1 = x ∨ p.2 = x) ∧ p ∉ H') =
            (H3_pair i j).filter (fun a => a ∉ H' ∧ (a.1 = x ∨ a.2 = x)) := by
          ext a; simp only [Finset.mem_filter]; tauto
        rw [hrew]
        have hx := hH'del x
        linarith [show stdParams.β₁ * (c.m : ℝ) / (stdParams.p : ℝ) =
          (stdParams.β₁ / (stdParams.p : ℝ)) * (c.m : ℝ) by ring]
      have hsup_sqrt :=
        (h36 c.m hm_36 (s.cl j) (s.cl (s.σ j)) (s.cl j) (s.cl (s.σ j))
          (H3_pair i j) H' (s.hcard j) (s.hcard (s.σ j)) hdisj_j
          (Finset.Subset.refl _) (Finset.Subset.refl _)
          (by simp; positivity) (by simp; positivity)
          hH'sub (hH3_mem_pair i j) hdel').2 (hH3_sup_pair i j)
      exact isSuperregular_mono hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsup_sqrt
    hcount := c.hcount
    hcountle := c.hcountle
  }⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Slice.Step.Main
