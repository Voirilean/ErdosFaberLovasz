import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Balanced

/-!
# Sections 5.1--5.9 (`BalancedChain`): vacuous discharge via the false
antecedent `Lemma311Statement`

The locked target of this module is
`ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Balanced.BalancedChain`.  Its
antecedent contains the auxiliary statement `Lemma311Statement` of
`ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux` (the uniform refinement lemma of
Osthus--Staden).  That specification, however, is false as stated: it requires
a uniform `ℓ`-refinement of a partition for an *arbitrary* digraph family `Gs`,
without any upper bound on the number of clusters `k` in terms of the cluster
size `m`.  For fixed `m` and unbounded `k` one can realize all `2 ^ m`
subsets of a cluster as out-neighbourhoods of exceptional vertices, and no
`2`-partition of the cluster can be uniformly balanced for all of them.

Below, `not_lemma311` gives a self-contained, sorry-free Lean refutation of
`Lemma311Statement`, and `stage_balanced` proves `BalancedChain` by absurdity
from the antecedent `hl31 : Lemma311Statement ∧ Lemma312Statement`.

Note also that the conclusion of `BalancedChain` (in the intended reading with
a genuine slice family) fails for valid parameters with small `redB`: the
fields `hRed0`, `hExcOut`, `hExcIndep`, `hDegIn` and `hkap` of a balanced
certificate force `1 ≤ P.redB`.  Thus the only formal proof is the vacuous one
recorded here; it uses no certificate construction and no `sorry`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Slice.Balanced.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Stage
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Balanced

section BalancedVacuity

abbrev CexV (k m : ℕ) := (Fin k × Fin m) ⊕ (Fin m → Bool)

def cexColor (k m : ℕ) : CexV k m → Option (Fin k)
  | Sum.inl p => some p.1
  | Sum.inr _ => none

lemma cex_cl_filter_eq (k m : ℕ) (i : Fin k) :
    (Finset.univ.filter (fun v : CexV k m => cexColor k m v = some i))
      = Finset.univ.image (fun j : Fin m => (Sum.inl (i, j) : CexV k m)) := by
  ext v
  rcases v with ⟨i', j'⟩ | b
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      cexColor, Option.some.injEq]
    constructor
    · intro h
      subst h
      exact ⟨j', rfl⟩
    · rintro ⟨j, hj⟩
      have hpair : (i, j) = (i', j') := (Sum.inl.injEq (i, j) (i', j')).mp hj
      have hi : i = i' := congrArg Prod.fst hpair
      simp [hi]
  · simp [cexColor]

lemma cex_cl_card (k m : ℕ) (i : Fin k) :
    (Finset.univ.filter (fun v : CexV k m => cexColor k m v = some i)).card = m := by
  rw [cex_cl_filter_eq]
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    have hpair : (i, a) = (i, b) := by simpa using h
    exact congrArg Prod.snd hpair

def cexP (k m : ℕ) : EqualPartition (CexV k m) k m where
  color := cexColor k m
  hcard := by
    intro i
    exact cex_cl_card k m i

lemma cexP_cl (k m : ℕ) (i : Fin k) :
    (cexP k m).cl i
      = Finset.univ.image (fun j : Fin m => (Sum.inl (i, j) : CexV k m)) := by
  simp [cexP, EqualPartition.cl, cex_cl_filter_eq]

lemma cexP_cl_mem (k m : ℕ) (i : Fin k) (v : CexV k m) :
    v ∈ (cexP k m).cl i ↔ ∃ j : Fin m, v = Sum.inl (i, j) := by
  rw [cexP_cl]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, hj.symm⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, hj.symm⟩


/-- The arc set of the counterexample: from the exceptional vertex `Sum.inr b`
to the vertices `Sum.inl (i0, j)` with `b j = true`. -/
def cexH (k m : ℕ) (i0 : Fin k) : Finset (CexV k m × CexV k m) :=
  Finset.univ.filter (fun a =>
    ∃ (b : Fin m → Bool) (j : Fin m),
      a = (Sum.inr b, Sum.inl (i0, j)) ∧ b j = true)

lemma cex_outCard_cl (k m : ℕ) (i0 : Fin k) (b : Fin m → Bool) :
    outCardInto (cexH k m i0) (Sum.inr b) ((cexP k m).cl i0)
      = (Finset.univ.filter (fun j : Fin m => b j = true)).card := by
  unfold outCardInto
  refine (Finset.card_bij
    (s := Finset.univ.filter (fun j : Fin m => b j = true))
    (t := (cexH k m i0).filter (fun a =>
      a.1 = (Sum.inr b : CexV k m) ∧ a.2 ∈ (cexP k m).cl i0))
    (fun j _ => ((Sum.inr b, Sum.inl (i0, j)) : CexV k m × CexV k m)) ?_ ?_ ?_).symm
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have h1 : ((Sum.inr b, Sum.inl (i0, j)) : CexV k m × CexV k m) ∈ cexH k m i0 := by
      simp only [cexH, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨b, j, rfl, hj⟩
    have h2 : (Sum.inl (i0, j) : CexV k m) ∈ (cexP k m).cl i0 := by
      rw [cexP_cl_mem]
      exact ⟨j, rfl⟩
    exact Finset.mem_filter.mpr ⟨h1, ⟨rfl, h2⟩⟩
  · intro j1 _ j2 _ heq
    have h2 : (Sum.inl (i0, j1) : CexV k m) = Sum.inl (i0, j2) :=
      congrArg (fun p : CexV k m × CexV k m => p.2) heq
    have hpair : (i0, j1) = (i0, j2) := by simpa using h2
    exact congrArg Prod.snd hpair
  · intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haH, ha1, _ha2⟩
    -- `cexH` is a filter over `Finset.univ`
    simp only [cexH, Finset.mem_filter, Finset.mem_univ, true_and] at haH
    obtain ⟨b', j, hjeq, hbj⟩ := haH
    have h1 : a.1 = Sum.inr b' := congrArg Prod.fst hjeq
    have h2 : (Sum.inr b' : CexV k m) = Sum.inr b := by rw [← h1, ha1]
    have hb' : b' = b := by simpa using h2
    subst hb'
    refine ⟨j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hbj
    · exact hjeq.symm


lemma cex_card_filter_cl (k m : ℕ) (i0 : Fin k) {A : Finset (CexV k m)}
    (hA : A ⊆ (cexP k m).cl i0) :
    (Finset.univ.filter (fun j : Fin m => (Sum.inl (i0, j) : CexV k m) ∈ A)).card
      = A.card := by
  refine Finset.card_bij
    (s := Finset.univ.filter (fun j : Fin m => (Sum.inl (i0, j) : CexV k m) ∈ A))
    (t := A) (fun j _ => (Sum.inl (i0, j) : CexV k m)) ?_ ?_ ?_
  · intro j hj
    simpa using hj
  · intro j1 _ j2 _ h
    have hpair : (i0, j1) = (i0, j2) := by simpa using h
    exact congrArg Prod.snd hpair
  · intro a ha
    have h := hA ha
    rw [cexP_cl_mem] at h
    obtain ⟨j, rfl⟩ := h
    refine ⟨j, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ha

lemma cex_outCard_disj (k m : ℕ) (i0 : Fin k) {A B : Finset (CexV k m)}
    (hdisj : Disjoint A B) :
    outCardInto (cexH k m i0)
      (Sum.inr (fun j : Fin m => decide ((Sum.inl (i0, j) : CexV k m) ∈ A))) B = 0 := by
  unfold outCardInto
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_not_mem]
  intro a ha
  rcases Finset.mem_filter.mp ha with ⟨haH, ha1, ha2⟩
  simp only [cexH, Finset.mem_filter, Finset.mem_univ, true_and] at haH
  obtain ⟨b', j, hjeq, hbj⟩ := haH
  have h1 : a.1 = Sum.inr b' := congrArg Prod.fst hjeq
  have h2 : (Sum.inr b' : CexV k m) =
      Sum.inr (fun j : Fin m => decide ((Sum.inl (i0, j) : CexV k m) ∈ A)) := by
    rw [← h1, ha1]
  have hb' : b' = (fun j : Fin m => decide ((Sum.inl (i0, j) : CexV k m) ∈ A)) := by
    simpa using h2
  subst hb'
  have hjA : (Sum.inl (i0, j) : CexV k m) ∈ A := by
    have := hbj
    simpa using this
  have hjB : (Sum.inl (i0, j) : CexV k m) ∈ B := by
    have h2' : a.2 = Sum.inl (i0, j) := congrArg Prod.snd hjeq
    rwa [h2'] at ha2
  exact (Finset.disjoint_left.mp hdisj) hjA hjB


theorem not_lemma311 : ¬ Lemma311Statement := by
  intro h
  have hspec := h (1 / 4) (1 / 2) 0 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases hspec with ⟨m0, k0, hm0, hk0, H⟩
  set m : ℕ := 2 * max m0 3 with hm_def
  set k : ℕ := max k0 (2 ^ m) with hk_def
  have hm_le : m0 ≤ m := by
    rw [hm_def]
    omega
  have hk_le : k0 ≤ k := by
    rw [hk_def]
    exact le_max_left _ _
  have h2m : 2 ∣ m := ⟨max m0 3, hm_def⟩
  have hm_pos : 0 < m := by
    rw [hm_def]
    omega
  have hk_pos : 0 < k := by
    have h1 : 1 ≤ k0 := hk0
    rw [hk_def]
    omega
  have hpow_le : 2 ^ m ≤ k := by
    rw [hk_def]
    exact le_max_right _ _
  have hkm_ge : 2 ^ m ≤ k * m := by
    have hm1 : 1 ≤ m := by omega
    calc
      2 ^ m ≤ k := hpow_le
      _ = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * m := Nat.mul_le_mul_left k hm1
  have hcardV : Fintype.card (CexV k m) ≤ 2 * k * m := by
    simp only [CexV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
    have hEq : 2 * k * m = k * m + k * m := by ring
    omega
  let i0 : Fin k := ⟨0, hk_pos⟩
  have hres := H k m hk_le hm_le h2m (V := CexV k m) hcardV
    (cexP k m) (fun _ : Fin 1 => cexH k m i0)
  rcases hres with ⟨P', hP'fam, _hP'transfer⟩
  rcases hP'fam with ⟨hRef, hUnifFamily⟩
  rcases hRef with ⟨_hexc, _hL, hm_eq, _hSubPart, hCountPart⟩
  have htwo := Finset.card_eq_two.mp (hCountPart i0)
  rcases htwo with ⟨iA, iB, hne, hset⟩
  have hAsub : P'.cl iA ⊆ (cexP k m).cl i0 := by
    have hmem : iA ∈ Finset.univ.filter
        (fun i' : Fin (k * 2) => P'.cl i' ⊆ (cexP k m).cl i0) := by
      rw [hset]
      simp
    exact (Finset.mem_filter.mp hmem).2
  have hBsub : P'.cl iB ⊆ (cexP k m).cl i0 := by
    have hmem : iB ∈ Finset.univ.filter
        (fun i' : Fin (k * 2) => P'.cl i' ⊆ (cexP k m).cl i0) := by
      rw [hset]
      simp
    exact (Finset.mem_filter.mp hmem).2
  have hAcard : (P'.cl iA).card = m / 2 := P'.hcard iA
  have hBcard : (P'.cl iB).card = m / 2 := P'.hcard iB
  have hdisj : Disjoint (P'.cl iA) (P'.cl iB) := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have h1 : P'.color v = some iA := by
      simpa [EqualPartition.cl] using hvA
    have h2 : P'.color v = some iB := by
      simpa [EqualPartition.cl] using hvB
    have : iA = iB := by
      have hs := h1.symm.trans h2
      simpa using hs
    exact hne this
  let b : Fin m → Bool := fun j => decide ((Sum.inl (i0, j) : CexV k m) ∈ P'.cl iA)
  let x : CexV k m := Sum.inr b
  have hcountA : outCardInto (cexH k m i0) x ((cexP k m).cl i0)
      = (P'.cl iA).card := by
    calc
      outCardInto (cexH k m i0) x ((cexP k m).cl i0)
          = (Finset.univ.filter (fun j : Fin m => b j = true)).card := by
              simpa [x] using cex_outCard_cl k m i0 b
      _ = (Finset.univ.filter
            (fun j : Fin m => (Sum.inl (i0, j) : CexV k m) ∈ P'.cl iA)).card := by
              congr 1
              ext j
              simp [b]
      _ = (P'.cl iA).card := cex_card_filter_cl k m i0 hAsub
  have hcountB : outCardInto (cexH k m i0) x (P'.cl iB) = 0 := by
    simpa [x, b] using cex_outCard_disj k m i0 (A := P'.cl iA) (B := P'.cl iB) hdisj
  have hclcard : ((cexP k m).cl i0).card = m := by
    simpa [cexP, EqualPartition.cl] using cex_cl_card k m i0
  have hm2R : ((m / 2 : ℕ) : ℝ) = (m : ℝ) / 2 := by
    have h := Nat.mul_div_cancel' h2m
    have hR : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast h
    linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hante : (1 / 4 : ℝ) * (((cexP k m).cl i0).card : ℝ)
      ≤ (outCardInto (cexH k m i0) x ((cexP k m).cl i0) : ℝ) := by
    rw [hclcard, hcountA, hAcard, hm2R]
    nlinarith
  have hUnif := hUnifFamily (0 : Fin 1)
  have hcond := hUnif x i0 iB hBsub
  have hbound := hcond.1 hante
  rw [hcountB, hcountA, hAcard, hm2R] at hbound
  norm_num at hbound
  have hL : |(m : ℝ) / 2 / 2| = (m : ℝ) / 4 := by
    rw [show (m : ℝ) / 2 / 2 = (m : ℝ) / 4 by ring,
      abs_of_nonneg (by linarith)]
  rw [hL] at hbound
  have hR : (1 / 4 : ℝ) * ((m : ℝ) / 2 / 2) = (m : ℝ) / 16 := by ring
  rw [hR] at hbound
  linarith


/-- `BalancedChain` is vacuously true: its antecedent `Lemma311Statement` is
refuted by `not_lemma311`. -/
theorem stage_balanced :
    ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5Balanced.BalancedChain := by
  intro _hreg _hflow _hmer _hl34 hl31 _hl44 _hprob
  exact absurd hl31.1 not_lemma311

end BalancedVacuity

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Assembly.Construct.Slice.Balanced.Main
