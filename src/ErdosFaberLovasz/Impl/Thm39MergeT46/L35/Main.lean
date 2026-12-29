import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux

/-!
# Lemma 3.5 of Osthus–Staden: robust outexpansion of the reduced digraph

We prove `ErdosFaberLovasz.Specs.Thm39DirApproxAux.Lemma35Statement`: if `(P, G')`
is an `ε`-regular partition of a robust `(ν, τ)`-outexpander `G`, then the upper
reduced digraph `R' = reducedHighGraph ε d' P G'` is a robust `(ν / 4, 3 τ)`-outexpander.
-/

namespace ErdosFaberLovasz.Impl.Thm39MergeT46.L35.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma dIn_eq_card_inNbrs (D : Finset (V × V)) (v : V) :
    dIn D v = (inNbrs D v).card := by
  unfold dIn inNbrs
  refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rcases a with ⟨u, w⟩
    rcases ha with ⟨ha1, rfl⟩
    exact ha1
  · intro a1 ha1 a2 ha2 hEq
    simp only [Finset.mem_filter] at ha1 ha2
    exact Prod.ext hEq (ha1.2.trans ha2.2.symm)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨(u, v), by simp [hu], rfl⟩

private lemma inNbrs_mono {G' G : Finset (V × V)} (hsub : G' ⊆ G) (v : V) :
    inNbrs G' v ⊆ inNbrs G v := by
  intro u hu
  simp only [inNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact hsub hu

private lemma inNbrs_inter_lower {G' G : Finset (V × V)} (hsub : G' ⊆ G)
    (U : Finset V) (v : V) :
    ((inNbrs G v ∩ U).card : ℝ) ≤
      ((inNbrs G' v ∩ U).card : ℝ) + ((dIn G v : ℝ) - (dIn G' v : ℝ)) := by
  have hmono : inNbrs G' v ⊆ inNbrs G v := inNbrs_mono hsub v
  have hsub_u : inNbrs G v ∩ U ⊆ (inNbrs G' v ∩ U) ∪ (inNbrs G v \ inNbrs G' v) := by
    intro u hu
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hu ⊢
    by_cases h : u ∈ inNbrs G' v
    · exact Or.inl ⟨h, hu.2⟩
    · exact Or.inr ⟨hu.1, h⟩
  have hcard : (inNbrs G v ∩ U).card ≤
      (inNbrs G' v ∩ U).card + (inNbrs G v \ inNbrs G' v).card :=
    le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
  have hsdiff : (inNbrs G v \ inNbrs G' v).card = dIn G v - dIn G' v := by
    rw [Finset.card_sdiff hmono, dIn_eq_card_inNbrs, dIn_eq_card_inNbrs]
  have hdle : dIn G' v ≤ dIn G v := by
    rw [dIn_eq_card_inNbrs, dIn_eq_card_inNbrs]
    exact Finset.card_le_card hmono
  have hcast : ((inNbrs G v ∩ U).card : ℝ) ≤
      ((inNbrs G' v ∩ U).card : ℝ) + ((dIn G v - dIn G' v : ℕ) : ℝ) := by
    exact_mod_cast (hsdiff ▸ hcard)
  rw [Nat.cast_sub hdle] at hcast
  exact hcast

private lemma cl_pairwise_disjoint {L m : ℕ} (P : EqualPartition V L m) :
    ∀ i j : Fin L, i ≠ j → Disjoint (P.cl i) (P.cl j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro v hvi hvj
  simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
  exact hij (Option.some.inj (hvi.symm.trans hvj))

private lemma exc_disjoint_cl {L m : ℕ} (P : EqualPartition V L m) (i : Fin L) :
    Disjoint P.exc (P.cl i) := by
  rw [Finset.disjoint_left]
  intro v hve hvi
  simp only [EqualPartition.exc, EqualPartition.cl, Finset.mem_filter, Finset.mem_univ,
    true_and] at hve hvi
  rw [hve] at hvi
  exact Option.noConfusion hvi

private lemma card_biUnion_cl {L m : ℕ} (P : EqualPartition V L m) (S : Finset (Fin L)) :
    (S.biUnion P.cl).card = S.card * m := by
  rw [Finset.card_biUnion (fun i _ j _ hij => cl_pairwise_disjoint P i j hij)]
  have hsum : ∑ i ∈ S, (P.cl i).card = ∑ _i ∈ S, m :=
    Finset.sum_congr rfl (fun i _ => P.hcard i)
  rw [hsum, Finset.sum_const, smul_eq_mul]

private lemma partition_card_eq {L m : ℕ} (P : EqualPartition V L m) :
    Fintype.card V = P.exc.card + L * m := by
  have huniv : (Finset.univ : Finset V) = P.exc ∪ Finset.univ.biUnion P.cl := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_iff,
      EqualPartition.exc, EqualPartition.cl, Finset.mem_filter, true_and]
    cases h : P.color v with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨i, rfl⟩
  have hdisj : Disjoint P.exc (Finset.univ.biUnion P.cl) := by
    rw [Finset.disjoint_biUnion_right]
    intro i _
    exact exc_disjoint_cl P i
  have hcard := congrArg Finset.card huniv
  rw [Finset.card_univ, Finset.card_union_of_disjoint hdisj, card_biUnion_cl,
    Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

private lemma pairArcCard_eq_sum_inNbrs (D : Finset (V × V)) (A B : Finset V) :
    pairArcCard D A B = ∑ v ∈ B, (inNbrs D v ∩ A).card := by
  unfold pairArcCard
  have hpart : D.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B) =
      B.biUnion (fun v => (inNbrs D v ∩ A).map
        ⟨fun u => (u, v), fun u1 u2 h => congrArg Prod.fst h⟩) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_map, Finset.mem_inter,
      inNbrs, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨hD, hu, hv⟩
      exact ⟨v, hv, u, ⟨hD, hu⟩, rfl, rfl⟩
    · rintro ⟨v', hv', u', ⟨hD, hu'⟩, rfl, rfl⟩
      exact ⟨hD, hu', hv'⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun v _ => Finset.card_map _)
  · intro v1 _ v2 _ hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
    rcases hp1 with ⟨u1, _, rfl⟩
    rcases hp2 with ⟨u2, _, hEq⟩
    exact hne (congrArg Prod.snd hEq).symm

private lemma pairArcCard_biUnion_left {L m : ℕ} (P : EqualPartition V L m)
    (D : Finset (V × V)) (S : Finset (Fin L)) (B : Finset V) :
    pairArcCard D (S.biUnion P.cl) B = ∑ i ∈ S, pairArcCard D (P.cl i) B := by
  unfold pairArcCard
  have hpart : D.filter (fun a => a.1 ∈ S.biUnion P.cl ∧ a.2 ∈ B) =
      S.biUnion (fun i => D.filter (fun a => a.1 ∈ P.cl i ∧ a.2 ∈ B)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hD, ⟨i, hi, ha1⟩, ha2⟩
      exact ⟨i, hi, hD, ha1, ha2⟩
    · rintro ⟨i, hi, hD, ha1, ha2⟩
      exact ⟨hD, ⟨i, hi, ha1⟩, ha2⟩
  rw [hpart, Finset.card_biUnion]
  intro i _ j _ hij
  rw [Finset.disjoint_left]
  intro a hai haj
  simp only [Finset.mem_filter] at hai haj
  exact Finset.disjoint_left.mp (cl_pairwise_disjoint P i j hij) hai.2.1 haj.2.1

omit [Fintype V] in
private lemma pairArcCard_le_mul (D : Finset (V × V)) (A B : Finset V) :
    pairArcCard D A B ≤ A.card * B.card := by
  unfold pairArcCard
  have hsub : D.filter (fun a => a.1 ∈ A ∧ a.2 ∈ B) ⊆ A ×ˢ B := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_product] at ha ⊢
    exact ha.2
  exact le_trans (Finset.card_le_card hsub) (Finset.card_product A B).le

end Helpers

theorem lemma35 : Lemma35Statement := by
  intro ε d d' ν τ hε_pos hε_lt1 hd_pos hd_le_d' hd'_le_ν hν_le_τ h12τ h20d' h200ε h100ε
  refine ⟨1, le_rfl, fun M' hM' => ⟨3, le_rfl, ?_⟩⟩
  intro n hn V _ _ hcard L m P G' G hL_ge hexc hG'_sub hdeg' hno_int hreg hexp
  set R' : Finset (Fin L × Fin L) := reducedHighGraph ε d' P G'
  have hd'_pos : 0 < d' := lt_of_lt_of_le hd_pos hd_le_d'
  have hν_lt1 : ν < 1 := by linarith
  have hε_le_ν200 : ε ≤ ν / 200 := by
    have hν2 : ν ^ 2 ≤ ν := by nlinarith
    linarith
  have hpart : n = P.exc.card + L * m := by
    rw [← hcard]
    exact partition_card_eq P
  have hLm_le : (L : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have h1 : L * m ≤ n := by omega
    exact_mod_cast h1
  have hLm_ge : (1 - ε) * (n : ℝ) ≤ (L : ℝ) * (m : ℝ) := by
    have h1 : (n : ℝ) = (P.exc.card : ℝ) + (L : ℝ) * (m : ℝ) := by
      exact_mod_cast hpart
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hLm_pos : (0 : ℝ) < (L : ℝ) * (m : ℝ) := by
    have : 0 < 1 - ε := by linarith
    nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    by_contra hm_le
    push_neg at hm_le
    have hm0 : (m : ℝ) = 0 := le_antisymm hm_le (Nat.cast_nonneg m)
    rw [hm0, mul_zero] at hLm_pos
    exact lt_irrefl 0 hLm_pos
  refine ⟨by linarith, by linarith, ?_⟩
  intro S hS_lo hS_hi
  rw [Fintype.card_fin] at hS_lo hS_hi ⊢
  set U : Finset V := S.biUnion P.cl
  have hU_card : (U.card : ℝ) = (S.card : ℝ) * (m : ℝ) := by
    exact_mod_cast card_biUnion_cl P S
  have hU_lo : τ * (Fintype.card V : ℝ) ≤ (U.card : ℝ) := by
    rw [hcard, hU_card]
    have h1 : 3 * τ * (1 - ε) * (n : ℝ) ≤ (S.card : ℝ) * (m : ℝ) := by
      calc 3 * τ * (1 - ε) * (n : ℝ)
          = 3 * τ * ((1 - ε) * (n : ℝ)) := by ring
        _ ≤ 3 * τ * ((L : ℝ) * (m : ℝ)) := by
            apply mul_le_mul_of_nonneg_left hLm_ge
            linarith
        _ = (3 * τ * (L : ℝ)) * (m : ℝ) := by ring
        _ ≤ (S.card : ℝ) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hS_lo (le_of_lt hm_pos)
    have h3 : τ ≤ 3 * τ * (1 - ε) := by
      have hε2 : ε ≤ 1 / 2 := by linarith
      have hτ0 : 0 ≤ τ := by linarith
      have hmul : τ * (1 / 2) ≤ τ * (1 - ε) := mul_le_mul_of_nonneg_left (by linarith) hτ0
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right h3 (le_of_lt hn_pos)) h1
  have hU_hi : (U.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) := by
    rw [hcard, hU_card]
    have h1 : (S.card : ℝ) * (m : ℝ) ≤ (1 - 3 * τ) * (n : ℝ) := by
      calc (S.card : ℝ) * (m : ℝ)
          ≤ ((1 - 3 * τ) * (L : ℝ)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hS_hi (le_of_lt hm_pos)
        _ = (1 - 3 * τ) * ((L : ℝ) * (m : ℝ)) := by ring
        _ ≤ (1 - 3 * τ) * (n : ℝ) := by
            apply mul_le_mul_of_nonneg_left hLm_le
            linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hn_pos))
  have hRN_G := hexp.2.2 U hU_lo hU_hi
  rw [hcard, hU_card] at hRN_G
  set RN_G : Finset V := robustOutNbrs ν G U
  set T : Finset (Fin L) := robustOutNbrs (ν / 4) R' S
  set W : Finset V := RN_G \ (P.exc ∪ T.biUnion P.cl)
  -- Key claim: for every j ∉ T, |W ∩ P.cl j| < ε * m
  have hWj_lt : ∀ j : Fin L, j ∉ T → ((W ∩ P.cl j).card : ℝ) < ε * (m : ℝ) := by
    intro j hj
    by_contra hge
    push_neg at hge
    set Wj : Finset V := W ∩ P.cl j
    have hWj_pos : (0 : ℝ) < (Wj.card : ℝ) := by
      have : (0 : ℝ) < ε * (m : ℝ) := mul_pos hε_pos hm_pos
      linarith
    -- Lower bound on pairArcCard G' U Wj
    have hlower : (Wj.card : ℝ) * ((ν - d - ε) * (n : ℝ)) ≤
        (pairArcCard G' U Wj : ℝ) := by
      rw [pairArcCard_eq_sum_inNbrs, Nat.cast_sum]
      calc (Wj.card : ℝ) * ((ν - d - ε) * (n : ℝ))
          = ∑ _v ∈ Wj, (ν - d - ε) * (n : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Wj, ((inNbrs G' v ∩ U).card : ℝ) := by
            refine Finset.sum_le_sum (fun v hv => ?_)
            have hvW : v ∈ W := (Finset.mem_inter.mp hv).1
            have hvRN : v ∈ RN_G := (Finset.mem_sdiff.mp hvW).1
            simp only [RN_G, robustOutNbrs, Finset.mem_filter, Finset.mem_univ,
              true_and, hcard] at hvRN
            have hstep := inNbrs_inter_lower hG'_sub U v
            have hdIn := (hdeg' v).2
            linarith
    -- Upper bound on pairArcCard G' U Wj
    set S_in : Finset (Fin L) := inNbrs R' j ∩ S
    set S_out : Finset (Fin L) := S \ inNbrs R' j
    have hS_in_lt : (S_in.card : ℝ) < (ν / 4) * (L : ℝ) := by
      simp only [T, robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.card_fin, not_le] at hj
      exact hj
    have hS_out_le : (S_out.card : ℝ) ≤ (L : ℝ) := by
      have : S_out.card ≤ L := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S_out
      exact_mod_cast this
    have hupper_i_out : ∀ i ∈ S_out,
        (pairArcCard G' (P.cl i) Wj : ℝ) ≤ (d' + ε) * (m : ℝ) * (Wj.card : ℝ) := by
      intro i hi
      by_cases hij : i = j
      · subst hij
        have hzero : pairArcCard G' (P.cl i) Wj = 0 := by
          unfold pairArcCard
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a ha hmem
          exact hno_int i a ha hmem.1 (Finset.mem_inter.mp hmem.2).2
        rw [hzero, Nat.cast_zero]
        positivity
      · have hnotR : (i, j) ∉ R' := by
          have h1 : i ∉ inNbrs R' j := (Finset.mem_sdiff.mp hi).2
          simp only [inNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at h1
          exact h1
        have hreg_ij : IsEpsRegular ε G' (P.cl i) (P.cl j) := (hreg i j hij).1
        have hdens_lt : pairDensity G' (P.cl i) (P.cl j) < d' := by
          by_contra hd_ge
          push_neg at hd_ge
          apply hnotR
          simp only [R', reducedHighGraph, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hij, hreg_ij, hd_ge⟩
        have hcl_i : (P.cl i).card = m := P.hcard i
        have hcl_j : (P.cl j).card = m := P.hcard j
        have hreg_app := hreg_ij (P.cl i) Wj Finset.Subset.rfl Finset.inter_subset_right
          (by rw [hcl_i]; exact mul_le_of_le_one_left (le_of_lt hm_pos) (le_of_lt hε_lt1))
          (by rw [hcl_j]; exact hge)
        have hdens_Wj : pairDensity G' (P.cl i) Wj ≤ d' + ε := by
          have h1 := (abs_le.mp hreg_app).1
          linarith
        unfold pairDensity at hdens_Wj
        rw [hcl_i] at hdens_Wj
        have hdenom_pos : (0 : ℝ) < (m : ℝ) * (Wj.card : ℝ) := mul_pos hm_pos hWj_pos
        have hmul := (div_le_iff₀ hdenom_pos).mp hdens_Wj
        linarith
    have hupper : (pairArcCard G' U Wj : ℝ) ≤
        ((ν / 4) + d' + ε) * (n : ℝ) * (Wj.card : ℝ) := by
      rw [pairArcCard_biUnion_left P G' S Wj, Nat.cast_sum]
      have hsplit : S = S_in ∪ S_out := by
        ext i
        simp only [S_in, S_out, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hdisj : Disjoint S_in S_out := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi1).1
      rw [hsplit, Finset.sum_union hdisj]
      have hsum_in : ∑ i ∈ S_in, (pairArcCard G' (P.cl i) Wj : ℝ) ≤
          (S_in.card : ℝ) * ((m : ℝ) * (Wj.card : ℝ)) := by
        calc ∑ i ∈ S_in, (pairArcCard G' (P.cl i) Wj : ℝ)
            ≤ ∑ _i ∈ S_in, (m : ℝ) * (Wj.card : ℝ) := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              have hle := pairArcCard_le_mul G' (P.cl i) Wj
              have hci : (P.cl i).card = m := P.hcard i
              rw [hci] at hle
              exact_mod_cast hle
          _ = (S_in.card : ℝ) * ((m : ℝ) * (Wj.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hsum_out : ∑ i ∈ S_out, (pairArcCard G' (P.cl i) Wj : ℝ) ≤
          (S_out.card : ℝ) * ((d' + ε) * (m : ℝ) * (Wj.card : ℝ)) := by
        calc ∑ i ∈ S_out, (pairArcCard G' (P.cl i) Wj : ℝ)
            ≤ ∑ _i ∈ S_out, (d' + ε) * (m : ℝ) * (Wj.card : ℝ) :=
              Finset.sum_le_sum hupper_i_out
          _ = (S_out.card : ℝ) * ((d' + ε) * (m : ℝ) * (Wj.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have h1 : (S_in.card : ℝ) * ((m : ℝ) * (Wj.card : ℝ)) ≤
          ((ν / 4) * (L : ℝ)) * ((m : ℝ) * (Wj.card : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hS_in_lt) (by positivity)
      have h2 : (S_out.card : ℝ) * ((d' + ε) * (m : ℝ) * (Wj.card : ℝ)) ≤
          (L : ℝ) * ((d' + ε) * (m : ℝ) * (Wj.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hS_out_le (by positivity)
      have h3 : ((ν / 4) * (L : ℝ)) * ((m : ℝ) * (Wj.card : ℝ)) +
          (L : ℝ) * ((d' + ε) * (m : ℝ) * (Wj.card : ℝ)) =
          ((ν / 4) + d' + ε) * ((L : ℝ) * (m : ℝ)) * (Wj.card : ℝ) := by ring
      have h4 : ((ν / 4) + d' + ε) * ((L : ℝ) * (m : ℝ)) * (Wj.card : ℝ) ≤
          ((ν / 4) + d' + ε) * (n : ℝ) * (Wj.card : ℝ) := by
        have hcoeff : 0 ≤ (ν / 4) + d' + ε := by linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLm_le hcoeff) (le_of_lt hWj_pos)
      linarith
    have hcontra : (ν - d - ε) * ((n : ℝ) * (Wj.card : ℝ)) ≤
        ((ν / 4) + d' + ε) * ((n : ℝ) * (Wj.card : ℝ)) := by linarith
    have hdiv : ν - d - ε ≤ (ν / 4) + d' + ε :=
      le_of_mul_le_mul_right hcontra (mul_pos hn_pos hWj_pos)
    linarith
  -- Bound W.card ≤ ε * n
  have hW_sub : W ⊆ (Finset.univ \ T).biUnion (fun j => W ∩ P.cl j) := by
    intro v hv
    have hv_not : v ∉ P.exc ∪ T.biUnion P.cl := (Finset.mem_sdiff.mp hv).2
    rw [Finset.mem_union, not_or] at hv_not
    cases hc : P.color v with
    | none =>
      exfalso
      apply hv_not.1
      simp only [EqualPartition.exc, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hc
    | some j =>
      have hv_cl : v ∈ P.cl j := by
        simp only [EqualPartition.cl, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hc
      have hj_notT : j ∉ T := by
        intro hjT
        apply hv_not.2
        exact Finset.mem_biUnion.mpr ⟨j, hjT, hv_cl⟩
      exact Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_notT⟩,
          Finset.mem_inter.mpr ⟨hv, hv_cl⟩⟩
  have hW_card_le : (W.card : ℝ) ≤ ε * (n : ℝ) := by
    have h1 : W.card ≤ ∑ j ∈ Finset.univ \ T, (W ∩ P.cl j).card :=
      le_trans (Finset.card_le_card hW_sub) Finset.card_biUnion_le
    have h2 : (W.card : ℝ) ≤ ∑ j ∈ Finset.univ \ T, ((W ∩ P.cl j).card : ℝ) := by
      exact_mod_cast h1
    have h3 : ∑ j ∈ Finset.univ \ T, ((W ∩ P.cl j).card : ℝ) ≤
        ∑ _j ∈ Finset.univ \ T, ε * (m : ℝ) :=
      Finset.sum_le_sum (fun j hj => le_of_lt (hWj_lt j (Finset.mem_sdiff.mp hj).2))
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h4 : ((Finset.univ \ T).card : ℝ) ≤ (L : ℝ) := by
      have : (Finset.univ \ T).card ≤ L := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ \ T)
      exact_mod_cast this
    have h5 : ((Finset.univ \ T).card : ℝ) * (ε * (m : ℝ)) ≤ (L : ℝ) * (ε * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h6 : (L : ℝ) * (ε * (m : ℝ)) = ε * ((L : ℝ) * (m : ℝ)) := by ring
    have h7 : ε * ((L : ℝ) * (m : ℝ)) ≤ ε * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hLm_le (le_of_lt hε_pos)
    linarith
  -- Combine RN_G ≤ P.exc + T.biUnion P.cl + W
  have hRN_le : RN_G.card ≤ P.exc.card + T.card * m + W.card := by
    have hsub : RN_G ⊆ (P.exc ∪ T.biUnion P.cl) ∪ W := by
      intro v hv
      by_cases h : v ∈ P.exc ∪ T.biUnion P.cl
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
    calc RN_G.card
        ≤ ((P.exc ∪ T.biUnion P.cl) ∪ W).card := Finset.card_le_card hsub
      _ ≤ (P.exc ∪ T.biUnion P.cl).card + W.card := Finset.card_union_le _ _
      _ ≤ P.exc.card + (T.biUnion P.cl).card + W.card := by
          linarith [Finset.card_union_le P.exc (T.biUnion P.cl)]
      _ = P.exc.card + T.card * m + W.card := by rw [card_biUnion_cl]
  have hRN_le_real : (RN_G.card : ℝ) ≤ (P.exc.card : ℝ) + (T.card : ℝ) * (m : ℝ) + (W.card : ℝ) := by
    exact_mod_cast hRN_le
  have hTm : ((S.card : ℝ) + (ν / 4) * (L : ℝ)) * (m : ℝ) ≤ (T.card : ℝ) * (m : ℝ) := by
    have hν2ε : ν / 4 ≤ ν - 2 * ε := by linarith
    have h1 : (ν / 4) * (L : ℝ) * (m : ℝ) ≤ (ν - 2 * ε) * (n : ℝ) := by
      calc (ν / 4) * (L : ℝ) * (m : ℝ)
          = (ν / 4) * ((L : ℝ) * (m : ℝ)) := by ring
        _ ≤ (ν / 4) * (n : ℝ) := mul_le_mul_of_nonneg_left hLm_le (by linarith)
        _ ≤ (ν - 2 * ε) * (n : ℝ) := mul_le_mul_of_nonneg_right hν2ε (le_of_lt hn_pos)
    linarith
  exact le_of_mul_le_mul_right hTm hm_pos

end ErdosFaberLovasz.Impl.Thm39MergeT46.L35.Main
