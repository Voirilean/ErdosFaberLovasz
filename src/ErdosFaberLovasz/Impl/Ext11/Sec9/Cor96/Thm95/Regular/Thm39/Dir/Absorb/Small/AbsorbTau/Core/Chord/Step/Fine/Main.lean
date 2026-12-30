import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux

/-!
# Fine subcluster walk along a universal walk (Kühn--Osthus Lemmas 9.2--9.3)
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Step.Fine

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39AbsorbSmallAux
open ErdosFaberLovasz.Specs.Thm39AbsorbTauCoreStepsAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordAux
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux

section NextIdx

private def prevIdx (N : ℕ) (hN : 0 < N) (k : Fin N) : Fin N :=
  ⟨(k.1 + N - 1) % N, Nat.mod_lt _ hN⟩

private lemma prevIdx_nextIdx {N : ℕ} (hN : 0 < N) (k : Fin N) :
    prevIdx N hN (nextIdx N hN k) = k := by
  apply Fin.ext
  simp only [prevIdx, nextIdx]
  have hk : k.1 < N := k.2
  rcases Nat.lt_or_ge (k.1 + 1) N with h | h
  · rw [Nat.mod_eq_of_lt h]
    have hEq : k.1 + 1 + N - 1 = k.1 + N := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hEq : k.1 + 1 = N := by omega
    rw [hEq, Nat.mod_self]
    have hEq2 : 0 + N - 1 = k.1 := by omega
    rw [hEq2, Nat.mod_eq_of_lt hk]

private lemma nextIdx_prevIdx {N : ℕ} (hN : 0 < N) (k : Fin N) :
    nextIdx N hN (prevIdx N hN k) = k := by
  apply Fin.ext
  simp only [prevIdx, nextIdx]
  rcases Nat.eq_zero_or_pos k.1 with h0 | hpos
  · rw [h0]
    have hN1 : 0 + N - 1 = N - 1 := by omega
    rw [hN1, Nat.mod_eq_of_lt (by omega : N - 1 < N)]
    have h2 : N - 1 + 1 = N := by omega
    rw [h2, Nat.mod_self]
  · have hEq : k.1 + N - 1 = (k.1 - 1) + N := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.1 - 1 < N)]
    have h2 : k.1 - 1 + 1 = k.1 := by omega
    rw [h2, Nat.mod_eq_of_lt k.2]

private lemma nextIdx_injective {N : ℕ} (hN : 0 < N) :
    Function.Injective (nextIdx N hN) := by
  intro a b hab
  rw [← prevIdx_nextIdx hN a, hab, prevIdx_nextIdx hN b]

end NextIdx

section IndependentSelection

private lemma exists_independent_selection
    {N L m ℓ : ℕ} (hN : 0 < N)
    (t : Fin N → Fin L)
    (hcard : ∀ i : Fin L, (Finset.univ.filter (fun k => t k = i)).card = ℓ)
    (hedge : ∀ k : Fin N, t (nextIdx N hN k) ≠ t k)
    (hbig : 2 * (L * m) + m < ℓ) :
    ∃ S : Finset (Fin N),
      (∀ k : Fin N, ¬ (k ∈ S ∧ nextIdx N hN k ∈ S)) ∧
      ∀ i : Fin L, (S.filter (fun k => t k = i)).card = m := by
  classical
  have hσinj : Function.Injective (nextIdx N hN) := nextIdx_injective hN
  let bad : Finset (Fin N) → Finset (Fin N) := fun C =>
    C.image (nextIdx N hN) ∪ Finset.univ.filter (fun k => nextIdx N hN k ∈ C)
  have hbad_card : ∀ C : Finset (Fin N), (bad C).card ≤ 2 * C.card := by
    intro C
    refine le_trans (Finset.card_union_le _ _) ?_
    have h1 : (C.image (nextIdx N hN)).card = C.card :=
      Finset.card_image_of_injective C hσinj
    have h2 : (Finset.univ.filter (fun k => nextIdx N hN k ∈ C)).card ≤ C.card := by
      have himg : (Finset.univ.filter (fun k => nextIdx N hN k ∈ C)).image (nextIdx N hN) ⊆ C := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        simpa using hk
      have := Finset.card_le_card himg
      rwa [Finset.card_image_of_injective _ hσinj] at this
    omega
  have hind : ∀ n : ℕ, n ≤ L → ∃ C : Finset (Fin N),
      (∀ k ∈ C, (t k).val < n) ∧
      (∀ k ∈ C, nextIdx N hN k ∉ C) ∧
      (∀ i : Fin L, i.val < n → (C.filter (fun k => t k = i)).card = m) := by
    intro n
    induction n with
    | zero =>
        intro _
        exact ⟨∅, by intro k hk; simp at hk,
          by intro k hk; simp at hk,
          by intro i hi; omega⟩
    | succ n ih =>
        intro hnL
        obtain ⟨C, hCcol, hCind, hCcard⟩ := ih (by omega : n ≤ L)
        have hn : n < L := by omega
        let i₀ : Fin L := ⟨n, hn⟩
        have hCcard_le : C.card ≤ L * m := by
          rw [Finset.card_eq_sum_card_fiberwise (s := C) (f := t) (t := Finset.univ)
            (by intro x hx; simp)]
          calc ∑ i : Fin L, (C.filter (fun k => t k = i)).card
              ≤ ∑ _i : Fin L, m := by
                refine Finset.sum_le_sum ?_
                intro i _
                by_cases hi : i.val < n
                · exact le_of_eq (hCcard i hi)
                · have hempty : C.filter (fun k => t k = i) = ∅ := by
                    rw [Finset.filter_eq_empty_iff]
                    intro k hk hkt
                    have := hCcol k hk
                    rw [hkt] at this
                    exact absurd this hi
                  rw [hempty]; simp
            _ = L * m := by simp
        have hbadC : (bad C).card ≤ 2 * (L * m) := le_trans (hbad_card C) (by omega)
        let K : Finset (Fin N) := Finset.univ.filter (fun k => t k = i₀)
        have hKcard : K.card = ℓ := hcard i₀
        let avail : Finset (Fin N) := K \ bad C
        have havail : m ≤ avail.card := by
          have hEq : K \ bad C = K \ (K ∩ bad C) := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_inter]
            tauto
          have hsd : (K \ (K ∩ bad C)).card = K.card - (K ∩ bad C).card :=
            Finset.card_sdiff Finset.inter_subset_left
          have hle : (K ∩ bad C).card ≤ (bad C).card := Finset.card_le_card Finset.inter_subset_right
          have : avail.card = K.card - (K ∩ bad C).card := by
            rw [show avail = K \ (K ∩ bad C) from hEq, hsd]
          omega
        obtain ⟨A, hAavail, hAcard⟩ := Finset.exists_subset_card_eq havail
        have hAK : A ⊆ K := fun x hx => (Finset.mem_sdiff.mp (hAavail hx)).1
        have hAbad : ∀ k ∈ A, k ∉ bad C := fun k hk => (Finset.mem_sdiff.mp (hAavail hk)).2
        have hAcol : ∀ k ∈ A, t k = i₀ := by
          intro k hk
          have := hAK hk
          simpa [K] using this
        refine ⟨C ∪ A, ?_, ?_, ?_⟩
        · intro k hk
          rcases Finset.mem_union.mp hk with hkC | hkA
          · have := hCcol k hkC; omega
          · rw [hAcol k hkA]; simp [i₀]
        · intro k hk hσ
          rcases Finset.mem_union.mp hk with hkC | hkA <;>
            rcases Finset.mem_union.mp hσ with hσC | hσA
          · exact hCind k hkC hσC
          · exact hAbad (nextIdx N hN k) hσA
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hkC))
          · exact hAbad k hkA (Finset.mem_union_right _ (by simp [hσC]))
          · exact hedge k (by rw [hAcol (nextIdx N hN k) hσA, hAcol k hkA])
        · intro i hi
          by_cases hin : i.val < n
          · have hAempty : A.filter (fun k => t k = i) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro k hk hkt
              have := hAcol k hk
              rw [hkt] at this
              have h2 := congrArg Fin.val this
              simp [i₀] at h2
              omega
            rw [Finset.filter_union, hAempty, Finset.union_empty]
            exact hCcard i hin
          · have hi_eq : i = i₀ := by
              apply Fin.ext
              simp [i₀]
              omega
            subst hi_eq
            have hCempty : C.filter (fun k => t k = i₀) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro k hk hkt
              have := hCcol k hk
              rw [hkt] at this
              simp [i₀] at this
            have hAself : A.filter (fun k => t k = i₀) = A := by
              rw [Finset.filter_eq_self]
              intro k hk
              exact hAcol k hk
            rw [Finset.filter_union, hCempty, Finset.empty_union, hAself, hAcard]
  obtain ⟨S, hScol, hSind, hScard⟩ := hind L le_rfl
  refine ⟨S, ?_, fun i => hScard i i.isLt⟩
  intro k hk
  exact hSind k hk.1 hk.2

end IndependentSelection

section Partition

private lemma exists_unit_partition {V : Type} [DecidableEq V] {s : Finset V} {m ℓ : ℕ}
    (hcard : s.card = m) (hmℓ : m ≤ ℓ) (hℓ0 : 0 < ℓ) :
    ∃ sub : Fin ℓ → Finset V,
      (∀ a, sub a ⊆ s) ∧
      (∀ a b, a ≠ b → Disjoint (sub a) (sub b)) ∧
      (Finset.univ.biUnion sub = s) ∧
      (∀ a : Fin ℓ, (sub a).card = if a.1 < m then 1 else 0) := by
  classical
  let e : {v // v ∈ s} ≃ Fin m := (Finset.equivFin s).trans (finCongr hcard)
  let φ : V → Fin ℓ := fun v =>
    if hv : v ∈ s then
      ⟨(e ⟨v, hv⟩).val, by have := (e ⟨v, hv⟩).isLt; omega⟩
    else ⟨0, hℓ0⟩
  refine ⟨fun a => s.filter (fun v => φ v = a), ?_, ?_, ?_, ?_⟩
  · intro a v hv
    exact (Finset.mem_filter.mp hv).1
  · intro a b hab
    rw [Finset.disjoint_left]
    intro v hva hvb
    exact hab ((Finset.mem_filter.mp hva).2.symm.trans (Finset.mem_filter.mp hvb).2)
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, hv⟩
      exact (Finset.mem_filter.mp hv).1
    · intro hv
      exact ⟨φ v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  · intro a
    change (s.filter (fun v => φ v = a)).card = if a.1 < m then 1 else 0
    by_cases ha : a.1 < m
    · rw [if_pos ha]
      let v0 : V := ((e.symm ⟨a.1, ha⟩ : {v // v ∈ s})).1
      have hv0 : v0 ∈ s := (e.symm ⟨a.1, ha⟩).2
      have hφv0 : φ v0 = a := by
        have h1 : e ⟨v0, hv0⟩ = ⟨a.1, ha⟩ := by
          simpa [v0] using e.apply_symm_apply ⟨a.1, ha⟩
        apply Fin.ext
        simp only [φ, dif_pos hv0]
        simp [h1]
      have hEq : s.filter (fun v => φ v = a) = {v0} := by
        ext v
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro ⟨hv, hφ⟩
          have h1 : e ⟨v, hv⟩ = ⟨a.1, ha⟩ := by
            apply Fin.ext
            have hval : (φ v).val = a.1 := by rw [hφ]
            simp only [φ, dif_pos hv] at hval
            exact hval
          have h2 : (⟨v, hv⟩ : {v // v ∈ s}) = e.symm ⟨a.1, ha⟩ := by
            rw [← h1, e.symm_apply_apply]
          have := congrArg Subtype.val h2
          simpa [v0] using this
        · intro hv
          subst hv
          exact ⟨hv0, hφv0⟩
      rw [hEq]
      simp
    · rw [if_neg ha]
      have hempty : s.filter (fun v => φ v = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv hφ
        have hval : (φ v).val = a.1 := by rw [hφ]
        have h2 : (e ⟨v, hv⟩).val < m := (e ⟨v, hv⟩).isLt
        simp only [φ, dif_pos hv] at hval
        omega
      rw [hempty]
      simp

end Partition

section Visit

private lemma exists_visit_bijection
    {N L m ℓ : ℕ} (hmℓ : m ≤ ℓ) (hℓ0 : 0 < ℓ)
    (t : Fin N → Fin L)
    (hcard : ∀ i : Fin L, (Finset.univ.filter (fun k => t k = i)).card = ℓ)
    (S : Finset (Fin N))
    (hScard : ∀ i : Fin L, (S.filter (fun k => t k = i)).card = m) :
    ∃ visit : Fin N → Fin L × Fin ℓ,
      (∀ k, (visit k).1 = t k) ∧
      (∀ k, k ∈ S ↔ (visit k).2.1 < m) ∧
      (∀ i a, ∃! k, visit k = (i, a)) := by
  classical
  let K : Fin L → Finset (Fin N) := fun i => Finset.univ.filter (fun k => t k = i)
  let A : Fin L → Finset (Fin N) := fun i => S.filter (fun k => t k = i)
  have hAK : ∀ i, A i ⊆ K i := by
    intro i k hk
    simp only [A, K, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.2
  have hKcard : ∀ i, (K i).card = ℓ := fun i => hcard i
  have hAcard : ∀ i, (A i).card = m := fun i => hScard i
  have hAeq : ∀ i, A i = K i ∩ S := by
    intro i; ext k; simp [A, K, and_comm]
  have hBcard : ∀ i, (K i \ S).card = ℓ - m := by
    intro i
    have hEq : K i \ S = K i \ (K i ∩ S) := by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hEq, Finset.card_sdiff Finset.inter_subset_left, hKcard, ← hAeq i, hAcard]
  let eA : ∀ i, ↥(A i) ≃ Fin m := fun i =>
    (Finset.equivFin (A i)).trans (finCongr (hAcard i))
  let eB : ∀ i, ↥(K i \ S) ≃ Fin (ℓ - m) := fun i =>
    (Finset.equivFin (K i \ S)).trans (finCongr (hBcard i))
  let castA : Fin m → Fin ℓ := fun x => ⟨x.val, by omega⟩
  let castB : Fin (ℓ - m) → Fin ℓ := fun x => ⟨m + x.val, by omega⟩
  let label : Fin L → Fin N → Fin ℓ := fun i k =>
    if hk : k ∈ A i then castA (eA i ⟨k, hk⟩)
    else if hk2 : k ∈ K i \ S then castB (eB i ⟨k, hk2⟩)
    else ⟨0, hℓ0⟩
  let visit : Fin N → Fin L × Fin ℓ := fun k => (t k, label (t k) k)
  have label_memA : ∀ (i : Fin L) (k : Fin N) (hk : k ∈ A i),
      label i k = castA (eA i ⟨k, hk⟩) := by
    intro i k hk
    simp only [label]
    exact dif_pos hk
  have label_memB : ∀ (i : Fin L) (k : Fin N) (hkA : k ∉ A i) (hkB : k ∈ K i \ S),
      label i k = castB (eB i ⟨k, hkB⟩) := by
    intro i k hkA hkB
    simp only [label]
    rw [dif_neg hkA, dif_pos hkB]
  refine ⟨visit, ?_, ?_, ?_⟩
  · intro k; rfl
  · intro k
    simp only [visit]
    by_cases hk : k ∈ S
    · have hkA : k ∈ A (t k) := by simp [A, hk]
      rw [label_memA (t k) k hkA]
      simp [castA, hk]
    · have hnotA : k ∉ A (t k) := by simp [A, hk]
      have hkK : k ∈ K (t k) := by simp [K]
      have hkKS : k ∈ K (t k) \ S := Finset.mem_sdiff.mpr ⟨hkK, hk⟩
      rw [label_memB (t k) k hnotA hkKS]
      simp only [castB, Fin.val_mk]
      constructor
      · intro h; exact absurd h hk
      · intro h; omega
  · intro i a
    by_cases ha : a.1 < m
    · let w : ↥(A i) := (eA i).symm ⟨a.1, ha⟩
      have hwA : w.val ∈ A i := w.2
      have hwt : t w.val = i := (Finset.mem_filter.mp hwA).2
      have hwvisit : visit w.val = (i, a) := by
        simp only [visit]
        rw [hwt]
        congr 1
        rw [label_memA i w.val hwA]
        have hsub : (⟨w.val, hwA⟩ : ↥(A i)) = w := Subtype.ext rfl
        have h2 : eA i w = ⟨a.1, ha⟩ := by
          dsimp [w]; exact (eA i).apply_symm_apply ⟨a.1, ha⟩
        rw [hsub, h2]
      refine ⟨w.val, hwvisit, ?_⟩
      intro k hk
      have hfirst : t k = i := congrArg Prod.fst hk
      have hlab : label i k = a := by
        have h := congrArg Prod.snd hk
        simp only [visit] at h
        rw [hfirst] at h
        exact h
      by_cases hkS : k ∈ S
      · have hkA : k ∈ A i := by
          simp only [A, Finset.mem_filter]
          exact ⟨hkS, hfirst⟩
        rw [label_memA i k hkA] at hlab
        have h3 : eA i ⟨k, hkA⟩ = ⟨a.1, ha⟩ := by
          apply Fin.ext
          have := congrArg Fin.val hlab
          simp only [castA] at this
          exact this
        have h4 : (⟨k, hkA⟩ : ↥(A i)) = w := by
          dsimp [w]
          rw [← h3]
          exact ((eA i).symm_apply_apply _).symm
        exact congrArg Subtype.val h4
      · have hkK : k ∈ K i := by
          simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hfirst
        have hkKS : k ∈ K i \ S := Finset.mem_sdiff.mpr ⟨hkK, hkS⟩
        have hnotA : k ∉ A i := by simp [A, hkS]
        rw [label_memB i k hnotA hkKS] at hlab
        have := congrArg Fin.val hlab
        simp only [castB] at this
        omega
    · have ham : m ≤ a.1 := by omega
      have halt : a.1 - m < ℓ - m := by omega
      let b0 : Fin (ℓ - m) := ⟨a.1 - m, halt⟩
      let w : ↥(K i \ S) := (eB i).symm b0
      have hwKS : w.val ∈ K i \ S := w.2
      have hwK : w.val ∈ K i := (Finset.mem_sdiff.mp hwKS).1
      have hwS : w.val ∉ S := (Finset.mem_sdiff.mp hwKS).2
      have hwt : t w.val = i := by
        simpa [K] using hwK
      have hnotA : w.val ∉ A i := by
        simp only [A, Finset.mem_filter]
        rintro ⟨h1, h2⟩
        exact hwS h1
      have hwvisit : visit w.val = (i, a) := by
        simp only [visit]
        rw [hwt]
        congr 1
        rw [label_memB i w.val hnotA hwKS]
        have hsub : (⟨w.val, hwKS⟩ : ↥(K i \ S)) = w := Subtype.ext rfl
        have h2 : eB i w = b0 := by
          dsimp [w]; exact (eB i).apply_symm_apply b0
        rw [hsub, h2]
        apply Fin.ext
        simp only [castB, b0]
        omega
      refine ⟨w.val, hwvisit, ?_⟩
      intro k hk
      have hfirst : t k = i := congrArg Prod.fst hk
      have hlab : label i k = a := by
        have h := congrArg Prod.snd hk
        simp only [visit] at h
        rw [hfirst] at h
        exact h
      by_cases hkS : k ∈ S
      · have hkA : k ∈ A i := by
          simp only [A, Finset.mem_filter]
          exact ⟨hkS, hfirst⟩
        rw [label_memA i k hkA] at hlab
        have := congrArg Fin.val hlab
        simp only [castA] at this
        omega
      · have hkK : k ∈ K i := by
          simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hfirst
        have hkKS : k ∈ K i \ S := Finset.mem_sdiff.mpr ⟨hkK, hkS⟩
        have hnotA : k ∉ A i := by simp [A, hkS]
        rw [label_memB i k hnotA hkKS] at hlab
        have h3 : eB i ⟨k, hkKS⟩ = b0 := by
          apply Fin.ext
          have hval := congrArg Fin.val hlab
          simp only [castB] at hval
          simp only [b0]
          omega
        have h4 : (⟨k, hkKS⟩ : ↥(K i \ S)) = w := by
          dsimp [w]
          rw [← h3]
          exact ((eB i).symm_apply_apply _).symm
        exact congrArg Subtype.val h4

end Visit


section EmptyRegular

private lemma isEpsDRegular_empty_left {V : Type} [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (A : Finset V) :
    IsEpsDRegular (1/2) (1/4) D ∅ A := by
  constructor
  · intro X Y hX hY hXc hYc
    have hXeq : X = ∅ := Finset.subset_empty.mp hX
    subst hXeq
    have h1 : pairDensity D ∅ A = 0 := by
      simp [pairDensity, pairArcCard]
    have h2 : pairDensity D ∅ Y = 0 := by
      simp [pairDensity, pairArcCard]
    rw [h1, h2]
    norm_num
  · have h1 : pairDensity D ∅ A = 0 := by
      simp [pairDensity, pairArcCard]
    have h2 : |(0:ℝ) - 1/4| = 1/4 := by
      rw [zero_sub, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1 / 4)]
    rw [h1, h2]
    norm_num

private lemma isEpsDRegular_empty_right {V : Type} [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (A : Finset V) :
    IsEpsDRegular (1/2) (1/4) D A ∅ := by
  constructor
  · intro X Y hX hY hXc hYc
    have hYeq : Y = ∅ := Finset.subset_empty.mp hY
    subst hYeq
    have h1 : pairDensity D A ∅ = 0 := by
      simp [pairDensity, pairArcCard]
    have h2 : pairDensity D X ∅ = 0 := by
      simp [pairDensity, pairArcCard]
    rw [h1, h2]
    norm_num
  · have h1 : pairDensity D A ∅ = 0 := by
      simp [pairDensity, pairArcCard]
    have h2 : |(0:ℝ) - 1/4| = 1/4 := by
      rw [zero_sub, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1 / 4)]
    rw [h1, h2]
    norm_num

end EmptyRegular

section Main

theorem chord_fine : ChordFineSetupStatement := by
  intro α hα0 hα1 τ hτ0 hτα hτ16 ν hν0 hντ δ0 hδ00 hδ01 d hd0 hd1
  refine ⟨7, le_rfl, δ0 / 8, by linarith, by linarith, by linarith, ?_⟩
  intro L1 hL1
  refine ⟨δ0 / 4, by linarith, by linarith, 3, le_rfl, ?_⟩
  intro n hn V _ _ hcardV D hDloop hDexp r hr hDreg ε hε0 hεε0 V0 L m Vc R hL0 hLL1
    hsetup h4Lm hδr
  obtain ⟨hm0, hVccard, hVcdisj, hV0disj, hV0card, hVcov, hRloop, hRexp, hRdeg,
    hRreg, hRcyc, hcycOut, hcycIn⟩ := hsetup
  have hLpos : 0 < L := by omega
  obtain ⟨KK, hKK⟩ := exists_nat_ge (144 / ν ^ 2 : ℝ)
  let ℓ0 : ℕ := KK + 2 * (L * m) + m + 1
  have hℓbig : (144 / ν ^ 2 : ℝ) ≤ (ℓ0 : ℝ) := by
    have hKL : (KK : ℝ) ≤ (ℓ0 : ℝ) := by
      have hle : KK ≤ ℓ0 := by dsimp [ℓ0]; omega
      exact_mod_cast hle
    linarith
  refine ⟨ℓ0, hℓbig, ?_⟩
  intro U
  have htrace_card : ∀ i : Fin L,
      (Finset.univ.filter (fun k : Fin (ℓ0 * L) => U.trace k = i)).card = ℓ0 := by
    intro i
    have hdisj : ∀ b1 ∈ (Finset.univ : Finset (Fin L)), ∀ b2 ∈ (Finset.univ : Finset (Fin L)),
        b1 ≠ b2 →
        Disjoint
          (Finset.univ.filter (fun k : Fin (ℓ0 * L) =>
            U.trace k = i ∧
              U.trace ⟨(k.1 + 1) % (ℓ0 * L), Nat.mod_lt _ U.hN⟩ = b1))
          (Finset.univ.filter (fun k : Fin (ℓ0 * L) =>
            U.trace k = i ∧
              U.trace ⟨(k.1 + 1) % (ℓ0 * L), Nat.mod_lt _ U.hN⟩ = b2)) := by
      intro b1 _ b2 _ hb
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      exact hb (hk1.2.symm.trans hk2.2)
    have hunion : Finset.univ.biUnion (fun b : Fin L =>
          Finset.univ.filter (fun k : Fin (ℓ0 * L) =>
            U.trace k = i ∧
              U.trace ⟨(k.1 + 1) % (ℓ0 * L), Nat.mod_lt _ U.hN⟩ = b))
        = Finset.univ.filter (fun k : Fin (ℓ0 * L) => U.trace k = i) := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨b, h1, h2⟩; exact h1
      · intro hk
        exact ⟨U.trace ⟨(k.1 + 1) % (ℓ0 * L), Nat.mod_lt _ U.hN⟩, hk, rfl⟩
    rw [← hunion, Finset.card_biUnion hdisj]
    have hstep : ∀ b : Fin L,
        (Finset.univ.filter (fun k : Fin (ℓ0 * L) =>
          U.trace k = i ∧
            U.trace ⟨(k.1 + 1) % (ℓ0 * L), Nat.mod_lt _ U.hN⟩ = b)).card = U.mult i b :=
      fun b => U.trace_count i b
    simp_rw [hstep]
    exact U.mult_out i
  have htrace_hedge : ∀ k : Fin (ℓ0 * L),
      U.trace (nextIdx (ℓ0 * L) U.hN k) ≠ U.trace k := by
    intro k
    have h := hRloop (U.trace k, U.trace ⟨(k.1 + 1) % (ℓ0 * L), Nat.mod_lt _ U.hN⟩)
      (U.trace_edge k)
    simpa [nextIdx] using h.symm
  have hbig : 2 * (L * m) + m < ℓ0 := by
    dsimp [ℓ0]; omega
  obtain ⟨S, hSind, hScard⟩ :=
    exists_independent_selection (hN := U.hN) (t := U.trace) htrace_card htrace_hedge hbig
  have hmle : m ≤ ℓ0 := by dsimp [ℓ0]; omega
  have hmde : m < ℓ0 := by dsimp [ℓ0]; omega
  have hℓ0pos : 0 < ℓ0 := by dsimp [ℓ0]; omega
  have hex_sub : ∀ i : Fin L, ∃ sub : Fin ℓ0 → Finset V,
      (∀ a, sub a ⊆ Vc i) ∧
      (∀ a b, a ≠ b → Disjoint (sub a) (sub b)) ∧
      (Finset.univ.biUnion sub = Vc i) ∧
      (∀ a : Fin ℓ0, (sub a).card = if a.1 < m then 1 else 0) :=
    fun i => exists_unit_partition (s := Vc i) (hcard := hVccard i) hmle hℓ0pos
  let sub : Fin L → Fin ℓ0 → Finset V := fun i => Classical.choose (hex_sub i)
  have hsub_subset : ∀ i a, sub i a ⊆ Vc i :=
    fun i => (Classical.choose_spec (hex_sub i)).1
  have hsub_disj : ∀ i, ∀ a b : Fin ℓ0, a ≠ b → Disjoint (sub i a) (sub i b) :=
    fun i => (Classical.choose_spec (hex_sub i)).2.1
  have hsub_cover : ∀ i, Finset.univ.biUnion (fun a => sub i a) = Vc i :=
    fun i => (Classical.choose_spec (hex_sub i)).2.2.1
  have hsub_card : ∀ i a, (sub i a).card = if a.1 < m then 1 else 0 :=
    fun i => (Classical.choose_spec (hex_sub i)).2.2.2
  obtain ⟨visit, hvisit_trace, hvisit_card, hvisit_bij⟩ :=
    exists_visit_bijection (hmℓ := hmle) (hℓ0 := hℓ0pos) (t := U.trace)
      htrace_card S hScard
  refine ⟨{
    walk := {
      sub := sub
      sub_subset := hsub_subset
      sub_disj := hsub_disj
      sub_cover := hsub_cover
      sub_size := ?_
      visit := visit
      visit_trace := hvisit_trace
      visit_bij := hvisit_bij }
    eps₁ := 1 / 2
    d₁ := 1 / 4
    heps₁0 := by norm_num
    heps₁1 := by norm_num
    hd₁0 := by norm_num
    hd₁1 := by norm_num
    walk_reg := ?_ }⟩
  · intro i a
    have hdiv : m / ℓ0 = 0 := Nat.div_eq_of_lt hmde
    rw [hsub_card i a]
    by_cases ha : a.1 < m
    · rw [if_pos ha, hdiv]; right; simp
    · rw [if_neg ha, hdiv]; left; simp
  · intro k
    change IsEpsDRegular (1 / 2) (1 / 4) D
      (sub (visit k).1 (visit k).2)
      (sub (visit (nextIdx (ℓ0 * L) U.hN k)).1 (visit (nextIdx (ℓ0 * L) U.hN k)).2)
    by_cases hk : k ∈ S
    · have hnext : nextIdx (ℓ0 * L) U.hN k ∉ S := fun h => hSind k ⟨hk, h⟩
      have hnv : ¬ ((visit (nextIdx (ℓ0 * L) U.hN k)).2.1 < m) :=
        fun h => hnext ((hvisit_card _).mpr h)
      have hempty :
          sub (visit (nextIdx (ℓ0 * L) U.hN k)).1 (visit (nextIdx (ℓ0 * L) U.hN k)).2 = ∅ := by
        have hc := hsub_card (visit (nextIdx (ℓ0 * L) U.hN k)).1
          (visit (nextIdx (ℓ0 * L) U.hN k)).2
        rw [if_neg hnv] at hc
        exact Finset.card_eq_zero.mp hc
      rw [hempty]
      exact isEpsDRegular_empty_right D _
    · have hnv : ¬ ((visit k).2.1 < m) := fun h => hk ((hvisit_card k).mpr h)
      have hempty : sub (visit k).1 (visit k).2 = ∅ := by
        have hc := hsub_card (visit k).1 (visit k).2
        rw [if_neg hnv] at hc
        exact Finset.card_eq_zero.mp hc
      rw [hempty]
      exact isEpsDRegular_empty_left D _

end Main

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Chord.Step.Fine
