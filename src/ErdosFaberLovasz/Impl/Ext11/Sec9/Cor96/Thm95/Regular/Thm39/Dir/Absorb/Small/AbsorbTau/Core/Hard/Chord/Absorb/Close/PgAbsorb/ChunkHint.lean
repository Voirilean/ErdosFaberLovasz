import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb.CycleBreak

/-!
# Chunking `V \ V0`-internal arcs into bounded-size acyclic style-pair chunks
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux
open ErdosFaberLovasz.Specs.Thm39AbsorbHardChordCloseAux

section ChunkHint

private lemma sum_div_le_div_sum {ι : Type} (s : Finset ι) (f : ι → ℕ) {q : ℕ} (hq : 0 < q) :
    ∑ i ∈ s, f i / q ≤ (∑ i ∈ s, f i) / q := by
  have hmul : (∑ i ∈ s, f i / q) * q ≤ ∑ i ∈ s, f i := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => Nat.div_mul_le_self (f i) q)
  exact (Nat.le_div_iff_mul_le hq).mpr hmul

/-- Split `H_int ⊆ Ft` into 5000 pairwise disjoint acyclic pieces indexed by
`(a, b, flag) : Fin 50 × Fin 50 × Bool`. -/
private lemma split_hint_pieces {V : Type} [DecidableEq V] {L m : ℕ}
    {Vc : Fin L → Finset V} (sty : StylePartition (m := m) (K := 50) Vc)
    (Ft H_int : Finset (V × V)) (hHint_sub : H_int ⊆ Ft)
    (hFt_reg : IsDigraphRegular Ft 1) (hFt_loop : IsLooplessDigraph Ft) :
    ∃ piece : Fin 50 × Fin 50 × Bool → Finset (V × V),
      (∀ p, piece p ⊆ H_int) ∧
      (∀ p, NoClosedCycle (piece p)) ∧
      (∀ p, ∀ e ∈ piece p, vStyle sty e.1 = p.1 ∧ vStyle sty e.2 = p.2.1) ∧
      (∀ p1 p2, p1 ≠ p2 → Disjoint (piece p1) (piece p2)) ∧
      Finset.univ.biUnion piece = H_int := by
  let Hint_ab : Fin 50 → Fin 50 → Finset (V × V) := fun a b =>
    H_int.filter (fun e => vStyle sty e.1 = a ∧ vStyle sty e.2 = b)
  have hsplit_int : ∀ a b : Fin 50, ∃ A1 A2 : Finset (V × V),
      Disjoint A1 A2 ∧ A1 ∪ A2 = Hint_ab a b ∧ NoClosedCycle A1 ∧ NoClosedCycle A2 := fun a b =>
    split_acyclic_two (Hint_ab a b)
      (fun e he => hFt_loop e (hHint_sub (Finset.filter_subset _ _ he)))
      (fun v => ⟨le_trans (dOut_mono ((Finset.filter_subset _ _).trans hHint_sub) v) (by rw [(hFt_reg v).1]),
                 le_trans (dIn_mono ((Finset.filter_subset _ _).trans hHint_sub) v) (by rw [(hFt_reg v).2])⟩)
  let piece : Fin 50 × Fin 50 × Bool → Finset (V × V) := fun p =>
    if p.2.2 then Classical.choose (hsplit_int p.1 p.2.1)
    else Classical.choose (Classical.choose_spec (hsplit_int p.1 p.2.1))
  have hpiece_sub_ab : ∀ p, piece p ⊆ Hint_ab p.1 p.2.1 := fun ⟨a, b, fl⟩ => by
    have hsp := Classical.choose_spec (Classical.choose_spec (hsplit_int a b))
    cases fl <;> simp only [piece, ↓reduceIte, Bool.false_eq_true]
    · exact Finset.subset_union_right.trans (le_of_eq hsp.2.1)
    · exact Finset.subset_union_left.trans (le_of_eq hsp.2.1)
  refine ⟨piece, fun p => (hpiece_sub_ab p).trans (Finset.filter_subset _ _), ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, fl⟩
    have hsp := Classical.choose_spec (Classical.choose_spec (hsplit_int a b))
    cases fl <;> simp only [piece, ↓reduceIte, Bool.false_eq_true]
    · exact hsp.2.2.2
    · exact hsp.2.2.1
  · intro p e he; exact (Finset.mem_filter.mp (hpiece_sub_ab p he)).2
  · rintro ⟨a1, b1, f1⟩ ⟨a2, b2, f2⟩ hne
    by_cases hab : a1 = a2 ∧ b1 = b2
    · rcases hab with ⟨rfl, rfl⟩
      have hsp := Classical.choose_spec (Classical.choose_spec (hsplit_int a1 b1))
      cases f1 <;> cases f2
      · exact absurd rfl hne
      · exact hsp.1.symm
      · exact hsp.1
      · exact absurd rfl hne
    · rw [Finset.disjoint_left]; intro e he1 he2
      have h1 := (Finset.mem_filter.mp (hpiece_sub_ab _ he1)).2
      have h2 := (Finset.mem_filter.mp (hpiece_sub_ab _ he2)).2
      exact hab ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  · ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp⟩; exact (Finset.mem_filter.mp (hpiece_sub_ab p hp)).1
    · intro he
      set a := vStyle sty e.1; set b := vStyle sty e.2
      have hsp := Classical.choose_spec (Classical.choose_spec (hsplit_int a b))
      have heab : e ∈ Classical.choose (hsplit_int a b) ∪
          Classical.choose (Classical.choose_spec (hsplit_int a b)) := by
        rw [hsp.2.1]; exact Finset.mem_filter.mpr ⟨he, rfl, rfl⟩
      rcases Finset.mem_union.mp heab with h1 | h2
      · exact ⟨(a, b, true), h1⟩
      · exact ⟨(a, b, false), h2⟩

/-- Partition `H_int ⊆ Ft` into at most `46 * B` pairwise disjoint acyclic chunks of size
`≤ 2 * n / (50 * B + 1) + 1`, each tagged by its endpoint style pair `(a, b)`. -/
theorem chunk_hint {V : Type} [Fintype V] [DecidableEq V] {L m B n : ℕ}
    (hcardV : Fintype.card V = n) {Vc : Fin L → Finset V}
    (sty : StylePartition (m := m) (K := 50) Vc) (hB : 239 ≤ B)
    (Ft H_int : Finset (V × V)) (hHint_sub : H_int ⊆ Ft)
    (hFt_reg : IsDigraphRegular Ft 1) (hFt_loop : IsLooplessDigraph Ft) :
    let q := 2 * n / (50 * B + 1) + 1
    ∃ chunks : List (Finset (V × V) × Fin 50 × Fin 50),
      chunks.length ≤ 46 * B ∧
      (∀ r : Fin chunks.length,
        (chunks.get r).1 ⊆ H_int ∧ (chunks.get r).1.card ≤ q ∧
        NoClosedCycle (chunks.get r).1 ∧
        ∀ e ∈ (chunks.get r).1,
          vStyle sty e.1 = (chunks.get r).2.1 ∧ vStyle sty e.2 = (chunks.get r).2.2) ∧
      (∀ r1 r2 : Fin chunks.length, r1 ≠ r2 → Disjoint (chunks.get r1).1 (chunks.get r2).1) ∧
      (∀ e ∈ H_int, ∃ r : Fin chunks.length, e ∈ (chunks.get r).1) := by
  intro q
  have hq_pos : 0 < q := Nat.succ_pos _
  obtain ⟨piece, hpiece_sub, hpiece_acyc, hpiece_sty, hpiece_disj, hpiece_union⟩ :=
    split_hint_pieces sty Ft H_int hHint_sub hFt_reg hFt_loop
  have hchop : ∀ p, ∃ ch : List (Finset (V × V)),
      ch.Pairwise Disjoint ∧ (∀ s ∈ ch, s ⊆ piece p ∧ s.card ≤ q) ∧
      (∀ e ∈ piece p, ∃ s ∈ ch, e ∈ s) ∧ ch.length ≤ (piece p).card / q + 1 :=
    fun p => chop_finset (piece p) hq_pos
  let chList : Fin 50 × Fin 50 × Bool → List (Finset (V × V) × Fin 50 × Fin 50) := fun p =>
    (Classical.choose (hchop p)).map (fun s => (s, p.1, p.2.1))
  let allP : List (Fin 50 × Fin 50 × Bool) := (Finset.univ : Finset (Fin 50 × Fin 50 × Bool)).toList
  let allChunks : List (Finset (V × V) × Fin 50 × Fin 50) := allP.flatMap chList
  refine ⟨allChunks, ?_, ?_, ?_, ?_⟩
  · have hlen_flat : allChunks.length = ∑ p : Fin 50 × Fin 50 × Bool, (chList p).length := by
      dsimp only [allChunks, allP]
      rw [List.length_flatMap, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    have hsum_le : ∑ p : Fin 50 × Fin 50 × Bool, (chList p).length ≤
        ∑ p : Fin 50 × Fin 50 × Bool, ((piece p).card / q + 1) :=
      Finset.sum_le_sum (fun p _ => by
        simpa [chList] using (Classical.choose_spec (hchop p)).2.2.2)
    have hFt_card : Ft.card = n := by
      rw [card_eq_sum_dOut Ft Finset.univ (fun _ _ => Finset.mem_univ _)]
      simp only [Finset.sum_congr rfl (fun v _ => (hFt_reg v).1), Finset.sum_const,
        Finset.card_univ, smul_eq_mul, mul_one, hcardV]
    have hsum_pieces : ∑ p : Fin 50 × Fin 50 × Bool, (piece p).card = H_int.card := by
      rw [← Finset.card_biUnion (fun p1 _ p2 _ hne => hpiece_disj p1 p2 hne), hpiece_union]
    have hHint_le : H_int.card ≤ n := by rw [← hFt_card]; exact Finset.card_le_card hHint_sub
    have hdiv_le : n / q ≤ 25 * B := by
      have hq_mul : 2 * n < q * (50 * B + 1) := by
        dsimp only [q]
        have hrem : 2 * n % (50 * B + 1) < 50 * B + 1 := Nat.mod_lt _ (by omega)
        nlinarith [Nat.div_add_mod (2 * n) (50 * B + 1)]
      have hnq : (n / q) * q ≤ n := Nat.div_mul_le_self n q
      nlinarith
    rw [hlen_flat]
    have h1 := sum_div_le_div_sum Finset.univ (fun p => (piece p).card) hq_pos
    dsimp only at h1
    rw [hsum_pieces] at h1
    rw [Finset.sum_add_distrib] at hsum_le
    have hcard5000 : (Finset.univ : Finset (Fin 50 × Fin 50 × Bool)).card = 5000 := by
      simp [Fintype.card_prod]
    simp only [Finset.sum_const, hcard5000, smul_eq_mul, mul_one] at hsum_le
    have h2 : H_int.card / q ≤ n / q := Nat.div_le_div_right hHint_le
    omega
  · intro r
    have hmem : allChunks.get r ∈ allChunks := List.mem_iff_get.mpr ⟨r, rfl⟩
    rcases List.mem_flatMap.mp hmem with ⟨p, _, hp⟩
    rcases List.mem_map.mp hp with ⟨s, hs, hseq⟩
    have hsp := (Classical.choose_spec (hchop p)).2.1 s hs
    have h1 : (allChunks.get r).1 = s := by rw [← hseq]
    have h2 : (allChunks.get r).2.1 = p.1 := by rw [← hseq]
    have h3 : (allChunks.get r).2.2 = p.2.1 := by rw [← hseq]
    rw [h1, h2, h3]
    refine ⟨hsp.1.trans (hpiece_sub p), hsp.2, noClosedCycle_subset (hpiece_acyc p) hsp.1,
      fun e he => hpiece_sty p e (hsp.1 he)⟩
  · have hpw : allChunks.Pairwise (fun x y => Disjoint x.1 y.1) := by
      refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
      · intro p _
        exact List.pairwise_map.mpr ((Classical.choose_spec (hchop p)).1.imp (fun h => h))
      · refine (Finset.nodup_toList _).imp (fun {p1 p2} hne x hx y hy => ?_)
        rcases List.mem_map.mp hx with ⟨s1, hs1, rfl⟩
        rcases List.mem_map.mp hy with ⟨s2, hs2, rfl⟩
        exact (hpiece_disj p1 p2 hne).mono
          ((Classical.choose_spec (hchop p1)).2.1 s1 hs1).1
          ((Classical.choose_spec (hchop p2)).2.1 s2 hs2).1
    intro r1 r2 hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact List.pairwise_iff_get.mp hpw r1 r2 hlt
    · exact (List.pairwise_iff_get.mp hpw r2 r1 hgt).symm
  · intro e he
    have he' : e ∈ Finset.univ.biUnion piece := by rw [hpiece_union]; exact he
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at he'
    obtain ⟨p, hp⟩ := he'
    obtain ⟨s, hs, hes⟩ := (Classical.choose_spec (hchop p)).2.2.1 e hp
    have hp_allP : p ∈ allP := by
      dsimp only [allP]; rw [Finset.mem_toList]; exact Finset.mem_univ p
    have hmem : (s, p.1, p.2.1) ∈ allChunks :=
      List.mem_flatMap.mpr ⟨p, hp_allP, List.mem_map.mpr ⟨s, hs, rfl⟩⟩
    obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
    exact ⟨r, (congrArg Prod.fst hr).symm ▸ hes⟩

end ChunkHint

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Absorb.Close.PgAbsorb
