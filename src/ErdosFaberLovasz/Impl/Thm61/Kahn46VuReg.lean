import ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux

/-!
# Vu decomposition: energy-increment regular refinement

We prove `ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux.RegularRefinementTheorem`
(Lemma 4.2 of Bradshaw--Methuku, *A proof of Vu's conjecture*, in the revised
energy-increment form).  The argument follows the public Lean formalization
`methuku-git-hub/vu-list-coloring` (commit `8a54f935dfd47a17174ca3002a8373bd3ff49cc5`),
files `Vu/PairMatrix.lean`, `Vu/PartitionMatrix.lean`, `Vu/PartitionEnergy.lean`,
`Vu/WitnessRefinement.lean` and `Vu/EnergyIncrement.lean`, specialised to the
`crossDensity` / `irregularPair` definitions of
`Specs.Kahn46VuDecompositionAux`.
-/

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46VuReg

open Finset Finpartition
open ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux

section Basic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge count of a rectangle equals its density times its area. -/
theorem edge_rectangle (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    (∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then (1 : ℝ) else 0) =
      crossDensity G X Y * ((X.card : ℝ)*Y.card) := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hx
  · simp
  rcases Y.eq_empty_or_nonempty with rfl | hy
  · simp
  have hzero : (X.card : ℝ)*Y.card ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr (card_pos.mpr hx)) (Nat.cast_pos.mpr (card_pos.mpr hy))).ne'
  rw [crossDensity, div_mul_cancel₀ _ hzero]
  apply sum_congr rfl
  intro x _
  have he : Y.filter (G.Adj x) = G.neighborFinset x ∩ Y := by ext y; simp [and_comm]
  simp [← he]

/-- Densities lie in the unit interval. -/
theorem density_mem_unit (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    0 ≤ crossDensity G A B ∧ crossDensity G A B ≤ 1 := by
  unfold crossDensity
  constructor
  · exact div_nonneg (sum_nonneg (fun _ _ => Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rcases A.eq_empty_or_nonempty with rfl | ha
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hb
  · simp
  apply (div_le_iff₀ (mul_pos (Nat.cast_pos.mpr (card_pos.mpr ha))
    (Nat.cast_pos.mpr (card_pos.mpr hb)))).mpr
  simpa using sum_le_sum (s := A) (fun x _ => Nat.cast_le (α := ℝ) |>.mpr
    (card_le_card (s := G.neighborFinset x ∩ B) inter_subset_right))

omit [Fintype V] in
/-- Summing over the classes of a partition recovers the sum over the whole set. -/
theorem sum_partition_classes {P : Finset V} (R : Finpartition P) (f : V → ℝ) :
    ∑ A ∈ R.parts, ∑ x ∈ A, f x = ∑ x ∈ P, f x := by
  calc
    _ = ∑ x ∈ R.parts.biUnion id, f x := (sum_biUnion R.supIndep.pairwiseDisjoint).symm
    _ = _ := by rw [R.biUnion_parts]

end Basic

section Energy

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Density of the pair of ambient classes containing `x` and `y`. -/
noncomputable def cellDensity (R : Finpartition S) (x y : V) : ℝ :=
  crossDensity G (R.part x) (R.part y)

/-- Unnormalised partition energy. A common denominator `|S|²` cancels at
every step. The sum includes diagonal cells. -/
noncomputable def energy (R : Finpartition S) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, (cellDensity G R x y)^2

theorem energy_bounds (R : Finpartition S) :
    0 ≤ energy G R ∧ energy G R ≤ (S.card:ℝ)^2 := by
  refine ⟨sum_nonneg (fun x _ => sum_nonneg fun y _ => sq_nonneg _), ?_⟩
  apply (sum_le_sum (fun x (_ : x ∈ S) =>
    sum_le_sum (g := fun _ => (1:ℝ)) (fun y (_ : y ∈ S) => ?_))).trans_eq
  · simp [pow_two]
  · obtain ⟨h₀,h₁⟩ := density_mem_unit G (R.part x) (R.part y)
    exact (pow_le_pow_left₀ h₀ h₁ 2).trans_eq (by norm_num)

/-- A set is respected by a partition when every class is contained in it or
disjoint from it. -/
def respects (R : Finpartition S) (X : Finset V) : Prop :=
  ∀ A ∈ R.parts, A ⊆ X ∨ Disjoint A X

omit [Fintype V] in
theorem respects_parent (R Q : Finpartition S) (hq : Q ≤ R) {A : Finset V}
    (ha : A ∈ R.parts) : respects Q A := by
  intro U hU
  obtain ⟨B,hB,hu⟩ := hq hU
  by_cases he : B=A
  · exact Or.inl (he ▸ hu)
  · exact Or.inr ((R.supIndep.pairwiseDisjoint hB ha he).mono_left hu)

omit [Fintype V] in
theorem sum_subclasses (R : Finpartition S) (X : Finset V) (hX : X ⊆ S) (hr : respects R X)
    (f : V → ℝ) : ∑ A ∈ R.parts.filter (fun A => A ⊆ X), ∑ x ∈ A, f x = ∑ x ∈ X, f x := by
  classical
  let sub := R.parts.filter fun A => A ⊆ X
  have eq : sub.biUnion id = X := by
    ext x
    constructor
    · rintro hx; obtain ⟨A,hA,hx⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hA).2 hx
    · intro hx
      have hpart := R.part_mem (hX hx)
      have hm := R.mem_part (hX hx)
      exact mem_biUnion.mpr ⟨R.part x,mem_filter.mpr ⟨hpart,(hr _ hpart).resolve_right
        (fun h => disjoint_left.mp h hm hx)⟩,hm⟩
  change (∑ A ∈ sub, ∑ x ∈ A, f x) = _
  apply Eq.trans _ (congrArg (fun z : Finset V => ∑ x ∈ z, f x) eq)
  exact (sum_biUnion (s := sub) (t := id) (fun A hA B hB hne => R.supIndep.pairwiseDisjoint
    (mem_filter.mp hA).1 (mem_filter.mp hB).1 hne)).symm

theorem sum_on_blocks (R : Finpartition S) (X Y : Finset V) (hX : X ⊆ S) (hY : Y ⊆ S)
    (hRX : respects R X) (hRY : respects R Y) (f : V → V → ℝ) :
    (∑ A ∈ R.parts.filter (fun A => A ⊆ X), ∑ B ∈ R.parts.filter (fun B => B ⊆ Y),
      ∑ x ∈ A, ∑ y ∈ B, f x y) = ∑ x ∈ X, ∑ y ∈ Y, f x y := by
  have eq A : (∑ B ∈ R.parts.filter (fun B => B ⊆ Y), ∑ x ∈ A, ∑ y ∈ B, f x y) =
      ∑ x ∈ A, ∑ y ∈ Y, f x y := by
    rw [sum_comm]
    exact sum_congr rfl (fun x _ => sum_subclasses R Y hY hRY (f x))
  simp_rw [eq,sum_subclasses R X hX hRX]

theorem cell_average (R : Finpartition S) (X Y : Finset V) (hX : X ⊆ S) (hY : Y ⊆ S)
    (hRX : respects R X) (hRY : respects R Y) :
    (∑ x ∈ X, ∑ y ∈ Y, cellDensity G R x y) = crossDensity G X Y*((X.card:ℝ)*Y.card) := by
  let e (x y : V) : ℝ := if G.Adj x y then 1 else 0
  have per A (hA : A ∈ R.parts) B (hB : B ∈ R.parts) :
      (∑ x ∈ A, ∑ y ∈ B, cellDensity G R x y) = ∑ x ∈ A, ∑ y ∈ B, e x y := by
    have eq x (hx : x ∈ A) y (hy : y ∈ B) : cellDensity G R x y = crossDensity G A B := by
      simp [cellDensity,R.part_eq_of_mem hA hx,R.part_eq_of_mem hB hy]
    rw [sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => eq x hx y hy))]
    dsimp [e]
    rw [edge_rectangle]
    simp; ring
  rw [←edge_rectangle]
  apply Eq.trans (sum_on_blocks R X Y hX hY hRX hRY (cellDensity G R)).symm
  apply Eq.trans _ (sum_on_blocks R X Y hX hY hRX hRY e)
  exact sum_congr rfl (fun A ha => sum_congr rfl fun B hb =>
    per A (mem_filter.mp ha).1 B (mem_filter.mp hb).1)

theorem energy_gain_cell (R Q : Finpartition S) (hq : Q ≤ R) (A B : Finset V)
    (ha : A ∈ R.parts) (hb : B ∈ R.parts) :
    (∑ x ∈ A, ∑ y ∈ B, (cellDensity G Q x y)^2) - (A.card:ℝ)*B.card*(crossDensity G A B)^2 =
    ∑ x ∈ A, ∑ y ∈ B, (cellDensity G Q x y-crossDensity G A B)^2 := by
  let p := crossDensity G A B
  have av := cell_average G Q A B (R.le ha) (R.le hb) (respects_parent R Q hq ha)
    (respects_parent R Q hq hb)
  have eq x y : (cellDensity G Q x y-p)^2 = (cellDensity G Q x y)^2 + p^2 -
      (2*p)*cellDensity G Q x y := by ring
  change _ = ∑ x ∈ A, ∑ y ∈ B, (cellDensity G Q x y-p)^2
  simp_rw [eq,sum_sub_distrib,sum_add_distrib,←mul_sum,av]
  simp only [sum_const,nsmul_eq_mul,p]; ring

/-- An irregular witness occupying at least `ρ` on either side forces an
increase of `ρ⁴` times the area of the whole cell. -/
theorem witness_energy (Q : Finpartition S) (A B X Y : Finset V) (ρ : ℝ) (hρ : 0 < ρ)
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hX : X ⊆ A) (hY : Y ⊆ B)
    (hRX : respects Q X) (hRY : respects Q Y) (hx : ρ*A.card ≤ X.card) (hy : ρ*B.card ≤ Y.card)
    (hneA : A.Nonempty) (hneB : B.Nonempty) (hbad : ρ < |crossDensity G X Y-crossDensity G A B|) :
    ρ^4*((A.card:ℝ)*B.card) ≤ ∑ x ∈ A, ∑ y ∈ B, (cellDensity G Q x y-crossDensity G A B)^2 := by
  let g (z : V × V) := cellDensity G Q z.1 z.2-crossDensity G A B
  let m := (X.card:ℝ)*Y.card
  let p := crossDensity G X Y-crossDensity G A B
  have hm : 0 < m := mul_pos ((mul_pos hρ (Nat.cast_pos.mpr hneA.card_pos)).trans_le hx)
    ((mul_pos hρ (Nat.cast_pos.mpr hneB.card_pos)).trans_le hy)
  have sumg : (∑ z ∈ X ×ˢ Y, g z) = m*p := by
    simp only [sum_product,g,sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw [cell_average G Q X Y (hX.trans hAS) (hY.trans hBS) hRX hRY]
    simp [m,p,card_product]; ring
  have hcs : (m*p)^2 ≤ m*∑ z ∈ X ×ˢ Y, (g z)^2 := by
    have h := sum_mul_sq_le_sq_mul_sq (X ×ˢ Y) (fun _ => (1:ℝ)) g
    simpa [sumg,card_product,m] using h
  have gain : m*p^2 ≤ ∑ z ∈ X ×ˢ Y, (g z)^2 :=
    (mul_le_mul_iff_of_pos_left hm).mp (by nlinarith only [hcs])
  have harea := mul_le_mul hx hy (mul_nonneg hρ.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hpow : ρ^2 ≤ p^2 := (pow_le_pow_left₀ hρ.le hbad.le 2).trans_eq (sq_abs p)
  have h := mul_le_mul (show ρ^2*((A.card:ℝ)*B.card) ≤ m by dsimp [m]; nlinarith only [harea])
    hpow (sq_nonneg ρ) hm.le
  apply le_trans (by nlinarith only [h] : ρ^4*((A.card:ℝ)*B.card) ≤ m*p^2) (gain.trans ?_)
  simp only [sum_product,g]
  apply (sum_le_sum (fun x _ => sum_le_sum_of_subset_of_nonneg hY (fun y _ _ => sq_nonneg _))).trans
  exact sum_le_sum_of_subset_of_nonneg hX (fun x _ _ => sum_nonneg fun y _ => sq_nonneg _)

end Energy

section Witnesses

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The two subsets witnessing failure of regularity on an ordered cell. -/
def witness (ρ : ℝ) (A B X Y : Finset V) : Prop :=
  X ⊆ A ∧ Y ⊆ B ∧ ρ*A.card ≤ X.card ∧ ρ*B.card ≤ Y.card ∧
    ρ < |crossDensity G X Y-crossDensity G A B|

private theorem reverse_witness {ρ : ℝ} {A B X Y : Finset V}
    (h : witness G ρ A B X Y) : witness G ρ B A Y X :=
  ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,by
    simpa only [crossDensity_swap G Y X,crossDensity_swap G B A] using h.2.2.2.2⟩

private theorem exists_witness (ρ : ℝ) (A B : Finset V) :
    ∃ w : Finset V × Finset V, irregularPair G ρ A B → witness G ρ A B w.1 w.2 := by
  by_cases h : irregularPair G ρ A B
  · obtain ⟨X,hX,Y,hY,hs,ht,hb⟩ := h
    exact ⟨(X,Y),fun _ => ⟨hX,hY,hs,ht,hb⟩⟩
  · exact ⟨(∅,∅),fun hi => (h hi).elim⟩

omit [Fintype V] in
private theorem split_respects (R : Finpartition S) (cuts : Finset V → Finset (Finset V))
    {A X : Finset V} (hA : A ∈ R.parts) (hX : X ⊆ A) (hc : X ∈ cuts A) :
    respects (R.bind fun B _ => atomise B (cuts B)) X := by
  classical
  intro U hu
  obtain ⟨B,hB,hu⟩ := mem_bind.mp hu
  by_cases eq : B=A
  · subst B
    obtain ⟨F,_,rfl⟩ := (mem_atomise.mp hu).2
    by_cases hf : X ∈ F
    · exact Or.inl fun x hx => ((mem_filter.mp hx).2 X hc).mp hf
    · exact Or.inr (disjoint_left.mpr fun x hx h => hf (((mem_filter.mp hx).2 X hc).mpr h))
  · exact Or.inr ((R.supIndep.pairwiseDisjoint hB hA eq).mono ((atomise B (cuts B)).le hu) hX)

/-- Split each class at one witness per partner, with one extra witness for its
diagonal pair. The same two witnesses serve the reverse ordered pair. -/
theorem witness_refinement (R : Finpartition S) (ρ : ℝ) :
    ∃ Q : Finpartition S, Q ≤ R ∧ Q.parts.card ≤ R.parts.card*2^(R.parts.card+1) ∧
    ∀ A ∈ R.parts, ∀ B ∈ R.parts, irregularPair G ρ A B →
      ∃ X Y, witness G ρ A B X Y ∧ respects Q X ∧ respects Q Y := by
  classical
  choose w hw using exists_witness G ρ
  let rank := Fintype.equivFin (Finset V)
  let row (A B : Finset V) := if rank A ≤ rank B then (w A B).1 else (w B A).2
  let cuts (A : Finset V) := insert (w A A).2 (R.parts.image (row A))
  let Q := R.bind fun A _ => atomise A (cuts A)
  have hrow A B (hb : B ∈ R.parts) : row A B ∈ cuts A :=
    mem_insert_of_mem (mem_image_of_mem _ hb)
  have hvalid A (hA : A ∈ R.parts) B (hB : B ∈ R.parts) (hle : rank A ≤ rank B)
      (hi : irregularPair G ρ A B) :
      witness G ρ A B (w A B).1 (w A B).2 ∧ respects Q (w A B).1 ∧ respects Q (w A B).2 := by
    have hwit := hw A B hi
    refine ⟨hwit,split_respects R cuts hA hwit.1 (by simpa [row,hle] using hrow A B hB),
      split_respects R cuts hB hwit.2.1 ?_⟩
    by_cases he : A=B
    · subst B; exact mem_insert_self ..
    · have hn : ¬rank B ≤ rank A := fun h => he (rank.injective (le_antisymm hle h))
      simpa [row,hn] using hrow B A hA
  refine ⟨Q,?_,?_,?_⟩
  · intro U hu
    obtain ⟨A,hA,hu⟩ := mem_bind.mp hu
    exact ⟨A,hA,(atomise A (cuts A)).le hu⟩
  · rw [show Q.parts.card = _ from card_bind ..]
    apply (sum_le_sum (g := fun _ => 2^(R.parts.card+1)) (fun A _ => ?_)).trans_eq
    · simp
    · exact (card_atomise_le ..).trans (Nat.pow_le_pow_right (by decide)
        ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1)))
  · intro A hA B hB hi
    rcases le_total (rank A) (rank B) with h | h
    · exact ⟨_,_,hvalid A hA B hB h hi⟩
    · obtain ⟨hw,hx,hy⟩ := hvalid B hB A hA h (irregular_swap G ρ A B hi)
      exact ⟨_,_,reverse_witness G hw,hy,hx⟩

end Witnesses

section EnergyIncrement

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Total area of the irregular cells of a partition. -/
noncomputable def irregularMass (R : Finpartition S) (ρ : ℝ) : ℝ := by
  classical
  exact ∑ e ∈ (R.parts ×ˢ R.parts).filter (fun e => irregularPair G ρ e.1 e.2),
    (e.1.card:ℝ)*e.2.card

private theorem sum_cells (R : Finpartition S) (f : V → V → ℝ) :
    (∑ e ∈ R.parts ×ˢ R.parts, ∑ x ∈ e.1, ∑ y ∈ e.2, f x y) = ∑ x ∈ S, ∑ y ∈ S, f x y := by
  rw [sum_product]
  calc
    _ = ∑ A ∈ R.parts, ∑ x ∈ A, ∑ y ∈ S, f x y := by
      apply sum_congr rfl; intro A _
      rw [sum_comm]; exact sum_congr rfl fun x _ => sum_partition_classes R _
    _ = _ := sum_partition_classes R _

/-- Refining all irregular cells at once increases the unnormalised energy
by at least `ρ⁴` times their total area. -/
theorem refine_energy_gain (R : Finpartition S) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ Q : Finpartition S, Q ≤ R ∧ Q.parts.card ≤ R.parts.card*2^(R.parts.card+1) ∧
      ρ^4 * irregularMass G R ρ ≤ energy G Q - energy G R := by
  classical
  obtain ⟨Q,hq,hs,hw⟩ := witness_refinement G R ρ
  refine ⟨Q,hq,hs,?_⟩
  let gain (e : Finset V × Finset V) :=
    ∑ x ∈ e.1, ∑ y ∈ e.2, (cellDensity G Q x y-cellDensity G R x y)^2
  let old (e : Finset V × Finset V) := ∑ x ∈ e.1, ∑ y ∈ e.2, (cellDensity G R x y)^2
  let new (e : Finset V × Finset V) := ∑ x ∈ e.1, ∑ y ∈ e.2, (cellDensity G Q x y)^2
  have cell (A B : Finset V) (ha : A ∈ R.parts) (hb : B ∈ R.parts) (x : V) (hx : x ∈ A)
      (y : V) (hy : y ∈ B) :
      cellDensity G R x y = crossDensity G A B := by
    simp [cellDensity,R.part_eq_of_mem ha hx,R.part_eq_of_mem hb hy]
  have hg e (he : e ∈ R.parts ×ˢ R.parts) :
      gain e = ∑ x ∈ e.1, ∑ y ∈ e.2, (cellDensity G Q x y-crossDensity G e.1 e.2)^2 :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
      rw [cell _ _ (mem_product.mp he).1 (mem_product.mp he).2 x hx y hy]
  have hc e (he : e ∈ R.parts ×ˢ R.parts) : gain e = new e-old e := by
    obtain ⟨ha,hb⟩ := mem_product.mp he
    have ho : old e = (e.1.card:ℝ)*e.2.card*(crossDensity G e.1 e.2)^2 := by
      rw [show old e = ∑ x ∈ e.1, ∑ y ∈ e.2, (crossDensity G e.1 e.2)^2 from
        sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [cell _ _ ha hb x hx y hy]]
      simp; ring
    rw [hg e he, ←energy_gain_cell G R Q hq _ _ ha hb,ho]
  rw [irregularMass,mul_sum]
  calc
    _ ≤ ∑ e ∈ (R.parts ×ˢ R.parts).filter (fun e => irregularPair G ρ e.1 e.2), gain e := by
      apply sum_le_sum; intro e he
      obtain ⟨he,hbad⟩ := mem_filter.mp he
      obtain ⟨ha,hb⟩ := mem_product.mp he
      obtain ⟨X,Y,h,hx,hy⟩ := hw _ ha _ hb hbad
      rw [hg e he]
      exact witness_energy G Q _ _ X Y ρ hρ (R.le ha) (R.le hb) h.1 h.2.1 hx hy h.2.2.1 h.2.2.2.1
        (R.nonempty_of_mem_parts ha) (R.nonempty_of_mem_parts hb) h.2.2.2.2
    _ ≤ ∑ e ∈ R.parts ×ˢ R.parts, gain e := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun e _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by
      rw [sum_congr rfl hc,sum_sub_distrib]
      exact congrArg₂ (· - ·) (sum_cells R _) (sum_cells R _)

/-- Uniform bound for the number of subclasses after a fixed number of steps. -/
def refinementBound (m : ℕ) : ℕ → ℕ
  | 0 => m
  | n+1 => let k := refinementBound m n; k*2^(k+1)

private theorem bound_succ (m n : ℕ) : refinementBound m n ≤ refinementBound m (n+1) :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem energy_regular_refinement (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ) :
    ∃ K : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (R : Finpartition (univ : Finset V)), R.parts.card ≤ m →
      ∃ Q : Finpartition (univ : Finset V), Q ≤ R ∧ Q.parts.card ≤ K ∧
        irregularMass G Q ρ ≤ ρ*(Fintype.card V:ℝ)^2 := by
  classical
  let t := ⌈1/ρ^5⌉₊
  refine ⟨refinementBound m t,?_⟩
  intro W _ _ H _ R hr
  let area := (Fintype.card W : ℝ)^2
  let good (Q : Finpartition (univ : Finset W)) := irregularMass H Q ρ ≤ ρ*area
  have steps (n : ℕ) : ∃ Q : Finpartition (univ : Finset W), Q ≤ R ∧
      Q.parts.card ≤ refinementBound m n ∧
      (good Q ∨ n=0 ∨ (n:ℝ)*ρ^5*area < energy H Q) := by
    induction n with
    | zero => exact ⟨R,le_rfl,hr,Or.inr (Or.inl rfl)⟩
    | succ n ih =>
      obtain ⟨P,hP,hs,he⟩ := ih
      by_cases hg : good P
      · exact ⟨P,hP,hs.trans (bound_succ ..),Or.inl hg⟩
      · obtain ⟨Q,hq,hsize,hgain⟩ := refine_energy_gain H P ρ hρ
        have hp : ρ*area < irregularMass H P ρ := lt_of_not_ge hg
        have hinc := (mul_lt_mul_of_pos_left hp (show 0 < ρ^4 by positivity)).trans_le hgain
        have previous : (n:ℝ)*ρ^5*area ≤ energy H P := by
          rcases he with hg'|hn|hlt
          · contradiction
          · simpa [hn] using (energy_bounds H P).1
          · exact hlt.le
        refine ⟨Q,hq.trans hP,
          hsize.trans (Nat.mul_le_mul hs (Nat.pow_le_pow_right (by decide)
            (Nat.add_le_add_right hs 1))),
          Or.inr (Or.inr ?_)⟩
        push_cast; nlinarith only [previous,hinc]
  obtain ⟨Q,hq,hs,hend⟩ := steps t
  refine ⟨Q,hq,hs,?_⟩
  rcases hend with hg | ht | he
  · exact hg
  · have : 0 < t := Nat.ceil_pos.mpr (by positivity); omega
  · have ht : 1 ≤ (t:ℝ)*ρ^5 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
    have hbound : energy H Q ≤ area := by simpa [area] using (energy_bounds H Q).2
    exact ((not_lt_of_ge ((le_mul_of_one_le_left (sq_nonneg _) ht).trans' hbound)) he).elim

end EnergyIncrement

/-- Lemma 4.2 (regular refinement) of the revised proof of Proposition 3.1. -/
theorem regular_refinement : RegularRefinementTheorem := by
  intro ρ hρ _hρ₁ m₀ _hm₀
  obtain ⟨K, hK⟩ := energy_regular_refinement ρ hρ m₀
  exact ⟨K, fun V _ _ G _ Q hQ => hK V G Q hQ⟩

end ErdosFaberLovasz.Impl.Thm61.Kahn46VuReg
