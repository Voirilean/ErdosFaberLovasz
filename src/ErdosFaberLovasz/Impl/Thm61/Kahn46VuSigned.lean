import ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux
import ErdosFaberLovasz.Impl.Thm61.Kahn46VuReg

/-!
# Vu decomposition: the signed cut (coefficient decomposition)

We prove `ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux.SignedCutTheorem`
(the coefficient cut producing a `SignedDecomposition` from a test family).
The argument follows the public Lean formalization
`methuku-git-hub/vu-list-coloring` (commit
`8a54f935dfd47a17174ca3002a8373bd3ff49cc5`), files
`Vu/EligiblePairs.lean`, `Vu/RegularRows.lean`, `Vu/PairMatrix.lean`,
`Vu/RevisedClasses.lean`, `Vu/RevisedGood.lean`, `Vu/RevisedBlockCut.lean`,
`Vu/RevisedOverlap.lean`, `Vu/RevisedRowEstimates.lean`,
`Vu/RevisedErrors.lean`, `Vu/RevisedCoefficientCut.lean`,
`Vu/RevisedCoefficientRows.lean`, `Vu/RevisedRectangles.lean` and
`Vu/RevisedSigned.lean`, specialised to the `crossDensity` / `irregularPair`
definitions of `Specs.Kahn46VuDecompositionAux`.
-/

namespace ErdosFaberLovasz.Impl.Thm61.Kahn46VuSigned

open Finset Finpartition
open ErdosFaberLovasz.Specs.Kahn46VuAux
open ErdosFaberLovasz.Specs.Kahn46VuDecompositionAux

section Generic

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]

/-- Entry (M) of the centered graph matrix on a pair of density `d`. -/
noncomputable def centeredEntry (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℝ) (x y : V) : ℝ := (d - (if G.Adj x y then 1 else 0)) / (1-d)

/-- Every covered unordered pair is assigned to the least common piece. -/
theorem least_joint_piece (P : I → Finset V) (x y : V) (h : (jointPieces P x y).Nonempty) :
    ∃! i, i ∈ jointPieces P x y ∧ ∀ j ∈ jointPieces P x y, i ≤ j := by
  let F := jointPieces P x y
  exact ⟨F.min' h, ⟨min'_mem _ _,fun j hj => min'_le _ _ hj⟩,
    fun j hj => le_antisymm (hj.2 _ (min'_mem _ _)) (min'_le _ _ hj.1)⟩

end Generic

section RegularRows

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]

/-- A regular pair controls each row subset tested against the whole second
class. For a small subset the entry bound gives the same coarse estimate. -/
theorem row_subset_discrepancy (A X : Finset V) (e : V → ℝ)
    (ρ n : ℝ) (hρ : 0 ≤ ρ) (hn : 0 ≤ n) (hX : X ⊆ A)
    (he : ∀ x ∈ A, |e x| ≤ n)
    (hreg : ρ * A.card ≤ X.card → |∑ x ∈ X, e x| ≤ ρ * X.card * n) :
    |∑ x ∈ X, e x| ≤ ρ * A.card * n := by
  by_cases hlarge : ρ * A.card ≤ X.card
  · exact (hreg hlarge).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hX)) hρ) hn)
  · have habs := abs_sum_le_sum_abs e X
    apply habs.trans
    calc
      _ ≤ ∑ _x ∈ X, n := sum_le_sum (fun x hx => he x (hX hx))
      _ = (X.card : ℝ) * n := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_ge hlarge) hn

/-- A uniform bound on every subset sum gives an L¹ bound on the whole class. -/
theorem sum_abs_le_twice_cut (A : Finset V) (e : V → ℝ) (q : ℝ)
    (hcut : ∀ X ⊆ A, |∑ x ∈ X, e x| ≤ q) : ∑ x ∈ A, |e x| ≤ 2*q := by
  classical
  let P := A.filter fun x => 0 ≤ e x
  let N := A.filter fun x => ¬ 0 ≤ e x
  have hP := (abs_le.mp (hcut P (filter_subset _ _))).2
  have hN := (abs_le.mp (hcut N (filter_subset _ _))).1
  have htotal : ∑ x ∈ A, |e x| = (∑ x ∈ P, e x) - ∑ x ∈ N, e x := by
    rw [← sum_filter_add_sum_filter_not A (fun x => 0 ≤ e x) (fun x => |e x|)]
    have h₁ : ∑ x ∈ P, |e x| = ∑ x ∈ P, e x :=
      sum_congr rfl (fun x hx => abs_of_nonneg (mem_filter.mp hx).2)
    have h₂ : ∑ x ∈ N, |e x| = ∑ x ∈ N, -e x :=
      sum_congr rfl (fun x hx => abs_of_neg (lt_of_not_ge (mem_filter.mp hx).2))
    change (∑ x ∈ P, |e x|) + (∑ x ∈ N, |e x|) = _
    rw [h₁, h₂, sum_neg_distrib, sub_eq_add_neg]
  rw [htotal]
  linarith

/-- Part of the bad-rows estimate that counts vertices failing (G). -/
theorem bad_rows_card (A : Finset V)
    (e : V → J → ℝ) (n : J → ℝ) (ρ size : ℝ) (hρ : 0 < ρ) (hs : 0 < size)
    (hn : ∀ j, 0 ≤ n j) (hnt : ∑ j, n j ≤ size)
    (he : ∀ x ∈ A, ∀ j, |e x j| ≤ n j)
    (hreg : ∀ j, ∀ X ⊆ A, ρ * A.card ≤ X.card →
        |∑ x ∈ X, e x j| ≤ ρ * X.card * n j) :
    ((A.filter (fun x => 4 * √ρ * size < ∑ j, |e x j|)).card : ℝ) ≤ √ρ * A.card := by
  classical
  let Bad := A.filter (fun x => 4 * √ρ * size < ∑ j, |e x j|)
  have hmean : ∑ x ∈ A, ∑ j, |e x j| ≤ 2 * (ρ * A.card) * size := by
    rw [sum_comm]
    calc
      _ ≤ ∑ j, 2 * (ρ * A.card * n j) := by
        apply sum_le_sum
        intro j _
        exact sum_abs_le_twice_cut A _ _ (fun X hX =>
          row_subset_discrepancy A X _ ρ (n j) hρ.le (hn j) hX
            (fun x hx => he x hx j) (hreg j X hX))
      _ = 2 * (ρ * A.card) * ∑ j, n j := by simp only [mul_assoc, mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hnt (by positivity)
  have hMarkov : (Bad.card : ℝ) * (4 * √ρ * size) ≤ ∑ x ∈ A, ∑ j, |e x j| := by
    calc
      _ = ∑ _x ∈ Bad, 4 * √ρ * size := by simp
      _ ≤ ∑ x ∈ Bad, ∑ j, |e x j| :=
        sum_le_sum (fun x hx => (mem_filter.mp hx).2.le)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  change (Bad.card : ℝ) ≤ _
  have hroot := Real.sq_sqrt hρ.le
  apply (mul_le_mul_iff_of_pos_right (mul_pos (Real.sqrt_pos.mpr hρ) hs)).mp
  have hnonneg : 0 ≤ ρ * A.card * size := by positivity
  calc
    _ ≤ 2 * (ρ * A.card) * size / 4 := by linarith [hMarkov.trans hmean]
    _ ≤ ρ * A.card * size := by linarith
    _ = √ρ ^ 2 * A.card * size := by rw [hroot]
    _ = _ := by ring

/-- The bad-rows estimate for a family of regular partner classes. -/
theorem bad_rows_of_regular_pairs (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (B : J → Finset V) (ρ size : ℝ)
    (hA : A.Nonempty) (hB : ∀ j, (B j).Nonempty) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hs : 0 < size) (ht : ∑ j, ((B j).card : ℝ) ≤ size)
    (hreg : ∀ j, ∀ X ⊆ A, ∀ Y ⊆ B j, ρ * A.card ≤ X.card → ρ * (B j).card ≤ Y.card →
      |crossDensity G X Y - crossDensity G A (B j)| ≤ ρ) :
    ((A.filter fun x => 4 * √ρ * size <
      ∑ j, |((G.neighborFinset x ∩ B j).card : ℝ) - crossDensity G A (B j) * (B j).card|).card : ℝ)
      ≤ √ρ * A.card := by
  classical
  let deg (x : V) (j : J) : ℝ := (G.neighborFinset x ∩ B j).card
  let d (j : J) := crossDensity G A (B j)
  have hdeg₀ (x : V) (j : J) : 0 ≤ deg x j := Nat.cast_nonneg _
  have hdeg (x : V) (j : J) : deg x j ≤ (B j).card :=
    Nat.cast_le.mpr (card_le_card inter_subset_right)
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr hA)
  have hBpos j : (0 : ℝ) < (B j).card := Nat.cast_pos.mpr (card_pos.mpr (hB j))
  have hd₀ j : 0 ≤ d j := div_nonneg (sum_nonneg fun x _ => hdeg₀ x j) (mul_pos hApos (hBpos j)).le
  have hd₁ j : d j ≤ 1 := by
    apply (div_le_iff₀ (mul_pos hApos (hBpos j))).mpr
    simpa using sum_le_sum (s := A) (fun x _ => hdeg x j)
  apply bad_rows_card A (fun x j => deg x j - d j * (B j).card) (fun j => (B j).card) ρ size hρ hs
    (fun j => (hBpos j).le) ht
  · intro x _ j
    have hbd : d j * (B j).card ≤ (B j).card := by
      simpa using mul_le_mul_of_nonneg_right (hd₁ j) (hBpos j).le
    have hbot := mul_nonneg (hd₀ j) (hBpos j).le
    exact abs_le.mpr ⟨by linarith [hdeg₀ x j], by linarith [hdeg x j]⟩
  · intro j X hX hlarge
    have hXpos : (0 : ℝ) < X.card := (mul_pos hρ hApos).trans_le hlarge
    have htest := hreg j X hX (B j) (subset_refl _) hlarge
      (by simpa using mul_le_mul_of_nonneg_right hρ₁ (hBpos j).le)
    have hden := mul_pos hXpos (hBpos j)
    have hsum : ∑ x ∈ X, (deg x j - d j * (B j).card) =
        (crossDensity G X (B j) - d j) * (X.card * (B j).card : ℝ) := by
      rw [sum_sub_distrib, sub_mul]
      unfold crossDensity
      rw [div_mul_cancel₀ _ hden.ne']
      simp only [sum_const, nsmul_eq_mul]
      dsimp [deg]
      ring
    rw [hsum, abs_mul, abs_of_pos hden, mul_assoc]
    exact mul_le_mul_of_nonneg_right htest hden.le

end RegularRows

section Densities

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On every subrectangle of a sparse regular pair the centered sum has
absolute value at most `ρ` times the full rectangle area divided by `δ`. -/
theorem regular_pair_rectangle (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (ρ δ : ℝ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hd : crossDensity G A B < 1-δ)
    (hreg : ∀ X ⊆ A, ∀ Y ⊆ B, ρ * A.card ≤ X.card → ρ * B.card ≤ Y.card →
      |crossDensity G X Y - crossDensity G A B| ≤ ρ)
    (X : Finset V) (hX : X ⊆ A) (Y : Finset V) (hY : Y ⊆ B) :
    |∑ x ∈ X, ∑ y ∈ Y, centeredEntry G (crossDensity G A B) x y| ≤ ρ*((A.card:ℝ)*B.card)/δ := by
  classical
  let d := crossDensity G A B
  let M := centeredEntry G d
  have hd₀ : 0 ≤ d := (Kahn46VuReg.density_mem_unit G A B).1
  have hd₁ : d ≤ 1 := (Kahn46VuReg.density_mem_unit G A B).2
  have hden : δ ≤ 1-d := by dsimp [d]; linarith only [hd]
  have hpos := hδ.trans_le hden
  change |∑ x ∈ X, ∑ y ∈ Y, M x y| ≤ _
  let a : ℝ := X.card
  let b : ℝ := Y.card
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hm : a ≤ A.card := Nat.cast_le.mpr (card_le_card hX)
  have hn : b ≤ B.card := Nat.cast_le.mpr (card_le_card hY)
  have hxy : |d-crossDensity G X Y| ≤ 1 := abs_le.mpr (by
    obtain ⟨h₀,h₁⟩ := Kahn46VuReg.density_mem_unit G X Y
    constructor <;> linarith)
  have hcut : |d-crossDensity G X Y| * (a*b) ≤ ρ * ((A.card : ℝ)*B.card) := by
    by_cases hlarge : ρ*A.card ≤ a ∧ ρ*B.card ≤ b
    · have hh := hreg X hX Y hY hlarge.1 hlarge.2
      rw [abs_sub_comm] at hh
      exact mul_le_mul hh (mul_le_mul hm hn hb (Nat.cast_nonneg _)) (mul_nonneg ha hb) hρ.le
    · apply (mul_le_mul_of_nonneg_right hxy (mul_nonneg ha hb)).trans
      rw [one_mul]
      push_neg at hlarge
      by_cases hrow : ρ*A.card ≤ a
      · calc
          a*b ≤ (A.card : ℝ) * (ρ*B.card) := mul_le_mul hm (hlarge hrow).le hb (Nat.cast_nonneg _)
          _ = _ := by ring
      · calc
          a*b ≤ (ρ*A.card) * B.card := mul_le_mul (le_of_not_ge hrow) hn hb (by positivity)
          _ = _ := by ring
  have heq : (∑ x ∈ X, ∑ y ∈ Y, M x y) =
      (d - crossDensity G X Y) * (a*b) / (1-d) := by
    simp only [M, centeredEntry, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, Kahn46VuReg.edge_rectangle]
    simp only [a, b, sum_const, nsmul_eq_mul]
    ring
  rw [heq, abs_div, abs_mul, abs_of_nonneg (mul_nonneg ha hb), abs_of_pos hpos]
  apply (div_le_div_of_nonneg_right hcut hpos.le).trans
  exact div_le_div_of_nonneg_left (by positivity) hδ hden

end Densities

section Rectangles

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

/-- Add local cancellation bounds using the incidence multiplicity on both sides. -/
theorem sum_piece_rectangles (P : I → Finset V) (X Y : Finset V) (D r : ℕ)
    (c B : ℝ) (hc : 0 ≤ c) (hB : 0 ≤ B) (s : I → ℝ)
    (hX : X.card ≤ D) (hY : Y.card ≤ D) (hp : ∀ i, (P i).card ≤ 2*D)
    (hm : ∀ x, (univ.filter fun i => x ∈ P i).card ≤ r)
    (hlocal : ∀ i, |s i| ≤ c*((P i).card:ℝ)^2)
    (hentry : ∀ i, |s i| ≤ B*((X ∩ P i).card:ℝ)*(Y ∩ P i).card) :
    ∑ i, |s i| ≤ 2*r*D^2*√(c*B) := by
  classical
  let n (S : Finset V) (i : I) : ℝ := (S ∩ P i).card
  have count (S : Finset V) (hS : S.card ≤ D) : ∑ i, n S i ≤ (r:ℝ)*D := by
    have eq (i : I) : n S i = ∑ x ∈ S, if x ∈ P i then (1:ℝ) else 0 := by simp [n]
    simp_rw [eq]
    rw [sum_comm]
    have bound (x : V) : (∑ i, if x ∈ P i then (1:ℝ) else 0) ≤ r := by simpa [←sum_filter] using Nat.cast_le (α := ℝ) |>.mpr (hm x)
    apply (sum_le_sum (fun x (_ : x ∈ S) => bound x)).trans
    simpa [mul_comm] using mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hS) (Nat.cast_nonneg r)
  have cs := Real.sum_sqrt_mul_sqrt_le (f := n X) (g := n Y) univ (fun i => Nat.cast_nonneg _) (fun i => Nat.cast_nonneg _)
  have conc : ∑ i, √(n X i)*√(n Y i) ≤ (r:ℝ)*D := by
    apply cs.trans
    apply (mul_le_mul (Real.sqrt_le_sqrt (count X hX)) (Real.sqrt_le_sqrt (count Y hY)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    exact Real.mul_self_sqrt (by positivity)
  have loc (i : I) : |s i| ≤ 2*D*√(c*B)*(√(n X i)*√(n Y i)) := by
    have h := mul_le_mul (hlocal i) (hentry i) (abs_nonneg _) (mul_nonneg hc (sq_nonneg _))
    have hx : 0 ≤ n X i := Nat.cast_nonneg _
    have hy : 0 ≤ n Y i := Nat.cast_nonneg _
    have hs : |s i| ≤ (P i).card*√(c*B)*(√(n X i)*√(n Y i)) := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      simp only [mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hy,Real.sq_sqrt (mul_nonneg hc hB)]
      dsimp only [n]
      nlinarith only [h]
    apply hs.trans
    gcongr
    exact_mod_cast hp i
  apply (sum_le_sum fun i _ => loc i).trans
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left conc (by positivity)).trans_eq (by ring)

end Rectangles

section Partitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Decompose a sum over `X` into its restrictions to the classes of a partition. -/
theorem sum_parts_inter {P : Finset V} (R : Finpartition P) (X : Finset V) (f : V → ℝ)
    (supp : ∀ x ∈ X, x ∉ P → f x = 0) :
    (∑ A ∈ R.parts, ∑ x ∈ X ∩ A, f x) = ∑ x ∈ X, f x := by
  classical
  have eq (A : Finset V) : (∑ x ∈ X ∩ A, f x) = ∑ x ∈ A, if x ∈ X then f x else 0 := by
    simp only [← sum_filter]
    congr 1; ext; simp [and_comm]
  simp_rw [eq]
  rw [Kahn46VuReg.sum_partition_classes, ← sum_filter]
  exact sum_subset (fun x hx => (mem_filter.mp hx).2) (fun x hx hn => supp x hx (fun h => hn (mem_filter.mpr ⟨h,hx⟩)))

/-- The good-row bound applied to all regular classes of the actual partition. -/
theorem irregular_row_count (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V)
    (R : Finpartition P) (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (A : Finset V) (ha : A ∈ R.parts) :
    ((A.filter fun x => 4*√ρ*P.card < regularRowError G R ρ A x).card : ℝ) ≤ √ρ*A.card := by
  classical
  let F := regularPartners G R ρ A
  have hsub : F ⊆ R.parts := filter_subset _ _
  have hsum : ∑ b : ↥F, ((b.val).card : ℝ) ≤ P.card := by
    rw [sum_coe_sort F (fun U : Finset V => (U.card : ℝ))]
    exact_mod_cast (sum_le_sum_of_subset (f := card) hsub).trans_eq R.sum_card_parts
  have hne : P.Nonempty := (R.nonempty_of_mem_parts ha).mono (R.le ha)
  have hh := bad_rows_of_regular_pairs G A (fun b : ↥F => b.val) ρ P.card
    (R.nonempty_of_mem_parts ha)
    (fun b => R.nonempty_of_mem_parts (hsub b.property)) hρ hρ₁
    (Nat.cast_pos.mpr (card_pos.mpr hne)) hsum (by
      intro b X hx Y hy hX hY
      by_contra! h
      exact (mem_filter.mp b.property).2 ⟨X,hx,Y,hy,hX,hY,h⟩)
  have sum_eq (x : V) := sum_coe_sort F (fun b : Finset V => |((G.neighborFinset x ∩ b).card : ℝ) - crossDensity G A b * b.card|)
  simp_rw [sum_eq] at hh
  exact hh

/-- The good vertices of a regular partition miss at most `√ρ` of the class. -/
theorem nongood_vertices_bound (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V)
    (R : Finpartition P) (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ((P \ goodVertices G R ρ).card : ℝ) ≤ √ρ*P.card := by
  classical
  let bad (A : Finset V) := A.filter fun x => 4*√ρ*P.card < regularRowError G R ρ A x
  have sub : P \ goodVertices G R ρ ⊆ R.parts.biUnion bad := by
    intro x hx
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hx
    exact mem_biUnion.mpr ⟨R.part x,R.part_mem hp,mem_filter.mpr ⟨R.mem_part hp,
      lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hp,h⟩))⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans
  push_cast
  apply (sum_le_sum (fun A hA => irregular_row_count G P R ρ hρ hρ₁ A hA)).trans_eq
  rw [←mul_sum]
  congr 1
  exact_mod_cast R.sum_card_parts

end Partitions

section Classes

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D r K : ℕ} {ω ρ δ : ℝ}

/-- The centered block of an ordinary pair, zero off ordinary pairs. -/
noncomputable def block (d : Classes G D r K ω ρ δ I) (i : I) (x y : V) : ℝ := by
  classical exact if d.ordinary i x y then
    centeredEntry G (crossDensity G (d.part i x) (d.part i y)) x y else 0

/-- The signed coefficient function of the decomposition. -/
noncomputable def beta (d : Classes G D r K ω ρ δ I) (x y : V) : ℝ := by
  classical exact if G.Adj x y then -1 else ∑ i, if d.first i x y then block d i x y else 0

/-- Correction term for non-ordinary first-piece pairs. -/
noncomputable def extra (d : Classes G D r K ω ρ δ I) (i : I) (x y : V) : ℝ := by
  classical exact if d.first i x y ∧ G.Adj x y ∧ ¬d.ordinary i x y ∧ ¬d.dense i x y then -1 else 0

/-- The eligible regular classes of the partition of piece `i` for row `x`. -/
noncomputable def blocks (d : Classes G D r K ω ρ δ I) (i : I) (x : V) : Finset (Finset V) := by
  classical exact (d.partition i).parts.filter (fun B => x ∈ d.good i ∧ d.regular i (d.part i x) B)

/-- Number of neighbours of `x` in a class `B`. -/
noncomputable def count (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (B : Finset V) : ℝ :=
  ((G.neighborFinset x ∩ B).card : ℝ)

/-- Row discrepancy of `x` on a class `B` relative to a piece class. -/
noncomputable def err (d : Classes G D r K ω ρ δ I) (i : I) (x : V) (B : Finset V) : ℝ :=
  |count G x B - crossDensity G (d.part i x) B * B.card|

/-- Admissible entries in piece `i` for the pair `(x, y)`. -/
def admissible (d : Classes G D r K ω ρ δ I) (i : I) (x y : V) : Prop :=
  x ∈ d.piece i ∧ y ∈ d.piece i ∧ d.eligible i (d.part i x) (d.part i y)

/-- The coefficient cut term, zero on hard edges. -/
noncomputable def omittedHard (d : Classes G D r K ω ρ δ I) (x y : V) : ℝ := by
  classical exact if d.hardGraph.Adj x y then 0 else beta d x y

/-- Entries assigned to an earlier joint piece. -/
noncomputable def earlierTerm (d : Classes G D r K ω ρ δ I) (i : I) (x y : V) : ℝ := by
  classical exact if d.first i x y then 0 else block d i x y

theorem first_unique (d : Classes G D r K ω ρ δ I) {i j : I} {x y : V}
    (hi : d.first i x y) (hj : d.first j x y) : i = j :=
  le_antisymm (hi.2 _ hj.1) (hj.2 _ hi.1)

theorem first_eligible (d : Classes G D r K ω ρ δ I) {i : I} {x y : V}
    (h : d.first i x y) : d.eligible i (d.part i x) (d.part i y) := by
  obtain ⟨hx,hy⟩ := (mem_filter.mp h.1).2
  intro j hj _ hab
  exact (not_le_of_gt hj) (h.2 j (mem_filter.mpr ⟨mem_univ _,hab.1 ((d.partition i).mem_part hx),
    hab.2 ((d.partition i).mem_part hy)⟩))

theorem ordinary_swap (d : Classes G D r K ω ρ δ I) (i : I) (x y : V)
    (h : d.ordinary i x y) : d.ordinary i y x :=
  ⟨h.2.1,h.1,d.regular_swap _ _ _ h.2.2.1,(crossDensity_swap G _ _) ▸ h.2.2.2⟩

theorem good_subset (d : Classes G D r K ω ρ δ I) (i : I) : d.good i ⊆ d.piece i :=
  filter_subset _ _

theorem block_symm (d : Classes G D r K ω ρ δ I) (i : I) (x y : V) :
    block d i x y = block d i y x := by
  by_cases h : d.ordinary i x y
  · have hy : d.ordinary i y x := ordinary_swap d i x y h
    simp [block,h,hy,centeredEntry,crossDensity_swap G (d.part i x) (d.part i y),G.adj_comm x y]
  · simp [block,h,show ¬ d.ordinary i y x from fun h' => h (ordinary_swap d i y x h')]

theorem beta_symm (d : Classes G D r K ω ρ δ I) (x y : V) : beta d x y = beta d y x := by
  classical
  by_cases h : G.Adj x y
  · simp [beta,h,h.symm]
  simp only [beta,if_neg h,if_neg (fun (hy : G.Adj y x) => h hy.symm)]
  exact sum_congr rfl (fun i _ => by simp only [d.first_symm i x y,block_symm d i x y])

theorem block_bound (d : Classes G D r K ω ρ δ I) (i : I) (x y : V) (hδ : 0 < δ) :
    |block d i x y| ≤ 1/δ := by
  by_cases h : d.ordinary i x y
  · have den := h.2.2.2
    have hu := Kahn46VuReg.density_mem_unit G (d.part i x) (d.part i y)
    simp only [block,if_pos h,centeredEntry,abs_div]
    rw [abs_of_pos (by linarith : 0 < 1-crossDensity G (d.part i x) (d.part i y))]
    apply le_trans (div_le_div_of_nonneg_right (b := (1:ℝ)) ?_ (by linarith))
    · exact one_div_le_one_div_of_le hδ (by linarith)
    · split <;> apply abs_le.mpr <;> constructor <;> linarith
  · simp [block,h,hδ.le]

/-- Blocks vanish outside the good vertices. -/
theorem block_support (d : Classes G D r K ω ρ δ I) (i : I) (x y : V)
    (h : x ∉ d.good i ∨ y ∉ d.good i) : block d i x y = 0 := by
  have hn : ¬ d.ordinary i x y := fun h' => h.elim (fun h => h h'.1) (fun h => h h'.2.1)
  simp [block,hn]

/-- The regular cut: the block sum over any rectangle of a piece is small. -/
theorem regular_cut (d : Classes G D r K ω ρ δ I) (i : I) (X Y : Finset V)
    (hρ : 0 < ρ) (hδ : 0 < δ) :
    |∑ x ∈ X, ∑ y ∈ Y, block d i x y| ≤ ρ*((d.piece i).card:ℝ)^2/δ := by
  classical
  let R := d.partition i
  let good := d.good i
  let sub (Z A : Finset V) := (Z ∩ A) ∩ good
  let val (A B : Finset V) := ∑ x ∈ X ∩ A, ∑ y ∈ Y ∩ B, block d i x y
  have part_sum : (∑ A ∈ R.parts, ∑ B ∈ R.parts, val A B) = ∑ x ∈ X, ∑ y ∈ Y, block d i x y := by
    have inner (A : Finset V) : (∑ B ∈ R.parts, val A B) = ∑ x ∈ X ∩ A, ∑ y ∈ Y, block d i x y := by
      unfold val
      rw [sum_comm]
      exact sum_congr rfl (fun x _ => sum_parts_inter R Y _ (fun y _ hy => block_support d i x y (Or.inr (fun h => hy (good_subset d i h)))))
    simp_rw [inner]
    exact sum_parts_inter R X _ (fun x _ hx => sum_eq_zero fun y _ => block_support d i x y (Or.inl (fun h => hx (good_subset d i h))))
  have localBound A (ha : A ∈ R.parts) B (hb : B ∈ R.parts) : |val A B| ≤ ρ*((A.card:ℝ)*B.card)/δ := by
    have trim : val A B = ∑ x ∈ sub X A, ∑ y ∈ sub Y B, block d i x y := by
      apply Eq.trans (sum_subset (s₁ := sub X A) inter_subset_left (fun x hx hn => sum_eq_zero fun y _ =>
        block_support d i x y (Or.inl fun h => hn (mem_inter.mpr ⟨hx,h⟩)))).symm
      exact sum_congr rfl (fun x _ => (sum_subset (s₁ := sub Y B) inter_subset_left (fun y hy hn =>
        block_support d i x y (Or.inr fun h => hn (mem_inter.mpr ⟨hy,h⟩)))).symm)
    rw [trim]
    have cls {Z A : Finset V} (hA : A ∈ R.parts) {x} (hx : x ∈ sub Z A) : d.part i x = A :=
      R.part_eq_of_mem hA (mem_inter.mp (mem_inter.mp hx).1).2
    by_cases hab : d.low i A B
    · have eq (x) (hx : x ∈ sub X A) (y) (hy : y ∈ sub Y B) :
          block d i x y = centeredEntry G (crossDensity G A B) x y := by
        simp [block,Classes.ordinary,cls ha hx,cls hb hy,hab,show x ∈ d.good i from (mem_inter.mp hx).2,show y ∈ d.good i from (mem_inter.mp hy).2]
      rw [sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => eq x hx y hy))]
      exact regular_pair_rectangle G A B ρ δ hρ hδ hab.2
        (fun X hX Y hY h₁ h₂ => le_of_not_gt fun h => hab.1.2 ⟨X,hX,Y,hY,h₁,h₂,h⟩)
        _ (inter_subset_left.trans inter_subset_right) _ (inter_subset_left.trans inter_subset_right)
    · have eq (x) (hx : x ∈ sub X A) (y) (hy : y ∈ sub Y B) : block d i x y = 0 := by
        simp [block,Classes.ordinary,cls ha hx,cls hb hy,hab]
      rw [sum_eq_zero (fun x hx => sum_eq_zero fun y hy => eq x hx y hy),abs_zero]
      positivity
  rw [←part_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun A ha => (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun B hb => localBound A ha B hb)))).trans_eq
  have area : (∑ A ∈ R.parts, (A.card:ℝ)) = (d.piece i).card := by exact_mod_cast R.sum_card_parts
  simp only [←sum_div,←mul_sum,←sum_mul,area]
  ring

theorem ordinary_admissible (d : Classes G D r K ω ρ δ I) {i : I} {x y : V}
    (h : d.ordinary i x y) : admissible d i x y :=
  ⟨good_subset d i h.1, good_subset d i h.2.1, h.2.2.1.1⟩

/-- Eligible entries assigned earlier lie in a small intersection at the row vertex. -/
theorem earlier_piece (d : Classes G D r K ω ρ δ I) {i : I} {x y : V}
    (ha : admissible d i x y) (hn : ¬ d.first i x y) :
    ∃ j, x ∈ d.piece j ∧ y ∈ d.piece i ∩ d.piece j ∧ ((d.piece i ∩ d.piece j).card:ℝ) ≤ ω*D := by
  classical
  have hi : i ∈ jointPieces d.piece x y := mem_filter.mpr ⟨mem_univ _,ha.1,ha.2.1⟩
  have hex : ∃ j ∈ jointPieces d.piece x y, j < i := by
    by_contra hcon
    push_neg at hcon
    exact hn ⟨hi,fun j hj => hcon j hj⟩
  obtain ⟨j,hj,hlt⟩ := hex
  obtain ⟨hx,hy⟩ := (mem_filter.mp hj).2
  refine ⟨j,hx,mem_inter.mpr ⟨ha.2.1,hy⟩,le_of_not_gt (fun hgt => ?_)⟩
  apply ha.2.2 j hlt hgt
  exact ⟨(d.refines i _ ((d.partition i).part_mem ha.1) j hlt hgt).resolve_right
    (fun h => disjoint_left.mp h ((d.partition i).mem_part ha.1) hx),
    (d.refines i _ ((d.partition i).part_mem ha.2.1) j hlt hgt).resolve_right
    (fun h => disjoint_left.mp h ((d.partition i).mem_part ha.2.1) hy)⟩

/-- Lemma on overlapping pieces, with incidences counted separately for each piece. -/
theorem earlier_occurrences (d : Classes G D r K ω ρ δ I) (x : V) (hω : 0 ≤ ω) :
    (by classical exact ∑ i, ((univ.filter (fun y => admissible d i x y ∧ ¬d.first i x y)).card:ℝ)) ≤
      (r:ℝ)^2*ω*D := by
  classical
  let active := univ.filter fun i => x ∈ d.piece i
  let bad i := univ.filter (fun y => admissible d i x y ∧ ¬d.first i x y)
  let small i j := if ((d.piece i ∩ d.piece j).card:ℝ) ≤ ω*D then d.piece i ∩ d.piece j else ∅
  have size i j : ((small i j).card:ℝ) ≤ ω*D := by
    dsimp [small]; split <;> simp_all [mul_nonneg hω (Nat.cast_nonneg D)]
  have one i : ((bad i).card:ℝ) ≤ active.card*(ω*D) := by
    have sub : bad i ⊆ active.biUnion (small i) := by
      intro y hy
      obtain ⟨j,hx,hy,hs⟩ := earlier_piece d (mem_filter.mp hy).2.1 (mem_filter.mp hy).2.2
      exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hx⟩,by simpa [small,hs] using hy⟩
    apply (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans
    push_cast
    simpa using sum_le_sum (s := active) (fun j _ => size i j)
  have zero (i : I) (hi : i ∉ active) : bad i = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro y hy
    exact hi (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.1.1⟩)
  change ∑ i, ((bad i).card:ℝ) ≤ _
  rw [← sum_subset (subset_univ active) (fun i _ hi => by simp [zero i hi])]
  apply (sum_le_sum (fun i _ => one i)).trans
  simp only [sum_const,nsmul_eq_mul]
  have h := Nat.cast_le (α := ℝ) |>.mpr (d.multiplicity x)
  change (active.card:ℝ) ≤ r at h
  calc
    _ = (active.card:ℝ)^2*(ω*D) := by ring
    _ ≤ (r:ℝ)^2*(ω*D) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2) (by positivity)
    _ = _ := by ring

/-- A sum of selected occurrences in any row costs one copy of each column,
plus the incidences already assigned to an earlier piece. -/
theorem row_occurrences (d : Classes G D r K ω ρ δ I) (x : V) (Y : Finset V)
    (S : I → Finset V) (hω : 0 ≤ ω)
    (hs : ∀ i y, y ∈ S i → y ∈ Y ∧ admissible d i x y) :
    (∑ i, ((S i).card:ℝ)) ≤ Y.card + (r:ℝ)^2*ω*D := by
  classical
  let F i := (S i).filter fun y => d.first i x y
  let E i := (S i).filter fun y => ¬d.first i x y
  have hdis : (↑(univ : Finset I) : Set I).PairwiseDisjoint F := by
    intro i _ j _ hij
    exact disjoint_left.mpr (fun y hi hj => hij (first_unique d (mem_filter.mp hi).2 (mem_filter.mp hj).2))
  have hf : (∑ i, (F i).card) ≤ Y.card := by
    rw [← card_biUnion hdis]
    apply card_le_card
    intro y hy
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hy
    exact (hs i y (mem_filter.mp h).1).1
  have he i : E i ⊆ univ.filter (fun y => admissible d i x y ∧ ¬d.first i x y) :=
    fun y h => mem_filter.mpr ⟨mem_univ _,(hs i y (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have hsum i : ((S i).card:ℝ) = (F i).card+(E i).card := by
    have h := Finset.filter_card_add_filter_neg_card_eq_card (s := S i) (p := fun y => d.first i x y)
    have h' : (F i).card + (E i).card = (S i).card := h
    exact_mod_cast h'.symm
  simp_rw [hsum,sum_add_distrib]
  exact add_le_add (by exact_mod_cast hf) ((sum_le_sum (fun i _ => Nat.cast_le (α := ℝ) |>.mpr (card_le_card (he i)))).trans (earlier_occurrences d x hω))

end Classes

section RowEstimates

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D r K : ℕ} {ω ρ δ : ℝ}

theorem mem_blocks (d : Classes G D r K ω ρ δ I) (i : I) (x : V) (B : Finset V) :
    B ∈ blocks d i x ↔ B ∈ (d.partition i).parts ∧ x ∈ d.good i ∧
      d.regular i (d.part i x) B := by
  classical simp [blocks]

/-- The two row estimates, on all eligible regular classes. -/
theorem row_estimates (d : Classes G D r K ω ρ δ I) (x : V)
    (hω : 0 ≤ ω) (ho : (r:ℝ)^2*ω ≤ 1) (hρ : 0 ≤ ρ)
    (hs : 8*r*√ρ ≤ δ) (hdeg : G.degree x ≤ D) :
    (∑ i, ∑ B ∈ blocks d i x, count G x B) ≤ 2*D ∧
    (∑ i, ∑ B ∈ blocks d i x, err d i x B) ≤ δ*D := by
  classical
  let N := G.neighborFinset x
  let S i := (blocks d i x).biUnion (fun B => N ∩ B)
  have rep i : (S i).card = ∑ B ∈ blocks d i x, (N ∩ B).card := by
    apply card_biUnion
    intro A ha B hb hab
    exact ((d.partition i).supIndep.pairwiseDisjoint ((mem_blocks d i x A).mp ha).1
      ((mem_blocks d i x B).mp hb).1 hab).mono inter_subset_right inter_subset_right
  have occ := row_occurrences d x N S hω (by
    intro i y hy
    obtain ⟨B,hB,hy⟩ := mem_biUnion.mp hy
    obtain ⟨hB,hx,hreg⟩ := (mem_blocks d i x B).mp hB
    obtain ⟨hn,hy⟩ := mem_inter.mp hy
    exact ⟨hn,good_subset d i hx,(d.partition i).le hB hy,by
      simpa [Classes.part,(d.partition i).part_eq_of_mem hB hy] using hreg.1⟩)
  simp_rw [rep,Nat.cast_sum] at occ
  have hN : (N.card:ℝ) ≤ D := by
    have hc : N.card = G.degree x := SimpleGraph.card_neighborFinset_eq_degree G x
    rw [hc]
    exact_mod_cast hdeg
  have sumErr (i : I) (hi : x ∈ d.good i) :
      (∑ B ∈ blocks d i x, err d i x B) ≤ 4*√ρ*(d.piece i).card := by
    have hsub : blocks d i x ⊆ regularPartners G (d.partition i) ρ (d.part i x) := by
      intro B hb
      obtain ⟨hB,_,h⟩ := (mem_blocks d i x B).mp hb
      exact mem_filter.mpr ⟨hB,h.2⟩
    have hbound : regularRowError G (d.partition i) ρ (d.part i x) x ≤
        4*√ρ*(d.piece i).card := by
      have h := hi
      simp only [Classes.good, goodVertices, Classes.part, mem_filter] at h
      exact h.2
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun B _ _ => abs_nonneg _)).trans hbound
  refine ⟨?_,?_⟩
  · change ∑ i, ∑ B ∈ blocks d i x, ((N ∩ B).card:ℝ) ≤ 2*D
    linarith only [occ,hN,mul_le_mul_of_nonneg_right ho (Nat.cast_nonneg D)]
  let A := univ.filter fun i => x ∈ d.good i
  rw [← sum_subset (subset_univ A) (fun i _ hi => ?_)]
  · apply (sum_le_sum (fun i hi => (sumErr i (mem_filter.mp hi).2).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast d.size i : ((d.piece i).card:ℝ) ≤ 2*D) (by positivity)))).trans
    have hA : A.card ≤ r := by
      apply le_trans (card_le_card (t := univ.filter (fun i => x ∈ d.piece i)) ?_) (d.multiplicity x)
      exact fun i hi => mem_filter.mpr ⟨mem_univ _,good_subset d i (mem_filter.mp hi).2⟩
    simp only [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hA) (by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg D)]
  · have h : x ∉ d.good i := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hem : blocks d i x = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro B hb
      exact h ((mem_blocks d i x B).mp hb).2.1
    simp [hem]

end RowEstimates

section Errors

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D r K : ℕ} {ω ρ δ : ℝ}

theorem extra_cases (d : Classes G D r K ω ρ δ I) (i : I) (x y : V) (he : extra d i x y ≠ 0) :
    d.first i x y ∧ (x ∉ d.good i ∨ y ∉ d.good i ∨
      irregularPair G ρ (d.part i x) (d.part i y)) := by
  classical
  unfold extra at he
  split at he
  next h =>
    refine ⟨h.1,?_⟩
    by_contra! hn
    have hreg : d.regular i (d.part i x) (d.part i y) := ⟨first_eligible d h.1, hn.2.2⟩
    rcases lt_or_ge (crossDensity G (d.part i x) (d.part i y)) (1-δ) with hl|hh
    · exact h.2.2.1 ⟨hn.1,hn.2.1,hreg,hl⟩
    · exact h.2.2.2 ⟨hn.1,hn.2.1,hreg,hh⟩
  next => exact False.elim (he rfl)

theorem irregular_pairs_mass (d : Classes G D r K ω ρ δ I) (i : I) :
    (by classical exact ∑ x ∈ d.piece i, ∑ y ∈ d.piece i,
      if irregularPair G ρ (d.part i x) (d.part i y) then (1:ℝ) else 0) ≤
      ρ*((d.piece i).card:ℝ)^2 := by
  classical
  let R := d.partition i
  let f (x y : V) : ℝ := if irregularPair G ρ (d.part i x) (d.part i y) then 1 else 0
  change ∑ x ∈ d.piece i, ∑ y ∈ d.piece i, f x y ≤ _
  apply le_trans _ (d.irregular i)
  apply le_of_eq
  rw [← Kahn46VuReg.sum_partition_classes R (fun x => ∑ y ∈ d.piece i, f x y), sum_filter, sum_product]
  apply sum_congr rfl
  intro A ha
  simp_rw [← Kahn46VuReg.sum_partition_classes R (fun y => f _ y)]
  rw [sum_comm]
  apply sum_congr rfl
  intro B hb
  have eq x (hx : x ∈ A) y (hy : y ∈ B) : f x y = if irregularPair G ρ A B then 1 else 0 := by
    have hpx : (d.partition i).part x = A := R.part_eq_of_mem ha hx
    have hpy : (d.partition i).part y = B := R.part_eq_of_mem hb hy
    simp only [f,Classes.part,hpx,hpy]
  rw [sum_congr rfl (fun x hx => sum_congr rfl fun y hy => eq x hx y hy)]
  split <;> simp

/-- The correction term is small on every rectangle of a piece. -/
theorem extra_cut (d : Classes G D r K ω ρ δ I) (i : I) (X Y : Finset V)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    |∑ x ∈ X, ∑ y ∈ Y, extra d i x y| ≤ (ρ+2*√ρ)*((d.piece i).card:ℝ)^2 := by
  classical
  let P := d.piece i
  let bad := P \ d.good i
  let ind (x : V) : ℝ := if x ∈ bad then 1 else 0
  let irr (x y : V) : ℝ := if irregularPair G ρ (d.part i x) (d.part i y) then 1 else 0
  have trim : (∑ x ∈ X, ∑ y ∈ Y, extra d i x y) = ∑ x ∈ X ∩ P, ∑ y ∈ Y ∩ P, extra d i x y := by
    have out x y (ho : x ∉ P ∨ y ∉ P) : extra d i x y = 0 := by
      by_contra he
      have h := (mem_filter.mp (extra_cases d i x y he).1.1).2
      exact ho.elim (fun hn => hn h.1) (fun hn => hn h.2)
    rw [← sum_subset (s₁ := X ∩ P) inter_subset_left (fun x hx hn => sum_eq_zero fun y _ => out x y (Or.inl fun h => hn (mem_inter.mpr ⟨hx,h⟩)))]
    exact sum_congr rfl (fun x _ => (sum_subset (s₁ := Y ∩ P) inter_subset_left (fun y hy hn =>
      out x y (Or.inr fun h => hn (mem_inter.mpr ⟨hy,h⟩)))).symm)
  rw [trim]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun x _ => abs_sum_le_sum_abs (fun y => extra d i x y) (Y ∩ P))).trans
  have bound x (hx : x ∈ P) y (hy : y ∈ P) : |extra d i x y| ≤ ind x+ind y+irr x y := by
    have h₁ : |extra d i x y| ≤ 1 := by unfold extra; split <;> norm_num
    by_cases he : extra d i x y = 0
    · simp only [he,abs_zero,ind,irr]; split <;> split <;> split <;> norm_num
    apply h₁.trans
    rcases (extra_cases d i x y he).2 with hn|hn|hir
    · have hh : x ∈ bad := mem_sdiff.mpr ⟨hx,hn⟩
      simp only [ind,if_pos hh,irr]; split <;> split <;> norm_num
    · have hh : y ∈ bad := mem_sdiff.mpr ⟨hy,hn⟩
      simp only [ind,if_pos hh,irr]; split <;> split <;> norm_num
    · simp only [ind,irr,if_pos hir]; split <;> split <;> norm_num
  have nn x y : 0 ≤ ind x+ind y+irr x y := by dsimp [ind,irr]; split <;> split <;> split <;> norm_num
  apply (sum_le_sum (fun x hx => (sum_le_sum (fun y hy => bound x (mem_inter.mp hx).2 y (mem_inter.mp hy).2)).trans
      (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun y _ _ => nn x y)))).trans
  apply (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun x _ _ => sum_nonneg (fun y _ => nn x y))).trans
  have hi : ∑ x ∈ P, ind x = (bad.card : ℝ) := by
    simp only [ind]
    rw [← sum_filter]
    have hf : P.filter (fun x => x ∈ bad) = bad := by
      ext x; simp [bad]
    rw [hf]
    simp
  have hbad := nongood_vertices_bound G P (d.partition i) ρ hρ hρ₁
  change (bad.card:ℝ) ≤ √ρ*P.card at hbad
  have hirr := irregular_pairs_mass d i
  change (∑ x ∈ P, ∑ y ∈ P, irr x y) ≤ ρ*(P.card:ℝ)^2 at hirr
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,hi,←mul_sum]
  change _ ≤ (ρ+2*√ρ)*(P.card:ℝ)^2
  nlinarith only [mul_le_mul_of_nonneg_right hbad (Nat.cast_nonneg P.card),hirr]

end Errors

section CoefficientCut

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D r K : ℕ} {ω ρ δ : ℝ}

theorem soft_identity (d : Classes G D r K ω ρ δ I) (x y : V) (hδ : 0 < δ) :
    omittedHard d x y =
      (∑ i, (block d i x y + extra d i x y)) - ∑ i, earlierTerm d i x y - d.uncovered x y := by
  classical
  have decomp : (∑ i, (block d i x y + extra d i x y)) - ∑ i, earlierTerm d i x y =
      ∑ i, if d.first i x y then block d i x y + extra d i x y else 0 := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro i _
    by_cases hf : d.first i x y <;> simp [earlierTerm,extra,hf]
  rw [decomp]
  by_cases hc : (jointPieces d.piece x y).Nonempty
  · obtain ⟨j,hj,hu⟩ := least_joint_piece d.piece x y hc
    change d.first j x y at hj
    have huniq (i) (hn : i ≠ j) : ¬ d.first i x y := fun h => hn (hu i h)
    rw [sum_eq_single j (fun i _ hn => by simp [huniq i hn]) (by simp),if_pos hj]
    have hhard : d.hardGraph.Adj x y ↔ G.Adj x y ∧ d.dense j x y := by
      constructor
      · rintro ⟨h,i,hf,hd⟩; exact ⟨h,(hu i hf) ▸ hd⟩
      · rintro ⟨h,hd⟩; exact ⟨h,j,hj,hd⟩
    by_cases hg : G.Adj x y
    · by_cases hd : d.dense j x y
      · have hlo : ¬ d.ordinary j x y := fun h => (not_le.mpr h.2.2.2) hd.2.2.2
        simp [omittedHard,hhard,hg,hd,block,hlo,extra,Classes.uncovered,hc]
      · by_cases hl : d.ordinary j x y
        · have hn : 1-crossDensity G (d.part j x) (d.part j y) ≠ 0 := by
            have h := hl.2.2.2
            linarith
          simp [omittedHard,hhard,hg,hd,beta,block,hl,extra,Classes.uncovered,hc,centeredEntry]
          field_simp
          <;> ring
        · simp [omittedHard,hhard,hg,hd,beta,block,hl,extra,hj,Classes.uncovered,hc]
    · simp only [omittedHard,hhard,hg,false_and,ite_false,beta,Classes.uncovered,hc,not_true_eq_false,and_false,sub_zero]
      rw [sum_eq_single j (fun i _ hn => by simp [huniq i hn]) (by simp),if_pos hj]
      simp [extra,hg]
  · have none (i : I) : ¬ d.first i x y := fun h => hc ⟨i,h.1⟩
    have hh : ¬ d.hardGraph.Adj x y := fun ⟨_,i,hf,_⟩ => none i hf
    by_cases hg : G.Adj x y <;> simp [omittedHard,hh,beta,hg,none,Classes.uncovered,hc]

theorem earlier_cut (d : Classes G D r K ω ρ δ I) (X Y : Finset V) (hX : X.card ≤ D)
    (hω : 0 ≤ ω) (hd : 0 < δ) :
    |∑ x ∈ X, ∑ y ∈ Y, ∑ i, earlierTerm d i x y| ≤ (r:ℝ)^2*ω/δ*D^2 := by
  classical
  let bad i x := univ.filter fun y => admissible d i x y ∧ ¬ d.first i x y
  have point i x y : |earlierTerm d i x y| ≤ if y ∈ bad i x then 1/δ else 0 := by
    by_cases hf : d.first i x y
    · have hn : y ∉ bad i x := fun h => (mem_filter.mp h).2.2 hf
      simp [earlierTerm,hf,hn]
    by_cases hl : d.ordinary i x y
    · have hb : y ∈ bad i x := mem_filter.mpr ⟨mem_univ _,ordinary_admissible d hl,hf⟩
      simpa [earlierTerm,hf,hb] using block_bound d i x y hd
    · simp only [earlierTerm,if_neg hf,block,if_neg hl,abs_zero]
      split
      · exact div_nonneg zero_le_one hd.le
      · exact le_rfl
  have row x : |∑ y ∈ Y, ∑ i, earlierTerm d i x y| ≤ (r:ℝ)^2*ω*D/δ := by
    rw [sum_comm]
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (fun i _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun y _ => point i x y)))).trans
    have bound i : (∑ y ∈ Y, if y ∈ bad i x then 1/δ else 0) ≤ (bad i x).card/δ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (fun y hy => (mem_filter.mp hy).2))) hd.le
    apply (sum_le_sum (fun i _ => bound i)).trans
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (earlier_occurrences d x hω) hd.le
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun x _ => row x)).trans ?_)
  simp only [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hX) (by positivity)).trans_eq (by ring)

theorem local_terms_cut (d : Classes G D r K ω ρ δ I) (X Y : Finset V)
    (hX : X.card ≤ D) (hY : Y.card ≤ D) (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    |∑ x ∈ X, ∑ y ∈ Y, ∑ i, (block d i x y + extra d i x y)| ≤
      2*r*D^2*√((ρ/δ+ρ+2*√ρ)/δ) := by
  classical
  let S i x y := block d i x y + extra d i x y
  let s i := ∑ x ∈ X, ∑ y ∈ Y, S i x y
  let c := ρ/δ+ρ+2*√ρ
  have localB i : |s i| ≤ c*((d.piece i).card:ℝ)^2 := by
    simp only [s,S,sum_add_distrib]
    apply (abs_add_le ..).trans ((add_le_add (regular_cut d i X Y hρ hd) (extra_cut d i X Y hρ hρ₁)).trans_eq ?_)
    dsimp [c]; ring
  have one i x y : |S i x y| ≤ 1/δ := by
    by_cases hl : d.ordinary i x y
    · simpa [S,extra,hl] using block_bound d i x y hd
    · simp only [S,block,if_neg hl,zero_add,extra]; split
      · rw [abs_neg, abs_one]
        exact (le_div_iff₀ hd).mpr (by simpa using hd₁)
      · simp [hd.le]
  have entry i : |s i| ≤ (1/δ)*((X ∩ d.piece i).card:ℝ)*(Y ∩ d.piece i).card := by
    have out x y (h : x ∉ d.piece i ∨ y ∉ d.piece i) : S i x y = 0 := by
      have he : extra d i x y = 0 := by
        by_contra hn
        have hh := (mem_filter.mp (extra_cases d i x y hn).1.1).2
        exact h.elim (fun hn => hn hh.1) (fun hn => hn hh.2)
      change block d i x y + extra d i x y = 0
      rw [he,add_zero]
      exact block_support d i x y (h.imp (fun hn h => hn (good_subset d i h)) (fun hn h => hn (good_subset d i h)))
    dsimp only [s]
    rw [← sum_subset (s₁ := X ∩ d.piece i) inter_subset_left (fun x hx hn => sum_eq_zero fun y _ => out x y (Or.inl fun h => hn (mem_inter.mpr ⟨hx,h⟩)))]
    apply (abs_sum_le_sum_abs ..).trans
    have row x : |∑ y ∈ Y, S i x y| ≤ (Y ∩ d.piece i).card*(1/δ) := by
      rw [← sum_subset (s₁ := Y ∩ d.piece i) inter_subset_left (fun y hy hn => out x y (Or.inr fun h => hn (mem_inter.mpr ⟨hy,h⟩)))]
      exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun y _ => one i x y)).trans_eq (by simp))
    apply (sum_le_sum (fun x _ => row x)).trans_eq
    simp only [sum_const,nsmul_eq_mul]; ring
  have eq : (∑ x ∈ X, ∑ y ∈ Y, ∑ i, S i x y) = ∑ i, s i := by
    dsimp only [s]
    simp_rw [sum_comm (s := Y) (t := univ)]
    rw [sum_comm]
  change |∑ x ∈ X, ∑ y ∈ Y, ∑ i, S i x y| ≤ _
  rw [eq]
  have hc : 0 ≤ c := by
    dsimp [c]
    exact add_nonneg (add_nonneg (div_nonneg hρ.le hd.le) hρ.le) (by positivity)
  have hB : 0 ≤ (1:ℝ)/δ := div_nonneg zero_le_one hd.le
  exact (abs_sum_le_sum_abs ..).trans (by simpa [c,div_eq_mul_inv] using sum_piece_rectangles d.piece X Y D r c (1/δ) hc hB s hX hY d.size d.multiplicity localB entry)

end CoefficientCut

section CoefficientRows

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D r K : ℕ} {ω ρ δ : ℝ}

theorem beta_entries (d : Classes G D r K ω ρ δ I) (x y : V) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    -1 ≤ beta d x y ∧ beta d x y ≤ 1/δ := by
  classical
  by_cases hg : G.Adj x y
  · simp [beta,hg]; linarith [inv_pos.mpr hδ]
  have lower i : 0 ≤ block d i x y := by
    unfold block
    split
    next h =>
      have ht := h.2.2.2
      simpa [centeredEntry,hg] using div_nonneg (Kahn46VuReg.density_mem_unit G (d.part i x) (d.part i y)).1
        (by linarith : 0 ≤ 1-crossDensity G (d.part i x) (d.part i y))
    next => exact le_rfl
  rw [beta,if_neg hg]
  by_cases hc : (jointPieces d.piece x y).Nonempty
  · obtain ⟨i,hi,hu⟩ := least_joint_piece d.piece x y hc
    change d.first i x y at hi
    rw [sum_eq_single i (fun j _ hn => by simp [show ¬d.first j x y from fun hj => hn (hu j hj)]) (by simp),if_pos hi]
    exact ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (lower i),(le_abs_self _).trans (block_bound d i x y hδ)⟩
  · simp [show ∀ i, ¬d.first i x y from fun i h => hc ⟨i,h.1⟩,hδ.le]

theorem beta_support (d : Classes G D r K ω ρ δ I) (x : V) (hdeg : G.degree x ≤ D) (hD : 1+2*r ≤ D) :
    (by classical exact (univ.filter (fun y => beta d x y ≠ 0)).card) ≤ D^2 := by
  classical
  let act := univ.filter fun i => x ∈ d.piece i
  let Q := act.biUnion d.piece
  have sub : univ.filter (fun y => beta d x y ≠ 0) ⊆ G.neighborFinset x ∪ Q := by
    intro y hy
    by_contra! hn
    rw [mem_union,not_or] at hn
    have hg : ¬G.Adj x y := by simpa using hn.1
    have none (i : I) : ¬d.first i x y := by
      intro hf
      obtain ⟨hx,hy⟩ := (mem_filter.mp hf.1).2
      exact hn.2 (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,hy⟩)
    exact (mem_filter.mp hy).2 (by simp [beta,hg,none])
  have bound : Q.card ≤ r*(2*D) := calc
    _ ≤ ∑ i ∈ act, (d.piece i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ act, 2*D := sum_le_sum fun i _ => d.size i
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (2*D) (d.multiplicity x)
  apply ((card_le_card sub).trans (card_union_le ..)).trans
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  nlinarith only [Nat.mul_le_mul_right D hD,bound,hdeg]

theorem beta_row (d : Classes G D r K ω ρ δ I) (x : V)
    (hω : 0 ≤ ω) (ho : (r:ℝ)^2*ω ≤ 1) (hρ : 0 ≤ ρ)
    (hs : 8*r*√ρ ≤ δ) (hd : 0 < δ) (hdeg : G.degree x ≤ D) :
    ∑ y, |beta d x y| ≤ 4*D := by
  classical
  let N := G.neighborFinset x
  let dens i B := crossDensity G (d.part i x) B
  let sel i := (blocks d i x).filter fun B => dens i B < 1-δ
  let price i B := dens i B/(1-dens i B)
  let pos i y := ∑ B ∈ sel i, if y ∈ B \ N then price i B else 0
  have hprice i B (hb : B ∈ sel i) : 0 ≤ price i B := div_nonneg (Kahn46VuReg.density_mem_unit G _ _).1
    (by have hh := (mem_filter.mp hb).2; linarith)
  have hterm i B (hb : B ∈ sel i) (y : V) : 0 ≤ (if y ∈ B \ N then price i B else 0) := by
    split <;> first | exact hprice i B hb | exact le_rfl
  have hpos i y : 0 ≤ pos i y := sum_nonneg (fun B hb => hterm _ _ hb _)
  have point y : |beta d x y| ≤ (if G.Adj x y then 1 else 0)+∑ i, pos i y := by
    by_cases hg : G.Adj x y
    · simp [beta,hg,sum_nonneg (fun i _ => hpos i y)]
    simp only [beta,if_neg hg,zero_add]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum; intro i _
    by_cases hf : d.first i x y
    · simp only [if_pos hf]
      by_cases hl : d.ordinary i x y
      · let B := d.part i y
        have hpy := good_subset d i hl.2.1
        have hb : B ∈ sel i := mem_filter.mpr ⟨(mem_blocks d i x B).mpr ⟨(d.partition i).part_mem hpy,hl.1,hl.2.2.1⟩,hl.2.2.2⟩
        have hy : y ∈ B \ N := mem_sdiff.mpr ⟨(d.partition i).mem_part hpy,by simpa [N] using hg⟩
        calc
          _ = price i B := by simp [block,hl,centeredEntry,hg,price,dens,B,abs_of_nonneg (hprice i B hb)]
          _ = (if y ∈ B \ N then price i B else 0) := by simp [hy]
          _ ≤ pos i y := single_le_sum (fun b hb => hterm i b hb y) hb
      · simpa [block,hl] using hpos i y
    · simpa [hf] using hpos i y
  have row i : (∑ y, pos i y) ≤ ∑ B ∈ blocks d i x, (count G x B+err d i x B/δ) := by
    dsimp only [pos]
    rw [sum_comm]
    have bnd B (hb : B ∈ sel i) : (∑ y, if y ∈ B \ N then price i B else 0) ≤ count G x B+err d i x B/δ := by
      simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      let n := count G x B
      let a := dens i B
      have hden : δ ≤ 1-a := by have hh := (mem_filter.mp hb).2; change a < 1-δ at hh; linarith
      have cardEq : ((B \ N).card:ℝ) = B.card-n := by
        apply eq_sub_of_add_eq
        dsimp [n,count,N]; rw [inter_comm (G.neighborFinset x) B]; exact_mod_cast card_sdiff_add_card_inter B (G.neighborFinset x)
      change _* (a/(1-a)) ≤ n+err d i x B/δ
      rw [cardEq]
      have form : ((B.card:ℝ)-n)*(a/(1-a)) = n+(a*B.card-n)/(1-a) := by field_simp [(hd.trans_le hden).ne']; ring
      rw [form]
      apply add_le_add_left
      have hab : a*B.card-n ≤ err d i x B := by simpa [err,count,n,a,dens,abs_sub_comm] using le_abs_self (a*B.card-n)
      exact (div_le_div_of_nonneg_right hab (hd.trans_le hden).le).trans (div_le_div_of_nonneg_left (abs_nonneg _) hd hden)
    exact (sum_le_sum (fun B hb => bnd B hb)).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun B _ _ =>
      add_nonneg (Nat.cast_nonneg _) (div_nonneg (abs_nonneg _) hd.le)))
  obtain ⟨h₁,h₂⟩ := row_estimates d x hω ho hρ hs hdeg
  apply (sum_le_sum (fun y _ => point y)).trans
  rw [sum_add_distrib,sum_comm (s := univ) (t := univ) (f := fun y i => pos i y)]
  have hcost : (∑ y, if G.Adj x y then (1:ℝ) else 0) = G.degree x := by
    have h1 : (∑ y, if G.Adj x y then (1:ℝ) else 0) =
        ((univ.filter (fun y => G.Adj x y)).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      rfl
    have h2 : univ.filter (fun y => G.Adj x y) = G.neighborFinset x := by
      ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [h1,h2,SimpleGraph.card_neighborFinset_eq_degree]
  rw [hcost]
  have hsum := sum_le_sum (s := univ) (fun i _ => row i)
  simp_rw [sum_add_distrib,←sum_div] at hsum
  linarith only [hsum,h₁,(div_le_iff₀ hd).mpr (by linarith only [h₂] : (∑ i, ∑ B ∈ blocks d i x, err d i x B) ≤ D*δ),Nat.cast_le (α := ℝ) |>.mpr hdeg]

end CoefficientRows

section SignedCut

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [LinearOrder I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D r K : ℕ} {ω ρ δ : ℝ}

theorem coefficient_cut (d : Classes G D r K ω ρ δ I) (X Y : Finset V)
    (hX : X.card ≤ D) (hY : Y.card ≤ D)
    (lam η : ℝ) (hω : 0 ≤ ω) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hu : (∑ x ∈ X, ∑ y ∈ Y, d.uncovered x y) ≤ lam*D^2)
    (budget : 2*r*√((ρ/δ+ρ+2*√ρ)/δ)+(r:ℝ)^2*ω/δ+lam ≤ η/2) :
    |∑ x ∈ X, ∑ y ∈ Y, omittedHard d x y| ≤ η/2*D^2 := by
  simp_rw [fun x y => soft_identity d x y hd, sum_sub_distrib]
  have h := abs_sub (∑ x ∈ X, ∑ y ∈ Y, ∑ i, (block d i x y+extra d i x y))
    (∑ x ∈ X, ∑ y ∈ Y, ∑ i, earlierTerm d i x y)
  apply (abs_sub ..).trans
  have hnn : 0 ≤ ∑ x ∈ X, ∑ y ∈ Y, d.uncovered x y := by
    apply sum_nonneg; intro x _; apply sum_nonneg; intro y _
    simp only [Classes.uncovered]
    split <;> norm_num
  rw [abs_of_nonneg hnn]
  apply (add_le_add (h.trans (add_le_add (local_terms_cut d X Y hX hY hd hd₁ hρ hρ₁) (earlier_cut d X Y hX hω hd))) hu).trans
  linarith only [mul_le_mul_of_nonneg_right budget (sq_nonneg (D:ℝ))]

end SignedCut

/-- The signed cut: from a test family satisfying coverage, counting, size
and omission bounds we obtain a `SignedDecomposition`. -/
theorem signed_of_tests : SignedCutTheorem := by
  intro V I _ _ _ _ G _ D r K ω ρ δ d k R b M η lam U
    hω ho hρ hρ₁ hs hd hd₁ hM hm hD hdeg hu budget cov cnt size om hη
  classical
  have sub x B (hb : B ∈ U x) y (hy : y ∈ B) : d.hardGraph.Adj x y := by
    apply (d.hardGraph.mem_neighborFinset x y).mp
    rw [← cov]; exact mem_biUnion.mpr ⟨_,hb,hy⟩
  refine ⟨{ tests := U
            test_count := cnt
            test_subset := fun x B hb y hy => (G.mem_neighborFinset x y).mpr (sub x B hb y hy).1
            test_size := size
            beta := beta d
            symm := beta_symm d
            edges := fun x y h => by simp [beta,h]
            bounds := fun x y => ⟨(beta_entries d x y hd hd₁).1,(beta_entries d x y hd hd₁).2.trans hm⟩
            support := fun x => beta_support d x (hdeg x) hD
            row_sum := fun x => (beta_row d x hω ho hρ.le hs hd (hdeg x)).trans (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg D))
            omitted := ?_ }⟩
  intro T hT
  obtain ⟨S,hS,hcol⟩ := om T hT
  refine ⟨S,hS,?_⟩
  intro X hX Y hY
  let missed x z : ℝ := if d.hardGraph.Adj x z ∧ z ∉ S x then 1 else 0
  have eq x (hx : x ∈ X) z :
      (if z ∈ S x then 0 else beta d x z) = omittedHard d x z - missed x z := by
    by_cases hy : z ∈ S x
    · have hh : d.hardGraph.Adj x z := by
        rcases hS x (hX hx) with he|hb
        · simp [he] at hy
        · exact sub x _ hb z hy
      simp [omittedHard,missed,hy,hh]
    · by_cases hh : d.hardGraph.Adj x z
      · simp [omittedHard,missed,hy,hh,beta,hh.1]
      · simp [omittedHard,missed,hy,hh]
  rw [sum_congr rfl (fun x hx => sum_congr rfl (fun z _ => eq x hx z))]
  simp_rw [sum_sub_distrib]
  apply (abs_sub ..).trans
  have hcut := coefficient_cut d X Y ((card_le_card hX).trans hT) hY lam η hω hρ hρ₁ hd hd₁
    (hu X Y ((card_le_card hX).trans hT) hY) budget
  have hnn : 0 ≤ ∑ x ∈ X, ∑ z ∈ Y, missed x z :=
    sum_nonneg fun x _ => sum_nonneg fun z _ => by dsimp [missed]; split <;> norm_num
  rw [abs_of_nonneg hnn,sum_comm (s := X) (t := Y) (f := missed)]
  have hz (z : V) : ∑ x ∈ X, missed x z ≤ η*D/2 := by
    apply le_trans _ (hcol z)
    simp [missed,←sum_filter]
    exact card_le_card (filter_subset_filter _ hX)
  have hh := sum_le_sum (s := Y) (fun z _ => hz z)
  simp only [sum_const,nsmul_eq_mul] at hh
  linarith only [hcut,hh,mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hY) (by positivity : 0 ≤ η*D/2)]

end ErdosFaberLovasz.Impl.Thm61.Kahn46VuSigned
