import Mathlib
import ErdosFaberLovasz.Specs.Thm61Tools
import ErdosFaberLovasz.Specs.Thm61Fixed

/-!
# Proposition 6.10: colouring the medium edges (from corrected Proposition 6.8)

Following Kang--Kelly--Kühn--Methuku--Osthus, Proposition 6.8 gives a bounded
colouring whose number of colours is the chromatic index plus a small error.
Theorem 4.6 (Kahn) bounds the chromatic index: at a vertex, linearity makes the
sets obtained by deleting that vertex from incident edges pairwise disjoint.
-/

namespace ErdosFaberLovasz.Impl.Thm61Fixed.Prop610

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Thm61Fixed
open ErdosFaberLovasz.Specs.PaperFramework

private lemma vertexDegree_mul_le_card {V : Type} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (hH : IsLinearHypergraph H)
    (r : ℕ) (hr : 2 ≤ r) (hsize : ∀ e ∈ H, r ≤ e.card) (v : V) :
    vertexDegree H v * (r - 1) ≤ Fintype.card V := by
  classical
  let T := H.filter (fun e => v ∈ e)
  have hdisj : (T : Set (Finset V)).PairwiseDisjoint (fun e => e.erase v) := by
    intro e he f hf hef
    change Disjoint (e.erase v) (f.erase v)
    rw [Finset.disjoint_left]
    intro x hxe hxf
    have hve : v ∈ e := (Finset.mem_filter.mp he).2
    have hvf : v ∈ f := (Finset.mem_filter.mp hf).2
    have hxe' := Finset.mem_erase.mp hxe
    have hxf' := Finset.mem_erase.mp hxf
    have hvx : v ≠ x := fun h => hxe'.1 h.symm
    have hsub : ({v, x} : Finset V) ⊆ e ∩ f := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Finset.mem_inter]
      rcases hy with rfl | rfl
      · exact ⟨hve, hvf⟩
      · exact ⟨hxe'.2, hxf'.2⟩
    have hcard : 2 ≤ (e ∩ f).card := by
      calc
        2 = ({v, x} : Finset V).card := (Finset.card_pair hvx).symm
        _ ≤ (e ∩ f).card := Finset.card_le_card hsub
    have hlin := hH (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 hef
    omega
  have hsub : T.biUnion (fun e => e.erase v) ⊆ Finset.univ.erase v := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨e, he, hxe⟩
    rw [Finset.mem_erase] at hxe ⊢
    exact ⟨hxe.1, Finset.mem_univ _⟩
  have hsum_le : (∑ e ∈ T, (e.erase v).card) ≤ Fintype.card V := by
    calc
      (∑ e ∈ T, (e.erase v).card) ≤ (Finset.univ.erase v).card := by
        rw [← Finset.card_biUnion hdisj]
        exact Finset.card_le_card hsub
      _ ≤ Finset.univ.card := Finset.card_erase_le
      _ = Fintype.card V := Finset.card_univ
  have hsum_ge : T.card * (r - 1) ≤ ∑ e ∈ T, (e.erase v).card := by
    calc
      T.card * (r - 1) = ∑ _e ∈ T, (r - 1) := by simp
      _ ≤ ∑ e ∈ T, (e.erase v).card := by
        apply Finset.sum_le_sum
        intro e he
        have hv : v ∈ e := (Finset.mem_filter.mp he).2
        have hs := hsize e (Finset.mem_filter.mp he).1
        rw [Finset.card_erase_of_mem hv]
        omega
  calc
    vertexDegree H v * (r - 1) = T.card * (r - 1) := by simp [vertexDegree, T]
    _ ≤ ∑ e ∈ T, (e.erase v).card := hsum_ge
    _ ≤ Fintype.card V := hsum_le

private lemma maxDegree_le_div {V : Type} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (hH : IsLinearHypergraph H)
    (r : ℕ) (hr : 2 ≤ r) (hsize : ∀ e ∈ H, r ≤ e.card) :
    maxDegree H ≤ Fintype.card V / (r - 1) := by
  have hdiv : 0 < r - 1 := by omega
  unfold maxDegree
  apply Finset.sup_le
  intro v hv
  apply (Nat.le_div_iff_mul_le hdiv).2
  exact vertexDegree_mul_le_card H hH r hr hsize v

/-- The formalized Proposition 6.10, using Theorem 4.6 and the corrected Proposition 6.8. -/
theorem prop610 : Prop610Fixed := by
  intro h46 h68 γ hγpos hγlt
  have hγ3pos : 0 < γ ^ 3 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (4 / γ) (4 / γ ^ 3))
  let r10 : ℕ := N + 2
  refine ⟨r10, by omega, ?_⟩
  intro r1 hr1
  have hr1_large : 2 ≤ r1 := by dsimp [r10] at hr1; omega
  have hNatR : N ≤ r1 - 1 := by dsimp [r10] at hr1; omega
  let R : ℝ := ((r1 - 1 : ℕ) : ℝ)
  have hR1 : 4 / γ ≤ R := by
    have hN1 : 4 / γ ≤ (N : ℝ) := le_trans (le_max_left _ _) (le_of_lt hN)
    have hNR : (N : ℝ) ≤ R := by
      dsimp [R]
      exact_mod_cast hNatR
    exact le_trans hN1 hNR
  have hR3 : 4 / γ ^ 3 ≤ R := by
    have hN3 : 4 / γ ^ 3 ≤ (N : ℝ) := le_trans (le_max_right _ _) (le_of_lt hN)
    have hNR : (N : ℝ) ≤ R := by
      dsimp [R]
      exact_mod_cast hNatR
    exact le_trans hN3 hNR
  have hRpos : 0 < R := by
    have hr : 0 < r1 - 1 := by omega
    dsimp [R]
    exact_mod_cast hr
  have hfour1 : (4 : ℝ) ≤ γ * R := by
    have h := (div_le_iff₀ hγpos).mp hR1
    nlinarith [h]
  have hfour3 : (4 : ℝ) ≤ γ ^ 3 * R := by
    have h := (div_le_iff₀ hγ3pos).mp hR3
    nlinarith [h]
  refine ⟨2, by omega, ?_⟩
  intro r0 hr0
  obtain ⟨D0, hD0pos, hKahn⟩ := h46 1 (by norm_num) r0 hr0
  let n0 : ℕ := D0 * (r1 - 1)
  have hn0_pos : 1 ≤ n0 := by
    dsimp [n0]
    have hr : 1 ≤ r1 - 1 := by omega
    calc
      1 = 1 * 1 := by norm_num
      _ ≤ D0 * (r1 - 1) := Nat.mul_le_mul hD0pos hr
  refine ⟨n0, hn0_pos, ?_⟩
  intro n hn V instF instD hcardV H hH hsize
  have hcardPos : 0 < Fintype.card V := by omega
  let D : ℕ := n / (r1 - 1)
  have hdivpos : 0 < r1 - 1 := by omega
  have hD0D : D0 ≤ D := by
    apply (Nat.le_div_iff_mul_le hdivpos).2
    dsimp [D]
    simpa [n0] using hn
  have hmax : maxDegree H ≤ D := by
    have hmax' := maxDegree_le_div H hH r1 hr1_large (fun e he => (hsize e he).1)
    rw [hcardV] at hmax'
    simpa [D] using hmax'
  let C : Finset ℕ := Finset.range (2 * D)
  let forbid : {e // e ∈ H} → Finset ℕ := fun _ => ∅
  have hCcard : (1 + (1 : ℝ)) * (D : ℝ) ≤ (C.card : ℝ) := by
    norm_num [C]
  have hforbidSubset : ∀ e, forbid e ⊆ C := by
    intro e
    simp [forbid]
  have hforbidCard : ∀ e, ((forbid e).card : ℝ) ≤ (1 : ℝ) * (D : ℝ) / 2 := by
    intro e
    simp [forbid]
    positivity
  obtain ⟨ψNat, hψmem, _hψavoid, hψproper⟩ :=
    hKahn D hD0D H hH (fun e he => (hsize e he).2) hmax C hCcard
      forbid hforbidSubset hforbidCard
  let ψ : {e // e ∈ H} → Fin (2 * D) := fun e =>
    ⟨ψNat e, by simpa [C] using hψmem e⟩
  have hψproperFin : IsProperColouring H ψ := by
    intro e f hef hinter heq
    apply hψproper e f hef hinter
    exact congrArg Fin.val heq
  have hχ : chromaticIndex H ≤ 2 * D := by
    unfold chromaticIndex
    apply Nat.sInf_le
    exact ⟨ψ, hψproperFin⟩
  obtain ⟨_hmatchings, ⟨m, hm, φ, hφproper, hφbounded⟩⟩ :=
    h68 γ hγpos hcardPos H hH (r1 - 1) (by omega) (by
      intro e he
      have hs := (hsize e he).1
      omega)
  have hm' : (m : ℝ) ≤ (chromaticIndex H : ℝ) +
      2 * (n : ℝ) / (γ ^ 2 * R) := by
    simpa [hcardV, R] using hm
  have hχR : (chromaticIndex H : ℝ) ≤ 2 * (D : ℝ) := by
    calc
      (chromaticIndex H : ℝ) ≤ ((2 * D : ℕ) : ℝ) := by exact_mod_cast hχ
      _ = 2 * (D : ℝ) := by norm_num [Nat.cast_mul]
  have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
  have hn_div : (n : ℝ) / R ≤ γ * (n : ℝ) / 4 := by
    apply (div_le_iff₀ hRpos).2
    have hmul := mul_le_mul_of_nonneg_right hfour1 hn_nonneg
    nlinarith [hmul]
  have hDmulNat : D * (r1 - 1) ≤ n := by
    dsimp [D]
    exact Nat.div_mul_le_self n (r1 - 1)
  have hDreal : (D : ℝ) ≤ (n : ℝ) / R := by
    apply (le_div_iff₀ hRpos).2
    have hcast : (D : ℝ) * R ≤ (n : ℝ) := by
      dsimp [R]
      exact_mod_cast hDmulNat
    nlinarith [hcast]
  have hDbound' : 2 * (D : ℝ) ≤ γ * (n : ℝ) / 2 := by
    calc
      2 * (D : ℝ) ≤ 2 * ((n : ℝ) / R) :=
        mul_le_mul_of_nonneg_left hDreal (by norm_num)
      _ ≤ γ * (n : ℝ) / 2 := by
        calc
          2 * ((n : ℝ) / R) ≤ 2 * (γ * (n : ℝ) / 4) := by
            exact mul_le_mul_of_nonneg_left hn_div (by norm_num : (0 : ℝ) ≤ 2)
          _ = γ * (n : ℝ) / 2 := by ring
  have hmul3 := mul_le_mul_of_nonneg_right hfour3 hn_nonneg
  have h4n : (2 * (n : ℝ)) * 2 ≤ (γ ^ 3 * R) * (n : ℝ) := by
    calc
      (2 * (n : ℝ)) * 2 = 4 * (n : ℝ) := by ring
      _ ≤ (γ ^ 3 * R) * (n : ℝ) := hmul3
  have hhalf : 2 * (n : ℝ) ≤ ((γ ^ 3 * R) * (n : ℝ)) / 2 :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 h4n
  have hover : 2 * (n : ℝ) / (γ ^ 2 * R) ≤ γ * (n : ℝ) / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < γ ^ 2 * R)).2
    calc
      2 * (n : ℝ) ≤ ((γ ^ 3 * R) * (n : ℝ)) / 2 := hhalf
      _ = (γ * (n : ℝ) / 2) * (γ ^ 2 * R) := by ring
  have hbound : (m : ℝ) ≤ γ * (n : ℝ) := by
    calc
      (m : ℝ) ≤ (chromaticIndex H : ℝ) + 2 * (n : ℝ) / (γ ^ 2 * R) := hm'
      _ ≤ 2 * (D : ℝ) + γ * (n : ℝ) / 2 := add_le_add hχR hover
      _ ≤ γ * (n : ℝ) := by linarith [hDbound']
  refine ⟨m, hbound, φ, hφproper, ?_⟩
  simpa [hcardV] using hφbounded
