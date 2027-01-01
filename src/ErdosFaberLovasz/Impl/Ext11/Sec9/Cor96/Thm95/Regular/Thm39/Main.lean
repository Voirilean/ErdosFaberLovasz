import Mathlib
import ErdosFaberLovasz.Specs.Thm39Aux
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.OrientAssembly

/-!
# Theorem 3.9 (Kühn–Osthus): Hamilton decomposition of even-regular robust expanders

`ErdosFaberLovasz.Specs.Thm39Aux.Thm39Statement` is Theorem 1.2 of Kühn–Osthus,
*Hamilton decompositions of regular expanders: applications* (`arXiv:1203.0659`).
Following Section 3.1 of that paper we derive it from

* `Dir.Main.directed_ko` (`DirectedKOStatement`, Theorem 1.1 of Kühn–Osthus), and
* `OrientAssembly.orientation_lemma_exists` (Lemma 3.6 of Kühn–Osthus in its
  existential-`ν'` form, assembled from `Orient.L31`, `L32`, `L33`, `L34`, `EUL`).
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Thm39Aux
open ErdosFaberLovasz.Specs.Thm39Orientation

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The undirected edge underlying an arc. -/
def undir (a : V × V) : Finset V := {a.1, a.2}

private lemma undir_injective {G : Finset (Finset V)} {D : Finset (V × V)}
    (hori : IsOrientation G D) :
    ∀ a ∈ D, ∀ b ∈ D, undir a = undir b → a = b := by
  obtain ⟨hsub, huniq⟩ := hori
  intro a ha b hb hab
  have ha1 : a.1 ≠ a.2 := (hsub a ha).1
  have haG : {a.1, a.2} ∈ G := (hsub a ha).2
  have hab' : ({a.1, a.2} : Finset V) = {b.1, b.2} := hab
  have hmem1 : a.1 ∈ ({b.1, b.2} : Finset V) := by rw [← hab']; simp
  have hmem2 : a.2 ∈ ({b.1, b.2} : Finset V) := by rw [← hab']; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
  rcases hmem1 with h1 | h1
  · rcases hmem2 with h2 | h2
    · exact absurd (h1.trans h2.symm) ha1
    · exact Prod.ext_iff.mpr ⟨h1, h2⟩
  · rcases hmem2 with h2 | h2
    · exfalso
      have hb' : b = (a.2, a.1) := Prod.ext_iff.mpr ⟨h2.symm, h1.symm⟩
      have hbD : (a.2, a.1) ∈ D := by rw [← hb']; exact hb
      exact (huniq a.1 a.2 haG ha1).2 ⟨ha, hbD⟩
    · exact absurd (h1.trans h2.symm) ha1

/-- A directed Hamilton decomposition of an orientation of `G` yields an undirected
Hamilton decomposition of `G`. -/
private lemma undirected_decomposition {G : Finset (Finset V)} (hG : ∀ e ∈ G, e.card = 2)
    {D : Finset (V × V)} (hori : IsOrientation G D)
    {k : ℕ} (hdec : HasDirHamiltonDecomposition D k) :
    HasHamiltonDecomposition G (2 * k) := by
  obtain ⟨C, hC, hDj, hcov⟩ := hdec
  have hinj := undir_injective (V := V) hori
  obtain ⟨hsub, huniq⟩ := hori
  have h2k : (2 * k) / 2 = k := Nat.mul_div_cancel_left _ (by norm_num)
  unfold HasHamiltonDecomposition
  rw [h2k]
  refine ⟨fun i => (C i).image undir, ?_, ?_, ?_⟩
  · intro i
    show IsHamiltonCycle G ((C i).image undir)
    obtain ⟨hn3, hCiD, f, hf⟩ := hC i
    refine ⟨hn3, ?_, f, ?_⟩
    · intro e he
      obtain ⟨a, haC, rfl⟩ := Finset.mem_image.mp he
      exact (hsub a (hCiD haC)).2
    · show (C i).image undir = Finset.univ.image (cycleEdge (by omega : 0 < Fintype.card V) f)
      rw [hf, Finset.image_image]
      refine Finset.image_congr (fun i _ => ?_)
      simp only [Function.comp_apply, undir, dirCycleEdge, cycleEdge]
  · intro i j hij
    show Disjoint ((C i).image undir) ((C j).image undir)
    obtain ⟨_, hCiD, _, _⟩ := hC i
    obtain ⟨_, hCjD, _, _⟩ := hC j
    rw [Finset.disjoint_right]
    intro e he
    obtain ⟨b, hbC, rfl⟩ := Finset.mem_image.mp he
    intro he2
    obtain ⟨a, haC, hgb⟩ := Finset.mem_image.mp he2
    have hab : a = b := hinj a (hCiD haC) b (hCjD hbC) hgb
    exact (Finset.disjoint_left.mp (hDj i j hij)) haC (hab ▸ hbC)
  · show Finset.univ.biUnion (fun i => (C i).image undir) = G
    apply Finset.Subset.antisymm
    · intro e he
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      obtain ⟨a, haC, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨_, hCiD, _, _⟩ := hC i
      exact (hsub a (hCiD haC)).2
    · intro e he
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hG e he)
      obtain ⟨hd, _⟩ := huniq u v he huv
      have hkey : ∀ a : V × V, a ∈ D → undir a = {u, v} →
          {u, v} ∈ Finset.univ.biUnion (fun i => (C i).image undir) := by
        intro a haD haUV
        have haC : a ∈ Finset.univ.biUnion C := by rw [hcov]; exact haD
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp haC
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨a, hi, haUV⟩⟩
      rcases hd with hda | hdb
      · exact hkey (u, v) hda rfl
      · exact hkey (v, u) hdb (by rw [undir]; exact Finset.pair_comm v u)

/-- **Theorem 3.9** (Kühn–Osthus, `arXiv:1203.0659`, Theorem 1.2): every sufficiently
large even-regular robust expander of linear degree has a Hamilton decomposition. -/
theorem thm_3_9 : Thm39Statement := by
  intro α hα0 hα1
  obtain ⟨τA, hτA0, hτA1, hA⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Main.directed_ko
      (α / 2) (by positivity) (by linarith)
  obtain ⟨τ, hτ0, hτle, hτ1, hB⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.OrientAssembly.orientation_lemma_exists
      α hα0 hα1 τA hτA0 hτA1
  refine ⟨τ, hτ0, hτ1, ?_⟩
  intro ν hν0 hνle
  obtain ⟨ν', hν'0, hν'le, n0B, hn0B3, hBn⟩ := hB ν hν0 hνle
  obtain ⟨n0A, hn0A3, hAn⟩ := hA ν' hν'0 (by linarith)
  refine ⟨max n0A n0B, by omega, ?_⟩
  intro n hn V instF instD hnV G hG hrob r hrEven hrα hdeg
  obtain ⟨D, hori, hreg, hout⟩ :=
    @hBn n (by omega) V instF instD hnV G hG r hrEven hrα hdeg hrob
  have hloop : IsLooplessDigraph D := fun a ha => (hori.1 a ha).1
  have hnnonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := by positivity
  have houtA : IsRobustOutExpander ν' τA D := by
    obtain ⟨hν'le', hτlt, houtS⟩ := hout
    refine ⟨by linarith, hτA1, ?_⟩
    intro S hS1 hS2
    exact houtS S (by nlinarith [mul_le_mul_of_nonneg_right hτle hnnonneg])
      (by nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 - τA ≤ 1 - τ) hnnonneg])
  have hr2 : (2 : ℕ) * (r / 2) = r := Nat.mul_div_cancel' (even_iff_two_dvd.mp hrEven)
  have hcast : (r : ℝ) = 2 * ((r / 2 : ℕ) : ℝ) := by exact_mod_cast hr2.symm
  have halpha : (α / 2) * (n : ℝ) ≤ ((r / 2 : ℕ) : ℝ) := by
    have h1 : α * (n : ℝ) ≤ (2 : ℝ) * ((r / 2 : ℕ) : ℝ) := by
      rw [← hcast]; exact hrα
    nlinarith
  obtain ⟨C, hC, hDj, hcov⟩ :=
    @hAn n (by omega) V instF instD hnV D hloop houtA (r / 2) halpha hreg
  have hfinal := undirected_decomposition (V := V) hG hori ⟨C, hC, hDj, hcov⟩
  rwa [hr2] at hfinal

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Main
