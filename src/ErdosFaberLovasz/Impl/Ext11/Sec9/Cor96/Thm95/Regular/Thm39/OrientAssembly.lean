import Mathlib
import ErdosFaberLovasz.Specs.Thm39Aux
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39OrientAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L31.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L32.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L33.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L34.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.EUL.Main

/-!
# Existential-`ν'` Orientation Lemma (Kühn–Osthus Lemma 3.6)

Assembles Lemmas 3.1, 3.2, 3.3, 3.4 and even-graph orientation from the completed
`Orient.*` sub-modules into the existential-`ν'` form of Kühn–Osthus Lemma 3.6:
given `α, τ₀ ∈ (0, 1)`, there is `τ ∈ (0, τ₀]` such that for every `0 < ν ≤ τ`
there exists `0 < ν' ≤ ν` and `n₀` so that every sufficiently large even-regular
robust `(ν, τ)`-expander of degree `r ≥ α n` has an `r / 2`-regular orientation
which is a robust `(ν', τ)`-outexpander.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.OrientAssembly

open scoped BigOperators
open ErdosFaberLovasz.Specs.Ext11Framework
open ErdosFaberLovasz.Specs.Thm39Aux
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39OrientAux

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma arcEdge_injOn {G : Finset (Finset V)} {D : Finset (V × V)}
    (hori : IsOrientation G D) :
    ∀ a ∈ D, ∀ b ∈ D, arcEdge a = arcEdge b → a = b := by
  obtain ⟨hsub, huniq⟩ := hori
  intro a ha b hb hab
  have ha1 : a.1 ≠ a.2 := (hsub a ha).1
  have haG : {a.1, a.2} ∈ G := (hsub a ha).2
  have hab' : ({a.1, a.2} : Finset V) = {b.1, b.2} := hab
  have hm1 : a.1 ∈ ({b.1, b.2} : Finset V) := by rw [← hab']; simp
  have hm2 : a.2 ∈ ({b.1, b.2} : Finset V) := by rw [← hab']; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  rcases hm1 with h1 | h1
  · rcases hm2 with h2 | h2
    · exact absurd (h1.trans h2.symm) ha1
    · exact Prod.ext h1 h2
  · rcases hm2 with h2 | h2
    · exfalso
      have hb' : b = (a.2, a.1) := Prod.ext h2.symm h1.symm
      exact (huniq a.1 a.2 haG ha1).2 ⟨ha, hb' ▸ hb⟩
    · exact absurd (h1.trans h2.symm) ha1

private lemma finsetDeg_eq_dOut_add_dIn {G : Finset (Finset V)} {D : Finset (V × V)}
    (hG2 : ∀ e ∈ G, e.card = 2) (hori : IsOrientation G D) (v : V) :
    finsetDeg G v = dOut D v + dIn D v := by
  let outA := D.filter (fun a => a.1 = v)
  let inA := D.filter (fun a => a.2 = v)
  have hdisj : Disjoint outA inA := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [outA, inA, Finset.mem_filter] at ha1 ha2
    exact (hori.1 a ha1.1).1 (ha1.2.trans ha2.2.symm)
  have himg : (outA ∪ inA).image arcEdge = G.filter (fun e => v ∈ e) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_union, outA, inA, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨haD, rfl⟩ | ⟨haD, rfl⟩, rfl⟩
      · exact ⟨(hori.1 a haD).2, by simp [arcEdge]⟩
      · exact ⟨(hori.1 a haD).2, by simp [arcEdge]⟩
    · rintro ⟨heG, hve⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hG2 e heG)
      have hvxy : v = x ∨ v = y := by simpa using hve
      obtain ⟨hdir, _⟩ := hori.2 x y heG hxy
      rcases hdir with hxyD | hyxD
      · refine ⟨(x, y), ?_, rfl⟩
        rcases hvxy with rfl | rfl
        · exact Or.inl ⟨hxyD, rfl⟩
        · exact Or.inr ⟨hxyD, rfl⟩
      · refine ⟨(y, x), ?_, by simp [arcEdge, Finset.pair_comm]⟩
        rcases hvxy with rfl | rfl
        · exact Or.inr ⟨hyxD, rfl⟩
        · exact Or.inl ⟨hyxD, rfl⟩
  have hcard : ((outA ∪ inA).image arcEdge).card = (outA ∪ inA).card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have haD : a ∈ D := by
      rcases Finset.mem_union.mp ha with h | h <;> exact (Finset.mem_filter.mp h).1
    have hbD : b ∈ D := by
      rcases Finset.mem_union.mp hb with h | h <;> exact (Finset.mem_filter.mp h).1
    exact arcEdge_injOn hori a haD b hbD hab
  calc
    finsetDeg G v = (G.filter (fun e => v ∈ e)).card := rfl
    _ = ((outA ∪ inA).image arcEdge).card := by rw [himg]
    _ = (outA ∪ inA).card := hcard
    _ = outA.card + inA.card := Finset.card_union_of_disjoint hdisj
    _ = dOut D v + dIn D v := rfl

private lemma isOrientation_arcEdges_of_subset {G : Finset (Finset V)}
    {D0 D1 : Finset (V × V)} (hori0 : IsOrientation G D0) (hsub : D1 ⊆ D0) :
    IsOrientation (arcEdges D1) D1 := by
  refine ⟨fun a ha => ⟨(hori0.1 a (hsub ha)).1, Finset.mem_image_of_mem arcEdge ha⟩, ?_⟩
  intro u v huv hne
  obtain ⟨a, haD1, haeq⟩ := Finset.mem_image.mp huv
  have haG : {u, v} ∈ G := by rw [← haeq]; exact (hori0.1 a (hsub haD1)).2
  have haeq' : ({a.1, a.2} : Finset V) = {u, v} := haeq
  have hu : u ∈ ({a.1, a.2} : Finset V) := by rw [haeq']; simp
  have hv : v ∈ ({a.1, a.2} : Finset V) := by rw [haeq']; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  have hor : (u, v) ∈ D1 ∨ (v, u) ∈ D1 := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl haD1
    · exact Or.inr haD1
    · exact absurd rfl hne
  refine ⟨hor, fun ⟨h1, h2⟩ => (hori0.2 u v haG hne).2 ⟨hsub h1, hsub h2⟩⟩

private lemma isOrientation_union_of_disjoint {G1 G2 : Finset (Finset V)}
    {D1 D2 : Finset (V × V)} (hdisjG : Disjoint G1 G2)
    (hori1 : IsOrientation G1 D1) (hori2 : IsOrientation G2 D2) :
    Disjoint D1 D2 ∧ IsOrientation (G1 ∪ G2) (D1 ∪ D2) := by
  have hdisjD : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    exact Finset.disjoint_left.mp hdisjG (hori1.1 a ha1).2 (hori2.1 a ha2).2
  refine ⟨hdisjD, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with ha1 | ha2
    · exact ⟨(hori1.1 a ha1).1, Finset.mem_union_left G2 (hori1.1 a ha1).2⟩
    · exact ⟨(hori2.1 a ha2).1, Finset.mem_union_right G1 (hori2.1 a ha2).2⟩
  · intro u v huv hne
    rcases Finset.mem_union.mp huv with hG1 | hG2
    · have hno2 : (u, v) ∉ D2 ∧ (v, u) ∉ D2 := by
        refine ⟨fun h => Finset.disjoint_left.mp hdisjG hG1 (hori2.1 _ h).2,
          fun h => Finset.disjoint_left.mp hdisjG hG1 ?_⟩
        simpa [Finset.pair_comm] using (hori2.1 _ h).2
      obtain ⟨hor, hnot⟩ := hori1.2 u v hG1 hne
      refine ⟨hor.imp (Finset.mem_union_left D2) (Finset.mem_union_left D2), ?_⟩
      rintro ⟨h1, h2⟩
      simp only [Finset.mem_union] at h1 h2
      exact hnot ⟨h1.resolve_right hno2.1, h2.resolve_right hno2.2⟩
    · have hno1 : (u, v) ∉ D1 ∧ (v, u) ∉ D1 := by
        refine ⟨fun h => Finset.disjoint_right.mp hdisjG hG2 (hori1.1 _ h).2,
          fun h => Finset.disjoint_right.mp hdisjG hG2 ?_⟩
        simpa [Finset.pair_comm] using (hori1.1 _ h).2
      obtain ⟨hor, hnot⟩ := hori2.2 u v hG2 hne
      refine ⟨hor.imp (Finset.mem_union_right D1) (Finset.mem_union_right D1), ?_⟩
      rintro ⟨h1, h2⟩
      simp only [Finset.mem_union] at h1 h2
      exact hnot ⟨h1.resolve_left hno1.1, h2.resolve_left hno1.2⟩

private lemma dOut_union_of_disjoint {D1 D2 : Finset (V × V)}
    (hdisj : Disjoint D1 D2) (v : V) :
    dOut (D1 ∪ D2) v = dOut D1 v + dOut D2 v := by
  unfold dOut
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hdisj

private lemma dIn_union_of_disjoint {D1 D2 : Finset (V × V)}
    (hdisj : Disjoint D1 D2) (v : V) :
    dIn (D1 ∪ D2) v = dIn D1 v + dIn D2 v := by
  unfold dIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hdisj

private lemma isRobustOutExpander_mono {ν τ : ℝ} {D1 D : Finset (V × V)}
    (hsub : D1 ⊆ D) (hrob : IsRobustOutExpander ν τ D1) :
    IsRobustOutExpander ν τ D := by
  obtain ⟨hντ, hτ1, hS⟩ := hrob
  refine ⟨hντ, hτ1, fun S hS1 hS2 => ?_⟩
  have hsubR : robustOutNbrs ν D1 S ⊆ robustOutNbrs ν D S := by
    intro x hx
    simp only [robustOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hin : inNbrs D1 x ⊆ inNbrs D x := by
      intro u hu
      simp only [inNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hsub hu
    have hcard : ((inNbrs D1 x ∩ S).card : ℝ) ≤ ((inNbrs D x ∩ S).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right hin)
    linarith
  have hcardR : ((robustOutNbrs ν D1 S).card : ℝ) ≤ ((robustOutNbrs ν D S).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubR
  linarith [hS S hS1 hS2]

end Helpers

/-- **Kühn–Osthus Lemma 3.6 (existential-`ν'` form)**: every sufficiently large
even-regular robust `(ν, τ)`-expander of linear degree admits an `r / 2`-regular
orientation which is a robust `(ν', τ)`-outexpander for some `0 < ν' ≤ ν`. -/
theorem orientation_lemma_exists :
    ∀ α : ℝ, 0 < α → α < 1 →
    ∀ τ0 : ℝ, 0 < τ0 → τ0 < 1 →
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ τ0 ∧ τ < 1 ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ τ →
    ∃ ν' : ℝ, 0 < ν' ∧ ν' ≤ ν ∧
    ∃ n0 : ℕ, 3 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
    ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) →
    ∀ r : ℕ, Even r → α * (n : ℝ) ≤ (r : ℝ) →
      (∀ v : V, finsetDeg G v = r) →
      IsRobustExpander ν τ G →
    ∃ D : Finset (V × V), IsOrientation G D ∧ IsDigraphRegular D (r / 2) ∧
      IsRobustOutExpander ν' τ D := by
  intro α hα0 hα1 τ0 hτ0 hτ01
  let τ : ℝ := min τ0 (α / 16)
  have hτ_pos : 0 < τ := lt_min hτ0 (by linarith)
  have hτ_le0 : τ ≤ τ0 := min_le_left _ _
  have hτ_leα : τ ≤ α / 16 := min_le_right _ _
  have hτ_lt1 : τ < 1 := lt_of_le_of_lt hτ_le0 hτ01
  refine ⟨τ, hτ_pos, hτ_le0, hτ_lt1, ?_⟩
  intro ν hν0 hντ
  let ν1 : ℝ := ν / 4
  let α1 : ℝ := α / 4
  let ξ : ℝ := 3 * ν1 ^ 2 / 64
  let ν' : ℝ := ξ ^ 2 * ν1 / 1000
  have hν1_pos : 0 < ν1 := by positivity
  have hν1_leτ : ν1 ≤ τ := by dsimp [ν1]; linarith
  have hν1_lt1 : ν1 < 1 := lt_of_le_of_lt hν1_leτ hτ_lt1
  have hξ_pos : 0 < ξ := by positivity
  have hξ_lt1 : ξ < 1 := by dsimp [ξ]; nlinarith
  have hν'_pos : 0 < ν' := by positivity
  have hν'_leν : ν' ≤ ν := by
    have hξ2 : ξ ^ 2 ≤ 1 := by nlinarith
    dsimp [ν', ν1] at *
    nlinarith
  have h31 :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L31.Main.lemma31
      α τ ν (1 / 2) hα0 hα1 hτ_pos hτ_lt1 hν0 hντ (by norm_num) (by norm_num)
  have h34_stmt : Lemma34Statement :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L34.Main.lemma34
      ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L32.Main.lemma32
      ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.L33.Main.lemma33
  have h34 := h34_stmt α1 τ ν1 ξ ν'
    (by dsimp [α1]; linarith) (by dsimp [α1]; linarith)
    hτ_pos hτ_lt1 hν1_pos hν1_leτ
    (by dsimp [α1]; linarith)
    hξ_pos le_rfl hν'_pos le_rfl
  obtain ⟨n1, hn1_3, hn1⟩ := h31
  obtain ⟨n2, hn2_3, hn2⟩ := h34
  refine ⟨ν', hν'_pos, hν'_leν, max n1 n2, by omega, ?_⟩
  intro n hn V instF instD hnV G hG2 r hrEven hrα hdeg hrob
  have hdeg_ge : ∀ v : V, α * (n : ℝ) ≤ (finsetDeg G v : ℝ) := fun v => by
    rw [hdeg v]; exact hrα
  obtain ⟨D0, hori0, hrob0, hdOut0, hdIn0⟩ :=
    @hn1 n (by omega) V instF instD hnV G hG2 hrob hdeg_ge
  have hloop0 : IsLooplessDigraph D0 := fun a ha => (hori0.1 a ha).1
  have hsemi0 : ∀ v : V, α1 * (n : ℝ) ≤ (dOut D0 v : ℝ) ∧ α1 * (n : ℝ) ≤ (dIn D0 v : ℝ) := by
    intro v
    have h1 := (abs_le.mp (hdOut0 v)).1
    have h2 := (abs_le.mp (hdIn0 v)).1
    rw [hdeg v] at h1 h2
    dsimp [α1]
    constructor <;> linarith
  obtain ⟨D1, hD1sub, ⟨s, hreg1, _, _⟩, hrob1⟩ :=
    @hn2 n (by omega) V instF instD hnV D0 hloop0 hrob0 hsemi0
  let G1 : Finset (Finset V) := arcEdges D1
  let H : Finset (Finset V) := G \ G1
  have hG1sub : G1 ⊆ G := by
    intro e he
    obtain ⟨a, ha1, rfl⟩ := Finset.mem_image.mp he
    exact (hori0.1 a (hD1sub ha1)).2
  have hG1_2 : ∀ e ∈ G1, e.card = 2 := fun e he => hG2 e (hG1sub he)
  have hH_2 : ∀ e ∈ H, e.card = 2 := fun e he => hG2 e (Finset.mem_sdiff.mp he).1
  have hdisjG : Disjoint G1 H := Finset.disjoint_sdiff
  have hunionG : G1 ∪ H = G := Finset.union_sdiff_of_subset hG1sub
  have hori1 : IsOrientation G1 D1 := isOrientation_arcEdges_of_subset hori0 hD1sub
  have hdegG1 : ∀ v : V, finsetDeg G1 v = 2 * s := by
    intro v
    rw [finsetDeg_eq_dOut_add_dIn hG1_2 hori1 v, (hreg1 v).1, (hreg1 v).2]
    omega
  have hdegSplit : ∀ v : V, finsetDeg G v = finsetDeg G1 v + finsetDeg H v := by
    intro v
    unfold finsetDeg
    rw [← hunionG, Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter hdisjG
  have hdegH : ∀ v : V, finsetDeg H v = r - 2 * s ∧ 2 * s ≤ r := by
    intro v
    have hsp := hdegSplit v
    rw [hdeg v, hdegG1 v] at hsp
    omega
  have hHeven : ∀ v : V, 2 ∣ finsetDeg H v := by
    intro v
    obtain ⟨k, hk⟩ := hrEven
    have ⟨hH, hle⟩ := hdegH v
    refine ⟨k - s, ?_⟩
    omega
  obtain ⟨D2, hori2, hdeg2⟩ :=
    ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Orient.EUL.Main.even_orientation
      H hH_2 hHeven
  obtain ⟨hdisjD, horiU⟩ := isOrientation_union_of_disjoint hdisjG hori1 hori2
  rw [hunionG] at horiU
  refine ⟨D1 ∪ D2, horiU, ?_, isRobustOutExpander_mono Finset.subset_union_left hrob1⟩
  intro v
  rw [dOut_union_of_disjoint hdisjD v, dIn_union_of_disjoint hdisjD v,
    (hreg1 v).1, (hreg1 v).2, (hdeg2 v).1, (hdeg2 v).2]
  have ⟨hH, hle⟩ := hdegH v
  obtain ⟨k, hk⟩ := hrEven
  rw [hH]
  omega

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.OrientAssembly
