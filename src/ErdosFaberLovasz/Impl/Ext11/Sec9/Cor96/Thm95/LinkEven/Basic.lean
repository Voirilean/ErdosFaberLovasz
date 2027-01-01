import Mathlib
import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Basic path and vertex-disjoint 2-edge-colouring helpers
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework

lemma nbrs_card_eq_finsetDeg {V : Type} [Fintype V] [DecidableEq V]
    {G : Finset (Finset V)} (hG2 : ∀ e ∈ G, e.card = 2) (v : V) :
    (nbrs G v).card = finsetDeg G v := by
  unfold nbrs finsetDeg
  refine Finset.card_bij (fun u _ => ({v, u} : Finset V)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu.2, by simp⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    have hmem : u₁ ∈ ({v, u₂} : Finset V) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left hu₁.1
  · intro e he
    simp only [Finset.mem_filter] at he
    rcases Finset.card_eq_two.mp (hG2 e he.1) with ⟨x, y, hxy, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he.2 with rfl | rfl
    · refine ⟨y, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxy.symm, he.1⟩
    · refine ⟨x, ?_, Finset.pair_comm v x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxy, by simpa [Finset.pair_comm] using he.1⟩

lemma finsetDeg_union_of_vertexDisjoint {V : Type} [DecidableEq V]
    {E₁ E₂ : Finset (Finset V)}
    (hdisj : ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₂, Disjoint e₁ e₂) (v : V) :
    finsetDeg (E₁ ∪ E₂) v = finsetDeg E₁ v + finsetDeg E₂ v := by
  unfold finsetDeg
  rw [Finset.filter_union]
  refine Finset.card_union_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have he₁' := Finset.mem_filter.mp he₁
  have he₂' := Finset.mem_filter.mp he₂
  exact Finset.disjoint_left.mp (hdisj e he₁'.1 e he₂'.1) he₁'.2 he₂'.2

lemma hasProperEdgeColoring_union_vertexDisjoint {V : Type} [DecidableEq V]
    {E₁ E₂ : Finset (Finset V)} {k : ℕ}
    (hdisj : ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₂, Disjoint e₁ e₂)
    (h1 : HasProperEdgeColoring E₁ k) (h2 : HasProperEdgeColoring E₂ k) :
    HasProperEdgeColoring (E₁ ∪ E₂) k := by
  rcases h1 with ⟨c₁, hc₁⟩
  rcases h2 with ⟨c₂, hc₂⟩
  refine ⟨fun e =>
    if h : e.1 ∈ E₁ then c₁ ⟨e.1, h⟩
    else c₂ ⟨e.1, (Finset.mem_union.mp e.2).resolve_left h⟩, ?_⟩
  intro e f hef hinter
  by_cases he : e.1 ∈ E₁ <;> by_cases hf : f.1 ∈ E₁
  · simp only [he, hf, ↓reduceDIte]
    exact hc₁ ⟨e.1, he⟩ ⟨f.1, hf⟩ (by intro h; injection h with h1; exact hef (Subtype.ext h1)) hinter
  · exfalso
    have hf2 : f.1 ∈ E₂ := (Finset.mem_union.mp f.2).resolve_left hf
    rcases Finset.nonempty_iff_ne_empty.mpr hinter with ⟨v, hv⟩
    exact Finset.disjoint_left.mp (hdisj e.1 he f.1 hf2)
      (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
  · exfalso
    have he2 : e.1 ∈ E₂ := (Finset.mem_union.mp e.2).resolve_left he
    rcases Finset.nonempty_iff_ne_empty.mpr hinter with ⟨v, hv⟩
    exact Finset.disjoint_left.mp (hdisj f.1 hf e.1 he2)
      (Finset.mem_inter.mp hv).2 (Finset.mem_inter.mp hv).1
  · simp only [he, hf, ↓reduceDIte]
    have he2 : e.1 ∈ E₂ := (Finset.mem_union.mp e.2).resolve_left he
    have hf2 : f.1 ∈ E₂ := (Finset.mem_union.mp f.2).resolve_left hf
    exact hc₂ ⟨e.1, he2⟩ ⟨f.1, hf2⟩ (by intro h; injection h with h1; exact hef (Subtype.ext h1)) hinter

/-- Undirected edge set of a path `g 0 - g 1 - ... - g m`. -/
def pathEdges {V : Type} [DecidableEq V] {m : ℕ} (g : Fin (m + 1) → V) : Finset (Finset V) :=
  (Finset.univ : Finset (Fin m)).image (fun i => ({g i.castSucc, g i.succ} : Finset V))

private lemma path_pair_inj {V : Type} [DecidableEq V] {m : ℕ}
    {g : Fin (m + 1) → V} (hg : Function.Injective g)
    {i j : Fin m} (heq : ({g i.castSucc, g i.succ} : Finset V) = {g j.castSucc, g j.succ}) :
    i = j := by
  have h1 : g i.castSucc ∈ ({g j.castSucc, g j.succ} : Finset V) := heq ▸ by simp
  have h2 : g i.succ ∈ ({g j.castSucc, g j.succ} : Finset V) := heq ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have := hg h1; exact Fin.ext (by simpa using congrArg Fin.val this)
  · have ha := congrArg Fin.val (hg h1); have hb := congrArg Fin.val (hg h2); simp at ha hb; omega
  · have ha := congrArg Fin.val (hg h1); have hb := congrArg Fin.val (hg h2); simp at ha hb; omega
  · have := hg h2; exact Fin.ext (by simpa using congrArg Fin.val this)

lemma pathEdges_subset {V : Type} [DecidableEq V] {m : ℕ}
    {G : Finset (Finset V)} {g : Fin (m + 1) → V}
    (hG : ∀ i : Fin m, ({g i.castSucc, g i.succ} : Finset V) ∈ G) :
    pathEdges g ⊆ G := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
  exact hG i

lemma pathEdges_two_coloring {V : Type} [DecidableEq V] {m : ℕ}
    {g : Fin (m + 1) → V} (hg : Function.Injective g) :
    HasProperEdgeColoring (pathEdges g) 2 := by
  classical
  have hidx : ∀ e : {x // x ∈ pathEdges g},
      ∃ i : Fin m, ({g i.castSucc, g i.succ} : Finset V) = e.1 := fun e => by
    rcases Finset.mem_image.mp e.2 with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  let idx : {x // x ∈ pathEdges g} → Fin m := fun e => Classical.choose (hidx e)
  have hidx_eq : ∀ e, ({g (idx e).castSucc, g (idx e).succ} : Finset V) = e.1 :=
    fun e => Classical.choose_spec (hidx e)
  refine ⟨fun e => ⟨(idx e).val % 2, Nat.mod_lt _ (by omega)⟩, ?_⟩
  intro e f hef hinter heq
  have hne : idx e ≠ idx f := fun h => hef (Subtype.ext (by rw [← hidx_eq e, ← hidx_eq f, h]))
  rcases Finset.nonempty_iff_ne_empty.mpr hinter with ⟨v, hv⟩
  rw [Finset.mem_inter, ← hidx_eq e, ← hidx_eq f] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  have hmod : (idx e).val % 2 = (idx f).val % 2 := congrArg Fin.val heq
  rcases hv.1 with rfl | rfl <;> rcases hv.2 with h2 | h2
  · exact hne (Fin.ext (by have := congrArg Fin.val (hg h2); simpa using this))
  · have := congrArg Fin.val (hg h2); simp at this; omega
  · have := congrArg Fin.val (hg h2); simp at this; omega
  · exact hne (Fin.ext (by have := congrArg Fin.val (hg h2); simpa using this))

lemma pathEdges_deg {V : Type} [DecidableEq V] {m : ℕ} (hm : 1 ≤ m)
    {g : Fin (m + 1) → V} (hg : Function.Injective g) (v : V) :
    finsetDeg (pathEdges g) v =
      if ∃ j : Fin (m + 1), g j = v then
        if v = g 0 ∨ v = g (Fin.last m) then 1 else 2
      else 0 := by
  classical
  unfold finsetDeg pathEdges
  have hbij : ((Finset.univ.image (fun i : Fin m => ({g i.castSucc, g i.succ} : Finset V))).filter
      (fun e => v ∈ e)).card =
      (Finset.univ.filter (fun i : Fin m => v = g i.castSucc ∨ v = g i.succ)).card := by
    refine Finset.card_bij (fun e he => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp he).1))
      ?_ ?_ ?_
    · intro e he
      have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp he).1)
      have hv := (Finset.mem_filter.mp he).2
      rw [← hspec.2] at hv
      simpa [Finset.mem_insert, Finset.mem_singleton] using hv
    · intro e₁ he₁ e₂ he₂ hcho
      dsimp only at hcho
      have hs1 := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp he₁).1)
      have hs2 := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp he₂).1)
      rw [← hs1.2, ← hs2.2, hcho]
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨({g i.castSucc, g i.succ} : Finset V), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
        simpa [Finset.mem_insert, Finset.mem_singleton] using hi
      · dsimp only
        have hmem : ({g i.castSucc, g i.succ} : Finset V) ∈
            (Finset.univ : Finset (Fin m)).image (fun k => ({g k.castSucc, g k.succ} : Finset V)) :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        have hs := Classical.choose_spec (Finset.mem_image.mp hmem)
        exact path_pair_inj hg hs.2
  rw [hbij]
  by_cases hv : ∃ j : Fin (m + 1), g j = v
  · simp only [hv, ↓reduceIte]
    rcases hv with ⟨j, rfl⟩
    by_cases hj0 : j = 0
    · subst hj0; simp only [true_or, ↓reduceIte]
      have hset : Finset.univ.filter (fun i : Fin m => g 0 = g i.castSucc ∨ g 0 = g i.succ) =
          {⟨0, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro (h | h)
          · exact Fin.ext (by simpa using (congrArg Fin.val (hg h)).symm)
          · have := congrArg Fin.val (hg h); simp at this
        · rintro rfl; left; rfl
      rw [hset, Finset.card_singleton]
    · by_cases hjm : j = Fin.last m
      · subst hjm; simp only [or_true, ↓reduceIte]
        have hset : Finset.univ.filter (fun i : Fin m =>
            g (Fin.last m) = g i.castSucc ∨ g (Fin.last m) = g i.succ) = {⟨m - 1, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro (h | h)
            · have hi := i.isLt; have := congrArg Fin.val (hg h); simp at this; omega
            · have := congrArg Fin.val (hg h); simp at this; exact Fin.ext (by dsimp; omega)
          · rintro rfl; right; congr 1; exact Fin.ext (by simp; omega)
        rw [hset, Finset.card_singleton]
      · have hnotend : ¬(g j = g 0 ∨ g j = g (Fin.last m)) := by
          rintro (h | h); exact hj0 (hg h); exact hjm (hg h)
        simp only [hnotend, ↓reduceIte]
        have hjpos : 0 < j.val := by have : j.val ≠ 0 := fun h => hj0 (Fin.ext h); omega
        have hjlt : j.val < m := by have : j.val ≠ m := fun h => hjm (Fin.ext h); omega
        let i₁ : Fin m := ⟨j.val - 1, by omega⟩
        let i₂ : Fin m := ⟨j.val, hjlt⟩
        have hset : Finset.univ.filter (fun i : Fin m => g j = g i.castSucc ∨ g j = g i.succ) =
            {i₁, i₂} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (h | h)
            · right; exact Fin.ext (by have := congrArg Fin.val (hg h); simpa [i₂] using this.symm)
            · left; exact Fin.ext (by have := congrArg Fin.val (hg h); simp at this; dsimp [i₁]; omega)
          · rintro (rfl | rfl)
            · right; congr 1; exact Fin.ext (by simp [i₁]; omega)
            · left; rfl
        have hne12 : i₁ ≠ i₂ := by
          intro h; have hval := congrArg Fin.val h; dsimp [i₁, i₂] at hval; omega
        rw [hset, Finset.card_pair hne12]
  · simp only [hv, ↓reduceIte]
    apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro i _ h
    rcases h with rfl | rfl
    · exact hv ⟨i.castSucc, rfl⟩
    · exact hv ⟨i.succ, rfl⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven
