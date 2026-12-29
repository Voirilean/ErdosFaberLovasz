import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirCoverAux
import ErdosFaberLovasz.Specs.Thm39DirKoCoverAux

open Finset
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirCoverAux
open ErdosFaberLovasz.Specs.Thm39DirKoCoverAux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.Step

/-! ### Part 1: Run decomposition of `Fin m` along a Boolean edge predicate -/

private def runStart (stepOk : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if stepOk k then runStart stepOk k else k + 1

private def runEndAux (stepOk : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k => if stepOk k then runEndAux stepOk fuel (k + 1) else k

private def runEnd (stepOk : ℕ → Bool) (m k : ℕ) : ℕ :=
  runEndAux stepOk (m - 1 - k) k

private def isStart (stepOk : ℕ → Bool) (k : ℕ) : Prop :=
  k = 0 ∨ stepOk (k - 1) = false

private instance (stepOk : ℕ → Bool) (k : ℕ) : Decidable (isStart stepOk k) := by
  unfold isStart; infer_instance

private lemma runStart_le (stepOk : ℕ → Bool) : ∀ k, runStart stepOk k ≤ k
  | 0 => le_rfl
  | k + 1 => by
    unfold runStart
    by_cases h : stepOk k = true
    · rw [if_pos h]; exact le_trans (runStart_le stepOk k) (Nat.le_succ k)
    · rw [if_neg h]

private lemma runStart_isStart (stepOk : ℕ → Bool) : ∀ k, isStart stepOk (runStart stepOk k)
  | 0 => Or.inl rfl
  | k + 1 => by
    unfold runStart
    by_cases h : stepOk k = true
    · rw [if_pos h]; exact runStart_isStart stepOk k
    · rw [if_neg h]; right; simpa using h

private lemma runStart_stepOk (stepOk : ℕ → Bool) :
    ∀ k j, runStart stepOk k ≤ j → j < k → stepOk j = true
  | 0, _, _, hlt => by omega
  | k + 1, j, hle, hlt => by
    unfold runStart at hle
    by_cases h : stepOk k = true
    · rw [if_pos h] at hle
      by_cases hj : j = k
      · subst hj; exact h
      · exact runStart_stepOk stepOk k j hle (by omega)
    · rw [if_neg h] at hle; omega

private lemma runEndAux_ge (stepOk : ℕ → Bool) :
    ∀ fuel k, k ≤ runEndAux stepOk fuel k
  | 0, _ => le_rfl
  | fuel + 1, k => by
    unfold runEndAux
    by_cases h : stepOk k = true
    · rw [if_pos h]; exact le_trans (Nat.le_succ k) (runEndAux_ge stepOk fuel (k + 1))
    · rw [if_neg h]

private lemma runEndAux_le_add (stepOk : ℕ → Bool) :
    ∀ fuel k, runEndAux stepOk fuel k ≤ k + fuel
  | 0, _ => by simp [runEndAux]
  | fuel + 1, k => by
    unfold runEndAux
    by_cases h : stepOk k = true
    · rw [if_pos h]; have := runEndAux_le_add stepOk fuel (k + 1); omega
    · rw [if_neg h]; omega

private lemma runEndAux_stepOk (stepOk : ℕ → Bool) :
    ∀ fuel k j, k ≤ j → j < runEndAux stepOk fuel k → stepOk j = true
  | 0, k, j, hle, hlt => by simp [runEndAux] at hlt; omega
  | fuel + 1, k, j, hle, hlt => by
    unfold runEndAux at hlt
    by_cases h : stepOk k = true
    · rw [if_pos h] at hlt
      by_cases hj : j = k
      · subst hj; exact h
      · exact runEndAux_stepOk stepOk fuel (k + 1) j (by omega) hlt
    · rw [if_neg h] at hlt; omega

private lemma runEndAux_false_or_bound (stepOk : ℕ → Bool) :
    ∀ fuel k, stepOk (runEndAux stepOk fuel k) = false ∨ runEndAux stepOk fuel k = k + fuel
  | 0, k => Or.inr (by simp [runEndAux])
  | fuel + 1, k => by
    unfold runEndAux
    by_cases h : stepOk k = true
    · rw [if_pos h]
      rcases runEndAux_false_or_bound stepOk fuel (k + 1) with hf | hb
      · exact Or.inl hf
      · exact Or.inr (by omega)
    · rw [if_neg h]
      exact Or.inl (Bool.eq_false_iff.mpr h)

private lemma runEnd_ge (stepOk : ℕ → Bool) (m k : ℕ) : k ≤ runEnd stepOk m k :=
  runEndAux_ge stepOk _ k

private lemma runEnd_lt (stepOk : ℕ → Bool) {m k : ℕ} (hk : k < m) : runEnd stepOk m k < m := by
  have := runEndAux_le_add stepOk (m - 1 - k) k
  unfold runEnd
  omega

private lemma runEnd_stepOk (stepOk : ℕ → Bool) (m k j : ℕ)
    (hle : k ≤ j) (hlt : j < runEnd stepOk m k) : stepOk j = true :=
  runEndAux_stepOk stepOk (m - 1 - k) k j hle hlt

private lemma runEnd_stop (stepOk : ℕ → Bool) {m : ℕ}
    (hbound : ∀ j, stepOk j = true → j + 1 < m) {k : ℕ} (hk : k < m) :
    stepOk (runEnd stepOk m k) = false := by
  rcases runEndAux_false_or_bound stepOk (m - 1 - k) k with hf | hb
  · exact hf
  · by_contra hne
    have htrue : stepOk (runEnd stepOk m k) = true := by
      cases h : stepOk (runEnd stepOk m k) <;> simp_all
    have hlt := hbound _ htrue
    unfold runEnd at hlt
    omega

private lemma le_runEnd_of_stepOk (stepOk : ℕ → Bool) {m : ℕ}
    (hbound : ∀ j, stepOk j = true → j + 1 < m) {l k : ℕ} (hlk : l ≤ k) (hk : k < m)
    (hall : ∀ j, l ≤ j → j < k → stepOk j = true) : k ≤ runEnd stepOk m l := by
  by_contra hlt
  push_neg at hlt
  have h1 : l ≤ runEnd stepOk m l := runEnd_ge stepOk m l
  have htrue : stepOk (runEnd stepOk m l) = true := hall _ h1 hlt
  have hfalse : stepOk (runEnd stepOk m l) = false := runEnd_stop stepOk hbound (by omega)
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

private lemma runStart_unique (stepOk : ℕ → Bool) {m l₁ l₂ k : ℕ}
    (h1 : isStart stepOk l₁) (h2 : isStart stepOk l₂)
    (h1l : l₁ ≤ k) (h1r : k ≤ runEnd stepOk m l₁)
    (h2l : l₂ ≤ k) (h2r : k ≤ runEnd stepOk m l₂) : l₁ = l₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs : stepOk (l₂ - 1) = true := runEnd_stepOk stepOk m l₁ (l₂ - 1) (by omega) (by omega)
    rcases h2 with rfl | hf
    · omega
    · rw [hs] at hf; exact Bool.noConfusion hf
  · have hs : stepOk (l₁ - 1) = true := runEnd_stepOk stepOk m l₂ (l₁ - 1) (by omega) (by omega)
    rcases h1 with rfl | hf
    · omega
    · rw [hs] at hf; exact Bool.noConfusion hf

/-! ### Part 2: Flattening a cyclic chain of non-empty lists -/

private def IsDChain {V : Type} (D : Finset (V × V)) (L : List V) : Prop :=
  ∀ i : ℕ, ∀ hi : i + 1 < L.length, (L[i]'(by omega), L[i + 1]'hi) ∈ D

private lemma isDChain_append {V : Type} {D : Finset (V × V)} {L₁ L₂ : List V}
    (h1 : L₁ ≠ []) (h2 : L₂ ≠ [])
    (hc1 : IsDChain D L₁) (hc2 : IsDChain D L₂)
    (hbridge : (L₁.getLast h1, L₂.head h2) ∈ D) :
    IsDChain D (L₁ ++ L₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < L₁.length
  · have hlt1 : i < L₁.length := by omega
    rw [List.getElem_append_left hlt1, List.getElem_append_left hlt]
    exact hc1 i hlt
  · by_cases heq : i + 1 = L₁.length
    · have hlt1 : i < L₁.length := by omega
      rw [List.getElem_append_left hlt1, List.getElem_append_right (by omega)]
      have hidx1 : L₁[i]'hlt1 = L₁.getLast h1 := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hidx2 : L₂[i + 1 - L₁.length]'(by omega) = L₂.head h2 := by
        rw [List.head_eq_getElem_zero]; congr 1; omega
      rw [hidx1, hidx2]
      exact hbridge
    · have hge : L₁.length ≤ i := by omega
      rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
      have hsub : i + 1 - L₁.length = (i - L₁.length) + 1 := by omega
      have := hc2 (i - L₁.length) (by omega)
      simpa [hsub] using this

private lemma flatten_chain {V : Type} {D : Finset (V × V)} :
    ∀ (Ls : List (List V)) (hne : Ls ≠ [])
      (hnonempty : ∀ b ∈ Ls, b ≠ [])
      (hchains : ∀ b ∈ Ls, IsDChain D b)
      (hbridges : ∀ i : ℕ, ∀ hi : i + 1 < Ls.length,
        ((Ls[i]'(by omega)).getLast (hnonempty _ (List.getElem_mem _)),
         (Ls[i + 1]'hi).head (hnonempty _ (List.getElem_mem _))) ∈ D),
      ∃ (hfne : Ls.flatten ≠ []),
        Ls.flatten.head hfne = (Ls.head hne).head (hnonempty _ (List.head_mem hne)) ∧
        Ls.flatten.getLast hfne = (Ls.getLast hne).getLast (hnonempty _ (List.getLast_mem hne)) ∧
        IsDChain D Ls.flatten
  | [], hne, _, _, _ => (hne rfl).elim
  | [b], _, hnonempty, hchains, _ => by
    have hb : b ≠ [] := hnonempty b (by simp)
    refine ⟨by simpa using hb, by simp, by simp, by simpa using hchains b (by simp)⟩
  | b :: b' :: rest, _, hnonempty, hchains, hbridges => by
    have hb : b ≠ [] := hnonempty b (by simp)
    have htail_ne : b' :: rest ≠ [] := List.cons_ne_nil _ _
    obtain ⟨hfne_t, hhead_t, hlast_t, hchain_t⟩ :=
      flatten_chain (b' :: rest) htail_ne
        (fun x hx => hnonempty x (List.mem_cons_of_mem b hx))
        (fun x hx => hchains x (List.mem_cons_of_mem b hx))
        (fun i hi => by
          have := hbridges (i + 1) (by simpa using hi)
          simpa using this)
    have hbridge0 : (b.getLast hb, (b' :: rest).flatten.head hfne_t) ∈ D := by
      rw [hhead_t]
      simpa using hbridges 0 (by simp)
    have hne_all : (b ++ (b' :: rest).flatten) ≠ [] := List.append_ne_nil_of_left_ne_nil hb _
    refine ⟨by simpa using hne_all, ?_, ?_, ?_⟩
    · simp [List.head_append_of_ne_nil hb]
    · calc (b :: b' :: rest).flatten.getLast (by simpa using hne_all)
          = (b ++ (b' :: rest).flatten).getLast hne_all := rfl
        _ = (b' :: rest).flatten.getLast hfne_t := List.getLast_append_of_ne_nil hfne_t
        _ = ((b' :: rest).getLast htail_ne).getLast (hnonempty _ (List.mem_cons_of_mem b (List.getLast_mem htail_ne))) := hlast_t
        _ = ((b :: b' :: rest).getLast _).getLast _ := rfl
    · simpa using isDChain_append hb hfne_t (hchains b (by simp)) hchain_t hbridge0

private lemma exists_pair_in_flatten {V : Type} :
    ∀ (Ls : List (List V)) (b : List V), b ∈ Ls →
      ∀ t : ℕ, ∀ ht : t + 1 < b.length,
        ∃ j : ℕ, ∃ hj : j + 1 < Ls.flatten.length,
          Ls.flatten[j]'(by omega) = b[t]'(by omega) ∧
          Ls.flatten[j + 1]'hj = b[t + 1]'ht
  | [], _, hb, _, _ => by simp at hb
  | a :: rest, b, hb, t, ht => by
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hmem
    · refine ⟨t, by rw [List.flatten_cons, List.length_append]; omega, ?_, ?_⟩
      · simp [List.getElem_append_left (by omega : t < b.length)]
      · simp [List.getElem_append_left ht]
    · obtain ⟨j, hj, h1, h2⟩ := exists_pair_in_flatten rest b hmem t ht
      refine ⟨a.length + j, by rw [List.flatten_cons, List.length_append]; omega, ?_, ?_⟩
      · simpa [List.getElem_append_right (Nat.le_add_right a.length j)] using h1
      · have hidx : a.length + j + 1 = a.length + (j + 1) := by omega
        simpa [hidx, List.getElem_append_right (Nat.le_add_right a.length (j + 1))] using h2

/-! ### Part 3: Degree & Robust Outexpansion of the Contracted Digraph -/

private lemma contracted_semidegree {V : Type} [Fintype V] [DecidableEq V]
    {isRep : V → Prop} [DecidablePred isRep]
    (D : Finset (V × V)) (hloop : IsLooplessDigraph D)
    (imF0 : Finset V) (hisRep : ∀ v, v ∉ imF0 → isRep v)
    (tail : {v : V // isRep v} → V)
    (htail_not : ∀ w : {v : V // isRep v}, w.1 ∉ imF0 → tail w = w.1)
    {n m : ℕ} {α ε : ℝ} (hVcard : Fintype.card V = n) (him_card : imF0.card = m)
    (hα'0 : 0 < α - 2 * ε) (hm_en : (m : ℝ) ≤ ε * (n : ℝ))
    (hdeg : ∀ v : V, (α - ε) * (n : ℝ) ≤ (dOut D v : ℝ) ∧ (α - ε) * (n : ℝ) ≤ (dIn D v : ℝ)) :
    let W := {v : V // isRep v}
    let D_c : Finset (W × W) :=
      Finset.univ.filter (fun a : W × W => a.1 ≠ a.2 ∧ (tail a.1, a.2.1) ∈ D)
    ∀ w : W,
      (α - 2 * ε) * (Fintype.card W : ℝ) ≤ (dOut D_c w : ℝ) ∧
      (α - 2 * ε) * (Fintype.card W : ℝ) ≤ (dIn D_c w : ℝ) := by
  intro W D_c w
  have hn'_le_n : Fintype.card W ≤ n := by
    rw [← hVcard]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hn'_r : (Fintype.card W : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'_le_n
  have hmul : (α - 2 * ε) * (Fintype.card W : ℝ) ≤ (α - 2 * ε) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hn'_r (le_of_lt hα'0)
  constructor
  · let S_out : Finset V := (Finset.univ.filter (fun y => (tail w, y) ∈ D)) \ imF0
    have hS_card : dOut D (tail w) ≤ S_out.card + m := by
      have h1 : (Finset.univ.filter (fun y => (tail w, y) ∈ D)).card = dOut D (tail w) := by
        unfold dOut
        let g : V → V × V := fun y => (tail w, y)
        have hinj : Function.Injective g := fun x y h => (Prod.mk.inj h).2
        have himg : (Finset.univ.filter (fun y => (tail w, y) ∈ D)).image g =
            D.filter (fun a => a.1 = tail w) := by
          ext ⟨a, b⟩
          simp only [mem_image, mem_filter, mem_univ, true_and, g, Prod.mk.injEq]
          constructor
          · rintro ⟨y, hy, rfl, rfl⟩; exact ⟨hy, rfl⟩
          · rintro ⟨hab, rfl⟩; exact ⟨b, hab, rfl, rfl⟩
        rw [← himg, card_image_of_injective _ hinj]
      have h2 : (Finset.univ.filter (fun y => (tail w, y) ∈ D)).card ≤ S_out.card + imF0.card := by
        have hsub : Finset.univ.filter (fun y => (tail w, y) ∈ D) ⊆ S_out ∪ imF0 := by
          intro y hy
          by_cases hm : y ∈ imF0
          · exact mem_union_right _ hm
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, hm⟩)
        exact le_trans (card_le_card hsub) (card_union_le _ _)
      omega
    have hmap_le : S_out.card ≤ dOut D_c w := by
      unfold dOut
      have hcard_eq : S_out.card = (S_out.attach.image (fun y =>
          (w, (⟨y.1, hisRep y.1 (mem_sdiff.mp y.2).2⟩ : W)))).card := by
        rw [card_image_of_injective]
        · exact card_attach.symm
        · intro a b h
          exact Subtype.ext (congrArg (fun p : W × W => p.2.1) h)
      rw [hcard_eq]
      apply card_le_card
      intro a ha
      rcases mem_image.mp ha with ⟨⟨y, hy⟩, _, rfl⟩
      rw [mem_sdiff, mem_filter] at hy
      rw [mem_filter]
      refine ⟨mem_filter.mpr ⟨mem_univ _, ?_, hy.1.2⟩, rfl⟩
      intro heq
      have hwy : w.1 = y := congrArg Subtype.val heq
      have hw_not : w.1 ∉ imF0 := hwy ▸ hy.2
      have htw : tail w = y := (htail_not w hw_not).trans hwy
      exact hloop (y, y) (htw ▸ hy.1.2) rfl
    have hdeg_w := (hdeg (tail w)).1
    have hS_r : (dOut D (tail w) : ℝ) ≤ (dOut D_c w : ℝ) + (m : ℝ) := by
      exact_mod_cast le_trans hS_card (Nat.add_le_add_right hmap_le m)
    linarith
  · let S_in : Finset V := inNbrs D w.1 \ imF0
    have hS_card : dIn D w.1 ≤ S_in.card + m := by
      have h1 : (inNbrs D w.1).card = dIn D w.1 := by
        unfold inNbrs dIn
        let g : V → V × V := fun x => (x, w.1)
        have hinj : Function.Injective g := fun x y h => (Prod.mk.inj h).1
        have himg : (Finset.univ.filter (fun x => (x, w.1) ∈ D)).image g =
            D.filter (fun a => a.2 = w.1) := by
          ext ⟨a, b⟩
          simp only [mem_image, mem_filter, mem_univ, true_and, g, Prod.mk.injEq]
          constructor
          · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨hx, rfl⟩
          · rintro ⟨hab, rfl⟩; exact ⟨a, hab, rfl, rfl⟩
        rw [← himg, card_image_of_injective _ hinj]
      have h2 : (inNbrs D w.1).card ≤ S_in.card + imF0.card := by
        have hsub : inNbrs D w.1 ⊆ S_in ∪ imF0 := by
          intro x hx
          by_cases hm : x ∈ imF0
          · exact mem_union_right _ hm
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hm⟩)
        exact le_trans (card_le_card hsub) (card_union_le _ _)
      omega
    have hmap_le : S_in.card ≤ dIn D_c w := by
      unfold dIn
      have hcard_eq : S_in.card = (S_in.attach.image (fun x =>
          ((⟨x.1, hisRep x.1 (mem_sdiff.mp x.2).2⟩ : W), w))).card := by
        rw [card_image_of_injective]
        · exact card_attach.symm
        · intro a b h
          exact Subtype.ext (congrArg (fun p : W × W => p.1.1) h)
      rw [hcard_eq]
      apply card_le_card
      intro a ha
      rcases mem_image.mp ha with ⟨⟨x, hx⟩, _, rfl⟩
      rw [mem_sdiff, inNbrs, mem_filter] at hx
      rw [mem_filter]
      let ux : W := ⟨x, hisRep x hx.2⟩
      have htux : tail ux = x := htail_not ux hx.2
      refine ⟨mem_filter.mpr ⟨mem_univ _, ?_, by rw [htux]; exact hx.1.2⟩, rfl⟩
      intro heq
      have hxw : x = w.1 := congrArg Subtype.val heq
      exact hloop (x, x) (hxw ▸ hx.1.2) rfl
    have hdeg_w := (hdeg w.1).2
    have hS_r : (dIn D w.1 : ℝ) ≤ (dIn D_c w : ℝ) + (m : ℝ) := by
      exact_mod_cast le_trans hS_card (Nat.add_le_add_right hmap_le m)
    linarith

private lemma contracted_expander {V : Type} [Fintype V] [DecidableEq V]
    {isRep : V → Prop} [DecidablePred isRep]
    (D : Finset (V × V)) (hloop : IsLooplessDigraph D)
    (imF0 : Finset V) (hisRep : ∀ v, v ∉ imF0 → isRep v)
    (tail : {v : V // isRep v} → V)
    (htail_not : ∀ w : {v : V // isRep v}, w.1 ∉ imF0 → tail w = w.1)
    {n m : ℕ} {ε ν τ : ℝ} (hVcard : Fintype.card V = n) (him_card : imF0.card = m)
    (hε0 : 0 < ε) (hντ : ν ≤ τ) (hεν : ε ≤ ν / 16) (hτ'1 : τ + 2 * ε < 1)
    (hm_en : (m : ℝ) ≤ ε * (n : ℝ))
    (hn'_ge_real : (1 - ε) * (n : ℝ) ≤ (Fintype.card {v : V // isRep v} : ℝ))
    (hExp : IsRobustOutExpander (ν - ε) τ D) :
    let W := {v : V // isRep v}
    let D_c : Finset (W × W) :=
      Finset.univ.filter (fun a : W × W => a.1 ≠ a.2 ∧ (tail a.1, a.2.1) ∈ D)
    IsRobustOutExpander (ν - 3 * ε) (τ + 2 * ε) D_c := by
  intro W D_c
  let n' := Fintype.card W
  have hn'_le_n : n' ≤ n := by
    rw [← hVcard]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hn'_r : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'_le_n
  have hν'0 : 0 < ν - 3 * ε := by linarith
  refine ⟨by linarith, hτ'1, ?_⟩
  intro S' hS'_lo hS'_hi
  let S : Finset V := S'.image Subtype.val \ imF0
  have hS_le_S' : S.card ≤ S'.card := by
    calc S.card ≤ (S'.image Subtype.val).card := card_le_card sdiff_subset
      _ = S'.card := card_image_of_injective _ Subtype.val_injective
  have hS'_le_S_add : S'.card ≤ S.card + m := by
    have hsub : S'.image Subtype.val ⊆ S ∪ imF0 := by
      intro x hx
      by_cases hm : x ∈ imF0
      · exact mem_union_right _ hm
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hm⟩)
    have h1 := le_trans (card_le_card hsub) (card_union_le _ _)
    rw [card_image_of_injective _ Subtype.val_injective, him_card] at h1
    exact h1
  have hS_lo : τ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) := by
    rw [hVcard]
    have hS'_r : (S'.card : ℝ) ≤ (S.card : ℝ) + (m : ℝ) := by exact_mod_cast hS'_le_S_add
    have h1 : (τ + 2 * ε) * ((1 - ε) * (n : ℝ)) ≤ (τ + 2 * ε) * (n' : ℝ) :=
      mul_le_mul_of_nonneg_left hn'_ge_real (by linarith)
    have h3 : 0 ≤ ε * (1 - (τ + 2 * ε)) * (n : ℝ) := by
      have hpos : 0 ≤ 1 - (τ + 2 * ε) := by linarith
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      positivity
    have h4 : τ * (n : ℝ) + ε * (n : ℝ) ≤ (τ + 2 * ε) * ((1 - ε) * (n : ℝ)) := by nlinarith
    linarith
  have hS_hi : (S.card : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) := by
    rw [hVcard]
    have hS_r : (S.card : ℝ) ≤ (S'.card : ℝ) := by exact_mod_cast hS_le_S'
    have h1 : (1 - (τ + 2 * ε)) * (n' : ℝ) ≤ (1 - (τ + 2 * ε)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hn'_r (by linarith)
    have h2 : (1 - (τ + 2 * ε)) * (n : ℝ) ≤ (1 - τ) * (n : ℝ) := by nlinarith
    linarith
  have hExpS := hExp.2.2 S hS_lo hS_hi
  let R : Finset V := robustOutNbrs (ν - ε) D S \ imF0
  have hR_le : R.card ≤ (robustOutNbrs (ν - 3 * ε) D_c S').card := by
    have hcard_eq : R.card = (R.attach.image (fun y =>
        (⟨y.1, hisRep y.1 (mem_sdiff.mp y.2).2⟩ : W))).card := by
      rw [card_image_of_injective]
      · exact card_attach.symm
      · intro a b h; exact Subtype.ext (congrArg (fun z : W => z.1) h)
    rw [hcard_eq]
    apply card_le_card
    intro w hw
    rcases mem_image.mp hw with ⟨⟨y, hy⟩, _, rfl⟩
    rw [mem_sdiff, robustOutNbrs, mem_filter] at hy
    rw [robustOutNbrs, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    let wy : W := ⟨y, hisRep y hy.2⟩
    have hin_le : (inNbrs D y ∩ S).card ≤ (inNbrs D_c wy ∩ S').card := by
      have hnot_im : ∀ x ∈ inNbrs D y ∩ S, x ∉ imF0 := fun x hx =>
        (mem_sdiff.mp (mem_inter.mp hx).2).2
      have hceq : (inNbrs D y ∩ S).card = ((inNbrs D y ∩ S).attach.image (fun x =>
          (⟨x.1, hisRep x.1 (hnot_im x.1 x.2)⟩ : W))).card := by
        rw [card_image_of_injective]
        · exact card_attach.symm
        · intro a b h; exact Subtype.ext (congrArg (fun z : W => z.1) h)
      rw [hceq]
      apply card_le_card
      intro u hu
      rcases mem_image.mp hu with ⟨⟨x, hx⟩, _, rfl⟩
      have hx_in : (x, y) ∈ D := (mem_filter.mp (mem_inter.mp hx).1).2
      have hx_S : x ∈ S := (mem_inter.mp hx).2
      have hx_not : x ∉ imF0 := (mem_sdiff.mp hx_S).2
      have hx_S' : (⟨x, hisRep x hx_not⟩ : W) ∈ S' := by
        have hmem_img := (mem_sdiff.mp hx_S).1
        rcases mem_image.mp hmem_img with ⟨u', hu', hu'eq⟩
        have : u' = ⟨x, hisRep x hx_not⟩ := Subtype.ext hu'eq
        exact this ▸ hu'
      rw [mem_inter, inNbrs, mem_filter]
      refine ⟨⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩, hx_S'⟩
      · intro heq
        have hxy : x = y := congrArg Subtype.val heq
        exact hloop (x, x) (hxy ▸ hx_in) rfl
      · rw [htail_not ⟨x, hisRep x hx_not⟩ hx_not]
        exact hx_in
    have hin_r : ((inNbrs D y ∩ S).card : ℝ) ≤ ((inNbrs D_c wy ∩ S').card : ℝ) := by
      exact_mod_cast hin_le
    have hhy := hy.1.2
    rw [hVcard] at hhy
    have hν_le : (ν - 3 * ε) * (n' : ℝ) ≤ (ν - ε) * (n : ℝ) := by
      have h1 : (ν - 3 * ε) * (n' : ℝ) ≤ (ν - 3 * ε) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hn'_r (le_of_lt hν'0)
      nlinarith
    exact le_trans hν_le (le_trans hhy hin_r)
  have hR_card : (robustOutNbrs (ν - ε) D S).card ≤ R.card + m := by
    have hsub : robustOutNbrs (ν - ε) D S ⊆ R ∪ imF0 := by
      intro x hx
      by_cases hm : x ∈ imF0
      · exact mem_union_right _ hm
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hm⟩)
    have h1 := le_trans (card_le_card hsub) (card_union_le _ _)
    rw [him_card] at h1
    exact h1
  rw [hVcard] at hExpS
  have hR_r : ((robustOutNbrs (ν - ε) D S).card : ℝ) ≤
      ((robustOutNbrs (ν - 3 * ε) D_c S').card : ℝ) + (m : ℝ) := by
    exact_mod_cast le_trans hR_card (Nat.add_le_add_right hR_le m)
  have hS'_r : (S'.card : ℝ) ≤ (S.card : ℝ) + (m : ℝ) := by exact_mod_cast hS'_le_S_add
  have hν'_mul : (ν - 3 * ε) * (n' : ℝ) ≤ (ν - 3 * ε) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hn'_r (le_of_lt hν'0)
  linarith

/-! ### Part 4: Main Proof of `PathCoverStepStatement` -/

theorem path_cover_step : PathCoverStepStatement := by
  intro hHC α ε ν τ hα0 hα1 hε0 hε1 hν0 hντ hτ1 hεα hεν hτα
  let α' : ℝ := α - 2 * ε
  let ν' : ℝ := ν - 3 * ε
  let τ' : ℝ := τ + 2 * ε
  have hα'0 : 0 < α' := by dsimp [α']; linarith
  have hα'1 : α' < 1 := by dsimp [α']; linarith
  have hν'0 : 0 < ν' := by dsimp [ν']; linarith
  have hν'τ' : ν' ≤ τ' := by dsimp [ν', τ']; linarith
  have hτ'1 : τ' < 1 := by dsimp [τ']; linarith
  have hτ'α' : τ' ≤ 3 * α' / 4 := by dsimp [α', τ']; linarith
  obtain ⟨n0_HC, hn0_HC, hHC_main⟩ := hHC α' ν' τ' hα'0 hα'1 hν'0 hν'τ' hτ'1 hτ'α'
  have h1mε_pos : 0 < 1 - ε := by linarith
  refine ⟨max 3 (Nat.ceil ((n0_HC : ℝ) / (1 - ε))), by omega, ?_⟩
  intro n hn V _ _ hVcard D hloop hExp hdeg m hm1 hm_en f0
  let stepOk : ℕ → Bool := fun k =>
    if hk : k + 1 < m then decide ((f0 ⟨k, by omega⟩, f0 ⟨k + 1, hk⟩) ∈ D) else false
  have hstep_bound : ∀ j, stepOk j = true → j + 1 < m := by
    intro j hj
    dsimp [stepOk] at hj
    by_cases hk : j + 1 < m
    · exact hk
    · rw [dif_neg hk] at hj; exact Bool.noConfusion hj
  have hstep_iff : ∀ k : ℕ, ∀ hk : k + 1 < m,
      stepOk k = true ↔ (f0 ⟨k, by omega⟩, f0 ⟨k + 1, hk⟩) ∈ D := by
    intro k hk
    simp [stepOk, hk]
  let imF0 : Finset V := Finset.univ.image f0
  have himF0_card : imF0.card = m := by
    rw [card_image_of_injective _ f0.injective, card_univ, Fintype.card_fin]
  let isRep : V → Prop := fun v => ∀ k : Fin m, f0 k = v → isStart stepOk k.1
  haveI : DecidablePred isRep := fun v => by
    dsimp [isRep]; infer_instance
  let W := {v : V // isRep v}
  have hisRep_of_not_mem : ∀ v : V, v ∉ imF0 → isRep v := by
    intro v hv k hk
    exfalso
    exact hv (mem_image.mpr ⟨k, mem_univ k, hk⟩)
  let block : W → List V := fun w =>
    if h : ∃ k : Fin m, f0 k = w.1 then
      let k := Classical.choose h
      let r := runEnd stepOk m k.1
      (List.finRange (r - k.1 + 1)).map (fun d => f0 ⟨k.1 + d.1, by
        have := runEnd_lt stepOk k.2
        have := runEnd_ge stepOk m k.1
        have := d.2
        omega⟩)
    else [w.1]
  have block_ne_nil : ∀ w : W, block w ≠ [] := by
    intro w
    dsimp [block]
    by_cases h : ∃ k : Fin m, f0 k = w.1
    · rw [dif_pos h]; simp
    · rw [dif_neg h]; exact List.cons_ne_nil _ _
  have block_of_not_mem : ∀ (w : W), w.1 ∉ imF0 → block w = [w.1] := by
    intro w hw
    dsimp [block]
    rw [dif_neg]
    rintro ⟨k, hk⟩
    exact hw (mem_image.mpr ⟨k, mem_univ k, hk⟩)
  have block_of_eq : ∀ (w : W) (k : Fin m), f0 k = w.1 →
      block w = (List.finRange (runEnd stepOk m k.1 - k.1 + 1)).map (fun d =>
        f0 ⟨k.1 + d.1, by
          have := runEnd_lt stepOk k.2
          have := runEnd_ge stepOk m k.1
          have := d.2
          omega⟩) := by
    intro w k hk
    dsimp [block]
    have hex : ∃ k' : Fin m, f0 k' = w.1 := ⟨k, hk⟩
    rw [dif_pos hex]
    have hkeq : Classical.choose hex = k := f0.injective ((Classical.choose_spec hex).trans hk.symm)
    subst hkeq
    rfl
  have block_head : ∀ w : W, (block w).head (block_ne_nil w) = w.1 := by
    intro w
    by_cases hmem : w.1 ∈ imF0
    · obtain ⟨k, _, hk⟩ := mem_image.mp hmem
      have hbeq := block_of_eq w k hk
      rw [List.head_eq_getElem_zero]
      simp [hbeq, hk]
    · simp [block_of_not_mem w hmem]
  let tail : W → V := fun w => (block w).getLast (block_ne_nil w)
  have tail_of_not_mem : ∀ (w : W), w.1 ∉ imF0 → tail w = w.1 := by
    intro w hw
    simp [tail, block_of_not_mem w hw]
  have block_chain : ∀ w : W, IsDChain D (block w) := by
    intro w
    by_cases hmem : w.1 ∈ imF0
    · obtain ⟨k, _, hk⟩ := mem_image.mp hmem
      rw [block_of_eq w k hk]
      intro i hi
      simp only [List.length_map, List.length_finRange] at hi
      simp only [List.getElem_map, List.getElem_finRange]
      have hr := runEnd_lt stepOk k.2
      have hge := runEnd_ge stepOk m k.1
      have hki : k.1 + i < runEnd stepOk m k.1 := by omega
      have hs : stepOk (k.1 + i) = true := runEnd_stepOk stepOk m k.1 (k.1 + i) (by omega) hki
      have hltm : (k.1 + i) + 1 < m := by omega
      have hD := (hstep_iff (k.1 + i) hltm).mp hs
      simpa [Nat.add_assoc] using hD
    · rw [block_of_not_mem w hmem]
      intro i hi; simp at hi
  have block_nodup : ∀ w : W, (block w).Nodup := by
    intro w
    by_cases hmem : w.1 ∈ imF0
    · obtain ⟨k, _, hk⟩ := mem_image.mp hmem
      rw [block_of_eq w k hk]
      refine List.Nodup.map ?_ (List.nodup_finRange _)
      intro d₁ d₂ heq
      have hfin := f0.injective heq
      have hval := congrArg Fin.val hfin
      dsimp at hval
      exact Fin.ext (by omega)
    · rw [block_of_not_mem w hmem]
      exact List.nodup_singleton _
  have exists_unique_block : ∀ v : V, ∃! w : W, v ∈ block w := by
    intro v
    by_cases hmem : v ∈ imF0
    · obtain ⟨k, _, hk⟩ := mem_image.mp hmem
      let l := runStart stepOk k.1
      have hlk : l ≤ k.1 := runStart_le stepOk k.1
      have hl_lt : l < m := by omega
      have hl_start : isStart stepOk l := runStart_isStart stepOk k.1
      have hw_rep : isRep (f0 ⟨l, hl_lt⟩) := by
        intro k' hk'
        have : k' = ⟨l, hl_lt⟩ := f0.injective hk'
        subst this; exact hl_start
      let w0 : W := ⟨f0 ⟨l, hl_lt⟩, hw_rep⟩
      have hk_le_r : k.1 ≤ runEnd stepOk m l :=
        le_runEnd_of_stepOk stepOk hstep_bound hlk k.2 (fun j hj1 hj2 => runStart_stepOk stepOk k.1 j hj1 hj2)
      refine ⟨w0, ?_, ?_⟩
      · dsimp only
        rw [block_of_eq w0 ⟨l, hl_lt⟩ rfl]
        rw [List.mem_map]
        refine ⟨⟨k.1 - l, by dsimp only; omega⟩, List.mem_finRange _, ?_⟩
        rw [← hk]; congr 1; apply Fin.ext; dsimp; omega
      · intro w hw_mem
        by_cases hw_im : w.1 ∈ imF0
        · obtain ⟨k₁, _, hk₁⟩ := mem_image.mp hw_im
          rw [block_of_eq w k₁ hk₁] at hw_mem
          rw [List.mem_map] at hw_mem
          obtain ⟨d, _, hd_eq⟩ := hw_mem
          have hge1 := runEnd_ge stepOk m k₁.1
          have hk_eq : (⟨k₁.1 + d.1, by
              have := runEnd_lt stepOk k₁.2
              have := d.2
              omega⟩ : Fin m) = k := f0.injective (hd_eq.trans hk.symm)
          have hk_val : k₁.1 + d.1 = k.1 := congrArg Fin.val hk_eq
          have hd_lt := d.2
          have hk₁_start : isStart stepOk k₁.1 := w.2 k₁ hk₁
          have hl_eq : k₁.1 = l := runStart_unique stepOk hk₁_start hl_start
            (by omega) (by omega) hlk hk_le_r
          apply Subtype.ext
          rw [← hk₁]
          dsimp [w0]
          congr 1; exact Fin.ext hl_eq
        · rw [block_of_not_mem w hw_im] at hw_mem
          simp only [List.mem_singleton] at hw_mem
          exfalso; exact hw_im (hw_mem ▸ hmem)
    · let w0 : W := ⟨v, hisRep_of_not_mem v hmem⟩
      refine ⟨w0, ?_, ?_⟩
      · dsimp only
        rw [block_of_not_mem w0 hmem]; simp [w0]
      · intro w hw_mem
        by_cases hw_im : w.1 ∈ imF0
        · obtain ⟨k₁, _, hk₁⟩ := mem_image.mp hw_im
          rw [block_of_eq w k₁ hk₁, List.mem_map] at hw_mem
          obtain ⟨d, _, hd_eq⟩ := hw_mem
          exfalso
          exact hmem (mem_image.mpr ⟨_, mem_univ _, hd_eq⟩)
        · rw [block_of_not_mem w hw_im, List.mem_singleton] at hw_mem
          exact Subtype.ext hw_mem.symm
  let n' : ℕ := Fintype.card W
  have hn_sub_m_le_n' : n - m ≤ n' := by
    have hinj : Function.Injective (fun x : {v : V // v ∉ imF0} =>
        (⟨x.1, hisRep_of_not_mem x.1 x.2⟩ : W)) := by
      intro a b h
      exact Subtype.ext (congrArg (fun z : W => z.1) h)
    have hle : Fintype.card {v : V // v ∉ imF0} ≤ n' :=
      Fintype.card_le_of_injective _ hinj
    have hcard_compl : Fintype.card {v : V // v ∉ imF0} = n - m := by
      rw [Fintype.card_subtype_compl, hVcard, Fintype.card_coe, himF0_card]
    omega
  have hn'_ge_real : (1 - ε) * (n : ℝ) ≤ (n' : ℝ) := by
    have hm_le_n : m ≤ n := by
      rw [← himF0_card, ← hVcard]
      exact card_le_univ imF0
    have : n ≤ n' + m := by omega
    have hcast : (n : ℝ) ≤ (n' : ℝ) + (m : ℝ) := by exact_mod_cast this
    linarith
  have hn0_HC_le_n' : n0_HC ≤ n' := by
    have hceil : (Nat.ceil ((n0_HC : ℝ) / (1 - ε)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (le_max_right 3 _) hn)
    have hdiv : (n0_HC : ℝ) / (1 - ε) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) hceil
    have hmul : (n0_HC : ℝ) ≤ (1 - ε) * (n : ℝ) := by
      have := (div_le_iff₀ h1mε_pos).mp hdiv
      linarith
    have hreal : (n0_HC : ℝ) ≤ (n' : ℝ) := le_trans hmul hn'_ge_real
    exact_mod_cast hreal
  let D_c : Finset (W × W) :=
    Finset.univ.filter (fun a : W × W => a.1 ≠ a.2 ∧ (tail a.1, a.2.1) ∈ D)
  have hDc_loop : IsLooplessDigraph D_c := fun a ha => (mem_filter.mp ha).2.1
  have hDc_deg := contracted_semidegree D hloop imF0 hisRep_of_not_mem tail tail_of_not_mem
    hVcard himF0_card hα'0 hm_en hdeg
  have hDc_exp := contracted_expander D hloop imF0 hisRep_of_not_mem tail tail_of_not_mem
    hVcard himF0_card hε0 hντ hεν hτ'1 hm_en hn'_ge_real hExp
  obtain ⟨C_c, hCc_hc⟩ := hHC_main n' hn0_HC_le_n' rfl D_c hDc_loop hDc_exp hDc_deg
  obtain ⟨hn'3, hCc_sub, g, hCc_eq⟩ := hCc_hc
  have hn'0 : 0 < n' := by omega
  have hbridge_g : ∀ i : Fin n',
      (tail (g i), (g ⟨(i.1 + 1) % n', Nat.mod_lt _ hn'0⟩).1) ∈ D := by
    intro i
    have hmem : dirCycleEdge hn'0 g i ∈ C_c := by
      rw [hCc_eq]
      exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
    exact (mem_filter.mp (hCc_sub hmem)).2.2
  let Ls : List (List V) := (List.finRange n').map (fun i => block (g i))
  let L : List V := Ls.flatten
  have hLs_ne : Ls ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [Ls] at this
    omega
  have hLs_nonempty : ∀ b ∈ Ls, b ≠ [] := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
    exact block_ne_nil (g i)
  have hLs_chains : ∀ b ∈ Ls, IsDChain D b := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
    exact block_chain (g i)
  have hfr : ∀ (k : ℕ) (hk : k < n'), (List.finRange n')[k]'(by simp [hk]) = ⟨k, hk⟩ :=
    fun k hk => Fin.ext (by simp)
  have hLs_bridges : ∀ i : ℕ, ∀ hi : i + 1 < Ls.length,
      ((Ls[i]'(by omega)).getLast (hLs_nonempty _ (List.getElem_mem _)),
       (Ls[i + 1]'hi).head (hLs_nonempty _ (List.getElem_mem _))) ∈ D := by
    intro i hi
    have hi' : i + 1 < n' := by simpa [Ls] using hi
    have h1 : (Ls[i]'(by omega)).getLast (hLs_nonempty _ (List.getElem_mem _)) =
        tail (g ⟨i, by omega⟩) := by
      have heq : Ls[i]'(by omega) = block (g ⟨i, by omega⟩) := by
        simp only [Ls, List.getElem_map]; rw [hfr i (by omega)]
      simp [tail, heq]
    have h2 : (Ls[i + 1]'hi).head (hLs_nonempty _ (List.getElem_mem _)) =
        (g ⟨i + 1, hi'⟩).1 := by
      have heq : Ls[i + 1]'hi = block (g ⟨i + 1, hi'⟩) := by
        simp only [Ls, List.getElem_map]; rw [hfr (i + 1) hi']
      simp [heq, block_head]
    rw [h1, h2]
    have hmod : (i + 1) % n' = i + 1 := Nat.mod_eq_of_lt hi'
    simpa [hmod] using hbridge_g ⟨i, by omega⟩
  obtain ⟨hL_ne, hL_head, hL_last, hL_chain⟩ :=
    flatten_chain Ls hLs_ne hLs_nonempty hLs_chains hLs_bridges
  have hL_wrap : (L.getLast hL_ne, L.head hL_ne) ∈ D := by
    rw [hL_head, hL_last]
    have hhead_Ls : Ls.head hLs_ne = block (g ⟨0, hn'0⟩) := by
      rw [List.head_eq_getElem_zero]; simp only [Ls, List.getElem_map]; rw [hfr 0 hn'0]
    have hlast_Ls : Ls.getLast hLs_ne = block (g ⟨n' - 1, by omega⟩) := by
      rw [List.getLast_eq_getElem]
      simp only [Ls, List.length_map, List.length_finRange, List.getElem_map]
      rw [hfr (n' - 1) (by omega)]
    have h1 : (Ls.getLast hLs_ne).getLast (hLs_nonempty _ (List.getLast_mem hLs_ne)) =
        tail (g ⟨n' - 1, by omega⟩) := by
      simp [tail, hlast_Ls]
    have h2 : (Ls.head hLs_ne).head (hLs_nonempty _ (List.head_mem hLs_ne)) =
        (g ⟨0, hn'0⟩).1 := by
      simp [hhead_Ls, block_head]
    rw [h1, h2]
    have hmod : (n' - 1 + 1) % n' = 0 := by
      rw [show n' - 1 + 1 = n' by omega, Nat.mod_self]
    simpa [hmod] using hbridge_g ⟨n' - 1, by omega⟩
  have hL_mem : ∀ v : V, v ∈ L := by
    intro v
    obtain ⟨w, hw, _⟩ := exists_unique_block v
    rw [List.mem_flatten]
    refine ⟨block w, ?_, hw⟩
    rw [List.mem_map]
    exact ⟨g.symm w, List.mem_finRange _, by simp⟩
  have hL_nodup : L.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro b hb
      rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
      exact block_nodup (g i)
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange n')
      intro i j _ _ hij
      rw [List.Disjoint]
      intro v hvi hvj
      obtain ⟨w, _, hw_uniq⟩ := exists_unique_block v
      have h1 : g i = w := hw_uniq (g i) hvi
      have h2 : g j = w := hw_uniq (g j) hvj
      exact hij (g.injective (h1.trans h2.symm))
  have hL_len : L.length = Fintype.card V := by
    have hto : L.toFinset = Finset.univ := by
      ext v; simp [hL_mem v]
    rw [← List.toFinset_card_of_nodup hL_nodup, hto, card_univ]
  have hn0 : 0 < Fintype.card V := by omega
  let fFun : Fin (Fintype.card V) → V := fun i => L[i.1]'(by omega)
  have hf_inj : Function.Injective fFun := by
    intro i j hij
    have := (List.Nodup.getElem_inj_iff hL_nodup).mp hij
    exact Fin.ext this
  have hf_bij : Function.Bijective fFun :=
    (Fintype.bijective_iff_injective_and_card fFun).mpr ⟨hf_inj, Fintype.card_fin _⟩
  let f : Fin (Fintype.card V) ≃ V := Equiv.ofBijective fFun hf_bij
  let C : Finset (V × V) := Finset.univ.image (dirCycleEdge hn0 f)
  refine ⟨C, ?_, ?_⟩
  · refine ⟨by omega, ?_, f, rfl⟩
    intro a ha
    rcases mem_image.mp ha with ⟨i, _, rfl⟩
    have hmod_lt : (i.1 + 1) % Fintype.card V < L.length := by
      rw [hL_len]; exact Nat.mod_lt _ hn0
    change (L[i.1]'(by omega), L[(i.1 + 1) % Fintype.card V]'hmod_lt) ∈ D
    by_cases hlt : i.1 + 1 < Fintype.card V
    · have hmod : (i.1 + 1) % Fintype.card V = i.1 + 1 := Nat.mod_eq_of_lt hlt
      have hchain_i := hL_chain i.1 (by change i.1 + 1 < L.length; omega)
      simpa [L, hmod] using hchain_i
    · have hieq : i.1 + 1 = Fintype.card V := by omega
      have hmod : (i.1 + 1) % Fintype.card V = 0 := by rw [hieq, Nat.mod_self]
      have h1 : L[i.1]'(by omega) = L.getLast hL_ne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have h2 : L[(i.1 + 1) % Fintype.card V]'hmod_lt = L.head hL_ne := by
        simp [List.head_eq_getElem_zero, hmod]
      rw [h1, h2]
      exact hL_wrap
  · intro k hk hD
    have hsk : stepOk k = true := (hstep_iff k hk).mpr hD
    let l := runStart stepOk k
    have hlk : l ≤ k := runStart_le stepOk k
    have hl_lt : l < m := by omega
    have hl_start : isStart stepOk l := runStart_isStart stepOk k
    have hw_rep : isRep (f0 ⟨l, hl_lt⟩) := by
      intro k' hk'
      have : k' = ⟨l, hl_lt⟩ := f0.injective hk'
      subst this; exact hl_start
    let w : W := ⟨f0 ⟨l, hl_lt⟩, hw_rep⟩
    have hkp1_le_r : k + 1 ≤ runEnd stepOk m l := by
      refine le_runEnd_of_stepOk stepOk hstep_bound (by omega) hk ?_
      intro j hj1 hj2
      by_cases hjk : j = k
      · subst hjk; exact hsk
      · exact runStart_stepOk stepOk k j hj1 (by omega)
    have hbw : block w ∈ Ls :=
      List.mem_map.mpr ⟨g.symm w, List.mem_finRange _, by simp⟩
    have hbw_eq := block_of_eq w ⟨l, hl_lt⟩ rfl
    have ht_lt : (k - l) + 1 < (block w).length := by
      rw [hbw_eq, List.length_map, List.length_finRange]; dsimp only; omega
    obtain ⟨j, hj, h1, h2⟩ := exists_pair_in_flatten Ls (block w) hbw (k - l) ht_lt
    have hjL : j + 1 < L.length := hj
    have hj_lt_V : j < Fintype.card V := by omega
    have h1' : L[j]'(by omega) = f0 ⟨k, by omega⟩ := by
      change Ls.flatten[j]'(by omega) = f0 ⟨k, by omega⟩
      rw [h1]
      simp only [hbw_eq, List.getElem_map, List.getElem_finRange]
      congr 1; apply Fin.ext; dsimp; omega
    have h2' : L[j + 1]'hjL = f0 ⟨k + 1, hk⟩ := by
      change Ls.flatten[j + 1]'hj = f0 ⟨k + 1, hk⟩
      rw [h2]
      simp only [hbw_eq, List.getElem_map, List.getElem_finRange]
      congr 1; apply Fin.ext; dsimp; omega
    rw [mem_image]
    refine ⟨⟨j, hj_lt_V⟩, mem_univ _, ?_⟩
    have hmod : (j + 1) % Fintype.card V = j + 1 := Nat.mod_eq_of_lt (by omega)
    have hmod_lt : (j + 1) % Fintype.card V < L.length := by
      rw [hL_len]; exact Nat.mod_lt _ hn0
    change (L[j]'(by omega), L[(j + 1) % Fintype.card V]'hmod_lt) =
      (f0 ⟨k, by omega⟩, f0 ⟨k + 1, hk⟩)
    simp [hmod, h1', h2']

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Cover.Step
