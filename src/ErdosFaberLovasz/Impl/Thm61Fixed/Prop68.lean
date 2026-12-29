import Mathlib
import ErdosFaberLovasz.Specs.Thm61Fixed

namespace ErdosFaberLovasz.Impl.Thm61Fixed.Prop68

open scoped BigOperators
open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.PaperFramework
open ErdosFaberLovasz.Specs.Thm61Tools
open ErdosFaberLovasz.Specs.Thm61Fixed

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_mul_pred_self k with ⟨q, hq⟩
  omega

private lemma linear_sum_choose_two_le {V : Type} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (hLin : IsLinearHypergraph H) :
    ∑ e ∈ H, e.card.choose 2 ≤ (Fintype.card V).choose 2 := by
  have hdisj : Set.PairwiseDisjoint (H : Set (Finset V)) (fun e => e.powersetCard 2) := by
    intro e he f hf hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_powersetCard] at hp1 hp2
    have hsub : p ⊆ e ∩ f := Finset.subset_inter hp1.1 hp2.1
    have hle : p.card ≤ (e ∩ f).card := Finset.card_le_card hsub
    have hlin := hLin he hf hne
    omega
  have hsub : H.biUnion (fun e => e.powersetCard 2) ⊆ (Finset.univ : Finset V).powersetCard 2 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨e, _, hpe⟩
    rw [Finset.mem_powersetCard] at hpe ⊢
    exact ⟨Finset.subset_univ _, hpe.2⟩
  calc ∑ e ∈ H, e.card.choose 2
      = ∑ e ∈ H, (e.powersetCard 2).card := by
        refine Finset.sum_congr rfl (fun e _ => (Finset.card_powersetCard 2 e).symm)
    _ = (H.biUnion (fun e => e.powersetCard 2)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((Finset.univ : Finset V).powersetCard 2).card := Finset.card_le_card hsub
    _ = (Fintype.card V).choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ]

private lemma card_biUnion_matching {V : Type} [DecidableEq V]
    {M : Finset (Finset V)} (hM : IsMatching M) :
    (M.biUnion id).card = ∑ e ∈ M, e.card := by
  have hdisj : Set.PairwiseDisjoint (M : Set (Finset V)) id := by
    intro e he f hf hne
    exact Finset.disjoint_iff_inter_eq_empty.mpr (hM e he f hf hne)
  exact Finset.card_biUnion hdisj

private lemma prop68_part1
    {α : ℝ} (hα : 0 < α)
    {V : Type} [Fintype V] [DecidableEq V] (hn : 0 < Fintype.card V)
    {H : Finset (Finset V)} (hLin : IsLinearHypergraph H)
    {r : ℕ} (hr : 1 ≤ r) (hsize : ∀ e ∈ H, r + 1 ≤ e.card)
    (t : ℕ) (M : Fin t → Finset (Finset V))
    (hMsub : ∀ i, M i ⊆ H)
    (hMmatch : ∀ i, IsMatching (M i))
    (hMdisj : ∀ i j : Fin t, i ≠ j → Disjoint (M i) (M j))
    (hMcov : ∀ i, α * (Fintype.card V : ℝ) ≤ (((M i).biUnion id).card : ℝ)) :
    (t : ℝ) ≤ (Fintype.card V : ℝ) / (α * (r : ℝ)) := by
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hU_sub : Finset.univ.biUnion M ⊆ H := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
    exact hMsub i hei
  have hU_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin t)) : Set (Fin t)) M := by
    intro i _ j _ hij
    exact hMdisj i j hij
  have hsum_eq : ∑ i : Fin t, ∑ e ∈ M i, e.card.choose 2 =
      ∑ e ∈ Finset.univ.biUnion M, e.card.choose 2 :=
    (Finset.sum_biUnion hU_disj).symm
  have hsum_le : ∑ i : Fin t, ∑ e ∈ M i, e.card.choose 2 ≤ n.choose 2 := by
    rw [hsum_eq]
    calc ∑ e ∈ Finset.univ.biUnion M, e.card.choose 2
        ≤ ∑ e ∈ H, e.card.choose 2 := Finset.sum_le_sum_of_subset hU_sub
      _ ≤ n.choose 2 := linear_sum_choose_two_le hLin
  have h2sum_le : 2 * ∑ i : Fin t, ∑ e ∈ M i, e.card.choose 2 ≤ n * n := by
    calc 2 * ∑ i : Fin t, ∑ e ∈ M i, e.card.choose 2
        ≤ 2 * n.choose 2 := Nat.mul_le_mul_left 2 hsum_le
      _ = n * (n - 1) := two_mul_choose_two n
      _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have hlow_nat : ∀ i : Fin t, r * ((M i).biUnion id).card ≤ 2 * ∑ e ∈ M i, e.card.choose 2 := by
    intro i
    rw [card_biUnion_matching (hMmatch i), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun e he => ?_)
    rw [two_mul_choose_two e.card]
    have hge : r + 1 ≤ e.card := hsize e (hMsub i he)
    have hge1 : r ≤ e.card - 1 := by omega
    calc r * e.card = e.card * r := Nat.mul_comm _ _
      _ ≤ e.card * (e.card - 1) := Nat.mul_le_mul_left e.card hge1
  have hlow_sum : ∑ i : Fin t, r * ((M i).biUnion id).card ≤ n * n := by
    calc ∑ i : Fin t, r * ((M i).biUnion id).card
        ≤ ∑ i : Fin t, 2 * ∑ e ∈ M i, e.card.choose 2 :=
          Finset.sum_le_sum (fun i _ => hlow_nat i)
      _ = 2 * ∑ i : Fin t, ∑ e ∈ M i, e.card.choose 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ n * n := h2sum_le
  have hlow_real : ∑ i : Fin t, (r : ℝ) * (((M i).biUnion id).card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
    exact_mod_cast hlow_sum
  have ht_mul : (t : ℝ) * ((r : ℝ) * (α * (n : ℝ))) ≤ (n : ℝ) * (n : ℝ) := by
    calc (t : ℝ) * ((r : ℝ) * (α * (n : ℝ)))
        = ∑ _i : Fin t, (r : ℝ) * (α * (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin t, (r : ℝ) * (((M i).biUnion id).card : ℝ) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hMcov i) (le_of_lt hr_pos))
      _ ≤ (n : ℝ) * (n : ℝ) := hlow_real
  rw [le_div_iff₀ (mul_pos hα hr_pos)]
  have h1 : (n : ℝ) * ((t : ℝ) * (α * (r : ℝ))) ≤ (n : ℝ) * (n : ℝ) := by linarith only [ht_mul]
  exact le_of_mul_le_mul_left h1 hn_pos

/-! ### Greedy bin packing of a matching into `α`-bounded sub-matchings -/

private def binSum {V : Type} (B : List (Finset V)) : ℕ :=
  (B.map Finset.card).sum

private noncomputable def packGo {V : Type} (cap : ℝ) :
    List (Finset V) → List (Finset V) → List (List (Finset V))
  | cur, [] => [cur]
  | cur, e :: rest =>
    open Classical in
    if ((binSum cur + e.card : ℕ) : ℝ) ≤ cap then
      packGo cap (e :: cur) rest
    else
      cur :: packGo cap [e] rest

private lemma packGo_ne_nil {V : Type} (cap : ℝ) (cur rest : List (Finset V)) :
    packGo cap cur rest ≠ [] := by
  induction rest generalizing cur with
  | nil => simp [packGo]
  | cons e rest ih =>
    unfold packGo
    split_ifs
    · exact ih (e :: cur)
    · simp

private lemma packGo_flatten_perm {V : Type} (cap : ℝ) (cur rest : List (Finset V)) :
    (packGo cap cur rest).flatten.Perm (cur ++ rest) := by
  induction rest generalizing cur with
  | nil => simp [packGo]
  | cons e rest ih =>
    unfold packGo
    split_ifs
    · refine (ih (e :: cur)).trans ?_
      exact List.perm_middle.symm
    · simp only [List.flatten_cons]
      exact (List.Perm.append_left cur (ih [e]))

private lemma packGo_valid {V : Type} (cap : ℝ) (cur rest : List (Finset V))
    (hcur : cur.length = 1 ∨ (binSum cur : ℝ) ≤ cap) :
    ∀ B ∈ packGo cap cur rest, B.length = 1 ∨ (binSum B : ℝ) ≤ cap := by
  induction rest generalizing cur with
  | nil =>
    intro B hB
    simp only [packGo, List.mem_singleton] at hB
    exact hB ▸ hcur
  | cons e rest ih =>
    unfold packGo
    split_ifs with hle
    · apply ih (e :: cur)
      right
      have hsum : binSum (e :: cur) = e.card + binSum cur := rfl
      rw [hsum, Nat.add_comm]
      exact hle
    · intro B hB
      simp only [List.mem_cons] at hB
      rcases hB with rfl | hB
      · exact hcur
      · exact ih [e] (Or.inl rfl) B hB

private lemma packGo_head_sum_ge {V : Type} (cap : ℝ) (cur rest : List (Finset V)) :
    binSum cur ≤ binSum ((packGo cap cur rest).head (packGo_ne_nil cap cur rest)) := by
  induction rest generalizing cur with
  | nil => simp [packGo]
  | cons e rest ih =>
    unfold packGo
    split_ifs
    · have h := ih (e :: cur)
      have hsum : binSum (e :: cur) = e.card + binSum cur := rfl
      omega
    · simp

private lemma packGo_adj_gt {V : Type} (cap : ℝ) (cur rest : List (Finset V)) :
    ∀ (i : ℕ) (hi : i + 1 < (packGo cap cur rest).length),
      cap < ((binSum ((packGo cap cur rest)[i]) + binSum ((packGo cap cur rest)[i + 1]) : ℕ) : ℝ) := by
  induction rest generalizing cur with
  | nil =>
    intro i hi
    simp [packGo] at hi
  | cons e rest ih =>
    unfold packGo
    split_ifs with hle
    · exact ih (e :: cur)
    · push_neg at hle
      intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hhd := packGo_head_sum_ge cap [e] rest
        have hhead_eq : (packGo cap [e] rest).head (packGo_ne_nil cap [e] rest) =
            (packGo cap [e] rest)[0]'(by
              have := packGo_ne_nil cap [e] rest
              exact List.length_pos_of_ne_nil this) := by
          rw [List.head_eq_getElem]
        rw [hhead_eq] at hhd
        have he_sum : binSum [e] = e.card := by simp [binSum]
        rw [he_sum] at hhd
        have hreal : ((binSum cur + e.card : ℕ) : ℝ) ≤
            ((binSum cur + binSum ((packGo cap [e] rest)[0]'(by
              have := packGo_ne_nil cap [e] rest
              exact List.length_pos_of_ne_nil this)) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_le_add_left hhd (binSum cur))
        linarith only [hle, hreal]
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact ih [e] j (by simp only [List.length_cons] at hi; omega)

private lemma list_sum_pairs_le {α : Type} (L : List α) (f : α → ℕ) :
    ∑ j : Fin (L.length / 2), (f (L[2 * j.1]'(by omega)) + f (L[2 * j.1 + 1]'(by omega))) ≤
      (L.map f).sum := by
  have hlen : ∀ n : ℕ, ∀ L : List α, L.length = n →
      ∑ j : Fin (L.length / 2), (f (L[2 * j.1]'(by omega)) + f (L[2 * j.1 + 1]'(by omega))) ≤
        (L.map f).sum := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro L hL
      match L with
      | [] => simp
      | [a] => simp
      | a :: b :: t =>
        have htlen : t.length = n - 2 := by simp at hL; omega
        have hdiv : (a :: b :: t).length / 2 = t.length / 2 + 1 := by simp; omega
        have hstep := ih t.length (by simp at hL; omega) t rfl
        have hsplit : ∑ j : Fin ((a :: b :: t).length / 2),
              (f ((a :: b :: t)[2 * j.1]'(by omega)) +
               f ((a :: b :: t)[2 * j.1 + 1]'(by omega))) =
            (f a + f b) +
              ∑ j : Fin (t.length / 2),
                (f (t[2 * j.1]'(by omega)) + f (t[2 * j.1 + 1]'(by omega))) := by
          rw [← Equiv.sum_comp (finCongr hdiv.symm), Fin.sum_univ_succ]
          congr 1
        rw [hsplit]
        simp only [List.map_cons, List.sum_cons]
        omega
  exact hlen L.length L rfl

private lemma packGo_length_bound {V : Type} [Fintype V] [DecidableEq V]
    {α : ℝ} (hα : 0 < α) (hn : 0 < Fintype.card V)
    {M : Finset (Finset V)} (hM : IsMatching M) (e0 : Finset V) (rest : List (Finset V))
    (hperm : (e0 :: rest).Perm M.toList) :
    (((packGo (α * (Fintype.card V : ℝ)) [e0] rest).length - 1 : ℕ) : ℝ) ≤ 2 / α := by
  set n := Fintype.card V
  set cap : ℝ := α * (n : ℝ)
  set bins := packGo cap [e0] rest
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcap_pos : 0 < cap := mul_pos hα hn_pos
  set q := bins.length / 2
  have hsum_all : (bins.map binSum).sum ≤ n := by
    have hflat_perm : bins.flatten.Perm M.toList :=
      (packGo_flatten_perm cap [e0] rest).trans hperm
    have h1 : (bins.map binSum).sum = (bins.flatten.map Finset.card).sum := by
      simp only [binSum, List.map_flatten, List.sum_flatten, List.map_map]
      rfl
    rw [h1, (hflat_perm.map Finset.card).sum_eq]
    have h2 : (M.toList.map Finset.card).sum = ∑ e ∈ M, e.card := by
      rw [← List.sum_toFinset Finset.card (Finset.nodup_toList M)]
      congr 1
      ext x
      simp
    rw [h2, ← card_biUnion_matching hM]
    exact Finset.card_le_univ _
  have hpairs_le : ∑ j : Fin q,
      (binSum (bins[2 * j.1]'(by omega)) + binSum (bins[2 * j.1 + 1]'(by omega))) ≤ n :=
    le_trans (list_sum_pairs_le bins binSum) hsum_all
  have hpairs_real : ∑ j : Fin q,
      ((binSum (bins[2 * j.1]'(by omega)) + binSum (bins[2 * j.1 + 1]'(by omega)) : ℕ) : ℝ) ≤
        (n : ℝ) := by
    exact_mod_cast hpairs_le
  have hq_cap : (q : ℝ) * cap ≤ (n : ℝ) := by
    calc (q : ℝ) * cap
        = ∑ _j : Fin q, cap := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin q,
            ((binSum (bins[2 * j.1]'(by omega)) + binSum (bins[2 * j.1 + 1]'(by omega)) : ℕ) : ℝ) := by
          refine Finset.sum_le_sum (fun j _ =>
            le_of_lt (packGo_adj_gt cap [e0] rest (2 * j.1) (show 2 * j.1 + 1 < bins.length by omega)))
      _ ≤ (n : ℝ) := hpairs_real
  have hq_le : (q : ℝ) ≤ 1 / α := by
    rw [le_div_iff₀ hα]
    have hq_cap' : (q : ℝ) * (α * (n : ℝ)) ≤ (n : ℝ) := hq_cap
    have h1 : (n : ℝ) * ((q : ℝ) * α) ≤ (n : ℝ) * 1 := by linarith only [hq_cap']
    exact le_of_mul_le_mul_left h1 hn_pos
  have hlen_le : bins.length - 1 ≤ 2 * q := by omega
  have hlen_real : ((bins.length - 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hlen_le
  have h2q : 2 * (q : ℝ) ≤ 2 / α := by
    have : 2 * (1 / α) = 2 / α := by ring
    linarith only [hq_le, this]
  linarith only [hlen_real, h2q]

/-- Proposition 6.8 of Kang--Kelly--Kühn--Methuku--Osthus (Section 6.3, p. 17), corrected
with `0 < Fintype.card V`. -/
theorem prop68 : Prop68Fixed := by
  classical
  intro α hα V _ _ hn H hLin r hr hsize
  refine ⟨prop68_part1 hα hn hLin hr hsize, ?_⟩
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  -- Obtain an optimal proper colouring φ : {e // e ∈ H} → Fin m with m = chromaticIndex H
  have hne_col : {m : ℕ | ∃ φ : {e // e ∈ H} → Fin m, IsProperColouring H φ}.Nonempty := by
    refine ⟨Fintype.card {e // e ∈ H}, Fintype.equivFin {e // e ∈ H}, ?_⟩
    intro e f hne _
    exact (Fintype.equivFin {e // e ∈ H}).injective.ne hne
  set m := chromaticIndex H
  rcases Nat.sInf_mem hne_col with ⟨φ, hφ⟩
  -- Colour class as a Finset (Finset V)
  let cls : Fin m → Finset (Finset V) := fun c =>
    (Finset.univ.filter (fun e : {e // e ∈ H} => φ e = c)).image Subtype.val
  have hcls_sub : ∀ c, cls c ⊆ H := by
    intro c e he
    rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
    exact e'.2
  have hcls_match : ∀ c, IsMatching (cls c) := by
    intro c e he f hf hne
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    rcases Finset.mem_image.mp hf with ⟨f', hf', rfl⟩
    have hec : φ e' = c := (Finset.mem_filter.mp he').2
    have hfc : φ f' = c := (Finset.mem_filter.mp hf').2
    by_contra hinter
    exact hφ e' f' (fun h => hne (congrArg Subtype.val h)) hinter (hec.trans hfc.symm)
  have hcls_disj : ∀ c₁ c₂ : Fin m, c₁ ≠ c₂ → Disjoint (cls c₁) (cls c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨e1, he1', rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨e2, he2', hEq⟩
    have heSub : e1 = e2 := Subtype.ext hEq.symm
    subst heSub
    exact hne ((Finset.mem_filter.mp he1').2.symm.trans (Finset.mem_filter.mp he2').2)
  have hcls_cov : ∀ c, (cls c).biUnion id = cover H φ c := by
    intro c
    ext v
    simp only [cls, cover, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, id_eq]
    constructor
    · rintro ⟨e, ⟨e', he', rfl⟩, hve⟩
      exact ⟨e', he', hve⟩
    · rintro ⟨e', he', hve⟩
      exact ⟨e'.1, ⟨e', he', rfl⟩, hve⟩
  have hcls_card : ∀ c, (cls c).card = classCard H φ c := by
    intro c
    simp only [cls, classCard]
    exact Finset.card_image_of_injective _ Subtype.val_injective
  -- Partition colours into good and bad
  let bad : Finset (Fin m) :=
    Finset.univ.filter (fun c => ¬ (classCard H φ c ≤ 1 ∨ ((cover H φ c).card : ℝ) ≤ α * (n : ℝ)))
  have hbad_gt : ∀ c ∈ bad, α * (n : ℝ) < ((cover H φ c).card : ℝ) := by
    intro c hc
    have h := (Finset.mem_filter.mp hc).2
    push_neg at h
    exact h.2
  have hbad_nonempty : ∀ c ∈ bad, (cls c).Nonempty := by
    intro c hc
    have h := (Finset.mem_filter.mp hc).2
    push_neg at h
    rw [← Finset.card_pos, hcls_card c]
    omega
  -- Bound bad.card ≤ n / (α * r) via Part 1
  have hbad_le : (bad.card : ℝ) ≤ (n : ℝ) / (α * (r : ℝ)) := by
    let eBad := Fintype.equivFin {c : Fin m // c ∈ bad}
    let M : Fin bad.card → Finset (Finset V) := fun i => cls (eBad.symm (Fin.cast (by
      rw [Fintype.card_coe]) i)).1
    have h1 := prop68_part1 hα hn hLin hr hsize bad.card M
      (fun i => hcls_sub _)
      (fun i => hcls_match _)
      (fun i j hij => hcls_disj _ _ (fun hEq => hij (by
        have hSub : eBad.symm (Fin.cast (by rw [Fintype.card_coe]) i) =
            eBad.symm (Fin.cast (by rw [Fintype.card_coe]) j) := Subtype.ext hEq
        have hCast := eBad.symm.injective hSub
        exact Fin.ext (by simpa using congrArg Fin.val hCast))))
      (fun i => by
        rw [hcls_cov]
        exact le_of_lt (hbad_gt _ (eBad.symm _).2))
    exact h1
  -- For each bad colour c, pack (cls c).toList into bins
  have hlist_cons : ∀ c : {c : Fin m // c ∈ bad},
      ∃ (e0 : Finset V) (rest : List (Finset V)), (cls c.1).toList = e0 :: rest := by
    intro c
    have hne : (cls c.1).toList ≠ [] := by
      intro h
      have hcard : (cls c.1).card = 0 := by rw [← Finset.length_toList, h]; rfl
      have hpos := Finset.card_pos.mpr (hbad_nonempty c.1 c.2)
      omega
    cases h : (cls c.1).toList with
    | nil => exact absurd h hne
    | cons e0 rest => exact ⟨e0, rest, rfl⟩
  let bins : {c : Fin m // c ∈ bad} → List (List (Finset V)) := fun c =>
    let e0 := Classical.choose (hlist_cons c)
    let rest := Classical.choose (Classical.choose_spec (hlist_cons c))
    packGo (α * (n : ℝ)) [e0] rest
  have hbins_ne : ∀ c, (bins c).length ≥ 1 := fun c => by
    have := packGo_ne_nil (α * (n : ℝ)) [Classical.choose (hlist_cons c)]
      (Classical.choose (Classical.choose_spec (hlist_cons c)))
    exact List.length_pos_of_ne_nil this
  have hbins_perm : ∀ c, (bins c).flatten.Perm (cls c.1).toList := fun c => by
    have hspec := Classical.choose_spec (Classical.choose_spec (hlist_cons c))
    have h1 := packGo_flatten_perm (α * (n : ℝ)) [Classical.choose (hlist_cons c)]
      (Classical.choose (Classical.choose_spec (hlist_cons c)))
    exact h1.trans (List.Perm.of_eq hspec.symm)
  have hbins_valid : ∀ c (idx : Fin (bins c).length),
      ((bins c)[idx]).length = 1 ∨ (binSum ((bins c)[idx]) : ℝ) ≤ α * (n : ℝ) := fun c idx =>
    packGo_valid (α * (n : ℝ)) [Classical.choose (hlist_cons c)]
      (Classical.choose (Classical.choose_spec (hlist_cons c))) (Or.inl rfl)
      ((bins c)[idx]) (List.getElem_mem idx.2)
  have hbins_bound : ∀ c, (((bins c).length - 1 : ℕ) : ℝ) ≤ 2 / α := fun c => by
    have hspec := Classical.choose_spec (Classical.choose_spec (hlist_cons c))
    exact packGo_length_bound hα hn (hcls_match c.1)
      (Classical.choose (hlist_cons c))
      (Classical.choose (Classical.choose_spec (hlist_cons c)))
      (List.Perm.of_eq hspec.symm)
  -- Construct new colour type C = {c // c ∉ bad} ⊕ Σ c : {c // c ∈ bad}, Fin (bins c).length
  let C := {c : Fin m // c ∉ bad} ⊕ (Σ c : {c : Fin m // c ∈ bad}, Fin (bins c).length)
  let m' : ℕ := Fintype.card C
  have hm'_eq : m' = m + ∑ c ∈ bad.attach, ((bins c).length - 1) := by
    have hcardC : m' = Fintype.card {c : Fin m // c ∉ bad} +
        ∑ c : {c : Fin m // c ∈ bad}, (bins c).length := by
      simp [m', C, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    have hgood_card : Fintype.card {c : Fin m // c ∉ bad} + bad.card = m := by
      have h1 : Fintype.card {c : Fin m // c ∉ bad} = (Finset.univ.filter (fun c : Fin m => c ∉ bad)).card :=
        Fintype.card_subtype _
      rw [h1]
      have h2 := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin m)))
        (p := fun c => c ∈ bad)
      have h3 : (Finset.univ.filter (fun c : Fin m => c ∈ bad)).card = bad.card := by
        congr 1; ext c; simp
      rw [h3, Finset.card_univ, Fintype.card_fin] at h2
      omega
    have hsum_split : ∑ c : {c : Fin m // c ∈ bad}, (bins c).length =
        bad.card + ∑ c ∈ bad.attach, ((bins c).length - 1) := by
      have h1 : ∑ c : {c : Fin m // c ∈ bad}, (bins c).length =
          ∑ c ∈ bad.attach, (bins c).length := by
        congr 1
      rw [h1]
      have h2 : ∑ c ∈ bad.attach, (bins c).length =
          ∑ c ∈ bad.attach, (1 + ((bins c).length - 1)) := by
        refine Finset.sum_congr rfl (fun c _ => ?_)
        have := hbins_ne c
        omega
      rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_one]
    omega
  have hm'_le : (m' : ℝ) ≤ (m : ℝ) + 2 * (n : ℝ) / (α ^ 2 * (r : ℝ)) := by
    have hsum_le : (∑ c ∈ bad.attach, (((bins c).length - 1 : ℕ) : ℝ)) ≤
        (bad.card : ℝ) * (2 / α) := by
      calc (∑ c ∈ bad.attach, (((bins c).length - 1 : ℕ) : ℝ))
          ≤ ∑ _c ∈ bad.attach, (2 / α) := Finset.sum_le_sum (fun c _ => hbins_bound c)
        _ = (bad.card : ℝ) * (2 / α) := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    have hm'_real : (m' : ℝ) = (m : ℝ) + ∑ c ∈ bad.attach, (((bins c).length - 1 : ℕ) : ℝ) := by
      rw [hm'_eq, Nat.cast_add, Nat.cast_sum]
    have hmul_le : (bad.card : ℝ) * (2 / α) ≤ ((n : ℝ) / (α * (r : ℝ))) * (2 / α) :=
      mul_le_mul_of_nonneg_right hbad_le (by positivity)
    have hring : ((n : ℝ) / (α * (r : ℝ))) * (2 / α) = 2 * (n : ℝ) / (α ^ 2 * (r : ℝ)) := by
      field_simp
      ring
    linarith only [hm'_real, hsum_le, hmul_le, hring]
  -- For each edge e with φ e = c ∈ bad, locate the bin containing e.1
  have hmem_bin : ∀ (e : {e // e ∈ H}) (hc : φ e ∈ bad),
      ∃ idx : Fin (bins ⟨φ e, hc⟩).length, e.1 ∈ (bins ⟨φ e, hc⟩)[idx] := by
    intro e hc
    have he_cls : e.1 ∈ cls (φ e) :=
      Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have he_list : e.1 ∈ (cls (φ e)).toList := Finset.mem_toList.mpr he_cls
    have he_flat : e.1 ∈ (bins ⟨φ e, hc⟩).flatten := (hbins_perm ⟨φ e, hc⟩).mem_iff.mpr he_list
    rcases List.mem_flatten.mp he_flat with ⟨B, hB, heB⟩
    rcases List.mem_iff_getElem.mp hB with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, heB⟩
  let ψ : {e // e ∈ H} → C := fun e =>
    if hc : φ e ∈ bad then
      Sum.inr ⟨⟨φ e, hc⟩, Classical.choose (hmem_bin e hc)⟩
    else
      Sum.inl ⟨φ e, hc⟩
  have hψ_proper : IsProperColouringGen H ψ := by
    intro e f hne hinter hcol
    have hφeq : φ e = φ f := by
      by_cases he : φ e ∈ bad <;> by_cases hf : φ f ∈ bad
      · dsimp only [ψ] at hcol
        rw [dif_pos he, dif_pos hf] at hcol
        injection hcol with h1
        exact congrArg (fun p => p.1.1) h1
      · dsimp only [ψ] at hcol
        rw [dif_pos he, dif_neg hf] at hcol
        cases hcol
      · dsimp only [ψ] at hcol
        rw [dif_neg he, dif_pos hf] at hcol
        cases hcol
      · dsimp only [ψ] at hcol
        rw [dif_neg he, dif_neg hf] at hcol
        injection hcol with h1
        exact congrArg Subtype.val h1
    exact hφ e f hne hinter hφeq
  have hψ_bounded : IsAlphaBoundedGen α n H ψ := by
    intro col
    cases col with
    | inl c =>
      have hc_good : classCard H φ c.1 ≤ 1 ∨ ((cover H φ c.1).card : ℝ) ≤ α * (n : ℝ) := by
        have hnot : c.1 ∉ bad := c.2
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        exact hnot
      have hfilt_eq : Finset.univ.filter (fun e : {e // e ∈ H} => ψ e = Sum.inl c) =
          Finset.univ.filter (fun e : {e // e ∈ H} => φ e = c.1) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          by_cases he : φ e ∈ bad
          · dsimp only [ψ] at h; rw [dif_pos he] at h; cases h
          · dsimp only [ψ] at h; rw [dif_neg he] at h
            injection h with h1
            exact congrArg Subtype.val h1
        · intro h
          have he : φ e ∉ bad := h ▸ c.2
          dsimp only [ψ]; rw [dif_neg he]
          exact congrArg Sum.inl (Subtype.ext h)
      unfold classCardGen coverGen
      rw [hfilt_eq]
      exact hc_good
    | inr p =>
      rcases p with ⟨c, idx⟩
      set B : List (Finset V) := (bins c)[idx]
      have hsub_B : ∀ e : {e // e ∈ H}, ψ e = Sum.inr ⟨c, idx⟩ → e.1 ∈ B := by
        intro e h
        by_cases he : φ e ∈ bad
        · dsimp only [ψ] at h
          rw [dif_pos he] at h
          injection h with h1
          have hc_eq : (⟨φ e, he⟩ : {x : Fin m // x ∈ bad}) = c := congrArg Sigma.fst h1
          have hspec := Classical.choose_spec (hmem_bin e he)
          subst hc_eq
          have hidx_eq : Classical.choose (hmem_bin e he) = idx := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
          rw [hidx_eq] at hspec
          exact hspec
        · dsimp only [ψ] at h; rw [dif_neg he] at h; cases h
      rcases hbins_valid c idx with hlen1 | hsum_le
      · left
        unfold classCardGen
        rw [Finset.card_le_one]
        intro e1 he1 e2 he2
        have h1 : e1.1 ∈ B := hsub_B e1 (Finset.mem_filter.mp he1).2
        have h2 : e2.1 ∈ B := hsub_B e2 (Finset.mem_filter.mp he2).2
        rcases List.length_eq_one.mp hlen1 with ⟨x, hx⟩
        have hB_eq : B = [x] := hx
        rw [hB_eq, List.mem_singleton] at h1 h2
        exact Subtype.ext (h1.trans h2.symm)
      · right
        unfold coverGen
        set S := Finset.univ.filter (fun e : {e // e ∈ H} => ψ e = Sum.inr ⟨c, idx⟩)
        have hcard_le : (S.biUnion (fun e => e.1)).card ≤ binSum B := by
          have h1 : (S.biUnion (fun e => e.1)).card ≤ ∑ e ∈ S, e.1.card := Finset.card_biUnion_le
          have hnodup : B.Nodup := by
            have hflat_nodup : (bins c).flatten.Nodup :=
              (hbins_perm c).nodup_iff.mpr (Finset.nodup_toList _)
            exact (List.nodup_flatten.mp hflat_nodup).1 B (List.getElem_mem idx.2)
          have hsub_toFinset : S.image Subtype.val ⊆ B.toFinset := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
            exact List.mem_toFinset.mpr (hsub_B e (Finset.mem_filter.mp he).2)
          have h2 : ∑ e ∈ S, e.1.card = ∑ x ∈ S.image Subtype.val, x.card :=
            (Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)).symm
          have h3 : ∑ x ∈ S.image Subtype.val, x.card ≤ ∑ x ∈ B.toFinset, x.card :=
            Finset.sum_le_sum_of_subset hsub_toFinset
          have h4 : ∑ x ∈ B.toFinset, x.card = binSum B := by
            unfold binSum
            rw [List.sum_toFinset _ hnodup]
          omega
        have hcard_real : ((S.biUnion (fun e => e.1)).card : ℝ) ≤ (binSum B : ℝ) := by
          exact_mod_cast hcard_le
        linarith only [hcard_real, hsum_le]
  -- Transport ψ along Fintype.equivFin C : C ≃ Fin m'
  let eqv : C ≃ Fin m' := Fintype.equivFin C
  let φ' : {e // e ∈ H} → Fin m' := fun e => eqv (ψ e)
  refine ⟨m', hm'_le, φ', ?_, ?_⟩
  · intro e f hne hinter hcol
    exact hψ_proper e f hne hinter (eqv.injective hcol)
  · intro k
    have h := hψ_bounded (eqv.symm k)
    have hfilt : Finset.univ.filter (fun e : {e // e ∈ H} => φ' e = k) =
        Finset.univ.filter (fun e : {e // e ∈ H} => ψ e = eqv.symm k) := by
      ext e
      simp only [φ', Finset.mem_filter, Finset.mem_univ, true_and]
      exact eqv.apply_eq_iff_eq_symm_apply
    unfold classCard cover
    unfold classCardGen coverGen at h
    rw [hfilt]
    exact h

end ErdosFaberLovasz.Impl.Thm61Fixed.Prop68
