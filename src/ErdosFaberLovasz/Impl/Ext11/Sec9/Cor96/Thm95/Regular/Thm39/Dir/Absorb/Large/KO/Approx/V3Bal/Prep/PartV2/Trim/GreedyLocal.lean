import Mathlib

/-!
# Combinatorial Greedy Engines for `V3_BAL_PREP_PART_V2_TRIM`

1. `exists_inj_choice_fin`: chooses globally pairwise-distinct representatives from a family
   of `N` sets each of cardinality `≥ N` (used for globally distinct bridge vertices in `H_bridge`).
2. `equitable_padding_fin`: pads each of `rp` bad sets in a half-cluster `U` to exact size
   `B_max` while capping how often any vertex `v ∈ U` is chosen as padding.
3. `greedy_assign_edges`: two-level (local + global) degree-capped greedy edge assignment
   across `rp` slices, avoiding an initial forbidden edge set `used0`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.GreedyLocal

open scoped BigOperators

section GlobalBridgePicker

variable {V : Type} [DecidableEq V]

lemma exists_inj_choice_fin {N : ℕ} (S : Fin N → Finset V)
    (hS : ∀ t : Fin N, N ≤ (S t).card) :
    ∃ f : Fin N → V, (∀ t, f t ∈ S t) ∧ Function.Injective f := by
  classical
  have haux : ∀ k : ℕ, (hk : k ≤ N) →
      ∃ f : Fin k → V,
        (∀ t : Fin k, f t ∈ S ⟨t.1, by omega⟩) ∧
        Function.Injective f := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
    | succ k ih =>
      intro hk
      obtain ⟨f, hf_mem, hf_inj⟩ := ih (by omega)
      let used : Finset V := Finset.univ.image f
      have hused_le : used.card ≤ k := by
        calc used.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by simp
      have hS_ge : N ≤ (S ⟨k, hk⟩).card := hS ⟨k, hk⟩
      have hdiff_pos : 0 < (S ⟨k, hk⟩ \ used).card := by
        have := Finset.le_card_sdiff used (S ⟨k, hk⟩)
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hdiff_pos
      have hvS : v ∈ S ⟨k, hk⟩ := (Finset.mem_sdiff.mp hv).1
      have hv_not : v ∉ used := (Finset.mem_sdiff.mp hv).2
      let f' : Fin (k + 1) → V := fun t => if h : t.1 < k then f ⟨t.1, h⟩ else v
      refine ⟨f', ?_, ?_⟩
      · intro t
        dsimp only [f']
        split_ifs with ht
        · exact hf_mem ⟨t.1, ht⟩
        · have ht_eq : (⟨t.1, by omega⟩ : Fin N) = ⟨k, hk⟩ := Fin.ext (show t.1 = k by omega)
          rw [ht_eq]; exact hvS
      · intro a b hab
        dsimp only [f'] at hab
        split_ifs at hab with ha hb hb
        · have := hf_inj hab
          exact Fin.ext (by simpa using congrArg Fin.val this)
        · exfalso
          exact hv_not (Finset.mem_image.mpr ⟨⟨a.1, ha⟩, Finset.mem_univ _, hab⟩)
        · exfalso
          exact hv_not (Finset.mem_image.mpr ⟨⟨b.1, hb⟩, Finset.mem_univ _, hab.symm⟩)
        · ext; omega
  exact haux N le_rfl

end GlobalBridgePicker

section EquitablePadding

variable {V : Type} [DecidableEq V]

lemma equitable_padding_fin {rp B_max m_avail : ℕ} (hm_pos : 0 < m_avail)
    (U : Finset V) (B : Fin rp → Finset V)
    (active : Fin rp → Prop) [DecidablePred active]
    (load0 : V → ℕ)
    (hload0_cap : ∀ v ∈ U, load0 v ≤ (rp * B_max) / m_avail + 1)
    (hload0_sum : ∑ v ∈ U, load0 v +
      (Finset.univ.filter (fun i : Fin rp => active i)).card * B_max ≤ rp * B_max)
    (hB_le : ∀ i : Fin rp, active i → (U ∩ B i).card ≤ B_max)
    (hU_ge : B_max + m_avail ≤ U.card) :
    ∃ P : Fin rp → Finset V,
      (∀ i : Fin rp, ¬ active i → P i = ∅) ∧
      (∀ i : Fin rp, P i ⊆ U \ B i) ∧
      (∀ i : Fin rp, active i → (U ∩ B i).card + (P i).card = B_max) ∧
      (∀ v ∈ U, load0 v + (Finset.univ.filter (fun i : Fin rp => v ∈ P i)).card ≤
        (rp * B_max) / m_avail + 1) := by
  classical
  let cap : ℕ := (rp * B_max) / m_avail + 1
  have haux : ∀ k : ℕ, (hk : k ≤ rp) →
      ∃ P : Fin k → Finset V,
        (∀ i : Fin k, ¬ active ⟨i.1, by omega⟩ → P i = ∅) ∧
        (∀ i : Fin k, P i ⊆ U \ B ⟨i.1, by omega⟩) ∧
        (∀ i : Fin k, active ⟨i.1, by omega⟩ → (U ∩ B ⟨i.1, by omega⟩).card + (P i).card = B_max) ∧
        (∀ v ∈ U, load0 v + (Finset.univ.filter (fun i : Fin k => v ∈ P i)).card ≤ cap) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun v hv => by simpa using hload0_cap v hv⟩
    | succ k ih =>
      intro hk
      obtain ⟨P, hP_inact, hP_sub, hP_card, hP_cap⟩ := ih (by omega)
      let i0 : Fin rp := ⟨k, hk⟩
      by_cases hact : active i0
      · let Sat : Finset V := U.filter (fun v =>
          cap ≤ load0 v + (Finset.univ.filter (fun i : Fin k => v ∈ P i)).card)
        have hSat_lt : Sat.card < m_avail := by
          have hsum_ge : Sat.card * cap ≤
              ∑ v ∈ U, (load0 v + (Finset.univ.filter (fun i : Fin k => v ∈ P i)).card) := by
            calc Sat.card * cap
                = ∑ _v ∈ Sat, cap := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ v ∈ Sat, (load0 v + (Finset.univ.filter (fun i : Fin k => v ∈ P i)).card) :=
                  Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
              _ ≤ ∑ v ∈ U, (load0 v + (Finset.univ.filter (fun i : Fin k => v ∈ P i)).card) :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          have hsum_eq : ∑ v ∈ U, (Finset.univ.filter (fun i : Fin k => v ∈ P i)).card =
              ∑ i : Fin k, (P i).card := by
            simp_rw [Finset.card_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [← Finset.card_filter]
            congr 1
            ext v
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun hv => ⟨(Finset.mem_sdiff.mp (hP_sub i hv)).1, hv⟩⟩
          have hsum_le : ∑ i : Fin k, (P i).card ≤
              (Finset.univ.filter (fun i : Fin rp => active i)).card * B_max := by
            have hle_act : ∑ i : Fin k, (P i).card ≤
                ∑ i ∈ Finset.univ.filter (fun i : Fin k => active ⟨i.1, by omega⟩), B_max := by
              rw [← Finset.sum_filter_of_ne (p := fun i : Fin k => active ⟨i.1, by omega⟩)]
              · exact Finset.sum_le_sum (fun i hi => by
                  have := hP_card i (Finset.mem_filter.mp hi).2; omega)
              · intro i _ hne
                by_contra hna
                exact hne (by rw [hP_inact i hna, Finset.card_empty])
            have hcnt_le : (Finset.univ.filter (fun i : Fin k => active ⟨i.1, by omega⟩)).card ≤
                (Finset.univ.filter (fun i : Fin rp => active i)).card := by
              refine Finset.card_le_card_of_injOn (fun i : Fin k => (⟨i.1, by omega⟩ : Fin rp))
                (fun i hi => by simpa using hi)
                (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
            calc ∑ i : Fin k, (P i).card
                ≤ (Finset.univ.filter (fun i : Fin k => active ⟨i.1, by omega⟩)).card * B_max := by
                  simpa [Finset.sum_const, smul_eq_mul] using hle_act
              _ ≤ (Finset.univ.filter (fun i : Fin rp => active i)).card * B_max :=
                  Nat.mul_le_mul_right B_max hcnt_le
          have hmul_lt : rp * B_max < m_avail * cap := by
            dsimp only [cap]
            have hdiv := Nat.div_add_mod (rp * B_max) m_avail
            have hmod := Nat.mod_lt (rp * B_max) hm_pos
            nlinarith
          have htot : ∑ v ∈ U, (load0 v + (Finset.univ.filter (fun i : Fin k => v ∈ P i)).card) ≤
              rp * B_max := by
            rw [Finset.sum_add_distrib, hsum_eq]
            omega
          have h1 : Sat.card * cap < m_avail * cap := by omega
          exact lt_of_mul_lt_mul_right h1 (Nat.zero_le cap)
        let need : ℕ := B_max - (U ∩ B i0).card
        have havail_ge : need ≤ ((U \ B i0) \ Sat).card := by
          have h1 : (U \ B i0).card = U.card - (U ∩ B i0).card := by
            rw [← Finset.sdiff_inter_self_left, Finset.card_sdiff Finset.inter_subset_left]
          have h2 := Finset.le_card_sdiff Sat (U \ B i0)
          omega
        obtain ⟨Pk, hPk_sub, hPk_card⟩ := Finset.exists_subset_card_eq havail_ge
        let P' : Fin (k + 1) → Finset V := fun i => if h : i.1 < k then P ⟨i.1, h⟩ else Pk
        refine ⟨P', ?_, ?_, ?_, ?_⟩
        · intro i hna
          dsimp only [P']
          split_ifs with hi
          · exact hP_inact ⟨i.1, hi⟩ hna
          · exfalso
            have hi_eq : (⟨i.1, by omega⟩ : Fin rp) = i0 := by ext; simp [i0]; omega
            exact hna (hi_eq ▸ hact)
        · intro i
          dsimp only [P']
          split_ifs with hi
          · exact hP_sub ⟨i.1, hi⟩
          · have hi_eq : (⟨i.1, by omega⟩ : Fin rp) = i0 := Fin.ext (by simp [i0]; omega)
            rw [hi_eq]; exact hPk_sub.trans Finset.sdiff_subset
        · intro i _
          dsimp only [P']
          split_ifs with hi
          · exact hP_card ⟨i.1, hi⟩ (by assumption)
          · have hi_eq : (⟨i.1, by omega⟩ : Fin rp) = i0 := Fin.ext (by simp [i0]; omega)
            have hB0 : (U ∩ B i0).card ≤ B_max := hB_le i0 hact
            rw [hi_eq, hPk_card]
            dsimp only [need]
            omega
        · intro v hv
          have hsplit : (Finset.univ.filter (fun i : Fin (k + 1) => v ∈ P' i)).card =
              (Finset.univ.filter (fun i : Fin k => v ∈ P i)).card + (if v ∈ Pk then 1 else 0) := by
            simp_rw [Finset.card_filter]
            rw [Fin.sum_univ_castSucc]
            congr 1
            · refine Finset.sum_congr rfl (fun i _ => ?_)
              simp [P', i.2]
            · simp [P']
          rw [hsplit]
          by_cases hvPk : v ∈ Pk
          · rw [if_pos hvPk]
            have hv_not_Sat : v ∉ Sat := (Finset.mem_sdiff.mp (hPk_sub hvPk)).2
            simp only [Sat, Finset.mem_filter, hv, true_and, not_le] at hv_not_Sat
            omega
          · rw [if_neg hvPk, add_zero]
            exact hP_cap v hv
      · let P' : Fin (k + 1) → Finset V := fun i => if h : i.1 < k then P ⟨i.1, h⟩ else ∅
        refine ⟨P', ?_, ?_, ?_, ?_⟩
        · intro i hna
          dsimp only [P']
          split_ifs with hi
          · exact hP_inact ⟨i.1, hi⟩ hna
          · rfl
        · intro i
          dsimp only [P']
          split_ifs with hi
          · exact hP_sub ⟨i.1, hi⟩
          · exact Finset.empty_subset _
        · intro i ha
          dsimp only [P']
          split_ifs with hi
          · exact hP_card ⟨i.1, hi⟩ ha
          · exfalso
            have hi_eq : (⟨i.1, by omega⟩ : Fin rp) = i0 := by ext; simp [i0]; omega
            exact hact (hi_eq ▸ ha)
        · intro v hv
          have hsplit : (Finset.univ.filter (fun i : Fin (k + 1) => v ∈ P' i)).card =
              (Finset.univ.filter (fun i : Fin k => v ∈ P i)).card := by
            simp_rw [Finset.card_filter]
            rw [Fin.sum_univ_castSucc]
            have hlast : (if v ∈ P' (Fin.last k) then 1 else 0) = 0 := by simp [P']
            rw [hlast, add_zero]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp [P', i.2]
          rw [hsplit]
          exact hP_cap v hv
  exact haux rp le_rfl

end EquitablePadding

section GreedyEdgeAssign

variable {V : Type} [DecidableEq V]

/-- Single-slice greedy edge picker: for a fixed vertex list `L` (nodup), picks `kap` edges
`(v, y) ∈ H_avail` for each `v ∈ L` with `y ∈ T`, capping local in-degree at `C_loc` and
global in-degree (including `glob_prev`) at `C_glob`. -/
private lemma greedy_assign_single_slice
    {kap C_loc C_glob N_trim : ℕ} (hCloc : 0 < C_loc) (hCglob : 0 < C_glob)
    (H_avail glob_prev : Finset (V × V)) (S T : Finset V)
    (hS_le : S.card ≤ N_trim)
    (hglob_cap : ∀ y : V, (glob_prev.filter (fun e => e.2 = y)).card ≤ C_glob)
    (hglob_total : glob_prev.card + N_trim * kap ≤ (glob_prev.card + N_trim * kap))
    {M_glob : ℕ} (hM_glob : glob_prev.card + N_trim * kap ≤ M_glob)
    (hdeg : ∀ v ∈ S, (N_trim * kap) / C_loc + M_glob / C_glob + kap ≤
      (H_avail.filter (fun e => e.1 = v ∧ e.2 ∈ T)).card) :
    ∃ E : Finset (V × V),
      E ⊆ H_avail ∧
      (∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ T) ∧
      (∀ v ∈ S, (E.filter (fun e => e.1 = v)).card = kap) ∧
      (∀ y : V, (E.filter (fun e => e.2 = y)).card ≤ C_loc) ∧
      (∀ y : V, ((glob_prev ∪ E).filter (fun e => e.2 = y)).card ≤ C_glob) ∧
      E.card = S.card * kap := by
  classical
  have _ := hglob_total
  generalize hS_eq : S.card = s_card
  induction s_card generalizing S with
  | zero =>
    have hS_emp : S = ∅ := Finset.card_eq_zero.mp hS_eq
    subst hS_emp
    refine ⟨∅, Finset.empty_subset _, by simp, by simp, by simp, ?_, by simp⟩
    intro y; simpa using hglob_cap y
  | succ m ih =>
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvS⟩ := hSne
    let S' := S.erase v
    have hS'_card : S'.card = m := by rw [Finset.card_erase_of_mem hvS, hS_eq]; omega
    have hS'_sub : S' ⊆ S := Finset.erase_subset v S
    obtain ⟨E', hE'_sub, hE'_mem, hE'_deg, hE'_loc, hE'_glob, hE'_card⟩ :=
      ih S' (by omega) (fun u hu => hdeg u (hS'_sub hu)) hS'_card
    let SatLoc : Finset V := T.filter (fun y => C_loc ≤ (E'.filter (fun e => e.2 = y)).card)
    let SatGlob : Finset V := T.filter (fun y =>
      C_glob ≤ ((glob_prev ∪ E').filter (fun e => e.2 = y)).card)
    have hSatLoc_le : SatLoc.card ≤ (N_trim * kap) / C_loc := by
      rw [Nat.le_div_iff_mul_le hCloc]
      calc SatLoc.card * C_loc
          = ∑ _y ∈ SatLoc, C_loc := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ SatLoc, (E'.filter (fun e => e.2 = y)).card :=
            Finset.sum_le_sum (fun y hy => (Finset.mem_filter.mp hy).2)
        _ = (E'.filter (fun e => e.2 ∈ SatLoc)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext e
              simp only [Finset.mem_biUnion, Finset.mem_filter]
              exact ⟨fun ⟨y, hy, he, hye⟩ => ⟨he, hye ▸ hy⟩, fun ⟨he, hy⟩ => ⟨e.2, hy, he, rfl⟩⟩
            · intro y₁ _ y₂ _ hne; rw [Finset.disjoint_left]
              intro e he1 he2; exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
        _ ≤ E'.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ N_trim * kap := by rw [hE'_card]; exact Nat.mul_le_mul_right kap (by omega)
    have hSatGlob_le : SatGlob.card ≤ M_glob / C_glob := by
      rw [Nat.le_div_iff_mul_le hCglob]
      calc SatGlob.card * C_glob
          = ∑ _y ∈ SatGlob, C_glob := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ SatGlob, ((glob_prev ∪ E').filter (fun e => e.2 = y)).card :=
            Finset.sum_le_sum (fun y hy => (Finset.mem_filter.mp hy).2)
        _ = ((glob_prev ∪ E').filter (fun e => e.2 ∈ SatGlob)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext e
              simp only [Finset.mem_biUnion, Finset.mem_filter]
              exact ⟨fun ⟨y, hy, he, hye⟩ => ⟨he, hye ▸ hy⟩, fun ⟨he, hy⟩ => ⟨e.2, hy, he, rfl⟩⟩
            · intro y₁ _ y₂ _ hne; rw [Finset.disjoint_left]
              intro e he1 he2; exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
        _ ≤ (glob_prev ∪ E').card := Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ glob_prev.card + E'.card := Finset.card_union_le _ _
        _ ≤ M_glob := by
            have : E'.card ≤ N_trim * kap := by
              rw [hE'_card]; exact Nat.mul_le_mul_right kap (by omega)
            omega
    let Cand : Finset (V × V) := H_avail.filter (fun e =>
      e.1 = v ∧ e.2 ∈ T ∧ e.2 ∉ SatLoc ∧ e.2 ∉ SatGlob)
    have hCand_ge : kap ≤ Cand.card := by
      have htot := hdeg v hvS
      have hsub_union : H_avail.filter (fun e => e.1 = v ∧ e.2 ∈ T) ⊆
          Cand ∪ (SatLoc.image (fun y => (v, y))) ∪ (SatGlob.image (fun y => (v, y))) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heH, rfl, heT⟩
        by_cases h1 : e.2 ∈ SatLoc
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨e.2, h1, Prod.ext rfl rfl⟩))
        · by_cases h2 : e.2 ∈ SatGlob
          · exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨e.2, h2, Prod.ext rfl rfl⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨heH, rfl, heT, h1, h2⟩))
      have hcard_le : (H_avail.filter (fun e => e.1 = v ∧ e.2 ∈ T)).card ≤
          Cand.card + SatLoc.card + SatGlob.card := by
        calc (H_avail.filter (fun e => e.1 = v ∧ e.2 ∈ T)).card
            ≤ (Cand ∪ SatLoc.image (fun y => (v, y)) ∪ SatGlob.image (fun y => (v, y))).card :=
              Finset.card_le_card hsub_union
          _ ≤ (Cand ∪ SatLoc.image (fun y => (v, y))).card + (SatGlob.image (fun y => (v, y))).card :=
              Finset.card_union_le _ _
          _ ≤ Cand.card + (SatLoc.image (fun y => (v, y))).card + (SatGlob.image (fun y => (v, y))).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ Cand.card + SatLoc.card + SatGlob.card := by
              have h1 := Finset.card_image_le (s := SatLoc) (f := fun y => (v, y))
              have h2 := Finset.card_image_le (s := SatGlob) (f := fun y => (v, y))
              omega
      omega
    obtain ⟨Ev, hEv_sub, hEv_card⟩ := Finset.exists_subset_card_eq hCand_ge
    have hEv_disj : Disjoint E' Ev := by
      rw [Finset.disjoint_left]
      intro e heE' heEv
      have h1 : e.1 ∈ S' := (hE'_mem e heE').1
      have h2 : e.1 = v := (Finset.mem_filter.mp (hEv_sub heEv)).2.1
      rw [h2] at h1
      exact (Finset.mem_erase.mp h1).1 rfl
    refine ⟨E' ∪ Ev, Finset.union_subset hE'_sub (hEv_sub.trans (Finset.filter_subset _ _)),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact ⟨hS'_sub (hE'_mem e he).1, (hE'_mem e he).2⟩
      · rcases Finset.mem_filter.mp (hEv_sub he) with ⟨_, rfl, heT, _, _⟩
        exact ⟨hvS, heT⟩
    · intro u hu
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (hEv_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      by_cases huv : u = v
      · subst huv
        have hE'0 : E'.filter (fun e => e.1 = u) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.not_mem_empty, iff_false, not_and]
          intro he1 he2
          have h1 := (hE'_mem e he1).1
          rw [he2] at h1
          exact (Finset.mem_erase.mp h1).1 rfl
        have hEv_all : Ev.filter (fun e => e.1 = u) = Ev := by
          ext e; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro he; exact (Finset.mem_filter.mp (hEv_sub he)).2.1
        rw [hE'0, Finset.card_empty, zero_add, hEv_all, hEv_card]
      · have hEv0 : Ev.filter (fun e => e.1 = u) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.not_mem_empty, iff_false, not_and]
          intro he1 he2
          exact huv (he2.symm.trans (Finset.mem_filter.mp (hEv_sub he1)).2.1)
        rw [hEv0, Finset.card_empty, add_zero]
        exact hE'_deg u (Finset.mem_erase.mpr ⟨huv, hu⟩)
    · intro y
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (hEv_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      by_cases hy : (Ev.filter (fun e => e.2 = y)).Nonempty
      · obtain ⟨e0, he0⟩ := hy
        have hEv_le1 : (Ev.filter (fun e => e.2 = y)).card ≤ 1 := by
          have hsub : Ev.filter (fun e => e.2 = y) ⊆ {(v, y)} := by
            intro e he
            have he1 := (Finset.mem_filter.mp (hEv_sub (Finset.mem_filter.mp he).1)).2.1
            have he2 := (Finset.mem_filter.mp he).2
            exact Finset.mem_singleton.mpr (Prod.ext he1 he2)
          exact (Finset.card_le_card hsub).trans (by simp)
        have hCand0 := Finset.mem_filter.mp (hEv_sub (Finset.mem_filter.mp he0).1)
        have hy_eq : e0.2 = y := (Finset.mem_filter.mp he0).2
        have hyT : y ∈ T := hy_eq ▸ hCand0.2.2.1
        have hy_not_loc : y ∉ SatLoc := hy_eq ▸ hCand0.2.2.2.1
        simp only [SatLoc, Finset.mem_filter, hyT, true_and, not_le] at hy_not_loc
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hy, Finset.card_empty, add_zero]
        exact hE'_loc y
    · intro y
      have hunion : glob_prev ∪ (E' ∪ Ev) = (glob_prev ∪ E') ∪ Ev := by
        rw [Finset.union_assoc]
      rw [hunion, Finset.filter_union]
      have hcard_le : (((glob_prev ∪ E').filter (fun e => e.2 = y)) ∪
          (Ev.filter (fun e => e.2 = y))).card ≤
          ((glob_prev ∪ E').filter (fun e => e.2 = y)).card +
          (Ev.filter (fun e => e.2 = y)).card := Finset.card_union_le _ _
      by_cases hy : (Ev.filter (fun e => e.2 = y)).Nonempty
      · obtain ⟨e0, he0⟩ := hy
        have hEv_le1 : (Ev.filter (fun e => e.2 = y)).card ≤ 1 := by
          have hsub : Ev.filter (fun e => e.2 = y) ⊆ {(v, y)} := by
            intro e he
            have he1 := (Finset.mem_filter.mp (hEv_sub (Finset.mem_filter.mp he).1)).2.1
            have he2 := (Finset.mem_filter.mp he).2
            exact Finset.mem_singleton.mpr (Prod.ext he1 he2)
          exact (Finset.card_le_card hsub).trans (by simp)
        have hCand0 := Finset.mem_filter.mp (hEv_sub (Finset.mem_filter.mp he0).1)
        have hy_eq : e0.2 = y := (Finset.mem_filter.mp he0).2
        have hyT : y ∈ T := hy_eq ▸ hCand0.2.2.1
        have hy_not_glob : y ∉ SatGlob := hy_eq ▸ hCand0.2.2.2.2
        simp only [SatGlob, Finset.mem_filter, hyT, true_and, not_le] at hy_not_glob
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hy, Finset.union_empty]
        exact hE'_glob y
    · rw [Finset.card_union_of_disjoint hEv_disj, hE'_card, hEv_card]
      ring

/-- Multi-slice greedy edge assignment across `Fin rp` slices, pairwise disjoint and disjoint
from `used0`, with per-slice in-degree cap `C_loc` and global in-degree cap `C_glob`. -/
lemma greedy_assign_edges
    {rp kap C_loc C_glob N_trim T_prev D_used0 : ℕ}
    (hCloc : 0 < C_loc) (hCglob : 0 < C_glob)
    (H used0 : Finset (V × V))
    (S T : Fin rp → Finset V)
    (hS_le : ∀ i : Fin rp, (S i).card ≤ N_trim)
    (hfreq : ∀ i : Fin rp, ∀ v ∈ S i,
      (Finset.univ.filter (fun i' : Fin rp => i'.1 < i.1 ∧ v ∈ S i')).card ≤ T_prev)
    (hused0_deg : ∀ i : Fin rp, ∀ v ∈ S i,
      (used0.filter (fun e => e.1 = v)).card ≤ D_used0)
    (hH_deg : ∀ i : Fin rp, ∀ v ∈ S i,
      T_prev * kap + D_used0 + (N_trim * kap) / C_loc + (rp * N_trim * kap) / C_glob + kap ≤
        (H.filter (fun e => e.1 = v ∧ e.2 ∈ T i)).card) :
    ∃ E : Fin rp → Finset (V × V),
      (∀ i, E i ⊆ H) ∧
      (∀ i, Disjoint (E i) used0) ∧
      (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
      (∀ i, ∀ e ∈ E i, e.1 ∈ S i ∧ e.2 ∈ T i) ∧
      (∀ i, ∀ v ∈ S i, ((E i).filter (fun e => e.1 = v)).card = kap) ∧
      (∀ i, ∀ y : V, ((E i).filter (fun e => e.2 = y)).card ≤ C_loc) ∧
      (∀ y : V, ((Finset.univ.biUnion E).filter (fun e => e.2 = y)).card ≤ C_glob) := by
  classical
  have haux : ∀ k : ℕ, (hk : k ≤ rp) →
      ∃ E : Fin k → Finset (V × V),
        (∀ i, E i ⊆ H) ∧
        (∀ i, Disjoint (E i) used0) ∧
        (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
        (∀ i, ∀ e ∈ E i, e.1 ∈ S ⟨i.1, by omega⟩ ∧ e.2 ∈ T ⟨i.1, by omega⟩) ∧
        (∀ i, ∀ v ∈ S ⟨i.1, by omega⟩, ((E i).filter (fun e => e.1 = v)).card = kap) ∧
        (∀ i, ∀ y : V, ((E i).filter (fun e => e.2 = y)).card ≤ C_loc) ∧
        (∀ y : V, ((Finset.univ.biUnion E).filter (fun e => e.2 = y)).card ≤ C_glob) ∧
        (Finset.univ.biUnion E).card ≤ k * (N_trim * kap) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun _ => by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨E, hE_sub, hE_used0, hE_disj, hE_mem, hE_deg, hE_loc, hE_glob, hE_card⟩ :=
        ih (by omega)
      let i0 : Fin rp := ⟨k, hk⟩
      let glob_prev : Finset (V × V) := Finset.univ.biUnion E
      let H_avail : Finset (V × V) := (H \ used0) \ glob_prev
      have hM_glob : glob_prev.card + N_trim * kap ≤ rp * N_trim * kap := by
        dsimp only [glob_prev]
        have h1 : k * (N_trim * kap) + N_trim * kap = (k + 1) * (N_trim * kap) := by ring
        have h2 : (k + 1) * (N_trim * kap) ≤ rp * (N_trim * kap) :=
          Nat.mul_le_mul_right _ hk
        have h3 : rp * (N_trim * kap) = rp * N_trim * kap := by ring
        omega
      have hdeg_avail : ∀ v ∈ S i0,
          (N_trim * kap) / C_loc + (rp * N_trim * kap) / C_glob + kap ≤
            (H_avail.filter (fun e => e.1 = v ∧ e.2 ∈ T i0)).card := by
        intro v hv
        have hsub : H.filter (fun e => e.1 = v ∧ e.2 ∈ T i0) ⊆
            H_avail.filter (fun e => e.1 = v ∧ e.2 ∈ T i0) ∪
            used0.filter (fun e => e.1 = v) ∪
            glob_prev.filter (fun e => e.1 = v) := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heH, he1, heT⟩
          by_cases h1 : e ∈ used0
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨h1, he1⟩))
          · by_cases h2 : e ∈ glob_prev
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, he1⟩)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨heH, h1⟩, h2⟩, he1, heT⟩))
        have hglob_v : (glob_prev.filter (fun e => e.1 = v)).card ≤ T_prev * kap := by
          have hsub_g : glob_prev.filter (fun e => e.1 = v) ⊆
              (Finset.univ.filter (fun i' : Fin k => v ∈ S ⟨i'.1, by omega⟩)).biUnion
                (fun i' => (E i').filter (fun e => e.1 = v)) := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heG, he1⟩
            rcases Finset.mem_biUnion.mp heG with ⟨i', _, heEi'⟩
            refine Finset.mem_biUnion.mpr ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              Finset.mem_filter.mpr ⟨heEi', he1⟩⟩
            rw [← he1]; exact (hE_mem i' e heEi').1
          have hcnt : (Finset.univ.filter (fun i' : Fin k => v ∈ S ⟨i'.1, by omega⟩)).card ≤
              T_prev := by
            have hinj : (Finset.univ.filter (fun i' : Fin k => v ∈ S ⟨i'.1, by omega⟩)).card ≤
                (Finset.univ.filter (fun i' : Fin rp => i'.1 < i0.1 ∧ v ∈ S i')).card := by
              refine Finset.card_le_card_of_injOn (fun i' : Fin k => (⟨i'.1, by omega⟩ : Fin rp))
                (fun i' hi' => ?_) (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
              exact ⟨i'.2, hi'⟩
            exact hinj.trans (hfreq i0 v hv)
          calc (glob_prev.filter (fun e => e.1 = v)).card
              ≤ ∑ i' ∈ Finset.univ.filter (fun i' : Fin k => v ∈ S ⟨i'.1, by omega⟩),
                  ((E i').filter (fun e => e.1 = v)).card :=
                (Finset.card_le_card hsub_g).trans Finset.card_biUnion_le
            _ = ∑ _i' ∈ Finset.univ.filter (fun i' : Fin k => v ∈ S ⟨i'.1, by omega⟩), kap :=
                Finset.sum_congr rfl (fun i' hi' => hE_deg i' v (Finset.mem_filter.mp hi').2)
            _ = (Finset.univ.filter (fun i' : Fin k => v ∈ S ⟨i'.1, by omega⟩)).card * kap := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ T_prev * kap := Nat.mul_le_mul_right kap hcnt
        have hcard_le : (H.filter (fun e => e.1 = v ∧ e.2 ∈ T i0)).card ≤
            (H_avail.filter (fun e => e.1 = v ∧ e.2 ∈ T i0)).card +
            (used0.filter (fun e => e.1 = v)).card +
            (glob_prev.filter (fun e => e.1 = v)).card := by
          calc (H.filter (fun e => e.1 = v ∧ e.2 ∈ T i0)).card
              ≤ _ := Finset.card_le_card hsub
            _ ≤ (H_avail.filter (fun e => e.1 = v ∧ e.2 ∈ T i0) ∪
                  used0.filter (fun e => e.1 = v)).card +
                (glob_prev.filter (fun e => e.1 = v)).card := Finset.card_union_le _ _
            _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
        have h0 := hused0_deg i0 v hv
        have hH := hH_deg i0 v hv
        omega
      obtain ⟨Ek, hEk_sub, hEk_mem, hEk_deg, hEk_loc, hEk_glob, hEk_card⟩ :=
        greedy_assign_single_slice hCloc hCglob H_avail glob_prev (S i0) (T i0)
          (hS_le i0) hE_glob le_rfl hM_glob hdeg_avail
      let E' : Fin (k + 1) → Finset (V × V) := fun i => if h : i.1 < k then E ⟨i.1, h⟩ else Ek
      have hbiU : Finset.univ.biUnion E' = glob_prev ∪ Ek := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, glob_prev]
        constructor
        · rintro ⟨i, hi⟩
          dsimp only [E'] at hi
          split_ifs at hi with hlt
          · exact Or.inl ⟨⟨i.1, hlt⟩, hi⟩
          · exact Or.inr hi
        · rintro (⟨i, hi⟩ | he)
          · refine ⟨⟨i.1, by omega⟩, ?_⟩
            simp [E', i.2, hi]
          · refine ⟨⟨k, by omega⟩, ?_⟩
            simp [E', he]
      refine ⟨E', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        dsimp only [E']
        split_ifs with hlt
        · exact hE_sub ⟨i.1, hlt⟩
        · exact hEk_sub.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
      · intro i
        dsimp only [E']
        split_ifs with hlt
        · exact hE_used0 ⟨i.1, hlt⟩
        · exact Finset.sdiff_disjoint.mono_left (hEk_sub.trans Finset.sdiff_subset)
      · intro i j hij
        dsimp only [E']
        split_ifs with hi hj hj
        · exact hE_disj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
        · rw [Finset.disjoint_right]
          intro e heEk heEi
          have heG : e ∈ glob_prev := Finset.mem_biUnion.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, heEi⟩
          exact (Finset.mem_sdiff.mp (hEk_sub heEk)).2 heG
        · rw [Finset.disjoint_left]
          intro e heEk heEj
          have heG : e ∈ glob_prev := Finset.mem_biUnion.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, heEj⟩
          exact (Finset.mem_sdiff.mp (hEk_sub heEk)).2 heG
        · exfalso; exact hij (by ext; omega)
      · intro i e he
        dsimp only [E'] at he
        split_ifs at he with hi
        · exact hE_mem ⟨i.1, hi⟩ e he
        · have hi_eq : (⟨i.1, by omega⟩ : Fin rp) = i0 := Fin.ext (show i.1 = k by omega)
          rw [hi_eq]; exact hEk_mem e he
      · intro i v hv
        dsimp only [E']
        split_ifs with hi
        · exact hE_deg ⟨i.1, hi⟩ v hv
        · have hi_eq : (⟨i.1, by omega⟩ : Fin rp) = i0 := Fin.ext (show i.1 = k by omega)
          rw [hi_eq] at hv; exact hEk_deg v hv
      · intro i y
        dsimp only [E']
        split_ifs with hi
        · exact hE_loc ⟨i.1, hi⟩ y
        · exact hEk_loc y
      · intro y
        rw [hbiU]; exact hEk_glob y
      · rw [hbiU]
        dsimp only [glob_prev]
        have h1 := Finset.card_union_le (Finset.univ.biUnion E) Ek
        have h2 : Ek.card ≤ N_trim * kap := by
          rw [hEk_card]; exact Nat.mul_le_mul_right kap (hS_le i0)
        have h3 : (k + 1) * (N_trim * kap) = k * (N_trim * kap) + N_trim * kap := by ring
        omega
  obtain ⟨E, h1, h2, h3, h4, h5, h6, h7, _⟩ := haux rp le_rfl
  exact ⟨E, h1, h2, h3, h4, h5, h6, h7⟩

end GreedyEdgeAssign

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V3Bal.Prep.PartV2.Trim.GreedyLocal
