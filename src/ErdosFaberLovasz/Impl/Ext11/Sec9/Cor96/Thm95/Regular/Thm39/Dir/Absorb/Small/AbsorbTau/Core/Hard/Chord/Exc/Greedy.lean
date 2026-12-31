import Mathlib
import ErdosFaberLovasz.Specs.Thm39AbsorbHardChordSec9Aux

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Exc

open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39AbsorbChordStepAux

section Greedy

variable {V : Type} [DecidableEq V]

/-- Greedy matching from a vertex set `S` into available arcs `F`: if every `x ∈ S`
has at least `k ≥ |S|` outgoing arcs in `F`, there is an arc-matching `M ⊆ F` covering
every `x ∈ S` once as tail with pairwise distinct heads. -/
theorem exists_greedy_out_matching (F : Finset (V × V)) (k : ℕ) (S : Finset V)
    (hSk : S.card ≤ k)
    (hdeg : ∀ x ∈ S, k ≤ (F.filter (fun a => a.1 = x)).card) :
    ∃ M : Finset (V × V),
      M ⊆ F ∧
      (∀ a ∈ M, a.1 ∈ S) ∧
      (∀ x ∈ S, (M.filter (fun a => a.1 = x)).card = 1) ∧
      (∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b) ∧
      (∀ a ∈ M, ∀ b ∈ M, a.2 = b.2 → a = b) ∧
      M.card = S.card := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨∅, Finset.empty_subset _, by simp, by simp, by simp, by simp, by simp⟩
  | @insert x s hx ih =>
    have hscard : s.card < k := by
      rw [Finset.card_insert_of_not_mem hx] at hSk; omega
    obtain ⟨M, hMF, hMtail, hMout, hMtinj, hMhinj, hMcard⟩ :=
      ih (by omega) (fun y hy => hdeg y (Finset.mem_insert_of_mem hy))
    let used : Finset V := M.image Prod.snd
    let cand : Finset (V × V) := F.filter (fun a => a.1 = x)
    have hcand_img_card : (cand.image Prod.snd).card = cand.card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      simp only [cand, Finset.mem_coe, Finset.mem_filter] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) hab
    have hlt : used.card < (cand.image Prod.snd).card := by
      have hused_le : used.card ≤ M.card := Finset.card_image_le
      have hkx : k ≤ cand.card := hdeg x (Finset.mem_insert_self x s)
      omega
    have hnonempty : ((cand.image Prod.snd) \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : cand.image Prod.snd ⊆ used := Finset.sdiff_eq_empty_iff_subset.1 hempty
      have := Finset.card_le_card hsub
      omega
    obtain ⟨y, hy⟩ := hnonempty
    obtain ⟨hy_img, hy_nused⟩ := Finset.mem_sdiff.1 hy
    rw [Finset.mem_image] at hy_img
    obtain ⟨a, ha_cand, hay⟩ := hy_img
    have haF : a ∈ F := (Finset.mem_filter.1 ha_cand).1
    have ha1 : a.1 = x := (Finset.mem_filter.1 ha_cand).2
    have ha_not_M : a ∉ M := fun h => hx (ha1 ▸ hMtail a h)
    have ha2_fresh : ∀ b ∈ M, b.2 ≠ a.2 := by
      intro b hb hba
      apply hy_nused
      rw [← hay]
      exact Finset.mem_image.2 ⟨b, hb, hba⟩
    refine ⟨insert a M, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.insert_subset haF hMF
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hbM
      · rw [ha1]; exact Finset.mem_insert_self x s
      · exact Finset.mem_insert_of_mem (hMtail b hbM)
    · intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hzs
      · have hfilt : (insert a M).filter (fun b => b.1 = z) = {a} := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hbM, hb1⟩
            · rfl
            · exact absurd (hb1 ▸ hMtail b hbM) hx
          · rintro rfl
            exact ⟨Or.inl rfl, ha1⟩
        rw [hfilt, Finset.card_singleton]
      · have hne : a.1 ≠ z := by rw [ha1]; exact fun h => hx (h ▸ hzs)
        have hfilt : (insert a M).filter (fun b => b.1 = z) = M.filter (fun b => b.1 = z) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hbM, hb1⟩
            · exact absurd hb1 hne
            · exact ⟨hbM, hb1⟩
          · rintro ⟨hbM, hb1⟩
            exact ⟨Or.inr hbM, hb1⟩
        rw [hfilt]
        exact hMout z hzs
    · intro b1 hb1 b2 hb2 h12
      rcases Finset.mem_insert.1 hb1 with rfl | hb1M <;>
        rcases Finset.mem_insert.1 hb2 with rfl | hb2M
      · rfl
      · exact absurd (by rw [← ha1, h12]; exact hMtail b2 hb2M) hx
      · exact absurd (by rw [← ha1, ← h12]; exact hMtail b1 hb1M) hx
      · exact hMtinj b1 hb1M b2 hb2M h12
    · intro b1 hb1 b2 hb2 h12
      rcases Finset.mem_insert.1 hb1 with rfl | hb1M <;>
        rcases Finset.mem_insert.1 hb2 with rfl | hb2M
      · rfl
      · exact absurd h12.symm (ha2_fresh b2 hb2M)
      · exact absurd h12 (ha2_fresh b1 hb1M)
      · exact hMhinj b1 hb1M b2 hb2M h12
    · rw [Finset.card_insert_of_not_mem ha_not_M, Finset.card_insert_of_not_mem hx, hMcard]

/-- Symmetric greedy in-matching into a vertex set `S`: if every `x ∈ S` has at least
`k ≥ |S|` incoming arcs in `F`, there is an arc-matching `M ⊆ F` covering every `x ∈ S`
once as head with pairwise distinct tails. -/
theorem exists_greedy_in_matching (F : Finset (V × V)) (k : ℕ) (S : Finset V)
    (hSk : S.card ≤ k)
    (hdeg : ∀ x ∈ S, k ≤ (F.filter (fun a => a.2 = x)).card) :
    ∃ M : Finset (V × V),
      M ⊆ F ∧
      (∀ a ∈ M, a.2 ∈ S) ∧
      (∀ x ∈ S, (M.filter (fun a => a.2 = x)).card = 1) ∧
      (∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b) ∧
      (∀ a ∈ M, ∀ b ∈ M, a.2 = b.2 → a = b) ∧
      M.card = S.card := by
  let F' : Finset (V × V) := F.image Prod.swap
  have hdeg' : ∀ x ∈ S, k ≤ (F'.filter (fun a => a.1 = x)).card := by
    intro x hx
    have hbij : (F'.filter (fun a => a.1 = x)).card = (F.filter (fun a => a.2 = x)).card := by
      refine Finset.card_bij (fun a _ => a.swap) ?_ ?_ ?_
      · intro a ha
        simp only [F', Finset.mem_filter, Finset.mem_image] at ha ⊢
        obtain ⟨⟨b, hbF, rfl⟩, ha1⟩ := ha
        exact ⟨by simpa using hbF, by simpa using ha1⟩
      · intro a1 _ a2 _ h; exact Prod.swap_injective h
      · intro b hb
        simp only [F', Finset.mem_filter, Finset.mem_image] at hb ⊢
        exact ⟨b.swap, ⟨⟨b, hb.1, rfl⟩, hb.2⟩, Prod.swap_swap b⟩
    rw [hbij]
    exact hdeg x hx
  obtain ⟨M', hM'F, hM'tail, hM'out, hM'tinj, hM'hinj, hM'card⟩ :=
    exists_greedy_out_matching F' k S hSk hdeg'
  let M : Finset (V × V) := M'.image Prod.swap
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨b, hbM', rfl⟩ := ha
    have hbF' := hM'F hbM'
    rw [Finset.mem_image] at hbF'
    obtain ⟨c, hcF, hcb⟩ := hbF'
    rw [← hcb, Prod.swap_swap]
    exact hcF
  · intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨b, hbM', rfl⟩ := ha
    exact hM'tail b hbM'
  · intro x hx
    have hbij : (M.filter (fun a => a.2 = x)).card = (M'.filter (fun a => a.1 = x)).card := by
      refine Finset.card_bij (fun a _ => a.swap) ?_ ?_ ?_
      · intro a ha
        simp only [M, Finset.mem_filter, Finset.mem_image] at ha ⊢
        obtain ⟨⟨b, hbM', rfl⟩, ha2⟩ := ha
        exact ⟨by simpa using hbM', by simpa using ha2⟩
      · intro a1 _ a2 _ h; exact Prod.swap_injective h
      · intro b hb
        simp only [M, Finset.mem_filter, Finset.mem_image] at hb ⊢
        exact ⟨b.swap, ⟨⟨b, hb.1, rfl⟩, hb.2⟩, Prod.swap_swap b⟩
    rw [hbij]
    exact hM'out x hx
  · intro a ha b hb hab
    rw [Finset.mem_image] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact congrArg Prod.swap (hM'hinj a' ha' b' hb' hab)
  · intro a ha b hb hab
    rw [Finset.mem_image] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact congrArg Prod.swap (hM'tinj a' ha' b' hb' hab)
  · rw [Finset.card_image_of_injective _ Prod.swap_injective, hM'card]

/-- Combining an out-matching `M_out` (from `V0` to `V \ V0`) and an in-matching `M_in`
(from `V \ V0` to `V0`) yields a `FullException V0 (M_out ∪ M_in)` with exact degree `1`
on `V0` and semidegrees at most `1` outside `V0`. -/
theorem fullException_of_out_in [Fintype V] (V0 : Finset V) (M_out M_in : Finset (V × V))
    (hout_cross : ∀ a ∈ M_out, a.1 ∈ V0 ∧ a.2 ∉ V0)
    (hout_one : ∀ x ∈ V0, (M_out.filter (fun a => a.1 = x)).card = 1)
    (hout_tinj : ∀ a ∈ M_out, ∀ b ∈ M_out, a.1 = b.1 → a = b)
    (hout_hinj : ∀ a ∈ M_out, ∀ b ∈ M_out, a.2 = b.2 → a = b)
    (hin_cross : ∀ a ∈ M_in, a.1 ∉ V0 ∧ a.2 ∈ V0)
    (hin_one : ∀ x ∈ V0, (M_in.filter (fun a => a.2 = x)).card = 1)
    (hin_tinj : ∀ a ∈ M_in, ∀ b ∈ M_in, a.1 = b.1 → a = b)
    (hin_hinj : ∀ a ∈ M_in, ∀ b ∈ M_in, a.2 = b.2 → a = b) :
    let E := M_out ∪ M_in
    FullException V0 E ∧
    (∀ v ∈ V0, dOut E v = 1 ∧ dIn E v = 1) ∧
    (∀ v ∉ V0, dOut E v ≤ 1 ∧ dIn E v ≤ 1) ∧
    (∀ v ∉ V0, dOut E v ≠ 0 → ∃ a ∈ M_in, a.1 = v) ∧
    (∀ v ∉ V0, dIn E v ≠ 0 → ∃ a ∈ M_out, a.2 = v) := by
  intro E
  have hfe : FullException V0 E := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.1 ha with h | h
      · exact Or.inl (hout_cross a h).1
      · exact Or.inr (hin_cross a h).2
    · intro a ha ⟨h1, h2⟩
      rcases Finset.mem_union.1 ha with h | h
      · exact (hout_cross a h).2 h2
      · exact (hin_cross a h).1 h1
    · intro x hx
      have hfilt : E.filter (fun a => a.1 = x) = M_out.filter (fun a => a.1 = x) := by
        ext a
        simp only [E, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hax⟩
          · exact ⟨h, hax⟩
          · exact absurd (hax ▸ hx) (hin_cross a h).1
        · rintro ⟨h, hax⟩
          exact ⟨Or.inl h, hax⟩
      rw [hfilt]
      exact hout_one x hx
    · intro x hx
      have hfilt : E.filter (fun a => a.2 = x) = M_in.filter (fun a => a.2 = x) := by
        ext a
        simp only [E, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hax⟩
          · exact absurd (hax ▸ hx) (hout_cross a h).2
          · exact ⟨h, hax⟩
        · rintro ⟨h, hax⟩
          exact ⟨Or.inr h, hax⟩
      rw [hfilt]
      exact hin_one x hx
    · intro a ha b hb hab
      rcases Finset.mem_union.1 ha with haO | haI <;>
        rcases Finset.mem_union.1 hb with hbO | hbI
      · exact hout_tinj a haO b hbO hab
      · exact absurd (hab ▸ (hout_cross a haO).1) (hin_cross b hbI).1
      · exact absurd (hab.symm ▸ (hout_cross b hbO).1) (hin_cross a haI).1
      · exact hin_tinj a haI b hbI hab
    · intro a ha b hb hab
      rcases Finset.mem_union.1 ha with haO | haI <;>
        rcases Finset.mem_union.1 hb with hbO | hbI
      · exact hout_hinj a haO b hbO hab
      · exact absurd (hab ▸ (hin_cross b hbI).2) (hout_cross a haO).2
      · exact absurd (hab.symm ▸ (hin_cross a haI).2) (hout_cross b hbO).2
      · exact hin_hinj a haI b hbI hab
  refine ⟨hfe, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact ⟨hfe.out_one v hv, hfe.in_one v hv⟩
  · intro v _
    constructor
    · rw [dOut, Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      exact hfe.tails_inj a ha.1 b hb.1 (ha.2.trans hb.2.symm)
    · rw [dIn, Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      exact hfe.heads_inj a ha.1 b hb.1 (ha.2.trans hb.2.symm)
  · intro v hv hne
    have hpos : 0 < (E.filter (fun a => a.1 = v)).card := Nat.pos_of_ne_zero hne
    obtain ⟨a, ha⟩ := Finset.card_pos.1 hpos
    simp only [E, Finset.mem_filter, Finset.mem_union] at ha
    rcases ha.1 with haO | haI
    · exact absurd (ha.2 ▸ (hout_cross a haO).1) hv
    · exact ⟨a, haI, ha.2⟩
  · intro v hv hne
    have hpos : 0 < (E.filter (fun a => a.2 = v)).card := Nat.pos_of_ne_zero hne
    obtain ⟨a, ha⟩ := Finset.card_pos.1 hpos
    simp only [E, Finset.mem_filter, Finset.mem_union] at ha
    rcases ha.1 with haO | haI
    · exact ⟨a, haO, ha.2⟩
    · exact absurd (ha.2 ▸ (hin_cross a haI).2) hv

end Greedy

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Small.AbsorbTau.Core.Hard.Chord.Exc
