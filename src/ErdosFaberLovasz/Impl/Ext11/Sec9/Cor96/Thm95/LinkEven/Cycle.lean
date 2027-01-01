import Mathlib
import ErdosFaberLovasz.Specs.MainStatement
import ErdosFaberLovasz.Specs.Ext11Framework

/-!
# Even Hamilton cycle 2-edge-colouring and degree helpers
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven

open ErdosFaberLovasz.Specs
open ErdosFaberLovasz.Specs.Ext11Framework

/-- Undirected edge set of an even Hamilton cycle `f : Fin n ≃ V`. -/
def evenCycleEdges {V : Type} [DecidableEq V] {n : ℕ} (hn : 0 < n) (f : Fin n ≃ V) :
    Finset (Finset V) :=
  Finset.univ.image (fun i : Fin n => ({f i, f ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩} : Finset V))

private lemma cycle_pair_inj {V : Type} [DecidableEq V] {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n ≃ V) {i j : Fin n}
    (heq : ({f i, f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩} : Finset V) =
      {f j, f ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩}) :
    i = j := by
  let ni : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let nj : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have h1 : f i ∈ ({f j, f nj} : Finset V) := heq ▸ by simp
  have h2 : f ni ∈ ({f j, f nj} : Finset V) := heq ▸ by simp [ni]
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact f.injective h1
  · exact f.injective h1
  · have ha : i.val = (j.val + 1) % n := congrArg Fin.val (f.injective h1)
    have hb : (i.val + 1) % n = j.val := congrArg Fin.val (f.injective h2)
    have hi := i.isLt; have hj := j.isLt
    by_cases h1' : j.val + 1 < n <;> by_cases h2' : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt h1'] at ha; rw [Nat.mod_eq_of_lt h2'] at hb; omega
    · rw [Nat.mod_eq_of_lt h1'] at ha
      rw [show i.val + 1 = n by omega, Nat.mod_self] at hb; omega
    · rw [show j.val + 1 = n by omega, Nat.mod_self] at ha
      rw [Nat.mod_eq_of_lt h2'] at hb; omega
    · omega
  · have hb : (i.val + 1) % n = (j.val + 1) % n := congrArg Fin.val (f.injective h2)
    have hi := i.isLt; have hj := j.isLt
    by_cases h1' : i.val + 1 < n <;> by_cases h2' : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at hb; exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt h1', show j.val + 1 = n by omega, Nat.mod_self] at hb; omega
    · rw [Nat.mod_eq_of_lt h2', show i.val + 1 = n by omega, Nat.mod_self] at hb; omega
    · exact Fin.ext (by omega)

lemma evenCycleEdges_two_coloring {V : Type} [DecidableEq V] {n : ℕ}
    (hn : 4 ≤ n) (heven : Even n) (f : Fin n ≃ V) :
    HasProperEdgeColoring (evenCycleEdges (by omega : 0 < n) f) 2 := by
  classical
  have hpos : 0 < n := by omega
  have hidx : ∀ e : {x // x ∈ evenCycleEdges hpos f},
      ∃ i : Fin n, ({f i, f ⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩} : Finset V) = e.1 := fun e => by
    rcases Finset.mem_image.mp e.2 with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  let idx : {x // x ∈ evenCycleEdges hpos f} → Fin n := fun e => Classical.choose (hidx e)
  have hidx_eq : ∀ e, ({f (idx e), f ⟨((idx e).val + 1) % n, Nat.mod_lt _ hpos⟩} : Finset V) = e.1 :=
    fun e => Classical.choose_spec (hidx e)
  refine ⟨fun e => ⟨(idx e).val % 2, Nat.mod_lt _ (by omega)⟩, ?_⟩
  intro e f' hef hinter heq
  have hne : idx e ≠ idx f' := fun h => hef (Subtype.ext (by rw [← hidx_eq e, ← hidx_eq f', h]))
  rcases Finset.nonempty_iff_ne_empty.mpr hinter with ⟨v, hv⟩
  rw [Finset.mem_inter, ← hidx_eq e, ← hidx_eq f'] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  have hmod : (idx e).val % 2 = (idx f').val % 2 := congrArg Fin.val heq
  rcases heven with ⟨q, hq⟩
  have hne_val : (idx e).val ≠ (idx f').val := fun h => hne (Fin.ext h)
  have hlt1 := (idx e).isLt; have hlt2 := (idx f').isLt
  rcases hv.1 with rfl | rfl <;> rcases hv.2 with h2 | h2
  · exact hne (f.injective h2)
  · have h := congrArg Fin.val (f.injective h2); dsimp at h
    by_cases hwrap : (idx f').val + 1 < n
    · rw [Nat.mod_eq_of_lt hwrap] at h; omega
    · rw [show (idx f').val + 1 = n by omega, Nat.mod_self] at h; omega
  · have h := congrArg Fin.val (f.injective h2); dsimp at h
    by_cases hwrap : (idx e).val + 1 < n
    · rw [Nat.mod_eq_of_lt hwrap] at h; omega
    · rw [show (idx e).val + 1 = n by omega, Nat.mod_self] at h; omega
  · have h := congrArg Fin.val (f.injective h2); dsimp at h
    by_cases h1' : (idx e).val + 1 < n <;> by_cases h2' : (idx f').val + 1 < n
    · rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at h; omega
    · rw [Nat.mod_eq_of_lt h1', show (idx f').val + 1 = n by omega, Nat.mod_self] at h; omega
    · rw [Nat.mod_eq_of_lt h2', show (idx e).val + 1 = n by omega, Nat.mod_self] at h; omega
    · omega

lemma evenCycleEdges_deg {V : Type} [DecidableEq V] {n : ℕ}
    (hn : 3 ≤ n) (f : Fin n ≃ V) (v : V) :
    finsetDeg (evenCycleEdges (by omega : 0 < n) f) v = 2 := by
  classical
  have hpos : 0 < n := by omega
  unfold finsetDeg evenCycleEdges
  let j : Fin n := f.symm v
  have hjv : f j = v := f.apply_symm_apply v
  let jprev : Fin n := ⟨(j.val + n - 1) % n, Nat.mod_lt _ hpos⟩
  have hprev_succ : (jprev.val + 1) % n = j.val := by
    have hjlt := j.isLt; dsimp [jprev]
    by_cases hj0 : j.val = 0
    · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
        show n - 1 + 1 = n by omega, Nat.mod_self]
    · rw [show j.val + n - 1 = n + (j.val - 1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : j.val - 1 < n),
        show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hjlt]
  have hne : j ≠ jprev := by
    intro h
    have hval : j.val = jprev.val := congrArg Fin.val h
    have : (j.val + 1) % n = j.val := by
      calc (j.val + 1) % n = (jprev.val + 1) % n := by rw [hval]
        _ = j.val := hprev_succ
    have hjlt := j.isLt
    by_cases hw : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hw] at this; omega
    · rw [show j.val + 1 = n by omega, Nat.mod_self] at this; omega
  have hset : (Finset.univ.image (fun i : Fin n =>
      ({f i, f ⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩} : Finset V))).filter (fun e => v ∈ e) =
      {({f j, f ⟨(j.val + 1) % n, Nat.mod_lt _ hpos⟩} : Finset V),
       ({f jprev, f ⟨(jprev.val + 1) % n, Nat.mod_lt _ hpos⟩} : Finset V)} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, hve⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with h1 | h1
      · left; have hi : i = j := f.injective (h1.symm.trans hjv.symm); subst hi; rfl
      · right
        have hsucc : (i.val + 1) % n = j.val := congrArg Fin.val (f.injective (h1.symm.trans hjv.symm))
        have hi : i = jprev := by
          apply Fin.ext; have hilt := i.isLt; have hjlt := j.isLt; dsimp [jprev]
          by_cases hw : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hw] at hsucc
            rw [show j.val + n - 1 = n + i.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hilt]
          · rw [show i.val + 1 = n by omega, Nat.mod_self] at hsucc
            rw [← hsucc]; simp; omega
        subst hi; rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨j, rfl⟩, by simp [hjv]⟩
      · refine ⟨⟨jprev, rfl⟩, ?_⟩
        have : (⟨(jprev.val + 1) % n, Nat.mod_lt _ hpos⟩ : Fin n) = j := Fin.ext hprev_succ
        simp [this, hjv]
  rw [hset, Finset.card_pair (fun heq => hne (cycle_pair_inj hn f heq))]

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.LinkEven
