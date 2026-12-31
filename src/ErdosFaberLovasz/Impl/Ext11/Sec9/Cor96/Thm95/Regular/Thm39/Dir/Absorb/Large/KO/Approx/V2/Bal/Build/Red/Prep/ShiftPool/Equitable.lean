import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Flow.P43.Main
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.ShiftPool.Padding

/-!
# Equitable `k`-edge-partition of a finite bipartite digraph

Uses vertex splitting + `Padding.exists_regular_superset` + `prop43_fixed` to
partition any finite bipartite edge set `E ⊆ A ×ˢ B` into `k` pairwise disjoint
subsets with equitable left lower degree bounds and right upper degree bounds.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.ShiftPool.Equitable

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Flow.P43
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.ShiftPool.Padding

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma card_filter_div_k_eq {α : Type} [DecidableEq α] (s : Finset α)
    (e : s ≃ Fin s.card) (k : ℕ) (hk : 0 < k) (c : ℕ) (hc : c < s.card / k) :
    (s.attach.filter (fun x => (e x).1 / k = c)).card = k := by
  have hbij : (s.attach.filter (fun x => (e x).1 / k = c)).card =
      (Finset.univ.filter (fun i : Fin s.card => i.1 / k = c)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro x hx; simpa using (Finset.mem_filter.mp hx).2
    · intro i hi
      refine ⟨e.symm i, by simp [(Finset.mem_filter.mp hi).2], by simp⟩
  rw [hbij]
  have hrange : (Finset.univ.filter (fun i : Fin s.card => i.1 / k = c)).card =
      (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun i _ => ⟨i.1 % k, Nat.mod_lt _ hk⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro i1 hi1 i2 hi2 h
      have hd1 : i1.1 / k = c := (Finset.mem_filter.mp hi1).2
      have hd2 : i2.1 / k = c := (Finset.mem_filter.mp hi2).2
      have hmod : i1.1 % k = i2.1 % k := congrArg Fin.val h
      apply Fin.ext
      have h1 := Nat.div_add_mod i1.1 k
      have h2 := Nat.div_add_mod i2.1 k
      rw [hd1] at h1; rw [hd2] at h2; omega
    · intro r _
      have hlt : c * k + r.1 < s.card := by
        have h1 : (c + 1) * k ≤ (s.card / k) * k := Nat.mul_le_mul_right k hc
        have h2 : (s.card / k) * k ≤ s.card := Nat.div_mul_le_self s.card k
        have h3 := r.2; nlinarith
      refine ⟨⟨c * k + r.1, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt r.2, add_zero]
      · apply Fin.ext
        simp only [Nat.mul_comm c k, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  rw [hrange, Finset.card_fin]

private lemma card_filter_div_k_le {α : Type} [DecidableEq α] (s : Finset α)
    (e : s ≃ Fin s.card) (k : ℕ) (hk : 0 < k) (c : ℕ) :
    (s.attach.filter (fun x => (e x).1 / k = c)).card ≤ k := by
  have hbij : (s.attach.filter (fun x => (e x).1 / k = c)).card =
      (Finset.univ.filter (fun i : Fin s.card => i.1 / k = c)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro x hx; simpa using (Finset.mem_filter.mp hx).2
    · intro i hi
      refine ⟨e.symm i, by simp [(Finset.mem_filter.mp hi).2], by simp⟩
  rw [hbij]
  have hinj : (Finset.univ.filter (fun i : Fin s.card => i.1 / k = c)).card ≤
      (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_le_card_of_injOn (fun i => ⟨i.1 % k, Nat.mod_lt _ hk⟩)
      (fun _ _ => Finset.mem_univ _) ?_
    intro i1 hi1 i2 hi2 h
    have hd1 : i1.1 / k = c := (Finset.mem_filter.mp (Finset.mem_coe.mp hi1)).2
    have hd2 : i2.1 / k = c := (Finset.mem_filter.mp (Finset.mem_coe.mp hi2)).2
    have hmod : i1.1 % k = i2.1 % k := congrArg Fin.val h
    apply Fin.ext
    have h1 := Nat.div_add_mod i1.1 k
    have h2 := Nat.div_add_mod i2.1 k
    rw [hd1] at h1; rw [hd2] at h2; omega
  simpa using hinj

/-- **Equitable `k`-edge-partition of a finite bipartite digraph** via vertex
splitting and `prop43_fixed`. -/
theorem exists_equitable_bipartite_partition
    (A B : Finset V) (E : Finset (V × V))
    (_hE : ∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ B) (k : ℕ) (hk : 0 < k) :
    ∃ f : Fin k → Finset (V × V),
      (∀ i, f i ⊆ E) ∧
      (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧
      (∀ a ∈ A, ∀ i : Fin k,
        (E.filter (fun e => e.1 = a)).card / k ≤ ((f i).filter (fun e => e.1 = a)).card) ∧
      (∀ b ∈ B, ∀ i : Fin k,
        ((f i).filter (fun e => e.2 = b)).card ≤
          ((E.filter (fun e => e.2 = b)).card + k - 1) / k) := by
  classical
  let N : ℕ := E.card + 1
  let U := V × Fin N
  let Eout : V → Finset (V × V) := fun a => E.filter (fun e => e.1 = a)
  let Ein : V → Finset (V × V) := fun b => E.filter (fun e => e.2 = b)
  let eOut : ∀ a : V, Eout a ≃ Fin (Eout a).card := fun a => (Eout a).equivFin
  let eIn : ∀ b : V, Ein b ≃ Fin (Ein b).card := fun b => (Ein b).equivFin
  have hltN_out : ∀ (e : V × V) (he : e ∈ E),
      (eOut e.1 ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩).1 / k < N := by
    intro e he
    have h1 := (eOut e.1 ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩).2
    have h2 : (Eout e.1).card ≤ E.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h3 := Nat.div_le_self (eOut e.1 ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩).1 k
    omega
  have hltN_in : ∀ (e : V × V) (he : e ∈ E),
      (eIn e.2 ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩).1 / k < N := by
    intro e he
    have h1 := (eIn e.2 ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩).2
    have h2 : (Ein e.2).card ≤ E.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h3 := Nat.div_le_self (eIn e.2 ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩).1 k
    omega
  let srcU : ∀ e : V × V, e ∈ E → U := fun e he =>
    (e.1, ⟨(eOut e.1 ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩).1 / k, hltN_out e he⟩)
  let dstU : ∀ e : V × V, e ∈ E → U := fun e he =>
    (e.2, ⟨(eIn e.2 ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩).1 / k, hltN_in e he⟩)
  let fiber : U → U → Finset {e : V × V // e ∈ E} := fun u v =>
    E.attach.filter (fun x => srcU x.1 x.2 = u ∧ dstU x.1 x.2 = v)
  let M : MultiDigraph U := fun u v => (fiber u v).card
  have hmdOut_M : ∀ u : U,
      mdOut M u = (E.attach.filter (fun x => srcU x.1 x.2 = u)).card := by
    intro u
    unfold mdOut M fiber
    have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset U) : Set U)
        (fun v => E.attach.filter (fun x => srcU x.1 x.2 = u ∧ dstU x.1 x.2 = v)) := by
      intro v1 _ v2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2; exact hne (hx1.2.2.symm.trans hx2.2.2)
    rw [← Finset.card_biUnion hpw]; congr 1; ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨dstU x.1 x.2, h1, h2, rfl⟩⟩
  have hmdIn_M : ∀ v : U,
      mdIn M v = (E.attach.filter (fun x => dstU x.1 x.2 = v)).card := by
    intro v
    unfold mdIn M fiber
    have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset U) : Set U)
        (fun u => E.attach.filter (fun x => srcU x.1 x.2 = u ∧ dstU x.1 x.2 = v)) := by
      intro u1 _ u2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2; exact hne (hx1.2.1.symm.trans hx2.2.1)
    rw [← Finset.card_biUnion hpw]; congr 1; ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨srcU x.1 x.2, h1, rfl, h2⟩⟩
  have hOut_card_eq : ∀ (a : V) (c : Fin N),
      mdOut M (a, c) = ((Eout a).attach.filter (fun x => (eOut a x).1 / k = c.1)).card := by
    intro a c; rw [hmdOut_M]
    refine Finset.card_bij
      (fun x hx => ⟨x.1, Finset.mem_filter.mpr ⟨x.2, (Prod.mk.inj (Finset.mem_filter.mp hx).2).1⟩⟩)
      ?_ ?_ ?_
    · intro x hx
      have hsrc : srcU x.1 x.2 = (a, c) := (Finset.mem_filter.mp hx).2
      have h1 : x.1.1 = a := (Prod.mk.inj hsrc).1
      have h2 : (srcU x.1 x.2).2 = c := congrArg Prod.snd hsrc
      simp only [Finset.mem_filter, Finset.mem_attach, true_and]
      have hval := congrArg Fin.val h2
      dsimp only [srcU] at hval
      subst h1; exact hval
    · intro x1 _ x2 _ h; dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)
    · intro y hy
      rcases y with ⟨e, he⟩
      simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hy
      have hyE : e ∈ E := (Finset.mem_filter.mp he).1
      have hya : e.1 = a := (Finset.mem_filter.mp he).2
      refine ⟨⟨e, hyE⟩, ?_, Subtype.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_attach, true_and]
      dsimp only [srcU]
      exact Prod.ext hya (Fin.ext (by subst hya; exact hy))
  have hIn_card_eq : ∀ (b : V) (c : Fin N),
      mdIn M (b, c) = ((Ein b).attach.filter (fun x => (eIn b x).1 / k = c.1)).card := by
    intro b c; rw [hmdIn_M]
    refine Finset.card_bij
      (fun x hx => ⟨x.1, Finset.mem_filter.mpr ⟨x.2, (Prod.mk.inj (Finset.mem_filter.mp hx).2).1⟩⟩)
      ?_ ?_ ?_
    · intro x hx
      have hdst : dstU x.1 x.2 = (b, c) := (Finset.mem_filter.mp hx).2
      have h1 : x.1.2 = b := (Prod.mk.inj hdst).1
      have h2 : (dstU x.1 x.2).2 = c := congrArg Prod.snd hdst
      simp only [Finset.mem_filter, Finset.mem_attach, true_and]
      have hval := congrArg Fin.val h2
      dsimp only [dstU] at hval
      subst h1; exact hval
    · intro x1 _ x2 _ h; dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)
    · intro y hy
      rcases y with ⟨e, he⟩
      simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hy
      have hyE : e ∈ E := (Finset.mem_filter.mp he).1
      have hyb : e.2 = b := (Finset.mem_filter.mp he).2
      refine ⟨⟨e, hyE⟩, ?_, Subtype.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_attach, true_and]
      dsimp only [dstU]
      exact Prod.ext hyb (Fin.ext (by subst hyb; exact hy))
  have hMOut : ∀ u : U, mdOut M u ≤ k := fun ⟨a, c⟩ => by
    rw [hOut_card_eq]; exact card_filter_div_k_le (Eout a) (eOut a) k hk c.1
  have hMIn : ∀ v : U, mdIn M v ≤ k := fun ⟨b, c⟩ => by
    rw [hIn_card_eq]; exact card_filter_div_k_le (Ein b) (eIn b) k hk c.1
  obtain ⟨Q, hMQ, hQreg⟩ := exists_regular_superset M k hMOut hMIn
  obtain ⟨F, hFfac, hFsum⟩ := prop43_fixed Q k hQreg
  have hF01 : ∀ (i : Fin k) (u v : U), F i u v ≤ 1 := by
    intro i u v
    have h1 : F i u v ≤ mdOut (F i) u :=
      Finset.single_le_sum (f := fun y => F i u y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    rw [((hFfac i).2 u).1] at h1; exact h1
  let colSet : U → U → Finset (Fin k) := fun u v =>
    Finset.univ.filter (fun i : Fin k => F i u v = 1)
  have hcolCard : ∀ u v : U, (colSet u v).card = Q u v := by
    intro u v; rw [hFsum u v]
    have hsum : ∑ i : Fin k, F i u v = ∑ i : Fin k, if F i u v = 1 then 1 else 0 :=
      Finset.sum_congr rfl fun i _ => by have := hF01 i u v; split_ifs <;> omega
    rw [hsum, Finset.sum_boole, Nat.cast_id]
  let colEquiv : ∀ u v : U, Fin (colSet u v).card ≃ colSet u v :=
    fun u v => (colSet u v).equivFin.symm
  let fibEquiv : ∀ u v : U, fiber u v ≃ Fin (fiber u v).card :=
    fun u v => (fiber u v).equivFin
  let assignColor : ∀ (x : {e : V × V // e ∈ E}), Fin k := fun x =>
    let u := srcU x.1 x.2
    let v := dstU x.1 x.2
    let idx := (fibEquiv u v ⟨x, by simp [fiber, u, v]⟩).1
    have hlt : idx < (colSet u v).card := by
      rw [hcolCard u v]; exact lt_of_lt_of_le (fibEquiv u v _).2 (hMQ u v)
    (colEquiv u v ⟨idx, hlt⟩).1
  have hassign_mem : ∀ x : {e : V × V // e ∈ E},
      F (assignColor x) (srcU x.1 x.2) (dstU x.1 x.2) = 1 := fun x =>
    (Finset.mem_filter.mp (colEquiv (srcU x.1 x.2) (dstU x.1 x.2) _).2).2
  have hassign_eq : ∀ (u v : U) (x : {e : V × V // e ∈ E})
      (hs : srcU x.1 x.2 = u) (hd : dstU x.1 x.2 = v),
      assignColor x =
        (colEquiv u v ⟨(fibEquiv u v ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hs, hd⟩⟩).1,
          by rw [hcolCard]; exact lt_of_lt_of_le (fibEquiv u v _).2 (hMQ u v)⟩).1 := by
    intro u v x hs hd; subst hs; subst hd; rfl
  have hassign_inj : ∀ u v : U, ∀ x1 x2 : {e : V × V // e ∈ E},
      srcU x1.1 x1.2 = u → dstU x1.1 x1.2 = v →
      srcU x2.1 x2.2 = u → dstU x2.1 x2.2 = v →
      assignColor x1 = assignColor x2 → x1 = x2 := by
    intro u v x1 x2 hs1 hd1 hs2 hd2 hcol
    rw [hassign_eq u v x1 hs1 hd1, hassign_eq u v x2 hs2 hd2] at hcol
    have hsub := (colEquiv u v).injective (Subtype.ext hcol)
    have hidx : fibEquiv u v ⟨x1, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hs1, hd1⟩⟩ =
        fibEquiv u v ⟨x2, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hs2, hd2⟩⟩ :=
      Fin.ext (by simpa using congrArg Fin.val hsub)
    exact congrArg Subtype.val ((fibEquiv u v).injective hidx)
  let f : Fin k → Finset (V × V) := fun i =>
    (E.attach.filter (fun x => assignColor x = i)).image Subtype.val
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i e he; rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩; exact x.2
  · intro i j hij
    rw [Finset.disjoint_left]; intro e hei hej
    rcases Finset.mem_image.mp hei with ⟨x1, hx1, rfl⟩
    rcases Finset.mem_image.mp hej with ⟨x2, hx2, heq⟩
    have hx12 : x1 = x2 := Subtype.ext heq.symm; subst hx12
    simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hx1 hx2
    exact hij (hx1.symm.trans hx2)
  · intro a _ha i
    let fullC : Finset (Fin N) := Finset.univ.filter (fun c : Fin N => c.1 < (Eout a).card / k)
    have hfullCard : fullC.card = (Eout a).card / k := by
      have hleN : (Eout a).card / k ≤ N := by
        have h1 : (Eout a).card ≤ E.card := Finset.card_le_card (Finset.filter_subset _ _)
        have h2 := Nat.div_le_self (Eout a).card k; omega
      have hbij : fullC.card = (Finset.univ : Finset (Fin ((Eout a).card / k))).card := by
        refine Finset.card_bij (fun c hc => ⟨c.1, (Finset.mem_filter.mp hc).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h)) ?_
        intro r _; exact ⟨⟨r.1, lt_of_lt_of_le r.2 hleN⟩, by simp [fullC, r.2], rfl⟩
      simpa using hbij
    rw [← hfullCard]
    have hex_edge : ∀ c ∈ fullC, ∃ x : {e : V × V // e ∈ E},
        srcU x.1 x.2 = (a, c) ∧ assignColor x = i := by
      intro c hc
      have hMfull : mdOut M (a, c) = k := by
        rw [hOut_card_eq]; exact card_filter_div_k_eq (Eout a) (eOut a) k hk c.1 (Finset.mem_filter.mp hc).2
      have hMQeq : ∀ v : U, M (a, c) v = Q (a, c) v := by
        intro v; by_contra hne
        have hsum_eq : ∑ y : U, M (a, c) y = ∑ y : U, Q (a, c) y := by
          change mdOut M (a, c) = mdOut Q (a, c); rw [hMfull, (hQreg (a, c)).1]
        have hsum_lt := Finset.sum_lt_sum (fun y _ => hMQ (a, c) y)
          ⟨v, Finset.mem_univ v, lt_of_le_of_ne (hMQ (a, c) v) hne⟩
        omega
      have hexV : ∃ v : U, F i (a, c) v = 1 := by
        have h1 : ∑ v : U, F i (a, c) v = 1 := ((hFfac i).2 (a, c)).1
        by_contra h; push_neg at h
        have h0 : ∑ v : U, F i (a, c) v = 0 :=
          Finset.sum_eq_zero fun v _ => by have := hF01 i (a, c) v; have := h v; omega
        omega
      obtain ⟨v, hv⟩ := hexV
      let idxFin : Fin (colSet (a, c) v).card :=
        (colEquiv (a, c) v).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv⟩⟩
      have hcard_eq : (fiber (a, c) v).card = (colSet (a, c) v).card := by
        rw [hcolCard (a, c) v]; exact hMQeq v
      let xSub := (fibEquiv (a, c) v).symm ⟨idxFin.1, by omega⟩
      have hxmem := (Finset.mem_filter.mp xSub.2).2
      refine ⟨xSub.1, hxmem.1, ?_⟩
      rw [hassign_eq (a, c) v xSub.1 hxmem.1 hxmem.2]
      have hidx_eq : (fibEquiv (a, c) v
          ⟨xSub.1, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxmem.1, hxmem.2⟩⟩).1 = idxFin.1 := by
        simp [xSub]
      trans (colEquiv (a, c) v idxFin).1
      · congr 2; exact Fin.ext hidx_eq
      · simp [idxFin]
    choose g hg_src hg_col using hex_edge
    refine Finset.card_le_card_of_injOn (fun c => if hc : c ∈ fullC then (g c hc).1 else (a, a))
      ?_ ?_
    · intro c hc; simp only [Finset.mem_coe] at hc ⊢; rw [dif_pos hc, Finset.mem_filter]
      exact ⟨Finset.mem_image.mpr ⟨g c hc,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hg_col c hc⟩, rfl⟩,
        congrArg Prod.fst (hg_src c hc)⟩
    · intro c1 hc1 c2 hc2 heq; simp only [Finset.mem_coe] at hc1 hc2
      dsimp only at heq; rw [dif_pos hc1, dif_pos hc2] at heq
      have hg12 : g c1 hc1 = g c2 hc2 := Subtype.ext heq
      have hs1 := hg_src c1 hc1; rw [hg12] at hs1
      exact congrArg Prod.snd (hs1.symm.trans (hg_src c2 hc2))
  · intro b _hb i
    let usedC : Finset (Fin N) :=
      Finset.univ.filter (fun c : Fin N => c.1 < ((Ein b).card + k - 1) / k)
    have husedCard : usedC.card ≤ ((Ein b).card + k - 1) / k := by
      refine (Finset.card_le_card_of_injOn (fun c : Fin N => c.1)
        (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
        (fun _ _ _ _ h => Fin.ext h)).trans (by simp)
    refine le_trans ?_ husedCard
    have hex_sub : ∀ e ∈ (f i).filter (fun e => e.2 = b),
        ∃ x : {e' : V × V // e' ∈ E}, x.1 = e ∧ assignColor x = i := by
      intro e he; rw [Finset.mem_filter] at he
      rcases Finset.mem_image.mp he.1 with ⟨x, hx, rfl⟩
      exact ⟨x, rfl, (Finset.mem_filter.mp hx).2⟩
    refine Finset.card_le_card_of_injOn
      (fun e => if he : e ∈ E then (dstU e he).2 else ⟨0, Nat.succ_pos _⟩) ?_ ?_
    · intro e he; simp only [Finset.mem_coe, Finset.mem_filter] at he ⊢
      obtain ⟨x, hx1, _⟩ := hex_sub e (Finset.mem_filter.mpr he)
      have heE : e ∈ E := hx1 ▸ x.2; rw [dif_pos heE]
      simp only [usedC, Finset.mem_filter, Finset.mem_univ, true_and, dstU]
      have hlt : (eIn e.2 ⟨e, Finset.mem_filter.mpr ⟨heE, rfl⟩⟩).1 < (Ein b).card := by
        rw [← he.2]; exact (eIn e.2 _).2
      rw [Nat.div_lt_iff_lt_mul hk, mul_comm]
      have h2 := Nat.div_add_mod ((Ein b).card + k - 1) k
      have h3 := Nat.mod_lt ((Ein b).card + k - 1) hk
      omega
    · intro e1 he1 e2 he2 heq; simp only [Finset.mem_coe] at he1 he2
      obtain ⟨x1, hx1, hcol1⟩ := hex_sub e1 he1
      obtain ⟨x2, hx2, hcol2⟩ := hex_sub e2 he2
      have he1E : e1 ∈ E := hx1 ▸ x1.2; have he2E : e2 ∈ E := hx2 ▸ x2.2
      dsimp only at heq; rw [dif_pos he1E, dif_pos he2E] at heq
      have hdst_eq : dstU x1.1 x1.2 = dstU x2.1 x2.2 := by
        subst hx1; subst hx2
        exact Prod.ext ((Finset.mem_filter.mp he1).2.trans (Finset.mem_filter.mp he2).2.symm) heq
      have hF1 : F i (srcU x1.1 x1.2) (dstU x1.1 x1.2) = 1 := hcol1 ▸ hassign_mem x1
      have hF2 : F i (srcU x2.1 x2.2) (dstU x1.1 x1.2) = 1 := hdst_eq ▸ hcol2 ▸ hassign_mem x2
      have hsrc_eq : srcU x1.1 x1.2 = srcU x2.1 x2.2 := by
        by_contra hne
        have hpair : F i (srcU x1.1 x1.2) (dstU x1.1 x1.2) +
            F i (srcU x2.1 x2.2) (dstU x1.1 x1.2) ≤ mdIn (F i) (dstU x1.1 x1.2) := by
          calc F i (srcU x1.1 x1.2) (dstU x1.1 x1.2) + F i (srcU x2.1 x2.2) (dstU x1.1 x1.2)
              = ∑ u ∈ ({srcU x1.1 x1.2, srcU x2.1 x2.2} : Finset U),
                  F i u (dstU x1.1 x1.2) := by rw [Finset.sum_pair hne]
            _ ≤ ∑ u : U, F i u (dstU x1.1 x1.2) :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        have h1 : mdIn (F i) (dstU x1.1 x1.2) = 1 := ((hFfac i).2 _).2
        omega
      have hx12 := hassign_inj (srcU x1.1 x1.2) (dstU x1.1 x1.2) x1 x2 rfl rfl
        hsrc_eq.symm hdst_eq.symm (hcol1.trans hcol2.symm)
      rw [← hx1, ← hx2, hx12]

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Prep.ShiftPool.Equitable
