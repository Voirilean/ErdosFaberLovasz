import Mathlib
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Merge.OrbitSetup

/-!
# Winding path verification for Section 5.11 (Osthus--Staden)

Proves `hasWindingPath_orbJ`: between any two consecutive chosen black cluster
pairs `i, j ∈ orbJ s c₀ r_rem` along a `σ`-orbit, there is a winding path in
`cycleSub F ((orbJ s c₀ r_rem).biUnion (orbVc s c₀))` from `orbVc (cycSucc hL i)`
to `orbVc j`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Merge

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5

section Winding

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Adding `t` steps cyclically on `Fin L`. -/
def cycAdd {L : ℕ} (hL : 0 < L) (a : Fin L) (t : ℕ) : Fin L :=
  ⟨(a.1 + t) % L, Nat.mod_lt _ hL⟩

lemma cycAdd_zero {L : ℕ} (hL : 0 < L) (a : Fin L) : cycAdd hL a 0 = a := by
  ext; simp [cycAdd, Nat.mod_eq_of_lt a.2]

lemma cycAdd_succ {L : ℕ} (hL : 0 < L) (a : Fin L) (t : ℕ) :
    cycAdd hL a (t + 1) = cycSucc hL (cycAdd hL a t) := by
  ext
  simp only [cycAdd, cycSucc, ← Nat.add_assoc, Nat.mod_add_mod]

lemma cycAdd_cycDist {L : ℕ} (hL : 0 < L) (a b : Fin L) :
    cycAdd hL a (cycDist L a b) = b := by
  ext
  simp only [cycAdd, cycDist]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have ha := a.2; have hb := b.2
  have h1 : a.1 + (b.1 + L - a.1) = L + b.1 := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hb]

lemma cycDist_cycAdd {L : ℕ} (hL : 0 < L) (a : Fin L) {t : ℕ} (ht : t < L) :
    cycDist L a (cycAdd hL a t) = t := by
  simp only [cycDist, cycAdd]
  have ha := a.2
  by_cases hlt : a.1 + t < L
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : a.1 + t + L - a.1 = L + t := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt ht]
  · have hmod : (a.1 + t) % L = a.1 + t - L := by
      have h1 : a.1 + t = L + (a.1 + t - L) := by omega
      have h2 : a.1 + t - L < L := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt h2]
    rw [hmod]
    have h1 : a.1 + t - L + L - a.1 = t := by omega
    rw [h1, Nat.mod_eq_of_lt ht]

lemma orbFun_cycAdd {k : ℕ} (σ : Equiv.Perm (Fin k)) (c₀ : Fin k)
    (hL : 0 < (permOrbit σ c₀).card) (a : Fin (permOrbit σ c₀).card) (t : ℕ) :
    orbFun σ c₀ (cycAdd hL a t) = (σ ^ t) (orbFun σ c₀ a) := by
  induction t with
  | zero => rw [cycAdd_zero, pow_zero, Equiv.Perm.one_apply]
  | succ t ih =>
    rw [cycAdd_succ, orbFun_cycSucc, ih, pow_succ', Equiv.Perm.mul_apply]

/-- Winding path between consecutive chosen black pairs `i, j ∈ orbJ s c₀ r_rem`. -/
lemma hasWindingPath_orbJ {D : Finset (V × V)} {κ m p : ℕ} {redB dS epsS : ℝ}
    (s : ReadySlice D κ m p redB dS epsS) (hκ : 0 < κ) (hm3 : 3 ≤ m) (c₀ : Fin s.k)
    {r_rem : ℕ} (hr : r_rem < p - 4)
    {F : Finset (V × V)} (hF : IsOneFactor F)
    (hFG : ∀ a ∈ F, (a.1 ∈ (permOrbit s.σ c₀).biUnion s.cl ∨
      a.2 ∈ (permOrbit s.σ c₀).biUnion s.cl) → a ∈ s.G)
    {i j : Fin (permOrbit s.σ c₀).card}
    (hiJ : i ∈ orbJ s c₀ r_rem) (hjJ : j ∈ orbJ s c₀ r_rem)
    (hconsec : ∀ l : Fin (permOrbit s.σ c₀).card,
      cycDist (permOrbit s.σ c₀).card (cycSucc (by have := s.hcyc c₀; omega) i) l <
        cycDist (permOrbit s.σ c₀).card (cycSucc (by have := s.hcyc c₀; omega) i) j →
      l ∉ orbJ s c₀ r_rem) :
    HasWindingPath (by have := s.hcyc c₀; omega) (orbVc s c₀)
      (cycleSub F ((orbJ s c₀ r_rem).biUnion (orbVc s c₀)))
      (orbVc s c₀ (cycSucc (by have := s.hcyc c₀; omega) i))
      (orbVc s c₀ j) := by
  classical
  have hL : 0 < (permOrbit s.σ c₀).card := by have := s.hcyc c₀; omega
  let L := (permOrbit s.σ c₀).card
  let s₀ : Fin L := cycSucc hL i
  let d_ij : ℕ := cycDist L s₀ j
  have hd_lt : d_ij < L := Nat.mod_lt _ hL
  let S := (orbJ s c₀ r_rem).biUnion (orbVc s c₀)
  have hi_ch : isChosenBlack s r_rem (orbFun s.σ c₀ i) := (Finset.mem_filter.mp hiJ).2
  have hj_ch : isChosenBlack s r_rem (orbFun s.σ c₀ j) := (Finset.mem_filter.mp hjJ).2
  set b₁ := (s.σ.symm ^ (r_rem + 1)) (orbFun s.σ c₀ i)
  set b₂ := (s.σ.symm ^ (r_rem + 1)) (orbFun s.σ c₀ j)
  have hb₁ : b₁ ∈ redInClusters s.cl s.R := hi_ch
  have hb₂ : b₂ ∈ redInClusters s.cl s.R := hj_ch
  -- Show `r_rem + 2 ≤ d_ij`.
  have hd_ge : r_rem + 2 ≤ d_ij := by
    by_contra hlt
    push_neg at hlt
    have hstep1 : orbFun s.σ c₀ j = (s.σ ^ (d_ij + 1)) (orbFun s.σ c₀ i) := by
      have hj_eq : j = cycAdd hL s₀ d_ij := (cycAdd_cycDist hL s₀ j).symm
      rw [hj_eq, orbFun_cycAdd, orbFun_cycSucc, ← Equiv.Perm.mul_apply, ← pow_succ]
    have hstep2 : b₂ = (s.σ ^ (d_ij + 1)) b₁ := by
      dsimp only [b₂, b₁]
      rw [hstep1]
      have hcomm : (s.σ.symm ^ (r_rem + 1)) ((s.σ ^ (d_ij + 1)) (orbFun s.σ c₀ i)) =
          (s.σ ^ (d_ij + 1)) ((s.σ.symm ^ (r_rem + 1)) (orbFun s.σ c₀ i)) := by
        have h1 : ∀ a b : ℕ, (s.σ.symm ^ a) * (s.σ ^ b) = (s.σ ^ b) * (s.σ.symm ^ a) := by
          intro a b
          exact Commute.pow_pow (Commute.symm (by simp [Commute, SemiconjBy])) a b
        exact congrArg (fun π : Equiv.Perm (Fin s.k) => π (orbFun s.σ c₀ i))
          (h1 (r_rem + 1) (d_ij + 1))
      exact hcomm
    have h5 := (s.hRed5in b₁ hb₁).2 (d_ij + 1) (by omega) (by omega)
    rw [← hstep2, Finset.mem_union, not_or] at h5
    exact h5.2 hb₂
  let k_a : ℕ := d_ij - (r_rem + 2)
  let k_b : ℕ := d_ij - (r_rem + 1)
  have hkb : k_b = k_a + 1 := by omega
  have hkb_add : k_b + (r_rem + 1) = d_ij := by omega
  -- Identify `orbFun (cycAdd s₀ k_b) = b₂` and `orbFun (cycAdd s₀ k_a) = s.σ.symm b₂`.
  have hfun_kb : orbFun s.σ c₀ (cycAdd hL s₀ k_b) = b₂ := by
    have hj_eq : j = cycAdd hL s₀ d_ij := (cycAdd_cycDist hL s₀ j).symm
    have h1 : (s.σ ^ (r_rem + 1)) (orbFun s.σ c₀ (cycAdd hL s₀ k_b)) = orbFun s.σ c₀ j := by
      rw [orbFun_cycAdd, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, hkb_add, ← orbFun_cycAdd,
        ← hj_eq]
    dsimp only [b₂]
    rw [← h1, symm_pow_cancel]
  have hfun_ka : orbFun s.σ c₀ (cycAdd hL s₀ k_a) = s.σ.symm b₂ := by
    have h1 : s.σ (orbFun s.σ c₀ (cycAdd hL s₀ k_a)) = b₂ := by
      rw [← orbFun_cycSucc, ← cycAdd_succ, ← hkb, hfun_kb]
    exact (Equiv.eq_symm_apply s.σ).mpr h1
  have ha₂_out : orbFun s.σ c₀ (cycAdd hL s₀ k_a) ∈ redOutClusters s.cl s.R := by
    rw [hfun_ka]; exact (s.hRed5in b₂ hb₂).1
  -- Pick a vertex `u ∈ orbVc (cycAdd s₀ k_a)` with no red out-arc (via `hRed4`).
  obtain ⟨W, hWsub, hWcard, hWout, _⟩ := s.hRed4 _ (Or.inl ha₂_out)
  have hWlt : W.card < (orbVc s c₀ (cycAdd hL s₀ k_a)).card := by
    have hcard_eq : (orbVc s c₀ (cycAdd hL s₀ k_a)).card = m := s.hcard _
    have hm_real : (W.card : ℝ) < (m : ℝ) := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      linarith
    rw [hcard_eq]
    exact_mod_cast hm_real
  have hdiff_ne : (orbVc s c₀ (cycAdd hL s₀ k_a) \ W).Nonempty :=
    Finset.sdiff_nonempty.mpr (fun hsub => not_lt.mpr (Finset.card_le_card hsub) hWlt)
  obtain ⟨u, hu_diff⟩ := hdiff_ne
  have hu_cl : u ∈ orbVc s c₀ (cycAdd hL s₀ k_a) := (Finset.mem_sdiff.mp hu_diff).1
  have hu_notW : u ∉ W := (Finset.mem_sdiff.mp hu_diff).2
  -- The step `(u, ofPerm hF u)` goes from `orbVc (cycAdd s₀ k_a)` to `orbVc (cycAdd s₀ k_b)`.
  have hu_next : ofPerm hF u ∈ orbVc s c₀ (cycAdd hL s₀ k_b) := by
    have hmemF : (u, ofPerm hF u) ∈ F := (mem_of_ofPerm_eq hF).mpr rfl
    have huU : u ∈ (permOrbit s.σ c₀).biUnion s.cl :=
      Finset.mem_biUnion.mpr ⟨orbFun s.σ c₀ (cycAdd hL s₀ k_a), orbFun_mem s.σ c₀ _, hu_cl⟩
    have hmemG : (u, ofPerm hF u) ∈ s.G := hFG _ hmemF (Or.inl huU)
    have hnotR : (u, ofPerm hF u) ∉ s.R := fun hR => hu_notW (hWout _ hR hu_cl)
    obtain ⟨idx, h1, h2⟩ := s.hNonred _ hmemG hnotR
    have hidx : idx = orbFun s.σ c₀ (cycAdd hL s₀ k_a) := by
      by_contra hne
      exact Finset.disjoint_left.mp (s.hdisj idx _ hne) h1 hu_cl
    subst hidx
    dsimp only [orbVc]
    rw [hkb, cycAdd_succ, orbFun_cycSucc]
    exact h2
  -- Define winding reachability in `cycleSub F S`.
  let WRel : V → V → Prop := fun x y =>
    (x, y) ∈ cycleSub F S ∧ ∃ l : Fin L, x ∈ orbVc s c₀ l ∧ y ∈ orbVc s c₀ (cycSucc hL l)
  have hstep_in_sub : ∀ (l : Fin L) (x : V), x ∈ orbVc s c₀ l →
      ofPerm hF x ∈ orbVc s c₀ (cycSucc hL l) → WRel x (ofPerm hF x) := by
    intro l x hx hy
    have hxU : x ∈ incidentVerts (cycleSub F S) :=
      orbVc_subset_incidentVerts s hκ c₀ hr hF hFG l hx
    have hmemSub : (x, ofPerm hF x) ∈ cycleSub F S :=
      mem_cycleSub_iff.mpr ⟨(mem_of_ofPerm_eq hF).mpr rfl,
        (mem_incidentVerts_cycleSub hF S x).mp hxU⟩
    exact ⟨hmemSub, l, hx, hy⟩
  -- Part 1: Backward walk from `u ∈ orbVc (cycAdd s₀ k_a)` to some `u₀ ∈ orbVc s₀`.
  have hback : ∀ t : ℕ, t ≤ k_a →
      ∃ x ∈ orbVc s c₀ (cycAdd hL s₀ (k_a - t)), Relation.ReflTransGen WRel x u := by
    intro t
    induction t with
    | zero =>
      intro _; exact ⟨u, by simpa using hu_cl, Relation.ReflTransGen.refl⟩
    | succ t ih =>
      intro ht
      obtain ⟨x, hx, hxu⟩ := ih (by omega)
      -- Show `orbFun (cycAdd s₀ (k_a - t)) ∉ redInClusters`.
      have hnot_in : orbFun s.σ c₀ (cycAdd hL s₀ (k_a - t)) ∉ redInClusters s.cl s.R := by
        intro hin
        let l' := cycAdd hL s₀ (k_a - t + (r_rem + 1))
        have hl'_lt : k_a - t + (r_rem + 1) < d_ij := by omega
        have hl'_dist : cycDist L s₀ l' < d_ij := by
          rw [cycDist_cycAdd hL s₀ (lt_trans hl'_lt hd_lt)]; exact hl'_lt
        have hl'_J : l' ∈ orbJ s c₀ r_rem := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [isChosenBlack, l']
          rw [orbFun_cycAdd, add_comm (k_a - t) (r_rem + 1), pow_add s.σ (r_rem + 1) (k_a - t),
            Equiv.Perm.mul_apply, symm_pow_cancel, ← orbFun_cycAdd]
          exact hin
        exact hconsec l' hl'_dist hl'_J
      have hsucc_eq : cycSucc hL (cycAdd hL s₀ (k_a - (t + 1))) = cycAdd hL s₀ (k_a - t) := by
        rw [← cycAdd_succ]; congr 1; omega
      have hx' : x ∈ orbVc s c₀ (cycSucc hL (cycAdd hL s₀ (k_a - (t + 1)))) := by
        rwa [hsucc_eq]
      have hnot' : orbFun s.σ c₀ (cycSucc hL (cycAdd hL s₀ (k_a - (t + 1)))) ∉
          redInClusters s.cl s.R := by rwa [hsucc_eq]
      have hprev := nonred_in_step s c₀ hF hFG hnot' hx'
      have hstep : WRel ((ofPerm hF).symm x) x := by
        have h := hstep_in_sub (cycAdd hL s₀ (k_a - (t + 1))) ((ofPerm hF).symm x) hprev
          (by simpa [Equiv.apply_symm_apply] using hx')
        simpa [Equiv.apply_symm_apply] using h
      exact ⟨(ofPerm hF).symm x, hprev, Relation.ReflTransGen.head hstep hxu⟩
  obtain ⟨u₀, hu₀, hu₀_u⟩ := hback k_a le_rfl
  rw [Nat.sub_self, cycAdd_zero] at hu₀
  -- Part 2: Single step `u → ofPerm hF u`.
  have hu_step : WRel u (ofPerm hF u) :=
    hstep_in_sub (cycAdd hL s₀ k_a) u hu_cl (by rwa [← cycAdd_succ, ← hkb])
  -- Part 3: Forward walk from `ofPerm hF u ∈ orbVc (cycAdd s₀ k_b)` to `v₀ ∈ orbVc j`.
  have hfwd : ∀ t : ℕ, t ≤ r_rem + 1 →
      ∃ v ∈ orbVc s c₀ (cycAdd hL s₀ (k_b + t)), Relation.ReflTransGen WRel (ofPerm hF u) v := by
    intro t
    induction t with
    | zero =>
      intro _; exact ⟨ofPerm hF u, by simpa using hu_next, Relation.ReflTransGen.refl⟩
    | succ t ih =>
      intro ht
      obtain ⟨v, hv, huv⟩ := ih (by omega)
      have hnot_out : orbFun s.σ c₀ (cycAdd hL s₀ (k_b + t)) ∉ redOutClusters s.cl s.R := by
        have heq : orbFun s.σ c₀ (cycAdd hL s₀ (k_b + t)) = (s.σ ^ t) b₂ := by
          rw [orbFun_cycAdd, add_comm k_b t, pow_add, Equiv.Perm.mul_apply, ← orbFun_cycAdd,
            hfun_kb]
        rw [heq]
        by_cases ht0 : t = 0
        · rw [ht0, pow_zero, Equiv.Perm.one_apply]
          exact Finset.disjoint_right.mp s.hRed6 hb₂
        · have h5 := (s.hRed5in b₂ hb₂).2 t (by omega) (by omega)
          rw [Finset.mem_union, not_or] at h5
          exact h5.1
      have hv_next := nonred_out_step s c₀ hF hFG hnot_out hv
      have hstep := hstep_in_sub (cycAdd hL s₀ (k_b + t)) v hv hv_next
      refine ⟨ofPerm hF v, ?_, Relation.ReflTransGen.tail huv hstep⟩
      rwa [← cycAdd_succ] at hv_next
  obtain ⟨v₀, hv₀, huv₀⟩ := hfwd (r_rem + 1) le_rfl
  rw [hkb_add, cycAdd_cycDist] at hv₀
  exact ⟨u₀, hu₀, v₀, hv₀,
    Relation.ReflTransGen.trans hu₀_u (Relation.ReflTransGen.head hu_step huv₀)⟩

end Winding

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Merge
