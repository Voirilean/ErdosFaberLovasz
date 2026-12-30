import Mathlib
import ErdosFaberLovasz.Specs.Thm39Orientation
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux
import ErdosFaberLovasz.Impl.Thm39MergeL45.PermCycles
import ErdosFaberLovasz.Impl.Thm39MergeL45.SuperregMerge
import ErdosFaberLovasz.Impl.Thm39MergeL45.Main

/-!
# Proof of Osthus–Staden Lemma 4.5, general form (`Lemma45GeneralFixedStatement`)

Merges a 1-factor `F` supported on `U = incidentVerts F` into a directed Hamilton cycle
`C ⊆ F ∪ G` on `U` by replacing `F` on the `(ε, d)`-superregular pairs `(Vc i, Vc (cycSucc hk i))`
for `i ∈ J`. Directly adapts `ErdosFaberLovasz.Impl.Thm39MergeL45.Main.lemma45` to the support
`incidentVerts F` without requiring `Vc` to cover all vertices of `V`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.L45G.Main

open scoped BigOperators
open Finset
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux
open ErdosFaberLovasz.Impl.Thm39MergeL45.PermCycles
open ErdosFaberLovasz.Impl.Thm39MergeL45.SuperregMerge
open ErdosFaberLovasz.Impl.Thm39MergeL45.Main

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma mem_incidentVerts_of_mem_left {F : Finset (V × V)} {u v : V} (h : (u, v) ∈ F) :
    u ∈ incidentVerts F := by
  classical
  simp only [incidentVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inl ⟨v, h⟩

private lemma mem_incidentVerts_of_mem_right {F : Finset (V × V)} {u v : V} (h : (u, v) ∈ F) :
    v ∈ incidentVerts F := by
  classical
  simp only [incidentVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨u, h⟩

/-- A 1-factor `F` on its support `incidentVerts F` extends to a permutation `fF : Equiv.Perm V`
which agrees with `F` on `incidentVerts F` and is the identity outside `incidentVerts F`. -/
private lemma oneFactorOnSupport_to_perm {F : Finset (V × V)} (hF : IsOneFactorOnSupport F) :
    ∃ fF : Equiv.Perm V,
      (∀ u ∈ incidentVerts F, ∀ v : V, (u, v) ∈ F ↔ fF u = v) ∧
      (∀ u ∈ incidentVerts F, fF u ∈ incidentVerts F) ∧
      (∀ u ∉ incidentVerts F, fF u = u) := by
  classical
  have hout : ∀ u ∈ incidentVerts F, ∃! v : V, (u, v) ∈ F := by
    intro u hu
    have hcard : (F.filter (fun a => a.1 = u)).card = 1 := (hF.2 u hu).1
    rcases Finset.card_eq_one.mp hcard with ⟨⟨u', v⟩, hsing⟩
    have hmem : (u', v) ∈ F.filter (fun a => a.1 = u) := by rw [hsing]; simp
    simp only [Finset.mem_filter] at hmem
    rcases hmem with ⟨huvF, hu'⟩
    rw [hu'] at huvF hsing
    refine ⟨v, huvF, fun w hw => ?_⟩
    have hwm : (u, w) ∈ F.filter (fun a => a.1 = u) := Finset.mem_filter.mpr ⟨hw, rfl⟩
    rw [hsing, Finset.mem_singleton] at hwm
    exact congrArg Prod.snd hwm
  have hin : ∀ v ∈ incidentVerts F, ∃! u : V, (u, v) ∈ F := by
    intro v hv
    have hcard : (F.filter (fun a => a.2 = v)).card = 1 := (hF.2 v hv).2
    rcases Finset.card_eq_one.mp hcard with ⟨⟨u, v'⟩, hsing⟩
    have hmem : (u, v') ∈ F.filter (fun a => a.2 = v) := by rw [hsing]; simp
    simp only [Finset.mem_filter] at hmem
    rcases hmem with ⟨huvF, hv'⟩
    rw [hv'] at huvF hsing
    refine ⟨u, huvF, fun w hw => ?_⟩
    have hwm : (w, v) ∈ F.filter (fun a => a.2 = v) := Finset.mem_filter.mpr ⟨hw, rfl⟩
    rw [hsing, Finset.mem_singleton] at hwm
    exact congrArg Prod.fst hwm
  let f : V → V := fun u =>
    if hu : u ∈ incidentVerts F then Classical.choose (hout u hu) else u
  have hf_mem : ∀ u (hu : u ∈ incidentVerts F), (u, f u) ∈ F := by
    intro u hu
    simp only [f, dif_pos hu]
    exact (Classical.choose_spec (hout u hu)).1
  have hf_uniq : ∀ u (hu : u ∈ incidentVerts F) (v : V), (u, v) ∈ F → v = f u := by
    intro u hu v huv
    simp only [f, dif_pos hu]
    exact (Classical.choose_spec (hout u hu)).2 v huv
  have hf_in_U : ∀ u ∈ incidentVerts F, f u ∈ incidentVerts F := fun u hu =>
    mem_incidentVerts_of_mem_right (hf_mem u hu)
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ h
    by_cases h1 : u₁ ∈ incidentVerts F <;> by_cases h2 : u₂ ∈ incidentVerts F
    · have hvU : f u₂ ∈ incidentVerts F := hf_in_U u₂ h2
      rcases hin (f u₂) hvU with ⟨u, _, hu_uniq⟩
      have hu1 : u₁ = u := hu_uniq u₁ (h ▸ hf_mem u₁ h1)
      have hu2 : u₂ = u := hu_uniq u₂ (hf_mem u₂ h2)
      exact hu1.trans hu2.symm
    · exfalso
      have hfu1 : f u₁ ∈ incidentVerts F := hf_in_U u₁ h1
      have hfu2 : f u₂ = u₂ := dif_neg h2
      exact h2 (hfu2 ▸ h ▸ hfu1)
    · exfalso
      have hfu2 : f u₂ ∈ incidentVerts F := hf_in_U u₂ h2
      have hfu1 : f u₁ = u₁ := dif_neg h1
      exact h1 (hfu1 ▸ h.symm ▸ hfu2)
    · simp only [f, dif_neg h1, dif_neg h2] at h
      exact h
  let fF : Equiv.Perm V := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨fF, ?_, hf_in_U, fun u hu => dif_neg hu⟩
  intro u hu v
  constructor
  · intro huv; exact (hf_uniq u hu v huv).symm
  · intro huv; rw [← huv]; exact hf_mem u hu

private lemma iterate_mem_incidentVerts {F : Finset (V × V)} {fF : Equiv.Perm V}
    (hfU : ∀ u ∈ incidentVerts F, fF u ∈ incidentVerts F)
    {u : V} (hu : u ∈ incidentVerts F) (n : ℕ) :
    (fF^[n]) u ∈ incidentVerts F := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hfU _ ih

private lemma reflTransGen_iff_iterate_on {F : Finset (V × V)} {fF : Equiv.Perm V}
    (hfF : ∀ u ∈ incidentVerts F, ∀ v : V, (u, v) ∈ F ↔ fF u = v)
    (hfU : ∀ u ∈ incidentVerts F, fF u ∈ incidentVerts F)
    {u : V} (hu : u ∈ incidentVerts F) (v : V) :
    Relation.ReflTransGen (fun x y => (x, y) ∈ F) u v ↔ ∃ n : ℕ, (fF^[n]) u = v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨n, rfl⟩
      have hmem : (fF^[n]) u ∈ incidentVerts F := iterate_mem_incidentVerts hfU hu n
      rw [hfF _ hmem] at hstep
      exact ⟨n + 1, by rw [Function.iterate_succ_apply', hstep]⟩
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hmem : (fF^[n]) u ∈ incidentVerts F := iterate_mem_incidentVerts hfU hu n
      exact Relation.ReflTransGen.tail ih ((hfF _ hmem _).mpr rfl)

/-- A permutation `f : Equiv.Perm V` preserving `U` and forming a single cycle on `U`
(with `3 ≤ U.card`) yields a directed Hamilton cycle on `U`. -/
private lemma isDirHamiltonCycleOn_of_single_cycle {D : Finset (V × V)} {U : Finset V}
    (hU : 3 ≤ U.card) (f : Equiv.Perm V)
    (hfU : ∀ v ∈ U, f v ∈ U)
    (hsub : ∀ v ∈ U, (v, f v) ∈ D)
    (hsingle : ∀ u ∈ U, ∀ v ∈ U, SameCycle f u v) :
    IsDirHamiltonCycleOn D (U.image (fun v => (v, f v))) U := by
  refine ⟨hU, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨v, hv, rfl⟩
    exact hsub v hv
  · have hpos : 0 < U.card := by omega
    rcases Finset.card_pos.mp hpos with ⟨v0_val, hv0_mem⟩
    let W := {v : V // v ∈ U}
    have hfW_inj : Function.Injective (fun x : W => (⟨f x.1, hfU x.1 x.2⟩ : W)) := by
      intro x₁ x₂ h
      exact Subtype.ext (f.injective (congrArg Subtype.val h))
    let fW : Equiv.Perm W :=
      Equiv.ofBijective (fun x : W => ⟨f x.1, hfU x.1 x.2⟩)
        (Finite.injective_iff_bijective.mp hfW_inj)
    have hfW_iter : ∀ (n : ℕ) (x : W), ((fW^[n]) x).1 = (f^[n]) x.1 := by
      intro n x
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg f ih
    have hsingle_W : ∀ x y : W, SameCycle fW x y := by
      intro x y
      rcases hsingle x.1 x.2 y.1 y.2 with ⟨n, hn⟩
      refine ⟨n, Subtype.ext ?_⟩
      rw [hfW_iter n x, hn]
    let v₀ : W := ⟨v0_val, hv0_mem⟩
    have hL : cycleLen fW v₀ = U.card := by
      have h1 : (Finset.univ : Finset (Fin (cycleLen fW v₀))).card = (Finset.univ : Finset W).card := by
        refine Finset.card_bij (fun (i : Fin (cycleLen fW v₀)) _ => (fW^[i.1]) v₀)
          (fun _ _ => Finset.mem_univ _)
          (fun i _ j _ hij => Fin.ext (iterate_inj_on_lt_cycleLen fW v₀ i.2 j.2 hij))
          (fun x _ => ?_)
        rcases hsingle_W v₀ x with ⟨n, rfl⟩
        refine ⟨⟨n % cycleLen fW v₀, Nat.mod_lt n (cycleLen_pos fW v₀)⟩, Finset.mem_univ _, ?_⟩
        exact (iterate_mod_cycleLen fW v₀ n).symm
      simpa only [Finset.card_univ, Fintype.card_fin, W, Fintype.card_coe] using h1
    let g : Fin U.card → V := fun i => ((fW^[i.1]) v₀).1
    have hg_inj : Function.Injective g := by
      intro i j hij
      have hW : (fW^[i.1]) v₀ = (fW^[j.1]) v₀ := Subtype.ext hij
      exact Fin.ext (iterate_inj_on_lt_cycleLen fW v₀
        (lt_of_lt_of_eq i.2 hL.symm) (lt_of_lt_of_eq j.2 hL.symm) hW)
    have hg_img : Finset.univ.image g = U := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ((fW^[i.1]) v₀).2
      · intro hv
        rcases hsingle_W v₀ ⟨v, hv⟩ with ⟨n, hn⟩
        have hlt : n % cycleLen fW v₀ < U.card := by
          rw [← hL]; exact Nat.mod_lt n (cycleLen_pos fW v₀)
        refine ⟨⟨n % cycleLen fW v₀, hlt⟩, ?_⟩
        dsimp only [g]
        rw [← iterate_mod_cycleLen fW v₀ n, hn]
    have hg_succ : ∀ i : Fin U.card,
        g ⟨(i.1 + 1) % U.card, Nat.mod_lt _ hpos⟩ = f (g i) := by
      intro i
      dsimp only [g]
      have hmod : (i.1 + 1) % U.card = (i.1 + 1) % cycleLen fW v₀ := by rw [hL]
      rw [hmod, ← iterate_mod_cycleLen fW v₀ (i.1 + 1), Function.iterate_succ_apply']
      rfl
    refine ⟨g, hg_inj, hg_img, ?_⟩
    ext ⟨u, v⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hwU, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      have hwimg : w ∈ Finset.univ.image g := by rw [hg_img]; exact hwU
      rcases Finset.mem_image.mp hwimg with ⟨i, _, hi⟩
      refine ⟨i, Prod.ext hi ?_⟩
      rw [hg_succ i, hi]
    · rintro ⟨i, h⟩
      refine ⟨g i, ((fW^[i.1]) v₀).2, ?_⟩
      rw [← hg_succ i]
      exact h

end Helpers

/-! ### Main proof of Osthus–Staden Lemma 4.5 (general form, fixed) -/

set_option maxHeartbeats 800000 in
/-- **Lemma 4.5 of Osthus–Staden, general form (fixed)** (`Lemma45GeneralFixedStatement`). -/
theorem lemma45_general_fixed : Lemma45GeneralFixedStatement := by
  intro ε d hε hε1 hd hd1 hεd
  refine ⟨max 3 (Nat.ceil ((5 : ℝ) / ε) + 1), le_max_left _ _, ?_⟩
  intro m hm V _ _ k hk hk3 Vc hVc_card hVc_disj J G F hJ_ne hVc_sub hG_reg hF hF_match hreach hwinding
  have hm3 : 3 ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : 1 ≤ m := by omega
  have hm_div : (5 : ℝ) / ε ≤ (m : ℝ) := by
    have h1 : Nat.ceil ((5 : ℝ) / ε) ≤ m := by
      have := le_trans (le_max_right 3 (Nat.ceil ((5 : ℝ) / ε) + 1)) hm
      omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hVc_uniq : ∀ i j : Fin k, ∀ v : V, v ∈ Vc i → v ∈ Vc j → i = j := by
    intro i j v hi hj
    by_contra hne
    exact Finset.disjoint_left.mp (hVc_disj i j hne) hi hj
  set U : Finset V := incidentVerts F
  have hU_ge3 : 3 ≤ U.card := by
    calc 3 ≤ m := hm3
      _ = (Vc ⟨0, hk⟩).card := (hVc_card ⟨0, hk⟩).symm
      _ ≤ U.card := Finset.card_le_card (hVc_sub ⟨0, hk⟩)
  rcases oneFactorOnSupport_to_perm hF with ⟨fF, hfF, hfU, hfNotU⟩
  -- Define the junction sets `Tset = ⋃_{i ∈ J} Vc i` and `Sset = ⋃_{i ∈ J} Vc (i + 1)`.
  let Tset : Finset V := J.biUnion Vc
  let Sset : Finset V := J.biUnion (fun i => Vc (cycSucc hk i))
  have hTset_sub : Tset ⊆ U := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
    exact hVc_sub i hxi
  have hSset_sub : Sset ⊆ U := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨i, _, hyi⟩
    exact hVc_sub (cycSucc hk i) hyi
  let T := {x : V // x ∈ Tset}
  let S := {y : V // y ∈ Sset}
  have hcard_T : Fintype.card T = J.card * m := by
    rw [Fintype.card_coe]
    have hdisj : (J : Set (Fin k)).PairwiseDisjoint Vc := by
      intro i _ j _ hne; exact hVc_disj i j hne
    rw [Finset.card_biUnion hdisj]
    simp [hVc_card]
  have hcard_S : Fintype.card S = J.card * m := by
    rw [Fintype.card_coe]
    have hdisj : (J : Set (Fin k)).PairwiseDisjoint (fun i => Vc (cycSucc hk i)) := by
      intro i _ j _ hne
      exact hVc_disj _ _ (fun h => hne ((cycSucc_bijective hk).1 h))
    rw [Finset.card_biUnion hdisj]
    simp [hVc_card]
  have hfF_T : ∀ x : V, x ∈ Tset → fF x ∈ Sset := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, hiJ, hxi⟩
    rcases (hF_match i hiJ).1 x hxi with ⟨b, ⟨hb, hxbF⟩, _⟩
    have hfb : fF x = b := (hfF x (hVc_sub i hxi) b).mp hxbF
    rw [hfb]
    exact Finset.mem_biUnion.mpr ⟨i, hiJ, hb⟩
  have hfF_inv_S : ∀ y : V, y ∈ Sset → fF.symm y ∈ Tset := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨i, hiJ, hyi⟩
    rcases (hF_match i hiJ).2 y hyi with ⟨a, ⟨ha, hayF⟩, _⟩
    have hfa : fF a = y := (hfF a (hVc_sub i ha) y).mp hayF
    have hinv : fF.symm y = a := by rw [← hfa, Equiv.symm_apply_apply]
    rw [hinv]
    exact Finset.mem_biUnion.mpr ⟨i, hiJ, ha⟩
  -- Path contraction `π : S ≃ T` via first-hit time of `fF` into `Tset`.
  have hex_hit : ∀ v : V, v ∈ U → ∃ n : ℕ, (fF^[n]) v ∈ Tset := by
    intro v hv
    rcases hreach v hv with ⟨u, huv, i, hiJ, hui⟩
    rcases (reflTransGen_iff_iterate_on hfF hfU hv u).mp huv with ⟨n, rfl⟩
    exact ⟨n, Finset.mem_biUnion.mpr ⟨i, hiJ, hui⟩⟩
  let hitTime : ∀ v : V, v ∈ U → ℕ := fun v hv => Nat.find (hex_hit v hv)
  have hitTime_mem : ∀ v (hv : v ∈ U), (fF^[hitTime v hv]) v ∈ Tset :=
    fun v hv => Nat.find_spec (hex_hit v hv)
  have hitTime_min : ∀ v (hv : v ∈ U), ∀ j < hitTime v hv, (fF^[j]) v ∉ Tset :=
    fun v hv j hj => Nat.find_min (hex_hit v hv) hj
  let πFun : S → T := fun y =>
    ⟨(fF^[hitTime y.1 (hSset_sub y.2)]) y.1, hitTime_mem y.1 (hSset_sub y.2)⟩
  have hπ_inj_aux : ∀ y₁ y₂ : S, πFun y₁ = πFun y₂ →
      hitTime y₁.1 (hSset_sub y₁.2) ≤ hitTime y₂.1 (hSset_sub y₂.2) → y₁ = y₂ := by
    intro y₁ y₂ h hle
    have hval : (fF^[hitTime y₁.1 (hSset_sub y₁.2)]) y₁.1 =
                (fF^[hitTime y₂.1 (hSset_sub y₂.2)]) y₂.1 := congrArg Subtype.val h
    by_cases hlt : hitTime y₁.1 (hSset_sub y₁.2) < hitTime y₂.1 (hSset_sub y₂.2)
    · exfalso
      set d := hitTime y₂.1 (hSset_sub y₂.2) - hitTime y₁.1 (hSset_sub y₁.2)
      have hd_pos : 0 < d := by omega
      have h1 : (fF^[hitTime y₁.1 (hSset_sub y₁.2)]) y₁.1 =
                (fF^[hitTime y₁.1 (hSset_sub y₁.2)]) ((fF^[d]) y₂.1) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle]; exact hval
      have hy1 : y₁.1 = (fF^[d]) y₂.1 :=
        (fF.bijective.iterate (hitTime y₁.1 (hSset_sub y₁.2))).1 h1
      have hy1' : y₁.1 = fF ((fF^[d - 1]) y₂.1) := by
        have hd1 : d = (d - 1) + 1 := by omega
        have hstep : (fF^[d]) y₂.1 = fF ((fF^[d - 1]) y₂.1) := by
          conv_lhs => rw [hd1]
          exact Function.iterate_succ_apply' fF (d - 1) y₂.1
        exact hy1.trans hstep
      have hprev : (fF^[d - 1]) y₂.1 = fF.symm y₁.1 := by
        rw [hy1', Equiv.symm_apply_apply]
      have hmem : (fF^[d - 1]) y₂.1 ∈ Tset := by
        rw [hprev]; exact hfF_inv_S y₁.1 y₁.2
      exact hitTime_min y₂.1 (hSset_sub y₂.2) (d - 1) (by omega) hmem
    · have heq : hitTime y₁.1 (hSset_sub y₁.2) = hitTime y₂.1 (hSset_sub y₂.2) := by omega
      rw [heq] at hval
      exact Subtype.ext ((fF.bijective.iterate (hitTime y₂.1 (hSset_sub y₂.2))).1 hval)
  have hπ_inj : Function.Injective πFun := by
    intro y₁ y₂ h
    rcases le_total (hitTime y₁.1 (hSset_sub y₁.2)) (hitTime y₂.1 (hSset_sub y₂.2)) with hle | hle
    · exact hπ_inj_aux y₁ y₂ h hle
    · exact (hπ_inj_aux y₂ y₁ h.symm hle).symm
  let π : S ≃ T :=
    Equiv.ofBijective πFun
      ((Fintype.bijective_iff_injective_and_card πFun).mpr ⟨hπ_inj, by rw [hcard_S, hcard_T]⟩)
  -- Valid matching families `M : T ≃ S` respecting `(Vc i, Vc (i+1))` and contained in `G`.
  let ValidM (M : T ≃ S) : Prop :=
    (∀ i ∈ J, ∀ x : T, x.1 ∈ Vc i → (M x).1 ∈ Vc (cycSucc hk i)) ∧
    (∀ x : T, (x.1, (M x).1) ∈ G)
  -- Step 1: Initial valid matching `M₀ : T ≃ S` via Hall's theorem on each `i ∈ J`.
  have hex_M0 : ∃ M₀ : T ≃ S, ValidM M₀ := by
    have hHall : ∀ i : {i // i ∈ J},
        ∃ Mi : {a // a ∈ Vc i.1} ≃ {b // b ∈ Vc (cycSucc hk i.1)},
          ∀ a : {a // a ∈ Vc i.1}, (a.1, (Mi a).1) ∈ G := by
      intro i
      exact exists_perfectMatching_of_superregular hε hd hεd hm_pos
        (hVc_card i.1) (hVc_card (cycSucc hk i.1)) (hG_reg i.1 i.2)
    choose Mi hMi using hHall
    let clOfT : T → {i // i ∈ J} := fun x =>
      let h := Finset.mem_biUnion.mp x.2
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩
    have hcl_mem : ∀ x : T, x.1 ∈ Vc (clOfT x).1 := fun x =>
      (Classical.choose_spec (Finset.mem_biUnion.mp x.2)).2
    let M0Fun : T → S := fun x =>
      ⟨(Mi (clOfT x) ⟨x.1, hcl_mem x⟩).1,
        Finset.mem_biUnion.mpr ⟨(clOfT x).1, (clOfT x).2, (Mi (clOfT x) ⟨x.1, hcl_mem x⟩).2⟩⟩
    have hM0_inj : Function.Injective M0Fun := by
      intro x₁ x₂ h
      have hval : (Mi (clOfT x₁) ⟨x₁.1, hcl_mem x₁⟩).1 =
                  (Mi (clOfT x₂) ⟨x₂.1, hcl_mem x₂⟩).1 := congrArg Subtype.val h
      have hmem1 : (Mi (clOfT x₁) ⟨x₁.1, hcl_mem x₁⟩).1 ∈ Vc (cycSucc hk (clOfT x₁).1) :=
        (Mi (clOfT x₁) ⟨x₁.1, hcl_mem x₁⟩).2
      have hmem2 : (Mi (clOfT x₁) ⟨x₁.1, hcl_mem x₁⟩).1 ∈ Vc (cycSucc hk (clOfT x₂).1) :=
        hval ▸ (Mi (clOfT x₂) ⟨x₂.1, hcl_mem x₂⟩).2
      have hcl_eq : clOfT x₁ = clOfT x₂ :=
        Subtype.ext ((cycSucc_bijective hk).1 (hVc_uniq _ _ _ hmem1 hmem2))
      have hMi_inj : ∀ (c₁ c₂ : {i // i ∈ J}) (hc : c₁ = c₂)
          (a₁ : {a // a ∈ Vc c₁.1}) (a₂ : {a // a ∈ Vc c₂.1}),
          (Mi c₁ a₁).1 = (Mi c₂ a₂).1 → a₁.1 = a₂.1 := by
        rintro c _ rfl a₁ a₂ h
        exact congrArg Subtype.val ((Mi c).injective (Subtype.ext h))
      have hx_eq : x₁.1 = x₂.1 :=
        hMi_inj (clOfT x₁) (clOfT x₂) hcl_eq ⟨x₁.1, hcl_mem x₁⟩ ⟨x₂.1, hcl_mem x₂⟩ hval
      exact Subtype.ext hx_eq
    let M₀ : T ≃ S :=
      Equiv.ofBijective M0Fun
        ((Fintype.bijective_iff_injective_and_card M0Fun).mpr ⟨hM0_inj, by rw [hcard_T, hcard_S]⟩)
    refine ⟨M₀, ?_, ?_⟩
    · intro i hiJ x hxi
      have hcl : (clOfT x).1 = i := hVc_uniq _ _ x.1 (hcl_mem x) hxi
      have hmem : (M₀ x).1 ∈ Vc (cycSucc hk (clOfT x).1) :=
        (Mi (clOfT x) ⟨x.1, hcl_mem x⟩).2
      rwa [hcl] at hmem
    · intro x
      exact hMi (clOfT x) ⟨x.1, hcl_mem x⟩
  -- Step 2: Global merging induction — minimize `numCycles (M.trans π)` until every `Vc i` (`i ∈ J`)
  -- lies in a single cycle of `M.trans π`.
  have hex_mono : ∃ M : T ≃ S, ValidM M ∧
      ∀ i ∈ J, ∀ u v : T, u.1 ∈ Vc i → v.1 ∈ Vc i → SameCycle (M.trans π) u v := by
    have hind : ∀ n : ℕ, ∀ M : T ≃ S, ValidM M → numCycles (M.trans π) = n →
        ∃ M' : T ≃ S, ValidM M' ∧
          ∀ i ∈ J, ∀ u v : T, u.1 ∈ Vc i → v.1 ∈ Vc i → SameCycle (M'.trans π) u v := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro M hM hn
        by_cases hmono : ∀ i ∈ J, ∀ u v : T, u.1 ∈ Vc i → v.1 ∈ Vc i → SameCycle (M.trans π) u v
        · exact ⟨M, hM, hmono⟩
        · push_neg at hmono
          rcases hmono with ⟨i, hiJ, u, v, hui, hvi, huv⟩
          let Ai : Finset T := Finset.univ.filter (fun x : T => x.1 ∈ Vc i)
          let Hi : Finset (T × T) :=
            Finset.univ.filter (fun p : T × T => p.1 ∈ Ai ∧ p.2 ∈ Ai ∧ (p.1.1, (M p.2).1) ∈ G)
          let eA : {x : T // x ∈ Ai} ≃ {a : V // a ∈ Vc i} :=
            { toFun := fun x => ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
              invFun := fun a =>
                ⟨⟨a.1, Finset.mem_biUnion.mpr ⟨i, hiJ, a.2⟩⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
              left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
              right_inv := fun _ => Subtype.ext rfl }
          have hM_Ai : ∀ x : T, x ∈ Ai → (M x).1 ∈ Vc (cycSucc hk i) := fun x hx =>
            hM.1 i hiJ x (Finset.mem_filter.mp hx).2
          have hM_inv_Ai : ∀ b : {b : V // b ∈ Vc (cycSucc hk i)},
              M.symm ⟨b.1, Finset.mem_biUnion.mpr ⟨i, hiJ, b.2⟩⟩ ∈ Ai := by
            intro b
            set x := M.symm ⟨b.1, Finset.mem_biUnion.mpr ⟨i, hiJ, b.2⟩⟩
            rcases Finset.mem_biUnion.mp x.2 with ⟨j, hjJ, hxj⟩
            have hMx : (M x).1 ∈ Vc (cycSucc hk j) := hM.1 j hjJ x hxj
            have hMxb : (M x).1 = b.1 := congrArg Subtype.val (M.apply_symm_apply _)
            have hji : j = i :=
              (cycSucc_bijective hk).1 (hVc_uniq _ _ (M x).1 hMx (hMxb ▸ b.2))
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji ▸ hxj⟩
          let eB : {x : T // x ∈ Ai} ≃ {b : V // b ∈ Vc (cycSucc hk i)} :=
            { toFun := fun x => ⟨(M x.1).1, hM_Ai x.1 x.2⟩
              invFun := fun b =>
                ⟨M.symm ⟨b.1, Finset.mem_biUnion.mpr ⟨i, hiJ, b.2⟩⟩, hM_inv_Ai b⟩
              left_inv := fun x => by
                apply Subtype.ext
                exact M.symm_apply_apply x.1
              right_inv := fun b => by
                dsimp only
                apply Subtype.ext
                exact congrArg (fun (s : S) => s.1)
                  (M.apply_symm_apply ⟨b.1, Finset.mem_biUnion.mpr ⟨i, hiJ, b.2⟩⟩) }
          have hAi_card : Ai.card = m := by
            have h1 := Fintype.card_congr eA
            simpa only [Fintype.card_coe, hVc_card i] using h1
          have hHi_reg : IsSuperregular ε d Hi Ai Ai := by
            refine isSuperregular_transfer (hG_reg i hiJ) eA eB (fun x y => ?_)
            simp only [Hi, Finset.mem_filter, Finset.mem_univ, true_and, x.2, y.2, eA, eB,
              Equiv.coe_fn_mk]
          have hsplit : ∃ u' ∈ Ai, ∃ v' ∈ Ai, ¬ SameCycle (M.trans π) u' v' :=
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩,
             v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩, huv⟩
          have hstep : ∀ c : Equiv.Perm T,
              (∀ x : T, x ∉ Ai → c x = x) →
              (∀ x : T, x ∈ Ai → c x ∈ Ai) →
              (∀ x : T, x ∈ Ai → (x.1, (M (c x)).1) ∈ G) →
              numCycles ((M.trans π) * c) < numCycles (M.trans π) →
              ∃ M' : T ≃ S, ValidM M' ∧
                ∀ j ∈ J, ∀ u' v' : T, u'.1 ∈ Vc j → v'.1 ∈ Vc j → SameCycle (M'.trans π) u' v' := by
            intro c hc_out hc_in hc_G hlt
            let M1 : T ≃ S := c.trans M
            have hM1_valid : ValidM M1 := by
              constructor
              · intro j hjJ x hxj
                by_cases hxAi : x ∈ Ai
                · have hji : j = i := hVc_uniq j i x.1 hxj (Finset.mem_filter.mp hxAi).2
                  subst hji
                  exact hM_Ai (c x) (hc_in x hxAi)
                · change (M (c x)).1 ∈ Vc (cycSucc hk j)
                  rw [hc_out x hxAi]
                  exact hM.1 j hjJ x hxj
              · intro x
                by_cases hxAi : x ∈ Ai
                · exact hc_G x hxAi
                · change (x.1, (M (c x)).1) ∈ G
                  rw [hc_out x hxAi]
                  exact hM.2 x
            have hσ_eq : M1.trans π = (M.trans π) * c := by
              ext x; rfl
            exact ih (numCycles (M1.trans π)) (by rw [hσ_eq, ← hn]; exact hlt) M1 hM1_valid rfl
          rcases exists_local_merge hε hd hd1 hεd hm_div hAi_card hHi_reg (M.trans π) hsplit with
            ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hne12, hne13, hne23, h12, h23, h31, hlt⟩ |
            ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, hne12, hne13, hne14, hne23, hne24, hne34,
              h12, h23, h34, h41, hlt⟩
          · have hG12 : (a₁.1, (M a₂).1) ∈ G := (Finset.mem_filter.mp h12).2.2.2
            have hG23 : (a₂.1, (M a₃).1) ∈ G := (Finset.mem_filter.mp h23).2.2.2
            have hG31 : (a₃.1, (M a₁).1) ∈ G := (Finset.mem_filter.mp h31).2.2.2
            refine hstep (c3 a₁ a₂ a₃) ?_ ?_ ?_ hlt
            · intro x hx
              exact c3_apply_other (fun h => hx (h ▸ ha₁)) (fun h => hx (h ▸ ha₂)) (fun h => hx (h ▸ ha₃))
            · intro x hx
              by_cases h1 : x = a₁
              · rw [h1, c3_apply_1 hne12 hne13 hne23]; exact ha₂
              · by_cases h2 : x = a₂
                · rw [h2, c3_apply_2 hne12 hne13 hne23]; exact ha₃
                · by_cases h3 : x = a₃
                  · rw [h3, c3_apply_3 hne12 hne13 hne23]; exact ha₁
                  · rw [c3_apply_other h1 h2 h3]; exact hx
            · intro x hx
              by_cases h1 : x = a₁
              · subst h1; rw [c3_apply_1 hne12 hne13 hne23]; exact hG12
              · by_cases h2 : x = a₂
                · subst h2; rw [c3_apply_2 hne12 hne13 hne23]; exact hG23
                · by_cases h3 : x = a₃
                  · subst h3; rw [c3_apply_3 hne12 hne13 hne23]; exact hG31
                  · rw [c3_apply_other h1 h2 h3]; exact hM.2 x
          · have hG12 : (a₁.1, (M a₂).1) ∈ G := (Finset.mem_filter.mp h12).2.2.2
            have hG23 : (a₂.1, (M a₃).1) ∈ G := (Finset.mem_filter.mp h23).2.2.2
            have hG34 : (a₃.1, (M a₄).1) ∈ G := (Finset.mem_filter.mp h34).2.2.2
            have hG41 : (a₄.1, (M a₁).1) ∈ G := (Finset.mem_filter.mp h41).2.2.2
            refine hstep (c4 a₁ a₂ a₃ a₄) ?_ ?_ ?_ hlt
            · intro x hx
              exact c4_apply_other (fun h => hx (h ▸ ha₁)) (fun h => hx (h ▸ ha₂))
                (fun h => hx (h ▸ ha₃)) (fun h => hx (h ▸ ha₄))
            · intro x hx
              by_cases h1 : x = a₁
              · rw [h1, c4_apply_1 hne12 hne13 hne14 hne23 hne24 hne34]; exact ha₂
              · by_cases h2 : x = a₂
                · rw [h2, c4_apply_2 hne12 hne13 hne14 hne23 hne24 hne34]; exact ha₃
                · by_cases h3 : x = a₃
                  · rw [h3, c4_apply_3 hne12 hne13 hne14 hne23 hne24 hne34]; exact ha₄
                  · by_cases h4 : x = a₄
                    · rw [h4, c4_apply_4 hne12 hne13 hne14 hne23 hne24 hne34]; exact ha₁
                    · rw [c4_apply_other h1 h2 h3 h4]; exact hx
            · intro x hx
              by_cases h1 : x = a₁
              · subst h1; rw [c4_apply_1 hne12 hne13 hne14 hne23 hne24 hne34]; exact hG12
              · by_cases h2 : x = a₂
                · subst h2; rw [c4_apply_2 hne12 hne13 hne14 hne23 hne24 hne34]; exact hG23
                · by_cases h3 : x = a₃
                  · subst h3; rw [c4_apply_3 hne12 hne13 hne14 hne23 hne24 hne34]; exact hG34
                  · by_cases h4 : x = a₄
                    · subst h4; rw [c4_apply_4 hne12 hne13 hne14 hne23 hne24 hne34]; exact hG41
                    · rw [c4_apply_other h1 h2 h3 h4]; exact hM.2 x
    rcases hex_M0 with ⟨M₀, hM₀⟩
    exact hind (numCycles (M₀.trans π)) M₀ hM₀ rfl
  rcases hex_mono with ⟨M, hM, hmono⟩
  set σ : Equiv.Perm T := M.trans π
  -- Step 3: Use `HasWindingPath` to show all clusters `Vc i` (`i ∈ J`) lie in the SAME cycle of `σ`.
  have hM_symm_mem : ∀ i ∈ J, ∀ y : S, y.1 ∈ Vc (cycSucc hk i) → (M.symm y).1 ∈ Vc i := by
    intro i hiJ y hy
    set x := M.symm y
    rcases Finset.mem_biUnion.mp x.2 with ⟨j, hjJ, hxj⟩
    have hMx : (M x).1 ∈ Vc (cycSucc hk j) := hM.1 j hjJ x hxj
    have hMxy : (M x).1 = y.1 := congrArg Subtype.val (M.apply_symm_apply y)
    have hji : j = i := (cycSucc_bijective hk).1 (hVc_uniq _ _ (M x).1 hMx (hMxy ▸ hy))
    exact hji ▸ hxj
  have hwind_trace : ∀ (a : Fin k) (u v : V), u ∈ Vc a →
      Relation.ReflTransGen
        (fun x y => (x, y) ∈ F ∧ ∃ l : Fin k, x ∈ Vc l ∧ y ∈ Vc (cycSucc hk l)) u v →
      ∃ t : ℕ, (fF^[t]) u = v ∧ ∀ s ≤ t, (fF^[s]) u ∈ Vc ((cycSucc hk)^[s] a) := by
    intro a u v hu hw
    induction hw with
    | refl =>
      refine ⟨0, rfl, fun s hs => ?_⟩
      have hs0 : s = 0 := by omega
      subst hs0; exact hu
    | @tail b c _ hstep ih =>
      rcases ih with ⟨t, htu, hcl⟩
      rcases hstep with ⟨hFstep, l, hl1, hl2⟩
      have hl_eq : l = (cycSucc hk)^[t] a := hVc_uniq _ _ _ hl1 (htu ▸ hcl t le_rfl)
      have hbU : b ∈ U := hVc_sub l hl1
      have hy_eq : (fF^[t + 1]) u = c := by
        rw [Function.iterate_succ_apply', htu]
        exact (hfF b hbU c).mp hFstep
      refine ⟨t + 1, hy_eq, fun s hs => ?_⟩
      by_cases hst : s ≤ t
      · exact hcl s hst
      · have hs1 : s = t + 1 := by omega
        subst hs1
        rw [hy_eq, Function.iterate_succ_apply', ← hl_eq]
        exact hl2
  have hnext_same : ∀ i ∈ J, ∃ j ∈ J,
      (∀ l ∈ J, cycDist k (cycSucc hk i) j ≤ cycDist k (cycSucc hk i) l) ∧
      (∀ x₁ x₂ : T, x₁.1 ∈ Vc i → x₂.1 ∈ Vc j → SameCycle σ x₁ x₂) := by
    intro i hiJ
    rcases Finset.exists_min_image J (cycDist k (cycSucc hk i)) hJ_ne with ⟨j, hjJ, hjmin⟩
    refine ⟨j, hjJ, hjmin, ?_⟩
    have hmin_not : ∀ l : Fin k, cycDist k (cycSucc hk i) l < cycDist k (cycSucc hk i) j → l ∉ J :=
      fun l hlt hlJ => not_le_of_gt hlt (hjmin l hlJ)
    rcases hwinding i j hiJ hjJ hmin_not with ⟨u, hu, v, hv, hw⟩
    have huU : u ∈ U := hVc_sub (cycSucc hk i) hu
    rcases hwind_trace (cycSucc hk i) u v hu hw with ⟨t, htu, hcl⟩
    set d := cycDist k (cycSucc hk i) j
    have hd_lt : d < k := cycDist_lt hk _ _
    have hd_le_t : d ≤ t := by
      by_contra hlt
      push_neg at hlt
      have hvt : v ∈ Vc ((cycSucc hk)^[t] (cycSucc hk i)) := htu ▸ hcl t le_rfl
      have hjeq : (cycSucc hk)^[t] (cycSucc hk i) = j := hVc_uniq _ _ v hvt hv
      have hdt : d = t := by
        dsimp [d]; rw [← hjeq, cycDist_cycSucc_iterate hk (cycSucc hk i) (by omega)]
      omega
    have hfd_mem : (fF^[d]) u ∈ Vc j := by
      have h1 := hcl d hd_le_t
      rwa [cycSucc_iterate_cycDist hk (cycSucc hk i) j] at h1
    have hfd_T : (fF^[d]) u ∈ Tset := Finset.mem_biUnion.mpr ⟨j, hjJ, hfd_mem⟩
    have hhit_eq : hitTime u huU = d := by
      refine le_antisymm (Nat.find_min' (hex_hit u huU) hfd_T) ?_
      by_contra hlt
      push_neg at hlt
      have hmemT : (fF^[hitTime u huU]) u ∈ Tset := hitTime_mem u huU
      rcases Finset.mem_biUnion.mp hmemT with ⟨l, hlJ, hlmem⟩
      have hl_eq : l = (cycSucc hk)^[hitTime u huU] (cycSucc hk i) :=
        hVc_uniq _ _ _ hlmem (hcl (hitTime u huU) (by omega))
      have hdist_l : cycDist k (cycSucc hk i) l = hitTime u huU := by
        rw [hl_eq, cycDist_cycSucc_iterate hk (cycSucc hk i) (by omega)]
      exact hmin_not l (by omega) hlJ
    let y : S := ⟨u, Finset.mem_biUnion.mpr ⟨i, hiJ, hu⟩⟩
    let x : T := M.symm y
    have hx_i : x.1 ∈ Vc i := hM_symm_mem i hiJ y hu
    have hσx_j : (σ x).1 ∈ Vc j := by
      have h1 : (σ x).1 = (π y).1 := by
        dsimp [σ, x]; rw [M.apply_symm_apply]
      rw [h1]
      change (fF^[hitTime u (hSset_sub y.2)]) u ∈ Vc j
      have hhit_proof : hitTime u (hSset_sub y.2) = hitTime u huU := rfl
      rw [hhit_proof, hhit_eq]
      exact hfd_mem
    intro x₁ x₂ hx₁ hx₂
    exact sameCycle_trans (hmono i hiJ x₁ x hx₁ hx_i)
      (sameCycle_trans (sameCycle_step σ x) (hmono j hjJ (σ x) x₂ hσx_j hx₂))
  have hsame_clusters : ∀ n : ℕ, ∀ i₁ ∈ J, ∀ i₂ ∈ J, cycDist k i₁ i₂ = n →
      ∀ x₁ x₂ : T, x₁.1 ∈ Vc i₁ → x₂.1 ∈ Vc i₂ → SameCycle σ x₁ x₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i₁ hi₁ i₂ hi₂ hdist x₁ x₂ hx₁ hx₂
      by_cases heq : i₁ = i₂
      · subst heq; exact hmono i₁ hi₁ x₁ x₂ hx₁ hx₂
      · rcases hnext_same i₁ hi₁ with ⟨j, hjJ, hjmin, h1j⟩
        have hlt : cycDist k j i₂ < n := by
          rw [← hdist]
          exact cycDist_step_lt hk heq (hjmin i₂ hi₂)
        have hj_ne : (Vc j).Nonempty := Finset.card_pos.mp (by rw [hVc_card j]; omega)
        rcases hj_ne with ⟨vj, hvj⟩
        let xj : T := ⟨vj, Finset.mem_biUnion.mpr ⟨j, hjJ, hvj⟩⟩
        exact sameCycle_trans (h1j x₁ xj hx₁ hvj)
          (ih (cycDist k j i₂) hlt j hjJ i₂ hi₂ rfl xj x₂ hvj hx₂)
  have hsingle_σ : ∀ x₁ x₂ : T, SameCycle σ x₁ x₂ := by
    intro x₁ x₂
    rcases Finset.mem_biUnion.mp x₁.2 with ⟨i₁, hi₁, hx₁⟩
    rcases Finset.mem_biUnion.mp x₂.2 with ⟨i₂, hi₂, hx₂⟩
    exact hsame_clusters (cycDist k i₁ i₂) i₁ hi₁ i₂ hi₂ rfl x₁ x₂ hx₁ hx₂
  -- Step 4: Construct `f_new : Equiv.Perm V`, prove it preserves `U` and is a single cycle on `U`,
  -- and verify all 5 properties of `C`.
  let fNewFun : V → V := fun v => if hv : v ∈ Tset then (M ⟨v, hv⟩).1 else fF v
  have hfNew_inj : Function.Injective fNewFun := by
    intro v₁ v₂ h
    by_cases h1 : v₁ ∈ Tset <;> by_cases h2 : v₂ ∈ Tset
    · simp only [fNewFun, dif_pos h1, dif_pos h2] at h
      exact congrArg Subtype.val (M.injective (Subtype.ext h))
    · exfalso
      simp only [fNewFun, dif_pos h1, dif_neg h2] at h
      have hS : fF v₂ ∈ Sset := h ▸ (M ⟨v₁, h1⟩).2
      have hT : v₂ ∈ Tset := by
        have := hfF_inv_S (fF v₂) hS
        rwa [Equiv.symm_apply_apply] at this
      exact h2 hT
    · exfalso
      simp only [fNewFun, dif_neg h1, dif_pos h2] at h
      have hS : fF v₁ ∈ Sset := h.symm ▸ (M ⟨v₂, h2⟩).2
      have hT : v₁ ∈ Tset := by
        have := hfF_inv_S (fF v₁) hS
        rwa [Equiv.symm_apply_apply] at this
      exact h1 hT
    · simp only [fNewFun, dif_neg h1, dif_neg h2] at h
      exact fF.injective h
  let f_new : Equiv.Perm V :=
    Equiv.ofBijective fNewFun (Finite.injective_iff_bijective.mp hfNew_inj)
  have hf_new_T : ∀ (x : T), f_new x.1 = (M x).1 := fun x => dif_pos x.2
  have hf_new_notT : ∀ v : V, v ∉ Tset → f_new v = fF v := fun v hv => dif_neg hv
  have hf_new_U : ∀ v ∈ U, f_new v ∈ U := by
    intro v hv
    by_cases hvT : v ∈ Tset
    · rw [hf_new_T ⟨v, hvT⟩]
      exact hSset_sub (M ⟨v, hvT⟩).2
    · rw [hf_new_notT v hvT]
      exact hfU v hv
  have hreach_fnew : ∀ v (hv : v ∈ U), ∃ x : T, SameCycle f_new v x.1 := by
    intro v hv
    refine ⟨⟨(fF^[hitTime v hv]) v, hitTime_mem v hv⟩, hitTime v hv, ?_⟩
    exact iterate_eq_of_avoid hf_new_notT v (hitTime v hv) (fun j hj => hitTime_min v hv j hj)
  have hstep_fnew : ∀ x : T, SameCycle f_new x.1 (σ x).1 := by
    intro x
    have h1 : SameCycle f_new x.1 (M x).1 := by
      have := sameCycle_step f_new x.1
      rwa [hf_new_T x] at this
    have h2 : SameCycle f_new (M x).1 (σ x).1 := by
      refine ⟨hitTime (M x).1 (hSset_sub (M x).2), ?_⟩
      exact iterate_eq_of_avoid hf_new_notT (M x).1 (hitTime (M x).1 (hSset_sub (M x).2))
        (fun j hj => hitTime_min (M x).1 (hSset_sub (M x).2) j hj)
    exact sameCycle_trans h1 h2
  have hlift_σ : ∀ x₁ x₂ : T, SameCycle σ x₁ x₂ → SameCycle f_new x₁.1 x₂.1 := by
    intro x₁ x₂ h
    rcases h with ⟨n, rfl⟩
    induction n with
    | zero => exact sameCycle_refl f_new x₁.1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact sameCycle_trans ih (hstep_fnew ((σ^[n]) x₁))
  have hsingle_U : ∀ v₁ ∈ U, ∀ v₂ ∈ U, SameCycle f_new v₁ v₂ := by
    intro v₁ hv₁ v₂ hv₂
    rcases hreach_fnew v₁ hv₁ with ⟨x₁, h1⟩
    rcases hreach_fnew v₂ hv₂ with ⟨x₂, h2⟩
    exact sameCycle_trans h1 (sameCycle_trans (hlift_σ x₁ x₂ (hsingle_σ x₁ x₂)) (sameCycle_symm h2))
  -- Build the directed Hamilton cycle `C` on `U` and verify all 5 properties.
  let C : Finset (V × V) := U.image (fun v : V => (v, f_new v))
  have hC_sub : C ⊆ F ∪ G := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨v, hvU, rfl⟩
    by_cases hv : v ∈ Tset
    · exact Finset.mem_union_right _ (by rw [hf_new_T ⟨v, hv⟩]; exact hM.2 ⟨v, hv⟩)
    · exact Finset.mem_union_left _ (by rw [hf_new_notT v hv]; exact (hfF v hvU (fF v)).mpr rfl)
  refine ⟨C, ?_, hC_sub, ?_, ?_, ?_⟩
  · exact isDirHamiltonCycleOn_of_single_cycle hU_ge3 f_new hf_new_U
      (fun v hv => hC_sub (Finset.mem_image.mpr ⟨v, hv, rfl⟩)) hsingle_U
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨v, hvU, rfl⟩
    by_cases hv : v ∈ Tset
    · left
      rcases Finset.mem_biUnion.mp hv with ⟨i, hiJ, hvi⟩
      exact ⟨i, hiJ, hvi, by rw [hf_new_T ⟨v, hv⟩]; exact hM.1 i hiJ ⟨v, hv⟩ hvi⟩
    · right
      rw [hf_new_notT v hv]
      exact (hfF v hvU (fF v)).mpr rfl
  · intro i hiJ
    constructor
    · intro a ha
      let x : T := ⟨a, Finset.mem_biUnion.mpr ⟨i, hiJ, ha⟩⟩
      refine ⟨(M x).1, ⟨hM.1 i hiJ x ha, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨a, hVc_sub i ha, Prod.ext rfl (hf_new_T x)⟩,
            ha, hM.1 i hiJ x ha⟩
      · intro b hb
        have hbC' : (a, b) ∈ C := (Finset.mem_filter.mp hb.2).1
        rcases Finset.mem_image.mp hbC' with ⟨v, _, hv⟩
        rcases Prod.mk.inj hv with ⟨hva, hfb⟩
        rw [← hfb, hva]
        exact hf_new_T x
    · intro b hb
      let y : S := ⟨b, Finset.mem_biUnion.mpr ⟨i, hiJ, hb⟩⟩
      let x : T := M.symm y
      have hxi : x.1 ∈ Vc i := hM_symm_mem i hiJ y hb
      have hfx : f_new x.1 = b := by
        rw [hf_new_T x]
        exact congrArg Subtype.val (M.apply_symm_apply y)
      refine ⟨x.1, ⟨hxi, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨x.1, hVc_sub i hxi, Prod.ext rfl hfx⟩, hxi, hb⟩
      · intro a ha
        have haC' : (a, b) ∈ C := (Finset.mem_filter.mp ha.2).1
        rcases Finset.mem_image.mp haC' with ⟨v, _, hv⟩
        rcases Prod.mk.inj hv with ⟨hva, hfb⟩
        rw [hva] at hfb
        exact f_new.injective (hfb.trans hfx.symm)
  · intro i hiJ a haC ha1 _
    rcases Finset.mem_image.mp haC with ⟨v, _, rfl⟩
    have hvT : v ∈ Tset := Finset.mem_biUnion.mpr ⟨i, hiJ, ha1⟩
    rw [hf_new_T ⟨v, hvT⟩]
    exact hM.2 ⟨v, hvT⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.Final.L45G.Main
