import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Merge.WindingPath

/-!
# Slice-level merging for Section 5.11 (Osthus--Staden)

1. `merge_one_factor`: iterates `Lemma45GeneralFixedStatement` over all orbits of
   `s.σ` to turn a single 1-factor `f0 ⊆ s.G` into a directed Hamilton cycle of `D`
   using only reserved arcs from `Hrem` on chosen black pairs `isChosenBlack s r_rem`.
2. `merge_slice`: iterates `merge_one_factor` over all `κ` 1-factors of a `ReadySlice`
   in round-robin residue order `t % (p - 4)`, preserving superregularity via
   `StableSuperregular`.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Merge

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39DirKoApproxFinalAux

section SliceMerge

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `IsSuperregular` on `(A, B)` depends only on `pairPart H A B`. -/
lemma isSuperregular_of_pairPart {ε d : ℝ} {H : Finset (V × V)} {A B : Finset V}
    (h : IsSuperregular ε d (pairPart H A B) A B) :
    IsSuperregular ε d H A B := by
  have hpairArc : ∀ X Y : Finset V, X ⊆ A → Y ⊆ B →
      pairArcCard (pairPart H A B) X Y = pairArcCard H X Y := by
    intro X Y hX hY
    simp only [pairArcCard, pairPart]
    congr 1; ext a
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨ha, _, _⟩, h1, h2⟩ => ⟨ha, h1, h2⟩,
      fun ⟨ha, h1, h2⟩ => ⟨⟨ha, hX h1, hY h2⟩, h1, h2⟩⟩
  have hpairDens : ∀ X Y : Finset V, X ⊆ A → Y ⊆ B →
      pairDensity (pairPart H A B) X Y = pairDensity H X Y := by
    intro X Y hX hY
    simp only [pairDensity, hpairArc X Y hX hY]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro X Y hX hY hXc hYc
    have := h.1.1 X Y hX hY hXc hYc
    rwa [hpairDens X Y hX hY, hpairDens A B Finset.Subset.rfl Finset.Subset.rfl] at this
  · have := h.1.2
    rwa [hpairDens A B Finset.Subset.rfl Finset.Subset.rfl] at this
  · intro a ha
    have := h.2.1 a ha
    rwa [hpairArc {a} B (Finset.singleton_subset_iff.mpr ha) Finset.Subset.rfl] at this
  · intro b hb
    have := h.2.2 b hb
    rwa [hpairArc A {b} Finset.Subset.rfl (Finset.singleton_subset_iff.mpr hb)] at this

/-- At most 1 arc of a perfect matching between disjoint `A, B` is incident to any `v`. -/
lemma card_incident_le_one_of_isPerfectMatchingBetween {M : Finset (V × V)} {A B : Finset V}
    (hdisj : Disjoint A B) (hsub : ∀ a ∈ M, a.1 ∈ A ∧ a.2 ∈ B)
    (hPM : IsPerfectMatchingBetween M A B) (v : V) :
    (M.filter (fun a => a.1 = v ∨ a.2 = v)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  have haAB := hsub a ha.1
  have hbAB := hsub b hb.1
  rcases ha.2 with ha1 | ha2
  · have hvA : v ∈ A := ha1 ▸ haAB.1
    rcases hb.2 with hb1 | hb2
    · have heq2 : a.2 = b.2 := (hPM.1 v hvA).unique ⟨haAB.2, ha1 ▸ ha.1⟩ ⟨hbAB.2, hb1 ▸ hb.1⟩
      exact Prod.ext (ha1.trans hb1.symm) heq2
    · exact absurd (hb2 ▸ hbAB.2) (Finset.disjoint_left.mp hdisj hvA)
  · have hvB : v ∈ B := ha2 ▸ haAB.2
    rcases hb.2 with hb1 | hb2
    · exact absurd (hb1 ▸ hbAB.1) (Finset.disjoint_right.mp hdisj hvB)
    · have heq1 : a.1 = b.1 := (hPM.2 v hvB).unique ⟨haAB.1, ha2 ▸ ha.1⟩ ⟨hbAB.1, hb2 ▸ hb.1⟩
      exact Prod.ext heq1 (ha2.trans hb2.symm)

/-- Number of `t' : Fin t` with `t' % q = r` is at most `t / q + 1`. -/
lemma card_filter_mod_le {t q : ℕ} (hq : 0 < q) (r : ℕ) :
    (Finset.univ.filter (fun j : Fin t => j.1 % q = r)).card ≤ t / q + 1 := by
  let f : Fin t → Fin (t / q + 1) := fun j =>
    ⟨j.1 / q, by
      have : j.1 / q ≤ t / q := Nat.div_le_div_right (le_of_lt j.2)
      omega⟩
  have hinj : Set.InjOn f (Finset.univ.filter (fun j : Fin t => j.1 % q = r) : Set (Fin t)) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at ha hb
    have hdiv : a.1 / q = b.1 / q := congrArg Fin.val hab
    ext
    rw [← Nat.div_add_mod a.1 q, ← Nat.div_add_mod b.1 q, hdiv, ha, hb]
  calc (Finset.univ.filter (fun j : Fin t => j.1 % q = r)).card
      = ((Finset.univ.filter (fun j : Fin t => j.1 % q = r)).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin (t / q + 1))).card := Finset.card_le_univ _
    _ = t / q + 1 := Finset.card_fin _

/-- Specialised Lemma 4.5 hypothesis at fixed `(ε, d, m)`. -/
def L45At (ε d : ℝ) (m : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (k : ℕ) (hk : 0 < k) (_hk3 : 3 ≤ k) (Vc : Fin k → Finset V),
    (∀ i : Fin k, (Vc i).card = m) →
    (∀ i j : Fin k, i ≠ j → Disjoint (Vc i) (Vc j)) →
  ∀ (J : Finset (Fin k)) (G F : Finset (V × V)),
    J.Nonempty →
    (∀ i : Fin k, Vc i ⊆ incidentVerts F) →
    (∀ i ∈ J, IsSuperregular ε d G (Vc i) (Vc (cycSucc hk i))) →
    IsOneFactorOnSupport F →
    (∀ i ∈ J, IsPerfectMatchingBetween F (Vc i) (Vc (cycSucc hk i))) →
    (∀ v ∈ incidentVerts F, ∃ u : V,
      Relation.ReflTransGen (fun x y => (x, y) ∈ F) v u ∧
        ∃ i ∈ J, u ∈ Vc i) →
    (∀ i j : Fin k, i ∈ J → j ∈ J →
      (∀ l : Fin k,
        cycDist k (cycSucc hk i) l < cycDist k (cycSucc hk i) j → l ∉ J) →
      HasWindingPath hk Vc F (Vc (cycSucc hk i)) (Vc j)) →
    ∃ C : Finset (V × V),
      IsDirHamiltonCycleOn (F ∪ G) C (incidentVerts F) ∧
      C ⊆ F ∪ G ∧
      (∀ a ∈ C,
        (∃ i ∈ J, a.1 ∈ Vc i ∧ a.2 ∈ Vc (cycSucc hk i)) ∨ a ∈ F) ∧
      (∀ i ∈ J,
        IsPerfectMatchingBetween
          (C.filter (fun a => a.1 ∈ Vc i ∧ a.2 ∈ Vc (cycSucc hk i)))
          (Vc i) (Vc (cycSucc hk i))) ∧
      (∀ i ∈ J, ∀ a ∈ C, a.1 ∈ Vc i → a.2 ∈ Vc (cycSucc hk i) → a ∈ G)

/-- Merging a single 1-factor `f0 ⊆ s.G` into a directed Hamilton cycle of `D` by
iterating Lemma 4.5 over all `σ`-orbits. -/
theorem merge_one_factor {D : Finset (V × V)} {κ m p : ℕ} {redB dS epsS : ℝ}
    (s : ReadySlice D κ m p redB dS epsS) (hκ : 0 < κ) (hm3 : 3 ≤ m)
    {r_rem : ℕ} (hr : r_rem < p - 4)
    {f0 Hrem : Finset (V × V)} (hf0 : IsOneFactor f0) (hf0_sub : f0 ⊆ s.G)
    (hHrem_sub : Hrem ⊆ D)
    (hL45 : L45At epsS dS m)
    (hSup : ∀ i : Fin s.k, isChosenBlack s r_rem i →
      IsSuperregular epsS dS Hrem (s.cl i) (s.cl (s.σ i))) :
    ∃ C : Finset (V × V),
      IsDirHamiltonCycle D C ∧
      C ⊆ f0 ∪ Hrem ∧
      (∀ a ∈ C, a ∈ f0 ∨
        (∃ i : Fin s.k, isChosenBlack s r_rem i ∧
          a.1 ∈ s.cl i ∧ a.2 ∈ s.cl (s.σ i) ∧ a ∈ Hrem)) ∧
      (∀ i : Fin s.k, isChosenBlack s r_rem i →
        IsPerfectMatchingBetween
          (C.filter (fun a => a.1 ∈ s.cl i ∧ a.2 ∈ s.cl (s.σ i)))
          (s.cl i) (s.cl (s.σ i))) := by
  classical
  -- Invariant over processed orbit-closed cluster subsets `P_done`.
  let StepInv : Finset (Fin s.k) → Finset (V × V) → Prop := fun P_done F =>
    (∀ i ∈ P_done, permOrbit s.σ i ⊆ P_done) ∧
    IsOneFactor F ∧
    F ⊆ f0 ∪ Hrem ∧
    (∀ a ∈ F, a ∈ f0 ∨
      (∃ i ∈ P_done, isChosenBlack s r_rem i ∧
        a.1 ∈ s.cl i ∧ a.2 ∈ s.cl (s.σ i) ∧ a ∈ Hrem)) ∧
    (∀ i ∈ P_done, isChosenBlack s r_rem i →
      IsPerfectMatchingBetween
        (F.filter (fun a => a.1 ∈ s.cl i ∧ a.2 ∈ s.cl (s.σ i)))
        (s.cl i) (s.cl (s.σ i))) ∧
    (∀ i ∈ P_done, ∀ u ∈ (permOrbit s.σ i).biUnion s.cl,
      ∀ v ∈ (permOrbit s.σ i).biUnion s.cl, ofReach F u v) ∧
    (∀ a ∈ f0, (∀ i ∈ P_done, isChosenBlack s r_rem i → a.1 ∉ s.cl i) → a ∈ F)
  -- Induction on remaining unprocessed clusters `(Finset.univ \ P_done).card`.
  have hgen : ∀ n : ℕ, ∀ P_done : Finset (Fin s.k),
      (Finset.univ \ P_done).card = n →
      (∃ F, StepInv P_done F) →
      ∃ F, StepInv Finset.univ F := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P_done hcard ⟨F, hInv⟩
      rcases hInv with ⟨hClosed, hF, hFsub, hFarc, hFpm, hForb, hFpres⟩
      by_cases hfull : P_done = Finset.univ
      · subst hfull; exact ⟨F, hClosed, hF, hFsub, hFarc, hFpm, hForb, hFpres⟩
      · have hne : (Finset.univ \ P_done).Nonempty :=
          Finset.sdiff_nonempty.mpr (fun hsub => hfull (Finset.eq_univ_iff_forall.mpr fun x => hsub (Finset.mem_univ x)))
        obtain ⟨c₀, hc₀_diff⟩ := hne
        have hc₀_not : c₀ ∉ P_done := (Finset.mem_sdiff.mp hc₀_diff).2
        have hdisj_orb : Disjoint P_done (permOrbit s.σ c₀) := by
          rw [Finset.disjoint_left]
          intro i hiP hiorb
          have hc₀_in : c₀ ∈ permOrbit s.σ i := permOrbit_symm s.σ hiorb
          exact hc₀_not (hClosed i hiP hc₀_in)
        -- Every arc of `F` incident to `permOrbit s.σ c₀` lies in `f0 ⊆ s.G`.
        have hFG : ∀ a ∈ F, (a.1 ∈ (permOrbit s.σ c₀).biUnion s.cl ∨
            a.2 ∈ (permOrbit s.σ c₀).biUnion s.cl) → a ∈ s.G := by
          intro a haF hinc
          rcases hFarc a haF with ha0 | ⟨i, hiP, _, ha1, ha2, _⟩
          · exact hf0_sub ha0
          · exfalso
            rcases hinc with h1 | h2
            · rw [Finset.mem_biUnion] at h1
              rcases h1 with ⟨j, hjorb, haj⟩
              have hij : i ≠ j := fun heq => Finset.disjoint_left.mp hdisj_orb hiP (heq ▸ hjorb)
              exact Finset.disjoint_left.mp (s.hdisj i j hij) ha1 haj
            · rw [Finset.mem_biUnion] at h2
              rcases h2 with ⟨j, hjorb, haj⟩
              have hσiP : s.σ i ∈ P_done := hClosed i hiP (permOrbit_mem_pow s.σ i 1)
              have hij : s.σ i ≠ j := fun heq => Finset.disjoint_left.mp hdisj_orb hσiP (heq ▸ hjorb)
              exact Finset.disjoint_left.mp (s.hdisj (s.σ i) j hij) ha2 haj
        -- Apply `hL45` on `permOrbit s.σ c₀`.
        have hL3 : 3 ≤ (permOrbit s.σ c₀).card := s.hcyc c₀
        have hL : 0 < (permOrbit s.σ c₀).card := by omega
        set J := orbJ s c₀ r_rem
        set S := J.biUnion (orbVc s c₀)
        set F_sub := cycleSub F S
        have hVc_card : ∀ r, (orbVc s c₀ r).card = m := fun r => s.hcard _
        have hVc_disj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (orbVc s c₀ r₁) (orbVc s c₀ r₂) :=
          fun r₁ r₂ hne => s.hdisj _ _ (fun heq => hne ((orbFun_bijective s.σ c₀).1 heq))
        have hJ_ne : J.Nonempty := orbJ_nonempty s hκ c₀ r_rem
        have hVc_sub : ∀ r, orbVc s c₀ r ⊆ incidentVerts F_sub :=
          fun r => orbVc_subset_incidentVerts s hκ c₀ hr hF hFG r
        have hSup_J : ∀ r ∈ J, IsSuperregular epsS dS Hrem (orbVc s c₀ r) (orbVc s c₀ (cycSucc hL r)) := by
          intro r hrJ
          have hch : isChosenBlack s r_rem (orbFun s.σ c₀ r) := (Finset.mem_filter.mp hrJ).2
          dsimp only [orbVc]
          rw [orbFun_cycSucc s.σ c₀ hL r]
          exact hSup _ hch
        have hFsub_of : IsOneFactorOnSupport F_sub := isOneFactorOnSupport_cycleSub hF S
        have hPM_J : ∀ r ∈ J, IsPerfectMatchingBetween F_sub (orbVc s c₀ r) (orbVc s c₀ (cycSucc hL r)) :=
          fun r hrJ => isPerfectMatchingBetween_orbJ s hκ c₀ hr hF hFG hrJ
        have hReach_J : ∀ v ∈ incidentVerts F_sub, ∃ u : V,
            Relation.ReflTransGen (fun x y => (x, y) ∈ F_sub) v u ∧ ∃ r ∈ J, u ∈ orbVc s c₀ r := by
          intro v hv
          have hv' := (mem_incidentVerts_cycleSub hF S v).mp hv
          rcases hv' with ⟨u, huS, hvu⟩
          rw [Finset.mem_biUnion] at huS
          rcases huS with ⟨r, hrJ, hur⟩
          exact ⟨u, ofReach_cycleSub_of_ofReach hF S ⟨u, Finset.mem_biUnion.mpr ⟨r, hrJ, hur⟩, hvu⟩ hvu,
            r, hrJ, hur⟩
        have hWind_J : ∀ r₁ r₂, r₁ ∈ J → r₂ ∈ J →
            (∀ l, cycDist (permOrbit s.σ c₀).card (cycSucc hL r₁) l <
              cycDist (permOrbit s.σ c₀).card (cycSucc hL r₁) r₂ → l ∉ J) →
            HasWindingPath hL (orbVc s c₀) F_sub (orbVc s c₀ (cycSucc hL r₁)) (orbVc s c₀ r₂) :=
          fun r₁ r₂ h1 h2 hcon => hasWindingPath_orbJ s hκ hm3 c₀ hr hF hFG h1 h2 hcon
        obtain ⟨C_orb, hC_hc, hC_sub, hC_arc, hC_pm, hC_Hrem⟩ :=
          hL45 (permOrbit s.σ c₀).card hL hL3 (orbVc s c₀) hVc_card hVc_disj
            J Hrem F_sub hJ_ne hVc_sub hSup_J hFsub_of hPM_J hReach_J hWind_J
        -- Build `F' = (F \ F_sub) ∪ C_orb` and `P_done' = P_done ∪ permOrbit s.σ c₀`.
        set F' := (F \ F_sub) ∪ C_orb
        set P_done' := P_done ∪ permOrbit s.σ c₀
        obtain ⟨hF'_of, hF'_coarse, hF'_merge, hF'_pres⟩ := replace_cycleSub_props hF S hC_hc
        have hcard_lt : (Finset.univ \ P_done').card < n := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_left, ?_⟩
          intro heq
          have hmem : c₀ ∈ Finset.univ \ P_done' := heq ▸ hc₀_diff
          exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right _ (permOrbit_mem_pow s.σ c₀ 0))
        refine ih (Finset.univ \ P_done').card hcard_lt P_done' rfl ⟨F', ?_, hF'_of, ?_, ?_, ?_, ?_, ?_⟩
        · -- `hClosed`
          intro i hi
          rcases Finset.mem_union.mp hi with hiP | hiorb
          · exact Finset.Subset.trans (hClosed i hiP) Finset.subset_union_left
          · rw [permOrbit_eq_of_mem s.σ hiorb]; exact Finset.subset_union_right
        · -- `F' ⊆ f0 ∪ Hrem`
          intro a ha
          rcases Finset.mem_union.mp ha with ha1 | ha2
          · exact hFsub (Finset.mem_sdiff.mp ha1).1
          · rcases Finset.mem_union.mp (hC_sub ha2) with haFsub | haH
            · exact hFsub (cycleSub_subset F S haFsub)
            · exact Finset.mem_union_right _ haH
        · -- `harc`
          intro a ha
          rcases Finset.mem_union.mp ha with ha1 | ha2
          · rcases hFarc a (Finset.mem_sdiff.mp ha1).1 with ha0 | ⟨i, hiP, hch, h1, h2, hH⟩
            · exact Or.inl ha0
            · exact Or.inr ⟨i, Finset.mem_union_left _ hiP, hch, h1, h2, hH⟩
          · rcases hC_arc a ha2 with ⟨r, hrJ, ha1, ha2'⟩ | haFsub
            · refine Or.inr ⟨orbFun s.σ c₀ r, Finset.mem_union_right _ (orbFun_mem s.σ c₀ r),
                (Finset.mem_filter.mp hrJ).2, ha1, ?_, hC_Hrem r hrJ a ha2 ha1 ha2'⟩
              dsimp only [orbVc] at ha2'
              rwa [orbFun_cycSucc s.σ c₀ hL r] at ha2'
            · rcases hFarc a (cycleSub_subset F S haFsub) with ha0 | ⟨i, hiP, hch, h1, h2, hH⟩
              · exact Or.inl ha0
              · exact Or.inr ⟨i, Finset.mem_union_left _ hiP, hch, h1, h2, hH⟩
        · -- `hPM`
          intro i hi hch
          rcases Finset.mem_union.mp hi with hiP | hiorb
          · -- `i ∈ P_done`: `F'` agrees with `F` on `(s.cl i, s.cl (s.σ i))`.
            have hfilt_eq : F'.filter (fun a => a.1 ∈ s.cl i ∧ a.2 ∈ s.cl (s.σ i)) =
                F.filter (fun a => a.1 ∈ s.cl i ∧ a.2 ∈ s.cl (s.σ i)) := by
              ext a
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨haF', ha1, ha2⟩
                refine ⟨?_, ha1, ha2⟩
                rcases Finset.mem_union.mp haF' with ha1' | ha2'
                · exact (Finset.mem_sdiff.mp ha1').1
                · rcases hC_arc a ha2' with ⟨r, _, har1, _⟩ | haFsub
                  · exfalso
                    have hne : i ≠ orbFun s.σ c₀ r := fun heq =>
                      Finset.disjoint_left.mp hdisj_orb hiP (heq ▸ orbFun_mem s.σ c₀ r)
                    exact Finset.disjoint_left.mp (s.hdisj i _ hne) ha1 har1
                  · exact cycleSub_subset F S haFsub
              · rintro ⟨haF, ha1, ha2⟩
                refine ⟨hF'_pres a haF ?_, ha1, ha2⟩
                intro a' ha'C ha'1
                rcases hC_arc a' ha'C with ⟨r, _, har1, _⟩ | ha'Sub
                · exfalso
                  have hne : i ≠ orbFun s.σ c₀ r := fun heq =>
                    Finset.disjoint_left.mp hdisj_orb hiP (heq ▸ orbFun_mem s.σ c₀ r)
                  exact Finset.disjoint_left.mp (s.hdisj i _ hne) (ha'1 ▸ ha1) har1
                · exact ha'Sub
            rw [hfilt_eq]
            exact hFpm i hiP hch
          · -- `i ∈ permOrbit s.σ c₀`: `F'` on `(s.cl i, s.cl (s.σ i))` equals `C_orb` filtered.
            obtain ⟨r, rfl⟩ := (orbFun_bijective s.σ c₀).2.1 i hiorb
            have hrJ : r ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
            have hfilt_eq : F'.filter (fun a => a.1 ∈ s.cl (orbFun s.σ c₀ r) ∧
                a.2 ∈ s.cl (s.σ (orbFun s.σ c₀ r))) =
                C_orb.filter (fun a => a.1 ∈ orbVc s c₀ r ∧ a.2 ∈ orbVc s c₀ (cycSucc hL r)) := by
              ext a
              simp only [Finset.mem_filter, orbVc, orbFun_cycSucc s.σ c₀ hL r]
              constructor
              · rintro ⟨haF', ha1, ha2⟩
                rcases Finset.mem_union.mp haF' with haDiff | haC
                · exfalso
                  have haF := (Finset.mem_sdiff.mp haDiff).1
                  have haNot := (Finset.mem_sdiff.mp haDiff).2
                  have haS : a.1 ∈ S := Finset.mem_biUnion.mpr ⟨r, hrJ, ha1⟩
                  exact haNot (mem_cycleSub_iff.mpr ⟨haF, a.1, haS, ofReach_refl F a.1⟩)
                · exact ⟨haC, ha1, ha2⟩
              · rintro ⟨haC, ha1, ha2⟩
                exact ⟨Finset.mem_union_right _ haC, ha1, ha2⟩
            rw [hfilt_eq]
            have hpm := hC_pm r hrJ
            rw [show orbVc s c₀ r = s.cl (orbFun s.σ c₀ r) from rfl,
              show orbVc s c₀ (cycSucc hL r) = s.cl (s.σ (orbFun s.σ c₀ r)) from
                by simp only [orbVc, orbFun_cycSucc s.σ c₀ hL r]] at hpm ⊢
            exact hpm
        · -- `hOrbConn`
          intro i hi u hu v hv
          rcases Finset.mem_union.mp hi with hiP | hiorb
          · exact hF'_coarse u v (hForb i hiP u hu v hv)
          · rw [permOrbit_eq_of_mem s.σ hiorb] at hu hv
            rw [Finset.mem_biUnion] at hu hv
            rcases hu with ⟨iu, hiu, hui⟩
            rcases hv with ⟨iv, hiv, hvi⟩
            obtain ⟨ru, rfl⟩ := (orbFun_bijective s.σ c₀).2.1 iu hiu
            obtain ⟨rv, rfl⟩ := (orbFun_bijective s.σ c₀).2.1 iv hiv
            exact hF'_merge u (hVc_sub ru hui) v (hVc_sub rv hvi)
        · -- `hPres`
          intro a ha0 havoid
          have haF : a ∈ F := hFpres a ha0 (fun i hiP hch =>
            havoid i (Finset.mem_union_left _ hiP) hch)
          refine hF'_pres a haF ?_
          intro a' ha'C ha'1
          rcases hC_arc a' ha'C with ⟨r, hrJ, har1, _⟩ | ha'Sub
          · exfalso
            have hch : isChosenBlack s r_rem (orbFun s.σ c₀ r) := (Finset.mem_filter.mp hrJ).2
            exact havoid (orbFun s.σ c₀ r) (Finset.mem_union_right _ (orbFun_mem s.σ c₀ r)) hch
              (ha'1 ▸ har1)
          · exact ha'Sub
  -- Start induction from `P_done = ∅, F = f0`.
  obtain ⟨F, _, hF, hFsub, hFarc, hFpm, hForb, hFpres⟩ :=
    hgen (Finset.univ \ ∅).card ∅ rfl ⟨f0, by
      refine ⟨by simp, hf0, Finset.subset_union_left, fun a ha => Or.inl ha,
        by simp, by simp, fun a ha _ => ha⟩⟩
  -- Prove `F` is strongly connected on `V` using `hRed0` and `hExcIndep`.
  have hconn : ∀ u v : V, ofReach F u v := by
    rcases s.hRed0 with ⟨ℓ, hℓ, c, x, _, hxexc, hcov, hdeg⟩
    -- Helper: every `x j` bridges `permOrbit s.σ (c j)` to `permOrbit s.σ (c (j + 1))`.
    have hbridge : ∀ j : Fin ℓ, ∃ u ∈ (permOrbit s.σ (c j)).biUnion s.cl,
        ∃ w ∈ (permOrbit s.σ (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion s.cl,
        ofReach F u w := by
      intro j
      let u := (ofPerm hf0).symm (x j)
      let w := ofPerm hf0 (x j)
      have hux_f0 : (u, x j) ∈ f0 := (mem_of_ofPerm_eq hf0).mpr (Equiv.apply_symm_apply _ _)
      have hxw_f0 : (x j, w) ∈ f0 := (mem_of_ofPerm_eq hf0).mpr rfl
      have hux_G : (u, x j) ∈ s.G := hf0_sub hux_f0
      have hxw_G : (x j, w) ∈ s.G := hf0_sub hxw_f0
      -- All `κ` in-arcs of `x j` in `s.G` come from `permOrbit s.σ (c j)`.
      have hu_orb : u ∈ (permOrbit s.σ (c j)).biUnion s.cl := by
        have hsub_in : s.G.filter (fun a => a.2 = x j ∧ a.1 ∈ (permOrbit s.σ (c j)).biUnion s.cl) ⊆
            s.G.filter (fun a => a.2 = x j) := fun a ha => by
          rw [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩
        have heq_in := Finset.eq_of_subset_of_card_le hsub_in (by
          change dIn s.G (x j) ≤ inFrom s.G (x j) ((permOrbit s.σ (c j)).biUnion s.cl)
          rw [(s.hGreg (x j)).2, (hdeg j).2])
        have hmem : (u, x j) ∈ s.G.filter (fun a => a.2 = x j) := Finset.mem_filter.mpr ⟨hux_G, rfl⟩
        rw [← heq_in, Finset.mem_filter] at hmem
        exact hmem.2.2
      -- All `κ` out-arcs of `x j` in `s.G` go to `permOrbit s.σ (c (j + 1))`.
      have hw_orb : w ∈ (permOrbit s.σ (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion s.cl := by
        have hsub_out : s.G.filter (fun a => a.1 = x j ∧
            a.2 ∈ (permOrbit s.σ (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion s.cl) ⊆
            s.G.filter (fun a => a.1 = x j) := fun a ha => by
          rw [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩
        have heq_out := Finset.eq_of_subset_of_card_le hsub_out (by
          change dOut s.G (x j) ≤ outTo s.G (x j) ((permOrbit s.σ (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion s.cl)
          rw [(s.hGreg (x j)).1, (hdeg j).1])
        have hmem : (x j, w) ∈ s.G.filter (fun a => a.1 = x j) := Finset.mem_filter.mpr ⟨hxw_G, rfl⟩
        rw [← heq_out, Finset.mem_filter] at hmem
        exact hmem.2.2
      -- Both `(u, x j)` and `(x j, w)` are preserved in `F`.
      have hxw_F : (x j, w) ∈ F := hFpres (x j, w) hxw_f0 (fun i _ _ hmem =>
        (s.hcover (x j)).mp (hxexc j) i hmem)
      have hux_R : (u, x j) ∈ s.R := by
        by_contra hnotR
        obtain ⟨i', _, hi'2⟩ := s.hNonred _ hux_G hnotR
        exact (s.hcover (x j)).mp (hxexc j) (s.σ i') hi'2
      have hux_F : (u, x j) ∈ F := hFpres (u, x j) hux_f0 (fun i _ hch hmem =>
        (isChosenBlack_neutral s hr hch).1.1
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (u, x j), hux_R, hmem⟩))
      exact ⟨u, hu_orb, w, hw_orb, ofReach_trans (ofReach_step hux_F) (ofReach_step hxw_F)⟩
    -- All orbits `permOrbit s.σ (c j)` are mutually reachable.
    have hstep_j : ∀ j : Fin ℓ, ∀ u ∈ (permOrbit s.σ (c j)).biUnion s.cl,
        ∀ w ∈ (permOrbit s.σ (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion s.cl,
        ofReach F u w := by
      intro j u hu w hw
      obtain ⟨u', hu', w', hw', hbridge_uw⟩ := hbridge j
      exact ofReach_trans (hForb (c j) (Finset.mem_univ _) u hu u' hu')
        (ofReach_trans hbridge_uw
          (hForb (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩) (Finset.mem_univ _) w' hw' w hw))
    have hall_j : ∀ d : ℕ, ∀ u ∈ (permOrbit s.σ (c ⟨0, hℓ⟩)).biUnion s.cl,
        ∀ w ∈ (permOrbit s.σ (c ⟨d % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion s.cl,
        ofReach F u w := by
      intro d
      induction d with
      | zero =>
        intro u hu w hw
        have : (⟨0 % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = ⟨0, hℓ⟩ := by ext; simp
        rw [this] at hw
        exact hForb (c ⟨0, hℓ⟩) (Finset.mem_univ _) u hu w hw
      | succ d ih =>
        intro u hu w hw
        -- Pick any vertex in `s.cl (c ⟨d % ℓ, _⟩)`.
        have hne_cl : (s.cl (c ⟨d % ℓ, Nat.mod_lt _ hℓ⟩)).Nonempty :=
          Finset.card_pos.mp (by rw [s.hcard]; omega)
        obtain ⟨z, hz⟩ := hne_cl
        have hz_orb : z ∈ (permOrbit s.σ (c ⟨d % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion s.cl :=
          Finset.mem_biUnion.mpr ⟨c ⟨d % ℓ, Nat.mod_lt _ hℓ⟩, permOrbit_mem_pow s.σ _ 0, hz⟩
        have hmod : ((d % ℓ) + 1) % ℓ = (d + 1) % ℓ := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hfin : (⟨((d % ℓ) + 1) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) =
            ⟨(d + 1) % ℓ, Nat.mod_lt _ hℓ⟩ := Fin.ext hmod
        exact ofReach_trans (ih u hu z hz_orb)
          (hstep_j ⟨d % ℓ, Nat.mod_lt _ hℓ⟩ z hz_orb w (hfin ▸ hw))
    -- Pick a base vertex `v0 ∈ s.cl (c ⟨0, hℓ⟩)`.
    have hne0 : (s.cl (c ⟨0, hℓ⟩)).Nonempty := Finset.card_pos.mp (by rw [s.hcard]; omega)
    obtain ⟨v0, hv0⟩ := hne0
    have hv0_orb : v0 ∈ (permOrbit s.σ (c ⟨0, hℓ⟩)).biUnion s.cl :=
      Finset.mem_biUnion.mpr ⟨c ⟨0, hℓ⟩, permOrbit_mem_pow s.σ _ 0, hv0⟩
    have hreach_from_v0 : ∀ v : V, ofReach F v0 v := by
      intro v
      by_cases hvexc : v ∈ s.exc
      · -- `v ∈ s.exc`: its `f0`-out-arc `(v, y)` is in `F` with `y ∉ s.exc`.
        let y := ofPerm hf0 v
        have hvy_f0 : (v, y) ∈ f0 := (mem_of_ofPerm_eq hf0).mpr rfl
        have hvy_F : (v, y) ∈ F := hFpres (v, y) hvy_f0 (fun i _ _ hmem =>
          (s.hcover v).mp hvexc i hmem)
        have hy_nexc : y ∉ s.exc := s.hExcIndep (v, y) (hf0_sub hvy_f0) hvexc
        have hy_cl : ∃ i : Fin s.k, y ∈ s.cl i := by
          by_contra hnone; push_neg at hnone
          exact hy_nexc ((s.hcover y).mpr hnone)
        rcases hy_cl with ⟨i, hyi⟩
        obtain ⟨j, hj⟩ := hcov i
        have hy_orb : y ∈ (permOrbit s.σ (c j)).biUnion s.cl :=
          Finset.mem_biUnion.mpr ⟨i, hj, hyi⟩
        have hfin : (⟨j.1 % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = j := by
          ext; exact Nat.mod_eq_of_lt j.2
        have hv0_y : ofReach F v0 y := hall_j j.1 v0 hv0_orb y (hfin.symm ▸ hy_orb)
        exact ofReach_trans hv0_y (ofReach_symm hF (ofReach_step hvy_F))
      · have hv_cl : ∃ i : Fin s.k, v ∈ s.cl i := by
          by_contra hnone; push_neg at hnone
          exact hvexc ((s.hcover v).mpr hnone)
        rcases hv_cl with ⟨i, hvi⟩
        obtain ⟨j, hj⟩ := hcov i
        have hv_orb : v ∈ (permOrbit s.σ (c j)).biUnion s.cl :=
          Finset.mem_biUnion.mpr ⟨i, hj, hvi⟩
        have hfin : (⟨j.1 % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = j := by
          ext; exact Nat.mod_eq_of_lt j.2
        exact hall_j j.1 v0 hv0_orb v (hfin.symm ▸ hv_orb)
    intro u v
    exact ofReach_trans (ofReach_symm hF (hreach_from_v0 u)) (hreach_from_v0 v)
  have hcard3 : 3 ≤ Fintype.card V := by
    have hk0 : 0 < s.k := by have := s.hk3; omega
    calc 3 ≤ m := hm3
      _ = (s.cl ⟨0, hk0⟩).card := (s.hcard ⟨0, hk0⟩).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  have hF_subD : F ⊆ D := fun a ha => by
    rcases Finset.mem_union.mp (hFsub ha) with h1 | h2
    · exact s.hGsub (hf0_sub h1)
    · exact hHrem_sub h2
  refine ⟨F, isDirHamiltonCycle_of_oneFactor_connected hF hF_subD hcard3 hconn, hFsub, ?_, ?_⟩
  · intro a ha
    rcases hFarc a ha with h1 | ⟨i, _, hch, h2, h3, h4⟩
    · exact Or.inl h1
    · exact Or.inr ⟨i, hch, h2, h3, h4⟩
  · intro i hch
    exact hFpm i (Finset.mem_univ i) hch

/-- Merging all `κ` 1-factors of a single `ReadySlice` into `κ` pairwise edge-disjoint
directed Hamilton cycles inside `s.G ∪ H`. -/
theorem merge_slice {D : Finset (V × V)} {κ m p : ℕ} {redB dS epsS β₁ : ℝ}
    (s : ReadySlice D κ m p redB dS epsS) (hκ : 0 < κ) (hm3 : 3 ≤ m) (hp5 : 5 ≤ p)
    (H : Finset (V × V)) (hHsub : H ⊆ D) (hHdisj : Disjoint H s.G)
    (hHsup : ∀ j : Fin s.k,
      j ∉ redOutClusters s.cl s.R → s.σ j ∉ redOutClusters s.cl s.R →
      j ∉ redInClusters s.cl s.R → s.σ j ∉ redInClusters s.cl s.R →
      StableSuperregular epsS dS (pairPart H (s.cl j) (s.cl (s.σ j)))
        (s.cl j) (s.cl (s.σ j)) (β₁ * (m : ℝ) / (p : ℝ)))
    (hdel_bound : ((κ / (p - 4) + 1 : ℕ) : ℝ) ≤ β₁ * (m : ℝ) / (p : ℝ))
    (hL45 : L45At epsS dS m) :
    ∃ C : Fin κ → Finset (V × V),
      (∀ t, IsDirHamiltonCycle D (C t)) ∧
      (∀ t, C t ⊆ s.G ∪ H) ∧
      (∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (C t₁) (C t₂)) := by
  classical
  obtain ⟨f, hf_of, hf_disj, hf_cov⟩ := s.hGfac
  have hf_sub : ∀ t : Fin κ, f t ⊆ s.G := fun t a ha => (hf_cov a).mpr ⟨t, ha⟩
  have hq : 0 < p - 4 := by omega
  -- Induct on `n ≤ κ`, building the first `n` Hamilton cycles.
  have hrec : ∀ n : ℕ, ∀ hn : n ≤ κ,
      ∃ C : Fin n → Finset (V × V),
        (∀ t : Fin n, IsDirHamiltonCycle D (C t)) ∧
        (∀ t : Fin n, C t ⊆ f ⟨t.1, by omega⟩ ∪ H) ∧
        (∀ t₁ t₂ : Fin n, t₁ ≠ t₂ → Disjoint (C t₁) (C t₂)) ∧
        (∀ t : Fin n, ∀ a ∈ C t, a ∈ f ⟨t.1, by omega⟩ ∨
          (∃ i : Fin s.k, isChosenBlack s (t.1 % (p - 4)) i ∧
            a.1 ∈ s.cl i ∧ a.2 ∈ s.cl (s.σ i) ∧ a ∈ H)) ∧
        (∀ t : Fin n, ∀ i : Fin s.k, isChosenBlack s (t.1 % (p - 4)) i →
          IsPerfectMatchingBetween
            ((C t).filter (fun a => a.1 ∈ s.cl i ∧ a.2 ∈ s.cl (s.σ i)))
            (s.cl i) (s.cl (s.σ i))) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t,
        fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
    | succ n ih =>
      intro hn
      obtain ⟨C, hC_hc, hC_sub, hC_disj, hC_arc, hC_pm⟩ := ih (by omega)
      let Hrem : Finset (V × V) := H \ (Finset.univ.biUnion C)
      have hHrem_subH : Hrem ⊆ H := Finset.sdiff_subset
      have hHrem_subD : Hrem ⊆ D := Finset.Subset.trans hHrem_subH hHsub
      let r_rem := n % (p - 4)
      have hr : r_rem < p - 4 := Nat.mod_lt n hq
      -- Verify superregularity of `Hrem` on every chosen black pair for `r_rem`.
      have hSup : ∀ i : Fin s.k, isChosenBlack s r_rem i →
          IsSuperregular epsS dS Hrem (s.cl i) (s.cl (s.σ i)) := by
        intro i hch
        have hneu := isChosenBlack_neutral s hr hch
        have hstab := hHsup i hneu.1.1 hneu.2.1 hneu.1.2 hneu.2.2
        apply isSuperregular_of_pairPart
        apply hstab (pairPart Hrem (s.cl i) (s.cl (s.σ i)))
        · exact Finset.filter_subset_filter _ hHrem_subH
        · intro v
          -- Deleted arcs from `pairPart H (s.cl i) (s.cl (s.σ i))` incident to `v`.
          let Del := (pairPart H (s.cl i) (s.cl (s.σ i))).filter
            (fun a => a ∉ pairPart Hrem (s.cl i) (s.cl (s.σ i)) ∧ (a.1 = v ∨ a.2 = v))
          let T_same := Finset.univ.filter (fun j : Fin n => j.1 % (p - 4) = r_rem)
          have hDel_sub : Del ⊆ T_same.biUnion (fun j =>
              ((C j).filter (fun a => a.1 ∈ s.cl i ∧ a.2 ∈ s.cl (s.σ i))).filter
                (fun a => a.1 = v ∨ a.2 = v)) := by
            intro a ha
            simp only [Del, pairPart, Finset.mem_filter] at ha
            rcases ha with ⟨⟨haH, ha1, ha2⟩, hnot, hv_inc⟩
            have haNotHrem : a ∉ Hrem := fun h => hnot ⟨h, ha1, ha2⟩
            have haUnion : a ∈ Finset.univ.biUnion C := by
              by_contra hnu
              exact haNotHrem (Finset.mem_sdiff.mpr ⟨haH, hnu⟩)
            rw [Finset.mem_biUnion] at haUnion
            rcases haUnion with ⟨j, _, haj⟩
            have hnotf : a ∉ f ⟨j.1, by omega⟩ := fun hf =>
              Finset.disjoint_left.mp hHdisj haH (hf_sub _ hf)
            rcases hC_arc j a haj with haf | ⟨i', hch', ha1', _, _⟩
            · exact absurd haf hnotf
            · have hii' : i' = i := by
                by_contra hne
                exact Finset.disjoint_left.mp (s.hdisj i' i hne) ha1' ha1
              subst hii'
              have hmod_eq : j.1 % (p - 4) = r_rem := by
                by_contra hne
                exact isChosenBlack_disjoint s (Nat.mod_lt j.1 hq) hr hne hch' hch
              refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod_eq⟩, ?_⟩
              simp only [Finset.mem_filter]
              exact ⟨⟨haj, ha1, ha2⟩, hv_inc⟩
          have hDel_card : Del.card ≤ T_same.card := by
            calc Del.card
                ≤ (T_same.biUnion (fun j =>
                    ((C j).filter (fun a => a.1 ∈ s.cl i ∧ a.2 ∈ s.cl (s.σ i))).filter
                      (fun a => a.1 = v ∨ a.2 = v))).card := Finset.card_le_card hDel_sub
              _ ≤ ∑ j ∈ T_same, (((C j).filter (fun a => a.1 ∈ s.cl i ∧ a.2 ∈ s.cl (s.σ i))).filter
                    (fun a => a.1 = v ∨ a.2 = v)).card := Finset.card_biUnion_le
              _ ≤ ∑ _j ∈ T_same, 1 := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hmod : j.1 % (p - 4) = r_rem := (Finset.mem_filter.mp hj).2
                  have hch_j : isChosenBlack s (j.1 % (p - 4)) i := by rwa [hmod]
                  exact card_incident_le_one_of_isPerfectMatchingBetween
                    (s.hdisj i (s.σ i) (s.hσ i).symm)
                    (fun a ha => (Finset.mem_filter.mp ha).2)
                    (hC_pm j i hch_j) v
              _ = T_same.card := by simp
          have hT_le : T_same.card ≤ κ / (p - 4) + 1 :=
            le_trans (card_filter_mod_le hq r_rem) (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1)
          have hcard_le : (Del.card : ℝ) ≤ ((κ / (p - 4) + 1 : ℕ) : ℝ) := by
            exact_mod_cast le_trans hDel_card hT_le
          exact le_trans hcard_le hdel_bound
      -- Merge the `n`-th 1-factor `f ⟨n, hn⟩`.
      obtain ⟨Cn, hCn_hc, hCn_sub, hCn_arc, hCn_pm⟩ :=
        merge_one_factor s hκ hm3 hr (hf_of ⟨n, hn⟩) (hf_sub ⟨n, hn⟩) hHrem_subD hL45 hSup
      -- Extend `C : Fin n → ...` to `C' : Fin (n + 1) → ...`.
      let C' : Fin (n + 1) → Finset (V × V) := fun t =>
        if ht : t.1 < n then C ⟨t.1, ht⟩ else Cn
      refine ⟨C', ?_, ?_, ?_, ?_, ?_⟩
      · intro t; dsimp only [C']; split_ifs with ht
        · exact hC_hc ⟨t.1, ht⟩
        · exact hCn_hc
      · intro t; dsimp only [C']; split_ifs with ht
        · exact hC_sub ⟨t.1, ht⟩
        · have ht_eq : t.1 = n := by omega
          have hfin : (⟨t.1, by omega⟩ : Fin κ) = ⟨n, hn⟩ := Fin.ext ht_eq
          rw [hfin]
          exact Finset.Subset.trans hCn_sub (Finset.union_subset_union Finset.Subset.rfl hHrem_subH)
      · intro t₁ t₂ hne
        dsimp only [C']
        split_ifs with h1 h2 h3
        · exact hC_disj ⟨t₁.1, h1⟩ ⟨t₂.1, h2⟩
            (fun heq => hne (Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq)))
        · rw [Finset.disjoint_left]
          intro a ha1 ha2
          rcases Finset.mem_union.mp (hCn_sub ha2) with hafn | haHrem
          · rcases Finset.mem_union.mp (hC_sub ⟨t₁.1, h1⟩ ha1) with haft1 | haH
            · exact Finset.disjoint_left.mp
                (hf_disj ⟨t₁.1, by omega⟩ ⟨n, hn⟩
                  (fun heq => by
                    have hval : t₁.1 = n := congrArg (Fin.val : Fin κ → ℕ) heq
                    omega))
                haft1 hafn
            · exact Finset.disjoint_left.mp hHdisj haH (hf_sub ⟨n, hn⟩ hafn)
          · exact (Finset.mem_sdiff.mp haHrem).2 (Finset.mem_biUnion.mpr ⟨⟨t₁.1, h1⟩, Finset.mem_univ _, ha1⟩)
        · rw [Finset.disjoint_left]
          intro a ha1 ha2
          rcases Finset.mem_union.mp (hCn_sub ha1) with hafn | haHrem
          · rcases Finset.mem_union.mp (hC_sub ⟨t₂.1, h3⟩ ha2) with haft2 | haH
            · exact Finset.disjoint_left.mp
                (hf_disj ⟨t₂.1, by omega⟩ ⟨n, hn⟩
                  (fun heq => by
                    have hval : t₂.1 = n := congrArg (Fin.val : Fin κ → ℕ) heq
                    omega))
                haft2 hafn
            · exact Finset.disjoint_left.mp hHdisj haH (hf_sub ⟨n, hn⟩ hafn)
          · exact (Finset.mem_sdiff.mp haHrem).2 (Finset.mem_biUnion.mpr ⟨⟨t₂.1, h3⟩, Finset.mem_univ _, ha2⟩)
        · exfalso; exact hne (Fin.ext (by omega))
      · intro t a ha
        dsimp only [C'] at ha; split_ifs at ha with ht
        · exact hC_arc ⟨t.1, ht⟩ a ha
        · have ht_eq : t.1 = n := by omega
          have hfin : (⟨t.1, by omega⟩ : Fin κ) = ⟨n, hn⟩ := Fin.ext ht_eq
          rw [hfin, ht_eq]
          rcases hCn_arc a ha with haf | ⟨i, hch, h1, h2, hHrem⟩
          · exact Or.inl haf
          · exact Or.inr ⟨i, hch, h1, h2, hHrem_subH hHrem⟩
      · intro t i hch
        dsimp only [C']; split_ifs with ht
        · exact hC_pm ⟨t.1, ht⟩ i hch
        · have ht_eq : t.1 = n := by omega
          rw [ht_eq] at hch
          exact hCn_pm i hch
  obtain ⟨C, hC_hc, hC_sub, hC_disj, _, _⟩ := hrec κ le_rfl
  refine ⟨C, hC_hc, ?_, hC_disj⟩
  intro t
  exact Finset.Subset.trans (hC_sub t) (Finset.union_subset_union (hf_sub t) Finset.Subset.rfl)

end SliceMerge

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Merge
