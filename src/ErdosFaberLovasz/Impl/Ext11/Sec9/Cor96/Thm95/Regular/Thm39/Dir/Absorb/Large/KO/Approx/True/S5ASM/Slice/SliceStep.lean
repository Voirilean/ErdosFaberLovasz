import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAux
import ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
import ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
import ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Slice.Helpers

/-!
# Per-slice construction for `SliceStageTrue` (Sections 5.9--5.10)

Assembles a single `ReadySlice` and its disjoint reserved digraph `H3i` from a
`BalSlice` once per-pair `H3p` / `Hp` extraction and stability are available.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Slice.SliceStep

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirKoApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Slice.Helpers

theorem build_ready_slice
    {V : Type} [Fintype V] [DecidableEq V]
    {D : Finset (V × V)} {kap m : ℕ} {P : S5Params}
    (hDloop : IsLooplessDigraph D)
    (hP43 : Proposition43FixedStatement)
    (S : BalSlice V D kap m P)
    (hred_le_kap : P.α'_42 * (P.β₂ - eps12 P.epsBal) * (m : ℝ) ≤ (kap : ℝ))
    (hpair_ex : ∀ j : Fin S.k,
      ∃ H3p Hp : Finset (V × V),
        H3p ⊆ pairPart (S.G \ S.R) (S.cl j) (S.cl (S.σ j)) ∧
        Hp ⊆ pairPart (S.G \ S.R) (S.cl j) (S.cl (S.σ j)) ∧
        Disjoint H3p Hp ∧
        IsSuperregular (eps12 P.epsBal) P.dH3 H3p (S.cl j) (S.cl (S.σ j)) ∧
        (∀ a : S.cl j, dOut Hp (a : V) = kap - (S.R.filter (fun e => e.1 = (a : V))).card) ∧
        (∀ b : S.cl (S.σ j), dIn Hp (b : V) = kap - (S.R.filter (fun e => e.2 = (b : V))).card))
    (hstab : ∀ (j : Fin S.k) (H3p : Finset (V × V)),
      H3p ⊆ pairPart (S.G \ S.R) (S.cl j) (S.cl (S.σ j)) →
      IsSuperregular (eps12 P.epsBal) P.dH3 H3p (S.cl j) (S.cl (S.σ j)) →
      StableSuperregular P.epsS P.dH3 H3p (S.cl j) (S.cl (S.σ j))
        (P.β₁ * (m : ℝ) / (P.p : ℝ))) :
    ∃ (rs : ReadySlice D kap m P.p (P.α'_42 * (P.β₂ - eps12 P.epsBal) * (m : ℝ)) P.dH3 P.epsS)
      (H3i : Finset (V × V)),
      rs.G ⊆ S.G ∧
      H3i ⊆ S.G ∧
      Disjoint H3i rs.G ∧
      ∀ j : Fin rs.k,
        StableSuperregular P.epsS P.dH3
          (pairPart H3i (rs.cl j) (rs.cl (rs.σ j)))
          (rs.cl j) (rs.cl (rs.σ j))
          (P.β₁ * (m : ℝ) / (P.p : ℝ)) := by
  choose H3pair Hpair hH3_sub hHp_sub hH3_Hp_disj hH3_sup hHp_out hHp_in using hpair_ex
  let H3i : Finset (V × V) := Finset.univ.biUnion H3pair
  let Gstar : Finset (V × V) := S.R ∪ Finset.univ.biUnion Hpair
  have hH3_sub_sdiff : H3i ⊆ S.G \ S.R := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨j, _, haj⟩
    exact (Finset.mem_filter.mp (hH3_sub j haj)).1
  have hHp_sub_sdiff : Finset.univ.biUnion Hpair ⊆ S.G \ S.R := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨j, _, haj⟩
    exact (Finset.mem_filter.mp (hHp_sub j haj)).1
  have hGstar_sub_G : Gstar ⊆ S.G :=
    Finset.union_subset S.hRsub (hHp_sub_sdiff.trans Finset.sdiff_subset)
  have hH3i_sub_G : H3i ⊆ S.G := hH3_sub_sdiff.trans Finset.sdiff_subset
  have hH3_disj_Gstar : Disjoint H3i Gstar := by
    rw [Finset.disjoint_left]
    intro a haH3 haGs
    rcases Finset.mem_biUnion.mp haH3 with ⟨j, _, haj⟩
    have haj_pair := Finset.mem_filter.mp (hH3_sub j haj)
    rcases Finset.mem_union.mp haGs with haR | haU
    · exact (Finset.mem_sdiff.mp haj_pair.1).2 haR
    · rcases Finset.mem_biUnion.mp haU with ⟨j', _, haj'⟩
      have haj'_pair := Finset.mem_filter.mp (hHp_sub j' haj')
      by_cases hjj : j = j'
      · subst hjj
        exact Finset.disjoint_left.mp (hH3_Hp_disj j) haj haj'
      · exact Finset.disjoint_left.mp (S.hdisj j j' hjj) haj_pair.2.1 haj'_pair.2.1
  have hpair_H3i : ∀ j : Fin S.k, pairPart H3i (S.cl j) (S.cl (S.σ j)) = H3pair j := by
    intro j
    ext a
    simp only [pairPart, Finset.mem_filter, H3i, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j', haj'⟩, ha1, _⟩
      have haj'_pair := Finset.mem_filter.mp (hH3_sub j' haj')
      by_cases hjj : j' = j
      · rwa [hjj] at haj'
      · exact False.elim (Finset.disjoint_left.mp (S.hdisj j' j hjj) haj'_pair.2.1 ha1)
    · intro haj
      have haj_pair := Finset.mem_filter.mp (hH3_sub j haj)
      exact ⟨⟨j, haj⟩, haj_pair.2.1, haj_pair.2.2⟩
  have hGstar_reg : IsDigraphRegular Gstar kap := by
    intro v
    by_cases hv : v ∈ S.exc
    · have hno_out : (Finset.univ.biUnion Hpair).filter (fun a => a.1 = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a ha
        rcases Finset.mem_biUnion.mp ha with ⟨j, _, haj⟩
        have ha1 : a.1 ∈ S.cl j := (Finset.mem_filter.mp (hHp_sub j haj)).2.1
        intro heq
        rw [heq] at ha1
        exact (S.hcover v).mp hv j ha1
      have hno_in : (Finset.univ.biUnion Hpair).filter (fun a => a.2 = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a ha
        rcases Finset.mem_biUnion.mp ha with ⟨j, _, haj⟩
        have ha2 : a.2 ∈ S.cl (S.σ j) := (Finset.mem_filter.mp (hHp_sub j haj)).2.2
        intro heq
        rw [heq] at ha2
        exact (S.hcover v).mp hv (S.σ j) ha2
      have hout : dOut Gstar v = kap := by
        rw [dOut_eq_filter_card]
        dsimp only [Gstar]
        rw [Finset.filter_union, hno_out, Finset.union_empty]
        exact S.hExcOut v hv
      have hin : dIn Gstar v = kap := by
        rw [dIn_eq_filter_card]
        dsimp only [Gstar]
        rw [Finset.filter_union, hno_in, Finset.union_empty]
        exact S.hExcIn v hv
      exact ⟨hout, hin⟩
    · have hex : ∃ j : Fin S.k, v ∈ S.cl j := by
        by_contra hall
        push_neg at hall
        exact hv ((S.hcover v).mpr hall)
      obtain ⟨j, hvj⟩ := hex
      have hout : dOut Gstar v = kap := by
        have hfilter_u : (Finset.univ.biUnion Hpair).filter (fun a => a.1 = v) =
            (Hpair j).filter (fun a => a.1 = v) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨j', haj'⟩, ha1⟩
            have haj'_pair := Finset.mem_filter.mp (hHp_sub j' haj')
            rw [ha1] at haj'_pair
            by_cases hjj : j' = j
            · subst hjj; exact ⟨haj', ha1⟩
            · exact False.elim (Finset.disjoint_left.mp (S.hdisj j' j hjj) haj'_pair.2.1 hvj)
          · rintro ⟨haj, ha1⟩
            exact ⟨⟨j, haj⟩, ha1⟩
        have hdisj_f : Disjoint (S.R.filter (fun a => a.1 = v))
            ((Hpair j).filter (fun a => a.1 = v)) := by
          rw [Finset.disjoint_left]
          intro a haR haH
          have haS := (Finset.mem_filter.mp (hHp_sub j (Finset.mem_filter.mp haH).1)).1
          exact (Finset.mem_sdiff.mp haS).2 (Finset.mem_filter.mp haR).1
        rw [dOut_eq_filter_card]
        dsimp only [Gstar]
        rw [Finset.filter_union, hfilter_u, Finset.card_union_of_disjoint hdisj_f]
        have hHout := hHp_out j ⟨v, hvj⟩
        dsimp only at hHout
        rw [dOut_eq_filter_card] at hHout
        rw [hHout]
        have hle_real : ((S.R.filter (fun a => a.1 = v)).card : ℝ) ≤ (kap : ℝ) :=
          (S.hDegOut v hv).trans hred_le_kap
        have hle : (S.R.filter (fun a => a.1 = v)).card ≤ kap := by exact_mod_cast hle_real
        omega
      have hin : dIn Gstar v = kap := by
        let j' : Fin S.k := S.σ.symm j
        have hvj' : v ∈ S.cl (S.σ j') := by simpa [j'] using hvj
        have hfilter_u : (Finset.univ.biUnion Hpair).filter (fun a => a.2 = v) =
            (Hpair j').filter (fun a => a.2 = v) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨j'', haj''⟩, ha2⟩
            have haj''_pair := Finset.mem_filter.mp (hHp_sub j'' haj'')
            rw [ha2] at haj''_pair
            by_cases hjj : j'' = j'
            · subst hjj; exact ⟨haj'', ha2⟩
            · have hσne : S.σ j'' ≠ S.σ j' := fun h => hjj (S.σ.injective h)
              exact False.elim (Finset.disjoint_left.mp (S.hdisj _ _ hσne) haj''_pair.2.2 hvj')
          · rintro ⟨haj', ha2⟩
            exact ⟨⟨j', haj'⟩, ha2⟩
        have hdisj_f : Disjoint (S.R.filter (fun a => a.2 = v))
            ((Hpair j').filter (fun a => a.2 = v)) := by
          rw [Finset.disjoint_left]
          intro a haR haH
          have haS := (Finset.mem_filter.mp (hHp_sub j' (Finset.mem_filter.mp haH).1)).1
          exact (Finset.mem_sdiff.mp haS).2 (Finset.mem_filter.mp haR).1
        rw [dIn_eq_filter_card]
        dsimp only [Gstar]
        rw [Finset.filter_union, hfilter_u, Finset.card_union_of_disjoint hdisj_f]
        have hHin := hHp_in j' ⟨v, hvj'⟩
        dsimp only at hHin
        rw [dIn_eq_filter_card] at hHin
        rw [hHin]
        have hle_real : ((S.R.filter (fun a => a.2 = v)).card : ℝ) ≤ (kap : ℝ) :=
          (S.hDegIn v hv).trans hred_le_kap
        have hle : (S.R.filter (fun a => a.2 = v)).card ≤ kap := by exact_mod_cast hle_real
        omega
      exact ⟨hout, hin⟩
  have hGstar_loop : IsLooplessDigraph Gstar := fun a ha =>
    hDloop a (S.hGsub (hGstar_sub_G ha))
  have hGstar_fac := factor_decomp_of_regular hP43 Gstar kap hGstar_loop hGstar_reg
  have hGstar_red0 : ∃ (ℓ : ℕ) (hℓ : 0 < ℓ) (c : Fin ℓ → Fin S.k) (x : Fin ℓ → V),
      Function.Injective x ∧ (∀ j, x j ∈ S.exc) ∧
      (∀ i' : Fin S.k, ∃ j : Fin ℓ, i' ∈ permOrbit S.σ (c j)) ∧
      (∀ j : Fin ℓ,
        outTo Gstar (x j) ((permOrbit S.σ (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion S.cl) = kap ∧
        inFrom Gstar (x j) ((permOrbit S.σ (c j)).biUnion S.cl) = kap) := by
    obtain ⟨ℓ, hℓ, c, x, hx_inj, hx_exc, hcov, hdeg⟩ := S.hRed0
    refine ⟨ℓ, hℓ, c, x, hx_inj, hx_exc, hcov, fun j => ?_⟩
    have hout_eq : ∀ B : Finset V, outTo Gstar (x j) B = outTo S.R (x j) B := fun B => by
      unfold outTo
      congr 1
      ext a
      simp only [Gstar, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨haR | haU, ha1, ha2⟩
        · exact ⟨haR, ha1, ha2⟩
        · rcases Finset.mem_biUnion.mp haU with ⟨j', _, haj'⟩
          have ha1_cl : a.1 ∈ S.cl j' := (Finset.mem_filter.mp (hHp_sub j' haj')).2.1
          rw [ha1] at ha1_cl
          exact False.elim ((S.hcover (x j)).mp (hx_exc j) j' ha1_cl)
      · rintro ⟨haR, ha1, ha2⟩
        exact ⟨Or.inl haR, ha1, ha2⟩
    have hin_eq : ∀ A : Finset V, inFrom Gstar (x j) A = inFrom S.R (x j) A := fun A => by
      unfold inFrom
      congr 1
      ext a
      simp only [Gstar, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨haR | haU, ha2, ha1⟩
        · exact ⟨haR, ha2, ha1⟩
        · rcases Finset.mem_biUnion.mp haU with ⟨j', _, haj'⟩
          have ha2_cl : a.2 ∈ S.cl (S.σ j') := (Finset.mem_filter.mp (hHp_sub j' haj')).2.2
          rw [ha2] at ha2_cl
          exact False.elim ((S.hcover (x j)).mp (hx_exc j) (S.σ j') ha2_cl)
      · rintro ⟨haR, ha2, ha1⟩
        exact ⟨Or.inl haR, ha2, ha1⟩
    rw [hout_eq, hin_eq]
    exact hdeg j
  let rs : ReadySlice D kap m P.p (P.α'_42 * (P.β₂ - eps12 P.epsBal) * (m : ℝ)) P.dH3 P.epsS := {
    k := S.k
    hk3 := S.hk3
    cl := S.cl
    σ := S.σ
    hσ := S.hσ
    hcard := S.hcard
    hdisj := S.hdisj
    hcyc := S.hcyc
    exc := S.exc
    hcover := S.hcover
    G := Gstar
    hGsub := hGstar_sub_G.trans S.hGsub
    hGreg := hGstar_reg
    hGfac := hGstar_fac
    R := S.R
    hRsub := Finset.subset_union_left
    hExcIndep := fun a ha => S.hExcIndep a (hGstar_sub_G ha)
    hNonred := fun a ha => S.hNonred a (hGstar_sub_G ha)
    hExcOut := S.hExcOut
    hExcIn := S.hExcIn
    hDegOut := S.hDegOut
    hDegIn := S.hDegIn
    hRed6 := S.hRed6
    hRed5out := S.hRed5out
    hRed5in := S.hRed5in
    hRed4 := S.hRed4
    hRed0 := hGstar_red0
    hBal := S.hBal
  }
  refine ⟨rs, H3i, hGstar_sub_G, hH3i_sub_G, hH3_disj_Gstar, fun j => ?_⟩
  change StableSuperregular P.epsS P.dH3 (pairPart H3i (S.cl j) (S.cl (S.σ j)))
    (S.cl j) (S.cl (S.σ j)) (P.β₁ * (m : ℝ) / (P.p : ℝ))
  rw [hpair_H3i j]
  exact hstab j (H3pair j) (hH3_sub j) (hH3_sup j)

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.True.S5ASM.Slice.SliceStep
