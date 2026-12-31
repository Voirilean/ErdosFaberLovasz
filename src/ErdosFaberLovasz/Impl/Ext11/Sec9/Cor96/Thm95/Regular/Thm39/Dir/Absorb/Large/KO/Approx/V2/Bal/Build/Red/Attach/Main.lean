import Mathlib
import ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedSplit
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Attach.BipartiteFactor
import ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Attach.SliceHelpers

/-!
# Sections 5.6--5.7: Red-edge attachment from `PrepCertV2` to `RedCertV2`

Proves `AttachRedV2Statement` by applying bipartite `(kap, D_bound)`-factor
extraction to `PoolOut` and `PoolIn` on each slice of `PrepCertV2`, verifying
exact exceptional degree `kap`, bridge orbit counts, non-exceptional degree caps,
cluster imbalance `≤ balDeltaRed * m^2`, and global arc disjointness.
-/

namespace ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Attach.Main

open scoped BigOperators
open ErdosFaberLovasz.Specs.Thm39Orientation
open ErdosFaberLovasz.Specs.Thm39DirAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAux
open ErdosFaberLovasz.Specs.Thm39DirApproxAsmS5
open ErdosFaberLovasz.Specs.Thm39SecFiveFinAux
open ErdosFaberLovasz.Specs.Thm39DirKoV2
open ErdosFaberLovasz.Specs.Thm39DirKoV2Bal
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalBuild
open ErdosFaberLovasz.Specs.Thm39DirKoV2BalRedSplit
open ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Attach

private lemma buildRedSlice
    {V : Type} [Fintype V] [DecidableEq V]
    {D H2 : Finset (V × V)} {K_base : ℕ} {base : Fin K_base → Finset V}
    {α τ ν η : ℝ} {kap m : ℕ} {P : S5Params}
    (hkap : 0 < kap)
    (s : PrepSliceV2 V D H2 K_base base α τ ν η kap m P)
    (hdisjG0Pool : Disjoint s.G0 (s.PoolOut ∪ s.PoolIn))
    (hdisjPoolH2 : Disjoint (s.PoolOut ∪ s.PoolIn) H2) :
    ∃ rs : RedSliceV2 V D H2 K_base base α τ ν η kap m P,
      rs.G0 = s.G0 ∧ rs.R_red ⊆ s.PoolOut ∪ s.PoolIn := by
  classical
  let nonExc : Finset V := Finset.univ \ s.exc
  have hmem_nonExc : ∀ y : V, y ∈ nonExc ↔ y ∉ s.exc := by
    intro y; simp [nonExc]
  have hPoolOut_AB : ∀ a ∈ s.PoolOut, a.1 ∈ s.exc ∧ a.2 ∈ nonExc := by
    intro a ha
    obtain ⟨h1, j, _, hjW⟩ := s.hPoolOut_shape a ha
    refine ⟨h1, (hmem_nonExc a.2).mpr ?_⟩
    intro h2
    exact (s.hcover a.2).mp h2 j (s.hWsub j hjW)
  have hPoolIn_BA : ∀ a ∈ s.PoolIn, a.2 ∈ s.exc ∧ a.1 ∈ nonExc := by
    intro a ha
    obtain ⟨h2, j, _, hjW⟩ := s.hPoolIn_shape a ha
    refine ⟨h2, (hmem_nonExc a.1).mpr ?_⟩
    intro h1
    exact (s.hcover a.1).mp h1 j (s.hWsub j hjW)
  obtain ⟨D_out, hDout_le, hDout_cap⟩ := s.hCapOut
  obtain ⟨D_in, hDin_le, hDin_cap⟩ := s.hCapIn
  obtain ⟨Rout, hRout_sub, hRout_L, hRout_R⟩ :=
    exists_bipartite_kap_factor s.exc nonExc s.PoolOut hPoolOut_AB
      kap s.dMinOut s.dMaxOut D_out hkap s.hdMinOut
      s.hPoolOut_degOut (fun y hy => s.hPoolOut_degIn y ((hmem_nonExc y).mp hy)) hDout_cap
  obtain ⟨Rin, hRin_sub, hRin_R, hRin_L⟩ :=
    exists_bipartite_kap_factor_rev s.exc nonExc s.PoolIn hPoolIn_BA
      kap s.dMinIn s.dMaxIn D_in hkap s.hdMinIn
      s.hPoolIn_degIn (fun y hy => s.hPoolIn_degOut y ((hmem_nonExc y).mp hy)) hDin_cap
  let R_red : Finset (V × V) := Rout ∪ Rin
  have hRred_pool : R_red ⊆ s.PoolOut ∪ s.PoolIn :=
    Finset.union_subset_union hRout_sub hRin_sub
  have hRred_sub : R_red ⊆ D :=
    Finset.union_subset (hRout_sub.trans s.hPoolOut_sub) (hRin_sub.trans s.hPoolIn_sub)
  have hDisjG0R : Disjoint s.G0 R_red := Disjoint.mono_right hRred_pool hdisjG0Pool
  have hDisjRH2 : Disjoint R_red H2 := Disjoint.mono_left hRred_pool hdisjPoolH2
  have hExcIndep : ∀ a ∈ R_red, a.1 ∈ s.exc → a.2 ∉ s.exc := by
    intro a ha h1
    rcases Finset.mem_union.mp ha with h | h
    · exact (hmem_nonExc a.2).mp (hPoolOut_AB a (hRout_sub h)).2
    · exact absurd h1 ((hmem_nonExc a.1).mp (hPoolIn_BA a (hRin_sub h)).2)
  have hFilterOut_exc : ∀ x ∈ s.exc,
      R_red.filter (fun a => a.1 = x) = Rout.filter (fun a => a.1 = x) := by
    intro x hx
    ext a
    simp only [R_red, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, h1⟩
      · exact ⟨h, h1⟩
      · exfalso
        have hnot := (hmem_nonExc a.1).mp (hPoolIn_BA a (hRin_sub h)).2
        exact hnot (h1 ▸ hx)
    · rintro ⟨h, h1⟩; exact ⟨Or.inl h, h1⟩
  have hFilterIn_exc : ∀ x ∈ s.exc,
      R_red.filter (fun a => a.2 = x) = Rin.filter (fun a => a.2 = x) := by
    intro x hx
    ext a
    simp only [R_red, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, h2⟩
      · exfalso
        have hnot := (hmem_nonExc a.2).mp (hPoolOut_AB a (hRout_sub h)).2
        exact hnot (h2 ▸ hx)
      · exact ⟨h, h2⟩
    · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
  have hFilterOut_nonExc : ∀ y : V, y ∉ s.exc →
      R_red.filter (fun a => a.1 = y) = Rin.filter (fun a => a.1 = y) := by
    intro y hy
    ext a
    simp only [R_red, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, h1⟩
      · exfalso; exact hy (h1 ▸ (hPoolOut_AB a (hRout_sub h)).1)
      · exact ⟨h, h1⟩
    · rintro ⟨h, h1⟩; exact ⟨Or.inr h, h1⟩
  have hFilterIn_nonExc : ∀ y : V, y ∉ s.exc →
      R_red.filter (fun a => a.2 = y) = Rout.filter (fun a => a.2 = y) := by
    intro y hy
    ext a
    simp only [R_red, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, h2⟩
      · exact ⟨h, h2⟩
      · exfalso; exact hy (h2 ▸ (hPoolIn_BA a (hRin_sub h)).1)
    · rintro ⟨h, h2⟩; exact ⟨Or.inl h, h2⟩
  have hExcOut : ∀ x ∈ s.exc, (R_red.filter (fun a => a.1 = x)).card = kap := by
    intro x hx; rw [hFilterOut_exc x hx]; exact hRout_L x hx
  have hExcIn : ∀ x ∈ s.exc, (R_red.filter (fun a => a.2 = x)).card = kap := by
    intro x hx; rw [hFilterIn_exc x hx]; exact hRin_R x hx
  have hRed0 : ∃ (ℓ : ℕ) (hℓ : 0 < ℓ) (c : Fin ℓ → Fin s.k) (x : Fin ℓ → V),
      Function.Injective x ∧ (∀ j, x j ∈ s.exc) ∧
      (∀ i : Fin s.k, ∃ j : Fin ℓ, i ∈ permOrbit s.σ (c j)) ∧
      (∀ j : Fin ℓ,
        outTo R_red (x j) ((permOrbit s.σ (c ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩)).biUnion s.cl) = kap ∧
        inFrom R_red (x j) ((permOrbit s.σ (c j)).biUnion s.cl) = kap) := by
    refine ⟨s.ℓ, s.hℓ, s.c, s.x, s.hx_inj, s.hx_exc, s.hcov_orb, ?_⟩
    intro j
    constructor
    · unfold outTo
      have hEq : R_red.filter (fun a => a.1 = s.x j ∧
            a.2 ∈ (permOrbit s.σ (s.c ⟨(j.1 + 1) % s.ℓ, Nat.mod_lt _ s.hℓ⟩)).biUnion s.cl) =
          Rout.filter (fun a => a.1 = s.x j) := by
        ext a
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ha, h1, _⟩
          have ha' : a ∈ R_red.filter (fun a => a.1 = s.x j) := Finset.mem_filter.mpr ⟨ha, h1⟩
          rw [hFilterOut_exc (s.x j) (s.hx_exc j)] at ha'
          exact Finset.mem_filter.mp ha'
        · rintro ⟨ha, h1⟩
          exact ⟨Finset.mem_union_left Rin ha, h1, s.hPoolOut_bridge j a (hRout_sub ha) h1⟩
      rw [hEq]
      exact hRout_L (s.x j) (s.hx_exc j)
    · unfold inFrom
      have hEq : R_red.filter (fun a => a.2 = s.x j ∧
            a.1 ∈ (permOrbit s.σ (s.c j)).biUnion s.cl) =
          Rin.filter (fun a => a.2 = s.x j) := by
        ext a
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ha, h2, _⟩
          have ha' : a ∈ R_red.filter (fun a => a.2 = s.x j) := Finset.mem_filter.mpr ⟨ha, h2⟩
          rw [hFilterIn_exc (s.x j) (s.hx_exc j)] at ha'
          exact Finset.mem_filter.mp ha'
        · rintro ⟨ha, h2⟩
          exact ⟨Finset.mem_union_right Rout ha, h2, s.hPoolIn_bridge j a (hRin_sub ha) h2⟩
      rw [hEq]
      exact hRin_R (s.x j) (s.hx_exc j)
  have hRred_out_supp : ∀ a ∈ R_red, a.1 ∉ s.exc → ∃ j ∈ s.Tout, a.1 ∈ s.W j := by
    intro a ha h1
    rcases Finset.mem_union.mp ha with h | h
    · exact absurd (hPoolOut_AB a (hRout_sub h)).1 h1
    · exact (s.hPoolIn_shape a (hRin_sub h)).2
  have hRred_in_supp : ∀ a ∈ R_red, a.2 ∉ s.exc → ∃ j ∈ s.Tin, a.2 ∈ s.W j := by
    intro a ha h2
    rcases Finset.mem_union.mp ha with h | h
    · exact (s.hPoolOut_shape a (hRout_sub h)).2
    · exact absurd (hPoolIn_BA a (hRin_sub h)).1 h2
  have hRred_degOut : ∀ y : V, y ∉ s.exc →
      ((R_red.filter (fun a => a.1 = y)).card : ℝ) ≤
        (P.α'_42 / 2) * (P.β₂ - eps12 P.epsBal) * (m : ℝ) := by
    intro y hy
    rw [hFilterOut_nonExc y hy]
    have h1 : (Rin.filter (fun a => a.1 = y)).card ≤ D_in := hRin_L y ((hmem_nonExc y).mpr hy)
    exact le_trans (Nat.cast_le.mpr h1) (le_trans hDin_le (min_le_left _ _))
  have hRred_degIn : ∀ y : V, y ∉ s.exc →
      ((R_red.filter (fun a => a.2 = y)).card : ℝ) ≤
        (P.α'_42 / 2) * (P.β₂ - eps12 P.epsBal) * (m : ℝ) := by
    intro y hy
    rw [hFilterIn_nonExc y hy]
    have h1 : (Rout.filter (fun a => a.2 = y)).card ≤ D_out := hRout_R y ((hmem_nonExc y).mpr hy)
    exact le_trans (Nat.cast_le.mpr h1) (le_trans hDout_le (min_le_left _ _))
  have hRred_imbal : ∀ j ∈ s.Tout,
      |((R_red.filter (fun a => a.1 ∈ s.cl j)).card : ℝ) -
        ((R_red.filter (fun a => a.2 ∈ s.cl (s.σ j))).card : ℝ)| ≤
        balDeltaRed α τ ν η P * (m : ℝ) ^ 2 := by
    intro j _
    have hOut_sub : R_red.filter (fun a => a.1 ∈ s.cl j) ⊆ Rin.filter (fun a => a.1 ∈ s.W j) := by
      intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      have ha1_not : a.1 ∉ s.exc := fun h => (s.hcover a.1).mp h j ha.2
      have ha_in : a ∈ Rin := by
        rcases Finset.mem_union.mp ha.1 with h | h
        · exact absurd (hPoolOut_AB a (hRout_sub h)).1 ha1_not
        · exact h
      obtain ⟨j', _, hj'W⟩ := (s.hPoolIn_shape a (hRin_sub ha_in)).2
      have hj_eq : j' = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (s.hdisj j' j hne) (s.hWsub j' hj'W) ha.2
      exact ⟨ha_in, hj_eq ▸ hj'W⟩
    have hIn_sub : R_red.filter (fun a => a.2 ∈ s.cl (s.σ j)) ⊆
        Rout.filter (fun a => a.2 ∈ s.W (s.σ j)) := by
      intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      have ha2_not : a.2 ∉ s.exc := fun h => (s.hcover a.2).mp h (s.σ j) ha.2
      have ha_out : a ∈ Rout := by
        rcases Finset.mem_union.mp ha.1 with h | h
        · exact h
        · exact absurd (hPoolIn_BA a (hRin_sub h)).1 ha2_not
      obtain ⟨j', _, hj'W⟩ := (s.hPoolOut_shape a (hRout_sub ha_out)).2
      have hj_eq : j' = s.σ j := by
        by_contra hne
        exact Finset.disjoint_left.mp (s.hdisj j' (s.σ j) hne) (s.hWsub j' hj'W) ha.2
      exact ⟨ha_out, hj_eq ▸ hj'W⟩
    have hOut_nat : (R_red.filter (fun a => a.1 ∈ s.cl j)).card ≤ (m / 2) * D_in := by
      calc (R_red.filter (fun a => a.1 ∈ s.cl j)).card
          ≤ (Rin.filter (fun a => a.1 ∈ s.W j)).card := Finset.card_le_card hOut_sub
        _ ≤ (s.W j).card * D_in := card_filter_fst_in_le Rin (s.W j) D_in fun y hy =>
            hRin_L y ((hmem_nonExc y).mpr (fun h => (s.hcover y).mp h j (s.hWsub j hy)))
        _ = (m / 2) * D_in := by rw [s.hWcard j]
    have hIn_nat : (R_red.filter (fun a => a.2 ∈ s.cl (s.σ j))).card ≤ (m / 2) * D_out := by
      calc (R_red.filter (fun a => a.2 ∈ s.cl (s.σ j))).card
          ≤ (Rout.filter (fun a => a.2 ∈ s.W (s.σ j))).card := Finset.card_le_card hIn_sub
        _ ≤ (s.W (s.σ j)).card * D_out := card_filter_snd_in_le Rout (s.W (s.σ j)) D_out fun y hy =>
            hRout_R y ((hmem_nonExc y).mpr (fun h => (s.hcover y).mp h (s.σ j) (s.hWsub (s.σ j) hy)))
        _ = (m / 2) * D_out := by rw [s.hWcard (s.σ j)]
    have hm2_le : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
      have h2 : (2 : ℕ) * (m / 2) ≤ m := Nat.mul_div_le m 2
      have h2r : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2
      linarith
    have hOut_real : ((R_red.filter (fun a => a.1 ∈ s.cl j)).card : ℝ) ≤
        balDeltaRed α τ ν η P * (m : ℝ) ^ 2 := by
      have hD_bound : (D_in : ℝ) ≤ 2 * balDeltaRed α τ ν η P * (m : ℝ) :=
        le_trans hDin_le (min_le_right _ _)
      have hcast : ((R_red.filter (fun a => a.1 ∈ s.cl j)).card : ℝ) ≤
          ((m / 2 : ℕ) : ℝ) * (D_in : ℝ) := by exact_mod_cast hOut_nat
      calc ((R_red.filter (fun a => a.1 ∈ s.cl j)).card : ℝ)
          ≤ ((m / 2 : ℕ) : ℝ) * (D_in : ℝ) := hcast
        _ ≤ ((m : ℝ) / 2) * (2 * balDeltaRed α τ ν η P * (m : ℝ)) := by
            have hDin_nn : (0 : ℝ) ≤ (D_in : ℝ) := Nat.cast_nonneg D_in
            have hm2_nn : (0 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := Nat.cast_nonneg (m / 2)
            exact mul_le_mul hm2_le hD_bound hDin_nn (by positivity)
        _ = balDeltaRed α τ ν η P * (m : ℝ) ^ 2 := by ring
    have hIn_real : ((R_red.filter (fun a => a.2 ∈ s.cl (s.σ j))).card : ℝ) ≤
        balDeltaRed α τ ν η P * (m : ℝ) ^ 2 := by
      have hD_bound : (D_out : ℝ) ≤ 2 * balDeltaRed α τ ν η P * (m : ℝ) :=
        le_trans hDout_le (min_le_right _ _)
      have hcast : ((R_red.filter (fun a => a.2 ∈ s.cl (s.σ j))).card : ℝ) ≤
          ((m / 2 : ℕ) : ℝ) * (D_out : ℝ) := by exact_mod_cast hIn_nat
      calc ((R_red.filter (fun a => a.2 ∈ s.cl (s.σ j))).card : ℝ)
          ≤ ((m / 2 : ℕ) : ℝ) * (D_out : ℝ) := hcast
        _ ≤ ((m : ℝ) / 2) * (2 * balDeltaRed α τ ν η P * (m : ℝ)) := by
            have hDout_nn : (0 : ℝ) ≤ (D_out : ℝ) := Nat.cast_nonneg D_out
            exact mul_le_mul hm2_le hD_bound hDout_nn (by positivity)
        _ = balDeltaRed α τ ν η P * (m : ℝ) ^ 2 := by ring
    have hOut_nn : (0 : ℝ) ≤ ((R_red.filter (fun a => a.1 ∈ s.cl j)).card : ℝ) :=
      Nat.cast_nonneg _
    have hIn_nn : (0 : ℝ) ≤ ((R_red.filter (fun a => a.2 ∈ s.cl (s.σ j))).card : ℝ) :=
      Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  refine ⟨{
    k := s.k, hk3 := s.hk3, hk_small := s.hk_small, cl := s.cl, σ := s.σ, hσ := s.hσ,
    hcard := s.hcard, hdisj := s.hdisj, hcyc := s.hcyc, exc := s.exc, hcover := s.hcover,
    G0 := s.G0, hG0sub := s.hG0sub, hG0Nonred := s.hG0Nonred, hG0Sup := s.hG0Sup,
    R_red := R_red, hRredSub := hRred_sub, hDisjG0R := hDisjG0R, hDisjRredH2 := hDisjRH2,
    hExcIndep := hExcIndep, hExcOut := hExcOut, hExcIn := hExcIn, hRed0 := hRed0,
    Tout := s.Tout, Tin := s.Tin, hTout_nonempty := s.hTout_nonempty, hTin_eq := s.hTin_eq,
    hSpacing := s.hSpacing, hTall_ratio := s.hTall_ratio, baseIdx := s.baseIdx,
    W := s.W, hWsub := s.hWsub, hWbase := s.hWbase, hWcard := s.hWcard,
    hRred_out_supp := hRred_out_supp, hRred_in_supp := hRred_in_supp,
    hRred_degOut := hRred_degOut, hRred_degIn := hRred_degIn, hRred_imbal := hRred_imbal,
    R_star := s.R_star, hRstar_sub := s.hRstar_sub, hRstar_loop := s.hRstar_loop,
    hRstar_deg := s.hRstar_deg, hRstar_exp := s.hRstar_exp, hH2_dense := s.hH2_dense
  }, rfl, hRred_pool⟩

/-- Main theorem proving `AttachRedV2Statement`. -/
theorem attach_red_v2 : AttachRedV2Statement := by
  intro α τ ν η P _hGood m_min V _ _ D r _hDloop prep
  have hslice : ∀ i : Fin prep.rp,
      ∃ rs : RedSliceV2 V D prep.H2 prep.K_base prep.base α τ ν η prep.kap prep.m P,
        rs.G0 = (prep.slices i).G0 ∧
        rs.R_red ⊆ (prep.slices i).PoolOut ∪ (prep.slices i).PoolIn := fun i =>
    buildRedSlice prep.hkap (prep.slices i) (prep.hdisjPoolG0 i i) (prep.hdisjPoolH2 i)
  choose slices hG0_eq hR_sub using hslice
  refine ⟨{
    rp := prep.rp
    hrp := prep.hrp
    kap := prep.kap
    hkap := prep.hkap
    m := prep.m
    hm0 := prep.hm0
    hm_min := prep.hm_min
    hm_even := prep.hm_even
    hcount := prep.hcount
    hcountle := prep.hcountle
    hkap_approx := prep.hkap_approx
    hkap_lb := prep.hkap_lb
    hrp_small := prep.hrp_small
    K_base := prep.K_base
    base := prep.base
    hbase_disj := prep.hbase_disj
    H2 := prep.H2
    hH2sub := prep.hH2sub
    slices := slices
    hdisjG0 := fun i j hij => by
      rw [hG0_eq i, hG0_eq j]
      exact prep.hdisjG0 i j hij
    hdisjG0R := fun i j => by
      rw [hG0_eq i]
      exact Disjoint.mono_right (hR_sub j) (prep.hdisjPoolG0 i j)
    hdisjR := fun i j hij =>
      Disjoint.mono (hR_sub i) (hR_sub j) (prep.hdisjPool i j hij)
    hdisjG0H2 := fun i => by
      rw [hG0_eq i]
      exact prep.hdisjG0H2 i
  }⟩

end ErdosFaberLovasz.Impl.Ext11.Sec9.Cor96.Thm95.Regular.Thm39.Dir.Absorb.Large.KO.Approx.V2.Bal.Build.Red.Attach.Main
